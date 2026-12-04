module

public import Mathlib.Logic.Relation

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.Basic

/-!
# Labeled Directed Graphs, Path-Completeness, and Simulation Relations

Foundational definitions and structural lemmas for alphabet-labeled directed graphs used in
switched-system stability analysis and path-complete Lyapunov certificates:

1. **Labeled directed graphs (`Control.LabeledDigraph`)**: directed multigraphs on a state/node
   type `S` with edge labels in an alphabet `α`, together with transpose `transpose`, edge deletion
   `deleteEdge`, and vertex-map simulation `Simulates`.
2. **Path-completeness (`Control.LabeledDigraph.IsPathComplete`)**: the property that every finite
   word `w : List α` is realized as the label sequence of at least one directed walk in the graph,
   together with invariance under graph simulation and transpose.
3. **Connectivity and non-redundancy**: weak connectivity (`IsWeaklyConnected`), strong
   connectivity (`IsStronglyConnected`), sink-freeness (`IsSinkFree`), source-freeness
   (`IsSourceFree`), and edge-minimal path-completeness (`IsEdgeMinimalPathComplete`), including the
   proof that weakly connected edge-minimal or strongly connected path-complete graphs over a
   nonempty alphabet are both sink-free and source-free.

## Main declarations

- `Control.LabeledDigraph`: labeled directed graph structure on `(S : Type u)` over `(α : Type v)`.
- `Control.LabeledDigraph.transpose`, `Control.LabeledDigraph.deleteEdge`: dual and edge-deleted
  graphs.
- `Control.LabeledDigraph.IsWalk`, `Control.LabeledDigraph.IsPathComplete`: finite-word walks and
  path-completeness.
- `Control.LabeledDigraph.Simulates`: simulation preorder between labeled directed graphs.
- `Control.LabeledDigraph.IsSinkFree`, `Control.LabeledDigraph.IsSourceFree`,
  `Control.LabeledDigraph.IsWeaklyConnected`, `Control.LabeledDigraph.IsStronglyConnected`,
  `Control.LabeledDigraph.IsEdgeMinimalPathComplete`: structural graph properties.
-/

namespace Control

universe u v w

/-- A directed graph with vertex set `S` and edges labeled by an alphabet `α` in expanded
(unit-length label) form. -/
@[ext]
public structure LabeledDigraph (S : Type u) (α : Type v) where
  /-- `adj a b i` holds when there is a directed edge from `a` to `b` labeled `i`. -/
  adj : S → S → α → Prop

public section

namespace LabeledDigraph

variable {S : Type u} {α : Type v}

/-- Reversing the orientation of every labeled edge in `G`. -/
def transpose (G : LabeledDigraph S α) : LabeledDigraph S α where
  adj a b i := G.adj b a i

@[simp, grind =]
theorem transpose_adj (G : LabeledDigraph S α) (a b : S) (i : α) :
    G.transpose.adj a b i ↔ G.adj b a i :=
  Iff.rfl

@[simp]
theorem transpose_transpose (G : LabeledDigraph S α) : G.transpose.transpose = G := by
  ext a b i
  rfl

/-- Removing the single labeled edge `(a₀, b₀, i₀)` from `G`. -/
def deleteEdge (G : LabeledDigraph S α) (a₀ b₀ : S) (i₀ : α) : LabeledDigraph S α where
  adj a b i := G.adj a b i ∧ ¬ (a = a₀ ∧ b = b₀ ∧ i = i₀)

@[simp, grind =]
theorem deleteEdge_adj (G : LabeledDigraph S α) (a₀ b₀ a b : S) (i₀ i : α) :
    (G.deleteEdge a₀ b₀ i₀).adj a b i ↔ G.adj a b i ∧ ¬ (a = a₀ ∧ b = b₀ ∧ i = i₀) :=
  Iff.rfl

/-- `IsWalk G w s` asserts that `s : Fin (w.length + 1) → S` is a directed walk in `G` whose
consecutive edges carry the labels of `w : List α`. -/
def IsWalk (G : LabeledDigraph S α) (w : List α) (s : Fin (w.length + 1) → S) : Prop :=
  ∀ j : Fin w.length, G.adj (s j.castSucc) (s j.succ) (w[j])

@[simp, grind =]
theorem isWalk_iff {G : LabeledDigraph S α} {w : List α} {s : Fin (w.length + 1) → S} :
    G.IsWalk w s ↔ ∀ j : Fin w.length, G.adj (s j.castSucc) (s j.succ) (w[j]) :=
  Iff.rfl

/-- A labeled directed graph `G` on `α` is path-complete if every finite word `w : List α` is
realized by at least one directed walk in `G`. -/
def IsPathComplete (G : LabeledDigraph S α) : Prop :=
  ∀ w : List α, ∃ s : Fin (w.length + 1) → S, G.IsWalk w s

@[simp, grind =]
theorem isPathComplete_iff {G : LabeledDigraph S α} :
    G.IsPathComplete ↔ ∀ w : List α, ∃ s : Fin (w.length + 1) → S, G.IsWalk w s :=
  Iff.rfl

/-- Any path-complete graph has a nonempty vertex set (witnessed by the empty word). -/
theorem IsPathComplete.nonempty {G : LabeledDigraph S α} (hG : G.IsPathComplete) : Nonempty S := by
  obtain ⟨s, _⟩ := hG []
  exact ⟨s 0⟩

/-- `G₁` simulates `G₂` if there is a node map `R : S₂ → S₁` preserving all labeled edges. -/
def Simulates {S₁ : Type u} {S₂ : Type w}
    (G₁ : LabeledDigraph S₁ α) (G₂ : LabeledDigraph S₂ α) : Prop :=
  ∃ R : S₂ → S₁, ∀ a b : S₂, ∀ i : α, G₂.adj a b i → G₁.adj (R a) (R b) i

@[simp, grind =]
theorem simulates_iff {S₁ : Type u} {S₂ : Type w}
    {G₁ : LabeledDigraph S₁ α} {G₂ : LabeledDigraph S₂ α} :
    G₁.Simulates G₂ ↔
      ∃ R : S₂ → S₁, ∀ a b : S₂, ∀ i : α, G₂.adj a b i → G₁.adj (R a) (R b) i :=
  Iff.rfl

/-- Simulation is reflexive. -/
theorem Simulates.refl (G : LabeledDigraph S α) : G.Simulates G :=
  ⟨id, fun _ _ _ h ↦ h⟩

/-- Simulation is transitive. -/
theorem Simulates.trans {S₁ : Type u} {S₂ : Type w} {S₃ : Type*}
    {G₁ : LabeledDigraph S₁ α} {G₂ : LabeledDigraph S₂ α} {G₃ : LabeledDigraph S₃ α}
    (h₁₂ : G₁.Simulates G₂) (h₂₃ : G₂.Simulates G₃) : G₁.Simulates G₃ := by
  rcases h₁₂ with ⟨R₁₂, hR₁₂⟩
  rcases h₂₃ with ⟨R₂₃, hR₂₃⟩
  exact ⟨R₁₂ ∘ R₂₃, fun a b i hab ↦ hR₁₂ _ _ i (hR₂₃ a b i hab)⟩

/-- If `G₁` simulates `G₂` and `G₂` is path-complete, then `G₁` is path-complete. -/
theorem IsPathComplete.of_simulates {S₁ : Type u} {S₂ : Type w}
    {G₁ : LabeledDigraph S₁ α} {G₂ : LabeledDigraph S₂ α}
    (hsim : G₁.Simulates G₂) (hG₂ : G₂.IsPathComplete) : G₁.IsPathComplete := by
  rcases hsim with ⟨R, hR⟩
  intro w
  obtain ⟨s, hs⟩ := hG₂ w
  exact ⟨fun k ↦ R (s k), fun j ↦ hR (s j.castSucc) (s j.succ) (w[j]) (hs j)⟩

/-- Transpose preserves simulation in both directions. -/
theorem simulates_transpose_iff {S₁ : Type u} {S₂ : Type w}
    {G₁ : LabeledDigraph S₁ α} {G₂ : LabeledDigraph S₂ α} :
    G₁.transpose.Simulates G₂.transpose ↔ G₁.Simulates G₂ := by
  constructor <;> rintro ⟨R, hR⟩ <;> exact ⟨R, fun a b i h ↦ hR b a i h⟩

/-- A labeled digraph is path-complete if and only if its transpose is path-complete. -/
theorem isPathComplete_transpose_iff {G : LabeledDigraph S α} :
    G.transpose.IsPathComplete ↔ G.IsPathComplete := by
  suffices h : ∀ {H : LabeledDigraph S α}, H.IsPathComplete → H.transpose.IsPathComplete from
    ⟨fun ht ↦ by simpa only [transpose_transpose] using h ht, h⟩
  intro H hH w
  obtain ⟨s, hs⟩ := hH w.reverse
  have hlen : w.length + 1 = w.reverse.length + 1 := by simp
  refine ⟨fun k ↦ s (Fin.cast hlen k.rev), fun j ↦ ?_⟩
  have hj_lt : w.length - 1 - j.1 < w.reverse.length := by
    rw [List.length_reverse]
    omega
  let j' : Fin w.reverse.length := ⟨w.length - 1 - j.1, hj_lt⟩
  have hstep := hs j'
  have hrev_val : w.reverse[j'] = w[j] := by
    change w.reverse[w.length - 1 - j.1] = w[j.1]
    rw [List.getElem_reverse]
    congr 1
    omega
  have hc1 : s j'.castSucc = s (Fin.cast hlen j.succ.rev) := by
    congr 1
    ext
    simp only [j', Fin.val_castSucc, Fin.val_cast, Fin.val_rev, Fin.val_succ]
    omega
  have hc2 : s j'.succ = s (Fin.cast hlen j.castSucc.rev) := by
    congr 1
    ext
    simp only [j', Fin.val_succ, Fin.val_cast, Fin.val_rev, Fin.val_castSucc]
    omega
  rw [transpose_adj]
  rw [hc1, hc2, hrev_val] at hstep
  exact hstep

/-- Every node in `G` has at least one outgoing labeled edge. -/
def IsSinkFree (G : LabeledDigraph S α) : Prop :=
  ∀ a : S, ∃ b : S, ∃ i : α, G.adj a b i

@[simp, grind =]
theorem isSinkFree_iff {G : LabeledDigraph S α} :
    G.IsSinkFree ↔ ∀ a : S, ∃ b : S, ∃ i : α, G.adj a b i :=
  Iff.rfl

/-- Every node in `G` has at least one incoming labeled edge. -/
def IsSourceFree (G : LabeledDigraph S α) : Prop :=
  ∀ b : S, ∃ a : S, ∃ i : α, G.adj a b i

@[simp, grind =]
theorem isSourceFree_iff {G : LabeledDigraph S α} :
    G.IsSourceFree ↔ ∀ b : S, ∃ a : S, ∃ i : α, G.adj a b i :=
  Iff.rfl

theorem isSourceFree_transpose_iff {G : LabeledDigraph S α} :
    G.transpose.IsSourceFree ↔ G.IsSinkFree :=
  Iff.rfl

theorem isSinkFree_transpose_iff {G : LabeledDigraph S α} :
    G.transpose.IsSinkFree ↔ G.IsSourceFree :=
  Iff.rfl

/-- Unlabeled underlying directed adjacency between vertices of `G`. -/
def HasEdge (G : LabeledDigraph S α) (a b : S) : Prop :=
  ∃ i : α, G.adj a b i

@[simp, grind =]
theorem hasEdge_iff {G : LabeledDigraph S α} {a b : S} :
    G.HasEdge a b ↔ ∃ i : α, G.adj a b i :=
  Iff.rfl

/-- `G` is weakly connected if `S` is nonempty and every pair of vertices is joined by an
undirected path in the underlying graph. -/
def IsWeaklyConnected (G : LabeledDigraph S α) : Prop :=
  Nonempty S ∧ ∀ a b : S, Relation.EqvGen G.HasEdge a b

@[simp, grind =]
theorem isWeaklyConnected_iff {G : LabeledDigraph S α} :
    G.IsWeaklyConnected ↔ Nonempty S ∧ ∀ a b : S, Relation.EqvGen G.HasEdge a b :=
  Iff.rfl

theorem isWeaklyConnected_transpose_iff {G : LabeledDigraph S α} :
    G.transpose.IsWeaklyConnected ↔ G.IsWeaklyConnected := by
  suffices h : ∀ {H : LabeledDigraph S α}, H.IsWeaklyConnected → H.transpose.IsWeaklyConnected from
    ⟨fun ht ↦ by simpa only [transpose_transpose] using h ht, h⟩
  rintro H ⟨hne, hconn⟩
  refine ⟨hne, fun a b ↦ ?_⟩
  induction hconn a b with
  | rel x y hxy =>
    rcases hxy with ⟨i, hi⟩
    exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel y x ⟨i, hi⟩)
  | refl x => exact Relation.EqvGen.refl x
  | symm x y _ ih => exact Relation.EqvGen.symm x y ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans x y z ih₁ ih₂

/-- `G` is strongly connected if `S` is nonempty and every ordered pair of vertices is joined by
a directed path. -/
def IsStronglyConnected (G : LabeledDigraph S α) : Prop :=
  Nonempty S ∧ ∀ a b : S, Relation.ReflTransGen G.HasEdge a b

@[simp, grind =]
theorem isStronglyConnected_iff {G : LabeledDigraph S α} :
    G.IsStronglyConnected ↔ Nonempty S ∧ ∀ a b : S, Relation.ReflTransGen G.HasEdge a b :=
  Iff.rfl

/-- Every strongly connected labeled digraph is weakly connected. -/
theorem IsStronglyConnected.isWeaklyConnected {G : LabeledDigraph S α}
    (h : G.IsStronglyConnected) : G.IsWeaklyConnected := by
  refine ⟨h.1, fun a b ↦ ?_⟩
  induction h.2 a b with
  | refl => exact Relation.EqvGen.refl a
  | tail _ hbc ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hbc)

/-- A path-complete graph is non-redundant (edge-minimal) if deleting any edge destroys
path-completeness. -/
def IsEdgeMinimalPathComplete (G : LabeledDigraph S α) : Prop :=
  G.IsPathComplete ∧ ∀ a b : S, ∀ i : α, G.adj a b i → ¬ (G.deleteEdge a b i).IsPathComplete

@[simp, grind =]
theorem isEdgeMinimalPathComplete_iff {G : LabeledDigraph S α} :
    G.IsEdgeMinimalPathComplete ↔
      G.IsPathComplete ∧ ∀ a b : S, ∀ i : α, G.adj a b i → ¬ (G.deleteEdge a b i).IsPathComplete :=
  Iff.rfl

theorem isEdgeMinimalPathComplete_transpose_iff {G : LabeledDigraph S α} :
    G.transpose.IsEdgeMinimalPathComplete ↔ G.IsEdgeMinimalPathComplete := by
  suffices h : ∀ {H : LabeledDigraph S α},
      H.IsEdgeMinimalPathComplete → H.transpose.IsEdgeMinimalPathComplete from
    ⟨fun ht ↦ by simpa only [transpose_transpose] using h ht, h⟩
  rintro H ⟨hpc, hmin⟩
  refine ⟨isPathComplete_transpose_iff.mpr hpc, fun a b i hab hdel ↦ ?_⟩
  have hdel' : (H.deleteEdge b a i).transpose.IsPathComplete := by
    convert hdel using 1
    ext x y j
    simp only [transpose_adj, deleteEdge_adj]
    tauto
  exact hmin b a i hab (isPathComplete_transpose_iff.mp hdel')

/-- Any strongly connected path-complete graph over a nonempty alphabet is sink-free. -/
theorem IsStronglyConnected.isSinkFree [Nonempty α] {G : LabeledDigraph S α}
    (hsc : G.IsStronglyConnected) (hpc : G.IsPathComplete) : G.IsSinkFree := by
  intro a₀
  obtain ⟨i₁⟩ := ‹Nonempty α›
  obtain ⟨s, hs⟩ := hpc [i₁]
  have hreach := hsc.2 a₀ (s 0)
  cases hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨s 1, i₁, hs ⟨0, by simp⟩⟩
  | @head x y hxy _ _ =>
    rcases hxy with ⟨i, hi⟩
    exact ⟨y, i, hi⟩

/-- Any strongly connected path-complete graph over a nonempty alphabet is source-free. -/
theorem IsStronglyConnected.isSourceFree [Nonempty α] {G : LabeledDigraph S α}
    (hsc : G.IsStronglyConnected) (hpc : G.IsPathComplete) : G.IsSourceFree := by
  rw [← isSinkFree_transpose_iff]
  have hsc' : G.transpose.IsStronglyConnected := by
    refine ⟨hsc.1, fun a b ↦ ?_⟩
    induction hsc.2 b a with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hxy ih =>
      rcases hxy with ⟨i, hi⟩
      exact Relation.ReflTransGen.head ⟨i, hi⟩ ih
  exact hsc'.isSinkFree (isPathComplete_transpose_iff.mpr hpc)

/-- Any weakly connected, edge-minimal path-complete graph over a nonempty alphabet is sink-free. -/
theorem IsEdgeMinimalPathComplete.isSinkFree_of_isWeaklyConnected [Nonempty α]
    {G : LabeledDigraph S α} (h : G.IsEdgeMinimalPathComplete) (hwc : G.IsWeaklyConnected) :
    G.IsSinkFree := by
  intro a₀
  by_contra hno_out
  push Not at hno_out
  rcases h with ⟨hpc, hmin⟩
  obtain ⟨i₁⟩ := ‹Nonempty α›
  by_cases hin : ∃ u : S, ∃ i₀ : α, G.adj u a₀ i₀
  · rcases hin with ⟨u, i₀, hadj⟩
    refine hmin u a₀ i₀ hadj (fun w ↦ ?_)
    obtain ⟨s, hs⟩ := hpc (w ++ [i₁])
    refine ⟨fun k ↦ s ⟨k.1, by simp only [List.length_append, List.length_singleton]; omega⟩,
      fun j ↦ ?_⟩
    have hj_ext : j.1 < (w ++ [i₁]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    let j_ext : Fin (w ++ [i₁]).length := ⟨j.1, hj_ext⟩
    have hstep : G.adj (s j_ext.castSucc) (s j_ext.succ) ((w ++ [i₁])[j_ext]) := hs j_ext
    have hw_eq : (w ++ [i₁])[j_ext] = w[j] := by
      change (w ++ [i₁])[j.1]'hj_ext = w[j.1]'j.2
      exact List.getElem_append_left j.2
    rw [hw_eq] at hstep
    refine ⟨hstep, ?_⟩
    rintro ⟨_, htarget, _⟩
    have hj_succ : j.1 + 1 < (w ++ [i₁]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    let j_succ : Fin (w ++ [i₁]).length := ⟨j.1 + 1, hj_succ⟩
    have hnext : G.adj (s j_succ.castSucc) (s j_succ.succ) ((w ++ [i₁])[j_succ]) := hs j_succ
    have hcast_eq : j_succ.castSucc =
        (⟨j.succ.1, by simp only [List.length_append, List.length_singleton]; omega⟩ :
          Fin ((w ++ [i₁]).length + 1)) := by
      ext; rfl
    rw [hcast_eq] at hnext
    dsimp only at htarget
    rw [htarget] at hnext
    exact hno_out _ _ hnext
  · push Not at hin
    obtain ⟨s, hs⟩ := hpc [i₁]
    have h0 := hs ⟨0, by simp⟩
    have hne : a₀ ≠ s 0 := fun h0_eq ↦ hno_out _ _ (h0_eq ▸ h0)
    have hisolated : ∀ x y : S, Relation.EqvGen G.HasEdge x y → (x = a₀ ↔ y = a₀) := by
      intro x y hy
      induction hy with
      | rel u v huv =>
        rcases huv with ⟨i, hi⟩
        exact ⟨fun hu ↦ absurd (hu ▸ hi) (hno_out v i), fun hv ↦ absurd (hv ▸ hi) (hin u i)⟩
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact hne ((hisolated a₀ (s 0) (hwc.2 a₀ (s 0))).mp rfl).symm

/-- Any weakly connected, edge-minimal path-complete graph over a nonempty alphabet is
source-free. -/
theorem IsEdgeMinimalPathComplete.isSourceFree_of_isWeaklyConnected [Nonempty α]
    {G : LabeledDigraph S α} (h : G.IsEdgeMinimalPathComplete) (hwc : G.IsWeaklyConnected) :
    G.IsSourceFree := by
  rw [← isSinkFree_transpose_iff]
  exact (isEdgeMinimalPathComplete_transpose_iff.mpr h).isSinkFree_of_isWeaklyConnected
    (isWeaklyConnected_transpose_iff.mpr hwc)

end LabeledDigraph

end

end Control
