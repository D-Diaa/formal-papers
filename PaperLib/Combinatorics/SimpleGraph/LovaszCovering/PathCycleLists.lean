module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Trails

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.Sym.Sym2

/-!
# List-Encoded Simple Paths and Cycles for Lovász Covering

This module provides list-encoded representations (`ListPath`, `ListCycle`, `ListPart`) of nonempty
simple paths and simple cycles in a simple graph, bridges to Mathlib's `SimpleGraph.Walk`, degree
parity accounting (`degree_add_endCount`), internal half-flipping (`flipSplitPath`), and endpoint
extension/closing operations.

## References

- L. Lovász, *On covering of graphs*, in *Theory of Graphs (Proc. Colloq., Tihany, 1966)*,
  Academic Press, New York, 1968, pp. 231–236.
-/

public section

namespace PaperLib.LovaszCovering

open SimpleGraph

/-! ### 1. List-Encoded Simple Paths and Simple Cycles -/

section ListPathsCycles

variable {V : Type*}

/-- Consecutive unordered pairs along a list of vertices. -/
@[expose] def pathEdges : List V → List (Sym2 V)
  | [] | [_] => []
  | a :: b :: l => s(a, b) :: pathEdges (b :: l)

/-- `mem_of_mem_pathEdges` for list-encoded paths and cycles. -/
lemma mem_of_mem_pathEdges :
    ∀ {l : List V} {e : Sym2 V}, e ∈ pathEdges l → ∀ {v : V}, v ∈ e → v ∈ l
  | [], _, he, _, _ => by simp [pathEdges] at he
  | [_], _, he, _, _ => by simp [pathEdges] at he
  | a :: b :: t, e, he, v, hv => by
    simp only [pathEdges, List.mem_cons] at he
    rcases he with rfl | he
    · rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem a (mem_of_mem_pathEdges he hv)

/-- `pathEdges_append_cons` for list-encoded paths and cycles. -/
lemma pathEdges_append_cons :
    ∀ (l₁ : List V) (x : V) (l₂ : List V),
      pathEdges (l₁ ++ x :: l₂) = pathEdges (l₁ ++ [x]) ++ pathEdges (x :: l₂)
  | [], x, l₂ => by simp [pathEdges]
  | [a], x, l₂ => by simp [pathEdges]
  | a :: b :: t, x, l₂ => by
    simp only [List.cons_append, pathEdges, List.cons.injEq, true_and]
    exact pathEdges_append_cons (b :: t) x l₂

/-- `pathEdges_append_singleton` for list-encoded paths and cycles. -/
lemma pathEdges_append_singleton :
    ∀ (l : List V) (hl : l ≠ []) (x : V),
      pathEdges (l ++ [x]) = pathEdges l ++ [s(l.getLast hl, x)]
  | [], hl, _ => absurd rfl hl
  | [a], _, x => by simp [pathEdges]
  | a :: b :: t, _, x => by
    simp only [List.cons_append, pathEdges, List.getLast_cons (List.cons_ne_nil b t),
      List.cons.injEq, true_and]
    exact pathEdges_append_singleton (b :: t) (List.cons_ne_nil b t) x

/-- `pathEdges_reverse` for list-encoded paths and cycles. -/
lemma pathEdges_reverse : ∀ (l : List V), pathEdges l.reverse = (pathEdges l).reverse
  | [] => rfl
  | [a] => rfl
  | a :: b :: t => by
    rw [List.reverse_cons, pathEdges_append_singleton (b :: t).reverse (by simp) a,
      pathEdges_reverse (b :: t)]
    have hlast : (b :: t).reverse.getLast (by simp) = b := by simp
    rw [hlast, Sym2.eq_swap, pathEdges, List.reverse_cons]

/-- `nodup_pathEdges` for list-encoded paths and cycles. -/
lemma nodup_pathEdges : ∀ {l : List V}, l.Nodup → (pathEdges l).Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_nil
  | a :: b :: t, hnd => by
    rw [pathEdges, List.nodup_cons]
    refine ⟨?_, nodup_pathEdges (List.nodup_cons.mp hnd).2⟩
    intro hmem
    exact (List.nodup_cons.mp hnd).1 (mem_of_mem_pathEdges hmem (by simp))

/-- `isChain_append_singleton` for list-encoded paths and cycles. -/
lemma isChain_append_singleton {R : V → V → Prop} :
    ∀ {l : List V} (hl : l ≠ []) {x : V},
      (l ++ [x]).IsChain R ↔ l.IsChain R ∧ R (l.getLast hl) x
  | [], hl, _ => absurd rfl hl
  | [a], _, x => by simp
  | a :: b :: t, _, x => by
    have ih := isChain_append_singleton (R := R) (l := b :: t) (List.cons_ne_nil b t) (x := x)
    simp only [List.cons_append, List.isChain_cons_cons,
      List.getLast_cons (List.cons_ne_nil b t)] at ih ⊢
    rw [ih, and_assoc]

/-- `isChain_reverse_symm` for list-encoded paths and cycles. -/
lemma isChain_reverse_symm {R : V → V → Prop} (hsym : ∀ u v, R u v → R v u) :
    ∀ {l : List V}, l.IsChain R → l.reverse.IsChain R
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: t, hch => by
    rw [List.isChain_cons_cons] at hch
    rw [List.reverse_cons, isChain_append_singleton (by simp)]
    refine ⟨isChain_reverse_symm hsym hch.2, ?_⟩
    have hlast : (b :: t).reverse.getLast (by simp) = b := by simp
    rw [hlast]
    exact hsym a b hch.1

/-- `isChain_append_cons` for list-encoded paths and cycles. -/
lemma isChain_append_cons {R : V → V → Prop} :
    ∀ {l₁ : List V} {x : V} {l₂ : List V},
      (l₁ ++ x :: l₂).IsChain R ↔ (l₁ ++ [x]).IsChain R ∧ (x :: l₂).IsChain R
  | [], x, l₂ => by simp
  | [a], x, l₂ => by simp [List.isChain_cons_cons]
  | a :: b :: t, x, l₂ => by
    have ih := isChain_append_cons (R := R) (l₁ := b :: t) (x := x) (l₂ := l₂)
    simp only [List.cons_append, List.isChain_cons_cons] at ih ⊢
    rw [ih, and_assoc]

/-- `pathEdges_subset_edgeSet` for list-encoded paths and cycles. -/
lemma pathEdges_subset_edgeSet {G : SimpleGraph V} :
    ∀ {l : List V}, l.IsChain G.Adj → ∀ {e : Sym2 V}, e ∈ pathEdges l → e ∈ G.edgeSet
  | [], _, _, he => by simp [pathEdges] at he
  | [_], _, _, he => by simp [pathEdges] at he
  | a :: b :: t, hch, _, he => by
    rw [List.isChain_cons_cons] at hch
    simp only [pathEdges, List.mem_cons] at he
    rcases he with rfl | he
    · exact hch.1
    · exact pathEdges_subset_edgeSet hch.2 he

/-- `getLast_head_not_mem_pathEdges` for list-encoded paths and cycles. -/
lemma getLast_head_not_mem_pathEdges :
    ∀ {l : List V} (_hnd : l.Nodup) (hlen : 3 ≤ l.length),
      s(l.getLast (List.ne_nil_of_length_pos (by omega)),
        l.head (List.ne_nil_of_length_pos (by omega))) ∉ pathEdges l
  | [], _, hlen => by simp at hlen
  | [_], _, hlen => by simp at hlen
  | [_, _], _, hlen => by simp at hlen
  | a :: b :: c :: t, hnd, _ => by
    have ha_not : a ∉ b :: c :: t := (List.nodup_cons.mp hnd).1
    have hb_not : b ∉ c :: t := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    have hlast_mem : (c :: t).getLast (List.cons_ne_nil c t) ∈ c :: t := List.getLast_mem _
    intro hmem
    rw [List.getLast_cons (List.cons_ne_nil b (c :: t)), List.head_cons, pathEdges,
      List.mem_cons] at hmem
    rcases hmem with heq | hmem
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact ha_not (h2 ▸ List.mem_cons_self ..)
      · exact hb_not (h1 ▸ hlast_mem)
    · exact ha_not (mem_of_mem_pathEdges hmem (Sym2.mem_iff.mpr (Or.inr rfl)))

/-- `countP_incident_pathEdges` for list-encoded paths and cycles. -/
lemma countP_incident_pathEdges [DecidableEq V] :
    ∀ (l : List V) (_hnd : l.Nodup) (hl : l ≠ []) (v : V),
      (pathEdges l).countP (fun e ↦ decide (v ∈ e)) +
        (if v = l.head hl then 1 else 0) + (if v = l.getLast hl then 1 else 0) =
      if v ∈ l then 2 else 0
  | [], _, hl, _ => absurd rfl hl
  | [a], _, _, v => by
    by_cases h : v = a <;> simp [pathEdges, h]
  | a :: b :: t, hnd, _, v => by
    have hnd' : (b :: t).Nodup := (List.nodup_cons.mp hnd).2
    have ha_not : a ∉ b :: t := (List.nodup_cons.mp hnd).1
    have hab : a ≠ b := fun h ↦ ha_not (h ▸ List.mem_cons_self ..)
    have ih := countP_incident_pathEdges (b :: t) hnd' (List.cons_ne_nil b t) v
    simp only [pathEdges, List.countP_cons, List.head_cons,
      List.getLast_cons (List.cons_ne_nil b t)] at ih ⊢
    by_cases hva : v = a
    · subst hva
      have hvb : v ≠ b := hab
      have hvl : v ≠ (b :: t).getLast (List.cons_ne_nil b t) :=
        fun h ↦ ha_not (h ▸ List.getLast_mem _)
      have hmem : v ∈ v :: b :: t := List.mem_cons_self ..
      simp only [ha_not, hvb, hvl, hmem, ↓reduceIte, Sym2.mem_iff, true_or, decide_true] at ih ⊢
      omega
    · by_cases hvb : v = b
      · subst hvb
        have hmem1 : v ∈ v :: t := List.mem_cons_self ..
        have hmem2 : v ∈ a :: v :: t := List.mem_cons_of_mem a hmem1
        simp only [hva, hmem1, hmem2, ↓reduceIte, Sym2.mem_iff, or_true, decide_true] at ih ⊢
        omega
      · have hnot : ¬(v ∈ s(a, b)) := by
          rw [Sym2.mem_iff]; exact not_or.mpr ⟨hva, hvb⟩
        have hmem_iff : (v ∈ a :: b :: t) ↔ (v ∈ b :: t) := by
          simp [List.mem_cons, hva]
        rw [if_congr hmem_iff rfl rfl]
        simp only [hva, hvb, hnot, ↓reduceIte, decide_false, Bool.false_eq_true] at ih ⊢
        omega

/-- A nonempty simple path in `G` represented by its vertex list. -/
structure ListPath (G : SimpleGraph V) where
  /-- The ordered list of distinct vertices visited along the path. -/
  verts : List V
  nodup : verts.Nodup
  two_le_length : 2 ≤ verts.length
  chain : verts.IsChain G.Adj

/-- `ListPath.ne_nil` for list-encoded paths and cycles. -/
lemma ListPath.ne_nil {G : SimpleGraph V} (p : ListPath G) : p.verts ≠ [] :=
  List.ne_nil_of_length_pos (by have := p.two_le_length; omega)

/-- `ListPath.head` for list-encoded paths and cycles. -/
@[expose] def ListPath.head {G : SimpleGraph V} (p : ListPath G) : V :=
  p.verts.head p.ne_nil

/-- `ListPath.last` for list-encoded paths and cycles. -/
@[expose] def ListPath.last {G : SimpleGraph V} (p : ListPath G) : V :=
  p.verts.getLast p.ne_nil

/-- Definitional equation for `ListPath.head`. -/
lemma ListPath.head_eq {G : SimpleGraph V} (p : ListPath G) :
    p.head = p.verts.head p.ne_nil := rfl

/-- Definitional equation for `ListPath.last`. -/
lemma ListPath.last_eq {G : SimpleGraph V} (p : ListPath G) :
    p.last = p.verts.getLast p.ne_nil := rfl

/-- `ListPath.head_mem` for list-encoded paths and cycles. -/
lemma ListPath.head_mem {G : SimpleGraph V} (p : ListPath G) : p.head ∈ p.verts :=
  List.head_mem p.ne_nil

/-- `ListPath.last_mem` for list-encoded paths and cycles. -/
lemma ListPath.last_mem {G : SimpleGraph V} (p : ListPath G) : p.last ∈ p.verts :=
  List.getLast_mem p.ne_nil

/-- `ListPath.head_ne_last` for list-encoded paths and cycles. -/
lemma ListPath.head_ne_last {G : SimpleGraph V} (p : ListPath G) : p.head ≠ p.last := by
  cases h : p.verts with
  | nil => exact absurd h p.ne_nil
  | cons a t =>
    cases ht : t with
    | nil =>
      have := p.two_le_length; simp [h, ht] at this
    | cons b r =>
      have hnd := p.nodup
      rw [h, ht, List.nodup_cons] at hnd
      intro heq
      simp only [ListPath.head, ListPath.last, h, ht, List.head_cons,
        List.getLast_cons (List.cons_ne_nil b r)] at heq
      exact hnd.1 (heq ▸ List.getLast_mem (List.cons_ne_nil b r))

/-- `ListPath.edges` for list-encoded paths and cycles. -/
@[expose] def ListPath.edges {G : SimpleGraph V} (p : ListPath G) : List (Sym2 V) :=
  pathEdges p.verts

/-- `ListPath.edgeSet` for list-encoded paths and cycles. -/
@[expose] def ListPath.edgeSet {G : SimpleGraph V} (p : ListPath G) : Set (Sym2 V) :=
  {e | e ∈ p.edges}

/-- `ListPath.edges_nodup` for list-encoded paths and cycles. -/
lemma ListPath.edges_nodup {G : SimpleGraph V} (p : ListPath G) : p.edges.Nodup :=
  nodup_pathEdges p.nodup

/-- `ListPath.edges_ne_nil` for list-encoded paths and cycles. -/
lemma ListPath.edges_ne_nil {G : SimpleGraph V} (p : ListPath G) : p.edges ≠ [] := by
  cases h : p.verts with
  | nil => exact absurd h p.ne_nil
  | cons a t =>
    cases ht : t with
    | nil => have := p.two_le_length; simp [h, ht] at this
    | cons b r => simp [ListPath.edges, h, ht, pathEdges]

/-- `ListPath.edgeSet_nonempty` for list-encoded paths and cycles. -/
lemma ListPath.edgeSet_nonempty {G : SimpleGraph V} (p : ListPath G) :
    p.edgeSet.Nonempty := by
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ p.edges_ne_nil
  exact ⟨e, he⟩

/-- `ListPath.reverse` for list-encoded paths and cycles. -/
@[expose] def ListPath.reverse {G : SimpleGraph V} (p : ListPath G) : ListPath G where
  verts := p.verts.reverse
  nodup := List.nodup_reverse.mpr p.nodup
  two_le_length := by simpa using p.two_le_length
  chain := isChain_reverse_symm (fun _ _ h ↦ h.symm) p.chain

/-- `ListPath.reverse_edgeSet` for list-encoded paths and cycles. -/
lemma ListPath.reverse_edgeSet {G : SimpleGraph V} (p : ListPath G) :
    p.reverse.edgeSet = p.edgeSet := by
  ext e
  simp [ListPath.edgeSet, ListPath.edges, ListPath.reverse, pathEdges_reverse]

/-- `ListPath.reverse_head` for list-encoded paths and cycles. -/
lemma ListPath.reverse_head {G : SimpleGraph V} (p : ListPath G) :
    p.reverse.head = p.last := by
  simp [ListPath.head, ListPath.last, ListPath.reverse]

/-- `ListPath.reverse_last` for list-encoded paths and cycles. -/
lemma ListPath.reverse_last {G : SimpleGraph V} (p : ListPath G) :
    p.reverse.last = p.head := by
  simp [ListPath.head, ListPath.last, ListPath.reverse]

/-- A simple cycle in `G` represented by its cyclic list of distinct vertices. -/
structure ListCycle (G : SimpleGraph V) where
  /-- The cyclic ordered list of distinct vertices around the cycle. -/
  verts : List V
  nodup : verts.Nodup
  three_le_length : 3 ≤ verts.length
  chain : verts.IsChain G.Adj
  close_adj :
    G.Adj (verts.getLast (List.ne_nil_of_length_pos (by omega)))
      (verts.head (List.ne_nil_of_length_pos (by omega)))

/-- `ListCycle.ne_nil` for list-encoded paths and cycles. -/
lemma ListCycle.ne_nil {G : SimpleGraph V} (c : ListCycle G) : c.verts ≠ [] :=
  List.ne_nil_of_length_pos (by have := c.three_le_length; omega)

/-- `ListCycle.head` for list-encoded paths and cycles. -/
@[expose] def ListCycle.head {G : SimpleGraph V} (c : ListCycle G) : V :=
  c.verts.head c.ne_nil

/-- `ListCycle.last` for list-encoded paths and cycles. -/
@[expose] def ListCycle.last {G : SimpleGraph V} (c : ListCycle G) : V :=
  c.verts.getLast c.ne_nil

/-- `ListCycle.edges` for list-encoded paths and cycles. -/
@[expose] def ListCycle.edges {G : SimpleGraph V} (c : ListCycle G) : List (Sym2 V) :=
  s(c.last, c.head) :: pathEdges c.verts

/-- `ListCycle.edgeSet` for list-encoded paths and cycles. -/
@[expose] def ListCycle.edgeSet {G : SimpleGraph V} (c : ListCycle G) : Set (Sym2 V) :=
  {e | e ∈ c.edges}

/-- `ListCycle.edges_nodup` for list-encoded paths and cycles. -/
lemma ListCycle.edges_nodup {G : SimpleGraph V} (c : ListCycle G) : c.edges.Nodup := by
  rw [ListCycle.edges, List.nodup_cons]
  exact ⟨getLast_head_not_mem_pathEdges c.nodup c.three_le_length, nodup_pathEdges c.nodup⟩

/-- `ListCycle.edgeSet_nonempty` for list-encoded paths and cycles. -/
lemma ListCycle.edgeSet_nonempty {G : SimpleGraph V} (c : ListCycle G) :
    c.edgeSet.Nonempty :=
  ⟨s(c.last, c.head), by simp [ListCycle.edgeSet, ListCycle.edges]⟩

/-- `ListCycle.head_ne_last` for list-encoded paths and cycles. -/
lemma ListCycle.head_ne_last {G : SimpleGraph V} (c : ListCycle G) : c.head ≠ c.last :=
  (G.ne_of_adj c.close_adj).symm

/-- A nonempty simple path or simple cycle in `G`. -/
abbrev ListPart (G : SimpleGraph V) := ListPath G ⊕ ListCycle G

/-- `ListPart.verts` for list-encoded paths and cycles. -/
@[expose] def ListPart.verts {G : SimpleGraph V} : ListPart G → List V
  | .inl p => p.verts
  | .inr c => c.verts

/-- `ListPart.edges` for list-encoded paths and cycles. -/
@[expose] def ListPart.edges {G : SimpleGraph V} : ListPart G → List (Sym2 V)
  | .inl p => p.edges
  | .inr c => c.edges

/-- `ListPart.edges` on a path part. -/
@[simp] lemma ListPart.edges_inl {G : SimpleGraph V} (p : ListPath G) :
    ListPart.edges (.inl p) = p.edges := rfl

/-- `ListPart.edges` on a cycle part. -/
@[simp] lemma ListPart.edges_inr {G : SimpleGraph V} (c : ListCycle G) :
    ListPart.edges (.inr c) = c.edges := rfl

/-- `ListPart.edgeSet` for list-encoded paths and cycles. -/
@[expose] def ListPart.edgeSet {G : SimpleGraph V} (q : ListPart G) : Set (Sym2 V) :=
  {e | e ∈ q.edges}

/-- Membership characterization of `ListPart.edgeSet`. -/
@[simp] lemma ListPart.mem_edgeSet {G : SimpleGraph V} (q : ListPart G) (e : Sym2 V) :
    e ∈ q.edgeSet ↔ e ∈ q.edges := Iff.rfl

/-- `ListPart.edges_nodup` for list-encoded paths and cycles. -/
lemma ListPart.edges_nodup {G : SimpleGraph V} : ∀ q : ListPart G, q.edges.Nodup
  | .inl p => p.edges_nodup
  | .inr c => c.edges_nodup

/-- `ListPart.edgeSet_nonempty` for list-encoded paths and cycles. -/
lemma ListPart.edgeSet_nonempty {G : SimpleGraph V} :
    ∀ q : ListPart G, q.edgeSet.Nonempty
  | .inl p => p.edgeSet_nonempty
  | .inr c => c.edgeSet_nonempty

/-- `ListPart.edges_subset_edgeSet` for list-encoded paths and cycles. -/
lemma ListPart.edges_subset_edgeSet {G : SimpleGraph V} :
    ∀ (q : ListPart G) {e : Sym2 V}, e ∈ q.edges → e ∈ G.edgeSet
  | .inl p, _, he => pathEdges_subset_edgeSet p.chain he
  | .inr c, _, he => by
    simp only [ListPart.edges, ListCycle.edges, List.mem_cons] at he
    rcases he with rfl | he
    · exact c.close_adj
    · exact pathEdges_subset_edgeSet c.chain he

/-- `ListPart.endAt` for list-encoded paths and cycles. -/
@[expose] def ListPart.endAt [DecidableEq V] {G : SimpleGraph V} (q : ListPart G) (v : V) : ℕ :=
  match q with
  | .inl p => (if v = p.head then 1 else 0) + (if v = p.last then 1 else 0)
  | .inr _ => 0

/-- `ListPart.endAt` on a path part. -/
@[simp] lemma ListPart.endAt_inl [DecidableEq V] {G : SimpleGraph V} (p : ListPath G) (v : V) :
    ListPart.endAt (.inl p) v =
      (if v = p.head then 1 else 0) + (if v = p.last then 1 else 0) := rfl

/-- `ListPart.endAt` on a cycle part is `0`. -/
@[simp] lemma ListPart.endAt_inr [DecidableEq V] {G : SimpleGraph V} (c : ListCycle G) (v : V) :
    ListPart.endAt (.inr c) v = 0 := rfl

/-- `ListPart.countP_incident_add_endAt` for list-encoded paths and cycles. -/
lemma ListPart.countP_incident_add_endAt [DecidableEq V] {G : SimpleGraph V}
    (q : ListPart G) (v : V) :
    q.edges.countP (fun e ↦ decide (v ∈ e)) + q.endAt v =
      if v ∈ q.verts then 2 else 0 := by
  cases q with
  | inl p =>
    change (pathEdges p.verts).countP (fun e ↦ decide (v ∈ e)) +
        ((if v = p.head then 1 else 0) + (if v = p.last then 1 else 0)) =
      if v ∈ p.verts then 2 else 0
    rw [← Nat.add_assoc]
    exact countP_incident_pathEdges p.verts p.nodup p.ne_nil v
  | inr c =>
    change (s(c.last, c.head) :: pathEdges c.verts).countP (fun e ↦ decide (v ∈ e)) + 0 =
      if v ∈ c.verts then 2 else 0
    have hnd := countP_incident_pathEdges c.verts c.nodup c.ne_nil v
    change (pathEdges c.verts).countP (fun e ↦ decide (v ∈ e)) +
        (if v = c.head then 1 else 0) + (if v = c.last then 1 else 0) =
      if v ∈ c.verts then 2 else 0 at hnd
    have hne : c.head ≠ c.last := c.head_ne_last
    rw [Nat.add_zero, List.countP_cons]
    by_cases h1 : v = c.head
    · rw [h1] at hnd ⊢
      have hmem : c.head ∈ s(c.last, c.head) := Sym2.mem_iff.mpr (Or.inr rfl)
      simp only [hmem, decide_true, hne, ↓reduceIte] at hnd ⊢
      omega
    · by_cases h2 : v = c.last
      · rw [h2] at hnd ⊢
        have hmem : c.last ∈ s(c.last, c.head) := Sym2.mem_iff.mpr (Or.inl rfl)
        simp only [hmem, decide_true, hne.symm, ↓reduceIte] at hnd ⊢
        omega
      · have hnot : ¬(v ∈ s(c.last, c.head)) := by
          rw [Sym2.mem_iff]; exact not_or.mpr ⟨h2, h1⟩
        simp only [hnot, decide_false, Bool.false_eq_true, h1, h2, ↓reduceIte] at hnd ⊢
        omega

end ListPathsCycles

/-! ### 2. Bridge Between List-Encoded Parts and `SimpleGraph.Walk` -/

section WalkBridge

variable {V : Type*}

private def walkOfChain {G : SimpleGraph V} :
    ∀ (l : List V) (hl : l ≠ []) (_hch : l.IsChain G.Adj),
      G.Walk (l.head hl) (l.getLast hl)
  | [], hl, _ => absurd rfl hl
  | [_], _, _ => .nil
  | _ :: b :: t, _, hch =>
    .cons (List.isChain_cons_cons.mp hch).1
      (walkOfChain (b :: t) (List.cons_ne_nil b t) (List.isChain_cons_cons.mp hch).2)

private lemma walkOfChain_support {G : SimpleGraph V} :
    ∀ (l : List V) (hl : l ≠ []) (hch : l.IsChain G.Adj),
      (walkOfChain l hl hch).support = l
  | [], hl, _ => absurd rfl hl
  | [_], _, _ => rfl
  | a :: b :: t, _, hch => by
    change a :: (walkOfChain (b :: t) (List.cons_ne_nil b t)
      (List.isChain_cons_cons.mp hch).2).support = a :: b :: t
    rw [walkOfChain_support (b :: t) (List.cons_ne_nil b t) (List.isChain_cons_cons.mp hch).2]

private lemma walkOfChain_edges {G : SimpleGraph V} :
    ∀ (l : List V) (hl : l ≠ []) (hch : l.IsChain G.Adj),
      (walkOfChain l hl hch).edges = pathEdges l
  | [], hl, _ => absurd rfl hl
  | [_], _, _ => rfl
  | a :: b :: t, _, hch => by
    change s(a, b) :: (walkOfChain (b :: t) (List.cons_ne_nil b t)
      (List.isChain_cons_cons.mp hch).2).edges = s(a, b) :: pathEdges (b :: t)
    rw [walkOfChain_edges (b :: t) (List.cons_ne_nil b t) (List.isChain_cons_cons.mp hch).2]

/-- `ListPath.toWalk` for list-encoded paths and cycles. -/
lemma ListPath.toWalk {G : SimpleGraph V} (p : ListPath G) :
    ∃ (u v : V) (w : G.Walk u v), w.IsPath ∧ w.edgeSet = p.edgeSet := by
  refine ⟨p.verts.head p.ne_nil, p.verts.getLast p.ne_nil,
    walkOfChain p.verts p.ne_nil p.chain, ?_, ?_⟩
  · rw [Walk.isPath_def, walkOfChain_support]
    exact p.nodup
  · ext e
    rw [Walk.mem_edgeSet, walkOfChain_edges]
    rfl

/-- `ListCycle.toWalk` for list-encoded paths and cycles. -/
lemma ListCycle.toWalk {G : SimpleGraph V} (c : ListCycle G) :
    ∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ w.edgeSet = c.edgeSet := by
  let q : G.Walk (c.verts.head c.ne_nil) (c.verts.getLast c.ne_nil) :=
    walkOfChain c.verts c.ne_nil c.chain
  let w : G.Walk (c.verts.getLast c.ne_nil) (c.verts.getLast c.ne_nil) :=
    .cons c.close_adj q
  refine ⟨c.verts.getLast c.ne_nil, w, ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Walk.isTrail_def]
      change (s(c.verts.getLast c.ne_nil, c.verts.head c.ne_nil) :: q.edges).Nodup
      dsimp only [q]
      rw [walkOfChain_edges]
      exact c.edges_nodup
    · dsimp only [w]
      exact fun h ↦ by cases h
    · change (c.verts.getLast c.ne_nil :: q.support).tail.Nodup
      dsimp only [q]
      rw [List.tail_cons, walkOfChain_support]
      exact c.nodup
  · ext e
    rw [Walk.mem_edgeSet]
    change e ∈ s(c.verts.getLast c.ne_nil, c.verts.head c.ne_nil) :: q.edges ↔ e ∈ c.edges
    dsimp only [q]
    rw [walkOfChain_edges]
    rfl

/-- `ListPart.toWalk` for list-encoded paths and cycles. -/
lemma ListPart.toWalk {G : SimpleGraph V} (q : ListPart G) :
    q.edgeSet.Nonempty ∧
      ((∃ (u v : V) (w : G.Walk u v), w.IsPath ∧ w.edgeSet = q.edgeSet) ∨
       (∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ w.edgeSet = q.edgeSet)) := by
  refine ⟨q.edgeSet_nonempty, ?_⟩
  cases q with
  | inl p => exact Or.inl p.toWalk
  | inr c => exact Or.inr c.toWalk

private lemma walk_support_isChain {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v), w.support.IsChain G.Adj
  | _, _, .nil => by simp
  | u, _, .cons (v := y) hadj q => by
    rw [Walk.support_cons]
    have hq := walk_support_isChain q
    cases hqs : q.support with
    | nil => exact absurd hqs (Walk.support_ne_nil q)
    | cons z r =>
      have hzy : z = y := by
        have hhd := Walk.head_support q
        simp only [hqs, List.head_cons] at hhd
        exact hhd
      rw [hzy] at hqs ⊢
      rw [hqs] at hq
      exact List.isChain_cons_cons.mpr ⟨hadj, hq⟩

private lemma walk_edges_eq_pathEdges_support {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v), w.edges = pathEdges w.support
  | _, _, .nil => rfl
  | _, _, .cons (v := y) _ q => by
    rw [Walk.edges_cons, Walk.support_cons, walk_edges_eq_pathEdges_support q]
    cases hqs : q.support with
    | nil => exact absurd hqs (Walk.support_ne_nil q)
    | cons z r =>
      have hzy : z = y := by
        have hhd := Walk.head_support q
        simp only [hqs, List.head_cons] at hhd
        exact hhd
      subst hzy
      rfl

/-- `ofPathWalk` for list-encoded paths and cycles. -/
def ofPathWalk {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (hp : p.IsPath) (hne : p.edgeSet.Nonempty) : ListPath G where
  verts := p.support
  nodup := hp.support_nodup
  two_le_length := by
    have hlen : 1 ≤ p.length := by
      cases p with
      | nil => simp at hne
      | cons _ _ => simp
    have := Walk.length_support p
    omega
  chain := walk_support_isChain p

/-- `ofPathWalk_edgeSet` for list-encoded paths and cycles. -/
lemma ofPathWalk_edgeSet {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (hp : p.IsPath) (hne : p.edgeSet.Nonempty) :
    (ofPathWalk p hp hne).edgeSet = p.edgeSet := by
  ext e
  simp [ofPathWalk, ListPath.edgeSet, ListPath.edges, ← walk_edges_eq_pathEdges_support]

/-- The first vertex of `ofPathWalk p hp hne` is the start vertex `u`. -/
lemma ofPathWalk_head {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (hp : p.IsPath) (hne : p.edgeSet.Nonempty) :
    (ofPathWalk p hp hne).head = u := by
  simp [ofPathWalk, ListPath.head]

/-- The last vertex of `ofPathWalk p hp hne` is the end vertex `v`. -/
lemma ofPathWalk_last {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (hp : p.IsPath) (hne : p.edgeSet.Nonempty) :
    (ofPathWalk p hp hne).last = v := by
  simp [ofPathWalk, ListPath.last]

/-- `ofCycleWalk` for list-encoded paths and cycles. -/
def ofCycleWalk {G : SimpleGraph V} {u : V} (c : G.Walk u u)
    (hc : c.IsCycle) : ListCycle G :=
  match c, hc with
  | .nil, hc => absurd rfl hc.ne_nil
  | .cons (v := y) hadj q, hc =>
    { verts := q.support
      nodup := by simpa [Walk.support_cons] using hc.support_nodup
      three_le_length := by
        have h3 := hc.three_le_length
        simp only [Walk.length_cons, Walk.length_support] at h3 ⊢
        omega
      chain := walk_support_isChain q
      close_adj := by
        have hhead : q.support.head (Walk.support_ne_nil q) = y := by simp
        have hlast : q.support.getLast (Walk.support_ne_nil q) = u := by simp
        simpa [hhead, hlast] using hadj }

/-- `ofCycleWalk_edgeSet` for list-encoded paths and cycles. -/
lemma ofCycleWalk_edgeSet {G : SimpleGraph V} {u : V} (c : G.Walk u u)
    (hc : c.IsCycle) : (ofCycleWalk c hc).edgeSet = c.edgeSet := by
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | @cons _ y _ hadj q =>
    ext e
    simp only [ofCycleWalk, ListCycle.edgeSet, ListCycle.edges, ListCycle.head, ListCycle.last,
      Walk.mem_edgeSet, Walk.edges_cons, Set.mem_ofPred_eq, List.mem_cons]
    have hhead : q.support.head (Walk.support_ne_nil q) = y := by simp
    have hlast : q.support.getLast (Walk.support_ne_nil q) = u := by simp
    rw [hhead, hlast, ← walk_edges_eq_pathEdges_support]

end WalkBridge

section PathOpsAndParity

variable {V : Type*}

/-- Lift a `ListPath` along a subgraph inclusion `G ≤ G₁`. -/
@[expose] def ListPath.mapLe {G G₁ : SimpleGraph V} (hle : G ≤ G₁) (p : ListPath G) :
    ListPath G₁ where
  verts := p.verts
  nodup := p.nodup
  two_le_length := p.two_le_length
  chain := p.chain.imp (fun _ _ h ↦ hle h)

/-- Lift a `ListCycle` along a subgraph inclusion `G ≤ G₁`. -/
@[expose] def ListCycle.mapLe {G G₁ : SimpleGraph V} (hle : G ≤ G₁) (c : ListCycle G) :
    ListCycle G₁ where
  verts := c.verts
  nodup := c.nodup
  three_le_length := c.three_le_length
  chain := c.chain.imp (fun _ _ h ↦ hle h)
  close_adj := hle c.close_adj

/-- Lift a `ListPart` along a subgraph inclusion `G ≤ G₁`. -/
@[expose] def ListPart.mapLe {G G₁ : SimpleGraph V} (hle : G ≤ G₁) : ListPart G → ListPart G₁
  | .inl p => .inl (p.mapLe hle)
  | .inr c => .inr (c.mapLe hle)

/-- `ListPart.mapLe` on a path part. -/
@[simp] lemma ListPart.mapLe_inl {G G₁ : SimpleGraph V} (hle : G ≤ G₁) (p : ListPath G) :
    ListPart.mapLe hle (.inl p) = .inl (p.mapLe hle) := rfl

/-- `ListPart.mapLe` on a cycle part. -/
@[simp] lemma ListPart.mapLe_inr {G G₁ : SimpleGraph V} (hle : G ≤ G₁) (c : ListCycle G) :
    ListPart.mapLe hle (.inr c) = .inr (c.mapLe hle) := rfl

/-- Lifting a `ListPart` along `G ≤ G₁` preserves its edge set. -/
@[simp] lemma ListPart.mapLe_edgeSet {G G₁ : SimpleGraph V} (hle : G ≤ G₁) (q : ListPart G) :
    (q.mapLe hle).edgeSet = q.edgeSet := by
  cases q <;> rfl

/-- Degree-parity accounting for a pairwise edge-disjoint family of paths and cycles in `G`:
the sum of `G.degree v` and path-endpoint multiplicities at `v` equals the uncovered degree at `v`
plus twice the number of parts visiting `v`. -/
lemma degree_add_endCount [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (parts : Fin k → ListPart G)
    (hdisj : Pairwise (fun i j ↦ Disjoint (parts i).edgeSet (parts j).edgeSet)) (v : V) :
    let H := G.deleteEdges (⋃ i, (parts i).edgeSet)
    let : DecidableRel H.Adj := Classical.decRel H.Adj
    G.degree v + ∑ i : Fin k, (parts i).endAt v =
      H.degree v + 2 * ∑ i : Fin k, (if v ∈ (parts i).verts then 1 else 0) := by
  classical
  intro H _
  have hdeg_eq : ∀ (K : SimpleGraph V) [DecidableRel K.Adj],
      K.degree v = (K.edgeFinset.filter (fun e ↦ v ∈ e)).card := by
    intro K _
    rw [← K.card_incidenceFinset_eq_degree v]
    congr 1
    ext e
    simp only [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, Set.mem_ofPred_eq,
      Finset.mem_filter, SimpleGraph.mem_edgeFinset, and_comm]
  have hpart_fin : ∀ i : Fin k,
      ((parts i).edges.toFinset.filter (fun e ↦ v ∈ e)).card =
        (parts i).edges.countP (fun e ↦ decide (v ∈ e)) := by
    intro i
    rw [List.countP_eq_length_filter]
    have hnd := (parts i).edges_nodup.filter (fun e ↦ decide (v ∈ e))
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext e
    simp
  have hG_part : G.edgeFinset.filter (fun e ↦ v ∈ e) =
      (H.edgeFinset.filter (fun e ↦ v ∈ e)) ∪
        Finset.univ.biUnion (fun i : Fin k ↦ (parts i).edges.toFinset.filter (fun e ↦ v ∈ e)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      SimpleGraph.mem_edgeFinset, List.mem_toFinset]
    constructor
    · intro ⟨heG, hve⟩
      by_cases hex : ∃ i : Fin k, e ∈ (parts i).edges
      · obtain ⟨i, hi⟩ := hex
        exact Or.inr ⟨i, hi, hve⟩
      · left
        refine ⟨?_, hve⟩
        rw [SimpleGraph.edgeSet_deleteEdges]
        exact ⟨heG, by simpa [ListPart.edgeSet] using hex⟩
    · rintro (⟨heH, hve⟩ | ⟨i, hi, hve⟩)
      · rw [SimpleGraph.edgeSet_deleteEdges] at heH
        exact ⟨heH.1, hve⟩
      · exact ⟨(parts i).edges_subset_edgeSet hi, hve⟩
  have hdisj_H : Disjoint (H.edgeFinset.filter (fun e ↦ v ∈ e))
      (Finset.univ.biUnion (fun i : Fin k ↦ (parts i).edges.toFinset.filter (fun e ↦ v ∈ e))) := by
    rw [Finset.disjoint_left]
    intro e heH heU
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at heH
    have heH' : e ∈ H.edgeSet := heH.1
    rw [SimpleGraph.edgeSet_deleteEdges] at heH'
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, List.mem_toFinset,
      true_and] at heU
    obtain ⟨i, hi, _⟩ := heU
    exact heH'.2 (Set.mem_iUnion.mpr ⟨i, hi⟩)
  have hdisj_parts : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k))
      (fun i ↦ (parts i).edges.toFinset.filter (fun e ↦ v ∈ e)) := by
    intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e hi hj
    simp only [Finset.mem_filter, List.mem_toFinset] at hi hj
    exact Set.disjoint_left.mp (hdisj hij) hi.1 hj.1
  rw [hdeg_eq G, hdeg_eq H, hG_part, Finset.card_union_of_disjoint hdisj_H,
    Finset.card_biUnion hdisj_parts]
  simp_rw [hpart_fin]
  rw [Nat.add_assoc, ← Finset.sum_add_distrib]
  congr 1
  rw [two_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(parts i).countP_incident_add_endAt v]
  split_ifs <;> omega

/-- A path `p` contains `x` internally if `x` lies in `p.verts` and is neither endpoint. -/
@[expose] def isInternal {G : SimpleGraph V} (p : ListPath G) (x : V) : Prop :=
  x ∈ p.verts ∧ x ≠ p.head ∧ x ≠ p.last

/-- `ListPath.split_internal` for list-encoded paths and cycles. -/
lemma ListPath.split_internal {G : SimpleGraph V} {p : ListPath G} {x : V}
    (hx : isInternal p x) :
    ∃ (l r : List V), l ≠ [] ∧ r ≠ [] ∧ p.verts = l ++ x :: r := by
  obtain ⟨l, r, hlr⟩ := List.append_of_mem hx.1
  refine ⟨l, r, ?_, ?_, hlr⟩
  · intro hl
    apply hx.2.1
    simp [ListPath.head, hlr, hl]
  · intro hr
    apply hx.2.2
    simp [ListPath.last, hlr, hr]

/-- Flip the left and/or right half of an internal split `p.verts = l ++ x :: r`, producing a
simple path in a supergraph `G₁ ≥ G`. -/
def flipSplitPath {G G₁ : SimpleGraph V} (hle : G ≤ G₁) {p : ListPath G} {x : V}
    {l r : List V} (hl : l ≠ []) (hr : r ≠ []) (hlr : p.verts = l ++ x :: r)
    (bL bR : Bool)
    (hL : bL = true → G₁.Adj x (l.head hl))
    (hR : bR = true → G₁.Adj x (r.getLast hr)) : ListPath G₁ :=
  let L' := if bL then l.reverse else l
  let R' := if bR then r.reverse else r
  have hnd_p : (l ++ x :: r).Nodup := hlr ▸ p.nodup
  have hnd_l : l.Nodup := (List.nodup_append.mp hnd_p).1
  have hnd_xr : (x :: r).Nodup := (List.nodup_append.mp hnd_p).2.1
  have hnd_r : r.Nodup := (List.nodup_cons.mp hnd_xr).2
  have hxr : x ∉ r := (List.nodup_cons.mp hnd_xr).1
  have hdisj_lxr : ∀ a ∈ l, ∀ b ∈ x :: r, a ≠ b := (List.nodup_append.mp hnd_p).2.2
  have hch_p : (l ++ x :: r).IsChain G.Adj := hlr ▸ p.chain
  have hch_lx : (l ++ [x]).IsChain G.Adj := (isChain_append_cons.mp hch_p).1
  have hch_xr : (x :: r).IsChain G.Adj := (isChain_append_cons.mp hch_p).2
  have hch_l : l.IsChain G.Adj := (isChain_append_singleton hl).mp hch_lx |>.1
  have hadj_lx : G.Adj (l.getLast hl) x := (isChain_append_singleton hl).mp hch_lx |>.2
  have hch_r : r.IsChain G.Adj := by
    cases r with
    | nil => exact absurd rfl hr
    | cons y t => exact (List.isChain_cons_cons.mp hch_xr).2
  have hadj_xr : G.Adj x (r.head hr) := by
    cases r with
    | nil => exact absurd rfl hr
    | cons y t => exact (List.isChain_cons_cons.mp hch_xr).1
  { verts := L' ++ x :: R'
    nodup := by
      rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · cases bL <;> simp [L', hnd_l, List.nodup_reverse]
      · rw [List.nodup_cons]
        cases bR <;> simp [R', hnd_r, hxr, List.nodup_reverse]
      · intro a haL b haR
        have ha_l : a ∈ l := by cases bL <;> simpa [L'] using haL
        have hb_xr : b ∈ x :: r := by
          simp only [List.mem_cons] at haR ⊢
          rcases haR with rfl | haR
          · exact Or.inl rfl
          · right; cases bR <;> simpa [R'] using haR
        exact hdisj_lxr a ha_l b hb_xr
    two_le_length := by
      have hl1 : 1 ≤ l.length := List.length_pos_of_ne_nil hl
      have hr1 : 1 ≤ r.length := List.length_pos_of_ne_nil hr
      have hLlen : L'.length = l.length := by cases bL <;> simp [L']
      have hRlen : R'.length = r.length := by cases bR <;> simp [R']
      simp only [List.length_append, List.length_cons, hLlen, hRlen]
      omega
    chain := by
      rw [isChain_append_cons]
      constructor
      · have hLne : L' ≠ [] := by cases bL <;> simp [L', hl]
        rw [isChain_append_singleton hLne]
        cases bL
        · exact ⟨hch_l.imp (fun _ _ h ↦ hle h), hle hadj_lx⟩
        · refine ⟨isChain_reverse_symm (fun _ _ h ↦ h.symm) (hch_l.imp (fun _ _ h ↦ hle h)), ?_⟩
          have hlast : l.reverse.getLast (by simpa using hl) = l.head hl := by simp
          simpa [L', hlast] using (hL rfl).symm
      · cases bR
        · exact hch_xr.imp (fun _ _ h ↦ hle h)
        · have hRrev : r.reverse ≠ [] := by simpa using hr
          cases hrv : r.reverse with
          | nil => exact absurd hrv hRrev
          | cons z t =>
            have hz : z = r.getLast hr := by
              have h1 : r.reverse.head hRrev = r.getLast hr := by simp
              simpa [hrv] using h1
            dsimp only [R']
            simp only [↓reduceIte]
            rw [hrv, List.isChain_cons_cons]
            refine ⟨hz ▸ hR rfl, ?_⟩
            have := isChain_reverse_symm (fun _ _ h ↦ h.symm) (hch_r.imp (fun _ _ h ↦ hle h))
            rwa [hrv] at this }

/-- `mem_edges_flipSplitPath` for list-encoded paths and cycles. -/
lemma mem_edges_flipSplitPath {G G₁ : SimpleGraph V} (hle : G ≤ G₁) {p : ListPath G}
    {x : V} {l r : List V} (hl : l ≠ []) (hr : r ≠ []) (hlr : p.verts = l ++ x :: r)
    (bL bR : Bool) (hL : bL = true → G₁.Adj x (l.head hl))
    (hR : bR = true → G₁.Adj x (r.getLast hr)) (e : Sym2 V) :
    e ∈ (flipSplitPath hle hl hr hlr bL bR hL hR).edges ↔
      e ∈ pathEdges l ∨ e ∈ pathEdges r ∨
      e = s(x, if bL then l.head hl else l.getLast hl) ∨
      e = s(x, if bR then r.getLast hr else r.head hr) := by
  let L' := if bL then l.reverse else l
  let R' := if bR then r.reverse else r
  have hLne : L' ≠ [] := by cases bL <;> simp [L', hl]
  have hRne : R' ≠ [] := by cases bR <;> simp [R', hr]
  have h1 : (flipSplitPath hle hl hr hlr bL bR hL hR).edges =
      pathEdges L' ++ [s(L'.getLast hLne, x)] ++ pathEdges (x :: R') := by
    change pathEdges (L' ++ x :: R') = _
    rw [pathEdges_append_cons, pathEdges_append_singleton L' hLne x]
  have h2_gen : ∀ (t : List V) (ht : t ≠ []),
      pathEdges (x :: t) = s(x, t.head ht) :: pathEdges t := by
    intro t ht
    cases t with
    | nil => exact absurd rfl ht
    | cons y s => rfl
  have h2 := h2_gen R' hRne
  have hLedges : e ∈ pathEdges L' ↔ e ∈ pathEdges l := by
    cases bL <;> simp [L', pathEdges_reverse]
  have hRedges : e ∈ pathEdges R' ↔ e ∈ pathEdges r := by
    cases bR <;> simp [R', pathEdges_reverse]
  have hLlast : L'.getLast hLne = if bL then l.head hl else l.getLast hl := by
    cases bL <;> simp [L']
  have hRhead : R'.head hRne = if bR then r.getLast hr else r.head hr := by
    cases bR <;> simp [R']
  rw [h1, h2]
  simp only [List.mem_append, List.mem_cons, hLedges, hRedges, hLlast, hRhead]
  rw [Sym2.eq_swap (a := if bL then l.head hl else l.getLast hl) (b := x)]
  tauto

/-- `flipSplitPath_head` for list-encoded paths and cycles. -/
lemma flipSplitPath_head {G G₁ : SimpleGraph V} (hle : G ≤ G₁) {p : ListPath G}
    {x : V} {l r : List V} (hl : l ≠ []) (hr : r ≠ []) (hlr : p.verts = l ++ x :: r)
    (bL bR : Bool) (hL : bL = true → G₁.Adj x (l.head hl))
    (hR : bR = true → G₁.Adj x (r.getLast hr)) :
    (flipSplitPath hle hl hr hlr bL bR hL hR).head =
      if bL then l.getLast hl else l.head hl := by
  let L' := if bL then l.reverse else l
  let R' := if bR then r.reverse else r
  have hLne : L' ≠ [] := by cases bL <;> simp [L', hl]
  have hv : (flipSplitPath hle hl hr hlr bL bR hL hR).verts = L' ++ x :: R' := rfl
  simp only [ListPath.head, hv, List.head_append_of_ne_nil hLne]
  cases bL <;> simp [L']

/-- `flipSplitPath_last` for list-encoded paths and cycles. -/
lemma flipSplitPath_last {G G₁ : SimpleGraph V} (hle : G ≤ G₁) {p : ListPath G}
    {x : V} {l r : List V} (hl : l ≠ []) (hr : r ≠ []) (hlr : p.verts = l ++ x :: r)
    (bL bR : Bool) (hL : bL = true → G₁.Adj x (l.head hl))
    (hR : bR = true → G₁.Adj x (r.getLast hr)) :
    (flipSplitPath hle hl hr hlr bL bR hL hR).last =
      if bR then r.head hr else r.getLast hr := by
  let L' := if bL then l.reverse else l
  let R' := if bR then r.reverse else r
  have hRne : R' ≠ [] := by cases bR <;> simp [R', hr]
  have hv : (flipSplitPath hle hl hr hlr bL bR hL hR).verts = L' ++ x :: R' := rfl
  simp only [ListPath.last, hv, List.getLast_append_of_ne_nil _ (List.cons_ne_nil x R'),
    List.getLast_cons hRne]
  cases bR <;> simp [R']

/-- Extend a simple path `p` by prepending `x ∉ p.verts` adjacent to `p.head`. -/
def ListPath.prepend {G : SimpleGraph V} (p : ListPath G) (x : V)
    (hx : x ∉ p.verts) (hadj : G.Adj x p.head) : ListPath G where
  verts := x :: p.verts
  nodup := List.nodup_cons.mpr ⟨hx, p.nodup⟩
  two_le_length := by have := p.two_le_length; simp; omega
  chain := by
    cases hv : p.verts with
    | nil => exact absurd hv p.ne_nil
    | cons a t =>
      have hch := p.chain; rw [hv] at hch
      have ha : p.head = a := by simp [ListPath.head, hv]
      exact List.isChain_cons_cons.mpr ⟨ha ▸ hadj, hch⟩

/-- `ListPath.prepend_edgeSet` for list-encoded paths and cycles. -/
lemma ListPath.prepend_edgeSet {G : SimpleGraph V} (p : ListPath G) (x : V)
    (hx : x ∉ p.verts) (hadj : G.Adj x p.head) :
    (p.prepend x hx hadj).edgeSet = insert s(x, p.head) p.edgeSet := by
  ext e
  simp only [ListPath.edgeSet, ListPath.edges, ListPath.prepend, Set.mem_insert_iff,
    Set.mem_ofPred_eq]
  cases hv : p.verts with
  | nil => exact absurd hv p.ne_nil
  | cons a t =>
    have ha : p.head = a := by simp [ListPath.head, hv]
    simp [pathEdges, ha]

/-- `ListPath.prepend_head` for list-encoded paths and cycles. -/
lemma ListPath.prepend_head {G : SimpleGraph V} (p : ListPath G) (x : V)
    (hx : x ∉ p.verts) (hadj : G.Adj x p.head) : (p.prepend x hx hadj).head = x := by
  simp [ListPath.head, ListPath.prepend]

/-- `ListPath.prepend_last` for list-encoded paths and cycles. -/
lemma ListPath.prepend_last {G : SimpleGraph V} (p : ListPath G) (x : V)
    (hx : x ∉ p.verts) (hadj : G.Adj x p.head) : (p.prepend x hx hadj).last = p.last := by
  simp [ListPath.last, ListPath.prepend, List.getLast_cons p.ne_nil]

/-- Extend a simple path `p` by appending `x ∉ p.verts` adjacent to `p.last`. -/
def ListPath.appendVert {G : SimpleGraph V} (p : ListPath G) (x : V)
    (hx : x ∉ p.verts) (hadj : G.Adj p.last x) : ListPath G where
  verts := p.verts ++ [x]
  nodup := List.nodup_append.mpr ⟨p.nodup, List.nodup_singleton x,
    fun a ha b hb hab ↦ hx ((hab.trans (List.mem_singleton.mp hb)) ▸ ha)⟩
  two_le_length := by have := p.two_le_length; simp; omega
  chain := (isChain_append_singleton p.ne_nil).mpr ⟨p.chain, hadj⟩

/-- `ListPath.appendVert_edgeSet` for list-encoded paths and cycles. -/
lemma ListPath.appendVert_edgeSet {G : SimpleGraph V} (p : ListPath G) (x : V)
    (hx : x ∉ p.verts) (hadj : G.Adj p.last x) :
    (p.appendVert x hx hadj).edgeSet = insert s(x, p.last) p.edgeSet := by
  ext e
  simp only [ListPath.edgeSet, ListPath.edges, ListPath.appendVert, Set.mem_insert_iff,
    Set.mem_ofPred_eq, pathEdges_append_singleton p.verts p.ne_nil x, List.mem_append,
    List.mem_singleton]
  change e ∈ pathEdges p.verts ∨ e = s(p.last, x) ↔ e = s(x, p.last) ∨ e ∈ pathEdges p.verts
  rw [Sym2.eq_swap (a := p.last) (b := x)]
  tauto

/-- `ListPath.appendVert_head` for list-encoded paths and cycles. -/
lemma ListPath.appendVert_head {G : SimpleGraph V} (p : ListPath G) (x : V)
    (hx : x ∉ p.verts) (hadj : G.Adj p.last x) : (p.appendVert x hx hadj).head = p.head := by
  simp [ListPath.head, ListPath.appendVert, List.head_append_of_ne_nil p.ne_nil]

/-- `ListPath.appendVert_last` for list-encoded paths and cycles. -/
lemma ListPath.appendVert_last {G : SimpleGraph V} (p : ListPath G) (x : V)
    (hx : x ∉ p.verts) (hadj : G.Adj p.last x) : (p.appendVert x hx hadj).last = x := by
  simp [ListPath.last, ListPath.appendVert]

/-- Close a simple path `p` (with `s(p.last, p.head) ∉ p.edges`) into a simple cycle. -/
def ListPath.closeCycle {G : SimpleGraph V} (p : ListPath G)
    (hadj : G.Adj p.last p.head) (hnot : s(p.last, p.head) ∉ p.edges) : ListCycle G where
  verts := p.verts
  nodup := p.nodup
  three_le_length := by
    have h2 := p.two_le_length
    by_contra hlt
    have hlen : p.verts.length = 2 := by omega
    cases hv : p.verts with
    | nil => simp [hv] at hlen
    | cons a t =>
      cases ht : t with
      | nil => simp [hv, ht] at hlen
      | cons b r =>
        cases hr : r with
        | nil =>
          apply hnot
          simp [ListPath.edges, ListPath.head, ListPath.last, hv, ht, hr, pathEdges,
            Sym2.eq_swap]
        | cons _ _ => simp [hv, ht, hr] at hlen
  chain := p.chain
  close_adj := hadj

/-- `ListPath.closeCycle_edgeSet` for list-encoded paths and cycles. -/
lemma ListPath.closeCycle_edgeSet {G : SimpleGraph V} (p : ListPath G)
    (hadj : G.Adj p.last p.head) (hnot : s(p.last, p.head) ∉ p.edges) :
    (p.closeCycle hadj hnot).edgeSet = insert s(p.last, p.head) p.edgeSet := by
  ext e
  simp [ListPath.closeCycle, ListCycle.edgeSet, ListCycle.edges, ListCycle.head, ListCycle.last,
    ListPath.edgeSet, ListPath.edges, ListPath.head, ListPath.last]

/-- Close a simple path `p` through a vertex `x ∉ p.verts` adjacent to both endpoints of `p`. -/
def ListPath.closeVia {G : SimpleGraph V} (p : ListPath G) (x : V)
    (hx : x ∉ p.verts) (hhead : G.Adj x p.head) (hlast : G.Adj p.last x) : ListCycle G where
  verts := x :: p.verts
  nodup := List.nodup_cons.mpr ⟨hx, p.nodup⟩
  three_le_length := by have := p.two_le_length; simp; omega
  chain := (p.prepend x hx hhead).chain
  close_adj := by
    have hlt : (x :: p.verts).getLast (List.cons_ne_nil x p.verts) = p.last :=
      List.getLast_cons p.ne_nil
    simpa [hlt] using hlast

/-- `ListPath.closeVia_edgeSet` for list-encoded paths and cycles. -/
lemma ListPath.closeVia_edgeSet {G : SimpleGraph V} (p : ListPath G) (x : V)
    (hx : x ∉ p.verts) (hhead : G.Adj x p.head) (hlast : G.Adj p.last x) :
    (p.closeVia x hx hhead hlast).edgeSet =
      insert s(x, p.last) (insert s(x, p.head) p.edgeSet) := by
  ext e
  simp only [ListPath.closeVia, ListCycle.edgeSet, ListCycle.edges, ListCycle.head,
    ListCycle.last, Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_cons]
  have hlt : (x :: p.verts).getLast (List.cons_ne_nil x p.verts) = p.last :=
    List.getLast_cons p.ne_nil
  rw [hlt, List.head_cons, Sym2.eq_swap (a := p.last) (b := x)]
  cases hv : p.verts with
  | nil => exact absurd hv p.ne_nil
  | cons a t =>
    have ha : p.head = a := by simp [ListPath.head, hv]
    simp [pathEdges, ha, ListPath.edgeSet, ListPath.edges, hv]

end PathOpsAndParity

end PaperLib.LovaszCovering
