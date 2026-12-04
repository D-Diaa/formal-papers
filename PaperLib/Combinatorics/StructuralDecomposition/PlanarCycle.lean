module

public import PaperLib.Topology.JordanCurve.ArcCrossing
public import PaperLib.Topology.JordanCurve.Enclosure
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import PaperLib.Topology.JordanCurve.ThetaCurve.Planar
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CommonCycle
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Fan

import PaperLib.Topology.Path.Arc
import TauCeti.Topology.JordanCurve.Path

/-!
# Simple Cycles and Planar Cycle Jordan Curves

This module develops combinatorial simple-cycle lists (`IsSimpleCycle`), their planar Jordan curve
traces (`cycleCurve`), four-point alternating crossing separation via `TauCeti.CurveSeparates`, and
theta-triad construction from three internally disjoint simple paths in a planar drawing.
-/

@[expose] public section

namespace ChenYuPlanar

open Complex Function Set SimpleGraph TauCeti
open scoped unitInterval

section SimpleCycles

variable {V : Type*}

/-- A list of vertices forming consecutive edges in `G`. -/
def IsAdjChain (G : SimpleGraph V) (L : List V) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]

/-- A simple cycle in `G`, represented as a nodup vertex list of length at least `3` with cyclic
adjacencies. -/
def IsSimpleCycle (G : SimpleGraph V) (C : List V) : Prop :=
  C.Nodup ∧ 3 ≤ C.length ∧
    ∀ (i : ℕ) (hi : i < C.length),
      G.Adj C[i] (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))

/-- The set of undirected edges appearing consecutively (cyclically) around `C`. -/
def cycleEdgeSet (C : List V) : Set (Sym2 V) :=
  {e | ∃ (i : ℕ) (hi : i < C.length),
    e = s(C[i], C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))}

/-- Convert a nonempty adjacency chain into a walk with the exact same vertex support. -/
def walkOfAdjChain {G : SimpleGraph V} :
    ∀ (L : List V) (hL : L ≠ []) (_ : IsAdjChain G L), G.Walk (L.head hL) (L.getLast hL)
  | [], hL, _ => (hL rfl).elim
  | [_], _, _ => Walk.nil
  | a :: b :: t, _, hch =>
    Walk.cons (show G.Adj a b from hch 0 (by simp))
      (walkOfAdjChain (b :: t) (List.cons_ne_nil _ _) fun i hi ↦ by
        have hi' : i + 1 + 1 < (a :: b :: t).length := by
          simp only [List.length_cons] at hi ⊢; omega
        have h := hch (i + 1) hi'
        simpa only [List.getElem_cons_succ] using h)

lemma walkOfAdjChain_support {G : SimpleGraph V} :
    ∀ (L : List V) (hL : L ≠ []) (hch : IsAdjChain G L),
      (walkOfAdjChain L hL hch).support = L
  | [], hL, _ => (hL rfl).elim
  | [_], _, _ => rfl
  | a :: b :: t, _, _ =>
    congrArg (a :: ·) (walkOfAdjChain_support (b :: t) (List.cons_ne_nil _ _) _)

lemma walkOfAdjChain_isPath {G : SimpleGraph V} {L : List V} (hL : L ≠ [])
    (hch : IsAdjChain G L) (hnodup : L.Nodup) : (walkOfAdjChain L hL hch).IsPath := by
  rw [Walk.isPath_def, walkOfAdjChain_support]
  exact hnodup

lemma mem_edges_walkOfAdjChain_iff {G : SimpleGraph V} :
    ∀ (L : List V) (hL : L ≠ []) (hch : IsAdjChain G L) (e : Sym2 V),
      e ∈ (walkOfAdjChain L hL hch).edges ↔
        ∃ (i : ℕ) (hi : i + 1 < L.length), e = s(L[i], L[i + 1])
  | [], hL, _, _ => (hL rfl).elim
  | [_], _, _, _ => by simp [walkOfAdjChain]
  | a :: b :: t, _, hch, e => by
    let hch' : IsAdjChain G (b :: t) := fun i hi ↦ by
      have hi' : i + 1 + 1 < (a :: b :: t).length := by
        simp only [List.length_cons] at hi ⊢; omega
      simpa only [List.getElem_cons_succ] using hch (i + 1) hi'
    have hcons : (walkOfAdjChain (a :: b :: t) (List.cons_ne_nil _ _) hch).edges =
        s(a, b) :: (walkOfAdjChain (b :: t) (List.cons_ne_nil _ _) hch').edges := rfl
    rw [hcons, List.mem_cons, mem_edges_walkOfAdjChain_iff (b :: t) (List.cons_ne_nil _ _) hch']
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨i + 1, by simp at hi ⊢; omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact Or.inl rfl
      | succ j => exact Or.inr ⟨j, by simp at hi ⊢; omega, rfl⟩

lemma isAdjChain_support {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), IsAdjChain G p.support
  | _, _, .nil => fun i hi ↦ by simp at hi
  | u, _, .cons (v := w) h q => fun i hi ↦ by
    cases i with
    | zero =>
      cases q with
      | nil => simpa using h
      | cons h' r => simpa using h
    | succ j =>
      simpa using isAdjChain_support q j (by simp at hi ⊢; omega)

lemma isAdjChain_reverse {G : SimpleGraph V} {L : List V} (hch : IsAdjChain G L) :
    IsAdjChain G L.reverse := by
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have h2 : L.length - 1 - (i + 1) + 1 < L.length := by omega
  have hadj := (hch (L.length - 1 - (i + 1)) h2).symm
  have heq : L[L.length - 1 - (i + 1) + 1]'h2 = L[L.length - 1 - i]'(by omega) := by
    congr 1; omega
  rwa [heq] at hadj

lemma IsSimpleCycle.length_pos {G : SimpleGraph V} {C : List V} (hC : IsSimpleCycle G C) :
    0 < C.length := by have := hC.2.1; omega

lemma IsSimpleCycle.adj_of_mem_cycleEdgeSet {G : SimpleGraph V} {C : List V}
    (hC : IsSimpleCycle G C) {u v : V} (he : s(u, v) ∈ cycleEdgeSet C) : G.Adj u v := by
  rcases he with ⟨i, hi, hEq⟩
  have hadj := hC.2.2 i hi
  rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hadj
  · exact hadj.symm

lemma mem_of_mem_cycleEdgeSet {C : List V} {u v : V} (he : s(u, v) ∈ cycleEdgeSet C) :
    u ∈ C ∧ v ∈ C := by
  rcases he with ⟨i, hi, hEq⟩
  rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨List.getElem_mem hi, List.getElem_mem _⟩
  · exact ⟨List.getElem_mem _, List.getElem_mem hi⟩

@[simp]
lemma cycleEdgeSet_rotate (C : List V) (k : ℕ) :
    cycleEdgeSet (C.rotate k) = cycleEdgeSet C := by
  rcases eq_or_ne C.length 0 with h0 | hpos
  · have hC : C = [] := List.eq_nil_of_length_eq_zero h0
    subst hC; simp [cycleEdgeSet]
  have hlen : 0 < C.length := Nat.pos_of_ne_zero hpos
  ext e
  simp only [cycleEdgeSet, mem_ofPred_eq, List.length_rotate]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(i + k) % C.length, Nat.mod_lt _ hlen, ?_⟩
    simp only [List.getElem_rotate]
    have hmod : ((i + 1) % C.length + k) % C.length = ((i + k) % C.length + 1) % C.length := by
      rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
    congr 2
  · rintro ⟨j, hj, rfl⟩
    let i := (j + (C.length - k % C.length)) % C.length
    have hi : i < C.length := Nat.mod_lt _ hlen
    have hik : (i + k) % C.length = j := by
      have hk : k % C.length < C.length := Nat.mod_lt _ hlen
      calc (i + k) % C.length
          = (j + (C.length - k % C.length) + k) % C.length := by
            simp only [i]; exact Nat.mod_add_mod _ _ _
        _ = ((j + (C.length - k % C.length)) % C.length + k % C.length) % C.length :=
            Nat.add_mod _ _ _
        _ = (j + (C.length - k % C.length) + k % C.length) % C.length :=
            Nat.mod_add_mod _ _ _
        _ = (j + C.length) % C.length := by congr 1; omega
        _ = j := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    refine ⟨i, hi, ?_⟩
    simp only [List.getElem_rotate]
    have hnext : ((i + 1) % C.length + k) % C.length = (j + 1) % C.length := by
      calc ((i + 1) % C.length + k) % C.length
          = ((i + k) + 1) % C.length := by rw [Nat.mod_add_mod]; congr 1; omega
        _ = ((i + k) % C.length + 1) % C.length := by rw [Nat.mod_add_mod]
        _ = (j + 1) % C.length := by rw [hik]
    congr 2
    · exact hik.symm
    · exact hnext.symm

lemma IsSimpleCycle.rotate {G : SimpleGraph V} {C : List V} (hC : IsSimpleCycle G C) (k : ℕ) :
    IsSimpleCycle G (C.rotate k) := by
  refine ⟨List.nodup_rotate.mpr hC.1, by simpa using hC.2.1, fun i hi ↦ ?_⟩
  have hmem : s((C.rotate k)[i], (C.rotate k)[(i + 1) % (C.rotate k).length]'(Nat.mod_lt _
      (by simp at hi ⊢; omega))) ∈ cycleEdgeSet (C.rotate k) := ⟨i, hi, rfl⟩
  rw [cycleEdgeSet_rotate] at hmem
  exact hC.adj_of_mem_cycleEdgeSet hmem

@[simp]
lemma cycleEdgeSet_reverse (C : List V) :
    cycleEdgeSet C.reverse = cycleEdgeSet C := by
  rcases eq_or_ne C.length 0 with h0 | hpos
  · have hC : C = [] := List.eq_nil_of_length_eq_zero h0
    subst hC; simp [cycleEdgeSet]
  have hlen : 0 < C.length := Nat.pos_of_ne_zero hpos
  ext e
  simp only [cycleEdgeSet, mem_ofPred_eq, List.length_reverse]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hlast : i + 1 < C.length
    · have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hlast
      refine ⟨C.length - 1 - (i + 1), by omega, ?_⟩
      simp only [List.getElem_reverse, hmod]
      rw [Sym2.eq_swap]
      have hidx : (C.length - 1 - (i + 1) + 1) % C.length = C.length - 1 - i := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      congr 2
      exact hidx.symm
    · have hi_eq : i = C.length - 1 := by omega
      subst hi_eq
      have hmod1 : (C.length - 1 + 1) % C.length = 0 := by
        rw [Nat.sub_add_cancel hlen, Nat.mod_self]
      refine ⟨C.length - 1, by omega, ?_⟩
      simp only [List.getElem_reverse, hmod1, Nat.sub_self, Nat.sub_zero]
      rw [Sym2.eq_swap]
  · rintro ⟨j, hj, rfl⟩
    by_cases hlast : j + 1 < C.length
    · have hmod : (j + 1) % C.length = j + 1 := Nat.mod_eq_of_lt hlast
      refine ⟨C.length - 1 - (j + 1), by omega, ?_⟩
      simp only [List.getElem_reverse, hmod]
      have hmod2 : (C.length - 1 - (j + 1) + 1) % C.length = C.length - 1 - j := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp only [hmod2]
      have ha : C.length - 1 - (C.length - 1 - (j + 1)) = j + 1 := by omega
      have hb : C.length - 1 - (C.length - 1 - j) = j := by omega
      rw [Sym2.eq_swap]
      congr 2
      · exact ha.symm
      · exact hb.symm
    · have hj_eq : j = C.length - 1 := by omega
      subst hj_eq
      have hmod1 : (C.length - 1 + 1) % C.length = 0 := by
        rw [Nat.sub_add_cancel hlen, Nat.mod_self]
      refine ⟨C.length - 1, by omega, ?_⟩
      simp only [List.getElem_reverse, hmod1, Nat.sub_self, Nat.sub_zero]
      rw [Sym2.eq_swap]

lemma IsSimpleCycle.reverse {G : SimpleGraph V} {C : List V} (hC : IsSimpleCycle G C) :
    IsSimpleCycle G C.reverse := by
  refine ⟨List.nodup_reverse.mpr hC.1, by simpa using hC.2.1, fun i hi ↦ ?_⟩
  have hmem : s(C.reverse[i], C.reverse[(i + 1) % C.reverse.length]'(Nat.mod_lt _
      (by simp at hi ⊢; omega))) ∈ cycleEdgeSet C.reverse := ⟨i, hi, rfl⟩
  rw [cycleEdgeSet_reverse] at hmem
  exact hC.adj_of_mem_cycleEdgeSet hmem

private lemma isPath_copy {G : SimpleGraph V} {u v u' v' : V} {p : G.Walk u v}
    (hp : p.IsPath) (hu : u = u') (hv : v = v') : (p.copy hu hv).IsPath := by
  rw [Walk.isPath_def, Walk.support_copy]
  exact hp.support_nodup

private lemma walk_length_pos_of_ne {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (hab : a ≠ b) :
    0 < p.length := by
  cases p with
  | nil => exact (hab rfl).elim
  | cons _ _ => simp

/-- Split a simple cycle `C` at index `0` and index `k` (`0 < k < C.length`) into two internally
disjoint simple paths between `C[0]` and `C[k]`. -/
theorem IsSimpleCycle.split_at_zero_k {G : SimpleGraph V} {C : List V} (hC : IsSimpleCycle G C)
    {k : ℕ} (hk0 : 0 < k) (hk : k < C.length) :
    ∃ (P₁ P₂ : G.Walk (C[0]'(by omega)) (C[k]'hk)),
      P₁.IsPath ∧ P₂.IsPath ∧
      P₁.support = C.take (k + 1) ∧
      P₂.support = (C[0]'(by omega)) :: (C.drop k).reverse ∧
      (∀ x, x ∈ P₁.support → x ∈ P₂.support → x = C[0]'(by omega) ∨ x = C[k]'hk) ∧
      (∀ x, x ∈ C ↔ x ∈ P₁.support ∨ x ∈ P₂.support) ∧
      (∀ e, e ∈ cycleEdgeSet C ↔ e ∈ P₁.edges ∨ e ∈ P₂.edges) ∧
      (∀ e, e ∈ P₁.edges → e ∉ P₂.edges) := by
  set n := C.length
  have hlen : 3 ≤ n := hC.2.1
  let L₁ : List V := C.take (k + 1)
  have hL₁_len : L₁.length = k + 1 := by simp [L₁]; omega
  have hL₁_ne : L₁ ≠ [] := by intro h; simp [h] at hL₁_len
  have hL₁_head : L₁.head hL₁_ne = C[0]'(by omega) := by
    rw [List.head_eq_getElem_zero]; simp [L₁]
  have hL₁_last : L₁.getLast hL₁_ne = C[k]'hk := by
    rw [List.getLast_eq_getElem]; simp [L₁, hL₁_len]
  have hL₁_ch : IsAdjChain G L₁ := by
    intro i hi
    rw [hL₁_len] at hi
    have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by omega)
    have hadj := hC.2.2 i (by omega)
    simp only [L₁, List.getElem_take]
    simpa only [hmod] using hadj
  have hL₁_nodup : L₁.Nodup := hC.1.sublist (List.take_sublist _ _)
  let L₂ : List V := (C[0]'(by omega)) :: (C.drop k).reverse
  have hdrop_len : (C.drop k).length = n - k := List.length_drop
  have hL₂_len : L₂.length = n - k + 1 := by simp [L₂, hdrop_len]
  have hL₂_ne : L₂ ≠ [] := List.cons_ne_nil _ _
  have hL₂_head : L₂.head hL₂_ne = C[0]'(by omega) := rfl
  have hL₂_last : L₂.getLast hL₂_ne = C[k]'hk := by
    have hrev_ne : (C.drop k).reverse ≠ [] := by
      simp [List.drop_eq_nil_iff]; omega
    rw [List.getLast_cons hrev_ne, List.getLast_reverse, List.head_eq_getElem_zero]
    simp
  have hL₂_ch : IsAdjChain G L₂ := by
    intro i hi
    cases i with
    | zero =>
      have hadj := hC.2.2 (C.length - 1) (by omega)
      have hmod : (C.length - 1 + 1) % C.length = 0 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      have hidx : L₂[1]'(by omega) = C[C.length - 1]'(by omega) := by
        simp only [L₂, List.getElem_cons_succ, List.getElem_reverse, List.getElem_drop, hdrop_len]
        congr 1; omega
      rw [hidx]
      simpa only [L₂, List.getElem_cons_zero, hmod] using hadj.symm
    | succ j =>
      have hj : j + 1 < n - k := by rw [hL₂_len] at hi; omega
      have hch_drop : IsAdjChain G (C.drop k) := fun t ht ↦ by
        rw [hdrop_len] at ht
        have hmod : (k + t + 1) % C.length = k + (t + 1) := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hadj := hC.2.2 (k + t) (by omega)
        simp only [List.getElem_drop]
        have hidx : C[(k + t + 1) % C.length]'(Nat.mod_lt _ (by omega)) =
            C[k + (t + 1)]'(by omega) := by
          simp only [hmod]
        rwa [hidx] at hadj
      exact isAdjChain_reverse hch_drop j (by simpa [hdrop_len] using hj)
  have hL₂_nodup : L₂.Nodup := by
    rw [List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, List.nodup_reverse.mpr (hC.1.sublist (List.drop_sublist _ _))⟩
    rw [List.mem_reverse, List.mem_iff_getElem] at hmem
    obtain ⟨j, hj, hEq⟩ := hmem
    simp only [List.getElem_drop] at hEq
    have := (List.Nodup.getElem_inj_iff hC.1).mp hEq
    omega
  let P₁ : G.Walk (C[0]'(by omega)) (C[k]'hk) :=
    (walkOfAdjChain L₁ hL₁_ne hL₁_ch).copy hL₁_head hL₁_last
  let P₂ : G.Walk (C[0]'(by omega)) (C[k]'hk) :=
    (walkOfAdjChain L₂ hL₂_ne hL₂_ch).copy hL₂_head hL₂_last
  have hP₁_supp : P₁.support = L₁ := by
    rw [Walk.support_copy, walkOfAdjChain_support]
  have hP₂_supp : P₂.support = L₂ := by
    rw [Walk.support_copy, walkOfAdjChain_support]
  have hP₁_edges : ∀ e, e ∈ P₁.edges ↔ ∃ (i : ℕ) (hi : i < k),
      e = s(C[i]'(by omega), C[i + 1]'(by omega)) := by
    intro e
    rw [Walk.edges_copy, mem_edges_walkOfAdjChain_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [hL₁_len] at hi
      exact ⟨i, by omega, by simp [L₁]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by rw [hL₁_len]; omega, by simp [L₁]⟩
  have hP₂_edges : ∀ e, e ∈ P₂.edges ↔ ∃ (i : ℕ) (_ : k ≤ i) (hi : i < n),
      e = s(C[i]'hi, C[(i + 1) % n]'(Nat.mod_lt _ (by omega))) := by
    intro e
    rw [Walk.edges_copy, mem_edges_walkOfAdjChain_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [hL₂_len] at hj
      cases j with
      | zero =>
        refine ⟨n - 1, by omega, by omega, ?_⟩
        have hmod : (n - 1 + 1) % n = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        simp only [L₂, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_reverse,
          List.getElem_drop, hdrop_len, hmod]
        rw [Sym2.eq_swap]; congr 2; omega
      | succ t =>
        refine ⟨n - 1 - (t + 1), by omega, by omega, ?_⟩
        have hmod : (n - 1 - (t + 1) + 1) % n = n - 1 - t := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp only [L₂, List.getElem_cons_succ, List.getElem_reverse, List.getElem_drop,
          hdrop_len, hmod]
        rw [Sym2.eq_swap]; congr 2 <;> omega
    · rintro ⟨i, hki, hi, rfl⟩
      by_cases hlast : i + 1 < n
      · refine ⟨n - 1 - i, by rw [hL₂_len]; omega, ?_⟩
        have hpos : ∃ t, n - 1 - i = t + 1 := ⟨n - 2 - i, by omega⟩
        rcases hpos with ⟨t, ht⟩
        have hmod : (i + 1) % n = i + 1 := Nat.mod_eq_of_lt hlast
        simp only [ht, L₂, List.getElem_cons_succ, List.getElem_reverse, List.getElem_drop,
          hdrop_len, hmod]
        rw [Sym2.eq_swap]; congr 2 <;> omega
      · have hi_eq : i = n - 1 := by omega
        subst hi_eq
        refine ⟨0, by rw [hL₂_len]; omega, ?_⟩
        have hmod : (n - 1 + 1) % n = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        simp only [L₂, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_reverse,
          List.getElem_drop, hdrop_len, hmod]
        rw [Sym2.eq_swap]; congr 2; omega
  refine ⟨P₁, P₂, isPath_copy (walkOfAdjChain_isPath hL₁_ne hL₁_ch hL₁_nodup) _ _,
    isPath_copy (walkOfAdjChain_isPath hL₂_ne hL₂_ch hL₂_nodup) _ _, hP₁_supp, hP₂_supp,
    ?_, ?_, ?_, ?_⟩
  · intro x hx1 hx2
    rw [hP₁_supp] at hx1; rw [hP₂_supp] at hx2
    rcases List.mem_cons.mp hx2 with rfl | hx2'
    · exact Or.inl rfl
    · rw [List.mem_reverse, List.mem_iff_getElem] at hx2'
      rw [List.mem_iff_getElem] at hx1
      obtain ⟨i, hi, rfl⟩ := hx1
      obtain ⟨j, hj, hEq⟩ := hx2'
      simp only [L₁, List.getElem_take, List.getElem_drop] at hEq
      have hidx := (List.Nodup.getElem_inj_iff hC.1).mp hEq
      rw [hL₁_len] at hi
      have hjk : i = k := by omega
      subst hjk
      exact Or.inr (by simp [L₁])
  · intro x
    rw [hP₁_supp, hP₂_supp]
    constructor
    · intro hx
      rw [List.mem_iff_getElem] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      by_cases hik : i ≤ k
      · left; exact List.mem_iff_getElem.mpr ⟨i, by rw [hL₁_len]; omega, by simp [L₁]⟩
      · right; apply List.mem_cons_of_mem; rw [List.mem_reverse]
        exact List.mem_iff_getElem.mpr ⟨i - k, by rw [hdrop_len]; omega, by
          simp only [List.getElem_drop]; congr 1; omega⟩
    · rintro (hx | hx)
      · exact List.mem_of_mem_take hx
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.getElem_mem _
        · rw [List.mem_reverse] at hx'
          exact List.mem_of_mem_drop hx'
  · intro e
    rw [hP₁_edges, hP₂_edges]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases hik : i < k
      · left
        have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        exact ⟨i, hik, by congr 2⟩
      · right; exact ⟨i, by omega, hi, rfl⟩
    · rintro (⟨i, hik, rfl⟩ | ⟨i, _, hi, rfl⟩)
      · have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        exact ⟨i, by omega, by congr 2; exact hmod.symm⟩
      · exact ⟨i, hi, rfl⟩
  · intro e he1 he2
    rw [hP₁_edges] at he1; rw [hP₂_edges] at he2
    obtain ⟨i, hik, rfl⟩ := he1
    obtain ⟨j, hkj, hj, hEq⟩ := he2
    have hidx_eq : ∀ {a b : ℕ} (ha : a < n) (hb : b < n), C[a]'ha = C[b]'hb → a = b :=
      fun ha hb h ↦ (List.Nodup.getElem_inj_iff hC.1).mp h
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hidx_eq (by omega) hj h1; omega
    · have ha := hidx_eq (by omega) (Nat.mod_lt _ (by omega)) h1
      have hb := hidx_eq (by omega) hj h2
      by_cases hlast : j + 1 < n
      · rw [Nat.mod_eq_of_lt hlast] at ha; omega
      · have hj_eq : j = n - 1 := by omega
        subst hj_eq
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self] at ha
        omega

/-- Split a simple cycle `C` at any two distinct vertices `a, b ∈ C` into two internally disjoint
simple paths whose edges partition `cycleEdgeSet C`. -/
theorem IsSimpleCycle.split_at {G : SimpleGraph V} {C : List V} (hC : IsSimpleCycle G C)
    {a b : V} (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b) :
    ∃ (P₁ P₂ : G.Walk a b),
      P₁.IsPath ∧ P₂.IsPath ∧
      (∀ x, x ∈ P₁.support → x ∈ P₂.support → x = a ∨ x = b) ∧
      (∀ x, x ∈ C ↔ x ∈ P₁.support ∨ x ∈ P₂.support) ∧
      (∀ e, e ∈ cycleEdgeSet C ↔ e ∈ P₁.edges ∨ e ∈ P₂.edges) ∧
      (∀ e, e ∈ P₁.edges → e ∉ P₂.edges) := by
  obtain ⟨r, hr, ha_eq⟩ := List.mem_iff_getElem.mp ha
  let C' := C.rotate r
  have hC' : IsSimpleCycle G C' := hC.rotate r
  have hlen : C'.length = C.length := List.length_rotate C r
  have h0 : C'[0]'(by omega) = a := by
    simp only [C', List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt hr, ha_eq]
  have hb' : b ∈ C' := List.mem_rotate.mpr hb
  obtain ⟨k, hk, hb_eq⟩ := List.mem_iff_getElem.mp hb'
  have hk0 : 0 < k := by
    by_contra h
    have hk_eq : k = 0 := by omega
    subst hk_eq
    exact hab (h0.symm.trans hb_eq)
  obtain ⟨P₁, P₂, hP₁, hP₂, -, -, hdisjV, hcovV, hcovE, hdisjE⟩ := hC'.split_at_zero_k hk0 hk
  refine ⟨P₁.copy h0 hb_eq, P₂.copy h0 hb_eq, isPath_copy hP₁ _ _, isPath_copy hP₂ _ _,
    ?_, ?_, ?_, ?_⟩
  · intro x hx1 hx2
    rw [Walk.support_copy] at hx1 hx2
    simpa only [h0, hb_eq] using hdisjV x hx1 hx2
  · intro x
    rw [Walk.support_copy, Walk.support_copy, ← List.mem_rotate (l := C) (n := r)]
    exact hcovV x
  · intro e
    rw [Walk.edges_copy, Walk.edges_copy, ← cycleEdgeSet_rotate C r]
    exact hcovE e
  · intro e he1 he2
    rw [Walk.edges_copy] at he1 he2
    exact hdisjE e he1 he2

/-- Glue two internally vertex-disjoint, edge-disjoint simple paths between `a ≠ b` into a
`IsSimpleCycle`. -/
theorem IsSimpleCycle.of_two_paths {G : SimpleGraph V} {a b : V} (hab : a ≠ b)
    {P₁ P₂ : G.Walk a b} (hP₁ : P₁.IsPath) (hP₂ : P₂.IsPath)
    (hdisjV : ∀ x ∈ P₁.support, x ∈ P₂.support → x = a ∨ x = b)
    (hdisjE : ∀ e ∈ P₁.edges, e ∉ P₂.edges) :
    ∃ C : List V, IsSimpleCycle G C ∧
      (∀ x, x ∈ C ↔ x ∈ P₁.support ∨ x ∈ P₂.support) ∧
      (∀ e, e ∈ cycleEdgeSet C ↔ e ∈ P₁.edges ∨ e ∈ P₂.edges) := by
  set L₁ := P₁.support.dropLast
  set L₂ := P₂.support.reverse.dropLast
  set C := L₁ ++ L₂
  have hP₁_len : 2 ≤ P₁.support.length := by
    have h1 := Walk.length_support P₁
    have hpos : 0 < P₁.length := walk_length_pos_of_ne P₁ hab
    omega
  have hP₂_len : 2 ≤ P₂.support.length := by
    have h1 := Walk.length_support P₂
    have hpos : 0 < P₂.length := walk_length_pos_of_ne P₂ hab
    omega
  have hL₁_len : L₁.length = P₁.length := by
    simp only [L₁, List.length_dropLast, Walk.length_support]; omega
  have hL₂_len : L₂.length = P₂.length := by
    simp only [L₂, List.length_dropLast, List.length_reverse, Walk.length_support]; omega
  have hL₁_pos : 0 < L₁.length := by rw [hL₁_len]; exact walk_length_pos_of_ne P₁ hab
  have hL₂_pos : 0 < L₂.length := by rw [hL₂_len]; exact walk_length_pos_of_ne P₂ hab
  have hC_len : C.length = P₁.length + P₂.length := by
    simp only [C, List.length_append, hL₁_len, hL₂_len]
  have hC_ge3 : 3 ≤ C.length := by
    rw [hC_len]
    by_contra hlt
    have h1 : P₁.length = 1 := by omega
    have h2 : P₂.length = 1 := by omega
    cases P₁ with
    | nil => exact hab rfl
    | cons h1' q1 =>
      cases q1 with
      | cons _ _ => simp at h1
      | nil =>
        cases P₂ with
        | nil => exact hab rfl
        | cons h2' q2 =>
          cases q2 with
          | cons _ _ => simp at h2
          | nil => exact hdisjE s(a, b) (by simp) (by simp)
  have hb_notMem_L₁ : b ∉ L₁ := by
    have hlast : P₁.support.getLast (Walk.support_ne_nil P₁) = b := Walk.getLast_support P₁
    have hconcat : P₁.support = L₁ ++ [b] := by
      simpa only [L₁, hlast] using (List.dropLast_append_getLast (Walk.support_ne_nil P₁)).symm
    have hnd := hP₁.support_nodup
    rw [hconcat, List.nodup_append] at hnd
    exact fun hbL₁ ↦ hnd.2.2 b hbL₁ b (List.mem_singleton_self b) rfl
  have ha_notMem_L₂ : a ∉ L₂ := by
    have hne : P₂.support.reverse ≠ [] := by simp
    have hlast : P₂.support.reverse.getLast hne = a := by
      rw [List.getLast_reverse]; exact Walk.head_support P₂
    have hconcat : P₂.support.reverse = L₂ ++ [a] := by
      simpa only [L₂, hlast] using (List.dropLast_append_getLast hne).symm
    have hnd : P₂.support.reverse.Nodup := List.nodup_reverse.mpr hP₂.support_nodup
    rw [hconcat, List.nodup_append] at hnd
    exact fun haL₂ ↦ hnd.2.2 a haL₂ a (List.mem_singleton_self a) rfl
  have hC_nodup : C.Nodup := by
    rw [List.nodup_append]
    refine ⟨hP₁.support_nodup.sublist (List.dropLast_sublist _),
      (List.nodup_reverse.mpr hP₂.support_nodup).sublist (List.dropLast_sublist _),
      fun x hx1 y hy2 hxy ↦ ?_⟩
    subst hxy
    have hxP₁ : x ∈ P₁.support := List.dropLast_subset _ hx1
    have hxP₂ : x ∈ P₂.support := List.mem_reverse.mp (List.dropLast_subset _ hy2)
    rcases hdisjV x hxP₁ hxP₂ with rfl | rfl
    · exact ha_notMem_L₂ hy2
    · exact hb_notMem_L₁ hx1
  have hL₁_get : ∀ (i : ℕ) (hi : i < L₁.length), L₁[i]'hi = P₁.support[i]'(by
      rw [hL₁_len] at hi; rw [Walk.length_support]; omega) := fun i hi ↦ List.getElem_dropLast hi
  have hL₂_get : ∀ (j : ℕ) (hj : j < L₂.length),
      L₂[j]'hj = P₂.support.reverse[j]'(by
        rw [hL₂_len] at hj; rw [List.length_reverse, Walk.length_support]; omega) :=
    fun j hj ↦ List.getElem_dropLast hj
  have hL₁_zero : L₁[0]'hL₁_pos = a := by
    rw [hL₁_get 0 hL₁_pos]
    simp
  have hL₂_zero : L₂[0]'hL₂_pos = b := by
    rw [hL₂_get 0 hL₂_pos, List.getElem_reverse]
    have hlast := Walk.getLast_support P₂
    rw [List.getLast_eq_getElem] at hlast
    simp
  have hP₁_chain := isAdjChain_support P₁
  have hP₂_chain := isAdjChain_reverse (isAdjChain_support P₂)
  have hedge_C : ∀ (i : ℕ) (hi : i < C.length),
      s(C[i]'hi, C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) =
        if h : i < L₁.length then
          s(P₁.support[i]'(by rw [hL₁_len] at h; rw [Walk.length_support]; omega),
            P₁.support[i + 1]'(by rw [hL₁_len] at h; rw [Walk.length_support]; omega))
        else
          s(P₂.support.reverse[i - L₁.length]'(by
              rw [hC_len, hL₁_len] at *; rw [List.length_reverse, Walk.length_support]; omega),
            P₂.support.reverse[i - L₁.length + 1]'(by
              rw [hC_len, hL₁_len] at *
              rw [List.length_reverse, Walk.length_support]; omega)) := by
    intro i hi
    split_ifs with hlt
    · have hci : C[i]'hi =
          P₁.support[i]'(by rw [hL₁_len] at hlt; rw [Walk.length_support]; omega) := by
        simp only [C, List.getElem_append_left hlt, hL₁_get i hlt]
      rw [hci]
      by_cases hlt1 : i + 1 < L₁.length
      · have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        have hci1 : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) =
            P₁.support[i + 1]'(by rw [hL₁_len] at hlt; rw [Walk.length_support]; omega) := by
          simp only [hmod, C, List.getElem_append_left hlt1, hL₁_get (i + 1) hlt1]
        rw [hci1]
      · have hi_eq : i + 1 = L₁.length := by omega
        have hmod : (i + 1) % C.length = L₁.length := by
          rw [hi_eq, Nat.mod_eq_of_lt (by omega)]
        have hci1 : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = b := by
          simp only [hmod, C, List.getElem_append_right le_rfl, Nat.sub_self, hL₂_zero]
        have hlast := Walk.getLast_support P₁
        rw [List.getLast_eq_getElem] at hlast
        have hp1 :
            P₁.support[i + 1]'(by rw [hL₁_len] at hlt; rw [Walk.length_support]; omega) = b := by
          have : P₁.support[i + 1]'(by rw [hL₁_len] at hlt; rw [Walk.length_support]; omega) =
              P₁.support[P₁.support.length - 1]'(by omega) := by
            congr 1; rw [Walk.length_support, ← hL₁_len]; omega
          rw [this, hlast]
        rw [hci1, hp1]
    · have hge : L₁.length ≤ i := by omega
      have hci : C[i]'hi = P₂.support.reverse[i - L₁.length]'(by
          rw [hC_len, hL₁_len] at *; rw [List.length_reverse, Walk.length_support]; omega) := by
        simp only [C, List.getElem_append_right hge, hL₂_get (i - L₁.length) (by
          rw [hC_len, hL₁_len, hL₂_len] at *; omega)]
      rw [hci]
      by_cases hlt2 : i + 1 < C.length
      · have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hlt2
        have hci1 : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) =
            P₂.support.reverse[i - L₁.length + 1]'(by
              rw [hC_len, hL₁_len] at *; rw [List.length_reverse, Walk.length_support]; omega) := by
          simp only [hmod, C, List.getElem_append_right (by omega : L₁.length ≤ i + 1),
            hL₂_get (i + 1 - L₁.length) (by rw [hC_len, hL₁_len, hL₂_len] at *; omega)]
          congr 1; omega
        rw [hci1]
      · have hi_eq : i + 1 = C.length := by omega
        have hmod : (i + 1) % C.length = 0 := by rw [hi_eq, Nat.mod_self]
        have hci1 : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = a := by
          simp only [hmod, C, List.getElem_append_left hL₁_pos, hL₁_zero]
        have hlast : P₂.support.reverse.getLast (by simp) = a := by
          rw [List.getLast_reverse]; exact Walk.head_support P₂
        rw [List.getLast_eq_getElem] at hlast
        have hp2 : P₂.support.reverse[i - L₁.length + 1]'(by
            rw [hC_len, hL₁_len] at *
            rw [List.length_reverse, Walk.length_support]; omega) = a := by
          have : P₂.support.reverse[i - L₁.length + 1]'(by
              rw [hC_len, hL₁_len] at *; rw [List.length_reverse, Walk.length_support]; omega) =
              P₂.support.reverse[P₂.support.reverse.length - 1]'(by simp) := by
            congr 1; rw [List.length_reverse, Walk.length_support]; omega
          rw [this, hlast]
        rw [hci1, hp2]
  have hP₁_edges : ∀ e, e ∈ P₁.edges ↔ ∃ (i : ℕ) (hi : i < L₁.length),
      e = s(P₁.support[i]'(by rw [hL₁_len] at hi; rw [Walk.length_support]; omega),
            P₁.support[i + 1]'(by rw [hL₁_len] at hi; rw [Walk.length_support]; omega)) := by
    intro e
    have hrec : ∀ {x y : V} (q : G.Walk x y),
        e ∈ q.edges ↔ ∃ (i : ℕ) (hi : i + 1 < q.support.length),
          e = s(q.support[i]'(by omega), q.support[i + 1]'hi) := by
      intro x y q
      induction q with
      | nil => simp
      | cons h r ih =>
        simp only [Walk.edges_cons, List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · refine ⟨0, by simp [Walk.length_support], ?_⟩
            cases r <;> simp
          · exact ⟨i + 1, by simp at hi ⊢; omega, by simp⟩
        · rintro ⟨i, hi, rfl⟩
          cases i with
          | zero => left; cases r <;> simp
          | succ j => right; exact ⟨j, by simp at hi ⊢; omega, by simp⟩
    rw [hrec P₁]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by rw [hL₁_len]; rw [Walk.length_support] at hi; omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by rw [hL₁_len] at hi; rw [Walk.length_support]; omega, rfl⟩
  have hP₂_edges : ∀ e, e ∈ P₂.edges ↔ ∃ (j : ℕ) (hj : j < L₂.length),
      e = s(P₂.support.reverse[j]'(by
              rw [hL₂_len] at hj; rw [List.length_reverse, Walk.length_support]; omega),
            P₂.support.reverse[j + 1]'(by
              rw [hL₂_len] at hj; rw [List.length_reverse, Walk.length_support]; omega)) := by
    intro e
    have hrev_e : e ∈ P₂.edges ↔ e ∈ P₂.reverse.edges := by
      rw [Walk.edges_reverse, List.mem_reverse]
    rw [hrev_e]
    have hrec : ∀ {x y : V} (q : G.Walk x y),
        e ∈ q.edges ↔ ∃ (i : ℕ) (hi : i + 1 < q.support.length),
          e = s(q.support[i]'(by omega), q.support[i + 1]'hi) := by
      intro x y q
      induction q with
      | nil => simp
      | cons h r ih =>
        simp only [Walk.edges_cons, List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · refine ⟨0, by simp [Walk.length_support], ?_⟩
            cases r <;> simp
          · exact ⟨i + 1, by simp at hi ⊢; omega, by simp⟩
        · rintro ⟨i, hi, rfl⟩
          cases i with
          | zero => left; cases r <;> simp
          | succ j => right; exact ⟨j, by simp at hi ⊢; omega, by simp⟩
    rw [hrec P₂.reverse]
    simp only [Walk.support_reverse]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, by rw [hL₂_len]; rw [List.length_reverse, Walk.length_support] at hj; omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, by rw [hL₂_len] at hj; rw [List.length_reverse, Walk.length_support]; omega, rfl⟩
  refine ⟨C, ⟨hC_nodup, hC_ge3, fun i hi ↦ ?_⟩, ?_, ?_⟩
  · have hEq := hedge_C i hi
    split_ifs at hEq with hlt
    · have hadj := hP₁_chain i (by rw [hL₁_len] at hlt; rw [Walk.length_support]; omega)
      rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [h1, h2]
      · rw [h1, h2]; exact hadj.symm
    · have hadj := hP₂_chain (i - L₁.length) (by
        rw [hC_len, hL₁_len] at *; rw [List.length_reverse, Walk.length_support]; omega)
      rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [h1, h2]
      · rw [h1, h2]; exact hadj.symm
  · intro x
    simp only [C, List.mem_append]
    constructor
    · rintro (hx | hx)
      · exact Or.inl (List.dropLast_subset _ hx)
      · exact Or.inr (List.mem_reverse.mp (List.dropLast_subset _ hx))
    · rintro (hx | hx)
      · by_cases hxb : x = b
        · subst hxb; right; rw [← hL₂_zero]; exact List.getElem_mem hL₂_pos
        · left
          have hconcat : P₁.support = L₁ ++ [b] := by
            have hlast := Walk.getLast_support P₁
            simpa only [L₁, hlast] using
              (List.dropLast_append_getLast (Walk.support_ne_nil P₁)).symm
          rw [hconcat, List.mem_append, List.mem_singleton] at hx
          exact hx.resolve_right hxb
      · by_cases hxa : x = a
        · subst hxa; left; rw [← hL₁_zero]; exact List.getElem_mem hL₁_pos
        · right
          have hne : P₂.support.reverse ≠ [] := by simp
          have hlast : P₂.support.reverse.getLast hne = a := by
            rw [List.getLast_reverse]; exact Walk.head_support P₂
          have hconcat : P₂.support.reverse = L₂ ++ [a] := by
            simpa only [L₂, hlast] using (List.dropLast_append_getLast hne).symm
          have hx' : x ∈ P₂.support.reverse := List.mem_reverse.mpr hx
          rw [hconcat, List.mem_append, List.mem_singleton] at hx'
          exact hx'.resolve_right hxa
  · intro e
    rw [hP₁_edges, hP₂_edges]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [hedge_C i hi]
      split_ifs with hlt
      · exact Or.inl ⟨i, hlt, rfl⟩
      · exact Or.inr ⟨i - L₁.length, by rw [hC_len, hL₁_len, hL₂_len] at *; omega, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · refine ⟨i, by rw [hC_len, hL₁_len] at *; omega, ?_⟩
        rw [hedge_C i (by rw [hC_len, hL₁_len] at *; omega)]
        simp only [hi, ↓reduceDIte]
      · refine ⟨L₁.length + j, by rw [hC_len, hL₁_len, hL₂_len] at *; omega, ?_⟩
        rw [hedge_C (L₁.length + j) (by rw [hC_len, hL₁_len, hL₂_len] at *; omega)]
        have hnot : ¬ L₁.length + j < L₁.length := by omega
        simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]

/-- Convert a `IsSimpleCycle` into a combinatorial `Walk.IsCycle` of the same length. -/
theorem IsSimpleCycle.exists_isCycle {G : SimpleGraph V} {C : List V} (hC : IsSimpleCycle G C) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = C.length := by
  have hlen := hC.2.1
  have h01 : G.Adj (C[0]'(by omega)) (C[1]'(by omega)) := by
    have hmod : (0 + 1) % C.length = 1 := Nat.mod_eq_of_lt (by omega)
    simpa only [hmod] using hC.2.2 0 (by omega)
  let L : List V := C.drop 1 ++ [C[0]'(by omega)]
  have hL_len : L.length = C.length := by simp [L]; omega
  have hL_ne : L ≠ [] := by intro h; simp [h] at hL_len; omega
  have hL_head : L.head hL_ne = C[1]'(by omega) := by
    rw [List.head_eq_getElem_zero]
    simp only [L, List.getElem_append_left (by simp; omega : 0 < (C.drop 1).length),
      List.getElem_drop, Nat.add_zero]
  have hL_last : L.getLast hL_ne = C[0]'(by omega) := by
    simp [L]
  have hL_ch : IsAdjChain G L := by
    intro i hi
    rw [hL_len] at hi
    by_cases hlt : i + 1 < C.length - 1
    · have h1 : L[i]'(by omega) = C[i + 1]'(by omega) := by
        simp only [L, List.getElem_append_left (by simp; omega : i < (C.drop 1).length),
          List.getElem_drop]
        congr 1; omega
      have h2 : L[i + 1]'(by omega) = C[i + 2]'(by omega) := by
        simp only [L, List.getElem_append_left (by simp; omega : i + 1 < (C.drop 1).length),
          List.getElem_drop]
        congr 1; omega
      rw [h1, h2]
      have hmod : (i + 1 + 1) % C.length = i + 2 := Nat.mod_eq_of_lt (by omega)
      simpa only [hmod] using hC.2.2 (i + 1) (by omega)
    · have hi_eq : i = C.length - 2 := by omega
      subst hi_eq
      have h1 : L[C.length - 2]'(by omega) = C[C.length - 1]'(by omega) := by
        simp only [L, List.getElem_append_left (by simp; omega : C.length - 2 < (C.drop 1).length),
          List.getElem_drop]
        congr 1; omega
      have h2 : L[C.length - 2 + 1]'(by omega) = C[0]'(by omega) := by
        simp only [L, List.getElem_append_right (by simp; omega :
          (C.drop 1).length ≤ C.length - 2 + 1)]
        simp
      rw [h1, h2]
      have hmod : (C.length - 1 + 1) % C.length = 0 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      simpa only [hmod] using hC.2.2 (C.length - 1) (by omega)
  have hL_nodup : L.Nodup := by
    have hrot : C.rotate 1 = L := by
      cases C with
      | nil => simp at hlen
      | cons a t => simp [L]
    rw [← hrot]
    exact List.nodup_rotate.mpr hC.1
  let Q : G.Walk (C[1]'(by omega)) (C[0]'(by omega)) :=
    (walkOfAdjChain L hL_ne hL_ch).copy hL_head hL_last
  have hQ_path : Q.IsPath := isPath_copy (walkOfAdjChain_isPath hL_ne hL_ch hL_nodup) _ _
  have hQ_len : Q.length = C.length - 1 := by
    have h1 := Walk.length_support Q
    rw [Walk.support_copy, walkOfAdjChain_support, hL_len] at h1
    omega
  refine ⟨C[0]'(by omega), Walk.cons h01 Q, ?_, by simp [hQ_len]; omega⟩
  rw [Walk.cons_isCycle_iff]
  refine ⟨hQ_path, fun hmem ↦ ?_⟩
  rw [Walk.edges_copy, mem_edges_walkOfAdjChain_iff] at hmem
  obtain ⟨i, hi, hEq⟩ := hmem
  rw [hL_len] at hi
  have hidx_eq : ∀ {a b : ℕ} (ha : a < C.length) (hb : b < C.length), C[a]'ha = C[b]'hb → a = b :=
    fun ha hb h ↦ (List.Nodup.getElem_inj_iff hC.1).mp h
  by_cases hlt : i + 1 < C.length - 1
  · have h1 : L[i]'(by omega) = C[i + 1]'(by omega) := by
      simp only [L, List.getElem_append_left (by simp; omega : i < (C.drop 1).length),
        List.getElem_drop]; congr 1; omega
    have h2 : L[i + 1]'(by omega) = C[i + 2]'(by omega) := by
      simp only [L, List.getElem_append_left (by simp; omega : i + 1 < (C.drop 1).length),
        List.getElem_drop]; congr 1; omega
    rw [h1, h2] at hEq
    rcases Sym2.eq_iff.mp hEq with ⟨ha, _⟩ | ⟨ha, _⟩
    · have := hidx_eq (by omega) (by omega) ha; omega
    · have := hidx_eq (by omega) (by omega) ha; omega
  · have hi_eq : i = C.length - 2 := by omega
    subst hi_eq
    have h1 : L[C.length - 2]'(by omega) = C[C.length - 1]'(by omega) := by
      simp only [L, List.getElem_append_left (by simp; omega : C.length - 2 < (C.drop 1).length),
        List.getElem_drop]; congr 1; omega
    have h2 : L[C.length - 2 + 1]'(by omega) = C[0]'(by omega) := by
      simp only [L, List.getElem_append_right (by simp; omega :
        (C.drop 1).length ≤ C.length - 2 + 1)]
      simp
    rw [h1, h2] at hEq
    rcases Sym2.eq_iff.mp hEq with ⟨_, hb⟩ | ⟨_, hb⟩
    · have := hidx_eq (by omega) (by omega) hb; omega
    · have := hidx_eq (by omega) (by omega) hb; omega

/-- Convert a combinatorial `Walk.IsCycle` into a `IsSimpleCycle` list. -/
theorem IsSimpleCycle.of_isCycle {G : SimpleGraph V} {u : V} {p : G.Walk u u}
    (hp : p.IsCycle) : IsSimpleCycle G p.support.dropLast := by
  have h3 : 3 ≤ p.length := hp.three_le_length
  have hlen : p.support.dropLast.length = p.length := by
    rw [List.length_dropLast, Walk.length_support]; omega
  have hnodup : p.support.dropLast.Nodup := by
    have htail : p.support.tail.Nodup := hp.support_nodup
    have hne : p.support ≠ [] := Walk.support_ne_nil p
    have hhead : p.support.head hne = u := Walk.head_support p
    have hlast : p.support.getLast hne = u := Walk.getLast_support p
    cases hs : p.support with
    | nil => exact (hne hs).elim
    | cons a t =>
      simp only [hs, List.head_cons] at hhead
      have htne : t ≠ [] := by
        have h1 := Walk.length_support p
        rw [hs] at h1
        intro h; subst h; simp only [List.length_cons, List.length_nil] at h1; omega
      simp only [hs, List.getLast_cons htne] at hlast
      have htl_eq : t = t.dropLast ++ [u] := by
        simpa [hlast] using (List.dropLast_append_getLast htne).symm
      rw [hs, List.tail_cons] at htail
      rw [List.dropLast_cons_of_ne_nil htne, List.nodup_cons, hhead]
      rw [htl_eq, List.nodup_append] at htail
      exact ⟨fun hu ↦ htail.2.2 u hu u (List.mem_singleton_self u) rfl, htail.1⟩
  refine ⟨hnodup, by omega, fun i hi ↦ ?_⟩
  rw [List.getElem_dropLast hi]
  by_cases hlt : i + 1 < p.support.dropLast.length
  · have hmod : (i + 1) % p.support.dropLast.length = i + 1 := Nat.mod_eq_of_lt hlt
    simp only [hmod, List.getElem_dropLast hlt]
    exact isAdjChain_support p i (by rw [Walk.length_support]; omega)
  · have hi_eq : i + 1 = p.support.dropLast.length := by omega
    have hmod : (i + 1) % p.support.dropLast.length = 0 := by rw [hi_eq, Nat.mod_self]
    simp only [hmod, List.getElem_dropLast (by omega : 0 < p.support.dropLast.length)]
    have h0 : p.support[0]'(by rw [Walk.length_support]; omega) = u := by simp
    have hlast : p.support[i + 1]'(by rw [Walk.length_support]; omega) = u := by
      have h1 := Walk.getLast_support p
      rw [List.getLast_eq_getElem] at h1
      have hidx : i + 1 = p.support.length - 1 := by rw [Walk.length_support]; omega
      simpa only [hidx] using h1
    have heq : p.support[0]'(by rw [Walk.length_support]; omega) =
        p.support[i + 1]'(by rw [Walk.length_support]; omega) := h0.trans hlast.symm
    rw [heq]
    exact isAdjChain_support p i (by rw [Walk.length_support]; omega)

/-- Every finite $2$-vertex-connected simple graph contains a simple cycle list. -/
theorem exists_isSimpleCycle_of_isVertexConnected_two [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) : ∃ C : List V, IsSimpleCycle G C := by
  have hcard : 3 ≤ Nat.card V := h2.add_one_le_natCard
  have hconn := h2.connected (by decide)
  obtain ⟨u, v, huv⟩ : ∃ u v : V, u ≠ v := by
    have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    exact exists_pair_ne V
  obtain ⟨p⟩ := hconn.preconnected u v
  have hnotnil : ¬ p.Nil := Walk.not_nil_of_ne huv
  obtain ⟨c, hc, _⟩ := h2.exists_isCycle_mem_edges u (G.mem_edgeSet.mpr (p.adj_snd hnotnil))
  exact ⟨c.support.dropLast, IsSimpleCycle.of_isCycle hc⟩

end SimpleCycles

/-! ### 2. Cycle curves, Jordan separation, and alternating crossing -/

section CycleCurve

variable {V : Type*}

/-- The closed planar trace of a cycle vertex list `C` in a drawing `(ν, γ)`. -/
def cycleCurve {G : SimpleGraph V} (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (C : List V) : Set ℂ :=
  ⋃ (u : V) (v : V) (h : G.Adj u v) (_ : s(u, v) ∈ cycleEdgeSet C), range (γ h)

lemma mem_cycleCurve_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V} {z : ℂ} :
    z ∈ cycleCurve ν γ C ↔
      ∃ (u v : V) (h : G.Adj u v), s(u, v) ∈ cycleEdgeSet C ∧ z ∈ range (γ h) := by
  simp only [cycleCurve, mem_iUnion, exists_prop]

@[simp]
lemma cycleCurve_rotate {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (C : List V) (k : ℕ) :
    cycleCurve ν γ (C.rotate k) = cycleCurve ν γ C := by
  simp only [cycleCurve, cycleEdgeSet_rotate]

@[simp]
lemma cycleCurve_reverse {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (C : List V) :
    cycleCurve ν γ C.reverse = cycleCurve ν γ C := by
  simp only [cycleCurve, cycleEdgeSet_reverse]

lemma mem_range_walkPath_iff_edges {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ) :
    ∀ {u v : V} (p : G.Walk u v) {z : ℂ},
      z ∈ range (walkPath γ p) ↔
        z = ν u ∨ ∃ (a b : V) (hab : G.Adj a b), s(a, b) ∈ p.edges ∧ z ∈ range (γ hab)
  | _, _, .nil, _ => by simp
  | u, w, .cons h .nil, z => by
    simp only [walkPath_cons_nil, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    refine ⟨fun hz ↦ Or.inr ⟨u, w, h, rfl, hz⟩, ?_⟩
    rintro (rfl | ⟨a, b, hab, heq, hz⟩)
    · exact (γ h).source_mem_range
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hz
      · rwa [← hD.range_symm h]
  | u, _, .cons (v := w) h (.cons h' q), z => by
    rw [walkPath_cons_cons, _root_.Path.trans_range, mem_union,
      mem_range_walkPath_iff_edges hD (.cons h' q)]
    simp only [Walk.edges_cons, List.mem_cons]
    refine ⟨?_, ?_⟩
    · rintro (hz | rfl | ⟨a, b, hab, he, hz⟩)
      · exact Or.inr ⟨u, w, h, Or.inl rfl, hz⟩
      · exact Or.inr ⟨u, w, h, Or.inl rfl, (γ h).target_mem_range⟩
      · exact Or.inr ⟨a, b, hab, Or.inr he, hz⟩
    · rintro (rfl | ⟨a, b, hab, heq | he, hz⟩)
      · exact Or.inl (γ h).source_mem_range
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl hz
        · left; rwa [← hD.range_symm h]
      · exact Or.inr (Or.inr ⟨a, b, hab, he, hz⟩)

lemma vertex_mem_range_walkPath {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v : V} (p : G.Walk u v) {x : V} (hx : x ∈ p.support) :
    ν x ∈ range (walkPath γ p) := by
  rw [mem_range_walkPath_iff_edges hD]
  cases p with
  | nil =>
    rw [Walk.support_nil, List.mem_singleton] at hx
    exact Or.inl (congrArg ν hx)
  | cons h q =>
    obtain ⟨e, he, hxe⟩ :=
      (Walk.mem_support_iff_exists_mem_edges_of_not_nil Walk.not_nil_cons).mp hx
    refine Sym2.ind (fun a b he hxe ↦ ?_) e he hxe
    have hab : G.Adj a b := Walk.edges_subset_edgeSet (Walk.cons h q) he
    rcases Sym2.mem_iff.mp hxe with rfl | rfl
    · exact Or.inr ⟨x, b, hab, he, (γ hab).source_mem_range⟩
    · exact Or.inr ⟨a, x, hab, he, (γ hab).target_mem_range⟩

lemma range_walkPath_inter_eq_pair {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {a b : V} (hab : a ≠ b) {P₁ P₂ : G.Walk a b}
    (hdisjV : ∀ x ∈ P₁.support, x ∈ P₂.support → x = a ∨ x = b)
    (hdisjE : ∀ e ∈ P₁.edges, e ∉ P₂.edges) :
    range (walkPath γ P₁) ∩ range (walkPath γ P₂) = {ν a, ν b} := by
  apply Subset.antisymm
  · rintro z ⟨hz1, hz2⟩
    rw [mem_range_walkPath_iff_edges hD] at hz1 hz2
    rcases hz1 with rfl | ⟨u1, v1, h1, he1, hz1⟩
    · exact Or.inl rfl
    rcases hz2 with rfl | ⟨u2, v2, h2, he2, hz2⟩
    · exact Or.inl rfl
    have hne : s(u1, v1) ≠ s(u2, v2) := fun heq ↦ hdisjE s(u1, v1) he1 (heq ▸ he2)
    obtain ⟨rfl | rfl, hEq | hEq⟩ := hD.endpoints_of_mem_inter_range h1 h2 hne hz1 hz2
    · have hu := hD.injective_vertex hEq
      rcases hdisjV u1 (P₁.fst_mem_support_of_mem_edges he1)
        (hu ▸ P₂.fst_mem_support_of_mem_edges he2) with rfl | rfl <;> simp
    · have hu := hD.injective_vertex hEq
      rcases hdisjV u1 (P₁.fst_mem_support_of_mem_edges he1)
        (hu ▸ P₂.snd_mem_support_of_mem_edges he2) with rfl | rfl <;> simp
    · have hv := hD.injective_vertex hEq
      rcases hdisjV v1 (P₁.snd_mem_support_of_mem_edges he1)
        (hv ▸ P₂.fst_mem_support_of_mem_edges he2) with rfl | rfl <;> simp
    · have hv := hD.injective_vertex hEq
      rcases hdisjV v1 (P₁.snd_mem_support_of_mem_edges he1)
        (hv ▸ P₂.snd_mem_support_of_mem_edges he2) with rfl | rfl <;> simp
  · rintro _ (rfl | rfl)
    · exact ⟨(walkPath γ P₁).source_mem_range, (walkPath γ P₂).source_mem_range⟩
    · exact ⟨(walkPath γ P₁).target_mem_range, (walkPath γ P₂).target_mem_range⟩

lemma cycleCurve_eq_range_union {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {C : List V} {a b : V} (hab : a ≠ b) {P₁ P₂ : G.Walk a b}
    (hcovE : ∀ e, e ∈ cycleEdgeSet C ↔ e ∈ P₁.edges ∨ e ∈ P₂.edges) :
    cycleCurve ν γ C = range (walkPath γ P₁) ∪ range (walkPath γ P₂) := by
  ext z
  simp only [cycleCurve, mem_iUnion, mem_union, mem_range_walkPath_iff_edges hD]
  constructor
  · rintro ⟨u, v, huv, he, hz⟩
    rcases (hcovE s(u, v)).mp he with h1 | h2
    · exact Or.inl (Or.inr ⟨u, v, huv, h1, hz⟩)
    · exact Or.inr (Or.inr ⟨u, v, huv, h2, hz⟩)
  · rintro ((rfl | ⟨u, v, huv, h1, hz⟩) | (rfl | ⟨u, v, huv, h2, hz⟩))
    · cases P₁ with
      | nil => exact (hab rfl).elim
      | cons h1 _ =>
        exact ⟨a, _, h1, (hcovE _).mpr (Or.inl (by simp)), (γ h1).source_mem_range⟩
    · exact ⟨u, v, huv, (hcovE _).mpr (Or.inl h1), hz⟩
    · cases P₂ with
      | nil => exact (hab rfl).elim
      | cons h2 _ =>
        exact ⟨a, _, h2, (hcovE _).mpr (Or.inr (by simp)), (γ h2).source_mem_range⟩
    · exact ⟨u, v, huv, (hcovE _).mpr (Or.inr h2), hz⟩

/-- Every simple cycle `C` in a planar drawing traces a planar Jordan curve `cycleCurve ν γ C`. -/
theorem IsPlanarDrawing.isJordanCurve_cycleCurve {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {C : List V} (hC : IsSimpleCycle G C) : IsJordanCurve (cycleCurve ν γ C) := by
  have hlen := hC.2.1
  have hne : C[0]'(by omega) ≠ C[1]'(by omega) := fun h ↦ by
    have := (List.Nodup.getElem_inj_iff hC.1).mp h
    omega
  obtain ⟨P₁, P₂, hP₁, hP₂, -, -, hdisjV, -, hcovE, hdisjE⟩ :=
    hC.split_at_zero_k (k := 1) (by omega) (by omega)
  rw [cycleCurve_eq_range_union hD hne hcovE]
  exact isJordanCurve_range_union_range_of_inter_eq_pair
    (hD.injective_walkPath hP₁ hne) (hD.injective_walkPath hP₂ hne)
    (range_walkPath_inter_eq_pair hD hne hdisjV hdisjE)

/-- Every vertex on a simple cycle `C` has its image in `cycleCurve ν γ C`. -/
lemma IsSimpleCycle.vertex_mem_cycleCurve {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {C : List V} (hC : IsSimpleCycle G C) {x : V} (hx : x ∈ C) :
    ν x ∈ cycleCurve ν γ C := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hadj := hC.2.2 i hi
  exact mem_iUnion.mpr ⟨C[i], mem_iUnion.mpr ⟨C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)),
    mem_iUnion.mpr ⟨hadj, mem_iUnion.mpr ⟨⟨i, hi, rfl⟩, (γ hadj).source_mem_range⟩⟩⟩⟩

/-- In a planar drawing, a vertex image `ν x` lies on `cycleCurve ν γ C` iff `x ∈ C`. -/
theorem IsPlanarDrawing.mem_cycleCurve_vertex_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {C : List V} (hC : IsSimpleCycle G C) {x : V} :
    ν x ∈ cycleCurve ν γ C ↔ x ∈ C := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hC.vertex_mem_cycleCurve hx⟩
  simp only [cycleCurve, mem_iUnion] at hx
  obtain ⟨u, v, huv, he, hz⟩ := hx
  by_contra hxC
  have hmem := mem_of_mem_cycleEdgeSet he
  exact hD.vertex_notMem_range huv
    (by rintro rfl; exact hxC hmem.1) (by rintro rfl; exact hxC hmem.2) hz

/-- The trace of any edge in `cycleEdgeSet C` is contained in `cycleCurve ν γ C`. -/
lemma edge_range_subset_cycleCurve {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    {u v : V} (huv : G.Adj u v) (he : s(u, v) ∈ cycleEdgeSet C) :
    range (γ huv) ⊆ cycleCurve ν γ C := fun _ hz ↦
  mem_iUnion.mpr ⟨u, mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨huv, mem_iUnion.mpr ⟨he, hz⟩⟩⟩⟩

/-- The open interior of any edge not on `C` is disjoint from `cycleCurve ν γ C`. -/
theorem IsPlanarDrawing.disjoint_image_Ioo_cycleCurve {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {C : List V} {u v : V} (huv : G.Adj u v) (he : s(u, v) ∉ cycleEdgeSet C) :
    Disjoint (γ huv '' Ioo (0 : I) 1) (cycleCurve ν γ C) := by
  refine disjoint_left.mpr fun z hz hzC ↦ ?_
  simp only [cycleCurve, mem_iUnion] at hzC
  obtain ⟨a, b, hab, heab, hzab⟩ := hzC
  have hne : s(u, v) ≠ s(a, b) := fun hEq ↦ he (hEq ▸ heab)
  exact disjoint_left.mp (hD.disjoint_image_Ioo_range_of_ne huv hab hne) hz hzab

/-- Ambient homeomorphisms commute with `cycleCurve`. -/
lemma cycleCurve_map_homeomorph {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (e : ℂ ≃ₜ ℂ) (C : List V) :
    cycleCurve (e ∘ ν) (fun _ _ h ↦ (γ h).map e.continuous) C = e '' cycleCurve ν γ C := by
  ext w
  simp only [cycleCurve, mem_image, mem_iUnion, mem_range]
  constructor
  · rintro ⟨u, v, huv, he, t, rfl⟩
    exact ⟨γ huv t, ⟨u, v, huv, he, t, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨u, v, huv, he, t, rfl⟩, rfl⟩
    exact ⟨u, v, huv, he, t, rfl⟩

/-- Four vertices appearing in cyclic order `i < j < k < l` along `C` satisfy
`CurveSeparates (cycleCurve ν γ C) (ν C[i]) (ν C[k]) (ν C[j]) (ν C[l])`. -/
theorem IsPlanarDrawing.curveSeparates_cycleCurve {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {C : List V} (hC : IsSimpleCycle G C) {i j k l : ℕ}
    (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < C.length) :
    CurveSeparates (cycleCurve ν γ C)
      (ν (C[i]'(by omega))) (ν (C[k]'(by omega)))
      (ν (C[j]'(by omega))) (ν (C[l]'hl)) := by
  set n := C.length
  let C' := C.rotate i
  have hC' : IsSimpleCycle G C' := hC.rotate i
  have hlen' : C'.length = n := List.length_rotate C i
  have hget : ∀ (t : ℕ) (ht : i + t < n),
      C'[t]'(by omega) = C[i + t]'ht := fun t ht ↦ by
    simp only [C', List.getElem_rotate]
    have hmod : (t + i) % C.length = i + t := by rw [Nat.add_comm]; exact Nat.mod_eq_of_lt ht
    simp only [hmod]
  have h0 : C'[0]'(by omega) = C[i]'(by omega) := hget 0 (by omega)
  have hj' : C'[j - i]'(by omega) = C[j]'(by omega) := by
    have := hget (j - i) (by omega)
    have heq : i + (j - i) = j := by omega
    simpa only [heq] using this
  have hk' : C'[k - i]'(by omega) = C[k]'(by omega) := by
    have := hget (k - i) (by omega)
    have heq : i + (k - i) = k := by omega
    simpa only [heq] using this
  have hl' : C'[l - i]'(by omega) = C[l]'hl := by
    have := hget (l - i) (by omega)
    have heq : i + (l - i) = l := by omega
    simpa only [heq] using this
  have hidx_ne : ∀ {a b : ℕ} (ha : a < n) (hb : b < n), a ≠ b → C[a]'ha ≠ C[b]'hb :=
    fun ha hb hab hEq ↦ hab ((List.Nodup.getElem_inj_iff hC.1).mp hEq)
  have hne_ik : C'[0]'(by omega) ≠ C'[k - i]'(by omega) := by
    rw [h0, hk']; exact hidx_ne (by omega) (by omega) (by omega)
  obtain ⟨P₁, P₂, -, -, hsupp1, hsupp2, hdisjV, -, hcovE, hdisjE⟩ :=
    hC'.split_at_zero_k (k := k - i) (by omega) (by omega)
  rw [← cycleCurve_rotate C i]
  have hcov : range (walkPath γ P₁) ∪ range (walkPath γ P₂) = cycleCurve ν γ C' :=
    (cycleCurve_eq_range_union hD hne_ik hcovE).symm
  have hinter : range (walkPath γ P₁) ∩ range (walkPath γ P₂) ⊆
      {ν (C[i]'(by omega)), ν (C[k]'(by omega))} := by
    rw [range_walkPath_inter_eq_pair hD hne_ik hdisjV hdisjE, h0, hk']
  have hj_P₁ : C[j]'(by omega) ∈ P₁.support := by
    rw [hsupp1, ← hj']
    exact List.mem_iff_getElem.mpr
      ⟨j - i, by simp [hlen']; omega, by simp⟩
  have hl_P₂ : C[l]'hl ∈ P₂.support := by
    rw [hsupp2, ← hl']
    apply List.mem_cons_of_mem
    rw [List.mem_reverse]
    refine List.mem_iff_getElem.mpr ⟨l - k, by simp [hlen']; omega, ?_⟩
    simp only [List.getElem_drop]
    congr 1; omega
  refine curveSeparates_of_isClosed_cover
    (isCompact_range (walkPath γ P₁).continuous).isClosed
    (isCompact_range (walkPath γ P₂).continuous).isClosed
    hcov hinter
    (hC'.vertex_mem_cycleCurve (h0 ▸ List.getElem_mem (by omega)))
    (hC'.vertex_mem_cycleCurve (hk' ▸ List.getElem_mem (by omega)))
    (hD.injective_vertex.ne (hidx_ne (by omega) (by omega) (by omega)))
    (vertex_mem_range_walkPath hD P₁ hj_P₁)
    (by
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨hD.injective_vertex.ne (hidx_ne (by omega) (by omega) (by omega)),
        hD.injective_vertex.ne (hidx_ne (by omega) (by omega) (by omega))⟩)
    (vertex_mem_range_walkPath hD P₂ hl_P₂)
    (by
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨hD.injective_vertex.ne (hidx_ne hl (by omega) (by omega)),
        hD.injective_vertex.ne (hidx_ne hl (by omega) (by omega))⟩)

/-- Three internally vertex-disjoint, pairwise edge-disjoint simple paths between `a ≠ b` form a
planar `IsThetaTriad`. -/
theorem IsPlanarDrawing.isThetaTriad_of_paths {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {a b : V} (hab : a ≠ b) {P₁ P₂ P₃ : G.Walk a b}
    (hP₁ : P₁.IsPath) (hP₂ : P₂.IsPath) (hP₃ : P₃.IsPath)
    (hV₁₂ : ∀ x ∈ P₁.support, x ∈ P₂.support → x = a ∨ x = b)
    (hV₂₃ : ∀ x ∈ P₂.support, x ∈ P₃.support → x = a ∨ x = b)
    (hV₁₃ : ∀ x ∈ P₁.support, x ∈ P₃.support → x = a ∨ x = b)
    (hE₁₂ : ∀ e ∈ P₁.edges, e ∉ P₂.edges)
    (hE₂₃ : ∀ e ∈ P₂.edges, e ∉ P₃.edges)
    (hE₁₃ : ∀ e ∈ P₁.edges, e ∉ P₃.edges) :
    IsThetaTriad (walkPath γ P₁) (walkPath γ P₂) (walkPath γ P₃) := by
  rw [isThetaTriad_iff]
  exact ⟨hD.injective_walkPath hP₁ hab, hD.injective_walkPath hP₂ hab,
    hD.injective_walkPath hP₃ hab,
    range_walkPath_inter_eq_pair hD hab hV₁₂ hE₁₂,
    range_walkPath_inter_eq_pair hD hab hV₂₃ hE₂₃,
    range_walkPath_inter_eq_pair hD hab hV₁₃ hE₁₃⟩

end CycleCurve

end ChenYuPlanar
