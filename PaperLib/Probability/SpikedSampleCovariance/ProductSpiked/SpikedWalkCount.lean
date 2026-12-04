/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Logic.Equiv.Fin.Rotate

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Canonical closed-walk counting (Füredi–Komlós encoding)

This file proves the Füredi–Komlós combinatorial upper bound on the number of canonical closed
walks `w : Fin L → Fin v` with no self-loops and every undirected edge traversed at least twice:
`#{w : Fin L → Fin v | IsCanonicalWalk w} ≤ 4 ^ L * v ^ (6 * (L - 2 * (v - 1)))`.
-/

public section

open scoped Sym2

namespace ProbabilityTheory

section CanonicalWalkCounting

/-! ### Canonical closed walk counting (Füredi–Komlós encoding) -/

lemma finRotate_of_val_add_one_lt {L : ℕ} (s : Fin L) (hs : s.val + 1 < L) :
    finRotate L s = ⟨s.val + 1, hs⟩ := by
  cases L with
  | zero => omega
  | succ m =>
    have hm : s.val < m := by omega
    simpa using finRotate_of_lt hm

lemma finRotate_of_val_add_one_eq {L : ℕ} (s : Fin L) (hs : s.val + 1 = L) :
    finRotate L s = ⟨0, by omega⟩ := by
  cases L with
  | zero => omega
  | succ m =>
    have hsm : s = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
    subst hsm
    exact finRotate_last'

/-- The undirected edge traversed at step `s` of a cyclic walk `w : Fin L → Fin v`. -/
@[expose] def wEdge {L v : ℕ} (w : Fin L → Fin v) (s : Fin L) : Sym2 (Fin v) :=
  s(w s, w (finRotate L s))

lemma wEdge_def {L v : ℕ} (w : Fin L → Fin v) (s : Fin L) :
    wEdge w s = s(w s, w (finRotate L s)) := rfl

/-- The multiplicity of an undirected edge `e` in a cyclic walk `w : Fin L → Fin v`. -/
@[expose] def edgeMult {L v : ℕ} (w : Fin L → Fin v) (e : Sym2 (Fin v)) : ℕ :=
  (Finset.univ.filter fun t : Fin L ↦ wEdge w t = e).card

lemma edgeMult_def {L v : ℕ} (w : Fin L → Fin v) (e : Sym2 (Fin v)) :
    edgeMult w e = (Finset.univ.filter fun t : Fin L ↦ wEdge w t = e).card := rfl

/-- The index of the first step at which a cyclic walk `w : Fin L → Fin v` visits vertex `x`
(or `L` if `x` is never visited). -/
@[expose] def firstVisit {L v : ℕ} (w : Fin L → Fin v) (x : Fin v) : ℕ :=
  if h : (Finset.univ.filter fun s : Fin L ↦ w s = x).Nonempty then
    ((Finset.univ.filter fun s : Fin L ↦ w s = x).min' h).val
  else L

lemma firstVisit_def {L v : ℕ} (w : Fin L → Fin v) (x : Fin v) :
    firstVisit w x =
      if h : (Finset.univ.filter fun s : Fin L ↦ w s = x).Nonempty then
        ((Finset.univ.filter fun s : Fin L ↦ w s = x).min' h).val
      else L := rfl

/-- A cyclic walk `w : Fin L → Fin v` is canonical if it visits every vertex, discovers vertices
in strictly increasing order, has no self-loops, and traverses every undirected edge at least
twice. -/
structure IsCanonicalWalk {L v : ℕ} (w : Fin L → Fin v) : Prop where
  surj : Function.Surjective w
  strictMono_firstVisit : StrictMono (firstVisit w)
  no_loop : ∀ s : Fin L, w s ≠ w (finRotate L s)
  mult_ge_two : ∀ s : Fin L, 2 ≤ edgeMult w (wEdge w s)

lemma firstVisit_lt {L v : ℕ} {w : Fin L → Fin v} (hw : IsCanonicalWalk w) (x : Fin v) :
    firstVisit w x < L := by
  obtain ⟨s, hs⟩ := hw.surj x
  have hne : (Finset.univ.filter fun t : Fin L ↦ w t = x).Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  simp only [firstVisit, dite_eq_left hne]
  exact ((Finset.univ.filter fun t : Fin L ↦ w t = x).min' hne).isLt

lemma apply_firstVisit {L v : ℕ} {w : Fin L → Fin v} (hw : IsCanonicalWalk w)
    (x : Fin v) :
    w ⟨firstVisit w x, firstVisit_lt hw x⟩ = x := by
  obtain ⟨s, hs⟩ := hw.surj x
  have hne : (Finset.univ.filter fun t : Fin L ↦ w t = x).Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  have hmem := Finset.min'_mem (Finset.univ.filter fun t : Fin L ↦ w t = x) hne
  have heq : (⟨firstVisit w x, firstVisit_lt hw x⟩ : Fin L) =
      (Finset.univ.filter fun t : Fin L ↦ w t = x).min' hne := by
    ext; simp [firstVisit, dite_eq_left hne]
  rw [heq]
  exact (Finset.mem_filter.mp hmem).2

lemma firstVisit_le_of_eq {L v : ℕ} {w : Fin L → Fin v} (_hw : IsCanonicalWalk w)
    {s : Fin L} {x : Fin v} (hs : w s = x) :
    firstVisit w x ≤ s.val := by
  have hne : (Finset.univ.filter fun t : Fin L ↦ w t = x).Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  simp only [firstVisit, dite_eq_left hne]
  exact Finset.min'_le _ s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)

lemma firstVisit_zero {L v : ℕ} (hL : 0 < L) (hv : 0 < v) {w : Fin L → Fin v}
    (hw : IsCanonicalWalk w) :
    firstVisit w ⟨0, hv⟩ = 0 := by
  set x0 : Fin v := w ⟨0, hL⟩
  have hle0 : firstVisit w x0 ≤ 0 := firstVisit_le_of_eq hw (s := ⟨0, hL⟩) rfl
  by_contra hne
  have hpos : (⟨0, hv⟩ : Fin v) < x0 := by
    by_contra hle
    have hx : x0 = ⟨0, hv⟩ := Fin.ext (by simp [Fin.lt_def] at hle; omega)
    rw [hx] at hle0; omega
  have hlt := hw.strictMono_firstVisit (a := ⟨0, hv⟩) (b := x0) hpos
  omega

private lemma apply_zero_eq_zero {L v : ℕ} (hL : 0 < L) (hv : 0 < v) {w : Fin L → Fin v}
    (hw : IsCanonicalWalk w) :
    w ⟨0, hL⟩ = ⟨0, hv⟩ := by
  have h1 := apply_firstVisit hw ⟨0, hv⟩
  have h2 := firstVisit_zero hL hv hw
  simpa [h2] using h1

private lemma firstVisit_pos_of_pos {L v : ℕ} (hL : 0 < L) (hv : 0 < v) {w : Fin L → Fin v}
    (hw : IsCanonicalWalk w) {x : Fin v} (hx : 0 < x.val) :
    0 < firstVisit w x := by
  have hlt := hw.strictMono_firstVisit (a := ⟨0, hv⟩) (b := x) (Fin.mk_lt_mk.mpr hx)
  rw [firstVisit_zero hL hv hw] at hlt
  exact hlt

private def parentFn {L v : ℕ} (w : Fin L → Fin v) (x : Fin v) : Fin v :=
  if h : 0 < firstVisit w x ∧ firstVisit w x < L then
    w ⟨firstVisit w x - 1, by omega⟩
  else x

private lemma parentFn_lt {L v : ℕ} (hL : 0 < L) (hv : 0 < v) {w : Fin L → Fin v}
    (hw : IsCanonicalWalk w) {x : Fin v} (hx : 0 < x.val) :
    parentFn w x < x := by
  have hpos := firstVisit_pos_of_pos hL hv hw hx
  have hlt := firstVisit_lt hw x
  have hp : parentFn w x = w ⟨firstVisit w x - 1, by omega⟩ := by
    simp [parentFn, hpos, hlt]
  rw [hp]
  have hfv : firstVisit w (w ⟨firstVisit w x - 1, by omega⟩) ≤ firstVisit w x - 1 :=
    firstVisit_le_of_eq hw rfl
  exact hw.strictMono_firstVisit.lt_iff_lt.mp (by omega)

private lemma parentFn_zero {L v : ℕ} (hL : 0 < L) (hv : 0 < v) {w : Fin L → Fin v}
    (hw : IsCanonicalWalk w) :
    parentFn w ⟨0, hv⟩ = ⟨0, hv⟩ := by
  simp [parentFn, firstVisit_zero hL hv hw]

private lemma wEdge_discStep {L v : ℕ} (hL : 0 < L) (hv : 0 < v) {w : Fin L → Fin v}
    (hw : IsCanonicalWalk w) {x : Fin v} (hx : 0 < x.val) :
    wEdge w ⟨firstVisit w x - 1, by have := firstVisit_lt hw x; omega⟩ =
      s(parentFn w x, x) := by
  have hpos := firstVisit_pos_of_pos hL hv hw hx
  have hlt := firstVisit_lt hw x
  have hrot : finRotate L ⟨firstVisit w x - 1, by omega⟩ = ⟨firstVisit w x, hlt⟩ := by
    rw [finRotate_of_val_add_one_lt _ (by simp; omega)]
    ext; simp; omega
  simp only [wEdge, hrot, apply_firstVisit hw x, parentFn, hpos, hlt, and_self, ↓reduceDIte]

private def treeEdges {L v : ℕ} (w : Fin L → Fin v) : Finset (Sym2 (Fin v)) :=
  (Finset.univ.filter fun x : Fin v ↦ 0 < x.val).image fun x ↦ s(parentFn w x, x)

private lemma card_treeEdges {L v : ℕ} (hL : 0 < L) (hv : 0 < v) {w : Fin L → Fin v}
    (hw : IsCanonicalWalk w) :
    (treeEdges w).card = v - 1 := by
  have hinj : Set.InjOn (fun x : Fin v ↦ s(parentFn w x, x))
      ↑(Finset.univ.filter fun x : Fin v ↦ 0 < x.val) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hx hy
    have hpx := parentFn_lt hL hv hw hx
    have hpy := parentFn_lt hL hv hw hy
    rw [Sym2.eq_iff] at hxy
    rcases hxy with ⟨_, rfl⟩ | ⟨h1, h2⟩
    · rfl
    · exfalso; exact (hpx.trans_eq h2).not_gt (hpy.trans_eq h1.symm)
  rw [treeEdges, Finset.card_image_of_injOn hinj]
  have hcompl : (Finset.univ.filter fun x : Fin v ↦ 0 < x.val) =
      Finset.univ.erase ⟨0, hv⟩ := by
    ext x; simp [Fin.ext_iff, Nat.pos_iff_ne_zero]
  rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

private lemma treeEdges_subset_image {L v : ℕ} (hL : 0 < L) (hv : 0 < v) {w : Fin L → Fin v}
    (hw : IsCanonicalWalk w) :
    treeEdges w ⊆ Finset.univ.image (wEdge w) := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
  have hxpos : 0 < x.val := (Finset.mem_filter.mp hx).2
  refine Finset.mem_image.mpr ⟨⟨firstVisit w x - 1, by have := firstVisit_lt hw x; omega⟩,
    Finset.mem_univ _, wEdge_discStep hL hv hw hxpos⟩

lemma sub_one_le_card_image_wEdge {L v : ℕ} (hL : 0 < L) (hv : 0 < v) {w : Fin L → Fin v}
    (hw : IsCanonicalWalk w) :
    v - 1 ≤ (Finset.univ.image (wEdge w)).card := by
  rw [← card_treeEdges hL hv hw]
  exact Finset.card_le_card (treeEdges_subset_image hL hv hw)

lemma two_mul_sub_one_le_length {L v : ℕ} (hL : 0 < L) (hv : 0 < v) {w : Fin L → Fin v}
    (hw : IsCanonicalWalk w) :
    2 * (v - 1) ≤ L := by
  have hsum : ∑ e ∈ Finset.univ.image (wEdge w), edgeMult w e = L := by
    have hfib :=
      Finset.sum_card_fiberwise_eq_card_filter Finset.univ (Finset.univ.image (wEdge w)) (wEdge w)
    have hfilt : (Finset.univ.filter fun i : Fin L ↦ wEdge w i ∈ Finset.univ.image (wEdge w)) =
        Finset.univ :=
      Finset.filter_true_of_mem fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [hfilt, Finset.card_univ, Fintype.card_fin] at hfib
    simpa [edgeMult] using hfib
  have hge2 : ∀ e ∈ Finset.univ.image (wEdge w), 2 ≤ edgeMult w e := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨s, _, rfl⟩
    exact hw.mult_ge_two s
  have hcard : v - 1 ≤ (Finset.univ.image (wEdge w)).card :=
    sub_one_le_card_image_wEdge hL hv hw
  calc
    2 * (v - 1) ≤ 2 * (Finset.univ.image (wEdge w)).card := Nat.mul_le_mul_left 2 hcard
    _ = ∑ _e ∈ Finset.univ.image (wEdge w), 2 := by simp [Finset.sum_const, mul_comm]
    _ ≤ ∑ e ∈ Finset.univ.image (wEdge w), edgeMult w e := Finset.sum_le_sum hge2
    _ = L := hsum

private def stepKind {L v : ℕ} (w : Fin L → Fin v) (s : Fin L) : Fin 4 :=
  if wEdge w s ∉ treeEdges w ∨ 3 ≤ edgeMult w (wEdge w s) then 0
  else if firstVisit w (w (finRotate L s)) = s.val + 1 then 1
  else if 0 < (w s).val ∧ parentFn w (w s) = w (finRotate L s) then 2
  else 3

private lemma card_H_le {L v : ℕ} (hL : 0 < L) (hv : 0 < v) {w : Fin L → Fin v}
    (hw : IsCanonicalWalk w) :
    (Finset.univ.filter fun s : Fin L ↦ stepKind w s = 0).card ≤ 3 * (L - 2 * (v - 1)) := by
  set E := Finset.univ.image (wEdge w)
  set T := treeEdges w
  have hTE : T ⊆ E := treeEdges_subset_image hL hv hw
  have hTcard : T.card = v - 1 := card_treeEdges hL hv hw
  have hge2 : ∀ e ∈ E, 2 ≤ edgeMult w e := fun e he ↦ by
    rcases Finset.mem_image.mp he with ⟨s, _, rfl⟩
    exact hw.mult_ge_two s
  set T3 := T.filter fun e ↦ 3 ≤ edgeMult w e
  set N := E \ T
  have hH_eq : (Finset.univ.filter fun s : Fin L ↦ stepKind w s = 0) =
      Finset.univ.filter fun s : Fin L ↦ wEdge w s ∈ T3 ∪ N := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, T3, N,
      Finset.mem_sdiff]
    unfold stepKind
    have hsE : wEdge w s ∈ E := Finset.mem_image_of_mem _ (Finset.mem_univ s)
    split_ifs with h1 h2 h3
    · simp only [true_iff]
      rcases h1 with hnotT | hge3
      · exact Or.inr ⟨hsE, hnotT⟩
      · by_cases hT : wEdge w s ∈ T
        · exact Or.inl ⟨hT, hge3⟩
        · exact Or.inr ⟨hsE, hT⟩
    · simp only [Fin.reduceEq, false_iff, not_or, not_and, not_le]
      push Not at h1
      exact ⟨fun _ ↦ by omega, fun _ hnot ↦ hnot h1.1⟩
    · simp only [Fin.reduceEq, false_iff, not_or, not_and, not_le]
      push Not at h1
      exact ⟨fun _ ↦ by omega, fun _ hnot ↦ hnot h1.1⟩
    · simp only [Fin.reduceEq, false_iff, not_or, not_and, not_le]
      push Not at h1
      exact ⟨fun _ ↦ by omega, fun _ hnot ↦ hnot h1.1⟩
  have hcardH : (Finset.univ.filter fun s : Fin L ↦ stepKind w s = 0).card =
      (∑ e ∈ T3, edgeMult w e) + (∑ e ∈ N, edgeMult w e) := by
    rw [hH_eq]
    have hdisj : Disjoint T3 N :=
      Finset.disjoint_left.mpr fun e he1 he2 ↦
        (Finset.mem_sdiff.mp he2).2 (Finset.mem_filter.mp he1).1
    rw [← Finset.sum_union hdisj]
    have hfib := Finset.sum_card_fiberwise_eq_card_filter Finset.univ (T3 ∪ N) (wEdge w)
    simpa [edgeMult] using hfib.symm
  have htot : (∑ e ∈ T, edgeMult w e) + (∑ e ∈ N, edgeMult w e) = L := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hTE]
    have hfib := Finset.sum_card_fiberwise_eq_card_filter Finset.univ E (wEdge w)
    have hfilt : (Finset.univ.filter fun i : Fin L ↦ wEdge w i ∈ E) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [hfilt, Finset.card_univ, Fintype.card_fin] at hfib
    simpa [edgeMult] using hfib
  have hT_sub : ∑ e ∈ T, (edgeMult w e - 2) = (∑ e ∈ T, edgeMult w e) - 2 * (v - 1) := by
    have hadd :
        (∑ e ∈ T, (edgeMult w e - 2)) + ∑ _e ∈ T, 2 = ∑ e ∈ T, edgeMult w e := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have := hge2 e (hTE he); omega
    have h2T : ∑ _e ∈ T, 2 = 2 * (v - 1) := by simp [Finset.sum_const, hTcard, mul_comm]
    omega
  have hT3_eq : ∑ e ∈ T3, (edgeMult w e - 2) = ∑ e ∈ T, (edgeMult w e - 2) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun e heT he3 ↦ ?_
    have h2 := hge2 e (hTE heT)
    simp only [T3, Finset.mem_filter, heT, true_and, not_le] at he3
    omega
  have hexcess :
      (∑ e ∈ T3, (edgeMult w e - 2)) + (∑ e ∈ N, edgeMult w e) = L - 2 * (v - 1) := by
    have hTge : 2 * (v - 1) ≤ ∑ e ∈ T, edgeMult w e := by
      calc 2 * (v - 1) = ∑ _e ∈ T, 2 := by simp [Finset.sum_const, hTcard, mul_comm]
        _ ≤ ∑ e ∈ T, edgeMult w e := Finset.sum_le_sum fun e he ↦ hge2 e (hTE he)
    omega
  have hT3_le : ∑ e ∈ T3, edgeMult w e ≤ 3 * ∑ e ∈ T3, (edgeMult w e - 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e he ↦ ?_
    have := (Finset.mem_filter.mp he).2; omega
  have hN_le : ∑ e ∈ N, edgeMult w e ≤ 3 * ∑ e ∈ N, edgeMult w e := by omega
  omega

private def inSubtreeAux {L v : ℕ} (w : Fin L → Fin v) : ℕ → Fin v → Fin v → Bool
  | 0, x, y => decide (y = x)
  | n + 1, x, y => if y = x then true else inSubtreeAux w n x (parentFn w y)

private def inSubtree {L v : ℕ} (w : Fin L → Fin v) (x y : Fin v) : Bool :=
  inSubtreeAux w v x y

private lemma inSubtreeAux_self {L v : ℕ} (w : Fin L → Fin v) (n : ℕ) (x : Fin v) :
    inSubtreeAux w n x x = true := by
  cases n <;> simp [inSubtreeAux]

private lemma inSubtreeAux_zero_of_ne {L v : ℕ} (hL : 0 < L) (hv : 0 < v) {w : Fin L → Fin v}
    (hw : IsCanonicalWalk w) (n : ℕ) {x : Fin v} (hx : 0 < x.val) :
    inSubtreeAux w n x ⟨0, hv⟩ = false := by
  induction n with
  | zero =>
    simp only [inSubtreeAux, decide_eq_false_iff_not, Fin.ext_iff]
    change 0 ≠ x.val; omega
  | succ n ih =>
    have hne : (⟨0, hv⟩ : Fin v) ≠ x := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    simp only [inSubtreeAux, hne, ↓reduceIte, parentFn_zero hL hv hw]
    exact ih

private lemma inSubtreeAux_eq_of_le {L v : ℕ} (hL : 0 < L) (hv : 0 < v) {w : Fin L → Fin v}
    (hw : IsCanonicalWalk w) (n : ℕ) (x y : Fin v) (hy : y.val ≤ n) :
    inSubtreeAux w (n + 1) x y = inSubtreeAux w n x y := by
  induction n generalizing y with
  | zero =>
    have hy0 : y = ⟨0, hv⟩ := Fin.ext (by simp; omega)
    rw [hy0]
    by_cases hx : x = ⟨0, hv⟩
    · subst hx; simp [inSubtreeAux]
    · have hxpos : 0 < x.val := by
        by_contra h; exact hx (Fin.ext (by simp; omega))
      rw [inSubtreeAux_zero_of_ne hL hv hw 1 hxpos, inSubtreeAux_zero_of_ne hL hv hw 0 hxpos]
  | succ n ih =>
    simp only [inSubtreeAux]
    by_cases hxy : y = x
    · simp [hxy]
    · simp only [hxy, ↓reduceIte]
      by_cases hy0 : y.val = 0
      · have hy' : y = ⟨0, hv⟩ := Fin.ext hy0
        have hxpos : 0 < x.val := by
          by_contra h; exact hxy (by rw [hy']; exact Fin.ext (by simp; omega))
        have hne' : (⟨0, hv⟩ : Fin v) ≠ x := by rwa [← hy']
        rw [hy', parentFn_zero hL hv hw]
        simp only [hne', ↓reduceIte, parentFn_zero hL hv hw,
          inSubtreeAux_zero_of_ne hL hv hw n hxpos]
      · have hypos : 0 < y.val := Nat.pos_of_ne_zero hy0
        have hplt := parentFn_lt hL hv hw hypos
        exact ih (parentFn w y) (by exact Nat.lt_succ_iff.mp (lt_of_lt_of_le hplt hy))

private lemma inSubtree_self {L v : ℕ} (w : Fin L → Fin v) (x : Fin v) :
    inSubtree w x x = true :=
  inSubtreeAux_self w v x

private lemma inSubtree_step {L v : ℕ} (hL : 0 < L) (hv : 0 < v) {w : Fin L → Fin v}
    (hw : IsCanonicalWalk w) {x y : Fin v} (hy : y ≠ x) :
    inSubtree w x y = inSubtree w x (parentFn w y) := by
  cases v with
  | zero => omega
  | succ m =>
    have h1 : inSubtree w x y = inSubtreeAux w m x (parentFn w y) := by
      simp [inSubtree, inSubtreeAux, hy]
    rw [h1]
    by_cases hy0 : y.val = 0
    · have hy' : y = ⟨0, hv⟩ := Fin.ext hy0
      have hxpos : 0 < x.val := by
        by_contra h; exact hy (by rw [hy']; exact Fin.ext (by simp; omega))
      rw [hy', parentFn_zero hL hv hw,
        inSubtreeAux_zero_of_ne hL hv hw m hxpos,
        inSubtree, inSubtreeAux_zero_of_ne hL hv hw (m + 1) hxpos]
    · have hplt := parentFn_lt hL hv hw (Nat.pos_of_ne_zero hy0)
      exact (inSubtreeAux_eq_of_le hL hv hw m x (parentFn w y) (by omega)).symm

private lemma le_of_inSubtree {L v : ℕ} (hL : 0 < L) (hv : 0 < v) {w : Fin L → Fin v}
    (hw : IsCanonicalWalk w) {x y : Fin v} (h : inSubtree w x y = true) :
    x ≤ y := by
  suffices ∀ n (y : Fin v), inSubtreeAux w n x y = true → x ≤ y from this v y h
  intro n
  induction n with
  | zero =>
    intro y hy
    simp only [inSubtreeAux, decide_eq_true_eq] at hy
    exact hy ▸ le_rfl
  | succ n ih =>
    intro y hy
    simp only [inSubtreeAux] at hy
    by_cases hxy : y = x
    · exact hxy ▸ le_rfl
    · simp only [hxy, ↓reduceIte] at hy
      by_cases hy0 : y.val = 0
      · have hy' : y = ⟨0, hv⟩ := Fin.ext hy0
        have hxpos : 0 < x.val := by
          by_contra h'; exact hxy (by rw [hy']; exact Fin.ext (by simp; omega))
        rw [hy', parentFn_zero hL hv hw, inSubtreeAux_zero_of_ne hL hv hw n hxpos] at hy
        exact absurd hy (by decide)
      · exact (ih (parentFn w y) hy).trans (parentFn_lt hL hv hw (Nat.pos_of_ne_zero hy0)).le

private lemma boundary_crossing_eq {L v : ℕ} (hL : 0 < L) (hv : 0 < v) {w : Fin L → Fin v}
    (hw : IsCanonicalWalk w) {x : Fin v} {t : Fin L}
    (hT : wEdge w t ∈ treeEdges w)
    (hne : inSubtree w x (w t) ≠ inSubtree w x (w (finRotate L t))) :
    wEdge w t = s(parentFn w x, x) := by
  rcases Finset.mem_image.mp hT with ⟨z, hz, hz_eq⟩
  have hzx : z = x := by
    by_contra hne_zx
    have hstep := inSubtree_step hL hv hw hne_zx
    rw [wEdge, Sym2.eq_iff] at hz_eq
    rcases hz_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne (by rw [← h1, ← h2, hstep])
    · exact hne (by rw [← h1, ← h2, hstep])
  rw [← hz_eq, hzx]

private lemma dStep_spec {L v : ℕ} (hL : 0 < L) (hv : 0 < v) {w : Fin L → Fin v}
    (hw : IsCanonicalWalk w) {s : Fin L} (hs : stepKind w s = 3) :
    wEdge w s ∈ treeEdges w ∧ edgeMult w (wEdge w s) = 2 ∧
      s.val + 1 < L ∧ 0 < (w (finRotate L s)).val ∧
      parentFn w (w (finRotate L s)) = w s ∧
      firstVisit w (w (finRotate L s)) < s.val + 1 := by
  have hnotH : ¬ (wEdge w s ∉ treeEdges w ∨ 3 ≤ edgeMult w (wEdge w s)) := by
    intro h; simp only [stepKind, h, ↓reduceIte] at hs; exact absurd hs (by decide)
  push Not at hnotH
  obtain ⟨hT, hlt3⟩ := hnotH
  have hmult2 : edgeMult w (wEdge w s) = 2 := by have := hw.mult_ge_two s; omega
  have hnot3 : ¬ 3 ≤ edgeMult w (wEdge w s) := by omega
  have hnotF : firstVisit w (w (finRotate L s)) ≠ s.val + 1 := by
    intro h
    simp only [stepKind, hT, not_true_eq_false, hnot3, or_self, ↓reduceIte, h] at hs
    exact absurd hs (by decide)
  have hnotR : ¬ (0 < (w s).val ∧ parentFn w (w s) = w (finRotate L s)) := by
    intro h
    simp only [stepKind, hT, not_true_eq_false, hnot3, or_self, ↓reduceIte, hnotF, h] at hs
    exact absurd hs (by decide)
  rcases Finset.mem_image.mp hT with ⟨z, hz, hz_eq⟩
  have hzpos : 0 < z.val := (Finset.mem_filter.mp hz).2
  rw [wEdge, Sym2.eq_iff] at hz_eq
  have hdir : 0 < (w (finRotate L s)).val ∧ parentFn w (w (finRotate L s)) = w s := by
    rcases hz_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h2]; exact ⟨hzpos, h1⟩
    · exfalso; exact hnotR ⟨h2 ▸ hzpos, by rw [← h2, h1]⟩
  have hslt : s.val + 1 < L := by
    by_contra hge
    have heq : s.val + 1 = L := by omega
    have hrot := finRotate_of_val_add_one_eq s heq
    rw [hrot, apply_zero_eq_zero hL hv hw] at hdir
    exact (Nat.lt_irrefl 0) hdir.1
  have hrot : finRotate L s = ⟨s.val + 1, hslt⟩ := finRotate_of_val_add_one_lt s hslt
  have hfv_le : firstVisit w (w (finRotate L s)) ≤ s.val + 1 := by
    have := firstVisit_le_of_eq hw (s := finRotate L s) rfl
    simpa [hrot] using this
  exact ⟨hT, hmult2, hslt, hdir.1, hdir.2, lt_of_le_of_ne hfv_le hnotF⟩

private lemma subtree_trap {L v : ℕ} (hL : 0 < L) (hv : 0 < v) {w : Fin L → Fin v}
    (hw : IsCanonicalWalk w) {s : Fin L} (hs : stepKind w s = 3)
    {b : Fin L} (hsb : s.val < b.val)
    (hnoH : ∀ t : Fin L, s.val < t.val → t.val < b.val → stepKind w t ≠ 0) :
    inSubtree w (w (finRotate L s)) (w b) = true := by
  obtain ⟨hT, hmult2, hslt, hxpos, hpar, hfv_lt⟩ := dStep_spec hL hv hw hs
  set x := w (finRotate L s)
  have hs0_lt : firstVisit w x - 1 < s.val := by
    have := firstVisit_pos_of_pos hL hv hw hxpos; omega
  set s0 : Fin L := ⟨firstVisit w x - 1, by have := firstVisit_lt hw x; omega⟩
  have hs0_edge : wEdge w s0 = s(parentFn w x, x) := wEdge_discStep hL hv hw hxpos
  have hs_edge : wEdge w s = s(parentFn w x, x) := by rw [wEdge, hpar]
  have hno_other : ∀ t : Fin L, s.val < t.val → wEdge w t ≠ s(parentFn w x, x) := by
    intro t ht heq
    have hsub : ({s0, s, t} : Finset (Fin L)) ⊆
        Finset.univ.filter fun r : Fin L ↦ wEdge w r = s(parentFn w x, x) := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hr with rfl | rfl | rfl <;> assumption
    have h3 : ({s0, s, t} : Finset (Fin L)).card = 3 := by
      have h1 : s0 ≠ s := fun h ↦ by have := congrArg Fin.val h; dsimp [s0] at this; omega
      have h2 : s0 ≠ t := fun h ↦ by have := congrArg Fin.val h; dsimp [s0] at this; omega
      have h3' : s ≠ t := fun h ↦ by have := congrArg Fin.val h; omega
      simp [h1, h2, h3']
    have hle := Finset.card_le_card hsub
    rw [h3] at hle
    have : edgeMult w (wEdge w s) ≥ 3 := by rw [hs_edge]; exact hle
    omega
  -- Induct on `d` from `0` to `b.val - (s.val + 1)`.
  suffices ∀ d : ℕ, ∀ h : s.val + 1 + d ≤ b.val,
      inSubtree w x (w ⟨s.val + 1 + d, by omega⟩) = true by
    have hfinal := this (b.val - (s.val + 1)) (by omega)
    have hidx : (⟨s.val + 1 + (b.val - (s.val + 1)), by omega⟩ : Fin L) = b := by
      ext; simp; omega
    rwa [hidx] at hfinal
  intro d
  induction d with
  | zero =>
    intro _
    have hrot : finRotate L s = ⟨s.val + 1 + 0, by omega⟩ := by
      simpa using finRotate_of_val_add_one_lt s hslt
    rw [← hrot]
    exact inSubtree_self w x
  | succ d ih =>
    intro hle
    have hprev := ih (by omega)
    set t : Fin L := ⟨s.val + 1 + d, by omega⟩
    have ht_notH : stepKind w t ≠ 0 := hnoH t (by dsimp [t]; omega) (by dsimp [t]; omega)
    have ht_T : wEdge w t ∈ treeEdges w := by
      by_contra hnot
      exact ht_notH (by simp [stepKind, hnot])
    have ht_ne : wEdge w t ≠ s(parentFn w x, x) := hno_other t (by dsimp [t]; omega)
    have heq_sub : inSubtree w x (w t) = inSubtree w x (w (finRotate L t)) := by
      by_contra hne
      exact ht_ne (boundary_crossing_eq hL hv hw ht_T hne)
    have hrot_t : finRotate L t = ⟨s.val + 1 + (d + 1), by omega⟩ := by
      rw [finRotate_of_val_add_one_lt t (by dsimp [t]; omega)]
      ext; dsimp [t]; omega
    rw [← hrot_t, ← heq_sub]
    exact hprev

private lemma pre_segment_discovery {L v : ℕ} (hL : 0 < L) (hv : 0 < v) {w : Fin L → Fin v}
    (hw : IsCanonicalWalk w) {s : Fin L} (hs : stepKind w s = 3)
    {a : ℕ} (has : a ≤ s.val)
    (hnoH : ∀ t : Fin L, a ≤ t.val → t.val ≤ s.val → stepKind w t ≠ 0) :
    firstVisit w (w (finRotate L s)) ≤ a := by
  obtain ⟨_, hmult2, hslt, hxpos, hpar, hfv_lt⟩ := dStep_spec hL hv hw hs
  set x := w (finRotate L s)
  by_contra hgt
  push Not at hgt
  set fv := firstVisit w x
  have hfv_ltL : fv < L := firstVisit_lt hw x
  set s0 : Fin L := ⟨fv - 1, by omega⟩
  -- At `fv`, `w fv = x` is in `subtree x`, while at `s`, `w s = parent x < x` is outside it.
  have hstart : inSubtree w x (w ⟨fv, hfv_ltL⟩) = true := by
    rw [apply_firstVisit hw x]; exact inSubtree_self w x
  have hend : inSubtree w x (w s) = false := by
    by_contra htr
    have htrue : inSubtree w x (w s) = true := by cases h : inSubtree w x (w s) <;> simp_all
    have hle := le_of_inSubtree hL hv hw htrue
    have hlt := parentFn_lt hL hv hw hxpos
    rw [hpar] at hlt
    exact hlt.not_ge hle
  -- Find an index `t ∈ [fv, s)` where `inSubtree w x (w t)` changes from `true` to `false`.
  have hex : ∃ t : Fin L, fv ≤ t.val ∧ t.val < s.val ∧
      inSubtree w x (w t) ≠ inSubtree w x (w (finRotate L t)) := by
    by_contra hnone
    push Not at hnone
    have hall : ∀ d : ℕ, ∀ h : fv + d ≤ s.val,
        inSubtree w x (w ⟨fv + d, by omega⟩) = true := by
      intro d
      induction d with
      | zero => intro _; simpa using hstart
      | succ d ih =>
        intro hle
        set t : Fin L := ⟨fv + d, by omega⟩
        have heq := hnone t (by dsimp [t]; omega) (by dsimp [t]; omega)
        have hrot : finRotate L t = ⟨fv + (d + 1), by omega⟩ := by
          rw [finRotate_of_val_add_one_lt t (by dsimp [t]; omega)]
          ext; dsimp [t]; omega
        rw [← hrot, ← heq]
        exact ih (by omega)
    have hfin := hall (s.val - fv) (by omega)
    have hs_eq : (⟨fv + (s.val - fv), by omega⟩ : Fin L) = s := by ext; simp; omega
    rw [hs_eq, hend] at hfin
    exact Bool.false_ne_true hfin
  obtain ⟨t, ht1, ht2, htne⟩ := hex
  have ht_notH : stepKind w t ≠ 0 := hnoH t (by omega) (by omega)
  have ht_T : wEdge w t ∈ treeEdges w := by
    by_contra hnot; exact ht_notH (by simp [stepKind, hnot])
  have ht_edge : wEdge w t = s(parentFn w x, x) := boundary_crossing_eq hL hv hw ht_T htne
  have hs0_edge : wEdge w s0 = s(parentFn w x, x) := wEdge_discStep hL hv hw hxpos
  have hs_edge : wEdge w s = s(parentFn w x, x) := by rw [wEdge, hpar]
  have hsub : ({s0, t, s} : Finset (Fin L)) ⊆
      Finset.univ.filter fun r : Fin L ↦ wEdge w r = s(parentFn w x, x) := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hr with rfl | rfl | rfl <;> assumption
  have h3 : ({s0, t, s} : Finset (Fin L)).card = 3 := by
    have h1 : s0 ≠ t := fun h ↦ by have := congrArg Fin.val h; dsimp [s0] at this; omega
    have h2 : s0 ≠ s := fun h ↦ by have := congrArg Fin.val h; dsimp [s0] at this; omega
    have h3' : t ≠ s := fun h ↦ by have := congrArg Fin.val h; omega
    simp [h1, h2, h3']
  have hle := Finset.card_le_card hsub
  rw [h3] at hle
  have : edgeMult w (wEdge w s) ≥ 3 := by rw [hs_edge]; exact hle
  omega

private lemma unique_child_inSubtree {L v : ℕ} (hL : 0 < L) (hv : 0 < v) {w : Fin L → Fin v}
    (hw : IsCanonicalWalk w) {u xstar y z : Fin v}
    (hypos : 0 < y.val) (hzpos : 0 < z.val)
    (hypar : parentFn w y = u) (hzpar : parentFn w z = u)
    (hysub : inSubtree w y xstar = true) (hzsub : inSubtree w z xstar = true) :
    y = z := by
  suffices ∀ n (x : Fin v), x.val ≤ n →
      inSubtree w y x = true → inSubtree w z x = true → y = z from
    this xstar.val xstar le_rfl hysub hzsub
  intro n
  induction n with
  | zero =>
    intro x hx hyx _
    have hle := le_of_inSubtree hL hv hw hyx
    omega
  | succ n ih =>
    intro x hx hyx hzx
    by_cases hyEq : x = y
    · subst hyEq
      by_contra hne
      have h1 := inSubtree_step hL hv hw (x := z) (y := x) hne
      rw [h1, hypar] at hzx
      have hle := le_of_inSubtree hL hv hw hzx
      have hlt := parentFn_lt hL hv hw hzpos
      rw [hzpar] at hlt
      exact hlt.not_ge hle
    · by_cases hzEq : x = z
      · subst hzEq
        have h1 := inSubtree_step hL hv hw (x := y) (y := x) hyEq
        rw [h1, hzpar] at hyx
        have hle := le_of_inSubtree hL hv hw hyx
        have hlt := parentFn_lt hL hv hw hypos
        rw [hypar] at hlt
        exact (hlt.not_ge hle).elim
      · have hxpos : 0 < x.val := by
          have hle := le_of_inSubtree hL hv hw hyx; omega
        have hpx_lt := parentFn_lt hL hv hw hxpos
        rw [inSubtree_step hL hv hw hyEq] at hyx
        rw [inSubtree_step hL hv hw hzEq] at hzx
        exact ih (parentFn w x) (by omega) hyx hzx

private def prevH {L : ℕ} (kind : Fin L → Fin 4) (s : Fin L) : Option (Fin L) :=
  if h : (Finset.univ.filter fun t : Fin L ↦ t.val < s.val ∧ kind t = 0).Nonempty then
    some ((Finset.univ.filter fun t : Fin L ↦ t.val < s.val ∧ kind t = 0).max' h)
  else none

private def segTarget {L v : ℕ} (hv : 0 < v) (kind : Fin L → Fin 4)
    (w : Fin L → Fin v) (h : Fin L) : Fin v :=
  if hne : (Finset.univ.filter fun s : Fin L ↦ kind s = 3 ∧ prevH kind s = some h).Nonempty then
    w (finRotate L
      ((Finset.univ.filter fun s : Fin L ↦ kind s = 3 ∧ prevH kind s = some h).max' hne))
  else ⟨0, hv⟩

/-- **Füredi–Komlós canonical walk count**: for `0 < L` and `0 < v`, any finite set `CW` of
canonical closed walks `w : Fin L → Fin v` (surjective, vertices ordered by first visit, no
self-loops, every undirected edge traversed at least twice) has cardinality at most
`4 ^ L * v ^ (6 * (L - 2 * (v - 1)))`. -/
theorem card_canonicalWalks_le {L v : ℕ} (hL : 0 < L) (hv : 0 < v)
    (CW : Finset (Fin L → Fin v)) (hCW : ∀ w ∈ CW, IsCanonicalWalk w) :
    CW.card ≤ 4 ^ L * v ^ (6 * (L - 2 * (v - 1))) := by
  classical
  set GoodKinds : Finset (Fin L → Fin 4) :=
    Finset.univ.filter fun k ↦ (Finset.univ.filter fun s : Fin L ↦ k s = 0).card ≤
      3 * (L - 2 * (v - 1))
  have hmaps : ∀ w ∈ CW, stepKind w ∈ GoodKinds := fun w hw ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, card_H_le hL hv (hCW w hw)⟩
  have hfib_sum :
      CW.card = ∑ kind ∈ GoodKinds, (CW.filter fun w ↦ stepKind w = kind).card := by
    have := Finset.sum_card_fiberwise_eq_card_filter CW GoodKinds stepKind
    have hfilt : (CW.filter fun w ↦ stepKind w ∈ GoodKinds) = CW :=
      Finset.filter_true_of_mem hmaps
    rw [hfilt] at this
    exact this.symm
  have hfib_le : ∀ kind ∈ GoodKinds,
      (CW.filter fun w ↦ stepKind w = kind).card ≤ v ^ (6 * (L - 2 * (v - 1))) := by
    intro kind hkind
    set H := Finset.univ.filter fun s : Fin L ↦ kind s = 0
    have hHcard : H.card ≤ 3 * (L - 2 * (v - 1)) := (Finset.mem_filter.mp hkind).2
    -- Inject the fiber into `({h : Fin L // h ∈ H} → Fin v × Fin v)`.
    let enc (w : Fin L → Fin v) (h : {t : Fin L // t ∈ H}) : Fin v × Fin v :=
      (w (finRotate L h.1), segTarget hv kind w h.1)
    have hinj : Set.InjOn enc ↑(CW.filter fun w ↦ stepKind w = kind) := by
      intro w1 hw1 w2 hw2 henc
      have hcw1 : IsCanonicalWalk w1 := hCW w1 (Finset.mem_filter.mp hw1).1
      have hk1 : stepKind w1 = kind := (Finset.mem_filter.mp hw1).2
      have hcw2 : IsCanonicalWalk w2 := hCW w2 (Finset.mem_filter.mp hw2).1
      have hk2 : stepKind w2 = kind := (Finset.mem_filter.mp hw2).2
      -- Prove `w1 t = w2 t` by strong induction on `t.val`.
      suffices ∀ m (t : Fin L), t.val = m → w1 t = w2 t by
        funext t; exact this t.val t rfl
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro t ht
        cases m with
        | zero =>
          have ht0 : t = ⟨0, hL⟩ := Fin.ext ht
          rw [ht0, apply_zero_eq_zero hL hv hcw1, apply_zero_eq_zero hL hv hcw2]
        | succ s_val =>
          set s : Fin L := ⟨s_val, by omega⟩
          have hslt : s.val + 1 < L := by dsimp [s]; omega
          have hrot : finRotate L s = t := by
            rw [finRotate_of_val_add_one_lt s hslt]; exact Fin.ext (by dsimp [s]; omega)
          have hprev : ∀ r : Fin L, r.val ≤ s.val → w1 r = w2 r := fun r hr ↦
            ih r.val (by dsimp [s] at hr; omega) r rfl
          have hfv_eq :
              ∀ y : Fin v, firstVisit w1 y ≤ s.val → firstVisit w2 y = firstVisit w1 y := by
            intro y hy
            have h1 : w2 ⟨firstVisit w1 y, firstVisit_lt hcw1 y⟩ = y := by
              rw [← hprev ⟨firstVisit w1 y, firstVisit_lt hcw1 y⟩ hy, apply_firstVisit hcw1 y]
            have hle1 : firstVisit w2 y ≤ firstVisit w1 y :=
              firstVisit_le_of_eq hcw2 (s := ⟨firstVisit w1 y, firstVisit_lt hcw1 y⟩) h1
            have h2 : w1 ⟨firstVisit w2 y, firstVisit_lt hcw2 y⟩ = y := by
              rw [hprev ⟨firstVisit w2 y, firstVisit_lt hcw2 y⟩ (hle1.trans hy),
                apply_firstVisit hcw2 y]
            have hle2 : firstVisit w1 y ≤ firstVisit w2 y :=
              firstVisit_le_of_eq hcw1 (s := ⟨firstVisit w2 y, firstVisit_lt hcw2 y⟩) h2
            omega
          have hpar_eq :
              ∀ y : Fin v, firstVisit w1 y ≤ s.val → parentFn w1 y = parentFn w2 y := by
            intro y hy
            have hfv := hfv_eq y hy
            have hlt1 := firstVisit_lt hcw1 y
            by_cases h0 : firstVisit w1 y = 0
            · simp [parentFn, hfv, h0]
            · simp only [parentFn, hfv, hlt1, show 0 < firstVisit w1 y by omega, and_self,
                ↓reduceDIte]
              exact hprev ⟨firstVisit w1 y - 1, by omega⟩ (by simp; omega)
          have hsub_eq : ∀ (x y : Fin v), firstVisit w1 y ≤ s.val →
              inSubtree w1 x y = inSubtree w2 x y := by
            intro x y hy
            suffices ∀ n (z : Fin v), firstVisit w1 z ≤ s.val →
                inSubtreeAux w1 n x z = inSubtreeAux w2 n x z from this v y hy
            intro n
            induction n with
            | zero => intro z _; rfl
            | succ n ihn =>
              intro z hz
              simp only [inSubtreeAux]
              by_cases hzx : z = x
              · simp [hzx]
              · simp only [hzx, ↓reduceIte, hpar_eq z hz]
                by_cases hz0 : z.val = 0
                · have hz' : z = ⟨0, hv⟩ := Fin.ext hz0
                  rw [hz', parentFn_zero hL hv hcw2]
                  exact ihn ⟨0, hv⟩ (by rw [firstVisit_zero hL hv hcw1]; omega)
                · have hp_lt := parentFn_lt hL hv hcw1 (Nat.pos_of_ne_zero hz0)
                  have hfv_p : firstVisit w1 (parentFn w2 z) ≤ s.val := by
                    rw [← hpar_eq z hz]
                    exact (hcw1.strictMono_firstVisit hp_lt).le.trans hz
                  exact ihn (parentFn w2 z) hfv_p
          -- Split on `kind s : Fin 4`.
          have hks1 : stepKind w1 s = kind s := congrFun hk1 s
          have hks2 : stepKind w2 s = kind s := congrFun hk2 s
          generalize hks : kind s = k0
          fin_cases k0
          · -- `H`-step (`0`)
            have hsH : s ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hks⟩
            have hpair := congrFun henc ⟨s, hsH⟩
            have hfst := congrArg Prod.fst hpair
            simpa [enc, hrot] using hfst
          · -- `F`-step (`1`)
            have hf1 : firstVisit w1 (w1 t) = s.val + 1 := by
              rw [hks] at hks1
              rw [← hrot]
              by_contra hne
              unfold stepKind at hks1
              split_ifs at hks1 <;> simp at hks1
            have hf2 : firstVisit w2 (w2 t) = s.val + 1 := by
              rw [hks] at hks2
              rw [← hrot]
              by_contra hne
              unfold stepKind at hks2
              split_ifs at hks2 <;> simp at hks2
            rcases lt_trichotomy (w1 t) (w2 t) with hlt | heq | hgt
            · exfalso
              have h2lt : firstVisit w2 (w1 t) < s.val + 1 := by
                rw [← hf2]; exact hcw2.strictMono_firstVisit hlt
              have h1eq : w1 ⟨firstVisit w2 (w1 t), firstVisit_lt hcw2 (w1 t)⟩ = w1 t := by
                rw [hprev _ (by simp; omega), apply_firstVisit hcw2 (w1 t)]
              have hle := firstVisit_le_of_eq hcw1 h1eq
              simp only at hle; omega
            · exact heq
            · exfalso
              have h1lt : firstVisit w1 (w2 t) < s.val + 1 := by
                rw [← hf1]; exact hcw1.strictMono_firstVisit hgt
              have h2eq : w2 ⟨firstVisit w1 (w2 t), firstVisit_lt hcw1 (w2 t)⟩ = w2 t := by
                rw [← hprev _ (by simp; omega), apply_firstVisit hcw1 (w2 t)]
              have hle := firstVisit_le_of_eq hcw2 h2eq
              simp only at hle; omega
          · -- `R`-step (`2`)
            have hr1 : 0 < (w1 s).val ∧ parentFn w1 (w1 s) = w1 t := by
              rw [hks] at hks1; rw [← hrot]
              unfold stepKind at hks1
              split_ifs at hks1 <;> first | assumption | (simp at hks1)
            have hr2 : 0 < (w2 s).val ∧ parentFn w2 (w2 s) = w2 t := by
              rw [hks] at hks2; rw [← hrot]
              unfold stepKind at hks2
              split_ifs at hks2 <;> first | assumption | (simp at hks2)
            rw [← hr1.2, ← hr2.2, ← hprev s le_rfl]
            exact hpar_eq (w1 s) (firstVisit_le_of_eq hcw1 rfl)
          · -- `D`-step (`3`)
            rw [hks] at hks1 hks2
            obtain ⟨_, _, _, hy1pos, hy1par, _⟩ := dStep_spec hL hv hcw1 hks1
            obtain ⟨_, _, _, hy2pos, hy2par, _⟩ := dStep_spec hL hv hcw2 hks2
            rw [hrot] at hy1pos hy1par hy2pos hy2par
            -- First show `prevH kind s = some h` for some `h ∈ H`.
            have hprevH_ne :
                (Finset.univ.filter fun r : Fin L ↦ r.val < s.val ∧ kind r = 0).Nonempty := by
              by_contra hempty
              rw [Finset.not_nonempty_iff_eq_empty] at hempty
              have hnoH0 :
                  ∀ r : Fin L, 0 ≤ r.val → r.val ≤ s.val → stepKind w1 r ≠ 0 := by
                intro r _ hrs h0
                have hrk : kind r = 0 := by rw [← hk1]; exact h0
                rcases lt_or_eq_of_le hrs with hlt | heq
                · have : r ∈ Finset.univ.filter fun r : Fin L ↦ r.val < s.val ∧ kind r = 0 :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlt, hrk⟩
                  rw [hempty] at this; exact Finset.notMem_empty r this
                · have : r = s := Fin.ext heq
                  rw [this, hks] at hrk; exact absurd hrk (by decide)
              have hfv0 := pre_segment_discovery hL hv hcw1 hks1 (Nat.zero_le _) hnoH0
              rw [hrot] at hfv0
              have := firstVisit_pos_of_pos hL hv hcw1 hy1pos
              omega
            set h : Fin L :=
              (Finset.univ.filter fun r : Fin L ↦ r.val < s.val ∧ kind r = 0).max' hprevH_ne
            have hh_mem : h ∈ Finset.univ.filter fun r : Fin L ↦ r.val < s.val ∧ kind r = 0 :=
              Finset.max'_mem _ hprevH_ne
            have hh_lt : h.val < s.val := (Finset.mem_filter.mp hh_mem).2.1
            have hh_kind : kind h = 0 := (Finset.mem_filter.mp hh_mem).2.2
            have hprev_eq : prevH kind s = some h := by
              simp only [prevH, dite_eq_left hprevH_ne]; rfl
            have hD_ne :
                (Finset.univ.filter fun r : Fin L ↦ kind r = 3 ∧ prevH kind r = some h).Nonempty :=
              ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hks, hprev_eq⟩⟩
            set sstar : Fin L :=
              (Finset.univ.filter fun r : Fin L ↦ kind r = 3 ∧ prevH kind r = some h).max' hD_ne
            have hsstar_mem := Finset.max'_mem _ hD_ne
            have hsstar_k : kind sstar = 3 := (Finset.mem_filter.mp hsstar_mem).2.1
            have hsstar_prev : prevH kind sstar = some h := (Finset.mem_filter.mp hsstar_mem).2.2
            have hs_le_sstar : s.val ≤ sstar.val :=
              Finset.le_max' _ s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hks, hprev_eq⟩)
            have hh_lt_sstar : h.val < sstar.val := lt_of_lt_of_le hh_lt hs_le_sstar
            have hnoH_seg :
                ∀ r : Fin L, h.val + 1 ≤ r.val → r.val ≤ sstar.val → kind r ≠ 0 := by
              intro r hr1 hr2 hr0
              rcases lt_or_eq_of_le hr2 with hrlt | hreq
              · set Q := Finset.univ.filter fun q : Fin L ↦ q.val < sstar.val ∧ kind q = 0
                have hne_r : Q.Nonempty :=
                  ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrlt, hr0⟩⟩
                have hle_max : r.val ≤ (Q.max' hne_r).val :=
                  Finset.le_max' _ r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrlt, hr0⟩)
                have hmax_eq : Q.max' hne_r = h := by
                  have hne_r' : (Finset.univ.filter
                      fun t : Fin L ↦ t.val < sstar.val ∧ kind t = 0).Nonempty := hne_r
                  simp only [prevH, dite_eq_left hne_r', Option.some.injEq] at hsstar_prev
                  exact hsstar_prev
                rw [hmax_eq] at hle_max; omega
              · have : r = sstar := Fin.ext hreq
                rw [this, hsstar_k] at hr0; exact absurd hr0 (by decide)
            -- Same segment target `xstar = w1 (finRotate sstar) = w2 (finRotate sstar)`.
            have hsH : h ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ h, hh_kind⟩
            have hsnd := congrArg Prod.snd (congrFun henc ⟨h, hsH⟩)
            simp only [enc, segTarget, dite_eq_left hD_ne] at hsnd
            set xstar : Fin v := w1 (finRotate L sstar)
            have hxstar2 : w2 (finRotate L sstar) = xstar := hsnd.symm
            -- Pre-segment discovery gives `firstVisit w1 xstar ≤ h.val + 1 ≤ s.val`.
            have hfv_xstar : firstVisit w1 xstar ≤ s.val := by
              have h1 := pre_segment_discovery hL hv hcw1 (by rw [hk1]; exact hsstar_k)
                (a := h.val + 1) (by omega)
                (fun r hr1 hr2 ↦ by rw [hk1]; exact hnoH_seg r hr1 hr2)
              dsimp only [xstar]; omega
            -- Subtree trap for both `w1` and `w2`.
            have hsub1 : inSubtree w1 (w1 t) xstar = true := by
              rcases lt_or_eq_of_le hs_le_sstar with hslt' | hseq
              · obtain ⟨_, _, hsstar_lt, _, _, _⟩ :=
                  dStep_spec hL hv hcw1 (by rw [hk1]; exact hsstar_k)
                have hrot_star := finRotate_of_val_add_one_lt sstar hsstar_lt
                rw [← hrot]
                have htr := subtree_trap hL hv hcw1 hks1 (b := finRotate L sstar)
                  (by rw [hrot_star]; simp; omega)
                  (fun r hr1 hr2 ↦ by
                    rw [hrot_star] at hr2; simp at hr2
                    rw [hk1]; exact hnoH_seg r (by omega) (by omega))
                exact htr
              · have heqs : s = sstar := Fin.ext hseq
                have : w1 t = xstar := by rw [← hrot, heqs]
                rw [this]; exact inSubtree_self w1 xstar
            have hsub2 : inSubtree w2 (w2 t) xstar = true := by
              rw [← hxstar2]
              rcases lt_or_eq_of_le hs_le_sstar with hslt' | hseq
              · obtain ⟨_, _, hsstar_lt, _, _, _⟩ :=
                  dStep_spec hL hv hcw2 (by rw [hk2]; exact hsstar_k)
                have hrot_star := finRotate_of_val_add_one_lt sstar hsstar_lt
                rw [← hrot]
                exact subtree_trap hL hv hcw2 hks2 (b := finRotate L sstar)
                  (by rw [hrot_star]; simp; omega)
                  (fun r hr1 hr2 ↦ by
                    rw [hrot_star] at hr2; simp at hr2
                    rw [hk2]; exact hnoH_seg r (by omega) (by omega))
              · have heqs : s = sstar := Fin.ext hseq
                have : w2 t = w2 (finRotate L sstar) := by rw [← hrot, heqs]
                rw [this]; exact inSubtree_self w2 _
            -- Transfer `inSubtree` and `parentFn` of `w2 t` from `w2` to `w1`.
            have hsub2_1 : inSubtree w1 (w2 t) xstar = true := by
              rw [hsub_eq (w2 t) xstar hfv_xstar]; exact hsub2
            have hy2_le_xstar : w2 t ≤ xstar := le_of_inSubtree hL hv hcw1 hsub2_1
            have hfv_y2 : firstVisit w1 (w2 t) ≤ s.val :=
              (hcw1.strictMono_firstVisit.monotone hy2_le_xstar).trans hfv_xstar
            have hy2par_1 : parentFn w1 (w2 t) = w1 s := by
              rw [hpar_eq (w2 t) hfv_y2, hy2par, hprev s le_rfl]
            exact unique_child_inSubtree hL hv hcw1 hy1pos hy2pos hy1par hy2par_1 hsub1 hsub2_1
    have hcard_le := Finset.card_le_card_of_injOn enc
      (fun _ _ ↦ Finset.mem_univ _) hinj
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_coe] at hcard_le
    calc
      (CW.filter fun w ↦ stepKind w = kind).card
          ≤ (v * v) ^ H.card := hcard_le
      _ = v ^ (2 * H.card) := by rw [← sq, ← pow_mul]
      _ ≤ v ^ (6 * (L - 2 * (v - 1))) :=
          Nat.pow_le_pow_right hv (by omega)
  calc
    CW.card = ∑ kind ∈ GoodKinds, (CW.filter fun w ↦ stepKind w = kind).card := hfib_sum
    _ ≤ ∑ _kind ∈ GoodKinds, v ^ (6 * (L - 2 * (v - 1))) := Finset.sum_le_sum hfib_le
    _ = GoodKinds.card * v ^ (6 * (L - 2 * (v - 1))) := by simp [Finset.sum_const]
    _ ≤ 4 ^ L * v ^ (6 * (L - 2 * (v - 1))) := by
        gcongr
        calc
          GoodKinds.card ≤ (Finset.univ : Finset (Fin L → Fin 4)).card :=
            Finset.card_le_card (Finset.subset_univ _)
          _ = 4 ^ L := by simp [Fintype.card_fin]

end CanonicalWalkCounting

end ProbabilityTheory
