/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Circular.Defs

import PaperLib.Order.Circular.BasepointCut
import Mathlib.GroupTheory.Perm.Fin

/-!
# Cyclic Word Rotations and Enumeration of Finite Cyclic Orders

Duplicate-free finite lists on an arbitrary carrier $\alpha$ (with no decidability assumption on
equality in $\alpha$) represent finite total cyclic orders uniquely up to cyclic word rotation
(`List.IsRotated`). On any finite nonempty set $S$ of cardinality $n \ge 1$, fixing a numbering
of $S$, cutting at the basepoint, and restricting $0$-fixing permutations of
$\{0, \dots, n - 1\}$ yields a bijection between the set of total cyclic orders on $S$ and the
symmetric group on $\{0, \dots, n - 2\}$, so there are $(n - 1)!$ total cyclic orders on $S$.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Order.Circular.listIdxOf`: classical first-occurrence index in a list on an arbitrary
  type $\alpha$.
* `PaperLib.Order.Circular.listCyclicRel`: `DecidableEq`-free total cyclic order on the elements of
  a list induced by pulling back `linearToCyclicRel` along `listIdxOf`.
* `PaperLib.Order.Circular.totalCyclicOrderEquivPerm`,
  `PaperLib.Order.Circular.instFiniteTotalCyclicOrder`: noncomputable equivalence between total
  cyclic orders on a finite nonempty set $S$ and `Equiv.Perm (Fin (Nat.card S - 1))`, together
  with the `Finite` instance on total cyclic orders over any `Finite` set.

## Main results

* `PaperLib.Order.Circular.listIdxOf_eq_idxOf`,
  `PaperLib.Order.Circular.listIdxOf_lt_length_of_mem`, `PaperLib.Order.Circular.listIdxOf_inj`:
  agreement of `listIdxOf` with `List.idxOf`, upper length bound, and injectivity on list members.
* `PaperLib.Order.Circular.listCyclicRel_iff`, `PaperLib.Order.Circular.listCyclicRel_iff_idxOf`,
  `PaperLib.Order.Circular.listCyclicRel_isTotalCyclicOrder`,
  `PaperLib.Order.Circular.listCyclicRel_append_comm`,
  `PaperLib.Order.Circular.listCyclicRel_eq_iff_isRotated`: characterization of `listCyclicRel`,
  total cyclic order property, block-swap invariance, and exact classification of duplicate-free
  list representations up to `List.IsRotated`.
* `PaperLib.Order.Circular.natCard_totalCyclicOrder_eq_factorial`,
  `PaperLib.Order.Circular.card_totalCyclicOrder_eq_factorial`,
  `PaperLib.Order.Circular.natCard_totalCyclicOrder_finFour`: the $(n - 1)!$ cardinality formula
  for total cyclic orders on a finite nonempty set and its `Fin 4` evaluation.

## References

* [B. A. Davey and H. A. Priestley, *Introduction to lattices and order*][davey_priestley] (2002),
  Cambridge University Press, New York, Ch. 1 & Ch. 2, doi:10.1017/CBO9780511809088, ISBN
  0-521-78451-4, MR1902334.
* [R. P. Stanley, *Enumerative Combinatorics, Volume 1*][stanley2012] (2012), 2nd ed., Cambridge
  Studies in Advanced Mathematics 49, Cambridge University Press, Ch. 1, ISBN 978-1-107-60262-5.

## Tags

cyclic order, circular order, word rotation, list index, permutation enumeration
-/

namespace PaperLib.Order.Circular

public section

open _root_.Order.Circular

section ListWordRotation

/-- First-occurrence index of $a \in \alpha$ in a list $l$ (returning `l.length` when $a \notin l$),
defined without requiring `[DecidableEq α]` on $\alpha$. -/
noncomputable def listIdxOf {α : Type*} (l : List α) (a : α) : ℕ :=
  let _ := Classical.decEq α
  l.idxOf a

/-- Definitional formula for `listIdxOf`. -/
lemma listIdxOf_def {α : Type*} (l : List α) (a : α) :
    listIdxOf l a = (let _ := Classical.decEq α; l.idxOf a) := by
  rfl

/-- When `[DecidableEq α]` is present, `listIdxOf l a` agrees with `l.idxOf a`. -/
@[simp, grind =]
theorem listIdxOf_eq_idxOf {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    listIdxOf l a = l.idxOf a := by
  have hdec : Classical.decEq α = ‹DecidableEq α› := Subsingleton.elim _ _
  exact congrArg (fun inst : DecidableEq α ↦ @List.idxOf α (@instBEqOfDecidableEq α inst) a l) hdec

/-- For any element $a \in l$, its first-occurrence index satisfies `listIdxOf l a < l.length`. -/
theorem listIdxOf_lt_length_of_mem {α : Type*} {l : List α} {a : α} (ha : a ∈ l) :
    listIdxOf l a < l.length := by
  classical
  simpa only [listIdxOf_eq_idxOf] using List.idxOf_lt_length_of_mem ha

/-- On elements of $l$, `listIdxOf l` is injective: if $a \in l$, then
`listIdxOf l a = listIdxOf l b` holds if and only if $a = b$. -/
theorem listIdxOf_inj {α : Type*} {l : List α} {a b : α} (ha : a ∈ l) :
    listIdxOf l a = listIdxOf l b ↔ a = b := by
  classical
  simpa only [listIdxOf_eq_idxOf] using List.idxOf_inj ha

/-- Total cyclic order on the elements $\{x \in \alpha \mid x \in l\}$ of a list $l$ (with no
`[DecidableEq α]` assumption), defined by pulling back `linearToCyclicRel` on $\mathbb{N}$ along
`listIdxOf l`. -/
def listCyclicRel {α : Type*} (l : List α) (a b c : {x : α // x ∈ l}) : Prop :=
  linearToCyclicRel (listIdxOf l a.1) (listIdxOf l b.1) (listIdxOf l c.1)

/-- Definitional formula for `listCyclicRel`. -/
lemma listCyclicRel_def {α : Type*} (l : List α) :
    listCyclicRel l =
      fun a b c ↦ linearToCyclicRel (listIdxOf l a.1) (listIdxOf l b.1) (listIdxOf l c.1) := by
  rfl

/-- Unfolding characterization of `listCyclicRel` via `listIdxOf`. -/
@[simp, grind =]
lemma listCyclicRel_iff {α : Type*} {l : List α} {a b c : {x : α // x ∈ l}} :
    listCyclicRel l a b c ↔
      linearToCyclicRel (listIdxOf l a.1) (listIdxOf l b.1) (listIdxOf l c.1) := Iff.rfl

/-- Characterization of `listCyclicRel` via `List.idxOf` when `[DecidableEq α]` is available. -/
theorem listCyclicRel_iff_idxOf {α : Type*} [DecidableEq α] {l : List α}
    {a b c : {x : α // x ∈ l}} :
    listCyclicRel l a b c ↔ linearToCyclicRel (l.idxOf a.1) (l.idxOf b.1) (l.idxOf c.1) := by
  simp only [listCyclicRel_iff, listIdxOf_eq_idxOf]

/-- For any list $l$ in an arbitrary type $\alpha$, `listCyclicRel l` is a total cyclic order on
$\{x \in \alpha \mid x \in l\}$. -/
theorem listCyclicRel_isTotalCyclicOrder {α : Type*} (l : List α) :
    IsTotalCyclicOrder (listCyclicRel l) := by
  have hinj : Function.Injective (fun x : {x : α // x ∈ l} ↦ listIdxOf l x.1) :=
    fun x y hxy ↦ Subtype.ext ((listIdxOf_inj x.2).mp hxy)
  exact (linearToCyclicRel_isTotalCyclicOrder ℕ).comap hinj

/-- Swapping the two blocks of a duplicate-free concatenation $l_1 \mathbin{+\!+} l_2$ preserves
`listCyclicRel`: $[l_1 \mathbin{+\!+} l_2] = [l_2 \mathbin{+\!+} l_1]$. -/
theorem listCyclicRel_append_comm {α : Type*} {l₁ l₂ : List α}
    (hnd : (l₁ ++ l₂).Nodup) {a b c : α} (ha : a ∈ l₁ ++ l₂) (hb : b ∈ l₁ ++ l₂)
    (hc : c ∈ l₁ ++ l₂) :
    listCyclicRel (l₁ ++ l₂) ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ↔
      listCyclicRel (l₂ ++ l₁) ⟨a, List.mem_append.mpr (List.mem_append.mp ha).symm⟩
        ⟨b, List.mem_append.mpr (List.mem_append.mp hb).symm⟩
        ⟨c, List.mem_append.mpr (List.mem_append.mp hc).symm⟩ := by
  classical
  have hdisj := (List.nodup_append.mp hnd).2.2
  have idx_rel : ∀ {x : α}, x ∈ l₁ ++ l₂ →
      (((l₁ ++ l₂).idxOf x = l₁.idxOf x ∧
          (l₂ ++ l₁).idxOf x = l₂.length + l₁.idxOf x ∧ l₁.idxOf x < l₁.length) ∨
       ((l₁ ++ l₂).idxOf x = l₁.length + l₂.idxOf x ∧
          (l₂ ++ l₁).idxOf x = l₂.idxOf x ∧ l₂.idxOf x < l₂.length)) := by
    intro x hx
    rcases List.mem_append.mp hx with hx₁ | hx₂
    · exact Or.inl ⟨List.idxOf_append_of_mem hx₁,
        List.idxOf_append_of_notMem (fun hx₂ ↦ hdisj x hx₁ x hx₂ rfl),
        List.idxOf_lt_length_of_mem hx₁⟩
    · exact Or.inr ⟨List.idxOf_append_of_notMem (fun hx₁ ↦ hdisj x hx₁ x hx₂ rfl),
        List.idxOf_append_of_mem hx₂, List.idxOf_lt_length_of_mem hx₂⟩
  simp only [listCyclicRel_iff, listIdxOf_eq_idxOf, linearToCyclicRel_iff]
  rcases idx_rel ha with ⟨ha1, ha2, hal⟩ | ⟨ha1, ha2, hal⟩ <;>
    rcases idx_rel hb with ⟨hb1, hb2, hbl⟩ | ⟨hb1, hb2, hbl⟩ <;>
    rcases idx_rel hc with ⟨hc1, hc2, hcl⟩ | ⟨hc1, hc2, hcl⟩ <;>
    omega

private lemma idx_le_idxOf_getElem_of_idxOf_lt {α : Type*} [DecidableEq α] {r l : List α}
    (hr : r.Nodup)
    (hlt : ∀ a b : α, a ∈ r → b ∈ r → r.idxOf a < r.idxOf b → l.idxOf a < l.idxOf b) :
    ∀ (i : ℕ) (hi : i < r.length), i ≤ l.idxOf (r[i]'hi)
  | 0, _ => Nat.zero_le _
  | i + 1, hi => by
    have hi' : i < r.length := Nat.lt_of_succ_lt hi
    have h_prev := idx_le_idxOf_getElem_of_idxOf_lt hr hlt i hi'
    have h_lt_r : r.idxOf (r[i]'hi') < r.idxOf (r[i + 1]'hi) := by
      rw [hr.idxOf_getElem i hi', hr.idxOf_getElem (i + 1) hi]
      omega
    have h_lt_l := hlt _ _ (List.getElem_mem hi') (List.getElem_mem hi) h_lt_r
    omega

private lemma list_eq_of_nodup_of_idxOf_le {α : Type*} [DecidableEq α] {r l : List α}
    (hr : r.Nodup) (hl : l.Nodup) (hlen : r.length = l.length)
    (hmem : ∀ x : α, x ∈ r ↔ x ∈ l)
    (hle : ∀ a b : α, a ∈ r → b ∈ r → (r.idxOf a ≤ r.idxOf b ↔ l.idxOf a ≤ l.idxOf b)) :
    r = l := by
  have hge := idx_le_idxOf_getElem_of_idxOf_lt (r := r) (l := l) hr fun a b ha hb hab ↦
    Nat.lt_of_not_ge fun hba ↦ Nat.not_le_of_gt hab ((hle b a hb ha).mpr hba)
  have hge' := idx_le_idxOf_getElem_of_idxOf_lt (r := l) (l := r) hl fun a b ha hb hab ↦
    Nat.lt_of_not_ge fun hba ↦
      Nat.not_le_of_gt hab ((hle b a ((hmem b).mpr hb) ((hmem a).mpr ha)).mp hba)
  refine List.ext_getElem hlen fun i hi₁ _ ↦ ?_
  have hj_lt : l.idxOf (r[i]'hi₁) < l.length :=
    List.idxOf_lt_length_of_mem ((hmem _).mp (List.getElem_mem hi₁))
  have h1 : i ≤ l.idxOf (r[i]'hi₁) := hge i hi₁
  have h2 : l.idxOf (r[i]'hi₁) ≤ i := by
    have := hge' (l.idxOf (r[i]'hi₁)) hj_lt
    simpa only [List.getElem_idxOf hj_lt, hr.idxOf_getElem i hi₁] using this
  have heq : l.idxOf (r[i]'hi₁) = i := Nat.le_antisymm h2 h1
  have := List.getElem_idxOf hj_lt
  simpa only [heq] using this.symm

private lemma listCyclicRel_congr_eq {α : Type*} {l l' : List α} (h : l = l')
    {a b c : α} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (ha' : a ∈ l') (hb' : b ∈ l') (hc' : c ∈ l') :
    listCyclicRel l ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ↔ listCyclicRel l' ⟨a, ha'⟩ ⟨b, hb'⟩ ⟨c, hc'⟩ := by
  subst h
  rfl

private lemma listCyclicRel_rotate {α : Type*} {l : List α} (hl : l.Nodup)
    (k : ℕ) (hk : k ≤ l.length) {a b c : α} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) :
    listCyclicRel l ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ↔
      listCyclicRel (l.rotate k) ⟨a, List.mem_rotate.mpr ha⟩
        ⟨b, List.mem_rotate.mpr hb⟩ ⟨c, List.mem_rotate.mpr hc⟩ := by
  have h_app : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
  have hr_eq : l.rotate k = l.drop k ++ l.take k := List.rotate_eq_drop_append_take hk
  have hnd_app : (l.take k ++ l.drop k).Nodup := h_app ▸ hl
  have ha_td : a ∈ l.take k ++ l.drop k := h_app ▸ ha
  have hb_td : b ∈ l.take k ++ l.drop k := h_app ▸ hb
  have hc_td : c ∈ l.take k ++ l.drop k := h_app ▸ hc
  have hcomm := listCyclicRel_append_comm hnd_app ha_td hb_td hc_td
  exact (listCyclicRel_congr_eq h_app ha hb hc ha_td hb_td hc_td).trans
    (hcomm.trans (listCyclicRel_congr_eq hr_eq.symm _ _ _ _ _ _))

/-- Two duplicate-free lists $l_1, l_2$ in an arbitrary type $\alpha$ have the same underlying
element set and induce the same total cyclic order `listCyclicRel` if and only if $l_1$ and $l_2$
are cyclic rotations of one another (`List.IsRotated`). -/
theorem listCyclicRel_eq_iff_isRotated {α : Type*} {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) :
    (∃ hmem : ∀ x : α, x ∈ l₁ ↔ x ∈ l₂,
      ∀ (a b c : α) (ha : a ∈ l₁) (hb : b ∈ l₁) (hc : c ∈ l₁),
        listCyclicRel l₁ ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ↔
          listCyclicRel l₂ ⟨a, (hmem a).mp ha⟩ ⟨b, (hmem b).mp hb⟩ ⟨c, (hmem c).mp hc⟩) ↔
      List.IsRotated l₁ l₂ := by
  classical
  refine ⟨fun ⟨hmem, hcyc⟩ ↦ ?_, fun hrot ↦ ⟨fun _ ↦ hrot.mem_iff, ?_⟩⟩
  · -- Step 1: Handle the empty list and rotate `l₁` to align its head with `l₂`'s head `x₀`.
    have hperm : List.Perm l₁ l₂ := (List.perm_ext_iff_of_nodup h₁ h₂).mpr hmem
    have hlen : l₁.length = l₂.length := hperm.length_eq
    rcases l₂ with _ | ⟨x₀, tl₂⟩
    · simp only [List.length_nil] at hlen
      rw [List.eq_nil_of_length_eq_zero hlen]
    have hx₀ : x₀ ∈ l₁ := (hmem x₀).mpr List.mem_cons_self
    let k := l₁.idxOf x₀
    have hk_lt : k < l₁.length := List.idxOf_lt_length_of_mem hx₀
    let r := l₁.rotate k
    have hr_nd : r.Nodup := List.nodup_rotate.mpr h₁
    have hr_mem : ∀ x : α, x ∈ r ↔ x ∈ x₀ :: tl₂ :=
      fun x ↦ (List.mem_rotate (l := l₁) (a := x) (n := k)).trans (hmem x)
    have hr_cyc : ∀ (a b c : α) (ha : a ∈ r) (hb : b ∈ r) (hc : c ∈ r),
        listCyclicRel r ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ↔
          listCyclicRel (x₀ :: tl₂) ⟨a, (hr_mem a).mp ha⟩ ⟨b, (hr_mem b).mp hb⟩
            ⟨c, (hr_mem c).mp hc⟩ := by
      intro a b c ha hb hc
      have ha₁ : a ∈ l₁ := List.mem_rotate.mp ha
      have hb₁ : b ∈ l₁ := List.mem_rotate.mp hb
      have hc₁ : c ∈ l₁ := List.mem_rotate.mp hc
      exact (listCyclicRel_rotate h₁ k hk_lt.le ha₁ hb₁ hc₁).symm.trans (hcyc a b c ha₁ hb₁ hc₁)
    -- Step 2: Pin `x₀` at index `0` in both `r` and `x₀ :: tl₂`, then extract linear order
    -- agreement.
    have hr_len : r.length = (x₀ :: tl₂).length := (List.length_rotate l₁ k).trans hlen
    have hr_pos : 0 < r.length := hr_len ▸ List.length_pos_of_mem List.mem_cons_self
    have hr_zero : r[0]'hr_pos = x₀ := by
      rw [List.getElem_rotate]
      simp only [zero_add, Nat.mod_eq_of_lt hk_lt, k, List.getElem_idxOf hk_lt]
    have hx₀_r : r.idxOf x₀ = 0 := by
      have := hr_nd.idxOf_getElem 0 hr_pos
      rwa [hr_zero] at this
    have hx₀_l₂ : (x₀ :: tl₂).idxOf x₀ = 0 := List.idxOf_cons_self
    have idx_eq_zero_iff : ∀ x : α, x ∈ r → (r.idxOf x = 0 ↔ (x₀ :: tl₂).idxOf x = 0) := by
      intro x hx
      have h1 : r.idxOf x = r.idxOf x₀ ↔ x = x₀ := List.idxOf_inj hx
      have h2 : (x₀ :: tl₂).idxOf x = (x₀ :: tl₂).idxOf x₀ ↔ x = x₀ :=
        List.idxOf_inj ((hr_mem x).mp hx)
      rw [hx₀_r] at h1
      rw [hx₀_l₂] at h2
      exact h1.trans h2.symm
    have hle_idx : ∀ a b : α, a ∈ r → b ∈ r →
        (r.idxOf a ≤ r.idxOf b ↔ (x₀ :: tl₂).idxOf a ≤ (x₀ :: tl₂).idxOf b) := by
      intro a b ha hb
      have hx₀_mem_r : x₀ ∈ r := List.mem_rotate.mpr hx₀
      have h_rel := hr_cyc x₀ a b hx₀_mem_r ha hb
      simp only [listCyclicRel_iff, listIdxOf_eq_idxOf, linearToCyclicRel_iff,
        hx₀_r, hx₀_l₂] at h_rel
      have h_a0 := idx_eq_zero_iff a ha
      have h_b0 := idx_eq_zero_iff b hb
      omega
    exact ⟨k, list_eq_of_nodup_of_idxOf_le hr_nd h₂ hr_len hr_mem hle_idx⟩
  · obtain ⟨k, hk, rfl⟩ := List.isRotated_iff_mod.mp hrot
    intro a b c ha hb hc
    exact listCyclicRel_rotate h₁ k hk ha hb hc

end ListWordRotation

section FiniteCyclicOrderEnumeration

private noncomputable def cutEquivFin {V : Type*} [Fintype V]
    {r : V → V → V → Prop} (hr : IsTotalCyclicOrder r) (o : V) :
    V ≃ Fin (Fintype.card V) :=
  let _ : CircularOrder V := hr.toCircularOrder
  let fB : Fintype (BasepointCut o) := Fintype.ofEquiv V (BasepointCut.equiv o).symm
  have hcard : @Fintype.card (BasepointCut o) fB = Fintype.card V :=
    @Fintype.card_congr _ _ fB _ (BasepointCut.equiv o)
  let iso : Fin (Fintype.card V) ≃o BasepointCut o :=
    @Fintype.orderIsoFinOfCardEq (BasepointCut o) _ fB (Fintype.card V) hcard
  (BasepointCut.equiv o).symm.trans iso.symm.toEquiv

private lemma cutEquivFin_le_iff {V : Type*} [Fintype V]
    {r : V → V → V → Prop} (hr : IsTotalCyclicOrder r) (o x y : V) :
    cutEquivFin hr o x ≤ cutEquivFin hr o y ↔
      @cutLE V hr.toCircularOrder o x y := by
  let _ : CircularOrder V := hr.toCircularOrder
  exact OrderIso.le_iff_le _

private lemma cutEquivFin_basepoint {V : Type*} [Fintype V] [NeZero (Fintype.card V)]
    {r : V → V → V → Prop} (hr : IsTotalCyclicOrder r) (o : V) :
    cutEquivFin hr o o = 0 := by
  let _ : CircularOrder V := hr.toCircularOrder
  refine le_antisymm ?_ (Fin.zero_le _)
  obtain ⟨x, hx⟩ := (cutEquivFin hr o).surjective 0
  rw [← hx, cutEquivFin_le_iff hr o o x]
  exact @cutLE_basepoint V hr.toCircularOrder o x

private lemma comapRel_cutEquivFin {V : Type*} [Fintype V]
    {r : V → V → V → Prop} (hr : IsTotalCyclicOrder r) (o : V) :
    comapRel (cutEquivFin hr o) (Btw.btw (α := Fin (Fintype.card V))) = r := by
  refine ((btw_isTotalCyclicOrder (Fin (Fintype.card V))).comap
    (cutEquivFin hr o).injective).eq_of_imp hr fun a b c h ↦ ?_
  let _ : CircularOrder V := hr.toCircularOrder
  rw [← hr.toCircularOrder_btw_iff, btw_iff_cutLE o]
  rw [comapRel_iff, Fin.btw_iff] at h
  simpa only [cutEquivFin_le_iff hr o] using h

private lemma eq_of_comapRel_btw_eq {n : ℕ} {e₁ e₂ : Equiv.Perm (Fin (n + 1))}
    (he₁ : e₁ 0 = 0) (he₂ : e₂ 0 = 0)
    (h : comapRel e₁ (Btw.btw (α := Fin (n + 1))) = comapRel e₂ (Btw.btw (α := Fin (n + 1)))) :
    e₁ = e₂ := by
  let f : Equiv.Perm (Fin (n + 1)) := e₁.symm.trans e₂
  have hpres : PreservesCyclicOrder f := by
    rw [preservesCyclicOrder_iff]
    intro i j k hijk
    have h1 := iff_of_eq (congrFun (congrFun (congrFun h (e₁.symm i)) (e₁.symm j)) (e₁.symm k))
    simp only [comapRel_iff, Equiv.apply_symm_apply] at h1
    exact h1.mp hijk
  have h0 : f 0 = 0 := by
    dsimp only [f, Equiv.trans_apply]
    have h0' : e₁.symm 0 = 0 := e₁.injective (by rw [e₁.apply_symm_apply, he₁])
    rw [h0', he₂]
  have hsm : StrictMono f :=
    strictMono_of_preservesCyclicOrder_of_map_zero hpres f.injective h0
  have hid : ⇑f = id := by
    have hf_iso : f.toOrderIso hsm.monotone (fun i j hij ↦ by
        rcases le_total (f.symm i) (f.symm j) with hle | hge
        · exact hle
        · have := hsm.monotone hge
          rw [f.apply_symm_apply, f.apply_symm_apply] at this
          rw [f.symm.injective.eq_iff.mpr (le_antisymm hij this)]) =
        OrderIso.refl (Fin (n + 1)) :=
      Subsingleton.elim _ _
    exact congrArg (fun g : Fin (n + 1) ≃o Fin (n + 1) ↦ ⇑g) hf_iso
  apply Equiv.ext
  intro x
  have hx := congrFun hid (e₁ x)
  simpa only [f, Equiv.trans_apply, Equiv.symm_apply_apply, id_eq] using hx.symm

private def finZeroFixingPermEquiv (n : ℕ) :
    {e : Equiv.Perm (Fin (n + 1)) // e 0 = 0} ≃ Equiv.Perm (Fin n) where
  toFun e := (Equiv.Perm.decomposeFin e.1).2
  invFun σ := ⟨Equiv.Perm.decomposeFin.symm (0, σ), Equiv.Perm.decomposeFin_symm_apply_zero 0 σ⟩
  left_inv e := by
    apply Subtype.ext
    dsimp only
    have hfst : (Equiv.Perm.decomposeFin e.1).1 = 0 := by
      simp [Equiv.Perm.decomposeFin, e.2]
    have hpair : (0, (Equiv.Perm.decomposeFin e.1).2) = Equiv.Perm.decomposeFin e.1 :=
      Prod.ext hfst.symm rfl
    rw [hpair, Equiv.Perm.decomposeFin.symm_apply_apply]
  right_inv σ := congrArg Prod.snd (Equiv.Perm.decomposeFin.apply_symm_apply (0, σ))

/-- Noncomputable equivalence between the set of total cyclic orders on a finite nonempty set $S$
and the group of permutations `Equiv.Perm (Fin (Nat.card S - 1))`, constructed by choosing a
numbering of $S$ and cutting at the resulting basepoint. -/
noncomputable def totalCyclicOrderEquivPerm (S : Type*) [Finite S] [Nonempty S] :
    {r : S → S → S → Prop // IsTotalCyclicOrder r} ≃ Equiv.Perm (Fin (Nat.card S - 1)) := by
  classical
  -- Step 1: Identify `S` with `Fin (m + 1)` and fix basepoint `o = e₀⁻¹ 0`.
  let _ : Fintype S := Fintype.ofFinite S
  have hcard_eq : Fintype.card S = Nat.card S := Fintype.card_eq_nat_card
  have hpos : 0 < Nat.card S := hcard_eq ▸ Fintype.card_pos
  have : NeZero (Fintype.card S) := ⟨hcard_eq ▸ Nat.ne_of_gt hpos⟩
  let m : ℕ := Nat.card S - 1
  have hn : Fintype.card S = m + 1 := hcard_eq.trans (Nat.sub_add_cancel hpos).symm
  let e₀ : S ≃ Fin (m + 1) := (Fintype.truncEquivFinOfCardEq hn).out
  let o : S := e₀.symm 0
  let eCard : Fin (Fintype.card S) ≃ Fin (m + 1) := finCongr hn
  have heCard0 : eCard 0 = 0 := rfl
  have heCard_val : ∀ i : Fin (Fintype.card S), (eCard i).1 = i.1 := fun _ ↦ rfl
  have heCard_btw : comapRel eCard (Btw.btw (α := Fin (m + 1))) =
      Btw.btw (α := Fin (Fintype.card S)) := by
    ext i j k
    simp only [comapRel_iff, Fin.btw_iff, Fin.le_def, heCard_val]
  -- Step 2: Biject total cyclic orders on `S` with `0`-fixing permutations of `Fin (m + 1)`.
  let toPerm (r : {r : S → S → S → Prop // IsTotalCyclicOrder r}) : Equiv.Perm (Fin (m + 1)) :=
    e₀.symm.trans ((cutEquivFin r.2 o).trans eCard)
  have toPerm_zero (r : {r : S → S → S → Prop // IsTotalCyclicOrder r}) : toPerm r 0 = 0 := by
    dsimp only [toPerm, Equiv.trans_apply, o]
    rw [cutEquivFin_basepoint r.2 (e₀.symm 0), heCard0]
  let eZero : {r : S → S → S → Prop // IsTotalCyclicOrder r} ≃
      {e : Equiv.Perm (Fin (m + 1)) // e 0 = 0} :=
    { toFun := fun r ↦ ⟨toPerm r, toPerm_zero r⟩
      invFun := fun e ↦
        ⟨comapRel (e₀.trans e.1) (Btw.btw (α := Fin (m + 1))),
          (btw_isTotalCyclicOrder (Fin (m + 1))).comap (e₀.trans e.1).injective⟩
      left_inv := fun r ↦ by
        apply Subtype.ext
        dsimp only [toPerm]
        have hcomp : comapRel (e₀.trans (e₀.symm.trans ((cutEquivFin r.2 o).trans eCard)))
            (Btw.btw (α := Fin (m + 1))) =
            comapRel (cutEquivFin r.2 o) (comapRel eCard (Btw.btw (α := Fin (m + 1)))) := by
          ext a b c
          simp [comapRel_iff]
        rw [hcomp, heCard_btw, comapRel_cutEquivFin r.2 o]
      right_inv := fun e ↦ by
        apply Subtype.ext
        let r_e : S → S → S → Prop := comapRel (e₀.trans e.1) (Btw.btw (α := Fin (m + 1)))
        have hr_e : IsTotalCyclicOrder r_e :=
          (btw_isTotalCyclicOrder (Fin (m + 1))).comap (e₀.trans e.1).injective
        refine eq_of_comapRel_btw_eq (toPerm_zero ⟨r_e, hr_e⟩) e.2 ?_
        have h1 : comapRel (toPerm ⟨r_e, hr_e⟩)
            (Btw.btw (α := Fin (m + 1))) = comapRel e₀.symm r_e := by
          ext i j k
          have h2 := iff_of_eq (congrFun (congrFun (congrFun (comapRel_cutEquivFin hr_e o)
            (e₀.symm i)) (e₀.symm j)) (e₀.symm k))
          rw [← heCard_btw] at h2
          simpa only [toPerm, comapRel_iff, Equiv.trans_apply] using h2
        have h3 : comapRel e₀.symm r_e = comapRel e.1 (Btw.btw (α := Fin (m + 1))) := by
          ext i j k
          simp [r_e, comapRel_iff]
        exact h1.trans h3 }
  -- Step 3: Restrict `0`-fixing permutations of `Fin (m + 1)` to `Equiv.Perm (Fin m)`.
  exact eZero.trans (finZeroFixingPermEquiv m)

/-- The type of total cyclic orders on any `Finite` set $S$ is finite. -/
instance instFiniteTotalCyclicOrder (S : Type*) [Finite S] :
    Finite {r : S → S → S → Prop // IsTotalCyclicOrder r} := by
  rcases isEmpty_or_nonempty S with hEmpty | hNonempty
  · have : Subsingleton {r : S → S → S → Prop // IsTotalCyclicOrder r} :=
      ⟨fun r₁ r₂ ↦ Subtype.ext (r₁.2.eq_true_of_subsingleton.trans
        r₂.2.eq_true_of_subsingleton.symm)⟩
    infer_instance
  · exact Finite.of_equiv _ (totalCyclicOrderEquivPerm S).symm

/-- On any `Finite` nonempty set $S$, the number of total cyclic orders on $S$ (`Nat.card`) equals
`(|S| - 1)!`. -/
theorem natCard_totalCyclicOrder_eq_factorial (S : Type*) [Finite S] [Nonempty S] :
    Nat.card {r : S → S → S → Prop // IsTotalCyclicOrder r} = (Nat.card S - 1).factorial := by
  rw [Nat.card_congr (totalCyclicOrderEquivPerm S), Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin]

/-- On any finite nonempty set $S$ (`Fintype` and `Nonempty`), the number of total cyclic orders on
$S$ (`Fintype.card`) equals `(|S| - 1)!`. -/
theorem card_totalCyclicOrder_eq_factorial (S : Type*) [Fintype S] [Nonempty S]
    [Fintype {r : S → S → S → Prop // IsTotalCyclicOrder r}] :
    Fintype.card {r : S → S → S → Prop // IsTotalCyclicOrder r} =
      (Fintype.card S - 1).factorial := by
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, natCard_totalCyclicOrder_eq_factorial]

/-- Concrete enumeration on `Fin 4`: there are `(4 - 1)! = 6` total cyclic orders on `Fin 4`. -/
theorem natCard_totalCyclicOrder_finFour :
    Nat.card {r : Fin 4 → Fin 4 → Fin 4 → Prop // IsTotalCyclicOrder r} = 6 := by
  rw [natCard_totalCyclicOrder_eq_factorial, Nat.card_fin]
  rfl

end FiniteCyclicOrderEnumeration

section Examples

-- Positive rotation example on `Fin 4`: `[0, 1, 2, 3]` and `[2, 3, 0, 1]` are duplicate-free
-- cyclic rotations inducing the same `listCyclicRel`.
example :
    List.IsRotated ([0, 1, 2, 3] : List (Fin 4)) [2, 3, 0, 1] ∧
      ∃ hmem : ∀ x : Fin 4,
          x ∈ ([0, 1, 2, 3] : List (Fin 4)) ↔ x ∈ ([2, 3, 0, 1] : List (Fin 4)),
        ∀ (a b c : Fin 4) (ha : a ∈ ([0, 1, 2, 3] : List (Fin 4)))
          (hb : b ∈ ([0, 1, 2, 3] : List (Fin 4))) (hc : c ∈ ([0, 1, 2, 3] : List (Fin 4))),
          listCyclicRel [0, 1, 2, 3] ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ↔
            listCyclicRel [2, 3, 0, 1] ⟨a, (hmem a).mp ha⟩ ⟨b, (hmem b).mp hb⟩
              ⟨c, (hmem c).mp hc⟩ := by
  have hrot : List.IsRotated ([0, 1, 2, 3] : List (Fin 4)) [2, 3, 0, 1] := ⟨2, rfl⟩
  exact ⟨hrot, (listCyclicRel_eq_iff_isRotated (by decide) (by decide)).mpr hrot⟩

-- Negative rotation example on `Fin 4`: `[0, 1, 2, 3]` and `[0, 2, 1, 3]` have the same
-- elements but are not cyclic rotations and do not induce the same `listCyclicRel`.
example :
    ¬ List.IsRotated ([0, 1, 2, 3] : List (Fin 4)) [0, 2, 1, 3] ∧
      ¬ ∃ hmem : ∀ x : Fin 4,
          x ∈ ([0, 1, 2, 3] : List (Fin 4)) ↔ x ∈ ([0, 2, 1, 3] : List (Fin 4)),
        ∀ (a b c : Fin 4) (ha : a ∈ ([0, 1, 2, 3] : List (Fin 4)))
          (hb : b ∈ ([0, 1, 2, 3] : List (Fin 4))) (hc : c ∈ ([0, 1, 2, 3] : List (Fin 4))),
          listCyclicRel [0, 1, 2, 3] ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ↔
            listCyclicRel [0, 2, 1, 3] ⟨a, (hmem a).mp ha⟩ ⟨b, (hmem b).mp hb⟩
              ⟨c, (hmem c).mp hc⟩ := by
  have hnot_cyc : ¬ ∃ hmem : ∀ x : Fin 4,
      x ∈ ([0, 1, 2, 3] : List (Fin 4)) ↔ x ∈ ([0, 2, 1, 3] : List (Fin 4)),
      ∀ (a b c : Fin 4) (ha : a ∈ ([0, 1, 2, 3] : List (Fin 4)))
        (hb : b ∈ ([0, 1, 2, 3] : List (Fin 4))) (hc : c ∈ ([0, 1, 2, 3] : List (Fin 4))),
        listCyclicRel [0, 1, 2, 3] ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ↔
          listCyclicRel [0, 2, 1, 3] ⟨a, (hmem a).mp ha⟩ ⟨b, (hmem b).mp hb⟩
            ⟨c, (hmem c).mp hc⟩ := by
    rintro ⟨hmem, hcyc⟩
    have h012 := hcyc 0 1 2 (by decide) (by decide) (by decide)
    simp only [listCyclicRel_iff, listIdxOf_eq_idxOf, linearToCyclicRel_iff] at h012
    revert h012
    decide
  exact ⟨fun hrot ↦
    hnot_cyc ((listCyclicRel_eq_iff_isRotated (by decide) (by decide)).mpr hrot), hnot_cyc⟩

end Examples

end

end PaperLib.Order.Circular
