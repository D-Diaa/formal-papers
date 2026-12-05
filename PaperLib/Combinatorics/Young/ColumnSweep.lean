/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Young.ColumnBumping

/-!
# Single-Column Word Sweeps and Two-Sweep Dominance

This module builds on `PaperLib.Combinatorics.Young.ColumnBumping` to study single-column word
sweeps `Schensted.colSweep` over an arbitrary linearly ordered alphabet and proves the
single-column two-sweep dominance equivalence `Schensted.colSweep_le_iff`. All results hold under
standard Lean axioms.

## Main declarations

- `Schensted.colSweep`: sweep a list of incoming letters through a single column via
  `Plactic.colBump`, returning the updated column and the ordered list of bumped letters.
- `Schensted.sublist_colSweep_fst`, `Schensted.sublist_colSweep_snd`,
  `Schensted.sortedLT_colSweep_snd`: sublist and strict-increase invariants of `colSweep`.
- `Schensted.colSweep_le_iff`: single-column two-sweep dominance equivalence.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press, 1997, Sections 1.1, 2.2, and
  Appendix A.2.
* B. E. Sagan, *The Symmetric Group*, 2nd ed., Springer GTM 203, 2001.
-/

public section

namespace Schensted
open Plactic
variable {α : Type*} [LinearOrder α]

/-- Sweep a list of letters `xs` successively through a single column `col` via `Plactic.colBump`,
returning the updated column together with the list of bumped letters in order. -/
def colSweep : List α → List α → List α × List α
  | [], col => (col, [])
  | x :: xs, col =>
    let b := colBump x col
    let rest := colSweep xs b.1
    (rest.1, b.2.elim rest.2 (· :: rest.2))

/-- Definitional unfolding of `Schensted.colSweep`. -/
theorem colSweep_def (xs col : List α) :
    colSweep xs col = match xs with
      | [] => (col, [])
      | x :: xs =>
        let b := colBump x col
        let rest := colSweep xs b.1
        (rest.1, b.2.elim rest.2 (· :: rest.2)) := by
  cases xs <;> rfl

@[simp] theorem colSweep_nil (col : List α) : colSweep [] col = (col, []) := (rfl)

theorem colSweep_cons (x : α) (xs col : List α) :
    colSweep (x :: xs) col =
      ((colSweep xs (colBump x col).1).1,
        (colBump x col).2.elim (colSweep xs (colBump x col).1).2
          (· :: (colSweep xs (colBump x col).1).2)) := (rfl)

theorem colSweep_append_left (xs₁ xs₂ col : List α) :
    colSweep (xs₁ ++ xs₂) col =
      ((colSweep xs₂ (colSweep xs₁ col).1).1,
        (colSweep xs₁ col).2 ++ (colSweep xs₂ (colSweep xs₁ col).1).2) := by
  induction xs₁ generalizing col with
  | nil => simp
  | cons x xs₁ ih => cases hb : (colBump x col).2 <;> simp [colSweep_cons, hb, ih]

theorem colSweep_prefix_lt {xs pfx sfx : List α} (h : ∀ x ∈ xs, ∀ z ∈ pfx, z < x) :
    colSweep xs (pfx ++ sfx) = (pfx ++ (colSweep xs sfx).1, (colSweep xs sfx).2) := by
  induction xs generalizing sfx with
  | nil => simp
  | cons x xs ih =>
    simp [colSweep_cons, colBump_append x pfx sfx (h x List.mem_cons_self),
      ih fun w hw ↦ h w (List.mem_cons_of_mem _ hw)]

private theorem forall_mem_append_singleton_lt {x : α} {xs col : List α}
    (hxs : ∀ w ∈ xs, x < w) (hcol : ∀ z ∈ col, z < x) :
    ∀ w ∈ xs, ∀ z ∈ col ++ [x], z < w := fun w hw z hz ↦
  (List.mem_append.mp hz).elim (fun h ↦ (hcol z h).trans (hxs w hw))
    fun h ↦ (List.mem_singleton.mp h) ▸ hxs w hw

theorem colSweep_of_forall_lt {xs col : List α} (hxs : xs.SortedLT)
    (h : ∀ x ∈ xs, ∀ z ∈ col, z < x) : colSweep xs col = (col ++ xs, []) := by
  induction xs generalizing col with
  | nil => simp
  | cons x xs ih =>
    rw [List.sortedLT_iff_pairwise, List.pairwise_cons] at hxs
    have hx := h x List.mem_cons_self
    rw [colSweep_cons, colBump_of_forall_lt x col hx,
      ih hxs.2.sortedLT (forall_mem_append_singleton_lt hxs.1 hx)]; simp

theorem colSweep_cons_of_none {x : α} {xs col : List α} (hxs : (x :: xs).SortedLT)
    (hb : (colBump x col).2 = none) : colSweep (x :: xs) col = (col ++ x :: xs, []) := by
  rw [List.sortedLT_iff_pairwise, List.pairwise_cons] at hxs
  have hlt := (colBump_snd_eq_none_iff x col).mp hb
  rw [colSweep_cons, hb, colBump_of_forall_lt x col hlt,
    colSweep_of_forall_lt hxs.2.sortedLT (forall_mem_append_singleton_lt hxs.1 hlt)]; simp

theorem colSweep_cons_of_some {x y : α} {xs before after : List α}
    (hxs : (x :: xs).SortedLT) (hb : (colBump x (before ++ y :: after)).2 = some y)
    (hout : (colBump x (before ++ y :: after)).1 = before ++ x :: after)
    (hpre : ∀ z ∈ before, z < x) :
    colSweep (x :: xs) (before ++ y :: after) =
      (before ++ x :: (colSweep xs after).1, y :: (colSweep xs after).2) := by
  rw [List.sortedLT_iff_pairwise, List.pairwise_cons] at hxs
  rw [colSweep_cons, hb, hout, show before ++ x :: after = (before ++ [x]) ++ after by simp,
    colSweep_prefix_lt (forall_mem_append_singleton_lt hxs.1 hpre)]; simp

theorem sortedLT_colSweep_fst (xs : List α) {col : List α} (hcol : col.SortedLT) :
    (colSweep xs col).1.SortedLT := by
  induction xs generalizing col with
  | nil => exact hcol
  | cons x _ ih => exact ih (sortedLT_colBump x hcol)

theorem colSweep_perm (xs col : List α) :
    ((colSweep xs col).1 ++ (colSweep xs col).2).Perm (xs ++ col) := by
  induction xs generalizing col with
  | nil => simp
  | cons x xs ih =>
    have hp := colBump_perm x col
    have ih' := ih (colBump x col).1
    cases hb : (colBump x col).2 with
    | none =>
      rw [hb] at hp; simp only [colSweep_cons, hb, Option.elim_none, List.cons_append]
      exact ih'.trans ((List.Perm.append_left xs (by simpa using hp)).trans List.perm_middle)
    | some y =>
      rw [hb] at hp; simp only [colSweep_cons, hb, Option.elim_some, List.cons_append]
      refine (List.perm_middle.trans (ih'.cons y)).trans ?_
      have h1 : (y :: (xs ++ (colBump x col).1)).Perm (xs ++ ((colBump x col).1 ++ [y])) := by
        simpa using (List.perm_middle (l₁ := xs) (a := y) (l₂ := (colBump x col).1)).symm.trans
          (List.Perm.append_left xs (List.perm_append_singleton y _).symm)
      exact h1.trans ((List.Perm.append_left xs hp).trans List.perm_middle)

theorem length_colSweep (xs col : List α) :
    (colSweep xs col).1.length + (colSweep xs col).2.length = xs.length + col.length := by
  simpa using (colSweep_perm xs col).length_eq

theorem length_colSweep_snd_le (xs col : List α) : (colSweep xs col).2.length ≤ xs.length := by
  induction xs generalizing col with
  | nil => simp
  | cons x xs ih =>
    have := ih (colBump x col).1; cases hb : (colBump x col).2 <;>
      simp only [colSweep_cons, hb, Option.elim_none, Option.elim_some, List.length_cons] <;>
      omega

theorem sublist_colSweep_snd {xs col : List α} (hxs : xs.SortedLT) :
    List.Sublist (colSweep xs col).2 col := by
  induction xs generalizing col with
  | nil => simp
  | cons x xs ih =>
    have hxs' := hxs; rw [List.sortedLT_iff_pairwise, List.pairwise_cons] at hxs'
    cases hb : (colBump x col).2 with
    | none => rw [colSweep_cons_of_none hxs hb]; simp
    | some y =>
      obtain ⟨before, after, rfl, hout, hpre, -⟩ :=
        (colBump_eq_some_iff x y col (colBump x col).1).mp (Prod.ext rfl hb)
      rw [colSweep_cons_of_some hxs hb hout hpre]
      exact List.sublist_append_of_sublist_right ((ih hxs'.2.sortedLT).cons_cons y)

theorem sortedLT_colSweep_snd {xs col : List α} (hxs : xs.SortedLT) (hcol : col.SortedLT) :
    (colSweep xs col).2.SortedLT :=
  List.sortedLT_iff_pairwise.mpr (hcol.pairwise.sublist (sublist_colSweep_snd hxs))

theorem sublist_colSweep_fst {xs : List α} (hxs : xs.SortedLT) (col : List α) :
    List.Sublist xs (colSweep xs col).1 := by
  induction xs generalizing col with
  | nil => simp
  | cons x xs ih =>
    have hxs' := hxs; rw [List.sortedLT_iff_pairwise, List.pairwise_cons] at hxs'
    cases hb : (colBump x col).2 with
    | none => rw [colSweep_cons_of_none hxs hb]; simp
    | some y =>
      obtain ⟨before, after, rfl, hout, hpre, -⟩ :=
        (colBump_eq_some_iff x y col (colBump x col).1).mp (Prod.ext rfl hb)
      rw [colSweep_cons_of_some hxs hb hout hpre]
      exact List.sublist_append_of_sublist_right ((ih hxs'.2.sortedLT after).cons_cons x)

private theorem exists_countP_bound_of_colSweep {y y₀ : α} {ys col0 : List α}
    (hys : (y :: ys).SortedLT) (hcol0 : col0.SortedLT)
    (hb : (colBump y col0).2 = some y₀) (hy₀ : y < y₀) :
    let Y' := (colSweep (y :: ys) col0).2
    col0.countP (fun z ↦ decide (y < z)) ≤ Y'.length ∨
      ∃ k, ∃ hk : k < Y'.length,
        col0.countP (fun z ↦ decide (y < z ∧ z ≤ Y'[k])) ≤ k + 1 ∧
        ys.countP (fun z ↦ decide (z ≤ Y'[k])) ≤ k := by
  induction ys generalizing y y₀ col0 with
  | nil =>
    obtain ⟨before, after, rfl, -, hpre, -⟩ :=
      (colBump_eq_some_iff y y₀ col0 (colBump y col0).1).mp (Prod.ext rfl hb)
    rw [List.sortedLT_iff_pairwise, List.pairwise_append, List.pairwise_cons] at hcol0
    refine Or.inr ⟨0, by simp [colSweep_cons, hb], ?_, by simp⟩
    have hb0 : before.countP (fun z ↦ decide (y < z ∧ z ≤ y₀)) = 0 :=
      List.countP_eq_zero.mpr fun z hz ↦ by simp [not_lt_of_gt (hpre z hz)]
    have ha0 : after.countP (fun z ↦ decide (y < z ∧ z ≤ y₀)) = 0 :=
      List.countP_eq_zero.mpr fun z hz ↦ by simp [not_le_of_gt (hcol0.2.1.1 z hz)]
    simp only [colSweep_cons, hb, Option.elim_some, colSweep_nil, List.getElem_cons_zero,
      List.countP_append, List.countP_cons, hb0, ha0]; simp [hy₀]
  | cons y₁ ys₁ ih =>
    obtain ⟨before, after, rfl, hout, hpre, -⟩ :=
      (colBump_eq_some_iff y y₀ col0 (colBump y col0).1).mp (Prod.ext rfl hb)
    have hcol0' := hcol0
    rw [List.sortedLT_iff_pairwise, List.pairwise_append, List.pairwise_cons] at hcol0'
    have hys' := hys; rw [List.sortedLT_iff_pairwise, List.pairwise_cons] at hys'
    have hY'_eq : (colSweep (y :: y₁ :: ys₁) (before ++ y₀ :: after)).2 =
        y₀ :: (colSweep (y₁ :: ys₁) after).2 :=
      congrArg Prod.snd (colSweep_cons_of_some hys hb hout hpre)
    rcases lt_or_ge y₀ y₁ with hy₀₁ | hy₁₀
    · refine Or.inr ⟨0, by simp [hY'_eq], ?_, ?_⟩
      · have hb0 : before.countP (fun z ↦ decide (y < z ∧ z ≤ y₀)) = 0 :=
          List.countP_eq_zero.mpr fun z hz ↦ by simp [not_lt_of_gt (hpre z hz)]
        have ha0 : after.countP (fun z ↦ decide (y < z ∧ z ≤ y₀)) = 0 :=
          List.countP_eq_zero.mpr fun z hz ↦ by simp [not_le_of_gt (hcol0'.2.1.1 z hz)]
        simp only [hY'_eq, List.getElem_cons_zero, List.countP_append, List.countP_cons, hb0, ha0]
        simp [hy₀]
      · refine Nat.le_zero.mpr (List.countP_eq_zero.mpr fun z hz ↦ ?_)
        rw [List.pairwise_cons] at hys'
        simp only [hY'_eq, List.getElem_cons_zero, decide_eq_true_eq, not_le]
        exact (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hy₀₁) fun h ↦ hy₀₁.trans (hys'.2.1 z h)
    · rcases after with _ | ⟨a₀, after₁⟩
      · left
        have hb0 : before.countP (fun z ↦ decide (y < z)) = 0 :=
          List.countP_eq_zero.mpr fun z hz ↦ by simp [not_lt_of_gt (hpre z hz)]
        simp [hY'_eq, List.countP_append, hb0, hy₀]
      · have hy₀_lt_a₀ : y₀ < a₀ := hcol0'.2.1.1 a₀ List.mem_cons_self
        have hy₁_lt_a₀ : y₁ < a₀ := hy₁₀.trans_lt hy₀_lt_a₀
        have hb₁ : (colBump y₁ (a₀ :: after₁)).2 = some a₀ := by
          simp [colBump_cons_of_le after₁ hy₁_lt_a₀.le]
        have hafter_sort : (a₀ :: after₁).SortedLT := List.sortedLT_iff_pairwise.mpr hcol0'.2.1.2
        rcases ih hys'.2.sortedLT hafter_sort hb₁ hy₁_lt_a₀ with hA | ⟨k', hk', hc_after, hc_ys₁⟩
        · left
          have hb0 : before.countP (fun z ↦ decide (y < z)) = 0 :=
            List.countP_eq_zero.mpr fun z hz ↦ by simp [not_lt_of_gt (hpre z hz)]
          have heq_after : (a₀ :: after₁).countP (fun z ↦ decide (y < z)) =
              (a₀ :: after₁).countP (fun z ↦ decide (y₁ < z)) :=
            List.countP_congr fun z hz ↦ by
              have hz_gt : y₀ < z := hcol0'.2.1.1 z hz
              simp [hy₀.trans hz_gt, hy₁₀.trans_lt hz_gt]
          rw [hY'_eq, List.countP_append, hb0, List.countP_cons, heq_after]
          simp only [decide_eq_true_eq, hy₀, ↓reduceIte, List.length_cons, Nat.zero_add]; omega
        · refine Or.inr ⟨k' + 1, by simp [hY'_eq, hk'], ?_, ?_⟩
          · have hb0 : before.countP
                (fun z ↦ decide (y < z ∧ z ≤ (colSweep (y₁ :: ys₁) (a₀ :: after₁)).2[k'])) = 0 :=
              List.countP_eq_zero.mpr fun z hz ↦ by simp [not_lt_of_gt (hpre z hz)]
            have ha₀_le : a₀ ≤ (colSweep (y₁ :: ys₁) (a₀ :: after₁)).2[k'] := by
              have hs_snd := sortedLT_colSweep_snd hys'.2.sortedLT hafter_sort
              have h0 : (colSweep (y₁ :: ys₁) (a₀ :: after₁)).2[0]'(by omega) = a₀ := by
                simp [colSweep_cons, hb₁]
              rcases Nat.eq_zero_or_pos k' with rfl | hpos
              · exact h0.ge
              · exact h0.symm.le.trans (hs_snd.getElem_lt_getElem_of_lt hpos).le
            have hy₀_le : y₀ ≤ (colSweep (y₁ :: ys₁) (a₀ :: after₁)).2[k'] :=
              hy₀_lt_a₀.le.trans ha₀_le
            have heq_after : (a₀ :: after₁).countP
                (fun z ↦ decide (y < z ∧ z ≤ (colSweep (y₁ :: ys₁) (a₀ :: after₁)).2[k'])) =
                (a₀ :: after₁).countP
                (fun z ↦ decide (y₁ < z ∧ z ≤ (colSweep (y₁ :: ys₁) (a₀ :: after₁)).2[k'])) :=
              List.countP_congr fun z hz ↦ by
                have hz_gt : y₀ < z := hcol0'.2.1.1 z hz
                simp [hy₀.trans hz_gt, hy₁₀.trans_lt hz_gt]
            simp only [hY'_eq, List.getElem_cons_succ]
            rw [List.countP_append, hb0, Nat.zero_add, List.countP_cons, heq_after]
            simp only [decide_eq_true_eq, hy₀, hy₀_le, and_self, ↓reduceIte]; omega
          · simp only [hY'_eq, List.getElem_cons_succ, List.countP_cons]; split_ifs <;> omega

private theorem not_colSweep_le_of_lt {y b : α} {ys bs col0 : List α}
    (hY : (y :: ys).SortedLT) (hB : (b :: bs).SortedLT) (hcol0 : col0.SortedLT) (hyb : y < b)
    (hlen : (y :: ys).length ≤ (colSweep (b :: bs) (colSweep (y :: ys) col0).1).2.length)
    (hle : ∀ (j : ℕ) (hj : j < (colSweep (y :: ys) col0).2.length),
      (colSweep (b :: bs) (colSweep (y :: ys) col0).1).2[j]'(hj.trans_le
        ((length_colSweep_snd_le _ _).trans hlen)) ≤ (colSweep (y :: ys) col0).2[j]) : False := by
  set col1 := (colSweep (y :: ys) col0).1
  set Y' := (colSweep (y :: ys) col0).2
  set B' := (colSweep (b :: bs) col1).2
  have hperm : (col1 ++ Y').Perm (y :: ys ++ col0) := colSweep_perm (y :: ys) col0
  have hsubB' : List.Sublist B' col1 := sublist_colSweep_snd hB
  have hB'_gt : ∀ z ∈ B', y < z := by
    intro z hz
    have hB'0 : ∃ w, B' = w :: B'.tail ∧ b ≤ w := by
      cases hb0 : (colBump b col1).2 with
      | none =>
        have hB'nil : B' = [] := congrArg Prod.snd (colSweep_cons_of_none hB hb0)
        simp [hB'nil] at hlen
      | some w => exact ⟨w, by simp [B', colSweep_cons, hb0], le_of_colBump_snd_eq_some hb0⟩
    obtain ⟨w, hw_eq, hbw⟩ := hB'0
    have hB'_sort : B'.SortedLT := sortedLT_colSweep_snd hB (sortedLT_colSweep_fst _ hcol0)
    rw [hw_eq, List.sortedLT_iff_pairwise, List.pairwise_cons] at hB'_sort; rw [hw_eq] at hz
    exact (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hyb.trans_le hbw)
      fun h ↦ (hyb.trans_le hbw).trans (hB'_sort.1 z h)
  cases hb_y : (colBump y col0).2 with
  | none =>
    have hlt := (colBump_snd_eq_none_iff y col0).mp hb_y
    have hY'_nil : Y' = [] := congrArg Prod.snd (colSweep_cons_of_none hY hb_y)
    have hcnt := hperm.countP_eq (fun z ↦ decide (y < z))
    have hc0 : col0.countP (fun z ↦ decide (y < z)) = 0 :=
      List.countP_eq_zero.mpr fun z hz ↦ by simp [not_lt_of_gt (hlt z hz)]
    have hcB' : B'.countP (fun z ↦ decide (y < z)) = B'.length :=
      List.countP_eq_length.mpr fun z hz ↦ by simp [hB'_gt z hz]
    have hle_cnt : B'.length ≤ col1.countP (fun z ↦ decide (y < z)) := hcB' ▸ hsubB'.countP_le
    rw [List.countP_append, List.countP_append, hY'_nil, hc0, List.countP_cons] at hcnt
    simp only [List.countP_nil, Nat.add_zero, lt_irrefl, decide_false, Bool.false_eq_true,
      ↓reduceIte] at hcnt
    have hys_le : ys.countP (fun z ↦ decide (y < z)) ≤ ys.length := List.countP_le_length
    simp only [List.length_cons] at hlen; omega
  | some y₀ =>
    have hY'0 : 0 < Y'.length ∧ Y'[0]'(by simp [Y', colSweep_cons, hb_y]) = y₀ :=
      ⟨by simp [Y', colSweep_cons, hb_y], by simp [Y', colSweep_cons, hb_y]⟩
    have hy₀ : y < y₀ :=
      ((hB'_gt _ (List.getElem_mem (Nat.lt_of_lt_of_le hY'0.1
        ((length_colSweep_snd_le _ _).trans hlen)))).trans_le (hle 0 hY'0.1)).trans_eq hY'0.2
    have hY'_sort : Y'.SortedLT := sortedLT_colSweep_snd hY hcol0
    have hY'_gt : ∀ z ∈ Y', y < z := fun z hz ↦ by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact hY'0.2 ▸ hy₀
      · exact hy₀.trans (hY'0.2 ▸ hY'_sort.getElem_lt_getElem_of_lt hpos)
    rcases exists_countP_bound_of_colSweep hY hcol0 hb_y hy₀ with hA | ⟨k, hk, hc_col0, hc_ys⟩
    · have hcnt := hperm.countP_eq (fun z ↦ decide (y < z))
      have hcB' : B'.countP (fun z ↦ decide (y < z)) = B'.length :=
        List.countP_eq_length.mpr fun z hz ↦ by simp [hB'_gt z hz]
      have hcY' : Y'.countP (fun z ↦ decide (y < z)) = Y'.length :=
        List.countP_eq_length.mpr fun z hz ↦ by simp [hY'_gt z hz]
      have hle_cnt : B'.length ≤ col1.countP (fun z ↦ decide (y < z)) := hcB' ▸ hsubB'.countP_le
      have hys_le : ys.countP (fun z ↦ decide (y < z)) ≤ ys.length := List.countP_le_length
      change col0.countP (fun z ↦ decide (y < z)) ≤ Y'.length at hA
      rw [List.countP_append, List.countP_append, hcY', List.countP_cons] at hcnt
      simp only [lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcnt
      simp only [List.length_cons] at hlen; omega
    · let p : α → Bool := fun z ↦ decide (y < z ∧ z ≤ Y'[k]'hk)
      have hcnt := hperm.countP_eq p
      have hkB' : k + 1 ≤ B'.length :=
        (Nat.succ_le_of_lt hk).trans ((length_colSweep_snd_le _ _).trans hlen)
      have hcB'_lb : k + 1 ≤ B'.countP p := by
        have htake : (B'.take (k + 1)).countP p = k + 1 := by
          rw [List.countP_eq_length.mpr, List.length_take_of_le hkB']
          intro z hz; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
          rw [List.length_take_of_le hkB'] at hj; rw [List.getElem_take]
          have hjY' : j < Y'.length := Nat.lt_of_lt_of_le hj hk
          have hj_le : Y'[j]'hjY' ≤ Y'[k]'hk :=
            (eq_or_lt_of_le (Nat.lt_succ_iff.mp hj)).elim (fun h ↦ by subst h; rfl)
              fun hlt ↦ (hY'_sort.getElem_lt_getElem_of_lt hlt).le
          have hBj_le : B'[j]'(Nat.lt_of_lt_of_le hj hkB') ≤ Y'[k]'hk :=
            (hle j hjY').trans hj_le
          simp [p, hB'_gt _ (List.getElem_mem _), hBj_le]
        exact htake ▸ (List.take_sublist (k + 1) B').countP_le
      have hcY'_lb : k + 1 ≤ Y'.countP p := by
        have htake : (Y'.take (k + 1)).countP p = k + 1 := by
          rw [List.countP_eq_length.mpr, List.length_take_of_le (Nat.succ_le_of_lt hk)]
          intro z hz; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
          rw [List.length_take_of_le (Nat.succ_le_of_lt hk)] at hj; rw [List.getElem_take]
          have hj_le : Y'[j]'(Nat.lt_of_lt_of_le hj hk) ≤ Y'[k]'hk :=
            (eq_or_lt_of_le (Nat.lt_succ_iff.mp hj)).elim (fun h ↦ by subst h; rfl)
              fun hlt ↦ (hY'_sort.getElem_lt_getElem_of_lt hlt).le
          simp [p, hY'_gt _ (List.getElem_mem _), hj_le]
        exact htake ▸ (List.take_sublist (k + 1) Y').countP_le
      have hle_cnt : k + 1 ≤ col1.countP p := hcB'_lb.trans hsubB'.countP_le
      have hc_ys' : (y :: ys).countP p ≤ k := by
        rw [List.countP_cons]; simp only [p, lt_irrefl, false_and, decide_false,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact (List.countP_mono_left fun z _ hz ↦ by
          simp only [decide_eq_true_eq] at hz ⊢; exact hz.2).trans hc_ys
      rw [List.countP_append, List.countP_append] at hcnt
      change col0.countP p ≤ k + 1 at hc_col0; omega

/-- **Single-Column Two-Sweep Dominance Equivalence**: for strictly increasing words `Y` and `B`
with `Y.length ≤ B.length` and any strictly increasing column `col0`, the second sweep
`colSweep B (colSweep Y col0).1` bumps at least `Y.length` entries and dominates
`(colSweep Y col0).2` entrywise from below if and only if `B` is entrywise at most `Y` on the
first `Y.length` positions. -/
theorem colSweep_le_iff {col0 Y B : List α} (hcol0 : col0.SortedLT) (hY : Y.SortedLT)
    (hB : B.SortedLT) (hYB : Y.length ≤ B.length) :
    (Y.length ≤ (colSweep B (colSweep Y col0).1).2.length ∧
      ∀ (j : ℕ) (hj : j < (colSweep Y col0).2.length)
        (hjB : j < (colSweep B (colSweep Y col0).1).2.length),
        (colSweep B (colSweep Y col0).1).2[j] ≤ (colSweep Y col0).2[j]) ↔
      ∀ (j : ℕ) (hj : j < Y.length), B[j]'(hj.trans_le hYB) ≤ Y[j] := by
  induction Y generalizing B col0 with
  | nil => simp
  | cons y ys ih =>
    cases B with
    | nil => simp at hYB
    | cons b bs =>
      have hys_bs : ys.length ≤ bs.length := Nat.le_of_succ_le_succ hYB
      have hY' := hY; rw [List.sortedLT_iff_pairwise, List.pairwise_cons] at hY'
      have hB' := hB; rw [List.sortedLT_iff_pairwise, List.pairwise_cons] at hB'
      rcases lt_or_ge y b with hyb | hby
      · exact ⟨fun ⟨hlen, hle⟩ ↦ False.elim (not_colSweep_le_of_lt hY hB hcol0 hyb hlen fun j hj ↦
            hle j hj (hj.trans_le ((length_colSweep_snd_le _ _).trans hlen))),
          fun h ↦ False.elim (not_lt_of_ge (h 0 (by simp)) hyb)⟩
      · have hrhs_iff : (∀ (j : ℕ) (hj : j < (y :: ys).length), (b :: bs)[j]'(hj.trans_le hYB) ≤
            (y :: ys)[j]) ↔ ∀ (j : ℕ) (hj : j < ys.length), bs[j]'(hj.trans_le hys_bs) ≤ ys[j] :=
          ⟨fun h j hj ↦ h (j + 1) (Nat.succ_lt_succ hj), fun h j hj ↦ by
            cases j with | zero => exact hby | succ j => exact h j (Nat.lt_of_succ_lt_succ hj)⟩
        rw [hrhs_iff]
        cases hb_y : (colBump y col0).2 with
        | none =>
          have hlt := (colBump_snd_eq_none_iff y col0).mp hb_y
          have hall_ys := forall_mem_append_singleton_lt hY'.1 hlt
          have hcol1_eq := colSweep_cons_of_none hY hb_y
          have hne_b : (colBump b (col0 ++ [y])).2 ≠ none := by
            rw [ne_eq, colBump_snd_eq_none_iff]
            exact fun hall ↦ not_lt_of_ge hby (hall y (by simp))
          obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hne_b
          obtain ⟨pfx, sfx, hsplit, hout_b, hpre_b, -⟩ :=
            (colBump_eq_some_iff b w (col0 ++ [y]) (colBump b (col0 ++ [y])).1).mp
              (Prod.ext rfl hw)
          have hsfx_sort : sfx.SortedLT := by
            have hc_sort : (col0 ++ [y]).SortedLT := by
              simpa [colBump_of_forall_lt y col0 hlt] using sortedLT_colBump y hcol0
            rw [hsplit, List.sortedLT_iff_pairwise, List.pairwise_append,
              List.pairwise_cons] at hc_sort
            exact List.sortedLT_iff_pairwise.mpr hc_sort.2.1.2
          have hsfx_ys : ∀ u ∈ ys, ∀ v ∈ sfx, v < u :=
            fun u hu v hv ↦ hall_ys u hu v (by rw [hsplit]; simp [hv])
          have hB'_eq : (colSweep (b :: bs) (col0 ++ y :: ys)).2 =
              w :: (colSweep bs (colSweep ys sfx).1).2 := by
            have hbump_full : colBump b (col0 ++ y :: ys) =
                ((pfx ++ [b]) ++ (sfx ++ ys), some w) := by
              rw [show col0 ++ y :: ys = (col0 ++ [y]) ++ ys by simp,
                colBump_append_of_snd_eq_some hw ys, hout_b]; simp
            rw [colSweep_cons, hbump_full]; dsimp only [Option.elim_some]
            rw [colSweep_prefix_lt (forall_mem_append_singleton_lt hB'.1 hpre_b),
              colSweep_of_forall_lt hY'.2.sortedLT hsfx_ys]
          have ih' := ih hsfx_sort hY'.2.sortedLT hB'.2.sortedLT hys_bs
          have hY'_sfx : (colSweep ys sfx).2 = [] := by
            rw [colSweep_of_forall_lt hY'.2.sortedLT hsfx_ys]
          rw [hcol1_eq]; dsimp only; rw [hB'_eq]
          simpa [hY'_sfx, Nat.succ_le_succ_iff] using ih'
        | some y₀ =>
          obtain ⟨before, after, hcol0_eq, hout_y, hpre_y, hyy₀⟩ :=
            (colBump_eq_some_iff y y₀ col0 (colBump y col0).1).mp (Prod.ext rfl hb_y)
          have hpfx_ys := forall_mem_append_singleton_lt hY'.1 hpre_y
          have hcol1_eq : colSweep (y :: ys) col0 =
              (before ++ y :: (colSweep ys after).1, y₀ :: (colSweep ys after).2) := by
            subst hcol0_eq; exact colSweep_cons_of_some hY hb_y hout_y hpre_y
          have hne_b : (colBump b (before ++ [y])).2 ≠ none := by
            rw [ne_eq, colBump_snd_eq_none_iff]
            exact fun hall ↦ not_lt_of_ge hby (hall y (by simp))
          obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hne_b
          obtain ⟨pfx, sfx, hsplit, hout_b, hpre_b, -⟩ :=
            (colBump_eq_some_iff b w (before ++ [y]) (colBump b (before ++ [y])).1).mp
              (Prod.ext rfl hw)
          have hwy₀ : w ≤ y₀ :=
            (List.mem_append.mp (by rw [hsplit]; simp : w ∈ before ++ [y])).elim
              (fun hm ↦ (hpre_y w hm).le.trans hyy₀) fun hm ↦ (List.mem_singleton.mp hm) ▸ hyy₀
          have hsfx_after_sort : (sfx ++ after).SortedLT := by
            have hc_sort : ((before ++ [y]) ++ after).SortedLT := by
              simpa [hout_y] using sortedLT_colBump y hcol0
            rw [hsplit, List.append_assoc, List.cons_append, List.sortedLT_iff_pairwise,
              List.pairwise_append, List.pairwise_cons] at hc_sort
            exact List.sortedLT_iff_pairwise.mpr hc_sort.2.1.2
          have hsfx_ys : ∀ u ∈ ys, ∀ v ∈ sfx, v < u :=
            fun u hu v hv ↦ hpfx_ys u hu v (by rw [hsplit]; simp [hv])
          have hB'_eq : (colSweep (b :: bs) (before ++ y :: (colSweep ys after).1)).2 =
              w :: (colSweep bs (colSweep ys (sfx ++ after)).1).2 := by
            have hbump_full : colBump b (before ++ y :: (colSweep ys after).1) =
                ((pfx ++ [b]) ++ (sfx ++ (colSweep ys after).1), some w) := by
              rw [show before ++ y :: (colSweep ys after).1 =
                  (before ++ [y]) ++ (colSweep ys after).1 by simp,
                colBump_append_of_snd_eq_some hw _, hout_b]; simp
            rw [colSweep_cons, hbump_full]; dsimp only [Option.elim_some]
            rw [colSweep_prefix_lt (forall_mem_append_singleton_lt hB'.1 hpre_b),
              colSweep_prefix_lt hsfx_ys]
          have hY'_sfx : (colSweep ys (sfx ++ after)).2 = (colSweep ys after).2 := by
            rw [colSweep_prefix_lt hsfx_ys]
          rw [← ih hsfx_after_sort hY'.2.sortedLT hB'.2.sortedLT hys_bs, hcol1_eq]
          dsimp only; rw [hB'_eq]; simp only [hY'_sfx, List.length_cons, Nat.succ_le_succ_iff]
          refine and_congr_right fun _ ↦
            ⟨fun h j hj hjB ↦ h (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hjB),
              fun h j hj hjB ↦ ?_⟩
          cases j with
          | zero => exact hwy₀
          | succ j => exact h j (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hjB)

/-- Concrete witness: sweeping `[0, 3]` through `[1, 2]` bumps `1` and appends `3`, producing
updated column `[0, 2, 3]` and bumped list `[1]`. -/
theorem colSweep_witness : colSweep [0, 3] [1, 2] = ([0, 2, 3], [1]) := by
  simp [colSweep_cons]

end Schensted
