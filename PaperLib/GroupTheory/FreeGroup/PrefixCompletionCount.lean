/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.FreeGroup.CyclicallyReducedCount

import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Start-End Reduced Word Counting, Prefix Completions, and Cyclic Rotations

This module develops exact counting formulas and uniform asymptotic error bounds for reduced
words in finitely generated free groups `FreeGroup α` with prescribed first and last letters,
translates prefix completion counts inside `FreeGroup.cycWordSphereFinset` into start-end counts,
and packages cyclic word rotation as an explicit equivalence on `FreeGroup.cycWordSphereFinset`,
all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.FreeGroup.wordSpherePrefixFirstFinset`: finite set of reduced words of length `k`
  starting with a fixed signed letter `s : α × Bool`.
- `PaperLib.FreeGroup.wordSphereStartEndFinset`: finite set of reduced words of length `m`
  starting with `t` and ending with `s`.
- `PaperLib.FreeGroup.cycWordSpherePrefixFinset`: finite set of cyclically reduced words of
  length `l` extending a reduced prefix `w₀`.
- `PaperLib.FreeGroup.cyclicRotateEquiv`: equivalence on `FreeGroup.cycWordSphereFinset α l`
  induced by `FreeGroup.cyclicRotate`.

## Main results

- `PaperLib.FreeGroup.card_wordSpherePrefixFirstFinset`,
  `PaperLib.FreeGroup.card_wordSpherePrefixFirstFinset_eq_ite`: exact cardinality
  `(2 * |α| - 1) ^ (k - 1)` for `1 ≤ k`.
- `PaperLib.FreeGroup.card_wordSphereStartEndFinset_one`,
  `PaperLib.FreeGroup.card_wordSphereStartEndFinset_two`,
  `PaperLib.FreeGroup.card_wordSphereStartEndFinset_succ_add`,
  `PaperLib.FreeGroup.card_wordSphereStartEndFinset_succ`: base cases and exact recurrence
  for start-end reduced word counts.
- `PaperLib.FreeGroup.card_wordSphereStartEndFinset_sub_eq`,
  `PaperLib.FreeGroup.card_wordSphereStartEndFinset_sub_bound`,
  `PaperLib.FreeGroup.abs_card_wordSphereStartEndFinset_sub_lt_one`: exact alternating remainder
  formula and uniform `< 1` bound around `(2 * |α| - 1) ^ (m - 1) / (2 * |α|)`.
- `PaperLib.FreeGroup.card_cycWordSpherePrefixFinset_eq_startEnd`,
  `PaperLib.FreeGroup.card_cycWordSpherePrefixFinset_sub_bound`,
  `PaperLib.FreeGroup.abs_card_cycWordSpherePrefixFinset_sub_lt_one`: bijection between
  cyclically reduced prefix completions and start-end words, plus the uniform `< 1` bound.
- `PaperLib.FreeGroup.cyclicRotateEquiv_apply`,
  `PaperLib.FreeGroup.cyclicRotateEquiv_symm_apply`,
  `PaperLib.FreeGroup.cyclicRotateEquiv_trans`, `PaperLib.FreeGroup.cyclicRotateEquiv_mod`:
  algebraic laws for the cyclic-rotation equivalence on `FreeGroup.cycWordSphereFinset α l`,
  together with concrete counting and sharpness examples on `FreeGroup (Fin 2)`.

## References

- Igor Rivin, *Growth in free groups (and other stories)—twelve years later*,
  Illinois J. Math. **54** (2010), 327–370, doi:10.1215/ijm/1299679752.
- Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Classics in Mathematics,
  Springer-Verlag, Berlin (2001), doi:10.1007/978-3-642-61896-3, ISBN 978-3-540-41158-1.
- Wolfgang Woess, *Random Walks on Infinite Graphs and Groups*, Cambridge Tracts in Mathematics
  **138**, Cambridge University Press, Cambridge (2000), doi:10.1017/cbo9780511470967,
  ISBN 0-521-55292-3.

## Tags

free group, reduced words, cyclically reduced words, prefix completion, cyclic rotation
-/

public section

open FreeGroup
open scoped commutatorElement

namespace PaperLib.FreeGroup

section ListHelpers

variable {α : Type*}

private lemma invPair_ne_self (s : α × Bool) : s ≠ (s.1, !s.2) := by
  intro h
  have hs : s.2 = !s.2 := congrArg Prod.snd h
  cases hb : s.2 <;> simp [hb] at hs

private lemma eq_invPair_iff (t s : α × Bool) : t = (s.1, !s.2) ↔ s = (t.1, !t.2) := by
  rcases t with ⟨t₁, t₂⟩
  rcases s with ⟨s₁, s₂⟩
  simp only [Prod.mk.injEq, Bool.eq_not]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩

private lemma singleton_prefix_iff_head? {s : α × Bool} {L : List (α × Bool)} :
    [s] <+: L ↔ L.head? = some s := by
  cases L with
  | nil => simp
  | cons a t => simp [List.cons_prefix_iff, eq_comm]

private lemma dropLast_append_eq_of_getLast?_eq {L : List (α × Bool)} {s : α × Bool}
    (hne : L ≠ []) (hs : L.getLast? = some s) : L.dropLast ++ [s] = L := by
  have hlast : L.getLast hne = s := by
    apply Option.some.inj
    rw [← List.getLast?_eq_some_getLast hne, hs]
  rw [← hlast, List.dropLast_append_getLast hne]

private lemma isReduced_append_singleton_of_ne {L : List (α × Bool)} {s : α × Bool}
    (hL : IsReduced L) (hlast : L.getLast? ≠ some (s.1, !s.2)) : IsReduced (L ++ [s]) := by
  refine List.isChain_append.mpr ⟨hL, List.isChain_singleton s, fun x hx y hy hxy ↦ ?_⟩
  rw [List.head?_cons, Option.mem_some_iff] at hy
  subst hy
  by_contra hbool
  apply hlast
  rw [Option.mem_def.mp hx]
  congr 1
  ext
  · exact hxy
  · cases hx2 : x.2 <;> cases hs2 : s.2 <;> simp_all

private lemma isReduced_cons_append_singleton {a b : α × Bool} {L : List (α × Bool)}
    (hL_ne : L ≠ []) (haL : IsReduced (a :: L)) (hLb : IsReduced (L ++ [b])) :
    IsReduced (a :: L ++ [b]) := by
  refine List.isChain_append.mpr ⟨haL, List.isChain_singleton b, fun x hx y hy ↦ ?_⟩
  rw [List.getLast?_cons_of_ne_nil hL_ne] at hx
  exact (List.isChain_append.mp hLb).2.2 x hx y hy

end ListHelpers

section WordSpherePrefixFirst

variable (α : Type*) [DecidableEq α] [Fintype α]

/-- The finite set of reduced words in `FreeGroup α` of length `k` whose first letter is `s`. -/
def wordSpherePrefixFirstFinset (k : ℕ) (s : α × Bool) : Finset (FreeGroup α) :=
  (wordSphereFinset α k).filter fun w ↦ w.toWord.head? = some s

/-- Definitional unfolding of `PaperLib.FreeGroup.wordSpherePrefixFirstFinset`. -/
lemma wordSpherePrefixFirstFinset_def (k : ℕ) (s : α × Bool) :
    wordSpherePrefixFirstFinset α k s =
      (wordSphereFinset α k).filter fun w ↦ w.toWord.head? = some s := by
  rfl

/-- Membership characterization for `PaperLib.FreeGroup.wordSpherePrefixFirstFinset`. -/
@[grind =]
theorem mem_wordSpherePrefixFirstFinset_iff {k : ℕ} {s : α × Bool} {w : FreeGroup α} :
    w ∈ wordSpherePrefixFirstFinset α k s ↔
      w.toWord.length = k ∧ w.toWord.head? = some s := by
  simp [wordSpherePrefixFirstFinset_def]

/-- A word in `wordSpherePrefixFirstFinset α k s` has reduced word length `k`. -/
theorem length_toWord_of_mem_wordSpherePrefixFirstFinset {k : ℕ} {s : α × Bool}
    {w : FreeGroup α} (hw : w ∈ wordSpherePrefixFirstFinset α k s) :
    w.toWord.length = k :=
  ((mem_wordSpherePrefixFirstFinset_iff α).mp hw).1

/-- A word in `wordSpherePrefixFirstFinset α k s` begins with the signed letter `s`. -/
theorem head?_toWord_of_mem_wordSpherePrefixFirstFinset {k : ℕ} {s : α × Bool}
    {w : FreeGroup α} (hw : w ∈ wordSpherePrefixFirstFinset α k s) :
    w.toWord.head? = some s :=
  ((mem_wordSpherePrefixFirstFinset_iff α).mp hw).2

/-- Every first-letter slice `wordSpherePrefixFirstFinset α k s` is contained in
`wordSphereFinset α k`. -/
theorem wordSpherePrefixFirstFinset_subset_wordSphereFinset (k : ℕ) (s : α × Bool) :
    wordSpherePrefixFirstFinset α k s ⊆ wordSphereFinset α k :=
  Finset.filter_subset _ _

/-- At length `0`, every first-letter slice `wordSpherePrefixFirstFinset α 0 s` is empty. -/
@[simp]
theorem wordSpherePrefixFirstFinset_zero (s : α × Bool) :
    wordSpherePrefixFirstFinset α 0 s = ∅ := by
  ext w
  simp only [mem_wordSpherePrefixFirstFinset_iff, Finset.notMem_empty, iff_false, not_and]
  intro hlen
  rw [List.length_eq_zero_iff.mp hlen, List.head?_nil]
  simp

/-- At length `0`, `wordSpherePrefixFirstFinset α 0 s` has cardinality `0`. -/
theorem card_wordSpherePrefixFirstFinset_zero (s : α × Bool) :
    (wordSpherePrefixFirstFinset α 0 s).card = 0 := by
  simp

/-- For `1 ≤ k`, there are `(2 * Fintype.card α - 1) ^ (k - 1)` reduced words of length `k`
starting with the signed letter `s`. -/
theorem card_wordSpherePrefixFirstFinset {k : ℕ} (hk : 1 ≤ k) (s : α × Bool) :
    (wordSpherePrefixFirstFinset α k s).card = (2 * Fintype.card α - 1) ^ (k - 1) := by
  have hmk_ne : mk [s] ≠ 1 := by
    intro h
    have hw := congrArg toWord h
    simp at hw
  have hmk_word : (mk [s]).toWord = [s] := by simp
  have hfilt : wordSpherePrefixFirstFinset α k s =
      (wordSphereFinset α ((mk [s]).toWord.length + (k - 1))).filter
        fun w ↦ (mk [s]).toWord <+: w.toWord := by
    have hlen : (mk [s]).toWord.length + (k - 1) = k := by
      rw [hmk_word, List.length_singleton]
      omega
    rw [hlen]
    ext w
    simp only [mem_wordSpherePrefixFirstFinset_iff, Finset.mem_filter,
      mem_wordSphereFinset_iff, hmk_word, singleton_prefix_iff_head?]
  rw [hfilt]
  exact card_wordSphereFinset_filter_prefix α hmk_ne (k - 1)

/-- Closed-form cardinality of `wordSpherePrefixFirstFinset α k s` for all `k : ℕ`. -/
theorem card_wordSpherePrefixFirstFinset_eq_ite (k : ℕ) (s : α × Bool) :
    (wordSpherePrefixFirstFinset α k s).card =
      if k = 0 then 0 else (2 * Fintype.card α - 1) ^ (k - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hk)]
    exact card_wordSpherePrefixFirstFinset α hk s

end WordSpherePrefixFirst

section WordSphereStartEnd

variable (α : Type*) [DecidableEq α] [Fintype α]

/-- The finite set of reduced words in `FreeGroup α` of length `m` whose first letter is `t` and
whose last letter is `s`. -/
def wordSphereStartEndFinset (m : ℕ) (t s : α × Bool) : Finset (FreeGroup α) :=
  (wordSphereFinset α m).filter fun w ↦
    w.toWord.head? = some t ∧ w.toWord.getLast? = some s

/-- Definitional unfolding of `PaperLib.FreeGroup.wordSphereStartEndFinset`. -/
lemma wordSphereStartEndFinset_def (m : ℕ) (t s : α × Bool) :
    wordSphereStartEndFinset α m t s =
      (wordSphereFinset α m).filter fun w ↦
        w.toWord.head? = some t ∧ w.toWord.getLast? = some s := by
  rfl

/-- Membership characterization for `PaperLib.FreeGroup.wordSphereStartEndFinset`. -/
@[grind =]
theorem mem_wordSphereStartEndFinset_iff {m : ℕ} {t s : α × Bool} {w : FreeGroup α} :
    w ∈ wordSphereStartEndFinset α m t s ↔
      w.toWord.length = m ∧ w.toWord.head? = some t ∧ w.toWord.getLast? = some s := by
  simp [wordSphereStartEndFinset_def]

/-- A word in `wordSphereStartEndFinset α m t s` has reduced word length `m`. -/
theorem length_toWord_of_mem_wordSphereStartEndFinset {m : ℕ} {t s : α × Bool}
    {w : FreeGroup α} (hw : w ∈ wordSphereStartEndFinset α m t s) :
    w.toWord.length = m :=
  ((mem_wordSphereStartEndFinset_iff α).mp hw).1

/-- A word in `wordSphereStartEndFinset α m t s` begins with the signed letter `t`. -/
theorem head?_toWord_of_mem_wordSphereStartEndFinset {m : ℕ} {t s : α × Bool}
    {w : FreeGroup α} (hw : w ∈ wordSphereStartEndFinset α m t s) :
    w.toWord.head? = some t :=
  ((mem_wordSphereStartEndFinset_iff α).mp hw).2.1

/-- A word in `wordSphereStartEndFinset α m t s` ends with the signed letter `s`. -/
theorem getLast?_toWord_of_mem_wordSphereStartEndFinset {m : ℕ} {t s : α × Bool}
    {w : FreeGroup α} (hw : w ∈ wordSphereStartEndFinset α m t s) :
    w.toWord.getLast? = some s :=
  ((mem_wordSphereStartEndFinset_iff α).mp hw).2.2

/-- Every start-end sphere slice is contained in the corresponding first-letter sphere slice. -/
theorem wordSphereStartEndFinset_subset_wordSpherePrefixFirstFinset (m : ℕ) (t s : α × Bool) :
    wordSphereStartEndFinset α m t s ⊆ wordSpherePrefixFirstFinset α m t := by
  intro w hw
  rw [mem_wordSphereStartEndFinset_iff] at hw
  rw [mem_wordSpherePrefixFirstFinset_iff]
  exact ⟨hw.1, hw.2.1⟩

/-- Every start-end sphere slice is contained in `wordSphereFinset α m`. -/
theorem wordSphereStartEndFinset_subset_wordSphereFinset (m : ℕ) (t s : α × Bool) :
    wordSphereStartEndFinset α m t s ⊆ wordSphereFinset α m :=
  (wordSphereStartEndFinset_subset_wordSpherePrefixFirstFinset α m t s).trans
    (wordSpherePrefixFirstFinset_subset_wordSphereFinset α m t)

/-- At length `0`, `wordSphereStartEndFinset α 0 t s` is empty. -/
@[simp]
theorem wordSphereStartEndFinset_zero (t s : α × Bool) :
    wordSphereStartEndFinset α 0 t s = ∅ := by
  ext w
  simp only [mem_wordSphereStartEndFinset_iff, Finset.notMem_empty, iff_false, not_and]
  intro hlen _
  rw [List.length_eq_zero_iff.mp hlen, List.getLast?_nil]
  simp

/-- At length `0`, `wordSphereStartEndFinset α 0 t s` has cardinality `0`. -/
theorem card_wordSphereStartEndFinset_zero (t s : α × Bool) :
    (wordSphereStartEndFinset α 0 t s).card = 0 := by
  simp

/-- At length `1`, `wordSphereStartEndFinset α 1 t s` has cardinality `1` if `t = s` and `0`
otherwise. -/
theorem card_wordSphereStartEndFinset_one (t s : α × Bool) :
    (wordSphereStartEndFinset α 1 t s).card = if t = s then 1 else 0 := by
  by_cases hts : t = s
  · subst hts
    have heq : wordSphereStartEndFinset α 1 t t = {mk [t]} := by
      ext w
      simp only [mem_wordSphereStartEndFinset_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hlen, hhead, _⟩
        obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
        rw [ha, List.head?_singleton, Option.some.injEq] at hhead
        subst hhead
        exact toWord_injective (by simpa using ha)
      · rintro rfl
        simp
    rw [heq, Finset.card_singleton, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · have heq : wordSphereStartEndFinset α 1 t s = ∅ := by
      ext w
      simp only [mem_wordSphereStartEndFinset_iff, Finset.notMem_empty, iff_false, not_and]
      intro hlen hhead hlast
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
      rw [ha, List.head?_singleton, Option.some.injEq] at hhead
      rw [ha, List.getLast?_singleton, Option.some.injEq] at hlast
      exact hts (hhead.symm.trans hlast)
    rw [heq, Finset.card_empty, ite_eq_right_iff.mpr fun h ↦ absurd h hts]

/-- At length `2`, `wordSphereStartEndFinset α 2 t s` has cardinality `0` if `s = (t.1, !t.2)`
and `1` otherwise. -/
theorem card_wordSphereStartEndFinset_two (t s : α × Bool) :
    (wordSphereStartEndFinset α 2 t s).card = if s = (t.1, !t.2) then 0 else 1 := by
  by_cases hinv : s = (t.1, !t.2)
  · have heq : wordSphereStartEndFinset α 2 t s = ∅ := by
      ext w
      simp only [mem_wordSphereStartEndFinset_iff, Finset.notMem_empty, iff_false, not_and]
      intro hlen hhead hlast
      obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
      have hred : IsReduced [a, b] := hab ▸ isReduced_toWord (x := w)
      rw [hab, List.head?_cons, Option.some.injEq] at hhead
      rw [hab, List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
      subst hhead hlast
      exact ne_inv_of_isReduced_cons_cons hred hinv
    rw [heq, Finset.card_empty, ite_eq_left_iff.mpr fun h ↦ absurd hinv h]
  · have hred : IsReduced [t, s] := by
      refine List.isChain_cons_cons.mpr ⟨fun hfst ↦ ?_, List.isChain_singleton s⟩
      by_contra hbool
      apply hinv
      ext
      · exact hfst.symm
      · cases ht : t.2 <;> cases hs : s.2 <;> simp_all
    have heq : wordSphereStartEndFinset α 2 t s = {mk [t, s]} := by
      ext w
      simp only [mem_wordSphereStartEndFinset_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hlen, hhead, hlast⟩
        obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
        rw [hab, List.head?_cons, Option.some.injEq] at hhead
        rw [hab, List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
        subst hhead hlast
        exact toWord_injective (by rw [hab, toWord_mk, hred.reduce_eq])
      · rintro rfl
        rw [toWord_mk, hred.reduce_eq]
        simp
    rw [heq, Finset.card_singleton, ite_eq_right_iff.mpr fun h ↦ absurd h hinv]

/-- Exact complementary identity in `ℕ` for `wordSphereStartEndFinset`: for `1 ≤ m`,
`|N(m + 1, t, s)| + |N(m, t, s⁻¹)| = (2 * |α| - 1) ^ (m - 1)`. -/
theorem card_wordSphereStartEndFinset_succ_add {m : ℕ} (hm : 1 ≤ m) (t s : α × Bool) :
    (wordSphereStartEndFinset α (m + 1) t s).card +
        (wordSphereStartEndFinset α m t (s.1, !s.2)).card =
      (2 * Fintype.card α - 1) ^ (m - 1) := by
  -- Step 1: Split `wordSpherePrefixFirstFinset α m t` by whether the last letter is `s⁻¹`.
  let good := (wordSpherePrefixFirstFinset α m t).filter fun v ↦
    v.toWord.getLast? ≠ some (s.1, !s.2)
  let bad := (wordSpherePrefixFirstFinset α m t).filter fun v ↦
    v.toWord.getLast? = some (s.1, !s.2)
  have hbad_eq : bad = wordSphereStartEndFinset α m t (s.1, !s.2) := by
    ext v
    simp only [bad, Finset.mem_filter, mem_wordSpherePrefixFirstFinset_iff,
      mem_wordSphereStartEndFinset_iff, and_assoc]
  have hsplit : good.card + bad.card = (wordSpherePrefixFirstFinset α m t).card := by
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not _
  -- Step 2: Construct mutually inverse bijections between `wordSphereStartEndFinset α (m + 1) t s`
  -- and `good` by dropping/appending the final letter `s`.
  have hgood_eq : (wordSphereStartEndFinset α (m + 1) t s).card = good.card := by
    refine Finset.card_bij' (fun w _ ↦ mk w.toWord.dropLast) (fun v _ ↦ v * mk [s])
      ?_ ?_ ?_ ?_
    · intro w hw
      rw [mem_wordSphereStartEndFinset_iff] at hw
      rcases hw with ⟨hw_len, hw_head, hw_last⟩
      have hw_ne : w.toWord ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hsplit_w : w.toWord.dropLast ++ [s] = w.toWord :=
        dropLast_append_eq_of_getLast?_eq hw_ne hw_last
      have hdrop_red : IsReduced w.toWord.dropLast :=
        isReduced_toWord.infix (List.dropLast_prefix _).isInfix
      have hdrop_word : (mk w.toWord.dropLast).toWord = w.toWord.dropLast := by
        rw [toWord_mk, hdrop_red.reduce_eq]
      have hdrop_len : w.toWord.dropLast.length = m := by
        have := congrArg List.length hsplit_w
        simp only [List.length_append, List.length_singleton] at this
        omega
      have hdrop_ne : w.toWord.dropLast ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hdrop_head : w.toWord.dropLast.head? = some t := by
        rw [← List.head?_append_of_ne_nil _ hdrop_ne, hsplit_w, hw_head]
      have hdrop_last : w.toWord.dropLast.getLast? ≠ some (s.1, !s.2) := by
        intro hbad
        have hchain := (List.isChain_append.mp (hsplit_w ▸ isReduced_toWord (x := w))).2.2
        have heq := hchain (s.1, !s.2) (Option.mem_def.mpr hbad) s (by simp) rfl
        cases hs2 : s.2 <;> simp [hs2] at heq
      simp only [good, Finset.mem_filter, mem_wordSpherePrefixFirstFinset_iff, hdrop_word]
      exact ⟨⟨hdrop_len, hdrop_head⟩, hdrop_last⟩
    · intro v hv
      simp only [good, Finset.mem_filter, mem_wordSpherePrefixFirstFinset_iff] at hv
      rcases hv with ⟨⟨hv_len, hv_head⟩, hv_last⟩
      have hv_ne : v.toWord ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hword : (v * mk [s]).toWord = v.toWord ++ [s] := by
        rw [toWord_mul_mk_eq s.1 s.2 v, ite_eq_right_iff.mpr fun hc ↦ (hv_last hc).elim,
          List.concat_eq_append]
      rw [mem_wordSphereStartEndFinset_iff, hword]
      refine ⟨by simp [hv_len], ?_, List.getLast?_concat⟩
      rw [List.head?_append_of_ne_nil _ hv_ne, hv_head]
    · intro w hw
      rw [mem_wordSphereStartEndFinset_iff] at hw
      have hw_ne : w.toWord ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hsplit_w : w.toWord.dropLast ++ [s] = w.toWord :=
        dropLast_append_eq_of_getLast?_eq hw_ne hw.2.2
      change mk w.toWord.dropLast * mk [s] = w
      rw [mul_mk, hsplit_w, mk_toWord]
    · intro v hv
      simp only [good, Finset.mem_filter, mem_wordSpherePrefixFirstFinset_iff] at hv
      have hword : (v * mk [s]).toWord = v.toWord ++ [s] := by
        rw [toWord_mul_mk_eq s.1 s.2 v, ite_eq_right_iff.mpr fun hc ↦ (hv.2 hc).elim,
          List.concat_eq_append]
      change mk (v * mk [s]).toWord.dropLast = v
      rw [hword, List.dropLast_concat, mk_toWord]
  rw [hgood_eq, ← hbad_eq, hsplit, card_wordSpherePrefixFirstFinset α hm t]

/-- Exact integer recurrence for `wordSphereStartEndFinset`: for `1 ≤ Fintype.card α` and
`1 ≤ m`, `|N(m + 1, t, s)| = (2 * |α| - 1) ^ (m - 1) - |N(m, t, s⁻¹)|` in `ℤ`. -/
theorem card_wordSphereStartEndFinset_succ (hr : 1 ≤ Fintype.card α) {m : ℕ} (hm : 1 ≤ m)
    (t s : α × Bool) :
    ((wordSphereStartEndFinset α (m + 1) t s).card : ℤ) =
      (2 * (Fintype.card α : ℤ) - 1) ^ (m - 1) -
        (wordSphereStartEndFinset α m t (s.1, !s.2)).card := by
  have hnat := card_wordSphereStartEndFinset_succ_add α hm t s
  have hcast : ((wordSphereStartEndFinset α (m + 1) t s).card : ℤ) +
      (wordSphereStartEndFinset α m t (s.1, !s.2)).card =
      ((2 * Fintype.card α - 1 : ℕ) : ℤ) ^ (m - 1) := by
    exact_mod_cast hnat
  have h1 : 1 ≤ 2 * Fintype.card α := by omega
  push_cast [Nat.cast_sub h1] at hcast
  omega

end WordSphereStartEnd

section ParkLemma

variable (α : Type*) [DecidableEq α] [Fintype α]

/-- Exact alternating remainder formula for the count of length-`m` reduced words with fixed
first and last letters `t` and `s` (`1 ≤ m`, `1 ≤ Fintype.card α`). -/
theorem card_wordSphereStartEndFinset_sub_eq (hr : 1 ≤ Fintype.card α) {m : ℕ} (hm : 1 ≤ m)
    (t s : α × Bool) :
    ((wordSphereStartEndFinset α m t s).card : ℝ) -
        (2 * (Fintype.card α : ℝ) - 1) ^ (m - 1) / (2 * (Fintype.card α : ℝ)) =
      (-1 : ℝ) ^ m / (2 * (Fintype.card α : ℝ)) +
        if s = t ∧ Odd m then 1 else if s = (t.1, !t.2) ∧ Even m then -1 else 0 := by
  have hr_pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast hr
  have h2r_pos : 0 < 2 * (Fintype.card α : ℝ) := mul_pos zero_lt_two hr_pos
  have h2r_ne : (2 * (Fintype.card α : ℝ)) ≠ 0 := h2r_pos.ne'
  induction m, hm using Nat.le_induction generalizing s with
  -- Step 1: Base case `m = 1` from `card_wordSphereStartEndFinset_one`.
  | base =>
    rw [card_wordSphereStartEndFinset_one]
    have h1_od : Odd 1 := ⟨0, rfl⟩
    have h1_not_ev : ¬ Even 1 := Nat.not_even_one
    by_cases hst : s = t
    · simp only [hst, ↓reduceIte, Nat.sub_self, pow_zero, pow_one, h1_od, and_self, Nat.cast_one]
      ring
    · simp only [hst, Ne.symm hst, ↓reduceIte, Nat.sub_self, pow_zero, pow_one, h1_not_ev,
        false_and, and_false, Nat.cast_zero]
      ring
  -- Step 2: Inductive step `m ↦ m + 1` via the negated discrepancy recurrence.
  | succ m hm' ih =>
    have hrec_int := card_wordSphereStartEndFinset_succ α hr hm' t s
    have hrec : ((wordSphereStartEndFinset α (m + 1) t s).card : ℝ) =
        (2 * (Fintype.card α : ℝ) - 1) ^ (m - 1) -
          (wordSphereStartEndFinset α m t (s.1, !s.2)).card := by
      exact_mod_cast hrec_int
    have hih := ih (s.1, !s.2)
    have hgeom : (2 * (Fintype.card α : ℝ) - 1) ^ (m - 1) -
        (2 * (Fintype.card α : ℝ) - 1) ^ m / (2 * (Fintype.card α : ℝ)) -
        (2 * (Fintype.card α : ℝ) - 1) ^ (m - 1) / (2 * (Fintype.card α : ℝ)) = 0 := by
      have hm_sub : m = (m - 1) + 1 := by omega
      conv_lhs =>
        arg 1; arg 2
        rw [hm_sub, pow_succ]
      rw [sub_sub, ← add_div,
        show (2 * (Fintype.card α : ℝ) - 1) ^ (m - 1) * (2 * (Fintype.card α : ℝ) - 1) +
            (2 * (Fintype.card α : ℝ) - 1) ^ (m - 1) =
          (2 * (Fintype.card α : ℝ) - 1) ^ (m - 1) * (2 * (Fintype.card α : ℝ)) by ring,
        mul_div_cancel_right₀ _ h2r_ne, sub_self]
    have hstep : ((wordSphereStartEndFinset α (m + 1) t s).card : ℝ) -
        (2 * (Fintype.card α : ℝ) - 1) ^ ((m + 1) - 1) / (2 * (Fintype.card α : ℝ)) =
        -(((wordSphereStartEndFinset α m t (s.1, !s.2)).card : ℝ) -
          (2 * (Fintype.card α : ℝ) - 1) ^ (m - 1) / (2 * (Fintype.card α : ℝ))) := by
      rw [hrec, Nat.add_sub_cancel, ← add_zero (-(((wordSphereStartEndFinset α m t
        (s.1, !s.2)).card : ℝ) - (2 * (Fintype.card α : ℝ) - 1) ^ (m - 1) /
        (2 * (Fintype.card α : ℝ)))), ← hgeom]
      ring
    rw [hstep, hih, neg_add, show -((-1 : ℝ) ^ m / (2 * (Fintype.card α : ℝ))) =
      (-1 : ℝ) ^ (m + 1) / (2 * (Fintype.card α : ℝ)) by rw [pow_succ]; ring]
    congr 1
    have hinv_t : (s.1, !s.2) = t ↔ s = (t.1, !t.2) := by
      rw [eq_comm, eq_invPair_iff]
    have hinv_inv : (s.1, !s.2) = (t.1, !t.2) ↔ s = t := by
      rw [eq_invPair_iff]
      simp [Prod.ext_iff, eq_comm]
    have hodd_succ : Odd (m + 1) ↔ Even m := by
      simp only [Nat.odd_iff, Nat.even_iff]
      omega
    have heven_succ : Even (m + 1) ↔ Odd m := by
      simp only [Nat.even_iff, Nat.odd_iff]
      omega
    simp only [hinv_t, hinv_inv, hodd_succ, heven_succ]
    by_cases h1 : s = (t.1, !t.2) ∧ Odd m <;> by_cases h2 : s = t ∧ Even m
    · exact False.elim (invPair_ne_self t (h2.1.symm.trans h1.1))
    · simp [h1]
    · simp [h2, invPair_ne_self t]
    · simp [h1, h2]

/-- Sharp uniform error bound for start-end reduced word counting: for `1 ≤ Fintype.card α` and
`1 ≤ m`, the discrepancy from `(2 * |α| - 1) ^ (m - 1) / (2 * |α|)` has absolute value at most
`1 - 1 / (2 * |α|)`. -/
theorem card_wordSphereStartEndFinset_sub_bound (hr : 1 ≤ Fintype.card α) {m : ℕ} (hm : 1 ≤ m)
    (t s : α × Bool) :
    |((wordSphereStartEndFinset α m t s).card : ℝ) -
        (2 * (Fintype.card α : ℝ) - 1) ^ (m - 1) / (2 * (Fintype.card α : ℝ))| ≤
      1 - 1 / (2 * (Fintype.card α : ℝ)) := by
  rw [card_wordSphereStartEndFinset_sub_eq α hr hm t s]
  have hr_pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast hr
  have hr_real : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast hr
  have h2r_pos : (0 : ℝ) < 2 * (Fintype.card α : ℝ) := mul_pos zero_lt_two hr_pos
  have h1_le_2r : (1 : ℝ) ≤ 2 * (Fintype.card α : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ 2 * Fintype.card α)
  have hsub_nonneg : 0 ≤ 1 - 1 / (2 * (Fintype.card α : ℝ)) :=
    sub_nonneg.mpr ((div_le_one h2r_pos).mpr h1_le_2r)
  have hinv_le : 1 / (2 * (Fintype.card α : ℝ)) ≤ 1 - 1 / (2 * (Fintype.card α : ℝ)) := by
    rw [le_sub_iff_add_le, ← add_div, one_add_one_eq_two, div_mul_cancel_left₀ two_ne_zero,
      ← one_div, div_le_one hr_pos]
    exact hr_real
  split_ifs with h1 h2
  · rw [h1.2.neg_one_pow]
    have hval : (-1 : ℝ) / (2 * (Fintype.card α : ℝ)) + 1 =
        1 - 1 / (2 * (Fintype.card α : ℝ)) := by ring
    rw [hval, abs_of_nonneg hsub_nonneg]
  · rw [h2.2.neg_one_pow]
    have hval : (1 : ℝ) / (2 * (Fintype.card α : ℝ)) + -1 =
        -(1 - 1 / (2 * (Fintype.card α : ℝ))) := by ring
    rw [hval, abs_neg, abs_of_nonneg hsub_nonneg]
  · rw [add_zero, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos h2r_pos]
    exact hinv_le

/-- Uniform strict `< 1` error bound for start-end reduced word counting (`1 ≤ Fintype.card α`,
`1 ≤ m`). -/
theorem abs_card_wordSphereStartEndFinset_sub_lt_one (hr : 1 ≤ Fintype.card α) {m : ℕ}
    (hm : 1 ≤ m) (t s : α × Bool) :
    |((wordSphereStartEndFinset α m t s).card : ℝ) -
        (2 * (Fintype.card α : ℝ) - 1) ^ (m - 1) / (2 * (Fintype.card α : ℝ))| < 1 := by
  have hr_pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast hr
  have h2r_pos : 0 < 2 * (Fintype.card α : ℝ) := mul_pos zero_lt_two hr_pos
  have hinv_pos : 0 < 1 / (2 * (Fintype.card α : ℝ)) := one_div_pos.mpr h2r_pos
  exact (card_wordSphereStartEndFinset_sub_bound α hr hm t s).trans_lt (sub_lt_self 1 hinv_pos)

end ParkLemma

section CycWordSpherePrefix

variable (α : Type*) [DecidableEq α] [Fintype α]

/-- The finite set of cyclically reduced words of length `l` whose reduced word starts with the
prefix `w₀.toWord`. -/
def cycWordSpherePrefixFinset (l : ℕ) (w₀ : FreeGroup α) : Finset (FreeGroup α) :=
  (cycWordSphereFinset α l).filter fun w ↦ w₀.toWord <+: w.toWord

/-- Definitional unfolding of `PaperLib.FreeGroup.cycWordSpherePrefixFinset`. -/
lemma cycWordSpherePrefixFinset_def (l : ℕ) (w₀ : FreeGroup α) :
    cycWordSpherePrefixFinset α l w₀ =
      (cycWordSphereFinset α l).filter fun w ↦ w₀.toWord <+: w.toWord := by
  rfl

/-- Membership characterization for `PaperLib.FreeGroup.cycWordSpherePrefixFinset`. -/
@[grind =]
theorem mem_cycWordSpherePrefixFinset_iff {l : ℕ} {w₀ w : FreeGroup α} :
    w ∈ cycWordSpherePrefixFinset α l w₀ ↔
      w.toWord.length = l ∧ IsCyclicallyReduced w.toWord ∧ w₀.toWord <+: w.toWord := by
  simp only [cycWordSpherePrefixFinset_def, Finset.mem_filter, mem_cycWordSphereFinset_iff,
    and_assoc]

/-- A word in `cycWordSpherePrefixFinset α l w₀` has reduced word length `l`. -/
theorem length_toWord_of_mem_cycWordSpherePrefixFinset {l : ℕ} {w₀ w : FreeGroup α}
    (hw : w ∈ cycWordSpherePrefixFinset α l w₀) : w.toWord.length = l :=
  ((mem_cycWordSpherePrefixFinset_iff α).mp hw).1

/-- A word in `cycWordSpherePrefixFinset α l w₀` has a cyclically reduced normal form. -/
theorem isCyclicallyReduced_toWord_of_mem_cycWordSpherePrefixFinset {l : ℕ} {w₀ w : FreeGroup α}
    (hw : w ∈ cycWordSpherePrefixFinset α l w₀) : IsCyclicallyReduced w.toWord :=
  ((mem_cycWordSpherePrefixFinset_iff α).mp hw).2.1

/-- A word in `cycWordSpherePrefixFinset α l w₀` begins with `w₀.toWord` as a list prefix. -/
theorem prefix_toWord_of_mem_cycWordSpherePrefixFinset {l : ℕ} {w₀ w : FreeGroup α}
    (hw : w ∈ cycWordSpherePrefixFinset α l w₀) : w₀.toWord <+: w.toWord :=
  ((mem_cycWordSpherePrefixFinset_iff α).mp hw).2.2

/-- Every prefix-restricted cyclically reduced sphere slice is contained in
`cycWordSphereFinset α l`. -/
theorem cycWordSpherePrefixFinset_subset_cycWordSphereFinset (l : ℕ) (w₀ : FreeGroup α) :
    cycWordSpherePrefixFinset α l w₀ ⊆ cycWordSphereFinset α l :=
  Finset.filter_subset _ _

/-- Every cyclically reduced word of length `l` extends the identity prefix `1`. -/
@[simp]
theorem cycWordSpherePrefixFinset_one (l : ℕ) :
    cycWordSpherePrefixFinset α l 1 = cycWordSphereFinset α l := by
  ext w
  simp [mem_cycWordSpherePrefixFinset_iff, mem_cycWordSphereFinset_iff]

/-- When `l < w₀.toWord.length`, no length-`l` cyclically reduced word can have `w₀.toWord` as a
prefix. -/
theorem cycWordSpherePrefixFinset_eq_empty_of_lt {l : ℕ} {w₀ : FreeGroup α}
    (h : l < w₀.toWord.length) : cycWordSpherePrefixFinset α l w₀ = ∅ := by
  ext w
  simp only [mem_cycWordSpherePrefixFinset_iff, Finset.notMem_empty, iff_false, not_and]
  intro hlen _ hpref
  have := hpref.length_le
  omega

/-- A cyclically reduced word of length `l` is the unique length-`l` cyclically reduced word
extending itself. -/
theorem card_cycWordSpherePrefixFinset_eq_one_of_mem {l : ℕ} {w₀ : FreeGroup α}
    (hw₀ : w₀ ∈ cycWordSphereFinset α l) : (cycWordSpherePrefixFinset α l w₀).card = 1 := by
  rw [cycWordSpherePrefixFinset_def]
  exact card_cycWordSphereFinset_filter_prefix_eq_one α hw₀

/-- Exact bijection between cyclically reduced length-`l` completions of a nonempty prefix `w₀`
(`1 ≤ w₀.toWord.length < l`) with first letter `s` and last letter `t`, and reduced words of
length `l - w₀.toWord.length + 2` starting with `t` and ending with `s`. -/
theorem card_cycWordSpherePrefixFinset_eq_startEnd_of_one_le {l : ℕ} {w₀ : FreeGroup α}
    (hw₀ : 1 ≤ w₀.toWord.length) (hlt : w₀.toWord.length < l) {s t : α × Bool}
    (hs : w₀.toWord.head? = some s) (ht : w₀.toWord.getLast? = some t) :
    (cycWordSpherePrefixFinset α l w₀).card =
      (wordSphereStartEndFinset α (l - w₀.toWord.length + 2) t s).card := by
  set u := w₀.toWord
  have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hu_red : IsReduced u := isReduced_toWord
  have hu_last : u.dropLast ++ [t] = u := dropLast_append_eq_of_getLast?_eq hu_ne ht
  -- Step 1: Decompose a completion `w` with reduced word `u ++ v` into reduced `t :: v ++ [s]`.
  have hdecomp_w : ∀ {w : FreeGroup α} {v : List (α × Bool)},
      w.toWord.length = l → IsCyclicallyReduced w.toWord → u ++ v = w.toWord →
      v ≠ [] ∧ v.length = l - u.length ∧ IsReduced (t :: v ++ [s]) := by
    intro w v hw_len hw_cr hv
    have hv_ne : v ≠ [] := by
      have hlen := congrArg List.length hv
      rw [List.length_append, hw_len] at hlen
      exact List.ne_nil_of_length_pos (by omega)
    have hv_len : v.length = l - u.length := by
      have hlen := congrArg List.length hv
      rw [List.length_append, hw_len] at hlen
      omega
    have hv_red : IsReduced v := hw_cr.isReduced.infix ⟨u, [], by simpa using hv⟩
    have htv_red : IsReduced (t :: v) := by
      have h1 : (u.dropLast ++ [t]) ++ v = w.toWord := by rw [hu_last, hv]
      refine hw_cr.isReduced.infix ⟨u.dropLast, [], ?_⟩
      rw [List.append_nil, ← h1, List.append_assoc, List.singleton_append]
    have hvs_red : IsReduced (v ++ [s]) := by
      refine isReduced_append_singleton_of_ne hv_red ?_
      have hw_head : w.toWord.head? = some s := by
        rw [← hv, List.head?_append_of_ne_nil _ hu_ne, hs]
      have hw_last : w.toWord.getLast? = v.getLast? := by
        rw [← hv, List.getLast?_append_of_ne_nil _ hv_ne]
      intro hbad
      have hc := hw_cr.2 (s.1, !s.2) (hw_last.symm ▸ hbad) s hw_head rfl
      cases hs2 : s.2 <;> simp [hs2] at hc
    exact ⟨hv_ne, hv_len, isReduced_cons_append_singleton hv_ne htv_red hvs_red⟩
  -- Step 2: Strip endpoints of `z ∈ wordSphereStartEndFinset` to build a cyclically reduced `u ++
  -- v`.
  have hdecomp_z : ∀ {z : FreeGroup α},
      z.toWord.length = l - u.length + 2 → z.toWord.head? = some t →
      z.toWord.getLast? = some s →
      let v := z.toWord.tail.dropLast
      z.toWord = t :: v ++ [s] ∧ v ≠ [] ∧ v.length = l - u.length ∧ IsReduced (u ++ v) ∧
        IsCyclicallyReduced (u ++ v) := by
    intro z hz_len hz_head hz_last
    have hz_ne : z.toWord ≠ [] := List.ne_nil_of_length_pos (by omega)
    have htail_ne : z.toWord.tail ≠ [] := by
      have hlen : z.toWord.tail.length = z.toWord.length - 1 := List.length_tail
      exact List.ne_nil_of_length_pos (by omega)
    set v := z.toWord.tail.dropLast
    have hz_eq : z.toWord = t :: v ++ [s] := by
      have h1 : z.toWord.head hz_ne :: z.toWord.tail = z.toWord := List.cons_head_tail hz_ne
      have h2 : v ++ [z.toWord.tail.getLast htail_ne] = z.toWord.tail :=
        List.dropLast_append_getLast htail_ne
      have hhd : z.toWord.head hz_ne = t := by
        apply Option.some.inj
        rw [← List.head?_eq_some_head hz_ne, hz_head]
      have hlt' : z.toWord.tail.getLast htail_ne = s := by
        apply Option.some.inj
        rw [← List.getLast?_eq_some_getLast htail_ne,
          ← List.getLast?_cons_of_ne_nil htail_ne, List.cons_head_tail hz_ne, hz_last]
      rw [hhd] at h1
      rw [hlt'] at h2
      rw [← h1, ← h2, ← List.cons_append]
    have hv_len : v.length = l - u.length := by
      have hlen := congrArg List.length hz_eq
      rw [hz_len, List.length_append, List.length_cons, List.length_singleton] at hlen
      omega
    have hv_ne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hv_red : IsReduced v := isReduced_toWord.infix ⟨[t], [s], by rw [hz_eq]; simp⟩
    have htv_red : IsReduced (t :: v) := isReduced_toWord.infix ⟨[], [s], by rw [hz_eq]; simp⟩
    have hvs_red : IsReduced (v ++ [s]) := isReduced_toWord.infix ⟨[t], [], by rw [hz_eq]; simp⟩
    have huv_red : IsReduced (u ++ v) := by
      refine List.isChain_append.mpr ⟨hu_red, hv_red, fun x hx y hy hxy ↦ ?_⟩
      rw [ht, Option.mem_some_iff] at hx
      subst hx
      exact (List.isChain_cons.mp htv_red).1 y (Option.mem_def.mp hy) hxy
    have huv_cr : IsCyclicallyReduced (u ++ v) := by
      rw [isCyclicallyReduced_iff]
      refine ⟨huv_red, fun x hx y hy hxy ↦ ?_⟩
      rw [List.getLast?_append_of_ne_nil _ hv_ne] at hx
      rw [List.head?_append_of_ne_nil _ hu_ne, hs, Option.mem_some_iff] at hy
      subst hy
      exact (List.isChain_append.mp hvs_red).2.2 x hx s (by simp) hxy
    exact ⟨hz_eq, hv_ne, hv_len, huv_red, huv_cr⟩
  -- Step 3: Establish the mutually inverse bijection between the two finite sets.
  refine Finset.card_bij'
    (fun w _ ↦ mk (t :: w.toWord.drop u.length ++ [s]))
    (fun z _ ↦ mk (u ++ z.toWord.tail.dropLast))
    ?_ ?_ ?_ ?_
  · intro w hw
    rw [mem_cycWordSpherePrefixFinset_iff] at hw
    rcases hw with ⟨hw_len, hw_cr, ⟨v, hv⟩⟩
    change u ++ v = w.toWord at hv
    obtain ⟨_, hv_len, hred⟩ := hdecomp_w hw_len hw_cr hv
    have hv_eq : w.toWord.drop u.length = v := by rw [← hv, List.drop_left]
    have hword : (mk (t :: v ++ [s])).toWord = t :: v ++ [s] := by
      rw [toWord_mk, hred.reduce_eq]
    rw [mem_wordSphereStartEndFinset_iff, hv_eq, hword]
    refine ⟨?_, ?_, List.getLast?_concat⟩
    · rw [List.length_append, List.length_cons, List.length_singleton, hv_len]
    · simp
  · intro z hz
    rw [mem_wordSphereStartEndFinset_iff] at hz
    rcases hz with ⟨hz_len, hz_head, hz_last⟩
    obtain ⟨_, _, hv_len, huv_red, huv_cr⟩ := hdecomp_z hz_len hz_head hz_last
    set v := z.toWord.tail.dropLast
    have hword : (mk (u ++ v)).toWord = u ++ v := by
      rw [toWord_mk, huv_red.reduce_eq]
    rw [mem_cycWordSpherePrefixFinset_iff, hword]
    refine ⟨?_, huv_cr, List.prefix_append u v⟩
    rw [List.length_append, hv_len]
    omega
  · intro w hw
    rw [mem_cycWordSpherePrefixFinset_iff] at hw
    rcases hw with ⟨hw_len, hw_cr, ⟨v, hv⟩⟩
    change u ++ v = w.toWord at hv
    obtain ⟨_, _, hred⟩ := hdecomp_w hw_len hw_cr hv
    have hv_eq : w.toWord.drop u.length = v := by rw [← hv, List.drop_left]
    change mk (u ++ (mk (t :: w.toWord.drop u.length ++ [s])).toWord.tail.dropLast) = w
    rw [hv_eq, toWord_mk, hred.reduce_eq, List.cons_append, List.tail_cons,
      List.dropLast_concat, hv, mk_toWord]
  · intro z hz
    rw [mem_wordSphereStartEndFinset_iff] at hz
    rcases hz with ⟨hz_len, hz_head, hz_last⟩
    obtain ⟨hz_eq, _, _, huv_red, _⟩ := hdecomp_z hz_len hz_head hz_last
    rw [toWord_mk, huv_red.reduce_eq, List.drop_left, ← hz_eq, mk_toWord]

/-- Exact bijection between cyclically reduced length-`l` completions of a reduced prefix `w₀`
(`2 ≤ w₀.toWord.length < l`) with first letter `s` and last letter `t`, and reduced words of
length `l - w₀.toWord.length + 2` starting with `t` and ending with `s`. -/
theorem card_cycWordSpherePrefixFinset_eq_startEnd {l : ℕ} {w₀ : FreeGroup α}
    (hw₀ : 2 ≤ w₀.toWord.length) (hlt : w₀.toWord.length < l) {s t : α × Bool}
    (hs : w₀.toWord.head? = some s) (ht : w₀.toWord.getLast? = some t) :
    (cycWordSpherePrefixFinset α l w₀).card =
      (wordSphereStartEndFinset α (l - w₀.toWord.length + 2) t s).card :=
  card_cycWordSpherePrefixFinset_eq_startEnd_of_one_le α (by omega) hlt hs ht

/-- Uniform error bound for cyclically reduced prefix completion counts: for `1 ≤ Fintype.card α`,
`2 ≤ k < l`, and `w₀ ∈ wordSphereFinset α k`, the number of cyclically reduced words of length `l`
extending `w₀.toWord` differs from `(2 * |α| - 1) ^ (l - k + 1) / (2 * |α|)` by at most
`1 - 1 / (2 * |α|)`. -/
theorem card_cycWordSpherePrefixFinset_sub_bound (hr : 1 ≤ Fintype.card α) {k l : ℕ}
    (hk : 2 ≤ k) (hkl : k < l) {w₀ : FreeGroup α} (hw₀ : w₀ ∈ wordSphereFinset α k) :
    |((cycWordSpherePrefixFinset α l w₀).card : ℝ) -
        (2 * (Fintype.card α : ℝ) - 1) ^ (l - k + 1) / (2 * (Fintype.card α : ℝ))| ≤
      1 - 1 / (2 * (Fintype.card α : ℝ)) := by
  rw [mem_wordSphereFinset_iff] at hw₀
  have hne : w₀.toWord ≠ [] := List.ne_nil_of_length_pos (by omega)
  set s := w₀.toWord.head hne
  set t := w₀.toWord.getLast hne
  have hs : w₀.toWord.head? = some s := List.head?_eq_some_head hne
  have ht : w₀.toWord.getLast? = some t := List.getLast?_eq_some_getLast hne
  rw [card_cycWordSpherePrefixFinset_eq_startEnd α (by omega) (by omega) hs ht, hw₀]
  have hm : 1 ≤ l - k + 2 := by omega
  have hsub : (l - k + 2) - 1 = l - k + 1 := by omega
  simpa [hsub] using card_wordSphereStartEndFinset_sub_bound α hr hm t s

/-- Uniform strict `< 1` error bound for cyclically reduced prefix completion counts
(`1 ≤ Fintype.card α`, `2 ≤ k < l`, `w₀ ∈ wordSphereFinset α k`). -/
theorem abs_card_cycWordSpherePrefixFinset_sub_lt_one (hr : 1 ≤ Fintype.card α) {k l : ℕ}
    (hk : 2 ≤ k) (hkl : k < l) {w₀ : FreeGroup α} (hw₀ : w₀ ∈ wordSphereFinset α k) :
    |((cycWordSpherePrefixFinset α l w₀).card : ℝ) -
        (2 * (Fintype.card α : ℝ) - 1) ^ (l - k + 1) / (2 * (Fintype.card α : ℝ))| < 1 := by
  have hr_pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast hr
  have h2r_pos : 0 < 2 * (Fintype.card α : ℝ) := mul_pos zero_lt_two hr_pos
  have hinv_pos : 0 < 1 / (2 * (Fintype.card α : ℝ)) := one_div_pos.mpr h2r_pos
  exact (card_cycWordSpherePrefixFinset_sub_bound α hr hk hkl hw₀).trans_lt
    (sub_lt_self 1 hinv_pos)

end CycWordSpherePrefix

section CyclicRotateEquiv

variable (α : Type*) [DecidableEq α] [Fintype α]

private lemma cyclicRotate_mem_cycWordSphereFinset {l : ℕ} {w : FreeGroup α}
    (hw : w ∈ cycWordSphereFinset α l) (d : ℕ) :
    cyclicRotate w d ∈ cycWordSphereFinset α l := by
  rw [mem_cycWordSphereFinset_iff] at hw ⊢
  exact ⟨hw.1 ▸ hw.2.length_toWord_cyclicRotate d, hw.2.isCyclicallyReduced_cyclicRotate d⟩

private lemma cyclicRotate_cancel_add_mod {l : ℕ} {w : FreeGroup α}
    (hw : w ∈ cycWordSphereFinset α l) (d : ℕ) :
    cyclicRotate (cyclicRotate w d) (l - d % l) = w := by
  rw [mem_cycWordSphereFinset_iff] at hw
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have hw1 : w = 1 := toWord_eq_nil_iff.mp (List.length_eq_zero_iff.mp hw.1)
    subst hw1
    simp
  · rw [← hw.1, ← cyclicRotate_mod w d, hw.1, hw.2.cyclicRotate_cyclicRotate]
    have hlt : d % l < l := Nat.mod_lt d hl
    rw [show d % l + (l - d % l) = l by omega, ← hw.1, cyclicRotate_length]

private lemma cyclicRotate_cancel_mod_add {l : ℕ} {w : FreeGroup α}
    (hw : w ∈ cycWordSphereFinset α l) (d : ℕ) :
    cyclicRotate (cyclicRotate w (l - d % l)) d = w := by
  rw [mem_cycWordSphereFinset_iff] at hw
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have hw1 : w = 1 := toWord_eq_nil_iff.mp (List.length_eq_zero_iff.mp hw.1)
    subst hw1
    simp
  · have hrot_len : (cyclicRotate w (l - d % l)).toWord.length = l :=
      hw.1 ▸ hw.2.length_toWord_cyclicRotate (l - d % l)
    rw [← cyclicRotate_mod (cyclicRotate w (l - d % l)) d, hrot_len,
      hw.2.cyclicRotate_cyclicRotate]
    have hlt : d % l < l := Nat.mod_lt d hl
    rw [show (l - d % l) + d % l = l by omega, ← hw.1, cyclicRotate_length]

/-- Left cyclic rotation by `d` letters defines a bijection on `cycWordSphereFinset α l`. -/
def cyclicRotateEquiv (l d : ℕ) : cycWordSphereFinset α l ≃ cycWordSphereFinset α l where
  toFun w := ⟨cyclicRotate w.1 d, cyclicRotate_mem_cycWordSphereFinset α w.2 d⟩
  invFun w := ⟨cyclicRotate w.1 (l - d % l), cyclicRotate_mem_cycWordSphereFinset α w.2 (l - d % l)⟩
  left_inv w := Subtype.ext (cyclicRotate_cancel_add_mod α w.2 d)
  right_inv w := Subtype.ext (cyclicRotate_cancel_mod_add α w.2 d)

/-- Forward evaluation of `PaperLib.FreeGroup.cyclicRotateEquiv`. -/
@[simp]
theorem cyclicRotateEquiv_apply (l d : ℕ) (w : cycWordSphereFinset α l) :
    (cyclicRotateEquiv α l d w : FreeGroup α) = cyclicRotate (w : FreeGroup α) d := by
  rfl

/-- Inverse evaluation of `PaperLib.FreeGroup.cyclicRotateEquiv`. -/
@[simp]
theorem cyclicRotateEquiv_symm_apply (l d : ℕ) (w : cycWordSphereFinset α l) :
    ((cyclicRotateEquiv α l d).symm w : FreeGroup α) =
      cyclicRotate (w : FreeGroup α) (l - d % l) := by
  rfl

/-- Rotating by `0` gives the identity equivalence on `cycWordSphereFinset α l`. -/
@[simp]
theorem cyclicRotateEquiv_zero (l : ℕ) : cyclicRotateEquiv α l 0 = Equiv.refl _ := by
  ext w
  simp

/-- At length `0`, every cyclic rotation is the identity equivalence on
`cycWordSphereFinset α 0`. -/
@[simp]
theorem cyclicRotateEquiv_zero_length (d : ℕ) : cyclicRotateEquiv α 0 d = Equiv.refl _ := by
  ext w
  have hw := (mem_cycWordSphereFinset_iff α).mp w.2
  have hw1 : (w : FreeGroup α) = 1 := toWord_eq_nil_iff.mp (List.length_eq_zero_iff.mp hw.1)
  simp [hw1]

/-- Composition of cyclic-rotation equivalences adds the rotation shifts. -/
theorem cyclicRotateEquiv_trans (l d₁ d₂ : ℕ) :
    (cyclicRotateEquiv α l d₁).trans (cyclicRotateEquiv α l d₂) =
      cyclicRotateEquiv α l (d₁ + d₂) := by
  ext w
  have hw := (mem_cycWordSphereFinset_iff α).mp w.2
  simp [hw.2.cyclicRotate_cyclicRotate]

/-- `cyclicRotateEquiv α l d` depends only on `d % l`. -/
theorem cyclicRotateEquiv_mod (l d : ℕ) :
    cyclicRotateEquiv α l (d % l) = cyclicRotateEquiv α l d := by
  ext w
  have hw := (mem_cycWordSphereFinset_iff α).mp w.2
  simp [← hw.1, cyclicRotate_mod]

/-- Rotating by the sphere length `l` gives the identity equivalence on
`cycWordSphereFinset α l`. -/
@[simp]
theorem cyclicRotateEquiv_length (l : ℕ) : cyclicRotateEquiv α l l = Equiv.refl _ := by
  ext w
  have hw := (mem_cycWordSphereFinset_iff α).mp w.2
  simp [← hw.1]

end CyclicRotateEquiv

section RankTwoExamples

private lemma card_wordSphereStartEndFinset_fin2_succ {m : ℕ} (hm : 1 ≤ m)
    (t s : Fin 2 × Bool) :
    (wordSphereStartEndFinset (Fin 2) (m + 1) t s).card =
      3 ^ (m - 1) - (wordSphereStartEndFinset (Fin 2) m t (s.1, !s.2)).card := by
  have hrec := card_wordSphereStartEndFinset_succ (Fin 2) (by decide) hm t s
  have hpow : (2 * (Fintype.card (Fin 2) : ℤ) - 1) ^ (m - 1) = ((3 ^ (m - 1) : ℕ) : ℤ) := by
    simp only [Fintype.card_fin]
    norm_num
  omega

/-- Concrete example on `FreeGroup (Fin 2)` at `m = 1`: there is `1` reduced word of length `1`
starting and ending with `(0, true)`. -/
theorem card_wordSphereStartEndFinset_fin2_one_self :
    (wordSphereStartEndFinset (Fin 2) 1 ((0 : Fin 2), true) ((0 : Fin 2), true)).card = 1 := by
  rw [card_wordSphereStartEndFinset_one]
  simp

/-- Concrete example on `FreeGroup (Fin 2)` at `m = 2`: there are `0` reduced words of length `2`
starting with `(0, true)` and ending with `(0, false)`. -/
theorem card_wordSphereStartEndFinset_fin2_two_inv :
    (wordSphereStartEndFinset (Fin 2) 2 ((0 : Fin 2), true) ((0 : Fin 2), false)).card = 0 := by
  rw [card_wordSphereStartEndFinset_two]
  simp

/-- Sharpness of `card_wordSphereStartEndFinset_sub_bound` on `FreeGroup (Fin 2)` at `m = 2`:
the discrepancy from `(2 * 2 - 1) ^ 1 / (2 * 2) = 3 / 4` equals `1 - 1 / 4 = 3 / 4`. -/
theorem abs_card_wordSphereStartEndFinset_fin2_two_inv :
    |((wordSphereStartEndFinset (Fin 2) 2 ((0 : Fin 2), true) ((0 : Fin 2), false)).card : ℝ) -
        (2 * (Fintype.card (Fin 2) : ℝ) - 1) ^ (2 - 1) / (2 * (Fintype.card (Fin 2) : ℝ))| =
      3 / 4 := by
  rw [card_wordSphereStartEndFinset_fin2_two_inv]
  simp only [Nat.cast_zero, Fintype.card_fin, Nat.cast_ofNat]
  rw [show (0 : ℝ) - (2 * 2 - 1) ^ (2 - 1) / (2 * 2) = -(3 / 4) by ring, abs_neg,
    abs_of_nonneg (div_nonneg (by norm_num) (by norm_num))]

/-- Concrete example on `FreeGroup (Fin 2)` at `m = 3`: there are `3` reduced words of length `3`
starting and ending with `(0, true)`. -/
theorem card_wordSphereStartEndFinset_fin2_three_self :
    (wordSphereStartEndFinset (Fin 2) 3 ((0 : Fin 2), true) ((0 : Fin 2), true)).card = 3 := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, card_wordSphereStartEndFinset_fin2_succ (by omega)]
  simp [card_wordSphereStartEndFinset_fin2_two_inv]

/-- Concrete example on `FreeGroup (Fin 2)` at `l = 4`: the prefix `of 0 * of 1` extends to
`7` cyclically reduced words of length `4`. -/
theorem card_cycWordSpherePrefixFinset_fin2_four :
    (cycWordSpherePrefixFinset (Fin 2) 4 (of (0 : Fin 2) * of (1 : Fin 2))).card = 7 := by
  let w₀ : FreeGroup (Fin 2) := of (0 : Fin 2) * of (1 : Fin 2)
  have hw₀_word : w₀.toWord = [((0 : Fin 2), true), ((1 : Fin 2), true)] := by decide
  have hlen : 2 ≤ w₀.toWord.length := by simp [hw₀_word]
  have hlt : w₀.toWord.length < 4 := by simp [hw₀_word]
  have hs : w₀.toWord.head? = some ((0 : Fin 2), true) := by simp [hw₀_word]
  have ht : w₀.toWord.getLast? = some ((1 : Fin 2), true) := by simp [hw₀_word]
  rw [card_cycWordSpherePrefixFinset_eq_startEnd (Fin 2) hlen hlt hs ht]
  rw [show 4 - w₀.toWord.length + 2 = 4 by simp [hw₀_word]]
  have h2 : (wordSphereStartEndFinset (Fin 2) 2
      ((1 : Fin 2), true) ((0 : Fin 2), true)).card = 1 := by
    rw [card_wordSphereStartEndFinset_two]
    simp [Prod.ext_iff]
  have h3 : (wordSphereStartEndFinset (Fin 2) 3
      ((1 : Fin 2), true) ((0 : Fin 2), false)).card = 2 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, card_wordSphereStartEndFinset_fin2_succ (by omega)]
    simp [h2]
  rw [show (4 : ℕ) = 3 + 1 by rfl, card_wordSphereStartEndFinset_fin2_succ (by omega)]
  simp [h3]

/-- Concrete cyclic-rotation example on `FreeGroup (Fin 2)` at `l = 4`: shifting the commutator
`⁅of 0, of 1⁆` by `1` produces `of 1 * (of 0)⁻¹ * (of 1)⁻¹ * of 0`. -/
theorem cyclicRotateEquiv_fin2_commutator :
    let w : FreeGroup (Fin 2) := ⁅of (0 : Fin 2), of (1 : Fin 2)⁆
    have hw : w ∈ cycWordSphereFinset (Fin 2) 4 := by
      have hword : w.toWord = [((0 : Fin 2), true), ((1 : Fin 2), true),
          ((0 : Fin 2), false), ((1 : Fin 2), false)] := by decide
      rw [mem_cycWordSphereFinset_iff]
      refine ⟨by simp [hword], ?_⟩
      rw [hword, show [((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false),
          ((1 : Fin 2), false)] =
        ((0 : Fin 2), true) :: [((1 : Fin 2), true), ((0 : Fin 2), false)] ++
          [((1 : Fin 2), false)] by rfl, isCyclicallyReduced_cons_append_iff]
      refine ⟨?_, by simp⟩
      simp only [List.cons_append, FreeGroup.IsReduced, List.isChain_cons_cons]
      decide
    (cyclicRotateEquiv (Fin 2) 4 1 ⟨w, hw⟩ : FreeGroup (Fin 2)) =
      of (1 : Fin 2) * (of (0 : Fin 2))⁻¹ * (of (1 : Fin 2))⁻¹ * of (0 : Fin 2) := by
  intro w hw
  rw [cyclicRotateEquiv_apply]
  decide

end RankTwoExamples

end PaperLib.FreeGroup
