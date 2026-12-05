/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Topology.Instances.CantorSpace
public import Mathlib.Order.PiLex

/-!
# Foundations of Real $q$-Expansions

Foundational symbolic, lexicographic, analytic, and ultrametric infrastructure for real
$q$-expansions over $\{0, \dots, m\}$: word/sequence reflection, lexicographic comparison,
tail-support classes (`IsInfiniteSeq`, `IsFiniteSeq`, `IsDoublyInfinite`), the evaluation map
`qEval`, joint continuity, greedy surjectivity onto `qInterval`, prefix ultrametric `qDist`, and
concrete `m = 2` separation witnesses.

## Main declarations

* Reflection & word ops: `wordReflect`, `qReflect`, `wordInc`, `wordDec`, `toLex_qReflect_lt_iff`,
  `toLex_prependWord_lt_prependWord_iff`, `wordReflect_wordInc`, `wordInc_wordDec`,
  `toLex_prependWord_lt_wordInc`, `toLex_wordDec_prependWord_lt`.
* Sequences: `IsInfiniteSeq`, `IsFiniteSeq`, `IsDoublyInfinite`,
  `not_isInfiniteSeq_iff_isFiniteSeq`, `isInfiniteSeq_shift_iff`, `isInfiniteSeq_prependWord_iff`,
  `isDoublyInfinite_qReflect_iff`.
* Evaluation & ultrametric: `qInterval`, `qEval`, `summable_qEval`, `qEval_mem_qInterval`,
  `qEval_eq_zero_iff`, `qEval_eq_upper_iff`, `qEval_qReflect`, `qEval_eq_head_add_shift`,
  `qEval_prependWord`, `qEval_periodic`, `qEval_lt_of_le_of_lt`, `qEval_tail_bound`,
  `continuousOn_qEval_prod`, `exists_qEval_eq`, `qDist`, `qDist_ultrametric`, `tendsto_iff_qDist`.
-/

public section

open scoped BigOperators
open Filter Set Function Topology

namespace NumberTheory.QExpansion

/-! ### Word reflection, sequence reflection, and lexicographic order -/

section ReflectionAndLex

variable {m : ℕ}

/-- Reflects a finite digit word `w : List (Fin (m + 1))` letterwise via `Fin.rev`. -/
@[expose] def wordReflect (w : List (Fin (m + 1))) : List (Fin (m + 1)) := w.map Fin.rev

theorem wordReflect_def (w : List (Fin (m + 1))) : wordReflect w = w.map Fin.rev := rfl

@[simp, grind =] theorem wordReflect_length (w : List (Fin (m + 1))) :
    (wordReflect w).length = w.length := List.length_map _

@[simp, grind =] theorem wordReflect_wordReflect (w : List (Fin (m + 1))) :
    wordReflect (wordReflect w) = w := by simp [wordReflect, List.map_map, Function.comp_def]

theorem wordReflect_involutive : Function.Involutive (@wordReflect m) := wordReflect_wordReflect

@[simp, grind =] theorem wordReflect_append (v w : List (Fin (m + 1))) :
    wordReflect (v ++ w) = wordReflect v ++ wordReflect w := List.map_append

@[simp, grind =] theorem wordReflect_cons (a : Fin (m + 1)) (w : List (Fin (m + 1))) :
    wordReflect (a :: w) = a.rev :: wordReflect w := rfl

@[simp, grind =] theorem wordReflect_nil : wordReflect ([] : List (Fin (m + 1))) = [] := rfl

theorem wordReflect_getElem (w : List (Fin (m + 1))) {i : ℕ} (hi : i < (wordReflect w).length) :
    (wordReflect w)[i] = (w[i]'(wordReflect_length w ▸ hi)).rev := by simp [wordReflect]

/-- Digitwise reflection `c i ↦ (c i).rev` on `ℕ → Fin (m + 1)`. -/
@[expose] def qReflect (c : ℕ → Fin (m + 1)) : ℕ → Fin (m + 1) := fun i ↦ (c i).rev

theorem qReflect_def (c : ℕ → Fin (m + 1)) : qReflect c = fun i ↦ (c i).rev := rfl

@[simp, grind =] theorem qReflect_apply (c : ℕ → Fin (m + 1)) (i : ℕ) :
    qReflect c i = (c i).rev := rfl

@[simp, grind =] theorem qReflect_qReflect (c : ℕ → Fin (m + 1)) :
    qReflect (qReflect c) = c := by ext i; simp

theorem qReflect_involutive : Function.Involutive (@qReflect m) := qReflect_qReflect

theorem qReflect_injective : Function.Injective (@qReflect m) := qReflect_involutive.injective

@[simp] theorem qReflect_inj {a b : ℕ → Fin (m + 1)} : qReflect a = qReflect b ↔ a = b :=
  qReflect_injective.eq_iff

@[simp] theorem qReflect_const_zero :
    qReflect (fun _ : ℕ ↦ (0 : Fin (m + 1))) = fun _ ↦ Fin.last m := by ext i; simp

@[simp] theorem qReflect_const_last :
    qReflect (fun _ : ℕ ↦ Fin.last m) = fun _ ↦ (0 : Fin (m + 1)) := by ext i; simp

theorem qReflect_shift (c : ℕ → Fin (m + 1)) :
    qReflect (PiNat.shift c) = PiNat.shift (qReflect c) := by ext i; simp [PiNat.shift_apply]

theorem qReflect_prependWord (w : List (Fin (m + 1))) (c : ℕ → Fin (m + 1)) :
    qReflect (PiNat.prependWord w c) = PiNat.prependWord (wordReflect w) (qReflect c) := by
  ext i; rcases lt_or_ge i w.length with hi | hi
  · rw [qReflect_apply, PiNat.prependWord_apply_of_lt hi,
      PiNat.prependWord_apply_of_lt (by simpa using hi), wordReflect_getElem]
  · rw [qReflect_apply, PiNat.prependWord_apply_of_le hi,
      PiNat.prependWord_apply_of_le (by simpa using hi), wordReflect_length, qReflect_apply]

private lemma toLex_lt_iff {a b : ℕ → Fin (m + 1)} :
    toLex a < toLex b ↔ ∃ k : ℕ, (∀ i < k, a i = b i) ∧ a k < b k := Iff.rfl

theorem toLex_lt_of_eq_lt {a b : ℕ → Fin (m + 1)} {k : ℕ}
    (heq : ∀ i < k, a i = b i) (hlt : a k < b k) : toLex a < toLex b := ⟨k, heq, hlt⟩

/-- `qReflect` reverses strict lexicographic order on `ℕ → Fin (m + 1)`. -/
theorem toLex_qReflect_lt_iff {a b : ℕ → Fin (m + 1)} :
    toLex (qReflect a) < toLex (qReflect b) ↔ toLex b < toLex a := by
  simp only [toLex_lt_iff, qReflect_apply, Fin.rev_inj, Fin.rev_lt_rev]
  exact ⟨fun ⟨k, h, hlt⟩ ↦ ⟨k, fun i hi ↦ (h i hi).symm, hlt⟩,
    fun ⟨k, h, hlt⟩ ↦ ⟨k, fun i hi ↦ (h i hi).symm, hlt⟩⟩

theorem toLex_qReflect_le_iff {a b : ℕ → Fin (m + 1)} :
    toLex (qReflect a) ≤ toLex (qReflect b) ↔ toLex b ≤ toLex a :=
  (not_lt.symm.trans (not_congr toLex_qReflect_lt_iff)).trans not_lt

/-- Prepending a common word `w` preserves and reflects strict lexicographic order. -/
@[simp, grind =] theorem toLex_prependWord_lt_prependWord_iff (w : List (Fin (m + 1)))
    {a b : ℕ → Fin (m + 1)} :
    toLex (PiNat.prependWord w a) < toLex (PiNat.prependWord w b) ↔ toLex a < toLex b := by
  simp only [toLex_lt_iff]; constructor
  · rintro ⟨k, heq, hlt⟩; rcases lt_or_ge k w.length with hk | hk
    · rw [PiNat.prependWord_apply_of_lt hk, PiNat.prependWord_apply_of_lt hk] at hlt
      exact absurd hlt (lt_irrefl _)
    · refine ⟨k - w.length, fun i hi ↦ by
        simpa [PiNat.prependWord_apply_length_add] using heq (w.length + i) (by omega), ?_⟩
      rwa [PiNat.prependWord_apply_of_le hk, PiNat.prependWord_apply_of_le hk] at hlt
  · rintro ⟨k, heq, hlt⟩
    refine ⟨w.length + k, fun i hi ↦ ?_, by simpa [PiNat.prependWord_apply_length_add] using hlt⟩
    rcases lt_or_ge i w.length with hi' | hi'
    · rw [PiNat.prependWord_apply_of_lt hi', PiNat.prependWord_apply_of_lt hi']
    · rw [PiNat.prependWord_apply_of_le hi', PiNat.prependWord_apply_of_le hi']
      exact heq (i - w.length) (by omega)

@[simp, grind =] theorem toLex_prependWord_le_prependWord_iff (w : List (Fin (m + 1)))
    {a b : ℕ → Fin (m + 1)} :
    toLex (PiNat.prependWord w a) ≤ toLex (PiNat.prependWord w b) ↔ toLex a ≤ toLex b :=
  (not_lt.symm.trans (not_congr (toLex_prependWord_lt_prependWord_iff w))).trans not_lt

theorem toLex_lt_of_lt_on_prefix {a b : ℕ → Fin (m + 1)} {k : ℕ}
    (h : toLex (fun i : Fin k ↦ a i) < toLex (fun i : Fin k ↦ b i)) : toLex a < toLex b :=
  let ⟨i, heq, hlt⟩ := h; toLex_lt_of_eq_lt (fun j hj ↦ heq ⟨j, hj.trans i.isLt⟩ hj) hlt

theorem toLex_lt_of_firstDiff_lt {a b c d : ℕ → Fin (m + 1)} {k : ℕ}
    (ha : ∀ i < k, a i = c i) (hb : ∀ i < k, b i = d i)
    (hdiff : PiNat.firstDiff c d < k) (hlt : toLex c < toLex d) : toLex a < toLex b := by
  have hne : c ≠ d := fun hcd ↦ by subst hcd; exact lt_irrefl _ hlt
  have hcd_lt : c (PiNat.firstDiff c d) < d (PiNat.firstDiff c d) := by
    by_contra! hge; rw [toLex_lt_iff] at hlt; obtain ⟨j, hj, hj_lt⟩ := hlt
    rcases lt_trichotomy j (PiNat.firstDiff c d) with hj' | rfl | hj'
    · rw [PiNat.apply_eq_of_lt_firstDiff hj'] at hj_lt; exact hj_lt.false
    · exact (lt_of_lt_of_le hj_lt hge).false
    · exact PiNat.apply_firstDiff_ne hne (hj _ hj')
  exact toLex_lt_of_eq_lt (k := PiNat.firstDiff c d) (fun i hi ↦ by
    rw [ha i (hi.trans hdiff), hb i (hi.trans hdiff)]; exact PiNat.apply_eq_of_lt_firstDiff hi)
    (by rwa [ha _ hdiff, hb _ hdiff])

/-- Increments the final digit of a nonempty word `w` by `1` when `< Fin.last m`, else `w`. -/
@[expose] def wordInc (w : List (Fin (m + 1))) : List (Fin (m + 1)) :=
  if hw : w = [] then []
  else if w.getLast hw < Fin.last m then w.dropLast ++ [w.getLast hw + 1] else w

theorem wordInc_def (w : List (Fin (m + 1))) : wordInc w = if hw : w = [] then []
    else if w.getLast hw < Fin.last m then w.dropLast ++ [w.getLast hw + 1] else w := rfl

@[simp, grind =] theorem wordInc_nil : wordInc ([] : List (Fin (m + 1))) = [] := rfl

@[simp, grind =] theorem wordInc_length (w : List (Fin (m + 1))) :
    (wordInc w).length = w.length := by
  rw [wordInc_def]; split_ifs with hw
  · simp [hw]
  · have := List.length_pos_of_ne_nil hw; simp [List.length_dropLast]; omega
  · rfl

@[simp] theorem wordInc_append_singleton (w : List (Fin (m + 1))) (a : Fin (m + 1)) :
    wordInc (w ++ [a]) = if a < Fin.last m then w ++ [a + 1] else w ++ [a] := by
  rw [wordInc_def, dite_eq_right (List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil a []))]
  simp

theorem wordInc_ne_nil {w : List (Fin (m + 1))} (hw : w ≠ []) : wordInc w ≠ [] := fun h0 ↦
  hw (List.length_eq_zero_iff.mp (by simpa [wordInc_length] using congrArg List.length h0))

/-- Decrements the final digit of a nonempty word `w` by `1` when `0 < w.getLast`, else `w`. -/
@[expose] def wordDec (w : List (Fin (m + 1))) : List (Fin (m + 1)) :=
  if hw : w = [] then []
  else if 0 < w.getLast hw then w.dropLast ++ [w.getLast hw - 1] else w

theorem wordDec_def (w : List (Fin (m + 1))) : wordDec w = if hw : w = [] then []
    else if 0 < w.getLast hw then w.dropLast ++ [w.getLast hw - 1] else w := rfl

@[simp, grind =] theorem wordDec_nil : wordDec ([] : List (Fin (m + 1))) = [] := rfl

@[simp, grind =] theorem wordDec_length (w : List (Fin (m + 1))) :
    (wordDec w).length = w.length := by
  rw [wordDec_def]; split_ifs with hw
  · simp [hw]
  · have := List.length_pos_of_ne_nil hw; simp [List.length_dropLast]; omega
  · rfl

@[simp] theorem wordDec_append_singleton (w : List (Fin (m + 1))) (a : Fin (m + 1)) :
    wordDec (w ++ [a]) = if 0 < a then w ++ [a - 1] else w ++ [a] := by
  rw [wordDec_def, dite_eq_right (List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil a []))]
  simp

theorem wordDec_ne_nil {w : List (Fin (m + 1))} (hw : w ≠ []) : wordDec w ≠ [] := fun h0 ↦
  hw (List.length_eq_zero_iff.mp (by simpa [wordDec_length] using congrArg List.length h0))

private lemma fin_val_add_one {a : Fin (m + 1)} (h : a < Fin.last m) :
    ((a + 1 : Fin (m + 1)) : ℕ) = (a : ℕ) + 1 := by
  have ha : (a : ℕ) < m := by rw [Fin.lt_def, Fin.val_last] at h; exact h
  have h1 : ((1 : Fin (m + 1)) : ℕ) = 1 := by simp; omega
  rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]

private lemma fin_val_sub_one {a : Fin (m + 1)} (h : 0 < a) :
    ((a - 1 : Fin (m + 1)) : ℕ) = (a : ℕ) - 1 := by
  have ha : 0 < (a : ℕ) := by rw [Fin.lt_def] at h; exact h
  have h1 : ((1 : Fin (m + 1)) : ℕ) = 1 := by simp; have := a.isLt; omega
  rw [Fin.coe_sub_iff_le.mpr (by rw [Fin.le_def, h1]; omega), h1]

private lemma fin_rev_add_one {a : Fin (m + 1)} (h : a < Fin.last m) :
    (a + 1).rev = a.rev - 1 := by
  have hrev : 0 < a.rev := by rw [← Fin.rev_last m, Fin.rev_lt_rev]; exact h
  ext; rw [Fin.val_rev, fin_val_add_one h, fin_val_sub_one hrev, Fin.val_rev]; have := a.isLt; omega

private lemma list_eq_append_singleton {α : Type*} {w : List α} (hw : w ≠ []) :
    ∃ u a, w = u ++ [a] := by
  obtain ⟨u, a, hwa⟩ := (List.eq_nil_or_concat w).resolve_left hw
  exact ⟨u, a, by rwa [List.concat_eq_append] at hwa⟩

theorem wordInc_getElem_of_lt {w : List (Fin (m + 1))} {i : ℕ} (hi : i + 1 < w.length) :
    (wordInc w)[i]'(by rw [wordInc_length]; omega) = w[i] := by
  have hw : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨u, a, rfl⟩ := list_eq_append_singleton hw
  simp only [List.length_append, List.length_singleton] at hi
  simp only [wordInc_append_singleton]; split_ifs <;>
    simp [List.getElem_append_left (by omega : i < u.length)]

theorem wordInc_getLast {w : List (Fin (m + 1))} (hw : w ≠ []) (h : w.getLast hw < Fin.last m) :
    (wordInc w).getLast (wordInc_ne_nil hw) = w.getLast hw + 1 := by
  obtain ⟨u, a, rfl⟩ := list_eq_append_singleton hw
  simp only [List.getLast_append_singleton] at h ⊢; simp [wordInc_append_singleton, h]

theorem wordInc_getLast_val {w : List (Fin (m + 1))} (hw : w ≠ [])
    (h : w.getLast hw < Fin.last m) :
    ((wordInc w).getLast (wordInc_ne_nil hw) : ℕ) = (w.getLast hw : ℕ) + 1 := by
  rw [wordInc_getLast hw h, fin_val_add_one h]

theorem wordDec_getElem_of_lt {w : List (Fin (m + 1))} {i : ℕ} (hi : i + 1 < w.length) :
    (wordDec w)[i]'(by rw [wordDec_length]; omega) = w[i] := by
  have hw : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨u, a, rfl⟩ := list_eq_append_singleton hw
  simp only [List.length_append, List.length_singleton] at hi
  simp only [wordDec_append_singleton]; split_ifs <;>
    simp [List.getElem_append_left (by omega : i < u.length)]

theorem wordDec_getLast {w : List (Fin (m + 1))} (hw : w ≠ []) (h : 0 < w.getLast hw) :
    (wordDec w).getLast (wordDec_ne_nil hw) = w.getLast hw - 1 := by
  obtain ⟨u, a, rfl⟩ := list_eq_append_singleton hw
  simp only [List.getLast_append_singleton] at h ⊢; simp [wordDec_append_singleton, h]

theorem wordDec_getLast_val {w : List (Fin (m + 1))} (hw : w ≠ []) (h : 0 < w.getLast hw) :
    ((wordDec w).getLast (wordDec_ne_nil hw) : ℕ) = (w.getLast hw : ℕ) - 1 := by
  rw [wordDec_getLast hw h, fin_val_sub_one h]

/-- `wordReflect` intertwines `wordInc` with `wordDec`. -/
theorem wordReflect_wordInc (w : List (Fin (m + 1))) :
    wordReflect (wordInc w) = wordDec (wordReflect w) := by
  rcases List.eq_nil_or_concat w with rfl | ⟨u, a, hwa⟩
  · simp
  · rw [List.concat_eq_append] at hwa; subst hwa
    simp only [wordInc_append_singleton, wordReflect_append, wordReflect_cons, wordReflect_nil,
      wordDec_append_singleton]
    have hlt : a < Fin.last m ↔ 0 < a.rev := by rw [← Fin.rev_last m, Fin.rev_lt_rev]
    split_ifs with h1 h2 h2
    · simp [fin_rev_add_one h1]
    · exact absurd (hlt.mp h1) h2
    · exact absurd (hlt.mpr h2) h1
    · simp [wordReflect]

theorem wordReflect_wordDec (w : List (Fin (m + 1))) :
    wordReflect (wordDec w) = wordInc (wordReflect w) := by
  simpa using (congrArg wordReflect (wordReflect_wordInc (wordReflect w))).symm

/-- Incrementing after decrementing recovers `w` when its last digit is positive. -/
theorem wordInc_wordDec {w : List (Fin (m + 1))} (hw : w ≠ []) (h : 0 < w.getLast hw) :
    wordInc (wordDec w) = w := by
  obtain ⟨u, a, rfl⟩ := list_eq_append_singleton hw; simp only [List.getLast_append_singleton] at h
  have hlt : a - 1 < Fin.last m := by
    rw [Fin.lt_def, Fin.val_last, fin_val_sub_one h]; have := a.isLt; omega
  simp [h, hlt]

/-- Decrementing after incrementing recovers `w` when its last digit is below `Fin.last m`. -/
theorem wordDec_wordInc {w : List (Fin (m + 1))} (hw : w ≠ []) (h : w.getLast hw < Fin.last m) :
    wordDec (wordInc w) = w := by
  obtain ⟨u, a, rfl⟩ := list_eq_append_singleton hw; simp only [List.getLast_append_singleton] at h
  have hpos : 0 < a + 1 := by rw [Fin.lt_def, fin_val_add_one h]; simp
  simp [h, hpos]

/-- Any sequence starting with `w` is `<` any sequence starting with `wordInc w` when `w` is
nonempty with final digit `< Fin.last m`. -/
theorem toLex_prependWord_lt_wordInc {w : List (Fin (m + 1))} (hw : w ≠ [])
    (h : w.getLast hw < Fin.last m) (a b : ℕ → Fin (m + 1)) :
    toLex (PiNat.prependWord w a) < toLex (PiNat.prependWord (wordInc w) b) := by
  obtain ⟨u, d, rfl⟩ := list_eq_append_singleton hw; simp only [List.getLast_append_singleton] at h
  rw [wordInc_append_singleton, ite_eq_left h]
  have hu1 : u.length < (u ++ [d]).length := by simp
  have hu2 : u.length < (u ++ [d + 1]).length := by simp
  refine toLex_lt_of_eq_lt (k := u.length) (fun i hi ↦ ?_) (by
    rw [PiNat.prependWord_apply_of_lt hu1, PiNat.prependWord_apply_of_lt hu2,
      List.getElem_append_right le_rfl, List.getElem_append_right le_rfl]
    simp only [Nat.sub_self, List.getElem_singleton]; rw [Fin.lt_def, fin_val_add_one h]; omega)
  rw [PiNat.prependWord_apply_of_lt (by simp; omega),
    PiNat.prependWord_apply_of_lt (by simp; omega),
    List.getElem_append_left hi, List.getElem_append_left hi]

/-- Any sequence starting with `wordDec w` is `<` any sequence starting with `w` when `w` is
nonempty with positive final digit. -/
theorem toLex_wordDec_prependWord_lt {w : List (Fin (m + 1))} (hw : w ≠ [])
    (h : 0 < w.getLast hw) (a b : ℕ → Fin (m + 1)) :
    toLex (PiNat.prependWord (wordDec w) a) < toLex (PiNat.prependWord w b) := by
  have hw' := wordDec_ne_nil hw
  have hlt : (wordDec w).getLast hw' < Fin.last m := by
    rw [Fin.lt_def, Fin.val_last, wordDec_getLast_val hw h]
    have := (w.getLast hw).isLt; have : 0 < (w.getLast hw : ℕ) := h; omega
  simpa [wordInc_wordDec hw h] using toLex_prependWord_lt_wordInc hw' hlt a b

end ReflectionAndLex

/-! ### Infinite, finite, and doubly-infinite digit sequences -/

section SequenceSupport

variable {m : ℕ}

/-- A sequence `c : ℕ → Fin (m + 1)` is *infinite* if it has infinitely many nonzero digits. -/
@[expose] def IsInfiniteSeq (c : ℕ → Fin (m + 1)) : Prop := ∀ N : ℕ, ∃ n ≥ N, c n ≠ 0

theorem isInfiniteSeq_def (c : ℕ → Fin (m + 1)) :
    IsInfiniteSeq c = ∀ N : ℕ, ∃ n ≥ N, c n ≠ 0 := rfl

theorem isInfiniteSeq_iff {c : ℕ → Fin (m + 1)} :
    IsInfiniteSeq c ↔ ∀ N : ℕ, ∃ n ≥ N, c n ≠ 0 := Iff.rfl

/-- A sequence `c : ℕ → Fin (m + 1)` is *finite* if it is eventually zero. -/
@[expose] def IsFiniteSeq (c : ℕ → Fin (m + 1)) : Prop := ∃ N : ℕ, ∀ n ≥ N, c n = 0

theorem isFiniteSeq_def (c : ℕ → Fin (m + 1)) :
    IsFiniteSeq c = ∃ N : ℕ, ∀ n ≥ N, c n = 0 := rfl

theorem isFiniteSeq_iff {c : ℕ → Fin (m + 1)} :
    IsFiniteSeq c ↔ ∃ N : ℕ, ∀ n ≥ N, c n = 0 := Iff.rfl

/-- A sequence `c` is *doubly infinite* if both `c` and `qReflect c` are infinite. -/
@[expose] def IsDoublyInfinite (c : ℕ → Fin (m + 1)) : Prop :=
  IsInfiniteSeq c ∧ IsInfiniteSeq (qReflect c)

theorem isDoublyInfinite_def (c : ℕ → Fin (m + 1)) :
    IsDoublyInfinite c = (IsInfiniteSeq c ∧ IsInfiniteSeq (qReflect c)) := rfl

theorem isDoublyInfinite_iff {c : ℕ → Fin (m + 1)} :
    IsDoublyInfinite c ↔ IsInfiniteSeq c ∧ IsInfiniteSeq (qReflect c) := Iff.rfl

theorem not_isInfiniteSeq_iff_isFiniteSeq {c : ℕ → Fin (m + 1)} :
    ¬ IsInfiniteSeq c ↔ IsFiniteSeq c := by
  simp only [isInfiniteSeq_iff, isFiniteSeq_iff, not_forall, not_exists, not_and, not_not]

theorem isInfiniteSeq_shift_iff {c : ℕ → Fin (m + 1)} :
    IsInfiniteSeq (PiNat.shift c) ↔ IsInfiniteSeq c := by
  simp only [isInfiniteSeq_iff, PiNat.shift_apply]
  refine ⟨fun h N ↦ let ⟨n, _, hne⟩ := h N; ⟨n + 1, by omega, hne⟩, fun h N ↦ ?_⟩
  obtain ⟨n, _, hne⟩ := h (N + 1); exact ⟨n - 1, by omega, by rwa [show n - 1 + 1 = n by omega]⟩

theorem isFiniteSeq_shift_iff {c : ℕ → Fin (m + 1)} :
    IsFiniteSeq (PiNat.shift c) ↔ IsFiniteSeq c := by
  rw [← not_isInfiniteSeq_iff_isFiniteSeq, ← not_isInfiniteSeq_iff_isFiniteSeq,
    isInfiniteSeq_shift_iff]

theorem isDoublyInfinite_shift_iff {c : ℕ → Fin (m + 1)} :
    IsDoublyInfinite (PiNat.shift c) ↔ IsDoublyInfinite c := by
  simp only [isDoublyInfinite_iff, isInfiniteSeq_shift_iff, qReflect_shift]

theorem isInfiniteSeq_prependWord_iff (w : List (Fin (m + 1))) {c : ℕ → Fin (m + 1)} :
    IsInfiniteSeq (PiNat.prependWord w c) ↔ IsInfiniteSeq c := by
  simp only [isInfiniteSeq_iff]; constructor
  · intro h N; obtain ⟨n, _, hne⟩ := h (w.length + N)
    exact ⟨n - w.length, by omega, by rwa [PiNat.prependWord_apply_of_le (by omega)] at hne⟩
  · intro h N; obtain ⟨n, _, hne⟩ := h N
    exact ⟨w.length + n, by omega, by rwa [PiNat.prependWord_apply_length_add]⟩

theorem isFiniteSeq_prependWord_iff (w : List (Fin (m + 1))) {c : ℕ → Fin (m + 1)} :
    IsFiniteSeq (PiNat.prependWord w c) ↔ IsFiniteSeq c := by
  rw [← not_isInfiniteSeq_iff_isFiniteSeq, ← not_isInfiniteSeq_iff_isFiniteSeq,
    isInfiniteSeq_prependWord_iff]

theorem isDoublyInfinite_prependWord_iff (w : List (Fin (m + 1))) {c : ℕ → Fin (m + 1)} :
    IsDoublyInfinite (PiNat.prependWord w c) ↔ IsDoublyInfinite c := by
  simp only [isDoublyInfinite_iff, qReflect_prependWord, isInfiniteSeq_prependWord_iff]

theorem isDoublyInfinite_qReflect_iff {c : ℕ → Fin (m + 1)} :
    IsDoublyInfinite (qReflect c) ↔ IsDoublyInfinite c := by
  simp only [isDoublyInfinite_iff, qReflect_qReflect, and_comm]

theorem isInfiniteSeq_const_of_ne_zero {d : Fin (m + 1)} (hd : d ≠ 0) :
    IsInfiniteSeq (fun _ : ℕ ↦ d) := fun N ↦ ⟨N, le_rfl, hd⟩

theorem not_isInfiniteSeq_const_zero : ¬ IsInfiniteSeq (fun _ : ℕ ↦ (0 : Fin (m + 1))) :=
  fun h ↦ let ⟨_, _, hne⟩ := h 0; hne rfl

theorem isFiniteSeq_prependWord_const_zero (w : List (Fin (m + 1))) :
    IsFiniteSeq (PiNat.prependWord w fun _ ↦ 0) :=
  ⟨w.length, fun _ hn ↦ PiNat.prependWord_apply_of_le hn⟩

end SequenceSupport

/-! ### The $q$-expansion interval, evaluation series, continuity, and surjectivity -/

private lemma summable_const_div_pow {q : ℝ} (hq : 1 < q) (a : ℝ) :
    Summable (fun i : ℕ ↦ a / q ^ (i + 1)) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  refine ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq)).mul_left
    (a / q)).congr fun i ↦ ?_; rw [inv_pow]; field_simp; rw [pow_succ']; ring

private lemma tsum_const_div_pow {q : ℝ} (hq : 1 < q) (a : ℝ) :
    ∑' i : ℕ, a / q ^ (i + 1) = a / (q - 1) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq.ne'
  have hsum : (fun i : ℕ ↦ a / q ^ (i + 1)) = fun i : ℕ ↦ (a / q) * q⁻¹ ^ i := by
    ext i; rw [inv_pow]; field_simp; rw [pow_succ']; ring
  rw [hsum, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq)]
  field_simp

section QEval

/-- The closed interval `[0, m / (q - 1)]` of real $q$-expansions over `{0, ..., m}`. -/
@[expose] noncomputable def qInterval (m : ℕ) (q : ℝ) : Set ℝ := Set.Icc 0 ((m : ℝ) / (q - 1))

theorem qInterval_def (m : ℕ) (q : ℝ) : qInterval m q = Set.Icc 0 ((m : ℝ) / (q - 1)) := rfl

@[simp, grind =] theorem mem_qInterval_iff {m : ℕ} {q x : ℝ} :
    x ∈ qInterval m q ↔ 0 ≤ x ∧ x ≤ (m : ℝ) / (q - 1) := Iff.rfl

/-- Evaluation of `c : ℕ → Fin (m + 1)` in base `q`: `∑' i : ℕ, (c i : ℝ) / q ^ (i + 1)`. -/
@[expose] noncomputable def qEval (m : ℕ) (q : ℝ) (c : ℕ → Fin (m + 1)) : ℝ :=
  ∑' i : ℕ, (c i : ℝ) / q ^ (i + 1)

theorem qEval_def (m : ℕ) (q : ℝ) (c : ℕ → Fin (m + 1)) :
    qEval m q c = ∑' i : ℕ, (c i : ℝ) / q ^ (i + 1) := rfl

variable {m : ℕ}

/-- The defining series of `qEval m q c` is summable whenever `1 < q`. -/
theorem summable_qEval {q : ℝ} (hq : 1 < q) (c : ℕ → Fin (m + 1)) :
    Summable (fun i : ℕ ↦ (c i : ℝ) / q ^ (i + 1)) :=
  Summable.of_nonneg_of_le
    (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_lt_one.trans hq).le _))
    (fun i ↦ div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ (c i).isLt)
      (pow_nonneg (zero_lt_one.trans hq).le _)) (summable_const_div_pow hq (m : ℝ))

theorem hasSum_qEval {q : ℝ} (hq : 1 < q) (c : ℕ → Fin (m + 1)) :
    HasSum (fun i : ℕ ↦ (c i : ℝ) / q ^ (i + 1)) (qEval m q c) := (summable_qEval hq c).hasSum

theorem qEval_nonneg {q : ℝ} (hq : 1 < q) (c : ℕ → Fin (m + 1)) : 0 ≤ qEval m q c :=
  (hasSum_qEval hq c).nonneg fun _ ↦
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_lt_one.trans hq).le _)

theorem qEval_le {q : ℝ} (hq : 1 < q) (c : ℕ → Fin (m + 1)) : qEval m q c ≤ (m : ℝ) / (q - 1) := by
  rw [qEval_def, ← tsum_const_div_pow hq (m : ℝ)]
  exact (summable_qEval hq c).tsum_le_tsum (fun i ↦ div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.le_of_lt_succ (c i).isLt) (pow_nonneg (zero_lt_one.trans hq).le _))
    (summable_const_div_pow hq (m : ℝ))

theorem qEval_mem_qInterval {q : ℝ} (hq : 1 < q) (c : ℕ → Fin (m + 1)) :
    qEval m q c ∈ qInterval m q := ⟨qEval_nonneg hq c, qEval_le hq c⟩

@[simp] theorem qEval_const_zero (q : ℝ) : qEval m q (fun _ : ℕ ↦ (0 : Fin (m + 1))) = 0 := by
  simp [qEval_def]

theorem qEval_const_last {q : ℝ} (hq : 1 < q) :
    qEval m q (fun _ : ℕ ↦ Fin.last m) = (m : ℝ) / (q - 1) := by
  simp [qEval_def, tsum_const_div_pow hq (m : ℝ)]

/-- For `1 < q`, `qEval m q c = 0` if and only if `c` is identically `0`. -/
theorem qEval_eq_zero_iff {q : ℝ} (hq : 1 < q) {c : ℕ → Fin (m + 1)} :
    qEval m q c = 0 ↔ c = fun _ ↦ 0 := by
  refine ⟨fun hzero ↦ funext fun i ↦ ?_, fun hc ↦ hc ▸ qEval_const_zero q⟩; by_contra hne
  have hpos : 0 < (c i : ℝ) / q ^ (i + 1) :=
    div_pos (Nat.cast_pos.mpr (Fin.pos_of_ne_zero hne)) (pow_pos (zero_lt_one.trans hq) _)
  have hle : (c i : ℝ) / q ^ (i + 1) ≤ qEval m q c := (summable_qEval hq c).le_tsum i fun _ _ ↦
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_lt_one.trans hq).le _)
  linarith

/-- Reflection identity: `qEval m q (qReflect c) = m / (q - 1) - qEval m q c` for `1 < q`. -/
theorem qEval_qReflect {q : ℝ} (hq : 1 < q) (c : ℕ → Fin (m + 1)) :
    qEval m q (qReflect c) = (m : ℝ) / (q - 1) - qEval m q c := by
  have hterm : (fun i : ℕ ↦ (qReflect c i : ℝ) / q ^ (i + 1)) =
      fun i : ℕ ↦ (m : ℝ) / q ^ (i + 1) - (c i : ℝ) / q ^ (i + 1) := by
    ext i; have hsum : ((qReflect c i : ℕ) : ℝ) + (c i : ℝ) = m := by
      exact_mod_cast (by rw [qReflect_apply, Fin.val_rev]; have := (c i).isLt; omega :
        (qReflect c i : ℕ) + (c i : ℕ) = m)
    rw [show ((qReflect c i : ℕ) : ℝ) = (m : ℝ) - (c i : ℝ) by linarith, sub_div]
  rw [qEval_def, hterm, (summable_const_div_pow hq (m : ℝ)).tsum_sub (summable_qEval hq c),
    tsum_const_div_pow hq (m : ℝ), qEval_def]

/-- For `1 < q`, `qEval m q c = m / (q - 1)` if and only if `c` is identically `Fin.last m`. -/
theorem qEval_eq_upper_iff {q : ℝ} (hq : 1 < q) {c : ℕ → Fin (m + 1)} :
    qEval m q c = (m : ℝ) / (q - 1) ↔ c = fun _ ↦ Fin.last m := by
  have href : qEval m q (qReflect c) = 0 ↔ qEval m q c = (m : ℝ) / (q - 1) := by
    rw [qEval_qReflect hq c, sub_eq_zero, eq_comm]
  rw [← href, qEval_eq_zero_iff hq]
  exact ⟨fun h ↦ by simpa using congrArg qReflect h, fun h ↦ by simp [h]⟩

private lemma qEval_split_add {q : ℝ} (hq : 1 < q) (c : ℕ → Fin (m + 1)) (k : ℕ) :
    qEval m q c = (∑ i ∈ Finset.range k, (c i : ℝ) / q ^ (i + 1)) +
        qEval m q (fun i ↦ c (i + k)) / q ^ k := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  rw [qEval_def, ← Summable.sum_add_tsum_nat_add k (summable_qEval hq c)]
  congr 1; rw [qEval_def, div_eq_mul_inv, ← tsum_mul_right]
  refine tsum_congr fun i ↦ ?_; field_simp; rw [add_assoc, pow_add]; ring

/-- Head--tail shift decomposition of `qEval` for `1 < q`. -/
theorem qEval_eq_head_add_shift {q : ℝ} (hq : 1 < q) (c : ℕ → Fin (m + 1)) :
    qEval m q c = (c 0 : ℝ) / q + qEval m q (PiNat.shift c) / q := by
  have hsh : (fun i ↦ c (i + 1)) = PiNat.shift c := funext fun i ↦ (PiNat.shift_apply c i).symm
  simpa [hsh] using qEval_split_add hq c 1

/-- Word-prepend decomposition of `qEval` for `1 < q`. -/
theorem qEval_prependWord {q : ℝ} (hq : 1 < q) (w : List (Fin (m + 1))) (c : ℕ → Fin (m + 1)) :
    qEval m q (PiNat.prependWord w c) =
      (∑ i : Fin w.length, (w[i] : ℝ) / q ^ ((i : ℕ) + 1)) + qEval m q c / q ^ w.length := by
  rw [qEval_split_add hq (PiNat.prependWord w c) w.length]; congr 1
  · rw [← Fin.sum_univ_eq_sum_range
      (fun i : ℕ ↦ ((PiNat.prependWord w c i).val : ℝ) / q ^ (i + 1))]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [PiNat.prependWord_apply_of_lt i.isLt]
  · congr 2; ext i; rw [Nat.add_comm i w.length, PiNat.prependWord_apply_length_add]

/-- Closed-form evaluation of a `p`-periodic sequence (`0 < p`, `1 < q`). -/
theorem qEval_periodic {p : ℕ} (hp : 0 < p) {q : ℝ} (hq : 1 < q) {c : ℕ → Fin (m + 1)}
    (hc : Function.Periodic c p) :
    qEval m q c = (∑ i : Fin p, (c i : ℝ) * q ^ (p - 1 - (i : ℕ))) / (q ^ p - 1) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hpow : q ^ p - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hq hp.ne').ne'
  have hlin := qEval_split_add hq c p; rw [show (fun i ↦ c (i + p)) = c from funext hc] at hlin
  have hmul : (q ^ p - 1) * qEval m q c =
      (∑ i ∈ Finset.range p, (c i : ℝ) / q ^ (i + 1)) * q ^ p := by
    have h1 := congrArg (· * q ^ p) hlin; rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero p hq0)] at h1
    linarith
  rw [Finset.sum_mul, show ∑ i ∈ Finset.range p, (c i : ℝ) / q ^ (i + 1) * q ^ p =
      ∑ i : Fin p, (c i : ℝ) * q ^ (p - 1 - (i : ℕ)) from by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (c i : ℝ) * q ^ (p - 1 - i))]
    refine Finset.sum_congr rfl fun i hi ↦ ?_; have hip : i + 1 ≤ p := Finset.mem_range.mp hi
    rw [show (c i : ℝ) / q ^ (i + 1) * q ^ p = (c i : ℝ) * (q ^ p * (q ^ (i + 1))⁻¹) by ring,
      ← pow_sub₀ q hq0 hip, show p - (i + 1) = p - 1 - i by omega]] at hmul
  exact (eq_div_iff hpow).mpr (by linarith)

/-- Strict coordinatewise monotonicity of `qEval` for `1 < q`. -/
theorem qEval_lt_of_le_of_lt {q : ℝ} (hq : 1 < q) {a b : ℕ → Fin (m + 1)}
    (hle : ∀ i : ℕ, a i ≤ b i) {k : ℕ} (hlt : a k < b k) : qEval m q a < qEval m q b :=
  (summable_qEval hq a).tsum_lt_tsum (i := k) (fun i ↦ div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (hle i)) (pow_nonneg (zero_lt_one.trans hq).le _))
    (div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) (pow_pos (zero_lt_one.trans hq) _))
    (summable_qEval hq b)

/-- Tail approximation bound: if `a` and `b` agree on `< k`, then
`|qEval m q a - qEval m q b| ≤ m / (q ^ k * (q - 1))`. -/
theorem qEval_tail_bound {q : ℝ} (hq : 1 < q) {a b : ℕ → Fin (m + 1)} {k : ℕ}
    (h : ∀ i < k, a i = b i) : |qEval m q a - qEval m q b| ≤ (m : ℝ) / (q ^ k * (q - 1)) := by
  have hpref : ∑ i ∈ Finset.range k, (a i : ℝ) / q ^ (i + 1) =
      ∑ i ∈ Finset.range k, (b i : ℝ) / q ^ (i + 1) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.mp hi)]
  rw [qEval_split_add hq a k, qEval_split_add hq b k, hpref, add_sub_add_left_eq_sub, ← sub_div,
    abs_div, abs_of_pos (pow_pos (zero_lt_one.trans hq) _)]
  have hU : |qEval m q (fun i ↦ a (i + k)) - qEval m q (fun i ↦ b (i + k))| ≤ (m : ℝ) / (q - 1) :=
    abs_le.mpr ⟨by linarith [qEval_nonneg hq (fun i ↦ a (i + k)), qEval_le hq (fun i ↦ b (i + k))],
      by linarith [qEval_le hq (fun i ↦ a (i + k)), qEval_nonneg hq (fun i ↦ b (i + k))]⟩
  calc |qEval m q (fun i ↦ a (i + k)) - qEval m q (fun i ↦ b (i + k))| / q ^ k
      ≤ ((m : ℝ) / (q - 1)) / q ^ k := div_le_div_of_nonneg_right hU (by positivity)
    _ = (m : ℝ) / (q ^ k * (q - 1)) := by rw [div_div, mul_comm (q - 1)]

/-- `qEval` is jointly continuous on `(1, ∞) × (ℕ → Fin (m + 1))`. -/
theorem continuousOn_qEval_prod :
    ContinuousOn (fun p : ℝ × (ℕ → Fin (m + 1)) ↦ qEval m p.1 p.2)
      (Set.Ioi (1 : ℝ) ×ˢ Set.univ) := by
  intro p₀ hp₀; have hp1 : 1 < p₀.1 := Set.mem_Ioi.mp hp₀.1; let r : ℝ := (1 + p₀.1) / 2
  have hr1 : 1 < r := by dsimp [r]; linarith
  have hrp : r < p₀.1 := by dsimp [r]; linarith
  have hcontU : ContinuousOn (fun p : ℝ × (ℕ → Fin (m + 1)) ↦ qEval m p.1 p.2)
      (Set.Ioi r ×ˢ Set.univ) := by
    refine continuousOn_tsum (u := fun i : ℕ ↦ (m : ℝ) / r ^ (i + 1))
      (fun i ↦ ?_) (summable_const_div_pow hr1 (m : ℝ)) fun i p hp ↦ ?_
    · have hnum : Continuous (fun p : ℝ × (ℕ → Fin (m + 1)) ↦ (p.2 i : ℝ)) :=
        (continuous_of_discreteTopology (f := fun x : Fin (m + 1) ↦ (x : ℝ))).comp
          ((continuous_apply i).comp continuous_snd)
      exact ContinuousOn.div hnum.continuousOn (continuous_fst.pow (i + 1)).continuousOn
        fun p hp ↦ (pow_pos ((zero_lt_one.trans hr1).trans (Set.mem_Ioi.mp hp.1)) _).ne'
    · have hp_r : r < p.1 := Set.mem_Ioi.mp hp.1
      rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _)
        (pow_nonneg ((zero_lt_one.trans hr1).trans hp_r).le _))]
      exact div_le_div₀ (Nat.cast_nonneg _)
        (by exact_mod_cast Nat.le_of_lt_succ (p.2 i).isLt)
        (pow_pos (zero_lt_one.trans hr1) _) (pow_le_pow_left₀ (zero_lt_one.trans hr1).le hp_r.le _)
  exact (hcontU.continuousAt
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hrp, trivial⟩)).continuousWithinAt

theorem continuous_qEval {q : ℝ} (hq : 1 < q) : Continuous (qEval m q) :=
  continuousOn_qEval_prod.comp_continuous (continuous_const.prodMk continuous_id)
    fun _ ↦ ⟨hq, trivial⟩

theorem continuousOn_qEval_base (c : ℕ → Fin (m + 1)) :
    ContinuousOn (fun q : ℝ ↦ qEval m q c) (Set.Ioi 1) :=
  continuousOn_qEval_prod.comp (continuousOn_id.prodMk continuousOn_const)
    fun _ hq ↦ ⟨hq, trivial⟩

private noncomputable def greedyRemainder (m : ℕ) (q x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => let r := greedyRemainder m q x n; q * r - (min m ⌊q * r⌋₊ : ℝ)

private lemma greedyRemainder_mem {q x : ℝ} (hq1 : 1 < q) (hqm : q ≤ (m : ℝ) + 1)
    (hx : x ∈ qInterval m q) (n : ℕ) : greedyRemainder m q x n ∈ qInterval m q := by
  induction n with | zero => exact hx | succ n ih =>
    rcases ih with ⟨hr0, hr_le⟩; set r := greedyRemainder m q x n
    have hqr0 : 0 ≤ q * r := mul_nonneg (zero_lt_one.trans hq1).le hr0
    have hqsub : 0 < q - 1 := sub_pos.mpr hq1
    dsimp only [greedyRemainder]; refine ⟨?_, ?_⟩
    · linarith [min_le_right (m : ℝ) (⌊q * r⌋₊ : ℝ), Nat.floor_le hqr0]
    · rcases le_or_gt (m : ℝ) (⌊q * r⌋₊ : ℝ) with hm_le | hm_gt
      · rw [min_eq_left hm_le]
        have hstep : q * ((m : ℝ) / (q - 1)) - (m : ℝ) = (m : ℝ) / (q - 1) := by
          have hqsub_ne : q - 1 ≠ 0 := hqsub.ne'; field_simp; ring
        linarith [mul_le_mul_of_nonneg_left hr_le (zero_lt_one.trans hq1).le]
      · rw [min_eq_right hm_gt.le]
        have hone : 1 ≤ (m : ℝ) / (q - 1) := by rw [le_div_iff₀ hqsub]; linarith
        linarith [Nat.lt_floor_add_one (q * r)]

/-- For `q ∈ (1, m + 1]`, `qEval m q` maps `ℕ → Fin (m + 1)` surjectively onto `qInterval m q`. -/
theorem exists_qEval_eq {q x : ℝ} (hq : q ∈ Set.Ioc 1 ((m : ℝ) + 1)) (hx : x ∈ qInterval m q) :
    ∃ c : ℕ → Fin (m + 1), qEval m q c = x := by
  have hq1 := hq.1; have hq0 : 0 < q := zero_lt_one.trans hq1
  let c : ℕ → Fin (m + 1) := fun i ↦
    ⟨min m ⌊q * greedyRemainder m q x i⌋₊, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  refine ⟨c, ?_⟩
  have hrem : ∀ n : ℕ, greedyRemainder m q x n =
      q ^ n * (x - ∑ i ∈ Finset.range n, (c i : ℝ) / q ^ (i + 1)) := fun n ↦ by
    induction n with | zero => simp [greedyRemainder] | succ n ih =>
      have hcn : (c n : ℝ) = min (m : ℝ) (⌊q * greedyRemainder m q x n⌋₊ : ℝ) := by simp [c]
      dsimp only [greedyRemainder]; rw [← hcn, ih, Finset.sum_range_succ, pow_succ']
      have hpow_ne : q * q ^ n ≠ 0 := (mul_pos hq0 (pow_pos hq0 n)).ne'; field_simp; ring
  have hbd : ∀ n : ℕ, 0 ≤ x - ∑ i ∈ Finset.range n, (c i : ℝ) / q ^ (i + 1) ∧
      x - ∑ i ∈ Finset.range n, (c i : ℝ) / q ^ (i + 1) ≤ ((m : ℝ) / (q - 1)) * q⁻¹ ^ n := by
    intro n; have hmem := mem_qInterval_iff.mp (greedyRemainder_mem hq1 hq.2 hx n)
    have hp : 0 < q ^ n := pow_pos hq0 n
    refine ⟨nonneg_of_mul_nonneg_right ((hrem n) ▸ hmem).1 hp, ?_⟩
    calc x - ∑ i ∈ Finset.range n, (c i : ℝ) / q ^ (i + 1) = greedyRemainder m q x n / q ^ n := by
          rw [hrem n]; field_simp
      _ ≤ ((m : ℝ) / (q - 1)) / q ^ n := div_le_div_of_nonneg_right hmem.2 hp.le
      _ = ((m : ℝ) / (q - 1)) * q⁻¹ ^ n := by rw [div_eq_mul_inv, inv_pow]
  exact tendsto_nhds_unique (hasSum_qEval hq1 c).tendsto_sum_nat (by
    simpa using (tendsto_const_nhds (x := x)).sub
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (inv_lt_one_of_one_lt₀ hq1)).const_mul ((m : ℝ) / (q - 1))))
        (fun n ↦ (hbd n).1) (fun n ↦ (hbd n).2)))

end QEval

/-! ### Prefix ultrametric on digit sequences -/

section QDist

/-- The prefix ultrametric `qDist m a b` on `ℕ → Fin (m + 1)`: `0` when `a = b`, and
`(m + 1) ^ (-(PiNat.firstDiff a b + 1))` when `a ≠ b`. -/
@[expose] noncomputable def qDist (m : ℕ) (a b : ℕ → Fin (m + 1)) : ℝ :=
  @ite ℝ (a = b) (Classical.propDecidable (a = b)) 0
    (((m : ℝ) + 1) ^ (-((PiNat.firstDiff a b : ℤ) + 1)))

theorem qDist_def (m : ℕ) (a b : ℕ → Fin (m + 1)) : qDist m a b =
    @ite ℝ (a = b) (Classical.propDecidable (a = b)) 0
      (((m : ℝ) + 1) ^ (-((PiNat.firstDiff a b : ℤ) + 1))) := rfl

@[simp, grind =] theorem qDist_self (m : ℕ) (a : ℕ → Fin (m + 1)) : qDist m a a = 0 := by
  rw [qDist_def, ite_eq_left rfl]

theorem qDist_of_ne {m : ℕ} {a b : ℕ → Fin (m + 1)} (h : a ≠ b) :
    qDist m a b = ((m : ℝ) + 1) ^ (-((PiNat.firstDiff a b : ℤ) + 1)) := by
  rw [qDist_def, ite_eq_right h]

theorem qDist_nonneg (m : ℕ) (a b : ℕ → Fin (m + 1)) : 0 ≤ qDist m a b := by
  by_cases h : a = b; · subst h; simp
  · rw [qDist_of_ne h]; positivity

@[simp, grind =] theorem qDist_eq_zero {m : ℕ} {a b : ℕ → Fin (m + 1)} :
    qDist m a b = 0 ↔ a = b := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ qDist_self m a⟩; by_contra hne; rw [qDist_of_ne hne] at h0
  exact (zpow_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1) _).ne' h0

theorem qDist_comm (m : ℕ) (a b : ℕ → Fin (m + 1)) : qDist m a b = qDist m b a := by
  by_cases h : a = b; · subst h; simp
  · rw [qDist_of_ne h, qDist_of_ne (Ne.symm h), PiNat.firstDiff_comm]

/-- Strong (ultrametric) triangle inequality for `qDist`. -/
theorem qDist_ultrametric (m : ℕ) (a b c : ℕ → Fin (m + 1)) :
    qDist m a c ≤ max (qDist m a b) (qDist m b c) := by
  rcases eq_or_ne a c with rfl | hac; · simp [qDist_nonneg]
  rcases eq_or_ne a b with rfl | hab; · simp
  rcases eq_or_ne b c with rfl | hbc; · simp
  rw [qDist_of_ne hac, qDist_of_ne hab, qDist_of_ne hbc]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ m by positivity]
  rcases min_le_iff.mp (PiNat.min_firstDiff_le a b c hac) with h1 | h2
  · exact le_max_of_le_left (zpow_le_zpow_right₀ hm1 (by omega))
  · exact le_max_of_le_right (zpow_le_zpow_right₀ hm1 (by omega))

theorem qDist_triangle (m : ℕ) (a b c : ℕ → Fin (m + 1)) :
    qDist m a c ≤ qDist m a b + qDist m b c :=
  (qDist_ultrametric m a b c).trans
    (max_le_add_of_nonneg (qDist_nonneg m a b) (qDist_nonneg m b c))

theorem qDist_le_of_eq_on {m : ℕ} {a b : ℕ → Fin (m + 1)} {k : ℕ} (h : ∀ i < k, a i = b i) :
    qDist m a b ≤ ((m : ℝ) + 1) ^ (-((k : ℤ) + 1)) := by
  rcases eq_or_ne a b with rfl | hne; · simp only [qDist_self]; positivity
  rw [qDist_of_ne hne]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ m by positivity]
  exact zpow_le_zpow_right₀ hm1 (by
    have hk : k ≤ PiNat.firstDiff a b := by
      by_contra! hlt; exact PiNat.apply_firstDiff_ne hne (h _ hlt)
    omega)

theorem eq_of_qDist_lt {m : ℕ} (hm : 0 < m) {a b : ℕ → Fin (m + 1)} {k : ℕ}
    (h : qDist m a b < ((m : ℝ) + 1) ^ (-((k : ℤ) + 1))) {i : ℕ} (hi : i ≤ k) : a i = b i := by
  rcases eq_or_ne a b with rfl | hne; · rfl
  rw [qDist_of_ne hne] at h
  have hm1 : (1 : ℝ) < (m : ℝ) + 1 := by linarith [show (0 : ℝ) < m from Nat.cast_pos.mpr hm]
  exact PiNat.apply_eq_of_lt_firstDiff (by have := (zpow_lt_zpow_iff_right₀ hm1).mp h; omega)

/-- For `0 < m`, product convergence on `ℕ → Fin (m + 1)` is equivalent to `qDist m` convergence. -/
theorem tendsto_iff_qDist {m : ℕ} (hm : 0 < m) {α : Type*} {F : Filter α}
    {x : α → ℕ → Fin (m + 1)} {y : ℕ → Fin (m + 1)} :
    Tendsto x F (𝓝 y) ↔ Tendsto (fun a ↦ qDist m (x a) y) F (𝓝 0) := by
  have hm1 : (1 : ℝ) < (m : ℝ) + 1 := by linarith [show (0 : ℝ) < m from Nat.cast_pos.mpr hm]
  have hinv_lt : ((m : ℝ) + 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hm1
  constructor
  · intro hx; rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hinv_lt
    filter_upwards [(Finset.eventually_all _).mpr fun i _ ↦ by
      have hpi := (tendsto_pi_nhds.mp hx) i; rwa [nhds_discrete, tendsto_pure] at hpi] with a ha
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (qDist_nonneg m _ _)]
    have hpow_lt : ((m : ℝ) + 1) ^ (-((k : ℤ) + 1)) < ε := by
      rw [show (-((k : ℤ) + 1)) = -((k + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
        ← inv_pow, pow_succ]
      exact (mul_le_mul_of_nonneg_left hinv_lt.le (by positivity)).trans_lt (by simpa using hk)
    exact (qDist_le_of_eq_on (k := k) fun i hi ↦ ha i (Finset.mem_range.mpr hi)).trans_lt hpow_lt
  · intro hdist; rw [tendsto_pi_nhds]; intro i; rw [nhds_discrete, tendsto_pure]
    have hpos : (0 : ℝ) < ((m : ℝ) + 1) ^ (-((i : ℤ) + 1)) := zpow_pos (zero_lt_one.trans hm1) _
    filter_upwards [Metric.tendsto_nhds.mp hdist _ hpos] with a ha
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (qDist_nonneg m _ _)] at ha
    exact eq_of_qDist_lt hm ha le_rfl

end QDist

/-! ### Concrete separation witnesses -/

section Witnesses

/-- Separation witness (`m = 2`): `PiNat.prependWord [1, 2] (fun _ ↦ 0)` is finite and not
infinite. -/
theorem exists_isFiniteSeq_two : ∃ c : ℕ → Fin 3, IsFiniteSeq c ∧ ¬ IsInfiniteSeq c :=
  ⟨PiNat.prependWord [(1 : Fin 3), 2] fun _ ↦ 0, isFiniteSeq_prependWord_const_zero _, by
    rw [isInfiniteSeq_prependWord_iff]; exact not_isInfiniteSeq_const_zero⟩

/-- Separation witness (`m = 2`): `fun _ ↦ 2` is infinite yet not doubly infinite. -/
theorem exists_isInfiniteSeq_not_isDoublyInfinite_two :
    ∃ c : ℕ → Fin 3, IsInfiniteSeq c ∧ ¬ IsDoublyInfinite c :=
  ⟨fun _ : ℕ ↦ (2 : Fin 3), isInfiniteSeq_const_of_ne_zero (by decide), fun ⟨_, hrev⟩ ↦ by
    change IsInfiniteSeq (qReflect fun _ : ℕ ↦ Fin.last 2) at hrev
    rw [qReflect_const_last] at hrev; exact not_isInfiniteSeq_const_zero hrev⟩

/-- Separation witness (`m = 2`): `fun _ ↦ 1` is doubly infinite. -/
theorem exists_isDoublyInfinite_const_two : ∃ c : ℕ → Fin 3, IsDoublyInfinite c :=
  ⟨fun _ : ℕ ↦ (1 : Fin 3), isInfiniteSeq_const_of_ne_zero (by decide), by
    have hrev : qReflect (fun _ : ℕ ↦ (1 : Fin 3)) = fun _ ↦ 1 :=
      funext fun _ ↦ by rw [qReflect_apply]; decide
    rw [hrev]; exact isInfiniteSeq_const_of_ne_zero (by decide)⟩

/-- Separation witness (`m = 2`): the alternating sequence `0, 2, 0, 2, ...` is doubly infinite. -/
theorem exists_isDoublyInfinite_alternating_two :
    ∃ c : ℕ → Fin 3, IsDoublyInfinite c ∧ ∀ n : ℕ, c n = 0 ∨ c n = 2 :=
  ⟨fun n ↦ if n % 2 = 0 then 0 else 2,
    ⟨fun N ↦ ⟨2 * N + 1, by omega, by simp [Nat.add_mod]⟩,
     fun N ↦ ⟨2 * N, by omega, by simp [qReflect_apply]⟩⟩,
    fun n ↦ by by_cases hn : n % 2 = 0 <;> simp [hn]⟩

/-- Concrete evaluation witness (`m = 2`, `q = 2`): `(02)^∞` evaluates to `2 / 3`. -/
theorem qEval_periodic_alternating_two :
    qEval 2 2 (fun n : ℕ ↦ if n % 2 = 0 then (0 : Fin 3) else 2) = 2 / 3 := by
  have hper : Function.Periodic (fun n : ℕ ↦ if n % 2 = 0 then (0 : Fin 3) else 2) 2 :=
    fun n ↦ by simp
  rw [qEval_periodic (by decide) (by norm_num) hper, Fin.sum_univ_eq_sum_range
    (fun i : ℕ ↦ ((if i % 2 = 0 then (0 : Fin 3) else 2 : Fin 3).val : ℝ) * 2 ^ (1 - i))]
  norm_num [Finset.sum_range_succ]

end Witnesses

end NumberTheory.QExpansion
