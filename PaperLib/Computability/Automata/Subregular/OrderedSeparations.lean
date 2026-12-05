/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Automata.Subregular.Inclusions

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Chain
import Mathlib.Tactic.FinCases

/-!
# Ordered and Non-Counting Language Separations

This module establishes strict separations between the definite, ordered, and non-counting
(star-free) language classes over the binary alphabet `Bool`, proved unconditionally under standard
Lean axioms.

## Main results

* `PaperLib.Language.exists_nc_not_ord`: `(a⁺bb)∗a∗` over `Bool` is regular and non-counting yet
  not ordered (`NC \ ORD`).
* `PaperLib.Language.exists_ord_not_def`: `a∗` over `Bool` is ordered yet not definite
  (`ORD \ DEF`).

## References

* R. McNaughton and S. Papert, *Counter-Free Automata*, MIT Press (1971), ISBN 0-262-13076-9.
* H. J. Shyr and G. Thierrin, *Ordered automata and associated languages*, Tamkang J. Math. 5
  (1974), 9–20.
* M. Holzer and B. Truthe, *Subregular language families*, Developments in Language Theory (2015),
  LNCS 9168, Springer, doi:10.1007/978-3-319-21500-6.

## Tags

subregular languages, non-counting languages, ordered automata
-/

public section

open scoped Computability _root_.List

namespace PaperLib

namespace Language

section NCNotORD

private def ncNotOrdDFA : _root_.DFA Bool (Fin 4) where
  step q c :=
    match q, c with
    | 0, false => 1 | 0, true => 3
    | 1, false => 1 | 1, true => 2
    | 2, false => 3 | 2, true => 0
    | 3, _ => 3
  start := 0
  accept := {0, 1}

private abbrev State4Tuple := Fin 4 × Fin 4 × Fin 4 × Fin 4

private def evalTuple (w : _root_.List Bool) : State4Tuple :=
  (ncNotOrdDFA.evalFrom 0 w, ncNotOrdDFA.evalFrom 1 w,
    ncNotOrdDFA.evalFrom 2 w, ncNotOrdDFA.evalFrom 3 w)

private def applyTuple (t : State4Tuple) (q : Fin 4) : Fin 4 :=
  match q with
  | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | 3 => t.2.2.2

private def compTuple (f g : State4Tuple) : State4Tuple :=
  (applyTuple f g.1, applyTuple f g.2.1, applyTuple f g.2.2.1, applyTuple f g.2.2.2)

private lemma applyTuple_evalTuple (w : _root_.List Bool) (q : Fin 4) :
    applyTuple (evalTuple w) q = ncNotOrdDFA.evalFrom q w := by
  fin_cases q <;> rfl

private lemma evalTuple_append (u v : _root_.List Bool) :
    evalTuple (u ++ v) = compTuple (evalTuple v) (evalTuple u) := by
  simp only [compTuple, applyTuple_evalTuple]
  simp only [evalTuple, _root_.DFA.evalFrom_of_append]

private def monoidSet4 : Finset State4Tuple :=
  { (0, 1, 2, 3), (1, 1, 3, 3), (3, 2, 0, 3), (2, 2, 3, 3),
    (3, 3, 1, 3), (3, 0, 3, 3), (3, 3, 3, 3), (0, 0, 3, 3),
    (3, 3, 2, 3), (3, 1, 3, 3), (3, 3, 0, 3), (3, 2, 3, 3) }

private lemma monoidSet4_closed (t : State4Tuple) (ht : t ∈ monoidSet4) (c : Bool) :
    compTuple (evalTuple [c]) t ∈ monoidSet4 := by
  decide +revert

private lemma monoidSet4_aperiodic (t : State4Tuple) (ht : t ∈ monoidSet4) :
    compTuple t (compTuple t t) = compTuple t (compTuple t (compTuple t t)) := by
  decide +revert

private lemma evalTuple_mem_monoidSet4 (w : _root_.List Bool) : evalTuple w ∈ monoidSet4 := by
  induction w using _root_.List.reverseRecOn with
  | nil => decide
  | append_singleton w c ih =>
    rw [evalTuple_append]
    exact monoidSet4_closed _ ih c

private lemma ncNotOrdDFA_isNonCounting : IsNonCounting ncNotOrdDFA.accepts := by
  refine ⟨3, by decide, fun x y z ↦ ?_⟩
  have hy := evalTuple_mem_monoidSet4 y
  have hap := monoidSet4_aperiodic (evalTuple y) hy
  have hev : evalTuple (List.repeatWord y 3) = evalTuple (List.repeatWord y 4) := by
    have h3 : List.repeatWord y 3 = y ++ y ++ y := by
      simp [List.repeatWord_succ, _root_.List.append_assoc]
    have h4 : List.repeatWord y 4 = y ++ y ++ y ++ y := by
      simp [List.repeatWord_succ, _root_.List.append_assoc]
    rw [h3, h4, evalTuple_append, evalTuple_append, evalTuple_append, evalTuple_append,
      evalTuple_append]
    exact hap
  have hst : ncNotOrdDFA.eval (x ++ List.repeatWord y 3 ++ z) =
      ncNotOrdDFA.eval (x ++ List.repeatWord y 4 ++ z) := by
    simp only [_root_.DFA.eval, _root_.DFA.evalFrom_of_append]
    rw [← applyTuple_evalTuple (List.repeatWord y 3), hev, applyTuple_evalTuple]
  simp only [_root_.DFA.mem_accepts, hst]

private def ta4 (q : Fin 4) : Fin 4 := if q = 0 ∨ q = 1 then 1 else 3

private def tb4 (q : Fin 4) : Fin 4 :=
  match q with
  | 0 => 3 | 1 => 2 | 2 => 0 | 3 => 3

private def dedupAdj {α : Type*} [DecidableEq α] : _root_.List α → _root_.List α
  | [] => []
  | [x] => [x]
  | x :: y :: xs => if x = y then dedupAdj (y :: xs) else x :: dedupAdj (y :: xs)

private lemma head?_dedupAdj {α : Type*} [DecidableEq α] (a : α) (as : _root_.List α) :
    (dedupAdj (a :: as)).head? = some a := by
  induction as generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [dedupAdj]
    split_ifs with hab
    · subst hab; exact ih a
    · rfl

private lemma mem_dedupAdj_iff {α : Type*} [DecidableEq α] {l : _root_.List α} {a : α} :
    a ∈ dedupAdj l ↔ a ∈ l := by
  match l with
  | [] => simp [dedupAdj]
  | [x] => simp [dedupAdj]
  | x :: y :: xs =>
    simp only [dedupAdj]
    split_ifs with hxy
    · subst hxy
      simpa using mem_dedupAdj_iff (l := x :: xs) (a := a)
    · rw [_root_.List.mem_cons, _root_.List.mem_cons]
      exact ⟨fun h ↦ h.imp id mem_dedupAdj_iff.mp, fun h ↦ h.imp id mem_dedupAdj_iff.mpr⟩

private lemma isChain_ne_dedupAdj {α : Type*} [DecidableEq α] (l : _root_.List α) :
    (dedupAdj l).IsChain (· ≠ ·) := by
  match l with
  | [] => exact _root_.List.IsChain.nil
  | [x] => exact _root_.List.IsChain.singleton x
  | x :: y :: xs =>
    simp only [dedupAdj]
    split_ifs with hxy
    · exact isChain_ne_dedupAdj (y :: xs)
    · refine _root_.List.IsChain.cons (isChain_ne_dedupAdj (y :: xs)) fun z hz ↦ ?_
      rw [head?_dedupAdj] at hz
      cases Option.some.inj hz
      exact hxy

private lemma dedupAdj_cons_of_head? {α : Type*} [DecidableEq α] {l : _root_.List α} {a b : α}
    (hl : l.head? = some b) :
    dedupAdj (a :: l) = if a = b then dedupAdj l else a :: dedupAdj l := by
  rcases l with _ | ⟨c, cs⟩
  · simp at hl
  · simp only [_root_.List.head?_cons, Option.some.injEq] at hl
    subst hl
    rfl

private lemma dedupAdj_map_dedupAdj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (l : _root_.List α) : dedupAdj ((dedupAdj l).map f) = dedupAdj (l.map f) := by
  match l with
  | [] => rfl
  | [x] => rfl
  | x :: y :: xs =>
    by_cases hxy : x = y
    · subst hxy
      have hl : dedupAdj (x :: x :: xs) = dedupAdj (x :: xs) := by simp [dedupAdj]
      have hr : dedupAdj ((x :: x :: xs).map f) = dedupAdj ((x :: xs).map f) := by simp [dedupAdj]
      rw [hl, hr]
      exact dedupAdj_map_dedupAdj f (x :: xs)
    · have hl : dedupAdj (x :: y :: xs) = x :: dedupAdj (y :: xs) := by simp [dedupAdj, hxy]
      have hh1 : ((dedupAdj (y :: xs)).map f).head? = some (f y) := by
        obtain ⟨r1, hr1⟩ := _root_.List.head?_eq_some_iff.mp (head?_dedupAdj y xs)
        simp [hr1]
      have hr : (x :: y :: xs).map f = f x :: f y :: xs.map f := rfl
      have hr' : (y :: xs).map f = f y :: xs.map f := rfl
      rw [hl, _root_.List.map_cons, dedupAdj_cons_of_head? hh1, hr,
        dedupAdj_cons_of_head? (b := f y) rfl, ← hr', dedupAdj_map_dedupAdj f (y :: xs)]

private lemma sublist_dedupAdj_of_isChain {α : Type*} [DecidableEq α] {a b : _root_.List α}
    (ha : a.IsChain (· ≠ ·)) (hsub : a <+ b) : a <+ dedupAdj b := by
  induction hn : b.length using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    rcases b with _ | ⟨x, _ | ⟨y, bs⟩⟩
    · cases hsub; exact _root_.List.Sublist.slnil
    · exact hsub
    · simp only [dedupAdj]
      split_ifs with hxy
      · subst hxy
        cases hsub with
        | cons _ hsub' =>
          exact ih (x :: bs).length (by simp [← hn]) ha hsub' rfl
        | cons_cons _ hsub' =>
          cases hsub' with
          | cons _ hsub'' =>
            exact ih (x :: bs).length (by simp [← hn]) ha
              (_root_.List.Sublist.cons_cons x hsub'') rfl
          | cons_cons _ _ =>
            exact absurd rfl (_root_.List.IsChain.rel_head? ha rfl)
      · have hsub_rec : ∀ {u : _root_.List α}, u.IsChain (· ≠ ·) → u <+ y :: bs →
            u <+ dedupAdj (y :: bs) :=
          fun hu hsubu ↦ ih (y :: bs).length (by simp [← hn]) hu hsubu rfl
        cases hsub with
        | cons _ hsub' => exact _root_.List.Sublist.cons x (hsub_rec ha hsub')
        | cons_cons _ hsub' => exact _root_.List.Sublist.cons_cons x (hsub_rec ha.tail hsub')

private lemma dedupAdj_map_sublist_of_monotone_index {α β : Type*} [DecidableEq β]
    (raw : _root_.List α) (g : α → β) (h : β → β) (f : Fin raw.length → Fin raw.length)
    (hf : Monotone f) (hfg : ∀ i : Fin raw.length, h (g raw[i]) = g raw[f i]) :
    dedupAdj ((raw.map g).map h) <+ raw.map g := by
  have h1 : (raw.map g).map h = (_root_.List.finRange raw.length).map (fun i ↦ g raw[f i]) := by
    apply _root_.List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [_root_.List.getElem_map, _root_.List.getElem_finRange]
    exact hfg ⟨i, by simpa using hi1⟩
  rw [h1]
  let is := (_root_.List.finRange raw.length).map f
  have hfin_pw : (_root_.List.finRange raw.length).Pairwise (· < ·) :=
    _root_.List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by simpa using hij
  have hpair : is.Pairwise (· ≤ ·) :=
    (hfin_pw.imp fun hab ↦ hf hab.le).map f (fun _ _ h ↦ h)
  have heq_map : (_root_.List.finRange raw.length).map (fun i ↦ g raw[f i]) =
      is.map (fun j ↦ g raw[j]) := by simp [is]
  rw [heq_map]
  suffices ∀ (js : _root_.List (Fin raw.length)), js.Pairwise (· ≤ ·) →
      ∃ ks : _root_.List (Fin raw.length), ks.Pairwise (· < ·) ∧
        ks.map (fun j ↦ g raw[j]) = dedupAdj (js.map (fun j ↦ g raw[j])) by
    obtain ⟨ks, hks_lt, hks_eq⟩ := this is hpair
    rw [← hks_eq]
    have hfin : ∀ ks : _root_.List (Fin raw.length), ks.Pairwise (· < ·) →
        ks.map (fun j ↦ raw[j]) <+ raw := by
      intro ks hks
      clear h1 heq_map is hfin_pw hpair this hks_eq hks_lt
      suffices ∀ (m : ℕ) (ks : _root_.List (Fin raw.length)),
          (∀ j ∈ ks, m ≤ j.val) → ks.Pairwise (· < ·) →
          ks.map (fun j ↦ raw[j]) <+ raw.drop m by
        simpa using this 0 ks (fun _ _ ↦ Nat.zero_le _) hks
      intro m ks hm hpw
      induction ks generalizing m with
      | nil => simp
      | cons a ks ihk =>
        have ha_ge : m ≤ a.val := hm a _root_.List.mem_cons_self
        have hdrop : raw.drop m =
            (raw.drop m).take (a.val - m) ++ raw[a.val] :: raw.drop (a.val + 1) := by
          have h1 := _root_.List.take_append_drop (a.val - m) (raw.drop m)
          rw [_root_.List.drop_drop, show m + (a.val - m) = a.val from by omega] at h1
          have h2 : raw.drop a.val = raw[a.val] :: raw.drop (a.val + 1) :=
            _root_.List.drop_eq_getElem_cons a.isLt
          rw [h2] at h1
          exact h1.symm
        rw [hdrop, _root_.List.map_cons]
        refine _root_.List.sublist_append_of_sublist_right (_root_.List.Sublist.cons_cons _ ?_)
        exact ihk (a.val + 1) (fun b hb ↦ by
          have := (_root_.List.pairwise_cons.mp hpw).1 b hb
          exact Fin.lt_def.mp this) (_root_.List.pairwise_cons.mp hpw).2
    have hmap_sub := (hfin ks hks_lt).map g
    rwa [_root_.List.map_map] at hmap_sub
  intro js hpw
  induction js with
  | nil => exact ⟨[], _root_.List.Pairwise.nil, rfl⟩
  | cons a js _ =>
    rcases js with _ | ⟨b, js⟩
    · exact ⟨[a], _root_.List.pairwise_singleton _ _, rfl⟩
    · have hhead : ∀ (l : _root_.List (Fin raw.length)) (x : Fin raw.length),
          l.Pairwise (· ≤ ·) → (x :: l).Pairwise (· ≤ ·) →
          ∃ ks' : _root_.List (Fin raw.length), ks'.Pairwise (· < ·) ∧
            ks'.map (fun j ↦ g raw[j]) = dedupAdj ((x :: l).map (fun j ↦ g raw[j])) ∧
            ∀ k ∈ ks', x ≤ k := by
        intro l
        induction l with
        | nil =>
          intro x _ _
          exact ⟨[x], _root_.List.pairwise_singleton _ _, rfl,
            fun k hk ↦ by simp only [_root_.List.mem_singleton] at hk; subst hk; rfl⟩
        | cons c ls ihl =>
          intro x hpw_cl hpw_xc
          obtain ⟨ks', hks'_lt, hks'_eq, hks'_ge⟩ :=
            ihl c (_root_.List.pairwise_cons.mp hpw_cl).2 hpw_cl
          simp only [_root_.List.map_cons, dedupAdj]
          split_ifs with heq
          · refine ⟨ks', hks'_lt, hks'_eq, fun k hk ↦ ?_⟩
            have hxc : x ≤ c := (_root_.List.pairwise_cons.mp hpw_xc).1 c _root_.List.mem_cons_self
            exact hxc.trans (hks'_ge k hk)
          · have hxc_lt : x < c := lt_of_le_of_ne
              ((_root_.List.pairwise_cons.mp hpw_xc).1 c _root_.List.mem_cons_self)
              (fun h ↦ heq (by subst h; rfl))
            refine ⟨x :: ks',
              _root_.List.pairwise_cons.mpr
                ⟨fun k hk ↦ lt_of_lt_of_le hxc_lt (hks'_ge k hk), hks'_lt⟩,
              by rw [_root_.List.map_cons, hks'_eq, _root_.List.map_cons], fun k hk ↦ ?_⟩
            rcases _root_.List.mem_cons.mp hk with rfl | hk'
            · exact le_rfl
            · exact hxc_lt.le.trans (hks'_ge k hk')
      obtain ⟨ks', hks'_lt, hks'_eq, _⟩ :=
        hhead (b :: js) a (_root_.List.pairwise_cons.mp hpw).2 hpw
      exact ⟨ks', hks'_lt, hks'_eq⟩

private def is01 (q : Fin 4) : Bool := q == 0 || q == 1

private def is03 (q : Fin 4) : Bool := q == 0 || q == 3

private def b01 (w : _root_.List (Fin 4)) : ℕ := (dedupAdj (w.map is01)).count true

private def b03 (w : _root_.List (Fin 4)) : ℕ := (dedupAdj (w.map is03)).count true

private def head0 (w : _root_.List (Fin 4)) : ℕ := if w.head? = some 0 then 1 else 0

private def head1 (w : _root_.List (Fin 4)) : ℕ := if w.head? = some 1 then 1 else 0

private def head3 (w : _root_.List (Fin 4)) : ℕ := if w.head? = some 3 then 1 else 0

private lemma b01_eq_count_ta (w : _root_.List (Fin 4)) :
    b01 w = (dedupAdj (w.map ta4)).count 1 := by
  let f : Bool → Fin 4 := fun b ↦ if b then 1 else 3
  have hinj : Function.Injective f := by decide
  have hmap : w.map ta4 = (w.map is01).map f := by
    rw [_root_.List.map_map]
    refine _root_.List.map_congr_left fun q _ ↦ ?_
    fin_cases q <;> rfl
  have hdedup : ∀ l : _root_.List Bool, dedupAdj (l.map f) = (dedupAdj l).map f := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hxy_f : f x = f y ↔ x = y := hinj.eq_iff
        by_cases hxy : x = y
        · subst hxy
          have h1 : dedupAdj ((x :: x :: ys).map f) = dedupAdj ((x :: ys).map f) := by
            simp [dedupAdj]
          have h2 : dedupAdj (x :: x :: ys) = dedupAdj (x :: ys) := by simp [dedupAdj]
          rw [h1, h2, ih]
        · have hfx : f x ≠ f y := mt hxy_f.mp hxy
          have h1 : dedupAdj ((x :: y :: ys).map f) = f x :: dedupAdj ((y :: ys).map f) := by
            simp [dedupAdj, hfx]
          have h2 : dedupAdj (x :: y :: ys) = x :: dedupAdj (y :: ys) := by
            simp [dedupAdj, hxy]
          rw [h1, ih, h2, _root_.List.map_cons]
  have hcnt : ∀ l : _root_.List Bool, l.count true = (l.map f).count 1 := by
    intro l
    induction l with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [f, ih]
  rw [b01, hmap, hdedup, hcnt]

private lemma b03_eq_count_tb {w : _root_.List (Fin 4)} (hw : w.IsChain (· ≠ ·)) :
    b03 w = (dedupAdj (w.map tb4)).count 3 := by
  match w with
  | [] => rfl
  | [x] => fin_cases x <;> rfl
  | x :: y :: xs =>
    have ⟨hne, htail⟩ := _root_.List.isChain_cons_cons.mp hw
    have ih := b03_eq_count_tb (w := y :: xs) htail
    have hlhs : b03 (x :: y :: xs) =
        if is03 x = is03 y then b03 (y :: xs)
        else (if is03 x = true then 1 else 0) + b03 (y :: xs) := by
      by_cases h1 : is03 x = is03 y
      · simp [b03, dedupAdj, h1]
      · simp [b03, dedupAdj, h1, _root_.List.count_cons]; omega
    have hrhs : (dedupAdj ((x :: y :: xs).map tb4)).count 3 =
        if tb4 x = tb4 y then (dedupAdj ((y :: xs).map tb4)).count 3
        else (if tb4 x = 3 then 1 else 0) + (dedupAdj ((y :: xs).map tb4)).count 3 := by
      by_cases h1 : tb4 x = tb4 y
      · simp [dedupAdj, h1]
      · simp [dedupAdj, h1, _root_.List.count_cons]; omega
    rw [hlhs, hrhs, ih]
    fin_cases x <;> fin_cases y <;> dsimp only at hne ⊢ <;>
      first | exact absurd rfl hne | simp [is03, tb4]

private lemma b01_cons_zero {xs : _root_.List (Fin 4)} (h0 : xs.head? ≠ some 0) :
    b01 (0 :: xs) + head1 xs = b01 xs + 1 := by
  rcases xs with _ | ⟨y, ys⟩
  · decide
  · have hy0 : y ≠ 0 := fun hy ↦ h0 (by simp [hy])
    simp only [b01, head1, _root_.List.head?_cons, _root_.List.map_cons, dedupAdj]
    fin_cases y
    · exact absurd rfl hy0
    · simp [is01]
    · simp [is01]
    · simp [is01]

private lemma b03_cons_zero {xs : _root_.List (Fin 4)} (h0 : xs.head? ≠ some 0) :
    b03 (0 :: xs) + head3 xs = b03 xs + 1 := by
  rcases xs with _ | ⟨y, ys⟩
  · decide
  · have hy0 : y ≠ 0 := fun hy ↦ h0 (by simp [hy])
    simp only [b03, head3, _root_.List.head?_cons, _root_.List.map_cons, dedupAdj]
    fin_cases y
    · exact absurd rfl hy0
    · simp [is03]
    · simp [is03]
    · simp [is03]

private lemma b01_cons_one {xs : _root_.List (Fin 4)} (h1 : xs.head? ≠ some 1) :
    b01 (1 :: xs) + head0 xs = b01 xs + 1 := by
  rcases xs with _ | ⟨y, ys⟩
  · decide
  · have hy1 : y ≠ 1 := fun hy ↦ h1 (by simp [hy])
    simp only [b01, head0, _root_.List.head?_cons, _root_.List.map_cons, dedupAdj]
    fin_cases y
    · simp [is01]
    · exact absurd rfl hy1
    · simp [is01]
    · simp [is01]

private lemma b03_cons_one (xs : _root_.List (Fin 4)) : b03 (1 :: xs) = b03 xs := by
  rcases xs with _ | ⟨y, ys⟩
  · decide
  · fin_cases y <;> simp [b03, dedupAdj, is03]

private lemma b01_cons_two (xs : _root_.List (Fin 4)) : b01 (2 :: xs) = b01 xs := by
  rcases xs with _ | ⟨y, ys⟩
  · decide
  · fin_cases y <;> simp [b01, dedupAdj, is01]

private lemma b03_cons_two (xs : _root_.List (Fin 4)) : b03 (2 :: xs) = b03 xs := by
  rcases xs with _ | ⟨y, ys⟩
  · decide
  · fin_cases y <;> simp [b03, dedupAdj, is03]

private lemma b01_cons_three (xs : _root_.List (Fin 4)) : b01 (3 :: xs) = b01 xs := by
  rcases xs with _ | ⟨y, ys⟩
  · decide
  · fin_cases y <;> simp [b01, dedupAdj, is01]

private lemma b03_cons_three {xs : _root_.List (Fin 4)} (h3 : xs.head? ≠ some 3) :
    b03 (3 :: xs) + head0 xs = b03 xs + 1 := by
  rcases xs with _ | ⟨y, ys⟩
  · decide
  · have hy3 : y ≠ 3 := fun hy ↦ h3 (by simp [hy])
    simp only [b03, head0, _root_.List.head?_cons, _root_.List.map_cons, dedupAdj]
    fin_cases y
    · simp [is03]
    · simp [is03]
    · simp [is03]
    · exact absurd rfl hy3

private lemma count13_add_head0_le_b01_add_b03 {w : _root_.List (Fin 4)} (hw : w.IsChain (· ≠ ·)) :
    w.count 1 + w.count 3 + head0 w ≤ b01 w + b03 w := by
  induction w with
  | nil => simp [b01, b03, head0]
  | cons x xs ih =>
    have hxs := ih hw.tail
    have hhd : xs.head? ≠ some x := fun hx ↦
      _root_.List.IsChain.rel_head? hw hx rfl
    fin_cases x <;> dsimp only at hhd ⊢
    · change ((0 : Fin 4) :: xs).count 1 + ((0 : Fin 4) :: xs).count 3 + head0 (0 :: xs) ≤
        b01 (0 :: xs) + b03 (0 :: xs)
      have hb1 := b01_cons_zero hhd
      have hb3 := b03_cons_zero hhd
      have hh0 : head0 xs = 0 := by rcases xs with _ | ⟨y, ys⟩ <;> simp [head0] at *; grind
      have hh13 : head1 xs + head3 xs ≤ 1 := by
        rcases xs with _ | ⟨y, ys⟩
        · simp [head1, head3]
        · fin_cases y <;> simp [head1, head3]
      have hc1 : ((0 : Fin 4) :: xs).count 1 = xs.count 1 := by simp
      have hc3 : ((0 : Fin 4) :: xs).count 3 = xs.count 3 := by simp
      have h0 : head0 (0 :: xs) = 1 := rfl
      rw [hc1, hc3, h0]
      omega
    · change ((1 : Fin 4) :: xs).count 1 + ((1 : Fin 4) :: xs).count 3 + head0 (1 :: xs) ≤
        b01 (1 :: xs) + b03 (1 :: xs)
      have hb1 := b01_cons_one hhd
      have hb3 := b03_cons_one xs
      have hc1 : ((1 : Fin 4) :: xs).count 1 = xs.count 1 + 1 := by simp
      have hc3 : ((1 : Fin 4) :: xs).count 3 = xs.count 3 := by simp
      have h0 : head0 (1 :: xs) = 0 := rfl
      rw [hc1, hc3, h0]
      omega
    · change ((2 : Fin 4) :: xs).count 1 + ((2 : Fin 4) :: xs).count 3 + head0 (2 :: xs) ≤
        b01 (2 :: xs) + b03 (2 :: xs)
      have hb1 := b01_cons_two xs
      have hb3 := b03_cons_two xs
      have hc1 : ((2 : Fin 4) :: xs).count 1 = xs.count 1 := by simp
      have hc3 : ((2 : Fin 4) :: xs).count 3 = xs.count 3 := by simp
      have h0 : head0 (2 :: xs) = 0 := rfl
      rw [hc1, hc3, h0]
      omega
    · change ((3 : Fin 4) :: xs).count 1 + ((3 : Fin 4) :: xs).count 3 + head0 (3 :: xs) ≤
        b01 (3 :: xs) + b03 (3 :: xs)
      have hb1 := b01_cons_three xs
      have hb3 := b03_cons_three hhd
      have hc1 : ((3 : Fin 4) :: xs).count 1 = xs.count 1 := by simp
      have hc3 : ((3 : Fin 4) :: xs).count 3 = xs.count 3 + 1 := by simp
      have h0 : head0 (3 :: xs) = 0 := rfl
      rw [hc1, hc3, h0]
      omega

private lemma no_adj_same_of_sublist_ta {a b : _root_.List (Fin 4)}
    (hsub : a <+ b) (hcnt : a.count 1 = b.count 1)
    (hsep : ∀ a₁ a₂ a₃, a = a₁ ++ 1 :: a₂ ++ 1 :: a₃ → (3 : Fin 4) ∈ a₂) :
    ∀ b₁ b₂ b₃, b = b₁ ++ 1 :: b₂ ++ 1 :: b₃ → (3 : Fin 4) ∈ b₂ := by
  intro b₁ b₂ b₃ heq
  subst heq
  have hsplit : b₁ ++ 1 :: b₂ ++ 1 :: b₃ = (b₁ ++ [1] ++ b₂) ++ 1 :: b₃ := by
    simp [_root_.List.append_assoc]
  rw [hsplit] at hsub hcnt
  obtain ⟨a₁, a₂, rfl, ha₁, ha₂⟩ := _root_.List.sublist_append_iff.mp hsub
  have hc1 : a₁.count 1 ≤ (b₁ ++ [1] ++ b₂).count 1 := ha₁.count_le 1
  have hc2 : a₂.count 1 ≤ (1 :: b₃).count 1 := ha₂.count_le 1
  have hsum : a₁.count 1 + a₂.count 1 = (b₁ ++ [1] ++ b₂).count 1 + (1 :: b₃).count 1 := by
    rw [← _root_.List.count_append, hcnt, _root_.List.count_append]
  have ha₁_cnt : a₁.count 1 = (b₁ ++ [1] ++ b₂).count 1 := by omega
  have ha₂_cnt : a₂.count 1 = b₃.count 1 + 1 := by
    have : (1 :: b₃).count 1 = b₃.count 1 + 1 := _root_.List.count_cons_self
    omega
  obtain ⟨a₂', rfl⟩ : ∃ a₂', a₂ = 1 :: a₂' := by
    cases ha₂ with
    | cons _ h =>
      have := h.count_le 1
      omega
    | cons_cons _ _ => exact ⟨_, rfl⟩
  rw [show b₁ ++ [1] ++ b₂ = b₁ ++ (1 :: b₂) by simp] at ha₁
  obtain ⟨a₁₁, a₁₂, rfl, ha₁₁, ha₁₂⟩ := _root_.List.sublist_append_iff.mp ha₁
  have h11 : a₁₁.count 1 ≤ b₁.count 1 := ha₁₁.count_le 1
  have h12 : a₁₂.count 1 ≤ (1 :: b₂).count 1 := ha₁₂.count_le 1
  have hsum1 : a₁₁.count 1 + a₁₂.count 1 = b₁.count 1 + (1 :: b₂).count 1 := by
    have hrew : b₁ ++ ([1] ++ b₂) = b₁ ++ 1 :: b₂ := rfl
    rw [← _root_.List.count_append, ha₁_cnt, _root_.List.append_assoc, hrew,
      _root_.List.count_append]
  have ha₁₂_cnt : a₁₂.count 1 = b₂.count 1 + 1 := by
    have : (1 :: b₂).count 1 = b₂.count 1 + 1 := _root_.List.count_cons_self
    omega
  obtain ⟨a₁₂', rfl⟩ : ∃ a₁₂', a₁₂ = 1 :: a₁₂' := by
    cases ha₁₂ with
    | cons _ h =>
      have := h.count_le 1
      omega
    | cons_cons _ _ => exact ⟨_, rfl⟩
  have ha₁₂'_sub : a₁₂' <+ b₂ := by
    cases ha₁₂ with
    | cons _ h =>
      have := h.count_le 1
      omega
    | cons_cons _ h => exact h
  have h3mem := hsep a₁₁ a₁₂' a₂' (by simp [_root_.List.append_assoc])
  exact ha₁₂'_sub.subset h3mem

private lemma exists_one_between_twos_of_zero {w : _root_.List (Fin 4)} (hw : w.IsChain (· ≠ ·))
    (hta : dedupAdj (w.map ta4) <+ w) (htb : dedupAdj (w.map tb4) <+ w)
    {p mid q : _root_.List (Fin 4)} (heq : w = p ++ mid ++ q)
    (hp2 : p = [] ∨ p.getLast? = some 2) (hq2 : q = [] ∨ q.head? = some 2)
    (hmid0 : (0 : Fin 4) ∈ mid) : (1 : Fin 4) ∈ mid := by
  have hb1_le : b01 w ≤ w.count 1 := by
    rw [b01_eq_count_ta]
    exact hta.count_le 1
  have hb3_le : b03 w ≤ w.count 3 := by
    rw [b03_eq_count_tb hw]
    exact htb.count_le 3
  have hcomb := count13_add_head0_le_b01_add_b03 hw
  have hb1_eq : b01 w = w.count 1 := by omega
  have hta_cnt : (dedupAdj (w.map ta4)).count 1 = w.count 1 := by
    rw [← b01_eq_count_ta, hb1_eq]
  have hsep_ta : ∀ a₁ a₂ a₃, dedupAdj (w.map ta4) = a₁ ++ 1 :: a₂ ++ 1 :: a₃ →
      (3 : Fin 4) ∈ a₂ := by
    intro a₁ a₂ a₃ hde
    have hvals : ∀ z ∈ dedupAdj (w.map ta4), z = (1 : Fin 4) ∨ z = 3 := by
      intro z hz
      rw [mem_dedupAdj_iff, _root_.List.mem_map] at hz
      obtain ⟨u, _, rfl⟩ := hz
      fin_cases u <;> simp [ta4]
    have hch := isChain_ne_dedupAdj (w.map ta4)
    have hch' : (a₁ ++ ((1 : Fin 4) :: (a₂ ++ 1 :: a₃))).IsChain (· ≠ ·) := by
      rw [hde] at hch
      simpa [_root_.List.append_assoc] using hch
    have hch2 : ((1 : Fin 4) :: (a₂ ++ 1 :: a₃)).IsChain (· ≠ ·) :=
      (_root_.List.isChain_append.mp hch').2.1
    have hne : a₂ ≠ [] := by
      intro ha2
      subst ha2
      exact (_root_.List.isChain_cons_cons.mp hch2).1 rfl
    obtain ⟨z, zs, rfl⟩ := _root_.List.exists_cons_of_ne_nil hne
    have hz_ne : (1 : Fin 4) ≠ z := (_root_.List.isChain_cons_cons.mp hch2).1
    have hz_mem : z ∈ dedupAdj (w.map ta4) := by rw [hde]; simp
    rcases hvals z hz_mem with rfl | rfl
    · exact absurd rfl hz_ne
    · exact _root_.List.mem_cons_self
  have hw_sep : ∀ b₁ b₂ b₃, w = b₁ ++ 1 :: b₂ ++ 1 :: b₃ → (3 : Fin 4) ∈ b₂ :=
    no_adj_same_of_sublist_ta hta hta_cnt hsep_ta
  have hcount_le_b01 : ∀ s : _root_.List (Fin 4),
      (∀ s₁ s₂ s₃, s = s₁ ++ 1 :: s₂ ++ 1 :: s₃ → ∃ y ∈ s₂, is01 y = false) →
      s.count 1 ≤ b01 s := by
    intro s hs
    induction hn : s.length using Nat.strong_induction_on generalizing s with
    | ind n ihs =>
      rcases s with _ | ⟨x, s'⟩
      · simp [b01]
      · have hs' : ∀ s₁ s₂ s₃, s' = s₁ ++ 1 :: s₂ ++ 1 :: s₃ → ∃ y ∈ s₂, is01 y = false :=
          fun s₁ s₂ s₃ heq' ↦ hs (x :: s₁) s₂ s₃ (by simp [heq'])
        by_cases hx1 : x = 1
        · subst hx1
          by_cases h1s' : (1 : Fin 4) ∈ s'
          · obtain ⟨u, t, rfl⟩ := _root_.List.append_of_mem h1s'
            obtain ⟨y, hy, hy01⟩ := hs [] u t rfl
            obtain ⟨u₁, u₂, rfl⟩ := _root_.List.append_of_mem hy
            have hb_split : ∀ (a b : _root_.List (Fin 4)), b.head? ≠ none →
                (∃ y ∈ b.head?, is01 y = false) →
                b01 (a ++ b) = b01 a + b01 b := by
              intro a b hbne hbf
              induction a with
              | nil => simp [b01, dedupAdj]
              | cons c cs iha =>
                rcases cs with _ | ⟨d, ds⟩
                · rcases b with _ | ⟨y', ys'⟩
                  · simp at hbne
                  · obtain ⟨_, hy', hyf⟩ := hbf
                    simp only [_root_.List.head?_cons, Option.mem_def, Option.some.injEq] at hy'
                    subst hy'
                    cases hc : is01 c <;>
                      (simp only [b01, _root_.List.cons_append, _root_.List.nil_append,
                        _root_.List.map_cons, _root_.List.map_nil, dedupAdj, hc, hyf,
                        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
                        _root_.List.count_cons_self, _root_.List.count_cons_of_ne,
                        _root_.List.count_nil, ne_eq, not_false_eq_true]; omega)
                · simp only [_root_.List.cons_append] at iha ⊢
                  rcases ne_or_eq (is01 c) (is01 d) with hne' | heq'
                  · have hc1 : b01 (c :: d :: ds) =
                        b01 (d :: ds) + if is01 c = true then 1 else 0 := by
                      have hcd : ¬(is01 c = is01 d) := hne'
                      cases h : is01 c
                      · rw [h] at hcd; simp [b01, dedupAdj, h, hcd]
                      · rw [h] at hcd; simp [b01, dedupAdj, h, hcd]
                    have hc2 : b01 (c :: d :: (ds ++ b)) =
                        b01 (d :: (ds ++ b)) + if is01 c = true then 1 else 0 := by
                      have hcd : ¬(is01 c = is01 d) := hne'
                      cases h : is01 c
                      · rw [h] at hcd; simp [b01, dedupAdj, h, hcd]
                      · rw [h] at hcd; simp [b01, dedupAdj, h, hcd]
                    rw [hc1, hc2]
                    omega
                  · have hc1 : b01 (c :: d :: ds) = b01 (d :: ds) := by
                      simp [b01, _root_.List.map_cons, dedupAdj, heq']
                    have hc2 : b01 (c :: d :: (ds ++ b)) = b01 (d :: (ds ++ b)) := by
                      simp [b01, _root_.List.map_cons, dedupAdj, heq']
                    rw [hc1, hc2, iha]
            have hrem : (1 :: u₁).count 1 ≤ b01 (1 :: u₁) := by
              by_cases h1u₁ : (1 : Fin 4) ∈ u₁
              · exact ihs (1 :: u₁).length (by simp [← hn, _root_.List.length_append])
                  (1 :: u₁)
                  (fun s₁ s₂ s₃ hsu ↦
                    hs s₁ s₂ (s₃ ++ y :: u₂ ++ 1 :: t)
                      (by calc 1 :: (u₁ ++ (y :: u₂) ++ 1 :: t)
                              = (1 :: u₁) ++ ((y :: u₂) ++ 1 :: t) := by
                                  simp [_root_.List.append_assoc]
                            _ = (s₁ ++ 1 :: s₂ ++ 1 :: s₃) ++ ((y :: u₂) ++ 1 :: t) := by rw [hsu]
                            _ = s₁ ++ 1 :: s₂ ++ 1 :: (s₃ ++ y :: u₂ ++ 1 :: t) := by
                                  simp [_root_.List.append_assoc])) rfl
              · have hc1 : (1 :: u₁).count 1 = 1 := by
                  simp [_root_.List.count_cons_self, _root_.List.count_eq_zero.mpr h1u₁]
                have hb1 : 1 ≤ b01 (1 :: u₁) := by
                  rw [b01]
                  exact Nat.succ_le_of_lt (_root_.List.count_pos_iff.mpr
                    (mem_dedupAdj_iff.mpr (_root_.List.mem_map.mpr
                      ⟨1, _root_.List.mem_cons_self, rfl⟩)))
                omega
            have htrem : (u₂ ++ 1 :: t).count 1 ≤ b01 (u₂ ++ 1 :: t) :=
              ihs (u₂ ++ 1 :: t).length (by simp [← hn, _root_.List.length_append]; omega)
                (u₂ ++ 1 :: t)
                (fun s₁ s₂ s₃ hst ↦ hs (1 :: u₁ ++ y :: s₁) s₂ s₃
                  (by calc 1 :: (u₁ ++ (y :: u₂) ++ 1 :: t)
                          = 1 :: u₁ ++ [y] ++ (u₂ ++ 1 :: t) := by
                              simp [_root_.List.append_assoc]
                        _ = 1 :: u₁ ++ [y] ++ (s₁ ++ 1 :: s₂ ++ 1 :: s₃) := by rw [hst]
                        _ = (1 :: u₁ ++ y :: s₁) ++ 1 :: s₂ ++ 1 :: s₃ := by
                              simp [_root_.List.append_assoc])) rfl
            have hsplit1 : b01 (1 :: (u₁ ++ y :: (u₂ ++ 1 :: t))) =
                b01 (1 :: u₁) + b01 (y :: (u₂ ++ 1 :: t)) := by
              rw [show 1 :: (u₁ ++ y :: (u₂ ++ 1 :: t)) = (1 :: u₁) ++ (y :: (u₂ ++ 1 :: t))
                from rfl]
              exact hb_split (1 :: u₁) (y :: (u₂ ++ 1 :: t)) (by simp) ⟨y, rfl, hy01⟩
            have hy_add : b01 (u₂ ++ 1 :: t) ≤ b01 (y :: (u₂ ++ 1 :: t)) := by
              rcases u₂ with _ | ⟨z, zs⟩
              · simp only [_root_.List.nil_append, b01, _root_.List.map_cons, dedupAdj, hy01]
                have hne_ft : (false = is01 1) = False := by decide
                simp [is01]
              · simp only [_root_.List.cons_append, b01, _root_.List.map_cons, dedupAdj, hy01]
                split_ifs <;> simp
            have hc_eq : (1 :: (u₁ ++ y :: (u₂ ++ 1 :: t))).count 1 =
                (1 :: u₁).count 1 + (u₂ ++ 1 :: t).count 1 + (if y = 1 then 1 else 0) := by
              simp [_root_.List.count_append, _root_.List.count_cons]; omega
            have hy_ne1 : y ≠ 1 := fun hy1 ↦ by simp [hy1, is01] at hy01
            simp only [hy_ne1, ↓reduceIte, add_zero, _root_.List.cons_append,
              _root_.List.append_assoc] at hc_eq hsplit1 hy_add htrem ⊢
            omega
          · have hc1 : (1 :: s').count 1 = 1 := by
              simp [_root_.List.count_cons_self, _root_.List.count_eq_zero.mpr h1s']
            have hb1 : 1 ≤ b01 (1 :: s') := by
              rw [b01]
              exact Nat.succ_le_of_lt (_root_.List.count_pos_iff.mpr
                (mem_dedupAdj_iff.mpr (_root_.List.mem_map.mpr ⟨1, _root_.List.mem_cons_self,
                  rfl⟩)))
            omega
        · have ih := ihs s'.length (by simp [← hn]) s' hs' rfl
          have hc : (x :: s').count 1 = s'.count 1 := by
            simp [hx1]
          have hb_le : b01 s' ≤ b01 (x :: s') := by
            rcases s' with _ | ⟨y, ys⟩
            · simp [b01, dedupAdj]
            · simp only [b01, _root_.List.map_cons, dedupAdj]
              split_ifs
              · exact le_rfl
              · simp only [_root_.List.count_cons]; omega
          omega
  have hsub_sep : ∀ s : _root_.List (Fin 4), (∃ a b, w = a ++ s ++ b) →
      ∀ s₁ s₂ s₃, s = s₁ ++ 1 :: s₂ ++ 1 :: s₃ → ∃ y ∈ s₂, is01 y = false := by
    rintro s ⟨a, b, rfl⟩ s₁ s₂ s₃ rfl
    refine ⟨3, hw_sep (a ++ s₁) s₂ (s₃ ++ b) (by simp [_root_.List.append_assoc]), rfl⟩
  have hbp : p.count 1 ≤ b01 p := hcount_le_b01 p (hsub_sep p ⟨[], mid ++ q, by simp [heq]⟩)
  have hbm : mid.count 1 ≤ b01 mid := hcount_le_b01 mid (hsub_sep mid ⟨p, q, heq⟩)
  have hbq : q.count 1 ≤ b01 q := hcount_le_b01 q (hsub_sep q ⟨p ++ mid, [], by simp [heq]⟩)
  have hb_app_two : ∀ (a b : _root_.List (Fin 4)), (a = [] ∨ a.getLast? = some 2) →
      b01 (a ++ b) = b01 a + b01 b := by
    intro a b ha
    rcases ha with rfl | ha2
    · simp [b01, dedupAdj]
    · induction a with
      | nil => simp at ha2
      | cons c cs iha =>
        rcases cs with _ | ⟨d, ds⟩
        · simp only [_root_.List.getLast?_singleton, Option.some.injEq] at ha2
          subst ha2
          rcases b with _ | ⟨y, ys⟩
          · rfl
          · fin_cases y <;> simp [b01, dedupAdj, is01]
        · simp only [_root_.List.getLast?_cons_cons] at ha2
          have ih := iha ha2
          simp only [_root_.List.cons_append, b01, _root_.List.map_cons, dedupAdj] at ih ⊢
          split_ifs
          · exact ih
          · simp only [_root_.List.count_cons] at ih ⊢; omega
  have hb_app_two_r : ∀ (a b : _root_.List (Fin 4)), (b = [] ∨ b.head? = some 2) →
      b01 (a ++ b) = b01 a + b01 b := by
    intro a b hb
    rcases hb with rfl | hb2
    · simp [b01, dedupAdj]
    · induction a with
      | nil => simp [b01, dedupAdj]
      | cons c cs iha =>
        rcases cs with _ | ⟨d, ds⟩
        · rcases b with _ | ⟨y, ys⟩
          · simp at hb2
          · simp only [_root_.List.head?_cons, Option.some.injEq] at hb2
            subst hb2
            have h2 : is01 2 = false := rfl
            cases hc : is01 c <;>
              (simp only [b01, _root_.List.cons_append, _root_.List.nil_append,
                _root_.List.map_cons, _root_.List.map_nil, dedupAdj, hc, h2,
                Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
                _root_.List.count_cons_self, _root_.List.count_cons_of_ne,
                _root_.List.count_nil, ne_eq, not_false_eq_true]; omega)
        · simp only [_root_.List.cons_append, b01, _root_.List.map_cons, dedupAdj] at iha ⊢
          split_ifs
          · exact iha
          · simp only [_root_.List.count_cons] at iha ⊢; omega
  have hbw : b01 w = b01 p + b01 mid + b01 q := by
    rw [heq, hb_app_two_r (p ++ mid) q hq2, hb_app_two p mid hp2]
  have hcw : w.count 1 = p.count 1 + mid.count 1 + q.count 1 := by
    rw [heq, _root_.List.count_append, _root_.List.count_append]
  have hbmid_eq : mid.count 1 = b01 mid := by omega
  have hbmid_pos : 1 ≤ b01 mid := by
    rw [b01]
    exact Nat.succ_le_of_lt (_root_.List.count_pos_iff.mpr
      (mem_dedupAdj_iff.mpr (_root_.List.mem_map.mpr ⟨0, hmid0, rfl⟩)))
  rw [← _root_.List.count_pos_iff]
  omega

private def swap12 (q : Fin 4) : Fin 4 := if q == 1 then 2 else 0

private def filt12 (l : _root_.List (Fin 4)) : _root_.List (Fin 4) :=
  (l.filter fun q ↦ q == 1 || q == 2).map swap12

private lemma filt12_append (u v : _root_.List (Fin 4)) :
    filt12 (u ++ v) = filt12 u ++ filt12 v := by
  simp [filt12, _root_.List.filter_append, _root_.List.map_append]

private lemma mem_filt12 (l : _root_.List (Fin 4)) {x : Fin 4} (hx : x ∈ filt12 l) :
    x = 0 ∨ x = 2 := by
  simp only [filt12, _root_.List.mem_map, _root_.List.mem_filter] at hx
  obtain ⟨y, _, rfl⟩ := hx
  fin_cases y <;> simp [swap12]

private lemma filt12_eq_filter_tb {w : _root_.List (Fin 4)} :
    filt12 w = (w.map tb4).filter (fun q ↦ q == 0 || q == 2) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    fin_cases a
    · exact ih
    · change 2 :: filt12 w = 2 :: ((w.map tb4).filter fun q ↦ q == 0 || q == 2)
      exact congrArg _ ih
    · change 0 :: filt12 w = 0 :: ((w.map tb4).filter fun q ↦ q == 0 || q == 2)
      exact congrArg _ ih
    · exact ih

private lemma filter02_dedupAdj_tb {w : _root_.List (Fin 4)} (hw : w.IsChain (· ≠ ·)) :
    (dedupAdj (w.map tb4)).filter (fun q ↦ q == 0 || q == 2) =
      (w.map tb4).filter (fun q ↦ q == 0 || q == 2) := by
  match w with
  | [] => rfl
  | [x] => rfl
  | x :: y :: xs =>
    have hne : x ≠ y := _root_.List.IsChain.rel_head? hw rfl
    have ih := filter02_dedupAdj_tb hw.tail
    simp only [_root_.List.map_cons, dedupAdj] at ih ⊢
    fin_cases x <;> fin_cases y <;> first | exact absurd rfl hne |
      (simp only [tb4, ↓reduceIte, _root_.List.filter_cons] at ih ⊢; try exact ih)
    all_goals simp_all [tb4]

private lemma filt12_sublist_of_tb {w : _root_.List (Fin 4)} (hw : w.IsChain (· ≠ ·))
    (htb : dedupAdj (w.map tb4) <+ w) : filt12 w <+ w := by
  rw [filt12_eq_filter_tb, ← filter02_dedupAdj_tb hw]
  exact (_root_.List.filter_sublist).trans htb

private lemma split_after_last_two (l : _root_.List (Fin 4)) (h : (filt12 l).getLast? ≠ some 2) :
    ∃ p mid, l = p ++ mid ∧ (p = [] ∨ p.getLast? = some 2) ∧
      (1 : Fin 4) ∉ mid ∧ (2 : Fin 4) ∉ mid := by
  by_cases h2 : (2 : Fin 4) ∈ l
  · induction l using _root_.List.reverseRecOn with
    | nil => simp at h2
    | append_singleton l a ihl =>
      rcases (_root_.List.mem_append.mp h2) with h2l | h2a
      · by_cases ha2 : a = 2
        · subst ha2
          exact ⟨l ++ [2], [], by simp, Or.inr (by simp), by simp, by simp⟩
        · have ha1 : a ≠ 1 := by
            intro ha1
            subst ha1
            have hlast : (filt12 (l ++ [1])).getLast? = some 2 := by
              simp [filt12, _root_.List.filter_append, swap12]
            exact h hlast
          have hl_ne : (filt12 l).getLast? ≠ some 2 := by
            have hf : filt12 (l ++ [a]) = filt12 l := by
              fin_cases a
              · simp [filt12, _root_.List.filter_append]
              · exact absurd rfl ha1
              · exact absurd rfl ha2
              · simp [filt12, _root_.List.filter_append]
            rwa [← hf]
          obtain ⟨p, mid, rfl, hp, h1m, h2m⟩ := ihl hl_ne h2l
          refine ⟨p, mid ++ [a], by simp [_root_.List.append_assoc], hp, ?_, ?_⟩
          · simp [Ne.symm ha1, h1m]
          · simp [Ne.symm ha2, h2m]
      · simp only [_root_.List.mem_singleton] at h2a
        subst h2a
        exact ⟨l ++ [2], [], by simp, Or.inr (by simp), by simp, by simp⟩
  · have h1 : (1 : Fin 4) ∉ l := by
      intro h1l
      have hne : filt12 l ≠ [] := by
        intro hnil
        have hmem : (2 : Fin 4) ∈ filt12 l := by
          simp only [filt12, _root_.List.mem_map, _root_.List.mem_filter]
          exact ⟨1, ⟨h1l, rfl⟩, rfl⟩
        rw [hnil] at hmem
        simp at hmem
      have hlast_mem : ∃ z, (filt12 l).getLast? = some z :=
        ⟨(filt12 l).getLast hne, _root_.List.getLast?_eq_some_getLast hne⟩
      obtain ⟨z, hz⟩ := hlast_mem
      have hzmem : z ∈ filt12 l := by
        have hl := _root_.List.getLast_mem hne
        rw [_root_.List.getLast?_eq_some_getLast hne] at hz
        cases hz
        exact hl
      simp only [filt12, _root_.List.mem_map, _root_.List.mem_filter] at hzmem
      obtain ⟨y, ⟨hyl, hyp⟩, rfl⟩ := hzmem
      fin_cases y <;> simp at hyp
      · exact h hz
      · exact absurd hyl h2
    exact ⟨[], l, rfl, Or.inl rfl, h1, h2⟩

private lemma split_before_first_two (l : _root_.List (Fin 4)) (hs : (filt12 l).head? = some 0) :
    ∃ mid s', l = mid ++ 2 :: s' ∧ (1 : Fin 4) ∉ mid ∧ (2 : Fin 4) ∉ mid := by
  have h2 : (2 : Fin 4) ∈ l := by
    have hmem : (0 : Fin 4) ∈ filt12 l := _root_.List.mem_of_mem_head? hs
    simp only [filt12, _root_.List.mem_map, _root_.List.mem_filter] at hmem
    obtain ⟨y, ⟨hyl, hyp⟩, hy0⟩ := hmem
    fin_cases y <;> simp [swap12] at hyp hy0
    exact hyl
  induction l with
  | nil => simp at h2
  | cons a l ihl =>
    by_cases ha2 : a = 2
    · subst ha2; exact ⟨[], l, rfl, by simp, by simp⟩
    · have ha1 : a ≠ 1 := by
        intro ha1; subst ha1
        simp [filt12, swap12] at hs
      have hs' : (filt12 l).head? = some 0 := by
        have hf : filt12 (a :: l) = filt12 l := by
          fin_cases a
          · simp [filt12]
          · exact absurd rfl ha1
          · exact absurd rfl ha2
          · simp [filt12]
        exact hf ▸ hs
      have h2l : (2 : Fin 4) ∈ l := by
        rcases _root_.List.mem_cons.mp h2 with rfl | h2l
        · exact absurd rfl ha2
        · exact h2l
      obtain ⟨mid, s', rfl, h1m, h2m⟩ := ihl hs' h2l
      refine ⟨a :: mid, s', rfl, ?_, ?_⟩
      · simp [Ne.symm ha1, h1m]
      · simp [Ne.symm ha2, h2m]

private lemma not_exists_monotone_table :
    ¬ ∃ w : _root_.List (Fin 4), w.IsChain (· ≠ ·) ∧ (∀ q : Fin 4, q ∈ w) ∧
      dedupAdj (w.map ta4) <+ w ∧ dedupAdj (w.map tb4) <+ w := by
  rintro ⟨w, hw_chain, hw_all, hta, htb⟩
  have hsub02 : filt12 w <+ w := filt12_sublist_of_tb hw_chain htb
  have hinv : ∀ p s : _root_.List (Fin 4), w = p ++ s →
      ∀ a₁ a₂ : _root_.List (Fin 4), filt12 w = a₁ ++ a₂ → a₁ <+ p → a₂ <+ s →
      a₁.length ≤ (filt12 p).length ∧
      (a₁.length = (filt12 p).length → (filt12 p).getLast? ≠ some 2) := by
    intro p s heq a₁ a₂ hfa ha₁ ha₂
    induction p using _root_.List.reverseRecOn generalizing s a₁ a₂ with
    | nil =>
      have hnil : a₁ = [] := _root_.List.sublist_nil.mp ha₁
      subst hnil
      simp [filt12]
    | append_singleton p x ihp =>
      have hxs : w = p ++ (x :: s) := by simpa [_root_.List.append_assoc] using heq
      rw [_root_.List.sublist_append_iff] at ha₁
      obtain ⟨b₁, b₂, rfl, hb₁, hb₂⟩ := ha₁
      have ha₂' : b₂ ++ a₂ <+ x :: s := by
        cases hb₂ with
        | cons _ h =>
          rw [_root_.List.sublist_nil.mp h, _root_.List.nil_append]
          exact _root_.List.Sublist.cons x ha₂
        | cons_cons _ h =>
          rw [_root_.List.sublist_nil.mp h, _root_.List.singleton_append]
          exact _root_.List.Sublist.cons_cons x ha₂
      obtain ⟨ih_le, ih_ne⟩ :=
        ihp (x :: s) hxs b₁ (b₂ ++ a₂) (by simpa [_root_.List.append_assoc] using hfa) hb₁ ha₂'
      have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by fin_cases x <;> simp
      rcases hx with rfl | rfl | rfl | rfl
      · have hb₂_cases : b₂ = [] ∨ b₂ = [0] := by
          cases hb₂ with
          | cons _ h => exact Or.inl (_root_.List.sublist_nil.mp h)
          | cons_cons _ h =>
            have := _root_.List.sublist_nil.mp h
            subst this; exact Or.inr rfl
        have hfpx : filt12 (p ++ [0]) = filt12 p := by simp [filt12, _root_.List.filter_append]
        rw [hfpx]
        rcases hb₂_cases with rfl | rfl
        · refine ⟨by simpa using ih_le, fun hlen ↦ ih_ne (by simpa using hlen)⟩
        · have hlt : b₁.length < (filt12 p).length := by
            by_contra hge
            have hbe : b₁.length = (filt12 p).length := by omega
            have hfa' : filt12 p ++ filt12 (0 :: s) = b₁ ++ ([0] ++ a₂) := by
              rw [← filt12_append, ← hxs, hfa, _root_.List.append_assoc]
            have hb1_eq : b₁ = filt12 p := by
              have hlen_eq : b₁.length = (filt12 p).length := hbe
              have htake := congrArg (_root_.List.take (filt12 p).length) hfa'
              rw [_root_.List.take_left, ← hlen_eq, _root_.List.take_left] at htake
              exact htake.symm
            have hrem : filt12 (0 :: s) = 0 :: a₂ := by
              rw [hb1_eq] at hfa'
              exact _root_.List.append_cancel_left hfa'
            have hs0 : filt12 s = 0 :: a₂ := by simpa [filt12] using hrem
            obtain ⟨mid₀, s', rfl, h1m0, _⟩ :=
              split_before_first_two s (by simp [hs0])
            obtain ⟨p', mid₁, rfl, hp', h1m1, _⟩ := split_after_last_two p (ih_ne hbe)
            have h1_in := exists_one_between_twos_of_zero hw_chain hta htb
              (p := p') (mid := mid₁ ++ 0 :: mid₀) (q := 2 :: s')
              (by simp [hxs, _root_.List.append_assoc]) hp' (Or.inr rfl) (by simp)
            simp only [_root_.List.mem_append, _root_.List.mem_cons] at h1_in
            rcases h1_in with h1m | (h01 | h1m')
            · exact h1m1 h1m
            · cases h01
            · exact h1m0 h1m'
          refine ⟨by simp; omega, fun hlen ↦ ?_⟩
          have hlen_eq : (b₁ ++ [0]).length = (filt12 p).length := hlen
          have hfa' : filt12 p ++ filt12 (0 :: s) = (b₁ ++ [0]) ++ a₂ := by
            rw [← filt12_append, ← hxs, hfa, _root_.List.append_assoc]
          have heq_fp : b₁ ++ [0] = filt12 p := by
            have htake := congrArg (_root_.List.take (filt12 p).length) hfa'
            rw [_root_.List.take_left, ← hlen_eq, _root_.List.take_left] at htake
            exact htake.symm
          rw [← heq_fp, _root_.List.getLast?_concat]
          decide
      · have hb₂_nil : b₂ = [] := by
          cases hb₂ with
          | cons _ h => exact _root_.List.sublist_nil.mp h
          | cons_cons _ h =>
            exfalso
            have h1mem : (1 : Fin 4) ∈ filt12 w := by
              rw [hfa]; simp
            rcases mem_filt12 w h1mem with h0 | h2
            · cases h0
            · cases h2
        subst hb₂_nil
        have hfpx : filt12 (p ++ [1]) = filt12 p ++ [2] := by
          simp [filt12, _root_.List.filter_append, swap12]
        rw [hfpx]
        refine ⟨by simp; omega, fun hlen ↦ ?_⟩
        simp only [_root_.List.append_nil, _root_.List.length_append,
          _root_.List.length_singleton] at hlen
        omega
      · have hfpx : filt12 (p ++ [2]) = filt12 p ++ [0] := by
          simp [filt12, _root_.List.filter_append, swap12]
        rw [hfpx]
        have hb₂_len : b₂.length ≤ 1 := by
          have := hb₂.length_le; simpa using this
        refine ⟨by simp; omega, fun _ ↦ ?_⟩
        rw [_root_.List.getLast?_concat]
        decide
      · have hb₂_nil : b₂ = [] := by
          cases hb₂ with
          | cons _ h => exact _root_.List.sublist_nil.mp h
          | cons_cons _ h =>
            exfalso
            have h3mem : (3 : Fin 4) ∈ filt12 w := by
              rw [hfa]; simp
            rcases mem_filt12 w h3mem with h0 | h2
            · cases h0
            · cases h2
        subst hb₂_nil
        have hfpx : filt12 (p ++ [3]) = filt12 p := by
          simp [filt12, _root_.List.filter_append]
        rw [hfpx]
        exact ⟨by simpa using ih_le, fun hlen ↦ ih_ne (by simpa using hlen)⟩
  have hlast_ne : (filt12 w).getLast? ≠ some 2 :=
    (hinv w [] (by simp) (filt12 w) [] (by simp) hsub02 _root_.List.Sublist.slnil).2 rfl
  obtain ⟨p₀, p₁, hw_eq, hp₀_last, h1p₁, h2p₁⟩ := split_after_last_two w hlast_ne
  rcases hp₀_last with rfl | hp₀_two
  · exact h2p₁ (by simpa [hw_eq] using hw_all 2)
  · have h0p₁ : (0 : Fin 4) ∉ p₁ := by
      intro h0
      have h1_in := exists_one_between_twos_of_zero hw_chain hta htb
        (by simpa using hw_eq) (Or.inr hp₀_two) (Or.inl rfl) h0
      exact h1p₁ h1_in
    have hfp₁ : filt12 p₁ = [] := by
      rw [filt12, _root_.List.map_eq_nil_iff, _root_.List.filter_eq_nil_iff]
      intro x hx hpred
      fin_cases x <;> simp at hpred
      · exact h1p₁ hx
      · exact h2p₁ hx
    have hsub_p₀ : filt12 w <+ p₀ := by
      have hsub02' : filt12 w <+ p₀ ++ p₁ := hw_eq ▸ hsub02
      have hsub_app : ∀ (u v zs' : _root_.List (Fin 4)), u <+ v ++ zs' →
          (∀ x ∈ u, x ∉ zs') → u <+ v := by
        intro u v zs' huv hdisj
        induction zs' generalizing u v with
        | nil => simpa using huv
        | cons z zs ihp₁ =>
          have hsub' : u <+ (v ++ [z]) ++ zs := by simpa [_root_.List.append_assoc] using huv
          have hdisj' : ∀ x ∈ u, x ∉ zs :=
            fun x hx hxzs ↦ hdisj x hx (_root_.List.mem_cons_of_mem _ hxzs)
          have h1 := ihp₁ u (v ++ [z]) hsub' hdisj'
          rw [_root_.List.sublist_append_iff] at h1
          obtain ⟨u₁, u₂, rfl, hu₁, hu₂⟩ := h1
          cases hu₂ with
          | cons _ h => simpa [_root_.List.sublist_nil.mp h] using hu₁
          | cons_cons _ _ => exact absurd _root_.List.mem_cons_self (hdisj z (by simp))
      exact hsub_app (filt12 w) p₀ p₁ hsub02' fun x hx hxp₁ ↦ by
        rcases mem_filt12 w hx with rfl | rfl
        · exact h0p₁ hxp₁
        · exact h2p₁ hxp₁
    obtain ⟨q₀, hq₀⟩ := _root_.List.getLast?_eq_some_iff.mp hp₀_two
    rw [hq₀] at hw_eq hsub_p₀
    have hf_eq : filt12 w = filt12 q₀ ++ [0] := by
      rw [hw_eq, filt12_append, filt12_append, hfp₁]
      simp [filt12, swap12]
    have hsub_q₀ : filt12 q₀ ++ [0] <+ q₀ := by
      rw [← hf_eq]
      rw [_root_.List.sublist_append_iff] at hsub_p₀
      obtain ⟨u₁, u₂, hu_eq, hu₁, hu₂⟩ := hsub_p₀
      cases hu₂ with
      | cons _ h => simpa [hu_eq, _root_.List.sublist_nil.mp h] using hu₁
      | cons_cons _ h =>
        exfalso
        have h2mem : (2 : Fin 4) ∈ filt12 w := by rw [hu_eq]; simp
        rcases mem_filt12 w h2mem with h0 | h2
        · cases h0
        · rw [_root_.List.sublist_nil.mp h] at hu_eq
          have heq_last := congrArg _root_.List.getLast? hu_eq
          rw [_root_.List.getLast?_concat, hf_eq, _root_.List.getLast?_concat] at heq_last
          cases heq_last
    have hlen_le :=
      (hinv q₀ ([2] ++ p₁) (by simpa [_root_.List.append_assoc] using hw_eq) (filt12 q₀ ++ [0]) []
        (by simpa using hf_eq) hsub_q₀ (_root_.List.nil_sublist _)).1
    simp only [_root_.List.length_append, _root_.List.length_singleton] at hlen_le
    omega

private lemma not_isOrdered_ncNotOrdDFA : ¬ IsOrdered ncNotOrdDFA.accepts := by
  classical
  intro hord
  obtain ⟨σ, _, _, M, hacc, hm⟩ := isOrdered_iff.{0, 0}.mp hord
  let reach : Finset σ := Finset.univ.filter fun s ↦ ∃ u : _root_.List Bool, M.eval u = s
  let sList : _root_.List σ := reach.sort (· ≤ ·)
  have hsList_mem : ∀ s : σ, s ∈ sList ↔ ∃ u : _root_.List Bool, M.eval u = s := fun s ↦ by
    simp [sList, reach]
  have hsList_pw : sList.Pairwise (· < ·) := by
    have hlt_of : ∀ l : _root_.List σ, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·) := by
      intro l hp hnd
      induction l with
      | nil => exact _root_.List.Pairwise.nil
      | cons a l ih =>
        rw [_root_.List.pairwise_cons] at hp ⊢
        rw [_root_.List.nodup_cons] at hnd
        exact ⟨fun b hb ↦ lt_of_le_of_ne (hp.1 b hb) (fun hab ↦ hnd.1 (hab ▸ hb)),
          ih hp.2 hnd.2⟩
    exact hlt_of sList (Finset.pairwise_sort reach (· ≤ ·)) (Finset.sort_nodup reach (· ≤ ·))
  let lab (s : σ) : Fin 4 :=
    if ([] : _root_.List Bool) ∈ M.acceptsFrom s then
      if [true, true] ∈ M.acceptsFrom s then 1 else 0
    else
      if [true] ∈ M.acceptsFrom s then 2 else 3
  have hacc_from : ∀ (u v : _root_.List Bool),
      v ∈ M.acceptsFrom (M.eval u) ↔ v ∈ ncNotOrdDFA.acceptsFrom (ncNotOrdDFA.eval u) := by
    intro u v
    change M.evalFrom (M.evalFrom M.start u) v ∈ M.accept ↔
      ncNotOrdDFA.evalFrom (ncNotOrdDFA.evalFrom ncNotOrdDFA.start u) v ∈ ncNotOrdDFA.accept
    rw [← _root_.DFA.evalFrom_of_append, ← _root_.DFA.evalFrom_of_append]
    change u ++ v ∈ M.accepts ↔ u ++ v ∈ ncNotOrdDFA.accepts
    rw [hacc]
  have hlab_eval : ∀ u : _root_.List Bool, lab (M.eval u) = ncNotOrdDFA.eval u := by
    intro u
    dsimp only [lab]
    rw [hacc_from u [], hacc_from u [true, true], hacc_from u [true],
      _root_.DFA.mem_acceptsFrom, _root_.DFA.mem_acceptsFrom, _root_.DFA.mem_acceptsFrom]
    generalize ncNotOrdDFA.eval u = q
    simp only [_root_.DFA.evalFrom_cons, _root_.DFA.evalFrom_nil, ncNotOrdDFA,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases q <;> dsimp only <;> decide
  have hlab_step : ∀ s ∈ sList, lab (M.step s false) = ta4 (lab s) ∧
      lab (M.step s true) = tb4 (lab s) := by
    intro s hs
    obtain ⟨u, rfl⟩ := (hsList_mem s).mp hs
    have h0 : M.step (M.eval u) false = M.eval (u ++ [false]) :=
      (_root_.DFA.eval_append_singleton M u false).symm
    have h1 : M.step (M.eval u) true = M.eval (u ++ [true]) :=
      (_root_.DFA.eval_append_singleton M u true).symm
    rw [h0, h1, hlab_eval, hlab_eval, hlab_eval, _root_.DFA.eval_append_singleton,
      _root_.DFA.eval_append_singleton]
    generalize ncNotOrdDFA.eval u = q
    fin_cases q <;> decide
  have hsList_mono : ∀ i j : Fin sList.length, i ≤ j → sList[i] ≤ sList[j] := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_of_lt ((_root_.List.pairwise_iff_getElem.mp hsList_pw) i j i.isLt j.isLt hlt)
  have hsList_mono_iff : ∀ i j : Fin sList.length, sList[i] ≤ sList[j] ↔ i ≤ j := by
    intro i j
    refine ⟨fun h ↦ ?_, hsList_mono i j⟩
    by_contra hlt
    have hji : j < i := lt_of_not_ge hlt
    have hsji : sList[j] < sList[i] :=
      (_root_.List.pairwise_iff_getElem.mp hsList_pw) j i j.isLt i.isLt hji
    exact not_lt_of_ge h hsji
  let idxOfS (s : σ) (hs : s ∈ sList) : Fin sList.length :=
    ⟨sList.idxOf s, _root_.List.idxOf_lt_length_iff.mpr hs⟩
  have hidx_get : ∀ s hs, sList[idxOfS s hs] = s := fun s hs ↦
    _root_.List.getElem_idxOf (_root_.List.idxOf_lt_length_iff.mpr hs)
  have hstep_mem : ∀ c : Bool, ∀ i : Fin sList.length, M.step sList[i] c ∈ sList := by
    intro c i
    obtain ⟨u, hu⟩ := (hsList_mem sList[i]).mp (_root_.List.getElem_mem i.isLt)
    exact (hsList_mem _).mpr ⟨u ++ [c], by rw [_root_.DFA.eval_append_singleton, hu]⟩
  let nextIdx (c : Bool) (i : Fin sList.length) : Fin sList.length :=
    idxOfS (M.step sList[i] c) (hstep_mem c i)
  have hnext_mono : ∀ c : Bool, Monotone (nextIdx c) := by
    intro c i j hij
    rw [← hsList_mono_iff, hidx_get _ (hstep_mem c i), hidx_get _ (hstep_mem c j)]
    exact hm c (hsList_mono i j hij)
  let w := dedupAdj (sList.map lab)
  have hw_chain : w.IsChain (· ≠ ·) := isChain_ne_dedupAdj (sList.map lab)
  have hw_all : ∀ q : Fin 4, q ∈ w := by
    intro q
    rw [mem_dedupAdj_iff, _root_.List.mem_map]
    fin_cases q
    · exact ⟨M.eval [], (hsList_mem _).mpr ⟨[], rfl⟩, hlab_eval []⟩
    · exact ⟨M.eval [false], (hsList_mem _).mpr ⟨[false], rfl⟩, hlab_eval [false]⟩
    · exact ⟨M.eval [false, true], (hsList_mem _).mpr ⟨[false, true], rfl⟩,
        hlab_eval [false, true]⟩
    · exact ⟨M.eval [true], (hsList_mem _).mpr ⟨[true], rfl⟩, hlab_eval [true]⟩
  have hta_raw : dedupAdj ((sList.map lab).map ta4) <+ sList.map lab :=
    dedupAdj_map_sublist_of_monotone_index sList lab ta4 (nextIdx false) (hnext_mono false)
      fun i ↦ by
        have hstep := (hlab_step sList[i] (_root_.List.getElem_mem i.isLt)).1
        rw [← hstep, hidx_get _ (hstep_mem false i)]
  have htb_raw : dedupAdj ((sList.map lab).map tb4) <+ sList.map lab :=
    dedupAdj_map_sublist_of_monotone_index sList lab tb4 (nextIdx true) (hnext_mono true)
      fun i ↦ by
        have hstep := (hlab_step sList[i] (_root_.List.getElem_mem i.isLt)).2
        rw [← hstep, hidx_get _ (hstep_mem true i)]
  have hta : dedupAdj (w.map ta4) <+ w := by
    rw [show dedupAdj (w.map ta4) = dedupAdj ((sList.map lab).map ta4) from
      dedupAdj_map_dedupAdj ta4 (sList.map lab)]
    exact sublist_dedupAdj_of_isChain (isChain_ne_dedupAdj _) hta_raw
  have htb : dedupAdj (w.map tb4) <+ w := by
    rw [show dedupAdj (w.map tb4) = dedupAdj ((sList.map lab).map tb4) from
      dedupAdj_map_dedupAdj tb4 (sList.map lab)]
    exact sublist_dedupAdj_of_isChain (isChain_ne_dedupAdj _) htb_raw
  exact not_exists_monotone_table ⟨w, hw_chain, hw_all, hta, htb⟩

end NCNotORD

/-- `NC \ ORD` is nonempty over `Bool` (`(a⁺bb)∗a∗` is regular and non-counting, yet not
ordered). -/
theorem exists_nc_not_ord :
    ∃ L : _root_.Language Bool, L.IsRegular ∧ IsNonCounting L ∧ ¬ IsOrdered L :=
  ⟨ncNotOrdDFA.accepts, ⟨Fin 4, inferInstance, ncNotOrdDFA, rfl⟩,
    ncNotOrdDFA_isNonCounting, not_isOrdered_ncNotOrdDFA⟩

/-- `ORD \ DEF` is nonempty over `Bool` (`a∗` is ordered yet not definite). -/
theorem exists_ord_not_def :
    ∃ L : _root_.Language Bool, IsOrdered L ∧ ¬ IsDefinite L := by
  let L : _root_.Language Bool := { w : _root_.List Bool | ∀ b ∈ w, b = false }
  let M : _root_.DFA Bool Bool :=
    { step := fun q c ↦ if q = false ∧ c = false then false else true
      start := false
      accept := {false} }
  have hM : M.accepts = L := by
    ext w
    rw [_root_.DFA.mem_accepts]
    have htrue : ∀ u : _root_.List Bool, M.evalFrom true u = true := by
      intro u
      induction u with
      | nil => rfl
      | cons c u ih => simpa [M, _root_.DFA.evalFrom_cons] using ih
    change M.evalFrom false w = false ↔ ∀ b ∈ w, b = false
    induction w with
    | nil => simp [M]
    | cons c w ih =>
      cases c
      · simpa [M, _root_.DFA.evalFrom_cons] using ih
      · rw [_root_.DFA.evalFrom_cons]
        change M.evalFrom true w = false ↔ ∀ b ∈ true :: w, b = false
        simp [htrue w]
  refine ⟨L, isOrdered_iff.mpr ⟨Bool, inferInstance, inferInstance, M, hM, fun c s₁ s₂ hs ↦ ?_⟩, ?_⟩
  · cases c <;> cases s₁ <;> cases s₂ <;> first | exact absurd hs (by decide) | decide
  · rintro ⟨A, B, hA, _, hAB⟩
    classical
    let n : ℕ := hA.toFinset.sup _root_.List.length + 1
    let w : _root_.List Bool := _root_.List.replicate n false
    have hwL : w ∈ L := fun b hb ↦ (_root_.List.mem_replicate.mp hb).2
    rw [hAB, _root_.Language.mem_add] at hwL
    rcases hwL with hwA | hwB
    · have hle : w.length ≤ hA.toFinset.sup _root_.List.length :=
        Finset.le_sup (f := _root_.List.length) (hA.mem_toFinset.mpr hwA)
      have hlen : w.length = n := _root_.List.length_replicate
      omega
    · obtain ⟨u, _, b, hb, _⟩ := _root_.Language.mem_mul.mp hwB
      have hmem : [true] ++ b ∈ L := by
        rw [hAB, _root_.Language.mem_add]
        exact Or.inr (_root_.Language.append_mem_mul (Set.mem_univ [true]) hb)
      have hfalse := hmem true (by simp)
      cases hfalse


end Language

end PaperLib
