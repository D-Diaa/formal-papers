/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic

import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Group

/-!
# Lyndon's Equation Theorem in Free Groups

This module proves Lyndon's 1959 theorem for the equation $a^2 b^2 = c^2$ (equivalently
$x^2 y^2 z^2 = 1$) in a free group `FreeGroup α`, together with uniqueness of square roots
$g^2 = h^2 \iff g = h$ and corollaries for distinct free generators, via elementary combinatorics
on reduced words.

## Main results

* `PaperLib.FreeGroup.sq_eq_sq_iff`: in any free group, $g^2 = h^2 \iff g = h$.
* `PaperLib.FreeGroup.commute_of_sq_mul_sq_mul_sq_eq_one`: if $x^2 y^2 z^2 = 1$ in a free group,
  then $x$ and $y$ commute.
* `PaperLib.FreeGroup.commute_of_sq_mul_sq_eq_sq`: if $a^2 b^2 = c^2$ in a free group, then $a$
  and $b$ commute (Lyndon's equation theorem).
* `PaperLib.FreeGroup.not_exists_sq_mul_sq_eq_sq_of_ne`: for distinct free generators $a \ne b$,
  `of a ^ 2 * of b ^ 2` is not a square in `FreeGroup α`.

## References

* Roger C. Lyndon, *The equation $a^2 b^2 = c^2$ in free groups*, Michigan Math. J. **6** (1959),
  89–95, doi:10.1307/mmj/1028998143.
* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Classics in Mathematics,
  Springer-Verlag, Berlin (2001), doi:10.1007/978-3-642-61896-3, ISBN 978-3-540-41158-1.
* Wilhelm Magnus, Abraham Karrass, and Donald Solitar, *Combinatorial Group Theory: Presentations
  of Groups in Terms of Generators and Relations*, Interscience Publishers, New York (1966).

## Tags

free group, reduced words, Lyndon's equation, square roots
-/

public section

open FreeGroup

namespace PaperLib.FreeGroup

/-! ### 1. Private Combinatorics on Reduced Words -/

section WordCombinatorics

private abbrev invLetter {α : Type*} (e : α × Bool) : α × Bool := (e.1, !e.2)

private lemma invLetter_involutive {α : Type*} (e : α × Bool) :
    invLetter (invLetter e) = e := by
  cases e with
  | mk a b => simp [invLetter]

private lemma invLetter_ne_self {α : Type*} (e : α × Bool) : invLetter e ≠ e := by
  cases e with
  | mk a b => cases b <;> simp [invLetter]

private lemma invRev_singleton {α : Type*} (e : α × Bool) :
    invRev [e] = [invLetter e] := rfl

private lemma invRev_append_singleton {α : Type*} (w : List (α × Bool)) (e : α × Bool) :
    invRev (w ++ [e]) = invLetter e :: invRev w := by
  rw [invRev_append, invRev_singleton, List.singleton_append]

private lemma invRev_cons_eq {α : Type*} (e : α × Bool) (w : List (α × Bool)) :
    invRev (e :: w) = invRev w ++ [invLetter e] := by
  rw [invRev_cons, invRev_singleton]

private lemma invRev_eq_nil_iff {α : Type*} {w : List (α × Bool)} :
    invRev w = [] ↔ w = [] := by
  constructor
  · intro h
    have hlen := congrArg List.length h
    rw [invRev_length, List.length_nil] at hlen
    exact List.eq_nil_of_length_eq_zero hlen
  · rintro rfl
    exact invRev_empty

private lemma isReduced_invRev {α : Type*} {w : List (α × Bool)} (h : IsReduced w) :
    IsReduced (invRev w) := by
  classical
  rw [isReduced_iff_reduce_eq, reduce_invRev, h.reduce_eq]

private lemma isReduced_prefix {α : Type*} {u v : List (α × Bool)} (h : IsReduced (u ++ v)) :
    IsReduced u :=
  h.infix ⟨[], v, by simp⟩

private lemma isReduced_suffix {α : Type*} {u v : List (α × Bool)} (h : IsReduced (u ++ v)) :
    IsReduced v :=
  h.infix ⟨u, [], by simp⟩

private lemma isReduced_middle {α : Type*} {u v w : List (α × Bool)}
    (h : IsReduced (u ++ v ++ w)) : IsReduced v :=
  h.infix ⟨u, w, by simp [List.append_assoc]⟩

private lemma not_isReduced_pair {α : Type*} (e : α × Bool) :
    ¬ IsReduced [e, invLetter e] := by
  intro h
  rw [isReduced_cons_cons] at h
  have := h.1 rfl
  cases e with
  | mk a b => cases b <;> simp at this

private lemma not_isReduced_pair_inv {α : Type*} (e : α × Bool) :
    ¬ IsReduced [invLetter e, e] := by
  have h := not_isReduced_pair (invLetter e)
  rwa [invLetter_involutive] at h

private lemma isReduced_append_of_ne {α : Type*} {u v : List (α × Bool)}
    (hu : IsReduced u) (hv : IsReduced v)
    (hjoin : ∀ u' e v', u = u' ++ [e] → v = invLetter e :: v' → False) :
    IsReduced (u ++ v) := by
  induction u with
  | nil => simpa using hv
  | cons a u ih =>
    cases u with
    | nil =>
      cases v with
      | nil => simp
      | cons b v' =>
        rw [List.singleton_append, isReduced_cons_cons]
        refine ⟨?_, hv⟩
        intro hab
        by_contra hne
        have hb : b = invLetter a := by
          cases a with
          | mk x bx =>
            cases b with
            | mk y by_ =>
              simp only at hab hne
              cases hab
              cases bx <;> cases by_ <;> simp_all [invLetter]
        exact hjoin [] a v' rfl (by rw [hb])
    | cons c u' =>
      rw [isReduced_cons_cons] at hu
      rw [List.cons_append, List.cons_append, isReduced_cons_cons]
      refine ⟨hu.1, ih hu.2 fun w e v' hw hv' ↦ ?_⟩
      exact hjoin (a :: w) e v' (by simp [hw]) hv'

private lemma not_isReduced_append_exists {α : Type*} {u v : List (α × Bool)}
    (hu : IsReduced u) (hv : IsReduced v) (hnot : ¬ IsReduced (u ++ v)) :
    ∃ u' e v', u = u' ++ [e] ∧ v = invLetter e :: v' := by
  by_contra h
  push Not at h
  exact hnot (isReduced_append_of_ne hu hv fun u' e v' h1 h2 ↦ h u' e v' h1 h2)

private lemma append_eq_append_of_le_left {β : Type*} {a b c d : List β}
    (h : a ++ b = c ++ d) (hle : a.length ≤ c.length) :
    ∃ m, c = a ++ m ∧ b = m ++ d := by
  rcases List.append_eq_append_iff.mp h with ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩
  · exact ⟨m, rfl, rfl⟩
  · have hm : m = [] := by
      have : (c ++ m).length ≤ c.length := hle
      rw [List.length_append] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hm
    exact ⟨[], by simp, by simp⟩

private lemma append_eq_append_of_le_right {β : Type*} {a b c d : List β}
    (h : a ++ b = c ++ d) (hle : d.length ≤ b.length) :
    ∃ m, c = a ++ m ∧ b = m ++ d := by
  have hlen : a.length + b.length = c.length + d.length := by
    simpa [List.length_append] using congrArg List.length h
  exact append_eq_append_of_le_left h (by omega)

private lemma exists_append_singleton_of_ne_nil {β : Type*} {l : List β} (h : l ≠ []) :
    ∃ m e, l = m ++ [e] := by
  rcases List.eq_nil_or_concat l with rfl | ⟨m, e, rfl⟩
  · exact absurd rfl h
  · exact ⟨m, e, List.concat_eq_append⟩

private lemma eq_nil_of_invRev_eq_self {α : Type*} {w : List (α × Bool)}
    (hred : IsReduced w) (heq : invRev w = w) : w = [] := by
  suffices ∀ n (w : List (α × Bool)), w.length = n → IsReduced w → invRev w = w → w = [] by
    exact this w.length w rfl hred heq
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen hred heq
    cases w with
    | nil => rfl
    | cons e w' =>
      cases List.eq_nil_or_concat w' with
      | inl hnil =>
        subst hnil
        rw [invRev_singleton] at heq
        exact absurd (List.cons.inj heq).1 (invLetter_ne_self e)
      | inr hcat =>
        obtain ⟨m, f, rfl⟩ := hcat
        rw [List.concat_eq_append] at heq hred hlen
        have heq' : invLetter f :: (invRev m ++ [invLetter e]) = e :: (m ++ [f]) := by
          have h0 := heq
          rw [invRev_cons_eq, invRev_append_singleton, List.cons_append] at h0
          exact h0
        have hef : invLetter f = e := (List.cons.inj heq').1
        have htail : invRev m ++ [invLetter e] = m ++ [f] := (List.cons.inj heq').2
        have hfe : f = invLetter e := by rw [← hef, invLetter_involutive]
        have hm_eq : invRev m = m := by
          rw [hfe] at htail
          exact List.append_cancel_right htail
        have hm_red : IsReduced m :=
          isReduced_middle (u := [e]) (v := m) (w := [f]) (by simpa using hred)
        have hm_len : m.length < n := by
          simp only [List.length_cons, List.length_append] at hlen
          omega
        have hm_nil : m = [] := ih m.length hm_len m rfl hm_red hm_eq
        subst hm_nil
        rw [hfe, List.nil_append] at hred
        exact absurd hred (not_isReduced_pair e)

private lemma eq_nil_of_append_eq_invRev {α : Type*} {s W c : List (α × Bool)}
    (hred : IsReduced (s ++ W ++ c)) (heq : s ++ W ++ c = c ++ invRev W ++ s) : W = [] := by
  suffices ∀ n (s W c : List (α × Bool)), s.length + c.length = n →
      IsReduced (s ++ W ++ c) → s ++ W ++ c = c ++ invRev W ++ s → W = [] by
    exact this (s.length + c.length) s W c rfl hred heq
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    -- Step 1: Handle the asymmetric case `s.length < c.length`.
    have h_lt : ∀ s W c : List (α × Bool), s.length + c.length = n → s.length < c.length →
        IsReduced (s ++ W ++ c) → s ++ W ++ c = c ++ invRev W ++ s → W = [] := by
      intro s W c hlen hsc hred heq
      by_cases hW : W = []
      · exact hW
      · by_cases hle : s.length + W.length ≤ c.length
        · have h1 : (s ++ W) ++ c = c ++ (invRev W ++ s) := by simpa [List.append_assoc] using heq
          obtain ⟨c', hc1, hc2⟩ :=
            append_eq_append_of_le_left h1 (by simpa [List.length_append] using hle)
          have hWpos : 0 < W.length := List.length_pos_of_ne_nil hW
          have hclen : c'.length < c.length := by
            have := congrArg List.length hc1
            simp only [List.length_append] at this
            omega
          have hred_c : IsReduced (s ++ W ++ c') := by
            rw [← hc1]
            exact isReduced_suffix (u := s ++ W) hred
          have heq_c : s ++ W ++ c' = c' ++ invRev W ++ s := by
            rw [← hc1, hc2, List.append_assoc]
          exact ih (s.length + c'.length) (by omega) s W c' rfl hred_c heq_c
        · have h1 : s ++ (W ++ c) = c ++ (invRev W ++ s) := by simpa [List.append_assoc] using heq
          obtain ⟨W₁, hc1, hWc⟩ := append_eq_append_of_le_left h1 (by omega)
          have hW₁_lt : W₁.length < W.length := by
            have := congrArg List.length hc1
            rw [List.length_append] at this
            omega
          have h2 : W₁ ++ (invRev W ++ s) = W ++ c := by simpa [List.append_assoc] using hWc.symm
          obtain ⟨W₂, hWsplit, hinvW⟩ := append_eq_append_of_le_left h2 (by omega)
          have hW₂_ne : W₂ ≠ [] := by
            intro hnil
            rw [hnil, List.append_nil] at hWsplit
            have := congrArg List.length hWsplit
            omega
          have hinv_eq : invRev W₂ ++ (invRev W₁ ++ s) = W₂ ++ c := by
            rw [hWsplit, invRev_append, List.append_assoc] at hinvW
            exact hinvW
          have hW₂_inv : invRev W₂ = W₂ :=
            (List.append_inj hinv_eq (invRev_length (L₁ := W₂))).1
          have hW₂_red : IsReduced W₂ := by
            have hWred : IsReduced W := isReduced_middle hred
            rw [hWsplit] at hWred
            exact isReduced_suffix hWred
          exact absurd (eq_nil_of_invRev_eq_self hW₂_red hW₂_inv) hW₂_ne
    -- Step 2: Reduce general lengths by trichotomy and `invRev` symmetry.
    intro s W c hlen hred heq
    rcases lt_trichotomy s.length c.length with hlt | heqlen | hgt
    · exact h_lt s W c hlen hlt hred heq
    · have h1 : s ++ (W ++ c) = c ++ (invRev W ++ s) := by simpa [List.append_assoc] using heq
      obtain ⟨hsc, hWc⟩ := List.append_inj h1 heqlen
      rw [hsc] at hWc
      have hWinv : invRev W = W := (List.append_cancel_right hWc).symm
      exact eq_nil_of_invRev_eq_self (isReduced_middle hred) hWinv
    · have hred' : IsReduced (invRev c ++ invRev W ++ invRev s) := by
        simpa [invRev_append, List.append_assoc] using isReduced_invRev hred
      have heq' : invRev c ++ invRev W ++ invRev s =
          invRev s ++ invRev (invRev W) ++ invRev c := by
        have h0 := congrArg invRev heq
        simpa [invRev_append, invRev_invRev, List.append_assoc] using h0
      have hlen' : (invRev c).length + (invRev s).length = n := by
        simp only [invRev_length]
        omega
      have hlt' : (invRev c).length < (invRev s).length := by
        simp only [invRev_length]
        exact hgt
      exact invRev_eq_nil_iff.mp (h_lt (invRev c) (invRev W) (invRev s) hlen' hlt' hred' heq')

/-! ### 2. Cyclically Reduced Decomposition and Squares -/

private lemma exists_cyclicallyReduced_decomp {α : Type*} {w : List (α × Bool)}
    (hred : IsReduced w) :
    ∃ u a : List (α × Bool), w = u ++ a ++ invRev u ∧ IsReduced (u ++ a ++ a ++ invRev u) := by
  suffices ∀ n (w : List (α × Bool)), w.length = n → IsReduced w →
      ∃ u a, w = u ++ a ++ invRev u ∧ IsReduced (u ++ a ++ a ++ invRev u) by
    exact this w.length w rfl hred
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen hred
    -- Step 1: If `w ++ w` is already reduced, take `u = []`.
    by_cases hcr : IsReduced (w ++ w)
    · exact ⟨[], w, by simp, by simpa using hcr⟩
    · -- Step 2: Peel a cancelling outer pair `(invLetter e, e)` and recurse on the middle word.
      obtain ⟨u', e, v', hw1, hw2⟩ := not_isReduced_append_exists hred hred hcr
      cases u' with
      | nil =>
        rw [List.nil_append] at hw1
        rw [hw1] at hw2
        exact absurd (List.cons.inj hw2).1.symm (invLetter_ne_self e)
      | cons f m =>
        have hfe : f = invLetter e := by
          rw [hw1, List.cons_append] at hw2
          exact (List.cons.inj hw2).1
        have hw : w = invLetter e :: m ++ [e] := by
          rw [hw1, hfe, List.cons_append]
        have hm_red : IsReduced m :=
          isReduced_middle (u := [invLetter e]) (v := m) (w := [e]) (by simpa [hw] using hred)
        have hm_ne : m ≠ [] := by
          intro hnil
          rw [hnil] at hw
          rw [hw] at hred
          simp at hred
        have hm_len : m.length < n := by
          rw [hw] at hlen
          simp only [List.length_cons, List.length_append] at hlen
          omega
        obtain ⟨u, a, hm_eq, hred_m2⟩ := ih m.length hm_len m rfl hm_red
        -- Step 3: Verify `a ≠ []` so `IsReduced.append_overlap` stitches the outer letters back.
        have ha_ne : a ≠ [] := by
          intro hanil
          rw [hanil, List.append_nil] at hm_eq
          cases u with
          | nil => exact hm_ne (by simpa using hm_eq)
          | cons x u₀ =>
            cases List.eq_nil_or_concat (x :: u₀) with
            | inl h => exact List.cons_ne_nil _ _ h
            | inr hcat =>
              obtain ⟨p, y, hp⟩ := hcat
              rw [List.concat_eq_append] at hp
              rw [hp, invRev_append_singleton, List.append_assoc] at hm_eq
              rw [hm_eq] at hm_red
              exact not_isReduced_pair y
                (isReduced_middle (u := p) (v := [y, invLetter y]) (w := invRev p)
                  (by simpa [List.append_assoc] using hm_red))
        refine ⟨invLetter e :: u, a, ?_, ?_⟩
        · rw [hw, hm_eq, invRev_cons_eq, invLetter_involutive]
          simp [List.append_assoc]
        · have hpre : IsReduced ([invLetter e] ++ (u ++ a)) := by
            have h0 : w = ([invLetter e] ++ (u ++ a)) ++ (invRev u ++ [e]) := by
              rw [hw, hm_eq]
              simp [List.append_assoc]
            rw [h0] at hred
            exact isReduced_prefix hred
          have hsuf : IsReduced ((a ++ invRev u) ++ [e]) := by
            have h0 : w = ([invLetter e] ++ u) ++ ((a ++ invRev u) ++ [e]) := by
              rw [hw, hm_eq]
              simp [List.append_assoc]
            rw [h0] at hred
            exact isReduced_suffix hred
          have h1 : IsReduced ([invLetter e] ++ (u ++ a) ++ (a ++ invRev u)) :=
            IsReduced.append_overlap hpre (by simpa [List.append_assoc] using hred_m2)
              (by simp [ha_ne])
          have h2 : IsReduced (([invLetter e] ++ u ++ a) ++ (a ++ invRev u) ++ [e]) :=
            IsReduced.append_overlap (by simpa [List.append_assoc] using h1) hsuf
              (by simp [ha_ne])
          simpa [invRev_cons_eq, invLetter_involutive, List.append_assoc] using h2

private lemma toWord_sq_of_decomp {α : Type*} [DecidableEq α] {g : FreeGroup α}
    {u a : List (α × Bool)}
    (hw : g.toWord = u ++ a ++ invRev u)
    (hred : IsReduced (u ++ a ++ a ++ invRev u)) :
    (g ^ 2).toWord = u ++ a ++ a ++ invRev u := by
  have hg : g = mk u * mk a * (mk u)⁻¹ := by
    rw [← mk_toWord (x := g), hw, ← mul_mk, ← mul_mk, inv_mk]
  have hsq : g ^ 2 = mk (u ++ a ++ a ++ invRev u) := by
    rw [sq, hg]
    calc (mk u * mk a * (mk u)⁻¹) * (mk u * mk a * (mk u)⁻¹)
        = mk u * mk a * mk a * (mk u)⁻¹ := by group
      _ = mk (u ++ a ++ a ++ invRev u) := by rw [inv_mk, mul_mk, mul_mk, mul_mk]
  rw [hsq, toWord_mk, hred.reduce_eq]

private lemma toWord_sq_of_cyclicallyReduced {α : Type*} [DecidableEq α] {g : FreeGroup α}
    (hcr : IsReduced (g.toWord ++ g.toWord)) :
    (g ^ 2).toWord = g.toWord ++ g.toWord := by
  rw [sq, toWord_mul, hcr.reduce_eq]

private lemma not_cyclicallyReduced_decomp_ne_nil {α : Type*} {w u a : List (α × Bool)}
    (hw : w = u ++ a ++ invRev u) (hred : IsReduced (u ++ a ++ a ++ invRev u))
    (hnot : ¬ IsReduced (w ++ w)) : u ≠ [] := by
  intro hu
  subst hu
  simp only [List.nil_append, invRev_empty, List.append_nil] at hw hred
  rw [hw] at hnot
  exact hnot hred

private lemma sq_word_nil_cons_absurd {α : Type*} {a b v : List (α × Bool)} {e : α × Bool}
    (ha : IsReduced (a ++ a)) (heq : a ++ a = e :: v ++ b ++ b ++ invRev (e :: v)) : False := by
  rw [invRev_cons_eq] at heq
  have ha_ne : a ≠ [] := by
    intro h
    rw [h] at heq
    simp [List.append_assoc] at heq
  obtain ⟨e', a₁, ha1⟩ := List.exists_cons_of_ne_nil ha_ne
  obtain ⟨a₂, f', ha2⟩ := exists_append_singleton_of_ne_nil ha_ne
  have he' : e' = e := by
    have h1 : e' :: (a₁ ++ a) = e :: (v ++ b ++ b ++ invRev v ++ [invLetter e]) := by
      rw [← List.cons_append, ← ha1]
      simpa [List.append_assoc] using heq
    exact (List.cons.inj h1).1
  have hf' : f' = invLetter e := by
    have h1 : (a ++ a₂) ++ [f'] = (e :: v ++ b ++ b ++ invRev v) ++ [invLetter e] := by
      rw [List.append_assoc, ← ha2]
      simpa [List.append_assoc] using heq
    exact (List.append_inj_right' h1 rfl |> List.cons.inj).1
  have haa : a ++ a = a₂ ++ [invLetter e, e] ++ a₁ := by
    rw [he'] at ha1
    rw [hf'] at ha2
    calc a ++ a = (a₂ ++ [invLetter e]) ++ (e :: a₁) := congrArg₂ (· ++ ·) ha2 ha1
      _ = a₂ ++ [invLetter e, e] ++ a₁ := by simp [List.append_assoc]
  rw [haa] at ha
  exact absurd (isReduced_middle ha) (not_isReduced_pair_inv e)

private lemma sq_word_eq_imp_decomp_eq {α : Type*} {u v a b : List (α × Bool)}
    (hu : IsReduced (u ++ a ++ a ++ invRev u))
    (hv : IsReduced (v ++ b ++ b ++ invRev v))
    (heq : u ++ a ++ a ++ invRev u = v ++ b ++ b ++ invRev v) :
    u = v ∧ a = b := by
  suffices ∀ n (u v a b : List (α × Bool)), u.length + v.length = n →
      IsReduced (u ++ a ++ a ++ invRev u) → IsReduced (v ++ b ++ b ++ invRev v) →
      u ++ a ++ a ++ invRev u = v ++ b ++ b ++ invRev v → u = v ∧ a = b by
    exact this (u.length + v.length) u v a b rfl hu hv heq
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v a b hlen hu hv heq
    cases u with
    | nil =>
      cases v with
      | nil =>
        -- Step 1: Both conjugators empty; compare lengths to deduce `a = b`.
        simp only [List.nil_append, invRev_empty, List.append_nil] at heq
        have hab : a.length = b.length := by
          have := congrArg List.length heq
          simp only [List.length_append] at this
          omega
        exact ⟨rfl, (List.append_inj heq hab).1⟩
      | cons e v' =>
        simp only [List.nil_append, invRev_empty, List.append_nil] at hu heq
        exact False.elim (sq_word_nil_cons_absurd hu (by simpa [List.append_assoc] using heq))
    | cons e₁ u' =>
      cases v with
      | nil =>
        simp only [List.nil_append, invRev_empty, List.append_nil] at hv heq
        exact False.elim (sq_word_nil_cons_absurd hv (by simpa [List.append_assoc] using heq.symm))
      | cons e₂ v' =>
        -- Step 2: Peel matching outer letters `e₁ = e₂` and recurse on `(u', v')`.
        rw [invRev_cons_eq] at hu hv
        rw [invRev_cons_eq, invRev_cons_eq] at heq
        have heq' : e₁ :: ((u' ++ a ++ a ++ invRev u') ++ [invLetter e₁]) =
            e₂ :: ((v' ++ b ++ b ++ invRev v') ++ [invLetter e₂]) := by
          simpa [List.append_assoc] using heq
        have he : e₁ = e₂ := (List.cons.inj heq').1
        subst he
        have hmid : u' ++ a ++ a ++ invRev u' = v' ++ b ++ b ++ invRev v' :=
          List.append_cancel_right (List.cons.inj heq').2
        have hu' : IsReduced (u' ++ a ++ a ++ invRev u') :=
          isReduced_middle (u := [e₁]) (v := u' ++ a ++ a ++ invRev u') (w := [invLetter e₁])
            (by simpa [List.append_assoc] using hu)
        have hv' : IsReduced (v' ++ b ++ b ++ invRev v') :=
          isReduced_middle (u := [e₁]) (v := v' ++ b ++ b ++ invRev v') (w := [invLetter e₁])
            (by simpa [List.append_assoc] using hv)
        have hlt : u'.length + v'.length < n := by
          simp only [List.length_cons] at hlen
          omega
        obtain ⟨huv, hab⟩ := ih (u'.length + v'.length) hlt u' v' a b rfl hu' hv' hmid
        exact ⟨by rw [huv], hab⟩

/-- In a free group, squares uniquely determine their base: $g^2 = h^2 \iff g = h$. -/
theorem sq_eq_sq_iff {α : Type*} {g h : FreeGroup α} : g ^ 2 = h ^ 2 ↔ g = h := by
  refine ⟨fun hsq ↦ ?_, fun hgh ↦ by rw [hgh]⟩
  classical
  obtain ⟨u, a, hg, hgu⟩ := exists_cyclicallyReduced_decomp (isReduced_toWord (x := g))
  obtain ⟨v, b, hh, hhv⟩ := exists_cyclicallyReduced_decomp (isReduced_toWord (x := h))
  have heq : u ++ a ++ a ++ invRev u = v ++ b ++ b ++ invRev v := by
    rw [← toWord_sq_of_decomp hg hgu, ← toWord_sq_of_decomp hh hhv, hsq]
  obtain ⟨rfl, rfl⟩ := sq_word_eq_imp_decomp_eq hgu hhv heq
  exact toWord_injective (hg.trans hh.symm)

/-! ### 3. Conjugation Length Bounds and Tripod Decomposition -/

private lemma toWord_conj_length_le_of_head {α : Type*} [DecidableEq α] {x : FreeGroup α}
    {e : α × Bool} {m : List (α × Bool)} (hx : x.toWord = e :: m) :
    ((mk [e])⁻¹ * x * mk [e]).toWord.length ≤ x.toWord.length := by
  have h1 : x = mk [e] * mk m := by
    rw [← mk_toWord (x := x), hx, ← List.singleton_append, ← mul_mk]
  have h2 : (mk [e])⁻¹ * x * mk [e] = mk (m ++ [e]) := by
    rw [h1, ← mul_mk]
    group
  rw [h2, toWord_mk, hx]
  calc (reduce (m ++ [e])).length ≤ (m ++ [e]).length := reduce.red.length_le
    _ = (e :: m).length := by simp

private lemma toWord_conj_length_le_of_last {α : Type*} [DecidableEq α] {x : FreeGroup α}
    {e : α × Bool} {m : List (α × Bool)} (hx : x.toWord = m ++ [invLetter e]) :
    ((mk [e])⁻¹ * x * mk [e]).toWord.length ≤ x.toWord.length := by
  have h1 : x = mk m * (mk [e])⁻¹ := by
    rw [← mk_toWord (x := x), hx, inv_mk, invRev_singleton, mul_mk]
  have h2 : (mk [e])⁻¹ * x * mk [e] = mk (invLetter e :: m) := by
    rw [h1, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, inv_mk, invRev_singleton, mul_mk,
      List.singleton_append]
  rw [h2, toWord_mk, hx]
  calc (reduce (invLetter e :: m)).length ≤ (invLetter e :: m).length := reduce.red.length_le
    _ = (m ++ [invLetter e]).length := by simp

private lemma toWord_conj_length_lt_of_head_last {α : Type*} [DecidableEq α] {x : FreeGroup α}
    {e : α × Bool} {m : List (α × Bool)} (hx : x.toWord = e :: m ++ [invLetter e]) :
    ((mk [e])⁻¹ * x * mk [e]).toWord.length < x.toWord.length := by
  have h1 : x = mk [e] * mk m * (mk [e])⁻¹ := by
    rw [← mk_toWord (x := x), hx, inv_mk, invRev_singleton, mul_mk, mul_mk, List.singleton_append]
  have h2 : (mk [e])⁻¹ * x * mk [e] = mk m := by
    rw [h1]
    group
  rw [h2, toWord_mk, hx]
  calc (reduce m).length ≤ m.length := reduce.red.length_le
    _ < (e :: m ++ [invLetter e]).length := by simp; omega

private lemma exists_mul_cancel_words {α : Type*} [DecidableEq α] {u v : List (α × Bool)}
    (hu : IsReduced u) (hv : IsReduced v) :
    ∃ p c d : List (α × Bool), u = p ++ c ∧ v = invRev c ++ d ∧ reduce (u ++ v) = p ++ d := by
  suffices ∀ n (u v : List (α × Bool)), u.length = n → IsReduced u → IsReduced v →
      ∃ p c d, u = p ++ c ∧ v = invRev c ++ d ∧ reduce (u ++ v) = p ++ d by
    exact this u.length u v rfl hu hv
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v hlen hu hv
    by_cases huv : IsReduced (u ++ v)
    · exact ⟨u, [], v, by simp, by simp [invRev_empty], huv.reduce_eq⟩
    · obtain ⟨u', e, v', rfl, rfl⟩ := not_isReduced_append_exists hu hv huv
      have hu' : IsReduced u' := isReduced_prefix hu
      have hv' : IsReduced v' := isReduced_suffix (u := [invLetter e]) (by simpa using hv)
      have hlt : u'.length < n := by
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      obtain ⟨p, c', d, hu'eq, hv'eq, hred'⟩ := ih u'.length hlt u' v' rfl hu' hv'
      refine ⟨p, c' ++ [e], d, ?_, ?_, ?_⟩
      · rw [hu'eq, List.append_assoc]
      · rw [invRev_append_singleton, List.cons_append, hv'eq]
      · have hmk : mk (u' ++ [e] ++ invLetter e :: v') = mk (u' ++ v') := by
          rw [← List.singleton_append (x := invLetter e), ← invRev_singleton, ← mul_mk, ← mul_mk,
            ← mul_mk, ← inv_mk, ← mul_mk]
          group
        rw [reduce.sound hmk, hred']

private lemma tripod_of_mul_mul_eq_one {α : Type*} [DecidableEq α] {X Y Z : FreeGroup α}
    (h : X * Y * Z = 1) :
    ∃ p q r : List (α × Bool),
      X.toWord = p ++ invRev q ∧ Y.toWord = q ++ invRev r ∧ Z.toWord = r ++ invRev p := by
  obtain ⟨p, c, d, hX, hY, hXY⟩ :=
    exists_mul_cancel_words (isReduced_toWord (x := X)) (isReduced_toWord (x := Y))
  have hXY_eq : X * Y = Z⁻¹ := eq_inv_of_mul_eq_one_left h
  have hZinv : invRev Z.toWord = p ++ d := by
    rw [← toWord_inv, ← hXY_eq, toWord_mul, hXY]
  refine ⟨p, invRev c, invRev d, ?_, ?_, ?_⟩
  · rw [invRev_invRev, hX]
  · rw [invRev_invRev, hY]
  · have h0 := congrArg invRev hZinv
    rw [invRev_invRev, invRev_append] at h0
    exact h0

/-! ### 4. Key Case Lemmas for Lyndon's Theorem -/

private lemma sq_word_decomp {α : Type*} {A p q : List (α × Bool)}
    (h : A ++ A = p ++ invRev q) (hle : q.length ≤ p.length) :
    ∃ s, p = s ++ invRev q ++ s := by
  have hAlen : A.length ≤ p.length := by
    have := congrArg List.length h
    simp only [List.length_append, invRev_length] at this
    omega
  obtain ⟨s, hp, hA⟩ := append_eq_append_of_le_left h hAlen
  exact ⟨s, by rw [hp, hA]⟩

private lemma not_all_cyclicallyReduced_tripod {α : Type*} {A B C p q r : List (α × Bool)}
    (hA : A ++ A = p ++ invRev q) (hB : B ++ B = q ++ invRev r) (hC : C ++ C = r ++ invRev p)
    (hr_red : IsReduced r) (hpq : q.length ≤ p.length) (hqr : r.length ≤ q.length)
    (hr_ne : r ≠ []) : False := by
  obtain ⟨s, hp1⟩ := sq_word_decomp hA hpq
  obtain ⟨u, hq1⟩ := sq_word_decomp hB hqr
  have hC' : invRev C ++ invRev C = p ++ invRev r := by
    have h0 := congrArg invRev hC
    simpa [invRev_append, invRev_invRev] using h0
  obtain ⟨e', hp2⟩ := sq_word_decomp hC' (le_trans hqr hpq)
  have hp3 : (s ++ invRev u) ++ (r ++ (invRev u ++ s)) = e' ++ (invRev r ++ e') := by
    have hqinv : invRev q = invRev u ++ r ++ invRev u := by
      rw [hq1]
      simp [invRev_append, invRev_invRev, List.append_assoc]
    have h1 : p = (s ++ invRev u) ++ (r ++ (invRev u ++ s)) := by
      rw [hp1, hqinv]
      simp [List.append_assoc]
    rw [← h1, hp2, List.append_assoc]
  have hlen : (s ++ invRev u).length = e'.length := by
    have := congrArg List.length hp3
    simp only [List.length_append, invRev_length] at this ⊢
    omega
  have htail := (List.append_inj hp3 hlen).2
  have hrinv : r = invRev r := (List.append_inj htail (invRev_length (L₁ := r)).symm).1
  exact hr_ne (eq_nil_of_invRev_eq_self hr_red hrinv.symm)

private lemma commute_of_sq_eq_append_sq {α : Type*} [DecidableEq α]
    {a : List (α × Bool)} {y z : FreeGroup α}
    (heq : a ++ a = (y ^ 2).toWord ++ (z ^ 2).toWord)
    (hle : (z ^ 2).toWord.length ≤ (y ^ 2).toWord.length) :
    y * z = z * y := by
  set Y := (y ^ 2).toWord
  set Z := (z ^ 2).toWord
  have hYred : IsReduced Y := isReduced_toWord
  have hlen_tot : a.length + a.length = Y.length + Z.length := by
    simpa [List.length_append] using congrArg List.length heq
  -- Step 1: Equal square lengths force `y ^ 2 = z ^ 2`, hence `y = z`.
  by_cases hYZ : Y.length = Z.length
  · have haY : a.length = Y.length := by omega
    obtain ⟨ha1, ha2⟩ := List.append_inj heq haY
    have hsq : y ^ 2 = z ^ 2 := toWord_injective (ha1.symm.trans ha2)
    rw [sq_eq_sq_iff.mp hsq]
  · -- Step 2: Strict length inequality gives `Y = t ++ Z ++ t` with `t ≠ []`; decompose `y, z`.
    have ha_lt : a.length < Y.length := by omega
    obtain ⟨t, hYat, hatZ⟩ := append_eq_append_of_le_left heq (by omega)
    have ht_ne : t ≠ [] := by
      intro h
      rw [h, List.append_nil] at hYat
      have := congrArg List.length hYat
      omega
    have hYtZt : Y = t ++ Z ++ t := by rw [hYat, hatZ]
    obtain ⟨v, b, hy_word, hy_red⟩ := exists_cyclicallyReduced_decomp (isReduced_toWord (x := y))
    obtain ⟨w, c, hz_word, hz_red⟩ := exists_cyclicallyReduced_decomp (isReduced_toWord (x := z))
    have hY_eq : Y = v ++ b ++ b ++ invRev v := toWord_sq_of_decomp hy_word hy_red
    have hZ_eq : Z = w ++ c ++ c ++ invRev w := toWord_sq_of_decomp hz_word hz_red
    have hhalves : (v ++ b) ++ (b ++ invRev v) = (t ++ w ++ c) ++ (c ++ invRev w ++ t) := by
      have h1 : v ++ b ++ b ++ invRev v = t ++ (w ++ c ++ c ++ invRev w) ++ t := by
        rw [← hY_eq, ← hZ_eq, hYtZt]
      simpa [List.append_assoc] using h1
    have hhalf_len : (v ++ b).length = (t ++ w ++ c).length := by
      have := congrArg List.length hhalves
      simp only [List.length_append, invRev_length] at this ⊢
      omega
    obtain ⟨heq1, heq2⟩ := List.append_inj hhalves hhalf_len
    -- Step 3: Rule out `t.length ≤ v.length` and `t₂.length < v.length` via `invRev`-palindromes.
    by_cases htv : t.length ≤ v.length
    · obtain ⟨v₁, hv1, _⟩ :=
        append_eq_append_of_le_left (by simpa [List.append_assoc] using heq1.symm) htv
      obtain ⟨v₂, _, hv2⟩ :=
        append_eq_append_of_le_right heq2 (by simpa [invRev_length] using htv)
      have hv_inv : v = invRev t ++ invRev v₂ := by
        have h0 := congrArg invRev hv2
        simpa [invRev_append, invRev_invRev] using h0
      have ht_inv : t = invRev t := by
        have hvv : t ++ v₁ = invRev t ++ invRev v₂ := hv1.symm.trans hv_inv
        exact (List.append_inj hvv (invRev_length (L₁ := t)).symm).1
      have ht_red : IsReduced t := by
        rw [hYtZt, List.append_assoc] at hYred
        exact isReduced_prefix hYred
      exact absurd (eq_nil_of_invRev_eq_self ht_red ht_inv.symm) ht_ne
    · obtain ⟨t₁, ht_eq1, hb_eq1⟩ :=
        append_eq_append_of_le_left (by simpa [List.append_assoc] using heq1) (by omega)
      obtain ⟨t₂, hb_eq2, ht_eq2⟩ :=
        append_eq_append_of_le_right heq2.symm
          (by simpa [invRev_length] using (by omega : v.length ≤ t.length))
      have htt : v ++ t₁ = t₂ ++ invRev v := ht_eq1.symm.trans ht_eq2
      by_cases hvt₂ : v.length ≤ t₂.length
      · obtain ⟨s, ht₂_s, ht₁_s⟩ := append_eq_append_of_le_left htt hvt₂
        have hb1 : b = s ++ (invRev v ++ w) ++ c := by
          rw [hb_eq1, ht₁_s]
          simp [List.append_assoc]
        have hb2 : b = c ++ invRev (invRev v ++ w) ++ s := by
          rw [hb_eq2, ht₂_s]
          simp [invRev_append, invRev_invRev, List.append_assoc]
        have hb_red : IsReduced (s ++ (invRev v ++ w) ++ c) := by
          rw [← hb1]
          exact isReduced_middle (u := v) (v := b) (w := b ++ invRev v)
            (by simpa [List.append_assoc] using hy_red)
        have hvw : invRev v ++ w = [] :=
          eq_nil_of_append_eq_invRev hb_red (hb1.symm.trans hb2)
        have hv_nil : v = [] := invRev_eq_nil_iff.mp (List.append_eq_nil_iff.mp hvw).1
        have hw_nil : w = [] := (List.append_eq_nil_iff.mp hvw).2
        subst hv_nil hw_nil
        simp only [List.nil_append, invRev_empty, List.append_nil] at hy_word hz_word hb1 hb2
        rw [← mk_toWord (x := y), ← mk_toWord (x := z), hy_word, hz_word, mul_mk, mul_mk]
        congr 1
        calc b ++ c = (c ++ s) ++ c := by rw [hb2]
          _ = c ++ (s ++ c) := List.append_assoc c s c
          _ = c ++ b := by rw [← hb1]
      · obtain ⟨o, hv_o, hinvv_o⟩ := append_eq_append_of_le_left htt.symm (by omega)
        have ho_ne : o ≠ [] := by
          intro h
          rw [h, List.append_nil] at hv_o
          have := congrArg List.length hv_o
          omega
        have hinvv_o' : invRev v = invRev o ++ invRev t₂ := by
          rw [hv_o, invRev_append]
        have ho_inv : invRev o = o :=
          (List.append_inj (hinvv_o'.symm.trans hinvv_o) (invRev_length (L₁ := o))).1
        have ho_red : IsReduced o := by
          have hv_red : IsReduced v := isReduced_prefix (by simpa [List.append_assoc] using hy_red)
          rw [hv_o] at hv_red
          exact isReduced_suffix hv_red
        exact absurd (eq_nil_of_invRev_eq_self ho_red ho_inv) ho_ne

/-! ### 5. Symmetry Reductions and Lyndon's Main Theorems -/

private lemma commute_of_cyc {α : Type*} {x y z : FreeGroup α}
    (h : x ^ 2 * y ^ 2 * z ^ 2 = 1) (hyz : y * z = z * y) : x * y = y * x := by
  have hyz2 : y ^ 2 * z ^ 2 = (y * z) ^ 2 := by
    rw [sq, sq, sq]
    calc y * y * (z * z) = y * (y * z) * z := by group
      _ = y * (z * y) * z := by rw [hyz]
      _ = (y * z) * (y * z) := by group
  have hxinv : (x⁻¹) ^ 2 = (y * z) ^ 2 := by
    rw [inv_pow, ← hyz2]
    exact eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using h) |>.symm
  have hx : x = z⁻¹ * y⁻¹ := by
    have h0 := sq_eq_sq_iff.mp hxinv
    rw [← inv_inv x, h0, mul_inv_rev]
  rw [hx]
  have hyz' : z⁻¹ * y = y * z⁻¹ := by
    calc z⁻¹ * y = z⁻¹ * (y * z) * z⁻¹ := by group
      _ = z⁻¹ * (z * y) * z⁻¹ := by rw [hyz]
      _ = y * z⁻¹ := by group
  calc z⁻¹ * y⁻¹ * y = z⁻¹ := by group
    _ = y * z⁻¹ * y⁻¹ := by rw [← hyz']; group
    _ = y * (z⁻¹ * y⁻¹) := by group

private lemma sq_mul_sq_mul_sq_cyc {α : Type*} {x y z : FreeGroup α}
    (h : x ^ 2 * y ^ 2 * z ^ 2 = 1) : y ^ 2 * z ^ 2 * x ^ 2 = 1 := by
  calc y ^ 2 * z ^ 2 * x ^ 2
      = (x ^ 2)⁻¹ * (x ^ 2 * y ^ 2 * z ^ 2) * x ^ 2 := by group
    _ = 1 := by rw [h]; group

private lemma commute_of_conj {α : Type*} {g x y : FreeGroup α}
    (h : (g⁻¹ * x * g) * (g⁻¹ * y * g) = (g⁻¹ * y * g) * (g⁻¹ * x * g)) :
    x * y = y * x := by
  have h1 : g⁻¹ * (x * y) * g = g⁻¹ * (y * x) * g := by
    calc g⁻¹ * (x * y) * g = (g⁻¹ * x * g) * (g⁻¹ * y * g) := by group
      _ = (g⁻¹ * y * g) * (g⁻¹ * x * g) := h
      _ = g⁻¹ * (y * x) * g := by group
  exact mul_left_cancel (mul_right_cancel h1)

private lemma conj_sq {α : Type*} (g w : FreeGroup α) :
    (g⁻¹ * w * g) ^ 2 = g⁻¹ * w ^ 2 * g := by
  rw [sq, sq]
  group

private lemma sq_mul_sq_mul_sq_conj {α : Type*} (g : FreeGroup α) {x y z : FreeGroup α}
    (h : x ^ 2 * y ^ 2 * z ^ 2 = 1) :
    (g⁻¹ * x * g) ^ 2 * (g⁻¹ * y * g) ^ 2 * (g⁻¹ * z * g) ^ 2 = 1 := by
  rw [conj_sq, conj_sq, conj_sq]
  calc g⁻¹ * x ^ 2 * g * (g⁻¹ * y ^ 2 * g) * (g⁻¹ * z ^ 2 * g)
      = g⁻¹ * (x ^ 2 * y ^ 2 * z ^ 2) * g := by group
    _ = 1 := by rw [h]; group

private lemma exists_sq_head_last_of_not_cr {α : Type*} [DecidableEq α] {x : FreeGroup α}
    (hnot : ¬ IsReduced (x.toWord ++ x.toWord)) :
    ∃ e : α × Bool, ∃ mid : List (α × Bool), (x ^ 2).toWord = e :: mid ++ [invLetter e] := by
  obtain ⟨u, a, hxw, hxred⟩ := exists_cyclicallyReduced_decomp (isReduced_toWord (x := x))
  have hu_ne : u ≠ [] := not_cyclicallyReduced_decomp_ne_nil hxw hxred hnot
  obtain ⟨e, u', rfl⟩ := List.exists_cons_of_ne_nil hu_ne
  refine ⟨e, u' ++ a ++ a ++ invRev u', ?_⟩
  rw [toWord_sq_of_decomp hxw hxred, invRev_cons_eq]
  simp [List.append_assoc]

private lemma conj_step_nonempty_tripod {α : Type*} [DecidableEq α]
    {x y z : FreeGroup α} {p q r : List (α × Bool)}
    (hx : (x ^ 2).toWord = p ++ invRev q) (hy : (y ^ 2).toWord = q ++ invRev r)
    (hz : (z ^ 2).toWord = r ++ invRev p)
    (hp : p ≠ []) (hq : q ≠ []) (hnot : ¬ IsReduced (x.toWord ++ x.toWord)) :
    ∃ g : FreeGroup α,
      ((g⁻¹ * x * g) ^ 2).toWord.length + ((g⁻¹ * y * g) ^ 2).toWord.length +
        ((g⁻¹ * z * g) ^ 2).toWord.length <
      (x ^ 2).toWord.length + (y ^ 2).toWord.length + (z ^ 2).toWord.length := by
  obtain ⟨e, mid, hx2⟩ := exists_sq_head_last_of_not_cr hnot
  obtain ⟨ep, p', rfl⟩ := List.exists_cons_of_ne_nil hp
  obtain ⟨eq_, q', rfl⟩ := List.exists_cons_of_ne_nil hq
  have hep : ep = e := by
    have h1 : ep :: (p' ++ invRev (eq_ :: q')) = e :: (mid ++ [invLetter e]) := by
      simpa [List.append_assoc] using hx.symm.trans hx2
    exact (List.cons.inj h1).1
  have heq_ : eq_ = e := by
    have h1 : (ep :: p' ++ invRev q') ++ [invLetter eq_] = (e :: mid) ++ [invLetter e] := by
      rw [invRev_cons_eq] at hx
      simpa [List.append_assoc] using hx.symm.trans hx2
    have hinv : invLetter eq_ = invLetter e :=
      (List.cons.inj (List.append_inj_right' h1 rfl)).1
    simpa [invLetter_involutive] using congrArg invLetter hinv
  rw [hep] at hz
  rw [heq_] at hy
  refine ⟨mk [e], ?_⟩
  rw [conj_sq, conj_sq, conj_sq]
  have h1 := toWord_conj_length_lt_of_head_last hx2
  have h2 := toWord_conj_length_le_of_head (x := y ^ 2) (e := e) (m := q' ++ invRev r)
    (by simpa [List.cons_append] using hy)
  have h3 := toWord_conj_length_le_of_last (x := z ^ 2) (e := e) (m := r ++ invRev p')
    (by rw [invRev_cons_eq] at hz; simpa [List.append_assoc] using hz)
  omega

private lemma conj_step_r_nil {α : Type*} [DecidableEq α] {x y z : FreeGroup α}
    (hy1 : y ≠ 1) (hz1 : z ≠ 1)
    (hcat : ((x⁻¹) ^ 2).toWord = (y ^ 2).toWord ++ (z ^ 2).toWord)
    (hnot : ¬ IsReduced (x⁻¹.toWord ++ x⁻¹.toWord)) :
    ∃ g : FreeGroup α,
      ((g⁻¹ * x * g) ^ 2).toWord.length + ((g⁻¹ * y * g) ^ 2).toWord.length +
        ((g⁻¹ * z * g) ^ 2).toWord.length <
      (x ^ 2).toWord.length + (y ^ 2).toWord.length + (z ^ 2).toWord.length := by
  obtain ⟨e, mid, hxinv2⟩ := exists_sq_head_last_of_not_cr hnot
  have hx2 : (x ^ 2).toWord = e :: invRev mid ++ [invLetter e] := by
    have h0 := congrArg invRev hxinv2
    rw [inv_pow, toWord_inv, invRev_invRev, invRev_append_singleton,
      invRev_cons_eq, invLetter_involutive] at h0
    simpa [List.append_assoc] using h0
  have hy2_ne : (y ^ 2).toWord ≠ [] := fun hn ↦
    hy1 (sq_eq_sq_iff.mp (by rw [one_pow]; exact toWord_eq_nil_iff.mp hn))
  have hz2_ne : (z ^ 2).toWord ≠ [] := fun hn ↦
    hz1 (sq_eq_sq_iff.mp (by rw [one_pow]; exact toWord_eq_nil_iff.mp hn))
  obtain ⟨ey, ym, hym⟩ := List.exists_cons_of_ne_nil hy2_ne
  obtain ⟨zm, ez, hzm⟩ := exists_append_singleton_of_ne_nil hz2_ne
  have hey : ey = e := by
    have h1 : ey :: (ym ++ (z ^ 2).toWord) = e :: (mid ++ [invLetter e]) := by
      rw [← List.cons_append, ← hym]
      simpa [List.append_assoc] using hcat.symm.trans hxinv2
    exact (List.cons.inj h1).1
  have hez : ez = invLetter e := by
    have h1 : ((y ^ 2).toWord ++ zm) ++ [ez] = (e :: mid) ++ [invLetter e] := by
      rw [List.append_assoc, ← hzm]
      simpa [List.append_assoc] using hcat.symm.trans hxinv2
    exact (List.cons.inj (List.append_inj_right' h1 rfl)).1
  rw [hey] at hym
  rw [hez] at hzm
  refine ⟨mk [e], ?_⟩
  rw [conj_sq, conj_sq, conj_sq]
  have h1 := toWord_conj_length_lt_of_head_last hx2
  have h2 := toWord_conj_length_le_of_head hym
  have h3 := toWord_conj_length_le_of_last hzm
  omega

/-- **Lyndon's three-squares theorem**: if $x^2 y^2 z^2 = 1$ in a free group, then $x$ and $y$
commute. -/
theorem commute_of_sq_mul_sq_mul_sq_eq_one {α : Type*} {x y z : FreeGroup α}
    (h : x ^ 2 * y ^ 2 * z ^ 2 = 1) : x * y = y * x := by
  classical
  suffices ∀ n (x y z : FreeGroup α),
      (x ^ 2).toWord.length + (y ^ 2).toWord.length + (z ^ 2).toWord.length = n →
      x ^ 2 * y ^ 2 * z ^ 2 = 1 → x * y = y * x by
    exact this _ x y z rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y z hlen h
    -- Step 1: Discharge degenerate cases where one factor is `1`.
    by_cases hx1 : x = 1
    · subst hx1; simp
    by_cases hy1 : y = 1
    · subst hy1; simp
    by_cases hz1 : z = 1
    · subst hz1
      rw [one_pow, mul_one] at h
      have hx : x = y⁻¹ := sq_eq_sq_iff.mp (by rw [inv_pow]; exact eq_inv_of_mul_eq_one_left h)
      rw [hx]; group
    -- Step 2: Handle the split case `((x⁻¹) ^ 2).toWord = (y ^ 2).toWord ++ (z ^ 2).toWord`.
    have hcase_r_nil : ∀ x y z : FreeGroup α,
        (x ^ 2).toWord.length + (y ^ 2).toWord.length + (z ^ 2).toWord.length = n →
        x ^ 2 * y ^ 2 * z ^ 2 = 1 → x ≠ 1 → y ≠ 1 → z ≠ 1 →
        ((x⁻¹) ^ 2).toWord = (y ^ 2).toWord ++ (z ^ 2).toWord → x * y = y * x := by
      intro x y z hlen h _ hy1 hz1 hcat
      by_cases hcrx : IsReduced (x⁻¹.toWord ++ x⁻¹.toWord)
      · have heq : x⁻¹.toWord ++ x⁻¹.toWord = (y ^ 2).toWord ++ (z ^ 2).toWord := by
          rw [← toWord_sq_of_cyclicallyReduced hcrx, hcat]
        by_cases hle : (z ^ 2).toWord.length ≤ (y ^ 2).toWord.length
        · exact commute_of_cyc h (commute_of_sq_eq_append_sq heq hle)
        · have heq' : (invRev x⁻¹.toWord) ++ (invRev x⁻¹.toWord) =
              ((z⁻¹) ^ 2).toWord ++ ((y⁻¹) ^ 2).toWord := by
            have h0 := congrArg invRev heq
            simpa [invRev_append, inv_pow, toWord_inv] using h0
          have hle' : ((y⁻¹) ^ 2).toWord.length ≤ ((z⁻¹) ^ 2).toWord.length := by
            simp only [inv_pow, toWord_inv, invRev_length]; omega
          have hzy_inv : z⁻¹ * y⁻¹ = y⁻¹ * z⁻¹ := commute_of_sq_eq_append_sq heq' hle'
          have hyz : y * z = z * y := by
            have h0 := congrArg Inv.inv hzy_inv
            simpa [mul_inv_rev] using h0
          exact commute_of_cyc h hyz
      · obtain ⟨g, hlt⟩ := conj_step_r_nil hy1 hz1 hcat hcrx
        exact commute_of_conj (ih _ (by omega) _ _ _ rfl (sq_mul_sq_mul_sq_conj g h))
    -- Step 3: Form the tripod decomposition of `(x ^ 2, y ^ 2, z ^ 2)` and clear empty legs.
    obtain ⟨p, q, r, hx, hy, hz⟩ := tripod_of_mul_mul_eq_one h
    by_cases hr : r = []
    · subst hr
      have hcat : ((x⁻¹) ^ 2).toWord = (y ^ 2).toWord ++ (z ^ 2).toWord := by
        rw [inv_pow, toWord_inv, hx, hy, hz]
        simp [invRev_append, invRev_invRev, invRev_empty]
      exact hcase_r_nil x y z hlen h hx1 hy1 hz1 hcat
    by_cases hp : p = []
    · subst hp
      have hcat : ((y⁻¹) ^ 2).toWord = (z ^ 2).toWord ++ (x ^ 2).toWord := by
        rw [inv_pow, toWord_inv, hx, hy, hz]
        simp [invRev_append, invRev_invRev, invRev_empty]
      exact commute_of_cyc h
        (hcase_r_nil y z x (by omega) (sq_mul_sq_mul_sq_cyc h) hy1 hz1 hx1 hcat)
    by_cases hq : q = []
    · subst hq
      have hcat : ((z⁻¹) ^ 2).toWord = (x ^ 2).toWord ++ (y ^ 2).toWord := by
        rw [inv_pow, toWord_inv, hx, hy, hz]
        simp [invRev_append, invRev_invRev, invRev_empty]
      have hzx := hcase_r_nil z x y (by omega) (sq_mul_sq_mul_sq_cyc (sq_mul_sq_mul_sq_cyc h))
        hz1 hx1 hy1 hcat
      exact commute_of_cyc h (commute_of_cyc (sq_mul_sq_mul_sq_cyc h) hzx)
    -- Step 4: For nonempty tripod legs, conjugate down if not cyclically reduced, else refute.
    by_cases hcrx : IsReduced (x.toWord ++ x.toWord)
    · by_cases hcry : IsReduced (y.toWord ++ y.toWord)
      · by_cases hcrz : IsReduced (z.toWord ++ z.toWord)
        · have hA : x.toWord ++ x.toWord = p ++ invRev q :=
            (toWord_sq_of_cyclicallyReduced hcrx).symm.trans hx
          have hB : y.toWord ++ y.toWord = q ++ invRev r :=
            (toWord_sq_of_cyclicallyReduced hcry).symm.trans hy
          have hC : z.toWord ++ z.toWord = r ++ invRev p :=
            (toWord_sq_of_cyclicallyReduced hcrz).symm.trans hz
          have hp_red : IsReduced p := isReduced_prefix (hx ▸ isReduced_toWord)
          have hq_red : IsReduced q := isReduced_prefix (hy ▸ isReduced_toWord)
          have hr_red : IsReduced r := isReduced_prefix (hz ▸ isReduced_toWord)
          have hA' : invRev x.toWord ++ invRev x.toWord = q ++ invRev p := by
            have h0 := congrArg invRev hA
            simpa [invRev_append, invRev_invRev] using h0
          have hB' : invRev y.toWord ++ invRev y.toWord = r ++ invRev q := by
            have h0 := congrArg invRev hB
            simpa [invRev_append, invRev_invRev] using h0
          have hC' : invRev z.toWord ++ invRev z.toWord = p ++ invRev r := by
            have h0 := congrArg invRev hC
            simpa [invRev_append, invRev_invRev] using h0
          rcases le_total p.length q.length with hpq | hqp
          · rcases le_total q.length r.length with hqr | hrq
            · exact False.elim (not_all_cyclicallyReduced_tripod hB' hA' hC' hp_red hqr hpq hp)
            · rcases le_total p.length r.length with hpr | hrp
              · exact False.elim (not_all_cyclicallyReduced_tripod hB hC hA hp_red hrq hpr hp)
              · exact False.elim (not_all_cyclicallyReduced_tripod hA' hC' hB' hr_red hpq hrp hr)
          · rcases le_total q.length r.length with hqr | hrq
            · rcases le_total p.length r.length with hpr | hrp
              · exact False.elim (not_all_cyclicallyReduced_tripod hC hA hB hq_red hpr hqp hq)
              · exact False.elim (not_all_cyclicallyReduced_tripod hC' hB' hA' hq_red hrp hqr hq)
            · exact False.elim (not_all_cyclicallyReduced_tripod hA hB hC hr_red hqp hrq hr)
        · obtain ⟨g, hlt⟩ := conj_step_nonempty_tripod hz hx hy hr hp hcrz
          exact commute_of_conj (ih _ (by omega) _ _ _ rfl (sq_mul_sq_mul_sq_conj g h))
      · obtain ⟨g, hlt⟩ := conj_step_nonempty_tripod hy hz hx hq hr hcry
        exact commute_of_conj (ih _ (by omega) _ _ _ rfl (sq_mul_sq_mul_sq_conj g h))
    · obtain ⟨g, hlt⟩ := conj_step_nonempty_tripod hx hy hz hp hq hcrx
      exact commute_of_conj (ih _ (by omega) _ _ _ rfl (sq_mul_sq_mul_sq_conj g h))

/-- **Lyndon's equation theorem** (1959): if $a^2 b^2 = c^2$ in a free group, then $a$ and $b$
commute. -/
theorem commute_of_sq_mul_sq_eq_sq {α : Type*} {a b c : FreeGroup α}
    (h : a ^ 2 * b ^ 2 = c ^ 2) : a * b = b * a := by
  apply commute_of_sq_mul_sq_mul_sq_eq_one (z := c⁻¹)
  rw [inv_pow, h, mul_inv_cancel]

end WordCombinatorics

/-! ### 6. Corollaries -/

section Corollaries

/-- Commuting elements $a, b$ in a free group satisfy $a^2 b^2 = (ab)^2$. -/
theorem sq_mul_sq_eq_sq_of_commute {α : Type*} {a b : FreeGroup α} (h : a * b = b * a) :
    a ^ 2 * b ^ 2 = (a * b) ^ 2 :=
  (Commute.mul_pow h 2).symm

/-- For distinct free generators $a \ne b$, the product `of a ^ 2 * of b ^ 2` is never a square
in `FreeGroup α`. -/
theorem not_exists_sq_mul_sq_eq_sq_of_ne {α : Type*} {a b : α} (hab : a ≠ b) :
    ¬ ∃ c : FreeGroup α, of a ^ 2 * of b ^ 2 = c ^ 2 := by
  rintro ⟨c, hc⟩
  exact hab (eq_of_commute_of_of (commute_of_sq_mul_sq_eq_sq hc))

/-- In the free group of rank $2$, `of 0 ^ 2 * of 1 ^ 2` is not a square. -/
theorem not_exists_sq_mul_sq_eq_sq_fin_two :
    ¬ ∃ c : FreeGroup (Fin 2), of 0 ^ 2 * of 1 ^ 2 = c ^ 2 :=
  not_exists_sq_mul_sq_eq_sq_of_ne (by decide)

end Corollaries

end PaperLib.FreeGroup
