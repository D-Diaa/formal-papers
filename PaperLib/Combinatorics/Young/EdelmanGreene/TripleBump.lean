/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Young.EdelmanGreene.RowInsert

/-!
# Coxeter--Knuth Moves, Row-Bumping Word Operator, and Braid / Second Knuth Cases

This module defines the Coxeter--Knuth relations (`EdelmanGreene.IsCK3`,
`EdelmanGreene.IsCoxeterKnuthStep`,
`EdelmanGreene.IsCoxeterKnuth`), the single-row word bumping operator (`EdelmanGreene.egBumpWord`),
and proves
preservation under adjacent braid moves (`EdelmanGreene.egBumpWord_braid`) and second Knuth moves
(`EdelmanGreene.egBumpWord_knuth₂`), together with the reduced-word commutation exclusions needed
for
Coxeter--Knuth invariance in `PaperLib.Combinatorics.Young.EdelmanGreene.CoxeterKnuth`.

## Main declarations

- `EdelmanGreene.IsCK3`, `EdelmanGreene.IsCoxeterKnuthStep`, `EdelmanGreene.IsCoxeterKnuth`: three-
  letter and
  word-level Coxeter--Knuth relations.
- `EdelmanGreene.egBumpWord`, `EdelmanGreene.foldl_egRowInsert_cons`: feeding a word through a row
  collects
  the bumped letters in order.
- `EdelmanGreene.egBumpWord_braid`, `EdelmanGreene.egBumpWord_knuth₂`: single-row invariance up to
  output-triple `IsCK3` for braid and second Knuth moves.

## References

* P. Edelman and C. Greene, *Balanced tableaux*, Adv. Math. 63 (1987), 42--99, Theorem 6.24.
-/

public section

namespace EdelmanGreene

open TauCeti

open List

/-! ### Elementary Three-Letter Coxeter--Knuth Moves -/

section CoxeterKnuthRelation

/-- Elementary three-letter Coxeter--Knuth relation on `List ℕ`: adjacent braid `[a, a+1, a] ↔
[a+1, a, a+1]` and the two Knuth moves `[x, z, y] ↔ [z, x, y]` and `[y, x, z] ↔ [y, z, x]` for
`x < y < z`. -/
inductive IsCK3 : List ℕ → List ℕ → Prop
  | braid (a : ℕ) : IsCK3 [a, a + 1, a] [a + 1, a, a + 1]
  | knuth₁ {x y z : ℕ} (hxy : x < y) (hyz : y < z) : IsCK3 [x, z, y] [z, x, y]
  | knuth₂ {x y z : ℕ} (hxy : x < y) (hyz : y < z) : IsCK3 [y, x, z] [y, z, x]
  | symm {u v : List ℕ} : IsCK3 u v → IsCK3 v u

/-- Single-step Coxeter--Knuth relation on `List (Fin (n - 1))`. -/
inductive IsCoxeterKnuthStep (n : ℕ) : List (Fin (n - 1)) → List (Fin (n - 1)) → Prop
  | braid (u v : List (Fin (n - 1))) (a : ℕ) (ha : a + 1 < n - 1) :
      IsCoxeterKnuthStep n
        (u ++ [⟨a, by omega⟩, ⟨a + 1, ha⟩, ⟨a, by omega⟩] ++ v)
        (u ++ [⟨a + 1, ha⟩, ⟨a, by omega⟩, ⟨a + 1, ha⟩] ++ v)
  | knuth₁ (u v : List (Fin (n - 1))) (x y z : Fin (n - 1)) (hxy : x < y) (hyz : y < z) :
      IsCoxeterKnuthStep n (u ++ [x, z, y] ++ v) (u ++ [z, x, y] ++ v)
  | knuth₂ (u v : List (Fin (n - 1))) (x y z : Fin (n - 1)) (hxy : x < y) (hyz : y < z) :
      IsCoxeterKnuthStep n (u ++ [y, x, z] ++ v) (u ++ [y, z, x] ++ v)
  | symm {ω₁ ω₂ : List (Fin (n - 1))} :
      IsCoxeterKnuthStep n ω₁ ω₂ → IsCoxeterKnuthStep n ω₂ ω₁

/-- **Coxeter--Knuth equivalence** on `List (Fin (n - 1))`: the equivalence closure of
`IsCoxeterKnuthStep n`. -/
@[expose]
def IsCoxeterKnuth (n : ℕ) : List (Fin (n - 1)) → List (Fin (n - 1)) → Prop :=
  Relation.EqvGen (IsCoxeterKnuthStep n)

/-- Defining equation for `EdelmanGreene.IsCoxeterKnuth`. -/
theorem isCoxeterKnuth_def (n : ℕ) (ω₁ ω₂ : List (Fin (n - 1))) :
    IsCoxeterKnuth n ω₁ ω₂ ↔ Relation.EqvGen (IsCoxeterKnuthStep n) ω₁ ω₂ := Iff.rfl

theorem isCK3_length_eq {u v : List ℕ} (h : IsCK3 u v) : u.length = v.length := by
  induction h with
  | symm _ ih => exact ih.symm
  | _ => simp

theorem isCK3_mem_iff {u v : List ℕ} (h : IsCK3 u v) : ∀ a, a ∈ u ↔ a ∈ v := by
  induction h with
  | braid a =>
    intro z
    simp only [mem_cons, mem_nil_iff, or_false]
    exact ⟨fun hz ↦ by rcases hz with rfl | rfl | rfl <;> tauto,
      fun hz ↦ by rcases hz with rfl | rfl | rfl <;> tauto⟩
  | knuth₁ _ _ =>
    intro z
    simp only [mem_cons, mem_nil_iff, or_false]
    exact ⟨fun hz ↦ by rcases hz with rfl | rfl | rfl <;> tauto,
      fun hz ↦ by rcases hz with rfl | rfl | rfl <;> tauto⟩
  | knuth₂ _ _ =>
    intro z
    simp only [mem_cons, mem_nil_iff, or_false]
    exact ⟨fun hz ↦ by rcases hz with rfl | rfl | rfl <;> tauto,
      fun hz ↦ by rcases hz with rfl | rfl | rfl <;> tauto⟩
  | symm _ ih => exact fun a ↦ (ih a).symm

theorem isCK3_bound {n : ℕ} {u v : List ℕ} (h : IsCK3 u v) (hb : ∀ a ∈ u, a < n - 1) :
    ∀ a ∈ v, a < n - 1 :=
  fun a ha ↦ hb a ((isCK3_mem_iff h a).mpr ha)

private theorem wordProd_toFinWord_comm_of_add_one_lt {n x z : ℕ} (hx : x < n - 1)
    (hz : z < n - 1) (hxz : x + 1 < z) :
    (permCoxeterSystem n).wordProd (toFinWord n [x, z]) =
      (permCoxeterSystem n).wordProd (toFinWord n [z, x]) := by
  rw [toFinWord_cons_of_lt hx, toFinWord_cons_of_lt hz, toFinWord_cons_of_lt hz,
    toFinWord_cons_of_lt hx, toFinWord_nil]
  ext i
  simp only [permCoxeterSystem_wordProd, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, Equiv.Perm.mul_apply, TauCeti.BraidGroup.val_transposition_apply]
  split_ifs <;> omega

private theorem wordProd_toFinWord_braid {n a : ℕ} (ha : a + 1 < n - 1) :
    (permCoxeterSystem n).wordProd (toFinWord n [a, a + 1, a]) =
      (permCoxeterSystem n).wordProd (toFinWord n [a + 1, a, a + 1]) := by
  have ha0 : a < n - 1 := by omega
  rw [toFinWord_cons_of_lt ha0, toFinWord_cons_of_lt ha, toFinWord_cons_of_lt ha0,
    toFinWord_cons_of_lt ha, toFinWord_cons_of_lt ha0, toFinWord_cons_of_lt ha, toFinWord_nil]
  ext i
  simp only [permCoxeterSystem_wordProd, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, Equiv.Perm.mul_apply, TauCeti.BraidGroup.val_transposition_apply]
  split_ifs <;> omega

theorem isCK3_wordProd_eq {n : ℕ} {u v : List ℕ} (h : IsCK3 u v) (hb : ∀ a ∈ u, a < n - 1) :
    (permCoxeterSystem n).wordProd (toFinWord n u) =
      (permCoxeterSystem n).wordProd (toFinWord n v) := by
  induction h with
  | braid a =>
    exact wordProd_toFinWord_braid (hb (a + 1) (by simp))
  | knuth₁ hxy hyz =>
    rename_i x y z
    have hx : x < n - 1 := hb x (by simp)
    have hz : z < n - 1 := hb z (by simp)
    rw [show ([x, z, y] : List ℕ) = [x, z] ++ [y] by rfl,
      show ([z, x, y] : List ℕ) = [z, x] ++ [y] by rfl,
      toFinWord_append, toFinWord_append,
      (permCoxeterSystem n).wordProd_append, (permCoxeterSystem n).wordProd_append,
      wordProd_toFinWord_comm_of_add_one_lt hx hz (by omega)]
  | knuth₂ hxy hyz =>
    rename_i x y z
    have hx : x < n - 1 := hb x (by simp)
    have hz : z < n - 1 := hb z (by simp)
    rw [show ([y, x, z] : List ℕ) = [y] ++ [x, z] by rfl,
      show ([y, z, x] : List ℕ) = [y] ++ [z, x] by rfl,
      toFinWord_append, toFinWord_append,
      (permCoxeterSystem n).wordProd_append, (permCoxeterSystem n).wordProd_append,
      wordProd_toFinWord_comm_of_add_one_lt hx hz (by omega)]
  | symm h' ih =>
    exact (ih (isCK3_bound h'.symm hb)).symm

end CoxeterKnuthRelation

/-! ### Row-Bumping Word Operator and Braid / Second Knuth Cases -/

section RowTripleBump

/-- Feed a list of letters sequentially through a single row `row`, returning `(outRow, bumped)`
where `bumped` collects all letters bumped out of `row` in left-to-right order. -/
def egBumpWord (ws row : List ℕ) : List ℕ × List ℕ :=
  ws.foldl (fun (acc : List ℕ × List ℕ) x ↦
    let b := egRowBump x acc.1
    (b.1, acc.2 ++ b.2.toList)) (row, [])

@[simp, grind =]
theorem egBumpWord_nil (row : List ℕ) : egBumpWord [] row = (row, []) := (rfl)

theorem egBumpWord_append_singleton (ws : List ℕ) (x : ℕ) (row : List ℕ) :
    egBumpWord (ws ++ [x]) row =
      let p := egBumpWord ws row
      let b := egRowBump x p.1
      (b.1, p.2 ++ b.2.toList) := by
  simp [egBumpWord, foldl_append]

private theorem egBumpWord_cons_aux (ws row accOut : List ℕ) :
    ws.foldl (fun (acc : List ℕ × List ℕ) z ↦
      let b := egRowBump z acc.1
      (b.1, acc.2 ++ b.2.toList)) (row, accOut) =
      let res := egBumpWord ws row
      (res.1, accOut ++ res.2) := by
  induction ws generalizing row accOut with
  | nil => simp [egBumpWord]
  | cons y ys ih =>
    rw [foldl_cons, egBumpWord, foldl_cons]
    have h1 := ih (egRowBump y row).1 (accOut ++ (egRowBump y row).2.toList)
    have h2 := ih (egRowBump y row).1 ([] ++ (egRowBump y row).2.toList)
    simp only [egBumpWord] at h1 h2
    rw [h1, h2]
    simp [append_assoc]

@[simp, grind =]
theorem egBumpWord_cons (x : ℕ) (ws row : List ℕ) :
    egBumpWord (x :: ws) row =
      let b := egRowBump x row
      let res := egBumpWord ws b.1
      (res.1, b.2.toList ++ res.2) := by
  rw [egBumpWord, foldl_cons]
  dsimp only
  rw [nil_append]
  exact egBumpWord_cons_aux ws (egRowBump x row).1 (egRowBump x row).2.toList

theorem foldl_egRowInsert_cons (ws row : List ℕ) (rows : List (List ℕ)) :
    ws.foldl (fun T x ↦ egRowInsert x T) (row :: rows) =
      (egBumpWord ws row).1 :: (egBumpWord ws row).2.foldl (fun T x ↦ egRowInsert x T) rows := by
  induction ws generalizing row rows with
  | nil => simp
  | cons x ws ih =>
    rw [foldl_cons, egBumpWord_cons]
    cases hb : (egRowBump x row).2 with
    | none =>
      rw [egRowInsert_cons_of_eq_none rows hb]
      have hrec := ih (egRowBump x row).1 rows
      simp only [hb, Option.toList_none, nil_append]
      exact hrec
    | some y =>
      rw [egRowInsert_cons_of_eq_some rows hb]
      have hrec := ih (egRowBump x row).1 (egRowInsert y rows)
      simp only [hb, Option.toList_some, singleton_append, foldl_cons]
      exact hrec

private theorem wordProd_toFinWord_comm_list {n a : ℕ} {l : List ℕ} (ha : a < n - 1)
    (hl : ∀ z ∈ l, z < n - 1) (hcomm : ∀ z ∈ l, a + 1 < z ∨ z + 1 < a) :
    (permCoxeterSystem n).wordProd (toFinWord n (a :: l)) =
      (permCoxeterSystem n).wordProd (toFinWord n (l ++ [a])) := by
  induction l with
  | nil => simp
  | cons z l ih =>
    have hz : z < n - 1 := hl z mem_cons_self
    have hzl := hcomm z mem_cons_self
    have hcomm_tail : ∀ w ∈ l, a + 1 < w ∨ w + 1 < a := fun w hw ↦ hcomm w (mem_cons_of_mem _ hw)
    have hl_tail : ∀ w ∈ l, w < n - 1 := fun w hw ↦ hl w (mem_cons_of_mem _ hw)
    have hc : (permCoxeterSystem n).wordProd (toFinWord n [a, z]) =
        (permCoxeterSystem n).wordProd (toFinWord n [z, a]) := by
      rcases hzl with hlt | hlt
      · exact wordProd_toFinWord_comm_of_add_one_lt ha hz hlt
      · exact (wordProd_toFinWord_comm_of_add_one_lt hz ha hlt).symm
    calc (permCoxeterSystem n).wordProd (toFinWord n (a :: z :: l))
        = (permCoxeterSystem n).wordProd (toFinWord n [a, z]) *
            (permCoxeterSystem n).wordProd (toFinWord n l) := by
          rw [show a :: z :: l = [a, z] ++ l by rfl, toFinWord_append,
            (permCoxeterSystem n).wordProd_append]
      _ = (permCoxeterSystem n).wordProd (toFinWord n [z, a]) *
            (permCoxeterSystem n).wordProd (toFinWord n l) := by rw [hc]
      _ = (permCoxeterSystem n).wordProd (toFinWord n [z]) *
            (permCoxeterSystem n).wordProd (toFinWord n (a :: l)) := by
          rw [show ([z, a] : List ℕ) = [z] ++ [a] by rfl,
            show a :: l = [a] ++ l by rfl, toFinWord_append, toFinWord_append,
            (permCoxeterSystem n).wordProd_append, (permCoxeterSystem n).wordProd_append, mul_assoc]
      _ = (permCoxeterSystem n).wordProd (toFinWord n [z]) *
            (permCoxeterSystem n).wordProd (toFinWord n (l ++ [a])) := by
          rw [ih hl_tail hcomm_tail]
      _ = (permCoxeterSystem n).wordProd (toFinWord n ((z :: l) ++ [a])) := by
          rw [show (z :: l) ++ [a] = [z] ++ (l ++ [a]) by rfl]
          nth_rw 2 [toFinWord_append]
          rw [(permCoxeterSystem n).wordProd_append, toFinWord_append,
            (permCoxeterSystem n).wordProd_append]

theorem isReduced_drop_suffix_ck {n : ℕ} {u v : List (Fin (n - 1))}
    (h : (permCoxeterSystem n).IsReduced (u ++ v)) : (permCoxeterSystem n).IsReduced v := by
  simpa [drop_left] using h.drop u.length

theorem isReduced_take_prefix_ck {n : ℕ} {u v : List (Fin (n - 1))}
    (h : (permCoxeterSystem n).IsReduced (u ++ v)) : (permCoxeterSystem n).IsReduced u := by
  simpa [take_left] using h.take u.length

theorem not_mem_of_not_succ_mem_ck {n a : ℕ} {row : List ℕ} (hrow : row.Pairwise (· < ·))
    (hb : ∀ z ∈ row, z < n - 1) (hred : (permCoxeterSystem n).IsReduced (toFinWord n (row ++ [a])))
    (ha1 : a + 1 ∉ row) : a ∉ row := by
  intro ha_mem
  obtain ⟨pref, suff, rfl⟩ := append_of_mem ha_mem
  have hpw := pairwise_append.mp hrow
  have hsuff_pw := (pairwise_cons.mp hpw.2.1).1
  have ha_lt : a < n - 1 := hb a (by simp)
  have hsuff_b : ∀ z ∈ suff, z < n - 1 := fun z hz ↦ hb z (by simp [hz])
  have hcomm : ∀ z ∈ suff, a + 1 < z ∨ z + 1 < a := fun z hz ↦ by
    left
    have h1 := hsuff_pw z hz
    have hne : z ≠ a + 1 := fun heq ↦ ha1 (by simp [heq ▸ hz])
    omega
  have hcomm_eq := wordProd_toFinWord_comm_list ha_lt hsuff_b hcomm
  have hcancel : (permCoxeterSystem n).wordProd (toFinWord n (pref ++ a :: suff ++ [a])) =
      (permCoxeterSystem n).wordProd (toFinWord n (pref ++ suff)) := by
    rw [append_assoc, toFinWord_append, (permCoxeterSystem n).wordProd_append]
    have hmid : (permCoxeterSystem n).wordProd (toFinWord n (a :: suff ++ [a])) =
        (permCoxeterSystem n).wordProd (toFinWord n suff) := by
      rw [show a :: suff ++ [a] = (a :: suff) ++ [a] by rfl, toFinWord_append,
        (permCoxeterSystem n).wordProd_append, hcomm_eq, toFinWord_append,
        (permCoxeterSystem n).wordProd_append, mul_assoc, toFinWord_cons_of_lt ha_lt,
        toFinWord_nil]
      have hs : (permCoxeterSystem n).wordProd [⟨a, ha_lt⟩] *
          (permCoxeterSystem n).wordProd [⟨a, ha_lt⟩] = 1 := by
        rw [permCoxeterSystem_wordProd, List.map_singleton, List.prod_singleton,
          ← permCoxeterSystem_simple]
        exact (permCoxeterSystem n).simple_mul_simple_self ⟨a, ha_lt⟩
      rw [hs, mul_one]
    rw [hmid, toFinWord_append, (permCoxeterSystem n).wordProd_append]
  have hlen_le := (permCoxeterSystem n).length_wordProd_le (toFinWord n (pref ++ suff))
  rw [← hcancel, hred.eq] at hlen_le
  have hb_ps : ∀ z ∈ pref ++ suff, z < n - 1 := fun z hz ↦ by
    rcases mem_append.mp hz with h | h <;> exact hb z (by simp [h])
  have hb_all : ∀ z ∈ pref ++ a :: suff ++ [a], z < n - 1 := fun z hz ↦ by
    rcases mem_append.mp hz with h | h
    · exact hb z h
    · simp only [mem_singleton] at h; subst h; exact ha_lt
  rw [length_toFinWord hb_ps, length_toFinWord hb_all] at hlen_le
  simp at hlen_le

private theorem not_succ_mem_of_not_succ_succ_mem {n a : ℕ} {row : List ℕ}
    (hrow : row.Pairwise (· < ·)) (hb : ∀ z ∈ row, z < n - 1)
    (ha1_lt : a + 1 < n - 1)
    (hred : (permCoxeterSystem n).IsReduced (toFinWord n (row ++ [a, a + 1, a])))
    (ha2 : a + 2 ∉ row) : a + 1 ∉ row := by
  intro ha1_mem
  obtain ⟨pref, suff, rfl⟩ := append_of_mem ha1_mem
  have hpw := pairwise_append.mp hrow
  have hsuff_pw := (pairwise_cons.mp hpw.2.1).1
  have hpref_pw : ∀ z ∈ pref, z < a + 1 := fun z hz ↦ hpw.2.2 z hz (a + 1) mem_cons_self
  have hsuff_b : ∀ z ∈ suff, z < n - 1 := fun z hz ↦ hb z (by simp [hz])
  have hcomm1 : ∀ z ∈ suff, (a + 1) + 1 < z ∨ z + 1 < a + 1 := fun z hz ↦ by
    left
    have h1 := hsuff_pw z hz
    have hne : z ≠ a + 2 := fun heq ↦ ha2 (by simp [heq ▸ hz])
    omega
  have hcomm_eq1 := wordProd_toFinWord_comm_list ha1_lt hsuff_b hcomm1
  have ha0 : a < n - 1 := by omega
  by_cases ha_in : a ∈ pref
  · obtain ⟨pref', rfl⟩ : ∃ pref', pref = pref' ++ [a] := by
      obtain ⟨p1, p2, hp⟩ := append_of_mem ha_in
      have hp2_nil : p2 = [] := by
        cases p2 with
        | nil => rfl
        | cons x xs =>
          have hpw1 := pairwise_append.mp (hp ▸ hpw.1)
          have h1 := (pairwise_cons.mp hpw1.2.1).1 x mem_cons_self
          have h2 := hpref_pw x (by rw [hp]; simp)
          omega
      subst hp2_nil
      exact ⟨p1, hp⟩
    have hcomm0 : ∀ z ∈ suff, a + 1 < z ∨ z + 1 < a := fun z hz ↦ by
      left; have := hsuff_pw z hz; omega
    have hcomm_eq0 := wordProd_toFinWord_comm_list ha0 hsuff_b hcomm0
    have heq_wp : (permCoxeterSystem n).wordProd
        (toFinWord n ((pref' ++ [a]) ++ (a + 1) :: suff ++ [a, a + 1, a])) =
        (permCoxeterSystem n).wordProd (toFinWord n (pref' ++ suff ++ [a + 1])) := by
      have hsq1 : (permCoxeterSystem n).wordProd (toFinWord n [a + 1, a + 1]) = 1 := by
        rw [toFinWord_cons_of_lt ha1_lt, toFinWord_cons_of_lt ha1_lt, toFinWord_nil,
          ← singleton_append, (permCoxeterSystem n).wordProd_append,
          permCoxeterSystem_wordProd, List.map_singleton, List.prod_singleton,
          ← permCoxeterSystem_simple]
        exact (permCoxeterSystem n).simple_mul_simple_self ⟨a + 1, ha1_lt⟩
      have hsq0 : (permCoxeterSystem n).wordProd (toFinWord n [a, a]) = 1 := by
        rw [toFinWord_cons_of_lt ha0, toFinWord_cons_of_lt ha0, toFinWord_nil,
          ← singleton_append, (permCoxeterSystem n).wordProd_append,
          permCoxeterSystem_wordProd, List.map_singleton, List.prod_singleton,
          ← permCoxeterSystem_simple]
        exact (permCoxeterSystem n).simple_mul_simple_self ⟨a, ha0⟩
      have h5 : (permCoxeterSystem n).wordProd (toFinWord n [a, a + 1, a, a + 1, a]) =
          (permCoxeterSystem n).wordProd (toFinWord n [a + 1]) := by
        calc (permCoxeterSystem n).wordProd (toFinWord n [a, a + 1, a, a + 1, a])
            = (permCoxeterSystem n).wordProd (toFinWord n [a, a + 1, a]) *
                (permCoxeterSystem n).wordProd (toFinWord n [a + 1, a]) := by
              rw [show ([a, a + 1, a, a + 1, a] : List ℕ) = [a, a + 1, a] ++ [a + 1, a] by rfl,
                toFinWord_append, (permCoxeterSystem n).wordProd_append]
          _ = (permCoxeterSystem n).wordProd (toFinWord n [a + 1, a, a + 1]) *
                (permCoxeterSystem n).wordProd (toFinWord n [a + 1, a]) := by
              rw [wordProd_toFinWord_braid ha1_lt]
          _ = (permCoxeterSystem n).wordProd (toFinWord n [a + 1, a]) *
                ((permCoxeterSystem n).wordProd (toFinWord n [a + 1, a + 1]) *
                (permCoxeterSystem n).wordProd (toFinWord n [a])) := by
              rw [show ([a + 1, a, a + 1] : List ℕ) = [a + 1, a] ++ [a + 1] by rfl,
                show ([a + 1, a] : List ℕ) = [a + 1] ++ [a] by rfl,
                toFinWord_append, toFinWord_append, (permCoxeterSystem n).wordProd_append,
                (permCoxeterSystem n).wordProd_append, mul_assoc]
              congr 1
              rw [← mul_assoc, ← (permCoxeterSystem n).wordProd_append, ← toFinWord_append]
              rfl
          _ = (permCoxeterSystem n).wordProd (toFinWord n [a + 1]) *
                (permCoxeterSystem n).wordProd (toFinWord n [a, a]) := by
              rw [hsq1, one_mul, show ([a + 1, a] : List ℕ) = [a + 1] ++ [a] by rfl,
                toFinWord_append, (permCoxeterSystem n).wordProd_append, mul_assoc,
                ← (permCoxeterSystem n).wordProd_append, ← toFinWord_append]
              rfl
          _ = (permCoxeterSystem n).wordProd (toFinWord n [a + 1]) := by
              rw [hsq0, mul_one]
      have hmid : (permCoxeterSystem n).wordProd
          (toFinWord n ([a, a + 1] ++ suff ++ [a, a + 1, a])) =
          (permCoxeterSystem n).wordProd (toFinWord n (suff ++ [a + 1])) := by
        have hstepA : (permCoxeterSystem n).wordProd (toFinWord n ([a] ++ (a + 1) :: suff)) =
            (permCoxeterSystem n).wordProd (toFinWord n ((a :: suff) ++ [a + 1])) := by
          rw [toFinWord_append, toFinWord_append, (permCoxeterSystem n).wordProd_append,
            (permCoxeterSystem n).wordProd_append, hcomm_eq1, toFinWord_append,
            (permCoxeterSystem n).wordProd_append, ← mul_assoc]
          congr 1
          rw [show a :: suff = [a] ++ suff by rfl, toFinWord_append,
            (permCoxeterSystem n).wordProd_append]
        have hstepB : (permCoxeterSystem n).wordProd (toFinWord n ((a :: suff) ++ [a + 1])) =
            (permCoxeterSystem n).wordProd (toFinWord n (suff ++ [a] ++ [a + 1])) := by
          rw [toFinWord_append, (permCoxeterSystem n).wordProd_append, hcomm_eq0,
            ← (permCoxeterSystem n).wordProd_append, ← toFinWord_append]
        calc (permCoxeterSystem n).wordProd (toFinWord n ([a, a + 1] ++ suff ++ [a, a + 1, a]))
            = (permCoxeterSystem n).wordProd (toFinWord n ([a] ++ (a + 1) :: suff)) *
                (permCoxeterSystem n).wordProd (toFinWord n [a, a + 1, a]) := by
              rw [show ([a, a + 1] ++ suff ++ [a, a + 1, a] : List ℕ) =
                  ([a] ++ (a + 1) :: suff) ++ [a, a + 1, a] by simp,
                toFinWord_append, (permCoxeterSystem n).wordProd_append]
          _ = (permCoxeterSystem n).wordProd (toFinWord n (suff ++ [a] ++ [a + 1])) *
                (permCoxeterSystem n).wordProd (toFinWord n [a, a + 1, a]) := by
              rw [hstepA, hstepB]
          _ = (permCoxeterSystem n).wordProd (toFinWord n suff) *
                (permCoxeterSystem n).wordProd (toFinWord n [a, a + 1, a, a + 1, a]) := by
              rw [show suff ++ [a] ++ [a + 1] = suff ++ [a, a + 1] by simp, toFinWord_append,
                (permCoxeterSystem n).wordProd_append, mul_assoc,
                ← (permCoxeterSystem n).wordProd_append, ← toFinWord_append]
              rfl
          _ = (permCoxeterSystem n).wordProd (toFinWord n (suff ++ [a + 1])) := by
              rw [h5, toFinWord_append, (permCoxeterSystem n).wordProd_append]
      rw [show (pref' ++ [a]) ++ (a + 1) :: suff ++ [a, a + 1, a] =
          pref' ++ ([a, a + 1] ++ suff ++ [a, a + 1, a]) by simp [append_assoc],
        toFinWord_append, (permCoxeterSystem n).wordProd_append, hmid,
        ← (permCoxeterSystem n).wordProd_append, ← toFinWord_append, append_assoc]
    have hlen_le := (permCoxeterSystem n).length_wordProd_le
      (toFinWord n (pref' ++ suff ++ [a + 1]))
    rw [← heq_wp, hred.eq] at hlen_le
    have hb1 : ∀ z ∈ pref' ++ suff ++ [a + 1], z < n - 1 := fun z hz ↦ by
      rcases mem_append.mp hz with h | h
      · rcases mem_append.mp h with h' | h'
        · exact hb z (by simp [h'])
        · exact hb z (by simp [h'])
      · simp only [mem_singleton] at h; subst h; exact ha1_lt
    have hb2 : ∀ z ∈ (pref' ++ [a]) ++ (a + 1) :: suff ++ [a, a + 1, a], z < n - 1 := fun z hz ↦ by
      rcases mem_append.mp hz with h | h
      · exact hb z h
      · rcases mem_cons.mp h with rfl | h1
        · exact ha0
        · rcases mem_cons.mp h1 with rfl | h2
          · exact ha1_lt
          · simp only [mem_singleton] at h2; subst h2; exact ha0
    rw [length_toFinWord hb1, length_toFinWord hb2] at hlen_le
    simp at hlen_le
  · have heq_wp : (permCoxeterSystem n).wordProd
        (toFinWord n (pref ++ (a + 1) :: suff ++ [a, a + 1, a])) =
        (permCoxeterSystem n).wordProd (toFinWord n (pref ++ suff ++ [a, a + 1])) := by
      have h4 : (permCoxeterSystem n).wordProd (toFinWord n [a + 1, a, a + 1, a]) =
          (permCoxeterSystem n).wordProd (toFinWord n [a, a + 1]) := by
        have hsq1 : (permCoxeterSystem n).wordProd (toFinWord n [a + 1, a + 1]) = 1 := by
          rw [toFinWord_cons_of_lt ha1_lt, toFinWord_cons_of_lt ha1_lt, toFinWord_nil,
            ← singleton_append, (permCoxeterSystem n).wordProd_append,
            permCoxeterSystem_wordProd, List.map_singleton, List.prod_singleton,
            ← permCoxeterSystem_simple]
          exact (permCoxeterSystem n).simple_mul_simple_self ⟨a + 1, ha1_lt⟩
        calc (permCoxeterSystem n).wordProd (toFinWord n [a + 1, a, a + 1, a])
            = (permCoxeterSystem n).wordProd (toFinWord n [a + 1]) *
                (permCoxeterSystem n).wordProd (toFinWord n [a, a + 1, a]) := by
              rw [show ([a + 1, a, a + 1, a] : List ℕ) = [a + 1] ++ [a, a + 1, a] by rfl,
                toFinWord_append, (permCoxeterSystem n).wordProd_append]
          _ = (permCoxeterSystem n).wordProd (toFinWord n [a + 1]) *
                (permCoxeterSystem n).wordProd (toFinWord n [a + 1, a, a + 1]) := by
              rw [wordProd_toFinWord_braid ha1_lt]
          _ = (permCoxeterSystem n).wordProd (toFinWord n [a + 1, a + 1]) *
                (permCoxeterSystem n).wordProd (toFinWord n [a, a + 1]) := by
              rw [show ([a + 1, a, a + 1] : List ℕ) = [a + 1] ++ [a, a + 1] by rfl,
                toFinWord_append, (permCoxeterSystem n).wordProd_append, ← mul_assoc,
                ← (permCoxeterSystem n).wordProd_append, ← toFinWord_append]
              rfl
          _ = (permCoxeterSystem n).wordProd (toFinWord n [a, a + 1]) := by
              rw [hsq1, one_mul]
      rw [append_assoc, toFinWord_append, (permCoxeterSystem n).wordProd_append]
      have hmid : (permCoxeterSystem n).wordProd (toFinWord n ((a + 1) :: suff ++ [a, a + 1, a])) =
          (permCoxeterSystem n).wordProd (toFinWord n (suff ++ [a, a + 1])) := by
        rw [show (a + 1) :: suff ++ [a, a + 1, a] = ((a + 1) :: suff) ++ [a, a + 1, a] by rfl,
          toFinWord_append, (permCoxeterSystem n).wordProd_append, hcomm_eq1, toFinWord_append,
          (permCoxeterSystem n).wordProd_append, mul_assoc,
          ← (permCoxeterSystem n).wordProd_append, ← toFinWord_append,
          show [a + 1] ++ [a, a + 1, a] = [a + 1, a, a + 1, a] by rfl, h4,
          ← (permCoxeterSystem n).wordProd_append, ← toFinWord_append]
      rw [hmid, ← (permCoxeterSystem n).wordProd_append, ← toFinWord_append, append_assoc]
    have hlen_le := (permCoxeterSystem n).length_wordProd_le
      (toFinWord n (pref ++ suff ++ [a, a + 1]))
    rw [← heq_wp, hred.eq] at hlen_le
    have hb1 : ∀ z ∈ pref ++ suff ++ [a, a + 1], z < n - 1 := fun z hz ↦ by
      rcases mem_append.mp hz with h | h
      · rcases mem_append.mp h with h' | h'
        · exact hb z (by simp [h'])
        · exact hb z (by simp [h'])
      · rcases mem_cons.mp h with rfl | h'
        · exact ha0
        · simp only [mem_singleton] at h'; subst h'; exact ha1_lt
    have hb2 : ∀ z ∈ pref ++ (a + 1) :: suff ++ [a, a + 1, a], z < n - 1 := fun z hz ↦ by
      rcases mem_append.mp hz with h | h
      · exact hb z h
      · rcases mem_cons.mp h with rfl | h1
        · exact ha0
        · rcases mem_cons.mp h1 with rfl | h2
          · exact ha1_lt
          · simp only [mem_singleton] at h2; subst h2; exact ha0
    rw [length_toFinWord hb1, length_toFinWord hb2] at hlen_le
    simp at hlen_le

theorem egRowBump_cases_ck (x : ℕ) (row : List ℕ) :
    ((∀ z ∈ row, z ≤ x) ∧ egRowBump x row = (row ++ [x], none)) ∨
      ∃ before after y, row = before ++ y :: after ∧ (∀ z ∈ before, z ≤ x) ∧ x < y ∧
        egRowBump x row = (if y = x + 1 ∧ x ∈ row then row else before ++ x :: after, some y) := by
  by_cases h : ∀ z ∈ row, z ≤ x
  · exact Or.inl ⟨h, egRowBump_of_forall_le x row h⟩
  · have hne : (egRowBump x row).2 ≠ none := by
      rw [ne_eq, egRowBump_snd_eq_none_iff]
      exact h
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
    have hpair : egRowBump x row = ((egRowBump x row).1, some y) := Prod.ext rfl hy
    obtain ⟨before, after, hrow, hpre, hxy, hres⟩ :=
      (egRowBump_eq_some_iff x y row (egRowBump x row).1).mp hpair
    exact Or.inr ⟨before, after, y, hrow, hpre, hxy, by rw [hpair, hres]⟩

theorem mem_egRowBump_self_ck (x : ℕ) (row : List ℕ) : x ∈ (egRowBump x row).1 := by
  rcases egRowBump_cases_ck x row with ⟨_, heq⟩ | ⟨before, after, y, hrow, _, _, heq⟩
  · rw [heq]; simp
  · rw [heq]
    split_ifs with hc
    · exact hc.2
    · simp

theorem egBumpWord_braid {n a : ℕ} {row : List ℕ} (hrow : row.Pairwise (· < ·))
    (hb : ∀ z ∈ row, z < n - 1) (ha1 : a + 1 < n - 1)
    (hred : (permCoxeterSystem n).IsReduced (toFinWord n (row ++ [a, a + 1, a]))) :
    (egBumpWord [a, a + 1, a] row).1 = (egBumpWord [a + 1, a, a + 1] row).1 ∧
      ((egBumpWord [a, a + 1, a] row).2 = (egBumpWord [a + 1, a, a + 1] row).2 ∨
        IsCK3 (egBumpWord [a, a + 1, a] row).2 (egBumpWord [a + 1, a, a + 1] row).2) := by
  have ha0 : a < n - 1 := by omega
  have hred_a : (permCoxeterSystem n).IsReduced (toFinWord n (row ++ [a])) := by
    rw [show row ++ [a, a + 1, a] = (row ++ [a]) ++ [a + 1, a] by simp, toFinWord_append] at hred
    exact isReduced_take_prefix_ck hred
  rcases egRowBump_cases_ck a row with
      ⟨hle_a, hba⟩ | ⟨before, after, y, hrow_eq, hpre, hay, hba⟩
  · have ha1_not : a + 1 ∉ row := fun hm ↦ by have := hle_a (a + 1) hm; omega
    have ha_not : a ∉ row := not_mem_of_not_succ_mem_ck hrow hb hred_a ha1_not
    have hlt_a : ∀ z ∈ row, z < a := fun z hz ↦
      lt_of_le_of_ne (hle_a z hz) (fun hza ↦ ha_not (hza ▸ hz))
    have hle_a1 : ∀ z ∈ row, z ≤ a + 1 := fun z hz ↦ (hlt_a z hz).le.trans (Nat.le_succ a)
    have hb_a : egRowBump a row = (row ++ [a], none) := hba
    have hb_a_a1 : egRowBump (a + 1) (row ++ [a]) = (row ++ [a, a + 1], none) := by
      simpa [append_assoc] using egRowBump_of_forall_le (a + 1) (row ++ [a]) fun z hz ↦ by
        rcases mem_append.mp hz with h | h
        · exact hle_a1 z h
        · simp at h; omega
    have hb_a_a1_a : egRowBump a (row ++ [a, a + 1]) = (row ++ [a, a + 1], some (a + 1)) := by
      refine (egRowBump_eq_some_iff a (a + 1) (row ++ [a, a + 1]) (row ++ [a, a + 1])).mpr
        ⟨row ++ [a], [], by simp, fun z hz ↦ ?_, Nat.lt_succ_self a, ?_⟩
      · rcases mem_append.mp hz with h | h
        · exact (hlt_a z h).le
        · simp at h; omega
      · simp
    have hb_a1 : egRowBump (a + 1) row = (row ++ [a + 1], none) :=
      egRowBump_of_forall_le (a + 1) row hle_a1
    have hb_a1_a : egRowBump a (row ++ [a + 1]) = (row ++ [a], some (a + 1)) := by
      refine (egRowBump_eq_some_iff a (a + 1) (row ++ [a + 1]) (row ++ [a])).mpr
        ⟨row, [], rfl, fun z hz ↦ (hlt_a z hz).le, Nat.lt_succ_self a, ?_⟩
      simp [ha_not]
    refine ⟨?_, ?_⟩
    · simp only [egBumpWord_cons, egBumpWord_nil, hb_a, hb_a_a1, hb_a_a1_a, hb_a1, hb_a1_a]
    · simp only [egBumpWord_cons, egBumpWord_nil, hb_a, hb_a_a1, hb_a_a1_a, hb_a1, hb_a1_a,
        Option.toList_none, Option.toList_some, nil_append, append_nil]
      exact Or.inl trivial
  · subst hrow_eq
    have hpw_split := pairwise_append.mp hrow
    have hpre_lt : ∀ z ∈ before, z < y := fun z hz ↦ hpw_split.2.2 z hz y mem_cons_self
    have hafter_gt : ∀ z ∈ after, y < z := (pairwise_cons.mp hpw_split.2.1).1
    have hafter_pw : after.Pairwise (· < ·) := (pairwise_cons.mp hpw_split.2.1).2
    by_cases hy_eq : y = a + 1
    · subst hy_eq
      have ha2_in : a + 2 ∈ before ++ (a + 1) :: after := by
        by_contra ha2_not
        exact not_succ_mem_of_not_succ_succ_mem hrow hb ha1 hred ha2_not (by simp)
      have ha2_mem_after : a + 2 ∈ after := by
        rcases mem_append.mp ha2_in with h | h
        · exact absurd (hpre_lt (a + 2) h) (by omega)
        · rcases mem_cons.mp h with h' | h'
          · omega
          · exact h'
      obtain ⟨suff, rfl⟩ : ∃ suff, after = (a + 2) :: suff := by
        cases h_after : after with
        | nil => rw [h_after] at ha2_mem_after; simp at ha2_mem_after
        | cons z suff =>
          rw [h_after] at ha2_mem_after hafter_gt hafter_pw
          rcases mem_cons.mp ha2_mem_after with rfl | hz
          · exact ⟨suff, rfl⟩
          · have h1 := hafter_gt z mem_cons_self
            have h2 := (pairwise_cons.mp hafter_pw).1 (a + 2) hz
            omega
      by_cases ha_in : a ∈ before ++ (a + 1) :: (a + 2) :: suff
      · have hba_eq : egRowBump a (before ++ (a + 1) :: (a + 2) :: suff) =
            (before ++ (a + 1) :: (a + 2) :: suff, some (a + 1)) := by
          rw [hba]; simp [ha_in]
        have hb1_eq : egRowBump (a + 1) (before ++ (a + 1) :: (a + 2) :: suff) =
            (before ++ (a + 1) :: (a + 2) :: suff, some (a + 2)) :=
          (egRowBump_eq_some_iff (a + 1) (a + 2) _ _).mpr
            ⟨before ++ [a + 1], suff, by simp, fun z hz ↦ by
              rcases mem_append.mp hz with h | h
              · exact (hpre z h).trans (Nat.le_succ a)
              · simp at h; omega,
             Nat.lt_succ_self (a + 1), by simp⟩
        refine ⟨?_, ?_⟩
        · simp only [egBumpWord_cons, egBumpWord_nil, hba_eq, hb1_eq]
        · simp only [egBumpWord_cons, egBumpWord_nil, hba_eq, hb1_eq, Option.toList_some,
            append_nil]
          exact Or.inr (IsCK3.braid (a + 1))
      · have hba_eq : egRowBump a (before ++ (a + 1) :: (a + 2) :: suff) =
            (before ++ a :: (a + 2) :: suff, some (a + 1)) := by
          rw [hba]; simp [ha_in]
        have ha1_not_bs : a + 1 ∉ before ++ a :: (a + 2) :: suff := by
          intro hm
          rcases mem_append.mp hm with h | h
          · exact absurd (hpre (a + 1) h) (by omega)
          · rcases mem_cons.mp h with h1 | h2
            · omega
            · rcases mem_cons.mp h2 with h3 | h4
              · omega
              · have := hafter_gt (a + 1) (mem_cons_of_mem _ h4); omega
        have hb_a1 : egRowBump (a + 1) (before ++ a :: (a + 2) :: suff) =
            (before ++ a :: (a + 1) :: suff, some (a + 2)) :=
          (egRowBump_eq_some_iff (a + 1) (a + 2) _ _).mpr
            ⟨before ++ [a], suff, by simp, fun z hz ↦ by
              rcases mem_append.mp hz with h | h
              · exact (hpre z h).trans (Nat.le_succ a)
              · simp at h; omega,
             Nat.lt_succ_self (a + 1), by simp [ha1_not_bs]⟩
        have hb_a2 : egRowBump a (before ++ a :: (a + 1) :: suff) =
            (before ++ a :: (a + 1) :: suff, some (a + 1)) :=
          (egRowBump_eq_some_iff a (a + 1) _ _).mpr
            ⟨before ++ [a], suff, by simp, fun z hz ↦ by
              rcases mem_append.mp hz with h | h
              · exact hpre z h
              · simp at h; omega,
             Nat.lt_succ_self a, by simp⟩
        have hc1 : egRowBump (a + 1) (before ++ (a + 1) :: (a + 2) :: suff) =
            (before ++ (a + 1) :: (a + 2) :: suff, some (a + 2)) :=
          (egRowBump_eq_some_iff (a + 1) (a + 2) _ _).mpr
            ⟨before ++ [a + 1], suff, by simp, fun z hz ↦ by
              rcases mem_append.mp hz with h | h
              · exact (hpre z h).trans (Nat.le_succ a)
              · simp at h; omega,
             Nat.lt_succ_self (a + 1), by simp⟩
        refine ⟨?_, ?_⟩
        · simp only [egBumpWord_cons, egBumpWord_nil, hba_eq, hb_a1, hb_a2, hc1]
        · simp only [egBumpWord_cons, egBumpWord_nil, hba_eq, hb_a1, hb_a2, hc1,
            Option.toList_some, append_nil]
          exact Or.inr (IsCK3.braid (a + 1))
    · have hy_ge : a + 2 ≤ y := by omega
      have ha1_not : a + 1 ∉ before ++ y :: after := by
        intro hm
        rcases mem_append.mp hm with h | h
        · exact absurd (hpre (a + 1) h) (by omega)
        · rcases mem_cons.mp h with h' | h'
          · exact hy_eq h'.symm
          · have := hafter_gt (a + 1) h'; omega
      have ha_not : a ∉ before ++ y :: after := not_mem_of_not_succ_mem_ck hrow hb hred_a ha1_not
      have hba_eq : egRowBump a (before ++ y :: after) = (before ++ a :: after, some y) := by
        rw [hba]; simp [hy_eq]
      have hc1 : egRowBump (a + 1) (before ++ y :: after) = (before ++ (a + 1) :: after, some y) :=
        (egRowBump_eq_some_iff (a + 1) y _ _).mpr
          ⟨before, after, rfl, fun z hz ↦ (hpre z hz).trans (Nat.le_succ a), by omega, by
            simp [ha1_not]⟩
      have ha_not_after : a ∉ before ++ (a + 1) :: after := by
        intro hm
        rcases mem_append.mp hm with h | h
        · exact ha_not (mem_append_left _ h)
        · rcases mem_cons.mp h with h' | h'
          · omega
          · exact absurd (hafter_gt a h') (by omega)
      have hc2 : egRowBump a (before ++ (a + 1) :: after) =
          (before ++ a :: after, some (a + 1)) :=
        (egRowBump_eq_some_iff a (a + 1) _ _).mpr
          ⟨before, after, rfl, hpre, Nat.lt_succ_self a, by simp [ha_not_after]⟩
      cases after with
      | nil =>
        have hb2 : egRowBump (a + 1) (before ++ [a]) = (before ++ [a, a + 1], none) := by
          simpa [append_assoc] using egRowBump_of_forall_le (a + 1) (before ++ [a]) fun z hz ↦ by
            rcases mem_append.mp hz with h | h
            · exact (hpre z h).trans (Nat.le_succ a)
            · simp at h; omega
        have hb3 : egRowBump a (before ++ [a, a + 1]) = (before ++ [a, a + 1], some (a + 1)) := by
          refine (egRowBump_eq_some_iff a (a + 1) (before ++ [a, a + 1])
            (before ++ [a, a + 1])).mpr ⟨before ++ [a], [], by simp, fun z hz ↦ ?_,
              Nat.lt_succ_self a, by simp⟩
          rcases mem_append.mp hz with h | h
          · exact hpre z h
          · simp at h; omega
        refine ⟨?_, ?_⟩
        · simp only [egBumpWord_cons, egBumpWord_nil, hba_eq, hb2, hb3, hc1, hc2]
        · simp only [egBumpWord_cons, egBumpWord_nil, hba_eq, hb2, hb3, hc1, hc2,
            Option.toList_some, Option.toList_none, nil_append, append_nil]
          exact Or.inl trivial
      | cons w suff =>
        have hyw : y < w := hafter_gt w mem_cons_self
        have hb2 : egRowBump (a + 1) (before ++ a :: w :: suff) =
            (before ++ a :: (a + 1) :: suff, some w) :=
          (egRowBump_eq_some_iff (a + 1) w _ _).mpr
            ⟨before ++ [a], suff, by simp, fun z hz ↦ by
              rcases mem_append.mp hz with h | h
              · exact (hpre z h).trans (Nat.le_succ a)
              · simp at h; omega,
             by omega, by
              have hne : w ≠ a + 1 + 1 := by omega
              simp [hne]⟩
        have hb3 : egRowBump a (before ++ a :: (a + 1) :: suff) =
            (before ++ a :: (a + 1) :: suff, some (a + 1)) :=
          (egRowBump_eq_some_iff a (a + 1) _ _).mpr
            ⟨before ++ [a], suff, by simp, fun z hz ↦ by
              rcases mem_append.mp hz with h | h
              · exact hpre z h
              · simp at h; omega,
             Nat.lt_succ_self a, by simp⟩
        refine ⟨?_, ?_⟩
        · simp only [egBumpWord_cons, egBumpWord_nil, hba_eq, hb2, hb3, hc1, hc2]
        · simp only [egBumpWord_cons, egBumpWord_nil, hba_eq, hb2, hb3, hc1, hc2,
            Option.toList_some, append_nil]
          exact Or.inr (IsCK3.knuth₂ (by omega : a + 1 < y) hyw).symm

theorem egRowBump_append_right_of_exists_lt_ck {x bx : ℕ} {L R L' : List ℕ}
    (hL : egRowBump x L = (L', some bx)) (hR : ∀ w ∈ R, x < w) :
    egRowBump x (L ++ R) = (L' ++ R, some bx) := by
  obtain ⟨before, after, hrow, hpre, hbx, hres⟩ := (egRowBump_eq_some_iff x bx L L').mp hL
  refine (egRowBump_eq_some_iff x bx (L ++ R) (L' ++ R)).mpr
    ⟨before, after ++ R, by simp [hrow, append_assoc], hpre, hbx, ?_⟩
  have hmem : x ∈ L ++ R ↔ x ∈ L := by
    simp only [mem_append, or_iff_left_iff_imp]
    intro hxR
    exact absurd (hR x hxR) (lt_irrefl x)
  by_cases hxL : x ∈ L <;> by_cases hbx1 : bx = x + 1
  · have hxLR : x ∈ L ++ R := hmem.mpr hxL
    simp only [hres, hbx1, hxL, hxLR, and_self, ↓reduceIte]
  · have hxLR : x ∈ L ++ R := hmem.mpr hxL
    simp only [hres, hbx1, false_and, ↓reduceIte, append_assoc, cons_append]
  · have hxLR : x ∉ L ++ R := mt hmem.mp hxL
    simp only [hres, hbx1, hxL, hxLR, and_false, ↓reduceIte, append_assoc, cons_append]
  · have hxLR : x ∉ L ++ R := mt hmem.mp hxL
    simp only [hres, hbx1, false_and, ↓reduceIte, append_assoc, cons_append]

theorem egRowBump_append_left_of_forall_lt_ck {z : ℕ} {L R : List ℕ}
    (hL : ∀ w ∈ L, w < z) :
    egRowBump z (L ++ R) = (L ++ (egRowBump z R).1, (egRowBump z R).2) := by
  rcases egRowBump_cases_ck z R with ⟨hle, hR⟩ | ⟨before, after, bz, hrow, hpre, hbz, hR⟩
  · have hall : ∀ w ∈ L ++ R, w ≤ z := fun w hw ↦ by
      rcases mem_append.mp hw with h | h
      · exact (hL w h).le
      · exact hle w h
    rw [egRowBump_of_forall_le z (L ++ R) hall, hR]
    simp [append_assoc]
  · have hmem : z ∈ L ++ R ↔ z ∈ R := by
      simp only [mem_append, or_iff_right_iff_imp]
      intro hzL
      exact absurd (hL z hzL) (lt_irrefl z)
    have hpre' : ∀ w ∈ L ++ before, w ≤ z := fun w hw ↦ by
      rcases mem_append.mp hw with h | h
      · exact (hL w h).le
      · exact hpre w h
    have hres : egRowBump z (L ++ R) =
        (if bz = z + 1 ∧ z ∈ L ++ R then L ++ R else (L ++ before) ++ z :: after, some bz) :=
      (egRowBump_eq_some_iff z bz (L ++ R) _).mpr
        ⟨L ++ before, after, by simp [hrow, append_assoc], hpre', hbz, rfl⟩
    rw [hres, hR]
    by_cases hzR : z ∈ R <;> by_cases hbz1 : bz = z + 1
    · have hzLR : z ∈ L ++ R := hmem.mpr hzR
      simp only [hzLR, hzR, hbz1, and_self, ↓reduceIte]
    · have hzLR : z ∈ L ++ R := hmem.mpr hzR
      simp only [hbz1, false_and, ↓reduceIte, append_assoc]
    · have hzLR : z ∉ L ++ R := mt hmem.mp hzR
      simp only [hzLR, hzR, hbz1, and_false, ↓reduceIte, append_assoc]
    · have hzLR : z ∉ L ++ R := mt hmem.mp hzR
      simp only [hbz1, false_and, ↓reduceIte, append_assoc]

theorem bx_lt_by_of_egRowBump_ck {x y by_ bx : ℕ} {row rx : List ℕ}
    (hrow : row.Pairwise (· < ·)) (hxy : x < y)
    (hx : egRowBump x row = (rx, some bx)) (hy : (egRowBump y rx).2 = some by_) :
    bx < by_ := by
  obtain ⟨before, after, hrow_eq, hpre, hbx, hres⟩ := (egRowBump_eq_some_iff x bx row rx).mp hx
  have hby_mem : by_ ∈ rx := mem_of_egRowBump_snd_eq_some hy
  have hy_by : y < by_ := lt_of_egRowBump_snd_eq_some hy
  by_cases hc : bx = x + 1 ∧ x ∈ row
  · have hrx_eq : rx = row := by rw [hres]; simp [hc]
    rw [hrx_eq] at hby_mem
    have : bx ≤ y := by omega
    exact this.trans_lt hy_by
  · have hrx_eq : rx = before ++ x :: after := by rw [hres]; simp [hc]
    rw [hrx_eq] at hby_mem
    rcases mem_append.mp hby_mem with h | h
    · exact absurd (hpre by_ h) (not_le.mpr (hxy.trans hy_by))
    · rcases mem_cons.mp h with rfl | h_after
      · omega
      · have hpw := pairwise_append.mp (hrow_eq ▸ hrow)
        exact (pairwise_cons.mp hpw.2.1).1 by_ h_after

theorem egBumpWord_knuth₂ {n x y z : ℕ} {row : List ℕ} (hrow : row.Pairwise (· < ·))
    (hb : ∀ w ∈ row, w < n - 1) (hx : x < n - 1) (hy : y < n - 1) (hz : z < n - 1)
    (hxy : x < y) (hyz : y < z)
    (hred : (permCoxeterSystem n).IsReduced (toFinWord n (row ++ [y, x, z]))) :
    (egBumpWord [y, x, z] row).1 = (egBumpWord [y, z, x] row).1 ∧
      ((egBumpWord [y, x, z] row).2 = (egBumpWord [y, z, x] row).2 ∨
        IsCK3 (egBumpWord [y, x, z] row).2 (egBumpWord [y, z, x] row).2) := by
  have hred_y : (permCoxeterSystem n).IsReduced (toFinWord n (row ++ [y])) := by
    rw [show row ++ [y, x, z] = (row ++ [y]) ++ [x, z] by simp, toFinWord_append] at hred
    exact isReduced_take_prefix_ck hred
  have hred_yzx : (permCoxeterSystem n).IsReduced (toFinWord n (row ++ [y, z, x])) := by
    refine isReduced_of_wordProd_eq_of_length_eq (permCoxeterSystem n) hred ?_ ?_
    · rw [toFinWord_append, toFinWord_append, (permCoxeterSystem n).wordProd_append,
        (permCoxeterSystem n).wordProd_append, isCK3_wordProd_eq (IsCK3.knuth₂ hxy hyz)
          (fun w hw ↦ by
            simp only [mem_cons, mem_nil_iff, or_false] at hw
            rcases hw with rfl | rfl | rfl <;> assumption)]
    · have hb1 : ∀ w ∈ row ++ [y, x, z], w < n - 1 := fun w hw ↦ by
        rcases mem_append.mp hw with h | h
        · exact hb w h
        · simp only [mem_cons, mem_nil_iff, or_false] at h
          rcases h with rfl | rfl | rfl <;> assumption
      have hb2 : ∀ w ∈ row ++ [y, z, x], w < n - 1 := fun w hw ↦ by
        rcases mem_append.mp hw with h | h
        · exact hb w h
        · simp only [mem_cons, mem_nil_iff, or_false] at h
          rcases h with rfl | rfl | rfl <;> assumption
      rw [length_toFinWord hb1, length_toFinWord hb2]; simp
  let ry := (egRowBump y row).1
  have hy_mem : y ∈ ry := mem_egRowBump_self_ck y row
  have hry_pw : ry.Pairwise (· < ·) := pairwise_lt_egRowBump_of_isReduced hy hrow hb hred_y
  have hry_b : ∀ w ∈ ry, w < n - 1 := fun w hw ↦ by
    rcases mem_egRowBump_fst_subset hw with rfl | h
    · exact hy
    · exact hb w h
  have hred_ry_z : (permCoxeterSystem n).IsReduced (toFinWord n (ry ++ [z])) := by
    have hred_yz : (permCoxeterSystem n).IsReduced (toFinWord n (row ++ [y] ++ [z])) := by
      rw [show row ++ [y, z, x] = (row ++ [y] ++ [z]) ++ [x] by simp, toFinWord_append] at hred_yzx
      exact isReduced_take_prefix_ck hred_yzx
    cases hoy : (egRowBump y row).2 with
    | none =>
      have heq := egRowBump_of_forall_le y row ((egRowBump_snd_eq_none_iff y row).mp hoy)
      have hry_eq : ry = row ++ [y] := by dsimp [ry]; rw [heq]
      rwa [hry_eq]
    | some by_ =>
      have hwp := wordProd_toFinWord_cons_egRowBump hy hrow hb hoy
      have hlen := length_egRowBump y row
      rw [hoy] at hlen
      have hred_by : (permCoxeterSystem n).IsReduced (toFinWord n (by_ :: ry ++ [z])) := by
        refine isReduced_of_wordProd_eq_of_length_eq (permCoxeterSystem n) hred_yz ?_ ?_
        · rw [toFinWord_append, toFinWord_append, (permCoxeterSystem n).wordProd_append,
            (permCoxeterSystem n).wordProd_append, hwp]
        · have hb1 : ∀ w ∈ row ++ [y] ++ [z], w < n - 1 := fun w hw ↦ by
            rcases mem_append.mp hw with h | h
            · rcases mem_append.mp h with h' | h'
              · exact hb w h'
              · simp only [mem_singleton] at h'; subst h'; exact hy
            · simp only [mem_singleton] at h; subst h; exact hz
          have hb2 : ∀ w ∈ by_ :: ry ++ [z], w < n - 1 := fun w hw ↦ by
            rcases mem_append.mp hw with h | h
            · rcases mem_cons.mp h with rfl | h'
              · exact hb _ (mem_of_egRowBump_snd_eq_some hoy)
              · exact hry_b w h'
            · simp only [mem_singleton] at h; subst h; exact hz
          change ry.length + (Option.some by_).toList.length = row.length + 1 at hlen
          rw [length_toFinWord hb1, length_toFinWord hb2]
          simp only [length_append, length_cons, length_nil, Option.toList_some] at hlen ⊢
          omega
      rw [show by_ :: ry ++ [z] = [by_] ++ (ry ++ [z]) by rfl, toFinWord_append] at hred_by
      exact isReduced_drop_suffix_ck hred_by
  by_cases hle_z : ∀ w ∈ ry, w ≤ z
  · have hz1_not : z + 1 ∉ ry := fun hm ↦ by have := hle_z (z + 1) hm; omega
    have hz_not : z ∉ ry := not_mem_of_not_succ_mem_ck hry_pw hry_b hred_ry_z hz1_not
    have hlt_z : ∀ w ∈ ry, w < z := fun w hw ↦
      lt_of_le_of_ne (hle_z w hw) (fun hwz ↦ hz_not (hwz ▸ hw))
    rcases egRowBump_cases_ck x ry with
        ⟨hle_x, _⟩ | ⟨before_x, after_x, bx, hry_eq, hpre_x, hxbx, hbx⟩
    · exact absurd (hle_x y hy_mem) (not_le.mpr hxy)
    · have hbx_eq : egRowBump x ry = ((egRowBump x ry).1, some bx) := Prod.ext rfl (by rw [hbx])
      have hrx_lt_z : ∀ w ∈ (egRowBump x ry).1, w < z := fun w hw ↦ by
        rcases mem_egRowBump_fst_subset hw with rfl | h
        · exact hxy.trans hyz
        · exact hlt_z w h
      have hz_ry : egRowBump z ry = (ry ++ [z], none) := egRowBump_of_forall_le z ry hle_z
      have hz_rx : egRowBump z (egRowBump x ry).1 = ((egRowBump x ry).1 ++ [z], none) :=
        egRowBump_of_forall_le z _ (fun w hw ↦ (hrx_lt_z w hw).le)
      have hx_ryz : egRowBump x (ry ++ [z]) = ((egRowBump x ry).1 ++ [z], some bx) :=
        egRowBump_append_right_of_exists_lt_ck hbx_eq fun w hw ↦ by
          simp only [mem_singleton] at hw; subst hw; exact hxy.trans hyz
      refine ⟨?_, ?_⟩
      · simp only [egBumpWord_cons, egBumpWord_nil]
        rw [show (egRowBump y row).1 = ry from rfl, hbx_eq, hz_rx, hz_ry, hx_ryz]
      · simp only [egBumpWord_cons, egBumpWord_nil]
        rw [show (egRowBump y row).1 = ry from rfl, hbx_eq, hz_rx, hz_ry, hx_ryz]
        simp only [Option.toList_some, Option.toList_none, append_nil]
        exact Or.inl rfl
  · push Not at hle_z
    obtain ⟨w_gt, hw_gt_mem, hzw⟩ := hle_z
    have hnot_le_y : ¬ ∀ w ∈ row, w ≤ y := fun hall ↦ by
      rcases mem_egRowBump_fst_subset hw_gt_mem with rfl | hw_row
      · omega
      · exact absurd (hall w_gt hw_row) (not_le.mpr (hyz.trans hzw))
    have hoy_ne : (egRowBump y row).2 ≠ none := by
      rw [ne_eq, egRowBump_snd_eq_none_iff]; exact hnot_le_y
    obtain ⟨by_, hoy⟩ := Option.ne_none_iff_exists'.mp hoy_ne
    have hy_by : y < by_ := lt_of_egRowBump_snd_eq_some hoy
    obtain ⟨pre_y, post_y, hrow_y, hpre_y, _, hres_y⟩ :=
      (egRowBump_eq_some_iff y by_ row ry).mp (Prod.ext rfl hoy)
    have hne_z_ry : (egRowBump z ry).2 ≠ none := by
      rw [ne_eq, egRowBump_snd_eq_none_iff]
      exact fun h ↦ absurd (h w_gt hw_gt_mem) (not_le.mpr hzw)
    obtain ⟨bz, hbz_eq⟩ := Option.ne_none_iff_exists'.mp hne_z_ry
    have hbz_gt : z < bz := lt_of_egRowBump_snd_eq_some hbz_eq
    obtain ⟨L, R, hry_L, hL_le, _, hres_z⟩ :=
      (egRowBump_eq_some_iff z bz ry (egRowBump z ry).1).mp (Prod.ext rfl hbz_eq)
    have hby_lt_bz : by_ < bz := by
      by_cases hby_z : by_ ≤ z
      · exact hby_z.trans_lt hbz_gt
      · have hby_gt_z : z < by_ := not_le.mp hby_z
        have hby_ne : by_ ≠ y + 1 := by omega
        have hry_y : ry = pre_y ++ y :: post_y := by
          rw [hres_y]; simp [hby_ne]
        have hbz_mem : bz ∈ ry := mem_of_egRowBump_snd_eq_some hbz_eq
        rw [hry_y] at hbz_mem
        rcases mem_append.mp hbz_mem with h | h
        · exact absurd (hpre_y bz h) (not_le.mpr (hyz.trans hbz_gt))
        · rcases mem_cons.mp h with hby | h_post
          · exfalso; rw [hby] at hbz_gt; omega
          · have hpw_r := pairwise_append.mp (hrow_y ▸ hrow)
            exact (pairwise_cons.mp hpw_r.2.1).1 bz h_post
    have hz_in_L_imp : z ∈ L → bz = z + 1 := by
      intro hzL
      by_contra hne_z1
      have hz1_not : z + 1 ∉ ry := by
        intro hm
        rw [hry_L] at hm
        rcases mem_append.mp hm with h | h
        · have := hL_le (z + 1) h; omega
        · rcases mem_cons.mp h with h' | h'
          · exact hne_z1 h'.symm
          · have hpw_z := pairwise_append.mp (hry_L ▸ hry_pw)
            have := (pairwise_cons.mp hpw_z.2.1).1 (z + 1) h'; omega
      exact not_mem_of_not_succ_mem_ck hry_pw hry_b hred_ry_z hz1_not (by rw [hry_L]; simp [hzL])
    obtain ⟨L₀, R₀, hry_split, hL₀_lt, hR₀_z, hz_bump1, hz_bump2⟩ :
        ∃ L₀ R₀ : List ℕ, ry = L₀ ++ R₀ ∧ (∀ w ∈ L₀, w < z) ∧ (∀ w ∈ R₀, z ≤ w) ∧
          egRowBump z ry = (L₀ ++ (egRowBump z R₀).1, some bz) ∧
          (∀ w ∈ (egRowBump z R₀).1, x < w) := by
      by_cases hzL : z ∈ L
      · obtain ⟨L', suff_L, hL_eq⟩ := append_of_mem hzL
        have hsuff_nil : suff_L = [] := by
          cases suff_L with
          | nil => rfl
          | cons u us =>
            have hpw_z := pairwise_append.mp (hry_L ▸ hry_pw)
            have hpw_L := pairwise_append.mp (hL_eq ▸ hpw_z.1)
            have h1 := (pairwise_cons.mp hpw_L.2.1).1 u mem_cons_self
            have h2 := hL_le u (by rw [hL_eq]; simp)
            omega
        subst hsuff_nil
        have hbz_eq1 : bz = z + 1 := hz_in_L_imp hzL
        have hL'_lt : ∀ w ∈ L', w < z := fun w hw ↦ by
          have hpw_z := pairwise_append.mp (hry_L ▸ hry_pw)
          have hpw_L := pairwise_append.mp (hL_eq ▸ hpw_z.1)
          exact hpw_L.2.2 w hw z mem_cons_self
        have hR₀_z : ∀ w ∈ z :: bz :: R, z ≤ w := fun w hw ↦ by
          rcases mem_cons.mp hw with rfl | h'
          · exact le_rfl
          · rcases mem_cons.mp h' with rfl | h''
            · exact hbz_gt.le
            · have hpw_z := pairwise_append.mp (hry_L ▸ hry_pw)
              exact hbz_gt.le.trans ((pairwise_cons.mp hpw_z.2.1).1 w h'').le
        have hz_R₀ : egRowBump z (z :: bz :: R) = (z :: bz :: R, some bz) :=
          (egRowBump_eq_some_iff z bz (z :: bz :: R) (z :: bz :: R)).mpr
            ⟨[z], R, by simp, fun w hw ↦ by simp only [mem_singleton] at hw; subst hw; rfl,
              hbz_gt, by simp [hbz_eq1]⟩
        refine ⟨L', z :: bz :: R, by rw [hry_L, hL_eq]; simp, hL'_lt, hR₀_z, ?_, ?_⟩
        · have hry' : ry = L' ++ (z :: bz :: R) := by rw [hry_L, hL_eq]; simp
          conv_lhs => rw [hry']
          rw [egRowBump_append_left_of_forall_lt_ck hL'_lt, hz_R₀]
        · rw [hz_R₀]
          exact fun w hw ↦ (hxy.trans hyz).trans_le (hR₀_z w hw)
      · have hL_lt : ∀ w ∈ L, w < z := fun w hw ↦ lt_of_le_of_ne (hL_le w hw) (fun h ↦ hzL (h ▸ hw))
        have hR₀_z : ∀ w ∈ bz :: R, z ≤ w := fun w hw ↦ by
          rcases mem_cons.mp hw with rfl | h'
          · exact hbz_gt.le
          · have hpw_z := pairwise_append.mp (hry_L ▸ hry_pw)
            exact hbz_gt.le.trans ((pairwise_cons.mp hpw_z.2.1).1 w h').le
        have hz_not_mem : z ∉ bz :: R := fun hm ↦ by
          rcases mem_cons.mp hm with h1 | h2
          · omega
          · have hpw_z := pairwise_append.mp (hry_L ▸ hry_pw)
            have := (pairwise_cons.mp hpw_z.2.1).1 z h2; omega
        have hz_R₀ : egRowBump z (bz :: R) = (z :: R, some bz) :=
          (egRowBump_eq_some_iff z bz (bz :: R) (z :: R)).mpr
            ⟨[], R, rfl, by simp, hbz_gt, by simp [hz_not_mem]⟩
        refine ⟨L, bz :: R, hry_L, hL_lt, hR₀_z, ?_, ?_⟩
        · conv_lhs => rw [hry_L]
          rw [egRowBump_append_left_of_forall_lt_ck hL_lt, hz_R₀]
        · rw [hz_R₀]
          intro w hw
          rcases mem_cons.mp hw with rfl | h'
          · exact hxy.trans hyz
          · exact (hxy.trans hyz).trans_le (hR₀_z w (mem_cons_of_mem _ h'))
    have hy_in_L₀ : y ∈ L₀ := by
      have hm := hry_split ▸ hy_mem
      rcases mem_append.mp hm with h | h
      · exact h
      · exact absurd (hR₀_z y h) (not_le.mpr hyz)
    have hL₀_pw : L₀.Pairwise (· < ·) := (pairwise_append.mp (hry_split ▸ hry_pw)).1
    rcases egRowBump_cases_ck x L₀ with
        ⟨hle_x, _⟩ | ⟨before_x, after_x, bx, hL₀_eq, hpre_x, hxbx, hbx⟩
    · exact absurd (hle_x y hy_in_L₀) (not_le.mpr hxy)
    · have hbx_eq : egRowBump x L₀ = ((egRowBump x L₀).1, some bx) := Prod.ext rfl (by rw [hbx])
      have hbx_le_y : bx ≤ y := by
        have hy_split := hL₀_eq ▸ hy_in_L₀
        rcases mem_append.mp hy_split with h | h
        · exact absurd (hpre_x y h) (not_le.mpr hxy)
        · rcases mem_cons.mp h with rfl | h_after
          · exact le_rfl
          · have hpw_x := pairwise_append.mp (hL₀_eq ▸ hL₀_pw)
            exact ((pairwise_cons.mp hpw_x.2.1).1 y h_after).le
      have hx_L₀_lt_z : ∀ w ∈ (egRowBump x L₀).1, w < z := fun w hw ↦ by
        rcases mem_egRowBump_fst_subset hw with rfl | h
        · exact hxy.trans hyz
        · exact hL₀_lt w h
      have hx_ry : egRowBump x ry = ((egRowBump x L₀).1 ++ R₀, some bx) := by
        conv_lhs => rw [hry_split]
        exact egRowBump_append_right_of_exists_lt_ck hbx_eq fun w hw ↦
          (hxy.trans hyz).trans_le (hR₀_z w hw)
      have hz_rx : egRowBump z ((egRowBump x L₀).1 ++ R₀) =
          ((egRowBump x L₀).1 ++ (egRowBump z R₀).1, some bz) := by
        rw [egRowBump_append_left_of_forall_lt_ck hx_L₀_lt_z]
        have hz_R₀_snd : (egRowBump z R₀).2 = some bz := by
          have this := congrArg Prod.snd hz_bump1
          rw [hry_split, egRowBump_append_left_of_forall_lt_ck hL₀_lt] at this
          exact this
        exact Prod.ext rfl hz_R₀_snd
      have hx_rz : egRowBump x (L₀ ++ (egRowBump z R₀).1) =
          ((egRowBump x L₀).1 ++ (egRowBump z R₀).1, some bx) :=
        egRowBump_append_right_of_exists_lt_ck hbx_eq hz_bump2
      refine ⟨?_, ?_⟩
      · simp only [egBumpWord_cons, egBumpWord_nil]
        rw [show (egRowBump y row).1 = ry from rfl, hx_ry, hz_rx, hz_bump1, hx_rz]
      · simp only [egBumpWord_cons, egBumpWord_nil, hoy, Option.toList_some]
        rw [show (egRowBump y row).1 = ry from rfl, hx_ry, hz_rx, hz_bump1, hx_rz]
        simp only [Option.toList_some, singleton_append, append_nil]
        exact Or.inr (IsCK3.knuth₂ (hbx_le_y.trans_lt hy_by) hby_lt_bz)

end RowTripleBump

end EdelmanGreene
