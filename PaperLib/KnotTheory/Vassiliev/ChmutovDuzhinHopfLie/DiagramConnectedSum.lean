/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Vassiliev.ChmutovDuzhinHopfLie.FourTermBasics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

/-!
# Chord Diagram Connected Sum and Endpoint-Sliding `(4T)` Invariance

This module proves that connected sum of chord diagrams descends modulo the four-term `(4T)`
relation via Bar-Natan's endpoint-sliding telescoping argument, and establishes the unit laws
for `emptyChordMatching` together with the connected sum of two single-chord matchings, using
standard Lean axioms.

## Main results

* `PaperLib.KnotTheory.Vassiliev.of_connectedSum_cyclicShift_right`: cyclic-shift invariance in
  the right connected-sum factor inside `VassilievModule`.
* `PaperLib.KnotTheory.Vassiliev.of_connectedSum_cyclicEquiv_right`,
  `PaperLib.KnotTheory.Vassiliev.of_connectedSum_cyclicEquiv_left`: cyclic-equivalence invariance
  of connected sum in both factors inside `VassilievModule`.
* `PaperLib.KnotTheory.Vassiliev.of_connectedSum_fourTerm_left`,
  `PaperLib.KnotTheory.Vassiliev.of_connectedSum_fourTerm_right`: four-term `(4T)` invariance of
  connected sum in both factors inside `VassilievModule`.
* `PaperLib.KnotTheory.Vassiliev.connectedSum_empty_left`,
  `PaperLib.KnotTheory.Vassiliev.connectedSum_empty_right`: left and right unit laws for
  `emptyChordMatching` up to degree cast.
* `PaperLib.KnotTheory.Vassiliev.singleChord_connectedSum_singleChord`: identification of
  `singleChordMatching.connectedSum singleChordMatching` with `nonIntersectingTwoMatching`.

## References

* D. Bar-Natan, *On the Vassiliev knot invariants*, Topology **34** (1995), no. 2, 423–472,
  doi:10.1016/0040-9383(95)93237-2.
* S. Chmutov, S. Duzhin, and J. Mostovoy, *Introduction to Vassiliev Knot Invariants*, Cambridge
  University Press, 2012, doi:10.1017/cbo9781139107846.
* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics, vol. 155, Springer-Verlag, New York,
  1995, Ch. XX, ISBN 0-387-94370-6, doi:10.1007/978-1-4612-0783-2, MR1321145.

## Tags

Vassiliev invariant, chord diagram, connected sum, four-term relation, perfect matching
-/

public section

open scoped BigOperators
open Combinatorics KnotTheory.Vassiliev TauCeti

namespace PaperLib.KnotTheory.Vassiliev

/-! ### 1. Dart-List Unfolding and Endpoint-Sliding Construction -/

private theorem ws_dartList_def {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4) :
    cfg.dartList idx =
      let segA : List (FourTermConfig.ModelDart n) :=
        (List.finRange cfg.a).map fun i ↦
          some (Sum.inr ⟨i.1, by have := cfg.sum_eq; omega⟩)
      let segB : List (FourTermConfig.ModelDart n) :=
        (List.finRange cfg.b).map fun i ↦
          some (Sum.inr ⟨cfg.a + i.1, by have := cfg.sum_eq; omega⟩)
      let segC : List (FourTermConfig.ModelDart n) :=
        (List.finRange cfg.c).map fun i ↦
          some (Sum.inr ⟨cfg.a + cfg.b + i.1, by have := cfg.sum_eq; omega⟩)
      let mid : List (FourTermConfig.ModelDart n) := match idx with
        | ⟨0, _⟩ => [none, some (Sum.inl 1)] ++ segB ++ [some (Sum.inl 2)]
        | ⟨1, _⟩ => [some (Sum.inl 1), none] ++ segB ++ [some (Sum.inl 2)]
        | ⟨2, _⟩ => [some (Sum.inl 1)] ++ segB ++ [none, some (Sum.inl 2)]
        | ⟨3, _⟩ => [some (Sum.inl 1)] ++ segB ++ [some (Sum.inl 2), none]
      [some (Sum.inl 0)] ++ segA ++ mid ++ segC :=
  rfl

/-! ### 2. Endpoint-Sliding `(4T)` Lemma and Connected Sum Invariance -/

private def sumMatching {m n : ℕ} (p : PerfectMatching (Fin (2 * m)))
    (q : PerfectMatching (Fin (2 * n))) : PerfectMatching (Fin (2 * m) ⊕ Fin (2 * n)) :=
  ⟨Equiv.Perm.sumCongr p.val q.val, (TauCeti.isPerfectMatching_iff).mpr
    ⟨fun x ↦ by
      rcases x with x | y
      · simp [(TauCeti.isPerfectMatching_iff.mp p.2).1 x]
      · simp [(TauCeti.isPerfectMatching_iff.mp q.2).1 y],
    fun x ↦ by
      rcases x with x | y
      · simp [(TauCeti.isPerfectMatching_iff.mp p.2).2 x]
      · simp [(TauCeti.isPerfectMatching_iff.mp q.2).2 y]⟩⟩

private theorem sumMatching_inl {m n : ℕ} (p : PerfectMatching (Fin (2 * m)))
    (q : PerfectMatching (Fin (2 * n))) (x : Fin (2 * m)) :
    (sumMatching p q).val (Sum.inl x) = Sum.inl (p.val x) := rfl

private theorem sumMatching_inr {m n : ℕ} (p : PerfectMatching (Fin (2 * m)))
    (q : PerfectMatching (Fin (2 * n))) (y : Fin (2 * n)) :
    (sumMatching p q).val (Sum.inr y) = Sum.inr (q.val y) := rfl

private def slideEquiv (m n : ℕ) (hn : 0 < n) (t : ℕ) (ht : t ≤ 2 * m) :
    Fin (2 * (m + n)) ≃ Fin (2 * m) ⊕ Fin (2 * n) where
  toFun i :=
    if hi1 : i.1 < t then Sum.inl ⟨i.1, by omega⟩
    else if hi2 : i.1 = t then Sum.inr ⟨0, by omega⟩
    else if hi3 : i.1 ≤ 2 * m then Sum.inl ⟨i.1 - 1, by omega⟩
    else Sum.inr ⟨i.1 - 2 * m, by omega⟩
  invFun x := match x with
    | Sum.inl a => if _ha : a.1 < t then ⟨a.1, by omega⟩ else ⟨a.1 + 1, by omega⟩
    | Sum.inr b => if _hb : b.1 = 0 then ⟨t, by omega⟩ else ⟨2 * m + b.1, by omega⟩
  left_inv i := by
    dsimp only
    by_cases hi1 : i.1 < t
    · rw [dite_eq_left hi1]; dsimp only; rw [dite_eq_left hi1]
    · by_cases hi2 : i.1 = t
      · rw [dite_eq_right hi1, dite_eq_left hi2]; dsimp only
        rw [dite_eq_left rfl]; exact Fin.ext hi2.symm
      · by_cases hi3 : i.1 ≤ 2 * m
        · rw [dite_eq_right hi1, dite_eq_right hi2, dite_eq_left hi3]; dsimp only
          rw [dite_eq_right (by omega)]; exact Fin.ext (by simp; omega)
        · rw [dite_eq_right hi1, dite_eq_right hi2, dite_eq_right hi3]; dsimp only
          rw [dite_eq_right (by omega)]; exact Fin.ext (by simp; omega)
  right_inv x := by
    rcases x with a | b <;> dsimp only
    · by_cases ha : a.1 < t
      · rw [dite_eq_left ha]; dsimp only; rw [dite_eq_left ha]
      · rw [dite_eq_right ha]; dsimp only
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        exact congrArg Sum.inl (by ext; simp)
    · by_cases hb : b.1 = 0
      · rw [dite_eq_left hb]; dsimp only
        rw [dite_eq_right (by omega), dite_eq_left rfl]
        exact congrArg Sum.inr (Fin.ext hb.symm)
      · rw [dite_eq_right hb]; dsimp only
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
        exact congrArg Sum.inr (by ext; simp)

private theorem slideEquiv_symm_inl (m n : ℕ) (hn : 0 < n) (t : ℕ) (ht : t ≤ 2 * m)
    (a : Fin (2 * m)) :
    (slideEquiv m n hn t ht).symm (Sum.inl a) =
      if _ha : a.1 < t then ⟨a.1, by omega⟩ else ⟨a.1 + 1, by omega⟩ := rfl

private theorem slideEquiv_symm_inr (m n : ℕ) (hn : 0 < n) (t : ℕ) (ht : t ≤ 2 * m)
    (b : Fin (2 * n)) :
    (slideEquiv m n hn t ht).symm (Sum.inr b) =
      if _hb : b.1 = 0 then ⟨t, by omega⟩ else ⟨2 * m + b.1, by omega⟩ := rfl

private def slideMatching {m n : ℕ} (hn : 0 < n) (p : PerfectMatching (Fin (2 * m)))
    (q : PerfectMatching (Fin (2 * n))) (t : ℕ) (ht : t ≤ 2 * m) :
    PerfectMatching (Fin (2 * (m + n))) :=
  PerfectMatching.congr (slideEquiv m n hn t ht).symm (sumMatching p q)

private theorem slideMatching_two_mul {m n : ℕ} (hn : 0 < n) (p : PerfectMatching (Fin (2 * m)))
    (q : PerfectMatching (Fin (2 * n))) :
    slideMatching hn p q (2 * m) le_rfl = p.connectedSum q := by
  ext i
  rw [slideMatching, PerfectMatching.congr_val_apply, Equiv.symm_symm]
  by_cases hi : i.1 < 2 * m
  · rw [PerfectMatching.connectedSum_val_lt p q i hi]
    have hse : slideEquiv m n hn (2 * m) le_rfl i = Sum.inl ⟨i.1, hi⟩ := by
      simp [slideEquiv, hi]
    rw [hse, sumMatching_inl, slideEquiv_symm_inl, dite_eq_left (p.val ⟨i.1, hi⟩).isLt]
  · rw [PerfectMatching.connectedSum_val_ge p q i (by omega)]
    by_cases hi0 : i.1 = 2 * m
    · have hse : slideEquiv m n hn (2 * m) le_rfl i = Sum.inr ⟨0, by omega⟩ := by
        simp [slideEquiv, hi0]
      rw [hse, sumMatching_inr, slideEquiv_symm_inr]
      have hne : (q.val ⟨0, by omega⟩).1 ≠ 0 := fun h0 ↦
        (TauCeti.isPerfectMatching_iff.mp q.2).2 ⟨0, by omega⟩ (Fin.ext h0)
      rw [dite_eq_right hne]
      have h0 : (⟨0, by omega⟩ : Fin (2 * n)) = ⟨i.1 - 2 * m, by omega⟩ := by ext; simp [hi0]
      rw [h0]
    · have hse : slideEquiv m n hn (2 * m) le_rfl i = Sum.inr ⟨i.1 - 2 * m, by omega⟩ := by
        simp only [slideEquiv, Equiv.coe_fn_mk]
        rw [dite_eq_right hi, dite_eq_right hi0, dite_eq_right (by omega)]
      rw [hse, sumMatching_inr, slideEquiv_symm_inr]
      by_cases hq0 : (q.val ⟨i.1 - 2 * m, by omega⟩).1 = 0
      · rw [dite_eq_left hq0]; simp [hq0]
      · rw [dite_eq_right hq0]

private theorem slideMatching_zero_cyclicShift {m n : ℕ} (hn : 0 < n)
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n))) :
    (slideMatching hn p q 0 (Nat.zero_le _)).cyclicShift = p.connectedSum q.cyclicShift := by
  have : NeZero (2 * (m + n)) := ⟨by omega⟩
  have : NeZero (2 * n) := ⟨by omega⟩
  have hsub_fin : ∀ {N : ℕ} [NeZero N] (x : Fin N),
      (x - 1).1 = if x.1 = 0 then N - 1 else x.1 - 1 := fun {N} _ x ↦ by
    have h1 : (1 : Fin N).1 = 1 % N := rfl
    by_cases hN1 : N = 1
    · subst hN1; have hx0 : x.1 = 0 := by omega
      rw [ite_eq_left hx0, Fin.val_sub, h1]; simp
    · have hlt : 1 < N := by have := NeZero.pos N; omega
      rw [Fin.val_sub, h1, Nat.mod_eq_of_lt hlt, Nat.add_comm]
      by_cases hx0 : x.1 = 0
      · rw [ite_eq_left hx0, hx0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      · rw [ite_eq_right hx0, show x.1 + (N - 1) = N + (x.1 - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
  have hadd_fin : ∀ {N : ℕ} [NeZero N] (x : Fin N),
      (x + 1).1 = if x.1 + 1 = N then 0 else x.1 + 1 := fun {N} _ x ↦ by
    have h1 : (1 : Fin N).1 = 1 % N := rfl
    by_cases hN1 : N = 1
    · subst hN1; simp
    · have hlt : 1 < N := by have := NeZero.pos N; omega
      by_cases hx : x.1 + 1 = N
      · simp [Fin.add_def, Nat.mod_eq_of_lt hlt, hx]
      · simp [Fin.add_def, Nat.mod_eq_of_lt hlt, hx, Nat.mod_eq_of_lt (by omega : x.1 + 1 < N)]
  apply PerfectMatching.ext; intro i; apply Fin.ext
  rw [PerfectMatching.cyclicShift_val_apply_of_neZero, hsub_fin, slideMatching,
    PerfectMatching.congr_val_apply, Equiv.symm_symm]
  have hilit := i.isLt
  by_cases hi : i.1 < 2 * m
  · rw [PerfectMatching.connectedSum_val_lt p q.cyclicShift i hi]
    have hi1_lt : (i + 1).1 = i.1 + 1 := by rw [hadd_fin, ite_eq_right (by omega)]
    have hse : slideEquiv m n hn 0 (Nat.zero_le _) (i + 1) = Sum.inl ⟨i.1, hi⟩ := by
      simp only [slideEquiv, Equiv.coe_fn_mk, hi1_lt]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      exact congrArg Sum.inl (by ext; simp)
    rw [hse, sumMatching_inl, slideEquiv_symm_inl, dite_eq_right (by omega)]
    rw [ite_eq_right (by simp)]; simp
  · rw [PerfectMatching.connectedSum_val_ge p q.cyclicShift i (by omega),
      PerfectMatching.cyclicShift_val_apply_of_neZero, hsub_fin]
    set j : Fin (2 * n) := ⟨i.1 - 2 * m, by omega⟩
    have hjval : j.1 = i.1 - 2 * m := rfl
    by_cases hj : j.1 + 1 = 2 * n
    · have hi1_0 : i + 1 = 0 := by ext; rw [hadd_fin, ite_eq_left (by omega)]; rfl
      have hj1_0 : j + 1 = 0 := by ext; rw [hadd_fin, ite_eq_left hj]; rfl
      rw [hi1_0, hj1_0]
      have hse : slideEquiv m n hn 0 (Nat.zero_le _) 0 = Sum.inr 0 := by
        simp [slideEquiv]
      rw [hse, sumMatching_inr, slideEquiv_symm_inr]
      have hqne : (q.val 0).1 ≠ 0 := fun h0 ↦
        (TauCeti.isPerfectMatching_iff.mp q.2).2 0 (Fin.ext h0)
      have hq0_pos : 0 < (q.val 0).1 := Nat.pos_of_ne_zero hqne
      rw [dite_eq_right hqne, ite_eq_right (by rw [Fin.val_mk]; omega), ite_eq_right hqne,
        Fin.val_mk]
      omega
    · have hi1_lt : (i + 1).1 = i.1 + 1 := by rw [hadd_fin, ite_eq_right (by omega)]
      have hi1_nlt : ¬ (i + 1).1 < 0 := by omega
      have hi1_pos : ¬ (i + 1).1 = 0 := by rw [hi1_lt]; omega
      have hi1_ge : ¬ (i + 1).1 ≤ 2 * m := by rw [hi1_lt]; omega
      have hse : slideEquiv m n hn 0 (Nat.zero_le _) (i + 1) = Sum.inr (j + 1) := by
        simp only [slideEquiv, Equiv.coe_fn_mk]
        rw [dite_eq_right hi1_nlt, dite_eq_right hi1_pos, dite_eq_right hi1_ge]
        refine congrArg Sum.inr (Fin.ext ?_)
        rw [Fin.val_mk, hi1_lt, hadd_fin, ite_eq_right hj, hjval]
        omega
      rw [hse, sumMatching_inr, slideEquiv_symm_inr]
      by_cases hq0 : (q.val (j + 1)).1 = 0
      · rw [dite_eq_left hq0, ite_eq_left rfl, ite_eq_left hq0]
        omega
      · have hq_pos : 0 < (q.val (j + 1)).1 := Nat.pos_of_ne_zero hq0
        rw [dite_eq_right hq0, ite_eq_right (by rw [Fin.val_mk]; omega), ite_eq_right hq0,
          Fin.val_mk]
        omega

private theorem getElem_cons_of_ne_zero {α : Type*} (a : α) (as : List α) {i : ℕ}
    (hi : i < (a :: as).length) (h0 : i ≠ 0) :
    (a :: as)[i]'hi = as[i - 1]'(by simp at hi; omega) := by
  cases i with
  | zero => exact absurd rfl h0
  | succ n => rfl

private def fourTermMid {k : ℕ} (cfg : FourTermConfig k) (idx : Fin 4) :
    List (FourTermConfig.ModelDart k) :=
  let segB : List (FourTermConfig.ModelDart k) :=
    (List.finRange cfg.b).map fun i ↦
      some (Sum.inr ⟨cfg.a + i.1, by have := cfg.sum_eq; omega⟩)
  match idx with
  | ⟨0, _⟩ => [none, some (Sum.inl 1)] ++ segB ++ [some (Sum.inl 2)]
  | ⟨1, _⟩ => [some (Sum.inl 1), none] ++ segB ++ [some (Sum.inl 2)]
  | ⟨2, _⟩ => [some (Sum.inl 1)] ++ segB ++ [none, some (Sum.inl 2)]
  | ⟨3, _⟩ => [some (Sum.inl 1)] ++ segB ++ [some (Sum.inl 2), none]

private theorem fourTermMid_length {k : ℕ} (cfg : FourTermConfig k) (idx : Fin 4) :
    (fourTermMid cfg idx).length = cfg.b + 3 := by
  rcases idx with ⟨_ | _ | _ | _ | _, hm⟩ <;>
    simp [fourTermMid, List.length_map, List.length_finRange]; omega

private theorem dartEquiv_eq_of_lt_a {k : ℕ} (cfg : FourTermConfig k) (idx : Fin 4)
    (j : Fin (2 * (k + 2))) :
    cfg.dartEquiv idx j =
      (if hj0 : j.1 = 0 then some (Sum.inl 0)
      else if hja : j.1 ≤ cfg.a then some (Sum.inr ⟨j.1 - 1, by have := cfg.sum_eq; omega⟩)
      else if hjb : j.1 ≤ cfg.a + cfg.b + 3 then
        if idx.1 = 0 then
          if _h1 : j.1 = cfg.a + 1 then none
          else if _h2 : j.1 = cfg.a + 2 then some (Sum.inl 1)
          else if _h3 : j.1 ≤ cfg.a + cfg.b + 2 then
            some (Sum.inr ⟨j.1 - 3, by have := cfg.sum_eq; omega⟩)
          else some (Sum.inl 2)
        else if idx.1 = 1 then
          if _h1 : j.1 = cfg.a + 1 then some (Sum.inl 1)
          else if _h2 : j.1 = cfg.a + 2 then none
          else if _h3 : j.1 ≤ cfg.a + cfg.b + 2 then
            some (Sum.inr ⟨j.1 - 3, by have := cfg.sum_eq; omega⟩)
          else some (Sum.inl 2)
        else if idx.1 = 2 then
          if _h1 : j.1 = cfg.a + 1 then some (Sum.inl 1)
          else if _h2 : j.1 ≤ cfg.a + cfg.b + 1 then
            some (Sum.inr ⟨j.1 - 2, by have := cfg.sum_eq; omega⟩)
          else if _h3 : j.1 = cfg.a + cfg.b + 2 then none
          else some (Sum.inl 2)
        else
          if _h1 : j.1 = cfg.a + 1 then some (Sum.inl 1)
          else if _h2 : j.1 ≤ cfg.a + cfg.b + 1 then
            some (Sum.inr ⟨j.1 - 2, by have := cfg.sum_eq; omega⟩)
          else if _h3 : j.1 = cfg.a + cfg.b + 2 then some (Sum.inl 2)
          else none
      else some (Sum.inr ⟨j.1 - 4, by
        have := cfg.sum_eq; have := j.isLt; omega⟩) : FourTermConfig.ModelDart k) := by
  rw [FourTermConfig.dartEquiv_apply]
  have hsum := cfg.sum_eq
  have hlist : cfg.dartList idx =
      [some (Sum.inl 0)] ++
        ((List.finRange cfg.a).map fun i ↦
          some (Sum.inr ⟨i.1, by omega⟩)) ++
        fourTermMid cfg idx ++
        ((List.finRange cfg.c).map fun i ↦
          some (Sum.inr ⟨cfg.a + cfg.b + i.1, by omega⟩)) := by
    rw [ws_dartList_def]
    rcases idx with ⟨_ | _ | _ | _ | _, hm⟩ <;> simp [fourTermMid, List.append_assoc]
  simp only [hlist, List.cons_append, List.nil_append, List.append_assoc]
  by_cases hj0 : j.1 = 0
  · rw [dite_eq_left hj0]; simp [hj0]
  · rw [dite_eq_right hj0, getElem_cons_of_ne_zero _ _ _ hj0]
    by_cases hja : j.1 ≤ cfg.a
    · rw [dite_eq_left hja, List.getElem_append_left (by simp; omega),
        List.getElem_map, List.getElem_finRange]
      exact congrArg (some ∘ Sum.inr) (Fin.ext (by simp))
    · rw [dite_eq_right hja, List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_finRange]
      by_cases hjb : j.1 ≤ cfg.a + cfg.b + 3
      · rw [dite_eq_left hjb, List.getElem_append_left (by rw [fourTermMid_length]; omega)]
        rcases idx with ⟨_ | _ | _ | _ | _, hm⟩
        · simp only [fourTermMid, List.cons_append, List.nil_append, ↓reduceIte]
          by_cases h1 : j.1 = cfg.a + 1
          · rw [dite_eq_left h1]; simp [h1]
          · rw [dite_eq_right h1, getElem_cons_of_ne_zero _ _ _ (by omega)]
            by_cases h2 : j.1 = cfg.a + 2
            · rw [dite_eq_left h2]; simp [show j.1 - 1 - cfg.a - 1 = 0 by omega]
            · rw [dite_eq_right h2, getElem_cons_of_ne_zero _ _ _ (by omega)]
              by_cases h3 : j.1 ≤ cfg.a + cfg.b + 2
              · rw [dite_eq_left h3, List.getElem_append_left (by simp; omega),
                  List.getElem_map, List.getElem_finRange]
                exact congrArg (some ∘ Sum.inr) (Fin.ext (by simp; omega))
              · rw [dite_eq_right h3, List.getElem_append_right (by simp; omega)]
                simp only [List.length_map, List.length_finRange]
                simp [show j.1 - 1 - cfg.a - 1 - 1 - cfg.b = 0 by omega]
        · simp only [fourTermMid, List.cons_append, List.nil_append,
            show ¬ (1 : ℕ) = 0 by omega, ↓reduceIte]
          by_cases h1 : j.1 = cfg.a + 1
          · rw [dite_eq_left h1]; simp [h1]
          · rw [dite_eq_right h1, getElem_cons_of_ne_zero _ _ _ (by omega)]
            by_cases h2 : j.1 = cfg.a + 2
            · rw [dite_eq_left h2]; simp [show j.1 - 1 - cfg.a - 1 = 0 by omega]
            · rw [dite_eq_right h2, getElem_cons_of_ne_zero _ _ _ (by omega)]
              by_cases h3 : j.1 ≤ cfg.a + cfg.b + 2
              · rw [dite_eq_left h3, List.getElem_append_left (by simp; omega),
                  List.getElem_map, List.getElem_finRange]
                exact congrArg (some ∘ Sum.inr) (Fin.ext (by simp; omega))
              · rw [dite_eq_right h3, List.getElem_append_right (by simp; omega)]
                simp only [List.length_map, List.length_finRange]
                simp [show j.1 - 1 - cfg.a - 1 - 1 - cfg.b = 0 by omega]
        · simp only [fourTermMid, List.cons_append, List.nil_append,
            show ¬ (2 : ℕ) = 0 by omega, show ¬ (2 : ℕ) = 1 by omega, ↓reduceIte]
          by_cases h1 : j.1 = cfg.a + 1
          · rw [dite_eq_left h1]; simp [h1]
          · rw [dite_eq_right h1, getElem_cons_of_ne_zero _ _ _ (by omega)]
            by_cases h2 : j.1 ≤ cfg.a + cfg.b + 1
            · rw [dite_eq_left h2, List.getElem_append_left (by simp; omega),
                List.getElem_map, List.getElem_finRange]
              exact congrArg (some ∘ Sum.inr) (Fin.ext (by simp; omega))
            · rw [dite_eq_right h2, List.getElem_append_right (by simp; omega)]
              simp only [List.length_map, List.length_finRange]
              by_cases h3 : j.1 = cfg.a + cfg.b + 2
              · rw [dite_eq_left h3]; simp [show j.1 - 1 - cfg.a - 1 - cfg.b = 0 by omega]
              · rw [dite_eq_right h3, getElem_cons_of_ne_zero _ _ _ (by omega)]
                simp [show j.1 - 1 - cfg.a - 1 - cfg.b - 1 = 0 by omega]
        · simp only [fourTermMid, List.cons_append, List.nil_append,
            show ¬ (3 : ℕ) = 0 by omega, show ¬ (3 : ℕ) = 1 by omega,
            show ¬ (3 : ℕ) = 2 by omega, ↓reduceIte]
          by_cases h1 : j.1 = cfg.a + 1
          · rw [dite_eq_left h1]; simp [h1]
          · rw [dite_eq_right h1, getElem_cons_of_ne_zero _ _ _ (by omega)]
            by_cases h2 : j.1 ≤ cfg.a + cfg.b + 1
            · rw [dite_eq_left h2, List.getElem_append_left (by simp; omega),
                List.getElem_map, List.getElem_finRange]
              exact congrArg (some ∘ Sum.inr) (Fin.ext (by simp; omega))
            · rw [dite_eq_right h2, List.getElem_append_right (by simp; omega)]
              simp only [List.length_map, List.length_finRange]
              by_cases h3 : j.1 = cfg.a + cfg.b + 2
              · rw [dite_eq_left h3]; simp [show j.1 - 1 - cfg.a - 1 - cfg.b = 0 by omega]
              · rw [dite_eq_right h3, getElem_cons_of_ne_zero _ _ _ (by omega)]
                simp [show j.1 - 1 - cfg.a - 1 - cfg.b - 1 = 0 by omega]
        · exfalso; omega
      · rw [dite_eq_right hjb, List.getElem_append_right (by rw [fourTermMid_length]; omega)]
        simp only [fourTermMid_length, List.getElem_map, List.getElem_finRange]
        exact congrArg (some ∘ Sum.inr) (Fin.ext (by simp; omega))

private def slideDartToSum {m n : ℕ} (_hm : 0 < m) (hn : 0 < n)
    (a b : Fin (2 * m)) (w : Fin (2 * n)) (hab : a < b) (_hw : 0 < w.1) :
    FourTermConfig.ModelDart (m + n - 2) → Fin (2 * m) ⊕ Fin (2 * n)
  | none => Sum.inr ⟨0, by omega⟩
  | some (Sum.inl 0) => Sum.inr w
  | some (Sum.inl 1) => Sum.inl a
  | some (Sum.inl 2) => Sum.inl b
  | some (Sum.inr u) =>
    let L₁ := 2 * n - 1 - w.1
    let L₂ := a.1
    let L₃ := b.1 - a.1 - 1
    let L₄ := 2 * m - 1 - b.1
    have hu := u.isLt; have ha := a.isLt; have hb := b.isLt; have hwlt := w.isLt
    have hab' : a.1 < b.1 := hab
    if _ : u.1 < L₁ then Sum.inr ⟨w.1 + 1 + u.1, by omega⟩
    else if _ : u.1 < L₁ + L₂ then Sum.inl ⟨u.1 - L₁, by omega⟩
    else if _ : u.1 < L₁ + L₂ + L₃ then Sum.inl ⟨a.1 + 1 + (u.1 - (L₁ + L₂)), by omega⟩
    else if _ : u.1 < L₁ + L₂ + L₃ + L₄ then Sum.inl ⟨b.1 + 1 + (u.1 - (L₁ + L₂ + L₃)), by omega⟩
    else Sum.inr ⟨1 + (u.1 - (L₁ + L₂ + L₃ + L₄)), by omega⟩

private def slideSumToDart {m n : ℕ} (_hm : 0 < m) (hn : 0 < n)
    (a b : Fin (2 * m)) (w : Fin (2 * n)) (hab : a < b) (_hw : 0 < w.1) :
    Fin (2 * m) ⊕ Fin (2 * n) → FourTermConfig.ModelDart (m + n - 2)
  | Sum.inl x =>
    let L₁ := 2 * n - 1 - w.1
    let L₂ := a.1
    let L₃ := b.1 - a.1 - 1
    have ha := a.isLt; have hb := b.isLt; have hwlt := w.isLt
    have hab' : a.1 < b.1 := hab; have hx := x.isLt
    if _ : x.1 < a.1 then some (Sum.inr ⟨L₁ + x.1, by omega⟩)
    else if _ : x.1 = a.1 then some (Sum.inl 1)
    else if _ : x.1 < b.1 then some (Sum.inr ⟨L₁ + L₂ + (x.1 - a.1 - 1), by omega⟩)
    else if _ : x.1 = b.1 then some (Sum.inl 2)
    else some (Sum.inr ⟨L₁ + L₂ + L₃ + (x.1 - b.1 - 1), by omega⟩)
  | Sum.inr y =>
    let L₁ := 2 * n - 1 - w.1
    let L₂ := a.1
    let L₃ := b.1 - a.1 - 1
    let L₄ := 2 * m - 1 - b.1
    have ha := a.isLt; have hb := b.isLt; have hwlt := w.isLt
    have hab' : a.1 < b.1 := hab; have hy := y.isLt
    if _ : y.1 = 0 then none
    else if _ : y.1 < w.1 then some (Sum.inr ⟨L₁ + L₂ + L₃ + L₄ + (y.1 - 1), by omega⟩)
    else if _ : y.1 = w.1 then some (Sum.inl 0)
    else some (Sum.inr ⟨y.1 - (w.1 + 1), by omega⟩)

private theorem slideDartToSum_left_inv {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a b : Fin (2 * m)) (w : Fin (2 * n)) (hab : a < b) (hw : 0 < w.1)
    (x : FourTermConfig.ModelDart (m + n - 2)) :
    slideSumToDart hm hn a b w hab hw (slideDartToSum hm hn a b w hab hw x) = x := by
  have ha := a.isLt; have hab' : a.1 < b.1 := hab
  set L₁ := 2 * n - 1 - w.1
  set L₂ := a.1
  set L₃ := b.1 - a.1 - 1
  set L₄ := 2 * m - 1 - b.1
  rcases x with _ | ⟨c, hc⟩ | u
  · simp [slideDartToSum, slideSumToDart]
  · rcases c with _ | _ | _ | c
    · dsimp only [slideDartToSum, slideSumToDart]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl]; rfl
    · dsimp only [slideDartToSum, slideSumToDart]
      rw [dite_eq_right (by omega), dite_eq_left rfl]; rfl
    · dsimp only [slideDartToSum, slideSumToDart]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_left rfl]; rfl
    · omega
  · have hu := u.isLt
    dsimp only [slideDartToSum]
    by_cases h1 : u.1 < L₁
    · rw [dite_eq_left h1]; dsimp only [slideSumToDart]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
      exact congrArg (some ∘ Sum.inr) (Fin.ext (by simp))
    · by_cases h2 : u.1 < L₁ + L₂
      · rw [dite_eq_right h1, dite_eq_left h2]; dsimp only [slideSumToDart]
        rw [dite_eq_left (by omega)]
        exact congrArg (some ∘ Sum.inr) (Fin.ext (by simp; omega))
      · by_cases h3 : u.1 < L₁ + L₂ + L₃
        · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]; dsimp only [slideSumToDart]
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
          exact congrArg (some ∘ Sum.inr) (Fin.ext (by simp; omega))
        · by_cases h4 : u.1 < L₁ + L₂ + L₃ + L₄
          · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_left h4]
            dsimp only [slideSumToDart]
            rw [dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_right (by omega), dite_eq_right (by omega)]
            exact congrArg (some ∘ Sum.inr) (Fin.ext (by simp; omega))
          · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4]
            dsimp only [slideSumToDart]
            rw [dite_eq_right (by omega), dite_eq_left (by omega)]
            exact congrArg (some ∘ Sum.inr) (Fin.ext (by simp; omega))

private theorem slideDartToSum_right_inv {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a b : Fin (2 * m)) (w : Fin (2 * n)) (hab : a < b) (hw : 0 < w.1)
    (y : Fin (2 * m) ⊕ Fin (2 * n)) :
    slideDartToSum hm hn a b w hab hw (slideSumToDart hm hn a b w hab hw y) = y := by
  rcases y with x | y <;> dsimp only [slideSumToDart]
  · have hx := x.isLt
    by_cases hx1 : x.1 < a.1
    · rw [dite_eq_left hx1]; dsimp only [slideDartToSum]
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      exact congrArg Sum.inl (Fin.ext (by simp))
    · by_cases hx2 : x.1 = a.1
      · rw [dite_eq_right hx1, dite_eq_left hx2]; dsimp only [slideDartToSum]
        exact congrArg Sum.inl (Fin.ext (by omega))
      · by_cases hx3 : x.1 < b.1
        · rw [dite_eq_right hx1, dite_eq_right hx2, dite_eq_left hx3]
          dsimp only [slideDartToSum]
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
          exact congrArg Sum.inl (Fin.ext (by simp; omega))
        · by_cases hx4 : x.1 = b.1
          · rw [dite_eq_right hx1, dite_eq_right hx2, dite_eq_right hx3, dite_eq_left hx4]
            dsimp only [slideDartToSum]
            exact congrArg Sum.inl (Fin.ext (by omega))
          · rw [dite_eq_right hx1, dite_eq_right hx2, dite_eq_right hx3, dite_eq_right hx4]
            dsimp only [slideDartToSum]
            rw [dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_right (by omega), dite_eq_left (by omega)]
            exact congrArg Sum.inl (Fin.ext (by simp; omega))
  · have hy := y.isLt
    by_cases hy0 : y.1 = 0
    · rw [dite_eq_left hy0]; dsimp only [slideDartToSum]
      exact congrArg Sum.inr (Fin.ext (by simp; omega))
    · by_cases hy1 : y.1 < w.1
      · rw [dite_eq_right hy0, dite_eq_left hy1]; dsimp only [slideDartToSum]
        rw [dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega), dite_eq_right (by omega)]
        exact congrArg Sum.inr (Fin.ext (by simp; omega))
      · by_cases hy2 : y.1 = w.1
        · rw [dite_eq_right hy0, dite_eq_right hy1, dite_eq_left hy2]
          dsimp only [slideDartToSum]
          exact congrArg Sum.inr (Fin.ext (by omega))
        · rw [dite_eq_right hy0, dite_eq_right hy1, dite_eq_right hy2]
          dsimp only [slideDartToSum]
          rw [dite_eq_left (by omega)]
          exact congrArg Sum.inr (Fin.ext (by simp; omega))

private def slideModelToSum {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a b : Fin (2 * m)) (w : Fin (2 * n)) (hab : a < b) (hw : 0 < w.1) :
    FourTermConfig.ModelDart (m + n - 2) ≃ Fin (2 * m) ⊕ Fin (2 * n) where
  toFun := slideDartToSum hm hn a b w hab hw
  invFun := slideSumToDart hm hn a b w hab hw
  left_inv := slideDartToSum_left_inv hm hn a b w hab hw
  right_inv := slideDartToSum_right_inv hm hn a b w hab hw

private theorem slide_M_model_none {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n)))
    {a b : Fin (2 * m)} (hab : a < b) (hw : 0 < (q.val ⟨0, by omega⟩).1) :
    (PerfectMatching.congr (slideModelToSum hm hn a b (q.val ⟨0, by omega⟩) hab hw).symm
      (sumMatching p q)).val none = some (Sum.inl 0) := by
  rw [PerfectMatching.congr_val_apply, Equiv.symm_symm]
  change slideSumToDart hm hn a b (q.val ⟨0, by omega⟩) hab hw
    (Sum.inr (q.val ⟨0, by omega⟩)) = some (Sum.inl 0)
  simp [slideSumToDart, show (q.val ⟨0, by omega⟩).1 ≠ 0 by omega]

private theorem slide_M_model_inl0 {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n)))
    {a b : Fin (2 * m)} (hab : a < b) (hw : 0 < (q.val ⟨0, by omega⟩).1) :
    (PerfectMatching.congr (slideModelToSum hm hn a b (q.val ⟨0, by omega⟩) hab hw).symm
      (sumMatching p q)).val (some (Sum.inl 0)) = none := by
  rw [PerfectMatching.congr_val_apply, Equiv.symm_symm]
  change slideSumToDart hm hn a b (q.val ⟨0, by omega⟩) hab hw
    (Sum.inr (q.val (q.val ⟨0, by omega⟩))) = none
  rw [(TauCeti.isPerfectMatching_iff.mp q.2).1 ⟨0, by omega⟩]
  simp [slideSumToDart]

private theorem slide_M_model_inl1 {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n)))
    {a b : Fin (2 * m)} (hab : a < b) (hpab : p.val a = b)
    (hw : 0 < (q.val ⟨0, by omega⟩).1) :
    (PerfectMatching.congr (slideModelToSum hm hn a b (q.val ⟨0, by omega⟩) hab hw).symm
      (sumMatching p q)).val (some (Sum.inl 1)) = some (Sum.inl 2) := by
  rw [PerfectMatching.congr_val_apply, Equiv.symm_symm]
  change slideSumToDart hm hn a b (q.val ⟨0, by omega⟩) hab hw (Sum.inl (p.val a)) =
    some (Sum.inl 2)
  rw [hpab]
  simp [slideSumToDart, show ¬ b.1 < a.1 by omega, show b.1 ≠ a.1 by omega]

private theorem slide_M_model_inl2 {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n)))
    {a b : Fin (2 * m)} (hab : a < b) (hpab : p.val a = b)
    (hw : 0 < (q.val ⟨0, by omega⟩).1) :
    (PerfectMatching.congr (slideModelToSum hm hn a b (q.val ⟨0, by omega⟩) hab hw).symm
      (sumMatching p q)).val (some (Sum.inl 2)) = some (Sum.inl 1) := by
  rw [PerfectMatching.congr_val_apply, Equiv.symm_symm]
  change slideSumToDart hm hn a b (q.val ⟨0, by omega⟩) hab hw (Sum.inl (p.val b)) =
    some (Sum.inl 1)
  have hpba : p.val b = a := by rw [← hpab]; exact (TauCeti.isPerfectMatching_iff.mp p.2).1 a
  rw [hpba]; simp [slideSumToDart]

private theorem slide_M_model_inr {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n)))
    {a b : Fin (2 * m)} (hab : a < b) (hpab : p.val a = b)
    (hw : 0 < (q.val ⟨0, by omega⟩).1) (u : Fin (2 * (m + n - 2))) :
    ∃ v : Fin (2 * (m + n - 2)),
      (PerfectMatching.congr (slideModelToSum hm hn a b (q.val ⟨0, by omega⟩) hab hw).symm
        (sumMatching p q)).val (some (Sum.inr u)) = some (Sum.inr v) := by
  let M := PerfectMatching.congr
    (slideModelToSum hm hn a b (q.val ⟨0, by omega⟩) hab hw).symm (sumMatching p q)
  have hM := (TauCeti.isPerfectMatching_iff.mp M.2).1
  have hnone : M.val none = some (Sum.inl 0) := slide_M_model_none hm hn p q hab hw
  have hinl0 : M.val (some (Sum.inl 0)) = none := slide_M_model_inl0 hm hn p q hab hw
  have hinl1 : M.val (some (Sum.inl 1)) = some (Sum.inl 2) :=
    slide_M_model_inl1 hm hn p q hab hpab hw
  have hinl2 : M.val (some (Sum.inl 2)) = some (Sum.inl 1) :=
    slide_M_model_inl2 hm hn p q hab hpab hw
  rcases h : M.val (some (Sum.inr u)) with _ | ⟨c, hc⟩ | v
  · have h' := congrArg M.val h; rw [hM, hnone] at h'; simp at h'
  · rcases c with _ | _ | _ | c
    · have h' := congrArg M.val h
      rw [show (⟨0, hc⟩ : Fin 3) = 0 from rfl] at h'; rw [hM, hinl0] at h'; simp at h'
    · have h' := congrArg M.val h
      rw [show (⟨0 + 1, hc⟩ : Fin 3) = 1 from rfl] at h'; rw [hM, hinl1] at h'; simp at h'
    · have h' := congrArg M.val h
      rw [show (⟨0 + 1 + 1, hc⟩ : Fin 3) = 2 from rfl] at h'; rw [hM, hinl2] at h'; simp at h'
    · omega
  · exact ⟨v, rfl⟩

private noncomputable def slideCfg {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n)))
    {a b : Fin (2 * m)} (hab : a < b) (hpab : p.val a = b)
    (hw : 0 < (q.val ⟨0, by omega⟩).1) : FourTermConfig (m + n - 2) :=
  let M := PerfectMatching.congr
    (slideModelToSum hm hn a b (q.val ⟨0, by omega⟩) hab hw).symm (sumMatching p q)
  let baseFun (u : Fin (2 * (m + n - 2))) : Fin (2 * (m + n - 2)) :=
    (slide_M_model_inr hm hn p q hab hpab hw u).choose
  have hbase : ∀ u, M.val (some (Sum.inr u)) = some (Sum.inr (baseFun u)) :=
    fun u ↦ (slide_M_model_inr hm hn p q hab hpab hw u).choose_spec
  have hbase_inv : ∀ u, baseFun (baseFun u) = u := fun u ↦ by
    have h1 := hbase u; have h2 := hbase (baseFun u)
    rw [← h1, (TauCeti.isPerfectMatching_iff.mp M.2).1] at h2
    exact Sum.inr.inj (Option.some.inj h2.symm)
  let baseMatch : PerfectMatching (Fin (2 * (m + n - 2))) :=
    ⟨⟨baseFun, baseFun, hbase_inv, hbase_inv⟩, (TauCeti.isPerfectMatching_iff).mpr
      ⟨hbase_inv, fun u hu ↦ by
        have h1 := hbase u; change baseFun u = u at hu; rw [hu] at h1
        exact (TauCeti.isPerfectMatching_iff.mp M.2).2 (some (Sum.inr u)) h1⟩⟩
  { a := (2 * n - 1 - (q.val ⟨0, by omega⟩).1) + a.1
    b := b.1 - a.1 - 1
    c := (2 * m - 1 - b.1) + ((q.val ⟨0, by omega⟩).1 - 1)
    sum_eq := by
      have := a.isLt; have := b.isLt; have : a.1 < b.1 := hab
      have := (q.val ⟨0, by omega⟩).isLt
      omega
    matching := baseMatch }

private theorem slideCfg_modelMatching {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n)))
    {a b : Fin (2 * m)} (hab : a < b) (hpab : p.val a = b)
    (hw : 0 < (q.val ⟨0, by omega⟩).1) :
    FourTermConfig.modelMatching (slideCfg hm hn p q hab hpab hw).matching =
      PerfectMatching.congr
        (slideModelToSum hm hn a b (q.val ⟨0, by omega⟩) hab hw).symm (sumMatching p q) := by
  apply PerfectMatching.ext; intro x
  rcases x with _ | ⟨c, hc⟩ | u
  · rw [FourTermConfig.modelMatching_none, slide_M_model_none]
  · rcases c with _ | _ | _ | c
    · rw [show (⟨0, hc⟩ : Fin 3) = 0 from rfl,
        FourTermConfig.modelMatching_inl_zero, slide_M_model_inl0]
    · rw [show (⟨0 + 1, hc⟩ : Fin 3) = 1 from rfl,
        FourTermConfig.modelMatching_inl_one, slide_M_model_inl1 hm hn p q hab hpab hw]
    · rw [show (⟨0 + 1 + 1, hc⟩ : Fin 3) = 2 from rfl,
        FourTermConfig.modelMatching_inl_two, slide_M_model_inl2 hm hn p q hab hpab hw]
    · omega
  · rw [FourTermConfig.modelMatching_inr]
    exact ((slide_M_model_inr hm hn p q hab hpab hw u).choose_spec).symm

private theorem slideCfg_a {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n)))
    {a b : Fin (2 * m)} (hab : a < b) (hpab : p.val a = b)
    (hw : 0 < (q.val ⟨0, by omega⟩).1) :
    (slideCfg hm hn p q hab hpab hw).a = (2 * n - 1 - (q.val ⟨0, by omega⟩).1) + a.1 := (rfl)

private theorem slideCfg_b {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n)))
    {a b : Fin (2 * m)} (hab : a < b) (hpab : p.val a = b)
    (hw : 0 < (q.val ⟨0, by omega⟩).1) :
    (slideCfg hm hn p q hab hpab hw).b = b.1 - a.1 - 1 := (rfl)

private theorem slideEquiv_lt {m n : ℕ} (hn : 0 < n) (t : ℕ) (ht : t ≤ 2 * m)
    (u : Fin (2 * (m + n))) (h : u.1 < t) :
    slideEquiv m n hn t ht u = Sum.inl ⟨u.1, by omega⟩ :=
  dite_eq_left h

private theorem slideEquiv_eq {m n : ℕ} (hn : 0 < n) (t : ℕ) (ht : t ≤ 2 * m)
    (u : Fin (2 * (m + n))) (h : u.1 = t) :
    slideEquiv m n hn t ht u = Sum.inr ⟨0, by omega⟩ := by
  change (if hi1 : u.1 < t then _ else if hi2 : u.1 = t then _ else _) = _
  rw [dite_eq_right (by omega), dite_eq_left h]

private theorem slideEquiv_le {m n : ℕ} (hn : 0 < n) (t : ℕ) (ht : t ≤ 2 * m)
    (u : Fin (2 * (m + n))) (h1 : t < u.1) (h2 : u.1 ≤ 2 * m) :
    slideEquiv m n hn t ht u = Sum.inl ⟨u.1 - 1, by omega⟩ := by
  change (if hi1 : u.1 < t then _ else if hi2 : u.1 = t then _
    else if hi3 : u.1 ≤ 2 * m then _ else _) = _
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h2]

private theorem slideEquiv_gt {m n : ℕ} (hn : 0 < n) (t : ℕ) (ht : t ≤ 2 * m)
    (u : Fin (2 * (m + n))) (h : 2 * m < u.1) :
    slideEquiv m n hn t ht u = Sum.inr ⟨u.1 - 2 * m, by omega⟩ := by
  change (if hi1 : u.1 < t then _ else if hi2 : u.1 = t then _
    else if hi3 : u.1 ≤ 2 * m then _ else _) = _
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]

private theorem slideDartToSum_inr_lt1 {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a b : Fin (2 * m)) (w : Fin (2 * n)) (hab : a < b) (hw : 0 < w.1)
    (v : Fin (2 * (m + n - 2))) (h1 : v.1 < 2 * n - 1 - w.1) :
    slideDartToSum hm hn a b w hab hw (some (Sum.inr v)) =
      Sum.inr ⟨w.1 + 1 + v.1, by have := w.isLt; omega⟩ :=
  dite_eq_left h1

private theorem slideDartToSum_inr_lt2 {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a b : Fin (2 * m)) (w : Fin (2 * n)) (hab : a < b) (hw : 0 < w.1)
    (v : Fin (2 * (m + n - 2))) (h1 : 2 * n - 1 - w.1 ≤ v.1)
    (h2 : v.1 < (2 * n - 1 - w.1) + a.1) :
    slideDartToSum hm hn a b w hab hw (some (Sum.inr v)) =
      Sum.inl ⟨v.1 - (2 * n - 1 - w.1), by have := a.isLt; omega⟩ := by
  change (if _ : _ then _ else if _ : _ then _ else _) = _
  rw [dite_eq_right (by omega), dite_eq_left h2]

private theorem slideDartToSum_inr_lt3 {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a b : Fin (2 * m)) (w : Fin (2 * n)) (hab : a < b) (hw : 0 < w.1)
    (v : Fin (2 * (m + n - 2))) (h2 : (2 * n - 1 - w.1) + a.1 ≤ v.1)
    (h3 : v.1 < (2 * n - 1 - w.1) + a.1 + (b.1 - a.1 - 1)) :
    slideDartToSum hm hn a b w hab hw (some (Sum.inr v)) =
      Sum.inl ⟨a.1 + 1 + (v.1 - ((2 * n - 1 - w.1) + a.1)), by have := b.isLt; omega⟩ := by
  change (if _ : _ then _ else if _ : _ then _ else if _ : _ then _ else _) = _
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h3]

private theorem slideDartToSum_inr_lt4 {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a b : Fin (2 * m)) (w : Fin (2 * n)) (hab : a < b) (hw : 0 < w.1)
    (v : Fin (2 * (m + n - 2)))
    (h3 : (2 * n - 1 - w.1) + a.1 + (b.1 - a.1 - 1) ≤ v.1)
    (h4 : v.1 < (2 * n - 1 - w.1) + a.1 + (b.1 - a.1 - 1) + (2 * m - 1 - b.1)) :
    slideDartToSum hm hn a b w hab hw (some (Sum.inr v)) =
      Sum.inl ⟨b.1 + 1 + (v.1 - ((2 * n - 1 - w.1) + a.1 + (b.1 - a.1 - 1))),
        by omega⟩ := by
  change (if _ : _ then _ else if _ : _ then _ else if _ : _ then _
    else if _ : _ then _ else _) = _
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h4]

private theorem slideDartToSum_inr_ge4 {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a b : Fin (2 * m)) (w : Fin (2 * n)) (hab : a < b) (hw : 0 < w.1)
    (v : Fin (2 * (m + n - 2)))
    (h4 : (2 * n - 1 - w.1) + a.1 + (b.1 - a.1 - 1) + (2 * m - 1 - b.1) ≤ v.1) :
    slideDartToSum hm hn a b w hab hw (some (Sum.inr v)) =
      Sum.inr ⟨1 + (v.1 - ((2 * n - 1 - w.1) + a.1 + (b.1 - a.1 - 1) + (2 * m - 1 - b.1))),
        by have := v.isLt; have := a.isLt; have := b.isLt; have := w.isLt
           have : a.1 < b.1 := hab; omega⟩ := by
  change (if _ : _ then _ else if _ : _ then _ else if _ : _ then _
    else if _ : _ then _ else _) = _
  rw [dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega)]

private theorem slideCfg_dartEquiv_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n)))
    {a b : Fin (2 * m)} (hab : a < b) (hpab : p.val a = b)
    (hw : 0 < (q.val ⟨0, by omega⟩).1)
    (idx : Fin 4) (t : ℕ) (ht : t ≤ 2 * m)
    (htidx : (idx = 0 ∧ t = a.1) ∨ (idx = 1 ∧ t = a.1 + 1) ∨
      (idx = 2 ∧ t = b.1) ∨ (idx = 3 ∧ t = b.1 + 1))
    (j : Fin (2 * (m + n - 2 + 2))) :
    slideModelToSum hm hn a b (q.val ⟨0, by omega⟩) hab hw
        ((slideCfg hm hn p q hab hpab hw).dartEquiv idx j) =
      slideEquiv m n hn t ht ((finCastEquiv (by omega : 2 * (m + n - 2 + 2) = 2 * (m + n)))
        ((finRotate (2 * (m + n - 2 + 2)) ^ (2 * m + (q.val ⟨0, by omega⟩).1)) j)) := by
  let w := q.val ⟨0, by omega⟩
  have hwlt := w.isLt
  let L₁ := 2 * n - 1 - w.1
  let L₃ := b.1 - a.1 - 1
  let u := (finCastEquiv (by omega : 2 * (m + n - 2 + 2) = 2 * (m + n)))
    ((finRotate (2 * (m + n - 2 + 2)) ^ (2 * m + w.1)) j)
  have hu : u.1 = if j.1 < 1 + L₁ then 2 * m + w.1 + j.1 else j.1 - (1 + L₁) := by
    change ((finRotate (2 * (m + n - 2 + 2)) ^ (2 * m + w.1)) j).1 = _
    rw [Fin.coe_finRotate_pow]
    have hjlt := j.isLt
    by_cases hj1 : j.1 < 1 + L₁
    · rw [ite_eq_left hj1, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [ite_eq_right hj1, show j.1 + (2 * m + w.1) = 2 * (m + n - 2 + 2) +
          (j.1 - (1 + L₁)) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  change slideDartToSum hm hn a b w hab hw ((slideCfg hm hn p q hab hpab hw).dartEquiv idx j) =
    slideEquiv m n hn t ht u
  rw [dartEquiv_eq_of_lt_a]
  simp only [slideCfg_a, slideCfg_b]
  change slideDartToSum hm hn a b w hab hw (if hj0 : j.1 = 0 then some (Sum.inl 0)
    else if hja : j.1 ≤ L₁ + a.1 then some (Sum.inr ⟨j.1 - 1, _⟩)
    else if hjb : j.1 ≤ L₁ + a.1 + L₃ + 3 then _ else some (Sum.inr ⟨j.1 - 4, _⟩)) =
    slideEquiv m n hn t ht u
  -- Step 1: Match the `0`-endpoint and upper `q`-arc (`j.1 < 1 + L₁`).
  by_cases hj0 : j.1 = 0
  · rw [dite_eq_left hj0]
    have hu0 : u.1 = 2 * m + w.1 := by rw [hu, ite_eq_left (by omega), hj0, Nat.add_zero]
    rw [slideEquiv_gt hn t ht u (by omega)]
    exact congrArg Sum.inr (Fin.ext (by simp [hu0]))
  · rw [dite_eq_right hj0]
    by_cases hj1 : j.1 < 1 + L₁
    · rw [dite_eq_left (by omega), slideDartToSum_inr_lt1 _ _ _ _ _ _ _ _ (by simp; omega)]
      have hu1 : u.1 = 2 * m + w.1 + j.1 := by rw [hu, ite_eq_left hj1]
      rw [slideEquiv_gt hn t ht u (by omega)]
      exact congrArg Sum.inr (Fin.ext (by simp [hu1]; omega))
    · have hu2 : u.1 = j.1 - (1 + L₁) := by rw [hu, ite_eq_right hj1]
      -- Step 2: Match the prefix `p`-arc before `a` and suffix arc after `b + 1`.
      by_cases hja : j.1 ≤ L₁ + a.1
      · have hult : u.1 < t := by
          rcases htidx with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            · have : a.1 < b.1 := hab; omega
        rw [dite_eq_left hja, slideDartToSum_inr_lt2 _ _ _ _ _ _ _ _ (by simp; omega)
          (by simp; omega), slideEquiv_lt hn t ht u hult]
        exact congrArg Sum.inl (Fin.ext (by simp [hu2]; omega))
      · rw [dite_eq_right hja]
        by_cases hjb : j.1 ≤ L₁ + a.1 + L₃ + 3
        · rw [dite_eq_left hjb]
          -- Step 3: Match the 4-term middle window around `a` and `b` for each `idx : Fin 4`.
          rcases htidx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [ite_eq_left (by decide)]
            by_cases h1 : j.1 = L₁ + a.1 + 1
            · rw [dite_eq_left h1, slideEquiv_eq hn _ ht u (by omega)]
              exact congrArg Sum.inr (Fin.ext rfl)
            · rw [dite_eq_right h1]
              by_cases h2 : j.1 = L₁ + a.1 + 2
              · rw [dite_eq_left h2, slideEquiv_le hn _ ht u (by omega) (by omega)]
                exact congrArg Sum.inl (Fin.ext (by simp [hu2]; omega))
              · rw [dite_eq_right h2]
                by_cases h3 : j.1 ≤ L₁ + a.1 + L₃ + 2
                · rw [dite_eq_left h3, slideDartToSum_inr_lt3 _ _ _ _ _ _ _ _ (by simp; omega)
                    (by simp; omega), slideEquiv_le hn _ ht u (by omega) (by omega)]
                  exact congrArg Sum.inl (Fin.ext (by simp [hu2]; omega))
                · rw [dite_eq_right h3, slideEquiv_le hn _ ht u (by omega) (by omega)]
                  exact congrArg Sum.inl (Fin.ext (by simp [hu2]; omega))
          · rw [ite_eq_right (by decide), ite_eq_left (by decide)]
            by_cases h1 : j.1 = L₁ + a.1 + 1
            · rw [dite_eq_left h1, slideEquiv_lt hn _ ht u (by omega)]
              exact congrArg Sum.inl (Fin.ext (by simp [hu2]; omega))
            · rw [dite_eq_right h1]
              by_cases h2 : j.1 = L₁ + a.1 + 2
              · rw [dite_eq_left h2, slideEquiv_eq hn _ ht u (by omega)]
                exact congrArg Sum.inr (Fin.ext rfl)
              · rw [dite_eq_right h2]
                by_cases h3 : j.1 ≤ L₁ + a.1 + L₃ + 2
                · rw [dite_eq_left h3, slideDartToSum_inr_lt3 _ _ _ _ _ _ _ _ (by simp; omega)
                    (by simp; omega), slideEquiv_le hn _ ht u (by omega) (by omega)]
                  exact congrArg Sum.inl (Fin.ext (by simp [hu2]; omega))
                · rw [dite_eq_right h3, slideEquiv_le hn _ ht u (by omega) (by omega)]
                  exact congrArg Sum.inl (Fin.ext (by simp [hu2]; omega))
          · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
            by_cases h1 : j.1 = L₁ + a.1 + 1
            · rw [dite_eq_left h1, slideEquiv_lt hn _ ht u (by omega)]
              exact congrArg Sum.inl (Fin.ext (by simp [hu2]; omega))
            · rw [dite_eq_right h1]
              by_cases h2 : j.1 ≤ L₁ + a.1 + L₃ + 1
              · rw [dite_eq_left h2, slideDartToSum_inr_lt3 _ _ _ _ _ _ _ _ (by simp; omega)
                  (by simp; omega), slideEquiv_lt hn _ ht u (by omega)]
                exact congrArg Sum.inl (Fin.ext (by simp [hu2]; omega))
              · rw [dite_eq_right h2]
                by_cases h3 : j.1 = L₁ + a.1 + L₃ + 2
                · rw [dite_eq_left h3, slideEquiv_eq hn _ ht u (by omega)]
                  exact congrArg Sum.inr (Fin.ext rfl)
                · rw [dite_eq_right h3, slideEquiv_le hn _ ht u (by omega) (by omega)]
                  exact congrArg Sum.inl (Fin.ext (by simp [hu2]; omega))
          · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
            by_cases h1 : j.1 = L₁ + a.1 + 1
            · rw [dite_eq_left h1, slideEquiv_lt hn _ ht u (by omega)]
              exact congrArg Sum.inl (Fin.ext (by simp [hu2]; omega))
            · rw [dite_eq_right h1]
              by_cases h2 : j.1 ≤ L₁ + a.1 + L₃ + 1
              · rw [dite_eq_left h2, slideDartToSum_inr_lt3 _ _ _ _ _ _ _ _ (by simp; omega)
                  (by simp; omega), slideEquiv_lt hn _ ht u (by omega)]
                exact congrArg Sum.inl (Fin.ext (by simp [hu2]; omega))
              · rw [dite_eq_right h2]
                by_cases h3 : j.1 = L₁ + a.1 + L₃ + 2
                · rw [dite_eq_left h3, slideEquiv_lt hn _ ht u (by omega)]
                  exact congrArg Sum.inl (Fin.ext (by simp [hu2]; omega))
                · rw [dite_eq_right h3, slideEquiv_eq hn _ ht u (by omega)]
                  exact congrArg Sum.inr (Fin.ext rfl)
        · rw [dite_eq_right hjb]
          have hgt : t < u.1 := by
            rcases htidx with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
              · have : a.1 < b.1 := hab; omega
          by_cases h4 : j.1 - 4 < L₁ + a.1 + L₃ + (2 * m - 1 - b.1)
          · have : b.1 < 2 * m := b.isLt
            have : a.1 < b.1 := hab
            rw [slideDartToSum_inr_lt4 _ _ _ _ _ _ _ _ (by simp; omega) (by simp; omega),
              slideEquiv_le hn t ht u hgt (by omega)]
            exact congrArg Sum.inl (Fin.ext (by simp [hu2]; omega))
          · have : j.1 < 2 * (m + n - 2 + 2) := j.isLt
            have : a.1 < b.1 := hab
            rw [slideDartToSum_inr_ge4 _ _ _ _ _ _ _ _ (by simp; omega),
              slideEquiv_gt hn t ht u (by omega)]
            exact congrArg Sum.inr (Fin.ext (by simp [hu2]; omega))

private theorem eqRec_symm_eqRec {α : ℕ → Type*} {a b : ℕ} (h : a = b) (x : α b) :
    h ▸ (h.symm ▸ x) = x := by
  subst h; rfl

private theorem eqRec_vassilievOf {a b : ℕ} (h : a = b) (R : Type*) [CommRing R]
    (c : ChordDiagram a) :
    h ▸ VassilievModule.of a R c = VassilievModule.of b R (h ▸ c) := by
  subst h; rfl

private theorem eqRec_vassiliev_fourTerm {a b : ℕ} (h : a = b) (R : Type*) [CommRing R]
    (x₁ x₂ x₃ x₄ : VassilievModule a R)
    (hx : h ▸ x₁ - h ▸ x₂ + h ▸ x₃ - h ▸ x₄ = 0) :
    x₁ - x₂ + x₃ - x₄ = 0 := by
  subst h; exact hx

private theorem eqRec_vassiliev_eq {a b : ℕ} (h : a = b) (R : Type*) [CommRing R]
    {x y : VassilievModule a R} (hxy : h ▸ x = h ▸ y) : x = y := by
  subst h; exact hxy

private theorem eqRec_chordDiagram_eq {a b : ℕ} (h : a = b)
    {c₁ c₂ : ChordDiagram a} (hc : h ▸ c₁ = h ▸ c₂) : c₁ = c₂ := by
  subst h; exact hc

private theorem slide_diag_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n)))
    {a b : Fin (2 * m)} (hab : a < b) (hpab : p.val a = b)
    (hw : 0 < (q.val ⟨0, by omega⟩).1)
    (idx : Fin 4) (t : ℕ) (ht : t ≤ 2 * m)
    (htidx : (idx = 0 ∧ t = a.1) ∨ (idx = 1 ∧ t = a.1 + 1) ∨
      (idx = 2 ∧ t = b.1) ∨ (idx = 3 ∧ t = b.1 + 1)) :
    ChordDiagram.mk (slideMatching hn p q t ht) =
      (by omega : m + n = m + n - 2 + 2) ▸
        (slideCfg hm hn p q hab hpab hw).chordDiagram idx := by
  have hk2 : m + n - 2 + 2 = m + n := by omega
  let e : Fin (2 * (m + n - 2 + 2)) ≃ FourTermConfig.ModelDart (m + n - 2) :=
    (finCastEquiv (by omega : 2 * (m + n - 2 + 2) = 2 * (m + n))).trans
      ((slideEquiv m n hn t ht).trans
        (slideModelToSum hm hn a b (q.val ⟨0, by omega⟩) hab hw).symm)
  have hM_eq : PerfectMatching.congr e.symm
      (FourTermConfig.modelMatching (slideCfg hm hn p q hab hpab hw).matching) =
      castMatching hk2.symm (slideMatching hn p q t ht) := by
    rw [slideCfg_modelMatching]; apply PerfectMatching.ext; intro x; apply Fin.ext
    rw [castMatching_val]
    simp only [e, slideMatching, PerfectMatching.congr_val_apply,
      Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  have hcast : ChordDiagram.mk (castMatching hk2.symm (slideMatching hn p q t ht)) =
      (slideCfg hm hn p q hab hpab hw).chordDiagram idx := by
    rw [← hM_eq]
    refine chordDiagram_eq_of_congr_dartEquiv (slideCfg hm hn p q hab hpab hw) idx e
      (2 * m + (q.val ⟨0, by omega⟩).1) fun j ↦ ?_
    apply (slideModelToSum hm hn a b (q.val ⟨0, by omega⟩) hab hw).injective
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact (slideCfg_dartEquiv_eq hm hn p q hab hpab hw idx t ht htidx j).symm
  rw [castMatching_chordDiagram] at hcast
  have hcast' := congrArg (fun z ↦ hk2.symm.symm ▸ z) hcast
  rwa [eqRec_symm_eqRec hk2] at hcast'

private theorem slide_fourTerm {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n)))
    (R : Type*) [CommRing R] {a b : Fin (2 * m)} (hab : a < b) (hpab : p.val a = b) :
    VassilievModule.of (m + n) R (ChordDiagram.mk (slideMatching hn p q a.1 (by omega))) -
      VassilievModule.of (m + n) R (ChordDiagram.mk (slideMatching hn p q (a.1 + 1) (by omega))) +
      VassilievModule.of (m + n) R (ChordDiagram.mk (slideMatching hn p q b.1 (by omega))) -
      VassilievModule.of (m + n) R
        (ChordDiagram.mk (slideMatching hn p q (b.1 + 1) (by omega))) = 0 := by
  have hw : 0 < (q.val ⟨0, by omega⟩).1 := by
    by_contra h0
    have hw0 : q.val ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (Nat.eq_zero_of_not_pos h0)
    exact (TauCeti.isPerfectMatching_iff.mp q.2).2 ⟨0, by omega⟩ hw0
  rw [slide_diag_eq hm hn p q hab hpab hw 0 a.1 (by omega) (Or.inl ⟨rfl, rfl⟩),
    slide_diag_eq hm hn p q hab hpab hw 1 (a.1 + 1) (by omega) (Or.inr (Or.inl ⟨rfl, rfl⟩)),
    slide_diag_eq hm hn p q hab hpab hw 2 b.1 (by omega) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
    slide_diag_eq hm hn p q hab hpab hw 3 (b.1 + 1) (by omega)
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))]
  exact VassilievModule.fourTerm
    ⟨m + n - 2, by omega, slideCfg hm hn p q hab hpab hw, rfl, rfl, rfl, rfl⟩

/-- Connected sum on the right in `VassilievModule` is invariant under cyclic shift. -/
theorem of_connectedSum_cyclicShift_right {m n : ℕ}
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n)))
    (R : Type*) [CommRing R] :
    VassilievModule.of (m + n) R (ChordDiagram.mk (p.connectedSum q.cyclicShift)) =
      VassilievModule.of (m + n) R (ChordDiagram.mk (p.connectedSum q)) := by
  -- Step 1: Handle the degenerate cases `n = 0` and `m = 0`.
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hq : q.cyclicShift = q := by apply PerfectMatching.ext; intro i; exact Fin.elim0 i
    rw [hq]
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 : ∀ r : PerfectMatching (Fin (2 * n)),
          castMatching (Nat.zero_add n) (p.connectedSum r) = r := fun r ↦ by
        apply PerfectMatching.ext; intro i; apply Fin.ext
        rw [castMatching_val, PerfectMatching.connectedSum_val_ge p r _ (by omega)]
        simp
      have hL := congrArg ChordDiagram.mk (h0 q.cyclicShift)
      have hR := congrArg ChordDiagram.mk (h0 q)
      rw [castMatching_chordDiagram] at hL hR
      have hmk : ChordDiagram.mk q.cyclicShift = ChordDiagram.mk q := ChordDiagram.mk_cyclicShift q
      rw [← hL, ← hR] at hmk
      rw [eqRec_chordDiagram_eq (Nat.zero_add n) hmk]
    · -- Step 2: Express the difference as a telescoping sum over `t ∈ [0, 2 * m)`.
      have h0 : ChordDiagram.mk (slideMatching hn p q 0 (Nat.zero_le _)) =
          ChordDiagram.mk (p.connectedSum q.cyclicShift) := by
        rw [← ChordDiagram.mk_cyclicShift (slideMatching hn p q 0 (Nat.zero_le _)),
          slideMatching_zero_cyclicShift]
      have h2m : ChordDiagram.mk (slideMatching hn p q (2 * m) le_rfl) =
          ChordDiagram.mk (p.connectedSum q) := by
        rw [slideMatching_two_mul]
      rw [← h0, ← h2m]
      let f (t : ℕ) : VassilievModule (m + n) R :=
        if ht : t ≤ 2 * m then
          VassilievModule.of (m + n) R (ChordDiagram.mk (slideMatching hn p q t ht))
        else 0
      have hf (t : ℕ) (ht : t ≤ 2 * m) : f t =
          VassilievModule.of (m + n) R (ChordDiagram.mk (slideMatching hn p q t ht)) :=
        dite_eq_left ht
      suffices hdiff : f 0 - f (2 * m) = 0 by
        rw [hf 0 (Nat.zero_le _), hf (2 * m) le_rfl] at hdiff
        exact sub_eq_zero.mp hdiff
      have htel : f 0 - f (2 * m) = ∑ i : Fin (2 * m), (f i.1 - f (i.1 + 1)) := by
        rw [Fin.sum_univ_eq_sum_range (fun t ↦ f t - f (t + 1)) (2 * m)]
        exact (Finset.sum_range_sub' f (2 * m)).symm
      rw [htel]
      -- Step 3: Pair left and right chord endpoints via `p.val` and cancel each `(4T)` quadruple.
      let L : Finset (Fin (2 * m)) := Finset.univ.filter fun i ↦ i < p.val i
      let R' : Finset (Fin (2 * m)) := Finset.univ.filter fun i ↦ ¬ i < p.val i
      have hsplit : ∑ i : Fin (2 * m), (f i.1 - f (i.1 + 1)) =
          (∑ i ∈ L, (f i.1 - f (i.1 + 1))) + (∑ i ∈ R', (f i.1 - f (i.1 + 1))) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i < p.val i)
          (fun i ↦ f i.1 - f (i.1 + 1))).symm
      have hbij : ∑ i ∈ R', (f i.1 - f (i.1 + 1)) =
          ∑ i ∈ L, (f (p.val i).1 - f ((p.val i).1 + 1)) := by
        refine Finset.sum_bij (fun i _ ↦ p.val i) (fun i hi ↦ ?_)
          (fun i₁ _ i₂ _ h ↦ p.val.injective h)
          (fun j hj ↦ ⟨p.val j, ?_, (TauCeti.isPerfectMatching_iff.mp p.2).1 j⟩)
          (fun i _ ↦ by simp only [(TauCeti.isPerfectMatching_iff.mp p.2).1])
        · simp only [R', Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
          simp only [L, Finset.mem_filter, Finset.mem_univ, true_and,
            (TauCeti.isPerfectMatching_iff.mp p.2).1]
          exact lt_of_le_of_ne hi ((TauCeti.isPerfectMatching_iff.mp p.2).2 i)
        · simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [R', Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
            (TauCeti.isPerfectMatching_iff.mp p.2).1]
          exact le_of_lt hj
      rw [hsplit, hbij, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [hf i.1 (by omega), hf (i.1 + 1) (by omega),
        hf (p.val i).1 (by omega), hf ((p.val i).1 + 1) (by omega)]
      have h4 := slide_fourTerm hm hn p q R hi rfl
      abel_nf at h4 ⊢
      exact h4

/-- Connected sum in `VassilievModule` is invariant under cyclic equivalence in the right
factor. -/
theorem of_connectedSum_cyclicEquiv_right {m n : ℕ}
    (p : PerfectMatching (Fin (2 * m))) {q q' : PerfectMatching (Fin (2 * n))}
    (h : q.CyclicEquiv n q') (R : Type*) [CommRing R] :
    VassilievModule.of (m + n) R (ChordDiagram.mk (p.connectedSum q')) =
      VassilievModule.of (m + n) R (ChordDiagram.mk (p.connectedSum q)) := by
  obtain ⟨k, rfl⟩ := (PerfectMatching.cyclicEquiv_iff n q q').mp h
  clear h
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (q := q.cyclicShift), of_connectedSum_cyclicShift_right]

/-- Connected sum in `VassilievModule` is invariant under cyclic equivalence in the left
factor. -/
theorem of_connectedSum_cyclicEquiv_left {m n : ℕ}
    {p p' : PerfectMatching (Fin (2 * m))} (h : p.CyclicEquiv m p')
    (q : PerfectMatching (Fin (2 * n))) (R : Type*) [CommRing R] :
    VassilievModule.of (m + n) R (ChordDiagram.mk (p'.connectedSum q)) =
      VassilievModule.of (m + n) R (ChordDiagram.mk (p.connectedSum q)) := by
  have h1 := connectedSum_cyclic_comm_matching p' q
  have h2 := connectedSum_cyclic_comm_matching p q
  rw [castMatching_chordDiagram] at h1 h2
  have hR := of_connectedSum_cyclicEquiv_right q h R
  rw [← h1, ← h2] at hR
  rw [← eqRec_vassilievOf (Nat.add_comm m n) R, ← eqRec_vassilievOf (Nat.add_comm m n) R] at hR
  exact eqRec_vassiliev_eq (Nat.add_comm m n) R hR

/-- Connected sum with a fixed right matching satisfies `(4T)` in the left argument. -/
theorem of_connectedSum_fourTerm_left {m n : ℕ}
    {c₁ c₂ c₃ c₄ : ChordDiagram m} (h4T : IsFourTermTuple c₁ c₂ c₃ c₄)
    (p₁ p₂ p₃ p₄ : PerfectMatching (Fin (2 * m)))
    (hp₁ : ChordDiagram.mk p₁ = c₁) (hp₂ : ChordDiagram.mk p₂ = c₂)
    (hp₃ : ChordDiagram.mk p₃ = c₃) (hp₄ : ChordDiagram.mk p₄ = c₄)
    (q : PerfectMatching (Fin (2 * n))) (R : Type*) [CommRing R] :
    VassilievModule.of (m + n) R (ChordDiagram.mk (p₁.connectedSum q)) -
      VassilievModule.of (m + n) R (ChordDiagram.mk (p₂.connectedSum q)) +
      VassilievModule.of (m + n) R (ChordDiagram.mk (p₃.connectedSum q)) -
      VassilievModule.of (m + n) R (ChordDiagram.mk (p₄.connectedSum q)) = 0 := by
  rcases h4T with ⟨r, hr, cfg, rfl, rfl, rfl, rfl⟩
  subst hr
  have heq : ∀ (idx : Fin 4) (p : PerfectMatching (Fin (2 * (r + 2)))),
      ChordDiagram.mk p = cfg.chordDiagram idx →
      VassilievModule.of ((r + 2) + n) R (ChordDiagram.mk (p.connectedSum q)) =
        VassilievModule.of ((r + 2) + n) R
          (ChordDiagram.mk ((cfg.diagram idx).connectedSum q)) := fun idx p hp ↦ by
    rw [FourTermConfig.chordDiagram_def, ChordDiagram.mk_eq_iff] at hp
    exact (of_connectedSum_cyclicEquiv_left hp q R).symm
  rw [heq 0 p₁ hp₁, heq 1 p₂ hp₂, heq 2 p₃ hp₃, heq 3 p₄ hp₄]
  let cfg' : FourTermConfig (r + n) :=
    { a := cfg.a, b := cfg.b, c := cfg.c + 2 * n
      sum_eq := by have := cfg.sum_eq; omega
      matching := cfg.matching.connectedSum q }
  have hk : r + 2 + n = (r + n) + 2 := by omega
  have hcast : ∀ idx : Fin 4,
      hk ▸ VassilievModule.of ((r + 2) + n) R (ChordDiagram.mk ((cfg.diagram idx).connectedSum q)) =
      VassilievModule.of ((r + n) + 2) R (cfg'.chordDiagram idx) := fun idx ↦ by
    have hd := congrArg ChordDiagram.mk (connectedSum_fourTerm_left cfg q idx)
    rw [castMatching_chordDiagram hk] at hd
    rw [eqRec_vassilievOf hk R, hd, FourTermConfig.chordDiagram_def]
  have h0 := VassilievModule.fourTerm (R := R) ⟨r + n, rfl, cfg', rfl, rfl, rfl, rfl⟩
  rw [← hcast 0, ← hcast 1, ← hcast 2, ← hcast 3] at h0
  exact eqRec_vassiliev_fourTerm hk R _ _ _ _ h0

/-- Connected sum with a fixed left matching satisfies `(4T)` in the right argument. -/
theorem of_connectedSum_fourTerm_right {m n : ℕ}
    (p : PerfectMatching (Fin (2 * m)))
    {c₁ c₂ c₃ c₄ : ChordDiagram n} (h4T : IsFourTermTuple c₁ c₂ c₃ c₄)
    (q₁ q₂ q₃ q₄ : PerfectMatching (Fin (2 * n)))
    (hq₁ : ChordDiagram.mk q₁ = c₁) (hq₂ : ChordDiagram.mk q₂ = c₂)
    (hq₃ : ChordDiagram.mk q₃ = c₃) (hq₄ : ChordDiagram.mk q₄ = c₄)
    (R : Type*) [CommRing R] :
    VassilievModule.of (m + n) R (ChordDiagram.mk (p.connectedSum q₁)) -
      VassilievModule.of (m + n) R (ChordDiagram.mk (p.connectedSum q₂)) +
      VassilievModule.of (m + n) R (ChordDiagram.mk (p.connectedSum q₃)) -
      VassilievModule.of (m + n) R (ChordDiagram.mk (p.connectedSum q₄)) = 0 := by
  have hcomm : ∀ q : PerfectMatching (Fin (2 * n)),
      Nat.add_comm m n ▸ VassilievModule.of (m + n) R (ChordDiagram.mk (p.connectedSum q)) =
      VassilievModule.of (n + m) R (ChordDiagram.mk (q.connectedSum p)) := fun q ↦ by
    have hd := connectedSum_cyclic_comm_matching p q
    rw [castMatching_chordDiagram] at hd
    rw [eqRec_vassilievOf (Nat.add_comm m n) R, hd]
  have hL := of_connectedSum_fourTerm_left h4T q₁ q₂ q₃ q₄ hq₁ hq₂ hq₃ hq₄ p R
  rw [← hcomm q₁, ← hcomm q₂, ← hcomm q₃, ← hcomm q₄] at hL
  exact eqRec_vassiliev_fourTerm (Nat.add_comm m n) R _ _ _ _ hL

/-! ### 3. Unit Laws and Low-Degree Connected Sums -/

/-- Connected sum with `emptyChordMatching` on the left is the identity up to cast. -/
theorem connectedSum_empty_left {n : ℕ} (q : PerfectMatching (Fin (2 * n))) :
    castMatching (Nat.zero_add n) (emptyChordMatching.connectedSum q) = q := by
  apply PerfectMatching.ext; intro i; apply Fin.ext
  rw [castMatching_val, @connectedSum_val_ge' 0 n emptyChordMatching q i.1
    (by have := i.isLt; omega) (by omega)]
  simp

/-- Connected sum with `emptyChordMatching` on the right is the identity up to cast. -/
theorem connectedSum_empty_right {m : ℕ} (p : PerfectMatching (Fin (2 * m))) :
    castMatching (Nat.add_zero m) (p.connectedSum emptyChordMatching) = p := by
  apply PerfectMatching.ext; intro i; apply Fin.ext
  exact (castMatching_val (Nat.add_zero m) (p.connectedSum emptyChordMatching) i).trans
    (@connectedSum_val_lt' m 0 p emptyChordMatching i.1
      (by have := i.isLt; omega) (by have := i.isLt; omega))

/-- `singleChordMatching # singleChordMatching` equals `nonIntersectingTwoMatching`. -/
theorem singleChord_connectedSum_singleChord :
    castMatching (rfl : 1 + 1 = 2) (singleChordMatching.connectedSum singleChordMatching) =
      nonIntersectingTwoMatching := by
  apply PerfectMatching.ext; intro i; apply Fin.ext
  rw [castMatching_val]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    rcases i with ⟨_ | _ | _ | _ | k, hk⟩
    · left; rfl
    · right; left; rfl
    · right; right; left; rfl
    · right; right; right; rfl
    · exfalso; omega
  let s : PerfectMatching (Fin (2 * 1)) := singleChordMatching
  rcases hi with rfl | rfl | rfl | rfl
  · change ((s.connectedSum s).val ⟨0, by decide⟩).1 = (nonIntersectingTwoMatching.val 0).1
    rw [@connectedSum_val_lt' 1 1 s s 0 (by decide) (by decide),
      singleChordMatching_val, nonIntersectingTwoMatching_val]; decide
  · change ((s.connectedSum s).val ⟨1, by decide⟩).1 = (nonIntersectingTwoMatching.val 1).1
    rw [@connectedSum_val_lt' 1 1 s s 1 (by decide) (by decide),
      singleChordMatching_val, nonIntersectingTwoMatching_val]; decide
  · change ((s.connectedSum s).val ⟨2, by decide⟩).1 = (nonIntersectingTwoMatching.val 2).1
    rw [@connectedSum_val_ge' 1 1 s s 2 (by decide) (by decide),
      singleChordMatching_val, nonIntersectingTwoMatching_val]; decide
  · change ((s.connectedSum s).val ⟨3, by decide⟩).1 = (nonIntersectingTwoMatching.val 3).1
    rw [@connectedSum_val_ge' 1 1 s s 3 (by decide) (by decide),
      singleChordMatching_val, nonIntersectingTwoMatching_val]; decide

end PaperLib.KnotTheory.Vassiliev
