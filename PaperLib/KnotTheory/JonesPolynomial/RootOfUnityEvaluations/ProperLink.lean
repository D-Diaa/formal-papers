/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.JonesPolynomial.RootOfUnityEvaluations.JonesLinking
public import TauCeti.KnotTheory.Markov.Components

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import TauCeti.KnotTheory.BraidWord.Equivalence

/-!
# Proper Links and Component Total Linking Numbers

This module builds directly on precompiled `TauCeti` braid and Markov-braid carriers (via
`JonesLinking` and `TauCeti.KnotTheory.Markov.Components`). It defines the per-component total
linking number `componentTotalLinking` and the proper-link predicate `IsProperLink` for closed
Markov braids, and proves parity, Markov invariance, knot properness, and invariance under adding
an uncrossed strand. All results are proved under standard Lean axioms.
-/

public section

namespace KnotTheory.BMWTangleJonesRoots

open TauCeti

/-! ### Section 1: Component Total Linking Number and Proper Links -/

/-- Twice the signed count of crossings in `w` separating `S` from `Sᶜ`, relative to prefix
permutation `ρ`. -/
@[expose] def properLinkWordDoubledLinkingAux {n : ℕ} (S : Finset (Fin n))
    (ρ : Equiv.Perm (Fin n)) : BraidWord n → ℤ
  | [] => 0
  | (i, ε) :: w =>
    (if (ρ (BraidGroup.strand i) ∈ S ↔ ρ (BraidGroup.strandSucc i) ∈ S) then 0 else (ε : ℤ)) +
      properLinkWordDoubledLinkingAux S (ρ * BraidGroup.transposition i) w

@[simp]
theorem properLinkWordDoubledLinkingAux_nil {n : ℕ} (S : Finset (Fin n))
    (ρ : Equiv.Perm (Fin n)) : properLinkWordDoubledLinkingAux S ρ [] = 0 := rfl

@[simp]
theorem properLinkWordDoubledLinkingAux_cons {n : ℕ} (S : Finset (Fin n))
    (ρ : Equiv.Perm (Fin n)) (i : Fin (n - 1)) (ε : ℤˣ) (w : BraidWord n) :
    properLinkWordDoubledLinkingAux S ρ ((i, ε) :: w) =
      (if (ρ (BraidGroup.strand i) ∈ S ↔ ρ (BraidGroup.strandSucc i) ∈ S) then 0 else (ε : ℤ)) +
        properLinkWordDoubledLinkingAux S (ρ * BraidGroup.transposition i) w := rfl

/-- Twice the total linking number of a subset of strands `S` with its complement in `w`. -/
@[expose] def properLinkWordDoubledLinking {n : ℕ} (S : Finset (Fin n)) (w : BraidWord n) : ℤ :=
  properLinkWordDoubledLinkingAux S 1 w

/-- Defining formula for `properLinkWordDoubledLinking`. -/
theorem properLinkWordDoubledLinking_def {n : ℕ} (S : Finset (Fin n)) (w : BraidWord n) :
    properLinkWordDoubledLinking S w = properLinkWordDoubledLinkingAux S 1 w := rfl

@[simp]
theorem properLinkWordDoubledLinking_nil {n : ℕ} (S : Finset (Fin n)) :
    properLinkWordDoubledLinking S ([] : BraidWord n) = 0 := rfl

private lemma permHom_sigma_zpow {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) :
    BraidGroup.permHom n (BraidGroup.sigma i ^ (ε : ℤ)) = BraidGroup.transposition i := by
  rw [map_zpow, BraidGroup.permHom_sigma]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [BraidGroup.transposition_eq_swap]

private lemma properLinkWordDoubledLinkingAux_append {n : ℕ} (S : Finset (Fin n))
    (ρ : Equiv.Perm (Fin n)) (u v : BraidWord n) :
    properLinkWordDoubledLinkingAux S ρ (u ++ v) =
      properLinkWordDoubledLinkingAux S ρ u +
        properLinkWordDoubledLinkingAux S (ρ * BraidGroup.permHom n u.toBraid) v := by
  induction u generalizing ρ with
  | nil => simp [BraidWord.toBraid_nil]
  | cons x u ih =>
    rcases x with ⟨i, ε⟩
    simp only [List.cons_append, properLinkWordDoubledLinkingAux_cons, BraidWord.toBraid_cons,
      map_mul, permHom_sigma_zpow, ← mul_assoc]
    rw [ih, add_assoc]

private lemma properLinkWordDoubledLinkingAux_map_equiv {n : ℕ} (S : Finset (Fin n))
    (τ ρ : Equiv.Perm (Fin n)) (w : BraidWord n) :
    properLinkWordDoubledLinkingAux (S.map τ⁻¹.toEmbedding) ρ w =
      properLinkWordDoubledLinkingAux S (τ * ρ) w := by
  induction w generalizing ρ with
  | nil => rfl
  | cons x w ih =>
    rcases x with ⟨i, ε⟩
    have hm : ∀ s : Fin n, s ∈ S.map τ⁻¹.toEmbedding ↔ τ s ∈ S := fun s ↦ by
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨a, ha, has⟩ ↦ by rw [← has]; simpa using ha,
        fun h ↦ ⟨τ s, h, by simp⟩⟩
    rw [properLinkWordDoubledLinkingAux_cons, properLinkWordDoubledLinkingAux_cons]
    have hcond : (ρ (BraidGroup.strand i) ∈ S.map τ⁻¹.toEmbedding ↔
          ρ (BraidGroup.strandSucc i) ∈ S.map τ⁻¹.toEmbedding) ↔
        ((τ * ρ) (BraidGroup.strand i) ∈ S ↔ (τ * ρ) (BraidGroup.strandSucc i) ∈ S) := by
      simp only [Equiv.Perm.mul_apply, hm]
    rw [if_congr hcond rfl rfl, mul_assoc, ih]

private lemma properLinkWordDoubledLinking_insert {n : ℕ} (S : Finset (Fin n))
    (u v : BraidWord n) (i : Fin (n - 1)) (ε : ℤˣ) :
    properLinkWordDoubledLinking S (u ++ v) =
      properLinkWordDoubledLinking S (u ++ [(i, ε), (i, -ε)] ++ v) := by
  rw [properLinkWordDoubledLinking_def, properLinkWordDoubledLinking_def, List.append_assoc,
    properLinkWordDoubledLinkingAux_append, properLinkWordDoubledLinkingAux_append]
  congr 1
  set ρ := BraidGroup.permHom n u.toBraid
  simp only [List.cons_append, List.nil_append, properLinkWordDoubledLinkingAux_cons, one_mul,
    Equiv.Perm.mul_apply, BraidGroup.transposition_apply_strand,
    BraidGroup.transposition_apply_strandSucc, BraidGroup.mul_transposition_mul_self]
  by_cases h : ρ (BraidGroup.strand i) ∈ S ↔ ρ (BraidGroup.strandSucc i) ∈ S
  · rw [ite_eq_left_iff.mpr (fun hm ↦ absurd h hm),
      ite_eq_left_iff.mpr (fun hm ↦ absurd h.symm hm)]
    ring
  · have hs : ¬(ρ (BraidGroup.strandSucc i) ∈ S ↔ ρ (BraidGroup.strand i) ∈ S) :=
      fun h' ↦ h h'.symm
    rw [ite_eq_right_iff.mpr (fun hm ↦ absurd hm h),
      ite_eq_right_iff.mpr (fun hm ↦ absurd hm hs)]
    simp [Units.val_neg]

private lemma properLinkWordDoubledLinking_artinStep {n : ℕ} (S : Finset (Fin n))
    {u v : BraidWord n} (hs : BraidWord.ArtinStep u v) :
    properLinkWordDoubledLinking S u = properLinkWordDoubledLinking S v := by
  rw [properLinkWordDoubledLinking_def, properLinkWordDoubledLinking_def]
  cases hs with
  | commute u v h =>
    rename_i a b
    have htr := BraidGroup.transposition_mul_transposition_comm h
    have hnd := BraidGroup.nodup_strand_strandSucc_strand_strandSucc h
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have hba1 : BraidGroup.transposition b.1 (BraidGroup.strand a.1) = BraidGroup.strand a.1 := by
      rw [BraidGroup.transposition_eq_swap]; exact Equiv.swap_apply_of_ne_of_ne hnd.1.2.1 hnd.1.2.2
    have hba2 :
        BraidGroup.transposition b.1 (BraidGroup.strandSucc a.1) = BraidGroup.strandSucc a.1 := by
      rw [BraidGroup.transposition_eq_swap]; exact Equiv.swap_apply_of_ne_of_ne hnd.2.1.1 hnd.2.1.2
    have hab1 : BraidGroup.transposition a.1 (BraidGroup.strand b.1) = BraidGroup.strand b.1 := by
      rw [BraidGroup.transposition_eq_swap]
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hnd.1.2.1) (Ne.symm hnd.2.1.1)
    have hab2 :
        BraidGroup.transposition a.1 (BraidGroup.strandSucc b.1) = BraidGroup.strandSucc b.1 := by
      rw [BraidGroup.transposition_eq_swap]
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hnd.1.2.2) (Ne.symm hnd.2.1.2)
    rw [properLinkWordDoubledLinkingAux_append, properLinkWordDoubledLinkingAux_append]
    congr 1
    rw [properLinkWordDoubledLinkingAux_cons, properLinkWordDoubledLinkingAux_cons,
      properLinkWordDoubledLinkingAux_cons, properLinkWordDoubledLinkingAux_cons]
    simp only [one_mul, Equiv.Perm.mul_apply, hab1, hab2, hba1, hba2, mul_assoc, htr]
    ring
  | braid u v ε h =>
    rename_i i j
    have htr := BraidGroup.transposition_braid (Or.inl h.symm)
    rw [properLinkWordDoubledLinkingAux_append, properLinkWordDoubledLinkingAux_append]
    congr 1
    simp only [properLinkWordDoubledLinkingAux_cons, one_mul, mul_assoc, htr]
    have hsb := BraidGroup.strand_eq_strandSucc_of_succ h.symm
    have hne1 := (BraidGroup.strand_ne_strandSucc_of_succ h.symm).symm
    have hne2 : BraidGroup.strandSucc j ≠ BraidGroup.strandSucc i := fun h' ↦
      absurd (congrArg Fin.val h') (by simp [BraidGroup.val_strandSucc]; omega)
    have hta : BraidGroup.transposition i (BraidGroup.strandSucc j) = BraidGroup.strandSucc j := by
      rw [BraidGroup.transposition_eq_swap]; exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
    have htb : BraidGroup.transposition j (BraidGroup.strand i) = BraidGroup.strand i := by
      rw [BraidGroup.transposition_eq_swap, hsb]
      exact Equiv.swap_apply_of_ne_of_ne (BraidGroup.strand_ne_strandSucc i) hne1.symm
    have hstep1 : BraidGroup.transposition j (BraidGroup.strandSucc i) =
        BraidGroup.strandSucc j := by rw [← hsb, BraidGroup.transposition_apply_strand]
    simp only [Equiv.Perm.mul_apply, hsb, BraidGroup.transposition_apply_strandSucc,
      BraidGroup.transposition_apply_strand, hta, htb, hstep1]
    ring

private lemma properLinkWordDoubledLinking_eq_of_toBraid_eq {n : ℕ} (S : Finset (Fin n))
    {w w' : BraidWord n} (h : w.toBraid = w'.toBraid) :
    properLinkWordDoubledLinking S w = properLinkWordDoubledLinking S w' :=
  BraidWord.WordEquiv.induction
    (motive := fun u v ↦ properLinkWordDoubledLinking S u = properLinkWordDoubledLinking S v)
    (properLinkWordDoubledLinking_artinStep S)
    (fun hs ↦ by cases hs with
      | insert u v i ε => exact properLinkWordDoubledLinking_insert S u v i ε
      | delete u v i ε => exact (properLinkWordDoubledLinking_insert S u v i ε).symm)
    (fun _ ↦ rfl) (fun _ ih ↦ ih.symm) (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
    ((BraidWord.toBraid_eq_iff_wordEquiv (w := w) (w' := w')).mp h)

private noncomputable def prefixPerm {n : ℕ} (w : BraidWord n) (t : ℕ) : Equiv.Perm (Fin n) :=
  BraidGroup.permHom n (BraidWord.toBraid (w.take t))

private lemma prefixPerm_zero {n : ℕ} (w : BraidWord n) : prefixPerm w 0 = 1 := by
  simp [prefixPerm, BraidWord.toBraid_nil]

private lemma prefixPerm_length {n : ℕ} (w : BraidWord n) :
    prefixPerm w w.length = BraidGroup.permHom n w.toBraid := by
  simp [prefixPerm]

private lemma prefixPerm_succ {n : ℕ} (w : BraidWord n) {t : ℕ} (ht : t < w.length) :
    prefixPerm w (t + 1) = prefixPerm w t * BraidGroup.transposition w[t].1 := by
  rw [prefixPerm, List.take_add_one, List.getElem?_eq_getElem ht]
  change BraidGroup.permHom n (BraidWord.toBraid (w.take t ++ [w[t]])) = _
  rw [BraidWord.toBraid_append, map_mul, BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one,
    permHom_sigma_zpow, prefixPerm]

private noncomputable def strandCountBelow {n : ℕ} (w : BraidWord n) (S : Finset (Fin n))
    (t l : ℕ) : ℕ :=
  (Finset.univ.filter fun r : Fin n ↦ r.val < l ∧ prefixPerm w t r ∈ S).card

private lemma strandCountBelow_length {n : ℕ} (w : BraidWord n) (S : Finset (Fin n))
    (hS : ∀ r : Fin n, BraidGroup.permHom n w.toBraid r ∈ S ↔ r ∈ S) (l : ℕ) :
    strandCountBelow w S w.length l = strandCountBelow w S 0 l := by
  simp only [strandCountBelow, prefixPerm_length, prefixPerm_zero, Equiv.Perm.one_apply, hS]

private lemma strandCountBelow_succ_eq_sum {n : ℕ} (w : BraidWord n) (S : Finset (Fin n))
    {t : ℕ} (ht : t < w.length) (l : ℕ) :
    (strandCountBelow w S (t + 1) l : ℤ) =
      ∑ r : Fin n,
        if (BraidGroup.transposition w[t].1 r).val < l ∧ prefixPerm w t r ∈ S then (1 : ℤ)
        else 0 := by
  rw [strandCountBelow, Finset.card_filter, Nat.cast_sum]
  simp_rw [apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
  let τ := BraidGroup.transposition w[t].1
  refine (Fintype.sum_equiv τ _ (fun r ↦
    if r.val < l ∧ prefixPerm w (t + 1) r ∈ S then (1 : ℤ) else 0) fun r ↦ ?_).symm
  rw [prefixPerm_succ w ht,
    ← Equiv.Perm.mul_apply (f := prefixPerm w t * BraidGroup.transposition w[t].1) (g := τ)]
  dsimp only [τ]
  rw [mul_assoc, BraidGroup.transposition_mul_self, mul_one]

private lemma strandCountBelow_succ_ne {n : ℕ} (w : BraidWord n) (S : Finset (Fin n))
    {t : ℕ} (ht : t < w.length) {l : ℕ} (hl : l ≠ w[t].1.val + 1) :
    strandCountBelow w S (t + 1) l = strandCountBelow w S t l := by
  have hlt : ∀ r : Fin n, (BraidGroup.transposition w[t].1 r).val < l ↔ r.val < l := fun r ↦ by
    rw [BraidGroup.val_transposition_apply]; split_ifs with h1 h2 <;> omega
  refine Int.ofNat.inj ?_
  change (strandCountBelow w S (t + 1) l : ℤ) = (strandCountBelow w S t l : ℤ)
  rw [strandCountBelow_succ_eq_sum w S ht l, strandCountBelow, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [hlt]
  split_ifs <;> rfl

private lemma strandCountBelow_succ_eq {n : ℕ} (w : BraidWord n) (S : Finset (Fin n))
    {t : ℕ} (ht : t < w.length) :
    (strandCountBelow w S (t + 1) (w[t].1.val + 1) : ℤ) -
        (strandCountBelow w S t (w[t].1.val + 1) : ℤ) =
      (if prefixPerm w t (BraidGroup.strandSucc w[t].1) ∈ S then (1 : ℤ) else 0) -
        (if prefixPerm w t (BraidGroup.strand w[t].1) ∈ S then (1 : ℤ) else 0) := by
  set i := w[t].1
  have hti : w[t].1 = i := rfl
  rw [strandCountBelow_succ_eq_sum w S ht (i.val + 1), strandCountBelow, Finset.card_filter,
    Nat.cast_sum]
  simp_rw [apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero, hti]
  rw [← Finset.sum_sub_distrib]
  have hne := BraidGroup.strand_ne_strandSucc i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (BraidGroup.strand i)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
  have h0 : ∑ r ∈ (Finset.univ.erase (BraidGroup.strand i)).erase (BraidGroup.strandSucc i),
      ((if (BraidGroup.transposition i r).val < i.val + 1 ∧ prefixPerm w t r ∈ S then (1 : ℤ)
        else 0) -
       (if r.val < i.val + 1 ∧ prefixPerm w t r ∈ S then (1 : ℤ) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    simp only [Finset.mem_erase] at hr
    have hval : (BraidGroup.transposition i r).val = r.val := by
      rw [BraidGroup.val_transposition_apply]
      have h1' : r.val ≠ i.val := fun h ↦ hr.2.1 (Fin.ext (by simp [h]))
      have h2' : r.val ≠ i.val + 1 := fun h ↦ hr.1 (Fin.ext (by simp [h]))
      simp [h1', h2']
    rw [hval]
    split_ifs <;> simp
  rw [h0, add_zero]
  have hlt1 : (BraidGroup.strand i).val < i.val + 1 := by simp
  have hlt2 : ¬(BraidGroup.strandSucc i).val < i.val + 1 := by simp
  have ht1 : ¬(BraidGroup.transposition i (BraidGroup.strand i)).val < i.val + 1 := by
    rw [BraidGroup.transposition_apply_strand]; simp
  have ht2 : (BraidGroup.transposition i (BraidGroup.strandSucc i)).val < i.val + 1 := by
    rw [BraidGroup.transposition_apply_strandSucc]; simp
  simp only [ht1, false_and, ↓reduceIte, hlt1, true_and, ht2, hlt2]
  split_ifs <;> simp

private lemma properLinkWordDoubledLinking_eq_sum_lt {n : ℕ} (S : Finset (Fin n)) (w : BraidWord n)
    :
    properLinkWordDoubledLinking S w =
      ∑ t : Fin w.length,
        if (prefixPerm w t (BraidGroup.strand w[t].1) ∈ S ↔
            prefixPerm w t (BraidGroup.strandSucc w[t].1) ∈ S) then 0
        else (w[t].2 : ℤ) := by
  have haux : ∀ (u v : BraidWord n),
      properLinkWordDoubledLinkingAux S (BraidGroup.permHom n u.toBraid) v =
        ∑ k : Fin v.length,
          if (prefixPerm (u ++ v) (u.length + k) (BraidGroup.strand v[k].1) ∈ S ↔
              prefixPerm (u ++ v) (u.length + k) (BraidGroup.strandSucc v[k].1) ∈ S) then 0
          else (v[k].2 : ℤ) := by
    intro u v
    induction v generalizing u with
    | nil => simp
    | cons x v ih =>
      rcases x with ⟨i, ε⟩
      rw [properLinkWordDoubledLinkingAux_cons]
      let e : Fin ((i, ε) :: v).length ≃ Fin (v.length + 1) := finCongr List.length_cons
      rw [Fintype.sum_equiv e _ (fun k : Fin (v.length + 1) ↦
        if (prefixPerm (u ++ (i, ε) :: v) (u.length + k)
            (BraidGroup.strand (((i, ε) :: v)[k.val]'(by
              rw [List.length_cons]; exact k.isLt)).1) ∈ S ↔
            prefixPerm (u ++ (i, ε) :: v) (u.length + k)
            (BraidGroup.strandSucc (((i, ε) :: v)[k.val]'(by
              rw [List.length_cons]; exact k.isLt)).1) ∈ S) then 0
        else ((((i, ε) :: v)[k.val]'(by
          rw [List.length_cons]; exact k.isLt)).2 : ℤ)) (fun k ↦ by
          simp [e, Fin.getElem_fin]),
        Fin.sum_univ_succ]
      have hperm : BraidGroup.permHom n (BraidWord.toBraid (u ++ [(i, ε)])) =
          BraidGroup.permHom n u.toBraid * BraidGroup.transposition i := by
        rw [BraidWord.toBraid_append, map_mul, BraidWord.toBraid_cons, BraidWord.toBraid_nil,
          mul_one, permHom_sigma_zpow]
      have hih := ih (u ++ [(i, ε)])
      rw [hperm] at hih
      rw [hih]
      congr 1
      · have hpref0 : prefixPerm (u ++ (i, ε) :: v) u.length =
            BraidGroup.permHom n u.toBraid := by simp [prefixPerm]
        simp only [Fin.val_zero, add_zero, List.getElem_cons_zero, hpref0]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [List.length_append, List.length_singleton, List.append_assoc,
          List.singleton_append, Fin.val_succ, List.getElem_cons_succ, Fin.getElem_fin]
        rw [show u.length + 1 + k.val = u.length + (k.val + 1) by omega]
  simpa [properLinkWordDoubledLinking_def, BraidWord.toBraid_nil] using haux [] w

private lemma zmod2_sum_crossings_level {n : ℕ} (S : Finset (Fin n)) (w : BraidWord n)
    (hS : ∀ r : Fin n, BraidGroup.permHom n w.toBraid r ∈ S ↔ r ∈ S) (i : Fin (n - 1)) :
    (∑ t : Fin w.length with w[t].1 = i,
      (if (prefixPerm w t (BraidGroup.strand i) ∈ S ↔
          prefixPerm w t (BraidGroup.strandSucc i) ∈ S) then (0 : ZMod 2) else 1)) = 0 := by
  let g : ℕ → ZMod 2 := fun t ↦
    (strandCountBelow w S (t + 1) (i.val + 1) : ZMod 2) -
      (strandCountBelow w S t (i.val + 1) : ZMod 2)
  have htel : (∑ t ∈ Finset.range w.length, g t) = 0 := by
    dsimp only [g]
    rw [Finset.sum_range_sub (fun t ↦ (strandCountBelow w S t (i.val + 1) : ZMod 2)),
      strandCountBelow_length w S hS, sub_self]
  have hstep : ∀ t : Fin w.length,
      (if w[t].1 = i then
        if (prefixPerm w t (BraidGroup.strand i) ∈ S ↔
            prefixPerm w t (BraidGroup.strandSucc i) ∈ S) then (0 : ZMod 2) else 1
      else 0) = g t.val := fun t ↦ by
    dsimp only [g]
    by_cases hti : w[t].1 = i
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hti h)]
      have hsucc := congrArg (Int.cast (R := ZMod 2)) (strandCountBelow_succ_eq w S t.isLt)
      simp only [Int.cast_sub, Int.cast_natCast] at hsucc
      rw [Fin.getElem_fin] at hti
      rw [hti] at hsucc
      rw [hsucc]
      by_cases ha : prefixPerm w ↑t (BraidGroup.strand i) ∈ S <;>
        by_cases hb : prefixPerm w ↑t (BraidGroup.strandSucc i) ∈ S <;>
        simp [ha, hb]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hti),
        strandCountBelow_succ_ne w S t.isLt (fun h ↦ by
          rw [Fin.getElem_fin] at hti
          exact hti (Fin.ext (Nat.succ.inj h.symm))), sub_self]
  rw [Finset.sum_filter]
  simp_rw [hstep]
  rw [Fin.sum_univ_eq_sum_range g, htel]

/-- For any `permHom n w.toBraid`-invariant subset `S` of strands,
`properLinkWordDoubledLinking S w` is always even. -/
theorem even_properLinkWordDoubledLinking {n : ℕ} (S : Finset (Fin n)) (w : BraidWord n)
    (hS : ∀ r : Fin n, BraidGroup.permHom n w.toBraid r ∈ S ↔ r ∈ S) :
    Even (properLinkWordDoubledLinking S w) := by
  rw [even_iff_two_dvd, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, properLinkWordDoubledLinking_eq_sum_lt, Int.cast_sum]
  have hz : ∀ t : Fin w.length,
      ((if (prefixPerm w t (BraidGroup.strand w[t].1) ∈ S ↔
          prefixPerm w t (BraidGroup.strandSucc w[t].1) ∈ S) then (0 : ℤ)
        else (w[t].2 : ℤ) : ℤ) : ZMod 2) =
      if (prefixPerm w t (BraidGroup.strand w[t].1) ∈ S ↔
          prefixPerm w t (BraidGroup.strandSucc w[t].1) ∈ S) then (0 : ZMod 2) else 1 := fun t ↦ by
    split_ifs with hc
    · rfl
    · have hu := Int.units_eq_one_or w[t].2
      rw [Fin.getElem_fin] at hu ⊢
      rcases hu with h | h <;> simp [h]
  simp_rw [hz]
  rw [← Finset.sum_fiberwise (g := fun t : Fin w.length ↦ w[t].1) (s := Finset.univ)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hcon : (∑ t : Fin w.length with w[t].1 = i,
      if (prefixPerm w t (BraidGroup.strand w[t].1) ∈ S ↔
          prefixPerm w t (BraidGroup.strandSucc w[t].1) ∈ S) then (0 : ZMod 2) else 1) =
      ∑ t : Fin w.length with w[t].1 = i,
        if (prefixPerm w t (BraidGroup.strand i) ∈ S ↔
            prefixPerm w t (BraidGroup.strandSucc i) ∈ S) then (0 : ZMod 2) else 1 := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hti : w[t].1 = i := (Finset.mem_filter.mp ht).2
    rw [hti]
  exact hcon.trans (zmod2_sum_crossings_level S w hS i)

private lemma properLinkWordDoubledLinking_append_singleton {n : ℕ} (S : Finset (Fin n))
    (x : Fin (n - 1) × ℤˣ) (v : BraidWord n)
    (hS : ∀ r : Fin n, BraidGroup.permHom n (BraidWord.toBraid (x :: v)) r ∈ S ↔ r ∈ S) :
    properLinkWordDoubledLinking (S.map (BraidGroup.transposition x.1).toEmbedding) (v ++ [x]) =
      properLinkWordDoubledLinking S (x :: v) := by
  rcases x with ⟨i, ε⟩
  set τ := BraidGroup.transposition i
  set σ := BraidGroup.permHom n (BraidWord.toBraid ((i, ε) :: v))
  have hτ2 : τ * τ = 1 := BraidGroup.transposition_mul_self i
  have hτinv : τ⁻¹ = τ := by rw [inv_eq_iff_mul_eq_one, hτ2]
  have hv : BraidGroup.permHom n v.toBraid = τ * σ := by
    simp only [σ, BraidWord.toBraid_cons, map_mul, permHom_sigma_zpow, ← mul_assoc, τ,
      BraidGroup.transposition_mul_self, one_mul]
  rw [properLinkWordDoubledLinking_def, properLinkWordDoubledLinking_def,
    properLinkWordDoubledLinkingAux_append, properLinkWordDoubledLinkingAux_cons,
    show S.map τ.toEmbedding = S.map τ⁻¹.toEmbedding by rw [hτinv],
    properLinkWordDoubledLinkingAux_map_equiv, mul_one,
    properLinkWordDoubledLinkingAux_cons, properLinkWordDoubledLinkingAux_nil, one_mul, add_zero]
  have hm : ∀ s : Fin n, s ∈ S.map τ⁻¹.toEmbedding ↔ τ s ∈ S := fun s ↦ by
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨a, ha, has⟩ ↦ by rw [← has]; simpa using ha,
      fun h ↦ ⟨τ s, h, by simp⟩⟩
  have hcond : (BraidGroup.permHom n v.toBraid (BraidGroup.strand i) ∈ S.map τ⁻¹.toEmbedding ↔
        BraidGroup.permHom n v.toBraid (BraidGroup.strandSucc i) ∈ S.map τ⁻¹.toEmbedding) ↔
      ((1 : Equiv.Perm (Fin n)) (BraidGroup.strand i) ∈ S ↔
        (1 : Equiv.Perm (Fin n)) (BraidGroup.strandSucc i) ∈ S) := by
    simp_rw [hm, hv, ← Equiv.Perm.mul_apply, ← mul_assoc, hτ2, one_mul, hS,
      Equiv.Perm.one_apply]
  rw [if_congr hcond rfl rfl, one_mul, add_comm]

private lemma properLinkWordDoubledLinking_conj {n : ℕ} (S : Finset (Fin (n + 1)))
    (u w : BraidWord (n + 1))
    (hS : ∀ r, BraidGroup.permHom (n + 1) (u.toBraid * w.toBraid * u.toBraid⁻¹) r ∈ S ↔ r ∈ S) :
    properLinkWordDoubledLinking (S.map (BraidGroup.permHom (n + 1) u.toBraid)⁻¹.toEmbedding) w =
      properLinkWordDoubledLinking S (u ++ w ++ (u.reverse.map fun x ↦ (x.1, -x.2))) := by
  let uInv : BraidWord (n + 1) := u.reverse.map fun x ↦ (x.1, -x.2)
  have huInv : uInv.toBraid = u.toBraid⁻¹ := BraidWord.toBraid_reverse_map_neg u
  have hrot : ∀ (pre : BraidWord (n + 1)) (T : Finset (Fin (n + 1))) (v : BraidWord (n + 1)),
      (∀ r, BraidGroup.permHom (n + 1) (pre ++ v).toBraid r ∈ T ↔ r ∈ T) →
      properLinkWordDoubledLinking
          (T.map (BraidGroup.permHom (n + 1) pre.toBraid)⁻¹.toEmbedding) (v ++ pre) =
        properLinkWordDoubledLinking T (pre ++ v) := by
    intro pre
    induction pre with
    | nil =>
      intro T v _
      rw [BraidWord.toBraid_nil, map_one, inv_one]
      simp only [List.append_nil, List.nil_append]
      congr 1; ext r; simp [Equiv.Perm.one_def]
    | cons x pre ih =>
      intro T v hT
      have hτinv : (BraidGroup.transposition x.1)⁻¹ = BraidGroup.transposition x.1 := by
        rw [inv_eq_iff_mul_eq_one, BraidGroup.transposition_mul_self]
      rw [List.cons_append, ← properLinkWordDoubledLinking_append_singleton T x (pre ++ v) hT,
        show v ++ x :: pre = (v ++ [x]) ++ pre by simp [List.append_assoc]]
      have hT' : ∀ r, BraidGroup.permHom (n + 1)
          (BraidWord.toBraid (pre ++ (v ++ [x]))) r ∈
          T.map (BraidGroup.transposition x.1).toEmbedding ↔
          r ∈ T.map (BraidGroup.transposition x.1).toEmbedding := by
        intro r
        have hperm : BraidGroup.permHom (n + 1) (BraidWord.toBraid (pre ++ (v ++ [x]))) =
            BraidGroup.transposition x.1 *
              BraidGroup.permHom (n + 1) (BraidWord.toBraid (x :: pre ++ v)) *
              BraidGroup.transposition x.1 := by
          simp only [BraidWord.toBraid_append, BraidWord.toBraid_cons, BraidWord.toBraid_nil,
            mul_one, map_mul, permHom_sigma_zpow, ← mul_assoc]
          rw [BraidGroup.transposition_mul_self, one_mul]
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, hperm, Equiv.Perm.mul_apply]
        have hm : ∀ s, (∃ a ∈ T, BraidGroup.transposition x.1 a = s) ↔
            BraidGroup.transposition x.1 s ∈ T := fun s ↦
          ⟨fun ⟨a, ha, has⟩ ↦ by rw [← has, ← Equiv.Perm.mul_apply,
              BraidGroup.transposition_mul_self, Equiv.Perm.one_apply]; exact ha,
           fun h ↦ ⟨BraidGroup.transposition x.1 s, h, by
              rw [← Equiv.Perm.mul_apply, BraidGroup.transposition_mul_self,
                Equiv.Perm.one_apply]⟩⟩
        rw [hm, hm, ← Equiv.Perm.mul_apply, BraidGroup.transposition_mul_self, Equiv.Perm.one_apply]
        simpa only [← List.cons_append] using hT ((BraidGroup.transposition x.1) r)
      have ihv := ih (T.map (BraidGroup.transposition x.1).toEmbedding) (v ++ [x]) hT'
      rw [← List.append_assoc] at ihv
      rw [← ihv]
      congr 1
      rw [Finset.map_map]
      congr 1
      ext a
      have heq : (BraidGroup.permHom (n + 1) (BraidWord.toBraid (x :: pre)))⁻¹ =
          (BraidGroup.permHom (n + 1) (BraidWord.toBraid pre))⁻¹ *
            BraidGroup.transposition x.1 := by
        rw [BraidWord.toBraid_cons, map_mul, permHom_sigma_zpow, mul_inv_rev, hτinv]
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
      rw [heq, Equiv.Perm.mul_apply]
  have htot : ∀ r, BraidGroup.permHom (n + 1) (u ++ (w ++ uInv)).toBraid r ∈ S ↔ r ∈ S := fun r ↦ by
    rw [BraidWord.toBraid_append, BraidWord.toBraid_append, huInv, ← mul_assoc]
    exact hS r
  have hr := hrot u S (w ++ uInv) htot
  rw [← List.append_assoc] at hr
  calc properLinkWordDoubledLinking (S.map (BraidGroup.permHom (n + 1) u.toBraid)⁻¹.toEmbedding) w
      = properLinkWordDoubledLinking
          (S.map (BraidGroup.permHom (n + 1) u.toBraid)⁻¹.toEmbedding) (w ++ uInv ++ u) :=
        properLinkWordDoubledLinking_eq_of_toBraid_eq _ (by
          rw [BraidWord.toBraid_append, BraidWord.toBraid_append, huInv, mul_assoc, inv_mul_cancel,
            mul_one])
    _ = properLinkWordDoubledLinking S (u ++ w ++ uInv) := hr

private lemma properLinkWordDoubledLinkingAux_strandIncl {n : ℕ}
    (S : Finset (Fin (n + 1))) (S' : Finset (Fin (n + 2)))
    (hSS' : ∀ r : Fin (n + 1), r.castSucc ∈ S' ↔ r ∈ S)
    (ρ : Equiv.Perm (Fin (n + 1))) (ρ' : Equiv.Perm (Fin (n + 2)))
    (hρ : ∀ r : Fin (n + 1), ρ' r.castSucc = (ρ r).castSucc) (w : BraidWord (n + 1)) :
    properLinkWordDoubledLinkingAux S' ρ' w.strandIncl =
      properLinkWordDoubledLinkingAux S ρ w := by
  induction w generalizing ρ ρ' with
  | nil =>
    rw [show BraidWord.strandIncl ([] : BraidWord (n + 1)) = [] by
      simp [BraidWord.strandIncl_def]]
    rfl
  | cons x w ih =>
    rcases x with ⟨i, ε⟩
    have hstep : ∀ r : Fin (n + 1),
        (ρ' * BraidGroup.transposition (n := n + 2) i.castSucc) r.castSucc =
          ((ρ * BraidGroup.transposition i) r).castSucc := fun r ↦ by
      simp only [Equiv.Perm.mul_apply, BraidGroup.transposition_eq_swap,
        BraidGroup.strand_castSucc, BraidGroup.strandSucc_castSucc]
      by_cases h1 : r = BraidGroup.strand i
      · subst h1; simp [hρ]
      · by_cases h2 : r = BraidGroup.strandSucc i
        · subst h2; simp [hρ]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
            Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (Fin.castSucc_injective _ h))
              (fun h ↦ h2 (Fin.castSucc_injective _ h)), hρ]
    let w' : BraidWord (n + 1) := w
    rw [show BraidWord.strandIncl ((i, ε) :: w') = (i.castSucc, ε) :: w'.strandIncl by
      simp [BraidWord.strandIncl_def],
      properLinkWordDoubledLinkingAux_cons, properLinkWordDoubledLinkingAux_cons]
    have hcond : (ρ' (BraidGroup.strand (n := n + 2) i.castSucc) ∈ S' ↔
          ρ' (BraidGroup.strandSucc (n := n + 2) i.castSucc) ∈ S') ↔
        (ρ (BraidGroup.strand i) ∈ S ↔ ρ (BraidGroup.strandSucc i) ∈ S) := by
      rw [BraidGroup.strand_castSucc, BraidGroup.strandSucc_castSucc, hρ, hρ, hSS', hSS']
    rw [if_congr hcond rfl rfl, ih _ _ hstep]

private lemma mk_permHom_apply {n : ℕ} (b : BraidGroup n) (r : Fin n) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid (BraidGroup.permHom n b))
      (BraidGroup.permHom n b r) = Quotient.mk _ r :=
  Quotient.sound (Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one]⟩)

private lemma properLinkWordDoubledLinking_stabilize {n : ℕ}
    (w : BraidWord (n + 1)) (ε : ℤˣ) (K : (⟨n, w.toBraid⟩ : MarkovBraid).Components)
    (S : Finset (Fin (n + 1))) (S' : Finset (Fin (n + 2)))
    (hS : ∀ r : Fin (n + 1), r ∈ S ↔ Quotient.mk _ r = K)
    (hS'_cast : ∀ r : Fin (n + 1), r.castSucc ∈ S' ↔ Quotient.mk _ r = K)
    (hS'_last : Fin.last (n + 1) ∈ S' ↔ Quotient.mk _ (Fin.last n) = K) :
    properLinkWordDoubledLinking S' (w.stabilize ε) = properLinkWordDoubledLinking S w := by
  rw [properLinkWordDoubledLinking_def, properLinkWordDoubledLinking_def, BraidWord.stabilize_def,
    properLinkWordDoubledLinkingAux_append, properLinkWordDoubledLinkingAux_cons,
    properLinkWordDoubledLinkingAux_nil, add_zero, one_mul,
    BraidWord.toBraid_strandIncl,
    show BraidGroup.strand (n := n + 2) (Fin.last n) = (Fin.last n).castSucc from
      Fin.ext (by simp),
    show BraidGroup.strandSucc (n := n + 2) (Fin.last n) = Fin.last (n + 1) from
      Fin.ext (by simp),
    BraidGroup.permHom_strandIncl_castSucc, BraidGroup.permHom_strandIncl_last]
  have hsc : Quotient.mk (Equiv.Perm.SameCycle.setoid (BraidGroup.permHom (n + 1) w.toBraid))
      (BraidGroup.permHom (n + 1) w.toBraid (Fin.last n)) =
      Quotient.mk _ (Fin.last n) :=
    mk_permHom_apply w.toBraid (Fin.last n)
  have hlast_iff : ((BraidGroup.permHom (n + 1) w.toBraid (Fin.last n)).castSucc ∈ S' ↔
      Fin.last (n + 1) ∈ S') := by
    rw [hS'_cast, hS'_last, hsc]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlast_iff h), add_zero]
  exact properLinkWordDoubledLinkingAux_strandIncl S S' (fun r ↦ (hS'_cast r).trans (hS r).symm)
    1 1 (fun _ ↦ rfl) w

private noncomputable def componentFinset (β : MarkovBraid) (K : β.Components) :
    Finset (Fin (β.predStrands + 1)) := by
  classical
  exact Finset.univ.filter fun r ↦ Quotient.mk _ r = K

private lemma mem_componentFinset {β : MarkovBraid} (K : β.Components)
    (r : Fin (β.predStrands + 1)) : r ∈ componentFinset β K ↔ Quotient.mk _ r = K := by
  classical
  simp [componentFinset]

/-- Total linking number of component `K` with the rest of the link in a Markov braid closure. -/
noncomputable def componentTotalLinking (β : MarkovBraid) (K : β.Components) : ℤ :=
  properLinkWordDoubledLinking (componentFinset β K)
    (BraidWord.toBraid_surjective β.braid).choose / 2

/-- `componentTotalLinking β K` can be computed from any braid word representing `β.braid` and
any finset representing `K`. -/
theorem componentTotalLinking_eq_of_toBraid_eq {β : MarkovBraid} (K : β.Components)
    {w : BraidWord (β.predStrands + 1)} (hw : w.toBraid = β.braid)
    (S : Finset (Fin (β.predStrands + 1))) (hS : ∀ r, r ∈ S ↔ Quotient.mk _ r = K) :
    componentTotalLinking β K = properLinkWordDoubledLinking S w / 2 := by
  rw [componentTotalLinking]
  have hfin : componentFinset β K = S := by ext r; rw [mem_componentFinset, hS]
  rw [hfin]
  congr 1
  exact properLinkWordDoubledLinking_eq_of_toBraid_eq S
    ((BraidWord.toBraid_surjective β.braid).choose_spec.trans hw.symm)

private lemma two_mul_componentTotalLinking {β : MarkovBraid} (K : β.Components)
    {w : BraidWord (β.predStrands + 1)} (hw : w.toBraid = β.braid) :
    2 * componentTotalLinking β K =
      properLinkWordDoubledLinking (componentFinset β K) w := by
  rw [componentTotalLinking_eq_of_toBraid_eq K hw (componentFinset β K) (mem_componentFinset K)]
  have hev := even_properLinkWordDoubledLinking (componentFinset β K) w fun r ↦ by
    rw [mem_componentFinset, mem_componentFinset, hw, mk_permHom_apply]
  obtain ⟨m, hm⟩ := hev
  omega

private lemma eq_of_two_mul_eq {a b : ℤ} (h : 2 * a = 2 * b) : a = b := by omega

/-- Conjugation preserves `componentTotalLinking` along `MarkovBraid.conjComponentsEquiv`. -/
theorem componentTotalLinking_conjComponentsEquiv {n : ℕ} (b c : BraidGroup (n + 1))
    (K : (⟨n, b⟩ : MarkovBraid).Components) :
    componentTotalLinking ⟨n, c * b * c⁻¹⟩ (MarkovBraid.conjComponentsEquiv b c K) =
      componentTotalLinking ⟨n, b⟩ K := by
  obtain ⟨u, rfl⟩ := BraidWord.toBraid_surjective c
  obtain ⟨w, rfl⟩ := BraidWord.toBraid_surjective b
  let uInv : BraidWord (n + 1) := u.reverse.map fun x ↦ (x.1, -x.2)
  have huInv : uInv.toBraid = u.toBraid⁻¹ := BraidWord.toBraid_reverse_map_neg u
  have h1 := two_mul_componentTotalLinking (MarkovBraid.conjComponentsEquiv w.toBraid u.toBraid K)
    (w := u ++ w ++ uInv) (by rw [BraidWord.toBraid_append, BraidWord.toBraid_append, huInv])
  have h2 := two_mul_componentTotalLinking K (w := w) rfl
  have hS : ∀ r, BraidGroup.permHom (n + 1) (u.toBraid * w.toBraid * u.toBraid⁻¹) r ∈
      componentFinset ⟨n, u.toBraid * w.toBraid * u.toBraid⁻¹⟩
        (MarkovBraid.conjComponentsEquiv w.toBraid u.toBraid K) ↔
      r ∈ componentFinset ⟨n, u.toBraid * w.toBraid * u.toBraid⁻¹⟩
        (MarkovBraid.conjComponentsEquiv w.toBraid u.toBraid K) := fun r ↦ by
    rw [mem_componentFinset, mem_componentFinset, mk_permHom_apply]
  have hconj := (properLinkWordDoubledLinking_conj
    (componentFinset ⟨n, u.toBraid * w.toBraid * u.toBraid⁻¹⟩
      (MarkovBraid.conjComponentsEquiv w.toBraid u.toBraid K)) u w hS).symm
  have hset : (componentFinset ⟨n, u.toBraid * w.toBraid * u.toBraid⁻¹⟩
      (MarkovBraid.conjComponentsEquiv w.toBraid u.toBraid K)).map
      (BraidGroup.permHom (n + 1) u.toBraid)⁻¹.toEmbedding =
      componentFinset ⟨n, w.toBraid⟩ K := by
    ext r
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_componentFinset]
    constructor
    · rintro ⟨a, ha, rfl⟩
      change Quotient.mk _ ((BraidGroup.permHom (n + 1) u.toBraid).symm a) = K
      rw [← MarkovBraid.conjComponentsEquiv_symm_mk]
      exact (Equiv.symm_apply_eq _).mpr ha
    · intro hr
      refine ⟨BraidGroup.permHom (n + 1) u.toBraid r, ?_, by simp⟩
      rw [← MarkovBraid.conjComponentsEquiv_mk]
      exact congrArg _ hr
  rw [hset] at hconj
  exact eq_of_two_mul_eq (h1.trans (hconj.trans h2.symm))

private lemma componentTotalLinking_stabilize_aux {n : ℕ} (w : BraidWord (n + 1)) (ε : ℤˣ)
    (K : (⟨n, w.toBraid⟩ : MarkovBraid).Components)
    (b' : BraidGroup (n + 2)) (hb' : (w.stabilize ε).toBraid = b')
    (e : (⟨n, w.toBraid⟩ : MarkovBraid).Components ≃ (⟨n + 1, b'⟩ : MarkovBraid).Components)
    (he_mk : ∀ r : Fin (n + 1), e (Quotient.mk _ r) = Quotient.mk _ r.castSucc)
    (he_last : e.symm (Quotient.mk _ (Fin.last (n + 1))) = Quotient.mk _ (Fin.last n)) :
    componentTotalLinking ⟨n + 1, b'⟩ (e K) = componentTotalLinking ⟨n, w.toBraid⟩ K := by
  let β' : MarkovBraid := ⟨n + 1, b'⟩
  have h1 := two_mul_componentTotalLinking (β := β') (e K) hb'
  have h2 := two_mul_componentTotalLinking (β := ⟨n, w.toBraid⟩) K rfl
  have hcast : ∀ r : Fin (n + 1), r.castSucc ∈ componentFinset β' (e K) ↔ Quotient.mk _ r = K :=
    fun r ↦ by
      rw [mem_componentFinset, ← he_mk r]
      exact e.injective.eq_iff
  have hlast : Fin.last (n + 1) ∈ componentFinset β' (e K) ↔ Quotient.mk _ (Fin.last n) = K := by
    rw [mem_componentFinset, ← Equiv.symm_apply_eq e, he_last]
  have hst := properLinkWordDoubledLinking_stabilize w ε K (componentFinset ⟨n, w.toBraid⟩ K)
    (componentFinset β' (e K)) (mem_componentFinset K) hcast hlast
  refine eq_of_two_mul_eq ?_
  change 2 * componentTotalLinking β' (e K) = 2 * componentTotalLinking ⟨n, w.toBraid⟩ K
  rw [h1, hst, ← h2]

/-- Positive stabilization preserves `componentTotalLinking` along `stabilizeComponentsEquiv`. -/
theorem componentTotalLinking_stabilizeComponentsEquiv {n : ℕ} (b : BraidGroup (n + 1))
    (K : (⟨n, b⟩ : MarkovBraid).Components) :
    componentTotalLinking ⟨n + 1, BraidGroup.strandIncl b * BraidGroup.sigma (Fin.last n)⟩
        (MarkovBraid.stabilizeComponentsEquiv b K) = componentTotalLinking ⟨n, b⟩ K := by
  obtain ⟨w, rfl⟩ := BraidWord.toBraid_surjective b
  refine componentTotalLinking_stabilize_aux w 1 K _
    (by rw [BraidWord.toBraid_stabilize, Units.val_one, _root_.zpow_one])
    (MarkovBraid.stabilizeComponentsEquiv w.toBraid)
    (fun r ↦ MarkovBraid.stabilizeComponentsEquiv_mk w.toBraid r)
    (MarkovBraid.stabilizeComponentsEquiv_symm_mk_last w.toBraid)

/-- Negative stabilization preserves `componentTotalLinking` along
`stabilizeInvComponentsEquiv`. -/
theorem componentTotalLinking_stabilizeInvComponentsEquiv {n : ℕ} (b : BraidGroup (n + 1))
    (K : (⟨n, b⟩ : MarkovBraid).Components) :
    componentTotalLinking
        ⟨n + 1, BraidGroup.strandIncl b * (BraidGroup.sigma (n := n + 2) (Fin.last n))⁻¹⟩
        (MarkovBraid.stabilizeInvComponentsEquiv b K) = componentTotalLinking ⟨n, b⟩ K := by
  obtain ⟨w, rfl⟩ := BraidWord.toBraid_surjective b
  refine componentTotalLinking_stabilize_aux w (-1) K _
    (by rw [BraidWord.toBraid_stabilize, Units.val_neg, Units.val_one, _root_.zpow_neg_one])
    (MarkovBraid.stabilizeInvComponentsEquiv w.toBraid)
    (fun r ↦ MarkovBraid.stabilizeInvComponentsEquiv_mk w.toBraid r)
    (MarkovBraid.stabilizeInvComponentsEquiv_symm_mk_last w.toBraid)

/-- A Markov braid closes to a **proper link** when every component has even total linking number
with the union of the remaining components. -/
def IsProperLink (β : MarkovBraid) : Prop :=
  ∀ K : β.Components, Even (componentTotalLinking β K)

/-- Unfolding characterization of `IsProperLink`. -/
theorem isProperLink_iff (β : MarkovBraid) :
    IsProperLink β ↔ ∀ K : β.Components, Even (componentTotalLinking β K) := Iff.rfl

private lemma isProperLink_iff_of_isMarkovMove {β γ : MarkovBraid} (h : IsMarkovMove β γ) :
    IsProperLink β ↔ IsProperLink γ := by
  cases h with
  | conj b c =>
    refine ⟨fun hβ K ↦ ?_, fun hγ K ↦ ?_⟩
    · rw [← componentTotalLinking_conjComponentsEquiv b c K]
      exact hβ (MarkovBraid.conjComponentsEquiv b c K)
    · have h1 := hγ ((MarkovBraid.conjComponentsEquiv b c).symm K)
      rw [← componentTotalLinking_conjComponentsEquiv b c] at h1
      simpa only [Equiv.apply_symm_apply] using h1
  | stabilize b =>
    refine ⟨fun hβ K ↦ ?_, fun hγ K ↦ ?_⟩
    · rw [← componentTotalLinking_stabilizeComponentsEquiv b K]
      exact hβ (MarkovBraid.stabilizeComponentsEquiv b K)
    · have h1 := hγ ((MarkovBraid.stabilizeComponentsEquiv b).symm K)
      rw [← componentTotalLinking_stabilizeComponentsEquiv b] at h1
      simpa only [Equiv.apply_symm_apply] using h1
  | stabilizeInv b =>
    refine ⟨fun hβ K ↦ ?_, fun hγ K ↦ ?_⟩
    · rw [← componentTotalLinking_stabilizeInvComponentsEquiv b K]
      exact hβ (MarkovBraid.stabilizeInvComponentsEquiv b K)
    · have h1 := hγ ((MarkovBraid.stabilizeInvComponentsEquiv b).symm K)
      rw [← componentTotalLinking_stabilizeInvComponentsEquiv b] at h1
      simpa only [Equiv.apply_symm_apply] using h1

/-- Properness of a closed braid is invariant under Markov equivalence. -/
theorem IsProperLink.of_markovEquiv {β γ : MarkovBraid} (h : MarkovEquiv β γ)
    (hβ : IsProperLink β) : IsProperLink γ :=
  (MarkovEquiv.induction (motive := fun β γ ↦ IsProperLink β ↔ IsProperLink γ)
    isProperLink_iff_of_isMarkovMove (fun _ ↦ Iff.rfl) (fun _ ih ↦ ih.symm)
    (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂) h).mp hβ

/-- Every knot (`β.componentCount = 1`) is a proper link. -/
theorem isProperLink_of_componentCount_eq_one {β : MarkovBraid}
    (hβ : β.componentCount = 1) : IsProperLink β := by
  intro K
  obtain ⟨w, hw⟩ := BraidWord.toBraid_surjective β.braid
  have hmul := two_mul_componentTotalLinking K hw
  have hall : ∀ a b : Fin (β.predStrands + 1),
      (BraidGroup.permHom (β.predStrands + 1) β.braid).SameCycle a b := by
    rw [componentCount_eq_orbitCount] at hβ
    exact orbitCount_le_one_iff.mp (le_of_eq hβ)
  have hS : componentFinset β K = Finset.univ := by
    ext r; rw [mem_componentFinset]; simp only [Finset.mem_univ, iff_true]
    induction K using Quotient.inductionOn with
    | _ s => exact Quotient.sound (hall r s)
  have hzero : ∀ (ρ : Equiv.Perm (Fin (β.predStrands + 1))) (u : BraidWord (β.predStrands + 1)),
      properLinkWordDoubledLinkingAux Finset.univ ρ u = 0 := fun ρ u ↦ by
    induction u generalizing ρ with
    | nil => rfl
    | cons x u ih =>
      rcases x with ⟨i, ε⟩
      rw [properLinkWordDoubledLinkingAux_cons,
        ite_eq_left_iff.mpr (fun h ↦ absurd (iff_of_true (Finset.mem_univ _) (Finset.mem_univ _))
          h), zero_add, ih]
  rw [hS, properLinkWordDoubledLinking_def, hzero] at hmul
  rw [eq_of_two_mul_eq (hmul.trans (mul_zero 2).symm)]
  exact Even.zero

/-- Adding an uncrossed strand preserves properness. -/
theorem isProperLink_strandIncl_iff {n : ℕ} (b : BraidGroup (n + 1)) :
    IsProperLink ⟨n + 1, BraidGroup.strandIncl b⟩ ↔ IsProperLink ⟨n, b⟩ := by
  obtain ⟨w, rfl⟩ := BraidWord.toBraid_surjective b
  have hlast_fix : ∀ k : ℤ,
      (BraidGroup.permHom (n + 2) (BraidGroup.strandIncl w.toBraid) ^ k) (Fin.last (n + 1)) =
        Fin.last (n + 1) := fun k ↦ by
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [_root_.zpow_add_one, Equiv.Perm.mul_apply, BraidGroup.permHom_strandIncl_last, ih]
    | pred m ih =>
      have hinv :
          (BraidGroup.permHom (n + 2) (BraidGroup.strandIncl w.toBraid))⁻¹ (Fin.last (n + 1)) =
            Fin.last (n + 1) :=
        (BraidGroup.permHom (n + 2) (BraidGroup.strandIncl w.toBraid)).injective (by
          rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
            BraidGroup.permHom_strandIncl_last])
      rw [_root_.zpow_sub_one, Equiv.Perm.mul_apply, hinv, ih]
  have hpow : ∀ (k : ℤ) (a : Fin (n + 1)),
      (BraidGroup.permHom (n + 2) (BraidGroup.strandIncl w.toBraid) ^ k) a.castSucc =
        ((BraidGroup.permHom (n + 1) w.toBraid ^ k) a).castSucc := fun k a ↦ by
    induction k using Int.induction_on generalizing a with
    | zero => simp
    | succ m ih =>
      rw [_root_.zpow_add_one, _root_.zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        BraidGroup.permHom_strandIncl_castSucc, ih]
    | pred m ih =>
      have hinv : ∀ c : Fin (n + 1),
          (BraidGroup.permHom (n + 2) (BraidGroup.strandIncl w.toBraid))⁻¹ c.castSucc =
            ((BraidGroup.permHom (n + 1) w.toBraid)⁻¹ c).castSucc := fun c ↦
        (BraidGroup.permHom (n + 2) (BraidGroup.strandIncl w.toBraid)).injective (by
          rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
            BraidGroup.permHom_strandIncl_castSucc, ← Equiv.Perm.mul_apply, mul_inv_cancel,
            Equiv.Perm.one_apply])
      rw [_root_.zpow_sub_one, _root_.zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        hinv, ih]
  have hsc : ∀ a b : Fin (n + 1),
      (BraidGroup.permHom (n + 2) (BraidGroup.strandIncl w.toBraid)).SameCycle
          a.castSucc b.castSucc ↔
        (BraidGroup.permHom (n + 1) w.toBraid).SameCycle a b := fun a b ↦
    ⟨fun ⟨k, hk⟩ ↦ ⟨k, Fin.castSucc_injective _ (by rw [← hpow]; exact hk)⟩,
     fun ⟨k, hk⟩ ↦ ⟨k, by rw [hpow, hk]⟩⟩
  have hcomp_eq : ∀ (K : (⟨n, w.toBraid⟩ : MarkovBraid).Components),
      componentTotalLinking ⟨n + 1, BraidGroup.strandIncl w.toBraid⟩
        (Quotient.map Fin.castSucc (fun a b h ↦ (hsc a b).mpr h) K) =
      componentTotalLinking ⟨n, w.toBraid⟩ K := by
    intro K
    let b' : MarkovBraid := ⟨n + 1, BraidGroup.strandIncl w.toBraid⟩
    have hw' : w.strandIncl.toBraid = b'.braid := BraidWord.toBraid_strandIncl w
    have h1 := two_mul_componentTotalLinking (β := b')
      (Quotient.map Fin.castSucc (fun a b h ↦ (hsc a b).mpr h) K) hw'
    have h2 := two_mul_componentTotalLinking K (w := w) rfl
    have heq := properLinkWordDoubledLinkingAux_strandIncl (componentFinset ⟨n, w.toBraid⟩ K)
      (componentFinset b' (Quotient.map Fin.castSucc (fun a b h ↦ (hsc a b).mpr h) K))
      (fun r ↦ by
        rw [mem_componentFinset, mem_componentFinset]
        induction K using Quotient.inductionOn with
        | _ s =>
          simp only [Quotient.map_mk]
          exact ⟨fun h ↦ Quotient.sound ((hsc r s).mp (Quotient.exact h)),
            fun h ↦ Quotient.sound ((hsc r s).mpr (Quotient.exact h))⟩)
      1 1 (fun _ ↦ rfl) w
    rw [← properLinkWordDoubledLinking_def, ← properLinkWordDoubledLinking_def] at heq
    exact eq_of_two_mul_eq (h1.trans (heq.trans h2.symm))
  constructor
  · intro h K; rw [← hcomp_eq K]; exact h _
  · intro h K'
    induction K' using Quotient.inductionOn with
    | _ r =>
      by_cases hlast : r = Fin.last (n + 1)
      · subst hlast
        let b' : MarkovBraid := ⟨n + 1, BraidGroup.strandIncl w.toBraid⟩
        have hw' : w.strandIncl.toBraid = b'.braid := BraidWord.toBraid_strandIncl w
        have h1 := two_mul_componentTotalLinking (β := b') (Quotient.mk _ (Fin.last (n + 1))) hw'
        have hS : componentFinset b' (Quotient.mk _ (Fin.last (n + 1))) = {Fin.last (n + 1)} := by
          ext s; rw [mem_componentFinset, Finset.mem_singleton]
          refine ⟨fun hs ↦ ?_, fun h ↦ h ▸ rfl⟩
          obtain ⟨k, hk⟩ := Quotient.exact hs
          have hk' := congrArg ((BraidGroup.permHom (n + 2)
            (BraidGroup.strandIncl w.toBraid)) ^ (-k)) hk
          rw [← Equiv.Perm.mul_apply, ← _root_.zpow_add, neg_add_cancel, zpow_zero,
            Equiv.Perm.one_apply, hlast_fix] at hk'
          exact hk'
        have haux : ∀ (ρ : Equiv.Perm (Fin (n + 2))) (u : BraidWord (n + 1)),
            (∀ c : Fin (n + 1), ∃ d : Fin (n + 1), ρ c.castSucc = d.castSucc) →
            properLinkWordDoubledLinkingAux {Fin.last (n + 1)} ρ u.strandIncl = 0 := by
          intro ρ u hρ
          induction u generalizing ρ with
          | nil =>
            rw [show BraidWord.strandIncl ([] : BraidWord (n + 1)) = [] by
              simp [BraidWord.strandIncl_def]]
            rfl
          | cons x u ih =>
            rcases x with ⟨i, ε⟩
            let u' : BraidWord (n + 1) := u
            rw [show BraidWord.strandIncl ((i, ε) :: u') = (i.castSucc, ε) :: u'.strandIncl by
              simp [BraidWord.strandIncl_def],
              properLinkWordDoubledLinkingAux_cons, BraidGroup.strand_castSucc,
              BraidGroup.strandSucc_castSucc]
            obtain ⟨d₁, hd₁⟩ := hρ (BraidGroup.strand i)
            obtain ⟨d₂, hd₂⟩ := hρ (BraidGroup.strandSucc i)
            have hn1 : ρ (BraidGroup.strand i).castSucc ∉
                ({Fin.last (n + 1)} : Finset (Fin (n + 2))) := by
              simp only [Finset.mem_singleton]
              exact fun hm ↦ Fin.castSucc_ne_last d₁ (hd₁.symm.trans hm)
            have hn2 : ρ (BraidGroup.strandSucc i).castSucc ∉
                ({Fin.last (n + 1)} : Finset (Fin (n + 2))) := by
              simp only [Finset.mem_singleton]
              exact fun hm ↦ Fin.castSucc_ne_last d₂ (hd₂.symm.trans hm)
            rw [ite_eq_left_iff.mpr (fun hm ↦ absurd (iff_of_false hn1 hn2) hm), zero_add]
            refine ih _ fun c ↦ ?_
            rw [Equiv.Perm.mul_apply, BraidGroup.transposition_eq_swap,
              BraidGroup.strand_castSucc, BraidGroup.strandSucc_castSucc]
            by_cases hc1 : c = BraidGroup.strand i
            · subst hc1; simp [hρ]
            · by_cases hc2 : c = BraidGroup.strandSucc i
              · subst hc2; simp [hρ]
              · rw [Equiv.swap_apply_of_ne_of_ne (fun h' ↦ hc1 (Fin.castSucc_injective _ h'))
                  (fun h' ↦ hc2 (Fin.castSucc_injective _ h'))]
                exact hρ c
        rw [hS, properLinkWordDoubledLinking_def, haux 1 w (fun c ↦ ⟨c, rfl⟩)] at h1
        rw [eq_of_two_mul_eq (h1.trans (mul_zero 2).symm)]
        exact Even.zero
      · obtain ⟨r₀, rfl⟩ := Fin.eq_castSucc_of_ne_last hlast
        have hK := h (Quotient.mk _ r₀)
        rw [← hcomp_eq (Quotient.mk _ r₀)] at hK
        simpa using hK

end KnotTheory.BMWTangleJonesRoots
