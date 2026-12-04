/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.JonesPolynomial.RootOfUnityEvaluations.ProperLink
public import PaperLib.KnotTheory.JonesPolynomial.RootOfUnityEvaluations.SeifertRadical

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proper Links and Vanishing of the Seifert Quadratic Form on the Modulo-2 Radical

This module builds directly on precompiled `TauCeti` braid, Markov-braid, and Seifert-matrix
carriers (via `ProperLink` and `SeifertRadical`). It proves that a closed braid `w.toBraid` is a
proper link (`IsProperLink ⟨n, w.toBraid⟩`) if and only if the modulo-`2` Seifert quadratic form
`seifertModTwoQuad w.seifertMatrix` vanishes identically on the modulo-`2` radical
`LinearMap.ker (seifertModTwoBilin w.seifertMatrix)`, by relating `seifertModTwoQuad` on component
boundary cycles `braidBoundaryCycle` to the component total linking numbers modulo `2`. All
results are proved under standard Lean axioms.
-/

public section

namespace KnotTheory.BMWTangleJonesRoots

open TauCeti

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

private lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  rw [sub_eq_add_neg, CharTwo.neg_eq]

private lemma permHom_sigma_zpow {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) :
    BraidGroup.permHom n (BraidGroup.sigma i ^ (ε : ℤ)) = BraidGroup.transposition i := by
  rw [map_zpow, BraidGroup.permHom_sigma]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [BraidGroup.transposition_eq_swap]

private lemma levelAt_snd_eq {n : ℕ} {w : BraidWord n} (c : w.seifertLoops) :
    w.levelAt c.1.2 = w.levelAt c.1.1 :=
  ((BraidWord.isSeifertLoop_iff _).1 ((BraidWord.mem_seifertLoops _).1 c.2)).2.2.1

private lemma fst_lt_snd {n : ℕ} {w : BraidWord n} (c : w.seifertLoops) :
    c.1.1 < c.1.2 :=
  ((BraidWord.isSeifertLoop_iff _).1 ((BraidWord.mem_seifertLoops _).1 c.2)).1

private lemma snd_lt_length {n : ℕ} {w : BraidWord n} (c : w.seifertLoops) :
    c.1.2 < w.length :=
  ((BraidWord.isSeifertLoop_iff _).1 ((BraidWord.mem_seifertLoops _).1 c.2)).2.1

private lemma fst_lt_length {n : ℕ} {w : BraidWord n} (c : w.seifertLoops) :
    c.1.1 < w.length :=
  (fst_lt_snd c).trans (snd_lt_length c)

private lemma levelAt_ne_between {n : ℕ} {w : BraidWord n} (c : w.seifertLoops) {k : ℕ}
    (hk1 : c.1.1 < k) (hk2 : k < c.1.2) : w.levelAt k ≠ w.levelAt c.1.1 :=
  ((BraidWord.isSeifertLoop_iff _).1 ((BraidWord.mem_seifertLoops _).1 c.2)).2.2.2 k hk2 hk1

private lemma levelAt_fst_eq_some {n : ℕ} {w : BraidWord (n + 1)} (c : w.seifertLoops) :
    ∃ l : Fin n, w.levelAt c.1.1 = some l.val := by
  have hlt := fst_lt_length c
  exact ⟨w[c.1.1].1, (BraidWord.levelAt_eq_some_iff _).mpr ⟨hlt, rfl⟩⟩

private lemma eq_of_fst_eq {n : ℕ} {w : BraidWord n} {a c : w.seifertLoops}
    (h1 : a.1.1 = c.1.1) : a = c := by
  apply Subtype.ext; apply Prod.ext h1
  rcases lt_trichotomy a.1.2 c.1.2 with hlt | heq | hgt
  · exact absurd ((levelAt_snd_eq a).trans (congrArg w.levelAt h1))
      (levelAt_ne_between c (h1 ▸ fst_lt_snd a) hlt)
  · exact heq
  · exact absurd ((levelAt_snd_eq c).trans (congrArg w.levelAt h1.symm))
      (levelAt_ne_between a (h1.symm ▸ fst_lt_snd c) hgt)

private lemma eq_of_snd_eq {n : ℕ} {w : BraidWord n} {a c : w.seifertLoops}
    (h2 : a.1.2 = c.1.2) : a = c := by
  apply Subtype.ext; refine Prod.ext ?_ h2
  rcases lt_trichotomy a.1.1 c.1.1 with hlt | heq | hgt
  · exact absurd ((levelAt_snd_eq c).symm.trans (congrArg w.levelAt h2.symm |>.trans
      (levelAt_snd_eq a))) (levelAt_ne_between a hlt (h2 ▸ fst_lt_snd c))
  · exact heq
  · exact absurd ((levelAt_snd_eq a).symm.trans (congrArg w.levelAt h2 |>.trans
      (levelAt_snd_eq c))) (levelAt_ne_between c hgt (h2.symm ▸ fst_lt_snd a))

private noncomputable def negSign {n : ℕ} (w : BraidWord n) (t : ℕ) : ZMod 2 :=
  if w.signAt t = -1 then 1 else 0

private lemma signAt_eq_one_sub_two_neg {n : ℕ} (w : BraidWord (n + 1)) {t : ℕ}
    (ht : t < w.length) :
    (w[t].2 : ℤ) = 1 - 2 * ((negSign w t).val : ℤ) := by
  rcases BraidWord.signAt_eq_one_or_eq_neg_one w ht with hs | hs
  · have hval : (w[t].2 : ℤ) = 1 := by
      simpa only [BraidWord.signAt_def, List.getElem?_eq_getElem ht, Option.map_some,
        Option.getD_some] using hs
    simp [negSign, hs, hval]
  · have hval : (w[t].2 : ℤ) = -1 := by
      simpa only [BraidWord.signAt_def, List.getElem?_eq_getElem ht, Option.map_some,
        Option.getD_some] using hs
    simp [negSign, hs, hval, ZMod.val_one]

private lemma activeSum_snd_val_int {n : ℕ} (w : BraidWord (n + 1))
    (u : w.seifertLoops → ZMod 2) (t : Fin w.length) :
    ((braidActiveSum w u t w[t].1.val).val : ℤ) =
      ∑ a : w.seifertLoops, if a.1.2 = t.val then ((u a).val : ℤ) else 0 := by
  classical
  simp only [Fin.getElem_fin]
  rw [braidActiveSum_at_snd_eq w u t.isLt]
  let c_set := Finset.univ.filter fun a : w.seifertLoops ↦ a.1.2 = t.val
  by_cases hne : c_set.Nonempty
  · obtain ⟨a0, ha0⟩ := hne
    have ha0' : a0.1.2 = t.val := (Finset.mem_filter.mp ha0).2
    have hl : (∑ a : w.seifertLoops, if a.1.2 = t.val then u a else 0) = u a0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
      have h0 : ∑ a ∈ Finset.univ.erase a0, (if a.1.2 = t.val then u a else 0) = 0 :=
        Finset.sum_eq_zero fun a ha ↦ ite_eq_right_iff.mpr fun h ↦
          absurd (eq_of_snd_eq (h.trans ha0'.symm)) (Finset.mem_erase.mp ha).1
      rw [h0, add_zero]
      exact ite_eq_left ha0'
    have hr : (∑ a : w.seifertLoops,
        if a.1.2 = t.val then ((u a).val : ℤ) else 0) = ((u a0).val : ℤ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
      have h0 : ∑ a ∈ Finset.univ.erase a0,
          (if a.1.2 = t.val then ((u a).val : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun a ha ↦ ite_eq_right_iff.mpr fun h ↦
          absurd (eq_of_snd_eq (h.trans ha0'.symm)) (Finset.mem_erase.mp ha).1
      rw [h0, add_zero]
      exact ite_eq_left ha0'
    rw [hl, hr]
  · have h0' : ∀ a : w.seifertLoops, a.1.2 ≠ t.val := fun a h ↦
      hne ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    simp [h0']

private lemma activeSum_fst_val_int {n : ℕ} (w : BraidWord (n + 1))
    (u : w.seifertLoops → ZMod 2) (t : Fin w.length) :
    ((braidActiveSum w u (t + 1) w[t].1.val).val : ℤ) =
      ∑ a : w.seifertLoops, if a.1.1 = t.val then ((u a).val : ℤ) else 0 := by
  classical
  simp only [Fin.getElem_fin]
  rw [braidActiveSum_succ_at_fst_eq w u t.isLt]
  let c_set := Finset.univ.filter fun a : w.seifertLoops ↦ a.1.1 = t.val
  by_cases hne : c_set.Nonempty
  · obtain ⟨a0, ha0⟩ := hne
    have ha0' : a0.1.1 = t.val := (Finset.mem_filter.mp ha0).2
    have hl : (∑ a : w.seifertLoops, if a.1.1 = t.val then u a else 0) = u a0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
      have h0 : ∑ a ∈ Finset.univ.erase a0, (if a.1.1 = t.val then u a else 0) = 0 :=
        Finset.sum_eq_zero fun a ha ↦ ite_eq_right_iff.mpr fun h ↦
          absurd (eq_of_fst_eq (h.trans ha0'.symm)) (Finset.mem_erase.mp ha).1
      rw [h0, add_zero]
      exact ite_eq_left ha0'
    have hr : (∑ a : w.seifertLoops,
        if a.1.1 = t.val then ((u a).val : ℤ) else 0) = ((u a0).val : ℤ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
      have h0 : ∑ a ∈ Finset.univ.erase a0,
          (if a.1.1 = t.val then ((u a).val : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun a ha ↦ ite_eq_right_iff.mpr fun h ↦
          absurd (eq_of_fst_eq (h.trans ha0'.symm)) (Finset.mem_erase.mp ha).1
      rw [h0, add_zero]
      exact ite_eq_left ha0'
    rw [hl, hr]
  · have h0' : ∀ a : w.seifertLoops, a.1.1 ≠ t.val := fun a h ↦
      hne ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    simp [h0']

private lemma activeSum_boundaryCycle_step {n : ℕ} (w : BraidWord (n + 1))
    (S : Finset (Fin (n + 1)))
    (hS : ∀ r : Fin (n + 1), BraidGroup.permHom (n + 1) w.toBraid r ∈ S ↔ r ∈ S)
    {t : ℕ} (ht : t < w.length) :
    braidActiveSum w (braidBoundaryCycle w fun r ↦ if r ∈ S then 1 else 0) t w[t].1.val +
      braidActiveSum w (braidBoundaryCycle w fun r ↦ if r ∈ S then 1 else 0)
        (t + 1) w[t].1.val =
      if ¬(braidPrefixPerm w t (BraidGroup.strand w[t].1) ∈ S ↔
          braidPrefixPerm w t (BraidGroup.strandSucc w[t].1) ∈ S) then (1 : ZMod 2) else 0 := by
  classical
  let f : Fin (n + 1) → ZMod 2 := fun r ↦ if r ∈ S then 1 else 0
  have hf : ∀ r, f (BraidGroup.permHom (n + 1) w.toBraid r) = f r := fun r ↦ by
    simp only [f, hS r]
  have ha1 := braidActiveSum_braidBoundaryCycle w f hf ht.le w[t].1.val
  have ha2 := braidActiveSum_braidBoundaryCycle w f hf ht w[t].1.val
  rw [ha1, ha2]
  have hadd : (braidStrandSumBelow w f t (w[t].1.val + 1) +
        braidStrandSumBelow w f 0 (w[t].1.val + 1)) +
      (braidStrandSumBelow w f (t + 1) (w[t].1.val + 1) +
        braidStrandSumBelow w f 0 (w[t].1.val + 1)) =
      braidStrandSumBelow w f (t + 1) (w[t].1.val + 1) +
        braidStrandSumBelow w f t (w[t].1.val + 1) := by
    have hz := zmod2_add_self (braidStrandSumBelow w f 0 (w[t].1.val + 1))
    linear_combination hz
  rw [hadd, braidStrandSumBelow_succ_add_eq w f ht]
  dsimp only [f]
  by_cases h1 : braidPrefixPerm w t (BraidGroup.strand w[t].1) ∈ S <;>
    by_cases h2 : braidPrefixPerm w t (BraidGroup.strandSucc w[t].1) ∈ S <;>
    simp [h1, h2, zmod2_add_self]

private lemma seifertMatrix_mod_two {n : ℕ} (w : BraidWord (n + 1)) (a b : w.seifertLoops) :
    (w.seifertMatrix a b : ZMod 2) =
      (if a = b then 1 + negSign w a.1.1 + negSign w a.1.2 else 0) +
      (if a.1.2 = b.1.1 then negSign w a.1.2 else 0) +
      (if b.1.2 = a.1.1 then 1 + negSign w a.1.1 else 0) +
      (if w.levelAt a.1.1 = Option.map (· + 1) (w.levelAt b.1.1) ∧
          ((b.1.1 < a.1.1 ∧ a.1.1 < b.1.2 ∧ b.1.2 < a.1.2) ∨
           (a.1.1 < b.1.1 ∧ b.1.1 < a.1.2 ∧ a.1.2 < b.1.2)) then 1 else 0) := by
  have ha1 := fst_lt_length a
  have ha2 := snd_lt_length a
  by_cases hab : a = b
  · subst hab
    have h12 := fst_lt_snd a
    have hne1 : w.levelAt a.1.1 ≠ Option.map (· + 1) (w.levelAt a.1.1) := by
      obtain ⟨l, hl⟩ := levelAt_fst_eq_some a; simp [hl]
    simp only [BraidWord.seifertMatrix_apply, ↓reduceIte, Nat.ne_of_gt h12,
      hne1, false_and, add_zero]
    rcases BraidWord.signAt_eq_one_or_eq_neg_one w ha1 with h1 | h1 <;>
      rcases BraidWord.signAt_eq_one_or_eq_neg_one w ha2 with h2 | h2 <;>
      simp [negSign, h1, h2, zmod2_add_self]
  · have hnd1 : a.1.2 = b.1.1 → w.levelAt a.1.1 = w.levelAt b.1.1 := fun h ↦ by
      rw [← levelAt_snd_eq a, h]
    have hnd2 : b.1.2 = a.1.1 → w.levelAt a.1.1 = w.levelAt b.1.1 := fun h ↦ by
      rw [← levelAt_snd_eq b, h]
    have hdisj : ¬(a.1.2 = b.1.1 ∧ b.1.2 = a.1.1) := fun ⟨h1, h2⟩ ↦ by
      have := fst_lt_snd a; have := fst_lt_snd b; omega
    by_cases hll : w.levelAt a.1.1 = w.levelAt b.1.1
    · have hne_adj : w.levelAt a.1.1 ≠ Option.map (· + 1) (w.levelAt b.1.1) := by
        obtain ⟨l, hl⟩ := levelAt_fst_eq_some b; rw [hll, hl]; simp
      rw [BraidWord.seifertMatrix_apply, ite_eq_right hab, ite_eq_left hll, ite_eq_right hab]
      have hne_adj' : ¬(w.levelAt a.1.1 = Option.map (· + 1) (w.levelAt b.1.1) ∧
          ((b.1.1 < a.1.1 ∧ a.1.1 < b.1.2 ∧ b.1.2 < a.1.2) ∨
           (a.1.1 < b.1.1 ∧ b.1.1 < a.1.2 ∧ a.1.2 < b.1.2))) := fun h ↦ hne_adj h.1
      by_cases h1 : a.1.2 = b.1.1
      · have h2 : b.1.2 ≠ a.1.1 := fun h2 ↦ hdisj ⟨h1, h2⟩
        rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, ite_eq_right hne_adj']
        rcases BraidWord.signAt_eq_one_or_eq_neg_one w ha2 with hs | hs <;>
          simp [negSign, hs]
      · by_cases h2 : b.1.2 = a.1.1
        · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, ite_eq_left h2,
            ite_eq_right hne_adj']
          rcases BraidWord.signAt_eq_one_or_eq_neg_one w ha1 with hs | hs <;>
            simp [negSign, hs, zmod2_add_self]
        · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2,
            ite_eq_right hne_adj']; simp
    · have hn1 : a.1.2 ≠ b.1.1 := fun h ↦ hll (hnd1 h)
      have hn2 : b.1.2 ≠ a.1.1 := fun h ↦ hll (hnd2 h)
      rw [BraidWord.seifertMatrix_apply, ite_eq_right hab, ite_eq_right hll, ite_eq_right hab,
        ite_eq_right hn1, ite_eq_right hn2]
      by_cases hadj : w.levelAt a.1.1 = (w.levelAt b.1.1).map (· + 1)
      · rw [ite_eq_left hadj]
        have hadj' : w.levelAt a.1.1 = Option.map (· + 1) (w.levelAt b.1.1) := hadj
        by_cases h1' : b.1.1 < a.1.1 ∧ a.1.1 < b.1.2 ∧ b.1.2 < a.1.2 <;>
          by_cases h2' : a.1.1 < b.1.1 ∧ b.1.1 < a.1.2 ∧ a.1.2 < b.1.2 <;>
          simp [hadj', h1', h2']
      · rw [ite_eq_right hadj]
        have hadj' : ¬(w.levelAt a.1.1 = Option.map (· + 1) (w.levelAt b.1.1)) := hadj
        simp [hadj']

private lemma seifertModTwoQuad_eq_split {n : ℕ} (w : BraidWord (n + 1))
    (u : w.seifertLoops → ZMod 2) :
    TauCeti.KnotTheory.seifertModTwoQuad w.seifertMatrix u =
      (∑ a : w.seifertLoops, u a * (1 + negSign w a.1.1 + negSign w a.1.2)) +
      (∑ a : w.seifertLoops, ∑ b : w.seifertLoops, if a.1.2 = b.1.1 then u a * u b else 0) +
      (∑ a : w.seifertLoops, ∑ b : w.seifertLoops,
        if w.levelAt a.1.1 = Option.map (· + 1) (w.levelAt b.1.1) ∧
            ((b.1.1 < a.1.1 ∧ a.1.1 < b.1.2 ∧ b.1.2 < a.1.2) ∨
             (a.1.1 < b.1.1 ∧ b.1.1 < a.1.2 ∧ a.1.2 < b.1.2)) then u a * u b else 0) := by
  rw [TauCeti.KnotTheory.seifertModTwoQuad_def]
  have hterm : ∀ a b : w.seifertLoops,
      u a * (w.seifertMatrix a b : ZMod 2) * u b =
      (if a = b then u a * (1 + negSign w a.1.1 + negSign w a.1.2) else 0) +
      (if a.1.2 = b.1.1 then u a * negSign w a.1.2 * u b else 0) +
      (if b.1.2 = a.1.1 then u b * (1 + negSign w b.1.2) * u a else 0) +
      (if w.levelAt a.1.1 = Option.map (· + 1) (w.levelAt b.1.1) ∧
          ((b.1.1 < a.1.1 ∧ a.1.1 < b.1.2 ∧ b.1.2 < a.1.2) ∨
           (a.1.1 < b.1.1 ∧ b.1.1 < a.1.2 ∧ a.1.2 < b.1.2)) then u a * u b else 0) := by
    intro a b
    rw [seifertMatrix_mod_two w a b]
    have hu2 : ∀ z : ZMod 2, z ^ 2 = z := by decide
    by_cases hab : a = b
    · subst hab
      have h12 := fst_lt_snd a
      have hu2' : u a * u a = u a := by simpa [sq] using hu2 (u a)
      simp only [↓reduceIte, Nat.ne_of_gt h12, lt_self_iff_false,
        and_false, or_self, add_zero]
      linear_combination (1 + negSign w a.1.1 + negSign w a.1.2) * hu2'
    · by_cases h1 : a.1.2 = b.1.1 <;> by_cases h2 : b.1.2 = a.1.1 <;>
        by_cases h3 : w.levelAt a.1.1 = Option.map (· + 1) (w.levelAt b.1.1) ∧
          ((b.1.1 < a.1.1 ∧ a.1.1 < b.1.2 ∧ b.1.2 < a.1.2) ∨
           (a.1.1 < b.1.1 ∧ b.1.1 < a.1.2 ∧ a.1.2 < b.1.2)) <;>
        simp [hab, h1, h2, h3, add_mul, mul_add] <;> ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have hdiag : (∑ a : w.seifertLoops, ∑ b : w.seifertLoops,
      if a = b then u a * (1 + negSign w a.1.1 + negSign w a.1.2) else 0) =
      ∑ a : w.seifertLoops, u a * (1 + negSign w a.1.1 + negSign w a.1.2) := by
    refine Finset.sum_congr rfl fun a _ ↦ by simp
  have hswap : (∑ a : w.seifertLoops, ∑ b : w.seifertLoops,
      if b.1.2 = a.1.1 then u b * (1 + negSign w b.1.2) * u a else 0) =
      ∑ a : w.seifertLoops, ∑ b : w.seifertLoops,
        if a.1.2 = b.1.1 then u a * (1 + negSign w a.1.2) * u b else 0 :=
    Finset.sum_comm
  have hsame : (∑ a : w.seifertLoops, ∑ b : w.seifertLoops,
      if a.1.2 = b.1.1 then u a * negSign w a.1.2 * u b else 0) +
      (∑ a : w.seifertLoops, ∑ b : w.seifertLoops,
        if b.1.2 = a.1.1 then u b * (1 + negSign w b.1.2) * u a else 0) =
      ∑ a : w.seifertLoops, ∑ b : w.seifertLoops, if a.1.2 = b.1.1 then u a * u b else 0 := by
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hz : ∀ x : ZMod 2, x + x = 0 := zmod2_add_self
    by_cases hab : a.1.2 = b.1.1
    · rw [ite_eq_left hab, ite_eq_left hab, ite_eq_left hab]
      linear_combination hz (u a * negSign w a.1.2 * u b)
    · rw [ite_eq_right hab, ite_eq_right hab, ite_eq_right hab, add_zero]
  rw [hdiag, add_assoc (∑ a : w.seifertLoops, u a * (1 + negSign w a.1.1 + negSign w a.1.2)),
    hsame]

private lemma boundaryCycle_adj_row_eq {n : ℕ} (w : BraidWord (n + 1))
    (u : w.seifertLoops → ZMod 2) (a : w.seifertLoops) :
    (∑ b : w.seifertLoops,
      if w.levelAt a.1.1 = Option.map (· + 1) (w.levelAt b.1.1) ∧
          ((b.1.1 < a.1.1 ∧ a.1.1 < b.1.2 ∧ b.1.2 < a.1.2) ∨
           (a.1.1 < b.1.1 ∧ b.1.1 < a.1.2 ∧ a.1.2 < b.1.2)) then u a * u b else 0) =
    if (w[a.1.1]'(fst_lt_length a)).1.val = 0 then 0
    else u a * (braidActiveSum w u a.1.1 ((w[a.1.1]'(fst_lt_length a)).1.val - 1) +
        braidActiveSum w u a.1.2 ((w[a.1.1]'(fst_lt_length a)).1.val - 1)) := by
  have ha1 := fst_lt_length a
  have hal : w.levelAt a.1.1 = some w[a.1.1].1.val :=
    (BraidWord.levelAt_eq_some_iff _).mpr ⟨ha1, rfl⟩
  by_cases h0 : w[a.1.1].1.val = 0
  · simp only [h0, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun ⟨hb, _⟩ ↦ by
      obtain ⟨lb, hlb⟩ := levelAt_fst_eq_some b
      rw [hal, hlb, Option.map_some, Option.some.injEq] at hb
      omega
  · simp only [h0, ↓reduceIte, braidActiveSum_def, mul_add, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    obtain ⟨lb, hlb⟩ := levelAt_fst_eq_some b
    by_cases hbl : lb.val = w[a.1.1].1.val - 1
    · have hmap : w.levelAt a.1.1 = Option.map (· + 1) (w.levelAt b.1.1) := by
        rw [hal, hlb, Option.map_some]; congr 1; omega
      have hbl' : w.levelAt b.1.1 = some (w[a.1.1].1.val - 1) := hlb.trans (congrArg some hbl)
      have hne1 : a.1.1 ≠ b.1.1 := fun h ↦ by
        have := Option.some.inj (hal.symm.trans ((congrArg w.levelAt h).trans hbl')); omega
      have hne2 : a.1.1 ≠ b.1.2 := fun h ↦ by
        have := Option.some.inj
          (hal.symm.trans ((congrArg w.levelAt h).trans ((levelAt_snd_eq b).trans hbl')))
        omega
      have hne3 : a.1.2 ≠ b.1.1 := fun h ↦ by
        have := Option.some.inj
          (((levelAt_snd_eq a).trans hal).symm.trans ((congrArg w.levelAt h).trans hbl'))
        omega
      have hne4 : a.1.2 ≠ b.1.2 := fun h ↦ by
        have := Option.some.inj
          (((levelAt_snd_eq a).trans hal).symm.trans
            ((congrArg w.levelAt h).trans ((levelAt_snd_eq b).trans hbl')))
        omega
      have ha12 := fst_lt_snd a
      have hb12 := fst_lt_snd b
      simp only [hmap, hbl', true_and]
      by_cases r1 : b.1.1 < a.1.1 ∧ a.1.1 ≤ b.1.2 <;>
        by_cases r2 : b.1.1 < a.1.2 ∧ a.1.2 ≤ b.1.2
      · have hor : ¬((b.1.1 < a.1.1 ∧ a.1.1 < b.1.2 ∧ b.1.2 < a.1.2) ∨
            (a.1.1 < b.1.1 ∧ b.1.1 < a.1.2 ∧ a.1.2 < b.1.2)) := by omega
        rw [ite_eq_right hor, ite_eq_left r1, ite_eq_left r2, zmod2_add_self]
      · have hor : (b.1.1 < a.1.1 ∧ a.1.1 < b.1.2 ∧ b.1.2 < a.1.2) ∨
            (a.1.1 < b.1.1 ∧ b.1.1 < a.1.2 ∧ a.1.2 < b.1.2) := by left; omega
        rw [ite_eq_left hor, ite_eq_left r1, ite_eq_right r2, mul_zero, add_zero]
      · have hor : (b.1.1 < a.1.1 ∧ a.1.1 < b.1.2 ∧ b.1.2 < a.1.2) ∨
            (a.1.1 < b.1.1 ∧ b.1.1 < a.1.2 ∧ a.1.2 < b.1.2) := by right; omega
        rw [ite_eq_left hor, ite_eq_right r1, ite_eq_left r2, mul_zero, zero_add]
      · have hor : ¬((b.1.1 < a.1.1 ∧ a.1.1 < b.1.2 ∧ b.1.2 < a.1.2) ∨
            (a.1.1 < b.1.1 ∧ b.1.1 < a.1.2 ∧ a.1.2 < b.1.2)) := by omega
        rw [ite_eq_right hor, ite_eq_right r1, ite_eq_right r2, mul_zero, add_zero]
    · have hmap : ¬(w.levelAt a.1.1 = Option.map (· + 1) (w.levelAt b.1.1)) := by
        rw [hal, hlb, Option.map_some, Option.some.injEq]; omega
      have hbl' : ¬(w.levelAt b.1.1 = some (w[a.1.1].1.val - 1)) := by
        rw [hlb, Option.some.injEq]; exact hbl
      simp [hmap, hbl']

private lemma boundaryCycle_adj_level_sum_eq_zero {n : ℕ} (w : BraidWord (n + 1))
    (S : Finset (Fin (n + 1)))
    (hS : ∀ r : Fin (n + 1), BraidGroup.permHom (n + 1) w.toBraid r ∈ S ↔ r ∈ S)
    (i : Fin n) (hi0 : i.val ≠ 0) :
    (∑ a : w.seifertLoops with (w[a.1.1]'(fst_lt_length a)).1.val = i.val,
      braidBoundaryCycle w (fun r ↦ if r ∈ S then 1 else 0) a *
        (braidActiveSum w (braidBoundaryCycle w fun r ↦ if r ∈ S then 1 else 0) a.1.1 (i.val - 1) +
          braidActiveSum w (braidBoundaryCycle w fun r ↦ if r ∈ S then 1 else 0)
            a.1.2 (i.val - 1))) = 0 := by
  classical
  let f : Fin (n + 1) → ZMod 2 := fun r ↦ if r ∈ S then 1 else 0
  have hf : ∀ r, f (BraidGroup.permHom (n + 1) w.toBraid r) = f r := fun r ↦ by
    simp only [f, hS r]
  let u := braidBoundaryCycle w f
  change (∑ a : w.seifertLoops with (w[a.1.1]'(fst_lt_length a)).1.val = i.val,
    u a * (braidActiveSum w u a.1.1 (i.val - 1) + braidActiveSum w u a.1.2 (i.val - 1))) = 0
  have hswap : (∑ a : w.seifertLoops with (w[a.1.1]'(fst_lt_length a)).1.val = i.val,
      u a * (braidActiveSum w u a.1.1 (i.val - 1) + braidActiveSum w u a.1.2 (i.val - 1))) =
      ∑ t : Fin w.length with w[t].1.val = i.val,
        (braidActiveSum w u (t + 1) i.val + braidActiveSum w u t i.val) *
          braidActiveSum w u t (i.val - 1) := by
    have h1 : (∑ a : w.seifertLoops with (w[a.1.1]'(fst_lt_length a)).1.val = i.val,
        u a * braidActiveSum w u a.1.1 (i.val - 1)) =
        ∑ t : Fin w.length with w[t].1.val = i.val,
          braidActiveSum w u (t + 1) i.val * braidActiveSum w u t (i.val - 1) := by
      have hs : ∀ t : Fin w.length, w[t].1.val = i.val →
          (∑ a : w.seifertLoops, if a.1.1 = t.val then u a else 0) =
            braidActiveSum w u (t.val + 1) i.val := fun t hti ↦ by
        simp only [Fin.getElem_fin] at hti
        rw [← hti, braidActiveSum_succ_at_fst_eq w u t.isLt]
      rw [Finset.sum_filter, Finset.sum_filter]
      calc (∑ a : w.seifertLoops,
              if (w[a.1.1]'(fst_lt_length a)).1.val = i.val then
                u a * braidActiveSum w u a.1.1 (i.val - 1) else 0)
          = ∑ a : w.seifertLoops, ∑ t : Fin w.length,
              if w[t].1.val = i.val ∧ a.1.1 = t.val then
                u a * braidActiveSum w u t.val (i.val - 1) else 0 := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            let t0 : Fin w.length := ⟨a.1.1, fst_lt_length a⟩
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0)]
            have h0 : ∑ t ∈ Finset.univ.erase t0,
                (if w[t].1.val = i.val ∧ a.1.1 = t.val then
                  u a * braidActiveSum w u t.val (i.val - 1) else 0) = 0 :=
              Finset.sum_eq_zero fun t ht ↦ ite_eq_right_iff.mpr fun ⟨_, heq⟩ ↦
                absurd (Fin.ext heq.symm) (Finset.mem_erase.mp ht).1
            rw [h0, add_zero]
            simp [t0]
        _ = ∑ t : Fin w.length, ∑ a : w.seifertLoops,
              if w[t].1.val = i.val ∧ a.1.1 = t.val then
                u a * braidActiveSum w u t.val (i.val - 1) else 0 := Finset.sum_comm
        _ = ∑ t : Fin w.length,
              if w[t].1.val = i.val then
                braidActiveSum w u (t + 1) i.val * braidActiveSum w u t (i.val - 1) else 0 := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            simp only [Fin.getElem_fin]
            by_cases hti : w[t.val].1.val = i.val
            · simp only [hti, true_and, ↓reduceIte]
              have hmul : ∀ a : w.seifertLoops,
                  (if a.1.1 = t.val then u a * braidActiveSum w u t.val (i.val - 1) else 0) =
                  (if a.1.1 = t.val then u a else 0) * braidActiveSum w u t.val (i.val - 1) :=
                fun a ↦ by split_ifs <;> ring
              simp_rw [hmul, ← Finset.sum_mul]
              rw [hs t hti]
            · simp only [hti, false_and, ↓reduceIte, Finset.sum_const_zero]
    have h2 : (∑ a : w.seifertLoops with (w[a.1.1]'(fst_lt_length a)).1.val = i.val,
        u a * braidActiveSum w u a.1.2 (i.val - 1)) =
        ∑ t : Fin w.length with w[t].1.val = i.val,
          braidActiveSum w u t i.val * braidActiveSum w u t (i.val - 1) := by
      have hs : ∀ t : Fin w.length, w[t].1.val = i.val →
          (∑ a : w.seifertLoops, if a.1.2 = t.val then u a else 0) =
            braidActiveSum w u t.val i.val := fun t hti ↦ by
        simp only [Fin.getElem_fin] at hti
        rw [← hti, braidActiveSum_at_snd_eq w u t.isLt]
      rw [Finset.sum_filter, Finset.sum_filter]
      calc (∑ a : w.seifertLoops,
              if (w[a.1.1]'(fst_lt_length a)).1.val = i.val then
                u a * braidActiveSum w u a.1.2 (i.val - 1) else 0)
          = ∑ a : w.seifertLoops, ∑ t : Fin w.length,
              if w[t].1.val = i.val ∧ a.1.2 = t.val then
                u a * braidActiveSum w u t.val (i.val - 1) else 0 := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            let t0 : Fin w.length := ⟨a.1.2, snd_lt_length a⟩
            have hwl : w[t0].1.val = (w[a.1.1]'(fst_lt_length a)).1.val :=
              Option.some.inj (((BraidWord.levelAt_eq_some_iff _).mpr ⟨snd_lt_length a,
                rfl⟩).symm.trans
                ((levelAt_snd_eq a).trans
                  ((BraidWord.levelAt_eq_some_iff _).mpr ⟨fst_lt_length a, rfl⟩)))
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0)]
            have h0 : ∑ t ∈ Finset.univ.erase t0,
                (if w[t].1.val = i.val ∧ a.1.2 = t.val then
                  u a * braidActiveSum w u t.val (i.val - 1) else 0) = 0 :=
              Finset.sum_eq_zero fun t ht ↦ ite_eq_right_iff.mpr fun ⟨_, heq⟩ ↦
                absurd (Fin.ext heq.symm) (Finset.mem_erase.mp ht).1
            rw [h0, add_zero, hwl]
            simp [t0]
        _ = ∑ t : Fin w.length, ∑ a : w.seifertLoops,
              if w[t].1.val = i.val ∧ a.1.2 = t.val then
                u a * braidActiveSum w u t.val (i.val - 1) else 0 := Finset.sum_comm
        _ = ∑ t : Fin w.length,
              if w[t].1.val = i.val then
                braidActiveSum w u t i.val * braidActiveSum w u t (i.val - 1) else 0 := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            simp only [Fin.getElem_fin]
            by_cases hti : w[t.val].1.val = i.val
            · simp only [hti, true_and, ↓reduceIte]
              have hmul : ∀ a : w.seifertLoops,
                  (if a.1.2 = t.val then u a * braidActiveSum w u t.val (i.val - 1) else 0) =
                  (if a.1.2 = t.val then u a else 0) * braidActiveSum w u t.val (i.val - 1) :=
                fun a ↦ by split_ifs <;> ring
              simp_rw [hmul, ← Finset.sum_mul]
              rw [hs t hti]
            · simp only [hti, false_and, ↓reduceIte, Finset.sum_const_zero]
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hswap]
  let C : ℕ → ℕ → ℕ := fun t m ↦
    (Finset.univ.filter fun r : Fin (n + 1) ↦ r.val < m ∧ braidPrefixPerm w t r ∈ S).card
  have hC_mod : ∀ t m, (C t m : ZMod 2) = braidStrandSumBelow w f t m := fun t m ↦ by
    simp only [C, braidStrandSumBelow_def, f, Finset.card_filter, Nat.cast_sum,
      apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases h1 : r.val < m <;> by_cases h2 : braidPrefixPerm w t r ∈ S <;> simp [h1, h2]
  have hC_len : C w.length (i.val + 1) = C 0 (i.val + 1) := by
    simp only [C, braidPrefixPerm_length, braidPrefixPerm_zero, Equiv.Perm.one_apply, hS]
  let g : ℕ → ZMod 2 := Nat.rec 0 fun k acc ↦ acc + (k + C 0 i.val : ZMod 2)
  have hg_succ : ∀ k, g (k + 1) + g k = (k + C 0 i.val : ZMod 2) := fun k ↦ by
    change g k + (k + C 0 i.val : ZMod 2) + g k = _
    linear_combination zmod2_add_self (g k)
  have hC_step : ∀ {t : ℕ} (ht : t < w.length),
      g (C (t + 1) (i.val + 1)) - g (C t (i.val + 1)) =
        if w[t].1.val = i.val then
          (braidActiveSum w u (t + 1) i.val + braidActiveSum w u t i.val) *
            braidActiveSum w u t (i.val - 1)
        else 0 := by
    intro t ht
    have hact_prev : braidActiveSum w u t (i.val - 1) =
        ((C t i.val : ZMod 2) + (C 0 i.val : ZMod 2)) := by
      have := braidActiveSum_braidBoundaryCycle w f hf ht.le (i.val - 1)
      have hsub : i.val - 1 + 1 = i.val := by omega
      rwa [hsub, ← hC_mod t i.val, ← hC_mod 0 i.val] at this
    by_cases hti : w[t].1.val = i.val
    · rw [ite_eq_left hti, ← hti, add_comm (braidActiveSum w u (t + 1) _),
        activeSum_boundaryCycle_step w S hS ht, hti, hact_prev]
      have hC_jump : (C (t + 1) (i.val + 1) : ℤ) - (C t (i.val + 1) : ℤ) =
          (if braidPrefixPerm w t (BraidGroup.strandSucc w[t].1) ∈ S then (1 : ℤ) else 0) -
            (if braidPrefixPerm w t (BraidGroup.strand w[t].1) ∈ S then (1 : ℤ) else 0) := by
        let τ := BraidGroup.transposition w[t].1
        have h1 : (C (t + 1) (i.val + 1) : ℤ) = ∑ r : Fin (n + 1),
            if (τ r).val < i.val + 1 ∧ braidPrefixPerm w t r ∈ S then (1 : ℤ) else 0 := by
          dsimp only [C]
          rw [Finset.card_filter, Nat.cast_sum]
          simp_rw [apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
          refine (Fintype.sum_equiv τ _ _ fun r ↦ ?_).symm
          rw [braidPrefixPerm_succ w ht,
            ← Equiv.Perm.mul_apply (f := braidPrefixPerm w t * BraidGroup.transposition w[t].1)
              (g := τ)]
          dsimp only [τ]; rw [mul_assoc, BraidGroup.transposition_mul_self, mul_one]
        rw [h1]
        dsimp only [C]
        rw [Finset.card_filter, Nat.cast_sum]
        simp_rw [apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
        rw [← Finset.sum_sub_distrib]
        have hne := BraidGroup.strand_ne_strandSucc w[t].1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (BraidGroup.strand w[t].1)),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
        have h0 : ∑ r ∈ (Finset.univ.erase (BraidGroup.strand w[t].1)).erase
              (BraidGroup.strandSucc w[t].1),
            ((if (τ r).val < i.val + 1 ∧ braidPrefixPerm w t r ∈ S then (1 : ℤ) else 0) -
             (if r.val < i.val + 1 ∧ braidPrefixPerm w t r ∈ S then (1 : ℤ) else 0)) = 0 :=
          Finset.sum_eq_zero fun r hr ↦ by
            simp only [Finset.mem_erase] at hr
            have hval : (τ r).val = r.val := by
              dsimp only [τ]; rw [BraidGroup.val_transposition_apply]
              have h1' : r.val ≠ i.val := fun h ↦ hr.2.1 (Fin.ext (by simp [hti, h]))
              have h2' : r.val ≠ i.val + 1 := fun h ↦ hr.1 (Fin.ext (by simp [hti, h]))
              simp [hti, h1', h2']
            rw [hval]; split_ifs <;> simp
        rw [h0, add_zero]
        have hlt1 : (BraidGroup.strand w[t].1).val < i.val + 1 := by simp [hti]
        have hlt2 : ¬(BraidGroup.strandSucc w[t].1).val < i.val + 1 := by simp [hti]
        have ht1 : ¬(τ (BraidGroup.strand w[t].1)).val < i.val + 1 := by
          dsimp only [τ]; rw [BraidGroup.transposition_apply_strand]; simp [hti]
        have ht2 : (τ (BraidGroup.strandSucc w[t].1)).val < i.val + 1 := by
          dsimp only [τ]; rw [BraidGroup.transposition_apply_strandSucc]; simp [hti]
        simp only [ht1, hlt1, ht2, hlt2, false_and, true_and, ↓reduceIte]
        split_ifs <;> simp
      have hC_rel : C t (i.val + 1) =
          C t i.val + if braidPrefixPerm w t (BraidGroup.strand w[t].1) ∈ S then 1 else 0 := by
        dsimp only [C]
        simp only [Finset.card_filter]
        let r0 := BraidGroup.strand w[t].1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ r0)]
        have hr0 : r0.val = i.val := by simp [r0, hti]
        have hlt0 : r0.val < i.val + 1 := by omega
        have hnlt0 : ¬(r0.val < i.val) := by omega
        have hsum : (∑ r ∈ Finset.univ.erase r0,
              if r.val < i.val + 1 ∧ braidPrefixPerm w t r ∈ S then 1 else 0) =
            ∑ r ∈ Finset.univ.erase r0,
              if r.val < i.val ∧ braidPrefixPerm w t r ∈ S then 1 else 0 := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hne : r.val ≠ i.val := fun h ↦
            (Finset.mem_erase.mp hr).1 (Fin.ext (h.trans hr0.symm))
          have hiff : r.val < i.val + 1 ↔ r.val < i.val := by omega
          simp only [hiff]
        simp only [hsum, hlt0, hnlt0, true_and, false_and, ↓reduceIte, zero_add]
        dsimp only [r0]
        omega
      rw [zmod2_sub_eq_add]
      by_cases h1 : braidPrefixPerm w t (BraidGroup.strand w[t].1) ∈ S <;>
        by_cases h2 : braidPrefixPerm w t (BraidGroup.strandSucc w[t].1) ∈ S
      · have hce : C (t + 1) (i.val + 1) = C t (i.val + 1) := by
          simp only [h1, h2, ↓reduceIte, sub_self] at hC_jump; omega
        simp [h1, h2, hce, zmod2_add_self]
      · have hce : C t (i.val + 1) = C (t + 1) (i.val + 1) + 1 := by
          simp only [h1, h2, ↓reduceIte, zero_sub] at hC_jump; omega
        have hci : C t i.val = C (t + 1) (i.val + 1) := by
          simp only [h1, ↓reduceIte] at hC_rel; omega
        rw [hce, add_comm (g _), hg_succ, hci, ite_eq_left (by simp [h1, h2]), one_mul]
      · have hce : C (t + 1) (i.val + 1) = C t (i.val + 1) + 1 := by
          simp only [h1, h2, ↓reduceIte, sub_zero] at hC_jump; omega
        simp only [h1, ↓reduceIte, add_zero] at hC_rel
        have hci : C t i.val = C t (i.val + 1) := hC_rel.symm
        rw [hce, hg_succ, hci, ite_eq_left (by simp [h1, h2]), one_mul]
      · have hce : C (t + 1) (i.val + 1) = C t (i.val + 1) := by
          simp only [h1, h2, ↓reduceIte, sub_self] at hC_jump; omega
        simp [h1, h2, hce, zmod2_add_self]
    · rw [ite_eq_right hti]
      have hce : C (t + 1) (i.val + 1) = C t (i.val + 1) := by
        let τ := BraidGroup.transposition w[t].1
        have hlt : ∀ r : Fin (n + 1), (τ r).val < i.val + 1 ↔ r.val < i.val + 1 := fun r ↦ by
          dsimp only [τ]; rw [BraidGroup.val_transposition_apply]; split_ifs <;> omega
        refine Int.ofNat.inj ?_
        change (C (t + 1) (i.val + 1) : ℤ) = (C t (i.val + 1) : ℤ)
        have h1 : (C (t + 1) (i.val + 1) : ℤ) = ∑ r : Fin (n + 1),
            if (τ r).val < i.val + 1 ∧ braidPrefixPerm w t r ∈ S then (1 : ℤ) else 0 := by
          dsimp only [C]
          rw [Finset.card_filter, Nat.cast_sum]
          simp_rw [apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
          refine (Fintype.sum_equiv τ _ _ fun r ↦ ?_).symm
          rw [braidPrefixPerm_succ w ht,
            ← Equiv.Perm.mul_apply (f := braidPrefixPerm w t * BraidGroup.transposition w[t].1)
              (g := τ)]
          dsimp only [τ]; rw [mul_assoc, BraidGroup.transposition_mul_self, mul_one]
        rw [h1]
        dsimp only [C]
        rw [Finset.card_filter, Nat.cast_sum]
        simp_rw [apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [hlt]
      rw [hce, sub_self]
  have htel : (∑ t ∈ Finset.range w.length,
      (g (C (t + 1) (i.val + 1)) - g (C t (i.val + 1)))) = 0 := by
    rw [Finset.sum_range_sub (fun t ↦ g (C t (i.val + 1))), hC_len, sub_self]
  rw [Finset.sum_filter]
  have hcon : (∑ t : Fin w.length,
      if w[t].1.val = i.val then
        (braidActiveSum w u (t + 1) i.val + braidActiveSum w u t i.val) *
          braidActiveSum w u t (i.val - 1)
      else 0) =
      ∑ t ∈ Finset.range w.length,
        (g (C (t + 1) (i.val + 1)) - g (C t (i.val + 1))) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hC_step t.isLt]
    simp only [Fin.getElem_fin]
  rw [hcon, htel]

private lemma sum_negSign_boundaryCycle {n : ℕ} (w : BraidWord (n + 1))
    (S : Finset (Fin (n + 1)))
    (hS : ∀ r : Fin (n + 1), BraidGroup.permHom (n + 1) w.toBraid r ∈ S ↔ r ∈ S) :
    let u := braidBoundaryCycle w fun r ↦ if r ∈ S then 1 else 0
    (∑ a : w.seifertLoops, u a * (negSign w a.1.1 + negSign w a.1.2)) =
      ∑ t : Fin w.length,
        if ¬(braidPrefixPerm w t (BraidGroup.strand w[t].1) ∈ S ↔
            braidPrefixPerm w t (BraidGroup.strandSucc w[t].1) ∈ S) then negSign w t else 0 := by
  intro u
  have h1 : (∑ a : w.seifertLoops, u a * negSign w a.1.1) =
      ∑ t : Fin w.length, braidActiveSum w u (t + 1) w[t].1.val * negSign w t := by
    calc (∑ a : w.seifertLoops, u a * negSign w a.1.1)
        = ∑ a : w.seifertLoops, ∑ t : Fin w.length,
            if a.1.1 = t.val then u a * negSign w t.val else 0 :=
          Finset.sum_congr rfl fun a _ ↦ by
            let t0 : Fin w.length := ⟨a.1.1, fst_lt_length a⟩
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0)]
            have h0 : ∑ t ∈ Finset.univ.erase t0,
                (if a.1.1 = t.val then u a * negSign w t.val else 0) = 0 :=
              Finset.sum_eq_zero fun t ht ↦ ite_eq_right_iff.mpr fun h ↦
                absurd (Fin.ext h.symm) (Finset.mem_erase.mp ht).1
            rw [h0, add_zero, ite_eq_left rfl]
      _ = ∑ t : Fin w.length, ∑ a : w.seifertLoops,
            if a.1.1 = t.val then u a * negSign w t.val else 0 := Finset.sum_comm
      _ = ∑ t : Fin w.length, braidActiveSum w u (t + 1) w[t].1.val * negSign w t :=
          Finset.sum_congr rfl fun t _ ↦ by
            simp only [Fin.getElem_fin]
            rw [braidActiveSum_succ_at_fst_eq w u t.isLt, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring
  have h2 : (∑ a : w.seifertLoops, u a * negSign w a.1.2) =
      ∑ t : Fin w.length, braidActiveSum w u t w[t].1.val * negSign w t := by
    calc (∑ a : w.seifertLoops, u a * negSign w a.1.2)
        = ∑ a : w.seifertLoops, ∑ t : Fin w.length,
            if a.1.2 = t.val then u a * negSign w t.val else 0 :=
          Finset.sum_congr rfl fun a _ ↦ by
            let t0 : Fin w.length := ⟨a.1.2, snd_lt_length a⟩
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0)]
            have h0 : ∑ t ∈ Finset.univ.erase t0,
                (if a.1.2 = t.val then u a * negSign w t.val else 0) = 0 :=
              Finset.sum_eq_zero fun t ht ↦ ite_eq_right_iff.mpr fun h ↦
                absurd (Fin.ext h.symm) (Finset.mem_erase.mp ht).1
            rw [h0, add_zero, ite_eq_left rfl]
      _ = ∑ t : Fin w.length, ∑ a : w.seifertLoops,
            if a.1.2 = t.val then u a * negSign w t.val else 0 := Finset.sum_comm
      _ = ∑ t : Fin w.length, braidActiveSum w u t w[t].1.val * negSign w t :=
          Finset.sum_congr rfl fun t _ ↦ by
            simp only [Fin.getElem_fin]
            rw [braidActiveSum_at_snd_eq w u t.isLt, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [Fin.getElem_fin]
  rw [← add_mul, add_comm, activeSum_boundaryCycle_step w S hS t.isLt]
  split_ifs <;> simp

private lemma sum_delta_eq_two_mul {n : ℕ} (w : BraidWord (n + 1))
    (S : Finset (Fin (n + 1)))
    (hS : ∀ r : Fin (n + 1), BraidGroup.permHom (n + 1) w.toBraid r ∈ S ↔ r ∈ S) :
    let u := braidBoundaryCycle w fun r ↦ if r ∈ S then 1 else 0
    (∑ t : Fin w.length,
      if ¬(braidPrefixPerm w t (BraidGroup.strand w[t].1) ∈ S ↔
          braidPrefixPerm w t (BraidGroup.strandSucc w[t].1) ∈ S) then (1 : ℤ) else 0) =
      2 * ((∑ a : w.seifertLoops, ((u a).val : ℤ)) -
        (∑ a : w.seifertLoops, ∑ b : w.seifertLoops,
          if a.1.2 = b.1.1 then ((u a).val : ℤ) * ((u b).val : ℤ) else 0)) := by
  classical
  intro u
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hsq : ∀ t : Fin w.length,
      (if ¬(braidPrefixPerm w t (BraidGroup.strand w[t].1) ∈ S ↔
          braidPrefixPerm w t (BraidGroup.strandSucc w[t].1) ∈ S) then (1 : ℤ) else 0) =
      (((braidActiveSum w u t w[t].1.val).val : ℤ) -
        ((braidActiveSum w u (t + 1) w[t].1.val).val : ℤ)) ^ 2 := fun t ↦ by
    have hstep := activeSum_boundaryCycle_step w S hS t.isLt
    change braidActiveSum w u t.val w[t.val].1.val +
        braidActiveSum w u (t.val + 1) w[t.val].1.val = _ at hstep
    simp only [Fin.getElem_fin] at hstep ⊢
    by_cases hδ : ¬(braidPrefixPerm w t.val (BraidGroup.strand w[t.val].1) ∈ S ↔
        braidPrefixPerm w t.val (BraidGroup.strandSucc w[t.val].1) ∈ S)
    · rw [ite_eq_left hδ] at hstep ⊢
      rcases hz2 (braidActiveSum w u t.val w[t.val].1.val) with h1 | h1 <;>
        rcases hz2 (braidActiveSum w u (t.val + 1) w[t.val].1.val) with h2 | h2 <;>
        simp only [h1, h2, ZMod.val_zero, ZMod.val_one] at hstep ⊢ <;>
        first | exact absurd hstep (by decide) | norm_num
    · rw [ite_eq_right hδ] at hstep ⊢
      rcases hz2 (braidActiveSum w u t.val w[t.val].1.val) with h1 | h1 <;>
        rcases hz2 (braidActiveSum w u (t.val + 1) w[t.val].1.val) with h2 | h2 <;>
        simp only [h1, h2, ZMod.val_zero, ZMod.val_one] at hstep ⊢ <;>
        first | exact absurd hstep (by decide) | norm_num
  have hsq_id : ∀ z : ZMod 2, ((z.val : ℤ) ^ 2) = (z.val : ℤ) := fun z ↦ by
    rcases hz2 z with rfl | rfl
    · simp
    · simp [ZMod.val_one]
  have ha : (∑ t : Fin w.length, ((braidActiveSum w u t w[t].1.val).val : ℤ) ^ 2) =
      ∑ a : w.seifertLoops, ((u a).val : ℤ) := by
    simp_rw [hsq_id, activeSum_snd_val_int]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    let t0 : Fin w.length := ⟨a.1.2, snd_lt_length a⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0)]
    have h0 : ∑ t ∈ Finset.univ.erase t0,
        (if a.1.2 = t.val then ((u a).val : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (Fin.ext h.symm) (Finset.mem_erase.mp ht).1
    rw [h0, add_zero]
    exact ite_eq_left rfl
  have hb : (∑ t : Fin w.length, ((braidActiveSum w u (t + 1) w[t].1.val).val : ℤ) ^ 2) =
      ∑ a : w.seifertLoops, ((u a).val : ℤ) := by
    simp_rw [hsq_id, activeSum_fst_val_int]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    let t0 : Fin w.length := ⟨a.1.1, fst_lt_length a⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0)]
    have h0 : ∑ t ∈ Finset.univ.erase t0,
        (if a.1.1 = t.val then ((u a).val : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (Fin.ext h.symm) (Finset.mem_erase.mp ht).1
    rw [h0, add_zero]
    exact ite_eq_left rfl
  have hsum_prod : (∑ t : Fin w.length,
      ((braidActiveSum w u t w[t].1.val).val : ℤ) *
        ((braidActiveSum w u (t + 1) w[t].1.val).val : ℤ)) =
      ∑ a : w.seifertLoops, ∑ b : w.seifertLoops,
        if a.1.2 = b.1.1 then ((u a).val : ℤ) * ((u b).val : ℤ) else 0 := by
    have hterm : ∀ t : Fin w.length,
        ((braidActiveSum w u t w[t].1.val).val : ℤ) *
          ((braidActiveSum w u (t + 1) w[t].1.val).val : ℤ) =
        ∑ a : w.seifertLoops, ∑ b : w.seifertLoops,
          if a.1.2 = t.val ∧ b.1.1 = t.val then ((u a).val : ℤ) * ((u b).val : ℤ) else 0 := by
      intro t
      rw [activeSum_snd_val_int, activeSum_fst_val_int, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases ha1 : a.1.2 = t.val <;> by_cases ha2 : b.1.1 = t.val <;> simp [ha1, ha2]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hab : a.1.2 = b.1.1
    · let t0 : Fin w.length := ⟨a.1.2, snd_lt_length a⟩
      rw [ite_eq_left hab, ← Finset.add_sum_erase _ _ (Finset.mem_univ t0)]
      have h0 : ∑ t ∈ Finset.univ.erase t0,
          (if a.1.2 = t.val ∧ b.1.1 = t.val then
            ((u a).val : ℤ) * ((u b).val : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun t ht ↦ ite_eq_right_iff.mpr fun ⟨h1, _⟩ ↦
          absurd (Fin.ext h1.symm) (Finset.mem_erase.mp ht).1
      rw [h0, add_zero]
      exact ite_eq_left ⟨rfl, hab.symm⟩
    · rw [ite_eq_right hab]
      exact Finset.sum_eq_zero fun t _ ↦ ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦
        absurd (h1.trans h2.symm) hab
  simp_rw [hsq, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h2m : (∑ t : Fin w.length, 2 * ((braidActiveSum w u t w[t].1.val).val : ℤ) *
        ((braidActiveSum w u (t + 1) w[t].1.val).val : ℤ)) =
      2 * ∑ t : Fin w.length, ((braidActiveSum w u t w[t].1.val).val : ℤ) *
        ((braidActiveSum w u (t + 1) w[t].1.val).val : ℤ) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [ha, hb, two_mul, h2m, hsum_prod]
  ring

private lemma properLinkWordDoubledLinking_eq_sum_delta {n : ℕ} (w : BraidWord (n + 1))
    (S : Finset (Fin (n + 1))) :
    properLinkWordDoubledLinking S w =
      ∑ t : Fin w.length,
        if ¬(braidPrefixPerm w t (BraidGroup.strand w[t].1) ∈ S ↔
            braidPrefixPerm w t (BraidGroup.strandSucc w[t].1) ∈ S)
        then (1 : ℤ) - 2 * ((negSign w t).val : ℤ) else 0 := by
  have haux : ∀ (pre suf : BraidWord (n + 1)),
      properLinkWordDoubledLinkingAux S (BraidGroup.permHom (n + 1) pre.toBraid) suf =
        ∑ k : Fin suf.length,
          if ¬(braidPrefixPerm (pre ++ suf) (pre.length + k) (BraidGroup.strand suf[k].1) ∈ S ↔
              braidPrefixPerm (pre ++ suf) (pre.length + k)
                (BraidGroup.strandSucc suf[k].1) ∈ S)
          then (suf[k].2 : ℤ) else 0 := by
    intro pre suf
    induction suf generalizing pre with
    | nil => rw [properLinkWordDoubledLinkingAux_nil]; simp
    | cons x suf ih =>
      rcases x with ⟨i, ε⟩
      rw [properLinkWordDoubledLinkingAux_cons]
      let e : Fin ((i, ε) :: suf).length ≃ Fin (suf.length + 1) := finCongr List.length_cons
      rw [Fintype.sum_equiv e _ (fun k : Fin (suf.length + 1) ↦
        if ¬(braidPrefixPerm (pre ++ (i, ε) :: suf) (pre.length + k)
              (BraidGroup.strand (((i, ε) :: suf)[k.val]'(by
                rw [List.length_cons]; exact k.isLt)).1) ∈ S ↔
            braidPrefixPerm (pre ++ (i, ε) :: suf) (pre.length + k)
              (BraidGroup.strandSucc (((i, ε) :: suf)[k.val]'(by
                rw [List.length_cons]; exact k.isLt)).1) ∈ S)
        then ((((i, ε) :: suf)[k.val]'(by
          rw [List.length_cons]; exact k.isLt)).2 : ℤ) else 0) (fun k ↦ by
          simp [e, Fin.getElem_fin]),
        Fin.sum_univ_succ]
      have hperm : BraidGroup.permHom (n + 1) (BraidWord.toBraid (pre ++ [(i, ε)])) =
          BraidGroup.permHom (n + 1) pre.toBraid * BraidGroup.transposition i := by
        rw [BraidWord.toBraid_append, map_mul, BraidWord.toBraid_cons, BraidWord.toBraid_nil,
          mul_one, permHom_sigma_zpow]
      have hih := ih (pre ++ [(i, ε)])
      rw [hperm] at hih
      rw [hih]
      congr 1
      · have hpref0 : braidPrefixPerm (pre ++ (i, ε) :: suf) pre.length =
            BraidGroup.permHom (n + 1) pre.toBraid := by simp [braidPrefixPerm_def]
        simp only [Fin.val_zero, add_zero, List.getElem_cons_zero, hpref0]
        split_ifs <;> simp_all
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [List.length_append, List.length_singleton, List.append_assoc,
          List.singleton_append, Fin.val_succ, List.getElem_cons_succ, Fin.getElem_fin]
        rw [show pre.length + 1 + k.val = pre.length + (k.val + 1) by omega]
  have h0 := haux ([] : BraidWord (n + 1)) w
  simp only [BraidWord.toBraid_nil, map_one, List.nil_append, List.length_nil, zero_add] at h0
  rw [properLinkWordDoubledLinking_def, h0]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [Fin.getElem_fin]
  split_ifs with hδ
  · rfl
  · exact signAt_eq_one_sub_two_neg w t.isLt

private lemma seifertModTwoQuad_boundaryCycle_ind {n : ℕ} (w : BraidWord (n + 1))
    (S : Finset (Fin (n + 1)))
    (hS : ∀ r : Fin (n + 1), BraidGroup.permHom (n + 1) w.toBraid r ∈ S ↔ r ∈ S) :
    TauCeti.KnotTheory.seifertModTwoQuad w.seifertMatrix
        (braidBoundaryCycle w (fun r ↦ if r ∈ S then 1 else 0)) =
      ((properLinkWordDoubledLinking S w / 2 : ℤ) : ZMod 2) := by
  classical
  let f : Fin (n + 1) → ZMod 2 := fun r ↦ if r ∈ S then 1 else 0
  let u := braidBoundaryCycle w f
  let δ : Fin w.length → Prop := fun t ↦
    ¬(braidPrefixPerm w t (BraidGroup.strand w[t].1) ∈ S ↔
      braidPrefixPerm w t (BraidGroup.strandSucc w[t].1) ∈ S)
  have hadj_zero : (∑ a : w.seifertLoops, ∑ b : w.seifertLoops,
      if w.levelAt a.1.1 = Option.map (· + 1) (w.levelAt b.1.1) ∧
          ((b.1.1 < a.1.1 ∧ a.1.1 < b.1.2 ∧ b.1.2 < a.1.2) ∨
           (a.1.1 < b.1.1 ∧ b.1.1 < a.1.2 ∧ a.1.2 < b.1.2)) then u a * u b else 0) = 0 := by
    simp_rw [boundaryCycle_adj_row_eq]
    rw [← Finset.sum_fiberwise (g := fun a : w.seifertLoops ↦ (w[a.1.1]'(fst_lt_length a)).1)
      (s := Finset.univ)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi0 : i.val = 0
    · refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hwi := (Finset.mem_filter.mp ha).2
      simp [hwi, hi0]
    · have hcon : (∑ a : w.seifertLoops with (w[a.1.1]'(fst_lt_length a)).1 = i,
          if (w[a.1.1]'(fst_lt_length a)).1.val = 0 then 0
          else u a * (braidActiveSum w u a.1.1 ((w[a.1.1]'(fst_lt_length a)).1.val - 1) +
            braidActiveSum w u a.1.2 ((w[a.1.1]'(fst_lt_length a)).1.val - 1))) =
          ∑ a : w.seifertLoops with (w[a.1.1]'(fst_lt_length a)).1.val = i.val,
            u a * (braidActiveSum w u a.1.1 (i.val - 1) +
              braidActiveSum w u a.1.2 (i.val - 1)) := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : (w[a.1.1]'(fst_lt_length a)).1 = i
        · simp [ha, hi0]
        · have ha' : (w[a.1.1]'(fst_lt_length a)).1.val ≠ i.val := fun h ↦ ha (Fin.ext h)
          simp [ha, ha']
      exact hcon.trans (boundaryCycle_adj_level_sum_eq_zero w S hS i hi0)
  have hsplit_u : (∑ a : w.seifertLoops, u a * (1 + negSign w a.1.1 + negSign w a.1.2)) =
      (∑ a : w.seifertLoops, u a) +
        (∑ a : w.seifertLoops, u a * (negSign w a.1.1 + negSign w a.1.2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [seifertModTwoQuad_eq_split, hadj_zero, add_zero, hsplit_u,
    sum_negSign_boundaryCycle w S hS]
  have hsplit_s : (∑ t : Fin w.length, if δ t then (1 : ℤ) - 2 * ((negSign w t).val : ℤ) else 0) =
      (∑ t : Fin w.length, if δ t then (1 : ℤ) else 0) -
        2 * ∑ t : Fin w.length, if δ t then ((negSign w t).val : ℤ) else 0 := by
    have hterm : ∀ t : Fin w.length,
        (if δ t then (1 : ℤ) - 2 * ((negSign w t).val : ℤ) else 0) =
          (if δ t then (1 : ℤ) else 0) -
            2 * (if δ t then ((negSign w t).val : ℤ) else 0) := fun t ↦ by
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hz_eq : properLinkWordDoubledLinking S w =
      2 * ((∑ a : w.seifertLoops, ((u a).val : ℤ)) -
        (∑ a : w.seifertLoops, ∑ b : w.seifertLoops,
          if a.1.2 = b.1.1 then ((u a).val : ℤ) * ((u b).val : ℤ) else 0) -
        (∑ t : Fin w.length, if δ t then ((negSign w t).val : ℤ) else 0)) := by
    rw [properLinkWordDoubledLinking_eq_sum_delta, hsplit_s, sum_delta_eq_two_mul w S hS]
    ring
  have hdiv : properLinkWordDoubledLinking S w / 2 =
      (∑ a : w.seifertLoops, ((u a).val : ℤ)) -
        (∑ a : w.seifertLoops, ∑ b : w.seifertLoops,
          if a.1.2 = b.1.1 then ((u a).val : ℤ) * ((u b).val : ℤ) else 0) -
        (∑ t : Fin w.length, if δ t then ((negSign w t).val : ℤ) else 0) := by
    rw [hz_eq]; omega
  rw [hdiv]
  push_cast
  simp only [ZMod.natCast_zmod_val, zmod2_sub_eq_add]
  ring

private lemma seifertModTwoQuad_sum_of_ker {n : ℕ} (w : BraidWord (n + 1)) {κ : Type*}
    (s : Finset κ) (g : κ → w.seifertLoops → ZMod 2)
    (hker : ∀ k ∈ s, g k ∈ LinearMap.ker (TauCeti.KnotTheory.seifertModTwoBilin w.seifertMatrix))
    (hquad : ∀ k ∈ s, TauCeti.KnotTheory.seifertModTwoQuad w.seifertMatrix (g k) = 0) :
    (∑ k ∈ s, g k) ∈ LinearMap.ker (TauCeti.KnotTheory.seifertModTwoBilin w.seifertMatrix) ∧
      TauCeti.KnotTheory.seifertModTwoQuad w.seifertMatrix (∑ k ∈ s, g k) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [TauCeti.KnotTheory.seifertModTwoQuad_zero]
  | insert a s ha ih =>
    have hmem_a := hker a (Finset.mem_insert_self a s)
    have hq_a := hquad a (Finset.mem_insert_self a s)
    obtain ⟨hmem_s, hq_s⟩ := ih (fun k hk ↦ hker k (Finset.mem_insert_of_mem hk))
      (fun k hk ↦ hquad k (Finset.mem_insert_of_mem hk))
    rw [Finset.sum_insert ha]
    refine ⟨Submodule.add_mem _ hmem_a hmem_s, ?_⟩
    rw [TauCeti.KnotTheory.seifertModTwoQuad_add, hq_a, hq_s,
      LinearMap.mem_ker.mp hmem_a, LinearMap.zero_apply, add_zero, add_zero]

private lemma perm_sameCycle_const {n : ℕ} {w : BraidWord (n + 1)} {f : Fin (n + 1) → ZMod 2}
    (hf : ∀ r, f (BraidGroup.permHom (n + 1) w.toBraid r) = f r) {a b : Fin (n + 1)}
    (h : (BraidGroup.permHom (n + 1) w.toBraid).SameCycle a b) : f a = f b := by
  obtain ⟨k, rfl⟩ := h
  set π := BraidGroup.permHom (n + 1) w.toBraid
  have hinv : ∀ r, f (π⁻¹ r) = f r := fun r ↦ by
    have := (hf (π⁻¹ r)).symm
    simpa [π] using this
  induction k using Int.induction_on generalizing a with
  | zero => simp
  | succ m ih => rw [_root_.zpow_add_one, Equiv.Perm.mul_apply, ← ih, hf]
  | pred m ih => rw [_root_.zpow_sub_one, Equiv.Perm.mul_apply, ← ih, hinv]

/-- A closed braid `w.toBraid` is a proper link if and only if the modulo-`2` Seifert quadratic form
vanishes identically on the modulo-`2` radical
`LinearMap.ker (seifertModTwoBilin w.seifertMatrix)`. -/
theorem properLink_iff_forall_ker_seifertModTwoQuad_eq_zero {n : ℕ} (w : BraidWord (n + 1)) :
    IsProperLink ⟨n, w.toBraid⟩ ↔
      ∀ x ∈ LinearMap.ker (TauCeti.KnotTheory.seifertModTwoBilin w.seifertMatrix),
        TauCeti.KnotTheory.seifertModTwoQuad w.seifertMatrix x = 0 := by
  classical
  let β : MarkovBraid := ⟨n, w.toBraid⟩
  let S_of : β.Components → Finset (Fin (n + 1)) := fun K ↦
    Finset.univ.filter fun r ↦ Quotient.mk _ r = K
  have hS_inv : ∀ (K : β.Components) (r : Fin (n + 1)),
      BraidGroup.permHom (n + 1) w.toBraid r ∈ S_of K ↔ r ∈ S_of K := fun K r ↦ by
    simp only [S_of, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsc : (BraidGroup.permHom (n + 1) w.toBraid).SameCycle
        (BraidGroup.permHom (n + 1) w.toBraid r) r :=
      Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one]⟩
    exact congrArg (· = K) (Quotient.sound hsc) |>.to_iff
  have hcomp_eq : ∀ K : β.Components,
      (componentTotalLinking β K : ZMod 2) =
        TauCeti.KnotTheory.seifertModTwoQuad w.seifertMatrix
          (braidBoundaryCycle w (fun r ↦ if r ∈ S_of K then 1 else 0)) := fun K ↦ by
    have hlk := componentTotalLinking_eq_of_toBraid_eq K (w := w) rfl (S_of K) fun r ↦ by
      simp [S_of]
    rw [hlk, seifertModTwoQuad_boundaryCycle_ind w (S_of K) (hS_inv K)]
  have hproper_iff : IsProperLink β ↔ ∀ K : β.Components,
      TauCeti.KnotTheory.seifertModTwoQuad w.seifertMatrix
        (braidBoundaryCycle w (fun r ↦ if r ∈ S_of K then 1 else 0)) = 0 := by
    rw [isProperLink_iff]
    refine forall_congr' fun K ↦ ?_
    rw [even_iff_two_dvd, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd, hcomp_eq K]
  rw [hproper_iff]
  constructor
  · intro hK x hx
    obtain ⟨f, hf, rfl⟩ := exists_braidBoundaryCycle_eq_of_mem_ker w hx
    let g_comp : β.Components → ZMod 2 := Quotient.lift f fun _ _ h ↦
      perm_sameCycle_const hf h
    have hf_sum : f = ∑ K : β.Components, g_comp K • fun r ↦ if r ∈ S_of K then 1 else 0 := by
      ext r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, S_of, Finset.mem_filter,
        Finset.mem_univ, true_and]
      let K0 : β.Components := Quotient.mk _ r
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ K0)]
      have h0 : ∑ K ∈ Finset.univ.erase K0,
          g_comp K * (if Quotient.mk _ r = K then (1 : ZMod 2) else 0) = 0 :=
        Finset.sum_eq_zero fun K hK ↦ by
          have hne : K0 ≠ K := (Finset.mem_erase.mp hK).1.symm
          simp [K0, hne]
      rw [h0, add_zero]
      simp [K0, g_comp]
    have hbc_sum : braidBoundaryCycle w f =
        ∑ K : β.Components,
          g_comp K • braidBoundaryCycle w (fun r ↦ if r ∈ S_of K then 1 else 0) := by
      conv_lhs => rw [hf_sum]
      have hlin : ∀ (s : Finset β.Components) (c : β.Components → ZMod 2)
          (fs : β.Components → Fin (n + 1) → ZMod 2),
          braidBoundaryCycle w (∑ K ∈ s, c K • fs K) =
            ∑ K ∈ s, c K • braidBoundaryCycle w (fs K) := by
        intro s c fs
        induction s using Finset.induction_on with
        | empty =>
          ext p
          obtain ⟨l, hl⟩ := levelAt_fst_eq_some p
          simp [braidBoundaryCycle_def, hl, braidStrandSumBelow_def]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha,
            braidBoundaryCycle_add, braidBoundaryCycle_smul, ih]
      exact hlin Finset.univ g_comp _
    rw [hbc_sum]
    refine (seifertModTwoQuad_sum_of_ker w Finset.univ
      (fun K ↦ g_comp K • braidBoundaryCycle w (fun r ↦ if r ∈ S_of K then 1 else 0))
      ?_ ?_).2
    · intro K _
      refine Submodule.smul_mem _ _ (braidBoundaryCycle_mem_ker w _ fun r ↦ by simp [hS_inv K r])
    · intro K _
      rw [TauCeti.KnotTheory.seifertModTwoQuad_smul, hK K, mul_zero]
  · intro hx K
    exact hx _ (braidBoundaryCycle_mem_ker w _ fun r ↦ by simp [hS_inv K r])

end KnotTheory.BMWTangleJonesRoots
