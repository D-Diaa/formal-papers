/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.LeeMetric.SpherePacking
public import Mathlib.Algebra.Order.AbsoluteValue.Int

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classical Golomb–Welch Perfect Lee Code, Lattice, and Conjecture

This module develops the classical radius-1 Golomb–Welch single-error-correcting perfect Lee code
and lattice together with the open Golomb–Welch conjecture and its low-dimensional sharpness
witnesses:

1. **Classical Golomb–Welch code and lattice**:
   `golombWelchParityMap`, `golombWelchCode` (of size `(2n + 1)^(n - 1)` and minimum Lee distance
   `3` for `n ≥ 2`), and `golombWelchLattice` (an additive radius-1 lattice tiling of `ℤⁿ`).
2. **The Golomb–Welch Conjecture and sharpness witnesses**:
   Named `Prop` predicates `GolombWelchConjecture` and `GolombWelchLatticeConjecture` asserting
   the nonexistence of radius-`r` perfect Lee codes / lattice tilings for `n ≥ 3` and `r ≥ 2`,
   together with unconditional constructive lattice tilings for all `r : ℕ` in dimensions `n = 1`
   and `n = 2` demonstrating sharpness of `n ≥ 3`.
-/

public section

namespace InformationTheory.Coding

open Finset Function TauCeti

/-! ### 1. Classical Golomb–Welch Perfect Lee Code and Lattice -/

section GolombWelchCode

private lemma gw_zmod_leeWeight_eq_one_iff {q : ℕ} (hq : 3 ≤ q) (a : ZMod q) :
    ZMod.leeWeight a = 1 ↔ a = 1 ∨ a = -1 := by
  have : NeZero q := ⟨by omega⟩
  constructor
  · intro h
    rw [ZMod.leeWeight_def] at h
    have hlt := a.val_lt
    rcases min_eq_iff.mp h with ⟨ha, _⟩ | ⟨ha, _⟩
    · left
      rw [← ZMod.natCast_zmod_val a, ha]
      simp
    · right
      have hval : a.val = q - 1 := by omega
      apply neg_injective.eq_iff.mp
      rw [neg_neg, ← ZMod.natCast_zmod_val (-a), ZMod.neg_val]
      have ha0 : a ≠ 0 := by rintro rfl; simp at hval; omega
      simp [ha0, hval, show q - (q - 1) = 1 by omega]
  · rintro (rfl | rfl)
    · exact ZMod.leeWeight_one (by omega)
    · rw [ZMod.leeWeight_neg, ZMod.leeWeight_one (by omega)]

private lemma gw_zmod_one_ne_neg_one {q : ℕ} (hq : 3 ≤ q) : (1 : ZMod q) ≠ -1 := by
  intro h
  have h2 : (2 : ZMod q) = 0 := by
    calc (2 : ZMod q) = 1 + 1 := by ring
      _ = -1 + 1 := by rw [← h]
      _ = 0 := by ring
  have hval := congrArg ZMod.val h2
  have : Fact (1 < q) := ⟨by omega⟩
  rw [ZMod.val_two_eq_two_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hval
  omega

/-- The Golomb–Welch parity-check linear map `x ↦ ∑ i, (i + 1) * x i` over `ZMod (2 * n + 1)`. -/
@[expose] def golombWelchParityMap (n : ℕ) :
    (Fin n → ZMod (2 * n + 1)) →ₗ[ZMod (2 * n + 1)] ZMod (2 * n + 1) where
  toFun x := ∑ i : Fin n, ((i.1 + 1 : ℕ) : ZMod (2 * n + 1)) * x i
  map_add' x y := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

@[simp]
theorem golombWelchParityMap_apply (n : ℕ) (x : Fin n → ZMod (2 * n + 1)) :
    golombWelchParityMap n x = ∑ i : Fin n, ((i.1 + 1 : ℕ) : ZMod (2 * n + 1)) * x i := rfl

/-- The classical `n`-dimensional Golomb–Welch single-error-correcting perfect Lee code
`ker (golombWelchParityMap n) ≤ (Fin n → ZMod (2 * n + 1))`. -/
@[expose] def golombWelchCode (n : ℕ) : LinearCode (ZMod (2 * n + 1)) (Fin n) :=
  LinearMap.ker (golombWelchParityMap n)

@[simp]
theorem mem_golombWelchCode_iff {n : ℕ} {x : Fin n → ZMod (2 * n + 1)} :
    x ∈ golombWelchCode n ↔ ∑ i : Fin n, ((i.1 + 1 : ℕ) : ZMod (2 * n + 1)) * x i = 0 :=
  Iff.rfl

/-- Cardinality of `golombWelchCode n` for `1 ≤ n` is `(2 * n + 1) ^ (n - 1)`. -/
theorem natCard_golombWelchCode {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (golombWelchCode n) = (2 * n + 1) ^ (n - 1) := by
  have hsurj : Function.Surjective (golombWelchParityMap n).toAddMonoidHom := by
    intro y
    refine ⟨Pi.single ⟨0, hn⟩ y, ?_⟩
    change golombWelchParityMap n (Pi.single ⟨0, hn⟩ y) = y
    rw [golombWelchParityMap_apply, Finset.sum_eq_single ⟨0, hn⟩]
    · simp
    · intro j _ hj; simp [hj]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  let qEquiv := QuotientAddGroup.quotientKerEquivOfSurjective
    (golombWelchParityMap n).toAddMonoidHom hsurj
  have hker_eq : (golombWelchParityMap n).toAddMonoidHom.ker =
      (golombWelchCode n).toAddSubgroup := rfl
  have hindex : (golombWelchCode n).toAddSubgroup.index = 2 * n + 1 := by
    rw [AddSubgroup.index_eq_card, ← hker_eq, Nat.card_congr qEquiv.toEquiv,
      Nat.card_eq_fintype_card, ZMod.card]
  have hmul := AddSubgroup.card_mul_index (golombWelchCode n).toAddSubgroup
  rw [hindex] at hmul
  have hcard_dom : Nat.card (Fin n → ZMod (2 * n + 1)) = (2 * n + 1) ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hcard_code : Nat.card (golombWelchCode n) =
      Nat.card (golombWelchCode n).toAddSubgroup := rfl
  rw [hcard_dom, ← hcard_code] at hmul
  have hpow : (2 * n + 1) ^ n = (2 * n + 1) ^ (n - 1) * (2 * n + 1) := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hpow] at hmul
  exact Nat.eq_of_mul_eq_mul_right (by omega) hmul

private lemma natCast_zmod_ne_zero_of_pos_of_lt {q k : ℕ} (hk0 : 0 < k) (hkq : k < q) :
    ((k : ℕ) : ZMod q) ≠ 0 := by
  have : NeZero q := ⟨by omega⟩
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hkq, ZMod.val_zero] at hval
  omega

private lemma zmod_add_or_sub_ne_zero {n : ℕ} {i₁ i₂ : Fin n} (hlt : i₁ < i₂)
    (s₁ s₂ : ℤ) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    (s₁ : ZMod (2 * n + 1)) * ((i₁.1 + 1 : ℕ) : ZMod (2 * n + 1)) +
      (s₂ : ZMod (2 * n + 1)) * ((i₂.1 + 1 : ℕ) : ZMod (2 * n + 1)) ≠ 0 := by
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
  · push_cast
    rw [one_mul, one_mul, show ((i₁.1 : ZMod (2 * n + 1)) + 1) + (i₂.1 + 1) =
        ((i₁.1 + 1 + (i₂.1 + 1) : ℕ) : ZMod (2 * n + 1)) by push_cast; ring]
    exact natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega)
  · push_cast
    rw [one_mul, show ((i₁.1 : ZMod (2 * n + 1)) + 1) + -1 * (i₂.1 + 1) =
        -(((i₂.1 - i₁.1 : ℕ) : ZMod (2 * n + 1))) by
      have hlt' : i₁.1 < i₂.1 := hlt
      rw [Nat.cast_sub hlt'.le]; ring]
    exact neg_ne_zero.mpr (natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega))
  · push_cast
    rw [one_mul, show -1 * ((i₁.1 : ZMod (2 * n + 1)) + 1) + (i₂.1 + 1) =
        ((i₂.1 - i₁.1 : ℕ) : ZMod (2 * n + 1)) by
      have hlt' : i₁.1 < i₂.1 := hlt
      rw [Nat.cast_sub hlt'.le]; ring]
    exact natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega)
  · push_cast
    rw [show -1 * ((i₁.1 : ZMod (2 * n + 1)) + 1) + -1 * (i₂.1 + 1) =
        -(((i₁.1 + 1 + (i₂.1 + 1) : ℕ) : ZMod (2 * n + 1))) by push_cast; ring]
    exact neg_ne_zero.mpr (natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega))

private lemma zmod_leeWeight_le_two_cases {q : ℕ} (hq : 5 ≤ q) {a : ZMod q}
    (ha : ZMod.leeWeight a ≤ 2) :
    a = 0 ∨ a = 1 ∨ a = -1 ∨ a = 2 ∨ a = -2 := by
  have : NeZero q := ⟨by omega⟩
  rw [ZMod.leeWeight_def] at ha
  have hlt := a.val_lt
  by_cases ha0 : a = 0
  · exact Or.inl ha0
  · have hpos : 0 < a.val := by
      by_contra h0
      exact ha0 ((ZMod.val_eq_zero a).mp (by omega))
    rcases le_or_gt a.val (q - a.val) with hle | hgt
    · have ha_le : a.val ≤ 2 := by omega
      rcases Nat.lt_or_ge a.val 2 with h1 | h2
      · have hval1 : a.val = 1 := by omega
        exact Or.inr (Or.inl (by rw [← ZMod.natCast_zmod_val a, hval1]; simp))
      · have hval2 : a.val = 2 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [← ZMod.natCast_zmod_val a, hval2]; simp))))
    · have hq_le : q - a.val ≤ 2 := by omega
      have hneg_val : (-a).val = q - a.val := by rw [ZMod.neg_val]; simp [ha0]
      rcases Nat.lt_or_ge (q - a.val) 2 with h1 | h2
      · have hval1 : (-a).val = 1 := by omega
        exact Or.inr (Or.inr (Or.inl (by
          rw [← neg_neg a, ← ZMod.natCast_zmod_val (-a), hval1]; simp)))
      · have hval2 : (-a).val = 2 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (by
          rw [← neg_neg a, ← ZMod.natCast_zmod_val (-a), hval2]; simp))))

theorem three_le_leeNorm_of_mem_golombWelchCode {n : ℕ}
    {w : Fin n → ZMod (2 * n + 1)} (hw : w ∈ golombWelchCode n) (hw0 : w ≠ 0) :
    3 ≤ leeNorm w := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso; apply hw0; ext i; exact Fin.elim0 i
  rcases Nat.lt_or_ge n 2 with hn1 | hn2
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    exfalso; apply hw0
    rw [mem_golombWelchCode_iff, Fin.sum_univ_one] at hw
    ext i; fin_cases i
    simpa using hw
  have hq5 : 5 ≤ 2 * n + 1 := by omega
  by_contra hlt
  have hle2 : leeNorm w ≤ 2 := by omega
  obtain ⟨i, hi⟩ : ∃ i : Fin n, w i ≠ 0 := by
    by_contra h0; push Not at h0; exact hw0 (funext h0)
  have hwi_pos : 0 < ZMod.leeWeight (w i) := ZMod.leeWeight_pos_iff.mpr hi
  have hwi_le2 : ZMod.leeWeight (w i) ≤ 2 := by
    have := Finset.single_le_sum (f := fun k ↦ ZMod.leeWeight (w k))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    rw [← leeNorm_def] at this; omega
  by_cases hother : ∃ j : Fin n, j ≠ i ∧ w j ≠ 0
  · obtain ⟨j, hji, hj⟩ := hother
    have hwj_pos : 0 < ZMod.leeWeight (w j) := ZMod.leeWeight_pos_iff.mpr hj
    have hsum_ij : ZMod.leeWeight (w i) + ZMod.leeWeight (w j) ≤ leeNorm w := by
      rw [leeNorm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hle := Finset.single_le_sum (f := fun k ↦ ZMod.leeWeight (w k))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      omega
    have hwi1 : ZMod.leeWeight (w i) = 1 := by omega
    have hwj1 : ZMod.leeWeight (w j) = 1 := by omega
    have hzero : ∀ k : Fin n, k ≠ i → k ≠ j → w k = 0 := by
      intro k hki hkj
      by_contra hk
      have hwk : 0 < ZMod.leeWeight (w k) := ZMod.leeWeight_pos_iff.mpr hk
      have hsum3 : ZMod.leeWeight (w i) + ZMod.leeWeight (w j) + ZMod.leeWeight (w k) ≤
          leeNorm w := by
        rw [leeNorm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ hjmem]
        have hle := Finset.single_le_sum (f := fun m ↦ ZMod.leeWeight (w m))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr
            ⟨hki, Finset.mem_univ k⟩⟩)
        omega
      omega
    rw [mem_golombWelchCode_iff] at hw
    have hsum_two :
        ∑ k : Fin n, ((k.1 + 1 : ℕ) : ZMod (2 * n + 1)) * w k =
          ((i.1 + 1 : ℕ) : ZMod (2 * n + 1)) * w i +
            ((j.1 + 1 : ℕ) : ZMod (2 * n + 1)) * w j := by
      have hrest0 : ∑ k ∈ (Finset.univ.erase i).erase j,
          ((k.1 + 1 : ℕ) : ZMod (2 * n + 1)) * w k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have h1 := Finset.mem_erase.mp hk
        have h2 := Finset.mem_erase.mp h1.2
        simp [hzero k h2.1 h1.1]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hjmem, hrest0, add_zero]
    rw [hsum_two] at hw
    rcases (gw_zmod_leeWeight_eq_one_iff (by omega : 3 ≤ 2 * n + 1) (w i)).mp hwi1 with hwi | hwi
      <;> rcases (gw_zmod_leeWeight_eq_one_iff (by omega : 3 ≤ 2 * n + 1) (w j)).mp hwj1 with
        hwj | hwj
    · rcases lt_or_gt_of_ne hji.symm with hij | hij
      · exact zmod_add_or_sub_ne_zero hij 1 1 (Or.inl rfl) (Or.inl rfl) (by
          rw [hwi, hwj] at hw; linear_combination hw)
      · exact zmod_add_or_sub_ne_zero hij 1 1 (Or.inl rfl) (Or.inl rfl) (by
          rw [hwi, hwj] at hw; linear_combination hw)
    · rcases lt_or_gt_of_ne hji.symm with hij | hij
      · exact zmod_add_or_sub_ne_zero hij 1 (-1) (Or.inl rfl) (Or.inr rfl) (by
          rw [hwi, hwj] at hw; linear_combination hw)
      · exact zmod_add_or_sub_ne_zero hij (-1) 1 (Or.inr rfl) (Or.inl rfl) (by
          rw [hwi, hwj] at hw; linear_combination hw)
    · rcases lt_or_gt_of_ne hji.symm with hij | hij
      · exact zmod_add_or_sub_ne_zero hij (-1) 1 (Or.inr rfl) (Or.inl rfl) (by
          rw [hwi, hwj] at hw; linear_combination hw)
      · exact zmod_add_or_sub_ne_zero hij 1 (-1) (Or.inl rfl) (Or.inr rfl) (by
          rw [hwi, hwj] at hw; linear_combination hw)
    · rcases lt_or_gt_of_ne hji.symm with hij | hij
      · exact zmod_add_or_sub_ne_zero hij (-1) (-1) (Or.inr rfl) (Or.inr rfl) (by
          rw [hwi, hwj] at hw; linear_combination hw)
      · exact zmod_add_or_sub_ne_zero hij (-1) (-1) (Or.inr rfl) (Or.inr rfl) (by
          rw [hwi, hwj] at hw; linear_combination hw)
  · push Not at hother
    rw [mem_golombWelchCode_iff, Finset.sum_eq_single i] at hw
    · rcases zmod_leeWeight_le_two_cases hq5 hwi_le2 with h | h | h | h | h
      · exact hi h
      · rw [h, mul_one] at hw
        exact natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega) hw
      · rw [h, mul_neg_one, neg_eq_zero] at hw
        exact natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega) hw
      · have heq : ((i.1 + 1 : ℕ) : ZMod (2 * n + 1)) * 2 =
            ((2 * (i.1 + 1) : ℕ) : ZMod (2 * n + 1)) := by push_cast; ring
        rw [h, heq] at hw
        exact natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega) hw
      · have heq : ((i.1 + 1 : ℕ) : ZMod (2 * n + 1)) * (-2) =
            -(((2 * (i.1 + 1) : ℕ) : ZMod (2 * n + 1))) := by push_cast; ring
        rw [h, heq, neg_eq_zero] at hw
        exact natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega) hw
    · intro k _ hki; simp [hother k hki]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'

/-- `golombWelchCode n` is a radius-1 perfect Lee code in `Fin n → ZMod (2 * n + 1)`. -/
theorem isLeePerfectCode_golombWelchCode (n : ℕ) :
    IsLeePerfectCode (golombWelchCode n : Set (Fin n → ZMod (2 * n + 1))) 1 := by
  classical
  rw [isLeePerfectCode_iff_existsUnique]
  intro y
  have : NeZero (2 * n + 1) := ⟨by omega⟩
  let s : ZMod (2 * n + 1) := golombWelchParityMap n y
  have hex_e : ∃ e : Fin n → ZMod (2 * n + 1),
      leeNorm e ≤ 1 ∧ golombWelchParityMap n e = s := by
    by_cases hs : s = 0
    · exact ⟨0, by simp, by simp [hs]⟩
    · have hlt := s.val_lt
      have hspos : 0 < s.val := by
        by_contra h0; exact hs ((ZMod.val_eq_zero s).mp (by omega))
      by_cases hle : s.val ≤ n
      · let i : Fin n := ⟨s.val - 1, by omega⟩
        refine ⟨Pi.single i 1, ?_, ?_⟩
        · rw [leeNorm_def, Finset.sum_eq_single i]
          · simpa using (ZMod.leeWeight_one (by omega : 2 ≤ 2 * n + 1)).le
          · intro j _ hji; simp [hji]
          · intro hi'; exact absurd (Finset.mem_univ i) hi'
        · rw [golombWelchParityMap_apply, Finset.sum_eq_single i]
          · simp only [Pi.single_eq_same, mul_one, i, show s.val - 1 + 1 = s.val by omega,
              ZMod.natCast_zmod_val]
          · intro j _ hji; simp [hji]
          · intro hi'; exact absurd (Finset.mem_univ i) hi'
      · have hcomp : 1 ≤ (2 * n + 1) - s.val ∧ (2 * n + 1) - s.val ≤ n := by omega
        let i : Fin n := ⟨(2 * n + 1) - s.val - 1, by omega⟩
        refine ⟨-Pi.single i 1, ?_, ?_⟩
        · rw [leeNorm_neg, leeNorm_def, Finset.sum_eq_single i]
          · simpa using (ZMod.leeWeight_one (by omega : 2 ≤ 2 * n + 1)).le
          · intro j _ hji; simp [hji]
          · intro hi'; exact absurd (Finset.mem_univ i) hi'
        · rw [map_neg, golombWelchParityMap_apply, Finset.sum_eq_single i]
          · simp only [Pi.single_eq_same, mul_one, i,
              show 2 * n + 1 - s.val - 1 + 1 = 2 * n + 1 - s.val by omega]
            rw [Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub, neg_neg,
              ZMod.natCast_zmod_val]
          · intro j _ hji; simp [hji]
          · intro hi'; exact absurd (Finset.mem_univ i) hi'
  obtain ⟨e, he_norm, he_map⟩ := hex_e
  refine ⟨y - e, ⟨?_, ?_⟩, ?_⟩
  · change golombWelchParityMap n (y - e) = 0
    rw [map_sub, he_map, sub_self]
  · rw [mem_leeBall, leeDist_def, ← leeNorm_neg, neg_sub, sub_sub_cancel]
    exact he_norm
  · rintro c' ⟨hc', hyc'⟩
    have hdiff_mem : c' - (y - e) ∈ golombWelchCode n :=
      (golombWelchCode n).sub_mem hc' (by
        change golombWelchParityMap n (y - e) = 0; rw [map_sub, he_map, sub_self])
    have hdiff_norm : leeNorm (c' - (y - e)) ≤ 2 := by
      have h1 : leeNorm (y - c') ≤ 1 := by
        have hm := mem_leeBall.mp hyc'
        rwa [leeDist_def, ← leeNorm_neg, neg_sub] at hm
      have heq : c' - (y - e) = e - (y - c') := by ring
      rw [heq, sub_eq_add_neg]
      exact (leeNorm_add_le _ _).trans (by rw [leeNorm_neg]; omega)
    by_contra hne
    have h3 := three_le_leeNorm_of_mem_golombWelchCode hdiff_mem (sub_ne_zero.mpr hne)
    omega

/-- For `2 ≤ n`, the classical Golomb–Welch code `golombWelchCode n` has minimum Lee distance
exactly `3`. -/
theorem leeMinDist_golombWelchCode {n : ℕ} (hn : 2 ≤ n) :
    Set.leeMinDist (golombWelchCode n : Set (Fin n → ZMod (2 * n + 1))) = 3 := by
  classical
  let w : Fin n → ZMod (2 * n + 1) :=
    2 • Pi.single ⟨0, by omega⟩ 1 - Pi.single ⟨1, by omega⟩ 1
  have hw_mem : w ∈ golombWelchCode n := by
    rw [mem_golombWelchCode_iff]
    change golombWelchParityMap n w = 0
    have hs0 : ∑ i : Fin n, ((i.1 + 1 : ℕ) : ZMod (2 * n + 1)) *
        (Pi.single ⟨0, by omega⟩ 1 : Fin n → ZMod (2 * n + 1)) i = 1 := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro j _ hj; simp [hj]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hs1 : ∑ i : Fin n, ((i.1 + 1 : ℕ) : ZMod (2 * n + 1)) *
        (Pi.single ⟨1, by omega⟩ 1 : Fin n → ZMod (2 * n + 1)) i = 2 := by
      rw [Finset.sum_eq_single ⟨1, by omega⟩]
      · simp
      · intro j _ hj; simp [hj]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    simp only [w, map_sub, map_nsmul, golombWelchParityMap_apply, hs0, hs1]
    simp
  have hw0' : w ⟨0, by omega⟩ = (2 : ZMod (2 * n + 1)) := by
    have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    simp [w, hne01, two_smul]
    norm_num
  have hw1' : w ⟨1, by omega⟩ = (-1 : ZMod (2 * n + 1)) := by
    have hne10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
    simp [w, hne10]
  have hw_ne0 : w ≠ 0 := by
    intro h0
    have h1 := congrFun h0 ⟨1, by omega⟩
    rw [hw1', Pi.zero_apply, neg_eq_zero] at h1
    have : Fact (1 < 2 * n + 1) := ⟨by omega⟩
    exact one_ne_zero h1
  have hne : (golombWelchCode n : Set (Fin n → ZMod (2 * n + 1))).Nontrivial :=
    ⟨w, hw_mem, 0, (golombWelchCode n).zero_mem, hw_ne0⟩
  have hle3 : Set.leeMinDist (golombWelchCode n : Set (Fin n → ZMod (2 * n + 1))) ≤ 3 := by
    have hnorm : leeNorm w = 3 := by
      rw [leeNorm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
      have hmem1 : (⟨1, by omega⟩ : Fin n) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
        Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem1]
      have hwrest : ∑ j ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩,
          ZMod.leeWeight (w j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have h1 := Finset.mem_erase.mp hj
        have h2 := Finset.mem_erase.mp h1.2
        have hj0 : j ≠ ⟨0, by omega⟩ := h2.1
        have hj1 : j ≠ ⟨1, by omega⟩ := h1.1
        simp [w, hj0, hj1]
      have hl2 : ZMod.leeWeight (2 : ZMod (2 * n + 1)) = 2 := by
        rw [ZMod.leeWeight_def, show (2 : ZMod (2 * n + 1)) = ((2 : ℕ) : ZMod (2 * n + 1)) by rfl,
          ZMod.val_natCast_of_lt (by omega)]
        omega
      have hl1 : ZMod.leeWeight (-1 : ZMod (2 * n + 1)) = 1 := by
        have : NeZero (2 * n + 1) := ⟨by omega⟩
        rw [ZMod.leeWeight_neg, ZMod.leeWeight_one (by omega)]
      rw [hw0', hw1', hl2, hl1, hwrest]
      norm_num
    exact hnorm ▸ Set.leeMinDist_le_leeNorm (golombWelchCode n).zero_mem hw_mem hw_ne0
  have hge3 : 3 ≤ Set.leeMinDist (golombWelchCode n : Set (Fin n → ZMod (2 * n + 1))) :=
    three_le_leeMinDist_of_isLeePerfectCode_one (isLeePerfectCode_golombWelchCode n) hne
  omega

/-- The integer Golomb–Welch lattice `golombWelchLattice n ≤ (Fin n → ℤ)` consisting of integer
vectors whose reduction modulo `2 * n + 1` lies in `golombWelchCode n`. -/
@[expose] def golombWelchLattice (n : ℕ) : AddSubgroup (Fin n → ℤ) :=
  ((golombWelchParityMap n).toAddMonoidHom.comp
    { toFun := fun x i ↦ (x i : ZMod (2 * n + 1))
      map_zero' := rfl
      map_add' := fun _ _ ↦ by ext; simp }).ker

@[simp]
theorem mem_golombWelchLattice_iff {n : ℕ} {x : Fin n → ℤ} :
    x ∈ golombWelchLattice n ↔
      (fun i ↦ (x i : ZMod (2 * n + 1))) ∈ golombWelchCode n :=
  Iff.rfl

/-- `golombWelchLattice n` is a radius-1 Lee lattice tiling of `ℤⁿ`. -/
theorem isIntLeeLatticeTiling_golombWelchLattice (n : ℕ) :
    IsIntLeeLatticeTiling (golombWelchLattice n) 1 := by
  classical
  intro y
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, ⟨(golombWelchLattice 0).zero_mem, ?_⟩, fun c' _ ↦ funext fun i ↦ Fin.elim0 i⟩
    rw [mem_intLeeBall, intLeeDist_def, intLeeNorm_def]
    simp
  have : NeZero (2 * n + 1) := ⟨by omega⟩
  have hq2 : 2 ≤ 2 * n + 1 := by omega
  let yMod : Fin n → ZMod (2 * n + 1) := fun i ↦ (y i : ZMod (2 * n + 1))
  have hperf := isLeePerfectCode_iff_existsUnique.mp (isLeePerfectCode_golombWelchCode n) yMod
  let cMod := hperf.choose
  have hcMod_mem : cMod ∈ golombWelchCode n := hperf.choose_spec.1.1
  have hcMod_ball : yMod ∈ leeBall cMod 1 := hperf.choose_spec.1.2
  have hdiff_norm : leeNorm (yMod - cMod) ≤ 1 := by
    have := mem_leeBall.mp hcMod_ball
    rwa [leeDist_def, ← leeNorm_neg, neg_sub] at this
  let liftCoord : ZMod (2 * n + 1) → ℤ := fun a ↦
    if a = 0 then 0 else if a = 1 then 1 else -1
  have ha_le1_cases : ∀ a : ZMod (2 * n + 1), ZMod.leeWeight a ≤ 1 →
      a = 0 ∨ a = 1 ∨ a = -1 := by
    intro a ha
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    · have hw1 : ZMod.leeWeight a = 1 := by
        have := ZMod.leeWeight_pos_iff.mpr ha0; omega
      exact Or.inr ((gw_zmod_leeWeight_eq_one_iff (by omega : 3 ≤ 2 * n + 1) a).mp hw1)
  have hlift_cast : ∀ a : ZMod (2 * n + 1), ZMod.leeWeight a ≤ 1 →
      (liftCoord a : ZMod (2 * n + 1)) = a := by
    intro a ha
    rcases ha_le1_cases a ha with rfl | rfl | rfl
    · simp [liftCoord]
    · have h10 : (1 : ZMod (2 * n + 1)) ≠ 0 := by
        have : Fact (1 < 2 * n + 1) := ⟨by omega⟩; exact one_ne_zero
      simp [liftCoord, h10]
    · have hn10 : (-1 : ZMod (2 * n + 1)) ≠ 0 := by
        have : Fact (1 < 2 * n + 1) := ⟨by omega⟩; exact neg_ne_zero.mpr one_ne_zero
      have h1n1 : (-1 : ZMod (2 * n + 1)) ≠ 1 :=
        (gw_zmod_one_ne_neg_one (by omega : 3 ≤ 2 * n + 1)).symm
      simp [liftCoord, hn10, h1n1]
  have hlift_abs : ∀ a : ZMod (2 * n + 1), ZMod.leeWeight a ≤ 1 →
      (liftCoord a).natAbs = ZMod.leeWeight a := by
    intro a ha
    rcases ha_le1_cases a ha with rfl | rfl | rfl
    · simp [liftCoord]
    · have h10 : (1 : ZMod (2 * n + 1)) ≠ 0 := by
        have : Fact (1 < 2 * n + 1) := ⟨by omega⟩; exact one_ne_zero
      simp [liftCoord, h10, ZMod.leeWeight_one hq2]
    · have hn10 : (-1 : ZMod (2 * n + 1)) ≠ 0 := by
        have : Fact (1 < 2 * n + 1) := ⟨by omega⟩; exact neg_ne_zero.mpr one_ne_zero
      have h1n1 : (-1 : ZMod (2 * n + 1)) ≠ 1 :=
        (gw_zmod_one_ne_neg_one (by omega : 3 ≤ 2 * n + 1)).symm
      simp [liftCoord, hn10, h1n1, ZMod.leeWeight_neg, ZMod.leeWeight_one hq2]
  let e : Fin n → ℤ := fun i ↦ liftCoord (yMod i - cMod i)
  have he_cast : ∀ i, (e i : ZMod (2 * n + 1)) = yMod i - cMod i := fun i ↦ by
    apply hlift_cast
    have hle := Finset.single_le_sum (f := fun j ↦ ZMod.leeWeight ((yMod - cMod) j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    rw [← leeNorm_def] at hle
    exact hle.trans hdiff_norm
  have he_norm : intLeeNorm e ≤ 1 := by
    rw [intLeeNorm_def]
    calc ∑ i : Fin n, (e i).natAbs
        = ∑ i : Fin n, ZMod.leeWeight ((yMod - cMod) i) := by
          refine Finset.sum_congr rfl fun i _ ↦ hlift_abs _ ?_
          have hle := Finset.single_le_sum (f := fun j ↦ ZMod.leeWeight ((yMod - cMod) j))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          rw [← leeNorm_def] at hle
          exact hle.trans hdiff_norm
      _ ≤ 1 := hdiff_norm
  refine ⟨y - e, ⟨?_, ?_⟩, ?_⟩
  · change y - e ∈ golombWelchLattice n
    rw [mem_golombWelchLattice_iff]
    have heq : (fun i ↦ ((y - e) i : ZMod (2 * n + 1))) = cMod := by
      ext i; simp only [Pi.sub_apply, Int.cast_sub, he_cast i]; ring
    rwa [heq]
  · rw [mem_intLeeBall, intLeeDist_def, ← intLeeNorm_neg, neg_sub, sub_sub_cancel]
    exact he_norm
  · rintro c' ⟨hc', hyc'⟩
    have hc'_mod : (fun i ↦ (c' i : ZMod (2 * n + 1))) ∈ golombWelchCode n :=
      mem_golombWelchLattice_iff.mp hc'
    have hdiff_mod : (fun i ↦ ((c' - (y - e)) i : ZMod (2 * n + 1))) ∈ golombWelchCode n := by
      have heq : (fun i ↦ ((c' - (y - e)) i : ZMod (2 * n + 1))) =
          (fun i ↦ (c' i : ZMod (2 * n + 1))) - cMod := by
        ext i; simp only [Pi.sub_apply, Int.cast_sub, he_cast i, yMod]; ring
      rw [heq]
      exact (golombWelchCode n).sub_mem hc'_mod hcMod_mem
    have hdiff_int_norm : intLeeNorm (c' - (y - e)) ≤ 2 := by
      have h1 : intLeeNorm (y - c') ≤ 1 := by
        have := mem_intLeeBall.mp hyc'
        rwa [intLeeDist_def, ← intLeeNorm_neg, neg_sub] at this
      have heq : c' - (y - e) = e - (y - c') := by ring
      rw [heq, sub_eq_add_neg]
      exact (intLeeNorm_add_le _ _).trans (by rw [intLeeNorm_neg]; omega)
    have hz_mod_le : ∀ a : ℤ, ZMod.leeWeight (a : ZMod (2 * n + 1)) ≤ a.natAbs := by
      intro a
      by_cases ha : 0 ≤ a
      · have ha_eq : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg ha
        have hcast : (a : ZMod (2 * n + 1)) = ((a.natAbs : ℕ) : ZMod (2 * n + 1)) := by
          conv_lhs => rw [← ha_eq, Int.cast_natCast]
        rw [hcast, ZMod.leeWeight_def, ZMod.val_natCast]
        exact min_le_of_left_le (Nat.mod_le _ _)
      · have ha_eq : (a.natAbs : ℤ) = -a := by
          rw [← Int.natAbs_neg]; exact Int.natAbs_of_nonneg (by omega)
        have hcast : ((-a : ℤ) : ZMod (2 * n + 1)) = ((a.natAbs : ℕ) : ZMod (2 * n + 1)) := by
          conv_lhs => rw [← ha_eq, Int.cast_natCast]
        have hw : ZMod.leeWeight (a : ZMod (2 * n + 1)) =
            ZMod.leeWeight ((-a : ℤ) : ZMod (2 * n + 1)) := by
          rw [Int.cast_neg, ZMod.leeWeight_neg]
        rw [hw, hcast, ZMod.leeWeight_def, ZMod.val_natCast]
        exact min_le_of_left_le (Nat.mod_le _ _)
    have hdiff_mod_norm : leeNorm (fun i ↦ ((c' - (y - e)) i : ZMod (2 * n + 1))) ≤ 2 := by
      rw [leeNorm_def]
      exact (Finset.sum_le_sum fun i _ ↦ hz_mod_le _).trans hdiff_int_norm
    have hdiff_mod_zero : (fun i ↦ ((c' - (y - e)) i : ZMod (2 * n + 1))) = 0 := by
      by_contra hnz
      have h3 := three_le_leeNorm_of_mem_golombWelchCode hdiff_mod hnz
      omega
    by_contra hne
    have hex : ∃ i : Fin n, (c' - (y - e)) i ≠ 0 := by
      by_contra h0; push Not at h0; exact hne (sub_eq_zero.mp (funext h0))
    obtain ⟨i, hi⟩ := hex
    have hle2 : ((c' - (y - e)) i).natAbs ≤ 2 := by
      have := Finset.single_le_sum (f := fun j ↦ ((c' - (y - e)) j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      rw [← intLeeNorm_def] at this; exact this.trans hdiff_int_norm
    have hdvd : ((2 * n + 1 : ℕ) : ℤ) ∣ (c' - (y - e)) i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun hdiff_mod_zero i)
    have hle_dvd : 2 * n + 1 ≤ ((c' - (y - e)) i).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hi) (Int.natCast_dvd.mp hdvd)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Fin.elim0 i
    · omega

theorem index_golombWelchLattice (n : ℕ) :
    (golombWelchLattice n).index = 2 * n + 1 := by
  rw [index_eq_natCard_intLeeBall_of_isIntLeeLatticeTiling
    (isIntLeeLatticeTiling_golombWelchLattice n), natCard_intLeeBall_one, Fintype.card_fin]

end GolombWelchCode

/-! ### 2. The Golomb–Welch Conjecture and Sharpness Witnesses -/

section GolombWelchConjecture

/-- **The Golomb–Welch Conjecture (1970)**: for every dimension `n ≥ 3` and radius `r ≥ 2`,
there exists no perfect `r`-error-correcting Lee code (close-packing tiling by Lee spheres of
radius `r`) in `ℤⁿ`. -/
@[expose] def GolombWelchConjecture : Prop :=
  ∀ (n r : ℕ), 3 ≤ n → 2 ≤ r → ¬ ∃ C : Set (Fin n → ℤ), IsIntLeePerfectCode C r

theorem golombWelchConjecture_def :
    GolombWelchConjecture =
      (∀ (n r : ℕ), 3 ≤ n → 2 ≤ r → ¬ ∃ C : Set (Fin n → ℤ), IsIntLeePerfectCode C r) := rfl

/-- Lattice version of the **Golomb–Welch Conjecture**: for every dimension `n ≥ 3` and
radius `r ≥ 2`, no additive sublattice `L ≤ (Fin n → ℤ)` gives a close-packing tiling of `ℤⁿ`
by Lee balls of radius `r`. -/
@[expose] def GolombWelchLatticeConjecture : Prop :=
  ∀ (n r : ℕ), 3 ≤ n → 2 ≤ r → ¬ ∃ L : AddSubgroup (Fin n → ℤ), IsIntLeeLatticeTiling L r

theorem golombWelchLatticeConjecture_def :
    GolombWelchLatticeConjecture =
      (∀ (n r : ℕ), 3 ≤ n → 2 ≤ r →
        ¬ ∃ L : AddSubgroup (Fin n → ℤ), IsIntLeeLatticeTiling L r) := rfl

theorem golombWelchConjecture_implies_lattice :
    GolombWelchConjecture → GolombWelchLatticeConjecture :=
  fun h n r hn hr ⟨L, hL⟩ ↦ h n r hn hr ⟨(L : Set (Fin n → ℤ)), hL⟩

private lemma int_natAbs_le_of_Icc {a : ℤ} {r : ℕ} (h : -(r : ℤ) ≤ a ∧ a ≤ r) :
    a.natAbs ≤ r :=
  Int.ofNat_le.mp (by rw [Int.natCast_natAbs]; exact abs_le.mpr h)

/-- Sharpness at dimension `n = 1`: for every radius `r : ℕ`, `(2 * r + 1) • ℤ` is a radius-`r`
Lee lattice tiling of `ℤ¹`. -/
theorem exists_isIntLeeLatticeTiling_fin_one (r : ℕ) :
    ∃ L : AddSubgroup (Fin 1 → ℤ), IsIntLeeLatticeTiling L r := by
  let q : ℤ := 2 * r + 1
  let φ : (Fin 1 → ℤ) →+ ZMod (2 * r + 1) :=
    { toFun := fun x ↦ (x 0 : ZMod (2 * r + 1))
      map_zero' := by simp
      map_add' := fun x y ↦ by simp }
  refine ⟨φ.ker, fun y ↦ ?_⟩
  let k : ℤ := (y 0 + r) / q
  let d : ℤ := (y 0 + r) % q - r
  have hqpos : 0 < q := by omega
  have hmod : 0 ≤ (y 0 + r) % q ∧ (y 0 + r) % q < q :=
    ⟨Int.emod_nonneg _ hqpos.ne', Int.emod_lt_of_pos _ hqpos⟩
  have heq : y 0 - q * k = d := by
    have hdiv := Int.mul_ediv_add_emod (y 0 + r) q
    change q * k + (y 0 + r) % q = y 0 + r at hdiv
    linarith
  have hd_abs : d.natAbs ≤ r := int_natAbs_le_of_Icc ⟨by omega, by omega⟩
  let c : Fin 1 → ℤ := fun _ ↦ q * k
  refine ⟨c, ⟨?_, ?_⟩, ?_⟩
  · change ((c 0 : ℤ) : ZMod (2 * r + 1)) = 0
    have hq_nat : q = ((2 * r + 1 : ℕ) : ℤ) := by push_cast [q]; ring
    simp only [c]
    rw [hq_nat, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  · rw [mem_intLeeBall, intLeeDist_def, intLeeNorm_def, Fin.sum_univ_one]
    have hc : (c - y) 0 = -d := by simp only [Pi.sub_apply, c]; linarith
    rwa [hc, Int.natAbs_neg]
  · rintro c' ⟨hc', hyc'⟩
    have hc'_dvd : q ∣ c' 0 := by
      have hm : ((c' 0 : ℤ) : ZMod (2 * r + 1)) = 0 := hc'
      simpa [q] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm
    have hc_dvd : q ∣ c 0 := ⟨k, rfl⟩
    have hdiff_dvd : q ∣ (c' 0 - c 0) := dvd_sub hc'_dvd hc_dvd
    have hdiff_abs : (c' 0 - c 0).natAbs ≤ 2 * r := by
      have h1 : (c' 0 - y 0).natAbs ≤ r := by
        have := mem_intLeeBall.mp hyc'
        rwa [intLeeDist_def, intLeeNorm_def, Fin.sum_univ_one] at this
      have heq' : c' 0 - c 0 = (c' 0 - y 0) - (c 0 - y 0) := by ring
      have h2 : (c 0 - y 0).natAbs ≤ r := by
        have : (c - y) 0 = -d := by simp only [Pi.sub_apply, c]; linarith
        change ((c - y) 0).natAbs ≤ r
        rwa [this, Int.natAbs_neg]
      have h3 := Int.natAbs_sub_le (c' 0 - y 0) (c 0 - y 0)
      omega
    have hzero : c' 0 - c 0 = 0 := by
      by_contra hnz
      have hqle : 2 * r + 1 ≤ (c' 0 - c 0).natAbs := by
        have hdvd_nat : 2 * r + 1 ∣ (c' 0 - c 0).natAbs :=
          Int.natCast_dvd.mp (by simpa [q] using hdiff_dvd)
        exact Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) hdvd_nat
      omega
    ext i; fin_cases i; exact sub_eq_zero.mp hzero

private def finTwoRowEmbed (a : ℤ) : ℤ ↪ (Fin 2 → ℤ) :=
  ⟨fun b ↦ ![a, b], fun _ _ h ↦ by simpa using congrFun h 1⟩

private def natCastEmbed : ℕ ↪ ℤ :=
  ⟨Nat.cast, fun _ _ h ↦ Int.ofNat.inj h⟩

private def negNatCastEmbed : ℕ ↪ ℤ :=
  ⟨fun k ↦ -(k : ℤ), fun _ _ h ↦ Int.ofNat.inj (neg_inj.mp h)⟩

private lemma card_intLeeDiamond_fin_two (r : ℕ) :
    ((Finset.Icc (-(r : ℤ)) r).biUnion fun a ↦
      (Finset.Icc (-((r : ℤ) - a.natAbs)) ((r : ℤ) - a.natAbs)).map (finTwoRowEmbed a)).card =
      2 * r ^ 2 + 2 * r + 1 := by
  have hsum_range : ∀ k : ℕ, 2 * ∑ j ∈ Finset.range k, j = k * (k - 1) := by
    intro k; induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      cases m with
      | zero => simp
      | succ m' => simp only [Nat.add_sub_cancel]; ring
  rw [Finset.card_biUnion]
  · have hrow : ∀ a ∈ Finset.Icc (-(r : ℤ)) r,
        ((Finset.Icc (-((r : ℤ) - a.natAbs)) ((r : ℤ) - a.natAbs)).map
          (finTwoRowEmbed a)).card = 2 * (r - a.natAbs) + 1 := by
      intro a ha
      rw [Finset.card_map, Int.card_Icc]
      have ha_le : a.natAbs ≤ r := int_natAbs_le_of_Icc (Finset.mem_Icc.mp ha)
      omega
    rw [Finset.sum_congr rfl hrow]
    have hsplit : ∑ a ∈ Finset.Icc (-(r : ℤ)) r, (2 * (r - a.natAbs) + 1) =
        (∑ k ∈ Finset.range (r + 1), (2 * (r - k) + 1)) +
          ∑ k ∈ Finset.Ico 1 (r + 1), (2 * (r - k) + 1) := by
      have h1 : Finset.Icc (-(r : ℤ)) r =
          (Finset.range (r + 1)).map natCastEmbed ∪
            (Finset.Ico 1 (r + 1)).map negNatCastEmbed := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_map, Finset.mem_range,
          Finset.mem_Ico]
        constructor
        · rintro ⟨ha1, ha2⟩
          by_cases ha0 : 0 ≤ a
          · left
            refine ⟨a.natAbs, ?_, ?_⟩
            · have hle : a.natAbs ≤ r := int_natAbs_le_of_Icc ⟨ha1, ha2⟩
              omega
            · change (a.natAbs : ℤ) = a; exact Int.natAbs_of_nonneg ha0
          · right
            have hle : a.natAbs ≤ r := int_natAbs_le_of_Icc ⟨ha1, ha2⟩
            refine ⟨a.natAbs, ⟨by omega, by omega⟩, ?_⟩
            change -(a.natAbs : ℤ) = a
            omega
        · rintro (⟨k, hk, hka⟩ | ⟨k, hk, hka⟩)
          · change (k : ℤ) = a at hka; subst hka; omega
          · change -(k : ℤ) = a at hka; subst hka; omega
      have hdisj : Disjoint
          ((Finset.range (r + 1)).map natCastEmbed)
          ((Finset.Ico 1 (r + 1)).map negNatCastEmbed) := by
        rw [Finset.disjoint_left]
        rintro _ h1 h2
        rw [Finset.mem_map] at h1 h2
        obtain ⟨k₁, _, h1'⟩ := h1
        obtain ⟨k₂, hk₂, h2'⟩ := h2
        rw [Finset.mem_Ico] at hk₂
        change (k₁ : ℤ) = _ at h1'
        change -(k₂ : ℤ) = _ at h2'
        omega
      rw [h1, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
      have hs1 : ∑ x ∈ Finset.range (r + 1), (2 * (r - (natCastEmbed x).natAbs) + 1) =
          ∑ k ∈ Finset.range (r + 1), (2 * (r - k) + 1) :=
        Finset.sum_congr rfl fun k _ ↦ rfl
      have hs2 : ∑ x ∈ Finset.Ico 1 (r + 1), (2 * (r - (negNatCastEmbed x).natAbs) + 1) =
          ∑ k ∈ Finset.Ico 1 (r + 1), (2 * (r - k) + 1) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hval : negNatCastEmbed k = -(k : ℤ) := rfl
        rw [hval, Int.natAbs_neg, Int.natAbs_natCast]
      rw [hs1, hs2]
    rw [hsplit]
    have hA : ∑ k ∈ Finset.range (r + 1), (2 * (r - k) + 1) = (r + 1) ^ 2 := by
      have hrev := Finset.sum_range_reflect (fun k ↦ 2 * k + 1) (r + 1)
      have hcongr : ∑ k ∈ Finset.range (r + 1), (2 * (r - k) + 1) =
          ∑ k ∈ Finset.range (r + 1), (2 * k + 1) := by
        rw [← hrev]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        congr 2
      rw [hcongr]
      have hodd : ∑ k ∈ Finset.range (r + 1), (2 * k + 1) =
          2 * ∑ k ∈ Finset.range (r + 1), k + (r + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
          Finset.mul_sum, mul_one]
      have hsr := hsum_range (r + 1)
      rw [Nat.add_sub_cancel] at hsr
      rw [hodd, hsr]; ring
    have hB : ∑ k ∈ Finset.Ico 1 (r + 1), (2 * (r - k) + 1) = r ^ 2 := by
      have hsum_add := Finset.sum_range_add_sum_Ico (fun k ↦ 2 * (r - k) + 1)
        (by omega : 1 ≤ r + 1)
      rw [Finset.sum_range_one, Nat.sub_zero, hA] at hsum_add
      have hsq : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
      linarith
    rw [hA, hB]; ring
  · intro a₁ _ a₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro p hp₁ hp₂
    rw [Finset.mem_map] at hp₁ hp₂
    obtain ⟨b₁, _, rfl⟩ := hp₁
    obtain ⟨b₂, _, heq⟩ := hp₂
    change ![a₂, b₂] = ![a₁, b₁] at heq
    exact hne (by simpa using (congrFun heq 0).symm)

/-- Sharpness at dimension `n = 2`: for every radius `r : ℕ`, there exists an additive lattice
tiling of `ℤ²` by integer Lee balls of radius `r`. -/
theorem exists_isIntLeeLatticeTiling_fin_two (r : ℕ) :
    ∃ L : AddSubgroup (Fin 2 → ℤ), IsIntLeeLatticeTiling L r := by
  let q : ℕ := 2 * r ^ 2 + 2 * r + 1
  have hq0 : 0 < q := by omega
  have : NeZero q := ⟨by omega⟩
  let φ : (Fin 2 → ℤ) →+ ZMod q :=
    { toFun := fun x ↦ (((r + 1 : ℤ) * x 0 + (r : ℤ) * x 1 : ℤ) : ZMod q)
      map_zero' := by simp
      map_add' := fun x y ↦ by simp only [Pi.add_apply, Int.cast_add]; push_cast; ring }
  have hinj_le : ∀ d : Fin 2 → ℤ, intLeeNorm d ≤ 2 * r → φ d = 0 → d = 0 := by
    intro d hd hφ
    have hnorm : (d 0).natAbs + (d 1).natAbs ≤ 2 * r := by
      simpa [intLeeNorm_def, Fin.sum_univ_two] using hd
    have hcomb_dvd : (q : ℤ) ∣ (r + 1 : ℤ) * d 0 + (r : ℤ) * d 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hφ
    have hcomb_abs : ((r + 1 : ℤ) * d 0 + (r : ℤ) * d 1).natAbs < q := by
      have h1 := Int.natAbs_add_le ((r + 1 : ℤ) * d 0) ((r : ℤ) * d 1)
      rw [Int.natAbs_mul, Int.natAbs_mul] at h1
      have ha : ((r + 1 : ℤ)).natAbs = r + 1 := by omega
      have hb : ((r : ℤ)).natAbs = r := by omega
      rw [ha, hb] at h1
      have hmul : (r + 1) * (d 0).natAbs + r * (d 1).natAbs ≤ (r + 1) * (2 * r) := by
        calc (r + 1) * (d 0).natAbs + r * (d 1).natAbs
            ≤ (r + 1) * (d 0).natAbs + (r + 1) * (d 1).natAbs := by gcongr; omega
          _ = (r + 1) * ((d 0).natAbs + (d 1).natAbs) := by ring
          _ ≤ (r + 1) * (2 * r) := by gcongr
      have hlt : (r + 1) * (2 * r) < q := by simp only [q]; nlinarith
      omega
    have hcomb_zero : (r + 1 : ℤ) * d 0 + (r : ℤ) * d 1 = 0 := by
      by_contra hnz
      have hdvd_nat : q ∣ ((r + 1 : ℤ) * d 0 + (r : ℤ) * d 1).natAbs :=
        Int.natCast_dvd.mp hcomb_dvd
      have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) hdvd_nat
      omega
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · have hd0 : d 0 = 0 := by simpa using hcomb_zero
      have hd1 : (d 1).natAbs = 0 := by omega
      ext i; fin_cases i
      · exact hd0
      · exact Int.natAbs_eq_zero.mp hd1
    · have hcop : IsCoprime (r + 1 : ℤ) (r : ℤ) :=
        ⟨1, -1, by ring⟩
      have hdvd0 : (r : ℤ) ∣ d 0 := by
        have hmul : (r : ℤ) ∣ (r + 1 : ℤ) * d 0 := ⟨-d 1, by linear_combination hcomb_zero⟩
        exact hcop.symm.dvd_of_dvd_mul_left hmul
      have hdvd1 : (r + 1 : ℤ) ∣ d 1 := by
        have hmul : (r + 1 : ℤ) ∣ (r : ℤ) * d 1 := ⟨-d 0, by linear_combination hcomb_zero⟩
        exact hcop.dvd_of_dvd_mul_left hmul
      have hd0_zero : d 0 = 0 := by
        by_contra hnz0
        have hd1_zero : d 1 ≠ 0 := fun h1 ↦ by
          rw [h1, mul_zero, add_zero] at hcomb_zero
          rcases mul_eq_zero.mp hcomb_zero with h | h
          · omega
          · exact hnz0 h
        have hle0 : r ≤ (d 0).natAbs :=
          Nat.le_of_dvd (Int.natAbs_pos.mpr hnz0) (Int.natCast_dvd.mp hdvd0)
        have hle1 : r + 1 ≤ (d 1).natAbs :=
          Nat.le_of_dvd (Int.natAbs_pos.mpr hd1_zero) (Int.natCast_dvd.mp hdvd1)
        omega
      have hd1_zero : d 1 = 0 := by
        rw [hd0_zero, mul_zero, zero_add] at hcomb_zero
        rcases mul_eq_zero.mp hcomb_zero with h | h
        · omega
        · exact h
      ext i; fin_cases i <;> assumption
  let S : Finset (Fin 2 → ℤ) := (Finset.Icc (-(r : ℤ)) r).biUnion fun a ↦
    (Finset.Icc (-((r : ℤ) - a.natAbs)) ((r : ℤ) - a.natAbs)).map (finTwoRowEmbed a)
  have hS_norm : ∀ x ∈ S, intLeeNorm x ≤ r := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨a, ha, hx'⟩ := hx
    rw [Finset.mem_map] at hx'
    obtain ⟨b, hb, rfl⟩ := hx'
    rw [Finset.mem_Icc] at ha hb
    change intLeeNorm ![a, b] ≤ r
    rw [intLeeNorm_def, Fin.sum_univ_two]
    change a.natAbs + b.natAbs ≤ r
    omega
  have hS_inj : Set.InjOn φ (S : Set (Fin 2 → ℤ)) := by
    intro x hx y hy hxy
    have hx' : intLeeNorm x ≤ r := hS_norm x hx
    have hy' : intLeeNorm y ≤ r := hS_norm y hy
    have hd_norm : intLeeNorm (x - y) ≤ 2 * r := by
      rw [sub_eq_add_neg]
      exact (intLeeNorm_add_le x (-y)).trans (by rw [intLeeNorm_neg]; omega)
    have hφ_sub : φ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    exact sub_eq_zero.mp (hinj_le (x - y) hd_norm hφ_sub)
  have hS_surj : ∀ z : ZMod q, ∃ x ∈ S, φ x = z := by
    intro z
    have hcard : (S.image φ).card = q := by
      rw [Finset.card_image_of_injOn hS_inj, card_intLeeDiamond_fin_two r]
    have himg : S.image φ = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hcard, ZMod.card])
    have hz : z ∈ S.image φ := himg ▸ Finset.mem_univ z
    exact Finset.mem_image.mp hz
  refine ⟨φ.ker, fun y ↦ ?_⟩
  obtain ⟨d, hdS, hd_eq⟩ := hS_surj (φ y)
  refine ⟨y - d, ⟨?_, ?_⟩, ?_⟩
  · change φ (y - d) = 0; rw [map_sub, hd_eq, sub_self]
  · rw [mem_intLeeBall, intLeeDist_def, ← intLeeNorm_neg, neg_sub, sub_sub_cancel]
    exact hS_norm d hdS
  · rintro c' ⟨hc', hyc'⟩
    have hdiff_norm : intLeeNorm (c' - (y - d)) ≤ 2 * r := by
      have h1 : intLeeNorm (y - c') ≤ r := by
        have := mem_intLeeBall.mp hyc'
        rwa [intLeeDist_def, ← intLeeNorm_neg, neg_sub] at this
      have h2 : intLeeNorm d ≤ r := hS_norm d hdS
      have heq : c' - (y - d) = d - (y - c') := by ring
      rw [heq, sub_eq_add_neg]
      exact (intLeeNorm_add_le _ _).trans (by rw [intLeeNorm_neg]; omega)
    have hφ_diff : φ (c' - (y - d)) = 0 := by
      rw [map_sub, map_sub, (hc' : φ c' = 0), hd_eq, sub_self, sub_zero]
    exact sub_eq_zero.mp (hinj_le _ hdiff_norm hφ_diff)

end GolombWelchConjecture

end InformationTheory.Coding

end
