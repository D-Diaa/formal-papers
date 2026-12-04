/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Game.Dyadic.Basic
public import PaperLib.SetTheory.Game.OrdinalSum

import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Tactic.Linarith

/-!
# Canonical Dyadic Forms, Simplicity, and Short Surreals

This module completes the canonical dyadic surreal isomorphism under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Minimal-birthday simplicity, finite birthdays, and non-reversibility**:
   every canonical dyadic pre-game `dyadicToPGame d` minimizes `birthday` among all numeric
   pre-games fitting `dyadicToPGame d`
   (`PaperLib.SetTheory.PGame.dyadicToPGame_birthday_le_of_fits`), hence minimizes `birthday` in
   its Conway equivalence class (`PaperLib.SetTheory.PGame.dyadicToPGame_minimal_birthday`), has
   finite ordinal birthday `< ω₀` (`PaperLib.SetTheory.PGame.birthday_dyadicToPGame_lt_omega0`), and
   has no reversible options (`PaperLib.SetTheory.PGame.dyadicToPGame_hasNoReversibleOptions`), so
   `dyadicToPGame d` is canonical in McKay's sense.
2. **Dyadic cut simplicity (`PaperLib.SetTheory.PGame.dyadicToPGame_cut_equiv`)**: for any dyadic
   rationals `a < b`, the two-option pre-game `{dyadicToPGame a | dyadicToPGame b}` is
   Conway-equivalent to `dyadicToPGame d` for the unique dyadic rational `d ∈ (a, b)` minimizing
   `(dyadicToPGame d).birthday` (via Conway's Simplicity Theorem).
3. **Short surreal numbers are dyadic**: every short numeric pre-game is Conway-equivalent to a
   unique `dyadicToPGame d` (`PaperLib.SetTheory.PGame.exists_dyadic_equiv_of_isShort_isNumeric`),
   yielding an explicit strictly order-preserving additive group isomorphism
   `PaperLib.SetTheory.Surreal.ofDyadic : Dyadic →+ Surreal.{u}` onto the subgroup of short surreal
   numbers (`PaperLib.SetTheory.Surreal.mem_range_ofDyadic_iff_isShort`).

## Main definitions

* `PaperLib.SetTheory.Surreal.IsShort`: predicate asserting that a surreal number admits a short
  numeric pre-game representative.
* `PaperLib.SetTheory.Surreal.ofDyadic`: canonical additive group homomorphism `Dyadic →+ Surreal`.
* `PaperLib.SetTheory.Surreal.ofDyadicOrderEmbedding`: bundled order embedding `Dyadic ↪o Surreal`
  underlying `ofDyadic`.

## Main results

* `PaperLib.SetTheory.PGame.birthday_dyadicToPGame_lt_omega0`,
  `PaperLib.SetTheory.PGame.intToPGame_birthday_le_of_fits`,
  `PaperLib.SetTheory.PGame.dyadicToPGame_birthday_le_of_fits`,
  `PaperLib.SetTheory.PGame.dyadicToPGame_minimal_birthday`,
  `PaperLib.SetTheory.PGame.dyadicToPGame_hasNoReversibleOptions`: finite birthdays,
  minimal-birthday simplicity, and non-reversibility of canonical dyadic pre-games.
* `PaperLib.SetTheory.PGame.dyadicToPGame_cut_equiv`,
  `PaperLib.SetTheory.PGame.exists_dyadic_equiv_of_isShort_isNumeric`: interval simplicity on
  `(a, b)` and existence/uniqueness of canonical dyadic representatives for short numeric
  pre-games.
* `PaperLib.SetTheory.Surreal.mem_range_ofDyadic_iff_isShort`,
  `PaperLib.SetTheory.Surreal.ofDyadic_le_iff`, `PaperLib.SetTheory.Surreal.ofDyadic_lt_iff`,
  `PaperLib.SetTheory.Surreal.ofDyadic_half`: characterization of short surreals as the image of
  `Dyadic` under `ofDyadic`.

## References

* J. H. Conway, *On Numbers and Games*, 2nd ed., A K Peters, Ltd., Natick, MA, 2001,
  ISBN 1-56881-127-6.
* A. Clow and N. A. McKay, *Ordinal Sums of Numbers*, 2023,
  doi:10.48550/arxiv.2305.16516.

## Tags

surreal numbers, dyadic rationals, Conway simplicity, short games, reversible options
-/

public noncomputable section

universe u

section PGameSection

open _root_.SetTheory _root_.SetTheory.PGame

namespace PaperLib.SetTheory.PGame

/-! ### 1. Minimal-birthday simplicity, finite birthdays, and non-reversibility -/

/-- Every canonical dyadic pre-game `dyadicToPGame d` has finite ordinal birthday (`< ω₀`). -/
theorem birthday_dyadicToPGame_lt_omega0 (d : Dyadic) :
    (dyadicToPGame d : PGame.{u}).birthday < (Ordinal.omega0 : Ordinal.{u}) :=
  IsShort.birthday_lt_omega0 (dyadicToPGame d)

private theorem fits_of_equiv_fits {z w x : PGame.{u}} (hzw : z.Equiv w) (hz : z.Fits x) :
    w.Fits x :=
  fits_iff.mpr ⟨fun i ↦ ((fits_iff.mp hz).1 i).trans_le hzw.le,
    fun j ↦ hzw.ge.trans_lt ((fits_iff.mp hz).2 j)⟩

/-- Any numeric pre-game fitting `intToPGame a` has birthday at least `(intToPGame a).birthday`. -/
theorem intToPGame_birthday_le_of_fits {a : ℤ} {w : PGame.{u}} [IsNumeric w]
    (hf : w.Fits (intToPGame a)) :
    (intToPGame a : PGame.{u}).birthday ≤ w.birthday := by
  -- Step 1: reduce negative integers to natural numbers via negation symmetry.
  suffices ∀ n : ℕ, ∀ w : PGame.{u}, IsNumeric w → w.Fits (natToPGame n) →
      (natToPGame n : PGame.{u}).birthday ≤ w.birthday by
    rcases Int.eq_nat_or_neg a with ⟨n, rfl | rfl⟩
    · simpa only [intToPGame_ofNat] using this n w inferInstance hf
    · have hf' : (-w).Fits (natToPGame n) := by
        rw [intToPGame_neg, intToPGame_ofNat] at hf
        refine fits_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩
        · have hR := (fits_iff.mp hf).2 (toRightMovesNeg.symm i)
          rw [moveRight_neg] at hR
          exact neg_lt_neg_iff.mp (by simpa only [neg_neg] using hR)
        · exact isEmptyElim j
      simpa only [intToPGame_neg, intToPGame_ofNat, birthday_neg] using
        this n (-w) inferInstance hf'
  -- Step 2: prove the natural-number case by bounding `w ≤ w.birthday.toPGame`.
  intro n w _ hwf
  cases n with
  | zero => rw [natToPGame_zero, birthday_zero]; exact zero_le
  | succ n =>
    rw [birthday_natToPGame, Nat.cast_add, Nat.cast_one, Order.add_one_le_iff]
    by_contra hle; push Not at hle
    have hw_le : w ≤ w.birthday.toPGame := le_birthday_toPGame w
    have hb_le : w.birthday.toPGame ≤ (n : Ordinal.{u}).toPGame := Ordinal.toPGame_le_iff.mpr hle
    have hn_le : (n : Ordinal.{u}).toPGame ≤ natToPGame n := (natToPGame_equiv_toPGame n).ge
    have hlt : (natToPGame n : PGame.{u}) < w := by
      simpa only [natToPGame_succ_moveLeft] using (fits_iff.mp hwf).1 default
    exact hlt.not_ge ((hw_le.trans hb_le).trans hn_le)

private theorem dyadic_ofOdd_pos_option_rel (n : ℤ) (q : ℕ) (hn : n % 2 = 1) :
    (((n - 1) / 2) % 2 = 1 ∧
      Dyadic.ofIntWithPrec ((n + 1) / 2) (q + 1) =
        Dyadic.ofIntWithPrec (((n - 1) / 2 + 1) / 2) q) ∨
    (((n + 1) / 2) % 2 = 1 ∧
      Dyadic.ofIntWithPrec ((n - 1) / 2) (q + 1) =
        Dyadic.ofIntWithPrec (((n + 1) / 2 - 1) / 2) q) := by
  have hparity : (n - 1) / 2 % 2 = 1 ∨ (n + 1) / 2 % 2 = 1 := by omega
  rcases hparity with hL | hR
  · refine Or.inl ⟨hL, ?_⟩
    rw [← Dyadic.toRat_inj, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
      Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
    have hpow : (2 : ℚ) ^ (-(q : ℤ)) = 2 * (2 : ℚ) ^ (-((q + 1 : ℕ) : ℤ)) := by
      rw [← zpow_one_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; congr 1; omega
    have hq : (2 : ℚ) * ((((n - 1) / 2 + 1) / 2 : ℤ) : ℚ) = (((n + 1) / 2 : ℤ) : ℚ) := by
      exact_mod_cast show 2 * (((n - 1) / 2 + 1) / 2) = (n + 1) / 2 by omega
    rw [hpow, ← mul_assoc, mul_comm ((((n - 1) / 2 + 1) / 2 : ℤ) : ℚ) 2, hq, Nat.cast_add,
      Nat.cast_one]
  · refine Or.inr ⟨hR, ?_⟩
    rw [← Dyadic.toRat_inj, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
      Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
    have hpow : (2 : ℚ) ^ (-(q : ℤ)) = 2 * (2 : ℚ) ^ (-((q + 1 : ℕ) : ℤ)) := by
      rw [← zpow_one_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; congr 1; omega
    have hq : (2 : ℚ) * ((((n + 1) / 2 - 1) / 2 : ℤ) : ℚ) = (((n - 1) / 2 : ℤ) : ℚ) := by
      exact_mod_cast show 2 * (((n + 1) / 2 - 1) / 2) = (n - 1) / 2 by omega
    rw [hpow, ← mul_assoc, mul_comm ((((n + 1) / 2 - 1) / 2 : ℤ) : ℚ) 2, hq, Nat.cast_add,
      Nat.cast_one]

private theorem dyadic_ofIntWithPrec_of_mod_two_eq_one (m : ℤ) (k : ℕ) (hm : m % 2 = 1) :
    Dyadic.ofIntWithPrec m k = Dyadic.ofOdd m k hm := by
  rw [← Dyadic.toRat_inj, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
    Dyadic.toRat_ofOdd_eq_mul_two_pow]

private theorem moveLeft_of_eq {x y : PGame.{u}} (h : x = y) (i : x.LeftMoves) :
    x.moveLeft i = y.moveLeft (cast (congrArg LeftMoves h) i) := by subst h; rfl

private theorem moveRight_of_eq {x y : PGame.{u}} (h : x = y) (j : x.RightMoves) :
    x.moveRight j = y.moveRight (cast (congrArg RightMoves h) j) := by subst h; rfl

private theorem birthday_lt_of_fits_of_ne_equiv {d : Dyadic} {w : PGame.{u}} [IsNumeric w]
    (hmin : ∀ z : PGame.{u}, IsNumeric z → z.Fits (dyadicToPGame d) →
      (dyadicToPGame d : PGame.{u}).birthday ≤ z.birthday)
    (hwf : w.Fits (dyadicToPGame d)) (hne : ¬ (dyadicToPGame d : PGame.{u}).Equiv w) :
    (dyadicToPGame d : PGame.{u}).birthday < w.birthday := by
  refine lt_of_le_of_ne (hmin w inferInstance hwf) fun heq_b ↦ hne ?_
  exact (@IsNumeric.equiv_of_fits_minimal_birthday _ w _ inferInstance hwf
    fun z hz hzf ↦ heq_b ▸ hmin z hz hzf).symm

/-- **Strong minimal-birthday simplicity for `dyadicToPGame`**: any numeric pre-game `w` fitting
`dyadicToPGame d` satisfies `(dyadicToPGame d).birthday ≤ w.birthday`. -/
theorem dyadicToPGame_birthday_le_of_fits (d : Dyadic) :
    ∀ w : PGame.{u}, IsNumeric w → w.Fits (dyadicToPGame d) →
      (dyadicToPGame d : PGame.{u}).birthday ≤ w.birthday := by
  -- Step 1: induct on `m ≥ dyadicMeasure d` and discharge integer cases.
  suffices ∀ m : ℕ, ∀ d : Dyadic, dyadicMeasure d ≤ m →
      (∀ w : PGame.{u}, IsNumeric w → w.Fits (dyadicToPGame d) →
        (dyadicToPGame d : PGame.{u}).birthday ≤ w.birthday) from
    this (dyadicMeasure d) d le_rfl
  intro m
  induction m with
  | zero =>
    intro d hd w hw hwf
    have toInt : ∃ z : ℤ, d = (z : Dyadic) := by
      cases d with
      | zero => exact ⟨0, rfl⟩
      | ofOdd n k hn =>
        exact ⟨n * 2 ^ (-k).toNat, dyadic_ofOdd_nonpos_eq_intCast n k hn
          (by rw [dyadicMeasure_ofOdd] at hd; omega)⟩
    obtain ⟨z, rfl⟩ := toInt
    rw [dyadicToPGame_intCast] at hwf ⊢
    exact @intToPGame_birthday_le_of_fits z w hw hwf
  | succ m ih =>
    intro d hd w hw hwf
    cases d with
    | zero => rw [Dyadic.zero_eq, dyadicToPGame_zero, birthday_zero]; exact zero_le
    | ofOdd n k hn =>
      by_cases hk : k ≤ 0
      · have hcast : Dyadic.ofOdd n k hn = ((n * 2 ^ (-k).toNat : ℤ) : Dyadic) :=
          dyadic_ofOdd_nonpos_eq_intCast n k hn hk
        rw [hcast, dyadicToPGame_intCast] at hwf ⊢
        exact @intToPGame_birthday_le_of_fits _ w hw hwf
      · -- Step 2: for `k = p + 1`, show both options `dL, dR` have birthday `< w.birthday`.
        obtain ⟨p, rfl⟩ : ∃ p : ℕ, k = (p + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
        have hpm : p ≤ m := by rw [dyadicMeasure_ofOdd] at hd; omega
        let dL := Dyadic.ofIntWithPrec ((n - 1) / 2) p
        let dR := Dyadic.ofIntWithPrec ((n + 1) / 2) p
        have hltL : (dyadicToPGame dL : PGame.{u}) < w := by
          simpa only [dyadicToPGame_ofOdd_pos_moveLeft] using (fits_iff.mp hwf).1 default
        have hltR : w < (dyadicToPGame dR : PGame.{u}) := by
          simpa only [dyadicToPGame_ofOdd_pos_moveRight] using (fits_iff.mp hwf).2 default
        have hbd_eq : (dyadicToPGame (Dyadic.ofOdd n (p + 1 : ℕ) hn) : PGame.{u}).birthday =
            max (dyadicToPGame dL : PGame.{u}).birthday
              (dyadicToPGame dR : PGame.{u}).birthday + 1 := by
          rw [dyadicToPGame_ofOdd_pos n p hn, birthday_mk, ciSup_unique, ciSup_unique,
            max_add_add_right]
        rw [hbd_eq, Order.add_one_le_iff]
        rcases p with _ | q
        · -- Step 2a: half-integer case `p = 0`, where `dL, dR` are consecutive integers.
          have hdL_eq : dL = (((n - 1) / 2 : ℤ) : Dyadic) := by
            rw [← Dyadic.toRat_inj, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
              Dyadic.toRat_intCast]; simp
          have hdR_eq : dR = (((n + 1) / 2 : ℤ) : Dyadic) := by
            rw [← Dyadic.toRat_inj, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
              Dyadic.toRat_intCast]; simp
          let q : ℤ := (n - 1) / 2
          have hq1 : (n + 1) / 2 = q + 1 := by omega
          by_cases hq_nonneg : 0 ≤ q
          · obtain ⟨a, ha⟩ : ∃ a : ℕ, q = a := ⟨q.toNat, by omega⟩
            have hwf_R : w.Fits (dyadicToPGame dR) := by
              rw [hdR_eq, hq1, ha, dyadicToPGame_intCast, ← Int.natCast_succ, intToPGame_ofNat]
              refine fits_iff.mpr ⟨fun _ ↦ ?_, isEmptyElim⟩
              rw [natToPGame_succ_moveLeft, ← intToPGame_ofNat, ← ha, ← dyadicToPGame_intCast,
                ← hdL_eq]
              exact hltL
            have hlt_R : (dyadicToPGame dR : PGame.{u}).birthday < w.birthday :=
              birthday_lt_of_fits_of_ne_equiv
                (ih dR ((dyadicMeasure_ofIntWithPrec_le _ 0).trans hpm)) hwf_R
                fun heq ↦ hltR.not_ge heq.le
            have hL_lt_R : (dyadicToPGame dL : PGame.{u}).birthday <
                (dyadicToPGame dR : PGame.{u}).birthday := by
              rw [hdL_eq, hdR_eq, hq1, ha, dyadicToPGame_intCast, dyadicToPGame_intCast,
                birthday_intToPGame, birthday_intToPGame]
              exact Nat.cast_lt.mpr (by omega)
            exact max_lt (hL_lt_R.trans hlt_R) hlt_R
          · obtain ⟨a, _⟩ : ∃ a : ℕ, q = -((a : ℤ) + 1) := ⟨(-q).toNat - 1, by omega⟩
            have hwf_L : w.Fits (dyadicToPGame dL) := by
              rw [hdL_eq, show (n - 1) / 2 = -((a : ℤ) + 1) by omega, dyadicToPGame_intCast]
              have hEmptyL : IsEmpty (intToPGame (-((a : ℤ) + 1)) : PGame.{u}).LeftMoves := by
                rw [leftMoves_intToPGame_neg_natCast_succ]; infer_instance
              refine fits_iff.mpr ⟨fun i ↦ (hEmptyL.false i).elim, fun _ ↦ ?_⟩
              rw [intToPGame_neg_natCast_succ_moveRight, show -(a : ℤ) = (n + 1) / 2 by omega,
                ← dyadicToPGame_intCast, ← hdR_eq]
              exact hltR
            have hlt_L : (dyadicToPGame dL : PGame.{u}).birthday < w.birthday :=
              birthday_lt_of_fits_of_ne_equiv
                (ih dL ((dyadicMeasure_ofIntWithPrec_le _ 0).trans hpm)) hwf_L
                fun heq ↦ hltL.not_ge heq.ge
            have hR_lt_L : (dyadicToPGame dR : PGame.{u}).birthday <
                (dyadicToPGame dL : PGame.{u}).birthday := by
              rw [hdL_eq, hdR_eq, show (n - 1) / 2 = -((a : ℤ) + 1) by omega,
                show (n + 1) / 2 = -(a : ℤ) by omega, dyadicToPGame_intCast,
                dyadicToPGame_intCast, birthday_intToPGame, birthday_intToPGame]
              exact Nat.cast_lt.mpr (by omega)
            exact max_lt hlt_L (hR_lt_L.trans hlt_L)
        · -- Step 2b: general `p = q + 1`, using the odd parity of `(n - 1)/2` or `(n + 1)/2`.
          rcases dyadic_ofOdd_pos_option_rel n q hn with ⟨hL_odd, hR_eq⟩ | ⟨hR_odd, hL_eq⟩
          · have hdL_eq : dL = Dyadic.ofOdd ((n - 1) / 2) (q + 1 : ℕ) hL_odd :=
              dyadic_ofIntWithPrec_of_mod_two_eq_one ((n - 1) / 2) (q + 1) hL_odd
            have hdL_meas : dyadicMeasure dL ≤ m := (dyadicMeasure_ofIntWithPrec_le _ _).trans hpm
            have hwf_L : w.Fits (dyadicToPGame dL) := by
              rw [hdL_eq]
              refine fits_iff.mpr ⟨fun i ↦ ?_, fun _ ↦ ?_⟩
              · rw [dyadicToPGame_ofOdd_pos_moveLeft]
                have hLL : (dyadicToPGame (Dyadic.ofIntWithPrec (((n - 1) / 2 - 1) / 2) q) :
                    PGame.{u}) < dyadicToPGame (Dyadic.ofOdd ((n - 1) / 2) (q + 1 : ℕ) hL_odd) := by
                  simpa only [dyadicToPGame_ofOdd_pos_moveLeft] using
                    IsNumeric.moveLeft_lt
                      (dyadicToPGame (Dyadic.ofOdd ((n - 1) / 2) (q + 1 : ℕ) hL_odd)) i
                rw [← hdL_eq] at hLL
                exact hLL.trans hltL
              · rw [dyadicToPGame_ofOdd_pos_moveRight]
                rw [← show dR = Dyadic.ofIntWithPrec (((n - 1) / 2 + 1) / 2) q from hR_eq]
                exact hltR
            have hlt_L : (dyadicToPGame dL : PGame.{u}).birthday < w.birthday :=
              birthday_lt_of_fits_of_ne_equiv (ih dL hdL_meas) hwf_L
                fun heq ↦ hltL.not_ge heq.ge
            have hR_lt_L : (dyadicToPGame dR : PGame.{u}).birthday <
                (dyadicToPGame dL : PGame.{u}).birthday := by
              let j₀ : (dyadicToPGame (Dyadic.ofOdd ((n - 1) / 2) (q + 1 : ℕ) hL_odd) :
                  PGame.{u}).RightMoves := default
              have hR_move : (dyadicToPGame dR : PGame.{u}) =
                  (dyadicToPGame (Dyadic.ofOdd ((n - 1) / 2) (q + 1 : ℕ) hL_odd) :
                    PGame.{u}).moveRight j₀ := by
                rw [dyadicToPGame_ofOdd_pos_moveRight]
                exact congrArg dyadicToPGame hR_eq
              have hlt_b := birthday_moveRight_lt
                (dyadicToPGame (Dyadic.ofOdd ((n - 1) / 2) (q + 1 : ℕ) hL_odd) : PGame.{u}) j₀
              rwa [← hR_move, ← hdL_eq] at hlt_b
            exact max_lt hlt_L (hR_lt_L.trans hlt_L)
          · have hdR_eq : dR = Dyadic.ofOdd ((n + 1) / 2) (q + 1 : ℕ) hR_odd :=
              dyadic_ofIntWithPrec_of_mod_two_eq_one ((n + 1) / 2) (q + 1) hR_odd
            have hdR_meas : dyadicMeasure dR ≤ m := (dyadicMeasure_ofIntWithPrec_le _ _).trans hpm
            have hwf_R : w.Fits (dyadicToPGame dR) := by
              rw [hdR_eq]
              refine fits_iff.mpr ⟨fun _ ↦ ?_, fun j ↦ ?_⟩
              · rw [dyadicToPGame_ofOdd_pos_moveLeft]
                rw [← show dL = Dyadic.ofIntWithPrec (((n + 1) / 2 - 1) / 2) q from hL_eq]
                exact hltL
              · rw [dyadicToPGame_ofOdd_pos_moveRight]
                have hRR : (dyadicToPGame (Dyadic.ofOdd ((n + 1) / 2) (q + 1 : ℕ) hR_odd) :
                    PGame.{u}) <
                    dyadicToPGame (Dyadic.ofIntWithPrec (((n + 1) / 2 + 1) / 2) q) := by
                  simpa only [dyadicToPGame_ofOdd_pos_moveRight] using
                    IsNumeric.lt_moveRight
                      (dyadicToPGame (Dyadic.ofOdd ((n + 1) / 2) (q + 1 : ℕ) hR_odd)) j
                rw [← hdR_eq] at hRR
                exact hltR.trans hRR
            have hlt_R : (dyadicToPGame dR : PGame.{u}).birthday < w.birthday :=
              birthday_lt_of_fits_of_ne_equiv (ih dR hdR_meas) hwf_R
                fun heq ↦ hltR.not_ge heq.le
            have hL_lt_R : (dyadicToPGame dL : PGame.{u}).birthday <
                (dyadicToPGame dR : PGame.{u}).birthday := by
              let i₀ : (dyadicToPGame (Dyadic.ofOdd ((n + 1) / 2) (q + 1 : ℕ) hR_odd) :
                  PGame.{u}).LeftMoves := default
              have hL_move : (dyadicToPGame dL : PGame.{u}) =
                  (dyadicToPGame (Dyadic.ofOdd ((n + 1) / 2) (q + 1 : ℕ) hR_odd) :
                    PGame.{u}).moveLeft i₀ := by
                rw [dyadicToPGame_ofOdd_pos_moveLeft]
                exact congrArg dyadicToPGame hL_eq
              have hlt_b := birthday_moveLeft_lt
                (dyadicToPGame (Dyadic.ofOdd ((n + 1) / 2) (q + 1 : ℕ) hR_odd) : PGame.{u}) i₀
              rwa [← hL_move, ← hdR_eq] at hlt_b
            exact max_lt (hL_lt_R.trans hlt_R) hlt_R

/-- **Minimal-birthday uniqueness for canonical dyadic pre-games**: if `w` is numeric and
Conway-equivalent to `dyadicToPGame d`, then `(dyadicToPGame d).birthday ≤ w.birthday`. -/
theorem dyadicToPGame_minimal_birthday (d : Dyadic) (w : PGame.{u}) [IsNumeric w]
    (heq : (dyadicToPGame d : PGame.{u}).Equiv w) :
    (dyadicToPGame d : PGame.{u}).birthday ≤ w.birthday :=
  dyadicToPGame_birthday_le_of_fits d w inferInstance
    (fits_of_equiv_fits heq (IsNumeric.fits_self (dyadicToPGame d)))

private theorem intToPGame_hasNoReversibleOptions (a : ℤ) :
    HasNoReversibleOptions (intToPGame a : PGame.{u}) := by
  suffices ∀ n : ℕ, HasNoReversibleOptions (natToPGame n : PGame.{u}) by
    rcases Int.eq_nat_or_neg a with ⟨n, rfl | rfl⟩
    · simpa only [intToPGame_ofNat] using this n
    · rw [intToPGame_neg, intToPGame_ofNat, hasNoReversibleOptions_neg_iff]; exact this n
  intro n
  cases n with
  | zero => exact hasNoReversibleOptions_zero
  | succ n =>
    refine ⟨fun ⟨i, j, _⟩ ↦ ?_, fun ⟨j, _⟩ ↦ isEmptyElim j⟩
    revert j
    rw [natToPGame_succ_moveLeft]
    exact isEmptyElim

private theorem dyadicToPGame_moveLeft_eq_dyadic_measure (d : Dyadic)
    (i : (dyadicToPGame d : PGame.{u}).LeftMoves) :
    ∃ d' : Dyadic, (dyadicToPGame d : PGame.{u}).moveLeft i = dyadicToPGame d' ∧ d' < d ∧
      dyadicMeasure d' ≤ dyadicMeasure d := by
  cases d with
  | zero =>
    exact (show IsEmpty (dyadicToPGame Dyadic.zero : PGame.{u}).LeftMoves by
      change IsEmpty (dyadicToPGame 0 : PGame.{u}).LeftMoves
      rw [dyadicToPGame_zero]; exact instIsEmptyLeftMovesZero).false i |>.elim
  | ofOdd n k hn =>
    by_cases hk : k ≤ 0
    · let z : ℤ := n * 2 ^ (-k).toNat
      have hz_dy : Dyadic.ofOdd n k hn = (z : Dyadic) := dyadic_ofOdd_nonpos_eq_intCast n k hn hk
      have hpg : (dyadicToPGame (Dyadic.ofOdd n k hn) : PGame.{u}) = intToPGame z :=
        dyadicToPGame_ofOdd_nonpos n k hn hk
      have hzp : 0 < z := by
        by_contra hle; push Not at hle
        rcases Int.eq_nat_or_neg z with ⟨a, _ | ha⟩
        · exact (show IsEmpty (dyadicToPGame (Dyadic.ofOdd n k hn) : PGame.{u}).LeftMoves by
            rw [hpg, show z = 0 by omega, intToPGame_zero]; exact instIsEmptyLeftMovesZero).false i
        · rcases a with _ | a
          · exact (show IsEmpty (dyadicToPGame (Dyadic.ofOdd n k hn) : PGame.{u}).LeftMoves by
              rw [hpg, show z = 0 by omega, intToPGame_zero]
              exact instIsEmptyLeftMovesZero).false i
          · exact (show IsEmpty (dyadicToPGame (Dyadic.ofOdd n k hn) : PGame.{u}).LeftMoves by
              rw [hpg, ha, show -((a + 1 : ℕ) : ℤ) = -((a : ℤ) + 1) by omega,
                leftMoves_intToPGame_neg_natCast_succ]; infer_instance).false i
      obtain ⟨a, ha⟩ : ∃ a : ℕ, z = ((a : ℤ) + 1) := ⟨z.toNat - 1, by omega⟩
      have hpg' : (dyadicToPGame (Dyadic.ofOdd n k hn) : PGame.{u}) =
          intToPGame ((a : ℤ) + 1) := by
        rw [hpg, ha]
      refine ⟨((a : ℤ) : Dyadic), ?_, ?_, by rw [dyadicMeasure_intCast]; exact Nat.zero_le _⟩
      · rw [moveLeft_of_eq hpg' i, intToPGame_natCast_succ_moveLeft, dyadicToPGame_intCast]
      · rw [hz_dy, ← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_intCast, Dyadic.toRat_intCast]
        exact_mod_cast show (a : ℤ) < z by omega
    · obtain ⟨p, rfl⟩ : ∃ p : ℕ, k = (p + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
      refine ⟨Dyadic.ofIntWithPrec ((n - 1) / 2) p, dyadicToPGame_ofOdd_pos_moveLeft n p hn i,
        ?_, (dyadicMeasure_ofIntWithPrec_le _ p).trans (by rw [dyadicMeasure_ofOdd]; omega)⟩
      rw [← dyadicToPGame_lt_iff, ← dyadicToPGame_ofOdd_pos_moveLeft n p hn i]
      exact IsNumeric.moveLeft_lt (dyadicToPGame (Dyadic.ofOdd n (p + 1 : ℕ) hn)) i

private theorem dyadicToPGame_moveRight_eq_dyadic_measure (d : Dyadic)
    (j : (dyadicToPGame d : PGame.{u}).RightMoves) :
    ∃ d' : Dyadic, (dyadicToPGame d : PGame.{u}).moveRight j = dyadicToPGame d' ∧ d < d' ∧
      dyadicMeasure d' ≤ dyadicMeasure d := by
  cases d with
  | zero =>
    exact (show IsEmpty (dyadicToPGame Dyadic.zero : PGame.{u}).RightMoves by
      change IsEmpty (dyadicToPGame 0 : PGame.{u}).RightMoves
      rw [dyadicToPGame_zero]; exact instIsEmptyRightMovesZero).false j |>.elim
  | ofOdd n k hn =>
    by_cases hk : k ≤ 0
    · let z : ℤ := n * 2 ^ (-k).toNat
      have hz_dy : Dyadic.ofOdd n k hn = (z : Dyadic) := dyadic_ofOdd_nonpos_eq_intCast n k hn hk
      have hpg : (dyadicToPGame (Dyadic.ofOdd n k hn) : PGame.{u}) = intToPGame z :=
        dyadicToPGame_ofOdd_nonpos n k hn hk
      have hzn : z < 0 := by
        by_contra hge; push Not at hge
        obtain ⟨a, ha⟩ : ∃ a : ℕ, z = (a : ℤ) := ⟨z.toNat, by omega⟩
        exact (show IsEmpty (dyadicToPGame (Dyadic.ofOdd n k hn) : PGame.{u}).RightMoves by
          rw [hpg, ha, intToPGame_ofNat, rightMoves_natToPGame]; infer_instance).false j
      obtain ⟨a, ha⟩ : ∃ a : ℕ, z = -((a : ℤ) + 1) := ⟨(-z).toNat - 1, by omega⟩
      have hpg' : (dyadicToPGame (Dyadic.ofOdd n k hn) : PGame.{u}) =
          intToPGame (-((a : ℤ) + 1)) := by
        rw [hpg, ha]
      refine ⟨((-(a : ℤ) : ℤ) : Dyadic), ?_, ?_,
        by rw [dyadicMeasure_intCast]; exact Nat.zero_le _⟩
      · rw [moveRight_of_eq hpg' j, intToPGame_neg_natCast_succ_moveRight, dyadicToPGame_intCast]
      · rw [hz_dy, ← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_intCast, Dyadic.toRat_intCast]
        exact_mod_cast show z < -(a : ℤ) by omega
    · obtain ⟨p, rfl⟩ : ∃ p : ℕ, k = (p + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
      refine ⟨Dyadic.ofIntWithPrec ((n + 1) / 2) p, dyadicToPGame_ofOdd_pos_moveRight n p hn j,
        ?_, (dyadicMeasure_ofIntWithPrec_le _ p).trans (by rw [dyadicMeasure_ofOdd]; omega)⟩
      rw [← dyadicToPGame_lt_iff, ← dyadicToPGame_ofOdd_pos_moveRight n p hn j]
      exact IsNumeric.lt_moveRight (dyadicToPGame (Dyadic.ofOdd n (p + 1 : ℕ) hn)) j

private theorem dyadic_rat_mul_zpow (x : Dyadic) (p : ℕ) (hx : dyadicMeasure x ≤ p) :
    ∃ a : ℤ, x.toRat = a * (2 : ℚ) ^ (-(p : ℤ)) := by
  cases x with
  | zero => exact ⟨0, by simp⟩
  | ofOdd nx kx _ =>
    have hkx : kx ≤ p := by rw [dyadicMeasure_ofOdd] at hx; omega
    obtain ⟨d, _⟩ : ∃ d : ℕ, (p : ℤ) - kx = d := ⟨((p : ℤ) - kx).toNat, by omega⟩
    refine ⟨nx * 2 ^ d, ?_⟩
    rw [Dyadic.toRat_ofOdd_eq_mul_two_pow,
      show (2 : ℚ) ^ (-kx) = (2 : ℚ) ^ (d : ℤ) * (2 : ℚ) ^ (-(p : ℤ)) by
        rw [← zpow_add₀ (by norm_num)]; congr 1; omega]
    push_cast; rw [zpow_natCast, mul_assoc]

/-- Every canonical dyadic pre-game `dyadicToPGame d` has no reversible options in McKay's sense
(`HasNoReversibleOptions`), so it satisfies Clow–McKay ordinal-sum congruence. -/
theorem dyadicToPGame_hasNoReversibleOptions (d : Dyadic) :
    HasNoReversibleOptions (dyadicToPGame d : PGame.{u}) := by
  cases d with
  | zero => rw [Dyadic.zero_eq, dyadicToPGame_zero]; exact hasNoReversibleOptions_zero
  | ofOdd n k hn =>
    by_cases hk : k ≤ 0
    · rw [dyadicToPGame_ofOdd_nonpos n k hn hk]
      exact intToPGame_hasNoReversibleOptions _
    · -- Step 1: reduce to comparing `2^(-p)`-multiples on Left-Right and Right-Left grand-options.
      obtain ⟨p, rfl⟩ : ∃ p : ℕ, k = (p + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
      let dL := Dyadic.ofIntWithPrec ((n - 1) / 2) p
      let dR := Dyadic.ofIntWithPrec ((n + 1) / 2) p
      rw [hasNoReversibleOptions_iff_forall]
      refine ⟨fun i j ↦ ?_, fun j i ↦ ?_⟩
      · -- Step 2: every Right option `z` of `dL` satisfies `z ≥ dR > d`.
        have hL_mv := dyadicToPGame_ofOdd_pos_moveLeft n p hn i
        let j' : (dyadicToPGame dL : PGame.{u}).RightMoves :=
          cast (congrArg RightMoves hL_mv) j
        obtain ⟨z, hz_pg, hz_gt, hz_meas⟩ := dyadicToPGame_moveRight_eq_dyadic_measure dL j'
        rw [moveRight_of_eq hL_mv j, hz_pg, IsNumeric.lf_iff_lt, dyadicToPGame_lt_iff]
        have hzm : dyadicMeasure z ≤ p := hz_meas.trans (dyadicMeasure_ofIntWithPrec_le _ p)
        obtain ⟨a, ha⟩ := dyadic_rat_mul_zpow z p hzm
        have hpos : (0 : ℚ) < (2 : ℚ) ^ (-(p : ℤ)) := zpow_pos (by norm_num) _
        have ha_gt : (n - 1) / 2 < a := by
          have hq := Dyadic.toRat_lt_toRat_iff.mpr hz_gt
          rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, ha] at hq
          exact_mod_cast lt_of_mul_lt_mul_right hq hpos.le
        have hR_le_z : dR ≤ z := by
          rw [← Dyadic.toRat_le_toRat_iff, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, ha]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast show (n + 1) / 2 ≤ a by omega) hpos.le
        have hd_lt_R : Dyadic.ofOdd n (p + 1 : ℕ) hn < dR := by
          rw [← dyadicToPGame_lt_iff.{u}, ← dyadicToPGame_ofOdd_pos_moveRight n p hn
            (default : (dyadicToPGame (Dyadic.ofOdd n (p + 1 : ℕ) hn) : PGame.{u}).RightMoves)]
          exact IsNumeric.lt_moveRight _ _
        exact hd_lt_R.trans_le hR_le_z
      · -- Step 3: every Left option `z` of `dR` satisfies `z ≤ dL < d`.
        have hR_mv := dyadicToPGame_ofOdd_pos_moveRight n p hn j
        let i' : (dyadicToPGame dR : PGame.{u}).LeftMoves :=
          cast (congrArg LeftMoves hR_mv) i
        obtain ⟨z, hz_pg, hz_lt, hz_meas⟩ := dyadicToPGame_moveLeft_eq_dyadic_measure dR i'
        rw [moveLeft_of_eq hR_mv i, hz_pg, IsNumeric.lf_iff_lt, dyadicToPGame_lt_iff]
        have hzm : dyadicMeasure z ≤ p := hz_meas.trans (dyadicMeasure_ofIntWithPrec_le _ p)
        obtain ⟨a, ha⟩ := dyadic_rat_mul_zpow z p hzm
        have hpos : (0 : ℚ) < (2 : ℚ) ^ (-(p : ℤ)) := zpow_pos (by norm_num) _
        have ha_lt : a < (n + 1) / 2 := by
          have hq := Dyadic.toRat_lt_toRat_iff.mpr hz_lt
          rw [ha, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow] at hq
          exact_mod_cast lt_of_mul_lt_mul_right hq hpos.le
        have hz_le_L : z ≤ dL := by
          rw [← Dyadic.toRat_le_toRat_iff, ha, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast show a ≤ (n - 1) / 2 by omega) hpos.le
        have hL_lt_d : dL < Dyadic.ofOdd n (p + 1 : ℕ) hn := by
          rw [← dyadicToPGame_lt_iff.{u}, ← dyadicToPGame_ofOdd_pos_moveLeft n p hn
            (default : (dyadicToPGame (Dyadic.ofOdd n (p + 1 : ℕ) hn) : PGame.{u}).LeftMoves)]
          exact IsNumeric.moveLeft_lt _ _
        exact hz_le_L.trans_lt hL_lt_d

/-! ### 2. Interval simplicity on dyadic cuts `(a, b)` -/

private theorem exists_dyadic_between {a b : Dyadic} (hab : a < b) :
    ∃ d : Dyadic, a < d ∧ d < b := by
  have ha_rat := Dyadic.toRat_lt_toRat_iff.mpr hab
  let d : Dyadic := (a + b) * (Dyadic.ofIntWithPrec 1 1)
  have hd_rat : d.toRat = (a.toRat + b.toRat) * (1 / 2 : ℚ) := by
    change ((a + b) * Dyadic.ofIntWithPrec 1 1).toRat = _
    rw [Dyadic.toRat_mul, Dyadic.toRat_add, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
    norm_num
  refine ⟨d, ?_, ?_⟩
  · rw [← Dyadic.toRat_lt_toRat_iff, hd_rat]; linarith
  · rw [← Dyadic.toRat_lt_toRat_iff, hd_rat]; linarith

private theorem exists_dyadic_lt (b : Dyadic) : ∃ d : Dyadic, d < b := by
  refine ⟨b - 1, ?_⟩
  rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_sub,
    show (1 : Dyadic) = ((1 : ℤ) : Dyadic) from rfl, Dyadic.toRat_intCast]
  norm_num

private theorem exists_dyadic_gt (a : Dyadic) : ∃ d : Dyadic, a < d := by
  refine ⟨a + 1, ?_⟩
  rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_add,
    show (1 : Dyadic) = ((1 : ℤ) : Dyadic) from rfl, Dyadic.toRat_intCast]
  norm_num

private theorem dyadic_minimal_in_set_equiv {P : Dyadic → Prop} {x : PGame.{u}} [IsNumeric x]
    (hfit_iff : ∀ d : Dyadic, (dyadicToPGame d : PGame.{u}).Fits x ↔ P d)
    (hne : ∃ d₀ : Dyadic, P d₀) :
    ∃! d : Dyadic, P d ∧
      (∀ d' : Dyadic, P d' →
        (dyadicToPGame d : PGame.{u}).birthday ≤ (dyadicToPGame d' : PGame.{u}).birthday) ∧
      x.Equiv (dyadicToPGame d) := by
  let S : Set Ordinal.{u} := {o | ∃ d : Dyadic, P d ∧ (dyadicToPGame d : PGame.{u}).birthday = o}
  obtain ⟨d₀, hd₀⟩ := hne
  have hS : S.Nonempty := ⟨(dyadicToPGame d₀ : PGame.{u}).birthday, d₀, hd₀, rfl⟩
  obtain ⟨d, hd, hdb⟩ := csInf_mem hS
  have hmin : ∀ d' : Dyadic, P d' →
      (dyadicToPGame d : PGame.{u}).birthday ≤ (dyadicToPGame d' : PGame.{u}).birthday := by
    intro d' hd'
    rw [hdb]
    exact csInf_le (OrderBot.bddBelow S) ⟨d', hd', rfl⟩
  have heq_fn : ∀ d₁ : Dyadic, P d₁ →
      (∀ d' : Dyadic, P d' →
        (dyadicToPGame d₁ : PGame.{u}).birthday ≤ (dyadicToPGame d' : PGame.{u}).birthday) →
      x.Equiv (dyadicToPGame d₁) := by
    intro d₁ hd₁ hmin₁
    refine (IsNumeric.equiv_of_fits_of_not_fits ((hfit_iff d₁).mpr hd₁) ?_ ?_).symm
    · intro i hi
      obtain ⟨d', hd', _, _⟩ := dyadicToPGame_moveLeft_eq_dyadic_measure d₁ i
      rw [hd'] at hi
      have hlt_b : (dyadicToPGame d' : PGame.{u}).birthday <
          (dyadicToPGame d₁ : PGame.{u}).birthday := by
        rw [← hd']
        exact birthday_moveLeft_lt _ i
      exact hlt_b.not_ge (hmin₁ d' ((hfit_iff d').mp hi))
    · intro j hj
      obtain ⟨d', hd', _, _⟩ := dyadicToPGame_moveRight_eq_dyadic_measure d₁ j
      rw [hd'] at hj
      have hlt_b : (dyadicToPGame d' : PGame.{u}).birthday <
          (dyadicToPGame d₁ : PGame.{u}).birthday := by
        rw [← hd']
        exact birthday_moveRight_lt _ j
      exact hlt_b.not_ge (hmin₁ d' ((hfit_iff d').mp hj))
  refine ⟨d, ⟨hd, hmin, heq_fn d hd hmin⟩, fun d' ⟨_hd', _hmin', heq'⟩ ↦ ?_⟩
  exact dyadicToPGame_equiv_iff.mp (heq'.symm.trans (heq_fn d hd hmin))

/-- **Dyadic interval simplicity**: for any dyadic rationals `a < b`, the pre-game
`{dyadicToPGame a | dyadicToPGame b}` is Conway-equivalent to `dyadicToPGame d` for the unique
dyadic rational `d ∈ (a, b)` minimizing `(dyadicToPGame d).birthday`. -/
theorem dyadicToPGame_cut_equiv (a b : Dyadic) (hab : a < b) :
    ∃! d : Dyadic, a < d ∧ d < b ∧
      (∀ d' : Dyadic, a < d' → d' < b →
        (dyadicToPGame d : PGame.{u}).birthday ≤ (dyadicToPGame d' : PGame.{u}).birthday) ∧
      (mk PUnit PUnit (fun _ ↦ dyadicToPGame a) (fun _ ↦ dyadicToPGame b) : PGame.{u}).Equiv
        (dyadicToPGame d) := by
  let x : PGame.{u} := mk PUnit PUnit (fun _ ↦ dyadicToPGame a) (fun _ ↦ dyadicToPGame b)
  have hx_num : IsNumeric x := isNumeric_mk_iff.mpr
    ⟨fun _ _ ↦ dyadicToPGame_lt_iff.mpr hab, fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩
  have hres := dyadic_minimal_in_set_equiv (P := fun d ↦ a < d ∧ d < b) (x := x)
    (fun d ↦ by
      rw [fits_mk_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨dyadicToPGame_lt_iff.mp (h1 default),
        dyadicToPGame_lt_iff.mp (h2 default)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun _ ↦ dyadicToPGame_lt_iff.mpr h1,
          fun _ ↦ dyadicToPGame_lt_iff.mpr h2⟩⟩)
    (exists_dyadic_between hab)
  rcases hres with ⟨d, ⟨⟨ha, hb⟩, hmin, heq⟩, huniq⟩
  refine ⟨d, ⟨ha, hb, fun d' ha' hb' ↦ hmin d' ⟨ha', hb'⟩, heq⟩, ?_⟩
  intro d' ⟨ha', hb', hmin', heq'⟩
  exact huniq d' ⟨⟨ha', hb'⟩, fun d'' ⟨ha'', hb''⟩ ↦ hmin' d'' ha'' hb'', heq'⟩

private theorem dyadicToPGame_leftCut_equiv (a : Dyadic) :
    ∃ d : Dyadic, a < d ∧
      (mk PUnit PEmpty (fun _ ↦ dyadicToPGame a) PEmpty.elim : PGame.{u}).Equiv
        (dyadicToPGame d) := by
  let x : PGame.{u} := mk PUnit PEmpty (fun _ ↦ dyadicToPGame a) PEmpty.elim
  have hx_num : IsNumeric x := isNumeric_mk_iff.mpr
    ⟨fun _ j ↦ j.elim, fun _ ↦ inferInstance, isEmptyElim⟩
  obtain ⟨d, ⟨ha, _, heq⟩, _⟩ := dyadic_minimal_in_set_equiv (P := fun d ↦ a < d) (x := x)
    (fun d ↦ by
      rw [fits_mk_iff]
      exact ⟨fun ⟨h1, _⟩ ↦ dyadicToPGame_lt_iff.mp (h1 default),
        fun h1 ↦ ⟨fun _ ↦ dyadicToPGame_lt_iff.mpr h1, isEmptyElim⟩⟩)
    (exists_dyadic_gt a)
  exact ⟨d, ha, heq⟩

private theorem dyadicToPGame_rightCut_equiv (b : Dyadic) :
    ∃ d : Dyadic, d < b ∧
      (mk PEmpty PUnit PEmpty.elim (fun _ ↦ dyadicToPGame b) : PGame.{u}).Equiv
        (dyadicToPGame d) := by
  let x : PGame.{u} := mk PEmpty PUnit PEmpty.elim (fun _ ↦ dyadicToPGame b)
  have hx_num : IsNumeric x := isNumeric_mk_iff.mpr
    ⟨fun i _ ↦ i.elim, isEmptyElim, fun _ ↦ inferInstance⟩
  obtain ⟨d, ⟨hb, _, heq⟩, _⟩ := dyadic_minimal_in_set_equiv (P := fun d ↦ d < b) (x := x)
    (fun d ↦ by
      rw [fits_mk_iff]
      exact ⟨fun ⟨_, h2⟩ ↦ dyadicToPGame_lt_iff.mp (h2 default),
        fun h2 ↦ ⟨isEmptyElim, fun _ ↦ dyadicToPGame_lt_iff.mpr h2⟩⟩)
    (exists_dyadic_lt b)
  exact ⟨d, hb, heq⟩

/-! ### 3. Short surreal numbers are dyadic rationals -/

/-- **Short surreals are dyadic**: every short numeric pre-game `x` is Conway-equivalent to
`dyadicToPGame d` for a unique dyadic rational `d`. -/
theorem exists_dyadic_equiv_of_isShort_isNumeric (x : PGame.{u}) [IsShort x] [IsNumeric x] :
    ∃! d : Dyadic, x.Equiv (dyadicToPGame d) := by
  -- Step 1: deduce uniqueness from order reflection and prove existence by subposition induction.
  suffices ∀ y : PGame.{u}, IsShort y → IsNumeric y → ∃ d : Dyadic, y.Equiv (dyadicToPGame d) by
    obtain ⟨d, hd⟩ := this x inferInstance inferInstance
    exact ⟨d, hd, fun d' hd' ↦ dyadicToPGame_equiv_iff.mp (hd'.symm.trans hd)⟩
  intro y
  induction y using Subsequent.induction with
  | h x ih =>
    intro hshort hnum
    have hL : ∀ i : x.LeftMoves, ∃ d : Dyadic, (x.moveLeft i).Equiv (dyadicToPGame d) :=
      fun i ↦ ih _ (Subsequent.moveLeft x i) (@IsShort.moveLeft x hshort i)
        (@IsNumeric.moveLeft x hnum i)
    have hR : ∀ j : x.RightMoves, ∃ d : Dyadic, (x.moveRight j).Equiv (dyadicToPGame d) :=
      fun j ↦ ih _ (Subsequent.moveRight x j) (@IsShort.moveRight x hshort j)
        (@IsNumeric.moveRight x hnum j)
    choose fL hfL using hL
    choose fR hfR using hR
    have hfinL : Fintype x.LeftMoves := @Fintype.ofFinite _ (@IsShort.finite_leftMoves x hshort)
    have hfinR : Fintype x.RightMoves := @Fintype.ofFinite _ (@IsShort.finite_rightMoves x hshort)
    -- Step 2: reduce `x` to a single extremal cut `{a | b}` and apply interval simplicity.
    by_cases hneL : Nonempty x.LeftMoves <;> by_cases hneR : Nonempty x.RightMoves
    · let _ := hfinL
      let _ := hfinR
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ fL Finset.univ_nonempty
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ fR Finset.univ_nonempty
      let a := fL i₀
      let b := fR j₀
      have hab : a < b := by
        rw [← dyadicToPGame_lt_iff]
        have hlt := @IsNumeric.moveLeft_lt_moveRight x hnum i₀ j₀
        exact ((hfL i₀).lt_congr (hfR j₀)).mp hlt
      obtain ⟨d, ⟨_ha, _hb, _, heq_cut⟩, _⟩ := dyadicToPGame_cut_equiv a b hab
      refine ⟨d, ?_⟩
      let cut : PGame.{u} := mk PUnit PUnit (fun _ ↦ dyadicToPGame a) (fun _ ↦ dyadicToPGame b)
      have hcut_num : IsNumeric cut := isNumeric_mk_iff.mpr
        ⟨fun _ _ ↦ dyadicToPGame_lt_iff.mpr hab, fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩
      have hx_cut : x.Equiv cut := by
        refine equiv_iff_le_and_ge.mpr
          ⟨@IsNumeric.le_iff_forall_lt _ _ hnum hcut_num |>.mpr ⟨fun i ↦ ?_, fun _ ↦ ?_⟩,
          @IsNumeric.le_iff_forall_lt _ _ hcut_num hnum |>.mpr ⟨fun _ ↦ ?_, fun j ↦ ?_⟩⟩
        · have hle : fL i ≤ a := hi₀ i (Finset.mem_univ i)
          have hlt1 : (dyadicToPGame (fL i) : PGame.{u}) < cut :=
            (dyadicToPGame_le_iff.mpr hle).trans_lt
              (@IsNumeric.moveLeft_lt cut hcut_num (PUnit.unit : cut.LeftMoves))
          exact ((hfL i).symm.lt_congr (PGame.Equiv.refl _)).mp hlt1
        · exact ((PGame.Equiv.refl _).lt_congr (hfR j₀)).mp (@IsNumeric.lt_moveRight x hnum j₀)
        · exact ((hfL i₀).lt_congr (PGame.Equiv.refl _)).mp (@IsNumeric.moveLeft_lt x hnum i₀)
        · have hle : b ≤ fR j := hj₀ j (Finset.mem_univ j)
          have hlt1 : cut < (dyadicToPGame (fR j) : PGame.{u}) :=
            (@IsNumeric.lt_moveRight cut hcut_num (PUnit.unit : cut.RightMoves)).trans_le
              (dyadicToPGame_le_iff.mpr hle)
          exact ((PGame.Equiv.refl _).lt_congr (hfR j).symm).mp hlt1
      exact hx_cut.trans heq_cut
    · let _ := hfinL
      rw [not_nonempty_iff] at hneR
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ fL Finset.univ_nonempty
      let a := fL i₀
      obtain ⟨d, _, heq_cut⟩ := dyadicToPGame_leftCut_equiv a
      refine ⟨d, ?_⟩
      let cut : PGame.{u} := mk PUnit PEmpty (fun _ ↦ dyadicToPGame a) PEmpty.elim
      have hcut_num : IsNumeric cut := isNumeric_mk_iff.mpr
        ⟨fun _ j ↦ j.elim, fun _ ↦ inferInstance, isEmptyElim⟩
      have hx_cut : x.Equiv cut := by
        refine equiv_iff_le_and_ge.mpr
          ⟨@IsNumeric.le_iff_forall_lt _ _ hnum hcut_num |>.mpr
            ⟨fun i ↦ ?_, fun j ↦ j.elim⟩,
          @IsNumeric.le_iff_forall_lt _ _ hcut_num hnum |>.mpr
            ⟨fun _ ↦ ?_, fun j ↦ (hneR.false j).elim⟩⟩
        · have hle : fL i ≤ a := hi₀ i (Finset.mem_univ i)
          have hlt1 : (dyadicToPGame (fL i) : PGame.{u}) < cut :=
            (dyadicToPGame_le_iff.mpr hle).trans_lt
              (@IsNumeric.moveLeft_lt cut hcut_num (PUnit.unit : cut.LeftMoves))
          exact ((hfL i).symm.lt_congr (PGame.Equiv.refl _)).mp hlt1
        · exact ((hfL i₀).lt_congr (PGame.Equiv.refl _)).mp (@IsNumeric.moveLeft_lt x hnum i₀)
      exact hx_cut.trans heq_cut
    · let _ := hfinR
      rw [not_nonempty_iff] at hneL
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ fR Finset.univ_nonempty
      let b := fR j₀
      obtain ⟨d, _, heq_cut⟩ := dyadicToPGame_rightCut_equiv b
      refine ⟨d, ?_⟩
      let cut : PGame.{u} := mk PEmpty PUnit PEmpty.elim (fun _ ↦ dyadicToPGame b)
      have hcut_num : IsNumeric cut := isNumeric_mk_iff.mpr
        ⟨fun i _ ↦ i.elim, isEmptyElim, fun _ ↦ inferInstance⟩
      have hx_cut : x.Equiv cut := by
        refine equiv_iff_le_and_ge.mpr
          ⟨@IsNumeric.le_iff_forall_lt _ _ hnum hcut_num |>.mpr
            ⟨fun i ↦ (hneL.false i).elim, fun _ ↦ ?_⟩,
          @IsNumeric.le_iff_forall_lt _ _ hcut_num hnum |>.mpr
            ⟨fun i ↦ i.elim, fun j ↦ ?_⟩⟩
        · exact ((PGame.Equiv.refl _).lt_congr (hfR j₀)).mp (@IsNumeric.lt_moveRight x hnum j₀)
        · have hle : b ≤ fR j := hj₀ j (Finset.mem_univ j)
          have hlt1 : cut < (dyadicToPGame (fR j) : PGame.{u}) :=
            (@IsNumeric.lt_moveRight cut hcut_num (PUnit.unit : cut.RightMoves)).trans_le
              (dyadicToPGame_le_iff.mpr hle)
          exact ((PGame.Equiv.refl _).lt_congr (hfR j).symm).mp hlt1
      exact hx_cut.trans heq_cut
    · rw [not_nonempty_iff] at hneL hneR
      refine ⟨0, ?_⟩
      rw [dyadicToPGame_zero]
      exact equiv_iff_le_and_ge.mpr
        ⟨@IsNumeric.le_iff_forall_lt _ _ hnum instIsNumericZero |>.mpr
          ⟨fun i ↦ (hneL.false i).elim, isEmptyElim⟩,
        @IsNumeric.le_iff_forall_lt _ _ instIsNumericZero hnum |>.mpr
          ⟨isEmptyElim, fun j ↦ (hneR.false j).elim⟩⟩

end PaperLib.SetTheory.PGame

end PGameSection

section SurrealSection

open _root_.SetTheory
open _root_.SetTheory.Surreal

namespace PaperLib.SetTheory.Surreal

/-- A surreal number `s : Surreal.{u}` is *short* if it admits a short numeric pre-game
representative (`PGame.IsShort x`). -/
@[expose]
def IsShort (s : Surreal.{u}) : Prop :=
  ∃ x : PGame.{u}, ∃ _ : PGame.IsNumeric x, PGame.IsShort x ∧ mk x = s

/-- Definitional unfolding of `Surreal.IsShort`. -/
theorem isShort_def (s : Surreal.{u}) :
    IsShort s = ∃ x : PGame.{u}, ∃ _ : PGame.IsNumeric x, PGame.IsShort x ∧ mk x = s := rfl

/-- Characterization of `Surreal.IsShort` as admitting a short numeric pre-game representative. -/
theorem isShort_iff (s : Surreal.{u}) :
    IsShort s ↔ ∃ x : PGame.{u}, ∃ _ : PGame.IsNumeric x, PGame.IsShort x ∧ mk x = s := Iff.rfl

/-- If `x` is both short and numeric, then `Surreal.mk x` is a short surreal number. -/
theorem isShort_mk (x : PGame.{u}) [PGame.IsNumeric x] [PGame.IsShort x] :
    IsShort (mk x) :=
  ⟨x, inferInstance, inferInstance, rfl⟩

/-- `0` is a short surreal number. -/
@[simp]
theorem isShort_zero : IsShort (0 : Surreal.{u}) :=
  ⟨0, inferInstance, inferInstance, rfl⟩

/-- `1` is a short surreal number. -/
@[simp]
theorem isShort_one : IsShort (1 : Surreal.{u}) :=
  ⟨1, inferInstance, inferInstance, rfl⟩

/-- Canonical additive group homomorphism `Surreal.ofDyadic : Dyadic →+ Surreal.{u}` sending a
dyadic rational `d` to `Surreal.mk (PGame.dyadicToPGame d)`. -/
@[expose]
def ofDyadic : Dyadic →+ Surreal.{u} where
  toFun d := mk (PGame.dyadicToPGame d)
  map_zero' := by
    rw [← mk_zero, mk_eq_mk, PGame.dyadicToPGame_zero]
  map_add' d₁ d₂ := by
    rw [← mk_add, mk_eq_mk]
    exact PGame.dyadicToPGame_add_equiv d₁ d₂

/-- Definitional unfolding of `Surreal.ofDyadic`. -/
theorem ofDyadic_def (d : Dyadic) : ofDyadic d = mk (PGame.dyadicToPGame d) := rfl

/-- Every image `ofDyadic d` of a dyadic rational is a short surreal number. -/
@[simp]
theorem isShort_ofDyadic (d : Dyadic) : IsShort (ofDyadic d : Surreal.{u}) :=
  isShort_mk (PGame.dyadicToPGame d)

/-- `Surreal.mk (PGame.dyadicToPGame d)` simplifies to `Surreal.ofDyadic d`. -/
@[simp, grind =]
theorem mk_dyadicToPGame (d : Dyadic) : mk (PGame.dyadicToPGame d : PGame.{u}) = ofDyadic d := rfl

/-- `Surreal.ofDyadic` preserves and reflects `≤`. -/
@[simp, grind =]
theorem ofDyadic_le_iff {d₁ d₂ : Dyadic} :
    (ofDyadic d₁ : Surreal.{u}) ≤ ofDyadic d₂ ↔ d₁ ≤ d₂ := by
  rw [ofDyadic_def, ofDyadic_def, mk_le_mk, PGame.dyadicToPGame_le_iff]

/-- `Surreal.ofDyadic` preserves and reflects `<`. -/
@[simp, grind =]
theorem ofDyadic_lt_iff {d₁ d₂ : Dyadic} :
    (ofDyadic d₁ : Surreal.{u}) < ofDyadic d₂ ↔ d₁ < d₂ := by
  rw [ofDyadic_def, ofDyadic_def, mk_lt_mk, PGame.dyadicToPGame_lt_iff]

/-- `Surreal.ofDyadic` is injective. -/
theorem ofDyadic_injective : Function.Injective (ofDyadic : Dyadic → Surreal.{u}) :=
  fun _ _ h ↦ le_antisymm (ofDyadic_le_iff.mp h.le) (ofDyadic_le_iff.mp h.ge)

/-- Injectivity equivalence for `Surreal.ofDyadic`. -/
@[simp, grind =]
theorem ofDyadic_inj {d₁ d₂ : Dyadic} : (ofDyadic d₁ : Surreal.{u}) = ofDyadic d₂ ↔ d₁ = d₂ :=
  ofDyadic_injective.eq_iff

/-- Bundled order embedding `Dyadic ↪o Surreal.{u}` underlying `Surreal.ofDyadic`. -/
@[expose, simps]
def ofDyadicOrderEmbedding : Dyadic ↪o Surreal.{u} where
  toFun := ofDyadic
  inj' := ofDyadic_injective
  map_rel_iff' := ofDyadic_le_iff

/-- `Surreal.ofDyadic` maps `1 / 2` (`Dyadic.ofIntWithPrec 1 1`) to `Surreal.half`. -/
@[simp, grind =]
theorem ofDyadic_half :
    (ofDyadic (Dyadic.ofIntWithPrec 1 1) : Surreal.{u}) = half := by
  rw [ofDyadic_def, half_def, mk_eq_mk]
  have hhalf_eq : Dyadic.ofIntWithPrec 1 1 = Dyadic.ofOdd 1 (0 + 1 : ℕ) (by decide) := by
    rw [← Dyadic.toRat_inj, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
      Dyadic.toRat_ofOdd_eq_mul_two_pow]
    simp
  rw [hhalf_eq, PGame.dyadicToPGame_ofOdd_pos 1 0 (by decide)]
  simp only [show ((1 - 1 : ℤ) / 2) = 0 by decide, show ((1 + 1 : ℤ) / 2) = 1 by decide]
  have hL : Dyadic.ofIntWithPrec 0 (0 : ℕ) = 0 := by
    rw [← Dyadic.toRat_inj, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_zero]
    simp
  have hR : Dyadic.ofIntWithPrec 1 (0 : ℕ) = 1 := by
    rw [← Dyadic.toRat_inj, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
      show (1 : Dyadic) = ((1 : ℤ) : Dyadic) from rfl, Dyadic.toRat_intCast]
    simp
  rw [hL, hR, PGame.dyadicToPGame_zero, PGame.dyadicToPGame_one]
  exact PGame.Equiv.refl _

/-- **Short surreals are precisely the image of `Dyadic`**: a surreal number `s : Surreal.{u}`
lies in `Set.range Surreal.ofDyadic` if and only if `IsShort s`. -/
theorem mem_range_ofDyadic_iff_isShort (s : Surreal.{u}) :
    s ∈ Set.range (ofDyadic : Dyadic → Surreal.{u}) ↔ IsShort s := by
  constructor
  · rintro ⟨d, rfl⟩
    exact isShort_ofDyadic d
  · rintro ⟨x, hx_num, hx_short, rfl⟩
    obtain ⟨d, hd, _⟩ :=
      @PaperLib.SetTheory.PGame.exists_dyadic_equiv_of_isShort_isNumeric x hx_short hx_num
    refine ⟨d, ?_⟩
    rw [ofDyadic_def, mk_eq_mk]
    exact hd.symm

end PaperLib.SetTheory.Surreal

end SurrealSection
