/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.BadlyApproximable

import PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Semiconvergents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Ostrowski Numeration and Convergent Signed Errors

This module develops the signed convergent error sequence
`PaperLib.Real.convErr α k = q_k α - p_k` and the classical Ostrowski numeration system for
irrational real numbers `α`, built on top of `Real.convergent`, `Real.partialQuotient`,
`Real.distInt`, and the three-term convergent recurrences in
`PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Semiconvergents`. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`namespace PaperLib.Real`.

## Main definitions

* `PaperLib.Real.convErr`: the signed homogeneous convergent error `q_k α - p_k`.
* `PaperLib.Real.IsOstrowskiDigits`: admissibility predicate for an Ostrowski digit sequence
  supported on `{0, ..., N}`.
* `PaperLib.Real.ostrowskiEval`: evaluation `∑ k ≤ N, b k * q_k` of a digit sequence.
* `PaperLib.Real.ostrowskiDigit`: canonical greedy Ostrowski digit function.

## Main results

* `PaperLib.Real.convErr_add_two`, `PaperLib.Real.neg_one_pow_mul_convErr_eq_abs`,
  `PaperLib.Real.abs_convErr_recurrence`, `PaperLib.Real.abs_convErr_eq_distInt`,
  `PaperLib.Real.sum_partialQuotient_mul_abs_convErr`,
  `PaperLib.Real.hasSum_partialQuotient_mul_abs_convErr`: alternating sign, recurrence,
  identification with nearest-integer distance `Real.distInt`, and telescoping series identity for
  convergent errors.
* `PaperLib.Real.ostrowskiEval_lt_den_convergent_succ`,
  `PaperLib.Real.isOstrowskiDigits_ostrowskiDigit`, `PaperLib.Real.ostrowskiEval_ostrowskiDigit`,
  `PaperLib.Real.ostrowskiDigit_unique`, `PaperLib.Real.ostrowskiDigit_add_disjoint`,
  `PaperLib.Real.ostrowski_sum_convErr`: greedy range bounds, existence, uniqueness,
  disjoint-support additivity, and signed-error expansion of Ostrowski representations.

## References

* A. Ostrowski, *Bemerkungen zur Theorie der Diophantischen Approximationen*, Abh. Math. Semin.
  Univ. Hambg. **1** (1922), 77–98, `doi:10.1007/bf02940581`.
* V. Berthé, *Autour du système de numération d'Ostrowski*, Bull. Belg. Math. Soc. Simon Stevin
  **8** (2001), 209–239, `doi:10.36045/bbms/1102714170`.
* N. Pytheas Fogg, V. Berthé, S. Ferenczi, C. Mauduit, and A. Siegel, *Substitutions in Dynamics,
  Arithmetics and Combinatorics*, Lecture Notes in Math. **1794**, Springer, 2002,
  `doi:10.1007/b13861`.
* A. M. Rockett and P. Szüsz, *Continued Fractions*, World Scientific, 1992,
  `ISBN 978-981-02-1047-2`.
* C. D. Olds, *Continued Fractions*, Mathematical Association of America, 1963,
  `doi:10.5948/upo9780883859261`, `ISBN 978-0-88385-926-1`.
* G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman, *An Introduction to the Theory
  of Numbers*, 6th ed., Oxford University Press, 2008, `doi:10.1093/oso/9780199219858.001.0001`.

## Tags

Ostrowski numeration, continued fractions, convergent errors, Diophantine approximation
-/

public section

open Filter GenContFract
open GenContFract (of)

namespace PaperLib.Real

/-! ### Base convergent formulas and signed convergent errors -/

/-- The signed homogeneous approximation error `δ_k(α) = q_k(α) α - p_k(α)` of the `k`-th
convergent `p_k / q_k` to `α : ℝ`. -/
noncomputable def convErr (α : ℝ) (k : ℕ) : ℝ :=
  ((α.convergent k).den : ℝ) * α - ((α.convergent k).num : ℝ)

/-- Definitional formula for `PaperLib.Real.convErr`. -/
theorem convErr_def (α : ℝ) (k : ℕ) :
    convErr α k = ((α.convergent k).den : ℝ) * α - ((α.convergent k).num : ℝ) := by
  rfl

/-- The `0`-th convergent denominator is `q_0(α) = 1`. -/
theorem den_convergent_zero (α : ℝ) : (α.convergent 0).den = 1 := by
  rw [_root_.Real.convergent_zero]
  exact Rat.den_intCast ⌊α⌋

/-- The `0`-th convergent numerator is `p_0(α) = ⌊α⌋`. -/
theorem num_convergent_zero (α : ℝ) : (α.convergent 0).num = ⌊α⌋ := by
  rw [_root_.Real.convergent_zero]
  exact Rat.num_intCast ⌊α⌋

/-- For an irrational number `α`, the `1`-st convergent denominator equals `α.partialQuotient 0`
(the first positive partial quotient `a_1(α)`). -/
theorem den_convergent_one {α : ℝ} (hα : Irrational α) :
    (α.convergent 1).den = α.partialQuotient 0 := by
  have ht : ¬(of α).TerminatedAt 0 := hα.not_of_terminatedAt 0
  obtain ⟨gp, hs⟩ := Option.ne_none_iff_exists'.mp ht
  have hb := partDen_eq_s_b hs
  have hcast := _root_.Real.cast_partialQuotient_of_not_terminatedAt ht
  rw [hb, Option.getD_some] at hcast
  have hden := _root_.Real.den_convergent α 1
  have hfirst := GenContFract.first_den_eq hs
  rw [hfirst, ← hcast] at hden
  exact_mod_cast hden

/-- For an irrational number `α`, the `1`-st convergent numerator equals
`⌊α⌋ * α.partialQuotient 0 + 1`. -/
theorem num_convergent_one {α : ℝ} (hα : Irrational α) :
    (α.convergent 1).num = ⌊α⌋ * (α.partialQuotient 0 : ℤ) + 1 := by
  have hdet := _root_.Real.num_convergent_mul_den_sub (hα.not_of_terminatedAt 0)
  rw [num_convergent_zero, den_convergent_zero, den_convergent_one hα] at hdet
  have h1 : ((-1 : ℤ) ^ (0 + 1)) = -1 := by norm_num
  rw [h1] at hdet
  push_cast at hdet
  linarith

private lemma fract_ne_half {α : ℝ} (hα : Irrational α) : Int.fract α ≠ 1 / 2 := by
  intro heq
  have hα_eq : α = (⌊α⌋ : ℝ) + 1 / 2 := by linarith [Int.floor_add_fract α]
  exact hα ⟨(⌊α⌋ : ℚ) + 1 / 2, by push_cast; linarith⟩

/-- For an irrational number `α`, `1 < q_1(α)` holds if and only if `Int.fract α < 1 / 2`. -/
theorem one_lt_den_convergent_one_iff {α : ℝ} (hα : Irrational α) :
    1 < (α.convergent 1).den ↔ Int.fract α < 1 / 2 := by
  have hq1 : (α.convergent 1).den = α.partialQuotient 0 := den_convergent_one hα
  have hfr_pos : 0 < Int.fract α := by
    refine lt_of_le_of_ne (Int.fract_nonneg α) fun h ↦ ?_
    obtain ⟨m, hm⟩ := Int.fract_eq_zero_iff.mp h.symm
    exact hα ⟨m, by exact_mod_cast hm⟩
  have ht0 := hα.not_of_terminatedAt 0
  have hs0 : (of α).s.get? 0 = some ⟨1, (⌊(Int.fract α)⁻¹⌋ : ℝ)⟩ :=
    GenContFract.of_s_head hfr_pos.ne'
  have hcast := _root_.Real.cast_partialQuotient_of_not_terminatedAt ht0
  rw [partDen_eq_s_b hs0, Option.getD_some] at hcast
  dsimp only at hcast
  have hfl : (α.partialQuotient 0 : ℤ) = ⌊(Int.fract α)⁻¹⌋ := by exact_mod_cast hcast
  rw [hq1]
  constructor
  · intro h
    have h2 : (2 : ℤ) ≤ ⌊(Int.fract α)⁻¹⌋ := by omega
    have h2' : (2 : ℝ) ≤ (Int.fract α)⁻¹ := by exact_mod_cast (Int.le_floor.mp h2)
    have hmul : (2 : ℝ) * Int.fract α ≤ 1 := by
      have hle := mul_le_mul_of_nonneg_right h2' hfr_pos.le
      rwa [inv_mul_cancel₀ hfr_pos.ne'] at hle
    exact lt_of_le_of_ne (by linarith) (fract_ne_half hα)
  · intro h
    have h2 : (2 : ℝ) < (Int.fract α)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num : (0 : ℝ) < 2) hfr_pos]
      simpa only [one_div] using h
    have h2' : (2 : ℤ) ≤ ⌊(Int.fract α)⁻¹⌋ := Int.le_floor.mpr (by exact_mod_cast h2.le)
    omega

/-- For an irrational number `α`, `q_1(α) = 1` holds if and only if `1 / 2 < Int.fract α`. -/
theorem den_convergent_one_eq_one_iff {α : ℝ} (hα : Irrational α) :
    (α.convergent 1).den = 1 ↔ 1 / 2 < Int.fract α := by
  have hge : 1 ≤ (α.convergent 1).den := (α.convergent 1).pos
  have hiff := one_lt_den_convergent_one_iff hα
  constructor
  · intro h
    have hnot : ¬Int.fract α < 1 / 2 := fun hlt ↦ by linarith [hiff.mpr hlt]
    exact lt_of_le_of_ne (not_lt.mp hnot) (fract_ne_half hα).symm
  · intro h
    have hnot : ¬1 < (α.convergent 1).den := fun hlt ↦ by linarith [hiff.mp hlt]
    omega

/-- Base signed error `δ_0(α) = Int.fract α`. -/
theorem convErr_zero (α : ℝ) : convErr α 0 = Int.fract α := by
  rw [convErr_def, den_convergent_zero, num_convergent_zero, Nat.cast_one, one_mul, Int.fract]

/-- First signed error `δ_1(α) = a_1(α) Int.fract α - 1` for irrational `α`. -/
theorem convErr_one {α : ℝ} (hα : Irrational α) :
    convErr α 1 = (α.partialQuotient 0 : ℝ) * Int.fract α - 1 := by
  rw [convErr_def, den_convergent_one hα, num_convergent_one hα]
  push_cast
  rw [Int.fract]
  ring

/-- Three-term recurrence `δ_{k+2}(α) = a_{k+2}(α) δ_{k+1}(α) + δ_k(α)` for signed convergent
errors of an irrational real number. -/
theorem convErr_add_two {α : ℝ} (hα : Irrational α) (k : ℕ) :
    convErr α (k + 2) =
      (α.partialQuotient (k + 1) : ℝ) * convErr α (k + 1) + convErr α k := by
  have ht := hα.not_of_terminatedAt (k + 1)
  rw [convErr_def, convErr_def, convErr_def,
    _root_.Real.den_convergent_add_two ht, _root_.Real.num_convergent_add_two ht]
  push_cast
  ring

/-- Alternating-sign identity `(-1)^k δ_k(α) = |δ_k(α)|` for irrational `α`. -/
theorem neg_one_pow_mul_convErr_eq_abs {α : ℝ} (hα : Irrational α) (k : ℕ) :
    (-1 : ℝ) ^ k * convErr α k = |convErr α k| := by
  -- Step 1: Derive `q_{k+1} ((-1)^k δ_k) + q_k ((-1)^{k+1} δ_{k+1}) = 1` from the determinant.
  have ht := hα.not_of_terminatedAt k
  have hdet : ((α.convergent k).num : ℝ) * (α.convergent (k + 1)).den -
      (α.convergent k).den * (α.convergent (k + 1)).num = (-1 : ℝ) ^ (k + 1) := by
    exact_mod_cast _root_.Real.num_convergent_mul_den_sub ht
  have hlin : ((α.convergent (k + 1)).den : ℝ) * ((-1 : ℝ) ^ k * convErr α k) +
      ((α.convergent k).den : ℝ) * ((-1 : ℝ) ^ (k + 1) * convErr α (k + 1)) = 1 := by
    have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [convErr_def, convErr_def, pow_succ]
    calc ((α.convergent (k + 1)).den : ℝ) *
          ((-1 : ℝ) ^ k * (((α.convergent k).den : ℝ) * α - (α.convergent k).num)) +
          ((α.convergent k).den : ℝ) *
            ((-1 : ℝ) ^ k * -1 *
              (((α.convergent (k + 1)).den : ℝ) * α - (α.convergent (k + 1)).num))
        = -((-1 : ℝ) ^ k * (((α.convergent k).num : ℝ) * (α.convergent (k + 1)).den -
            (α.convergent k).den * (α.convergent (k + 1)).num)) := by ring
      _ = -((-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 1)) := by rw [hdet]
      _ = (-1 : ℝ) ^ k * (-1 : ℝ) ^ k := by rw [pow_succ]; ring
      _ = 1 := hsq
  -- Step 2: Compare with `q_{k+1} |δ_k| + q_k |δ_{k+1}| = 1` to force equality.
  have habs : ((α.convergent (k + 1)).den : ℝ) * |convErr α k| +
      ((α.convergent k).den : ℝ) * |convErr α (k + 1)| = 1 :=
    _root_.Real.den_convergent_mul_abs_err_add_eq_one ht
  have hle0 : (-1 : ℝ) ^ k * convErr α k ≤ |convErr α k| := by
    have hself := le_abs_self ((-1 : ℝ) ^ k * convErr α k)
    rwa [abs_mul, abs_neg_one_pow, one_mul] at hself
  have hle1 : (-1 : ℝ) ^ (k + 1) * convErr α (k + 1) ≤ |convErr α (k + 1)| := by
    have hself := le_abs_self ((-1 : ℝ) ^ (k + 1) * convErr α (k + 1))
    rwa [abs_mul, abs_neg_one_pow, one_mul] at hself
  have hq0 : (0 : ℝ) < (α.convergent k).den := by exact_mod_cast (α.convergent k).pos
  have hq1 : (0 : ℝ) < (α.convergent (k + 1)).den := by exact_mod_cast (α.convergent (k + 1)).pos
  nlinarith [hq0, hq1]

/-- Signed-form expression `δ_k(α) = (-1)^k |δ_k(α)|` for irrational `α`. -/
theorem convErr_eq_neg_one_pow_mul_abs {α : ℝ} (hα : Irrational α) (k : ℕ) :
    convErr α k = (-1 : ℝ) ^ k * |convErr α k| := by
  have h := neg_one_pow_mul_convErr_eq_abs hα k
  calc convErr α k = (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * convErr α k) := by
        rw [← mul_assoc, ← mul_pow]; norm_num
    _ = (-1 : ℝ) ^ k * |convErr α k| := by rw [h]

/-- For irrational `α`, every convergent error is strictly nonzero: `0 < |δ_k(α)|`. -/
theorem abs_convErr_pos {α : ℝ} (hα : Irrational α) (k : ℕ) : 0 < |convErr α k| := by
  refine abs_pos.mpr fun h ↦ ?_
  rw [convErr_def, sub_eq_zero] at h
  have hq : ((α.convergent k).den : ℝ) ≠ 0 := by exact_mod_cast (α.convergent k).den_nz
  exact hα ⟨(α.convergent k).num / (α.convergent k).den, by
    push_cast
    exact (div_eq_iff hq).mpr (by linarith)⟩

/-- For irrational `α`, every convergent error is nonzero: `δ_k(α) ≠ 0`. -/
theorem convErr_ne_zero {α : ℝ} (hα : Irrational α) (k : ℕ) : convErr α k ≠ 0 :=
  abs_pos.mp (abs_convErr_pos hα k)

/-- For irrational `α`, `k ↦ |δ_k(α)|` is strictly decreasing. -/
theorem abs_convErr_strictAnti {α : ℝ} (hα : Irrational α) :
    StrictAnti (fun k ↦ |convErr α k|) :=
  strictAnti_nat_of_succ_lt fun k ↦
    _root_.Real.abs_den_convergent_succ_mul_sub_num_lt (hα.not_of_terminatedAt k)

/-- Strict upper bound `|δ_k(α)| < 1 / q_{k+1}(α)` for irrational `α`. -/
theorem abs_convErr_lt_inv_den {α : ℝ} (hα : Irrational α) (k : ℕ) :
    |convErr α k| < 1 / ((α.convergent (k + 1)).den : ℝ) := by
  have hid : ((α.convergent (k + 1)).den : ℝ) * |convErr α k| +
      ((α.convergent k).den : ℝ) * |convErr α (k + 1)| = 1 :=
    _root_.Real.den_convergent_mul_abs_err_add_eq_one (hα.not_of_terminatedAt k)
  have hq0 : (0 : ℝ) < (α.convergent k).den := by exact_mod_cast (α.convergent k).pos
  have hq1 : (0 : ℝ) < (α.convergent (k + 1)).den := by exact_mod_cast (α.convergent (k + 1)).pos
  have hpos := abs_convErr_pos hα (k + 1)
  rw [lt_div_iff₀ hq1]
  nlinarith

/-- For irrational `α`, `|δ_k(α)| < 1 / 2` whenever `1 ≤ k` or `Int.fract α < 1 / 2`. -/
theorem abs_convErr_lt_half {α : ℝ} (hα : Irrational α) {k : ℕ}
    (hk : 1 ≤ k ∨ Int.fract α < 1 / 2) :
    |convErr α k| < 1 / 2 := by
  rcases k with _ | k
  · rcases hk with h1 | hfr
    · omega
    · rw [convErr_zero, abs_of_nonneg (Int.fract_nonneg α)]
      exact hfr
  · have hfib := _root_.Real.fib_succ_le_den_convergent hα (k + 2)
    have hmono : Nat.fib 3 ≤ Nat.fib (k + 2 + 1) := Nat.fib_mono (by omega)
    have hfib3 : Nat.fib 3 = 2 := by decide
    have hq2 : 2 ≤ (α.convergent (k + 2)).den := by omega
    have hlt := abs_convErr_lt_inv_den hα (k + 1)
    have hq2R : (2 : ℝ) ≤ (α.convergent (k + 2)).den := by exact_mod_cast hq2
    have hinv : 1 / ((α.convergent (k + 2)).den : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hq2R
    linarith

/-- Whenever `1 ≤ k` or `Int.fract α < 1 / 2`, the convergent error magnitude `|δ_k(α)|` equals
the nearest-integer distance `Real.distInt (q_k(α) α)`. -/
theorem abs_convErr_eq_distInt {α : ℝ} (hα : Irrational α) {k : ℕ}
    (hk : 1 ≤ k ∨ Int.fract α < 1 / 2) :
    |convErr α k| = _root_.Real.distInt (((α.convergent k).den : ℝ) * α) := by
  have hlt := abs_convErr_lt_half hα hk
  have hle : _root_.Real.distInt (((α.convergent k).den : ℝ) * α) ≤ |convErr α k| :=
    _root_.Real.distInt_le_abs_sub_int _ (α.convergent k).num
  refine le_antisymm ?_ hle
  obtain ⟨m, hm⟩ := _root_.Real.exists_int_distInt_eq (((α.convergent k).den : ℝ) * α)
  by_cases heq : m = (α.convergent k).num
  · rw [hm, heq, convErr_def]
  · have hdiff : (1 : ℝ) ≤ |((m - (α.convergent k).num : ℤ) : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |m - (α.convergent k).num| := Int.one_le_abs (sub_ne_zero.mpr heq)
      exact_mod_cast h1
    have htri : |((m - (α.convergent k).num : ℤ) : ℝ)| ≤
        |((α.convergent k).den : ℝ) * α - m| + |convErr α k| := by
      have hsub : ((m - (α.convergent k).num : ℤ) : ℝ) =
          (((α.convergent k).den : ℝ) * α - (α.convergent k).num) -
            (((α.convergent k).den : ℝ) * α - m) := by push_cast; ring
      rw [hsub]
      calc |(((α.convergent k).den : ℝ) * α - (α.convergent k).num) -
              (((α.convergent k).den : ℝ) * α - m)|
          ≤ |((α.convergent k).den : ℝ) * α - (α.convergent k).num| +
              |((α.convergent k).den : ℝ) * α - m| := abs_sub _ _
        _ = |((α.convergent k).den : ℝ) * α - m| + |convErr α k| := by rw [convErr_def, add_comm]
    linarith

/-- Positive-term recurrence `|δ_k(α)| = a_{k+2}(α) |δ_{k+1}(α)| + |δ_{k+2}(α)|` for irrational
`α` and all `k : ℕ`. -/
theorem abs_convErr_recurrence {α : ℝ} (hα : Irrational α) (k : ℕ) :
    |convErr α k| =
      (α.partialQuotient (k + 1) : ℝ) * |convErr α (k + 1)| + |convErr α (k + 2)| := by
  have h := congr_arg (fun x ↦ (-1 : ℝ) ^ k * x) (convErr_add_two hα k)
  have h0 := neg_one_pow_mul_convErr_eq_abs hα k
  have h1 := neg_one_pow_mul_convErr_eq_abs hα (k + 1)
  have h2 := neg_one_pow_mul_convErr_eq_abs hα (k + 2)
  rw [pow_succ, pow_succ] at h2
  rw [pow_succ] at h1
  have h2' : (-1 : ℝ) ^ k * convErr α (k + 2) = |convErr α (k + 2)| := by linarith
  have h1' : (-1 : ℝ) ^ k * convErr α (k + 1) = -|convErr α (k + 1)| := by linarith
  nlinarith [h, h0, h1', h2']

/-- Base positive-term recurrence `1 = a_1(α) |δ_0(α)| + |δ_1(α)|` for irrational `α`. -/
theorem abs_convErr_zero_recurrence {α : ℝ} (hα : Irrational α) :
    1 = (α.partialQuotient 0 : ℝ) * |convErr α 0| + |convErr α 1| := by
  have h0 : |convErr α 0| = Int.fract α := by
    rw [convErr_zero, abs_of_nonneg (Int.fract_nonneg α)]
  have h1 := neg_one_pow_mul_convErr_eq_abs hα 1
  rw [pow_one, convErr_one hα] at h1
  rw [h0, convErr_one hα]
  linarith

/-- Finite telescoping identity for convergent errors:
`∑_{t < T} a_{L+2t+2} |δ_{L+2t+1}| = |δ_L| - |δ_{L+2T}|`. -/
theorem sum_partialQuotient_mul_abs_convErr {α : ℝ} (hα : Irrational α) (L T : ℕ) :
    ∑ t ∈ Finset.range T,
      (α.partialQuotient (L + 2 * t + 1) : ℝ) * |convErr α (L + 2 * t + 1)| =
      |convErr α L| - |convErr α (L + 2 * T)| := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih]
    have hrec := abs_convErr_recurrence hα (L + 2 * T)
    have hidx2 : L + 2 * (T + 1) = L + 2 * T + 2 := by omega
    rw [hidx2]
    linarith

/-- For irrational `α`, `|δ_k(α)| → 0` as `k → ∞`. -/
theorem tendsto_abs_convErr {α : ℝ} (hα : Irrational α) :
    Tendsto (fun k ↦ |convErr α k|) atTop (nhds 0) := by
  refine squeeze_zero (fun k ↦ abs_nonneg _) (fun k ↦ (abs_convErr_lt_inv_den hα k).le) ?_
  have hden : Tendsto (fun k ↦ ((α.convergent (k + 1)).den : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      ((_root_.Real.tendsto_den_convergent hα).comp (tendsto_add_atTop_nat 1))
  have hinv : Tendsto (fun k ↦ (((α.convergent (k + 1)).den : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hden
  simpa only [one_div] using hinv

/-- Infinite telescoping series identity
`∑_{t=0}^∞ a_{L+2t+2} |δ_{L+2t+1}| = |δ_L|` for irrational `α`. -/
theorem hasSum_partialQuotient_mul_abs_convErr {α : ℝ} (hα : Irrational α) (L : ℕ) :
    HasSum (fun t ↦ (α.partialQuotient (L + 2 * t + 1) : ℝ) * |convErr α (L + 2 * t + 1)|)
      |convErr α L| := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun t ↦ by positivity)]
  have hEq : (fun T ↦ ∑ t ∈ Finset.range T,
      (α.partialQuotient (L + 2 * t + 1) : ℝ) * |convErr α (L + 2 * t + 1)|) =
      fun T ↦ |convErr α L| - |convErr α (L + 2 * T)| := by
    ext T
    exact sum_partialQuotient_mul_abs_convErr hα L T
  rw [hEq]
  have htail : Tendsto (fun T ↦ |convErr α (L + 2 * T)|) atTop (nhds 0) := by
    refine (tendsto_abs_convErr hα).comp ?_
    exact tendsto_atTop_mono (fun T ↦ by omega : ∀ T, T ≤ L + 2 * T) tendsto_id
  simpa only [sub_zero] using tendsto_const_nhds.sub htail

/-! ### Ostrowski numeration system -/

/-- Admissibility predicate for an Ostrowski digit sequence `b : ℕ → ℕ` supported on `{0, …, N}`
with respect to `α : ℝ`:
`b 0 < a_1`, `b k ≤ a_{k+1}` for `k ≥ 1`, `b k = a_{k+1} → b (k - 1) = 0` for `k ≥ 1`, and
`b k = 0` for `k > N`. Here `α.partialQuotient k = a_{k+1}`. -/
def IsOstrowskiDigits (α : ℝ) (b : ℕ → ℕ) (N : ℕ) : Prop :=
  b 0 < α.partialQuotient 0 ∧
  (∀ k, 1 ≤ k → b k ≤ α.partialQuotient k) ∧
  (∀ k, 1 ≤ k → b k = α.partialQuotient k → b (k - 1) = 0) ∧
  (∀ k, N < k → b k = 0)

/-- Definitional formula for `PaperLib.Real.IsOstrowskiDigits`. -/
theorem isOstrowskiDigits_def (α : ℝ) (b : ℕ → ℕ) (N : ℕ) :
    IsOstrowskiDigits α b N =
      (b 0 < α.partialQuotient 0 ∧
        (∀ k, 1 ≤ k → b k ≤ α.partialQuotient k) ∧
        (∀ k, 1 ≤ k → b k = α.partialQuotient k → b (k - 1) = 0) ∧
        (∀ k, N < k → b k = 0)) := by
  rfl

/-- Equivalent characterization of `PaperLib.Real.IsOstrowskiDigits`. -/
theorem isOstrowskiDigits_iff {α : ℝ} {b : ℕ → ℕ} {N : ℕ} :
    IsOstrowskiDigits α b N ↔
      b 0 < α.partialQuotient 0 ∧
      (∀ k, 1 ≤ k → b k ≤ α.partialQuotient k) ∧
      (∀ k, 1 ≤ k → b k = α.partialQuotient k → b (k - 1) = 0) ∧
      (∀ k, N < k → b k = 0) := by
  rfl

/-- The `0`-th digit of an admissible Ostrowski sequence is strictly below `a_1(α)`. -/
theorem IsOstrowskiDigits.zero_lt {α : ℝ} {b : ℕ → ℕ} {N : ℕ} (hb : IsOstrowskiDigits α b N) :
    b 0 < α.partialQuotient 0 :=
  hb.1

/-- For `1 ≤ k`, every digit `b k` of an admissible Ostrowski sequence satisfies
`b k ≤ α.partialQuotient k`. -/
theorem IsOstrowskiDigits.le_partialQuotient {α : ℝ} {b : ℕ → ℕ} {N : ℕ}
    (hb : IsOstrowskiDigits α b N) {k : ℕ} (hk : 1 ≤ k) :
    b k ≤ α.partialQuotient k :=
  hb.2.1 k hk

/-- Ostrowski carry rule: if `1 ≤ k` and `b k = α.partialQuotient k`, then `b (k - 1) = 0`. -/
theorem IsOstrowskiDigits.eq_zero_of_eq_partialQuotient {α : ℝ} {b : ℕ → ℕ} {N : ℕ}
    (hb : IsOstrowskiDigits α b N) {k : ℕ} (hk : 1 ≤ k) (hbk : b k = α.partialQuotient k) :
    b (k - 1) = 0 :=
  hb.2.2.1 k hk hbk

/-- Digits of an admissible Ostrowski sequence supported on `{0, ..., N}` vanish above `N`. -/
theorem IsOstrowskiDigits.eq_zero_of_gt {α : ℝ} {b : ℕ → ℕ} {N : ℕ}
    (hb : IsOstrowskiDigits α b N) {k : ℕ} (hk : N < k) :
    b k = 0 :=
  hb.2.2.2 k hk

/-- Admissibility at level `N` implies admissibility at any larger level `M ≥ N`. -/
theorem IsOstrowskiDigits.mono {α : ℝ} {b : ℕ → ℕ} {N M : ℕ} (hb : IsOstrowskiDigits α b N)
    (hNM : N ≤ M) : IsOstrowskiDigits α b M :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun k hk ↦ hb.2.2.2 k (lt_of_le_of_lt hNM hk)⟩

/-- The all-zero sequence is an admissible Ostrowski digit sequence at every level for irrational
`α`. -/
theorem isOstrowskiDigits_zero {α : ℝ} (hα : Irrational α) (N : ℕ) :
    IsOstrowskiDigits α (fun _ ↦ 0) N :=
  ⟨hα.one_le_partialQuotient 0, fun _ _ ↦ Nat.zero_le _, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Evaluation `∑_{k=0}^N b_k q_k(α)` of a digit sequence `b` up to index `N`. -/
noncomputable def ostrowskiEval (α : ℝ) (b : ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (N + 1), b k * (α.convergent k).den

/-- Definitional formula for `PaperLib.Real.ostrowskiEval`. -/
theorem ostrowskiEval_def (α : ℝ) (b : ℕ → ℕ) (N : ℕ) :
    ostrowskiEval α b N = ∑ k ∈ Finset.range (N + 1), b k * (α.convergent k).den := by
  rfl

/-- Evaluation of a digit sequence at level `0` is `b 0`. -/
@[simp]
theorem ostrowskiEval_zero (α : ℝ) (b : ℕ → ℕ) : ostrowskiEval α b 0 = b 0 := by
  rw [ostrowskiEval_def, Finset.sum_range_one, den_convergent_zero, mul_one]

/-- Step formula for `PaperLib.Real.ostrowskiEval`. -/
theorem ostrowskiEval_succ (α : ℝ) (b : ℕ → ℕ) (N : ℕ) :
    ostrowskiEval α b (N + 1) =
      ostrowskiEval α b N + b (N + 1) * (α.convergent (N + 1)).den := by
  rw [ostrowskiEval_def, Finset.sum_range_succ, ostrowskiEval_def]

/-- Evaluation of the all-zero digit sequence is `0`. -/
@[simp]
theorem ostrowskiEval_zero_digits (α : ℝ) (N : ℕ) :
    ostrowskiEval α (fun _ ↦ 0) N = 0 := by
  simp [ostrowskiEval_def]

/-- Truncation of an admissible Ostrowski digit sequence to `{0, …, M}` remains admissible. -/
private lemma isOstrowskiDigits_trunc {α : ℝ} (hα : Irrational α) {b : ℕ → ℕ} {N M : ℕ}
    (hb : IsOstrowskiDigits α b N) :
    IsOstrowskiDigits α (fun k ↦ if k ≤ M then b k else 0) M := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Nat.zero_le, ↓reduceIte]; exact hb.1
  · intro k hk
    by_cases h : k ≤ M
    · simp only [h, ↓reduceIte]; exact hb.2.1 k hk
    · simp only [h, ↓reduceIte]; exact Nat.zero_le _
  · intro k hk hbk
    by_cases h : k ≤ M
    · simp only [h, ↓reduceIte] at hbk
      have hsub : k - 1 ≤ M := by omega
      simp only [hsub, ↓reduceIte]
      exact hb.2.2.1 k hk hbk
    · simp only [h, ↓reduceIte] at hbk
      have hpos := hα.one_le_partialQuotient k
      omega
  · intro k hk
    simp only [show ¬k ≤ M by omega, ↓reduceIte]

private lemma ostrowskiEval_trunc (α : ℝ) (b : ℕ → ℕ) (M : ℕ) :
    ∑ k ∈ Finset.range (M + 1), b k * (α.convergent k).den =
      ostrowskiEval α (fun k ↦ if k ≤ M then b k else 0) M := by
  rw [ostrowskiEval_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), ↓reduceIte]

/-- Every admissible Ostrowski digit sequence supported on `{0, …, N}` evaluates to a natural
number strictly less than `q_{N+1}(α)`. -/
theorem ostrowskiEval_lt_den_convergent_succ {α : ℝ} (hα : Irrational α) {b : ℕ → ℕ} {N : ℕ}
    (hb : IsOstrowskiDigits α b N) :
    ostrowskiEval α b N < (α.convergent (N + 1)).den := by
  induction N using Nat.strong_induction_on generalizing b with
  | ind N ih =>
    rcases N with _ | N
    · rw [ostrowskiEval_zero, den_convergent_one hα]
      exact hb.1
    · rw [ostrowskiEval_def, Finset.sum_range_succ]
      have hrec : (α.convergent (N + 1 + 1)).den =
          α.partialQuotient (N + 1) * (α.convergent (N + 1)).den + (α.convergent N).den :=
        _root_.Real.den_convergent_add_two (hα.not_of_terminatedAt (N + 1))
      have hle : b (N + 1) ≤ α.partialQuotient (N + 1) := hb.2.1 (N + 1) (by omega)
      rcases eq_or_lt_of_le hle with heq | hlt
      · -- Step 1: When `b (N + 1) = a_{N+2}`, the carry rule forces `b N = 0`.
        have hzero : b N = 0 := by
          simpa only [Nat.add_sub_cancel] using hb.2.2.1 (N + 1) (by omega) heq
        rcases N with _ | N'
        · rw [Finset.sum_range_one, hzero, zero_mul, zero_add, heq]
          have hq0 : 0 < (α.convergent 0).den := (α.convergent 0).pos
          omega
        · rw [Finset.sum_range_succ, hzero, zero_mul, add_zero, ostrowskiEval_trunc]
          have hlt' := ih N' (by omega) (isOstrowskiDigits_trunc hα hb)
          rw [heq]
          omega
      · -- Step 2: When `b (N + 1) < a_{N+2}`, bound the lower sum by `q_{N+1}`.
        have hlt' := ih N (by omega) (isOstrowskiDigits_trunc hα hb)
        rw [ostrowskiEval_trunc]
        have hmul : (b (N + 1) + 1) * (α.convergent (N + 1)).den ≤
            α.partialQuotient (N + 1) * (α.convergent (N + 1)).den :=
          Nat.mul_le_mul_right _ (by omega)
        have hstep : (b (N + 1) + 1) * (α.convergent (N + 1)).den =
            b (N + 1) * (α.convergent (N + 1)).den + (α.convergent (N + 1)).den := by ring
        omega

/-- Top-down greedy Ostrowski digit extraction bounded at level `N`. -/
private noncomputable def ostrowskiDigitAux (α : ℝ) : ℕ → ℕ → ℕ → ℕ
  | 0, n, k => if k = 0 then n else 0
  | N + 1, n, k =>
    let q := (α.convergent (N + 1)).den
    if k = N + 1 then n / q else ostrowskiDigitAux α N (n % q) k

private lemma ostrowskiDigitAux_eq_zero_of_gt (α : ℝ) (N n k : ℕ) (hk : N < k) :
    ostrowskiDigitAux α N n k = 0 := by
  induction N generalizing n with
  | zero => simp only [ostrowskiDigitAux, show k ≠ 0 by omega, ↓reduceIte]
  | succ N ih =>
    simp only [ostrowskiDigitAux, show k ≠ N + 1 by omega, ↓reduceIte]
    exact ih (n % (α.convergent (N + 1)).den) (by omega)

private lemma ostrowskiDigitAux_of_lt {α : ℝ} {N n : ℕ} (hn : n < (α.convergent (N + 1)).den)
    (k : ℕ) : ostrowskiDigitAux α (N + 1) n k = ostrowskiDigitAux α N n k := by
  simp only [ostrowskiDigitAux, Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn]
  split_ifs with hk
  · subst hk
    exact (ostrowskiDigitAux_eq_zero_of_gt α N n (N + 1) (Nat.lt_succ_self N)).symm
  · rfl

private lemma ostrowskiDigitAux_spec {α : ℝ} (hα : Irrational α) (N : ℕ) :
    ∀ {n : ℕ}, n < (α.convergent (N + 1)).den →
      IsOstrowskiDigits α (ostrowskiDigitAux α N n) N ∧
      ostrowskiEval α (ostrowskiDigitAux α N n) N = n := by
  induction N with
  | zero =>
    intro n hn
    rw [den_convergent_one hα] at hn
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simpa only [ostrowskiDigitAux, ↓reduceIte] using hn
    · intro k hk
      simp only [ostrowskiDigitAux, show k ≠ 0 by omega, ↓reduceIte]
      exact Nat.zero_le _
    · intro k hk hbk
      simp only [ostrowskiDigitAux, show k ≠ 0 by omega, ↓reduceIte] at hbk
      have hpos := hα.one_le_partialQuotient k
      omega
    · intro k hk
      simp only [ostrowskiDigitAux, show k ≠ 0 by omega, ↓reduceIte]
    · rw [ostrowskiEval_zero]
      simp only [ostrowskiDigitAux, ↓reduceIte]
  | succ N ih =>
    intro n hn
    set q := (α.convergent (N + 1)).den with hq_def
    have hq_pos : 0 < q := (α.convergent (N + 1)).pos
    have hmod_lt : n % q < q := Nat.mod_lt n hq_pos
    have ⟨hdig_r, heval_r⟩ := ih hmod_lt
    -- Step 1: Bound the top quotient `n / q ≤ a_{N+2}` and check the carry condition.
    have hrec : (α.convergent (N + 1 + 1)).den =
        α.partialQuotient (N + 1) * q + (α.convergent N).den :=
      _root_.Real.den_convergent_add_two (hα.not_of_terminatedAt (N + 1))
    have hqN_le : (α.convergent N).den ≤ q :=
      _root_.Real.monotone_den_convergent α (Nat.le_succ N)
    have hdiv_le : n / q ≤ α.partialQuotient (N + 1) := by
      have hstep : (α.partialQuotient (N + 1) + 1) * q = α.partialQuotient (N + 1) * q + q := by
        ring
      have hlt_mul : n < (α.partialQuotient (N + 1) + 1) * q := by omega
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hq_pos).mpr hlt_mul)
    have hcarry : n / q = α.partialQuotient (N + 1) → ostrowskiDigitAux α N (n % q) N = 0 := by
      intro heq
      have hdiv_mul : n / q * q + n % q = n := by
        have hdm := Nat.div_add_mod n q
        linarith
      rw [heq] at hdiv_mul
      have hr_lt : n % q < (α.convergent N).den := by omega
      cases N with
      | zero =>
        rw [den_convergent_zero] at hr_lt
        have hr0 : n % q = 0 := by omega
        simp only [ostrowskiDigitAux, ↓reduceIte, hr0]
      | succ N' =>
        simp only [ostrowskiDigitAux, ↓reduceIte]
        exact Nat.div_eq_of_lt hr_lt
    -- Step 2: Verify `IsOstrowskiDigits` and evaluation `ostrowskiEval = n`.
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [ostrowskiDigitAux, Nat.zero_ne_add_one, ↓reduceIte, ← hq_def]
      exact hdig_r.1
    · intro k hk
      by_cases hkn : k = N + 1
      · subst hkn
        simp only [ostrowskiDigitAux, ↓reduceIte, ← hq_def]
        exact hdiv_le
      · simp only [ostrowskiDigitAux, hkn, ↓reduceIte, ← hq_def]
        exact hdig_r.2.1 k hk
    · intro k hk hbk
      by_cases hkn : k = N + 1
      · subst hkn
        simp only [ostrowskiDigitAux, ↓reduceIte, ← hq_def] at hbk
        have hsub : N + 1 - 1 = N := Nat.add_sub_cancel N 1
        rw [hsub]
        simp only [ostrowskiDigitAux, show N ≠ N + 1 by omega, ↓reduceIte, ← hq_def]
        exact hcarry hbk
      · simp only [ostrowskiDigitAux, hkn, ↓reduceIte, ← hq_def] at hbk
        by_cases hsub : k - 1 = N + 1
        · have hkgt : N < k := by omega
          rw [ostrowskiDigitAux_eq_zero_of_gt α N (n % q) k hkgt] at hbk
          have hpos := hα.one_le_partialQuotient k
          omega
        · simp only [ostrowskiDigitAux, hsub, ↓reduceIte, ← hq_def]
          exact hdig_r.2.2.1 k hk hbk
    · intro k hk
      exact ostrowskiDigitAux_eq_zero_of_gt α (N + 1) n k hk
    · rw [ostrowskiEval_def, Finset.sum_range_succ]
      have htop : ostrowskiDigitAux α (N + 1) n (N + 1) = n / q := by
        simp only [ostrowskiDigitAux, ↓reduceIte, ← hq_def]
      have hlow : ∑ k ∈ Finset.range (N + 1),
          ostrowskiDigitAux α (N + 1) n k * (α.convergent k).den =
          ostrowskiEval α (ostrowskiDigitAux α N (n % q)) N := by
        rw [ostrowskiEval_def]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkne : k ≠ N + 1 := by
          have hkmem := Finset.mem_range.mp hk
          omega
        simp only [ostrowskiDigitAux, hkne, ↓reduceIte, ← hq_def]
      rw [htop, hlow, heval_r, ← hq_def]
      have hdiv_mul := Nat.div_add_mod n q
      linarith

private lemma lt_fib_add_two (n : ℕ) : n < Nat.fib (n + 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · decide
    · decide
    · have hrec : Nat.fib (n + 1 + 1 + 2) = Nat.fib (n + 2) + Nat.fib (n + 3) :=
        Nat.fib_add_two (n := n + 2)
      have h1 : n + 1 < Nat.fib (n + 3) := ih (n + 1) (by omega)
      have h2 : n < Nat.fib (n + 2) := ih n (by omega)
      omega

private lemma lt_den_convergent_succ_self {α : ℝ} (hα : Irrational α) (n : ℕ) :
    n < (α.convergent (n + 1)).den :=
  lt_of_lt_of_le (lt_fib_add_two n) (_root_.Real.fib_succ_le_den_convergent hα (n + 1))

private lemma ostrowskiDigitAux_congr {α : ℝ} {N₁ N₂ n : ℕ}
    (h1 : n < (α.convergent (N₁ + 1)).den) (h2 : n < (α.convergent (N₂ + 1)).den) (k : ℕ) :
    ostrowskiDigitAux α N₁ n k = ostrowskiDigitAux α N₂ n k := by
  wlog hle : N₁ ≤ N₂ generalizing N₁ N₂
  · exact (this h2 h1 (by omega)).symm
  induction hle with
  | refl => rfl
  | @step m hm ih =>
    have hm_lt : n < (α.convergent (m + 1)).den :=
      lt_of_lt_of_le h1 (_root_.Real.monotone_den_convergent α (Nat.succ_le_succ hm))
    rw [ostrowskiDigitAux_of_lt hm_lt, ih hm_lt]

/-- The `k`-th Ostrowski digit `b_k(n)` of `n : ℕ` with respect to `α : ℝ`. -/
noncomputable def ostrowskiDigit (α : ℝ) (n k : ℕ) : ℕ :=
  ostrowskiDigitAux α n n k

private lemma ostrowskiDigit_eq_aux {α : ℝ} (hα : Irrational α) {n N : ℕ}
    (hn : n < (α.convergent (N + 1)).den) :
    ostrowskiDigit α n = ostrowskiDigitAux α N n := by
  ext k
  exact ostrowskiDigitAux_congr (lt_den_convergent_succ_self hα n) hn k

/-- For any `N` with `n < q_{N+1}(α)`, `ostrowskiDigit α n` satisfies `IsOstrowskiDigits` at
level `N`. -/
theorem isOstrowskiDigits_ostrowskiDigit {α : ℝ} (hα : Irrational α) {n N : ℕ}
    (hn : n < (α.convergent (N + 1)).den) :
    IsOstrowskiDigits α (ostrowskiDigit α n) N := by
  rw [ostrowskiDigit_eq_aux hα hn]
  exact (ostrowskiDigitAux_spec hα N hn).1

/-- For any `N` with `n < q_{N+1}(α)`, evaluating `ostrowskiDigit α n` up to `N` recovers `n`. -/
theorem ostrowskiEval_ostrowskiDigit {α : ℝ} (hα : Irrational α) {n N : ℕ}
    (hn : n < (α.convergent (N + 1)).den) :
    ostrowskiEval α (ostrowskiDigit α n) N = n := by
  rw [ostrowskiDigit_eq_aux hα hn]
  exact (ostrowskiDigitAux_spec hα N hn).2

private lemma ostrowskiDigitAux_unique {α : ℝ} (hα : Irrational α) (N : ℕ) :
    ∀ {b : ℕ → ℕ}, IsOstrowskiDigits α b N →
      ∀ k, b k = ostrowskiDigitAux α N (ostrowskiEval α b N) k := by
  induction N with
  | zero =>
    intro b hb k
    rw [ostrowskiEval_zero]
    by_cases hk : k = 0
    · subst hk; simp only [ostrowskiDigitAux, ↓reduceIte]
    · simp only [ostrowskiDigitAux, hk, ↓reduceIte]
      exact hb.2.2.2 k (by omega)
  | succ N ih =>
    intro b hb k
    set q := (α.convergent (N + 1)).den with hq_def
    let b' : ℕ → ℕ := fun j ↦ if j ≤ N then b j else 0
    have hb' : IsOstrowskiDigits α b' N := isOstrowskiDigits_trunc hα hb
    have hev : ostrowskiEval α b (N + 1) = ostrowskiEval α b' N + b (N + 1) * q := by
      rw [ostrowskiEval_def, Finset.sum_range_succ, ostrowskiEval_trunc, ← hq_def]
    have hr_lt : ostrowskiEval α b' N < q := ostrowskiEval_lt_den_convergent_succ hα hb'
    have hq_pos : 0 < q := (α.convergent (N + 1)).pos
    have hdiv : ostrowskiEval α b (N + 1) / q = b (N + 1) := by
      rw [hev, Nat.add_mul_div_right _ _ hq_pos, Nat.div_eq_of_lt hr_lt, zero_add]
    have hmod : ostrowskiEval α b (N + 1) % q = ostrowskiEval α b' N := by
      rw [hev, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
    by_cases hk : k = N + 1
    · subst hk
      simp only [ostrowskiDigitAux, ↓reduceIte, ← hq_def, hdiv]
    · simp only [ostrowskiDigitAux, hk, ↓reduceIte, ← hq_def, hmod]
      by_cases hle : k ≤ N
      · have hih := ih hb' k
        simpa only [b', hle, ↓reduceIte] using hih
      · rw [hb.2.2.2 k (by omega), ostrowskiDigitAux_eq_zero_of_gt α N _ k (by omega)]

/-- Uniqueness of Ostrowski representations: any admissible digit sequence `b` supported on
`{0, …, N}` with evaluation `n` agrees with `ostrowskiDigit α n`. -/
theorem ostrowskiDigit_unique {α : ℝ} (hα : Irrational α) {b : ℕ → ℕ} {N : ℕ}
    (hb : IsOstrowskiDigits α b N) :
    ∀ k, b k = ostrowskiDigit α (ostrowskiEval α b N) k := by
  have hlt_all := ostrowskiEval_lt_den_convergent_succ hα hb
  intro k
  rw [ostrowskiDigit, ostrowskiDigitAux_congr (lt_den_convergent_succ_self hα _) hlt_all k]
  exact ostrowskiDigitAux_unique hα N hb k

/-- Every Ostrowski digit of `0` is `0`. -/
@[simp]
theorem ostrowskiDigit_zero {α : ℝ} (hα : Irrational α) (k : ℕ) :
    ostrowskiDigit α 0 k = 0 := by
  have h := ostrowskiDigit_unique hα (isOstrowskiDigits_zero hα 0) k
  rw [ostrowskiEval_zero_digits] at h
  exact h.symm

/-- If `n < q_k(α)`, then `ostrowskiDigit α n k = 0`. -/
theorem ostrowskiDigit_eq_zero_of_lt {α : ℝ} (hα : Irrational α) {n k : ℕ}
    (hn : n < (α.convergent k).den) : ostrowskiDigit α n k = 0 := by
  rcases k with _ | k
  · rw [den_convergent_zero] at hn
    have hn0 : n = 0 := by omega
    rw [hn0, ostrowskiDigit_zero hα]
  · exact (isOstrowskiDigits_ostrowskiDigit hα hn).2.2.2 (k + 1) (Nat.lt_succ_self k)

/-- If `b_k(n) > 0`, then `q_k(α) ≤ n`. -/
theorem den_convergent_le_of_ostrowskiDigit_pos {α : ℝ} (hα : Irrational α) {n k : ℕ}
    (hpos : 0 < ostrowskiDigit α n k) : (α.convergent k).den ≤ n := by
  by_contra h
  have hlt : n < (α.convergent k).den := not_le.mp h
  have h0 := ostrowskiDigit_eq_zero_of_lt hα hlt
  omega

/-- The Ostrowski representation of a convergent denominator `q_M(α)` has a single `1` at index `M`
(provided `M ≥ 1` or `Int.fract α < 1 / 2`, so that `1 < a_1` when `M = 0`). -/
theorem ostrowskiDigit_den_convergent {α : ℝ} (hα : Irrational α) {M : ℕ}
    (hM : 1 ≤ M ∨ Int.fract α < 1 / 2) (k : ℕ) :
    ostrowskiDigit α (α.convergent M).den k = if k = M then 1 else 0 := by
  let b : ℕ → ℕ := fun j ↦ if j = M then 1 else 0
  have hb : IsOstrowskiDigits α b M := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases h0 : (0 : ℕ) = M
      · subst h0
        simp only [b, ↓reduceIte]
        rcases hM with h1 | hfr
        · omega
        · rw [← den_convergent_one hα]
          exact (one_lt_den_convergent_one_iff hα).mpr hfr
      · simp only [b, h0, ↓reduceIte]
        exact hα.one_le_partialQuotient 0
    · intro j _
      by_cases h : j = M
      · simp only [b, h, ↓reduceIte]; exact hα.one_le_partialQuotient M
      · simp only [b, h, ↓reduceIte]; exact Nat.zero_le _
    · intro j _ hbj
      by_cases h : j = M
      · subst h
        simp only [b, show j - 1 ≠ j by omega, ↓reduceIte]
      · simp only [b, h, ↓reduceIte] at hbj
        have hpos := hα.one_le_partialQuotient j
        omega
    · intro j hj
      simp only [b, show j ≠ M by omega, ↓reduceIte]
  have hev : ostrowskiEval α b M = (α.convergent M).den := by
    rw [ostrowskiEval_def]
    simp only [b, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range,
      Nat.lt_succ_self, ↓reduceIte]
  have h := ostrowskiDigit_unique hα hb k
  rw [hev] at h
  exact h.symm

/-- Disjoint-support additivity of Ostrowski digits: if `n < q_M(α)` and `m` has all digits of
index `≤ M` equal to `0`, then the Ostrowski digits of `n + m` are the pointwise sum of those of
`n` and `m`. -/
theorem ostrowskiDigit_add_disjoint {α : ℝ} (hα : Irrational α) {n m M : ℕ}
    (hn : n < (α.convergent M).den) (hm : ∀ k ≤ M, ostrowskiDigit α m k = 0) (k : ℕ) :
    ostrowskiDigit α (n + m) k = ostrowskiDigit α n k + ostrowskiDigit α m k := by
  -- Step 1: Bound `n` and `m` at level `N = max (n + m) M` and check support disjointness.
  set N := max (n + m) M
  have hn_lt : n < (α.convergent (N + 1)).den :=
    lt_of_lt_of_le (lt_den_convergent_succ_self hα n)
      (_root_.Real.monotone_den_convergent α (by omega))
  have hm_lt : m < (α.convergent (N + 1)).den :=
    lt_of_lt_of_le (lt_den_convergent_succ_self hα m)
      (_root_.Real.monotone_den_convergent α (by omega))
  have hdn := isOstrowskiDigits_ostrowskiDigit hα hn_lt
  have hdm := isOstrowskiDigits_ostrowskiDigit hα hm_lt
  have hn_high : ∀ j, M ≤ j → ostrowskiDigit α n j = 0 := fun j hj ↦
    ostrowskiDigit_eq_zero_of_lt hα
      (lt_of_lt_of_le hn (_root_.Real.monotone_den_convergent α hj))
  -- Step 2: Show the pointwise sum `b = b(n) + b(m)` is admissible and evaluates to `n + m`.
  let b : ℕ → ℕ := fun j ↦ ostrowskiDigit α n j + ostrowskiDigit α m j
  have hb : IsOstrowskiDigits α b N := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [b, hm 0 (Nat.zero_le M), add_zero]
      exact hdn.1
    · intro j hj
      simp only [b]
      by_cases hjM : j ≤ M
      · rw [hm j hjM, add_zero]; exact hdn.2.1 j hj
      · rw [hn_high j (by omega), zero_add]; exact hdm.2.1 j hj
    · intro j hj hbj
      simp only [b] at hbj ⊢
      by_cases hjM : j ≤ M
      · rw [hm j hjM, add_zero] at hbj
        rw [hdn.2.2.1 j hj hbj, hm (j - 1) (by omega)]
      · rw [hn_high j (by omega), zero_add] at hbj
        by_cases hjM1 : j - 1 ≤ M
        · rw [hm (j - 1) hjM1, add_zero]
          by_cases hjeq : j = M + 1
          · rw [hjeq, Nat.add_sub_cancel]
            exact hn_high M le_rfl
          · omega
        · rw [hn_high (j - 1) (by omega), zero_add]
          exact hdm.2.2.1 j hj hbj
    · intro j hj
      simp only [b, hdn.2.2.2 j hj, hdm.2.2.2 j hj]
  have hev : ostrowskiEval α b N = n + m := by
    rw [ostrowskiEval_def]
    simp only [b, add_mul, Finset.sum_add_distrib]
    rw [← ostrowskiEval_def, ← ostrowskiEval_def,
      ostrowskiEval_ostrowskiDigit hα hn_lt, ostrowskiEval_ostrowskiDigit hα hm_lt]
  have h := ostrowskiDigit_unique hα hb k
  rw [hev] at h
  exact h.symm

/-- Signed-error expansion of `n α` from its Ostrowski representation:
`n α - ∑_{k ≤ N} b_k(n) p_k(α) = ∑_{k ≤ N} b_k(n) δ_k(α)`. -/
theorem ostrowski_sum_convErr {α : ℝ} (hα : Irrational α) {n N : ℕ}
    (hn : n < (α.convergent (N + 1)).den) :
    (n : ℝ) * α -
        ∑ k ∈ Finset.range (N + 1), (ostrowskiDigit α n k : ℝ) * ((α.convergent k).num : ℝ) =
      ∑ k ∈ Finset.range (N + 1), (ostrowskiDigit α n k : ℝ) * convErr α k := by
  have hev : (n : ℝ) =
      ∑ k ∈ Finset.range (N + 1), (ostrowskiDigit α n k : ℝ) * ((α.convergent k).den : ℝ) := by
    have h := ostrowskiEval_ostrowskiDigit hα hn
    rw [ostrowskiEval_def] at h
    exact_mod_cast h.symm
  rw [hev, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [convErr_def]
  ring

end PaperLib.Real
