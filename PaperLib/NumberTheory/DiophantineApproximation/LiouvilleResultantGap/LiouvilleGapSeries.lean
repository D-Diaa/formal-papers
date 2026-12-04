/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.Exponent
import PaperLib.NumberTheory.DiophantineApproximation.LiouvilleResultantGap.LiouvilleHeightBounds
import TauCeti.NumberTheory.Height.House
import TauCeti.NumberTheory.Height.MahlerMeasure
import TauCeti.FieldTheory.Minpoly.Primitive
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Transcendental.Liouville.Basic
import Mathlib.RingTheory.Algebraic.Denominator
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Transcendental Lacunary Gap Series and Binary-Digit Liouville Families

This module develops two classical transcendence constructions built on super-geometric gap series
and the quantitative algebraic separation bounds from
`PaperLib.NumberTheory.DiophantineApproximation.LiouvilleResultantGap.LiouvilleHeightBounds`.

All results are proved under standard Lean axioms.

## Main definitions

In `namespace PaperLib.NumberTheory.MahlerLiouvilleMethod`:

* `binaryLiouvilleGapSeries`: generalized binary-digit Liouville gap series
  `∑' n, (if ε n then 2 else 1) / b ^ (2 * (n + 1)!)`.

## Main results

* `binaryLiouvilleGapSeries_summable`, `binaryLiouvilleGapSeries_pos`: summability and positivity
  of `binaryLiouvilleGapSeries b ε` for every base `b ≥ 2`.
* `binaryLiouvilleGapSeries_liouville`, `binaryLiouvilleGapSeries_irrationalityExponent_eq_top`,
  `binaryLiouvilleGapSeries_transcendental`: every binary-digit gap series (`2 ≤ b`) is a
  Liouville number with infinite irrationality exponent and is transcendental over `ℚ`.
* `binaryLiouvilleGapSeries_lt_of_first_diff`, `binaryLiouvilleGapSeries_injective`: strict
  lexicographic monotonicity and injectivity of `binaryLiouvilleGapSeries b` on `ℕ → Bool`.
* `uncountable_range_binaryLiouvilleGapSeries`, `uncountable_liouvilleNumbers_gapSeries`,
  `uncountable_irrationalityExponent_eq_top`,
  `exists_transcendental_in_range_binaryLiouvilleGapSeries`: uncountability of the Liouville
  numbers and Cantor transcendence deduction.
* `lacunaryGapSeries_algebraicEval_transcendental_complex`,
  `factorialGapSeries_algebraicEval_transcendental`,
  `factorialGapSeries_succ_factorial_transcendental`, `factorialGapSeries_factorial_transcendental`:
  transcendence over `ℚ` of lacunary gap series `∑' k, c k * α ^ e k` at nonzero algebraic points
  `α` inside the open unit disk, together with `k!` and `(k + 1)!` specializations.

## References

* J. Liouville, *Sur des classes très-étendues de quantités dont la valeur n'est ni algébrique,
  ni même réductible à des irrationnelles algébriques*, C. R. Acad. Sci. Paris **18** (1844),
  883–885, 910–911.
* A. Baker, *Transcendental Number Theory*, Cambridge University Press, 1975
  (ISBN 978-0-521-39791-9).
* K. Mahler, *Lectures on Transcendental Numbers*, Lecture Notes in Mathematics **546**,
  Springer-Verlag, 1976 (`doi:10.1007/BFb0081107`).
* Y. Bugeaud, *Approximation by Algebraic Numbers*, Cambridge Tracts in Mathematics **160**,
  Cambridge University Press, 2004 (`doi:10.1017/CBO9780511542886`).
-/

public section

open NumberTheory.MahlerLiouvilleMethod (algebraicDiff_liouvilleHeight_lowerBound)

namespace PaperLib.NumberTheory.MahlerLiouvilleMethod

open scoped Polynomial
open Filter Polynomial

private lemma isAlgebraic_ofReal {α : ℝ} (hα : IsAlgebraic ℚ α) :
    IsAlgebraic ℚ (α : ℂ) :=
  hα.isIntegral.map (IsScalarTower.toAlgHom ℚ ℝ ℂ) |>.isAlgebraic

private lemma natDenominator_pos_of_isAlgebraic {α : ℂ} (hα : IsAlgebraic ℚ α) :
    0 < Algebra.natDenominator α := by
  have hdvd := TauCeti.natDenominator_dvd_leadingCoeff_primitiveMinpoly hα
  have hne : (Algebra.natDenominator α : ℤ) ≠ 0 := fun h0 ↦
    (TauCeti.leadingCoeff_primitiveMinpoly_pos α).ne' (zero_dvd_iff.mp (h0 ▸ hdvd))
  exact Nat.pos_of_ne_zero (by exact_mod_cast hne)

private lemma abs_intCast_le_of_natAbs_le {z : ℤ} {C : ℕ} (h : z.natAbs ≤ C) :
    |(z : ℝ)| ≤ (C : ℝ) := by
  rw [show |(z : ℝ)| =
    (z.natAbs : ℝ) by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]]
  exact_mod_cast h

/-! ### Part 1: Generalized Binary-Digit Liouville Gap Series and Uncountability -/

/-- Generalized binary-digit Liouville gap series for base `b : ℕ` and binary digit selector
`ε : ℕ → Bool`:
$$L_b(\varepsilon) := \sum_{n=0}^{\infty} \frac{\delta(\varepsilon_n)}{b^{2(n+1)!}},
\qquad \delta(\mathrm{false}) = 1,\ \delta(\mathrm{true}) = 2.$$
Using digits in $\{1, 2\}$ and exponent $2(n+1)!$ guarantees strict positivity of every tail and
injectivity on all of $\mathbb{N} \to \mathrm{Bool}$ for every base $b \ge 2$. -/
noncomputable def binaryLiouvilleGapSeries (b : ℕ) (ε : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, (if ε n then (2 : ℝ) else 1) / (b : ℝ) ^ (2 * (n + 1).factorial)

/-- Unapplied definitional equality for `binaryLiouvilleGapSeries`. -/
theorem binaryLiouvilleGapSeries_def :
    binaryLiouvilleGapSeries = fun (b : ℕ) (ε : ℕ → Bool) ↦
      ∑' n : ℕ, (if ε n then (2 : ℝ) else 1) / (b : ℝ) ^ (2 * (n + 1).factorial) := by rfl

/-- Applied definitional equality for `binaryLiouvilleGapSeries`. -/
theorem binaryLiouvilleGapSeries_eq (b : ℕ) (ε : ℕ → Bool) :
    binaryLiouvilleGapSeries b ε =
      ∑' n : ℕ, (if ε n then (2 : ℝ) else 1) / (b : ℝ) ^ (2 * (n + 1).factorial) := by rfl

private lemma factorial_add_ge (k j : ℕ) : (k + 2).factorial + j ≤ (j + k + 2).factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : (j + k + 2).factorial + 1 ≤ (j + 1 + k + 2).factorial := by
      have hpos : 1 ≤ (j + k + 2).factorial := Nat.factorial_pos _
      have hmul : (j + 1 + k + 2).factorial = (j + k + 3) * (j + k + 2).factorial := by
        rw [show j + 1 + k + 2 = (j + k + 2) + 1 by omega, Nat.factorial_succ]
      rw [hmul]
      nlinarith
    omega

private lemma binaryGap_term_nonneg (b : ℕ) (ε : ℕ → Bool) (n : ℕ) :
    0 ≤ (if ε n then (2 : ℝ) else 1) / (b : ℝ) ^ (2 * (n + 1).factorial) := by
  split_ifs <;> positivity

private lemma binaryGap_term_le_two_div (b : ℕ) (ε : ℕ → Bool) (n : ℕ) :
    (if ε n then (2 : ℝ) else 1) / (b : ℝ) ^ (2 * (n + 1).factorial) ≤
      2 / (b : ℝ) ^ (2 * (n + 1).factorial) := by
  split_ifs
  · exact le_rfl
  · gcongr; norm_num

/-- Summability of the terms of `binaryLiouvilleGapSeries b ε` for every base `b ≥ 2`. -/
theorem binaryLiouvilleGapSeries_summable {b : ℕ} (hb : 2 ≤ b) (ε : ℕ → Bool) :
    Summable fun n : ℕ ↦ (if ε n then (2 : ℝ) else 1) / (b : ℝ) ^ (2 * (n + 1).factorial) := by
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb1 : (1 : ℝ) < (b : ℝ) := by linarith
  have hgeom : Summable fun n : ℕ ↦ (2 : ℝ) * ((b : ℝ)⁻¹) ^ n :=
    (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb1)).mul_left 2
  refine Summable.of_nonneg_of_le (binaryGap_term_nonneg b ε) (fun n ↦ ?_) hgeom
  have hfac : n ≤ 2 * (n + 1).factorial := by
    have h1 : n + 1 ≤ (n + 1).factorial := Nat.self_le_factorial (n + 1)
    omega
  have hpow : (b : ℝ) ^ n ≤ (b : ℝ) ^ (2 * (n + 1).factorial) :=
    pow_le_pow_right₀ hb1.le hfac
  calc (if ε n then (2 : ℝ) else 1) / (b : ℝ) ^ (2 * (n + 1).factorial)
      ≤ 2 / (b : ℝ) ^ (2 * (n + 1).factorial) := binaryGap_term_le_two_div b ε n
    _ ≤ 2 / (b : ℝ) ^ n := by
        exact div_le_div_of_nonneg_left (by norm_num) (pow_pos (by linarith) n) hpow
    _ = 2 * ((b : ℝ)⁻¹) ^ n := by rw [div_eq_mul_inv, inv_pow]

private lemma binaryGap_tail_le {b : ℕ} (hb : 2 ≤ b) (c : ℝ) (hc : 0 ≤ c) (k : ℕ) :
    (∑' j : ℕ, c / (b : ℝ) ^ (2 * (j + k + 2).factorial)) ≤
      (4 / 3 : ℝ) * c / (b : ℝ) ^ (2 * (k + 2).factorial) := by
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb2 : (4 : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
  have hpos : (0 : ℝ) < (b : ℝ) ^ (2 * (k + 2).factorial) := pow_pos (by linarith) _
  have hr0 : 0 ≤ ((b : ℝ) ^ 2)⁻¹ := by positivity
  have hr1 : ((b : ℝ) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hgeom : Summable fun j : ℕ ↦
      (c / (b : ℝ) ^ (2 * (k + 2).factorial)) * (((b : ℝ) ^ 2)⁻¹) ^ j :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hle : ∀ j : ℕ, c / (b : ℝ) ^ (2 * (j + k + 2).factorial) ≤
      (c / (b : ℝ) ^ (2 * (k + 2).factorial)) * (((b : ℝ) ^ 2)⁻¹) ^ j := by
    intro j
    have hexp : 2 * (k + 2).factorial + 2 * j ≤ 2 * (j + k + 2).factorial := by
      have := factorial_add_ge k j
      omega
    have hpow : (b : ℝ) ^ (2 * (k + 2).factorial) * ((b : ℝ) ^ 2) ^ j ≤
        (b : ℝ) ^ (2 * (j + k + 2).factorial) := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ (by linarith) hexp
    calc c / (b : ℝ) ^ (2 * (j + k + 2).factorial)
        ≤ c / ((b : ℝ) ^ (2 * (k + 2).factorial) * ((b : ℝ) ^ 2) ^ j) := by
          exact div_le_div_of_nonneg_left hc (by positivity) hpow
      _ = (c / (b : ℝ) ^ (2 * (k + 2).factorial)) * (((b : ℝ) ^ 2)⁻¹) ^ j := by
          rw [div_mul_eq_div_div, div_eq_mul_inv, inv_pow]
  have hsum : Summable fun j : ℕ ↦ c / (b : ℝ) ^ (2 * (j + k + 2).factorial) :=
    Summable.of_nonneg_of_le (fun j ↦ by positivity) hle hgeom
  have htsum_le := hsum.tsum_le_tsum hle hgeom
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1] at htsum_le
  have hinv_le : (1 - ((b : ℝ) ^ 2)⁻¹)⁻¹ ≤ (4 / 3 : ℝ) := by
    have h1 : ((b : ℝ) ^ 2)⁻¹ ≤ (1 / 4 : ℝ) := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    have h2 : (3 / 4 : ℝ) ≤ 1 - ((b : ℝ) ^ 2)⁻¹ := by linarith
    calc (1 - ((b : ℝ) ^ 2)⁻¹)⁻¹ ≤ (3 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
      _ = 4 / 3 := by norm_num
  calc (∑' j : ℕ, c / (b : ℝ) ^ (2 * (j + k + 2).factorial))
      ≤ (c / (b : ℝ) ^ (2 * (k + 2).factorial)) * (1 - ((b : ℝ) ^ 2)⁻¹)⁻¹ := htsum_le
    _ ≤ (c / (b : ℝ) ^ (2 * (k + 2).factorial)) * (4 / 3 : ℝ) := by
        exact mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = (4 / 3 : ℝ) * c / (b : ℝ) ^ (2 * (k + 2).factorial) := by ring

private lemma binaryGap_partialSum_eq_div {b : ℕ} (hb : 2 ≤ b) (ε : ℕ → Bool) (k : ℕ) :
    ((∑ j ∈ Finset.range (k + 1),
        (if ε j then (2 : ℤ) else 1) *
          (b : ℤ) ^ (2 * (k + 1).factorial - 2 * (j + 1).factorial) : ℤ) : ℝ) /
      (((b ^ (2 * (k + 1).factorial) : ℕ) : ℤ) : ℝ) =
    ∑ j ∈ Finset.range (k + 1),
      (if ε j then (2 : ℝ) else 1) / (b : ℝ) ^ (2 * (j + 1).factorial) := by
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hbne : (b : ℝ) ≠ 0 := by linarith
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_pow,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfac_le : 2 * (j + 1).factorial ≤ 2 * (k + 1).factorial :=
    Nat.mul_le_mul_left 2 (Nat.factorial_le (by omega))
  have hsplit : (b : ℝ) ^ (2 * (k + 1).factorial) =
      (b : ℝ) ^ (2 * (k + 1).factorial - 2 * (j + 1).factorial) *
        (b : ℝ) ^ (2 * (j + 1).factorial) := by
    rw [← pow_add, Nat.sub_add_cancel hfac_le]
  rw [hsplit]
  have hite : ((if ε j then (2 : ℤ) else 1 : ℤ) : ℝ) = if ε j then (2 : ℝ) else 1 := by
    split_ifs <;> norm_num
  rw [hite]
  field_simp [hbne]

/-- Strict positivity of `binaryLiouvilleGapSeries b ε` for every base `b ≥ 2` and every
sequence `ε : ℕ → Bool`. -/
theorem binaryLiouvilleGapSeries_pos {b : ℕ} (hb : 2 ≤ b) (ε : ℕ → Bool) :
    0 < binaryLiouvilleGapSeries b ε := by
  have hbR : (0 : ℝ) < (b : ℝ) := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  have hsum := binaryLiouvilleGapSeries_summable hb ε
  have h0 : 0 < (if ε 0 then (2 : ℝ) else 1) / (b : ℝ) ^ (2 * (0 + 1).factorial) := by
    split_ifs <;> positivity
  exact h0.trans_le (hsum.le_tsum 0 (fun n _ ↦ binaryGap_term_nonneg b ε n))

/-- Every generalized binary-digit gap series `binaryLiouvilleGapSeries b ε` (`2 ≤ b`) is a
Liouville number, with no nonvanishing assumption on `ε : ℕ → Bool`. -/
theorem binaryLiouvilleGapSeries_liouville {b : ℕ} (hb : 2 ≤ b) (ε : ℕ → Bool) :
    Liouville (binaryLiouvilleGapSeries b ε) := by
  intro n
  -- Step 1: Set up the rational approximation `a / qN` from the `(n + 2)`-th partial sum.
  set k : ℕ := n + 1
  set qN : ℕ := b ^ (2 * (k + 1).factorial)
  set a : ℤ := ∑ j ∈ Finset.range (k + 1),
    (if ε j then (2 : ℤ) else 1) * (b : ℤ) ^ (2 * (k + 1).factorial - 2 * (j + 1).factorial)
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hsum := binaryLiouvilleGapSeries_summable hb ε
  have hpart : (a : ℝ) / ((qN : ℤ) : ℝ) =
      ∑ j ∈ Finset.range (k + 1),
        (if ε j then (2 : ℝ) else 1) / (b : ℝ) ^ (2 * (j + 1).factorial) :=
    binaryGap_partialSum_eq_div hb ε k
  have hdiff : binaryLiouvilleGapSeries b ε - (a : ℝ) / ((qN : ℤ) : ℝ) =
      ∑' j : ℕ, (if ε (j + (k + 1)) then (2 : ℝ) else 1) /
        (b : ℝ) ^ (2 * (j + k + 2).factorial) := by
    rw [binaryLiouvilleGapSeries_eq, hpart,
      ← hsum.sum_add_tsum_nat_add (k + 1), add_sub_cancel_left]
    exact tsum_congr fun j ↦ by rw [show j + (k + 1) + 1 = j + k + 2 by omega]
  have hsum_tail : Summable fun j : ℕ ↦
      (if ε (j + (k + 1)) then (2 : ℝ) else 1) / (b : ℝ) ^ (2 * (j + k + 2).factorial) := by
    have hs := (summable_nat_add_iff (k + 1)).mpr hsum
    refine hs.congr fun j ↦ ?_
    rw [show j + (k + 1) + 1 = j + k + 2 by omega]
  refine ⟨a, (qN : ℤ), ?_, ?_, ?_⟩
  · -- Step 2: Verify `1 < qN`.
    have hfac : 2 ≤ (k + 1).factorial := by
      have : 2 ≤ k + 1 := by omega
      exact this.trans (Nat.self_le_factorial (k + 1))
    have hpow : 1 < qN := one_lt_pow₀ (by omega : 1 < b) (by omega)
    exact_mod_cast hpow
  · -- Step 3: Verify strict positivity of the tail, hence `binaryLiouvilleGapSeries b ε ≠ a / qN`.
    have htail_pos : 0 < binaryLiouvilleGapSeries b ε - (a : ℝ) / ((qN : ℤ) : ℝ) := by
      rw [hdiff]
      have h0 : 0 < (if ε (0 + (k + 1)) then (2 : ℝ) else 1) /
          (b : ℝ) ^ (2 * (0 + k + 2).factorial) := by
        split_ifs <;> positivity
      exact h0.trans_le (hsum_tail.le_tsum 0 (fun j _ ↦ by split_ifs <;> positivity))
    exact sub_ne_zero.mp htail_pos.ne'
  · -- Step 4: Bound the tail by `(8 / 3) / b ^ (2 * (k + 2)!) < qN ^ (-n)`.
    have hsum_two : Summable fun j : ℕ ↦ (2 : ℝ) / (b : ℝ) ^ (2 * (j + k + 2).factorial) := by
      have htr := binaryLiouvilleGapSeries_summable hb (fun _ ↦ true)
      have hs := (summable_nat_add_iff (k + 1)).mpr htr
      refine hs.congr fun j ↦ ?_
      simp [show j + (k + 1) + 1 = j + k + 2 by omega]
    have hnonneg : 0 ≤ binaryLiouvilleGapSeries b ε - (a : ℝ) / ((qN : ℤ) : ℝ) := by
      rw [hdiff]
      exact tsum_nonneg fun j ↦ by split_ifs <;> positivity
    rw [abs_of_nonneg hnonneg, hdiff]
    have htail_le :
        (∑' j : ℕ, (if ε (j + (k + 1)) then (2 : ℝ) else 1) /
          (b : ℝ) ^ (2 * (j + k + 2).factorial)) ≤
        (8 / 3 : ℝ) / (b : ℝ) ^ (2 * (k + 2).factorial) := by
      calc (∑' j : ℕ, (if ε (j + (k + 1)) then (2 : ℝ) else 1) /
              (b : ℝ) ^ (2 * (j + k + 2).factorial))
          ≤ ∑' j : ℕ, (2 : ℝ) / (b : ℝ) ^ (2 * (j + k + 2).factorial) := by
            refine hsum_tail.tsum_le_tsum (fun j ↦ ?_) hsum_two
            split_ifs
            · exact le_rfl
            · gcongr; norm_num
        _ ≤ (4 / 3 : ℝ) * 2 / (b : ℝ) ^ (2 * (k + 2).factorial) :=
            binaryGap_tail_le hb 2 (by norm_num) k
        _ = (8 / 3 : ℝ) / (b : ℝ) ^ (2 * (k + 2).factorial) := by ring
    have hexp_eq : 2 * (k + 2).factorial =
        2 * (k + 1).factorial * n + 6 * (k + 1).factorial := by
      have hfac_eq : (k + 2).factorial = (k + 2) * (k + 1).factorial :=
        Nat.factorial_succ (k + 1)
      rw [hfac_eq]
      dsimp [k]
      ring
    have hfac2 : 2 ≤ (k + 1).factorial := by
      have : 2 ≤ k + 1 := by omega
      exact this.trans (Nat.self_le_factorial (k + 1))
    have h6ge : 12 ≤ 6 * (k + 1).factorial := by omega
    have hbig : (8 / 3 : ℝ) < (b : ℝ) ^ (6 * (k + 1).factorial) := by
      have h1 : (2 : ℝ) ^ 12 ≤ (b : ℝ) ^ (6 * (k + 1).factorial) :=
        calc (2 : ℝ) ^ 12 ≤ (2 : ℝ) ^ (6 * (k + 1).factorial) :=
              pow_le_pow_right₀ (by norm_num) h6ge
          _ ≤ (b : ℝ) ^ (6 * (k + 1).factorial) :=
              pow_le_pow_left₀ (by norm_num) hbR _
      linarith [show (2 : ℝ) ^ 12 = 4096 by norm_num]
    have hqn_eq : (((qN : ℤ) : ℝ)) ^ n = (b : ℝ) ^ (2 * (k + 1).factorial * n) := by
      push_cast [qN]
      rw [← pow_mul]
    rw [hqn_eq]
    calc (∑' j : ℕ, (if ε (j + (k + 1)) then (2 : ℝ) else 1) /
            (b : ℝ) ^ (2 * (j + k + 2).factorial))
        ≤ (8 / 3 : ℝ) / (b : ℝ) ^ (2 * (k + 2).factorial) := htail_le
      _ < (b : ℝ) ^ (6 * (k + 1).factorial) / (b : ℝ) ^ (2 * (k + 2).factorial) := by
          exact div_lt_div_of_pos_right hbig (pow_pos (by linarith) _)
      _ = 1 / (b : ℝ) ^ (2 * (k + 1).factorial * n) := by
          rw [hexp_eq, pow_add]
          have hbne : (b : ℝ) ≠ 0 := by linarith
          field_simp [hbne]

/-- Every generalized binary-digit gap series `binaryLiouvilleGapSeries b ε` (`2 ≤ b`) has
infinite irrationality exponent. -/
theorem binaryLiouvilleGapSeries_irrationalityExponent_eq_top {b : ℕ} (hb : 2 ≤ b)
    (ε : ℕ → Bool) :
    TauCeti.irrationalityExponent (binaryLiouvilleGapSeries b ε) = ⊤ :=
  (TauCeti.irrationalityExponent_eq_top_iff _).mpr (binaryLiouvilleGapSeries_liouville hb ε)

/-- Every generalized binary-digit gap series `binaryLiouvilleGapSeries b ε` (`2 ≤ b`) is
transcendental over `ℚ`. -/
theorem binaryLiouvilleGapSeries_transcendental {b : ℕ} (hb : 2 ≤ b) (ε : ℕ → Bool) :
    Transcendental ℚ (binaryLiouvilleGapSeries b ε) := by
  intro halg
  exact (binaryLiouvilleGapSeries_liouville hb ε).transcendental
    ⟨TauCeti.primitiveMinpoly _, TauCeti.primitiveMinpoly_ne_zero _,
      TauCeti.aeval_primitiveMinpoly halg⟩

/-- Strict lexicographic monotonicity of `binaryLiouvilleGapSeries b`: if two binary sequences
agree below index `k` with `ε₁ k = false` and `ε₂ k = true`, then
`binaryLiouvilleGapSeries b ε₁ < binaryLiouvilleGapSeries b ε₂`. -/
theorem binaryLiouvilleGapSeries_lt_of_first_diff {b : ℕ} (hb : 2 ≤ b)
    {ε₁ ε₂ : ℕ → Bool} {k : ℕ} (hagree : ∀ j < k, ε₁ j = ε₂ j)
    (h1 : ε₁ k = false) (h2 : ε₂ k = true) :
    binaryLiouvilleGapSeries b ε₁ < binaryLiouvilleGapSeries b ε₂ := by
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hsum1 := binaryLiouvilleGapSeries_summable hb ε₁
  have hsum2 := binaryLiouvilleGapSeries_summable hb ε₂
  rw [binaryLiouvilleGapSeries_eq, binaryLiouvilleGapSeries_eq,
    ← hsum1.sum_add_tsum_nat_add (k + 1), ← hsum2.sum_add_tsum_nat_add (k + 1)]
  -- Step 1: The `(k + 1)`-term prefix difference equals `1 / b ^ (2 * (k + 1)!)`.
  have hprefix :
      (∑ j ∈ Finset.range (k + 1),
        (if ε₂ j then (2 : ℝ) else 1) / (b : ℝ) ^ (2 * (j + 1).factorial)) -
      (∑ j ∈ Finset.range (k + 1),
        (if ε₁ j then (2 : ℝ) else 1) / (b : ℝ) ^ (2 * (j + 1).factorial)) =
      1 / (b : ℝ) ^ (2 * (k + 1).factorial) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hsame :
        (∑ j ∈ Finset.range k,
          (if ε₂ j then (2 : ℝ) else 1) / (b : ℝ) ^ (2 * (j + 1).factorial)) =
        (∑ j ∈ Finset.range k,
          (if ε₁ j then (2 : ℝ) else 1) / (b : ℝ) ^ (2 * (j + 1).factorial)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hagree j (Finset.mem_range.mp hj)]
    rw [hsame, h1, h2]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  -- Step 2: Bound the remaining tail difference above by `(4 / 3) / b ^ (2 * (k + 2)!)`.
  have htail1 :
      (∑' j : ℕ, (if ε₁ (j + (k + 1)) then (2 : ℝ) else 1) /
        (b : ℝ) ^ (2 * (j + (k + 1) + 1).factorial)) -
      (∑' j : ℕ, (if ε₂ (j + (k + 1)) then (2 : ℝ) else 1) /
        (b : ℝ) ^ (2 * (j + (k + 1) + 1).factorial)) ≤
      (4 / 3 : ℝ) / (b : ℝ) ^ (2 * (k + 2).factorial) := by
    have hs1 := (summable_nat_add_iff (k + 1)).mpr hsum1
    have hs2 := (summable_nat_add_iff (k + 1)).mpr hsum2
    rw [← hs1.tsum_sub hs2]
    have hsum_one : Summable fun j : ℕ ↦ (1 : ℝ) / (b : ℝ) ^ (2 * (j + k + 2).factorial) := by
      have hfl := binaryLiouvilleGapSeries_summable hb (fun _ ↦ false)
      have hs := (summable_nat_add_iff (k + 1)).mpr hfl
      refine hs.congr fun j ↦ ?_
      simp [show j + (k + 1) + 1 = j + k + 2 by omega]
    have hle_j : ∀ j : ℕ,
        ((if ε₁ (j + (k + 1)) then (2 : ℝ) else 1) /
            (b : ℝ) ^ (2 * (j + (k + 1) + 1).factorial) -
          (if ε₂ (j + (k + 1)) then (2 : ℝ) else 1) /
            (b : ℝ) ^ (2 * (j + (k + 1) + 1).factorial)) ≤
        (1 : ℝ) / (b : ℝ) ^ (2 * (j + k + 2).factorial) := by
      intro j
      rw [show j + (k + 1) + 1 = j + k + 2 by omega, ← sub_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      split_ifs <;> norm_num
    calc (∑' j : ℕ, ((if ε₁ (j + (k + 1)) then (2 : ℝ) else 1) /
              (b : ℝ) ^ (2 * (j + (k + 1) + 1).factorial) -
            (if ε₂ (j + (k + 1)) then (2 : ℝ) else 1) /
              (b : ℝ) ^ (2 * (j + (k + 1) + 1).factorial)))
        ≤ ∑' j : ℕ, (1 : ℝ) / (b : ℝ) ^ (2 * (j + k + 2).factorial) :=
          (hs1.sub hs2).tsum_le_tsum hle_j hsum_one
      _ ≤ (4 / 3 : ℝ) * 1 / (b : ℝ) ^ (2 * (k + 2).factorial) :=
          binaryGap_tail_le hb 1 zero_le_one k
      _ = (4 / 3 : ℝ) / (b : ℝ) ^ (2 * (k + 2).factorial) := by ring
  -- Step 3: Compare `(4 / 3) / b ^ (2 * (k + 2)!) < 1 / b ^ (2 * (k + 1)!)`.
  have hstrict : (4 / 3 : ℝ) / (b : ℝ) ^ (2 * (k + 2).factorial) <
      1 / (b : ℝ) ^ (2 * (k + 1).factorial) := by
    have hfac_ge : 2 * (k + 1).factorial + 2 ≤ 2 * (k + 2).factorial := by
      have h1 : 1 ≤ (k + 1).factorial := Nat.factorial_pos _
      have hfac_eq : (k + 2).factorial = (k + 2) * (k + 1).factorial :=
        Nat.factorial_succ (k + 1)
      rw [hfac_eq]
      nlinarith
    have hpow : (b : ℝ) ^ (2 * (k + 1).factorial) * (b : ℝ) ^ 2 ≤
        (b : ℝ) ^ (2 * (k + 2).factorial) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by linarith) hfac_ge
    have h4 : (4 : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
    have hcmp : (4 / 3 : ℝ) * (b : ℝ) ^ (2 * (k + 1).factorial) <
        (b : ℝ) ^ (2 * (k + 2).factorial) := by
      have hpos : (0 : ℝ) < (b : ℝ) ^ (2 * (k + 1).factorial) := pow_pos (by linarith) _
      nlinarith
    rw [div_lt_div_iff₀ (pow_pos (by linarith) _) (pow_pos (by linarith) _)]
    linarith
  linarith

/-- For every base `b ≥ 2`, the map `ε ↦ binaryLiouvilleGapSeries b ε` is injective on all
binary sequences `ℕ → Bool`. -/
theorem binaryLiouvilleGapSeries_injective {b : ℕ} (hb : 2 ≤ b) :
    Function.Injective (binaryLiouvilleGapSeries b) := by
  classical
  intro ε₁ ε₂ heq
  by_contra hne
  have hex : ∃ n : ℕ, ε₁ n ≠ ε₂ n := Function.ne_iff.mp hne
  set k : ℕ := Nat.find hex
  have hk_ne : ε₁ k ≠ ε₂ k := Nat.find_spec hex
  have hagree : ∀ j < k, ε₁ j = ε₂ j := fun j hj ↦
    not_not.mp (Nat.find_min hex hj)
  cases h1 : ε₁ k <;> cases h2 : ε₂ k
  · exact hk_ne (h1.trans h2.symm)
  · exact (binaryLiouvilleGapSeries_lt_of_first_diff hb hagree h1 h2).ne heq
  · exact (binaryLiouvilleGapSeries_lt_of_first_diff hb (fun j hj ↦ (hagree j hj).symm) h2 h1).ne
      heq.symm
  · exact hk_ne (h1.trans h2.symm)

private lemma not_countable_nat_to_bool : ¬ Countable (ℕ → Bool) := by
  intro h
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf (fun k ↦ !(f k k))
  have hdiag : f n n = !(f n n) := congrFun hn n
  cases hval : f n n <;> simp [hval] at hdiag

/-- For every base `b ≥ 2`, the range of `binaryLiouvilleGapSeries b` is uncountable. -/
theorem uncountable_range_binaryLiouvilleGapSeries {b : ℕ} (hb : 2 ≤ b) :
    ¬ Set.Countable (Set.range (binaryLiouvilleGapSeries b)) := by
  intro hcnt
  have : Countable (Set.range (binaryLiouvilleGapSeries b)) := hcnt.to_subtype
  have hinj : Function.Injective
      (fun ε : ℕ → Bool ↦ (⟨binaryLiouvilleGapSeries b ε, ⟨ε, rfl⟩⟩ :
        Set.range (binaryLiouvilleGapSeries b))) := fun _ _ h ↦
    binaryLiouvilleGapSeries_injective hb (congrArg Subtype.val h)
  exact not_countable_nat_to_bool hinj.countable

/-- The set of real Liouville numbers is uncountable, witnessed explicitly by the injective
family `binaryLiouvilleGapSeries 2`. -/
theorem uncountable_liouvilleNumbers_gapSeries :
    ¬ Set.Countable {x : ℝ | Liouville x} := by
  intro hcnt
  have hsub : Set.range (binaryLiouvilleGapSeries 2) ⊆ {x : ℝ | Liouville x} := by
    rintro x ⟨ε, rfl⟩
    exact binaryLiouvilleGapSeries_liouville (by norm_num) ε
  exact uncountable_range_binaryLiouvilleGapSeries (by norm_num) (hcnt.mono hsub)

/-- The set of real numbers of infinite irrationality exponent is uncountable. -/
theorem uncountable_irrationalityExponent_eq_top :
    ¬ Set.Countable {x : ℝ | TauCeti.irrationalityExponent x = ⊤} := by
  have heq : {x : ℝ | TauCeti.irrationalityExponent x = ⊤} = {x : ℝ | Liouville x} := by
    ext x
    exact TauCeti.irrationalityExponent_eq_top_iff x
  rw [heq]
  exact uncountable_liouvilleNumbers_gapSeries

/-- Cantor cardinality deduction of transcendence on the gap-series family: because the algebraic
reals over `ℚ` are countable (`Algebraic.countable`) while the range of
`binaryLiouvilleGapSeries b` is uncountable, there exists a transcendental element in the range. -/
theorem exists_transcendental_in_range_binaryLiouvilleGapSeries {b : ℕ} (hb : 2 ≤ b) :
    ∃ x ∈ Set.range (binaryLiouvilleGapSeries b), ¬ IsAlgebraic ℚ x := by
  by_contra h
  push Not at h
  have hsub : Set.range (binaryLiouvilleGapSeries b) ⊆ {x : ℝ | IsAlgebraic ℚ x} := h
  exact uncountable_range_binaryLiouvilleGapSeries hb ((Algebraic.countable ℚ ℝ).mono hsub)

/-! ### Part 2: Transcendence of Lacunary Gap Series at Algebraic Points -/

private lemma strictMono_add_le {e : ℕ → ℕ} (he : StrictMono e) (n j : ℕ) :
    e n + j ≤ e (j + n) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hlt : e (j + n) < e (j + 1 + n) := he (by omega)
    omega

private lemma house_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, IsAlgebraic ℚ (f i)) :
    TauCeti.house (∑ i ∈ s, f i) ≤ ∑ i ∈ s, TauCeti.house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [TauCeti.house_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_alg : IsAlgebraic ℚ (f a) := hf a (Finset.mem_insert_self a s)
    have hs_alg : ∀ i ∈ s, IsAlgebraic ℚ (f i) := fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi)
    have hsum_alg : IsAlgebraic ℚ (∑ i ∈ s, f i) := by
      have hint : IsIntegral ℚ (∑ i ∈ s, f i) :=
        IsIntegral.sum f fun i hi ↦ (hs_alg i hi).isIntegral
      exact hint.isAlgebraic
    exact (TauCeti.house_add_le ha_alg hsum_alg).trans (by gcongr; exact ih hs_alg)

private lemma nat_succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    omega

private lemma partialSum_algebraic_and_degree_le {α : ℂ} (hα : IsAlgebraic ℚ α)
    (c : ℕ → ℤ) (e : ℕ → ℕ) (K : ℕ) :
    IsAlgebraic ℚ (∑ k ∈ Finset.range (K + 1), (c k : ℂ) * α ^ e k) ∧
      (minpoly ℚ (∑ k ∈ Finset.range (K + 1), (c k : ℂ) * α ^ e k)).natDegree ≤
        (minpoly ℚ α).natDegree := by
  set S : ℂ := ∑ k ∈ Finset.range (K + 1), (c k : ℂ) * α ^ e k
  have hS_int : IsIntegral ℚ S := by
    refine IsIntegral.sum (fun k ↦ (c k : ℂ) * α ^ e k) fun k _ ↦ ?_
    exact (isIntegral_intCast (c k)).mul (hα.isIntegral.pow (e k))
  have hS_alg : IsAlgebraic ℚ S := hS_int.isAlgebraic
  refine ⟨hS_alg, ?_⟩
  set L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {α}
  have hα_mem : α ∈ L := IntermediateField.mem_adjoin_simple_self ℚ α
  have hS_mem : S ∈ L := by
    refine sum_mem fun k _ ↦ ?_
    exact mul_mem (intCast_mem L (c k)) (pow_mem hα_mem (e k))
  have hle_field : IntermediateField.adjoin ℚ {S} ≤ L :=
    IntermediateField.adjoin_simple_le_iff.mpr hS_mem
  have : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hα.isIntegral
  have hfin_le : Module.finrank ℚ (IntermediateField.adjoin ℚ {S}) ≤ Module.finrank ℚ L :=
    Submodule.finrank_mono (show (IntermediateField.adjoin ℚ {S}).toSubmodule ≤ L.toSubmodule
      from hle_field)
  rw [IntermediateField.adjoin.finrank hS_int,
    IntermediateField.adjoin.finrank hα.isIntegral] at hfin_le
  exact hfin_le

private lemma partialSum_mahlerMeasure_le {α : ℂ} (hα : IsAlgebraic ℚ α)
    {c : ℕ → ℤ} {C : ℕ} (hc : ∀ k, (c k).natAbs ≤ C)
    {e : ℕ → ℕ} (he : StrictMono e) {K : ℕ} (hK : 1 ≤ e K) :
    TauCeti.mahlerMeasure (∑ k ∈ Finset.range (K + 1), (c k : ℂ) * α ^ e k) ≤
      (((Algebra.natDenominator α : ℝ) *
        (2 * max 1 (C : ℝ) * max 1 (TauCeti.house α))) ^ (minpoly ℚ α).natDegree) ^ e K := by
  set S : ℂ := ∑ k ∈ Finset.range (K + 1), (c k : ℂ) * α ^ e k
  set dα : ℕ := (minpoly ℚ α).natDegree
  set D : ℕ := Algebra.natDenominator α
  have hdeg_le : (minpoly ℚ S).natDegree ≤ dα :=
    (partialSum_algebraic_and_degree_le hα c e K).2
  have hD_pos : 0 < D := natDenominator_pos_of_isAlgebraic hα
  have hDint : IsIntegral ℤ (D • α) := Algebra.isIntegral_natDenominator_smul α
  have hclear : IsIntegral ℤ ((D ^ e K) • S) := by
    have hrew : (D ^ e K) • S = ∑ k ∈ Finset.range (K + 1),
        (c k : ℂ) * ((D : ℂ) ^ (e K - e k)) * ((D • α) ^ e k) := by
      rw [nsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have he_le : e k ≤ e K := he.monotone hkK
      rw [nsmul_eq_mul, mul_pow, Nat.cast_pow]
      have hsplit : (D : ℂ) ^ e K = (D : ℂ) ^ (e K - e k) * (D : ℂ) ^ e k := by
        rw [← pow_add, Nat.sub_add_cancel he_le]
      rw [hsplit]
      ring
    rw [hrew]
    refine IsIntegral.sum (fun k ↦ (c k : ℂ) * ((D : ℂ) ^ (e K - e k)) * ((D • α) ^ e k))
      fun k _ ↦ ?_
    exact ((isIntegral_intCast (c k)).mul ((isIntegral_natCast D).pow _)).mul (hDint.pow (e k))
  have hdvd : Algebra.natDenominator S ∣ D ^ e K :=
    (Algebra.natDenominator_dvd_iff).mpr hclear
  have hden_le : Algebra.natDenominator S ≤ D ^ e K :=
    Nat.le_of_dvd (pow_pos hD_pos (e K)) hdvd
  have hlc_le : ((TauCeti.primitiveMinpoly S).leadingCoeff : ℝ) ≤ (D : ℝ) ^ (e K * dα) := by
    have h1 := TauCeti.leadingCoeff_primitiveMinpoly_le_natDenominator_pow S
    have h1R : ((TauCeti.primitiveMinpoly S).leadingCoeff : ℝ) ≤
        (Algebra.natDenominator S : ℝ) ^ (minpoly ℚ S).natDegree := by
      exact_mod_cast h1
    have h2 : (Algebra.natDenominator S : ℝ) ^ (minpoly ℚ S).natDegree ≤
        ((D : ℝ) ^ e K) ^ (minpoly ℚ S).natDegree := by
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
      exact_mod_cast hden_le
    have h3 : ((D : ℝ) ^ e K) ^ (minpoly ℚ S).natDegree ≤ ((D : ℝ) ^ e K) ^ dα := by
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
      exact pow_le_pow_right₀ (one_le_pow₀ hD1) hdeg_le
    calc ((TauCeti.primitiveMinpoly S).leadingCoeff : ℝ)
        ≤ ((D : ℝ) ^ e K) ^ (minpoly ℚ S).natDegree := h1R.trans h2
      _ ≤ ((D : ℝ) ^ e K) ^ dα := h3
      _ = (D : ℝ) ^ (e K * dα) := by rw [← pow_mul]
  have hhouse_le : max 1 (TauCeti.house S) ≤
      (2 * max 1 (C : ℝ) * max 1 (TauCeti.house α)) ^ e K := by
    have hC1 : (1 : ℝ) ≤ max 1 (C : ℝ) := le_max_left 1 _
    have hH1 : (1 : ℝ) ≤ max 1 (TauCeti.house α) := le_max_left 1 _
    have hB1 : (1 : ℝ) ≤ 2 * max 1 (C : ℝ) * max 1 (TauCeti.house α) := by nlinarith
    have hterm_alg : ∀ k ∈ Finset.range (K + 1), IsAlgebraic ℚ ((c k : ℂ) * α ^ e k) := by
      intro k _
      exact ((isIntegral_intCast (c k)).mul (hα.isIntegral.pow (e k))).isAlgebraic
    have hsum_h := house_finset_sum_le (Finset.range (K + 1))
      (fun k ↦ (c k : ℂ) * α ^ e k) hterm_alg
    have hterm_le : ∀ k ∈ Finset.range (K + 1),
        TauCeti.house ((c k : ℂ) * α ^ e k) ≤
          max 1 (C : ℝ) * (max 1 (TauCeti.house α)) ^ e K := by
      intro k hk
      have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have he_le : e k ≤ e K := he.monotone hkK
      have hmul := TauCeti.house_mul_le (isIntegral_intCast (R := ℚ) (B := ℂ) (c k)).isAlgebraic
        (hα.isIntegral.pow (e k)).isAlgebraic
      rw [TauCeti.house_intCast, TauCeti.house_pow] at hmul
      have hc_le : |(c k : ℝ)| ≤ max 1 (C : ℝ) :=
        (abs_intCast_le_of_natAbs_le (hc k)).trans (le_max_right 1 _)
      have hpow_le : TauCeti.house α ^ e k ≤ (max 1 (TauCeti.house α)) ^ e K := by
        calc TauCeti.house α ^ e k
            ≤ (max 1 (TauCeti.house α)) ^ e k :=
              pow_le_pow_left₀ (TauCeti.house_nonneg α) (le_max_right 1 _) _
          _ ≤ (max 1 (TauCeti.house α)) ^ e K :=
              pow_le_pow_right₀ hH1 he_le
      exact hmul.trans (mul_le_mul hc_le hpow_le (pow_nonneg (TauCeti.house_nonneg α) _)
        (by linarith))
    have hS_h : TauCeti.house S ≤
        ((K + 1 : ℕ) : ℝ) * (max 1 (C : ℝ) * (max 1 (TauCeti.house α)) ^ e K) := by
      calc TauCeti.house S
          ≤ ∑ k ∈ Finset.range (K + 1), TauCeti.house ((c k : ℂ) * α ^ e k) := hsum_h
        _ ≤ ∑ _k ∈ Finset.range (K + 1),
              (max 1 (C : ℝ) * (max 1 (TauCeti.house α)) ^ e K) := Finset.sum_le_sum hterm_le
        _ = ((K + 1 : ℕ) : ℝ) * (max 1 (C : ℝ) * (max 1 (TauCeti.house α)) ^ e K) := by
            simp
    have hK_pow : ((K + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e K := by
      have hKe : K ≤ e K := he.id_le K
      have hnat : K + 1 ≤ 2 ^ e K := (Nat.add_le_add_right hKe 1).trans (nat_succ_le_two_pow (e K))
      exact_mod_cast hnat
    have hC_pow : max 1 (C : ℝ) ≤ (max 1 (C : ℝ)) ^ e K :=
      le_self_pow₀ hC1 (by omega)
    have hS_final : TauCeti.house S ≤
        (2 * max 1 (C : ℝ) * max 1 (TauCeti.house α)) ^ e K := by
      calc TauCeti.house S
          ≤ ((K + 1 : ℕ) : ℝ) * (max 1 (C : ℝ) * (max 1 (TauCeti.house α)) ^ e K) := hS_h
        _ ≤ (2 : ℝ) ^ e K * ((max 1 (C : ℝ)) ^ e K * (max 1 (TauCeti.house α)) ^ e K) := by
            gcongr
        _ = (2 * max 1 (C : ℝ) * max 1 (TauCeti.house α)) ^ e K := by
            rw [mul_pow, mul_pow]
            ring
    exact max_le (one_le_pow₀ hB1) hS_final
  have hM := TauCeti.mahlerMeasure_le_leadingCoeff_mul_max_one_house_pow S
  have hB1 : (1 : ℝ) ≤ 2 * max 1 (C : ℝ) * max 1 (TauCeti.house α) := by
    have : (1 : ℝ) ≤ max 1 (C : ℝ) := le_max_left 1 _
    have : (1 : ℝ) ≤ max 1 (TauCeti.house α) := le_max_left 1 _
    nlinarith
  have hhouse_pow :
      (max 1 (TauCeti.house S)) ^ (minpoly ℚ S).natDegree ≤
        ((2 * max 1 (C : ℝ) * max 1 (TauCeti.house α)) ^ e K) ^ dα := by
    calc (max 1 (TauCeti.house S)) ^ (minpoly ℚ S).natDegree
        ≤ ((2 * max 1 (C : ℝ) * max 1 (TauCeti.house α)) ^ e K) ^ (minpoly ℚ S).natDegree :=
          pow_le_pow_left₀ (by positivity) hhouse_le _
      _ ≤ ((2 * max 1 (C : ℝ) * max 1 (TauCeti.house α)) ^ e K) ^ dα :=
          pow_le_pow_right₀ (one_le_pow₀ hB1) hdeg_le
  calc TauCeti.mahlerMeasure S
      ≤ ((TauCeti.primitiveMinpoly S).leadingCoeff : ℝ) *
          (max 1 (TauCeti.house S)) ^ (minpoly ℚ S).natDegree := hM
    _ ≤ (D : ℝ) ^ (e K * dα) *
          ((2 * max 1 (C : ℝ) * max 1 (TauCeti.house α)) ^ e K) ^ dα := by
        exact mul_le_mul hlc_le hhouse_pow (by positivity) (by positivity)
    _ = (D : ℝ) ^ (e K * dα) *
          (2 * max 1 (C : ℝ) * max 1 (TauCeti.house α)) ^ (e K * dα) := by
        rw [← pow_mul]
    _ = ((D : ℝ) * (2 * max 1 (C : ℝ) * max 1 (TauCeti.house α))) ^ (dα * e K) := by
        rw [← mul_pow, mul_comm (e K) dα]
    _ = (((D : ℝ) * (2 * max 1 (C : ℝ) * max 1 (TauCeti.house α))) ^ dα) ^ e K := by
        rw [pow_mul]

private lemma summable_lacunaryGapSeries_norm {𝕜 : Type*} [RCLike 𝕜]
    {α : 𝕜} (hα_lt : ‖α‖ < 1) {c : ℕ → ℤ} {C : ℕ} (hc : ∀ k, (c k).natAbs ≤ C)
    {e : ℕ → ℕ} (he : ∀ k, k ≤ e k) :
    Summable fun k : ℕ ↦ ‖(c k : 𝕜) * α ^ e k‖ := by
  have hgeom : Summable fun k : ℕ ↦ (C : ℝ) * ‖α‖ ^ k :=
    (summable_geometric_of_lt_one (norm_nonneg α) hα_lt).mul_left (C : ℝ)
  refine Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hgeom
  rw [norm_mul, show (c k : 𝕜) = ((c k : ℝ) : 𝕜) by simp, RCLike.norm_ofReal, norm_pow]
  have hpow_le : ‖α‖ ^ e k ≤ ‖α‖ ^ k :=
    pow_le_pow_of_le_one (norm_nonneg α) hα_lt.le (he k)
  exact mul_le_mul (abs_intCast_le_of_natAbs_le (hc k)) hpow_le
    (pow_nonneg (norm_nonneg α) _) (Nat.cast_nonneg C)

private lemma lacunaryGapSeries_rem_norm_le {α : ℂ} (hα_lt : ‖α‖ < 1)
    {c : ℕ → ℤ} {C G K : ℕ} (hc : ∀ k, (c k).natAbs ≤ C)
    {e : ℕ → ℕ} (he_mono : StrictMono e) (hG_sub : e (K + 1) + G ≤ e (K + 2))
    (hG : ((C : ℝ) / (1 - ‖α‖)) * ‖α‖ ^ G < 1 / 2)
    (hsum_norm : Summable fun k : ℕ ↦ ‖(c k : ℂ) * α ^ e k‖) :
    ‖∑' j : ℕ, (c (j + (K + 2)) : ℂ) * α ^ e (j + (K + 2))‖ ≤
      (1 / 2 : ℝ) * ‖α‖ ^ e (K + 1) := by
  have hsum_rem_norm : Summable fun j : ℕ ↦ ‖(c (j + (K + 2)) : ℂ) * α ^ e (j + (K + 2))‖ :=
    (summable_nat_add_iff (K + 2)).mpr hsum_norm
  have hgeom : Summable fun j : ℕ ↦ ((C : ℝ) * ‖α‖ ^ e (K + 2)) * ‖α‖ ^ j :=
    (summable_geometric_of_lt_one (norm_nonneg α) hα_lt).mul_left _
  have hle_j : ∀ j : ℕ, ‖(c (j + (K + 2)) : ℂ) * α ^ e (j + (K + 2))‖ ≤
      ((C : ℝ) * ‖α‖ ^ e (K + 2)) * ‖α‖ ^ j := by
    intro j
    rw [norm_mul, Complex.norm_intCast, norm_pow, mul_assoc, ← pow_add]
    have hpow_le : ‖α‖ ^ e (j + (K + 2)) ≤ ‖α‖ ^ (e (K + 2) + j) :=
      pow_le_pow_of_le_one (norm_nonneg α) hα_lt.le (strictMono_add_le he_mono (K + 2) j)
    exact mul_le_mul (abs_intCast_le_of_natAbs_le (hc _)) hpow_le
      (pow_nonneg (norm_nonneg α) _) (Nat.cast_nonneg C)
  have hnorm_le := (norm_tsum_le_tsum_norm hsum_rem_norm).trans
    (hsum_rem_norm.tsum_le_tsum hle_j hgeom)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg α) hα_lt] at hnorm_le
  have hpowG : ‖α‖ ^ e (K + 2) ≤ ‖α‖ ^ (e (K + 1) + G) :=
    pow_le_pow_of_le_one (norm_nonneg α) hα_lt.le hG_sub
  calc ‖∑' j : ℕ, (c (j + (K + 2)) : ℂ) * α ^ e (j + (K + 2))‖
      ≤ (C : ℝ) * ‖α‖ ^ e (K + 2) * (1 - ‖α‖)⁻¹ := hnorm_le
    _ ≤ (C : ℝ) * ‖α‖ ^ (e (K + 1) + G) * (1 - ‖α‖)⁻¹ := by
        have h1m : 0 < 1 - ‖α‖ := sub_pos.mpr hα_lt
        gcongr
    _ = (((C : ℝ) / (1 - ‖α‖)) * ‖α‖ ^ G) * ‖α‖ ^ e (K + 1) := by
        rw [pow_add, div_eq_mul_inv]; ring
    _ ≤ (1 / 2 : ℝ) * ‖α‖ ^ e (K + 1) :=
        mul_le_mul_of_nonneg_right hG.le (pow_nonneg (norm_nonneg α) _)

private lemma lacunaryGapSeries_diff_lower_of_sep {ξ S : ℂ}
    (hξ_alg : IsAlgebraic ℚ ξ) (hS_alg : IsAlgebraic ℚ S) (hne : ξ ≠ S)
    {dα : ℕ} {B₁ : ℝ} (hB₁_pos : 0 < B₁) {eK : ℕ}
    (hS_deg : (minpoly ℚ S).natDegree ≤ dα)
    (hM_S : TauCeti.mahlerMeasure S ≤ B₁ ^ eK) :
    ((2 : ℝ) ^ ((minpoly ℚ ξ).natDegree * dα))⁻¹ *
        ((minpoly ℚ ξ).natDegree : ℝ) ^ (-((((minpoly ℚ ξ).natDegree : ℝ) + 2) / 2)) *
        (TauCeti.mahlerMeasure ξ ^ dα)⁻¹ * ((B₁ ^ (minpoly ℚ ξ).natDegree) ^ eK)⁻¹ ≤
      ‖ξ - S‖ := by
  set dξ : ℕ := (minpoly ℚ ξ).natDegree
  have hMS_pos : 0 < TauCeti.mahlerMeasure S :=
    zero_lt_one.trans_le (TauCeti.one_le_mahlerMeasure S)
  have hMξ_pos : 0 < TauCeti.mahlerMeasure ξ :=
    zero_lt_one.trans_le (TauCeti.one_le_mahlerMeasure ξ)
  have hsep := algebraicDiff_liouvilleHeight_lowerBound hξ_alg hS_alg hne
  have h2_le : (2 : ℝ) ^ (dξ * (minpoly ℚ S).natDegree) ≤ (2 : ℝ) ^ (dξ * dα) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left dξ hS_deg)
  have hMξ_le : TauCeti.mahlerMeasure ξ ^ (minpoly ℚ S).natDegree ≤
      TauCeti.mahlerMeasure ξ ^ dα :=
    pow_le_pow_right₀ (TauCeti.one_le_mahlerMeasure ξ) hS_deg
  have hMS_le : TauCeti.mahlerMeasure S ^ dξ ≤ (B₁ ^ dξ) ^ eK := by
    calc TauCeti.mahlerMeasure S ^ dξ
        ≤ (B₁ ^ eK) ^ dξ := pow_le_pow_left₀ hMS_pos.le hM_S dξ
      _ = B₁ ^ (eK * dξ) := by rw [← pow_mul]
      _ = (B₁ ^ dξ) ^ eK := by rw [mul_comm eK dξ, pow_mul]
  have hinv2 : ((2 : ℝ) ^ (dξ * dα))⁻¹ ≤ ((2 : ℝ) ^ (dξ * (minpoly ℚ S).natDegree))⁻¹ :=
    inv_anti₀ (by positivity) h2_le
  have hinvM : (TauCeti.mahlerMeasure ξ ^ dα * (B₁ ^ dξ) ^ eK)⁻¹ ≤
      (TauCeti.mahlerMeasure ξ ^ (minpoly ℚ S).natDegree * TauCeti.mahlerMeasure S ^ dξ)⁻¹ :=
    inv_anti₀ (by positivity) (mul_le_mul hMξ_le hMS_le (by positivity) (by positivity))
  have h1max : (1 : ℝ) ≤ max 1 (max ‖ξ‖ ‖S‖) := le_max_left 1 _
  have hrpow_nn : 0 ≤ (dξ : ℝ) ^ (-(((dξ : ℝ) + 2) / 2)) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hprod_nn : 0 ≤ ((2 : ℝ) ^ (dξ * (minpoly ℚ S).natDegree))⁻¹ *
      (dξ : ℝ) ^ (-(((dξ : ℝ) + 2) / 2)) *
      (TauCeti.mahlerMeasure ξ ^ (minpoly ℚ S).natDegree *
        TauCeti.mahlerMeasure S ^ dξ)⁻¹ := by positivity
  calc ((2 : ℝ) ^ (dξ * dα))⁻¹ * (dξ : ℝ) ^ (-(((dξ : ℝ) + 2) / 2)) *
        (TauCeti.mahlerMeasure ξ ^ dα)⁻¹ * ((B₁ ^ dξ) ^ eK)⁻¹
      = ((2 : ℝ) ^ (dξ * dα))⁻¹ * (dξ : ℝ) ^ (-(((dξ : ℝ) + 2) / 2)) *
          (TauCeti.mahlerMeasure ξ ^ dα * (B₁ ^ dξ) ^ eK)⁻¹ * 1 := by rw [mul_inv]; ring
    _ ≤ ((2 : ℝ) ^ (dξ * (minpoly ℚ S).natDegree))⁻¹ *
          (dξ : ℝ) ^ (-(((dξ : ℝ) + 2) / 2)) *
          (TauCeti.mahlerMeasure ξ ^ (minpoly ℚ S).natDegree *
            TauCeti.mahlerMeasure S ^ dξ)⁻¹ * max 1 (max ‖ξ‖ ‖S‖) := by gcongr
    _ ≤ ‖ξ - S‖ := hsep

/-- Transcendence of lacunary power series evaluated at nonzero algebraic complex numbers in
the open unit disk: if $\alpha \in \mathbb{C}$ is algebraic over $\mathbb{Q}$ with
$0 < |\alpha| < 1$, $c : \mathbb{N} \to \mathbb{Z}$ is bounded and eventually nonzero, and
$e : \mathbb{N} \to \mathbb{N}$ is strictly increasing with $e(k + 1) / e(k) \to +\infty$, then
$\sum_{k=0}^{\infty} c_k \alpha^{e(k)}$ is transcendental over $\mathbb{Q}$. -/
theorem lacunaryGapSeries_algebraicEval_transcendental_complex {α : ℂ}
    (hα_alg : IsAlgebraic ℚ α) (hα_pos : 0 < ‖α‖) (hα_lt : ‖α‖ < 1)
    {c : ℕ → ℤ} (hc_bdd : ∃ C : ℕ, ∀ k, (c k).natAbs ≤ C)
    (hc_ne : ∀ᶠ k in atTop, c k ≠ 0)
    {e : ℕ → ℕ} (he_mono : StrictMono e)
    (he_gap : Tendsto (fun k : ℕ ↦ (e (k + 1) : ℝ) / (e k : ℝ)) atTop atTop) :
    Transcendental ℚ (∑' k : ℕ, (c k : ℂ) * α ^ e k) := by
  -- Step 1: Establish absolute convergence and suppose for contradiction that `ξ` is algebraic.
  obtain ⟨C, hC⟩ := hc_bdd
  have hsum_norm : Summable fun k : ℕ ↦ ‖(c k : ℂ) * α ^ e k‖ :=
    summable_lacunaryGapSeries_norm hα_lt hC he_mono.id_le
  have hsum : Summable fun k : ℕ ↦ (c k : ℂ) * α ^ e k := hsum_norm.of_norm
  intro hξ_alg
  set ξ : ℂ := ∑' k : ℕ, (c k : ℂ) * α ^ e k
  set dα : ℕ := (minpoly ℚ α).natDegree
  set dξ : ℕ := (minpoly ℚ ξ).natDegree
  set D : ℕ := Algebra.natDenominator α
  set B₁ : ℝ := ((D : ℝ) * (2 * max 1 (C : ℝ) * max 1 (TauCeti.house α))) ^ dα
  have hD_pos : 0 < D := natDenominator_pos_of_isAlgebraic hα_alg
  have hB₁_ge : 1 ≤ B₁ := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
    have hC1 : (1 : ℝ) ≤ max 1 (C : ℝ) := le_max_left 1 _
    have hH1 : (1 : ℝ) ≤ max 1 (TauCeti.house α) := le_max_left 1 _
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le hD1 (by nlinarith))
  have hB₁_pos : 0 < B₁ := zero_lt_one.trans_le hB₁_ge
  set c₀ : ℝ := ((2 : ℝ) ^ (dξ * dα))⁻¹ *
      (dξ : ℝ) ^ (-(((dξ : ℝ) + 2) / 2)) *
      (TauCeti.mahlerMeasure ξ ^ dα)⁻¹
  have hdξ_pos : 0 < dξ := minpoly.natDegree_pos hξ_alg.isIntegral
  have hMξ_pos : 0 < TauCeti.mahlerMeasure ξ :=
    zero_lt_one.trans_le (TauCeti.one_le_mahlerMeasure ξ)
  have hc₀_pos : 0 < c₀ := by
    have hdξR : (0 : ℝ) < (dξ : ℝ) := Nat.cast_pos.mpr hdξ_pos
    have hrpow : 0 < (dξ : ℝ) ^ (-(((dξ : ℝ) + 2) / 2)) := Real.rpow_pos_of_pos hdξR _
    positivity
  -- Step 2: Choose threshold `M`, `G`, and index `K` exploiting `e (K + 1) / e K → ∞`.
  have hpow_zero : Tendsto (fun m : ℕ ↦ B₁ ^ dξ * ‖α‖ ^ m) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg α) hα_lt).const_mul (B₁ ^ dξ)
  obtain ⟨M, hM⟩ := (hpow_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hrem_zero : Tendsto (fun m : ℕ ↦ ((C : ℝ) / (1 - ‖α‖)) * ‖α‖ ^ m) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg α) hα_lt).const_mul
      ((C : ℝ) / (1 - ‖α‖))
  obtain ⟨G, hG⟩ := (hrem_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hhalf_zero : Tendsto (fun K : ℕ ↦ ((C : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ K) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ((C : ℝ) + 1 / 2)
  have hK_small : ∀ᶠ K : ℕ in atTop, ((C : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ K < c₀ :=
    hhalf_zero.eventually (gt_mem_nhds hc₀_pos)
  have hK_gapM : ∀ᶠ K : ℕ in atTop, (M : ℝ) ≤ (e (K + 1) : ℝ) / (e K : ℝ) :=
    he_gap.eventually (Filter.eventually_ge_atTop (M : ℝ))
  have hK_gap2 : ∀ᶠ K : ℕ in atTop, (2 : ℝ) ≤ (e (K + 2) : ℝ) / (e (K + 1) : ℝ) :=
    (he_gap.comp (tendsto_add_atTop_nat 1)).eventually (Filter.eventually_ge_atTop (2 : ℝ))
  have hK_cne : ∀ᶠ K : ℕ in atTop, c (K + 1) ≠ 0 :=
    (tendsto_add_atTop_nat 1).eventually hc_ne
  have hK_ge : ∀ᶠ K : ℕ in atTop, max 1 G ≤ K := Filter.eventually_ge_atTop (max 1 G)
  obtain ⟨K, hK_lt_c0, hK_M, hK_2, hK_c, hK_large⟩ :=
    (hK_small.and (hK_gapM.and (hK_gap2.and (hK_cne.and hK_ge)))).exists
  have hK1 : 1 ≤ K := (le_max_left 1 G).trans hK_large
  have hKG : G ≤ K := (le_max_right 1 G).trans hK_large
  have heK1 : 1 ≤ e K := hK1.trans (he_mono.id_le K)
  have heK1_pos : (0 : ℝ) < (e K : ℝ) := Nat.cast_pos.mpr (by omega)
  have heK2_pos : (0 : ℝ) < (e (K + 1) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos K) (he_mono.id_le (K + 1)))
  have hM_mul : M * e K ≤ e (K + 1) := by exact_mod_cast (le_div_iff₀ heK1_pos).mp hK_M
  have hG_sub : e (K + 1) + G ≤ e (K + 2) := by
    have hnat : 2 * e (K + 1) ≤ e (K + 2) := by exact_mod_cast (le_div_iff₀ heK2_pos).mp hK_2
    have he_ge_G : G ≤ e (K + 1) := hKG.trans ((Nat.le_succ K).trans (he_mono.id_le (K + 1)))
    omega
  -- Step 3: Split `ξ - S_K` into term `K + 1` and tail `≥ K + 2` to bound `‖ξ - S_K‖`.
  set S : ℂ := ∑ k ∈ Finset.range (K + 1), (c k : ℂ) * α ^ e k
  have htail_eq : ξ - S = (c (K + 1) : ℂ) * α ^ e (K + 1) +
      ∑' j : ℕ, (c (j + (K + 2)) : ℂ) * α ^ e (j + (K + 2)) := by
    have h2 : ξ - S = ∑' j : ℕ, (c (j + (K + 1)) : ℂ) * α ^ e (j + (K + 1)) := by
      dsimp [ξ, S]; rw [← hsum.sum_add_tsum_nat_add (K + 1), add_sub_cancel_left]
    rw [h2, ((summable_nat_add_iff (K + 1)).mpr hsum).tsum_eq_zero_add]
    simp only [zero_add]
    congr 1
    exact tsum_congr fun j ↦ by rw [show j + 1 + (K + 1) = j + (K + 2) by omega]
  have hrem_le : ‖∑' j : ℕ, (c (j + (K + 2)) : ℂ) * α ^ e (j + (K + 2))‖ ≤
      (1 / 2 : ℝ) * ‖α‖ ^ e (K + 1) :=
    lacunaryGapSeries_rem_norm_le hα_lt hC he_mono hG_sub hG hsum_norm
  have hlead_ge : ‖α‖ ^ e (K + 1) ≤ ‖(c (K + 1) : ℂ) * α ^ e (K + 1)‖ := by
    rw [norm_mul, Complex.norm_intCast, norm_pow]
    have h1 : (1 : ℝ) ≤ |(c (K + 1) : ℝ)| := by exact_mod_cast Int.one_le_abs hK_c
    calc ‖α‖ ^ e (K + 1) = 1 * ‖α‖ ^ e (K + 1) := (one_mul _).symm
      _ ≤ |(c (K + 1) : ℝ)| * ‖α‖ ^ e (K + 1) :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg α) _)
  have hlead_le : ‖(c (K + 1) : ℂ) * α ^ e (K + 1)‖ ≤ (C : ℝ) * ‖α‖ ^ e (K + 1) := by
    rw [norm_mul, Complex.norm_intCast, norm_pow]
    exact mul_le_mul_of_nonneg_right (abs_intCast_le_of_natAbs_le (hC _))
      (pow_nonneg (norm_nonneg α) _)
  have hdiff_pos : 0 < ‖ξ - S‖ := by
    rw [htail_eq]
    have hrev : ‖(c (K + 1) : ℂ) * α ^ e (K + 1)‖ -
        ‖∑' j : ℕ, (c (j + (K + 2)) : ℂ) * α ^ e (j + (K + 2))‖ ≤
        ‖(c (K + 1) : ℂ) * α ^ e (K + 1) +
          ∑' j : ℕ, (c (j + (K + 2)) : ℂ) * α ^ e (j + (K + 2))‖ := by
      have h1 := norm_sub_norm_le ((c (K + 1) : ℂ) * α ^ e (K + 1))
        (-(∑' j : ℕ, (c (j + (K + 2)) : ℂ) * α ^ e (j + (K + 2))))
      simpa only [sub_neg_eq_add, norm_neg] using h1
    have hpos_pow : 0 < ‖α‖ ^ e (K + 1) := pow_pos hα_pos _
    linarith
  have hne : ξ ≠ S := sub_ne_zero.mp (norm_pos_iff.mp hdiff_pos)
  have hdiff_upper : ‖ξ - S‖ ≤ ((C : ℝ) + 1 / 2) * ‖α‖ ^ e (K + 1) := by
    rw [htail_eq]
    exact (norm_add_le _ _).trans (by linarith)
  -- Step 4: Apply `algebraicDiff_liouvilleHeight_lowerBound` to `ξ ≠ S_K`.
  obtain ⟨hS_alg, hS_deg⟩ := partialSum_algebraic_and_degree_le hα_alg c e K
  have hM_S : TauCeti.mahlerMeasure S ≤ B₁ ^ e K :=
    partialSum_mahlerMeasure_le hα_alg hC he_mono heK1
  have hdiff_lower : c₀ * ((B₁ ^ dξ) ^ e K)⁻¹ ≤ ‖ξ - S‖ :=
    lacunaryGapSeries_diff_lower_of_sep hξ_alg hS_alg hne hB₁_pos hS_deg hM_S
  -- Step 5: Combine bounds on `‖ξ - S_K‖` to contradict `(C + 1/2) * (1/2)^K < c₀`.
  have hBpow_pos : 0 < (B₁ ^ dξ) ^ e K := by positivity
  have hc0_le : c₀ ≤ ((C : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ K := by
    have h1 : c₀ ≤ ((C : ℝ) + 1 / 2) * ((B₁ ^ dξ) ^ e K * ‖α‖ ^ e (K + 1)) := by
      have hmul := mul_le_mul_of_nonneg_right (hdiff_lower.trans hdiff_upper) hBpow_pos.le
      rw [mul_assoc, inv_mul_cancel₀ hBpow_pos.ne', mul_one] at hmul
      linarith
    have h2 : (B₁ ^ dξ) ^ e K * ‖α‖ ^ e (K + 1) ≤ (1 / 2 : ℝ) ^ K := by
      calc (B₁ ^ dξ) ^ e K * ‖α‖ ^ e (K + 1)
          ≤ (B₁ ^ dξ) ^ e K * ‖α‖ ^ (M * e K) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (norm_nonneg α) hα_lt.le hM_mul) hBpow_pos.le
        _ = (B₁ ^ dξ * ‖α‖ ^ M) ^ e K := by rw [pow_mul, ← mul_pow]
        _ ≤ (1 / 2 : ℝ) ^ e K := pow_le_pow_left₀ (by positivity) hM.le (e K)
        _ ≤ (1 / 2 : ℝ) ^ K :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (he_mono.id_le K)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  linarith

/-- Transcendence of real lacunary gap series evaluated at nonzero algebraic real numbers in
$(-1, 1)$: if $\alpha \in \mathbb{R}$ is algebraic over $\mathbb{Q}$ with $0 < |\alpha| < 1$,
$c : \mathbb{N} \to \mathbb{Z}$ is bounded and eventually nonzero, and $e : \mathbb{N} \to
\mathbb{N}$ is strictly increasing with $e(k + 1) / e(k) \to +\infty$, then
$\sum_{k=0}^{\infty} c_k \alpha^{e(k)}$ is transcendental over $\mathbb{Q}$. -/
theorem factorialGapSeries_algebraicEval_transcendental {α : ℝ}
    (hα_alg : IsAlgebraic ℚ α) (hα_pos : 0 < |α|) (hα_lt : |α| < 1)
    {c : ℕ → ℤ} (hc_bdd : ∃ C : ℕ, ∀ k, (c k).natAbs ≤ C)
    (hc_ne : ∀ᶠ k in atTop, c k ≠ 0)
    {e : ℕ → ℕ} (he_mono : StrictMono e)
    (he_gap : Tendsto (fun k : ℕ ↦ (e (k + 1) : ℝ) / (e k : ℝ)) atTop atTop) :
    Transcendental ℚ (∑' k : ℕ, (c k : ℝ) * α ^ e k) := by
  intro hξ
  have hξC : IsAlgebraic ℚ (((∑' k : ℕ, (c k : ℝ) * α ^ e k : ℝ) : ℂ)) :=
    isAlgebraic_ofReal hξ
  have hcast : (((∑' k : ℕ, (c k : ℝ) * α ^ e k : ℝ) : ℂ)) =
      ∑' k : ℕ, (c k : ℂ) * (α : ℂ) ^ e k := by
    rw [Complex.ofReal_tsum]; congr 1; funext k; push_cast; rfl
  rw [hcast] at hξC
  have hα_posC : 0 < ‖(α : ℂ)‖ := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hα_pos
  have hα_ltC : ‖(α : ℂ)‖ < 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hα_lt
  exact lacunaryGapSeries_algebraicEval_transcendental_complex
    (isAlgebraic_ofReal hα_alg) hα_posC hα_ltC hc_bdd hc_ne he_mono he_gap hξC

private lemma strictMono_succ_factorial : StrictMono fun k : ℕ ↦ (k + 1).factorial := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hfac : (k + 1 + 1).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ (k + 1)
  have hpos : 0 < (k + 1).factorial := Nat.factorial_pos _
  nlinarith

private lemma tendsto_succ_factorial_ratio :
    Tendsto (fun k : ℕ ↦ (((k + 2).factorial : ℝ) / ((k + 1).factorial : ℝ))) atTop atTop := by
  have heq : (fun k : ℕ ↦ (((k + 2).factorial : ℝ) / ((k + 1).factorial : ℝ))) =
      fun k : ℕ ↦ (k : ℝ) + 2 := by
    ext k
    have hpos : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Nat.factorial_succ (k + 1), Nat.cast_mul, mul_div_cancel_right₀ _ hpos]
    push_cast; ring
  rw [heq]
  exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

/-- Concrete factorial-exponent specialization: for any algebraic $\alpha \in \mathbb{R}$ with
$0 < |\alpha| < 1$ and bounded, eventually nonzero $c : \mathbb{N} \to \mathbb{Z}$, the series
$\sum_{k=0}^{\infty} c_k \alpha^{(k+1)!}$ is transcendental over $\mathbb{Q}$. -/
theorem factorialGapSeries_succ_factorial_transcendental {α : ℝ}
    (hα_alg : IsAlgebraic ℚ α) (hα_pos : 0 < |α|) (hα_lt : |α| < 1)
    {c : ℕ → ℤ} (hc_bdd : ∃ C : ℕ, ∀ k, (c k).natAbs ≤ C)
    (hc_ne : ∀ᶠ k in atTop, c k ≠ 0) :
    Transcendental ℚ (∑' k : ℕ, (c k : ℝ) * α ^ (k + 1).factorial) :=
  factorialGapSeries_algebraicEval_transcendental hα_alg hα_pos hα_lt hc_bdd hc_ne
    strictMono_succ_factorial tendsto_succ_factorial_ratio

/-- Concrete `k!`-exponent specialization: for any algebraic $\alpha \in \mathbb{R}$ with
$0 < |\alpha| < 1$ and bounded, eventually nonzero $c : \mathbb{N} \to \mathbb{Z}$, the series
$\sum_{k=0}^{\infty} c_k \alpha^{k!}$ is transcendental over $\mathbb{Q}$. -/
theorem factorialGapSeries_factorial_transcendental {α : ℝ}
    (hα_alg : IsAlgebraic ℚ α) (hα_pos : 0 < |α|) (hα_lt : |α| < 1)
    {c : ℕ → ℤ} (hc_bdd : ∃ C : ℕ, ∀ k, (c k).natAbs ≤ C)
    (hc_ne : ∀ᶠ k in atTop, c k ≠ 0) :
    Transcendental ℚ (∑' k : ℕ, (c k : ℝ) * α ^ k.factorial) := by
  obtain ⟨C, hC⟩ := hc_bdd
  have hsum : Summable fun k : ℕ ↦ (c k : ℝ) * α ^ k.factorial := by
    refine (summable_lacunaryGapSeries_norm (by simpa only [Real.norm_eq_abs] using hα_lt) hC
      fun k ↦ ?_).of_norm
    cases k with
    | zero => norm_num
    | succ m => exact Nat.self_le_factorial _
  intro hξ
  rw [hsum.tsum_eq_zero_add] at hξ
  have h0_alg : IsIntegral ℚ ((c 0 : ℝ) * α ^ (0 : ℕ).factorial) :=
    (isIntegral_intCast (c 0)).mul (hα_alg.isIntegral.pow _)
  have htail_alg : IsAlgebraic ℚ (∑' k : ℕ, (c (k + 1) : ℝ) * α ^ (k + 1).factorial) := by
    have hsub := hξ.isIntegral.sub h0_alg
    rw [add_sub_cancel_left] at hsub
    exact hsub.isAlgebraic
  exact factorialGapSeries_succ_factorial_transcendental hα_alg hα_pos hα_lt
    ⟨C, fun k ↦ hC (k + 1)⟩ ((tendsto_add_atTop_nat 1).eventually hc_ne) htail_alg

/-! ### Part 3: Private Non-Vacuity and Sharpness Witnesses -/

private theorem gapSeries_zero_rational_witness (α : ℝ) :
    (∑' k : ℕ, ((0 : ℤ) : ℝ) * α ^ (k + 1).factorial) = 0 ∧
      IsAlgebraic ℚ (∑' k : ℕ, ((0 : ℤ) : ℝ) * α ^ (k + 1).factorial) := by
  have h0 : (∑' k : ℕ, ((0 : ℤ) : ℝ) * α ^ (k + 1).factorial) = 0 := by simp
  refine ⟨h0, ?_⟩
  rw [h0]
  exact isIntegral_zero.isAlgebraic

private theorem gapSeries_eventuallyZero_algebraic_witness {α : ℝ} (hα : IsAlgebraic ℚ α)
    {c : ℕ → ℤ} (hc : ∀ᶠ k in atTop, c k = 0) (e : ℕ → ℕ) :
    IsAlgebraic ℚ (∑' k : ℕ, (c k : ℝ) * α ^ e k) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc
  have hfin : (∑' k : ℕ, (c k : ℝ) * α ^ e k) =
      ∑ k ∈ Finset.range N, (c k : ℝ) * α ^ e k := by
    refine tsum_eq_sum fun k hk ↦ ?_
    have hge : N ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
    simp [hN k hge]
  rw [hfin]
  have hint : IsIntegral ℚ (∑ k ∈ Finset.range N, (c k : ℝ) * α ^ e k) :=
    IsIntegral.sum (fun k ↦ (c k : ℝ) * α ^ e k) fun k _ ↦
      (isIntegral_intCast (c k)).mul (hα.isIntegral.pow (e k))
  exact hint.isAlgebraic

private theorem geometricGapSeries_rational_witness :
    (∑' k : ℕ, ((1 : ℤ) : ℝ) * (1 / 2 : ℝ) ^ k) = 2 ∧
      IsAlgebraic ℚ (∑' k : ℕ, ((1 : ℤ) : ℝ) * (1 / 2 : ℝ) ^ k) := by
  have hval : (∑' k : ℕ, ((1 : ℤ) : ℝ) * (1 / 2 : ℝ) ^ k) = 2 := by
    simp only [Int.cast_one, one_mul]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval]
  exact (isIntegral_natCast (2 : ℕ)).isAlgebraic

private theorem binaryLiouvilleGapSeries_two_false_witness :
    Liouville (binaryLiouvilleGapSeries 2 (fun _ ↦ false)) ∧
      TauCeti.irrationalityExponent (binaryLiouvilleGapSeries 2 (fun _ ↦ false)) = ⊤ ∧
      Transcendental ℚ (binaryLiouvilleGapSeries 2 (fun _ ↦ false)) ∧
      binaryLiouvilleGapSeries 2 (fun _ ↦ false) <
        binaryLiouvilleGapSeries 2 (fun _ ↦ true) :=
  ⟨binaryLiouvilleGapSeries_liouville (by norm_num) _,
   binaryLiouvilleGapSeries_irrationalityExponent_eq_top (by norm_num) _,
   binaryLiouvilleGapSeries_transcendental (by norm_num) _,
   binaryLiouvilleGapSeries_lt_of_first_diff (by norm_num)
     (k := 0) (fun _ h ↦ absurd h (Nat.not_lt_zero _)) rfl rfl⟩

private theorem factorialGapSeries_half_transcendental_witness :
    Transcendental ℚ (∑' k : ℕ, ((1 : ℤ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1).factorial) := by
  have hhalf_alg : IsAlgebraic ℚ (1 / 2 : ℝ) := by
    have : (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) := by norm_num
    rw [this]
    exact isAlgebraic_algebraMap (1 / 2 : ℚ)
  exact factorialGapSeries_succ_factorial_transcendental hhalf_alg
    (by norm_num) (by norm_num) ⟨1, fun _ ↦ le_rfl⟩ (Eventually.of_forall fun _ ↦ one_ne_zero)

end PaperLib.NumberTheory.MahlerLiouvilleMethod

end
