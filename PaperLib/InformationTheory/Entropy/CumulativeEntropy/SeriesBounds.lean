module

public import PaperLib.InformationTheory.Entropy.CumulativeEntropy.OrderStatMoments

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.SpecificLimits.ReciprocalSeries

/-!
# Convergent Majorant Series and Numerical Enclosures for Cumulative Entropy Bounds

This module proves summability, closed-form evaluations, and rigorous numerical enclosures for
the infinite series appearing in order-statistic moment bounds for cumulative residual entropy
(CRE), cumulative entropy (CE), and their sum:

- General CRE bound constant: summability of `∑' k, 1 / ((k + 2) * √(2k + 3))` and the
  enclosure `1.21 < ∑' k, 1 / ((k + 2) * √(2k + 3)) < 1.22`
  (`summable_generalCREBoundCoeff`, `tsum_generalCREBoundCoeff_gt`,
  `tsum_generalCREBoundCoeff_lt`);
- DFR CE series: `HasSum (fun k ↦ 1 / ((k + 1) * (k + 2) ^ 2)) (2 - π ^ 2 / 6)`
  (`hasSum_one_div_mul_succ_sq`, `summable_one_div_mul_succ_sq`, `tsum_one_div_mul_succ_sq`);
- Symmetric Arnold--Balakrishnan and David--Nagaraja series: summability and equality of the
  shifted series (`summable_symmArnoldBalakrishnanKernel`,
  `summable_symmArnoldBalakrishnanCoeff`, `tsum_symmArnoldBalakrishnanCoeff_eq`,
  `summable_davidNagarajaCoeff_div`, `tsum_davidNagarajaCoeff_div_eq`);
- General and symmetric CRE + CE sum bound constants: summability of
  `∑' k, √2 / ((k + 1) * √(k + 2))`, the enclosures
  `3.08 < ∑' k, √2 / ((k + 1) * √(k + 2)) < 3.09 < 3.10`, and summability of the symmetric
  range series (`summable_one_div_mul_sqrt_add_two`, `summable_generalCRESumBoundCoeff`,
  `tsum_generalCRESumBoundCoeff_eq_sqrt_two_mul`,
  `tsum_generalCRESumBoundCoeff_lt_three_zero_nine`, `tsum_generalCRESumBoundCoeff_lt`,
  `tsum_generalCRESumBoundCoeff_gt`, `summable_symmRangeSumBoundCoeff`,
  `tsum_symmRangeSumBoundCoeff_eq_sqrt_two_mul`).

## Main declarations

- `PaperLib.InformationTheory.summable_generalCREBoundCoeff`
- `PaperLib.InformationTheory.tsum_generalCREBoundCoeff_gt`
- `PaperLib.InformationTheory.tsum_generalCREBoundCoeff_lt`
- `PaperLib.InformationTheory.hasSum_one_div_mul_succ_sq`
- `PaperLib.InformationTheory.summable_one_div_mul_succ_sq`
- `PaperLib.InformationTheory.tsum_one_div_mul_succ_sq`
- `PaperLib.InformationTheory.summable_symmArnoldBalakrishnanKernel`
- `PaperLib.InformationTheory.summable_symmArnoldBalakrishnanCoeff`
- `PaperLib.InformationTheory.tsum_symmArnoldBalakrishnanCoeff_eq`
- `PaperLib.InformationTheory.summable_davidNagarajaCoeff_div`
- `PaperLib.InformationTheory.tsum_davidNagarajaCoeff_div_eq`
- `PaperLib.InformationTheory.summable_one_div_mul_sqrt_add_two`
- `PaperLib.InformationTheory.summable_generalCRESumBoundCoeff`
- `PaperLib.InformationTheory.tsum_generalCRESumBoundCoeff_eq_sqrt_two_mul`
- `PaperLib.InformationTheory.tsum_generalCRESumBoundCoeff_lt_three_zero_nine`
- `PaperLib.InformationTheory.tsum_generalCRESumBoundCoeff_lt`
- `PaperLib.InformationTheory.tsum_generalCRESumBoundCoeff_gt`
- `PaperLib.InformationTheory.summable_symmRangeSumBoundCoeff`
- `PaperLib.InformationTheory.tsum_symmRangeSumBoundCoeff_eq_sqrt_two_mul`
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology Nat

namespace PaperLib.InformationTheory

/-! ### Telescoping Tail Bounds and Certified Rational Square-Root Sums -/

section Helpers

private lemma summable_nat_add_one_rpow_neg_three_halves :
    Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
  have h : Summable fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hshift := (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) 1).mpr h
  simpa only [Nat.cast_add, Nat.cast_one] using hshift

private lemma tendsto_const_div_sqrt_linear {C α β : ℝ} (hα : 0 < α) :
    Tendsto (fun j : ℕ ↦ C / Real.sqrt (α * (j : ℝ) + β)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun j : ℕ ↦ α * (j : ℝ) + β) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hα).atTop_add tendsto_const_nhds
  exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hlin)

private lemma hasSum_sub_succ_of_tendsto_zero {g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (hanti : ∀ j : ℕ, g (j + 1) ≤ g j) :
    HasSum (fun j : ℕ ↦ g j - g (j + 1)) (g 0) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ sub_nonneg.mpr (hanti j)) (g 0)).mpr ?_
  have hsum : ∀ N : ℕ, (∑ j ∈ Finset.range N, (g j - g (j + 1))) = g 0 - g N :=
    Finset.sum_range_sub' g
  simp_rw [hsum]
  simpa only [sub_zero] using tendsto_const_nhds.sub hg

private lemma tsum_le_sum_add_of_le_sub {a g : ℕ → ℝ} (K : ℕ) (ha : Summable a)
    (hg : Tendsto g atTop (𝓝 0)) (hanti : ∀ j : ℕ, g (j + 1) ≤ g j)
    (hle : ∀ j : ℕ, a (j + K) ≤ g j - g (j + 1)) :
    ∑' k : ℕ, a k ≤ (∑ k ∈ Finset.range K, a k) + g 0 := by
  have hg_sum := hasSum_sub_succ_of_tendsto_zero hg hanti
  have ha_shift : Summable fun j : ℕ ↦ a (j + K) := (summable_nat_add_iff K).mpr ha
  have htail : ∑' j : ℕ, a (j + K) ≤ g 0 := by
    rw [← hg_sum.tsum_eq]
    exact ha_shift.tsum_le_tsum hle hg_sum.summable
  rw [← ha.sum_add_tsum_nat_add K]
  exact add_le_add_right htail _

private lemma sum_add_le_tsum_of_sub_le {a g : ℕ → ℝ} (K : ℕ) (ha : Summable a)
    (hg : Tendsto g atTop (𝓝 0)) (hanti : ∀ j : ℕ, g (j + 1) ≤ g j)
    (hle : ∀ j : ℕ, g j - g (j + 1) ≤ a (j + K)) :
    (∑ k ∈ Finset.range K, a k) + g 0 ≤ ∑' k : ℕ, a k := by
  have hg_sum := hasSum_sub_succ_of_tendsto_zero hg hanti
  have ha_shift : Summable fun j : ℕ ↦ a (j + K) := (summable_nat_add_iff K).mpr ha
  have htail : g 0 ≤ ∑' j : ℕ, a (j + K) := by
    rw [← hg_sum.tsum_eq]
    exact hg_sum.summable.tsum_le_tsum hle ha_shift
  rw [← ha.sum_add_tsum_nat_add K]
  exact add_le_add_right htail _

private def fastSqrt (n : ℕ) : ℕ :=
  let rec loop (k x : ℕ) : ℕ :=
    match k with
    | 0 => x
    | k + 1 => if x = 0 then 0 else loop k ((x + n / x) / 2)
  loop 32 (n + 1)

private def termSqrtLo (num den S : ℕ) : ℕ := fastSqrt (num * S ^ 2 / den)

private def termSqrtHi (num den S : ℕ) : ℕ := fastSqrt (num * S ^ 2 / den) + 1

private def checkLo (num den S : ℕ) : Bool :=
  (termSqrtLo num den S) ^ 2 * den ≤ num * S ^ 2

private def checkHi (num den S : ℕ) : Bool :=
  num * S ^ 2 ≤ (termSqrtHi num den S) ^ 2 * den

private lemma list_map_range_sum_eq (f : ℕ → ℕ) (K : ℕ) :
    ((List.range K).map f).sum = ∑ k ∈ Finset.range K, f k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, Finset.sum_range_succ]

private lemma div_le_sqrt_div_of_sq_mul_le {num den S m : ℕ} (hden : 0 < den) (hS : 0 < S)
    (h : m ^ 2 * den ≤ num * S ^ 2) :
    (m : ℝ) / (S : ℝ) ≤ Real.sqrt ((num : ℝ) / (den : ℝ)) := by
  have hden_pos : (0 : ℝ) < den := by exact_mod_cast hden
  have hS_pos : (0 : ℝ) < S := by exact_mod_cast hS
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, div_le_div_iff₀ (pow_pos hS_pos 2) hden_pos]
  exact_mod_cast h

private lemma sqrt_div_le_div_of_le_sq_mul {num den S m : ℕ} (hden : 0 < den) (hS : 0 < S)
    (h : num * S ^ 2 ≤ m ^ 2 * den) :
    Real.sqrt ((num : ℝ) / (den : ℝ)) ≤ (m : ℝ) / (S : ℝ) := by
  have hden_pos : (0 : ℝ) < den := by exact_mod_cast hden
  have hS_pos : (0 : ℝ) < S := by exact_mod_cast hS
  refine Real.sqrt_le_iff.mpr ⟨div_nonneg (Nat.cast_nonneg m) hS_pos.le, ?_⟩
  rw [div_pow, div_le_div_iff₀ hden_pos (pow_pos hS_pos 2)]
  exact_mod_cast h

private lemma inv_mul_sqrt_eq_sqrt_div {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (1 : ℝ) / ((a : ℝ) * Real.sqrt (b : ℝ)) = Real.sqrt (1 / ((a ^ 2 * b : ℕ) : ℝ)) := by
  have _ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hnn : 0 ≤ (1 : ℝ) / ((a : ℝ) * Real.sqrt (b : ℝ)) := by positivity
  rw [← Real.sqrt_sq hnn]
  congr 1
  rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hb_pos.le]
  push_cast
  ring

private lemma sqrt_two_div_mul_sqrt_eq_sqrt_div {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt 2 / ((a : ℝ) * Real.sqrt (b : ℝ)) = Real.sqrt (2 / ((a ^ 2 * b : ℕ) : ℝ)) := by
  have _ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hnn : 0 ≤ Real.sqrt 2 / ((a : ℝ) * Real.sqrt (b : ℝ)) := by positivity
  rw [← Real.sqrt_sq hnn]
  congr 1
  rw [div_pow, Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt hb_pos.le]
  push_cast
  ring

end Helpers

/-! ### General CRE Bound Series -/

section GeneralCRE

/-- Summability of the general CRE majorant series
`∑' k, 1 / ((k + 2) * √(2 * k + 3))`. -/
theorem summable_generalCREBoundCoeff :
    Summable fun k : ℕ ↦ 1 / (((k : ℝ) + 2) * Real.sqrt (2 * (k : ℝ) + 3)) := by
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    summable_nat_add_one_rpow_neg_three_halves
  have _hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsqrt_le : Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt (2 * (k : ℝ) + 3) :=
    Real.sqrt_le_sqrt (by linarith)
  have hprod : ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) ≤
      ((k : ℝ) + 2) * Real.sqrt (2 * (k : ℝ) + 3) :=
    mul_le_mul (by linarith) hsqrt_le (Real.sqrt_nonneg _) (by positivity)
  have hrpow : ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) =
      1 / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) := by
    rw [Real.rpow_neg hk1_pos.le, ← one_div]
    congr 1
    have hadd : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [hadd, Real.rpow_add hk1_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hrpow]
  exact one_div_le_one_div_of_le (by positivity) hprod

private lemma generalCREBoundCoeff_le_sub (k : ℕ) :
    1 / (((k : ℝ) + 2) * Real.sqrt (2 * (k : ℝ) + 3)) ≤
      2 / Real.sqrt (2 * (k : ℝ) + 8 / 3) - 2 / Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 8 / 3) := by
  set u : ℝ := Real.sqrt (2 * (k : ℝ) + 8 / 3)
  set v : ℝ := Real.sqrt (2 * (k : ℝ) + 14 / 3)
  have _hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (by linarith)
  have hu_sq : u ^ 2 = 2 * (k : ℝ) + 8 / 3 := Real.sq_sqrt (by linarith)
  have hv_sq : v ^ 2 = 2 * (k : ℝ) + 14 / 3 := Real.sq_sqrt (by linarith)
  have hv_cast : 2 * ((k + 1 : ℕ) : ℝ) + 8 / 3 = 2 * (k : ℝ) + 14 / 3 := by
    push_cast; ring
  have hdiff : 2 / u - 2 / Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 8 / 3) =
      4 / (u * v * (u + v)) := by
    rw [hv_cast]
    change 2 / u - 2 / v = 4 / (u * v * (u + v))
    have huv_pos : 0 < u + v := add_pos hu_pos hv_pos
    field_simp [hu_pos.ne', hv_pos.ne', huv_pos.ne']
    nlinarith [hu_sq, hv_sq]
  rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
  have hle_sq : (u * v * (u + v)) ^ 2 ≤
      (4 * ((k : ℝ) + 2) * Real.sqrt (2 * (k : ℝ) + 3)) ^ 2 := by
    set m : ℝ := 2 * (k : ℝ) + 11 / 3
    have hm_nn : 0 ≤ m := by dsimp [m]; linarith
    have huv_sq : (u * v) ^ 2 = m ^ 2 - 1 := by
      rw [mul_pow, hu_sq, hv_sq]
      dsimp [m]; ring
    have huv_le : u * v ≤ m := by
      have _hsq : (u * v) ^ 2 ≤ m ^ 2 := by linarith
      nlinarith [mul_nonneg hu_pos.le hv_pos.le]
    have hsum_sq : u ^ 2 + v ^ 2 = 2 * m := by
      rw [hu_sq, hv_sq]; dsimp [m]; ring
    have hleft : (u * v * (u + v)) ^ 2 ≤ 4 * m * (m ^ 2 - 1) := by
      calc
        (u * v * (u + v)) ^ 2
            = (u * v) ^ 2 * (u ^ 2 + v ^ 2 + 2 * (u * v)) := by ring
        _ = (m ^ 2 - 1) * (2 * m + 2 * (u * v)) := by rw [huv_sq, hsum_sq]
        _ ≤ (m ^ 2 - 1) * (2 * m + 2 * m) := by
              gcongr
              dsimp [m]; nlinarith
        _ = 4 * m * (m ^ 2 - 1) := by ring
    have hpoly : (4 * ((k : ℝ) + 2) * Real.sqrt (2 * (k : ℝ) + 3)) ^ 2 - 4 * m * (m ^ 2 - 1) =
        (16 / 3 : ℝ) * (k : ℝ) + 256 / 27 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      dsimp [m]; ring
    linarith [hpoly, show (0 : ℝ) ≤ (16 / 3 : ℝ) * (k : ℝ) + 256 / 27 by positivity]
  have _h1 : 0 ≤ u * v * (u + v) := by positivity
  have h2 : 0 ≤ 4 * ((k : ℝ) + 2) * Real.sqrt (2 * (k : ℝ) + 3) := by positivity
  nlinarith [hle_sq]

/-- Strict upper bound `∑' k, 1 / ((k + 2) * √(2 * k + 3)) < 1.22`. -/
theorem tsum_generalCREBoundCoeff_lt :
    (∑' k : ℕ, 1 / (((k : ℝ) + 2) * Real.sqrt (2 * (k : ℝ) + 3))) < (1.22 : ℝ) := by
  let a : ℕ → ℝ := fun k ↦ 1 / (((k : ℝ) + 2) * Real.sqrt (2 * (k : ℝ) + 3))
  let g : ℕ → ℝ := fun j ↦ 2 / Real.sqrt (2 * ((j + 1 : ℕ) : ℝ) + 8 / 3)
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have hfun : g = fun j : ℕ ↦ 2 / Real.sqrt (2 * (j : ℝ) + 14 / 3) := by
      funext j; dsimp [g]; push_cast; ring_nf
    rw [hfun]
    exact tendsto_const_div_sqrt_linear (by norm_num)
  have hg_anti : ∀ j : ℕ, g (j + 1) ≤ g j := fun j ↦ by
    dsimp [g]
    refine div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity)) ?_
    refine Real.sqrt_le_sqrt ?_
    push_cast; linarith
  have hbound := tsum_le_sum_add_of_le_sub (a := a) (g := g) 1 summable_generalCREBoundCoeff
    hg_lim hg_anti fun j ↦ generalCREBoundCoeff_le_sub (j + 1)
  rw [Finset.sum_range_one] at hbound
  have h0_lt : a 0 < (1 / 3.46 : ℝ) := by
    dsimp [a]
    rw [Nat.cast_zero, zero_add, mul_zero, zero_add, one_div_lt_one_div (by positivity)
      (by norm_num)]
    have hsq : (3.46 : ℝ) ^ 2 < (2 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hg0_lt : g 0 < (2 / 2.16 : ℝ) := by
    dsimp [g]
    rw [Nat.cast_one, mul_one]
    refine div_lt_div_of_pos_left (by norm_num) (by norm_num) ?_
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith [hbound, h0_lt, hg0_lt, show (1 / 3.46 : ℝ) + 2 / 2.16 < (1.22 : ℝ) by norm_num]

private lemma sub_le_generalCREBoundCoeff_of_add_fifteen (j : ℕ) :
    2 / Real.sqrt (2 * ((j + 15 : ℕ) : ℝ) + 11 / 4) -
        2 / Real.sqrt (2 * ((j + 16 : ℕ) : ℝ) + 11 / 4) ≤
      1 / (((j + 15 : ℕ) : ℝ) + 2) / Real.sqrt (2 * ((j + 15 : ℕ) : ℝ) + 3) := by
  set k : ℕ := j + 15
  set u : ℝ := Real.sqrt (2 * (k : ℝ) + 11 / 4)
  set v : ℝ := Real.sqrt (2 * (k : ℝ) + 19 / 4)
  have _hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (by linarith)
  have hu_sq : u ^ 2 = 2 * (k : ℝ) + 11 / 4 := Real.sq_sqrt (by linarith)
  have hv_sq : v ^ 2 = 2 * (k : ℝ) + 19 / 4 := Real.sq_sqrt (by linarith)
  have hv_cast : 2 * ((j + 16 : ℕ) : ℝ) + 11 / 4 = 2 * (k : ℝ) + 19 / 4 := by
    dsimp [k]; push_cast; ring
  have hdiff : 2 / u - 2 / Real.sqrt (2 * ((j + 16 : ℕ) : ℝ) + 11 / 4) =
      4 / (u * v * (u + v)) := by
    rw [hv_cast]
    change 2 / u - 2 / v = 4 / (u * v * (u + v))
    have huv_pos : 0 < u + v := add_pos hu_pos hv_pos
    field_simp [hu_pos.ne', hv_pos.ne', huv_pos.ne']
    nlinarith [hu_sq, hv_sq]
  have hrhs_eq : 1 / ((k : ℝ) + 2) / Real.sqrt (2 * (k : ℝ) + 3) =
      1 / (((k : ℝ) + 2) * Real.sqrt (2 * (k : ℝ) + 3)) := by
    rw [div_div]
  rw [hdiff, hrhs_eq, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hsq_le : (4 * ((k : ℝ) + 2) * Real.sqrt (2 * (k : ℝ) + 3)) ^ 2 ≤
      (u * v * (u + v)) ^ 2 := by
    set m : ℝ := 2 * (k : ℝ) + 15 / 4
    have hm_ge : (1 : ℝ) ≤ m := by dsimp [m]; linarith
    have hm_pos : 0 < m := by positivity
    have huv_sq : (u * v) ^ 2 = m ^ 2 - 1 := by
      rw [mul_pow, hu_sq, hv_sq]; dsimp [m]; ring
    have _hm_sub_nn : 0 ≤ m - 1 / m := by
      rw [sub_nonneg, div_le_iff₀ hm_pos]
      nlinarith
    have huv_ge : m - 1 / m ≤ u * v := by
      have hsub_sq : (m - 1 / m) ^ 2 ≤ (u * v) ^ 2 := by
        rw [huv_sq, sub_sq]
        have hinv : 1 / m ^ 2 ≤ 1 := by
          rw [div_le_one (pow_pos hm_pos 2)]
          nlinarith
        have hmul : m * (1 / m) = 1 := mul_div_cancel₀ 1 hm_pos.ne'
        rw [div_pow, one_pow]
        nlinarith
      nlinarith [mul_nonneg hu_pos.le hv_pos.le]
    have hsum_sq : u ^ 2 + v ^ 2 = 2 * m := by
      rw [hu_sq, hv_sq]; dsimp [m]; ring
    have hm2_ge : 1 ≤ m ^ 2 := by nlinarith
    have hright : (m ^ 2 - 1) * (4 * m - 2 / m) ≤ (u * v * (u + v)) ^ 2 := by
      calc
        (m ^ 2 - 1) * (4 * m - 2 / m)
            = (m ^ 2 - 1) * (2 * m + 2 * (m - 1 / m)) := by ring
        _ ≤ (m ^ 2 - 1) * (2 * m + 2 * (u * v)) := by gcongr
        _ = (u * v) ^ 2 * (u ^ 2 + v ^ 2 + 2 * (u * v)) := by rw [huv_sq, hsum_sq]
        _ = (u * v * (u + v)) ^ 2 := by ring
    have hmul_pos : 0 ≤ (m ^ 2 - 1) * (4 * m ^ 2 - 2) -
        16 * m * ((k : ℝ) + 2) ^ 2 * (2 * (k : ℝ) + 3) := by
      have _hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hpoly : (m ^ 2 - 1) * (4 * m ^ 2 - 2) -
          16 * m * ((k : ℝ) + 2) ^ 2 * (2 * (k : ℝ) + 3) =
          8 * (j : ℝ) ^ 3 + 386 * (j : ℝ) ^ 2 + (12387 / 2 : ℝ) * (j : ℝ) + 2114633 / 64 := by
        dsimp [m, k]
        push_cast
        ring
      rw [hpoly]
      positivity
    have hdiv : 16 * ((k : ℝ) + 2) ^ 2 * (2 * (k : ℝ) + 3) ≤ (m ^ 2 - 1) * (4 * m - 2 / m) := by
      rw [← sub_nonneg]
      have hid : (m ^ 2 - 1) * (4 * m - 2 / m) - 16 * ((k : ℝ) + 2) ^ 2 * (2 * (k : ℝ) + 3) =
          ((m ^ 2 - 1) * (4 * m ^ 2 - 2) -
            16 * m * ((k : ℝ) + 2) ^ 2 * (2 * (k : ℝ) + 3)) / m := by
        field_simp [hm_pos.ne']
      rw [hid]
      exact div_nonneg hmul_pos hm_pos.le
    calc
      (4 * ((k : ℝ) + 2) * Real.sqrt (2 * (k : ℝ) + 3)) ^ 2
          = 16 * ((k : ℝ) + 2) ^ 2 * (2 * (k : ℝ) + 3) := by
            rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
      _ ≤ (m ^ 2 - 1) * (4 * m - 2 / m) := hdiv
      _ ≤ (u * v * (u + v)) ^ 2 := hright
  have _h1 : 0 ≤ 4 * ((k : ℝ) + 2) * Real.sqrt (2 * (k : ℝ) + 3) := by positivity
  have h2 : 0 ≤ u * v * (u + v) := by positivity
  nlinarith [hsq_le]

private def s1LoCheck : Bool :=
  ((List.range 15).map (fun k ↦ termSqrtLo 1 ((k + 2) ^ 2 * (2 * k + 3)) 100000)).sum +
    termSqrtLo 16 131 100000 > 121000 &&
  (List.range 15).all (fun k ↦ checkLo 1 ((k + 2) ^ 2 * (2 * k + 3)) 100000) &&
  checkLo 16 131 100000

private lemma s1LoCheck_eq_true : s1LoCheck = true := by decide

/-- Strict lower bound `1.21 < ∑' k, 1 / ((k + 2) * √(2 * k + 3))`. -/
theorem tsum_generalCREBoundCoeff_gt :
    (1.21 : ℝ) < ∑' k : ℕ, 1 / (((k : ℝ) + 2) * Real.sqrt (2 * (k : ℝ) + 3)) := by
  let a : ℕ → ℝ := fun k ↦ 1 / (((k : ℝ) + 2) * Real.sqrt (2 * (k : ℝ) + 3))
  let g : ℕ → ℝ := fun j ↦ 2 / Real.sqrt (2 * ((j + 15 : ℕ) : ℝ) + 11 / 4)
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have hfun : g = fun j : ℕ ↦ 2 / Real.sqrt (2 * (j : ℝ) + 131 / 4) := by
      funext j; dsimp [g]; push_cast; ring_nf
    rw [hfun]
    exact tendsto_const_div_sqrt_linear (by norm_num)
  have hg_anti : ∀ j : ℕ, g (j + 1) ≤ g j := fun j ↦ by
    dsimp [g]
    refine div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity)) ?_
    refine Real.sqrt_le_sqrt ?_
    push_cast; linarith
  have hbound := sum_add_le_tsum_of_sub_le (a := a) (g := g) 15 summable_generalCREBoundCoeff
    hg_lim hg_anti fun j ↦ by
      simpa only [a, div_div] using sub_le_generalCREBoundCoeff_of_add_fifteen j
  have hchk := s1LoCheck_eq_true
  simp only [s1LoCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hchk
  rcases hchk with ⟨⟨hsum_nat, hterms⟩, htail⟩
  have hsum_cast : (121000 : ℝ) <
      (((∑ k ∈ Finset.range 15, termSqrtLo 1 ((k + 2) ^ 2 * (2 * k + 3)) 100000) +
        termSqrtLo 16 131 100000 : ℕ) : ℝ) := by
    rw [← list_map_range_sum_eq]
    exact_mod_cast hsum_nat
  have hpart_le : (∑ k ∈ Finset.range 15,
      (termSqrtLo 1 ((k + 2) ^ 2 * (2 * k + 3)) 100000 : ℝ) / 100000) ≤
      ∑ k ∈ Finset.range 15, a k := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk15 : k < 15 := Finset.mem_range.mp hk
    have hc : checkLo 1 ((k + 2) ^ 2 * (2 * k + 3)) 100000 = true := hterms k hk15
    simp only [checkLo, decide_eq_true_eq] at hc
    have hsq := div_le_sqrt_div_of_sq_mul_le (by positivity) (by norm_num) hc
    have ha_eq : a k = Real.sqrt (1 / (((k + 2) ^ 2 * (2 * k + 3) : ℕ) : ℝ)) := by
      dsimp [a]
      rw [← inv_mul_sqrt_eq_sqrt_div (by positivity) (by positivity)]
      push_cast; ring_nf
    simpa only [Nat.cast_ofNat, Nat.cast_one, ha_eq] using hsq
  have htail_le : (termSqrtLo 16 131 100000 : ℝ) / 100000 ≤ g 0 := by
    simp only [checkLo, decide_eq_true_eq] at htail
    have hsq := div_le_sqrt_div_of_sq_mul_le (by norm_num) (by norm_num) htail
    have hg0_eq : g 0 = Real.sqrt ((16 : ℝ) / (131 : ℝ)) := by
      have hnn : 0 ≤ g 0 := by dsimp [g]; positivity
      rw [← Real.sqrt_sq hnn]
      congr 1
      dsimp [g]
      rw [div_pow, Real.sq_sqrt (by positivity)]
      norm_num
    simpa only [Nat.cast_ofNat, hg0_eq] using hsq
  have hdiv_sum : (1.21 : ℝ) <
      (((∑ k ∈ Finset.range 15, termSqrtLo 1 ((k + 2) ^ 2 * (2 * k + 3)) 100000) +
        termSqrtLo 16 131 100000 : ℕ) : ℝ) / 100000 := by
    rw [lt_div_iff₀ (by norm_num)]
    linarith
  have hcomb : (((∑ k ∈ Finset.range 15, termSqrtLo 1 ((k + 2) ^ 2 * (2 * k + 3)) 100000) +
        termSqrtLo 16 131 100000 : ℕ) : ℝ) / 100000 ≤
      (∑ k ∈ Finset.range 15, a k) + g 0 := by
    push_cast
    rw [add_div, Finset.sum_div]
    exact add_le_add hpart_le htail_le
  exact lt_of_lt_of_le (lt_of_lt_of_le hdiv_sum hcomb) hbound

end GeneralCRE

/-! ### DFR Cumulative Entropy Series -/

section DFRSeries

/-- Closed-form series identity `∑' k, 1 / ((k + 1) * (k + 2) ^ 2) = 2 - π ^ 2 / 6`. -/
theorem hasSum_one_div_mul_succ_sq :
    HasSum (fun k : ℕ ↦ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2) ^ 2)) (2 - Real.pi ^ 2 / 6) := by
  have hzeta2 : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have hs := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 2).mpr hasSum_zeta_two
    have hsum2 : (∑ i ∈ Finset.range 2, (1 : ℝ) / (i : ℝ) ^ 2) = 1 := by
      simp [Finset.sum_range_succ]
    rw [hsum2] at hs
    refine hs.congr_fun fun k ↦ ?_
    push_cast
    ring
  have hdiff := TauCeti.hasSum_inv_add_one_sub_inv_add_two.sub hzeta2
  have hval : (1 : ℝ) - (Real.pi ^ 2 / 6 - 1) = 2 - Real.pi ^ 2 / 6 := by ring
  rw [hval] at hdiff
  refine hdiff.congr_fun fun k ↦ ?_
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hk1, hk2]
  ring

/-- Summability of `∑' k, 1 / ((k + 1) * (k + 2) ^ 2)`. -/
theorem summable_one_div_mul_succ_sq :
    Summable fun k : ℕ ↦ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2) ^ 2) :=
  hasSum_one_div_mul_succ_sq.summable

/-- Evaluation `∑' k, 1 / ((k + 1) * (k + 2) ^ 2) = 2 - π ^ 2 / 6`. -/
theorem tsum_one_div_mul_succ_sq :
    (∑' k : ℕ, 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2) ^ 2)) = 2 - Real.pi ^ 2 / 6 :=
  hasSum_one_div_mul_succ_sq.tsum_eq

end DFRSeries

/-! ### Symmetric Arnold--Balakrishnan and David--Nagaraja Series -/

section SymmetricSeries

private lemma one_div_two_mul_add_three_sub_beta_bounds (k : ℕ) :
    0 ≤ 1 / (2 * (k : ℝ) + 3) - ProbabilityTheory.beta (k + 2) (k + 2) ∧
      1 / (2 * (k : ℝ) + 3) - ProbabilityTheory.beta (k + 2) (k + 2) ≤ 1 / (2 * (k : ℝ) + 3) := by
  have hk2 : 1 ≤ k + 2 := by omega
  have hbeta_eq := beta_nat_self_eq hk2
  push_cast at hbeta_eq
  have hchoose_pos : 0 < Nat.choose (2 * (k + 2) - 2) (k + 2 - 1) :=
    Nat.choose_pos (by omega)
  have hc1 : (1 : ℝ) ≤ (Nat.choose (2 * (k + 2) - 2) (k + 2 - 1) : ℝ) := by
    exact_mod_cast hchoose_pos
  have h2k3 : 2 * ((k : ℝ) + 2) - 1 = 2 * (k : ℝ) + 3 := by ring
  have hbeta_pos : 0 < ProbabilityTheory.beta ((k : ℝ) + 2) ((k : ℝ) + 2) :=
    ProbabilityTheory.beta_pos (by positivity) (by positivity)
  have hbeta_le : ProbabilityTheory.beta ((k : ℝ) + 2) ((k : ℝ) + 2) ≤ 1 / (2 * (k : ℝ) + 3) := by
    rw [hbeta_eq, h2k3]
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact le_mul_of_one_le_right (by positivity) hc1
  exact ⟨sub_nonneg.mpr hbeta_le, sub_le_self _ hbeta_pos.le⟩

/-- Summability of the unscaled symmetric Arnold--Balakrishnan kernel series. -/
theorem summable_symmArnoldBalakrishnanKernel :
    Summable fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) *
      Real.sqrt (1 / (2 * (k : ℝ) + 3) - ProbabilityTheory.beta (k + 2) (k + 2)) := by
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    summable_nat_add_one_rpow_neg_three_halves
  have hle := (one_div_two_mul_add_three_sub_beta_bounds k).2
  have hsqrt : Real.sqrt (1 / (2 * (k : ℝ) + 3) - ProbabilityTheory.beta (k + 2) (k + 2)) ≤
      Real.sqrt (1 / ((k : ℝ) + 1)) :=
    Real.sqrt_le_sqrt (hle.trans (one_div_le_one_div_of_le (by positivity) (by linarith)))
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hrpow : ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) =
      (1 / ((k : ℝ) + 1)) * Real.sqrt (1 / ((k : ℝ) + 1)) := by
    rw [Real.rpow_neg hk1_pos.le, Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hadd : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [hadd, Real.rpow_add hk1_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
    field_simp
  rw [hrpow]
  exact mul_le_mul_of_nonneg_left hsqrt (by positivity)

/-- Summability of the symmetric Arnold--Balakrishnan CRE majorant series. -/
theorem summable_symmArnoldBalakrishnanCoeff :
    Summable fun k : ℕ ↦
      (1 / (((k : ℝ) + 1) * Real.sqrt 2)) *
        Real.sqrt (1 / (2 * (k : ℝ) + 3) - ProbabilityTheory.beta (k + 2) (k + 2)) := by
  have h := summable_symmArnoldBalakrishnanKernel.mul_left (1 / Real.sqrt 2)
  refine h.congr fun k ↦ ?_
  field_simp

/-- Factorization of the symmetric Arnold--Balakrishnan CRE majorant series sum. -/
theorem tsum_symmArnoldBalakrishnanCoeff_eq :
    (∑' k : ℕ, (1 / (((k : ℝ) + 1) * Real.sqrt 2)) *
        Real.sqrt (1 / (2 * (k : ℝ) + 3) - ProbabilityTheory.beta (k + 2) (k + 2))) =
      (1 / Real.sqrt 2) * ∑' k : ℕ, (1 / ((k : ℝ) + 1)) *
        Real.sqrt (1 / (2 * (k : ℝ) + 3) - ProbabilityTheory.beta (k + 2) (k + 2)) := by
  rw [← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  field_simp

private lemma davidNagarajaCoeff_div_eq_symm (k : ℕ) :
    davidNagarajaCoeff (k + 2) / (2 * ((k : ℝ) + 1)) =
      (1 / (((k : ℝ) + 1) * Real.sqrt 2)) *
        Real.sqrt (1 / (2 * (k : ℝ) + 3) - ProbabilityTheory.beta (k + 2) (k + 2)) := by
  have hc := half_davidNagarajaCoeff_eq_inv_sqrt_two_mul (by omega : 1 ≤ k + 2)
  push_cast at hc
  have h2k : 2 * ((k : ℝ) + 2) - 1 = 2 * (k : ℝ) + 3 := by ring
  rw [h2k] at hc
  calc
    davidNagarajaCoeff (k + 2) / (2 * ((k : ℝ) + 1))
        = (davidNagarajaCoeff (k + 2) / 2) / ((k : ℝ) + 1) := by field_simp
    _ = ((1 / Real.sqrt 2) *
          Real.sqrt (1 / (2 * (k : ℝ) + 3) - ProbabilityTheory.beta (k + 2) (k + 2))) /
          ((k : ℝ) + 1) := by rw [hc]
    _ = (1 / (((k : ℝ) + 1) * Real.sqrt 2)) *
          Real.sqrt (1 / (2 * (k : ℝ) + 3) - ProbabilityTheory.beta (k + 2) (k + 2)) := by
          field_simp

/-- Summability of the shifted David--Nagaraja CRE majorant series. -/
theorem summable_davidNagarajaCoeff_div :
    Summable fun k : ℕ ↦ davidNagarajaCoeff (k + 2) / (2 * ((k : ℝ) + 1)) :=
  summable_symmArnoldBalakrishnanCoeff.congr fun k ↦ (davidNagarajaCoeff_div_eq_symm k).symm

/-- Equality between the shifted David--Nagaraja series and the symmetric Arnold--Balakrishnan
series. -/
theorem tsum_davidNagarajaCoeff_div_eq :
    (∑' k : ℕ, davidNagarajaCoeff (k + 2) / (2 * ((k : ℝ) + 1))) =
      ∑' k : ℕ, (1 / (((k : ℝ) + 1) * Real.sqrt 2)) *
        Real.sqrt (1 / (2 * (k : ℝ) + 3) - ProbabilityTheory.beta (k + 2) (k + 2)) :=
  tsum_congr davidNagarajaCoeff_div_eq_symm

end SymmetricSeries

/-! ### General and Symmetric CRE + CE Sum Bound Series -/

section SumSeries

/-- Summability of `∑' k, 1 / ((k + 1) * √(k + 2))`. -/
theorem summable_one_div_mul_sqrt_add_two :
    Summable fun k : ℕ ↦ 1 / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 2)) := by
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    summable_nat_add_one_rpow_neg_three_halves
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsqrt_le : Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt ((k : ℝ) + 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hprod : ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) ≤
      ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left hsqrt_le hk1_pos.le
  have hrpow : ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) =
      1 / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) := by
    rw [Real.rpow_neg hk1_pos.le, ← one_div]
    congr 1
    have hadd : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [hadd, Real.rpow_add hk1_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hrpow]
  exact one_div_le_one_div_of_le (by positivity) hprod

/-- Summability of the general CRE + CE sum majorant series
`∑' k, √2 / ((k + 1) * √(k + 2))`. -/
theorem summable_generalCRESumBoundCoeff :
    Summable fun k : ℕ ↦ Real.sqrt 2 / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 2)) := by
  have h := summable_one_div_mul_sqrt_add_two.mul_left (Real.sqrt 2)
  refine h.congr fun k ↦ ?_
  ring

/-- Factorization of `∑' k, √2 / ((k + 1) * √(k + 2))` as
`√2 * ∑' k, 1 / ((k + 1) * √(k + 2))`. -/
theorem tsum_generalCRESumBoundCoeff_eq_sqrt_two_mul :
    (∑' k : ℕ, Real.sqrt 2 / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 2))) =
      Real.sqrt 2 * ∑' k : ℕ, 1 / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 2)) := by
  rw [← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  ring

private lemma generalCRESumBoundCoeff_le_sub (k : ℕ) :
    Real.sqrt 2 / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 2)) ≤
      2 * Real.sqrt 2 / Real.sqrt ((k : ℝ) + 4 / 5) -
        2 * Real.sqrt 2 / Real.sqrt (((k + 1 : ℕ) : ℝ) + 4 / 5) := by
  set u : ℝ := Real.sqrt ((k : ℝ) + 4 / 5)
  set v : ℝ := Real.sqrt ((k : ℝ) + 9 / 5)
  have _hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (by linarith)
  have hu_sq : u ^ 2 = (k : ℝ) + 4 / 5 := Real.sq_sqrt (by linarith)
  have hv_sq : v ^ 2 = (k : ℝ) + 9 / 5 := Real.sq_sqrt (by linarith)
  have hv_cast : ((k + 1 : ℕ) : ℝ) + 4 / 5 = (k : ℝ) + 9 / 5 := by push_cast; ring
  have hdiff : 2 * Real.sqrt 2 / u - 2 * Real.sqrt 2 / Real.sqrt (((k + 1 : ℕ) : ℝ) + 4 / 5) =
      2 * Real.sqrt 2 / (u * v * (u + v)) := by
    rw [hv_cast]
    change 2 * Real.sqrt 2 / u - 2 * Real.sqrt 2 / v = 2 * Real.sqrt 2 / (u * v * (u + v))
    have huv_pos : 0 < u + v := add_pos hu_pos hv_pos
    field_simp [hu_pos.ne', hv_pos.ne', huv_pos.ne']
    nlinarith [hu_sq, hv_sq]
  rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
  have hle_sq : (u * v * (u + v)) ^ 2 ≤ (2 * ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 2)) ^ 2 := by
    set m : ℝ := (k : ℝ) + 13 / 10
    have hm_nn : 0 ≤ m := by dsimp [m]; linarith
    have huv_sq : (u * v) ^ 2 = m ^ 2 - 1 / 4 := by
      rw [mul_pow, hu_sq, hv_sq]; dsimp [m]; ring
    have huv_le : u * v ≤ m := by
      have _hsq : (u * v) ^ 2 ≤ m ^ 2 := by linarith
      nlinarith [mul_nonneg hu_pos.le hv_pos.le]
    have hsum_sq : u ^ 2 + v ^ 2 = 2 * m := by
      rw [hu_sq, hv_sq]; dsimp [m]; ring
    have hleft : (u * v * (u + v)) ^ 2 ≤ 4 * m * (m ^ 2 - 1 / 4) := by
      calc
        (u * v * (u + v)) ^ 2
            = (u * v) ^ 2 * (u ^ 2 + v ^ 2 + 2 * (u * v)) := by ring
        _ = (m ^ 2 - 1 / 4) * (2 * m + 2 * (u * v)) := by rw [huv_sq, hsum_sq]
        _ ≤ (m ^ 2 - 1 / 4) * (2 * m + 2 * m) := by
              gcongr
              dsimp [m]; nlinarith
        _ = 4 * m * (m ^ 2 - 1 / 4) := by ring
    have hpoly : (2 * ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 2)) ^ 2 - 4 * m * (m ^ 2 - 1 / 4) =
        (2 / 5 : ℝ) * (k : ℝ) ^ 2 + (18 / 25 : ℝ) * (k : ℝ) + 64 / 125 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      dsimp [m]; ring
    linarith [hpoly,
      show (0 : ℝ) ≤ (2 / 5 : ℝ) * (k : ℝ) ^ 2 + (18 / 25 : ℝ) * (k : ℝ) + 64 / 125 by
        positivity]
  have _h1 : 0 ≤ u * v * (u + v) := by positivity
  have h2 : 0 ≤ 2 * ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 2) := by positivity
  have hsqrt_le : u * v * (u + v) ≤ 2 * ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 2) := by
    nlinarith [hle_sq]
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  calc
    Real.sqrt 2 * (u * v * (u + v))
        ≤ Real.sqrt 2 * (2 * ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hsqrt_le hs2
    _ = 2 * Real.sqrt 2 * (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 2)) := by ring

private def s4HiCheck : Bool :=
  ((List.range 15).map (fun k ↦ termSqrtHi 2 ((k + 1) ^ 2 * (k + 2)) 100000)).sum +
    termSqrtHi 40 79 100000 < 309000 &&
  (List.range 15).all (fun k ↦ checkHi 2 ((k + 1) ^ 2 * (k + 2)) 100000) &&
  checkHi 40 79 100000

private lemma s4HiCheck_eq_true : s4HiCheck = true := by decide

/-- Strict upper bound `∑' k, √2 / ((k + 1) * √(k + 2)) < 3.09`. -/
theorem tsum_generalCRESumBoundCoeff_lt_three_zero_nine :
    (∑' k : ℕ, Real.sqrt 2 / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 2))) < (3.09 : ℝ) := by
  let a : ℕ → ℝ := fun k ↦ Real.sqrt 2 / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 2))
  let g : ℕ → ℝ := fun j ↦ 2 * Real.sqrt 2 / Real.sqrt (((j + 15 : ℕ) : ℝ) + 4 / 5)
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have hfun : g = fun j : ℕ ↦ (2 * Real.sqrt 2) / Real.sqrt (1 * (j : ℝ) + 79 / 5) := by
      funext j; dsimp [g]; push_cast; ring_nf
    rw [hfun]
    exact tendsto_const_div_sqrt_linear one_pos
  have hg_anti : ∀ j : ℕ, g (j + 1) ≤ g j := fun j ↦ by
    dsimp [g]
    refine div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity)) ?_
    refine Real.sqrt_le_sqrt ?_
    push_cast; linarith
  have hbound := tsum_le_sum_add_of_le_sub (a := a) (g := g) 15 summable_generalCRESumBoundCoeff
    hg_lim hg_anti fun j ↦ by
      simpa only [a, g, show j + 15 + 1 = j + 16 by omega] using
        generalCRESumBoundCoeff_le_sub (j + 15)
  have hchk := s4HiCheck_eq_true
  simp only [s4HiCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hchk
  rcases hchk with ⟨⟨hsum_nat, hterms⟩, htail⟩
  have hsum_cast : (((∑ k ∈ Finset.range 15, termSqrtHi 2 ((k + 1) ^ 2 * (k + 2)) 100000) +
        termSqrtHi 40 79 100000 : ℕ) : ℝ) < 309000 := by
    rw [← list_map_range_sum_eq]
    exact_mod_cast hsum_nat
  have hpart_le : ∑ k ∈ Finset.range 15, a k ≤
      ∑ k ∈ Finset.range 15,
        (termSqrtHi 2 ((k + 1) ^ 2 * (k + 2)) 100000 : ℝ) / 100000 := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk15 : k < 15 := Finset.mem_range.mp hk
    have hc : checkHi 2 ((k + 1) ^ 2 * (k + 2)) 100000 = true := hterms k hk15
    simp only [checkHi, decide_eq_true_eq] at hc
    have hsq := sqrt_div_le_div_of_le_sq_mul (by positivity) (by norm_num) hc
    have ha_eq : a k = Real.sqrt (2 / (((k + 1) ^ 2 * (k + 2) : ℕ) : ℝ)) := by
      dsimp [a]
      rw [← sqrt_two_div_mul_sqrt_eq_sqrt_div (by positivity) (by positivity)]
      push_cast; ring_nf
    simpa only [Nat.cast_ofNat, ha_eq] using hsq
  have htail_le : g 0 ≤ (termSqrtHi 40 79 100000 : ℝ) / 100000 := by
    simp only [checkHi, decide_eq_true_eq] at htail
    have hsq := sqrt_div_le_div_of_le_sq_mul (by norm_num) (by norm_num) htail
    have hg0_eq : g 0 = Real.sqrt ((40 : ℝ) / (79 : ℝ)) := by
      have hnn : 0 ≤ g 0 := by dsimp [g]; positivity
      rw [← Real.sqrt_sq hnn]
      congr 1
      dsimp [g]
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
      norm_num
    simpa only [Nat.cast_ofNat, hg0_eq] using hsq
  have hdiv_sum : (((∑ k ∈ Finset.range 15, termSqrtHi 2 ((k + 1) ^ 2 * (k + 2)) 100000) +
        termSqrtHi 40 79 100000 : ℕ) : ℝ) / 100000 < (3.09 : ℝ) := by
    rw [div_lt_iff₀ (by norm_num)]
    linarith
  have hcomb : (∑ k ∈ Finset.range 15, a k) + g 0 ≤
      (((∑ k ∈ Finset.range 15, termSqrtHi 2 ((k + 1) ^ 2 * (k + 2)) 100000) +
        termSqrtHi 40 79 100000 : ℕ) : ℝ) / 100000 := by
    push_cast
    rw [add_div, Finset.sum_div]
    exact add_le_add hpart_le htail_le
  exact lt_of_le_of_lt (hbound.trans hcomb) hdiv_sum

/-- Strict upper bound `∑' k, √2 / ((k + 1) * √(k + 2)) < 3.10`. -/
theorem tsum_generalCRESumBoundCoeff_lt :
    (∑' k : ℕ, Real.sqrt 2 / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 2))) < (3.10 : ℝ) :=
  lt_trans tsum_generalCRESumBoundCoeff_lt_three_zero_nine (by norm_num)

private lemma sub_le_generalCRESumBoundCoeff (k : ℕ) :
    2 * Real.sqrt 2 / Real.sqrt ((k : ℝ) + 1) -
        2 * Real.sqrt 2 / Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) ≤
      Real.sqrt 2 / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 2)) := by
  set u : ℝ := Real.sqrt ((k : ℝ) + 1)
  set v : ℝ := Real.sqrt ((k : ℝ) + 2)
  have _hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (by linarith)
  have hu_sq : u ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by linarith)
  have hv_sq : v ^ 2 = (k : ℝ) + 2 := Real.sq_sqrt (by linarith)
  have hv_cast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
  have hdiff : 2 * Real.sqrt 2 / u - 2 * Real.sqrt 2 / Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) =
      2 * Real.sqrt 2 / (u * v * (u + v)) := by
    rw [hv_cast]
    change 2 * Real.sqrt 2 / u - 2 * Real.sqrt 2 / v = 2 * Real.sqrt 2 / (u * v * (u + v))
    have huv_pos : 0 < u + v := add_pos hu_pos hv_pos
    field_simp [hu_pos.ne', hv_pos.ne', huv_pos.ne']
    nlinarith [hu_sq, hv_sq]
  rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
  have huv_ge : (k : ℝ) + 1 ≤ u * v := by
    have _hsq : ((k : ℝ) + 1) ^ 2 ≤ (u * v) ^ 2 := by
      rw [mul_pow, hu_sq, hv_sq]
      nlinarith
    nlinarith [mul_nonneg hu_pos.le hv_pos.le]
  have hdenom_le : 2 * ((k : ℝ) + 1) * v ≤ u * v * (u + v) := by
    calc
      2 * ((k : ℝ) + 1) * v
          = (((k : ℝ) + 1) + ((k : ℝ) + 1)) * v := by ring
      _ ≤ (u ^ 2 + u * v) * v := by gcongr; rw [hu_sq]
      _ = u * v * (u + v) := by ring
  calc
    2 * Real.sqrt 2 * (((k : ℝ) + 1) * v)
        = Real.sqrt 2 * (2 * ((k : ℝ) + 1) * v) := by ring
    _ ≤ Real.sqrt 2 * (u * v * (u + v)) :=
          mul_le_mul_of_nonneg_left hdenom_le (Real.sqrt_nonneg 2)

private def s4LoCheck : Bool :=
  ((List.range 10).map (fun k ↦ termSqrtLo 2 ((k + 1) ^ 2 * (k + 2)) 100000)).sum +
    termSqrtLo 8 11 100000 > 308000 &&
  (List.range 10).all (fun k ↦ checkLo 2 ((k + 1) ^ 2 * (k + 2)) 100000) &&
  checkLo 8 11 100000

private lemma s4LoCheck_eq_true : s4LoCheck = true := by decide

/-- Strict lower bound `3.08 < ∑' k, √2 / ((k + 1) * √(k + 2))`. -/
theorem tsum_generalCRESumBoundCoeff_gt :
    (3.08 : ℝ) < ∑' k : ℕ, Real.sqrt 2 / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 2)) := by
  let a : ℕ → ℝ := fun k ↦ Real.sqrt 2 / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 2))
  let g : ℕ → ℝ := fun j ↦ 2 * Real.sqrt 2 / Real.sqrt (((j + 10 : ℕ) : ℝ) + 1)
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have hfun : g = fun j : ℕ ↦ (2 * Real.sqrt 2) / Real.sqrt (1 * (j : ℝ) + 11) := by
      funext j; dsimp [g]; push_cast; ring_nf
    rw [hfun]
    exact tendsto_const_div_sqrt_linear one_pos
  have hg_anti : ∀ j : ℕ, g (j + 1) ≤ g j := fun j ↦ by
    dsimp [g]
    refine div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity)) ?_
    refine Real.sqrt_le_sqrt ?_
    push_cast; linarith
  have hbound := sum_add_le_tsum_of_sub_le (a := a) (g := g) 10 summable_generalCRESumBoundCoeff
    hg_lim hg_anti fun j ↦ by
      simpa only [a, g, show j + 10 + 1 = j + 11 by omega] using
        sub_le_generalCRESumBoundCoeff (j + 10)
  have hchk := s4LoCheck_eq_true
  simp only [s4LoCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hchk
  rcases hchk with ⟨⟨hsum_nat, hterms⟩, htail⟩
  have hsum_cast : (308000 : ℝ) <
      (((∑ k ∈ Finset.range 10, termSqrtLo 2 ((k + 1) ^ 2 * (k + 2)) 100000) +
        termSqrtLo 8 11 100000 : ℕ) : ℝ) := by
    rw [← list_map_range_sum_eq]
    exact_mod_cast hsum_nat
  have hpart_le : (∑ k ∈ Finset.range 10,
      (termSqrtLo 2 ((k + 1) ^ 2 * (k + 2)) 100000 : ℝ) / 100000) ≤
      ∑ k ∈ Finset.range 10, a k := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk10 : k < 10 := Finset.mem_range.mp hk
    have hc : checkLo 2 ((k + 1) ^ 2 * (k + 2)) 100000 = true := hterms k hk10
    simp only [checkLo, decide_eq_true_eq] at hc
    have hsq := div_le_sqrt_div_of_sq_mul_le (by positivity) (by norm_num) hc
    have ha_eq : a k = Real.sqrt (2 / (((k + 1) ^ 2 * (k + 2) : ℕ) : ℝ)) := by
      dsimp [a]
      rw [← sqrt_two_div_mul_sqrt_eq_sqrt_div (by positivity) (by positivity)]
      push_cast; ring_nf
    simpa only [Nat.cast_ofNat, ha_eq] using hsq
  have htail_le : (termSqrtLo 8 11 100000 : ℝ) / 100000 ≤ g 0 := by
    simp only [checkLo, decide_eq_true_eq] at htail
    have hsq := div_le_sqrt_div_of_sq_mul_le (by norm_num) (by norm_num) htail
    have hg0_eq : g 0 = Real.sqrt ((8 : ℝ) / (11 : ℝ)) := by
      have hnn : 0 ≤ g 0 := by dsimp [g]; positivity
      rw [← Real.sqrt_sq hnn]
      congr 1
      dsimp [g]
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
      norm_num
    simpa only [Nat.cast_ofNat, hg0_eq] using hsq
  have hdiv_sum : (3.08 : ℝ) <
      (((∑ k ∈ Finset.range 10, termSqrtLo 2 ((k + 1) ^ 2 * (k + 2)) 100000) +
        termSqrtLo 8 11 100000 : ℕ) : ℝ) / 100000 := by
    rw [lt_div_iff₀ (by norm_num)]
    linarith
  have hcomb : (((∑ k ∈ Finset.range 10, termSqrtLo 2 ((k + 1) ^ 2 * (k + 2)) 100000) +
        termSqrtLo 8 11 100000 : ℕ) : ℝ) / 100000 ≤
      (∑ k ∈ Finset.range 10, a k) + g 0 := by
    push_cast
    rw [add_div, Finset.sum_div]
    exact add_le_add hpart_le htail_le
  exact lt_of_lt_of_le (lt_of_lt_of_le hdiv_sum hcomb) hbound

/-- Summability of the symmetric CRE + CE sum majorant series. -/
theorem summable_symmRangeSumBoundCoeff :
    Summable fun k : ℕ ↦
      (Real.sqrt 2 / ((k : ℝ) + 1)) *
        Real.sqrt (1 / (2 * (k : ℝ) + 3) - ProbabilityTheory.beta (k + 2) (k + 2)) := by
  have h := summable_symmArnoldBalakrishnanKernel.mul_left (Real.sqrt 2)
  refine h.congr fun k ↦ ?_
  ring

/-- Factorization of the symmetric CRE + CE sum majorant series. -/
theorem tsum_symmRangeSumBoundCoeff_eq_sqrt_two_mul :
    (∑' k : ℕ, (Real.sqrt 2 / ((k : ℝ) + 1)) *
        Real.sqrt (1 / (2 * (k : ℝ) + 3) - ProbabilityTheory.beta (k + 2) (k + 2))) =
      Real.sqrt 2 * ∑' k : ℕ, (1 / ((k : ℝ) + 1)) *
        Real.sqrt (1 / (2 * (k : ℝ) + 3) - ProbabilityTheory.beta (k + 2) (k + 2)) := by
  rw [← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  ring

end SumSeries

end PaperLib.InformationTheory
