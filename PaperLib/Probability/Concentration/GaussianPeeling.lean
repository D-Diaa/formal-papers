/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.MeasureTheory.Measure.Real

/-!
# Range-Peeling Concentration Inequalities

This module develops range-peeling concentration inequalities on general finite measure spaces,
complementing `PaperLib.Probability.Concentration.SubgaussianPeeling` and
`PaperLib.Probability.Concentration.SelfNormalizedPeeling` without requiring measurability
of supremum events:

1. **General monotone-range peeling**: `ProbabilityTheory.measureReal_peeling_monotone_range_le`
   proves the `exp (-a * μ₀ ^ 2)` bound for any nondecreasing `g : ℝ → ℝ` on `[0, ∞)` with
   `μ₀ ≤ g r` (`μ₀ > 0`) via dyadic range slicing, cofinal exhaustion, and
   `MeasureTheory.measure_iUnion_eq_iSup_accumulate` (without continuity or unboundedness of `g`),
   together with `ProbabilityTheory.measureReal_peeling_monotone_range_two_mul_le`.
2. **Continuous unbounded range peeling & affine specialization**:
   `ProbabilityTheory.measureReal_peeling_continuous_range_le` and
   `ProbabilityTheory.measureReal_peeling_continuous_range_two_mul_le` sharpen the exponent to
   `4 * a * μ₀ ^ 2` via `intermediate_value_Icc` when `g` is continuous and unbounded above on
   `[0, ∞)`, specializing to affine thresholds `g r = μ₀ + c * r` (`≤` and `<`).
3. **Non-vacuity and sharpness witnesses**:
   `ProbabilityTheory.exists_peeling_continuous_witness` shows joint satisfiability on a fair coin,
   while `ProbabilityTheory.exists_peeling_discontinuous_counterexample_to_four` and
   `ProbabilityTheory.exists_peeling_bounded_continuous_counterexample_to_four` show that both
   continuity and unboundedness of `g` are needed for the `4 * a * μ₀ ^ 2` exponent.

## Main declarations

* `ProbabilityTheory.measureReal_peeling_monotone_range_le`
* `ProbabilityTheory.measureReal_peeling_monotone_range_two_mul_le`
* `ProbabilityTheory.measureReal_peeling_continuous_range_le`
* `ProbabilityTheory.measureReal_peeling_continuous_range_two_mul_le`
* `ProbabilityTheory.measureReal_peeling_affine_range_le`
* `ProbabilityTheory.measureReal_peeling_affine_range_two_mul_le`
* `ProbabilityTheory.measureReal_peeling_affine_range_lt_le`
* `ProbabilityTheory.measureReal_peeling_affine_range_lt_two_mul_le`
* `ProbabilityTheory.exists_peeling_continuous_witness`
* `ProbabilityTheory.exists_peeling_discontinuous_counterexample_to_four`
* `ProbabilityTheory.exists_peeling_bounded_continuous_counterexample_to_four`
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Arithmetic, covering, and measure-summation helpers -/

private lemma three_mul_add_one_le_four_pow (m : ℕ) : 3 * m + 1 ≤ 4 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    calc 3 * (m + 1) + 1 = 3 * m + 4 := by ring
      _ ≤ 4 * (3 * m + 1) := by omega
      _ ≤ 4 * 4 ^ m := Nat.mul_le_mul_left 4 ih
      _ = 4 ^ (m + 1) := by ring

private lemma exists_dyadic_range_slice {V : Type*} {g : ℝ → ℝ} {q : V → ℝ} {μ₀ : ℝ}
    (hq : ∀ v, 0 ≤ q v) (hμ₀_pos : 0 < μ₀) (hμ₀ : ∀ r, 0 ≤ r → μ₀ ≤ g r) (v : V) :
    ∃ m : ℕ, (2 : ℝ) ^ m * μ₀ ≤ g (q v) ∧ g (q v) < (2 : ℝ) ^ (m + 1) * μ₀ := by
  have hdiv : 1 ≤ g (q v) / μ₀ := (one_le_div hμ₀_pos).mpr (hμ₀ (q v) (hq v))
  obtain ⟨m, hm_lo, hm_hi⟩ := exists_nat_pow_near hdiv (by norm_num : (1 : ℝ) < 2)
  exact ⟨m, (le_div_iff₀ hμ₀_pos).mp hm_lo, (div_lt_iff₀ hμ₀_pos).mp hm_hi⟩

private lemma cumulative_max_in_set {R : Set ℝ} {w : ℕ → ℝ} (hwR : ∀ k, w k ∈ R) :
    ∃ u : ℕ → ℝ, (∀ k, u k ∈ R) ∧ Monotone u ∧ (∀ k, w k ≤ u k) := by
  let u : ℕ → ℝ := Nat.rec (w 0) (fun k uk ↦ max uk (w (k + 1)))
  refine ⟨u, fun k ↦ ?_, monotone_nat_of_le_succ fun k ↦ le_max_left _ _, fun k ↦ ?_⟩
  · induction k with
    | zero => exact hwR 0
    | succ k ih =>
      dsimp [u]
      rcases le_total (u k) (w (k + 1)) with h | h
      · rw [max_eq_right h]; exact hwR (k + 1)
      · rw [max_eq_left h]; exact ih
  · cases k with | zero => exact le_rfl | succ k => exact le_max_right _ _

private lemma exists_cofinal_monotone_seq (R : Set ℝ) (hR_ne : R.Nonempty) :
    ∃ u : ℕ → ℝ, (∀ k, u k ∈ R) ∧ Monotone u ∧ (∀ r ∈ R, ∃ k : ℕ, r ≤ u k) := by
  by_cases hbdd : BddAbove R
  · by_cases hs : sSup R ∈ R
    · exact ⟨fun _ ↦ sSup R, fun _ ↦ hs, monotone_const, fun r hr ↦ ⟨0, le_csSup hbdd hr⟩⟩
    · have hw : ∀ k : ℕ, ∃ w ∈ R, sSup R - 1 / ((k : ℝ) + 1) < w := fun k ↦
        exists_lt_of_lt_csSup hR_ne (sub_lt_self _ (by positivity))
      choose w hwR hwlt using hw
      obtain ⟨u, huR, hu_mono, hwu⟩ := cumulative_max_in_set hwR
      refine ⟨u, huR, hu_mono, fun r hr ↦ ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt
        (sub_pos.mpr (lt_of_le_of_ne (le_csSup hbdd hr) (fun heq ↦ hs (heq ▸ hr))))
      have hk' : 1 / ((k : ℝ) + 1) < sSup R - r := by simpa [Nat.cast_add, Nat.cast_one] using hk
      exact ⟨k, le_of_lt (lt_of_lt_of_le (lt_trans (by linarith) (hwlt k)) (hwu k))⟩
  · have hw : ∀ k : ℕ, ∃ w ∈ R, (k : ℝ) < w := fun k ↦ not_bddAbove_iff.mp hbdd k
    choose w hwR hwlt using hw
    obtain ⟨u, huR, hu_mono, hwu⟩ := cumulative_max_in_set hwR
    exact ⟨u, huR, hu_mono, fun r _ ↦
      let ⟨k, hk⟩ := exists_nat_gt r; ⟨k, le_of_lt (lt_of_lt_of_le (lt_trans hk (hwlt k)) (hwu k))⟩⟩

private lemma ofReal_mul_exp_neg_four_pow_le {C u v : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hlin : u + (m : ℝ) * v ≤ u * (4 : ℝ) ^ m) :
    ENNReal.ofReal (C * Real.exp (-(u * (4 : ℝ) ^ m))) ≤
      ENNReal.ofReal (C * Real.exp (-u) * (Real.exp (-v)) ^ m) := by
  refine ENNReal.ofReal_le_ofReal ?_
  have harg : -(u * (4 : ℝ) ^ m) ≤ -u + (m : ℝ) * (-v) := by linarith
  have hexp : Real.exp (-(u * (4 : ℝ) ^ m)) ≤ Real.exp (-u) * (Real.exp (-v)) ^ m := by
    calc Real.exp (-(u * (4 : ℝ) ^ m)) ≤ Real.exp (-u + (m : ℝ) * (-v)) := Real.exp_le_exp.mpr harg
      _ = Real.exp (-u) * (Real.exp (-v)) ^ m := by rw [Real.exp_add, Real.exp_nat_mul]
  calc C * Real.exp (-(u * (4 : ℝ) ^ m)) ≤ C * (Real.exp (-u) * (Real.exp (-v)) ^ m) :=
        mul_le_mul_of_nonneg_left hexp hC
    _ = C * Real.exp (-u) * (Real.exp (-v)) ^ m := by ring

private lemma measureReal_iUnion_le_geometric_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Set Ω} {B : ℕ → Set Ω} (hcover : A ⊆ ⋃ m : ℕ, B m) {C0 r : ℝ} (hC0 : 0 ≤ C0)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hslice : ∀ m : ℕ, P (B m) ≤ ENNReal.ofReal (C0 * r ^ m)) :
    P.real A ≤ C0 / (1 - r) := by
  have hsumm : Summable (fun m : ℕ ↦ C0 * r ^ m) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C0
  have hnonneg : ∀ m : ℕ, 0 ≤ C0 * r ^ m := fun m ↦ mul_nonneg hC0 (pow_nonneg hr0 m)
  have htsum_eq : ∑' m : ℕ, C0 * r ^ m = C0 / (1 - r) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  have hP_le : P A ≤ ENNReal.ofReal (C0 / (1 - r)) :=
    calc P A ≤ P (⋃ m : ℕ, B m) := measure_mono hcover
      _ ≤ ∑' m : ℕ, P (B m) := measure_iUnion_le B
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (C0 * r ^ m) := tsum_le_tsum hslice
      _ = ENNReal.ofReal (∑' m : ℕ, C0 * r ^ m) :=
        (ENNReal.ofReal_tsum_of_nonneg hnonneg hsumm).symm
      _ = ENNReal.ofReal (C0 / (1 - r)) := by rw [htsum_eq]
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg hC0 (sub_pos.mpr hr1).le) hP_le

private lemma le_two_mul_of_div_one_sub_exp {x C y : ℝ} (hC : 0 ≤ C) (hy : Real.log 2 ≤ y)
    (hx : x ≤ C / (1 - Real.exp (-y))) : x ≤ 2 * C := by
  have hexp_le : Real.exp (-y) ≤ 1 / 2 := by
    have h1 : Real.exp (-y) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (neg_le_neg hy)
    simpa [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using h1
  have hinv : (1 - Real.exp (-y))⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
  have hdiv : C / (1 - Real.exp (-y)) ≤ 2 * C := by
    calc C / (1 - Real.exp (-y)) = C * (1 - Real.exp (-y))⁻¹ := div_eq_mul_inv _ _
      _ ≤ C * 2 := mul_le_mul_of_nonneg_left hinv hC
      _ = 2 * C := mul_comm _ _
  exact le_trans hx hdiv

/-! ### 2. General monotone-range peeling -/

/-- General monotone-range peeling inequality on finite measure spaces.

Given `q : V → ℝ` (`0 ≤ q v`), a function `g : ℝ → ℝ` monotone on `[0, ∞)` with lower bound
`μ₀ ≤ g r` (`μ₀ > 0`), and slice-level exponential tail bounds
`P.real {ω | ∃ v, q v ≤ r ∧ g r ≤ f v ω} ≤ C * exp (-a * g r ^ 2)` for all `r ≥ 0`, the peeled
event `{ω | ∃ v, 2 * g (q v) ≤ f v ω}` has `P.real`-measure at most
`C * exp (-a * μ₀ ^ 2) / (1 - exp (-3 * a * μ₀ ^ 2))`. Neither continuity nor unboundedness of
`g`, nor measurability of the supremum events, is required. -/
theorem measureReal_peeling_monotone_range_le
    {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : V → Ω → ℝ} {q : V → ℝ} {g : ℝ → ℝ}
    (hq : ∀ v, 0 ≤ q v) (hg_mono : MonotoneOn g (Set.Ici 0))
    {μ₀ C a : ℝ} (hμ₀_pos : 0 < μ₀) (hμ₀ : ∀ r, 0 ≤ r → μ₀ ≤ g r)
    (hC : 0 ≤ C) (ha : 0 < a)
    (htail : ∀ r, 0 ≤ r →
      P.real {ω | ∃ v, q v ≤ r ∧ g r ≤ f v ω} ≤ C * Real.exp (-a * g r ^ 2)) :
    P.real {ω | ∃ v, 2 * g (q v) ≤ f v ω} ≤
      C * Real.exp (-a * μ₀ ^ 2) / (1 - Real.exp (-3 * a * μ₀ ^ 2)) := by
  let S : ℕ → Set V := fun m ↦
    {v : V | (2 : ℝ) ^ m * μ₀ ≤ g (q v) ∧ g (q v) < (2 : ℝ) ^ (m + 1) * μ₀}
  let B : ℕ → Set Ω := fun m ↦ {ω | ∃ v ∈ S m, 2 * g (q v) ≤ f v ω}
  have hcover : {ω | ∃ v, 2 * g (q v) ≤ f v ω} ⊆ ⋃ m : ℕ, B m := by
    rintro ω ⟨v, hv⟩
    obtain ⟨m, hm_lo, hm_hi⟩ := exists_dyadic_range_slice hq hμ₀_pos hμ₀ v
    exact Set.mem_iUnion.mpr ⟨m, v, ⟨hm_lo, hm_hi⟩, hv⟩
  have hslice_enn : ∀ m : ℕ,
      P (B m) ≤ ENNReal.ofReal (C * Real.exp (-a * μ₀ ^ 2) * (Real.exp (-3 * a * μ₀ ^ 2)) ^ m) := by
    intro m
    have hBm_pow : P (B m) ≤ ENNReal.ofReal (C * Real.exp (-a * μ₀ ^ 2 * (4 : ℝ) ^ m)) := by
      by_cases hSm : (S m).Nonempty
      · obtain ⟨v₀, hv₀_lo, hv₀_hi⟩ := hSm
        obtain ⟨u, huR, hu_mono, hu_cof⟩ := exists_cofinal_monotone_seq
          {r : ℝ | q v₀ ≤ r ∧ g r < (2 : ℝ) ^ (m + 1) * μ₀} ⟨q v₀, le_rfl, hv₀_hi⟩
        let E : ℕ → Set Ω := fun k ↦ {ω | ∃ v ∈ S m, q v ≤ u k ∧ 2 * g (q v) ≤ f v ω}
        have hBm_sub : B m ⊆ ⋃ k : ℕ, E k := by
          rintro ω ⟨v, hvS, hv⟩
          rcases le_or_gt (q v) (q v₀) with hqv | hqv
          · exact Set.mem_iUnion.mpr ⟨0, v, hvS, le_trans hqv (huR 0).1, hv⟩
          · obtain ⟨k, hk⟩ := hu_cof (q v) ⟨le_of_lt hqv, hvS.2⟩
            exact Set.mem_iUnion.mpr ⟨k, v, hvS, hk, hv⟩
        have hE_mono : Monotone E := fun _ _ hk _ ⟨v, hvS, hqle, hv⟩ ↦
          ⟨v, hvS, le_trans hqle (hu_mono hk), hv⟩
        have hacc_eq : ∀ k : ℕ, Set.accumulate E k = E k := fun k ↦ by
          ext ω; simp only [Set.mem_accumulate]
          exact ⟨fun ⟨_, hj, hω⟩ ↦ hE_mono hj hω, fun hω ↦ ⟨k, le_rfl, hω⟩⟩
        have hEk_le : ∀ k : ℕ,
            P (E k) ≤ ENNReal.ofReal (C * Real.exp (-a * μ₀ ^ 2 * (4 : ℝ) ^ m)) := by
          intro k
          have huk_nn : 0 ≤ u k := le_trans (hq v₀) (huR k).1
          have hEk_sub : E k ⊆ {ω | ∃ v, q v ≤ u k ∧ g (u k) ≤ f v ω} := by
            rintro ω ⟨v, hvS, hqle, hv⟩
            have h1 : (2 : ℝ) ^ (m + 1) * μ₀ ≤ 2 * g (q v) := by
              rw [pow_succ', mul_assoc]; linarith [hvS.1]
            exact ⟨v, hqle, le_of_lt (lt_of_lt_of_le (huR k).2 (le_trans h1 hv))⟩
          have hmono_u : (2 : ℝ) ^ m * μ₀ ≤ g (u k) :=
            le_trans hv₀_lo (hg_mono (hq v₀) huk_nn (huR k).1)
          have hsq : μ₀ ^ 2 * (4 : ℝ) ^ m ≤ g (u k) ^ 2 := by
            have h0 : 0 ≤ (2 : ℝ) ^ m * μ₀ := mul_nonneg (by positivity) hμ₀_pos.le
            calc μ₀ ^ 2 * (4 : ℝ) ^ m = ((2 : ℝ) ^ m * μ₀) ^ 2 := by
                  rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num [mul_comm]
              _ ≤ g (u k) ^ 2 := by nlinarith
          have hexp_le : Real.exp (-a * g (u k) ^ 2) ≤ Real.exp (-a * μ₀ ^ 2 * (4 : ℝ) ^ m) :=
            Real.exp_le_exp.mpr (by nlinarith)
          rw [← ENNReal.ofReal_toReal (measure_ne_top P (E k))]
          exact ENNReal.ofReal_le_ofReal (le_trans (le_trans (measureReal_mono hEk_sub)
            (htail (u k) huk_nn)) (mul_le_mul_of_nonneg_left hexp_le hC))
        calc P (B m) ≤ P (⋃ k : ℕ, E k) := measure_mono hBm_sub
          _ = ⨆ k : ℕ, P (Set.accumulate E k) := measure_iUnion_eq_iSup_accumulate
          _ = ⨆ k : ℕ, P (E k) := by simp_rw [hacc_eq]
          _ ≤ ENNReal.ofReal (C * Real.exp (-a * μ₀ ^ 2 * (4 : ℝ) ^ m)) := iSup_le hEk_le
      · have hBm_empty : B m = ∅ := by
          ext ω; simp only [B, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨v, hvS, _⟩; exact hSm ⟨v, hvS⟩
        simp [hBm_empty]
    have h4m : (3 * (m : ℝ) + 1) ≤ (4 : ℝ) ^ m := by exact_mod_cast three_mul_add_one_le_four_pow m
    have haμ : 0 < a * μ₀ ^ 2 := mul_pos ha (sq_pos_of_pos hμ₀_pos)
    have hpow' := ofReal_mul_exp_neg_four_pow_le (u := a * μ₀ ^ 2) (v := 3 * a * μ₀ ^ 2)
      (m := m) hC (by nlinarith)
    rw [show -(a * μ₀ ^ 2 * (4 : ℝ) ^ m) = -a * μ₀ ^ 2 * (4 : ℝ) ^ m by ring,
      show -(a * μ₀ ^ 2) = -a * μ₀ ^ 2 by ring,
      show -(3 * a * μ₀ ^ 2) = -3 * a * μ₀ ^ 2 by ring] at hpow'
    exact le_trans hBm_pow hpow'
  have hr1 : Real.exp (-3 * a * μ₀ ^ 2) < 1 := by
    rw [Real.exp_lt_one_iff]; have : 0 < a * μ₀ ^ 2 := mul_pos ha (sq_pos_of_pos hμ₀_pos); linarith
  exact measureReal_iUnion_le_geometric_sum hcover (mul_nonneg hC (Real.exp_pos _).le)
    (Real.exp_pos _).le hr1 hslice_enn

/-- Simplified `2 * C * exp (-a * μ₀ ^ 2)` bound for general monotone-range peeling when
`Real.log 2 / 3 ≤ a * μ₀ ^ 2`. -/
theorem measureReal_peeling_monotone_range_two_mul_le
    {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : V → Ω → ℝ} {q : V → ℝ} {g : ℝ → ℝ}
    (hq : ∀ v, 0 ≤ q v) (hg_mono : MonotoneOn g (Set.Ici 0))
    {μ₀ C a : ℝ} (hμ₀_pos : 0 < μ₀) (hμ₀ : ∀ r, 0 ≤ r → μ₀ ≤ g r)
    (hC : 0 ≤ C) (ha : 0 < a) (hlog : Real.log 2 / 3 ≤ a * μ₀ ^ 2)
    (htail : ∀ r, 0 ≤ r →
      P.real {ω | ∃ v, q v ≤ r ∧ g r ≤ f v ω} ≤ C * Real.exp (-a * g r ^ 2)) :
    P.real {ω | ∃ v, 2 * g (q v) ≤ f v ω} ≤ 2 * C * Real.exp (-a * μ₀ ^ 2) := by
  have h1 := measureReal_peeling_monotone_range_le hq hg_mono hμ₀_pos hμ₀ hC ha htail
  rw [show (-3 * a * μ₀ ^ 2 : ℝ) = -(3 * a * μ₀ ^ 2) by ring] at h1
  simpa only [mul_assoc] using le_two_mul_of_div_one_sub_exp
    (mul_nonneg hC (Real.exp_pos _).le) (by linarith) h1

/-! ### 3. Continuous unbounded range peeling and affine specialization -/

private theorem measureReal_peeling_continuous_range_rel_le
    {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : V → Ω → ℝ} {q : V → ℝ} {g : ℝ → ℝ}
    (rel : ℝ → ℝ → Prop) (hrel : ∀ {x y z : ℝ}, x ≤ y → rel y z → rel x z)
    (hq : ∀ v, 0 ≤ q v) (hg_mono : MonotoneOn g (Set.Ici 0))
    (hg_cont : ContinuousOn g (Set.Ici 0)) (hg_unbdd : ∀ M : ℝ, ∃ r ≥ 0, M ≤ g r)
    {μ₀ C a : ℝ} (hμ₀_pos : 0 < μ₀) (hμ₀ : ∀ r, 0 ≤ r → μ₀ ≤ g r)
    (hC : 0 ≤ C) (ha : 0 < a)
    (htail : ∀ r, 0 ≤ r →
      P.real {ω | ∃ v, q v ≤ r ∧ rel (g r) (f v ω)} ≤ C * Real.exp (-a * g r ^ 2)) :
    P.real {ω | ∃ v, rel (2 * g (q v)) (f v ω)} ≤
      C * Real.exp (-4 * a * μ₀ ^ 2) / (1 - Real.exp (-4 * a * μ₀ ^ 2)) := by
  let S : ℕ → Set V := fun m ↦
    {v : V | (2 : ℝ) ^ m * μ₀ ≤ g (q v) ∧ g (q v) < (2 : ℝ) ^ (m + 1) * μ₀}
  let B : ℕ → Set Ω := fun m ↦ {ω | ∃ v ∈ S m, rel (2 * g (q v)) (f v ω)}
  have hcover : {ω | ∃ v, rel (2 * g (q v)) (f v ω)} ⊆ ⋃ m : ℕ, B m := by
    rintro ω ⟨v, hv⟩
    obtain ⟨m, hm_lo, hm_hi⟩ := exists_dyadic_range_slice hq hμ₀_pos hμ₀ v
    exact Set.mem_iUnion.mpr ⟨m, v, ⟨hm_lo, hm_hi⟩, hv⟩
  have hslice_enn : ∀ m : ℕ,
      P (B m) ≤
        ENNReal.ofReal (C * Real.exp (-4 * a * μ₀ ^ 2) * (Real.exp (-4 * a * μ₀ ^ 2)) ^ m) := by
    intro m
    have hBm_pow :
        P (B m) ≤ ENNReal.ofReal (C * Real.exp (-4 * a * μ₀ ^ 2 * (4 : ℝ) ^ m)) := by
      by_cases hSm : (S m).Nonempty
      · obtain ⟨v₀, _, hv₀_hi⟩ := hSm
        obtain ⟨r₁', hr₁'_nn, hr₁'_ge⟩ := hg_unbdd ((2 : ℝ) ^ (m + 1) * μ₀)
        have hr₁_ge : (2 : ℝ) ^ (m + 1) * μ₀ ≤ g (max (q v₀) r₁') := le_trans hr₁'_ge
          (hg_mono hr₁'_nn (le_trans hr₁'_nn (le_max_right _ _)) (le_max_right _ _))
        obtain ⟨r_m, hr_m_Icc, hr_m_eq⟩ := intermediate_value_Icc (le_max_left (q v₀) r₁')
          (hg_cont.mono (fun x hx ↦ le_trans (hq v₀) hx.1)) ⟨le_of_lt hv₀_hi, hr₁_ge⟩
        have hr_m_nn : 0 ≤ r_m := le_trans (hq v₀) hr_m_Icc.1
        have hBm_sub : B m ⊆ {ω | ∃ v, q v ≤ r_m ∧ rel (g r_m) (f v ω)} := by
          rintro ω ⟨v, hvS, hv⟩
          have hqv_le : q v ≤ r_m := by
            by_contra hnot
            exact absurd hvS.2 (not_lt_of_ge (hr_m_eq ▸ hg_mono hr_m_nn (hq v)
              (lt_of_not_ge hnot).le))
          have hgr_le : g r_m ≤ 2 * g (q v) := by
            rw [hr_m_eq, pow_succ', mul_assoc]; linarith [hvS.1]
          exact ⟨v, hqv_le, hrel hgr_le hv⟩
        have hP_real : P.real (B m) ≤ C * Real.exp (-4 * a * μ₀ ^ 2 * (4 : ℝ) ^ m) := by
          have htail_m := htail r_m hr_m_nn
          have hsq : g r_m ^ 2 = 4 * μ₀ ^ 2 * (4 : ℝ) ^ m := by
            rw [hr_m_eq, mul_pow, pow_add, pow_one, mul_pow, ← pow_mul, mul_comm m 2, pow_mul]
            norm_num; ring
          rw [hsq, show -a * (4 * μ₀ ^ 2 * (4 : ℝ) ^ m) = -4 * a * μ₀ ^ 2 * (4 : ℝ) ^ m by ring]
            at htail_m
          exact le_trans (measureReal_mono hBm_sub (μ := P)) htail_m
        rw [← ENNReal.ofReal_toReal (measure_ne_top P (B m))]
        exact ENNReal.ofReal_le_ofReal hP_real
      · have hBm_empty : B m = ∅ := by
          ext ω; simp only [B, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨v, hvS, _⟩; exact hSm ⟨v, hvS⟩
        simp [hBm_empty]
    have h4m : (m : ℝ) + 1 ≤ (4 : ℝ) ^ m := by
      have h3 := three_mul_add_one_le_four_pow m; exact_mod_cast (show m + 1 ≤ 4 ^ m by omega)
    have haμ : 0 < a * μ₀ ^ 2 := mul_pos ha (sq_pos_of_pos hμ₀_pos)
    have hpow' := ofReal_mul_exp_neg_four_pow_le (u := 4 * a * μ₀ ^ 2) (v := 4 * a * μ₀ ^ 2)
      (m := m) hC (by nlinarith)
    rw [show -(4 * a * μ₀ ^ 2 * (4 : ℝ) ^ m) = -4 * a * μ₀ ^ 2 * (4 : ℝ) ^ m by ring,
      show -(4 * a * μ₀ ^ 2) = -4 * a * μ₀ ^ 2 by ring] at hpow'
    exact le_trans hBm_pow hpow'
  have hr1 : Real.exp (-4 * a * μ₀ ^ 2) < 1 := by
    rw [Real.exp_lt_one_iff]; have : 0 < a * μ₀ ^ 2 := mul_pos ha (sq_pos_of_pos hμ₀_pos); linarith
  exact measureReal_iUnion_le_geometric_sum hcover (mul_nonneg hC (Real.exp_pos _).le)
    (Real.exp_pos _).le hr1 hslice_enn

/-- Sharp continuous unbounded range-peeling inequality (Raskutti–Wainwright–Yu type).

When `g : ℝ → ℝ` is monotone, continuous, and unbounded above on `[0, ∞)` with `μ₀ ≤ g r`
(`μ₀ > 0`), slice-level exponential tail bounds
`P.real {ω | ∃ v, q v ≤ r ∧ g r ≤ f v ω} ≤ C * exp (-a * g r ^ 2)` yield the improved exponent
`C * exp (-4 * a * μ₀ ^ 2) / (1 - exp (-4 * a * μ₀ ^ 2))` on `{ω | ∃ v, 2 * g (q v) ≤ f v ω}`
via intermediate-value slice endpoints. -/
theorem measureReal_peeling_continuous_range_le
    {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : V → Ω → ℝ} {q : V → ℝ} {g : ℝ → ℝ}
    (hq : ∀ v, 0 ≤ q v) (hg_mono : MonotoneOn g (Set.Ici 0))
    (hg_cont : ContinuousOn g (Set.Ici 0)) (hg_unbdd : ∀ M : ℝ, ∃ r ≥ 0, M ≤ g r)
    {μ₀ C a : ℝ} (hμ₀_pos : 0 < μ₀) (hμ₀ : ∀ r, 0 ≤ r → μ₀ ≤ g r)
    (hC : 0 ≤ C) (ha : 0 < a)
    (htail : ∀ r, 0 ≤ r →
      P.real {ω | ∃ v, q v ≤ r ∧ g r ≤ f v ω} ≤ C * Real.exp (-a * g r ^ 2)) :
    P.real {ω | ∃ v, 2 * g (q v) ≤ f v ω} ≤
      C * Real.exp (-4 * a * μ₀ ^ 2) / (1 - Real.exp (-4 * a * μ₀ ^ 2)) :=
  measureReal_peeling_continuous_range_rel_le (· ≤ ·) (fun h1 h2 ↦ le_trans h1 h2)
    hq hg_mono hg_cont hg_unbdd hμ₀_pos hμ₀ hC ha htail

/-- Simplified `2 * C * exp (-4 * a * μ₀ ^ 2)` bound for continuous unbounded range peeling when
`Real.log 2 ≤ 4 * a * μ₀ ^ 2`. -/
theorem measureReal_peeling_continuous_range_two_mul_le
    {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : V → Ω → ℝ} {q : V → ℝ} {g : ℝ → ℝ}
    (hq : ∀ v, 0 ≤ q v) (hg_mono : MonotoneOn g (Set.Ici 0))
    (hg_cont : ContinuousOn g (Set.Ici 0)) (hg_unbdd : ∀ M : ℝ, ∃ r ≥ 0, M ≤ g r)
    {μ₀ C a : ℝ} (hμ₀_pos : 0 < μ₀) (hμ₀ : ∀ r, 0 ≤ r → μ₀ ≤ g r)
    (hC : 0 ≤ C) (ha : 0 < a) (hlog : Real.log 2 ≤ 4 * a * μ₀ ^ 2)
    (htail : ∀ r, 0 ≤ r →
      P.real {ω | ∃ v, q v ≤ r ∧ g r ≤ f v ω} ≤ C * Real.exp (-a * g r ^ 2)) :
    P.real {ω | ∃ v, 2 * g (q v) ≤ f v ω} ≤ 2 * C * Real.exp (-4 * a * μ₀ ^ 2) := by
  have h1 := measureReal_peeling_continuous_range_le hq hg_mono hg_cont hg_unbdd
    hμ₀_pos hμ₀ hC ha htail
  have h2 := le_two_mul_of_div_one_sub_exp (mul_nonneg hC (Real.exp_pos _).le) hlog
    (by simpa only [neg_mul] using h1)
  simpa only [mul_assoc, neg_mul] using h2

private lemma affine_mono (μ₀ : ℝ) {c : ℝ} (hc : 0 < c) :
    MonotoneOn (fun r ↦ μ₀ + c * r) (Set.Ici 0) :=
  fun _ _ _ _ hr ↦ by nlinarith

private lemma affine_cont (μ₀ c : ℝ) : ContinuousOn (fun r ↦ μ₀ + c * r) (Set.Ici 0) :=
  (continuous_const.add (continuous_const.mul continuous_id)).continuousOn

private lemma affine_unbdd (μ₀ : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ M : ℝ, ∃ r ≥ 0, M ≤ μ₀ + c * r := fun M ↦
  ⟨max 0 ((M - μ₀) / c), le_max_left _ _,
    by linarith [(div_le_iff₀' hc).mp (le_max_right (0 : ℝ) ((M - μ₀) / c))]⟩

/-- Affine specialization (`g r = μ₀ + c * r`) of continuous range peeling for non-strict `≤`
deviations. -/
theorem measureReal_peeling_affine_range_le
    {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : V → Ω → ℝ} {q : V → ℝ} (hq : ∀ v, 0 ≤ q v)
    {μ₀ c C a : ℝ} (hμ₀ : 0 < μ₀) (hc : 0 < c) (hC : 0 ≤ C) (ha : 0 < a)
    (htail : ∀ r, 0 ≤ r →
      P.real {ω | ∃ v, q v ≤ r ∧ μ₀ + c * r ≤ f v ω} ≤ C * Real.exp (-a * (μ₀ + c * r) ^ 2)) :
    P.real {ω | ∃ v, 2 * (μ₀ + c * q v) ≤ f v ω} ≤
      C * Real.exp (-4 * a * μ₀ ^ 2) / (1 - Real.exp (-4 * a * μ₀ ^ 2)) :=
  measureReal_peeling_continuous_range_le hq (affine_mono μ₀ hc) (affine_cont μ₀ c)
    (affine_unbdd μ₀ hc) hμ₀ (fun r hr ↦ by nlinarith) hC ha htail

/-- Simplified `2 * C * exp (-4 * a * μ₀ ^ 2)` bound for affine range peeling (`g r = μ₀ + c * r`)
when `Real.log 2 ≤ 4 * a * μ₀ ^ 2`. -/
theorem measureReal_peeling_affine_range_two_mul_le
    {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : V → Ω → ℝ} {q : V → ℝ} (hq : ∀ v, 0 ≤ q v)
    {μ₀ c C a : ℝ} (hμ₀ : 0 < μ₀) (hc : 0 < c) (hC : 0 ≤ C) (ha : 0 < a)
    (hlog : Real.log 2 ≤ 4 * a * μ₀ ^ 2)
    (htail : ∀ r, 0 ≤ r →
      P.real {ω | ∃ v, q v ≤ r ∧ μ₀ + c * r ≤ f v ω} ≤ C * Real.exp (-a * (μ₀ + c * r) ^ 2)) :
    P.real {ω | ∃ v, 2 * (μ₀ + c * q v) ≤ f v ω} ≤ 2 * C * Real.exp (-4 * a * μ₀ ^ 2) :=
  measureReal_peeling_continuous_range_two_mul_le hq (affine_mono μ₀ hc) (affine_cont μ₀ c)
    (affine_unbdd μ₀ hc) hμ₀ (fun r hr ↦ by nlinarith) hC ha hlog htail

/-- Affine specialization (`g r = μ₀ + c * r`) of continuous range peeling for strict `<`
deviations under strict `<` slice tail bounds. -/
theorem measureReal_peeling_affine_range_lt_le
    {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : V → Ω → ℝ} {q : V → ℝ} (hq : ∀ v, 0 ≤ q v)
    {μ₀ c C a : ℝ} (hμ₀ : 0 < μ₀) (hc : 0 < c) (hC : 0 ≤ C) (ha : 0 < a)
    (htail : ∀ r, 0 ≤ r →
      P.real {ω | ∃ v, q v ≤ r ∧ μ₀ + c * r < f v ω} ≤ C * Real.exp (-a * (μ₀ + c * r) ^ 2)) :
    P.real {ω | ∃ v, 2 * (μ₀ + c * q v) < f v ω} ≤
      C * Real.exp (-4 * a * μ₀ ^ 2) / (1 - Real.exp (-4 * a * μ₀ ^ 2)) :=
  measureReal_peeling_continuous_range_rel_le (· < ·) (fun h1 h2 ↦ lt_of_le_of_lt h1 h2)
    hq (affine_mono μ₀ hc) (affine_cont μ₀ c) (affine_unbdd μ₀ hc) hμ₀ (fun r hr ↦ by nlinarith)
    hC ha htail

/-- Simplified `2 * C * exp (-4 * a * μ₀ ^ 2)` bound for strict `<` affine range peeling when
`Real.log 2 ≤ 4 * a * μ₀ ^ 2`. -/
theorem measureReal_peeling_affine_range_lt_two_mul_le
    {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : V → Ω → ℝ} {q : V → ℝ} (hq : ∀ v, 0 ≤ q v)
    {μ₀ c C a : ℝ} (hμ₀ : 0 < μ₀) (hc : 0 < c) (hC : 0 ≤ C) (ha : 0 < a)
    (hlog : Real.log 2 ≤ 4 * a * μ₀ ^ 2)
    (htail : ∀ r, 0 ≤ r →
      P.real {ω | ∃ v, q v ≤ r ∧ μ₀ + c * r < f v ω} ≤ C * Real.exp (-a * (μ₀ + c * r) ^ 2)) :
    P.real {ω | ∃ v, 2 * (μ₀ + c * q v) < f v ω} ≤ 2 * C * Real.exp (-4 * a * μ₀ ^ 2) := by
  have h1 := measureReal_peeling_affine_range_lt_le hq hμ₀ hc hC ha htail
  have h2 := le_two_mul_of_div_one_sub_exp (mul_nonneg hC (Real.exp_pos _).le) hlog
    (by simpa only [neg_mul] using h1)
  simpa only [mul_assoc, neg_mul] using h2

/-! ### 4. Concrete non-vacuity and sharpness witnesses -/

private noncomputable def twoPointBool (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + (1 - ENNReal.ofReal p) • Measure.dirac false

private lemma isProbabilityMeasure_twoPointBool {p : ℝ} (hp1 : p ≤ 1) :
    IsProbabilityMeasure (twoPointBool p) := by
  refine ⟨?_⟩
  rw [twoPointBool, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
    mul_one, mul_one]
  exact add_tsub_cancel_of_le (ENNReal.ofReal_le_one.mpr hp1)

private lemma twoPointBool_real_true {p : ℝ} (hp0 : 0 ≤ p) : (twoPointBool p).real {true} = p := by
  have htrue : twoPointBool p ({true} : Set Bool) = ENNReal.ofReal p := by
    simp [twoPointBool, smul_eq_mul]
  rw [Measure.real, htrue, ENNReal.toReal_ofReal hp0]

private def witnessF : Bool → Bool → ℝ := fun v ω ↦ if v = false ∧ ω = true then 2 else 0

private def witnessQ : Bool → ℝ := fun v ↦ if v = false then 0 else 1

private lemma witnessQ_nonneg (v : Bool) : 0 ≤ witnessQ v := by cases v <;> simp [witnessQ]

private lemma witness_event_real {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {g : ℝ → ℝ}
    (hg0 : g 0 = 1) (hg1 : 1 ≤ g 1) :
    (twoPointBool p).real {ω | ∃ v, 2 * g (witnessQ v) ≤ witnessF v ω} = p := by
  have := isProbabilityMeasure_twoPointBool hp1
  have heq : {ω | ∃ v, 2 * g (witnessQ v) ≤ witnessF v ω} = ({true} : Set Bool) := by
    ext ω; cases ω
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Bool.false_eq_true, iff_false,
        not_exists]
      intro v; cases v
      · simp [witnessF, witnessQ, hg0]
      · simp [witnessF, witnessQ]; linarith
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
      exact ⟨false, by norm_num [witnessF, witnessQ, hg0]⟩
  rw [heq, twoPointBool_real_true hp0]

private lemma witness_slice_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {g : ℝ → ℝ} {r : ℝ}
    (hgr : 1 ≤ g r) :
    (twoPointBool p).real {ω | ∃ v, witnessQ v ≤ r ∧ g r ≤ witnessF v ω} ≤ p := by
  have := isProbabilityMeasure_twoPointBool hp1
  have hsub : {ω | ∃ v, witnessQ v ≤ r ∧ g r ≤ witnessF v ω} ⊆ ({true} : Set Bool) := by
    intro ω ⟨v, _, hle⟩; cases ω
    · cases v <;> simp [witnessF] at hle <;> linarith
    · exact rfl
  simpa [twoPointBool_real_true hp0] using measureReal_mono hsub (μ := twoPointBool p)

/-- Non-vacuity witness on the fair-coin space `Bool`: all hypotheses of
`measureReal_peeling_continuous_range_two_mul_le` hold jointly while the peeled event has strictly
positive probability `1 / 2`. -/
theorem exists_peeling_continuous_witness :
    ∃ (P : Measure Bool) (f : Bool → Bool → ℝ) (q : Bool → ℝ) (g : ℝ → ℝ) (μ₀ C a : ℝ),
      IsProbabilityMeasure P ∧ (∀ v, 0 ≤ q v) ∧ MonotoneOn g (Set.Ici 0) ∧
        ContinuousOn g (Set.Ici 0) ∧ (∀ M : ℝ, ∃ r ≥ 0, M ≤ g r) ∧ 0 < μ₀ ∧
        (∀ r, 0 ≤ r → μ₀ ≤ g r) ∧ 0 ≤ C ∧ 0 < a ∧ Real.log 2 ≤ 4 * a * μ₀ ^ 2 ∧
        (∀ r, 0 ≤ r → P.real {ω | ∃ v, q v ≤ r ∧ g r ≤ f v ω} ≤ C * Real.exp (-a * g r ^ 2)) ∧
        0 < P.real {ω | ∃ v, 2 * g (q v) ≤ f v ω} ∧
        P.real {ω | ∃ v, 2 * g (q v) ≤ f v ω} ≤ 2 * C * Real.exp (-4 * a * μ₀ ^ 2) := by
  let P := twoPointBool (1 / 2)
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_twoPointBool (by norm_num)
  let g : ℝ → ℝ := fun r ↦ 1 + r
  let a : ℝ := Real.log 2 / 4
  have hg_mono : MonotoneOn g (Set.Ici 0) := fun _ _ _ _ h ↦ by dsimp [g]; linarith
  have hg_cont : ContinuousOn g (Set.Ici 0) := (continuous_const.add continuous_id).continuousOn
  have hg_unbdd : ∀ M : ℝ, ∃ r ≥ 0, M ≤ g r := fun M ↦
    ⟨max 0 (M - 1), le_max_left _ _, by dsimp [g]; linarith [le_max_right (0 : ℝ) (M - 1)]⟩
  have ha : 0 < a := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hlog : Real.log 2 ≤ 4 * a * (1 : ℝ) ^ 2 := by dsimp [a]; linarith
  have htail : ∀ r, 0 ≤ r →
      P.real {ω | ∃ v, witnessQ v ≤ r ∧ g r ≤ witnessF v ω} ≤ 1 * Real.exp (-a * g r ^ 2) := by
    intro r hr
    by_cases hr1 : r ≤ 1
    · have hm := witness_slice_le (p := 1 / 2) (by norm_num) (by norm_num) (g := g) (r := r)
        (by simp [g]; linarith)
      have hsq : g r ^ 2 ≤ 4 := by simp [g]; nlinarith
      have harg : -Real.log 2 ≤ -a * g r ^ 2 := by
        have : 4 * a = Real.log 2 := by dsimp [a]; ring
        nlinarith
      have h1 := Real.exp_le_exp.mpr harg
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h1; linarith
    · have hempty : {ω | ∃ v, witnessQ v ≤ r ∧ g r ≤ witnessF v ω} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨v, _, hle⟩; have hgt : 2 < g r := by simp [g]; linarith
        cases v <;> cases ω <;> simp [witnessF] at hle <;> linarith
      rw [hempty, measureReal_empty]; positivity
  refine ⟨P, witnessF, witnessQ, g, 1, 1, a, hP, witnessQ_nonneg, hg_mono, hg_cont, hg_unbdd,
    zero_lt_one, fun r hr ↦ by simp [g]; linarith, zero_le_one, ha, hlog, htail, ?_, ?_⟩
  · rw [witness_event_real (by norm_num) (by norm_num) (by norm_num [g]) (by norm_num [g])]
    norm_num
  · exact measureReal_peeling_continuous_range_two_mul_le witnessQ_nonneg hg_mono hg_cont hg_unbdd
      zero_lt_one (fun r hr ↦ by simp [g]; linarith) zero_le_one ha hlog htail

/-- Sharpness counterexample showing that without continuity and unboundedness of `g`, the
continuous peeling exponent `4 * a * μ₀ ^ 2` fails while `measureReal_peeling_monotone_range_le`
holds (`g 0 = 1`, `g r = 3` for `r > 0`, `μ₀ = 1`, `C = 1`, `a = log 2`). -/
theorem exists_peeling_discontinuous_counterexample_to_four :
    ∃ (P : Measure Bool) (f : Bool → Bool → ℝ) (q : Bool → ℝ) (g : ℝ → ℝ) (μ₀ C a : ℝ),
      IsProbabilityMeasure P ∧ (∀ v, 0 ≤ q v) ∧ MonotoneOn g (Set.Ici 0) ∧ 0 < μ₀ ∧
        (∀ r, 0 ≤ r → μ₀ ≤ g r) ∧ 0 ≤ C ∧ 0 < a ∧
        (∀ r, 0 ≤ r → P.real {ω | ∃ v, q v ≤ r ∧ g r ≤ f v ω} ≤ C * Real.exp (-a * g r ^ 2)) ∧
        2 * C * Real.exp (-4 * a * μ₀ ^ 2) < P.real {ω | ∃ v, 2 * g (q v) ≤ f v ω} ∧
        C * Real.exp (-4 * a * μ₀ ^ 2) / (1 - Real.exp (-4 * a * μ₀ ^ 2)) <
          P.real {ω | ∃ v, 2 * g (q v) ≤ f v ω} ∧
        P.real {ω | ∃ v, 2 * g (q v) ≤ f v ω} ≤
          C * Real.exp (-a * μ₀ ^ 2) / (1 - Real.exp (-3 * a * μ₀ ^ 2)) := by
  let P := twoPointBool (1 / 2)
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_twoPointBool (by norm_num)
  let g : ℝ → ℝ := fun r ↦ if r ≤ 0 then 1 else 3
  let a : ℝ := Real.log 2
  have hg_mono : MonotoneOn g (Set.Ici 0) := fun r₁ _ r₂ _ h12 ↦ by
    by_cases h1 : r₁ ≤ 0 <;> by_cases h2 : r₂ ≤ 0 <;> simp [g, h1, h2]; linarith
  have hμ₀ : ∀ r, 0 ≤ r → (1 : ℝ) ≤ g r := fun r _ ↦ by by_cases h : r ≤ 0 <;> simp [g, h]
  have ha : 0 < a := Real.log_pos (by norm_num)
  have htail : ∀ r, 0 ≤ r →
      P.real {ω | ∃ v, witnessQ v ≤ r ∧ g r ≤ witnessF v ω} ≤ 1 * Real.exp (-a * g r ^ 2) := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0
      have hm := witness_slice_le (p := 1 / 2) (by norm_num) (by norm_num) (g := g) (r := 0)
        (by simp [g])
      have hg0 : g 0 = 1 := by simp [g]
      rw [hg0] at hm ⊢; dsimp [a]
      rw [show -Real.log 2 * 1 ^ 2 = -Real.log 2 by ring, Real.exp_neg,
        Real.exp_log (by norm_num : (0 : ℝ) < 2), one_mul]
      linarith
    · have hg3 : g r = 3 := ite_eq_right_iff.mpr
        (fun h ↦ absurd h (not_le_of_gt (lt_of_le_of_ne hr (Ne.symm hr0))))
      have hempty : {ω | ∃ v, witnessQ v ≤ r ∧ g r ≤ witnessF v ω} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨v, _, hle⟩; rw [hg3] at hle
        cases v <;> cases ω <;> simp [witnessF] at hle <;> norm_num at hle
      rw [hempty, measureReal_empty]; positivity
  have hevent := witness_event_real (p := 1 / 2) (by norm_num) (by norm_num)
    (by simp [g] : g 0 = 1) (by norm_num [g] : (1 : ℝ) ≤ g 1)
  have hexp4 : Real.exp (-4 * a * (1 : ℝ) ^ 2) = 1 / 16 := by
    rw [show -4 * a * (1 : ℝ) ^ 2 = ((4 : ℕ) : ℝ) * (-Real.log 2) by dsimp [a]; ring,
      Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  refine ⟨P, witnessF, witnessQ, g, 1, 1, a, hP, witnessQ_nonneg, hg_mono, zero_lt_one, hμ₀,
    zero_le_one, ha, htail, ?_, ?_, ?_⟩
  · rw [hevent, hexp4]; norm_num
  · rw [hevent, hexp4]; norm_num
  · exact measureReal_peeling_monotone_range_le witnessQ_nonneg hg_mono zero_lt_one hμ₀ zero_le_one
      ha htail

/-- Sharpness counterexample showing that continuity alone (without unboundedness of `g`) does not
suffice for `4 * a * μ₀ ^ 2`: with `g r = 1 + r / (2 * (1 + r))`, `μ₀ = 1`, `C = 1`, and
`a = 4 * Real.log 2 / 3`, the continuous monotone tail hypotheses hold while the peeled probability
`1 / 8` exceeds both `2 * C * exp (-4 * a * μ₀ ^ 2)` and
`C * exp (-4 * a * μ₀ ^ 2) / (1 - exp (-4 * a * μ₀ ^ 2))`. -/
theorem exists_peeling_bounded_continuous_counterexample_to_four :
    ∃ (P : Measure Bool) (f : Bool → Bool → ℝ) (q : Bool → ℝ) (g : ℝ → ℝ) (μ₀ C a : ℝ),
      IsProbabilityMeasure P ∧ (∀ v, 0 ≤ q v) ∧ MonotoneOn g (Set.Ici 0) ∧
        ContinuousOn g (Set.Ici 0) ∧ 0 < μ₀ ∧ (∀ r, 0 ≤ r → μ₀ ≤ g r) ∧ 0 ≤ C ∧ 0 < a ∧
        (∀ r, 0 ≤ r → P.real {ω | ∃ v, q v ≤ r ∧ g r ≤ f v ω} ≤ C * Real.exp (-a * g r ^ 2)) ∧
        2 * C * Real.exp (-4 * a * μ₀ ^ 2) < P.real {ω | ∃ v, 2 * g (q v) ≤ f v ω} ∧
        C * Real.exp (-4 * a * μ₀ ^ 2) / (1 - Real.exp (-4 * a * μ₀ ^ 2)) <
          P.real {ω | ∃ v, 2 * g (q v) ≤ f v ω} ∧
        P.real {ω | ∃ v, 2 * g (q v) ≤ f v ω} ≤
          C * Real.exp (-a * μ₀ ^ 2) / (1 - Real.exp (-3 * a * μ₀ ^ 2)) := by
  let P := twoPointBool (1 / 8)
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_twoPointBool (by norm_num)
  let g : ℝ → ℝ := fun r ↦ 1 + r / (2 * (1 + r))
  let a : ℝ := 4 * Real.log 2 / 3
  have hg_mono : MonotoneOn g (Set.Ici 0) := fun r₁ (hr₁ : 0 ≤ r₁) r₂ (hr₂ : 0 ≤ r₂) h12 ↦ by
    simp only [g]; rw [add_le_add_iff_left, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hg_cont : ContinuousOn g (Set.Ici 0) := ContinuousOn.add continuousOn_const
    (ContinuousOn.div continuousOn_id
      (continuous_const.mul (continuous_const.add continuous_id)).continuousOn
      (fun (x : ℝ) hr ↦ by have : 0 ≤ x := Set.mem_Ici.mp hr; linarith))
  have hμ₀ : ∀ r, 0 ≤ r → (1 : ℝ) ≤ g r := fun r hr ↦ by
    have : 0 ≤ r / (2 * (1 + r)) := div_nonneg hr (by linarith); simp only [g]; linarith
  have hg_lt : ∀ r, 0 ≤ r → g r < 3 / 2 := fun r hr ↦ by
    have : r / (2 * (1 + r)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]; linarith
    simp only [g]; linarith
  have ha : 0 < a := div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) (by norm_num)
  have htail : ∀ r, 0 ≤ r →
      P.real {ω | ∃ v, witnessQ v ≤ r ∧ g r ≤ witnessF v ω} ≤ 1 * Real.exp (-a * g r ^ 2) := by
    intro r hr
    have hm := witness_slice_le (p := 1 / 8) (by norm_num) (by norm_num) (g := g) (r := r)
      (hμ₀ r hr)
    have hsq : g r ^ 2 < 9 / 4 := by have := hμ₀ r hr; have := hg_lt r hr; nlinarith
    have harg : ((3 : ℕ) : ℝ) * (-Real.log 2) ≤ -a * g r ^ 2 := by
      have : a * (9 / 4) = 3 * Real.log 2 := by dsimp [a]; ring
      simp only [Nat.cast_ofNat]; nlinarith
    have h1 := Real.exp_le_exp.mpr harg
    rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h1; linarith
  have hevent := witness_event_real (p := 1 / 8) (by norm_num) (by norm_num)
    (by norm_num [g] : g 0 = 1) (hμ₀ 1 zero_le_one)
  have hexp4_le : Real.exp (-4 * a * (1 : ℝ) ^ 2) ≤ 1 / 32 := by
    have harg : -4 * a * (1 : ℝ) ^ 2 ≤ ((5 : ℕ) : ℝ) * (-Real.log 2) := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      simp only [a, one_pow, mul_one, Nat.cast_ofNat]; linarith
    have h1 := Real.exp_le_exp.mpr harg
    rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h1; linarith
  have hexp4_pos : 0 < Real.exp (-4 * a * (1 : ℝ) ^ 2) := Real.exp_pos _
  refine ⟨P, witnessF, witnessQ, g, 1, 1, a, hP, witnessQ_nonneg, hg_mono, hg_cont, zero_lt_one,
    hμ₀, zero_le_one, ha, htail, ?_, ?_, ?_⟩
  · rw [hevent]; linarith
  · rw [hevent]; rw [div_lt_iff₀ (sub_pos.mpr (lt_of_le_of_lt hexp4_le (by norm_num)))]; linarith
  · exact measureReal_peeling_monotone_range_le witnessQ_nonneg hg_mono zero_lt_one hμ₀ zero_le_one
      ha htail

end ProbabilityTheory
