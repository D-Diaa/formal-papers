module

public import PaperLib.Probability.SteinMethod.ChenStein.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

import PaperLib.Probability.Distributions.ChenStein.Approximation
import PaperLib.Probability.Distributions.ChenStein.MagicFactor
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Moments.Variance

/-!
# Sharp Chen–Stein Supremum Bounds and Weighted Independent Sums

This module extends the Chen–Stein Poisson approximation library with two reusable ingredients:

1. **Probability-scale total variation and the sharp `1 / max 1 √r` Chen–Stein supremum bound**:
   `MeasureTheory.tvDist μ ν` uses the signed-measure variation normalization (`tvDist` takes
   values in `[0, 2]` on probability measures), so `tvDist μ ν / 2` is the least upper bound of
   `|μ.real A - ν.real A|` over measurable events `A : Set α`, and equals
   `⨆ A : Set α, |μ.real A - ν.real A|` on any discrete measurable space `α`. For the canonical
   Chen–Stein solution `poissonSteinSol r h` with `0 ≤ h ≤ 1` and `r > 0`, an elementary
   Beta-integral Cauchy-product comparison combined with
   `MeasureTheory.integral_le_sqrt_integral_sq` sharpens the supremum estimate from `4 / √r` to
   the sharp `1 / max 1 √r` bound.
2. **Weighted sums of independent count random variables**:
   For finite weighted sums `∑ i, c i * Y i` of mutually independent `ℕ`-valued random variables
   with integer weights `c i : ℕ` and finite second moments, leave-one-out Chen–Stein
   telescoping yields quantitative `tvDist / 2` bounds against `poissonMeasure r` together with the
   exact closed-form evaluation of each summand error term for `c i = 1` and `2 ≤ c i`.

## Main declarations

* `MeasureTheory.abs_measureReal_sub_le_tvDist_div_two`,
  `MeasureTheory.tvDist_div_two_le_of_forall_abs_measureReal_sub_le`,
  `MeasureTheory.iSup_abs_measureReal_sub_eq_tvDist_div_two`: probability-scale total variation
  distance and its eventwise supremum characterization on discrete measurable spaces.
* `ProbabilityTheory.abs_poissonSteinSol_le_inv_sqrt`,
  `ProbabilityTheory.abs_poissonSteinSol_le_inv_max_one_sqrt`,
  `ProbabilityTheory.abs_poissonSteinSol_succ_sub_le_inv_max_one`,
  `ProbabilityTheory.abs_poissonSteinSetSol_le_inv_max_one_sqrt`,
  `ProbabilityTheory.abs_poissonSteinSetSol_succ_sub_le_inv_max_one`,
  `ProbabilityTheory.tvDist_poissonMeasure_div_two_le_of_forall_poissonSteinOp_le`: sharp
  `1 / max 1 √r` and `1 / max 1 r` Chen–Stein solution bounds and probability-scale TV criterion.
* `ProbabilityTheory.weightedSteinSumTerm`,
  `ProbabilityTheory.weightedSteinSumTerm_def`,
  `ProbabilityTheory.weightedSteinSumTerm_eq_tsum_succ`,
  `ProbabilityTheory.weightedSteinSumTerm_nonneg`,
  `ProbabilityTheory.weightedSteinSumTerm_zero`,
  `ProbabilityTheory.summable_weightedSteinSumTerm`,
  `ProbabilityTheory.weightedSteinSumTerm_eq_tsum_of_eq_one`,
  `ProbabilityTheory.weightedSteinSumTerm_of_two_le`,
  `ProbabilityTheory.weightedSteinSumTerm_eq_tsum_of_two_le`,
  `ProbabilityTheory.abs_integral_poissonSteinOp_weighted_sum_le`,
  `ProbabilityTheory.tvDist_map_weighted_sum_div_two_le`,
  `ProbabilityTheory.weightedSteinSumTerm_poissonMeasure`,
  `ProbabilityTheory.weightedSteinSumTerm_bernoulli_two_vs_one`: Stein approximation bounds and
  exact per-summand evaluation for weighted independent count sums, with Poisson and Bernoulli
  witnesses.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open PaperLib.ProbabilityTheory
open scoped ENNReal NNReal Nat ProbabilityTheory unitInterval

/-! ### 1. Probability-Scale Total Variation Distance -/

namespace MeasureTheory

section ProbabilityScaleTV

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}

/-- Every measurable event has probability mass difference at most `tvDist μ ν / 2` between
probability measures. -/
theorem abs_measureReal_sub_le_tvDist_div_two [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set α} (hA : MeasurableSet A) :
    |μ.real A - ν.real A| ≤ tvDist μ ν / 2 := by
  have htv : etvDist μ ν ≤ 2 * ENNReal.ofReal (tvDist μ ν / 2) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two, mul_div_cancel₀ _ two_ne_zero,
      tvDist, ENNReal.ofReal_toReal (etvDist_ne_top μ ν)]
  have hle := (etvDist_le_two_mul_iff (μ := μ) (ν := ν) (by simp)).mp htv
  have hbound {S : Set α} (hS : MeasurableSet S) : μ.real S ≤ ν.real S + tvDist μ ν / 2 := by
    have htr := ENNReal.toReal_mono (by finiteness) (hle S hS)
    rwa [ENNReal.toReal_add (measure_ne_top ν S) (by finiteness),
      ENNReal.toReal_ofReal (div_nonneg tvDist_nonneg zero_le_two)] at htr
  have hu (ρ : Measure α) [IsProbabilityMeasure ρ] : ρ.real A + ρ.real Aᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hA.compl, union_compl_self, probReal_univ]
  exact abs_le.mpr ⟨by linarith [hbound hA.compl, hu μ, hu ν], by linarith [hbound hA]⟩

/-- Uniform eventwise probability difference bounds control `tvDist μ ν / 2` for probability
measures. -/
theorem tvDist_div_two_le_of_forall_abs_measureReal_sub_le [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {c : ℝ}
    (h : ∀ A : Set α, MeasurableSet A → |μ.real A - ν.real A| ≤ c) :
    tvDist μ ν / 2 ≤ c := by
  have hc_nn : 0 ≤ c := by
    have h0 := h ∅ MeasurableSet.empty
    simpa using h0
  have hetv : etvDist μ ν ≤ 2 * ENNReal.ofReal c := by
    rw [etvDist_le_two_mul_iff (μ := μ) (ν := ν) (by simp)]
    intro A hA
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ A),
      ← ENNReal.ofReal_toReal (measure_ne_top ν A), ← measureReal_def, ← measureReal_def,
      ← ENNReal.ofReal_add measureReal_nonneg hc_nn]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (h A hA)).2])
  have htv : tvDist μ ν ≤ 2 * c :=
    (ENNReal.toReal_mono (by finiteness) hetv).trans_eq
      (by simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nn])
  linarith

/-- On a discrete measurable space `α`, probability-scale total variation distance
`tvDist μ ν / 2` equals the eventwise supremum `⨆ A : Set α, |μ.real A - ν.real A|`. -/
theorem iSup_abs_measureReal_sub_eq_tvDist_div_two [DiscreteMeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (⨆ A : Set α, |μ.real A - ν.real A|) = tvDist μ ν / 2 := by
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun A ↦ abs_measureReal_sub_le_tvDist_div_two MeasurableSet.of_discrete
  · refine tvDist_div_two_le_of_forall_abs_measureReal_sub_le fun A _ ↦ ?_
    refine le_ciSup (f := fun S : Set α ↦ |μ.real S - ν.real S|) ⟨1, ?_⟩ A
    rintro y ⟨S, rfl⟩
    exact abs_le.mpr ⟨by linarith [measureReal_le_one (μ := ν) (s := S),
        measureReal_nonneg (μ := μ) (s := S)],
      by linarith [measureReal_le_one (μ := μ) (s := S),
        measureReal_nonneg (μ := ν) (s := S)]⟩

end ProbabilityScaleTV

end MeasureTheory

/-! ### 2. Sharp Chen–Stein Supremum Bound (`1 / max 1 √r`) -/

namespace ProbabilityTheory

section SharpSupremumBound

private lemma integrable_of_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → ℝ} (hg_meas : Measurable g) (hg : ∃ B, ∀ x, |g x| ≤ B) :
    Integrable g μ := by
  obtain ⟨B, hB⟩ := hg
  exact Integrable.of_bound hg_meas.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x ↦ by simpa using hB x)

private lemma integrable_indicator_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {A : Set α} (hA : MeasurableSet A) :
    Integrable (A.indicator fun _ ↦ (1 : ℝ)) μ :=
  (integrable_const (1 : ℝ)).indicator hA

private lemma integrable_natCast_mul_of_bounded {μ : Measure ℕ}
    (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) {g : ℕ → ℝ} (hg : ∃ B, ∀ k, |g k| ≤ B) :
    Integrable (fun k : ℕ ↦ (k : ℝ) * g k) μ := by
  obtain ⟨B, hB⟩ := hg
  refine Integrable.mono' (hint.const_mul |B|) Measurable.of_discrete.aestronglyMeasurable
    (Filter.Eventually.of_forall fun k ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), mul_comm]
  exact mul_le_mul_of_nonneg_right ((hB k).trans (le_abs_self B)) (Nat.cast_nonneg k)

private lemma upper_tail_coeff_le (k l : ℕ) :
    (k ! : ℝ) / (((l + (k + 1))! : ℝ)) ≤ 1 / (l ! : ℝ) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
    ((Nat.factorial_mul_factorial_dvd_factorial_add k l).trans
      (Nat.factorial_dvd_factorial (by omega : k + l ≤ l + (k + 1))))

private lemma summable_upper_tail (r : ℝ) (hr : 0 ≤ r) (k : ℕ) :
    Summable (fun l : ℕ ↦ (k ! : ℝ) * r ^ l / ((l + (k + 1))! : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun l ↦ by positivity) (fun l ↦ ?_)
    (NormedSpace.expSeries_div_hasSum_exp r).summable
  calc (k ! : ℝ) * r ^ l / ((l + (k + 1))! : ℝ)
    _ = ((k ! : ℝ) / ((l + (k + 1))! : ℝ)) * r ^ l := by ring
    _ ≤ (1 / (l ! : ℝ)) * r ^ l :=
        mul_le_mul_of_nonneg_right (upper_tail_coeff_le k l) (by positivity)
    _ = r ^ l / (l ! : ℝ) := by ring

private lemma poissonSteinSetSol_singleton_succ_of_gt_aux {r : ℝ≥0} (hr : r ≠ 0) {k m : ℕ}
    (hmk : m ≤ k) :
    poissonSteinSetSol r {m} (k + 1) =
      (poissonMeasure r).real {m} *
        ∑' l : ℕ, (k ! : ℝ) * (r : ℝ) ^ l / ((l + (k + 1))! : ℝ) := by
  rw [poissonSteinSetSol_def,
    poissonSteinSol_succ_eq_neg_tsum hr (integrable_indicator_one (measurableSet_singleton m)) k,
    integral_indicator_const _ (measurableSet_singleton m), smul_eq_mul, mul_one]
  have hrpow : (r : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (NNReal.coe_ne_zero.mpr hr)
  have hkfac : (k ! : ℝ) ≠ 0 := by positivity
  have htsum : ∑' l : ℕ,
      (({m} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) (l + (k + 1)) - Po(r).real {m}) *
        (r : ℝ) ^ (l + (k + 1)) / ((l + (k + 1))! : ℝ) =
      ∑' l : ℕ, (-Po(r).real {m} * (r : ℝ) ^ (k + 1) / (k ! : ℝ)) *
        ((k ! : ℝ) * (r : ℝ) ^ l / ((l + (k + 1))! : ℝ)) := by
    refine tsum_congr fun l ↦ ?_
    have hlm : l + (k + 1) ≠ m := by omega
    simp only [Set.mem_singleton_iff, hlm, not_false_eq_true, Set.indicator_of_notMem, zero_sub]
    rw [pow_add]; field_simp
  rw [htsum, tsum_mul_left]; field_simp

private lemma poissonSteinSetSol_singleton_succ_of_lt_aux {r : ℝ≥0} (hr : r ≠ 0) {k m : ℕ}
    (hkm : k < m) :
    poissonSteinSetSol r {m} (k + 1) =
      -((poissonMeasure r).real {m}) * ((k ! : ℝ) / (r : ℝ) ^ (k + 1)) *
        ∑ j ∈ Finset.range (k + 1), (r : ℝ) ^ j / (j ! : ℝ) := by
  rw [poissonSteinSetSol_apply, poissonSteinSol_succ_of_ne_zero hr,
    integral_indicator_const _ (measurableSet_singleton m), smul_eq_mul, mul_one]
  have hsum : ∑ j ∈ Finset.range (k + 1),
      (({m} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) j - Po(r).real {m}) * (r : ℝ) ^ j / (j ! : ℝ) =
      -(Po(r).real {m}) * ∑ j ∈ Finset.range (k + 1), (r : ℝ) ^ j / (j ! : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≠ m := by have := Finset.mem_range.mp hj; omega
    simp only [Set.mem_singleton_iff, hjm, not_false_eq_true, Set.indicator_of_notMem, zero_sub]
    ring
  rw [hsum]; ring

private lemma hasSum_poissonSteinSol_pointMass_aux {r : ℝ≥0} (hr : r ≠ 0) {h : ℕ → ℝ}
    (hh : Integrable h Po(r)) (k : ℕ) :
    HasSum (fun m : ℕ ↦ h m * poissonSteinSetSol r {m} k) (poissonSteinSol r h k) := by
  cases k with
  | zero => simp only [poissonSteinSetSol_apply, poissonSteinSol_zero, mul_zero]; exact hasSum_zero
  | succ k =>
    have hs_int := hasSum_integral_poissonMeasure hh
    have hs_mass (j : ℕ) : HasSum (fun m : ℕ ↦ h m *
        (({m} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) j - Po(r).real {m}) * (r : ℝ) ^ j / (j ! : ℝ))
        ((h j - ∫ m, h m ∂Po(r)) * (r : ℝ) ^ j / (j ! : ℝ)) := by
      have h1 : HasSum (fun m : ℕ ↦ h m * ({m} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) j) (h j) := by
        convert hasSum_single j
          (f := fun m : ℕ ↦ h m * ({m} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) j)
          (fun m hm ↦ by simp [hm.symm]) using 1; simp
      have h2 : HasSum (fun m : ℕ ↦ h m * Po(r).real {m}) (∫ m, h m ∂Po(r)) := by
        convert hs_int using 1; ext m; rw [poissonMeasure_real_singleton, smul_eq_mul, mul_comm]
      convert (h1.sub h2).mul_right ((r : ℝ) ^ j / (j ! : ℝ)) using 1 <;> [ext m; skip] <;> ring
    convert (hasSum_sum fun j (_ : j ∈ Finset.range (k + 1)) ↦ hs_mass j).mul_left
      ((k ! : ℝ) / (r : ℝ) ^ (k + 1)) using 1
    · ext m
      rw [poissonSteinSetSol_apply, poissonSteinSol_succ_of_ne_zero hr,
        integral_indicator_const _ (measurableSet_singleton m), smul_eq_mul, mul_one,
        ← mul_assoc, mul_comm (h m), mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [poissonSteinSol_succ_of_ne_zero hr]

private lemma abs_poissonSteinSol_succ_le_product {r : ℝ≥0} (hr : r ≠ 0) {h : ℕ → ℝ}
    (hh : ∀ j, 0 ≤ h j ∧ h j ≤ 1) (k : ℕ) :
    |poissonSteinSol r h (k + 1)| ≤
      exp (-(r : ℝ)) * (∑ j ∈ Finset.range (k + 1), (r : ℝ) ^ j / (j ! : ℝ)) *
        (∑' l : ℕ, (k ! : ℝ) * (r : ℝ) ^ l / ((l + (k + 1))! : ℝ)) := by
  have hint : Integrable h Po(r) := integrable_of_bounded .of_discrete
    ⟨1, fun j ↦ abs_le.mpr ⟨by linarith [(hh j).1], (hh j).2⟩⟩
  let u : ℕ → ℝ := fun m ↦ poissonSteinSetSol r {m} (k + 1)
  have hu_pos {m : ℕ} (hmk : m < k + 1) : 0 ≤ u m := by
    rw [show u m = _ from poissonSteinSetSol_singleton_succ_of_gt_aux hr (Nat.lt_succ_iff.mp hmk)]
    exact mul_nonneg measureReal_nonneg (tsum_nonneg fun _ ↦ by positivity)
  have hu_neg {m : ℕ} (hmk : k + 1 ≤ m) : u m ≤ 0 := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [show u (m' + 1) = _ from poissonSteinSetSol_singleton_succ_of_lt_aux hr (by omega)]
    linarith [mul_nonneg (mul_nonneg (measureReal_nonneg (μ := Po(r)) (s := {m' + 1}))
      (by positivity : 0 ≤ (k ! : ℝ) / (r : ℝ) ^ (k + 1)))
      (Finset.sum_nonneg fun j (_ : j ∈ Finset.range (k + 1)) ↦
        (by positivity : 0 ≤ (r : ℝ) ^ j / (j ! : ℝ)))]
  have hs_h := hasSum_poissonSteinSol_pointMass_aux hr hint (k + 1)
  have hs_one : HasSum u 0 := by
    simpa [u] using hasSum_poissonSteinSol_pointMass_aux hr (integrable_const (1 : ℝ)) (k + 1)
  have htail_eq := hs_one.summable.sum_add_tsum_nat_add (k + 1)
  rw [hs_one.tsum_eq] at htail_eq
  have hsplit_h := hs_h.summable.sum_add_tsum_nat_add (k + 1)
  rw [hs_h.tsum_eq] at hsplit_h
  have h1_nn : 0 ≤ ∑ m ∈ Finset.range (k + 1), h m * u m :=
    Finset.sum_nonneg fun m hm ↦ mul_nonneg (hh m).1 (hu_pos (Finset.mem_range.mp hm))
  have h1_le : ∑ m ∈ Finset.range (k + 1), h m * u m ≤ ∑ m ∈ Finset.range (k + 1), u m :=
    Finset.sum_le_sum fun m hm ↦
      mul_le_of_le_one_left (hu_pos (Finset.mem_range.mp hm)) (hh m).2
  have h2_np : ∑' i : ℕ, h (i + (k + 1)) * u (i + (k + 1)) ≤ 0 :=
    tsum_nonpos fun i ↦ mul_nonpos_of_nonneg_of_nonpos (hh _).1 (hu_neg (by omega))
  have h2_ge : ∑' i : ℕ, u (i + (k + 1)) ≤ ∑' i : ℕ, h (i + (k + 1)) * u (i + (k + 1)) :=
    (hs_one.summable.comp_injective (add_left_injective (k + 1))).tsum_le_tsum
      (fun i ↦ by nlinarith [(hh (i + (k + 1))).2, hu_neg (by omega : k + 1 ≤ i + (k + 1))])
      (hs_h.summable.comp_injective (add_left_injective (k + 1)))
  have habs : |poissonSteinSol r h (k + 1)| ≤ ∑ m ∈ Finset.range (k + 1), u m :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum_eq : ∑ m ∈ Finset.range (k + 1), u m =
      exp (-(r : ℝ)) * (∑ m ∈ Finset.range (k + 1), (r : ℝ) ^ m / (m ! : ℝ)) *
        (∑' l : ℕ, (k ! : ℝ) * (r : ℝ) ^ l / ((l + (k + 1))! : ℝ)) := by
    rw [Finset.sum_congr rfl fun m hm ↦ poissonSteinSetSol_singleton_succ_of_gt_aux hr
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)), ← Finset.sum_mul]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [poissonMeasure_real_singleton]; ring
  exact hsum_eq ▸ habs

private noncomputable def betaHalf (n : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, (1 - x ^ 2) ^ n

private lemma betaHalf_zero : betaHalf 0 = 1 := by simp [betaHalf]

private lemma betaHalf_succ (n : ℕ) :
    ((2 * n + 3 : ℕ) : ℝ) * betaHalf (n + 1) = ((2 * n + 2 : ℕ) : ℝ) * betaHalf n := by
  have hsub : betaHalf n - betaHalf (n + 1) = ∫ x in (0 : ℝ)..1, x * (x * (1 - x ^ 2) ^ n) := by
    rw [betaHalf, betaHalf, ← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    congr 1; funext x; ring
  have hibp : ∫ x in (0 : ℝ)..1, x * (x * (1 - x ^ 2) ^ n) =
      (1 : ℝ) / ((2 * (n + 1) : ℕ) : ℝ) * betaHalf (n + 1) := by
    let u : ℝ → ℝ := fun x ↦ x
    let u' : ℝ → ℝ := fun _ ↦ 1
    let v : ℝ → ℝ := fun x ↦ -(1 - x ^ 2) ^ (n + 1) / ((2 * (n + 1) : ℕ) : ℝ)
    let v' : ℝ → ℝ := fun x ↦ x * (1 - x ^ 2) ^ n
    have hu (x : ℝ) (_ : x ∈ uIcc 0 1) : HasDerivAt u (u' x) x := hasDerivAt_id' x
    have hv (x : ℝ) (_ : x ∈ uIcc 0 1) : HasDerivAt v (v' x) x := by
      have hinner : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * x) x := by
        simpa using ((hasDerivAt_id' x).pow 2).const_sub 1 |>.congr_deriv (by ring)
      have h1 : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ (n + 1))
          (((n + 1 : ℕ) : ℝ) * (1 - x ^ 2) ^ n * (-2 * x)) x := by
        convert hinner.pow (n + 1) using 1
        push_cast; ring
      have hc : ((2 * (n + 1) : ℕ) : ℝ) ≠ 0 := by positivity
      refine (h1.neg.div_const ((2 * (n + 1) : ℕ) : ℝ)).congr_deriv ?_
      dsimp only [v']; field_simp; push_cast; ring
    have hres := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hzero : u 1 * v 1 - u 0 * v 0 = 0 := by simp [u, v]
    rw [hzero, zero_sub] at hres
    dsimp only [u, u', v, v', betaHalf] at hres ⊢
    rw [hres, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    congr 1; funext x; ring
  have hmul := congrArg (fun t ↦ ((2 * (n + 1) : ℕ) : ℝ) * t) (hsub.trans hibp)
  have hne : ((2 * (n + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc, mul_one_div_cancel hne, one_mul] at hmul
  push_cast at hmul ⊢; linarith

private lemma mul_sq_betaHalf_le_one (n : ℕ) : ((n + 1 : ℕ) : ℝ) * (betaHalf n) ^ 2 ≤ 1 := by
  induction n with
  | zero => simp [betaHalf_zero]
  | succ n ih =>
    have hrec := betaHalf_succ n
    have h3 : (0 : ℝ) < ((2 * n + 3 : ℕ) : ℝ) := by positivity
    have h2 : betaHalf (n + 1) = ((2 * n + 2 : ℕ) : ℝ) / ((2 * n + 3 : ℕ) : ℝ) * betaHalf n := by
      field_simp; linarith
    rw [h2, mul_pow]
    have hle1 : ((n + 1 + 1 : ℕ) : ℝ) * (((2 * n + 2 : ℕ) : ℝ) / ((2 * n + 3 : ℕ) : ℝ)) ^ 2 ≤
        ((n + 1 : ℕ) : ℝ) := by
      rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
      push_cast; nlinarith
    calc ((n + 1 + 1 : ℕ) : ℝ) * ((((2 * n + 2 : ℕ) : ℝ) / ((2 * n + 3 : ℕ) : ℝ)) ^ 2 *
          betaHalf n ^ 2)
        = (((n + 1 + 1 : ℕ) : ℝ) * (((2 * n + 2 : ℕ) : ℝ) / ((2 * n + 3 : ℕ) : ℝ)) ^ 2) *
            betaHalf n ^ 2 := by ring
      _ ≤ ((n + 1 : ℕ) : ℝ) * betaHalf n ^ 2 := mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)
      _ ≤ 1 := ih

private noncomputable def cauchyBetaCoeff (k n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (min n k + 1),
    (k ! : ℝ) * (n ! : ℝ) / ((j ! : ℝ) * ((k + 1 + n - j)! : ℝ))

private lemma cauchyBetaCoeff_eq_integral_of_le : ∀ (k n : ℕ), k ≤ n →
    cauchyBetaCoeff k n = ∫ x in (0 : ℝ)..1, (1 + x) ^ k * (1 - x) ^ n
  | 0, n, _ => by
    simp only [cauchyBetaCoeff, Nat.min_zero, zero_add, Finset.range_one, Finset.sum_singleton,
      Nat.factorial_zero, Nat.cast_one, one_mul, tsub_zero, pow_zero]
    have hint : ∫ x in (0 : ℝ)..1, (1 - x) ^ n = 1 / ((n + 1 : ℕ) : ℝ) := by
      have hu (x : ℝ) (_ : x ∈ uIcc 0 1) : HasDerivAt (fun t : ℝ ↦ -(1 - t) ^ (n + 1) /
          ((n + 1 : ℕ) : ℝ)) ((1 - x) ^ n) x := by
        have hinner : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
          simpa using (hasDerivAt_id' x).const_sub 1
        have hp : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (n + 1))
            (((n + 1 : ℕ) : ℝ) * (1 - x) ^ n * (-1)) x := by
          convert hinner.pow (n + 1) using 1
          push_cast; ring
        have hc : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        refine (hp.neg.div_const ((n + 1 : ℕ) : ℝ)).congr_deriv ?_
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hu
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      simp [one_div]; ring
    rw [show ∫ x in (0 : ℝ)..1, (1 - x) ^ n = 1 / ((n + 1 : ℕ) : ℝ) from hint,
      add_comm 1 n, Nat.factorial_succ, Nat.cast_mul]
    have hn : (n ! : ℝ) ≠ 0 := by positivity
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  | k + 1, n, hkn => by
    have ih := cauchyBetaCoeff_eq_integral_of_le k (n + 1) (by omega)
    have hrec_c : cauchyBetaCoeff (k + 1) n =
        ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * cauchyBetaCoeff k (n + 1) +
          1 / ((n + 1 : ℕ) : ℝ) := by
      dsimp only [cauchyBetaCoeff]
      rw [min_eq_right hkn, min_eq_right (by omega : k ≤ n + 1), Finset.sum_range_succ,
        Finset.mul_sum]
      have hlast :
          ((k + 1)! : ℝ) * (n ! : ℝ) / (((k + 1)! : ℝ) * ((k + 1 + 1 + n - (k + 1))! : ℝ)) =
            1 / ((n + 1 : ℕ) : ℝ) := by
        have hk1 : ((k + 1)! : ℝ) ≠ 0 := by positivity
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hn : (n ! : ℝ) ≠ 0 := by positivity
        rw [show k + 1 + 1 + n - (k + 1) = n + 1 by omega, Nat.factorial_succ n, Nat.cast_mul]
        field_simp
      rw [hlast]; congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k + 1 := Finset.mem_range.mp hj
      rw [show k + 1 + 1 + n - j = k + 1 + (n + 1) - j by omega,
        Nat.factorial_succ k, Nat.factorial_succ n, Nat.cast_mul, Nat.cast_mul]
      have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : (n ! : ℝ) ≠ 0 := by positivity
      have h3 : (k ! : ℝ) ≠ 0 := by positivity
      have h4 : (j ! : ℝ) ≠ 0 := by positivity
      have h5 : ((k + 1 + (n + 1) - j)! : ℝ) ≠ 0 := by positivity
      field_simp
    have hrec_J : ∫ x in (0 : ℝ)..1, (1 + x) ^ (k + 1) * (1 - x) ^ n =
        ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) *
          (∫ x in (0 : ℝ)..1, (1 + x) ^ k * (1 - x) ^ (n + 1)) +
          1 / ((n + 1 : ℕ) : ℝ) := by
      let u : ℝ → ℝ := fun x ↦ (1 + x) ^ (k + 1)
      let u' : ℝ → ℝ := fun x ↦ ((k + 1 : ℕ) : ℝ) * (1 + x) ^ k
      let v : ℝ → ℝ := fun x ↦ -(1 - x) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)
      let v' : ℝ → ℝ := fun x ↦ (1 - x) ^ n
      have hu (x : ℝ) (_ : x ∈ uIcc 0 1) : HasDerivAt u (u' x) x := by
        have hinner : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
          simpa using (hasDerivAt_id' x).const_add 1
        convert hinner.pow (k + 1) using 1
        dsimp only [u']; push_cast; ring
      have hv (x : ℝ) (_ : x ∈ uIcc 0 1) : HasDerivAt v (v' x) x := by
        have hinner : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
          simpa using (hasDerivAt_id' x).const_sub 1
        have hp : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (n + 1))
            (((n + 1 : ℕ) : ℝ) * (1 - x) ^ n * (-1)) x := by
          convert hinner.pow (n + 1) using 1
          push_cast; ring
        have hc : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        refine (hp.neg.div_const ((n + 1 : ℕ) : ℝ)).congr_deriv ?_
        dsimp only [v']; field_simp
      have hres := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
      have hbnd : u 1 * v 1 - u 0 * v 0 = 1 / ((n + 1 : ℕ) : ℝ) := by
        simp [u, v, one_div]; ring
      rw [hbnd] at hres
      dsimp only [u, u', v, v'] at hres
      have hlin : ∫ x in (0 : ℝ)..1,
          (((k + 1 : ℕ) : ℝ) * (1 + x) ^ k) * (-(1 - x) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) =
          -((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) *
            (∫ x in (0 : ℝ)..1, (1 + x) ^ k * (1 - x) ^ (n + 1)) := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; funext x; ring
      rw [hres, hlin]; ring
    rw [hrec_c, ih, hrec_J]

private lemma cauchyBetaCoeff_succ_le_of_le {n m : ℕ} (hnm : n ≤ m) :
    cauchyBetaCoeff (m + 1) n ≤ cauchyBetaCoeff m n := by
  dsimp only [cauchyBetaCoeff]
  rw [min_eq_left hnm, min_eq_left (by omega : n ≤ m + 1)]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [div_le_div_iff₀ (by positivity) (by positivity),
    show m + 1 + 1 + n - j = (m + 1 + n - j) + 1 by omega,
    Nat.factorial_succ m, Nat.factorial_succ (m + 1 + n - j), Nat.cast_mul, Nat.cast_mul]
  have hle : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 + n - j + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : m + 1 ≤ m + 1 + n - j + 1)
  nlinarith [show 0 ≤ (m ! : ℝ) * (n ! : ℝ) * (j ! : ℝ) * ((m + 1 + n - j)! : ℝ) by positivity]

private lemma cauchyBetaCoeff_le_betaHalf (k n : ℕ) : cauchyBetaCoeff k n ≤ betaHalf n := by
  have hle (m : ℕ) (hmn : m ≤ n) : cauchyBetaCoeff m n ≤ betaHalf n := by
    rw [cauchyBetaCoeff_eq_integral_of_le m n hmn, betaHalf]
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1) fun x hx ↦ ?_
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 := hx.2
    have hpow : (1 + x) ^ m ≤ (1 + x) ^ n :=
      pow_le_pow_right₀ (by linarith) hmn
    calc (1 + x) ^ m * (1 - x) ^ n
        ≤ (1 + x) ^ n * (1 - x) ^ n :=
          mul_le_mul_of_nonneg_right hpow (pow_nonneg (by linarith) n)
      _ = (1 - x ^ 2) ^ n := by rw [← mul_pow]; ring_nf
  rcases le_or_gt k n with hkn | hnk
  · exact hle k hkn
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk.le
    have hge (m : ℕ) : cauchyBetaCoeff (n + m) n ≤ betaHalf n := by
      induction m with
      | zero => simpa using hle n le_rfl
      | succ m ih => exact (cauchyBetaCoeff_succ_le_of_le (Nat.le_add_right n m)).trans ih
    exact hge d

private lemma cauchyBetaCoeff_le_inv_sqrt (k n : ℕ) :
    cauchyBetaCoeff k n ≤ 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
  have hnn : 0 ≤ betaHalf n :=
    intervalIntegral.integral_nonneg zero_le_one fun x hx ↦
      pow_nonneg (by nlinarith [hx.1, hx.2]) n
  have hsq : betaHalf n ≤ 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [mul_pow, Real.sq_sqrt (by positivity), one_pow, mul_comm]
    exact mul_sq_betaHalf_le_one n
  exact (cauchyBetaCoeff_le_betaHalf k n).trans hsq

private lemma integral_inv_succ_poissonMeasure (r : ℝ≥0) (hr : r ≠ 0) :
    ∫ n : ℕ, ((n + 1 : ℕ) : ℝ)⁻¹ ∂poissonMeasure r = (1 - exp (-(r : ℝ))) / (r : ℝ) := by
  have hint : Integrable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) Po(r) :=
    integrable_of_bounded .of_discrete ⟨1, fun n ↦ by
      rw [abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)⟩
  have hs := hasSum_integral_poissonMeasure hint
  have h1 := (hasSum_nat_add_iff' 1).mpr (hasSum_one_poissonMeasure r)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, Nat.factorial_zero,
    Nat.cast_one, div_one] at h1
  have hr0 : (r : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hr
  have hs_eq : HasSum (fun n : ℕ ↦ exp (-(r : ℝ)) * (r : ℝ) ^ n / (n ! : ℝ) *
      ((n + 1 : ℕ) : ℝ)⁻¹) ((1 - exp (-(r : ℝ))) / (r : ℝ)) := by
    convert h1.div_const (r : ℝ) using 1
    funext n
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hnf : (n ! : ℝ) ≠ 0 := by positivity
    field_simp
  exact hs.unique hs_eq

/-- **Sharp Chen–Stein supremum bound** (`1 / √r` regime): for `r ≠ 0`, `0 ≤ h ≤ 1`, and every
`k : ℕ`, `|poissonSteinSol r h k| ≤ 1 / √r`. -/
theorem abs_poissonSteinSol_le_inv_sqrt {r : ℝ≥0} (hr : r ≠ 0) {h : ℕ → ℝ}
    (hh : ∀ j, 0 ≤ h j ∧ h j ≤ 1) (k : ℕ) :
    |poissonSteinSol r h k| ≤ 1 / Real.sqrt (r : ℝ) := by
  cases k with
  | zero => simp
  | succ k =>
    have hprod := abs_poissonSteinSol_succ_le_product hr hh k
    let a : ℕ → ℝ := fun j ↦ if j < k + 1 then (r : ℝ) ^ j / (j ! : ℝ) else 0
    let b : ℕ → ℝ := fun l ↦ (k ! : ℝ) * (r : ℝ) ^ l / ((l + (k + 1))! : ℝ)
    have ha_zero (j : ℕ) (hj : j ∉ Finset.range (k + 1)) : a j = 0 := by
      dsimp only [a]; split_ifs with hlt
      · exact absurd (Finset.mem_range.mpr hlt) hj
      · rfl
    have ha_sum : ∑' j : ℕ, a j = ∑ j ∈ Finset.range (k + 1), (r : ℝ) ^ j / (j ! : ℝ) := by
      rw [tsum_eq_sum ha_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      dsimp only [a]; split_ifs with hlt
      · rfl
      · exact absurd (Finset.mem_range.mp hj) hlt
    have ha_norm : Summable (fun j ↦ ‖a j‖) :=
      summable_of_ne_finset_zero fun j hj ↦ norm_eq_zero.mpr (ha_zero j hj)
    have hb_norm : Summable (fun l ↦ ‖b l‖) := by
      convert summable_upper_tail (r : ℝ) r.coe_nonneg k using 1
      ext l; exact Real.norm_of_nonneg (by positivity)
    have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha_norm hb_norm
    rw [ha_sum] at hcauchy
    have hsum_anti : ∀ n : ℕ, ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2 =
        cauchyBetaCoeff k n * ((r : ℝ) ^ n / (n ! : ℝ)) := fun n ↦ by
      have hterm (p : ℕ × ℕ) (hp : p ∈ Finset.antidiagonal n) :
          a p.1 * b p.2 = if p.1 < k + 1 then
            ((k ! : ℝ) * (n ! : ℝ) / ((p.1 ! : ℝ) * ((k + 1 + n - p.1)! : ℝ))) *
              ((r : ℝ) ^ n / (n ! : ℝ)) else 0 := by
        have hpeq := Finset.mem_antidiagonal.mp hp
        by_cases h1 : p.1 < k + 1
        · simp only [a, b, h1, ↓reduceIte]
          have hp2 : p.2 + (k + 1) = k + 1 + n - p.1 := by omega
          have hpow : (r : ℝ) ^ p.1 * (r : ℝ) ^ p.2 = (r : ℝ) ^ n := by rw [← pow_add, hpeq]
          have hnf : (n ! : ℝ) ≠ 0 := by positivity
          rw [hp2]; field_simp; exact hpow
        · simp only [a, h1, ↓reduceIte, zero_mul]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, cauchyBetaCoeff]
      have hfilt : (Finset.antidiagonal n).filter (fun p : ℕ × ℕ ↦ p.1 < k + 1) =
          (Finset.range (min n k + 1)).image (fun j ↦ (j, n - j)) := by
        ext ⟨j, m⟩
        simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_image,
          Finset.mem_range, Prod.mk.injEq]
        constructor
        · rintro ⟨hjm, hjk⟩; exact ⟨j, by omega, rfl, by omega⟩
        · rintro ⟨j', hj', rfl, rfl⟩; omega
      rw [hfilt, Finset.sum_image (fun j₁ _ j₂ _ h ↦ (Prod.ext_iff.mp h).1), ← Finset.sum_mul]
    simp_rw [hsum_anti] at hcauchy
    have hint_sqrt : Integrable (fun n : ℕ ↦ 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) Po(r) :=
      integrable_of_bounded .of_discrete ⟨1, fun n ↦ by
        rw [abs_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_pos n))
          (by positivity)⟩
    have hs_cauchy : Summable (fun n : ℕ ↦ cauchyBetaCoeff k n * ((r : ℝ) ^ n / (n ! : ℝ))) := by
      have hm := summable_sum_mul_antidiagonal_of_summable_mul
        (summable_mul_of_summable_norm ha_norm hb_norm)
      simpa only [hsum_anti] using hm
    have hs_exp_cauchy :
        Summable (fun n : ℕ ↦ exp (-(r : ℝ)) * (cauchyBetaCoeff k n * ((r : ℝ) ^ n / (n ! : ℝ)))) :=
      hs_cauchy.mul_left _
    have hpt_le (n : ℕ) :
        exp (-(r : ℝ)) * (cauchyBetaCoeff k n * ((r : ℝ) ^ n / (n ! : ℝ))) ≤
          exp (-(r : ℝ)) * (r : ℝ) ^ n / (n ! : ℝ) * (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
      have h1 : cauchyBetaCoeff k n ≤ 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) :=
        cauchyBetaCoeff_le_inv_sqrt k n
      calc exp (-(r : ℝ)) * (cauchyBetaCoeff k n * ((r : ℝ) ^ n / (n ! : ℝ)))
          = (exp (-(r : ℝ)) * (r : ℝ) ^ n / (n ! : ℝ)) * cauchyBetaCoeff k n := by ring
        _ ≤ (exp (-(r : ℝ)) * (r : ℝ) ^ n / (n ! : ℝ)) * (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = exp (-(r : ℝ)) * (r : ℝ) ^ n / (n ! : ℝ) * (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) := by ring
    have hsum_int_sqrt := hasSum_integral_poissonMeasure hint_sqrt
    have hle_int : |poissonSteinSol r h (k + 1)| ≤
        ∫ n : ℕ, 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) ∂poissonMeasure r := by
      refine hprod.trans ?_
      rw [mul_assoc, hcauchy, ← tsum_mul_left]
      refine hs_exp_cauchy.tsum_le_tsum hpt_le ?_ |>.trans_eq ?_
      · exact hsum_int_sqrt.summable
      · simpa only [smul_eq_mul] using hsum_int_sqrt.tsum_eq
    have hmem : MemLp (fun n : ℕ ↦ 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) 2 Po(r) :=
      MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun n ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_pos n))
          (by positivity))
    have hcs := MeasureTheory.integral_le_sqrt_integral_sq hmem
    have hsq_eq : (fun n : ℕ ↦ (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ 2) =
        fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ := by
      funext n; rw [div_pow, one_pow, Real.sq_sqrt (by positivity), one_div]
    rw [hsq_eq, integral_inv_succ_poissonMeasure r hr] at hcs
    have hle_inv : (1 - exp (-(r : ℝ))) / (r : ℝ) ≤ 1 / (r : ℝ) :=
      div_le_div_of_nonneg_right (by linarith [exp_pos (-(r : ℝ))]) r.coe_nonneg
    have hsqrt_le : Real.sqrt ((1 - exp (-(r : ℝ))) / (r : ℝ)) ≤ 1 / Real.sqrt (r : ℝ) :=
      (Real.sqrt_le_sqrt hle_inv).trans_eq (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one])
    exact hle_int.trans (hcs.trans hsqrt_le)

/-- Sharp supremum bound `|poissonSteinSol r h k| ≤ 1 / max 1 √r` (`r ≠ 0`, `0 ≤ h ≤ 1`). -/
theorem abs_poissonSteinSol_le_inv_max_one_sqrt {r : ℝ≥0} (hr : r ≠ 0) {h : ℕ → ℝ}
    (hh : ∀ j, 0 ≤ h j ∧ h j ≤ 1) (k : ℕ) :
    |poissonSteinSol r h k| ≤ 1 / max 1 (Real.sqrt (r : ℝ)) := by
  have h1 : |poissonSteinSol r h k| ≤ 1 := abs_poissonSteinSol_le_one r hh k
  have h2 : |poissonSteinSol r h k| ≤ 1 / Real.sqrt (r : ℝ) :=
    abs_poissonSteinSol_le_inv_sqrt hr hh k
  rcases le_total 1 (Real.sqrt (r : ℝ)) with hle | hlt
  · rwa [max_eq_right hle]
  · rw [max_eq_left hlt, div_one]; exact h1

/-- Forward-difference bound `|Δ g_{r, h}(k)| ≤ 1 / max 1 r` (`r ≠ 0`, `0 ≤ h ≤ 1`). -/
theorem abs_poissonSteinSol_succ_sub_le_inv_max_one {r : ℝ≥0} (hr : r ≠ 0) {h : ℕ → ℝ}
    (hh : ∀ j, 0 ≤ h j ∧ h j ≤ 1) (k : ℕ) :
    |poissonSteinSol r h (k + 1) - poissonSteinSol r h k| ≤ 1 / max 1 (r : ℝ) := by
  have hle := (abs_poissonSteinSol_succ_sub_le hr hh k).trans (one_sub_exp_neg_div_le_min hr)
  rcases le_total 1 (r : ℝ) with hr1 | hr1
  · rw [max_eq_right hr1, one_div]; exact hle.trans (min_le_right _ _)
  · rw [max_eq_left hr1, div_one]; exact hle.trans (min_le_left _ _)

/-- Indicator specialization: `|poissonSteinSetSol r A k| ≤ 1 / max 1 √r` (`r ≠ 0`). -/
theorem abs_poissonSteinSetSol_le_inv_max_one_sqrt {r : ℝ≥0} (hr : r ≠ 0) (A : Set ℕ) (k : ℕ) :
    |poissonSteinSetSol r A k| ≤ 1 / max 1 (Real.sqrt (r : ℝ)) := by
  rw [poissonSteinSetSol_apply]
  exact abs_poissonSteinSol_le_inv_max_one_sqrt hr (fun j ↦ by by_cases hj : j ∈ A <;> simp [hj]) k

/-- Indicator specialization: `|Δ (poissonSteinSetSol r A)(k)| ≤ 1 / max 1 r` (`r ≠ 0`). -/
theorem abs_poissonSteinSetSol_succ_sub_le_inv_max_one {r : ℝ≥0} (hr : r ≠ 0) (A : Set ℕ) (k : ℕ) :
    |poissonSteinSetSol r A (k + 1) - poissonSteinSetSol r A k| ≤ 1 / max 1 (r : ℝ) := by
  rw [poissonSteinSetSol_apply, poissonSteinSetSol_apply]
  exact abs_poissonSteinSol_succ_sub_le_inv_max_one hr
    (fun j ↦ by by_cases hj : j ∈ A <;> simp [hj]) k

/-- Sharp probability-scale Chen–Stein total-variation criterion (`r ≠ 0`) using `1 / max 1 √r`
and `1 / max 1 r`. -/
theorem tvDist_poissonMeasure_div_two_le_of_forall_poissonSteinOp_le {r : ℝ≥0} (hr : r ≠ 0)
    {μ : Measure ℕ} [IsProbabilityMeasure μ] (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ)
    {c : ℝ} (hc : ∀ g : ℕ → ℝ, (∀ k, |g k| ≤ 1 / max 1 (Real.sqrt (r : ℝ))) →
      (∀ k, |g (k + 1) - g k| ≤ 1 / max 1 (r : ℝ)) →
      |∫ k, poissonSteinOp r g k ∂μ| ≤ c) :
    tvDist μ (poissonMeasure r) / 2 ≤ c := by
  refine tvDist_div_two_le_of_forall_abs_measureReal_sub_le fun A _ ↦ ?_
  let g := poissonSteinSetSol r A
  have hg_sup := abs_poissonSteinSetSol_le_inv_max_one_sqrt hr A
  have hstein := hc g hg_sup (abs_poissonSteinSetSol_succ_sub_le_inv_max_one hr A)
  have hint_g1 : Integrable (fun k ↦ (r : ℝ) * g (k + 1)) μ :=
    (integrable_of_bounded .of_discrete ⟨_, fun k ↦ hg_sup (k + 1)⟩).const_mul (r : ℝ)
  have hint_kg : Integrable (fun k : ℕ ↦ (k : ℝ) * g k) μ :=
    integrable_natCast_mul_of_bounded hint ⟨_, hg_sup⟩
  have h1 : ∫ k, poissonSteinOp r g k ∂μ =
      (∫ k, (r : ℝ) * g (k + 1) ∂μ) - ∫ k, (k : ℝ) * g k ∂μ := by
    simp_rw [poissonSteinOp_apply]; exact integral_sub hint_g1 hint_kg
  have h2 : (∫ k, (r : ℝ) * g (k + 1) ∂μ) - (∫ k, (k : ℝ) * g k ∂μ) =
      μ.real A - Po(r).real A := by
    rw [← h1, show (fun k ↦ poissonSteinOp r g k) =
        fun k ↦ A.indicator (fun _ ↦ (1 : ℝ)) k - Po(r).real A from
        funext (poissonSteinOp_poissonSteinSetSol r A),
      integral_sub (integrable_indicator_one .of_discrete) (integrable_const _),
      integral_indicator_const _ MeasurableSet.of_discrete]
    simp [smul_eq_mul, probReal_univ]
  rwa [h1, h2] at hstein

end SharpSupremumBound

/-! ### 3. Weighted Sums of Independent Count Random Variables -/

section WeightedIndependentSums

private lemma integrable_natCast_of_sq {μ : Measure ℕ}
    (hint2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) μ :=
  hint2.mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun k ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)]
    cases k with
    | zero => simp
    | succ k => nlinarith [show (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos k])

private lemma summable_measureReal_singleton_mul {μ : Measure ℕ} {f : ℕ → ℝ}
    (hf : Integrable f μ) : Summable (fun k : ℕ ↦ μ.real {k} * f k) := by
  have hf_sum : Integrable f (Measure.sum fun k : ℕ ↦ μ {k} • Measure.dirac k) := by
    simpa only [Measure.sum_smul_dirac μ] using hf
  have hsi : Summable (fun k : ℕ ↦ ‖μ.real {k} * f k‖) := by
    convert hf_sum.summable_integral using 1
    funext k
    rw [integral_smul_measure, integral_dirac, measureReal_def, smul_eq_mul, norm_mul,
      Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact hsi.of_norm

private lemma map_mul_real_singleton_mul {μ : Measure ℕ} {c : ℕ} (hc : 0 < c) (j : ℕ) :
    (μ.map (fun n : ℕ ↦ c * n)).real {j * c} = μ.real {j} := by
  rw [measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
    ← measureReal_def]
  congr 1; ext n
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_left hc (h.trans (mul_comm j c)),
    fun h ↦ by subst h; ring⟩

private lemma map_mul_real_singleton_eq_zero {μ : Measure ℕ} {c j r : ℕ}
    (hr0 : 0 < r) (hrc : r < c) :
    (μ.map (fun n : ℕ ↦ c * n)).real {j * c + r} = 0 := by
  rw [measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  have hpre : (fun n : ℕ ↦ c * n) ⁻¹' {j * c + r} = ∅ := by
    ext n; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro h
    have hmod := congrArg (· % c) h
    rw [Nat.mul_mod_right, add_comm (j * c) r, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hrc] at hmod
    omega
  rw [hpre, measure_empty, ENNReal.toReal_zero]

private def divModEquiv (c : ℕ) (hc : 0 < c) : ℕ × Fin c ≃ ℕ where
  toFun p := p.1 * c + p.2.1
  invFun k := (k / c, ⟨k % c, Nat.mod_lt k hc⟩)
  left_inv p := by
    ext
    · dsimp
      rw [add_comm (p.1 * c) p.2.1, Nat.add_mul_div_right _ _ hc,
        Nat.div_eq_of_lt p.2.2, zero_add]
    · dsimp
      rw [add_comm (p.1 * c) p.2.1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.2]
  right_inv k := by dsimp; rw [mul_comm (k / c) c, Nat.div_add_mod]

/-- Per-summand Chen–Stein discrepancy `δ(c, μ)` for a count law `μ : Measure ℕ` with weight
`c : ℕ`:
`∑' k : ℕ, k * |c * E[μ] * (μ.map (c * ·)).real {k} - (k + 1) * (μ.map (c * ·)).real {k + 1}|`. -/
noncomputable def weightedSteinSumTerm (c : ℕ) (μ : Measure ℕ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) *
    |(c : ℝ) * (∫ n : ℕ, (n : ℝ) ∂μ) * (μ.map (fun n : ℕ ↦ c * n)).real {k} -
      ((k + 1 : ℕ) : ℝ) * (μ.map (fun n : ℕ ↦ c * n)).real {k + 1}|

/-- Definitional unfolding of `ProbabilityTheory.weightedSteinSumTerm`. -/
theorem weightedSteinSumTerm_def (c : ℕ) (μ : Measure ℕ) :
    weightedSteinSumTerm c μ =
      ∑' k : ℕ, (k : ℝ) *
        |(c : ℝ) * (∫ n : ℕ, (n : ℝ) ∂μ) * (μ.map (fun n : ℕ ↦ c * n)).real {k} -
          ((k + 1 : ℕ) : ℝ) * (μ.map (fun n : ℕ ↦ c * n)).real {k + 1}| := by rfl

/-- `weightedSteinSumTerm c μ` is always nonnegative. -/
theorem weightedSteinSumTerm_nonneg (c : ℕ) (μ : Measure ℕ) : 0 ≤ weightedSteinSumTerm c μ :=
  tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg k) (abs_nonneg _)

/-- For zero weight `c = 0`, `weightedSteinSumTerm 0 μ = 0`. -/
@[simp]
theorem weightedSteinSumTerm_zero (μ : Measure ℕ) : weightedSteinSumTerm 0 μ = 0 := by
  rw [weightedSteinSumTerm_def]
  have hterm (k : ℕ) : (k : ℝ) *
      |((0 : ℕ) : ℝ) * (∫ n : ℕ, (n : ℝ) ∂μ) * (μ.map (fun n : ℕ ↦ 0 * n)).real {k} -
        ((k + 1 : ℕ) : ℝ) * (μ.map (fun n : ℕ ↦ 0 * n)).real {k + 1}| = 0 := by
    have hzero : (μ.map (fun n : ℕ ↦ 0 * n)).real {k + 1} = 0 := by
      rw [measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
      have hpre : (fun n : ℕ ↦ 0 * n) ⁻¹' {k + 1} = ∅ := by ext n; simp
      rw [hpre, measure_empty, ENNReal.toReal_zero]
    rw [hzero]
    simp
  simp_rw [hterm, tsum_zero]

/-- Under finite second moment of `μ : Measure ℕ`, the series defining `weightedSteinSumTerm c μ`
is summable. -/
theorem summable_weightedSteinSumTerm {μ : Measure ℕ} (c : ℕ)
    (hint2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    Summable (fun k : ℕ ↦ (k : ℝ) *
      |(c : ℝ) * (∫ n : ℕ, (n : ℝ) ∂μ) * (μ.map (fun n : ℕ ↦ c * n)).real {k} -
        ((k + 1 : ℕ) : ℝ) * (μ.map (fun n : ℕ ↦ c * n)).real {k + 1}|) := by
  let ν := μ.map (fun n : ℕ ↦ c * n)
  have hint2_ν : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν := by
    rw [integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aemeasurable]
    have hfun : (fun n : ℕ ↦ ((c * n : ℕ) : ℝ) ^ 2) =
        fun n : ℕ ↦ (c : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
      funext n; push_cast; ring
    simpa only [Function.comp_def, hfun] using hint2.const_mul ((c : ℝ) ^ 2)
  have hint1_ν : Integrable (fun k : ℕ ↦ (k : ℝ)) ν := integrable_natCast_of_sq hint2_ν
  have hs1 : Summable (fun k : ℕ ↦ ν.real {k} * (k : ℝ)) :=
    summable_measureReal_singleton_mul hint1_ν
  have hs2 : Summable (fun k : ℕ ↦ ν.real {k} * (k : ℝ) ^ 2) :=
    summable_measureReal_singleton_mul hint2_ν
  have hs2_shift : Summable (fun k : ℕ ↦ ν.real {k + 1} * ((k + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr hs2
  let m := ∫ n : ℕ, (n : ℝ) ∂μ
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (abs_nonneg _))
    (fun k ↦ ?_) ((hs1.mul_left ((c : ℝ) * |m|)).add hs2_shift)
  have h1 : (k : ℝ) * |(c : ℝ) * m * ν.real {k} - ((k + 1 : ℕ) : ℝ) * ν.real {k + 1}| ≤
      (k : ℝ) * (|(c : ℝ) * m * ν.real {k}| + |((k + 1 : ℕ) : ℝ) * ν.real {k + 1}|) :=
    mul_le_mul_of_nonneg_left (abs_sub _ _) (Nat.cast_nonneg k)
  have h2 : (k : ℝ) * |(c : ℝ) * m * ν.real {k}| = (c : ℝ) * |m| * (ν.real {k} * (k : ℝ)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg c), abs_of_nonneg measureReal_nonneg]
    ring
  have h3 : (k : ℝ) * |((k + 1 : ℕ) : ℝ) * ν.real {k + 1}| ≤
      ν.real {k + 1} * ((k + 1 : ℕ) : ℝ) ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)]
    have hk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    nlinarith [show 0 ≤ ((k + 1 : ℕ) : ℝ) * ν.real {k + 1} by positivity]
  linarith

/-- Shifted `k ≥ 1` series representation of `weightedSteinSumTerm`. -/
theorem weightedSteinSumTerm_eq_tsum_succ (c : ℕ) (μ : Measure ℕ) :
    weightedSteinSumTerm c μ =
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) *
        |(c : ℝ) * (∫ n : ℕ, (n : ℝ) ∂μ) * (μ.map (fun n : ℕ ↦ c * n)).real {k + 1} -
          ((k + 2 : ℕ) : ℝ) * (μ.map (fun n : ℕ ↦ c * n)).real {k + 2}| := by
  rw [weightedSteinSumTerm_def]
  let g : ℕ → ℝ := fun k ↦ (k : ℝ) *
    |(c : ℝ) * (∫ n : ℕ, (n : ℝ) ∂μ) * (μ.map (fun n : ℕ ↦ c * n)).real {k} -
      ((k + 1 : ℕ) : ℝ) * (μ.map (fun n : ℕ ↦ c * n)).real {k + 1}|
  change ∑' k : ℕ, g k = ∑' k : ℕ, g (k + 1)
  by_cases hs : Summable g
  · rw [hs.tsum_eq_zero_add]; simp [g]
  · have hs1 : ¬ Summable (fun k ↦ g (k + 1)) := by rwa [summable_nat_add_iff 1]
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hs1]

/-- For unit weight `c = 1`, `weightedSteinSumTerm 1 μ` reduces directly to the unscaled
Chen–Stein series on `μ`. -/
theorem weightedSteinSumTerm_eq_tsum_of_eq_one (μ : Measure ℕ) :
    weightedSteinSumTerm 1 μ =
      ∑' k : ℕ, (k : ℝ) *
        |(∫ n : ℕ, (n : ℝ) ∂μ) * μ.real {k} - ((k + 1 : ℕ) : ℝ) * μ.real {k + 1}| := by
  rw [weightedSteinSumTerm_def]
  simp only [Nat.cast_one, one_mul]
  have hid : (fun n : ℕ ↦ n) = id := rfl
  simp only [hid, Measure.map_id]

/-- Exact shifted `j ≥ 1` series evaluation of `weightedSteinSumTerm c μ` for `2 ≤ c` under a
finite second moment. -/
theorem weightedSteinSumTerm_eq_tsum_of_two_le {μ : Measure ℕ} {c : ℕ} (hc : 2 ≤ c)
    (hint2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    weightedSteinSumTerm c μ =
      ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (c : ℝ) *
        ((c : ℝ) * (∫ n : ℕ, (n : ℝ) ∂μ) + ((j + 1 : ℕ) : ℝ) * (c : ℝ) - 1) *
          μ.real {j + 1} := by
  have hc0 : 0 < c := by omega
  let m₁ : ℝ := ∫ n : ℕ, (n : ℝ) ∂μ
  have hm₁ : 0 ≤ m₁ := integral_nonneg fun n ↦ Nat.cast_nonneg n
  let ν := μ.map (fun n : ℕ ↦ c * n)
  let f : ℕ → ℝ := fun k ↦ (k : ℝ) *
    |(c : ℝ) * m₁ * ν.real {k} - ((k + 1 : ℕ) : ℝ) * ν.real {k + 1}|
  have hs_f : Summable f := summable_weightedSteinSumTerm c hint2
  have hs_prod : Summable (fun p : ℕ × Fin c ↦ f (divModEquiv c hc0 p)) :=
    (Equiv.summable_iff (divModEquiv c hc0)).mpr hs_f
  have heq_prod : weightedSteinSumTerm c μ = ∑' j : ℕ, ∑ r : Fin c, f (j * c + r.1) := by
    rw [weightedSteinSumTerm_def, ← (divModEquiv c hc0).tsum_eq f, hs_prod.tsum_prod]
    exact tsum_congr fun j ↦ tsum_fintype _
  let r₀ : Fin c := ⟨0, hc0⟩
  let r₁ : Fin c := ⟨c - 1, by omega⟩
  have hr₀₁ : r₀ ≠ r₁ := by
    intro h; have := congrArg Fin.val h; dsimp [r₀, r₁] at this; omega
  have hsum_fin (j : ℕ) : ∑ r : Fin c, f (j * c + r.1) =
      ((j : ℝ) * (c : ℝ) ^ 2 * m₁) * μ.real {j} +
        (((j + 1 : ℕ) : ℝ) * (c : ℝ) - 1) * (((j + 1 : ℕ) : ℝ) * (c : ℝ)) * μ.real {j + 1} := by
    rw [← Finset.add_sum_erase Finset.univ (fun r : Fin c ↦ f (j * c + r.1)) (Finset.mem_univ r₀),
      ← Finset.add_sum_erase (Finset.univ.erase r₀) (fun r : Fin c ↦ f (j * c + r.1))
        (Finset.mem_erase.mpr ⟨hr₀₁.symm, Finset.mem_univ r₁⟩)]
    have hrest : ∑ r ∈ (Finset.univ.erase r₀).erase r₁, f (j * c + r.1) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_ne₁ : r ≠ r₁ := (Finset.mem_erase.mp hr).1
      have hr_ne₀ : r ≠ r₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      have hr0_lt : 0 < r.1 := Nat.pos_of_ne_zero fun h0 ↦ hr_ne₀ (Fin.ext h0)
      have hr1_lt : r.1 + 1 < c := by
        have hlt := r.2
        have hne : r.1 ≠ c - 1 := fun h1 ↦ hr_ne₁ (Fin.ext h1)
        omega
      have hz1 : ν.real {j * c + r.1} = 0 := map_mul_real_singleton_eq_zero hr0_lt r.2
      have hz2 : ν.real {j * c + r.1 + 1} = 0 := by
        rw [add_assoc]; exact map_mul_real_singleton_eq_zero (by omega) hr1_lt
      simp [f, hz1, hz2]
    have hval₀ : f (j * c + r₀.1) = ((j : ℝ) * (c : ℝ) ^ 2 * m₁) * μ.real {j} := by
      have hk : j * c + r₀.1 = j * c := by simp [r₀]
      have hz : ν.real {j * c + 1} = 0 := map_mul_real_singleton_eq_zero zero_lt_one (by omega)
      have hm : ν.real {j * c} = μ.real {j} := map_mul_real_singleton_mul hc0 j
      dsimp only [f]
      rw [hk, hz, hm, mul_zero, sub_zero,
        abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg c) hm₁) measureReal_nonneg)]
      push_cast; ring
    have hval₁ : f (j * c + r₁.1) =
        (((j + 1 : ℕ) : ℝ) * (c : ℝ) - 1) * (((j + 1 : ℕ) : ℝ) * (c : ℝ)) * μ.real {j + 1} := by
      have hz : ν.real {j * c + r₁.1} = 0 :=
        map_mul_real_singleton_eq_zero (by dsimp [r₁]; omega) r₁.2
      have hk1 : j * c + r₁.1 + 1 = (j + 1) * c := by
        dsimp [r₁]; rw [add_assoc, Nat.sub_add_cancel (by omega)]; ring
      have hm : ν.real {(j + 1) * c} = μ.real {j + 1} := map_mul_real_singleton_mul hc0 (j + 1)
      have hcast_k : ((j * c + r₁.1 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) * (c : ℝ) - 1 := by
        have h1 : (j * c + r₁.1) + 1 = (j + 1) * c := hk1
        have h2 : (((j * c + r₁.1 + 1 : ℕ) : ℝ)) = (((j + 1) * c : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h2 ⊢; linarith
      dsimp only [f]
      rw [hz, hk1, hm, mul_zero, zero_sub, abs_neg,
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg), hcast_k]
      push_cast; ring
    rw [hval₀, hval₁, hrest, add_zero]
  have hint1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ := integrable_natCast_of_sq hint2
  have hs_j1 : Summable (fun j : ℕ ↦ μ.real {j} * (j : ℝ)) :=
    summable_measureReal_singleton_mul hint1
  have hs_j2 : Summable (fun j : ℕ ↦ μ.real {j} * (j : ℝ) ^ 2) :=
    summable_measureReal_singleton_mul hint2
  let A : ℕ → ℝ := fun j ↦ ((j : ℝ) * (c : ℝ) ^ 2 * m₁) * μ.real {j}
  let B : ℕ → ℝ := fun j ↦
    (((j + 1 : ℕ) : ℝ) * (c : ℝ) - 1) * (((j + 1 : ℕ) : ℝ) * (c : ℝ)) * μ.real {j + 1}
  have hs_A : Summable A := by
    convert hs_j1.mul_left ((c : ℝ) ^ 2 * m₁) using 1
    funext j; dsimp only [A]; ring
  have hs_B : Summable B := by
    have hs_B' : Summable (fun j : ℕ ↦
        (c : ℝ) ^ 2 * (μ.real {j} * (j : ℝ) ^ 2) - (c : ℝ) * (μ.real {j} * (j : ℝ))) :=
      (hs_j2.mul_left ((c : ℝ) ^ 2)).sub (hs_j1.mul_left (c : ℝ))
    have hshift := (summable_nat_add_iff 1).mpr hs_B'
    convert hshift using 1
    funext j; dsimp only [B]; push_cast; ring
  have hs_A1 : Summable (fun j : ℕ ↦ A (j + 1)) := (summable_nat_add_iff 1).mpr hs_A
  rw [heq_prod]
  simp_rw [hsum_fin]
  rw [hs_A.tsum_add hs_B, hs_A.tsum_eq_zero_add]
  have hA0 : A 0 = 0 := by simp [A]
  rw [hA0, zero_add, ← hs_A1.tsum_add hs_B]
  refine tsum_congr fun j ↦ ?_
  dsimp only [A, B]; push_cast; ring

/-- Exact closed-form evaluation of `weightedSteinSumTerm c μ` for `2 ≤ c`:
`δ(c, μ) = c² (E Y)² + c² E[Y²] - c E[Y]`. -/
theorem weightedSteinSumTerm_of_two_le {μ : Measure ℕ} {c : ℕ} (hc : 2 ≤ c)
    (hint2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    weightedSteinSumTerm c μ =
      (c : ℝ) ^ 2 * (∫ k : ℕ, (k : ℝ) ∂μ) ^ 2 +
        (c : ℝ) ^ 2 * (∫ k : ℕ, (k : ℝ) ^ 2 ∂μ) -
        (c : ℝ) * ∫ k : ℕ, (k : ℝ) ∂μ := by
  rw [weightedSteinSumTerm_eq_tsum_of_two_le hc hint2]
  have hint1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ := integrable_natCast_of_sq hint2
  have hs_j1 : Summable (fun j : ℕ ↦ μ.real {j} * (j : ℝ)) :=
    summable_measureReal_singleton_mul hint1
  have hs_j2 : Summable (fun j : ℕ ↦ μ.real {j} * (j : ℝ) ^ 2) :=
    summable_measureReal_singleton_mul hint2
  let m₁ : ℝ := ∫ k : ℕ, (k : ℝ) ∂μ
  let m₂ : ℝ := ∫ k : ℕ, (k : ℝ) ^ 2 ∂μ
  let F : ℕ → ℝ := fun j ↦ (j : ℝ) * (c : ℝ) * ((c : ℝ) * m₁ + (j : ℝ) * (c : ℝ) - 1) * μ.real {j}
  have hs_F : Summable F := by
    have hF : F = fun j : ℕ ↦
        ((c : ℝ) ^ 2 * m₁ - (c : ℝ)) * (μ.real {j} * (j : ℝ)) +
          (c : ℝ) ^ 2 * (μ.real {j} * (j : ℝ) ^ 2) := by
      funext j; dsimp only [F]; ring
    rw [hF]
    exact (hs_j1.mul_left ((c : ℝ) ^ 2 * m₁ - (c : ℝ))).add (hs_j2.mul_left ((c : ℝ) ^ 2))
  have htsum_shift :
      (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (c : ℝ) *
        ((c : ℝ) * m₁ + ((j + 1 : ℕ) : ℝ) * (c : ℝ) - 1) * μ.real {j + 1}) =
        ∑' j : ℕ, F j := by
    rw [hs_F.tsum_eq_zero_add]
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, zero_add]
  have hm₁_tsum : ∑' j : ℕ, μ.real {j} * (j : ℝ) = m₁ := by
    simpa only [smul_eq_mul] using (integral_countable hint1).symm
  have hm₂_tsum : ∑' j : ℕ, μ.real {j} * (j : ℝ) ^ 2 = m₂ := by
    simpa only [smul_eq_mul] using (integral_countable hint2).symm
  rw [htsum_shift]
  have hF_eq : ∑' j : ℕ, F j =
      ((c : ℝ) ^ 2 * m₁ - (c : ℝ)) * (∑' j : ℕ, μ.real {j} * (j : ℝ)) +
        (c : ℝ) ^ 2 * (∑' j : ℕ, μ.real {j} * (j : ℝ) ^ 2) := by
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← (hs_j1.mul_left ((c : ℝ) ^ 2 * m₁ - (c : ℝ))).tsum_add (hs_j2.mul_left ((c : ℝ) ^ 2))]
    exact tsum_congr fun j ↦ by dsimp only [F]; ring
  rw [hF_eq, hm₁_tsum, hm₂_tsum]; ring

private lemma abs_integral_weighted_leave_one_out_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X W : Ω → ℕ}
    (hX : Measurable X) (hW : Measurable W) (hind : IndepFun X W P)
    (hX1 : Integrable (fun ω ↦ (X ω : ℝ)) P)
    {c : ℕ} {Y : Ω → ℕ} (hXc : X = fun ω ↦ c * Y ω) (hY : Measurable Y)
    (hY2 : Integrable (fun ω ↦ (Y ω : ℝ) ^ 2) P)
    {g : ℕ → ℝ} {M D : ℝ} (hg_sup : ∀ k, |g k| ≤ M) (hg_diff : ∀ k, |g (k + 1) - g k| ≤ D) :
    |(∫ ω, (X ω : ℝ) ∂P) * ∫ ω, (g (W ω + X ω + 1) - g (W ω + 1)) ∂P -
        ∫ ω, (X ω : ℝ) * (g (W ω + X ω) - g (W ω + 1)) ∂P| ≤
      D * weightedSteinSumTerm c (P.map Y) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg_sup 0)
  have hD : 0 ≤ D := (abs_nonneg _).trans (hg_diff 0)
  let μX : Measure ℕ := P.map X
  let μW : Measure ℕ := P.map W
  have hmap_prod : P.map (fun ω ↦ (X ω, W ω)) = μX.prod μW :=
    hind.map_prod_eq_prod_map_map hX.aemeasurable hW.aemeasurable
  have hint_μX : Integrable (fun k : ℕ ↦ (k : ℝ)) μX := by
    rw [integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hX.aemeasurable]
    exact hX1
  let η : ℕ → ℝ := fun k ↦ ∫ w : ℕ, (g (w + k + 1) - g (w + 1)) ∂μW
  have hη_int : Integrable η μX :=
    integrable_of_bounded .of_discrete ⟨2 * M, fun k ↦ by
      refine abs_integral_le_integral_abs.trans ?_
      have hpt : ∀ w : ℕ, |g (w + k + 1) - g (w + 1)| ≤ 2 * M := fun w ↦ by
        have := abs_sub (g (w + k + 1)) (g (w + 1))
        linarith [hg_sup (w + k + 1), hg_sup (w + 1)]
      refine (integral_mono (integrable_of_bounded .of_discrete ⟨2 * M, fun w ↦ by
        simpa using hpt w⟩) (integrable_const _) hpt).trans_eq ?_
      simp [probReal_univ]⟩
  have hF1_int : Integrable (fun p : ℕ × ℕ ↦ g (p.2 + p.1 + 1) - g (p.2 + 1)) (μX.prod μW) :=
    integrable_of_bounded .of_discrete ⟨2 * M, fun p ↦ by
      have := abs_sub (g (p.2 + p.1 + 1)) (g (p.2 + 1))
      linarith [hg_sup (p.2 + p.1 + 1), hg_sup (p.2 + 1)]⟩
  have hA_eq : ∫ ω, (g (W ω + X ω + 1) - g (W ω + 1)) ∂P =
      ∑' k : ℕ, μX.real {k + 1} * η (k + 1) := by
    have hmap1 : ∫ p : ℕ × ℕ, (g (p.2 + p.1 + 1) - g (p.2 + 1)) ∂(P.map (fun ω ↦ (X ω, W ω))) =
        ∫ ω, (g (W ω + X ω + 1) - g (W ω + 1)) ∂P :=
      integral_map (hX.prodMk hW).aemeasurable Measurable.of_discrete.aestronglyMeasurable
    rw [← hmap1, hmap_prod, integral_prod _ hF1_int]
    have hs_η : Summable (fun k : ℕ ↦ μX.real {k} * η k) :=
      summable_measureReal_singleton_mul hη_int
    have heq : (fun k : ℕ ↦ ∫ w : ℕ, (g (w + k + 1) - g (w + 1)) ∂μW) = η := rfl
    rw [heq, integral_countable hη_int]
    simp only [smul_eq_mul]
    rw [hs_η.tsum_eq_zero_add]
    have h0 : η 0 = 0 := by simp [η]
    rw [h0, mul_zero, zero_add]
  let ξ : ℕ → ℝ := fun k ↦ (k : ℝ) * ∫ w : ℕ, (g (w + k) - g (w + 1)) ∂μW
  have hF2_int : Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (g (p.2 + p.1) - g (p.2 + 1)))
      (μX.prod μW) := by
    refine ((hint_μX.comp_fst μW).const_mul (2 * M)).mono'
      Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg p.1)]
    have hsub : |g (p.2 + p.1) - g (p.2 + 1)| ≤ 2 * M := by
      have := abs_sub (g (p.2 + p.1)) (g (p.2 + 1))
      linarith [hg_sup (p.2 + p.1), hg_sup (p.2 + 1)]
    calc (p.1 : ℝ) * |g (p.2 + p.1) - g (p.2 + 1)|
        ≤ (p.1 : ℝ) * (2 * M) := mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg p.1)
      _ = 2 * M * (p.1 : ℝ) := by ring
  have hξ_int : Integrable ξ μX := by
    refine (hint_μX.const_mul (2 * M)).mono' Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun k ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    have hpt : ∀ w : ℕ, |g (w + k) - g (w + 1)| ≤ 2 * M := fun w ↦ by
      have := abs_sub (g (w + k)) (g (w + 1))
      linarith [hg_sup (w + k), hg_sup (w + 1)]
    have hint_k : |∫ w : ℕ, (g (w + k) - g (w + 1)) ∂μW| ≤ 2 * M := by
      refine abs_integral_le_integral_abs.trans ?_
      refine (integral_mono (integrable_of_bounded .of_discrete ⟨2 * M, fun w ↦ by
        simpa using hpt w⟩) (integrable_const _) hpt).trans_eq ?_
      simp [probReal_univ]
    calc (k : ℝ) * |∫ w : ℕ, (g (w + k) - g (w + 1)) ∂μW|
        ≤ (k : ℝ) * (2 * M) := mul_le_mul_of_nonneg_left hint_k (Nat.cast_nonneg k)
      _ = 2 * M * (k : ℝ) := by ring
  have hB_eq : ∫ ω, (X ω : ℝ) * (g (W ω + X ω) - g (W ω + 1)) ∂P =
      ∑' k : ℕ, (((k + 2 : ℕ) : ℝ) * μX.real {k + 2}) * η (k + 1) := by
    have hmap2 :
        ∫ p : ℕ × ℕ, ((p.1 : ℝ) * (g (p.2 + p.1) - g (p.2 + 1))) ∂(P.map (fun ω ↦ (X ω, W ω))) =
          ∫ ω, (X ω : ℝ) * (g (W ω + X ω) - g (W ω + 1)) ∂P :=
      integral_map (hX.prodMk hW).aemeasurable Measurable.of_discrete.aestronglyMeasurable
    rw [← hmap2, hmap_prod, integral_prod _ hF2_int]
    have heq : (fun k : ℕ ↦ ∫ w : ℕ, (k : ℝ) * (g (w + k) - g (w + 1)) ∂μW) = ξ := by
      funext k; exact integral_const_mul (k : ℝ) _
    rw [heq, integral_countable hξ_int]
    simp only [smul_eq_mul]
    have hs_ξ : Summable (fun k : ℕ ↦ μX.real {k} * ξ k) :=
      summable_measureReal_singleton_mul hξ_int
    rw [hs_ξ.tsum_eq_zero_add]
    have hs_ξ1 : Summable (fun k : ℕ ↦ μX.real {k + 1} * ξ (k + 1)) :=
      (summable_nat_add_iff 1).mpr hs_ξ
    rw [hs_ξ1.tsum_eq_zero_add]
    have hξ0 : μX.real {0} * ξ 0 = 0 := by simp [ξ]
    have hξ1 : μX.real {0 + 1} * ξ (0 + 1) = 0 := by simp [ξ]
    rw [hξ0, hξ1, zero_add, zero_add]
    refine tsum_congr fun k ↦ ?_
    dsimp only [ξ, η]
    have hfun : (fun w : ℕ ↦ g (w + (k + 1 + 1)) - g (w + 1)) =
        fun w : ℕ ↦ g (w + (k + 1) + 1) - g (w + 1) := by
      funext w; rw [add_assoc w (k + 1) 1]
    rw [hfun]; ring
  let mX : ℝ := ∫ ω, (X ω : ℝ) ∂P
  have hs_term1 : Summable (fun k : ℕ ↦ (mX * μX.real {k + 1}) * η (k + 1)) := by
    have hs :=
      ((summable_nat_add_iff 1).mpr (summable_measureReal_singleton_mul hη_int)).mul_left mX
    convert hs using 1; funext k; ring
  have hs_term2 : Summable (fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ) * μX.real {k + 2}) * η (k + 1)) := by
    have hs := (summable_nat_add_iff 2).mpr (summable_measureReal_singleton_mul hξ_int)
    convert hs using 1
    funext k
    dsimp only [ξ, η]
    have hfun : (fun w : ℕ ↦ g (w + (k + 2)) - g (w + 1)) =
        fun w : ℕ ↦ g (w + (k + 1) + 1) - g (w + 1) := by
      funext w; rw [show w + (k + 2) = w + (k + 1) + 1 by omega]
    rw [hfun]; ring
  have hA_mul : mX * ∫ ω, (g (W ω + X ω + 1) - g (W ω + 1)) ∂P =
      ∑' k : ℕ, (mX * μX.real {k + 1}) * η (k + 1) := by
    rw [hA_eq, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by ring
  have hsub_eq : mX * ∫ ω, (g (W ω + X ω + 1) - g (W ω + 1)) ∂P -
      ∫ ω, (X ω : ℝ) * (g (W ω + X ω) - g (W ω + 1)) ∂P =
      ∑' k : ℕ, (mX * μX.real {k + 1} - ((k + 2 : ℕ) : ℝ) * μX.real {k + 2}) * η (k + 1) := by
    rw [hA_mul, hB_eq, ← hs_term1.tsum_sub hs_term2]
    exact tsum_congr fun k ↦ by ring
  have hη_bound (k : ℕ) : |η (k + 1)| ≤ D * ((k + 1 : ℕ) : ℝ) := by
    have hpt (w : ℕ) : |g (w + (k + 1) + 1) - g (w + 1)| ≤ D * ((k + 1 : ℕ) : ℝ) := by
      refine (abs_sub_le_mul_abs_sub_of_fwdDiff_le hg_diff (w + (k + 1) + 1) (w + 1)).trans_eq ?_
      have hdiff : |((w + (k + 1) + 1 : ℕ) : ℝ) - ((w + 1 : ℕ) : ℝ)| = ((k + 1 : ℕ) : ℝ) := by
        push_cast; rw [show (w : ℝ) + ((k : ℝ) + 1) + 1 - ((w : ℝ) + 1) = (k : ℝ) + 1 by ring,
          abs_of_nonneg (by positivity)]
      rw [hdiff]
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono (integrable_of_bounded .of_discrete ⟨_, fun w ↦ by
      simpa using hpt w⟩) (integrable_const _) hpt).trans_eq ?_
    simp [probReal_univ]
  have hμY2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (P.map Y) := by
    rw [integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hY.aemeasurable]
    exact hY2
  have hμX_eq : μX = (P.map Y).map (fun n : ℕ ↦ c * n) := by
    dsimp only [μX]
    rw [hXc, show (fun ω ↦ c * Y ω) = (fun n ↦ c * n) ∘ Y from rfl,
      ← Measure.map_map Measurable.of_discrete hY]
  have hmX_eq : mX = (c : ℝ) * ∫ n : ℕ, (n : ℝ) ∂(P.map Y) := by
    dsimp only [mX]; rw [hXc]
    simp_rw [Nat.cast_mul]
    rw [integral_const_mul,
      ← integral_map hY.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  have hs_term : Summable (fun k : ℕ ↦ D * (((k + 1 : ℕ) : ℝ) *
      |mX * μX.real {k + 1} - ((k + 2 : ℕ) : ℝ) * μX.real {k + 2}|)) := by
    have hs := ((summable_nat_add_iff 1).mpr (summable_weightedSteinSumTerm c hμY2)).mul_left D
    convert hs using 1
    funext k; rw [hμX_eq, hmX_eq]
  have hpt_bound (k : ℕ) :
      |(mX * μX.real {k + 1} - ((k + 2 : ℕ) : ℝ) * μX.real {k + 2}) * η (k + 1)| ≤
        D * (((k + 1 : ℕ) : ℝ) *
          |mX * μX.real {k + 1} - ((k + 2 : ℕ) : ℝ) * μX.real {k + 2}|) := by
    rw [abs_mul]
    calc |mX * μX.real {k + 1} - ((k + 2 : ℕ) : ℝ) * μX.real {k + 2}| * |η (k + 1)|
        ≤ |mX * μX.real {k + 1} - ((k + 2 : ℕ) : ℝ) * μX.real {k + 2}| *
            (D * ((k + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (hη_bound k) (abs_nonneg _)
      _ = D * (((k + 1 : ℕ) : ℝ) *
            |mX * μX.real {k + 1} - ((k + 2 : ℕ) : ℝ) * μX.real {k + 2}|) := by ring
  have hs_abs : Summable (fun k : ℕ ↦
      |(mX * μX.real {k + 1} - ((k + 2 : ℕ) : ℝ) * μX.real {k + 2}) * η (k + 1)|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt_bound hs_term
  have hs_norm : Summable (fun k : ℕ ↦
      ‖(mX * μX.real {k + 1} - ((k + 2 : ℕ) : ℝ) * μX.real {k + 2}) * η (k + 1)‖) := by
    simpa only [Real.norm_eq_abs] using hs_abs
  calc |mX * ∫ ω, (g (W ω + X ω + 1) - g (W ω + 1)) ∂P -
          ∫ ω, (X ω : ℝ) * (g (W ω + X ω) - g (W ω + 1)) ∂P|
      = |∑' k : ℕ, (mX * μX.real {k + 1} - ((k + 2 : ℕ) : ℝ) * μX.real {k + 2}) * η (k + 1)| := by
          rw [hsub_eq]
    _ ≤ ∑' k : ℕ, |(mX * μX.real {k + 1} - ((k + 2 : ℕ) : ℝ) * μX.real {k + 2}) * η (k + 1)| :=
          norm_tsum_le_tsum_norm hs_norm
    _ ≤ ∑' k : ℕ, D * (((k + 1 : ℕ) : ℝ) *
            |mX * μX.real {k + 1} - ((k + 2 : ℕ) : ℝ) * μX.real {k + 2}|) :=
          hs_abs.tsum_le_tsum hpt_bound hs_term
    _ = D * weightedSteinSumTerm c (P.map Y) := by
          rw [tsum_mul_left, weightedSteinSumTerm_eq_tsum_succ, hμX_eq, hmX_eq]

/-- General Chen–Stein expectation bound for a weighted sum `∑ i, c i * Y i` of mutually
independent `ℕ`-valued random variables with finite second moments. -/
theorem abs_integral_poissonSteinOp_weighted_sum_le
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype ι] {Y : ι → Ω → ℕ} (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (hY2 : ∀ i, Integrable (fun ω ↦ (Y i ω : ℝ) ^ 2) P) (c : ι → ℕ)
    (r : ℝ≥0) {g : ℕ → ℝ} {M D : ℝ}
    (hg_sup : ∀ k, |g k| ≤ M) (hg_diff : ∀ k, |g (k + 1) - g k| ≤ D) :
    |∫ ω, poissonSteinOp r g (∑ i, c i * Y i ω) ∂P| ≤
      M * |(r : ℝ) - ∫ ω, ((∑ i, c i * Y i ω : ℕ) : ℝ) ∂P| +
        D * ∑ i, weightedSteinSumTerm (c i) (P.map (Y i)) := by
  classical
  let X : ι → Ω → ℕ := fun i ω ↦ c i * Y i ω
  let Z : Ω → ℕ := fun ω ↦ ∑ i, X i ω
  let W : ι → Ω → ℕ := fun i ω ↦ ∑ j ∈ Finset.univ.erase i, X j ω
  have hX_meas (i : ι) : Measurable (X i) := measurable_const.mul (hY i)
  have hZ_meas : Measurable Z := Finset.measurable_sum Finset.univ fun i _ ↦ hX_meas i
  have hW_meas (i : ι) : Measurable (W i) :=
    Finset.measurable_sum (Finset.univ.erase i) fun j _ ↦ hX_meas j
  have hZ_split (i : ι) (ω : Ω) : Z ω = W i ω + X i ω := by
    dsimp only [Z, W]
    rw [add_comm, Finset.add_sum_erase Finset.univ (fun j ↦ X j ω) (Finset.mem_univ i)]
  have hY1 (i : ι) : Integrable (fun ω ↦ (Y i ω : ℝ)) P :=
    (hY2 i).mono' (measurable_from_nat.comp (hY i)).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      cases Y i ω with
      | zero => simp
      | succ n => nlinarith [show (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos n])
  have hX1 (i : ι) : Integrable (fun ω ↦ (X i ω : ℝ)) P := by
    have hfun : (fun ω ↦ (X i ω : ℝ)) = fun ω ↦ (c i : ℝ) * (Y i ω : ℝ) := by
      funext ω; dsimp only [X]; push_cast; rfl
    rw [hfun]; exact (hY1 i).const_mul (c i : ℝ)
  have hZ1 : Integrable (fun ω ↦ (Z ω : ℝ)) P := by
    have hfun : (fun ω ↦ (Z ω : ℝ)) = fun ω ↦ ∑ i, (X i ω : ℝ) := by
      funext ω; dsimp only [Z]; push_cast; rfl
    rw [hfun]; exact integrable_finsetSum Finset.univ fun i _ ↦ hX1 i
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg_sup 0)
  have hint_gZ1 : Integrable (fun ω ↦ g (Z ω + 1)) P :=
    integrable_of_bounded (Measurable.of_discrete.comp (hZ_meas.add_const 1))
      ⟨M, fun ω ↦ hg_sup (Z ω + 1)⟩
  have hint_gW1 (i : ι) : Integrable (fun ω ↦ g (W i ω + 1)) P :=
    integrable_of_bounded (Measurable.of_discrete.comp ((hW_meas i).add_const 1))
      ⟨M, fun ω ↦ hg_sup (W i ω + 1)⟩
  have hint_XgZ (i : ι) : Integrable (fun ω ↦ (X i ω : ℝ) * g (Z ω)) P :=
    ((hX1 i).const_mul M).mono'
      ((measurable_from_nat.comp (hX_meas i)).mul
        (Measurable.of_discrete.comp hZ_meas)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        calc (X i ω : ℝ) * |g (Z ω)| ≤ (X i ω : ℝ) * M :=
              mul_le_mul_of_nonneg_left (hg_sup (Z ω)) (Nat.cast_nonneg _)
          _ = M * (X i ω : ℝ) := by ring)
  have hint_XgW (i : ι) : Integrable (fun ω ↦ (X i ω : ℝ) * g (W i ω + 1)) P :=
    ((hX1 i).const_mul M).mono'
      ((measurable_from_nat.comp (hX_meas i)).mul
        (Measurable.of_discrete.comp ((hW_meas i).add_const 1))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        calc (X i ω : ℝ) * |g (W i ω + 1)| ≤ (X i ω : ℝ) * M :=
              mul_le_mul_of_nonneg_left (hg_sup (W i ω + 1)) (Nat.cast_nonneg _)
          _ = M * (X i ω : ℝ) := by ring)
  have hint_ZgZ : Integrable (fun ω ↦ (Z ω : ℝ) * g (Z ω)) P := by
    have hfun : (fun ω ↦ (Z ω : ℝ) * g (Z ω)) = fun ω ↦ ∑ i, (X i ω : ℝ) * g (Z ω) := by
      funext ω; dsimp only [Z]; push_cast; rw [Finset.sum_mul]
    rw [hfun]; exact integrable_finsetSum Finset.univ fun i _ ↦ hint_XgZ i
  have hind_X : iIndepFun X P :=
    hind.comp (fun i k ↦ c i * k) (fun _ ↦ Measurable.of_discrete)
  have hind_i (i : ι) : IndepFun (X i) (W i) P := by
    have h := (hind_X.indepFun_finsetSum_of_notMem hX_meas (Finset.notMem_erase i Finset.univ)).symm
    convert h using 1
    ext ω; dsimp only [W]; simp only [Finset.sum_apply]
  have hind_mul (i : ι) :
      ∫ ω, (X i ω : ℝ) * g (W i ω + 1) ∂P =
        (∫ ω, (X i ω : ℝ) ∂P) * ∫ ω, g (W i ω + 1) ∂P := by
    have hcomp : IndepFun (fun ω ↦ (X i ω : ℝ)) (fun ω ↦ g (W i ω + 1)) P :=
      (hind_i i).comp (measurable_from_nat : Measurable (Nat.cast : ℕ → ℝ))
        (Measurable.of_discrete : Measurable fun k ↦ g (k + 1))
    exact hcomp.integral_mul_eq_mul_integral
      (measurable_from_nat.comp (hX_meas i)).aestronglyMeasurable
      (Measurable.of_discrete.comp ((hW_meas i).add_const 1)).aestronglyMeasurable
  have hdecomp : ∫ ω, poissonSteinOp r g (Z ω) ∂P =
      ((r : ℝ) - ∫ ω, (Z ω : ℝ) ∂P) * ∫ ω, g (Z ω + 1) ∂P +
        ∑ i, ((∫ ω, (X i ω : ℝ) ∂P) * ∫ ω, (g (W i ω + X i ω + 1) - g (W i ω + 1)) ∂P -
          ∫ ω, (X i ω : ℝ) * (g (W i ω + X i ω) - g (W i ω + 1)) ∂P) := by
    have hZ_sum_int : ∫ ω, (Z ω : ℝ) ∂P = ∑ i, ∫ ω, (X i ω : ℝ) ∂P := by
      have hfun : (fun ω ↦ (Z ω : ℝ)) = fun ω ↦ ∑ i, (X i ω : ℝ) := by
        funext ω; dsimp only [Z]; push_cast; rfl
      rw [hfun, integral_finsetSum Finset.univ fun i _ ↦ hX1 i]
    have hZgZ_int : ∫ ω, (Z ω : ℝ) * g (Z ω) ∂P = ∑ i, ∫ ω, (X i ω : ℝ) * g (Z ω) ∂P := by
      have hfun : (fun ω ↦ (Z ω : ℝ) * g (Z ω)) = fun ω ↦ ∑ i, (X i ω : ℝ) * g (Z ω) := by
        funext ω; dsimp only [Z]; push_cast; rw [Finset.sum_mul]
      rw [hfun, integral_finsetSum Finset.univ fun i _ ↦ hint_XgZ i]
    have hop_int : ∫ ω, poissonSteinOp r g (Z ω) ∂P =
        (r : ℝ) * ∫ ω, g (Z ω + 1) ∂P - ∫ ω, (Z ω : ℝ) * g (Z ω) ∂P := by
      simp_rw [poissonSteinOp_apply]
      rw [integral_sub (hint_gZ1.const_mul _) hint_ZgZ, integral_const_mul]
    have hterm_eq (i : ι) :
        (∫ ω, (X i ω : ℝ) ∂P) * ∫ ω, (g (W i ω + X i ω + 1) - g (W i ω + 1)) ∂P -
          ∫ ω, (X i ω : ℝ) * (g (W i ω + X i ω) - g (W i ω + 1)) ∂P =
          (∫ ω, (X i ω : ℝ) ∂P) * ∫ ω, g (Z ω + 1) ∂P -
            ∫ ω, (X i ω : ℝ) * g (Z ω) ∂P := by
      have hW1 (ω : Ω) : g (W i ω + X i ω + 1) = g (Z ω + 1) := by rw [hZ_split i ω]
      have hW0 (ω : Ω) : g (W i ω + X i ω) = g (Z ω) := by rw [hZ_split i ω]
      simp_rw [hW1, hW0]
      rw [integral_sub hint_gZ1 (hint_gW1 i)]
      have hmul_sub : (fun ω ↦ (X i ω : ℝ) * (g (Z ω) - g (W i ω + 1))) =
          fun ω ↦ (X i ω : ℝ) * g (Z ω) - (X i ω : ℝ) * g (W i ω + 1) := by
        funext ω; ring
      rw [hmul_sub, integral_sub (hint_XgZ i) (hint_XgW i), hind_mul i]
      ring
    simp_rw [hterm_eq, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hZ_sum_int, ← hZgZ_int, hop_int]
    ring
  have hrate_bound :
      |((r : ℝ) - ∫ ω, (Z ω : ℝ) ∂P) * ∫ ω, g (Z ω + 1) ∂P| ≤
        M * |(r : ℝ) - ∫ ω, (Z ω : ℝ) ∂P| := by
    rw [abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono hint_gZ1.abs (integrable_const M) fun ω ↦ hg_sup (Z ω + 1)).trans_eq ?_
    simp [probReal_univ]
  have hsum_bound :
      |∑ i, ((∫ ω, (X i ω : ℝ) ∂P) * ∫ ω, (g (W i ω + X i ω + 1) - g (W i ω + 1)) ∂P -
          ∫ ω, (X i ω : ℝ) * (g (W i ω + X i ω) - g (W i ω + 1)) ∂P)| ≤
        D * ∑ i, weightedSteinSumTerm (c i) (P.map (Y i)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      abs_integral_weighted_leave_one_out_le (hX_meas i) (hW_meas i) (hind_i i) (hX1 i)
        (rfl : X i = fun ω ↦ c i * Y i ω) (hY i) (hY2 i) hg_sup hg_diff
  calc |∫ ω, poissonSteinOp r g (Z ω) ∂P|
      = |((r : ℝ) - ∫ ω, (Z ω : ℝ) ∂P) * ∫ ω, g (Z ω + 1) ∂P +
          ∑ i, ((∫ ω, (X i ω : ℝ) ∂P) * ∫ ω, (g (W i ω + X i ω + 1) - g (W i ω + 1)) ∂P -
            ∫ ω, (X i ω : ℝ) * (g (W i ω + X i ω) - g (W i ω + 1)) ∂P)| := by
          rw [hdecomp]
    _ ≤ |((r : ℝ) - ∫ ω, (Z ω : ℝ) ∂P) * ∫ ω, g (Z ω + 1) ∂P| +
          |∑ i, ((∫ ω, (X i ω : ℝ) ∂P) * ∫ ω, (g (W i ω + X i ω + 1) - g (W i ω + 1)) ∂P -
            ∫ ω, (X i ω : ℝ) * (g (W i ω + X i ω) - g (W i ω + 1)) ∂P)| := abs_add_le _ _
    _ ≤ M * |(r : ℝ) - ∫ ω, (Z ω : ℝ) ∂P| +
          D * ∑ i, weightedSteinSumTerm (c i) (P.map (Y i)) := add_le_add hrate_bound hsum_bound

/-- Probability-scale Chen–Stein total-variation bound (`tvDist / 2`) for a weighted sum
`∑ i, c i * Y i` of mutually independent `ℕ`-valued random variables with finite second moments
against `poissonMeasure r` (`r ≠ 0`). -/
theorem tvDist_map_weighted_sum_div_two_le
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype ι] {Y : ι → Ω → ℕ} (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (hY2 : ∀ i, Integrable (fun ω ↦ (Y i ω : ℝ) ^ 2) P) (c : ι → ℕ)
    {r : ℝ≥0} (hr : r ≠ 0) :
    tvDist (P.map (fun ω ↦ ∑ i, c i * Y i ω)) (poissonMeasure r) / 2 ≤
      |(r : ℝ) - ∫ ω, ((∑ i, c i * Y i ω : ℕ) : ℝ) ∂P| / max 1 (Real.sqrt (r : ℝ)) +
        (∑ i, weightedSteinSumTerm (c i) (P.map (Y i))) / max 1 (r : ℝ) := by
  let Z : Ω → ℕ := fun ω ↦ ∑ i, c i * Y i ω
  have hZ_meas : Measurable Z := Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul (hY i)
  have hprob : IsProbabilityMeasure (P.map Z) :=
    ⟨by rw [Measure.map_apply hZ_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hint_Z : Integrable (fun ω ↦ (Z ω : ℝ)) P := by
    have hY1 (i : ι) : Integrable (fun ω ↦ (Y i ω : ℝ)) P :=
      (hY2 i).mono' (measurable_from_nat.comp (hY i)).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        cases Y i ω with
        | zero => simp
        | succ n => nlinarith [show (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos n])
    have hfun : (fun ω ↦ (Z ω : ℝ)) = fun ω ↦ ∑ i, (c i : ℝ) * (Y i ω : ℝ) := by
      funext ω; dsimp only [Z]; push_cast; rfl
    rw [hfun]; exact integrable_finsetSum Finset.univ fun i _ ↦ (hY1 i).const_mul (c i : ℝ)
  have hint_map : Integrable (fun k : ℕ ↦ (k : ℝ)) (P.map Z) := by
    rw [integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hZ_meas.aemeasurable]
    exact hint_Z
  refine tvDist_poissonMeasure_div_two_le_of_forall_poissonSteinOp_le hr hint_map
    fun g hg_sup hg_diff ↦ ?_
  rw [integral_map hZ_meas.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  refine (abs_integral_poissonSteinOp_weighted_sum_le hY hind hY2 c r hg_sup hg_diff).trans_eq ?_
  simp only [one_div_mul_eq_div]

/-- For unit weight `c = 1`, a Poisson distribution `poissonMeasure μ` has zero Chen–Stein
discrepancy: `weightedSteinSumTerm 1 (poissonMeasure μ) = 0`. -/
@[simp]
theorem weightedSteinSumTerm_poissonMeasure (μ : ℝ≥0) :
    weightedSteinSumTerm 1 (poissonMeasure μ) = 0 := by
  rw [weightedSteinSumTerm_eq_tsum_of_eq_one, TauCeti.Probability.integral_natCast_poissonMeasure]
  have hterm (k : ℕ) : (k : ℝ) *
      |(μ : ℝ) * (poissonMeasure μ).real {k} -
        ((k + 1 : ℕ) : ℝ) * (poissonMeasure μ).real {k + 1}| = 0 := by
    rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton,
      Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hkf : (k ! : ℝ) ≠ 0 := by positivity
    have hid : (μ : ℝ) * (exp (-(μ : ℝ)) * (μ : ℝ) ^ k / (k ! : ℝ)) -
        ((k + 1 : ℕ) : ℝ) * (exp (-(μ : ℝ)) * ((μ : ℝ) ^ k * (μ : ℝ)) /
          (((k + 1 : ℕ) : ℝ) * (k ! : ℝ))) = 0 := by
      field_simp; ring
    rw [hid, abs_zero, mul_zero]
  simp_rw [hterm, tsum_zero]

/-- Bernoulli comparison witness: for `Y ~ Ber(1, 0, p)`, unit weight gives `p ^ 2` whereas
weight `c = 2` incurs the extra linear term `2 * p + 4 * p ^ 2`. -/
theorem weightedSteinSumTerm_bernoulli_two_vs_one (p : I) :
    weightedSteinSumTerm 1 Ber((1 : ℕ), 0, p) = (p : ℝ) ^ 2 ∧
      weightedSteinSumTerm 2 Ber((1 : ℕ), 0, p) = 2 * (p : ℝ) + 4 * (p : ℝ) ^ 2 := by
  let μ : Measure ℕ := Ber((1 : ℕ), 0, p)
  have hm1 : ∫ n : ℕ, (n : ℝ) ∂μ = (p : ℝ) := by
    rw [integral_bernoulliMeasure]; simp
  have hm2 : ∫ n : ℕ, (n : ℝ) ^ 2 ∂μ = (p : ℝ) := by
    rw [integral_bernoulliMeasure]; simp
  have hint2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ :=
    integrable_bernoulliMeasure (1 : ℕ) 0 p (fun k ↦ (k : ℝ) ^ 2)
  have h1_real : μ.real {1} = (p : ℝ) :=
    bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1) (by simp) (by simp)
  have h2_real (m : ℕ) : μ.real {m + 2} = 0 :=
    bernoulliMeasure_real_apply_of_notMem_of_notMem p (measurableSet_singleton (m + 2))
      (by simp) (by simp)
  constructor
  · rw [weightedSteinSumTerm_eq_tsum_of_eq_one, hm1]
    have hsingle : ∀ k : ℕ, k ≠ 1 →
        (k : ℝ) * |(p : ℝ) * μ.real {k} - ((k + 1 : ℕ) : ℝ) * μ.real {k + 1}| = 0 := by
      intro k hk
      cases k with
      | zero => simp
      | succ m =>
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [show m' + 1 + 1 = m' + 2 by omega, show m' + 2 + 1 = (m' + 1) + 2 by omega,
          h2_real m', h2_real (m' + 1)]
        simp
    rw [tsum_eq_single 1 hsingle, Nat.cast_one, one_mul, h1_real, show (1 : ℕ) + 1 = 0 + 2 by rfl,
      h2_real 0, mul_zero, sub_zero, abs_of_nonneg (mul_nonneg p.2.1 p.2.1), sq]
  · rw [weightedSteinSumTerm_of_two_le (le_refl 2) hint2, hm1, hm2]
    push_cast; ring

end WeightedIndependentSums

end ProbabilityTheory
