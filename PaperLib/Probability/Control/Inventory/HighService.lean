module

public import PaperLib.Probability.ExtremeValue.MeanResidualLife
public import PaperLib.Probability.Control.Inventory.Newsvendor

import TauCeti.Probability.Distributions.GeneralizedPareto.Cdf
import TauCeti.Probability.Distributions.GeneralizedPareto.Moments
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# High-Service Light-Tailed Demand and Newsvendor Cost Asymptotics

This module formalizes the high-service light-tailedness condition and the high-service optimal
newsvendor cost ratio asymptotic of Huh, Janakiraman, Muckstadt, and Rusmevichientong (2009):

1. **High-service light-tailedness**: `PaperLib.ProbabilityTheory.IsHighServiceLightTailed`
   requires a nonnegative integrable demand law `ν` with strictly positive mean that either is
   almost surely bounded above or has infinite right endpoint (`∀ d, cdf ν d < 1`) with sublinear
   mean residual life `meanResidualLife ν d / d → 0` as `d → +∞`. Includes `@[grind =]`
   characterization and sufficiency for NBU laws
   (`PaperLib.ProbabilityTheory.isHighServiceLightTailed_of_isNBU`).
2. **Discrete ratio-test criterion**: for natural-valued demand laws `ρ` satisfying
   `0 < ρ.real {k}` and `ρ.real {k + 1} ≤ r * ρ.real {k}` (`0 ≤ r < 1`) for all `k ≥ k₀`,
   establishes integrability, strict positivity of the mean, unbounded right endpoint, boundedness
   of `meanResidualLife` above `k₀`, and hence `IsHighServiceLightTailed`.
3. **High-service newsvendor optimal cost asymptotics**: for any non-Dirac, high-service
   light-tailed probability demand law `ν` and holding cost `h > 0`,
   `newsvendorOptCost ν (a * n) h / newsvendorOptCost ν (b * n) h → 1` as `n → +∞` (both over
   `ℝ` and `ℕ`).
4. **Non-vacuity and sharpness witnesses**: verifies `IsHighServiceLightTailed` for exponential
   (`expMeasure`), bounded continuous (`uniformMeasure 0 1`), and discrete ratio-test laws;
   exhibits `generalizedParetoMeasure 1 (1 / 2)` as a positive-mean integrable law failing
   `IsHighServiceLightTailed`; and shows `Measure.dirac 1` satisfies `IsHighServiceLightTailed`
   while violating the optimal cost ratio limit.

## Main declarations

* `PaperLib.ProbabilityTheory.IsHighServiceLightTailed`,
  `PaperLib.ProbabilityTheory.isHighServiceLightTailed_iff`,
  `PaperLib.ProbabilityTheory.isHighServiceLightTailed_of_bounded`,
  `PaperLib.ProbabilityTheory.isHighServiceLightTailed_of_tendsto_mrl_div`,
  `PaperLib.ProbabilityTheory.isHighServiceLightTailed_of_isNBU`
* `PaperLib.ProbabilityTheory.cdf_map_natCast_lt_one_of_discrete_ratio`,
  `PaperLib.ProbabilityTheory.integrable_id_map_natCast_of_discrete_ratio`,
  `PaperLib.ProbabilityTheory.integral_id_map_natCast_pos_of_discrete_ratio`,
  `PaperLib.ProbabilityTheory.meanResidualLife_map_natCast_le_of_discrete_ratio`,
  `PaperLib.ProbabilityTheory.tendsto_meanResidualLife_div_zero_of_discrete_ratio`,
  `PaperLib.ProbabilityTheory.isHighServiceLightTailed_of_discrete_ratio`
* `PaperLib.ProbabilityTheory.tendsto_newsvendorOptCost_of_bounded`,
  `PaperLib.ProbabilityTheory.tendsto_newsvendorOptCost_mul_div_self`,
  `PaperLib.ProbabilityTheory.tendsto_newsvendorOptCost_div_of_scaled`,
  `PaperLib.ProbabilityTheory.tendsto_newsvendorOptCost_div_of_scaled_nat`
* `PaperLib.ProbabilityTheory.isHighServiceLightTailed_expMeasure`,
  `PaperLib.ProbabilityTheory.exists_isHighServiceLightTailed_bounded`,
  `PaperLib.ProbabilityTheory.exists_isHighServiceLightTailed_discrete_ratio`,
  `PaperLib.ProbabilityTheory.not_isHighServiceLightTailed_generalizedParetoMeasure`,
  `PaperLib.ProbabilityTheory.isHighServiceLightTailed_dirac`,
  `PaperLib.ProbabilityTheory.not_tendsto_newsvendorOptCost_div_dirac`
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

private lemma meanResidualLife_nonneg (ν : Measure ℝ) (d : ℝ) : 0 ≤ meanResidualLife ν d := by
  rw [meanResidualLife_def]
  exact div_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ survivalFun_nonneg ν _)
    (survivalFun_nonneg ν d)

private lemma ae_le_iff_measure_Ioi_eq_zero {ν : Measure ℝ} {B : ℝ} :
    (∀ᵐ x ∂ν, x ≤ B) ↔ ν (Set.Ioi B) = 0 := by
  rw [ae_iff]
  have hset : {a : ℝ | ¬a ≤ B} = Set.Ioi B := by ext a; simp
  rw [hset]

private lemma cdf_eq_one_of_measure_Ioi_eq_zero {ν : Measure ℝ} [IsProbabilityMeasure ν] {x : ℝ}
    (hx : ν (Set.Ioi x) = 0) : cdf ν x = 1 := by
  have hr : ν.real (Set.Ioi x) = 0 := by simp [measureReal_def, hx]
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf] at hr
  linarith

private lemma measure_Ioi_eq_zero_of_cdf_eq_one {ν : Measure ℝ} [IsProbabilityMeasure ν] {x : ℝ}
    (hx : cdf ν x = 1) : ν (Set.Ioi x) = 0 :=
  (measureReal_eq_zero_iff (h := measure_ne_top ν _)).mp <| by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf, hx, sub_self]

/-! ### 1. High-Service Light-Tailed Demand Condition -/

section HighServiceLightTailed

/-- A demand measure `ν` on `ℝ` is *high-service light-tailed* if it is carried on `[0, ∞)`
(`ν (Iio 0) = 0`), has finite strictly positive expectation, and either is almost surely bounded
above or has an infinite right endpoint (`∀ d, cdf ν d < 1`) with sublinear mean residual life
`meanResidualLife ν d / d → 0` as `d → +∞`. -/
def IsHighServiceLightTailed (ν : Measure ℝ) : Prop :=
  ν (Set.Iio 0) = 0 ∧ Integrable id ν ∧ (0 < ∫ x, x ∂ν) ∧
    ((∃ B : ℝ, ∀ᵐ x ∂ν, x ≤ B) ∨
      ((∀ d : ℝ, cdf ν d < 1) ∧
        Tendsto (fun d : ℝ ↦ meanResidualLife ν d / d) atTop (𝓝 0)))

/-- Equivalence unfolding `PaperLib.ProbabilityTheory.IsHighServiceLightTailed`. -/
@[grind =]
theorem isHighServiceLightTailed_iff {ν : Measure ℝ} :
    IsHighServiceLightTailed ν ↔
      ν (Set.Iio 0) = 0 ∧ Integrable id ν ∧ (0 < ∫ x, x ∂ν) ∧
        ((∃ B : ℝ, ∀ᵐ x ∂ν, x ≤ B) ∨
          ((∀ d : ℝ, cdf ν d < 1) ∧
            Tendsto (fun d : ℝ ↦ meanResidualLife ν d / d) atTop (𝓝 0))) :=
  Iff.rfl

/-- Constructor for `IsHighServiceLightTailed` from an almost-sure upper bound `∀ᵐ x ∂ν, x ≤ B`.
-/
theorem isHighServiceLightTailed_of_bounded {ν : Measure ℝ} (h0 : ν (Set.Iio 0) = 0)
    (hint : Integrable id ν) (hpos : 0 < ∫ x, x ∂ν) {B : ℝ} (hB : ∀ᵐ x ∂ν, x ≤ B) :
    IsHighServiceLightTailed ν :=
  ⟨h0, hint, hpos, Or.inl ⟨B, hB⟩⟩

/-- Constructor for `IsHighServiceLightTailed` from `∀ d, cdf ν d < 1` and sublinear mean
residual life `meanResidualLife ν d / d → 0`. -/
theorem isHighServiceLightTailed_of_tendsto_mrl_div {ν : Measure ℝ} (h0 : ν (Set.Iio 0) = 0)
    (hint : Integrable id ν) (hpos : 0 < ∫ x, x ∂ν) (hcdf : ∀ d : ℝ, cdf ν d < 1)
    (htend : Tendsto (fun d : ℝ ↦ meanResidualLife ν d / d) atTop (𝓝 0)) :
    IsHighServiceLightTailed ν :=
  ⟨h0, hint, hpos, Or.inr ⟨hcdf, htend⟩⟩

/-- Every integrable new-better-than-used (`IsNBU`) probability law on `[0, ∞)` with strictly
positive expectation satisfies `IsHighServiceLightTailed`. -/
theorem isHighServiceLightTailed_of_isNBU {ν : Measure ℝ} [IsProbabilityMeasure ν] [IsNBU ν]
    (h0 : ν (Set.Iio 0) = 0) (hint : Integrable id ν) (hpos : 0 < ∫ x, x ∂ν) :
    IsHighServiceLightTailed ν := by
  by_cases hcdf : ∀ d : ℝ, cdf ν d < 1
  · refine isHighServiceLightTailed_of_tendsto_mrl_div h0 hint hpos hcdf ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := ∫ x, x ∂ν)).div_atTop tendsto_id) ?_ ?_
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with d hd
      exact div_nonneg (meanResidualLife_nonneg ν d) hd.le
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with d hd
      exact div_le_div_of_nonneg_right (meanResidualLife_le_integral_of_isNBU h0 hint hd.le) hd.le
  · push Not at hcdf
    obtain ⟨B, hB⟩ := hcdf
    have hae : ∀ᵐ x ∂ν, x ≤ B := ae_le_iff_measure_Ioi_eq_zero.mpr
      (measure_Ioi_eq_zero_of_cdf_eq_one (le_antisymm (cdf_le_one ν B) hB))
    exact isHighServiceLightTailed_of_bounded h0 hint hpos hae

end HighServiceLightTailed

/-! ### 2. Discrete Ratio-Test Sufficient Criterion -/

section DiscreteRatioTest

private lemma measureReal_singleton_add_le_pow {ρ : Measure ℕ} {k₀ : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (hRatio : ∀ k ≥ k₀, 0 < ρ.real {k} ∧ ρ.real {k + 1} ≤ r * ρ.real {k})
    {n : ℕ} (hn : k₀ ≤ n) (m : ℕ) : ρ.real {n + m} ≤ r ^ m * ρ.real {n} := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, pow_succ', mul_assoc]
    exact (hRatio (n + m) (hn.trans (Nat.le_add_right n m))).2.trans
      (mul_le_mul_of_nonneg_left ih hr0)

private lemma summable_nat_add_one_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : ℕ ↦ ((m : ℝ) + 1) * r ^ m) := by
  have h1 : Summable (fun m : ℕ ↦ (m : ℝ) * r ^ m) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hr0])
  exact (h1.add (summable_geometric_of_lt_one hr0 hr1)).congr fun m ↦ by ring

/-- Under a positive tail mass condition `∀ k ≥ k₀, 0 < ρ.real {k}`, the real cast
`ρ.map (Nat.cast : ℕ → ℝ)` has `cdf` strictly below `1` everywhere. -/
theorem cdf_map_natCast_lt_one_of_discrete_ratio {ρ : Measure ℕ} [IsProbabilityMeasure ρ]
    {k₀ : ℕ} (hpos : ∀ k ≥ k₀, 0 < ρ.real {k}) (d : ℝ) :
    cdf (ρ.map (Nat.cast : ℕ → ℝ)) d < 1 := by
  obtain ⟨m, hm⟩ := exists_nat_gt d
  let k := max k₀ m
  have hpos_k : 0 < ρ.real {k} := hpos k (le_max_left _ _)
  have hle : ρ.real {k} ≤ (ρ.map (Nat.cast : ℕ → ℝ)).real (Set.Ioi d) := by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ioi]
    refine measureReal_mono fun j hj ↦ ?_
    rw [mem_singleton_iff.mp hj]
    exact hm.trans_le (Nat.cast_le.mpr (le_max_right _ _))
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf] at hle
  linarith

private lemma integrable_natCast_of_discrete_ratio {ρ : Measure ℕ} [IsProbabilityMeasure ρ]
    {k₀ : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hRatio : ∀ k ≥ k₀, 0 < ρ.real {k} ∧ ρ.real {k + 1} ≤ r * ρ.real {k}) :
    Integrable (Nat.cast : ℕ → ℝ) ρ := by
  have hmaj : Summable (fun m : ℕ ↦ (((k₀ + m : ℕ) : ℝ) * r ^ m) * ρ.real {k₀}) := by
    have h1 := (summable_geometric_of_lt_one hr0 hr1).mul_left (k₀ : ℝ)
    have h2 : Summable (fun m : ℕ ↦ (m : ℝ) * r ^ m) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hr0])
    exact ((h1.add h2).congr (fun m ↦ by push_cast; ring)).mul_right (ρ.real {k₀})
  have hsum_tail : Summable (fun m : ℕ ↦ ((k₀ + m : ℕ) : ℝ) * ρ.real {k₀ + m}) :=
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
      (fun m ↦ (mul_le_mul_of_nonneg_left (measureReal_singleton_add_le_pow hr0 hRatio le_rfl m)
        (Nat.cast_nonneg _)).trans_eq (by ring)) hmaj
  have hsum : Summable (fun k : ℕ ↦ (k : ℝ) * ρ.real {k}) :=
    (summable_nat_add_iff k₀).mp (by simpa only [add_comm _ k₀] using hsum_tail)
  rw [← Measure.sum_smul_dirac ρ]
  refine integrable_sum_measure
    (fun k ↦ (integrable_dirac (by simp)).smul_measure (measure_ne_top ρ _)) ?_
  refine hsum.congr fun k ↦ ?_
  simp only [integral_smul_measure, integral_dirac, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k), smul_eq_mul, measureReal_def]
  ring

/-- A probability law `ρ` on `ℕ` satisfying a geometric tail ratio bound `ρ.real {k + 1} ≤ r *
ρ.real {k}` (`0 ≤ r < 1`) for `k ≥ k₀` induces an integrable identity on `ρ.map (Nat.cast : ℕ → ℝ)`.
-/
theorem integrable_id_map_natCast_of_discrete_ratio {ρ : Measure ℕ} [IsProbabilityMeasure ρ]
    {k₀ : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hRatio : ∀ k ≥ k₀, 0 < ρ.real {k} ∧ ρ.real {k + 1} ≤ r * ρ.real {k}) :
    Integrable id (ρ.map (Nat.cast : ℕ → ℝ)) :=
  (integrable_map_measure aestronglyMeasurable_id (by fun_prop)).mpr
    (integrable_natCast_of_discrete_ratio hr0 hr1 hRatio)

/-- Under the discrete ratio-test hypotheses (`0 < ρ.real {k}` and `ρ.real {k + 1} ≤ r *
ρ.real {k}` for `k ≥ k₀`, `0 ≤ r < 1`), the mean of `ρ.map (Nat.cast : ℕ → ℝ)` is strictly
positive. -/
theorem integral_id_map_natCast_pos_of_discrete_ratio {ρ : Measure ℕ} [IsProbabilityMeasure ρ]
    {k₀ : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hRatio : ∀ k ≥ k₀, 0 < ρ.real {k} ∧ ρ.real {k + 1} ≤ r * ρ.real {k}) :
    0 < ∫ x, x ∂(ρ.map (Nat.cast : ℕ → ℝ)) := by
  have hint_nat := integrable_natCast_of_discrete_ratio hr0 hr1 hRatio
  let k₁ := max k₀ 1
  have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast (le_max_right k₀ 1 : 1 ≤ k₁)
  have hpos_k₁ : 0 < ρ.real {k₁} := (hRatio k₁ (le_max_left _ _)).1
  have h1 : (k₁ : ℝ) * ρ.real {k₁} = ∫ k in ({k₁} : Set ℕ), (k : ℝ) ∂ρ := by
    rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul,
      measureReal_def, mul_comm]
  have h2 := setIntegral_le_integral hint_nat (ae_of_all _ fun k ↦ Nat.cast_nonneg k)
    (s := ({k₁} : Set ℕ))
  have hmap : ∫ x, x ∂(ρ.map (Nat.cast : ℕ → ℝ)) = ∫ k, (k : ℝ) ∂ρ :=
    integral_map (by fun_prop) aestronglyMeasurable_id
  linarith [mul_pos hk₁_pos hpos_k₁]

/-- Under the discrete ratio-test criterion with ratio `0 ≤ r < 1` from `k₀`, the mean residual
life of `ρ.map (Nat.cast : ℕ → ℝ)` is uniformly bounded above by `∑' m : ℕ, (m + 1) * r ^ m` for
every threshold `d ≥ k₀`. -/
theorem meanResidualLife_map_natCast_le_of_discrete_ratio {ρ : Measure ℕ} [IsProbabilityMeasure ρ]
    {k₀ : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hRatio : ∀ k ≥ k₀, 0 < ρ.real {k} ∧ ρ.real {k + 1} ≤ r * ρ.real {k})
    {d : ℝ} (hd : (k₀ : ℝ) ≤ d) :
    meanResidualLife (ρ.map (Nat.cast : ℕ → ℝ)) d ≤ ∑' m : ℕ, ((m : ℝ) + 1) * r ^ m := by
  have hint_nat := integrable_natCast_of_discrete_ratio hr0 hr1 hRatio
  have hint : Integrable id (ρ.map (Nat.cast : ℕ → ℝ)) :=
    (integrable_map_measure aestronglyMeasurable_id (by fun_prop)).mpr hint_nat
  have hsum_maj := summable_nat_add_one_mul_pow hr0 hr1
  let N : ℕ := ⌊d⌋₊ + 1
  have hd0 : 0 ≤ d := (Nat.cast_nonneg k₀).trans hd
  have hN_ge_k0 : k₀ ≤ N := (Nat.le_floor hd).trans (Nat.le_succ _)
  have hN_sub_le : (N : ℝ) - d ≤ 1 := by
    have hfl : (⌊d⌋₊ : ℝ) ≤ d := Nat.floor_le hd0
    push_cast [N]; linarith
  have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' Set.Ioi d = Set.Ici N := by
    ext k; simp only [mem_preimage, mem_Ioi, mem_Ici, N]
    exact ⟨fun h ↦ Nat.succ_le_of_lt ((Nat.floor_lt hd0).mpr h),
      fun h ↦ Nat.lt_of_floor_lt (Nat.lt_of_succ_le h)⟩
  have hden : ρ.real {N} ≤ (ρ.map (Nat.cast : ℕ → ℝ)).real (Set.Ioi d) := by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ioi, hpre]
    exact measureReal_mono (singleton_subset_iff.mpr (mem_Ici.mpr le_rfl))
  have hpos_N : 0 < ρ.real {N} := (hRatio N hN_ge_k0).1
  have hterm : ∀ m : ℕ,
      (Set.Ici N).indicator (fun k : ℕ ↦ (k : ℝ) - d) (m + N) * ρ.real {m + N} ≤
        ((m : ℝ) + 1) * r ^ m * ρ.real {N} := fun m ↦ by
    rw [indicator_of_mem (mem_Ici.mpr (Nat.le_add_left N m)), add_comm m N]
    calc ((↑(N + m) - d) * ρ.real {N + m})
        ≤ ((m : ℝ) + 1) * (r ^ m * ρ.real {N}) :=
          mul_le_mul (by push_cast; linarith)
            (measureReal_singleton_add_le_pow hr0 hRatio hN_ge_k0 m)
            measureReal_nonneg (by positivity)
      _ = ((m : ℝ) + 1) * r ^ m * ρ.real {N} := by ring
  have hsum_tail_bound : Summable (fun m : ℕ ↦
      (Set.Ici N).indicator (fun k : ℕ ↦ (k : ℝ) - d) (m + N) * ρ.real {m + N}) :=
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (indicator_nonneg (fun _ hk ↦
      sub_nonneg.mpr (Nat.lt_of_floor_lt (Nat.lt_of_succ_le hk)).le) _) measureReal_nonneg)
      hterm (hsum_maj.mul_right (ρ.real {N}))
  have hsumm : Summable (fun k : ℕ ↦
      (Set.Ici N).indicator (fun k : ℕ ↦ (k : ℝ) - d) k * ρ.real {k}) :=
    (summable_nat_add_iff N).mp hsum_tail_bound
  have hnum_le : (∫ x in Set.Ioi d, (x - d) ∂(ρ.map (Nat.cast : ℕ → ℝ))) ≤
      (∑' m : ℕ, ((m : ℝ) + 1) * r ^ m) * ρ.real {N} := by
    have hmap : (∫ x in Set.Ioi d, (x - d) ∂(ρ.map (Nat.cast : ℕ → ℝ))) =
        ∫ k in Set.Ici N, ((k : ℝ) - d) ∂ρ := by
      rw [setIntegral_map measurableSet_Ioi (by fun_prop) (by fun_prop), hpre]
    have hint_ind : Integrable
        (fun k : ℕ ↦ (Set.Ici N).indicator (fun k : ℕ ↦ (k : ℝ) - d) k) ρ :=
      (integrable_indicator_iff measurableSet_Ici).mpr
        (hint_nat.sub (integrable_const d)).integrableOn
    have hsum_ind : (∫ k in Set.Ici N, ((k : ℝ) - d) ∂ρ) =
        ∑' k : ℕ, (Set.Ici N).indicator (fun k : ℕ ↦ (k : ℝ) - d) k * ρ.real {k} := by
      rw [← integral_indicator measurableSet_Ici]
      conv_lhs => rw [← Measure.sum_smul_dirac ρ]
      rw [integral_sum_measure (by rwa [Measure.sum_smul_dirac])]
      refine tsum_congr fun k ↦ ?_
      rw [integral_smul_measure, integral_dirac, smul_eq_mul, mul_comm, measureReal_def]
    have hzero : ∑ i ∈ Finset.range N,
        (Set.Ici N).indicator (fun k : ℕ ↦ (k : ℝ) - d) i * ρ.real {i} = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [indicator_of_notMem (by simp [Finset.mem_range.mp hi]), zero_mul]
    have hsplit := hsumm.sum_add_tsum_nat_add N
    rw [hmap, hsum_ind, ← hsplit, hzero, zero_add, ← tsum_mul_right]
    exact hsum_tail_bound.tsum_mono (hsum_maj.mul_right (ρ.real {N})) hterm
  rw [meanResidualLife_eq_div_measureReal_Ioi hint d]
  exact (div_le_div_of_nonneg_right hnum_le (hpos_N.le.trans hden)).trans
    ((div_le_div_of_nonneg_left (mul_nonneg (tsum_nonneg fun m ↦ by positivity) hpos_N.le)
      hpos_N hden).trans_eq (mul_div_cancel_right₀ _ hpos_N.ne'))

/-- Under the discrete ratio-test criterion, `meanResidualLife (ρ.map (Nat.cast : ℕ → ℝ)) d / d`
tends to `0` as `d → +∞`. -/
theorem tendsto_meanResidualLife_div_zero_of_discrete_ratio {ρ : Measure ℕ} [IsProbabilityMeasure ρ]
    {k₀ : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hRatio : ∀ k ≥ k₀, 0 < ρ.real {k} ∧ ρ.real {k + 1} ≤ r * ρ.real {k}) :
    Tendsto (fun d : ℝ ↦ meanResidualLife (ρ.map (Nat.cast : ℕ → ℝ)) d / d) atTop (𝓝 0) := by
  let C : ℝ := ∑' m : ℕ, ((m : ℝ) + 1) * r ^ m
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := C)).div_atTop tendsto_id) ?_ ?_
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with d hd
    exact div_nonneg (meanResidualLife_nonneg _ d) hd.le
  · filter_upwards [Ici_mem_atTop (max (k₀ : ℝ) 1)] with d hd
    exact div_le_div_of_nonneg_right
      (meanResidualLife_map_natCast_le_of_discrete_ratio hr0 hr1 hRatio
        ((le_max_left _ _).trans hd))
      (zero_le_one.trans ((le_max_right _ _).trans hd))

/-- Discrete ratio-test sufficient criterion for `IsHighServiceLightTailed`: any probability
measure `ρ` on `ℕ` satisfying `0 < ρ.real {k}` and `ρ.real {k + 1} ≤ r * ρ.real {k}` (`0 ≤ r < 1`)
for all `k ≥ k₀` pushes forward along `Nat.cast` to a high-service light-tailed demand law. -/
theorem isHighServiceLightTailed_of_discrete_ratio {ρ : Measure ℕ} [IsProbabilityMeasure ρ]
    {k₀ : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hRatio : ∀ k ≥ k₀, 0 < ρ.real {k} ∧ ρ.real {k + 1} ≤ r * ρ.real {k}) :
    IsHighServiceLightTailed (ρ.map (Nat.cast : ℕ → ℝ)) := by
  have h0 : (ρ.map (Nat.cast : ℕ → ℝ)) (Set.Iio 0) = 0 := by
    rw [Measure.map_apply (by fun_prop) measurableSet_Iio]
    have hemp : (Nat.cast : ℕ → ℝ) ⁻¹' Set.Iio 0 = ∅ :=
      eq_empty_of_forall_notMem fun k hk ↦ (Nat.cast_nonneg k).not_gt (mem_Iio.mp hk)
    rw [hemp, measure_empty]
  exact isHighServiceLightTailed_of_tendsto_mrl_div h0
    (integrable_id_map_natCast_of_discrete_ratio hr0 hr1 hRatio)
    (integral_id_map_natCast_pos_of_discrete_ratio hr0 hr1 hRatio)
    (cdf_map_natCast_lt_one_of_discrete_ratio fun k hk ↦ (hRatio k hk).1)
    (tendsto_meanResidualLife_div_zero_of_discrete_ratio hr0 hr1 hRatio)

end DiscreteRatioTest

/-! ### 3. High-Service Newsvendor Optimal Cost Asymptotics -/

section HighServiceAsymptotics

private lemma mul_sub_integral_le_newsvendorCost {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hint : Integrable id ν) {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (S : ℝ) :
    h * (S - ∫ x, x ∂ν) ≤ newsvendorCost ν p h S := by
  rw [newsvendorCost_apply]
  have hint_id : Integrable (fun x : ℝ ↦ x) ν := hint
  have heq : h * (S - ∫ x, x ∂ν) = ∫ x, h * (S - x) ∂ν := by
    rw [integral_const_mul, integral_sub (integrable_const S) hint_id, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
  rw [heq]
  refine integral_mono (((integrable_const S).sub hint_id).const_mul h)
    (integrable_newsvendorIntegrand hint p h S) fun x ↦
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hh).trans
        (le_add_of_nonneg_right (mul_nonneg hp (le_max_right _ _)))

private lemma eventually_lt_newsvendorOptLevel {ν : Measure ℝ} {h s : ℝ}
    (hh : 0 < h) (hs : cdf ν s < 1) :
    ∀ᶠ p : ℝ in atTop, s < newsvendorOptLevel ν p h := by
  have h1s : 0 < 1 - cdf ν s := sub_pos.mpr hs
  filter_upwards [Ici_mem_atTop (max 1 (h * cdf ν s / (1 - cdf ν s) + 1))] with p hp
  have hp_pos : 0 < p := zero_lt_one.trans_le ((le_max_left _ _).trans hp)
  have hph : 0 < p + h := add_pos hp_pos hh
  have hp_gt : h * cdf ν s / (1 - cdf ν s) < p := by
    have := (le_max_right 1 (h * cdf ν s / (1 - cdf ν s) + 1)).trans hp
    linarith
  have hmul : h * cdf ν s < p * (1 - cdf ν s) := (div_lt_iff₀ h1s).mp hp_gt
  rw [newsvendorOptLevel_def]
  exact (Measure.lt_quantile_iff ν (div_pos hp_pos hph)
    ((div_lt_one hph).mpr (lt_add_of_pos_right p hh))).mpr ((lt_div_iff₀ hph).mpr (by linarith))

private lemma mul_measureReal_Ioi_newsvendorOptLevel_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {p h : ℝ} (hp : 0 < p) (hh : 0 < h) :
    p * ν.real (Set.Ioi (newsvendorOptLevel ν p h)) ≤ h := by
  have hph : 0 < p + h := add_pos hp hh
  have hq1 : p / (p + h) < 1 := (div_lt_one hph).mpr (lt_add_of_pos_right p hh)
  have hle := Measure.le_cdf_quantile ν hq1
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf, newsvendorOptLevel_def]
  have h1 : 1 - cdf ν (ν.quantile (p / (p + h))) ≤ h / (p + h) := by
    have hsub : 1 - p / (p + h) = h / (p + h) := by field_simp [hph.ne']; ring
    linarith
  calc p * (1 - cdf ν (ν.quantile (p / (p + h))))
      ≤ p * (h / (p + h)) := mul_le_mul_of_nonneg_left h1 hp.le
    _ = h * (p / (p + h)) := by ring
    _ ≤ h * 1 := mul_le_mul_of_nonneg_left hq1.le hh.le
    _ = h := mul_one h

private lemma integral_max_sub_eq_mul_meanResidualLife {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hint : Integrable id ν) (u : ℝ) :
    ∫ x, max (x - u) 0 ∂ν = ν.real (Set.Ioi u) * meanResidualLife ν u := by
  rcases (survivalFun_nonneg ν u).eq_or_lt with h0 | hpos
  · have hc : cdf ν u = 1 := by
      have : survivalFun ν u = 1 - cdf ν u := survivalFun_def ν u
      linarith
    have hIoi := measure_Ioi_eq_zero_of_cdf_eq_one hc
    have hreal0 : ν.real (Set.Ioi u) = 0 := by simp [measureReal_def, hIoi]
    have hzero : ∫ x, max (x - u) 0 ∂ν = 0 := integral_eq_zero_of_ae
      ((ae_le_iff_measure_Ioi_eq_zero.mpr hIoi).mono fun _ hx ↦ max_eq_right (sub_nonpos.mpr hx))
    rw [hzero, hreal0, zero_mul]
  · have hsplit : ∫ x, max (x - u) 0 ∂ν = ∫ x in Set.Ioi u, (x - u) ∂ν := by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ Set.Ioi u
      · simp [hx, max_eq_left (sub_nonneg.mpr (mem_Ioi.mp hx).le)]
      · simp [hx, max_eq_right (sub_nonpos.mpr (not_lt.mp hx))]
    rw [hsplit, ← integral_survivalFun_Ioi_eq_setIntegral_sub hint u,
      ← survivalFun_eq_measureReal_Ioi]
    exact (survivalFun_mul_meanResidualLife_eq hpos).symm

/-- For any non-Dirac, integrable probability demand law `ν` that is almost surely bounded above,
the essential supremum `M := sInf {x : ℝ | ν (Set.Ioi x) = 0}` strictly exceeds `∫ x, x ∂ν`, and
`newsvendorOptCost ν p h` converges to `h * (M - ∫ x, x ∂ν) > 0` as `p → +∞`. -/
theorem tendsto_newsvendorOptCost_of_bounded {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hint : Integrable id ν) (hnd : ∀ c : ℝ, ν ≠ Measure.dirac c) {h : ℝ} (hh : 0 < h)
    {B : ℝ} (hB : ∀ᵐ x ∂ν, x ≤ B) :
    let M : ℝ := sInf {x : ℝ | ν (Set.Ioi x) = 0}
    Tendsto (fun p : ℝ ↦ newsvendorOptCost ν p h) atTop (𝓝 (h * (M - ∫ x, x ∂ν))) ∧
      0 < h * (M - ∫ x, x ∂ν) := by
  intro M
  let E : Set ℝ := {x : ℝ | ν (Set.Ioi x) = 0}
  have hE_ne : E.Nonempty := ⟨B, ae_le_iff_measure_Ioi_eq_zero.mp hB⟩
  have hE_bdd : BddBelow E := by
    obtain ⟨a, ha⟩ := eventually_atBot.mp ((tendsto_cdf_atBot ν).eventually (eventually_lt_nhds
      zero_lt_one))
    refine ⟨a, fun x hx ↦ not_lt.mp fun hxa ↦ (ha a le_rfl).ne ?_⟩
    exact cdf_eq_one_of_measure_Ioi_eq_zero (measure_mono_null (Ioi_subset_Ioi hxa.le) hx)
  have hcdf_M : cdf ν M = 1 := by
    rw [← StieltjesFunction.iInf_Ioi_eq (cdf ν) M]
    have hconst : ∀ r : Ioi M, cdf ν r = 1 := fun ⟨r, hr⟩ ↦ by
      obtain ⟨x, hxE, hxr⟩ := exists_lt_of_csInf_lt hE_ne hr
      exact cdf_eq_one_of_measure_Ioi_eq_zero (measure_mono_null (Ioi_subset_Ioi hxr.le) hxE)
    simp [hconst]
  have hIoi_M := measure_Ioi_eq_zero_of_cdf_eq_one hcdf_M
  have hae_le_M : ∀ᵐ x ∂ν, x ≤ M := ae_le_iff_measure_Ioi_eq_zero.mpr hIoi_M
  have hmean_lt_M : ∫ x, x ∂ν < M := by
    have hint_id : Integrable (fun x : ℝ ↦ x) ν := hint
    have hle : ∫ x, x ∂ν ≤ M := by
      simpa [integral_const, probReal_univ] using integral_mono_ae hint_id (integrable_const M)
        hae_le_M
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hzero : ∫ x, (M - x) ∂ν = 0 := by
      rw [integral_sub (integrable_const M) hint_id, integral_const, probReal_univ, smul_eq_mul,
        one_mul, heq, sub_self]
    have hae_eq : ∀ᵐ x ∂ν, x = M := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
        (hae_le_M.mono fun _ hx ↦ sub_nonneg.mpr hx) ((integrable_const M).sub hint_id)).mp
        hzero] with x hx
      simp only [Pi.zero_apply] at hx; linarith
    refine hnd M ((survivalFun_eq_iff ν (Measure.dirac M)).mp fun t ↦ ?_)
    rw [survivalFun_dirac, survivalFun_eq_measureReal_Ioi, measureReal_def]
    by_cases ht : t < M
    · have hfull : ν (Set.Ioi t) = ν univ :=
        (ae_mem_iff_measure_eq measurableSet_Ioi.nullMeasurableSet).mp
          (hae_eq.mono fun x hx ↦ by simpa [hx] using ht)
      rw [ite_eq_left ht, hfull, measure_univ, ENNReal.toReal_one]
    · have hnull : ν (Set.Ioi t) = 0 := measure_eq_zero_iff_ae_notMem.mpr
        (hae_eq.mono fun x hx hxt ↦ ht (hx ▸ mem_Ioi.mp hxt))
      rw [ite_eq_right ht, hnull, ENNReal.toReal_zero]
  have hpos_L : 0 < h * (M - ∫ x, x ∂ν) := mul_pos hh (sub_pos.mpr hmean_lt_M)
  have hcdf_lt : ∀ s < M, cdf ν s < 1 := fun s hs ↦ by
    have hreal : 0 < ν.real (Set.Ioi s) :=
      ENNReal.toReal_pos (fun h0 ↦ notMem_of_lt_csInf hs hE_bdd h0) (measure_ne_top ν _)
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf] at hreal; linarith
  have hupper : ∀ p : ℝ, 0 < p → newsvendorOptCost ν p h ≤ h * (M - ∫ x, x ∂ν) := fun p hp ↦ by
    refine (newsvendorOptCost_le hint hp hh M).trans_eq ?_
    rw [newsvendorCost_apply]
    have hint_id : Integrable (fun x : ℝ ↦ x) ν := hint
    calc ∫ x, (h * max (M - x) 0 + p * max (x - M) 0) ∂ν
        = ∫ x, h * (M - x) ∂ν := integral_congr_ae (hae_le_M.mono fun x hx ↦ by
          dsimp only
          rw [max_eq_left (sub_nonneg.mpr hx), max_eq_right (sub_nonpos.mpr hx)]
          ring)
      _ = h * (M - ∫ x, x ∂ν) := by
          rw [integral_const_mul, integral_sub (integrable_const M) hint_id, integral_const,
            probReal_univ, smul_eq_mul, one_mul]
  refine ⟨tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩, hpos_L⟩
  · obtain ⟨s, hsa, hsM⟩ := exists_between (show a / h + ∫ x, x ∂ν < M by
      have : a / h < M - ∫ x, x ∂ν := (div_lt_iff₀' hh).mpr ha; linarith)
    have has : a < h * (s - ∫ x, x ∂ν) := (div_lt_iff₀' hh).mp (by linarith)
    filter_upwards [Ioi_mem_atTop (0 : ℝ),
      eventually_lt_newsvendorOptLevel hh (hcdf_lt s hsM)] with p hp hsp
    have hlow := mul_lt_mul_of_pos_left (sub_lt_sub_right hsp (∫ x, x ∂ν)) hh
    rw [newsvendorOptCost_def]
    exact (has.trans hlow).trans_le (mul_sub_integral_le_newsvendorCost hint hp.le hh.le _)
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with p hp
    exact (hupper p hp).trans_lt hb

/-- High-service newsvendor optimal cost ratio theorem (fixed multiplier `1 ≤ c`): for any
non-Dirac, high-service light-tailed probability demand law `ν` and holding cost `h > 0`,
`newsvendorOptCost ν (c * p) h / newsvendorOptCost ν p h → 1` as `p → +∞`. -/
theorem tendsto_newsvendorOptCost_mul_div_self {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : IsHighServiceLightTailed ν) (hnd : ∀ c : ℝ, ν ≠ Measure.dirac c)
    {h : ℝ} (hh : 0 < h) {c : ℝ} (hc : 1 ≤ c) :
    Tendsto (fun p : ℝ ↦ newsvendorOptCost ν (c * p) h / newsvendorOptCost ν p h)
      atTop (𝓝 1) := by
  obtain ⟨_, hint, hmean_pos, htail⟩ := hν
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  rcases htail with ⟨B, hB⟩ | ⟨hcdf_lt, hmrl_tend⟩
  · obtain ⟨htend, hpos_L⟩ := tendsto_newsvendorOptCost_of_bounded hint hnd hh hB
    have hdiv := (htend.comp (tendsto_id.const_mul_atTop hc_pos)).div htend hpos_L.ne'
    rw [div_self hpos_L.ne'] at hdiv
    exact hdiv
  · let S : ℝ → ℝ := fun p ↦ newsvendorOptLevel ν p h
    have hS_tend : Tendsto S atTop atTop := tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨P, hP⟩ := eventually_atTop.mp (eventually_lt_newsvendorOptLevel hh (hcdf_lt B))
      exact ⟨P, fun p hp ↦ (hP p hp).le⟩
    have hratio_tend : Tendsto (fun p : ℝ ↦ 1 + 2 * (c - 1) * (meanResidualLife ν (S p) / S p))
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((hmrl_tend.comp hS_tend).const_mul (2 * (c - 1)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hratio_tend ?_ ?_
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with p hp
      exact (one_le_div (newsvendorOptCost_pos_of_not_dirac hint hp hh hnd)).mpr
        (newsvendorOptCost_mono_left hint hp (le_mul_of_one_le_left hp.le hc) hh)
    · filter_upwards [Ioi_mem_atTop (0 : ℝ),
        hS_tend.eventually (Ici_mem_atTop (2 * ∫ x, x ∂ν))] with p hp hSp
      have hS_pos : 0 < S p := (mul_pos two_pos hmean_pos).trans_le hSp
      have hden_pos : 0 < (h / 2) * S p := mul_pos (half_pos hh) hS_pos
      have hlow_S : (h / 2) * S p ≤ newsvendorOptCost ν p h := by
        rw [newsvendorOptCost_def]
        exact (show (h / 2) * S p ≤ h * (S p - ∫ x, x ∂ν) by nlinarith).trans
          (mul_sub_integral_le_newsvendorCost hint hp.le hh.le (S p))
      have hopt_pos : 0 < newsvendorOptCost ν p h := hden_pos.trans_le hlow_S
      have hsplit : newsvendorCost ν (c * p) h (S p) =
          newsvendorOptCost ν p h + (c - 1) * p * ∫ x, max (x - S p) 0 ∂ν := by
        rw [newsvendorOptCost_def, newsvendorCost_apply, newsvendorCost_apply]
        have hint_max : Integrable (fun x : ℝ ↦ max (x - S p) 0) ν :=
          (hint.sub (integrable_const (S p))).sup (integrable_zero _ _ _)
        have hpt : (fun x : ℝ ↦ h * max (S p - x) 0 + (c * p) * max (x - S p) 0) =
            fun x ↦ (h * max (S p - x) 0 + p * max (x - S p) 0) +
              ((c - 1) * p) * max (x - S p) 0 := by ext x; ring
        rw [hpt, integral_add (integrable_newsvendorIntegrand hint p h (S p))
          (hint_max.const_mul ((c - 1) * p)), integral_const_mul, mul_assoc]
      have hcp_le : newsvendorOptCost ν (c * p) h ≤
          newsvendorOptCost ν p h + (c - 1) * h * meanResidualLife ν (S p) := by
        calc newsvendorOptCost ν (c * p) h
            ≤ newsvendorCost ν (c * p) h (S p) :=
              newsvendorOptCost_le hint (mul_pos hc_pos hp) hh (S p)
          _ = newsvendorOptCost ν p h +
                (c - 1) * (p * ν.real (Set.Ioi (S p))) * meanResidualLife ν (S p) := by
              rw [hsplit, integral_max_sub_eq_mul_meanResidualLife hint (S p)]; ring
          _ ≤ newsvendorOptCost ν p h + (c - 1) * h * meanResidualLife ν (S p) :=
              add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (mul_measureReal_Ioi_newsvendorOptLevel_le (ν := ν) hp hh) (sub_nonneg.mpr hc))
                (meanResidualLife_nonneg ν (S p))) _
      have hdiv_le : newsvendorOptCost ν (c * p) h / newsvendorOptCost ν p h ≤
          1 + ((c - 1) * h * meanResidualLife ν (S p)) / newsvendorOptCost ν p h := by
        rw [div_le_iff₀ hopt_pos, add_mul, one_mul, div_mul_cancel₀ _ hopt_pos.ne']
        exact hcp_le
      have hrem_le : ((c - 1) * h * meanResidualLife ν (S p)) / newsvendorOptCost ν p h ≤
          2 * (c - 1) * (meanResidualLife ν (S p) / S p) := by
        refine (div_le_div_of_nonneg_left
          (mul_nonneg (mul_nonneg (sub_nonneg.mpr hc) hh.le) (meanResidualLife_nonneg ν (S p)))
          hden_pos hlow_S).trans_eq ?_
        field_simp [hh.ne', hS_pos.ne']
      linarith

/-- High-service newsvendor optimal cost ratio theorem (arbitrary positive real scalings): for any
non-Dirac, high-service light-tailed probability demand law `ν` and `h, a, b > 0`,
`newsvendorOptCost ν (a * n) h / newsvendorOptCost ν (b * n) h → 1` as `n → +∞`. -/
theorem tendsto_newsvendorOptCost_div_of_scaled {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : IsHighServiceLightTailed ν) (hnd : ∀ c : ℝ, ν ≠ Measure.dirac c)
    {h : ℝ} (hh : 0 < h) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n : ℝ ↦ newsvendorOptCost ν (a * n) h / newsvendorOptCost ν (b * n) h)
      atTop (𝓝 1) := by
  have hint : Integrable id ν := (isHighServiceLightTailed_iff.mp hν).2.1
  let m : ℝ := min a b
  let M : ℝ := max a b
  have hm : 0 < m := lt_min ha hb
  have hcomp : Tendsto (fun n : ℝ ↦ newsvendorOptCost ν (M * n) h / newsvendorOptCost ν (m * n) h)
      atTop (𝓝 1) := by
    refine ((tendsto_newsvendorOptCost_mul_div_self hν hnd hh
      ((one_le_div hm).mpr min_le_max)).comp (tendsto_id.const_mul_atTop hm)).congr fun n ↦ ?_
    simp only [Function.comp_apply, id_eq]
    rw [show (M / m) * (m * n) = M * n by field_simp [hm.ne']]
  have hinv : Tendsto (fun n : ℝ ↦ newsvendorOptCost ν (m * n) h / newsvendorOptCost ν (M * n) h)
      atTop (𝓝 1) := by simpa [inv_div] using hcomp.inv₀ one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv hcomp ?_ ?_
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with n hn
    have hmn : 0 < m * n := mul_pos hm hn
    have hbn : 0 < b * n := mul_pos hb hn
    exact div_le_div₀ (newsvendorOptCost_nonneg ν (mul_pos ha hn).le hh.le)
      (newsvendorOptCost_mono_left hint hmn (mul_le_mul_of_nonneg_right (min_le_left _ _) hn.le) hh)
      (newsvendorOptCost_pos_of_not_dirac hint hbn hh hnd)
      (newsvendorOptCost_mono_left hint hbn (mul_le_mul_of_nonneg_right (le_max_right _ _) hn.le)
        hh)
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with n hn
    have hmn : 0 < m * n := mul_pos hm hn
    exact div_le_div₀
      (newsvendorOptCost_nonneg ν (mul_pos (lt_of_lt_of_le hm min_le_max) hn).le hh.le)
      (newsvendorOptCost_mono_left hint (mul_pos ha hn)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hn.le) hh)
      (newsvendorOptCost_pos_of_not_dirac hint hmn hh hnd)
      (newsvendorOptCost_mono_left hint hmn (mul_le_mul_of_nonneg_right (min_le_right _ _) hn.le)
        hh)

/-- Natural-number horizon specialization of
`PaperLib.ProbabilityTheory.tendsto_newsvendorOptCost_div_of_scaled`: for `ν` high-service
light-tailed and non-Dirac, and `h, a, b > 0`,
`newsvendorOptCost ν (a * n) h / newsvendorOptCost ν (b * n) h → 1` as `n : ℕ → ∞`. -/
theorem tendsto_newsvendorOptCost_div_of_scaled_nat {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : IsHighServiceLightTailed ν) (hnd : ∀ c : ℝ, ν ≠ Measure.dirac c)
    {h : ℝ} (hh : 0 < h) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n : ℕ ↦ newsvendorOptCost ν (a * n) h / newsvendorOptCost ν (b * n) h)
      atTop (𝓝 1) :=
  (tendsto_newsvendorOptCost_div_of_scaled hν hnd hh ha hb).comp tendsto_natCast_atTop_atTop

end HighServiceAsymptotics

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Every positive-rate exponential law `expMeasure r` (`0 < r`) is high-service light-tailed. -/
theorem isHighServiceLightTailed_expMeasure {r : ℝ} (hr : 0 < r) :
    IsHighServiceLightTailed (expMeasure r) := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let _ : IsNBU (expMeasure r) := isNBU_expMeasure hr
  exact isHighServiceLightTailed_of_isNBU
    (measure_eq_zero_iff_ae_notMem.mpr ((ae_pos_expMeasure r).mono fun _ hx hlt ↦ hx.not_gt hlt))
    ((integrable_pow_expMeasure hr 1).congr (ae_of_all _ fun x ↦ pow_one x))
    (by rw [integral_id_expMeasure hr]; exact inv_pos.mpr hr)

/-- Positive bounded non-Dirac witness: `uniformMeasure 0 1` is a non-Dirac, almost surely
bounded, high-service light-tailed probability law. -/
theorem exists_isHighServiceLightTailed_bounded :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ IsHighServiceLightTailed ν ∧
      (∃ B : ℝ, ∀ᵐ x ∂ν, x ≤ B) ∧ (∀ c : ℝ, ν ≠ Measure.dirac c) := by
  let ν : Measure ℝ := uniformMeasure 0 1
  have hB : ∀ᵐ x ∂ν, x ≤ 1 := ae_mem_Ioc_uniformMeasure.mono fun _ hx ↦ hx.2
  have hnd : ∀ c : ℝ, ν ≠ Measure.dirac c := fun c hc ↦ by
    have h0c : ν {c} = 0 := by
      rw [show ν {c} = (ENNReal.ofReal (1 - 0))⁻¹ * volume ({c} ∩ Set.Ioc 0 1) from
        uniformMeasure_apply, measure_mono_null inter_subset_left (measure_singleton c), mul_zero]
    have h1c := congrArg (fun μ : Measure ℝ ↦ μ {c}) hc
    simp [h0c] at h1c
  exact ⟨ν, inferInstance, isHighServiceLightTailed_of_bounded
    (measure_eq_zero_iff_ae_notMem.mpr
      (ae_mem_Ioc_uniformMeasure.mono fun _ hx hlt ↦ hx.1.not_ge (mem_Iio.mp hlt).le))
    (integrable_uniformMeasure ((continuousOn_id.integrableOn_Icc).mono_set Ioc_subset_Icc_self))
    (by rw [show ∫ x, x ∂ν = (0 + 1) / 2 from integral_id_uniformMeasure zero_lt_one]; norm_num)
    hB, ⟨1, hB⟩, hnd⟩

/-- Positive unbounded discrete ratio-test witness: the shifted geometric law on `ℕ` with success
probability `1 / 2` satisfies `IsHighServiceLightTailed`, has infinite right endpoint, and is not
a Dirac mass. -/
theorem exists_isHighServiceLightTailed_discrete_ratio :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ IsHighServiceLightTailed ν ∧
      (∀ d : ℝ, cdf ν d < 1) ∧ (∀ c : ℝ, ν ≠ Measure.dirac c) := by
  let w : ℕ → ℝ≥0∞ := fun k ↦ (2⁻¹ : ℝ≥0∞) ^ (k + 1)
  let ρ : Measure ℕ := Measure.sum fun k ↦ w k • Measure.dirac k
  have htsum : ∑' k : ℕ, w k = 1 := by
    have hgeom : (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) = 2 := by rw [ENNReal.tsum_geometric]; norm_num
    calc ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1)
        = (2⁻¹ : ℝ≥0∞) * ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := by
          simp_rw [pow_succ', ENNReal.tsum_mul_left]
      _ = (2⁻¹ : ℝ≥0∞) * 2 := by rw [hgeom]
      _ = 1 := ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hprob_ρ : IsProbabilityMeasure ρ := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]; simpa [w] using htsum⟩
  have hsing : ∀ k : ℕ, ρ {k} = w k := fun k ↦ by
    rw [Measure.sum_apply _ (measurableSet_singleton k), tsum_eq_single k]
    · simp
    · intro j hj; simp [Measure.dirac_apply' _ (measurableSet_singleton k), Ne.symm hj]
  have hRatio : ∀ k ≥ 0, 0 < ρ.real {k} ∧ ρ.real {k + 1} ≤ (1 / 2 : ℝ) * ρ.real {k} := fun k _ ↦ by
    have hk_eq : ρ.real {k} = (1 / 2 : ℝ) ^ (k + 1) := by
      rw [measureReal_def, hsing k]; simp [w, ENNReal.toReal_pow]
    have hk1_eq : ρ.real {k + 1} = (1 / 2 : ℝ) ^ (k + 2) := by
      rw [measureReal_def, hsing (k + 1)]; simp [w, ENNReal.toReal_pow]
    refine ⟨by rw [hk_eq]; positivity, ?_⟩
    rw [hk1_eq, hk_eq, pow_succ']
  let ν : Measure ℝ := ρ.map (Nat.cast : ℕ → ℝ)
  have hnd : ∀ c : ℝ, ν ≠ Measure.dirac c := fun c hc ↦ by
    have hc_real : ∀ k : ℕ, ν.real {(k : ℝ)} = (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
      rw [map_measureReal_apply (by fun_prop) (measurableSet_singleton (k : ℝ))]
      have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' {(k : ℝ)} = {k} := by ext j; simp
      rw [hpre, measureReal_def, hsing k]; simp [w, ENNReal.toReal_pow]
    by_cases h0 : (0 : ℝ) = c
    · have h := congrArg (fun μ : Measure ℝ ↦ μ.real {1}) hc
      rw [show ν.real {1} = (1 / 2 : ℝ) ^ (1 + 1) by simpa using hc_real 1] at h
      simp [← h0] at h
    · have h := congrArg (fun μ : Measure ℝ ↦ μ.real {0}) hc
      rw [show ν.real {0} = (1 / 2 : ℝ) ^ (0 + 1) by simpa using hc_real 0] at h
      simp [h0] at h
  exact ⟨ν, inferInstance,
    isHighServiceLightTailed_of_discrete_ratio (by norm_num) (by norm_num) hRatio,
    cdf_map_natCast_lt_one_of_discrete_ratio fun k hk ↦ (hRatio k hk).1, hnd⟩

/-- Negative witness: every generalized Pareto law `generalizedParetoMeasure s ξ` with `0 < s`
and `0 < ξ < 1` fails `IsHighServiceLightTailed` (its mean residual life grows linearly with
asymptotic slope `ξ / (1 - ξ) > 0`). -/
theorem not_isHighServiceLightTailed_generalizedParetoMeasure {s ξ : ℝ} (hs : 0 < s)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ¬ IsHighServiceLightTailed (generalizedParetoMeasure s ξ) := by
  let _ := isProbabilityMeasure_generalizedParetoMeasure hs ξ
  intro hν
  obtain ⟨_, _, _, ⟨B, hB⟩ | ⟨_, htend⟩⟩ := hν
  · have hc1 := cdf_eq_one_of_measure_Ioi_eq_zero (ae_le_iff_measure_Ioi_eq_zero.mp hB)
    have hlt : cdf (generalizedParetoMeasure s ξ) B < 1 := by
      rcases le_or_gt 0 B with hB0 | hB0
      · exact (cdf_generalizedParetoMeasure_lt_one_iff hs hB0).mpr (by positivity)
      · exact (monotone_cdf _ hB0.le).trans_lt
          ((cdf_generalizedParetoMeasure_lt_one_iff hs le_rfl).mpr (by simpa using hs))
    exact hlt.ne hc1
  · have htend_lim : Tendsto
        (fun u : ℝ ↦ meanResidualLife (generalizedParetoMeasure s ξ) u / u)
        atTop (𝓝 (ξ / (1 - ξ))) := by
      have hev : ∀ᶠ u : ℝ in atTop,
          meanResidualLife (generalizedParetoMeasure s ξ) u / u = (s / u + ξ) / (1 - ξ) := by
        filter_upwards [Ici_mem_atTop (1 : ℝ)] with u hu
        rw [meanResidualLife_generalizedParetoMeasure hs hξ1 (zero_le_one.trans hu)
          (add_pos hs (mul_pos hξ0 (zero_lt_one.trans_le hu)))]
        field_simp [(zero_lt_one.trans_le hu).ne', (sub_pos.mpr hξ1).ne']
      have hlim : Tendsto (fun u : ℝ ↦ (s / u + ξ) / (1 - ξ)) atTop (𝓝 ((0 + ξ) / (1 - ξ))) :=
        ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds).div_const (1 - ξ)
      rw [zero_add] at hlim
      exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
    have heq := tendsto_nhds_unique htend htend_lim
    have hpos : 0 < ξ / (1 - ξ) := div_pos hξ0 (sub_pos.mpr hξ1)
    linarith

/-- Explicit Pareto sharpness witness: `generalizedParetoMeasure 1 (1 / 2)` is a probability law
carried on `[0, ∞)` with integrable identity and strictly positive mean (`∫ x, x ∂ν = 2`), yet
`¬ IsHighServiceLightTailed (generalizedParetoMeasure 1 (1 / 2))`. -/
private theorem generalizedParetoMeasure_one_half_witness :
    let ν := generalizedParetoMeasure 1 (1 / 2)
    IsProbabilityMeasure ν ∧ ν (Set.Iio 0) = 0 ∧ Integrable id ν ∧ (0 < ∫ x, x ∂ν) ∧
      ¬ IsHighServiceLightTailed ν := by
  intro ν
  have h0 : ν (Set.Iio 0) = 0 := measure_eq_zero_iff_ae_notMem.mpr
    ((ae_pos_and_one_add_mul_div_pos_generalizedParetoMeasure 1 (1 / 2)).mono
      fun _ hx hlt ↦ hx.1.not_gt hlt)
  have hpos : 0 < ∫ x, x ∂ν := by
    rw [show ∫ x, x ∂ν = 1 / (1 - 1 / 2 : ℝ) from
      integral_id_generalizedParetoMeasure one_pos (by norm_num)]; norm_num
  exact ⟨isProbabilityMeasure_generalizedParetoMeasure one_pos (1 / 2), h0,
    (integrable_id_generalizedParetoMeasure_iff one_pos).mpr (by norm_num), hpos,
    not_isHighServiceLightTailed_generalizedParetoMeasure one_pos (by norm_num) (by norm_num)⟩

/-- Every Dirac point mass `Measure.dirac c` at `0 < c` is high-service light-tailed. -/
theorem isHighServiceLightTailed_dirac {c : ℝ} (hc : 0 < c) :
    IsHighServiceLightTailed (Measure.dirac c) :=
  isHighServiceLightTailed_of_bounded (B := c)
    (by rw [Measure.dirac_apply' _ measurableSet_Iio]; simp [not_lt.mpr hc.le])
    (integrable_dirac (by simp)) (by simpa [integral_dirac] using hc) (by rw [ae_iff]; simp)

/-- Sharpness of the non-Dirac hypothesis in the high-service cost ratio theorem: for any `c > 0`,
`Measure.dirac c` satisfies `IsHighServiceLightTailed`, yet for all `a, b, h, n > 0` the ratio
`newsvendorOptCost (Measure.dirac c) (a * n) h / newsvendorOptCost (Measure.dirac c) (b * n) h`
vanishes identically and cannot converge to `1`. -/
theorem not_tendsto_newsvendorOptCost_div_dirac {c a b h : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hb : 0 < b) (hh : 0 < h) :
    IsHighServiceLightTailed (Measure.dirac c) ∧
      (∀ n : ℝ, 0 < n →
        newsvendorOptCost (Measure.dirac c) (a * n) h /
          newsvendorOptCost (Measure.dirac c) (b * n) h = 0) ∧
      ¬ Tendsto (fun n : ℝ ↦
        newsvendorOptCost (Measure.dirac c) (a * n) h /
          newsvendorOptCost (Measure.dirac c) (b * n) h) atTop (𝓝 1) := by
  have heq : ∀ n : ℝ, 0 < n →
      newsvendorOptCost (Measure.dirac c) (a * n) h /
        newsvendorOptCost (Measure.dirac c) (b * n) h = 0 := fun n hn ↦ by
    rw [newsvendorOptCost_dirac c (mul_pos ha hn) hh,
      newsvendorOptCost_dirac c (mul_pos hb hn) hh, zero_div]
  refine ⟨isHighServiceLightTailed_dirac hc, heq, fun ht ↦ zero_ne_one (tendsto_nhds_unique ?_ ht)⟩
  exact tendsto_const_nhds.congr'
    (eventually_atTop.mpr ⟨1, fun n hn ↦ (heq n (zero_lt_one.trans_le hn)).symm⟩)

end Witnesses

end PaperLib.ProbabilityTheory
