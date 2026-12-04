/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Classification.RandomizedSmoothing

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Finite-Sample Kolmogorov Gaussian Perturbation Bounds and Confidence Intervals

This module develops a reusable, universe-polymorphic finite-sample theory for the Kolmogorov
distance of a real-valued random variable to the standard normal distribution `N(0, 1)`, stability
of this distance under additive and studentized scale perturbations, and coverage error bounds for
symmetric Gaussian confidence intervals constructed via `PaperLib.Statistics.gaussianQuantile`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Statistics.kolmogorovGaussianDist`: Kolmogorov distance from the law of `T : Ω → ℝ`
  under a measure `P` to the standard normal distribution `gaussianReal 0 1`.
* `PaperLib.Statistics.gaussianConfidenceInterval`: symmetric two-sided Gaussian confidence
  interval `[center - z_{1 - α/2} * halfScale, center + z_{1 - α/2} * halfScale]`.

## Main results

* `PaperLib.Statistics.bddAbove_range_abs_measureReal_le_sub_gaussianCDF`,
  `PaperLib.Statistics.kolmogorovGaussianDist_nonneg`,
  `PaperLib.Statistics.abs_measureReal_le_sub_gaussianCDF_le`,
  `PaperLib.Statistics.kolmogorovGaussianDist_le_iff`,
  `PaperLib.Statistics.kolmogorovGaussianDist_eq_zero_of_hasLaw`,
  `PaperLib.Statistics.kolmogorovGaussianDist_div_eq_zero_of_hasLaw`,
  `PaperLib.Statistics.abs_measureReal_lt_sub_gaussianCDF_le`: basic properties of the Gaussian
  Kolmogorov distance, exact Gaussian invariance, and strict-inequality tail approximation.
* `PaperLib.Statistics.abs_measureReal_add_le_sub_gaussianCDF_le`,
  `PaperLib.Statistics.kolmogorovGaussianDist_add_le`,
  `PaperLib.Statistics.kolmogorovGaussianDist_add_le_of_hasLaw_gaussian`,
  `PaperLib.Statistics.kolmogorovGaussianDist_le_of_abs_sub_le`,
  `PaperLib.Statistics.kolmogorovGaussianDist_div_scale_le`,
  `PaperLib.Statistics.kolmogorovGaussianDist_studentized_perturbation_le`: finite-sample Slutsky
  bounds for additive, scale-ratio, and combined studentized perturbations in Kolmogorov distance.
* `PaperLib.Statistics.mem_gaussianConfidenceInterval_iff`,
  `PaperLib.Statistics.mem_gaussianConfidenceInterval_iff_abs_div_le`,
  `PaperLib.Statistics.abs_measureReal_mem_gaussianConfidenceInterval_sub_le`,
  `PaperLib.Statistics.measureReal_mem_gaussianConfidenceInterval_eq_of_hasLaw`,
  `PaperLib.Statistics.tendsto_measureReal_mem_gaussianConfidenceInterval`,
  `PaperLib.Statistics.tendsto_abs_measureReal_mem_gaussianConfidenceInterval_sub`: membership
  characterizations, finite-sample coverage error guarantees, exact normal coverage, and
  asymptotic coverage under vanishing Kolmogorov distance.
* `PaperLib.Statistics.measureReal_mem_gaussianConfidenceInterval_stdGaussian_half`,
  `PaperLib.Statistics.kolmogorovGaussianDist_stdGaussian_add_const_bounds`: nontrivial witnesses
  on the standard Gaussian space verifying exact coverage, strict positivity, and the perturbation
  bound.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, Cambridge, 1998,
  ISBN 978-0-521-78450-4, doi:10.1017/cbo9780511802256.
* E. L. Lehmann, *Elements of Large-Sample Theory*, Springer, New York, 1999,
  doi:10.1007/b98855.
* L. Wasserman, *All of Statistics: A Concise Course in Statistical Inference*, Springer, New York,
  2004, ISBN 0-387-40272-1, doi:10.1007/978-0-387-21736-9.

## Tags

Kolmogorov distance, Slutsky perturbation, Gaussian confidence interval, finite-sample coverage
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace PaperLib.Statistics

/-! ### Kolmogorov Distance to the Standard Gaussian Distribution -/

/-- The Kolmogorov distance from the distribution of a real-valued function `T` under a measure `P`
to the standard Gaussian law `N(0, 1)`. -/
noncomputable def kolmogorovGaussianDist {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : Ω → ℝ) : ℝ :=
  sSup (Set.range fun z : ℝ ↦ |P.real {ω | T ω ≤ z} - cdf (gaussianReal 0 1) z|)

/-- Unfolding formula for `kolmogorovGaussianDist`. -/
theorem kolmogorovGaussianDist_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : Ω → ℝ) :
    kolmogorovGaussianDist P T =
      sSup (Set.range fun z : ℝ ↦ |P.real {ω | T ω ≤ z} - cdf (gaussianReal 0 1) z|) := by
  rfl

/-- For any finite measure `P` and real-valued function `T`, the pointwise CDF discrepancies
against `N(0, 1)` are uniformly bounded above. -/
theorem bddAbove_range_abs_measureReal_le_sub_gaussianCDF {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (T : Ω → ℝ) :
    BddAbove (Set.range fun z : ℝ ↦ |P.real {ω | T ω ≤ z} - cdf (gaussianReal 0 1) z|) := by
  refine ⟨P.real Set.univ + 1, ?_⟩
  rintro _ ⟨z, rfl⟩
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono (Set.subset_univ _)
  · rw [abs_of_nonneg (cdf_nonneg _ _)]
    exact cdf_le_one _ _

/-- The Kolmogorov distance to the standard Gaussian distribution is nonnegative for any finite
measure. -/
theorem kolmogorovGaussianDist_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (T : Ω → ℝ) :
    0 ≤ kolmogorovGaussianDist P T := by
  rw [kolmogorovGaussianDist_def]
  exact (abs_nonneg _).trans
    (le_csSup (bddAbove_range_abs_measureReal_le_sub_gaussianCDF P T) ⟨0, rfl⟩)

/-- Every pointwise CDF discrepancy against `N(0, 1)` is bounded by `kolmogorovGaussianDist`. -/
theorem abs_measureReal_le_sub_gaussianCDF_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (T : Ω → ℝ) (z : ℝ) :
    |P.real {ω | T ω ≤ z} - cdf (gaussianReal 0 1) z| ≤ kolmogorovGaussianDist P T := by
  rw [kolmogorovGaussianDist_def]
  exact le_csSup (bddAbove_range_abs_measureReal_le_sub_gaussianCDF P T) ⟨z, rfl⟩

/-- Characterization of upper bounds `kolmogorovGaussianDist P T ≤ c` for `0 ≤ c` in terms of
uniform pointwise CDF bounds. -/
theorem kolmogorovGaussianDist_le_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {T : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    kolmogorovGaussianDist P T ≤ c ↔
      ∀ z : ℝ, |P.real {ω | T ω ≤ z} - cdf (gaussianReal 0 1) z| ≤ c where
  mp h z := (abs_measureReal_le_sub_gaussianCDF_le P T z).trans h
  mpr h := by
    rw [kolmogorovGaussianDist_def]
    exact Real.sSup_le (by rintro _ ⟨z, rfl⟩; exact h z) hc

/-- A random variable with standard Gaussian law `N(0, 1)` has zero Kolmogorov distance to
`N(0, 1)`. -/
theorem kolmogorovGaussianDist_eq_zero_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → ℝ}
    (hT : HasLaw T (gaussianReal 0 1) P) :
    kolmogorovGaussianDist P T = 0 := by
  refine le_antisymm ?_ (kolmogorovGaussianDist_nonneg P T)
  refine (kolmogorovGaussianDist_le_iff le_rfl).2 fun z ↦ ?_
  have hle : P.real {ω | T ω ≤ z} = cdf (gaussianReal 0 1) z := by
    rw [TauCeti.Probability.measureReal_le_of_hasLaw_gaussianReal 0 one_ne_zero hT z,
      TauCeti.Probability.cdf_gaussianReal_zero_one z]
    simp
  rw [hle, sub_self, abs_zero]

/-- If `T` has centered Gaussian law with variance `s ^ 2` for `s > 0`, then `T / s` has zero
Kolmogorov distance to `N(0, 1)`. -/
theorem kolmogorovGaussianDist_div_eq_zero_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → ℝ} {s : ℝ} (hs : 0 < s)
    (hT : HasLaw T (gaussianReal 0 ⟨s ^ 2, sq_nonneg s⟩) P) :
    kolmogorovGaussianDist P (fun ω ↦ T ω / s) = 0 := by
  refine le_antisymm ?_ (kolmogorovGaussianDist_nonneg P _)
  refine (kolmogorovGaussianDist_le_iff le_rfl).2 fun z ↦ ?_
  let v : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
  have hv_coe : (v : ℝ) = s ^ 2 := rfl
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (hv_coe ▸ by positivity)
  have hset : {ω | T ω / s ≤ z} = {ω | T ω ≤ z * s} := by
    ext ω
    exact div_le_iff₀ hs
  have hle : P.real {ω | T ω / s ≤ z} = cdf (gaussianReal 0 1) z := by
    rw [hset, TauCeti.Probability.measureReal_le_of_hasLaw_gaussianReal 0 hv hT (z * s),
      TauCeti.Probability.cdf_gaussianReal_zero_one z]
    have harg : (z * s - 0) / √(2 * (v : ℝ)) = z / √2 := by
      have hsqrt : √(2 * s ^ 2) = √2 * s := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
      have hsne : s ≠ 0 := hs.ne'
      rw [sub_zero, hv_coe, hsqrt]
      field_simp [hsne]
    rw [harg]
  rw [hle, sub_self, abs_zero]

/-- Because `cdf (gaussianReal 0 1)` is continuous, the strict-inequality discrepancy
`|P.real {ω | T ω < z} - cdf (gaussianReal 0 1) z|` is also bounded by
`kolmogorovGaussianDist P T`. -/
theorem abs_measureReal_lt_sub_gaussianCDF_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {T : Ω → ℝ} (z : ℝ) :
    |P.real {ω | T ω < z} - cdf (gaussianReal 0 1) z| ≤ kolmogorovGaussianDist P T := by
  -- Step 1: Approximate `{T < z}` from below by the increasing events `{T ≤ z - 1 / (n + 1)}`.
  let a : ℕ → ℝ := fun n ↦ z - 1 / ((n : ℝ) + 1)
  have ha_mono : Monotone fun n ↦ {ω | T ω ≤ a n} := by
    intro m n hmn ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    refine hω.trans ?_
    have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h2 : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact sub_le_sub_left (one_div_le_one_div_of_le h1 h2) z
  have hUnion : (⋃ n : ℕ, {ω | T ω ≤ a n}) = {ω | T ω < z} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      exact ⟨n, by linarith⟩
  -- Step 2: Pass to the limit via upward measure continuity and continuity of the Gaussian CDF.
  have hP_tendsto :
      Tendsto (fun n : ℕ ↦ P.real {ω | T ω ≤ a n}) atTop (𝓝 (P.real {ω | T ω < z})) := by
    have hmeas := tendsto_measure_iUnion_atTop (μ := P) ha_mono
    rw [hUnion] at hmeas
    have hfin : P {ω | T ω < z} ≠ ⊤ := measure_ne_top P _
    simpa only [measureReal_def, Function.comp_def] using
      (ENNReal.continuousAt_toReal hfin).tendsto.comp hmeas
  have ha_tendsto : Tendsto a atTop (𝓝 z) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [a] using tendsto_const_nhds.sub h0
  have hcdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
    (lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous
  have hcdf_tendsto :
      Tendsto (fun n : ℕ ↦ cdf (gaussianReal 0 1) (a n)) atTop (𝓝 (cdf (gaussianReal 0 1) z)) :=
    (hcdf_cont.tendsto z).comp ha_tendsto
  have habs_tendsto :
      Tendsto (fun n : ℕ ↦ |P.real {ω | T ω ≤ a n} - cdf (gaussianReal 0 1) (a n)|) atTop
        (𝓝 |P.real {ω | T ω < z} - cdf (gaussianReal 0 1) z|) :=
    (hP_tendsto.sub hcdf_tendsto).abs
  exact le_of_tendsto habs_tendsto
    (Eventually.of_forall fun n ↦ abs_measureReal_le_sub_gaussianCDF_le P T (a n))

/-! ### Finite-Sample Additive and Studentized Perturbation Bounds -/

private lemma abs_cdf_gaussianReal_zero_one_sub_le (x y : ℝ) :
    |cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) y| ≤ (√(2 * π))⁻¹ * |x - y| := by
  simpa only [NNReal.coe_one, mul_one] using
    abs_cdf_gaussianReal_sub_le 0 one_ne_zero x y

/-- Pointwise finite-sample Slutsky bound for an additive perturbation `T + R`: if `|R| ≤ ε`
outside an event of measure at most `η`, then the CDF discrepancy of `T + R` against `N(0, 1)`
increases by at most `(√(2 * π))⁻¹ * ε + η`. -/
theorem abs_measureReal_add_le_sub_gaussianCDF_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {T R : Ω → ℝ} {ε η : ℝ}
    (hε : 0 ≤ ε) (hR : P.real {ω | ε < |R ω|} ≤ η) (z : ℝ) :
    |P.real {ω | T ω + R ω ≤ z} - cdf (gaussianReal 0 1) z| ≤
      kolmogorovGaussianDist P T + (√(2 * π))⁻¹ * ε + η := by
  -- Step 1: Sandwich `{T + R ≤ z}` between `{T ≤ z ± ε}` up to the bad event `{|R| > ε}`.
  have hsub_upper : {ω | T ω + R ω ≤ z} ⊆ {ω | T ω ≤ z + ε} ∪ {ω | ε < |R ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    by_cases hgt : ε < |R ω|
    · exact Or.inr hgt
    · refine Or.inl ?_
      simp only [Set.mem_ofPred_eq]
      have hneg : -ε ≤ R ω := (abs_le.mp (not_lt.mp hgt)).1
      linarith
  have hsub_lower : {ω | T ω ≤ z - ε} ⊆ {ω | T ω + R ω ≤ z} ∪ {ω | ε < |R ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    by_cases hgt : ε < |R ω|
    · exact Or.inr hgt
    · refine Or.inl ?_
      simp only [Set.mem_ofPred_eq]
      have hpos : R ω ≤ ε := (abs_le.mp (not_lt.mp hgt)).2
      linarith
  have hupper_meas : P.real {ω | T ω + R ω ≤ z} ≤ P.real {ω | T ω ≤ z + ε} + η :=
    (measureReal_mono hsub_upper).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl hR))
  have hlower_meas : P.real {ω | T ω ≤ z - ε} ≤ P.real {ω | T ω + R ω ≤ z} + η :=
    (measureReal_mono hsub_lower).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl hR))
  -- Step 2: Combine with the Kolmogorov bound for `T` and Lipschitz continuity of the Gaussian CDF.
  have hK_plus := (abs_le.mp (abs_measureReal_le_sub_gaussianCDF_le P T (z + ε))).2
  have hK_minus := (abs_le.mp (abs_measureReal_le_sub_gaussianCDF_le P T (z - ε))).1
  have hLip_plus : cdf (gaussianReal 0 1) (z + ε) - cdf (gaussianReal 0 1) z ≤
      (√(2 * π))⁻¹ * ε := by
    have h := (abs_le.mp (abs_cdf_gaussianReal_zero_one_sub_le (z + ε) z)).2
    simpa [add_sub_cancel_left, abs_of_nonneg hε] using h
  have hLip_minus : cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (z - ε) ≤
      (√(2 * π))⁻¹ * ε := by
    have h := (abs_le.mp (abs_cdf_gaussianReal_zero_one_sub_le z (z - ε))).2
    simpa [sub_sub_cancel, abs_of_nonneg hε] using h
  refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith

/-- Uniform finite-sample Slutsky bound for an additive perturbation `T + R` in Kolmogorov
distance to `N(0, 1)`. -/
theorem kolmogorovGaussianDist_add_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {T R : Ω → ℝ} {ε η : ℝ}
    (hε : 0 ≤ ε) (hR : P.real {ω | ε < |R ω|} ≤ η) :
    kolmogorovGaussianDist P (fun ω ↦ T ω + R ω) ≤
      kolmogorovGaussianDist P T + (√(2 * π))⁻¹ * ε + η := by
  have hη : 0 ≤ η := measureReal_nonneg.trans hR
  have hc : 0 ≤ kolmogorovGaussianDist P T + (√(2 * π))⁻¹ * ε + η := by
    have hK := kolmogorovGaussianDist_nonneg P T
    positivity
  exact (kolmogorovGaussianDist_le_iff hc).2 fun z ↦
    abs_measureReal_add_le_sub_gaussianCDF_le hε hR z

/-- Finite-sample additive perturbation bound when the base variable `T` is exactly standard
Gaussian `N(0, 1)`. -/
theorem kolmogorovGaussianDist_add_le_of_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T R : Ω → ℝ} {ε η : ℝ}
    (hT : HasLaw T (gaussianReal 0 1) P) (hε : 0 ≤ ε)
    (hR : P.real {ω | ε < |R ω|} ≤ η) :
    kolmogorovGaussianDist P (fun ω ↦ T ω + R ω) ≤ (√(2 * π))⁻¹ * ε + η := by
  have h := kolmogorovGaussianDist_add_le (T := T) (R := R) hε hR
  rwa [kolmogorovGaussianDist_eq_zero_of_hasLaw hT, zero_add] at h

/-- High-probability approximation bound in Kolmogorov distance: if `|X - T| ≤ ε` except on an
event of measure at most `η`, then
`kolmogorovGaussianDist P X ≤ kolmogorovGaussianDist P T + (√(2 * π))⁻¹ * ε + η`. -/
theorem kolmogorovGaussianDist_le_of_abs_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X T : Ω → ℝ} {ε η : ℝ}
    (hε : 0 ≤ ε) (hXT : P.real {ω | ε < |X ω - T ω|} ≤ η) :
    kolmogorovGaussianDist P X ≤ kolmogorovGaussianDist P T + (√(2 * π))⁻¹ * ε + η := by
  have hfun : X = fun ω ↦ T ω + (X ω - T ω) := by
    funext ω
    ring
  rw [hfun]
  exact kolmogorovGaussianDist_add_le hε hXT

private lemma abs_div_sub_le_of_bounds {t x r M ε₁ δ : ℝ}
    (hM : |t| ≤ M) (hX : |x - t| ≤ ε₁) (hr : |r - 1| ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    |x / r - t| ≤ 2 * ε₁ + 2 * δ * M := by
  have hr_ge : (1 : ℝ) / 2 ≤ r := by
    have h1 := (abs_le.mp hr).1
    linarith
  have hr_pos : 0 < r := by linarith
  have hident : x / r - t = (x - t) / r + t * (1 - r) / r := by
    field_simp [hr_pos.ne']
    ring
  rw [hident]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hr_pos]
    have h1 : |x - t| / r ≤ ε₁ / (1 / 2) :=
      (div_le_div_of_nonneg_right hX hr_pos.le).trans
        (div_le_div_of_nonneg_left (le_trans (abs_nonneg _) hX) (by norm_num) hr_ge)
    linarith
  · rw [abs_div, abs_mul, abs_sub_comm, abs_of_pos hr_pos]
    have hprod : |t| * |r - 1| ≤ M * δ :=
      mul_le_mul hM hr (abs_nonneg _) (le_trans (abs_nonneg _) hM)
    have h2 : |t| * |r - 1| / r ≤ (M * δ) / (1 / 2) :=
      (div_le_div_of_nonneg_right hprod hr_pos.le).trans
        (div_le_div_of_nonneg_left (mul_nonneg (le_trans (abs_nonneg _) hM)
          (le_trans (abs_nonneg _) hr)) (by norm_num) hr_ge)
    linarith

/-- Combined finite-sample studentized perturbation bound in Kolmogorov distance: if `|T| ≤ M`,
`|X - T| ≤ ε₁`, and `|r - 1| ≤ δ` with `δ ≤ 1 / 2` hold outside events of measures at most
`η₁, η₂, η₃`, then `kolmogorovGaussianDist P (X / r)` exceeds `kolmogorovGaussianDist P T` by at
most `(√(2 * π))⁻¹ * (2 * ε₁ + 2 * δ * M) + (η₁ + η₂ + η₃)`. -/
theorem kolmogorovGaussianDist_studentized_perturbation_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {T X r : Ω → ℝ} {M ε₁ δ η₁ η₂ η₃ : ℝ}
    (hM : 0 ≤ M) (hε₁ : 0 ≤ ε₁) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hT : P.real {ω | M < |T ω|} ≤ η₁)
    (hX : P.real {ω | ε₁ < |X ω - T ω|} ≤ η₂)
    (hr : P.real {ω | δ < |r ω - 1|} ≤ η₃) :
    kolmogorovGaussianDist P (fun ω ↦ X ω / r ω) ≤
      kolmogorovGaussianDist P T +
        (√(2 * π))⁻¹ * (2 * ε₁ + 2 * δ * M) + (η₁ + η₂ + η₃) := by
  have hsub : {ω | 2 * ε₁ + 2 * δ * M < |X ω / r ω - T ω|} ⊆
      {ω | M < |T ω|} ∪ ({ω | ε₁ < |X ω - T ω|} ∪ {ω | δ < |r ω - 1|}) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    have hbound := abs_div_sub_le_of_bounds hnot.1 hnot.2.1 hnot.2.2 hδ1
    exact not_lt.mpr hbound hω
  have hmeas : P.real {ω | 2 * ε₁ + 2 * δ * M < |X ω / r ω - T ω|} ≤ η₁ + η₂ + η₃ := by
    calc P.real {ω | 2 * ε₁ + 2 * δ * M < |X ω / r ω - T ω|}
        ≤ P.real ({ω | M < |T ω|} ∪
            ({ω | ε₁ < |X ω - T ω|} ∪ {ω | δ < |r ω - 1|})) := measureReal_mono hsub
      _ ≤ P.real {ω | M < |T ω|} +
            P.real ({ω | ε₁ < |X ω - T ω|} ∪ {ω | δ < |r ω - 1|}) := measureReal_union_le _ _
      _ ≤ P.real {ω | M < |T ω|} +
            (P.real {ω | ε₁ < |X ω - T ω|} + P.real {ω | δ < |r ω - 1|}) :=
          add_le_add le_rfl (measureReal_union_le _ _)
      _ ≤ η₁ + (η₂ + η₃) := add_le_add hT (add_le_add hX hr)
      _ = η₁ + η₂ + η₃ := by ring
  exact kolmogorovGaussianDist_le_of_abs_sub_le (by positivity) hmeas

/-- Finite-sample scale-perturbation bound in Kolmogorov distance when replacing a deterministic
positive scale `s > 0` by a random estimator `sHat`. -/
theorem kolmogorovGaussianDist_div_scale_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {T sHat : Ω → ℝ} {s M δ η₁ η₂ : ℝ}
    (hs : 0 < s) (hM : 0 ≤ M) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hT : P.real {ω | M < |T ω / s|} ≤ η₁)
    (hsHat : P.real {ω | δ < |sHat ω / s - 1|} ≤ η₂) :
    kolmogorovGaussianDist P (fun ω ↦ T ω / sHat ω) ≤
      kolmogorovGaussianDist P (fun ω ↦ T ω / s) +
        (√(2 * π))⁻¹ * (2 * δ * M) + (η₁ + η₂) := by
  have hfun : (fun ω ↦ T ω / sHat ω) = fun ω ↦ (T ω / s) / (sHat ω / s) := by
    funext ω
    exact (div_div_div_cancel_right₀ hs.ne' (T ω) (sHat ω)).symm
  have hzero : P.real {ω | (0 : ℝ) < |T ω / s - T ω / s|} ≤ 0 := by
    simp
  have hmain := kolmogorovGaussianDist_studentized_perturbation_le
    (T := fun ω ↦ T ω / s) (X := fun ω ↦ T ω / s) (r := fun ω ↦ sHat ω / s)
    hM le_rfl hδ0 hδ1 hT hzero hsHat
  rw [hfun]
  simpa [mul_zero, zero_add, add_zero] using hmain

/-! ### Symmetric Gaussian Confidence Intervals and Coverage Bounds -/

/-- The symmetric two-sided Gaussian confidence interval of nominal level `1 - α` centered at
`center` with scale `halfScale`. -/
noncomputable def gaussianConfidenceInterval (center halfScale α : ℝ) : Set ℝ :=
  Set.Icc
    (center - gaussianQuantile (1 - α / 2) * halfScale)
    (center + gaussianQuantile (1 - α / 2) * halfScale)

/-- Unfolding formula for `gaussianConfidenceInterval`. -/
theorem gaussianConfidenceInterval_def (center halfScale α : ℝ) :
    gaussianConfidenceInterval center halfScale α =
      Set.Icc
        (center - gaussianQuantile (1 - α / 2) * halfScale)
        (center + gaussianQuantile (1 - α / 2) * halfScale) := by
  rfl

/-- Membership characterization for `gaussianConfidenceInterval`. -/
@[simp]
theorem mem_gaussianConfidenceInterval_iff (center halfScale α θ : ℝ) :
    θ ∈ gaussianConfidenceInterval center halfScale α ↔
      center - gaussianQuantile (1 - α / 2) * halfScale ≤ θ ∧
        θ ≤ center + gaussianQuantile (1 - α / 2) * halfScale := by
  rw [gaussianConfidenceInterval_def, Set.mem_Icc]

/-- For positive `halfScale > 0`, membership of `θ` in `gaussianConfidenceInterval` is equivalent
to the standardized pivot bound `|(center - θ) / halfScale| ≤ gaussianQuantile (1 - α / 2)`. -/
theorem mem_gaussianConfidenceInterval_iff_abs_div_le {center halfScale α θ : ℝ}
    (hs : 0 < halfScale) :
    θ ∈ gaussianConfidenceInterval center halfScale α ↔
      |(center - θ) / halfScale| ≤ gaussianQuantile (1 - α / 2) := by
  rw [mem_gaussianConfidenceInterval_iff, abs_le, le_div_iff₀ hs, div_le_iff₀ hs]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Finite-sample coverage error bound for a symmetric Gaussian confidence interval in terms of
the Kolmogorov distance of the studentized pivot `(θHat - θ) / sHat` to `N(0, 1)`. -/
theorem abs_measureReal_mem_gaussianConfidenceInterval_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (θ : ℝ) {θHat sHat : Ω → ℝ} (hθHat : Measurable θHat) (hsHat : Measurable sHat)
    (hsPos : ∀ ω, 0 < sHat ω) :
    |P.real {ω | θ ∈ gaussianConfidenceInterval (θHat ω) (sHat ω) α} - (1 - α)| ≤
      2 * kolmogorovGaussianDist P (fun ω ↦ (θHat ω - θ) / sHat ω) := by
  -- Step 1: Express the coverage event as `{Z ≤ q} \ {Z < -q}` with `q = z_{1 - α/2} > 0`.
  let Z : Ω → ℝ := fun ω ↦ (θHat ω - θ) / sHat ω
  let q : ℝ := gaussianQuantile (1 - α / 2)
  have hZ : Measurable Z := (hθHat.sub measurable_const).div hsHat
  have hp_gt : (1 : ℝ) / 2 < 1 - α / 2 := by linarith [hα.2]
  have hp_lt : 1 - α / 2 < 1 := by linarith [hα.1]
  have hp_mem : 1 - α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, hp_lt⟩
  have hq_pos : 0 < q := gaussianQuantile_pos_of_gt_half hp_gt hp_lt
  have hset : {ω | θ ∈ gaussianConfidenceInterval (θHat ω) (sHat ω) α} =
      {ω | Z ω ≤ q} \ {ω | Z ω < -q} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_lt]
    rw [mem_gaussianConfidenceInterval_iff_abs_div_le (hsPos ω), abs_le]
    exact and_comm
  have hsub : {ω | Z ω < -q} ⊆ {ω | Z ω ≤ q} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact le_of_lt (lt_trans hω (by linarith))
  have hmeas_lt : MeasurableSet {ω | Z ω < -q} := measurableSet_lt hZ measurable_const
  have hcov_eq : P.real {ω | θ ∈ gaussianConfidenceInterval (θHat ω) (sHat ω) α} =
      P.real {ω | Z ω ≤ q} - P.real {ω | Z ω < -q} := by
    rw [hset]
    exact measureReal_sdiff hsub hmeas_lt (measure_ne_top P _)
  -- Step 2: Evaluate `Φ(q) - Φ(-q) = 1 - α` via quantile inversion and Gaussian symmetry.
  have hcdf_q : cdf (gaussianReal 0 1) q = 1 - α / 2 := cdf_gaussianQuantile hp_mem
  have hcdf_neg_q : cdf (gaussianReal 0 1) (-q) = α / 2 := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg, hcdf_q]
    ring
  have htarget : 1 - α = cdf (gaussianReal 0 1) q - cdf (gaussianReal 0 1) (-q) := by
    rw [hcdf_q, hcdf_neg_q]
    ring
  -- Step 3: Bound the coverage error by `2 * kolmogorovGaussianDist P Z` via triangle inequality.
  have h1 := abs_measureReal_le_sub_gaussianCDF_le P Z q
  have h2 := abs_measureReal_lt_sub_gaussianCDF_le (P := P) (T := Z) (-q)
  rw [hcov_eq, htarget]
  have hdiff :
      (P.real {ω | Z ω ≤ q} - P.real {ω | Z ω < -q}) -
        (cdf (gaussianReal 0 1) q - cdf (gaussianReal 0 1) (-q)) =
      (P.real {ω | Z ω ≤ q} - cdf (gaussianReal 0 1) q) -
        (P.real {ω | Z ω < -q} - cdf (gaussianReal 0 1) (-q)) := by
    ring
  rw [hdiff]
  calc |(P.real {ω | Z ω ≤ q} - cdf (gaussianReal 0 1) q) -
          (P.real {ω | Z ω < -q} - cdf (gaussianReal 0 1) (-q))|
      ≤ |P.real {ω | Z ω ≤ q} - cdf (gaussianReal 0 1) q| +
          |P.real {ω | Z ω < -q} - cdf (gaussianReal 0 1) (-q)| := abs_sub _ _
    _ ≤ kolmogorovGaussianDist P Z + kolmogorovGaussianDist P Z := add_le_add h1 h2
    _ = 2 * kolmogorovGaussianDist P Z := by ring

/-- Exact coverage `1 - α` for a symmetric Gaussian confidence interval when the studentized pivot
`(θHat - θ) / sHat` follows the standard normal law `N(0, 1)`. -/
theorem measureReal_mem_gaussianConfidenceInterval_eq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (θ : ℝ) {θHat sHat : Ω → ℝ} (hθHat : Measurable θHat) (hsHat : Measurable sHat)
    (hsPos : ∀ ω, 0 < sHat ω)
    (hZ : HasLaw (fun ω ↦ (θHat ω - θ) / sHat ω) (gaussianReal 0 1) P) :
    P.real {ω | θ ∈ gaussianConfidenceInterval (θHat ω) (sHat ω) α} = 1 - α := by
  have hbound :=
    abs_measureReal_mem_gaussianConfidenceInterval_sub_le (P := P) hα θ hθHat hsHat hsPos
  rw [kolmogorovGaussianDist_eq_zero_of_hasLaw hZ, mul_zero] at hbound
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hbound)

/-- Asymptotic coverage error convergence to `0` along a filter `l` whenever the Kolmogorov
distance of the studentized pivots `(θHat i - θ i) / sHat i` to `N(0, 1)` tends to `0`. -/
theorem tendsto_abs_measureReal_mem_gaussianConfidenceInterval_sub
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {θ : ι → ℝ} {θHat sHat : (i : ι) → Ω i → ℝ}
    (hθHat : ∀ i, Measurable (θHat i)) (hsHat : ∀ i, Measurable (sHat i))
    (hsPos : ∀ i ω, 0 < sHat i ω)
    (hK : Tendsto (fun i ↦ kolmogorovGaussianDist (P i) (fun ω ↦ (θHat i ω - θ i) / sHat i ω))
      l (𝓝 0)) :
    Tendsto (fun i ↦ |(P i).real
      {ω | θ i ∈ gaussianConfidenceInterval (θHat i ω) (sHat i ω) α} - (1 - α)|)
      l (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ abs_nonneg _)
    (fun i ↦ abs_measureReal_mem_gaussianConfidenceInterval_sub_le hα (θ i) (hθHat i)
      (hsHat i) (hsPos i)) ?_
  simpa using hK.const_mul 2

/-- Asymptotic coverage convergence to `1 - α` along a filter `l` whenever the Kolmogorov distance
of the studentized pivots `(θHat i - θ i) / sHat i` to `N(0, 1)` tends to `0`. -/
theorem tendsto_measureReal_mem_gaussianConfidenceInterval
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {θ : ι → ℝ} {θHat sHat : (i : ι) → Ω i → ℝ}
    (hθHat : ∀ i, Measurable (θHat i)) (hsHat : ∀ i, Measurable (sHat i))
    (hsPos : ∀ i ω, 0 < sHat i ω)
    (hK : Tendsto (fun i ↦ kolmogorovGaussianDist (P i) (fun ω ↦ (θHat i ω - θ i) / sHat i ω))
      l (𝓝 0)) :
    Tendsto (fun i ↦ (P i).real
      {ω | θ i ∈ gaussianConfidenceInterval (θHat i ω) (sHat i ω) α})
      l (𝓝 (1 - α)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.norm_eq_abs] using
    tendsto_abs_measureReal_mem_gaussianConfidenceInterval_sub hα hθHat hsHat hsPos hK

/-! ### Nontrivial Witnesses -/

/-- Exact standard-Gaussian coverage witness at nominal level `1 - 1 / 2 = 1 / 2`. -/
theorem measureReal_mem_gaussianConfidenceInterval_stdGaussian_half :
    (gaussianReal 0 1).real {x : ℝ | (0 : ℝ) ∈ gaussianConfidenceInterval x 1 (1 / 2)} = 1 / 2 := by
  have hId : HasLaw (fun x : ℝ ↦ x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hZ : HasLaw (fun x : ℝ ↦ (x - 0) / 1) (gaussianReal 0 1) (gaussianReal 0 1) := by
    simp only [sub_zero, div_one]
    exact hId
  have h := measureReal_mem_gaussianConfidenceInterval_eq_of_hasLaw
    (P := gaussianReal 0 1) (α := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩ 0
    (θHat := fun x : ℝ ↦ x) (sHat := fun _ : ℝ ↦ 1) measurable_id measurable_const
    (fun _ ↦ by norm_num) hZ
  linarith

/-- Perturbed standard-Gaussian witness `x ↦ x + 1 / 10` on `(ℝ, gaussianReal 0 1)`, verifying
both strict positivity and the finite-sample additive Kolmogorov bound. -/
theorem kolmogorovGaussianDist_stdGaussian_add_const_bounds :
    0 < kolmogorovGaussianDist (gaussianReal 0 1) (fun x : ℝ ↦ x + 1 / 10) ∧
      kolmogorovGaussianDist (gaussianReal 0 1) (fun x : ℝ ↦ x + 1 / 10) ≤
        (√(2 * π))⁻¹ * (1 / 10) := by
  constructor
  · have hstrict : cdf (gaussianReal 0 1) (-(1 / 10)) < cdf (gaussianReal 0 1) 0 :=
      TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)
    have hset : {x : ℝ | x + 1 / 10 ≤ 0} = Set.Iic (-(1 / 10 : ℝ)) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_Iic]
      constructor <;> intro h <;> linarith
    have hmeas : (gaussianReal 0 1).real {x : ℝ | x + 1 / 10 ≤ 0} =
        cdf (gaussianReal 0 1) (-(1 / 10)) := by
      rw [hset, cdf_eq_real]
    have hpos : 0 < |(gaussianReal 0 1).real {x : ℝ | x + 1 / 10 ≤ 0} -
        cdf (gaussianReal 0 1) 0| := by
      rw [hmeas]
      exact abs_pos.mpr (sub_ne_zero.mpr hstrict.ne)
    exact lt_of_lt_of_le hpos
      (abs_measureReal_le_sub_gaussianCDF_le (gaussianReal 0 1) (fun x : ℝ ↦ x + 1 / 10) 0)
  · have hId : HasLaw (fun x : ℝ ↦ x) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨aemeasurable_id, Measure.map_id⟩
    have hR :
        (gaussianReal 0 1).real (Set.ofPred (fun _ : ℝ ↦ (1 / 10 : ℝ) < |(1 / 10 : ℝ)|)) ≤ 0 := by
      simp
    have hbound := kolmogorovGaussianDist_add_le_of_hasLaw_gaussian
      hId (R := fun _ : ℝ ↦ (1 / 10 : ℝ)) (by norm_num) hR
    simpa [add_zero] using hbound

end PaperLib.Statistics
