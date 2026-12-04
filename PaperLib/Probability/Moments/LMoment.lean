module

public import PaperLib.Analysis.OrthogonalPolynomials.ShiftedLegendreBasis
public import Mathlib.Probability.Moments.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.OrderStatistic.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Uniform.Quantile

/-!
# Probability-Weighted `L`-Moments and Order-Statistic / Wasserstein Bridges

Develops Hosking's (1990) `L`-moments `ProbabilityTheory.lMoment μ k` for a real probability
measure `μ` in `1`-indexed form (`lMoment μ 0 = 0`, and for `k ≥ 1`,
`lMoment μ k = ∫ u in (0, 1), μ.quantile u * P^*_{k - 1}(u) du`, where `P^*_r` is the shifted
Legendre polynomial `Polynomial.shiftedLegendrePoly ℝ r`) under standard Lean axioms, covering:

* **Core API & integrability**: `lMoment_def`, `lMoment_zero`, `lMoment_succ`,
  `lMoment_zero_measure`, `lMoment_eq_of_cdf_eq`, `lMoment_eq_lMoment_map_quantile`,
  `lMoment_succ_eq_integral_of_monotoneOn`, `integrableOn_quantile_mul_shiftedLegendrePoly`,
  `integrable_id_iff_memLp_quantile_one`, and `abs_lMoment_le`.
* **Beta-expectation & Hosking (1990) order-statistic representations**:
  `integrable_quantile_betaMeasure_orderStatistic`, `integrable_orderStatistic_pi`,
  `integrable_orderStatistic_iid`, `integral_betaMeasure_quantile_eq`,
  `integral_orderStatistic_pi_eq_integral_betaMeasure`, `integral_orderStatistic_pi_eq`,
  `integral_orderStatistic_iid_eq_pi`, `integral_orderStatistic_iid_eq`,
  `lMoment_succ_eq_sum_integral_betaMeasure`, `lMoment_succ_eq_sum_orderStatistic`,
  `lMoment_succ_eq_sum_orderStatistic_iid`, `lMoment_succ_eq_sum_orderStatistic_of_lt`,
  and the low-order specializations `lMoment_one_eq_integral`, `lMoment_two_eq_orderStatistic`,
  `lMoment_two_eq_orderStatistic_iid`, `lMoment_three_eq_orderStatistic`, and
  `lMoment_three_eq_orderStatistic_iid`.
* **2-Wasserstein Parseval decomposition**:
  `hasSum_lMoment_sub_sq`, `summable_lMoment_sub_sq`, `integral_quantile_sub_sq_eq_tsum_lMoment`,
  `wassersteinEDist_sq_eq_ofReal_integral_quantile_sub_sq`, `lMoment_parseval_sub_sq`, and
  `wassersteinEDist_toReal_sq_eq_tsum_lMoment`.
* **Non-vacuity witnesses**: `lMoment_uniformMeasure_zero_one` (`1/2, 1/6, 0, ...`),
  `lMoment_uniformSquarePushforward` (`1/3, 1/6, 1/30 ≠ 0, 0, ...`), and
  `lMoment_parseval_uniform_vs_square_witness`.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial Set
open scoped BigOperators Nat

namespace ProbabilityTheory

/-! ### 1. Definition and Basic API of `lMoment` -/

section Basic

/-- The `k`-th `L`-moment (`1`-indexed) of a real measure `μ`:
`lMoment μ 0 = 0`, and for `k ≥ 1`,
`lMoment μ k = ∫ u in (0, 1), μ.quantile u * (shiftedLegendrePoly ℝ (k - 1)).eval u`. -/
def lMoment (μ : Measure ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else ∫ u in Set.Ioo (0 : ℝ) 1, μ.quantile u * (shiftedLegendrePoly ℝ (k - 1)).eval u

/-- Definitional formula for `ProbabilityTheory.lMoment`. -/
theorem lMoment_def (μ : Measure ℝ) (k : ℕ) :
    lMoment μ k =
      if k = 0 then 0
      else ∫ u in Set.Ioo (0 : ℝ) 1, μ.quantile u * (shiftedLegendrePoly ℝ (k - 1)).eval u := by
  rfl

/-- The `0`-th `L`-moment is `0` by `1`-indexing convention. -/
@[simp]
theorem lMoment_zero (μ : Measure ℝ) : lMoment μ 0 = 0 := by
  simp [lMoment_def]

/-- For `k ≥ 0`, `lMoment μ (k + 1)` is the integral of `μ.quantile * P_k^*` over `(0, 1)`. -/
@[simp]
theorem lMoment_succ (μ : Measure ℝ) (k : ℕ) :
    lMoment μ (k + 1) =
      ∫ u in Set.Ioo (0 : ℝ) 1, μ.quantile u * (shiftedLegendrePoly ℝ k).eval u := by
  simp [lMoment_def]

/-- The zero measure has all `L`-moments equal to `0`. -/
@[simp]
theorem lMoment_zero_measure (k : ℕ) : lMoment (0 : Measure ℝ) k = 0 := by
  cases k with
  | zero => simp
  | succ k => simp [Measure.quantile_zero]

/-- Equal cumulative distribution functions determine equal `L`-moments. -/
theorem lMoment_eq_of_cdf_eq {μ ν : Measure ℝ} (hcdf : cdf μ = cdf ν) (k : ℕ) :
    lMoment μ k = lMoment ν k := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [lMoment_succ]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    have hq : μ.quantile u = ν.quantile u :=
      Measure.quantile_eq_of_le_cdf_iff μ ν fun x ↦ by rw [hcdf]
    rw [hq]

/-- Replacing `μ` by `(volume.restrict (Ioo 0 1)).map μ.quantile` preserves all `L`-moments. -/
@[simp]
theorem lMoment_eq_lMoment_map_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) :
    lMoment ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map μ.quantile) k = lMoment μ k := by
  rw [μ.map_quantile_volume_Ioo]

/-- If `μ` is the pushforward of `Uniform(0, 1)` under a monotone function `f` on `(0, 1)`, then
`lMoment μ (k + 1)` equals `∫ u in (0, 1), f u * P_k^*(u) du`. -/
theorem lMoment_succ_eq_integral_of_monotoneOn {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ioo 0 1))
    (k : ℕ) :
    lMoment ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map f) (k + 1) =
      ∫ u in Set.Ioo (0 : ℝ) 1, f u * (shiftedLegendrePoly ℝ k).eval u := by
  rw [lMoment_succ]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quantile_map_volume_Ioo_ae hf] with u hu
  rw [hu]

/-- For a probability measure `μ` with finite first moment, `u ↦ μ.quantile u * P_k^*(u)` is
integrable on `(0, 1)`. -/
theorem integrableOn_quantile_mul_shiftedLegendrePoly {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (k : ℕ) :
    IntegrableOn (fun u ↦ μ.quantile u * (shiftedLegendrePoly ℝ k).eval u)
      (Set.Ioo (0 : ℝ) 1) := by
  have hq : Integrable μ.quantile (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (μ.integrableOn_quantile_iff).mpr hμ
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ (shiftedLegendrePoly ℝ k).eval u)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (shiftedLegendrePoly ℝ k).continuous.aestronglyMeasurable
  have hbdd : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ‖(shiftedLegendrePoly ℝ k).eval u‖ ≤ 1 := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun u hu ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_shiftedLegendrePoly_eval_le_one k (Set.Ioo_subset_Icc_self hu)
  rw [IntegrableOn]
  simpa only [mul_comm] using hq.bdd_mul hmeas hbdd

/-- A real probability measure has finite first moment iff its quantile function lies in
`L^1((0, 1))`. -/
theorem integrable_id_iff_memLp_quantile_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable id μ ↔ MemLp μ.quantile 1 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  rw [← μ.integrableOn_quantile_iff, IntegrableOn, memLp_one_iff_integrable]

/-- Every `L`-moment of a probability measure `μ` with finite first moment is bounded in absolute
value by the first absolute moment `∫ x, |x| ∂μ`. -/
theorem abs_lMoment_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ) (k : ℕ) :
    |lMoment μ k| ≤ ∫ x, |x| ∂μ := by
  cases k with
  | zero =>
    rw [lMoment_zero, abs_zero]
    exact integral_nonneg fun _ ↦ abs_nonneg _
  | succ k =>
    rw [lMoment_succ]
    have hq_int : Integrable μ.quantile (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      (μ.integrableOn_quantile_iff).mpr hμ
    have hle : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        ‖μ.quantile u * (shiftedLegendrePoly ℝ k).eval u‖ ≤ |μ.quantile u| := by
      refine (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun u hu ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (abs_shiftedLegendrePoly_eval_le_one k (Set.Ioo_subset_Icc_self hu))
    rw [← Real.norm_eq_abs]
    calc
      ‖∫ u in Set.Ioo (0 : ℝ) 1, μ.quantile u * (shiftedLegendrePoly ℝ k).eval u‖
          ≤ ∫ u in Set.Ioo (0 : ℝ) 1, ‖μ.quantile u * (shiftedLegendrePoly ℝ k).eval u‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioo (0 : ℝ) 1, |μ.quantile u| :=
        integral_mono_ae (integrableOn_quantile_mul_shiftedLegendrePoly hμ k).norm hq_int.abs hle
      _ = ∫ x, |x| ∂μ := by
        rw [← integral_map (μ.measurable_quantile).aemeasurable
          (continuous_abs.aestronglyMeasurable), μ.map_quantile_volume_Ioo]

end Basic

/-! ### 2. Beta-Expectation and Hosking (1990) Order-Statistic Representations -/

section OrderStatistics

private lemma beta_nat_orderStatistic {n j : ℕ} (hjn : j < n) :
    beta ((j : ℝ) + 1) ((n : ℝ) - j) = ((n : ℝ) * ((n - 1).choose j : ℝ))⁻¹ := by
  have hn0 : n ≠ 0 := by omega
  have hj1 : j ≤ n - 1 := by omega
  have hsub : (n : ℝ) - j = ((n - 1 - j : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hj1, Nat.cast_sub (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn0))]
    push_cast
    ring
  have hadd : ((j : ℝ) + 1) + ((n : ℝ) - j) = (n : ℝ) + 1 := by ring
  rw [beta, hadd, hsub, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial]
  have hfac_n : (n ! : ℝ) = (n : ℝ) * ((n - 1)! : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred hn0).symm
  have hcho : ((n - 1).choose j : ℝ) * ((j ! : ℝ) * ((n - 1 - j)! : ℝ)) = ((n - 1)! : ℝ) := by
    calc
      ((n - 1).choose j : ℝ) * ((j ! : ℝ) * ((n - 1 - j)! : ℝ))
          = ((n - 1).choose j : ℝ) * (j ! : ℝ) * ((n - 1 - j)! : ℝ) := by ring
      _ = ((n - 1)! : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj1
  have hj_ne : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnj_ne : ((n - 1 - j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hcho_ne : ((n - 1).choose j : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hj1).ne'
  rw [hfac_n, ← hcho]
  field_simp

private lemma one_div_beta_nat_orderStatistic {n j : ℕ} (hjn : j < n) :
    1 / beta ((j : ℝ) + 1) ((n : ℝ) - j) = (n : ℝ) * ((n - 1).choose j : ℝ) := by
  rw [beta_nat_orderStatistic hjn, one_div, inv_inv]

/-- For a probability measure `μ` with finite first moment and any `j : Fin n`, `μ.quantile` is
integrable against the `Beta(j + 1, n - j)` law. -/
theorem integrable_quantile_betaMeasure_orderStatistic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {n : ℕ} (j : Fin n) :
    Integrable μ.quantile (betaMeasure ((j : ℝ) + 1) ((n : ℝ) - j)) := by
  have ha : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) - j := sub_pos.mpr (by exact_mod_cast j.isLt)
  rw [TauCeti.Probability.integrable_betaMeasure_iff ha hb]
  have hq : Integrable μ.quantile (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (μ.integrableOn_quantile_iff).mpr hμ
  let C : ℝ := 1 / beta ((j : ℝ) + 1) ((n : ℝ) - j)
  have hbdd : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ‖betaPDFReal ((j : ℝ) + 1) ((n : ℝ) - j) u‖ ≤ C := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun u hu ↦ ?_)
    have hnonneg : 0 ≤ betaPDFReal ((j : ℝ) + 1) ((n : ℝ) - j) u :=
      TauCeti.Probability.betaPDFReal_nonneg ha hb u
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, betaPDFReal]
    split_ifs
    · have hpow1 : u ^ (((j : ℝ) + 1) - 1) ≤ 1 := by
        rw [add_sub_cancel_right]
        exact Real.rpow_le_one hu.1.le hu.2.le (by positivity)
      have hpow2 : (1 - u) ^ (((n : ℝ) - j) - 1) ≤ 1 := by
        have hexp : (0 : ℝ) ≤ ((n : ℝ) - j) - 1 := by
          have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
          linarith
        exact Real.rpow_le_one (sub_nonneg.mpr hu.2.le) (by linarith [hu.1]) hexp
      have hC0 : 0 ≤ C := one_div_nonneg.mpr (beta_pos ha hb).le
      calc
        C * u ^ (((j : ℝ) + 1) - 1) * (1 - u) ^ (((n : ℝ) - j) - 1)
            ≤ C * 1 * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hpow1 hC0) hpow2
            (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _) (mul_nonneg hC0 zero_le_one)
        _ = C := by ring
    · exact one_div_nonneg.mpr (beta_pos ha hb).le
  have hIoo : IntegrableOn (fun u ↦ betaPDFReal ((j : ℝ) + 1) ((n : ℝ) - j) u * μ.quantile u)
      (Set.Ioo (0 : ℝ) 1) := by
    rw [IntegrableOn]
    simpa only [smul_eq_mul] using
      hq.bdd_mul (measurable_betaPDFReal _ _).aestronglyMeasurable hbdd
  refine (integrableOn_iff_integrable_of_support_subset (s := Set.Ioo (0 : ℝ) 1) ?_).mp hIoo
  intro u hu
  by_contra hu_not
  simp only [Function.mem_support, ne_eq] at hu
  rw [betaPDFReal] at hu
  split_ifs at hu with hmem
  · exact hu_not hmem
  · simp at hu

/-- For a probability measure `μ` with finite first moment, the `j`-th order statistic is
integrable under the `n`-fold i.i.d. product measure `Measure.pi (fun _ ↦ μ)`. -/
theorem integrable_orderStatistic_pi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {n : ℕ} (j : Fin n) :
    Integrable (TauCeti.orderStatistic j : (Fin n → ℝ) → ℝ) (Measure.pi fun _ ↦ μ) := by
  have hmeas : AEMeasurable (TauCeti.orderStatistic j : (Fin n → ℝ) → ℝ)
      (Measure.pi fun _ ↦ μ) :=
    (TauCeti.measurable_orderStatistic j).aemeasurable
  refine (integrable_map_measure aestronglyMeasurable_id hmeas).mp ?_
  rw [TauCeti.Probability.map_orderStatistic_pi_eq_map_betaMeasure_quantile]
  exact (integrable_map_measure aestronglyMeasurable_id
    μ.measurable_quantile.aemeasurable).mpr (integrable_quantile_betaMeasure_orderStatistic hμ j)

/-- Random-variable form of `ProbabilityTheory.integrable_orderStatistic_pi` for i.i.d.
random variables. -/
theorem integrable_orderStatistic_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ) {n : ℕ}
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) (j : Fin n) :
    Integrable (fun ω ↦ TauCeti.orderStatistic j fun i ↦ X i ω) P := by
  have hstat := TauCeti.Probability.hasLaw_orderStatistic_iid_map_betaMeasure_quantile
    hindep hlaw j
  have hmeas : AEMeasurable (fun ω ↦ TauCeti.orderStatistic j fun i ↦ X i ω) P :=
    hstat.aemeasurable
  refine (integrable_map_measure aestronglyMeasurable_id hmeas).mp ?_
  rw [hstat.map_eq]
  exact (integrable_map_measure aestronglyMeasurable_id
    μ.measurable_quantile.aemeasurable).mpr (integrable_quantile_betaMeasure_orderStatistic hμ j)

/-- Beta expectation of `μ.quantile` as a Bernstein-weighted quantile integral on `(0, 1)`. -/
theorem integral_betaMeasure_quantile_eq (μ : Measure ℝ) {n : ℕ} (j : Fin n) :
    ∫ u, μ.quantile u ∂betaMeasure ((j : ℝ) + 1) ((n : ℝ) - j) =
      (n : ℝ) * ((n - 1).choose j : ℝ) *
        ∫ u in Set.Ioo (0 : ℝ) 1, μ.quantile u * (u ^ (j : ℕ) * (1 - u) ^ (n - 1 - j)) := by
  have ha : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) - j := sub_pos.mpr (by exact_mod_cast j.isLt)
  rw [TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul ha hb, smul_eq_mul,
    one_div_beta_nat_orderStatistic j.isLt]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hj1 : j ≤ n - 1 := by omega
  have hexp : ((n : ℝ) - j) - 1 = ((n - 1 - j : ℕ) : ℝ) := by
    rw [Nat.cast_sub hj1, Nat.cast_sub (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by omega)))]
    push_cast
    ring
  rw [add_sub_cancel_right, hexp, Real.rpow_natCast, Real.rpow_natCast, smul_eq_mul, mul_comm]

/-- The expectation of the `j`-th order statistic under `Measure.pi (fun _ ↦ μ)` equals the
`Beta(j + 1, n - j)` expectation of `μ.quantile`. -/
theorem integral_orderStatistic_pi_eq_integral_betaMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} (j : Fin n) :
    ∫ x : Fin n → ℝ, TauCeti.orderStatistic j x ∂(Measure.pi fun _ ↦ μ) =
      ∫ u, μ.quantile u ∂betaMeasure ((j : ℝ) + 1) ((n : ℝ) - j) := by
  have h1 : ∫ x : Fin n → ℝ, TauCeti.orderStatistic j x ∂(Measure.pi fun _ ↦ μ) =
      ∫ y, y ∂((Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic j)) :=
    (integral_map (TauCeti.measurable_orderStatistic j).aemeasurable
      aestronglyMeasurable_id).symm
  rw [h1, TauCeti.Probability.map_orderStatistic_pi_eq_map_betaMeasure_quantile]
  exact integral_map μ.measurable_quantile.aemeasurable aestronglyMeasurable_id

/-- Explicit quantile-integral formula for the `j`-th order statistic expectation under
`Measure.pi (fun _ ↦ μ)`. -/
theorem integral_orderStatistic_pi_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ}
    (j : Fin n) :
    ∫ x : Fin n → ℝ, TauCeti.orderStatistic j x ∂(Measure.pi fun _ ↦ μ) =
      (n : ℝ) * ((n - 1).choose j : ℝ) *
        ∫ u in Set.Ioo (0 : ℝ) 1, μ.quantile u * (u ^ (j : ℕ) * (1 - u) ^ (n - 1 - j)) := by
  rw [integral_orderStatistic_pi_eq_integral_betaMeasure, integral_betaMeasure_quantile_eq]

/-- Random-variable form matching i.i.d. order-statistic expectations to the product-measure
order-statistic expectation. -/
theorem integral_orderStatistic_iid_eq_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) (j : Fin n) :
    ∫ ω, TauCeti.orderStatistic j (fun i ↦ X i ω) ∂P =
      ∫ x : Fin n → ℝ, TauCeti.orderStatistic j x ∂(Measure.pi fun _ ↦ μ) := by
  have hstat := TauCeti.Probability.hasLaw_orderStatistic_iid_map_betaMeasure_quantile
    hindep hlaw j
  have h1 : ∫ u, μ.quantile u ∂betaMeasure ((j : ℝ) + 1) ((n : ℝ) - j) =
      ∫ y, y ∂((betaMeasure ((j : ℝ) + 1) ((n : ℝ) - j)).map μ.quantile) :=
    (integral_map μ.measurable_quantile.aemeasurable aestronglyMeasurable_id).symm
  rw [integral_orderStatistic_pi_eq_integral_betaMeasure, h1, ← hstat.map_eq]
  exact (integral_map hstat.aemeasurable aestronglyMeasurable_id).symm

/-- Explicit quantile-integral formula for the `j`-th order statistic expectation of i.i.d.
random variables. -/
theorem integral_orderStatistic_iid_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) (j : Fin n) :
    ∫ ω, TauCeti.orderStatistic j (fun i ↦ X i ω) ∂P =
      (n : ℝ) * ((n - 1).choose j : ℝ) *
        ∫ u in Set.Ioo (0 : ℝ) 1, μ.quantile u * (u ^ (j : ℕ) * (1 - u) ^ (n - 1 - j)) := by
  rw [integral_orderStatistic_iid_eq_pi hindep hlaw j, integral_orderStatistic_pi_eq]

private lemma shiftedLegendrePoly_eval_eq_sum_bernstein (k : ℕ) (u : ℝ) :
    (shiftedLegendrePoly ℝ k).eval u =
      ∑ j : Fin (k + 1),
        (-1 : ℝ) ^ (k - j) * ((k.choose j : ℝ) ^ 2) * (u ^ (j : ℕ) * (1 - u) ^ (k - j)) := by
  rw [shiftedLegendrePoly_eq_jacobiPoly_comp, jacobiPoly_comp_two_mul_X_sub_one, eval_finsetSum,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hjk : (j : ℕ) ≤ k := Nat.lt_succ_iff.mp j.isLt
  have hne : (k.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjk).ne'
  simp only [eval_mul, eval_C, bernsteinPolynomial, eval_pow, eval_sub, eval_one, eval_X,
    eval_natCast, zero_add]
  rw [Ring.choose_natCast, Ring.choose_natCast, Nat.choose_symm hjk]
  field_simp

private lemma integrableOn_quantile_mul_bernstein {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {n : ℕ} (j : Fin n) :
    IntegrableOn (fun u ↦ μ.quantile u * (u ^ (j : ℕ) * (1 - u) ^ (n - 1 - j)))
      (Set.Ioo (0 : ℝ) 1) := by
  have hq : Integrable μ.quantile (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (μ.integrableOn_quantile_iff).mpr hμ
  have hcont : Continuous (fun u : ℝ ↦ u ^ (j : ℕ) * (1 - u) ^ (n - 1 - j)) :=
    (continuous_pow _).mul ((continuous_const.sub continuous_id).pow _)
  have hbdd : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ‖u ^ (j : ℕ) * (1 - u) ^ (n - 1 - j)‖ ≤ 1 := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun u hu ↦ ?_)
    have h0 : 0 ≤ u ^ (j : ℕ) * (1 - u) ^ (n - 1 - j) :=
      mul_nonneg (pow_nonneg hu.1.le _) (pow_nonneg (sub_nonneg.mpr hu.2.le) _)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    calc
      u ^ (j : ℕ) * (1 - u) ^ (n - 1 - j) ≤ 1 * 1 :=
        mul_le_mul (pow_le_one₀ hu.1.le hu.2.le)
          (pow_le_one₀ (sub_nonneg.mpr hu.2.le) (by linarith [hu.1]))
          (pow_nonneg (sub_nonneg.mpr hu.2.le) _) zero_le_one
      _ = 1 := one_mul 1
  rw [IntegrableOn]
  simpa only [mul_comm] using hq.bdd_mul hcont.aestronglyMeasurable hbdd

/-- **Hosking (1990) Beta-expectation representation**: for every probability measure `μ` with
finite first moment and every `k : ℕ`, `lMoment μ (k + 1)` equals
`(k + 1)⁻¹ * ∑ j : Fin (k + 1), (-1)^(k - j) C(k, j) E[μ.quantile(B_{j+1, k+1-j})]`. -/
theorem lMoment_succ_eq_sum_integral_betaMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (k : ℕ) :
    lMoment μ (k + 1) = ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (k + 1),
      (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) *
        ∫ u, μ.quantile u ∂betaMeasure ((j : ℝ) + 1) (((k + 1 : ℕ) : ℝ) - j) := by
  rw [lMoment_succ]
  have hfun : (fun u ↦ μ.quantile u * (shiftedLegendrePoly ℝ k).eval u) =
      fun u ↦ ∑ j : Fin (k + 1),
        ((-1 : ℝ) ^ (k - j) * ((k.choose j : ℝ) ^ 2)) *
          (μ.quantile u * (u ^ (j : ℕ) * (1 - u) ^ (k - j))) := by
    ext u
    rw [shiftedLegendrePoly_eval_eq_sum_bernstein, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hint : ∀ j : Fin (k + 1), Integrable
      (fun u ↦ ((-1 : ℝ) ^ (k - j) * ((k.choose j : ℝ) ^ 2)) *
        (μ.quantile u * (u ^ (j : ℕ) * (1 - u) ^ (k - j))))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro j
    simpa only [Nat.add_sub_cancel] using
      (integrableOn_quantile_mul_bernstein hμ (n := k + 1) j).const_mul _
  rw [hfun, integral_finsetSum Finset.univ fun j _ ↦ hint j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_betaMeasure_quantile_eq]
  have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hjk : (j : ℕ) ≤ k := Nat.lt_succ_iff.mp j.isLt
  have hcho_ne : (k.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjk).ne'
  simp only [Nat.add_sub_cancel]
  field_simp

/-- **Hosking (1990) order-statistic representation**: for every probability measure `μ` with
finite first moment and every `k : ℕ`, `lMoment μ (k + 1)` equals an alternating binomial linear
combination of expected order statistics from `k + 1` i.i.d. draws of `μ`. -/
theorem lMoment_succ_eq_sum_orderStatistic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (k : ℕ) :
    lMoment μ (k + 1) = ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (k + 1),
      (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) *
        ∫ x : Fin (k + 1) → ℝ, TauCeti.orderStatistic j x ∂(Measure.pi fun _ ↦ μ) := by
  rw [lMoment_succ_eq_sum_integral_betaMeasure hμ k]
  refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [integral_orderStatistic_pi_eq_integral_betaMeasure]

/-- Random-variable form of `ProbabilityTheory.lMoment_succ_eq_sum_orderStatistic` for `k + 1`
i.i.d. random variables with common law `μ`. -/
theorem lMoment_succ_eq_sum_orderStatistic_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ) {k : ℕ}
    {X : Fin (k + 1) → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) :
    lMoment μ (k + 1) = ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (k + 1),
      (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) *
        ∫ ω, TauCeti.orderStatistic j (fun i ↦ X i ω) ∂P := by
  rw [lMoment_succ_eq_sum_orderStatistic hμ k]
  refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [integral_orderStatistic_iid_eq_pi hindep hlaw j]

private lemma pow_eq_sum_bernstein_of_lt {m n : ℕ} (hmn : m < n) (u : ℝ) :
    u ^ m = ∑ j : Fin n,
      (((j : ℕ).choose m : ℝ) / ((n - 1).choose m : ℝ)) *
        (((n - 1).choose j : ℝ) * (u ^ (j : ℕ) * (1 - u) ^ (n - 1 - j))) := by
  have hm_le : m ≤ n - 1 := by omega
  have hcho_ne : ((n - 1).choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hm_le).ne'
  have hexp : u ^ m = u ^ m * (u + (1 - u)) ^ (n - 1 - m) := by
    rw [add_sub_cancel, one_pow, mul_one]
  rw [hexp, add_pow, Finset.mul_sum]
  have hzero : ∀ j : Fin n, (j : ℕ) < m →
      (((j : ℕ).choose m : ℝ) / ((n - 1).choose m : ℝ)) *
        (((n - 1).choose j : ℝ) * (u ^ (j : ℕ) * (1 - u) ^ (n - 1 - j))) = 0 := by
    intro j hj
    rw [Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, zero_div, zero_mul]
  let e : Fin (n - m) ↪ Fin n :=
    ⟨fun s ↦ ⟨m + s, by omega⟩, fun s₁ s₂ h ↦ by
      have hval : (s₁ : ℕ) = (s₂ : ℕ) := by
        have := congrArg Fin.val h
        simp only at this
        omega
      exact Fin.ext hval⟩
  have hsub_eq : Finset.univ.filter (fun j : Fin n ↦ m ≤ (j : ℕ)) =
      (Finset.univ : Finset (Fin (n - m))).map e := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
    constructor
    · intro hj
      refine ⟨⟨(j : ℕ) - m, by omega⟩, Fin.ext ?_⟩
      change m + ((j : ℕ) - m) = (j : ℕ)
      omega
    · rintro ⟨s, rfl⟩
      change m ≤ m + (s : ℕ)
      omega
  have hsplit : ∑ j : Fin n,
        (((j : ℕ).choose m : ℝ) / ((n - 1).choose m : ℝ)) *
          (((n - 1).choose j : ℝ) * (u ^ (j : ℕ) * (1 - u) ^ (n - 1 - j))) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m ≤ (j : ℕ)),
        (((j : ℕ).choose m : ℝ) / ((n - 1).choose m : ℝ)) *
          (((n - 1).choose j : ℝ) * (u ^ (j : ℕ) * (1 - u) ^ (n - 1 - j))) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
    exact hzero j hnot
  rw [hsplit, hsub_eq, Finset.sum_map, show n - 1 - m + 1 = n - m by omega,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [e]
  have hsub1 : n - 1 - m - (s : ℕ) = n - 1 - (m + (s : ℕ)) := by omega
  have hcho_mul : ((n - 1).choose (m + (s : ℕ))) * ((m + (s : ℕ)).choose m) =
      ((n - 1).choose m) * ((n - 1 - m).choose (m + (s : ℕ) - m)) :=
    Nat.choose_mul (n := n - 1) (Nat.le_add_right m s)
  rw [Nat.add_sub_cancel_left] at hcho_mul
  have hcho_mulR : (((n - 1).choose (m + (s : ℕ)) : ℝ) * ((m + (s : ℕ)).choose m : ℝ)) =
      (((n - 1).choose m : ℝ) * ((n - 1 - m).choose s : ℝ)) := by
    exact_mod_cast hcho_mul
  rw [hsub1]
  calc
    u ^ m * (u ^ (s : ℕ) * (1 - u) ^ (n - 1 - (m + (s : ℕ))) * ((n - 1 - m).choose s : ℝ))
        = ((n - 1 - m).choose s : ℝ) *
          (u ^ (m + (s : ℕ)) * (1 - u) ^ (n - 1 - (m + (s : ℕ)))) := by
      rw [pow_add]; ring
    _ = (((m + (s : ℕ)).choose m : ℝ) / ((n - 1).choose m : ℝ)) *
          (((n - 1).choose (m + (s : ℕ)) : ℝ) *
            (u ^ (m + (s : ℕ)) * (1 - u) ^ (n - 1 - (m + (s : ℕ))))) := by
      field_simp
      linear_combination
        (u ^ (m + (s : ℕ)) * (1 - u) ^ (n - 1 - (m + (s : ℕ)))) * hcho_mulR.symm

/-- **General sample-size Hosking (1990) representation**: for any sample size `n ≥ k + 1`
(i.e. `k < n`) and probability measure `μ` with finite first moment, `lMoment μ (k + 1)` equals
a linear combination of the `n` expected order statistics `∫ x, orderStatistic j x ∂(Measure.pi _)`.
-/
theorem lMoment_succ_eq_sum_orderStatistic_of_lt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {k n : ℕ} (hkn : k < n) :
    lMoment μ (k + 1) = (n : ℝ)⁻¹ * ∑ j : Fin n,
      (∑ m ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - m) * (k.choose m : ℝ) *
        ((k + m).choose m : ℝ) * (((j : ℕ).choose m : ℝ) / ((n - 1).choose m : ℝ))) *
        ∫ x : Fin n → ℝ, TauCeti.orderStatistic j x ∂(Measure.pi fun _ ↦ μ) := by
  rw [lMoment_succ]
  have hpoly : ∀ u : ℝ, (shiftedLegendrePoly ℝ k).eval u =
      ∑ m ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ (k - m) * ((k.choose m : ℝ) * ((k + m).choose m : ℝ))) *
          ∑ j : Fin n, (((j : ℕ).choose m : ℝ) / ((n - 1).choose m : ℝ)) *
            (((n - 1).choose j : ℝ) * (u ^ (j : ℕ) * (1 - u) ^ (n - 1 - j))) := by
    intro u
    rw [shiftedLegendrePoly_eq_sum ℝ k, eval_finsetSum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    rw [← pow_eq_sum_bernstein_of_lt (hmk.trans_lt hkn) u]
  have hfun : (fun u ↦ μ.quantile u * (shiftedLegendrePoly ℝ k).eval u) =
      fun u ↦ ∑ j : Fin n,
        (∑ m ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - m) * (k.choose m : ℝ) * ((k + m).choose m : ℝ) *
            (((j : ℕ).choose m : ℝ) / ((n - 1).choose m : ℝ))) *
          (((n - 1).choose j : ℝ) *
            (μ.quantile u * (u ^ (j : ℕ) * (1 - u) ^ (n - 1 - j)))) := by
    ext u
    rw [hpoly u]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hfun, integral_finsetSum Finset.univ fun j _ ↦
    ((integrableOn_quantile_mul_bernstein hμ j).const_mul _).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_const_mul, integral_orderStatistic_pi_eq]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- **First `L`-moment is the mean**: for every probability measure `μ`,
`lMoment μ 1 = ∫ x, x ∂μ`. -/
theorem lMoment_one_eq_integral {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    lMoment μ 1 = ∫ x, x ∂μ := by
  rw [show lMoment μ 1 = lMoment μ (0 + 1) from rfl, lMoment_succ, shiftedLegendrePoly_zero]
  simp only [eval_one, mul_one]
  exact μ.setIntegral_quantile_eq_integral

/-- **Second `L`-moment (`L`-scale) via order statistics**:
`lMoment μ 2 = (1 / 2) * E[X_{2:2} - X_{1:2}]`. -/
theorem lMoment_two_eq_orderStatistic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) :
    lMoment μ 2 = (1 / 2 : ℝ) * ∫ x : Fin 2 → ℝ,
      (TauCeti.orderStatistic 1 x - TauCeti.orderStatistic 0 x) ∂(Measure.pi fun _ ↦ μ) := by
  rw [show lMoment μ 2 = lMoment μ (1 + 1) from rfl,
    lMoment_succ_eq_sum_orderStatistic hμ 1, Fin.sum_univ_two,
    integral_sub (integrable_orderStatistic_pi hμ 1) (integrable_orderStatistic_pi hμ 0)]
  norm_num
  ring

/-- Random-variable form of `ProbabilityTheory.lMoment_two_eq_orderStatistic`. -/
theorem lMoment_two_eq_orderStatistic_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ) {X : Fin 2 → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) :
    lMoment μ 2 = (1 / 2 : ℝ) * ∫ ω,
      (TauCeti.orderStatistic 1 (fun i ↦ X i ω) -
        TauCeti.orderStatistic 0 (fun i ↦ X i ω)) ∂P := by
  rw [show lMoment μ 2 = lMoment μ (1 + 1) from rfl,
    lMoment_succ_eq_sum_orderStatistic_iid hμ hindep hlaw, Fin.sum_univ_two,
    integral_sub (integrable_orderStatistic_iid hμ hindep hlaw 1)
      (integrable_orderStatistic_iid hμ hindep hlaw 0)]
  norm_num
  ring

/-- **Third `L`-moment (unnormalized `L`-skewness) via order statistics**:
`lMoment μ 3 = (1 / 3) * E[(X_{3:3} - X_{2:3}) - (X_{2:3} - X_{1:3})]`. -/
theorem lMoment_three_eq_orderStatistic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) :
    lMoment μ 3 = (1 / 3 : ℝ) * ∫ x : Fin 3 → ℝ,
      ((TauCeti.orderStatistic 2 x - TauCeti.orderStatistic 1 x) -
        (TauCeti.orderStatistic 1 x - TauCeti.orderStatistic 0 x)) ∂(Measure.pi fun _ ↦ μ) := by
  rw [show lMoment μ 3 = lMoment μ (2 + 1) from rfl,
    lMoment_succ_eq_sum_orderStatistic hμ 2, Fin.sum_univ_three]
  have hi0 := integrable_orderStatistic_pi hμ (n := 3) 0
  have hi1 := integrable_orderStatistic_pi hμ (n := 3) 1
  have hi2 := integrable_orderStatistic_pi hμ (n := 3) 2
  have h21 : Integrable (fun x : Fin 3 → ℝ ↦
      TauCeti.orderStatistic 2 x - TauCeti.orderStatistic 1 x) (Measure.pi fun _ ↦ μ) :=
    hi2.sub hi1
  have h10 : Integrable (fun x : Fin 3 → ℝ ↦
      TauCeti.orderStatistic 1 x - TauCeti.orderStatistic 0 x) (Measure.pi fun _ ↦ μ) :=
    hi1.sub hi0
  have hint : ∫ x : Fin 3 → ℝ,
      ((TauCeti.orderStatistic 2 x - TauCeti.orderStatistic 1 x) -
        (TauCeti.orderStatistic 1 x - TauCeti.orderStatistic 0 x)) ∂(Measure.pi fun _ ↦ μ) =
      (∫ x : Fin 3 → ℝ, TauCeti.orderStatistic 2 x ∂(Measure.pi fun _ ↦ μ)) -
        2 * (∫ x : Fin 3 → ℝ, TauCeti.orderStatistic 1 x ∂(Measure.pi fun _ ↦ μ)) +
        ∫ x : Fin 3 → ℝ, TauCeti.orderStatistic 0 x ∂(Measure.pi fun _ ↦ μ) := by
    rw [integral_sub h21 h10, integral_sub hi2 hi1, integral_sub hi1 hi0]
    ring
  rw [hint]
  norm_num
  ring

/-- Random-variable form of `ProbabilityTheory.lMoment_three_eq_orderStatistic`. -/
theorem lMoment_three_eq_orderStatistic_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ) {X : Fin 3 → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) :
    lMoment μ 3 = (1 / 3 : ℝ) * ∫ ω,
      ((TauCeti.orderStatistic 2 (fun i ↦ X i ω) -
          TauCeti.orderStatistic 1 (fun i ↦ X i ω)) -
        (TauCeti.orderStatistic 1 (fun i ↦ X i ω) -
          TauCeti.orderStatistic 0 (fun i ↦ X i ω))) ∂P := by
  rw [show lMoment μ 3 = lMoment μ (2 + 1) from rfl,
    lMoment_succ_eq_sum_orderStatistic_iid hμ hindep hlaw, Fin.sum_univ_three]
  have hi0 := integrable_orderStatistic_iid hμ hindep hlaw 0
  have hi1 := integrable_orderStatistic_iid hμ hindep hlaw 1
  have hi2 := integrable_orderStatistic_iid hμ hindep hlaw 2
  have h21 : Integrable (fun ω ↦
      TauCeti.orderStatistic 2 (fun i ↦ X i ω) - TauCeti.orderStatistic 1 (fun i ↦ X i ω)) P :=
    hi2.sub hi1
  have h10 : Integrable (fun ω ↦
      TauCeti.orderStatistic 1 (fun i ↦ X i ω) - TauCeti.orderStatistic 0 (fun i ↦ X i ω)) P :=
    hi1.sub hi0
  have hint : ∫ ω,
      ((TauCeti.orderStatistic 2 (fun i ↦ X i ω) -
          TauCeti.orderStatistic 1 (fun i ↦ X i ω)) -
        (TauCeti.orderStatistic 1 (fun i ↦ X i ω) -
          TauCeti.orderStatistic 0 (fun i ↦ X i ω))) ∂P =
      (∫ ω, TauCeti.orderStatistic 2 (fun i ↦ X i ω) ∂P) -
        2 * (∫ ω, TauCeti.orderStatistic 1 (fun i ↦ X i ω) ∂P) +
        ∫ ω, TauCeti.orderStatistic 0 (fun i ↦ X i ω) ∂P := by
    rw [integral_sub h21 h10, integral_sub hi2 hi1, integral_sub hi1 hi0]
    ring
  rw [hint]
  norm_num
  ring

end OrderStatistics

/-! ### 3. Parseval and 2-Wasserstein `L`-Moment Series Identities -/

section WassersteinParseval

/-- Unconditional `HasSum` Parseval expansion of `∫_{(0, 1)} (Q₁(u) - Q₀(u))^2 du` into weighted
squared `L`-moment differences. -/
theorem hasSum_lMoment_sub_sq {μ₁ μ₀ : Measure ℝ}
    (hμ₁ : MemLp μ₁.quantile 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hμ₀ : MemLp μ₀.quantile 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    HasSum (fun k : ℕ ↦ (2 * (k : ℝ) + 1) * (lMoment μ₁ (k + 1) - lMoment μ₀ (k + 1)) ^ 2)
      (∫ u in Set.Ioo (0 : ℝ) 1, (μ₁.quantile u - μ₀.quantile u) ^ 2) := by
  have hsub := hμ₁.sub hμ₀
  have hpar := hasSum_mul_sq_integral_Ioo_shiftedLegendrePoly hsub
  refine hpar.congr_fun fun k ↦ ?_
  have hint₁ : Integrable (fun u ↦ μ₁.quantile u * (shiftedLegendrePoly ℝ k).eval u)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    hμ₁.integrable_mul (memLp_shiftedLegendrePoly_Ioo k)
  have hint₀ : Integrable (fun u ↦ μ₀.quantile u * (shiftedLegendrePoly ℝ k).eval u)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    hμ₀.integrable_mul (memLp_shiftedLegendrePoly_Ioo k)
  have heq : (fun u ↦ (μ₁.quantile - μ₀.quantile) u * (shiftedLegendrePoly ℝ k).eval u) =
      fun u ↦ μ₁.quantile u * (shiftedLegendrePoly ℝ k).eval u -
        μ₀.quantile u * (shiftedLegendrePoly ℝ k).eval u := by
    ext u
    simp only [Pi.sub_apply]
    ring
  rw [lMoment_succ, lMoment_succ, heq, integral_sub hint₁ hint₀]

/-- Unconditional summability of `(2k + 1) * (lMoment μ₁ (k + 1) - lMoment μ₀ (k + 1))^2`
for `L^2((0, 1))` quantile functions. -/
theorem summable_lMoment_sub_sq {μ₁ μ₀ : Measure ℝ}
    (hμ₁ : MemLp μ₁.quantile 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hμ₀ : MemLp μ₀.quantile 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    Summable (fun k : ℕ ↦ (2 * (k : ℝ) + 1) * (lMoment μ₁ (k + 1) - lMoment μ₀ (k + 1)) ^ 2) :=
  (hasSum_lMoment_sub_sq hμ₁ hμ₀).summable

/-- Parseval `tsum` expansion of the `L^2((0, 1))` quantile difference norm squared into
`L`-moments. -/
theorem integral_quantile_sub_sq_eq_tsum_lMoment {μ₁ μ₀ : Measure ℝ}
    (hμ₁ : MemLp μ₁.quantile 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hμ₀ : MemLp μ₀.quantile 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ∫ u in Set.Ioo (0 : ℝ) 1, (μ₁.quantile u - μ₀.quantile u) ^ 2 =
      ∑' k : ℕ, (2 * (k : ℝ) + 1) * (lMoment μ₁ (k + 1) - lMoment μ₀ (k + 1)) ^ 2 :=
  (hasSum_lMoment_sub_sq hμ₁ hμ₀).tsum_eq.symm

/-- Bridge expressing `TauCeti.wassersteinEDist 2 μ₁ μ₀ ^ 2` as
`ENNReal.ofReal (∫_{(0, 1)} (μ₁.quantile u - μ₀.quantile u)^2 du)` for finite-second-moment laws.
-/
theorem wassersteinEDist_sq_eq_ofReal_integral_quantile_sub_sq {μ₁ μ₀ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₀]
    (hμ₁ : MemLp μ₁.quantile 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hμ₀ : MemLp μ₀.quantile 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    TauCeti.wassersteinEDist 2 μ₁ μ₀ ^ 2 =
      ENNReal.ofReal (∫ u in Set.Ioo (0 : ℝ) 1, (μ₁.quantile u - μ₀.quantile u) ^ 2) := by
  have hrpow := TauCeti.wassersteinEDist_rpow_eq_lintegral_rpow_enorm_quantile_sub
    (p := 2) (by norm_num) μ₁ μ₀
  simp only [ENNReal.toReal_ofNat] at hrpow
  have hf : MemLp (fun u ↦ μ₁.quantile u - μ₀.quantile u) 2
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := hμ₁.sub hμ₀
  have hsq_int : Integrable (fun u ↦ (μ₁.quantile u - μ₀.quantile u) ^ 2)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hofReal := ofReal_integral_eq_lintegral_ofReal hsq_int (.of_forall fun _ ↦ sq_nonneg _)
  have hcast : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [← ENNReal.rpow_natCast, ← hcast, hrpow, hofReal]
  refine lintegral_congr fun u ↦ ?_
  rw [hcast, ENNReal.rpow_natCast, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
    sq_abs]

/-- **2-Wasserstein `L`-moment Parseval theorem**: for real probability measures `μ₁, μ₀` with
`L^2((0, 1))` quantiles,
`W₂(μ₁, μ₀)² = ∑' k, (2k + 1) * (lMoment μ₁ (k + 1) - lMoment μ₀ (k + 1))²`. -/
theorem lMoment_parseval_sub_sq {μ₁ μ₀ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₀]
    (hμ₁ : MemLp μ₁.quantile 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hμ₀ : MemLp μ₀.quantile 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    TauCeti.wassersteinEDist 2 μ₁ μ₀ ^ 2 =
      ENNReal.ofReal
        (∑' k : ℕ, (2 * (k : ℝ) + 1) * (lMoment μ₁ (k + 1) - lMoment μ₀ (k + 1)) ^ 2) := by
  rw [wassersteinEDist_sq_eq_ofReal_integral_quantile_sub_sq hμ₁ hμ₀,
    integral_quantile_sub_sq_eq_tsum_lMoment hμ₁ hμ₀]

/-- Real-valued 2-Wasserstein `L`-moment Parseval identity: for real probability measures
`μ₁, μ₀` with `HasFiniteMoment 2`,
`W₂(μ₁, μ₀).toReal ^ 2 = ∑' k, (2k + 1) * (lMoment μ₁ (k + 1) - lMoment μ₀ (k + 1))²`. -/
theorem wassersteinEDist_toReal_sq_eq_tsum_lMoment {μ₁ μ₀ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₀]
    (hμ₁ : TauCeti.HasFiniteMoment 2 μ₁) (hμ₀ : TauCeti.HasFiniteMoment 2 μ₀) :
    (TauCeti.wassersteinEDist 2 μ₁ μ₀).toReal ^ 2 =
      ∑' k : ℕ, (2 * (k : ℝ) + 1) * (lMoment μ₁ (k + 1) - lMoment μ₀ (k + 1)) ^ 2 := by
  have hq₁ := (TauCeti.hasFiniteMoment_iff_memLp_quantile μ₁).mp hμ₁
  have hq₀ := (TauCeti.hasFiniteMoment_iff_memLp_quantile μ₀).mp hμ₀
  rw [← ENNReal.toReal_pow, lMoment_parseval_sub_sq hq₁ hq₀]
  refine ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ ?_)
  positivity

end WassersteinParseval

/-! ### 4. Non-Vacuity Witnesses -/

section Witnesses

private lemma isProbabilityMeasure_restrict_Ioo :
    IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  ⟨by simp⟩

private lemma monotoneOn_sq_Ioo : MonotoneOn (fun x : ℝ ↦ x ^ 2) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  exact sq_le_sq' (by linarith [hx.1, hy.1]) hxy

private lemma memLp_continuous_Ioo_witness {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    ((hf.pow 2).continuousOn.integrableOn_Icc (μ := volume) |>.mono_set Set.Ioo_subset_Icc_self)

private lemma integral_Ioo_id_mul_shiftedLegendrePoly (k : ℕ) :
    ∫ u in Set.Ioo (0 : ℝ) 1, u * (shiftedLegendrePoly ℝ k).eval u =
      (1 / 2 : ℝ) * (if 0 = k then 1 else 0) +
        (1 / 2 : ℝ) * (if 1 = k then (3 : ℝ)⁻¹ else 0) := by
  let ν := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let g (m : ℕ) : ℝ → ℝ :=
    fun u ↦ (shiftedLegendrePoly ℝ m).eval u * (shiftedLegendrePoly ℝ k).eval u
  have hint : ∀ m : ℕ, Integrable (g m) ν :=
    fun m ↦ (memLp_shiftedLegendrePoly_Ioo m).integrable_mul (memLp_shiftedLegendrePoly_Ioo k)
  have hexp : (fun u : ℝ ↦ u * (shiftedLegendrePoly ℝ k).eval u) =
      fun u ↦ (1 / 2 : ℝ) * g 0 u + (1 / 2 : ℝ) * g 1 u := by
    ext u
    simp only [g, shiftedLegendrePoly_zero, shiftedLegendrePoly_one, eval_sub, eval_mul,
      eval_ofNat, eval_X, eval_one]
    ring
  change ∫ u, u * (shiftedLegendrePoly ℝ k).eval u ∂ν = _
  rw [hexp, integral_add ((hint 0).const_mul _) ((hint 1).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_Ioo_shiftedLegendrePoly_mul 0 k,
    integral_Ioo_shiftedLegendrePoly_mul 1 k]
  norm_num

/-- **Uniform witness**: `Uniform(0, 1)` has `lMoment 1 = 1/2`, `lMoment 2 = 1/6`, and
`lMoment k = 0` for all `k ≥ 3`. -/
theorem lMoment_uniformMeasure_zero_one :
    lMoment (TauCeti.Probability.uniformMeasure 0 1) 1 = 1 / 2 ∧
    lMoment (TauCeti.Probability.uniformMeasure 0 1) 2 = 1 / 6 ∧
    lMoment (TauCeti.Probability.uniformMeasure 0 1) 3 = 0 ∧
    ∀ k : ℕ, 3 ≤ k → lMoment (TauCeti.Probability.uniformMeasure 0 1) k = 0 := by
  have heq : ∀ m : ℕ, lMoment (TauCeti.Probability.uniformMeasure 0 1) (m + 1) =
      ∫ u in Set.Ioo (0 : ℝ) 1, u * (shiftedLegendrePoly ℝ m).eval u := by
    intro m
    rw [lMoment_succ]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [TauCeti.Probability.quantile_uniformMeasure zero_lt_one hu]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show lMoment (TauCeti.Probability.uniformMeasure 0 1) 1 =
      lMoment (TauCeti.Probability.uniformMeasure 0 1) (0 + 1) from rfl,
      heq 0, integral_Ioo_id_mul_shiftedLegendrePoly 0]
    norm_num
  · rw [show lMoment (TauCeti.Probability.uniformMeasure 0 1) 2 =
      lMoment (TauCeti.Probability.uniformMeasure 0 1) (1 + 1) from rfl,
      heq 1, integral_Ioo_id_mul_shiftedLegendrePoly 1]
    norm_num
  · rw [show lMoment (TauCeti.Probability.uniformMeasure 0 1) 3 =
      lMoment (TauCeti.Probability.uniformMeasure 0 1) (2 + 1) from rfl,
      heq 2, integral_Ioo_id_mul_shiftedLegendrePoly 2]
    norm_num
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [heq m, integral_Ioo_id_mul_shiftedLegendrePoly m]
    have h0 : 0 ≠ m := by omega
    have h1 : 1 ≠ m := by omega
    simp [h0, h1]

/-- **Non-symmetric continuous witness** (`Beta(1/2, 1)`, i.e. `U^2` for `U ~ Uniform(0, 1)`):
`lMoment μ 1 = 1/3`, `lMoment μ 2 = 1/6`, and `lMoment μ 3 = 1/30 ≠ 0`. -/
theorem lMoment_uniformSquarePushforward :
    let μ : Measure ℝ := (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun u ↦ u ^ 2)
    IsProbabilityMeasure μ ∧
    lMoment μ 1 = 1 / 3 ∧
    lMoment μ 2 = 1 / 6 ∧
    lMoment μ 3 = 1 / 30 ∧
    lMoment μ 3 ≠ 0 ∧
    ∀ k : ℕ, 4 ≤ k → lMoment μ k = 0 := by
  intro μ
  have hprob_U := isProbabilityMeasure_restrict_Ioo
  have hprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (continuous_pow 2).measurable.aemeasurable).mpr hprob_U
  have hw := shiftedLegendre_quadratic_moments_witness
  refine ⟨hprob, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show lMoment μ 1 = lMoment μ (0 + 1) from rfl,
      lMoment_succ_eq_integral_of_monotoneOn monotoneOn_sq_Ioo]
    exact hw.1
  · rw [show lMoment μ 2 = lMoment μ (1 + 1) from rfl,
      lMoment_succ_eq_integral_of_monotoneOn monotoneOn_sq_Ioo]
    exact hw.2.1
  · rw [show lMoment μ 3 = lMoment μ (2 + 1) from rfl,
      lMoment_succ_eq_integral_of_monotoneOn monotoneOn_sq_Ioo]
    exact hw.2.2.1
  · rw [show lMoment μ 3 = lMoment μ (2 + 1) from rfl,
      lMoment_succ_eq_integral_of_monotoneOn monotoneOn_sq_Ioo, hw.2.2.1]
    norm_num
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [lMoment_succ_eq_integral_of_monotoneOn monotoneOn_sq_Ioo]
    exact hw.2.2.2.1 m (by omega)

/-- **Wasserstein–`L`-moment Parseval witness**: between the `U^2` law and `Uniform(0, 1)`,
`W₂(μ₁, μ₀)² = 1 / 30 = 1 · (1/3 - 1/2)² + 3 · (1/6 - 1/6)² + 5 · (1/30 - 0)²`. -/
theorem lMoment_parseval_uniform_vs_square_witness :
    let μ₁ : Measure ℝ := (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun u ↦ u ^ 2)
    let μ₀ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    TauCeti.wassersteinEDist 2 μ₁ μ₀ ^ 2 = ENNReal.ofReal (1 / 30) := by
  intro μ₁ μ₀
  have hprob_U := isProbabilityMeasure_restrict_Ioo
  have hprob₁ : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff (continuous_pow 2).measurable.aemeasurable).mpr hprob_U
  have hprob₀ : IsProbabilityMeasure μ₀ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  have hq₁_ae : μ₁.quantile =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun u ↦ u ^ 2 :=
    Measure.quantile_map_volume_Ioo_ae monotoneOn_sq_Ioo
  have hq₀_ae : μ₀.quantile =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] id := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun u hu ↦ ?_)
    rw [TauCeti.Probability.quantile_uniformMeasure zero_lt_one hu, id_eq]
    ring
  have hlp₁ : MemLp μ₁.quantile 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (memLp_continuous_Ioo_witness (continuous_pow 2)).ae_eq hq₁_ae.symm
  have hlp₀ : MemLp μ₀.quantile 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (memLp_continuous_Ioo_witness continuous_id).ae_eq hq₀_ae.symm
  rw [lMoment_parseval_sub_sq hlp₁ hlp₀]
  congr 1
  have hw := lMoment_uniformSquarePushforward
  have hu := lMoment_uniformMeasure_zero_one
  rw [tsum_eq_sum (s := ({0, 1, 2} : Finset ℕ))]
  · rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    have h11 : lMoment μ₁ 1 = 1 / 3 := hw.2.1
    have h12 : lMoment μ₁ 2 = 1 / 6 := hw.2.2.1
    have h13 : lMoment μ₁ 3 = 1 / 30 := hw.2.2.2.1
    have h01 : lMoment μ₀ 1 = 1 / 2 := hu.1
    have h02 : lMoment μ₀ 2 = 1 / 6 := hu.2.1
    have h03 : lMoment μ₀ 3 = 0 := hu.2.2.1
    rw [h11, h12, h13, h01, h02, h03]
    norm_num
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hk3 : 3 ≤ k + 1 := by omega
    rw [hw.2.2.2.2.2 (k + 1) (by omega), hu.2.2.2 (k + 1) hk3, sub_self]
    ring

end Witnesses

end ProbabilityTheory
