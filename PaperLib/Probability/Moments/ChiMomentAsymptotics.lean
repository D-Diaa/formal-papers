module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Chi.Basic

import Mathlib.Analysis.Complex.Exponential
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments

/-!
# Exact Chi Moments, Gaussian Radius Expectations, and Stirling Asymptotics

This module establishes exact first- and second-moment identities for chi-distributed random
variables and standard Gaussian vector norms, quantitative higher-order Stirling series asymptotics
for `Stirling.stirlingSeq`, half-integer Gamma ratio expansions, full four-term `O(d⁻⁴)` asymptotic
expansions for the normalized chi mean `E[‖g‖] / √d`, centered `L¹` and `L²` radial deviation
estimates, and exact small-dimension values.

## Main declarations

- `ProbabilityTheory.integral_chiMeasure_id`,
  `ProbabilityTheory.integral_norm_stdGaussian_eq`,
  `ProbabilityTheory.integral_norm_pi_gaussianReal`,
  `ProbabilityTheory.integral_norm_sq_stdGaussian_eq`,
  `ProbabilityTheory.integral_norm_div_sqrt_sub_one_stdGaussian`,
  `ProbabilityTheory.integral_sq_norm_div_sqrt_sub_one_stdGaussian`: exact chi mean, standard
  Gaussian norm first and second moments, and centered radial `L²` deviation identity.
- `ProbabilityTheory.abs_log_stirlingSeq_sub_series_le`,
  `ProbabilityTheory.isBigO_log_stirlingSeq_sub_series`: quantitative and `O(n⁻⁵)` Stirling
  logarithmic expansion `log (stirlingSeq n / √π) = 1 / (12 n) - 1 / (360 n^3) + O(n⁻⁵)`.
- `ProbabilityTheory.isBigO_gamma_nat_half_ratio`,
  `ProbabilityTheory.chiRatioAsymptoticExpansion`: half-integer Gamma ratio expansion and unified
  even/odd `O(d⁻⁴)` asymptotic expansion `√2 Γ((d+1)/2) / (Γ(d/2) √d) = 1 - 1/(4d) + 1/(32d²) +
  5/(128d³) + O(d⁻⁴)`.
- `ProbabilityTheory.isBigO_integral_norm_stdGaussian_div_sqrt`,
  `ProbabilityTheory.isBigO_integral_norm_stdGaussian_div_sqrt_sub_one`,
  `ProbabilityTheory.isBigO_integral_norm_div_sqrt_sub_one_stdGaussian`,
  `ProbabilityTheory.isBigO_integral_sq_norm_div_sqrt_sub_one_series`,
  `ProbabilityTheory.isBigO_integral_sq_norm_div_sqrt_sub_one`: `O(d⁻⁴)` and `O(d⁻¹)` asymptotics
  for `E[‖g‖ / √d]` and `E[(‖g‖ / √d - 1)²]` under `stdGaussian (EuclideanSpace ℝ (Fin d))`.
- `ProbabilityTheory.integral_norm_stdGaussian_fin_one`,
  `ProbabilityTheory.integral_norm_stdGaussian_fin_two`: exact values in dimensions one and two.
-/

public section

noncomputable section

open Filter MeasureTheory Real
open scoped Asymptotics Nat NNReal Topology

namespace ProbabilityTheory

/-! ### Exact chi mean and standard Gaussian norm moments -/

section ExactMoments

/-- Exact expectation of a positive-degree, positive-scale chi random variable. -/
theorem integral_chiMeasure_id {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    ∫ x, x ∂(TauCeti.Probability.chiMeasure k s) =
      s * Real.sqrt 2 * Real.Gamma ((k + 1) / 2) / Real.Gamma (k / 2) :=
  TauCeti.Probability.integral_id_chiMeasure hk.le hs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_norm_pow_stdGaussian_local (k : ℕ) :
    Integrable (fun x : E ↦ ‖x‖ ^ k) (stdGaussian E) := by
  have hchi : Integrable (fun y : ℝ ↦ y ^ k)
      ((stdGaussian E).map (fun x : E ↦ ‖x‖)) := by
    rw [TauCeti.Probability.stdGaussian_map_norm E]
    exact TauCeti.Probability.integrable_pow_chiMeasure _ 1 k
  exact (integrable_map_measure (continuous_pow k).aestronglyMeasurable
    (by fun_prop)).mp hchi

/-- Exact first moment of the norm of a standard Gaussian vector on a positive-dimensional real
inner product space `E`. -/
theorem integral_norm_stdGaussian_eq (hE : 0 < Module.finrank ℝ E) :
    ∫ x : E, ‖x‖ ∂(stdGaussian E) =
      Real.sqrt 2 * Real.Gamma (((Module.finrank ℝ E : ℝ) + 1) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) := by
  have hmap : ∫ x : E, ‖x‖ ∂(stdGaussian E) =
      ∫ y : ℝ, y ∂((stdGaussian E).map (fun x : E ↦ ‖x‖)) := by
    rw [integral_map (by fun_prop) (by fun_prop)]
  rw [hmap, TauCeti.Probability.stdGaussian_map_norm E]
  simpa only [one_mul] using
    integral_chiMeasure_id (Nat.cast_pos.mpr hE) zero_lt_one

/-- Exact first moment of the Euclidean norm of `d` i.i.d. standard real Gaussian coordinates. -/
theorem integral_norm_pi_gaussianReal {d : ℕ} (hd : 0 < d) :
    ∫ g : Fin d → ℝ, ‖(WithLp.toLp 2 g : EuclideanSpace ℝ (Fin d))‖
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      Real.sqrt 2 * Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2) := by
  have hmap : ∫ g : Fin d → ℝ, ‖(WithLp.toLp 2 g : EuclideanSpace ℝ (Fin d))‖
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      ∫ y : ℝ, y ∂((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map
        (fun x ↦ ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖)) := by
    rw [integral_map (by fun_prop) (by fun_prop)]
  rw [hmap, TauCeti.Probability.map_norm_pi_gaussianReal (v := (1 : ℝ≥0)) one_ne_zero]
  simp only [Fintype.card_fin, NNReal.coe_one, Real.sqrt_one]
  simpa only [one_mul] using integral_chiMeasure_id (Nat.cast_pos.mpr hd) zero_lt_one

/-- Exact second moment of the norm of a standard Gaussian vector on `E`. -/
theorem integral_norm_sq_stdGaussian_eq :
    ∫ x : E, ‖x‖ ^ 2 ∂(stdGaussian E) = (Module.finrank ℝ E : ℝ) := by
  have hmap : ∫ x : E, ‖x‖ ^ 2 ∂(stdGaussian E) =
      ∫ y : ℝ, y ^ 2 ∂((stdGaussian E).map (fun x : E ↦ ‖x‖)) := by
    rw [integral_map (by fun_prop) (by fun_prop)]
  rw [hmap, TauCeti.Probability.stdGaussian_map_norm E,
    TauCeti.Probability.integral_sq_chiMeasure (Nat.cast_nonneg _) zero_lt_one, one_pow, one_mul]

/-- Exact mean of the centered radial deviation `‖x‖ / √d - 1` under `stdGaussian E`. -/
theorem integral_norm_div_sqrt_sub_one_stdGaussian (hE : 0 < Module.finrank ℝ E) :
    ∫ x : E, (‖x‖ / Real.sqrt (Module.finrank ℝ E : ℝ) - 1) ∂(stdGaussian E) =
      Real.sqrt 2 * Real.Gamma (((Module.finrank ℝ E : ℝ) + 1) / 2) /
        (Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) *
          Real.sqrt (Module.finrank ℝ E : ℝ)) - 1 := by
  have hnorm1 : Integrable (fun x : E ↦ ‖x‖) (stdGaussian E) := by
    simpa only [pow_one] using integrable_norm_pow_stdGaussian_local (E := E) 1
  have h1 : Integrable (fun x : E ↦ ‖x‖ / Real.sqrt (Module.finrank ℝ E : ℝ)) (stdGaussian E) :=
    hnorm1.div_const _
  rw [integral_sub h1 (integrable_const (1 : ℝ)), integral_div, integral_const,
    integral_norm_stdGaussian_eq hE, div_div]
  simp [Measure.real]

/-- Exact `L²` radial deviation identity for `‖x‖ / √d - 1` under `stdGaussian E`. -/
theorem integral_sq_norm_div_sqrt_sub_one_stdGaussian (hE : 0 < Module.finrank ℝ E) :
    ∫ x : E, (‖x‖ / Real.sqrt (Module.finrank ℝ E : ℝ) - 1) ^ 2 ∂(stdGaussian E) =
      2 - 2 * (∫ x : E, ‖x‖ ∂(stdGaussian E)) / Real.sqrt (Module.finrank ℝ E : ℝ) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr hE
  have hnorm1 : Integrable (fun x : E ↦ ‖x‖) (stdGaussian E) := by
    simpa only [pow_one] using integrable_norm_pow_stdGaussian_local (E := E) 1
  have hnorm2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) (stdGaussian E) :=
    integrable_norm_pow_stdGaussian_local (E := E) 2
  have hexpand : (fun x : E ↦ (‖x‖ / Real.sqrt d - 1) ^ 2) =
      fun x : E ↦ (‖x‖ ^ 2 / d - 2 * ‖x‖ / Real.sqrt d) + 1 := by
    funext x
    rw [sub_sq, div_pow, Real.sq_sqrt hd_pos.le]
    ring
  have hint1 : Integrable (fun x : E ↦ ‖x‖ ^ 2 / d) (stdGaussian E) := hnorm2.div_const d
  have hint2 : Integrable (fun x : E ↦ 2 * ‖x‖ / Real.sqrt d) (stdGaussian E) :=
    (hnorm1.const_mul 2).div_const (Real.sqrt d)
  rw [hexpand, integral_add (f := fun x : E ↦ ‖x‖ ^ 2 / d - 2 * ‖x‖ / Real.sqrt d)
    (g := fun _ : E ↦ (1 : ℝ)) (hint1.sub hint2) (integrable_const (1 : ℝ)),
    integral_sub hint1 hint2, integral_div, integral_div, integral_const_mul,
    integral_norm_sq_stdGaussian_eq (E := E), div_self hd_pos.ne', integral_const]
  simp only [smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, mul_one]
  ring

end ExactMoments

/-! ### Higher-order Stirling logarithmic series -/

section StirlingSeries

private lemma stirlingSeq_pos_of_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Stirling.stirlingSeq n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact Stirling.stirlingSeq'_pos m

private lemma log_stirlingSeq_sdiff_sub_two_terms_bounds {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ (Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + 1))) -
        ((1 / 3 : ℝ) * (1 / (2 * (m : ℝ) + 1)) ^ 2 +
          (1 / 5 : ℝ) * ((1 / (2 * (m : ℝ) + 1)) ^ 2) ^ 2) ∧
      (Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + 1))) -
        ((1 / 3 : ℝ) * (1 / (2 * (m : ℝ) + 1)) ^ 2 +
          (1 / 5 : ℝ) * ((1 / (2 * (m : ℝ) + 1)) ^ 2) ^ 2) ≤
        9 / (3584 * (m : ℝ) ^ 6) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  set m : ℕ := m' + 1
  set r : ℝ := (1 / (2 * (m : ℝ) + 1)) ^ 2
  have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_le : r ≤ 1 / 9 := by
    have hden : (3 : ℝ) ≤ 2 * (m : ℝ) + 1 := by linarith
    have : 1 / (2 * (m : ℝ) + 1) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hden
    nlinarith [show 0 ≤ 1 / (2 * (m : ℝ) + 1) by positivity]
  have hr_lt_one : r < 1 := lt_of_le_of_lt hr_le (by norm_num)
  let f : ℕ → ℝ := fun k ↦ (1 : ℝ) / (2 * ↑(k + 1) + 1) * r ^ ↑(k + 1)
  have hsum : HasSum f (Real.log (Stirling.stirlingSeq m) -
      Real.log (Stirling.stirlingSeq (m + 1))) := by
    simpa only [f, r, m, Nat.cast_add, Nat.cast_one] using
      Stirling.log_stirlingSeq_sdiff_hasSum m'
  have htail : HasSum (fun k : ℕ ↦ f (k + 2))
      ((Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + 1))) -
        (f 0 + f 1)) := by
    have hsum' : HasSum f
        (((Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + 1))) -
          ∑ i ∈ Finset.range 2, f i) + ∑ i ∈ Finset.range 2, f i) := by
      simpa only [sub_add_cancel] using hsum
    have h := (hasSum_nat_add_iff (f := f) 2).2 hsum'
    simpa only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton] using h
  have hf01 : f 0 + f 1 = (1 / 3 : ℝ) * r + (1 / 5 : ℝ) * r ^ 2 := by
    simp only [f]
    norm_num
  have hlo : 0 ≤ (Real.log (Stirling.stirlingSeq m) -
      Real.log (Stirling.stirlingSeq (m + 1))) - ((1 / 3 : ℝ) * r + (1 / 5 : ℝ) * r ^ 2) := by
    rw [← hf01]
    exact htail.nonneg fun k ↦ by dsimp only [f]; positivity
  have hgeo : HasSum (fun k : ℕ ↦ ((1 / 7 : ℝ) * r ^ 3) * r ^ k)
      ((1 / 7 : ℝ) * r ^ 3 * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left ((1 / 7 : ℝ) * r ^ 3)
  have hup_r : (Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + 1))) -
      ((1 / 3 : ℝ) * r + (1 / 5 : ℝ) * r ^ 2) ≤ (1 / 7 : ℝ) * r ^ 3 * (1 - r)⁻¹ := by
    rw [← hf01]
    refine hasSum_le (fun k ↦ ?_) htail hgeo
    dsimp only [f]
    have hcoeff : (1 : ℝ) / (2 * ↑(k + 2 + 1) + 1) ≤ 1 / 7 := by
      apply one_div_le_one_div_of_le (by norm_num)
      push_cast
      linarith
    have hpow : r ^ (k + 2 + 1) = r ^ 3 * r ^ k := by ring
    rw [hpow, mul_assoc]
    exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have hr_m : r ≤ 1 / (4 * (m : ℝ) ^ 2) := by
    have hden : 2 * (m : ℝ) ≤ 2 * (m : ℝ) + 1 := by linarith
    have h1 : 1 / (2 * (m : ℝ) + 1) ≤ 1 / (2 * (m : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) hden
    have hsq : (1 / (2 * (m : ℝ) + 1)) ^ 2 ≤ (1 / (2 * (m : ℝ))) ^ 2 := by
      nlinarith [show 0 ≤ 1 / (2 * (m : ℝ) + 1) by positivity]
    calc r = (1 / (2 * (m : ℝ) + 1)) ^ 2 := rfl
      _ ≤ (1 / (2 * (m : ℝ))) ^ 2 := hsq
      _ = 1 / (4 * (m : ℝ) ^ 2) := by ring
  have hinv_le : (1 - r)⁻¹ ≤ 9 / 8 := by
    rw [inv_eq_one_div, div_le_iff₀ (sub_pos.mpr hr_lt_one)]
    linarith
  have hr3_le : r ^ 3 ≤ (1 / (4 * (m : ℝ) ^ 2)) ^ 3 :=
    pow_le_pow_left₀ hr_nonneg hr_m 3
  have hup : (1 / 7 : ℝ) * r ^ 3 * (1 - r)⁻¹ ≤ 9 / (3584 * (m : ℝ) ^ 6) := by
    calc (1 / 7 : ℝ) * r ^ 3 * (1 - r)⁻¹
        ≤ (1 / 7 : ℝ) * (1 / (4 * (m : ℝ) ^ 2)) ^ 3 * (9 / 8) := by
          gcongr
      _ = 9 / (3584 * (m : ℝ) ^ 6) := by ring
  exact ⟨hlo, hup_r.trans hup⟩

private lemma two_terms_sub_series_diff_bounds {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ ((1 / 3 : ℝ) * (1 / (2 * (m : ℝ) + 1)) ^ 2 +
          (1 / 5 : ℝ) * ((1 / (2 * (m : ℝ) + 1)) ^ 2) ^ 2) -
        ((1 / (12 * (m : ℝ)) - 1 / (360 * (m : ℝ) ^ 3)) -
          (1 / (12 * ((m : ℝ) + 1)) - 1 / (360 * ((m : ℝ) + 1) ^ 3))) ∧
      ((1 / 3 : ℝ) * (1 / (2 * (m : ℝ) + 1)) ^ 2 +
          (1 / 5 : ℝ) * ((1 / (2 * (m : ℝ) + 1)) ^ 2) ^ 2) -
        ((1 / (12 * (m : ℝ)) - 1 / (360 * (m : ℝ) ^ 3)) -
          (1 / (12 * ((m : ℝ) + 1)) - 1 / (360 * ((m : ℝ) + 1) ^ 3))) ≤
        11 / (2880 * (m : ℝ) ^ 6) := by
  have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  set u : ℝ := (m : ℝ) * ((m : ℝ) + 1)
  have hu_ge : (2 : ℝ) ≤ u := by
    have : (1 : ℝ) * 2 ≤ (m : ℝ) * ((m : ℝ) + 1) := by nlinarith
    simpa [u] using this
  have hm2_le_u : (m : ℝ) ^ 2 ≤ u := by
    dsimp only [u]; nlinarith
  have hid :
      ((1 / 3 : ℝ) * (1 / (2 * (m : ℝ) + 1)) ^ 2 +
          (1 / 5 : ℝ) * ((1 / (2 * (m : ℝ) + 1)) ^ 2) ^ 2) -
        ((1 / (12 * (m : ℝ)) - 1 / (360 * (m : ℝ) ^ 3)) -
          (1 / (12 * ((m : ℝ) + 1)) - 1 / (360 * ((m : ℝ) + 1) ^ 3))) =
        (10 * u ^ 2 + 11 * u + 1) / (360 * u ^ 3 * (4 * u + 1) ^ 2) := by
    have h4u : (2 * (m : ℝ) + 1) ^ 2 = 4 * u + 1 := by dsimp only [u]; ring
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2m1_ne : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    have hu_ne : u ≠ 0 := by positivity
    have h4u_ne : 4 * u + 1 ≠ 0 := by positivity
    dsimp only [u]
    field_simp [hm_ne, hm1_ne, h2m1_ne]
    ring
  rw [hid]
  refine ⟨by positivity, ?_⟩
  have hnum : 10 * u ^ 2 + 11 * u + 1 ≤ 22 * u ^ 2 := by nlinarith
  have hden1 : (4 * u) ^ 2 ≤ (4 * u + 1) ^ 2 := by nlinarith
  have hden : 360 * u ^ 3 * (4 * u) ^ 2 ≤ 360 * u ^ 3 * (4 * u + 1) ^ 2 := by gcongr
  have hu3 : (m : ℝ) ^ 6 ≤ u ^ 3 := by
    calc (m : ℝ) ^ 6 = ((m : ℝ) ^ 2) ^ 3 := by ring
      _ ≤ u ^ 3 := pow_le_pow_left₀ (by positivity) hm2_le_u 3
  calc (10 * u ^ 2 + 11 * u + 1) / (360 * u ^ 3 * (4 * u + 1) ^ 2)
      ≤ (22 * u ^ 2) / (360 * u ^ 3 * (4 * u) ^ 2) := by gcongr
    _ = 11 / (2880 * u ^ 3) := by
        have hu_ne : u ≠ 0 := by positivity
        field_simp [hu_ne]; ring
    _ ≤ 11 / (2880 * (m : ℝ) ^ 6) := by gcongr

private lemma stirling_series_step_bounds {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ (Real.log (Stirling.stirlingSeq m) - (1 / (12 * (m : ℝ)) - 1 / (360 * (m : ℝ) ^ 3))) -
        (Real.log (Stirling.stirlingSeq (m + 1)) -
          (1 / (12 * ((m : ℝ) + 1)) - 1 / (360 * ((m : ℝ) + 1) ^ 3))) ∧
      (Real.log (Stirling.stirlingSeq m) - (1 / (12 * (m : ℝ)) - 1 / (360 * (m : ℝ) ^ 3))) -
        (Real.log (Stirling.stirlingSeq (m + 1)) -
          (1 / (12 * ((m : ℝ) + 1)) - 1 / (360 * ((m : ℝ) + 1) ^ 3))) ≤
        1 / (m : ℝ) ^ 5 - 1 / ((m : ℝ) + 1) ^ 5 := by
  have h1 := log_stirlingSeq_sdiff_sub_two_terms_bounds hm
  have h2 := two_terms_sub_series_diff_bounds hm
  have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hm_pos : (0 : ℝ) < m := by positivity
  have htele_ge : 5 / (32 * (m : ℝ) ^ 6) ≤ 1 / (m : ℝ) ^ 5 - 1 / ((m : ℝ) + 1) ^ 5 := by
    have hid : 1 / (m : ℝ) ^ 5 - 1 / ((m : ℝ) + 1) ^ 5 =
        (5 * (m : ℝ) ^ 4 + 10 * (m : ℝ) ^ 3 + 10 * (m : ℝ) ^ 2 + 5 * (m : ℝ) + 1) /
          ((m : ℝ) ^ 5 * ((m : ℝ) + 1) ^ 5) := by
      field_simp [hm_pos.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]; ring
    rw [hid]
    have hm1_le : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
    have hpow5 : ((m : ℝ) + 1) ^ 5 ≤ (2 * (m : ℝ)) ^ 5 :=
      pow_le_pow_left₀ (by positivity) hm1_le 5
    have hnum : 5 * (m : ℝ) ^ 4 ≤
        5 * (m : ℝ) ^ 4 + 10 * (m : ℝ) ^ 3 + 10 * (m : ℝ) ^ 2 + 5 * (m : ℝ) + 1 := by
      nlinarith [pow_nonneg hm_pos.le 3, sq_nonneg (m : ℝ)]
    calc 5 / (32 * (m : ℝ) ^ 6)
        = (5 * (m : ℝ) ^ 4) / ((m : ℝ) ^ 5 * (2 * (m : ℝ)) ^ 5) := by
          field_simp [hm_pos.ne']; ring
      _ ≤ (5 * (m : ℝ) ^ 4 + 10 * (m : ℝ) ^ 3 + 10 * (m : ℝ) ^ 2 + 5 * (m : ℝ) + 1) /
            ((m : ℝ) ^ 5 * ((m : ℝ) + 1) ^ 5) := by
          gcongr
  have hc : (9 : ℝ) / 3584 + 11 / 2880 ≤ 5 / 32 := by norm_num
  have hcomb : (9 : ℝ) / (3584 * (m : ℝ) ^ 6) + 11 / (2880 * (m : ℝ) ^ 6) ≤
      5 / (32 * (m : ℝ) ^ 6) := by
    rw [show 9 / (3584 * (m : ℝ) ^ 6) + 11 / (2880 * (m : ℝ) ^ 6) =
        ((9 : ℝ) / 3584 + 11 / 2880) / (m : ℝ) ^ 6 by ring,
      show 5 / (32 * (m : ℝ) ^ 6) = (5 / 32 : ℝ) / (m : ℝ) ^ 6 by ring]
    gcongr
  constructor
  · linarith
  · linarith

/-- Explicit quantitative error bound for the two-term Stirling logarithmic series:
for every `n ≥ 1`, `0 ≤ log (stirlingSeq n / √π) - (1 / (12 n) - 1 / (360 n^3)) ≤ n⁻⁵`. -/
theorem abs_log_stirlingSeq_sub_series_le {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ Real.log (Stirling.stirlingSeq n / Real.sqrt Real.pi) -
        (1 / (12 * (n : ℝ)) - 1 / (360 * (n : ℝ) ^ 3)) ∧
      Real.log (Stirling.stirlingSeq n / Real.sqrt Real.pi) -
        (1 / (12 * (n : ℝ)) - 1 / (360 * (n : ℝ) ^ 3)) ≤ (n : ℝ)⁻¹ ^ 5 := by
  let S : ℕ → ℝ := fun k ↦
    Real.log (Stirling.stirlingSeq k) - (1 / (12 * (k : ℝ)) - 1 / (360 * (k : ℝ) ^ 3))
  have htele : ∀ N : ℕ, 0 ≤ S n - S (n + N) ∧
      S n - S (n + N) ≤ 1 / (n : ℝ) ^ 5 - 1 / ((n + N : ℕ) : ℝ) ^ 5 := by
    intro N
    let f : ℕ → ℝ := fun k ↦ S (n + k)
    let g : ℕ → ℝ := fun k ↦ 1 / ((n + k : ℕ) : ℝ) ^ 5
    have hstep_lo : ∀ k ∈ Finset.range N, 0 ≤ f k - f (k + 1) := fun k _ ↦ by
      have hk := (stirling_series_step_bounds (by omega : 1 ≤ n + k)).1
      simpa only [f, S, Nat.cast_add, Nat.cast_one, add_assoc] using hk
    have hstep_hi : ∀ k ∈ Finset.range N, f k - f (k + 1) ≤ g k - g (k + 1) := fun k _ ↦ by
      have hk := (stirling_series_step_bounds (by omega : 1 ≤ n + k)).2
      simpa only [f, S, g, Nat.cast_add, Nat.cast_one, add_assoc] using hk
    have hsum_lo := Finset.sum_nonneg hstep_lo
    have hsum_hi := Finset.sum_le_sum hstep_hi
    rw [Finset.sum_range_sub' f N] at hsum_lo hsum_hi
    rw [Finset.sum_range_sub' g N] at hsum_hi
    simpa only [f, g, add_zero] using And.intro hsum_lo hsum_hi
  have hsq_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hshift : Tendsto (fun N : ℕ ↦ n + N) atTop atTop :=
    (tendsto_add_atTop_nat n).congr fun N ↦ Nat.add_comm N n
  have htend_log : Tendsto (fun N : ℕ ↦ Real.log (Stirling.stirlingSeq (n + N))) atTop
      (𝓝 (Real.log (Real.sqrt Real.pi))) :=
    (Real.continuousAt_log hsq_pos.ne').tendsto.comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hshift)
  have htend_inv : Tendsto (fun N : ℕ ↦ ((n + N : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hshift)
  have htend_S : Tendsto (fun N : ℕ ↦ S (n + N)) atTop (𝓝 (Real.log (Real.sqrt Real.pi))) := by
    have hB : Tendsto (fun N : ℕ ↦
        1 / (12 * ((n + N : ℕ) : ℝ)) - 1 / (360 * ((n + N : ℕ) : ℝ) ^ 3)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ (1 / 12 : ℝ) * ((n + N : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 / 12 : ℝ))).mul htend_inv
      have h3 : Tendsto (fun N : ℕ ↦ (1 / 360 : ℝ) * ((n + N : ℕ) : ℝ)⁻¹ ^ 3) atTop
          (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 / 360 : ℝ))).mul (htend_inv.pow 3)
      simpa only [one_div, mul_inv_rev, mul_comm, inv_pow, sub_zero] using h1.sub h3
    simpa only [S, sub_zero] using htend_log.sub hB
  have htend_diff : Tendsto (fun N : ℕ ↦ S n - S (n + N)) atTop
      (𝓝 (S n - Real.log (Real.sqrt Real.pi))) :=
    tendsto_const_nhds.sub htend_S
  have htend_rhs : Tendsto (fun N : ℕ ↦ 1 / (n : ℝ) ^ 5 - 1 / ((n + N : ℕ) : ℝ) ^ 5) atTop
      (𝓝 (1 / (n : ℝ) ^ 5)) := by
    have h5 : Tendsto (fun N : ℕ ↦ 1 / ((n + N : ℕ) : ℝ) ^ 5) atTop (𝓝 0) := by
      simpa only [one_div, inv_pow, zero_pow (by norm_num : 5 ≠ 0)] using htend_inv.pow 5
    simpa only [sub_zero] using tendsto_const_nhds.sub h5
  have hlo : 0 ≤ S n - Real.log (Real.sqrt Real.pi) :=
    ge_of_tendsto htend_diff (Eventually.of_forall fun N ↦ (htele N).1)
  have hhi : S n - Real.log (Real.sqrt Real.pi) ≤ 1 / (n : ℝ) ^ 5 :=
    le_of_tendsto_of_tendsto' htend_diff htend_rhs fun N ↦ (htele N).2
  have hlog : Real.log (Stirling.stirlingSeq n / Real.sqrt Real.pi) =
      Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) :=
    Real.log_div (stirlingSeq_pos_of_pos hn).ne' hsq_pos.ne'
  rw [hlog]
  dsimp only [S] at hlo hhi
  simp only [one_div, inv_pow] at hlo hhi ⊢
  exact ⟨by linarith, by linarith⟩

/-- Higher-order `O(n⁻⁵)` asymptotic expansion for `log (stirlingSeq n / √π)`. -/
theorem isBigO_log_stirlingSeq_sub_series :
    (fun n : ℕ ↦ Real.log (Stirling.stirlingSeq n / Real.sqrt Real.pi) -
      (1 / (12 * (n : ℝ)) - 1 / (360 * (n : ℝ) ^ 3)))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 5) := by
  refine Asymptotics.isBigO_iff.2 ⟨1, eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩⟩
  have h := abs_log_stirlingSeq_sub_series_le hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h.1, abs_of_nonneg (by positivity),
    one_mul]
  exact h.2

end StirlingSeries

/-! ### Half-integer Gamma ratio and normalized chi mean asymptotics -/

section ChiAsymptotics

private lemma abs_exp_sub_one_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - 1| ≤ 2 * |x| := by
  have h := Complex.exp_bound' (x := (x : ℂ)) (n := 1)
    (by simpa [Complex.norm_real] using show |x| / 2 ≤ 1 / 2 by linarith)
  have hsum : (∑ m ∈ Finset.range 1, (x : ℂ) ^ m / (m.factorial : ℂ)) = ((1 : ℝ) : ℂ) := by
    simp
  rw [hsum, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at h
  simpa [Complex.norm_real, mul_comm |x| 2] using h

private lemma abs_exp_sub_cubic_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)| ≤ |x| ^ 4 / 12 := by
  have hx' : ‖(x : ℂ)‖ / ((4 : ℕ).succ : ℝ) ≤ 1 / 2 := by
    simpa [Complex.norm_real] using show |x| / 5 ≤ 1 / 2 by linarith
  have h := Complex.exp_bound' (x := (x : ℂ)) (n := 4) hx'
  have hsum : ∑ m ∈ Finset.range 4, (x : ℂ) ^ m / (m.factorial : ℂ) =
      ((1 + x + x ^ 2 / 2 + x ^ 3 / 6 : ℝ) : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    push_cast
    norm_num
  rw [hsum, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  calc |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)|
      ≤ |x| ^ 4 / ((4 : ℕ).factorial : ℝ) * 2 := by
        simpa [Complex.norm_real] using h
    _ = |x| ^ 4 / 12 := by norm_num; ring

private lemma abs_log_one_sub_add_cubic_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    |Real.log (1 - t) + (t + t ^ 2 / 2 + t ^ 3 / 3)| ≤ 2 * t ^ 4 := by
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simp
  let g : ℝ → ℝ := fun s ↦ -Real.log (1 - s) - (s + s ^ 2 / 2 + s ^ 3 / 3)
  have hg_cont : ContinuousOn g (Set.Icc 0 t) := by
    intro s hs
    have hs1 : 1 - s ≠ 0 := by linarith [hs.1, hs.2]
    exact ((Real.continuousAt_log hs1).comp (continuous_const.sub continuous_id).continuousAt
      |>.neg.sub (by fun_prop)).continuousWithinAt
  have hg_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt g (s ^ 3 / (1 - s)) s := by
    intro s hs
    have hs1 : 1 - s ≠ 0 := by linarith [hs.1, hs.2]
    have hd1 : HasDerivAt (fun y : ℝ ↦ -Real.log (1 - y)) (1 / (1 - s)) s := by
      have hd := ((Real.hasDerivAt_log hs1).comp s ((hasDerivAt_id s).const_sub (1 : ℝ))).neg
      refine hd.congr_deriv ?_
      field_simp [hs1]
    have hd2 : HasDerivAt (fun y : ℝ ↦ y + y ^ 2 / 2 + y ^ 3 / 3) (1 + s + s ^ 2) s := by
      have h1 := hasDerivAt_id s
      have h2 := (hasDerivAt_pow 2 s).div_const 2
      have h3 := (hasDerivAt_pow 3 s).div_const 3
      have h := (h1.add h2).add h3
      refine h.congr_deriv ?_
      norm_num
    have hd := hd1.sub hd2
    refine hd.congr_deriv ?_
    field_simp [hs1]
    ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun s ↦ s ^ 3 / (1 - s)) ht_pos
    hg_cont hg_deriv
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero, eq_div_iff ht_pos.ne'] at hslope
  have hc_pos : 0 < c := hc.1
  have hc_le : c ≤ 1 / 2 := le_trans hc.2.le ht1
  have hc_sub : 1 / 2 ≤ 1 - c := by linarith
  have hgt_nonneg : 0 ≤ g t := by
    rw [← hslope]
    exact mul_nonneg (div_nonneg (pow_nonneg hc_pos.le 3) (by linarith)) ht_pos.le
  have hgt_le : g t ≤ 2 * t ^ 4 := by
    calc g t = c ^ 3 / (1 - c) * t := hslope.symm
      _ ≤ (t ^ 3 / (1 / 2)) * t := by
          gcongr
          exact hc.2.le
      _ = 2 * t ^ 4 := by ring
  rw [show Real.log (1 - t) + (t + t ^ 2 / 2 + t ^ 3 / 3) = -g t by simp [g]; ring,
    abs_neg, abs_of_nonneg hgt_nonneg]
  exact hgt_le

private lemma isBigO_exp_quartic_of_log_expansion {u t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 0))
    (hu : (fun n ↦ u n - (-(1 / 4 : ℝ) * t n + (1 / 24 : ℝ) * t n ^ 3))
      =O[atTop] (fun n ↦ t n ^ 4)) :
    (fun n ↦ Real.exp (u n) -
      (1 - 1 / 4 * t n + 1 / 32 * t n ^ 2 + 5 / 128 * t n ^ 3))
      =O[atTop] (fun n ↦ t n ^ 4) := by
  let p : ℕ → ℝ := fun n ↦ -(1 / 4 : ℝ) * t n + (1 / 24 : ℝ) * t n ^ 3
  let q : ℕ → ℝ := fun n ↦ 1 - 1 / 4 * t n + 1 / 32 * t n ^ 2 + 5 / 128 * t n ^ 3
  let ε : ℕ → ℝ := fun n ↦ u n - p n
  have hp_lim : Tendsto p atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ -(1 / 4 : ℝ) * t n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := -(1 / 4 : ℝ))).mul ht
    have h3 : Tendsto (fun n ↦ (1 / 24 : ℝ) * t n ^ 3) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 / 24 : ℝ))).mul (ht.pow 3)
    simpa only [p, add_zero] using h1.add h3
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have ht4 : Tendsto (fun n ↦ t n ^ 4) atTop (𝓝 0) := by simpa using ht.pow 4
    exact hu.trans_tendsto ht4
  have hp_O : p =O[atTop] t := by
    have ht_bdd : ∀ᶠ n in atTop, |t n| ≤ 1 := ht.eventually (Metric.ball_mem_nhds 0 one_pos)
      |>.mono fun n hn ↦ by simpa [Real.dist_eq] using hn.le
    refine Asymptotics.isBigO_iff.2 ⟨1 / 3, ht_bdd.mono fun n hn ↦ ?_⟩
    have ht2 : t n ^ 2 ≤ 1 := by nlinarith [abs_le.1 hn]
    have habs : |-(1 / 4 : ℝ) + (1 / 24 : ℝ) * t n ^ 2| ≤ 1 / 3 := by
      rw [abs_le]; constructor <;> nlinarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show p n = (-(1 / 4 : ℝ) + (1 / 24 : ℝ) * t n ^ 2) *
      t n by simp only [p]; ring, abs_mul]
    exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
  have hexp_p_cub : (fun n ↦ Real.exp (p n) - (1 + p n + p n ^ 2 / 2 + p n ^ 3 / 6))
      =O[atTop] (fun n ↦ t n ^ 4) := by
    have h1 : (fun n ↦ Real.exp (p n) - (1 + p n + p n ^ 2 / 2 + p n ^ 3 / 6))
        =O[atTop] (fun n ↦ p n ^ 4) := by
      have hp_bdd : ∀ᶠ n in atTop, |p n| ≤ 1 := hp_lim.eventually (Metric.ball_mem_nhds 0 one_pos)
        |>.mono fun n hn ↦ by simpa [Real.dist_eq] using hn.le
      refine Asymptotics.isBigO_iff.2 ⟨1 / 12, hp_bdd.mono fun n hn ↦ ?_⟩
      simpa only [Real.norm_eq_abs, norm_pow, one_mul, mul_comm (|p n| ^ 4), div_eq_mul_inv] using
        abs_exp_sub_cubic_le hn
    exact h1.trans (hp_O.pow 4)
  have hcub_q : (fun n ↦ (1 + p n + p n ^ 2 / 2 + p n ^ 3 / 6) - q n)
      =O[atTop] (fun n ↦ t n ^ 4) := by
    have ht_bdd : ∀ᶠ n in atTop, |t n| ≤ 1 := ht.eventually (Metric.ball_mem_nhds 0 one_pos)
      |>.mono fun n hn ↦ by simpa [Real.dist_eq] using hn.le
    refine Asymptotics.isBigO_iff.2 ⟨1, ht_bdd.mono fun n hn ↦ ?_⟩
    have hid : (1 + p n + p n ^ 2 / 2 + p n ^ 3 / 6) - q n =
        t n ^ 4 * (-(1 / 96) + 1 / 768 * t n + 1 / 1152 * t n ^ 2 -
          1 / 4608 * t n ^ 3 + 1 / 82944 * t n ^ 5) := by
      dsimp only [p, q]; ring
    have ht_abs := abs_le.1 hn
    have ht2 : 0 ≤ t n ^ 2 ∧ t n ^ 2 ≤ 1 := ⟨sq_nonneg _, by nlinarith⟩
    have ht3 : |t n ^ 3| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hn
    have ht5 : |t n ^ 5| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hn
    have hpoly : |-(1 / 96 : ℝ) + 1 / 768 * t n + 1 / 1152 * t n ^ 2 -
        1 / 4608 * t n ^ 3 + 1 / 82944 * t n ^ 5| ≤ 1 := by
      have ht3_le := abs_le.1 ht3
      have ht5_le := abs_le.1 ht5
      rw [abs_le]
      constructor <;> linarith [ht_abs.1, ht_abs.2, ht2.1, ht2.2, ht3_le.1, ht3_le.2,
        ht5_le.1, ht5_le.2]
    rw [hid, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, one_mul, mul_comm (|t n ^ 4|)]
    exact mul_le_of_le_one_left (abs_nonneg _) hpoly
  have hexp_p_q : (fun n ↦ Real.exp (p n) - q n) =O[atTop] (fun n ↦ t n ^ 4) := by
    simpa only [sub_add_sub_cancel] using hexp_p_cub.add hcub_q
  have hexp_p_O1 : (fun n ↦ Real.exp (p n)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    have hlim : Tendsto (fun n ↦ Real.exp (p n)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hp_lim
    exact (hlim.isBigO_one ℝ)
  have hexp_eps_sub : (fun n ↦ Real.exp (ε n) - 1) =O[atTop] (fun n ↦ t n ^ 4) := by
    have h1 : (fun n ↦ Real.exp (ε n) - 1) =O[atTop] ε := by
      have he_bdd : ∀ᶠ n in atTop, |ε n| ≤ 1 := hε_lim.eventually (Metric.ball_mem_nhds 0 one_pos)
        |>.mono fun n hn ↦ by simpa [Real.dist_eq] using hn.le
      refine Asymptotics.isBigO_iff.2 ⟨2, he_bdd.mono fun n hn ↦ ?_⟩
      simpa only [Real.norm_eq_abs] using abs_exp_sub_one_le hn
    exact h1.trans hu
  have hmul : (fun n ↦ Real.exp (p n) * (Real.exp (ε n) - 1)) =O[atTop] (fun n ↦ t n ^ 4) := by
    simpa only [one_mul] using hexp_p_O1.mul hexp_eps_sub
  have heq : (fun n ↦ Real.exp (u n) - q n) =
      fun n ↦ Real.exp (p n) * (Real.exp (ε n) - 1) + (Real.exp (p n) - q n) := by
    funext n
    have hu_eq : u n = p n + ε n := by simp only [ε]; ring
    rw [hu_eq, Real.exp_add]
    ring
  rw [heq]
  exact hmul.add hexp_p_q

private lemma log_gamma_nat_half_ratio_eq {m : ℕ} (hm : 1 ≤ m) :
    Real.log (Real.Gamma ((m : ℝ) + 1 / 2) / (Real.Gamma (m : ℝ) * Real.sqrt (m : ℝ))) =
      Real.log (Stirling.stirlingSeq (2 * m) / Real.sqrt Real.pi) -
        2 * Real.log (Stirling.stirlingSeq m / Real.sqrt Real.pi) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  have hGm : Real.Gamma (m : ℝ) = ((m ! : ℝ)) / (m : ℝ) := by
    have h1 : Real.Gamma ((m : ℝ) + 1) = (m : ℝ) * Real.Gamma (m : ℝ) :=
      Real.Gamma_add_one hm_pos.ne'
    rw [Real.Gamma_nat_eq_factorial] at h1
    field_simp [hm_pos.ne'] at h1 ⊢
    linarith
  have hGhalf : Real.Gamma ((m : ℝ) + 1 / 2) =
      ((2 * m)! : ℝ) * Real.sqrt Real.pi / (4 ^ m * (m ! : ℝ)) :=
    Real.Gamma_nat_add_half_eq_factorial m
  have hratio : Real.Gamma ((m : ℝ) + 1 / 2) / (Real.Gamma (m : ℝ) * Real.sqrt (m : ℝ)) =
      ((2 * m)! : ℝ) * Real.sqrt Real.pi * (m : ℝ) /
        ((4 : ℝ) ^ m * (m ! : ℝ) ^ 2 * Real.sqrt (m : ℝ)) := by
    rw [hGhalf, hGm]
    field_simp [hm_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne']
  have hfac1 : (0 : ℝ) < ((m ! : ℝ)) := by positivity
  have hfac2 : (0 : ℝ) < ((2 * m)! : ℝ) := by positivity
  have hsqpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hst_m : 0 < Stirling.stirlingSeq m := stirlingSeq_pos_of_pos hm
  have hst_2m : 0 < Stirling.stirlingSeq (2 * m) := stirlingSeq_pos_of_pos (by omega)
  have hlog_lhs :
      Real.log (Real.Gamma ((m : ℝ) + 1 / 2) / (Real.Gamma (m : ℝ) * Real.sqrt (m : ℝ))) =
        Real.log ((2 * m)! : ℝ) + Real.log (Real.sqrt Real.pi) + Real.log (m : ℝ) -
          (m * Real.log 4 + 2 * Real.log (m ! : ℝ) + (1 / 2 : ℝ) * Real.log (m : ℝ)) := by
    rw [hratio, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) hm_pos.ne',
      Real.log_mul hfac2.ne' hsqpi.ne',
      Real.log_mul (by positivity) hsqm.ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_sqrt hm_pos.le]
    ring
  have hst1 := Stirling.log_stirlingSeq_formula m
  have hst2 := Stirling.log_stirlingSeq_formula (2 * m)
  have hlog2m : Real.log ((2 * m)! : ℝ) =
      Real.log (Stirling.stirlingSeq (2 * m)) + (1 / 2 : ℝ) * Real.log (4 * (m : ℝ)) +
        (2 * (m : ℝ)) * Real.log (2 * (m : ℝ) / Real.exp 1) := by
    push_cast at hst2
    have h4 : 2 * (2 * (m : ℝ)) = 4 * (m : ℝ) := by ring
    rw [h4] at hst2
    linarith
  have hlogm : Real.log (m ! : ℝ) =
      Real.log (Stirling.stirlingSeq m) + (1 / 2 : ℝ) * Real.log (2 * (m : ℝ)) +
        (m : ℝ) * Real.log ((m : ℝ) / Real.exp 1) := by
    linarith
  have h4m : Real.log (4 * (m : ℝ)) = Real.log 4 + Real.log (m : ℝ) :=
    Real.log_mul (by norm_num) hm_pos.ne'
  have h2m : Real.log (2 * (m : ℝ)) = Real.log 2 + Real.log (m : ℝ) :=
    Real.log_mul (by norm_num) hm_pos.ne'
  have h2me : Real.log (2 * (m : ℝ) / Real.exp 1) =
      Real.log 2 + Real.log ((m : ℝ) / Real.exp 1) := by
    rw [show 2 * (m : ℝ) / Real.exp 1 = 2 * ((m : ℝ) / Real.exp 1) by ring]
    exact Real.log_mul (by norm_num) (by positivity)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hrhs1 : Real.log (Stirling.stirlingSeq (2 * m) / Real.sqrt Real.pi) =
      Real.log (Stirling.stirlingSeq (2 * m)) - Real.log (Real.sqrt Real.pi) :=
    Real.log_div hst_2m.ne' hsqpi.ne'
  have hrhs2 : Real.log (Stirling.stirlingSeq m / Real.sqrt Real.pi) =
      Real.log (Stirling.stirlingSeq m) - Real.log (Real.sqrt Real.pi) :=
    Real.log_div hst_m.ne' hsqpi.ne'
  rw [hlog_lhs, hlog2m, hlogm, h4m, h2m, h2me, hlog4, hrhs1, hrhs2]
  ring

private lemma isBigO_log_gamma_nat_half_ratio :
    (fun m : ℕ ↦ Real.log (Real.Gamma ((m : ℝ) + 1 / 2) /
        (Real.Gamma (m : ℝ) * Real.sqrt (m : ℝ))) -
      (-(1 / 4 : ℝ) * ((2 * m : ℕ) : ℝ)⁻¹ + (1 / 24 : ℝ) * ((2 * m : ℕ) : ℝ)⁻¹ ^ 3))
      =O[atTop] (fun m : ℕ ↦ ((2 * m : ℕ) : ℝ)⁻¹ ^ 5) := by
  have h1 := isBigO_log_stirlingSeq_sub_series
  have h2 : (fun m : ℕ ↦ Real.log (Stirling.stirlingSeq (2 * m) / Real.sqrt Real.pi) -
      (1 / (12 * ((2 * m : ℕ) : ℝ)) - 1 / (360 * ((2 * m : ℕ) : ℝ) ^ 3)))
      =O[atTop] (fun m : ℕ ↦ ((2 * m : ℕ) : ℝ)⁻¹ ^ 5) :=
    h1.comp_tendsto (tendsto_id.const_mul_atTop' two_pos)
  have hpow : (fun m : ℕ ↦ (m : ℝ)⁻¹ ^ 5) =O[atTop] (fun m : ℕ ↦ ((2 * m : ℕ) : ℝ)⁻¹ ^ 5) := by
    refine Asymptotics.isBigO_iff.2 ⟨32, eventually_atTop.2 ⟨1, fun m hm ↦ ?_⟩⟩
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    push_cast
    rw [show ((2 * (m : ℝ))⁻¹) ^ 5 = (1 / 32 : ℝ) * (m : ℝ)⁻¹ ^ 5 by ring]
    linarith [pow_nonneg (inv_nonneg.mpr hm_pos.le) 5]
  have hsub := h2.sub ((h1.const_mul_left 2).trans hpow)
  refine hsub.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [log_gamma_nat_half_ratio_eq hm]
  push_cast
  ring

/-- Half-integer Gamma ratio asymptotic expansion:
`Γ(m + 1/2) / (Γ(m) √m) = 1 - 1/(8m) + 1/(128m²) + 5/(1024m³) + O(m⁻⁴)`. -/
theorem isBigO_gamma_nat_half_ratio :
    (fun m : ℕ ↦ Real.Gamma ((m : ℝ) + 1 / 2) / (Real.Gamma (m : ℝ) * Real.sqrt (m : ℝ)) -
      (1 - 1 / (8 * (m : ℝ)) + 1 / (128 * (m : ℝ) ^ 2) + 5 / (1024 * (m : ℝ) ^ 3)))
      =O[Filter.atTop] (fun m : ℕ ↦ (m : ℝ)⁻¹ ^ 4) := by
  have ht : Tendsto (fun m : ℕ ↦ ((2 * m : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_id.const_mul_atTop' two_pos))
  have hO4 : (fun m : ℕ ↦ ((2 * m : ℕ) : ℝ)⁻¹ ^ 5) =O[atTop]
      (fun m : ℕ ↦ ((2 * m : ℕ) : ℝ)⁻¹ ^ 4) := by
    refine Asymptotics.isBigO_iff.2 ⟨1, eventually_atTop.2 ⟨1, fun m hm ↦ ?_⟩⟩
    have hm_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
    have hle : ((2 * m : ℕ) : ℝ)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]; right; exact_mod_cast (by omega : 1 ≤ 2 * m)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), one_mul, pow_succ]
    exact mul_le_of_le_one_right (by positivity) hle
  have hexp := isBigO_exp_quartic_of_log_expansion ht
    (isBigO_log_gamma_nat_half_ratio.trans hO4)
  have h2m_m : (fun m : ℕ ↦ ((2 * m : ℕ) : ℝ)⁻¹ ^ 4) =O[atTop] (fun m : ℕ ↦ (m : ℝ)⁻¹ ^ 4) := by
    refine Asymptotics.isBigO_iff.2 ⟨1, eventually_atTop.2 ⟨1, fun m _ ↦ ?_⟩⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), one_mul]
    push_cast
    rw [show (2 * (m : ℝ))⁻¹ ^ 4 = (1 / 16 : ℝ) * (m : ℝ)⁻¹ ^ 4 by ring]
    nlinarith [pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m : (0 : ℝ) ≤ m)) 4]
  refine (hexp.trans h2m_m).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hratio_pos : 0 < Real.Gamma ((m : ℝ) + 1 / 2) /
      (Real.Gamma (m : ℝ) * Real.sqrt (m : ℝ)) := by
    have h1 : 0 < Real.Gamma ((m : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
    have h2 : 0 < Real.Gamma (m : ℝ) := Real.Gamma_pos_of_pos hm_pos
    positivity
  rw [Real.exp_log hratio_pos]
  push_cast
  ring

private lemma chiRatio_even_eq {m : ℕ} (hm : 1 ≤ m) :
    Real.sqrt 2 * Real.Gamma ((((2 * m : ℕ) : ℝ) + 1) / 2) /
        (Real.Gamma (((2 * m : ℕ) : ℝ) / 2) * Real.sqrt ((2 * m : ℕ) : ℝ)) =
      Real.Gamma ((m : ℝ) + 1 / 2) / (Real.Gamma (m : ℝ) * Real.sqrt (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hnum : (((2 * m : ℕ) : ℝ) + 1) / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
  have hden : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
  have hsq : Real.sqrt ((2 * m : ℕ) : ℝ) = Real.sqrt 2 * Real.sqrt (m : ℝ) := by
    push_cast
    exact Real.sqrt_mul (by norm_num) (m : ℝ)
  rw [hnum, hden, hsq]
  have hsqrt2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hsqrt2]

private lemma chiRatio_odd_eq {m : ℕ} (hm : 1 ≤ m) :
    Real.sqrt 2 * Real.Gamma ((((2 * m + 1 : ℕ) : ℝ) + 1) / 2) /
        (Real.Gamma (((2 * m + 1 : ℕ) : ℝ) / 2) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) =
      Real.sqrt (1 - ((2 * m + 1 : ℕ) : ℝ)⁻¹) /
        (Real.Gamma ((m : ℝ) + 1 / 2) / (Real.Gamma (m : ℝ) * Real.sqrt (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hnum : (((2 * m + 1 : ℕ) : ℝ) + 1) / 2 = (m : ℝ) + 1 := by push_cast; ring
  have hden : ((2 * m + 1 : ℕ) : ℝ) / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
  have hG : Real.Gamma ((m : ℝ) + 1) = (m : ℝ) * Real.Gamma (m : ℝ) :=
    Real.Gamma_add_one hm_pos.ne'
  have h1sub : 1 - ((2 * m + 1 : ℕ) : ℝ)⁻¹ = 2 * (m : ℝ) / ((2 * m + 1 : ℕ) : ℝ) := by
    push_cast
    field_simp [(by positivity : 2 * (m : ℝ) + 1 ≠ 0)]
    ring
  have hsq : Real.sqrt (2 * (m : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) =
      Real.sqrt 2 * Real.sqrt (m : ℝ) / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
  rw [hnum, hden, hG, h1sub, hsq]
  have hGm : Real.Gamma (m : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hm_pos).ne'
  have hGmh : Real.Gamma ((m : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hsqm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
  have hsq2m1 : Real.sqrt ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hGm, hGmh, hsqm, hsq2m1]
  rw [Real.sq_sqrt hm_pos.le]

private lemma chiRatio_odd_isBigO :
    (fun m : ℕ ↦
      Real.sqrt 2 * Real.Gamma ((((2 * m + 1 : ℕ) : ℝ) + 1) / 2) /
          (Real.Gamma (((2 * m + 1 : ℕ) : ℝ) / 2) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) -
        (1 - 1 / (4 * ((2 * m + 1 : ℕ) : ℝ)) + 1 / (32 * ((2 * m + 1 : ℕ) : ℝ) ^ 2) +
          5 / (128 * ((2 * m + 1 : ℕ) : ℝ) ^ 3)))
      =O[atTop] (fun m : ℕ ↦ ((2 * m + 1 : ℕ) : ℝ)⁻¹ ^ 4) := by
  let t : ℕ → ℝ := fun m ↦ ((2 * m + 1 : ℕ) : ℝ)⁻¹
  let u : ℕ → ℝ := fun m ↦ Real.log (Real.sqrt 2 * Real.Gamma ((((2 * m + 1 : ℕ) : ℝ) + 1) / 2) /
    (Real.Gamma (((2 * m + 1 : ℕ) : ℝ) / 2) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)))
  have ht : Tendsto t atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
      ((tendsto_add_atTop_nat 1).comp (tendsto_id.const_mul_atTop' two_pos)))
  have hlog_sqrt : (fun m : ℕ ↦ (1 / 2 : ℝ) * Real.log (1 - t m) -
      (-(1 / 2 : ℝ) * t m - (1 / 4 : ℝ) * t m ^ 2 - (1 / 6 : ℝ) * t m ^ 3))
      =O[atTop] (fun m ↦ t m ^ 4) := by
    refine Asymptotics.isBigO_iff.2 ⟨1, eventually_atTop.2 ⟨1, fun m hm ↦ ?_⟩⟩
    have ht0 : 0 ≤ t m := by dsimp only [t]; positivity
    have ht1 : t m ≤ 1 / 2 := by
      dsimp only [t]
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ 2 * m + 1))
    have hbd := abs_log_one_sub_add_cubic_le ht0 ht1
    have hid : (1 / 2 : ℝ) * Real.log (1 - t m) -
        (-(1 / 2 : ℝ) * t m - (1 / 4 : ℝ) * t m ^ 2 - (1 / 6 : ℝ) * t m ^ 3) =
        (1 / 2 : ℝ) * (Real.log (1 - t m) + (t m + t m ^ 2 / 2 + t m ^ 3 / 3)) := by ring
    rw [hid, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_nonneg (pow_nonneg ht0 4), one_mul]
    linarith
  have hlog_even : (fun m : ℕ ↦
      Real.log (Real.Gamma ((m : ℝ) + 1 / 2) / (Real.Gamma (m : ℝ) * Real.sqrt (m : ℝ))) -
        (-(1 / 4 : ℝ) * (t m + t m ^ 2 + t m ^ 3) + (1 / 24 : ℝ) * t m ^ 3))
      =O[atTop] (fun m ↦ t m ^ 4) := by
    have h0 := isBigO_log_gamma_nat_half_ratio
    have ht4 : (fun m : ℕ ↦ ((2 * m : ℕ) : ℝ)⁻¹ ^ 5) =O[atTop] (fun m ↦ t m ^ 4) := by
      refine Asymptotics.isBigO_iff.2 ⟨8, eventually_atTop.2 ⟨1, fun m hm ↦ ?_⟩⟩
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have h2m_inv : ((2 * m : ℕ) : ℝ)⁻¹ ≤ 2 * t m := by
        dsimp only [t]
        push_cast
        have hle : 2 * (m : ℝ) + 1 ≤ 4 * (m : ℝ) := by
          linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm]
        rw [show 2 * (2 * (m : ℝ) + 1)⁻¹ = (2 * (m : ℝ) + 1)⁻¹ * 2 by ring,
          inv_eq_one_div, inv_eq_one_div, div_mul_eq_mul_div, one_mul,
          div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have h5_le : ((2 * m : ℕ) : ℝ)⁻¹ ^ 5 ≤ 16 * t m ^ 4 * ((2 * m : ℕ) : ℝ)⁻¹ := by
        have h4 := pow_le_pow_left₀ (by positivity) h2m_inv 4
        calc ((2 * m : ℕ) : ℝ)⁻¹ ^ 5 = ((2 * m : ℕ) : ℝ)⁻¹ ^ 4 * ((2 * m : ℕ) : ℝ)⁻¹ := by ring
          _ ≤ (2 * t m) ^ 4 * ((2 * m : ℕ) : ℝ)⁻¹ := by gcongr
          _ = 16 * t m ^ 4 * ((2 * m : ℕ) : ℝ)⁻¹ := by ring
      have h16_le : 16 * ((2 * m : ℕ) : ℝ)⁻¹ ≤ 8 := by
        have h2 : (2 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
          push_cast; linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm]
        have : ((2 * m : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
          rw [← one_div]
          exact one_div_le_one_div_of_le (by norm_num) h2
        linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity)]
      calc ((2 * m : ℕ) : ℝ)⁻¹ ^ 5 ≤ 16 * t m ^ 4 * ((2 * m : ℕ) : ℝ)⁻¹ := h5_le
        _ = 16 * ((2 * m : ℕ) : ℝ)⁻¹ * t m ^ 4 := by ring
        _ ≤ 8 * t m ^ 4 := by gcongr
    have halg : (fun m : ℕ ↦
        (-(1 / 4 : ℝ) * ((2 * m : ℕ) : ℝ)⁻¹ + (1 / 24 : ℝ) * ((2 * m : ℕ) : ℝ)⁻¹ ^ 3) -
          (-(1 / 4 : ℝ) * (t m + t m ^ 2 + t m ^ 3) + (1 / 24 : ℝ) * t m ^ 3))
        =O[atTop] (fun m ↦ t m ^ 4) := by
      refine Asymptotics.isBigO_iff.2 ⟨1, eventually_atTop.2 ⟨1, fun m hm ↦ ?_⟩⟩
      have ht_pos : 0 < t m := by dsimp only [t]; positivity
      have ht_le : t m ≤ 1 / 3 := by
        dsimp only [t]
        rw [← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 3 ≤ 2 * m + 1))
      have h1mt : 2 / 3 ≤ 1 - t m := by linarith
      have h2m_t : ((2 * m : ℕ) : ℝ)⁻¹ = t m / (1 - t m) := by
        dsimp only [t]; push_cast
        field_simp [(by positivity : 2 * (m : ℝ) ≠ 0), (by positivity : 2 * (m : ℝ) + 1 ≠ 0)]
        ring
      have hdiff1 : t m / (1 - t m) - (t m + t m ^ 2 + t m ^ 3) = t m ^ 4 / (1 - t m) := by
        field_simp [(by linarith : 1 - t m ≠ 0)]; ring
      have hdiff3 : (t m / (1 - t m)) ^ 3 - t m ^ 3 =
          t m ^ 4 * (3 - 3 * t m + t m ^ 2) / (1 - t m) ^ 3 := by
        field_simp [(by linarith : 1 - t m ≠ 0)]; ring
      have hrew : (-(1 / 4 : ℝ) * ((2 * m : ℕ) : ℝ)⁻¹ + (1 / 24 : ℝ) * ((2 * m : ℕ) : ℝ)⁻¹ ^ 3) -
          (-(1 / 4 : ℝ) * (t m + t m ^ 2 + t m ^ 3) + (1 / 24 : ℝ) * t m ^ 3) =
          t m ^ 4 * (-(1 / 4) / (1 - t m) + (1 / 24) * (3 - 3 * t m + t m ^ 2) /
            (1 - t m) ^ 3) := by
        rw [h2m_t]
        calc -(1 / 4 : ℝ) * (t m / (1 - t m)) + (1 / 24 : ℝ) * (t m / (1 - t m)) ^ 3 -
              (-(1 / 4 : ℝ) * (t m + t m ^ 2 + t m ^ 3) + (1 / 24 : ℝ) * t m ^ 3)
            = -(1 / 4 : ℝ) * (t m / (1 - t m) - (t m + t m ^ 2 + t m ^ 3)) +
                (1 / 24 : ℝ) * ((t m / (1 - t m)) ^ 3 - t m ^ 3) := by ring
          _ = -(1 / 4 : ℝ) * (t m ^ 4 / (1 - t m)) +
                (1 / 24 : ℝ) * (t m ^ 4 * (3 - 3 * t m + t m ^ 2) / (1 - t m) ^ 3) := by
                rw [hdiff1, hdiff3]
          _ = t m ^ 4 * (-(1 / 4) / (1 - t m) +
                (1 / 24) * (3 - 3 * t m + t m ^ 2) / (1 - t m) ^ 3) := by ring
      have hc1 : (1 / 4 : ℝ) / (1 - t m) ≤ 3 / 8 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hc1' : -(3 / 8 : ℝ) ≤ -(1 / 4 : ℝ) / (1 - t m) ∧ -(1 / 4 : ℝ) / (1 - t m) ≤ 0 := by
        have hpos : 0 ≤ (1 / 4 : ℝ) / (1 - t m) := div_nonneg (by norm_num) (by linarith)
        rw [neg_div]
        constructor <;> linarith
      have hc2 : (1 / 24 : ℝ) * (3 - 3 * t m + t m ^ 2) / (1 - t m) ^ 3 ≤ 1 / 2 := by
        have hnum : (1 / 24 : ℝ) * (3 - 3 * t m + t m ^ 2) ≤ 1 / 8 := by nlinarith
        have hden : (8 / 27 : ℝ) ≤ (1 - t m) ^ 3 := by
          have : (2 / 3 : ℝ) ^ 3 ≤ (1 - t m) ^ 3 :=
            pow_le_pow_left₀ (by norm_num) h1mt 3
          linarith
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hc3 : 0 ≤ (1 / 24 : ℝ) * (3 - 3 * t m + t m ^ 2) / (1 - t m) ^ 3 := by
        have : 0 ≤ 3 - 3 * t m + t m ^ 2 := by nlinarith
        exact div_nonneg (mul_nonneg (by norm_num) this) (pow_nonneg (by linarith) 3)
      have habs : |-(1 / 4 : ℝ) / (1 - t m) +
          (1 / 24 : ℝ) * (3 - 3 * t m + t m ^ 2) / (1 - t m) ^ 3| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hc1'.1, hc1'.2]
      rw [hrew, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, one_mul, mul_comm (|t m ^ 4|)]
      exact mul_le_of_le_one_left (abs_nonneg _) habs
    simpa only [sub_add_sub_cancel] using (h0.trans ht4).add halg
  have hu_O : (fun m : ℕ ↦ u m - (-(1 / 4 : ℝ) * t m + (1 / 24 : ℝ) * t m ^ 3))
      =O[atTop] (fun m ↦ t m ^ 4) := by
    have hdiff := hlog_sqrt.sub hlog_even
    refine hdiff.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hratio_pos : 0 < Real.Gamma ((m : ℝ) + 1 / 2) /
        (Real.Gamma (m : ℝ) * Real.sqrt (m : ℝ)) := by
      have h1 : 0 < Real.Gamma ((m : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
      have h2 : 0 < Real.Gamma (m : ℝ) := Real.Gamma_pos_of_pos hm_pos
      positivity
    have h1mt_pos : 0 < 1 - t m := by
      dsimp only [t]
      have : ((2 * m + 1 : ℕ) : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by
        exact_mod_cast (by omega : 1 < 2 * m + 1))
      linarith
    have hu_eq : u m = (1 / 2 : ℝ) * Real.log (1 - t m) -
        Real.log (Real.Gamma ((m : ℝ) + 1 / 2) / (Real.Gamma (m : ℝ) * Real.sqrt (m : ℝ))) := by
      dsimp only [u]
      rw [chiRatio_odd_eq hm, Real.log_div (Real.sqrt_pos.mpr h1mt_pos).ne' hratio_pos.ne',
        Real.log_sqrt h1mt_pos.le]
      ring
    rw [hu_eq]
    ring
  have hexp := isBigO_exp_quartic_of_log_expansion ht hu_O
  refine hexp.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hpos : 0 < Real.sqrt 2 * Real.Gamma ((((2 * m + 1 : ℕ) : ℝ) + 1) / 2) /
      (Real.Gamma (((2 * m + 1 : ℕ) : ℝ) / 2) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) := by
    have h1 : 0 < Real.Gamma ((((2 * m + 1 : ℕ) : ℝ) + 1) / 2) :=
      Real.Gamma_pos_of_pos (by positivity)
    have h2 : 0 < Real.Gamma (((2 * m + 1 : ℕ) : ℝ) / 2) :=
      Real.Gamma_pos_of_pos (by positivity)
    positivity
  dsimp only [u, t]
  rw [Real.exp_log hpos]
  ring

/-- Four-term `O(d⁻⁴)` asymptotic expansion for the normalized chi mean ratio:
`√2 Γ((d+1)/2) / (Γ(d/2) √d) = 1 - 1/(4d) + 1/(32d²) + 5/(128d³) + O(d⁻⁴)`. -/
theorem chiRatioAsymptoticExpansion :
    (fun d : ℕ ↦
      (Real.sqrt 2 * Real.Gamma (((d : ℝ) + 1) / 2) /
          (Real.Gamma ((d : ℝ) / 2) * Real.sqrt (d : ℝ))) -
        (1 - 1 / (4 * (d : ℝ)) + 1 / (32 * (d : ℝ) ^ 2) + 5 / (128 * (d : ℝ) ^ 3)))
      =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ)⁻¹ ^ 4) := by
  have heven_pre : (fun m : ℕ ↦
      Real.sqrt 2 * Real.Gamma ((((2 * m : ℕ) : ℝ) + 1) / 2) /
          (Real.Gamma (((2 * m : ℕ) : ℝ) / 2) * Real.sqrt ((2 * m : ℕ) : ℝ)) -
        (1 - 1 / (4 * ((2 * m : ℕ) : ℝ)) + 1 / (32 * ((2 * m : ℕ) : ℝ) ^ 2) +
          5 / (128 * ((2 * m : ℕ) : ℝ) ^ 3)))
      =O[atTop] (fun m : ℕ ↦ ((2 * m : ℕ) : ℝ)⁻¹ ^ 4) := by
    have hm_rel : (fun m : ℕ ↦ (m : ℝ)⁻¹ ^ 4) =O[atTop]
        (fun m : ℕ ↦ ((2 * m : ℕ) : ℝ)⁻¹ ^ 4) := by
      refine Asymptotics.isBigO_iff.2 ⟨16, eventually_atTop.2 ⟨1, fun m _ ↦ ?_⟩⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity)]
      push_cast
      rw [show (2 * (m : ℝ))⁻¹ ^ 4 = (1 / 16 : ℝ) * (m : ℝ)⁻¹ ^ 4 by ring]
      linarith
    refine (isBigO_gamma_nat_half_ratio.trans hm_rel).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [chiRatio_even_eq hm]
    push_cast
    ring
  obtain ⟨Ce, hCe⟩ := Asymptotics.isBigO_iff.1 heven_pre
  rw [eventually_atTop] at hCe
  obtain ⟨Me, hMe⟩ := hCe
  obtain ⟨Co, hCo⟩ := Asymptotics.isBigO_iff.1 chiRatio_odd_isBigO
  rw [eventually_atTop] at hCo
  obtain ⟨Mo, hMo⟩ := hCo
  refine Asymptotics.isBigO_iff.2 ⟨max Ce Co, eventually_atTop.2 ⟨max (2 * Me) (2 * Mo + 1),
    fun d hd ↦ ?_⟩⟩
  rcases Nat.even_or_odd' d with ⟨m, rfl | rfl⟩
  · have hm : Me ≤ m := by omega
    have hbd := hMe m hm
    exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have hm : Mo ≤ m := by omega
    have hbd := hMo m hm
    exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Four-term `O(d⁻⁴)` asymptotic expansion for the normalized expected Euclidean norm of a
`d`-dimensional standard Gaussian vector. -/
theorem isBigO_integral_norm_stdGaussian_div_sqrt :
    (fun d : ℕ ↦
      (∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) /
          Real.sqrt (d : ℝ) -
        (1 - 1 / (4 * (d : ℝ)) + 1 / (32 * (d : ℝ) ^ 2) + 5 / (128 * (d : ℝ) ^ 3)))
      =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ)⁻¹ ^ 4) := by
  refine chiRatioAsymptoticExpansion.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hfin : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]; exact lt_of_lt_of_le zero_lt_one hd
  rw [integral_norm_stdGaussian_eq hfin, finrank_euclideanSpace_fin, div_div]

/-- `O(d⁻¹)` rate for the normalized expected Gaussian norm `E[‖g‖] / √d - 1`. -/
theorem isBigO_integral_norm_stdGaussian_div_sqrt_sub_one :
    (fun d : ℕ ↦
      (∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) /
        Real.sqrt (d : ℝ) - 1)
      =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ)⁻¹) := by
  have h1 : (fun d : ℕ ↦ (d : ℝ)⁻¹ ^ 4) =O[atTop] (fun d : ℕ ↦ (d : ℝ)⁻¹) := by
    refine Asymptotics.isBigO_iff.2 ⟨1, eventually_atTop.2 ⟨1, fun d hd ↦ ?_⟩⟩
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hinv : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), one_mul, show (d : ℝ)⁻¹ ^ 4 = (d : ℝ)⁻¹ * (d : ℝ)⁻¹ ^ 3
      by ring]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hinv)
  have h2 : (fun d : ℕ ↦ -(1 / (4 * (d : ℝ))) + 1 / (32 * (d : ℝ) ^ 2) + 5 / (128 * (d : ℝ) ^ 3))
      =O[atTop] (fun d : ℕ ↦ (d : ℝ)⁻¹) := by
    refine Asymptotics.isBigO_iff.2 ⟨1, eventually_atTop.2 ⟨1, fun d hd ↦ ?_⟩⟩
    have hinv : 0 ≤ (d : ℝ)⁻¹ ∧ (d : ℝ)⁻¹ ≤ 1 :=
      ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast hd)⟩
    have hid : -(1 / (4 * (d : ℝ))) + 1 / (32 * (d : ℝ) ^ 2) + 5 / (128 * (d : ℝ) ^ 3) =
        (d : ℝ)⁻¹ * (-(1 / 4) + 1 / 32 * (d : ℝ)⁻¹ + 5 / 128 * (d : ℝ)⁻¹ ^ 2) := by ring
    have hcoeff : |-(1 / 4 : ℝ) + 1 / 32 * (d : ℝ)⁻¹ + 5 / 128 * (d : ℝ)⁻¹ ^ 2| ≤ 1 := by
      have hsq : (d : ℝ)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ hinv.1 hinv.2
      rw [abs_le]; constructor <;> nlinarith
    rw [hid, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, one_mul, mul_comm (|(d : ℝ)⁻¹|)]
    exact mul_le_of_le_one_left (abs_nonneg _) hcoeff
  have hsum := (isBigO_integral_norm_stdGaussian_div_sqrt.trans h1).add h2
  refine hsum.congr' ?_ EventuallyEq.rfl
  exact Eventually.of_forall fun d ↦ by ring

/-- `O(d⁻¹)` rate for the centered radial expectation `E[‖g‖ / √d - 1]`. -/
theorem isBigO_integral_norm_div_sqrt_sub_one_stdGaussian :
    (fun d : ℕ ↦
      ∫ x : EuclideanSpace ℝ (Fin d), (‖x‖ / Real.sqrt (d : ℝ) - 1)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))))
      =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ)⁻¹) := by
  refine isBigO_integral_norm_stdGaussian_div_sqrt_sub_one.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hfin : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]; exact lt_of_lt_of_le zero_lt_one hd
  have hid := integral_norm_div_sqrt_sub_one_stdGaussian hfin
  have hnorm := integral_norm_stdGaussian_eq hfin
  simp only [finrank_euclideanSpace_fin] at hid hnorm
  rw [hid, hnorm, div_div]

/-- Four-term `O(d⁻⁴)` asymptotic expansion for the expected squared radial deviation
`E[(‖g‖ / √d - 1)²] = 1/(2d) - 1/(16d²) - 5/(64d³) + O(d⁻⁴)`. -/
theorem isBigO_integral_sq_norm_div_sqrt_sub_one_series :
    (fun d : ℕ ↦
      (∫ x : EuclideanSpace ℝ (Fin d), (‖x‖ / Real.sqrt (d : ℝ) - 1) ^ 2
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) -
        (1 / (2 * (d : ℝ)) - 1 / (16 * (d : ℝ) ^ 2) - 5 / (64 * (d : ℝ) ^ 3)))
      =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ)⁻¹ ^ 4) := by
  have hmul := isBigO_integral_norm_stdGaussian_div_sqrt.const_mul_left (-2)
  refine hmul.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hfin : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]; exact lt_of_lt_of_le zero_lt_one hd
  have hid := integral_sq_norm_div_sqrt_sub_one_stdGaussian hfin
  simp only [finrank_euclideanSpace_fin] at hid
  rw [hid]
  ring

/-- `O(d⁻¹)` rate for the expected squared radial deviation `E[(‖g‖ / √d - 1)²]`. -/
theorem isBigO_integral_sq_norm_div_sqrt_sub_one :
    (fun d : ℕ ↦
      ∫ x : EuclideanSpace ℝ (Fin d), (‖x‖ / Real.sqrt (d : ℝ) - 1) ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))))
      =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ)⁻¹) := by
  have hmul := isBigO_integral_norm_stdGaussian_div_sqrt_sub_one.const_mul_left (-2)
  refine hmul.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hfin : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]; exact lt_of_lt_of_le zero_lt_one hd
  have hid := integral_sq_norm_div_sqrt_sub_one_stdGaussian hfin
  simp only [finrank_euclideanSpace_fin] at hid
  rw [hid]
  ring

end ChiAsymptotics

/-! ### Small-dimension exact witnesses -/

section Witnesses

/-- Exact expected Euclidean norm of a `1`-dimensional standard Gaussian: `√(2 / π)`. -/
theorem integral_norm_stdGaussian_fin_one :
    ∫ x : EuclideanSpace ℝ (Fin 1), ‖x‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin 1))) =
      Real.sqrt (2 / Real.pi) := by
  have hfin : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [finrank_euclideanSpace_fin]; exact Nat.zero_lt_one
  rw [integral_norm_stdGaussian_eq hfin, finrank_euclideanSpace_fin, Real.sqrt_div (by norm_num)]
  norm_num [Real.Gamma_one, Real.Gamma_one_half_eq]

/-- Exact expected Euclidean norm of a `2`-dimensional standard Gaussian: `√(π / 2)`. -/
theorem integral_norm_stdGaussian_fin_two :
    ∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) =
      Real.sqrt (Real.pi / 2) := by
  have hfin : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  rw [integral_norm_stdGaussian_eq hfin, finrank_euclideanSpace_fin]
  norm_num [Real.Gamma_one]
  rw [show ((3 : ℝ) / 2) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hsq2]
  linarith [h2]

end Witnesses

end ProbabilityTheory
