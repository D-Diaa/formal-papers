module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Rademacher.Basic

import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Moments.Basic

/-!
# Squared Sub-Gaussian Moment-Generating Function Bounds

Reusable moment-generating function (MGF) and exponential-integrability bounds for squares of
sub-Gaussian random variables (`ProbabilityTheory.HasSubgaussianMGF`), covering:

1. **General unnormalized squared sub-Gaussian MGF bounds**: Gaussian decoupling (Tonelli against
   `gaussianReal 0 1`) establishes `ENNReal` `lintegral`, `Integrable`, Bochner `integral`, `mgf`,
   and `cgf` bounds for `exp (u * X ^ 2)` whenever `0 ≤ u` and `2 * c * u < 1`, holding uniformly
   even for `c = 0` or `μ = 0`.
2. **Normalized scale, half-scale Orlicz, and centered sub-gamma bounds**: for `c > 0`, the
   normalized bound `∫ exp (s * X ^ 2 / (2 * c)) ≤ 1 / √(1 - s)` (`0 ≤ s < 1`), the `s = 1 / 2`
   Orlicz-type bound `∫ exp (X ^ 2 / (4 * c)) ≤ √2`, and the centered sub-gamma MGF bound
   `∫ exp (u * (X ^ 2 - c)) ≤ exp (c ^ 2 * u ^ 2 / (1 - 2 * c * u))` (`2 * c * u < 1`) with its
   quadratic `exp (2 * c ^ 2 * u ^ 2)` regime (`4 * c * u ≤ 1`).
3. **Independent sums of squares**: exponential integrability and product MGF bounds for
   `∑ i ∈ s, X i ^ 2` and `∑ i ∈ s, (X i ^ 2 - c i)` under `ProbabilityTheory.iIndepFun`, plus
   constant-proxy specializations.
4. **Concrete examples and sharpness**: exact equality attainment on `(ℝ, gaussianReal 0 1, id)`
   for `u < 1 / 2`, non-integrability at the boundary `u = 1 / 2`, variance-proxy sharpness `v ≤ c`
   on `gaussianReal 0 v`, strict separation and `u = 1 / 2` integrability on
   `TauCeti.Probability.rademacherMeasure`, and universal failure of `exp (u * x ^ 2)`
   integrability (`u > 0`) under `expMeasure 1`.

## Main declarations

* `ProbabilityTheory.HasSubgaussianMGF.lintegral_exp_mul_sq_le`,
  `ProbabilityTheory.HasSubgaussianMGF.integrable_exp_mul_sq_of_nonneg`,
  `ProbabilityTheory.HasSubgaussianMGF.integrable_exp_mul_sq_of_lt`,
  `ProbabilityTheory.HasSubgaussianMGF.integral_exp_mul_sq_le_inv_sqrt`,
  `ProbabilityTheory.HasSubgaussianMGF.mgf_sq_le`,
  `ProbabilityTheory.HasSubgaussianMGF.cgf_sq_le`.
* `ProbabilityTheory.HasSubgaussianMGF.integrable_exp_sq_div`,
  `ProbabilityTheory.HasSubgaussianMGF.integral_exp_sq_div_le`,
  `ProbabilityTheory.HasSubgaussianMGF.integrable_exp_two_mul_sub_one_sq_div`,
  `ProbabilityTheory.HasSubgaussianMGF.integral_exp_two_mul_sub_one_sq_div_le`,
  `ProbabilityTheory.HasSubgaussianMGF.integrable_exp_sq_div_four_mul_of_pos`,
  `ProbabilityTheory.HasSubgaussianMGF.integral_exp_sq_div_four_mul_le_sqrt_two`,
  `ProbabilityTheory.HasSubgaussianMGF.integrable_exp_mul_sq_sub`,
  `ProbabilityTheory.HasSubgaussianMGF.integral_exp_mul_sq_sub_le`,
  `ProbabilityTheory.HasSubgaussianMGF.integral_exp_mul_sq_sub_le_exp_two_mul`.
* `ProbabilityTheory.iIndepFun.integrable_exp_mul_sum_sq`,
  `ProbabilityTheory.iIndepFun.integral_exp_mul_sum_sq_le`,
  `ProbabilityTheory.iIndepFun.integral_exp_mul_sum_sq_le_const`,
  `ProbabilityTheory.iIndepFun.integral_exp_mul_sum_sq_sub_le`,
  `ProbabilityTheory.iIndepFun.integral_exp_mul_sum_sq_sub_le_const`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_sq_ge_le`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_sq_gt_le`.
* `ProbabilityTheory.integrable_exp_mul_sq_gaussianReal_iff`,
  `ProbabilityTheory.not_integrable_exp_half_mul_sq_gaussianReal`,
  `ProbabilityTheory.integral_exp_mul_sq_gaussianReal_eq`,
  `ProbabilityTheory.le_of_hasSubgaussianMGF_id_gaussianReal`,
  `ProbabilityTheory.integral_exp_mul_sq_rademacherMeasure`,
  `ProbabilityTheory.integral_exp_sq_div_four_rademacherMeasure_lt`,
  `ProbabilityTheory.not_integrable_exp_mul_sq_expMeasure`,
  `ProbabilityTheory.not_hasSubgaussianMGF_id_expMeasure`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Squared Sub-Gaussian Exponential Integrability and MGF Bounds -/

namespace HasSubgaussianMGF

section Unnormalized

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {c : ℝ≥0}

private lemma isFiniteMeasure_of_has (h : HasSubgaussianMGF X c μ) : IsFiniteMeasure μ :=
  (integrable_const_iff_isFiniteMeasure (c := (1 : ℝ)) one_ne_zero).mp
    (by simpa using h.integrable_exp_mul 0)

private lemma rpow_neg_half_eq_one_div_sqrt {a : ℝ} (ha : 0 < a) :
    a ^ (-1 / 2 : ℝ) = 1 / Real.sqrt a := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg ha.le,
    ← Real.sqrt_eq_rpow, one_div]

/-- **Squared sub-Gaussian `lintegral` MGF bound**: if `X` has a `c`-sub-Gaussian MGF under `μ`,
then for every `u ≥ 0` with `2 * c * u < 1`,
`∫⁻ ω, ENNReal.ofReal (Real.exp (u * X ω ^ 2)) ∂μ ≤ ENNReal.ofReal (1 / √(1 - 2 * c * u))`.
Holds without `[IsProbabilityMeasure μ]`, including when `c = 0` or `μ = 0`. -/
theorem lintegral_exp_mul_sq_le (h : HasSubgaussianMGF X c μ) {u : ℝ} (hu : 0 ≤ u)
    (hcu : 2 * (c : ℝ) * u < 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (u * X ω ^ 2)) ∂μ ≤
      ENNReal.ofReal (1 / Real.sqrt (1 - 2 * (c : ℝ) * u)) := by
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_of_has h
  let γ : Measure ℝ := gaussianReal 0 1
  have hlin (ω : Ω) : ENNReal.ofReal (Real.exp (u * X ω ^ 2)) =
      ∫⁻ g, ENNReal.ofReal (Real.exp ((Real.sqrt (2 * u) * g) * X ω)) ∂γ := by
    have hmgf := congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (Real.sqrt (2 * u) * X ω)
    simp only [zero_mul, zero_add, NNReal.coe_one, one_mul, mul_pow,
      Real.sq_sqrt (mul_nonneg zero_le_two hu)] at hmgf
    rw [show u * X ω ^ 2 = 2 * u * X ω ^ 2 / 2 by ring, ← hmgf, mgf,
      ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal _)
        (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact lintegral_congr fun _ ↦ by congr 2; ring
  have hmeas : AEMeasurable
      (fun p : Ω × ℝ ↦ ENNReal.ofReal (Real.exp ((Real.sqrt (2 * u) * p.2) * X p.1)))
      (μ.prod γ) := by
    have h1 := h.aemeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := γ))
    exact (((measurable_const.mul measurable_snd).aemeasurable.mul h1).exp).ennreal_ofReal
  have hint_g : Integrable (fun g : ℝ ↦ Real.exp (((c : ℝ) * u) * g ^ 2)) γ := by
    have h1 := (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff
      ((c : ℝ) * u) 1).mpr (by linarith)
    simp only [integrableExpSet, Set.mem_ofPred_eq, one_mul] at h1
    exact h1.congr (.of_forall fun g ↦ by ring_nf)
  have hmgf_g : ∫ g : ℝ, Real.exp (((c : ℝ) * u) * g ^ 2) ∂γ =
      1 / Real.sqrt (1 - 2 * (c : ℝ) * u) := by
    have h1 := TauCeti.Probability.mgf_mul_sq_gaussianReal (w := (c : ℝ) * u) (t := 1)
      (by linarith)
    simp only [mgf, one_mul, ← mul_assoc] at h1
    rw [h1, show 2 * 1 * (c : ℝ) * u = 2 * (c : ℝ) * u by ring]
    exact rpow_neg_half_eq_one_div_sqrt (sub_pos.mpr hcu)
  calc
    ∫⁻ ω, ENNReal.ofReal (Real.exp (u * X ω ^ 2)) ∂μ
        = ∫⁻ ω, ∫⁻ g, ENNReal.ofReal (Real.exp ((Real.sqrt (2 * u) * g) * X ω)) ∂γ ∂μ :=
          lintegral_congr hlin
    _ = ∫⁻ g, ∫⁻ ω, ENNReal.ofReal (Real.exp ((Real.sqrt (2 * u) * g) * X ω)) ∂μ ∂γ :=
          lintegral_lintegral_swap hmeas
    _ ≤ ∫⁻ g, ENNReal.ofReal (Real.exp (((c : ℝ) * u) * g ^ 2)) ∂γ := lintegral_mono fun g ↦ by
          rw [← ofReal_integral_eq_lintegral_ofReal (h.integrable_exp_mul (Real.sqrt (2 * u) * g))
            (.of_forall fun _ ↦ (Real.exp_pos _).le)]
          refine ENNReal.ofReal_le_ofReal ((h.mgf_le (Real.sqrt (2 * u) * g)).trans_eq ?_)
          congr 1
          rw [mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two hu)]
          ring
    _ = ENNReal.ofReal (1 / Real.sqrt (1 - 2 * (c : ℝ) * u)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint_g (.of_forall fun _ ↦ (Real.exp_pos _).le),
            hmgf_g]

/-- **Exponential integrability of squared sub-Gaussian variables**: if `X` has a `c`-sub-Gaussian
MGF under `μ`, then `exp (u * X ^ 2)` is `μ`-integrable for every `u ≥ 0` with `2 * c * u < 1`. -/
theorem integrable_exp_mul_sq_of_nonneg (h : HasSubgaussianMGF X c μ) {u : ℝ} (hu : 0 ≤ u)
    (hcu : 2 * (c : ℝ) * u < 1) :
    Integrable (fun ω ↦ Real.exp (u * X ω ^ 2)) μ := by
  refine ⟨((h.aemeasurable.pow_const 2).const_mul u).exp.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)]
  exact (h.lintegral_exp_mul_sq_le hu hcu).trans_lt ENNReal.ofReal_lt_top

/-- **Full half-line exponential integrability of squared sub-Gaussian variables**: if `X` has a
`c`-sub-Gaussian MGF under `μ`, then `exp (u * X ^ 2)` is `μ`-integrable for every real `u`
satisfying `2 * c * u < 1` (including negative `u`). -/
theorem integrable_exp_mul_sq_of_lt (h : HasSubgaussianMGF X c μ) {u : ℝ}
    (hcu : 2 * (c : ℝ) * u < 1) :
    Integrable (fun ω ↦ Real.exp (u * X ω ^ 2)) μ := by
  rcases le_total 0 u with hu | hu
  · exact h.integrable_exp_mul_sq_of_nonneg hu hcu
  · have hfin : IsFiniteMeasure μ := isFiniteMeasure_of_has h
    refine Integrable.of_mem_Icc 0 1 ((h.aemeasurable.pow_const 2).const_mul u).exp ?_
    filter_upwards with ω
    exact ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hu (sq_nonneg _))⟩

/-- **Squared sub-Gaussian exponential expectation bound**: if `X` has a `c`-sub-Gaussian MGF
under `μ`, then for every `u ≥ 0` with `2 * c * u < 1`,
`∫ ω, Real.exp (u * X ω ^ 2) ∂μ ≤ 1 / √(1 - 2 * c * u)`. -/
theorem integral_exp_mul_sq_le_inv_sqrt (h : HasSubgaussianMGF X c μ) {u : ℝ} (hu : 0 ≤ u)
    (hcu : 2 * (c : ℝ) * u < 1) :
    ∫ ω, Real.exp (u * X ω ^ 2) ∂μ ≤ 1 / Real.sqrt (1 - 2 * (c : ℝ) * u) := by
  have hpos : 0 ≤ 1 / Real.sqrt (1 - 2 * (c : ℝ) * u) := by positivity
  refine (ENNReal.ofReal_le_ofReal_iff hpos).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal (h.integrable_exp_mul_sq_of_nonneg hu hcu)
    (.of_forall fun _ ↦ (Real.exp_pos _).le)]
  exact h.lintegral_exp_mul_sq_le hu hcu

/-- **Squared sub-Gaussian MGF bound**: `mgf (fun ω ↦ X ω ^ 2) μ u ≤ 1 / √(1 - 2 * c * u)` for
every `u ≥ 0` with `2 * c * u < 1`. -/
theorem mgf_sq_le (h : HasSubgaussianMGF X c μ) {u : ℝ} (hu : 0 ≤ u)
    (hcu : 2 * (c : ℝ) * u < 1) :
    mgf (fun ω ↦ X ω ^ 2) μ u ≤ 1 / Real.sqrt (1 - 2 * (c : ℝ) * u) :=
  h.integral_exp_mul_sq_le_inv_sqrt hu hcu

/-- **Squared sub-Gaussian CGF bound**: `cgf (fun ω ↦ X ω ^ 2) μ u ≤ -(1 / 2) * log (1 - 2 * c * u)`
for every `u ≥ 0` with `2 * c * u < 1`. -/
theorem cgf_sq_le (h : HasSubgaussianMGF X c μ) {u : ℝ} (hu : 0 ≤ u)
    (hcu : 2 * (c : ℝ) * u < 1) :
    cgf (fun ω ↦ X ω ^ 2) μ u ≤ -(1 / 2 : ℝ) * Real.log (1 - 2 * (c : ℝ) * u) := by
  have hsub : 0 < 1 - 2 * (c : ℝ) * u := sub_pos.mpr hcu
  have hlog : Real.log (1 / Real.sqrt (1 - 2 * (c : ℝ) * u)) =
      -(1 / 2 : ℝ) * Real.log (1 - 2 * (c : ℝ) * u) := by
    rw [one_div, Real.log_inv, Real.log_sqrt hsub.le]
    ring
  rw [← hlog, cgf]
  by_cases hμ : μ = 0
  · simp only [hμ, mgf_zero_measure, Pi.zero_apply, Real.log_zero]
    rw [hlog]
    have hle1 : 1 - 2 * (c : ℝ) * u ≤ 1 := by
      have : 0 ≤ 2 * (c : ℝ) * u := by positivity
      linarith
    have hlog_nonpos : Real.log (1 - 2 * (c : ℝ) * u) ≤ 0 := Real.log_nonpos hsub.le hle1
    nlinarith
  · exact Real.log_le_log (mgf_pos' hμ (h.integrable_exp_mul_sq_of_nonneg hu hcu))
      (h.mgf_sq_le hu hcu)

end Unnormalized

/-! ### 2. Normalized Scale, Half-Scale Orlicz, and Centered Sub-Gamma MGF Bounds -/

section NormalizedAndCentered

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {c : ℝ≥0}

/-- **Normalized squared sub-Gaussian integrability**: when `c > 0`, `exp (s * X ^ 2 / (2 * c))`
is `μ`-integrable for all `s ∈ [0, 1)`. -/
theorem integrable_exp_sq_div (h : HasSubgaussianMGF X c μ) (hc : 0 < c) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s < 1) :
    Integrable (fun ω ↦ Real.exp (s * X ω ^ 2 / (2 * (c : ℝ)))) μ := by
  have hc' : (0 : ℝ) < c := mod_cast hc
  have hu : 0 ≤ s / (2 * (c : ℝ)) := div_nonneg hs0 (by positivity)
  have hcu : 2 * (c : ℝ) * (s / (2 * (c : ℝ))) < 1 := by
    rw [mul_div_cancel₀ _ (by positivity)]
    exact hs1
  simpa [mul_div_assoc, div_mul_eq_mul_div] using h.integrable_exp_mul_sq_of_nonneg hu hcu

/-- **Normalized squared sub-Gaussian MGF bound**: when `c > 0`, for all `s ∈ [0, 1)`,
`∫ ω, Real.exp (s * X ω ^ 2 / (2 * c)) ∂μ ≤ 1 / √(1 - s)`. -/
theorem integral_exp_sq_div_le (h : HasSubgaussianMGF X c μ) (hc : 0 < c) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s < 1) :
    ∫ ω, Real.exp (s * X ω ^ 2 / (2 * (c : ℝ))) ∂μ ≤ 1 / Real.sqrt (1 - s) := by
  have hc' : (0 : ℝ) < c := mod_cast hc
  have hu : 0 ≤ s / (2 * (c : ℝ)) := div_nonneg hs0 (by positivity)
  have hcu : 2 * (c : ℝ) * (s / (2 * (c : ℝ))) < 1 := by
    rw [mul_div_cancel₀ _ (by positivity)]
    exact hs1
  have hbound := h.integral_exp_mul_sq_le_inv_sqrt hu hcu
  rw [mul_div_cancel₀ _ (by positivity)] at hbound
  simpa [mul_div_assoc, div_mul_eq_mul_div] using hbound

/-- **Finite-sample Wainwright squared sub-Gaussian integrability**: when `c > 0` and `1 ≤ n`,
`exp ((2 * n - 1) * X ^ 2 / (4 * n * c))` is `μ`-integrable. -/
theorem integrable_exp_two_mul_sub_one_sq_div (h : HasSubgaussianMGF X c μ) (hc : 0 < c) {n : ℕ}
    (hn : 1 ≤ n) :
    Integrable (fun ω ↦ Real.exp ((2 * (n : ℝ) - 1) * X ω ^ 2 / (4 * (n : ℝ) * (c : ℝ)))) μ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hs0 : 0 ≤ (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) :=
    div_nonneg (by linarith) (by positivity)
  have hs1 : (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have h1 := h.integrable_exp_sq_div hc hs0 hs1
  refine h1.congr (.of_forall fun ω ↦ congrArg Real.exp ?_)
  field_simp [hn_pos.ne']
  ring

/-- **Finite-sample Wainwright squared sub-Gaussian MGF bound**: when `c > 0` and `1 ≤ n`,
`∫ ω, Real.exp ((2 * n - 1) * X ω ^ 2 / (4 * n * c)) ∂μ ≤ √(2 * n)`. -/
theorem integral_exp_two_mul_sub_one_sq_div_le (h : HasSubgaussianMGF X c μ) (hc : 0 < c) {n : ℕ}
    (hn : 1 ≤ n) :
    ∫ ω, Real.exp ((2 * (n : ℝ) - 1) * X ω ^ 2 / (4 * (n : ℝ) * (c : ℝ))) ∂μ ≤
      Real.sqrt (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hs0 : 0 ≤ (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) :=
    div_nonneg (by linarith) (by positivity)
  have hs1 : (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have h1 := h.integral_exp_sq_div_le hc hs0 hs1
  have heq :
      (fun ω ↦ Real.exp (((2 * (n : ℝ) - 1) / (2 * (n : ℝ))) * X ω ^ 2 / (2 * (c : ℝ)))) =
        fun ω ↦ Real.exp ((2 * (n : ℝ) - 1) * X ω ^ 2 / (4 * (n : ℝ) * (c : ℝ))) := by
    ext ω
    congr 1
    field_simp [hn_pos.ne']
    ring
  have hrhs : 1 / Real.sqrt (1 - (2 * (n : ℝ) - 1) / (2 * (n : ℝ))) = Real.sqrt (2 * (n : ℝ)) := by
    rw [show 1 - (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) = (2 * (n : ℝ))⁻¹ by
        field_simp [hn_pos.ne']; ring,
      Real.sqrt_inv, one_div, inv_inv]
  rw [heq, hrhs] at h1
  exact h1

/-- **Half-scale Orlicz integrability**: when `c > 0`, `exp (X ^ 2 / (4 * c))` is
`μ`-integrable. -/
theorem integrable_exp_sq_div_four_mul_of_pos (h : HasSubgaussianMGF X c μ) (hc : 0 < c) :
    Integrable (fun ω ↦ Real.exp (X ω ^ 2 / (4 * (c : ℝ)))) μ := by
  have h1 := h.integrable_exp_two_mul_sub_one_sq_div hc (n := 1) le_rfl
  norm_num at h1
  exact h1

/-- **Half-scale Orlicz squared sub-Gaussian MGF bound**: when `c > 0`,
`∫ ω, Real.exp (X ω ^ 2 / (4 * c)) ∂μ ≤ √2`. -/
theorem integral_exp_sq_div_four_mul_le_sqrt_two (h : HasSubgaussianMGF X c μ) (hc : 0 < c) :
    ∫ ω, Real.exp (X ω ^ 2 / (4 * (c : ℝ))) ∂μ ≤ Real.sqrt 2 := by
  have h1 := h.integral_exp_two_mul_sub_one_sq_div_le hc (n := 1) le_rfl
  norm_num at h1
  exact h1

/-- **Centered squared sub-Gaussian exponential integrability**: if `X` has a `c`-sub-Gaussian MGF
under `μ`, then `exp (u * (X ^ 2 - c))` is `μ`-integrable for all `u ≥ 0` with `2 * c * u < 1`. -/
theorem integrable_exp_mul_sq_sub (h : HasSubgaussianMGF X c μ) {u : ℝ} (hu : 0 ≤ u)
    (hcu : 2 * (c : ℝ) * u < 1) :
    Integrable (fun ω ↦ Real.exp (u * (X ω ^ 2 - (c : ℝ)))) μ := by
  have h1 := (h.integrable_exp_mul_sq_of_nonneg hu hcu).const_mul (Real.exp (-(u * (c : ℝ))))
  refine h1.congr (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [← Real.exp_add]
  exact congrArg Real.exp (by ring)

/-- **Centered squared sub-Gaussian sub-gamma MGF bound**: if `X` has a `c`-sub-Gaussian MGF
under `μ`, then for every `u ≥ 0` with `2 * c * u < 1`,
`∫ ω, Real.exp (u * (X ω ^ 2 - c)) ∂μ ≤ Real.exp (c ^ 2 * u ^ 2 / (1 - 2 * c * u))`,
matching right-tail sub-gamma parameters `(2 * c ^ 2, 2 * c)`. -/
theorem integral_exp_mul_sq_sub_le (h : HasSubgaussianMGF X c μ) {u : ℝ} (hu : 0 ≤ u)
    (hcu : 2 * (c : ℝ) * u < 1) :
    ∫ ω, Real.exp (u * (X ω ^ 2 - (c : ℝ))) ∂μ ≤
      Real.exp ((c : ℝ) ^ 2 * u ^ 2 / (1 - 2 * (c : ℝ) * u)) := by
  have heq : (fun ω ↦ Real.exp (u * (X ω ^ 2 - (c : ℝ)))) =
      fun ω ↦ Real.exp (-(u * (c : ℝ))) * Real.exp (u * X ω ^ 2) := by
    ext ω
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq, integral_const_mul]
  have h1 := mul_le_mul_of_nonneg_left (h.integral_exp_mul_sq_le_inv_sqrt hu hcu)
    (Real.exp_pos (-(u * (c : ℝ)))).le
  set x : ℝ := 2 * (c : ℝ) * u
  have hx0 : 0 ≤ x := by positivity
  have hpos : 0 < 1 - x := sub_pos.mpr hcu
  have hsqrt : 1 / Real.sqrt (1 - x) = Real.exp (-(1 / 2 : ℝ) * Real.log (1 - x)) := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hpos.le, Real.rpow_def_of_pos hpos]
    congr 1
    ring
  have hlog := Real.neg_log_one_sub_sub_le hx0 hcu
  have hexp_le : -(u * (c : ℝ)) + -(1 / 2 : ℝ) * Real.log (1 - x) ≤
      (c : ℝ) ^ 2 * u ^ 2 / (1 - x) := by
    have hx_eq : x = 2 * (c : ℝ) * u := rfl
    nlinarith [show -(u * (c : ℝ)) + -(1 / 2 : ℝ) * Real.log (1 - x) =
      (-Real.log (1 - x) - x) / 2 by dsimp [x]; ring,
      show (x ^ 2 / (2 * (1 - x))) / 2 = (c : ℝ) ^ 2 * u ^ 2 / (1 - x) by
        dsimp [x]; field_simp [hpos.ne']]
  refine h1.trans ?_
  rw [hsqrt, ← Real.exp_add]
  exact Real.exp_le_exp.mpr hexp_le

/-- **Sub-exponential quadratic regime for centered squared sub-Gaussian variables**: for `u ≥ 0`
with `4 * c * u ≤ 1`,
`∫ ω, Real.exp (u * (X ω ^ 2 - c)) ∂μ ≤ Real.exp (2 * c ^ 2 * u ^ 2)`. -/
theorem integral_exp_mul_sq_sub_le_exp_two_mul (h : HasSubgaussianMGF X c μ) {u : ℝ} (hu : 0 ≤ u)
    (hcu : 4 * (c : ℝ) * u ≤ 1) :
    ∫ ω, Real.exp (u * (X ω ^ 2 - (c : ℝ))) ∂μ ≤ Real.exp (2 * (c : ℝ) ^ 2 * u ^ 2) := by
  have h2cu : 2 * (c : ℝ) * u ≤ 1 / 2 := by
    have hnn : 0 ≤ (c : ℝ) * u := by positivity
    linarith
  have h1 := h.integral_exp_mul_sq_sub_le hu (by linarith)
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have hhalf : (1 / 2 : ℝ) ≤ 1 - 2 * (c : ℝ) * u := by linarith
  have hdiv : (c : ℝ) ^ 2 * u ^ 2 / (1 - 2 * (c : ℝ) * u) ≤ (c : ℝ) ^ 2 * u ^ 2 / (1 / 2) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hhalf
  linarith [show (c : ℝ) ^ 2 * u ^ 2 / (1 / 2 : ℝ) = 2 * (c : ℝ) ^ 2 * u ^ 2 by ring]

end NormalizedAndCentered

end HasSubgaussianMGF

/-! ### 3. Independent Sums of Squared Sub-Gaussian Random Variables -/

namespace iIndepFun

section SumSq

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Exponential integrability of finite sums of independent squared sub-Gaussian variables**. -/
theorem integrable_exp_mul_sum_sq {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι}
    {c : ι → ℝ≥0} (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) (c i) μ) {u : ℝ} (hu : 0 ≤ u)
    (hcu : ∀ i ∈ s, 2 * (c i : ℝ) * u < 1) :
    Integrable (fun ω ↦ Real.exp (u * ∑ i ∈ s, X i ω ^ 2)) μ := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hY_indep : iIndepFun (fun i ω ↦ X i ω ^ 2) μ :=
    h_indep.comp (fun _ x ↦ x ^ 2) (fun _ ↦ by fun_prop)
  exact hY_indep.integrable_exp_mul_sum_of_aemeasurable
    (fun i hi ↦ (hX i hi).aemeasurable.pow_const 2)
    (fun i hi ↦ (hX i hi).integrable_exp_mul_sq_of_nonneg hu (hcu i hi))

/-- **Product MGF bound for finite sums of independent squared sub-Gaussian variables**:
`∫ ω, Real.exp (u * ∑ i ∈ s, X i ω ^ 2) ∂μ ≤ ∏ i ∈ s, (1 / √(1 - 2 * c i * u))`
whenever `u ≥ 0` and `2 * c i * u < 1` for all `i ∈ s`. -/
theorem integral_exp_mul_sum_sq_le {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι}
    {c : ι → ℝ≥0} (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) (c i) μ) {u : ℝ} (hu : 0 ≤ u)
    (hcu : ∀ i ∈ s, 2 * (c i : ℝ) * u < 1) :
    ∫ ω, Real.exp (u * ∑ i ∈ s, X i ω ^ 2) ∂μ ≤
      ∏ i ∈ s, (1 / Real.sqrt (1 - 2 * (c i : ℝ) * u)) := by
  have hY_indep : iIndepFun (fun i ω ↦ X i ω ^ 2) μ :=
    h_indep.comp (fun _ x ↦ x ^ 2) (fun _ ↦ by fun_prop)
  have hmgf := hY_indep.mgf_sum_of_aemeasurable
    (fun i hi ↦ (hX i hi).aemeasurable.pow_const 2) (t := u)
  change ∫ ω, Real.exp (u * ∑ i ∈ s, X i ω ^ 2) ∂μ = ∏ i ∈ s, mgf (fun ω ↦ X i ω ^ 2) μ u at hmgf
  rw [hmgf]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg)
    (fun i hi ↦ (hX i hi).mgf_sq_le hu (hcu i hi))

/-- **Constant-proxy MGF bound for finite sums of independent squared sub-Gaussian variables**:
`∫ ω, Real.exp (u * ∑ i ∈ s, X i ω ^ 2) ∂μ ≤ (1 / √(1 - 2 * c * u)) ^ s.card`. -/
theorem integral_exp_mul_sum_sq_le_const {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι}
    {c : ℝ≥0} (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) c μ) {u : ℝ} (hu : 0 ≤ u)
    (hcu : 2 * (c : ℝ) * u < 1) :
    ∫ ω, Real.exp (u * ∑ i ∈ s, X i ω ^ 2) ∂μ ≤
      (1 / Real.sqrt (1 - 2 * (c : ℝ) * u)) ^ s.card := by
  simpa [Finset.prod_const] using h_indep.integral_exp_mul_sum_sq_le hX hu (fun _ _ ↦ hcu)

/-- **Centered independent-sum sub-gamma MGF bound**: for `u ≥ 0` and `2 * c i * u < 1` (`i ∈ s`),
`∫ ω, Real.exp (u * ∑ i ∈ s, (X i ω ^ 2 - c i)) ∂μ ≤`
`exp (∑ i ∈ s, c i ^ 2 * u ^ 2 / (1 - 2 * c i * u))`. -/
theorem integral_exp_mul_sum_sq_sub_le {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι}
    {c : ι → ℝ≥0} (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) (c i) μ) {u : ℝ} (hu : 0 ≤ u)
    (hcu : ∀ i ∈ s, 2 * (c i : ℝ) * u < 1) :
    ∫ ω, Real.exp (u * ∑ i ∈ s, (X i ω ^ 2 - (c i : ℝ))) ∂μ ≤
      Real.exp (∑ i ∈ s, (c i : ℝ) ^ 2 * u ^ 2 / (1 - 2 * (c i : ℝ) * u)) := by
  have hZ_indep : iIndepFun (fun i ω ↦ X i ω ^ 2 - (c i : ℝ)) μ :=
    h_indep.comp (fun i x ↦ x ^ 2 - (c i : ℝ)) (fun _ ↦ by fun_prop)
  have hmgf := hZ_indep.mgf_sum_of_aemeasurable
    (fun i hi ↦ ((hX i hi).aemeasurable.pow_const 2).sub_const _) (t := u)
  change ∫ ω, Real.exp (u * ∑ i ∈ s, (X i ω ^ 2 - (c i : ℝ))) ∂μ =
      ∏ i ∈ s, mgf (fun ω ↦ X i ω ^ 2 - (c i : ℝ)) μ u at hmgf
  rw [hmgf, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg)
    (fun i hi ↦ (hX i hi).integral_exp_mul_sq_sub_le hu (hcu i hi))

/-- **Constant-proxy centered independent-sum sub-exponential MGF bound**: for `u ≥ 0` and
`4 * c * u ≤ 1`,
`∫ ω, Real.exp (u * ∑ i ∈ s, (X i ω ^ 2 - c)) ∂μ ≤ exp (2 * s.card * c ^ 2 * u ^ 2)`. -/
theorem integral_exp_mul_sum_sq_sub_le_const {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    {s : Finset ι} {c : ℝ≥0} (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) c μ) {u : ℝ} (hu : 0 ≤ u)
    (hcu : 4 * (c : ℝ) * u ≤ 1) :
    ∫ ω, Real.exp (u * ∑ i ∈ s, (X i ω ^ 2 - (c : ℝ))) ∂μ ≤
      Real.exp (2 * (s.card : ℝ) * (c : ℝ) ^ 2 * u ^ 2) := by
  have h2cu : 2 * (c : ℝ) * u < 1 := by
    have hnn : 0 ≤ (c : ℝ) * u := by positivity
    linarith
  have h1 := h_indep.integral_exp_mul_sum_sq_sub_le hX hu (fun _ _ ↦ h2cu)
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have hhalf : (1 / 2 : ℝ) ≤ 1 - 2 * (c : ℝ) * u := by
    have hnn : 0 ≤ (c : ℝ) * u := by positivity
    linarith
  have hterm : (c : ℝ) ^ 2 * u ^ 2 / (1 - 2 * (c : ℝ) * u) ≤ 2 * (c : ℝ) ^ 2 * u ^ 2 :=
    (div_le_div_of_nonneg_left (by positivity) (by norm_num) hhalf).trans_eq (by ring)
  calc
    ∑ _i ∈ s, (c : ℝ) ^ 2 * u ^ 2 / (1 - 2 * (c : ℝ) * u)
        ≤ ∑ _i ∈ s, 2 * (c : ℝ) ^ 2 * u ^ 2 := Finset.sum_le_sum fun _ _ ↦ hterm
    _ = 2 * (s.card : ℝ) * (c : ℝ) ^ 2 * u ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring

/-- **Chernoff tail bound for finite sums of independent squared sub-Gaussian variables**: for
every `u ≥ 0` with `2 * c i * u < 1` (`i ∈ s`) and every threshold `t : ℝ`,
`μ.real {ω | t ≤ ∑ i ∈ s, X i ω ^ 2} ≤ exp (-u * t) * ∏ i ∈ s, (1 / √(1 - 2 * c i * u))`. -/
theorem measureReal_sum_sq_ge_le {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι}
    {c : ι → ℝ≥0} (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) (c i) μ) {u : ℝ} (hu : 0 ≤ u)
    (hcu : ∀ i ∈ s, 2 * (c i : ℝ) * u < 1) (t : ℝ) :
    μ.real {ω | t ≤ ∑ i ∈ s, X i ω ^ 2} ≤
      Real.exp (-u * t) * ∏ i ∈ s, (1 / Real.sqrt (1 - 2 * (c i : ℝ) * u)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hint := h_indep.integrable_exp_mul_sum_sq hX hu hcu
  have hchernoff := measure_ge_le_exp_mul_mgf (X := fun ω ↦ ∑ i ∈ s, X i ω ^ 2) (μ := μ)
    t hu hint
  refine hchernoff.trans ?_
  exact mul_le_mul_of_nonneg_left (h_indep.integral_exp_mul_sum_sq_le hX hu hcu)
    (Real.exp_pos _).le

/-- **Strict-inequality Chernoff tail bound for sums of independent squared sub-Gaussian
variables**. -/
theorem measureReal_sum_sq_gt_le {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι}
    {c : ι → ℝ≥0} (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) (c i) μ) {u : ℝ} (hu : 0 ≤ u)
    (hcu : ∀ i ∈ s, 2 * (c i : ℝ) * u < 1) (t : ℝ) :
    μ.real {ω | t < ∑ i ∈ s, X i ω ^ 2} ≤
      Real.exp (-u * t) * ∏ i ∈ s, (1 / Real.sqrt (1 - 2 * (c i : ℝ) * u)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hsub : {ω | t < ∑ i ∈ s, X i ω ^ 2} ⊆ {ω | t ≤ ∑ i ∈ s, X i ω ^ 2} :=
    fun _ (hω : t < _) ↦ hω.le
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans
    (h_indep.measureReal_sum_sq_ge_le hX hu hcu t)

end SumSq

end iIndepFun

/-! ### 4. Concrete Examples and Sharpness -/

section Examples

/-- Exact integrability threshold for `exp (u * x ^ 2)` under `gaussianReal 0 1`:
`exp (u * x ^ 2)` is integrable iff `u < 1 / 2`. -/
theorem integrable_exp_mul_sq_gaussianReal_iff {u : ℝ} :
    Integrable (fun x : ℝ ↦ Real.exp (u * x ^ 2)) (gaussianReal 0 1) ↔ u < 1 / 2 := by
  have h := TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff 1 u
  simpa [integrableExpSet] using h.trans (by constructor <;> intro <;> linarith)

/-- Failure of quadratic exponential integrability at the critical threshold `u = 1 / 2` under
`gaussianReal 0 1`, proving strictness of `2 * c * u < 1` and `s < 1`. -/
theorem not_integrable_exp_half_mul_sq_gaussianReal :
    ¬ Integrable (fun x : ℝ ↦ Real.exp ((1 / 2 : ℝ) * x ^ 2)) (gaussianReal 0 1) := by
  rw [integrable_exp_mul_sq_gaussianReal_iff]
  norm_num

/-- **Exact Gaussian attainment**: for every `u < 1 / 2`, the standard Gaussian squared MGF equals
`1 / √(1 - 2 * u)`, attaining equality in `HasSubgaussianMGF.integral_exp_mul_sq_le_inv_sqrt` on
`0 ≤ u < 1 / 2`. -/
theorem integral_exp_mul_sq_gaussianReal_eq {u : ℝ} (hu : u < 1 / 2) :
    ∫ x : ℝ, Real.exp (u * x ^ 2) ∂(gaussianReal 0 1) = 1 / Real.sqrt (1 - 2 * u) := by
  have h := TauCeti.Probability.mgf_mul_sq_gaussianReal (w := 1) (t := u) (by linarith)
  simp only [mgf, one_mul, mul_one] at h
  rw [h, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by linarith),
    ← Real.sqrt_eq_rpow, one_div]

/-- **Sharpness of the variance proxy**: if `id` is `c`-sub-Gaussian under `gaussianReal 0 v`, then
`v ≤ c`. -/
theorem le_of_hasSubgaussianMGF_id_gaussianReal {v c : ℝ≥0}
    (h : HasSubgaussianMGF (id : ℝ → ℝ) c (gaussianReal 0 v)) : v ≤ c := by
  by_contra! hcv
  have hv_pos : (0 : ℝ) < (v : ℝ) := lt_of_le_of_lt (NNReal.coe_nonneg c) hcv
  let u : ℝ := 1 / (2 * (v : ℝ))
  have hu : 0 ≤ u := by positivity
  have hcu : 2 * (c : ℝ) * u < 1 := by
    have hcv_r : (c : ℝ) < (v : ℝ) := hcv
    dsimp [u]
    rw [show 2 * (c : ℝ) * (1 / (2 * (v : ℝ))) = (c : ℝ) / (v : ℝ) by field_simp]
    exact (div_lt_one hv_pos).mpr hcv_r
  have hint : Integrable (fun y : ℝ ↦ Real.exp (u * y ^ 2)) (gaussianReal 0 v) :=
    h.integrable_exp_mul_sq_of_nonneg hu hcu
  have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt (v : ℝ) * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
  rw [← hmap] at hint
  have hpull : Integrable (fun x : ℝ ↦ Real.exp (u * (Real.sqrt (v : ℝ) * x) ^ 2))
      (gaussianReal 0 1) :=
    (integrable_map_measure (f := fun x : ℝ ↦ Real.sqrt (v : ℝ) * x)
      (g := fun y : ℝ ↦ Real.exp (u * y ^ 2)) (by fun_prop) (by fun_prop)).mp hint
  have heq : (fun x : ℝ ↦ Real.exp (u * (Real.sqrt (v : ℝ) * x) ^ 2)) =
      fun x : ℝ ↦ Real.exp ((1 / 2 : ℝ) * x ^ 2) := by
    ext x
    congr 1
    dsimp [u]
    rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg v)]
    field_simp [hv_pos.ne']
  rw [heq] at hpull
  exact not_integrable_exp_half_mul_sq_gaussianReal hpull

/-- The Rademacher coordinate variable `id` under `TauCeti.Probability.rademacherMeasure` is
`1`-sub-Gaussian. -/
private lemma hasSubgaussianMGF_id_rademacherMeasure :
    HasSubgaussianMGF (id : ℝ → ℝ) 1 TauCeti.Probability.rademacherMeasure := by
  have hae : ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      Measure.map_id] with x hx
    rcases hx with rfl | rfl <;> simp
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    measurable_id.aemeasurable hae TauCeti.Probability.integral_id_rademacherMeasure
  rwa [show ((‖(1 : ℝ) - -1‖₊ / 2) ^ 2 : ℝ≥0) = 1 by ext; push_cast; norm_num] at h

/-- Exact squared exponential expectation on `TauCeti.Probability.rademacherMeasure`: for every
`u : ℝ`, `∫ x, Real.exp (u * x ^ 2) ∂rademacherMeasure = Real.exp u`. -/
theorem integral_exp_mul_sq_rademacherMeasure (u : ℝ) :
    ∫ x : ℝ, Real.exp (u * x ^ 2) ∂TauCeti.Probability.rademacherMeasure = Real.exp u := by
  rw [TauCeti.Probability.integral_rademacherMeasure]
  norm_num [smul_eq_mul]
  ring

/-- Strict separation on `rademacherMeasure`: the coordinate variable `id` is `1`-sub-Gaussian,
the half-scale squared exponential expectation is strictly less than `√2`, and
`exp ((1 / 2) * x ^ 2)` remains integrable at the Gaussian blow-up threshold `u = 1 / 2`. -/
theorem integral_exp_sq_div_four_rademacherMeasure_lt :
    HasSubgaussianMGF (id : ℝ → ℝ) 1 TauCeti.Probability.rademacherMeasure ∧
      ∫ x : ℝ, Real.exp (x ^ 2 / 4) ∂TauCeti.Probability.rademacherMeasure <
        Real.sqrt 2 ∧
      Integrable (fun x : ℝ ↦ Real.exp ((1 / 2 : ℝ) * x ^ 2))
        TauCeti.Probability.rademacherMeasure := by
  have heq : (fun x : ℝ ↦ Real.exp (x ^ 2 / 4)) =
      fun x : ℝ ↦ Real.exp ((1 / 4 : ℝ) * x ^ 2) := by
    ext x
    congr 1
    ring
  rw [heq, integral_exp_mul_sq_rademacherMeasure]
  refine ⟨hasSubgaussianMGF_id_rademacherMeasure, ?_,
    TauCeti.Probability.integrable_rademacherMeasure _⟩
  have hpow : Real.exp (1 / 4 : ℝ) ^ 4 < Real.sqrt 2 ^ 4 := by
    have h4 : Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h4, show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, Real.sq_sqrt zero_le_two]
    linarith [Real.exp_one_lt_three]
  exact (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (Real.sqrt_nonneg 2) (by norm_num)).mp hpow

/-- Under the unit exponential law `expMeasure 1`, `exp (u * x ^ 2)` fails to be integrable for
every `u > 0`. -/
theorem not_integrable_exp_mul_sq_expMeasure {u : ℝ} (hu : 0 < u) :
    ¬ Integrable (fun x : ℝ ↦ Real.exp (u * x ^ 2)) (expMeasure 1) := by
  intro hint
  have hdom : ∀ x : ℝ, ‖Real.exp (2 * x)‖ ≤ ‖Real.exp (1 / u) * Real.exp (u * x ^ 2)‖ := by
    intro x
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le, ← Real.exp_add,
      Real.exp_le_exp]
    have hsq : 0 ≤ u * (x - 1 / u) ^ 2 := mul_nonneg hu.le (sq_nonneg _)
    have hident : u * (x - 1 / u) ^ 2 = u * x ^ 2 - 2 * x + 1 / u := by
      field_simp [hu.ne']
      ring
    linarith
  have hint2 : Integrable (fun x : ℝ ↦ Real.exp (2 * x)) (expMeasure 1) :=
    (hint.const_mul (Real.exp (1 / u))).mono (by fun_prop) (.of_forall hdom)
  have hlt : (2 : ℝ) < 1 :=
    (TauCeti.Probability.integrable_exp_mul_expMeasure_iff one_pos).mp hint2
  norm_num at hlt

/-- The unit exponential coordinate variable `id` fails `HasSubgaussianMGF` for every variance proxy
`c : ℝ≥0`. -/
theorem not_hasSubgaussianMGF_id_expMeasure (c : ℝ≥0) :
    ¬ HasSubgaussianMGF (id : ℝ → ℝ) c (expMeasure 1) := by
  intro h
  let u : ℝ := 1 / (2 * (c : ℝ) + 1)
  have hu : 0 < u := by positivity
  have hcu : 2 * (c : ℝ) * u < 1 := by
    dsimp [u]
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  exact not_integrable_exp_mul_sq_expMeasure hu (h.integrable_exp_mul_sq_of_nonneg hu.le hcu)

end Examples

end ProbabilityTheory

end
