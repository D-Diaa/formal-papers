/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Convex.LogConcave
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# One-Dimensional Log-Concave Gaussian Variance Bounds and Truncated-Support Sharpening

This file proves the one-dimensional Gaussian variance inequality for log-concave densities,
characterizes its exact equality cases, and establishes the quantitative truncated-support
sharpening of Vempala (2010) together with its shifted centered-Gaussian corollaries, all under
standard Lean axioms.

## Main declarations

* `MeasureTheory.integral_sq_mul_gaussianReal_le_of_logConcave`: for a measurable nonnegative
  log-concave function `f : ℝ → ℝ` with zero mean under `gaussianReal θ 1`, the second moment
  is integrable and satisfies
  `∫ x, x ^ 2 * f x ∂gaussianReal θ 1 ≤ ∫ x, f x ∂gaussianReal θ 1`.
* `MeasureTheory.integral_sq_mul_gaussianReal_eq_iff_of_logConcave`: equality holds if and only
  if `f =ᵐ[volume] fun x ↦ c * Real.exp (-θ * x)` for some `c ≥ 0`.
* `MeasureTheory.integral_sq_mul_gaussianReal_zero_one_eq_iff_of_logConcave`: the `θ = 0`
  specialization showing equality holds if and only if `f` is a nonnegative constant a.e.
* `MeasureTheory.integral_sq_mul_exp_neg_gaussianReal_one_one`: explicit sharpness witness at
  `θ = 1` with `f x = Real.exp (-x)`.
* `MeasureTheory.integral_sq_mul_gaussianReal_le_of_logConcave_support`: if in addition
  `f x = 0` for `x > ε`, then `∫ x, x ^ 2 * f x ∂gaussianReal θ 1 ≤`
  `(1 - (2 * π)⁻¹ * exp (-ε ^ 2)) * ∫ x, f x ∂gaussianReal θ 1`.
* `MeasureTheory.integral_sq_mul_gaussianReal_zero_one_le_of_logConcave` and
  `MeasureTheory.integral_sq_mul_gaussianReal_zero_one_le_of_logConcave_support`: shifted
  centered-Gaussian forms for `gaussianReal 0 1` with arbitrary barycenter `μ`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal ENNReal

namespace MeasureTheory

section GaussianIdentities

private lemma integrable_mul_gaussianPDFReal {θ : ℝ} {g : ℝ → ℝ}
    (hg : Integrable g (gaussianReal θ 1)) :
    Integrable (fun x ↦ gaussianPDFReal θ 1 x * g x) :=
  (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    one_ne_zero).mp hg

private lemma integral_gaussianReal_eq_mul {θ : ℝ} (g : ℝ → ℝ) :
    ∫ x, g x ∂gaussianReal θ 1 = ∫ x, gaussianPDFReal θ 1 x * g x :=
  integral_gaussianReal_eq_integral_smul one_ne_zero

private lemma gaussianPDFReal_div_gaussianPDFReal (θ θ' x : ℝ) :
    gaussianPDFReal θ 1 x / gaussianPDFReal θ' 1 x =
      Real.exp ((θ - θ') * x + (θ' ^ 2 - θ ^ 2) / 2) := by
  have hpdf : ∀ m : ℝ, gaussianPDFReal m 1 x =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((x - m) ^ 2 / 2)) := fun m ↦ by
    rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one,
      TauCeti.Probability.gaussianPDFReal_zero_one]
    simp
  rw [hpdf θ, hpdf θ', mul_div_mul_left _ _ (by positivity), ← Real.exp_sub]
  congr 1; ring

private lemma gaussianPDFReal_mul_exp_neg (θ x : ℝ) :
    gaussianPDFReal θ 1 x * Real.exp (-θ * x) =
      Real.exp (-(θ ^ 2 / 2)) * gaussianPDFReal 0 1 x := by
  have hpos : gaussianPDFReal 0 1 x ≠ 0 := (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
  have hmul : gaussianPDFReal θ 1 x =
      Real.exp ((θ - 0) * x + (0 ^ 2 - θ ^ 2) / 2) * gaussianPDFReal 0 1 x := by
    rw [← gaussianPDFReal_div_gaussianPDFReal θ 0 x, div_mul_cancel₀ _ hpos]
  rw [hmul, mul_right_comm, ← Real.exp_add]
  congr 2; ring

private lemma integrable_id_gaussianPDFReal (θ : ℝ) :
    Integrable (fun x : ℝ ↦ x * gaussianPDFReal θ 1 x) := by
  have h := integrable_mul_gaussianPDFReal
    ((memLp_id_gaussianReal (μ := θ) (v := 1) 1).integrable le_rfl)
  exact h.congr (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)

private lemma integrable_sq_gaussianPDFReal (θ : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ 2 * gaussianPDFReal θ 1 x) := by
  have h := integrable_mul_gaussianPDFReal
    ((memLp_id_gaussianReal (μ := θ) (v := 1) 2).integrable_sq)
  exact h.congr (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)

private lemma integral_id_gaussianPDFReal :
    ∫ x : ℝ, x * gaussianPDFReal 0 1 x = 0 := by
  have h := integral_id_gaussianReal (μ := 0) (v := 1)
  rw [integral_gaussianReal_eq_mul] at h
  simpa [mul_comm] using h

private lemma integral_sq_gaussianPDFReal :
    ∫ x : ℝ, x ^ 2 * gaussianPDFReal 0 1 x = 1 := by
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (memLp_id_gaussianReal 2).aemeasurable] at hv
  have hm : ∫ x : ℝ, x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  simp only [id_eq, hm, sub_zero, NNReal.coe_one] at hv
  rw [integral_gaussianReal_eq_mul] at hv
  simpa [mul_comm] using hv

private lemma tendsto_gaussianPDFReal_zero_one_atBot :
    Tendsto (gaussianPDFReal 0 1) atBot (𝓝 0) := by
  have h : (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) =
      gaussianPDFReal 0 1 := funext fun x ↦ (TauCeti.Probability.gaussianPDFReal_zero_one x).symm
  rw [← h]
  have hsq : Tendsto (fun x : ℝ ↦ -(x ^ 2 / 2)) atBot atBot := by
    have hmul : Tendsto (fun x : ℝ ↦ (-x) * (-x)) atBot atTop :=
      tendsto_neg_atBot_atTop.atTop_mul_atTop₀ tendsto_neg_atBot_atTop
    have hdiv : Tendsto (fun x : ℝ ↦ x ^ 2 / 2) atBot atTop := by
      have heq : (fun x : ℝ ↦ (-x) * (-x) / 2) = fun x ↦ x ^ 2 / 2 := by ext x; ring
      rw [← heq]
      exact hmul.atTop_div_const (by norm_num)
    exact tendsto_neg_atTop_atBot.comp hdiv
  simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (Real.sqrt (2 * Real.pi))⁻¹

private lemma integral_Iic_gaussianPDFReal_zero_one (t : ℝ) :
    ∫ x in Iic t, gaussianPDFReal 0 1 x = cdf (gaussianReal 0 1) t := by
  rw [TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero t,
    TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero t]

private lemma integral_Iic_mul_gaussianPDFReal_zero_one (t : ℝ) :
    ∫ x in Iic t, x * gaussianPDFReal 0 1 x = -gaussianPDFReal 0 1 t := by
  have hderiv : ∀ x ∈ Iic t,
      HasDerivAt (fun y : ℝ ↦ -gaussianPDFReal 0 1 y) (x * gaussianPDFReal 0 1 x) x := by
    intro x _
    convert (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x).neg using 1
    simp
  have htend : Tendsto (fun y : ℝ ↦ -gaussianPDFReal 0 1 y) atBot (𝓝 0) := by
    simpa using tendsto_gaussianPDFReal_zero_one_atBot.neg
  simpa using integral_Iic_of_hasDerivAt_of_tendsto' hderiv
    (integrable_id_gaussianPDFReal 0).integrableOn htend

private lemma integral_Iic_sq_mul_gaussianPDFReal_zero_one (t : ℝ) :
    ∫ x in Iic t, x ^ 2 * gaussianPDFReal 0 1 x =
      cdf (gaussianReal 0 1) t - t * gaussianPDFReal 0 1 t := by
  have hderiv : ∀ x ∈ Iic t,
      HasDerivAt (fun y ↦ cdf (gaussianReal 0 1) y - y * gaussianPDFReal 0 1 y)
        (x ^ 2 * gaussianPDFReal 0 1 x) x := by
    intro x _
    have h1 := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x
    have h2 := (hasDerivAt_id' x).fun_mul (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x)
    convert h1.fun_sub h2 using 1
    simp only [NNReal.coe_one, sub_zero, div_one, one_mul]; ring
  have htend : Tendsto (fun y ↦ cdf (gaussianReal 0 1) y - y * gaussianPDFReal 0 1 y)
      atBot (𝓝 0) := by
    have h1 := tendsto_cdf_atBot (gaussianReal 0 1)
    have h2 := TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.comp
      (tendsto_id.mono_left atBot_le_cocompact)
    simpa using h1.sub h2
  simpa using integral_Iic_of_hasDerivAt_of_tendsto' hderiv
    (integrable_sq_gaussianPDFReal 0).integrableOn htend

end GaussianIdentities

section ExponentialEnvelope

private lemma exists_lt_pos_of_integral_pos {θ : ℝ} {f : ℝ → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hpos : 0 < ∫ x, f x ∂gaussianReal θ 1) :
    ∃ a b : ℝ, a < b ∧ 0 < f a ∧ 0 < f b := by
  let S : Set ℝ := {x : ℝ | 0 < f x}
  by_contra h
  have hsub : S.Subsingleton := fun a ha b hb ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact h ⟨a, b, hab, ha, hb⟩
    · exact h ⟨b, a, hba, hb, ha⟩
  have hgauss0 : gaussianReal θ 1 S = 0 :=
    gaussianReal_absolutelyContinuous θ one_ne_zero (hsub.countable.measure_zero volume)
  have hae : f =ᵐ[gaussianReal θ 1] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ lt_of_le_of_ne (hf_nn x) (Ne.symm hx)) hgauss0
  have hz : ∫ x, f x ∂gaussianReal θ 1 = 0 := by rw [integral_congr_ae hae]; simp
  linarith

private lemma logConcave_rpow_mul_rpow_le_real {f : ℝ → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)))
    {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    f x ^ a * f y ^ b ≤ f (a * x + b * y) := by
  have h := hf_lc.rpow_mul_rpow_le (x := x) (y := y) ha hb hab
  simp only [smul_eq_mul] at h
  rw [ENNReal.ofReal_rpow_of_nonneg (hf_nn x) ha,
    ENNReal.ofReal_rpow_of_nonneg (hf_nn y) hb,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hf_nn x) a)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (hf_nn _)).mp h

private lemma log_le_secant_of_logConcave {f : ℝ → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)))
    {p q r : ℝ} (hpq : p < q) (hqr : q ≤ r)
    (hfp : 0 < f p) (hfr : 0 < f r) :
    Real.log (f r) ≤ Real.log (f p) + (r - p) / (q - p) * (Real.log (f q) - Real.log (f p)) := by
  have hrp : 0 < r - p := by linarith
  have hα : 0 ≤ (r - q) / (r - p) := div_nonneg (by linarith) hrp.le
  have hβ : 0 < (q - p) / (r - p) := div_pos (by linarith) hrp
  have hαβ : (r - q) / (r - p) + (q - p) / (r - p) = 1 := by
    rw [← add_div]; field_simp [hrp.ne']; ring
  have hpt : (r - q) / (r - p) * p + (q - p) / (r - p) * r = q := by
    field_simp [hrp.ne']; ring
  have hlc := logConcave_rpow_mul_rpow_le_real hf_nn hf_lc (x := p) (y := r) hα hβ.le hαβ
  rw [hpt] at hlc
  have hlog := Real.log_le_log
    (mul_pos (Real.rpow_pos_of_pos hfp _) (Real.rpow_pos_of_pos hfr _)) hlc
  rw [Real.log_mul (Real.rpow_pos_of_pos hfp _).ne' (Real.rpow_pos_of_pos hfr _).ne',
    Real.log_rpow hfp, Real.log_rpow hfr] at hlog
  have h1 : (q - p) / (r - p) * (Real.log (f r) - Real.log (f p)) ≤
      Real.log (f q) - Real.log (f p) := by
    have hαeq : (r - q) / (r - p) = 1 - (q - p) / (r - p) := by linarith
    rw [hαeq] at hlog; linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hrp.le (sub_pos.mpr hpq).le)
  have hcancel : (r - p) / (q - p) * ((q - p) / (r - p)) = 1 := by
    field_simp [hrp.ne', (sub_pos.mpr hpq).ne']
  rw [← mul_assoc, hcancel, one_mul] at h2
  linarith

private lemma exists_exp_bound_of_logConcave {f : ℝ → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)))
    {a b : ℝ} (hab : a < b) (hfa : 0 < f a) (hfb : 0 < f b) :
    ∃ M A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, f x ≤ Real.exp M * Real.exp (A * |x|) := by
  let c : ℝ := (a + b) / 2
  have hac : a < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  let s₁ : ℝ := |Real.log (f c) - Real.log (f a)| / (c - a)
  let s₂ : ℝ := |Real.log (f c) - Real.log (f b)| / (b - c)
  let A : ℝ := max s₁ s₂
  let M : ℝ := max (Real.log (f a) + |a| * A) (Real.log (f b) + |b| * A)
  have hA : 0 ≤ A := le_trans (div_nonneg (abs_nonneg _) (by linarith)) (le_max_left _ _)
  refine ⟨M, A, hA, fun x ↦ ?_⟩
  by_cases hfx : f x = 0
  · rw [hfx]; positivity
  have hfx_pos : 0 < f x := lt_of_le_of_ne (hf_nn x) (Ne.symm hfx)
  rw [← Real.exp_add]
  refine (Real.log_le_iff_le_exp hfx_pos).mp ?_
  rcases le_or_gt c x with hcx | hxc
  · have hlog := log_le_secant_of_logConcave hf_nn hf_lc hac hcx hfa hfx_pos
    have h1 : (x - a) / (c - a) * (Real.log (f c) - Real.log (f a)) ≤ (x - a) * s₁ := by
      have : (x - a) / (c - a) * (Real.log (f c) - Real.log (f a)) ≤
          (x - a) / (c - a) * |Real.log (f c) - Real.log (f a)| := by
        gcongr
        · exact div_nonneg (by linarith) (by linarith)
        · exact le_abs_self _
      exact this.trans_eq (by dsimp [s₁]; ring)
    have h2 : (x - a) * s₁ ≤ (|x| + |a|) * A :=
      mul_le_mul ((le_abs_self _).trans (abs_sub x a)) (le_max_left _ _)
        (div_nonneg (abs_nonneg _) (by linarith)) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    linarith [le_max_left (Real.log (f a) + |a| * A) (Real.log (f b) + |b| * A)]
  · have hlc_neg : TauCeti.LogConcave (fun y : ℝ ↦ ENNReal.ofReal (f (-y))) :=
      hf_lc.comp_linearMap (-LinearMap.id)
    have hlog := log_le_secant_of_logConcave (fun y ↦ hf_nn (-y)) hlc_neg
      (p := -b) (q := -c) (r := -x) (by linarith) (by linarith) (by simpa using hfb)
      (by simpa using hfx_pos)
    simp only [neg_neg, sub_neg_eq_add] at hlog
    have heq1 : -x + b = b - x := by ring
    have heq2 : -c + b = b - c := by ring
    rw [heq1, heq2] at hlog
    have h1 : (b - x) / (b - c) * (Real.log (f c) - Real.log (f b)) ≤ (b - x) * s₂ := by
      have : (b - x) / (b - c) * (Real.log (f c) - Real.log (f b)) ≤
          (b - x) / (b - c) * |Real.log (f c) - Real.log (f b)| := by
        gcongr
        · exact div_nonneg (by linarith) (by linarith)
        · exact le_abs_self _
      exact this.trans_eq (by dsimp [s₂]; ring)
    have h2 : (b - x) * s₂ ≤ (|b| + |x|) * A :=
      mul_le_mul ((le_abs_self _).trans (abs_sub b x)) (le_max_right _ _)
        (div_nonneg (abs_nonneg _) (by linarith)) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    linarith [le_max_right (Real.log (f a) + |a| * A) (Real.log (f b) + |b| * A)]

private lemma integrable_sq_mul_gaussianReal_of_logConcave
    (θ : ℝ) {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)))
    (hf_int : Integrable f (gaussianReal θ 1)) :
    Integrable (fun x ↦ x ^ 2 * f x) (gaussianReal θ 1) := by
  rcases eq_or_lt_of_le (integral_nonneg hf_nn : 0 ≤ ∫ x, f x ∂gaussianReal θ 1) with
    hZ0 | hZpos
  · have hae : f =ᵐ[gaussianReal θ 1] 0 :=
      (integral_eq_zero_iff_of_nonneg hf_nn hf_int).mp hZ0.symm
    refine (integrable_zero ℝ ℝ (gaussianReal θ 1)).congr ?_
    filter_upwards [hae] with x hx; simp [hx]
  · rcases exists_lt_pos_of_integral_pos hf_nn hZpos with ⟨a, b, hab, hfa, hfb⟩
    rcases exists_exp_bound_of_logConcave hf_nn hf_lc hab hfa hfb with ⟨M, A, _, hbound⟩
    have hB_int : Integrable
        (fun x ↦ (2 * Real.exp M) * (Real.exp ((A + 1) * x) + Real.exp (-(A + 1) * x)))
        (gaussianReal θ 1) :=
      (((integrable_exp_mul_gaussianReal (A + 1)).add
        (integrable_exp_mul_gaussianReal (-(A + 1)))).const_mul (2 * Real.exp M)).congr
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine hB_int.mono' ((measurable_id.pow_const 2).mul hf_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg x) (hf_nn x))]
    have hsq_exp : x ^ 2 ≤ 2 * Real.exp |x| := by
      have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg x) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat,
        zero_add, sq_abs] at hsum
      linarith [abs_nonneg x]
    have hexp_abs : Real.exp ((A + 1) * |x|) ≤
        Real.exp ((A + 1) * x) + Real.exp (-(A + 1) * x) := by
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-(A + 1) * x)]
      · rw [abs_of_neg hx, mul_neg, ← neg_mul]; linarith [Real.exp_pos ((A + 1) * x)]
    calc x ^ 2 * f x
        ≤ (2 * Real.exp |x|) * (Real.exp M * Real.exp (A * |x|)) :=
          mul_le_mul hsq_exp (hbound x) (hf_nn x) (by positivity)
      _ = (2 * Real.exp M) * Real.exp ((A + 1) * |x|) := by
          rw [show (A + 1) * |x| = |x| + A * |x| by ring, Real.exp_add]; ring
      _ ≤ (2 * Real.exp M) * (Real.exp ((A + 1) * x) + Real.exp (-(A + 1) * x)) := by gcongr

end ExponentialEnvelope

section SingleCrossingComparison

private lemma ae_eq_of_affine_mul_nonneg {p q : ℝ → ℝ}
    (hp_int : Integrable p) (hq_int : Integrable q)
    (hxp_int : Integrable (fun x ↦ x * p x)) (hxq_int : Integrable (fun x ↦ x * q x))
    (hmass : ∫ x, p x = ∫ x, q x) (hmean : ∫ x, x * p x = ∫ x, x * q x)
    {a b : ℝ} (ha : a ≠ 0) (hnn : ∀ x, 0 ≤ (a * x + b) * (p x - q x)) :
    p =ᵐ[volume] q := by
  have h1 : Integrable (fun x ↦ a * (x * p x - x * q x)) :=
    ((hxp_int.sub hxq_int).const_mul a).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have h2 : Integrable (fun x ↦ b * (p x - q x)) :=
    ((hp_int.sub hq_int).const_mul b).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hg_eq : (fun x ↦ (a * x + b) * (p x - q x)) =
      fun x ↦ a * (x * p x - x * q x) + b * (p x - q x) := by ext x; ring
  have hg_int : Integrable (fun x ↦ (a * x + b) * (p x - q x)) := by
    rw [hg_eq]
    exact (h1.add h2).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hg_zero : ∫ x, (a * x + b) * (p x - q x) = 0 := by
    rw [hg_eq, integral_add h1 h2, integral_const_mul, integral_const_mul,
      integral_sub hxp_int hxq_int, integral_sub hp_int hq_int, hmean, hmass]
    ring
  have hae_g := (integral_eq_zero_iff_of_nonneg hnn hg_int).mp hg_zero
  have hae_ne : ∀ᵐ x ∂volume, x ≠ -b / a := by
    rw [ae_iff]; simp
  filter_upwards [hae_g, hae_ne] with x hxg hxne
  change (a * x + b) * (p x - q x) = 0 at hxg
  simp only [mul_eq_zero] at hxg
  rcases hxg with hlin | hpq
  · exact absurd (by field_simp [ha]; linarith) hxne
  · exact sub_eq_zero.mp hpq

private lemma ae_eq_of_convex_le_set_single_crossing {p q : ℝ → ℝ} {D : Set ℝ}
    (hp_int : Integrable p) (hq_int : Integrable q)
    (hxp_int : Integrable (fun x ↦ x * p x)) (hxq_int : Integrable (fun x ↦ x * q x))
    (hx2p_int : Integrable (fun x ↦ x ^ 2 * p x))
    (hx2q_int : Integrable (fun x ↦ x ^ 2 * q x))
    (hmass : ∫ x, p x = ∫ x, q x) (hmean : ∫ x, x * p x = ∫ x, x * q x)
    (hout : ∀ x ∉ D, p x = 0 ∧ q x = 0)
    (hconv : Convex ℝ {x ∈ D | q x ≤ p x}) :
    (∫ x, x ^ 2 * p x ≤ ∫ x, x ^ 2 * q x) ∧
      (∫ x, x ^ 2 * p x = ∫ x, x ^ 2 * q x → p =ᵐ[volume] q) := by
  let I : Set ℝ := {x ∈ D | q x ≤ p x}
  have hord : I.OrdConnected := hconv.ordConnected
  have hpq_le : ∀ x, x ∉ I → p x ≤ q x := fun x hx ↦ by
    by_cases hxD : x ∈ D
    · exact le_of_lt (lt_of_not_ge fun hle ↦ hx ⟨hxD, hle⟩)
    · rcases hout x hxD with ⟨h1, h2⟩; rw [h1, h2]
  have hae_imp : p =ᵐ[volume] q →
      (∫ x, x ^ 2 * p x ≤ ∫ x, x ^ 2 * q x) ∧
        (∫ x, x ^ 2 * p x = ∫ x, x ^ 2 * q x → p =ᵐ[volume] q) := fun hae ↦ by
    have h2 : ∫ x, x ^ 2 * p x = ∫ x, x ^ 2 * q x :=
      integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])
    exact ⟨h2.le, fun _ ↦ hae⟩
  by_cases hne : I.Nonempty
  · by_cases hbl : BddBelow I
    · by_cases hba : BddAbove I
      · let x₁ : ℝ := sInf I
        let x₂ : ℝ := sSup I
        have hx₁₂ : x₁ ≤ x₂ := csInf_le_csSup hne hbl hba
        let g : ℝ → ℝ := fun x ↦ -((x - x₁) * (x - x₂) * (p x - q x))
        have h1 : Integrable (fun x ↦ x ^ 2 * q x - x ^ 2 * p x) :=
          (hx2q_int.sub hx2p_int).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
        have h2 : Integrable (fun x ↦ (x₁ + x₂) * (x * p x - x * q x)) :=
          ((hxp_int.sub hxq_int).const_mul _).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
        have h3 : Integrable (fun x ↦ (x₁ * x₂) * (p x - q x)) :=
          ((hp_int.sub hq_int).const_mul _).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
        have h12 : Integrable (fun x ↦
            (x ^ 2 * q x - x ^ 2 * p x) + (x₁ + x₂) * (x * p x - x * q x)) :=
          (h1.add h2).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
        have hg_eq : g = fun x ↦
            ((x ^ 2 * q x - x ^ 2 * p x) + (x₁ + x₂) * (x * p x - x * q x)) -
              (x₁ * x₂) * (p x - q x) := by ext x; dsimp [g]; ring
        have hg_int : Integrable g := by
          rw [hg_eq]; exact (h12.sub h3).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
        have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
          dsimp [g]; rw [neg_nonneg]
          rcases lt_trichotomy x x₁ with hlt1 | rfl | hgt1
          · exact mul_nonpos_of_nonneg_of_nonpos
              (mul_pos_of_neg_of_neg (sub_neg.mpr hlt1)
                (sub_neg.mpr (lt_of_lt_of_le hlt1 hx₁₂))).le
              (sub_nonpos.mpr (hpq_le x fun hx ↦ not_le_of_gt hlt1 (csInf_le hbl hx)))
          · simp
          · rcases lt_trichotomy x x₂ with hlt2 | rfl | hgt2
            · rcases exists_lt_of_csInf_lt hne hgt1 with ⟨a, ha, hax⟩
              rcases exists_lt_of_lt_csSup hne hlt2 with ⟨b, hb, hxb⟩
              exact mul_nonpos_of_nonpos_of_nonneg
                (mul_neg_of_pos_of_neg (sub_pos.mpr hgt1) (sub_neg.mpr hlt2)).le
                (sub_nonneg.mpr (hord.out ha hb ⟨hax.le, hxb.le⟩).2)
            · simp
            · exact mul_nonpos_of_nonneg_of_nonpos
                (mul_pos (sub_pos.mpr hgt1) (sub_pos.mpr hgt2)).le
                (sub_nonpos.mpr (hpq_le x fun hx ↦ not_le_of_gt hgt2 (le_csSup hba hx)))
        have hg_val : ∫ x, g x = (∫ x, x ^ 2 * q x) - (∫ x, x ^ 2 * p x) := by
          rw [hg_eq, integral_sub h12 h3, integral_add h1 h2, integral_sub hx2q_int hx2p_int,
            integral_const_mul, integral_const_mul, integral_sub hxp_int hxq_int,
            integral_sub hp_int hq_int, hmean, hmass]
          ring
        have hle : ∫ x, x ^ 2 * p x ≤ ∫ x, x ^ 2 * q x := by
          have h0 : 0 ≤ ∫ x, g x := integral_nonneg hg_nn
          linarith
        refine ⟨hle, fun heq ↦ ?_⟩
        have hae_g := (integral_eq_zero_iff_of_nonneg hg_nn hg_int).mp (by linarith)
        have hae_ne : ∀ᵐ x ∂volume, x ≠ x₁ ∧ x ≠ x₂ :=
          (by rw [ae_iff]; simp : ∀ᵐ x ∂volume, x ≠ x₁).and
            (by rw [ae_iff]; simp : ∀ᵐ x ∂volume, x ≠ x₂)
        filter_upwards [hae_g, hae_ne] with x hxg ⟨hx1, hx2⟩
        dsimp [g] at hxg
        simp only [neg_eq_zero, mul_eq_zero] at hxg
        rcases hxg with (h1 | h2) | h3
        · exact absurd (sub_eq_zero.mp h1) hx1
        · exact absurd (sub_eq_zero.mp h2) hx2
        · exact sub_eq_zero.mp h3
      · refine hae_imp (ae_eq_of_affine_mul_nonneg hp_int hq_int hxp_int hxq_int hmass hmean
          (a := 1) (b := -sInf I) one_ne_zero fun x ↦ ?_)
        rw [one_mul, ← sub_eq_add_neg]
        rcases lt_trichotomy x (sInf I) with hlt | rfl | hgt
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le)
            (sub_nonpos.mpr (hpq_le x fun hx ↦ not_le_of_gt hlt (csInf_le hbl hx)))
        · simp
        · rcases exists_lt_of_csInf_lt hne hgt with ⟨a, ha, hax⟩
          rcases not_bddAbove_iff.mp hba x with ⟨b, hb, hxb⟩
          exact mul_nonneg (sub_nonneg.mpr hgt.le)
            (sub_nonneg.mpr (hord.out ha hb ⟨hax.le, hxb.le⟩).2)
    · by_cases hba : BddAbove I
      · refine hae_imp (ae_eq_of_affine_mul_nonneg hp_int hq_int hxp_int hxq_int hmass hmean
          (a := -1) (b := sSup I) (by norm_num) fun x ↦ ?_)
        have hlin : -1 * x + sSup I = sSup I - x := by ring
        rw [hlin]
        rcases lt_trichotomy x (sSup I) with hlt | rfl | hgt
        · rcases not_bddBelow_iff.mp hbl x with ⟨a, ha, hax⟩
          rcases exists_lt_of_lt_csSup hne hlt with ⟨b, hb, hxb⟩
          exact mul_nonneg (sub_nonneg.mpr hlt.le)
            (sub_nonneg.mpr (hord.out ha hb ⟨hax.le, hxb.le⟩).2)
        · simp
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hgt.le)
            (sub_nonpos.mpr (hpq_le x fun hx ↦ not_le_of_gt hgt (le_csSup hba hx)))
      · have hnn : ∀ x, 0 ≤ p x - q x := fun x ↦ by
          rcases not_bddBelow_iff.mp hbl x with ⟨a, ha, hax⟩
          rcases not_bddAbove_iff.mp hba x with ⟨b, hb, hxb⟩
          exact sub_nonneg.mpr (hord.out ha hb ⟨hax.le, hxb.le⟩).2
        have hzero : ∫ x, (p x - q x) = 0 := by rw [integral_sub hp_int hq_int, hmass, sub_self]
        have hae := (integral_eq_zero_iff_of_nonneg hnn (hp_int.sub hq_int)).mp hzero
        exact hae_imp (hae.mono fun x hx ↦ sub_eq_zero.mp hx)
  · have hnn : ∀ x, 0 ≤ q x - p x := fun x ↦
      sub_nonneg.mpr (hpq_le x fun hx ↦ hne ⟨x, hx⟩)
    have hzero : ∫ x, (q x - p x) = 0 := by rw [integral_sub hq_int hp_int, hmass, sub_self]
    have hae := (integral_eq_zero_iff_of_nonneg hnn (hq_int.sub hp_int)).mp hzero
    exact hae_imp (hae.mono fun x hx ↦ (sub_eq_zero.mp hx).symm)

end SingleCrossingComparison

section UnconstrainedVariance

private lemma logConcave_const_mul_mul_exp_affine {f : ℝ → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)))
    {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) :
    TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (c * f x * Real.exp (a * x + b))) := by
  have hexp : TauCeti.LogConcave (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (a * x + b))) := by
    rw [TauCeti.logConcave_ofReal_exp_iff]
    refine ⟨convex_univ, fun x _ y _ t s _ _ hts ↦ ?_⟩
    simp only [smul_eq_mul]
    have hlin : a * (t * x + s * y) + b = t * (a * x + b) + s * (a * y + b) := by
      calc a * (t * x + s * y) + b = a * (t * x + s * y) + (t + s) * b := by rw [hts, one_mul]
        _ = t * (a * x + b) + s * (a * y + b) := by ring
    exact hlin.ge
  have hprod := ((TauCeti.logConcave_const (ENNReal.ofReal c)).mul hf_lc).mul hexp
  have heq : ((fun _ : ℝ ↦ ENNReal.ofReal c) * (fun x ↦ ENNReal.ofReal (f x)) *
        (fun x ↦ ENNReal.ofReal (Real.exp (a * x + b)))) =
      fun x ↦ ENNReal.ofReal (c * f x * Real.exp (a * x + b)) := by
    ext x
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (mul_nonneg hc (hf_nn x))]
  rwa [heq] at hprod

private lemma normalized_density_moments {θ : ℝ} {f : ℝ → ℝ}
    (hf_int : Integrable f (gaussianReal θ 1))
    (hxf_int : Integrable (fun x ↦ x * f x) (gaussianReal θ 1))
    (hx2_int : Integrable (fun x ↦ x ^ 2 * f x) (gaussianReal θ 1))
    (hmean : ∫ x, x * f x ∂gaussianReal θ 1 = 0)
    (hZpos : 0 < ∫ x, f x ∂gaussianReal θ 1) :
    let Z : ℝ := ∫ x, f x ∂gaussianReal θ 1
    let p : ℝ → ℝ := fun x ↦ Z⁻¹ * (gaussianPDFReal θ 1 x * f x)
    Integrable p ∧ Integrable (fun x ↦ x * p x) ∧ Integrable (fun x ↦ x ^ 2 * p x) ∧
      (∫ x, p x = 1) ∧ (∫ x, x * p x = 0) ∧
      (∫ x, x ^ 2 * p x = Z⁻¹ * ∫ x, x ^ 2 * f x ∂gaussianReal θ 1) := by
  intro Z p
  have hp : Integrable p := (integrable_mul_gaussianPDFReal hf_int).const_mul Z⁻¹
  have hxp_eq : (fun x ↦ x * p x) = fun x ↦ Z⁻¹ * (gaussianPDFReal θ 1 x * (x * f x)) := by
    ext x; dsimp [p]; ring
  have hx2p_eq : (fun x ↦ x ^ 2 * p x) =
      fun x ↦ Z⁻¹ * (gaussianPDFReal θ 1 x * (x ^ 2 * f x)) := by
    ext x; dsimp [p]; ring
  have hxp : Integrable (fun x ↦ x * p x) := by
    rw [hxp_eq]; exact (integrable_mul_gaussianPDFReal hxf_int).const_mul Z⁻¹
  have hx2p : Integrable (fun x ↦ x ^ 2 * p x) := by
    rw [hx2p_eq]; exact (integrable_mul_gaussianPDFReal hx2_int).const_mul Z⁻¹
  have hmass : ∫ x, p x = 1 := by
    dsimp [p]
    rw [integral_const_mul, ← integral_gaussianReal_eq_mul, inv_mul_cancel₀ hZpos.ne']
  have hmean' : ∫ x, x * p x = 0 := by
    rw [hxp_eq, integral_const_mul, ← integral_gaussianReal_eq_mul, hmean, mul_zero]
  have hsq : ∫ x, x ^ 2 * p x = Z⁻¹ * ∫ x, x ^ 2 * f x ∂gaussianReal θ 1 := by
    rw [hx2p_eq, integral_const_mul, ← integral_gaussianReal_eq_mul]
  exact ⟨hp, hxp, hx2p, hmass, hmean', hsq⟩

private lemma integral_sq_mul_gaussianReal_le_and_eq_imp
    (θ : ℝ) {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)))
    (hf_int : Integrable f (gaussianReal θ 1))
    (hxf_int : Integrable (fun x ↦ x * f x) (gaussianReal θ 1))
    (hmean : ∫ x, x * f x ∂gaussianReal θ 1 = 0) :
    Integrable (fun x ↦ x ^ 2 * f x) (gaussianReal θ 1) ∧
      (∫ x, x ^ 2 * f x ∂gaussianReal θ 1 ≤ ∫ x, f x ∂gaussianReal θ 1) ∧
      (∫ x, x ^ 2 * f x ∂gaussianReal θ 1 = ∫ x, f x ∂gaussianReal θ 1 →
        ∃ c : ℝ, 0 ≤ c ∧ f =ᵐ[volume] fun x ↦ c * Real.exp (-θ * x)) := by
  have hx2_int := integrable_sq_mul_gaussianReal_of_logConcave θ hf_meas hf_nn hf_lc hf_int
  refine ⟨hx2_int, ?_⟩
  let Z : ℝ := ∫ x, f x ∂gaussianReal θ 1
  rcases eq_or_lt_of_le (integral_nonneg hf_nn : 0 ≤ Z) with hZ0 | hZpos
  · have hae_g : f =ᵐ[gaussianReal θ 1] 0 :=
      (integral_eq_zero_iff_of_nonneg hf_nn hf_int).mp hZ0.symm
    have hae_v : f =ᵐ[volume] 0 := gaussianReal_absolutelyContinuous' θ one_ne_zero hae_g
    have hsq0_ae : (fun x ↦ x ^ 2 * f x) =ᵐ[gaussianReal θ 1] 0 :=
      hae_g.mono fun x hx ↦ by change f x = 0 at hx; simp [hx]
    have hsq0 : ∫ x, x ^ 2 * f x ∂gaussianReal θ 1 = 0 := by
      rw [integral_congr_ae hsq0_ae]; simp
    refine ⟨by linarith, fun _ ↦ ⟨0, le_rfl,
      hae_v.mono fun x hx ↦ by change f x = 0 at hx; simp [hx]⟩⟩
  · let p : ℝ → ℝ := fun x ↦ Z⁻¹ * (gaussianPDFReal θ 1 x * f x)
    let q : ℝ → ℝ := gaussianPDFReal 0 1
    have hpm := normalized_density_moments hf_int hxf_int hx2_int hmean hZpos
    have hconv : Convex ℝ {x ∈ (Set.univ : Set ℝ) | q x ≤ p x} := by
      have hlc_r := logConcave_const_mul_mul_exp_affine hf_nn hf_lc
        (inv_nonneg.mpr hZpos.le) θ (-(θ ^ 2) / 2)
      have hset : {x ∈ (Set.univ : Set ℝ) | q x ≤ p x} =
          {x : ℝ | (1 : ℝ≥0∞) ≤
            ENNReal.ofReal (Z⁻¹ * f x * Real.exp (θ * x + -(θ ^ 2) / 2))} := by
        ext x
        simp only [mem_ofPred_eq, mem_univ, true_and]
        have hqpos : 0 < q x := gaussianPDFReal_pos 0 1 x one_ne_zero
        have hratio : p x / q x = Z⁻¹ * f x * Real.exp (θ * x + -(θ ^ 2) / 2) := by
          dsimp [p, q]
          rw [mul_div_assoc, mul_comm (gaussianPDFReal θ 1 x), mul_div_assoc,
            gaussianPDFReal_div_gaussianPDFReal θ 0 x]
          have : (θ - 0) * x + (0 ^ 2 - θ ^ 2) / 2 = θ * x + -(θ ^ 2) / 2 := by ring
          rw [this]; ring
        rw [← hratio, ← ENNReal.ofReal_one,
          ENNReal.ofReal_le_ofReal_iff (div_nonneg
            (mul_nonneg (inv_nonneg.mpr hZpos.le)
              (mul_nonneg (gaussianPDFReal_nonneg θ 1 x) (hf_nn x))) hqpos.le),
          one_le_div hqpos]
      rw [hset]; exact hlc_r.convex_ge 1
    have hcmp := ae_eq_of_convex_le_set_single_crossing hpm.1 (integrable_gaussianPDFReal 0 1)
      hpm.2.1 (integrable_id_gaussianPDFReal 0) hpm.2.2.1 (integrable_sq_gaussianPDFReal 0)
      (by rw [hpm.2.2.2.1, integral_gaussianPDFReal_eq_one 0 one_ne_zero])
      (by rw [hpm.2.2.2.2.1, integral_id_gaussianPDFReal]) (by simp) hconv
    have hle : ∫ x, x ^ 2 * f x ∂gaussianReal θ 1 ≤ Z := by
      have h1 : Z⁻¹ * ∫ x, x ^ 2 * f x ∂gaussianReal θ 1 ≤ 1 := by
        rw [← hpm.2.2.2.2.2, ← integral_sq_gaussianPDFReal]; exact hcmp.1
      have h2 := mul_le_mul_of_nonneg_left h1 hZpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hZpos.ne', one_mul, mul_one] at h2
    refine ⟨hle, fun heq ↦ ?_⟩
    have hae := hcmp.2 (by
      rw [hpm.2.2.2.2.2, integral_sq_gaussianPDFReal, heq, inv_mul_cancel₀ hZpos.ne'])
    refine ⟨Z * Real.exp (θ ^ 2 / 2), by positivity, ?_⟩
    filter_upwards [hae] with x hx
    have hpdf : 0 < gaussianPDFReal θ 1 x := gaussianPDFReal_pos θ 1 x one_ne_zero
    have hmul : gaussianPDFReal θ 1 x * f x = Z * gaussianPDFReal 0 1 x := by
      calc gaussianPDFReal θ 1 x * f x
          = Z * (Z⁻¹ * (gaussianPDFReal θ 1 x * f x)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hZpos.ne', one_mul]
        _ = Z * gaussianPDFReal 0 1 x := by rw [hx]
    have h1 : f x = Z * (gaussianPDFReal 0 1 x / gaussianPDFReal θ 1 x) := by
      rw [mul_div_assoc', ← hmul, mul_div_cancel_left₀ _ hpdf.ne']
    rw [h1, gaussianPDFReal_div_gaussianPDFReal 0 θ x, mul_assoc, ← Real.exp_add]
    congr 2; ring

/-- One-dimensional log-concave Gaussian variance inequality: if `f : ℝ → ℝ` is measurable,
nonnegative, log-concave, and centered (`∫ x, x * f x ∂gaussianReal θ 1 = 0`), then
`x ↦ x ^ 2 * f x` is integrable under `gaussianReal θ 1` and
`∫ x, x ^ 2 * f x ∂gaussianReal θ 1 ≤ ∫ x, f x ∂gaussianReal θ 1`. -/
theorem integral_sq_mul_gaussianReal_le_of_logConcave
    (θ : ℝ) {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)))
    (hf_int : Integrable f (gaussianReal θ 1))
    (hxf_int : Integrable (fun x ↦ x * f x) (gaussianReal θ 1))
    (hmean : ∫ x, x * f x ∂gaussianReal θ 1 = 0) :
    Integrable (fun x ↦ x ^ 2 * f x) (gaussianReal θ 1) ∧
      ∫ x, x ^ 2 * f x ∂gaussianReal θ 1 ≤ ∫ x, f x ∂gaussianReal θ 1 :=
  let h := integral_sq_mul_gaussianReal_le_and_eq_imp θ hf_meas hf_nn hf_lc hf_int hxf_int hmean
  ⟨h.1, h.2.1⟩

/-- Exact equality characterization for `integral_sq_mul_gaussianReal_le_of_logConcave`:
equality holds if and only if `f` agrees almost everywhere with `x ↦ c * Real.exp (-θ * x)` for
some nonnegative constant `c`. -/
theorem integral_sq_mul_gaussianReal_eq_iff_of_logConcave
    (θ : ℝ) {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)))
    (hf_int : Integrable f (gaussianReal θ 1))
    (hxf_int : Integrable (fun x ↦ x * f x) (gaussianReal θ 1))
    (hmean : ∫ x, x * f x ∂gaussianReal θ 1 = 0) :
    ∫ x, x ^ 2 * f x ∂gaussianReal θ 1 = ∫ x, f x ∂gaussianReal θ 1 ↔
      ∃ c : ℝ, 0 ≤ c ∧ f =ᵐ[volume] fun x ↦ c * Real.exp (-θ * x) := by
  constructor
  · exact (integral_sq_mul_gaussianReal_le_and_eq_imp
      θ hf_meas hf_nn hf_lc hf_int hxf_int hmean).2.2
  · rintro ⟨c, -, hae⟩
    have hae_g : f =ᵐ[gaussianReal θ 1] fun x ↦ c * Real.exp (-θ * x) :=
      gaussianReal_absolutelyContinuous θ one_ne_zero hae
    have hsq_ae : (fun x ↦ x ^ 2 * f x) =ᵐ[gaussianReal θ 1]
        fun x ↦ x ^ 2 * (c * Real.exp (-θ * x)) :=
      hae_g.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]
    rw [integral_congr_ae hsq_ae, integral_congr_ae hae_g,
      integral_gaussianReal_eq_mul, integral_gaussianReal_eq_mul]
    have h1 : (fun x : ℝ ↦ gaussianPDFReal θ 1 x * (x ^ 2 * (c * Real.exp (-θ * x)))) =
        fun x ↦ (c * Real.exp (-(θ ^ 2 / 2))) * (x ^ 2 * gaussianPDFReal 0 1 x) := by
      ext x
      calc gaussianPDFReal θ 1 x * (x ^ 2 * (c * Real.exp (-θ * x)))
          = c * x ^ 2 * (gaussianPDFReal θ 1 x * Real.exp (-θ * x)) := by ring
        _ = (c * Real.exp (-(θ ^ 2 / 2))) * (x ^ 2 * gaussianPDFReal 0 1 x) := by
            rw [gaussianPDFReal_mul_exp_neg]; ring
    have h2 : (fun x : ℝ ↦ gaussianPDFReal θ 1 x * (c * Real.exp (-θ * x))) =
        fun x ↦ (c * Real.exp (-(θ ^ 2 / 2))) * gaussianPDFReal 0 1 x := by
      ext x
      calc gaussianPDFReal θ 1 x * (c * Real.exp (-θ * x))
          = c * (gaussianPDFReal θ 1 x * Real.exp (-θ * x)) := by ring
        _ = (c * Real.exp (-(θ ^ 2 / 2))) * gaussianPDFReal 0 1 x := by
            rw [gaussianPDFReal_mul_exp_neg]; ring
    rw [h1, h2, integral_const_mul, integral_const_mul, integral_sq_gaussianPDFReal,
      integral_gaussianPDFReal_eq_one 0 one_ne_zero]

/-- Centered standard-Gaussian equality characterization: for `θ = 0`, equality holds in
`MeasureTheory.integral_sq_mul_gaussianReal_le_of_logConcave` if and only if `f` is almost
everywhere equal to a nonnegative constant. -/
theorem integral_sq_mul_gaussianReal_zero_one_eq_iff_of_logConcave
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)))
    (hf_int : Integrable f (gaussianReal 0 1))
    (hxf_int : Integrable (fun x ↦ x * f x) (gaussianReal 0 1))
    (hmean : ∫ x, x * f x ∂gaussianReal 0 1 = 0) :
    ∫ x, x ^ 2 * f x ∂gaussianReal 0 1 = ∫ x, f x ∂gaussianReal 0 1 ↔
      ∃ c : ℝ, 0 ≤ c ∧ f =ᵐ[volume] fun _ ↦ c := by
  simpa using integral_sq_mul_gaussianReal_eq_iff_of_logConcave
    0 hf_meas hf_nn hf_lc hf_int hxf_int hmean

/-- Explicit sharpness witness for `MeasureTheory.integral_sq_mul_gaussianReal_le_of_logConcave`
at `θ = 1` with `f x = Real.exp (-x)`: all hypotheses hold, exact equality is attained, and
both integrals equal `Real.exp (-(1 / 2))`. -/
theorem integral_sq_mul_exp_neg_gaussianReal_one_one :
    Measurable (fun x : ℝ ↦ Real.exp (-x)) ∧
      (∀ x : ℝ, 0 ≤ Real.exp (-x)) ∧
      TauCeti.LogConcave (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-x))) ∧
      Integrable (fun x : ℝ ↦ Real.exp (-x)) (gaussianReal 1 1) ∧
      Integrable (fun x : ℝ ↦ x * Real.exp (-x)) (gaussianReal 1 1) ∧
      (∫ x : ℝ, x * Real.exp (-x) ∂gaussianReal 1 1 = 0) ∧
      (∫ x : ℝ, x ^ 2 * Real.exp (-x) ∂gaussianReal 1 1 =
        ∫ x : ℝ, Real.exp (-x) ∂gaussianReal 1 1) ∧
      (∫ x : ℝ, Real.exp (-x) ∂gaussianReal 1 1 = Real.exp (-(1 / 2 : ℝ))) := by
  have hmeas : Measurable (fun x : ℝ ↦ Real.exp (-x)) := Real.measurable_exp.comp measurable_neg
  have hnn : ∀ x : ℝ, 0 ≤ Real.exp (-x) := fun x ↦ (Real.exp_pos (-x)).le
  have hlc : TauCeti.LogConcave (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-x))) := by
    rw [TauCeti.logConcave_ofReal_exp_iff]
    exact ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-x)) (gaussianReal 1 1) := by
    simpa using integrable_exp_mul_gaussianReal (μ := 1) (v := 1) (-1)
  have hfun : (fun x : ℝ ↦ gaussianPDFReal 1 1 x * (x * Real.exp (-x))) =
      fun x ↦ Real.exp (-(1 / 2 : ℝ)) * (x * gaussianPDFReal 0 1 x) := by
    ext x
    have h := gaussianPDFReal_mul_exp_neg 1 x
    simp only [neg_mul, one_mul, one_pow] at h
    calc gaussianPDFReal 1 1 x * (x * Real.exp (-x))
        = x * (gaussianPDFReal 1 1 x * Real.exp (-x)) := by ring
      _ = Real.exp (-(1 / 2 : ℝ)) * (x * gaussianPDFReal 0 1 x) := by rw [h]; ring
  have hxint : Integrable (fun x : ℝ ↦ x * Real.exp (-x)) (gaussianReal 1 1) := by
    rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
    change Integrable (fun x : ℝ ↦ gaussianPDFReal 1 1 x * (x * Real.exp (-x)))
    rw [hfun]; exact (integrable_id_gaussianPDFReal 0).const_mul _
  have hmean : ∫ x : ℝ, x * Real.exp (-x) ∂gaussianReal 1 1 = 0 := by
    rw [integral_gaussianReal_eq_mul, hfun, integral_const_mul, integral_id_gaussianPDFReal,
      mul_zero]
  have hval : ∫ x : ℝ, Real.exp (-x) ∂gaussianReal 1 1 = Real.exp (-(1 / 2 : ℝ)) := by
    rw [integral_gaussianReal_eq_mul]
    have h0 : (fun x : ℝ ↦ gaussianPDFReal 1 1 x * Real.exp (-x)) =
        fun x ↦ Real.exp (-(1 / 2 : ℝ)) * gaussianPDFReal 0 1 x :=
      funext fun x ↦ by simpa using gaussianPDFReal_mul_exp_neg 1 x
    rw [h0, integral_const_mul, integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one]
  have heq : ∫ x : ℝ, x ^ 2 * Real.exp (-x) ∂gaussianReal 1 1 =
      ∫ x : ℝ, Real.exp (-x) ∂gaussianReal 1 1 :=
    (integral_sq_mul_gaussianReal_eq_iff_of_logConcave 1 hmeas hnn hlc hint hxint hmean).mpr
      ⟨1, zero_le_one, Filter.Eventually.of_forall fun _ ↦ by simp⟩
  exact ⟨hmeas, hnn, hlc, hint, hxint, hmean, heq, hval⟩

end UnconstrainedVariance

section TruncatedGaussianCalibration

private noncomputable def gaussHazard (t : ℝ) : ℝ :=
  gaussianPDFReal 0 1 t / cdf (gaussianReal 0 1) t

private noncomputable def gaussShift (t : ℝ) : ℝ := t + gaussHazard t

private noncomputable def gaussTailInt (u : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), Real.exp (-u * y - y ^ 2 / 2)

private lemma gaussHazard_pos (t : ℝ) : 0 < gaussHazard t :=
  div_pos (gaussianPDFReal_pos 0 1 t one_ne_zero)
    (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero t)

private lemma continuous_gaussShift : Continuous gaussShift := by
  have hpdf : Continuous (gaussianPDFReal 0 1) := continuous_iff_continuousAt.mpr fun x ↦
    (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x).continuousAt
  have hcdf : Continuous (cdf (gaussianReal 0 1)) := continuous_iff_continuousAt.mpr fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  exact continuous_id.add (hpdf.div hcdf fun x ↦
    (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x).ne')

private lemma gaussianPDFReal_zero_one_add (u y : ℝ) :
    gaussianPDFReal 0 1 (u + y) = gaussianPDFReal 0 1 u * Real.exp (-u * y - y ^ 2 / 2) := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one,
    TauCeti.Probability.gaussianPDFReal_zero_one, mul_assoc, ← Real.exp_add]
  congr 2; ring

private lemma integrableOn_exp_tail (u : ℝ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-u * y - y ^ 2 / 2)) (Ioi 0) := by
  have hpos := (gaussianPDFReal_pos 0 1 u one_ne_zero).ne'
  have h2 : (fun y : ℝ ↦ Real.exp (-u * y - y ^ 2 / 2)) =
      fun y ↦ (gaussianPDFReal 0 1 u)⁻¹ * gaussianPDFReal 0 1 (y + u) := funext fun y ↦ by
    rw [add_comm y u, gaussianPDFReal_zero_one_add, inv_mul_cancel_left₀ hpos]
  rw [h2]; exact (((integrable_gaussianPDFReal 0 1).comp_add_right u).const_mul _).integrableOn

private lemma integrableOn_mul_exp_tail (u : ℝ) :
    IntegrableOn (fun y : ℝ ↦ y * Real.exp (-u * y - y ^ 2 / 2)) (Ioi 0) := by
  have hpos := (gaussianPDFReal_pos 0 1 u one_ne_zero).ne'
  have h1 := (integrable_id_gaussianPDFReal 0).comp_add_right u
  have h2 := ((integrable_gaussianPDFReal 0 1).comp_add_right u).const_mul u
  have hfun : (fun y : ℝ ↦ y * Real.exp (-u * y - y ^ 2 / 2)) =
      fun y ↦ (gaussianPDFReal 0 1 u)⁻¹ *
        ((y + u) * gaussianPDFReal 0 1 (y + u) - u * gaussianPDFReal 0 1 (y + u)) := by
    ext y
    have hadd := gaussianPDFReal_zero_one_add u y
    rw [add_comm u y] at hadd; rw [hadd]; field_simp [hpos]; ring
  rw [hfun]
  exact (((h1.sub h2).const_mul _).congr (Filter.Eventually.of_forall fun _ ↦ rfl)).integrableOn

private lemma cdf_neg_eq_pdf_mul_gaussTailInt (u : ℝ) :
    cdf (gaussianReal 0 1) (-u) = gaussianPDFReal 0 1 (-u) * gaussTailInt u := by
  have h1 := TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero u
  simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one] at h1
  rw [← h1]
  have hshift : ∫ x in Ioi u, gaussianPDFReal 0 1 x =
      ∫ y in Ioi (0 : ℝ), gaussianPDFReal 0 1 (u + y) := by
    have h := integral_add_left_eq_self (μ := volume)
      (fun x ↦ (Ioi u).indicator (gaussianPDFReal 0 1) x) u
    have hind : (fun y : ℝ ↦ (Ioi u).indicator (gaussianPDFReal 0 1) (u + y)) =
        (Ioi (0 : ℝ)).indicator (fun y ↦ gaussianPDFReal 0 1 (u + y)) := by
      ext y; by_cases hy : 0 < y
      · simp [Set.indicator_of_mem, hy, show u < u + y by linarith]
      · simp [Set.indicator_of_notMem, hy, show ¬ u < u + y by linarith]
    rw [← integral_indicator measurableSet_Ioi, ← h, hind, integral_indicator measurableSet_Ioi]
  rw [hshift]
  have hfun : (fun y : ℝ ↦ gaussianPDFReal 0 1 (u + y)) =
      fun y ↦ gaussianPDFReal 0 1 u * Real.exp (-u * y - y ^ 2 / 2) :=
    funext fun y ↦ gaussianPDFReal_zero_one_add u y
  rw [hfun, integral_const_mul, TauCeti.Probability.gaussianPDFReal_zero_neg]; rfl

private lemma gaussTailInt_pos (u : ℝ) : 0 < gaussTailInt u := by
  have h := cdf_neg_eq_pdf_mul_gaussTailInt u
  have hcdf := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-u)
  have hpdf := gaussianPDFReal_pos 0 1 (-u) one_ne_zero
  nlinarith

private lemma gaussHazard_neg_eq_inv_gaussTailInt (u : ℝ) :
    gaussHazard (-u) = (gaussTailInt u)⁻¹ := by
  dsimp [gaussHazard]
  rw [cdf_neg_eq_pdf_mul_gaussTailInt u, div_mul_eq_div_div,
    div_self (gaussianPDFReal_pos 0 1 (-u) one_ne_zero).ne', one_div]

private lemma one_sub_mul_gaussTailInt_eq (u : ℝ) :
    1 - u * gaussTailInt u = ∫ y in Ioi (0 : ℝ), y * Real.exp (-u * y - y ^ 2 / 2) := by
  have hderiv : ∀ y ∈ Ici (0 : ℝ),
      HasDerivAt (fun z : ℝ ↦ -Real.exp (-u * z - z ^ 2 / 2))
        ((u + y) * Real.exp (-u * y - y ^ 2 / 2)) y := fun y _ ↦ by
    have hpoly : HasDerivAt (fun z : ℝ ↦ -u * z - z ^ 2 / 2) (-u - y) y := by
      have h1 : HasDerivAt (fun z : ℝ ↦ -u * z) (-u) y := by
        simpa using (hasDerivAt_id y).const_mul (-u)
      have h2 : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) y y := by
        convert (hasDerivAt_pow 2 y).div_const 2 using 1; ring
      exact h1.sub h2
    convert hpoly.exp.neg using 1; ring
  have h1 := (integrableOn_exp_tail u).const_mul u
  have h2 := integrableOn_mul_exp_tail u
  have hsplit_fun : (fun y : ℝ ↦ (u + y) * Real.exp (-u * y - y ^ 2 / 2)) =
      fun y ↦ u * Real.exp (-u * y - y ^ 2 / 2) + y * Real.exp (-u * y - y ^ 2 / 2) := by
    ext y; ring
  have hint : IntegrableOn (fun y : ℝ ↦ (u + y) * Real.exp (-u * y - y ^ 2 / 2)) (Ioi 0) := by
    rw [hsplit_fun]; exact (h1.add h2).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have htend : Tendsto (fun y : ℝ ↦ -Real.exp (-u * y - y ^ 2 / 2)) atTop (𝓝 0) := by
    have hquad : Tendsto (fun y : ℝ ↦ -u * y - y ^ 2 / 2) atTop atBot := by
      have heq : (fun y : ℝ ↦ -(y * (y / 2 + u))) = fun y ↦ -u * y - y ^ 2 / 2 := by ext y; ring
      rw [← heq]
      refine tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_atTop₀ ?_)
      exact (tendsto_id.atTop_div_const (by norm_num)).atTop_add tendsto_const_nhds
    simpa using (Real.tendsto_exp_atBot.comp hquad).neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simp only [mul_zero, zero_pow two_ne_zero, zero_div, sub_zero, Real.exp_zero, sub_neg_eq_add,
    zero_add] at hftc
  rw [hsplit_fun, integral_add h1 h2, integral_const_mul] at hftc
  change u * gaussTailInt u + ∫ y in Ioi (0 : ℝ), y * Real.exp (-u * y - y ^ 2 / 2) = 1 at hftc
  linarith

private lemma integrableOn_mul_exp_neg_mul {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun y : ℝ ↦ y * Real.exp (-u * y)) (Ioi 0) := by
  have hne : -(u / 2) < 0 := by linarith
  refine ((integrableOn_exp_mul_Ioi hne 0).const_mul (2 / u)).mono'
    (measurable_id.mul (Real.measurable_exp.comp
      (measurable_id.const_mul (-u)))).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun y hy ↦ ?_))
  have hy0 : 0 < y := hy
  rw [Real.norm_of_nonneg (mul_nonneg hy0.le (Real.exp_pos _).le)]
  have hy_le : y ≤ (2 / u) * Real.exp ((u / 2) * y) := by
    have h := mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp ((u / 2) * y)] : (u / 2) * y ≤ Real.exp ((u / 2) * y))
      (by positivity : 0 ≤ 2 / u)
    rwa [show (2 / u) * ((u / 2) * y) = y by field_simp [hu.ne']] at h
  calc y * Real.exp (-u * y)
      ≤ (2 / u) * Real.exp ((u / 2) * y) * Real.exp (-u * y) := by gcongr
    _ = (2 / u) * Real.exp (-(u / 2) * y) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma integral_Ioi_mul_exp_neg_mul {u : ℝ} (hu : 0 < u) :
    ∫ y in Ioi (0 : ℝ), y * Real.exp (-u * y) = (u ^ 2)⁻¹ := by
  let F : ℝ → ℝ := fun y ↦ -(y / u + (u ^ 2)⁻¹) * Real.exp (-u * y)
  have hderiv : ∀ y ∈ Ici (0 : ℝ), HasDerivAt F (y * Real.exp (-u * y)) y := fun y _ ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ -(z / u + (u ^ 2)⁻¹)) (-u⁻¹) y := by
      have ha : HasDerivAt (fun z : ℝ ↦ z / u) u⁻¹ y := by
        simpa [one_div] using (hasDerivAt_id y).div_const u
      exact (ha.add_const (u ^ 2)⁻¹).neg
    have h2 : HasDerivAt (fun z : ℝ ↦ Real.exp (-u * z)) (-u * Real.exp (-u * y)) y := by
      have hlin : HasDerivAt (fun z : ℝ ↦ -u * z) (-u) y := by
        simpa using (hasDerivAt_id y).const_mul (-u)
      convert hlin.exp using 1; ring
    convert h1.mul h2 using 1; field_simp [hu.ne']; ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ ↦ y * Real.exp (-(u * y))) atTop (𝓝 0) := by
      have hcomp : Tendsto (fun y : ℝ ↦ u⁻¹ * ((u * y) ^ 1 * Real.exp (-(u * y))))
          atTop (𝓝 (u⁻¹ * 0)) :=
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (tendsto_id.const_mul_atTop hu)).const_mul u⁻¹
      have heq : (fun y : ℝ ↦ u⁻¹ * ((u * y) ^ 1 * Real.exp (-(u * y)))) =
          fun y ↦ y * Real.exp (-(u * y)) := by ext y; simp only [pow_one]; field_simp [hu.ne']
      rw [heq, mul_zero] at hcomp; exact hcomp
    have h2 : Tendsto (fun y : ℝ ↦ Real.exp (-u * y)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun y : ℝ ↦ -u * y) atTop atBot := by
        have heq : (fun y : ℝ ↦ -(u * y)) = fun y ↦ -u * y := by ext y; ring
        rw [← heq]
        exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hu)
      exact Real.tendsto_exp_atBot.comp hneg
    have hF_eq : F = fun y ↦ -(u⁻¹ * (y * Real.exp (-(u * y)))) -
        (u ^ 2)⁻¹ * Real.exp (-u * y) := by ext y; dsimp [F]; simp only [neg_mul]; ring
    rw [hF_eq]
    simpa using (h1.const_mul u⁻¹).neg.sub (h2.const_mul (u ^ 2)⁻¹)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_mul_exp_neg_mul hu) htend
  have hF0 : F 0 = -(u ^ 2)⁻¹ := by simp [F]
  rw [hF0] at hftc; linarith

private lemma gaussShift_neg_le_two_div {u : ℝ} (hu : 2 ≤ u) :
    gaussShift (-u) ≤ 2 / u := by
  have hu_pos : 0 < u := by linarith
  have hJ_pos : 0 < gaussTailInt u := gaussTailInt_pos u
  have h1 : 1 - u * gaussTailInt u ≤ (u ^ 2)⁻¹ := by
    rw [one_sub_mul_gaussTailInt_eq u, ← integral_Ioi_mul_exp_neg_mul hu_pos]
    refine setIntegral_mono_on (integrableOn_mul_exp_tail u)
      (integrableOn_mul_exp_neg_mul hu_pos) measurableSet_Ioi fun y hy ↦ ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (le_of_lt hy)
  have hinv_le : (u ^ 2)⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJ_ge : (2 * u)⁻¹ ≤ gaussTailInt u := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
  have hshift : gaussShift (-u) = (1 - u * gaussTailInt u) / gaussTailInt u := by
    dsimp [gaussShift]; rw [gaussHazard_neg_eq_inv_gaussTailInt u]; field_simp [hJ_pos.ne']; ring
  rw [hshift]
  calc (1 - u * gaussTailInt u) / gaussTailInt u
      ≤ (u ^ 2)⁻¹ / (2 * u)⁻¹ := div_le_div₀ (by positivity) h1 (by positivity) hJ_ge
    _ = 2 / u := by field_simp [hu_pos.ne']

private lemma exists_gaussShift_eq {ε : ℝ} (hε : 0 < ε) : ∃ t : ℝ, gaussShift t = ε := by
  let u : ℝ := max 2 (3 / ε)
  have hu_pos : 0 < u := by linarith [le_max_left 2 (3 / ε)]
  have ht₁_le : gaussShift (-u) ≤ ε := by
    have h1 := gaussShift_neg_le_two_div (le_max_left 2 (3 / ε))
    have h2 : 2 / u ≤ ε := (div_le_iff₀ hu_pos).mpr
      (by linarith [(div_le_iff₀ hε).mp (le_max_right 2 (3 / ε))])
    linarith
  have ht₂_ge : ε ≤ gaussShift ε := by dsimp [gaussShift]; linarith [gaussHazard_pos ε]
  rcases intermediate_value_Icc (by linarith : -u ≤ ε)
    continuous_gaussShift.continuousOn ⟨ht₁_le, ht₂_ge⟩ with ⟨t, -, ht⟩
  exact ⟨t, ht⟩

private lemma gaussShift_mul_gaussHazard_ge (t : ℝ) :
    (2 * Real.pi)⁻¹ * Real.exp (-(gaussShift t) ^ 2) ≤ gaussShift t * gaussHazard t := by
  by_cases ht : 0 ≤ t
  · have hcdf_pos := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero t
    have hcdf_lt := TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero t
    have hpdf_pos := gaussianPDFReal_pos 0 1 t one_ne_zero
    have hh_ge : gaussianPDFReal 0 1 t ≤ gaussHazard t :=
      (le_div_iff₀ hcdf_pos).mpr (by nlinarith)
    have hg_ge_h : gaussHazard t ≤ gaussShift t := by dsimp [gaussShift]; linarith
    have hsq_le : t ^ 2 ≤ (gaussShift t) ^ 2 := by
      have : t ≤ gaussShift t := by dsimp [gaussShift]; linarith [gaussHazard_pos t]
      nlinarith
    have hpdf_sq : (gaussianPDFReal 0 1 t) ^ 2 = (2 * Real.pi)⁻¹ * Real.exp (-t ^ 2) := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one, mul_pow, inv_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi), ← Real.exp_nat_mul]
      congr 2; ring
    calc (2 * Real.pi)⁻¹ * Real.exp (-(gaussShift t) ^ 2)
        ≤ (2 * Real.pi)⁻¹ * Real.exp (-t ^ 2) := by gcongr
      _ = (gaussianPDFReal 0 1 t) ^ 2 := hpdf_sq.symm
      _ ≤ (gaussHazard t) ^ 2 := by nlinarith
      _ = gaussHazard t * gaussHazard t := sq _
      _ ≤ gaussShift t * gaussHazard t := by gcongr; exact (gaussHazard_pos t).le
  · push Not at ht
    let u : ℝ := -t
    have hu : 0 < u := neg_pos.mpr ht
    let L : ℝ := gaussTailInt u
    have hL : 0 < L := gaussTailInt_pos u
    let w : ℝ → ℝ := fun y ↦ Real.exp (-u * y - y ^ 2 / 2)
    let r : ℝ → ℝ := (Ioc 0 L).indicator (fun _ ↦ (1 : ℝ))
    have hr_int : IntegrableOn r (Ioi 0) :=
      ((continuous_const.integrableOn_Ioc).integrable_indicator measurableSet_Ioc).integrableOn
    have hxr_eq : (fun y : ℝ ↦ y * r y) = (Ioc 0 L).indicator (fun y : ℝ ↦ y) := by
      ext y; by_cases hy : y ∈ Ioc 0 L <;> simp [r, hy]
    have hxr_int : IntegrableOn (fun y : ℝ ↦ y * r y) (Ioi 0) := by
      rw [hxr_eq]
      exact ((continuous_id.integrableOn_Ioc).integrable_indicator measurableSet_Ioc).integrableOn
    have hr_val : ∫ y in Ioi (0 : ℝ), r y = L := by
      dsimp [r]
      rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
        setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hL.le, sub_zero]
    have hxr_val : ∫ y in Ioi (0 : ℝ), y * r y = L ^ 2 / 2 := by
      rw [hxr_eq, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
        ← intervalIntegral.integral_of_le hL.le, integral_id]; ring
    have hnonneg : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ (y - L) * (w y - r y) := fun y hy ↦ by
      dsimp [r]
      by_cases hyL : y ≤ L
      · have hyIoc : y ∈ Ioc 0 L := ⟨hy, hyL⟩
        rw [Set.indicator_of_mem hyIoc]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hyL)
          (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) < y from hy])))
      · have hyNot : y ∉ Ioc 0 L := fun h ↦ hyL h.2
        rw [Set.indicator_of_notMem hyNot, sub_zero]
        exact mul_nonneg (sub_nonneg.mpr (le_of_not_ge hyL)) (Real.exp_pos _).le
    have hA : IntegrableOn (fun y : ℝ ↦ y * w y - y * r y) (Ioi 0) :=
      ((integrableOn_mul_exp_tail u).sub hxr_int).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hB : IntegrableOn (fun y : ℝ ↦ L * (w y - r y)) (Ioi 0) :=
      (((integrableOn_exp_tail u).sub hr_int).const_mul L).congr
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have h0 : 0 ≤ ∫ y in Ioi (0 : ℝ), (y - L) * (w y - r y) :=
      setIntegral_nonneg measurableSet_Ioi hnonneg
    have heval : ∫ y in Ioi (0 : ℝ), (y - L) * (w y - r y) =
        (∫ y in Ioi (0 : ℝ), y * w y) - L ^ 2 / 2 := by
      have hfun : (fun y : ℝ ↦ (y - L) * (w y - r y)) =
          fun y ↦ (y * w y - y * r y) - L * (w y - r y) := by ext y; ring
      rw [hfun, integral_sub hA hB, integral_sub (integrableOn_mul_exp_tail u) hxr_int,
        integral_const_mul, integral_sub (integrableOn_exp_tail u) hr_int, hxr_val, hr_val]
      change (∫ y in Ioi (0 : ℝ), y * w y) - L ^ 2 / 2 - L * (L - L) = _
      ring
    have h1uL : L ^ 2 / 2 ≤ 1 - u * L := by rw [one_sub_mul_gaussTailInt_eq u]; linarith
    have hgh_ge : (1 / 2 : ℝ) ≤ gaussShift t * gaussHazard t := by
      rw [show t = -u by dsimp [u]; ring]
      have hh : gaussHazard (-u) = L⁻¹ := gaussHazard_neg_eq_inv_gaussTailInt u
      have hg : gaussShift (-u) = (1 - u * L) / L := by
        dsimp [gaussShift]; rw [hh]; field_simp [hL.ne']; ring
      rw [hg, hh, show (1 - u * L) / L * L⁻¹ = (1 - u * L) / L ^ 2 by field_simp [hL.ne'],
        le_div_iff₀ (sq_pos_of_pos hL)]
      linarith
    have hpi : (2 * Real.pi)⁻¹ ≤ (1 / 2 : ℝ) := by
      rw [one_div, inv_le_inv₀ (by positivity) (by norm_num)]; linarith [Real.pi_gt_three]
    calc (2 * Real.pi)⁻¹ * Real.exp (-(gaussShift t) ^ 2)
        ≤ (2 * Real.pi)⁻¹ * 1 := by gcongr; exact Real.exp_le_one_iff.mpr (by nlinarith)
      _ ≤ 1 / 2 := by linarith
      _ ≤ gaussShift t * gaussHazard t := hgh_ge

private lemma truncatedGaussian_moments {ε t : ℝ} (ht : gaussShift t = ε) :
    let θ' : ℝ := gaussHazard t
    let q : ℝ → ℝ := (Iic ε).indicator (fun x ↦ (cdf (gaussianReal 0 1) t)⁻¹ *
      gaussianPDFReal θ' 1 x)
    Integrable q ∧ Integrable (fun x ↦ x * q x) ∧ Integrable (fun x ↦ x ^ 2 * q x) ∧
      (∫ x, q x = 1) ∧ (∫ x, x * q x = 0) ∧
      (∫ x, x ^ 2 * q x = 1 - gaussShift t * gaussHazard t) := by
  intro θ' q
  have hΦpos := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero t
  have hεt : t + θ' = ε := ht
  have hshift_set : ∀ (g : ℝ → ℝ), ∫ x in Iic ε, g x = ∫ y in Iic t, g (y + θ') := fun g ↦ by
    have h := integral_add_right_eq_self (μ := volume) (fun x ↦ (Iic ε).indicator g x) θ'
    have hind : (fun y : ℝ ↦ (Iic ε).indicator g (y + θ')) =
        (Iic t).indicator (fun y ↦ g (y + θ')) := by
      ext y; by_cases hy : y ≤ t
      · simp [Set.indicator_of_mem, hy, show y + θ' ≤ ε by linarith]
      · simp [Set.indicator_of_notMem, hy, show ¬ y + θ' ≤ ε by linarith]
    rw [← integral_indicator measurableSet_Iic, ← h, hind, integral_indicator measurableSet_Iic]
  have hpdf_shift : ∀ y : ℝ, gaussianPDFReal θ' 1 (y + θ') = gaussianPDFReal 0 1 y := fun y ↦ by
    rw [gaussianPDFReal_add, sub_self]
  have hxq_eq : (fun x ↦ x * q x) =
      (Iic ε).indicator (fun x ↦ (cdf (gaussianReal 0 1) t)⁻¹ *
        (x * gaussianPDFReal θ' 1 x)) := by
    ext x; by_cases hx : x ∈ Iic ε <;> simp [q, hx]; ring
  have hx2q_eq : (fun x ↦ x ^ 2 * q x) =
      (Iic ε).indicator (fun x ↦ (cdf (gaussianReal 0 1) t)⁻¹ *
        (x ^ 2 * gaussianPDFReal θ' 1 x)) := by
    ext x; by_cases hx : x ∈ Iic ε <;> simp [q, hx]; ring
  have hq_int : Integrable q :=
    ((integrable_gaussianPDFReal θ' 1).const_mul _).indicator measurableSet_Iic
  have hxq_int : Integrable (fun x ↦ x * q x) := by
    rw [hxq_eq]; exact ((integrable_id_gaussianPDFReal θ').const_mul _).indicator measurableSet_Iic
  have hx2q_int : Integrable (fun x ↦ x ^ 2 * q x) := by
    rw [hx2q_eq]; exact ((integrable_sq_gaussianPDFReal θ').const_mul _).indicator measurableSet_Iic
  have hmass : ∫ x, q x = 1 := by
    dsimp [q]
    rw [integral_indicator measurableSet_Iic, integral_const_mul,
      hshift_set (gaussianPDFReal θ' 1)]
    simp_rw [hpdf_shift]
    rw [integral_Iic_gaussianPDFReal_zero_one, inv_mul_cancel₀ hΦpos.ne']
  have hmean : ∫ x, x * q x = 0 := by
    rw [hxq_eq, integral_indicator measurableSet_Iic, integral_const_mul,
      hshift_set (fun x ↦ x * gaussianPDFReal θ' 1 x)]
    simp_rw [hpdf_shift]
    have hadd : (fun y : ℝ ↦ (y + θ') * gaussianPDFReal 0 1 y) =
        fun y ↦ y * gaussianPDFReal 0 1 y + θ' * gaussianPDFReal 0 1 y := by ext y; ring
    rw [hadd, integral_add (integrable_id_gaussianPDFReal 0).integrableOn
        ((integrable_gaussianPDFReal 0 1).const_mul θ').integrableOn,
      integral_const_mul, integral_Iic_mul_gaussianPDFReal_zero_one,
      integral_Iic_gaussianPDFReal_zero_one]
    dsimp [θ', gaussHazard]; field_simp [hΦpos.ne']; ring
  have hsq : ∫ x, x ^ 2 * q x = 1 - gaussShift t * gaussHazard t := by
    rw [hx2q_eq, integral_indicator measurableSet_Iic, integral_const_mul,
      hshift_set (fun x ↦ x ^ 2 * gaussianPDFReal θ' 1 x)]
    simp_rw [hpdf_shift]
    have h1 := (integrable_sq_gaussianPDFReal 0).integrableOn (s := Iic t)
    have h2 : IntegrableOn (fun y : ℝ ↦ (2 * θ') * (y * gaussianPDFReal 0 1 y)) (Iic t) :=
      ((integrable_id_gaussianPDFReal 0).const_mul (2 * θ')).integrableOn
    have h3 : IntegrableOn (fun y : ℝ ↦ θ' ^ 2 * gaussianPDFReal 0 1 y) (Iic t) :=
      ((integrable_gaussianPDFReal 0 1).const_mul (θ' ^ 2)).integrableOn
    have h12 : IntegrableOn (fun y : ℝ ↦
        y ^ 2 * gaussianPDFReal 0 1 y + (2 * θ') * (y * gaussianPDFReal 0 1 y)) (Iic t) :=
      (h1.add h2).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hexpand : (fun y : ℝ ↦ (y + θ') ^ 2 * gaussianPDFReal 0 1 y) =
        fun y ↦ (y ^ 2 * gaussianPDFReal 0 1 y + (2 * θ') * (y * gaussianPDFReal 0 1 y)) +
          θ' ^ 2 * gaussianPDFReal 0 1 y := by ext y; ring
    rw [hexpand, integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
      integral_Iic_sq_mul_gaussianPDFReal_zero_one, integral_Iic_mul_gaussianPDFReal_zero_one,
      integral_Iic_gaussianPDFReal_zero_one]
    dsimp [θ', gaussShift, gaussHazard]; field_simp [hΦpos.ne']; ring
  exact ⟨hq_int, hxq_int, hx2q_int, hmass, hmean, hsq⟩

end TruncatedGaussianCalibration

section TruncatedAndShiftedBounds

private lemma pos_of_support_of_integral_pos {θ ε : ℝ} {f : ℝ → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hxf_int : Integrable (fun x ↦ x * f x) (gaussianReal θ 1))
    (hmean : ∫ x, x * f x ∂gaussianReal θ 1 = 0)
    (hsupp : ∀ x, ε < x → f x = 0) (hZpos : 0 < ∫ x, f x ∂gaussianReal θ 1) :
    0 < ε := by
  by_contra hle; push Not at hle
  have hneg_nn : ∀ x, 0 ≤ -(x * f x) := fun x ↦ by
    rw [neg_nonneg]
    rcases le_or_gt x 0 with hx | hx
    · exact mul_nonpos_of_nonpos_of_nonneg hx (hf_nn x)
    · rw [hsupp x (lt_of_le_of_lt hle hx), mul_zero]
  have hae := (integral_eq_zero_iff_of_nonneg hneg_nn hxf_int.neg).mp
    (by rw [integral_neg, hmean, neg_zero])
  have hae_ne : ∀ᵐ x ∂gaussianReal θ 1, x ≠ 0 := by
    rw [ae_iff]
    simpa using gaussianReal_absolutelyContinuous θ one_ne_zero (measure_singleton 0)
  have hae_f : f =ᵐ[gaussianReal θ 1] 0 := by
    filter_upwards [hae, hae_ne] with x hx hx0
    change -(x * f x) = 0 at hx
    simp only [neg_eq_zero, mul_eq_zero] at hx
    exact hx.resolve_left hx0
  have hZ0 : ∫ x, f x ∂gaussianReal θ 1 = 0 := by rw [integral_congr_ae hae_f]; simp
  linarith

/-- Quantitative truncated-support one-dimensional log-concave Gaussian variance inequality:
if `f : ℝ → ℝ` is measurable, nonnegative, log-concave, centered under `gaussianReal θ 1`,
and vanishes on `(ε, ∞)`, then `∫ x, x ^ 2 * f x ∂gaussianReal θ 1 ≤`
`(1 - (2 * Real.pi)⁻¹ * Real.exp (-ε ^ 2)) * ∫ x, f x ∂gaussianReal θ 1`. -/
theorem integral_sq_mul_gaussianReal_le_of_logConcave_support
    (θ ε : ℝ) {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)))
    (hf_int : Integrable f (gaussianReal θ 1))
    (hxf_int : Integrable (fun x ↦ x * f x) (gaussianReal θ 1))
    (hmean : ∫ x, x * f x ∂gaussianReal θ 1 = 0)
    (hsupp : ∀ x, ε < x → f x = 0) :
    ∫ x, x ^ 2 * f x ∂gaussianReal θ 1 ≤
      (1 - (2 * Real.pi)⁻¹ * Real.exp (-ε ^ 2)) * ∫ x, f x ∂gaussianReal θ 1 := by
  have hx2_int := integrable_sq_mul_gaussianReal_of_logConcave θ hf_meas hf_nn hf_lc hf_int
  let Z : ℝ := ∫ x, f x ∂gaussianReal θ 1
  rcases eq_or_lt_of_le (integral_nonneg hf_nn : 0 ≤ Z) with hZ0 | hZpos
  · have hae_g := (integral_eq_zero_iff_of_nonneg hf_nn hf_int).mp hZ0.symm
    have hsq0_ae : (fun x ↦ x ^ 2 * f x) =ᵐ[gaussianReal θ 1] 0 :=
      hae_g.mono fun x hx ↦ by change f x = 0 at hx; simp [hx]
    have hsq0 : ∫ x, x ^ 2 * f x ∂gaussianReal θ 1 = 0 := by
      rw [integral_congr_ae hsq0_ae]; simp
    rw [hsq0, show ∫ x, f x ∂gaussianReal θ 1 = 0 from hZ0.symm, mul_zero]
  · have hε_pos := pos_of_support_of_integral_pos hf_nn hxf_int hmean hsupp hZpos
    rcases exists_gaussShift_eq hε_pos with ⟨t, ht⟩
    let θ' : ℝ := gaussHazard t
    let Φt : ℝ := cdf (gaussianReal 0 1) t
    have hΦpos : 0 < Φt := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero t
    let p : ℝ → ℝ := fun x ↦ Z⁻¹ * (gaussianPDFReal θ 1 x * f x)
    let q : ℝ → ℝ := (Iic ε).indicator (fun x ↦ Φt⁻¹ * gaussianPDFReal θ' 1 x)
    have hpm := normalized_density_moments hf_int hxf_int hx2_int hmean hZpos
    have hqm := truncatedGaussian_moments ht
    have hout : ∀ x ∉ Iic ε, p x = 0 ∧ q x = 0 := fun x hx ↦ by
      refine ⟨?_, Set.indicator_of_notMem hx _⟩
      dsimp [p]; rw [hsupp x (lt_of_not_ge hx), mul_zero, mul_zero]
    have hconv : Convex ℝ {x ∈ Iic ε | q x ≤ p x} := by
      have hlc_r := logConcave_const_mul_mul_exp_affine hf_nn hf_lc
        (mul_nonneg (inv_nonneg.mpr hZpos.le) hΦpos.le) (θ - θ') ((θ' ^ 2 - θ ^ 2) / 2)
      have hset : {x ∈ Iic ε | q x ≤ p x} =
          Iic ε ∩ {x : ℝ | (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((Z⁻¹ * Φt) * f x *
            Real.exp ((θ - θ') * x + (θ' ^ 2 - θ ^ 2) / 2))} := by
        ext x
        simp only [mem_ofPred_eq, mem_inter_iff]
        refine and_congr_right fun hx ↦ ?_
        have hqx : q x = Φt⁻¹ * gaussianPDFReal θ' 1 x := Set.indicator_of_mem hx _
        have hqpos : 0 < q x := by
          rw [hqx]; exact mul_pos (inv_pos.mpr hΦpos) (gaussianPDFReal_pos θ' 1 x one_ne_zero)
        have hratio : p x / q x =
            (Z⁻¹ * Φt) * f x * Real.exp ((θ - θ') * x + (θ' ^ 2 - θ ^ 2) / 2) := by
          rw [hqx]; dsimp [p]
          have hpdf' := (gaussianPDFReal_pos θ' 1 x one_ne_zero).ne'
          calc Z⁻¹ * (gaussianPDFReal θ 1 x * f x) / (Φt⁻¹ * gaussianPDFReal θ' 1 x)
              = (Z⁻¹ * Φt) * f x * (gaussianPDFReal θ 1 x / gaussianPDFReal θ' 1 x) := by
                field_simp [hZpos.ne', hΦpos.ne', hpdf']
            _ = _ := by rw [gaussianPDFReal_div_gaussianPDFReal θ θ' x]
        rw [← hratio, ← ENNReal.ofReal_one,
          ENNReal.ofReal_le_ofReal_iff (div_nonneg
            (mul_nonneg (inv_nonneg.mpr hZpos.le)
              (mul_nonneg (gaussianPDFReal_nonneg θ 1 x) (hf_nn x))) hqpos.le),
          one_le_div hqpos]
      rw [hset]; exact (convex_Iic ε).inter (hlc_r.convex_ge 1)
    have hcmp := (ae_eq_of_convex_le_set_single_crossing hpm.1 hqm.1 hpm.2.1 hqm.2.1
      hpm.2.2.1 hqm.2.2.1 (by rw [hpm.2.2.2.1, hqm.2.2.2.1])
      (by rw [hpm.2.2.2.2.1, hqm.2.2.2.2.1]) hout hconv).1
    have hbound : Z⁻¹ * ∫ x, x ^ 2 * f x ∂gaussianReal θ 1 ≤
        1 - (2 * Real.pi)⁻¹ * Real.exp (-ε ^ 2) := by
      have hgh := gaussShift_mul_gaussHazard_ge t
      have h1 : Z⁻¹ * ∫ x, x ^ 2 * f x ∂gaussianReal θ 1 ≤ 1 - gaussShift t * gaussHazard t := by
        rw [← hpm.2.2.2.2.2, ← hqm.2.2.2.2.2]; exact hcmp
      rw [ht] at hgh h1; linarith
    calc ∫ x, x ^ 2 * f x ∂gaussianReal θ 1
        = Z⁻¹ * (∫ x, x ^ 2 * f x ∂gaussianReal θ 1) * Z := by
          rw [mul_right_comm, inv_mul_cancel₀ hZpos.ne', one_mul]
      _ ≤ (1 - (2 * Real.pi)⁻¹ * Real.exp (-ε ^ 2)) * Z :=
          mul_le_mul_of_nonneg_right hbound hZpos.le

private lemma logConcave_comp_add_right {f : ℝ → ℝ}
    (hf_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x))) (μ : ℝ) :
    TauCeti.LogConcave (fun y ↦ ENNReal.ofReal (f (y + μ))) := by
  rw [TauCeti.logConcave_def]
  intro x y a b ha hb hab
  have h := hf_lc.rpow_mul_rpow_le (x := x + μ) (y := y + μ) ha hb hab
  have hpt : a • (x + μ) + b • (y + μ) = (a • x + b • y) + μ := by
    simp only [smul_eq_mul]
    calc a * (x + μ) + b * (y + μ) = a * x + b * y + (a + b) * μ := by ring
      _ = a * x + b * y + μ := by rw [hab, one_mul]
  rwa [hpt] at h

private lemma shifted_reduction (μ : ℝ) {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)))
    (hf_int : Integrable f (gaussianReal 0 1))
    (hxf_int : Integrable (fun x ↦ x * f x) (gaussianReal 0 1))
    (hmean : ∫ x, x * f x ∂gaussianReal 0 1 = μ * ∫ x, f x ∂gaussianReal 0 1) :
    let g : ℝ → ℝ := fun y ↦ f (y + μ)
    Measurable g ∧ (∀ y, 0 ≤ g y) ∧ TauCeti.LogConcave (fun y ↦ ENNReal.ofReal (g y)) ∧
      Integrable g (gaussianReal (-μ) 1) ∧ Integrable (fun y ↦ y * g y) (gaussianReal (-μ) 1) ∧
      (∫ y, g y ∂gaussianReal (-μ) 1 = ∫ x, f x ∂gaussianReal 0 1) ∧
      (∫ y, y * g y ∂gaussianReal (-μ) 1 = 0) ∧
      Integrable (fun x ↦ x ^ 2 * f x) (gaussianReal 0 1) ∧
      (∫ x, x ^ 2 * f x ∂gaussianReal 0 1 =
        (∫ y, y ^ 2 * g y ∂gaussianReal (-μ) 1) + μ ^ 2 * ∫ x, f x ∂gaussianReal 0 1) := by
  intro g
  have hmap : (gaussianReal (-μ) 1).map (· + μ) = gaussianReal 0 1 := by
    rw [gaussianReal_map_add_const μ, neg_add_cancel]
  have hemb : MeasurableEmbedding (· + μ) := measurableEmbedding_addRight μ
  have hg_meas : Measurable g := hf_meas.comp (measurable_id.add_const μ)
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ hf_nn (y + μ)
  have hg_lc := logConcave_comp_add_right hf_lc μ
  have hg_int : Integrable g (gaussianReal (-μ) 1) := by
    rw [← hmap] at hf_int; exact hemb.integrable_map_iff.mp hf_int
  have hshift_int : Integrable (fun y ↦ (y + μ) * f (y + μ)) (gaussianReal (-μ) 1) := by
    rw [← hmap] at hxf_int; exact hemb.integrable_map_iff.mp hxf_int
  have hyg_int : Integrable (fun y ↦ y * g y) (gaussianReal (-μ) 1) := by
    have hfun : (fun y ↦ y * g y) = fun y ↦ (y + μ) * f (y + μ) - μ * g y := by
      ext y; dsimp [g]; ring
    rw [hfun]; exact (hshift_int.sub (hg_int.const_mul μ)).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hg_mass : ∫ y, g y ∂gaussianReal (-μ) 1 = ∫ x, f x ∂gaussianReal 0 1 := by
    rw [← hmap, integral_map hemb.measurable.aemeasurable hf_meas.aestronglyMeasurable]
  have hshift_mean : ∫ y, (y + μ) * f (y + μ) ∂gaussianReal (-μ) 1 =
      ∫ x, x * f x ∂gaussianReal 0 1 := by
    have hae : AEStronglyMeasurable (fun x : ℝ ↦ x * f x) ((gaussianReal (-μ) 1).map (· + μ)) :=
      (measurable_id.mul hf_meas).aestronglyMeasurable
    rw [← hmap, integral_map hemb.measurable.aemeasurable hae]
  have hyg_mean : ∫ y, y * g y ∂gaussianReal (-μ) 1 = 0 := by
    have hfun : (fun y ↦ y * g y) = fun y ↦ (y + μ) * f (y + μ) - μ * g y := by
      ext y; dsimp [g]; ring
    rw [hfun, integral_sub hshift_int (hg_int.const_mul μ), integral_const_mul,
      hshift_mean, hg_mass, hmean, sub_self]
  have hy2g_int := integrable_sq_mul_gaussianReal_of_logConcave (-μ) hg_meas hg_nn hg_lc hg_int
  have h12 : Integrable (fun y ↦ y ^ 2 * g y + (2 * μ) * (y * g y)) (gaussianReal (-μ) 1) :=
    (hy2g_int.add (hyg_int.const_mul (2 * μ))).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hshift2_eq : (fun y ↦ (y + μ) ^ 2 * f (y + μ)) =
      fun y ↦ (y ^ 2 * g y + (2 * μ) * (y * g y)) + μ ^ 2 * g y := by ext y; dsimp [g]; ring
  have hshift2_int : Integrable (fun y ↦ (y + μ) ^ 2 * f (y + μ)) (gaussianReal (-μ) 1) := by
    rw [hshift2_eq]; exact (h12.add (hg_int.const_mul (μ ^ 2))).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hx2f_int : Integrable (fun x ↦ x ^ 2 * f x) (gaussianReal 0 1) := by
    rw [← hmap]; exact hemb.integrable_map_iff.mpr hshift2_int
  have hx2f_eq : ∫ x, x ^ 2 * f x ∂gaussianReal 0 1 =
      (∫ y, y ^ 2 * g y ∂gaussianReal (-μ) 1) + μ ^ 2 * ∫ x, f x ∂gaussianReal 0 1 := by
    have hae : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2 * f x)
        ((gaussianReal (-μ) 1).map (· + μ)) :=
      ((measurable_id.pow_const 2).mul hf_meas).aestronglyMeasurable
    rw [← hmap, integral_map hemb.measurable.aemeasurable hae, hshift2_eq,
      integral_add h12 (hg_int.const_mul (μ ^ 2)),
      integral_add hy2g_int (hyg_int.const_mul (2 * μ)),
      integral_const_mul, integral_const_mul, hyg_mean, hmap, hg_mass]
    ring
  exact ⟨hg_meas, hg_nn, hg_lc, hg_int, hyg_int, hg_mass, hyg_mean, hx2f_int, hx2f_eq⟩

/-- Shifted centered-Gaussian log-concave variance inequality: for a measurable nonnegative
log-concave function `f : ℝ → ℝ` with barycenter `μ` under `gaussianReal 0 1`,
`x ↦ x ^ 2 * f x` is integrable under `gaussianReal 0 1` and
`∫ x, x ^ 2 * f x ∂gaussianReal 0 1 ≤ (1 + μ ^ 2) * ∫ x, f x ∂gaussianReal 0 1`. -/
theorem integral_sq_mul_gaussianReal_zero_one_le_of_logConcave
    (μ : ℝ) {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)))
    (hf_int : Integrable f (gaussianReal 0 1))
    (hxf_int : Integrable (fun x ↦ x * f x) (gaussianReal 0 1))
    (hmean : ∫ x, x * f x ∂gaussianReal 0 1 = μ * ∫ x, f x ∂gaussianReal 0 1) :
    Integrable (fun x ↦ x ^ 2 * f x) (gaussianReal 0 1) ∧
      ∫ x, x ^ 2 * f x ∂gaussianReal 0 1 ≤ (1 + μ ^ 2) * ∫ x, f x ∂gaussianReal 0 1 := by
  have h := shifted_reduction μ hf_meas hf_nn hf_lc hf_int hxf_int hmean
  have hbound := (integral_sq_mul_gaussianReal_le_of_logConcave (-μ)
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.2.1).2
  refine ⟨h.2.2.2.2.2.2.2.1, ?_⟩
  rw [h.2.2.2.2.2.2.2.2, h.2.2.2.2.2.1] at *
  linarith

/-- Shifted centered-Gaussian quantitative truncated-support log-concave variance inequality:
if `f : ℝ → ℝ` is measurable, nonnegative, log-concave, has barycenter `μ` under
`gaussianReal 0 1`, and vanishes on `(ε, ∞)`, then `∫ x, x ^ 2 * f x ∂gaussianReal 0 1 ≤`
`(1 + μ ^ 2 - (2 * Real.pi)⁻¹ * Real.exp (-(ε - μ) ^ 2)) * ∫ x, f x ∂gaussianReal 0 1`. -/
theorem integral_sq_mul_gaussianReal_zero_one_le_of_logConcave_support
    (μ ε : ℝ) {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)))
    (hf_int : Integrable f (gaussianReal 0 1))
    (hxf_int : Integrable (fun x ↦ x * f x) (gaussianReal 0 1))
    (hmean : ∫ x, x * f x ∂gaussianReal 0 1 = μ * ∫ x, f x ∂gaussianReal 0 1)
    (hsupp : ∀ x, ε < x → f x = 0) :
    ∫ x, x ^ 2 * f x ∂gaussianReal 0 1 ≤
      (1 + μ ^ 2 - (2 * Real.pi)⁻¹ * Real.exp (-(ε - μ) ^ 2)) * ∫ x, f x ∂gaussianReal 0 1 := by
  have h := shifted_reduction μ hf_meas hf_nn hf_lc hf_int hxf_int hmean
  have hsupp' : ∀ y, ε - μ < y → f (y + μ) = 0 := fun y hy ↦ hsupp (y + μ) (by linarith)
  have hbound := integral_sq_mul_gaussianReal_le_of_logConcave_support (-μ) (ε - μ)
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.2.1 hsupp'
  rw [h.2.2.2.2.2.2.2.2, h.2.2.2.2.2.1] at *
  linarith

end TruncatedAndShiftedBounds

end MeasureTheory
