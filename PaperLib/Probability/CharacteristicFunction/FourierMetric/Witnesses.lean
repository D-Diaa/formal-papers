module

public import PaperLib.Probability.CharacteristicFunction.FourierMetric.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Witnesses and Sharpness Bounds for Zolotarev Fourier Metrics

This module provides concrete evaluations and sharpness counterexamples for
`PaperLib.ProbabilityTheory.fourierMetric` and `PaperLib.ProbabilityTheory.fourierEMetric` on
canonical Borel probability laws, formalized under standard Lean axioms:

* **Dirac point masses**: `fourierMetric 1 (Measure.dirac a) (Measure.dirac b) = |a - b|`.
* **Exponential laws**: exact first-order metric
  `fourierMetric 1 (expMeasure r₁) (expMeasure r₂) = |r₁⁻¹ - r₂⁻¹|`, strict positivity and upper
  bound `0 < fourierMetric 1 (expMeasure r) (Measure.dirac r⁻¹) ≤ (2 * r)⁻¹`, and divergence
  `fourierEMetric 2 (expMeasure r₁) (expMeasure r₂) = ⊤` when `r₁ ≠ r₂` (demonstrating sharpness
  of moment-matching for `r > 1`).
* **Gaussian laws**: finiteness
  `fourierEMetric 2 (gaussianReal m (σ₁ ^ 2)) (gaussianReal m (σ₂ ^ 2)) ≠ ⊤` under matching
  means.

## Main results

* `PaperLib.ProbabilityTheory.fourierMetric_dirac_dirac`
* `PaperLib.ProbabilityTheory.fourierMetric_expMeasure_expMeasure`
* `PaperLib.ProbabilityTheory.fourierMetric_expMeasure_dirac_pos`
* `PaperLib.ProbabilityTheory.fourierMetric_expMeasure_dirac_le`
* `PaperLib.ProbabilityTheory.fourierEMetric_two_expMeasure_eq_top`
* `PaperLib.ProbabilityTheory.fourierEMetric_two_gaussianReal_ne_top`

## References

* [V. M. Zolotarev, *Metric distances in spaces of random variables and their distributions*,
  Math. USSR-Sb. **30** (1976), 373–401](https://doi.org/10.1070/sm1976v030n03abeh002280).
* [G. Gabetta, G. Toscani, and B. Wennberg, *Metrics for probability distributions and the trend to
  equilibrium for solutions of the Boltzmann equation*, J. Stat. Phys. **81** (1995),
  901–934](https://doi.org/10.1007/bf02179298).
* [R. M. Dudley, *Real Analysis and Probability*, Cambridge University Press,
  2002](https://doi.org/10.1017/cbo9780511755347).
* [C. Villani, *Topics in Optimal Transportation*, American Mathematical Society,
  2003](https://doi.org/10.1090/gsm/058).
-/

public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

section Witnesses

/-- Exact Zolotarev $d_1$ distance between Dirac point masses:
`fourierMetric 1 (Measure.dirac a) (Measure.dirac b) = |a - b|`. -/
theorem fourierMetric_dirac_dirac (a b : ℝ) :
    fourierMetric 1 (Measure.dirac a) (Measure.dirac b) = |a - b| := by
  have hbound_fn : ∀ ξ : ℝ,
      ‖measureFourier (Measure.dirac a) ξ - measureFourier (Measure.dirac b) ξ‖ ≤
        |a - b| * |ξ| := by
    intro ξ
    rw [measureFourier_dirac, measureFourier_dirac]
    have hdiff : Complex.exp (-(a * ξ : ℂ) * Complex.I) -
        Complex.exp (-(b * ξ : ℂ) * Complex.I) =
        Complex.exp (-(b * ξ : ℂ) * Complex.I) *
          (Complex.exp (Complex.I * (((-((a - b) * ξ) : ℝ) : ℂ))) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]
      congr 2
      push_cast
      ring
    rw [hdiff, norm_mul,
      show -(b * ξ : ℂ) * Complex.I = Complex.I * ((-(b * ξ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, one_mul]
    exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -((a - b) * ξ))).trans_eq
      (by rw [Real.norm_eq_abs, abs_neg, abs_mul])
  have hle : fourierMetric 1 (Measure.dirac a) (Measure.dirac b) ≤ |a - b| := by
    refine fourierMetric_le_of_forall (abs_nonneg _) fun ξ _ ↦ ?_
    rw [Real.rpow_one]
    exact div_le_of_le_mul₀ (abs_nonneg _) (abs_nonneg _) (hbound_fn ξ)
  have hfin : fourierEMetric 1 (Measure.dirac a) (Measure.dirac b) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (fourierEMetric_le_ofReal (C := |a - b|) fun ξ _ ↦ ?_)
    rw [Real.rpow_one]
    exact div_le_of_le_mul₀ (abs_nonneg _) (abs_nonneg _) (hbound_fn ξ)
  refine le_antisymm hle ?_
  by_cases hab : a = b
  · subst hab
    simp
  · have hab_pos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
    by_contra! hlt
    set δ : ℝ := |a - b| - fourierMetric 1 (Measure.dirac a) (Measure.dirac b)
    have hδ_pos : 0 < δ := sub_pos.mpr hlt
    set ε : ℝ := min (1 / 2) (Real.sqrt (3 * δ / |a - b|))
    have hε_pos : 0 < ε := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
    have hε_lt_one : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set ξ : ℝ := ε / (a - b)
    have hξ_ne : ξ ≠ 0 := div_ne_zero hε_pos.ne' (sub_ne_zero.mpr hab)
    have hdiv := div_le_fourierMetric hfin hξ_ne
    rw [measureFourier_dirac, measureFourier_dirac, Real.rpow_one] at hdiv
    have him : Real.sin ε ≤
        ‖Complex.exp (-(a * ξ : ℂ) * Complex.I) - Complex.exp (-(b * ξ : ℂ) * Complex.I)‖ := by
      have hdiff : Complex.exp (-(a * ξ : ℂ) * Complex.I) -
          Complex.exp (-(b * ξ : ℂ) * Complex.I) =
          Complex.exp (Complex.I * ((-(b * ξ) : ℝ) : ℂ)) *
            (Complex.exp (((-ε : ℝ) : ℂ) * Complex.I) - 1) := by
        rw [mul_sub, ← Complex.exp_add, mul_one]
        have hba : -(b * ξ) + -ε = -(a * ξ) := by
          simp only [ξ]
          field_simp [sub_ne_zero.mpr hab]
          ring
        have hba' : Complex.I * ((-(b * ξ) : ℝ) : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I =
            -(a * (ξ : ℂ)) * Complex.I := by
          have h1 : ((-(b * ξ) : ℝ) : ℂ) + ((-ε : ℝ) : ℂ) = ((-(a * ξ) : ℝ) : ℂ) := by
            exact_mod_cast hba
          calc Complex.I * ((-(b * ξ) : ℝ) : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I
              = Complex.I * (((-(b * ξ) : ℝ) : ℂ) + ((-ε : ℝ) : ℂ)) := by ring
            _ = Complex.I * ((-(a * ξ) : ℝ) : ℂ) := by rw [h1]
            _ = -(a * (ξ : ℂ)) * Complex.I := by push_cast; ring
        rw [hba']
        congr 2
        push_cast
        ring
      rw [hdiff, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
      have him' := Complex.abs_im_le_norm (Complex.exp (((-ε : ℝ) : ℂ) * Complex.I) - 1)
      have him_val : (Complex.exp (((-ε : ℝ) : ℂ) * Complex.I) - 1).im = -Real.sin ε := by
        rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Complex.one_im, sub_zero]
      have hsin_pos : 0 < Real.sin ε :=
        Real.sin_pos_of_pos_of_lt_pi hε_pos (by linarith [Real.two_le_pi, hε_lt_one])
      rw [him_val, abs_neg, abs_of_pos hsin_pos] at him'
      exact him'
    have hsin_gt : ε - ε ^ 3 / 6 < Real.sin ε := Real.sin_gt_sub_cube hε_pos
    have habs_ξ : |ξ| = ε / |a - b| := by
      rw [abs_div, abs_of_pos hε_pos]
    have hlower : |a - b| * (1 - ε ^ 2 / 6) <
        ‖Complex.exp (-(a * ξ : ℂ) * Complex.I) -
          Complex.exp (-(b * ξ : ℂ) * Complex.I)‖ / |ξ| := by
      rw [habs_ξ, div_div_eq_mul_div, mul_comm _ |a - b|, mul_div_assoc]
      refine mul_lt_mul_of_pos_left ?_ hab_pos
      rw [lt_div_iff₀ hε_pos]
      have h1 : (1 - ε ^ 2 / 6) * ε = ε - ε ^ 3 / 6 := by ring
      rw [h1]
      exact hsin_gt.trans_le him
    have hε_sq : ε ^ 2 ≤ 3 * δ / |a - b| := by
      have hs : ε ≤ Real.sqrt (3 * δ / |a - b|) := min_le_right _ _
      calc ε ^ 2 ≤ (Real.sqrt (3 * δ / |a - b|)) ^ 2 :=
            sq_le_sq' (by linarith) hs
        _ = 3 * δ / |a - b| := Real.sq_sqrt (by positivity)
    have hge : fourierMetric 1 (Measure.dirac a) (Measure.dirac b) ≤ |a - b| * (1 - ε ^ 2 / 6) := by
      have hmul : |a - b| * (ε ^ 2 / 6) ≤ δ / 2 := by
        calc |a - b| * (ε ^ 2 / 6)
            ≤ |a - b| * ((3 * δ / |a - b|) / 6) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hε_sq (by norm_num)) hab_pos.le
          _ = δ / 2 := by field_simp; ring
      linarith
    linarith [hge.trans_lt (hlower.trans_le hdiv)]

/-- Helper norm identity for the difference of exponential Fourier transforms. -/
private lemma norm_measureFourier_expMeasure_sub {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (ξ : ℝ) :
    ‖measureFourier (expMeasure r₁) ξ - measureFourier (expMeasure r₂) ξ‖ =
      |ξ| * |r₂ - r₁| / (Real.sqrt (r₁ ^ 2 + ξ ^ 2) * Real.sqrt (r₂ ^ 2 + ξ ^ 2)) := by
  have hcf : ∀ r : ℝ, 0 < r →
      measureFourier (expMeasure r) ξ = (r : ℂ) / ((r : ℂ) + Complex.I * ξ) := by
    intro r hr
    rw [measureFourier_def, TauCeti.Probability.charFun_expMeasure hr (-ξ)]
    push_cast
    ring_nf
  have h1 : (r₁ : ℂ) + Complex.I * ξ ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have h2 : (r₂ : ℂ) + Complex.I * ξ ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hdiff : measureFourier (expMeasure r₁) ξ - measureFourier (expMeasure r₂) ξ =
      Complex.I * (ξ : ℂ) * (((r₁ - r₂ : ℝ) : ℂ)) /
        (((r₁ : ℂ) + Complex.I * ξ) * ((r₂ : ℂ) + Complex.I * ξ)) := by
    rw [hcf r₁ hr₁, hcf r₂ hr₂]
    field_simp
    push_cast
    ring
  rw [hdiff, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm r₁ r₂, norm_mul]
  congr 1
  have hn1 : ‖(r₁ : ℂ) + Complex.I * ξ‖ = Real.sqrt (r₁ ^ 2 + ξ ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp
  have hn2 : ‖(r₂ : ℂ) + Complex.I * ξ‖ = Real.sqrt (r₂ ^ 2 + ξ ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp
  rw [hn1, hn2]

/-- Exact Zolotarev $d_1$ distance between two positive-rate exponential distributions:
`fourierMetric 1 (expMeasure r₁) (expMeasure r₂) = |r₁⁻¹ - r₂⁻¹|`. -/
theorem fourierMetric_expMeasure_expMeasure {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    fourierMetric 1 (expMeasure r₁) (expMeasure r₂) = |r₁⁻¹ - r₂⁻¹| := by
  have hr_diff : |r₂ - r₁| / (r₁ * r₂) = |r₁⁻¹ - r₂⁻¹| := by
    have hinv : r₁⁻¹ - r₂⁻¹ = (r₂ - r₁) / (r₁ * r₂) := by field_simp
    rw [hinv, abs_div, abs_of_pos (mul_pos hr₁ hr₂)]
  have hbound_fn : ∀ ξ : ℝ, ξ ≠ 0 →
      ‖measureFourier (expMeasure r₁) ξ - measureFourier (expMeasure r₂) ξ‖ / |ξ| ^ (1 : ℝ) ≤
        |r₁⁻¹ - r₂⁻¹| := by
    intro ξ hξ
    rw [norm_measureFourier_expMeasure_sub hr₁ hr₂ ξ, Real.rpow_one, ← hr_diff]
    have hs1 : r₁ ≤ Real.sqrt (r₁ ^ 2 + ξ ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ξ])
    have hs2 : r₂ ≤ Real.sqrt (r₂ ^ 2 + ξ ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ξ])
    have hprod : r₁ * r₂ ≤ Real.sqrt (r₁ ^ 2 + ξ ^ 2) * Real.sqrt (r₂ ^ 2 + ξ ^ 2) :=
      mul_le_mul hs1 hs2 hr₂.le (Real.sqrt_nonneg _)
    rw [div_div, mul_comm _ |ξ|, mul_div_mul_left _ _ (abs_ne_zero.mpr hξ)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hr₁ hr₂) hprod
  have hle : fourierMetric 1 (expMeasure r₁) (expMeasure r₂) ≤ |r₁⁻¹ - r₂⁻¹| :=
    fourierMetric_le_of_forall (abs_nonneg _) hbound_fn
  have hfin : fourierEMetric 1 (expMeasure r₁) (expMeasure r₂) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (fourierEMetric_le_ofReal hbound_fn)
  refine le_antisymm hle ?_
  by_cases hr_eq : r₁ = r₂
  · subst hr_eq
    simp
  · by_contra! hlt
    have ht : Filter.Tendsto (fun ξ : ℝ ↦
        |r₂ - r₁| / (Real.sqrt (r₁ ^ 2 + ξ ^ 2) * Real.sqrt (r₂ ^ 2 + ξ ^ 2)))
        (𝓝[≠] 0) (𝓝 (|r₂ - r₁| / (Real.sqrt (r₁ ^ 2 + 0 ^ 2) * Real.sqrt (r₂ ^ 2 + 0 ^ 2)))) := by
      refine Filter.Tendsto.mono_left (ContinuousAt.tendsto ?_) nhdsWithin_le_nhds
      fun_prop (disch := positivity)
    have hlim : Filter.Tendsto (fun ξ : ℝ ↦
        |r₂ - r₁| / (Real.sqrt (r₁ ^ 2 + ξ ^ 2) * Real.sqrt (r₂ ^ 2 + ξ ^ 2)))
        (𝓝[≠] 0) (𝓝 |r₁⁻¹ - r₂⁻¹|) := by
      convert ht using 2
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.sqrt_sq hr₁.le, Real.sqrt_sq hr₂.le, hr_diff]
    have hev := hlim.eventually (eventually_gt_nhds hlt)
    have hmem : ∀ᶠ ξ : ℝ in 𝓝[≠] 0, ξ ≠ 0 := eventually_nhdsWithin_of_forall fun _ h ↦ h
    obtain ⟨ξ, hval, hξ⟩ := (hev.and hmem).exists
    have hdiv := div_le_fourierMetric hfin hξ
    rw [norm_measureFourier_expMeasure_sub hr₁ hr₂ ξ, Real.rpow_one, div_div,
      mul_comm _ |ξ|, mul_div_mul_left _ _ (abs_ne_zero.mpr hξ)] at hdiv
    linarith

/-- Upper bound `fourierMetric 1 (expMeasure r) (Measure.dirac r⁻¹) ≤ (2 * r)⁻¹` for `0 < r`. -/
theorem fourierMetric_expMeasure_dirac_le {r : ℝ} (hr : 0 < r) :
    fourierMetric 1 (expMeasure r) (Measure.dirac r⁻¹) ≤ (2 * r)⁻¹ := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hmap_exp : (expMeasure 1).map (r⁻¹ * ·) = expMeasure r := by
    rw [TauCeti.Probability.expMeasure_map_const_mul (inv_pos.mpr hr), div_inv_eq_mul, one_mul]
  have hmap_dirac : (Measure.dirac (1 : ℝ)).map (r⁻¹ * ·) = Measure.dirac r⁻¹ := by
    rw [Measure.map_dirac (1 : ℝ), mul_one]
  rw [← hmap_exp, ← hmap_dirac, fourierMetric_map_mul zero_lt_one r⁻¹, Real.rpow_one,
    abs_of_pos (inv_pos.mpr hr)]
  have h1 : fourierMetric 1 (expMeasure 1) (Measure.dirac 1) ≤ 1 / 2 := by
    refine fourierMetric_le_of_forall (by norm_num) fun ξ hξ ↦ ?_
    rw [measureFourier_def, TauCeti.Probability.charFun_expMeasure one_pos (-ξ),
      measureFourier_dirac, Complex.ofReal_one, one_mul, Real.rpow_one]
    let g : ℝ → ℂ := fun t ↦ 1 - (1 + Complex.I * t) * Complex.exp (-(t : ℂ) * Complex.I)
    have hg0 : g 0 = 0 := by simp [g]
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (-t * Complex.exp (-(t : ℂ) * Complex.I)) t := by
      intro t
      have hlin : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) + Complex.I * s) Complex.I t := by
        simpa using ((hasDerivAt_id t).ofReal_comp.const_mul Complex.I).const_add (1 : ℂ)
      have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(s : ℂ) * Complex.I))
          (-Complex.I * Complex.exp (-(t : ℂ) * Complex.I)) t := by
        have harg : HasDerivAt (fun s : ℝ ↦ -(s : ℂ) * Complex.I) (-Complex.I) t := by
          simpa using (hasDerivAt_id t).ofReal_comp.neg.mul_const Complex.I
        convert harg.cexp using 1
        ring_nf
      convert (hasDerivAt_const t (1 : ℂ)).sub (hlin.mul hexp) using 1
      linear_combination -Complex.exp (-(t : ℂ) * Complex.I) * (t : ℂ) * Complex.I_sq
    have hg_int : g ξ = ∫ t in (0 : ℝ)..ξ, (-t : ℂ) * Complex.exp (-(t : ℂ) * Complex.I) := by
      have hcont : Continuous (fun t : ℝ ↦ (-t : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)) := by
        fun_prop
      rw [← sub_zero (g ξ), ← hg0]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hg_deriv t) (hcont.intervalIntegrable 0 ξ)).symm
    have hnorm_g : ‖g ξ‖ ≤ |ξ| ^ 2 / 2 := by
      rw [hg_int]
      have h1 := intervalIntegral.norm_integral_le_abs_integral_norm
        (f := fun t : ℝ ↦ (-t : ℂ) * Complex.exp (-(t : ℂ) * Complex.I))
        (a := 0) (b := ξ) (μ := volume)
      have hnorm_eq : (fun t : ℝ ↦ ‖(-t : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)‖) =
          fun t : ℝ ↦ abs t := by
        ext t
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          show -(t : ℂ) * Complex.I = Complex.I * ((-t : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp_I_mul_ofReal, mul_one]
      rw [hnorm_eq] at h1
      have habs_int : abs (∫ t in (0 : ℝ)..ξ, abs t) = |ξ| ^ 2 / 2 := by
        rcases le_total 0 ξ with hpos | hneg
        · have hcongr : ∫ t in (0 : ℝ)..ξ, abs t = ∫ t in (0 : ℝ)..ξ, t := by
            refine intervalIntegral.integral_congr fun t ht ↦ ?_
            rw [Set.uIcc_of_le hpos] at ht
            exact abs_of_nonneg ht.1
          rw [hcongr, integral_id, zero_pow (by norm_num), sub_zero,
            abs_of_nonneg (by positivity), abs_of_nonneg hpos]
        · have hcongr : ∫ t in (0 : ℝ)..ξ, abs t = ∫ t in (0 : ℝ)..ξ, (-t) := by
            refine intervalIntegral.integral_congr fun t ht ↦ ?_
            rw [Set.uIcc_of_ge hneg] at ht
            exact abs_of_nonpos ht.2
          rw [hcongr, intervalIntegral.integral_neg, integral_id,
            zero_pow (by norm_num), sub_zero, abs_neg, abs_of_nonneg (by positivity),
            abs_of_nonpos hneg]
          ring
      exact h1.trans_eq habs_int
    have hden_ne : (1 : ℂ) - Complex.I * ((-ξ : ℝ) : ℂ) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
    have hnum_eq : (1 : ℂ) / ((1 : ℂ) - Complex.I * ((-ξ : ℝ) : ℂ)) -
        Complex.exp (-(ξ : ℂ) * Complex.I) =
        g ξ / ((1 : ℂ) + Complex.I * ξ) := by
      simp only [g]
      field_simp [hden_ne, show (1 : ℂ) + Complex.I * ξ ≠ 0 by
        intro h; have hre := congrArg Complex.re h; simp at hre]
      push_cast
      ring
    rw [hnum_eq, norm_div]
    have him_le : |ξ| ≤ ‖(1 : ℂ) + Complex.I * ξ‖ := by
      simpa using Complex.abs_im_le_norm ((1 : ℂ) + Complex.I * ξ)
    calc ‖g ξ‖ / ‖(1 : ℂ) + Complex.I * ξ‖ / |ξ|
        ≤ (|ξ| ^ 2 / 2) / |ξ| / |ξ| := by gcongr
      _ = 1 / 2 := by field_simp
  calc r⁻¹ * fourierMetric 1 (expMeasure 1) (Measure.dirac 1)
      ≤ r⁻¹ * (1 / 2) := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hr).le
    _ = (2 * r)⁻¹ := by ring

/-- Strict positivity of `fourierMetric 1 (expMeasure r) (Measure.dirac r⁻¹)` for `0 < r`. -/
theorem fourierMetric_expMeasure_dirac_pos {r : ℝ} (hr : 0 < r) :
    0 < fourierMetric 1 (expMeasure r) (Measure.dirac r⁻¹) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hfin : fourierEMetric 1 (expMeasure r) (Measure.dirac r⁻¹) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (fourierEMetric_le_ofReal (C := 2 / r) fun η _ ↦ ?_)
    rw [measureFourier_def, TauCeti.Probability.charFun_expMeasure hr (-η),
      measureFourier_dirac, Real.rpow_one]
    have hden_ne : (r : ℂ) - Complex.I * ((-η : ℝ) : ℂ) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    have hsplit : (r : ℂ) / ((r : ℂ) - Complex.I * ((-η : ℝ) : ℂ)) -
        Complex.exp (-(r⁻¹ * η : ℂ) * Complex.I) =
        ((r : ℂ) / ((r : ℂ) - Complex.I * ((-η : ℝ) : ℂ)) - 1) +
          (1 - Complex.exp (Complex.I * ((-(r⁻¹ * η) : ℝ) : ℂ))) := by
      push_cast
      ring_nf
    have h1 : ‖(r : ℂ) / ((r : ℂ) - Complex.I * ((-η : ℝ) : ℂ)) - 1‖ ≤ |η| / r := by
      have heq : (r : ℂ) / ((r : ℂ) - Complex.I * ((-η : ℝ) : ℂ)) - 1 =
          -(Complex.I * (η : ℂ)) / ((r : ℂ) + Complex.I * η) := by
        field_simp [hden_ne, show (r : ℂ) + Complex.I * η ≠ 0 by
          intro h; have hre := congrArg Complex.re h; simp at hre; linarith]
        push_cast
        ring
      rw [heq, norm_div, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      have hre_le : r ≤ ‖(r : ℂ) + Complex.I * η‖ :=
        (le_abs_self r).trans (by simpa using Complex.abs_re_le_norm ((r : ℂ) + Complex.I * η))
      exact div_le_div_of_nonneg_left (abs_nonneg η) hr hre_le
    have h2 : ‖(1 : ℂ) - Complex.exp (Complex.I * ((-(r⁻¹ * η) : ℝ) : ℂ))‖ ≤ |η| / r := by
      rw [norm_sub_rev]
      refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(r⁻¹ * η))).trans_eq ?_
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_inv, abs_of_pos hr, inv_mul_eq_div]
    have htri : ‖(r : ℂ) / ((r : ℂ) - Complex.I * ((-η : ℝ) : ℂ)) -
        Complex.exp (-(r⁻¹ * η : ℂ) * Complex.I)‖ ≤ 2 / r * |η| := by
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      linarith [show |η| / r + |η| / r = 2 / r * |η| by ring]
    exact div_le_of_le_mul₀ (abs_nonneg η) (by positivity) htri
  set ξ : ℝ := r * Real.pi
  have hξ_pos : 0 < ξ := mul_pos hr Real.pi_pos
  have hdiv := div_le_fourierMetric hfin hξ_pos.ne'
  rw [measureFourier_def, TauCeti.Probability.charFun_expMeasure hr (-ξ),
    measureFourier_dirac, Real.rpow_one, abs_of_pos hξ_pos] at hdiv
  have hge1 : (1 : ℝ) ≤
      ‖(r : ℂ) / ((r : ℂ) - Complex.I * ((-ξ : ℝ) : ℂ)) -
        Complex.exp (-(r⁻¹ * ξ : ℂ) * Complex.I)‖ := by
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hden_ne : (r : ℂ) - Complex.I * ((-ξ : ℝ) : ℂ) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    have hden1_ne : (1 : ℂ) + Complex.I * Real.pi ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
    have hdiv1 : (r : ℂ) / ((r : ℂ) - Complex.I * ((-ξ : ℝ) : ℂ)) =
        (1 : ℂ) / ((1 : ℂ) + Complex.I * Real.pi) := by
      field_simp [hden_ne, hden1_ne]
      simp [ξ]
      ring
    have hexp1 : Complex.exp (-(r⁻¹ * ξ : ℂ) * Complex.I) = -1 := by
      have harg : -(r⁻¹ * (ξ : ℂ)) * Complex.I = -(Real.pi * Complex.I) := by
        simp [ξ]
        field_simp [hr_ne]
      rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    rw [hdiv1, hexp1, sub_neg_eq_add]
    have hle := Complex.abs_re_le_norm ((1 : ℂ) / ((1 : ℂ) + Complex.I * Real.pi) + 1)
    have hre_val : ((1 : ℂ) / ((1 : ℂ) + Complex.I * Real.pi) + 1).re =
        1 / (1 + Real.pi ^ 2) + 1 := by
      rw [Complex.add_re, Complex.one_re]
      congr 1
      have hconj : (1 : ℂ) / ((1 : ℂ) + Complex.I * Real.pi) =
          ((1 : ℂ) - Complex.I * Real.pi) / (((1 + Real.pi ^ 2 : ℝ) : ℂ)) := by
        rw [div_eq_div_iff hden1_ne (Complex.ofReal_ne_zero.mpr (by positivity))]
        push_cast
        linear_combination (Real.pi : ℂ) ^ 2 * Complex.I_sq
      rw [hconj, Complex.div_ofReal_re]
      simp
    rw [hre_val, abs_of_nonneg (by positivity)] at hle
    linarith [div_nonneg zero_le_one (by positivity : (0 : ℝ) ≤ 1 + Real.pi ^ 2)]
  have hpos : 0 < 1 / ξ := one_div_pos.mpr hξ_pos
  exact hpos.trans_le ((div_le_div_of_nonneg_right hge1 hξ_pos.le).trans hdiv)

/-- **Sharpness of moment matching for `r > 1`**: two exponential laws with distinct rates
`r₁ ≠ r₂` (hence distinct first moments) have infinite second-order Fourier distance `⊤`. -/
theorem fourierEMetric_two_expMeasure_eq_top {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hne_r : r₁ ≠ r₂) :
    fourierEMetric 2 (expMeasure r₁) (expMeasure r₂) = ⊤ := by
  by_contra hfin
  set M : ℝ := (fourierEMetric 2 (expMeasure r₁) (expMeasure r₂)).toReal
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  have hdiff_pos : 0 < |r₂ - r₁| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne_r))
  set ξ : ℝ := min 1 (|r₂ - r₁| / (2 * (M + 1) * Real.sqrt (r₁ ^ 2 + 1) * Real.sqrt (r₂ ^ 2 + 1)))
  have hξ_pos : 0 < ξ := lt_min one_pos (by positivity)
  have hξ_le_one : ξ ≤ 1 := min_le_left _ _
  have hdiv := div_le_fourierMetric hfin hξ_pos.ne'
  rw [norm_measureFourier_expMeasure_sub hr₁ hr₂ ξ, Real.rpow_two, abs_of_pos hξ_pos,
    div_div] at hdiv
  have hs1 : Real.sqrt (r₁ ^ 2 + ξ ^ 2) ≤ Real.sqrt (r₁ ^ 2 + 1) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hs2 : Real.sqrt (r₂ ^ 2 + ξ ^ 2) ≤ Real.sqrt (r₂ ^ 2 + 1) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hden_pos : 0 < ξ * Real.sqrt (r₁ ^ 2 + 1) * Real.sqrt (r₂ ^ 2 + 1) := by positivity
  have hden_le : ξ * (Real.sqrt (r₁ ^ 2 + ξ ^ 2) * Real.sqrt (r₂ ^ 2 + ξ ^ 2)) ≤
      ξ * Real.sqrt (r₁ ^ 2 + 1) * Real.sqrt (r₂ ^ 2 + 1) := by
    have hprod : Real.sqrt (r₁ ^ 2 + ξ ^ 2) * Real.sqrt (r₂ ^ 2 + ξ ^ 2) ≤
        Real.sqrt (r₁ ^ 2 + 1) * Real.sqrt (r₂ ^ 2 + 1) :=
      mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hlower1 : |r₂ - r₁| / (ξ * Real.sqrt (r₁ ^ 2 + 1) * Real.sqrt (r₂ ^ 2 + 1)) ≤ M := by
    have h1 : |r₂ - r₁| / (ξ * Real.sqrt (r₁ ^ 2 + 1) * Real.sqrt (r₂ ^ 2 + 1)) ≤
        ξ * |r₂ - r₁| / (Real.sqrt (r₁ ^ 2 + ξ ^ 2) * Real.sqrt (r₂ ^ 2 + ξ ^ 2) * ξ ^ 2) := by
      have hrew : ξ * |r₂ - r₁| /
          (Real.sqrt (r₁ ^ 2 + ξ ^ 2) * Real.sqrt (r₂ ^ 2 + ξ ^ 2) * ξ ^ 2) =
          |r₂ - r₁| / (ξ * (Real.sqrt (r₁ ^ 2 + ξ ^ 2) * Real.sqrt (r₂ ^ 2 + ξ ^ 2))) := by
        field_simp
      rw [hrew]
      exact div_le_div_of_nonneg_left hdiff_pos.le
        (mul_pos hξ_pos (mul_pos (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_pos.mpr (by positivity)))) hden_le
    exact h1.trans hdiv
  have hξ_le_rhs : ξ ≤
      |r₂ - r₁| / (2 * (M + 1) * Real.sqrt (r₁ ^ 2 + 1) * Real.sqrt (r₂ ^ 2 + 1)) :=
    min_le_right _ _
  have hlower2 : 2 * (M + 1) ≤
      |r₂ - r₁| / (ξ * Real.sqrt (r₁ ^ 2 + 1) * Real.sqrt (r₂ ^ 2 + 1)) := by
    rw [le_div_iff₀ hden_pos]
    have hmul := mul_le_mul_of_nonneg_right hξ_le_rhs
      (show 0 ≤ 2 * (M + 1) * Real.sqrt (r₁ ^ 2 + 1) * Real.sqrt (r₂ ^ 2 + 1) by positivity)
    have hsimp : |r₂ - r₁| / (2 * (M + 1) * Real.sqrt (r₁ ^ 2 + 1) * Real.sqrt (r₂ ^ 2 + 1)) *
        (2 * (M + 1) * Real.sqrt (r₁ ^ 2 + 1) * Real.sqrt (r₂ ^ 2 + 1)) = |r₂ - r₁| := by
      field_simp
    nlinarith [hsimp ▸ hmul]
  linarith

/-- Finiteness of the second-order Fourier metric `fourierEMetric 2` between Gaussian laws with
matching means. -/
theorem fourierEMetric_two_gaussianReal_ne_top (m : ℝ) (σ₁ σ₂ : ℝ≥0) :
    fourierEMetric 2 (gaussianReal m (σ₁ ^ 2)) (gaussianReal m (σ₂ ^ 2)) ≠ ⊤ := by
  set C : ℝ := |(σ₁ : ℝ) ^ 2 - (σ₂ : ℝ) ^ 2| / 2
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (fourierEMetric_le_ofReal (C := C) fun ξ hξ ↦ ?_)
  have hcf : ∀ σ : ℝ≥0,
      measureFourier (gaussianReal m (σ ^ 2)) ξ =
        Complex.exp (-(ξ * m : ℂ) * Complex.I) *
          ((Real.exp (-((σ : ℝ) ^ 2 * ξ ^ 2 / 2)) : ℝ) : ℂ) := by
    intro σ
    rw [measureFourier_def, charFun_gaussianReal, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hcf σ₁, hcf σ₂, ← mul_sub, norm_mul,
    show -(ξ * m : ℂ) * Complex.I = Complex.I * ((-(ξ * m) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal, one_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, Real.rpow_two, sq_abs]
  have hexp_lip : |Real.exp (-((σ₁ : ℝ) ^ 2 * ξ ^ 2 / 2)) -
      Real.exp (-((σ₂ : ℝ) ^ 2 * ξ ^ 2 / 2))| ≤
      |-((σ₁ : ℝ) ^ 2 * ξ ^ 2 / 2) - -((σ₂ : ℝ) ^ 2 * ξ ^ 2 / 2)| := by
    have h1_le : -((σ₁ : ℝ) ^ 2 * ξ ^ 2 / 2) ≤ 0 :=
      neg_nonpos.mpr (by positivity)
    have h2_le : -((σ₂ : ℝ) ^ 2 * ξ ^ 2 / 2) ≤ 0 :=
      neg_nonpos.mpr (by positivity)
    have hmv := (convex_Iic (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun _ _ ↦ Real.differentiableAt_exp)
      (fun t ht ↦ by
        rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos t).le]
        exact Real.exp_le_one_iff.mpr ht)
      h2_le h1_le
    simpa [Real.norm_eq_abs] using hmv
  have habs_eq : |-((σ₁ : ℝ) ^ 2 * ξ ^ 2 / 2) - -((σ₂ : ℝ) ^ 2 * ξ ^ 2 / 2)| =
      C * ξ ^ 2 := by
    have h1 : -((σ₁ : ℝ) ^ 2 * ξ ^ 2 / 2) - -((σ₂ : ℝ) ^ 2 * ξ ^ 2 / 2) =
        -(((σ₁ : ℝ) ^ 2 - (σ₂ : ℝ) ^ 2) / 2 * ξ ^ 2) := by ring
    rw [h1, abs_neg, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (sq_nonneg ξ)]
  rw [habs_eq] at hexp_lip
  exact (div_le_div_of_nonneg_right hexp_lip (sq_nonneg ξ)).trans_eq
    (by field_simp)

end Witnesses

end PaperLib.ProbabilityTheory
