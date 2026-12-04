module

public import PaperLib.Probability.CentralLimitTheorem.StableSmallShape.SubOne
public import PaperLib.Probability.CentralLimitTheorem.StableSmallShape.OneCharFun
public import TauCeti.Probability.Distributions.Pareto.Basic

import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Distributions.Stable.Operations

/-!
# Generalized Central Limit Theorem at $\alpha = 1$ and Pareto Non-Vacuity Witnesses

This module proves weak convergence and convergence in distribution at shape $\alpha = 1$ for
i.i.d. partial sums centered by `truncatedMean` or `min x n`, together with concrete non-vacuity
witnesses `paretoMeasure 1 α` for $\alpha \in (0, 1)$ and `paretoMeasure 1 1` at $\alpha = 1$.

## Main declarations

* `ProbabilityTheory.tendsto_probabilityMeasure_stable_one_of_right_tail`,
  `ProbabilityTheory.tendstoInDistribution_stable_one_of_right_tail`,
  `ProbabilityTheory.tendstoInDistribution_stable_one_of_right_tail_min`: $\alpha = 1$
  generalized central limit theorems with truncated-mean and `min`-mean centering.
* `ProbabilityTheory.tendsto_rpow_mul_paretoMeasure_Ici`,
  `ProbabilityTheory.tendsto_rpow_mul_paretoMeasure_Iic_neg`,
  `ProbabilityTheory.ae_nonneg_id_paretoMeasure`,
  `ProbabilityTheory.truncatedMean_paretoMeasure_one`,
  `ProbabilityTheory.integral_min_paretoMeasure_one`,
  `ProbabilityTheory.tendsto_probabilityMeasure_stable_paretoMeasure_of_lt_one`,
  `ProbabilityTheory.tendstoInDistribution_stable_paretoMeasure_of_lt_one`,
  `ProbabilityTheory.tendsto_probabilityMeasure_stable_one_paretoMeasure`,
  `ProbabilityTheory.tendstoInDistribution_stable_one_paretoMeasure_min`,
  `ProbabilityTheory.tendstoInDistribution_stable_one_paretoMeasure_log`: non-vacuity witnesses on
  `paretoMeasure 1 α` ($\alpha \in (0, 1]$).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

open SmallShape

section AlphaOne

private lemma tendsto_charFun_iid_sum_one_of_right_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {c : ℝ}
    (hc : 0 < c) (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hRight : Tendsto (fun y : ℝ ↦ y * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y * μ.real (Iic (-y))) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ charFun (P.map (fun ω ↦
        ((n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * truncatedMean μ n))) t)
      atTop (𝓝 (charFun (stableAttrOneMeasure 1 c
        (c * (1 - Real.eulerMascheroniConstant))) t)) := by
  have hcf_eq : ∀ n : ℕ, charFun (P.map (fun ω ↦
      ((n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * truncatedMean μ n))) t =
      (Complex.exp (-(((n : ℝ)⁻¹ * truncatedMean μ n * t : ℝ) : ℂ) * Complex.I) *
        charFun μ ((n : ℝ)⁻¹ * t)) ^ n := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [Nat.cast_zero, inv_zero, zero_mul, sub_zero, pow_zero]
      rw [Measure.map_const, measure_univ, one_smul, charFun_dirac]; simp
    · rw [charFun_iid_affine_sum hIndep hLaw ((n : ℝ)⁻¹) ((n : ℝ) * truncatedMean μ n) t n,
        mul_pow, ← Complex.exp_nat_mul]
      congr 1; congr 1
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      push_cast; field_simp [hnR]
  simp_rw [hcf_eq]
  rw [charFun_stableAttrOneMeasure (by simp : |(1 : ℝ)| ≤ 1)]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · have ht0 : 0 < |t| := abs_pos.mpr ht
    have hu_zero : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * t) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const t) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))) ht
    let e : ℕ → ℂ := fun n ↦
      Complex.exp (-(((n : ℝ)⁻¹ * truncatedMean μ n * t : ℝ) : ℂ) * Complex.I)
    let m : ℕ → ℝ := fun n ↦ truncatedMean μ n
    let M : ℕ → ℝ := fun n ↦ truncatedMean μ ((n : ℝ) / |t|)
    have hm_div : Tendsto (fun n : ℕ ↦ m n / n) atTop (𝓝 0) :=
      (tendsto_truncatedMean_div_atTop hRight hLeft).comp tendsto_natCast_atTop_atTop
    have hm_sq_div : Tendsto (fun n : ℕ ↦ m n ^ 2 / n) atTop (𝓝 0) :=
      (tendsto_truncatedMean_sq_div_atTop hRight hLeft).comp tendsto_natCast_atTop_atTop
    have hM_sub : Tendsto (fun n : ℕ ↦ M n - m n) atTop (𝓝 (-c * Real.log |t|)) :=
      (tendsto_truncatedMean_div_sub_truncatedMean hRight hLeft ht).comp tendsto_natCast_atTop_atTop
    have hum : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ * m n * t)) atTop (𝓝 0) := by
      have h0 := hm_div.const_mul t
      rw [mul_zero] at h0
      exact h0.congr fun n ↦ by dsimp only [m]; ring
    have he_lim : Tendsto e atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ (-(((n : ℝ)⁻¹ * m n * t : ℝ) : ℂ) * Complex.I))
          atTop (𝓝 0) := by
        simpa only [Complex.ofReal_zero, neg_zero, zero_mul, Function.comp_apply] using
          ((Complex.continuous_ofReal.tendsto 0).comp hum).neg.mul_const Complex.I
      change Tendsto (fun n : ℕ ↦ Complex.exp (-(((n : ℝ)⁻¹ * m n * t : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 1)
      simpa only [Complex.exp_zero, Function.comp_def] using
        (Complex.continuous_exp.tendsto 0).comp h0
    have hcf_exp : Tendsto (fun n : ℕ ↦
        (n : ℂ) * (charFun μ ((n : ℝ)⁻¹ * t) - 1 -
          Complex.I * (((n : ℝ)⁻¹ * t : ℝ) : ℂ) * (M n : ℂ))) atTop
        (𝓝 (-(((stableAttrScale 1 c : ℝ) * |t| : ℝ) : ℂ) +
          ((c * (1 - Real.eulerMascheroniConstant) * t : ℝ) : ℂ) * Complex.I)) := by
      have hbase := ((tendsto_charFun_sub_one_sub_I_mul_truncatedMean_div_of_right_tail hc hRight
        hLeft).comp hu_zero).const_mul ((|t| : ℝ) : ℂ)
      have hconst := hbase.sub_const (((|t| : ℝ) : ℂ) * (((stableAttrScale 1 c : ℝ) : ℂ) -
        Complex.I * ((Real.sign t * (c * (1 - Real.eulerMascheroniConstant)) : ℝ) : ℂ)))
      rw [mul_zero, zero_sub] at hconst
      have hlim_eq : -(((|t| : ℝ) : ℂ) * (((stableAttrScale 1 c : ℝ) : ℂ) -
          Complex.I * ((Real.sign t * (c * (1 - Real.eulerMascheroniConstant)) : ℝ) : ℂ))) =
          -(((stableAttrScale 1 c : ℝ) * |t| : ℝ) : ℂ) +
            ((c * (1 - Real.eulerMascheroniConstant) * t : ℝ) : ℂ) * Complex.I := by
        have hst : |t| * Real.sign t = t := by
          rcases lt_or_gt_of_ne ht with hlt | hgt
          · rw [abs_of_neg hlt, Real.sign_of_neg hlt]; ring
          · rw [abs_of_pos hgt, Real.sign_of_pos hgt]; ring
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
        · ring
        · linear_combination c * (1 - Real.eulerMascheroniConstant) * hst
      rw [hlim_eq] at hconst
      refine hconst.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hinv : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn0
      have habs : |(n : ℝ)⁻¹ * t| = (n : ℝ)⁻¹ * |t| := by rw [abs_mul, abs_of_pos hinv]
      have hsign : Real.sign ((n : ℝ)⁻¹ * t) = Real.sign t := by
        rcases lt_or_gt_of_ne ht with hlt | hgt
        · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hinv hlt), Real.sign_of_neg hlt]
        · rw [Real.sign_of_pos (mul_pos hinv hgt), Real.sign_of_pos hgt]
      simp only [Function.comp_apply, habs, hsign]
      have hM_eq : ((n : ℝ)⁻¹ * |t|)⁻¹ = (n : ℝ) / |t| := by
        rw [mul_inv, inv_inv, div_eq_mul_inv]
      rw [hM_eq]
      have htC : ((|t| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      have hnC : ((n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
      dsimp only [M]; push_cast; field_simp [htC, hnC]; ring
    have h1 := he_lim.mul hcf_exp
    rw [one_mul] at h1
    have hrem_exp : Tendsto (fun n : ℕ ↦ (n : ℂ) * ((e n - 1 +
        Complex.I * (((n : ℝ)⁻¹ * t : ℝ) : ℂ) * (m n : ℂ)) *
        (1 + Complex.I * (((n : ℝ)⁻¹ * t : ℝ) : ℂ) * (M n : ℂ)))) atTop (𝓝 0) := by
      have hM_div : Tendsto (fun n : ℕ ↦ M n / n) atTop (𝓝 0) := by
        have hsum : Tendsto (fun n : ℕ ↦ m n / n + (M n - m n) / n) atTop (𝓝 0) := by
          simpa only [add_zero, zero_div] using
            hm_div.add (hM_sub.div_atTop tendsto_natCast_atTop_atTop)
        exact hsum.congr fun n ↦ by ring
      have hbd_prod : Tendsto (fun n : ℕ ↦ (t ^ 2 * (m n ^ 2 / n)) *
          (1 + |t| * |M n / n|)) atTop (𝓝 0) := by
        have hnorm_M : Tendsto (fun n : ℕ ↦ 1 + |t| * |M n / n|) atTop (𝓝 1) := by
          simpa only [abs_zero, mul_zero, add_zero] using
            tendsto_const_nhds.add ((hM_div.abs).const_mul |t|)
        simpa only [mul_zero, zero_mul] using (hm_sq_div.const_mul (t ^ 2)).mul hnorm_M
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbd_prod)
      filter_upwards [eventually_ge_atTop 1,
        hum.eventually (Metric.ball_mem_nhds 0 one_pos)] with n hn hball
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      let x : ℂ := -(((n : ℝ)⁻¹ * m n * t : ℝ) : ℂ) * Complex.I
      have hx_norm : ‖x‖ ≤ 1 := by
        dsimp only [x]
        rw [norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        exact (by simpa [Real.dist_eq] using hball : |(n : ℝ)⁻¹ * m n * t| < 1).le
      have hexp := Complex.norm_exp_sub_one_sub_id_le hx_norm
      have hx_eq : e n - 1 + Complex.I * (((n : ℝ)⁻¹ * t : ℝ) : ℂ) * (m n : ℂ) =
          Complex.exp x - 1 - x := by
        dsimp only [e, x]; push_cast; ring
      have h1M : ‖(1 : ℂ) + Complex.I * (((n : ℝ)⁻¹ * t : ℝ) : ℂ) * (M n : ℂ)‖ ≤
          1 + |t| * |M n / n| := by
        refine (norm_add_le _ _).trans (add_le_add norm_one.le ?_)
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hn0)]
        exact le_of_eq (by
          rw [div_eq_mul_inv, mul_comm (M n) _, abs_mul, abs_of_pos (inv_pos.mpr hn0)]; ring)
      rw [norm_mul, norm_mul, hx_eq]
      calc ‖(n : ℂ)‖ * (‖Complex.exp x - 1 - x‖ *
            ‖1 + Complex.I * (((n : ℝ)⁻¹ * t : ℝ) : ℂ) * (M n : ℂ)‖)
          ≤ (n : ℝ) * (‖x‖ ^ 2 * (1 + |t| * |M n / n|)) := by
            rw [Complex.norm_natCast]
            exact mul_le_mul_of_nonneg_left (mul_le_mul hexp h1M (norm_nonneg _) (sq_nonneg _))
              (Nat.cast_nonneg n)
        _ = (t ^ 2 * (m n ^ 2 / n)) * (1 + |t| * |M n / n|) := by
            dsimp only [x]
            rw [norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs,
              sq_abs]
            field_simp [hn0.ne']
    have hprod_term : Tendsto (fun n : ℕ ↦ (n : ℂ) * ((((n : ℝ)⁻¹ * t : ℝ) : ℂ) ^ 2 *
        ((m n : ℂ) * (M n : ℂ)))) atTop (𝓝 0) := by
      have hreal : Tendsto (fun n : ℕ ↦ t ^ 2 * (m n ^ 2 / n) +
          t ^ 2 * (m n / n) * (M n - m n)) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_mul, add_zero] using
          (hm_sq_div.const_mul (t ^ 2)).add ((hm_div.const_mul (t ^ 2)).mul hM_sub)
      have hC := (Complex.continuous_ofReal.tendsto 0).comp hreal
      refine hC.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      simp only [Function.comp_apply]; push_cast; field_simp [hn0.ne']; ring
    have hdrift : Tendsto (fun n : ℕ ↦ (n : ℂ) * (Complex.I * (((n : ℝ)⁻¹ * t : ℝ) : ℂ) *
        ((M n : ℂ) - (m n : ℂ)))) atTop (𝓝 ((-((c * t * Real.log |t| : ℝ) : ℂ)) * Complex.I)) := by
      have hC := ((Complex.continuous_ofReal.tendsto _).comp
        (hM_sub.const_mul t)).mul_const Complex.I
      have hval : ((t * (-c * Real.log |t|) : ℝ) : ℂ) * Complex.I =
          (-((c * t * Real.log |t| : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [hval] at hC
      refine hC.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [Function.comp_apply]; push_cast; field_simp [hnC]
    refine tendsto_pow_exp_of_tendsto_mul_sub_one ?_
    have htot := ((h1.add hrem_exp).add hprod_term).add hdrift
    rw [add_zero, add_zero, show (-(((stableAttrScale 1 c : ℝ) * |t| : ℝ) : ℂ) +
        ((c * (1 - Real.eulerMascheroniConstant) * t : ℝ) : ℂ) * Complex.I) +
        (-((c * t * Real.log |t| : ℝ) : ℂ)) * Complex.I =
      -(((stableAttrScale 1 c : ℝ) * |t| : ℝ) : ℂ) +
        ((c * (1 - Real.eulerMascheroniConstant) * t -
          2 / Real.pi * 1 * (stableAttrScale 1 c : ℝ) * t * Real.log |t| : ℝ) : ℂ) * Complex.I by
      rw [stableAttrScale_one_coe_of_pos hc]; push_cast; field_simp [Real.pi_ne_zero]; ring] at htot
    refine htot.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    dsimp only [e, m, M]; push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- **Generalized Central Limit Theorem at $\alpha = 1$ (`ProbabilityMeasure` form, right Pareto
tail)**: for i.i.d. random variables with $y\,\mu([y, \infty)) \to c > 0$ and
$y\,\mu((-\infty, -y]) \to 0$, $n^{-1}(\sum_{k < n} X_k - n\,\mathrm{truncatedMean}(\mu, n))$
converges weakly to `stableAttrOneMeasure 1 c (c * (1 - γ))`. -/
theorem tendsto_probabilityMeasure_stable_one_of_right_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {c : ℝ} (hc : 0 < c) (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hRight : Tendsto (fun y : ℝ ↦ y * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y * μ.real (Iic (-y))) atTop (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n : ℕ ↦ ⟨P.map (fun ω ↦
          ((n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * truncatedMean μ n)),
        (Measure.isProbabilityMeasure_map_iff (aemeasurable_const.mul
          ((Finset.aemeasurable_fun_sum _ fun k _ ↦ (hLaw k).aemeasurable).sub
            aemeasurable_const))).mpr inferInstance⟩)
      atTop (𝓝 ⟨stableAttrOneMeasure 1 c (c * (1 - Real.eulerMascheroniConstant)),
        isProbabilityMeasure_stableAttrOneMeasure (by simp) _ _⟩) :=
  ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦
    tendsto_charFun_iid_sum_one_of_right_tail hc hIndep hLaw hRight hLeft t

/-- **Generalized Central Limit Theorem at $\alpha = 1$ (`TendstoInDistribution` form, right
Pareto tail)**: convergence in distribution of
$n^{-1}(\sum_{k < n} X_k - n\,\mathrm{truncatedMean}(\mu, n))$ to
`stableAttrOneMeasure 1 c (c * (1 - γ))`. -/
theorem tendstoInDistribution_stable_one_of_right_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {c : ℝ} (hc : 0 < c) (hIndep : iIndepFun X P)
    (hLaw : ∀ k, HasLaw (X k) μ P)
    (hRight : Tendsto (fun y : ℝ ↦ y * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y * μ.real (Iic (-y))) atTop (𝓝 0))
    (hZ : HasLaw Z (stableAttrOneMeasure 1 c (c * (1 - Real.eulerMascheroniConstant))) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ ((n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * truncatedMean μ n))
      atTop Z (fun _ ↦ P) P' := by
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ aemeasurable_const.mul
      ((Finset.aemeasurable_fun_sum _ fun k _ ↦ (hLaw k).aemeasurable).sub aemeasurable_const))
    hZ.aemeasurable fun t ↦ ?_
  rw [hZ.map_eq]
  exact tendsto_charFun_iid_sum_one_of_right_tail hc hIndep hLaw hRight hLeft t

private lemma integral_min_eq_truncatedMean_add_tail {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hnn : 0 ≤ᵐ[μ] id) {R : ℝ} (hR : 0 ≤ R) :
    ∫ x : ℝ, min x R ∂μ = truncatedMean μ R + R * μ.real (Ioi R) := by
  have hmin_int : Integrable (fun x : ℝ ↦ min x R) μ := by
    refine Integrable.of_bound (by fun_prop) R ?_
    filter_upwards [hnn] with x (hx : 0 ≤ x)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hx hR)]
    exact min_le_right x R
  have hS : MeasurableSet {x : ℝ | |x| ≤ R} :=
    measurableSet_le continuous_abs.measurable measurable_const
  rw [← integral_add_compl hS hmin_int, truncatedMean_def]
  congr 1
  · refine setIntegral_congr_ae hS ?_
    filter_upwards [hnn] with x (hx : 0 ≤ x) (hxR : |x| ≤ R)
    rw [abs_of_nonneg hx] at hxR; exact min_eq_left hxR
  · have hcompl_eq : {x : ℝ | |x| ≤ R}ᶜ ∩ {x : ℝ | 0 ≤ x} = Ioi R ∩ {x : ℝ | 0 ≤ x} := by
      ext x; simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq, mem_Ioi, not_le]
      constructor
      · rintro ⟨hxR, hx⟩; rw [abs_of_nonneg hx] at hxR; exact ⟨hxR, hx⟩
      · rintro ⟨hxR, hx⟩; rw [abs_of_nonneg hx]; exact ⟨hxR, hx⟩
    have hcongr1 : ∫ x in {x : ℝ | |x| ≤ R}ᶜ, min x R ∂μ = ∫ x in Ioi R, min x R ∂μ := by
      rw [← integral_indicator hS.compl, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae ?_
      filter_upwards [hnn] with x (hx : 0 ≤ x)
      by_cases h1 : x ∈ {x : ℝ | |x| ≤ R}ᶜ
      · have h2 : x ∈ Ioi R := (hcompl_eq ▸ Set.mem_inter h1 hx).1
        simp [Set.indicator, h1, h2]
      · have h2 : x ∉ Ioi R := fun hm ↦ h1 (hcompl_eq.symm ▸ Set.mem_inter hm hx).1
        simp [Set.indicator, h1, h2]
    rw [hcongr1]
    have hcongr2 : ∫ x in Ioi R, min x R ∂μ = ∫ _ in Ioi R, R ∂μ :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ min_eq_right hx.le
    rw [hcongr2, setIntegral_const, smul_eq_mul, mul_comm]

/-- **Nonnegative $\alpha = 1$ Generalized Central Limit Theorem (`min x n` centering)**:
when $0 \le X_k$ almost surely and $y\,\mu([y, \infty)) \to c > 0$, replacing
$\mathrm{truncatedMean}(\mu, n)$ by $\int \min(x, n)\,\mathrm{d}\mu(x) =
\mathrm{truncatedMean}(\mu, n) + n\,\mu((n, \infty))$ shifts the $S_1$ location by $-c$, giving
weak convergence in distribution to `stableAttrOneMeasure 1 c (-c * γ)`. -/
theorem tendstoInDistribution_stable_one_of_right_tail_min {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {c : ℝ} (hc : 0 < c) (hnn : 0 ≤ᵐ[μ] id)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hRight : Tendsto (fun y : ℝ ↦ y * μ.real (Ici y)) atTop (𝓝 c))
    (hZ : HasLaw Z (stableAttrOneMeasure 1 c (-c * Real.eulerMascheroniConstant)) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦
        ((n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * ∫ x : ℝ, min x n ∂μ))
      atTop Z (fun _ ↦ P) P' := by
  have _ := isProbabilityMeasure_stableAttrOneMeasure (by simp : |(1 : ℝ)| ≤ 1) c
    (c * (1 - Real.eulerMascheroniConstant))
  have hLeft : Tendsto (fun y : ℝ ↦ y * μ.real (Iic (-y))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y (hy : 0 < y)
    have hzero : μ (Iic (-y)) = 0 := measure_mono_null (fun x (hx : x ≤ -y) ↦ by
      change ¬ (0 ≤ x); linarith) (ae_iff.mp hnn)
    simp [Measure.real, hzero]
  have hW : TendstoInDistribution
      (fun (n : ℕ) ω ↦ ((n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * truncatedMean μ n))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (stableAttrOneMeasure 1 c (c * (1 - Real.eulerMascheroniConstant))) :=
    tendstoInDistribution_stable_one_of_right_tail hc hIndep hLaw hRight hLeft HasLaw.id
  let D : ℕ → Ω → ℝ := fun n _ ↦ if n = 0 then 0 else -(n : ℝ) * μ.real (Ioi n)
  have hD_lim : Tendsto (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else -(n : ℝ) * μ.real (Ioi n))
      atTop (𝓝 (-c)) := by
    have hR_open := (tendsto_rpow_mul_Ioi_of_Ici (α := 1)
      (by simpa only [Real.rpow_one] using hRight)).comp tendsto_natCast_atTop_atTop
    have hneg := hR_open.neg
    refine hneg.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply, Real.rpow_one, show n ≠ 0 by omega, ↓reduceIte]
    ring
  have hD_meas : TendstoInMeasure P D atTop (fun _ ↦ -c) :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
      (ae_of_all _ fun _ ↦ hD_lim)
  have hadd := hW.add_of_tendstoInMeasure_const hD_meas (fun _ ↦ aemeasurable_const)
  have hshift_law : HasLaw (fun x : ℝ ↦ x + (-c))
      (stableAttrOneMeasure 1 c (-c * Real.eulerMascheroniConstant))
      (stableAttrOneMeasure 1 c (c * (1 - Real.eulerMascheroniConstant))) := by
    refine ⟨by fun_prop, ?_⟩
    rw [stableAttrOneMeasure_def, stableAttrOneMeasure_def,
      show (fun x : ℝ ↦ x + (-c)) = fun x ↦ -c + 1 * x by ext x; ring,
      TauCeti.Probability.stableMeasure_map_affine (Or.inl one_ne_zero)]
    simp only [Real.sign_one, nnNorm_one, one_mul, stableAttrOneLoc_def]
    congr 1; ring
  have htarget_eq : (fun (n : ℕ) ω ↦ ((n : ℝ))⁻¹ *
      (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * ∫ x : ℝ, min x n ∂μ)) =
      fun n ↦ (fun (n : ℕ) ω ↦ ((n : ℝ))⁻¹ *
        (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * truncatedMean μ n)) n + D n := by
    ext n ω
    rcases eq_or_ne n 0 with rfl | hn
    · simp [D]
    · simp only [Pi.add_apply, D, hn, ↓reduceIte]
      rw [integral_min_eq_truncatedMean_add_tail hnn (Nat.cast_nonneg n)]
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      field_simp [hnR]; ring
  rw [htarget_eq]
  refine ⟨hadd.forall_aemeasurable, hZ.aemeasurable, ?_⟩
  have hmap_eq : (⟨(stableAttrOneMeasure 1 c (c * (1 - Real.eulerMascheroniConstant))).map
      (fun x ↦ x + (-c)), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨P'.map Z, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hshift_law.map_eq.trans hZ.map_eq.symm)
  exact hmap_eq ▸ hadd.tendsto

end AlphaOne

/-! ### Non-Vacuity Witnesses: $\mathrm{Pareto}(1, \alpha)$ for $\alpha \in (0, 1]$ -/

section ParetoWitness

/-- For every $\alpha > 0$, the unit-scale Pareto law `paretoMeasure 1 α` has exact power-law
right tail $y^\alpha\,\mathrm{paretoMeasure}(1, \alpha)([y, \infty)) = 1$ for $y \ge 1$, hence
limit $1$ as $y \to \infty$. -/
theorem tendsto_rpow_mul_paretoMeasure_Ici {α : ℝ} (hα : 0 < α) :
    Tendsto (fun y : ℝ ↦ y ^ α * (paretoMeasure 1 α).real (Ici y))
      atTop (𝓝 1) := by
  have _ := isProbabilityMeasure_paretoMeasure zero_lt_one hα
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hae : (Ici y : Set ℝ) =ᵐ[paretoMeasure 1 α] Ioi y := by
    have hne : ∀ᵐ x ∂paretoMeasure 1 α, x ≠ y := by
      rw [ae_iff]
      simp [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal,
        withDensity_apply _ (measurableSet_singleton _)]
    filter_upwards [hne] with x hx; simp [le_iff_lt_or_eq, hx.symm]
  rw [measureReal_congr hae, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
    ← cdf_eq_real, TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hα y,
    ite_eq_right (not_lt.mpr hy), one_div, Real.inv_rpow hy0.le, ← Real.rpow_neg hy0.le,
    sub_sub_cancel, ← Real.rpow_add hy0, add_neg_cancel, Real.rpow_zero]

/-- For every $\alpha > 0$, `paretoMeasure 1 α` vanishes on $(-\infty, -y]$ for $y > -1$ and hence
has zero left Pareto tail. -/
theorem tendsto_rpow_mul_paretoMeasure_Iic_neg {α : ℝ} (_hα : 0 < α) :
    Tendsto (fun y : ℝ ↦ y ^ α * (paretoMeasure 1 α).real (Iic (-y)))
      atTop (𝓝 0) := by
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y _
  have hzero : paretoMeasure 1 α (Iic (-y)) = 0 :=
    measure_mono_null (fun x (hx : x ≤ -y) ↦ show ¬ ((1 : ℝ) ≤ x) by linarith)
      (ae_iff.mp (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α))
  simp [Measure.real, hzero]

/-- For every $\alpha > 0$, the identity is `paretoMeasure 1 α`-a.e. nonnegative. -/
theorem ae_nonneg_id_paretoMeasure (α : ℝ) :
    (0 : ℝ → ℝ) ≤ᵐ[paretoMeasure 1 α] id :=
  (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α).mono fun _ hx ↦ zero_le_one.trans hx

/-- Explicit truncated mean of `paretoMeasure 1 1`: for $1 \le R$,
$\mathrm{truncatedMean}(\mathrm{Pareto}(1, 1), R) = \log R$. -/
theorem truncatedMean_paretoMeasure_one {R : ℝ} (hR : 1 ≤ R) :
    truncatedMean (paretoMeasure 1 1) R = Real.log R := by
  have hS : MeasurableSet {x : ℝ | |x| ≤ R} :=
    measurableSet_le continuous_abs.measurable measurable_const
  rw [truncatedMean_def, ← integral_indicator hS,
    TauCeti.Probability.integral_paretoMeasure_eq zero_le_one zero_le_one]
  have hae : (fun x : ℝ ↦
      paretoPDFReal 1 1 x • ({x : ℝ | |x| ≤ R}.indicator (fun x ↦ x) x)) =ᵐ[volume]
      ((Ioc 1 R).indicator (fun x : ℝ ↦ x⁻¹)) := by
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := ae_iff.mpr (by simp)
    filter_upwards [hne] with x hxne
    rw [smul_eq_mul]
    by_cases hx1 : 1 < x
    · have hpdf : paretoPDFReal 1 1 x = x ^ (-2 : ℝ) := by
        rw [paretoPDFReal]; split_ifs with h
        · norm_num
        · exact absurd hx1.le h
      by_cases hxR : x ≤ R
      · have habs : |x| ≤ R := by rwa [abs_of_pos (zero_lt_one.trans hx1)]
        rw [Set.indicator_of_mem habs, Set.indicator_of_mem (mem_Ioc.mpr ⟨hx1, hxR⟩), hpdf,
          show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (zero_lt_one.trans hx1).le,
          Real.rpow_natCast]
        field_simp [(zero_lt_one.trans hx1).ne']
      · have habs : ¬ |x| ≤ R := by rw [abs_of_pos (zero_lt_one.trans hx1)]; exact hxR
        rw [Set.indicator_of_notMem habs,
          Set.indicator_of_notMem (fun (h : x ∈ Ioc 1 R) ↦ hxR h.2), mul_zero]
    · push Not at hx1
      have hlt : x < 1 := lt_of_le_of_ne hx1 hxne
      rw [show paretoPDFReal 1 1 x = 0 from by simp [paretoPDFReal, hlt], zero_mul,
        Set.indicator_of_notMem (fun (h : x ∈ Ioc 1 R) ↦ not_le.mpr h.1 hx1)]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hR,
    integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hR), div_one]

/-- Explicit truncated expectation of `min x R` under `paretoMeasure 1 1`: for $1 \le R$,
$\int \min(x, R)\,\mathrm{d}\mathrm{Pareto}(1, 1)(x) = \log R + 1$. -/
theorem integral_min_paretoMeasure_one {R : ℝ} (hR : 1 ≤ R) :
    ∫ x : ℝ, min x R ∂(paretoMeasure 1 1) = Real.log R + 1 := by
  have _ := isProbabilityMeasure_paretoMeasure zero_lt_one one_pos
  rw [integral_min_eq_truncatedMean_add_tail (ae_nonneg_id_paretoMeasure 1) (zero_le_one.trans hR),
    truncatedMean_paretoMeasure_one hR, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
    ← cdf_eq_real, TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one one_pos R,
    ite_eq_right (not_lt.mpr hR), one_div, Real.rpow_one, sub_sub_cancel]
  field_simp [(zero_lt_one.trans_le hR).ne']

/-- **Non-vacuity witness for $\alpha \in (0, 1)$ (`ProbabilityMeasure` form)**: i.i.d.
$\mathrm{Pareto}(1, \alpha)$ random variables (with non-integrable identity) converge weakly under
scaling $n^{-1/\alpha}$ without centering to `stableAttrMeasure α 1 1`. -/
theorem tendsto_probabilityMeasure_stable_paretoMeasure_of_lt_one {α : ℝ} (hα : α ∈ Ioo 0 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hIndep : iIndepFun X P)
    (hLaw : ∀ k, HasLaw (X k) (paretoMeasure 1 α) P) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n : ℕ ↦ ⟨P.map (fun ω ↦ ((n : ℝ) ^ (1 / α))⁻¹ * ∑ k ∈ Finset.range n, X k ω),
        (Measure.isProbabilityMeasure_map_iff (aemeasurable_const.mul
          (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hLaw k).aemeasurable))).mpr inferInstance⟩)
      atTop (𝓝 ⟨stableAttrMeasure α 1 1,
        isProbabilityMeasure_stableAttrMeasure_of_lt_one hα (by simp) 1⟩) := by
  have _ := isProbabilityMeasure_paretoMeasure zero_lt_one hα.1
  exact tendsto_probabilityMeasure_stable_of_right_tail_of_lt_one hα zero_lt_one hIndep hLaw
    (tendsto_rpow_mul_paretoMeasure_Ici hα.1) (tendsto_rpow_mul_paretoMeasure_Iic_neg hα.1)

/-- **Non-vacuity witness for $\alpha \in (0, 1)$ (`TendstoInDistribution` form)**: i.i.d.
$\mathrm{Pareto}(1, \alpha)$ partial sums scaled by $n^{-1/\alpha}$ converge in distribution
without centering to `stableAttrMeasure α 1 1` (while `¬ Integrable id (paretoMeasure 1 α)`). -/
theorem tendstoInDistribution_stable_paretoMeasure_of_lt_one {α : ℝ} (hα : α ∈ Ioo 0 1)
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} (hIndep : iIndepFun X P)
    (hLaw : ∀ k, HasLaw (X k) (paretoMeasure 1 α) P)
    (hZ : HasLaw Z (stableAttrMeasure α 1 1) P') :
    ¬ Integrable id (paretoMeasure 1 α) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ ((n : ℝ) ^ (1 / α))⁻¹ * ∑ k ∈ Finset.range n, X k ω)
        atTop Z (fun _ ↦ P) P' := by
  have _ := isProbabilityMeasure_paretoMeasure zero_lt_one hα.1
  refine ⟨TauCeti.Probability.not_integrable_id_paretoMeasure zero_lt_one hα.1 hα.2.le,
    tendstoInDistribution_stable_of_right_tail_of_lt_one hα zero_lt_one hIndep hLaw
      (tendsto_rpow_mul_paretoMeasure_Ici hα.1) (tendsto_rpow_mul_paretoMeasure_Iic_neg hα.1) hZ⟩

/-- **Non-vacuity witness for $\alpha = 1$ (`ProbabilityMeasure` form)**: i.i.d.
$\mathrm{Pareto}(1, 1)$ partial sums centered by $n\,\mathrm{truncatedMean}$ converge weakly to
`stableAttrOneMeasure 1 1 (1 - γ)`. -/
theorem tendsto_probabilityMeasure_stable_one_paretoMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hIndep : iIndepFun X P)
    (hLaw : ∀ k, HasLaw (X k) (paretoMeasure 1 1) P) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n : ℕ ↦ ⟨P.map (fun ω ↦ ((n : ℝ))⁻¹ *
          (∑ k ∈ Finset.range n, X k ω -
            (n : ℝ) * truncatedMean (paretoMeasure 1 1) n)),
        (Measure.isProbabilityMeasure_map_iff (aemeasurable_const.mul
          ((Finset.aemeasurable_fun_sum _ fun k _ ↦ (hLaw k).aemeasurable).sub
            aemeasurable_const))).mpr inferInstance⟩)
      atTop (𝓝 ⟨stableAttrOneMeasure 1 1 (1 - Real.eulerMascheroniConstant),
        isProbabilityMeasure_stableAttrOneMeasure (by simp) _ _⟩) := by
  have _ := isProbabilityMeasure_paretoMeasure zero_lt_one one_pos
  simpa only [one_mul] using tendsto_probabilityMeasure_stable_one_of_right_tail one_pos hIndep hLaw
    (by simpa only [Real.rpow_one] using tendsto_rpow_mul_paretoMeasure_Ici one_pos)
    (by simpa only [Real.rpow_one] using tendsto_rpow_mul_paretoMeasure_Iic_neg one_pos)

/-- **Non-vacuity witness for $\alpha = 1$ (`min x n`-centering)**: for i.i.d.
$\mathrm{Pareto}(1, 1)$ random variables, $n^{-1}(\sum_{k < n} X_k - n \int \min(x, n))$
converges in distribution to `stableAttrOneMeasure 1 1 (-γ)`. -/
theorem tendstoInDistribution_stable_one_paretoMeasure_min {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} (hIndep : iIndepFun X P)
    (hLaw : ∀ k, HasLaw (X k) (paretoMeasure 1 1) P)
    (hZ : HasLaw Z (stableAttrOneMeasure 1 1 (-Real.eulerMascheroniConstant)) P') :
    ¬ Integrable id (paretoMeasure 1 1) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ ((n : ℝ))⁻¹ *
          (∑ k ∈ Finset.range n, X k ω -
            (n : ℝ) * ∫ x : ℝ, min x n ∂(paretoMeasure 1 1)))
        atTop Z (fun _ ↦ P) P' := by
  have _ := isProbabilityMeasure_paretoMeasure zero_lt_one one_pos
  refine ⟨TauCeti.Probability.not_integrable_id_paretoMeasure zero_lt_one one_pos le_rfl, ?_⟩
  simpa only [neg_one_mul] using tendstoInDistribution_stable_one_of_right_tail_min one_pos
    (ae_nonneg_id_paretoMeasure 1) hIndep hLaw
    (by simpa only [Real.rpow_one] using tendsto_rpow_mul_paretoMeasure_Ici one_pos)
    (by simpa only [neg_one_mul] using hZ)

/-- **Explicit logarithmic centering for $\mathrm{Pareto}(1, 1)$**:
$n^{-1}\sum_{k < n} X_k - (\log n + 1)$ converges in distribution to
`stableAttrOneMeasure 1 1 (-γ)`. -/
theorem tendstoInDistribution_stable_one_paretoMeasure_log {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} (hIndep : iIndepFun X P)
    (hLaw : ∀ k, HasLaw (X k) (paretoMeasure 1 1) P)
    (hZ : HasLaw Z (stableAttrOneMeasure 1 1 (-Real.eulerMascheroniConstant)) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦
        ((n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * (Real.log n + 1)))
      atTop Z (fun _ ↦ P) P' := by
  have hmin := (tendstoInDistribution_stable_one_paretoMeasure_min hIndep hLaw hZ).2
  refine ⟨fun _ ↦ aemeasurable_const.mul ((Finset.aemeasurable_fun_sum _ fun k _ ↦
    (hLaw k).aemeasurable).sub aemeasurable_const), hZ.aemeasurable, ?_⟩
  refine hmin.tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  ext : 1
  simp only [ProbabilityMeasure.coe_mk,
    integral_min_paretoMeasure_one (Nat.one_le_cast.mpr hn)]

end ParetoWitness

end ProbabilityTheory

