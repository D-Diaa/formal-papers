/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Integral.StrongLogConcave.ExtendedCovariance
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Constrained Half-Line Witnesses for Extended-Real Strongly Log-Concave Measures

This file provides constrained half-line exactness and sharpness witnesses complementing
`PaperLib.MeasureTheory.Integral.StrongLogConcave.ExtendedCovariance`:

* `MeasureTheory.variance_halfline_quadratic_ereal_eq`: the constrained quadratic potential
  `V(x) = (κ / 2) * x ^ 2` on `[0, ∞)` and `+∞` off `[0, ∞)` (`0 < κ`) gives a valid extended-real
  strongly log-concave probability measure with partition `√(π / (2κ))` and exact variance
  `(1 - 2 / π) / κ < κ⁻¹`.
* `MeasureTheory.exists_halfline_exponential_variance_gt`: the constrained exponential family
  `V_ε(x) = ε * x` on `[0, ∞)` and `+∞` off `[0, ∞)` (`ε > 0`) shows that strict strong
  convexity `0 < κ` is sharp even on `[0, ∞)`, with variance `1 / ε ^ 2` unbounded as `ε → 0⁺`.

## Main declarations

* `MeasureTheory.variance_halfline_quadratic_ereal_eq`
* `MeasureTheory.exists_halfline_exponential_variance_gt`
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section Witnesses

private lemma lsc_ite_Ici_real {g : ℝ → ℝ} (hg : Continuous g) :
    LowerSemicontinuous (fun x : ℝ ↦ if (0 : ℝ) ≤ x then (g x : EReal) else ⊤) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  induction y using EReal.rec with
  | bot =>
    have heq : (fun x : ℝ ↦ if (0 : ℝ) ≤ x then (g x : EReal) else ⊤) ⁻¹' Iic ⊥ = ∅ := by
      ext x; by_cases hx : 0 ≤ x <;> simp [hx]
    rw [heq]; exact isClosed_empty
  | coe r =>
    have heq : (fun x : ℝ ↦ if (0 : ℝ) ≤ x then (g x : EReal) else ⊤) ⁻¹' Iic (r : EReal) =
        Ici (0 : ℝ) ∩ g ⁻¹' Iic r := by
      ext x; by_cases hx : 0 ≤ x <;> simp [hx]
    rw [heq]
    exact isClosed_Ici.inter (isClosed_Iic.preimage hg)
  | top => simp

private lemma integral_even_eq_two_mul_Ioi {g : ℝ → ℝ} (hg_even : ∀ x, g (-x) = g x)
    (hg_int : Integrable g volume) :
    ∫ x : ℝ, g x = 2 * ∫ x in Ioi (0 : ℝ), g x := by
  have hadd := setIntegral_union (Iic_disjoint_Ioi (a := (0 : ℝ)) le_rfl) measurableSet_Ioi
    (hg_int.integrableOn (s := Iic 0)) (hg_int.integrableOn (s := Ioi 0))
  rw [Iic_union_Ioi, setIntegral_univ] at hadd
  have hsym : ∫ x in Iic (0 : ℝ), g x = ∫ x in Ioi (0 : ℝ), g x := by
    rw [← restrict_Iio_eq_restrict_Iic, ← integral_indicator measurableSet_Iio,
      ← integral_indicator measurableSet_Ioi,
      ← integral_neg_eq_self (fun x : ℝ ↦ (Ioi (0 : ℝ)).indicator g x) volume]
    congr 1; ext x
    simp only [Set.indicator, mem_Iio, mem_Ioi, Left.neg_pos_iff]
    split_ifs <;> simp [hg_even]
  linarith

private lemma halfline_gaussian_integral_val {κ : ℝ} (hκ : 0 < κ) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(κ / 2) * x ^ 2) = Real.sqrt (Real.pi / (2 * κ)) := by
  have hint_full : Integrable (fun x : ℝ ↦ Real.exp (-(κ / 2) * x ^ 2)) volume := by
    simpa [neg_mul] using integrableOn_univ.mp <|
      ((strongConvexOn_univ_iff_convexOn_sub_norm_sq.mpr (by
        have heq : (fun x : ℝ ↦ (κ / 2) * x ^ 2 - κ / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
          ext x; simp [Real.norm_eq_abs, sq_abs]
        rw [heq]; exact convexOn_const 0 convex_univ)).integrable_exp_neg hκ).integrableOn
  have hsplit := integral_even_eq_two_mul_Ioi (g := fun x : ℝ ↦ Real.exp (-(κ / 2) * x ^ 2))
    (fun x ↦ by ring_nf) hint_full
  have hg : ∫ x : ℝ, Real.exp (-(κ / 2) * x ^ 2) = Real.sqrt (Real.pi / (κ / 2)) := by
    simpa using integral_gaussian (κ / 2)
  have hdiv : Real.sqrt (Real.pi / (κ / 2)) / 2 = Real.sqrt (Real.pi / (2 * κ)) := by
    symm
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow,
      Real.sq_sqrt (by positivity)]
    field_simp [hκ.ne']
  linarith

private lemma halfline_gaussian_sq_moment {κ : ℝ} (hκ : 0 < κ) :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-(κ / 2) * x ^ 2) =
      κ⁻¹ * Real.sqrt (Real.pi / (2 * κ)) := by
  set V : ℝ → ℝ := fun x ↦ (κ / 2) * x ^ 2
  have hsc : StrongConvexOn Set.univ κ V := by
    rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
    have heq : (fun x : ℝ ↦ V x - κ / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
      ext x; simp [V, Real.norm_eq_abs, sq_abs]
    rw [heq]; exact convexOn_const 0 convex_univ
  set v0 : ℝ≥0 := ⟨κ⁻¹, by positivity⟩
  have hv0 : v0 ≠ 0 := fun h ↦ (inv_pos.mpr hκ).ne' (congrArg NNReal.toReal h)
  have hZ' : logConcavePartition V = Real.sqrt (2 * Real.pi * (v0 : ℝ)) := by
    rw [logConcavePartition_def]
    have h1 : (fun x : ℝ ↦ Real.exp (-V x)) = fun x ↦ Real.exp (-(κ / 2) * x ^ 2) := by
      ext y; simp [V, neg_mul]
    rw [h1, integral_gaussian]; congr 1; change Real.pi / (κ / 2) = 2 * Real.pi * κ⁻¹
    field_simp [hκ.ne']
  have hv0_coe : (v0 : ℝ) = κ⁻¹ := rfl
  have hgauss : logConcaveMeasure V = gaussianReal 0 v0 := by
    rw [logConcaveMeasure_def, gaussianReal_of_var_ne_zero 0 hv0, gaussianPDF_def]
    congr 1; ext x
    simp only [logConcaveDensity_def, gaussianPDFReal, hZ', V, sub_zero]
    rw [hv0_coe]
    congr 2
    field_simp [hκ.ne']
  have hfull_sq : ∫ x : ℝ, x ^ 2 * Real.exp (-(κ / 2) * x ^ 2) =
      κ⁻¹ * (2 * Real.sqrt (Real.pi / (2 * κ))) := by
    have hv := variance_id_gaussianReal (μ := 0) (v := v0)
    rw [variance_eq_integral measurable_id.aemeasurable, ← hgauss] at hv
    have hmean0 : ∫ x : ℝ, x ∂logConcaveMeasure V = 0 := by
      rw [hgauss, integral_id_gaussianReal]
    simp only [id_eq, hmean0, sub_zero] at hv
    rw [logConcaveMeasure_def, integral_withDensity_eq_integral_toReal_smul
      hsc.continuous_logConcaveDensity.measurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hv
    simp_rw [ENNReal.toReal_ofReal (hsc.logConcaveDensity_pos hκ _).le, logConcaveDensity_def,
      smul_eq_mul, mul_assoc, integral_const_mul] at hv
    have hZ_val : 0 < logConcavePartition V := hsc.logConcavePartition_pos hκ
    have hmul := congr_arg (logConcavePartition V * ·) hv
    rw [← mul_assoc, mul_inv_cancel₀ hZ_val.ne', one_mul] at hmul
    have hZ_twice : logConcavePartition V = 2 * Real.sqrt (Real.pi / (2 * κ)) := by
      rw [logConcavePartition_def]
      have h1 : (fun x : ℝ ↦ Real.exp (-V x)) = fun x ↦ Real.exp (-(κ / 2) * x ^ 2) := by
        ext x; simp [V, neg_mul]
      have hint_f : Integrable (fun x : ℝ ↦ Real.exp (-(κ / 2) * x ^ 2)) volume := by
        simpa [h1] using hsc.integrable_exp_neg hκ
      rw [h1, integral_even_eq_two_mul_Ioi (fun x ↦ by ring_nf) hint_f,
        halfline_gaussian_integral_val hκ]
    have hswap : (fun x : ℝ ↦ Real.exp (-V x) * x ^ 2) =
        fun x ↦ x ^ 2 * Real.exp (-(κ / 2) * x ^ 2) := by
      ext x; simp only [V]; ring_nf
    rw [hswap, hZ_twice] at hmul
    rw [hmul, hv0_coe]
    ring
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-(κ / 2) * x ^ 2)) volume := by
    have hmem2 := hsc.memLp_id_two_logConcaveMeasure hκ
    rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id] at hmem2
    have hdens_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (logConcaveDensity V x)) :=
      hsc.continuous_logConcaveDensity.measurable.ennreal_ofReal
    rw [logConcaveMeasure_def, integrable_withDensity_iff hdens_meas
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hmem2
    have heq : (fun x : ℝ ↦ x ^ 2 * Real.exp (-(κ / 2) * x ^ 2)) =
        fun x ↦ logConcavePartition V *
          (‖(id : ℝ → ℝ) x‖ ^ 2 * (ENNReal.ofReal (logConcaveDensity V x)).toReal) := by
      ext x
      rw [ENNReal.toReal_ofReal (hsc.logConcaveDensity_pos hκ x).le, logConcaveDensity_apply]
      have hZpos := hsc.logConcavePartition_pos hκ
      have hVexp : -V x = -(κ / 2) * x ^ 2 := by simp [V, neg_mul]
      simp only [id_eq, Real.norm_eq_abs, sq_abs, hVexp]
      field_simp [hZpos.ne']
    rw [heq]
    exact hmem2.const_mul (logConcavePartition V)
  have hsplit2 := integral_even_eq_two_mul_Ioi
    (g := fun x : ℝ ↦ x ^ 2 * Real.exp (-(κ / 2) * x ^ 2)) (fun x ↦ by ring_nf) hint_sq
  linarith

/-- **Constrained half-line quadratic witness**: for the `κ`-strongly convex extended-real
potential `V(x) = (κ / 2) * x ^ 2` on `[0, ∞)` and `+∞` on `(-∞, 0)` (`0 < κ`), `V` satisfies
`VariationalAnalysis.IsStronglyConvexWith κ V`, is lower semicontinuous and never `⊥`, has positive
partition function `√(π / (2κ))`, induces a probability measure with mean `√(2 / (πκ))`, second
moment `κ⁻¹`, and exact variance `(1 - 2 / π) / κ < κ⁻¹`. -/
theorem variance_halfline_quadratic_ereal_eq {κ : ℝ} (hκ : 0 < κ) :
    let V : ℝ → EReal := fun x ↦ if 0 ≤ x then ((κ / 2 * x ^ 2 : ℝ) : EReal) else ⊤
    VariationalAnalysis.IsStronglyConvexWith κ V ∧ LowerSemicontinuous V ∧ (∀ x, V x ≠ ⊥) ∧
      logConcaveERealPartition V = Real.sqrt (Real.pi / (2 * κ)) ∧
      0 < logConcaveERealPartition V ∧ IsProbabilityMeasure (logConcaveERealMeasure V) ∧
      ∫ x : ℝ, x ∂(logConcaveERealMeasure V) = Real.sqrt (2 / (Real.pi * κ)) ∧
      ∫ x : ℝ, x ^ 2 ∂(logConcaveERealMeasure V) = κ⁻¹ ∧
      variance (id : ℝ → ℝ) (logConcaveERealMeasure V) = (1 - 2 / Real.pi) / κ ∧
      (1 - 2 / Real.pi) / κ < κ⁻¹ := by
  intro V
  have hV : VariationalAnalysis.IsStronglyConvexWith κ V := by
    rw [show V = fun x : ℝ ↦ if x ∈ Ici (0 : ℝ) then ((κ / 2 * x ^ 2 : ℝ) : EReal) else ⊤ from rfl,
      isStronglyConvexWith_ite_iff, strongConvexOn_iff_convex]
    have heq : (fun x : ℝ ↦ κ / 2 * x ^ 2 - κ / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
      ext x; simp [Real.norm_eq_abs, sq_abs]
    rw [heq]; exact convexOn_const 0 (convex_Ici 0)
  have hlsc : LowerSemicontinuous V :=
    lsc_ite_Ici_real (continuous_const.mul (continuous_id.pow 2))
  have hbot : ∀ x : ℝ, V x ≠ ⊥ := fun x ↦ by
    by_cases hx : 0 ≤ x
    · have hVeq : V x = ((κ / 2 * x ^ 2 : ℝ) : EReal) := by simp [V, hx]
      rw [hVeq]; exact EReal.coe_ne_bot _
    · have hVeq : V x = ⊤ := by simp [V, hx]
      rw [hVeq]; simp
  have hnegexp : ∀ x : ℝ,
      erealNegExp V x = if 0 ≤ x then Real.exp (-(κ / 2) * x ^ 2) else 0 := fun x ↦ by
    by_cases hx : 0 ≤ x
    · have hVeq : V x = ((κ / 2 * x ^ 2 : ℝ) : EReal) := by simp [V, hx]
      rw [erealNegExp_apply, hVeq, ← EReal.coe_neg, EReal.exp_coe,
        ENNReal.toReal_ofReal (Real.exp_pos _).le]
      simp [hx, neg_mul]
    · have hVeq : V x = ⊤ := by simp [V, hx]
      rw [erealNegExp_eq_zero_of_eq_top hVeq]
      simp [hx]
  have hZ_eq : logConcaveERealPartition V = Real.sqrt (Real.pi / (2 * κ)) := by
    rw [logConcaveERealPartition_def]
    have hind : erealNegExp V =
        (Ici (0 : ℝ)).indicator (fun x ↦ Real.exp (-(κ / 2) * x ^ 2)) := by
      ext x
      rw [hnegexp x]
      by_cases hx : 0 ≤ x <;> simp [Set.indicator, hx]
    rw [hind, integral_indicator measurableSet_Ici, ← restrict_Ioi_eq_restrict_Ici,
      halfline_gaussian_integral_val hκ]
  have hZ_pos : 0 < logConcaveERealPartition V := by
    rw [hZ_eq]; exact Real.sqrt_pos.mpr (by positivity)
  have hprob : IsProbabilityMeasure (logConcaveERealMeasure V) :=
    isProbabilityMeasure_logConcaveERealMeasure hκ hV hlsc hbot hZ_pos
  have hmem : MemLp (id : ℝ → ℝ) 2 (logConcaveERealMeasure V) :=
    memLp_id_two_logConcaveERealMeasure hκ hV hlsc hbot hZ_pos
  have hdens_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (logConcaveERealDensity V x)) := by
    have heq : logConcaveERealDensity V =
        fun x ↦ (logConcaveERealPartition V)⁻¹ * erealNegExp V x :=
      logConcaveERealDensity_def V
    rw [heq]
    exact (measurable_const.mul
      ((EReal.exp_monotone.measurable.comp
        (continuous_neg.measurable.comp hlsc.measurable)).ennreal_toReal)).ennreal_ofReal
  have hM1_Ioi : ∫ x in Ioi (0 : ℝ), x * Real.exp (-(κ / 2) * x ^ 2) = κ⁻¹ := by
    have hfull_int : Integrable (fun x : ℝ ↦ |x| * Real.exp (-(κ / 2) * x ^ 2)) volume := by
      have hsc : StrongConvexOn Set.univ κ (fun x : ℝ ↦ (κ / 2) * x ^ 2) := by
        rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
        have heq : (fun x : ℝ ↦ (κ / 2) * x ^ 2 - κ / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
          ext x; simp [Real.norm_eq_abs, sq_abs]
        rw [heq]; exact convexOn_const 0 convex_univ
      have : IsProbabilityMeasure (logConcaveMeasure (fun x : ℝ ↦ (κ / 2) * x ^ 2)) :=
        hsc.isProbabilityMeasure_logConcaveMeasure hκ
      have h1 := ((hsc.hasFiniteMoment_logConcaveMeasure hκ
        ENNReal.ofNat_ne_top).memLp_id.integrable one_le_two)
      have hdens_m : Measurable (fun x : ℝ ↦ ENNReal.ofReal
          (logConcaveDensity (fun y : ℝ ↦ (κ / 2) * y ^ 2) x)) :=
        hsc.continuous_logConcaveDensity.measurable.ennreal_ofReal
      rw [logConcaveMeasure_def, integrable_withDensity_iff hdens_m
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h1
      have hnorm : Integrable (fun x : ℝ ↦
          logConcavePartition (fun y : ℝ ↦ (κ / 2) * y ^ 2) *
            ‖(id : ℝ → ℝ) x *
              (ENNReal.ofReal (logConcaveDensity (fun y : ℝ ↦ (κ / 2) * y ^ 2) x)).toReal‖)
          volume := h1.norm.const_mul _
      refine hnorm.congr (.of_forall fun x ↦ ?_)
      dsimp only
      rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.toReal_ofReal (hsc.logConcaveDensity_pos hκ x).le, logConcaveDensity_apply,
        id_eq, Real.norm_eq_abs]
      have hZp := hsc.logConcavePartition_pos hκ
      rw [mul_left_comm |x|, ← mul_assoc, mul_inv_cancel₀ hZp.ne', one_mul, neg_mul]
    have hint1 : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-(κ / 2) * x ^ 2)) (Ioi 0) :=
      (hfull_int.integrableOn (s := Ioi 0)).congr_fun
        (fun x (hx : 0 < x) ↦ by simp [abs_of_pos hx]) measurableSet_Ioi
    have hderiv : ∀ x ∈ Ici (0 : ℝ),
        HasDerivAt (fun u : ℝ ↦ -κ⁻¹ * Real.exp (-(κ / 2) * u ^ 2))
          (x * Real.exp (-(κ / 2) * x ^ 2)) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ -(κ / 2) * u ^ 2) (-κ * x) x := by
        convert ((hasDerivAt_pow 2 x).const_mul (-(κ / 2))) using 1; ring
      convert (h1.exp).const_mul (-κ⁻¹) using 1
      field_simp [hκ.ne']
    have htend : Tendsto (fun u : ℝ ↦ -κ⁻¹ * Real.exp (-(κ / 2) * u ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ -(κ / 2) * u ^ 2) atTop atBot := by
        have hsq : Tendsto (fun u : ℝ ↦ u ^ 2) atTop atTop :=
          tendsto_pow_atTop (by norm_num : 2 ≠ 0)
        exact (tendsto_neg_atTop_atBot.comp (hsq.const_mul_atTop (half_pos hκ))).congr
          fun x ↦ by simp only [Function.comp_apply]; ring
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-κ⁻¹)
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint1 htend]
    simp
  have hmean : ∫ x : ℝ, x ∂(logConcaveERealMeasure V) = (logConcaveERealPartition V)⁻¹ * κ⁻¹ := by
    rw [logConcaveERealMeasure_def, integral_withDensity_eq_integral_toReal_smul hdens_meas
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (logConcaveERealDensity_nonneg V _),
      logConcaveERealDensity_apply, smul_eq_mul, mul_assoc, integral_const_mul]
    have hind : (fun x : ℝ ↦ erealNegExp V x * x) =
        (Ici (0 : ℝ)).indicator (fun x ↦ x * Real.exp (-(κ / 2) * x ^ 2)) := by
      ext x
      rw [hnegexp x]
      by_cases hx : 0 ≤ x <;> simp [Set.indicator, hx, mul_comm]
    rw [hind, integral_indicator measurableSet_Ici, ← restrict_Ioi_eq_restrict_Ici, hM1_Ioi]
  have hmean_val : ∫ x : ℝ, x ∂(logConcaveERealMeasure V) = Real.sqrt (2 / (Real.pi * κ)) := by
    rw [hmean, hZ_eq]
    symm
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, inv_pow,
      Real.sq_sqrt (by positivity)]
    field_simp [hκ.ne', Real.pi_pos.ne']
  have hM2 : ∫ x : ℝ, x ^ 2 ∂(logConcaveERealMeasure V) = κ⁻¹ := by
    rw [logConcaveERealMeasure_def, integral_withDensity_eq_integral_toReal_smul hdens_meas
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (logConcaveERealDensity_nonneg V _),
      logConcaveERealDensity_apply, smul_eq_mul, mul_assoc, integral_const_mul]
    have hind : (fun x : ℝ ↦ erealNegExp V x * x ^ 2) =
        (Ici (0 : ℝ)).indicator (fun x ↦ x ^ 2 * Real.exp (-(κ / 2) * x ^ 2)) := by
      ext x
      rw [hnegexp x]
      by_cases hx : 0 ≤ x <;> simp [Set.indicator, hx, mul_comm]
    rw [hind, integral_indicator measurableSet_Ici, ← restrict_Ioi_eq_restrict_Ici,
      halfline_gaussian_sq_moment hκ, ← hZ_eq]
    field_simp [hZ_pos.ne']
  have hvar_eq : variance (id : ℝ → ℝ) (logConcaveERealMeasure V) = (1 - 2 / Real.pi) / κ := by
    rw [variance_eq_sub hmem]
    simp only [id_eq, Pi.pow_apply, hM2, hmean]
    have hZ_sq : (logConcaveERealPartition V) ^ 2 = Real.pi / (2 * κ) := by
      rw [hZ_eq, Real.sq_sqrt (by positivity)]
    calc κ⁻¹ - ((logConcaveERealPartition V)⁻¹ * κ⁻¹) ^ 2
        = κ⁻¹ - (logConcaveERealPartition V ^ 2)⁻¹ * κ⁻¹ ^ 2 := by ring
      _ = κ⁻¹ - (Real.pi / (2 * κ))⁻¹ * κ⁻¹ ^ 2 := by rw [hZ_sq]
      _ = (1 - 2 / Real.pi) / κ := by field_simp [hκ.ne', Real.pi_ne_zero]
  have hlt_inv : (1 - 2 / Real.pi) / κ < κ⁻¹ := by
    rw [← one_div]
    exact div_lt_div_of_pos_right (by linarith [div_pos two_pos Real.pi_pos]) hκ
  exact ⟨hV, hlsc, hbot, hZ_eq, hZ_pos, hprob, hmean_val, hM2, hvar_eq, hlt_inv⟩

private lemma integrableOn_pow_mul_exp_neg_Ioi (k : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-c * x)) (Ioi 0) := by
  have hhalf : IntegrableOn (fun x : ℝ ↦ Real.exp (-(c / 2) * x)) (Ioi 0) := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hc)) 0
  refine (hhalf.const_mul ((2 / c) ^ k * (k.factorial : ℝ))).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hfac : ((c / 2) * x) ^ k / (k.factorial : ℝ) ≤ Real.exp ((c / 2) * x) :=
    Real.pow_div_factorial_le_exp _ (by positivity) k
  have hpow_le : x ^ k ≤ (2 / c) ^ k * (k.factorial : ℝ) * Real.exp ((c / 2) * x) := by
    rw [mul_pow] at hfac
    have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp hfac
    have h2 : (c / 2) ^ k * (2 / c) ^ k = 1 := by
      rw [← mul_pow]; field_simp [hc.ne']; ring
    have h3 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (by positivity : (0 : ℝ) ≤ 2 / c) k)
    have h4 : (2 / c) ^ k * ((c / 2) ^ k * x ^ k) = x ^ k := by
      rw [← mul_assoc, mul_comm ((2 / c) ^ k), h2, one_mul]
    linarith
  have hmul := mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos (-c * x)).le
  have hexp : Real.exp ((c / 2) * x) * Real.exp (-c * x) = Real.exp (-(c / 2) * x) := by
    rw [← Real.exp_add]; congr 1; ring
  linarith [show (2 / c) ^ k * (k.factorial : ℝ) * Real.exp ((c / 2) * x) * Real.exp (-c * x) =
    (2 / c) ^ k * (k.factorial : ℝ) * Real.exp (-(c / 2) * x) by rw [mul_assoc, hexp]]

private lemma tendsto_pow_mul_exp_neg_const_zero (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u : ℝ ↦ u ^ k * Real.exp (-c * u)) atTop (𝓝 0) := by
  have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have hcomp : Tendsto (fun u : ℝ ↦ (c * u) ^ k * Real.exp (-(c * u))) atTop (𝓝 0) :=
    h0.comp (tendsto_id.const_mul_atTop hc)
  have hdiv := hcomp.div_const (c ^ k)
  simp only [zero_div] at hdiv
  refine hdiv.congr fun u ↦ ?_
  rw [mul_pow, mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero k hc.ne'), neg_mul]

private lemma integral_Ioi_x_mul_exp_neg {ε : ℝ} (hε : 0 < ε) :
    ∫ x in Ioi (0 : ℝ), x * Real.exp (-ε * x) = ε⁻¹ ^ 2 := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ -(u / ε + 1 / ε ^ 2) * Real.exp (-ε * u))
        (x * Real.exp (-ε * x)) x := fun x _ ↦ by
    have hpoly : HasDerivAt (fun u : ℝ ↦ -(u / ε + 1 / ε ^ 2)) (-(1 / ε)) x := by
      have h1 : HasDerivAt (fun u : ℝ ↦ u / ε) (1 / ε) x := by
        simpa using (hasDerivAt_id x).div_const ε
      convert (h1.add (hasDerivAt_const x (1 / ε ^ 2))).neg using 1
      simp
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-ε * u)) (-ε * Real.exp (-ε * x)) x := by
      have h1 : HasDerivAt (fun u : ℝ ↦ -ε * u) (-ε) x := by
        simpa using (hasDerivAt_id x).const_mul (-ε)
      simpa [mul_comm] using h1.exp
    convert hpoly.mul hexp using 1
    field_simp [hε.ne']; ring
  have htend : Tendsto (fun u : ℝ ↦ -(u / ε + 1 / ε ^ 2) * Real.exp (-ε * u)) atTop (𝓝 0) := by
    have hsum := (((tendsto_pow_mul_exp_neg_const_zero 1 hε).const_mul ε⁻¹).add
      ((tendsto_pow_mul_exp_neg_const_zero 0 hε).const_mul (1 / ε ^ 2))).neg
    rw [show -(ε⁻¹ * 0 + 1 / ε ^ 2 * 0) = (0 : ℝ) by ring] at hsum
    refine hsum.congr fun u ↦ ?_
    simp [pow_one, pow_zero, one_mul]; ring
  have hint1 : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-ε * x)) (Ioi 0) := by
    simpa [pow_one] using integrableOn_pow_mul_exp_neg_Ioi 1 hε
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint1 htend]
  simp

private lemma integral_Ioi_x_sq_mul_exp_neg {ε : ℝ} (hε : 0 < ε) :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-ε * x) = 2 * ε⁻¹ ^ 3 := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ -(u ^ 2 / ε + 2 * u / ε ^ 2 + 2 / ε ^ 3) * Real.exp (-ε * u))
        (x ^ 2 * Real.exp (-ε * x)) x := fun x _ ↦ by
    have hpoly : HasDerivAt (fun u : ℝ ↦ -(u ^ 2 / ε + 2 * u / ε ^ 2 + 2 / ε ^ 3))
        (-(2 * x / ε + 2 / ε ^ 2)) x := by
      have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / ε) (2 * x / ε) x := by
        convert (hasDerivAt_pow 2 x).div_const ε using 1; ring
      have h2 : HasDerivAt (fun u : ℝ ↦ 2 * u / ε ^ 2) (2 / ε ^ 2) x := by
        convert (((hasDerivAt_id x).const_mul (2 : ℝ)).div_const (ε ^ 2)) using 1
        · ext u; simp
        · ring
      convert ((h1.add h2).add (hasDerivAt_const x (2 / ε ^ 3))).neg using 1; ring
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-ε * u)) (-ε * Real.exp (-ε * x)) x := by
      have h1 : HasDerivAt (fun u : ℝ ↦ -ε * u) (-ε) x := by
        simpa using (hasDerivAt_id x).const_mul (-ε)
      simpa [mul_comm] using h1.exp
    convert hpoly.mul hexp using 1
    field_simp [hε.ne']; ring
  have htend : Tendsto
      (fun u : ℝ ↦ -(u ^ 2 / ε + 2 * u / ε ^ 2 + 2 / ε ^ 3) * Real.exp (-ε * u))
      atTop (𝓝 0) := by
    have h1 := ((tendsto_pow_mul_exp_neg_const_zero 2 hε).const_mul ε⁻¹).add
      ((tendsto_pow_mul_exp_neg_const_zero 1 hε).const_mul (2 / ε ^ 2))
    have h2 := (h1.add ((tendsto_pow_mul_exp_neg_const_zero 0 hε).const_mul (2 / ε ^ 3))).neg
    rw [show -(ε⁻¹ * 0 + 2 / ε ^ 2 * 0 + 2 / ε ^ 3 * 0) = (0 : ℝ) by ring] at h2
    refine h2.congr fun u ↦ ?_
    simp [pow_one, pow_zero, one_mul]; ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_pow_mul_exp_neg_Ioi 2 hε) htend]
  simp [sub_neg_eq_add]; ring

/-- **Sharpness counterexample (`κ = 0` fails for extended-real potentials)**: the constrained
exponential family `V_ε(x) = ε * x` on `[0, ∞)` and `+∞` on `(-∞, 0)` (`ε > 0`) satisfies
`VariationalAnalysis.IsStronglyConvexWith 0 V_ε`, is proper and lower semicontinuous with
`logConcaveERealPartition V_ε = ε⁻¹ > 0`, and has variance `ε⁻¹ ^ 2`, which exceeds any bound
`C : ℝ` for sufficiently small `ε > 0`. -/
theorem exists_halfline_exponential_variance_gt (C : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧
      let V : ℝ → EReal := fun x ↦ if 0 ≤ x then ((ε * x : ℝ) : EReal) else ⊤
      VariationalAnalysis.IsStronglyConvexWith 0 V ∧ LowerSemicontinuous V ∧ (∀ x, V x ≠ ⊥) ∧
        logConcaveERealPartition V = ε⁻¹ ∧
        0 < logConcaveERealPartition V ∧ IsProbabilityMeasure (logConcaveERealMeasure V) ∧
        variance (id : ℝ → ℝ) (logConcaveERealMeasure V) = ε⁻¹ ^ 2 ∧
        C < variance (id : ℝ → ℝ) (logConcaveERealMeasure V) := by
  set ε : ℝ := (Real.sqrt (max C 0 + 1))⁻¹
  have hε : 0 < ε := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  refine ⟨ε, hε, ?_⟩
  intro V
  have hV0 : VariationalAnalysis.IsStronglyConvexWith 0 V := by
    rw [show V = fun x : ℝ ↦ if x ∈ Ici (0 : ℝ) then ((ε * x : ℝ) : EReal) else ⊤ from rfl,
      isStronglyConvexWith_ite_iff, strongConvexOn_zero]
    refine ⟨convex_Ici 0, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul]; linarith
  have hlsc : LowerSemicontinuous V := lsc_ite_Ici_real (continuous_const.mul continuous_id)
  have hbot : ∀ x : ℝ, V x ≠ ⊥ := fun x ↦ by
    by_cases hx : 0 ≤ x
    · have hVeq : V x = ((ε * x : ℝ) : EReal) := by simp [V, hx]
      rw [hVeq]; exact EReal.coe_ne_bot _
    · have hVeq : V x = ⊤ := by simp [V, hx]
      rw [hVeq]; simp
  have hnegexp : ∀ x : ℝ, erealNegExp V x = if 0 ≤ x then Real.exp (-ε * x) else 0 := fun x ↦ by
    by_cases hx : 0 ≤ x
    · have hVeq : V x = ((ε * x : ℝ) : EReal) := by simp [V, hx]
      rw [erealNegExp_apply, hVeq, ← EReal.coe_neg, EReal.exp_coe,
        ENNReal.toReal_ofReal (Real.exp_pos _).le]
      simp [hx, neg_mul]
    · have hVeq : V x = ⊤ := by simp [V, hx]
      rw [erealNegExp_eq_zero_of_eq_top hVeq]
      simp [hx]
  have hint_pos0 : IntegrableOn (fun x : ℝ ↦ Real.exp (-ε * x)) (Ioi 0) := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0
  have hI0 : ∫ x in Ioi (0 : ℝ), Real.exp (-ε * x) = ε⁻¹ := by
    simpa [neg_mul, mul_zero, Real.exp_zero] using
      integral_exp_mul_Ioi (a := -ε) (neg_lt_zero.mpr hε) 0
  have hZ : logConcaveERealPartition V = ε⁻¹ := by
    rw [logConcaveERealPartition_def]
    have hind : erealNegExp V =
        (Ici (0 : ℝ)).indicator (fun x ↦ Real.exp (-ε * x)) := by
      ext x
      rw [hnegexp x]
      by_cases hx : 0 ≤ x <;> simp [Set.indicator, hx]
    rw [hind, integral_indicator measurableSet_Ici, ← restrict_Ioi_eq_restrict_Ici, hI0]
  have hZ_pos : 0 < logConcaveERealPartition V := by rw [hZ]; positivity
  have hint_all : Integrable (erealNegExp V) volume := by
    have hind : erealNegExp V =
        (Ici (0 : ℝ)).indicator (fun x ↦ Real.exp (-ε * x)) := by
      ext x
      rw [hnegexp x]
      by_cases hx : 0 ≤ x <;> simp [Set.indicator, hx]
    rw [hind, integrable_indicator_iff measurableSet_Ici]
    exact hint_pos0.congr_set_ae Ioi_ae_eq_Ici.symm
  have hprob : IsProbabilityMeasure (logConcaveERealMeasure V) := by
    refine ⟨?_⟩
    have hint_d : Integrable (logConcaveERealDensity V) volume := by
      rw [logConcaveERealDensity_def]; exact hint_all.const_mul _
    rw [logConcaveERealMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint_d (.of_forall (logConcaveERealDensity_nonneg V))]
    simp only [logConcaveERealDensity_apply, integral_const_mul]
    rw [← logConcaveERealPartition_def, inv_mul_cancel₀ hZ_pos.ne', ENNReal.ofReal_one]
  have hdens_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (logConcaveERealDensity V x)) := by
    have heq : logConcaveERealDensity V =
        fun x ↦ (logConcaveERealPartition V)⁻¹ * erealNegExp V x :=
      logConcaveERealDensity_def V
    rw [heq]
    exact (measurable_const.mul
      ((EReal.exp_monotone.measurable.comp
        (continuous_neg.measurable.comp hlsc.measurable)).ennreal_toReal)).ennreal_ofReal
  have hmem : MemLp (id : ℝ → ℝ) 2 (logConcaveERealMeasure V) := by
    rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id]
    have hsq_eq : (fun x : ℝ ↦ ‖(id : ℝ → ℝ) x‖ ^ 2) = fun x : ℝ ↦ x ^ 2 := by
      ext x; simp [Real.norm_eq_abs, sq_abs]
    rw [hsq_eq, logConcaveERealMeasure_def,
      integrable_withDensity_iff hdens_meas (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hind : (fun x : ℝ ↦ x ^ 2 * (ENNReal.ofReal (logConcaveERealDensity V x)).toReal) =
        (Ici (0 : ℝ)).indicator (fun x ↦ (logConcaveERealPartition V)⁻¹ *
          (x ^ 2 * Real.exp (-ε * x))) := by
      ext x
      rw [ENNReal.toReal_ofReal (logConcaveERealDensity_nonneg V x), logConcaveERealDensity_apply,
        hnegexp]
      by_cases hx : 0 ≤ x <;> simp [hx]; ring
    rw [hind, integrable_indicator_iff measurableSet_Ici]
    exact ((integrableOn_pow_mul_exp_neg_Ioi 2 hε).congr_set_ae
      Ioi_ae_eq_Ici.symm).const_mul _
  have hmean : ∫ x : ℝ, x ∂(logConcaveERealMeasure V) = ε⁻¹ := by
    rw [logConcaveERealMeasure_def, integral_withDensity_eq_integral_toReal_smul hdens_meas
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (logConcaveERealDensity_nonneg V _),
      logConcaveERealDensity_apply, smul_eq_mul, mul_assoc, integral_const_mul]
    have hind : (fun x : ℝ ↦ erealNegExp V x * x) =
        (Ici (0 : ℝ)).indicator (fun x ↦ x * Real.exp (-ε * x)) := by
      ext x
      rw [hnegexp x]
      by_cases hx : 0 ≤ x <;> simp [Set.indicator, hx, mul_comm]
    rw [hind, integral_indicator measurableSet_Ici, ← restrict_Ioi_eq_restrict_Ici,
      integral_Ioi_x_mul_exp_neg hε, hZ, inv_inv]
    field_simp [hε.ne']
  have hM2 : ∫ x : ℝ, x ^ 2 ∂(logConcaveERealMeasure V) = 2 * ε⁻¹ ^ 2 := by
    rw [logConcaveERealMeasure_def, integral_withDensity_eq_integral_toReal_smul hdens_meas
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (logConcaveERealDensity_nonneg V _),
      logConcaveERealDensity_apply, smul_eq_mul, mul_assoc, integral_const_mul]
    have hind : (fun x : ℝ ↦ erealNegExp V x * x ^ 2) =
        (Ici (0 : ℝ)).indicator (fun x ↦ x ^ 2 * Real.exp (-ε * x)) := by
      ext x
      rw [hnegexp x]
      by_cases hx : 0 ≤ x <;> simp [Set.indicator, hx, mul_comm]
    rw [hind, integral_indicator measurableSet_Ici, ← restrict_Ioi_eq_restrict_Ici,
      integral_Ioi_x_sq_mul_exp_neg hε, hZ, inv_inv]
    field_simp [hε.ne']
  have hvar : variance (id : ℝ → ℝ) (logConcaveERealMeasure V) = ε⁻¹ ^ 2 := by
    rw [variance_eq_sub hmem]
    simp only [id_eq, Pi.pow_apply, hM2, hmean]
    ring
  refine ⟨hV0, hlsc, hbot, hZ, hZ_pos, hprob, hvar, ?_⟩
  rw [hvar]
  have hinv_sq : ε⁻¹ ^ 2 = max C 0 + 1 := by
    simp only [ε, inv_inv, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ max C 0 + 1)]
  rw [hinv_sq]
  linarith [le_max_left C 0]

end Witnesses

end MeasureTheory
