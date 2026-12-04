/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Distributions.GammaMedian.ChenRubin
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration

/-!
# Sharpened Laurent–Massart Chi-Squared Tails and Empirical Gaussian Mean Concentration

This module proves the factor-`1 / 2` sharpened Laurent–Massart upper tail inequality for
`TauCeti.Probability.chiSquaredMeasure` and transfers it to Euclidean norms of standard Gaussian
vectors and empirical averages of independent isotropic Gaussian samples:

1. **Sharpened Laurent–Massart chi-squared upper tail**:
   For every `0 < d` and `0 ≤ x`,
   `(chiSquaredMeasure d).real (Set.Ici (d + 2 * √(d * x) + 2 * x)) ≤ (1 / 2) * Real.exp (-x)`
   (with strict `< 1 / 2` at `x = 0` via the Chen–Rubin median upper bound from
   `PaperLib.Probability.Distributions.GammaMedian.ChenRubin`, and likelihood-ratio rescaling
   combined with the quadratic Taylor lower bound `1 + z + z ^ 2 / 2 ≤ Real.exp z` for `x > 0`),
   together with `Set.Ioi` and unsharpened `0 ≤ d` `≤ Real.exp (-x)` variants.
2. **Isotropic Gaussian vector and empirical-mean Euclidean-norm tails**:
   For `g` distributed as `stdGaussian E` on a finite-dimensional real inner product space `E`,
   `‖g‖ ^ 2` has law `chiSquaredMeasure (Module.finrank ℝ E)`. Consequently, for `n ≥ 1`
   independent samples `X i ~ N(μ, σ² I_d)` in `EuclideanSpace ℝ (Fin d)` and `δ ∈ (0, 1]`,
   `P.real {ω | σ * (√(d + 2 * √(d * log (1 / δ)) + 2 * log (1 / δ)) / √n) ≤
     ‖((n : ℝ)⁻¹ • ∑ i, X i ω) - μ‖} ≤ δ / 2`.
3. **Sharpness boundary cases**:
   Strict sub-half tail at `(d, x) = (1, 0)` and failure of the `1 / 2` factor at the degenerate
   boundary `d = 0, x = 0` (`(chiSquaredMeasure 0).real (Set.Ici 0) = 1`).

## Main declarations

- `ProbabilityTheory.measureReal_chiSquaredMeasure_Ici_self_lt_half`
- `ProbabilityTheory.measureReal_chiSquaredMeasure_Ici_laurentMassart`
- `ProbabilityTheory.measureReal_chiSquaredMeasure_Ioi_laurentMassart`
- `ProbabilityTheory.measureReal_chiSquaredMeasure_Ici_le_exp_laurentMassart`
- `ProbabilityTheory.hasLaw_norm_sq_stdGaussian`
- `ProbabilityTheory.HasLaw.measureReal_norm_ge_laurentMassart`
- `ProbabilityTheory.iIndepFun.measureReal_norm_mean_sub_ge_le_half_mul`
- `ProbabilityTheory.iIndepFun.measureReal_norm_mean_sub_gt_le_half_mul`
- `ProbabilityTheory.iIndepFun.measureReal_norm_mean_sub_ge_le`
- `ProbabilityTheory.chiSquaredMeasure_one_Ici_one_lt_half`
- `ProbabilityTheory.chiSquaredMeasure_zero_Ici_zero_eq_one`
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Sharpened Laurent–Massart upper tail for `chiSquaredMeasure` -/

section ChiSquaredLaurentMassart

private lemma one_add_add_half_sq_le_exp {z : ℝ} (hz : 0 ≤ z) :
    1 + z + z ^ 2 / 2 ≤ Real.exp z := by
  have h := Real.sum_le_exp_of_nonneg hz 3
  simpa [Finset.sum_range_succ, Nat.factorial] using h

/-- **Strict sub-half tail at the mean** (`x = 0`): for every `d > 0`,
`(chiSquaredMeasure d).real (Set.Ici d) < 1 / 2`. -/
public theorem measureReal_chiSquaredMeasure_Ici_self_lt_half {d : ℝ} (hd : 0 < d) :
    (chiSquaredMeasure d).real (Set.Ici d) < 1 / 2 := by
  have hd2 : 0 < d / 2 := half_pos hd
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf_lt : (1 / 2 : ℝ) < 1 := by norm_num
  have hrate_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have _ : IsProbabilityMeasure (gammaMeasure (d / 2) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure hd2 hrate_pos
  have _ : IsProbabilityMeasure (chiSquaredMeasure d) :=
    isProbabilityMeasure_chiSquaredMeasure hd.le
  have _ : NullSingletonClass (chiSquaredMeasure d) :=
    nullSingletonClass_chiSquaredMeasure hd
  have hq : (gammaMeasure (d / 2) (1 / 2)).quantile (1 / 2) < d := by
    have h := quantile_gammaMeasure_one_half_lt_div hd2 hrate_pos
    simpa [div_eq_mul_inv] using h
  have hcdf_gt : 1 / 2 < (gammaMeasure (d / 2) (1 / 2)).real (Set.Iic d) := by
    have hq_mem : (gammaMeasure (d / 2) (1 / 2)).quantile (1 / 2) ∈ Ioo (0 : ℝ) d := by
      refine ⟨?_, hq⟩
      rw [TauCeti.Probability.quantile_gammaMeasure hd2 hrate_pos]
      exact div_pos (inverseRegularizedGamma_pos hd2 ⟨hhalf_pos, hhalf_lt⟩) hrate_pos
    have hle : 1 / 2 ≤ cdf (gammaMeasure (d / 2) (1 / 2))
        ((gammaMeasure (d / 2) (1 / 2)).quantile (1 / 2)) :=
      Measure.le_cdf_quantile _ hhalf_lt
    have hmono : StrictMonoOn (regularizedGamma (d / 2)) (Ici 0) :=
      strictMonoOn_regularizedGamma hd2
    have hlt := hmono (mem_Ici.mpr (mul_pos hrate_pos hq_mem.1).le)
      (mem_Ici.mpr (mul_pos hrate_pos hd).le) (mul_lt_mul_of_pos_left hq hrate_pos)
    rw [TauCeti.Probability.cdf_gammaMeasure_eq hd2 hrate_pos] at hle
    have hgt_cdf : 1 / 2 < cdf (gammaMeasure (d / 2) (1 / 2)) d := by
      rw [TauCeti.Probability.cdf_gammaMeasure_eq hd2 hrate_pos]
      exact hle.trans_lt hlt
    rwa [cdf_eq_real] at hgt_cdf
  have hIci_eq : (chiSquaredMeasure d).real (Set.Ici d) =
      1 - (gammaMeasure (d / 2) (1 / 2)).real (Set.Iic d) := by
    rw [measureReal_congr (Ioi_ae_eq_Ici (a := d)).symm,
      show Set.Ioi d = (Set.Iic d)ᶜ by ext y; simp,
      probReal_compl_eq_one_sub measurableSet_Iic, chiSquaredMeasure_eq_gammaMeasure hd]
  linarith

/-- **Sharpened Laurent–Massart chi-squared upper tail inequality**: for every `d > 0` and
`x ≥ 0`, `(chiSquaredMeasure d).real (Set.Ici (d + 2 * √(d * x) + 2 * x)) ≤ (1 / 2) * exp (-x)`.
-/
public theorem measureReal_chiSquaredMeasure_Ici_laurentMassart {d x : ℝ} (hd : 0 < d)
    (hx : 0 ≤ x) :
    (chiSquaredMeasure d).real (Set.Ici (d + 2 * √(d * x) + 2 * x)) ≤
      (1 / 2) * Real.exp (-x) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simpa using (measureReal_chiSquaredMeasure_Ici_self_lt_half hd).le
  have _ : IsProbabilityMeasure (chiSquaredMeasure d) :=
    isProbabilityMeasure_chiSquaredMeasure hd.le
  set c : ℝ := d + 2 * √(d * x) + 2 * x
  have hc_gt : d < c := by
    have h1 : 0 ≤ 2 * √(d * x) := by positivity
    linarith
  have hc_pos : 0 < c := hd.trans hc_gt
  have hd2 : 0 < d / 2 := half_pos hd
  have hrate_P : (0 : ℝ) < 1 / 2 := one_half_pos
  have hrate_Q : (0 : ℝ) < d / (2 * c) := by positivity
  let P : Measure ℝ := gammaMeasure (d / 2) (1 / 2)
  let Q : Measure ℝ := gammaMeasure (d / 2) (d / (2 * c))
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_gammaMeasure hd2 hrate_P
  have _ : IsProbabilityMeasure Q := isProbabilityMeasure_gammaMeasure hd2 hrate_Q
  have hQ_eq : Q = P.map ((c / d) * ·) := by
    have hsc := gammaMeasure_map_const_mul (a := d / 2) (r := 1 / 2) (c := c / d) (by positivity)
    rw [show (1 / 2 : ℝ) / (c / d) = d / (2 * c) by field_simp] at hsc
    exact hsc.symm
  have hQ_tail : Q.real (Set.Ici c) = P.real (Set.Ici d) := by
    rw [hQ_eq, map_measureReal_apply (measurable_const_mul _) measurableSet_Ici]
    congr 1
    ext y
    simp only [Set.mem_preimage, Set.mem_Ici]
    rw [← div_le_iff₀' (div_pos hc_pos hd), div_div_eq_mul_div, mul_div_cancel_left₀ _ hc_pos.ne']
  have hQ_half : Q.real (Set.Ici c) ≤ 1 / 2 := by
    rw [hQ_tail]
    have hself := (measureReal_chiSquaredMeasure_Ici_self_lt_half hd).le
    rwa [chiSquaredMeasure_eq_gammaMeasure hd] at hself
  let K : ℝ := (c / d) ^ (d / 2) * Real.exp (-(c - d) / 2)
  have hK_nonneg : 0 ≤ K := by positivity
  have hpt : ∀ y ∈ Set.Ici c,
      gammaPDFReal (d / 2) (1 / 2) y ≤ K * gammaPDFReal (d / 2) (d / (2 * c)) y := by
    intro y hy
    have hyc : c ≤ y := hy
    have hy0 : 0 ≤ y := hc_pos.le.trans hyc
    rw [gammaPDFReal_of_nonneg hy0, gammaPDFReal_of_nonneg hy0]
    have hpow_eq : (1 / 2 : ℝ) ^ (d / 2) / (d / (2 * c)) ^ (d / 2) = (c / d) ^ (d / 2) := by
      rw [← Real.div_rpow hrate_P.le hrate_Q.le]
      congr 1
      field_simp
    have hexp_le : Real.exp (-(1 / 2 * y)) ≤
        Real.exp (-(c - d) / 2) * Real.exp (-(d / (2 * c) * y)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have hsub : -(1 / 2 * y) - (-(c - d) / 2 + -(d / (2 * c) * y)) =
          -((c - d) / (2 * c)) * (y - c) := by
        field_simp [hc_pos.ne']
        ring
      have hnonpos : -((c - d) / (2 * c)) * (y - c) ≤ 0 := by
        have h1 : 0 ≤ (c - d) / (2 * c) := div_nonneg (sub_nonneg.mpr hc_gt.le) (by positivity)
        nlinarith
      linarith
    have hΓ_pos : 0 < Real.Gamma (d / 2) := Real.Gamma_pos_of_pos hd2
    have hrate_Q_pow : (d / (2 * c)) ^ (d / 2) ≠ 0 := (Real.rpow_pos_of_pos hrate_Q (d / 2)).ne'
    have hmul : (1 / 2 : ℝ) ^ (d / 2) / Real.Gamma (d / 2) * y ^ (d / 2 - 1) *
          Real.exp (-(1 / 2 * y)) ≤
        (1 / 2 : ℝ) ^ (d / 2) / Real.Gamma (d / 2) * y ^ (d / 2 - 1) *
          (Real.exp (-(c - d) / 2) * Real.exp (-(d / (2 * c) * y))) :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    calc (1 / 2 : ℝ) ^ (d / 2) / Real.Gamma (d / 2) * y ^ (d / 2 - 1) * Real.exp (-(1 / 2 * y))
        ≤ (1 / 2 : ℝ) ^ (d / 2) / Real.Gamma (d / 2) * y ^ (d / 2 - 1) *
            (Real.exp (-(c - d) / 2) * Real.exp (-(d / (2 * c) * y))) := hmul
      _ = K * ((d / (2 * c)) ^ (d / 2) / Real.Gamma (d / 2) * y ^ (d / 2 - 1) *
            Real.exp (-(d / (2 * c) * y))) := by
          dsimp only [K]
          rw [← hpow_eq]
          field_simp [hΓ_pos.ne', hrate_Q_pow]
  have hreal_eq (r : ℝ) (hr : 0 < r) :
      (gammaMeasure (d / 2) r).real (Set.Ici c) = ∫ y in Set.Ici c, gammaPDFReal (d / 2) r y := by
    have _ : IsProbabilityMeasure (gammaMeasure (d / 2) r) :=
      isProbabilityMeasure_gammaMeasure hd2 hr
    have h1 : (gammaMeasure (d / 2) r).real (Set.Ici c) =
        ∫ y, Set.indicator (Set.Ici c) (fun _ ↦ (1 : ℝ)) y ∂(gammaMeasure (d / 2) r) := by
      simp [measureReal_def]
    rw [h1, integral_gammaMeasure_eq hd2 hr]
    have hcongr : (fun y : ℝ ↦ gammaPDFReal (d / 2) r y •
        (Set.Ici c).indicator (fun _ ↦ (1 : ℝ)) y) =
        Set.indicator (Set.Ici c) (gammaPDFReal (d / 2) r) := by
      ext y
      by_cases hy : y ∈ Set.Ici c <;> simp [hy]
    rw [hcongr, integral_indicator measurableSet_Ici]
  have hint_P : Integrable (gammaPDFReal (d / 2) (1 / 2)) volume := by
    have h := (integrable_gammaMeasure_iff hd2 hrate_P).1 (integrable_const (1 : ℝ))
    simpa [smul_eq_mul, mul_one] using h
  have hint_Q : Integrable (gammaPDFReal (d / 2) (d / (2 * c))) volume := by
    have h := (integrable_gammaMeasure_iff hd2 hrate_Q).1 (integrable_const (1 : ℝ))
    simpa [smul_eq_mul, mul_one] using h
  have hP_le_KQ : P.real (Set.Ici c) ≤ K * Q.real (Set.Ici c) := by
    rw [hreal_eq (1 / 2) hrate_P, hreal_eq (d / (2 * c)) hrate_Q, ← integral_const_mul]
    exact setIntegral_mono_on hint_P.integrableOn (hint_Q.const_mul K).integrableOn
      measurableSet_Ici hpt
  have hsqrt_div : √(d * x) / d = √(x / d) := by
    rw [Real.sqrt_mul hd.le, Real.sqrt_div hx_pos.le]
    have hsqd : √d ≠ 0 := (Real.sqrt_pos.2 hd).ne'
    have hd_eq : d = √d * √d := (Real.mul_self_sqrt hd.le).symm
    conv_lhs => rhs; rw [hd_eq]
    field_simp [hsqd]
  have hK_le : K ≤ Real.exp (-x) := by
    set z : ℝ := 2 * √(x / d)
    have hz_nn : 0 ≤ z := by positivity
    have hz_sq : z ^ 2 / 2 = 2 * (x / d) := by
      dsimp only [z]
      rw [mul_pow, Real.sq_sqrt (div_nonneg hx_pos.le hd.le)]
      ring
    have hcd_eq : c / d = 1 + z + z ^ 2 / 2 := by
      dsimp only [c, z]
      rw [hz_sq, add_div, add_div, div_self hd.ne']
      calc 1 + 2 * √(d * x) / d + 2 * x / d
          = 1 + 2 * (√(d * x) / d) + 2 * (x / d) := by ring
        _ = 1 + 2 * √(x / d) + 2 * (x / d) := by rw [hsqrt_div]
    have hcd_le_exp : c / d ≤ Real.exp z := hcd_eq.symm ▸ one_add_add_half_sq_le_exp hz_nn
    have hpow_le : (c / d) ^ (d / 2) ≤ Real.exp (√(d * x)) := by
      have hrpow := Real.rpow_le_rpow (div_pos hc_pos hd).le hcd_le_exp hd2.le
      rw [← Real.exp_mul] at hrpow
      have hdz : z * (d / 2) = √(d * x) := by
        dsimp only [z]
        rw [← hsqrt_div]
        field_simp [hd.ne']
      rwa [hdz] at hrpow
    have hcd_sub : -(c - d) / 2 = -√(d * x) - x := by
      dsimp only [c]; ring
    calc K = (c / d) ^ (d / 2) * Real.exp (-(c - d) / 2) := rfl
      _ ≤ Real.exp (√(d * x)) * Real.exp (-√(d * x) - x) := by
          rw [hcd_sub]
          exact mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
      _ = Real.exp (-x) := by
          rw [← Real.exp_add]
          congr 1; ring
  rw [chiSquaredMeasure_eq_gammaMeasure hd]
  calc P.real (Set.Ici c) ≤ K * Q.real (Set.Ici c) := hP_le_KQ
    _ ≤ K * (1 / 2) := mul_le_mul_of_nonneg_left hQ_half hK_nonneg
    _ = (1 / 2) * K := mul_comm _ _
    _ ≤ (1 / 2) * Real.exp (-x) := mul_le_mul_of_nonneg_left hK_le (by norm_num)

/-- Strict-inequality (`Set.Ioi`) version of the sharpened Laurent–Massart chi-squared upper
tail bound. -/
public theorem measureReal_chiSquaredMeasure_Ioi_laurentMassart {d x : ℝ} (hd : 0 < d)
    (hx : 0 ≤ x) :
    (chiSquaredMeasure d).real (Set.Ioi (d + 2 * √(d * x) + 2 * x)) ≤
      (1 / 2) * Real.exp (-x) := by
  have _ : IsProbabilityMeasure (chiSquaredMeasure d) :=
    isProbabilityMeasure_chiSquaredMeasure hd.le
  exact (measureReal_mono Set.Ioi_subset_Ici_self).trans
    (measureReal_chiSquaredMeasure_Ici_laurentMassart hd hx)

/-- Unsharpened `exp (-x)` Laurent–Massart upper tail bound valid for all `d ≥ 0` and `x ≥ 0`,
including the Dirac boundary `d = 0`. -/
public theorem measureReal_chiSquaredMeasure_Ici_le_exp_laurentMassart {d x : ℝ} (hd : 0 ≤ d)
    (hx : 0 ≤ x) :
    (chiSquaredMeasure d).real (Set.Ici (d + 2 * √(d * x) + 2 * x)) ≤ Real.exp (-x) := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simp only [zero_mul, Real.sqrt_zero, mul_zero, zero_add, chiSquaredMeasure_zero]
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp
    · have hnot : (0 : ℝ) ∉ Set.Ici (2 * x) := by
        simp only [Set.mem_Ici, not_le]
        linarith
      rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici,
        Set.indicator_of_notMem hnot]
      simp [(Real.exp_pos (-x)).le]
  · refine (measureReal_chiSquaredMeasure_Ici_laurentMassart hd_pos hx).trans ?_
    have hexp : 0 ≤ Real.exp (-x) := (Real.exp_pos (-x)).le
    linarith

end ChiSquaredLaurentMassart

/-! ### 2. Isotropic Gaussian vector and empirical-mean Euclidean-norm tails -/

section GaussianMeanConcentration

/-- On any finite-dimensional real inner product space `E`, the squared Euclidean norm `‖·‖ ^ 2`
under `stdGaussian E` has law `chiSquaredMeasure (Module.finrank ℝ E)`. -/
public theorem hasLaw_norm_sq_stdGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    HasLaw (fun z : E ↦ ‖z‖ ^ 2) (chiSquaredMeasure (Module.finrank ℝ E)) (stdGaussian E) := by
  let b := stdOrthonormalBasis ℝ E
  refine ⟨by fun_prop, ?_⟩
  let R : E → (Fin (Module.finrank ℝ E) → ℝ) := fun z i ↦ b.repr z i
  have hR : Measurable R := Measurable.of_eval fun i ↦ by
    change Measurable fun z : E ↦ (b.repr z) i
    exact (EuclideanSpace.proj i).continuous.measurable.comp b.repr.continuous.measurable
  have hcomp_R : R ∘ (fun x : Fin (Module.finrank ℝ E) → ℝ ↦ ∑ i, x i • b i) = id := by
    ext x i
    rw [Function.comp_apply, id_eq, show R (∑ j, x j • b j) i = b.repr (∑ j, x j • b j) i from rfl,
      b.repr_apply_apply, real_inner_comm, sum_inner]
    simp_rw [inner_smul_left, RCLike.conj_to_real]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [b.orthonormal.2 hji, mul_zero]) (fun h ↦ (h (Finset.mem_univ i)).elim),
      real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
  have hmap_R : (stdGaussian E).map R =
      Measure.pi fun _ : Fin (Module.finrank ℝ E) ↦ gaussianReal 0 1 := by
    have hmap := stdGaussian_eq_map_pi_orthonormalBasis b
    rw [hmap, Measure.map_map hR (by fun_prop), hcomp_R, Measure.map_id]
  have hind : iIndepFun (fun i (z : E) ↦ b.repr z i) (stdGaussian E) := by
    have hpi : iIndepFun (fun i (c : Fin (Module.finrank ℝ E) → ℝ) ↦ c i)
        (Measure.pi fun _ : Fin (Module.finrank ℝ E) ↦ gaussianReal 0 1) :=
      iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s f hf
    have hpre_eq : (⋂ i ∈ s, (fun z : E ↦ b.repr z i) ⁻¹' f i) =
        R ⁻¹' (⋂ i ∈ s, (fun c : Fin (Module.finrank ℝ E) → ℝ ↦ c i) ⁻¹' f i) := by
      ext z; simp [R]
    have hpre_meas : MeasurableSet
        (⋂ i ∈ s, (fun c : Fin (Module.finrank ℝ E) → ℝ ↦ c i) ⁻¹' f i) :=
      Finset.measurableSet_biInter s fun i hi ↦ (hf i hi).preimage (measurable_pi_apply i)
    rw [hpre_eq, ← Measure.map_apply hR hpre_meas, hmap_R,
      hpi.measure_inter_preimage_eq_mul s hf]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_pre : (fun z : E ↦ b.repr z i) ⁻¹' f i =
        R ⁻¹' ((fun c : Fin (Module.finrank ℝ E) → ℝ ↦ c i) ⁻¹' f i) := by
      ext z; simp [R]
    rw [hi_pre, ← Measure.map_apply hR ((hf i hi).preimage (measurable_pi_apply i)), hmap_R]
  have hlaw_coord (i : Fin (Module.finrank ℝ E)) :
      HasLaw (fun z : E ↦ b.repr z i) (gaussianReal 0 1) (stdGaussian E) := by
    refine ⟨by fun_prop, ?_⟩
    have hcomp_i : (fun z : E ↦ b.repr z i) =
        (fun c : Fin (Module.finrank ℝ E) → ℝ ↦ c i) ∘ R := rfl
    rw [hcomp_i, ← Measure.map_map (measurable_pi_apply i) hR, hmap_R,
      (measurePreserving_eval (fun _ ↦ gaussianReal (0 : ℝ) 1) i).map_eq]
  have hsq := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hind hlaw_coord
  have hnorm_eq : (fun z : E ↦ ∑ i : Fin (Module.finrank ℝ E), (b.repr z i) ^ 2) =
      fun z : E ↦ ‖z‖ ^ 2 := by
    ext z
    rw [← b.repr.norm_map z, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm_eq] at hsq
  simpa using hsq.map_eq

/-- **Sharpened Laurent–Massart Euclidean-norm tail for a standard Gaussian vector**: on any
nontrivial finite-dimensional real inner product space `E`, if `HasLaw g (stdGaussian E) P` and
`x ≥ 0`, then `P.real {ω | √(d + 2 * √(d * x) + 2 * x) ≤ ‖g ω‖} ≤ (1 / 2) * exp (-x)` where
`d = Module.finrank ℝ E`. -/
public theorem HasLaw.measureReal_norm_ge_laurentMassart {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {g : Ω → E}
    (hg : HasLaw g (stdGaussian E) P) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | √((Module.finrank ℝ E : ℝ) + 2 * √((Module.finrank ℝ E : ℝ) * x) + 2 * x) ≤
        ‖g ω‖} ≤ (1 / 2) * Real.exp (-x) := by
  let d : ℝ := Module.finrank ℝ E
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  let r : ℝ := d + 2 * √(d * x) + 2 * x
  have hr : 0 ≤ r := by positivity
  have hlaw_sq : HasLaw (fun ω ↦ ‖g ω‖ ^ 2) (chiSquaredMeasure d) P :=
    (hasLaw_norm_sq_stdGaussian E).comp hg
  have hset : {ω | √r ≤ ‖g ω‖} = {ω | r ≤ ‖g ω‖ ^ 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg r) h 2
      rwa [Real.sq_sqrt hr] at hsq
    · intro h
      exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (norm_nonneg (g ω)))
  rw [show {ω | √(d + 2 * √(d * x) + 2 * x) ≤ ‖g ω‖} = {ω | r ≤ ‖g ω‖ ^ 2} from hset,
    hlaw_sq.measureReal_eq (p := fun y : ℝ ↦ r ≤ y) measurableSet_Ici]
  exact measureReal_chiSquaredMeasure_Ici_laurentMassart hd hx

private lemma hasLaw_mean_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} (hn : 0 < n) {Z : Fin n → Ω → E}
    (hind : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (stdGaussian E) P) :
    HasLaw (fun ω ↦ (√(n : ℝ))⁻¹ • ∑ i : Fin n, Z i ω) (stdGaussian E) P := by
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let c : ℝ := (√(n : ℝ))⁻¹
  have haemeas : AEMeasurable (fun ω ↦ c • ∑ i : Fin n, Z i ω) P :=
    (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ (hZ i).aemeasurable).const_smul c
  refine ⟨haemeas, ?_⟩
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply, charFun_stdGaussian]
  have hmap_int :
      ∫ x : E, Complex.exp (Complex.ofReal ⟪x, t⟫_ℝ * Complex.I)
          ∂(P.map fun ω ↦ c • (∑ i : Fin n, Z i ω)) =
        ∫ ω, Complex.exp (Complex.ofReal ⟪c • (∑ i : Fin n, Z i ω), t⟫_ℝ * Complex.I) ∂P :=
    integral_map haemeas (by fun_prop)
  have hpt (ω : Ω) :
      Complex.exp (Complex.ofReal ⟪c • (∑ i : Fin n, Z i ω), t⟫_ℝ * Complex.I) =
        ∏ i : Fin n, Complex.exp (Complex.ofReal ⟪Z i ω, c • t⟫_ℝ * Complex.I) := by
    rw [inner_smul_left, RCLike.conj_to_real, sum_inner, ← Complex.exp_sum]
    congr 1
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [inner_smul_right, Complex.ofReal_mul]
  have hind_exp :
      iIndepFun (fun i ω ↦ Complex.exp (Complex.ofReal ⟪Z i ω, c • t⟫_ℝ * Complex.I)) P :=
    hind.comp (fun _ x ↦ Complex.exp (Complex.ofReal ⟪x, c • t⟫_ℝ * Complex.I))
      (fun _ ↦ by fun_prop)
  have hfac (i : Fin n) :
      ∫ ω, Complex.exp (Complex.ofReal ⟪Z i ω, c • t⟫_ℝ * Complex.I) ∂P =
        Complex.exp (-((‖c • t‖ ^ 2 / 2 : ℝ) : ℂ)) := by
    change ∫ ω, ((fun x : E ↦ Complex.exp (Complex.ofReal ⟪x, c • t⟫_ℝ * Complex.I)) ∘ Z i) ω
        ∂P = _
    rw [(hZ i).integral_comp (by fun_prop)]
    simpa [charFun_apply, neg_div] using charFun_stdGaussian (c • t)
  change ∫ x : E, Complex.exp (Complex.ofReal ⟪x, t⟫_ℝ * Complex.I)
      ∂(P.map fun ω ↦ c • (∑ i : Fin n, Z i ω)) = _
  rw [hmap_int]
  simp_rw [hpt]
  rw [hind_exp.integral_fun_prod_eq_prod_integral fun i ↦
    (by fun_prop : Continuous fun x : E ↦
      Complex.exp (Complex.ofReal ⟪x, c • t⟫_ℝ * Complex.I)).comp_aestronglyMeasurable
        (hZ i).aemeasurable.aestronglyMeasurable]
  simp_rw [hfac, ← Complex.exp_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  congr 1
  have hc_sq : c ^ 2 = (n : ℝ)⁻¹ := by
    dsimp only [c]; rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hnorm_sq : ‖c • t‖ ^ 2 = (n : ℝ)⁻¹ * ‖t‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hc_sq]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [show ((‖c • t‖ ^ 2 / 2 : ℝ) : ℂ) = (((n : ℝ)⁻¹ * ‖t‖ ^ 2 / 2 : ℝ) : ℂ) by rw [hnorm_sq]]
  push_cast
  field_simp [hn_ne]

/-- **Sharpened Laurent–Massart empirical-mean concentration for isotropic Gaussian samples**:
if `d ≥ 1`, `n ≥ 1`, `σ > 0`, `0 < δ ≤ 1`, and `X : Fin n → Ω → EuclideanSpace ℝ (Fin d)` are
mutually independent with each `X i` distributed as `(stdGaussian _).map (fun z ↦ μ + σ • z)`, then
`P.real {ω | σ * (√(d + 2 * √(d * log (1 / δ)) + 2 * log (1 / δ)) / √n) ≤
  ‖((n : ℝ)⁻¹ • ∑ i, X i ω) - μ‖} ≤ δ / 2`. -/
public theorem iIndepFun.measureReal_norm_mean_sub_ge_le_half_mul
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d n : ℕ} (hd : 0 < d) (hn : 0 < n) {μ : EuclideanSpace ℝ (Fin d)}
    {σ δ : ℝ} (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ μ + σ • z)) P) :
    P.real {ω | σ * (√((d : ℝ) + 2 * √((d : ℝ) * Real.log (1 / δ)) +
        2 * Real.log (1 / δ)) / √(n : ℝ)) ≤ ‖((n : ℝ)⁻¹ • ∑ i, X i ω) - μ‖} ≤ δ / 2 := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  let Z : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun i ω ↦ σ⁻¹ • (X i ω - μ)
  have hindZ : iIndepFun Z P :=
    hind.comp (fun _ v ↦ σ⁻¹ • (v - μ)) (fun _ ↦ by fun_prop)
  have hZ (i : Fin n) : HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin d))) P := by
    let g_map : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun v ↦ σ⁻¹ • (v - μ)
    have hcomp : HasLaw (g_map ∘ X i)
        (((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ μ + σ • z)).map g_map) P :=
      HasLaw.comp (Y := g_map) ⟨(by fun_prop : Measurable g_map).aemeasurable, rfl⟩ (hX i)
    rwa [Measure.map_map (by fun_prop : Measurable g_map) (by fun_prop),
      show g_map ∘ (fun z : EuclideanSpace ℝ (Fin d) ↦ μ + σ • z) = id by
        ext z; simp [g_map, smul_smul, inv_mul_cancel₀ hσ.ne'],
      Measure.map_id] at hcomp
  let g : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (√(n : ℝ))⁻¹ • ∑ i : Fin n, Z i ω
  have hg : HasLaw g (stdGaussian (EuclideanSpace ℝ (Fin d))) P :=
    hasLaw_mean_stdGaussian hn hindZ hZ
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have htail := hg.measureReal_norm_ge_laurentMassart hlog_nn
  rw [finrank_euclideanSpace_fin] at htail
  have hexp_log : (1 / 2 : ℝ) * Real.exp (-Real.log (1 / δ)) = δ / 2 := by
    rw [one_div δ, Real.log_inv, neg_neg, Real.exp_log hδ0]; ring
  rw [hexp_log] at htail
  refine (le_of_eq ?_).trans htail
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  have hsum_eq : g ω = (√(n : ℝ) / σ) • (((n : ℝ)⁻¹ • ∑ i, X i ω) - μ) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
    have hsq : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
      calc √(n : ℝ) * (n : ℝ)⁻¹
          = √(n : ℝ) * (√(n : ℝ) * √(n : ℝ))⁻¹ := by rw [Real.mul_self_sqrt hn_pos.le]
        _ = (√(n : ℝ))⁻¹ := by
            rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hsqn_pos.ne', one_mul]
    have hcoef1 : (√(n : ℝ))⁻¹ * σ⁻¹ = (√(n : ℝ) / σ) * (n : ℝ)⁻¹ := by
      rw [div_eq_mul_inv, mul_right_comm, hsq]
    have hcoef2 : ((√(n : ℝ))⁻¹ * σ⁻¹) * (n : ℝ) = √(n : ℝ) / σ := by
      calc ((√(n : ℝ))⁻¹ * σ⁻¹) * (n : ℝ)
          = (√(n : ℝ))⁻¹ * (√(n : ℝ) * √(n : ℝ)) * σ⁻¹ := by
            rw [Real.mul_self_sqrt hn_pos.le]; ring
        _ = √(n : ℝ) / σ := by
            rw [← mul_assoc, inv_mul_cancel₀ hsqn_pos.ne', one_mul, div_eq_mul_inv]
    dsimp only [g, Z]
    calc (√(n : ℝ))⁻¹ • ∑ i : Fin n, σ⁻¹ • (X i ω - μ)
        = (√(n : ℝ))⁻¹ • (σ⁻¹ • ∑ i : Fin n, (X i ω - μ)) := by rw [← Finset.smul_sum]
      _ = ((√(n : ℝ))⁻¹ * σ⁻¹) • (∑ i : Fin n, X i ω - (n : ℝ) • μ) := by
          rw [smul_smul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, Nat.cast_smul_eq_nsmul]
      _ = ((√(n : ℝ))⁻¹ * σ⁻¹) • ∑ i : Fin n, X i ω -
            (((√(n : ℝ))⁻¹ * σ⁻¹) * (n : ℝ)) • μ := by
          rw [smul_sub, smul_smul]
      _ = (√(n : ℝ) / σ) • ((n : ℝ)⁻¹ • ∑ i, X i ω) - (√(n : ℝ) / σ) • μ := by
          rw [hcoef2, hcoef1, smul_smul]
      _ = (√(n : ℝ) / σ) • (((n : ℝ)⁻¹ • ∑ i, X i ω) - μ) := (smul_sub _ _ _).symm
  have hnorm_g : ‖g ω‖ = (√(n : ℝ) / σ) * ‖((n : ℝ)⁻¹ • ∑ i, X i ω) - μ‖ := by
    rw [hsum_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.mpr hn)
  rw [hnorm_g, ← div_le_iff₀' (div_pos hsqn_pos hσ)]
  have hrew : √((d : ℝ) + 2 * √((d : ℝ) * Real.log (1 / δ)) + 2 * Real.log (1 / δ)) /
      (√(n : ℝ) / σ) =
      σ * (√((d : ℝ) + 2 * √((d : ℝ) * Real.log (1 / δ)) + 2 * Real.log (1 / δ)) / √(n : ℝ)) := by
    field_simp [hsqn_pos.ne', hσ.ne']
  rw [hrew]

/-- Strict-inequality (`>`) version of the sharpened Laurent–Massart empirical-mean concentration
inequality. -/
public theorem iIndepFun.measureReal_norm_mean_sub_gt_le_half_mul
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d n : ℕ} (hd : 0 < d) (hn : 0 < n) {μ : EuclideanSpace ℝ (Fin d)}
    {σ δ : ℝ} (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ μ + σ • z)) P) :
    P.real {ω | σ * (√((d : ℝ) + 2 * √((d : ℝ) * Real.log (1 / δ)) +
        2 * Real.log (1 / δ)) / √(n : ℝ)) < ‖((n : ℝ)⁻¹ • ∑ i, X i ω) - μ‖} ≤ δ / 2 := by
  have _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  refine (measureReal_mono ?_).trans
    (hind.measureReal_norm_mean_sub_ge_le_half_mul hd hn hσ hδ0 hδ1 hX)
  intro ω hω
  exact le_of_lt (Set.mem_ofPred_eq.mp hω)

/-- Unhalved `≤ δ` form of the empirical-mean Laurent–Massart concentration inequality. -/
public theorem iIndepFun.measureReal_norm_mean_sub_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d n : ℕ} (hd : 0 < d) (hn : 0 < n) {μ : EuclideanSpace ℝ (Fin d)}
    {σ δ : ℝ} (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ μ + σ • z)) P) :
    P.real {ω | σ * (√((d : ℝ) + 2 * √((d : ℝ) * Real.log (1 / δ)) +
        2 * Real.log (1 / δ)) / √(n : ℝ)) ≤ ‖((n : ℝ)⁻¹ • ∑ i, X i ω) - μ‖} ≤ δ :=
  (hind.measureReal_norm_mean_sub_ge_le_half_mul hd hn hσ hδ0 hδ1 hX).trans (by linarith)

end GaussianMeanConcentration

/-! ### 3. Sharpness boundary cases -/

section Sharpness

/-- Strict sub-half tail at `d = 1`: `(chiSquaredMeasure 1).real (Set.Ici 1) < 1 / 2`. -/
public theorem chiSquaredMeasure_one_Ici_one_lt_half :
    (chiSquaredMeasure 1).real (Set.Ici 1) < 1 / 2 :=
  measureReal_chiSquaredMeasure_Ici_self_lt_half zero_lt_one

/-- Degenerate `d = 0` boundary case: at `d = 0, x = 0`,
`(chiSquaredMeasure 0).real (Set.Ici 0) = 1 > 1 / 2`, showing `0 < d` is necessary for the
factor-`1 / 2` bound at `x = 0`. -/
public theorem chiSquaredMeasure_zero_Ici_zero_eq_one :
    (chiSquaredMeasure 0).real (Set.Ici 0) = 1 := by
  simp [measureReal_def]

end Sharpness

end ProbabilityTheory

end
