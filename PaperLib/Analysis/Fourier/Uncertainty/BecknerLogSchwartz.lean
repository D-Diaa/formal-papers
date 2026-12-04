/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

import PaperLib.Analysis.Fourier.Uncertainty.BecknerLogGeneral
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Schwartz-Space Beckner Logarithmic Uncertainty in General Dimension

Specializes `MeasureTheory.beckner_logarithmic_uncertainty_L2_digamma` and
`MeasureTheory.beckner_logarithmic_uncertainty_bochnerPlancherel_digamma` from
`PaperLib.Analysis.Fourier.Uncertainty.BecknerLogGeneral` to complex-valued Schwartz functions
`f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)` for `d ≥ 1`. We prove that the logarithmic-moment integrands
`(log ‖·‖) ^ 2 * ‖f ·‖ ^ 2` and `log ‖·‖ * ‖f ·‖ ^ 2` are integrable and deduce Beckner's sharp
$d$-dimensional logarithmic uncertainty inequality for both Mathlib's unitary Fourier transform `𝓕`
and the angular-frequency Bochner–Fourier transform `MeasureTheory.bochnerFourier`.

All results are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.SchwartzMap.integrable_log_sq_mul_norm_sq`,
  `PaperLib.SchwartzMap.integrable_log_norm_mul_norm_sq`: integrability of
  `(log ‖·‖) ^ 2 * ‖f ·‖ ^ 2` and `log ‖·‖ * ‖f ·‖ ^ 2` for `f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)`
  with `d ≥ 1`.
* `PaperLib.SchwartzMap.beckner_logarithmic_uncertainty_digamma`,
  `PaperLib.SchwartzMap.beckner_logarithmic_uncertainty`: Beckner's sharp $d$-dimensional
  logarithmic uncertainty principle on Schwartz space for Mathlib's unitary Fourier transform `𝓕`
  (in digamma and `deriv Real.Gamma / Real.Gamma` forms).
* `PaperLib.SchwartzMap.beckner_logarithmic_uncertainty_bochnerFourier`: Beckner's sharp
  $d$-dimensional logarithmic uncertainty principle on Schwartz space for
  `MeasureTheory.bochnerFourier`.

## References

* W. Beckner, *Pitt's inequality and the uncertainty principle* (1995), Proc. Amer. Math. Soc.
  123(6), 1897–1905.
* [L. Hörmander, *The Analysis of Linear Partial Differential Operators. I: Distribution Theory and
  Fourier Analysis*][hormander2003] (2003), Classics in Mathematics, Springer, Berlin, Chapter VII,
  doi:10.1007/978-3-642-61497-2, ISBN 978-3-642-61497-2.

## Tags

Beckner inequality, logarithmic uncertainty principle, Schwartz space, Fourier transform,
Bochner–Plancherel
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology Metric
open scoped Real ENNReal FourierTransform SchwartzMap RealInnerProductSpace

namespace PaperLib.SchwartzMap

section GeneralSchwartzBeckner

private lemma integrableOn_rpow_mul_log_sq_Ioo (d : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ (d - 1) * Real.log r ^ 2) (Ioo 0 1) volume := by
  have hm : Measurable (fun r : ℝ ↦ r ^ (d - 1) * Real.log r ^ 2) :=
    (measurable_id.pow_const _).mul (Real.measurable_log.pow_const 2)
  have h_bound : IntegrableOn (fun r : ℝ ↦ 16 * r ^ (-(1 / 2 : ℝ))) (Ioo 0 1) volume := by
    have hint : IntervalIntegrable (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ))) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint).const_mul 16
  refine h_bound.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r ⟨hr0, hr1⟩
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr0.le _) (sq_nonneg _))]
  have hr_pow_le : r ^ (d - 1) ≤ 1 := pow_le_one₀ hr0.le hr1.le
  have hlog_bd : |Real.log r| ≤ 4 * r ^ (-(1 / 4 : ℝ)) := by
    rw [abs_of_nonpos (Real.log_nonpos hr0.le hr1.le), ← Real.log_inv]
    have h4 : Real.log r⁻¹ = 4 * Real.log (r ^ (-(1 / 4 : ℝ))) := by
      rw [Real.log_rpow hr0, Real.log_inv]; ring
    have hpos : 0 < r ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hr0 _
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hsq_bd : Real.log r ^ 2 ≤ 16 * r ^ (-(1 / 2 : ℝ)) := by
    rw [← sq_abs (Real.log r)]
    calc |Real.log r| ^ 2
        ≤ (4 * r ^ (-(1 / 4 : ℝ))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlog_bd 2
      _ = 16 * (r ^ (-(1 / 4 : ℝ))) ^ 2 := by ring
      _ = 16 * r ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr0.le]; norm_num
  calc r ^ (d - 1) * Real.log r ^ 2
      ≤ 1 * (16 * r ^ (-(1 / 2 : ℝ))) := mul_le_mul hr_pow_le hsq_bd (sq_nonneg _) zero_le_one
    _ = 16 * r ^ (-(1 / 2 : ℝ)) := one_mul _

private lemma nontrivial_euclideanSpace_of_one_le {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0,
    fun h ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, by omega⟩) h⟩⟩

/-- For any `d ≥ 1` and any Schwartz function `f ∈ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)`,
`x ↦ (log ‖x‖) ^ 2 * ‖f x‖ ^ 2` is integrable. -/
theorem integrable_log_sq_mul_norm_sq {d : ℕ} (hd : 1 ≤ d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.log ‖x‖ ^ 2 * ‖f x‖ ^ 2) volume := by
  let E := EuclideanSpace ℝ (Fin d)
  have hf_meas : AEStronglyMeasurable (fun x : E ↦ Real.log ‖x‖ ^ 2 * ‖f x‖ ^ 2) volume :=
    ((Real.measurable_log.comp continuous_norm.measurable).pow_const 2).aestronglyMeasurable.mul
      (f.continuous.norm.pow 2).aestronglyMeasurable
  -- Step 1: Integrability on the unit ball via radial comparison with `(d - 1)`-weighted `log²`.
  have h1 : IntegrableOn (fun x : E ↦ Real.log ‖x‖ ^ 2 * ‖f x‖ ^ 2) (ball (0 : E) 1) volume := by
    let M : ℝ := _root_.SchwartzMap.seminorm ℝ 0 0 f
    have hM : ∀ x : E, ‖f x‖ ≤ M := fun x ↦ f.norm_le_seminorm ℝ x
    have h_rad : IntegrableOn (fun x : E ↦ M ^ 2 * Real.log ‖x‖ ^ 2) (ball (0 : E) 1) volume := by
      have : Nontrivial E := nontrivial_euclideanSpace_of_one_le hd
      have h_eq : (fun x : E ↦ M ^ 2 * Real.log ‖x‖ ^ 2) =
          fun x : E ↦ (fun r : ℝ ↦ M ^ 2 * Real.log r ^ 2) ‖x - (0 : E)‖ := by
        ext x; simp
      rw [h_eq, TauCeti.integrableOn_fun_norm_sub_addHaar (μ := (volume : Measure E))
        (f := fun r : ℝ ↦ M ^ 2 * Real.log r ^ 2) (c := (0 : E)) (r := 1)]
      have h_cm : IntegrableOn (fun r : ℝ ↦ M ^ 2 * (r ^ (d - 1) * Real.log r ^ 2)) (Ioo 0 1)
          volume := (integrableOn_rpow_mul_log_sq_Ioo d).const_mul (M ^ 2)
      refine h_cm.congr_fun (fun r _ ↦ ?_) measurableSet_Ioo
      have hfin : Module.finrank ℝ E = d := by simp [E]
      rw [hfin, smul_eq_mul]; ring
    refine h_rad.mono' hf_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    calc Real.log ‖x‖ ^ 2 * ‖f x‖ ^ 2
        ≤ Real.log ‖x‖ ^ 2 * M ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hM x) 2) (sq_nonneg _)
      _ = M ^ 2 * Real.log ‖x‖ ^ 2 := by ring
  -- Step 2: Integrability outside the unit ball using `(log ‖x‖)² ≤ ‖x‖²` and Schwartz decay.
  have h2 :
      IntegrableOn (fun x : E ↦ Real.log ‖x‖ ^ 2 * ‖f x‖ ^ 2) (ball (0 : E) 1)ᶜ volume := by
    have h_norm2 := _root_.SchwartzMap.integrable_norm_pow_mul_norm_sq f (μ := volume) 2
    refine (h_norm2.integrableOn (s := (ball (0 : E) 1)ᶜ)).mono' hf_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    have hx1 : 1 ≤ ‖x‖ := by simpa [mem_ball, dist_zero_right] using hx
    have hlog_le : Real.log ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have hnn := Real.log_nonneg hx1
      have hle : Real.log ‖x‖ ≤ ‖x‖ :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      exact pow_le_pow_left₀ hnn hle 2
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right hlog_le (sq_nonneg _)
  -- Step 3: Combine the ball and complement pieces.
  rw [← integrableOn_univ, ← union_compl_self (ball (0 : E) 1)]
  exact h1.union h2

/-- For any `d ≥ 1` and any Schwartz function `f ∈ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)`,
`x ↦ log ‖x‖ * ‖f x‖ ^ 2` is integrable. -/
theorem integrable_log_norm_mul_norm_sq {d : ℕ} (hd : 1 ≤ d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.log ‖x‖ * ‖f x‖ ^ 2) volume := by
  refine ((f.memLp 2 volume).integrable_norm_pow two_ne_zero |>.add
    (integrable_log_sq_mul_norm_sq hd f)).mono'
    ((Real.measurable_log.comp continuous_norm.measurable).aestronglyMeasurable.mul
      (f.continuous.norm.pow 2).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
  change |Real.log ‖x‖| * ‖f x‖ ^ 2 ≤ ‖f x‖ ^ 2 + Real.log ‖x‖ ^ 2 * ‖f x‖ ^ 2
  nlinarith [sq_nonneg (|Real.log ‖x‖| - 1), sq_abs (Real.log ‖x‖), sq_nonneg ‖f x‖]

private lemma schwartz_toLp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.HasTemperateGrowth]
    (f : 𝓢(E, ℂ)) :
    (f.toLp 2 μ : Lp ℂ 2 μ) = (f.memLp 2 μ).toLp f :=
  Lp.ext_iff.mpr ((f.coeFn_toLp 2 μ).trans (f.memLp 2 μ).coeFn_toLp.symm)

private lemma integrable_log_sq_mul_norm_sq_toLp {d : ℕ} (hd : 1 ≤ d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.log ‖x‖ ^ 2 *
        ‖(f.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) x‖ ^ 2) volume :=
  (integrable_log_sq_mul_norm_sq hd f).congr
    ((f.coeFn_toLp 2 volume).symm.mono fun x hx ↦ by dsimp only; rw [hx])

private lemma integral_norm_sq_congr_ae {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {g₁ g₂ : E → ℂ} (h : g₁ =ᵐ[μ] g₂) :
    (∫ x : E, ‖g₁ x‖ ^ 2 ∂μ) = ∫ x : E, ‖g₂ x‖ ^ 2 ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

private lemma integral_log_mul_norm_sq_congr_ae {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} {g₁ g₂ : E → ℂ} (h : g₁ =ᵐ[μ] g₂) :
    (∫ x : E, Real.log ‖x‖ * ‖g₁ x‖ ^ 2 ∂μ) = ∫ x : E, Real.log ‖x‖ * ‖g₂ x‖ ^ 2 ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

private lemma fourier_toLp_ae_eq {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    (⇑(𝓕 (f.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
      EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] ⇑(𝓕 f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) := by
  have h1 := (f.integrable (μ := volume)).coeFn_fourier_toLp (f.memLp 2 volume)
  rw [schwartz_toLp_eq volume f]
  exact h1.trans (ae_of_all _ fun ξ ↦ (congrFun (_root_.SchwartzMap.fourier_coe f) ξ).symm)

private lemma bochnerPlancherel_toLp_ae_eq {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    (⇑(Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) ℂ
      (f.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
      EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      MeasureTheory.bochnerFourier (f : EuclideanSpace ℝ (Fin d) → ℂ) := by
  rw [schwartz_toLp_eq volume f]
  exact (f.integrable (μ := volume)).coeFn_bochnerPlancherelEquiv_toLp (f.memLp 2 volume)

private lemma re_digamma_natCast_div_four {d : ℕ} (hd : 1 ≤ d) :
    (Complex.digamma ((d : ℂ) / 4)).re =
      deriv Real.Gamma ((d : ℝ) / 4) / Real.Gamma ((d : ℝ) / 4) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) / 4 := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    positivity
  have hcast : (((d : ℝ) / 4 : ℝ) : ℂ) = (d : ℂ) / 4 := by push_cast; ring
  rw [Real.deriv_Gamma_div_Gamma_eq_re_digamma hd_pos, hcast]

/-- **Beckner's (1995) sharp $d$-dimensional logarithmic uncertainty principle** on Schwartz space
(digamma form, Mathlib `𝓕` normalization): for every `d ≥ 1` and every
`f ∈ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)`,
`((Complex.digamma (d / 4)).re - log π) * ∫ ‖f‖² ≤ ∫ log ‖x‖ ‖f x‖² + ∫ log ‖ξ‖ ‖𝓕 f ξ‖²`. -/
theorem beckner_logarithmic_uncertainty_digamma {d : ℕ} (hd : 1 ≤ d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ((Complex.digamma ((d : ℂ) / 4)).re - Real.log π) *
        (∫ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ^ 2) ≤
      (∫ x : EuclideanSpace ℝ (Fin d), Real.log ‖x‖ * ‖f x‖ ^ 2) +
        (∫ ξ : EuclideanSpace ℝ (Fin d), Real.log ‖ξ‖ * ‖𝓕 f ξ‖ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let fLp : Lp ℂ 2 (volume : Measure E) := f.toLp 2
  have hFf_ae := fourier_toLp_ae_eq f
  have hFf_log2 : Integrable (fun ξ : E ↦
      Real.log ‖ξ‖ ^ 2 * ‖(𝓕 fLp : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) volume :=
    (integrable_log_sq_mul_norm_sq hd (𝓕 f)).congr
      (hFf_ae.symm.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  have hL2 := MeasureTheory.beckner_logarithmic_uncertainty_L2_digamma hd fLp
    (integrable_log_sq_mul_norm_sq_toLp hd f) hFf_log2
  rw [integral_norm_sq_congr_ae (f.coeFn_toLp 2 volume),
    integral_log_mul_norm_sq_congr_ae (f.coeFn_toLp 2 volume),
    integral_log_mul_norm_sq_congr_ae hFf_ae] at hL2
  exact hL2

/-- **Beckner's (1995) sharp $d$-dimensional logarithmic uncertainty principle** on Schwartz space
(real `Gamma` derivative form, Mathlib `𝓕` normalization): for every `d ≥ 1` and
`f ∈ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)`,
`(deriv Real.Gamma (d / 4) / Real.Gamma (d / 4) - log π) * ∫ ‖f‖² ≤
  ∫ log ‖x‖ ‖f x‖² + ∫ log ‖ξ‖ ‖𝓕 f ξ‖²`. -/
theorem beckner_logarithmic_uncertainty {d : ℕ} (hd : 1 ≤ d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    (deriv Real.Gamma ((d : ℝ) / 4) / Real.Gamma ((d : ℝ) / 4) - Real.log π) *
        (∫ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ^ 2) ≤
      (∫ x : EuclideanSpace ℝ (Fin d), Real.log ‖x‖ * ‖f x‖ ^ 2) +
        (∫ ξ : EuclideanSpace ℝ (Fin d), Real.log ‖ξ‖ * ‖𝓕 f ξ‖ ^ 2) := by
  rw [← re_digamma_natCast_div_four hd]
  exact beckner_logarithmic_uncertainty_digamma hd f

private lemma integrable_log_sq_mul_norm_sq_bochnerFourier {d : ℕ} (hd : 1 ≤ d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      Real.log ‖ξ‖ ^ 2 *
        ‖MeasureTheory.bochnerFourier (f : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ ^ 2) volume := by
  let E := EuclideanSpace ℝ (Fin d)
  have hB_pt : MeasureTheory.bochnerFourier (f : E → ℂ) =
      fun ξ : E ↦ ((2 * π) ^ (-(d : ℝ) / 2) : ℝ) • (𝓕 f : 𝓢(E, ℂ)) ((2 * π)⁻¹ • ξ) := by
    ext ξ
    have hfin : Module.finrank ℝ E = d := by simp [E]
    rw [MeasureTheory.bochnerFourier_eq_smul_fourier, hfin]
    congr 1
  have h_comp : Integrable (fun ξ : E ↦
      Real.log ‖(2 * π)⁻¹ • ξ‖ ^ 2 * ‖(𝓕 f : 𝓢(E, ℂ)) ((2 * π)⁻¹ • ξ)‖ ^ 2) volume :=
    (integrable_log_sq_mul_norm_sq hd (𝓕 f)).comp_smul (show (2 * π)⁻¹ ≠ 0 by positivity)
  have h_L2 : Integrable (fun ξ : E ↦ ‖(𝓕 f : 𝓢(E, ℂ)) ((2 * π)⁻¹ • ξ)‖ ^ 2) volume :=
    ((𝓕 f).memLp 2 volume |>.integrable_norm_pow two_ne_zero).comp_smul
      (show (2 * π)⁻¹ ≠ 0 by positivity)
  have hm : AEStronglyMeasurable (fun ξ : E ↦
      Real.log ‖ξ‖ ^ 2 * ‖MeasureTheory.bochnerFourier (f : E → ℂ) ξ‖ ^ 2) volume := by
    rw [hB_pt]
    have hm1 : Measurable fun ξ : E ↦ Real.log ‖ξ‖ ^ 2 :=
      (Real.measurable_log.comp continuous_norm.measurable).pow_const 2
    have hm2 : Continuous fun ξ : E ↦
        ‖((2 * π) ^ (-(d : ℝ) / 2) : ℝ) • (𝓕 f : 𝓢(E, ℂ)) ((2 * π)⁻¹ • ξ)‖ ^ 2 :=
      (((𝓕 f).continuous.comp (continuous_id'.const_smul (2 * π)⁻¹)).const_smul
        ((2 * π) ^ (-(d : ℝ) / 2) : ℝ)).norm.pow 2
    exact hm1.aestronglyMeasurable.mul hm2.aestronglyMeasurable
  refine (((h_comp.const_mul 2).add (h_L2.const_mul (2 * Real.log (2 * π) ^ 2))).const_mul
    (((2 * π) ^ (-(d : ℝ) / 2)) ^ 2)).mono' hm ?_
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), hB_pt, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg Real.two_pi_pos.le _), mul_pow]
  have h_log_bd : Real.log ‖ξ‖ ^ 2 ≤
      2 * Real.log ‖(2 * π)⁻¹ • ξ‖ ^ 2 + 2 * Real.log (2 * π) ^ 2 := by
    rcases eq_or_ne ξ 0 with rfl | hξ0
    · simp only [norm_zero, Real.log_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_inv_rev, smul_zero, mul_zero, zero_add]
      positivity
    · have hnpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
      have h_eq : Real.log ‖(2 * π)⁻¹ • ξ‖ = Real.log ‖ξ‖ - Real.log (2 * π) := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le),
          Real.log_mul (inv_ne_zero Real.two_pi_pos.ne') hnpos.ne', Real.log_inv]
        ring
      have h_sum : Real.log ‖ξ‖ = Real.log ‖(2 * π)⁻¹ • ξ‖ + Real.log (2 * π) := by linarith
      rw [h_sum]
      nlinarith [sq_nonneg (Real.log ‖(2 * π)⁻¹ • ξ‖ - Real.log (2 * π))]
  calc Real.log ‖ξ‖ ^ 2 *
          (((2 * π) ^ (-(d : ℝ) / 2)) ^ 2 * ‖(𝓕 f : 𝓢(E, ℂ)) ((2 * π)⁻¹ • ξ)‖ ^ 2)
      = ((2 * π) ^ (-(d : ℝ) / 2)) ^ 2 *
          (Real.log ‖ξ‖ ^ 2 * ‖(𝓕 f : 𝓢(E, ℂ)) ((2 * π)⁻¹ • ξ)‖ ^ 2) := by ring
    _ ≤ ((2 * π) ^ (-(d : ℝ) / 2)) ^ 2 *
          ((2 * Real.log ‖(2 * π)⁻¹ • ξ‖ ^ 2 + 2 * Real.log (2 * π) ^ 2) *
            ‖(𝓕 f : 𝓢(E, ℂ)) ((2 * π)⁻¹ • ξ)‖ ^ 2) := by gcongr
    _ = ((2 * π) ^ (-(d : ℝ) / 2)) ^ 2 *
          (2 * (Real.log ‖(2 * π)⁻¹ • ξ‖ ^ 2 * ‖(𝓕 f : 𝓢(E, ℂ)) ((2 * π)⁻¹ • ξ)‖ ^ 2) +
            2 * Real.log (2 * π) ^ 2 * ‖(𝓕 f : 𝓢(E, ℂ)) ((2 * π)⁻¹ • ξ)‖ ^ 2) := by ring

/-- **Beckner's (1995) sharp $d$-dimensional logarithmic uncertainty principle for
`MeasureTheory.bochnerFourier`** on Schwartz space: for every `d ≥ 1` and
`f ∈ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)`,
`(deriv Real.Gamma (d / 4) / Real.Gamma (d / 4) + log 2) * ∫ ‖f‖² ≤
  ∫ log ‖x‖ ‖f x‖² + ∫ log ‖ξ‖ ‖MeasureTheory.bochnerFourier f ξ‖²`. -/
theorem beckner_logarithmic_uncertainty_bochnerFourier {d : ℕ} (hd : 1 ≤ d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    (deriv Real.Gamma ((d : ℝ) / 4) / Real.Gamma ((d : ℝ) / 4) + Real.log 2) *
        (∫ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ^ 2) ≤
      (∫ x : EuclideanSpace ℝ (Fin d), Real.log ‖x‖ * ‖f x‖ ^ 2) +
        (∫ ξ : EuclideanSpace ℝ (Fin d),
          Real.log ‖ξ‖ *
            ‖MeasureTheory.bochnerFourier (f : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let fLp : Lp ℂ 2 (volume : Measure E) := f.toLp 2
  have hB_ae := bochnerPlancherel_toLp_ae_eq f
  have hBf_log2 : Integrable (fun ξ : E ↦
      Real.log ‖ξ‖ ^ 2 *
        ‖(Lp.bochnerPlancherelEquiv E ℂ fLp : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) volume :=
    (integrable_log_sq_mul_norm_sq_bochnerFourier hd f).congr
      (hB_ae.symm.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  have hL2 := MeasureTheory.beckner_logarithmic_uncertainty_bochnerPlancherel_digamma hd fLp
    (integrable_log_sq_mul_norm_sq_toLp hd f) hBf_log2
  rw [re_digamma_natCast_div_four hd,
    integral_norm_sq_congr_ae (f.coeFn_toLp 2 volume),
    integral_log_mul_norm_sq_congr_ae (f.coeFn_toLp 2 volume),
    integral_log_mul_norm_sq_congr_ae hB_ae] at hL2
  exact hL2

end GeneralSchwartzBeckner

end PaperLib.SchwartzMap

end
