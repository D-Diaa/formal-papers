module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.Fourier.Uncertainty.BecknerLogHecke
public import PaperLib.Analysis.Fourier.Uncertainty.BecknerLogPolar

import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Beckner's Sharp $d$-Dimensional Logarithmic Uncertainty Principle

This module establishes Beckner's (1995) sharp $d$-dimensional logarithmic uncertainty principle
for all dimensions $d \ge 1$ on `EuclideanSpace ℝ (Fin d)` — both for Schwartz functions and for
`L²` functions with finite `(Real.log ‖·‖) ^ 2`-weighted `L²` moments — under both Mathlib's
unitary Fourier transform `𝓕` (`Lp.fourierTransformₗᵢ`) and the angular-frequency Bochner–Fourier
transform `MeasureTheory.bochnerFourier` (`Lp.bochnerPlancherelEquiv`).

## Main declarations

* `MeasureTheory.beckner_logarithmic_uncertainty_L2_digamma`,
  `MeasureTheory.beckner_logarithmic_uncertainty_L2`: Beckner's sharp $d$-dimensional logarithmic
  uncertainty principle on `Lp ℂ 2 volume` for `𝓕`.
* `MeasureTheory.beckner_logarithmic_uncertainty_bochnerPlancherel_digamma`,
  `MeasureTheory.beckner_logarithmic_uncertainty_bochnerPlancherel`: Beckner's sharp
  $d$-dimensional logarithmic uncertainty principle on `Lp ℂ 2 volume` for
  `Lp.bochnerPlancherelEquiv` (with sharp constant `ψ(d / 4) + log 2`).
* `SchwartzMap.integrable_log_sq_mul_norm_sq`, `SchwartzMap.integrable_log_norm_mul_norm_sq`,
  `SchwartzMap.beckner_logarithmic_uncertainty_digamma`,
  `SchwartzMap.beckner_logarithmic_uncertainty`,
  `SchwartzMap.beckner_logarithmic_uncertainty_bochnerFourier`: Schwartz-space specializations.

## Source correspondence

* William Beckner, *Pitt's inequality and the uncertainty principle*, Proc. Amer. Math. Soc. 123
  (1995), no. 6, 1897–1905.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology Metric
open scoped Real ENNReal FourierTransform SchwartzMap RealInnerProductSpace

namespace MeasureTheory

section GeneralIntertwine

private lemma radialMode_mellin_intertwine {d : ℕ} (hd : 1 ≤ d)
    (ι : Σ m : ℕ,
      Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin d) m)))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hf_log2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.log ‖x‖ ^ 2 * ‖f x‖ ^ 2) volume)
    (hFf_log2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      Real.log ‖ξ‖ ^ 2 * ‖(𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ‖ ^ 2)
      volume) :
    ∀ᵐ τ : ℝ ∂volume,
      mellinL1
          (radialMode hd
            (fun ξ ↦ ⇑(𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ) ι) (-τ) =
        becknerPhaseDim d ι.1 τ * mellinL1 (radialMode hd (fun x ↦ ⇑f x) ι) τ := by
  let E := EuclideanSpace ℝ (Fin d)
  let σ : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere
  let P := sphericalHarmonicModePoly hd ι
  have hP : P ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ ι.1 := sphericalHarmonicModePoly_mem hd ι
  have hPm : P.IsHomogeneous ι.1 := (MvPolynomial.mem_harmonicSubmodule_iff.mp hP).1
  let m := ι.1
  let Y := sphericalHarmonicModeFun hd ι
  have h_eval_Y (r : ℝ) (θ : sphere (0 : E) 1) :
      MvPolynomial.eval (r • (θ : E)) P = r ^ m * Y θ := by
    have h1 : MvPolynomial.eval (r • (θ : E)) P = r ^ m * MvPolynomial.eval (θ : E) P := by
      have hsm := _root_.MvPolynomial.IsHomogeneous.eval_smul hPm r (θ : E)
      change MvPolynomial.eval (r • (θ : E)) P = r ^ m • MvPolynomial.eval (θ : E) P at hsm
      simpa [smul_eq_mul] using hsm
    have h2 : MvPolynomial.eval (θ : E) P = Y θ := by
      have hsp := congrArg (fun g : C(sphere (0 : E) 1, ℝ) ↦ g θ)
        (sphereEval_sphericalHarmonicModePoly hd ι)
      change MvPolynomial.sphereEval P θ = Y θ at hsp
      rwa [MvPolynomial.sphereEval_apply] at hsp
    rw [h1, h2]
  have hf_rad := memLp_radialMode_weighted hd (w := fun _ ↦ (1 : ℝ)) measurable_const
    (Lp.aestronglyMeasurable f) (by simpa using (Lp.memLp f).integrable_norm_pow two_ne_zero) ι
  have hf_urad := memLp_radialMode_weighted hd (w := id) measurable_id
    (Lp.aestronglyMeasurable f) hf_log2 ι
  have hFf_rad := memLp_radialMode_weighted hd (w := fun _ ↦ (1 : ℝ)) measurable_const
    (Lp.aestronglyMeasurable (𝓕 f))
    (by simpa using (Lp.memLp (𝓕 f)).integrable_norm_pow two_ne_zero) ι
  have hFf_urad := memLp_radialMode_weighted hd (w := id) measurable_id
    (Lp.aestronglyMeasurable (𝓕 f)) hFf_log2 ι
  have hg₁_L1 : Integrable (radialMode hd (fun x ↦ ⇑f x) ι) volume :=
    integrable_of_memLp_two_mul (by simpa using hf_rad) (by simpa using hf_urad)
  have hg₂_L1 : Integrable
      (radialMode hd (fun ξ ↦ ⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ) ι) volume :=
    integrable_of_memLp_two_mul (by simpa using hFf_rad) (by simpa using hFf_urad)
  have : Nontrivial E := ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0,
    fun h ↦ by simpa using congrArg (fun v : E ↦ v ⟨0, by omega⟩) h⟩⟩
  have h_test (τ : ℝ) :
      mellinL1 (radialMode hd (fun ξ ↦ ⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ) ι) (-τ) =
        becknerPhaseDim d m τ * mellinL1 (radialMode hd (fun x ↦ ⇑f x) ι) τ := by
    let α : ℂ := ((d : ℂ) / 2 + (m : ℂ) - Complex.I * (τ : ℂ)) / 2
    have hα_re : 0 < α.re := by
      have h : α.re = ((d : ℝ) / 2 + (m : ℝ)) / 2 := by simp [α]
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      rw [h]; positivity
    have hG_ne : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero (Complex.nonpole_of_re_pos hα_re)
    have h_parseval_t (t : ℝ) (ht : 0 < t) :
        let Φt : 𝓢(E, ℂ) := SchwartzMap.harmonicGaussian P ht
        ∫ x : E, ⇑f x * 𝓕 Φt x =
          ∫ ξ : E, ⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ * Φt ξ := by
      intro Φt
      have h1 := congrArg (fun T : TemperedDistribution E ℂ ↦ T Φt)
        (Lp.fourier_toTemperedDistribution_eq f)
      rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
        Lp.toTemperedDistribution_apply] at h1
      simpa only [smul_eq_mul, mul_comm] using h1
    let C : ℝ := ‖(Y : C(sphere (0 : E) 1, ℝ))‖
    have hY_le (θ : sphere (0 : E) 1) : |Y θ| ≤ C := by
      rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm Y θ
    have hP_bd (x : E) : ‖(MvPolynomial.eval x P : ℂ)‖ ≤ C * ‖x‖ ^ m := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      rcases eq_or_ne x 0 with rfl | hx
      · rcases hm_cases : m with _ | m'
        · let e0 : E := EuclideanSpace.single ⟨0, by omega⟩ 1
          have he0 : ‖e0‖ = 1 := by
            dsimp only [e0]; rw [PiLp.norm_single, norm_one]
          let θ0 : sphere (0 : E) 1 := ⟨e0, by simp [he0]⟩
          have hev := h_eval_Y 1 θ0
          rw [hm_cases, one_smul, pow_zero, one_mul] at hev
          have hm0 : P.IsHomogeneous 0 := hm_cases ▸ hPm
          have h0_eq : MvPolynomial.eval (0 : EuclideanSpace ℝ (Fin d)) P = Y θ0 := by
            have hsm := _root_.MvPolynomial.IsHomogeneous.eval_smul hm0 (0 : ℝ) (θ0 : E)
            change MvPolynomial.eval ((0 : ℝ) • (θ0 : E)) P =
              (0 : ℝ) ^ 0 • MvPolynomial.eval (θ0 : E) P at hsm
            simpa [hev] using hsm
          have h0_eq' : MvPolynomial.eval (0 : E) P = Y θ0 := h0_eq
          have hY_le0 := hY_le θ0
          rw [← h0_eq'] at hY_le0
          simpa [norm_zero, pow_zero, hm_cases] using hY_le0
        · have hm_succ : P.IsHomogeneous (m' + 1) := hm_cases ▸ hPm
          have h0 : MvPolynomial.eval (0 : EuclideanSpace ℝ (Fin d)) P = 0 := by
            rw [← zero_smul ℝ (0 : EuclideanSpace ℝ (Fin d))]
            have hsm := _root_.MvPolynomial.IsHomogeneous.eval_smul hm_succ
              (0 : ℝ) (0 : EuclideanSpace ℝ (Fin d))
            simpa [zero_pow (Nat.succ_ne_zero m')] using hsm
          have h0' : MvPolynomial.eval (0 : E) P = 0 := h0
          rw [h0', abs_zero]; positivity
      · have hnpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        let θ : sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ hnpos.ne']⟩
        have hx_eq : x = ‖x‖ • (θ : E) := by
          dsimp only [θ]; rw [smul_smul, mul_inv_cancel₀ hnpos.ne', one_smul]
        conv_lhs => rw [hx_eq, h_eval_Y, abs_mul, abs_of_nonneg (pow_nonneg hnpos.le _)]
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hY_le θ) (pow_nonneg hnpos.le _)
    have hGamma_c (c : ℝ) (hc : 0 < c) (r : ℂ) (hr : 0 < r.re) :
        IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (r - 1) * Complex.exp (-((c : ℂ) * (t : ℂ))))
          (Ioi (0 : ℝ)) volume ∧
          ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (r - 1) * Complex.exp (-((c : ℂ) * (t : ℂ))) =
            (c : ℂ) ^ (-r) * Complex.Gamma r := by
      have hG := Complex.Gamma_eq_integral hr
      have hG_int : IntegrableOn (fun v : ℝ ↦ Complex.exp (-v) * (v : ℂ) ^ (r - 1))
          (Ioi (0 : ℝ)) volume := by
        refine (Complex.GammaIntegral_convergent hr).congr_fun
          (fun v _ ↦ by
            dsimp only
            rw [Complex.ofReal_exp, Complex.ofReal_neg]) measurableSet_Ioi
      have hcomp := (integrableOn_Ioi_comp_mul_left_iff
        (f := fun v : ℝ ↦ Complex.exp (-v) * (v : ℂ) ^ (r - 1)) 0 hc).mpr
        (by simpa [mul_zero] using hG_int)
      have hc_eq : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      have h_scale_int : IntegrableOn
          (fun t : ℝ ↦ (t : ℂ) ^ (r - 1) * Complex.exp (-((c : ℂ) * (t : ℂ))))
          (Ioi (0 : ℝ)) volume := by
        have hcm : IntegrableOn (fun t : ℝ ↦
            (c : ℂ) ^ (1 - r) * (Complex.exp (-((c * t : ℝ) : ℂ)) * ((c * t : ℝ) : ℂ) ^ (r - 1)))
            (Ioi (0 : ℝ)) volume := hcomp.const_mul ((c : ℂ) ^ (1 - r))
        refine hcm.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
        have hmul_cpow : ((c * t : ℝ) : ℂ) ^ (r - 1) = (c : ℂ) ^ (r - 1) * (t : ℂ) ^ (r - 1) := by
          rw [Complex.ofReal_mul]
          exact Complex.mul_cpow_ofReal_nonneg hc.le ht.le (r - 1)
        have hpow_c : (c : ℂ) ^ (1 - r) * (c : ℂ) ^ (r - 1) = 1 := by
          rw [← Complex.cpow_add _ _ hc_eq, sub_add_sub_cancel, sub_self, Complex.cpow_zero]
        dsimp only
        rw [hmul_cpow]
        calc (c : ℂ) ^ (1 - r) * (Complex.exp (-((c * t : ℝ) : ℂ)) *
              ((c : ℂ) ^ (r - 1) * (t : ℂ) ^ (r - 1)))
            = ((c : ℂ) ^ (1 - r) * (c : ℂ) ^ (r - 1)) *
                ((t : ℂ) ^ (r - 1) * Complex.exp (-((c : ℂ) * (t : ℂ)))) := by push_cast; ring
          _ = (t : ℂ) ^ (r - 1) * Complex.exp (-((c : ℂ) * (t : ℂ))) := by rw [hpow_c, one_mul]
      refine ⟨h_scale_int, ?_⟩
      have hsub := integral_comp_mul_left_Ioi
        (fun v : ℝ ↦ Complex.exp (-v) * (v : ℂ) ^ (r - 1)) 0 hc
      rw [mul_zero, Complex.real_smul] at hsub
      have h_int_eq : (∫ t in Ioi (0 : ℝ),
            (t : ℂ) ^ (r - 1) * Complex.exp (-((c : ℂ) * (t : ℂ)))) =
          (c : ℂ) ^ (1 - r) *
            ∫ t in Ioi (0 : ℝ), Complex.exp (-(c * t)) * ((c * t : ℝ) : ℂ) ^ (r - 1) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        have hmul_cpow : ((c * t : ℝ) : ℂ) ^ (r - 1) = (c : ℂ) ^ (r - 1) * (t : ℂ) ^ (r - 1) := by
          rw [Complex.ofReal_mul]
          exact Complex.mul_cpow_ofReal_nonneg hc.le ht.le (r - 1)
        have hpow_c : (c : ℂ) ^ (1 - r) * (c : ℂ) ^ (r - 1) = 1 := by
          rw [← Complex.cpow_add _ _ hc_eq, sub_add_sub_cancel, sub_self, Complex.cpow_zero]
        rw [hmul_cpow]
        calc (t : ℂ) ^ (r - 1) * Complex.exp (-((c : ℂ) * (t : ℂ)))
            = ((c : ℂ) ^ (1 - r) * (c : ℂ) ^ (r - 1)) *
                ((t : ℂ) ^ (r - 1) * Complex.exp (-((c : ℂ) * (t : ℂ)))) := by rw [hpow_c, one_mul]
          _ = (c : ℂ) ^ (1 - r) *
                (Complex.exp (-(c * t)) * ((c : ℂ) ^ (r - 1) * (t : ℂ) ^ (r - 1))) := by
                ring
      rw [h_int_eq]
      have hsub' : (∫ x : ℝ in Ioi (0 : ℝ), Complex.exp (-((c : ℂ) * (x : ℂ))) *
            ((c * x : ℝ) : ℂ) ^ (r - 1)) =
          (c : ℂ)⁻¹ * ∫ x : ℝ in Ioi (0 : ℝ), Complex.exp (-x) * (x : ℂ) ^ (r - 1) := by
        simpa [Complex.ofReal_mul, Complex.real_smul, Complex.ofReal_inv] using hsub
      rw [hsub']
      have hG_eq : (∫ x : ℝ in Ioi (0 : ℝ), Complex.exp (-x) * (x : ℂ) ^ (r - 1)) =
          Complex.Gamma r := by
        rw [hG, Complex.GammaIntegral]
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
        push_cast; ring
      rw [hG_eq, ← Complex.cpow_neg_one, ← mul_assoc, ← Complex.cpow_add _ _ hc_eq]
      congr 2; ring
    let β : ℂ := ((d : ℂ) / 2 + (m : ℂ) + Complex.I * (τ : ℂ)) / 2
    have hβ_re : 0 < β.re := by
      have h : β.re = ((d : ℝ) / 2 + (m : ℝ)) / 2 := by simp [β]
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      rw [h]; positivity
    have h_l1_norm_rpow {k : E → ℂ} (hk2 : MemLp k 2 volume)
        (hk_log2 : Integrable (fun x : E ↦ Real.log ‖x‖ ^ 2 * ‖k x‖ ^ 2) volume) :
        Integrable (fun x : E ↦ ‖x‖ ^ (-(d : ℝ) / 2) * ‖k x‖) volume := by
      have hw_meas : AEStronglyMeasurable
          (fun x : E ↦ ‖x‖ ^ (-(d : ℝ) / 2) * Real.sqrt ((1 + Real.log ‖x‖ ^ 2)⁻¹)) volume :=
        ((continuous_norm.measurable.pow_const _).mul
          (Real.continuous_sqrt.measurable.comp
            ((measurable_const.add ((Real.measurable_log.comp continuous_norm.measurable).pow_const
              2)).inv))).aestronglyMeasurable
      have hw_L2 : MemLp
          (fun x : E ↦ ‖x‖ ^ (-(d : ℝ) / 2) * Real.sqrt ((1 + Real.log ‖x‖ ^ 2)⁻¹)) 2 volume := by
        refine (memLp_two_iff_integrable_sq_norm hw_meas).mpr ?_
        have h_int_w : Integrable (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) volume := by
          simpa only [one_div] using integrable_inv_one_add_sq
        have hw_fn_meas : Measurable (fun x : E ↦
            ‖‖x‖ ^ (-(d : ℝ) / 2) * Real.sqrt ((1 + Real.log ‖x‖ ^ 2)⁻¹)‖ ^ 2) :=
          ((continuous_norm.measurable.pow_const _).mul
            (Real.continuous_sqrt.measurable.comp
              ((measurable_const.add
                ((Real.measurable_log.comp continuous_norm.measurable).pow_const
                  2)).inv))).norm.pow_const 2
        have h_lint_fin : (∫⁻ x : E, ‖‖‖x‖ ^ (-(d : ℝ) / 2) *
              Real.sqrt ((1 + Real.log ‖x‖ ^ 2)⁻¹)‖ ^ 2‖ₑ) < ⊤ := by
          have h_enorm : (∫⁻ x : E, ‖‖‖x‖ ^ (-(d : ℝ) / 2) *
                Real.sqrt ((1 + Real.log ‖x‖ ^ 2)⁻¹)‖ ^ 2‖ₑ) =
              ∫⁻ x : E, ENNReal.ofReal (‖‖x‖ ^ (-(d : ℝ) / 2) *
                Real.sqrt ((1 + Real.log ‖x‖ ^ 2)⁻¹)‖ ^ 2) :=
            lintegral_congr_ae (ae_of_all _ fun x ↦ Real.eNorm_eq_ofReal (sq_nonneg _))
          rw [h_enorm]
          have h_polar := TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
            (μ := (volume : Measure E))
            (f := fun x : E ↦ ENNReal.ofReal (‖‖x‖ ^ (-(d : ℝ) / 2) *
              Real.sqrt ((1 + Real.log ‖x‖ ^ 2)⁻¹)‖ ^ 2))
            (ENNReal.measurable_ofReal.comp hw_fn_meas)
          rw [h_polar]
          have h_ray (θ : sphere (0 : E) 1) :
              (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
                  ENNReal.ofReal (‖‖r • (θ : E)‖ ^ (-(d : ℝ) / 2) *
                    Real.sqrt ((1 + Real.log ‖r • (θ : E)‖ ^ 2)⁻¹)‖ ^ 2)) =
                ∫⁻ u : ℝ, ENNReal.ofReal ((1 + u ^ 2)⁻¹) := by
            have himage : Real.exp '' Set.univ = Ioi (0 : ℝ) := by
              rw [Set.image_univ, Real.range_exp]
            rw [← himage]
            have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
              MeasurableSet.univ (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt)
              Real.exp_injective.injOn
              (fun r ↦ ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
                ENNReal.ofReal (‖‖r • (θ : E)‖ ^ (-(d : ℝ) / 2) *
                  Real.sqrt ((1 + Real.log ‖r • (θ : E)‖ ^ 2)⁻¹)‖ ^ 2))
            rw [Measure.restrict_univ] at hjac
            rw [hjac]
            refine lintegral_congr fun u ↦ ?_
            have hexp : 0 < Real.exp u := Real.exp_pos u
            rw [abs_of_pos hexp, ← ENNReal.ofReal_mul (pow_nonneg hexp.le _),
              ← ENNReal.ofReal_mul hexp.le]
            congr 1
            have hnorm_u : ‖Real.exp u • (θ : E)‖ = Real.exp u := by
              rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hexp.le]
            have hfin : Module.finrank ℝ E = d := by simp [E]
            rw [hnorm_u, Real.log_exp, hfin,
              Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hexp.le _) (Real.sqrt_nonneg _)),
              mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast _ 2,
              ← Real.rpow_mul hexp.le,
              show (-(d : ℝ) / 2) * ((2 : ℕ) : ℝ) = -(d : ℝ) by push_cast; ring,
              ← mul_assoc, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hd,
              ← Real.rpow_natCast (Real.exp u) d, ← Real.rpow_add hexp, add_neg_cancel,
              Real.rpow_zero, one_mul]
          simp_rw [h_ray, lintegral_const]
          have h_lint_w : (∫⁻ u : ℝ, ENNReal.ofReal ((1 + u ^ 2)⁻¹)) < ⊤ := by
            have h := h_int_w.hasFiniteIntegral
            rwa [HasFiniteIntegral, lintegral_congr_ae (ae_of_all _ fun u ↦ by
              rw [Real.eNorm_eq_ofReal (by positivity)])] at h
          exact ENNReal.mul_lt_top h_lint_w (measure_lt_top σ Set.univ)
        exact ⟨hw_fn_meas.aestronglyMeasurable, h_lint_fin⟩
      have hprod_meas : AEStronglyMeasurable
          (fun x : E ↦ Real.sqrt (1 + Real.log ‖x‖ ^ 2) * ‖k x‖) volume :=
        ((Real.continuous_sqrt.measurable.comp (measurable_const.add
          ((Real.measurable_log.comp continuous_norm.measurable).pow_const
            2))).aestronglyMeasurable).mul hk2.aestronglyMeasurable.norm
      have hprod_L2 : MemLp (fun x : E ↦ Real.sqrt (1 + Real.log ‖x‖ ^ 2) * ‖k x‖) 2 volume := by
        refine (memLp_two_iff_integrable_sq_norm hprod_meas).mpr ?_
        refine ((hk2.integrable_norm_pow two_ne_zero).add hk_log2).congr (ae_of_all _ fun x ↦ ?_)
        simp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)), mul_pow,
          Real.sq_sqrt (by positivity)]
        ring
      refine (hw_L2.integrable_mul hprod_L2).mono'
        ((continuous_norm.measurable.pow_const _).aestronglyMeasurable.mul
          hk2.aestronglyMeasurable.norm) (ae_of_all _ fun x ↦ ?_)
      simp only [Pi.mul_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
      have hpos : 0 < 1 + Real.log ‖x‖ ^ 2 := by positivity
      have h_eq_rhs : ‖x‖ ^ (-(d : ℝ) / 2) * ‖k x‖ =
          ‖x‖ ^ (-(d : ℝ) / 2) * Real.sqrt ((1 + Real.log ‖x‖ ^ 2)⁻¹) *
            (Real.sqrt (1 + Real.log ‖x‖ ^ 2) * ‖k x‖) := by
        calc ‖x‖ ^ (-(d : ℝ) / 2) * ‖k x‖
            = ‖x‖ ^ (-(d : ℝ) / 2) * (Real.sqrt ((1 + Real.log ‖x‖ ^ 2)⁻¹) *
                Real.sqrt (1 + Real.log ‖x‖ ^ 2)) * ‖k x‖ := by
              rw [← Real.sqrt_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne',
                Real.sqrt_one, mul_one]
          _ = _ := by ring
      exact h_eq_rhs.le
    let F_R : ℝ × E → ℂ := fun p ↦ (p.1 : ℂ) ^ (α - 1) *
      (⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) p.2 *
        ((MvPolynomial.eval p.2 P : ℂ) *
          Complex.exp (-((π * p.1 : ℝ) : ℂ) * (‖p.2‖ ^ 2 : ℝ))))
    let F_L : ℝ × E → ℂ := fun p ↦ (p.1 : ℂ) ^ (α - 1) *
      (⇑f p.2 * ((-Complex.I) ^ m * (p.1 : ℂ) ^ (-(((m : ℂ) + (d : ℂ) / 2))) *
        (MvPolynomial.eval p.2 P : ℂ) *
        Complex.exp (-((π / p.1 : ℝ) : ℂ) * (‖p.2‖ ^ 2 : ℝ))))
    have hP_c : Continuous fun x : E ↦ (MvPolynomial.eval x P : ℂ) :=
      (SchwartzMap.hasTemperateGrowth_eval_real P).1.continuous
    have h_R_int : Integrable F_R ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      have hl1 := h_l1_norm_rpow (Lp.memLp (𝓕 f)) hFf_log2
      let dom : ℝ × E → ℝ := fun p ↦
        p.1 ^ (α.re - 1) * (C * ‖p.2‖ ^ m * ‖(𝓕 f : Lp ℂ 2 (volume : Measure E)) p.2‖ *
          Real.exp (-(π * p.1 * ‖p.2‖ ^ 2)))
      have hm_FR : AEStronglyMeasurable F_R ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
        have hm1 : Measurable fun p : ℝ × E ↦ (p.1 : ℂ) ^ (α - 1) :=
          (Complex.continuous_ofReal.measurable.comp measurable_fst).pow_const _
        have hm2 : AEStronglyMeasurable (fun p : ℝ × E ↦
            ⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) p.2)
            ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
          (Lp.aestronglyMeasurable (𝓕 f)).comp_snd
        have hm3 : Measurable fun p : ℝ × E ↦
            (MvPolynomial.eval p.2 P : ℂ) *
              Complex.exp (-((π * p.1 : ℝ) : ℂ) * (‖p.2‖ ^ 2 : ℝ)) := by
          have h_arg : Measurable fun p : ℝ × E ↦
              -((π * p.1 : ℝ) : ℂ) * (‖p.2‖ ^ 2 : ℝ) :=
            (Complex.continuous_ofReal.measurable.comp
              (measurable_const.mul measurable_fst)).neg.mul
              (Complex.continuous_ofReal.measurable.comp
                ((continuous_norm.measurable.comp measurable_snd).pow_const 2))
          exact (hP_c.comp continuous_snd).measurable.mul
            (Complex.continuous_exp.measurable.comp h_arg)
        exact hm1.aestronglyMeasurable.mul (hm2.mul hm3.aestronglyMeasurable)
      have hm_dom : AEStronglyMeasurable dom ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
        have hm1 : Measurable fun p : ℝ × E ↦ p.1 ^ (α.re - 1) := measurable_fst.pow_const _
        have hm2 : Measurable fun p : ℝ × E ↦ C * ‖p.2‖ ^ m :=
          measurable_const.mul ((continuous_norm.measurable.comp measurable_snd).pow_const m)
        have hm3 : AEStronglyMeasurable (fun p : ℝ × E ↦
            ‖(𝓕 f : Lp ℂ 2 (volume : Measure E)) p.2‖)
            ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
          (Lp.aestronglyMeasurable (𝓕 f)).comp_snd.norm
        have hm4 : Measurable fun p : ℝ × E ↦ Real.exp (-(π * p.1 * ‖p.2‖ ^ 2)) :=
          Real.continuous_exp.measurable.comp
            (((measurable_const.mul measurable_fst).mul
              ((continuous_norm.measurable.comp measurable_snd).pow_const 2)).neg)
        have hm_all := ((hm1.aestronglyMeasurable.mul hm2.aestronglyMeasurable).mul hm3).mul
          hm4.aestronglyMeasurable
        exact hm_all.congr (ae_of_all _ fun p ↦ by dsimp [dom]; ring)
      have h_dom_int : Integrable dom ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
        refine ⟨hm_dom, ?_⟩
        have hC_nn : 0 ≤ C := norm_nonneg _
        have h_enorm : (∫⁻ p : ℝ × E, ‖dom p‖ₑ ∂((volume.restrict (Ioi (0 : ℝ))).prod volume)) =
            ∫⁻ p : ℝ × E, ENNReal.ofReal (dom p)
              ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
          refine lintegral_congr_ae ?_
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
            with p (hp0 : 0 < p.1)
          refine Real.eNorm_eq_ofReal ?_
          dsimp only [dom]
          exact mul_nonneg (Real.rpow_nonneg hp0.le _) (mul_nonneg (mul_nonneg (mul_nonneg hC_nn
            (pow_nonneg (norm_nonneg _) _)) (norm_nonneg _)) (Real.exp_pos _).le)
        rw [HasFiniteIntegral, h_enorm]
        have hm_dom_en : AEMeasurable (fun p : ℝ × E ↦ ENNReal.ofReal (dom p))
            ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
          ENNReal.measurable_ofReal.comp_aemeasurable hm_dom.aemeasurable
        rw [lintegral_prod_symm _ hm_dom_en]
        have h_inner_lt (ξ : E) (hξ : ξ ≠ 0) :
            (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (dom (t, ξ))) =
              ENNReal.ofReal (C * Real.Gamma α.re * π ^ (-α.re) *
                (‖ξ‖ ^ (-(d : ℝ) / 2) * ‖(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖)) := by
          let c : ℝ := π * ‖ξ‖ ^ 2
          have hc : 0 < c := mul_pos Real.pi_pos (pow_pos (norm_pos_iff.mpr hξ) 2)
          have hGc := hGamma_c c hc (α.re : ℂ) (by simpa using hα_re)
          have h_ray_eq : IntegrableOn (fun t : ℝ ↦ dom (t, ξ)) (Ioi (0 : ℝ)) volume ∧
              ∫ t in Ioi (0 : ℝ), dom (t, ξ) =
                C * Real.Gamma α.re * π ^ (-α.re) *
                  (‖ξ‖ ^ (-(d : ℝ) / 2) * ‖(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖) := by
            have h_re_int := (hGc.1.re).const_mul
              (C * ‖ξ‖ ^ m * ‖(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖)
            have h_fn : ∀ t ∈ Ioi (0 : ℝ),
                C * ‖ξ‖ ^ m * ‖(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ *
                    ((t : ℂ) ^ ((α.re : ℂ) - 1) * Complex.exp (-((c : ℂ) * (t : ℂ)))).re =
                  dom (t, ξ) := by
              intro t (ht : 0 < t)
              have hsub1 : (α.re : ℂ) - 1 = ((α.re - 1 : ℝ) : ℂ) := by push_cast; ring
              rw [hsub1, ← Complex.ofReal_cpow ht.le, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
                ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
              dsimp only [dom, c]; ring_nf
            have h_re_int' : IntegrableOn (fun t : ℝ ↦
                C * ‖ξ‖ ^ m * ‖(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ *
                  ((t : ℂ) ^ ((α.re : ℂ) - 1) * Complex.exp (-((c : ℂ) * (t : ℂ)))).re)
                (Ioi (0 : ℝ)) volume := h_re_int
            refine ⟨h_re_int'.congr_fun h_fn measurableSet_Ioi, ?_⟩
            rw [← setIntegral_congr_fun measurableSet_Ioi h_fn, integral_const_mul]
            have hGc_re := congrArg Complex.re hGc.2
            have hGc_comm : (∫ t in Ioi (0 : ℝ),
                  ((t : ℂ) ^ ((α.re : ℂ) - 1) * Complex.exp (-((c : ℂ) * (t : ℂ)))).re) =
                (∫ t in Ioi (0 : ℝ),
                  (t : ℂ) ^ ((α.re : ℂ) - 1) * Complex.exp (-((c : ℂ) * (t : ℂ)))).re :=
              Complex.reCLM.integral_comp_comm hGc.1
            have hGc_re' : (∫ t in Ioi (0 : ℝ),
                  ((t : ℂ) ^ ((α.re : ℂ) - 1) * Complex.exp (-((c : ℂ) * (t : ℂ)))).re) =
                c ^ (-α.re) * Real.Gamma α.re := by
              rw [hGc_comm, hGc_re, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hc.le,
                Complex.Gamma_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
            rw [hGc_re']
            have hpow_c : c ^ (-α.re) = π ^ (-α.re) * ‖ξ‖ ^ (-(d : ℝ) / 2 - m) := by
              rw [Real.mul_rpow Real.pi_pos.le (sq_nonneg ‖ξ‖),
                ← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg ξ)]
              congr 1; congr 1
              have hα_val : α.re = ((d : ℝ) / 2 + (m : ℝ)) / 2 := by simp [α]
              rw [hα_val]; ring
            rw [hpow_c]
            have hpow_m : ‖ξ‖ ^ m * ‖ξ‖ ^ (-(d : ℝ) / 2 - m) = ‖ξ‖ ^ (-(d : ℝ) / 2) := by
              rw [← Real.rpow_natCast ‖ξ‖ m, ← Real.rpow_add (norm_pos_iff.mpr hξ)]
              congr 1; ring
            calc C * ‖ξ‖ ^ m * ‖(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ *
                  (π ^ (-α.re) * ‖ξ‖ ^ (-(d : ℝ) / 2 - m) * Real.Gamma α.re)
                = C * Real.Gamma α.re * π ^ (-α.re) *
                    ((‖ξ‖ ^ m * ‖ξ‖ ^ (-(d : ℝ) / 2 - m)) *
                      ‖(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖) := by ring
              _ = _ := by rw [hpow_m]
          have h_ray_nn : ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ dom (t, ξ) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht0 : 0 < t)
            have hC_nn : 0 ≤ C := norm_nonneg _
            dsimp only [dom]
            exact mul_nonneg (Real.rpow_nonneg ht0.le _) (mul_nonneg (mul_nonneg (mul_nonneg hC_nn
              (pow_nonneg (norm_nonneg _) _)) (norm_nonneg _)) (Real.exp_pos _).le)
          rw [← ofReal_integral_eq_lintegral_ofReal h_ray_eq.1 h_ray_nn, h_ray_eq.2]
        have h_ae_xi : (fun ξ : E ↦ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (dom (t, ξ))) =ᵐ[volume]
            fun ξ : E ↦ ENNReal.ofReal (C * Real.Gamma α.re * π ^ (-α.re) *
              (‖ξ‖ ^ (-(d : ℝ) / 2) * ‖(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖)) := by
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with ξ hξ
          exact h_inner_lt ξ hξ
        rw [lintegral_congr_ae h_ae_xi]
        have hl1_scaled : Integrable (fun ξ : E ↦ C * Real.Gamma α.re * π ^ (-α.re) *
            (‖ξ‖ ^ (-(d : ℝ) / 2) * ‖(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖)) volume :=
          hl1.const_mul _
        have h_fin := hl1_scaled.hasFiniteIntegral
        have h_pos_coef : 0 ≤ C * Real.Gamma α.re * π ^ (-α.re) :=
          mul_nonneg (mul_nonneg (norm_nonneg _) (Real.Gamma_pos_of_pos hα_re).le)
            (Real.rpow_nonneg Real.pi_pos.le _)
        rwa [HasFiniteIntegral, lintegral_congr_ae (ae_of_all _ fun ξ ↦
          Real.eNorm_eq_ofReal (mul_nonneg h_pos_coef
            (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _))))] at h_fin
      refine h_dom_int.mono' hm_FR ?_
      have h_fst_pos : ∀ᵐ p : ℝ × E ∂((volume.restrict (Ioi (0 : ℝ))).prod volume), 0 < p.1 :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [h_fst_pos] with p hp_pos
      dsimp only [F_R, dom]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos,
        show (α - 1).re = α.re - 1 by simp,
        show -((π * p.1 : ℝ) : ℂ) * (‖p.2‖ ^ 2 : ℝ) = (((-(π * p.1 * ‖p.2‖ ^ 2) : ℝ) : ℂ)) by
          push_cast; ring,
        Complex.norm_exp, Complex.ofReal_re]
      calc p.1 ^ (α.re - 1) * (‖(𝓕 f : Lp ℂ 2 (volume : Measure E)) p.2‖ *
            (‖(MvPolynomial.eval p.2 P : ℂ)‖ * Real.exp (-(π * p.1 * ‖p.2‖ ^ 2))))
          ≤ p.1 ^ (α.re - 1) * (‖(𝓕 f : Lp ℂ 2 (volume : Measure E)) p.2‖ *
              ((C * ‖p.2‖ ^ m) * Real.exp (-(π * p.1 * ‖p.2‖ ^ 2)))) := by
            gcongr; exact hP_bd p.2
        _ = p.1 ^ (α.re - 1) * (C * ‖p.2‖ ^ m * ‖(𝓕 f : Lp ℂ 2 (volume : Measure E)) p.2‖ *
              Real.exp (-(π * p.1 * ‖p.2‖ ^ 2))) := by ring
    have h_L_int : Integrable F_L ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      have hl1 := h_l1_norm_rpow (Lp.memLp f) hf_log2
      let domL : ℝ × E → ℝ := fun p ↦
        p.1 ^ (-β.re - 1) * (C * ‖p.2‖ ^ m * ‖⇑f p.2‖ * Real.exp (-(π / p.1 * ‖p.2‖ ^ 2)))
      have hm_FL : AEStronglyMeasurable F_L ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
        have hm1 : Measurable fun p : ℝ × E ↦ (p.1 : ℂ) ^ (α - 1) :=
          (Complex.continuous_ofReal.measurable.comp measurable_fst).pow_const _
        have hm2 : AEStronglyMeasurable (fun p : ℝ × E ↦ ⇑f p.2)
            ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
          (Lp.aestronglyMeasurable f).comp_snd
        have hm3 : Measurable fun p : ℝ × E ↦
            (-Complex.I) ^ m * (p.1 : ℂ) ^ (-(((m : ℂ) + (d : ℂ) / 2))) *
              (MvPolynomial.eval p.2 P : ℂ) *
              Complex.exp (-((π / p.1 : ℝ) : ℂ) * (‖p.2‖ ^ 2 : ℝ)) := by
          have hm_p1 : Measurable fun p : ℝ × E ↦
              (-Complex.I) ^ m * (p.1 : ℂ) ^ (-(((m : ℂ) + (d : ℂ) / 2))) :=
            measurable_const.mul
              ((Complex.continuous_ofReal.measurable.comp measurable_fst).pow_const _)
          have hm_exp : Measurable fun p : ℝ × E ↦
              Complex.exp (-((π / p.1 : ℝ) : ℂ) * (‖p.2‖ ^ 2 : ℝ)) := by
            have h1 : Measurable fun p : ℝ × E ↦ -((π / p.1 : ℝ) : ℂ) * (‖p.2‖ ^ 2 : ℝ) :=
              (Complex.continuous_ofReal.measurable.comp
                (measurable_const.div measurable_fst)).neg.mul
                (Complex.continuous_ofReal.measurable.comp
                  ((continuous_norm.measurable.comp measurable_snd).pow_const 2))
            exact Complex.continuous_exp.measurable.comp h1
          exact (hm_p1.mul (hP_c.comp continuous_snd).measurable).mul hm_exp
        exact hm1.aestronglyMeasurable.mul (hm2.mul hm3.aestronglyMeasurable)
      have hm_domL : AEStronglyMeasurable domL ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
        have hm1 : Measurable fun p : ℝ × E ↦ p.1 ^ (-β.re - 1) := measurable_fst.pow_const _
        have hm2 : Measurable fun p : ℝ × E ↦ C * ‖p.2‖ ^ m :=
          measurable_const.mul ((continuous_norm.measurable.comp measurable_snd).pow_const m)
        have hm3 : AEStronglyMeasurable (fun p : ℝ × E ↦ ‖⇑f p.2‖)
            ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
          (Lp.aestronglyMeasurable f).comp_snd.norm
        have hm4 : Measurable fun p : ℝ × E ↦ Real.exp (-(π / p.1 * ‖p.2‖ ^ 2)) :=
          Real.continuous_exp.measurable.comp
            (((measurable_const.div measurable_fst).mul
              ((continuous_norm.measurable.comp measurable_snd).pow_const 2)).neg)
        have hm_all := ((hm1.aestronglyMeasurable.mul hm2.aestronglyMeasurable).mul hm3).mul
          hm4.aestronglyMeasurable
        exact hm_all.congr (ae_of_all _ fun p ↦ by dsimp [domL]; ring)
      have h_domL_int : Integrable domL ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
        refine ⟨hm_domL, ?_⟩
        have hC_nn : 0 ≤ C := norm_nonneg _
        have h_enorm : (∫⁻ p : ℝ × E, ‖domL p‖ₑ ∂((volume.restrict (Ioi (0 : ℝ))).prod volume)) =
            ∫⁻ p : ℝ × E, ENNReal.ofReal (domL p)
              ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
          refine lintegral_congr_ae ?_
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
            with p (hp0 : 0 < p.1)
          refine Real.eNorm_eq_ofReal ?_
          dsimp only [domL]
          exact mul_nonneg (Real.rpow_nonneg hp0.le _) (mul_nonneg (mul_nonneg (mul_nonneg hC_nn
            (pow_nonneg (norm_nonneg _) _)) (norm_nonneg _)) (Real.exp_pos _).le)
        rw [HasFiniteIntegral, h_enorm]
        have hm_domL_en : AEMeasurable (fun p : ℝ × E ↦ ENNReal.ofReal (domL p))
            ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
          ENNReal.measurable_ofReal.comp_aemeasurable hm_domL.aemeasurable
        rw [lintegral_prod_symm _ hm_domL_en]
        have h_inner_lt (x : E) (hx : x ≠ 0) :
            (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (domL (t, x))) =
              ENNReal.ofReal (C * Real.Gamma β.re * π ^ (-β.re) *
                (‖x‖ ^ (-(d : ℝ) / 2) * ‖⇑f x‖)) := by
          let c : ℝ := π * ‖x‖ ^ 2
          have hc : 0 < c := mul_pos Real.pi_pos (pow_pos (norm_pos_iff.mpr hx) 2)
          have hGc := hGamma_c c hc (β.re : ℂ) (by simpa using hβ_re)
          have h_inv_eq :
              (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (domL (t, x))) =
                ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal
                  (s ^ (β.re - 1) * (C * ‖x‖ ^ m * ‖⇑f x‖ * Real.exp (-(c * s)))) := by
            have himage : (fun s : ℝ ↦ s⁻¹) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
              ext y; simp only [mem_image, mem_Ioi]; constructor
              · rintro ⟨s, hs, rfl⟩; exact inv_pos.mpr hs
              · intro hy; exact ⟨y⁻¹, inv_pos.mpr hy, inv_inv y⟩
            conv_lhs => rw [← himage]
            have hderiv : ∀ s ∈ Ioi (0 : ℝ),
                HasDerivWithinAt (fun s : ℝ ↦ s⁻¹) (-(s ^ 2)⁻¹) (Ioi (0 : ℝ)) s :=
              fun s (hs : 0 < s) ↦ (hasDerivAt_inv hs.ne').hasDerivWithinAt
            have hinj : Set.InjOn (fun s : ℝ ↦ s⁻¹) (Ioi (0 : ℝ)) :=
              fun s₁ _ s₂ _ h ↦ inv_injective h
            rw [MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
              hderiv hinj]
            refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
            rw [abs_neg, abs_of_pos (inv_pos.mpr (pow_pos hs 2)),
              ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg s))]
            congr 1
            dsimp only [domL, c]
            rw [div_inv_eq_mul, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le,
              neg_sub_left, ← Real.rpow_natCast s 2, ← Real.rpow_neg hs.le]
            have hpow : (s ^ (-(2 : ℝ))) * s ^ (β.re + 1) = s ^ (β.re - 1) := by
              rw [← Real.rpow_add hs]; congr 1; ring
            have h_rhs_eq : s ^ (-(2 : ℝ)) * (s ^ (-( -(1 + β.re))) *
                  (C * ‖x‖ ^ m * ‖⇑f x‖ * Real.exp (-(π * s * ‖x‖ ^ 2)))) =
                s ^ (β.re - 1) * (C * ‖x‖ ^ m * ‖⇑f x‖ * Real.exp (-(π * ‖x‖ ^ 2 * s))) := by
              rw [neg_neg, add_comm 1 β.re, ← mul_assoc, hpow]
              ring_nf
            exact h_rhs_eq
          rw [h_inv_eq]
          have h_ray_eq : IntegrableOn (fun s : ℝ ↦
                s ^ (β.re - 1) * (C * ‖x‖ ^ m * ‖⇑f x‖ * Real.exp (-(c * s))))
                (Ioi (0 : ℝ)) volume ∧
              ∫ s in Ioi (0 : ℝ),
                  s ^ (β.re - 1) * (C * ‖x‖ ^ m * ‖⇑f x‖ * Real.exp (-(c * s))) =
                C * Real.Gamma β.re * π ^ (-β.re) * (‖x‖ ^ (-(d : ℝ) / 2) * ‖⇑f x‖) := by
            have h_re_int := (hGc.1.re).const_mul (C * ‖x‖ ^ m * ‖⇑f x‖)
            have h_fn : ∀ s ∈ Ioi (0 : ℝ),
                C * ‖x‖ ^ m * ‖⇑f x‖ *
                    ((s : ℂ) ^ ((β.re : ℂ) - 1) * Complex.exp (-((c : ℂ) * (s : ℂ)))).re =
                  s ^ (β.re - 1) * (C * ‖x‖ ^ m * ‖⇑f x‖ * Real.exp (-(c * s))) := by
              intro s (hs : 0 < s)
              have hsub1 : (β.re : ℂ) - 1 = ((β.re - 1 : ℝ) : ℂ) := by push_cast; ring
              rw [hsub1, ← Complex.ofReal_cpow hs.le, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
                ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
              ring
            have h_re_int' : IntegrableOn (fun s : ℝ ↦
                C * ‖x‖ ^ m * ‖⇑f x‖ *
                  ((s : ℂ) ^ ((β.re : ℂ) - 1) * Complex.exp (-((c : ℂ) * (s : ℂ)))).re)
                (Ioi (0 : ℝ)) volume := by
              refine h_re_int.congr (ae_of_all _ fun s ↦ ?_)
              rfl
            refine ⟨h_re_int'.congr_fun h_fn measurableSet_Ioi, ?_⟩
            rw [← setIntegral_congr_fun measurableSet_Ioi h_fn, integral_const_mul]
            have hGc_re := congrArg Complex.re hGc.2
            have hGc_comm : (∫ t in Ioi (0 : ℝ),
                  ((t : ℂ) ^ ((β.re : ℂ) - 1) * Complex.exp (-((c : ℂ) * (t : ℂ)))).re) =
                (∫ t in Ioi (0 : ℝ),
                  (t : ℂ) ^ ((β.re : ℂ) - 1) * Complex.exp (-((c : ℂ) * (t : ℂ)))).re :=
              Complex.reCLM.integral_comp_comm hGc.1
            have hGc_re' : (∫ s in Ioi (0 : ℝ),
                  ((s : ℂ) ^ ((β.re : ℂ) - 1) * Complex.exp (-((c : ℂ) * (s : ℂ)))).re) =
                c ^ (-β.re) * Real.Gamma β.re := by
              rw [hGc_comm, hGc_re, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hc.le,
                Complex.Gamma_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
            rw [hGc_re']
            have hpow_c : c ^ (-β.re) = π ^ (-β.re) * ‖x‖ ^ (-(d : ℝ) / 2 - m) := by
              rw [Real.mul_rpow Real.pi_pos.le (sq_nonneg ‖x‖),
                ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
              congr 1; congr 1
              have hβ_val : β.re = ((d : ℝ) / 2 + (m : ℝ)) / 2 := by simp [β]
              rw [hβ_val]; ring
            rw [hpow_c]
            have hpow_m : ‖x‖ ^ m * ‖x‖ ^ (-(d : ℝ) / 2 - m) = ‖x‖ ^ (-(d : ℝ) / 2) := by
              rw [← Real.rpow_natCast ‖x‖ m, ← Real.rpow_add (norm_pos_iff.mpr hx)]
              congr 1; ring
            calc C * ‖x‖ ^ m * ‖⇑f x‖ * (π ^ (-β.re) * ‖x‖ ^ (-(d : ℝ) / 2 - m) * Real.Gamma β.re)
                = C * Real.Gamma β.re * π ^ (-β.re) *
                    ((‖x‖ ^ m * ‖x‖ ^ (-(d : ℝ) / 2 - m)) * ‖⇑f x‖) := by ring
              _ = _ := by rw [hpow_m]
          have h_ray_nn : ∀ᵐ s : ℝ ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ s ^ (β.re - 1) *
              (C * ‖x‖ ^ m * ‖⇑f x‖ * Real.exp (-(c * s))) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs0 : 0 < s)
            have hC_nn : 0 ≤ C := norm_nonneg _
            exact mul_nonneg (Real.rpow_nonneg hs0.le _) (mul_nonneg (mul_nonneg (mul_nonneg hC_nn
              (pow_nonneg (norm_nonneg _) _)) (norm_nonneg _)) (Real.exp_pos _).le)
          rw [← ofReal_integral_eq_lintegral_ofReal h_ray_eq.1 h_ray_nn, h_ray_eq.2]
        have h_ae_x : (fun x : E ↦ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (domL (t, x))) =ᵐ[volume]
            fun x : E ↦ ENNReal.ofReal (C * Real.Gamma β.re * π ^ (-β.re) *
              (‖x‖ ^ (-(d : ℝ) / 2) * ‖⇑f x‖)) := by
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with x hx
          exact h_inner_lt x hx
        rw [lintegral_congr_ae h_ae_x]
        have hl1_scaled : Integrable (fun x : E ↦ C * Real.Gamma β.re * π ^ (-β.re) *
            (‖x‖ ^ (-(d : ℝ) / 2) * ‖⇑f x‖)) volume := hl1.const_mul _
        have h_fin := hl1_scaled.hasFiniteIntegral
        have h_pos_coef : 0 ≤ C * Real.Gamma β.re * π ^ (-β.re) :=
          mul_nonneg (mul_nonneg (norm_nonneg _) (Real.Gamma_pos_of_pos hβ_re).le)
            (Real.rpow_nonneg Real.pi_pos.le _)
        rwa [HasFiniteIntegral, lintegral_congr_ae (ae_of_all _ fun x ↦
          Real.eNorm_eq_ofReal (mul_nonneg h_pos_coef
            (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _))))] at h_fin
      refine h_domL_int.mono' hm_FL ?_
      have h_fst_pos : ∀ᵐ p : ℝ × E ∂((volume.restrict (Ioi (0 : ℝ))).prod volume), 0 < p.1 :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [h_fst_pos] with p hp_pos
      dsimp only [F_L, domL]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I,
        one_pow, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos,
        Complex.norm_cpow_eq_rpow_re_of_pos hp_pos,
        show (α - 1).re = α.re - 1 by simp,
        show (-(((m : ℂ) + (d : ℂ) / 2))).re = -((m : ℝ) + (d : ℝ) / 2) by simp,
        show -((π / p.1 : ℝ) : ℂ) * (‖p.2‖ ^ 2 : ℝ) = (((-(π / p.1 * ‖p.2‖ ^ 2) : ℝ) : ℂ)) by
          push_cast; ring,
        Complex.norm_exp, Complex.ofReal_re]
      have h_exp_eq : p.1 ^ (α.re - 1) * p.1 ^ (-((m : ℝ) + (d : ℝ) / 2)) = p.1 ^ (-β.re - 1) := by
        rw [← Real.rpow_add hp_pos]
        congr 1
        have hα_val : α.re = ((d : ℝ) / 2 + (m : ℝ)) / 2 := by simp [α]
        have hβ_val : β.re = ((d : ℝ) / 2 + (m : ℝ)) / 2 := by simp [β]
        rw [hα_val, hβ_val]; ring
      calc p.1 ^ (α.re - 1) * (‖⇑f p.2‖ * (p.1 ^ (-((m : ℝ) + (d : ℝ) / 2)) *
            ‖(MvPolynomial.eval p.2 P : ℂ)‖ * Real.exp (-(π / p.1 * ‖p.2‖ ^ 2))))
          = (p.1 ^ (α.re - 1) * p.1 ^ (-((m : ℝ) + (d : ℝ) / 2))) *
              (‖(MvPolynomial.eval p.2 P : ℂ)‖ * ‖⇑f p.2‖ * Real.exp (-(π / p.1 * ‖p.2‖ ^ 2))) := by
            ring
        _ = p.1 ^ (-β.re - 1) * (‖(MvPolynomial.eval p.2 P : ℂ)‖ * ‖⇑f p.2‖ *
              Real.exp (-(π / p.1 * ‖p.2‖ ^ 2))) := by rw [h_exp_eq]
        _ ≤ p.1 ^ (-β.re - 1) * (C * ‖p.2‖ ^ m * ‖⇑f p.2‖ * Real.exp (-(π / p.1 * ‖p.2‖ ^ 2))) := by
            gcongr; exact hP_bd p.2
    have h_FL_eq_FR :
        (∫ p : ℝ × E, F_L p ∂((volume.restrict (Ioi (0 : ℝ))).prod volume)) =
          ∫ p : ℝ × E, F_R p ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      rw [integral_prod _ h_L_int, integral_prod _ h_R_int]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      have hPt := h_parseval_t t ht
      have h_L_slice : (∫ x : E, F_L (t, x)) =
          (t : ℂ) ^ (α - 1) * ∫ x : E, ⇑f x * 𝓕 (SchwartzMap.harmonicGaussian P ht) x := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [F_L]; rw [SchwartzMap.fourier_harmonic_mul_gaussian hP ht x]
      have h_R_slice : (∫ ξ : E, F_R (t, ξ)) =
          (t : ℂ) ^ (α - 1) *
            ∫ ξ : E, ⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ *
              SchwartzMap.harmonicGaussian P ht ξ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
        dsimp only [F_R]; rw [SchwartzMap.harmonicGaussian_apply]
      rw [h_L_slice, h_R_slice, hPt]
    rw [integral_prod_symm _ h_R_int, integral_prod_symm _ h_L_int] at h_FL_eq_FR
    have h_R_inner :
        (fun ξ : E ↦ ∫ t in Ioi (0 : ℝ), F_R (t, ξ)) =ᵐ[volume]
          fun ξ : E ↦
            (π : ℂ) ^ (-α) * Complex.Gamma α * ⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ *
              (MvPolynomial.eval ξ P : ℂ) * (‖ξ‖ : ℂ) ^ (-2 * α) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with ξ hξ
      let c : ℝ := π * ‖ξ‖ ^ 2
      have hnpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hc : 0 < c := mul_pos Real.pi_pos (pow_pos hnpos 2)
      have hGc := (hGamma_c c hc α hα_re).2
      have h_pull : (∫ t in Ioi (0 : ℝ), F_R (t, ξ)) =
          (⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ * (MvPolynomial.eval ξ P : ℂ)) *
            ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) * Complex.exp (-((c : ℂ) * (t : ℂ))) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        dsimp only [F_R, c]; push_cast; ring_nf
      rw [h_pull, hGc]
      have h_cpow_c : (c : ℂ) ^ (-α) = (π : ℂ) ^ (-α) * (‖ξ‖ : ℂ) ^ (-2 * α) := by
        dsimp only [c]
        rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le (sq_nonneg ‖ξ‖)]
        congr 1
        have h_pow2 : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ^ (-α) = (‖ξ‖ : ℂ) ^ (-2 * α) := by
          rw [sq ‖ξ‖, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hnpos.le hnpos.le,
            ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hnpos.ne')]
          congr 1; ring
        exact h_pow2
      rw [h_cpow_c]; ring
    have h_L_inner :
        (fun x : E ↦ ∫ t in Ioi (0 : ℝ), F_L (t, x)) =ᵐ[volume]
          fun x : E ↦
            (-Complex.I) ^ m * (π : ℂ) ^ (-β) * Complex.Gamma β * ⇑f x *
              (MvPolynomial.eval x P : ℂ) * (‖x‖ : ℂ) ^ (-2 * β) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with x hx
      let c : ℝ := π * ‖x‖ ^ 2
      have hnpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hc : 0 < c := mul_pos Real.pi_pos (pow_pos hnpos 2)
      have hGc := (hGamma_c c hc β hβ_re).2
      have h_pull : (∫ t in Ioi (0 : ℝ), F_L (t, x)) =
          ((-Complex.I) ^ m * ⇑f x * (MvPolynomial.eval x P : ℂ)) *
            ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-β - 1) * Complex.exp (-((c : ℂ) / (t : ℂ))) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
        have hexp_t : (t : ℂ) ^ (α - 1) * (t : ℂ) ^ (-(((m : ℂ) + (d : ℂ) / 2))) =
            (t : ℂ) ^ (-β - 1) := by
          rw [← Complex.cpow_add _ _ ht_ne]; congr 1; dsimp [α, β]; ring
        dsimp only [F_L, c]
        calc (t : ℂ) ^ (α - 1) *
              (⇑f x * ((-Complex.I) ^ m * (t : ℂ) ^ (-(((m : ℂ) + (d : ℂ) / 2))) *
                (MvPolynomial.eval x P : ℂ) *
                Complex.exp (-((π / t : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ))))
            = ((-Complex.I) ^ m * ⇑f x * (MvPolynomial.eval x P : ℂ)) *
                (((t : ℂ) ^ (α - 1) * (t : ℂ) ^ (-(((m : ℂ) + (d : ℂ) / 2)))) *
                  Complex.exp (-((π / t : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ))) := by ring
          _ = ((-Complex.I) ^ m * ⇑f x * (MvPolynomial.eval x P : ℂ)) *
                ((t : ℂ) ^ (-β - 1) * Complex.exp (-(((π * ‖x‖ ^ 2 : ℝ) : ℂ) / (t : ℂ)))) := by
              rw [hexp_t]; push_cast; ring_nf
      have h_inv_t : (∫ t in Ioi (0 : ℝ),
            (t : ℂ) ^ (-β - 1) * Complex.exp (-((c : ℂ) / (t : ℂ)))) =
          ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (β - 1) * Complex.exp (-((c : ℂ) * (s : ℂ))) := by
        have himage : (fun s : ℝ ↦ s⁻¹) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
          ext y; simp only [mem_image, mem_Ioi]; constructor
          · rintro ⟨s, hs, rfl⟩; exact inv_pos.mpr hs
          · intro hy; exact ⟨y⁻¹, inv_pos.mpr hy, inv_inv y⟩
        conv_lhs => rw [← himage]
        have hderiv : ∀ s ∈ Ioi (0 : ℝ),
            HasDerivWithinAt (fun s : ℝ ↦ s⁻¹) (-(s ^ 2)⁻¹) (Ioi (0 : ℝ)) s :=
          fun s (hs : 0 < s) ↦ (hasDerivAt_inv hs.ne').hasDerivWithinAt
        have hinj : Set.InjOn (fun s : ℝ ↦ s⁻¹) (Ioi (0 : ℝ)) :=
          fun s₁ _ s₂ _ h ↦ inv_injective h
        rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
        refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
        have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
        have hinv_s : ((s : ℂ)⁻¹) ^ (-β - 1) = (s : ℂ) ^ (β + 1) := by
          rw [Complex.cpow_def_of_ne_zero (inv_ne_zero hs_ne), Complex.cpow_def_of_ne_zero hs_ne,
            Complex.log_inv _
              (by rw [Complex.arg_ofReal_of_nonneg hs.le]; exact Real.pi_ne_zero.symm)]
          congr 1; ring
        rw [abs_neg, abs_of_pos (inv_pos.mpr (pow_pos hs 2)), Complex.real_smul,
          Complex.ofReal_inv, Complex.ofReal_inv, div_inv_eq_mul, hinv_s,
          Complex.ofReal_pow, ← Complex.cpow_natCast (s : ℂ) 2, ← Complex.cpow_neg,
          ← mul_assoc, ← Complex.cpow_add _ _ hs_ne]
        congr 1; congr 1; ring
      rw [h_pull, h_inv_t, hGc]
      have h_cpow_c : (c : ℂ) ^ (-β) = (π : ℂ) ^ (-β) * (‖x‖ : ℂ) ^ (-2 * β) := by
        dsimp only [c]
        rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le (sq_nonneg ‖x‖)]
        congr 1
        have h_pow2 : ((‖x‖ ^ 2 : ℝ) : ℂ) ^ (-β) = (‖x‖ : ℂ) ^ (-2 * β) := by
          rw [sq ‖x‖, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hnpos.le hnpos.le,
            ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hnpos.ne')]
          congr 1; ring
        exact h_pow2
      rw [h_cpow_c]; ring
    have h_logpolar_eval (k : E → ℂ) (s_sign : ℝ) :
        let γ : ℂ := ((d : ℂ) / 2 + (m : ℂ) + s_sign * Complex.I * (τ : ℂ)) / 2
        Integrable (fun x : E ↦ k x * (MvPolynomial.eval x P : ℂ) * (‖x‖ : ℂ) ^ (-2 * γ)) volume →
          (∫ x : E, k x * (MvPolynomial.eval x P : ℂ) * (‖x‖ : ℂ) ^ (-2 * γ)) =
            mellinL1 (radialMode hd k ι) (s_sign * τ) := by
      intro γ hk_int
      have : Nontrivial E := ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0,
        fun h ↦ by simpa using congrArg (fun v : E ↦ v ⟨0, by omega⟩) h⟩⟩
      rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hk_int]
      have hsub := (integral_comp_exp (fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1) •
          ∫ θ : sphere (0 : E) 1, k (r • (θ : E)) * (MvPolynomial.eval (r • (θ : E)) P : ℂ) *
            (‖r • (θ : E)‖ : ℂ) ^ (-2 * γ) ∂σ)).symm
      rw [hsub, mellinL1_apply]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      have hexp : 0 < Real.exp u := Real.exp_pos u
      have hexp_ne : (Real.exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hexp.ne'
      have hfin : Module.finrank ℝ E = d := by simp [E]
      rw [Complex.real_smul, Complex.real_smul, hfin, radialMode_apply, ← integral_mul_const]
      have hinner_eq : (∫ θ : sphere (0 : E) 1, k (Real.exp u • (θ : E)) *
            (MvPolynomial.eval (Real.exp u • (θ : E)) P : ℂ) *
            (‖Real.exp u • (θ : E)‖ : ℂ) ^ (-2 * γ) ∂σ) =
          (Real.exp u : ℂ) ^ ((m : ℂ) - 2 * γ) *
            ∫ θ : sphere (0 : E) 1, k (Real.exp u • (θ : E)) * (Y θ : ℂ) ∂σ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
        dsimp only
        rw [h_eval_Y, Complex.ofReal_mul, Complex.ofReal_pow, norm_smul, norm_eq_of_mem_sphere θ,
          mul_one, Real.norm_of_nonneg hexp.le, ← Complex.cpow_natCast (Real.exp u : ℂ) m]
        calc k (Real.exp u • (θ : E)) * ((Real.exp u : ℂ) ^ (m : ℂ) * (Y θ : ℂ)) *
              (Real.exp u : ℂ) ^ (-2 * γ)
            = ((Real.exp u : ℂ) ^ (m : ℂ) * (Real.exp u : ℂ) ^ (-2 * γ)) *
                (k (Real.exp u • (θ : E)) * (Y θ : ℂ)) := by ring
          _ = (Real.exp u : ℂ) ^ ((m : ℂ) - 2 * γ) *
                (k (Real.exp u • (θ : E)) * (Y θ : ℂ)) := by
              rw [← Complex.cpow_add _ _ hexp_ne]; congr 2; ring
      have houter_pull : (∫ θ : sphere (0 : E) 1,
            logPolarLift k u θ * (Y θ : ℂ) *
              Complex.exp (-Complex.I * ((s_sign * τ : ℝ) : ℂ) * (u : ℂ)) ∂σ) =
          (Real.exp (((d : ℝ) / 2) * u) : ℂ) *
              Complex.exp (-Complex.I * ((s_sign * τ : ℝ) : ℂ) * (u : ℂ)) *
            ∫ θ : sphere (0 : E) 1, k (Real.exp u • (θ : E)) * (Y θ : ℂ) ∂σ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
        dsimp only
        rw [logPolarLift_apply]; ring
      rw [hinner_eq, houter_pull]
      have hpow_lhs : ((Real.exp u * Real.exp u ^ (d - 1) : ℝ) : ℂ) *
          (Real.exp u : ℂ) ^ ((m : ℂ) - 2 * γ) =
          (Real.exp (((d : ℝ) / 2) * u) : ℂ) *
            Complex.exp (-Complex.I * ((s_sign * τ : ℝ) : ℂ) * (u : ℂ)) := by
        rw [← pow_succ', Nat.sub_add_cancel hd, Complex.ofReal_pow,
          ← Complex.cpow_natCast (Real.exp u : ℂ) d, ← Complex.cpow_add _ _ hexp_ne,
          Complex.cpow_def_of_ne_zero hexp_ne, ← Complex.ofReal_log hexp.le, Real.log_exp,
          Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; dsimp [γ]; push_cast; ring
      rw [← mul_assoc, ← Complex.ofReal_mul, ← mul_assoc, hpow_lhs]
    have h_R_int_x : Integrable (fun ξ : E ↦
          (π : ℂ) ^ (-α) * Complex.Gamma α * ⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ *
            (MvPolynomial.eval ξ P : ℂ) * (‖ξ‖ : ℂ) ^ (-2 * α)) volume := by
      refine (h_l1_norm_rpow (Lp.memLp (𝓕 f)) hFf_log2 |>.const_mul
        (‖(π : ℂ) ^ (-α) * Complex.Gamma α‖ * C)).mono' ?_ ?_
      · exact ((Lp.aestronglyMeasurable (𝓕 f)).const_mul _ |>.mul
          hP_c.aestronglyMeasurable).mul
          (((Complex.continuous_ofReal.comp continuous_norm).measurable.pow_const
            _).aestronglyMeasurable)
      · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with ξ hξ
        have hnpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
        have hre_2a : (-2 * α).re = -(d : ℝ) / 2 - m := by
          have h : α.re = ((d : ℝ) / 2 + (m : ℝ)) / 2 := by simp [α]
          rw [show (-2 * α).re = -2 * α.re by simp, h]; ring
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hnpos, hre_2a]
        calc ‖(π : ℂ) ^ (-α) * Complex.Gamma α‖ * ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ *
              ‖(MvPolynomial.eval ξ P : ℂ)‖ * ‖ξ‖ ^ (-(d : ℝ) / 2 - m)
            ≤ (‖(π : ℂ) ^ (-α) * Complex.Gamma α‖ * ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖) *
                (C * ‖ξ‖ ^ m) * ‖ξ‖ ^ (-(d : ℝ) / 2 - m) := by
              gcongr; exact hP_bd ξ
          _ = ‖(π : ℂ) ^ (-α) * Complex.Gamma α‖ * C *
                ((‖ξ‖ ^ m * ‖ξ‖ ^ (-(d : ℝ) / 2 - m)) *
                  ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖) := by ring
          _ = ‖(π : ℂ) ^ (-α) * Complex.Gamma α‖ * C *
                (‖ξ‖ ^ (-(d : ℝ) / 2) * ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖) := by
              congr 2; rw [← Real.rpow_natCast ‖ξ‖ m, ← Real.rpow_add hnpos]; congr 1; ring
    have h_L_int_x : Integrable (fun x : E ↦
          (-Complex.I) ^ m * (π : ℂ) ^ (-β) * Complex.Gamma β * ⇑f x *
            (MvPolynomial.eval x P : ℂ) * (‖x‖ : ℂ) ^ (-2 * β)) volume := by
      refine (h_l1_norm_rpow (Lp.memLp f) hf_log2 |>.const_mul
        (‖(-Complex.I) ^ m * (π : ℂ) ^ (-β) * Complex.Gamma β‖ * C)).mono' ?_ ?_
      · exact ((Lp.aestronglyMeasurable f).const_mul _ |>.mul
          hP_c.aestronglyMeasurable).mul
          (((Complex.continuous_ofReal.comp continuous_norm).measurable.pow_const
            _).aestronglyMeasurable)
      · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with x hx
        have hnpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hre_2b : (-2 * β).re = -(d : ℝ) / 2 - m := by
          have h : β.re = ((d : ℝ) / 2 + (m : ℝ)) / 2 := by simp [β]
          rw [show (-2 * β).re = -2 * β.re by simp, h]; ring
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hnpos, hre_2b]
        calc ‖(-Complex.I) ^ m * (π : ℂ) ^ (-β) * Complex.Gamma β‖ * ‖⇑f x‖ *
              ‖(MvPolynomial.eval x P : ℂ)‖ * ‖x‖ ^ (-(d : ℝ) / 2 - m)
            ≤ (‖(-Complex.I) ^ m * (π : ℂ) ^ (-β) * Complex.Gamma β‖ * ‖⇑f x‖) *
                (C * ‖x‖ ^ m) * ‖x‖ ^ (-(d : ℝ) / 2 - m) := by
              gcongr; exact hP_bd x
          _ = ‖(-Complex.I) ^ m * (π : ℂ) ^ (-β) * Complex.Gamma β‖ * C *
                ((‖x‖ ^ m * ‖x‖ ^ (-(d : ℝ) / 2 - m)) * ‖⇑f x‖) := by ring
          _ = ‖(-Complex.I) ^ m * (π : ℂ) ^ (-β) * Complex.Gamma β‖ * C *
                (‖x‖ ^ (-(d : ℝ) / 2) * ‖⇑f x‖) := by
              congr 2; rw [← Real.rpow_natCast ‖x‖ m, ← Real.rpow_add hnpos]; congr 1; ring
    have h_R_int_k : Integrable (fun ξ : E ↦
          ⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ *
            (MvPolynomial.eval ξ P : ℂ) * (‖ξ‖ : ℂ) ^ (-2 * α)) volume := by
      have h_eq : (fun ξ : E ↦ ⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ *
            (MvPolynomial.eval ξ P : ℂ) * (‖ξ‖ : ℂ) ^ (-2 * α)) =
          fun ξ ↦ ((π : ℂ) ^ (-α) * Complex.Gamma α)⁻¹ *
            ((π : ℂ) ^ (-α) * Complex.Gamma α * ⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ *
              (MvPolynomial.eval ξ P : ℂ) * (‖ξ‖ : ℂ) ^ (-2 * α)) := by
        ext ξ
        have hpi_ne : (π : ℂ) ^ (-α) ≠ 0 := by
          rw [Complex.cpow_ne_zero_iff]; exact Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        field_simp [mul_ne_zero hpi_ne hG_ne]
      rw [h_eq]; exact h_R_int_x.const_mul _
    have h_L_int_k : Integrable (fun x : E ↦
          ⇑f x * (MvPolynomial.eval x P : ℂ) * (‖x‖ : ℂ) ^ (-2 * β)) volume := by
      have h_eq : (fun x : E ↦ ⇑f x * (MvPolynomial.eval x P : ℂ) * (‖x‖ : ℂ) ^ (-2 * β)) =
          fun x ↦ ((-Complex.I) ^ m * (π : ℂ) ^ (-β) * Complex.Gamma β)⁻¹ *
            ((-Complex.I) ^ m * (π : ℂ) ^ (-β) * Complex.Gamma β * ⇑f x *
              (MvPolynomial.eval x P : ℂ) * (‖x‖ : ℂ) ^ (-2 * β)) := by
        ext x
        have hpi_ne : (π : ℂ) ^ (-β) ≠ 0 := by
          rw [Complex.cpow_ne_zero_iff]; exact Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        have hGb_ne : Complex.Gamma β ≠ 0 := Complex.Gamma_ne_zero (Complex.nonpole_of_re_pos hβ_re)
        have hI_ne : (-Complex.I) ^ m ≠ 0 := pow_ne_zero m (neg_ne_zero.mpr Complex.I_ne_zero)
        field_simp [hpi_ne, hGb_ne, hI_ne]
      rw [h_eq]; exact h_L_int_x.const_mul _
    have h_R_lp := h_logpolar_eval (fun ξ ↦ ⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ) (-1) (by
      have hγ : ((d : ℂ) / 2 + (m : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I * (τ : ℂ)) / 2 = α := by
        dsimp [α]; push_cast; ring
      refine h_R_int_k.congr (ae_of_all _ fun ξ ↦ ?_)
      dsimp only
      rw [hγ])
    have h_L_lp := h_logpolar_eval (fun x ↦ ⇑f x) 1 (by
      have hγ : ((d : ℂ) / 2 + (m : ℂ) + ((1 : ℝ) : ℂ) * Complex.I * (τ : ℂ)) / 2 = β := by
        dsimp [β]; ring
      refine h_L_int_k.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [hγ])
    have h_R_val : (∫ ξ : E, (π : ℂ) ^ (-α) * Complex.Gamma α *
            ⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ *
            (MvPolynomial.eval ξ P : ℂ) * (‖ξ‖ : ℂ) ^ (-2 * α)) =
        (π : ℂ) ^ (-α) * Complex.Gamma α *
          mellinL1 (radialMode hd (fun ξ ↦ ⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ) ι) (-τ) := by
      have hγ : ((d : ℂ) / 2 + (m : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I * (τ : ℂ)) / 2 = α := by
        dsimp [α]; push_cast; ring
      have h_lp' : (∫ ξ : E, ⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ *
            (MvPolynomial.eval ξ P : ℂ) * (‖ξ‖ : ℂ) ^ (-2 * α)) =
          mellinL1 (radialMode hd (fun ξ ↦ ⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ) ι) (-τ) := by
        have h0 := h_R_lp
        simp only [neg_one_mul] at h0
        simpa only [hγ] using h0
      rw [← h_lp', ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); ring
    have h_L_val : (∫ x : E, (-Complex.I) ^ m * (π : ℂ) ^ (-β) * Complex.Gamma β * ⇑f x *
            (MvPolynomial.eval x P : ℂ) * (‖x‖ : ℂ) ^ (-2 * β)) =
        (-Complex.I) ^ m * (π : ℂ) ^ (-β) * Complex.Gamma β *
          mellinL1 (radialMode hd (fun x ↦ ⇑f x) ι) τ := by
      have hγ : ((d : ℂ) / 2 + (m : ℂ) + ((1 : ℝ) : ℂ) * Complex.I * (τ : ℂ)) / 2 = β := by
        dsimp [β]; ring
      have h_lp' : (∫ x : E, ⇑f x * (MvPolynomial.eval x P : ℂ) * (‖x‖ : ℂ) ^ (-2 * β)) =
          mellinL1 (radialMode hd (fun x ↦ ⇑f x) ι) τ := by
        have h0 := h_L_lp
        simp only [one_mul] at h0
        simpa only [hγ] using h0
      rw [← h_lp', ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); ring
    rw [integral_congr_ae h_R_inner, integral_congr_ae h_L_inner, h_R_val, h_L_val] at h_FL_eq_FR
    have hpi_ne : (π : ℂ) ^ (-α) ≠ 0 := by
      rw [Complex.cpow_ne_zero_iff]; exact Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    apply mul_left_cancel₀ (mul_ne_zero hpi_ne hG_ne)
    rw [← h_FL_eq_FR]
    have h_pi_ratio : (π : ℂ) ^ (-α) * (π : ℂ) ^ (-Complex.I * (τ : ℂ)) = (π : ℂ) ^ (-β) := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
      congr 1; dsimp [α, β]; ring
    have h_cancel : (π : ℂ) ^ (-α) * Complex.Gamma α *
          (becknerPhaseDim d m τ * mellinL1 (radialMode hd (fun x ↦ ⇑f x) ι) τ) =
        (-Complex.I) ^ m * (π : ℂ) ^ (-β) * Complex.Gamma β *
          mellinL1 (radialMode hd (fun x ↦ ⇑f x) ι) τ := by
      rw [becknerPhaseDim_def, ← mul_assoc, ← mul_div_assoc', ← h_pi_ratio]
      have hden : Complex.Gamma (((d : ℂ) / 2 + (m : ℂ) - Complex.I * (τ : ℂ)) / 2) =
          Complex.Gamma α := rfl
      have hnum : Complex.Gamma (((d : ℂ) / 2 + (m : ℂ) + Complex.I * (τ : ℂ)) / 2) =
          Complex.Gamma β := rfl
      rw [hden, hnum]
      field_simp [hG_ne]
    exact h_cancel.symm
  exact ae_of_all _ h_test

end GeneralIntertwine

/-! ### Section 5: Public $d$-dimensional Beckner uncertainty theorems ($L^2$, Bochner–Plancherel,
Schwartz) -/

section PublicTheorems

/-- **Beckner's (1995) sharp $d$-dimensional logarithmic uncertainty principle on $L^2$** (digamma
form, Mathlib `𝓕` normalization): for every `d ≥ 1` and every `f ∈ L²(ℝᵈ, ℂ)` such that
`x ↦ (log ‖x‖)² ‖f x‖²` and `ξ ↦ (log ‖ξ‖)² ‖𝓕 f ξ‖²` are integrable,
`((Complex.digamma (d / 4)).re - log π) * ∫ ‖f‖² ≤ ∫ log ‖x‖ ‖f x‖² + ∫ log ‖ξ‖ ‖𝓕 f ξ‖²`. -/
theorem beckner_logarithmic_uncertainty_L2_digamma {d : ℕ} (hd : 1 ≤ d)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hf_log2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.log ‖x‖ ^ 2 * ‖f x‖ ^ 2) volume)
    (hFf_log2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      Real.log ‖ξ‖ ^ 2 * ‖(𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ‖ ^ 2)
      volume) :
    ((Complex.digamma ((d : ℂ) / 4)).re - Real.log π) *
        (∫ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ^ 2) ≤
      (∫ x : EuclideanSpace ℝ (Fin d), Real.log ‖x‖ * ‖f x‖ ^ 2) +
        (∫ ξ : EuclideanSpace ℝ (Fin d),
          Real.log ‖ξ‖ * ‖(𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ‖ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let I := Σ m : ℕ,
    Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin d) m))
  have hsq := parseval_radialMode_nonneg hd (w := fun _ ↦ (1 : ℝ)) measurable_const
    (fun _ ↦ zero_le_one) (Lp.aestronglyMeasurable f)
    (by simpa using (Lp.memLp f).integrable_norm_pow two_ne_zero)
  have hlog_f := radialMode_log_eq_sum hd (Lp.memLp f) hf_log2
  have hlog_Ff := radialMode_log_eq_sum hd (Lp.memLp (𝓕 f)) hFf_log2
  have hmode (ι : I) :
      ((Complex.digamma ((d : ℂ) / 4)).re - Real.log π) *
          (∫ u : ℝ, 1 * ‖radialMode hd (fun x ↦ ⇑f x) ι u‖ ^ 2) ≤
        (∫ u : ℝ, u * ‖radialMode hd (fun x ↦ ⇑f x) ι u‖ ^ 2) +
          (∫ u : ℝ, u *
            ‖radialMode hd (fun ξ ↦ ⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ) ι u‖ ^ 2) := by
    have h1 : (∫ u : ℝ, 1 * ‖radialMode hd (fun x ↦ ⇑f x) ι u‖ ^ 2) =
        ∫ u : ℝ, ‖radialMode hd (fun x ↦ ⇑f x) ι u‖ ^ 2 := by simp
    rw [h1]
    have hg₁ := memLp_radialMode_weighted hd (w := fun _ ↦ (1 : ℝ)) measurable_const
      (Lp.aestronglyMeasurable f) (by simpa using (Lp.memLp f).integrable_norm_pow two_ne_zero) ι
    have hug₁ := memLp_radialMode_weighted hd (w := id) measurable_id
      (Lp.aestronglyMeasurable f) hf_log2 ι
    have hg₂ := memLp_radialMode_weighted hd (w := fun _ ↦ (1 : ℝ)) measurable_const
      (Lp.aestronglyMeasurable (𝓕 f))
      (by simpa using (Lp.memLp (𝓕 f)).integrable_norm_pow two_ne_zero) ι
    have hug₂ := memLp_radialMode_weighted hd (w := id) measurable_id
      (Lp.aestronglyMeasurable (𝓕 f)) hFf_log2 ι
    exact beckner_mode_L2_le hd ι.1 (by simpa using hg₁) (by simpa using hug₁)
      (by simpa using hg₂) (by simpa using hug₂)
      (radialMode_mellin_intertwine hd ι f hf_log2 hFf_log2)
  have hsq_eq : (∫ x : E, ‖f x‖ ^ 2) = ∫ x : E, 1 * ‖f x‖ ^ 2 := by simp
  rw [hsq_eq, ← hsq.2, ← hlog_f.2, ← hlog_Ff.2, ← tsum_mul_left, ← hlog_f.1.tsum_add hlog_Ff.1]
  exact (hsq.1.mul_left _).tsum_le_tsum hmode (hlog_f.1.add hlog_Ff.1)

/-- **Beckner's (1995) sharp $d$-dimensional logarithmic uncertainty principle on $L^2$**
(real `Gamma` derivative form, Mathlib `𝓕` normalization): for `d ≥ 1`,
`(deriv Real.Gamma (d / 4) / Real.Gamma (d / 4) - log π) * ∫ ‖f‖² ≤
  ∫ log ‖x‖ ‖f x‖² + ∫ log ‖ξ‖ ‖𝓕 f ξ‖²`. -/
theorem beckner_logarithmic_uncertainty_L2 {d : ℕ} (hd : 1 ≤ d)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hf_log2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.log ‖x‖ ^ 2 * ‖f x‖ ^ 2) volume)
    (hFf_log2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      Real.log ‖ξ‖ ^ 2 * ‖(𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ‖ ^ 2)
      volume) :
    (deriv Real.Gamma ((d : ℝ) / 4) / Real.Gamma ((d : ℝ) / 4) - Real.log π) *
        (∫ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ^ 2) ≤
      (∫ x : EuclideanSpace ℝ (Fin d), Real.log ‖x‖ * ‖f x‖ ^ 2) +
        (∫ ξ : EuclideanSpace ℝ (Fin d),
          Real.log ‖ξ‖ * ‖(𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ‖ ^ 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) / 4 := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega); positivity
  rw [Real.deriv_Gamma_div_Gamma_eq_re_digamma hd_pos]
  have hcast : (((d : ℝ) / 4 : ℝ) : ℂ) = (d : ℂ) / 4 := by push_cast; ring
  rw [hcast]
  exact beckner_logarithmic_uncertainty_L2_digamma hd f hf_log2 hFf_log2

/-- **Beckner's (1995) sharp $d$-dimensional logarithmic uncertainty principle on $L^2$ for the
angular-frequency Bochner–Plancherel transform** `Lp.bochnerPlancherelEquiv` (digamma form):
`((Complex.digamma (d / 4)).re + log 2) * ∫ ‖f‖² ≤
  ∫ log ‖x‖ ‖f x‖² + ∫ log ‖ξ‖ ‖Lp.bochnerPlancherelEquiv _ _ f ξ‖²`. -/
theorem beckner_logarithmic_uncertainty_bochnerPlancherel_digamma {d : ℕ} (hd : 1 ≤ d)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hf_log2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.log ‖x‖ ^ 2 * ‖f x‖ ^ 2) volume)
    (hBf_log2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      Real.log ‖ξ‖ ^ 2 *
        ‖(Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) ℂ f :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ‖ ^ 2) volume) :
    ((Complex.digamma ((d : ℂ) / 4)).re + Real.log 2) *
        (∫ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ^ 2) ≤
      (∫ x : EuclideanSpace ℝ (Fin d), Real.log ‖x‖ * ‖f x‖ ^ 2) +
        (∫ ξ : EuclideanSpace ℝ (Fin d), Real.log ‖ξ‖ *
          ‖(Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) ℂ f :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ‖ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let Bf := Lp.bochnerPlancherelEquiv E ℂ f
  let Ff : Lp ℂ 2 (volume : Measure E) := 𝓕 f
  have h_ae : (⇑Bf : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ ((2 * π)⁻¹ ^ ((d : ℝ) / 2) : ℝ) • ⇑Ff ((2 * π)⁻¹ • ξ) := by
    have h1 := Lp.coeFn_dilateLinearIsometryEquiv (2 * π)⁻¹
      (show (2 * π)⁻¹ ≠ (0 : ℝ) by positivity) (Lp.fourierTransformₗᵢ E ℂ f)
    refine h1.mono fun ξ hξ ↦ ?_
    have hfin : Module.finrank ℝ E = d := by simp [E]
    have h_abs : |(2 * π)⁻¹| = (2 * π)⁻¹ := abs_of_pos (by positivity)
    have hBf_eq : Bf = (Lp.dilateLinearIsometryEquiv E ℂ (2 * π)⁻¹
        (show (2 * π)⁻¹ ≠ (0 : ℝ) by positivity)) (Lp.fourierTransformₗᵢ E ℂ f) := by
      simp only [Bf, Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
    rw [hBf_eq, hξ, hfin, h_abs]
    rfl
  have h_ae_Ff : (⇑Ff : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ ((2 * π) ^ ((d : ℝ) / 2) : ℝ) • ⇑Bf ((2 * π) • ξ) := by
    have hqmp : QuasiMeasurePreserving (fun ξ : E ↦ (2 * π) • ξ) volume volume :=
      Measure.quasiMeasurePreserving_smul volume Real.two_pi_pos.ne'
    filter_upwards [hqmp.ae_eq_comp h_ae] with ξ hξ
    dsimp only [Function.comp_apply] at hξ
    rw [smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul] at hξ
    rw [hξ, smul_smul, Real.inv_rpow Real.two_pi_pos.le,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos Real.two_pi_pos _).ne', one_smul]
  have hFf_log2 : Integrable (fun ξ : E ↦ Real.log ‖ξ‖ ^ 2 * ‖⇑Ff ξ‖ ^ 2) volume := by
    have hm : AEStronglyMeasurable (fun ξ : E ↦ Real.log ‖ξ‖ ^ 2 * ‖⇑Ff ξ‖ ^ 2) volume :=
      ((Real.measurable_log.comp continuous_norm.measurable).pow_const 2).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable Ff).norm.pow 2)
    have hcomp_log : Integrable (fun ξ : E ↦
        Real.log ‖(2 * π) • ξ‖ ^ 2 * ‖⇑Bf ((2 * π) • ξ)‖ ^ 2) volume :=
      hBf_log2.comp_smul Real.two_pi_pos.ne'
    have hcomp_L2 : Integrable (fun ξ : E ↦ ‖⇑Bf ((2 * π) • ξ)‖ ^ 2) volume :=
      ((Lp.memLp Bf).integrable_norm_pow two_ne_zero).comp_smul Real.two_pi_pos.ne'
    have hscale_dom : Integrable (fun ξ : E ↦
        2 * (Real.log ‖(2 * π) • ξ‖ ^ 2 * ‖⇑Bf ((2 * π) • ξ)‖ ^ 2) +
          2 * Real.log (2 * π) ^ 2 * ‖⇑Bf ((2 * π) • ξ)‖ ^ 2) volume :=
      (hcomp_log.const_mul 2).add (hcomp_L2.const_mul _)
    refine (hscale_dom.const_mul ((2 * π) ^ d)).mono' hm ?_
    filter_upwards [h_ae_Ff] with ξ hξ
    have h_sq_pow : ((2 * π) ^ ((d : ℝ) / 2)) ^ 2 = (2 * π) ^ d := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul Real.two_pi_pos.le,
        show (d : ℝ) / 2 * ((2 : ℕ) : ℝ) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), hξ, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg Real.two_pi_pos.le _), mul_pow, h_sq_pow]
    have h_log_bd : Real.log ‖ξ‖ ^ 2 ≤
        2 * Real.log ‖(2 * π) • ξ‖ ^ 2 + 2 * Real.log (2 * π) ^ 2 := by
      rcases eq_or_ne ξ 0 with rfl | hξ0
      · simp only [norm_zero, Real.log_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, smul_zero, mul_zero, zero_add]
        positivity
      · have hnpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
        have h_eq : Real.log ‖(2 * π) • ξ‖ = Real.log (2 * π) + Real.log ‖ξ‖ := by
          rw [norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le,
            Real.log_mul Real.two_pi_pos.ne' hnpos.ne']
        have h_sub : Real.log ‖ξ‖ = Real.log ‖(2 * π) • ξ‖ - Real.log (2 * π) := by linarith
        rw [h_sub]
        nlinarith [sq_nonneg (Real.log ‖(2 * π) • ξ‖ + Real.log (2 * π))]
    calc Real.log ‖ξ‖ ^ 2 * ((2 * π) ^ d * ‖⇑Bf ((2 * π) • ξ)‖ ^ 2)
        = (2 * π) ^ d * (Real.log ‖ξ‖ ^ 2 * ‖⇑Bf ((2 * π) • ξ)‖ ^ 2) := by ring
      _ ≤ (2 * π) ^ d * ((2 * Real.log ‖(2 * π) • ξ‖ ^ 2 + 2 * Real.log (2 * π) ^ 2) *
            ‖⇑Bf ((2 * π) • ξ)‖ ^ 2) := by gcongr
      _ = (2 * π) ^ d * (2 * (Real.log ‖(2 * π) • ξ‖ ^ 2 * ‖⇑Bf ((2 * π) • ξ)‖ ^ 2) +
            2 * Real.log (2 * π) ^ 2 * ‖⇑Bf ((2 * π) • ξ)‖ ^ 2) := by ring
  have hFf_log_int : Integrable (fun ξ : E ↦ Real.log ‖ξ‖ * ‖⇑Ff ξ‖ ^ 2) volume := by
    refine ((Lp.memLp Ff).integrable_norm_pow two_ne_zero |>.add hFf_log2).mono'
      ((Real.measurable_log.comp continuous_norm.measurable).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable Ff).norm.pow 2)) (ae_of_all _ fun ξ ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    change |Real.log ‖ξ‖| * ‖⇑Ff ξ‖ ^ 2 ≤ ‖⇑Ff ξ‖ ^ 2 + Real.log ‖ξ‖ ^ 2 * ‖⇑Ff ξ‖ ^ 2
    nlinarith [sq_nonneg (|Real.log ‖ξ‖| - 1), sq_abs (Real.log ‖ξ‖), sq_nonneg ‖⇑Ff ξ‖]
  have hBf_log_int : Integrable (fun ξ : E ↦ Real.log ‖ξ‖ * ‖⇑Bf ξ‖ ^ 2) volume := by
    refine ((Lp.memLp Bf).integrable_norm_pow two_ne_zero |>.add hBf_log2).mono'
      ((Real.measurable_log.comp continuous_norm.measurable).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable Bf).norm.pow 2)) (ae_of_all _ fun ξ ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    change |Real.log ‖ξ‖| * ‖⇑Bf ξ‖ ^ 2 ≤ ‖⇑Bf ξ‖ ^ 2 + Real.log ‖ξ‖ ^ 2 * ‖⇑Bf ξ‖ ^ 2
    nlinarith [sq_nonneg (|Real.log ‖ξ‖| - 1), sq_abs (Real.log ‖ξ‖), sq_nonneg ‖⇑Bf ξ‖]
  have h_log_rel :
      (∫ ξ : E, Real.log ‖ξ‖ * ‖⇑Bf ξ‖ ^ 2) =
        (∫ ξ : E, Real.log ‖ξ‖ * ‖⇑Ff ξ‖ ^ 2) + Real.log (2 * π) * ∫ x : E, ‖⇑f x‖ ^ 2 := by
    have h_chg := Measure.integral_comp_smul (volume : Measure E)
      (fun η : E ↦ Real.log ‖η‖ * ‖⇑Bf η‖ ^ 2) (2 * π)
    have hfin : Module.finrank ℝ E = d := by simp [E]
    have h_abs : |((2 * π) ^ Module.finrank ℝ E)⁻¹| = ((2 * π) ^ d)⁻¹ := by
      rw [hfin, abs_of_pos (inv_pos.mpr (pow_pos Real.two_pi_pos d))]
    rw [h_abs, smul_eq_mul] at h_chg
    have h_split :
        (∫ ξ : E, Real.log ‖(2 * π) • ξ‖ * ‖⇑Bf ((2 * π) • ξ)‖ ^ 2) =
          ((2 * π) ^ d)⁻¹ * ((∫ ξ : E, Real.log ‖ξ‖ * ‖⇑Ff ξ‖ ^ 2) +
            Real.log (2 * π) * ∫ x : E, ‖⇑f x‖ ^ 2) := by
      have h_integrand : (fun ξ : E ↦ Real.log ‖(2 * π) • ξ‖ * ‖⇑Bf ((2 * π) • ξ)‖ ^ 2) =ᵐ[volume]
          fun ξ : E ↦ ((2 * π) ^ d)⁻¹ * (Real.log ‖ξ‖ * ‖⇑Ff ξ‖ ^ 2 +
            Real.log (2 * π) * ‖⇑Ff ξ‖ ^ 2) := by
        have : Nontrivial E := ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0,
          fun h ↦ by simpa using congrArg (fun v : E ↦ v ⟨0, by omega⟩) h⟩⟩
        filter_upwards [h_ae_Ff, compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with ξ hξ hξ0
        have hnpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
        have h_log_mul : Real.log ‖(2 * π) • ξ‖ = Real.log (2 * π) + Real.log ‖ξ‖ := by
          rw [norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le,
            Real.log_mul Real.two_pi_pos.ne' hnpos.ne']
        have h_sq_pow : ((2 * π) ^ ((d : ℝ) / 2)) ^ 2 = (2 * π) ^ d := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul Real.two_pi_pos.le,
            show (d : ℝ) / 2 * ((2 : ℕ) : ℝ) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]
        have h_sq_bf : ‖⇑Bf ((2 * π) • ξ)‖ ^ 2 = ((2 * π) ^ d)⁻¹ * ‖⇑Ff ξ‖ ^ 2 := by
          have h_ff_norm : ‖⇑Ff ξ‖ ^ 2 = (2 * π) ^ d * ‖⇑Bf ((2 * π) • ξ)‖ ^ 2 := by
            rw [hξ, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg Real.two_pi_pos.le _),
              mul_pow, h_sq_pow]
          have hnz : (2 * π) ^ d ≠ 0 := pow_ne_zero d Real.two_pi_pos.ne'
          rw [h_ff_norm, inv_mul_cancel_left₀ hnz]
        rw [h_log_mul, h_sq_bf]; ring
      rw [integral_congr_ae h_integrand, integral_const_mul,
        integral_add hFf_log_int ((Lp.memLp Ff).integrable_norm_pow two_ne_zero |>.const_mul _),
        integral_const_mul]
      have h_ff_l2 : ∫ ξ : E, ‖⇑Ff ξ‖ ^ 2 = ∫ x : E, ‖⇑f x‖ ^ 2 := by
        have h1 : ∫ ξ : E, ‖⇑Ff ξ‖ ^ 2 = ‖Ff‖ ^ 2 := Lp.integral_norm_sq_eq_norm_sq Ff
        have h2 : ∫ x : E, ‖⇑f x‖ ^ 2 = ‖f‖ ^ 2 := Lp.integral_norm_sq_eq_norm_sq f
        rw [h1, h2, Lp.norm_fourier_eq]
      rw [h_ff_l2]
    rw [h_split] at h_chg
    have hnz : ((2 * π) ^ d : ℝ)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero d Real.two_pi_pos.ne')
    exact mul_left_cancel₀ hnz h_chg.symm
  have hL2 := beckner_logarithmic_uncertainty_L2_digamma hd f hf_log2 hFf_log2
  have hlog2pi : Real.log (2 * π) = Real.log 2 + Real.log π :=
    Real.log_mul two_ne_zero Real.pi_ne_zero
  rw [h_log_rel, hlog2pi]
  linarith [hL2]

/-- **Beckner's (1995) sharp $d$-dimensional logarithmic uncertainty principle on $L^2$ for
`Lp.bochnerPlancherelEquiv`** (real `Gamma` derivative form): for `d ≥ 1`,
`(deriv Real.Gamma (d / 4) / Real.Gamma (d / 4) + log 2) * ∫ ‖f‖² ≤
  ∫ log ‖x‖ ‖f x‖² + ∫ log ‖ξ‖ ‖Lp.bochnerPlancherelEquiv _ _ f ξ‖²`. -/
theorem beckner_logarithmic_uncertainty_bochnerPlancherel {d : ℕ} (hd : 1 ≤ d)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hf_log2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.log ‖x‖ ^ 2 * ‖f x‖ ^ 2) volume)
    (hBf_log2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      Real.log ‖ξ‖ ^ 2 *
        ‖(Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) ℂ f :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ‖ ^ 2) volume) :
    (deriv Real.Gamma ((d : ℝ) / 4) / Real.Gamma ((d : ℝ) / 4) + Real.log 2) *
        (∫ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ^ 2) ≤
      (∫ x : EuclideanSpace ℝ (Fin d), Real.log ‖x‖ * ‖f x‖ ^ 2) +
        (∫ ξ : EuclideanSpace ℝ (Fin d), Real.log ‖ξ‖ *
          ‖(Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) ℂ f :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ‖ ^ 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) / 4 := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega); positivity
  rw [Real.deriv_Gamma_div_Gamma_eq_re_digamma hd_pos]
  have hcast : (((d : ℝ) / 4 : ℝ) : ℂ) = (d : ℂ) / 4 := by push_cast; ring
  rw [hcast]
  exact beckner_logarithmic_uncertainty_bochnerPlancherel_digamma hd f hf_log2 hBf_log2

end PublicTheorems

end MeasureTheory

end
