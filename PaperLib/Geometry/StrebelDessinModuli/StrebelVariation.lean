module

public import PaperLib.Geometry.StrebelDessinModuli.StrebelMaximizer
public import TauCeti.Analysis.Complex.Conformal.Biholomorph

import PaperLib.Geometry.StrebelDessinModuli.BeltramiLengthArea
import PaperLib.Geometry.StrebelDessinModuli.BeltramiVariation
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Topology.OpenPartialHomeomorph.SimplyConnected

/-!
# Strebel Variational Inequality for an Extremal Disc Packing

Derives the first-order variational inequality associated to an extremal disc packing
`Φ_* : AdmissibleDiscs A` (produced by `exists_maximizer_admissibleDiscs`) via pole-fixing
Beltrami variations (`exists_poleFixing_beltrami_family`) and the Ahlfors–Strebel length-area
inequality (`beltrami_length_area_bound`).

## Main declarations

* `TauCeti.RiemannSurface.exists_rational_variational_ineq_of_maximizer`: for a maximizer `Φ_*`
  of `strebelEnergy`, there exist simple-pole residues `α : A → ℂ` such that the rational
  function `R(z) = -∑_a (L_a / (2π))² / (z - a)² - ∑_a α_a / (z - a)` satisfies
  `LocallyIntegrableOn (q_ext - R) (A : Set ℂ)ᶜ` and `0 ≤ ∫ Re(μ₀ (q_ext - R))` for every
  smooth compactly supported `μ₀` on `(A : Set ℂ)ᶜ`.
-/

public noncomputable section

open Complex Metric MeasureTheory Set Filter Topology Function
open scoped Real ContDiff

namespace TauCeti.RiemannSurface

/-! ### 1. Elementary Calculus, Wirtinger Chain Rule, and Change-of-Variables Helpers -/

private theorem pi_ne_zero_C : (Real.pi : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

private theorem real_log_norm_one_add_bound {w : ℂ} (hw : ‖w‖ ≤ 4⁻¹) :
    |Real.log ‖1 + w‖ - w.re| ≤ 9 * ‖w‖ ^ 2 := by
  have hre_abs : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have hre_ge : -‖w‖ ≤ w.re := by linarith [neg_abs_le w.re, hre_abs]
  have hre_le : w.re ≤ ‖w‖ := (le_abs_self w.re).trans hre_abs
  set x : ℝ := 2 * w.re + ‖w‖ ^ 2
  have hsq : ‖1 + w‖ ^ 2 = 1 + x := by
    simp only [x, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im]
    ring
  have hx_ge : -(2⁻¹ : ℝ) ≤ x := by nlinarith [sq_nonneg ‖w‖]
  have h1x_pos : (0 : ℝ) < 1 + x := by linarith
  have hnorm_pos : 0 < ‖1 + w‖ := by
    by_contra h
    push Not at h
    have h0 : ‖1 + w‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [h0] at hsq
    nlinarith
  have hlog_eq : Real.log ‖1 + w‖ = 2⁻¹ * Real.log (1 + x) := by
    have hpow : Real.log (‖1 + w‖ ^ 2) = 2 * Real.log ‖1 + w‖ := by
      rw [Real.log_pow]; ring
    rw [hsq] at hpow
    linarith
  have hlog_le : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos h1x_pos
    linarith
  have hlog_ge : x - 2 * x ^ 2 ≤ Real.log (1 + x) := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x_pos)
    rw [Real.log_inv] at hinv
    have h1 : x / (1 + x) ≤ Real.log (1 + x) := by
      have heq : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [h1x_pos.ne']; ring
      linarith
    have h2 : x - 2 * x ^ 2 ≤ x / (1 + x) := by
      rw [le_div_iff₀ h1x_pos]
      have : (x - 2 * x ^ 2) * (1 + x) - x = -(x ^ 2) * (1 + 2 * x) := by ring
      nlinarith [sq_nonneg x]
    exact h2.trans h1
  have hx_sq : x ^ 2 ≤ 9 * ‖w‖ ^ 2 := by
    have habs : |x| ≤ 3 * ‖w‖ := abs_le.mpr ⟨by nlinarith [norm_nonneg w], by nlinarith⟩
    nlinarith [sq_abs x, abs_nonneg x, norm_nonneg w]
  rw [abs_le, hlog_eq]
  constructor <;> nlinarith [sq_nonneg ‖w‖]

private theorem hasFDerivAt_of_differentiableAt_complex {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    HasFDerivAt f ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)).restrictScalars ℝ)
      z :=
  hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ

private theorem fderiv_real_of_differentiableAt_complex {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (v : ℂ) :
    fderiv ℝ f z v = deriv f z * v := by
  rw [(hasFDerivAt_of_differentiableAt_complex hf).fderiv]
  change v • deriv f z = deriv f z * v
  rw [smul_eq_mul, mul_comm]

private theorem wirtingerDeriv_of_differentiableAt_complex {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    wirtingerDeriv f z 1 = deriv f z := by
  rw [wirtingerDeriv_apply]
  have h1 := fderiv_real_of_differentiableAt_complex hf 1
  have hI := fderiv_real_of_differentiableAt_complex hf I
  simp only [smul_eq_mul, mul_one, h1, hI]
  ring_nf; rw [Complex.I_sq]; ring

private theorem conjWirtingerDeriv_of_differentiableAt_complex {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    conjWirtingerDeriv f z 1 = 0 := by
  rw [conjWirtingerDeriv_apply]
  have h1 := fderiv_real_of_differentiableAt_complex hf 1
  have hI := fderiv_real_of_differentiableAt_complex hf I
  simp only [smul_eq_mul, mul_one, h1, hI]
  ring_nf; rw [Complex.I_sq]; ring

private theorem wirtinger_comp_holo {ψ w h : ℂ → ℂ} {z : ℂ}
    (hh : DifferentiableAt ℂ h z) (hw : DifferentiableAt ℝ w (h z))
    (hψ : DifferentiableAt ℂ ψ (w (h z))) :
    wirtingerDeriv (ψ ∘ w ∘ h) z 1 =
      deriv ψ (w (h z)) * deriv h z * wirtingerDeriv w (h z) 1 ∧
    conjWirtingerDeriv (ψ ∘ w ∘ h) z 1 =
      deriv ψ (w (h z)) * starRingEnd ℂ (deriv h z) * conjWirtingerDeriv w (h z) 1 := by
  have hfd_comp :=
    ((hasFDerivAt_of_differentiableAt_complex hψ).comp z
      (hw.hasFDerivAt.comp z (hasFDerivAt_of_differentiableAt_complex hh))).fderiv
  have hval : ∀ v : ℂ, fderiv ℝ (ψ ∘ w ∘ h) z v =
      deriv ψ (w (h z)) *
        (wirtingerDeriv w (h z) 1 * (deriv h z * v) +
          conjWirtingerDeriv w (h z) 1 * starRingEnd ℂ (deriv h z * v)) := fun v ↦ by
    rw [hfd_comp]
    change ((fderiv ℝ w (h z)) (v • deriv h z)) • deriv ψ (w (h z)) = _
    rw [smul_eq_mul, smul_eq_mul, mul_comm _ (deriv ψ (w (h z)))]
    congr 1
    have hsum := (wirtingerDeriv_add_conjWirtingerDeriv w (h z) (v * deriv h z)).symm
    have h1 : wirtingerDeriv w (h z) (v * deriv h z) =
        (v * deriv h z) * wirtingerDeriv w (h z) 1 := by
      have := (wirtingerDeriv w (h z)).map_smul (v * deriv h z) (1 : ℂ)
      simpa [smul_eq_mul] using this
    have h2 : conjWirtingerDeriv w (h z) (v * deriv h z) =
        starRingEnd ℂ (v * deriv h z) * conjWirtingerDeriv w (h z) 1 := by
      have := (conjWirtingerDeriv w (h z)).map_smulₛₗ (v * deriv h z) (1 : ℂ)
      simpa [smul_eq_mul] using this
    rw [hsum, h1, h2]
    simp only [map_mul]
    ring
  constructor
  · rw [wirtingerDeriv_apply]
    simp only [smul_eq_mul, mul_one, hval 1, hval I, map_mul, Complex.conj_I]
    ring_nf; rw [Complex.I_sq]; ring
  · rw [conjWirtingerDeriv_apply]
    simp only [smul_eq_mul, mul_one, hval 1, hval I, map_mul, Complex.conj_I]
    ring_nf; rw [Complex.I_sq]; ring

private theorem beltrami_disc_integral_eq {h μ q : ℂ → ℂ} {L r₀ M : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    (hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1 \ {0}))
    (hh_inj : InjOn h (ball (0 : ℂ) 1 \ {0}))
    (hh_dne : ∀ ζ ∈ ball (0 : ℂ) 1 \ {0}, deriv h ζ ≠ 0)
    (hμ_cont : Continuous μ)
    (hμ_zero : ∀ ζ ∈ ball (0 : ℂ) r₀ \ {0}, μ (h ζ) = 0)
    (hμ_le : ∀ z : ℂ, ‖μ z‖ ≤ M)
    (hq_eq : ∀ ζ ∈ ball (0 : ℂ) 1 \ {0},
      q (h ζ) = -(((L : ℂ) / (2 * Real.pi)) ^ 2) / ((deriv h ζ) ^ 2 * ζ ^ 2)) :
    let ν : ℂ → ℂ := fun ζ ↦
      if ζ = 0 then 0 else μ (h ζ) * (starRingEnd ℂ (deriv h ζ) / deriv h ζ)
    IntegrableOn (fun z ↦ μ z * q z) (h '' (ball (0 : ℂ) 1 \ {0})) ∧
    -L ^ 2 / Real.pi * (∫ ζ in ball (0 : ℂ) 1, (ν ζ / ζ ^ 2).re) =
      4 * Real.pi * ∫ z in h '' (ball (0 : ℂ) 1 \ {0}), (μ z * q z).re ∧
    ∫ ζ in ball (0 : ℂ) 1, ‖ν ζ‖ ^ 2 / ‖ζ‖ ^ 2 ≤ Real.pi / r₀ ^ 2 * M ^ 2 ∧
    ContinuousOn ν (ball (0 : ℂ) 1) ∧
    (∀ ζ ∈ ball (0 : ℂ) r₀, ν ζ = 0) ∧
    (∀ ζ : ℂ, ‖ν ζ‖ ≤ M) := by
  intro ν
  set S : Set ℂ := ball (0 : ℂ) 1 \ {0}
  have hS_open : IsOpen S := isOpen_ball.sdiff isClosed_singleton
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  have hh_da : ∀ ζ ∈ S, DifferentiableAt ℂ h ζ := fun ζ hζ ↦
    hh_diff.differentiableAt (hS_open.mem_nhds hζ)
  have hν_norm : ∀ ζ : ℂ, ‖ν ζ‖ ≤ M := fun ζ ↦ by
    by_cases hζ : ζ = 0
    · simp [ν, hζ, hM]
    · simp only [ν, hζ, ↓reduceIte, norm_mul, norm_div, RCLike.norm_conj]
      by_cases hd : deriv h ζ = 0
      · simp [hd, hM]
      · rw [div_self (norm_ne_zero_iff.mpr hd), mul_one]; exact hμ_le (h ζ)
  have hν_zero_ball : ∀ ζ ∈ ball (0 : ℂ) r₀, ν ζ = 0 := fun ζ hζ ↦ by
    by_cases h0 : ζ = 0
    · simp [ν, h0]
    · simp [ν, h0, hμ_zero ζ ⟨hζ, h0⟩]
  have hpt_eq : ∀ ζ ∈ S,
      ‖deriv h ζ‖ ^ 2 • (μ (h ζ) * q (h ζ)) =
        -(((L : ℂ) / (2 * Real.pi)) ^ 2) * (ν ζ / ζ ^ 2) := fun ζ hζ ↦ by
    have hζ0 : ζ ≠ 0 := hζ.2
    have hd : deriv h ζ ≠ 0 := hh_dne ζ hζ
    have hsq : ((‖deriv h ζ‖ ^ 2 : ℝ) : ℂ) = deriv h ζ * starRingEnd ℂ (deriv h ζ) := by
      rw [Complex.mul_conj']
      push_cast; rfl
    rw [Complex.real_smul, hsq, hq_eq ζ hζ]
    simp only [ν, hζ0, ↓reduceIte]
    field_simp [hd, hζ0, pi_ne_zero_C]
  have hν_cont_S : ContinuousOn ν S := by
    have hderiv_cont : ContinuousOn (deriv h) S :=
      (hh_diff.contDiffOn hS_open).continuousOn_deriv_of_isOpen hS_open le_rfl
    refine ContinuousOn.congr (f := fun ζ ↦ μ (h ζ) * (starRingEnd ℂ (deriv h ζ) / deriv h ζ))
      ?_ (fun ζ hζ ↦ by have h0 : ζ ≠ 0 := hζ.2; simp only [ν, h0, ↓reduceIte])
    exact (hμ_cont.comp_continuousOn hh_diff.continuousOn).mul
      ((Complex.continuous_conj.comp_continuousOn hderiv_cont).div hderiv_cont
        (fun ζ hζ ↦ hh_dne ζ hζ))
  have hν_cont_ball : ContinuousOn ν (ball (0 : ℂ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    rintro ⟨ζ, hζ⟩
    by_cases hζ0 : ζ ∈ ball (0 : ℂ) r₀
    · have hev : (fun x : ball (0 : ℂ) 1 ↦ ν x.1) =ᶠ[𝓝 ⟨ζ, hζ⟩] fun _ ↦ 0 :=
        Filter.eventually_of_mem
          ((isOpen_ball.preimage continuous_subtype_val).mem_nhds hζ0)
          fun x hx ↦ hν_zero_ball x.1 hx
      exact continuousAt_const.congr hev.symm
    · have hne0 : ζ ≠ 0 := fun h0 ↦ hζ0 (by rw [h0]; exact mem_ball_self hr₀)
      exact (hν_cont_S.continuousAt (hS_open.mem_nhds ⟨hζ, hne0⟩)).comp
        continuous_subtype_val.continuousAt
  have hdiv_int : IntegrableOn (fun ζ : ℂ ↦ ν ζ / ζ ^ 2) S := by
    have hcont : ContinuousOn (fun ζ : ℂ ↦ ν ζ / ζ ^ 2) S :=
      hν_cont_S.div (continuousOn_pow 2) (fun ζ hζ ↦ pow_ne_zero 2 hζ.2)
    have hvol : volume S < ⊤ := (measure_mono sdiff_subset).trans_lt measure_ball_lt_top
    have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hvol⟩
    refine Integrable.mono' (integrable_const (M / r₀ ^ 2))
      (hcont.aestronglyMeasurable hS_meas) ?_
    filter_upwards [ae_restrict_mem hS_meas] with ζ hζ
    by_cases hlt : ‖ζ‖ < r₀
    · rw [hν_zero_ball ζ (mem_ball_zero_iff.mpr hlt), zero_div, norm_zero]
      positivity
    · push Not at hlt
      rw [norm_div, norm_pow]
      exact div_le_div₀ hM (hν_norm ζ) (sq_pos_of_pos hr₀)
        (sq_le_sq' (by linarith) hlt)
  have hint_img : IntegrableOn (fun z ↦ μ z * q z) (h '' S) := by
    rw [TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul hh_da hS_meas hh_inj]
    exact IntegrableOn.congr_fun (hdiv_int.const_mul (-(((L : ℂ) / (2 * Real.pi)) ^ 2)))
      (fun ζ hζ ↦ (hpt_eq ζ hζ).symm) hS_meas
  have hre_eq : -L ^ 2 / Real.pi * (∫ ζ in ball (0 : ℂ) 1, (ν ζ / ζ ^ 2).re) =
      4 * Real.pi * ∫ z in h '' S, (μ z * q z).re := by
    have hcov := TauCeti.integral_image_eq_integral_norm_deriv_sq_smul hh_da hS_meas hh_inj
      (fun z ↦ (μ z * q z).re)
    rw [hcov]
    have hS_ball : ∫ ζ in ball (0 : ℂ) 1, (ν ζ / ζ ^ 2).re =
        ∫ ζ in S, (ν ζ / ζ ^ 2).re :=
      setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_ball.nullMeasurableSet sdiff_subset
        (by
          have hsub : ball (0 : ℂ) 1 \ S ⊆ {0} := fun z hz ↦ by
            by_contra hne; exact hz.2 ⟨hz.1, hne⟩
          have hzero : volume (ball (0 : ℂ) 1 \ S) = 0 :=
            measure_mono_null hsub (measure_singleton 0)
          have hnot : ∀ᵐ z ∂volume, z ∉ ball (0 : ℂ) 1 \ S :=
            ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hzero)
          exact hnot.mono fun _ h hmem ↦ (h hmem).elim)
    rw [hS_ball]
    have hcongr : ∫ ζ in S, ‖deriv h ζ‖ ^ 2 • (μ (h ζ) * q (h ζ)).re =
        ∫ ζ in S, -(L ^ 2 / (4 * Real.pi ^ 2)) * (ν ζ / ζ ^ 2).re := by
      refine setIntegral_congr_fun hS_meas fun ζ hζ ↦ ?_
      have h1 := congrArg Complex.re (hpt_eq ζ hζ)
      have hconst : (-(((L : ℂ) / (2 * Real.pi)) ^ 2) : ℂ) =
          ((-(L ^ 2 / (4 * Real.pi ^ 2)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hconst, Complex.real_smul, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h1
      simpa [smul_eq_mul] using h1
    rw [hcongr, integral_const_mul]
    field_simp [Real.pi_ne_zero]
  have hsq_le : ∫ ζ in ball (0 : ℂ) 1, ‖ν ζ‖ ^ 2 / ‖ζ‖ ^ 2 ≤ Real.pi / r₀ ^ 2 * M ^ 2 := by
    have : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) 1)) := ⟨by simp⟩
    have hmeas_sq : AEStronglyMeasurable (fun ζ : ℂ ↦ ‖ν ζ‖ ^ 2 / ‖ζ‖ ^ 2)
        (volume.restrict (ball (0 : ℂ) 1)) := by
      have hcont_S : ContinuousOn (fun ζ : ℂ ↦ ‖ν ζ‖ ^ 2 / ‖ζ‖ ^ 2) S :=
        (hν_cont_S.norm.pow 2).div (continuous_norm.continuousOn.pow 2)
          (fun ζ hζ ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr hζ.2))
      have hm_S : AEStronglyMeasurable (fun ζ : ℂ ↦ ‖ν ζ‖ ^ 2 / ‖ζ‖ ^ 2) (volume.restrict S) :=
        hcont_S.aestronglyMeasurable hS_meas
      have hrest : volume.restrict S = volume.restrict (ball (0 : ℂ) 1) := by
        refine Measure.restrict_congr_set ?_
        rw [ae_eq_set]
        exact ⟨measure_mono_null (fun z hz ↦ (hz.2 hz.1.1).elim) measure_empty,
          measure_mono_null (fun z hz ↦ by by_contra hne; exact hz.2 ⟨hz.1, hne⟩)
            (measure_singleton 0)⟩
      rwa [← hrest]
    have hle_const : ∀ ζ ∈ ball (0 : ℂ) 1, ‖ν ζ‖ ^ 2 / ‖ζ‖ ^ 2 ≤ M ^ 2 / r₀ ^ 2 := fun ζ _ ↦ by
      by_cases hlt : ‖ζ‖ < r₀
      · rw [hν_zero_ball ζ (mem_ball_zero_iff.mpr hlt), norm_zero, zero_pow two_ne_zero, zero_div]
        positivity
      · push Not at hlt
        exact div_le_div₀ (sq_nonneg M)
          (sq_le_sq' (by linarith [norm_nonneg (ν ζ)]) (hν_norm ζ))
          (sq_pos_of_pos hr₀) (sq_le_sq' (by linarith) hlt)
    have hint_sq : IntegrableOn (fun ζ : ℂ ↦ ‖ν ζ‖ ^ 2 / ‖ζ‖ ^ 2) (ball (0 : ℂ) 1) := by
      refine Integrable.mono' (integrable_const (M ^ 2 / r₀ ^ 2)) hmeas_sq ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
      rw [Real.norm_of_nonneg (by positivity)]
      exact hle_const ζ hζ
    calc ∫ ζ in ball (0 : ℂ) 1, ‖ν ζ‖ ^ 2 / ‖ζ‖ ^ 2
        ≤ ∫ _ in ball (0 : ℂ) 1, (M ^ 2 / r₀ ^ 2 : ℝ) :=
          setIntegral_mono_on hint_sq (integrable_const _) measurableSet_ball hle_const
      _ = Real.pi / r₀ ^ 2 * M ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Complex.volume_ball]
          simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
            one_pow, one_mul, ENNReal.coe_toReal, NNReal.coe_real_pi]
          ring
  exact ⟨hint_img, hre_eq, hsq_le, hν_cont_ball, hν_zero_ball, hν_norm⟩

/-! ### 2. Inverted Beltrami Homeomorphism and Support Helpers -/

private theorem inverted_beltrami_homeo {w : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hw_cd : ContDiff ℝ 1 w) (hw_bij : Bijective w) (hw_inv_cont : Continuous (invFun w))
    (hw0 : w 0 = 0)
    (hW_hol : DifferentiableOn ℂ (fun u : ℂ ↦ if u = 0 then 0 else (w u⁻¹)⁻¹)
      (ball (0 : ℂ) (1 / (2 * R)))) :
    let W : ℂ → ℂ := fun u ↦ if u = 0 then 0 else (w u⁻¹)⁻¹
    ∃ eW : ℂ ≃ₜ ℂ,
      (∀ u, eW u = W u) ∧
      ContDiff ℝ 1 W ∧
      (∀ u : ℂ, u ≠ 0 → w u⁻¹ ≠ 0) := by
  intro W
  have hw_ne0 : ∀ z : ℂ, z ≠ 0 → w z ≠ 0 := fun z hz h0 ↦
    hz (hw_bij.injective (h0.trans hw0.symm))
  have hw_inv_ne0 : ∀ u : ℂ, u ≠ 0 → w u⁻¹ ≠ 0 := fun u hu ↦ hw_ne0 u⁻¹ (inv_ne_zero hu)
  have hW_ne0 : ∀ u : ℂ, u ≠ 0 → W u ≠ 0 := fun u hu ↦ by
    simp only [W, hu, ↓reduceIte]
    exact inv_ne_zero (hw_inv_ne0 u hu)
  let Winv : ℂ → ℂ := fun v ↦ if v = 0 then 0 else (invFun w v⁻¹)⁻¹
  have hinv_0 : invFun w 0 = 0 := by
    have := leftInverse_invFun hw_bij.injective 0
    rwa [hw0] at this
  have hinv_ne0 : ∀ z : ℂ, z ≠ 0 → invFun w z ≠ 0 := fun z hz h0 ↦
    hz (by rw [← rightInverse_invFun hw_bij.surjective z, h0, hw0])
  have hleft : LeftInverse Winv W := fun u ↦ by
    by_cases hu : u = 0
    · simp [W, Winv, hu]
    · have hWu : W u ≠ 0 := hW_ne0 u hu
      simp only [Winv, hWu, ↓reduceIte]
      simp only [W, hu, ↓reduceIte, inv_inv]
      rw [leftInverse_invFun hw_bij.injective u⁻¹, inv_inv]
  have hright : RightInverse Winv W := fun v ↦ by
    by_cases hv : v = 0
    · simp [W, Winv, hv]
    · have hWv : Winv v ≠ 0 := by
        simp only [Winv, hv, ↓reduceIte]
        exact inv_ne_zero (hinv_ne0 v⁻¹ (inv_ne_zero hv))
      simp only [W, hWv, ↓reduceIte]
      simp only [Winv, hv, ↓reduceIte, inv_inv]
      rw [rightInverse_invFun hw_bij.surjective v⁻¹, inv_inv]
  have hW_cd : ContDiff ℝ 1 W := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u = 0
    · subst hu
      have hpos : (0 : ℝ) < 1 / (2 * R) := by positivity
      exact ((hW_hol.contDiffOn isOpen_ball).contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_self hpos))).restrict_scalars ℝ
    · have hev : W =ᶠ[𝓝 u] fun x ↦ (w x⁻¹)⁻¹ :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds hu) fun x hx ↦ by
          have hx' : x ≠ 0 := hx; simp [W, hx']
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have h1 : ContDiffAt ℝ 1 (fun x : ℂ ↦ x⁻¹) u :=
        (contDiffAt_inv (𝕜 := ℂ) hu).restrict_scalars ℝ
      have h2 : ContDiffAt ℝ 1 (fun x : ℂ ↦ w x⁻¹) u := hw_cd.contDiffAt.comp u h1
      exact ((contDiffAt_inv (𝕜 := ℂ) (hw_inv_ne0 u hu)).restrict_scalars ℝ).comp u h2
  have hWinv_cont : Continuous Winv := by
    rw [continuous_iff_continuousAt]
    intro v
    by_cases hv : v = 0
    · subst hv
      have hpos : (0 : ℝ) < 1 / (2 * R) := by positivity
      let e₀ := DifferentiableOn.toOpenPartialHomeomorph hW_hol isOpen_ball
        hleft.injective.injOn
      have h0_mem : (0 : ℂ) ∈ e₀.target := by
        rw [DifferentiableOn.toOpenPartialHomeomorph_target]
        exact ⟨0, mem_ball_self hpos, by simp⟩
      have hev : Winv =ᶠ[𝓝 (0 : ℂ)] e₀.symm := by
        refine Filter.eventually_of_mem (e₀.open_target.mem_nhds h0_mem) fun y hy ↦ ?_
        have hWy : W (e₀.symm y) = y := by simpa [e₀, W] using e₀.right_inv hy
        calc Winv y = Winv (W (e₀.symm y)) := by rw [hWy]
          _ = e₀.symm y := hleft _
      exact (e₀.symm.continuousAt h0_mem).congr hev.symm
    · have hev : Winv =ᶠ[𝓝 v] fun y ↦ (invFun w y⁻¹)⁻¹ :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds hv) fun y hy ↦ by
          have hy' : y ≠ 0 := hy; simp [Winv, hy']
      refine ContinuousAt.congr ?_ hev.symm
      exact (hw_inv_cont.continuousAt.comp (continuousAt_inv₀ hv)).inv₀
        (hinv_ne0 v⁻¹ (inv_ne_zero hv))
  refine ⟨⟨⟨W, Winv, hleft, hright⟩, hW_cd.continuous, hWinv_cont⟩, fun _ ↦ rfl, hW_cd, hw_inv_ne0⟩

private theorem isSimplyConnected_image_homeo (e : ℂ ≃ₜ ℂ) {U : Set ℂ}
    (hU : IsSimplyConnected U) : IsSimplyConnected (e '' U) :=
  e.toPartialHomeomorph.isSimplyConnected_image (subset_univ _) hU

private theorem deriv_symm_eq_inv {f : ℂ → ℂ} {U : Set ℂ}
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (hinj : InjOn f U)
    {z : ℂ} (hz : z ∈ U) :
    let e := DifferentiableOn.toOpenPartialHomeomorph hf hU hinj
    deriv e.symm (f z) = (deriv f z)⁻¹ := by
  intro e
  have hfz : f z ∈ f '' U := ⟨z, hz, rfl⟩
  have hU_im : IsOpen (f '' U) := TauCeti.isOpen_image_of_differentiableOn_of_injOn hU hf hinj
  have hf_da : DifferentiableAt ℂ f z := hf.differentiableAt (hU.mem_nhds hz)
  have hinv_da : DifferentiableAt ℂ e.symm (f z) :=
    (DifferentiableOn.differentiableOn_toOpenPartialHomeomorph_symm hf hU hinj).differentiableAt
      (hU_im.mem_nhds hfz)
  have hev : (e.symm ∘ f) =ᶠ[𝓝 z] id :=
    Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ by
      simpa [e] using e.left_inv (by simpa [e] using hw)
  have hchain : deriv e.symm (f z) * deriv f z = 1 := by
    have h1 := (hinv_da.hasDerivAt.comp z hf_da.hasDerivAt).deriv
    rw [hev.deriv_eq, deriv_id] at h1
    exact h1.symm
  exact eq_inv_of_mul_eq_one_left hchain

private theorem exists_strebel_ball_radius {f : ℂ → ℂ} {a : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hf0 : f 0 = a) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∀ ζ ∈ ball (0 : ℂ) r, f ζ ∈ ball a δ := by
  have hc : ContinuousAt f 0 :=
    (hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨r₁, hr₁, hball⟩ := hc δ hδ
  refine ⟨min (2⁻¹) r₁, ⟨lt_min (by norm_num) hr₁, (min_le_left _ _).trans_lt (by norm_num)⟩,
    fun ζ hζ ↦ ?_⟩
  rw [mem_ball, ← hf0]
  exact hball ((mem_ball.mp hζ).trans_le (min_le_right _ _))

private theorem exists_support_radii {A : Finset ℂ} {f : ℂ → ℂ}
    (hf_cont : Continuous f) (hf_cpt : HasCompactSupport f) (hf_supp : tsupport f ⊆ (A : Set ℂ)ᶜ) :
    ∃ (R_f δ_f M_f : ℝ), 0 < R_f ∧ 0 < δ_f ∧ 0 ≤ M_f ∧
      (∀ z : ℂ, ‖z‖ > R_f → f z = 0) ∧
      (∀ a ∈ A, ∀ z ∈ ball a δ_f, f z = 0) ∧
      (∀ z : ℂ, ‖f z‖ ≤ M_f) := by
  obtain ⟨R₁, hR₁⟩ := hf_cpt.isCompact.isBounded.subset_closedBall (0 : ℂ)
  set R_f : ℝ := max 1 R₁
  have hR_f : 0 < R_f := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hf_R : ∀ z : ℂ, ‖z‖ > R_f → f z = 0 := fun z hz ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have hle : ‖z‖ ≤ R₁ := mem_closedBall_zero_iff.mp (hR₁ hm)
      linarith [le_max_right (1 : ℝ) R₁]
  have hδ_ex : ∃ δ_f > 0, ∀ a ∈ A, ∀ z ∈ ball a δ_f, f z = 0 := by
    have hper : ∀ a : A, ∃ r > 0, ball a.1 r ⊆ (tsupport f)ᶜ := fun a ↦
      Metric.isOpen_iff.mp (isClosed_tsupport f).isOpen_compl a.1 fun hm ↦ hf_supp hm a.2
    choose r hr hsub using hper
    by_cases hA : (Finset.univ : Finset A).Nonempty
    · obtain ⟨a₀, -, hmin⟩ := Finset.exists_min_image Finset.univ r hA
      refine ⟨r a₀, hr a₀, fun a ha z hz ↦ image_eq_zero_of_notMem_tsupport ?_⟩
      exact hsub ⟨a, ha⟩ (ball_subset_ball (hmin ⟨a, ha⟩ (Finset.mem_univ _)) hz)
    · refine ⟨1, one_pos, fun a ha ↦ ?_⟩
      exact (hA ⟨⟨a, ha⟩, Finset.mem_univ _⟩).elim
  obtain ⟨δ_f, hδ_f, hf_A⟩ := hδ_ex
  obtain ⟨C, hC⟩ := hf_cpt.exists_bound_of_continuous hf_cont
  exact ⟨R_f, δ_f, max 0 C, hR_f, hδ_f, le_max_left _ _, hf_R, hf_A,
    fun z ↦ (hC z).trans (le_max_right _ _)⟩

/-! ### 3. Modular Helpers for the Variational Inequality -/

private theorem strebel_quad_nonneg_limit {I_lin C_err t₁ : ℝ} (ht₁ : 0 < t₁)
    (hbound : ∀ t ∈ Ioo (0 : ℝ) t₁, 0 ≤ 4 * Real.pi * t * I_lin + C_err * t ^ 2) :
    0 ≤ I_lin := by
  by_contra hneg
  push Not at hneg
  set C_pos : ℝ := max 0 C_err + 1
  have hC_pos : 0 < C_pos := by positivity
  set t_test : ℝ := min (t₁ / 2) (2 * Real.pi * (-I_lin) / C_pos)
  have hneg' : 0 < -I_lin := neg_pos.mpr hneg
  have ht_test_pos : 0 < t_test := lt_min (by positivity) (by positivity)
  have ht_test_lt : t_test < t₁ := (min_le_left _ _).trans_lt (by linarith)
  have h1 : 0 ≤ 4 * Real.pi * t_test * I_lin + C_err * t_test ^ 2 :=
    hbound t_test ⟨ht_test_pos, ht_test_lt⟩
  have hC_le : C_err ≤ C_pos := (le_max_right 0 C_err).trans (by linarith)
  have hprod : C_err * t_test ≤ 2 * Real.pi * (-I_lin) := by
    have h2 : C_pos * t_test ≤ 2 * Real.pi * (-I_lin) :=
      (le_div_iff₀' hC_pos).mp (min_le_right _ _)
    nlinarith
  have hquad : 4 * Real.pi * t_test * I_lin + C_err * t_test ^ 2 < 0 := by
    have hfact : 4 * Real.pi * t_test * I_lin + C_err * t_test ^ 2 =
        t_test * (4 * Real.pi * I_lin + C_err * t_test) := by ring
    rw [hfact]
    exact mul_neg_of_pos_of_neg ht_test_pos (by nlinarith [Real.pi_pos])
  linarith

private theorem strebel_bump_exists {A : Finset ℂ} {z₀ : ℂ} (hz₀ : z₀ ∈ (A : Set ℂ)ᶜ) :
    ∃ δ > 0, ∃ χ : ℂ → ℂ, Continuous χ ∧
      (∀ z ∈ ball z₀ δ, χ z = 1) ∧
      (∀ z : ℂ, ‖z‖ > ‖z₀‖ + 2 * δ → χ z = 0) ∧
      (∀ a ∈ A, ∀ z ∈ ball a δ, χ z = 0) ∧
      (∀ z : ℂ, ‖χ z‖ ≤ 1) := by
  obtain ⟨r, hr, hball_sub⟩ :=
    Metric.isOpen_iff.mp (A.finite_toSet.isClosed.isOpen_compl) z₀ hz₀
  refine ⟨r / 3, by positivity,
    fun z ↦ ((max (0 : ℝ) (min 1 (2 - ‖z - z₀‖ / (r / 3))) : ℝ) : ℂ), ?_, ?_, ?_, ?_, ?_⟩
  · exact Complex.continuous_ofReal.comp
      (continuous_const.max (continuous_const.min
        (continuous_const.sub ((continuous_id.sub continuous_const).norm.div_const (r / 3)))))
  · intro z hz
    have hlt : ‖z - z₀‖ < r / 3 := by simpa [mem_ball, dist_eq_norm] using hz
    have hdiv : ‖z - z₀‖ / (r / 3) < 1 := (div_lt_one (by positivity)).mpr hlt
    simp only [Complex.ofReal_eq_one]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · intro z hz
    have hge : 2 * (r / 3) ≤ ‖z - z₀‖ := by linarith [norm_sub_norm_le z z₀]
    have hdiv : 2 ≤ ‖z - z₀‖ / (r / 3) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    simp only [Complex.ofReal_eq_zero]
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  · intro a ha z hz
    have ha_far : r ≤ ‖a - z₀‖ := by
      by_contra hlt; push Not at hlt
      exact hball_sub (by simpa [mem_ball, dist_eq_norm] using hlt) ha
    have hza : ‖z - a‖ < r / 3 := by simpa [mem_ball, dist_eq_norm] using hz
    have htri : ‖a - z₀‖ ≤ ‖z - a‖ + ‖z - z₀‖ := by
      rw [← norm_sub_rev a z]; exact norm_sub_le_norm_sub_add_norm_sub a z z₀
    have hdiv : 2 ≤ ‖z - z₀‖ / (r / 3) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    simp only [Complex.ofReal_eq_zero]
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  · intro z
    have hnn : (0 : ℝ) ≤ max (0 : ℝ) (min 1 (2 - ‖z - z₀‖ / (r / 3))) := le_max_left _ _
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    exact max_le zero_le_one (min_le_left _ _)

private theorem strebel_log_deriv_linearize {a : ℂ} {L K C₂ t : ℝ} {dw : ℂ} {μ : ℂ → ℂ}
    (hK : 0 < K) (hC₂ : 0 ≤ C₂) (ht_pos : 0 < t) (ht_le1 : t ≤ 1)
    (ht_small : t ≤ 1 / (4 * (C₂ + K + 1)))
    (hdw_err : ‖dw - (1 - (Real.pi : ℂ)⁻¹ * ∫ z, ((a - z) ^ 2)⁻¹ * μ z)‖ ≤ K * t ^ 2)
    (hIa_bound : ‖(Real.pi : ℂ)⁻¹ * ∫ z, ((a - z) ^ 2)⁻¹ * μ z‖ ≤ C₂ * t)
    (hint_k2 : Integrable (fun z ↦ ((a - z) ^ 2)⁻¹ * μ z)) :
    -(L ^ 2) * Real.log ‖dw‖ ≤
      4 * Real.pi *
          (∫ z, (μ z * ((((L : ℂ) / (2 * Real.pi)) ^ 2) / (z - a) ^ 2)).re) +
        (L ^ 2 * (K + 9 * (C₂ + K) ^ 2)) * t ^ 2 := by
  set I_a : ℂ := -((Real.pi : ℂ)⁻¹ * ∫ z, ((a - z) ^ 2)⁻¹ * μ z)
  set δ_a : ℂ := dw - 1
  have hδ_err : ‖δ_a - I_a‖ ≤ K * t ^ 2 := by
    have heq : δ_a - I_a = dw - (1 - (Real.pi : ℂ)⁻¹ * ∫ z, ((a - z) ^ 2)⁻¹ * μ z) := by
      simp only [δ_a, I_a]; ring
    rw [heq]; exact hdw_err
  have hIa_le : ‖I_a‖ ≤ C₂ * t := by rw [norm_neg]; exact hIa_bound
  have hδ_le : ‖δ_a‖ ≤ (C₂ + K) * t := by
    have h1 : ‖δ_a‖ ≤ ‖I_a‖ + ‖δ_a - I_a‖ := by simpa using norm_add_le I_a (δ_a - I_a)
    have ht2 : t ^ 2 ≤ t := by nlinarith
    nlinarith
  have hδ_quarter : ‖δ_a‖ ≤ 4⁻¹ := by
    calc ‖δ_a‖ ≤ (C₂ + K) * t := hδ_le
      _ ≤ (C₂ + K + 1) * (1 / (4 * (C₂ + K + 1))) := by nlinarith
      _ = 4⁻¹ := by field_simp [show (C₂ + K + 1 : ℝ) ≠ 0 by positivity]
  have hlog_est := real_log_norm_one_add_bound hδ_quarter
  rw [show 1 + δ_a = dw by simp only [δ_a]; ring] at hlog_est
  have hre_diff : |δ_a.re - I_a.re| ≤ K * t ^ 2 := by
    simpa using (Complex.abs_re_le_norm (δ_a - I_a)).trans hδ_err
  have hlog_lower : I_a.re - (K + 9 * (C₂ + K) ^ 2) * t ^ 2 ≤ Real.log ‖dw‖ := by
    have h1 : δ_a.re - 9 * ‖δ_a‖ ^ 2 ≤ Real.log ‖dw‖ := by linarith [(abs_le.mp hlog_est).1]
    have h2 : I_a.re - K * t ^ 2 ≤ δ_a.re := by linarith [(abs_le.mp hre_diff).1]
    have h3 : ‖δ_a‖ ^ 2 ≤ (C₂ + K) ^ 2 * t ^ 2 := by
      have := sq_le_sq' (by linarith [norm_nonneg δ_a, show 0 ≤ (C₂ + K) * t by positivity]) hδ_le
      linarith
    nlinarith
  have hIa_int : -(L ^ 2) * I_a.re =
      4 * Real.pi * (∫ z, (μ z * ((((L : ℂ) / (2 * Real.pi)) ^ 2) / (z - a) ^ 2)).re) := by
    have hre_int : I_a.re = -(Real.pi⁻¹ * ∫ z, (((a - z) ^ 2)⁻¹ * μ z).re) := by
      simp only [I_a, Complex.neg_re,
        show (Real.pi : ℂ)⁻¹ = ((Real.pi⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
      have hcomm := Complex.reCLM.integral_comp_comm hint_k2
      simpa using congrArg (fun x : ℝ ↦ -(Real.pi⁻¹ * x)) hcomm.symm
    rw [hre_int]
    have hcongr :
        (∫ z, (μ z * ((((L : ℂ) / (2 * Real.pi)) ^ 2) / (z - a) ^ 2)).re) =
        (L ^ 2 / (4 * Real.pi ^ 2)) * ∫ z, (((a - z) ^ 2)⁻¹ * μ z).re := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      have h1 : μ z * ((((L : ℂ) / (2 * Real.pi)) ^ 2) / (z - a) ^ 2) =
          ((L ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * (((a - z) ^ 2)⁻¹ * μ z) := by
        have hsq : (z - a) ^ 2 = (a - z) ^ 2 := by ring
        rw [hsq]; push_cast; ring
      rw [h1, Complex.re_ofReal_mul]
    rw [hcongr]
    field_simp [Real.pi_ne_zero]
  have hmul := mul_le_mul_of_nonneg_left hlog_lower (sq_nonneg L)
  linarith

private theorem strebel_fin_pole_bound {a : ℂ} {L δ₀ r_fin K t : ℝ}
    {φ ψ_t w μ q_fin : ℂ → ℂ}
    (hδ₀ : 0 < δ₀) (hr : r_fin ∈ Ioo (0 : ℝ) 1) (hK : 0 < K) (ht : 0 ≤ t)
    (hKt_half : K * t ≤ 2⁻¹)
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hφ_inj : InjOn φ (ball (0 : ℂ) 1))
    (hφ0 : φ 0 = a) (hφ_map : ∀ ζ ∈ ball (0 : ℂ) r_fin, φ ζ ∈ ball a δ₀)
    (hw_cd : ContDiff ℝ 1 w) (hw_bij : Bijective w) (hw_fix : w a = a)
    (hw_hol : DifferentiableOn ℂ w (ball a δ₀))
    (hw_bel : ∀ z, conjWirtingerDeriv w z 1 = μ z * wirtingerDeriv w z 1)
    (hw_w : ∀ z, wirtingerDeriv w z 1 ≠ 0)
    (hμ_cont : Continuous μ) (hμ_A : ∀ z ∈ ball a δ₀, μ z = 0) (hμ_Kt : ∀ z, ‖μ z‖ ≤ K * t)
    (hΩ_open : IsOpen (w '' (φ '' ball (0 : ℂ) 1))) (ha_mem : a ∈ w '' (φ '' ball (0 : ℂ) 1))
    (hψ_t : TauCeti.IsNormalizedRiemannMapOn ψ_t (w '' (φ '' ball (0 : ℂ) 1)) a)
    (hq_pull : ∀ ζ ∈ ball (0 : ℂ) 1 \ {0},
      q_fin (φ ζ) = -(((L : ℂ) / (2 * Real.pi)) ^ 2) / ((deriv φ ζ) ^ 2 * ζ ^ 2)) :
    L ^ 2 * (Real.log ‖deriv φ 0‖ - Real.log ‖(deriv ψ_t a)⁻¹‖ + Real.log ‖deriv w a‖) ≤
      4 * Real.pi * (∫ z in φ '' (ball (0 : ℂ) 1 \ {0}), (μ z * q_fin z).re) +
        (2 * L ^ 2 / r_fin ^ 2 * K ^ 2) * t ^ 2 := by
  let H : ℂ → ℂ := ψ_t ∘ w ∘ φ
  let ν : ℂ → ℂ := fun ζ ↦
    if ζ = 0 then 0 else μ (φ ζ) * (starRingEnd ℂ (deriv φ ζ) / deriv φ ζ)
  have hH_maps : ∀ ζ ∈ ball (0 : ℂ) 1, w (φ ζ) ∈ w '' (φ '' ball (0 : ℂ) 1) :=
    fun ζ hζ ↦ ⟨φ ζ, ⟨ζ, hζ, rfl⟩, rfl⟩
  have hH_cd : ContDiffOn ℝ 1 H (ball (0 : ℂ) 1) :=
    ((hψ_t.differentiableOn.contDiffOn hΩ_open).restrict_scalars ℝ).comp
      (hw_cd.contDiffOn.comp
        ((hφ_diff.contDiffOn isOpen_ball).restrict_scalars ℝ) (mapsTo_univ _ _))
      hH_maps
  have hH_bij : BijOn H (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    hψ_t.bijOn.comp ((hw_bij.injective.injOn.bijOn_image).comp hφ_inj.bijOn_image)
  have hH0 : H 0 = 0 := by simp only [H, comp_apply, hφ0, hw_fix, hψ_t.map_base]
  have hH_hol : DifferentiableOn ℂ H (ball (0 : ℂ) r_fin) := by
    have hsub : ball (0 : ℂ) r_fin ⊆ ball (0 : ℂ) 1 := ball_subset_ball hr.2.le
    exact hψ_t.differentiableOn.comp
      (hw_hol.comp (hφ_diff.mono hsub) hφ_map) (fun ζ hζ ↦ hH_maps ζ (hsub hζ))
  have hH_deriv0 : deriv H 0 = deriv ψ_t a * deriv w a * deriv φ 0 := by
    have hd1 : HasDerivAt φ (deriv φ 0) 0 :=
      (hφ_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hd2 : HasDerivAt w (deriv w a) (φ 0) := by
      rw [hφ0]
      exact (hw_hol.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ₀))).hasDerivAt
    have hd3 : HasDerivAt ψ_t (deriv ψ_t a) ((w ∘ φ) 0) := by
      rw [comp_apply, hφ0, hw_fix]
      exact (hψ_t.differentiableOn.differentiableAt (hΩ_open.mem_nhds ha_mem)).hasDerivAt
    simpa [H, comp_assoc, mul_assoc] using (hd3.comp (0 : ℂ) (hd2.comp (0 : ℂ) hd1)).deriv
  have hdw_ne : deriv w a ≠ 0 := by
    have h1 := wirtingerDeriv_of_differentiableAt_complex
      (hw_hol.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ₀)))
    rw [← h1]; exact hw_w a
  have hdφ0_ne : deriv φ 0 ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hφ_diff isOpen_ball hφ_inj (mem_ball_self one_pos)
  have hH_d0 : deriv H 0 ≠ 0 := by
    rw [hH_deriv0]; exact mul_ne_zero (mul_ne_zero hψ_t.deriv_ne_zero_base hdw_ne) hdφ0_ne
  have hH_w_bel : ∀ ζ ∈ ball (0 : ℂ) 1,
      wirtingerDeriv H ζ 1 ≠ 0 ∧ conjWirtingerDeriv H ζ 1 = ν ζ * wirtingerDeriv H ζ 1 := by
    intro ζ hζ
    obtain ⟨hwH, hcH⟩ := wirtinger_comp_holo
      (hφ_diff.differentiableAt (isOpen_ball.mem_nhds hζ))
      (hw_cd.differentiable one_ne_zero _)
      (hψ_t.differentiableOn.differentiableAt (hΩ_open.mem_nhds (hH_maps ζ hζ)))
    have hdφ : deriv φ ζ ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hφ_diff isOpen_ball hφ_inj hζ
    have hdψ : deriv ψ_t (w (φ ζ)) ≠ 0 :=
      TauCeti.deriv_ne_zero_of_injOn hψ_t.differentiableOn hΩ_open hψ_t.injOn (hH_maps ζ hζ)
    refine ⟨by rw [hwH]; exact mul_ne_zero (mul_ne_zero hdψ hdφ) (hw_w _), ?_⟩
    rw [hcH, hwH, hw_bel]
    by_cases hζ0 : ζ = 0
    · subst hζ0; simp [ν, hφ0, hμ_A a (mem_ball_self hδ₀)]
    · simp only [ν, hζ0, ↓reduceIte]; field_simp [hdφ]
  have hcov := beltrami_disc_integral_eq hr.1 (mul_nonneg hK.le ht)
    (hφ_diff.mono sdiff_subset) (hφ_inj.mono sdiff_subset)
    (fun ζ hζ ↦ TauCeti.deriv_ne_zero_of_injOn hφ_diff isOpen_ball hφ_inj hζ.1)
    hμ_cont (fun ζ hζ ↦ hμ_A _ (hφ_map ζ hζ.1)) hμ_Kt hq_pull
  have hla := beltrami_length_area_bound hr.1 hr.2 hH_cd hH_bij hH0 hH_hol hH_d0
    (fun ζ hζ ↦ (hH_w_bel ζ hζ).1) (fun ζ hζ ↦ (hH_w_bel ζ hζ).2)
    hcov.2.2.2.1 (fun ζ _ ↦ (hcov.2.2.2.2.2 ζ).trans hKt_half) hcov.2.2.2.2.1
  have hlogH : Real.log ‖deriv H 0‖ =
      Real.log ‖deriv φ 0‖ - Real.log ‖(deriv ψ_t a)⁻¹‖ + Real.log ‖deriv w a‖ := by
    rw [hH_deriv0, norm_mul, norm_mul, norm_inv,
      Real.log_mul (mul_ne_zero (norm_ne_zero_iff.mpr hψ_t.deriv_ne_zero_base)
        (norm_ne_zero_iff.mpr hdw_ne)) (norm_ne_zero_iff.mpr hdφ0_ne),
      Real.log_mul (norm_ne_zero_iff.mpr hψ_t.deriv_ne_zero_base)
        (norm_ne_zero_iff.mpr hdw_ne), Real.log_inv]
    ring
  have hmul_la := mul_le_mul_of_nonneg_left hla (show (0 : ℝ) ≤ L ^ 2 / (2 * Real.pi) by positivity)
  have hre_term : L ^ 2 / (2 * Real.pi) * (-2 * ∫ ζ in ball (0 : ℂ) 1, (ν ζ / ζ ^ 2).re) =
      4 * Real.pi * (∫ z in φ '' (ball (0 : ℂ) 1 \ {0}), (μ z * q_fin z).re) := by
    rw [← hcov.2.1]; ring
  have hsq_term : L ^ 2 / (2 * Real.pi) * (4 * ∫ ζ in ball (0 : ℂ) 1, ‖ν ζ‖ ^ 2 / ‖ζ‖ ^ 2) ≤
      (2 * L ^ 2 / r_fin ^ 2 * K ^ 2) * t ^ 2 := by
    calc L ^ 2 / (2 * Real.pi) * (4 * ∫ ζ in ball (0 : ℂ) 1, ‖ν ζ‖ ^ 2 / ‖ζ‖ ^ 2)
        ≤ L ^ 2 / (2 * Real.pi) * (4 * (Real.pi / r_fin ^ 2 * (K * t) ^ 2)) := by
            gcongr; exact hcov.2.2.1
      _ = (2 * L ^ 2 / r_fin ^ 2 * K ^ 2) * t ^ 2 := by field_simp [Real.pi_ne_zero]; ring
  have hlhs : L ^ 2 / (2 * Real.pi) * (2 * Real.pi * Real.log ‖deriv H 0‖) =
      L ^ 2 * (Real.log ‖deriv φ 0‖ - Real.log ‖(deriv ψ_t a)⁻¹‖ + Real.log ‖deriv w a‖) := by
    rw [hlogH]; field_simp [Real.pi_ne_zero]
  rw [hlhs, mul_add (L ^ 2 / (2 * Real.pi)), hre_term] at hmul_la
  linarith

private theorem strebel_inf_pole_bound {L_inf R_rad r_inf K t : ℝ}
    {g ψ_inf_t w μ q_inf : ℂ → ℂ} {eW : ℂ ≃ₜ ℂ}
    (hR_rad : 0 < R_rad) (hr : r_inf ∈ Ioo (0 : ℝ) 1) (hK : 0 < K) (ht : 0 ≤ t)
    (hKt_half : K * t ≤ 2⁻¹)
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hg_inj : InjOn g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 0)
    (hg_map : ∀ ζ ∈ ball (0 : ℂ) r_inf, g ζ ∈ ball (0 : ℂ) (1 / (2 * R_rad)))
    (hw_cd : ContDiff ℝ 1 w) (hw_bel : ∀ z, conjWirtingerDeriv w z 1 = μ z * wirtingerDeriv w z 1)
    (hw_w : ∀ z, wirtingerDeriv w z 1 ≠ 0)
    (hW_eq : ∀ u, eW u = if u = 0 then 0 else (w u⁻¹)⁻¹)
    (hW_cd : ContDiff ℝ 1 (fun u ↦ if u = 0 then 0 else (w u⁻¹)⁻¹))
    (hw_inv_ne0 : ∀ u : ℂ, u ≠ 0 → w u⁻¹ ≠ 0)
    (hW_hol : DifferentiableOn ℂ (fun u ↦ if u = 0 then 0 else (w u⁻¹)⁻¹)
      (ball (0 : ℂ) (1 / (2 * R_rad))))
    (hW0 : (if (0 : ℂ) = 0 then 0 else (w (0 : ℂ)⁻¹)⁻¹) = 0)
    (hWd0 : deriv (fun u ↦ if u = 0 then 0 else (w u⁻¹)⁻¹) 0 = 1)
    (hμ_cont : Continuous μ) (hμ_R : ∀ z : ℂ, ‖z‖ > R_rad → μ z = 0)
    (hμ_Kt : ∀ z, ‖μ z‖ ≤ K * t)
    (hΩ_open : IsOpen ((fun u ↦ if u = 0 then 0 else (w u⁻¹)⁻¹) '' (g '' ball (0 : ℂ) 1)))
    (h0_mem : (0 : ℂ) ∈ (fun u ↦ if u = 0 then 0 else (w u⁻¹)⁻¹) '' (g '' ball (0 : ℂ) 1))
    (hψ_inf_t : TauCeti.IsNormalizedRiemannMapOn ψ_inf_t
      ((fun u ↦ if u = 0 then 0 else (w u⁻¹)⁻¹) '' (g '' ball (0 : ℂ) 1)) 0)
    (hq_pull : ∀ ζ ∈ ball (0 : ℂ) 1 \ {0},
      q_inf (g ζ)⁻¹ =
        -(((L_inf : ℂ) / (2 * Real.pi)) ^ 2) / ((deriv (fun x ↦ (g x)⁻¹) ζ) ^ 2 * ζ ^ 2)) :
    L_inf ^ 2 * (Real.log ‖deriv g 0‖ - Real.log ‖(deriv ψ_inf_t 0)⁻¹‖) ≤
      4 * Real.pi * (∫ z in (fun ζ ↦ (g ζ)⁻¹) '' (ball (0 : ℂ) 1 \ {0}), (μ z * q_inf z).re) +
        (2 * L_inf ^ 2 / r_inf ^ 2 * K ^ 2) * t ^ 2 := by
  let W : ℂ → ℂ := fun u ↦ if u = 0 then 0 else (w u⁻¹)⁻¹
  let h_inf : ℂ → ℂ := fun ζ ↦ (g ζ)⁻¹
  let H : ℂ → ℂ := ψ_inf_t ∘ W ∘ g
  let ν : ℂ → ℂ := fun ζ ↦
    if ζ = 0 then 0 else μ (h_inf ζ) * (starRingEnd ℂ (deriv h_inf ζ) / deriv h_inf ζ)
  have hg_ne0 : ∀ ζ ∈ ball (0 : ℂ) 1 \ {0}, g ζ ≠ 0 := fun ζ hζ h0' ↦
    hζ.2 (hg_inj hζ.1 (mem_ball_self one_pos) (h0'.trans hg0.symm))
  have hh_diff : DifferentiableOn ℂ h_inf (ball (0 : ℂ) 1 \ {0}) :=
    (hg_diff.mono sdiff_subset).inv hg_ne0
  have hh_inj : InjOn h_inf (ball (0 : ℂ) 1 \ {0}) := fun ζ₁ hζ₁ ζ₂ hζ₂ heq ↦
    hg_inj hζ₁.1 hζ₂.1 (inv_injective heq)
  have hh_dne : ∀ ζ ∈ ball (0 : ℂ) 1 \ {0}, deriv h_inf ζ ≠ 0 := fun ζ hζ ↦ by
    have hda := (hg_diff.differentiableAt (isOpen_ball.mem_nhds hζ.1)).hasDerivAt.inv (hg_ne0 ζ hζ)
    rw [show deriv h_inf ζ = deriv g⁻¹ ζ from rfl, hda.deriv]
    exact div_ne_zero
      (neg_ne_zero.mpr (TauCeti.deriv_ne_zero_of_injOn hg_diff isOpen_ball hg_inj hζ.1))
      (pow_ne_zero 2 (hg_ne0 ζ hζ))
  have hH_maps : ∀ ζ ∈ ball (0 : ℂ) 1, W (g ζ) ∈ W '' (g '' ball (0 : ℂ) 1) :=
    fun ζ hζ ↦ ⟨g ζ, ⟨ζ, hζ, rfl⟩, rfl⟩
  have hH_cd : ContDiffOn ℝ 1 H (ball (0 : ℂ) 1) :=
    ((hψ_inf_t.differentiableOn.contDiffOn hΩ_open).restrict_scalars ℝ).comp
      (hW_cd.contDiffOn.comp
        ((hg_diff.contDiffOn isOpen_ball).restrict_scalars ℝ) (mapsTo_univ _ _))
      hH_maps
  have hW_inj : InjOn W (g '' ball (0 : ℂ) 1) := fun u₁ _ u₂ _ h ↦
    eW.injective (by rw [hW_eq, hW_eq]; exact h)
  have hH_bij : BijOn H (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    hψ_inf_t.bijOn.comp (hW_inj.bijOn_image.comp hg_inj.bijOn_image)
  have hW0' : W 0 = 0 := hW0
  have hWd0' : deriv W 0 = 1 := hWd0
  have hH0 : H 0 = 0 := by simp only [H, comp_apply, hg0, hW0', hψ_inf_t.map_base]
  have hH_hol : DifferentiableOn ℂ H (ball (0 : ℂ) r_inf) := by
    have hsub : ball (0 : ℂ) r_inf ⊆ ball (0 : ℂ) 1 := ball_subset_ball hr.2.le
    exact hψ_inf_t.differentiableOn.comp
      (hW_hol.comp (hg_diff.mono hsub) hg_map) (fun ζ hζ ↦ hH_maps ζ (hsub hζ))
  have hinv2R_pos : (0 : ℝ) < 1 / (2 * R_rad) := by positivity
  have hH_deriv0 : deriv H 0 = deriv ψ_inf_t 0 * deriv g 0 := by
    have hd1 : HasDerivAt g (deriv g 0) 0 :=
      (hg_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hd2 : HasDerivAt W (deriv W 0) (g 0) := by
      rw [hg0]
      exact (hW_hol.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hinv2R_pos))).hasDerivAt
    have hd3 : HasDerivAt ψ_inf_t (deriv ψ_inf_t 0) ((W ∘ g) 0) := by
      rw [comp_apply, hg0, hW0']
      exact (hψ_inf_t.differentiableOn.differentiableAt (hΩ_open.mem_nhds h0_mem)).hasDerivAt
    simpa [H, comp_assoc, hWd0', one_mul] using (hd3.comp (0 : ℂ) (hd2.comp (0 : ℂ) hd1)).deriv
  have hdg0_ne : deriv g 0 ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hg_diff isOpen_ball hg_inj (mem_ball_self one_pos)
  have hH_d0 : deriv H 0 ≠ 0 := by
    rw [hH_deriv0]; exact mul_ne_zero hψ_inf_t.deriv_ne_zero_base hdg0_ne
  have hH_w_bel : ∀ ζ ∈ ball (0 : ℂ) 1,
      wirtingerDeriv H ζ 1 ≠ 0 ∧ conjWirtingerDeriv H ζ 1 = ν ζ * wirtingerDeriv H ζ 1 := by
    intro ζ hζ
    by_cases hζ0 : ζ = 0
    · subst hζ0
      have hda := hH_hol.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr.1))
      rw [wirtingerDeriv_of_differentiableAt_complex hda,
        conjWirtingerDeriv_of_differentiableAt_complex hda]
      simp [ν, hH_d0]
    · have hζS : ζ ∈ ball (0 : ℂ) 1 \ {0} := ⟨hζ, hζ0⟩
      have hev : H =ᶠ[𝓝 ζ] ((ψ_inf_t ∘ Inv.inv) ∘ w ∘ h_inf) :=
        Filter.eventually_of_mem ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hζS)
          fun x hx ↦ by simp [H, W, h_inf, hg_ne0 x hx]
      have hfd_eq : fderiv ℝ H ζ = fderiv ℝ ((ψ_inf_t ∘ Inv.inv) ∘ w ∘ h_inf) ζ := hev.fderiv_eq
      have hw_eq : wirtingerDeriv H ζ 1 =
          wirtingerDeriv ((ψ_inf_t ∘ Inv.inv) ∘ w ∘ h_inf) ζ 1 := by
        simp only [wirtingerDeriv_apply, hfd_eq]
      have hc_eq : conjWirtingerDeriv H ζ 1 =
          conjWirtingerDeriv ((ψ_inf_t ∘ Inv.inv) ∘ w ∘ h_inf) ζ 1 := by
        simp only [conjWirtingerDeriv_apply, hfd_eq]
      have hwz_ne : w (h_inf ζ) ≠ 0 := hw_inv_ne0 (g ζ) (hg_ne0 ζ hζS)
      have hmem : (w (h_inf ζ))⁻¹ ∈ W '' (g '' ball (0 : ℂ) 1) := by
        have h1 : (w (h_inf ζ))⁻¹ = W (g ζ) := by simp [W, h_inf, hg_ne0 ζ hζS]
        rw [h1]; exact hH_maps ζ hζ
      have hda_ψinv : DifferentiableAt ℂ (ψ_inf_t ∘ Inv.inv) (w (h_inf ζ)) :=
        (hψ_inf_t.differentiableOn.differentiableAt (hΩ_open.mem_nhds hmem)).comp _
          (differentiableAt_inv hwz_ne)
      obtain ⟨hwH, hcH⟩ := wirtinger_comp_holo
        (hh_diff.differentiableAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hζS))
        (hw_cd.differentiable one_ne_zero _) hda_ψinv
      have hdψinv : deriv (ψ_inf_t ∘ Inv.inv) (w (h_inf ζ)) ≠ 0 := by
        have hdψ : deriv ψ_inf_t (w (h_inf ζ))⁻¹ ≠ 0 :=
          TauCeti.deriv_ne_zero_of_injOn hψ_inf_t.differentiableOn hΩ_open hψ_inf_t.injOn hmem
        have hch := ((hψ_inf_t.differentiableOn.differentiableAt
          (hΩ_open.mem_nhds hmem)).hasDerivAt.comp (w (h_inf ζ)) (hasDerivAt_inv hwz_ne)).deriv
        rw [hch]
        exact mul_ne_zero hdψ (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hwz_ne)))
      have hdh : deriv h_inf ζ ≠ 0 := hh_dne ζ hζS
      rw [hw_eq, hc_eq, hwH, hcH, hw_bel]
      refine ⟨mul_ne_zero (mul_ne_zero hdψinv hdh) (hw_w _), ?_⟩
      simp only [ν, hζ0, ↓reduceIte]; field_simp [hdh]
  have hgt_inf : ∀ ζ ∈ ball (0 : ℂ) r_inf \ {0}, ‖h_inf ζ‖ > R_rad := fun ζ hζ ↦ by
    have hlt : ‖g ζ‖ < 1 / (2 * R_rad) := by simpa [mem_ball_zero_iff] using hg_map ζ hζ.1
    have hpos : 0 < ‖g ζ‖ := norm_pos_iff.mpr (hg_ne0 ζ ⟨(ball_subset_ball hr.2.le) hζ.1, hζ.2⟩)
    rw [show ‖h_inf ζ‖ = ‖g ζ‖⁻¹ from norm_inv _]
    have h1 : 2 * R_rad < ‖g ζ‖⁻¹ := by
      rw [lt_inv_comm₀ (by positivity) hpos]; simpa [one_div] using hlt
    linarith
  have hcov := beltrami_disc_integral_eq hr.1 (mul_nonneg hK.le ht) hh_diff hh_inj hh_dne
    hμ_cont (fun ζ hζ ↦ hμ_R _ (hgt_inf ζ hζ)) hμ_Kt hq_pull
  have hla := beltrami_length_area_bound hr.1 hr.2 hH_cd hH_bij hH0 hH_hol hH_d0
    (fun ζ hζ ↦ (hH_w_bel ζ hζ).1) (fun ζ hζ ↦ (hH_w_bel ζ hζ).2)
    hcov.2.2.2.1 (fun ζ _ ↦ (hcov.2.2.2.2.2 ζ).trans hKt_half) hcov.2.2.2.2.1
  have hlogH : Real.log ‖deriv H 0‖ = Real.log ‖deriv g 0‖ - Real.log ‖(deriv ψ_inf_t 0)⁻¹‖ := by
    rw [hH_deriv0, norm_mul, norm_inv,
      Real.log_mul (norm_ne_zero_iff.mpr hψ_inf_t.deriv_ne_zero_base)
        (norm_ne_zero_iff.mpr hdg0_ne), Real.log_inv]
    ring
  have hmul_la := mul_le_mul_of_nonneg_left hla
    (show (0 : ℝ) ≤ L_inf ^ 2 / (2 * Real.pi) by positivity)
  have hre_term : L_inf ^ 2 / (2 * Real.pi) * (-2 * ∫ ζ in ball (0 : ℂ) 1, (ν ζ / ζ ^ 2).re) =
      4 * Real.pi * (∫ z in h_inf '' (ball (0 : ℂ) 1 \ {0}), (μ z * q_inf z).re) := by
    rw [← hcov.2.1]; ring
  have hsq_term : L_inf ^ 2 / (2 * Real.pi) * (4 * ∫ ζ in ball (0 : ℂ) 1, ‖ν ζ‖ ^ 2 / ‖ζ‖ ^ 2) ≤
      (2 * L_inf ^ 2 / r_inf ^ 2 * K ^ 2) * t ^ 2 := by
    calc L_inf ^ 2 / (2 * Real.pi) * (4 * ∫ ζ in ball (0 : ℂ) 1, ‖ν ζ‖ ^ 2 / ‖ζ‖ ^ 2)
        ≤ L_inf ^ 2 / (2 * Real.pi) * (4 * (Real.pi / r_inf ^ 2 * (K * t) ^ 2)) := by
            gcongr; exact hcov.2.2.1
      _ = (2 * L_inf ^ 2 / r_inf ^ 2 * K ^ 2) * t ^ 2 := by field_simp [Real.pi_ne_zero]; ring
  have hlhs : L_inf ^ 2 / (2 * Real.pi) * (2 * Real.pi * Real.log ‖deriv H 0‖) =
      L_inf ^ 2 * (Real.log ‖deriv g 0‖ - Real.log ‖(deriv ψ_inf_t 0)⁻¹‖) := by
    rw [hlogH]; field_simp [Real.pi_ne_zero]
  rw [hlhs, mul_add (L_inf ^ 2 / (2 * Real.pi)), hre_term] at hmul_la
  linarith

/-! ### 4. Main Variational Inequality for an Extremal Disc Packing -/

/-- For a maximizer `Φ_star` of `strebelEnergy`, there exist simple-pole coefficients `α : A → ℂ`
such that `q_ext - R` is locally integrable on `(A : Set ℂ)ᶜ` and satisfies the first-order
variational inequality `0 ≤ ∫ Re(μ₀ (q_ext - R))` against every smooth compactly supported
Beltrami differential `μ₀` on `(A : Set ℂ)ᶜ`. -/
theorem exists_rational_variational_ineq_of_maximizer
    {A : Finset ℂ} (h0 : (0 : ℂ) ∈ A) (h1 : (1 : ℂ) ∈ A)
    {L_fin : ℂ → ℝ} {L_inf : ℝ}
    {Φ_star : AdmissibleDiscs A}
    (hmax : ∀ Φ : AdmissibleDiscs A,
      strebelEnergy A L_fin L_inf Φ ≤ strebelEnergy A L_fin L_inf Φ_star) :
    let U_fin : A → Set ℂ := fun a ↦ Φ_star.φ a.1 '' ball (0 : ℂ) 1
    let ψ_fin : A → ℂ → ℂ := fun a ↦
      (DifferentiableOn.toOpenPartialHomeomorph (Φ_star.φ_diff a.1 a.2) isOpen_ball
        (Φ_star.φ_inj a.1 a.2)).symm
    let q_fin : A → ℂ → ℂ := fun a z ↦
      -(((L_fin a.1 : ℂ) / (2 * Real.pi)) ^ 2) * (deriv (ψ_fin a) z) ^ 2 / (ψ_fin a z) ^ 2
    let U_inf_C : Set ℂ := (fun ζ : ℂ ↦ (Φ_star.g ζ)⁻¹) '' (ball (0 : ℂ) 1 \ {0})
    let ψ_inf : ℂ → ℂ :=
      (DifferentiableOn.toOpenPartialHomeomorph Φ_star.g_diff isOpen_ball Φ_star.g_inj).symm
    let q_inf : ℂ → ℂ := fun z ↦
      -(((L_inf : ℂ) / (2 * Real.pi)) ^ 2) * (deriv ψ_inf z⁻¹) ^ 2 / (z ^ 4 * (ψ_inf z⁻¹) ^ 2)
    let q_ext : ℂ → ℂ := fun z ↦
      (∑ a : A, (U_fin a \ {a.1}).indicator (q_fin a) z) + U_inf_C.indicator q_inf z
    ∃ α : A → ℂ,
      let R : ℂ → ℂ := fun z ↦
        (-∑ a : A, (((L_fin a.1 : ℂ) / (2 * Real.pi)) ^ 2) / (z - a.1) ^ 2) -
          ∑ a : A, α a / (z - a.1)
      LocallyIntegrableOn (fun z ↦ q_ext z - R z) (A : Set ℂ)ᶜ ∧
      (∀ (μ₀ : ℂ → ℂ), ContDiff ℝ ∞ μ₀ → HasCompactSupport μ₀ → tsupport μ₀ ⊆ (A : Set ℂ)ᶜ →
        0 ≤ ∫ z, (μ₀ z * (q_ext z - R z)).re) := by
  classical
  intro U_fin ψ_fin q_fin U_inf_C ψ_inf q_inf q_ext
  obtain ⟨B⟩ := exists_poleFixingBumps A
  set R₀ : ℂ → ℂ := fun z ↦
    -∑ a : A, (((L_fin a.1 : ℂ) / (2 * Real.pi)) ^ 2) / (z - a.1) ^ 2
  set β : A → ℂ := fun b ↦ ∫ z, B.η b z * (q_ext z - R₀ z)
  set α : A → ℂ := fun a ↦ (Real.pi : ℂ)⁻¹ * ∑ b : A, β b * B.invMatrix b a
  set R : ℂ → ℂ := fun z ↦ R₀ z - ∑ a : A, α a / (z - a.1)
  refine ⟨α, ?_⟩
  have hball_sc : IsSimplyConnected (ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).isSimplyConnected ⟨0, mem_ball_self one_pos⟩
  have hU_open : ∀ a : A, IsOpen (U_fin a) := fun a ↦
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
      (Φ_star.φ_diff a.1 a.2) (Φ_star.φ_inj a.1 a.2)
  have hU_sc : ∀ a : A, IsSimplyConnected (U_fin a) := fun a ↦
    TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn isOpen_ball hball_sc
      (Φ_star.φ_diff a.1 a.2) (Φ_star.φ_inj a.1 a.2)
  have himg_fin : ∀ a : A, Φ_star.φ a.1 '' (ball (0 : ℂ) 1 \ {0}) = U_fin a \ {a.1} := fun a ↦ by
    ext w; constructor
    · rintro ⟨ζ, ⟨hζ, hζ0⟩, rfl⟩
      exact ⟨⟨ζ, hζ, rfl⟩, fun h0' ↦ hζ0
        (Φ_star.φ_inj a.1 a.2 hζ (mem_ball_self one_pos)
          (h0'.trans (Φ_star.φ_zero a.1 a.2).symm))⟩
    · rintro ⟨⟨ζ, hζ, rfl⟩, hne⟩
      refine ⟨ζ, ⟨hζ, fun h0' ↦ hne ?_⟩, rfl⟩
      have h0'' : ζ = 0 := h0'
      rw [h0'', Φ_star.φ_zero a.1 a.2]; rfl
  set U_inf_inv : Set ℂ := Φ_star.g '' ball (0 : ℂ) 1
  have hUinf_open : IsOpen U_inf_inv :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball Φ_star.g_diff Φ_star.g_inj
  have hUinf_sc : IsSimplyConnected U_inf_inv :=
    TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn isOpen_ball hball_sc
      Φ_star.g_diff Φ_star.g_inj
  have hq_fin_pull : ∀ (a : A) (ζ : ℂ), ζ ∈ ball (0 : ℂ) 1 \ {0} →
      q_fin a (Φ_star.φ a.1 ζ) =
        -(((L_fin a.1 : ℂ) / (2 * Real.pi)) ^ 2) / ((deriv (Φ_star.φ a.1) ζ) ^ 2 * ζ ^ 2) := by
    intro a ζ hζ
    let e := DifferentiableOn.toOpenPartialHomeomorph (Φ_star.φ_diff a.1 a.2) isOpen_ball
      (Φ_star.φ_inj a.1 a.2)
    have hψ_val : ψ_fin a (Φ_star.φ a.1 ζ) = ζ := by
      simpa [e, ψ_fin] using e.left_inv (by simpa [e] using hζ.1)
    have hψ_der : deriv (ψ_fin a) (Φ_star.φ a.1 ζ) = (deriv (Φ_star.φ a.1) ζ)⁻¹ :=
      deriv_symm_eq_inv (Φ_star.φ_diff a.1 a.2) isOpen_ball (Φ_star.φ_inj a.1 a.2) hζ.1
    have hd_ne : deriv (Φ_star.φ a.1) ζ ≠ 0 :=
      TauCeti.deriv_ne_zero_of_injOn (Φ_star.φ_diff a.1 a.2) isOpen_ball
        (Φ_star.φ_inj a.1 a.2) hζ.1
    simp only [q_fin, hψ_val, hψ_der]
    field_simp [hd_ne, hζ.2, pi_ne_zero_C]
  set h_inf : ℂ → ℂ := fun ζ ↦ (Φ_star.g ζ)⁻¹
  have hg_ne0 : ∀ ζ ∈ ball (0 : ℂ) 1 \ {0}, Φ_star.g ζ ≠ 0 := fun ζ hζ h0' ↦
    hζ.2 (Φ_star.g_inj hζ.1 (mem_ball_self one_pos) (h0'.trans Φ_star.g_zero.symm))
  have hh_inf_diff : DifferentiableOn ℂ h_inf (ball (0 : ℂ) 1 \ {0}) :=
    (Φ_star.g_diff.mono sdiff_subset).inv hg_ne0
  have hh_inf_inj : InjOn h_inf (ball (0 : ℂ) 1 \ {0}) := fun ζ₁ hζ₁ ζ₂ hζ₂ heq ↦
    Φ_star.g_inj hζ₁.1 hζ₂.1 (inv_injective heq)
  have hUinf_C_open : IsOpen U_inf_C :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn
      (isOpen_ball.sdiff isClosed_singleton) hh_inf_diff hh_inf_inj
  have hh_inf_deriv : ∀ ζ ∈ ball (0 : ℂ) 1 \ {0},
      deriv h_inf ζ = -deriv Φ_star.g ζ / (Φ_star.g ζ) ^ 2 := fun ζ hζ ↦
    ((Φ_star.g_diff.differentiableAt (isOpen_ball.mem_nhds hζ.1)).hasDerivAt.inv
      (hg_ne0 ζ hζ)).deriv
  have hh_inf_dne : ∀ ζ ∈ ball (0 : ℂ) 1 \ {0}, deriv h_inf ζ ≠ 0 := fun ζ hζ ↦ by
    rw [hh_inf_deriv ζ hζ]
    exact div_ne_zero
      (neg_ne_zero.mpr (TauCeti.deriv_ne_zero_of_injOn Φ_star.g_diff isOpen_ball Φ_star.g_inj hζ.1))
      (pow_ne_zero 2 (hg_ne0 ζ hζ))
  have hq_inf_pull : ∀ ζ ∈ ball (0 : ℂ) 1 \ {0},
      q_inf (h_inf ζ) =
        -(((L_inf : ℂ) / (2 * Real.pi)) ^ 2) / ((deriv h_inf ζ) ^ 2 * ζ ^ 2) := by
    intro ζ hζ
    let eg := DifferentiableOn.toOpenPartialHomeomorph Φ_star.g_diff isOpen_ball Φ_star.g_inj
    have hψ_val : ψ_inf (Φ_star.g ζ) = ζ := by
      simpa [eg, ψ_inf] using eg.left_inv (by simpa [eg] using hζ.1)
    have hψ_der : deriv ψ_inf (Φ_star.g ζ) = (deriv Φ_star.g ζ)⁻¹ :=
      deriv_symm_eq_inv Φ_star.g_diff isOpen_ball Φ_star.g_inj hζ.1
    have hdg : deriv Φ_star.g ζ ≠ 0 :=
      TauCeti.deriv_ne_zero_of_injOn Φ_star.g_diff isOpen_ball Φ_star.g_inj hζ.1
    have hgz : Φ_star.g ζ ≠ 0 := hg_ne0 ζ hζ
    simp only [q_inf, h_inf, inv_inv, hψ_val, hψ_der, hh_inf_deriv ζ hζ]
    field_simp [hdg, hgz, hζ.2, pi_ne_zero_C]
  have hsupp_int : ∀ (f : ℂ → ℂ) (R_f δ_f M : ℝ), 0 < R_f → 0 < δ_f → 0 ≤ M → Continuous f →
      (∀ z : ℂ, ‖z‖ > R_f → f z = 0) →
      (∀ a ∈ A, ∀ z ∈ ball a δ_f, f z = 0) →
      (∀ z : ℂ, ‖f z‖ ≤ M) →
      (∀ a : A, IntegrableOn (fun z ↦ f z * q_fin a z) (U_fin a \ {a.1})) ∧
      IntegrableOn (fun z ↦ f z * q_inf z) U_inf_C ∧
      Integrable (fun z ↦ f z * q_ext z) ∧
      Integrable (fun z ↦ f z * R₀ z) ∧
      (∀ a : A, Integrable (fun z ↦ (a.1 - z)⁻¹ * f z)) ∧
      (∀ a : A, Integrable (fun z ↦ ((a.1 - z) ^ 2)⁻¹ * f z)) := by
    intro f R_f δ_f M hR_f hδ_f hM hf_cont hf_R hf_A hf_le
    have hfin_int : ∀ a : A, IntegrableOn (fun z ↦ f z * q_fin a z) (U_fin a \ {a.1}) := fun a ↦ by
      obtain ⟨r, hr_Ioo, hr_map⟩ :=
        exists_strebel_ball_radius hδ_f (Φ_star.φ_diff a.1 a.2) (Φ_star.φ_zero a.1 a.2)
      rw [← himg_fin a]
      exact (beltrami_disc_integral_eq hr_Ioo.1 hM
        ((Φ_star.φ_diff a.1 a.2).mono sdiff_subset) ((Φ_star.φ_inj a.1 a.2).mono sdiff_subset)
        (fun ζ hζ ↦ TauCeti.deriv_ne_zero_of_injOn (Φ_star.φ_diff a.1 a.2) isOpen_ball
          (Φ_star.φ_inj a.1 a.2) hζ.1)
        hf_cont (fun ζ hζ ↦ hf_A a.1 a.2 _ (hr_map ζ hζ.1)) hf_le
        (hq_fin_pull a)).1
    have hinf_int : IntegrableOn (fun z ↦ f z * q_inf z) U_inf_C := by
      obtain ⟨r, hr_Ioo, hr_map⟩ :=
        exists_strebel_ball_radius (show (0 : ℝ) < 1 / (2 * R_f) by positivity)
          Φ_star.g_diff Φ_star.g_zero
      exact (beltrami_disc_integral_eq hr_Ioo.1 hM hh_inf_diff hh_inf_inj hh_inf_dne hf_cont
        (fun ζ hζ ↦ by
          refine hf_R (h_inf ζ) ?_
          have hlt : ‖Φ_star.g ζ‖ < 1 / (2 * R_f) := by
            simpa [mem_ball_zero_iff] using hr_map ζ hζ.1
          have hpos : 0 < ‖Φ_star.g ζ‖ := norm_pos_iff.mpr (hg_ne0 ζ ⟨
            (ball_subset_ball hr_Ioo.2.le) hζ.1, hζ.2⟩)
          rw [show ‖h_inf ζ‖ = ‖Φ_star.g ζ‖⁻¹ from norm_inv _]
          have h1 : 2 * R_f < ‖Φ_star.g ζ‖⁻¹ := by
            rw [lt_inv_comm₀ (by positivity) hpos]; simpa [one_div] using hlt
          linarith)
        hf_le hq_inf_pull).1
    have hq_ext_int : Integrable (fun z ↦ f z * q_ext z) := by
      have hsplit : (fun z ↦ f z * q_ext z) =
          (fun z ↦ (∑ a : A, (U_fin a \ {a.1}).indicator (fun z ↦ f z * q_fin a z) z) +
            U_inf_C.indicator (fun z ↦ f z * q_inf z) z) := by
        ext z; simp only [q_ext, mul_add, Finset.mul_sum]; congr 1
        · refine Finset.sum_congr rfl fun a _ ↦ by
            by_cases hz : z ∈ U_fin a \ {a.1} <;> simp [hz]
        · by_cases hz : z ∈ U_inf_C <;> simp [hz]
      rw [hsplit]
      refine (integrable_finsetSum _ fun a _ ↦ ?_).add ?_
      · rw [integrable_indicator_iff ((hU_open a).sdiff isClosed_singleton).measurableSet]
        exact hfin_int a
      · rw [integrable_indicator_iff hUinf_C_open.measurableSet]; exact hinf_int
    have hkern_int : ∀ (a : A) (k : ℕ),
        Integrable (fun z ↦ ((z - a.1) ^ k)⁻¹ * f z) := fun a k ↦ by
      have hcont : Continuous (fun z ↦ ((z - a.1) ^ k)⁻¹ * f z) := by
        rw [continuous_iff_continuousAt]; intro z
        by_cases hz : z ∈ ball a.1 δ_f
        · have hev : (fun x ↦ ((x - a.1) ^ k)⁻¹ * f x) =ᶠ[𝓝 z] fun _ ↦ 0 :=
            Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun x hx ↦ by
              simp [hf_A a.1 a.2 x hx]
          exact continuousAt_const.congr hev.symm
        · have hne : z - a.1 ≠ 0 := fun h0' ↦
            hz (by rw [sub_eq_zero.mp h0']; exact mem_ball_self hδ_f)
          exact (((continuousAt_id.sub continuousAt_const).pow k).inv₀
            (pow_ne_zero k hne)).mul hf_cont.continuousAt
      have hcpt : HasCompactSupport (fun z ↦ ((z - a.1) ^ k)⁻¹ * f z) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) R_f)
          fun z hz ↦ by
            rw [mem_closedBall_zero_iff]; by_contra hgt; push Not at hgt
            exact hz (by simp [hf_R z hgt])
      exact hcont.integrable_of_hasCompactSupport hcpt
    have hR₀_int : Integrable (fun z ↦ f z * R₀ z) := by
      have hsplit : (fun z ↦ f z * R₀ z) =
          fun z ↦ -∑ a : A, (((L_fin a.1 : ℂ) / (2 * Real.pi)) ^ 2) *
            (((z - a.1) ^ 2)⁻¹ * f z) := by
        ext z; simp only [R₀, mul_neg, Finset.mul_sum, div_eq_mul_inv]; congr 1
        refine Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hsplit]
      exact (integrable_finsetSum _ fun a _ ↦ (hkern_int a 2).const_mul _).neg
    refine ⟨hfin_int, hinf_int, hq_ext_int, hR₀_int, fun a ↦ ?_, fun a ↦ ?_⟩
    · have heq : (fun z ↦ (a.1 - z)⁻¹ * f z) = fun z ↦ -(((z - a.1) ^ 1)⁻¹ * f z) := by
        ext z; rw [pow_one, ← neg_sub z a.1, inv_neg, neg_mul]
      rw [heq]; exact (hkern_int a 1).neg
    · have heq : (fun z ↦ ((a.1 - z) ^ 2)⁻¹ * f z) = fun z ↦ ((z - a.1) ^ 2)⁻¹ * f z := by
        ext z; rw [show (a.1 - z) ^ 2 = (z - a.1) ^ 2 by ring]
      rw [heq]; exact hkern_int a 2
  have hcompact_int : ∀ {f : ℂ → ℂ}, Continuous f → HasCompactSupport f →
      tsupport f ⊆ (A : Set ℂ)ᶜ →
      Integrable (fun z ↦ f z * (q_ext z - R₀ z)) ∧
      Integrable (fun z ↦ f z * (q_ext z - R z)) ∧
      (∀ a : A, Integrable (fun z ↦ (a.1 - z)⁻¹ * f z)) := by
    intro f hf_cont hf_cpt hf_supp
    obtain ⟨R_f, δ_f, M_f, hR_f, hδ_f, hM_f, hf_R, hf_A, hf_le⟩ :=
      exists_support_radii hf_cont hf_cpt hf_supp
    obtain ⟨_, _, hq, hR₀, hinv, _⟩ :=
      hsupp_int f R_f δ_f M_f hR_f hδ_f hM_f hf_cont hf_R hf_A hf_le
    have hdiff0 : Integrable (fun z ↦ f z * (q_ext z - R₀ z)) :=
      (hq.sub hR₀).congr (Eventually.of_forall fun z ↦ by simp [mul_sub])
    have hpoles : Integrable (fun z ↦ f z * ∑ a : A, α a / (z - a.1)) := by
      have heq : (fun z ↦ f z * ∑ a : A, α a / (z - a.1)) =
          fun z ↦ ∑ a : A, (-α a) * ((a.1 - z)⁻¹ * f z) := by
        ext z; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [div_eq_mul_inv, ← neg_sub a.1 z, inv_neg]; ring
      rw [heq]; exact integrable_finsetSum _ fun a _ ↦ (hinv a).const_mul _
    have hdiffR : Integrable (fun z ↦ f z * (q_ext z - R z)) := by
      have heq : (fun z ↦ f z * (q_ext z - R z)) =
          fun z ↦ f z * (q_ext z - R₀ z) + f z * ∑ a : A, α a / (z - a.1) := by
        ext z; simp only [R]; ring
      rw [heq]; exact hdiff0.add hpoles
    exact ⟨hdiff0, hdiffR, hinv⟩
  constructor
  · intro z₀ hz₀
    obtain ⟨δ, hδ, χ, hχ_cont, hχ_one, hχ_R, hχ_A, hχ_le⟩ := strebel_bump_exists hz₀
    obtain ⟨_, _, hq, hR₀, hinv, _⟩ := hsupp_int χ (‖z₀‖ + 2 * δ) δ 1
      (by positivity) hδ zero_le_one hχ_cont hχ_R hχ_A hχ_le
    have hχ_diff : Integrable (fun z ↦ χ z * (q_ext z - R z)) := by
      have hpoles : Integrable (fun z ↦ χ z * ∑ a : A, α a / (z - a.1)) := by
        have heq : (fun z ↦ χ z * ∑ a : A, α a / (z - a.1)) =
            fun z ↦ ∑ a : A, (-α a) * ((a.1 - z)⁻¹ * χ z) := by
          ext z; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [div_eq_mul_inv, ← neg_sub a.1 z, inv_neg]; ring
        rw [heq]; exact integrable_finsetSum _ fun a _ ↦ (hinv a).const_mul _
      have heq : (fun z ↦ χ z * (q_ext z - R z)) =
          fun z ↦ (χ z * q_ext z - χ z * R₀ z) + χ z * ∑ a : A, α a / (z - a.1) := by
        ext z; simp only [R]; ring
      rw [heq]; exact (hq.sub hR₀).add hpoles
    refine ⟨ball z₀ δ, nhdsWithin_le_nhds (ball_mem_nhds z₀ hδ), ?_⟩
    exact IntegrableOn.congr_fun hχ_diff.integrableOn
      (fun z hz ↦ by rw [hχ_one z hz, one_mul]) measurableSet_ball
  · intro μ₀ hμ₀_cd hμ₀_cpt hμ₀_supp
    obtain ⟨t₀, R_rad, δ₀, K, w, c, μ, ht₀, hR_rad, hδ₀, hK, hfam⟩ :=
      exists_poleFixing_beltrami_family A B hμ₀_cd hμ₀_cpt hμ₀_supp
    set c₀ : A → ℂ := fun b ↦ -∑ a : A, B.invMatrix b a * cauchyTransform μ₀ a.1
    have hr_fin_ex : ∀ a : A, ∃ r ∈ Ioo (0 : ℝ) 1,
        ∀ ζ ∈ ball (0 : ℂ) r, Φ_star.φ a.1 ζ ∈ ball a.1 δ₀ := fun a ↦
      exists_strebel_ball_radius hδ₀ (Φ_star.φ_diff a.1 a.2) (Φ_star.φ_zero a.1 a.2)
    choose r_fin hr_fin_Ioo hr_fin_map using hr_fin_ex
    obtain ⟨r_inf, hr_inf_Ioo, hr_inf_map⟩ :=
      exists_strebel_ball_radius (show (0 : ℝ) < 1 / (2 * R_rad) by positivity)
        Φ_star.g_diff Φ_star.g_zero
    have hkern2_bound : ∃ C₂ ≥ 0, ∀ t ∈ Ioo (0 : ℝ) t₀, ∀ a : A,
        ‖(Real.pi : ℂ)⁻¹ * ∫ z, ((a.1 - z) ^ 2)⁻¹ * μ t z‖ ≤ C₂ * t := by
      refine ⟨(Real.pi)⁻¹ * (δ₀ ^ 2)⁻¹ * (Real.pi * R_rad ^ 2) * K, by positivity,
        fun t ht a ↦ ?_⟩
      have hft := hfam t ht
      have hμ_supp : ∀ z : ℂ, z ∉ closedBall (0 : ℂ) R_rad → ((a.1 - z) ^ 2)⁻¹ * μ t z = 0 :=
        fun z hz ↦ by
          rw [mem_closedBall_zero_iff, not_le] at hz; simp [hft.2.2.1 z hz]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hμ_supp, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have hpt : ∀ z ∈ closedBall (0 : ℂ) R_rad,
          ‖((a.1 - z) ^ 2)⁻¹ * μ t z‖ ≤ (δ₀ ^ 2)⁻¹ * (K * t) := fun z _ ↦ by
        by_cases hball : z ∈ ball a.1 δ₀
        · rw [hft.2.2.2.1 a.1 a.2 z hball, mul_zero, norm_zero]
          have : 0 ≤ t := ht.1.le; positivity
        · have hdist : δ₀ ≤ ‖a.1 - z‖ := by
            rw [mem_ball, dist_comm, dist_eq_norm, not_lt] at hball; exact hball
          rw [norm_mul, norm_inv, norm_pow]
          exact mul_le_mul (inv_anti₀ (sq_pos_of_pos hδ₀) (sq_le_sq' (by linarith) hdist))
            (hft.2.2.2.2.1 z) (norm_nonneg _) (by positivity)
      have hvol : volume.real (closedBall (0 : ℂ) R_rad) = Real.pi * R_rad ^ 2 := by
        rw [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal hR_rad.le, ENNReal.coe_toReal, NNReal.coe_real_pi]
        ring
      have hint_le : ‖∫ z in closedBall (0 : ℂ) R_rad, ((a.1 - z) ^ 2)⁻¹ * μ t z‖ ≤
          ((δ₀ ^ 2)⁻¹ * (K * t)) * (Real.pi * R_rad ^ 2) := by
        have h := norm_setIntegral_le_of_norm_le_const (C := (δ₀ ^ 2)⁻¹ * (K * t))
          (measure_closedBall_lt_top (μ := (volume : Measure ℂ)) (x := (0 : ℂ)) (r := R_rad)) hpt
        rwa [hvol] at h
      calc Real.pi⁻¹ * ‖∫ z in closedBall (0 : ℂ) R_rad, ((a.1 - z) ^ 2)⁻¹ * μ t z‖
          ≤ Real.pi⁻¹ * (((δ₀ ^ 2)⁻¹ * (K * t)) * (Real.pi * R_rad ^ 2)) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = Real.pi⁻¹ * (δ₀ ^ 2)⁻¹ * (Real.pi * R_rad ^ 2) * K * t := by ring
    obtain ⟨C₂, hC₂_nn, hC₂⟩ := hkern2_bound
    set t₁ : ℝ := min t₀ (min 1 (1 / (4 * (C₂ + K + 1))))
    have ht₁_pos : 0 < t₁ := lt_min ht₀ (lt_min one_pos (by positivity))
    set C_tot : ℝ :=
      (∑ a : A, 2 * (L_fin a.1) ^ 2 / (r_fin a) ^ 2 * K ^ 2) +
      2 * L_inf ^ 2 / r_inf ^ 2 * K ^ 2 +
      (∑ a : A, (L_fin a.1) ^ 2 * (K + 9 * (C₂ + K) ^ 2))
    have hmain_t : ∀ t ∈ Ioo (0 : ℝ) t₁,
        0 ≤ 4 * Real.pi * (∫ z, (μ t z * (q_ext z - R₀ z)).re) + C_tot * t ^ 2 := by
      intro t ht
      have ht_in : t ∈ Ioo 0 t₀ := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
      have ht_pos : 0 ≤ t := ht.1.le
      have ht_le1 : t ≤ 1 := (ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
      have ht_small : t ≤ 1 / (4 * (C₂ + K + 1)) :=
        (ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
      have hKt_half : K * t ≤ 2⁻¹ := by
        calc K * t ≤ (C₂ + K + 1) * (1 / (4 * (C₂ + K + 1))) := by nlinarith [ht.1]
          _ = 4⁻¹ := by field_simp [show (C₂ + K + 1 : ℝ) ≠ 0 by positivity]
          _ ≤ 2⁻¹ := by norm_num
      obtain ⟨hμ_eq, _, hμ_R, hμ_A, hμ_Kt, _, hw_cd, _, hw_bij, hw_inv_cont,
        hw_bel, hw_w, hw_fix, hw_hol, hw_deriv, hW_hol, hW0, hWd0, _⟩ := hfam t ht_in
      have hμ_cont : Continuous (μ t) := by
        rw [hμ_eq]
        exact (continuous_const.mul hμ₀_cd.continuous).add
          (continuous_finsetSum _ fun b _ ↦ continuous_const.mul (B.contDiff b).continuous)
      let ew : ℂ ≃ₜ ℂ :=
        ⟨⟨w t, invFun (w t), leftInverse_invFun hw_bij.injective,
          rightInverse_invFun hw_bij.surjective⟩, hw_cd.continuous, hw_inv_cont⟩
      obtain ⟨eW, heW_eq, hW_cd, hw_inv_ne0⟩ :=
        inverted_beltrami_homeo hR_rad hw_cd hw_bij hw_inv_cont (hw_fix 0 h0) hW_hol
      set W : ℂ → ℂ := fun u ↦ if u = 0 then 0 else (w t u⁻¹)⁻¹
      have hΩ_props : ∀ a : A,
          IsOpen (w t '' U_fin a) ∧ IsSimplyConnected (w t '' U_fin a) ∧
          w t '' U_fin a ≠ univ ∧ a.1 ∈ w t '' U_fin a := fun a ↦ by
        refine ⟨ew.isOpenMap _ (hU_open a), isSimplyConnected_image_homeo ew (hU_sc a), ?_, ?_⟩
        · intro huniv
          obtain ⟨b, hb, hba⟩ : ∃ b ∈ A, b ≠ a.1 := by
            by_cases ha0 : a.1 = 0
            · exact ⟨1, h1, by rw [ha0]; exact one_ne_zero⟩
            · exact ⟨0, h0, Ne.symm ha0⟩
          obtain ⟨y, hy, hwy⟩ : b ∈ w t '' U_fin a := by rw [huniv]; exact mem_univ b
          rw [hw_bij.injective (hwy.trans (hw_fix b hb).symm)] at hy
          exact Set.disjoint_left.mp (Φ_star.disj_fin a.1 a.2 b hb hba.symm) hy
            ⟨0, mem_ball_self one_pos, Φ_star.φ_zero b hb⟩
        · exact ⟨a.1, ⟨0, mem_ball_self one_pos, Φ_star.φ_zero a.1 a.2⟩, hw_fix a.1 a.2⟩
      choose ψ_t hψ_t using fun a : A ↦
        TauCeti.exists_isNormalizedRiemannMapOn (hΩ_props a).1 (hΩ_props a).2.1
          (hΩ_props a).2.2.1 (hΩ_props a).2.2.2
      have hΩinf_props : IsOpen (W '' U_inf_inv) ∧ IsSimplyConnected (W '' U_inf_inv) ∧
          W '' U_inf_inv ≠ univ ∧ (0 : ℂ) ∈ W '' U_inf_inv := by
        have himg_eq : W '' U_inf_inv = eW '' U_inf_inv := image_congr fun u _ ↦ (heW_eq u).symm
        rw [himg_eq]
        refine ⟨eW.isOpenMap _ hUinf_open, isSimplyConnected_image_homeo eW hUinf_sc, ?_, ?_⟩
        · intro huniv
          obtain ⟨u, hu, heu⟩ : (1 : ℂ) ∈ eW '' U_inf_inv := by rw [huniv]; exact mem_univ 1
          have he1 : eW 1 = 1 := by rw [heW_eq]; simp [W, hw_fix 1 h1]
          rw [eW.injective (heu.trans he1.symm)] at hu
          obtain ⟨ζ, hζ, hgζ⟩ := hu
          have hdisj := Φ_star.disj_inf 1 h1 0 (mem_ball_self one_pos) ζ hζ
          rw [Φ_star.φ_zero 1 h1, hgζ, one_mul] at hdisj; exact hdisj rfl
        · exact ⟨0, ⟨0, mem_ball_self one_pos, Φ_star.g_zero⟩, by rw [heW_eq]; exact hW0⟩
      obtain ⟨ψ_inf_t, hψ_inf_t⟩ :=
        TauCeti.exists_isNormalizedRiemannMapOn hΩinf_props.1 hΩinf_props.2.1
          hΩinf_props.2.2.1 hΩinf_props.2.2.2
      let e_fin : A → OpenPartialHomeomorph ℂ ℂ := fun a ↦
        DifferentiableOn.toOpenPartialHomeomorph (hψ_t a).differentiableOn (hΩ_props a).1
          (hψ_t a).injOn
      let φ_t : ℂ → ℂ → ℂ := fun a z ↦ if ha : a ∈ A then (e_fin ⟨a, ha⟩).symm z else a
      let e_inf : OpenPartialHomeomorph ℂ ℂ :=
        DifferentiableOn.toOpenPartialHomeomorph hψ_inf_t.differentiableOn hΩinf_props.1
          hψ_inf_t.injOn
      let g_t : ℂ → ℂ := e_inf.symm
      have hφ_t_target : ∀ a : A, (e_fin a).target = ball (0 : ℂ) 1 := fun a ↦ by
        rw [DifferentiableOn.toOpenPartialHomeomorph_target, (hψ_t a).image_eq]
      have he_inf_target : e_inf.target = ball (0 : ℂ) 1 := by
        rw [DifferentiableOn.toOpenPartialHomeomorph_target, hψ_inf_t.image_eq]
      have hφ_t_mem : ∀ (a : A) (z : ℂ), z ∈ ball (0 : ℂ) 1 →
          φ_t a.1 z ∈ w t '' U_fin a := fun a z hz ↦ by
        simp only [φ_t, a.2, ↓reduceDIte]
        simpa [e_fin] using (e_fin a).map_target (by rw [hφ_t_target]; exact hz)
      have hg_t_mem : ∀ z ∈ ball (0 : ℂ) 1, g_t z ∈ W '' U_inf_inv := fun z hz ↦ by
        simpa [e_inf, g_t] using e_inf.map_target (by rw [he_inf_target]; exact hz)
      let Φ_t : AdmissibleDiscs A :=
        { φ := φ_t
          g := g_t
          φ_diff := fun a ha ↦ by
            refine DifferentiableOn.congr (f := (e_fin ⟨a, ha⟩).symm) ?_
              (fun z _ ↦ by simp [φ_t, ha])
            rw [← (hψ_t ⟨a, ha⟩).image_eq]
            exact DifferentiableOn.differentiableOn_toOpenPartialHomeomorph_symm
              (hψ_t ⟨a, ha⟩).differentiableOn (hΩ_props ⟨a, ha⟩).1 (hψ_t ⟨a, ha⟩).injOn
          φ_inj := fun a ha z₁ hz₁ z₂ hz₂ heq ↦ by
            simp only [φ_t, ha, ↓reduceDIte] at heq
            exact (e_fin ⟨a, ha⟩).symm.injOn
              (by rw [OpenPartialHomeomorph.symm_source, hφ_t_target]; exact hz₁)
              (by rw [OpenPartialHomeomorph.symm_source, hφ_t_target]; exact hz₂) heq
          φ_zero := fun a ha ↦ by
            simp only [φ_t, ha, ↓reduceDIte]
            have h := (e_fin ⟨a, ha⟩).left_inv (by simpa [e_fin] using (hΩ_props ⟨a, ha⟩).2.2.2)
            have hval : (e_fin ⟨a, ha⟩) a = 0 := by simpa [e_fin] using (hψ_t ⟨a, ha⟩).map_base
            rwa [hval] at h
          g_diff := by
            rw [← hψ_inf_t.image_eq]
            exact DifferentiableOn.differentiableOn_toOpenPartialHomeomorph_symm
              hψ_inf_t.differentiableOn hΩinf_props.1 hψ_inf_t.injOn
          g_inj := fun z₁ hz₁ z₂ hz₂ heq ↦
            e_inf.symm.injOn
              (by rw [OpenPartialHomeomorph.symm_source, he_inf_target]; exact hz₁)
              (by rw [OpenPartialHomeomorph.symm_source, he_inf_target]; exact hz₂) heq
          g_zero := by
            have h := e_inf.left_inv (by simpa [e_inf] using hΩinf_props.2.2.2)
            have hval : e_inf 0 = 0 := by simpa [e_inf] using hψ_inf_t.map_base
            rwa [hval] at h
          disj_fin := fun a ha b hb hab ↦ by
            rw [Set.disjoint_left]
            rintro y ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
            obtain ⟨y₁, hy₁, hwy₁⟩ := hφ_t_mem ⟨a, ha⟩ z₁ hz₁
            obtain ⟨y₂, hy₂, hwy₂⟩ := hφ_t_mem ⟨b, hb⟩ z₂ hz₂
            rw [hw_bij.injective (hwy₁.trans (heq.symm.trans hwy₂.symm))] at hy₁
            exact Set.disjoint_left.mp (Φ_star.disj_fin a ha b hb hab) hy₁ hy₂
          disj_inf := fun a ha z₁ hz₁ z₂ hz₂ hprod ↦ by
            obtain ⟨y₁, ⟨ζ₁, hζ₁, rfl⟩, hwy₁⟩ := hφ_t_mem ⟨a, ha⟩ z₁ hz₁
            obtain ⟨u₂, ⟨ζ₂, hζ₂, rfl⟩, hWu₂⟩ := hg_t_mem z₂ hz₂
            have hg2_ne : Φ_star.g ζ₂ ≠ 0 := fun h0g ↦ by
              rw [h0g, hW0] at hWu₂; rw [← hWu₂, mul_zero] at hprod; exact zero_ne_one hprod
            have hWu₂' : (w t (Φ_star.g ζ₂)⁻¹)⁻¹ = g_t z₂ := by simpa [W, hg2_ne] using hWu₂
            rw [← hwy₁, ← hWu₂'] at hprod
            have hne := hw_inv_ne0 (Φ_star.g ζ₂) hg2_ne
            have hweq : w t (Φ_star.φ a ζ₁) = w t (Φ_star.g ζ₂)⁻¹ :=
              mul_right_cancel₀ (inv_ne_zero hne) (hprod.trans (mul_inv_cancel₀ hne).symm)
            exact Φ_star.disj_inf a ha ζ₁ hζ₁ ζ₂ hζ₂
              (by rw [hw_bij.injective hweq, inv_mul_cancel₀ hg2_ne]) }
      have hderiv_φt0 : ∀ a : A, deriv (Φ_t.φ a.1) 0 = (deriv (ψ_t a) a.1)⁻¹ := fun a ↦ by
        have hev : Φ_t.φ a.1 =ᶠ[𝓝 (0 : ℂ)] (e_fin a).symm :=
          Filter.eventually_of_mem univ_mem fun z _ ↦ by simp [Φ_t, φ_t, a.2]
        rw [hev.deriv_eq]
        simpa [e_fin, (hψ_t a).map_base] using
          deriv_symm_eq_inv (hψ_t a).differentiableOn (hΩ_props a).1 (hψ_t a).injOn
            (hΩ_props a).2.2.2
      have hderiv_gt0 : deriv Φ_t.g 0 = (deriv ψ_inf_t 0)⁻¹ := by
        simpa [Φ_t, g_t, e_inf, hψ_inf_t.map_base] using
          deriv_symm_eq_inv hψ_inf_t.differentiableOn hΩinf_props.1 hψ_inf_t.injOn
            hΩinf_props.2.2.2
      have hfin_bound : ∀ a : A,
          (L_fin a.1) ^ 2 *
              (Real.log ‖deriv (Φ_star.φ a.1) 0‖ - Real.log ‖deriv (Φ_t.φ a.1) 0‖ +
                Real.log ‖deriv (w t) a.1‖) ≤
            4 * Real.pi * (∫ z in U_fin a \ {a.1}, (μ t z * q_fin a z).re) +
              (2 * (L_fin a.1) ^ 2 / (r_fin a) ^ 2 * K ^ 2) * t ^ 2 := fun a ↦ by
        rw [hderiv_φt0 a, ← himg_fin a]
        exact strebel_fin_pole_bound hδ₀ (hr_fin_Ioo a) hK ht_pos hKt_half
          (Φ_star.φ_diff a.1 a.2) (Φ_star.φ_inj a.1 a.2) (Φ_star.φ_zero a.1 a.2) (hr_fin_map a)
          hw_cd hw_bij (hw_fix a.1 a.2) (hw_hol a.1 a.2) hw_bel hw_w
          hμ_cont (hμ_A a.1 a.2) hμ_Kt (hΩ_props a).1 (hΩ_props a).2.2.2 (hψ_t a) (hq_fin_pull a)
      have hinf_bound :
          L_inf ^ 2 * (Real.log ‖deriv Φ_star.g 0‖ - Real.log ‖deriv Φ_t.g 0‖) ≤
            4 * Real.pi * (∫ z in U_inf_C, (μ t z * q_inf z).re) +
              (2 * L_inf ^ 2 / r_inf ^ 2 * K ^ 2) * t ^ 2 := by
        rw [hderiv_gt0]
        exact strebel_inf_pole_bound hR_rad hr_inf_Ioo hK ht_pos hKt_half
          Φ_star.g_diff Φ_star.g_inj Φ_star.g_zero hr_inf_map hw_cd hw_bel hw_w
          heW_eq hW_cd hw_inv_ne0 hW_hol hW0 hWd0 hμ_cont hμ_R hμ_Kt
          hΩinf_props.1 hΩinf_props.2.2.2 hψ_inf_t hq_inf_pull
      obtain ⟨hint_fin, hint_inf, hint_qext, hint_R₀, _, hint_k2⟩ :=
        hsupp_int (μ t) R_rad δ₀ (K * t) hR_rad hδ₀ (mul_nonneg hK.le ht_pos)
          hμ_cont hμ_R hμ_A hμ_Kt
      have hlog_w : ∀ a : A,
          -(L_fin a.1) ^ 2 * Real.log ‖deriv (w t) a.1‖ ≤
            4 * Real.pi *
                (∫ z, (μ t z * ((((L_fin a.1 : ℂ) / (2 * Real.pi)) ^ 2) / (z - a.1) ^ 2)).re) +
              ((L_fin a.1) ^ 2 * (K + 9 * (C₂ + K) ^ 2)) * t ^ 2 := fun a ↦
        strebel_log_deriv_linearize hK hC₂_nn ht.1 ht_le1 ht_small
          (hw_deriv a.1 a.2) (hC₂ t ht_in a) (hint_k2 a)
      have hE_diff : 0 ≤ strebelEnergy A L_fin L_inf Φ_star - strebelEnergy A L_fin L_inf Φ_t :=
        sub_nonneg.mpr (hmax Φ_t)
      have hE_expand : strebelEnergy A L_fin L_inf Φ_star - strebelEnergy A L_fin L_inf Φ_t =
          (∑ a : A, (L_fin a.1) ^ 2 *
            (Real.log ‖deriv (Φ_star.φ a.1) 0‖ - Real.log ‖deriv (Φ_t.φ a.1) 0‖)) +
          L_inf ^ 2 * (Real.log ‖deriv Φ_star.g 0‖ - Real.log ‖deriv Φ_t.g 0‖) := by
        rw [strebelEnergy_def, strebelEnergy_def]
        rw [← Finset.sum_coe_sort A (fun a ↦ (L_fin a) ^ 2 * Real.log ‖deriv (Φ_star.φ a) 0‖),
          ← Finset.sum_coe_sort A (fun a ↦ (L_fin a) ^ 2 * Real.log ‖deriv (Φ_t.φ a) 0‖)]
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring
      have hsum_fin :
          ∑ a : A, (L_fin a.1) ^ 2 *
              (Real.log ‖deriv (Φ_star.φ a.1) 0‖ - Real.log ‖deriv (Φ_t.φ a.1) 0‖) ≤
            4 * Real.pi *
              ((∑ a : A, ∫ z in U_fin a \ {a.1}, (μ t z * q_fin a z).re) +
                ∑ a : A, ∫ z, (μ t z *
                  ((((L_fin a.1 : ℂ) / (2 * Real.pi)) ^ 2) / (z - a.1) ^ 2)).re) +
            ((∑ a : A, 2 * (L_fin a.1) ^ 2 / (r_fin a) ^ 2 * K ^ 2) +
              ∑ a : A, (L_fin a.1) ^ 2 * (K + 9 * (C₂ + K) ^ 2)) * t ^ 2 := by
        calc ∑ a : A, (L_fin a.1) ^ 2 *
                (Real.log ‖deriv (Φ_star.φ a.1) 0‖ - Real.log ‖deriv (Φ_t.φ a.1) 0‖)
            ≤ ∑ a : A, ((4 * Real.pi * (∫ z in U_fin a \ {a.1}, (μ t z * q_fin a z).re) +
                  4 * Real.pi * (∫ z, (μ t z *
                    ((((L_fin a.1 : ℂ) / (2 * Real.pi)) ^ 2) / (z - a.1) ^ 2)).re)) +
                ((2 * (L_fin a.1) ^ 2 / (r_fin a) ^ 2 * K ^ 2) * t ^ 2 +
                  ((L_fin a.1) ^ 2 * (K + 9 * (C₂ + K) ^ 2)) * t ^ 2)) :=
              Finset.sum_le_sum fun a _ ↦ by linarith [hfin_bound a, hlog_w a]
          _ = _ := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; ring
      have hcomb_int :
          (∑ a : A, ∫ z in U_fin a \ {a.1}, (μ t z * q_fin a z).re) +
            (∫ z in U_inf_C, (μ t z * q_inf z).re) +
            (∑ a : A, ∫ z, (μ t z *
              ((((L_fin a.1 : ℂ) / (2 * Real.pi)) ^ 2) / (z - a.1) ^ 2)).re) =
          ∫ z, (μ t z * (q_ext z - R₀ z)).re := by
        have hq_ext_re :
            (∑ a : A, ∫ z in U_fin a \ {a.1}, (μ t z * q_fin a z).re) +
              (∫ z in U_inf_C, (μ t z * q_inf z).re) =
            ∫ z, (μ t z * q_ext z).re := by
          have hfin_i : ∀ a : A,
              Integrable (fun z ↦ (μ t z * (U_fin a \ {a.1}).indicator (q_fin a) z).re) :=
            fun a ↦ by
              have h1 : (fun z ↦ (μ t z * (U_fin a \ {a.1}).indicator (q_fin a) z).re) =
                  (U_fin a \ {a.1}).indicator (fun z ↦ (μ t z * q_fin a z).re) := by
                ext z; by_cases hz : z ∈ U_fin a \ {a.1} <;> simp [hz]
              rw [h1, integrable_indicator_iff ((hU_open a).sdiff isClosed_singleton).measurableSet]
              exact Complex.reCLM.integrable_comp (hint_fin a)
          have hinf_i : Integrable (fun z ↦ (μ t z * U_inf_C.indicator q_inf z).re) := by
            have h1 : (fun z ↦ (μ t z * U_inf_C.indicator q_inf z).re) =
                U_inf_C.indicator (fun z ↦ (μ t z * q_inf z).re) := by
              ext z; by_cases hz : z ∈ U_inf_C <;> simp [hz]
            rw [h1, integrable_indicator_iff hUinf_C_open.measurableSet]
            exact Complex.reCLM.integrable_comp hint_inf
          have hsplit : (fun z ↦ (μ t z * q_ext z).re) =
              fun z ↦ (∑ a : A, (μ t z * (U_fin a \ {a.1}).indicator (q_fin a) z).re) +
                (μ t z * U_inf_C.indicator q_inf z).re := by
            ext z; simp [q_ext, mul_add, Finset.mul_sum, Complex.re_sum]
          rw [hsplit, integral_add (integrable_finsetSum _ fun a _ ↦ hfin_i a) hinf_i,
            integral_finsetSum _ fun a _ ↦ hfin_i a]
          congr 1
          · refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← integral_indicator ((hU_open a).sdiff isClosed_singleton).measurableSet]
            refine integral_congr_ae (ae_of_all _ fun z ↦ by
              by_cases hz : z ∈ U_fin a \ {a.1} <;> simp [hz])
          · rw [← integral_indicator hUinf_C_open.measurableSet]
            refine integral_congr_ae (ae_of_all _ fun z ↦ by
              by_cases hz : z ∈ U_inf_C <;> simp [hz])
        have hR₀_re :
            ∑ a : A, ∫ z, (μ t z *
                ((((L_fin a.1 : ℂ) / (2 * Real.pi)) ^ 2) / (z - a.1) ^ 2)).re =
              -∫ z, (μ t z * R₀ z).re := by
          have hterm_i : ∀ a : A, Integrable (fun z ↦
              (μ t z * ((((L_fin a.1 : ℂ) / (2 * Real.pi)) ^ 2) / (z - a.1) ^ 2)).re) :=
            fun a ↦ by
              have heq : (fun z ↦ μ t z *
                    ((((L_fin a.1 : ℂ) / (2 * Real.pi)) ^ 2) / (z - a.1) ^ 2)) =
                  fun z ↦ (((L_fin a.1 : ℂ) / (2 * Real.pi)) ^ 2) *
                    (((a.1 - z) ^ 2)⁻¹ * μ t z) := by
                ext z; rw [show (z - a.1) ^ 2 = (a.1 - z) ^ 2 by ring]; ring
              exact Complex.reCLM.integrable_comp (by rw [heq]; exact (hint_k2 a).const_mul _)
          rw [← integral_finsetSum _ fun a _ ↦ hterm_i a, ← integral_neg]
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only; simp [R₀, mul_neg, Finset.mul_sum, Complex.re_sum]
        have hi_q : Integrable (fun z ↦ (μ t z * q_ext z).re) :=
          Complex.reCLM.integrable_comp hint_qext
        have hi_R₀ : Integrable (fun z ↦ (μ t z * R₀ z).re) :=
          Complex.reCLM.integrable_comp hint_R₀
        rw [hq_ext_re, hR₀_re, ← sub_eq_add_neg, ← integral_sub hi_q hi_R₀]
        refine integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; simp [mul_sub])
      rw [hE_expand] at hE_diff
      have hstep : 0 ≤ 4 * Real.pi *
          ((∑ a : A, ∫ z in U_fin a \ {a.1}, (μ t z * q_fin a z).re) +
            (∫ z in U_inf_C, (μ t z * q_inf z).re) +
            (∑ a : A, ∫ z, (μ t z *
              ((((L_fin a.1 : ℂ) / (2 * Real.pi)) ^ 2) / (z - a.1) ^ 2)).re)) +
          C_tot * t ^ 2 := by
        simp only [C_tot]; linarith
      rwa [hcomb_int] at hstep
    obtain ⟨hμ₀_diff0, hμ₀_diffR, hμ₀_inv⟩ :=
      hcompact_int hμ₀_cd.continuous hμ₀_cpt hμ₀_supp
    have hB_diff0 : ∀ b : A, Integrable (fun z ↦ B.η b z * (q_ext z - R₀ z)) := fun b ↦
      (hcompact_int (B.contDiff b).continuous (B.hasCompactSupport b) (B.tsupport_subset b)).1
    have hsum_c0β : ∑ b : A, c₀ b * β b = ∫ z, μ₀ z * ∑ a : A, α a / (z - a.1) := by
      have h1 : ∑ b : A, c₀ b * β b = ∑ a : A, α a * (-∫ z, (a.1 - z)⁻¹ * μ₀ z) := by
        calc ∑ b : A, c₀ b * β b
            = ∑ b : A, ∑ a : A, -(β b * B.invMatrix b a * cauchyTransform μ₀ a.1) := by
                refine Finset.sum_congr rfl fun b _ ↦ ?_
                simp only [c₀, neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
                congr 1; refine Finset.sum_congr rfl fun a _ ↦ by ring
          _ = ∑ a : A, ∑ b : A, -(β b * B.invMatrix b a * cauchyTransform μ₀ a.1) :=
                Finset.sum_comm
          _ = ∑ a : A, α a * (-∫ z, (a.1 - z)⁻¹ * μ₀ z) := by
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                simp only [α, cauchyTransform_apply, smul_eq_mul, Finset.sum_neg_distrib,
                  ← Finset.sum_mul]; ring
      rw [h1]
      have hterm : ∀ a : A, α a * (-∫ z, (a.1 - z)⁻¹ * μ₀ z) =
          ∫ z, μ₀ z * (α a / (z - a.1)) := fun a ↦ by
        rw [← integral_neg, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only; rw [div_eq_mul_inv, ← neg_sub a.1 z, inv_neg]; ring
      simp_rw [hterm]
      rw [← integral_finsetSum _ fun a _ ↦ ?_]
      · refine integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [Finset.mul_sum])
      · have heq : (fun z ↦ μ₀ z * (α a / (z - a.1))) =
            fun z ↦ (-α a) * ((a.1 - z)⁻¹ * μ₀ z) := by
          ext z; rw [div_eq_mul_inv, ← neg_sub a.1 z, inv_neg]; ring
        rw [heq]; exact (hμ₀_inv a).const_mul _
    have hlin_C : (∫ z, μ₀ z * (q_ext z - R₀ z)) + ∑ b : A, c₀ b * β b =
        ∫ z, μ₀ z * (q_ext z - R z) := by
      rw [hsum_c0β]
      have hpoles : Integrable (fun z ↦ μ₀ z * ∑ a : A, α a / (z - a.1)) := by
        have heq : (fun z ↦ μ₀ z * ∑ a : A, α a / (z - a.1)) =
            fun z ↦ ∑ a : A, (-α a) * ((a.1 - z)⁻¹ * μ₀ z) := by
          ext z; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [div_eq_mul_inv, ← neg_sub a.1 z, inv_neg]; ring
        rw [heq]; exact integrable_finsetSum _ fun a _ ↦ (hμ₀_inv a).const_mul _
      rw [← integral_add hμ₀_diff0 hpoles]
      refine integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [R]; ring)
    set I_lin : ℝ := ∫ z, (μ₀ z * (q_ext z - R z)).re
    set C_err : ℝ := C_tot + 4 * Real.pi * ∑ b : A, K * ‖β b‖
    refine strebel_quad_nonneg_limit (C_err := C_err) ht₁_pos fun t ht ↦ ?_
    have ht_in : t ∈ Ioo 0 t₀ := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    obtain ⟨hμ_eq, hc_err, _⟩ := hfam t ht_in
    have hsplit_C : (fun z ↦ μ t z * (q_ext z - R₀ z)) =
        fun z ↦ (t : ℂ) * (μ₀ z * (q_ext z - R₀ z)) +
          ∑ b : A, c t b * (B.η b z * (q_ext z - R₀ z)) := by
      ext z; rw [hμ_eq, add_mul, Finset.sum_mul]; congr 1
      · ring
      · refine Finset.sum_congr rfl fun b _ ↦ by ring
    have hμt_int : Integrable (fun z ↦ μ t z * (q_ext z - R₀ z)) := by
      rw [hsplit_C]
      exact (hμ₀_diff0.const_mul _).add
        (integrable_finsetSum _ fun b _ ↦ (hB_diff0 b).const_mul _)
    have hint_C : ∫ z, μ t z * (q_ext z - R₀ z) =
        (t : ℂ) * (∫ z, μ₀ z * (q_ext z - R₀ z)) + ∑ b : A, c t b * β b := by
      rw [hsplit_C, integral_add (hμ₀_diff0.const_mul _)
        (integrable_finsetSum _ fun b _ ↦ (hB_diff0 b).const_mul _),
        integral_const_mul, integral_finsetSum _ fun b _ ↦ (hB_diff0 b).const_mul _]
      congr 1; refine Finset.sum_congr rfl fun b _ ↦ integral_const_mul _ _
    have hdiff_C : (∫ z, μ t z * (q_ext z - R₀ z)) - (t : ℂ) * (∫ z, μ₀ z * (q_ext z - R z)) =
        ∑ b : A, (c t b - (t : ℂ) * c₀ b) * β b := by
      rw [hint_C, ← hlin_C, mul_add, Finset.mul_sum]
      have hsub : ((t : ℂ) * ∫ z, μ₀ z * (q_ext z - R₀ z)) + (∑ b : A, c t b * β b) -
          (((t : ℂ) * ∫ z, μ₀ z * (q_ext z - R₀ z)) + ∑ b : A, (t : ℂ) * (c₀ b * β b)) =
          ∑ b : A, (c t b * β b - (t : ℂ) * (c₀ b * β b)) := by
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      rw [hsub]; refine Finset.sum_congr rfl fun b _ ↦ by ring
    have hnorm_diff :
        ‖(∫ z, μ t z * (q_ext z - R₀ z)) - (t : ℂ) * (∫ z, μ₀ z * (q_ext z - R z))‖ ≤
          (∑ b : A, K * ‖β b‖) * t ^ 2 := by
      rw [hdiff_C]
      calc ‖∑ b : A, (c t b - (t : ℂ) * c₀ b) * β b‖
          ≤ ∑ b : A, ‖(c t b - (t : ℂ) * c₀ b) * β b‖ := norm_sum_le _ _
        _ = ∑ b : A, ‖c t b - (t : ℂ) * c₀ b‖ * ‖β b‖ :=
              Finset.sum_congr rfl fun b _ ↦ norm_mul _ _
        _ ≤ ∑ b : A, (K * t ^ 2) * ‖β b‖ :=
              Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right (hc_err b) (norm_nonneg _)
        _ = (∑ b : A, K * ‖β b‖) * t ^ 2 := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ by ring
    have hre_diff :
        |(∫ z, (μ t z * (q_ext z - R₀ z)).re) - t * I_lin| ≤ (∑ b : A, K * ‖β b‖) * t ^ 2 := by
      have h1 : (∫ z, (μ t z * (q_ext z - R₀ z)).re) = (∫ z, μ t z * (q_ext z - R₀ z)).re := by
        simpa using Complex.reCLM.integral_comp_comm hμt_int
      have h2 : I_lin = (∫ z, μ₀ z * (q_ext z - R z)).re := by
        simpa [I_lin] using Complex.reCLM.integral_comp_comm hμ₀_diffR
      rw [h1, h2]
      have hre_eq : ((∫ z, μ t z * (q_ext z - R₀ z)) -
          (t : ℂ) * (∫ z, μ₀ z * (q_ext z - R z))).re =
          (∫ z, μ t z * (q_ext z - R₀ z)).re - t * (∫ z, μ₀ z * (q_ext z - R z)).re := by
        rw [Complex.sub_re, Complex.re_ofReal_mul]
      rw [← hre_eq]
      exact (Complex.abs_re_le_norm _).trans hnorm_diff
    have hmain := hmain_t t ht
    have hup := (abs_le.mp hre_diff).2
    have h4pi : 0 < 4 * Real.pi := by positivity
    simp only [C_err]
    nlinarith

end TauCeti.RiemannSurface
