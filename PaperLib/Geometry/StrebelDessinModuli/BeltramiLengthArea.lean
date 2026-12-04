module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.Complex.Conformal.Biholomorph
public import TauCeti.LinearAlgebra.Complex.Determinant
public import TauCeti.MeasureTheory.Integral.PolarCoord

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Length-Area Inequality for Quasiconformal Self-Maps of the Unit Disc

Proves the Ahlfors–Strebel length-area inequality (`beltrami_length_area_bound`) for a `C¹`
homeomorphism `H : ball 0 1 → ball 0 1` with `H 0 = 0`, holomorphic on a small disc `ball 0 r₀`
around `0` with `deriv H 0 ≠ 0`, and solving `\bar∂ H = ν · ∂ H` with `‖ν‖ ≤ 1/2` and `ν = 0` on
`ball 0 r₀`:
$$2\pi \log \|H'(0)\| \le -2 \int_{z \in \mathrm{ball}\, 0\, 1}
  \mathrm{Re}\!\left(\frac{\nu(z)}{z^2}\right) dA(z)
  + 4 \int_{z \in \mathrm{ball}\, 0\, 1} \frac{\|\nu(z)\|^2}{\|z\|^2} dA(z).$$

## Main declarations

* `TauCeti.RiemannSurface.det_fderiv_eq_wirtinger`: real Jacobian determinant
  `(fderiv ℝ H z).det = ‖∂H(z)‖² - ‖∂̄H(z)‖²`.
* `TauCeti.RiemannSurface.beltrami_length_area_bound`: the length-area derivative bound on the
  unit disc.
-/

public noncomputable section

open Complex Metric MeasureTheory Set Filter Topology Function
open scoped Real ContDiff

namespace TauCeti.RiemannSurface

/-! ### 1. Wirtinger Jacobian Determinant and Pointwise Distortion Algebra -/

/-- The real Jacobian determinant of `H : ℂ → ℂ` at `z` equals `‖∂H(z) 1‖² - ‖∂̄H(z) 1‖²`. -/
theorem det_fderiv_eq_wirtinger (H : ℂ → ℂ) (z : ℂ) :
    (fderiv ℝ H z).det =
      ‖wirtingerDeriv H z 1‖ ^ 2 - ‖conjWirtingerDeriv H z 1‖ ^ 2 := by
  set a := wirtingerDeriv H z 1
  set b := conjWirtingerDeriv H z 1
  have h1 : fderiv ℝ H z 1 = a + b := (wirtingerDeriv_add_conjWirtingerDeriv H z 1).symm
  have hI : fderiv ℝ H z I = I * (a - b) := by
    have hsum := (wirtingerDeriv_add_conjWirtingerDeriv H z I).symm
    have hw : wirtingerDeriv H z I = I * a := by
      have := (wirtingerDeriv H z).map_smul I (1 : ℂ)
      simpa [smul_eq_mul, a] using this
    have hc : conjWirtingerDeriv H z I = (-I) * b := by
      have := (conjWirtingerDeriv H z).map_smulₛₗ I (1 : ℂ)
      simpa [smul_eq_mul, b] using this
    rw [hsum, hw, hc]
    ring
  change (fderiv ℝ H z : ℂ →ₗ[ℝ] ℂ).det = ‖a‖ ^ 2 - ‖b‖ ^ 2
  rw [LinearMap.det_complex]
  change (fderiv ℝ H z 1).re * (fderiv ℝ H z I).im -
      (fderiv ℝ H z I).re * (fderiv ℝ H z 1).im = ‖a‖ ^ 2 - ‖b‖ ^ 2
  rw [h1, hI, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im]
  ring

private theorem norm_fderiv_I_mul_sq_div_det {H : ℂ → ℂ} {z νz : ℂ}
    (hz : z ≠ 0) (ha : wirtingerDeriv H z 1 ≠ 0)
    (hbel : conjWirtingerDeriv H z 1 = νz * wirtingerDeriv H z 1)
    (hν : ‖νz‖ < 1) :
    let u := (starRingEnd ℂ z / z) * νz
    0 < (fderiv ℝ H z).det ∧
    ‖fderiv ℝ H z (I * z)‖ ^ 2 / (fderiv ℝ H z).det =
      ‖z‖ ^ 2 * (‖1 - u‖ ^ 2 / (1 - ‖u‖ ^ 2)) := by
  set a := wirtingerDeriv H z 1
  set b := conjWirtingerDeriv H z 1
  set u := (starRingEnd ℂ z / z) * νz
  have hnorm_u : ‖u‖ = ‖νz‖ := by
    simp [u, div_self (norm_ne_zero_iff.mpr hz)]
  have h1u : 0 < 1 - ‖u‖ ^ 2 := by
    rw [hnorm_u]
    nlinarith [norm_nonneg νz]
  have hdet : (fderiv ℝ H z).det = ‖a‖ ^ 2 * (1 - ‖u‖ ^ 2) := by
    rw [det_fderiv_eq_wirtinger, hnorm_u]
    change ‖a‖ ^ 2 - ‖b‖ ^ 2 = ‖a‖ ^ 2 * (1 - ‖νz‖ ^ 2)
    rw [hbel, norm_mul, mul_pow]
    ring
  have hdet_pos : 0 < (fderiv ℝ H z).det := by
    rw [hdet]
    exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr ha)) h1u
  have htan : fderiv ℝ H z (I * z) = I * z * a * (1 - u) := by
    have hsum := (wirtingerDeriv_add_conjWirtingerDeriv H z (I * z)).symm
    have hw : wirtingerDeriv H z (I * z) = (I * z) * a := by
      have := (wirtingerDeriv H z).map_smul (I * z) (1 : ℂ)
      simpa [smul_eq_mul, a] using this
    have hc : conjWirtingerDeriv H z (I * z) = starRingEnd ℂ (I * z) * b := by
      have := (conjWirtingerDeriv H z).map_smulₛₗ (I * z) (1 : ℂ)
      simpa [smul_eq_mul, b] using this
    rw [hsum, hw, hc, hbel]
    simp only [map_mul, Complex.conj_I, u]
    field_simp [hz]
    ring
  refine ⟨hdet_pos, ?_⟩
  rw [htan, hdet, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, mul_pow, mul_pow]
  have ha2 : ‖a‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr ha)).ne'
  field_simp [ha2, h1u.ne']

private theorem distortion_pointwise_le {u : ℂ} (hu : ‖u‖ ≤ 2⁻¹) :
    ‖1 - u‖ ^ 2 / (1 - ‖u‖ ^ 2) ≤ 1 - 2 * u.re + 4 * ‖u‖ ^ 2 := by
  have hden : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  rw [div_le_iff₀ hden]
  have hsq : ‖1 - u‖ ^ 2 = 1 - 2 * u.re + ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  rw [hsq]
  have hre : -‖u‖ ≤ u.re := by linarith [neg_abs_le u.re, Complex.abs_re_le_norm u]
  have hfact : 0 ≤ 1 + u.re - 2 * ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have hdiff : (1 - 2 * u.re + 4 * ‖u‖ ^ 2) * (1 - ‖u‖ ^ 2) - (1 - 2 * u.re + ‖u‖ ^ 2) =
      2 * ‖u‖ ^ 2 * (1 + u.re - 2 * ‖u‖ ^ 2) := by ring
  nlinarith [sq_nonneg ‖u‖]

private theorem conj_div_self_mul_re {z νz : ℂ} (hz : z ≠ 0) :
    ((starRingEnd ℂ z / z) * νz).re = ‖z‖ ^ 2 * (νz / z ^ 2).re := by
  have h1 : (starRingEnd ℂ z / z) * νz = ((‖z‖ ^ 2 : ℝ) : ℂ) * (νz / z ^ 2) := by
    have hmul : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj']
      push_cast; rfl
    field_simp [hz]
    linear_combination νz * hmul
  rw [h1, Complex.re_ofReal_mul]

/-! ### 2. Elementary Winding Number One on Concentric Circles -/

private theorem winding_integral_eq_one {H : ℂ → ℂ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hr₀1 : r₀ < 1)
    (hH_cd : ContDiffOn ℝ 1 H (ball (0 : ℂ) 1))
    (hH_inj : InjOn H (ball (0 : ℂ) 1))
    (hH0 : H 0 = 0)
    (hH_hol : DifferentiableOn ℂ H (ball (0 : ℂ) r₀))
    (hH_d0 : deriv H 0 ≠ 0) :
    ∀ ρ ∈ Ioo (0 : ℝ) 1,
      (2 * Real.pi * I)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi,
          fderiv ℝ H (circleMap 0 ρ θ) (I * circleMap 0 ρ θ) / H (circleMap 0 ρ θ) = 1 := by
  let I_fun : ℝ → ℂ := fun ρ ↦
    (2 * Real.pi * I)⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi,
        fderiv ℝ H (circleMap 0 ρ θ) (I * circleMap 0 ρ θ) / H (circleMap 0 ρ θ)
  have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hH_ne : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → H z ≠ 0 := fun z hz hz0 h0 ↦
    hz0 (hH_inj hz (mem_ball_self zero_lt_one) (h0.trans hH0.symm))
  -- Step 1: For every `ρ ∈ (0, 1)`, `I_fun ρ` is an integer.
  have h_int : ∀ ρ ∈ Ioo (0 : ℝ) 1, ∃ n : ℤ, I_fun ρ = (n : ℂ) := by
    intro ρ hρ
    let γ : ℝ → ℂ := fun θ ↦ H (circleMap 0 ρ θ)
    let γ' : ℝ → ℂ := fun θ ↦ fderiv ℝ H (circleMap 0 ρ θ) (I * circleMap 0 ρ θ)
    have hγ_ne : ∀ θ : ℝ, γ θ ≠ 0 := fun θ ↦ by
      refine hH_ne (circleMap 0 ρ θ) ?_ (circleMap_ne_center hρ.1.ne')
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ.1]
      exact hρ.2
    have hγ_deriv : ∀ θ : ℝ, HasDerivAt γ (γ' θ) θ := fun θ ↦ by
      have hz : circleMap 0 ρ θ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ.1]; exact hρ.2
      have hH_fd : HasFDerivAt H (fderiv ℝ H (circleMap 0 ρ θ)) (circleMap 0 ρ θ) :=
        ((hH_cd.differentiableOn one_ne_zero).differentiableAt
          (isOpen_ball.mem_nhds hz)).hasFDerivAt
      have hc_d : HasDerivAt (circleMap 0 ρ) (I * circleMap 0 ρ θ) θ := by
        simpa [mul_comm] using hasDerivAt_circleMap 0 ρ θ
      exact hH_fd.comp_hasDerivAt θ hc_d
    have hγ'_cont : Continuous γ' := by
      have hcm : Continuous (circleMap 0 ρ) := continuous_circleMap 0 ρ
      have hfd_cont : ContinuousOn (fderiv ℝ H) (ball (0 : ℂ) 1) :=
        hH_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
      have h1 : Continuous (fun θ : ℝ ↦ fderiv ℝ H (circleMap 0 ρ θ)) :=
        hfd_cont.comp_continuous hcm fun θ ↦ by
          rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ.1]; exact hρ.2
      have h2 : Continuous (fun θ : ℝ ↦ I * circleMap 0 ρ θ) := continuous_const.mul hcm
      exact h1.clm_apply h2
    have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun θ ↦
      (hγ_deriv θ).continuousAt
    have hq_cont : Continuous (fun θ : ℝ ↦ γ' θ / γ θ) := hγ'_cont.div hγ_cont hγ_ne
    let G : ℝ → ℂ := fun t ↦ ∫ θ in (-Real.pi)..t, γ' θ / γ θ
    have hG_deriv : ∀ t : ℝ, HasDerivAt G (γ' t / γ t) t := fun t ↦
      intervalIntegral.integral_hasDerivAt_right (hq_cont.intervalIntegrable _ _)
        (hq_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hq_cont.continuousAt
    let F : ℝ → ℂ := fun t ↦ γ t * Complex.exp (-G t)
    have hF_deriv : ∀ t : ℝ, HasDerivAt F 0 t := fun t ↦ by
      have hexp : HasDerivAt (fun s ↦ Complex.exp (-G s))
          (Complex.exp (-G t) * (-(γ' t / γ t))) t :=
        ((hG_deriv t).neg).cexp
      have hprod := (hγ_deriv t).mul hexp
      convert hprod using 1
      have hne := hγ_ne t
      field_simp [hne]
      ring
    have hF_const : F Real.pi = F (-Real.pi) :=
      is_const_of_deriv_eq_zero (fun t ↦ (hF_deriv t).differentiableAt)
        (fun t ↦ (hF_deriv t).deriv) Real.pi (-Real.pi)
    have hγ_per : γ Real.pi = γ (-Real.pi) := by
      have hper := periodic_circleMap (0 : ℂ) ρ (-Real.pi)
      have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
      rw [hpi] at hper
      simp [γ, hper]
    have hG_negpi : G (-Real.pi) = 0 := intervalIntegral.integral_same
    have hexp_one : Complex.exp (-G Real.pi) = 1 := by
      simp only [F, hγ_per, hG_negpi, neg_zero, Complex.exp_zero, mul_one] at hF_const
      exact mul_left_cancel₀ (hγ_ne (-Real.pi)) (by simpa using hF_const)
    have hexp_pos : Complex.exp (G Real.pi) = 1 := by
      have h1 : Complex.exp (G Real.pi) * Complex.exp (-G Real.pi) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      rw [hexp_one, mul_one] at h1
      exact h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp_pos
    refine ⟨n, ?_⟩
    simp only [I_fun]
    change (2 * Real.pi * I)⁻¹ * G Real.pi = (n : ℂ)
    rw [hn]
    field_simp [h2piI]
  -- Step 2: `I_fun` is continuous on `Ioo 0 1`.
  have hI_cont : ContinuousOn I_fun (Ioo (0 : ℝ) 1) := by
    let Φ : ℝ × ℝ → ℂ := fun p ↦
      fderiv ℝ H (circleMap 0 p.1 p.2) (I * circleMap 0 p.1 p.2) / H (circleMap 0 p.1 p.2)
    have hΦ_cont : ContinuousOn Φ (Ioo (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi) := by
      have hcm : Continuous (fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2) := by
        simp only [circleMap]; fun_prop
      have hmap : MapsTo (fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2)
          (Ioo (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi) (ball (0 : ℂ) 1) := fun p hp ↦ by
        rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hp.1.1]
        exact hp.1.2
      have hfd_cont : ContinuousOn (fderiv ℝ H) (ball (0 : ℂ) 1) :=
        hH_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
      have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ H (circleMap 0 p.1 p.2))
          (Ioo (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi) := hfd_cont.comp hcm.continuousOn hmap
      have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ I * circleMap 0 p.1 p.2)
          (Ioo (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi) := (continuous_const.mul hcm).continuousOn
      have hnum : ContinuousOn (fun p : ℝ × ℝ ↦
            fderiv ℝ H (circleMap 0 p.1 p.2) (I * circleMap 0 p.1 p.2))
          (Ioo (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi) := h1.clm_apply h2
      have hden : ContinuousOn (fun p : ℝ × ℝ ↦ H (circleMap 0 p.1 p.2))
          (Ioo (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi) :=
        hH_cd.continuousOn.comp hcm.continuousOn hmap
      refine hnum.div hden fun p hp ↦
        hH_ne _ (hmap hp) (circleMap_ne_center hp.1.1.ne')
    refine continuousOn_const.mul ?_
    intro ρ hρ
    refine ContinuousAt.continuousWithinAt ?_
    have hcont_at : ContinuousAt (fun r ↦ ∫ θ in (-Real.pi)..Real.pi, Φ (r, θ)) ρ := by
      have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
      have hopen : IsOpen (Ioo (0 : ℝ) 1) := isOpen_Ioo
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen ρ hρ
      have hK_sub : closedBall ρ (δ / 2) ×ˢ Icc (-Real.pi) Real.pi ⊆
          Ioo (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi :=
        prod_mono (closedBall_subset_ball (by linarith) |>.trans hsub) Subset.rfl
      have hK_cpt : IsCompact (closedBall ρ (δ / 2) ×ˢ Icc (-Real.pi) Real.pi) :=
        (isCompact_closedBall ρ (δ / 2)).prod isCompact_Icc
      have hK_cont := hΦ_cont.mono hK_sub
      obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn hK_cont
      have hnhds : closedBall ρ (δ / 2) ∈ 𝓝 ρ := closedBall_mem_nhds ρ (half_pos hδ)
      refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ M) ?_ ?_ ?_ ?_
      · filter_upwards [hnhds] with r hr
        have hcr : ContinuousOn (fun θ ↦ Φ (r, θ)) (Icc (-Real.pi) Real.pi) :=
          hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun θ hθ ↦ ⟨hr, hθ⟩)
        exact (hcr.mono (by rw [uIoc_of_le hle]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
          measurableSet_Ioc
      · filter_upwards [hnhds] with r hr
        refine ae_of_all _ fun θ hθ ↦ hM (r, θ) ⟨hr, ?_⟩
        rw [uIoc_of_le hle] at hθ
        exact Ioc_subset_Icc_self hθ
      · exact intervalIntegrable_const
      · refine ae_of_all _ fun θ hθ ↦ ?_
        rw [uIoc_of_le hle] at hθ
        have hmem : (ρ, θ) ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi :=
          ⟨hρ, Ioc_subset_Icc_self hθ⟩
        have hopen_prod : IsOpen (Ioo (0 : ℝ) 1 ×ˢ univ : Set (ℝ × ℝ)) :=
          isOpen_Ioo.prod isOpen_univ
        have hca : ContinuousWithinAt Φ (Ioo (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi) (ρ, θ) :=
          hΦ_cont (ρ, θ) hmem
        have hmap_at : Tendsto (fun r : ℝ ↦ (r, θ)) (𝓝 ρ)
            (𝓝[Ioo (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi] (ρ, θ)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((continuous_id.prodMk continuous_const).continuousAt) ?_
          filter_upwards [isOpen_Ioo.mem_nhds hρ] with r hr
          exact ⟨hr, Ioc_subset_Icc_self hθ⟩
        exact hca.tendsto.comp hmap_at
    exact hcont_at
  -- Step 3: For some small `ρ₁ ∈ (0, r₀)`, `I_fun ρ₁ = 1`.
  have hex_one : ∃ ρ₁ ∈ Ioo (0 : ℝ) 1, I_fun ρ₁ = 1 := by
    let g : ℂ → ℂ := dslope H 0
    have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) r₀) :=
      (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self hr₀))).mpr hH_hol
    have hg0 : g 0 = deriv H 0 := dslope_same H 0
    have hH'_cont : ContinuousAt (deriv H) 0 :=
      ((hH_hol.deriv isOpen_ball).continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self hr₀)))
    have hg_cont : ContinuousAt g 0 :=
      hg_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr₀))
    have hq_cont : ContinuousAt (fun z ↦ deriv H z / g z) 0 :=
      hH'_cont.div hg_cont (hg0 ▸ hH_d0)
    have hq0 : deriv H 0 / g 0 = 1 := by rw [hg0, div_self hH_d0]
    have hball_q : ∀ᶠ z in 𝓝 (0 : ℂ), ‖deriv H z / g z - 1‖ < 2⁻¹ := by
      have hmem : Metric.ball ((fun z ↦ deriv H z / g z) 0) (2⁻¹ : ℝ) ∈
          𝓝 ((fun z ↦ deriv H z / g z) 0) :=
        Metric.ball_mem_nhds _ (by positivity)
      have := hq_cont.eventually hmem
      filter_upwards [this] with z hz
      rw [hq0] at hz
      simpa [mem_ball, dist_eq_norm] using hz
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp hball_q
    let ρ₁ : ℝ := min (r₀ / 2) (δ / 2)
    have hρ₁_pos : 0 < ρ₁ := lt_min (half_pos hr₀) (half_pos hδ)
    have hρ₁_lt_r₀ : ρ₁ < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
    have hρ₁_lt1 : ρ₁ < 1 := hρ₁_lt_r₀.trans hr₀1
    have hρ₁_lt_δ : ρ₁ < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
    refine ⟨ρ₁, ⟨hρ₁_pos, hρ₁_lt1⟩, ?_⟩
    obtain ⟨n, hn⟩ := h_int ρ₁ ⟨hρ₁_pos, hρ₁_lt1⟩
    have hdiff_lt : ‖I_fun ρ₁ - 1‖ < 1 := by
      have hpt : ∀ θ : ℝ,
          fderiv ℝ H (circleMap 0 ρ₁ θ) (I * circleMap 0 ρ₁ θ) / H (circleMap 0 ρ₁ θ) - I =
            I * (deriv H (circleMap 0 ρ₁ θ) / g (circleMap 0 ρ₁ θ) - 1) := by
        intro θ
        set z := circleMap 0 ρ₁ θ
        have hz_r₀ : z ∈ ball (0 : ℂ) r₀ := by
          rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ₁_pos]; exact hρ₁_lt_r₀
        have hz0 : z ≠ 0 := circleMap_ne_center hρ₁_pos.ne'
        have hHz : H z = z * g z := by
          have := sub_smul_dslope H 0 z
          simpa [g, hH0, smul_eq_mul] using this.symm
        have hH_dC : HasDerivAt H (deriv H z) z :=
          (hH_hol.differentiableAt (isOpen_ball.mem_nhds hz_r₀)).hasDerivAt
        have hfd : fderiv ℝ H z (I * z) = deriv H z * (I * z) := by
          rw [(hH_dC.hasFDerivAt.restrictScalars ℝ).fderiv]
          simp [mul_comm]
        have hgz : g z ≠ 0 := by
          intro h0
          have hHz0 : H z = 0 := by rw [hHz, h0, mul_zero]
          exact hH_ne z (ball_subset_ball hr₀1.le hz_r₀) hz0 hHz0
        rw [hfd, hHz]
        field_simp [hz0, hgz]
      have hI_sub : I_fun ρ₁ - 1 =
          (2 * Real.pi * I)⁻¹ *
            ∫ θ in (-Real.pi)..Real.pi,
              I * (deriv H (circleMap 0 ρ₁ θ) / g (circleMap 0 ρ₁ θ) - 1) := by
        have hconst : (1 : ℂ) = (2 * Real.pi * I)⁻¹ * ∫ _ in (-Real.pi)..Real.pi, (I : ℂ) := by
          rw [intervalIntegral.integral_const, Complex.real_smul]
          have hpi : Real.pi - -Real.pi = 2 * Real.pi := by ring
          rw [hpi, Complex.ofReal_mul, Complex.ofReal_ofNat]
          field_simp [h2piI]
        have hint1 : IntervalIntegrable (fun θ ↦
              fderiv ℝ H (circleMap 0 ρ₁ θ) (I * circleMap 0 ρ₁ θ) / H (circleMap 0 ρ₁ θ))
            volume (-Real.pi) Real.pi := by
          have hcm : Continuous (circleMap 0 ρ₁) := continuous_circleMap 0 ρ₁
          have hfd_c : ContinuousOn (fderiv ℝ H) (ball (0 : ℂ) 1) :=
            hH_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
          have hmap : ∀ θ : ℝ, circleMap 0 ρ₁ θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
            rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ₁_pos]; exact hρ₁_lt1
          have hcont : Continuous (fun θ ↦
              fderiv ℝ H (circleMap 0 ρ₁ θ) (I * circleMap 0 ρ₁ θ) / H (circleMap 0 ρ₁ θ)) :=
            ((hfd_c.comp_continuous hcm hmap).clm_apply (continuous_const.mul hcm)).div
              (hH_cd.continuousOn.comp_continuous hcm hmap)
              (fun θ ↦ hH_ne _ (hmap θ) (circleMap_ne_center hρ₁_pos.ne'))
          exact hcont.intervalIntegrable _ _
        calc I_fun ρ₁ - 1
            = (2 * Real.pi * I)⁻¹ * (∫ θ in (-Real.pi)..Real.pi,
                fderiv ℝ H (circleMap 0 ρ₁ θ) (I * circleMap 0 ρ₁ θ) / H (circleMap 0 ρ₁ θ)) -
              (2 * Real.pi * I)⁻¹ * ∫ _ in (-Real.pi)..Real.pi, (I : ℂ) := by
                dsimp only [I_fun]; rw [← hconst]
          _ = (2 * Real.pi * I)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
                (fderiv ℝ H (circleMap 0 ρ₁ θ) (I * circleMap 0 ρ₁ θ) /
                  H (circleMap 0 ρ₁ θ) - I) := by
                rw [← mul_sub, ← intervalIntegral.integral_sub hint1 intervalIntegrable_const]
          _ = (2 * Real.pi * I)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
                I * (deriv H (circleMap 0 ρ₁ θ) / g (circleMap 0 ρ₁ θ) - 1) := by
                congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ hpt θ
      rw [hI_sub, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      have hbound : ‖∫ θ in (-Real.pi)..Real.pi,
            I * (deriv H (circleMap 0 ρ₁ θ) / g (circleMap 0 ρ₁ θ) - 1)‖ ≤
          2⁻¹ * |Real.pi - -Real.pi| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
        rw [norm_mul, Complex.norm_I, one_mul]
        have hlt : dist (circleMap 0 ρ₁ θ) 0 < δ := by
          rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hρ₁_pos]; exact hρ₁_lt_δ
        exact (hδ_prop hlt).le
      have hpi : |Real.pi - -Real.pi| = 2 * Real.pi := by
        rw [sub_neg_eq_add, ← two_mul, abs_of_pos Real.two_pi_pos]
      rw [hpi] at hbound
      calc (2 * Real.pi)⁻¹ *
            ‖∫ θ in (-Real.pi)..Real.pi,
              I * (deriv H (circleMap 0 ρ₁ θ) / g (circleMap 0 ρ₁ θ) - 1)‖
          ≤ (2 * Real.pi)⁻¹ * (2⁻¹ * (2 * Real.pi)) := by gcongr
        _ = 2⁻¹ := by field_simp [Real.pi_ne_zero]
        _ < 1 := by norm_num
    rw [hn] at hdiff_lt
    have hn1 : |(n : ℝ) - 1| < 1 := by
      have h1 : ‖((n - 1 : ℤ) : ℂ)‖ < 1 := by simpa [Int.cast_sub] using hdiff_lt
      rw [Complex.norm_intCast] at h1
      exact_mod_cast h1
    have hneq : n = 1 := by
      have h1 : -1 < (n : ℝ) - 1 ∧ (n : ℝ) - 1 < 1 := abs_lt.mp hn1
      have h2 : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
      have h3 : n < (2 : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) < 2)
      omega
    rw [hn, hneq, Int.cast_one]
  -- Step 4: By connectedness of `Ioo 0 1` and discreteness of `ℤ`, `I_fun ≡ 1` on `Ioo 0 1`.
  obtain ⟨ρ₁, hρ₁, hIρ₁⟩ := hex_one
  intro ρ hρ
  let U₁ : Set ℝ := {r ∈ Ioo (0 : ℝ) 1 | ‖I_fun r - 1‖ < 2⁻¹}
  let U₂ : Set ℝ := {r ∈ Ioo (0 : ℝ) 1 | 2⁻¹ < ‖I_fun r - 1‖}
  have hU₁_open : IsOpen U₁ := by
    have hcont : ContinuousOn (fun r ↦ ‖I_fun r - 1‖) (Ioo (0 : ℝ) 1) :=
      (hI_cont.sub continuousOn_const).norm
    exact hcont.isOpen_inter_preimage isOpen_Ioo isOpen_Iio
  have hU₂_open : IsOpen U₂ := by
    have hcont : ContinuousOn (fun r ↦ ‖I_fun r - 1‖) (Ioo (0 : ℝ) 1) :=
      (hI_cont.sub continuousOn_const).norm
    exact hcont.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
  have hcover : Ioo (0 : ℝ) 1 ⊆ U₁ ∪ U₂ := fun r hr ↦ by
    obtain ⟨n, hn⟩ := h_int r hr
    by_cases h1 : n = 1
    · left; refine ⟨hr, ?_⟩; simp [hn, h1]
    · right; refine ⟨hr, ?_⟩
      have hge1 : (1 : ℝ) ≤ ‖I_fun r - 1‖ := by
        rw [hn]
        have h1' : (1 : ℝ) ≤ |((n - 1 : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h1)
        rw [← Complex.norm_intCast] at h1'
        simpa [Int.cast_sub] using h1'
      linarith
  have hdisj : (Ioo (0 : ℝ) 1 ∩ (U₁ ∩ U₂)).Nonempty → False := by
    rintro ⟨r, _, ⟨_, h1⟩, ⟨_, h2⟩⟩; linarith
  have hne1 : (Ioo (0 : ℝ) 1 ∩ U₁).Nonempty := ⟨ρ₁, hρ₁, hρ₁, by simp [hIρ₁]⟩
  have hU₂_empty : ¬ (Ioo (0 : ℝ) 1 ∩ U₂).Nonempty := fun hne2 ↦
    hdisj (isPreconnected_Ioo U₁ U₂ hU₁_open hU₂_open hcover hne1 hne2)
  have hρ_U₁ : ρ ∈ U₁ := (hcover hρ).resolve_right fun h2 ↦ hU₂_empty ⟨ρ, hρ, h2⟩
  obtain ⟨n, hn⟩ := h_int ρ hρ
  have hlt : ‖(n : ℂ) - 1‖ < 2⁻¹ := hn ▸ hρ_U₁.2
  have hn1 : |(n : ℝ) - 1| < 2⁻¹ := by
    have h1 : ‖((n - 1 : ℤ) : ℂ)‖ < 2⁻¹ := by simpa [Int.cast_sub] using hlt
    rw [Complex.norm_intCast] at h1
    exact_mod_cast h1
  have hneq : n = 1 := by
    have h1 : -(2⁻¹ : ℝ) < (n : ℝ) - 1 ∧ (n : ℝ) - 1 < 2⁻¹ := abs_lt.mp hn1
    have h2 : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
    have h3 : n < (2 : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) < 2)
    omega
  change I_fun ρ = 1
  rw [hn, hneq, Int.cast_one]

/-! ### 3. Cauchy-Schwarz and Main Beltrami Length-Area Inequality -/

private theorem cauchy_schwarz_interval {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ t in a..b, f t * g t) ^ 2 ≤
      (∫ t in a..b, (f t) ^ 2) * (∫ t in a..b, (g t) ^ 2) := by
  have hint_f2 : IntervalIntegrable (fun t ↦ (f t) ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have hint_g2 : IntervalIntegrable (fun t ↦ (g t) ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have hint_fg : IntervalIntegrable (fun t ↦ f t * g t) volume a b :=
    (hf.mul hg).intervalIntegrable_of_Icc hab
  set A := ∫ t in a..b, (f t) ^ 2
  set B := ∫ t in a..b, (g t) ^ 2
  set C := ∫ t in a..b, f t * g t
  have hquad : ∀ s : ℝ, 0 ≤ A * s ^ 2 + 2 * C * s + B := fun s ↦ by
    have heq : A * s ^ 2 + 2 * C * s + B = ∫ t in a..b, (s * f t + g t) ^ 2 := by
      have h1 : (fun t ↦ (s * f t + g t) ^ 2) =
          fun t ↦ s ^ 2 * (f t) ^ 2 + (2 * s * (f t * g t) + (g t) ^ 2) := by
        funext t; ring
      rw [h1, intervalIntegral.integral_add (hint_f2.const_mul _)
        ((hint_fg.const_mul _).add hint_g2),
        intervalIntegral.integral_add (hint_fg.const_mul _) hint_g2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    rw [heq]
    exact intervalIntegral.integral_nonneg hab fun t _ ↦ sq_nonneg _
  by_cases hA : A = 0
  · have hC : C = 0 := by
      by_contra hC0
      have h := hquad (-(B + 1) / (2 * C))
      rw [hA, zero_mul, zero_add] at h
      have hval : 2 * C * (-(B + 1) / (2 * C)) + B = -1 := by field_simp [hC0]; ring
      linarith
    rw [hA, hC]; norm_num
  · have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hab fun t _ ↦ sq_nonneg _
    have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA)
    have h := hquad (-C / A)
    have hval : A * (-C / A) ^ 2 + 2 * C * (-C / A) + B = (A * B - C ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [hval, div_nonneg_iff] at h
    rcases h with ⟨hnum, _⟩ | ⟨_, hneg⟩
    · linarith
    · linarith

/-- **Ahlfors–Strebel Beltrami length-area inequality** on the open unit disc: if `H` is a `C¹`
bijection `ball 0 1 → ball 0 1` fixing `0`, holomorphic on `ball 0 r₀` with `deriv H 0 ≠ 0`, and
solving `\bar∂ H = ν · ∂ H` with continuous `ν` satisfying `‖ν‖ ≤ 1/2` and `ν = 0` on `ball 0 r₀`,
then
`2π log ‖deriv H 0‖ ≤ -2 ∫_{ball 0 1} Re(ν(z)/z²) + 4 ∫_{ball 0 1} ‖ν(z)‖²/‖z‖²`. -/
theorem beltrami_length_area_bound {H ν : ℂ → ℂ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hr₀1 : r₀ < 1)
    (hH_cd : ContDiffOn ℝ 1 H (ball (0 : ℂ) 1))
    (hH_bij : BijOn H (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hH0 : H 0 = 0)
    (hH_hol : DifferentiableOn ℂ H (ball (0 : ℂ) r₀))
    (hH_d0 : deriv H 0 ≠ 0)
    (hH_w : ∀ z ∈ ball (0 : ℂ) 1, wirtingerDeriv H z 1 ≠ 0)
    (hH_bel : ∀ z ∈ ball (0 : ℂ) 1,
      conjWirtingerDeriv H z 1 = ν z * wirtingerDeriv H z 1)
    (hν_cont : ContinuousOn ν (ball (0 : ℂ) 1))
    (hν_half : ∀ z ∈ ball (0 : ℂ) 1, ‖ν z‖ ≤ 2⁻¹)
    (hν_zero : ∀ z ∈ ball (0 : ℂ) r₀, ν z = 0) :
    2 * Real.pi * Real.log ‖deriv H 0‖ ≤
      -2 * (∫ z in ball (0 : ℂ) 1, (ν z / z ^ 2).re) +
        4 * (∫ z in ball (0 : ℂ) 1, ‖ν z‖ ^ 2 / ‖z‖ ^ 2) := by
  have hH_ne : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → H z ≠ 0 := fun z hz hz0 h0 ↦
    hz0 (hH_bij.injOn hz (mem_ball_self zero_lt_one) (h0.trans hH0.symm))
  have hwind := winding_integral_eq_one hr₀ hr₀1 hH_cd hH_bij.injOn hH0 hH_hol hH_d0
  -- Step 1: Circle inequality for every `ρ ∈ (0, 1)`.
  have hcircle : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      2 * Real.pi / ρ +
        2 * ρ * (∫ θ in (-Real.pi)..Real.pi, (ν (circleMap 0 ρ θ) / (circleMap 0 ρ θ) ^ 2).re) -
        4 * ρ * (∫ θ in (-Real.pi)..Real.pi,
          ‖ν (circleMap 0 ρ θ)‖ ^ 2 / ‖circleMap 0 ρ θ‖ ^ 2) ≤
      ρ * (∫ θ in (-Real.pi)..Real.pi,
        (fderiv ℝ H (circleMap 0 ρ θ)).det / ‖H (circleMap 0 ρ θ)‖ ^ 2) := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := hρ.1
    have hcm : Continuous (circleMap 0 ρ) := continuous_circleMap 0 ρ
    have hmap : ∀ θ : ℝ, circleMap 0 ρ θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ_pos]; exact hρ.2
    have hfd_cont : ContinuousOn (fderiv ℝ H) (ball (0 : ℂ) 1) :=
      hH_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
    have hdet_pos : ∀ θ : ℝ, 0 < (fderiv ℝ H (circleMap 0 ρ θ)).det := fun θ ↦ by
      have hz := hmap θ
      exact (norm_fderiv_I_mul_sq_div_det (circleMap_ne_center hρ_pos.ne') (hH_w _ hz)
        (hH_bel _ hz) ((hν_half _ hz).trans_lt (by norm_num))).1
    have hdet_cont : Continuous (fun θ : ℝ ↦ (fderiv ℝ H (circleMap 0 ρ θ)).det) := by
      have h1 := (hfd_cont.comp_continuous hcm hmap).clm_apply (continuous_const (y := (1 : ℂ)))
      have hI := (hfd_cont.comp_continuous hcm hmap).clm_apply (continuous_const (y := I))
      have heq : (fun θ : ℝ ↦ (fderiv ℝ H (circleMap 0 ρ θ)).det) =
          fun θ ↦ (fderiv ℝ H (circleMap 0 ρ θ) 1).re * (fderiv ℝ H (circleMap 0 ρ θ) I).im -
            (fderiv ℝ H (circleMap 0 ρ θ) I).re * (fderiv ℝ H (circleMap 0 ρ θ) 1).im := by
        funext θ
        exact LinearMap.det_complex (fderiv ℝ H (circleMap 0 ρ θ) : ℂ →ₗ[ℝ] ℂ)
      rw [heq]
      fun_prop
    have hγ'_cont : Continuous (fun θ : ℝ ↦
        fderiv ℝ H (circleMap 0 ρ θ) (I * circleMap 0 ρ θ)) :=
      (hfd_cont.comp_continuous hcm hmap).clm_apply (continuous_const.mul hcm)
    have hγ_cont : Continuous (fun θ : ℝ ↦ H (circleMap 0 ρ θ)) :=
      hH_cd.continuousOn.comp_continuous hcm hmap
    have hγ_ne : ∀ θ : ℝ, H (circleMap 0 ρ θ) ≠ 0 := fun θ ↦
      hH_ne _ (hmap θ) (circleMap_ne_center hρ_pos.ne')
    have h2pi_le : 2 * Real.pi ≤
        ∫ θ in (-Real.pi)..Real.pi,
          ‖fderiv ℝ H (circleMap 0 ρ θ) (I * circleMap 0 ρ θ)‖ / ‖H (circleMap 0 ρ θ)‖ := by
      have hw := hwind ρ hρ
      have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      have hint_eq : ∫ θ in (-Real.pi)..Real.pi,
            fderiv ℝ H (circleMap 0 ρ θ) (I * circleMap 0 ρ θ) / H (circleMap 0 ρ θ) =
          2 * Real.pi * I := by
        have hmul := congrArg (fun c : ℂ ↦ 2 * Real.pi * I * c) hw
        rw [← mul_assoc, mul_inv_cancel₀ h2piI, one_mul, mul_one] at hmul
        exact hmul
      have hnorm_eq : 2 * Real.pi =
          ‖∫ θ in (-Real.pi)..Real.pi,
            fderiv ℝ H (circleMap 0 ρ θ) (I * circleMap 0 ρ θ) / H (circleMap 0 ρ θ)‖ := by
        rw [hint_eq, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
      rw [hnorm_eq]
      have hle := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (a := -Real.pi) (b := Real.pi) (by linarith [Real.pi_pos])
        (f := fun θ ↦ fderiv ℝ H (circleMap 0 ρ θ) (I * circleMap 0 ρ θ) / H (circleMap 0 ρ θ))
      simpa only [norm_div] using hle
    -- Apply Cauchy-Schwarz with `f θ = √det / ‖H‖` and `g θ = ‖γ'‖ / √det`.
    let f : ℝ → ℝ := fun θ ↦ Real.sqrt (fderiv ℝ H (circleMap 0 ρ θ)).det / ‖H (circleMap 0 ρ θ)‖
    let g : ℝ → ℝ := fun θ ↦
      ‖fderiv ℝ H (circleMap 0 ρ θ) (I * circleMap 0 ρ θ)‖ /
        Real.sqrt (fderiv ℝ H (circleMap 0 ρ θ)).det
    have hf_cont : Continuous f :=
      hdet_cont.sqrt.div hγ_cont.norm (fun θ ↦ norm_ne_zero_iff.mpr (hγ_ne θ))
    have hg_cont : Continuous g :=
      hγ'_cont.norm.div hdet_cont.sqrt (fun θ ↦ (Real.sqrt_pos.mpr (hdet_pos θ)).ne')
    have hfg : ∀ θ : ℝ, f θ * g θ =
        ‖fderiv ℝ H (circleMap 0 ρ θ) (I * circleMap 0 ρ θ)‖ / ‖H (circleMap 0 ρ θ)‖ := fun θ ↦ by
      have hs : Real.sqrt (fderiv ℝ H (circleMap 0 ρ θ)).det ≠ 0 :=
        (Real.sqrt_pos.mpr (hdet_pos θ)).ne'
      simp only [f, g]
      field_simp [hs, norm_ne_zero_iff.mpr (hγ_ne θ)]
    have hf2 : ∀ θ : ℝ, (f θ) ^ 2 =
        (fderiv ℝ H (circleMap 0 ρ θ)).det / ‖H (circleMap 0 ρ θ)‖ ^ 2 := fun θ ↦ by
      simp only [f, div_pow, Real.sq_sqrt (hdet_pos θ).le]
    have hg2 : ∀ θ : ℝ, (g θ) ^ 2 =
        ‖fderiv ℝ H (circleMap 0 ρ θ) (I * circleMap 0 ρ θ)‖ ^ 2 /
          (fderiv ℝ H (circleMap 0 ρ θ)).det := fun θ ↦ by
      simp only [g, div_pow, Real.sq_sqrt (hdet_pos θ).le]
    have hCS := cauchy_schwarz_interval (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
      hf_cont.continuousOn hg_cont.continuousOn
    simp_rw [hfg, hf2, hg2] at hCS
    set A := ρ ^ 2 * ∫ θ in (-Real.pi)..Real.pi,
      (fderiv ℝ H (circleMap 0 ρ θ)).det / ‖H (circleMap 0 ρ θ)‖ ^ 2
    set B := ρ⁻¹ ^ 2 * ∫ θ in (-Real.pi)..Real.pi,
      ‖fderiv ℝ H (circleMap 0 ρ θ) (I * circleMap 0 ρ θ)‖ ^ 2 /
        (fderiv ℝ H (circleMap 0 ρ θ)).det
    have hAB : (2 * Real.pi) ^ 2 ≤ A * B := by
      have hprod : A * B =
          (∫ θ in (-Real.pi)..Real.pi,
            (fderiv ℝ H (circleMap 0 ρ θ)).det / ‖H (circleMap 0 ρ θ)‖ ^ 2) *
          (∫ θ in (-Real.pi)..Real.pi,
            ‖fderiv ℝ H (circleMap 0 ρ θ) (I * circleMap 0 ρ θ)‖ ^ 2 /
              (fderiv ℝ H (circleMap 0 ρ θ)).det) := by
        simp only [A, B]
        field_simp [hρ_pos.ne']
      rw [hprod]
      exact (sq_le_sq' (by linarith [Real.pi_pos]) h2pi_le).trans hCS
    have hA_nn : 0 ≤ A := mul_nonneg (sq_nonneg ρ) <|
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦
        div_nonneg (hdet_pos θ).le (sq_nonneg _)
    have hB_nn : 0 ≤ B := mul_nonneg (sq_nonneg ρ⁻¹) <|
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦
        div_nonneg (sq_nonneg _) (hdet_pos θ).le
    have hAMGM : 4 * Real.pi ≤ A + B := by
      nlinarith [sq_nonneg (A - B), Real.pi_pos]
    -- Upper bound `B` using `norm_fderiv_I_mul_sq_div_det` and `distortion_pointwise_le`.
    have hB_le : B ≤ 2 * Real.pi -
        2 * ρ ^ 2 * (∫ θ in (-Real.pi)..Real.pi,
          (ν (circleMap 0 ρ θ) / (circleMap 0 ρ θ) ^ 2).re) +
        4 * ρ ^ 2 * (∫ θ in (-Real.pi)..Real.pi,
          ‖ν (circleMap 0 ρ θ)‖ ^ 2 / ‖circleMap 0 ρ θ‖ ^ 2) := by
      have hpt : ∀ θ : ℝ,
          ρ⁻¹ ^ 2 * (‖fderiv ℝ H (circleMap 0 ρ θ) (I * circleMap 0 ρ θ)‖ ^ 2 /
            (fderiv ℝ H (circleMap 0 ρ θ)).det) ≤
          1 - 2 * ρ ^ 2 * (ν (circleMap 0 ρ θ) / (circleMap 0 ρ θ) ^ 2).re +
            4 * ρ ^ 2 * (‖ν (circleMap 0 ρ θ)‖ ^ 2 / ‖circleMap 0 ρ θ‖ ^ 2) := by
        intro θ
        set z := circleMap 0 ρ θ
        have hz_ball : z ∈ ball (0 : ℂ) 1 := hmap θ
        have hz0 : z ≠ 0 := circleMap_ne_center hρ_pos.ne'
        have hz_norm : ‖z‖ = ρ := by simp [z, norm_circleMap_zero, abs_of_pos hρ_pos]
        have hratio := (norm_fderiv_I_mul_sq_div_det hz0 (hH_w z hz_ball) (hH_bel z hz_ball)
          ((hν_half z hz_ball).trans_lt (by norm_num))).2
        set u := (starRingEnd ℂ z / z) * ν z
        have hu_norm : ‖u‖ = ‖ν z‖ := by
          simp [u, div_self (norm_ne_zero_iff.mpr hz0)]
        have hdist := distortion_pointwise_le (u := u) (by rw [hu_norm]; exact hν_half z hz_ball)
        have hre := conj_div_self_mul_re hz0 (νz := ν z)
        rw [hratio, hz_norm]
        have hcancel : ρ⁻¹ ^ 2 * (ρ ^ 2 * (‖1 - u‖ ^ 2 / (1 - ‖u‖ ^ 2))) =
            ‖1 - u‖ ^ 2 / (1 - ‖u‖ ^ 2) := by field_simp [hρ_pos.ne']
        rw [hcancel]
        refine hdist.trans_eq ?_
        rw [hre, hu_norm, hz_norm]
        field_simp [hρ_pos.ne']
      have hν_c : Continuous (fun θ : ℝ ↦ ν (circleMap 0 ρ θ)) :=
        hν_cont.comp_continuous hcm hmap
      have hre_c : Continuous (fun θ : ℝ ↦ (ν (circleMap 0 ρ θ) / (circleMap 0 ρ θ) ^ 2).re) :=
        Complex.continuous_re.comp <| hν_c.div (hcm.pow 2)
          (fun θ ↦ pow_ne_zero 2 (circleMap_ne_center hρ_pos.ne'))
      have hsq_c : Continuous (fun θ : ℝ ↦ ‖ν (circleMap 0 ρ θ)‖ ^ 2 / ‖circleMap 0 ρ θ‖ ^ 2) :=
        (hν_c.norm.pow 2).div (hcm.norm.pow 2)
          (fun θ ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (circleMap_ne_center hρ_pos.ne')))
      have hB_eq : B = ∫ θ in (-Real.pi)..Real.pi,
          ρ⁻¹ ^ 2 * (‖fderiv ℝ H (circleMap 0 ρ θ) (I * circleMap 0 ρ θ)‖ ^ 2 /
            (fderiv ℝ H (circleMap 0 ρ θ)).det) := by
        simp only [B, intervalIntegral.integral_const_mul]
      rw [hB_eq]
      have hle_int := intervalIntegral.integral_mono_on (a := -Real.pi) (b := Real.pi)
        (μ := volume) (by linarith [Real.pi_pos])
        ((continuous_const.mul ((hγ'_cont.norm.pow 2).div hdet_cont
          (fun θ ↦ (hdet_pos θ).ne'))).intervalIntegrable _ _)
        (((continuous_const.sub (continuous_const.mul hre_c)).add
          (continuous_const.mul hsq_c)).intervalIntegrable _ _)
        (fun θ _ ↦ hpt θ)
      refine hle_int.trans_eq ?_
      dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
      rw [intervalIntegral.integral_add
          (intervalIntegrable_const.sub ((hre_c.intervalIntegrable _ _).const_mul _))
          ((hsq_c.intervalIntegrable _ _).const_mul _),
        intervalIntegral.integral_sub intervalIntegrable_const
          ((hre_c.intervalIntegrable _ _).const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, smul_eq_mul]
      ring
    have hA_ge : 2 * Real.pi +
        2 * ρ ^ 2 * (∫ θ in (-Real.pi)..Real.pi,
          (ν (circleMap 0 ρ θ) / (circleMap 0 ρ θ) ^ 2).re) -
        4 * ρ ^ 2 * (∫ θ in (-Real.pi)..Real.pi,
          ‖ν (circleMap 0 ρ θ)‖ ^ 2 / ‖circleMap 0 ρ θ‖ ^ 2) ≤ A := by linarith
    have hdiv := div_le_div_of_nonneg_right hA_ge hρ_pos.le
    calc 2 * Real.pi / ρ +
          2 * ρ * (∫ θ in (-Real.pi)..Real.pi,
            (ν (circleMap 0 ρ θ) / (circleMap 0 ρ θ) ^ 2).re) -
          4 * ρ * (∫ θ in (-Real.pi)..Real.pi,
            ‖ν (circleMap 0 ρ θ)‖ ^ 2 / ‖circleMap 0 ρ θ‖ ^ 2)
        = (2 * Real.pi +
          2 * ρ ^ 2 * (∫ θ in (-Real.pi)..Real.pi,
            (ν (circleMap 0 ρ θ) / (circleMap 0 ρ θ) ^ 2).re) -
          4 * ρ ^ 2 * (∫ θ in (-Real.pi)..Real.pi,
            ‖ν (circleMap 0 ρ θ)‖ ^ 2 / ‖circleMap 0 ρ θ‖ ^ 2)) / ρ := by
          field_simp [hρ_pos.ne']
      _ ≤ A / ρ := hdiv
      _ = ρ * (∫ θ in (-Real.pi)..Real.pi,
          (fderiv ℝ H (circleMap 0 ρ θ)).det / ‖H (circleMap 0 ρ θ)‖ ^ 2) := by
          simp only [A]; field_simp [hρ_pos.ne']
  -- Step 2: Annulus inequality for `0 < r ≤ r₀ < R < 1` and `0 < s ≤ 1`
  -- with `ball 0 s ⊆ H '' ball 0 r`.
  have hannulus : ∀ {r R s : ℝ}, 0 < r → r ≤ r₀ → r₀ < R → R < 1 → 0 < s → s ≤ 1 →
      ball (0 : ℂ) s ⊆ H '' ball (0 : ℂ) r →
      2 * Real.pi * Real.log (R * s / r) ≤
        -2 * (∫ z in closedBall (0 : ℂ) R, (ν z / z ^ 2).re) +
          4 * (∫ z in closedBall (0 : ℂ) R, ‖ν z‖ ^ 2 / ‖z‖ ^ 2) := by
    intro r R s hr hrr₀ hr₀R hR1 hs hs1 hs_sub
    have hrR : r < R := hrr₀.trans_lt hr₀R
    let Ann : Set ℂ := {z : ℂ | r ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ R}
    have hAnn_sub : Ann ⊆ ball (0 : ℂ) 1 := fun z hz ↦ by
      rw [mem_ball_zero_iff]; exact (by simpa using hz.2 : ‖z‖ ≤ R).trans_lt hR1
    have hAnn_ne0 : ∀ z ∈ Ann, z ≠ 0 := fun z hz h0 ↦ by
      have : r ≤ ‖z‖ := by simpa using hz.1
      rw [h0, norm_zero] at this; linarith
    have hAnn_meas : MeasurableSet Ann :=
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet.inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet
    have hdet_pos_Ann : ∀ z ∈ Ann, 0 < (fderiv ℝ H z).det := fun z hz ↦
      (norm_fderiv_I_mul_sq_div_det (hAnn_ne0 z hz) (hH_w z (hAnn_sub hz))
        (hH_bel z (hAnn_sub hz)) ((hν_half z (hAnn_sub hz)).trans_lt (by norm_num))).1
    have hdet_cont_ball : ContinuousOn (fun z ↦ (fderiv ℝ H z).det) (ball (0 : ℂ) 1) := by
      have hfd_c := hH_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
      have h1 := hfd_c.clm_apply (continuousOn_const (c := (1 : ℂ)))
      have hI := hfd_c.clm_apply (continuousOn_const (c := I))
      have heq : (fun z ↦ (fderiv ℝ H z).det) =
          fun z ↦ (fderiv ℝ H z 1).re * (fderiv ℝ H z I).im -
            (fderiv ℝ H z I).re * (fderiv ℝ H z 1).im := by
        funext z; exact LinearMap.det_complex (fderiv ℝ H z : ℂ →ₗ[ℝ] ℂ)
      rw [heq]
      exact ((Complex.continuous_re.comp_continuousOn h1).mul
        (Complex.continuous_im.comp_continuousOn hI)).sub
        ((Complex.continuous_re.comp_continuousOn hI).mul
          (Complex.continuous_im.comp_continuousOn h1))
    -- Integrability and polar Fubini on `Ann`.
    have hcont_re_Ann : ContinuousOn (fun z : ℂ ↦ (ν z / z ^ 2).re) Ann :=
      Complex.continuous_re.comp_continuousOn <|
        (hν_cont.mono hAnn_sub).div (continuousOn_id.pow 2)
          (fun z hz ↦ pow_ne_zero 2 (hAnn_ne0 z hz))
    have hcont_sq_Ann : ContinuousOn (fun z : ℂ ↦ ‖ν z‖ ^ 2 / ‖z‖ ^ 2) Ann :=
      ((hν_cont.mono hAnn_sub).norm.pow 2).div (continuousOn_id.norm.pow 2)
        (fun z hz ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hAnn_ne0 z hz)))
    have hcont_J_Ann : ContinuousOn (fun z : ℂ ↦ (fderiv ℝ H z).det / ‖H z‖ ^ 2) Ann :=
      (hdet_cont_ball.mono hAnn_sub).div ((hH_cd.continuousOn.mono hAnn_sub).norm.pow 2)
        (fun z hz ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hH_ne z (hAnn_sub hz) (hAnn_ne0 z hz))))
    have hfub_re := TauCeti.integral_annulus_eq_integral_circleMap hr.le hrR.le hcont_re_Ann
    have hfub_sq := TauCeti.integral_annulus_eq_integral_circleMap hr.le hrR.le hcont_sq_Ann
    have hfub_J := TauCeti.integral_annulus_eq_integral_circleMap hr.le hrR.le hcont_J_Ann
    -- Continuity of radial integrands on `Icc r R`.
    have hrad_cont : ∀ {φ : ℂ → ℝ}, ContinuousOn φ Ann →
        ContinuousOn (fun ρ : ℝ ↦ ρ * ∫ θ in (-Real.pi)..Real.pi, φ (circleMap 0 ρ θ))
          (Icc r R) := by
      intro φ hφ
      have hP : Continuous (fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2) := by
        simp only [circleMap]; fun_prop
      have hmap : MapsTo (fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2)
          (Icc r R ×ˢ Icc (-Real.pi) Real.pi) Ann := fun p hp ↦ by
        simp only [Ann, mem_ofPred_eq, sub_zero, norm_circleMap_zero,
          abs_of_nonneg (hr.le.trans hp.1.1)]
        exact hp.1
      have hcomp : ContinuousOn (fun p : ℝ × ℝ ↦ φ (circleMap 0 p.1 p.2))
          (Icc r R ×ˢ Icc (-Real.pi) Real.pi) := hφ.comp hP.continuousOn hmap
      have hK_cpt : IsCompact (Icc r R ×ˢ Icc (-Real.pi) Real.pi) :=
        isCompact_Icc.prod isCompact_Icc
      obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn hcomp
      refine continuousOn_id.mul fun ρ hρ ↦ ?_
      have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
      refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ ↦ M) ?_ ?_
        intervalIntegrable_const ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have hct : ContinuousOn (fun θ ↦ φ (circleMap 0 t θ)) (Icc (-Real.pi) Real.pi) :=
          hcomp.comp (continuous_const.prodMk continuous_id).continuousOn (fun θ hθ ↦ ⟨ht, hθ⟩)
        exact (hct.mono (by rw [uIoc_of_le hle]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
          measurableSet_Ioc
      · filter_upwards [self_mem_nhdsWithin] with t ht
        refine ae_of_all _ fun θ hθ ↦ hM (t, θ) ⟨ht, ?_⟩
        rw [uIoc_of_le hle] at hθ; exact Ioc_subset_Icc_self hθ
      · refine ae_of_all _ fun θ hθ ↦ ?_
        rw [uIoc_of_le hle] at hθ
        have hmem : (ρ, θ) ∈ Icc r R ×ˢ Icc (-Real.pi) Real.pi := ⟨hρ, Ioc_subset_Icc_self hθ⟩
        have hmap_at : Tendsto (fun t : ℝ ↦ (t, θ)) (𝓝[Icc r R] ρ)
            (𝓝[Icc r R ×ˢ Icc (-Real.pi) Real.pi] (ρ, θ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (((continuous_id.prodMk continuous_const).continuousAt).mono_left nhdsWithin_le_nhds)
            (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ⟨ht, Ioc_subset_Icc_self hθ⟩)
        exact (hcomp (ρ, θ) hmem).tendsto.comp hmap_at
    have hint_log : IntervalIntegrable (fun ρ : ℝ ↦ 2 * Real.pi / ρ) volume r R := by
      refine (ContinuousOn.div continuousOn_const continuousOn_id fun ρ hρ ↦ ?_).intervalIntegrable
      rw [uIcc_of_le hrR.le] at hρ; exact (hr.trans_le hρ.1).ne'
    have hint_re_r := (hrad_cont hcont_re_Ann).intervalIntegrable_of_Icc (μ := volume) hrR.le
    have hint_sq_r := (hrad_cont hcont_sq_Ann).intervalIntegrable_of_Icc (μ := volume) hrR.le
    have hint_J_r := (hrad_cont hcont_J_Ann).intervalIntegrable_of_Icc (μ := volume) hrR.le
    -- Integrate `hcircle` over `ρ ∈ [r, R]`.
    have hint_mono := intervalIntegral.integral_mono_on (a := r) (b := R) (μ := volume) hrR.le
      ((hint_log.add (hint_re_r.const_mul 2)).sub (hint_sq_r.const_mul 4)) hint_J_r
      fun ρ hρ ↦ by
        have hρ_in : ρ ∈ Ioo (0 : ℝ) 1 := ⟨hr.trans_le hρ.1, hρ.2.trans_lt hR1⟩
        simpa [mul_assoc] using hcircle ρ hρ_in
    have hlog_val : ∫ ρ in r..R, 2 * Real.pi / ρ = 2 * Real.pi * Real.log (R / r) := by
      simp_rw [div_eq_mul_inv]
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hr (hr.trans hrR),
        div_eq_mul_inv]
    rw [intervalIntegral.integral_sub (hint_log.add (hint_re_r.const_mul 2))
          (hint_sq_r.const_mul 4),
        intervalIntegral.integral_add hint_log (hint_re_r.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hlog_val] at hint_mono
    simp only [smul_eq_mul] at hfub_re hfub_sq hfub_J
    rw [← hfub_re, ← hfub_sq, ← hfub_J] at hint_mono
    -- Upper bound `∫ z in Ann, det / ‖H z‖²` by `-2π log s` via change of variables.
    have hcov : ∫ z in Ann, (fderiv ℝ H z).det / ‖H z‖ ^ 2 =
        ∫ w in H '' Ann, (‖w‖ ^ 2 : ℝ)⁻¹ := by
      have hcov' := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure ℂ)
        hAnn_meas
        (fun z hz ↦ ((hH_cd.differentiableOn one_ne_zero).differentiableAt
          (isOpen_ball.mem_nhds (hAnn_sub hz))).hasFDerivAt.hasFDerivWithinAt)
        (hH_bij.injOn.mono hAnn_sub) (fun w : ℂ ↦ (‖w‖ ^ 2 : ℝ)⁻¹)
      rw [hcov']
      refine setIntegral_congr_fun hAnn_meas fun z hz ↦ ?_
      rw [smul_eq_mul, abs_of_pos (hdet_pos_Ann z hz), div_eq_mul_inv]
    let Target : Set ℂ := {w : ℂ | s ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ 1}
    have hHAnn_sub : H '' Ann ⊆ Target := by
      rintro w ⟨z, hz, rfl⟩
      refine ⟨?_, ?_⟩
      · simp only [sub_zero]
        by_contra hlt
        push Not at hlt
        have hw_ball : H z ∈ ball (0 : ℂ) s := mem_ball_zero_iff.mpr hlt
        obtain ⟨z', hz', hHz'⟩ := hs_sub hw_ball
        have hz_eq : z' = z := hH_bij.injOn
          (ball_subset_ball (hrR.trans hR1).le hz') (hAnn_sub hz) hHz'
        rw [hz_eq] at hz'
        have h1 : ‖z‖ < r := mem_ball_zero_iff.mp hz'
        have h2 : r ≤ ‖z‖ := by simpa using hz.1
        linarith
      · simp only [sub_zero]
        exact (mem_ball_zero_iff.mp (hH_bij.mapsTo (hAnn_sub hz))).le
    have hTarget_cont : ContinuousOn (fun w : ℂ ↦ (‖w‖ ^ 2 : ℝ)⁻¹) Target := by
      refine (continuousOn_id.norm.pow 2).inv₀ fun w hw ↦ ?_
      have hs_le : s ≤ ‖w‖ := by simpa using hw.1
      exact pow_ne_zero 2 (show ‖w‖ ≠ 0 by linarith)
    have hTarget_int : IntegrableOn (fun w : ℂ ↦ (‖w‖ ^ 2 : ℝ)⁻¹) Target := by
      have hTarget_cpt : IsCompact Target := by
        have hcl : IsClosed Target :=
          (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
            (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
        exact (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hcl fun w hw ↦ by
          simpa [mem_closedBall_zero_iff] using hw.2
      exact hTarget_cont.integrableOn_compact hTarget_cpt
    have hJ_le : ∫ z in Ann, (fderiv ℝ H z).det / ‖H z‖ ^ 2 ≤ -2 * Real.pi * Real.log s := by
      rw [hcov]
      have hmono : ∫ w in H '' Ann, (‖w‖ ^ 2 : ℝ)⁻¹ ≤ ∫ w in Target, (‖w‖ ^ 2 : ℝ)⁻¹ :=
        setIntegral_mono_set hTarget_int
          (ae_of_all _ fun w ↦ inv_nonneg.mpr (sq_nonneg _)) hHAnn_sub.eventuallySubset
      refine hmono.trans_eq ?_
      rw [TauCeti.integral_annulus_eq_integral_circleMap hs.le hs1 hTarget_cont]
      have hstep : ∀ ρ ∈ uIoc s 1,
          ρ • ∫ θ in (-Real.pi)..Real.pi, (‖circleMap 0 ρ θ‖ ^ 2 : ℝ)⁻¹ =
            2 * Real.pi * ρ⁻¹ := fun ρ hρ ↦ by
        rw [uIoc_of_le hs1] at hρ
        have hρ_pos : 0 < ρ := hs.trans hρ.1
        have hconst : ∀ θ : ℝ, (‖circleMap 0 ρ θ‖ ^ 2 : ℝ)⁻¹ = (ρ ^ 2)⁻¹ := fun θ ↦ by
          rw [norm_circleMap_zero, abs_of_pos hρ_pos]
        simp_rw [hconst, intervalIntegral.integral_const, smul_eq_mul]
        field_simp [hρ_pos.ne']
        ring
      rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun ρ hρ ↦ hstep ρ hρ),
        intervalIntegral.integral_const_mul, integral_inv_of_pos hs one_pos,
        Real.log_div one_ne_zero hs.ne', Real.log_one, zero_sub]
      ring
    -- Replace `Ann` with `closedBall 0 R` for the `ν` integrals since `ν = 0` on `ball 0 r₀`.
    have hAnn_eq_cb : ∀ {φ : ℂ → ℝ}, (∀ z ∈ ball (0 : ℂ) r₀, φ z = 0) →
        ∫ z in Ann, φ z = ∫ z in closedBall (0 : ℂ) R, φ z := by
      intro φ hφ0
      have hsub : Ann ⊆ closedBall (0 : ℂ) R := fun z hz ↦ by
        simpa [mem_closedBall_zero_iff] using hz.2
      refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        measurableSet_closedBall.nullMeasurableSet hsub ?_).symm
      refine ae_of_all _ fun z hz ↦ ?_
      have hlt : ‖z‖ < r := by
        by_contra hge
        push Not at hge
        have hmem : z ∈ Ann := ⟨by simpa using hge, by simpa [mem_closedBall_zero_iff] using hz.1⟩
        exact hz.2 hmem
      exact hφ0 z (mem_ball_zero_iff.mpr (hlt.trans_le hrr₀))
    have hre_eq : ∫ z in Ann, (ν z / z ^ 2).re =
        ∫ z in closedBall (0 : ℂ) R, (ν z / z ^ 2).re :=
      hAnn_eq_cb fun z hz ↦ by simp [hν_zero z hz]
    have hsq_eq : ∫ z in Ann, ‖ν z‖ ^ 2 / ‖z‖ ^ 2 =
        ∫ z in closedBall (0 : ℂ) R, ‖ν z‖ ^ 2 / ‖z‖ ^ 2 :=
      hAnn_eq_cb fun z hz ↦ by simp [hν_zero z hz]
    rw [hre_eq, hsq_eq] at hint_mono
    have hlog_comb : Real.log (R * s / r) = Real.log (R / r) + Real.log s := by
      rw [mul_div_right_comm, Real.log_mul (div_pos (hr.trans hrR) hr).ne' hs.ne']
    rw [hlog_comb]
    linarith
  -- Step 3: For each `R ∈ (r₀, 1)`, get `2π log (R * ‖deriv H 0‖) ≤ RHS(R)` via local inverse.
  have hR_bound : ∀ R ∈ Ioo r₀ 1,
      2 * Real.pi * Real.log (R * ‖deriv H 0‖) ≤
        -2 * (∫ z in closedBall (0 : ℂ) R, (ν z / z ^ 2).re) +
          4 * (∫ z in closedBall (0 : ℂ) R, ‖ν z‖ ^ 2 / ‖z‖ ^ 2) := by
    intro R hR
    -- Use local holomorphic inverse `G` of `H` on `ball 0 r₀`.
    let e := hH_hol.toOpenPartialHomeomorph isOpen_ball
      (hH_bij.injOn.mono (ball_subset_ball hr₀1.le))
    have he_src : e.source = ball (0 : ℂ) r₀ :=
      DifferentiableOn.toOpenPartialHomeomorph_source _ _ _
    have he_tgt : e.target = H '' ball (0 : ℂ) r₀ :=
      DifferentiableOn.toOpenPartialHomeomorph_target _ _ _
    have he_app : ∀ z, e z = H z :=
      DifferentiableOn.toOpenPartialHomeomorph_apply _ _ _
    have hG_diff : DifferentiableOn ℂ e.symm (H '' ball (0 : ℂ) r₀) :=
      DifferentiableOn.differentiableOn_toOpenPartialHomeomorph_symm hH_hol isOpen_ball
        (hH_bij.injOn.mono (ball_subset_ball hr₀1.le))
    have h0_tgt : (0 : ℂ) ∈ H '' ball (0 : ℂ) r₀ := ⟨0, mem_ball_self hr₀, hH0⟩
    have hG_open : IsOpen (H '' ball (0 : ℂ) r₀) := he_tgt ▸ e.open_target
    have hG0 : e.symm 0 = 0 := by
      have hli := e.left_inv (he_src.symm ▸ mem_ball_self hr₀)
      rwa [he_app, hH0] at hli
    have hG_d0 : HasDerivAt e.symm (deriv H 0)⁻¹ 0 := by
      have hG_at : DifferentiableAt ℂ e.symm 0 := hG_diff.differentiableAt (hG_open.mem_nhds h0_tgt)
      have hH_d : HasDerivAt H (deriv H 0) (e.symm 0) := by
        rw [hG0]
        exact (hH_hol.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr₀))).hasDerivAt
      have hcomp := hH_d.comp 0 hG_at.hasDerivAt
      have hev : (H ∘ e.symm) =ᶠ[𝓝 (0 : ℂ)] id := by
        filter_upwards [hG_open.mem_nhds h0_tgt] with w hw
        simpa [he_app] using e.right_inv (he_tgt.symm ▸ hw)
      have h1 : deriv H 0 * deriv e.symm 0 = 1 :=
        hcomp.unique ((hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq hev)
      have hdeq : deriv e.symm 0 = (deriv H 0)⁻¹ :=
        eq_inv_of_mul_eq_one_right h1
      rw [← hdeq]
      exact hG_at.hasDerivAt
    -- For every `η > 0`, show `2π log (R / (‖deriv H 0‖⁻¹ + η)) ≤ RHS(R)`.
    have hη_bound : ∀ η : ℝ, 0 < η →
        2 * Real.pi * Real.log (R / (‖deriv H 0‖⁻¹ + η)) ≤
          -2 * (∫ z in closedBall (0 : ℂ) R, (ν z / z ^ 2).re) +
            4 * (∫ z in closedBall (0 : ℂ) R, ‖ν z‖ ^ 2 / ‖z‖ ^ 2) := by
      intro η hη
      have hK_pos : 0 < ‖deriv H 0‖⁻¹ + η := by positivity
      have hlo := (hasDerivAt_iff_isLittleO.mp hG_d0).bound hη
      obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.isOpen_iff.mp hG_open 0 h0_tgt
      obtain ⟨δ₂, hδ₂, hδ₂_prop⟩ := Metric.eventually_nhds_iff.mp hlo
      let s := min (min (δ₁ / 2) (δ₂ / 2)) (min (r₀ / (2 * (‖deriv H 0‖⁻¹ + η))) (1 / 2))
      have hs_pos : 0 < s := lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂))
        (lt_min (by positivity) (by norm_num))
      have hs_le1 : s ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))
      let r := (‖deriv H 0‖⁻¹ + η) * s
      have hr_pos : 0 < r := mul_pos hK_pos hs_pos
      have hr_le_r₀ : r ≤ r₀ := by
        have hs_le : s ≤ r₀ / (2 * (‖deriv H 0‖⁻¹ + η)) :=
          (min_le_right _ _).trans (min_le_left _ _)
        calc r = (‖deriv H 0‖⁻¹ + η) * s := rfl
          _ ≤ (‖deriv H 0‖⁻¹ + η) * (r₀ / (2 * (‖deriv H 0‖⁻¹ + η))) := by gcongr
          _ = r₀ / 2 := by field_simp [hK_pos.ne']
          _ ≤ r₀ := by linarith
      have hs_sub : ball (0 : ℂ) s ⊆ H '' ball (0 : ℂ) r := by
        intro w hw
        have hw_lt : ‖w‖ < s := mem_ball_zero_iff.mp hw
        have hw_δ₁ : w ∈ ball (0 : ℂ) δ₁ :=
          ball_subset_ball
            ((min_le_left _ _).trans ((min_le_left _ _).trans (half_lt_self hδ₁).le)) hw
        have hw_δ₂ : dist w 0 < δ₂ := by
          rw [dist_zero_right]
          exact hw_lt.trans_le ((min_le_left _ _).trans
            ((min_le_right _ _).trans (half_lt_self hδ₂).le))
        have hGw_le : ‖e.symm w‖ ≤ (‖deriv H 0‖⁻¹ + η) * ‖w‖ := by
          have hb := hδ₂_prop hw_δ₂
          rw [hG0, sub_zero, sub_zero, smul_eq_mul] at hb
          have htri := norm_sub_norm_le (e.symm w) (w * (deriv H 0)⁻¹)
          rw [norm_mul, norm_inv] at htri
          linarith
        have hGw_ball : e.symm w ∈ ball (0 : ℂ) r := by
          rw [mem_ball_zero_iff]
          exact hGw_le.trans_lt (mul_lt_mul_of_pos_left hw_lt hK_pos)
        exact ⟨e.symm w, hGw_ball,
          by simpa [he_app] using e.right_inv (he_tgt.symm ▸ hδ₁_sub hw_δ₁)⟩
      have hstep := hannulus hr_pos hr_le_r₀ hR.1 hR.2 hs_pos hs_le1 hs_sub
      have hrat : R * s / r = R / (‖deriv H 0‖⁻¹ + η) := by
        simp only [r]; field_simp [hs_pos.ne', hK_pos.ne']
      rwa [hrat] at hstep
    -- Let `η → 0⁺`.
    have htend : Tendsto (fun η : ℝ ↦ 2 * Real.pi * Real.log (R / (‖deriv H 0‖⁻¹ + η)))
        (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.pi * Real.log (R * ‖deriv H 0‖))) := by
      have hd_pos : 0 < ‖deriv H 0‖ := norm_pos_iff.mpr hH_d0
      have hR_pos : 0 < R := hr₀.trans hR.1
      have h1 : Tendsto (fun η : ℝ ↦ R / (‖deriv H 0‖⁻¹ + η)) (𝓝[>] 0) (𝓝 (R * ‖deriv H 0‖)) := by
        have hlim : R / (‖deriv H 0‖⁻¹ + 0) = R * ‖deriv H 0‖ := by rw [add_zero, div_inv_eq_mul]
        rw [← hlim]
        exact (tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_id)
          (by positivity)).mono_left nhdsWithin_le_nhds
      exact tendsto_const_nhds.mul
        ((Real.continuousAt_log (mul_pos hR_pos hd_pos).ne').tendsto.comp h1)
    exact le_of_tendsto htend
      (Filter.eventually_of_mem self_mem_nhdsWithin fun η hη ↦ hη_bound η hη)
  -- Step 4: Let `R → 1⁻` using dominated convergence on `ball 0 1`.
  let f₁ : ℂ → ℝ := fun z ↦ (ν z / z ^ 2).re
  let f₂ : ℂ → ℝ := fun z ↦ ‖ν z‖ ^ 2 / ‖z‖ ^ 2
  have hf₁_meas : AEStronglyMeasurable f₁ (volume.restrict (ball (0 : ℂ) 1)) := by
    have hcont : ContinuousOn f₁ (ball (0 : ℂ) 1) := by
      intro z hz
      by_cases hz0 : ‖z‖ < r₀
      · have hev : f₁ =ᶠ[𝓝 z] 0 := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz0)] with w hw
          simp [f₁, hν_zero w hw]
        exact (continuousAt_const.congr hev.symm).continuousWithinAt
      · push Not at hz0
        have hzne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz0; linarith
        exact Complex.continuous_re.continuousAt.comp_continuousWithinAt
          ((hν_cont z hz).div (continuousWithinAt_id.pow 2) (pow_ne_zero 2 hzne))
    exact hcont.aestronglyMeasurable measurableSet_ball
  have hf₂_meas : AEStronglyMeasurable f₂ (volume.restrict (ball (0 : ℂ) 1)) := by
    have hcont : ContinuousOn f₂ (ball (0 : ℂ) 1) := by
      intro z hz
      by_cases hz0 : ‖z‖ < r₀
      · have hev : f₂ =ᶠ[𝓝 z] 0 := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz0)] with w hw
          simp [f₂, hν_zero w hw]
        exact (continuousAt_const.congr hev.symm).continuousWithinAt
      · push Not at hz0
        have hzne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz0; linarith
        exact ((hν_cont z hz).norm.pow 2).div (continuousWithinAt_id.norm.pow 2)
          (pow_ne_zero 2 (norm_ne_zero_iff.mpr hzne))
    exact hcont.aestronglyMeasurable measurableSet_ball
  have hf₁_bound : ∀ z ∈ ball (0 : ℂ) 1, ‖f₁ z‖ ≤ (2 * r₀ ^ 2)⁻¹ := fun z hz ↦ by
    by_cases hz0 : ‖z‖ < r₀
    · rw [show f₁ z = 0 by simp [f₁, hν_zero z (mem_ball_zero_iff.mpr hz0)], norm_zero]
      positivity
    · push Not at hz0
      calc ‖(ν z / z ^ 2).re‖ ≤ ‖ν z / z ^ 2‖ := Complex.abs_re_le_norm _
        _ = ‖ν z‖ / ‖z‖ ^ 2 := by rw [norm_div, norm_pow]
        _ ≤ 2⁻¹ / r₀ ^ 2 := div_le_div₀ (by positivity) (hν_half z hz) (sq_pos_of_pos hr₀)
            (sq_le_sq' (by linarith) hz0)
        _ = (2 * r₀ ^ 2)⁻¹ := by ring
  have hf₂_bound : ∀ z ∈ ball (0 : ℂ) 1, ‖f₂ z‖ ≤ (4 * r₀ ^ 2)⁻¹ := fun z hz ↦ by
    by_cases hz0 : ‖z‖ < r₀
    · rw [show f₂ z = 0 by simp [f₂, hν_zero z (mem_ball_zero_iff.mpr hz0)], norm_zero]
      positivity
    · push Not at hz0
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
      calc ‖ν z‖ ^ 2 / ‖z‖ ^ 2
          ≤ (2⁻¹) ^ 2 / r₀ ^ 2 := div_le_div₀ (by positivity)
            (sq_le_sq' (by linarith [norm_nonneg (ν z)]) (hν_half z hz))
            (sq_pos_of_pos hr₀) (sq_le_sq' (by linarith) hz0)
        _ = (4 * r₀ ^ 2)⁻¹ := by ring
  have htend_cb : ∀ {φ : ℂ → ℝ} {C : ℝ},
      AEStronglyMeasurable φ (volume.restrict (ball (0 : ℂ) 1)) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ ≤ C) →
      Tendsto (fun R : ℝ ↦ ∫ z in closedBall (0 : ℂ) R, φ z)
        (𝓝[<] (1 : ℝ)) (𝓝 (∫ z in ball (0 : ℂ) 1, φ z)) := by
    intro φ C hmeas hbdd
    have hvol : volume (ball (0 : ℂ) 1) < ⊤ := measure_ball_lt_top
    have : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) 1)) := ⟨by simpa using hvol⟩
    have hint_C : Integrable (fun _ : ℂ ↦ C) (volume.restrict (ball (0 : ℂ) 1)) :=
      integrable_const C
    have heq_ind : ∀ R ∈ Ioo r₀ 1,
        ∫ z in closedBall (0 : ℂ) R, φ z =
          ∫ z in ball (0 : ℂ) 1, (closedBall (0 : ℂ) R).indicator φ z := fun R hR ↦ by
      rw [setIntegral_indicator measurableSet_closedBall,
        inter_eq_self_of_subset_right (closedBall_subset_ball hR.2)]
    refine (tendsto_integral_filter_of_dominated_convergence
      (F := fun R ↦ (closedBall (0 : ℂ) R).indicator φ) (fun _ ↦ C) ?_ ?_ hint_C ?_).congr' ?_
    · filter_upwards [Ioo_mem_nhdsLT hr₀1] with R _
      exact hmeas.indicator measurableSet_closedBall
    · filter_upwards [Ioo_mem_nhdsLT hr₀1] with R _
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      by_cases hzm : z ∈ closedBall (0 : ℂ) R
      · simpa [indicator_of_mem hzm] using hbdd z hz
      · rw [indicator_of_notMem hzm, norm_zero]
        exact (norm_nonneg (φ z)).trans (hbdd z hz)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hzn] with R hR
      exact (indicator_of_mem (mem_closedBall_zero_iff.mpr hR.1.le) φ).symm
    · filter_upwards [Ioo_mem_nhdsLT hr₀1] with R hR
      exact (heq_ind R hR).symm
  have htend_lhs : Tendsto (fun R : ℝ ↦ 2 * Real.pi * Real.log (R * ‖deriv H 0‖))
      (𝓝[<] (1 : ℝ)) (𝓝 (2 * Real.pi * Real.log ‖deriv H 0‖)) := by
    have hd_pos : 0 < ‖deriv H 0‖ := norm_pos_iff.mpr hH_d0
    have h1 : Tendsto (fun R : ℝ ↦ R * ‖deriv H 0‖) (𝓝[<] 1) (𝓝 (1 * ‖deriv H 0‖)) :=
      (tendsto_id.mul tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    rw [one_mul] at h1
    exact tendsto_const_nhds.mul ((Real.continuousAt_log hd_pos.ne').tendsto.comp h1)
  have htend_rhs : Tendsto (fun R : ℝ ↦
        -2 * (∫ z in closedBall (0 : ℂ) R, f₁ z) + 4 * (∫ z in closedBall (0 : ℂ) R, f₂ z))
      (𝓝[<] (1 : ℝ))
      (𝓝 (-2 * (∫ z in ball (0 : ℂ) 1, f₁ z) + 4 * (∫ z in ball (0 : ℂ) 1, f₂ z))) :=
    (tendsto_const_nhds.mul (htend_cb hf₁_meas hf₁_bound)).add
      (tendsto_const_nhds.mul (htend_cb hf₂_meas hf₂_bound))
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT hr₀1) fun R hR ↦ hR_bound R hR)

end TauCeti.RiemannSurface
