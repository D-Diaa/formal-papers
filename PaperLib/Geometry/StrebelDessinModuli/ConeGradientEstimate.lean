module

public import PaperLib.Geometry.StrebelDessinModuli.ConeRigidity

import PaperLib.Geometry.StrebelDessinModuli.ConeLiouvilleMap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Elliptic Regularity Upgrade and Polar-Fourier Interior `C¹` Gradient Bound

Foundations (Lean with standard axioms) for upgrading `C²` regularity of `log g.density` to `C^∞`
on the regular locus of a `ConeSphericalMetric`, together with the polar-Fourier interior `C¹`
gradient bound `|∂_i w(z₀)| ≤ 2 M + (2 / 3) L` on unit disks.

## Main declarations

* `SphericalConeGeometry.contDiffAt_log_density_of_notMem_support`: elliptic regularity upgrade
  from `C²` to `C^∞` on the regular locus via local spherical developing maps.
* `SphericalConeGeometry.interior_deriv_le_of_contDiff`: polar-Fourier interior `C¹` gradient
  bound `|∂_x w(z₀)|, |∂_y w(z₀)| ≤ 2 M + (2 / 3) L` for `C²` functions on `closedBall z₀ 1`.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric OnePoint Set Topology
open scoped Interval

namespace SphericalConeGeometry

open TauCeti.RiemannSurface

/-! ### 1. Elliptic Regularity Upgrade (`C²` to `C^∞`) on the Regular Locus -/

/-- Away from the conical support, `log g.density` is `C^∞`-smooth (`ContDiffAt ℝ (⊤ : ℕ∞)`),
bootstrapped from `C²` regularity via local spherical developing maps. -/
theorem contDiffAt_log_density_of_notMem_support (g : ConeSphericalMetric) {z₀ : ℂ}
    (hz₀ : (z₀ : OnePoint ℂ) ∉ g.divisor.support) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w ↦ Real.log (g.density w)) z₀ := by
  have hopen : IsOpen {w : ℂ | (w : OnePoint ℂ) ∉ g.divisor.support} :=
    g.divisor.support.finite_toSet.isClosed.isOpen_compl.preimage OnePoint.continuous_coe
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen z₀ hz₀
  obtain ⟨f, hf⟩ := exists_local_developing_map hr
    (fun w hw ↦ g.density_pos w (hball hw))
    (fun w hw ↦ g.smooth_log_density w (hball hw))
    (fun w hw ↦ g.curvature_one w (hball hw))
  obtain ⟨A, hA_su2, hA0⟩ := exists_su2_smul_eq_zero (f z₀)
  let f₁ : ℂ → OnePoint ℂ := fun w ↦ A • f w
  have hf₁ : IsSphericalDevMap g.density f₁ (ball z₀ r) := hf.smul_su2 isOpen_ball hA_su2
  have hf₁_cont : ContinuousAt f₁ z₀ :=
    (hf₁.1.mdifferentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).continuousAt
  have hne_nhds : ∀ᶠ w in 𝓝 z₀, f₁ w ≠ ∞ :=
    hf₁_cont.eventually (isOpen_ne.mem_nhds (by simp [f₁, hA0]))
  obtain ⟨r', hr', hball'⟩ := Metric.eventually_nhds_iff_ball.mp
    (hne_nhds.and (isOpen_ball.mem_nhds (mem_ball_self hr)))
  let h : ℂ → ℂ := affineChart ∘ f₁
  have hh_diff : DifferentiableOn ℂ h (ball z₀ r') := fun w hw ↦
    (hf₁.differentiableAt_affine isOpen_ball (hball' w hw).2 (hball' w hw).1).differentiableWithinAt
  have hh_cdC : ContDiffOn ℂ ⊤ h (ball z₀ r') := hh_diff.contDiffOn isOpen_ball
  have hh_cd : ContDiffAt ℝ (⊤ : ℕ∞) h z₀ :=
    ((hh_cdC.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr'))).restrict_scalars ℝ).of_le le_top
  have hdh_cd : ContDiffAt ℝ (⊤ : ℕ∞) (deriv h) z₀ := by
    have hdh_diff : DifferentiableOn ℂ (deriv h) (ball z₀ r') :=
      hh_diff.deriv isOpen_ball
    exact (((hdh_diff.contDiffOn isOpen_ball).contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_self hr'))).restrict_scalars ℝ).of_le le_top
  have heq : (fun w ↦ Real.log (g.density w)) =ᶠ[𝓝 z₀]
      fun w ↦ Real.log (roundSphereDensity (h w)) + 2 * Real.log ‖deriv h w‖ := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr')] with w hw
    have hmet : roundSphereDensity (h w) * ‖deriv h w‖ ^ 2 = g.density w :=
      hf₁.2.1 w (hball' w hw).2 (hball' w hw).1
    have hpos_g : 0 < g.density w := g.density_pos w (hball (hball' w hw).2)
    have hpos_r : 0 < roundSphereDensity (h w) := roundSphereDensity_pos (h w)
    have hdn : ‖deriv h w‖ ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero, mul_zero] at hmet
      linarith
    rw [← hmet, Real.log_mul hpos_r.ne' (pow_ne_zero 2 hdn), Real.log_pow]
    push_cast; ring
  have hdh0 : deriv h z₀ ≠ 0 := by
    have hmet := hf₁.2.1 z₀ (mem_ball_self hr) (by simp [f₁, hA0])
    intro h0
    rw [show deriv (affineChart ∘ f₁) z₀ = 0 from h0, norm_zero, zero_pow two_ne_zero,
      mul_zero] at hmet
    linarith [g.density_pos z₀ hz₀]
  have hcd1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun w ↦ Real.log (roundSphereDensity (h w))) z₀ :=
    ((contDiff_roundSphereDensity (n := (⊤ : ℕ∞))).contDiffAt.comp z₀ hh_cd).log
      (roundSphereDensity_pos (h z₀)).ne'
  have hcd2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun w ↦ 2 * Real.log ‖deriv h w‖) z₀ :=
    contDiffAt_const.mul ((hdh_cd.norm ℝ hdh0).log (norm_ne_zero_iff.mpr hdh0))
  exact (hcd1.add hcd2).congr_of_eventuallyEq heq

/-! ### 2. Polar-Fourier Interior `C¹` Gradient Bound -/

private lemma hasDerivAt_intervalIntegral_of_continuous {a b x₀ δ : ℝ} (hδ : 0 < δ)
    {F F' : ℝ → ℝ → ℝ}
    (hF_cont : ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), ContinuousOn (F x) (uIcc a b))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2)
      (Icc (x₀ - δ / 2) (x₀ + δ / 2) ×ˢ uIcc a b))
    (hderiv : ∀ x ∈ Icc (x₀ - δ / 2) (x₀ + δ / 2), ∀ t ∈ uIcc a b,
      HasDerivAt (fun s ↦ F s t) (F' x t) x) :
    HasDerivAt (fun x ↦ ∫ t in a..b, F x t) (∫ t in a..b, F' x₀ t) x₀ := by
  have hcomp : IsCompact (Icc (x₀ - δ / 2) (x₀ + δ / 2) ×ˢ uIcc a b) :=
    isCompact_Icc.prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hF'_cont
  have hs_mem : Icc (x₀ - δ / 2) (x₀ + δ / 2) ∈ 𝓝 x₀ :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) (volume.restrict (Ι a b)) := by
    filter_upwards [Ioo_mem_nhds (by linarith : x₀ - δ < x₀) (by linarith : x₀ < x₀ + δ)]
      with x hx
    exact ((hF_cont x hx).aestronglyMeasurable measurableSet_uIcc).mono_set uIoc_subset_uIcc
  have hF0_int : IntervalIntegrable (F x₀) volume a b :=
    (hF_cont x₀ ⟨by linarith, by linarith⟩).intervalIntegrable
  have hF'0_cont : ContinuousOn (F' x₀) (uIcc a b) :=
    hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht ↦ ⟨⟨by linarith, by linarith⟩, ht⟩)
  have hF'0_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (Ι a b)) :=
    (hF'0_cont.aestronglyMeasurable measurableSet_uIcc).mono_set uIoc_subset_uIcc
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ C)
    hs_mem hF_meas hF0_int hF'0_meas ?_ intervalIntegrable_const ?_).2
  · exact Filter.Eventually.of_forall fun t ht x hx ↦
      hC (x, t) ⟨hx, uIoc_subset_uIcc ht⟩
  · exact Filter.Eventually.of_forall fun t ht x hx ↦
      hderiv x hx t (uIoc_subset_uIcc ht)

private lemma hasDerivAt_unitCircle (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * I))
      (I * Complex.exp ((θ : ℂ) * I)) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * I) I θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const I
  simpa [mul_comm] using h1.cexp

private lemma polar_laplacian_bilinear (H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (θ : ℝ) :
    H (Complex.exp ((θ : ℂ) * I)) (Complex.exp ((θ : ℂ) * I)) +
      H (I * Complex.exp ((θ : ℂ) * I)) (I * Complex.exp ((θ : ℂ) * I)) =
      H 1 1 + H I I := by
  have he : Complex.exp ((θ : ℂ) * I) = Real.cos θ • (1 : ℂ) + Real.sin θ • I := by
    rw [Complex.exp_mul_I]; apply Complex.ext <;> simp [Complex.real_smul]
  have hie : I * Complex.exp ((θ : ℂ) * I) = (-Real.sin θ) • (1 : ℂ) + Real.cos θ • I := by
    rw [Complex.exp_mul_I]; apply Complex.ext <;> simp [Complex.real_smul]
  rw [hie, he]
  simp only [map_add, _root_.map_smul, add_apply, smul_apply, smul_eq_mul]
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  linear_combination (H 1 1 + H I I) * hcs

private lemma integral_cos_zero_two_pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ Real.hasDerivAt_sin θ) (Real.continuous_cos.intervalIntegrable 0 (2 * Real.pi))
  rw [h]
  simp [Real.sin_two_pi, Real.sin_zero]

private lemma integral_sin_mul_cos_zero_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * Real.cos θ = 0 := by
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ (1 / 2 : ℝ) * Real.sin t ^ 2) (Real.sin θ * Real.cos θ) θ :=
    fun θ _ ↦ by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        (((Real.hasDerivAt_sin θ).pow 2).const_mul (1 / 2 : ℝ))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_sin.mul Real.continuous_cos).intervalIntegrable 0 (2 * Real.pi))
  rw [h]
  simp [Real.sin_two_pi, Real.sin_zero]

private lemma integral_cos_sq_zero_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 = Real.pi := by
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ t / 2 + Real.sin (2 * t) / 4) (Real.cos θ ^ 2) θ := fun θ _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t) / 4) (Real.cos (2 * θ) / 2) θ := by
      have ha : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 θ := by simpa using (hasDerivAt_id θ).const_mul 2
      refine ((ha.sin).div_const 4).congr_deriv ?_
      ring
    refine (h1.add h2).congr_deriv ?_
    rw [Real.cos_two_mul]; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.pow 2).intervalIntegrable 0 (2 * Real.pi))
  have hs : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show (2 : ℝ) * (2 * Real.pi) = ((4 : ℤ) : ℝ) * Real.pi by norm_num; ring]
    exact Real.sin_int_mul_pi 4
  rw [h]
  simp [hs]

private lemma interior_deriv_zero_one_le {w : ℂ → ℝ} {M L : ℝ}
    (hw : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 w z)
    (hM : ∀ z ∈ closedBall (0 : ℂ) 1, |w z| ≤ M)
    (hL : ∀ z ∈ closedBall (0 : ℂ) 1, |complexLaplacian w z| ≤ L) :
    |fderiv ℝ w 0 1| ≤ 2 * M + (2 / 3) * L := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 (mem_closedBall_self zero_le_one))
  have hL0 : 0 ≤ L := le_trans (abs_nonneg _) (hL 0 (mem_closedBall_self zero_le_one))
  -- Expand the `C²` locus slightly beyond `closedBall 0 1` by compactness.
  have hopen : IsOpen {z : ℂ | ContDiffAt ℝ 2 w z} := by
    rw [isOpen_iff_eventually]
    intro z hz
    exact ContDiffAt.eventually (n := 2) hz (by decide)
  obtain ⟨ε, hε, hball_cd⟩ : ∃ ε > 0, ∀ z ∈ ball (0 : ℂ) (1 + ε), ContDiffAt ℝ 2 w z := by
    have hsub : closedBall (0 : ℂ) 1 ⊆ {z : ℂ | ContDiffAt ℝ 2 w z} := hw
    have hcomp : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
    by_cases hne : ({z : ℂ | ContDiffAt ℝ 2 w z}ᶜ : Set ℂ).Nonempty
    · obtain ⟨ε, hε, hth⟩ := hcomp.exists_thickening_subset_open hopen hsub
      refine ⟨ε, hε, fun z hz ↦ hth ?_⟩
      rw [Metric.mem_thickening_iff]
      by_cases h1 : ‖z‖ ≤ 1
      · exact ⟨z, by simpa using h1, by simpa using hε⟩
      · push Not at h1
        have hnz : 0 < ‖z‖ := by linarith
        refine ⟨(‖z‖⁻¹ : ℝ) • z, ?_, ?_⟩
        · simp [inv_mul_cancel₀ hnz.ne']
        · rw [dist_eq_norm, show z - (‖z‖⁻¹ : ℝ) • z = (1 - ‖z‖⁻¹) • z by
              rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1.le))]
          have hzlt : ‖z‖ < 1 + ε := by simpa using hz
          have hmul : (1 - ‖z‖⁻¹) * ‖z‖ = ‖z‖ - 1 := by
            rw [sub_mul, one_mul, inv_mul_cancel₀ hnz.ne']
          linarith
    · rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hne
      refine ⟨1, zero_lt_one, fun z _ ↦ ?_⟩
      have hz_mem : z ∈ {z : ℂ | ContDiffAt ℝ 2 w z} := by rw [hne]; trivial
      exact hz_mem
  let e : ℝ → ℂ := fun θ ↦ Complex.exp ((θ : ℂ) * I)
  let Φ : ℝ → ℝ → ℂ := fun r θ ↦ (r : ℂ) * e θ
  have he_norm : ∀ θ : ℝ, ‖e θ‖ = 1 := fun θ ↦ Complex.norm_exp_ofReal_mul_I θ
  have hΦ_norm : ∀ r θ : ℝ, ‖Φ r θ‖ = |r| := fun r θ ↦ by
    simp [Φ, Complex.norm_real, he_norm]
  have hΦ_mem : ∀ r ∈ Ioo (-ε) (1 + ε), ∀ θ : ℝ, Φ r θ ∈ ball (0 : ℂ) (1 + ε) := fun r hr θ ↦ by
    rw [mem_ball_zero_iff, hΦ_norm]
    exact abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩
  have hΦ_cd : ∀ r ∈ Ioo (-ε) (1 + ε), ∀ θ : ℝ, ContDiffAt ℝ 2 w (Φ r θ) :=
    fun r hr θ ↦ hball_cd _ (hΦ_mem r hr θ)
  have hΦ_diff_r : ∀ r θ : ℝ, HasDerivAt (fun s : ℝ ↦ Φ s θ) (e θ) r := fun r θ ↦ by
    simpa [Φ] using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (e θ)
  have hΦ_diff_θ : ∀ r θ : ℝ, HasDerivAt (fun t : ℝ ↦ Φ r t) ((r : ℂ) * (I * e θ)) θ :=
    fun r θ ↦ (hasDerivAt_unitCircle θ).const_mul (r : ℂ)
  -- Radial and angular derivatives of `w̃(r, θ) = w(Φ r θ)`.
  let wr : ℝ → ℝ → ℝ := fun r θ ↦ fderiv ℝ w (Φ r θ) (e θ)
  let wrr : ℝ → ℝ → ℝ := fun r θ ↦ fderiv ℝ (fderiv ℝ w) (Φ r θ) (e θ) (e θ)
  let wθ : ℝ → ℝ → ℝ := fun r θ ↦ fderiv ℝ w (Φ r θ) ((r : ℂ) * (I * e θ))
  let wθθ : ℝ → ℝ → ℝ := fun r θ ↦
    fderiv ℝ (fderiv ℝ w) (Φ r θ) ((r : ℂ) * (I * e θ)) ((r : ℂ) * (I * e θ)) -
      fderiv ℝ w (Φ r θ) ((r : ℂ) * e θ)
  have hwr_deriv : ∀ r ∈ Ioo (-ε) (1 + ε), ∀ θ : ℝ,
      HasDerivAt (fun s : ℝ ↦ w (Φ s θ)) (wr r θ) r := fun r hr θ ↦ by
    have hd : DifferentiableAt ℝ w (Φ r θ) := (hΦ_cd r hr θ).differentiableAt (by decide)
    exact hd.hasFDerivAt.comp_hasDerivAt r (hΦ_diff_r r θ)
  have hwrr_deriv : ∀ r ∈ Ioo (-ε) (1 + ε), ∀ θ : ℝ,
      HasDerivAt (fun s : ℝ ↦ wr s θ) (wrr r θ) r := fun r hr θ ↦ by
    have hd : DifferentiableAt ℝ (fderiv ℝ w) (Φ r θ) :=
      ((hΦ_cd r hr θ).fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
    have hcomp : HasDerivAt (fun s : ℝ ↦ fderiv ℝ w (Φ s θ))
        (fderiv ℝ (fderiv ℝ w) (Φ r θ) (e θ)) r :=
      hd.hasFDerivAt.comp_hasDerivAt r (hΦ_diff_r r θ)
    exact (ContinuousLinearMap.apply ℝ ℝ (e θ)).hasFDerivAt.comp_hasDerivAt r hcomp
  have hwθ_deriv : ∀ r ∈ Ioo (-ε) (1 + ε), ∀ θ : ℝ,
      HasDerivAt (fun t : ℝ ↦ w (Φ r t)) (wθ r θ) θ := fun r hr θ ↦ by
    have hd : DifferentiableAt ℝ w (Φ r θ) := (hΦ_cd r hr θ).differentiableAt (by decide)
    exact hd.hasFDerivAt.comp_hasDerivAt θ (hΦ_diff_θ r θ)
  have hwθθ_deriv : ∀ r ∈ Ioo (-ε) (1 + ε), ∀ θ : ℝ,
      HasDerivAt (fun t : ℝ ↦ wθ r t) (wθθ r θ) θ := fun r hr θ ↦ by
    have hd : DifferentiableAt ℝ (fderiv ℝ w) (Φ r θ) :=
      ((hΦ_cd r hr θ).fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
    have hc : HasDerivAt (fun t : ℝ ↦ fderiv ℝ w (Φ r t))
        (fderiv ℝ (fderiv ℝ w) (Φ r θ) ((r : ℂ) * (I * e θ))) θ :=
      hd.hasFDerivAt.comp_hasDerivAt θ (hΦ_diff_θ r θ)
    have hu : HasDerivAt (fun t : ℝ ↦ (r : ℂ) * (I * e t)) (-((r : ℂ) * e θ)) θ := by
      have h1 := ((hasDerivAt_unitCircle θ).const_mul I).const_mul (r : ℂ)
      refine h1.congr_deriv ?_
      simp only [e]
      rw [← mul_assoc I I, I_mul_I]
      ring
    simpa [wθ, wθθ, map_neg, sub_eq_add_neg] using hc.clm_apply hu
  -- Continuity of `w ∘ Φ`, `wr`, `wrr` on `Ioo (-ε) (1 + ε) × ℝ`.
  have hΦ_cont : Continuous (fun p : ℝ × ℝ ↦ Φ p.1 p.2) :=
    (Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have hw_cont : ContinuousOn w (ball (0 : ℂ) (1 + ε)) :=
    fun z hz ↦ (hball_cd z hz).continuousAt.continuousWithinAt
  have hfd_cont : ContinuousOn (fderiv ℝ w) (ball (0 : ℂ) (1 + ε)) :=
    fun z hz ↦ ((hball_cd z hz).fderiv_right (m := 1) (by decide)).continuousAt.continuousWithinAt
  have hfd2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ w)) (ball (0 : ℂ) (1 + ε)) :=
    fun z hz ↦ (((hball_cd z hz).fderiv_right (m := 1) (by decide)).fderiv_right (m := 0)
      (by decide)).continuousAt.continuousWithinAt
  have he_cont : Continuous e :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hwr_cont : ContinuousOn (fun p : ℝ × ℝ ↦ wr p.1 p.2) (Ioo (-ε) (1 + ε) ×ˢ univ) := by
    refine ContinuousOn.clm_apply ?_ (he_cont.comp continuous_snd).continuousOn
    exact hfd_cont.comp hΦ_cont.continuousOn (fun p hp ↦ hΦ_mem p.1 hp.1 p.2)
  have hwrr_cont : ContinuousOn (fun p : ℝ × ℝ ↦ wrr p.1 p.2) (Ioo (-ε) (1 + ε) ×ˢ univ) := by
    refine ContinuousOn.clm_apply
      (ContinuousOn.clm_apply ?_ (he_cont.comp continuous_snd).continuousOn)
      (he_cont.comp continuous_snd).continuousOn
    exact hfd2_cont.comp hΦ_cont.continuousOn (fun p hp ↦ hΦ_mem p.1 hp.1 p.2)
  have hwΦ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ w (Φ p.1 p.2)) (Ioo (-ε) (1 + ε) ×ˢ univ) :=
    hw_cont.comp hΦ_cont.continuousOn (fun p hp ↦ hΦ_mem p.1 hp.1 p.2)
  -- Polar Laplacian identity at every `(r, θ)` with `r ∈ Ioo (-ε) (1 + ε)`.
  have hpolar_lap : ∀ r ∈ Ioo (-ε) (1 + ε), ∀ θ : ℝ,
      r ^ 2 * wrr r θ + r * wr r θ + wθθ r θ = r ^ 2 * complexLaplacian w (Φ r θ) := by
    intro r hr θ
    rw [complexLaplacian_eq_sndFDeriv (hΦ_cd r hr θ)]
    have hsmul : ∀ (v : ℂ), (r : ℂ) * v = r • v := fun v ↦ by rw [Complex.real_smul]
    simp only [wr, wrr, wθθ, hsmul, _root_.map_smul, smul_apply, smul_eq_mul]
    have hbil := polar_laplacian_bilinear (fderiv ℝ (fderiv ℝ w) (Φ r θ)) θ
    change _ = r ^ 2 * _
    simp only [e] at *
    linear_combination r ^ 2 * hbil
  -- Single-antiderivative integration by parts: `∫₀^{2π} (wθθ + w̃) cos θ = 0`.
  have hibp : ∀ r ∈ Ioo (-ε) (1 + ε),
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (wθθ r θ + w (Φ r θ)) * Real.cos θ = 0 := by
    intro r hr
    let antideriv : ℝ → ℝ := fun θ ↦ wθ r θ * Real.cos θ + w (Φ r θ) * Real.sin θ
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt antideriv ((wθθ r θ + w (Φ r θ)) * Real.cos θ) θ := fun θ _ ↦ by
      have h1 := (hwθθ_deriv r hr θ).mul (Real.hasDerivAt_cos θ)
      have h2 := (hwθ_deriv r hr θ).mul (Real.hasDerivAt_sin θ)
      refine (h1.add h2).congr_deriv ?_
      ring
    have hint : IntervalIntegrable (fun θ ↦ (wθθ r θ + w (Φ r θ)) * Real.cos θ)
        volume 0 (2 * Real.pi) := by
      have hwθθ_c : Continuous (fun θ ↦ wθθ r θ) := by
        have h1 : Continuous (fun θ ↦ fderiv ℝ (fderiv ℝ w) (Φ r θ)) :=
          hfd2_cont.comp_continuous (continuous_const.mul he_cont) (fun θ ↦ hΦ_mem r hr θ)
        have h2 : Continuous (fun θ ↦ fderiv ℝ w (Φ r θ)) :=
          hfd_cont.comp_continuous (continuous_const.mul he_cont) (fun θ ↦ hΦ_mem r hr θ)
        have hv1 : Continuous (fun θ ↦ (r : ℂ) * (I * e θ)) :=
          continuous_const.mul (continuous_const.mul he_cont)
        have hv2 : Continuous (fun θ ↦ (r : ℂ) * e θ) := continuous_const.mul he_cont
        exact ((h1.clm_apply hv1).clm_apply hv1).sub (h2.clm_apply hv2)
      have hw_c : Continuous (fun θ ↦ w (Φ r θ)) :=
        hwΦ_cont.comp_continuous (continuous_const.prodMk continuous_id) (fun θ ↦ ⟨hr, trivial⟩)
      exact ((hwθθ_c.add hw_c).mul Real.continuous_cos).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have he2pi : e (2 * Real.pi) = e 0 := by
      simp only [e, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero]
      exact Complex.exp_two_pi_mul_I
    simp [antideriv, wθ, Φ, he2pi, Real.cos_two_pi, Real.sin_two_pi]
  -- Define `a₁`, `p`, and `f₁`.
  let a₁ : ℝ → ℝ := fun r ↦ (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), w (Φ r θ) * Real.cos θ
  let a₁' : ℝ → ℝ := fun r ↦ (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), wr r θ * Real.cos θ
  let p : ℝ → ℝ := fun r ↦
    (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (r ^ 2 * wr r θ - r * w (Φ r θ)) * Real.cos θ
  let f₁ : ℝ → ℝ := fun r ↦
    (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), complexLaplacian w (Φ r θ) * Real.cos θ
  -- Derivative of `a₁` on `[0, 1]`.
  have ha₁_deriv : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt a₁ (a₁' r) r := fun r hr ↦ by
    have hδ : 0 < ε / 2 := half_pos hε
    have hsub : Ioo (r - ε / 2) (r + ε / 2) ⊆ Ioo (-ε) (1 + ε) :=
      fun s hs ↦ ⟨by linarith [hr.1, hs.1], by linarith [hr.2, hs.2]⟩
    have hsubC : Icc (r - ε / 2 / 2) (r + ε / 2 / 2) ⊆ Ioo (-ε) (1 + ε) :=
      fun s hs ↦ ⟨by linarith [hr.1, hs.1], by linarith [hr.2, hs.2]⟩
    have hint := hasDerivAt_intervalIntegral_of_continuous (a := 0) (b := 2 * Real.pi) hδ
      (F := fun s θ ↦ w (Φ s θ) * Real.cos θ) (F' := fun s θ ↦ wr s θ * Real.cos θ)
      (fun s hs ↦ (hwΦ_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun θ _ ↦ ⟨hsub hs, trivial⟩)).mul Real.continuous_cos.continuousOn)
      ((hwr_cont.mono (Set.prod_mono hsubC (subset_univ _))).mul
        (Real.continuous_cos.comp continuous_snd).continuousOn)
      (fun s hs θ _ ↦ (hwr_deriv s (hsubC hs) θ).mul_const (Real.cos θ))
    exact hint.const_mul (1 / Real.pi)
  -- `a₁(0) = 0` and `a₁'(0) = fderiv ℝ w 0 1`.
  have ha₁_zero : a₁ 0 = 0 := by
    simp only [a₁, Φ, Complex.ofReal_zero, zero_mul]
    rw [intervalIntegral.integral_const_mul, integral_cos_zero_two_pi, mul_zero, mul_zero]
  have ha₁'_zero : a₁' 0 = fderiv ℝ w 0 1 := by
    have hrew : ∀ θ : ℝ, wr 0 θ * Real.cos θ =
        fderiv ℝ w 0 1 * Real.cos θ ^ 2 + fderiv ℝ w 0 I * (Real.sin θ * Real.cos θ) := fun θ ↦ by
      have he : e θ = Real.cos θ • (1 : ℂ) + Real.sin θ • I := by
        simp only [e]; rw [Complex.exp_mul_I]; apply Complex.ext <;> simp [Complex.real_smul]
      simp only [wr, Φ, Complex.ofReal_zero, zero_mul, he, map_add, _root_.map_smul, smul_eq_mul]
      ring
    simp only [a₁', hrew]
    have hi1 : IntervalIntegrable (fun θ ↦ fderiv ℝ w 0 1 * Real.cos θ ^ 2) volume 0
        (2 * Real.pi) :=
      (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable 0 (2 * Real.pi)
    have hi2 : IntervalIntegrable (fun θ ↦ fderiv ℝ w 0 I * (Real.sin θ * Real.cos θ)) volume 0
        (2 * Real.pi) :=
      (continuous_const.mul (Real.continuous_sin.mul Real.continuous_cos)).intervalIntegrable
        0 (2 * Real.pi)
    rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_sq_zero_two_pi, integral_sin_mul_cos_zero_two_pi]
    field_simp [Real.pi_ne_zero]; ring
  -- `p(r) = r ^ 2 * a₁'(r) - r * a₁(r)` and `p(0) = 0`.
  have hp_eq : ∀ r ∈ Icc (0 : ℝ) 1, p r = r ^ 2 * a₁' r - r * a₁ r := fun r hr ↦ by
    have hrm : r ∈ Ioo (-ε) (1 + ε) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hc1 : IntervalIntegrable (fun θ ↦ r ^ 2 * (wr r θ * Real.cos θ)) volume 0 (2 * Real.pi) :=
      (continuous_const.mul ((hwr_cont.comp_continuous (continuous_const.prodMk continuous_id)
        (fun θ ↦ ⟨hrm, trivial⟩)).mul Real.continuous_cos)).intervalIntegrable 0 (2 * Real.pi)
    have hc2 : IntervalIntegrable (fun θ ↦ r * (w (Φ r θ) * Real.cos θ)) volume 0 (2 * Real.pi) :=
      (continuous_const.mul ((hwΦ_cont.comp_continuous (continuous_const.prodMk continuous_id)
        (fun θ ↦ ⟨hrm, trivial⟩)).mul Real.continuous_cos)).intervalIntegrable 0 (2 * Real.pi)
    have hfun : (fun θ ↦ (r ^ 2 * wr r θ - r * w (Φ r θ)) * Real.cos θ) =
        fun θ ↦ r ^ 2 * (wr r θ * Real.cos θ) - r * (w (Φ r θ) * Real.cos θ) := by
      funext θ; ring
    simp only [p, a₁', a₁, hfun]
    rw [intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    ring
  have hp_zero : p 0 = 0 := by simp [p]
  -- Derivative of `p`: `p'(r) = r ^ 2 * f₁(r)` on `[0, 1]`.
  have hp_deriv : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt p (r ^ 2 * f₁ r) r := fun r hr ↦ by
    have hrm : r ∈ Ioo (-ε) (1 + ε) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hδ : 0 < ε / 2 := half_pos hε
    have hsub : Ioo (r - ε / 2) (r + ε / 2) ⊆ Ioo (-ε) (1 + ε) :=
      fun s hs ↦ ⟨by linarith [hr.1, hs.1], by linarith [hr.2, hs.2]⟩
    have hsubC : Icc (r - ε / 2 / 2) (r + ε / 2 / 2) ⊆ Ioo (-ε) (1 + ε) :=
      fun s hs ↦ ⟨by linarith [hr.1, hs.1], by linarith [hr.2, hs.2]⟩
    have hint := hasDerivAt_intervalIntegral_of_continuous (a := 0) (b := 2 * Real.pi) hδ
      (F := fun s θ ↦ (s ^ 2 * wr s θ - s * w (Φ s θ)) * Real.cos θ)
      (F' := fun s θ ↦ (s ^ 2 * wrr s θ + s * wr s θ - w (Φ s θ)) * Real.cos θ)
      (fun s hs ↦ (((continuousOn_const.mul (hwr_cont.comp
        (continuousOn_const.prodMk continuousOn_id) (fun θ _ ↦ ⟨hsub hs, trivial⟩))).sub
        (continuousOn_const.mul (hwΦ_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun θ _ ↦ ⟨hsub hs, trivial⟩)))).mul Real.continuous_cos.continuousOn))
      (((((continuousOn_fst.pow 2).mul (hwrr_cont.mono (Set.prod_mono hsubC (subset_univ _)))).add
        (continuousOn_fst.mul (hwr_cont.mono (Set.prod_mono hsubC (subset_univ _))))).sub
        (hwΦ_cont.mono (Set.prod_mono hsubC (subset_univ _)))).mul
        (Real.continuous_cos.comp continuous_snd).continuousOn)
      (fun s hs θ _ ↦ by
        have hd1 := ((hasDerivAt_pow 2 s).mul (hwrr_deriv s (hsubC hs) θ))
        have hd2 := ((hasDerivAt_id' s).mul (hwr_deriv s (hsubC hs) θ))
        refine ((hd1.sub hd2).mul_const (Real.cos θ)).congr_deriv ?_
        ring)
    refine (hint.const_mul (1 / Real.pi)).congr_deriv ?_
    have hrew : ∀ θ : ℝ, (r ^ 2 * wrr r θ + r * wr r θ - w (Φ r θ)) * Real.cos θ =
        r ^ 2 * (complexLaplacian w (Φ r θ) * Real.cos θ) -
          (wθθ r θ + w (Φ r θ)) * Real.cos θ := fun θ ↦ by
      have hpl := hpolar_lap r hrm θ
      linear_combination Real.cos θ * hpl
    simp only [hrew, f₁]
    have hlap_c : Continuous (fun θ ↦ r ^ 2 * (complexLaplacian w (Φ r θ) * Real.cos θ)) := by
      have hlc : ContinuousOn (complexLaplacian w) (ball (0 : ℂ) (1 + ε)) :=
        fun z hz ↦ (continuousAt_complexLaplacian (hball_cd z hz)).continuousWithinAt
      exact continuous_const.mul ((hlc.comp_continuous (continuous_const.mul he_cont)
        (fun θ ↦ hΦ_mem r hrm θ)).mul Real.continuous_cos)
    have hibp_c : Continuous (fun θ ↦ (wθθ r θ + w (Φ r θ)) * Real.cos θ) := by
      have h1 : Continuous (fun θ ↦ fderiv ℝ (fderiv ℝ w) (Φ r θ)) :=
        hfd2_cont.comp_continuous (continuous_const.mul he_cont) (fun θ ↦ hΦ_mem r hrm θ)
      have h2 : Continuous (fun θ ↦ fderiv ℝ w (Φ r θ)) :=
        hfd_cont.comp_continuous (continuous_const.mul he_cont) (fun θ ↦ hΦ_mem r hrm θ)
      have hv1 : Continuous (fun θ ↦ (r : ℂ) * (I * e θ)) :=
        continuous_const.mul (continuous_const.mul he_cont)
      have hv2 : Continuous (fun θ ↦ (r : ℂ) * e θ) := continuous_const.mul he_cont
      have hw_c : Continuous (fun θ ↦ w (Φ r θ)) :=
        hwΦ_cont.comp_continuous (continuous_const.prodMk continuous_id) (fun θ ↦ ⟨hrm, trivial⟩)
      exact ((((h1.clm_apply hv1).clm_apply hv1).sub (h2.clm_apply hv2)).add hw_c).mul
        Real.continuous_cos
    rw [intervalIntegral.integral_sub (hlap_c.intervalIntegrable 0 (2 * Real.pi))
        (hibp_c.intervalIntegrable 0 (2 * Real.pi)),
      hibp r hrm, sub_zero, intervalIntegral.integral_const_mul]
    ring
  -- Uniform Fourier coefficient bound helper.
  have hcos_int_le : ∀ (q : ℝ → ℝ) (B : ℝ), 0 ≤ B → (∀ θ : ℝ, |q θ| ≤ B) →
      |(1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), q θ * Real.cos θ| ≤ 2 * B := by
    intro q B hB hq
    have hnorm : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), q θ * Real.cos θ‖ ≤ B * |2 * Real.pi - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        simpa using mul_le_mul (hq θ) (Real.abs_cos_le_one θ) (abs_nonneg _) hB
    rw [abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos (mul_pos two_pos Real.pi_pos)] at hnorm
    calc (1 / Real.pi) * |∫ θ in (0 : ℝ)..(2 * Real.pi), q θ * Real.cos θ|
        ≤ (1 / Real.pi) * (B * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hnorm (one_div_nonneg.mpr Real.pi_pos.le)
      _ = 2 * B := by field_simp [Real.pi_ne_zero]
  have ha₁_one_le : |a₁ 1| ≤ 2 * M :=
    hcos_int_le (fun θ ↦ w (Φ 1 θ)) M hM0 (fun θ ↦ hM _ (by simp [hΦ_norm]))
  have hf₁_le : ∀ r ∈ Icc (0 : ℝ) 1, |f₁ r| ≤ 2 * L := fun r hr ↦
    hcos_int_le (fun θ ↦ complexLaplacian w (Φ r θ)) L hL0 fun θ ↦
      hL _ (by rw [mem_closedBall_zero_iff, hΦ_norm, abs_of_nonneg hr.1]; exact hr.2)
  -- Monotonicity on `[0, 1]` yields `|p(r)| ≤ (2 / 3) * L * r ^ 3`.
  have hp_bound : ∀ r ∈ Icc (0 : ℝ) 1, |p r| ≤ (2 / 3) * L * r ^ 3 := fun r hr ↦ by
    have hsign : ∀ σ : ℝ, |σ| = 1 → σ * p r ≤ (2 / 3) * L * r ^ 3 := fun σ hσ ↦ by
      let g : ℝ → ℝ := fun s ↦ (2 / 3) * L * s ^ 3 - σ * p s
      have hg_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (s ^ 2 * (2 * L - σ * f₁ s)) s :=
        fun s hs ↦ by
          have h1 : HasDerivAt (fun t : ℝ ↦ (2 / 3) * L * t ^ 3) (2 * L * s ^ 2) s := by
            refine ((hasDerivAt_pow 3 s).const_mul ((2 / 3) * L)).congr_deriv ?_; ring
          refine (h1.sub ((hp_deriv s hs).const_mul σ)).congr_deriv ?_; ring
      have hg_mono : MonotoneOn g (Icc 0 1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
          (fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            have hsm : s ∈ Icc (0 : ℝ) 1 := interior_subset hs
            rw [(hg_deriv s hsm).deriv]
            have hle : σ * f₁ s ≤ 2 * L := by
              calc σ * f₁ s ≤ |σ * f₁ s| := le_abs_self _
                _ = |σ| * |f₁ s| := abs_mul σ (f₁ s)
                _ = |f₁ s| := by rw [hσ, one_mul]
                _ ≤ 2 * L := hf₁_le s hsm
            exact mul_nonneg (sq_nonneg s) (by linarith))
      have h0le := hg_mono (left_mem_Icc.mpr zero_le_one) hr hr.1
      simp only [g, hp_zero, zero_pow three_ne_zero, mul_zero, sub_zero] at h0le
      linarith
    exact abs_le.mpr ⟨by linarith [hsign (-1) (by norm_num)], by linarith [hsign 1 (by norm_num)]⟩
  -- For `z(r) = a₁(r) / r`, `|z'(r)| = |p(r) / r ^ 3| ≤ (2 / 3) * L` on `(0, 1]`.
  let z : ℝ → ℝ := fun r ↦ a₁ r / r
  have hz_deriv : ∀ r ∈ Ioc (0 : ℝ) 1, HasDerivAt z (p r / r ^ 3) r := fun r hr ↦ by
    have hr0 : r ≠ 0 := hr.1.ne'
    have hd := (ha₁_deriv r ⟨hr.1.le, hr.2⟩).div (hasDerivAt_id' r) hr0
    refine hd.congr_deriv ?_
    rw [hp_eq r ⟨hr.1.le, hr.2⟩]
    field_simp [hr0]
  have hz_diff_le : ∀ δ ∈ Ioo (0 : ℝ) 1, |z 1 - z δ| ≤ (2 / 3) * L := fun δ hδ ↦ by
    have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := z)
      (f' := fun r ↦ p r / r ^ 3) (s := Icc δ 1) (C := (2 / 3) * L)
      (fun r hr ↦ (hz_deriv r ⟨lt_of_lt_of_le hδ.1 hr.1, hr.2⟩).hasDerivWithinAt)
      (fun r hr ↦ by
        have hrpos : 0 < r := lt_of_lt_of_le hδ.1 hr.1
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hrpos 3)]
        exact (div_le_iff₀ (pow_pos hrpos 3)).mpr (hp_bound r ⟨hrpos.le, hr.2⟩))
      (convex_Icc δ 1) (left_mem_Icc.mpr hδ.2.le) (right_mem_Icc.mpr hδ.2.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hδ.2)] at hnorm
    calc |z 1 - z δ| ≤ (2 / 3) * L * (1 - δ) := hnorm
      _ ≤ (2 / 3) * L * 1 := mul_le_mul_of_nonneg_left (by linarith [hδ.1]) (by positivity)
      _ = (2 / 3) * L := mul_one _
  -- Pass to the limit `δ → 0⁺` using `z(δ) = a₁(δ) / δ → a₁'(0) = fderiv ℝ w 0 1`.
  have hz_lim : Tendsto z (𝓝[>] 0) (𝓝 (fderiv ℝ w 0 1)) := by
    have hslope := hasDerivAt_iff_tendsto_slope.mp (ha₁_deriv 0 (left_mem_Icc.mpr zero_le_one))
    rw [ha₁'_zero] at hslope
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 (fun x hx ↦ ne_of_gt hx)
    refine (hslope.mono_left hle).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp [slope_def_field, z, ha₁_zero]
  have hlim_le : |z 1 - fderiv ℝ w 0 1| ≤ (2 / 3) * L :=
    le_of_tendsto (tendsto_const_nhds.sub hz_lim).abs (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
      exact hz_diff_le δ hδ)
  have hz1_eq : z 1 = a₁ 1 := by simp [z]
  have htri : |fderiv ℝ w 0 1| ≤ |z 1| + |z 1 - fderiv ℝ w 0 1| := by
    calc |fderiv ℝ w 0 1| = |z 1 - (z 1 - fderiv ℝ w 0 1)| := by ring_nf
      _ ≤ |z 1| + |z 1 - fderiv ℝ w 0 1| := abs_sub _ _
  linarith [hz1_eq ▸ ha₁_one_le]

/-- Polar-Fourier interior `C¹` gradient estimate on a closed unit disk: if `w : ℂ → ℝ` is `C²`
on `closedBall z₀ 1` with `|w| ≤ M` and `|Δ w| ≤ L` there, then both real partial derivatives at
`z₀` satisfy `|∂_x w(z₀)| ≤ 2 M + (2 / 3) L` and `|∂_y w(z₀)| ≤ 2 M + (2 / 3) L`. -/
theorem interior_deriv_le_of_contDiff {w : ℂ → ℝ} {z₀ : ℂ} {M L : ℝ}
    (hw : ∀ z ∈ closedBall z₀ 1, ContDiffAt ℝ 2 w z)
    (hM : ∀ z ∈ closedBall z₀ 1, |w z| ≤ M)
    (hL : ∀ z ∈ closedBall z₀ 1, |complexLaplacian w z| ≤ L) :
    |fderiv ℝ w z₀ 1| ≤ 2 * M + (2 / 3) * L ∧ |fderiv ℝ w z₀ I| ≤ 2 * M + (2 / 3) * L := by
  -- Translate to `z₀ = 0` for direction `1`, and additionally rotate by `I` for direction `I`.
  have hshift : ∀ u : ℂ, ‖u‖ = 1 → |fderiv ℝ w z₀ u| ≤ 2 * M + (2 / 3) * L := fun u hu ↦ by
    let g : ℂ → ℝ := fun z ↦ w (z₀ + u * z)
    have hmap_mem : ∀ z ∈ closedBall (0 : ℂ) 1, z₀ + u * z ∈ closedBall z₀ 1 := fun z hz ↦ by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, hu, one_mul]
      simpa using hz
    have hg_cd : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 g z := fun z hz ↦
      (hw _ (hmap_mem z hz)).comp z
        (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))
    have hg_M : ∀ z ∈ closedBall (0 : ℂ) 1, |g z| ≤ M := fun z hz ↦ hM _ (hmap_mem z hz)
    have hg_L : ∀ z ∈ closedBall (0 : ℂ) 1, |complexLaplacian g z| ≤ L := fun z hz ↦ by
      have hf : ContDiffAt ℂ 2 (fun s : ℂ ↦ z₀ + u * s) z :=
        contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
      have hd : HasDerivAt (fun s : ℂ ↦ z₀ + u * s) u z := by
        simpa using ((hasDerivAt_id z).const_mul u).const_add z₀
      have hlap := complexLaplacian_comp_holomorphic (u := w) (f := fun s : ℂ ↦ z₀ + u * s)
        (hw _ (hmap_mem z hz)) hf
      rw [hlap, hd.deriv, hu, one_pow, one_mul]
      exact hL _ (hmap_mem z hz)
    have hfd : fderiv ℝ g 0 1 = fderiv ℝ w z₀ u := by
      have h1 : HasFDerivAt (fun s : ℂ ↦ z₀ + u * s) (ContinuousLinearMap.mul ℝ ℂ u) 0 := by
        have hmul : HasFDerivAt (fun s : ℂ ↦ u * s) (ContinuousLinearMap.mul ℝ ℂ u) 0 :=
          (ContinuousLinearMap.mul ℝ ℂ u).hasFDerivAt
        simpa using hmul.const_add z₀
      have hw0 : HasFDerivAt w (fderiv ℝ w (z₀ + u * 0)) (z₀ + u * 0) := by
        simpa using ((hw z₀ (mem_closedBall_self zero_le_one)).differentiableAt
          (by decide)).hasFDerivAt
      have h2 := hw0.comp (0 : ℂ) h1
      have h2' : fderiv ℝ g 0 = (fderiv ℝ w (z₀ + u * 0)).comp (ContinuousLinearMap.mul ℝ ℂ u) :=
        h2.fderiv
      rw [h2']
      simp
    rw [← hfd]
    exact interior_deriv_zero_one_le hg_cd hg_M hg_L
  exact ⟨hshift 1 norm_one, hshift I Complex.norm_I⟩

end SphericalConeGeometry
