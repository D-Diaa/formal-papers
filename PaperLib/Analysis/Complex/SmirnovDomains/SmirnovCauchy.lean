/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.SmirnovDomains.Class

import PaperLib.Analysis.Complex.SmirnovDomains.ConformalArcLength
import PaperLib.Analysis.Complex.SmirnovDomains.ConformalBoundaryAC
import PaperLib.Analysis.Complex.SmirnovDomains.ConformalStolz
import PaperLib.Analysis.Complex.SmirnovDomains.ConformalStolzInverse
import PaperLib.Analysis.Complex.SmirnovDomains.HardyOneBoundary
import PaperLib.Analysis.Complex.SmirnovDomains.HardyOneStolz

/-!
# Smirnov–Privalov Boundary Values and Cauchy Integral Formulas on $E^1(\Omega)$

This module proves (under standard Lean axioms) the Smirnov–Privalov boundary trace theorem and
Cauchy integral representations for functions in the Smirnov class $E^1(\Omega)$ defined via a
Carathéodory–Riemann conformal Jordan parametrization $\varphi : \overline{\mathbb{D}} \to
\overline{\Omega}$:

1. **Pullback to $H^1(\mathbb{D})$**: for $f$ holomorphic on $\Omega$ with uniformly bounded
   level-curve integrals $\int_0^{2\pi} \|(\varphi(re^{it}))'\|\,\|f(\varphi(re^{it}))\|\,dt \le C$,
   the holomorphic pullback $F(z) = \varphi'(z) f(\varphi(z))$ belongs to $H^1(\mathbb{D})$.
2. **A.e. nontangential limits**:
   `PaperLib.SmirnovDomains.ae_hasNontangentialLimitAt_of_isConformalJordanParametrization_hardyOne`
   transfers
   Fatou's Stolz convergence for $F$ and $\varphi'$ across $\varphi$ via backward conformal
   Stolz-cone transfer (`PaperLib.SmirnovDomains.hasNontangentialLimitAt_of_tendsto_diskStolzAngle`)
   and Luzin
   Property (N) (`PaperLib.SmirnovDomains.ae_arcLengthMeasure_iff_ae_circle`).
3. **Boundary integrability and Cauchy formulas**:
   `PaperLib.SmirnovDomains.memSmirnovClass_boundary_and_cauchy_of_param` identifies the boundary
   trace a.e. via
   forward conformal Stolz-cone transfer
   (`PaperLib.SmirnovDomains.tendsto_diskStolzAngle_comp_of_hasNontangentialLimitAt`), deduces
   arc-length
   integrability of $f$, and passes to the limit $r \to 1^-$ in the level-curve integrals to obtain
   the interior Cauchy integral formula, exterior Cauchy vanishing, and vanishing polynomial
   moments.

## Main results

* `PaperLib.SmirnovDomains.ae_hasNontangentialLimitAt_of_isConformalJordanParametrization_hardyOne`
* `PaperLib.SmirnovDomains.memSmirnovClass_boundary_and_cauchy_of_param`

## References

* V. I. Smirnov, "Sur les formules de Cauchy et de Green et quelques problèmes qui s'y
  rattachent", *Izv. Akad. Nauk SSSR* **1932** (1932), 337–372.
* P. L. Duren, *Theory of $H^p$ Spaces*, Academic Press (1970), Theorem 10.4.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace PaperLib.SmirnovDomains

open _root_.Complex

private lemma pullback_differentiableOn_unitDisc
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {f φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ)
    (hf_diff : DifferentiableOn ℂ f Ω) :
    DifferentiableOn ℂ (fun z ↦ deriv φ z * f (φ z)) unitDisc := by
  have hmaps : MapsTo φ unitDisc Ω := fun z hz ↦ hφ.image_eq ▸ ⟨z, hz, rfl⟩
  exact (hφ.differentiableOn.deriv isOpen_unitDisc).mul (hf_diff.comp hφ.differentiableOn hmaps)

private lemma pullback_hardyOne_bound
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {f φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ)
    (hf_diff : DifferentiableOn ℂ f Ω)
    (hbd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖deriv (conformalLevelCurve φ r) t‖ * ‖f (conformalLevelCurve φ r t)‖ ≤ C) :
    ∃ C' : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖(fun z ↦ deriv φ z * f (φ z)) (scaledCircleCurve r θ)‖ ≤ C' := by
  let F : ℂ → ℂ := fun z ↦ deriv φ z * f (φ z)
  have hF_diff : DifferentiableOn ℂ F unitDisc := pullback_differentiableOn_unitDisc hφ hf_diff
  have hsub : closedBall (0 : ℂ) (1 / 2) ⊆ unitDisc := fun z hz ↦ by
    rw [mem_unitDisc_iff]
    exact (mem_closedBall_zero_iff.mp hz).trans_lt (by norm_num)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    (hF_diff.continuousOn.mono hsub)
  obtain ⟨C, hC⟩ := hbd
  refine ⟨max (2 * C) (2 * Real.pi * M₀), fun r hr ↦ ?_⟩
  by_cases h12 : 1 / 2 ≤ r
  · have hcongr : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        ‖deriv (conformalLevelCurve φ r) θ‖ * ‖f (conformalLevelCurve φ r θ)‖ =
          r * ‖F (scaledCircleCurve r θ)‖ := fun θ _ ↦ by
      have hd := (hasDerivAt_conformalLevelCurve hφ.differentiableOn hr.1.le hr.2 θ).deriv
      rw [hd, deriv_scaledCircleCurve, norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one,
        mul_one, conformalLevelCurve_apply]
      dsimp only [F]
      rw [norm_mul, mul_assoc]
    have hr_le := hC r hr
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul] at hr_le
    have hI_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ :=
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ norm_nonneg _
    have hle : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ 2 * C := by
      nlinarith
    exact hle.trans (le_max_left _ _)
  · push Not at h12
    have hF_cont : Continuous (fun θ : ℝ ↦ ‖F (scaledCircleCurve r θ)‖) :=
      (hF_diff.continuousOn.comp_continuous
        (scaledCircleCurve_eq_circleMap r ▸ continuous_circleMap 0 r)
        fun θ ↦ scaledCircleCurve_mem_unitDisc hr.1.le hr.2 θ).norm
    have hmono := intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (hF_cont.intervalIntegrable _ _) (intervalIntegrable_const (μ := volume)) fun θ _ ↦ by
        refine hM₀ _ ?_
        rw [mem_closedBall_zero_iff, norm_scaledCircleCurve hr.1.le]
        exact h12.le
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    exact hmono.trans (le_max_right _ _)

private lemma ae_good_angle_data
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {f φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ)
    (hf_diff : DifferentiableOn ℂ f Ω)
    (hbd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖deriv (conformalLevelCurve φ r) t‖ * ‖f (conformalLevelCurve φ r t)‖ ≤ C) :
    let F : ℂ → ℂ := fun z ↦ deriv φ z * f (φ z)
    ∀ᵐ θ₀ ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))),
      unitDiscRadialLimit (deriv φ) θ₀ ≠ 0 ∧
      (∀ α ∈ Ioo (0 : ℝ) (Real.pi / 2), ∀ ρ > 0,
        Tendsto (deriv φ)
          (𝓝[diskStolzAngle α ρ (unitCircleCurve θ₀)] (unitCircleCurve θ₀))
          (𝓝 (unitDiscRadialLimit (deriv φ) θ₀))) ∧
      (∀ α ∈ Ioo (0 : ℝ) (Real.pi / 2), ∀ ρ > 0,
        Tendsto (f ∘ φ)
          (𝓝[diskStolzAngle α ρ (unitCircleCurve θ₀)] (unitCircleCurve θ₀))
          (𝓝 (unitDiscRadialLimit F θ₀ / unitDiscRadialLimit (deriv φ) θ₀))) ∧
      HasNontangentialLimitAt Ω f (φ (unitCircleCurve θ₀))
        (unitDiscRadialLimit F θ₀ / unitDiscRadialLimit (deriv φ) θ₀) := by
  intro F
  have hF_diff : DifferentiableOn ℂ F unitDisc := pullback_differentiableOn_unitDisc hφ hf_diff
  have hF_bd : ∃ C' : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ C' :=
    pullback_hardyOne_bound hφ hf_diff hbd
  have hφ'_diff : DifferentiableOn ℂ (deriv φ) unitDisc :=
    hφ.differentiableOn.deriv isOpen_unitDisc
  have hφ'_bd : ∃ C' : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv φ (scaledCircleCurve r θ)‖ ≤ C' :=
    ⟨2 * pathLength γ a b, fun _ hr ↦ integral_norm_deriv_scaledCircleCurve_le hφ hr⟩
  have h1 := ae_restrict_of_ae (s := Icc (0 : ℝ) (2 * Real.pi)) (ae_hasDerivAt_conformalBoundary hφ)
  have h2 := ae_restrict_of_ae (s := Icc (0 : ℝ) (2 * Real.pi))
    (ae_unitDiscRadialLimit_deriv_ne_zero hφ)
  have h3 := ae_tendsto_unitDiscRadialLimit_of_hardyOne_Icc hφ'_diff hφ'_bd
  have h4 := ae_hasAngularLimitAt_unitDiscRadialLimit_of_hardyOne hφ'_diff hφ'_bd
  have h5 := ae_hasAngularLimitAt_unitDiscRadialLimit_of_hardyOne hF_diff hF_bd
  filter_upwards [h1, h2, h3, h4, h5] with θ₀ hψ hne hrad hφ'_ang hF_ang
  have hφ_rad := tendsto_radial_diffQuot_of_tendsto_deriv hφ.differentiableOn
    hφ.continuousOn_closedBall hrad
  have hf_ang : ∀ α ∈ Ioo (0 : ℝ) (Real.pi / 2), ∀ ρ > 0,
      Tendsto (f ∘ φ)
        (𝓝[diskStolzAngle α ρ (unitCircleCurve θ₀)] (unitCircleCurve θ₀))
        (𝓝 (unitDiscRadialLimit F θ₀ / unitDiscRadialLimit (deriv φ) θ₀)) := by
    intro α hα ρ hρ
    refine ((hF_ang α hα ρ hρ).div (hφ'_ang α hα ρ hρ) hne).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz_disc : z ∈ unitDisc := unitDisc_eq_ball.symm ▸ (mem_diskStolzAngle_iff.mp hz).1
    have hdz_ne : deriv φ z ≠ 0 := hφ.deriv_ne_zero hz_disc
    simp only [Pi.div_apply, F, Function.comp_apply]
    rw [mul_div_cancel_left₀ _ hdz_ne]
  exact ⟨hne, hφ'_ang, hf_ang,
    hasNontangentialLimitAt_of_tendsto_diskStolzAngle hφ hne hψ hφ_rad hf_ang⟩

/-- **Existence of a.e. nontangential boundary limits for $E^1(\Omega)$ functions**: if $\varphi$
is a Carathéodory–Riemann conformal Jordan parametrization of $\Omega$ and $f$ is holomorphic on
$\Omega$ with uniformly bounded level-curve $L^1$ integrals, then $f$ has a finite nontangential
limit at arc-length almost every boundary point. -/
theorem ae_hasNontangentialLimitAt_of_isConformalJordanParametrization_hardyOne
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {f φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ)
    (hf_diff : DifferentiableOn ℂ f Ω)
    (hbd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖deriv (conformalLevelCurve φ r) t‖ * ‖f (conformalLevelCurve φ r t)‖ ≤ C) :
    ∀ᵐ ζ ∂(arcLengthMeasure γ a b), ∃ L : ℂ, HasNontangentialLimitAt Ω f ζ L := by
  rw [ae_arcLengthMeasure_iff_ae_circle hφ]
  filter_upwards [ae_good_angle_data hφ hf_diff hbd] with θ₀ hθ₀
  exact ⟨_, hθ₀.2.2.2⟩

private lemma nhdsWithin_diskStolzAngle_neBot (θ : ℝ) :
    (𝓝[diskStolzAngle (Real.pi / 4) (1 / 2) (unitCircleCurve θ)] (unitCircleCurve θ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have htend : Tendsto (fun r : ℝ ↦ (r : ℂ) * unitCircleCurve θ)
      (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 (unitCircleCurve θ)) := by
    simpa only [Complex.ofReal_one, one_mul] using
      (((Complex.continuous_ofReal.tendsto 1).mul tendsto_const_nhds).mono_left nhdsWithin_le_nhds)
  refine mem_closure_of_tendsto htend
    (Filter.Eventually.mono (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)) fun r hr ↦ ?_)
  refine radialSegment_subset_diskStolzAngle_of_pos (by positivity) (norm_unitCircleCurve θ) ?_
  exact ⟨r, ⟨by norm_num [hr.1], hr.2⟩, rfl⟩

private lemma weighted_levelCurve_pointwise_le
    {F G : ℂ → ℂ} {M_G δ_G r : ℝ}
    (hM_G_bd : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ‖G (scaledCircleCurve r θ)‖ ≤ M_G)
    (hk_diff : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ‖(r : ℂ) * G (scaledCircleCurve r θ) - G (unitCircleCurve θ)‖ ≤ δ_G)
    (hr0 : 0 < r) (hr1 : r < 1) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)) :
    ‖(Complex.I * unitCircleCurve θ * ((r : ℂ) * G (scaledCircleCurve r θ))) *
          F (scaledCircleCurve r θ) -
        (Complex.I * unitCircleCurve θ * G (unitCircleCurve θ)) *
          unitDiscRadialLimit F θ‖ ≤
      M_G * ‖F (scaledCircleCurve r θ) - unitDiscRadialLimit F θ‖ +
        δ_G * ‖unitDiscRadialLimit F θ‖ := by
  have hid :
      (Complex.I * unitCircleCurve θ * ((r : ℂ) * G (scaledCircleCurve r θ))) *
          F (scaledCircleCurve r θ) -
        (Complex.I * unitCircleCurve θ * G (unitCircleCurve θ)) *
          unitDiscRadialLimit F θ =
      (Complex.I * unitCircleCurve θ) *
        (((r : ℂ) * G (scaledCircleCurve r θ)) *
            (F (scaledCircleCurve r θ) - unitDiscRadialLimit F θ) +
          ((r : ℂ) * G (scaledCircleCurve r θ) - G (unitCircleCurve θ)) *
            unitDiscRadialLimit F θ) := by ring
  rw [hid, norm_mul, norm_mul, Complex.norm_I, norm_unitCircleCurve, one_mul, one_mul]
  have hkr_bd : ‖(r : ℂ) * G (scaledCircleCurve r θ)‖ ≤ M_G := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr1.le).trans (hM_G_bd θ hθ)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul ((r : ℂ) * G (scaledCircleCurve r θ)),
    norm_mul ((r : ℂ) * G (scaledCircleCurve r θ) - G (unitCircleCurve θ))]
  exact add_le_add (mul_le_mul_of_nonneg_right hkr_bd (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (hk_diff θ hθ) (norm_nonneg _))

private lemma tendsto_levelCurve_weighted_integral
    {F G : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F unitDisc)
    (hF_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ C)
    {r₁ : ℝ} (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ < 1)
    (hG : ContinuousOn G (closedBall (0 : ℂ) 1 \ ball (0 : ℂ) r₁)) :
    Tendsto
      (fun r : ℝ ↦
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Complex.I * unitCircleCurve θ * ((r : ℂ) * G (scaledCircleCurve r θ))) *
            F (scaledCircleCurve r θ))
      (nhdsWithin 1 (Iio 1))
      (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Complex.I * unitCircleCurve θ * G (unitCircleCurve θ)) * unitDiscRadialLimit F θ)) := by
  let S : Set ℂ := closedBall (0 : ℂ) 1 \ ball (0 : ℂ) r₁
  have hS_cpt : IsCompact S := (isCompact_closedBall (0 : ℂ) 1).diff isOpen_ball
  obtain ⟨M₀, hM₀⟩ := hS_cpt.exists_bound_of_continuousOn hG
  set M_G : ℝ := max M₀ 0
  have hM_G_bd : ∀ z ∈ S, ‖G z‖ ≤ M_G := fun z hz ↦ (hM₀ z hz).trans (le_max_left _ _)
  let K : Set (ℝ × ℝ) := Icc r₁ 1 ×ˢ Icc 0 (2 * Real.pi)
  have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let Ψ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * G (scaledCircleCurve p.1 p.2)
  have hsc_cont : Continuous (fun p : ℝ × ℝ ↦ scaledCircleCurve p.1 p.2) := by
    simp_rw [scaledCircleCurve_apply]
    exact (Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have hmaps_S : MapsTo (fun p : ℝ × ℝ ↦ scaledCircleCurve p.1 p.2) K S := by
    intro p hp
    have hp0 : 0 ≤ p.1 := hr₁0.trans hp.1.1
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_scaledCircleCurve hp0]; exact hp.1.2
    · rw [mem_ball_zero_iff, norm_scaledCircleCurve hp0, not_lt]; exact hp.1.1
  have hΨ_cont : ContinuousOn Ψ K :=
    (Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
      (hG.comp hsc_cont.continuousOn hmaps_S)
  have hΨ_uc : UniformContinuousOn Ψ K := hK_cpt.uniformContinuousOn_of_continuous hΨ_cont
  have hF_L1 := tendsto_integral_norm_sub_unitDiscRadialLimit_of_hardyOne hF_diff hF_bd
  have hF_lim_int := intervalIntegrable_unitDiscRadialLimit_of_hardyOne hF_diff hF_bd
  set I_F : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖unitDiscRadialLimit F θ‖
  have hM_G_nn : 0 ≤ M_G := le_max_right _ _
  have hI_F_nn : 0 ≤ I_F :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ norm_nonneg _
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hF_L1
    (ε / (2 * (M_G + 1))) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp hΨ_uc
    (ε / (2 * (I_F + 1))) (by positivity)
  refine ⟨min (min δ₁ δ₂) (1 - r₁),
    lt_min (lt_min hδ₁_pos hδ₂_pos) (sub_pos.mpr hr₁1), fun r hr hdist ↦ ?_⟩
  have hr1 : r < 1 := hr
  have hr_r₁ : r₁ < r := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr1), neg_sub] at hdist
    linarith [hdist.trans_le (min_le_right _ _)]
  have hr0 : 0 < r := hr₁0.trans_lt hr_r₁
  have hdist1 : dist r 1 < δ₁ := hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hdist2 : dist r 1 < δ₂ := hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hF_r_cont : Continuous (fun θ : ℝ ↦ F (scaledCircleCurve r θ)) :=
    hF_diff.continuousOn.comp_continuous
      (scaledCircleCurve_eq_circleMap r ▸ continuous_circleMap 0 r)
      fun θ ↦ scaledCircleCurve_mem_unitDisc hr0.le hr1 θ
  have hG_r_cont : ContinuousOn (fun θ : ℝ ↦ G (scaledCircleCurve r θ)) (Icc 0 (2 * Real.pi)) :=
    hG.comp (scaledCircleCurve_eq_circleMap r ▸ continuous_circleMap 0 r).continuousOn
      fun θ hθ ↦ hmaps_S (show (r, θ) ∈ K from ⟨⟨hr_r₁.le, hr1.le⟩, hθ⟩)
  have hrot_cont : Continuous (fun θ : ℝ ↦ Complex.I * unitCircleCurve θ) := by
    simp_rw [unitCircleCurve_apply]; fun_prop
  have hl_int : IntervalIntegrable
      (fun θ ↦ (Complex.I * unitCircleCurve θ * ((r : ℂ) * G (scaledCircleCurve r θ))) *
        F (scaledCircleCurve r θ)) volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le Real.two_pi_pos.le]
    exact ((hrot_cont.continuousOn.mul (continuousOn_const.mul hG_r_cont)).mul
      hF_r_cont.continuousOn).integrableOn_Icc
  have hG_1_cont : ContinuousOn (fun θ : ℝ ↦ G (unitCircleCurve θ)) (uIcc 0 (2 * Real.pi)) := by
    rw [uIcc_of_le Real.two_pi_pos.le]
    exact hG.comp (LipschitzWith.continuous lipschitzWith_unitCircleCurve).continuousOn
      fun θ hθ ↦ by
        rw [← scaledCircleCurve_one]
        exact hmaps_S (show (1, θ) ∈ K from ⟨⟨hr₁1.le, le_rfl⟩, hθ⟩)
  have hr_int : IntervalIntegrable
      (fun θ ↦ (Complex.I * unitCircleCurve θ * G (unitCircleCurve θ)) *
        unitDiscRadialLimit F θ) volume 0 (2 * Real.pi) :=
    hF_lim_int.continuousOn_mul (hrot_cont.continuousOn.mul hG_1_cont)
  have hsub_nrm_int : IntervalIntegrable
      (fun θ ↦ M_G * ‖F (scaledCircleCurve r θ) - unitDiscRadialLimit F θ‖)
      volume 0 (2 * Real.pi) :=
    (((hF_r_cont.intervalIntegrable _ _).sub hF_lim_int).norm).const_mul M_G
  have hI_F_int : IntervalIntegrable
      (fun θ ↦ (ε / (2 * (I_F + 1))) * ‖unitDiscRadialLimit F θ‖)
      volume 0 (2 * Real.pi) :=
    hF_lim_int.norm.const_mul _
  have hM_G_r : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ‖G (scaledCircleCurve r θ)‖ ≤ M_G :=
    fun θ hθ ↦ hM_G_bd _ (hmaps_S (show (r, θ) ∈ K from ⟨⟨hr_r₁.le, hr1.le⟩, hθ⟩))
  have hk_diff : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ‖(r : ℂ) * G (scaledCircleCurve r θ) - G (unitCircleCurve θ)‖ ≤ ε / (2 * (I_F + 1)) := by
    intro θ hθ
    have hdpq : dist (r, θ) (1, θ) < δ₂ := by
      rw [Prod.dist_eq, dist_self]
      exact max_lt hdist2 hδ₂_pos
    have hd := hδ₂ (r, θ) ⟨⟨hr_r₁.le, hr1.le⟩, hθ⟩ (1, θ) ⟨⟨hr₁1.le, le_rfl⟩, hθ⟩ hdpq
    have hd_eq : dist (Ψ (r, θ)) (Ψ (1, θ)) =
        ‖(r : ℂ) * G (scaledCircleCurve r θ) - G (unitCircleCurve θ)‖ := by
      dsimp only [Ψ]
      rw [scaledCircleCurve_one, Complex.ofReal_one, one_mul, dist_eq_norm]
    exact hd_eq ▸ hd.le
  have hpt_le : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ‖(Complex.I * unitCircleCurve θ * ((r : ℂ) * G (scaledCircleCurve r θ))) *
          F (scaledCircleCurve r θ) -
        (Complex.I * unitCircleCurve θ * G (unitCircleCurve θ)) *
          unitDiscRadialLimit F θ‖ ≤
      M_G * ‖F (scaledCircleCurve r θ) - unitDiscRadialLimit F θ‖ +
        (ε / (2 * (I_F + 1))) * ‖unitDiscRadialLimit F θ‖ :=
    fun θ hθ ↦ weighted_levelCurve_pointwise_le hM_G_r hk_diff hr0 hr1 hθ
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hl_int hr_int]
  have hnorm_le :
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((Complex.I * unitCircleCurve θ * ((r : ℂ) * G (scaledCircleCurve r θ))) *
              F (scaledCircleCurve r θ) -
            (Complex.I * unitCircleCurve θ * G (unitCircleCurve θ)) *
              unitDiscRadialLimit F θ)‖ ≤
        (M_G * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖F (scaledCircleCurve r θ) - unitDiscRadialLimit F θ‖) +
          (ε / (2 * (I_F + 1))) * I_F := by
    refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans ?_
    refine (intervalIntegral.integral_mono_on Real.two_pi_pos.le (hl_int.sub hr_int).norm
      (hsub_nrm_int.add hI_F_int) hpt_le).trans_eq ?_
    rw [intervalIntegral.integral_add hsub_nrm_int hI_F_int,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hterm1 :
      M_G * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖F (scaledCircleCurve r θ) - unitDiscRadialLimit F θ‖ < ε / 2 := by
    have hd := hδ₁ hr1 hdist1
    have hL_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖F (scaledCircleCurve r θ) - unitDiscRadialLimit F θ‖ :=
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ norm_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hL_nn] at hd
    calc M_G * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖F (scaledCircleCurve r θ) - unitDiscRadialLimit F θ‖
        ≤ (M_G + 1) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖F (scaledCircleCurve r θ) - unitDiscRadialLimit F θ‖ := by nlinarith
      _ < (M_G + 1) * (ε / (2 * (M_G + 1))) := mul_lt_mul_of_pos_left hd (by positivity)
      _ = ε / 2 := by field_simp [(by positivity : M_G + 1 ≠ 0)]
  have hterm2 : (ε / (2 * (I_F + 1))) * I_F < ε / 2 := by
    calc (ε / (2 * (I_F + 1))) * I_F
        < (ε / (2 * (I_F + 1))) * (I_F + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = ε / 2 := by field_simp [(by positivity : I_F + 1 ≠ 0)]
  exact hnorm_le.trans_lt ((add_lt_add hterm1 hterm2).trans_eq (add_halves ε))

private lemma contourIntegral_eq_of_levelCurve_eq
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {f φ H : ℂ → ℂ} {c : ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ)
    (hf_diff : DifferentiableOn ℂ f Ω)
    (hbd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖deriv (conformalLevelCurve φ r) t‖ * ‖f (conformalLevelCurve φ r t)‖ ≤ C)
    (h_ae : ∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))),
      unitDiscRadialLimit (deriv φ) θ * f (φ (unitCircleCurve θ)) =
        unitDiscRadialLimit (fun z ↦ deriv φ z * f (φ z)) θ)
    {r₁ : ℝ} (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ < 1)
    (hH_cont : ContinuousOn (fun z ↦ H (φ z)) (closedBall (0 : ℂ) 1 \ ball (0 : ℂ) r₁))
    (h_const : ∀ r ∈ Ioo r₁ 1,
      contourIntegral (conformalLevelCurve φ r) 0 (2 * Real.pi) (fun z ↦ f z * H z) = c) :
    contourIntegral γ a b (fun z ↦ f z * H z) = c := by
  let F : ℂ → ℂ := fun z ↦ deriv φ z * f (φ z)
  have hF_diff : DifferentiableOn ℂ F unitDisc := pullback_differentiableOn_unitDisc hφ hf_diff
  have hF_bd : ∃ C' : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ C' :=
    pullback_hardyOne_bound hφ hf_diff hbd
  have h_tend := tendsto_levelCurve_weighted_integral hF_diff hF_bd hr₁0 hr₁1 hH_cont
  have h_ev : ∀ᶠ (r : ℝ) in nhdsWithin (1 : ℝ) (Iio (1 : ℝ)),
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Complex.I * unitCircleCurve θ * ((r : ℂ) * H (φ (scaledCircleCurve r θ)))) *
          F (scaledCircleCurve r θ) = c := by
    filter_upwards [Ioo_mem_nhdsLT hr₁1] with r hr
    have hr0 : 0 < r := hr₁0.trans_lt hr.1
    rw [← h_const r hr, contourIntegral_conformalLevelCurve_eq_circleIntegral hφ.differentiableOn
      hr0.le hr.2 (fun z ↦ f z * H z)]
    simp only [circleIntegral]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [← scaledCircleCurve_eq_circleMap, deriv_scaledCircleCurve, smul_eq_mul, smul_eq_mul,
      ← unitCircleCurve_apply]
    dsimp only [F]
    ring
  have h_eq_c :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Complex.I * unitCircleCurve θ * H (φ (unitCircleCurve θ))) * unitDiscRadialLimit F θ = c :=
    tendsto_nhds_unique h_tend (tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm))
  rw [(contourIntegrable_iff_and_contourIntegral_eq_conformalBoundary hφ
    (fun z ↦ f z * H z)).2, ← h_eq_c]
  refine intervalIntegral.integral_congr_ae ?_
  rw [ae_restrict_iff' measurableSet_Icc] at h_ae
  filter_upwards [h_ae] with θ hθ hθ_mem
  rw [uIoc_of_le Real.two_pi_pos.le] at hθ_mem
  have hθ_eq := hθ (Ioc_subset_Icc_self hθ_mem)
  simp only [smul_eq_mul]
  calc
    Complex.I * unitCircleCurve θ * unitDiscRadialLimit (deriv φ) θ *
        (f (φ (unitCircleCurve θ)) * H (φ (unitCircleCurve θ)))
      = Complex.I * unitCircleCurve θ * H (φ (unitCircleCurve θ)) *
          (unitDiscRadialLimit (deriv φ) θ * f (φ (unitCircleCurve θ))) := by ring
    _ = Complex.I * unitCircleCurve θ * H (φ (unitCircleCurve θ)) *
          unitDiscRadialLimit F θ := by rw [hθ_eq]

private lemma ae_conformalBoundary_trace_eq
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {f φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ)
    (hf_diff : DifferentiableOn ℂ f Ω)
    (hbd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖deriv (conformalLevelCurve φ r) t‖ * ‖f (conformalLevelCurve φ r t)‖ ≤ C)
    (hnt : HasBoundaryTrace Ω γ a b f) :
    ∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))),
      unitDiscRadialLimit (deriv φ) θ * f (φ (unitCircleCurve θ)) =
        unitDiscRadialLimit (fun z ↦ deriv φ z * f (φ z)) θ := by
  have hnt_circle : ∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))),
      HasNontangentialLimitAt Ω f (φ (unitCircleCurve θ)) (f (φ (unitCircleCurve θ))) :=
    (ae_arcLengthMeasure_iff_ae_circle hφ
      (fun ζ ↦ HasNontangentialLimitAt Ω f ζ (f ζ))).mp hnt
  filter_upwards [ae_good_angle_data hφ hf_diff hbd, hnt_circle] with θ ⟨hne, hφ'_ang, hf_ang, _⟩
    hnt_θ
  have h_f_ang := tendsto_diskStolzAngle_comp_of_hasNontangentialLimitAt hφ hne hφ'_ang hnt_θ
    (Real.pi / 4) ⟨by positivity, by linarith [Real.pi_pos]⟩ (1 / 2) (by norm_num)
  have h_F_ang := hf_ang (Real.pi / 4) ⟨by positivity, by linarith [Real.pi_pos]⟩ (1 / 2)
    (by norm_num)
  have h_ne := nhdsWithin_diskStolzAngle_neBot θ
  have h_eq := tendsto_nhds_unique h_f_ang h_F_ang
  rw [h_eq, mul_div_cancel₀ _ hne]

private lemma integrable_arcLengthMeasure_of_param_hardyOne
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {f φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ)
    (hf_diff : DifferentiableOn ℂ f Ω)
    (hbd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖deriv (conformalLevelCurve φ r) t‖ * ‖f (conformalLevelCurve φ r t)‖ ≤ C)
    (h_ae_trace : ∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))),
      unitDiscRadialLimit (deriv φ) θ * f (φ (unitCircleCurve θ)) =
        unitDiscRadialLimit (fun z ↦ deriv φ z * f (φ z)) θ) :
    Integrable f (arcLengthMeasure γ a b) := by
  let F : ℂ → ℂ := fun z ↦ deriv φ z * f (φ z)
  have hF_diff : DifferentiableOn ℂ F unitDisc := pullback_differentiableOn_unitDisc hφ hf_diff
  have hF_bd : ∃ C' : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ C' :=
    pullback_hardyOne_bound hφ hf_diff hbd
  rw [integrable_arcLengthMeasure_iff_circle hφ f]
  let μ₀ : Measure ℝ := volume.restrict (Icc (0 : ℝ) (2 * Real.pi))
  have hφ'_diff : DifferentiableOn ℂ (deriv φ) unitDisc :=
    hφ.differentiableOn.deriv isOpen_unitDisc
  have hφ'_bd : ∃ C' : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv φ (scaledCircleCurve r θ)‖ ≤ C' :=
    ⟨2 * pathLength γ a b, fun _ hr ↦ integral_norm_deriv_scaledCircleCurve_le hφ hr⟩
  have hφ'_aem : AEStronglyMeasurable (unitDiscRadialLimit (deriv φ)) μ₀ := by
    dsimp only [μ₀]
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
      (intervalIntegrable_unitDiscRadialLimit_of_hardyOne hφ'_diff hφ'_bd)).aestronglyMeasurable
  have hF_aem : AEStronglyMeasurable (unitDiscRadialLimit F) μ₀ := by
    dsimp only [μ₀]
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
      (intervalIntegrable_unitDiscRadialLimit_of_hardyOne hF_diff hF_bd)).aestronglyMeasurable
  have hF_norm_int : Integrable (fun θ ↦ ‖unitDiscRadialLimit F θ‖) μ₀ := by
    dsimp only [μ₀]
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
      (intervalIntegrable_norm_unitDiscRadialLimit_of_hardyOne hF_diff hF_bd)
  have h_ratio_aem : AEStronglyMeasurable
      (fun θ ↦ (((‖unitDiscRadialLimit (deriv φ) θ‖ : ℝ) : ℂ) /
          unitDiscRadialLimit (deriv φ) θ) * unitDiscRadialLimit F θ) μ₀ :=
    (((Complex.continuous_ofReal.measurable.comp_aemeasurable
        hφ'_aem.norm.aemeasurable).div hφ'_aem.aemeasurable).mul
      hF_aem.aemeasurable).aestronglyMeasurable
  have h_eq_ratio :
      (fun θ ↦ ‖unitDiscRadialLimit (deriv φ) θ‖ • f (φ (unitCircleCurve θ))) =ᵐ[μ₀]
        fun θ ↦ (((‖unitDiscRadialLimit (deriv φ) θ‖ : ℝ) : ℂ) /
          unitDiscRadialLimit (deriv φ) θ) * unitDiscRadialLimit F θ := by
    filter_upwards [ae_restrict_of_ae (ae_unitDiscRadialLimit_deriv_ne_zero hφ),
      h_ae_trace] with θ hne htr
    rw [Complex.real_smul, ← htr, ← mul_assoc, div_mul_cancel₀ _ hne]
  refine hF_norm_int.mono' (h_ratio_aem.congr h_eq_ratio.symm) ?_
  filter_upwards [h_ae_trace] with θ htr
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), ← norm_mul, htr]

/-- **Smirnov–Privalov Boundary Trace and Cauchy Integral Theorem (Parametric Form)**: if $\varphi$
is a Carathéodory–Riemann conformal Jordan parametrization of $\Omega$ along $\gamma$ on $[a, b]$,
and $f$ is holomorphic on $\Omega$ with uniformly bounded level-curve $L^1$ integrals, then $f$
admits finite nontangential limits arc-length almost everywhere on $\partial\Omega$, and under
`PaperLib.SmirnovDomains.HasBoundaryTrace Ω γ a b f` satisfies arc-length integrability, interior
Cauchy integral
representation on $\Omega$, exterior Cauchy vanishing off $\overline{\Omega}$, and vanishing
polynomial moments. -/
theorem memSmirnovClass_boundary_and_cauchy_of_param
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {f φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ)
    (hf_diff : DifferentiableOn ℂ f Ω)
    (hbd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖deriv (conformalLevelCurve φ r) t‖ * ‖f (conformalLevelCurve φ r t)‖ ≤ C) :
    (∀ᵐ ζ ∂(arcLengthMeasure γ a b), ∃ L : ℂ, HasNontangentialLimitAt Ω f ζ L) ∧
    (HasBoundaryTrace Ω γ a b f →
      Integrable f (arcLengthMeasure γ a b) ∧
      (∀ w ∈ Ω, f w = (2 * Real.pi * Complex.I)⁻¹ *
        contourIntegral γ a b (fun z ↦ f z / (z - w))) ∧
      (∀ w ∉ closure Ω, contourIntegral γ a b (fun z ↦ f z / (z - w)) = 0) ∧
      (∀ n : ℕ, contourIntegral γ a b (fun z ↦ z ^ n * f z) = 0)) := by
  refine ⟨ae_hasNontangentialLimitAt_of_isConformalJordanParametrization_hardyOne hφ hf_diff hbd,
    fun hnt ↦ ?_⟩
  have h_ae_trace := ae_conformalBoundary_trace_eq hφ hf_diff hbd hnt
  refine ⟨integrable_arcLengthMeasure_of_param_hardyOne hφ hf_diff hbd h_ae_trace, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨z₀, hz₀, rfl⟩ := hφ.image_eq ▸ hw
    set r₁ : ℝ := (1 + ‖z₀‖) / 2
    have hz₀_lt : ‖z₀‖ < 1 := mem_unitDisc_iff.mp hz₀
    have hr₁_gt : ‖z₀‖ < r₁ := by dsimp [r₁]; linarith
    have hr₁_nn : 0 ≤ r₁ := (norm_nonneg z₀).trans hr₁_gt.le
    have hr₁_lt : r₁ < 1 := by dsimp [r₁]; linarith
    have hH_cont : ContinuousOn (fun z ↦ (φ z - φ z₀)⁻¹)
        (closedBall (0 : ℂ) 1 \ ball (0 : ℂ) r₁) := by
      refine (hφ.continuousOn_closedBall.mono sdiff_subset |>.sub continuousOn_const).inv₀ ?_
      intro z hz
      have hne : z ≠ z₀ := fun heq ↦ hz.2 (by simpa [heq, mem_ball_zero_iff] using hr₁_gt)
      exact sub_ne_zero.mpr (hφ.injOn_closedBall.ne hz.1
        (mem_closedBall_zero_iff.mpr hz₀_lt.le) hne)
    have h_eq := contourIntegral_eq_of_levelCurve_eq hφ hf_diff hbd h_ae_trace hr₁_nn hr₁_lt
      hH_cont fun r hr ↦ by
        have h_cau := cauchyIntegral_conformalLevelCurve_eq hφ.injOn hφ.differentiableOn
          (fun _ hz ↦ hφ.deriv_ne_zero hz) hφ.image_eq hf_diff hz₀ (hr₁_gt.trans hr.1) hr.2
        have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have heq_mul := congrArg (fun x ↦ (2 * Real.pi * Complex.I) * x) h_cau
        rw [← mul_assoc, mul_inv_cancel₀ h2piI, one_mul] at heq_mul
        simpa only [div_eq_mul_inv] using heq_mul
    have heq_div : (fun z ↦ f z / (z - φ z₀)) = fun z ↦ f z * (z - φ z₀)⁻¹ := by
      ext z; rw [div_eq_mul_inv]
    rw [heq_div, h_eq, ← mul_assoc,
      inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero] :
        (2 * Real.pi * Complex.I : ℂ) ≠ 0), one_mul]
  · intro w hw
    have hH_cont : ContinuousOn (fun z ↦ (φ z - w)⁻¹)
        (closedBall (0 : ℂ) 1 \ ball (0 : ℂ) 0) := by
      refine (hφ.continuousOn_closedBall.mono sdiff_subset |>.sub continuousOn_const).inv₀ ?_
      intro z hz heq
      have hz_cl : z ∈ closure unitDisc := closure_unitDisc.symm ▸ hz.1
      have hφz_cl : φ z ∈ closure Ω := by
        rw [← hφ.image_eq]
        exact (hφ.continuousOn_closedBall.mono (closure_unitDisc.symm ▸ Subset.rfl)).image_closure
          ⟨z, hz_cl, rfl⟩
      rw [sub_eq_zero.mp heq] at hφz_cl
      exact hw hφz_cl
    have heq_div : (fun z ↦ f z / (z - w)) = fun z ↦ f z * (z - w)⁻¹ := by
      ext z; rw [div_eq_mul_inv]
    rw [heq_div]
    exact contourIntegral_eq_of_levelCurve_eq hφ hf_diff hbd h_ae_trace le_rfl zero_lt_one hH_cont
      fun r hr ↦ by
        simpa only [div_eq_mul_inv] using cauchyIntegral_conformalLevelCurve_eq_zero
          hφ.differentiableOn hφ.image_eq hf_diff hw hr.1.le hr.2
  · intro n
    have hH_cont : ContinuousOn (fun z ↦ φ z ^ n)
        (closedBall (0 : ℂ) 1 \ ball (0 : ℂ) 0) :=
      (hφ.continuousOn_closedBall.mono sdiff_subset).pow n
    have h_eq := contourIntegral_eq_of_levelCurve_eq hφ hf_diff hbd h_ae_trace le_rfl zero_lt_one
      (H := fun z ↦ z ^ n) hH_cont fun r hr ↦ by
        rw [contourIntegral_conformalLevelCurve_eq_circleIntegral hφ.differentiableOn hr.1.le hr.2]
        have hG_diff : DifferentiableOn ℂ (fun ζ ↦ deriv φ ζ * (f (φ ζ) * φ ζ ^ n)) unitDisc :=
          (hφ.differentiableOn.deriv isOpen_unitDisc).mul
            ((hf_diff.comp hφ.differentiableOn fun z hz ↦ hφ.image_eq ▸ ⟨z, hz, rfl⟩).mul
              (fun z hz ↦ (hφ.differentiableOn z hz).pow n))
        have hsub : closure (ball (0 : ℂ) r) ⊆ unitDisc :=
          closure_ball_subset_closedBall.trans (unitDisc_eq_ball.symm ▸ closedBall_subset_ball hr.2)
        have hc := ((hG_diff.mono hsub).diffContOnCl).circleIntegral_eq_zero hr.1.le
        simpa only [smul_eq_mul] using hc
    rw [show (fun z : ℂ ↦ z ^ n * f z) = fun z ↦ f z * z ^ n by ext z; ring]
    exact h_eq

end PaperLib.SmirnovDomains
