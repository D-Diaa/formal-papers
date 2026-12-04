module

public import PaperLib.Analysis.CoronaCauchyBeltrami.TwbLogStrip

import PaperLib.Analysis.CoronaCauchyBeltrami.TwbQuasisymmetry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Annulus Modulus, Tilted Spiral, and Uniform Radial Bi-Lipschitz Bounds

Building on `TwbLogStrip`, this module proves the Teichmüller–Wittich–Belinskii (TWB) annulus
distortion estimates for compactly supported `k`-Beltrami solutions `ρ : ℂ ≃ₜ ℂ` conformal at `∞`:
1. `Complex.twb_vertical_circle_lower_bound`: lower modulus bound
   `Real.log (r₂ / r₁) - twbAnnulusIntegral k μ z₀ r₁ r₂ ≤ Real.log (M₂ / m₁)`.
2. `Complex.twb_tilted_spiral_bound`: circular average spiral displacement bound for all slopes
   `lam : ℝ`.
3. `Complex.twb_horizontal_ray_upper_bound`: sharp upper radial bound from `lam = 0`.
4. `Complex.exists_uniform_radial_biLipschitz`: global uniform radial bi-Lipschitz equivalence
   along the real axis under `SatisfiesUniformTWB μ`.
-/

@[expose] public section

namespace Complex

open PaperLib.Complex

open Set Metric Filter MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Real Topology

section AnnulusDistortionTheorems

private lemma continuous_circleMap_prod_twb (z₀ : ℂ) :
    Continuous (fun p : ℝ × ℝ ↦ circleMap z₀ p.1 p.2) :=
  continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
      continuous_const)))

private lemma polar_annulus_div_norm {g : ℂ → ℝ} (z₀ : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (h12 : r₁ ≤ r₂) (hg : Continuous g) :
    ∫ r in r₁..r₂, ∫ θ in (-π)..π, g (circleMap z₀ r θ) =
      ∫ z in {z : ℂ | r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂}, g z / ‖z - z₀‖ ∂volume := by
  have hnorm_c : Continuous (fun z : ℂ ↦ ‖z - z₀‖) :=
    continuous_norm.comp (continuous_id.sub continuous_const)
  have hdiv_c : ContinuousOn (fun z : ℂ ↦ g z / ‖z - z₀‖)
      {z : ℂ | r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂} :=
    hg.continuousOn.div hnorm_c.continuousOn fun z hz ↦ (lt_of_lt_of_le hr₁ hz.1).ne'
  rw [TauCeti.integral_annulus_eq_integral_circleMap hr₁.le h12 hdiv_c]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le h12] at hr
  have hr_pos : 0 < r := lt_of_lt_of_le hr₁ hr.1
  rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr_pos,
    mul_div_cancel₀ _ hr_pos.ne']

/-- **TWB Vertical Circle Lower Bound**: on every annulus `r₁ ≤ ‖z - z₀‖ ≤ r₂`,
`Real.log (r₂ / r₁) - twbAnnulusIntegral k μ z₀ r₁ r₂ ≤
  Real.log (circleMax ρ z₀ r₂ / circleMin ρ z₀ r₁)`. -/
theorem twb_vertical_circle_lower_bound {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (z₀ : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) :
    Real.log (r₂ / r₁) - twbAnnulusIntegral k μ z₀ r₁ r₂ ≤
      Real.log (circleMax ρ z₀ r₂ / circleMin ρ z₀ r₁) := by
  obtain ⟨F, hFc, hFexp, hFper⟩ := exists_continuous_log_exp_comp hρ z₀
  obtain ⟨Fn, DFn, ρn, Dn, hρn_c, hDn_c, hFn_d, hDFn_c, hDFn_le, hFn_per, _, hρn_ge,
    hρn_unif, hDn_L1⟩ := exists_smooth_log_approx hρ z₀ hr₁ h12 hFc hFexp hFper
  set A : Set ℂ := {z : ℂ | r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂}
  set δ : ℝ := circleMin ρ z₀ (r₁ / 2) / 2
  have hδ_pos : 0 < δ := half_pos (circleMin_pos ρ z₀ (half_pos hr₁))
  have hstep : ∀ n : ℕ, 2 * π * Real.log (r₂ / r₁) ≤
      ∫ z in A, ‖Dn n z‖ / (‖ρn n z - ρ z₀‖ * ‖z - z₀‖) ∂volume := by
    intro n
    let g : ℂ → ℝ := fun z ↦ ‖Dn n z‖ / max δ ‖ρn n z - ρ z₀‖
    have hg_cont : Continuous g :=
      (continuous_norm.comp (hDn_c n)).div
        (continuous_const.max (continuous_norm.comp ((hρn_c n).sub continuous_const)))
        fun z ↦ (lt_of_lt_of_le hδ_pos (le_max_left _ _)).ne'
    have hg_eq : ∀ z ∈ A, g z = ‖Dn n z‖ / ‖ρn n z - ρ z₀‖ := fun z hz ↦ by
      simp only [g, max_eq_right (hρn_ge n z hz)]
    have hpt : ∀ r ∈ Icc r₁ r₂, 2 * π / r ≤ ∫ θ in (-π)..π, g (circleMap z₀ r θ) := by
      intro r hr
      have hr_pos : 0 < r := lt_of_lt_of_le hr₁ hr.1
      set u : ℝ := Real.log r
      have hu_in : Real.log (r₁ / 2) < u ∧ u < Real.log (2 * r₂) :=
        ⟨Real.log_lt_log (half_pos hr₁) (by linarith [hr.1]),
          Real.log_lt_log hr_pos (by linarith [hr.2])⟩
      let γ : ℝ → ℂ := fun θ ↦ (u : ℂ) + (θ : ℂ) * I
      have hγ_d : ∀ θ : ℝ, HasDerivAt γ I θ := fun θ ↦ by
        have h1 : HasDerivAt (fun θ : ℝ ↦ (θ : ℂ)) (1 : ℂ) θ := by
          simpa using (hasDerivAt_id θ).ofReal_comp
        simpa [γ] using (h1.mul_const I).const_add (u : ℂ)
      have hγ_re : ∀ θ : ℝ, (γ θ).re = u := fun θ ↦ by simp [γ]
      have hcomp_d : ∀ θ ∈ uIcc (-π) π,
          HasDerivAt (fun θ ↦ Fn n (γ θ)) (DFn n (γ θ) I) θ := fun θ _ ↦
        (hFn_d n (γ θ) ⟨by rw [hγ_re]; exact hu_in.1, by rw [hγ_re]; exact hu_in.2⟩).comp_hasDerivAt
          θ (hγ_d θ)
      have hderiv_c : ContinuousOn (fun θ : ℝ ↦ DFn n (γ θ) I) (Icc (-π) π) := by
        have hγ_c : Continuous γ :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        have hmaps : MapsTo γ (Icc (-π) π)
            {ζ : ℂ | Real.log (r₁ / 2) < ζ.re ∧ ζ.re < Real.log (2 * r₂)} := fun θ _ ↦ by
          change Real.log (r₁ / 2) < (γ θ).re ∧ (γ θ).re < Real.log (2 * r₂)
          rw [hγ_re]; exact hu_in
        exact ((ContinuousLinearMap.apply ℝ ℂ I).continuous.comp_continuousOn
          (hDFn_c n)).comp hγ_c.continuousOn hmaps
      have hpi : -π ≤ π := by linarith [Real.pi_pos]
      have hftc : Fn n (γ π) - Fn n (γ (-π)) = ∫ θ in (-π)..π, DFn n (γ θ) I :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_d
          (hderiv_c.intervalIntegrable_of_Icc (μ := volume) hpi)).symm
      have hjump : Fn n (γ π) - Fn n (γ (-π)) = 2 * π * I := by
        have hγ_eq : γ π = γ (-π) + 2 * π * I := by simp only [γ]; push_cast; ring
        rw [hγ_eq, hFn_per n (γ (-π))]
        ring
      have hnorm_jump : 2 * π ≤ ∫ θ in (-π)..π, ‖DFn n (γ θ) I‖ := by
        have h1 : ‖Fn n (γ π) - Fn n (γ (-π))‖ = 2 * π := by
          rw [hjump, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        rw [← h1, hftc]
        exact intervalIntegral.norm_integral_le_integral_norm hpi
      have hbound : ∀ θ ∈ Icc (-π) π, ‖DFn n (γ θ) I‖ ≤ r * g (circleMap z₀ r θ) := fun θ _ ↦ by
        have hcirc_A : circleMap z₀ r θ ∈ A := by
          simp only [A, Set.mem_ofPred_eq, circleMap_sub_center, norm_circleMap_zero,
            abs_of_pos hr_pos]
          exact hr
        have hle := hDFn_le n (γ θ) ⟨by rw [hγ_re]; exact hu_in.1,
          by rw [hγ_re]; exact hu_in.2⟩ I
        rw [Complex.norm_I, one_mul, hγ_re, Real.exp_log hr_pos] at hle
        have hce : z₀ + Complex.exp (γ θ) = circleMap z₀ r θ := by
          rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr_pos, circleMap]
        rw [hce] at hle
        rw [hg_eq _ hcirc_A]
        calc ‖DFn n (γ θ) I‖
            ≤ ‖Dn n (circleMap z₀ r θ)‖ * r / ‖ρn n (circleMap z₀ r θ) - ρ z₀‖ := hle
          _ = r * (‖Dn n (circleMap z₀ r θ)‖ / ‖ρn n (circleMap z₀ r θ) - ρ z₀‖) := by ring
      have hg_circ_c : Continuous (fun θ : ℝ ↦ g (circleMap z₀ r θ)) :=
        hg_cont.comp (continuous_circleMap z₀ r)
      have hint_le := intervalIntegral.integral_mono_on hpi
        (hderiv_c.norm.intervalIntegrable_of_Icc (μ := volume) hpi)
        ((continuous_const.mul hg_circ_c).intervalIntegrable (μ := volume) _ _) hbound
      simp only [Pi.mul_apply, intervalIntegral.integral_const_mul] at hint_le
      rw [div_le_iff₀ hr_pos]
      linarith
    have hg_prod_c : Continuous (Function.uncurry fun r θ : ℝ ↦ g (circleMap z₀ r θ)) :=
      hg_cont.comp (continuous_circleMap_prod_twb z₀)
    have hcont_rhs : Continuous (fun r : ℝ ↦ ∫ θ in (-π)..π, g (circleMap z₀ r θ)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_prod_c (-π) π
    have hcont_lhs : ContinuousOn (fun r : ℝ ↦ 2 * π / r) (Icc r₁ r₂) :=
      continuousOn_const.div continuousOn_id fun r hr ↦ (lt_of_lt_of_le hr₁ hr.1).ne'
    have hint_r := intervalIntegral.integral_mono_on h12
      (hcont_lhs.intervalIntegrable_of_Icc (μ := volume) h12)
      (hcont_rhs.intervalIntegrable (μ := volume) _ _) hpt
    have hlhs_val : ∫ r in r₁..r₂, 2 * π / r = 2 * π * Real.log (r₂ / r₁) := by
      have heq : (fun r : ℝ ↦ 2 * π / r) = fun r : ℝ ↦ (2 * π) * r⁻¹ := by
        ext r; exact div_eq_mul_inv _ _
      rw [heq, intervalIntegral.integral_const_mul,
        integral_inv_of_pos hr₁ (lt_of_lt_of_le hr₁ h12)]
    rw [hlhs_val, polar_annulus_div_norm z₀ hr₁ h12 hg_cont] at hint_r
    have hA_meas : MeasurableSet A := by
      have hnorm_c : Continuous (fun z : ℂ ↦ ‖z - z₀‖) :=
        continuous_norm.comp (continuous_id.sub continuous_const)
      exact ((isClosed_le continuous_const hnorm_c).inter
        (isClosed_le hnorm_c continuous_const)).measurableSet
    have hcongr : ∫ z in A, g z / ‖z - z₀‖ ∂volume =
        ∫ z in A, ‖Dn n z‖ / (‖ρn n z - ρ z₀‖ * ‖z - z₀‖) ∂volume :=
      setIntegral_congr_fun hA_meas fun z hz ↦ by rw [hg_eq z hz, div_div]
    exact hint_r.trans_eq hcongr
  have hlim := twb_smooth_lim_le hρ z₀ hr₁ h12 hρn_c hDn_c hρn_ge hρn_unif hDn_L1
    tendsto_const_nhds hstep
  have h2pi_pos : 0 < 2 * π := by positivity
  have hD_le : Real.log (r₂ / r₁) ≤ Real.sqrt
      ((Real.log (r₂ / r₁) + twbAnnulusIntegral k μ z₀ r₁ r₂) *
        Real.log (circleMax ρ z₀ r₂ / circleMin ρ z₀ r₁)) :=
    le_of_mul_le_mul_left hlim h2pi_pos
  set D : ℝ := Real.log (r₂ / r₁)
  set Ival : ℝ := twbAnnulusIntegral k μ z₀ r₁ r₂
  set Y : ℝ := Real.log (circleMax ρ z₀ r₂ / circleMin ρ z₀ r₁)
  have hD_nn : 0 ≤ D := Real.log_nonneg ((one_le_div hr₁).mpr h12)
  have hI_nn : 0 ≤ Ival := twbAnnulusIntegral_nonneg hρ.1.1 μ z₀ r₁ r₂
  have hY_nn : 0 ≤ Y := by
    have hm₁_pos : 0 < circleMin ρ z₀ r₁ := circleMin_pos ρ z₀ hr₁
    obtain ⟨z, hzs, hzm⟩ := exists_mem_sphere_eq_circleMax ρ z₀ (lt_of_lt_of_le hr₁ h12).le
    have hzn : ‖z - z₀‖ = r₂ := by simpa [Metric.mem_sphere, dist_eq_norm] using hzs
    have hle : circleMin ρ z₀ r₁ ≤ circleMax ρ z₀ r₂ := by
      rw [← hzm]; exact circleMin_le_of_le_norm ρ z₀ hr₁ (by linarith)
    exact Real.log_nonneg ((one_le_div hm₁_pos).mpr hle)
  have hsq : D ^ 2 ≤ (D + Ival) * Y := by
    have h1 := pow_le_pow_left₀ hD_nn hD_le 2
    rwa [Real.sq_sqrt (mul_nonneg (add_nonneg hD_nn hI_nn) hY_nn)] at h1
  by_cases hDI : D + Ival = 0
  · linarith
  · have hDI_pos : 0 < D + Ival := lt_of_le_of_ne (add_nonneg hD_nn hI_nn) (Ne.symm hDI)
    have hmul : (D + Ival) * (D - Ival) ≤ (D + Ival) * Y := by
      calc (D + Ival) * (D - Ival) = D ^ 2 - Ival ^ 2 := by ring
        _ ≤ D ^ 2 := by linarith [sq_nonneg Ival]
        _ ≤ (D + Ival) * Y := hsq
    exact le_of_mul_le_mul_left hmul hDI_pos

private lemma spiral_integral_eq_annulus {g : ℂ → ℝ} (z₀ : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (h12 : r₁ ≤ r₂) (lam : ℝ) (hg : Continuous g) :
    ∫ θ in (-π)..π, ∫ u in (Real.log r₁)..(Real.log r₂),
        Real.exp u * g (circleMap z₀ (Real.exp u) (θ + lam * u)) =
      ∫ z in {z : ℂ | r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂}, g z / ‖z - z₀‖ ∂volume := by
  set u₁ : ℝ := Real.log r₁
  set u₂ : ℝ := Real.log r₂
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ h12
  have hu12 : u₁ ≤ u₂ := Real.log_le_log hr₁ h12
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  have hcirc_c : Continuous (fun p : ℝ × ℝ ↦ circleMap z₀ (Real.exp p.2) (p.1 + lam * p.2)) :=
    (continuous_circleMap_prod_twb z₀).comp
      ((Real.continuous_exp.comp continuous_snd).prodMk
        (continuous_fst.add (continuous_const.mul continuous_snd)))
  have hprod_c : Continuous
      (Function.uncurry fun θ u : ℝ ↦ Real.exp u * g (circleMap z₀ (Real.exp u) (θ + lam * u))) :=
    (Real.continuous_exp.comp continuous_snd).mul (hg.comp hcirc_c)
  have hswap : ∫ θ in (-π)..π, ∫ u in u₁..u₂,
        Real.exp u * g (circleMap z₀ (Real.exp u) (θ + lam * u)) =
      ∫ u in u₁..u₂, ∫ θ in (-π)..π,
        Real.exp u * g (circleMap z₀ (Real.exp u) (θ + lam * u)) := by
    simp_rw [intervalIntegral.integral_of_le hu12, intervalIntegral.integral_of_le hpi]
    have hint : Integrable
        (Function.uncurry fun θ u : ℝ ↦ Real.exp u * g (circleMap z₀ (Real.exp u) (θ + lam * u)))
        ((volume.restrict (Ioc (-π) π)).prod (volume.restrict (Ioc u₁ u₂))) := by
      rw [Measure.prod_restrict]
      exact (hprod_c.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact integral_integral_swap hint
  rw [hswap]
  have hshift : ∫ u in u₁..u₂, ∫ θ in (-π)..π,
        Real.exp u * g (circleMap z₀ (Real.exp u) (θ + lam * u)) =
      ∫ u in u₁..u₂, Real.exp u * ∫ θ in (-π)..π, g (circleMap z₀ (Real.exp u) θ) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hper : Function.Periodic (fun θ : ℝ ↦ g (circleMap z₀ (Real.exp u) θ)) (2 * π) :=
      fun θ ↦ by simp [periodic_circleMap z₀ (Real.exp u) θ]
    have h1 := intervalIntegral.integral_comp_add_right
      (fun θ : ℝ ↦ g (circleMap z₀ (Real.exp u) θ)) (lam * u) (a := -π) (b := π)
    have h2 : ∫ θ in (-π + lam * u)..(π + lam * u), g (circleMap z₀ (Real.exp u) θ) =
        ∫ θ in (-π)..π, g (circleMap z₀ (Real.exp u) θ) := by
      have ha : π + lam * u = (-π + lam * u) + 2 * π := by ring
      have hb : π = -π + 2 * π := by ring
      rw [ha, hper.intervalIntegral_add_eq (-π + lam * u) (-π), ← hb]
    exact h1.trans h2
  rw [hshift]
  have hg_prod : Continuous (Function.uncurry fun r θ : ℝ ↦ g (circleMap z₀ r θ)) :=
    hg.comp (continuous_circleMap_prod_twb z₀)
  have hG_cont : Continuous (fun r : ℝ ↦ ∫ θ in (-π)..π, g (circleMap z₀ r θ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_prod (-π) π
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := u₁) (b := u₂)
    (f := Real.exp) (f' := Real.exp) (g := fun r : ℝ ↦ ∫ θ in (-π)..π, g (circleMap z₀ r θ))
    (fun u _ ↦ Real.hasDerivAt_exp u) Real.continuous_exp.continuousOn hG_cont
  rw [Real.exp_log hr₁, Real.exp_log hr₂] at hsub
  have hcomm : (∫ u in u₁..u₂, Real.exp u * ∫ θ in (-π)..π, g (circleMap z₀ (Real.exp u) θ)) =
      ∫ u in u₁..u₂, (∫ θ in (-π)..π, g (circleMap z₀ (Real.exp u) θ)) * Real.exp u :=
    intervalIntegral.integral_congr fun u _ ↦ mul_comm _ _
  rw [hcomm]
  change (∫ u in u₁..u₂, ((fun r : ℝ ↦ ∫ θ in (-π)..π, g (circleMap z₀ r θ)) ∘ Real.exp) u *
      Real.exp u) = _
  rw [hsub, polar_annulus_div_norm z₀ hr₁ h12 hg]

private lemma tendsto_spiral_integral {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) (lam : ℝ)
    {Fn : ℕ → ℂ → ℂ} {F : ℂ → ℂ} (hFc : Continuous F)
    (hFn_c : ∀ n, ContinuousOn (Fn n) {ζ : ℂ | Real.log (r₁ / 2) < ζ.re ∧ ζ.re < Real.log (2 * r₂)})
    (hFn_unif : TendstoUniformlyOn Fn F atTop
      {ζ : ℂ | Real.log r₁ ≤ ζ.re ∧ ζ.re ≤ Real.log r₂}) :
    Tendsto (fun n : ℕ ↦ ∫ θ in (-π)..π,
        ‖Fn n ((Real.log r₂ : ℂ) + ((θ + lam * Real.log r₂ : ℝ) : ℂ) * I) -
          Fn n ((Real.log r₁ : ℂ) + ((θ + lam * Real.log r₁ : ℝ) : ℂ) * I)‖)
      atTop (𝓝 (∫ θ in (-π)..π,
        ‖F ((Real.log r₂ : ℂ) + ((θ + lam * Real.log r₂ : ℝ) : ℂ) * I) -
          F ((Real.log r₁ : ℂ) + ((θ + lam * Real.log r₁ : ℝ) : ℂ) * I)‖)) := by
  set u₁ : ℝ := Real.log r₁
  set u₂ : ℝ := Real.log r₂
  set S_open : Set ℂ := {ζ : ℂ | Real.log (r₁ / 2) < ζ.re ∧ ζ.re < Real.log (2 * r₂)}
  set S_closed : Set ℂ := {ζ : ℂ | u₁ ≤ ζ.re ∧ ζ.re ≤ u₂}
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ h12
  have hu12 : u₁ ≤ u₂ := Real.log_le_log hr₁ h12
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  have h1 : Continuous (fun θ : ℝ ↦ (u₂ : ℂ) + ((θ + lam * u₂ : ℝ) : ℂ) * I) :=
    continuous_const.add ((Complex.continuous_ofReal.comp
      (continuous_id.add continuous_const)).mul continuous_const)
  have h2 : Continuous (fun θ : ℝ ↦ (u₁ : ℂ) + ((θ + lam * u₁ : ℝ) : ℂ) * I) :=
    continuous_const.add ((Complex.continuous_ofReal.comp
      (continuous_id.add continuous_const)).mul continuous_const)
  have hm1 : MapsTo (fun θ : ℝ ↦ (u₂ : ℂ) + ((θ + lam * u₂ : ℝ) : ℂ) * I) (Icc (-π) π) S_open :=
    fun θ _ ↦ by
      have hre : ((u₂ : ℂ) + ((θ + lam * u₂ : ℝ) : ℂ) * I).re = u₂ := by simp
      change Real.log (r₁ / 2) < _ ∧ _ < Real.log (2 * r₂)
      rw [hre]
      exact ⟨Real.log_lt_log (half_pos hr₁) (by linarith), Real.log_lt_log hr₂ (by linarith)⟩
  have hm2 : MapsTo (fun θ : ℝ ↦ (u₁ : ℂ) + ((θ + lam * u₁ : ℝ) : ℂ) * I) (Icc (-π) π) S_open :=
    fun θ _ ↦ by
      have hre : ((u₁ : ℂ) + ((θ + lam * u₁ : ℝ) : ℂ) * I).re = u₁ := by simp
      change Real.log (r₁ / 2) < _ ∧ _ < Real.log (2 * r₂)
      rw [hre]
      exact ⟨Real.log_lt_log (half_pos hr₁) (by linarith), Real.log_lt_log hr₁ (by linarith)⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendstoUniformlyOn_iff.mp hFn_unif (ε / (4 * π + 1))
    (by positivity)).exists_forall_of_atTop
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hint_n : IntervalIntegrable (fun θ : ℝ ↦
      ‖Fn n ((u₂ : ℂ) + ((θ + lam * u₂ : ℝ) : ℂ) * I) -
        Fn n ((u₁ : ℂ) + ((θ + lam * u₁ : ℝ) : ℂ) * I)‖) volume (-π) π :=
    (((hFn_c n).comp h1.continuousOn hm1).sub
      ((hFn_c n).comp h2.continuousOn hm2)).norm.intervalIntegrable_of_Icc (μ := volume) hpi
  have hint_F : IntervalIntegrable (fun θ : ℝ ↦
      ‖F ((u₂ : ℂ) + ((θ + lam * u₂ : ℝ) : ℂ) * I) -
        F ((u₁ : ℂ) + ((θ + lam * u₁ : ℝ) : ℂ) * I)‖) volume (-π) π :=
    (((hFc.comp h1).sub (hFc.comp h2)).norm).intervalIntegrable (μ := volume) _ _
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hint_n hint_F]
  have hpt_le : ∀ θ ∈ Icc (-π) π,
      ‖‖Fn n ((u₂ : ℂ) + ((θ + lam * u₂ : ℝ) : ℂ) * I) -
          Fn n ((u₁ : ℂ) + ((θ + lam * u₁ : ℝ) : ℂ) * I)‖ -
        ‖F ((u₂ : ℂ) + ((θ + lam * u₂ : ℝ) : ℂ) * I) -
          F ((u₁ : ℂ) + ((θ + lam * u₁ : ℝ) : ℂ) * I)‖‖ ≤ 2 * (ε / (4 * π + 1)) := by
    intro θ _
    set ζ₂ : ℂ := (u₂ : ℂ) + ((θ + lam * u₂ : ℝ) : ℂ) * I
    set ζ₁ : ℂ := (u₁ : ℂ) + ((θ + lam * u₁ : ℝ) : ℂ) * I
    have hζ₂ : ζ₂ ∈ S_closed := by
      have hre : ζ₂.re = u₂ := by simp [ζ₂]
      exact ⟨by rw [hre]; exact hu12, by rw [hre]⟩
    have hζ₁ : ζ₁ ∈ S_closed := by
      have hre : ζ₁.re = u₁ := by simp [ζ₁]
      exact ⟨by rw [hre], by rw [hre]; exact hu12⟩
    have hc2 : ‖Fn n ζ₂ - F ζ₂‖ < ε / (4 * π + 1) := by
      simpa [dist_eq_norm, norm_sub_rev] using hN₀ n hn ζ₂ hζ₂
    have hc1 : ‖Fn n ζ₁ - F ζ₁‖ < ε / (4 * π + 1) := by
      simpa [dist_eq_norm, norm_sub_rev] using hN₀ n hn ζ₁ hζ₁
    have htri : ‖‖Fn n ζ₂ - Fn n ζ₁‖ - ‖F ζ₂ - F ζ₁‖‖ ≤
        ‖(Fn n ζ₂ - Fn n ζ₁) - (F ζ₂ - F ζ₁)‖ := by
      rw [Real.norm_eq_abs]; exact abs_norm_sub_norm_le _ _
    have heq : (Fn n ζ₂ - Fn n ζ₁) - (F ζ₂ - F ζ₁) = (Fn n ζ₂ - F ζ₂) - (Fn n ζ₁ - F ζ₁) := by
      ring
    rw [heq] at htri
    exact htri.trans ((norm_sub_le _ _).trans (by linarith))
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π)
    (C := 2 * (ε / (4 * π + 1))) fun θ hθ ↦ by
      rw [uIoc_of_le hpi] at hθ
      exact hpt_le θ (Ioc_subset_Icc_self hθ)
  rw [Real.norm_eq_abs] at hnorm_le
  have hpi_abs : |π - -π| = 2 * π := by rw [abs_of_pos (by linarith [Real.pi_pos])]; ring
  rw [hpi_abs] at hnorm_le
  have hlt : 2 * (ε / (4 * π + 1)) * (2 * π) < ε := by
    have hpos : 0 < 4 * π + 1 := by positivity
    calc 2 * (ε / (4 * π + 1)) * (2 * π) = (4 * π / (4 * π + 1)) * ε := by ring
      _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one hpos).mpr (by linarith)) hε
      _ = ε := one_mul ε
  exact hnorm_le.trans_lt hlt

/-- **TWB Tilted Spiral Bound**: for every global continuous logarithm `F` of
`ζ ↦ ρ (z₀ + exp ζ) - ρ z₀` with `2πi`-monodromy, every annulus `0 < r₁ ≤ r₂`, and every
slope `lam : ℝ`, the circular average of the displacement along tilted spirals of slope `lam`
satisfies
`(2 * π)⁻¹ * ∫ θ in (-π)..π, ‖F (u₂ + (θ + lam * u₂) * I) - F (u₁ + (θ + lam * u₁) * I)‖ ≤
  Real.sqrt (1 + lam ^ 2) * Real.sqrt ((log (r₂ / r₁) + I) * log (M₂ / m₁))`. -/
theorem twb_tilted_spiral_bound {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (z₀ : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂)
    {F : ℂ → ℂ} (hFc : Continuous F)
    (hFexp : ∀ ζ : ℂ, Complex.exp (F ζ) = ρ (z₀ + Complex.exp ζ) - ρ z₀)
    (hFper : ∀ ζ : ℂ, F (ζ + 2 * π * I) = F ζ + 2 * π * I) (lam : ℝ) :
    (2 * π)⁻¹ * ∫ θ in (-π)..π,
        ‖F ((Real.log r₂ : ℂ) + ((θ + lam * Real.log r₂ : ℝ) : ℂ) * I) -
          F ((Real.log r₁ : ℂ) + ((θ + lam * Real.log r₁ : ℝ) : ℂ) * I)‖ ≤
      Real.sqrt (1 + lam ^ 2) * Real.sqrt
        ((Real.log (r₂ / r₁) + twbAnnulusIntegral k μ z₀ r₁ r₂) *
          Real.log (circleMax ρ z₀ r₂ / circleMin ρ z₀ r₁)) := by
  obtain ⟨Fn, DFn, ρn, Dn, hρn_c, hDn_c, hFn_d, hDFn_c, hDFn_le, _, hFn_unif, hρn_ge,
    hρn_unif, hDn_L1⟩ := exists_smooth_log_approx hρ z₀ hr₁ h12 hFc hFexp hFper
  set u₁ : ℝ := Real.log r₁
  set u₂ : ℝ := Real.log r₂
  set A : Set ℂ := {z : ℂ | r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂}
  set S_open : Set ℂ := {ζ : ℂ | Real.log (r₁ / 2) < ζ.re ∧ ζ.re < Real.log (2 * r₂)}
  set δ : ℝ := circleMin ρ z₀ (r₁ / 2) / 2
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ h12
  have hu12 : u₁ ≤ u₂ := Real.log_le_log hr₁ h12
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  have hδ_pos : 0 < δ := half_pos (circleMin_pos ρ z₀ (half_pos hr₁))
  have hnorm_v : ‖(1 : ℂ) + (lam : ℂ) * I‖ = Real.sqrt (1 + lam ^ 2) := by
    have hsq : ‖(1 : ℂ) + (lam : ℂ) * I‖ ^ 2 = 1 + lam ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    have := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at this
  have hsqrt_pos : 0 < Real.sqrt (1 + lam ^ 2) := Real.sqrt_pos.mpr (by positivity)
  let Lseq : ℕ → ℝ := fun n ↦
    (Real.sqrt (1 + lam ^ 2))⁻¹ * ∫ θ in (-π)..π,
      ‖Fn n ((u₂ : ℂ) + ((θ + lam * u₂ : ℝ) : ℂ) * I) -
        Fn n ((u₁ : ℂ) + ((θ + lam * u₁ : ℝ) : ℂ) * I)‖
  let L : ℝ :=
    (Real.sqrt (1 + lam ^ 2))⁻¹ * ∫ θ in (-π)..π,
      ‖F ((u₂ : ℂ) + ((θ + lam * u₂ : ℝ) : ℂ) * I) -
        F ((u₁ : ℂ) + ((θ + lam * u₁ : ℝ) : ℂ) * I)‖
  have hLle : ∀ n : ℕ, Lseq n ≤ ∫ z in A, ‖Dn n z‖ / (‖ρn n z - ρ z₀‖ * ‖z - z₀‖) ∂volume := by
    intro n
    let g : ℂ → ℝ := fun z ↦ ‖Dn n z‖ / max δ ‖ρn n z - ρ z₀‖
    have hg_cont : Continuous g :=
      (continuous_norm.comp (hDn_c n)).div
        (continuous_const.max (continuous_norm.comp ((hρn_c n).sub continuous_const)))
        fun z ↦ (lt_of_lt_of_le hδ_pos (le_max_left _ _)).ne'
    have hg_eq : ∀ z ∈ A, g z = ‖Dn n z‖ / ‖ρn n z - ρ z₀‖ := fun z hz ↦ by
      simp only [g, max_eq_right (hρn_ge n z hz)]
    have hpt : ∀ θ ∈ Icc (-π) π,
        ‖Fn n ((u₂ : ℂ) + ((θ + lam * u₂ : ℝ) : ℂ) * I) -
          Fn n ((u₁ : ℂ) + ((θ + lam * u₁ : ℝ) : ℂ) * I)‖ ≤
          Real.sqrt (1 + lam ^ 2) * ∫ u in u₁..u₂,
            Real.exp u * g (circleMap z₀ (Real.exp u) (θ + lam * u)) := by
      intro θ _
      let γ : ℝ → ℂ := fun u ↦ (u : ℂ) + ((θ + lam * u : ℝ) : ℂ) * I
      have hγ_re : ∀ u : ℝ, (γ u).re = u := fun u ↦ by simp [γ]
      have hγ_d : ∀ u : ℝ, HasDerivAt γ (1 + (lam : ℂ) * I) u := fun u ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) (1 : ℂ) u := by
          simpa using (hasDerivAt_id u).ofReal_comp
        have h2 : HasDerivAt (fun u : ℝ ↦ ((θ + lam * u : ℝ) : ℂ)) (lam : ℂ) u := by
          have ha : HasDerivAt (fun u : ℝ ↦ θ + lam * u) lam u := by
            simpa using ((hasDerivAt_id u).const_mul lam).const_add θ
          simpa using ha.ofReal_comp
        exact h1.add (h2.mul_const I)
      have hγ_mem : ∀ u ∈ Icc u₁ u₂, γ u ∈ S_open := fun u hu ↦ by
        change Real.log (r₁ / 2) < (γ u).re ∧ (γ u).re < Real.log (2 * r₂)
        rw [hγ_re]
        exact ⟨lt_of_lt_of_le (Real.log_lt_log (half_pos hr₁) (by linarith)) hu.1,
          lt_of_le_of_lt hu.2 (Real.log_lt_log hr₂ (by linarith))⟩
      have hcomp_d : ∀ u ∈ uIcc u₁ u₂,
          HasDerivAt (fun u ↦ Fn n (γ u)) (DFn n (γ u) (1 + (lam : ℂ) * I)) u := fun u hu ↦ by
        rw [uIcc_of_le hu12] at hu
        exact (hFn_d n (γ u) (hγ_mem u hu)).comp_hasDerivAt u (hγ_d u)
      have hγ_c : Continuous γ :=
        Complex.continuous_ofReal.add
          ((Complex.continuous_ofReal.comp (continuous_const.add
            (continuous_const.mul continuous_id))).mul continuous_const)
      have hderiv_c : ContinuousOn (fun u : ℝ ↦ DFn n (γ u) (1 + (lam : ℂ) * I)) (Icc u₁ u₂) :=
        ((ContinuousLinearMap.apply ℝ ℂ (1 + (lam : ℂ) * I)).continuous.comp_continuousOn
          (hDFn_c n)).comp hγ_c.continuousOn hγ_mem
      have hftc : Fn n (γ u₂) - Fn n (γ u₁) = ∫ u in u₁..u₂, DFn n (γ u) (1 + (lam : ℂ) * I) :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_d
          (hderiv_c.intervalIntegrable_of_Icc hu12)).symm
      have hnorm_le : ‖Fn n (γ u₂) - Fn n (γ u₁)‖ ≤
          ∫ u in u₁..u₂, ‖DFn n (γ u) (1 + (lam : ℂ) * I)‖ := by
        rw [hftc]; exact intervalIntegral.norm_integral_le_integral_norm hu12
      have hbound : ∀ u ∈ Icc u₁ u₂, ‖DFn n (γ u) (1 + (lam : ℂ) * I)‖ ≤
          Real.sqrt (1 + lam ^ 2) * (Real.exp u * g (circleMap z₀ (Real.exp u) (θ + lam * u))) := by
        intro u hu
        have hcirc_A : circleMap z₀ (Real.exp u) (θ + lam * u) ∈ A := by
          simp only [A, Set.mem_ofPred_eq, circleMap_sub_center, norm_circleMap_zero,
            abs_of_pos (Real.exp_pos u)]
          exact ⟨(Real.log_le_iff_le_exp hr₁).mp hu.1, (Real.le_log_iff_exp_le hr₂).mp hu.2⟩
        have hle := hDFn_le n (γ u) (hγ_mem u hu) (1 + (lam : ℂ) * I)
        rw [hnorm_v, hγ_re] at hle
        have hce : z₀ + Complex.exp (γ u) = circleMap z₀ (Real.exp u) (θ + lam * u) := by
          rw [Complex.exp_add, ← Complex.ofReal_exp, circleMap]
        rw [hce] at hle
        rw [hg_eq _ hcirc_A]
        calc ‖DFn n (γ u) (1 + (lam : ℂ) * I)‖
            ≤ Real.sqrt (1 + lam ^ 2) *
                (‖Dn n (circleMap z₀ (Real.exp u) (θ + lam * u))‖ * Real.exp u /
                  ‖ρn n (circleMap z₀ (Real.exp u) (θ + lam * u)) - ρ z₀‖) := hle
          _ = Real.sqrt (1 + lam ^ 2) *
                (Real.exp u * (‖Dn n (circleMap z₀ (Real.exp u) (θ + lam * u))‖ /
                  ‖ρn n (circleMap z₀ (Real.exp u) (θ + lam * u)) - ρ z₀‖)) := by ring
      have hrhs_c : Continuous
          (fun u : ℝ ↦ Real.exp u * g (circleMap z₀ (Real.exp u) (θ + lam * u))) :=
        Real.continuous_exp.mul (hg_cont.comp ((continuous_circleMap_prod_twb z₀).comp
          (Real.continuous_exp.prodMk (continuous_const.add (continuous_const.mul continuous_id)))))
      have hint_u := intervalIntegral.integral_mono_on hu12
        (hderiv_c.norm.intervalIntegrable_of_Icc (μ := volume) hu12)
        ((continuous_const.mul hrhs_c).intervalIntegrable (μ := volume) _ _) hbound
      simp only [Pi.mul_apply, intervalIntegral.integral_const_mul] at hint_u
      exact hnorm_le.trans hint_u
    have hFn_c_S : ContinuousOn (Fn n) S_open := fun ζ hζ ↦
      (hFn_d n ζ hζ).continuousAt.continuousWithinAt
    have h1 : Continuous (fun θ : ℝ ↦ (u₂ : ℂ) + ((θ + lam * u₂ : ℝ) : ℂ) * I) :=
      continuous_const.add ((Complex.continuous_ofReal.comp
        (continuous_id.add continuous_const)).mul continuous_const)
    have h2 : Continuous (fun θ : ℝ ↦ (u₁ : ℂ) + ((θ + lam * u₁ : ℝ) : ℂ) * I) :=
      continuous_const.add ((Complex.continuous_ofReal.comp
        (continuous_id.add continuous_const)).mul continuous_const)
    have hm1 : MapsTo (fun θ : ℝ ↦ (u₂ : ℂ) + ((θ + lam * u₂ : ℝ) : ℂ) * I)
        (Icc (-π) π) S_open := fun θ _ ↦ by
      have hre : ((u₂ : ℂ) + ((θ + lam * u₂ : ℝ) : ℂ) * I).re = u₂ := by simp
      change Real.log (r₁ / 2) < _ ∧ _ < Real.log (2 * r₂)
      rw [hre]
      exact ⟨Real.log_lt_log (half_pos hr₁) (by linarith), Real.log_lt_log hr₂ (by linarith)⟩
    have hm2 : MapsTo (fun θ : ℝ ↦ (u₁ : ℂ) + ((θ + lam * u₁ : ℝ) : ℂ) * I)
        (Icc (-π) π) S_open := fun θ _ ↦ by
      have hre : ((u₁ : ℂ) + ((θ + lam * u₁ : ℝ) : ℂ) * I).re = u₁ := by simp
      change Real.log (r₁ / 2) < _ ∧ _ < Real.log (2 * r₂)
      rw [hre]
      exact ⟨Real.log_lt_log (half_pos hr₁) (by linarith), Real.log_lt_log hr₁ (by linarith)⟩
    have hFn_sub_c : ContinuousOn (fun θ : ℝ ↦
        ‖Fn n ((u₂ : ℂ) + ((θ + lam * u₂ : ℝ) : ℂ) * I) -
          Fn n ((u₁ : ℂ) + ((θ + lam * u₁ : ℝ) : ℂ) * I)‖) (Icc (-π) π) :=
      ((hFn_c_S.comp h1.continuousOn hm1).sub (hFn_c_S.comp h2.continuousOn hm2)).norm
    have hrhs_prod_c : Continuous (Function.uncurry fun θ u : ℝ ↦
        Real.exp u * g (circleMap z₀ (Real.exp u) (θ + lam * u))) :=
      (Real.continuous_exp.comp continuous_snd).mul (hg_cont.comp
        ((continuous_circleMap_prod_twb z₀).comp
          ((Real.continuous_exp.comp continuous_snd).prodMk
            (continuous_fst.add (continuous_const.mul continuous_snd)))))
    have hrhs_int_c : Continuous (fun θ : ℝ ↦
        Real.sqrt (1 + lam ^ 2) * ∫ u in u₁..u₂,
          Real.exp u * g (circleMap z₀ (Real.exp u) (θ + lam * u))) :=
      continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hrhs_prod_c u₁ u₂)
    have hint_θ := intervalIntegral.integral_mono_on hpi
      (hFn_sub_c.intervalIntegrable_of_Icc (μ := volume) hpi)
      (hrhs_int_c.intervalIntegrable (μ := volume) _ _) hpt
    rw [intervalIntegral.integral_const_mul, spiral_integral_eq_annulus z₀ hr₁ h12 lam hg_cont]
      at hint_θ
    have hA_meas : MeasurableSet A := by
      have hnorm_c : Continuous (fun z : ℂ ↦ ‖z - z₀‖) :=
        continuous_norm.comp (continuous_id.sub continuous_const)
      exact ((isClosed_le continuous_const hnorm_c).inter
        (isClosed_le hnorm_c continuous_const)).measurableSet
    have hcongr : ∫ z in A, g z / ‖z - z₀‖ ∂volume =
        ∫ z in A, ‖Dn n z‖ / (‖ρn n z - ρ z₀‖ * ‖z - z₀‖) ∂volume :=
      setIntegral_congr_fun hA_meas fun z hz ↦ by rw [hg_eq z hz, div_div]
    rw [hcongr] at hint_θ
    simpa only [Lseq, inv_mul_le_iff₀ hsqrt_pos] using hint_θ
  have hLlim : Tendsto Lseq atTop (𝓝 L) :=
    tendsto_const_nhds.mul (tendsto_spiral_integral hr₁ h12 lam hFc
      (fun n ζ hζ ↦ (hFn_d n ζ hζ).continuousAt.continuousWithinAt) hFn_unif)
  have hlim := twb_smooth_lim_le hρ z₀ hr₁ h12 hρn_c hDn_c hρn_ge hρn_unif hDn_L1 hLlim hLle
  have h2pi_pos : 0 < 2 * π := by positivity
  simp only [L] at hlim
  rw [inv_mul_le_iff₀ hsqrt_pos] at hlim
  rw [inv_mul_le_iff₀ h2pi_pos]
  linarith

/-- **TWB Horizontal Ray Upper Bound**: on every annulus `0 < r₁ ≤ r₂`,
`Real.log (circleMin ρ z₀ r₂ / circleMax ρ z₀ r₁) ≤
  Real.log (r₂ / r₁) + twbAnnulusIntegral k μ z₀ r₁ r₂ +
    Real.log (circleMax ρ z₀ r₂ / circleMin ρ z₀ r₂) +
    Real.log (circleMax ρ z₀ r₁ / circleMin ρ z₀ r₁)`. -/
theorem twb_horizontal_ray_upper_bound {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (z₀ : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) :
    Real.log (circleMin ρ z₀ r₂ / circleMax ρ z₀ r₁) ≤
      Real.log (r₂ / r₁) + twbAnnulusIntegral k μ z₀ r₁ r₂ +
        Real.log (circleMax ρ z₀ r₂ / circleMin ρ z₀ r₂) +
        Real.log (circleMax ρ z₀ r₁ / circleMin ρ z₀ r₁) := by
  obtain ⟨F, hFc, hFexp, hFper⟩ := exists_continuous_log_exp_comp hρ z₀
  have h0 := twb_tilted_spiral_bound hρ z₀ hr₁ h12 hFc hFexp hFper 0
  simp only [zero_mul, add_zero, sq, mul_zero, Real.sqrt_one, one_mul] at h0
  set u₁ : ℝ := Real.log r₁
  set u₂ : ℝ := Real.log r₂
  set m₁ : ℝ := circleMin ρ z₀ r₁
  set M₁ : ℝ := circleMax ρ z₀ r₁
  set m₂ : ℝ := circleMin ρ z₀ r₂
  set M₂ : ℝ := circleMax ρ z₀ r₂
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ h12
  have hm₁_pos : 0 < m₁ := circleMin_pos ρ z₀ hr₁
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le hm₁_pos (circleMin_le_circleMax ρ z₀ hr₁.le)
  have hm₂_pos : 0 < m₂ := circleMin_pos ρ z₀ hr₂
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le hm₂_pos (circleMin_le_circleMax ρ z₀ hr₂.le)
  have hpt : ∀ θ ∈ Icc (-π) π,
      Real.log (m₂ / M₁) ≤ ‖F ((u₂ : ℂ) + (θ : ℂ) * I) - F ((u₁ : ℂ) + (θ : ℂ) * I)‖ := by
    intro θ _
    have hre2 : (F ((u₂ : ℂ) + (θ : ℂ) * I)).re = Real.log ‖ρ (circleMap z₀ r₂ θ) - ρ z₀‖ := by
      have h := congrArg (fun w : ℂ ↦ Real.log ‖w‖) (hFexp ((u₂ : ℂ) + (θ : ℂ) * I))
      rw [Complex.norm_exp, Real.log_exp, Complex.exp_add, ← Complex.ofReal_exp,
        Real.exp_log hr₂, ← circleMap] at h
      exact h
    have hre1 : (F ((u₁ : ℂ) + (θ : ℂ) * I)).re = Real.log ‖ρ (circleMap z₀ r₁ θ) - ρ z₀‖ := by
      have h := congrArg (fun w : ℂ ↦ Real.log ‖w‖) (hFexp ((u₁ : ℂ) + (θ : ℂ) * I))
      rw [Complex.norm_exp, Real.log_exp, Complex.exp_add, ← Complex.ofReal_exp,
        Real.exp_log hr₁, ← circleMap] at h
      exact h
    have hm2_le : m₂ ≤ ‖ρ (circleMap z₀ r₂ θ) - ρ z₀‖ :=
      circleMin_le_of_mem_sphere ρ z₀ (by simp [abs_of_pos hr₂])
    have hM1_ge : ‖ρ (circleMap z₀ r₁ θ) - ρ z₀‖ ≤ M₁ :=
      le_circleMax_of_mem_sphere ρ z₀ (by simp [abs_of_pos hr₁])
    have hdiff_re : Real.log (m₂ / M₁) ≤
        (F ((u₂ : ℂ) + (θ : ℂ) * I) - F ((u₁ : ℂ) + (θ : ℂ) * I)).re := by
      rw [sub_re, hre2, hre1, Real.log_div hm₂_pos.ne' hM₁_pos.ne']
      have h1 : Real.log m₂ ≤ Real.log ‖ρ (circleMap z₀ r₂ θ) - ρ z₀‖ :=
        Real.log_le_log hm₂_pos hm2_le
      have h2 : Real.log ‖ρ (circleMap z₀ r₁ θ) - ρ z₀‖ ≤ Real.log M₁ :=
        Real.log_le_log (lt_of_lt_of_le hm₁_pos (circleMin_le_of_mem_sphere ρ z₀
          (by simp [abs_of_pos hr₁]))) hM1_ge
      linarith
    exact hdiff_re.trans (Complex.re_le_norm _)
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  have hcont_n : Continuous (fun θ : ℝ ↦
      ‖F ((u₂ : ℂ) + (θ : ℂ) * I) - F ((u₁ : ℂ) + (θ : ℂ) * I)‖) := by
    have hc1 : Continuous (fun θ : ℝ ↦ (u₂ : ℂ) + (θ : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hc2 : Continuous (fun θ : ℝ ↦ (u₁ : ℂ) + (θ : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact ((hFc.comp hc1).sub (hFc.comp hc2)).norm
  have hint := intervalIntegral.integral_mono_on hpi intervalIntegrable_const
    (hcont_n.intervalIntegrable (μ := volume) _ _) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  have h2pi_pos : 0 < 2 * π := by positivity
  have hx_le : Real.log (m₂ / M₁) ≤
      Real.sqrt ((Real.log (r₂ / r₁) + twbAnnulusIntegral k μ z₀ r₁ r₂) *
        Real.log (M₂ / m₁)) := by
    have h1 : Real.log (m₂ / M₁) ≤ (2 * π)⁻¹ * ∫ θ in (-π)..π,
        ‖F ((u₂ : ℂ) + (θ : ℂ) * I) - F ((u₁ : ℂ) + (θ : ℂ) * I)‖ := by
      rw [le_inv_mul_iff₀ h2pi_pos]; linarith
    exact h1.trans h0
  set x : ℝ := Real.log (m₂ / M₁)
  set Aval : ℝ := Real.log (r₂ / r₁) + twbAnnulusIntegral k μ z₀ r₁ r₂
  set E : ℝ := Real.log (M₂ / m₂) + Real.log (M₁ / m₁)
  have hA_nn : 0 ≤ Aval := add_nonneg (Real.log_nonneg ((one_le_div hr₁).mpr h12))
    (twbAnnulusIntegral_nonneg hρ.1.1 μ z₀ r₁ r₂)
  have hE_nn : 0 ≤ E := add_nonneg
    (Real.log_nonneg ((one_le_div hm₂_pos).mpr (circleMin_le_circleMax ρ z₀ hr₂.le)))
    (Real.log_nonneg ((one_le_div hm₁_pos).mpr (circleMin_le_circleMax ρ z₀ hr₁.le)))
  have hY_eq : Real.log (M₂ / m₁) = x + E := by
    simp only [x, E]
    rw [Real.log_div hM₂_pos.ne' hm₁_pos.ne', Real.log_div hm₂_pos.ne' hM₁_pos.ne',
      Real.log_div hM₂_pos.ne' hm₂_pos.ne', Real.log_div hM₁_pos.ne' hm₁_pos.ne']
    ring
  rw [hY_eq] at hx_le
  by_contra hlt
  push Not at hlt
  have hx_pos : 0 < x := by linarith
  have hsq : x ^ 2 ≤ Aval * (x + E) := by
    have h1 := pow_le_pow_left₀ hx_pos.le hx_le 2
    rwa [Real.sq_sqrt (mul_nonneg hA_nn (by linarith))] at h1
  have hstrict : Aval * (x + E) < x ^ 2 := by nlinarith
  linarith

/-- **Uniform Radial Bi-Lipschitz Equivalence along `ℝ`**: for a compactly supported `k`-Beltrami
solution `ρ` conformal at `∞` satisfying uniform TWB integrability along `ℝ`, there exist
universal constants `0 < c₁ ≤ c₂` such that for every `t ∈ ℝ` and every `z ∈ ℂ`,
`c₁ * ‖z - t‖ ≤ ‖ρ z - ρ t‖ ≤ c₂ * ‖z - t‖`. -/
theorem exists_uniform_radial_biLipschitz {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hTWB : SatisfiesUniformTWB μ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (t : ℝ) (z : ℂ),
        c₁ * ‖z - (t : ℂ)‖ ≤ ‖ρ z - ρ (t : ℂ)‖ ∧
          ‖ρ z - ρ (t : ℂ)‖ ≤ c₂ * ‖z - (t : ℂ)‖ := by
  obtain ⟨M, hM, htwb⟩ := hTWB
  have hk : IsBeltramiCoeff k := hρ.1.1
  have h1k : 0 < 1 - k := sub_pos.mpr hk.lt_one
  set K : ℝ := maximalDilatation k
  set C₀ : ℝ := quasisymConst * K
  set Imax : ℝ := (π * (1 - k))⁻¹ * M
  have hC₀_nn : 0 ≤ C₀ := by
    have hK : 1 ≤ K := one_le_maximalDilatation hk
    have hq : 0 ≤ quasisymConst := quasisymConst_pos.le
    exact mul_nonneg hq (zero_le_one.trans hK)
  have hImax_nn : 0 ≤ Imax := by positivity
  set B : ℝ := Imax + 3 * C₀
  have hB_nn : 0 ≤ B := by linarith
  refine ⟨Real.exp (-B), Real.exp B, Real.exp_pos (-B),
    Real.exp_le_exp.mpr (by linarith), fun t z ↦ ?_⟩
  by_cases hzt : z = (t : ℂ)
  · subst hzt; simp
  set r₁ : ℝ := ‖z - (t : ℂ)‖
  have hr₁ : 0 < r₁ := norm_pos_iff.mpr (sub_ne_zero.mpr hzt)
  have hqs : ∀ r > 0, Real.log (circleMax ρ (t : ℂ) r / circleMin ρ (t : ℂ) r) ≤ C₀ := by
    intro r hr
    have hle := circleMax_le_exp_mul_circleMin hρ.2.1 (t : ℂ) hr
    have hm_pos := circleMin_pos ρ (t : ℂ) hr
    rw [← div_le_iff₀ hm_pos] at hle
    exact (Real.log_le_iff_le_exp (div_pos (lt_of_lt_of_le hm_pos
      (circleMin_le_circleMax ρ (t : ℂ) hr.le)) hm_pos)).mpr hle
  obtain ⟨R₀, hR₀, hinf⟩ := eventually_norm_sub_id_lt hρ.2.2.2.2 zero_lt_one
  have hM₂_lim : ∀ ε > 0, ∃ r₂ ≥ r₁,
      Real.log (circleMax ρ (t : ℂ) r₂ / r₂) < ε ∧
      -ε < Real.log (circleMin ρ (t : ℂ) r₂ / r₂) := by
    intro ε hε
    set η : ℝ := min (1 / 2) (1 - Real.exp (-ε))
    have hη_pos : 0 < η :=
      lt_min (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
    set r₂ : ℝ := max r₁ (max (R₀ + ‖(t : ℂ)‖) ((1 + ‖ρ (t : ℂ) - (t : ℂ)‖) / η + 1))
    have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ (le_max_left _ _)
    have hη_le : (1 + ‖ρ (t : ℂ) - (t : ℂ)‖) / r₂ < η := by
      rw [div_lt_iff₀ hr₂]
      have hge : (1 + ‖ρ (t : ℂ) - (t : ℂ)‖) / η + 1 ≤ r₂ :=
        (le_max_right _ _).trans (le_max_right _ _)
      have : 1 + ‖ρ (t : ℂ) - (t : ℂ)‖ + η ≤ η * r₂ := by
        have h1 := mul_le_mul_of_nonneg_left hge hη_pos.le
        field_simp [hη_pos.ne'] at h1 ⊢
        linarith
      linarith
    have hsphere : ∀ w ∈ Metric.sphere (t : ℂ) r₂,
        (1 - η) * r₂ < ‖ρ w - ρ (t : ℂ)‖ ∧ ‖ρ w - ρ (t : ℂ)‖ < (1 + η) * r₂ := by
      intro w hw
      have hwn : ‖w - (t : ℂ)‖ = r₂ := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
      have hw_norm : R₀ ≤ ‖w‖ := by
        have htri : ‖w - (t : ℂ)‖ - ‖(t : ℂ)‖ ≤ ‖w‖ := by
          have h1 := norm_sub_le w (t : ℂ)
          linarith
        have hge : R₀ + ‖(t : ℂ)‖ ≤ r₂ := (le_max_left _ _).trans (le_max_right _ _)
        linarith
      have hdiff : ‖(ρ w - ρ (t : ℂ)) - (w - (t : ℂ))‖ < η * r₂ := by
        have heq : (ρ w - ρ (t : ℂ)) - (w - (t : ℂ)) = (ρ w - w) - (ρ (t : ℂ) - (t : ℂ)) := by ring
        rw [heq]
        have h1 : ‖(ρ w - w) - (ρ (t : ℂ) - (t : ℂ))‖ < 1 + ‖ρ (t : ℂ) - (t : ℂ)‖ :=
          (norm_sub_le (ρ w - w) (ρ (t : ℂ) - (t : ℂ))).trans_lt
            (by linarith [hinf w hw_norm])
        have h2 : 1 + ‖ρ (t : ℂ) - (t : ℂ)‖ < η * r₂ := (div_lt_iff₀ hr₂).mp hη_le
        linarith
      constructor
      · have htri : ‖w - (t : ℂ)‖ - ‖(ρ w - ρ (t : ℂ)) - (w - (t : ℂ))‖ ≤ ‖ρ w - ρ (t : ℂ)‖ := by
          have h1 := norm_add_le (ρ w - ρ (t : ℂ)) ((w - (t : ℂ)) - (ρ w - ρ (t : ℂ)))
          rw [add_sub_cancel, norm_sub_rev (w - (t : ℂ))] at h1
          linarith
        rw [hwn] at htri
        linarith
      · have htri := norm_add_le (w - (t : ℂ)) ((ρ w - ρ (t : ℂ)) - (w - (t : ℂ)))
        rw [add_sub_cancel, hwn] at htri
        linarith
    obtain ⟨w_max, hw_max_s, hw_max_eq⟩ := exists_mem_sphere_eq_circleMax ρ (t : ℂ) hr₂.le
    obtain ⟨w_min, hw_min_s, hw_min_eq⟩ := exists_mem_sphere_eq_circleMin ρ (t : ℂ) hr₂.le
    have hM2_lt : circleMax ρ (t : ℂ) r₂ / r₂ < Real.exp ε := by
      rw [← hw_max_eq, div_lt_iff₀ hr₂]
      have h1 := (hsphere w_max hw_max_s).2
      have h2 : 1 + η ≤ Real.exp ε := by
        have hηe : η ≤ 1 - Real.exp (-ε) := min_le_right _ _
        have hexp_ge : 1 + ε ≤ Real.exp ε := by linarith [Real.add_one_le_exp ε]
        have hneg : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
        linarith
      nlinarith
    have hm2_gt : Real.exp (-ε) < circleMin ρ (t : ℂ) r₂ / r₂ := by
      rw [← hw_min_eq, lt_div_iff₀ hr₂]
      have h1 := (hsphere w_min hw_min_s).1
      have h2 : Real.exp (-ε) ≤ 1 - η := by linarith [min_le_right (1 / 2) (1 - Real.exp (-ε))]
      nlinarith
    refine ⟨r₂, le_max_left _ _, ?_, ?_⟩
    · rw [Real.log_lt_iff_lt_exp (div_pos (lt_of_lt_of_le (circleMin_pos ρ (t : ℂ) hr₂)
        (circleMin_le_circleMax ρ (t : ℂ) hr₂.le)) hr₂)]
      exact hM2_lt
    · rw [Real.lt_log_iff_exp_lt (div_pos (circleMin_pos ρ (t : ℂ) hr₂) hr₂)]
      exact hm2_gt
  have hupper_log : Real.log (circleMax ρ (t : ℂ) r₁ / r₁) ≤ B := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨r₂, h12, hM2_lt, _⟩ := hM₂_lim ε hε
    have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ h12
    have hlb := twb_vertical_circle_lower_bound hρ (t : ℂ) hr₁ h12
    have hI_le := twbAnnulusIntegral_le_of_twb hk (htwb t).1 (htwb t).2 r₁ r₂
    have hqs1 := hqs r₁ hr₁
    have hm₁_pos := circleMin_pos ρ (t : ℂ) hr₁
    have hM₁_pos := lt_of_lt_of_le hm₁_pos (circleMin_le_circleMax ρ (t : ℂ) hr₁.le)
    have hM₂_pos := lt_of_lt_of_le (circleMin_pos ρ (t : ℂ) hr₂)
      (circleMin_le_circleMax ρ (t : ℂ) hr₂.le)
    rw [Real.log_div hr₂.ne' hr₁.ne', Real.log_div hM₂_pos.ne' hm₁_pos.ne'] at hlb
    rw [Real.log_div hM₁_pos.ne' hm₁_pos.ne'] at hqs1
    rw [Real.log_div hM₂_pos.ne' hr₂.ne'] at hM2_lt
    rw [Real.log_div hM₁_pos.ne' hr₁.ne']
    linarith
  have hlower_log : -B ≤ Real.log (circleMin ρ (t : ℂ) r₁ / r₁) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨r₂, h12, _, hm2_gt⟩ := hM₂_lim ε hε
    have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ h12
    have hub := twb_horizontal_ray_upper_bound hρ (t : ℂ) hr₁ h12
    have hI_le := twbAnnulusIntegral_le_of_twb hk (htwb t).1 (htwb t).2 r₁ r₂
    have hqs1 := hqs r₁ hr₁
    have hqs1_div : Real.log (circleMax ρ (t : ℂ) r₁) - Real.log (circleMin ρ (t : ℂ) r₁) ≤ C₀ := by
      have hm₁_pos := circleMin_pos ρ (t : ℂ) hr₁
      have hM₁_pos := lt_of_lt_of_le hm₁_pos (circleMin_le_circleMax ρ (t : ℂ) hr₁.le)
      rwa [Real.log_div hM₁_pos.ne' hm₁_pos.ne'] at hqs1
    have hqs2 := hqs r₂ hr₂
    have hm₁_pos := circleMin_pos ρ (t : ℂ) hr₁
    have hM₁_pos := lt_of_lt_of_le hm₁_pos (circleMin_le_circleMax ρ (t : ℂ) hr₁.le)
    have hm₂_pos := circleMin_pos ρ (t : ℂ) hr₂
    rw [Real.log_div hm₂_pos.ne' hM₁_pos.ne', Real.log_div hr₂.ne' hr₁.ne'] at hub
    rw [Real.log_div hm₂_pos.ne' hr₂.ne'] at hm2_gt
    rw [Real.log_div hm₁_pos.ne' hr₁.ne']
    linarith
  have hz_s : z ∈ Metric.sphere (t : ℂ) r₁ := by simp [r₁]
  constructor
  · have h1 := Real.exp_le_exp.mpr hlower_log
    rw [Real.exp_log (div_pos (circleMin_pos ρ (t : ℂ) hr₁) hr₁), le_div_iff₀ hr₁] at h1
    exact h1.trans (circleMin_le_of_mem_sphere ρ (t : ℂ) hz_s)
  · have h1 := Real.exp_le_exp.mpr hupper_log
    rw [Real.exp_log (div_pos (lt_of_lt_of_le (circleMin_pos ρ (t : ℂ) hr₁)
      (circleMin_le_circleMax ρ (t : ℂ) hr₁.le)) hr₁), div_le_iff₀ hr₁] at h1
    exact (le_circleMax_of_mem_sphere ρ (t : ℂ) hz_s).trans h1

end AnnulusDistortionTheorems

end Complex
