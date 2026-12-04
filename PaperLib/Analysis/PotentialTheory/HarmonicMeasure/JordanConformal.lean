/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.BoundaryLimits
public import PaperLib.Analysis.PotentialTheory.HarmonicMeasure.Basic
public import TauCeti.Topology.JordanCurve.Length

import PaperLib.Analysis.Complex.DiskSpace.QuasiRadialLimit
import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
import PaperLib.Analysis.Complex.PlanarHarmonicCritical
import PaperLib.Analysis.PotentialTheory.HarmonicMeasure.DiskPoisson
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Poisson
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Connected.LocallyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Jordan.Approach
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Uniqueness
import TauCeti.Analysis.Complex.Poisson.Basic
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.ConstantSpeed
import TauCeti.Topology.EMetricSpace.CurveLength

/-!
# Conformal Invariance and the F. and M. Riesz Theorem on Jordan Domains

This module establishes conformal pushforward identities for Dirichlet harmonic measure on bounded
Jordan domains in `ℂ` and proves the **F. and M. Riesz Theorem** for rectifiable Jordan curves
under standard Lean axioms:

1. **Disk normalization and conformal pushforward**:
   * `PaperLib.Complex.dirichletHarmonicMeasure_ball_zero_eq_unitCircleMeasure`:
     `dirichletHarmonicMeasure (ball (0 : ℂ) 1) 0 = unitCircleMeasure`.
   * `PaperLib.Complex.dirichletHarmonicMeasure_eq_map_unitCircleMeasure_of_continuousOn_closedBall`
     gives the pushforward identity `dirichletHarmonicMeasure Ω a = unitCircleMeasure.map g` for any
     boundary-continuous conformal map `g : closedBall 0 1 → closure Ω` with `g 0 = a`.
   * `PaperLib.Complex.harmonicMeasureOfMap_eq_map_coe_dirichletHarmonicMeasure`:
     agreement of `Complex.harmonicMeasureOfMap φ` on `OnePoint ℂ` with the pushforward of
     `dirichletHarmonicMeasure Ω (φ 0)` for any Riemann map `φ : ball 0 1 → Ω` onto a bounded
     Dirichlet-regular Jordan domain `Ω`.
2. **F. and M. Riesz Theorem for rectifiable Jordan curves**:
   * `PaperLib.Complex.hausdorffMeasure_one_eq_zero_of_dirichletHarmonicMeasure_eq_zero`:
     if `Ω` is a bounded connected Dirichlet-regular open set whose frontier is a rectifiable
     Jordan curve (`μH[1] (frontier Ω) < ∞`), then every `E ⊆ frontier Ω` of zero harmonic
     measure satisfies `μH[1] E = 0`.
   * `PaperLib.Complex.dirichletHarmonicMeasure_pos_of_hausdorffMeasure_one_pos`:
     contrapositive formulation: `0 < μH[1] E → 0 < dirichletHarmonicMeasure Ω a E`.

The proof of the F. and M. Riesz theorem uses the constructive Carathéodory--Poisson--Hardy space
method: the Carathéodory homeomorphism `g` has boundary curve `γ(θ) = g(e^{iθ})` of bounded
variation, Poisson-kernel Fubini symmetry bounds the `L^1` means of rotated difference quotients
by `2 * Var(γ)`, Fatou's lemma places `z ↦ z * deriv g z` in `Complex.DiskHardySpace 1`,
circle-level FTC + `L^1` radial convergence yield absolute continuity `‖γ b - γ a‖ ≤ ∫_a^b ‖G‖`,
and decomposing small open covers of null sets into connected component intervals kills `μH[1]`.

## Main results

* `PaperLib.Complex.dirichletHarmonicMeasure_ball_zero_eq_unitCircleMeasure`
* `PaperLib.Complex.dirichletHarmonicMeasure_eq_map_unitCircleMeasure_of_continuousOn_closedBall`
* `PaperLib.Complex.harmonicMeasureOfMap_eq_map_coe_dirichletHarmonicMeasure`
* `PaperLib.Complex.hausdorffMeasure_one_eq_zero_of_dirichletHarmonicMeasure_eq_zero`
* `PaperLib.Complex.dirichletHarmonicMeasure_pos_of_hausdorffMeasure_one_pos`

## References

* J. B. Garnett and D. E. Marshall, *Harmonic Measure*, Cambridge University Press, 2005,
  DOI: `10.1017/cbo9780511546617`.
* C. Pommerenke, *Boundary Behaviour of Conformal Maps*, Springer, 1992,
  DOI: `10.1007/978-3-662-02770-7`.
-/

public section

open Complex Filter InnerProductSpace MeasureTheory Metric PaperLib.InnerProductSpace Set Topology
open scoped ENNReal NNReal Real OnePoint

namespace PaperLib.Complex

/-! ### Section 1: Disk Normalization, Conformal Pushforward, and Radial Harmonic Measure -/

private lemma aemeasurable_of_continuousOn_sphere {g : ℂ → ℂ}
    (hg : ContinuousOn g (sphere (0 : ℂ) 1)) :
    AEMeasurable g unitCircleMeasure := by
  have hres : unitCircleMeasure.restrict unitCircleSet = unitCircleMeasure :=
    Measure.restrict_eq_self_of_ae_mem ae_mem_unitCircleSet
  rw [← hres, unitCircleSet_def]
  exact (hg.aestronglyMeasurable isClosed_sphere.measurableSet).aemeasurable

/-- At the center `0`, the Dirichlet harmonic measure of the open unit disk `ball (0 : ℂ) 1`
coincides with the normalized arc-length measure `Complex.unitCircleMeasure`. -/
theorem dirichletHarmonicMeasure_ball_zero_eq_unitCircleMeasure :
    dirichletHarmonicMeasure (ball (0 : ℂ) 1) 0 = unitCircleMeasure := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  have h1 := integral_dirichletHarmonicMeasure_ball_center_eq_circleAverage
    (c := (0 : ℂ)) (R := (1 : ℝ)) zero_lt_one f.continuous.continuousOn
  calc ∫ x : ℂ, f x ∂dirichletHarmonicMeasure (ball (0 : ℂ) 1) 0
      = ∫ z : ℂ, f.toContinuousMap z ∂dirichletHarmonicMeasure (ball (0 : ℂ) 1) 0 := rfl
    _ = Real.circleAverage (⇑f.toContinuousMap) 0 1 := h1
    _ = (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi),
          f (unitCircleParam θ) := by
        rw [Real.circleAverage_def]
        congr 1
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [unitCircleParam_eq_circleMap]
        rfl
    _ = ∫ x : ℂ, f x ∂unitCircleMeasure := (integral_unitCircleMeasure_eq (⇑f)).symm

/-- **Conformal pushforward of Dirichlet harmonic measure.** Let `Ω ⊂ ℂ` be a bounded
Dirichlet-regular open set, `a ∈ Ω`, and `g : ℂ → ℂ` be continuous on `closedBall 0 1` and
holomorphic on `ball 0 1` with `g 0 = a`, `MapsTo g (ball 0 1) Ω`, and
`MapsTo g (sphere 0 1) (frontier Ω)`. Then
`dirichletHarmonicMeasure Ω a = unitCircleMeasure.map g`. -/
theorem dirichletHarmonicMeasure_eq_map_unitCircleMeasure_of_continuousOn_closedBall
    {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩreg : IsDirichletRegular Ω)
    {a : ℂ} (ha : a ∈ Ω) {g : ℂ → ℂ} (hgc : ContinuousOn g (closedBall 0 1))
    (hgd : DifferentiableOn ℂ g (ball 0 1)) (hg_map : MapsTo g (ball 0 1) Ω)
    (hg_fr : MapsTo g (sphere 0 1) (frontier Ω)) (hg0 : g 0 = a) :
    dirichletHarmonicMeasure Ω a = unitCircleMeasure.map g := by
  have hg_ae : AEMeasurable g unitCircleMeasure :=
    aemeasurable_of_continuousOn_sphere (hgc.mono sphere_subset_closedBall)
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have : IsProbabilityMeasure (unitCircleMeasure.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg_ae).mpr inferInstance
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  obtain ⟨u, hu, huc, huf, hua⟩ :=
    exists_harmonicOnNhd_eq_integral_dirichletHarmonicMeasure hΩo hΩb hΩreg
      f.continuous.continuousOn
  have hug_harm : HarmonicOnNhd (u ∘ g) (ball (0 : ℂ) 1) :=
    harmonicOnNhd_comp_differentiableOn isOpen_ball hgd hg_map hu
  have hug_maps : MapsTo g (closedBall (0 : ℂ) 1) (closure Ω) := by
    intro z hz
    rw [← ball_union_sphere] at hz
    rcases hz with hzb | hzs
    · exact subset_closure (hg_map hzb)
    · exact frontier_subset_closure (hg_fr hzs)
  have hug_cont : ContinuousOn (u ∘ g) (closure (ball (0 : ℂ) 1)) := by
    rw [closure_ball 0 one_ne_zero]
    exact huc.comp hgc hug_maps
  have hrep_ball : ∫ z, (u ∘ g) z ∂unitCircleMeasure = (u ∘ g) 0 := by
    rw [← dirichletHarmonicMeasure_ball_zero_eq_unitCircleMeasure]
    exact integral_dirichletHarmonicMeasure_eq_of_harmonicOnNhd isOpen_ball isBounded_ball
      (isDirichletRegular_ball 0 1) hug_harm hug_cont (mem_ball_self zero_lt_one)
  have hae : (fun z ↦ f (g z)) =ᵐ[unitCircleMeasure] (u ∘ g) := by
    filter_upwards [ae_mem_unitCircleSet] with z hz
    rw [mem_unitCircleSet_iff, ← mem_sphere_zero_iff_norm] at hz
    exact (huf (hg_fr hz)).symm
  calc ∫ x : ℂ, f x ∂dirichletHarmonicMeasure Ω a
      = ∫ z : ℂ, f.toContinuousMap z ∂dirichletHarmonicMeasure Ω a := rfl
    _ = u a := (hua a ha).symm
    _ = (u ∘ g) 0 := by rw [Function.comp_apply, hg0]
    _ = ∫ z, (u ∘ g) z ∂unitCircleMeasure := hrep_ball.symm
    _ = ∫ z, f (g z) ∂unitCircleMeasure := integral_congr_ae hae.symm
    _ = ∫ x, f x ∂unitCircleMeasure.map g :=
        (MeasureTheory.integral_map hg_ae f.continuous.aestronglyMeasurable).symm

private lemma mapsTo_frontier_of_homeomorph_closedBall {Ω : Set ℂ} (hΩo : IsOpen Ω)
    {g : ℂ → ℂ} (hgbij : BijOn g (ball 0 1) Ω) (e : closedBall (0 : ℂ) 1 ≃ₜ closure Ω)
    (he : ∀ z : closedBall (0 : ℂ) 1, (e z : ℂ) = g z) :
    MapsTo g (sphere 0 1) (frontier Ω) := by
  intro ξ hξ
  have hξcl : ξ ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hξ
  have he_mem : (e ⟨ξ, hξcl⟩ : ℂ) ∈ closure Ω := (e ⟨ξ, hξcl⟩).2
  rw [he ⟨ξ, hξcl⟩] at he_mem
  refine ⟨he_mem, fun hmem_int ↦ ?_⟩
  rw [hΩo.interior_eq] at hmem_int
  obtain ⟨w, hw_ball, hgw⟩ := hgbij.surjOn hmem_int
  have hwcl : w ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hw_ball
  have he_eq : e ⟨w, hwcl⟩ = e ⟨ξ, hξcl⟩ := Subtype.ext (by simp only [he, hgw])
  have hinj := e.injective he_eq
  have hwξ : w = ξ := congrArg Subtype.val hinj
  rw [hwξ] at hw_ball
  exact (mem_ball_zero_iff.mp hw_ball).ne (mem_sphere_zero_iff_norm.mp hξ)

/-- **Agreement with radial conformal harmonic measure on bounded Dirichlet-regular Jordan
domains.** Let `Ω ⊂ ℂ` be a bounded connected Dirichlet-regular open set whose frontier is a
Jordan curve. For every conformal bijection `φ : ball 0 1 → Ω`, `Complex.harmonicMeasureOfMap φ`
equals the pushforward of `dirichletHarmonicMeasure Ω (φ 0)` along `(↑) : ℂ → OnePoint ℂ`. -/
theorem harmonicMeasureOfMap_eq_map_coe_dirichletHarmonicMeasure {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω) (hΩreg : IsDirichletRegular Ω)
    (hΩJ : TauCeti.IsJordanCurve (frontier Ω)) {φ : ℂ → ℂ}
    (hφd : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hφbij : BijOn φ (ball (0 : ℂ) 1) Ω) :
    harmonicMeasureOfMap φ =
      (dirichletHarmonicMeasure Ω (φ 0)).map ((↑) : ℂ → OnePoint ℂ) := by
  have ha : φ 0 ∈ Ω := hφbij.mapsTo (mem_ball_self zero_lt_one)
  obtain ⟨g, hgc, hgd, hgbij, hg0, e, he⟩ :=
    TauCeti.exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier_of_mem
      hΩo hΩc hΩb hΩJ ha
  have hg_fr : MapsTo g (sphere 0 1) (frontier Ω) :=
    mapsTo_frontier_of_homeomorph_closedBall hΩo hgbij e he
  have hdhm : dirichletHarmonicMeasure Ω (φ 0) = unitCircleMeasure.map g :=
    dirichletHarmonicMeasure_eq_map_unitCircleMeasure_of_continuousOn_closedBall
      hΩo hΩb hΩreg ha hgc hgd hgbij.mapsTo hg_fr hg0
  have hφ_img : φ '' ball (0 : ℂ) 1 = Ω := hφbij.image_eq
  have hg_img : g '' ball (0 : ℂ) 1 = Ω := hgbij.image_eq
  let φinv : ℂ → ℂ := Function.invFunOn φ (ball 0 1)
  let ginv : ℂ → ℂ := Function.invFunOn g (ball 0 1)
  have hφinv_d : DifferentiableOn ℂ φinv Ω := by
    simpa only [hφ_img] using DifferentiableOn.invFunOn hφd isOpen_ball hφbij.injOn
  have hginv_d : DifferentiableOn ℂ ginv Ω := by
    simpa only [hg_img] using DifferentiableOn.invFunOn hgd isOpen_ball hgbij.injOn
  have hφinv_img : φinv '' Ω = ball (0 : ℂ) 1 := by
    ext z
    simp only [mem_image, φinv]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hφbij.surjOn.mapsTo_invFunOn (hφ_img ▸ hw)
    · intro hz
      refine ⟨φ z, hφbij.mapsTo hz, hφbij.injOn.leftInvOn_invFunOn hz⟩
  have hginv_img : ginv '' Ω = ball (0 : ℂ) 1 := by
    ext z
    simp only [mem_image, ginv]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hgbij.surjOn.mapsTo_invFunOn (hg_img ▸ hw)
    · intro hz
      refine ⟨g z, hgbij.mapsTo hz, hgbij.injOn.leftInvOn_invFunOn hz⟩
  have hφinv_inj : InjOn φinv Ω := hφbij.surjOn.invOn_invFunOn.2.injOn
  have hginv_inj : InjOn ginv Ω := hgbij.surjOn.invOn_invFunOn.2.injOn
  have hφinv_0 : φinv (φ 0) = 0 := hφbij.injOn.leftInvOn_invFunOn (mem_ball_self zero_lt_one)
  have hginv_0 : ginv (φ 0) = 0 := by
    rw [← hg0]
    exact hgbij.injOn.leftInvOn_invFunOn (mem_ball_self zero_lt_one)
  obtain ⟨u, hu_eq⟩ := TauCeti.exists_eqOn_const_mul_of_image_eq_ball_of_apply_eq_zero
    hΩo hφinv_d hginv_d hφinv_inj hginv_inj hφinv_img hginv_img ha hφinv_0 hginv_0
  have hφg : EqOn φ (fun z ↦ g ((u : ℂ) * z)) (ball (0 : ℂ) 1) := by
    intro z hz
    have hw_mem : φ z ∈ Ω := hφbij.mapsTo hz
    have h1 : ginv (φ z) = (u : ℂ) * φinv (φ z) := hu_eq hw_mem
    have hφ_left : φinv (φ z) = z := hφbij.injOn.leftInvOn_invFunOn hz
    have h2 : g (ginv (φ z)) = φ z := Function.invFunOn_eq (hgbij.surjOn hw_mem)
    rw [hφ_left] at h1
    calc φ z = g (ginv (φ z)) := h2.symm
      _ = g ((u : ℂ) * z) := congrArg g h1
  have hhm_eq : harmonicMeasureOfMap φ = harmonicMeasureOfMap g :=
    harmonicMeasureOfMap_eq_of_eqOn_const_mul hgd.continuousOn hφg
  have hae_lim : (fun ξ : ℂ ↦
      @ite _ (ξ ∈ unitCircleSet) (Classical.propDecidable _)
        (radialLimit (fun z ↦ (g z : OnePoint ℂ)) ξ) ∞) =ᵐ[unitCircleMeasure]
      fun ξ ↦ (g ξ : OnePoint ℂ) := by
    filter_upwards [ae_mem_unitCircleSet] with ξ hξ
    simp only [hξ, ↓reduceIte]
    have hξ_norm : ‖ξ‖ = 1 := mem_unitCircleSet_iff.mp hξ
    have hξ_cb : ξ ∈ closedBall (0 : ℂ) 1 := by simp [hξ_norm]
    have hrad : HasRadialLimitAt (fun z ↦ (g z : OnePoint ℂ)) ξ (g ξ : OnePoint ℂ) := by
      rw [hasRadialLimitAt_iff]
      refine OnePoint.continuous_coe.continuousAt.tendsto.comp ?_
      have hcont_at : ContinuousWithinAt g (closedBall 0 1) ξ := hgc ξ hξ_cb
      refine hcont_at.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · simpa using ((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul_const ξ
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le, hξ_norm, mul_one]
        exact hr.2.le
    exact hrad.radialLimit_eq
  rw [hhm_eq, hdhm, harmonicMeasureOfMap_def, Measure.map_congr hae_lim]
  have hg_ae : AEMeasurable g unitCircleMeasure :=
    aemeasurable_of_continuousOn_sphere (hgc.mono sphere_subset_closedBall)
  refine Measure.ext fun s hs ↦ ?_
  have hs' : MeasurableSet (((↑) : ℂ → OnePoint ℂ) ⁻¹' s) :=
    OnePoint.continuous_coe.measurable hs
  have hcomp_ae : AEMeasurable (fun ξ : ℂ ↦ (g ξ : OnePoint ℂ)) unitCircleMeasure :=
    OnePoint.continuous_coe.measurable.comp_aemeasurable hg_ae
  rw [Measure.map_apply_of_aemeasurable hcomp_ae hs,
    Measure.map_apply OnePoint.continuous_coe.measurable hs,
    Measure.map_apply_of_aemeasurable hg_ae hs']
  rfl

/-! ### Section 2: Constructive F. and M. Riesz Theorem for Rectifiable Jordan Curves -/

private lemma unitCircleParam_add_two_pi (θ : ℝ) :
    unitCircleParam (θ + 2 * Real.pi) = unitCircleParam θ := by
  rw [unitCircleParam_def, unitCircleParam_def, Complex.ofReal_add, mul_add, Complex.exp_add,
    show I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * I by push_cast; ring,
    Complex.exp_two_pi_mul_I, mul_one]

private lemma poissonKernel_unitCircle_swap (r : ℝ) (θ φ : ℝ) :
    poissonKernel 0 ((r : ℂ) * unitCircleParam θ) (circleMap 0 1 φ) =
      poissonKernel 0 ((r : ℂ) * unitCircleParam φ) (circleMap 0 1 θ) := by
  simp only [poissonKernel_def, sub_zero, ← unitCircleParam_eq_circleMap]
  have hnum : ‖unitCircleParam φ‖ ^ 2 - ‖(r : ℂ) * unitCircleParam θ‖ ^ 2 =
      ‖unitCircleParam θ‖ ^ 2 - ‖(r : ℂ) * unitCircleParam φ‖ ^ 2 := by
    simp [norm_unitCircleParam]
  have hden : ‖unitCircleParam φ - (r : ℂ) * unitCircleParam θ‖ =
      ‖unitCircleParam θ - (r : ℂ) * unitCircleParam φ‖ := by
    have hmul :
        unitCircleParam (φ + θ) * star (unitCircleParam φ - (r : ℂ) * unitCircleParam θ) =
          unitCircleParam θ - (r : ℂ) * unitCircleParam φ := by
      rw [star_sub, star_mul, star_unitCircleParam, star_unitCircleParam,
        Complex.star_def, Complex.conj_ofReal]
      simp only [unitCircleParam_def, Complex.ofReal_add, Complex.ofReal_neg, mul_add, mul_neg]
      rw [mul_sub, ← Complex.exp_add, mul_comm (Complex.exp _) (r : ℂ),
        mul_left_comm _ (r : ℂ), ← Complex.exp_add]
      congr 2
      · ring
      · ring_nf
    have hnorm := congrArg norm hmul
    rw [norm_mul, norm_unitCircleParam, one_mul, norm_star] at hnorm
    exact hnorm
  rw [hnum, hden]

private lemma deriv_diffQuotient_tendsto {g : ℂ → ℂ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    Tendsto
      (fun k : ℕ ↦
        (g (Complex.exp (I * (((2 * Real.pi / ((k : ℝ) + 1) : ℝ) : ℂ))) * z) - g z) /
          (((2 * Real.pi / ((k : ℝ) + 1) : ℝ) : ℂ)))
      atTop (𝓝 (deriv g z * (I * z))) := by
  have hg_at : HasDerivAt g (deriv g z) (Complex.exp (I * 0) * z) := by
    simpa using (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hlin : HasDerivAt (fun w : ℂ ↦ I * w) I 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul I)
  have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (I * w)) I 0 := by
    simpa using hlin.cexp
  have hmul : HasDerivAt (fun w : ℂ ↦ Complex.exp (I * w) * z) (I * z) 0 := by
    simpa using hexp.mul_const z
  have hcomp : HasDerivAt (fun w : ℂ ↦ g (Complex.exp (I * w) * z)) (deriv g z * (I * z)) 0 :=
    hg_at.comp 0 hmul
  have hslope := (hasDerivAt_iff_tendsto_slope).mp hcomp
  have hseq_tend : Tendsto (fun k : ℕ ↦ ((2 * Real.pi / ((k : ℝ) + 1) : ℝ) : ℂ))
      atTop (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun k ↦ ?_⟩
    · have hreal : Tendsto (fun k : ℕ ↦ 2 * Real.pi / ((k : ℝ) + 1)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := 2 * Real.pi)).div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp hreal
    · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero]
      positivity
  have hcomp_slope := hslope.comp hseq_tend
  refine hcomp_slope.congr (fun k ↦ ?_)
  simp [slope_def_field, div_eq_inv_mul]

private lemma eVariationOn_Icc_four_pi_le (g : ℂ → ℂ) :
    eVariationOn (fun θ ↦ g (unitCircleParam θ)) (Icc 0 (4 * Real.pi)) =
      2 * eVariationOn (fun θ ↦ g (unitCircleParam θ)) (Icc 0 (2 * Real.pi)) := by
  let γ : ℝ → ℂ := fun θ ↦ g (unitCircleParam θ)
  have h1 : Icc (0 : ℝ) (4 * Real.pi) = Icc 0 (2 * Real.pi) ∪ Icc (2 * Real.pi) (4 * Real.pi) := by
    ext t; simp only [mem_Icc, mem_union]; constructor
    · intro ht
      rcases le_or_gt t (2 * Real.pi) with h | h
      · exact Or.inl ⟨ht.1, h⟩
      · exact Or.inr ⟨h.le, ht.2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans (by linarith [Real.pi_pos])⟩
      · exact ⟨(by linarith [Real.pi_pos] : 0 ≤ 2 * Real.pi).trans h1, h2⟩
  have hshift : eVariationOn γ (Icc (2 * Real.pi) (4 * Real.pi)) =
      eVariationOn γ (Icc 0 (2 * Real.pi)) := by
    have himg : (fun t : ℝ ↦ t + 2 * Real.pi) '' Icc 0 (2 * Real.pi) =
        Icc (2 * Real.pi) (4 * Real.pi) := by
      ext t; simp only [mem_image, mem_Icc]; constructor
      · rintro ⟨s, hs, rfl⟩; exact ⟨by linarith, by linarith⟩
      · intro ht; exact ⟨t - 2 * Real.pi, ⟨by linarith, by linarith⟩, by ring⟩
    have hm : MonotoneOn (fun t : ℝ ↦ t + 2 * Real.pi) (Icc 0 (2 * Real.pi)) :=
      fun _ _ _ _ h ↦ by dsimp; linarith
    rw [← himg, ← eVariationOn.comp_eq_of_monotoneOn γ (fun t ↦ t + 2 * Real.pi) hm]
    refine eVariationOn.eq_of_eqOn fun t _ ↦ ?_
    simp [γ, unitCircleParam_add_two_pi]
  rw [h1, eVariationOn.union γ (isGreatest_Icc Real.two_pi_pos.le)
    (isLeast_Icc (by linarith [Real.pi_pos])), hshift]
  exact (two_mul _).symm

private lemma riesz_bound_radialMean_deriv {g : ℂ → ℂ}
    (hgc : ContinuousOn g (closedBall 0 1)) (hgd : DifferentiableOn ℂ g (ball 0 1))
    (hbv : BoundedVariationOn (fun θ ↦ g (unitCircleParam θ)) (Icc 0 (2 * Real.pi))) :
    DiskHardySpace.SatisfiesHardyBound 1 (fun z ↦ z * deriv g z) := by
  let γ : ℝ → ℂ := fun θ ↦ g (unitCircleParam θ)
  let V : ℝ := (eVariationOn γ (Icc 0 (2 * Real.pi))).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨V / Real.pi, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · rw [DiskHardySpace.radialMean_eq_intervalIntegral]
    simp only [Complex.ofReal_zero, zero_mul, norm_zero, Real.rpow_one,
      intervalIntegral.integral_zero, mul_zero]
    exact div_nonneg hV_nn Real.pi_pos.le
  · have hk_bound : ∀ k : ℕ,
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖(g (Complex.exp (I * (((2 * Real.pi / ((k : ℝ) + 1) : ℝ) : ℂ))) *
              ((r : ℂ) * unitCircleParam θ)) -
            g ((r : ℂ) * unitCircleParam θ)) /
            (((2 * Real.pi / ((k : ℝ) + 1) : ℝ) : ℂ))‖ ≤ 2 * V := by
      intro k
      set n : ℕ := k + 1
      set h : ℝ := 2 * Real.pi / (n : ℝ)
      have hn_pos : (0 : ℝ) < n := by positivity
      have hh_pos : 0 < h := div_pos Real.two_pi_pos hn_pos
      have hh_le : h ≤ 2 * Real.pi := by
        simpa [h] using div_le_self Real.two_pi_pos.le (by exact_mod_cast Nat.succ_pos k)
      set wh : ℂ := Complex.exp (I * (h : ℂ))
      have hwh_norm : ‖wh‖ = 1 := by
        dsimp only [wh]
        rw [show I * (h : ℂ) = ((h : ℝ) : ℂ) * I by ring, Complex.norm_exp_ofReal_mul_I]
      let Δ : ℂ → ℂ := fun z ↦ (g (wh * z) - g z) / (h : ℂ)
      have hΔ_diff : DiffContOnCl ℂ Δ (ball 0 1) := by
        refine ⟨?_, ?_⟩
        · refine (((hgd.comp (differentiableOn_const wh |>.mul differentiableOn_id)
            fun z hz ↦ by
              simpa [mem_ball_zero_iff, norm_mul, hwh_norm] using mem_ball_zero_iff.mp hz).sub
            hgd).div_const (h : ℂ))
        · rw [closure_ball 0 one_ne_zero]
          refine (((hgc.comp (continuous_const.mul continuous_id).continuousOn
            fun z hz ↦ by
              simpa [mem_closedBall_zero_iff, norm_mul, hwh_norm] using
                mem_closedBall_zero_iff.mp hz).sub
            hgc).div_const (h : ℂ))
      have hΔ_cont_circle : Continuous (fun φ : ℝ ↦ Δ (circleMap 0 1 φ)) := by
        have hmaps : MapsTo (circleMap (0 : ℂ) 1) univ (closedBall (0 : ℂ) 1) := fun φ _ ↦ by
          rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_one]
        exact hΔ_diff.continuousOn.comp_continuous (continuous_circleMap 0 1) fun φ ↦
          closure_ball (0 : ℂ) one_ne_zero ▸ hmaps (mem_univ φ)
      have hΔ_pt : ∀ θ : ℝ, ‖Δ ((r : ℂ) * unitCircleParam θ)‖ ≤
          (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
            poissonKernel 0 ((r : ℂ) * unitCircleParam θ) (circleMap 0 1 φ) *
              ‖Δ (circleMap 0 1 φ)‖ := fun θ ↦ by
        set z : ℂ := (r : ℂ) * unitCircleParam θ
        have hz_ball : z ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr_pos.le,
            norm_unitCircleParam, mul_one]
          exact hr.2
        have havg := hΔ_diff.circleAverage_poissonKernel_smul hz_ball
        rw [← havg, Real.circleAverage_def, norm_smul, Real.norm_of_nonneg
          (inv_nonneg.mpr Real.two_pi_pos.le)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.two_pi_pos.le)
        refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans_eq ?_
        refine intervalIntegral.integral_congr fun φ _ ↦ ?_
        change ‖poissonKernel 0 z (circleMap 0 1 φ) • Δ (circleMap 0 1 φ)‖ = _
        rw [norm_smul, Real.norm_of_nonneg]
        refine TauCeti.poissonKernel_nonneg ?_
        rw [sub_zero, sub_zero, norm_circleMap_zero, abs_one]
        exact (mem_ball_zero_iff.mp hz_ball).le
      have hint_LHS : IntervalIntegrable (fun θ : ℝ ↦ ‖Δ ((r : ℂ) * unitCircleParam θ)‖)
          volume 0 (2 * Real.pi) := by
        have hcont : Continuous (fun θ : ℝ ↦ ‖Δ ((r : ℂ) * unitCircleParam θ)‖) := by
          refine Continuous.norm ?_
          have hm : MapsTo (fun θ : ℝ ↦ (r : ℂ) * unitCircleParam θ) univ (ball (0 : ℂ) 1) :=
            fun θ _ ↦ by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr_pos.le,
                norm_unitCircleParam, mul_one]
              exact hr.2
          exact (hΔ_diff.differentiableOn.continuousOn.comp_continuous
            (continuous_const.mul continuous_unitCircleParam) fun θ ↦ hm (mem_univ θ))
        exact hcont.intervalIntegrable _ _
      have hK_cont : Continuous (fun p : ℝ × ℝ ↦
          poissonKernel 0 ((r : ℂ) * unitCircleParam p.1) (circleMap 0 1 p.2) *
            ‖Δ (circleMap 0 1 p.2)‖) := by
        refine Continuous.mul ?_ (hΔ_cont_circle.norm.comp continuous_snd)
        simp only [poissonKernel_def, sub_zero]
        refine Continuous.div ?_ ?_ fun p ↦ ?_
        · refine (((continuous_circleMap 0 1).comp continuous_snd).norm.pow 2).sub ?_
          exact ((continuous_const.mul
            (continuous_unitCircleParam.comp continuous_fst)).norm.pow 2)
        · exact (((((continuous_circleMap 0 1).comp continuous_snd).sub
            (continuous_const.mul (continuous_unitCircleParam.comp continuous_fst))).norm.pow 2))
        · have hne : ‖circleMap 0 1 p.2 - (r : ℂ) * unitCircleParam p.1‖ ≠ 0 := by
            have hge : 1 - r ≤ ‖circleMap 0 1 p.2 - (r : ℂ) * unitCircleParam p.1‖ := by
              have h1 := norm_sub_norm_le (circleMap (0 : ℂ) 1 p.2) ((r : ℂ) * unitCircleParam p.1)
              rw [norm_circleMap_zero, abs_one, norm_mul, Complex.norm_of_nonneg hr_pos.le,
                norm_unitCircleParam, mul_one] at h1
              exact h1
            exact (sub_pos.mpr hr.2 |>.trans_le hge).ne'
          exact pow_ne_zero 2 hne
      -- Integrability of the outer integral via uniform bound on a finite product measure
      have hfin_uIoc : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) (2 * Real.pi))) :=
        ⟨by rw [Measure.restrict_apply_univ, uIoc_of_le Real.two_pi_pos.le, Real.volume_Ioc]
            exact ENNReal.ofReal_lt_top⟩
      obtain ⟨MΔ, hMΔ⟩ := isCompact_sphere (0 : ℂ) 1 |>.exists_bound_of_continuousOn
        (hΔ_diff.continuousOn.mono (by
          rw [closure_ball 0 one_ne_zero]; exact sphere_subset_closedBall))
      have hprod_int : Integrable (Function.uncurry fun θ φ : ℝ ↦
          poissonKernel 0 ((r : ℂ) * unitCircleParam θ) (circleMap 0 1 φ) *
            ‖Δ (circleMap 0 1 φ)‖)
          ((volume.restrict (uIoc 0 (2 * Real.pi))).prod
            (volume.restrict (uIoc 0 (2 * Real.pi)))) := by
        refine (integrable_const (((1 - r ^ 2) / (1 - r) ^ 2) * MΔ)).mono'
          hK_cont.aestronglyMeasurable (ae_of_all _ fun ⟨θ, φ⟩ ↦ ?_)
        have hK_nn : 0 ≤ poissonKernel 0 ((r : ℂ) * unitCircleParam θ) (circleMap 0 1 φ) := by
          refine TauCeti.poissonKernel_nonneg ?_
          rw [sub_zero, sub_zero, norm_circleMap_zero, abs_one, norm_mul,
            Complex.norm_of_nonneg hr_pos.le, norm_unitCircleParam, mul_one]
          exact hr.2.le
        have hK_le : poissonKernel 0 ((r : ℂ) * unitCircleParam θ) (circleMap 0 1 φ) ≤
            (1 - r ^ 2) / (1 - r) ^ 2 := by
          have h1 : 1 - r ≤ dist ((r : ℂ) * unitCircleParam θ) (circleMap 0 1 φ) := by
            rw [dist_eq_norm, norm_sub_rev]
            have h0 := norm_sub_norm_le (circleMap (0 : ℂ) 1 φ) ((r : ℂ) * unitCircleParam θ)
            rwa [norm_circleMap_zero, abs_one, norm_mul, Complex.norm_of_nonneg hr_pos.le,
              norm_unitCircleParam, mul_one] at h0
          have hpk := TauCeti.poissonKernel_le_of_le_dist (sub_pos.mpr hr.2)
            (w := (r : ℂ) * unitCircleParam θ) (y := circleMap 0 1 φ) (c := 0) (R := 1)
            (by rw [abs_one, mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hr_pos.le,
              norm_unitCircleParam, mul_one]; exact hr.2.le)
            (by rw [abs_one, mem_sphere_zero_iff_norm, norm_circleMap_zero, abs_one]) h1
          rwa [one_pow, sub_zero, norm_mul, Complex.norm_of_nonneg hr_pos.le,
            norm_unitCircleParam, mul_one] at hpk
        have hΔ_le : ‖Δ (circleMap 0 1 φ)‖ ≤ MΔ :=
          hMΔ (circleMap 0 1 φ) (by rw [mem_sphere_zero_iff_norm, norm_circleMap_zero, abs_one])
        rw [Function.uncurry_apply_pair, Real.norm_of_nonneg (mul_nonneg hK_nn (norm_nonneg _))]
        have hnonneg : 0 ≤ (1 - r ^ 2) / (1 - r) ^ 2 :=
          div_nonneg (by nlinarith [hr.1, hr.2]) (sq_nonneg _)
        exact mul_le_mul hK_le hΔ_le (norm_nonneg _) hnonneg
      -- Bound `(∫ θ, ‖Δ (r e^{iθ})‖)` via `hprod_int`
      have hswap_raw := intervalIntegral_integral_swap hprod_int
      have hswap : ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..(2 * Real.pi),
            poissonKernel 0 ((r : ℂ) * unitCircleParam θ) (circleMap 0 1 φ) *
              ‖Δ (circleMap 0 1 φ)‖ =
          ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..(2 * Real.pi),
            poissonKernel 0 ((r : ℂ) * unitCircleParam θ) (circleMap 0 1 φ) *
              ‖Δ (circleMap 0 1 φ)‖ := by
        simpa only [intervalIntegral.integral_of_le Real.two_pi_pos.le,
          uIoc_of_le Real.two_pi_pos.le] using hswap_raw
      have houter_int : IntervalIntegrable (fun θ : ℝ ↦ (2 * Real.pi)⁻¹ *
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            poissonKernel 0 ((r : ℂ) * unitCircleParam θ) (circleMap 0 1 φ) *
              ‖Δ (circleMap 0 1 φ)‖) volume 0 (2 * Real.pi) := by
        have h1 := ((hprod_int.integral_prod_left).const_mul (2 * Real.pi)⁻¹)
        rw [uIoc_of_le Real.two_pi_pos.le] at h1
        refine (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr ?_
        dsimp only [IntegrableOn]
        simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
        simpa only [Function.uncurry_apply_pair] using h1
      have hstep1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Δ ((r : ℂ) * unitCircleParam θ)‖ ≤
          ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖Δ (circleMap 0 1 φ)‖ := by
        calc ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Δ ((r : ℂ) * unitCircleParam θ)‖
            ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (2 * Real.pi)⁻¹ *
                ∫ φ in (0 : ℝ)..(2 * Real.pi),
                  poissonKernel 0 ((r : ℂ) * unitCircleParam θ) (circleMap 0 1 φ) *
                    ‖Δ (circleMap 0 1 φ)‖ :=
              intervalIntegral.integral_mono Real.two_pi_pos.le hint_LHS houter_int hΔ_pt
          _ = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
                ∫ φ in (0 : ℝ)..(2 * Real.pi),
                  poissonKernel 0 ((r : ℂ) * unitCircleParam θ) (circleMap 0 1 φ) *
                    ‖Δ (circleMap 0 1 φ)‖ := intervalIntegral.integral_const_mul _ _
          _ = (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
                ∫ θ in (0 : ℝ)..(2 * Real.pi),
                  poissonKernel 0 ((r : ℂ) * unitCircleParam θ) (circleMap 0 1 φ) *
                    ‖Δ (circleMap 0 1 φ)‖ := by rw [hswap]
          _ = ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖Δ (circleMap 0 1 φ)‖ := by
              rw [← intervalIntegral.integral_const_mul]
              refine intervalIntegral.integral_congr fun φ _ ↦ ?_
              rw [intervalIntegral.integral_mul_const]
              have havg1 : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
                  poissonKernel 0 ((r : ℂ) * unitCircleParam θ) (circleMap 0 1 φ) = 1 := by
                have hca := TauCeti.circleAverage_poissonKernel (c := (0 : ℂ)) (R := (1 : ℝ))
                  (w := (r : ℂ) * unitCircleParam φ) (by
                    rw [abs_one, mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr_pos.le,
                      norm_unitCircleParam, mul_one]
                    exact hr.2)
                rw [Real.circleAverage_def, smul_eq_mul] at hca
                calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
                      poissonKernel 0 ((r : ℂ) * unitCircleParam θ) (circleMap 0 1 φ)
                    = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
                        poissonKernel 0 ((r : ℂ) * unitCircleParam φ) (circleMap 0 1 θ) := by
                      congr 1
                      exact intervalIntegral.integral_congr fun θ _ ↦
                        poissonKernel_unitCircle_swap r θ φ
                  _ = 1 := hca
              calc (2 * Real.pi)⁻¹ *
                    ((∫ θ in (0 : ℝ)..(2 * Real.pi),
                        poissonKernel 0 ((r : ℂ) * unitCircleParam θ) (circleMap 0 1 φ)) *
                      ‖Δ (circleMap 0 1 φ)‖)
                  = ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
                        poissonKernel 0 ((r : ℂ) * unitCircleParam θ) (circleMap 0 1 φ)) *
                      ‖Δ (circleMap 0 1 φ)‖ := by ring
                _ = ‖Δ (circleMap 0 1 φ)‖ := by rw [havg1, one_mul]
      -- Bound `∫ φ in 0..2π, ‖Δ (circleMap 0 1 φ)‖` by `2 * V`
      have hstep2 : ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖Δ (circleMap 0 1 φ)‖ ≤ 2 * V := by
        have hΔ_eq : ∀ φ : ℝ, ‖Δ (circleMap 0 1 φ)‖ = h⁻¹ * ‖γ (φ + h) - γ φ‖ := fun φ ↦ by
          have hmul : wh * circleMap 0 1 φ = unitCircleParam (φ + h) := by
            rw [← unitCircleParam_eq_circleMap, unitCircleParam_def, unitCircleParam_def,
              Complex.ofReal_add, mul_add, Complex.exp_add]
            dsimp [wh]; ring
          simp only [Δ, γ, norm_div, Complex.norm_of_nonneg hh_pos.le, hmul,
            unitCircleParam_eq_circleMap]
          rw [div_eq_inv_mul]
        simp_rw [hΔ_eq, intervalIntegral.integral_const_mul]
        rw [inv_mul_le_iff₀ hh_pos]
        have hsplit : ∑ j ∈ Finset.range n,
            ∫ φ in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), ‖γ (φ + h) - γ φ‖ =
            ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖γ (φ + h) - γ φ‖ := by
          have hadj := intervalIntegral.sum_integral_adjacent_intervals (n := n) (μ := volume)
            (f := fun φ : ℝ ↦ ‖γ (φ + h) - γ φ‖) (a := fun j : ℕ ↦ (j : ℝ) * h)
            fun j _ ↦ ?_
          · convert hadj using 1
            simp [h, mul_div_cancel₀ _ hn_pos.ne']
          · have hgc_norm : Continuous (fun φ : ℝ ↦ ‖γ (φ + h) - γ φ‖) := by
              have hγc : Continuous γ := by
                have hm : MapsTo unitCircleParam univ (closedBall (0 : ℂ) 1) := fun t _ ↦ by
                  simp [norm_unitCircleParam]
                exact hgc.comp_continuous continuous_unitCircleParam fun t ↦ hm (mem_univ t)
              exact ((hγc.comp (continuous_id.add continuous_const)).sub hγc).norm
            exact hgc_norm.intervalIntegrable _ _
        rw [← hsplit]
        have hshift_j : ∀ j ∈ Finset.range n,
            ∫ φ in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), ‖γ (φ + h) - γ φ‖ =
              ∫ t in (0 : ℝ)..h, ‖γ (((j + 1 : ℕ) : ℝ) * h + t) - γ ((j : ℝ) * h + t)‖ := by
          intro j _
          have hsub := intervalIntegral.integral_comp_add_left
            (fun φ : ℝ ↦ ‖γ (φ + h) - γ φ‖) ((j : ℝ) * h) (a := 0) (b := h)
          simp only [add_zero] at hsub
          rw [show (j : ℝ) * h + h = ((j + 1 : ℕ) : ℝ) * h by push_cast; ring] at hsub
          rw [← hsub]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          congr 2; congr 1; push_cast; ring
        rw [Finset.sum_congr rfl hshift_j]
        have hint_j : ∀ j ∈ Finset.range n,
            IntervalIntegrable (fun t : ℝ ↦
              ‖γ (((j + 1 : ℕ) : ℝ) * h + t) - γ ((j : ℝ) * h + t)‖) volume 0 h := by
          intro j _
          have hγc : Continuous γ :=
            hgc.comp_continuous continuous_unitCircleParam fun t ↦ by
              simp [norm_unitCircleParam]
          exact ((hγc.comp (continuous_const.add continuous_id)).sub
            (hγc.comp (continuous_const.add continuous_id))).norm.intervalIntegrable _ _
        rw [← intervalIntegral.integral_finsetSum hint_j]
        have hsum_le : ∀ t ∈ Icc (0 : ℝ) h,
            ∑ j ∈ Finset.range n,
              ‖γ (((j + 1 : ℕ) : ℝ) * h + t) - γ ((j : ℝ) * h + t)‖ ≤ 2 * V := by
          intro t ht
          let u : ℕ → ℝ := fun j ↦ (j : ℝ) * h + t
          have hu_mono : MonotoneOn u (Iic n) := fun i _ j _ hij ↦ by
            dsimp [u]; gcongr
          have hu_mem : ∀ i ≤ n, u i ∈ Icc (0 : ℝ) (4 * Real.pi) := fun i hi ↦ by
            dsimp [u]
            refine ⟨add_nonneg (mul_nonneg i.cast_nonneg hh_pos.le) ht.1, ?_⟩
            have hi_le : (i : ℝ) * h ≤ 2 * Real.pi := by
              calc (i : ℝ) * h ≤ (n : ℝ) * h :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hh_pos.le
                _ = 2 * Real.pi := mul_div_cancel₀ _ hn_pos.ne'
            linarith [ht.2, hh_le]
          have hvar := eVariationOn.sum_le_of_monotoneOn_Iic (f := γ) hu_mono hu_mem
          have hsum_eq : ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i)) =
              ENNReal.ofReal (∑ i ∈ Finset.range n,
                ‖γ (((i + 1 : ℕ) : ℝ) * h + t) - γ ((i : ℝ) * h + t)‖) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [edist_dist, dist_eq_norm]
          rw [hsum_eq, eVariationOn_Icc_four_pi_le g] at hvar
          have hfin_var : eVariationOn γ (Icc 0 (2 * Real.pi)) ≠ ⊤ := hbv
          have hle_toReal := ENNReal.toReal_mono
            (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin_var) hvar
          rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
            ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hle_toReal
          exact hle_toReal
        have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ 2 * V) volume 0 h :=
          intervalIntegrable_const
        have hsum_int : IntervalIntegrable (fun t : ℝ ↦ ∑ j ∈ Finset.range n,
            ‖γ (((j + 1 : ℕ) : ℝ) * h + t) - γ ((j : ℝ) * h + t)‖) volume 0 h := by
          have hsum_fun :
              (fun t : ℝ ↦ ∑ j ∈ Finset.range n,
                ‖γ (((j + 1 : ℕ) : ℝ) * h + t) - γ ((j : ℝ) * h + t)‖) =
                ∑ j ∈ Finset.range n, fun t : ℝ ↦
                  ‖γ (((j + 1 : ℕ) : ℝ) * h + t) - γ ((j : ℝ) * h + t)‖ := by
            ext t; simp
          rw [hsum_fun]
          exact IntervalIntegrable.sum (Finset.range n) hint_j
        calc ∫ t in (0 : ℝ)..h, ∑ j ∈ Finset.range n,
              ‖γ (((j + 1 : ℕ) : ℝ) * h + t) - γ ((j : ℝ) * h + t)‖
            ≤ ∫ _ in (0 : ℝ)..h, (2 * V) :=
              intervalIntegral.integral_mono_on hh_pos.le hsum_int hconst_int hsum_le
          _ = h * (2 * V) := by simp; ring
      have hstep := hstep1.trans hstep2
      have h_eq : h = 2 * Real.pi / ((k : ℝ) + 1) := by
        simp [h, n, Nat.cast_add, Nat.cast_one]
      dsimp only [Δ, wh] at hstep
      rw [h_eq] at hstep
      exact hstep
    -- Fatou's lemma as `k → ∞`
    rw [DiskHardySpace.radialMean_eq_intervalIntegral]
    have hfatou : ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        ‖((r : ℂ) * Complex.exp (I * (θ : ℂ))) *
          deriv g ((r : ℂ) * Complex.exp (I * (θ : ℂ)))‖ₑ ≤ ENNReal.ofReal (2 * V) := by
      let qk : ℕ → ℝ → ℝ≥0∞ := fun k θ ↦
        ‖(g (Complex.exp (I * (((2 * Real.pi / ((k : ℝ) + 1) : ℝ) : ℂ))) *
              ((r : ℂ) * unitCircleParam θ)) -
            g ((r : ℂ) * unitCircleParam θ)) /
            (((2 * Real.pi / ((k : ℝ) + 1) : ℝ) : ℂ))‖ₑ
      have hqk_meas : ∀ k, Measurable (qk k) := fun k ↦ by
        refine Continuous.measurable ?_
        refine Continuous.eNorm ?_
        have hmaps : MapsTo (fun θ : ℝ ↦
            Complex.exp (I * (((2 * Real.pi / ((k : ℝ) + 1) : ℝ) : ℂ))) *
              ((r : ℂ) * unitCircleParam θ)) univ (ball (0 : ℂ) 1) := fun θ _ ↦ by
          rw [mem_ball_zero_iff, norm_mul,
            show I * (((2 * Real.pi / ((k : ℝ) + 1) : ℝ) : ℂ)) =
              ((2 * Real.pi / ((k : ℝ) + 1) : ℝ) : ℂ) * I by ring,
            Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul,
            Complex.norm_of_nonneg hr_pos.le, norm_unitCircleParam, mul_one]
          exact hr.2
        have hmaps0 : MapsTo (fun θ : ℝ ↦ (r : ℂ) * unitCircleParam θ) univ (ball (0 : ℂ) 1) :=
          fun θ _ ↦ by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr_pos.le,
              norm_unitCircleParam, mul_one]
            exact hr.2
        exact (((hgd.continuousOn.comp_continuous (continuous_const.mul
          (continuous_const.mul continuous_unitCircleParam)) fun θ ↦ hmaps (mem_univ θ)).sub
          (hgd.continuousOn.comp_continuous (continuous_const.mul continuous_unitCircleParam)
            fun θ ↦ hmaps0 (mem_univ θ))).div_const _)
      have hlim_ae : ∀ θ : ℝ,
          ‖((r : ℂ) * Complex.exp (I * (θ : ℂ))) *
            deriv g ((r : ℂ) * Complex.exp (I * (θ : ℂ)))‖ₑ ≤ liminf (fun k ↦ qk k θ) atTop := by
        intro θ
        set z : ℂ := (r : ℂ) * unitCircleParam θ
        have hz : z ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr_pos.le,
            norm_unitCircleParam, mul_one]
          exact hr.2
        have hdt := (deriv_diffQuotient_tendsto hz hgd).eNorm
        have hI_enorm : ‖I‖ₑ = 1 := by
          rw [← ofReal_norm, norm_I, ENNReal.ofReal_one]
        have hlim_eq : ‖z * deriv g z‖ₑ = ‖deriv g z * (I * z)‖ₑ := by
          simp only [eNorm_mul, hI_enorm, one_mul]
          ring
        have hle_lim : ‖z * deriv g z‖ₑ ≤ liminf (fun k ↦ qk k θ) atTop := by
          rw [hlim_eq]
          exact le_of_eq hdt.liminf_eq.symm
        simpa only [z, unitCircleParam_def] using hle_lim
      calc ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
            ‖((r : ℂ) * Complex.exp (I * (θ : ℂ))) *
              deriv g ((r : ℂ) * Complex.exp (I * (θ : ℂ)))‖ₑ
          ≤ ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), liminf (fun k ↦ qk k θ) atTop :=
            lintegral_mono hlim_ae
        _ ≤ liminf (fun k ↦ ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), qk k θ) atTop :=
            lintegral_liminf_le hqk_meas
        _ ≤ ENNReal.ofReal (2 * V) := by
            refine liminf_le_of_frequently_le' (Eventually.of_forall fun k ↦ ?_).frequently
            have hk_int : IntervalIntegrable (fun θ : ℝ ↦
                ‖(g (Complex.exp (I * (((2 * Real.pi / ((k : ℝ) + 1) : ℝ) : ℂ))) *
                      ((r : ℂ) * unitCircleParam θ)) -
                    g ((r : ℂ) * unitCircleParam θ)) /
                    (((2 * Real.pi / ((k : ℝ) + 1) : ℝ) : ℂ))‖) volume 0 (2 * Real.pi) := by
              -- Continuous on ℝ
              refine Continuous.intervalIntegrable ?_ _ _
              refine Continuous.norm ?_
              have hmaps : MapsTo (fun θ : ℝ ↦
                  Complex.exp (I * (((2 * Real.pi / ((k : ℝ) + 1) : ℝ) : ℂ))) *
                    ((r : ℂ) * unitCircleParam θ)) univ (ball (0 : ℂ) 1) := fun θ _ ↦ by
                rw [mem_ball_zero_iff, norm_mul,
                  show I * (((2 * Real.pi / ((k : ℝ) + 1) : ℝ) : ℂ)) =
                    ((2 * Real.pi / ((k : ℝ) + 1) : ℝ) : ℂ) * I by ring,
                  Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul,
                  Complex.norm_of_nonneg hr_pos.le, norm_unitCircleParam, mul_one]
                exact hr.2
              have hmaps0 : MapsTo (fun θ : ℝ ↦ (r : ℂ) * unitCircleParam θ)
                  univ (ball (0 : ℂ) 1) := fun θ _ ↦ by
                rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr_pos.le,
                  norm_unitCircleParam, mul_one]
                exact hr.2
              exact (((hgd.continuousOn.comp_continuous (continuous_const.mul
                (continuous_const.mul continuous_unitCircleParam)) fun θ ↦ hmaps (mem_univ θ)).sub
                (hgd.continuousOn.comp_continuous (continuous_const.mul continuous_unitCircleParam)
                  fun θ ↦ hmaps0 (mem_univ θ))).div_const _)
            have hk_on :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hk_int
            have hof : ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), qk k θ =
                ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * Real.pi),
                  ‖(g (Complex.exp (I * (((2 * Real.pi / ((k : ℝ) + 1) : ℝ) : ℂ))) *
                        ((r : ℂ) * unitCircleParam θ)) -
                      g ((r : ℂ) * unitCircleParam θ)) /
                      (((2 * Real.pi / ((k : ℝ) + 1) : ℝ) : ℂ))‖) := by
              rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
                ofReal_integral_eq_lintegral_ofReal hk_on (ae_of_all _ fun _ ↦ norm_nonneg _)]
              refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
              simp [qk, ← ofReal_norm]
            rw [hof]
            exact ENNReal.ofReal_le_ofReal (hk_bound k)
    have hcont_F : Continuous (fun θ : ℝ ↦
        ‖((r : ℂ) * Complex.exp (I * (θ : ℂ))) *
          deriv g ((r : ℂ) * Complex.exp (I * (θ : ℂ)))‖ ^ (1 : ℝ)) := by
      simp only [Real.rpow_one]
      have hderiv_cont : ContinuousOn (deriv g) (ball (0 : ℂ) 1) :=
        ((hgd.analyticOnNhd isOpen_ball).deriv).differentiableOn.continuousOn
      have hmaps0 : MapsTo (fun θ : ℝ ↦ (r : ℂ) * Complex.exp (I * (θ : ℂ)))
          univ (ball (0 : ℂ) 1) := fun θ _ ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr_pos.le,
          show I * (θ : ℂ) = (θ : ℂ) * I by ring, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr.2
      exact ((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
        Complex.continuous_ofReal))).mul (hderiv_cont.comp_continuous
          (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
            Complex.continuous_ofReal))) fun θ ↦ hmaps0 (mem_univ θ))).norm
    have hint_F : IntegrableOn (fun θ : ℝ ↦
        ‖((r : ℂ) * Complex.exp (I * (θ : ℂ))) *
          deriv g ((r : ℂ) * Complex.exp (I * (θ : ℂ)))‖) (Ioc 0 (2 * Real.pi)) volume :=
      ((by simpa using hcont_F : Continuous _).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hint_eq : ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖((r : ℂ) * Complex.exp (I * (θ : ℂ))) *
          deriv g ((r : ℂ) * Complex.exp (I * (θ : ℂ)))‖ ^ (1 : ℝ)) =
        ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          ‖((r : ℂ) * Complex.exp (I * (θ : ℂ))) *
            deriv g ((r : ℂ) * Complex.exp (I * (θ : ℂ)))‖ₑ := by
      simp only [Real.rpow_one]
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
        ofReal_integral_eq_lintegral_ofReal hint_F (ae_of_all _ fun _ ↦ norm_nonneg _)]
      refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
      rw [ofReal_norm]
    have hle_2V : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖((r : ℂ) * Complex.exp (I * (θ : ℂ))) *
          deriv g ((r : ℂ) * Complex.exp (I * (θ : ℂ)))‖ ^ (1 : ℝ) ≤ 2 * V := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hint_eq ▸ hfatou)
      rwa [ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg Real.two_pi_pos.le
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ENNReal.toReal_ofReal (mul_nonneg zero_le_two hV_nn)] at h1
    calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖((r : ℂ) * Complex.exp (I * (θ : ℂ))) *
            deriv g ((r : ℂ) * Complex.exp (I * (θ : ℂ)))‖ ^ (1 : ℝ)
        ≤ (2 * Real.pi)⁻¹ * (2 * V) := mul_le_mul_of_nonneg_left hle_2V
          (inv_nonneg.mpr Real.two_pi_pos.le)
      _ = V / Real.pi := by field_simp [Real.pi_ne_zero]

private lemma hausdorffMeasure_image_le_setLIntegral_of_norm_sub_le {γ : ℝ → ℂ} {G : ℝ → ℝ≥0∞}
    (hG : IntegrableOn (fun θ ↦ (G θ).toReal) (Ioo 0 (2 * Real.pi)) volume)
    (hG_fin : ∀ᵐ θ ∂(volume.restrict (Ioo 0 (2 * Real.pi))), G θ < (⊤ : ℝ≥0∞))
    (hdiff : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 2 * Real.pi →
      ‖γ b - γ a‖ₑ ≤ ∫⁻ θ in Ioo a b, G θ)
    {T : Set ℝ} (hT_sub : T ⊆ Ioo 0 (2 * Real.pi)) (hT_null : volume T = 0) :
    (μH[1] : Measure ℂ) (γ '' T) = 0 := by
  refine le_antisymm ?_ bot_le
  by_contra hgt
  push Not at hgt
  set ε : ℝ≥0∞ := (μH[1] : Measure ℂ) (γ '' T)
  have hε_pos : 0 < ε := hgt
  have hlt_top : ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), G θ ≠ (⊤ : ℝ≥0∞) := by
    have heq : ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), G θ =
        ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (G θ).toReal :=
      lintegral_congr_ae (hG_fin.mono fun θ hθ ↦ (ENNReal.ofReal_toReal hθ.ne).symm)
    have hnorm_eq : ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (G θ).toReal =
        ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), ‖(G θ).toReal‖ₑ :=
      setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦
        (Real.eNorm_of_nonneg ENNReal.toReal_nonneg).symm
    rw [heq, hnorm_eq]
    exact hG.hasFiniteIntegral.ne
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    MeasureTheory.exists_pos_setLIntegral_lt_of_measure_lt
      (μ := volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))) hlt_top hε_pos.ne'
  obtain ⟨U₀, hTU₀, hU₀_open, hU₀_lt⟩ :=
    Set.exists_isOpen_lt_add (μ := (volume : Measure ℝ)) T
      (by rw [hT_null]; exact ENNReal.zero_ne_top) hδ_pos.ne'
  let U : Set ℝ := U₀ ∩ Ioo 0 (2 * Real.pi)
  have hTU : T ⊆ U := subset_inter hTU₀ hT_sub
  have hU_open : IsOpen U := hU₀_open.inter isOpen_Ioo
  have hU_sub : U ⊆ Ioo 0 (2 * Real.pi) := inter_subset_right
  have hU_lt : volume.restrict (Ioo (0 : ℝ) (2 * Real.pi)) U < δ := by
    rw [Measure.restrict_apply hU_open.measurableSet, inter_eq_self_of_subset_left hU_sub]
    refine (measure_mono inter_subset_left).trans_lt ?_
    simpa [hT_null] using hU₀_lt
  have hG_U : ∫⁻ θ in U, G θ < ε := by
    have h1 := hδ U hU_lt
    rwa [Measure.restrict_restrict hU_open.measurableSet,
      inter_eq_self_of_subset_left hU_sub] at h1
  let Cs : Set (Set ℝ) := {C : Set ℝ | ∃ x ∈ U, C = connectedComponentIn U x}
  have hCs_open : ∀ C ∈ Cs, IsOpen C := fun C ⟨x, _, hC⟩ ↦ hC ▸ hU_open.connectedComponentIn
  have hCs_disj : Cs.PairwiseDisjoint id := by
    rintro C₁ ⟨x₁, _, rfl⟩ C₂ ⟨x₂, _, rfl⟩ hne
    dsimp only [Function.onFun, id]
    exact Set.disjoint_left.mpr fun w hw₁ hw₂ ↦
      hne ((connectedComponentIn_eq hw₁).trans (connectedComponentIn_eq hw₂).symm)
  have hCs_count : Cs.Countable := by
    have h_rat : ∀ C : Cs, ∃ q : ℚ, (q : ℝ) ∈ C.1 := by
      rintro ⟨C, x, hxU, rfl⟩
      have hxC : x ∈ connectedComponentIn U x := mem_connectedComponentIn hxU
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open.connectedComponentIn x hxC
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : x < x + r)
      refine ⟨q, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    choose q hq using h_rat
    have hinj : Function.Injective q := by
      intro C₁ C₂ heq
      by_contra hne
      have hd := hCs_disj C₁.2 C₂.2 (Subtype.coe_ne_coe.mpr hne)
      exact Set.disjoint_left.mp hd (hq C₁) (heq ▸ hq C₂)
    exact countable_coe_iff.mp hinj.countable
  have : Countable Cs := hCs_count.to_subtype
  have hU_eq : U = ⋃ C : Cs, C.1 := by
    ext x; simp only [mem_iUnion, Subtype.exists, Cs]
    constructor
    · intro hx; exact ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩
    · rintro ⟨C, ⟨y, _, rfl⟩, hx⟩; exact connectedComponentIn_subset U y hx
  have hC_bound : ∀ C ∈ Cs, (μH[1] : Measure ℂ) (γ '' C) ≤ ∫⁻ θ in C, G θ := by
    rintro C ⟨x, hxU, rfl⟩
    let C₀ := connectedComponentIn U x
    have hC₀_sub : C₀ ⊆ Ioo 0 (2 * Real.pi) := (connectedComponentIn_subset U x).trans hU_sub
    have hC₀_ne : C₀.Nonempty := ⟨x, mem_connectedComponentIn hxU⟩
    have hC₀_bdd : BddBelow C₀ ∧ BddAbove C₀ :=
      ⟨⟨0, fun y hy ↦ (hC₀_sub hy).1.le⟩, ⟨2 * Real.pi, fun y hy ↦ (hC₀_sub hy).2.le⟩⟩
    let a : ℝ := sInf C₀
    let b : ℝ := sSup C₀
    have ha0 : 0 ≤ a := le_csInf hC₀_ne fun y hy ↦ (hC₀_sub hy).1.le
    have hb2pi : b ≤ 2 * Real.pi := csSup_le hC₀_ne fun y hy ↦ (hC₀_sub hy).2.le
    have hC₀_sub_Icc : C₀ ⊆ Icc a b := fun y hy ↦
      ⟨csInf_le hC₀_bdd.1 hy, le_csSup hC₀_bdd.2 hy⟩
    have hIoo_sub_C₀ : Ioo a b ⊆ C₀ := fun y hy ↦ by
      obtain ⟨u, hu, hua⟩ := exists_lt_of_csInf_lt hC₀_ne hy.1
      obtain ⟨v, hv, hbv⟩ := exists_lt_of_lt_csSup hC₀_ne hy.2
      exact isPreconnected_connectedComponentIn.ordConnected.out hu hv ⟨hua.le, hbv.le⟩
    have hvar : eVariationOn γ (Icc a b) ≤ ∫⁻ θ in Ioo a b, G θ := by
      rw [eVariationOn.eVariationOn_eq_strictMonoOn]
      refine iSup_le ?_
      rintro ⟨n, u, hu_str, hu_mem⟩
      have hu_Icc : ∀ i ≤ n, a ≤ u i ∧ u i ≤ b := fun i hi ↦ hu_mem i hi
      have hterm : ∀ i ∈ Finset.range n,
          edist (γ (u (i + 1))) (γ (u i)) ≤ ∫⁻ θ in Ioo (u i) (u (i + 1)), G θ := by
        intro i hi
        have hi' : i < n := Finset.mem_range.mp hi
        have h1 := hu_Icc i hi'.le
        have h2 := hu_Icc (i + 1) hi'
        have hlt : u i ≤ u (i + 1) :=
          (hu_str (by simp; omega) (by simp; omega) (by omega)).le
        rw [edist_dist, dist_eq_norm, ofReal_norm]
        exact hdiff (u i) (u (i + 1)) (ha0.trans h1.1) hlt (h2.2.trans hb2pi)
      have hsum_set : ∑ i ∈ Finset.range n, ∫⁻ θ in Ioo (u i) (u (i + 1)), G θ =
          ∫⁻ θ in ⋃ i ∈ Finset.range n, Ioo (u i) (u (i + 1)), G θ := by
        rw [lintegral_biUnion_finset]
        · intro i hi j hj hij
          have hi' : i < n := Finset.mem_range.mp hi
          have hj' : j < n := Finset.mem_range.mp hj
          refine Set.disjoint_iff.mpr fun t ⟨hti, htj⟩ ↦ ?_
          rcases lt_or_gt_of_ne hij with hlt | hlt
          · have hle : u (i + 1) ≤ u j :=
              hu_str.monotoneOn (by simp; omega) (by simp; omega) (by omega)
            linarith [hti.2, htj.1]
          · have hle : u (j + 1) ≤ u i :=
              hu_str.monotoneOn (by simp; omega) (by simp; omega) (by omega)
            linarith [htj.2, hti.1]
        · exact fun i _ ↦ measurableSet_Ioo
      calc ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i))
          ≤ ∑ i ∈ Finset.range n, ∫⁻ θ in Ioo (u i) (u (i + 1)), G θ :=
            Finset.sum_le_sum hterm
        _ = ∫⁻ θ in ⋃ i ∈ Finset.range n, Ioo (u i) (u (i + 1)), G θ := hsum_set
        _ ≤ ∫⁻ θ in Ioo a b, G θ := by
            refine lintegral_mono_set (iUnion₂_subset fun i hi ↦ ?_)
            have hi' : i < n := Finset.mem_range.mp hi
            exact Ioo_subset_Ioo (hu_Icc i hi'.le).1 (hu_Icc (i + 1) hi').2
    calc (μH[1] : Measure ℂ) (γ '' C₀)
        ≤ (μH[1] : Measure ℂ) (γ '' Icc a b) := measure_mono (image_mono hC₀_sub_Icc)
      _ ≤ eVariationOn γ (Icc a b) := eVariationOn.hausdorffMeasure_image_le γ (Icc a b)
      _ ≤ ∫⁻ θ in Ioo a b, G θ := hvar
      _ ≤ ∫⁻ θ in C₀, G θ := lintegral_mono_set hIoo_sub_C₀
  have hdisj_sub : Pairwise (Function.onFun Disjoint fun C : Cs ↦ C.1) := by
    intro C₁ C₂ hne
    exact hCs_disj C₁.2 C₂.2 (Subtype.coe_ne_coe.mpr hne)
  have h_all : (μH[1] : Measure ℂ) (γ '' T) < ε := by
    calc (μH[1] : Measure ℂ) (γ '' T)
        ≤ (μH[1] : Measure ℂ) (⋃ C : Cs, γ '' C.1) := by
          refine measure_mono ?_
          rw [← image_iUnion, ← hU_eq]
          exact image_mono hTU
      _ ≤ ∑' C : Cs, (μH[1] : Measure ℂ) (γ '' C.1) := measure_iUnion_le _
      _ ≤ ∑' C : Cs, ∫⁻ θ in C.1, G θ := tsum_le_tsum fun C ↦ hC_bound C.1 C.2
      _ = ∫⁻ θ in (⋃ C : Cs, C.1), G θ :=
          (lintegral_iUnion (fun C : Cs ↦ (hCs_open C.1 C.2).measurableSet) hdisj_sub G).symm
      _ = ∫⁻ θ in U, G θ := by rw [← hU_eq]
      _ < ε := hG_U
  exact h_all.ne rfl

/-- **F. and M. Riesz Theorem for rectifiable Jordan domains.** Let `Ω ⊂ ℂ` be a bounded,
connected, Dirichlet-regular open set whose frontier `frontier Ω` is a rectifiable Jordan curve
(`μH[1] (frontier Ω) < ∞`), and let `a ∈ Ω`. If `E ⊆ frontier Ω` satisfies
`dirichletHarmonicMeasure Ω a E = 0`, then `μH[1] E = 0`. -/
theorem hausdorffMeasure_one_eq_zero_of_dirichletHarmonicMeasure_eq_zero {Ω : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩreg : IsDirichletRegular Ω) (hΩJ : TauCeti.IsJordanCurve (frontier Ω))
    (hΩfin : (μH[1] : Measure ℂ) (frontier Ω) < (⊤ : ℝ≥0∞)) {a : ℂ} (ha : a ∈ Ω)
    {E : Set ℂ} (hE : E ⊆ frontier Ω) (hnull : dirichletHarmonicMeasure Ω a E = 0) :
    (μH[1] : Measure ℂ) E = 0 := by
  obtain ⟨B₀, hEB₀, hB₀_meas, hB₀_null⟩ := exists_measurable_superset_of_null hnull
  let B : Set ℂ := B₀ ∩ frontier Ω
  have hEB : E ⊆ B := subset_inter hEB₀ hE
  have hB_meas : MeasurableSet B := hB₀_meas.inter isClosed_frontier.measurableSet
  have hB_sub : B ⊆ frontier Ω := inter_subset_right
  have hB_null : dirichletHarmonicMeasure Ω a B = 0 :=
    measure_mono_null inter_subset_left hB₀_null
  suffices hB0 : (μH[1] : Measure ℂ) B = 0 from measure_mono_null hEB hB0
  obtain ⟨g, hgc, hgd, hgbij, hg0, e, he⟩ :=
    TauCeti.exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier_of_mem
      hΩo hΩc hΩb hΩJ ha
  have hg_fr : MapsTo g (sphere 0 1) (frontier Ω) :=
    mapsTo_frontier_of_homeomorph_closedBall hΩo hgbij e he
  have hdhm : dirichletHarmonicMeasure Ω a = unitCircleMeasure.map g :=
    dirichletHarmonicMeasure_eq_map_unitCircleMeasure_of_continuousOn_closedBall
      hΩo hΩb hΩreg ha hgc hgd hgbij.mapsTo hg_fr hg0
  let γ : ℝ → ℂ := fun θ ↦ g (unitCircleParam θ)
  have hγ_cont : ContinuousOn γ (Icc 0 (2 * Real.pi)) :=
    hgc.comp continuous_unitCircleParam.continuousOn fun θ _ ↦ by
      simp [norm_unitCircleParam]
  have hγ_inj : InjOn γ (Ioo 0 (2 * Real.pi)) := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    have huc_inj : InjOn unitCircleParam (Ioo 0 (2 * Real.pi)) := fun t₁ ht₁ t₂ ht₂ h ↦ by
      have hinj := injOn_circleMap_of_abs_sub_le (a := 0) (b := 2 * Real.pi)
        (c := (0 : ℂ)) (R := 1) one_ne_zero (by simp)
      rw [uIoc_of_le Real.two_pi_pos.le] at hinj
      apply hinj ⟨ht₁.1, ht₁.2.le⟩ ⟨ht₂.1, ht₂.2.le⟩
      rwa [← unitCircleParam_eq_circleMap, ← unitCircleParam_eq_circleMap]
    have hg_inj : InjOn g (closedBall 0 1) := fun z₁ hz₁ z₂ hz₂ h ↦ by
      have h1 : e ⟨z₁, hz₁⟩ = e ⟨z₂, hz₂⟩ := Subtype.ext (by simp [he, h])
      exact congrArg Subtype.val (e.injective h1)
    apply huc_inj hθ₁ hθ₂
    apply hg_inj (by simp [norm_unitCircleParam])
      (by simp [norm_unitCircleParam]) heq
  have hγ_img : γ '' Icc 0 (2 * Real.pi) = frontier Ω := by
    have hsp : unitCircleParam '' Icc 0 (2 * Real.pi) = sphere 0 1 := by
      rw [show unitCircleParam = circleMap 0 1 from funext unitCircleParam_eq_circleMap]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨t, _, rfl⟩
        exact circleMap_mem_sphere 0 zero_le_one t
      · rw [show sphere (0 : ℂ) 1 = sphere (0 : ℂ) |(1 : ℝ)| by rw [abs_one],
          ← image_circleMap_Ioc (0 : ℂ) 1]
        exact image_mono Ioc_subset_Icc_self
    have hγ_eq : γ '' Icc 0 (2 * Real.pi) = g '' (unitCircleParam '' Icc 0 (2 * Real.pi)) := by
      change (g ∘ unitCircleParam) '' Icc 0 (2 * Real.pi) = _
      exact image_comp g unitCircleParam _
    rw [hγ_eq, hsp]
    refine Subset.antisymm hg_fr.image_subset fun w hw ↦ ?_
    have hwcl : w ∈ closure Ω := frontier_subset_closure hw
    obtain ⟨⟨z, hz⟩, hze⟩ := e.surjective ⟨w, hwcl⟩
    have hgz : g z = w := by
      have := congrArg Subtype.val hze
      simpa [he] using this
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with hlt | heq
    · have hmem : w ∈ Ω := hgz ▸ hgbij.mapsTo (mem_ball_zero_iff.mpr hlt)
      exact absurd (hΩo.interior_eq.symm ▸ hmem) hw.2
    · exact ⟨z, mem_sphere_zero_iff_norm.mpr heq, hgz⟩
  have hbv : BoundedVariationOn γ (Icc 0 (2 * Real.pi)) :=
    (hγ_cont.boundedVariationOn_iff_hausdorffMeasure_image_lt_top hγ_inj).mpr
      (hγ_img.symm ▸ hΩfin)
  -- Place `z ↦ z * deriv g z` in `Complex.DiskHardySpace 1`
  have hF_diff : DifferentiableOn ℂ (fun z ↦ z * deriv g z) (ball (0 : ℂ) 1) :=
    differentiableOn_id.mul ((hgd.analyticOnNhd isOpen_ball).deriv).differentiableOn
  let F : DiskHardySpace 1 :=
    DiskHardySpace.mkOfDifferentiableOn (fun z ↦ z * deriv g z) hF_diff
      (riesz_bound_radialMean_deriv hgc hgd hbv)
  let _ : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let bdy : AddCircle (1 : ℝ) → ℂ := (DiskHardySpace.boundaryLp 1 F : AddCircle (1 : ℝ) → ℂ)
  let G : ℝ → ℂ := fun θ ↦ bdy ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))
  have hG_int_Ioc : IntegrableOn G (Ioc 0 (2 * Real.pi)) volume := by
    let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    have hvol_eq : (volume : Measure (AddCircle (1 : ℝ))) =
        PolydiscHardyCore.unitCircleMeasure := by
      rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul,
        PolydiscHardyCore.unitCircleMeasure_def]
    have hmem : MemLp bdy (1 : ℝ≥0∞) PolydiscHardyCore.unitCircleMeasure := by
      simpa only [ENNReal.ofReal_one] using Lp.memLp (DiskHardySpace.boundaryLp 1 F)
    have hbdy_int : Integrable bdy (volume : Measure (AddCircle (1 : ℝ))) :=
      hvol_eq ▸ hmem.integrable le_rfl
    have hioc : Integrable (fun t : ℝ ↦ bdy (t : AddCircle (1 : ℝ)))
        (volume.restrict (Ioc 0 (0 + 1))) :=
      (AddCircle.measurePreserving_mk (T := (1 : ℝ)) 0).integrable_comp_of_integrable hbdy_int
    rw [zero_add] at hioc
    have h01 : IntervalIntegrable (fun t : ℝ ↦ bdy (t : AddCircle (1 : ℝ))) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hioc
    have hscale := h01.comp_mul_left (c := (2 * Real.pi)⁻¹)
    rw [zero_div, div_inv_eq_mul, one_mul] at hscale
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
      (hscale.congr fun θ _ ↦ by dsimp [G]; rw [div_eq_inv_mul, mul_comm])
  have hG_norm_int : IntegrableOn (fun θ ↦ ‖G θ‖) (Ioo 0 (2 * Real.pi)) volume :=
    IntegrableOn.mono_set hG_int_Ioc.norm Ioo_subset_Ioc_self
  have hlim_L1 : Tendsto (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖F ((r : ℂ) * unitCircleParam θ) - G θ‖) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    have hrad := DiskHardySpace.tendsto_integral_radialLimit_sub_rpow F
    have hae := DiskHardySpace.radialLimit_ae_eq_boundaryLp 1 F
    have hnorm_lim : Tendsto (fun r : ℝ ↦
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖F ((r : ℂ) * unitCircleParam θ) - G θ‖) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      refine hrad.congr' ?_
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r _
      have hcongr : ∫ φ, ‖F ((r : ℂ) * PolydiscHardyCore.circleChar φ) -
            DiskHardySpace.radialLimit F φ‖ ^ (1 : ℝ) ∂PolydiscHardyCore.unitCircleMeasure =
          ∫ φ, ‖F ((r : ℂ) * PolydiscHardyCore.circleChar φ) - bdy φ‖
            ∂PolydiscHardyCore.unitCircleMeasure := by
        refine integral_congr_ae (hae.mono fun φ hφ ↦ ?_)
        simp only [Real.rpow_one, hφ, bdy]
      rw [hcongr, PolydiscHardyCore.unitCircleMeasure_def, AddCircle.integral_haarAddCircle,
        ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0, zero_add]
      simp only [inv_one, one_smul]
      have hsub := intervalIntegral.integral_comp_mul_left
        (fun θ : ℝ ↦ ‖F ((r : ℂ) * unitCircleParam θ) - G θ‖)
        (a := (0 : ℝ)) (b := (1 : ℝ)) (c := 2 * Real.pi) Real.two_pi_pos.ne'
      rw [mul_zero, mul_one, smul_eq_mul] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hchar : PolydiscHardyCore.circleChar (t : AddCircle (1 : ℝ)) =
          unitCircleParam (2 * Real.pi * t) := by
        rw [PolydiscHardyCore.circleChar_coe_real, unitCircleParam_def]
        congr 1; push_cast; ring
      have ht_mod : (t : AddCircle (1 : ℝ)) = ((2 * Real.pi * t / (2 * Real.pi) : ℝ) :
          AddCircle (1 : ℝ)) := by
        rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
      simp only [G, hchar, ← ht_mod]
    have hmul := hnorm_lim.const_mul (2 * Real.pi)
    simp only [mul_zero] at hmul
    refine hmul.congr fun r ↦ ?_
    rw [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  -- Absolute continuity of `γ`: `‖γ b - γ a‖ ≤ ∫ θ in a..b, ‖G θ‖`
  have hFTC_limit : ∀ a₀ b₀ : ℝ, 0 ≤ a₀ → a₀ ≤ b₀ → b₀ ≤ 2 * Real.pi →
      ‖γ b₀ - γ a₀‖ₑ ≤ ∫⁻ θ in Ioo a₀ b₀, ‖G θ‖ₑ := by
    intro a₀ b₀ ha₀ hab hb₀
    have hftc : ∀ r ∈ Ioo (0 : ℝ) 1,
        g ((r : ℂ) * unitCircleParam b₀) - g ((r : ℂ) * unitCircleParam a₀) =
          ∫ θ in a₀..b₀, I * F ((r : ℂ) * unitCircleParam θ) := fun r hr ↦ by
      have hd : ∀ θ ∈ uIcc a₀ b₀,
          HasDerivAt (fun t : ℝ ↦ g ((r : ℂ) * unitCircleParam t))
            (I * F ((r : ℂ) * unitCircleParam θ)) θ := fun θ _ ↦ by
        set z : ℂ := (r : ℂ) * unitCircleParam θ
        have hz : z ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le,
            norm_unitCircleParam, mul_one]
          exact hr.2
        have hg_at : HasDerivAt g (deriv g z) z :=
          (hgd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
        have hcirc : HasDerivAt (fun t : ℝ ↦ (r : ℂ) * unitCircleParam t) (I * z) θ := by
          have hfun : (fun t : ℝ ↦ (r : ℂ) * unitCircleParam t) = circleMap (0 : ℂ) r := by
            ext t; simp [unitCircleParam_eq_circleMap, circleMap]
          rw [hfun]
          convert hasDerivAt_circleMap (0 : ℂ) r θ using 1
          simp [z, unitCircleParam_eq_circleMap, circleMap]; ring
        have hcomp : HasDerivAt (fun t : ℝ ↦ g ((r : ℂ) * unitCircleParam t))
            (I * (z * deriv g z)) θ := by
          simpa only [Function.comp_def, smul_eq_mul, mul_assoc, mul_left_comm] using
            hg_at.scomp θ hcirc
        have hF_eval : F ((r : ℂ) * unitCircleParam θ) = z * deriv g z := by
          dsimp [F]
          exact DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz
        rwa [hF_eval]
      have hint : IntervalIntegrable (fun θ : ℝ ↦ I * F ((r : ℂ) * unitCircleParam θ))
          volume a₀ b₀ := by
        refine Continuous.intervalIntegrable ?_ _ _
        refine continuous_const.mul ?_
        have hmaps : MapsTo (fun θ : ℝ ↦ (r : ℂ) * unitCircleParam θ) univ (ball (0 : ℂ) 1) :=
          fun θ _ ↦ by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le,
              norm_unitCircleParam, mul_one]
            exact hr.2
        exact F.continuousOn.comp_continuous (continuous_const.mul continuous_unitCircleParam)
          fun θ ↦ hmaps (mem_univ θ)
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint).symm
    have hLHS_lim : Tendsto (fun r : ℝ ↦
        g ((r : ℂ) * unitCircleParam b₀) - g ((r : ℂ) * unitCircleParam a₀))
        (𝓝[<] (1 : ℝ)) (𝓝 (γ b₀ - γ a₀)) := by
      have h_at : ∀ θ : ℝ, Tendsto (fun r : ℝ ↦ g ((r : ℂ) * unitCircleParam θ))
          (𝓝[<] (1 : ℝ)) (𝓝 (γ θ)) := fun θ ↦ by
        refine (hgc (unitCircleParam θ)
          (by simp [norm_unitCircleParam])).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
        · simpa [γ] using
            ((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul_const
              (unitCircleParam θ)
        · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le,
            norm_unitCircleParam, mul_one]
          exact hr.2.le
      exact (h_at b₀).sub (h_at a₀)
    have hRHS_lim : Tendsto (fun r : ℝ ↦ ∫ θ in a₀..b₀, I * F ((r : ℂ) * unitCircleParam θ))
        (𝓝[<] (1 : ℝ)) (𝓝 (∫ θ in a₀..b₀, I * G θ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_L1
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hint_Fr : IntervalIntegrable (fun θ : ℝ ↦ I * F ((r : ℂ) * unitCircleParam θ))
          volume a₀ b₀ := by
        refine Continuous.intervalIntegrable ?_ _ _
        refine continuous_const.mul ?_
        have hmaps : MapsTo (fun θ : ℝ ↦ (r : ℂ) * unitCircleParam θ) univ (ball (0 : ℂ) 1) :=
          fun θ _ ↦ by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le,
              norm_unitCircleParam, mul_one]
            exact hr.2
        exact F.continuousOn.comp_continuous (continuous_const.mul continuous_unitCircleParam)
          fun θ ↦ hmaps (mem_univ θ)
      have hint_G : IntervalIntegrable (fun θ : ℝ ↦ I * G θ) volume a₀ b₀ :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr
          hG_int_Ioc |>.mono_set (by
            rw [uIcc_of_le hab, uIcc_of_le Real.two_pi_pos.le]
            exact Icc_subset_Icc ha₀ hb₀)).const_mul I
      rw [← intervalIntegral.integral_sub hint_Fr hint_G]
      refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
      have hint_sub : IntervalIntegrable (fun θ : ℝ ↦ ‖F ((r : ℂ) * unitCircleParam θ) - G θ‖)
          volume 0 (2 * Real.pi) := by
        have hF_i : IntervalIntegrable (fun θ : ℝ ↦ F ((r : ℂ) * unitCircleParam θ))
            volume 0 (2 * Real.pi) := by
          refine Continuous.intervalIntegrable ?_ _ _
          have hmaps : MapsTo (fun θ : ℝ ↦ (r : ℂ) * unitCircleParam θ) univ (ball (0 : ℂ) 1) :=
            fun θ _ ↦ by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le,
                norm_unitCircleParam, mul_one]
              exact hr.2
          exact F.continuousOn.comp_continuous (continuous_const.mul continuous_unitCircleParam)
            fun θ ↦ hmaps (mem_univ θ)
        exact (hF_i.sub ((intervalIntegrable_iff_integrableOn_Ioc_of_le
          Real.two_pi_pos.le).mpr hG_int_Ioc)).norm
      have hcongr_norm : ∫ θ in a₀..b₀, ‖I * F ((r : ℂ) * unitCircleParam θ) - I * G θ‖ =
          ∫ θ in a₀..b₀, ‖F ((r : ℂ) * unitCircleParam θ) - G θ‖ := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [← mul_sub, norm_mul, norm_I, one_mul]
      rw [hcongr_norm, intervalIntegral.integral_of_le hab,
        intervalIntegral.integral_of_le Real.two_pi_pos.le]
      exact setIntegral_mono_set
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hint_sub)
        (ae_of_all _ fun _ ↦ norm_nonneg _)
        (Eventually.of_forall (Ioc_subset_Ioc ha₀ hb₀))
    have heq_lim : γ b₀ - γ a₀ = ∫ θ in a₀..b₀, I * G θ := by
      refine tendsto_nhds_unique ?_ hRHS_lim
      refine hLHS_lim.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact hftc r hr
    have hnorm_le : ‖γ b₀ - γ a₀‖ ≤ ∫ θ in a₀..b₀, ‖G θ‖ := by
      rw [heq_lim]
      refine (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq ?_
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [norm_mul, norm_I, one_mul]
    have hint_ab : IntegrableOn (fun θ ↦ ‖G θ‖) (Ioc a₀ b₀) volume :=
      IntegrableOn.mono_set hG_int_Ioc.norm (Ioc_subset_Ioc ha₀ hb₀)
    rw [← ofReal_norm]
    calc ENNReal.ofReal ‖γ b₀ - γ a₀‖
        ≤ ENNReal.ofReal (∫ θ in a₀..b₀, ‖G θ‖) := ENNReal.ofReal_le_ofReal hnorm_le
      _ = ∫⁻ θ in Ioc a₀ b₀, ‖G θ‖ₑ := by
          rw [intervalIntegral.integral_of_le hab,
            ofReal_integral_eq_lintegral_ofReal hint_ab (ae_of_all _ fun _ ↦ norm_nonneg _)]
          refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
          rw [ofReal_norm]
      _ = ∫⁻ θ in Ioo a₀ b₀, ‖G θ‖ₑ := by
          exact setLIntegral_congr Ioo_ae_eq_Ioc.symm
  -- Pull back `B` to `(0, 2π)`
  let T : Set ℝ := {θ ∈ Ioo 0 (2 * Real.pi) | γ θ ∈ B}
  have hT_sub : T ⊆ Ioo 0 (2 * Real.pi) := fun _ h ↦ h.1
  have hT_null : volume T = 0 := by
    have huc_null : unitCircleMeasure (g ⁻¹' B) = 0 := by
      have hg_ae : AEMeasurable g unitCircleMeasure :=
        aemeasurable_of_continuousOn_sphere (hgc.mono sphere_subset_closedBall)
      rw [← Measure.map_apply_of_aemeasurable hg_ae hB_meas, ← hdhm]
      exact hB_null
    let S₀ : Set ℂ := sphere (0 : ℂ) 1 ∩ g ⁻¹' B
    have hS₀_meas : MeasurableSet S₀ := by
      have hgc_sph : Continuous ((sphere (0 : ℂ) 1).domRestrict g) :=
        (hgc.mono sphere_subset_closedBall).domRestrict
      have hsub_meas : MeasurableSet (((sphere (0 : ℂ) 1).domRestrict g) ⁻¹' B) :=
        hB_meas.preimage hgc_sph.measurable
      have himg :=
        (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).measurableSet_image.mpr
          hsub_meas
      have heq : Subtype.val '' (((sphere (0 : ℂ) 1).domRestrict g) ⁻¹' B) = S₀ := by
        ext z
        simp only [mem_image, mem_preimage, Set.domRestrict_apply, Subtype.exists,
          mem_inter_iff, exists_and_right, exists_eq_right, exists_prop, S₀]
      exact heq ▸ himg
    have hS₀_null : unitCircleMeasure S₀ = 0 := measure_mono_null inter_subset_right huc_null
    rw [unitCircleMeasure_def, smul_apply, smul_eq_mul,
      Measure.map_apply measurable_unitCircleParam hS₀_meas] at hS₀_null
    have hc0 : ENNReal.ofReal (2 * Real.pi)⁻¹ ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr Real.two_pi_pos)
    have hpre_null : (volume.restrict (Ioc 0 (2 * Real.pi))) (unitCircleParam ⁻¹' S₀) = 0 :=
      (mul_eq_zero.mp hS₀_null).resolve_left hc0
    rw [Measure.restrict_apply (measurable_unitCircleParam hS₀_meas)] at hpre_null
    refine measure_mono_null (fun θ hθ ↦ ?_) hpre_null
    refine ⟨⟨?_, hθ.2⟩, ⟨hθ.1.1, hθ.1.2.le⟩⟩
    exact mem_sphere_zero_iff_norm.mpr (norm_unitCircleParam θ)
  have hT_img : (μH[1] : Measure ℂ) (γ '' T) = 0 := by
    have hG_toReal : IntegrableOn (fun θ ↦ ‖G θ‖ₑ.toReal) (Ioo 0 (2 * Real.pi)) volume :=
      hG_norm_int.congr_fun (fun θ _ ↦ by rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)])
        measurableSet_Ioo
    exact hausdorffMeasure_image_le_setLIntegral_of_norm_sub_le hG_toReal
      (ae_of_all _ fun _ ↦ eNorm_lt_top) hFTC_limit hT_sub hT_null
  have hB_cover : B ⊆ γ '' T ∪ {γ (2 * Real.pi)} := by
    intro w hw
    have hw_img : w ∈ γ '' Icc 0 (2 * Real.pi) := hγ_img.symm ▸ hB_sub hw
    obtain ⟨θ, hθ, rfl⟩ := hw_img
    rcases eq_or_lt_of_le hθ.1 with rfl | h0
    · right
      simp only [mem_singleton_iff, γ]
      rw [← unitCircleParam_add_two_pi 0, zero_add]
    · rcases eq_or_lt_of_le hθ.2 with rfl | h2pi
      · right; simp
      · left; exact ⟨θ, ⟨⟨h0, h2pi⟩, hw⟩, rfl⟩
  have hsing : (μH[1] : Measure ℂ) {γ (2 * Real.pi)} = 0 := by
    have := Measure.nullSingletonClass_hausdorff ℂ (show (0 : ℝ) < 1 by norm_num)
    exact measure_singleton _
  exact measure_mono_null hB_cover (measure_union_null hT_img hsing)

/-- **Positivity form of the F. and M. Riesz Theorem for rectifiable Jordan domains.** Under the
same hypotheses, every `E ⊆ frontier Ω` with `0 < μH[1] E` has positive harmonic measure
`0 < dirichletHarmonicMeasure Ω a E`. -/
theorem dirichletHarmonicMeasure_pos_of_hausdorffMeasure_one_pos {Ω : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩreg : IsDirichletRegular Ω) (hΩJ : TauCeti.IsJordanCurve (frontier Ω))
    (hΩfin : (μH[1] : Measure ℂ) (frontier Ω) < (⊤ : ℝ≥0∞)) {a : ℂ} (ha : a ∈ Ω)
    {E : Set ℂ} (hE : E ⊆ frontier Ω) (hpos : 0 < (μH[1] : Measure ℂ) E) :
    0 < dirichletHarmonicMeasure Ω a E := by
  by_contra hle
  push Not at hle
  exact hpos.ne'
    (hausdorffMeasure_one_eq_zero_of_dirichletHarmonicMeasure_eq_zero
      hΩo hΩc hΩb hΩreg hΩJ hΩfin ha hE (le_antisymm hle bot_le))

end PaperLib.Complex
