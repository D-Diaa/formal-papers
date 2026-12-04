/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Basic
import PaperLib.Geometry.StrebelDessinModuli.ConformalMetric
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Poisson
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Harmonic Dipoles and Meromorphic 1-Forms on Compact Riemann Surfaces

On any compact connected Hausdorff Riemann surface `X` and any marked point `p₀ : X`, we prove the
existence of a meromorphic `1`-form `α : OneForm X` holomorphic on `X \ {p₀}` whose local
coefficient in `chartAt ℂ p₀` has a double pole with zero residue:
`α.coeff (chartAt ℂ p₀) z = -((z - z₀)⁻¹ ^ 2) + g z` for an analytic function `g` on a disk around
`z₀ = chartAt ℂ p₀ p₀`.

The construction uses the smooth conformal metric and 2D Laplacian conformal invariance from
`ConformalMetric`, an odd radial bump cutoff around `z₀` producing a smooth zero-mean right-hand
side `f`, Lax–Milgram solvability of the weak Poisson equation in `H¹(X, g)`, Weyl's lemma in
coordinate charts, and `HarmonicAt.analyticAt_complex_partial`.

## Main definitions and results

* `TauCeti.RiemannSurface.harmonicOneForm`: the `(1, 0)`-differential `∂u = (∂₁u - i ∂_i u) dz` of
  a real-valued function on a Riemann surface.
* `TauCeti.RiemannSurface.exists_dipole_oneForm`: existence of a meromorphic `1`-form holomorphic
  away from `p₀` with a double pole of zero residue at `p₀`.
-/

public noncomputable section

open Bundle Complex Filter InnerProductSpace Laplacian MeasureTheory Metric
  Riemannian.Tensor Set TauCeti TauCeti.Manifold TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Manifold Matrix

namespace TauCeti.RiemannSurface

/-! ### Section 1: The `(1, 0)`-form of a real function on a Riemann surface -/

section HarmonicOneForm

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The `(1, 0)`-differential `∂u = (∂₁u - i ∂_i u) dz` associated to a real-valued function `u`
on a Riemann surface `X`, computed in the preferred chart at each point. -/
@[expose] def harmonicOneForm (u : X → ℝ) : OneForm X := fun x ↦
  ((fderiv ℝ (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) 1 : ℂ) -
    I * (fderiv ℝ (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) I : ℂ)) •
    mvfderiv 𝓘(ℂ) (chartAt ℂ x) x

/-- Pointwise evaluation formula for `harmonicOneForm`. -/
@[simp]
theorem harmonicOneForm_apply (u : X → ℝ) (x : X) :
    harmonicOneForm u x =
      ((fderiv ℝ (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) 1 : ℂ) -
        I * (fderiv ℝ (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) I : ℂ)) •
        mvfderiv 𝓘(ℂ) (chartAt ℂ x) x :=
  rfl

/-- The `(1, 0)`-differential of a constant real function vanishes identically. -/
@[simp]
theorem harmonicOneForm_const (c : ℝ) :
    harmonicOneForm (fun _ : X ↦ c) = 0 := by
  ext x
  simp [harmonicOneForm, Function.comp_def]

/-- Complex-chain-rule formula for the coefficient of `harmonicOneForm u` in any holomorphic chart
`e` at a point `w ∈ e.target` where `u ∘ e.symm` is real-differentiable. -/
theorem harmonicOneForm_coeff_eq [IsManifold 𝓘(ℂ) 1 X] {u : X → ℝ}
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    {w : ℂ} (hw : w ∈ e.target) (hu : DifferentiableAt ℝ (u ∘ e.symm) w) :
    (harmonicOneForm u).coeff e w =
      (fderiv ℝ (u ∘ e.symm) w 1 : ℂ) - I * (fderiv ℝ (u ∘ e.symm) w I : ℂ) := by
  set x : X := e.symm w
  have hx : x ∈ e.source := e.map_target hw
  have hwx : e x = w := e.right_inv hw
  set e₀ := chartAt ℂ x
  have he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X := IsManifold.chart_mem_maximalAtlas x
  have hx₀ : x ∈ e₀.source := mem_chart_source ℂ x
  have hψ : AnalyticAt ℂ (e₀ ∘ e.symm) w := by
    rw [← hwx]
    exact TauCeti.analyticAt_symm_trans he he₀ hx hx₀
  have hψ_diff : DifferentiableAt ℂ (e₀ ∘ e.symm) w := hψ.differentiableAt
  have hψ_r : DifferentiableAt ℝ (e₀ ∘ e.symm) w := hψ_diff.restrictScalars ℝ
  have hψ_eq : (e₀ ∘ e.symm) w = e₀ x := rfl
  have hψ_inv : AnalyticAt ℂ (e ∘ e₀.symm) (e₀ x) :=
    TauCeti.analyticAt_symm_trans he₀ he hx₀ hx
  have hψ_inv_r : DifferentiableAt ℝ (e ∘ e₀.symm) (e₀ x) :=
    hψ_inv.differentiableAt.restrictScalars ℝ
  have hcomp_ev : u ∘ e₀.symm =ᶠ[𝓝 (e₀ x)] (u ∘ e.symm) ∘ (e ∘ e₀.symm) := by
    have hmem : e₀.symm ⁻¹' e.source ∈ 𝓝 (e₀ x) := by
      have hsrc : e₀.symm (e₀ x) ∈ e.source := by rwa [e₀.left_inv hx₀]
      exact (e₀.continuousAt_symm (e₀.map_source hx₀)).preimage_mem_nhds
        (e.open_source.mem_nhds hsrc)
    filter_upwards [e₀.open_target.mem_nhds (e₀.map_source hx₀), hmem] with z hz hze
    simp only [Function.comp_apply, e.left_inv hze]
  have hu₀ : DifferentiableAt ℝ (u ∘ e₀.symm) (e₀ x) := by
    have hcomp : DifferentiableAt ℝ ((u ∘ e.symm) ∘ (e ∘ e₀.symm)) (e₀ x) := by
      refine DifferentiableAt.comp (e₀ x) ?_ hψ_inv_r
      simpa only [Function.comp_apply, e₀.left_inv hx₀, hwx] using hu
    exact hcomp.congr_of_eventuallyEq hcomp_ev
  have hev : u ∘ e.symm =ᶠ[𝓝 w] (u ∘ e₀.symm) ∘ (e₀ ∘ e.symm) := by
    have hmem : e.symm ⁻¹' e₀.source ∈ 𝓝 w :=
      (e.continuousAt_symm hw).preimage_mem_nhds (e₀.open_source.mem_nhds hx₀)
    filter_upwards [e.open_target.mem_nhds hw, hmem] with z hz hz₀
    simp only [Function.comp_apply, e₀.left_inv hz₀]
  have hfderiv : fderiv ℝ (u ∘ e.symm) w =
      (fderiv ℝ (u ∘ e₀.symm) (e₀ x)).comp (fderiv ℝ (e₀ ∘ e.symm) w) := by
    rw [hev.fderiv_eq, fderiv_comp w (by simpa only [hψ_eq] using hu₀) hψ_r, hψ_eq]
  set c : ℂ := deriv (e₀ ∘ e.symm) w
  have hψ_apply (v : ℂ) : fderiv ℝ (e₀ ∘ e.symm) w v = c * v := by
    rw [hψ_diff.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars',
      fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
  have h1 : fderiv ℝ (u ∘ e.symm) w 1 =
      c.re * fderiv ℝ (u ∘ e₀.symm) (e₀ x) 1 + c.im * fderiv ℝ (u ∘ e₀.symm) (e₀ x) I := by
    rw [hfderiv, ContinuousLinearMap.comp_apply, hψ_apply 1, mul_one]
    have hdecomp : c = c.re • (1 : ℂ) + c.im • I := by apply Complex.ext <;> simp
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hI : fderiv ℝ (u ∘ e.symm) w I =
      (-c.im) * fderiv ℝ (u ∘ e₀.symm) (e₀ x) 1 + c.re * fderiv ℝ (u ∘ e₀.symm) (e₀ x) I := by
    rw [hfderiv, ContinuousLinearMap.comp_apply, hψ_apply I]
    have hdecomp : c * I = (-c.im) • (1 : ℂ) + c.re • I := by apply Complex.ext <;> simp
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hcoeff₀ : (harmonicOneForm u).coeff e₀ (e₀ x) =
      (fderiv ℝ (u ∘ e₀.symm) (e₀ x) 1 : ℂ) - I * (fderiv ℝ (u ∘ e₀.symm) (e₀ x) I : ℂ) := by
    rw [OneForm.coeff_eq_iff _ he₀ hx₀]
    rfl
  rw [← hwx, OneForm.coeff_eq_coeff_mul_deriv _ he₀ he hx₀ hx, hcoeff₀, hwx, h1, hI]
  have hc : c = (c.re : ℂ) + (c.im : ℂ) * I := (Complex.re_add_im c).symm
  push_cast
  calc
    ((fderiv ℝ (u ∘ e₀.symm) (e₀ x) 1 : ℂ) - I * (fderiv ℝ (u ∘ e₀.symm) (e₀ x) I : ℂ)) * c
        = ((fderiv ℝ (u ∘ e₀.symm) (e₀ x) 1 : ℂ) -
            I * (fderiv ℝ (u ∘ e₀.symm) (e₀ x) I : ℂ)) * ((c.re : ℂ) + (c.im : ℂ) * I) := by
          rw [← hc]
    _ = ((c.re : ℂ) * (fderiv ℝ (u ∘ e₀.symm) (e₀ x) 1 : ℂ) +
          (c.im : ℂ) * (fderiv ℝ (u ∘ e₀.symm) (e₀ x) I : ℂ)) -
        I * (-(c.im : ℂ) * (fderiv ℝ (u ∘ e₀.symm) (e₀ x) 1 : ℂ) +
          (c.re : ℂ) * (fderiv ℝ (u ∘ e₀.symm) (e₀ x) I : ℂ)) := by
          ring_nf
          simp only [I_sq]
          ring

/-- Complex partial derivative of the real part of a holomorphic function `F` equals `deriv F`. -/
private theorem complex_partial_re_eq_deriv {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℂ F z) :
    (fderiv ℝ (fun w ↦ (F w).re) z 1 : ℂ) - I * (fderiv ℝ (fun w ↦ (F w).re) z I : ℂ) =
      deriv F z := by
  have hcomp : fderiv ℝ (fun w ↦ (F w).re) z =
      Complex.reCLM.comp (fderiv ℝ F z) := by
    change fderiv ℝ (Complex.reCLM ∘ F) z = Complex.reCLM.comp (fderiv ℝ F z)
    simpa only [ContinuousLinearMap.fderiv] using
      fderiv_comp z Complex.reCLM.differentiableAt (hF.restrictScalars ℝ)
  have happly (v : ℂ) : fderiv ℝ (fun w ↦ (F w).re) z v = (deriv F z * v).re := by
    rw [hcomp, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, hF.fderiv_restrictScalars ℝ,
      ContinuousLinearMap.coe_restrictScalars', fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
  rw [happly 1, happly I, mul_one, mul_I_re]
  push_cast
  have hre := Complex.re_add_im (deriv F z)
  rw [mul_comm I]
  linear_combination hre

end HarmonicOneForm

/-! ### Section 2: Odd radial dipole cutoff, Poisson solve, and Weyl gluing -/

/-- The Laplacian of a negated function is the negative of its Laplacian. -/
private theorem laplacian_neg (f : ℂ → ℝ) (z : ℂ) : Δ (-f) z = -Δ f z := by
  have h1 : fderiv ℝ (-f) = -fderiv ℝ f := by
    funext w
    exact fderiv_neg
  have h2 : fderiv ℝ (fderiv ℝ (-f)) z = -fderiv ℝ (fderiv ℝ f) z := by
    rw [h1]
    exact fderiv_neg
  rw [laplacian_eq_traceL, laplacian_eq_traceL, h2, map_neg]

/-- Odd radial cutoff `H` of `z ↦ ((z - z₀)⁻¹).re` and its smooth compactly-supported zero-mean
Laplacian `F` on `ℂ`. -/
private theorem exists_odd_dipole_cutoff (z₀ : ℂ) {R : ℝ} (hR_pos : 0 < R) :
    ∃ (H F : ℂ → ℝ),
      Measurable H ∧
      (∀ z : ℂ, z ≠ z₀ → ContDiffAt ℝ ∞ H z) ∧
      (∀ z ∈ closedBall z₀ (R / 4), H z = ((z - z₀)⁻¹).re) ∧
      (∀ z, z ∉ closedBall z₀ (R / 2) → H =ᶠ[𝓝 z] 0) ∧
      (∀ z : ℂ, z ≠ z₀ → F z = Δ H z) ∧
      (∀ z ∈ ball z₀ (R / 4), F z = 0) ∧
      ContDiff ℝ ∞ F ∧
      (∀ z, z ∉ closedBall z₀ (R / 2) → F z = 0) ∧
      ∫ z, F z ∂((Module.finBasis ℝ ℂ).addHaar) = 0 := by
  classical
  set μC : Measure ℂ := (Module.finBasis ℝ ℂ).addHaar
  have hR4_pos : 0 < R / 4 := by positivity
  let χ : ContDiffBump z₀ := ⟨R / 4, R / 2, hR4_pos, by linarith⟩
  let H : ℂ → ℝ := fun z ↦ χ z * ((z - z₀)⁻¹).re
  have hH_odd (w : ℂ) : H (z₀ - w) = -H (z₀ + w) := by
    simp only [H, χ.sub w, sub_sub_cancel_left, add_sub_cancel_left, inv_neg, neg_re, mul_neg]
  have hH_cinfty : ∀ z : ℂ, z ≠ z₀ → ContDiffAt ℝ ∞ H z := by
    intro z hz
    have hinv : ContDiffAt ℝ ∞ (fun w : ℂ ↦ (w - z₀)⁻¹) z :=
      (((contDiffAt_id (𝕜 := ℂ)).sub contDiffAt_const).inv
        (sub_ne_zero.mpr hz)).restrict_scalars ℝ
    exact χ.contDiff.contDiffAt.mul (Complex.reCLM.contDiff.contDiffAt.comp z hinv)
  have hH_eq_inv : ∀ z ∈ closedBall z₀ (R / 4), H z = ((z - z₀)⁻¹).re := by
    intro z hz
    simp only [H, χ.one_of_mem_closedBall hz, one_mul]
  have hH_harm : ∀ z ∈ ball z₀ (R / 4), z ≠ z₀ → HarmonicAt H z := by
    intro z hz hne
    have hev : H =ᶠ[𝓝 z] fun w ↦ ((w - z₀)⁻¹).re := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact hH_eq_inv w (ball_subset_closedBall hw)
    have hana : AnalyticAt ℂ (fun w : ℂ ↦ (w - z₀)⁻¹) z :=
      (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hne)
    exact (harmonicAt_congr_nhds hev).2 hana.harmonicAt_re
  have hH_zero_off : ∀ z, z ∉ closedBall z₀ (R / 2) → H =ᶠ[𝓝 z] 0 := by
    intro z hz
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
    have hnot : w ∉ Function.support χ := by
      rw [χ.support_eq]
      exact fun h ↦ hw (ball_subset_closedBall h)
    simp only [H, Function.notMem_support.1 hnot, zero_mul, Pi.zero_apply]
  let F : ℂ → ℝ := fun z ↦ if z ∈ ball z₀ (R / 4) then 0 else Δ H z
  have hF_eq_ΔH (z : ℂ) (hz : z ≠ z₀) : F z = Δ H z := by
    by_cases hmem : z ∈ ball z₀ (R / 4)
    · simp only [F, hmem, ↓reduceIte]
      exact ((hH_harm z hmem hz).2.self_of_nhds).symm
    · simp only [F, hmem, ↓reduceIte]
  have hF_zero_ball : ∀ z ∈ ball z₀ (R / 4), F z = 0 := fun z hz ↦ by
    simp only [F, hz, ↓reduceIte]
  have hF_cinfty : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hmem : z ∈ ball z₀ (R / 4)
    · have hev : F =ᶠ[𝓝 z] 0 :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hmem) fun w hw ↦ by
          simp only [F, hw, ↓reduceIte, Pi.zero_apply]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hne : z ≠ z₀ := fun h ↦ hmem (h ▸ mem_ball_self hR4_pos)
      have hev : F =ᶠ[𝓝 z] Δ H :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds hne) fun w hw ↦ hF_eq_ΔH w hw
      have hH_n : ContDiffAt ℝ ∞ H z := hH_cinfty z hne
      have hD1 : ContDiffAt ℝ ∞ (fderiv ℝ H) z :=
        hH_n.fderiv_right (m := ∞) (by simp)
      have hD2 : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ H)) z :=
        hD1.fderiv_right (m := ∞) (by simp)
      have hΔ : ContDiffAt ℝ ∞ (Δ H) z := by
        have heq : Δ H = TauCeti.traceL ∘ fderiv ℝ (fderiv ℝ H) :=
          funext (laplacian_eq_traceL H)
        rw [heq]
        exact TauCeti.traceL.contDiff.contDiffAt.comp z hD2
      exact hΔ.congr_of_eventuallyEq hev
  have hF_zero_off : ∀ z, z ∉ closedBall z₀ (R / 2) → F z = 0 := by
    intro z hz
    by_cases hmem : z ∈ ball z₀ (R / 4)
    · simp only [F, hmem, ↓reduceIte]
    · simp only [F, hmem, ↓reduceIte]
      rw [laplacian_eq_traceL, (hH_zero_off z hz).fderiv.fderiv_eq]
      simp
  let τ : ℂ ≃ᵃⁱ[ℝ] ℂ :=
    (LinearIsometryEquiv.neg ℝ (E := ℂ)).toAffineIsometryEquiv.trans
      (AffineIsometryEquiv.constVAdd ℝ ℂ (z₀ + z₀))
  have hτ_apply (z : ℂ) : τ z = (z₀ + z₀) + (-z) := rfl
  have hH_comp_τ : H ∘ τ = -H := by
    funext z
    have h1 : τ z = z₀ - (z - z₀) := by rw [hτ_apply]; ring
    have h2 : z = z₀ + (z - z₀) := by ring
    simp only [Function.comp_apply, Pi.neg_apply, h1]
    conv_rhs => rw [h2]
    exact hH_odd (z - z₀)
  have hF_odd (z : ℂ) : F (τ z) = -F z := by
    by_cases hz : z = z₀
    · rw [hz]
      have hτz : τ z₀ = z₀ := by rw [hτ_apply]; ring
      rw [hτz]
      simp only [F, mem_ball_self hR4_pos, ↓reduceIte, neg_zero]
    · have hτne : τ z ≠ z₀ := by
        intro heq
        apply hz
        rw [hτ_apply] at heq
        linear_combination -heq
      rw [hF_eq_ΔH (τ z) hτne, hF_eq_ΔH z hz]
      have hlap := congrFun (TauCeti.laplacian_comp_affineIsometryEquiv_right τ H) z
      rw [hH_comp_τ, laplacian_neg] at hlap
      exact hlap.symm
  have hF_int_zero : ∫ z, F z ∂μC = 0 := by
    have h1 : ∫ z, F z ∂μC = ∫ z, F (τ z) ∂μC := by
      have ha := integral_add_left_eq_self (μ := μC) F (z₀ + z₀)
      have hn := integral_neg_eq_self (μ := μC) (fun z : ℂ ↦ F ((z₀ + z₀) + z))
      calc
        ∫ z, F z ∂μC = ∫ z, F ((z₀ + z₀) + z) ∂μC := ha.symm
        _ = ∫ z, F ((z₀ + z₀) + -z) ∂μC := hn.symm
        _ = ∫ z, F (τ z) ∂μC := rfl
    have h2 : ∫ z, F (τ z) ∂μC = -(∫ z, F z ∂μC) := by
      simp_rw [hF_odd, integral_neg]
    linarith
  have hH_meas : Measurable H :=
    χ.continuous.measurable.mul
      (Complex.continuous_re.measurable.comp ((measurable_id.sub measurable_const).inv))
  exact ⟨H, F, hH_meas, hH_cinfty, hH_eq_inv, hH_zero_off, hF_eq_ΔH, hF_zero_ball, hF_cinfty,
    hF_zero_off, hF_int_zero⟩

/-- Away from the marked pole `α₀`, the sum `w₀ + h₀` of the weak Poisson solution and the pushed
dipole cutoff is weakly harmonic in every punctured coordinate chart `Ωpunct α`. -/
private theorem weaklyHarmonicOn_add_away
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    (hreal : IsManifold 𝓘(ℝ, ℂ) ∞ X)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x))
    (hI : ∀ (x : X) (u v : ℂ),
      g.inner x ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm (I * u))
        ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm (I * v)) =
      g.inner x ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm u)
        ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm v))
    (α₀ : WithMetric g) {R : ℝ} (hR_pos : 0 < R)
    (hcb2_sub : closedBall (extChartAt 𝓘(ℝ, ℂ) α₀ α₀) (R / 2) ⊆ (extChartAt 𝓘(ℝ, ℂ) α₀).target)
    {H F : ℂ → ℝ}
    (hH_cinfty : ∀ z : ℂ, z ≠ extChartAt 𝓘(ℝ, ℂ) α₀ α₀ → ContDiffAt ℝ ∞ H z)
    (hH_zero_off : ∀ z, z ∉ closedBall (extChartAt 𝓘(ℝ, ℂ) α₀ α₀) (R / 2) → H =ᶠ[𝓝 z] 0)
    (hF_eq_ΔH : ∀ z : ℂ, z ≠ extChartAt 𝓘(ℝ, ℂ) α₀ α₀ → F z = Δ H z)
    {w₀ h₀ f : WithMetric g → ℝ}
    (hh₀_src : ∀ x ∈ (chartAt ℂ α₀).source, h₀ x = H (extChartAt 𝓘(ℝ, ℂ) α₀ x))
    (hh₀_nsrc : ∀ x ∉ (chartAt ℂ α₀).source, h₀ x = 0)
    (hf_src : ∀ x ∈ (chartAt ℂ α₀).source, f x =
      (Real.sqrt stdGramMatrix.det * F (extChartAt 𝓘(ℝ, ℂ) α₀ x)) /
        chartVolumeDensity (I := 𝓘(ℝ, ℂ)) α₀ x)
    (hf_nsrc : ∀ x ∉ (chartAt ℂ α₀).source, f x = 0)
    (hw₀_meas : Measurable w₀)
    (hw₀_int : Integrable w₀ (riemannianVolume 𝓘(ℝ, ℂ) (WithMetric g)))
    (hw₀_weak : ∀ Φ : C^∞⟮𝓘(ℝ, ℂ), WithMetric g; ℝ⟯,
      ∫ x, w₀ x * -laplaceBeltrami 𝓘(ℝ, ℂ) Φ x ∂(riemannianVolume 𝓘(ℝ, ℂ) (WithMetric g)) =
        ∫ x, f x * Φ x ∂(riemannianVolume 𝓘(ℝ, ℂ) (WithMetric g)))
    (hh₀_cont_away : ∀ y : WithMetric g, y ≠ α₀ → ContinuousAt h₀ y)
    (α : WithMetric g) (Ωp : Opens ℂ)
    (hΩp : (Ωp : Set ℂ) = (extChartAt 𝓘(ℝ, ℂ) α).target ∩ (extChartAt 𝓘(ℝ, ℂ) α).symm ⁻¹' {α₀}ᶜ) :
    WeaklyHarmonicOn ((Module.finBasis ℝ ℂ).addHaar) Ωp
      ((w₀ + h₀) ∘ (extChartAt 𝓘(ℝ, ℂ) α).symm) := by
  classical
  let M := WithMetric g
  let _ : T2Space M := (WithMetric.homeomorph g).symm.t2Space
  let _ : IsManifold 𝓘(ℝ, ℂ) 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) 1 ℂ (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  set μM : Measure M := riemannianVolume 𝓘(ℝ, ℂ) M
  set μC : Measure ℂ := (Module.finBasis ℝ ℂ).addHaar
  set z₀ : ℂ := extChartAt 𝓘(ℝ, ℂ) α₀ α₀
  have hz₀_mem : z₀ ∈ (extChartAt 𝓘(ℝ, ℂ) α₀).target := mem_extChartAt_target α₀
  have hΩp_sub : (Ωp : Set ℂ) ⊆ (extChartAt 𝓘(ℝ, ℂ) α).target := hΩp.le.trans inter_subset_left
  have hK₂_compact : IsCompact ((extChartAt 𝓘(ℝ, ℂ) α₀).symm '' closedBall z₀ (R / 2)) :=
    (isCompact_closedBall z₀ (R / 2)).image_of_continuousOn
      ((continuousOn_extChartAt_symm α₀).mono hcb2_sub)
  have hnot_src_imp_not_K₂ : ∀ x : M, x ∉ (chartAt ℂ α₀).source →
      x ∉ (extChartAt 𝓘(ℝ, ℂ) α₀).symm '' closedBall z₀ (R / 2) := by
    rintro x hx ⟨z, hz, rfl⟩
    apply hx
    rw [← extChartAt_source (I := 𝓘(ℝ, ℂ))]
    exact (extChartAt 𝓘(ℝ, ℂ) α₀).map_target (hcb2_sub hz)
  have hnot_K₂_imp_not_cb2 : ∀ x : M, x ∈ (chartAt ℂ α₀).source →
      x ∉ (extChartAt 𝓘(ℝ, ℂ) α₀).symm '' closedBall z₀ (R / 2) →
      extChartAt 𝓘(ℝ, ℂ) α₀ x ∉ closedBall z₀ (R / 2) := by
    intro x hxsrc hxK hmem
    exact hxK ⟨extChartAt 𝓘(ℝ, ℂ) α₀ x, hmem,
      (extChartAt 𝓘(ℝ, ℂ) α₀).left_inv (by rwa [extChartAt_source])⟩
  have hne_α₀_imp_ne_z₀ : ∀ x : M, x ∈ (chartAt ℂ α₀).source → x ≠ α₀ →
      extChartAt 𝓘(ℝ, ℂ) α₀ x ≠ z₀ := by
    intro x hxsrc hne heq
    apply hne
    have h1 := (extChartAt 𝓘(ℝ, ℂ) α₀).left_inv (by rwa [extChartAt_source])
    have h2 := (extChartAt 𝓘(ℝ, ℂ) α₀).left_inv (mem_extChartAt_source α₀)
    calc
      x = (extChartAt 𝓘(ℝ, ℂ) α₀).symm (extChartAt 𝓘(ℝ, ℂ) α₀ x) := h1.symm
      _ = (extChartAt 𝓘(ℝ, ℂ) α₀).symm (extChartAt 𝓘(ℝ, ℂ) α₀ α₀) := by rw [heq]
      _ = α₀ := h2
  have hloc_w : LocallyIntegrableOn (w₀ ∘ (extChartAt 𝓘(ℝ, ℂ) α).symm) Ωp μC :=
    locallyIntegrableOn_comp_extChartAt_symm hreal g α Ωp.isOpen hΩp_sub hw₀_meas hw₀_int
  have hloc_h : LocallyIntegrableOn (h₀ ∘ (extChartAt 𝓘(ℝ, ℂ) α).symm) Ωp μC := by
    refine ContinuousOn.locallyIntegrableOn ?_ Ωp.isOpen.measurableSet
    intro z hz
    rw [hΩp] at hz
    have hsymm_c : ContinuousAt (extChartAt 𝓘(ℝ, ℂ) α).symm z :=
      (continuousOn_extChartAt_symm α).continuousAt ((isOpen_extChartAt_target α).mem_nhds hz.1)
    exact ((hh₀_cont_away _ hz.2).comp hsymm_c).continuousWithinAt
  refine weaklyHarmonicOn_iff.2 ⟨hloc_w.add hloc_h, fun φ ↦ ?_⟩
  set Φ := pushTestFn hreal g α hΩp_sub φ
  set KM := (extChartAt 𝓘(ℝ, ℂ) α).symm '' tsupport (φ : ℂ → ℝ)
  have hKM_compact : IsCompact KM :=
    φ.hasCompactSupport.image_of_continuousOn
      ((continuousOn_extChartAt_symm α).mono (φ.tsupport_subset.trans hΩp_sub))
  have hα₀_not_KM : α₀ ∉ KM := by
    rintro ⟨z, hz, heq⟩
    have hz' : z ∈ (Ωp : Set ℂ) := φ.tsupport_subset hz
    rw [hΩp] at hz'
    exact hz'.2 heq
  set Vopen : Set M := (chartAt ℂ α₀).source ∩ KMᶜ
  have hVopen : IsOpen Vopen :=
    (chartAt ℂ α₀).open_source.inter hKM_compact.isClosed.isOpen_compl
  have hpre_open : IsOpen ((extChartAt 𝓘(ℝ, ℂ) α₀).target ∩
      (extChartAt 𝓘(ℝ, ℂ) α₀).symm ⁻¹' Vopen) :=
    (continuousOn_extChartAt_symm α₀).isOpen_inter_preimage
      (isOpen_extChartAt_target α₀) hVopen
  have hz₀_pre : z₀ ∈ (extChartAt 𝓘(ℝ, ℂ) α₀).target ∩
      (extChartAt 𝓘(ℝ, ℂ) α₀).symm ⁻¹' Vopen := by
    refine ⟨hz₀_mem, ?_⟩
    change (extChartAt 𝓘(ℝ, ℂ) α₀).symm z₀ ∈ Vopen
    rw [(extChartAt 𝓘(ℝ, ℂ) α₀).left_inv (mem_extChartAt_source α₀)]
    exact ⟨mem_chart_source ℂ α₀, hα₀_not_KM⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 (hpre_open.mem_nhds hz₀_pre)
  set δ : ℝ := min δ₀ (R / 8)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by positivity)
  have hcbδ_sub : closedBall z₀ δ ⊆ (extChartAt 𝓘(ℝ, ℂ) α₀).target ∩
      (extChartAt 𝓘(ℝ, ℂ) α₀).symm ⁻¹' Vopen :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans hδ₀_sub
  let η : ContDiffBump z₀ := ⟨δ / 2, δ, half_pos hδ_pos, half_lt_self hδ_pos⟩
  let h_cut : M → ℝ := fun x ↦
    if x ∈ (chartAt ℂ α₀).source then
      (1 - η (extChartAt 𝓘(ℝ, ℂ) α₀ x)) * H (extChartAt 𝓘(ℝ, ℂ) α₀ x)
    else 0
  have hcut_eq_h₀ : ∀ x, x ∉ (extChartAt 𝓘(ℝ, ℂ) α₀).symm '' closedBall z₀ δ →
      h_cut x = h₀ x := by
    intro x hx
    by_cases hxsrc : x ∈ (chartAt ℂ α₀).source
    · rw [hh₀_src x hxsrc]
      simp only [h_cut, hxsrc, ↓reduceIte]
      have hnot : extChartAt 𝓘(ℝ, ℂ) α₀ x ∉ closedBall z₀ δ := fun hmem ↦
        hx ⟨extChartAt 𝓘(ℝ, ℂ) α₀ x, hmem,
          (extChartAt 𝓘(ℝ, ℂ) α₀).left_inv (by rwa [extChartAt_source])⟩
      have hη0 : η (extChartAt 𝓘(ℝ, ℂ) α₀ x) = 0 := by
        apply Function.notMem_support.1
        rw [η.support_eq]
        exact fun h ↦ hnot (ball_subset_closedBall h)
      rw [hη0, sub_zero, one_mul]
    · rw [hh₀_nsrc x hxsrc]
      simp only [h_cut, hxsrc, ↓reduceIte]
  have hKM_disj : ∀ x ∈ KM, x ∉ (extChartAt 𝓘(ℝ, ℂ) α₀).symm '' closedBall z₀ δ := by
    intro x hxKM ⟨z, hz, heq⟩
    have hV := (hcbδ_sub hz).2
    rw [mem_preimage, heq] at hV
    exact hV.2 hxKM
  have hcut_zero_off_K₂ : ∀ x : M, x ∉ (chartAt ℂ α₀).source → h_cut =ᶠ[𝓝 x] 0 := by
    intro x hxsrc
    filter_upwards
      [hK₂_compact.isClosed.isOpen_compl.mem_nhds (hnot_src_imp_not_K₂ x hxsrc)] with y hy
    by_cases hysrc : y ∈ (chartAt ℂ α₀).source
    · simp only [h_cut, hysrc, ↓reduceIte, Pi.zero_apply]
      have hH0 : H (extChartAt 𝓘(ℝ, ℂ) α₀ y) = 0 :=
        (hH_zero_off _ (hnot_K₂_imp_not_cb2 y hysrc hy)).self_of_nhds
      rw [hH0, mul_zero]
    · simp only [h_cut, hysrc, ↓reduceIte, Pi.zero_apply]
  have hcut_smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) 2 h_cut := by
    intro x
    by_cases hxα : x = α₀
    · rw [hxα]
      have hU : (extChartAt 𝓘(ℝ, ℂ) α₀).source ∩
          (extChartAt 𝓘(ℝ, ℂ) α₀) ⁻¹' ball z₀ (δ / 2) ∈ 𝓝 α₀ :=
        (isOpen_extChartAt_preimage' α₀ isOpen_ball).mem_nhds
          ⟨mem_extChartAt_source α₀, mem_ball_self (half_pos hδ_pos)⟩
      have hev : h_cut =ᶠ[𝓝 α₀] 0 := by
        filter_upwards [hU] with y ⟨hysrc, hyb⟩
        have hysrc' : y ∈ (chartAt ℂ α₀).source := by rwa [← extChartAt_source (I := 𝓘(ℝ, ℂ))]
        simp only [h_cut, hysrc', ↓reduceIte, η.one_of_mem_closedBall (ball_subset_closedBall hyb),
          sub_self, zero_mul, Pi.zero_apply]
      exact contMDiffAt_const.congr_of_eventuallyEq hev
    · by_cases hxsrc : x ∈ (chartAt ℂ α₀).source
      · have hev : h_cut =ᶠ[𝓝 x]
            (fun z ↦ (1 - η z) * H z) ∘ extChartAt 𝓘(ℝ, ℂ) α₀ :=
          Filter.eventually_of_mem ((chartAt ℂ α₀).open_source.mem_nhds hxsrc) fun y hy ↦ by
            simp only [h_cut, hy, ↓reduceIte, Function.comp_apply]
        have hfun_c : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) 2 (fun z ↦ (1 - η z) * H z)
            (extChartAt 𝓘(ℝ, ℂ) α₀ x) :=
          contMDiffAt_iff_contDiffAt.2
            (((contDiffAt_const.sub η.contDiff.contDiffAt).mul
              (hH_cinfty _ (hne_α₀_imp_ne_z₀ x hxsrc hxα))).of_le (by simp))
        have he_c : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 2 (extChartAt 𝓘(ℝ, ℂ) α₀) x :=
          (contMDiffOn_extChartAt (I := 𝓘(ℝ, ℂ)) (n := 2) (x := α₀)).contMDiffAt
            ((chartAt ℂ α₀).open_source.mem_nhds hxsrc)
        exact (hfun_c.comp x he_c).congr_of_eventuallyEq hev
      · exact contMDiffAt_const.congr_of_eventuallyEq (hcut_zero_off_K₂ x hxsrc)
  have hΔcut_eq_f : ∀ x ∈ KM, laplaceBeltrami 𝓘(ℝ, ℂ) h_cut x = f x := by
    intro x hxKM
    have hx_notδ : x ∉ (extChartAt 𝓘(ℝ, ℂ) α₀).symm '' closedBall z₀ δ := hKM_disj x hxKM
    have hx_ne : x ≠ α₀ := fun h ↦ hα₀_not_KM (h ▸ hxKM)
    by_cases hxsrc : x ∈ (chartAt ℂ α₀).source
    · rw [hf_src x hxsrc]
      have hρ_pos := chartVolumeDensity_pos (I := 𝓘(ℝ, ℂ)) α₀
        (by simpa only [TangentBundle.trivializationAt_baseSet] using hxsrc)
      have hconf := chartVolumeDensity_mul_laplaceBeltrami_eq hreal g hI α₀ hxsrc
        (hcut_smooth x)
      have hz_notδ : extChartAt 𝓘(ℝ, ℂ) α₀ x ∉ closedBall z₀ δ := fun hmem ↦
        hx_notδ ⟨extChartAt 𝓘(ℝ, ℂ) α₀ x, hmem,
          (extChartAt 𝓘(ℝ, ℂ) α₀).left_inv (by rwa [extChartAt_source])⟩
      have hcomp_ev :
          h_cut ∘ (extChartAt 𝓘(ℝ, ℂ) α₀).symm =ᶠ[𝓝 (extChartAt 𝓘(ℝ, ℂ) α₀ x)] H := by
        have hz_t : extChartAt 𝓘(ℝ, ℂ) α₀ x ∈ (extChartAt 𝓘(ℝ, ℂ) α₀).target :=
          (extChartAt 𝓘(ℝ, ℂ) α₀).map_source (by rwa [extChartAt_source])
        filter_upwards [(isOpen_extChartAt_target α₀).mem_nhds hz_t,
          isClosed_closedBall.isOpen_compl.mem_nhds hz_notδ] with z hzt hznd
        have hysrc : (extChartAt 𝓘(ℝ, ℂ) α₀).symm z ∈ (chartAt ℂ α₀).source := by
          rw [← extChartAt_source (I := 𝓘(ℝ, ℂ))]
          exact (extChartAt 𝓘(ℝ, ℂ) α₀).map_target hzt
        have hη0 : η z = 0 := by
          apply Function.notMem_support.1
          rw [η.support_eq]
          exact fun h ↦ hznd (ball_subset_closedBall h)
        simp only [Function.comp_apply, h_cut, hysrc, ↓reduceIte,
          (extChartAt 𝓘(ℝ, ℂ) α₀).right_inv hzt, hη0, sub_zero, one_mul]
      have hΔeq : Δ (h_cut ∘ (extChartAt 𝓘(ℝ, ℂ) α₀).symm) (extChartAt 𝓘(ℝ, ℂ) α₀ x) =
          Δ H (extChartAt 𝓘(ℝ, ℂ) α₀ x) := by
        rw [laplacian_eq_traceL, laplacian_eq_traceL, hcomp_ev.fderiv.fderiv_eq]
      rw [hΔeq, ← hF_eq_ΔH _ (hne_α₀_imp_ne_z₀ x hxsrc hx_ne)] at hconf
      exact (eq_div_iff hρ_pos.ne').2 (by linarith)
    · rw [hf_nsrc x hxsrc]
      have hnot_tsup : x ∉ tsupport h_cut :=
        notMem_tsupport_iff_eventuallyEq.2 (hcut_zero_off_K₂ x hxsrc)
      exact laplaceBeltrami_eq_zero_of_notMem_tsupport hreal g hnot_tsup
  have hgreen : ∫ x, Φ x * laplaceBeltrami 𝓘(ℝ, ℂ) h_cut x ∂μM =
      ∫ x, laplaceBeltrami 𝓘(ℝ, ℂ) Φ x * h_cut x ∂μM :=
    integral_mul_laplaceBeltrami_right_eq_left (I := 𝓘(ℝ, ℂ)) (M := M)
      (Φ.contMDiff.of_le (by simp)) (HasCompactSupport.of_compactSpace _) hcut_smooth
  have hRHS_eq : ∫ x, f x * Φ x ∂μM = ∫ x, h₀ x * laplaceBeltrami 𝓘(ℝ, ℂ) Φ x ∂μM := by
    have h1 : ∀ x, f x * Φ x = Φ x * laplaceBeltrami 𝓘(ℝ, ℂ) h_cut x := fun x ↦ by
      by_cases hxKM : x ∈ KM
      · rw [hΔcut_eq_f x hxKM, mul_comm]
      · have hΦ0 : Φ x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦
            hxKM (pushTestFn_tsupport_subset hreal g α hΩp_sub φ h)
        rw [hΦ0, mul_zero, zero_mul]
    have h2 : ∀ x, laplaceBeltrami 𝓘(ℝ, ℂ) Φ x * h_cut x =
        h₀ x * laplaceBeltrami 𝓘(ℝ, ℂ) Φ x := fun x ↦ by
      by_cases hxKM : x ∈ KM
      · rw [hcut_eq_h₀ x (hKM_disj x hxKM), mul_comm]
      · rw [laplaceBeltrami_eq_zero_of_notMem_tsupport hreal g fun h ↦
          hxKM (pushTestFn_tsupport_subset hreal g α hΩp_sub φ h), zero_mul, mul_zero]
    simp_rw [h1]
    rw [hgreen]
    simp_rw [h2]
  have hΔΦ_cont : Continuous (laplaceBeltrami 𝓘(ℝ, ℂ) (Φ : M → ℝ)) :=
    (contMDiff_laplaceBeltrami (I := 𝓘(ℝ, ℂ)) (n := 0) (m := ∞) (k := ∞)
      (by simp) (by simp) (Φ.contMDiff.of_le (by simp))).continuous
  have hint_w : Integrable (fun x ↦ w₀ x * -laplaceBeltrami 𝓘(ℝ, ℂ) Φ x) μM :=
    hw₀_int.mul_continuous_of_compactSpace hΔΦ_cont.neg
  have hint_h : Integrable (fun x ↦ h₀ x * -laplaceBeltrami 𝓘(ℝ, ℂ) Φ x) μM := by
    have heq : (fun x ↦ h₀ x * -laplaceBeltrami 𝓘(ℝ, ℂ) Φ x) =
        fun x ↦ h_cut x * -laplaceBeltrami 𝓘(ℝ, ℂ) Φ x := by
      funext x
      by_cases hxKM : x ∈ KM
      · rw [hcut_eq_h₀ x (hKM_disj x hxKM)]
      · rw [laplaceBeltrami_eq_zero_of_notMem_tsupport hreal g fun h ↦
          hxKM (pushTestFn_tsupport_subset hreal g α hΩp_sub φ h), neg_zero, mul_zero, mul_zero]
    rw [heq]
    exact (hcut_smooth.continuous.mul hΔΦ_cont.neg).integrable_of_compactSpace
  have hsum_zero : ∫ x, (w₀ + h₀) x * -laplaceBeltrami 𝓘(ℝ, ℂ) Φ x ∂μM = 0 := by
    have hsplit : ∀ x, (w₀ + h₀) x * -laplaceBeltrami 𝓘(ℝ, ℂ) Φ x =
        w₀ x * -laplaceBeltrami 𝓘(ℝ, ℂ) Φ x + h₀ x * -laplaceBeltrami 𝓘(ℝ, ℂ) Φ x := fun x ↦ by
      simp only [Pi.add_apply, add_mul]
    simp_rw [hsplit]
    rw [integral_add hint_w hint_h, hw₀_weak Φ, hRHS_eq]
    simp_rw [mul_neg, integral_neg]
    ring
  rw [integral_mul_neg_laplaceBeltrami_pushTestFn hreal g hI α hΩp_sub φ (w₀ + h₀)] at hsum_zero
  have hsqrt_ne : Real.sqrt stdGramMatrix.det ≠ 0 := (Real.sqrt_pos.2 stdGramMatrix_det_pos).ne'
  have h2 : ∫ z, Δ (φ : ℂ → ℝ) z * ((w₀ + h₀) ∘ (extChartAt 𝓘(ℝ, ℂ) α).symm) z ∂μC = 0 :=
    (mul_eq_zero.1 (neg_eq_zero.1 hsum_zero)).resolve_left hsqrt_ne
  simpa only [smul_eq_mul] using h2

/-- **Existence of a dipole meromorphic 1-form on a compact connected Riemann surface.**
Given any compact connected Hausdorff Riemann surface `X` and any point `p₀ : X`, there exists a
`1`-form `α : OneForm X` which is holomorphic away from `p₀`, and in the preferred chart at `p₀`
has principal part `-(z - z₀)⁻²` (a double pole with zero residue): there exist `r > 0` with
`Metric.ball z₀ r ⊆ (chartAt ℂ p₀).target` and `g : ℂ → ℂ` analytic on `Metric.ball z₀ r` such
that `α.coeff (chartAt ℂ p₀) z = -((z - z₀)⁻¹ ^ 2) + g z` for all `z ∈ Metric.ball z₀ r \ {z₀}`. -/
theorem exists_dipole_oneForm
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] (p₀ : X) :
    ∃ (α : OneForm X) (r : ℝ) (g : ℂ → ℂ),
      0 < r ∧ Metric.ball (chartAt ℂ p₀ p₀) r ⊆ (chartAt ℂ p₀).target ∧
      (∀ x : X, x ≠ p₀ → α.HolomorphicAt x) ∧
      AnalyticOnNhd ℂ g (Metric.ball (chartAt ℂ p₀ p₀) r) ∧
      ∀ z ∈ Metric.ball (chartAt ℂ p₀ p₀) r \ {chartAt ℂ p₀ p₀},
        α.coeff (chartAt ℂ p₀) z = -((z - chartAt ℂ p₀ p₀)⁻¹ ^ 2) + g z := by
  classical
  -- Step 1: Install real `C^∞` structure and pick a conformal (`I`-invariant) smooth metric `g`.
  let hreal : IsManifold 𝓘(ℝ, ℂ) ∞ X :=
    IsManifold.restrictScalars_of_ne_zero ∞ (by simp) ‹IsManifold 𝓘(ℂ) ω X›
  let _ : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_ne_zero 1 (by simp) ‹IsManifold 𝓘(ℂ) ω X›
  obtain ⟨g, hI⟩ := exists_conformal_metric (X := X)
  let M := WithMetric g
  let _ : T2Space M := (WithMetric.homeomorph g).symm.t2Space
  let _ : PreconnectedSpace M :=
    (WithMetric.homeomorph g).symm.surjective.denseRange.preconnectedSpace
      (WithMetric.homeomorph g).symm.continuous
  let _ : IsManifold 𝓘(ℝ, ℂ) 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) 1 ℂ (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  set μM : Measure M := riemannianVolume 𝓘(ℝ, ℂ) M
  set μC : Measure ℂ := (Module.finBasis ℝ ℂ).addHaar
  set α₀ : M := WithMetric.toWithMetric g p₀
  set z₀ : ℂ := chartAt ℂ p₀ p₀
  have hz₀_eq : extChartAt 𝓘(ℝ, ℂ) α₀ α₀ = z₀ := by
    rw [WithMetric.extChartAt_apply, WithMetric.ofWithMetric_toWithMetric]
    rfl
  have hz₀_mem : z₀ ∈ (extChartAt 𝓘(ℝ, ℂ) α₀).target := by
    rw [← hz₀_eq]
    exact mem_extChartAt_target α₀
  -- Step 2: Obtain odd radial dipole cutoff `H` and zero-mean RHS `F = Δ H` off `B(z₀, R/4)`.
  obtain ⟨R, hR_pos, hR_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 ((isOpen_extChartAt_target α₀).mem_nhds hz₀_mem)
  have hR4_pos : 0 < R / 4 := by positivity
  have hcb2_sub : closedBall z₀ (R / 2) ⊆ (extChartAt 𝓘(ℝ, ℂ) α₀).target :=
    (closedBall_subset_closedBall (by linarith)).trans hR_sub
  have hb4_sub : ball z₀ (R / 4) ⊆ (extChartAt 𝓘(ℝ, ℂ) α₀).target :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hR_sub
  obtain ⟨H, F, hH_meas, hH_cinfty, hH_eq_inv, hH_zero_off, hF_eq_ΔH, hF_zero_ball, hF_cinfty,
    hF_zero_off, hF_int_zero⟩ := exists_odd_dipole_cutoff z₀ hR_pos
  -- Step 3: Push `H` and `F` to `M`.
  let h₀ : M → ℝ := fun x ↦
    if x ∈ (chartAt ℂ α₀).source then H (extChartAt 𝓘(ℝ, ℂ) α₀ x) else 0
  let f : M → ℝ := fun x ↦
    if x ∈ (chartAt ℂ α₀).source then
      (Real.sqrt stdGramMatrix.det * F (extChartAt 𝓘(ℝ, ℂ) α₀ x)) /
        chartVolumeDensity (I := 𝓘(ℝ, ℂ)) α₀ x
    else 0
  have hK₂_compact : IsCompact ((extChartAt 𝓘(ℝ, ℂ) α₀).symm '' closedBall z₀ (R / 2)) :=
    (isCompact_closedBall z₀ (R / 2)).image_of_continuousOn
      ((continuousOn_extChartAt_symm α₀).mono hcb2_sub)
  have hnot_src_imp_not_K₂ : ∀ x : M, x ∉ (chartAt ℂ α₀).source →
      x ∉ (extChartAt 𝓘(ℝ, ℂ) α₀).symm '' closedBall z₀ (R / 2) := by
    rintro x hx ⟨z, hz, rfl⟩
    apply hx
    rw [← extChartAt_source (I := 𝓘(ℝ, ℂ))]
    exact (extChartAt 𝓘(ℝ, ℂ) α₀).map_target (hcb2_sub hz)
  have hnot_K₂_imp_not_cb2 : ∀ x : M, x ∈ (chartAt ℂ α₀).source →
      x ∉ (extChartAt 𝓘(ℝ, ℂ) α₀).symm '' closedBall z₀ (R / 2) →
      extChartAt 𝓘(ℝ, ℂ) α₀ x ∉ closedBall z₀ (R / 2) := by
    intro x hxsrc hxK hmem
    exact hxK ⟨extChartAt 𝓘(ℝ, ℂ) α₀ x, hmem,
      (extChartAt 𝓘(ℝ, ℂ) α₀).left_inv (by rwa [extChartAt_source])⟩
  have hne_α₀_imp_ne_z₀ : ∀ x : M, x ∈ (chartAt ℂ α₀).source → x ≠ α₀ →
      extChartAt 𝓘(ℝ, ℂ) α₀ x ≠ z₀ := by
    intro x hxsrc hne heq
    apply hne
    have h1 := (extChartAt 𝓘(ℝ, ℂ) α₀).left_inv (by rwa [extChartAt_source])
    have h2 := (extChartAt 𝓘(ℝ, ℂ) α₀).left_inv (mem_extChartAt_source α₀)
    calc
      x = (extChartAt 𝓘(ℝ, ℂ) α₀).symm (extChartAt 𝓘(ℝ, ℂ) α₀ x) := h1.symm
      _ = (extChartAt 𝓘(ℝ, ℂ) α₀).symm (extChartAt 𝓘(ℝ, ℂ) α₀ α₀) := by rw [heq, hz₀_eq]
      _ = α₀ := h2
  have hf_zero_off :
      ∀ x, x ∉ (extChartAt 𝓘(ℝ, ℂ) α₀).symm '' closedBall z₀ (R / 2) → f x = 0 := by
    intro x hx
    by_cases hxsrc : x ∈ (chartAt ℂ α₀).source
    · simp only [f, hxsrc, ↓reduceIte]
      rw [hF_zero_off _ (hnot_K₂_imp_not_cb2 x hxsrc hx), mul_zero, zero_div]
    · simp only [f, hxsrc, ↓reduceIte]
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxsrc : x ∈ (chartAt ℂ α₀).source
    · have hev : f =ᶠ[𝓝 x] fun y ↦
          (Real.sqrt stdGramMatrix.det * F (extChartAt 𝓘(ℝ, ℂ) α₀ y)) /
            chartVolumeDensity (I := 𝓘(ℝ, ℂ)) α₀ y :=
        Filter.eventually_of_mem ((chartAt ℂ α₀).open_source.mem_nhds hxsrc) fun y hy ↦ by
          simp only [f, hy, ↓reduceIte]
      have hρ_cont : ContinuousAt (chartVolumeDensity (I := 𝓘(ℝ, ℂ)) α₀) x := by
        have : IsManifold 𝓘(ℝ, ℂ) (0 + 1) M := IsManifold.of_le (n := ∞) (by simp)
        have : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) 0 ℂ (fun y : M ↦ TangentSpace 𝓘(ℝ, ℂ) y) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
        exact ((contMDiffOn_chartVolumeDensity (I := 𝓘(ℝ, ℂ)) (n := 0) α₀).continuousOn.continuousAt
          (by simpa only [TangentBundle.trivializationAt_baseSet] using
            (chartAt ℂ α₀).open_source.mem_nhds hxsrc))
      have hρ_ne : chartVolumeDensity (I := 𝓘(ℝ, ℂ)) α₀ x ≠ 0 :=
        (chartVolumeDensity_pos (I := 𝓘(ℝ, ℂ)) α₀
          (by simpa only [TangentBundle.trivializationAt_baseSet] using hxsrc)).ne'
      have he_cont : ContinuousAt (extChartAt 𝓘(ℝ, ℂ) α₀) x :=
        (continuousOn_extChartAt α₀).continuousAt
          ((isOpen_extChartAt_source α₀).mem_nhds (by rwa [extChartAt_source]))
      exact ((continuousAt_const.mul (hF_cinfty.continuous.continuousAt.comp he_cont)).div
        hρ_cont hρ_ne).congr hev.symm
    · have hev : f =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem
          (hK₂_compact.isClosed.isOpen_compl.mem_nhds (hnot_src_imp_not_K₂ x hxsrc)) hf_zero_off
      exact continuousAt_const.congr hev.symm
  have hf_int_zero : ∫ x, f x ∂μM = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (chartAt ℂ α₀).source)
          fun x hx ↦ by simp only [f, hx, ↓reduceIte],
      setIntegral_riemannianVolume_of_subset subset_rfl (chartAt ℂ α₀).open_source.measurableSet,
      ← extChartAt_source (I := 𝓘(ℝ, ℂ)), (extChartAt 𝓘(ℝ, ℂ) α₀).image_source_eq_target]
    have hcongr : ∀ z ∈ (extChartAt 𝓘(ℝ, ℂ) α₀).target,
        chartVolumeDensity (I := 𝓘(ℝ, ℂ)) α₀ ((extChartAt 𝓘(ℝ, ℂ) α₀).symm z) •
          f ((extChartAt 𝓘(ℝ, ℂ) α₀).symm z) = Real.sqrt stdGramMatrix.det * F z := by
      intro z hz
      have hy : (extChartAt 𝓘(ℝ, ℂ) α₀).symm z ∈ (chartAt ℂ α₀).source := by
        rw [← extChartAt_source (I := 𝓘(ℝ, ℂ))]
        exact (extChartAt 𝓘(ℝ, ℂ) α₀).map_target hz
      have hρ_ne : chartVolumeDensity (I := 𝓘(ℝ, ℂ)) α₀ ((extChartAt 𝓘(ℝ, ℂ) α₀).symm z) ≠ 0 :=
        (chartVolumeDensity_pos (I := 𝓘(ℝ, ℂ)) α₀
          (by simpa only [TangentBundle.trivializationAt_baseSet] using hy)).ne'
      simp only [f, hy, ↓reduceIte, (extChartAt 𝓘(ℝ, ℂ) α₀).right_inv hz, smul_eq_mul]
      exact mul_div_cancel₀ _ hρ_ne
    rw [setIntegral_congr_fun (isOpen_extChartAt_target α₀).measurableSet hcongr,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        rw [hF_zero_off z (fun h ↦ hz (hcb2_sub h)), mul_zero],
      integral_const_mul, hF_int_zero, mul_zero]
  -- Step 4: Solve the weak Poisson equation `-Δ_g w = f` in `H¹(M)`.
  have hf_memLp : MemLp f 2 μM := hf_cont.memLp_of_hasCompactSupport (.of_compactSpace _)
  set fLp : Lp ℝ 2 μM := hf_memLp.toLp f
  have hfLp_ae : (fLp : M → ℝ) =ᵐ[μM] f := hf_memLp.coeFn_toLp
  have hfLp_int_zero : ∫ x, fLp x ∂μM = 0 := by
    rw [integral_congr_ae hfLp_ae, hf_int_zero]
  obtain ⟨w, -, hw_eq⟩ :=
    SobolevH1.exists_integral_mul_neg_laplaceBeltrami_eq (I := 𝓘(ℝ, ℂ)) (M := M) fLp hfLp_int_zero
  set w₀ : M → ℝ := (Lp.aestronglyMeasurable (SobolevH1.toLp w)).mk (SobolevH1.toLp w)
  have hw₀_meas : Measurable w₀ :=
    (Lp.aestronglyMeasurable (SobolevH1.toLp w)).stronglyMeasurable_mk.measurable
  have hw₀_ae : (SobolevH1.toLp w : M → ℝ) =ᵐ[μM] w₀ :=
    (Lp.aestronglyMeasurable (SobolevH1.toLp w)).ae_eq_mk
  have hw₀_int : Integrable w₀ μM :=
    ((Lp.memLp (SobolevH1.toLp w)).integrable one_le_two).congr hw₀_ae
  have hw₀_weak (Φ : C^∞⟮𝓘(ℝ, ℂ), M; ℝ⟯) :
      ∫ x, w₀ x * -laplaceBeltrami 𝓘(ℝ, ℂ) Φ x ∂μM = ∫ x, f x * Φ x ∂μM := by
    have hL : ∫ x, (SobolevH1.toLp w : M → ℝ) x * -laplaceBeltrami 𝓘(ℝ, ℂ) Φ x ∂μM =
        ∫ x, w₀ x * -laplaceBeltrami 𝓘(ℝ, ℂ) Φ x ∂μM :=
      integral_congr_ae (hw₀_ae.mono fun x hx ↦ congrArg (· * -laplaceBeltrami 𝓘(ℝ, ℂ) Φ x) hx)
    have hR : ∫ x, (fLp : M → ℝ) x * Φ x ∂μM = ∫ x, f x * Φ x ∂μM :=
      integral_congr_ae (hfLp_ae.mono fun x hx ↦ congrArg (· * Φ x) hx)
    rw [← hL, hw_eq Φ, hR]
  -- Step 5: Weyl regularity of `w₀` on `ball z₀ (R/4)` in chart `α₀`.
  let Ω₀ : Opens ℂ := ⟨ball z₀ (R / 4), isOpen_ball⟩
  have hw₀_wh : WeaklyHarmonicOn μC Ω₀ (w₀ ∘ (extChartAt 𝓘(ℝ, ℂ) α₀).symm) := by
    refine weaklyHarmonicOn_iff.2
      ⟨locallyIntegrableOn_comp_extChartAt_symm hreal g α₀ isOpen_ball hb4_sub hw₀_meas hw₀_int,
      fun φ ↦ ?_⟩
    set Φ := pushTestFn hreal g α₀ hb4_sub φ
    have hzero : ∫ x, f x * Φ x ∂μM = 0 := by
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      change f x * Φ x = 0
      by_cases hxK : x ∈ (extChartAt 𝓘(ℝ, ℂ) α₀).symm '' tsupport (φ : ℂ → ℝ)
      · obtain ⟨z, hz, rfl⟩ := hxK
        have hz4 : z ∈ ball z₀ (R / 4) := φ.tsupport_subset hz
        have hysrc : (extChartAt 𝓘(ℝ, ℂ) α₀).symm z ∈ (chartAt ℂ α₀).source := by
          rw [← extChartAt_source (I := 𝓘(ℝ, ℂ))]
          exact (extChartAt 𝓘(ℝ, ℂ) α₀).map_target (hb4_sub hz4)
        have hf0 : f ((extChartAt 𝓘(ℝ, ℂ) α₀).symm z) = 0 := by
          simp only [f, hysrc, ↓reduceIte, (extChartAt 𝓘(ℝ, ℂ) α₀).right_inv (hb4_sub hz4),
            hF_zero_ball z hz4, mul_zero, zero_div]
        rw [hf0, zero_mul]
      · have hΦ0 : Φ x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦
            hxK (pushTestFn_tsupport_subset hreal g α₀ hb4_sub φ h)
        rw [hΦ0, mul_zero]
    have h1 := hw₀_weak Φ
    rw [hzero, integral_mul_neg_laplaceBeltrami_pushTestFn hreal g hI α₀ hb4_sub φ w₀] at h1
    have hsqrt_ne : Real.sqrt stdGramMatrix.det ≠ 0 := (Real.sqrt_pos.2 stdGramMatrix_det_pos).ne'
    have h2 : ∫ z, Δ (φ : ℂ → ℝ) z * (w₀ ∘ (extChartAt 𝓘(ℝ, ℂ) α₀).symm) z ∂μC = 0 :=
      (mul_eq_zero.1 (neg_eq_zero.1 h1)).resolve_left hsqrt_ne
    simpa only [smul_eq_mul] using h2
  obtain ⟨w_loc, hw_loc_harm, hw_loc_ae⟩ := hw₀_wh.exists_harmonicOnNhd_ae_eq
  -- Step 6: Weyl regularity of `w₀ + h₀` on punctured charts avoiding `α₀`.
  have hh₀_meas : Measurable h₀ := by
    have hopen : IsOpen (extChartAt 𝓘(ℝ, ℂ) α₀).source := isOpen_extChartAt_source α₀
    refine measurable_of_restrict_of_restrict_compl hopen.measurableSet ?_ ?_
    · have hrestr : (extChartAt 𝓘(ℝ, ℂ) α₀).source.domRestrict h₀ =
          H ∘ fun x : (extChartAt 𝓘(ℝ, ℂ) α₀).source ↦ extChartAt 𝓘(ℝ, ℂ) α₀ x.1 := by
        funext ⟨x, hx⟩
        have hx' : x ∈ (chartAt ℂ α₀).source := by rwa [← extChartAt_source (I := 𝓘(ℝ, ℂ))]
        change (if x ∈ (chartAt ℂ α₀).source then H (extChartAt 𝓘(ℝ, ℂ) α₀ x) else 0) = _
        rw [ite_eq_left hx']
        rfl
      rw [hrestr]
      exact hH_meas.comp
        ((continuousOn_extChartAt α₀).comp_continuous
          continuous_subtype_val Subtype.prop).measurable
    · have hrestr : (extChartAt 𝓘(ℝ, ℂ) α₀).sourceᶜ.domRestrict h₀ = fun _ ↦ 0 := by
        funext ⟨x, hx⟩
        have hx' : x ∉ (chartAt ℂ α₀).source := fun h ↦ hx (by rwa [extChartAt_source])
        change (if x ∈ (chartAt ℂ α₀).source then H (extChartAt 𝓘(ℝ, ℂ) α₀ x) else 0) = 0
        rw [ite_eq_right hx']
      rw [hrestr]
      exact measurable_const
  have hh₀_cont_away (y : M) (hy : y ≠ α₀) : ContinuousAt h₀ y := by
    by_cases hysrc : y ∈ (chartAt ℂ α₀).source
    · have hev : h₀ =ᶠ[𝓝 y] H ∘ extChartAt 𝓘(ℝ, ℂ) α₀ :=
        Filter.eventually_of_mem ((chartAt ℂ α₀).open_source.mem_nhds hysrc) fun z hz ↦ by
          simp only [h₀, hz, ↓reduceIte, Function.comp_apply]
      have he_c : ContinuousAt (extChartAt 𝓘(ℝ, ℂ) α₀) y :=
        (continuousOn_extChartAt α₀).continuousAt
          ((isOpen_extChartAt_source α₀).mem_nhds (by rwa [extChartAt_source]))
      exact ((hH_cinfty _ (hne_α₀_imp_ne_z₀ y hysrc hy)).continuousAt.comp he_c).congr hev.symm
    · have hev : h₀ =ᶠ[𝓝 y] 0 := by
        filter_upwards
          [hK₂_compact.isClosed.isOpen_compl.mem_nhds (hnot_src_imp_not_K₂ y hysrc)] with z hz
        by_cases hzsrc : z ∈ (chartAt ℂ α₀).source
        · simp only [h₀, hzsrc, ↓reduceIte, Pi.zero_apply]
          exact (hH_zero_off _ (hnot_K₂_imp_not_cb2 z hzsrc hz)).self_of_nhds
        · simp only [h₀, hzsrc, ↓reduceIte, Pi.zero_apply]
      exact continuousAt_const.congr hev.symm
  let Ωpunct (α : M) : Opens ℂ :=
    ⟨(extChartAt 𝓘(ℝ, ℂ) α).target ∩ (extChartAt 𝓘(ℝ, ℂ) α).symm ⁻¹' {α₀}ᶜ,
      (continuousOn_extChartAt_symm α).isOpen_inter_preimage
        (isOpen_extChartAt_target α) isOpen_ne⟩
  have hΩpunct_sub (α : M) : (Ωpunct α : Set ℂ) ⊆ (extChartAt 𝓘(ℝ, ℂ) α).target :=
    inter_subset_left
  have hwh_away (α : M) :
      WeaklyHarmonicOn μC (Ωpunct α) ((w₀ + h₀) ∘ (extChartAt 𝓘(ℝ, ℂ) α).symm) :=
    weaklyHarmonicOn_add_away hreal g hI α₀ hR_pos (hz₀_eq.symm ▸ hcb2_sub)
      (hz₀_eq.symm ▸ hH_cinfty) (hz₀_eq.symm ▸ hH_zero_off) (hz₀_eq.symm ▸ hF_eq_ΔH)
      (fun x hx ↦ by simp only [h₀, hx, ↓reduceIte])
      (fun x hx ↦ by simp only [h₀, hx, ↓reduceIte])
      (fun x hx ↦ by simp only [f, hx, ↓reduceIte])
      (fun x hx ↦ by simp only [f, hx, ↓reduceIte])
      hw₀_meas hw₀_int hw₀_weak hh₀_cont_away α (Ωpunct α) rfl
  choose v hv_harm hv_ae using fun α : M ↦ (hwh_away α).exists_harmonicOnNhd_ae_eq
  -- Step 7: Glue the harmonic representatives `v α` on `M \ {α₀}` and match near `α₀`.
  have hv_overlap (α β : M) {y : M} (hy_ne : y ≠ α₀)
      (hyα : y ∈ (extChartAt 𝓘(ℝ, ℂ) α).source) (hyβ : y ∈ (extChartAt 𝓘(ℝ, ℂ) β).source) :
      v α (extChartAt 𝓘(ℝ, ℂ) α y) = v β (extChartAt 𝓘(ℝ, ℂ) β y) := by
    refine eq_on_chart_overlap_of_ae_eq hreal g α β (Ωpunct α).isOpen (Ωpunct β).isOpen
      (hΩpunct_sub α) (hΩpunct_sub β) (hw₀_meas.add hh₀_meas)
      (hv_harm α).contDiffOn.continuousOn (hv_harm β).contDiffOn.continuousOn
      (hv_ae α) (hv_ae β) ?_ ?_
    · refine ⟨hyα, (extChartAt 𝓘(ℝ, ℂ) α).map_source hyα, ?_⟩
      change (extChartAt 𝓘(ℝ, ℂ) α).symm (extChartAt 𝓘(ℝ, ℂ) α y) ≠ α₀
      rwa [(extChartAt 𝓘(ℝ, ℂ) α).left_inv hyα]
    · refine ⟨hyβ, (extChartAt 𝓘(ℝ, ℂ) β).map_source hyβ, ?_⟩
      change (extChartAt 𝓘(ℝ, ℂ) β).symm (extChartAt 𝓘(ℝ, ℂ) β y) ≠ α₀
      rwa [(extChartAt 𝓘(ℝ, ℂ) β).left_inv hyβ]
  have hv_near_p₀ : ∀ z ∈ ball z₀ (R / 4) \ {z₀},
      v α₀ z = w_loc z + ((z - z₀)⁻¹).re := by
    set S₀ : Set ℂ := ball z₀ (R / 4) \ {z₀}
    have hS₀_open : IsOpen S₀ := isOpen_ball.sdiff isClosed_singleton
    have hS₀_sub_Ω₀ : S₀ ⊆ (Ω₀ : Set ℂ) := sdiff_subset
    have hS₀_sub_Ωp : S₀ ⊆ (Ωpunct α₀ : Set ℂ) := by
      intro z ⟨hzb, hzne⟩
      refine ⟨hb4_sub hzb, ?_⟩
      change (extChartAt 𝓘(ℝ, ℂ) α₀).symm z ≠ α₀
      intro heq
      apply hzne
      rw [← (extChartAt 𝓘(ℝ, ℂ) α₀).right_inv (hb4_sub hzb), heq, hz₀_eq]
      rfl
    have hae1 : (w₀ + h₀) ∘ (extChartAt 𝓘(ℝ, ℂ) α₀).symm =ᵐ[μC.restrict S₀] v α₀ :=
      ae_restrict_of_ae_restrict_of_subset hS₀_sub_Ωp (hv_ae α₀)
    have hae2 : (w₀ + h₀) ∘ (extChartAt 𝓘(ℝ, ℂ) α₀).symm =ᵐ[μC.restrict S₀]
        fun z ↦ w_loc z + ((z - z₀)⁻¹).re := by
      have hw1 := ae_restrict_of_ae_restrict_of_subset hS₀_sub_Ω₀ hw_loc_ae
      filter_upwards [ae_restrict_mem hS₀_open.measurableSet, hw1] with z hzS hzw
      have hysrc : (extChartAt 𝓘(ℝ, ℂ) α₀).symm z ∈ (chartAt ℂ α₀).source := by
        rw [← extChartAt_source (I := 𝓘(ℝ, ℂ))]
        exact (extChartAt 𝓘(ℝ, ℂ) α₀).map_target (hb4_sub hzS.1)
      have hh0 : h₀ ((extChartAt 𝓘(ℝ, ℂ) α₀).symm z) = ((z - z₀)⁻¹).re := by
        simp only [h₀, hysrc, ↓reduceIte, (extChartAt 𝓘(ℝ, ℂ) α₀).right_inv (hb4_sub hzS.1)]
        exact hH_eq_inv z (ball_subset_closedBall hzS.1)
      simp only [Function.comp_apply, Pi.add_apply, hh0]
      exact congrArg (· + ((z - z₀)⁻¹).re) hzw
    have hcont1 : ContinuousOn (v α₀) S₀ := (hv_harm α₀).contDiffOn.continuousOn.mono hS₀_sub_Ωp
    have hcont2 : ContinuousOn (fun z ↦ w_loc z + ((z - z₀)⁻¹).re) S₀ := by
      refine (hw_loc_harm.contDiffOn.continuousOn.mono hS₀_sub_Ω₀).add ?_
      intro z hz
      exact (Complex.continuous_re.continuousAt.comp
        ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hz.2))).continuousWithinAt
    exact Measure.eqOn_open_of_ae_eq (hae1.symm.trans hae2) hS₀_open hcont1 hcont2
  -- Step 8: Define global real function `u : X → ℝ` and its `(1, 0)`-form `α := harmonicOneForm u`.
  let u : X → ℝ := fun x ↦
    if x = p₀ then 0 else v (WithMetric.toWithMetric g x) (chartAt ℂ x x)
  have hu_chart (x : X) (hx : x ≠ p₀) :
      u ∘ (chartAt ℂ x).symm =ᶠ[𝓝 (chartAt ℂ x x)] v (WithMetric.toWithMetric g x) := by
    set β : M := WithMetric.toWithMetric g x
    have hβ_eq : extChartAt 𝓘(ℝ, ℂ) β β = chartAt ℂ x x := by
      rw [WithMetric.extChartAt_apply, WithMetric.ofWithMetric_toWithMetric]
      rfl
    have hz_mem : chartAt ℂ x x ∈ (Ωpunct β : Set ℂ) := by
      rw [← hβ_eq]
      refine ⟨mem_extChartAt_target β, ?_⟩
      change (extChartAt 𝓘(ℝ, ℂ) β).symm (extChartAt 𝓘(ℝ, ℂ) β β) ≠ α₀
      rw [(extChartAt 𝓘(ℝ, ℂ) β).left_inv (mem_extChartAt_source β)]
      exact fun h ↦ hx (WithMetric.toWithMetric_injective g h)
    filter_upwards [(Ωpunct β).isOpen.mem_nhds hz_mem] with z hz
    set yM : M := (extChartAt 𝓘(ℝ, ℂ) β).symm z
    have hyM_ne : yM ≠ α₀ := hz.2
    have hy_ne : yM.ofWithMetric ≠ p₀ := fun h ↦ hyM_ne (WithMetric.ofWithMetric_injective h)
    have hyM_src : yM ∈ (extChartAt 𝓘(ℝ, ℂ) β).source := (extChartAt 𝓘(ℝ, ℂ) β).map_target hz.1
    have hsymm_eq : (chartAt ℂ x).symm z = yM.ofWithMetric := by
      change (chartAt ℂ x).symm z = ((extChartAt 𝓘(ℝ, ℂ) β).symm z).ofWithMetric
      rw [WithMetric.extChartAt_symm_apply, WithMetric.ofWithMetric_toWithMetric,
        WithMetric.ofWithMetric_toWithMetric]
      rfl
    simp only [Function.comp_apply, hsymm_eq, u, hy_ne, ↓reduceIte,
      WithMetric.toWithMetric_ofWithMetric]
    have hov := hv_overlap yM β hyM_ne (mem_extChartAt_source yM) hyM_src
    rw [(extChartAt 𝓘(ℝ, ℂ) β).right_inv hz.1, WithMetric.extChartAt_apply] at hov
    exact hov
  have hu_p₀_chart : ∀ z ∈ ball z₀ (R / 4) \ {z₀},
      u ((chartAt ℂ p₀).symm z) = w_loc z + ((z - z₀)⁻¹).re := by
    intro z hz
    set yM : M := (extChartAt 𝓘(ℝ, ℂ) α₀).symm z
    have hzt : z ∈ (extChartAt 𝓘(ℝ, ℂ) α₀).target := hb4_sub hz.1
    have hyM_src : yM ∈ (extChartAt 𝓘(ℝ, ℂ) α₀).source := (extChartAt 𝓘(ℝ, ℂ) α₀).map_target hzt
    have hyM_ne : yM ≠ α₀ := fun h ↦ hz.2 <| by
      rw [← (extChartAt 𝓘(ℝ, ℂ) α₀).right_inv hzt,
        show (extChartAt 𝓘(ℝ, ℂ) α₀).symm z = yM from rfl, h, hz₀_eq]
      rfl
    have hy_ne : yM.ofWithMetric ≠ p₀ := fun h ↦ hyM_ne (WithMetric.ofWithMetric_injective h)
    have hsymm_eq : (chartAt ℂ p₀).symm z = yM.ofWithMetric := by
      change (chartAt ℂ p₀).symm z = ((extChartAt 𝓘(ℝ, ℂ) α₀).symm z).ofWithMetric
      rw [WithMetric.extChartAt_symm_apply, WithMetric.ofWithMetric_toWithMetric,
        WithMetric.ofWithMetric_toWithMetric]
      rfl
    simp only [hsymm_eq, u, hy_ne, ↓reduceIte, WithMetric.toWithMetric_ofWithMetric]
    have hov := hv_overlap yM α₀ hyM_ne (mem_extChartAt_source yM) hyM_src
    rw [(extChartAt 𝓘(ℝ, ℂ) α₀).right_inv hzt, WithMetric.extChartAt_apply] at hov
    exact hov.trans (hv_near_p₀ z hz)
  have hb4_sub_chart : ball z₀ (R / 4) ⊆ (chartAt ℂ p₀).target := by
    intro z hz
    have h := hb4_sub hz
    rwa [extChartAt_target, modelWithCornersSelf_coe, range_id, inter_univ,
      WithMetric.chartAt_eq, Homeomorph.transOpenPartialHomeomorph_target,
      WithMetric.ofWithMetric_toWithMetric] at h
  refine ⟨harmonicOneForm u, R / 4,
    fun z ↦ (fderiv ℝ w_loc z 1 : ℂ) - I * (fderiv ℝ w_loc z I : ℂ),
    hR4_pos, hb4_sub_chart, ?_, ?_, ?_⟩
  · -- Holomorphicity of `harmonicOneForm u` away from `p₀`.
    intro x hx
    set β : M := WithMetric.toWithMetric g x
    have hβ_eq : extChartAt 𝓘(ℝ, ℂ) β β = chartAt ℂ x x := by
      rw [WithMetric.extChartAt_apply, WithMetric.ofWithMetric_toWithMetric]
      rfl
    have hz_mem : chartAt ℂ x x ∈ (Ωpunct β : Set ℂ) := by
      rw [← hβ_eq]
      refine ⟨mem_extChartAt_target β, ?_⟩
      change (extChartAt 𝓘(ℝ, ℂ) β).symm (extChartAt 𝓘(ℝ, ℂ) β β) ≠ α₀
      rw [(extChartAt 𝓘(ℝ, ℂ) β).left_inv (mem_extChartAt_source β)]
      exact fun h ↦ hx (WithMetric.toWithMetric_injective g h)
    have hharm_u : HarmonicAt (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
      (harmonicAt_congr_nhds (hu_chart x hx)).2 (hv_harm β _ hz_mem)
    have hana := HarmonicAt.analyticAt_complex_partial hharm_u
    have hcoeff_ev : (harmonicOneForm u).coeff (chartAt ℂ x) =ᶠ[𝓝 (chartAt ℂ x x)]
        fun w ↦ (fderiv ℝ (u ∘ (chartAt ℂ x).symm) w 1 : ℂ) -
          I * (fderiv ℝ (u ∘ (chartAt ℂ x).symm) w I : ℂ) := by
      have hopen_h : IsOpen {w | HarmonicAt (u ∘ (chartAt ℂ x).symm) w} :=
        isOpen_setOfPred_harmonicAt _
      filter_upwards [(chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x),
        hopen_h.mem_nhds hharm_u] with w hwt hwh
      exact harmonicOneForm_coeff_eq (IsManifold.chart_mem_maximalAtlas x) hwt
        (hwh.1.differentiableAt two_ne_zero)
    exact (OneForm.holomorphicAt_def _ _).2 (hana.congr hcoeff_ev.symm)
  · -- Analyticity of the regular part `g` on `ball z₀ (R/4)`.
    intro z hz
    exact HarmonicAt.analyticAt_complex_partial (hw_loc_harm z hz)
  · -- Principal part `-(z - z₀)⁻¹ ^ 2 + g z` on `ball z₀ (R/4) \ {z₀}`.
    intro z hz
    have hS₀_open : IsOpen (ball z₀ (R / 4) \ {z₀}) := isOpen_ball.sdiff isClosed_singleton
    have hev : u ∘ (chartAt ℂ p₀).symm =ᶠ[𝓝 z] fun w ↦ w_loc w + ((w - z₀)⁻¹).re :=
      Filter.eventually_of_mem (hS₀_open.mem_nhds hz) hu_p₀_chart
    have hdiff_w : DifferentiableAt ℝ w_loc z := (hw_loc_harm z hz.1).1.differentiableAt two_ne_zero
    have hinv_c : DifferentiableAt ℂ (fun w : ℂ ↦ (w - z₀)⁻¹) z :=
      (differentiableAt_id.sub (differentiableAt_const z₀)).inv (sub_ne_zero.mpr hz.2)
    have hdiff_inv : DifferentiableAt ℝ (fun w : ℂ ↦ ((w - z₀)⁻¹).re) z :=
      Complex.reCLM.differentiableAt.comp z (hinv_c.restrictScalars ℝ)
    have hdiff_u : DifferentiableAt ℝ (u ∘ (chartAt ℂ p₀).symm) z :=
      (hdiff_w.add hdiff_inv).congr_of_eventuallyEq hev
    rw [harmonicOneForm_coeff_eq (IsManifold.chart_mem_maximalAtlas p₀)
        (hb4_sub_chart hz.1) hdiff_u,
      hev.fderiv_eq, fderiv_fun_add hdiff_w hdiff_inv]
    simp only [add_apply, Complex.ofReal_add]
    have hinv_deriv : deriv (fun w : ℂ ↦ (w - z₀)⁻¹) z = -((z - z₀)⁻¹ ^ 2) := by
      have h : HasDerivAt (fun w : ℂ ↦ w - z₀) 1 z := (hasDerivAt_id z).sub_const z₀
      have h2 : HasDerivAt (fun w : ℂ ↦ (w - z₀)⁻¹) (-1 / (z - z₀) ^ 2) z :=
        h.inv (sub_ne_zero.mpr hz.2)
      rw [h2.deriv, neg_div, one_div, inv_pow]
    have hpart := complex_partial_re_eq_deriv hinv_c
    rw [hinv_deriv] at hpart
    linear_combination hpart

end TauCeti.RiemannSurface
