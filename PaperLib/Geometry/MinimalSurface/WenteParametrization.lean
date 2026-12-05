module

public import PaperLib.Geometry.HypersurfaceRigidity.EuclideanDomains
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Geometry.MinimalSurface.WenteParameters
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Abresch's Explicit Angle-Coordinate Parametrization of Wente's CMC Torus

Given closing parameters `(A₀, ν, k, m)` from `PaperLib.MinimalSurface.exists_wente_closing_params`,
constructs the doubly-periodic `C^2` angle-coordinate immersion `(Xr, Nr) : ℝ × ℝ → ℝ³ × ℝ³`
following Abresch's planar curvature-line family of Wente constant-mean-curvature tori
(Abresch 1987, *J. Reine Angew. Math.* 374, 169–192; Wente 1986, *Pacific J. Math.* 121,
193–243):
1. Defines the 1D building blocks `wf, wrx, wlx, wfp, wZeta0` and `wg, wry, wly, wgp, wrho, wPhi`
   and establishes their algebraic identities, strict positivity bounds, `C^2` regularity, and
   exact 1D derivatives.
2. Constructs the surface immersion `wX`, moving orthonormal frame `(wE1, wE2, wN)`, and principal
   curvatures `(wK1, wK2)` satisfying `wK1 + wK2 = 1` and the exact Weingarten identities
   `∂_θ wN = wK1 • ∂_θ wX` and `∂_ψ wN = wK2 • ∂_ψ wX`.
3. Proves `(2π, 2π)` periodicity of the rescaled maps `(θ, σ) ↦ (wX(θ, mσ), wN(θ, mσ))` and
   refutes sphericity of the image using the planar curvature line `σ = 0` tangent to `x₀ = -1`.

## Main declarations

* `PaperLib.MinimalSurface.exists_wente_planar_parametrization`: existence of a doubly-periodic
  `C^2` angle-coordinate parametrization `(Xr, Nr)` with orthonormal moving frame `(E1r, E2r, Nr)`,
  Weingarten principal curvatures summing to `1`, and non-spherical image in `ℝ³`.
-/

public section

namespace PaperLib.MinimalSurface

open HypersurfaceRigidity
open MeasureTheory Metric Set Topology
open scoped Real

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "e[" i "]" => EuclideanSpace.single i (1 : ℝ)

/-! ### Section 1: Auxiliary Calculus and Vector Lemmas -/

private lemma contDiff_integral_of_contDiff_one {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) :
    ContDiff ℝ 2 (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, h τ) := by
  have hcont : Continuous h := hh.continuous
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ ∫ τ in (0 : ℝ)..x, h τ) (h t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable (μ := volume) 0 t)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 t))
      hcont.continuousAt
  have hdiff : Differentiable ℝ (fun x : ℝ ↦ ∫ τ in (0 : ℝ)..x, h τ) :=
    fun t ↦ (hderiv t).differentiableAt
  have hd_eq : deriv (fun x : ℝ ↦ ∫ τ in (0 : ℝ)..x, h τ) = h :=
    funext fun t ↦ (hderiv t).deriv
  have h2 : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := rfl
  rw [h2, contDiff_succ_iff_deriv]
  exact ⟨hdiff, by simp [hd_eq, hh]⟩

private lemma inner_euc3_p (x y : Euc[3]) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

private lemma norm_sq_euc3_p (x : Euc[3]) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma integral_periodic_shift {h : ℝ → ℝ} (hc : Continuous h)
    (hper : Function.Periodic h (2 * Real.pi)) (t : ℝ) :
    ∫ τ in (0 : ℝ)..(t + 2 * Real.pi), h τ =
      (∫ τ in (0 : ℝ)..t, h τ) + ∫ τ in (0 : ℝ)..(2 * Real.pi), h τ := by
  have h1 := (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 t)
    (hc.intervalIntegrable (μ := volume) t (t + 2 * Real.pi))).symm
  have h2 : ∫ τ in t..(t + 2 * Real.pi), h τ = ∫ τ in (0 : ℝ)..(2 * Real.pi), h τ := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 t)
      (hc.intervalIntegrable (μ := volume) t (2 * Real.pi))).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      (hc.intervalIntegrable (μ := volume) (2 * Real.pi) (t + 2 * Real.pi))).symm
    have hshift : ∫ τ in (2 * Real.pi)..(t + 2 * Real.pi), h τ = ∫ τ in (0 : ℝ)..t, h τ := by
      have ha := intervalIntegral.integral_comp_add_right h (2 * Real.pi) (a := 0) (b := t)
      rw [zero_add] at ha
      rw [← ha]
      exact intervalIntegral.integral_congr fun x _ ↦ hper x
    linarith
  linarith

/-! ### Section 2: Algebraic Constants and 1D Building Blocks -/

section WenteSurface

variable (A₀ ν : ℝ)

private noncomputable def wa : ℝ := A₀ * Real.sqrt ν

private noncomputable def wM : ℝ := Real.sqrt (wa A₀ ν ^ 2 + 4 * ν)

private noncomputable def wf0 : ℝ := Real.sqrt ((wa A₀ ν + wM A₀ ν) / 2)

private noncomputable def wf1 : ℝ := Real.sqrt ((-wa A₀ ν + wM A₀ ν) / 2)

private noncomputable def wM2 : ℝ := Real.sqrt ((1 + wa A₀ ν) ^ 2 + 4 * ν)

private noncomputable def wg0Sq : ℝ := 2 / ((1 + wa A₀ ν) + wM2 A₀ ν)

private noncomputable def wg0 : ℝ := Real.sqrt (wg0Sq A₀ ν)

private noncomputable def wNuG1Sq : ℝ := ((1 + wa A₀ ν) + wM2 A₀ ν) / 2

private lemma wa_pos {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) : 0 < wa A₀ ν :=
  mul_pos hA₀ (Real.sqrt_pos.mpr hν)

private lemma wM_pos {A₀ ν : ℝ} (hν : 0 < ν) : 0 < wM A₀ ν :=
  Real.sqrt_pos.mpr (by positivity)

private lemma wM_sq {A₀ ν : ℝ} (hν : 0 < ν) : wM A₀ ν ^ 2 = wa A₀ ν ^ 2 + 4 * ν :=
  Real.sq_sqrt (by positivity)

private lemma wM_gt_wa {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) : wa A₀ ν < wM A₀ ν := by
  have ha := wa_pos hA₀ hν
  have hM := wM_pos (A₀ := A₀) hν
  nlinarith [wM_sq (A₀ := A₀) hν]

private lemma wf0_pos {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) : 0 < wf0 A₀ ν :=
  Real.sqrt_pos.mpr (by linarith [wa_pos hA₀ hν, wM_pos (A₀ := A₀) hν])

private lemma wf1_pos {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) : 0 < wf1 A₀ ν :=
  Real.sqrt_pos.mpr (by linarith [wM_gt_wa hA₀ hν])

private lemma wf0_sq {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) :
    wf0 A₀ ν ^ 2 = (wa A₀ ν + wM A₀ ν) / 2 :=
  Real.sq_sqrt (by linarith [wa_pos hA₀ hν, wM_pos (A₀ := A₀) hν])

private lemma wf1_sq {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) :
    wf1 A₀ ν ^ 2 = (-wa A₀ ν + wM A₀ ν) / 2 :=
  Real.sq_sqrt (by linarith [wM_gt_wa hA₀ hν])

private lemma wf0_sq_sub_wf1_sq {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) :
    wf0 A₀ ν ^ 2 - wf1 A₀ ν ^ 2 = wa A₀ ν := by
  rw [wf0_sq hA₀ hν, wf1_sq hA₀ hν]; ring

private lemma wf0_sq_mul_wf1_sq {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) :
    wf0 A₀ ν ^ 2 * wf1 A₀ ν ^ 2 = ν := by
  rw [wf0_sq hA₀ hν, wf1_sq hA₀ hν]
  linear_combination (1 / 4 : ℝ) * wM_sq (A₀ := A₀) hν

private lemma wM2_pos {A₀ ν : ℝ} (hν : 0 < ν) : 0 < wM2 A₀ ν :=
  Real.sqrt_pos.mpr (by positivity)

private lemma wM2_sq {A₀ ν : ℝ} (hν : 0 < ν) : wM2 A₀ ν ^ 2 = (1 + wa A₀ ν) ^ 2 + 4 * ν :=
  Real.sq_sqrt (by positivity)

private lemma wg0Sq_pos {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) : 0 < wg0Sq A₀ ν :=
  div_pos two_pos (by linarith [wa_pos hA₀ hν, wM2_pos (A₀ := A₀) hν])

private lemma wg0_pos {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) : 0 < wg0 A₀ ν :=
  Real.sqrt_pos.mpr (wg0Sq_pos hA₀ hν)

private lemma wg0_sq {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) : wg0 A₀ ν ^ 2 = wg0Sq A₀ ν :=
  Real.sq_sqrt (wg0Sq_pos hA₀ hν).le

private lemma wNuG1Sq_pos {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) : 0 < wNuG1Sq A₀ ν := by
  unfold wNuG1Sq; linarith [wa_pos hA₀ hν, wM2_pos (A₀ := A₀) hν]

private lemma wg0_sq_mul_wNuG1Sq {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) :
    wg0 A₀ ν ^ 2 * wNuG1Sq A₀ ν = 1 := by
  rw [wg0_sq hA₀ hν]
  unfold wg0Sq wNuG1Sq
  have hden : (1 + wa A₀ ν) + wM2 A₀ ν ≠ 0 := by linarith [wa_pos hA₀ hν, wM2_pos (A₀ := A₀) hν]
  field_simp [hden]

private lemma wNuG1Sq_sub_nu_wg0_sq {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) :
    wNuG1Sq A₀ ν - ν * wg0 A₀ ν ^ 2 = 1 + wa A₀ ν := by
  rw [wg0_sq hA₀ hν]
  unfold wg0Sq wNuG1Sq
  have hden : (1 + wa A₀ ν) + wM2 A₀ ν ≠ 0 := by linarith [wa_pos hA₀ hν, wM2_pos (A₀ := A₀) hν]
  field_simp [hden]
  linear_combination wM2_sq (A₀ := A₀) hν

private lemma wg0_quartic {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) :
    ν * wg0 A₀ ν ^ 4 + (1 + wa A₀ ν) * wg0 A₀ ν ^ 2 = 1 := by
  have h1 := wg0_sq_mul_wNuG1Sq hA₀ hν
  have h2 := wNuG1Sq_sub_nu_wg0_sq hA₀ hν
  linear_combination h1 - wg0 A₀ ν ^ 2 * h2

private lemma wf0_mul_wg0_lt_one {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) :
    wf0 A₀ ν * wg0 A₀ ν < 1 := by
  have hM_lt_M2 : wM A₀ ν < wM2 A₀ ν := by
    have ha := wa_pos hA₀ hν
    have hM := wM_pos (A₀ := A₀) hν
    have hM2 := wM2_pos (A₀ := A₀) hν
    nlinarith [wM_sq (A₀ := A₀) hν, wM2_sq (A₀ := A₀) hν]
  have hf0_lt : wf0 A₀ ν ^ 2 < wNuG1Sq A₀ ν := by
    rw [wf0_sq hA₀ hν]; unfold wNuG1Sq; linarith
  have hsq_lt : (wf0 A₀ ν * wg0 A₀ ν) ^ 2 < 1 := by
    have hg0sq := wg0_sq_mul_wNuG1Sq hA₀ hν
    have hg0_pos := wg0_pos hA₀ hν
    calc (wf0 A₀ ν * wg0 A₀ ν) ^ 2 = wf0 A₀ ν ^ 2 * wg0 A₀ ν ^ 2 := by ring
      _ < wNuG1Sq A₀ ν * wg0 A₀ ν ^ 2 := mul_lt_mul_of_pos_right hf0_lt (sq_pos_of_pos hg0_pos)
      _ = 1 := by linarith
  nlinarith [wf0_pos hA₀ hν, wg0_pos hA₀ hν]

private noncomputable def wf (θ : ℝ) : ℝ := wf0 A₀ ν * Real.sin θ

private noncomputable def wrx (θ : ℝ) : ℝ := Real.sqrt (wf A₀ ν θ ^ 2 + wf1 A₀ ν ^ 2)

private noncomputable def wlx (θ : ℝ) : ℝ := (wrx A₀ ν θ)⁻¹

private noncomputable def wfp (θ : ℝ) : ℝ := wf0 A₀ ν * Real.cos θ * wrx A₀ ν θ

private noncomputable def wg (ψ : ℝ) : ℝ := wg0 A₀ ν * Real.sin ψ

private noncomputable def wry (ψ : ℝ) : ℝ := Real.sqrt (ν * wg A₀ ν ψ ^ 2 + wNuG1Sq A₀ ν)

private noncomputable def wly (ψ : ℝ) : ℝ := (wry A₀ ν ψ)⁻¹

private noncomputable def wgp (ψ : ℝ) : ℝ := wg0 A₀ ν * Real.cos ψ * wry A₀ ν ψ

private noncomputable def wrho (ψ : ℝ) : ℝ :=
  Real.sqrt (1 - wa A₀ ν * wg A₀ ν ψ ^ 2 - ν * wg A₀ ν ψ ^ 4)

private noncomputable def wZeta0 (θ : ℝ) : ℝ :=
  (wM A₀ ν)⁻¹ * ∫ τ in (0 : ℝ)..θ, wlx A₀ ν τ * (2 * wf A₀ ν τ ^ 2 - wa A₀ ν)

private noncomputable def wPhi (ψ : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..ψ, wly A₀ ν τ * wM A₀ ν * wg A₀ ν τ ^ 2 / wrho A₀ ν τ ^ 2

private lemma wrx_pos {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (θ : ℝ) : 0 < wrx A₀ ν θ :=
  Real.sqrt_pos.mpr (by nlinarith [wf1_pos hA₀ hν, sq_nonneg (wf A₀ ν θ)])

private lemma wlx_pos {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (θ : ℝ) : 0 < wlx A₀ ν θ :=
  inv_pos.mpr (wrx_pos hA₀ hν θ)

private lemma wrx_sq (θ : ℝ) : wrx A₀ ν θ ^ 2 = wf A₀ ν θ ^ 2 + wf1 A₀ ν ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma wfp_sq {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (θ : ℝ) :
    wfp A₀ ν θ ^ 2 = -wf A₀ ν θ ^ 4 + wa A₀ ν * wf A₀ ν θ ^ 2 + ν := by
  have hcos : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have hsub := wf0_sq_sub_wf1_sq hA₀ hν
  have hmul := wf0_sq_mul_wf1_sq hA₀ hν
  have hrx := wrx_sq A₀ ν θ
  unfold wfp wf at hrx ⊢
  calc (wf0 A₀ ν * Real.cos θ * wrx A₀ ν θ) ^ 2
      = wf0 A₀ ν ^ 2 * Real.cos θ ^ 2 * wrx A₀ ν θ ^ 2 := by ring
    _ = wf0 A₀ ν ^ 2 * (1 - Real.sin θ ^ 2) *
          ((wf0 A₀ ν * Real.sin θ) ^ 2 + wf1 A₀ ν ^ 2) := by rw [hcos, hrx]
    _ = -(wf0 A₀ ν * Real.sin θ) ^ 4 +
          (wf0 A₀ ν ^ 2 - wf1 A₀ ν ^ 2) * (wf0 A₀ ν * Real.sin θ) ^ 2 +
          wf0 A₀ ν ^ 2 * wf1 A₀ ν ^ 2 := by ring
    _ = -(wf0 A₀ ν * Real.sin θ) ^ 4 + wa A₀ ν * (wf0 A₀ ν * Real.sin θ) ^ 2 + ν := by
          rw [hsub, hmul]

private lemma wry_pos {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (ψ : ℝ) : 0 < wry A₀ ν ψ :=
  Real.sqrt_pos.mpr (by nlinarith [wNuG1Sq_pos hA₀ hν, sq_nonneg (wg A₀ ν ψ)])

private lemma wly_pos {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (ψ : ℝ) : 0 < wly A₀ ν ψ :=
  inv_pos.mpr (wry_pos hA₀ hν ψ)

private lemma wry_sq {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (ψ : ℝ) :
    wry A₀ ν ψ ^ 2 = ν * wg A₀ ν ψ ^ 2 + wNuG1Sq A₀ ν :=
  Real.sq_sqrt (by nlinarith [wNuG1Sq_pos hA₀ hν, sq_nonneg (wg A₀ ν ψ)])

private lemma wgp_sq {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (ψ : ℝ) :
    wgp A₀ ν ψ ^ 2 = -ν * wg A₀ ν ψ ^ 4 - (1 + wa A₀ ν) * wg A₀ ν ψ ^ 2 + 1 := by
  have hcos : Real.cos ψ ^ 2 = 1 - Real.sin ψ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq ψ]
  have hsub := wNuG1Sq_sub_nu_wg0_sq hA₀ hν
  have hmul := wg0_sq_mul_wNuG1Sq hA₀ hν
  have hry := wry_sq hA₀ hν ψ
  unfold wgp wg at hry ⊢
  calc (wg0 A₀ ν * Real.cos ψ * wry A₀ ν ψ) ^ 2
      = wg0 A₀ ν ^ 2 * Real.cos ψ ^ 2 * wry A₀ ν ψ ^ 2 := by ring
    _ = wg0 A₀ ν ^ 2 * (1 - Real.sin ψ ^ 2) *
          (ν * (wg0 A₀ ν * Real.sin ψ) ^ 2 + wNuG1Sq A₀ ν) := by rw [hcos, hry]
    _ = -ν * (wg0 A₀ ν * Real.sin ψ) ^ 4 -
          (wNuG1Sq A₀ ν - ν * wg0 A₀ ν ^ 2) * (wg0 A₀ ν * Real.sin ψ) ^ 2 +
          wg0 A₀ ν ^ 2 * wNuG1Sq A₀ ν := by ring
    _ = -ν * (wg0 A₀ ν * Real.sin ψ) ^ 4 -
          (1 + wa A₀ ν) * (wg0 A₀ ν * Real.sin ψ) ^ 2 + 1 := by rw [hsub, hmul]

private lemma wrho_rad_pos {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (ψ : ℝ) :
    0 < 1 - wa A₀ ν * wg A₀ ν ψ ^ 2 - ν * wg A₀ ν ψ ^ 4 := by
  have hs : Real.sin ψ ^ 2 ≤ 1 := Real.sin_sq_le_one ψ
  have hg2 : wg A₀ ν ψ ^ 2 ≤ wg0 A₀ ν ^ 2 := by
    unfold wg; nlinarith [sq_nonneg (wg0 A₀ ν)]
  have hg4 : wg A₀ ν ψ ^ 4 ≤ wg0 A₀ ν ^ 4 := by
    nlinarith [sq_nonneg (wg A₀ ν ψ)]
  have hq := wg0_quartic hA₀ hν
  have ha := wa_pos hA₀ hν
  have hg0pos := wg0_pos hA₀ hν
  nlinarith

private lemma wrho_pos {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (ψ : ℝ) : 0 < wrho A₀ ν ψ :=
  Real.sqrt_pos.mpr (wrho_rad_pos hA₀ hν ψ)

private lemma wrho_sq {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (ψ : ℝ) :
    wrho A₀ ν ψ ^ 2 = 1 - wa A₀ ν * wg A₀ ν ψ ^ 2 - ν * wg A₀ ν ψ ^ 4 :=
  Real.sq_sqrt (wrho_rad_pos hA₀ hν ψ).le

private lemma wg_sq_add_wgp_sq {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (ψ : ℝ) :
    wg A₀ ν ψ ^ 2 + wgp A₀ ν ψ ^ 2 = wrho A₀ ν ψ ^ 2 := by
  rw [wgp_sq hA₀ hν ψ, wrho_sq hA₀ hν ψ]; ring

private lemma abs_wf_mul_wg_lt_one {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (θ ψ : ℝ) :
    |wf A₀ ν θ * wg A₀ ν ψ| < 1 := by
  have hlt := wf0_mul_wg0_lt_one hA₀ hν
  have hprod_pos : 0 < wf0 A₀ ν * wg0 A₀ ν := mul_pos (wf0_pos hA₀ hν) (wg0_pos hA₀ hν)
  have hs1 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
  have hs2 : |Real.sin ψ| ≤ 1 := Real.abs_sin_le_one ψ
  have hs12 : |Real.sin θ| * |Real.sin ψ| ≤ 1 := by
    nlinarith [abs_nonneg (Real.sin θ), abs_nonneg (Real.sin ψ)]
  unfold wf wg
  rw [show wf0 A₀ ν * Real.sin θ * (wg0 A₀ ν * Real.sin ψ) =
    (wf0 A₀ ν * wg0 A₀ ν) * (Real.sin θ * Real.sin ψ) by ring,
    abs_mul, abs_mul, abs_mul, abs_of_pos (wf0_pos hA₀ hν), abs_of_pos (wg0_pos hA₀ hν)]
  nlinarith

private lemma one_sub_fg_pos {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (θ ψ : ℝ) :
    0 < 1 - wf A₀ ν θ * wg A₀ ν ψ := by
  linarith [(abs_lt.mp (abs_wf_mul_wg_lt_one hA₀ hν θ ψ)).2]

private lemma one_add_fg_pos {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (θ ψ : ℝ) :
    0 < 1 + wf A₀ ν θ * wg A₀ ν ψ := by
  linarith [(abs_lt.mp (abs_wf_mul_wg_lt_one hA₀ hν θ ψ)).1]

private lemma one_sub_fg_sq_pos {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (θ ψ : ℝ) :
    0 < 1 - wf A₀ ν θ ^ 2 * wg A₀ ν ψ ^ 2 := by
  nlinarith [one_sub_fg_pos hA₀ hν θ ψ, one_add_fg_pos hA₀ hν θ ψ]

/-! ### Section 3: 1D Derivatives and `C^2` Regularity -/

private lemma hasDerivAt_wf' {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (θ : ℝ) :
    HasDerivAt (wf A₀ ν) (wlx A₀ ν θ * wfp A₀ ν θ) θ := by
  have h := (Real.hasDerivAt_sin θ).const_mul (wf0 A₀ ν)
  refine h.congr_deriv ?_
  have hrx : wrx A₀ ν θ ≠ 0 := (wrx_pos hA₀ hν θ).ne'
  unfold wlx wfp; field_simp [hrx]

private lemma hasDerivAt_wrx {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (θ : ℝ) :
    HasDerivAt (wrx A₀ ν) (wlx A₀ ν θ * wf A₀ ν θ * (wf0 A₀ ν * Real.cos θ)) θ := by
  have hf : HasDerivAt (wf A₀ ν) (wf0 A₀ ν * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul (wf0 A₀ ν)
  have hrad : HasDerivAt (fun t ↦ wf A₀ ν t ^ 2 + wf1 A₀ ν ^ 2)
      (2 * wf A₀ ν θ * (wf0 A₀ ν * Real.cos θ)) θ :=
    ((hf.pow 2).add_const (wf1 A₀ ν ^ 2)).congr_deriv (by ring)
  have hne : wf A₀ ν θ ^ 2 + wf1 A₀ ν ^ 2 ≠ 0 := by
    nlinarith [wf1_pos hA₀ hν, sq_nonneg (wf A₀ ν θ)]
  refine (hrad.sqrt hne).congr_deriv ?_
  have hrx : wrx A₀ ν θ ≠ 0 := (wrx_pos hA₀ hν θ).ne'
  change (2 * wf A₀ ν θ * (wf0 A₀ ν * Real.cos θ)) / (2 * wrx A₀ ν θ) =
    wlx A₀ ν θ * wf A₀ ν θ * (wf0 A₀ ν * Real.cos θ)
  unfold wlx; field_simp [hrx]

private lemma hasDerivAt_wfp {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (θ : ℝ) :
    HasDerivAt (wfp A₀ ν) (wlx A₀ ν θ * (-2 * wf A₀ ν θ ^ 3 + wa A₀ ν * wf A₀ ν θ)) θ := by
  have h1 : HasDerivAt (fun t ↦ wf0 A₀ ν * Real.cos t) (-(wf0 A₀ ν * Real.sin θ)) θ :=
    ((Real.hasDerivAt_cos θ).const_mul (wf0 A₀ ν)).congr_deriv (by ring)
  have h2 := hasDerivAt_wrx hA₀ hν θ
  refine (h1.mul h2).congr_deriv ?_
  have hrx_ne : wrx A₀ ν θ ≠ 0 := (wrx_pos hA₀ hν θ).ne'
  have hrx_sq := wrx_sq A₀ ν θ
  have hcos : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hsub := wf0_sq_sub_wf1_sq hA₀ hν
  unfold wlx wf at hrx_sq ⊢
  field_simp [hrx_ne]
  rw [hcos, hrx_sq, ← hsub]; ring

private lemma hasDerivAt_wg' {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (ψ : ℝ) :
    HasDerivAt (wg A₀ ν) (wly A₀ ν ψ * wgp A₀ ν ψ) ψ := by
  have h := (Real.hasDerivAt_sin ψ).const_mul (wg0 A₀ ν)
  refine h.congr_deriv ?_
  have hry : wry A₀ ν ψ ≠ 0 := (wry_pos hA₀ hν ψ).ne'
  unfold wly wgp; field_simp [hry]

private lemma hasDerivAt_wry {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (ψ : ℝ) :
    HasDerivAt (wry A₀ ν) (wly A₀ ν ψ * ν * wg A₀ ν ψ * (wg0 A₀ ν * Real.cos ψ)) ψ := by
  have hg : HasDerivAt (wg A₀ ν) (wg0 A₀ ν * Real.cos ψ) ψ :=
    (Real.hasDerivAt_sin ψ).const_mul (wg0 A₀ ν)
  have hrad : HasDerivAt (fun t ↦ ν * wg A₀ ν t ^ 2 + wNuG1Sq A₀ ν)
      (ν * (2 * wg A₀ ν ψ * (wg0 A₀ ν * Real.cos ψ))) ψ :=
    (((hg.pow 2).const_mul ν).add_const (wNuG1Sq A₀ ν)).congr_deriv (by ring)
  have hne : ν * wg A₀ ν ψ ^ 2 + wNuG1Sq A₀ ν ≠ 0 := by
    nlinarith [wNuG1Sq_pos hA₀ hν, sq_nonneg (wg A₀ ν ψ)]
  refine (hrad.sqrt hne).congr_deriv ?_
  have hry : wry A₀ ν ψ ≠ 0 := (wry_pos hA₀ hν ψ).ne'
  change (ν * (2 * wg A₀ ν ψ * (wg0 A₀ ν * Real.cos ψ))) / (2 * wry A₀ ν ψ) =
    wly A₀ ν ψ * ν * wg A₀ ν ψ * (wg0 A₀ ν * Real.cos ψ)
  unfold wly; field_simp [hry]

private lemma hasDerivAt_wgp {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (ψ : ℝ) :
    HasDerivAt (wgp A₀ ν)
      (wly A₀ ν ψ * (-2 * ν * wg A₀ ν ψ ^ 3 - (1 + wa A₀ ν) * wg A₀ ν ψ)) ψ := by
  have h1 : HasDerivAt (fun t ↦ wg0 A₀ ν * Real.cos t) (-(wg0 A₀ ν * Real.sin ψ)) ψ :=
    ((Real.hasDerivAt_cos ψ).const_mul (wg0 A₀ ν)).congr_deriv (by ring)
  have h2 := hasDerivAt_wry hA₀ hν ψ
  refine (h1.mul h2).congr_deriv ?_
  have hry_ne : wry A₀ ν ψ ≠ 0 := (wry_pos hA₀ hν ψ).ne'
  have hry_sq := wry_sq hA₀ hν ψ
  have hcos : Real.cos ψ ^ 2 = 1 - Real.sin ψ ^ 2 := by linarith [Real.sin_sq_add_cos_sq ψ]
  have hsub := wNuG1Sq_sub_nu_wg0_sq hA₀ hν
  unfold wly wg at hry_sq ⊢
  field_simp [hry_ne]
  rw [hcos, hry_sq, ← hsub]; ring

private lemma hasDerivAt_wrho {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (ψ : ℝ) :
    HasDerivAt (wrho A₀ ν)
      (wly A₀ ν ψ * (-wg A₀ ν ψ * wgp A₀ ν ψ *
        (wa A₀ ν + 2 * ν * wg A₀ ν ψ ^ 2) / wrho A₀ ν ψ)) ψ := by
  have hg := hasDerivAt_wg' hA₀ hν ψ
  have h1 : HasDerivAt (fun t ↦ wa A₀ ν * wg A₀ ν t ^ 2)
      (wa A₀ ν * (2 * wg A₀ ν ψ * (wly A₀ ν ψ * wgp A₀ ν ψ))) ψ :=
    ((hg.pow 2).const_mul (wa A₀ ν)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t ↦ ν * wg A₀ ν t ^ 4)
      (ν * (4 * wg A₀ ν ψ ^ 3 * (wly A₀ ν ψ * wgp A₀ ν ψ))) ψ :=
    ((hg.pow 4).const_mul ν).congr_deriv (by ring)
  have hrad : HasDerivAt (fun t ↦ 1 - wa A₀ ν * wg A₀ ν t ^ 2 - ν * wg A₀ ν t ^ 4)
      (-(wa A₀ ν * (2 * wg A₀ ν ψ * (wly A₀ ν ψ * wgp A₀ ν ψ))) -
        ν * (4 * wg A₀ ν ψ ^ 3 * (wly A₀ ν ψ * wgp A₀ ν ψ))) ψ :=
    (((hasDerivAt_const ψ (1 : ℝ)).sub h1).sub h2).congr_deriv (by ring)
  refine (hrad.sqrt (wrho_rad_pos hA₀ hν ψ).ne').congr_deriv ?_
  have hrho_ne : wrho A₀ ν ψ ≠ 0 := (wrho_pos hA₀ hν ψ).ne'
  change (-(wa A₀ ν * (2 * wg A₀ ν ψ * (wly A₀ ν ψ * wgp A₀ ν ψ))) -
      ν * (4 * wg A₀ ν ψ ^ 3 * (wly A₀ ν ψ * wgp A₀ ν ψ))) / (2 * wrho A₀ ν ψ) =
    wly A₀ ν ψ * (-wg A₀ ν ψ * wgp A₀ ν ψ * (wa A₀ ν + 2 * ν * wg A₀ ν ψ ^ 2) / wrho A₀ ν ψ)
  field_simp [hrho_ne]; ring

private lemma contDiff_wf : ContDiff ℝ 2 (wf A₀ ν) :=
  contDiff_const.mul Real.contDiff_sin

private lemma contDiff_wrx {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) :
    ContDiff ℝ 2 (wrx A₀ ν) :=
  (((contDiff_wf A₀ ν).pow 2).add contDiff_const).sqrt fun θ ↦ by
    nlinarith [wf1_pos hA₀ hν, sq_nonneg (wf A₀ ν θ)]

private lemma contDiff_wlx {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) :
    ContDiff ℝ 2 (wlx A₀ ν) :=
  (contDiff_wrx hA₀ hν).inv fun θ ↦ (wrx_pos hA₀ hν θ).ne'

private lemma contDiff_wfp {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) :
    ContDiff ℝ 2 (wfp A₀ ν) :=
  (contDiff_const.mul Real.contDiff_cos).mul (contDiff_wrx hA₀ hν)

private lemma contDiff_wg : ContDiff ℝ 2 (wg A₀ ν) :=
  contDiff_const.mul Real.contDiff_sin

private lemma contDiff_wry {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) :
    ContDiff ℝ 2 (wry A₀ ν) :=
  ((contDiff_const.mul ((contDiff_wg A₀ ν).pow 2)).add contDiff_const).sqrt fun ψ ↦ by
    nlinarith [wNuG1Sq_pos hA₀ hν, sq_nonneg (wg A₀ ν ψ)]

private lemma contDiff_wly {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) :
    ContDiff ℝ 2 (wly A₀ ν) :=
  (contDiff_wry hA₀ hν).inv fun ψ ↦ (wry_pos hA₀ hν ψ).ne'

private lemma contDiff_wgp {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) :
    ContDiff ℝ 2 (wgp A₀ ν) :=
  (contDiff_const.mul Real.contDiff_cos).mul (contDiff_wry hA₀ hν)

private lemma contDiff_wrho {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) :
    ContDiff ℝ 2 (wrho A₀ ν) :=
  ((contDiff_const.sub (contDiff_const.mul ((contDiff_wg A₀ ν).pow 2))).sub
    (contDiff_const.mul ((contDiff_wg A₀ ν).pow 4))).sqrt fun ψ ↦ (wrho_rad_pos hA₀ hν ψ).ne'

private lemma hasDerivAt_wZeta0 {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (θ : ℝ) :
    HasDerivAt (wZeta0 A₀ ν) (wlx A₀ ν θ * (2 * wf A₀ ν θ ^ 2 - wa A₀ ν) / wM A₀ ν) θ := by
  let h : ℝ → ℝ := fun τ ↦ wlx A₀ ν τ * (2 * wf A₀ ν τ ^ 2 - wa A₀ ν)
  have hcont : Continuous h :=
    (contDiff_wlx hA₀ hν).continuous.mul
      ((continuous_const.mul ((contDiff_wf A₀ ν).continuous.pow 2)).sub continuous_const)
  have hint := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable (μ := volume) 0 θ)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 θ))
    hcont.continuousAt
  refine (hint.const_mul (wM A₀ ν)⁻¹).congr_deriv ?_
  dsimp [h]; ring

private lemma contDiff_wZeta0 {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) :
    ContDiff ℝ 2 (wZeta0 A₀ ν) := by
  have hh : ContDiff ℝ 1 (fun τ ↦ wlx A₀ ν τ * (2 * wf A₀ ν τ ^ 2 - wa A₀ ν)) :=
    ((contDiff_wlx hA₀ hν).mul
      ((contDiff_const.mul ((contDiff_wf A₀ ν).pow 2)).sub contDiff_const)).of_le one_le_two
  exact contDiff_const.mul (contDiff_integral_of_contDiff_one hh)

private lemma hasDerivAt_wPhi {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (ψ : ℝ) :
    HasDerivAt (wPhi A₀ ν) (wly A₀ ν ψ * wM A₀ ν * wg A₀ ν ψ ^ 2 / wrho A₀ ν ψ ^ 2) ψ := by
  let h : ℝ → ℝ := fun τ ↦ wly A₀ ν τ * wM A₀ ν * wg A₀ ν τ ^ 2 / wrho A₀ ν τ ^ 2
  have hcont : Continuous h :=
    (((contDiff_wly hA₀ hν).continuous.mul continuous_const).mul
      ((contDiff_wg A₀ ν).continuous.pow 2)).div
      ((contDiff_wrho hA₀ hν).continuous.pow 2) fun τ ↦ pow_ne_zero 2 (wrho_pos hA₀ hν τ).ne'
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable (μ := volume) 0 ψ)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 ψ))
    hcont.continuousAt

private lemma contDiff_wPhi {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) :
    ContDiff ℝ 2 (wPhi A₀ ν) := by
  have hh : ContDiff ℝ 1
      (fun τ ↦ wly A₀ ν τ * wM A₀ ν * wg A₀ ν τ ^ 2 / wrho A₀ ν τ ^ 2) :=
    ((((contDiff_wly hA₀ hν).mul contDiff_const).mul ((contDiff_wg A₀ ν).pow 2)).div
      ((contDiff_wrho hA₀ hν).pow 2) fun τ ↦ pow_ne_zero 2 (wrho_pos hA₀ hν τ).ne').of_le
      one_le_two
  exact contDiff_integral_of_contDiff_one hh

/-! ### Section 4: Surface Immersion `wX`, Frame `(wE1, wE2, wN)`, and Weingarten Identities -/

private noncomputable def wW (ψ : ℝ) : Euc[3] :=
  Real.cos (wPhi A₀ ν ψ) • e[(0 : Fin 3)] + Real.sin (wPhi A₀ ν ψ) • e[(1 : Fin 3)]

private noncomputable def wT (ψ : ℝ) : Euc[3] :=
  (-Real.sin (wPhi A₀ ν ψ)) • e[(0 : Fin 3)] + Real.cos (wPhi A₀ ν ψ) • e[(1 : Fin 3)]

private noncomputable def wXi (θ ψ : ℝ) : ℝ :=
  (-2 * wrho A₀ ν ψ * wf A₀ ν θ / (1 - wf A₀ ν θ * wg A₀ ν ψ) +
    wg A₀ ν ψ * (wa A₀ ν + 2 * ν * wg A₀ ν ψ ^ 2) / wrho A₀ ν ψ) / wM A₀ ν

private noncomputable def wEta (ψ : ℝ) : ℝ := -wgp A₀ ν ψ / wrho A₀ ν ψ

private noncomputable def wZeta (θ ψ : ℝ) : ℝ :=
  -2 * wfp A₀ ν θ * wg A₀ ν ψ / (wM A₀ ν * (1 - wf A₀ ν θ * wg A₀ ν ψ)) + wZeta0 A₀ ν θ

private noncomputable def wX (θ ψ : ℝ) : Euc[3] :=
  wXi A₀ ν θ ψ • wT A₀ ν ψ + wEta A₀ ν ψ • wW A₀ ν ψ + wZeta A₀ ν θ ψ • e[(2 : Fin 3)]

private noncomputable def wCpsi (θ ψ : ℝ) : ℝ :=
  (-(2 * ν * wg A₀ ν ψ ^ 2 + wa A₀ ν) + wf A₀ ν θ ^ 2 * (2 - wa A₀ ν * wg A₀ ν ψ ^ 2)) /
    (wM A₀ ν * (1 - wf A₀ ν θ ^ 2 * wg A₀ ν ψ ^ 2))

private noncomputable def wSpsi (θ ψ : ℝ) : ℝ :=
  2 * wfp A₀ ν θ * wrho A₀ ν ψ / (wM A₀ ν * (1 - wf A₀ ν θ ^ 2 * wg A₀ ν ψ ^ 2))

private noncomputable def wU (θ ψ : ℝ) : Euc[3] :=
  wCpsi A₀ ν θ ψ • wT A₀ ν ψ + wSpsi A₀ ν θ ψ • e[(2 : Fin 3)]

private noncomputable def wE1 (θ ψ : ℝ) : Euc[3] :=
  (-wSpsi A₀ ν θ ψ) • wT A₀ ν ψ + wCpsi A₀ ν θ ψ • e[(2 : Fin 3)]

private noncomputable def wE2 (θ ψ : ℝ) : Euc[3] :=
  (wg A₀ ν ψ / wrho A₀ ν ψ) • wW A₀ ν ψ - (wgp A₀ ν ψ / wrho A₀ ν ψ) • wU A₀ ν θ ψ

private noncomputable def wN (θ ψ : ℝ) : Euc[3] :=
  -((wgp A₀ ν ψ / wrho A₀ ν ψ) • wW A₀ ν ψ + (wg A₀ ν ψ / wrho A₀ ν ψ) • wU A₀ ν θ ψ)

private noncomputable def wEw (θ ψ : ℝ) : ℝ :=
  (1 + wf A₀ ν θ * wg A₀ ν ψ) / (1 - wf A₀ ν θ * wg A₀ ν ψ)

private noncomputable def wK1 (θ ψ : ℝ) : ℝ :=
  2 * wf A₀ ν θ * wg A₀ ν ψ / (1 + wf A₀ ν θ * wg A₀ ν ψ) ^ 2

private noncomputable def wK2 (θ ψ : ℝ) : ℝ :=
  (1 + wf A₀ ν θ ^ 2 * wg A₀ ν ψ ^ 2) / (1 + wf A₀ ν θ * wg A₀ ν ψ) ^ 2

private lemma wEw_pos {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (θ ψ : ℝ) :
    0 < wEw A₀ ν θ ψ :=
  div_pos (one_add_fg_pos hA₀ hν θ ψ) (one_sub_fg_pos hA₀ hν θ ψ)

private lemma wK1_add_wK2 {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (θ ψ : ℝ) :
    wK1 A₀ ν θ ψ + wK2 A₀ ν θ ψ = 1 := by
  have hpos : (1 + wf A₀ ν θ * wg A₀ ν ψ) ≠ 0 := (one_add_fg_pos hA₀ hν θ ψ).ne'
  unfold wK1 wK2; field_simp [hpos]; ring

private lemma wCpsi_sq_add_wSpsi_sq {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (θ ψ : ℝ) :
    wCpsi A₀ ν θ ψ ^ 2 + wSpsi A₀ ν θ ψ ^ 2 = 1 := by
  have hM_ne : wM A₀ ν ≠ 0 := (wM_pos (A₀ := A₀) hν).ne'
  have hd_ne : 1 - wf A₀ ν θ ^ 2 * wg A₀ ν ψ ^ 2 ≠ 0 := (one_sub_fg_sq_pos hA₀ hν θ ψ).ne'
  unfold wCpsi wSpsi
  set D : ℝ := 1 - wf A₀ ν θ ^ 2 * wg A₀ ν ψ ^ 2
  have hD : D ≠ 0 := hd_ne
  field_simp [hM_ne, hD]
  dsimp only [D]
  rw [wfp_sq hA₀ hν θ, wrho_sq hA₀ hν ψ, wM_sq (A₀ := A₀) hν]
  ring

private lemma wFrame_orthonormal {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (θ ψ : ℝ) :
    ‖wN A₀ ν θ ψ‖ = 1 ∧
      inner ℝ (wN A₀ ν θ ψ) (wE1 A₀ ν θ ψ) = 0 ∧
      inner ℝ (wN A₀ ν θ ψ) (wE2 A₀ ν θ ψ) = 0 ∧
      inner ℝ (wE1 A₀ ν θ ψ) (wE2 A₀ ν θ ψ) = 0 ∧
      ‖wE1 A₀ ν θ ψ‖ = 1 ∧ ‖wE2 A₀ ν θ ψ‖ = 1 := by
  set c := Real.cos (wPhi A₀ ν ψ)
  set s := Real.sin (wPhi A₀ ν ψ)
  set cp := wCpsi A₀ ν θ ψ
  set sp := wSpsi A₀ ν θ ψ
  set g := wg A₀ ν ψ / wrho A₀ ν ψ
  set gp := wgp A₀ ν ψ / wrho A₀ ν ψ
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hcp : cp ^ 2 + sp ^ 2 = 1 := wCpsi_sq_add_wSpsi_sq hA₀ hν θ ψ
  have hgg : g ^ 2 + gp ^ 2 = 1 := by
    have hr : wrho A₀ ν ψ ≠ 0 := (wrho_pos hA₀ hν ψ).ne'
    dsimp [g, gp]
    field_simp [hr]
    exact wg_sq_add_wgp_sq hA₀ hν ψ
  have hN0 : wN A₀ ν θ ψ 0 = -(gp * c - g * cp * s) := by
    simp [wN, wW, wU, wT, c, s, cp, g, gp]; ring
  have hN1 : wN A₀ ν θ ψ 1 = -(gp * s + g * cp * c) := by
    simp [wN, wW, wU, wT, c, s, cp, g, gp]; ring
  have hN2 : wN A₀ ν θ ψ 2 = -(g * sp) := by
    simp [wN, wW, wU, wT, sp, g]
  have hE10 : wE1 A₀ ν θ ψ 0 = sp * s := by
    simp [wE1, wT, s, sp]
  have hE11 : wE1 A₀ ν θ ψ 1 = -sp * c := by
    simp [wE1, wT, c, sp]
  have hE12 : wE1 A₀ ν θ ψ 2 = cp := by
    simp [wE1, wT, cp]
  have hE20 : wE2 A₀ ν θ ψ 0 = g * c + gp * cp * s := by
    simp [wE2, wW, wU, wT, c, s, cp, g, gp]; ring
  have hE21 : wE2 A₀ ν θ ψ 1 = g * s - gp * cp * c := by
    simp [wE2, wW, wU, wT, c, s, cp, g, gp]; ring
  have hE22 : wE2 A₀ ν θ ψ 2 = -(gp * sp) := by
    simp [wE2, wW, wU, wT, sp, gp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hsq : ‖wN A₀ ν θ ψ‖ ^ 2 = 1 := by
      rw [norm_sq_euc3_p, hN0, hN1, hN2]
      linear_combination (gp ^ 2 + g ^ 2 * cp ^ 2) * hcs + g ^ 2 * hcp + hgg
    nlinarith [norm_nonneg (wN A₀ ν θ ψ)]
  · rw [inner_euc3_p, hN0, hN1, hN2, hE10, hE11, hE12]
    linear_combination g * cp * sp * hcs
  · rw [inner_euc3_p, hN0, hN1, hN2, hE20, hE21, hE22]
    linear_combination -g * gp * hcs + g * gp * cp ^ 2 * hcs + g * gp * hcp
  · rw [inner_euc3_p, hE10, hE11, hE12, hE20, hE21, hE22]
    linear_combination gp * cp * sp * hcs
  · have hsq : ‖wE1 A₀ ν θ ψ‖ ^ 2 = 1 := by
      rw [norm_sq_euc3_p, hE10, hE11, hE12]
      linear_combination sp ^ 2 * hcs + hcp
    nlinarith [norm_nonneg (wE1 A₀ ν θ ψ)]
  · have hsq : ‖wE2 A₀ ν θ ψ‖ ^ 2 = 1 := by
      rw [norm_sq_euc3_p, hE20, hE21, hE22]
      linear_combination (g ^ 2 + gp ^ 2 * cp ^ 2) * hcs + gp ^ 2 * hcp + hgg
    nlinarith [norm_nonneg (wE2 A₀ ν θ ψ)]

private lemma hasDerivAt_wW {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (ψ : ℝ) :
    HasDerivAt (wW A₀ ν)
      ((wly A₀ ν ψ * wM A₀ ν * wg A₀ ν ψ ^ 2 / wrho A₀ ν ψ ^ 2) • wT A₀ ν ψ) ψ := by
  have hphi := hasDerivAt_wPhi hA₀ hν ψ
  have h0 := ((Real.hasDerivAt_cos (wPhi A₀ ν ψ)).comp ψ hphi).smul_const e[(0 : Fin 3)]
  have h1 := ((Real.hasDerivAt_sin (wPhi A₀ ν ψ)).comp ψ hphi).smul_const e[(1 : Fin 3)]
  refine (h0.add h1).congr_deriv ?_
  ext i; fin_cases i <;> simp [wT] <;> ring

private lemma hasDerivAt_wT {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (ψ : ℝ) :
    HasDerivAt (wT A₀ ν)
      ((-(wly A₀ ν ψ * wM A₀ ν * wg A₀ ν ψ ^ 2 / wrho A₀ ν ψ ^ 2)) • wW A₀ ν ψ) ψ := by
  have hphi := hasDerivAt_wPhi hA₀ hν ψ
  have h0 := (((Real.hasDerivAt_sin (wPhi A₀ ν ψ)).comp ψ hphi).neg).smul_const e[(0 : Fin 3)]
  have h1 := ((Real.hasDerivAt_cos (wPhi A₀ ν ψ)).comp ψ hphi).smul_const e[(1 : Fin 3)]
  refine (h0.add h1).congr_deriv ?_
  ext i; fin_cases i <;> simp [wW] <;> ring

private lemma hasDerivAt_wX_theta {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (θ ψ : ℝ) :
    HasDerivAt (fun t ↦ wX A₀ ν t ψ) ((wlx A₀ ν θ * wEw A₀ ν θ ψ) • wE1 A₀ ν θ ψ) θ := by
  have hf := hasDerivAt_wf' hA₀ hν θ
  have hfp := hasDerivAt_wfp hA₀ hν θ
  have hz0 := hasDerivAt_wZeta0 hA₀ hν θ
  have hM_ne : wM A₀ ν ≠ 0 := (wM_pos (A₀ := A₀) hν).ne'
  have h1fg : 1 - wf A₀ ν θ * wg A₀ ν ψ ≠ 0 := (one_sub_fg_pos hA₀ hν θ ψ).ne'
  have h1fg2 : 1 - wf A₀ ν θ ^ 2 * wg A₀ ν ψ ^ 2 ≠ 0 := (one_sub_fg_sq_pos hA₀ hν θ ψ).ne'
  have hxi : HasDerivAt (fun t ↦ wXi A₀ ν t ψ)
      (-(wlx A₀ ν θ * wEw A₀ ν θ ψ * wSpsi A₀ ν θ ψ)) θ := by
    have hnum : HasDerivAt (fun t ↦ -2 * wrho A₀ ν ψ * wf A₀ ν t)
        (-2 * wrho A₀ ν ψ * (wlx A₀ ν θ * wfp A₀ ν θ)) θ := hf.const_mul _
    have hden : HasDerivAt (fun t ↦ 1 - wf A₀ ν t * wg A₀ ν ψ)
        (-(wlx A₀ ν θ * wfp A₀ ν θ * wg A₀ ν ψ)) θ :=
      ((hasDerivAt_const θ (1 : ℝ)).sub (hf.mul_const (wg A₀ ν ψ))).congr_deriv (by ring)
    have hq := ((hnum.div hden h1fg).add_const
      (wg A₀ ν ψ * (wa A₀ ν + 2 * ν * wg A₀ ν ψ ^ 2) / wrho A₀ ν ψ)).div_const (wM A₀ ν)
    refine hq.congr_deriv ?_
    unfold wEw wSpsi
    field_simp [hM_ne, h1fg, h1fg2]; ring
  have hzeta : HasDerivAt (fun t ↦ wZeta A₀ ν t ψ)
      (wlx A₀ ν θ * wEw A₀ ν θ ψ * wCpsi A₀ ν θ ψ) θ := by
    have hnum : HasDerivAt (fun t ↦ -2 * wfp A₀ ν t * wg A₀ ν ψ)
        (-2 * (wlx A₀ ν θ * (-2 * wf A₀ ν θ ^ 3 + wa A₀ ν * wf A₀ ν θ)) * wg A₀ ν ψ) θ :=
      (hfp.const_mul (-2)).mul_const (wg A₀ ν ψ)
    have hden : HasDerivAt (fun t ↦ wM A₀ ν * (1 - wf A₀ ν t * wg A₀ ν ψ))
        (wM A₀ ν * (-(wlx A₀ ν θ * wfp A₀ ν θ * wg A₀ ν ψ))) θ :=
      (((hasDerivAt_const θ (1 : ℝ)).sub (hf.mul_const (wg A₀ ν ψ))).const_mul
        (wM A₀ ν)).congr_deriv (by ring)
    have hq := (hnum.div hden (mul_ne_zero hM_ne h1fg)).add hz0
    refine hq.congr_deriv ?_
    unfold wEw wCpsi
    field_simp [hM_ne, h1fg, h1fg2]
    rw [wfp_sq hA₀ hν θ]; ring
  have h1 := hxi.smul_const (wT A₀ ν ψ)
  have h2 := hasDerivAt_const θ (wEta A₀ ν ψ • wW A₀ ν ψ)
  have h3 := hzeta.smul_const e[(2 : Fin 3)]
  refine ((h1.add h2).add h3).congr_deriv ?_
  ext i; fin_cases i <;> simp [wE1, wT] <;> ring

private lemma hasDerivAt_wEta {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (ψ : ℝ) :
    HasDerivAt (wEta A₀ ν)
      (wly A₀ ν ψ * (wg A₀ ν ψ / wrho A₀ ν ψ +
        wg A₀ ν ψ ^ 3 * (wa A₀ ν + 2 * ν * wg A₀ ν ψ ^ 2) / wrho A₀ ν ψ ^ 3)) ψ := by
  have hgp := hasDerivAt_wgp hA₀ hν ψ
  have hrho := hasDerivAt_wrho hA₀ hν ψ
  have hrho_ne : wrho A₀ ν ψ ≠ 0 := (wrho_pos hA₀ hν ψ).ne'
  have hneg : HasDerivAt (fun t ↦ -wgp A₀ ν t)
      (-(wly A₀ ν ψ * (-2 * ν * wg A₀ ν ψ ^ 3 - (1 + wa A₀ ν) * wg A₀ ν ψ))) ψ := hgp.neg
  refine (hneg.div hrho hrho_ne).congr_deriv ?_
  field_simp [hrho_ne]
  rw [wgp_sq hA₀ hν ψ, wrho_sq hA₀ hν ψ]; ring

private lemma hasDerivAt_wX_psi {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (θ ψ : ℝ) :
    HasDerivAt (fun t ↦ wX A₀ ν θ t) ((wly A₀ ν ψ * wEw A₀ ν θ ψ) • wE2 A₀ ν θ ψ) ψ := by
  have hg := hasDerivAt_wg' hA₀ hν ψ
  have hrho := hasDerivAt_wrho hA₀ hν ψ
  have heta := hasDerivAt_wEta hA₀ hν ψ
  have hW := hasDerivAt_wW hA₀ hν ψ
  have hT := hasDerivAt_wT hA₀ hν ψ
  have hM_ne : wM A₀ ν ≠ 0 := (wM_pos (A₀ := A₀) hν).ne'
  have hrho_ne : wrho A₀ ν ψ ≠ 0 := (wrho_pos hA₀ hν ψ).ne'
  have h1fg : 1 - wf A₀ ν θ * wg A₀ ν ψ ≠ 0 := (one_sub_fg_pos hA₀ hν θ ψ).ne'
  have h1fg2 : 1 - wf A₀ ν θ ^ 2 * wg A₀ ν ψ ^ 2 ≠ 0 := (one_sub_fg_sq_pos hA₀ hν θ ψ).ne'
  set dPhi : ℝ := wly A₀ ν ψ * wM A₀ ν * wg A₀ ν ψ ^ 2 / wrho A₀ ν ψ ^ 2
  have hxi : HasDerivAt (fun t ↦ wXi A₀ ν θ t)
      (-(wly A₀ ν ψ * wEw A₀ ν θ ψ * (wgp A₀ ν ψ / wrho A₀ ν ψ) * wCpsi A₀ ν θ ψ) -
        dPhi * wEta A₀ ν ψ) ψ := by
    have hnum1 : HasDerivAt (fun t ↦ -2 * wrho A₀ ν t * wf A₀ ν θ)
        (-2 * (wly A₀ ν ψ * (-wg A₀ ν ψ * wgp A₀ ν ψ *
          (wa A₀ ν + 2 * ν * wg A₀ ν ψ ^ 2) / wrho A₀ ν ψ)) * wf A₀ ν θ) ψ :=
      (hrho.const_mul (-2)).mul_const (wf A₀ ν θ)
    have hden1 : HasDerivAt (fun t ↦ 1 - wf A₀ ν θ * wg A₀ ν t)
        (-(wf A₀ ν θ * (wly A₀ ν ψ * wgp A₀ ν ψ))) ψ :=
      ((hasDerivAt_const ψ (1 : ℝ)).sub (hg.const_mul (wf A₀ ν θ))).congr_deriv (by ring)
    have hterm1 := hnum1.div hden1 h1fg
    have hpoly : HasDerivAt (fun t ↦ wa A₀ ν + 2 * ν * wg A₀ ν t ^ 2)
        (2 * ν * (2 * wg A₀ ν ψ * (wly A₀ ν ψ * wgp A₀ ν ψ))) ψ :=
      ((hasDerivAt_const ψ (wa A₀ ν)).add ((hg.pow 2).const_mul (2 * ν))).congr_deriv (by ring)
    have hterm2 := (hg.mul hpoly).div hrho hrho_ne
    refine ((hterm1.add hterm2).div_const (wM A₀ ν)).congr_deriv ?_
    unfold wEw wCpsi wEta
    dsimp only [dPhi]
    simp only [Pi.mul_apply]
    set D₁ : ℝ := 1 - wf A₀ ν θ * wg A₀ ν ψ
    set D₂ : ℝ := 1 - wf A₀ ν θ ^ 2 * wg A₀ ν ψ ^ 2
    have hD₁ : D₁ ≠ 0 := h1fg
    have hD₂ : D₂ ≠ 0 := h1fg2
    field_simp [hM_ne, hrho_ne, hD₁, hD₂]
    dsimp only [D₁, D₂]
    rw [wrho_sq hA₀ hν ψ, wM_sq (A₀ := A₀) hν]
    ring
  have hzeta : HasDerivAt (fun t ↦ wZeta A₀ ν θ t)
      (-(wly A₀ ν ψ * wEw A₀ ν θ ψ * (wgp A₀ ν ψ / wrho A₀ ν ψ) * wSpsi A₀ ν θ ψ)) ψ := by
    have hnum : HasDerivAt (fun t ↦ -2 * wfp A₀ ν θ * wg A₀ ν t)
        (-2 * wfp A₀ ν θ * (wly A₀ ν ψ * wgp A₀ ν ψ)) ψ := hg.const_mul _
    have hden : HasDerivAt (fun t ↦ wM A₀ ν * (1 - wf A₀ ν θ * wg A₀ ν t))
        (wM A₀ ν * (-(wf A₀ ν θ * (wly A₀ ν ψ * wgp A₀ ν ψ)))) ψ :=
      (((hasDerivAt_const ψ (1 : ℝ)).sub (hg.const_mul (wf A₀ ν θ))).const_mul
        (wM A₀ ν)).congr_deriv (by ring)
    refine ((hnum.div hden (mul_ne_zero hM_ne h1fg)).add_const (wZeta0 A₀ ν θ)).congr_deriv ?_
    unfold wEw wSpsi
    set D₁ : ℝ := 1 - wf A₀ ν θ * wg A₀ ν ψ
    set D₂ : ℝ := 1 - wf A₀ ν θ ^ 2 * wg A₀ ν ψ ^ 2
    have hD₁ : D₁ ≠ 0 := h1fg
    have hD₂ : D₂ ≠ 0 := h1fg2
    field_simp [hM_ne, hrho_ne, hD₁, hD₂]; dsimp only [D₁, D₂]; ring
  have hW_coeff :
      wly A₀ ν ψ * (wg A₀ ν ψ / wrho A₀ ν ψ +
        wg A₀ ν ψ ^ 3 * (wa A₀ ν + 2 * ν * wg A₀ ν ψ ^ 2) / wrho A₀ ν ψ ^ 3) -
        dPhi * wXi A₀ ν θ ψ =
      wly A₀ ν ψ * wEw A₀ ν θ ψ * (wg A₀ ν ψ / wrho A₀ ν ψ) := by
    unfold wXi wEw; dsimp only [dPhi]
    set D₁ : ℝ := 1 - wf A₀ ν θ * wg A₀ ν ψ
    have hD₁ : D₁ ≠ 0 := h1fg
    field_simp [hM_ne, hrho_ne, hD₁]; dsimp only [D₁]; ring
  have h1 := hxi.smul hT
  have h2 := heta.smul hW
  have h3 := hzeta.smul_const e[(2 : Fin 3)]
  refine ((h1.add h2).add h3).congr_deriv ?_
  ext i; fin_cases i
  · simp [wE2, wU, wW, wT]
    linear_combination Real.cos (wPhi A₀ ν ψ) * hW_coeff
  · simp [wE2, wU, wW, wT]
    linear_combination Real.sin (wPhi A₀ ν ψ) * hW_coeff
  · simp [wE2, wU, wW, wT]; ring

private lemma hasDerivAt_wN_theta {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (θ ψ : ℝ) :
    HasDerivAt (fun t ↦ wN A₀ ν t ψ)
      ((wK1 A₀ ν θ ψ * (wlx A₀ ν θ * wEw A₀ ν θ ψ)) • wE1 A₀ ν θ ψ) θ := by
  have hf := hasDerivAt_wf' hA₀ hν θ
  have hfp := hasDerivAt_wfp hA₀ hν θ
  have hM_ne : wM A₀ ν ≠ 0 := (wM_pos (A₀ := A₀) hν).ne'
  have hrho_ne : wrho A₀ ν ψ ≠ 0 := (wrho_pos hA₀ hν ψ).ne'
  have h1fg : 1 - wf A₀ ν θ * wg A₀ ν ψ ≠ 0 := (one_sub_fg_pos hA₀ hν θ ψ).ne'
  have h1pfg : 1 + wf A₀ ν θ * wg A₀ ν ψ ≠ 0 := (one_add_fg_pos hA₀ hν θ ψ).ne'
  have h1fg2 : 1 - wf A₀ ν θ ^ 2 * wg A₀ ν ψ ^ 2 ≠ 0 := (one_sub_fg_sq_pos hA₀ hν θ ψ).ne'
  have hc : HasDerivAt (fun t ↦ wCpsi A₀ ν t ψ)
      (wlx A₀ ν θ * (2 * wf A₀ ν θ * wrho A₀ ν ψ / (1 - wf A₀ ν θ ^ 2 * wg A₀ ν ψ ^ 2)) *
        wSpsi A₀ ν θ ψ) θ := by
    have hnum : HasDerivAt
        (fun t ↦ -(2 * ν * wg A₀ ν ψ ^ 2 + wa A₀ ν) +
          wf A₀ ν t ^ 2 * (2 - wa A₀ ν * wg A₀ ν ψ ^ 2))
        (2 * wf A₀ ν θ * (wlx A₀ ν θ * wfp A₀ ν θ) * (2 - wa A₀ ν * wg A₀ ν ψ ^ 2)) θ :=
      (((hf.pow 2).mul_const (2 - wa A₀ ν * wg A₀ ν ψ ^ 2)).const_add _).congr_deriv (by ring)
    have hden : HasDerivAt (fun t ↦ wM A₀ ν * (1 - wf A₀ ν t ^ 2 * wg A₀ ν ψ ^ 2))
        (wM A₀ ν * (-(2 * wf A₀ ν θ * (wlx A₀ ν θ * wfp A₀ ν θ) * wg A₀ ν ψ ^ 2))) θ :=
      (((hasDerivAt_const θ (1 : ℝ)).sub ((hf.pow 2).mul_const (wg A₀ ν ψ ^ 2))).const_mul
        (wM A₀ ν)).congr_deriv (by ring)
    refine (hnum.div hden (mul_ne_zero hM_ne h1fg2)).congr_deriv ?_
    unfold wSpsi
    field_simp [hM_ne, h1fg2]
    rw [wrho_sq hA₀ hν ψ]; ring
  have hs : HasDerivAt (fun t ↦ wSpsi A₀ ν t ψ)
      (-(wlx A₀ ν θ * (2 * wf A₀ ν θ * wrho A₀ ν ψ / (1 - wf A₀ ν θ ^ 2 * wg A₀ ν ψ ^ 2)) *
        wCpsi A₀ ν θ ψ)) θ := by
    have hnum : HasDerivAt (fun t ↦ 2 * wfp A₀ ν t * wrho A₀ ν ψ)
        (2 * (wlx A₀ ν θ * (-2 * wf A₀ ν θ ^ 3 + wa A₀ ν * wf A₀ ν θ)) * wrho A₀ ν ψ) θ :=
      (hfp.const_mul 2).mul_const (wrho A₀ ν ψ)
    have hden : HasDerivAt (fun t ↦ wM A₀ ν * (1 - wf A₀ ν t ^ 2 * wg A₀ ν ψ ^ 2))
        (wM A₀ ν * (-(2 * wf A₀ ν θ * (wlx A₀ ν θ * wfp A₀ ν θ) * wg A₀ ν ψ ^ 2))) θ :=
      (((hasDerivAt_const θ (1 : ℝ)).sub ((hf.pow 2).mul_const (wg A₀ ν ψ ^ 2))).const_mul
        (wM A₀ ν)).congr_deriv (by ring)
    refine (hnum.div hden (mul_ne_zero hM_ne h1fg2)).congr_deriv ?_
    unfold wCpsi
    field_simp [hM_ne, h1fg2]
    rw [wfp_sq hA₀ hν θ]; ring
  have hU : HasDerivAt (fun t ↦ wU A₀ ν t ψ)
      ((wlx A₀ ν θ * (2 * wf A₀ ν θ * wrho A₀ ν ψ / (1 - wf A₀ ν θ ^ 2 * wg A₀ ν ψ ^ 2)) *
        wSpsi A₀ ν θ ψ) • wT A₀ ν ψ +
      (-(wlx A₀ ν θ * (2 * wf A₀ ν θ * wrho A₀ ν ψ / (1 - wf A₀ ν θ ^ 2 * wg A₀ ν ψ ^ 2)) *
        wCpsi A₀ ν θ ψ)) • e[(2 : Fin 3)]) θ :=
    (hc.smul_const (wT A₀ ν ψ)).add (hs.smul_const e[(2 : Fin 3)])
  have hN := ((hasDerivAt_const θ ((wgp A₀ ν ψ / wrho A₀ ν ψ) • wW A₀ ν ψ)).add
    (hU.const_smul (wg A₀ ν ψ / wrho A₀ ν ψ))).neg
  refine hN.congr_deriv ?_
  have hfactor : wg A₀ ν ψ / wrho A₀ ν ψ *
      (wlx A₀ ν θ * (2 * wf A₀ ν θ * wrho A₀ ν ψ / (1 - wf A₀ ν θ ^ 2 * wg A₀ ν ψ ^ 2))) =
      wK1 A₀ ν θ ψ * (wlx A₀ ν θ * wEw A₀ ν θ ψ) := by
    unfold wK1 wEw; field_simp [hrho_ne, h1fg, h1pfg, h1fg2]; ring
  ext i; fin_cases i
  · simp [wE1, wT]; linear_combination Real.sin (wPhi A₀ ν ψ) * wSpsi A₀ ν θ ψ * hfactor
  · simp [wE1, wT]; linear_combination Real.cos (wPhi A₀ ν ψ) * wSpsi A₀ ν θ ψ * hfactor
  · simp [wE1, wT]; linear_combination wCpsi A₀ ν θ ψ * hfactor

private lemma hasDerivAt_wN_psi {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (θ ψ : ℝ) :
    HasDerivAt (fun t ↦ wN A₀ ν θ t)
      ((wK2 A₀ ν θ ψ * (wly A₀ ν ψ * wEw A₀ ν θ ψ)) • wE2 A₀ ν θ ψ) ψ := by
  have hg := hasDerivAt_wg' hA₀ hν ψ
  have hrho := hasDerivAt_wrho hA₀ hν ψ
  have heta := hasDerivAt_wEta hA₀ hν ψ
  have hW := hasDerivAt_wW hA₀ hν ψ
  have hT := hasDerivAt_wT hA₀ hν ψ
  have hM_ne : wM A₀ ν ≠ 0 := (wM_pos (A₀ := A₀) hν).ne'
  have hrho_ne : wrho A₀ ν ψ ≠ 0 := (wrho_pos hA₀ hν ψ).ne'
  have h1fg : 1 - wf A₀ ν θ * wg A₀ ν ψ ≠ 0 := (one_sub_fg_pos hA₀ hν θ ψ).ne'
  have h1pfg : 1 + wf A₀ ν θ * wg A₀ ν ψ ≠ 0 := (one_add_fg_pos hA₀ hν θ ψ).ne'
  have h1fg2 : 1 - wf A₀ ν θ ^ 2 * wg A₀ ν ψ ^ 2 ≠ 0 := (one_sub_fg_sq_pos hA₀ hν θ ψ).ne'
  set dPhi : ℝ := wly A₀ ν ψ * wM A₀ ν * wg A₀ ν ψ ^ 2 / wrho A₀ ν ψ ^ 2
  have hN_eq : (fun t ↦ wN A₀ ν θ t) = fun t ↦
      wEta A₀ ν t • wW A₀ ν t +
      (-(wg A₀ ν t / wrho A₀ ν t * wCpsi A₀ ν θ t)) • wT A₀ ν t +
      (-(2 * wfp A₀ ν θ * wg A₀ ν t / (wM A₀ ν * (1 - wf A₀ ν θ ^ 2 * wg A₀ ν t ^ 2)))) •
        e[(2 : Fin 3)] := by
    funext t
    have hrt : wrho A₀ ν t ≠ 0 := (wrho_pos hA₀ hν t).ne'
    have hsp : wg A₀ ν t / wrho A₀ ν t * wSpsi A₀ ν θ t =
        2 * wfp A₀ ν θ * wg A₀ ν t / (wM A₀ ν * (1 - wf A₀ ν θ ^ 2 * wg A₀ ν t ^ 2)) := by
      unfold wSpsi; field_simp [hrt]
    ext i; fin_cases i <;> simp [wN, wEta, wU, wW, wT, hsp] <;> ring
  rw [hN_eq]
  have hgc : HasDerivAt (fun t ↦ -(wg A₀ ν t / wrho A₀ ν t * wCpsi A₀ ν θ t))
      (-(wK2 A₀ ν θ ψ * (wly A₀ ν ψ * wEw A₀ ν θ ψ) *
          (wgp A₀ ν ψ / wrho A₀ ν ψ) * wCpsi A₀ ν θ ψ) -
        wEta A₀ ν ψ * dPhi) ψ := by
    have hgr := hg.div hrho hrho_ne
    have hnum : HasDerivAt
        (fun t ↦ -(2 * ν * wg A₀ ν t ^ 2 + wa A₀ ν) +
          wf A₀ ν θ ^ 2 * (2 - wa A₀ ν * wg A₀ ν t ^ 2))
        (-(2 * ν * (2 * wg A₀ ν ψ * (wly A₀ ν ψ * wgp A₀ ν ψ))) +
          wf A₀ ν θ ^ 2 * (-(wa A₀ ν * (2 * wg A₀ ν ψ * (wly A₀ ν ψ * wgp A₀ ν ψ))))) ψ := by
      have h1 : HasDerivAt (fun t ↦ -(2 * ν * wg A₀ ν t ^ 2 + wa A₀ ν))
          (-(2 * ν * (2 * wg A₀ ν ψ * (wly A₀ ν ψ * wgp A₀ ν ψ)))) ψ :=
        (((hg.pow 2).const_mul (2 * ν)).add_const (wa A₀ ν)).neg.congr_deriv (by ring)
      have h2 : HasDerivAt (fun t ↦ wf A₀ ν θ ^ 2 * (2 - wa A₀ ν * wg A₀ ν t ^ 2))
          (wf A₀ ν θ ^ 2 * (-(wa A₀ ν * (2 * wg A₀ ν ψ * (wly A₀ ν ψ * wgp A₀ ν ψ))))) ψ :=
        (((hasDerivAt_const ψ (2 : ℝ)).sub ((hg.pow 2).const_mul (wa A₀ ν))).const_mul
          _).congr_deriv (by ring)
      exact h1.add h2
    have hden : HasDerivAt (fun t ↦ wM A₀ ν * (1 - wf A₀ ν θ ^ 2 * wg A₀ ν t ^ 2))
        (wM A₀ ν * (-(wf A₀ ν θ ^ 2 * (2 * wg A₀ ν ψ * (wly A₀ ν ψ * wgp A₀ ν ψ))))) ψ :=
      (((hasDerivAt_const ψ (1 : ℝ)).sub ((hg.pow 2).const_mul (wf A₀ ν θ ^ 2))).const_mul
        (wM A₀ ν)).congr_deriv (by ring)
    have hc := hnum.div hden (mul_ne_zero hM_ne h1fg2)
    refine (hgr.mul hc).neg.congr_deriv ?_
    unfold wCpsi wK2 wEw wEta
    dsimp only [dPhi]
    simp only [Pi.div_apply]
    set D₁ : ℝ := 1 - wf A₀ ν θ * wg A₀ ν ψ
    set P₁ : ℝ := 1 + wf A₀ ν θ * wg A₀ ν ψ
    set D₂ : ℝ := 1 - wf A₀ ν θ ^ 2 * wg A₀ ν ψ ^ 2
    have hD₁ : D₁ ≠ 0 := h1fg
    have hP₁ : P₁ ≠ 0 := h1pfg
    have hD₂ : D₂ ≠ 0 := h1fg2
    field_simp [hM_ne, hrho_ne, hD₁, hP₁, hD₂]
    dsimp only [D₁, P₁, D₂]
    rw [wrho_sq hA₀ hν ψ, wM_sq (A₀ := A₀) hν]
    ring
  have hgs : HasDerivAt
      (fun t ↦ -(2 * wfp A₀ ν θ * wg A₀ ν t / (wM A₀ ν * (1 - wf A₀ ν θ ^ 2 * wg A₀ ν t ^ 2))))
      (-(wK2 A₀ ν θ ψ * (wly A₀ ν ψ * wEw A₀ ν θ ψ) *
        (wgp A₀ ν ψ / wrho A₀ ν ψ) * wSpsi A₀ ν θ ψ)) ψ := by
    have hnum : HasDerivAt (fun t ↦ 2 * wfp A₀ ν θ * wg A₀ ν t)
        (2 * wfp A₀ ν θ * (wly A₀ ν ψ * wgp A₀ ν ψ)) ψ := hg.const_mul _
    have hden : HasDerivAt (fun t ↦ wM A₀ ν * (1 - wf A₀ ν θ ^ 2 * wg A₀ ν t ^ 2))
        (wM A₀ ν * (-(wf A₀ ν θ ^ 2 * (2 * wg A₀ ν ψ * (wly A₀ ν ψ * wgp A₀ ν ψ))))) ψ :=
      (((hasDerivAt_const ψ (1 : ℝ)).sub ((hg.pow 2).const_mul (wf A₀ ν θ ^ 2))).const_mul
        (wM A₀ ν)).congr_deriv (by ring)
    refine (hnum.div hden (mul_ne_zero hM_ne h1fg2)).neg.congr_deriv ?_
    unfold wK2 wEw wSpsi
    set D₁ : ℝ := 1 - wf A₀ ν θ * wg A₀ ν ψ
    set P₁ : ℝ := 1 + wf A₀ ν θ * wg A₀ ν ψ
    set D₂ : ℝ := 1 - wf A₀ ν θ ^ 2 * wg A₀ ν ψ ^ 2
    have hD₁ : D₁ ≠ 0 := h1fg
    have hP₁ : P₁ ≠ 0 := h1pfg
    have hD₂ : D₂ ≠ 0 := h1fg2
    field_simp [hM_ne, hrho_ne, hD₁, hP₁, hD₂]; dsimp only [D₁, P₁, D₂]; ring
  have hW_coeff :
      wly A₀ ν ψ * (wg A₀ ν ψ / wrho A₀ ν ψ +
        wg A₀ ν ψ ^ 3 * (wa A₀ ν + 2 * ν * wg A₀ ν ψ ^ 2) / wrho A₀ ν ψ ^ 3) +
        (wg A₀ ν ψ / wrho A₀ ν ψ * wCpsi A₀ ν θ ψ) * dPhi =
      wK2 A₀ ν θ ψ * (wly A₀ ν ψ * wEw A₀ ν θ ψ) * (wg A₀ ν ψ / wrho A₀ ν ψ) := by
    unfold wCpsi wK2 wEw; dsimp only [dPhi]
    set D₁ : ℝ := 1 - wf A₀ ν θ * wg A₀ ν ψ
    set P₁ : ℝ := 1 + wf A₀ ν θ * wg A₀ ν ψ
    set D₂ : ℝ := 1 - wf A₀ ν θ ^ 2 * wg A₀ ν ψ ^ 2
    have hD₁ : D₁ ≠ 0 := h1fg
    have hP₁ : P₁ ≠ 0 := h1pfg
    have hD₂ : D₂ ≠ 0 := h1fg2
    field_simp [hM_ne, hrho_ne, hD₁, hP₁, hD₂]
    dsimp only [D₁, P₁, D₂]
    rw [wrho_sq hA₀ hν ψ]; ring
  have h1 := heta.smul hW
  have h2 := hgc.smul hT
  have h3 := hgs.smul_const e[(2 : Fin 3)]
  refine ((h1.add h2).add h3).congr_deriv ?_
  ext i; fin_cases i
  · simp [wE2, wU, wW, wT]; linear_combination Real.cos (wPhi A₀ ν ψ) * hW_coeff
  · simp [wE2, wU, wW, wT]; linear_combination Real.sin (wPhi A₀ ν ψ) * hW_coeff
  · simp [wE2, wU, wW, wT]; ring

/-! ### Section 5: `C^2` Regularity, `(2π, 2π)` Periodicity, and Main Parametrization Theorem -/

private lemma contDiff_wX_rescaled {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (m : ℕ) :
    ContDiff ℝ 2 (fun u : Euc[2] ↦ wX A₀ ν (u 0) ((m : ℝ) * u 1)) := by
  let π₀ : Euc[2] →L[ℝ] ℝ := EuclideanSpace.proj 0
  let π₁ : Euc[2] →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hθ : ContDiff ℝ 2 (fun u : Euc[2] ↦ π₀ u) := π₀.contDiff
  have hψ : ContDiff ℝ 2 (fun u : Euc[2] ↦ (m : ℝ) * π₁ u) := contDiff_const.mul π₁.contDiff
  have hf := (contDiff_wf A₀ ν).comp hθ
  have hfp := (contDiff_wfp hA₀ hν).comp hθ
  have hz0 := (contDiff_wZeta0 hA₀ hν).comp hθ
  have hg := (contDiff_wg A₀ ν).comp hψ
  have hgp := (contDiff_wgp hA₀ hν).comp hψ
  have hrho := (contDiff_wrho hA₀ hν).comp hψ
  have hphi := (contDiff_wPhi hA₀ hν).comp hψ
  have hW : ContDiff ℝ 2 (fun u : Euc[2] ↦ wW A₀ ν ((m : ℝ) * u 1)) :=
    ((Real.contDiff_cos.comp hphi).smul contDiff_const).add
      ((Real.contDiff_sin.comp hphi).smul contDiff_const)
  have hT : ContDiff ℝ 2 (fun u : Euc[2] ↦ wT A₀ ν ((m : ℝ) * u 1)) :=
    (((Real.contDiff_sin.comp hphi).neg).smul contDiff_const).add
      ((Real.contDiff_cos.comp hphi).smul contDiff_const)
  have h1fg : ContDiff ℝ 2 (fun u : Euc[2] ↦ 1 - wf A₀ ν (u 0) * wg A₀ ν ((m : ℝ) * u 1)) :=
    contDiff_const.sub (hf.mul hg)
  have hxi : ContDiff ℝ 2 (fun u : Euc[2] ↦ wXi A₀ ν (u 0) ((m : ℝ) * u 1)) :=
    ((((contDiff_const.mul hrho).mul hf).div h1fg fun u ↦ (one_sub_fg_pos hA₀ hν _ _).ne').add
      ((hg.mul (contDiff_const.add (contDiff_const.mul (hg.pow 2)))).div hrho
        fun u ↦ (wrho_pos hA₀ hν _).ne')).div_const (wM A₀ ν)
  have heta : ContDiff ℝ 2 (fun u : Euc[2] ↦ wEta A₀ ν ((m : ℝ) * u 1)) :=
    hgp.neg.div hrho fun u ↦ (wrho_pos hA₀ hν _).ne'
  have hzeta : ContDiff ℝ 2 (fun u : Euc[2] ↦ wZeta A₀ ν (u 0) ((m : ℝ) * u 1)) :=
    (((contDiff_const.mul hfp).mul hg).div (contDiff_const.mul h1fg)
      fun u ↦ mul_ne_zero (wM_pos (A₀ := A₀) hν).ne' (one_sub_fg_pos hA₀ hν _ _).ne').add hz0
  exact ((hxi.smul hT).add (heta.smul hW)).add (hzeta.smul contDiff_const)

private lemma contDiff_wN_rescaled {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (m : ℕ) :
    ContDiff ℝ 1 (fun u : Euc[2] ↦ wN A₀ ν (u 0) ((m : ℝ) * u 1)) := by
  let π₀ : Euc[2] →L[ℝ] ℝ := EuclideanSpace.proj 0
  let π₁ : Euc[2] →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hθ : ContDiff ℝ 2 (fun u : Euc[2] ↦ π₀ u) := π₀.contDiff
  have hψ : ContDiff ℝ 2 (fun u : Euc[2] ↦ (m : ℝ) * π₁ u) := contDiff_const.mul π₁.contDiff
  have hf := (contDiff_wf A₀ ν).comp hθ
  have hfp := (contDiff_wfp hA₀ hν).comp hθ
  have hg := (contDiff_wg A₀ ν).comp hψ
  have hgp := (contDiff_wgp hA₀ hν).comp hψ
  have hrho := (contDiff_wrho hA₀ hν).comp hψ
  have hphi := (contDiff_wPhi hA₀ hν).comp hψ
  have hW : ContDiff ℝ 2 (fun u : Euc[2] ↦ wW A₀ ν ((m : ℝ) * u 1)) :=
    ((Real.contDiff_cos.comp hphi).smul contDiff_const).add
      ((Real.contDiff_sin.comp hphi).smul contDiff_const)
  have hT : ContDiff ℝ 2 (fun u : Euc[2] ↦ wT A₀ ν ((m : ℝ) * u 1)) :=
    (((Real.contDiff_sin.comp hphi).neg).smul contDiff_const).add
      ((Real.contDiff_cos.comp hphi).smul contDiff_const)
  have hden : ContDiff ℝ 2 (fun u : Euc[2] ↦
      wM A₀ ν * (1 - wf A₀ ν (u 0) ^ 2 * wg A₀ ν ((m : ℝ) * u 1) ^ 2)) :=
    contDiff_const.mul (contDiff_const.sub ((hf.pow 2).mul (hg.pow 2)))
  have hden_ne : ∀ u : Euc[2],
      wM A₀ ν * (1 - wf A₀ ν (u 0) ^ 2 * wg A₀ ν ((m : ℝ) * u 1) ^ 2) ≠ 0 :=
    fun u ↦ mul_ne_zero (wM_pos (A₀ := A₀) hν).ne' (one_sub_fg_sq_pos hA₀ hν _ _).ne'
  have hc : ContDiff ℝ 2 (fun u : Euc[2] ↦ wCpsi A₀ ν (u 0) ((m : ℝ) * u 1)) :=
    ((((contDiff_const.mul (hg.pow 2)).add contDiff_const).neg).add
      ((hf.pow 2).mul (contDiff_const.sub (contDiff_const.mul (hg.pow 2))))).div hden hden_ne
  have hs : ContDiff ℝ 2 (fun u : Euc[2] ↦ wSpsi A₀ ν (u 0) ((m : ℝ) * u 1)) :=
    ((contDiff_const.mul hfp).mul hrho).div hden hden_ne
  have hU : ContDiff ℝ 2 (fun u : Euc[2] ↦ wU A₀ ν (u 0) ((m : ℝ) * u 1)) :=
    (hc.smul hT).add (hs.smul contDiff_const)
  have hN2 : ContDiff ℝ 2 (fun u : Euc[2] ↦ wN A₀ ν (u 0) ((m : ℝ) * u 1)) :=
    (((hgp.div hrho fun u ↦ (wrho_pos hA₀ hν _).ne').smul hW).add
      ((hg.div hrho fun u ↦ (wrho_pos hA₀ hν _).ne').smul hU)).neg
  exact hN2.of_le one_le_two

private lemma wZeta0_periodic {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν)
    (hIntX : ∫ τ in (0 : ℝ)..(2 * Real.pi),
      (2 * ((A₀ + Real.sqrt (A₀ ^ 2 + 4)) / 2) * Real.sin τ ^ 2 - A₀) /
        Real.sqrt (((A₀ + Real.sqrt (A₀ ^ 2 + 4)) / 2) * Real.sin τ ^ 2 +
          ((-A₀ + Real.sqrt (A₀ ^ 2 + 4)) / 2)) = 0)
    (θ : ℝ) :
    wZeta0 A₀ ν (θ + 2 * Real.pi) = wZeta0 A₀ ν θ := by
  let h : ℝ → ℝ := fun τ ↦ wlx A₀ ν τ * (2 * wf A₀ ν τ ^ 2 - wa A₀ ν)
  have hcont : Continuous h :=
    (contDiff_wlx hA₀ hν).continuous.mul
      ((continuous_const.mul ((contDiff_wf A₀ ν).continuous.pow 2)).sub continuous_const)
  have hper : Function.Periodic h (2 * Real.pi) := fun τ ↦ by
    dsimp [h, wlx, wrx, wf]; rw [Real.sin_add_two_pi]
  have hzero : ∫ τ in (0 : ℝ)..(2 * Real.pi), h τ = 0 := by
    have hsn_pos : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
    have hssn_pos : 0 < Real.sqrt (Real.sqrt ν) := Real.sqrt_pos.mpr hsn_pos
    have hM_scale : wM A₀ ν = Real.sqrt (A₀ ^ 2 + 4) * Real.sqrt ν := by
      unfold wM wa
      rw [mul_pow, Real.sq_sqrt hν.le, show A₀ ^ 2 * ν + 4 * ν = (A₀ ^ 2 + 4) * ν by ring,
        Real.sqrt_mul (by positivity)]
    have hf0_scale : wf0 A₀ ν ^ 2 = Real.sqrt ν * ((A₀ + Real.sqrt (A₀ ^ 2 + 4)) / 2) := by
      rw [wf0_sq hA₀ hν, hM_scale]; unfold wa; ring
    have hf1_scale : wf1 A₀ ν ^ 2 = Real.sqrt ν * ((-A₀ + Real.sqrt (A₀ ^ 2 + 4)) / 2) := by
      rw [wf1_sq hA₀ hν, hM_scale]; unfold wa; ring
    have hpt : ∀ τ : ℝ, h τ = Real.sqrt (Real.sqrt ν) *
        ((2 * ((A₀ + Real.sqrt (A₀ ^ 2 + 4)) / 2) * Real.sin τ ^ 2 - A₀) /
          Real.sqrt (((A₀ + Real.sqrt (A₀ ^ 2 + 4)) / 2) * Real.sin τ ^ 2 +
            ((-A₀ + Real.sqrt (A₀ ^ 2 + 4)) / 2))) := fun τ ↦ by
      dsimp [h, wlx, wrx, wf]
      rw [mul_pow, hf0_scale, hf1_scale]
      have hfactor : Real.sqrt ν * ((A₀ + Real.sqrt (A₀ ^ 2 + 4)) / 2) * Real.sin τ ^ 2 +
          Real.sqrt ν * ((-A₀ + Real.sqrt (A₀ ^ 2 + 4)) / 2) =
          Real.sqrt ν * (((A₀ + Real.sqrt (A₀ ^ 2 + 4)) / 2) * Real.sin τ ^ 2 +
            ((-A₀ + Real.sqrt (A₀ ^ 2 + 4)) / 2)) := by ring
      rw [hfactor, Real.sqrt_mul hsn_pos.le]
      have hnum : 2 * (Real.sqrt ν * ((A₀ + Real.sqrt (A₀ ^ 2 + 4)) / 2) * Real.sin τ ^ 2) -
          wa A₀ ν = Real.sqrt ν *
            (2 * ((A₀ + Real.sqrt (A₀ ^ 2 + 4)) / 2) * Real.sin τ ^ 2 - A₀) := by
        unfold wa; ring
      rw [hnum]
      have hsq : Real.sqrt (Real.sqrt ν) ^ 2 = Real.sqrt ν := Real.sq_sqrt hsn_pos.le
      have hden_ne : Real.sqrt (((A₀ + Real.sqrt (A₀ ^ 2 + 4)) / 2) * Real.sin τ ^ 2 +
          ((-A₀ + Real.sqrt (A₀ ^ 2 + 4)) / 2)) ≠ 0 := by
        have hM1 : A₀ < Real.sqrt (A₀ ^ 2 + 4) := by
          have hs : Real.sqrt (A₀ ^ 2 + 4) ^ 2 = A₀ ^ 2 + 4 := Real.sq_sqrt (by positivity)
          nlinarith [Real.sqrt_nonneg (A₀ ^ 2 + 4)]
        exact (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (Real.sin τ)])).ne'
      set D : ℝ := Real.sqrt (((A₀ + Real.sqrt (A₀ ^ 2 + 4)) / 2) * Real.sin τ ^ 2 +
          ((-A₀ + Real.sqrt (A₀ ^ 2 + 4)) / 2))
      have hD : D ≠ 0 := hden_ne
      field_simp [hssn_pos.ne', hD]
      rw [hsq]
    calc ∫ τ in (0 : ℝ)..(2 * Real.pi), h τ
        = ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.sqrt (Real.sqrt ν) *
            ((2 * ((A₀ + Real.sqrt (A₀ ^ 2 + 4)) / 2) * Real.sin τ ^ 2 - A₀) /
              Real.sqrt (((A₀ + Real.sqrt (A₀ ^ 2 + 4)) / 2) * Real.sin τ ^ 2 +
                ((-A₀ + Real.sqrt (A₀ ^ 2 + 4)) / 2))) :=
          intervalIntegral.integral_congr fun τ _ ↦ hpt τ
      _ = Real.sqrt (Real.sqrt ν) * 0 := by
          rw [intervalIntegral.integral_const_mul, hIntX]
      _ = 0 := mul_zero _
  unfold wZeta0
  rw [integral_periodic_shift hcont hper θ, hzero, add_zero]

private lemma wPhi_add_mul_two_pi {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) {k m : ℕ} (hm : 0 < m)
    (hIntPhi : (∫ τ in (0 : ℝ)..(2 * Real.pi),
      let a := A₀ * Real.sqrt ν
      let M := Real.sqrt (a ^ 2 + 4 * ν)
      let g0sq := 2 / ((1 + a) + Real.sqrt ((1 + a) ^ 2 + 4 * ν))
      let nuG1sq := ((1 + a) + Real.sqrt ((1 + a) ^ 2 + 4 * ν)) / 2
      let g2 := g0sq * Real.sin τ ^ 2
      M * g2 /
        ((1 - a * g2 - ν * g2 ^ 2) * Real.sqrt (ν * g2 + nuG1sq))) =
      2 * Real.pi * (k : ℝ) / (m : ℝ))
    (ψ : ℝ) :
    wPhi A₀ ν (ψ + (m : ℝ) * (2 * Real.pi)) = wPhi A₀ ν ψ + (k : ℝ) * (2 * Real.pi) := by
  let h : ℝ → ℝ := fun τ ↦ wly A₀ ν τ * wM A₀ ν * wg A₀ ν τ ^ 2 / wrho A₀ ν τ ^ 2
  have hcont : Continuous h :=
    (((contDiff_wly hA₀ hν).continuous.mul continuous_const).mul
      ((contDiff_wg A₀ ν).continuous.pow 2)).div
      ((contDiff_wrho hA₀ hν).continuous.pow 2) fun τ ↦ pow_ne_zero 2 (wrho_pos hA₀ hν τ).ne'
  have hper : Function.Periodic h (2 * Real.pi) := fun τ ↦ by
    dsimp [h, wly, wry, wg, wrho]; rw [Real.sin_add_two_pi]
  have hstep : ∫ τ in (0 : ℝ)..(2 * Real.pi), h τ = 2 * Real.pi * (k : ℝ) / (m : ℝ) := by
    have hpt : ∀ τ : ℝ, h τ =
        (let a := A₀ * Real.sqrt ν
         let M := Real.sqrt (a ^ 2 + 4 * ν)
         let g0sq := 2 / ((1 + a) + Real.sqrt ((1 + a) ^ 2 + 4 * ν))
         let nuG1sq := ((1 + a) + Real.sqrt ((1 + a) ^ 2 + 4 * ν)) / 2
         let g2 := g0sq * Real.sin τ ^ 2
         M * g2 / ((1 - a * g2 - ν * g2 ^ 2) * Real.sqrt (ν * g2 + nuG1sq))) := fun τ ↦ by
      dsimp only [h]
      have hg2 : wg A₀ ν τ ^ 2 = wg0Sq A₀ ν * Real.sin τ ^ 2 := by
        unfold wg; rw [mul_pow, wg0_sq hA₀ hν]
      have hg4 : wg A₀ ν τ ^ 4 = (wg0Sq A₀ ν * Real.sin τ ^ 2) ^ 2 := by
        rw [← hg2]; ring
      have hry_ne : wry A₀ ν τ ≠ 0 := (wry_pos hA₀ hν τ).ne'
      have hrho_ne : wrho A₀ ν τ ^ 2 ≠ 0 := pow_ne_zero 2 (wrho_pos hA₀ hν τ).ne'
      have heq1 : wly A₀ ν τ * wM A₀ ν * wg A₀ ν τ ^ 2 / wrho A₀ ν τ ^ 2 =
          wM A₀ ν * wg A₀ ν τ ^ 2 / (wrho A₀ ν τ ^ 2 * wry A₀ ν τ) := by
        unfold wly; field_simp [hry_ne, hrho_ne]
      rw [heq1, wrho_sq hA₀ hν τ]
      unfold wry
      rw [hg4, hg2]
      rfl
    rw [intervalIntegral.integral_congr fun τ _ ↦ hpt τ, hIntPhi]
  have hind : ∀ n : ℕ, wPhi A₀ ν (ψ + (n : ℝ) * (2 * Real.pi)) =
      wPhi A₀ ν ψ + (n : ℝ) * (2 * Real.pi * (k : ℝ) / (m : ℝ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      unfold wPhi at ih ⊢
      rw [integral_periodic_shift hcont hper (ψ + (n : ℝ) * (2 * Real.pi)), ih, hstep]
      ring
  rw [hind m]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp [hm_ne]

private lemma wX_wN_periodic {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) {k m : ℕ} (hm : 0 < m)
    (hIntX : ∫ τ in (0 : ℝ)..(2 * Real.pi),
      (2 * ((A₀ + Real.sqrt (A₀ ^ 2 + 4)) / 2) * Real.sin τ ^ 2 - A₀) /
        Real.sqrt (((A₀ + Real.sqrt (A₀ ^ 2 + 4)) / 2) * Real.sin τ ^ 2 +
          ((-A₀ + Real.sqrt (A₀ ^ 2 + 4)) / 2)) = 0)
    (hIntPhi : (∫ τ in (0 : ℝ)..(2 * Real.pi),
      let a := A₀ * Real.sqrt ν
      let M := Real.sqrt (a ^ 2 + 4 * ν)
      let g0sq := 2 / ((1 + a) + Real.sqrt ((1 + a) ^ 2 + 4 * ν))
      let nuG1sq := ((1 + a) + Real.sqrt ((1 + a) ^ 2 + 4 * ν)) / 2
      let g2 := g0sq * Real.sin τ ^ 2
      M * g2 /
        ((1 - a * g2 - ν * g2 ^ 2) * Real.sqrt (ν * g2 + nuG1sq))) =
      2 * Real.pi * (k : ℝ) / (m : ℝ))
    (θ σ : ℝ) :
    wX A₀ ν (θ + 2 * Real.pi) ((m : ℝ) * σ) = wX A₀ ν θ ((m : ℝ) * σ) ∧
    wX A₀ ν θ ((m : ℝ) * (σ + 2 * Real.pi)) = wX A₀ ν θ ((m : ℝ) * σ) ∧
    wN A₀ ν (θ + 2 * Real.pi) ((m : ℝ) * σ) = wN A₀ ν θ ((m : ℝ) * σ) ∧
    wN A₀ ν θ ((m : ℝ) * (σ + 2 * Real.pi)) = wN A₀ ν θ ((m : ℝ) * σ) := by
  have hf_per : wf A₀ ν (θ + 2 * Real.pi) = wf A₀ ν θ := by
    unfold wf; rw [Real.sin_add_two_pi]
  have hfp_per : wfp A₀ ν (θ + 2 * Real.pi) = wfp A₀ ν θ := by
    unfold wfp wrx; rw [Real.cos_add_two_pi, hf_per]
  have hz0_per : wZeta0 A₀ ν (θ + 2 * Real.pi) = wZeta0 A₀ ν θ :=
    wZeta0_periodic hA₀ hν hIntX θ
  have hmσ : (m : ℝ) * (σ + 2 * Real.pi) = (m : ℝ) * σ + (m : ℝ) * (2 * Real.pi) := by ring
  have hsin_m : Real.sin ((m : ℝ) * σ + (m : ℝ) * (2 * Real.pi)) = Real.sin ((m : ℝ) * σ) := by
    have h := Real.sin_add_int_mul_two_pi ((m : ℝ) * σ) (m : ℤ)
    simp only [Int.cast_natCast] at h
    exact h
  have hcos_m : Real.cos ((m : ℝ) * σ + (m : ℝ) * (2 * Real.pi)) = Real.cos ((m : ℝ) * σ) := by
    have h := Real.cos_add_int_mul_two_pi ((m : ℝ) * σ) (m : ℤ)
    simp only [Int.cast_natCast] at h
    exact h
  have hg_per : wg A₀ ν ((m : ℝ) * (σ + 2 * Real.pi)) = wg A₀ ν ((m : ℝ) * σ) := by
    unfold wg; rw [hmσ, hsin_m]
  have hgp_per : wgp A₀ ν ((m : ℝ) * (σ + 2 * Real.pi)) = wgp A₀ ν ((m : ℝ) * σ) := by
    unfold wgp wry; rw [hmσ, hcos_m, ← hmσ, hg_per]
  have hrho_per : wrho A₀ ν ((m : ℝ) * (σ + 2 * Real.pi)) = wrho A₀ ν ((m : ℝ) * σ) := by
    unfold wrho; rw [hg_per]
  have hphi_per : wPhi A₀ ν ((m : ℝ) * (σ + 2 * Real.pi)) =
      wPhi A₀ ν ((m : ℝ) * σ) + (k : ℝ) * (2 * Real.pi) := by
    rw [hmσ]; exact wPhi_add_mul_two_pi hA₀ hν hm hIntPhi ((m : ℝ) * σ)
  have hW_per : wW A₀ ν ((m : ℝ) * (σ + 2 * Real.pi)) = wW A₀ ν ((m : ℝ) * σ) := by
    unfold wW; rw [hphi_per]
    have hc := Real.cos_add_int_mul_two_pi (wPhi A₀ ν ((m : ℝ) * σ)) (k : ℤ)
    have hs := Real.sin_add_int_mul_two_pi (wPhi A₀ ν ((m : ℝ) * σ)) (k : ℤ)
    simp only [Int.cast_natCast] at hc hs
    rw [hc, hs]
  have hT_per : wT A₀ ν ((m : ℝ) * (σ + 2 * Real.pi)) = wT A₀ ν ((m : ℝ) * σ) := by
    unfold wT; rw [hphi_per]
    have hc := Real.cos_add_int_mul_two_pi (wPhi A₀ ν ((m : ℝ) * σ)) (k : ℤ)
    have hs := Real.sin_add_int_mul_two_pi (wPhi A₀ ν ((m : ℝ) * σ)) (k : ℤ)
    simp only [Int.cast_natCast] at hc hs
    rw [hc, hs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold wX wXi wZeta; rw [hf_per, hfp_per, hz0_per]
  · unfold wX wXi wEta wZeta; rw [hg_per, hgp_per, hrho_per, hW_per, hT_per]
  · unfold wN wU wCpsi wSpsi; rw [hf_per, hfp_per]
  · unfold wN wU wCpsi wSpsi; rw [hg_per, hgp_per, hrho_per, hW_per, hT_per]

end WenteSurface

/-- Existence of a doubly-periodic `C^2` angle-coordinate parametrization
`(Xr, Nr) : ℝ × ℝ → ℝ³ × ℝ³` of Wente's constant-mean-curvature torus via Abresch's planar
curvature-line family, equipped with an orthonormal moving frame `(E1r, E2r, Nr)`, positive tangent
speeds `(a1, a2)`, principal curvatures `(K1r, K2r)` summing to `1`, exact Weingarten derivatives,
`(2π, 2π)` periodicity, and non-spherical image in `ℝ³`. -/
theorem exists_wente_planar_parametrization :
    ∃ (Xr Nr E1r E2r : ℝ → ℝ → Euc[3]) (a1 a2 K1r K2r : ℝ → ℝ → ℝ),
      ContDiff ℝ 2 (fun u : Euc[2] ↦ Xr (u 0) (u 1)) ∧
      ContDiff ℝ 1 (fun u : Euc[2] ↦ Nr (u 0) (u 1)) ∧
      (∀ θ σ, 0 < a1 θ σ ∧ 0 < a2 θ σ) ∧
      (∀ θ σ, ‖Nr θ σ‖ = 1 ∧ inner ℝ (Nr θ σ) (E1r θ σ) = 0 ∧
        inner ℝ (Nr θ σ) (E2r θ σ) = 0 ∧ inner ℝ (E1r θ σ) (E2r θ σ) = 0 ∧
        ‖E1r θ σ‖ = 1 ∧ ‖E2r θ σ‖ = 1) ∧
      (∀ θ σ, HasDerivAt (fun t ↦ Xr t σ) (a1 θ σ • E1r θ σ) θ ∧
        HasDerivAt (fun s ↦ Xr θ s) (a2 θ σ • E2r θ σ) σ ∧
        HasDerivAt (fun t ↦ Nr t σ) ((K1r θ σ * a1 θ σ) • E1r θ σ) θ ∧
        HasDerivAt (fun s ↦ Nr θ s) ((K2r θ σ * a2 θ σ) • E2r θ σ) σ) ∧
      (∀ θ σ, K1r θ σ + K2r θ σ = 1) ∧
      (∀ θ σ, Xr (θ + 2 * Real.pi) σ = Xr θ σ ∧ Xr θ (σ + 2 * Real.pi) = Xr θ σ ∧
        Nr (θ + 2 * Real.pi) σ = Nr θ σ ∧ Nr θ (σ + 2 * Real.pi) = Nr θ σ ∧
        K1r (θ + 2 * Real.pi) σ = K1r θ σ ∧ K1r θ (σ + 2 * Real.pi) = K1r θ σ ∧
        K2r (θ + 2 * Real.pi) σ = K2r θ σ ∧ K2r θ (σ + 2 * Real.pi) = K2r θ σ) ∧
      ¬ IsSphere (Set.range (fun p : ℝ × ℝ ↦ Xr p.1 p.2)) := by
  obtain ⟨A₀, ν, k, m, hA₀, hν, _, hm, hIntX, hIntPhi⟩ := exists_wente_closing_params
  let Xr : ℝ → ℝ → Euc[3] := fun θ σ ↦ wX A₀ ν θ ((m : ℝ) * σ)
  let Nr : ℝ → ℝ → Euc[3] := fun θ σ ↦ wN A₀ ν θ ((m : ℝ) * σ)
  let E1r : ℝ → ℝ → Euc[3] := fun θ σ ↦ wE1 A₀ ν θ ((m : ℝ) * σ)
  let E2r : ℝ → ℝ → Euc[3] := fun θ σ ↦ wE2 A₀ ν θ ((m : ℝ) * σ)
  let a1 : ℝ → ℝ → ℝ := fun θ σ ↦ wlx A₀ ν θ * wEw A₀ ν θ ((m : ℝ) * σ)
  let a2 : ℝ → ℝ → ℝ := fun θ σ ↦ (m : ℝ) * (wly A₀ ν ((m : ℝ) * σ) * wEw A₀ ν θ ((m : ℝ) * σ))
  let K1r : ℝ → ℝ → ℝ := fun θ σ ↦ wK1 A₀ ν θ ((m : ℝ) * σ)
  let K2r : ℝ → ℝ → ℝ := fun θ σ ↦ wK2 A₀ ν θ ((m : ℝ) * σ)
  refine ⟨Xr, Nr, E1r, E2r, a1, a2, K1r, K2r,
    contDiff_wX_rescaled hA₀ hν m,
    contDiff_wN_rescaled hA₀ hν m,
    fun θ σ ↦ ⟨mul_pos (wlx_pos hA₀ hν θ) (wEw_pos hA₀ hν _ _),
      mul_pos (Nat.cast_pos.mpr hm) (mul_pos (wly_pos hA₀ hν _) (wEw_pos hA₀ hν _ _))⟩,
    fun θ σ ↦ wFrame_orthonormal hA₀ hν θ ((m : ℝ) * σ),
    fun θ σ ↦ ?_,
    fun θ σ ↦ wK1_add_wK2 hA₀ hν θ ((m : ℝ) * σ),
    fun θ σ ↦ ?_,
    ?_⟩
  · have hlin : HasDerivAt (fun s : ℝ ↦ (m : ℝ) * s) (m : ℝ) σ := by
      simpa using (hasDerivAt_id σ).const_mul (m : ℝ)
    refine ⟨hasDerivAt_wX_theta hA₀ hν θ ((m : ℝ) * σ), ?_,
      hasDerivAt_wN_theta hA₀ hν θ ((m : ℝ) * σ), ?_⟩
    · exact ((hasDerivAt_wX_psi hA₀ hν θ ((m : ℝ) * σ)).scomp σ hlin).congr_deriv
        (by dsimp [a2]; rw [smul_smul])
    · exact ((hasDerivAt_wN_psi hA₀ hν θ ((m : ℝ) * σ)).scomp σ hlin).congr_deriv
        (by dsimp [a2, K2r]; rw [smul_smul]; congr 1; ring)
  · have hp := wX_wN_periodic hA₀ hν hm hIntX hIntPhi θ σ
    have hf1 : wf A₀ ν (θ + 2 * Real.pi) = wf A₀ ν θ := by
      unfold wf; rw [Real.sin_add_two_pi]
    have hg1 : wg A₀ ν ((m : ℝ) * (σ + 2 * Real.pi)) = wg A₀ ν ((m : ℝ) * σ) := by
      unfold wg
      rw [show (m : ℝ) * (σ + 2 * Real.pi) = (m : ℝ) * σ + (m : ℝ) * (2 * Real.pi) by ring]
      simp
    refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, ?_, ?_, ?_, ?_⟩ <;>
      simp only [K1r, K2r, wK1, wK2, hf1, hg1]
  · rintro ⟨c, r, _, hrange⟩
    have hnorm_eq : ∀ θ σ : ℝ, ‖Xr θ σ - c‖ ^ 2 = r ^ 2 := fun θ σ ↦ by
      have hmem : Xr θ σ ∈ sphere c r := by rw [← hrange]; exact ⟨(θ, σ), rfl⟩
      rw [mem_sphere_iff_norm.mp hmem]
    have hg0 : wg A₀ ν 0 = 0 := by simp [wg]
    have hrho0 : wrho A₀ ν 0 = 1 := by simp [wrho, hg0]
    have hgp0 : wgp A₀ ν 0 = 1 := by
      have hsq : wgp A₀ ν 0 ^ 2 = 1 := by rw [wgp_sq hA₀ hν 0, hg0]; ring
      have hpos : 0 < wgp A₀ ν 0 := by
        unfold wgp; rw [Real.cos_zero, mul_one]
        exact mul_pos (wg0_pos hA₀ hν) (wry_pos hA₀ hν 0)
      nlinarith
    have hphi0 : wPhi A₀ ν 0 = 0 := by simp [wPhi]
    have heta0 : wEta A₀ ν 0 = -1 := by simp [wEta, hgp0, hrho0]
    have hW0 : wW A₀ ν 0 = e[(0 : Fin 3)] := by ext i; fin_cases i <;> simp [wW, hphi0]
    have hT0 : wT A₀ ν 0 = e[(1 : Fin 3)] := by ext i; fin_cases i <;> simp [wT, hphi0]
    have hX0_eval : ∀ θ : ℝ,
        Xr θ 0 0 = -1 ∧ Xr θ 0 1 = -2 * wf A₀ ν θ / wM A₀ ν := fun θ ↦ by
      have hxi0 : wXi A₀ ν θ 0 = -2 * wf A₀ ν θ / wM A₀ ν := by
        simp [wXi, hg0, hrho0]
      constructor <;> simp [Xr, wX, hW0, hT0, heta0, hxi0]
    have hX00 : Xr 0 0 0 = -1 ∧ Xr 0 0 1 = 0 ∧ Xr 0 0 2 = 0 := by
      have h0 := hX0_eval 0
      have hf00 : wf A₀ ν 0 = 0 := by simp [wf]
      have hz00 : wZeta0 A₀ ν 0 = 0 := by simp [wZeta0]
      refine ⟨h0.1, by rw [h0.2, hf00]; simp, ?_⟩
      simp [Xr, wX, wZeta, hW0, hT0, hg0, hz00]
    have horth1 : inner ℝ (wE1 A₀ ν 0 0) (Xr 0 0 - c) = 0 := by
      have hconst : (fun θ : ℝ ↦ inner ℝ (Xr θ 0 - c) (Xr θ 0 - c)) = fun _ ↦ r ^ 2 :=
        funext fun θ ↦ by rw [real_inner_self_eq_norm_sq, hnorm_eq θ 0]
      have hdX : HasDerivAt (fun θ ↦ Xr θ 0 - c)
          ((wlx A₀ ν 0 * wEw A₀ ν 0 0) • wE1 A₀ ν 0 0) 0 := by
        simpa [Xr] using (hasDerivAt_wX_theta hA₀ hν 0 0).sub_const c
      have hd_norm := hdX.inner ℝ hdX
      rw [hconst] at hd_norm
      have h0 := hd_norm.unique (hasDerivAt_const (0 : ℝ) (r ^ 2))
      rw [real_inner_smul_right, real_inner_smul_left,
        real_inner_comm (wE1 A₀ ν 0 0) (Xr 0 0 - c)] at h0
      have hpos : 0 < 2 * (wlx A₀ ν 0 * wEw A₀ ν 0 0) :=
        mul_pos two_pos (mul_pos (wlx_pos hA₀ hν 0) (wEw_pos hA₀ hν 0 0))
      nlinarith
    have horth2 : inner ℝ (wE2 A₀ ν 0 0) (Xr 0 0 - c) = 0 := by
      have hconst : (fun σ : ℝ ↦ inner ℝ (Xr 0 σ - c) (Xr 0 σ - c)) = fun _ ↦ r ^ 2 :=
        funext fun σ ↦ by rw [real_inner_self_eq_norm_sq, hnorm_eq 0 σ]
      have hlin : HasDerivAt (fun s : ℝ ↦ (m : ℝ) * s) (m : ℝ) (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (m : ℝ)
      have hdX : HasDerivAt (fun σ ↦ Xr 0 σ - c)
          (((m : ℝ) * (wly A₀ ν 0 * wEw A₀ ν 0 0)) • wE2 A₀ ν 0 0) (0 : ℝ) := by
        have hpsi : HasDerivAt (fun t ↦ wX A₀ ν 0 t)
            ((wly A₀ ν 0 * wEw A₀ ν 0 0) • wE2 A₀ ν 0 0) ((m : ℝ) * (0 : ℝ)) := by
          simpa using hasDerivAt_wX_psi hA₀ hν 0 0
        have hcomp : HasDerivAt (fun s : ℝ ↦ Xr 0 s)
            ((m : ℝ) • ((wly A₀ ν 0 * wEw A₀ ν 0 0) • wE2 A₀ ν 0 0)) (0 : ℝ) :=
          hpsi.scomp (0 : ℝ) hlin
        exact (hcomp.sub_const c).congr_deriv (by rw [smul_smul])
      have hd_norm := hdX.inner ℝ hdX
      rw [hconst] at hd_norm
      have h0 := hd_norm.unique (hasDerivAt_const (0 : ℝ) (r ^ 2))
      rw [real_inner_smul_right, real_inner_smul_left,
        real_inner_comm (wE2 A₀ ν 0 0) (Xr 0 0 - c)] at h0
      have hpos : 0 < 2 * ((m : ℝ) * (wly A₀ ν 0 * wEw A₀ ν 0 0)) :=
        mul_pos two_pos (mul_pos (Nat.cast_pos.mpr hm)
          (mul_pos (wly_pos hA₀ hν 0) (wEw_pos hA₀ hν 0 0)))
      nlinarith
    have hc12 : c 1 = 0 ∧ c 2 = 0 := by
      have horth1' : wSpsi A₀ ν 0 0 * c 1 - wCpsi A₀ ν 0 0 * c 2 = 0 := by
        calc wSpsi A₀ ν 0 0 * c 1 - wCpsi A₀ ν 0 0 * c 2
            = inner ℝ (wE1 A₀ ν 0 0) (Xr 0 0 - c) := by
              rw [inner_euc3_p]; simp [wE1, hT0, hX00.2.1, hX00.2.2]; ring
          _ = 0 := horth1
      have horth2' : wCpsi A₀ ν 0 0 * c 1 + wSpsi A₀ ν 0 0 * c 2 = 0 := by
        calc wCpsi A₀ ν 0 0 * c 1 + wSpsi A₀ ν 0 0 * c 2
            = inner ℝ (wE2 A₀ ν 0 0) (Xr 0 0 - c) := by
              rw [inner_euc3_p]
              simp [wE2, wU, hT0, hW0, hg0, hgp0, hrho0, hX00.2.1, hX00.2.2]
          _ = 0 := horth2
      have hcs : wCpsi A₀ ν 0 0 ^ 2 + wSpsi A₀ ν 0 0 ^ 2 = 1 :=
        wCpsi_sq_add_wSpsi_sq hA₀ hν 0 0
      have hsum : (wCpsi A₀ ν 0 0 ^ 2 + wSpsi A₀ ν 0 0 ^ 2) * (c 1 ^ 2 + c 2 ^ 2) = 0 := by
        linear_combination
          (wSpsi A₀ ν 0 0 * c 1 - wCpsi A₀ ν 0 0 * c 2) * horth1' +
          (wCpsi A₀ ν 0 0 * c 1 + wSpsi A₀ ν 0 0 * c 2) * horth2'
      rw [hcs, one_mul] at hsum
      exact ⟨by nlinarith, by nlinarith⟩
    have hpi2 := hX0_eval (Real.pi / 2)
    have hsq0 : ‖Xr 0 0 - c‖ ^ 2 = (-1 - c 0) ^ 2 := by
      rw [norm_sq_euc3_p]; simp [hX00.1, hX00.2.1, hX00.2.2, hc12.1, hc12.2]
    have hsq1 : ‖Xr (Real.pi / 2) 0 - c‖ ^ 2 =
        (-1 - c 0) ^ 2 + (-2 * wf0 A₀ ν / wM A₀ ν) ^ 2 + (Xr (Real.pi / 2) 0 2) ^ 2 := by
      rw [norm_sq_euc3_p]
      have hwf : wf A₀ ν (Real.pi / 2) = wf0 A₀ ν := by simp [wf, Real.sin_pi_div_two]
      simp [hpi2.1, hpi2.2, hwf, hc12.1, hc12.2]
    have heq : ‖Xr (Real.pi / 2) 0 - c‖ ^ 2 = ‖Xr 0 0 - c‖ ^ 2 := by
      rw [hnorm_eq, hnorm_eq]
    rw [hsq1, hsq0] at heq
    have hpos : 0 < (-2 * wf0 A₀ ν / wM A₀ ν) ^ 2 :=
      sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) (wf0_pos hA₀ hν).ne')
        (wM_pos (A₀ := A₀) hν).ne')
    nlinarith [sq_nonneg (Xr (Real.pi / 2) 0 2)]

end PaperLib.MinimalSurface
