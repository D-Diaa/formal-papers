module

public import PaperLib.Analysis.StokesOseenExterior.Basic
public import PaperLib.Analysis.StokesOseenExterior.OseenKernel.Scalar

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Planar Oseenlet Potential Gradient, Velocity Tensor, and Homogeneous Oseen PDE

This module defines the two-dimensional auxiliary Oseen potential gradient `W^{\mathrm{Os}}_{ν, U}`
and the two-dimensional Oseenlet velocity tensor `U^{\mathrm{Os}}_{2, ν, U}(F)` on `ℝ²`, and proves
their `C^∞` regularity away from the origin, pointwise incompressibility, and satisfaction of the
homogeneous two-dimensional Oseen momentum equation paired with the planar dipole pressure.

## Main declarations

* `TauCeti.PDE.oseenAuxGrad2`: two-dimensional auxiliary Oseen potential gradient
  `W^{\mathrm{Os}}_{ν, U}(x)` on `ℝ²` (`TauCeti.PDE.oseenAuxGrad2_def`,
  `TauCeti.PDE.oseenAuxGrad2_zero_right`).
* `TauCeti.PDE.oseenletVel2`: two-dimensional Oseenlet velocity tensor
  `U^{\mathrm{Os}}_{2, ν, U}(F)(x)` on `ℝ²` (`TauCeti.PDE.oseenletVel2_def`,
  `TauCeti.PDE.oseenletVel2_zero_right`).
* `TauCeti.PDE.contDiffOn_oseenAuxGrad2`, `TauCeti.PDE.contDiffOn_oseenletVel2`: `C^∞` smoothness
  of `oseenAuxGrad2 ν U` and `oseenletVel2 ν U F` on `ℝ² \ {0}`.
* `TauCeti.PDE.pointwiseDiv_oseenletVel2`: pointwise incompressibility
  `pointwiseDiv (oseenletVel2 ν U F) x = 0` on `ℝ² \ {0}`.
* `TauCeti.PDE.oseenletVel2_momentum`: homogeneous two-dimensional Oseen momentum equation for
  `oseenletVel2 ν U F` paired with the planar dipole pressure away from the origin.
-/

public section

noncomputable section

open Filter Set InnerProductSpace Laplacian
open scoped Topology Real ContDiff Gradient

/-! ### Planar Oseenlet potential gradient, velocity tensor, and homogeneous Oseen PDE -/

namespace TauCeti.PDE

/-- Two-dimensional auxiliary Oseen potential gradient `W^{\mathrm{Os}}_{ν, U}(x)` on `ℝ²`
(returning `0` at `x = 0`). -/
def oseenAuxGrad2 (ν : ℝ) (U x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if x = 0 then 0 else
    let k := (2 * ν)⁻¹ • U
    let κ := ‖U‖ / (2 * ν)
    (-(2 * Real.pi)⁻¹) •
      (((1 - κ * ‖x‖ * Real.exp ⟪k, x⟫_ℝ * Real.besselK 1 (κ * ‖x‖)) / ‖x‖ ^ 2) • x +
        (Real.exp ⟪k, x⟫_ℝ * Real.besselK 0 (κ * ‖x‖)) • k)

/-- Definitional unfolding of the planar auxiliary Oseen potential gradient `oseenAuxGrad2`. -/
theorem oseenAuxGrad2_def (ν : ℝ) (U x : EuclideanSpace ℝ (Fin 2)) :
    oseenAuxGrad2 ν U x =
      if x = 0 then 0 else
        let k := (2 * ν)⁻¹ • U
        let κ := ‖U‖ / (2 * ν)
        (-(2 * Real.pi)⁻¹) •
          (((1 - κ * ‖x‖ * Real.exp ⟪k, x⟫_ℝ * Real.besselK 1 (κ * ‖x‖)) / ‖x‖ ^ 2) • x +
            (Real.exp ⟪k, x⟫_ℝ * Real.besselK 0 (κ * ‖x‖)) • k) := by rfl

/-- The planar auxiliary Oseen potential gradient evaluates to `0` at the origin. -/
@[simp, grind =]
theorem oseenAuxGrad2_zero_right (ν : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    oseenAuxGrad2 ν U 0 = 0 := by
  simp [oseenAuxGrad2_def]

/-- Two-dimensional Oseenlet velocity tensor `U^{\mathrm{Os}}_{2, ν, U}(F)(x)` on `ℝ²`
(returning `0` at `x = 0`). -/
def oseenletVel2 (ν : ℝ) (U F x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if x = 0 then 0 else
    let e := ‖U‖⁻¹ • U
    let W := oseenAuxGrad2 ν U x
    ‖U‖⁻¹ • (⟪W, F⟫_ℝ • e + ⟪e, F⟫_ℝ • W - ⟪W, e⟫_ℝ • F) +
      (oseenScalarKernel2 ν U x * ⟪e, F⟫_ℝ) • e

/-- Definitional unfolding of the two-dimensional Oseenlet velocity tensor `oseenletVel2`. -/
theorem oseenletVel2_def (ν : ℝ) (U F x : EuclideanSpace ℝ (Fin 2)) :
    oseenletVel2 ν U F x =
      if x = 0 then 0 else
        let e := ‖U‖⁻¹ • U
        let W := oseenAuxGrad2 ν U x
        ‖U‖⁻¹ • (⟪W, F⟫_ℝ • e + ⟪e, F⟫_ℝ • W - ⟪W, e⟫_ℝ • F) +
          (oseenScalarKernel2 ν U x * ⟪e, F⟫_ℝ) • e := by rfl

/-- The two-dimensional Oseenlet velocity tensor evaluates to `0` at the origin. -/
@[simp, grind =]
theorem oseenletVel2_zero_right (ν : ℝ) (U F : EuclideanSpace ℝ (Fin 2)) :
    oseenletVel2 ν U F 0 = 0 := by
  simp [oseenletVel2_def]

section PlanarPotentialHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma oseen_gradient_comm {S : E → ℝ} {x : E}
    (hS : ContDiffAt ℝ 3 S x) (ν : ℝ) (U : E) :
    -(ν • Δ (∇ S) x) + fderiv ℝ (∇ S) x U =
      ∇ (fun y ↦ -(ν * Δ S y) + fderiv ℝ S y U) x := by
  have hΔS_diff : DifferentiableAt ℝ (Δ S) x := by
    rw [show Δ S = TauCeti.traceL (E := E) (F := ℝ) ∘ fderiv ℝ (fderiv ℝ S) from
      funext (TauCeti.laplacian_eq_traceL S)]
    have h2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ S)) x :=
      (hS.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
    exact (TauCeti.traceL (E := E) (F := ℝ)).differentiableAt.comp x
      (h2.differentiableAt one_ne_zero)
  have hfd_S : HasFDerivAt (fun y ↦ fderiv ℝ S y U)
      ((ContinuousLinearMap.apply ℝ ℝ U).comp (fderiv ℝ (fderiv ℝ S) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ U).hasFDerivAt.comp x
      ((hS.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hsym := TauCeti.isSymmetric_of_hasFDerivAt_gradient
    ((hS.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num))
    ((hS.gradient_right (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  rw [laplacian_gradient_of_contDiffAt hS]
  refine ext_inner_right ℝ fun w ↦ ?_
  have htot : HasFDerivAt (fun y ↦ -(ν * Δ S y) + fderiv ℝ S y U)
      (-(ν • fderiv ℝ (Δ S) x) +
        (ContinuousLinearMap.apply ℝ ℝ U).comp (fderiv ℝ (fderiv ℝ S) x)) x :=
    ((hΔS_diff.hasFDerivAt.const_mul ν).neg).add hfd_S
  rw [inner_gradient_left, htot.fderiv]
  simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul, inner_add_left, inner_neg_left,
    real_inner_smul_left, inner_gradient_left]
  have hUw : ⟪fderiv ℝ (∇ S) x U, w⟫_ℝ = ⟪U, fderiv ℝ (∇ S) x w⟫_ℝ := hsym U w
  rw [hUw, real_inner_comm _ U, inner_fderiv_gradient_eq]

end PlanarPotentialHelpers

section TwoDimOseenlet

private def oseenAuxPot2 (ν : ℝ) (U x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(2 * Real.pi)⁻¹ * Real.log ‖x‖ - ν * oseenScalarKernel2 ν U x

private lemma contDiffAt_oseenAuxPot2 {ν : ℝ} (hν : 0 < ν)
    {U x : EuclideanSpace ℝ (Fin 2)} (hU : U ≠ 0) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (oseenAuxPot2 ν U) x := by
  have hlog : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖y‖) x :=
    (Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hx)).comp x (contDiffAt_norm ℝ hx)
  have hG : ContDiffAt ℝ ∞ (oseenScalarKernel2 ν U) x :=
    (contDiffOn_oseenScalarKernel2 hν hU).contDiffAt (isOpen_compl_singleton.mem_nhds hx)
  exact (contDiffAt_const.mul hlog).sub (contDiffAt_const.mul hG)

private lemma laplacian_oseenAuxPot2 {ν : ℝ} (hν : 0 < ν)
    {U y : EuclideanSpace ℝ (Fin 2)} (hU : U ≠ 0) (hy : y ≠ 0) :
    Δ (oseenAuxPot2 ν U) y = -(ν * Δ (oseenScalarKernel2 ν U) y) := by
  let G := oseenScalarKernel2 ν U
  have hlog2 : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖z‖) y :=
    (Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hy)).comp y (contDiffAt_norm ℝ hy)
  have hG_cd : ContDiffAt ℝ 2 G y :=
    ((contDiffOn_oseenScalarKernel2 hν hU).contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le
      (by simp)
  have hΔ_log : Δ (fun z : EuclideanSpace ℝ (Fin 2) ↦ -(2 * Real.pi)⁻¹ • Real.log ‖z‖) y = 0 := by
    change Δ ((-(2 * Real.pi)⁻¹) • fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖z‖) y = 0
    rw [laplacian_smul _ hlog2]
    simpa using TauCeti.laplacian_log_norm_of_ne hy
  have hΔ_νG : Δ (fun z ↦ ν • G z) y = ν * Δ G y := by
    change Δ (ν • G) y = ν * Δ G y
    simpa [smul_eq_mul] using laplacian_smul ν hG_cd
  rw [show oseenAuxPot2 ν U =
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ -(2 * Real.pi)⁻¹ • Real.log ‖z‖) - fun z ↦ ν • G z
      from rfl,
    (hlog2.const_smul _).laplacian_sub (hG_cd.const_smul ν), hΔ_log, hΔ_νG, zero_sub]

private lemma hasGradientAt_oseenAuxPot2 {ν : ℝ} (hν : 0 < ν)
    {U x : EuclideanSpace ℝ (Fin 2)} (hU : U ≠ 0) (hx : x ≠ 0) :
    HasGradientAt (oseenAuxPot2 ν U) (oseenAuxGrad2 ν U x) x := by
  set k : EuclideanSpace ℝ (Fin 2) := (2 * ν)⁻¹ • U
  set κ : ℝ := ‖U‖ / (2 * ν)
  have hκ_pos : 0 < κ := div_pos (norm_pos_iff.mpr hU) (by positivity)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hkr_pos : 0 < κ * ‖x‖ := mul_pos hκ_pos hx_pos
  have hev_S : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      -(2 * Real.pi)⁻¹ * (Real.log ‖y‖ +
        Real.exp (⟪U, y⟫_ℝ / (2 * ν)) * Real.besselK 0 (‖U‖ * ‖y‖ / (2 * ν)))) =ᶠ[𝓝 x]
      oseenAuxPot2 ν U := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    simp only [oseenAuxPot2, oseenScalarKernel2_of_ne_zero _ _ hy]
    field_simp [hν.ne', Real.pi_ne_zero]; ring
  have hlog := TauCeti.hasFDerivAt_log_norm_of_ne hx
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪U, y⟫_ℝ / (2 * ν))
      ((2 * ν)⁻¹ • innerSL ℝ U) x := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪U, y⟫_ℝ / (2 * ν)) =
        fun y ↦ (2 * ν)⁻¹ * ⟪U, y⟫_ℝ := by ext y; rw [div_eq_inv_mul]
    rw [hfun]; exact ((innerSL ℝ U).hasFDerivAt (x := x)).const_mul (2 * ν)⁻¹
  have hexp := (Real.hasDerivAt_exp _).comp_hasFDerivAt x hlin
  have hnorm := (TauCeti.hasFDerivAt_norm_of_ne hx).const_mul κ
  have hdK0 : HasDerivAt (Real.besselK 0) (-Real.besselK 1 (κ * ‖x‖)) (κ * ‖x‖) := by
    have h := Real.hasDerivAt_besselK 0 hkr_pos
    have hsym := Real.besselK_neg_left 1 (κ * ‖x‖)
    rw [zero_sub, zero_add] at h
    exact h.congr_deriv (by linarith)
  have hbessel : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.besselK 0 (‖U‖ * ‖y‖ / (2 * ν)))
      ((-Real.besselK 1 (κ * ‖x‖)) • (κ • (‖x‖⁻¹ • innerSL ℝ x))) x := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.besselK 0 (‖U‖ * ‖y‖ / (2 * ν))) =
        (Real.besselK 0) ∘ (fun y ↦ κ * ‖y‖) := by
      ext y; dsimp [κ]; rw [mul_div_right_comm]
    rw [hfun]; exact hdK0.comp_hasFDerivAt x hnorm
  have hprod := ((hlog.add (hexp.mul hbessel)).const_mul (-(2 * Real.pi)⁻¹)).congr_of_eventuallyEq
    hev_S.symm
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hprod.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [oseenAuxGrad2_def, ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
  change -(2 * Real.pi)⁻¹ *
      ((‖x‖ ^ 2)⁻¹ * ⟪x, v⟫_ℝ +
        (Real.exp (⟪U, x⟫_ℝ / (2 * ν)) *
            (-Real.besselK 1 (κ * ‖x‖) * (κ * (‖x‖⁻¹ * ⟪x, v⟫_ℝ))) +
          Real.besselK 0 (‖U‖ * ‖x‖ / (2 * ν)) *
            (Real.exp (⟪U, x⟫_ℝ / (2 * ν)) * ((2 * ν)⁻¹ * ⟪U, v⟫_ℝ)))) =
    ⟪(-(2 * Real.pi)⁻¹) •
      (((1 - κ * ‖x‖ * Real.exp ⟪k, x⟫_ℝ * Real.besselK 1 (κ * ‖x‖)) / ‖x‖ ^ 2) • x +
        (Real.exp ⟪k, x⟫_ℝ * Real.besselK 0 (κ * ‖x‖)) • k), v⟫_ℝ
  dsimp only [k]
  simp only [real_inner_smul_left, inner_add_left,
    show (2 * ν)⁻¹ * ⟪U, x⟫_ℝ = ⟪U, x⟫_ℝ / (2 * ν) by ring,
    show ‖U‖ * ‖x‖ / (2 * ν) = κ * ‖x‖ by dsimp [κ]; rw [mul_div_right_comm]]
  field_simp [hx_pos.ne', hν.ne', Real.pi_ne_zero]; ring

/-- For `0 < ν` and `U ≠ 0`, `oseenAuxGrad2 ν U` is `C^∞`-smooth on `ℝ² \ {0}`. -/
theorem contDiffOn_oseenAuxGrad2 {ν : ℝ} (hν : 0 < ν)
    {U : EuclideanSpace ℝ (Fin 2)} (hU : U ≠ 0) :
    ContDiffOn ℝ ∞ (oseenAuxGrad2 ν U) ({0}ᶜ) := by
  intro x hx
  have hx0 : x ≠ 0 := hx
  have hS := contDiffAt_oseenAuxPot2 hν hU hx0
  have hgrad_cd : ContDiffAt ℝ ∞ (∇ (oseenAuxPot2 ν U)) x := hS.gradient_right (by simp)
  have hev : ∇ (oseenAuxPot2 ν U) =ᶠ[𝓝 x] oseenAuxGrad2 ν U := by
    filter_upwards [eventually_ne_nhds hx0] with y hy
    exact (hasGradientAt_oseenAuxPot2 hν hU hy).gradient
  exact (hgrad_cd.congr_of_eventuallyEq hev.symm).contDiffWithinAt

/-- For `0 < ν` and `U ≠ 0`, `oseenletVel2 ν U F` is `C^∞`-smooth on `ℝ² \ {0}`. -/
theorem contDiffOn_oseenletVel2 {ν : ℝ} (hν : 0 < ν)
    {U : EuclideanSpace ℝ (Fin 2)} (hU : U ≠ 0) (F : EuclideanSpace ℝ (Fin 2)) :
    ContDiffOn ℝ ∞ (oseenletVel2 ν U F) ({0}ᶜ) := by
  intro x hx
  have hx0 : x ≠ 0 := hx
  have hW : ContDiffAt ℝ ∞ (oseenAuxGrad2 ν U) x :=
    (contDiffOn_oseenAuxGrad2 hν hU).contDiffAt (isOpen_compl_singleton.mem_nhds hx0)
  have hG : ContDiffAt ℝ ∞ (oseenScalarKernel2 ν U) x :=
    (contDiffOn_oseenScalarKernel2 hν hU).contDiffAt (isOpen_compl_singleton.mem_nhds hx0)
  set e := ‖U‖⁻¹ • U
  have hWF : ContDiffAt ℝ ∞ (fun y ↦ ⟪oseenAuxGrad2 ν U y, F⟫_ℝ • e) x :=
    (hW.inner ℝ (contDiffAt_const (c := F))).smul (contDiffAt_const (c := e))
  have heW : ContDiffAt ℝ ∞ (fun y ↦ ⟪e, F⟫_ℝ • oseenAuxGrad2 ν U y) x :=
    (contDiffAt_const (c := ⟪e, F⟫_ℝ)).smul hW
  have hWe : ContDiffAt ℝ ∞ (fun y ↦ ⟪oseenAuxGrad2 ν U y, e⟫_ℝ • F) x :=
    (hW.inner ℝ (contDiffAt_const (c := e))).smul (contDiffAt_const (c := F))
  have hGe : ContDiffAt ℝ ∞ (fun y ↦ (oseenScalarKernel2 ν U y * ⟪e, F⟫_ℝ) • e) x :=
    (hG.mul (contDiffAt_const (c := ⟪e, F⟫_ℝ))).smul (contDiffAt_const (c := e))
  have hcomb : ContDiffAt ℝ ∞ (fun y ↦
      ‖U‖⁻¹ • (⟪oseenAuxGrad2 ν U y, F⟫_ℝ • e + ⟪e, F⟫_ℝ • oseenAuxGrad2 ν U y -
        ⟪oseenAuxGrad2 ν U y, e⟫_ℝ • F) +
        (oseenScalarKernel2 ν U y * ⟪e, F⟫_ℝ) • e) x :=
    ((contDiffAt_const (c := ‖U‖⁻¹)).smul ((hWF.add heW).sub hWe)).add hGe
  have hev : (fun y ↦
      ‖U‖⁻¹ • (⟪oseenAuxGrad2 ν U y, F⟫_ℝ • e + ⟪e, F⟫_ℝ • oseenAuxGrad2 ν U y -
        ⟪oseenAuxGrad2 ν U y, e⟫_ℝ • F) +
        (oseenScalarKernel2 ν U y * ⟪e, F⟫_ℝ) • e) =ᶠ[𝓝 x] oseenletVel2 ν U F := by
    filter_upwards [eventually_ne_nhds hx0] with y hy
    simp [oseenletVel2_def, hy, e]
  exact (hcomb.congr_of_eventuallyEq hev.symm).contDiffWithinAt

private lemma two_dim_lamb_vector_identity {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1)
    (x F : EuclideanSpace ℝ (Fin 2)) :
    (⟪x, F⟫_ℝ * ⟪e, x⟫_ℝ) • e + (⟪e, F⟫_ℝ * ⟪e, x⟫_ℝ) • x - (⟪e, x⟫_ℝ ^ 2) • F =
      ⟪x, F⟫_ℝ • x - (‖x‖ ^ 2) • (F - ⟪e, F⟫_ℝ • e) := by
  have he_sq : (e 0) ^ 2 + (e 1) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq e
    rw [he, one_pow, Fin.sum_univ_two] at h
    simpa using h.symm
  have hx_sq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    simpa [Fin.sum_univ_two] using EuclideanSpace.norm_sq_eq x
  ext i
  fin_cases i
  · change ((⟪x, F⟫_ℝ * ⟪e, x⟫_ℝ) • e + (⟪e, F⟫_ℝ * ⟪e, x⟫_ℝ) • x - (⟪e, x⟫_ℝ ^ 2) • F) 0 =
        (⟪x, F⟫_ℝ • x - (‖x‖ ^ 2) • (F - ⟪e, F⟫_ℝ • e)) 0
    simp only [hx_sq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial]
    linear_combination (-(x 1) ^ 2 * F 0 + x 0 * x 1 * F 1) * he_sq
  · change ((⟪x, F⟫_ℝ * ⟪e, x⟫_ℝ) • e + (⟪e, F⟫_ℝ * ⟪e, x⟫_ℝ) • x - (⟪e, x⟫_ℝ ^ 2) • F) 1 =
        (⟪x, F⟫_ℝ • x - (‖x‖ ^ 2) • (F - ⟪e, F⟫_ℝ • e)) 1
    simp only [hx_sq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial]
    linear_combination (-(x 0) ^ 2 * F 1 + x 0 * x 1 * F 0) * he_sq

/-- For `0 < ν`, `U ≠ 0`, and `x ≠ 0`, the two-dimensional Oseenlet velocity field is
divergence-free: `pointwiseDiv (oseenletVel2 ν U F) x = 0`. -/
theorem pointwiseDiv_oseenletVel2 {ν : ℝ} (hν : 0 < ν)
    {U : EuclideanSpace ℝ (Fin 2)} (hU : U ≠ 0) (F : EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    pointwiseDiv (oseenletVel2 ν U F) x = 0 := by
  let S := oseenAuxPot2 ν U
  let G := oseenScalarKernel2 ν U
  set e := ‖U‖⁻¹ • U
  have hS_cd : ContDiffAt ℝ 2 S x := (contDiffAt_oseenAuxPot2 hν hU hx).of_le (by simp)
  have hG_cd : ContDiffAt ℝ 2 G x :=
    ((contDiffOn_oseenScalarKernel2 hν hU).contDiffAt (isOpen_compl_singleton.mem_nhds hx)).of_le
      (by simp)
  have hgradS_cd : ContDiffAt ℝ 1 (∇ S) x := hS_cd.gradient_right (by norm_num)
  have hgradS_diff : DifferentiableAt ℝ (∇ S) x := hgradS_cd.differentiableAt one_ne_zero
  have hG_diff : DifferentiableAt ℝ G x := hG_cd.differentiableAt (by norm_num)
  have hev_u : oseenletVel2 ν U F =ᶠ[𝓝 x] fun y ↦
      ‖U‖⁻¹ • (⟪∇ S y, F⟫_ℝ • e + ⟪e, F⟫_ℝ • ∇ S y - ⟪∇ S y, e⟫_ℝ • F) +
        (G y * ⟪e, F⟫_ℝ) • e := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [oseenletVel2_def, ite_eq_right_iff.mpr fun h ↦ (hy h).elim,
      ← (hasGradientAt_oseenAuxPot2 hν hU hy).gradient]
  have hd_WF : HasFDerivAt (fun y ↦ ⟪∇ S y, F⟫_ℝ • e)
      (((innerSL ℝ F).comp (fderiv ℝ (∇ S) x)).smulRight e) x := by
    have hfun : (fun y ↦ ⟪∇ S y, F⟫_ℝ • e) = fun y ↦ ((innerSL ℝ F ∘ ∇ S) y) • e := by
      ext y; simp
    rw [hfun]
    exact ((innerSL ℝ F).hasFDerivAt.comp x hgradS_diff.hasFDerivAt).smul_const e
  have hd_We : HasFDerivAt (fun y ↦ ⟪∇ S y, e⟫_ℝ • F)
      (((innerSL ℝ e).comp (fderiv ℝ (∇ S) x)).smulRight F) x := by
    have hfun : (fun y ↦ ⟪∇ S y, e⟫_ℝ • F) = fun y ↦ ((innerSL ℝ e ∘ ∇ S) y) • F := by
      ext y; simp
    rw [hfun]
    exact ((innerSL ℝ e).hasFDerivAt.comp x hgradS_diff.hasFDerivAt).smul_const F
  have hd_eW : HasFDerivAt (fun y ↦ ⟪e, F⟫_ℝ • ∇ S y) (⟪e, F⟫_ℝ • fderiv ℝ (∇ S) x) x :=
    hgradS_diff.hasFDerivAt.const_smul ⟪e, F⟫_ℝ
  have hd_Ge : HasFDerivAt (fun y ↦ (G y * ⟪e, F⟫_ℝ) • e)
      (((fderiv ℝ G x).smulRight ⟪e, F⟫_ℝ).smulRight e) x := by
    refine ((hG_diff.hasFDerivAt.mul_const ⟪e, F⟫_ℝ).smul_const e).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [mul_comm]
  have hd_tot : HasFDerivAt (fun y ↦
      ‖U‖⁻¹ • (⟪∇ S y, F⟫_ℝ • e + ⟪e, F⟫_ℝ • ∇ S y - ⟪∇ S y, e⟫_ℝ • F) +
        (G y * ⟪e, F⟫_ℝ) • e)
      (‖U‖⁻¹ •
          (((innerSL ℝ F).comp (fderiv ℝ (∇ S) x)).smulRight e +
            ⟪e, F⟫_ℝ • fderiv ℝ (∇ S) x -
            ((innerSL ℝ e).comp (fderiv ℝ (∇ S) x)).smulRight F) +
        ((fderiv ℝ G x).smulRight ⟪e, F⟫_ℝ).smulRight e) x :=
    (((hd_WF.add hd_eW).sub hd_We).const_smul ‖U‖⁻¹).add hd_Ge
  rw [pointwiseDiv_apply, ← TauCeti.traceCLM_apply, hev_u.fderiv_eq, hd_tot.fderiv]
  simp only [map_add, map_sub, map_smul, TauCeti.traceCLM_apply, ContinuousLinearMap.coe_smulRight,
    LinearMap.trace_smulRight, LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
  have hsym_eF : ⟪F, fderiv ℝ (∇ S) x e⟫_ℝ - ⟪e, fderiv ℝ (∇ S) x F⟫_ℝ = 0 := by
    have hsym : ⟪fderiv ℝ (∇ S) x e, F⟫_ℝ = ⟪e, fderiv ℝ (∇ S) x F⟫_ℝ :=
      TauCeti.isSymmetric_of_hasFDerivAt_gradient
        ((hS_cd.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num))
        hgradS_diff.hasFDerivAt e F
    rw [real_inner_comm _ F, hsym, sub_self]
  have hΔS : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (fderiv ℝ (∇ S) x) =
      -(fderiv ℝ G x U) := by
    rw [← pointwiseDiv_apply, pointwiseDiv_gradient, laplacian_oseenAuxPot2 hν hU hx]
    linarith [oseenScalarKernel2_pde hν hU hx]
  have hGe : fderiv ℝ G x e = ‖U‖⁻¹ * fderiv ℝ G x U := by
    simp [e, map_smul, smul_eq_mul]
  rw [hΔS, hGe]
  linear_combination ‖U‖⁻¹ * hsym_eF

private def oseenCombCLM2 (U e F : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ‖U‖⁻¹ •
    (((innerSL ℝ F).comp (ContinuousLinearMap.fst ℝ _ _)).smulRight e +
      ⟪e, F⟫_ℝ • ContinuousLinearMap.fst ℝ _ _ -
      ((innerSL ℝ e).comp (ContinuousLinearMap.fst ℝ _ _)).smulRight F) +
    (⟪e, F⟫_ℝ • ContinuousLinearMap.snd ℝ _ _).smulRight e

/-- For `0 < ν`, `U ≠ 0`, and `x ≠ 0`, the two-dimensional Oseenlet velocity field together with
the planar dipole pressure `(2 * π)⁻¹ * (‖x‖ ^ (-2 : ℝ) * ⟪x, F⟫_ℝ)` solves the homogeneous
classical Oseen momentum equation. -/
theorem oseenletVel2_momentum {ν : ℝ} (hν : 0 < ν)
    {U : EuclideanSpace ℝ (Fin 2)} (hU : U ≠ 0) (F : EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    -(ν • Δ (oseenletVel2 ν U F) x) + fderiv ℝ (oseenletVel2 ν U F) x U +
      ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (2 * Real.pi)⁻¹ * (‖y‖ ^ (-2 : ℝ) * ⟪y, F⟫_ℝ)) x =
      0 := by
  let S := oseenAuxPot2 ν U
  let W := oseenAuxGrad2 ν U
  let G := oseenScalarKernel2 ν U
  set e := ‖U‖⁻¹ • U
  have hUnorm : ‖U‖ ≠ 0 := norm_ne_zero_iff.mpr hU
  have he_norm : ‖e‖ = 1 := by simp [e, norm_smul, hUnorm]
  let L := oseenCombCLM2 U e F
  have hu_ev : oseenletVel2 ν U F =ᶠ[𝓝 x] (L ∘ fun y ↦ (W y, G y)) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    simp only [Function.comp_apply, L, oseenCombCLM2, oseenletVel2_def, hy, ↓reduceIte,
      add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul, W, G, e]
    rw [real_inner_comm (oseenAuxGrad2 ν U y) F,
      real_inner_comm (oseenAuxGrad2 ν U y) (‖U‖⁻¹ • U),
      mul_comm (oseenScalarKernel2 ν U y)]
  have hW_cd : ContDiffAt ℝ 2 W x :=
    ((contDiffOn_oseenAuxGrad2 hν hU).contDiffAt (isOpen_compl_singleton.mem_nhds hx)).of_le
      (by simp)
  have hG_cd : ContDiffAt ℝ 2 G x :=
    ((contDiffOn_oseenScalarKernel2 hν hU).contDiffAt (isOpen_compl_singleton.mem_nhds hx)).of_le
      (by simp)
  have hWG_cd : ContDiffAt ℝ 2 (fun y ↦ (W y, G y)) x := hW_cd.prodMk hG_cd
  have hΔ_WG : Δ (fun y ↦ (W y, G y)) x = (Δ W x, Δ G x) := by
    have h1 := hWG_cd.laplacian_CLM_comp_left
      (l := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
    have h2 := hWG_cd.laplacian_CLM_comp_left
      (l := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
    exact Prod.ext (by simpa [Function.comp_def] using h1.symm)
      (by simpa [Function.comp_def] using h2.symm)
  have hΔ_u : Δ (oseenletVel2 ν U F) x = L (Δ W x, Δ G x) := by
    rw [(laplacian_congr_nhds hu_ev).eq_of_nhds, hWG_cd.laplacian_CLM_comp_left]
    simpa [Function.comp_def] using congrArg L hΔ_WG
  have hfd_u : fderiv ℝ (oseenletVel2 ν U F) x U = L (fderiv ℝ W x U, fderiv ℝ G x U) := by
    have hd := L.hasFDerivAt.comp x
      (((hW_cd.differentiableAt (by norm_num)).hasFDerivAt).prodMk
        ((hG_cd.differentiableAt (by norm_num)).hasFDerivAt))
    rw [hu_ev.fderiv_eq, hd.fderiv]
    rfl
  have hW_ev : W =ᶠ[𝓝 x] ∇ S := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact (hasGradientAt_oseenAuxPot2 hν hU hy).gradient.symm
  have hS3 : ContDiffAt ℝ 3 S x := (contDiffAt_oseenAuxPot2 hν hU hx).of_le (by simp)
  have hLS_ev : (fun y ↦ -(ν * Δ S y) + fderiv ℝ S y U) =ᶠ[𝓝 x]
      fun y : EuclideanSpace ℝ (Fin 2) ↦ -(2 * Real.pi)⁻¹ * (‖y‖ ^ (-2 : ℝ) * ⟪y, U⟫_ℝ) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    have hfd_S : fderiv ℝ S y U = -(2 * Real.pi)⁻¹ * ((‖y‖ ^ 2)⁻¹ * ⟪y, U⟫_ℝ) -
        ν * fderiv ℝ G y U := by
      have hd1 := (TauCeti.hasFDerivAt_log_norm_of_ne hy).const_mul (-(2 * Real.pi)⁻¹)
      have hd2 := ((((contDiffOn_oseenScalarKernel2 hν hU).contDiffAt
        (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt).const_mul ν
      have hsub : HasFDerivAt S
          (-(2 * Real.pi)⁻¹ • (‖y‖ ^ 2)⁻¹ • innerSL ℝ y - ν • fderiv ℝ G y) y := hd1.sub hd2
      rw [hsub.fderiv]
      simp
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hr2 : (‖y‖ ^ 2)⁻¹ = ‖y‖ ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hy_pos.le, Real.rpow_natCast]
    rw [laplacian_oseenAuxPot2 hν hU hy, hfd_S, hr2]
    linear_combination -ν * oseenScalarKernel2_pde hν hU hy
  have hLW : -(ν • Δ W x) + fderiv ℝ W x U =
      (-(2 * Real.pi)⁻¹) • (‖x‖ ^ (-2 : ℝ) • U + (-2 * ‖x‖ ^ (-2 - 2 : ℝ) * ⟪x, U⟫_ℝ) • x) := by
    rw [(laplacian_congr_nhds hW_ev).eq_of_nhds, hW_ev.fderiv_eq, oseen_gradient_comm hS3 ν U]
    have hg : ∇ (fun y ↦ -(ν * Δ S y) + fderiv ℝ S y U) x =
        ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦
          -(2 * Real.pi)⁻¹ * (‖y‖ ^ (-2 : ℝ) * ⟪y, U⟫_ℝ)) x := by
      simp only [gradient, hLS_ev.fderiv_eq]
    rw [hg, (hasGradientAt_dipole (-2) (-(2 * Real.pi)⁻¹) U hx).gradient]
  have hLG : -(ν * Δ G x) + fderiv ℝ G x U = 0 := oseenScalarKernel2_pde hν hU hx
  have hcomb_op : -(ν • Δ (oseenletVel2 ν U F) x) + fderiv ℝ (oseenletVel2 ν U F) x U =
      L (-(ν • Δ W x) + fderiv ℝ W x U, -(ν * Δ G x) + fderiv ℝ G x U) := by
    rw [hΔ_u, hfd_u, ← map_smul, ← map_neg, ← map_add]
    rfl
  rw [hcomb_op, hLW, hLG, (hasGradientAt_dipole (-2) (2 * Real.pi)⁻¹ F hx).gradient]
  have hU_eq : U = ‖U‖ • e := by simp [e, smul_smul, mul_inv_cancel₀ hUnorm]
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hr4 : ‖x‖ ^ (-2 - 2 : ℝ) = (‖x‖ ^ 2)⁻¹ * (‖x‖ ^ 2)⁻¹ := by
    rw [show (-2 - 2 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le, Real.rpow_natCast]
    ring
  have hr2 : ‖x‖ ^ (-2 : ℝ) = (‖x‖ ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le, Real.rpow_natCast]
  have hv_id := two_dim_lamb_vector_identity he_norm x F
  simp only [L, oseenCombCLM2, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply]
  rw [hr4, hr2]
  have hU_norm_eq : ‖‖U‖ • e‖ = ‖U‖ := by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg U), he_norm, mul_one]
  rw [hU_eq, hU_norm_eq]
  simp only [real_inner_smul_right, inner_add_right, hee, smul_zero, zero_smul, add_zero]
  have hFe : ⟪F, e⟫_ℝ = ⟪e, F⟫_ℝ := real_inner_comm e F
  have hFx : ⟪F, x⟫_ℝ = ⟪x, F⟫_ℝ := real_inner_comm x F
  have hxe : ⟪x, e⟫_ℝ = ⟪e, x⟫_ℝ := real_inner_comm e x
  simp only [hFe, hFx, hxe]
  ext i
  have hv_i := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) hv_id
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
    smul_eq_mul] at hv_i ⊢
  field_simp [hUnorm, hx_pos.ne', Real.pi_ne_zero]
  linear_combination 2 * hv_i

end TwoDimOseenlet

end TauCeti.PDE

end
