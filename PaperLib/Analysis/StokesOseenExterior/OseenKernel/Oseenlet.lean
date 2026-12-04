module

public import PaperLib.Analysis.StokesOseenExterior.Basic
public import PaperLib.Analysis.StokesOseenExterior.OseenKernel.Scalar

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Three-Dimensional Oseenlet Velocity Tensor, PDE Satisfaction, and Zero-Drift Limit

This module defines the three-dimensional vector Oseenlet velocity tensor `oseenletVel3` from the
Oseen parabolic wake phase and wake-attenuation functions in
`PaperLib.Analysis.StokesOseenExterior.OseenKernel.Scalar`, establishes the general symmetric
potential calculus connecting divergence-free velocity fields to scalar drift-diffusion solutions,
and proves `C^∞` regularity away from the origin, incompressibility, the homogeneous
three-dimensional Oseen momentum equation, spatial decay at infinity, and zero-drift convergence
to the three-dimensional Stokeslet.

## Main declarations

* `TauCeti.PDE.oseenletVel3`, `TauCeti.PDE.oseenletVel3_def`,
  `TauCeti.PDE.oseenletVel3_zero_right`: three-dimensional Oseenlet velocity tensor
  `U^{\mathrm{Os}}_{3, ν, U}(F)(x)` on `ℝ³`.
* `TauCeti.PDE.contDiffOn_oseenletVel3`: `C^∞`-smoothness of `oseenletVel3 ν U F` on `ℝ³ \ {0}`.
* `TauCeti.PDE.pointwiseDiv_oseenletVel3`: incompressibility
  `pointwiseDiv (oseenletVel3 ν U F) x = 0` away from the origin.
* `TauCeti.PDE.oseenletVel3_momentum`: homogeneous three-dimensional Oseen momentum equation
  `-(ν • Δ u x) + D u(x)(U) + ∇ p x = 0` with dipole pressure `(4 * π)⁻¹ * ‖x‖ ^ (-3 : ℝ) * ⟪x, F⟫`.
* `TauCeti.PDE.tendsto_oseenletVel3_cocompact`: spatial decay `oseenletVel3 ν U F x → 0` as
  `‖x‖ → +∞`.
* `TauCeti.PDE.tendsto_oseenletVel3_zero_drift`: zero-drift convergence of the 3D Oseenlet to the
  3D Stokeslet velocity tensor as `U → 0` (`U ≠ 0`).
-/

public section

noncomputable section

open Filter Set InnerProductSpace Laplacian
open scoped Topology Real ContDiff Gradient

namespace TauCeti.PDE

/-! ### Three-dimensional Oseenlet velocity tensor -/

/-- Three-dimensional Oseenlet velocity tensor `U^{\mathrm{Os}}_{3, ν, U}(F)(x)` on `ℝ³`
(returning `0` at `x = 0`). -/
def oseenletVel3 (ν : ℝ) (U F x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if x = 0 then 0 else
    let σ := oseenWakePhase ν U x
    let κ := ‖U‖ / (2 * ν)
    let d := ‖x‖⁻¹ • x - ‖U‖⁻¹ • U
    (8 * Real.pi * ν * ‖x‖)⁻¹ •
      ((2 * Real.exp (-σ) - oseenPhi σ) • F +
        (oseenPhi σ * ⟪x, F⟫_ℝ / ‖x‖ ^ 2) • x +
        (κ * ‖x‖ * oseenPsi σ * ⟪d, F⟫_ℝ) • d)

/-- Definitional unfolding of the three-dimensional Oseenlet velocity tensor `oseenletVel3`. -/
theorem oseenletVel3_def (ν : ℝ) (U F x : EuclideanSpace ℝ (Fin 3)) :
    oseenletVel3 ν U F x =
      if x = 0 then 0 else
        let σ := oseenWakePhase ν U x
        let κ := ‖U‖ / (2 * ν)
        let d := ‖x‖⁻¹ • x - ‖U‖⁻¹ • U
        (8 * Real.pi * ν * ‖x‖)⁻¹ •
          ((2 * Real.exp (-σ) - oseenPhi σ) • F +
            (oseenPhi σ * ⟪x, F⟫_ℝ / ‖x‖ ^ 2) • x +
            (κ * ‖x‖ * oseenPsi σ * ⟪d, F⟫_ℝ) • d) := by rfl

/-- The three-dimensional Oseenlet velocity tensor evaluates to `0` at the origin. -/
@[simp, grind =]
theorem oseenletVel3_zero_right (ν : ℝ) (U F : EuclideanSpace ℝ (Fin 3)) :
    oseenletVel3 ν U F 0 = 0 := by
  simp [oseenletVel3_def]

/-! ### Symmetric potential calculus -/

section PotentialCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma fderiv_pointwiseDiv {V : E → E} {x : E} (hV : ContDiffAt ℝ 2 V x) :
    fderiv ℝ (pointwiseDiv V) x = (TauCeti.traceCLM ℝ E).comp (fderiv ℝ (fderiv ℝ V) x) := by
  have heq : pointwiseDiv V = TauCeti.traceCLM ℝ E ∘ fderiv ℝ V :=
    funext fun y ↦ by simp [pointwiseDiv_apply]
  have hdV : DifferentiableAt ℝ (fderiv ℝ V) x :=
    (hV.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [heq]
  exact ((TauCeti.traceCLM ℝ E).hasFDerivAt.comp x hdV.hasFDerivAt).fderiv

private lemma pointwiseDiv_div_smul_sub_fderiv {V : E → E} {x : E}
    (hV : ContDiffAt ℝ 2 V x) (F : E) :
    pointwiseDiv (fun y ↦ (pointwiseDiv V y) • F - fderiv ℝ V y F) x = 0 := by
  set b := stdOrthonormalBasis ℝ E
  have hdV : DifferentiableAt ℝ (fderiv ℝ V) x :=
    (hV.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd_div : DifferentiableAt ℝ (pointwiseDiv V) x := by
    have heq : pointwiseDiv V = TauCeti.traceCLM ℝ E ∘ fderiv ℝ V :=
      funext fun y ↦ by simp [pointwiseDiv_apply]
    rw [heq]; exact (TauCeti.traceCLM ℝ E).differentiableAt.comp x hdV
  have hf_app : fderiv ℝ (fun y ↦ fderiv ℝ V y F) x =
      (ContinuousLinearMap.apply ℝ E F).comp (fderiv ℝ (fderiv ℝ V) x) :=
    ((ContinuousLinearMap.apply ℝ E F).hasFDerivAt.comp x hdV.hasFDerivAt).fderiv
  have hd_app : DifferentiableAt ℝ (fun y ↦ fderiv ℝ V y F) x :=
    ((ContinuousLinearMap.apply ℝ E F).hasFDerivAt.comp x hdV.hasFDerivAt).differentiableAt
  rw [pointwiseDiv_apply, fderiv_fun_sub (hd_div.smul_const F) hd_app,
    ContinuousLinearMap.toLinearMap_sub, map_sub, (hd_div.hasFDerivAt.smul_const F).fderiv,
    ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight,
    ContinuousLinearMap.coe_coe, fderiv_pointwiseDiv hV, ContinuousLinearMap.comp_apply,
    TauCeti.traceCLM_apply, hf_app, LinearMap.trace_eq_sum_inner _ b,
    LinearMap.trace_eq_sum_inner _ b, sub_eq_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply]
  rw [hV.isSymmSndFDerivAt (by simp) (b j) F]

private lemma laplacian_eq_gradient_pointwiseDiv_of_symm {V : E → E} {x : E}
    (hV : ContDiffAt ℝ 2 V x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ u v : E, ⟪fderiv ℝ V y u, v⟫_ℝ = ⟪u, fderiv ℝ V y v⟫_ℝ) :
    Δ V x = ∇ (pointwiseDiv V) x := by
  set b := stdOrthonormalBasis ℝ E
  have hdV : DifferentiableAt ℝ (fderiv ℝ V) x :=
    (hV.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_gradient_left, fderiv_pointwiseDiv hV, ContinuousLinearMap.comp_apply,
    TauCeti.traceCLM_apply, LinearMap.trace_eq_sum_inner _ b, TauCeti.laplacian_eq_traceL,
    TauCeti.traceL_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let lhs_clm : (E →L[ℝ] E) →L[ℝ] ℝ :=
    (innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ E (b i))
  let rhs_clm : (E →L[ℝ] E) →L[ℝ] ℝ :=
    (innerSL ℝ (b i)).comp (ContinuousLinearMap.apply ℝ E w)
  have hev_i : (lhs_clm ∘ fderiv ℝ V) =ᶠ[𝓝 x] (rhs_clm ∘ fderiv ℝ V) := by
    filter_upwards [hsym] with y hy
    simp only [Function.comp_apply, lhs_clm, rhs_clm, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, innerSL_apply_apply]
    have hcomm : ⟪w, fderiv ℝ V y (b i)⟫_ℝ = ⟪fderiv ℝ V y (b i), w⟫_ℝ := real_inner_comm _ _
    exact hcomm.trans (hy (b i) w)
  have hd1 := lhs_clm.hasFDerivAt.comp x hdV.hasFDerivAt
  have hd2 := rhs_clm.hasFDerivAt.comp x hdV.hasFDerivAt
  have heq := ContinuousLinearMap.ext_iff.mp
    ((hd1.congr_of_eventuallyEq hev_i.symm).unique hd2) (b i)
  simp only [lhs_clm, rhs_clm, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, innerSL_apply_apply] at heq
  have hcomm2 : ⟪(fderiv ℝ (fderiv ℝ V) x (b i)) (b i), w⟫_ℝ =
      ⟪w, (fderiv ℝ (fderiv ℝ V) x (b i)) (b i)⟫_ℝ := real_inner_comm _ _
  rw [hcomm2, heq, hV.isSymmSndFDerivAt (by simp) (b i) w]
  rfl

private lemma oseen_momentum_of_symm_potential {V : E → E} {q : E → ℝ} {ν : ℝ} {U F x : E}
    (hV : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 V y)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ u v : E, ⟪fderiv ℝ V y u, v⟫_ℝ = ⟪u, fderiv ℝ V y v⟫_ℝ)
    (hq_eq : (fun y ↦ -(ν * pointwiseDiv V y) + ⟪U, V y⟫_ℝ) =ᶠ[𝓝 x] q)
    (hq_cd : ContDiffAt ℝ 2 q x)
    (hdiv_oseen : -(ν * Δ (pointwiseDiv V) x) + fderiv ℝ (pointwiseDiv V) x U = 0) :
    -(ν • Δ (fun y ↦ (pointwiseDiv V y) • F - fderiv ℝ V y F) x) +
      fderiv ℝ (fun y ↦ (pointwiseDiv V y) • F - fderiv ℝ V y F) x U +
      ∇ (fun y ↦ ⟪∇ q y, F⟫_ℝ) x = 0 := by
  set u : E → E := fun y ↦ (pointwiseDiv V y) • F - fderiv ℝ V y F
  set p : E → ℝ := fun y ↦ ⟪∇ q y, F⟫_ℝ
  have hVx : ContDiffAt ℝ 3 V x := hV.self_of_nhds
  have hdiv_cd : ContDiffAt ℝ 2 (pointwiseDiv V) x := by
    have heq : pointwiseDiv V = TauCeti.traceCLM ℝ E ∘ fderiv ℝ V :=
      funext fun y ↦ by simp [pointwiseDiv_apply]
    rw [heq]
    exact (TauCeti.traceCLM ℝ E).contDiff.contDiffAt.comp x
      (hVx.fderiv_right (m := 2) (by norm_num))
  have happ_cd : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ V y F) x :=
    (ContinuousLinearMap.apply ℝ E F).contDiff.contDiffAt.comp x
      (hVx.fderiv_right (m := 2) (by norm_num))
  have hsmul_cd : ContDiffAt ℝ 2 (fun y ↦ (pointwiseDiv V y) • F) x := hdiv_cd.smul contDiffAt_const
  have hΔu : Δ u x = (Δ (pointwiseDiv V) x) • F - fderiv ℝ (Δ V) x F := by
    have hsub : Δ u x = Δ (fun y ↦ (pointwiseDiv V y) • F) x - Δ (fun y ↦ fderiv ℝ V y F) x :=
      hsmul_cd.laplacian_sub happ_cd
    have hΔ1 : Δ (fun y ↦ (pointwiseDiv V y) • F) x = (Δ (pointwiseDiv V) x) • F := by
      simpa using hdiv_cd.laplacian_fun_smul (g := fun _ ↦ F) contDiffAt_const
    have hΔ2 : Δ (fun y ↦ fderiv ℝ V y F) x = fderiv ℝ (Δ V) x F := laplacian_fderiv_apply_eq hVx F
    rw [hsub, hΔ1, hΔ2]
  have hfdu : fderiv ℝ u x U =
      (fderiv ℝ (pointwiseDiv V) x U) • F - fderiv ℝ (fderiv ℝ V) x U F := by
    have hd1 : HasFDerivAt (fun y ↦ (pointwiseDiv V y) • F)
        ((fderiv ℝ (pointwiseDiv V) x).smulRight F) x :=
      (hdiv_cd.differentiableAt (by norm_num)).hasFDerivAt.smul_const F
    have hd2 : HasFDerivAt (fun y ↦ fderiv ℝ V y F)
        ((ContinuousLinearMap.apply ℝ E F).comp (fderiv ℝ (fderiv ℝ V) x)) x :=
      (ContinuousLinearMap.apply ℝ E F).hasFDerivAt.comp x
        ((hVx.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have hsub : HasFDerivAt u
        ((fderiv ℝ (pointwiseDiv V) x).smulRight F -
          (ContinuousLinearMap.apply ℝ E F).comp (fderiv ℝ (fderiv ℝ V) x)) x := hd1.sub hd2
    rw [hsub.fderiv]
    simp
  have hgrad_q_ev : (fun y ↦ -(ν • Δ V y) + fderiv ℝ V y U) =ᶠ[𝓝 x] ∇ q := by
    have hopen := eventually_eventually_nhds.mpr hsym
    have hq_open := eventually_eventually_nhds.mpr hq_eq
    filter_upwards [hV, hopen, hq_open] with y hyV hysym hyq
    have hyV2 : ContDiffAt ℝ 2 V y := hyV.of_le (by norm_num)
    have hΔVy : Δ V y = ∇ (pointwiseDiv V) y :=
      laplacian_eq_gradient_pointwiseDiv_of_symm hyV2 hysym
    have hdiv_diff : DifferentiableAt ℝ (pointwiseDiv V) y := by
      have heq : pointwiseDiv V = TauCeti.traceCLM ℝ E ∘ fderiv ℝ V :=
        funext fun z ↦ by simp [pointwiseDiv_apply]
      rw [heq]
      exact (TauCeti.traceCLM ℝ E).differentiableAt.comp y
        ((hyV2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    have hUV_grad : HasGradientAt (fun z ↦ ⟪U, V z⟫_ℝ) (fderiv ℝ V y U) y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hd := (innerSL ℝ U).hasFDerivAt.comp y (hyV2.differentiableAt (by norm_num)).hasFDerivAt
      refine hd.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, toDual_apply_apply]
      exact (hysym.self_of_nhds U w).symm
    have hdiv_grad : HasGradientAt (fun z ↦ -(ν * pointwiseDiv V z)) (-(ν • Δ V y)) y := by
      rw [hΔVy, hasGradientAt_iff_hasFDerivAt]
      have hd := (hdiv_diff.hasFDerivAt.const_mul ν).neg
      refine hd.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp
    have hadd_grad : HasGradientAt (fun z ↦ -(ν * pointwiseDiv V z) + ⟪U, V z⟫_ℝ)
        (-(ν • Δ V y) + fderiv ℝ V y U) y := by
      rw [hasGradientAt_iff_hasFDerivAt] at hdiv_grad hUV_grad ⊢
      refine (hdiv_grad.add hUV_grad).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp
    have hyq_ev : q =ᶠ[𝓝 y] fun z ↦ -(ν * pointwiseDiv V z) + ⟪U, V z⟫_ℝ := EventuallyEq.symm hyq
    exact (hadd_grad.congr_of_eventuallyEq hyq_ev).gradient.symm
  have hd_ΔV : DifferentiableAt ℝ (Δ V) x := by
    let trL : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] E := TauCeti.traceL (E := E) (F := E)
    have hΔ_eq : Δ V = trL ∘ fderiv ℝ (fderiv ℝ V) := funext (TauCeti.laplacian_eq_traceL V)
    rw [hΔ_eq]
    exact trL.differentiableAt.comp x
      ((hVx.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
        (by norm_num) |>.differentiableAt (by norm_num))
  have hd_UV : HasFDerivAt (fun y ↦ fderiv ℝ V y U)
      ((ContinuousLinearMap.apply ℝ E U).comp (fderiv ℝ (fderiv ℝ V) x)) x :=
    (ContinuousLinearMap.apply ℝ E U).hasFDerivAt.comp x
      ((hVx.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hfd_q : fderiv ℝ (∇ q) x F =
      -(ν • fderiv ℝ (Δ V) x F) + fderiv ℝ (fderiv ℝ V) x F U := by
    have hsum : HasFDerivAt (fun y ↦ -(ν • Δ V y) + fderiv ℝ V y U)
        (-(ν • fderiv ℝ (Δ V) x) +
          (ContinuousLinearMap.apply ℝ E U).comp (fderiv ℝ (fderiv ℝ V) x)) x :=
      ((hd_ΔV.hasFDerivAt.const_smul ν).neg).add hd_UV
    rw [← hgrad_q_ev.fderiv_eq, hsum.fderiv]
    simp
  have hgrad_p : ∇ p x = fderiv ℝ (∇ q) x F := by
    have hq_grad_cd : ContDiffAt ℝ 1 (∇ q) x := hq_cd.gradient_right (by norm_num)
    have hq_grad_diff : DifferentiableAt ℝ (∇ q) x := hq_grad_cd.differentiableAt one_ne_zero
    have hq_symm := TauCeti.isSymmetric_of_hasFDerivAt_gradient
      ((hq_cd.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num))
      hq_grad_diff.hasFDerivAt
    have hd_p : HasFDerivAt p ((innerSL ℝ F).comp (fderiv ℝ (∇ q) x)) x := by
      have hp_eq : p = (innerSL ℝ F) ∘ (∇ q) := funext fun y ↦ real_inner_comm F (∇ q y)
      rw [hp_eq]
      exact (innerSL ℝ F).hasFDerivAt.comp x hq_grad_diff.hasFDerivAt
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_gradient_left, hd_p.fderiv]
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    exact (hq_symm F w).symm
  change -(ν • Δ u x) + fderiv ℝ u x U + ∇ p x = 0
  rw [hΔu, hfdu, hgrad_p, hfd_q,
    (hVx.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).isSymmSndFDerivAt (by simp) U F]
  have hF_zero : -(ν * Δ (pointwiseDiv V) x) • F + (fderiv ℝ (pointwiseDiv V) x U) • F = 0 := by
    rw [← add_smul, hdiv_oseen, zero_smul]
  rw [smul_sub, neg_sub, smul_smul, ← neg_smul]
  linear_combination (norm := module) hF_zero

end PotentialCalculus

/-! ### Three-dimensional Oseenlet PDE, spatial decay, and zero-drift Stokeslet limit -/

section ThreeDimOseenlet

private def oseenPotGrad3 (ν : ℝ) (U x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (oseenPhi (oseenWakePhase ν U x) / (8 * Real.pi * ν)) • (‖x‖⁻¹ • x - ‖U‖⁻¹ • U)

private lemma contDiffAt_oseenWakePhase (ν : ℝ) (U : EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (oseenWakePhase ν U) x := by
  rw [show oseenWakePhase ν U = fun y ↦ (‖U‖ * ‖y‖ - ⟪U, y⟫_ℝ) / (2 * ν) from
    funext (oseenWakePhase_def ν U)]
  exact (((contDiffAt_const.mul (contDiffAt_norm ℝ hx)).sub
    (innerSL ℝ U).contDiff.contDiffAt).div_const (2 * ν))

private lemma contDiffAt_oseenPotGrad3 (ν : ℝ) (U : EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (oseenPotGrad3 ν U) x := by
  have hwake : ContDiffAt ℝ ∞ (oseenWakePhase ν U) x := contDiffAt_oseenWakePhase ν U hx
  have hphi : ContDiffAt ℝ ∞ (fun y ↦ oseenPhi (oseenWakePhase ν U y) / (8 * Real.pi * ν)) x :=
    (contDiff_oseenPhi.contDiffAt.comp x hwake).div_const (8 * Real.pi * ν)
  have hunit : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖⁻¹ • y - ‖U‖⁻¹ • U) x :=
    (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id).sub contDiffAt_const
  exact hphi.smul hunit

private lemma hasFDerivAt_oseenWakePhase {F_sp : Type*} [NormedAddCommGroup F_sp]
    [InnerProductSpace ℝ F_sp] {ν : ℝ} {U x : F_sp} (hx : x ≠ 0) :
    HasFDerivAt (oseenWakePhase ν U)
      ((2 * ν)⁻¹ • ((‖U‖ * ‖x‖⁻¹) • innerSL ℝ x - innerSL ℝ U)) x := by
  have h1 := ((TauCeti.hasFDerivAt_norm_of_ne hx).const_mul ‖U‖).sub
    ((innerSL ℝ U).hasFDerivAt (x := x))
  have hfun : oseenWakePhase ν U = fun y ↦ (2 * ν)⁻¹ * (‖U‖ * ‖y‖ - ⟪U, y⟫_ℝ) := by
    ext y; rw [oseenWakePhase_def, div_eq_inv_mul]
  rw [hfun]
  refine (h1.const_mul (2 * ν)⁻¹).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, sub_apply, innerSL_apply_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_oseenPotGrad3 {ν : ℝ} (hν : 0 < ν)
    {U x : EuclideanSpace ℝ (Fin 3)} (hU : U ≠ 0) (hx : x ≠ 0) :
    HasFDerivAt (oseenPotGrad3 ν U)
      ((8 * Real.pi * ν)⁻¹ •
        ((-(‖U‖ / (2 * ν) * oseenPsi (oseenWakePhase ν U x))) •
            (innerSL ℝ (‖x‖⁻¹ • x - ‖U‖⁻¹ • U)).smulRight (‖x‖⁻¹ • x - ‖U‖⁻¹ • U) +
          (oseenPhi (oseenWakePhase ν U x) * ‖x‖⁻¹) •
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
              (‖x‖ ^ 2)⁻¹ • (innerSL ℝ x).smulRight x))) x := by
  set σ := oseenWakePhase ν U x
  set κ := ‖U‖ / (2 * ν)
  set d := ‖x‖⁻¹ • x - ‖U‖⁻¹ • U
  have hUnorm : ‖U‖ ≠ 0 := norm_ne_zero_iff.mpr hU
  have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hwake : HasFDerivAt (oseenWakePhase ν U) (κ • innerSL ℝ d) x := by
    refine (hasFDerivAt_oseenWakePhase hx).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, sub_apply, innerSL_apply_apply, smul_eq_mul, d, κ,
      inner_sub_left, real_inner_smul_left]
    field_simp [hUnorm, hν.ne']
  have hcomp_phi : HasFDerivAt (oseenPhi ∘ oseenWakePhase ν U)
      ((-oseenPsi σ) • (κ • innerSL ℝ d)) x :=
    HasDerivAt.comp_hasFDerivAt x (hasDerivAt_oseenPhi σ) hwake
  have hphi : HasFDerivAt (fun y ↦ (8 * Real.pi * ν)⁻¹ * oseenPhi (oseenWakePhase ν U y))
      (((8 * Real.pi * ν)⁻¹ * -(κ * oseenPsi σ)) • innerSL ℝ d) x := by
    refine (hcomp_phi.const_mul (8 * Real.pi * ν)⁻¹).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have hunit : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖⁻¹ • y - ‖U‖⁻¹ • U)
      (‖x‖⁻¹ • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
        (‖x‖ ^ 2)⁻¹ • (innerSL ℝ x).smulRight x)) x := by
    have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖⁻¹)
        ((-1 * ‖x‖ ^ (-1 - 2 : ℝ)) • innerSL ℝ x) x := by
      simpa [Real.rpow_neg_one] using TauCeti.hasFDerivAt_norm_rpow_of_ne (-1) hx
    have hmul := (hinv.smul (hasFDerivAt_id x)).sub_const (‖U‖⁻¹ • U)
    refine hmul.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    have hr3 : -1 * ‖x‖ ^ (-1 - 2 : ℝ) = -(‖x‖⁻¹ * (‖x‖ ^ 2)⁻¹) := by
      have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [show (-1 - 2 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp.le, Real.rpow_natCast]
      field_simp [hxnorm]
    ext i
    simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, id_eq, hr3]
    ring
  have hpot_eq : oseenPotGrad3 ν U = fun y ↦
      ((8 * Real.pi * ν)⁻¹ * oseenPhi (oseenWakePhase ν U y)) • (‖y‖⁻¹ • y - ‖U‖⁻¹ • U) := by
    ext y; simp [oseenPotGrad3, div_eq_inv_mul]
  rw [hpot_eq]
  refine (hphi.smul hunit).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  ext i
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  change (8 * Real.pi * ν)⁻¹ * oseenPhi σ * (‖x‖⁻¹ * (v i - (‖x‖ ^ 2)⁻¹ * (⟪x, v⟫_ℝ * x i))) +
      (8 * Real.pi * ν)⁻¹ * -(κ * oseenPsi σ) * ⟪d, v⟫_ℝ * d i =
    (8 * Real.pi * ν)⁻¹ *
      (-(κ * oseenPsi σ) * (⟪d, v⟫_ℝ * d i) +
        oseenPhi σ * ‖x‖⁻¹ * (v i - (‖x‖ ^ 2)⁻¹ * (⟪x, v⟫_ℝ * x i)))
  ring

private lemma fderiv_oseenPotGrad3_symm {ν : ℝ} (hν : 0 < ν)
    {U x : EuclideanSpace ℝ (Fin 3)} (hU : U ≠ 0) (hx : x ≠ 0)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪fderiv ℝ (oseenPotGrad3 ν U) x u, v⟫_ℝ = ⟪u, fderiv ℝ (oseenPotGrad3 ν U) x v⟫_ℝ := by
  rw [(hasFDerivAt_oseenPotGrad3 hν hU hx).fderiv]
  simp only [smul_apply, add_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, RCLike.conj_to_real]
  rw [real_inner_comm x u, real_inner_comm U u, real_inner_comm v u]
  ring

private lemma pointwiseDiv_oseenPotGrad3 {ν : ℝ} (hν : 0 < ν)
    {U x : EuclideanSpace ℝ (Fin 3)} (hU : U ≠ 0) (hx : x ≠ 0) :
    pointwiseDiv (oseenPotGrad3 ν U) x = oseenScalarKernel3 ν U x := by
  set σ := oseenWakePhase ν U x
  set κ := ‖U‖ / (2 * ν)
  set d := ‖x‖⁻¹ • x - ‖U‖⁻¹ • U
  have hUnorm : ‖U‖ ≠ 0 := norm_ne_zero_iff.mpr hU
  have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [pointwiseDiv_apply, ← TauCeti.traceCLM_apply, (hasFDerivAt_oseenPotGrad3 hν hU hx).fderiv]
  have hdd :
      TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 3)) ((innerSL ℝ d).smulRight d) = ‖d‖ ^ 2 := by
    rw [TauCeti.traceCLM_apply, ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight]
    exact real_inner_self_eq_norm_sq d
  have hxx :
      TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 3)) ((innerSL ℝ x).smulRight x) = ‖x‖ ^ 2 := by
    rw [TauCeti.traceCLM_apply, ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight]
    exact real_inner_self_eq_norm_sq x
  have hid : TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 3))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) = 3 := by
    rw [TauCeti.traceCLM_apply, ContinuousLinearMap.coe_id, LinearMap.trace_id]
    simp
  change TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 3)) ((8 * Real.pi * ν)⁻¹ •
      ((-(κ * oseenPsi σ)) • (innerSL ℝ d).smulRight d +
        (oseenPhi σ * ‖x‖⁻¹) •
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
            (‖x‖ ^ 2)⁻¹ • (innerSL ℝ x).smulRight x))) = oseenScalarKernel3 ν U x
  simp only [map_smul, map_add, map_sub, hdd, hxx, hid, smul_eq_mul]
  have hd_sq : ‖d‖ ^ 2 = 2 * σ / (κ * ‖x‖) := by
    have h1 : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul, hxnorm]
    have h2 : ‖‖U‖⁻¹ • U‖ = 1 := by simp [norm_smul, hUnorm]
    rw [show d = ‖x‖⁻¹ • x - ‖U‖⁻¹ • U from rfl, norm_sub_sq_real, h1, h2,
      real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm U x]
    dsimp [σ, κ]; rw [oseenWakePhase_def]
    field_simp [hxnorm, hUnorm, hν.ne']
    ring
  have hrec := oseenPhi_sub_mul_oseenPsi σ
  rw [hd_sq, oseenScalarKernel3_def]
  change _ = Real.exp (-σ) / (4 * Real.pi * ν * ‖x‖)
  rw [← hrec]
  have hκ0 : κ ≠ 0 := div_ne_zero hUnorm (by positivity)
  field_simp [hxnorm, hUnorm, hν.ne', hκ0, Real.pi_ne_zero]
  ring

private lemma oseenletVel3_eq_div_smul_sub_fderiv {ν : ℝ} (hν : 0 < ν)
    {U F x : EuclideanSpace ℝ (Fin 3)} (hU : U ≠ 0) (hx : x ≠ 0) :
    oseenletVel3 ν U F x =
      (pointwiseDiv (oseenPotGrad3 ν U) x) • F - fderiv ℝ (oseenPotGrad3 ν U) x F := by
  rw [pointwiseDiv_oseenPotGrad3 hν hU hx, (hasFDerivAt_oseenPotGrad3 hν hU hx).fderiv,
    oseenletVel3_def, ite_eq_right_iff.mpr fun h ↦ (hx h).elim, oseenScalarKernel3_def]
  have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  set σ := oseenWakePhase ν U x
  set κ := ‖U‖ / (2 * ν)
  set d := ‖x‖⁻¹ • x - ‖U‖⁻¹ • U
  ext i
  simp only [smul_apply, add_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  change (8 * Real.pi * ν * ‖x‖)⁻¹ *
      ((2 * Real.exp (-σ) - oseenPhi σ) * F i +
        oseenPhi σ * ⟪x, F⟫_ℝ / ‖x‖ ^ 2 * x i +
        κ * ‖x‖ * oseenPsi σ * ⟪d, F⟫_ℝ * d i) =
    Real.exp (-σ) / (4 * Real.pi * ν * ‖x‖) * F i -
      (8 * Real.pi * ν)⁻¹ *
        (-(κ * oseenPsi σ) * (⟪d, F⟫_ℝ * d i) +
          oseenPhi σ * ‖x‖⁻¹ * (F i - (‖x‖ ^ 2)⁻¹ * (⟪x, F⟫_ℝ * x i)))
  field_simp [hxnorm, hν.ne', Real.pi_ne_zero]
  ring

private lemma neg_mul_div_add_inner_oseenPotGrad3 {ν : ℝ} (hν : 0 < ν)
    {U x : EuclideanSpace ℝ (Fin 3)} (hU : U ≠ 0) (hx : x ≠ 0) :
    -(ν * pointwiseDiv (oseenPotGrad3 ν U) x) + ⟪U, oseenPotGrad3 ν U x⟫_ℝ =
      -(4 * Real.pi * ‖x‖)⁻¹ := by
  have hUnorm : ‖U‖ ≠ 0 := norm_ne_zero_iff.mpr hU
  have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [pointwiseDiv_oseenPotGrad3 hν hU hx, oseenScalarKernel3_def, oseenPotGrad3,
    real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  set σ := oseenWakePhase ν U x
  have hId := exp_neg_add_mul_oseenPhi σ
  have hinner : ‖x‖⁻¹ * ⟪U, x⟫_ℝ - ‖U‖⁻¹ * ‖U‖ ^ 2 = -(2 * ν * ‖x‖⁻¹ * σ) := by
    dsimp [σ]; rw [oseenWakePhase_def]
    field_simp [hUnorm, hxnorm, hν.ne']
    ring
  change -(ν * (Real.exp (-σ) / (4 * Real.pi * ν * ‖x‖))) +
      oseenPhi σ / (8 * Real.pi * ν) * (‖x‖⁻¹ * ⟪U, x⟫_ℝ - ‖U‖⁻¹ * ‖U‖ ^ 2) = _
  rw [hinner]
  have hlhs : -(ν * (Real.exp (-σ) / (4 * Real.pi * ν * ‖x‖))) +
      oseenPhi σ / (8 * Real.pi * ν) * -(2 * ν * ‖x‖⁻¹ * σ) =
      -(4 * Real.pi * ‖x‖)⁻¹ * (Real.exp (-σ) + σ * oseenPhi σ) := by
    field_simp [hxnorm, hν.ne', Real.pi_ne_zero]
    ring
  rw [hlhs, hId, mul_one]

/-- Away from the origin, the three-dimensional Oseenlet velocity field `oseenletVel3 ν U F` is
`C^∞`-smooth. -/
theorem contDiffOn_oseenletVel3 (ν : ℝ) (U F : EuclideanSpace ℝ (Fin 3)) :
    ContDiffOn ℝ ∞ (oseenletVel3 ν U F) ({0}ᶜ) := by
  intro x hx
  have hx0 : x ≠ 0 := hx
  have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  have hwake : ContDiffAt ℝ ∞ (oseenWakePhase ν U) x := contDiffAt_oseenWakePhase ν U hx0
  have hphi : ContDiffAt ℝ ∞ (fun y ↦ oseenPhi (oseenWakePhase ν U y)) x :=
    contDiff_oseenPhi.contDiffAt.comp x hwake
  have hpsi : ContDiffAt ℝ ∞ (fun y ↦ oseenPsi (oseenWakePhase ν U y)) x :=
    contDiff_oseenPsi.contDiffAt.comp x hwake
  have hexp : ContDiffAt ℝ ∞ (fun y ↦ Real.exp (-oseenWakePhase ν U y)) x :=
    Real.contDiff_exp.contDiffAt.comp x hwake.neg
  have hd : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖⁻¹ • y - ‖U‖⁻¹ • U) x :=
    (((contDiffAt_norm ℝ hx0).inv hxnorm).smul contDiffAt_id).sub contDiffAt_const
  have hpref : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (8 * Real.pi * ν * ‖y‖)⁻¹) x := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin 3) ↦ (8 * Real.pi * ν * ‖y‖)⁻¹) =
        fun y ↦ (8 * Real.pi * ν)⁻¹ * ‖y‖⁻¹ := by ext y; rw [mul_inv]
    rw [hfun]; exact contDiffAt_const.mul ((contDiffAt_norm ℝ hx0).inv hxnorm)
  have ht1 : ContDiffAt ℝ ∞ (fun y ↦ (2 * Real.exp (-oseenWakePhase ν U y) -
      oseenPhi (oseenWakePhase ν U y)) • F) x :=
    ((contDiffAt_const.mul hexp).sub hphi).smul contDiffAt_const
  have ht2 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦
      (oseenPhi (oseenWakePhase ν U y) * ⟪y, F⟫_ℝ / ‖y‖ ^ 2) • y) x :=
    (((hphi.mul ((innerSL ℝ F).contDiff.contDiffAt.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ real_inner_comm F y))).div
      ((contDiffAt_norm ℝ hx0).pow 2) (pow_ne_zero 2 hxnorm)).smul contDiffAt_id)
  have ht3 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦
      ((‖U‖ / (2 * ν)) * ‖y‖ * oseenPsi (oseenWakePhase ν U y) *
        ⟪‖y‖⁻¹ • y - ‖U‖⁻¹ • U, F⟫_ℝ) • (‖y‖⁻¹ • y - ‖U‖⁻¹ • U)) x :=
    ((((contDiffAt_const.mul (contDiffAt_norm ℝ hx0)).mul hpsi).mul
      (hd.inner ℝ contDiffAt_const)).smul hd)
  have hev : (fun y : EuclideanSpace ℝ (Fin 3) ↦
      (8 * Real.pi * ν * ‖y‖)⁻¹ •
        ((2 * Real.exp (-oseenWakePhase ν U y) - oseenPhi (oseenWakePhase ν U y)) • F +
          (oseenPhi (oseenWakePhase ν U y) * ⟪y, F⟫_ℝ / ‖y‖ ^ 2) • y +
          ((‖U‖ / (2 * ν)) * ‖y‖ * oseenPsi (oseenWakePhase ν U y) *
            ⟪‖y‖⁻¹ • y - ‖U‖⁻¹ • U, F⟫_ℝ) • (‖y‖⁻¹ • y - ‖U‖⁻¹ • U))) =ᶠ[𝓝 x]
      oseenletVel3 ν U F := by
    filter_upwards [eventually_ne_nhds hx0] with y hy
    simp [oseenletVel3_def, hy]
  exact ((hpref.smul ((ht1.add ht2).add ht3)).congr_of_eventuallyEq hev.symm).contDiffWithinAt

/-- For `0 < ν`, `U ≠ 0`, and `x ≠ 0`, the three-dimensional Oseenlet velocity field is
divergence-free: `pointwiseDiv (oseenletVel3 ν U F) x = 0`. -/
theorem pointwiseDiv_oseenletVel3 {ν : ℝ} (hν : 0 < ν)
    {U : EuclideanSpace ℝ (Fin 3)} (hU : U ≠ 0) (F : EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    pointwiseDiv (oseenletVel3 ν U F) x = 0 := by
  have hev : oseenletVel3 ν U F =ᶠ[𝓝 x] fun y ↦
      (pointwiseDiv (oseenPotGrad3 ν U) y) • F - fderiv ℝ (oseenPotGrad3 ν U) y F := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact oseenletVel3_eq_div_smul_sub_fderiv hν hU hy
  rw [pointwiseDiv_apply, hev.fderiv_eq, ← pointwiseDiv_apply]
  exact pointwiseDiv_div_smul_sub_fderiv ((contDiffAt_oseenPotGrad3 ν U hx).of_le (by simp)) F

/-- For `0 < ν`, `U ≠ 0`, and `x ≠ 0`, the three-dimensional Oseenlet velocity field together with
the dipole pressure `(4 * π)⁻¹ * (‖x‖ ^ (-3 : ℝ) * ⟪x, F⟫_ℝ)` solves the homogeneous classical
Oseen momentum equation. -/
theorem oseenletVel3_momentum {ν : ℝ} (hν : 0 < ν)
    {U : EuclideanSpace ℝ (Fin 3)} (hU : U ≠ 0) (F : EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    -(ν • Δ (oseenletVel3 ν U F) x) + fderiv ℝ (oseenletVel3 ν U F) x U +
      ∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (4 * Real.pi)⁻¹ * (‖y‖ ^ (-3 : ℝ) * ⟪y, F⟫_ℝ)) x =
      0 := by
  let V := oseenPotGrad3 ν U
  let q : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ -(4 * Real.pi)⁻¹ * ‖y‖ ^ (-1 : ℝ)
  have hu_ev : oseenletVel3 ν U F =ᶠ[𝓝 x] fun y ↦ (pointwiseDiv V y) • F - fderiv ℝ V y F := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact oseenletVel3_eq_div_smul_sub_fderiv hν hU hy
  have hp_ev : (fun y : EuclideanSpace ℝ (Fin 3) ↦
      (4 * Real.pi)⁻¹ * (‖y‖ ^ (-3 : ℝ) * ⟪y, F⟫_ℝ)) =ᶠ[𝓝 x] fun y ↦ ⟪∇ q y, F⟫_ℝ := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    have hgrad_q : HasGradientAt q ((4 * Real.pi)⁻¹ • (‖y‖ ^ (-3 : ℝ) • y)) y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hrp := (TauCeti.hasFDerivAt_norm_rpow_of_ne (-1) hy).const_mul (-(4 * Real.pi)⁻¹)
      refine hrp.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [smul_apply, innerSL_apply_apply, toDual_apply_apply, smul_eq_mul,
        inner_smul_left, RCLike.conj_to_real]
      rw [show (-1 - 2 : ℝ) = -3 by norm_num]
      ring
    rw [hgrad_q.gradient, real_inner_smul_left, real_inner_smul_left]
  have hV3 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 V y := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact (contDiffAt_oseenPotGrad3 ν U hy).of_le (by simp)
  have hsym : ∀ᶠ y in 𝓝 x, ∀ u v, ⟪fderiv ℝ V y u, v⟫_ℝ = ⟪u, fderiv ℝ V y v⟫_ℝ := by
    filter_upwards [eventually_ne_nhds hx] with y hy u v
    exact fderiv_oseenPotGrad3_symm hν hU hy u v
  have hq_eq : (fun y ↦ -(ν * pointwiseDiv V y) + ⟪U, V y⟫_ℝ) =ᶠ[𝓝 x] q := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [neg_mul_div_add_inner_oseenPotGrad3 hν hU hy]
    dsimp [q]; rw [Real.rpow_neg_one, mul_inv]; ring
  have hq_cd : ContDiffAt ℝ 2 q x :=
    contDiffAt_const.mul ((contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx))
  have hdiv_ev : pointwiseDiv V =ᶠ[𝓝 x] oseenScalarKernel3 ν U := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact pointwiseDiv_oseenPotGrad3 hν hU hy
  have hdiv_oseen : -(ν * Δ (pointwiseDiv V) x) + fderiv ℝ (pointwiseDiv V) x U = 0 := by
    rw [(laplacian_congr_nhds hdiv_ev).eq_of_nhds, hdiv_ev.fderiv_eq]
    exact oseenScalarKernel3_pde hν U hx
  have hp_grad : ∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦
      (4 * Real.pi)⁻¹ * (‖y‖ ^ (-3 : ℝ) * ⟪y, F⟫_ℝ)) x = ∇ (fun y ↦ ⟪∇ q y, F⟫_ℝ) x := by
    simp only [gradient, hp_ev.fderiv_eq]
  rw [(laplacian_congr_nhds hu_ev).eq_of_nhds, hu_ev.fderiv_eq, hp_grad]
  exact oseen_momentum_of_symm_potential hV3 hsym hq_eq hq_cd hdiv_oseen

/-- Spatial decay `oseenletVel3 ν U F x → 0` as `‖x‖ → +∞` (`cocompact`). -/
theorem tendsto_oseenletVel3_cocompact {ν : ℝ} (hν : 0 < ν)
    {U : EuclideanSpace ℝ (Fin 3)} (hU : U ≠ 0) (F : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (oseenletVel3 ν U F) (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
  have hinv : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (6 * ‖F‖ / (8 * Real.pi * ν)) * ‖x‖⁻¹) (cocompact _) (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop).const_mul
      (6 * ‖F‖ / (8 * Real.pi * ν))
  refine squeeze_zero_norm' ?_ hinv
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop 0)] with x hx_pos
  have hx0 : x ≠ 0 := norm_pos_iff.mp hx_pos
  have hU_pos : 0 < ‖U‖ := norm_pos_iff.mpr hU
  rw [oseenletVel3_def, ite_eq_right_iff.mpr fun h ↦ (hx0 h).elim]
  set σ := oseenWakePhase ν U x
  set κ := ‖U‖ / (2 * ν)
  set d := ‖x‖⁻¹ • x - ‖U‖⁻¹ • U
  have hσ_nn : 0 ≤ σ := oseenWakePhase_nonneg hν U x
  have hphi := oseenPhi_bounds_of_nonneg hσ_nn
  have hpsi := oseenPsi_bounds_of_nonneg hσ_nn
  have hexp_le : Real.exp (-σ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp_nn : 0 ≤ Real.exp (-σ) := (Real.exp_pos _).le
  have ht1 : ‖(2 * Real.exp (-σ) - oseenPhi σ) • F‖ ≤ 2 * ‖F‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (norm_nonneg F)
  have ht2 : ‖(oseenPhi σ * ⟪x, F⟫_ℝ / ‖x‖ ^ 2) • x‖ ≤ ‖F‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hphi.1, abs_sq]
    have hcs := abs_real_inner_le_norm x F
    calc oseenPhi σ * |⟪x, F⟫_ℝ| / ‖x‖ ^ 2 * ‖x‖
        ≤ 1 * (‖x‖ * ‖F‖) / ‖x‖ ^ 2 * ‖x‖ := by gcongr; exact hphi.2
      _ = ‖F‖ := by field_simp [hx_pos.ne']
  have hd_sq : ‖d‖ ^ 2 = 2 * σ / (κ * ‖x‖) := by
    have h1 : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul, hx_pos.ne']
    have h2 : ‖‖U‖⁻¹ • U‖ = 1 := by simp [norm_smul, hU_pos.ne']
    rw [show d = ‖x‖⁻¹ • x - ‖U‖⁻¹ • U from rfl, norm_sub_sq_real, h1, h2,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm U x]
    dsimp [σ, κ]; rw [oseenWakePhase_def]
    field_simp [hx_pos.ne', hU_pos.ne', hν.ne']
    ring
  have ht3 : ‖(κ * ‖x‖ * oseenPsi σ * ⟪d, F⟫_ℝ) • d‖ ≤ 2 * ‖F‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have hκ_pos : 0 < κ := div_pos hU_pos (by positivity)
    have hprod_nn : 0 ≤ κ * ‖x‖ * oseenPsi σ := mul_nonneg (mul_nonneg hκ_pos.le hx_pos.le) hpsi.1
    rw [abs_of_nonneg hprod_nn]
    calc κ * ‖x‖ * oseenPsi σ * |⟪d, F⟫_ℝ| * ‖d‖
        ≤ κ * ‖x‖ * oseenPsi σ * (‖d‖ * ‖F‖) * ‖d‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm d F) hprod_nn) (norm_nonneg d)
      _ = (κ * ‖x‖ * ‖d‖ ^ 2) * oseenPsi σ * ‖F‖ := by ring
      _ = (2 * (σ * oseenPsi σ)) * ‖F‖ := by rw [hd_sq]; field_simp [hκ_pos.ne', hx_pos.ne']
      _ ≤ (2 * 1) * ‖F‖ := mul_le_mul_of_nonneg_right (by linarith [hpsi.2.2.2]) (norm_nonneg F)
      _ = 2 * ‖F‖ := by ring
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsum : ‖(2 * Real.exp (-σ) - oseenPhi σ) • F +
      (oseenPhi σ * ⟪x, F⟫_ℝ / ‖x‖ ^ 2) • x + (κ * ‖x‖ * oseenPsi σ * ⟪d, F⟫_ℝ) • d‖ ≤
      6 * ‖F‖ := by
    have h12 := (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3)
    linarith [norm_nonneg F]
  calc (8 * Real.pi * ν * ‖x‖)⁻¹ * _
      ≤ (8 * Real.pi * ν * ‖x‖)⁻¹ * (6 * ‖F‖) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (6 * ‖F‖ / (8 * Real.pi * ν)) * ‖x‖⁻¹ := by
        field_simp [hx_pos.ne', hν.ne', Real.pi_ne_zero]

/-- **Zero-drift convergence of the 3D Oseenlet**: at every `x ≠ 0`, `oseenletVel3 ν U F x`
converges as `U → 0` (`U ≠ 0`) to the three-dimensional Stokeslet velocity tensor. -/
theorem tendsto_oseenletVel3_zero_drift {ν : ℝ} (hν : 0 < ν)
    (F : EuclideanSpace ℝ (Fin 3)) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    Tendsto (fun U : EuclideanSpace ℝ (Fin 3) ↦ oseenletVel3 ν U F x) (𝓝[≠] 0)
      (𝓝 ((8 * Real.pi * ν)⁻¹ • (‖x‖⁻¹ • F + (‖x‖ ^ (-3 : ℝ) * ⟪x, F⟫_ℝ) • x))) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hσ_tend : Tendsto (fun U : EuclideanSpace ℝ (Fin 3) ↦ oseenWakePhase ν U x) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun U : EuclideanSpace ℝ (Fin 3) ↦ oseenWakePhase ν U x) := by
      simp_rw [oseenWakePhase_def]; fun_prop
    simpa using hc.tendsto 0
  have hσ_nhdsNE : Tendsto (fun U : EuclideanSpace ℝ (Fin 3) ↦ oseenWakePhase ν U x)
      (𝓝[≠] 0) (𝓝 0) := hσ_tend.mono_left nhdsWithin_le_nhds
  have hphi_tend : Tendsto (fun U ↦ oseenPhi (oseenWakePhase ν U x)) (𝓝[≠] 0) (𝓝 1) := by
    simpa [Function.comp_def] using (contDiff_oseenPhi.continuous.tendsto 0).comp hσ_nhdsNE
  have hexp_tend : Tendsto (fun U ↦ Real.exp (-oseenWakePhase ν U x)) (𝓝[≠] 0) (𝓝 1) := by
    have hneg : Tendsto (fun U ↦ -oseenWakePhase ν U x) (𝓝[≠] 0) (𝓝 0) := by
      simpa using hσ_nhdsNE.neg
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hneg
  have hrem_tend : Tendsto (fun U : EuclideanSpace ℝ (Fin 3) ↦
      (‖U‖ / (2 * ν) * ‖x‖ * oseenPsi (oseenWakePhase ν U x) *
        ⟪‖x‖⁻¹ • x - ‖U‖⁻¹ • U, F⟫_ℝ) • (‖x‖⁻¹ • x - ‖U‖⁻¹ • U)) (𝓝[≠] 0) (𝓝 0) := by
    have hmaj : Tendsto (fun U : EuclideanSpace ℝ (Fin 3) ↦
        (2 * ‖F‖ * ‖x‖ / (2 * ν)) * ‖U‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin 3))).mono_left
        nhdsWithin_le_nhds).const_mul (2 * ‖F‖ * ‖x‖ / (2 * ν))
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [self_mem_nhdsWithin] with U (hU : U ≠ 0)
    have hU_pos : 0 < ‖U‖ := norm_pos_iff.mpr hU
    set d := ‖x‖⁻¹ • x - ‖U‖⁻¹ • U
    have hd_norm : ‖d‖ ≤ 2 := by
      have h1 : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul, hx_pos.ne']
      have h2 : ‖‖U‖⁻¹ • U‖ = 1 := by simp [norm_smul, hU_pos.ne']
      linarith [norm_sub_le (‖x‖⁻¹ • x) (‖U‖⁻¹ • U)]
    have hpsi := oseenPsi_bounds_of_nonneg (oseenWakePhase_nonneg hν U x)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg
      (mul_nonneg (mul_nonneg (by positivity) hx_pos.le) hpsi.1)]
    calc ‖U‖ / (2 * ν) * ‖x‖ * oseenPsi (oseenWakePhase ν U x) * |⟪d, F⟫_ℝ| * ‖d‖
        ≤ ‖U‖ / (2 * ν) * ‖x‖ * (1 / 2) * (2 * ‖F‖) * 2 := by
          have hdF : |⟪d, F⟫_ℝ| ≤ 2 * ‖F‖ :=
            (abs_real_inner_le_norm d F).trans (mul_le_mul_of_nonneg_right hd_norm (norm_nonneg F))
          have h1 : ‖U‖ / (2 * ν) * ‖x‖ * oseenPsi (oseenWakePhase ν U x) ≤
              ‖U‖ / (2 * ν) * ‖x‖ * (1 / 2) :=
            mul_le_mul_of_nonneg_left hpsi.2.1 (by positivity)
          have h2 : ‖U‖ / (2 * ν) * ‖x‖ * oseenPsi (oseenWakePhase ν U x) * |⟪d, F⟫_ℝ| ≤
              ‖U‖ / (2 * ν) * ‖x‖ * (1 / 2) * (2 * ‖F‖) :=
            mul_le_mul h1 hdF (abs_nonneg _) (by positivity)
          exact mul_le_mul h2 hd_norm (norm_nonneg d) (by positivity)
      _ = (2 * ‖F‖ * ‖x‖ / (2 * ν)) * ‖U‖ := by ring
  have ht1 : Tendsto (fun U ↦ (2 * Real.exp (-oseenWakePhase ν U x) -
      oseenPhi (oseenWakePhase ν U x)) • F) (𝓝[≠] 0) (𝓝 ((2 * 1 - 1 : ℝ) • F)) :=
    ((hexp_tend.const_mul 2).sub hphi_tend).smul_const F
  have ht2 : Tendsto (fun U ↦ (oseenPhi (oseenWakePhase ν U x) * ⟪x, F⟫_ℝ / ‖x‖ ^ 2) • x)
      (𝓝[≠] 0) (𝓝 ((1 * ⟪x, F⟫_ℝ / ‖x‖ ^ 2) • x)) :=
    ((hphi_tend.mul_const ⟪x, F⟫_ℝ).div_const (‖x‖ ^ 2)).smul_const x
  have hsum := ((ht1.add ht2).add hrem_tend).const_smul (8 * Real.pi * ν * ‖x‖)⁻¹
  refine (hsum.congr (fun U ↦ ?_)).trans ?_
  · simp [oseenletVel3_def, hx]
  · refine le_of_eq (congrArg 𝓝 ?_)
    have hr3 : ‖x‖ ^ (-3 : ℝ) = (‖x‖ * ‖x‖ ^ 2)⁻¹ := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le, Real.rpow_natCast]
      ring
    rw [add_zero, hr3]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hx_pos.ne', hν.ne', Real.pi_ne_zero]
    ring

end ThreeDimOseenlet

end TauCeti.PDE

end
