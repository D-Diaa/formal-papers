/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.SlabWindow
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.SolenoidalBasis
import PaperLib.MeasureTheory.Integral.CompactSetIntegral
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Spacetime Vorticity Continuity and Weak-Form Vorticity Evolution

This module develops, under standard Lean axioms, the spatial vector calculus, joint spacetime
continuity, and weak-form temporal vorticity evolution identity for smooth divergence-free
velocity fields $\tilde{u} : \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}^3$ on arbitrary open
spatial domains $U \subseteq \mathbb{R}^3$ and time intervals $I \subseteq \mathbb{R}$ with
kinematic viscosity $\nu \in \mathbb{R}$:

1. **Vorticity time-derivative operator and joint spacetime continuity**:
   - `PaperLib.IncompressibleNavierStokes.vortDt` and `vortDt_apply` define
     $(\partial_t^{\mathrm{vort}}_\nu \tilde{u})(x, t) = \nu \Delta \omega_t(x) -
     (\tilde{u}_t \cdot \nabla)\omega_t(x) + (\omega_t \cdot \nabla)\tilde{u}_t(x)$, where
     $\omega_t = \nabla \times \tilde{u}_t$.
   - `continuousOn_vecCurl_spacetime` and `continuousOn_vortDt` establish joint spacetime
     continuity of $\omega$ and $\partial_t^{\mathrm{vort}}_\nu \tilde{u}$ on $U \times I$.
2. **Open-set spatial integration by parts and curl identities**:
   - `integral_fderiv_single_mul_on`, `integral_inner_vecCurl_eq_on`,
     `integral_inner_grad_eq_zero_of_div_zero_on`, `laplacian_vecCurl_eq`,
     `integral_inner_laplacian_eq_on`, `vecCurl_spatialConvection_self_on`, and
     `integral_convPairing_vecCurl_eq_on`.
3. **Weak-form temporal vorticity evolution**:
   - `integral_vecCurl_sub_eq_integral_vortDt` derives the weak vorticity evolution identity over
     $U \times (c, t)$ by testing the weak Navier–Stokes momentum equation against
     $\psi(y, s) = b_\varepsilon(s) (\nabla \times \Phi)(y)$ and passing to the limit
     $\varepsilon \to 0^+$.

## References

- J. Serrin, *On the interior regularity of weak solutions of the Navier-Stokes equations*,
  Arch. Ration. Mech. Anal. **9** (1962), 187–195, `doi:10.1007/bf00253344`.
- A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*,
  Cambridge Univ. Press, Cambridge, 2001, `doi:10.1017/cbo9780511613203`.
- G. Seregin, *Lecture Notes on Regularity Theory for the Navier-Stokes Equations*,
  World Scientific, 2014, `doi:10.1142/9314`.
- J. C. Robinson, J. L. Rodrigo, and W. Sadowski, *The Three-Dimensional Navier-Stokes Equations*,
  Cambridge Univ. Press, Cambridge, 2016, `doi:10.1017/cbo9781139095143`.
-/

public section

noncomputable section

open _root_.IncompressibleNavierStokes
open EuclideanSpace InnerProductSpace MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Laplacian LineDeriv RealInnerProductSpace
  Topology

namespace PaperLib.IncompressibleNavierStokes

/-! ### 1. Differential expressions via `iteratedFDeriv` and spacetime continuity -/

private def curlFDerivCLM : (Vec3 →L[ℝ] Vec3) →L[ℝ] Vec3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun m ↦
      (proj (curlIndexPair m).2 : Vec3 →L[ℝ] ℝ).comp
          (ContinuousLinearMap.apply ℝ Vec3 (single (curlIndexPair m).1 (1 : ℝ))) -
        (proj (curlIndexPair m).1 : Vec3 →L[ℝ] ℝ).comp
          (ContinuousLinearMap.apply ℝ Vec3 (single (curlIndexPair m).2 (1 : ℝ))))

private lemma curlFDerivCLM_fderiv {w : Vec3 → Vec3} {x : Vec3} (hw : DifferentiableAt ℝ w x) :
    curlFDerivCLM (fderiv ℝ w x) = vecCurl w x := by
  ext m
  simp only [curlFDerivCLM, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply, sub_apply,
    ContinuousLinearMap.apply_apply, vecCurl_apply]
  have hdiff : ∀ k : Fin 3,
      fderiv ℝ (fun y ↦ w y k) x =
        (proj k : Vec3 →L[ℝ] ℝ).comp (fderiv ℝ w x) := fun k ↦
    ((proj k : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp x hw.hasFDerivAt).fderiv
  rw [hdiff (curlIndexPair m).2, hdiff (curlIndexPair m).1]
  simp

private lemma laplacian_coord_eq {g : Vec3 → Vec3} {x : Vec3} (hg : ContDiffAt ℝ 2 g x)
    (m : Fin 3) :
    (Δ g x) m = Δ (fun y ↦ g y m) x := by
  rw [TauCeti.laplacian_eq_traceL_iteratedFDeriv, TauCeti.laplacian_eq_traceL_iteratedFDeriv]
  have heq : (fun y ↦ g y m) = (proj m : Vec3 →L[ℝ] ℝ) ∘ g := rfl
  rw [heq, (proj m : Vec3 →L[ℝ] ℝ).iteratedFDeriv_comp_left hg le_rfl]
  simp only [sum_apply, ContinuousMultilinearMap.apply_apply]
  change (proj m : Vec3 →L[ℝ] ℝ) (∑ i, (iteratedFDeriv ℝ 2 g x)
      ![stdOrthonormalBasis ℝ Vec3 i, stdOrthonormalBasis ℝ Vec3 i]) =
    ∑ i, (proj m : Vec3 →L[ℝ] ℝ) ((iteratedFDeriv ℝ 2 g x)
      ![stdOrthonormalBasis ℝ Vec3 i, stdOrthonormalBasis ℝ Vec3 i])
  exact map_sum (proj m : Vec3 →L[ℝ] ℝ) _ _

private lemma fderiv_coord_single {f : Vec3 → ℝ} (i : Fin 3) (x : Vec3) :
    fderiv ℝ f x (single i 1) = ∇ f x i := by
  have hi : ∇ f x i = ⟪∇ f x, single i (1 : ℝ)⟫ := by
    rw [PiLp.inner_apply]; simp
  rw [hi, inner_gradient_left]

private lemma continuousOn_fderiv_spacetime {U : Set Vec3} {I : Set ℝ} {ũ : Spacetime3 → Vec3}
    (hũ_d1 : ContinuousOn
      (fun z : Spacetime3 ↦ iteratedFDeriv ℝ 1 (fun y ↦ ũ (y, z.2)) z.1) (U ×ˢ I)) :
    ContinuousOn (fun z : Spacetime3 ↦ fderiv ℝ (fun y ↦ ũ (y, z.2)) z.1) (U ×ˢ I) := by
  let Ψ₁ := continuousMultilinearCurryFin1 ℝ Vec3 Vec3
  have heq : EqOn
      (fun z : Spacetime3 ↦ fderiv ℝ (fun y ↦ ũ (y, z.2)) z.1)
      (fun z : Spacetime3 ↦ Ψ₁ (iteratedFDeriv ℝ 1 (fun y ↦ ũ (y, z.2)) z.1))
      (U ×ˢ I) := by
    intro z _
    ext v
    simp [Ψ₁]
  exact (Ψ₁.continuous.comp_continuousOn hũ_d1).congr heq

/-- Joint spacetime continuity of the spatial vorticity $\omega(x, t) = (\nabla \times
\tilde{u}(\cdot, t))(x)$ on $U \times I$ for an open spatial set $U \subseteq \mathbb{R}^3$. -/
theorem continuousOn_vecCurl_spacetime {U : Set Vec3} (hU : IsOpen U) {I : Set ℝ}
    {ũ : Spacetime3 → Vec3} (hũ_sp : ∀ t ∈ I, ContDiffOn ℝ 1 (fun y ↦ ũ (y, t)) U)
    (hũ_d1 : ContinuousOn
      (fun z : Spacetime3 ↦ iteratedFDeriv ℝ 1 (fun y ↦ ũ (y, z.2)) z.1) (U ×ˢ I)) :
    ContinuousOn (fun z : Spacetime3 ↦ vecCurl (fun y ↦ ũ (y, z.2)) z.1) (U ×ˢ I) := by
  have heq : EqOn (fun z : Spacetime3 ↦ vecCurl (fun y ↦ ũ (y, z.2)) z.1)
      (fun z : Spacetime3 ↦ curlFDerivCLM (fderiv ℝ (fun y ↦ ũ (y, z.2)) z.1))
      (U ×ˢ I) := by
    intro z hz
    have hw : DifferentiableAt ℝ (fun y ↦ ũ (y, z.2)) z.1 :=
      ((hũ_sp z.2 hz.2).contDiffAt (hU.mem_nhds hz.1)).differentiableAt (by simp)
    exact (curlFDerivCLM_fderiv hw).symm
  exact (curlFDerivCLM.continuous.comp_continuousOn
    (continuousOn_fderiv_spacetime hũ_d1)).congr heq

private lemma vecCurl_eventuallyEq_curlFDerivCLM {U : Set Vec3} (hU : IsOpen U) {I : Set ℝ}
    {ũ : Spacetime3 → Vec3} (hũ_sp : ∀ t ∈ I, ContDiffOn ℝ ∞ (fun y ↦ ũ (y, t)) U)
    {z : Spacetime3} (hz : z ∈ U ×ˢ I) :
    (fun y ↦ vecCurl (fun y' ↦ ũ (y', z.2)) y) =ᶠ[𝓝 z.1]
      curlFDerivCLM ∘ fderiv ℝ (fun y' ↦ ũ (y', z.2)) := by
  have hcd := hũ_sp z.2 hz.2
  filter_upwards [hU.mem_nhds hz.1] with y hy
  exact (curlFDerivCLM_fderiv
    ((hcd.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))).symm

private lemma continuousOn_vecCurl_fderiv_spacetime {U : Set Vec3} (hU : IsOpen U) {I : Set ℝ}
    {ũ : Spacetime3 → Vec3} (hũ_sp : ∀ t ∈ I, ContDiffOn ℝ ∞ (fun y ↦ ũ (y, t)) U)
    (hũ_d2 : ContinuousOn
      (fun z : Spacetime3 ↦ iteratedFDeriv ℝ 2 (fun y ↦ ũ (y, z.2)) z.1) (U ×ˢ I)) :
    ContinuousOn
      (fun z : Spacetime3 ↦ fderiv ℝ (fun y ↦ vecCurl (fun y' ↦ ũ (y', z.2)) y) z.1)
      (U ×ˢ I) := by
  let compC := ContinuousLinearMap.compL ℝ Vec3 (Vec3 →L[ℝ] Vec3) Vec3 curlFDerivCLM
  let Ψ₁ := continuousMultilinearCurryFin1 ℝ Vec3 (Vec3 →L[ℝ] Vec3)
  let Ψ₁R := continuousMultilinearCurryRightEquiv' ℝ 1 Vec3 Vec3
  refine ((compC.continuous.comp (Ψ₁.continuous.comp Ψ₁R.continuous)).comp_continuousOn
    hũ_d2).congr fun z hz ↦ ?_
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (fun y' ↦ ũ (y', z.2))) z.1 :=
    (((hũ_sp z.2 hz.2).contDiffAt (hU.mem_nhds hz.1)).fderiv_right (m := ∞)
      (by simp)).differentiableAt (by simp)
  rw [(vecCurl_eventuallyEq_curlFDerivCLM hU hũ_sp hz).fderiv_eq,
    (curlFDerivCLM.hasFDerivAt.comp z.1 hfd_diff.hasFDerivAt).fderiv]
  dsimp only [Function.comp_apply, compC, ContinuousLinearMap.compL_apply]
  congr 1
  rw [iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := fun y' ↦ ũ (y', z.2)) (n := 1)]
  ext v; simp [Ψ₁, Ψ₁R]

private lemma iteratedFDeriv_congr_nhds' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f₁ f₂ : Vec3 → F} {x : Vec3} :
    ∀ (N : ℕ), f₁ =ᶠ[𝓝 x] f₂ → iteratedFDeriv ℝ N f₁ x = iteratedFDeriv ℝ N f₂ x
  | 0, h => by ext v; simp [h.eq_of_nhds]
  | N + 1, h => by
    have hfd : fderiv ℝ f₁ =ᶠ[𝓝 x] fderiv ℝ f₂ := by
      rcases _root_.eventually_nhds_iff.mp h with ⟨V, hV_eq, hV_open, hxV⟩
      exact _root_.eventually_nhds_iff.mpr ⟨V, fun y hy ↦
        Filter.EventuallyEq.fderiv_eq (eventually_of_mem (hV_open.mem_nhds hy) hV_eq),
        hV_open, hxV⟩
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
    simp only [Function.comp_apply]
    rw [iteratedFDeriv_congr_nhds' N hfd]

private lemma continuousOn_laplacian_vecCurl_spacetime {U : Set Vec3} (hU : IsOpen U) {I : Set ℝ}
    {ũ : Spacetime3 → Vec3} (hũ_sp : ∀ t ∈ I, ContDiffOn ℝ ∞ (fun y ↦ ũ (y, t)) U)
    (hũ_d3 : ContinuousOn
      (fun z : Spacetime3 ↦ iteratedFDeriv ℝ 3 (fun y ↦ ũ (y, z.2)) z.1) (U ×ˢ I)) :
    ContinuousOn
      (fun z : Spacetime3 ↦ Δ (fun y ↦ vecCurl (fun y' ↦ ũ (y', z.2)) y) z.1) (U ×ˢ I) := by
  let T : (Vec3 [×2]→L[ℝ] Vec3) →L[ℝ] Vec3 :=
    ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Vec3) Vec3
      ![stdOrthonormalBasis ℝ Vec3 i, stdOrthonormalBasis ℝ Vec3 i]
  let Ψ₂ := continuousMultilinearCurryRightEquiv' ℝ 2 Vec3 Vec3
  let compCurl := curlFDerivCLM.compContinuousMultilinearMapL ℝ (fun _ : Fin 2 ↦ Vec3)
    (Vec3 →L[ℝ] Vec3) Vec3
  refine ((T.continuous.comp (compCurl.continuous.comp Ψ₂.continuous)).comp_continuousOn
    hũ_d3).congr fun z hz ↦ ?_
  dsimp only [Function.comp_apply]
  have hfd_cd : ContDiffAt ℝ ∞ (fderiv ℝ (fun y' ↦ ũ (y', z.2))) z.1 :=
    ((hũ_sp z.2 hz.2).contDiffAt (hU.mem_nhds hz.1)).fderiv_right (m := ∞) (by simp)
  rw [TauCeti.laplacian_eq_traceL_iteratedFDeriv]
  change T (iteratedFDeriv ℝ 2 (fun y ↦ vecCurl (fun y' ↦ ũ (y', z.2)) y) z.1) = _
  rw [iteratedFDeriv_congr_nhds' 2 (vecCurl_eventuallyEq_curlFDerivCLM hU hũ_sp hz),
    curlFDerivCLM.iteratedFDeriv_comp_left hfd_cd (by simp),
    iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := fun y' ↦ ũ (y', z.2)) (n := 2)]
  dsimp only [Ψ₂, compCurl, Function.comp_apply]
  rw [LinearIsometryEquiv.apply_symm_apply]; rfl

private lemma continuousOn_spatialConvection_of_fderiv {a b : Spacetime3 → Vec3}
    {S : Set Spacetime3} (ha : ContinuousOn a S)
    (hb : ContinuousOn (fun z : Spacetime3 ↦ fderiv ℝ (fun y ↦ b (y, z.2)) z.1) S)
    (hb_diff : ∀ z ∈ S, DifferentiableAt ℝ (fun y ↦ b (y, z.2)) z.1) :
    ContinuousOn
      (fun z : Spacetime3 ↦
        spatialConvection (fun y ↦ a (y, z.2)) (fun y ↦ b (y, z.2)) z.1) S := by
  have hgrad : ∀ i : Fin 3, ContinuousOn (fun z : Spacetime3 ↦ ∇ (fun y ↦ b (y, z.2) i) z.1) S :=
    fun i ↦ (((InnerProductSpace.toDual ℝ Vec3).symm.continuous.comp
      (ContinuousLinearMap.compL ℝ Vec3 Vec3 ℝ (proj i : Vec3 →L[ℝ] ℝ)).continuous
      ).comp_continuousOn hb).congr fun z hz ↦ by
        change (InnerProductSpace.toDual ℝ Vec3).symm
          (fderiv ℝ ((proj i : Vec3 →L[ℝ] ℝ) ∘ fun y ↦ b (y, z.2)) z.1) = _
        rw [((proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp z.1 (hb_diff z hz).hasFDerivAt).fderiv]; rfl
  have hcoord : ∀ i : Fin 3, ContinuousOn
      (fun z : Spacetime3 ↦ spatialConvection (fun y ↦ a (y, z.2)) (fun y ↦ b (y, z.2)) z.1 i)
      S := fun i ↦ by simpa only [spatialConvection_apply, Prod.mk.eta] using ha.inner (hgrad i)
  rw [show (fun z : Spacetime3 ↦
        spatialConvection (fun y ↦ a (y, z.2)) (fun y ↦ b (y, z.2)) z.1) =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm ∘ fun (z : Spacetime3) (i : Fin 3) ↦
        spatialConvection (fun y ↦ a (y, z.2)) (fun y ↦ b (y, z.2)) z.1 i from by ext z i; simp]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp_continuousOn
    (continuousOn_pi.mpr hcoord)

/-- Navier–Stokes vorticity time-derivative operator
$(\partial_t^{\mathrm{vort}}_\nu \tilde{u})(x, t) = \nu \Delta \omega_t(x) -
(\tilde{u}_t \cdot \nabla)\omega_t(x) + (\omega_t \cdot \nabla)\tilde{u}_t(x)$, where
$\tilde{u}_t(y) = \tilde{u}(y, t)$ and $\omega_t = \nabla \times \tilde{u}_t$. -/
@[expose] def vortDt (ν : ℝ) (ũ : Spacetime3 → Vec3) (z : Spacetime3) : Vec3 :=
  let ũ_z : Vec3 → Vec3 := fun y ↦ ũ (y, z.2)
  let ω_z : Vec3 → Vec3 := fun y ↦ vecCurl ũ_z y
  ν • Δ ω_z z.1 - spatialConvection ũ_z ω_z z.1 + spatialConvection ω_z ũ_z z.1

/-- Pointwise expansion of `vortDt`. -/
lemma vortDt_apply (ν : ℝ) (ũ : Spacetime3 → Vec3) (z : Spacetime3) :
    vortDt ν ũ z =
      ν • Δ (fun y ↦ vecCurl (fun y' ↦ ũ (y', z.2)) y) z.1 -
        spatialConvection (fun y ↦ ũ (y, z.2))
          (fun y ↦ vecCurl (fun y' ↦ ũ (y', z.2)) y) z.1 +
        spatialConvection (fun y ↦ vecCurl (fun y' ↦ ũ (y', z.2)) y)
          (fun y ↦ ũ (y, z.2)) z.1 :=
  rfl

/-- Joint spacetime continuity of `vortDt ν ũ` on $U \times I$ when $\tilde{u}(\cdot, t)$ is
$C^\infty$ on the open set $U$ for each $t \in I$ and $\tilde{u}$ together with its spatial
iterated derivatives of orders $1, 2, 3$ are jointly continuous on $U \times I$. -/
theorem continuousOn_vortDt (ν : ℝ) {U : Set Vec3} (hU : IsOpen U) {I : Set ℝ}
    {ũ : Spacetime3 → Vec3} (hũ_sp : ∀ t ∈ I, ContDiffOn ℝ ∞ (fun y ↦ ũ (y, t)) U)
    (hũ_d0 : ContinuousOn ũ (U ×ˢ I))
    (hũ_d1 : ContinuousOn
      (fun z : Spacetime3 ↦ iteratedFDeriv ℝ 1 (fun y ↦ ũ (y, z.2)) z.1) (U ×ˢ I))
    (hũ_d2 : ContinuousOn
      (fun z : Spacetime3 ↦ iteratedFDeriv ℝ 2 (fun y ↦ ũ (y, z.2)) z.1) (U ×ˢ I))
    (hũ_d3 : ContinuousOn
      (fun z : Spacetime3 ↦ iteratedFDeriv ℝ 3 (fun y ↦ ũ (y, z.2)) z.1) (U ×ˢ I)) :
    ContinuousOn (vortDt ν ũ) (U ×ˢ I) := by
  have hũ_diff : ∀ z ∈ U ×ˢ I, DifferentiableAt ℝ (fun y ↦ ũ (y, z.2)) z.1 :=
    fun z hz ↦ ((hũ_sp z.2 hz.2).contDiffAt (hU.mem_nhds hz.1)).differentiableAt (by simp)
  have hω_diff : ∀ z ∈ U ×ˢ I,
      DifferentiableAt ℝ (fun y ↦ vecCurl (fun y' ↦ ũ (y', z.2)) y) z.1 := fun z hz ↦
    (curlFDerivCLM.differentiableAt.comp z.1
      ((((hũ_sp z.2 hz.2).contDiffAt (hU.mem_nhds hz.1)).fderiv_right (m := ∞)
        (by simp)).differentiableAt (by simp))).congr_of_eventuallyEq
      (vecCurl_eventuallyEq_curlFDerivCLM hU hũ_sp hz)
  exact ((continuousOn_laplacian_vecCurl_spacetime hU hũ_sp hũ_d3).const_smul ν |>.sub
    (continuousOn_spatialConvection_of_fderiv
      (b := fun z : Spacetime3 ↦ vecCurl (fun y ↦ ũ (y, z.2)) z.1)
      hũ_d0 (continuousOn_vecCurl_fderiv_spacetime hU hũ_sp hũ_d2) hω_diff)).add
    (continuousOn_spatialConvection_of_fderiv
      (continuousOn_vecCurl_spacetime hU (fun t ht ↦ (hũ_sp t ht).of_le (by simp)) hũ_d1)
      (continuousOn_fderiv_spacetime hũ_d1) hũ_diff)

/-! ### 2. Open-set spatial integration by parts and curl identities -/

private lemma contDiff_mul_of_tsupport_subset_right {U : Set Vec3} (hU : IsOpen U)
    {f g : Vec3 → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiff ℝ ∞ g)
    (hg_sub : tsupport g ⊆ U) :
    ContDiff ℝ ∞ (fun y ↦ f y * g y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ U
  · exact (hf.contDiffAt (hU.mem_nhds hy)).mul hg.contDiffAt
  · have hg0 : g =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hy (hg_sub hm)
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (hg0.mono fun z (hz : g z = 0) ↦ by simp [hz])

private lemma hasCompactSupport_fderiv_single {g : Vec3 → ℝ} (hg_cs : HasCompactSupport g)
    (j : Fin 3) : HasCompactSupport (fun y ↦ fderiv ℝ g y (single j 1)) :=
  hg_cs.mono' fun y hy ↦ by_contra fun hn ↦ hy (by
    have h0 : g =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hn
    simp [h0.fderiv_eq])

private lemma tsupport_fderiv_single_subset {U : Set Vec3} {g : Vec3 → ℝ}
    (hg_sub : tsupport g ⊆ U) (j : Fin 3) :
    tsupport (fun y ↦ fderiv ℝ g y (single j 1)) ⊆ U :=
  (closure_minimal (fun y hy ↦ by
    rw [Function.mem_support] at hy; by_contra hn
    have h0 : g =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hn
    exact hy (by simp [h0.fderiv_eq])) (isClosed_tsupport g)).trans hg_sub

private lemma contDiffOn_fderiv_single {U : Set Vec3} (hU : IsOpen U) {f : Vec3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (j : Fin 3) :
    ContDiffOn ℝ ∞ (fun y ↦ fderiv ℝ f y (single j 1)) U := fun y hy ↦
  (((hf.contDiffAt (hU.mem_nhds hy)).fderiv_right (m := ∞)
    (by simp)).clm_apply contDiffAt_const).contDiffWithinAt

private lemma contDiff_fderiv_single {g : Vec3 → ℝ} (hg : ContDiff ℝ ∞ g) (j : Fin 3) :
    ContDiff ℝ ∞ (fun y ↦ fderiv ℝ g y (single j 1)) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma integrable_mul_of_tsupport_subset_right {U : Set Vec3} (hU : IsOpen U)
    {f g : Vec3 → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiff ℝ ∞ g)
    (hg_cs : HasCompactSupport g) (hg_sub : tsupport g ⊆ U) :
    Integrable (fun y ↦ f y * g y) volume :=
  (contDiff_mul_of_tsupport_subset_right hU hf hg hg_sub).continuous.integrable_of_hasCompactSupport
    hg_cs.mul_left

private lemma integrableOn_mul_fderiv_single_right {U : Set Vec3} (hU : IsOpen U)
    {f g : Vec3 → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiff ℝ ∞ g)
    (hg_cs : HasCompactSupport g) (hg_sub : tsupport g ⊆ U) (j : Fin 3) :
    IntegrableOn (fun y ↦ f y * fderiv ℝ g y (single j 1)) U volume :=
  (integrable_mul_of_tsupport_subset_right hU hf (contDiff_fderiv_single hg j)
    (hasCompactSupport_fderiv_single hg_cs j)
    (tsupport_fderiv_single_subset hg_sub j)).integrableOn

private lemma integrableOn_fderiv_single_mul_left {U : Set Vec3} (hU : IsOpen U)
    {f g : Vec3 → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiff ℝ ∞ g)
    (hg_cs : HasCompactSupport g) (hg_sub : tsupport g ⊆ U) (j : Fin 3) :
    IntegrableOn (fun y ↦ fderiv ℝ f y (single j 1) * g y) U volume :=
  (integrable_mul_of_tsupport_subset_right hU
    (contDiffOn_fderiv_single hU hf j) hg hg_cs hg_sub).integrableOn

/-- Spatial integration by parts $\int_U f(y) \partial_j g(y)\,dy = -\int_U \partial_j f(y)
g(y)\,dy$ on an open set $U \subseteq \mathbb{R}^3$ for $f \in C^\infty(U; \mathbb{R})$ and
$g \in C_c^\infty(\mathbb{R}^3; \mathbb{R})$ with $\mathrm{supp}(g) \subseteq U$. -/
theorem integral_fderiv_single_mul_on {U : Set Vec3} (hU : IsOpen U) {f g : Vec3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g)
    (hg_sub : tsupport g ⊆ U) (j : Fin 3) :
    ∫ y in U, f y * fderiv ℝ g y (single j 1) =
      -∫ y in U, fderiv ℝ f y (single j 1) * g y := by
  have hfg_cd := contDiff_mul_of_tsupport_subset_right hU hf hg hg_sub
  have hzero : ∫ y, lineDeriv ℝ (fun z ↦ f z * g z) y (single j 1) = 0 :=
    TestFunction.integral_lineDeriv_eq_zero
      (⟨fun y ↦ f y * g y, hfg_cd, hg_cs.mul_left, subset_univ _⟩ : 𝓓((⊤ : Opens Vec3), ℝ))
      (single j 1)
  let t1 : Vec3 → ℝ := fun y ↦ fderiv ℝ f y (single j 1) * g y
  let t2 : Vec3 → ℝ := fun y ↦ f y * fderiv ℝ g y (single j 1)
  have hpt : ∀ y : Vec3, lineDeriv ℝ (fun z ↦ f z * g z) y (single j 1) = t1 y + t2 y := fun y ↦ by
    by_cases hy : y ∈ U
    · rw [((hfg_cd.differentiable (by simp)) y).lineDeriv_eq_fderiv,
        fderiv_fun_mul ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
          ((hg.differentiable (by simp)) y)]
      simp [t1, t2]; ring
    · have hg0 : g =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hy (hg_sub hm)
      have hfg0 : (fun z ↦ f z * g z) =ᶠ[𝓝 y] 0 := hg0.mono fun z hz ↦ by simp [hz]
      rw [((hfg_cd.differentiable (by simp)) y).lineDeriv_eq_fderiv, hfg0.fderiv_eq]
      simp [t1, t2, hg0.eq_of_nhds, hg0.fderiv_eq]
  have hg'_sub := tsupport_fderiv_single_subset hg_sub j
  have ht1_int : Integrable t1 volume :=
    integrable_mul_of_tsupport_subset_right hU (contDiffOn_fderiv_single hU hf j) hg hg_cs hg_sub
  have ht2_int : Integrable t2 volume := integrable_mul_of_tsupport_subset_right hU hf
    (contDiff_fderiv_single hg j) (hasCompactSupport_fderiv_single hg_cs j) hg'_sub
  simp_rw [hpt] at hzero
  rw [integral_add ht1_int ht2_int] at hzero
  have ht1_U : ∫ y in U, t1 y = ∫ y, t1 y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      simp [t1, image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hg_sub hm)]
  have ht2_U : ∫ y in U, t2 y = ∫ y, t2 y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      have hg0 := image_eq_zero_of_notMem_tsupport (f := fun z ↦ fderiv ℝ g z (single j 1))
        fun hm ↦ hy (hg'_sub hm)
      simp [t2, hg0]
  rw [ht1_U, ht2_U]; linarith

private lemma integral_curl_inner_expand {U : Set Vec3} (hU : IsOpen U)
    {p : Vec3 → ℝ} {t : Fin 3 → Fin 3 → Fin 3 → Vec3 → ℝ}
    (ht : ∀ a b j : Fin 3, IntegrableOn (t a b j) U volume)
    (hpt : EqOn p (fun y ↦ ((t 0 2 1 y - t 0 1 2 y) + (t 1 0 2 y - t 1 2 0 y)) +
      (t 2 1 0 y - t 2 0 1 y)) U) :
    ∫ y in U, p y = (∫ y in U, t 0 2 1 y) - (∫ y in U, t 0 1 2 y) +
      ((∫ y in U, t 1 0 2 y) - (∫ y in U, t 1 2 0 y)) +
      ((∫ y in U, t 2 1 0 y) - (∫ y in U, t 2 0 1 y)) := by
  have h1 : IntegrableOn (fun y ↦ t 0 2 1 y - t 0 1 2 y) U volume := (ht 0 2 1).sub (ht 0 1 2)
  have h2 : IntegrableOn (fun y ↦ t 1 0 2 y - t 1 2 0 y) U volume := (ht 1 0 2).sub (ht 1 2 0)
  have h3 : IntegrableOn (fun y ↦ t 2 1 0 y - t 2 0 1 y) U volume := (ht 2 1 0).sub (ht 2 0 1)
  have h12 : IntegrableOn (fun y ↦ (t 0 2 1 y - t 0 1 2 y) + (t 1 0 2 y - t 1 2 0 y)) U volume :=
    h1.add h2
  rw [setIntegral_congr_fun hU.measurableSet hpt, integral_add h12 h3, integral_add h1 h2,
    integral_sub (ht 0 2 1) (ht 0 1 2), integral_sub (ht 1 0 2) (ht 1 2 0),
    integral_sub (ht 2 1 0) (ht 2 0 1)]

/-- Symmetry of the 3D curl under spatial inner products on an open set
$U \subseteq \mathbb{R}^3$. -/
theorem integral_inner_vecCurl_eq_on {U : Set Vec3} (hU : IsOpen U) {w F : Vec3 → Vec3}
    (hw : ContDiffOn ℝ ∞ w U) (hF : ContDiff ℝ ∞ F) (hF_cs : HasCompactSupport F)
    (hF_sub : tsupport F ⊆ U) :
    ∫ y in U, ⟪w y, vecCurl F y⟫ = ∫ y in U, ⟪vecCurl w y, F y⟫ := by
  have hwi : ∀ k : Fin 3, ContDiffOn ℝ ∞ (fun y ↦ w y k) U :=
    fun k ↦ (proj k : Vec3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hw
  have hFi : ∀ k : Fin 3, ContDiff ℝ ∞ (fun y ↦ F y k) :=
    fun k ↦ (proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hF
  have hFi_cs : ∀ k : Fin 3, HasCompactSupport (fun y ↦ F y k) :=
    fun k ↦ hF_cs.comp_left (g := fun v : Vec3 ↦ v k) rfl
  have hFi_sub : ∀ k : Fin 3, tsupport (fun y ↦ F y k) ⊆ U := fun k ↦
    (tsupport_comp_subset (f := F) (g := fun v : Vec3 ↦ v k) (by simp)).trans hF_sub
  have hint_l : ∀ a b j : Fin 3,
      IntegrableOn (fun y ↦ w y a * fderiv ℝ (fun z ↦ F z b) y (single j 1)) U volume :=
    fun a b j ↦ integrableOn_mul_fderiv_single_right hU (hwi a) (hFi b) (hFi_cs b) (hFi_sub b) j
  have hint_r : ∀ a b j : Fin 3,
      IntegrableOn (fun y ↦ fderiv ℝ (fun z ↦ w z b) y (single j 1) * F y a) U volume :=
    fun a b j ↦ integrableOn_fderiv_single_mul_left hU (hwi b) (hFi a) (hFi_cs a) (hFi_sub a) j
  let t : Fin 3 → Fin 3 → Fin 3 → Vec3 → ℝ :=
    fun a b j y ↦ w y a * fderiv ℝ (fun z ↦ F z b) y (single j 1)
  let s : Fin 3 → Fin 3 → Fin 3 → Vec3 → ℝ :=
    fun a b j y ↦ fderiv ℝ (fun z ↦ w z b) y (single j 1) * F y a
  have hlhs : ∫ y in U, ⟪w y, vecCurl F y⟫ =
      (∫ y in U, t 0 2 1 y) - (∫ y in U, t 0 1 2 y) +
      ((∫ y in U, t 1 0 2 y) - (∫ y in U, t 1 2 0 y)) +
      ((∫ y in U, t 2 1 0 y) - (∫ y in U, t 2 0 1 y)) := by
    refine integral_curl_inner_expand hU hint_l fun y _ ↦ ?_
    simp only [t]; rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, vecCurl_apply,
      curlIndexPair_zero, curlIndexPair_one, curlIndexPair_two]; ring
  have hrhs : ∫ y in U, ⟪vecCurl w y, F y⟫ =
      (∫ y in U, s 0 2 1 y) - (∫ y in U, s 0 1 2 y) +
      ((∫ y in U, s 1 0 2 y) - (∫ y in U, s 1 2 0 y)) +
      ((∫ y in U, s 2 1 0 y) - (∫ y in U, s 2 0 1 y)) := by
    refine integral_curl_inner_expand hU hint_r fun y _ ↦ ?_
    simp only [s]; rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, vecCurl_apply,
      curlIndexPair_zero, curlIndexPair_one, curlIndexPair_two]; ring
  rw [hlhs, hrhs]
  dsimp only [t, s]
  rw [integral_fderiv_single_mul_on hU (hwi 0) (hFi 2) (hFi_cs 2) (hFi_sub 2) 1,
    integral_fderiv_single_mul_on hU (hwi 0) (hFi 1) (hFi_cs 1) (hFi_sub 1) 2,
    integral_fderiv_single_mul_on hU (hwi 1) (hFi 0) (hFi_cs 0) (hFi_sub 0) 2,
    integral_fderiv_single_mul_on hU (hwi 1) (hFi 2) (hFi_cs 2) (hFi_sub 2) 0,
    integral_fderiv_single_mul_on hU (hwi 2) (hFi 1) (hFi_cs 1) (hFi_sub 1) 0,
    integral_fderiv_single_mul_on hU (hwi 2) (hFi 0) (hFi_cs 0) (hFi_sub 0) 1]
  ring

/-- Orthogonality $\int_U \langle \nabla P(y), G(y)\rangle\,dy = 0$ on an open set
$U \subseteq \mathbb{R}^3$ for $P \in C^\infty(U; \mathbb{R})$ and a compactly supported
divergence-free test field $G \in C_c^\infty(\mathbb{R}^3; \mathbb{R}^3)$ with
$\mathrm{supp}(G) \subseteq U$. -/
theorem integral_inner_grad_eq_zero_of_div_zero_on {U : Set Vec3} (hU : IsOpen U)
    {P : Vec3 → ℝ} (hP : ContDiffOn ℝ ∞ P U)
    {G : Vec3 → Vec3} (hG : ContDiff ℝ ∞ G) (hG_cs : HasCompactSupport G)
    (hG_sub : tsupport G ⊆ U) (hdiv : ∀ y ∈ U, spatialDiv G y = 0) :
    ∫ y in U, ⟪∇ P y, G y⟫ = 0 := by
  have hGi : ∀ i : Fin 3, ContDiff ℝ ∞ (fun y ↦ G y i) :=
    fun i ↦ (proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hG
  have hGi_cs : ∀ i : Fin 3, HasCompactSupport (fun y ↦ G y i) :=
    fun i ↦ hG_cs.comp_left (g := fun v : Vec3 ↦ v i) rfl
  have hGi_sub : ∀ i : Fin 3, tsupport (fun y ↦ G y i) ⊆ U := fun i ↦
    (tsupport_comp_subset (f := G) (g := fun v : Vec3 ↦ v i) (by simp)).trans hG_sub
  rw [(show (fun y : Vec3 ↦ ⟪∇ P y, G y⟫) = fun y ↦ ∑ i : Fin 3, fderiv ℝ P y (single i 1) * G y i
      from funext fun y ↦ by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [fderiv_coord_single, RCLike.inner_apply, conj_trivial, mul_comm]),
    integral_finsetSum Finset.univ fun i _ ↦
      integrableOn_fderiv_single_mul_left hU hP (hGi i) (hGi_cs i) (hGi_sub i) i,
    (show (∑ i : Fin 3, ∫ y in U, fderiv ℝ P y (single i 1) * G y i) =
      ∑ i : Fin 3, -∫ y in U, P y * fderiv ℝ (fun z ↦ G z i) y (single i 1) from
      Finset.sum_congr rfl fun i _ ↦ by
        linarith [integral_fderiv_single_mul_on hU hP (hGi i) (hGi_cs i) (hGi_sub i) i]),
    Finset.sum_neg_distrib, ← integral_finsetSum Finset.univ fun i _ ↦
      integrableOn_mul_fderiv_single_right hU hP (hGi i) (hGi_cs i) (hGi_sub i) i,
    setIntegral_congr_fun hU.measurableSet fun y hy ↦ by
      change (∑ i : Fin 3, P y * fderiv ℝ (fun z ↦ G z i) y (single i 1)) = 0
      rw [← Finset.mul_sum, ← spatialDiv_apply, hdiv y hy, mul_zero]]
  simp

private lemma fderiv_second_swap_at {f : Vec3 → ℝ} {x : Vec3} (hf : ContDiffAt ℝ 2 f x)
    (a b : Vec3) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y a) x b = fderiv ℝ (fun y ↦ fderiv ℝ f y b) x a := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hc (v : Vec3) :
      fderiv ℝ (fun y ↦ fderiv ℝ f y v) x =
        (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) x) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hfd.hasFDerivAt).fderiv
  rw [hc a, hc b, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq b a

private lemma fderiv_laplacian_comm {f : Vec3 → ℝ} (hf : ContDiff ℝ 3 f) (j : Fin 3) (x : Vec3) :
    Δ (fun y ↦ fderiv ℝ f y (single j 1)) x = fderiv ℝ (Δ f) x (single j 1) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have he : ∀ i : Fin 3, e i = single i (1 : ℝ) := fun i ↦ by simp [e]
  have hfd_f : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hfd_j' : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ fderiv ℝ f y (single j 1))) x :=
    ((hfd_f.clm_apply contDiff_const).fderiv_right (m := 1) le_rfl).differentiable
      one_ne_zero x
  have hL : Δ (fun y ↦ fderiv ℝ f y (single j 1)) x =
      ∑ i : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z (single j 1)) y
        (single i 1)) x (single i 1) := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e hfd_j']
    exact Finset.sum_congr rfl fun i _ ↦ by rw [he i]
  have hΔ : Δ f = fun y ↦ ∑ i : Fin 3,
      fderiv ℝ (fun z ↦ fderiv ℝ f z (single i 1)) y (single i 1) := funext fun y ↦ by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e (hfd_f.differentiable (by norm_num) y)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [he i]
  have hsum_diff : ∀ i ∈ Finset.univ, DifferentiableAt ℝ
      (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z (single i 1)) y (single i 1)) x := fun i _ ↦
    (((hfd_f.clm_apply contDiff_const).fderiv_right (m := 1) le_rfl).clm_apply
      contDiff_const).differentiable one_ne_zero x
  rw [hL, hΔ, fderiv_fun_sum hsum_diff, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z (single j 1)) y (single i 1)) =
      fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z (single i 1)) y (single j 1) from
    funext fun _ ↦ fderiv_second_swap_at ((hf.of_le (by norm_num)).contDiffAt) (single j 1)
      (single i 1)]
  exact fderiv_second_swap_at (hfd_f.clm_apply contDiff_const).contDiffAt (single j 1) (single i 1)

private lemma laplacian_sub {f g : Vec3 → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : Vec3) : Δ (f - g) x = Δ f x - Δ g x := by
  rw [TauCeti.laplacian_eq_traceL_iteratedFDeriv, TauCeti.laplacian_eq_traceL_iteratedFDeriv,
    TauCeti.laplacian_eq_traceL_iteratedFDeriv, iteratedFDeriv_sub hf hg]
  simp only [Pi.sub_apply, map_sub]

/-- Commutation of the vector Laplacian and 3D curl: $\Delta (\nabla \times F)(x) =
(\nabla \times \Delta F)(x)$ for every $F \in C^3(\mathbb{R}^3; \mathbb{R}^3)$. -/
theorem laplacian_vecCurl_eq {F : Vec3 → Vec3} (hF : ContDiff ℝ 3 F) (x : Vec3) :
    Δ (vecCurl F) x = vecCurl (Δ F) x := by
  have hFi : ∀ k : Fin 3, ContDiff ℝ 3 (fun y ↦ F y k) :=
    fun k ↦ (proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hF
  ext m
  rw [laplacian_coord_eq ((hF.vecCurl (by norm_num)).contDiffAt) m, vecCurl_apply]
  rcases hpair : curlIndexPair m with ⟨a, b⟩
  have heq : (fun y ↦ vecCurl F y m) =
      (fun y ↦ fderiv ℝ (fun z ↦ F z b) y (single a 1)) -
        (fun y ↦ fderiv ℝ (fun z ↦ F z a) y (single b 1)) := by
    ext y; simp [vecCurl_apply, hpair]
  rw [heq, laplacian_sub (((hFi b).fderiv_right (by norm_num)).clm_apply contDiff_const)
      (((hFi a).fderiv_right (by norm_num)).clm_apply contDiff_const) x,
    fderiv_laplacian_comm (hFi b) a x, fderiv_laplacian_comm (hFi a) b x,
    show (fun y ↦ Δ F y b) = Δ (fun y ↦ F y b) from
      funext fun y ↦ laplacian_coord_eq (hF.of_le (by norm_num) |>.contDiffAt) b,
    show (fun y ↦ Δ F y a) = Δ (fun y ↦ F y a) from
      funext fun y ↦ laplacian_coord_eq (hF.of_le (by norm_num) |>.contDiffAt) a]

/-- Symmetry of the vector Laplacian under spatial inner products on an open set
$U \subseteq \mathbb{R}^3$. -/
theorem integral_inner_laplacian_eq_on {U : Set Vec3} (hU : IsOpen U) {V F : Vec3 → Vec3}
    (hV : ContDiffOn ℝ ∞ V U) (hF : ContDiff ℝ ∞ F) (hF_cs : HasCompactSupport F)
    (hF_sub : tsupport F ⊆ U) :
    ∫ y in U, ⟪V y, Δ F y⟫ = ∫ y in U, ⟪Δ V y, F y⟫ := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have he : ∀ i : Fin 3, e i = single i (1 : ℝ) := fun i ↦ by simp [e]
  have hVi (k : Fin 3) : ContDiffOn ℝ ∞ (fun y ↦ V y k) U :=
    (proj k : Vec3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hV
  have hFi (k : Fin 3) : ContDiff ℝ ∞ (fun y ↦ F y k) :=
    (proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hF
  have hFi_cs (k : Fin 3) : HasCompactSupport (fun y ↦ F y k) :=
    hF_cs.comp_left (g := fun v : Vec3 ↦ v k) rfl
  have hFi_sub (k : Fin 3) : tsupport (fun y ↦ F y k) ⊆ U :=
    (tsupport_comp_subset (f := F) (g := fun v : Vec3 ↦ v k) (by simp)).trans hF_sub
  have hdFi (k i : Fin 3) := contDiff_fderiv_single (hFi k) i
  have hdFi_cs (k i : Fin 3) := hasCompactSupport_fderiv_single (hFi_cs k) i
  have hdFi_sub (k i : Fin 3) := tsupport_fderiv_single_subset (hFi_sub k) i
  have hdVi (k i : Fin 3) := contDiffOn_fderiv_single hU (hVi k) i
  have hΔF_eq : ∀ y : Vec3, ⟪V y, Δ F y⟫ = ∑ k : Fin 3, ∑ i : Fin 3,
      V y k * fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ F w k) z (single i 1)) y (single i 1) := by
    intro y; rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfk_diff := ((hFi k).fderiv_right (m := ∞) (by simp)).differentiable (by simp) y
    rw [RCLike.inner_apply, conj_trivial,
      laplacian_coord_eq ((hF.of_le (by norm_num)).contDiffAt) k,
      TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e hfk_diff, mul_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [he i]
  have hΔV_eq : EqOn (fun y ↦ ⟪Δ V y, F y⟫) (fun y ↦ ∑ k : Fin 3, ∑ i : Fin 3,
      fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ V w k) z (single i 1)) y (single i 1) * F y k) U := by
    intro y hy; dsimp only
    have hVy := hV.contDiffAt (hU.mem_nhds hy)
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hVky : ContDiffAt ℝ ∞ (fun w ↦ V w k) y :=
      (proj k : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp y hVy
    have hfd_diff := (hVky.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    rw [RCLike.inner_apply, conj_trivial, laplacian_coord_eq (hVy.of_le (by simp)) k,
      TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e hfd_diff, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [he i, mul_comm]
  have hint_li : ∀ k i : Fin 3, IntegrableOn (fun y ↦
      V y k * fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ F w k) z (single i 1)) y (single i 1))
      U volume := fun k i ↦
    integrableOn_mul_fderiv_single_right hU (hVi k) (hdFi k i) (hdFi_cs k i) (hdFi_sub k i) i
  have hint_ri : ∀ k i : Fin 3, IntegrableOn (fun y ↦
      fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ V w k) z (single i 1)) y (single i 1) * F y k)
      U volume := fun k i ↦
    integrableOn_fderiv_single_mul_left hU (hdVi k i) (hFi k) (hFi_cs k) (hFi_sub k) i
  rw [setIntegral_congr_fun hU.measurableSet fun y _ ↦ hΔF_eq y,
    setIntegral_congr_fun hU.measurableSet hΔV_eq,
    integral_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun i _ ↦ hint_li k i,
    integral_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun i _ ↦ hint_ri k i]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_li k i,
    integral_finsetSum Finset.univ fun i _ ↦ hint_ri k i]
  exact Finset.sum_congr rfl fun i _ ↦ by
    linarith [integral_fderiv_single_mul_on hU (hVi k) (hdFi k i) (hdFi_cs k i) (hdFi_sub k i) i,
      integral_fderiv_single_mul_on hU (hdVi k i) (hFi k) (hFi_cs k) (hFi_sub k) i]

private lemma contDiffOn_vecCurl_open {U : Set Vec3} (hU : IsOpen U) {w : Vec3 → Vec3}
    (hw : ContDiffOn ℝ ∞ w U) :
    ContDiffOn ℝ ∞ (vecCurl w) U := fun x hx ↦ by
  have hev : vecCurl w =ᶠ[𝓝 x] curlFDerivCLM ∘ fderiv ℝ w := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (curlFDerivCLM_fderiv ((hw.contDiffAt (hU.mem_nhds hy)).differentiableAt
      (by simp))).symm
  have hfd : ContDiffAt ℝ ∞ (curlFDerivCLM ∘ fderiv ℝ w) x :=
    curlFDerivCLM.contDiff.contDiffAt.comp x
      ((hw.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := ∞) (by simp))
  exact (hfd.congr_of_eventuallyEq hev).contDiffWithinAt

private lemma spatialConvection_coord_eq_sum (w : Vec3 → Vec3) (k : Fin 3) :
    (fun z ↦ spatialConvection w w z k) =
      fun z ↦ ∑ j : Fin 3, w z j * fderiv ℝ (fun x ↦ w x k) z (single j 1) := by
  ext z
  rw [spatialConvection_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, ← fderiv_coord_single]
  ring

/-- Curl of the self-convection term $\nabla \times ((w \cdot \nabla) w) =
(w \cdot \nabla)(\nabla \times w) - ((\nabla \times w) \cdot \nabla) w$ for a smooth
divergence-free field $w$ on an open set $U \subseteq \mathbb{R}^3$. -/
theorem vecCurl_spatialConvection_self_on {U : Set Vec3} (hU : IsOpen U) {w : Vec3 → Vec3}
    (hw : ContDiffOn ℝ ∞ w U) (hdiv : ∀ y ∈ U, spatialDiv w y = 0) {y : Vec3} (hy : y ∈ U) :
    vecCurl (spatialConvection w w) y =
      spatialConvection w (vecCurl w) y - spatialConvection (vecCurl w) w y := by
  have hwy : ContDiffAt ℝ ∞ w y := hw.contDiffAt (hU.mem_nhds hy)
  have hwi : ∀ k : Fin 3, ContDiffAt ℝ ∞ (fun z ↦ w z k) y :=
    fun k ↦ (proj k : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp y hwy
  have hdwi : ∀ k j : Fin 3,
      ContDiffAt ℝ ∞ (fun z ↦ fderiv ℝ (fun x ↦ w x k) z (single j 1)) y := fun k j ↦
    ((hwi k).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hconv_deriv : ∀ k a : Fin 3,
      fderiv ℝ (fun z ↦ spatialConvection w w z k) y (single a 1) =
        ∑ j : Fin 3,
          (fderiv ℝ (fun z ↦ w z j) y (single a 1) * fderiv ℝ (fun x ↦ w x k) y (single j 1) +
           w y j * fderiv ℝ (fun z ↦ fderiv ℝ (fun x ↦ w x k) z (single j 1)) y (single a 1)) := by
    intro k a
    have hdiff_t : ∀ j ∈ Finset.univ, DifferentiableAt ℝ
        (fun z ↦ w z j * fderiv ℝ (fun x ↦ w x k) z (single j 1)) y := fun j _ ↦
      ((hwi j).differentiableAt (by simp)).mul ((hdwi k j).differentiableAt (by simp))
    rw [spatialConvection_coord_eq_sum w k, fderiv_fun_sum hdiff_t, sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [fderiv_fun_mul ((hwi j).differentiableAt (by simp))
        ((hdwi k j).differentiableAt (by simp))]; simp [smul_eq_mul]; ring
  have hswap : ∀ k a j : Fin 3,
      fderiv ℝ (fun z ↦ fderiv ℝ (fun x ↦ w x k) z (single j 1)) y (single a 1) =
        fderiv ℝ (fun z ↦ fderiv ℝ (fun x ↦ w x k) z (single a 1)) y (single j 1) :=
    fun k a j ↦ fderiv_second_swap_at ((hwi k).of_le (by simp)) (single j 1) (single a 1)
  have hcurl_deriv : ∀ k j : Fin 3,
      fderiv ℝ (fun z ↦ vecCurl w z k) y (single j 1) =
        fderiv ℝ (fun z ↦ fderiv ℝ (fun x ↦ w x (curlIndexPair k).2) z
            (single (curlIndexPair k).1 1)) y (single j 1) -
          fderiv ℝ (fun z ↦ fderiv ℝ (fun x ↦ w x (curlIndexPair k).1) z
            (single (curlIndexPair k).2 1)) y (single j 1) := fun k j ↦ by
    rw [show (fun z ↦ vecCurl w z k) =
        fun z ↦ fderiv ℝ (fun x ↦ w x (curlIndexPair k).2) z (single (curlIndexPair k).1 1) -
          fderiv ℝ (fun x ↦ w x (curlIndexPair k).1) z (single (curlIndexPair k).2 1) from
        funext fun z ↦ by simp [vecCurl_apply],
      fderiv_fun_sub ((hdwi _ _).differentiableAt (by simp))
        ((hdwi _ _).differentiableAt (by simp)), sub_apply]
  have hdiv_y := hdiv y hy
  rw [spatialDiv_apply, Fin.sum_univ_three] at hdiv_y
  have hbranch : ∀ (a b c : Fin 3), curlIndexPair c = (b, a) →
      fderiv ℝ (fun x ↦ w x c) y (single c 1) =
        -(fderiv ℝ (fun x ↦ w x a) y (single a 1) + fderiv ℝ (fun x ↦ w x b) y (single b 1)) →
      vecCurl (spatialConvection w w) y c =
        spatialConvection w (vecCurl w) y c - spatialConvection (vecCurl w) w y c := by
    intro a b c hp hdc
    rw [vecCurl_apply, hp, hconv_deriv a b, hconv_deriv b a, spatialConvection_apply,
      spatialConvection_apply, PiLp.inner_apply, PiLp.inner_apply]
    simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, ← fderiv_coord_single]
    rw [hcurl_deriv c 0, hcurl_deriv c 1, hcurl_deriv c 2, hp]
    simp only [vecCurl_apply, curlIndexPair_zero, curlIndexPair_one, curlIndexPair_two]
    rw [hswap a b 0, hswap a b 1, hswap a b 2, hswap b a 0, hswap b a 1, hswap b a 2]
    rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
      simp only [curlIndexPair_zero, curlIndexPair_one, curlIndexPair_two,
        Prod.mk.injEq] at hp <;> obtain ⟨rfl, rfl⟩ := hp <;> rw [hdc] <;> ring
  ext m; fin_cases m
  · exact hbranch 2 1 0 rfl (by linarith)
  · exact hbranch 0 2 1 rfl (by linarith)
  · exact hbranch 1 0 2 rfl (by linarith)

private lemma tsupport_vecCurl_subset (Φ : Vec3 → Vec3) : tsupport (vecCurl Φ) ⊆ tsupport Φ :=
  closure_minimal (fun x hx ↦ by
    rw [Function.mem_support] at hx
    by_contra hn
    exact hx (vecCurl_of_notMem_tsupport hn)) (isClosed_tsupport Φ)

/-- Integration by parts on an open set $U \subseteq \mathbb{R}^3$ for the convective pairing
against a curl test field $\nabla \times \Phi$ when $w \in C^\infty(U; \mathbb{R}^3)$ is
divergence-free on $U$. -/
theorem integral_convPairing_vecCurl_eq_on {U : Set Vec3} (hU : IsOpen U) {w : Vec3 → Vec3}
    (hw : ContDiffOn ℝ ∞ w U) (hdiv : ∀ y ∈ U, spatialDiv w y = 0)
    {Φ : Vec3 → Vec3} (hΦ : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ)
    (hΦ_sub : tsupport Φ ⊆ U) :
    -∫ y in U,
        convPairing (w y) (fun i j ↦ ∇ (fun z ↦ vecCurl Φ z i) y j) =
      ∫ y in U,
        ⟪spatialConvection w (vecCurl w) y - spatialConvection (vecCurl w) w y, Φ y⟫ := by
  let G : Vec3 → Vec3 := vecCurl Φ
  have hG_cd : ContDiff ℝ ∞ G := hΦ.vecCurl (by simp)
  have hG_cs : HasCompactSupport G := hΦ_cs.vecCurl
  have hG_sub : tsupport G ⊆ U := (tsupport_vecCurl_subset Φ).trans hΦ_sub
  have hGi : ∀ i : Fin 3, ContDiff ℝ ∞ (fun y ↦ G y i) :=
    fun i ↦ (proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hG_cd
  have hGi_cs : ∀ i : Fin 3, HasCompactSupport (fun y ↦ G y i) :=
    fun i ↦ hG_cs.comp_left (g := fun v : Vec3 ↦ v i) rfl
  have hGi_sub : ∀ i : Fin 3, tsupport (fun y ↦ G y i) ⊆ U := fun i ↦
    (tsupport_comp_subset (f := G) (g := fun v : Vec3 ↦ v i) (by simp)).trans hG_sub
  have hwi : ∀ k : Fin 3, ContDiffOn ℝ ∞ (fun y ↦ w y k) U :=
    fun k ↦ (proj k : Vec3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hw
  have hww_cd : ∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun y ↦ w y i * w y j) U :=
    fun i j ↦ (hwi i).mul (hwi j)
  have hint_ij : ∀ i j : Fin 3,
      IntegrableOn (fun y ↦ w y i * w y j * fderiv ℝ (fun z ↦ G z i) y (single j 1))
        U volume := fun i j ↦
    integrableOn_mul_fderiv_single_right hU (hww_cd i j) (hGi i) (hGi_cs i) (hGi_sub i) j
  have hint_rhs_ij : ∀ i j : Fin 3,
      IntegrableOn (fun y ↦ fderiv ℝ (fun z ↦ w z i * w z j) y (single j 1) * G y i)
        U volume := fun i j ↦
    integrableOn_fderiv_single_mul_left hU (hww_cd i j) (hGi i) (hGi_cs i) (hGi_sub i) j
  have hstep1 :
      -∫ y in U, convPairing (w y) (fun i j ↦ ∇ (fun z ↦ G z i) y j) =
        ∫ y in U, ⟪spatialConvection w w y, G y⟫ := by
    rw [show (fun y ↦ convPairing (w y) (fun i j ↦ ∇ (fun z ↦ G z i) y j)) =
          fun y ↦ ∑ i : Fin 3, ∑ j : Fin 3,
            w y i * w y j * fderiv ℝ (fun z ↦ G z i) y (single j 1) from
        funext fun y ↦ by simp [convPairing_apply, fderiv_coord_single],
      integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
        hint_ij i j]
    simp_rw [fun i ↦ integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    rw [← Finset.sum_neg_distrib, show
        (∑ i : Fin 3, -(∑ j : Fin 3,
          ∫ y in U, w y i * w y j * fderiv ℝ (fun z ↦ G z i) y (single j 1))) =
          ∑ i : Fin 3, ∑ j : Fin 3,
            ∫ y in U, fderiv ℝ (fun z ↦ w z i * w z j) y (single j 1) * G y i from
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [integral_fderiv_single_mul_on hU (hww_cd i j) (hGi i) (hGi_cs i) (hGi_sub i) j,
              neg_neg]]
    simp_rw [← fun i ↦ integral_finsetSum Finset.univ fun j _ ↦ hint_rhs_ij i j]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      hint_rhs_ij i j]
    refine setIntegral_congr_fun hU.measurableSet fun y hy ↦ ?_
    have hwy : ContDiffAt ℝ ∞ w y := hw.contDiffAt (hU.mem_nhds hy)
    have hw_diff : ∀ k : Fin 3, DifferentiableAt ℝ (fun z ↦ w z k) y := fun k ↦
      ((proj k : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp y hwy).differentiableAt (by simp)
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hprod_j : ∀ j : Fin 3,
        fderiv ℝ (fun z ↦ w z i * w z j) y (single j 1) =
          fderiv ℝ (fun z ↦ w z i) y (single j 1) * w y j +
            w y i * fderiv ℝ (fun z ↦ w z j) y (single j 1) := fun j ↦ by
      rw [fderiv_fun_mul (hw_diff i) (hw_diff j)]; simp [smul_eq_mul]; ring
    simp_rw [hprod_j, add_mul, Finset.sum_add_distrib]
    have hdiv0 : ∑ j : Fin 3, w y i * fderiv ℝ (fun z ↦ w z j) y (single j 1) * G y i = 0 := by
      have heq : (∑ j : Fin 3, w y i * fderiv ℝ (fun z ↦ w z j) y (single j 1) * G y i) =
          w y i * (∑ j : Fin 3, fderiv ℝ (fun z ↦ w z j) y (single j 1)) * G y i := by
        simp only [Finset.sum_mul, Finset.mul_sum]
      rw [heq, ← spatialDiv_apply, hdiv y hy, mul_zero, zero_mul]
    rw [hdiv0, add_zero, RCLike.inner_apply, conj_trivial, spatialConvection_apply,
      PiLp.inner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [RCLike.inner_apply, conj_trivial, ← fderiv_coord_single]; ring
  have hsc_cd : ContDiffOn ℝ ∞ (spatialConvection w w) U := fun y hy ↦ by
    have hwy : ContDiffAt ℝ ∞ w y := hw.contDiffAt (hU.mem_nhds hy)
    have hwi_at : ∀ k : Fin 3, ContDiffAt ℝ ∞ (fun z ↦ w z k) y :=
      fun k ↦ (proj k : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp y hwy
    have hcomp_cd : ∀ k : Fin 3, ContDiffAt ℝ ∞ (fun z ↦ spatialConvection w w z k) y := fun k ↦ by
      rw [spatialConvection_coord_eq_sum w k]
      exact ContDiffAt.sum fun j _ ↦ (hwi_at j).mul
        (((hwi_at k).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
    rw [show spatialConvection w w =
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm ∘
          fun z k ↦ spatialConvection w w z k from funext fun z ↦ by ext k; simp]
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.contDiffAt.comp y
      (contDiffAt_pi.mpr hcomp_cd)).contDiffWithinAt
  rw [hstep1, integral_inner_vecCurl_eq_on hU hsc_cd hΦ hΦ_cs hΦ_sub]
  exact setIntegral_congr_fun hU.measurableSet fun y hy ↦ by
    rw [vecCurl_spatialConvection_self_on hU hw hdiv hy]

/-! ### 3. Weak-form temporal vorticity evolution -/

private lemma laplacian_zero_at {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (y : Vec3) :
    Δ (0 : Vec3 → F) y = 0 := by
  simpa using laplacian_smul (0 : ℝ) (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : Vec3 ↦ (0 : F)) y)

private lemma tsupport_laplacian_subset {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Vec3 → F) : tsupport (Δ f) ⊆ tsupport f :=
  closure_minimal (fun y hy ↦ by
    rw [Function.mem_support] at hy; by_contra hn
    exact hy ((laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.mp hn)).eq_of_nhds.trans
      (laplacian_zero_at y))) (isClosed_tsupport f)

private lemma continuousOn_sum3 {α : Type} [TopologicalSpace α] {s : Set α}
    {f : Fin 3 → α → ℝ} (hf : ∀ i, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i : Fin 3, f i x) s :=
  ContinuousOn.congr (((hf 0).add (hf 1)).add (hf 2)) fun x _ ↦ by
    simp [Fin.sum_univ_three, add_assoc]

private lemma integral_vortDt_slice_eq
    (ν : ℝ) {U : Set Vec3} (hU : IsOpen U) {c t : ℝ}
    {ũ : Spacetime3 → Vec3} {P : Spacetime3 → ℝ}
    (hũ_sp : ∀ s ∈ Icc c t, ContDiffOn ℝ ∞ (fun y ↦ ũ (y, s)) U)
    (hũ_d0 : ContinuousOn ũ (U ×ˢ Icc c t))
    (hũ_d3 : ContinuousOn
      (fun z : Spacetime3 ↦ iteratedFDeriv ℝ 3 (fun y ↦ ũ (y, z.2)) z.1) (U ×ˢ Icc c t))
    (hũ_div : ∀ s ∈ Icc c t, ∀ y ∈ U, spatialDiv (fun x ↦ ũ (x, s)) y = 0)
    (hP_sp : ∀ s ∈ Icc c t, ContDiffOn ℝ ∞ (fun y ↦ P (y, s)) U)
    (hvdt_sp : ContinuousOn (vortDt ν ũ) (U ×ˢ Icc c t))
    {Φ : Vec3 → Vec3} (hΦ : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ)
    (hΦ_sub : tsupport Φ ⊆ U) (b : ℝ → ℝ) {s : ℝ} (hs_oo : s ∈ Ioo c t) :
    (∫ y in U,
        (-⟪ũ (y, s) + ∇ (fun x ↦ P (x, s)) y,
            deriv b s • vecCurl Φ y + (ν * b s) • Δ (vecCurl Φ) y⟫ -
          b s * convPairing (ũ (y, s)) (fun i j ↦ ∇ (fun x ↦ vecCurl Φ x i) y j))) =
      -(deriv b s * ∫ y in U, ⟪vecCurl (fun x ↦ ũ (x, s)) y, Φ y⟫) -
        b s * ∫ y in U, ⟪vortDt ν ũ (y, s), Φ y⟫ := by
  let G : Vec3 → Vec3 := vecCurl Φ
  have hG_cd : ContDiff ℝ ∞ G := hΦ.vecCurl (by simp)
  have hG_sub : tsupport G ⊆ U := (tsupport_vecCurl_subset Φ).trans hΦ_sub
  have hG_cs : HasCompactSupport G := hΦ_cs.vecCurl
  have hΔG_cd : ContDiff ℝ ∞ (Δ G) := hG_cd.laplacian (by simp)
  have hΔΦ_cd : ContDiff ℝ ∞ (Δ Φ) := hΦ.laplacian (by simp)
  have hΔΦ_cs : HasCompactSupport (Δ Φ) := HasCompactSupport.of_support_subset_isCompact
    hΦ_cs.isCompact ((subset_tsupport _).trans (tsupport_laplacian_subset Φ))
  have hΔG_eq : Δ G = vecCurl (Δ Φ) := funext fun y ↦ laplacian_vecCurl_eq (hΦ.of_le (by simp)) y
  have hΔG_cs : HasCompactSupport (Δ G) := hΔG_eq ▸ hΔΦ_cs.vecCurl
  let K : Set Vec3 := tsupport Φ
  have hs_cc : s ∈ Icc c t := Ioo_subset_Icc_self hs_oo
  have hũ_s := hũ_sp s hs_cc
  have hP_s := hP_sp s hs_cc
  have hint_G : ∀ {f : Vec3 → ℝ}, ContinuousOn f U →
      (∀ y ∈ U, y ∉ tsupport G → f y = 0) → IntegrableOn f U volume := fun {_} hf hf0 ↦
    PaperLib.MeasureTheory.integrableOn_of_zero_compl hU.measurableSet
      hG_cs.isCompact.measurableSet hG_sub
      ((hf.mono hG_sub).integrableOn_compact hG_cs.isCompact) hf0
  let w : Vec3 → Vec3 := fun y ↦ ũ (y, s)
  let ω_s : Vec3 → Vec3 := vecCurl w
  have hw_c : ContinuousOn w U := hũ_d0.comp
    (continuous_id.prodMk continuous_const).continuousOn fun y hy ↦ ⟨hy, hs_cc⟩
  have hP_g_c : ContinuousOn (fun y ↦ ∇ (fun x ↦ P (x, s)) y) U := fun y hy ↦
    ((InnerProductSpace.toDual ℝ Vec3).symm.continuousAt.comp
      (((hP_s.contDiffAt (hU.mem_nhds hy)).fderiv_right
        (m := ∞) (by simp)).continuousAt)).continuousWithinAt
  have hG_not : ∀ y, y ∉ tsupport G → G y = 0 := fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy
  have hΔG_not : ∀ y, y ∉ tsupport G → Δ G y = 0 := fun y hy ↦
    (laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.mp hy)).eq_of_nhds.trans
      (laplacian_zero_at y)
  let q1 : Vec3 → ℝ := fun y ↦ ⟪w y, G y⟫
  let q2 : Vec3 → ℝ := fun y ↦ ⟪w y, Δ G y⟫
  let q3 : Vec3 → ℝ := fun y ↦ ⟪∇ (fun x ↦ P (x, s)) y, G y⟫
  let q4 : Vec3 → ℝ := fun y ↦ ⟪∇ (fun x ↦ P (x, s)) y, Δ G y⟫
  let q5 : Vec3 → ℝ := fun y ↦ convPairing (w y) (fun i j ↦ ∇ (fun x ↦ G x i) y j)
  have hq1 : IntegrableOn q1 U volume :=
    hint_G (hw_c.inner hG_cd.continuous.continuousOn) fun y _ hy ↦ by simp [q1, hG_not y hy]
  have hq2 : IntegrableOn q2 U volume :=
    hint_G (hw_c.inner hΔG_cd.continuous.continuousOn) fun y _ hy ↦ by simp [q2, hΔG_not y hy]
  have hq3 : IntegrableOn q3 U volume :=
    hint_G (hP_g_c.inner hG_cd.continuous.continuousOn) fun y _ hy ↦ by simp [q3, hG_not y hy]
  have hq4 : IntegrableOn q4 U volume :=
    hint_G (hP_g_c.inner hΔG_cd.continuous.continuousOn) fun y _ hy ↦ by simp [q4, hΔG_not y hy]
  have hq5 : IntegrableOn q5 U volume := hint_G (by
      simp only [q5, convPairing_apply]
      refine continuousOn_sum3 fun i ↦ continuousOn_sum3 fun j ↦ ?_
      have hg : Continuous (fun y ↦ (∇ (fun x ↦ (G x).ofLp i) y).ofLp j) :=
        (proj j : Vec3 →L[ℝ] ℝ).continuous.comp
          ((InnerProductSpace.toDual ℝ Vec3).symm.continuous.comp
            (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hG_cd).fderiv_right (m := ∞) (by simp)
              ).continuous)
      exact (((proj i : Vec3 →L[ℝ] ℝ).continuous.comp_continuousOn hw_c).mul
        ((proj j : Vec3 →L[ℝ] ℝ).continuous.comp_continuousOn hw_c)).mul hg.continuousOn)
    fun y _ hy ↦ by
      have hvg : ∀ i j, ∇ (fun x ↦ G x i) y j = 0 := fun i j ↦ by
        have h0 : (fun x ↦ G x i) =ᶠ[𝓝 y] 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp hy).mono fun x hx ↦ by simp [hx]
        simp [gradient, h0.fderiv_eq]
      simp [q5, convPairing_apply, hvg]
  have hF_split : EqOn
      (fun y ↦ -⟪ũ (y, s) + ∇ (fun x ↦ P (x, s)) y,
          deriv b s • G y + (ν * b s) • Δ G y⟫ -
        b s * convPairing (ũ (y, s)) (fun i j ↦ ∇ (fun x ↦ G x i) y j))
      (fun y ↦ (-(deriv b s * q1 y) - (ν * b s) * q2 y) +
        (-(deriv b s * q3 y) - (ν * b s) * q4 y) - b s * q5 y) U := fun y _ ↦ by
    simp only [q1, q2, q3, q4, q5, w, inner_add_left, inner_add_right, inner_smul_right]; ring
  rw [setIntegral_congr_fun hU.measurableSet hF_split]
  have hi12 : IntegrableOn (fun y ↦ -(deriv b s * q1 y) - (ν * b s) * q2 y) U volume :=
    (hq1.const_mul _).neg.sub (hq2.const_mul _)
  have hi34 : IntegrableOn (fun y ↦ -(deriv b s * q3 y) - (ν * b s) * q4 y) U volume :=
    (hq3.const_mul _).neg.sub (hq4.const_mul _)
  have hi1234 : IntegrableOn (fun y ↦ -(deriv b s * q1 y) - (ν * b s) * q2 y +
      (-(deriv b s * q3 y) - (ν * b s) * q4 y)) U volume := hi12.add hi34
  have hi1n : IntegrableOn (fun y ↦ -(deriv b s * q1 y)) U volume := (hq1.const_mul _).neg
  have hi3n : IntegrableOn (fun y ↦ -(deriv b s * q3 y)) U volume := (hq3.const_mul _).neg
  rw [integral_sub hi1234 (hq5.const_mul _), integral_add hi12 hi34,
    integral_sub hi1n (hq2.const_mul _), integral_sub hi3n (hq4.const_mul _),
    integral_neg, integral_neg, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul]
  have hq2_eq : ∫ y in U, q2 y = ∫ y in U, ⟪Δ ω_s y, Φ y⟫ := by
    rw [setIntegral_congr_fun hU.measurableSet (fun y _ ↦ by simp [q2, hΔG_eq] :
        EqOn q2 (fun y ↦ ⟪w y, vecCurl (Δ Φ) y⟫) U),
      integral_inner_vecCurl_eq_on hU hũ_s hΔΦ_cd hΔΦ_cs
        ((tsupport_laplacian_subset Φ).trans hΦ_sub),
      integral_inner_laplacian_eq_on hU (contDiffOn_vecCurl_open hU hũ_s) hΦ hΦ_cs hΦ_sub]
  have h2_c : ContinuousOn (fun y ↦ Δ ω_s y) K :=
    ((continuousOn_laplacian_vecCurl_spacetime hU hũ_sp hũ_d3).comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun y hy ↦ ⟨hΦ_sub hy, hs_cc⟩).congr fun _ _ ↦ rfl
  have hint_K : ∀ {f : Vec3 → Vec3}, ContinuousOn f K →
      IntegrableOn (fun y ↦ ⟪f y, Φ y⟫) U volume := fun {_} hf ↦
    PaperLib.MeasureTheory.integrableOn_of_zero_compl hU.measurableSet hΦ_cs.isCompact.measurableSet
      hΦ_sub ((hf.inner hΦ.continuous.continuousOn).integrableOn_compact hΦ_cs.isCompact)
      fun y _ hyK ↦ by simp [image_eq_zero_of_notMem_tsupport hyK]
  have hint_Δ : IntegrableOn (fun y ↦ ⟪ν • Δ ω_s y, Φ y⟫) U volume := hint_K (h2_c.const_smul ν)
  have hint_conv : IntegrableOn
      (fun y ↦ ⟪spatialConvection w ω_s y - spatialConvection ω_s w y, Φ y⟫) U volume :=
    hint_K (((h2_c.const_smul ν).sub (hvdt_sp.comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun y hy ↦ ⟨hΦ_sub hy, hs_cc⟩)).congr fun y _ ↦ by
        change spatialConvection w ω_s y - spatialConvection ω_s w y =
          ν • Δ ω_s y - (ν • Δ ω_s y - spatialConvection w ω_s y + spatialConvection ω_s w y)
        abel)
  have hh_s : (∫ y in U, ⟪vortDt ν ũ (y, s), Φ y⟫) = (∫ y in U, ⟪ν • Δ ω_s y, Φ y⟫) -
      ∫ y in U, ⟪spatialConvection w ω_s y - spatialConvection ω_s w y, Φ y⟫ := by
    rw [← integral_sub hint_Δ hint_conv]
    refine setIntegral_congr_fun hU.measurableSet fun y _ ↦ ?_
    rw [← inner_sub_left]; congr 1
    change ν • Δ ω_s y - spatialConvection w ω_s y + spatialConvection ω_s w y =
      ν • Δ ω_s y - (spatialConvection w ω_s y - spatialConvection ω_s w y)
    abel
  rw [integral_inner_grad_eq_zero_of_div_zero_on hU hP_s hG_cd hG_cs hG_sub
      (fun y _ ↦ spatialDiv_vecCurl_eq_zero (hΦ.of_le (by simp)) y),
    integral_inner_grad_eq_zero_of_div_zero_on hU hP_s hΔG_cd hΔG_cs
      ((tsupport_laplacian_subset G).trans hG_sub)
      (fun y _ ↦ by rw [hΔG_eq]; exact spatialDiv_vecCurl_eq_zero (hΔΦ_cd.of_le (by simp)) y),
    integral_inner_vecCurl_eq_on hU hũ_s hΦ hΦ_cs hΦ_sub,
    neg_eq_iff_eq_neg.mp (integral_convPairing_vecCurl_eq_on hU hũ_s (hũ_div s hs_cc)
      hΦ hΦ_cs hΦ_sub),
    hh_s, ← (show ν * ∫ y in U, q2 y = ∫ y in U, ⟪ν • Δ ω_s y, Φ y⟫ by
      rw [hq2_eq, ← integral_const_mul]
      exact setIntegral_congr_fun hU.measurableSet fun y _ ↦ by rw [real_inner_smul_left])]
  ring

/-- Weak-form temporal vorticity evolution identity: for a smooth divergence-free velocity field
$\tilde{u}$ and smooth pressure $P$ on $U \times [c, t]$ solving the weak Navier–Stokes momentum
equation against solenoidal test fields on $U \times (c, t)$ with viscosity $\nu \in \mathbb{R}$,
$\int_U \langle \omega_t, \Phi\rangle - \int_U \langle \omega_c, \Phi\rangle =
\int_c^t \int_U \langle (\partial_t^{\mathrm{vort}}_\nu \tilde{u})(\cdot, s), \Phi\rangle\,ds$
for every $\Phi \in C_c^\infty(\mathbb{R}^3; \mathbb{R}^3)$ with
$\mathrm{supp}(\Phi) \subseteq U$. -/
theorem integral_vecCurl_sub_eq_integral_vortDt
    (ν : ℝ) {U : Set Vec3} (hU : IsOpen U) {c t : ℝ} (hct : c < t)
    {ũ : Spacetime3 → Vec3} {P : Spacetime3 → ℝ}
    (hũ_sp : ∀ s ∈ Icc c t, ContDiffOn ℝ ∞ (fun y ↦ ũ (y, s)) U)
    (hũ_d0 : ContinuousOn ũ (U ×ˢ Icc c t))
    (hũ_d1 : ContinuousOn
      (fun z : Spacetime3 ↦ iteratedFDeriv ℝ 1 (fun y ↦ ũ (y, z.2)) z.1) (U ×ˢ Icc c t))
    (hũ_d2 : ContinuousOn
      (fun z : Spacetime3 ↦ iteratedFDeriv ℝ 2 (fun y ↦ ũ (y, z.2)) z.1) (U ×ˢ Icc c t))
    (hũ_d3 : ContinuousOn
      (fun z : Spacetime3 ↦ iteratedFDeriv ℝ 3 (fun y ↦ ũ (y, z.2)) z.1) (U ×ˢ Icc c t))
    (hũ_div : ∀ s ∈ Icc c t, ∀ y ∈ U, spatialDiv (fun x ↦ ũ (x, s)) y = 0)
    (hP_sp : ∀ s ∈ Icc c t, ContDiffOn ℝ ∞ (fun y ↦ P (y, s)) U)
    (hP_d1 : ContinuousOn
      (fun z : Spacetime3 ↦ iteratedFDeriv ℝ 1 (fun y ↦ P (y, z.2)) z.1) (U ×ˢ Icc c t))
    (hmom : ∀ ψ : Spacetime3 → Vec3,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U ×ˢ Ioo c t →
      (∀ z : Spacetime3, spatialDiv (fun x ↦ ψ (x, z.2)) z.1 = 0) →
      ∫ z in U ×ˢ Ioo c t,
        (-⟪ũ z + ∇ (fun x ↦ P (x, z.2)) z.1,
            timeDerivSpacetime ψ z + ν • Δ (fun x ↦ ψ (x, z.2)) z.1⟫ -
          convPairing (ũ z) (spatialVelGrad ψ z)) = 0)
    {Φ : Vec3 → Vec3} (hΦ : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ)
    (hΦ_sub : tsupport Φ ⊆ U) :
    (∫ y in U, ⟪vecCurl (fun x ↦ ũ (x, t)) y, Φ y⟫) -
      (∫ y in U, ⟪vecCurl (fun x ↦ ũ (x, c)) y, Φ y⟫) =
      ∫ s in Ioo c t, ∫ y in U, ⟪vortDt ν ũ (y, s), Φ y⟫ := by
  let G : Vec3 → Vec3 := vecCurl Φ
  have hG_cd : ContDiff ℝ ∞ G := hΦ.vecCurl (by simp)
  have hG_sub : tsupport G ⊆ U := (tsupport_vecCurl_subset Φ).trans hΦ_sub
  have hG_cs : HasCompactSupport G := hΦ_cs.vecCurl
  have hΔG_cd : ContDiff ℝ ∞ (Δ G) := hG_cd.laplacian (by simp)
  let K : Set Vec3 := tsupport Φ
  have hK_cpt : IsCompact K := hΦ_cs.isCompact
  let g : ℝ → ℝ := fun s ↦ ∫ y in U, ⟪vecCurl (fun x ↦ ũ (x, s)) y, Φ y⟫
  let h : ℝ → ℝ := fun s ↦ ∫ y in U, ⟪vortDt ν ũ (y, s), Φ y⟫
  have hcont_K : ∀ {F_sp : Spacetime3 → Vec3}, ContinuousOn F_sp (U ×ˢ Icc c t) →
      ContinuousOn (fun s ↦ ∫ y in U, ⟪F_sp (y, s), Φ y⟫) (Icc c t) := fun {F_sp} hF ↦ by
    rw [show (fun s ↦ ∫ y in U, ⟪F_sp (y, s), Φ y⟫) = fun s ↦ ∫ y in K, ⟪F_sp (y, s), Φ y⟫ from
      funext fun s ↦ PaperLib.MeasureTheory.setIntegral_eq_of_zero_compl hU.measurableSet
        hK_cpt.measurableSet hΦ_sub fun y _ hyK ↦ by simp [image_eq_zero_of_notMem_tsupport hyK]]
    exact PaperLib.MeasureTheory.continuousOn_setIntegral_compact hK_cpt
      ((hF.comp (continuous_snd.prodMk continuous_fst).continuousOn (s := Icc c t ×ˢ K)
        fun p hp ↦ ⟨hΦ_sub hp.2, hp.1⟩).inner (hΦ.continuous.comp continuous_snd).continuousOn)
  have hvdt_sp := continuousOn_vortDt ν hU hũ_sp hũ_d0 hũ_d1 hũ_d2 hũ_d3
  have hg_cont : ContinuousOn g (Icc c t) := hcont_K
    (continuousOn_vecCurl_spacetime hU (fun s hs ↦ (hũ_sp s hs).of_le (by simp)) hũ_d1)
  have hh_cont : ContinuousOn h (Icc c t) := hcont_K hvdt_sp
  have h_ibp : ∀ ε : ℝ, 0 < ε →
      (∫ s in Ioo c t, deriv (slabWindow c t ε) s * g s) =
        -∫ s in Ioo c t, slabWindow c t ε s * h s := by
    intro ε hε
    let b := slabWindow c t ε
    let ψ : Spacetime3 → Vec3 := fun z ↦ b z.2 • G z.1
    have hb_cd := contDiff_slabWindow c t ε
    have hψ_supp : Function.support ψ ⊆ tsupport G ×ˢ tsupport b := fun z hz ↦
      ⟨subset_tsupport _ fun h0 ↦ hz (by simp [ψ, h0]),
        subset_tsupport _ fun h0 ↦ hz (by simp [ψ, h0])⟩
    have hfd_mul : ∀ (i : Fin 3) (z : Spacetime3),
        fderiv ℝ (fun x ↦ b z.2 * G x i) z.1 = b z.2 • fderiv ℝ (fun x ↦ G x i) z.1 := fun i z ↦
      fderiv_const_smul (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hG_cd).differentiable
        (by simp) z.1) (b z.2)
    have hmom_sub := hmom ψ ((hb_cd.comp contDiff_snd).smul (hG_cd.comp contDiff_fst))
      (HasCompactSupport.of_support_subset_isCompact
        (hG_cs.isCompact.prod (hasCompactSupport_slabWindow hε).isCompact) hψ_supp)
      ((closure_minimal hψ_supp ((isClosed_tsupport G).prod (isClosed_tsupport b))).trans
        (prod_mono hG_sub (tsupport_slabWindow_subset hε)))
      (fun z ↦ by
        rw [spatialDiv_apply]
        have h0 : (∑ i : Fin 3, fderiv ℝ (fun x ↦ b z.2 * G x i) z.1 (single i 1)) =
            b z.2 * spatialDiv G z.1 := by
          rw [spatialDiv_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hfd_mul, smul_apply, smul_eq_mul]
        change (∑ i : Fin 3, fderiv ℝ (fun x ↦ b z.2 * G x i) z.1 (single i 1)) = 0
        rw [h0, spatialDiv_vecCurl_eq_zero (hΦ.of_le (by simp)) z.1, mul_zero])
    let F_sm : Spacetime3 → ℝ := fun z ↦
      -⟪ũ z + ∇ (fun x ↦ P (x, z.2)) z.1, deriv b z.2 • G z.1 + (ν * b z.2) • Δ G z.1⟫ -
        b z.2 * convPairing (ũ z) (fun i j ↦ ∇ (fun x ↦ G x i) z.1 j)
    have hψ_dt : ∀ z : Spacetime3, timeDerivSpacetime ψ z = deriv b z.2 • G z.1 := fun z ↦ by
      rw [timeDerivSpacetime_apply]
      exact (((hb_cd.differentiable (by simp) z.2).hasDerivAt).smul_const (G z.1)).deriv
    have hψ_Δ : ∀ z : Spacetime3, ν • Δ (fun x ↦ ψ (x, z.2)) z.1 = (ν * b z.2) • Δ G z.1 :=
      fun z ↦ by
        have h1 : Δ (fun x ↦ b z.2 • G x) z.1 = b z.2 • Δ G z.1 :=
          laplacian_smul (b z.2) (hG_cd.contDiffAt.of_le (by simp))
        change ν • Δ (fun x ↦ b z.2 • G x) z.1 = (ν * b z.2) • Δ G z.1
        rw [h1, smul_smul]
    have hψ_vg : ∀ z : Spacetime3, convPairing (ũ z) (spatialVelGrad ψ z) =
          b z.2 * convPairing (ũ z) (fun i j ↦ ∇ (fun x ↦ G x i) z.1 j) := fun z ↦ by
      simp only [convPairing_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hgi : ∇ (fun x ↦ ψ (x, z.2) i) z.1 = b z.2 • ∇ (fun x ↦ G x i) z.1 := by
        rw [gradient, show (fun x ↦ ψ (x, z.2) i) = fun x ↦ b z.2 * G x i from rfl, hfd_mul]
        simp [map_smul, gradient]
      rw [spatialVelGrad_apply, hgi, PiLp.smul_apply, smul_eq_mul]; ring
    have hsm_int_zero : ∫ z in U ×ˢ Ioo c t, F_sm z = 0 := by
      have hpt_F : ∀ z : Spacetime3,
          (-⟪ũ z + ∇ (fun x ↦ P (x, z.2)) z.1,
              timeDerivSpacetime ψ z + ν • Δ (fun x ↦ ψ (x, z.2)) z.1⟫ -
            convPairing (ũ z) (spatialVelGrad ψ z)) = F_sm z := fun z ↦ by
        dsimp only [F_sm]; rw [hψ_dt, hψ_Δ, hψ_vg]
      simpa only [hpt_F] using hmom_sub
    have hF_cont_prod : ContinuousOn (fun p : Vec3 × ℝ ↦ F_sm p) (K ×ˢ Icc c t) := by
      have hũ_c := hũ_d0.mono (prod_mono hΦ_sub Subset.rfl)
      have hgradP_c : ContinuousOn (fun z : Spacetime3 ↦ ∇ (fun x ↦ P (x, z.2)) z.1)
          (K ×ˢ Icc c t) :=
        (((InnerProductSpace.toDual ℝ Vec3).symm.continuous.comp
          (continuousMultilinearCurryFin1 ℝ Vec3 ℝ).continuous).comp_continuousOn
          (hP_d1.mono (prod_mono hΦ_sub Subset.rfl))).congr fun z _ ↦ by
            change (InnerProductSpace.toDual ℝ Vec3).symm (fderiv ℝ (fun x ↦ P (x, z.2)) z.1) = _
            congr 1; ext v; simp
      have ht1 : ContinuousOn (fun z : Spacetime3 ↦
          -⟪ũ z + ∇ (fun x ↦ P (x, z.2)) z.1,
              deriv b z.2 • G z.1 + (ν * b z.2) • Δ G z.1⟫) (K ×ˢ Icc c t) :=
        ((hũ_c.add hgradP_c).inner
          ((((hb_cd.continuous_deriv (by simp)).comp continuous_snd).continuousOn.smul
              (hG_cd.continuous.comp continuous_fst).continuousOn).add
            (((hb_cd.continuous.comp continuous_snd).continuousOn.const_mul ν).smul
              (hΔG_cd.continuous.comp continuous_fst).continuousOn))).neg
      have ht2 : ContinuousOn (fun z : Spacetime3 ↦
          b z.2 * convPairing (ũ z) (fun i j ↦ ∇ (fun x ↦ G x i) z.1 j)) (K ×ˢ Icc c t) := by
        simp only [convPairing_apply]
        refine (hb_cd.continuous.comp continuous_snd).continuousOn.mul
          (continuousOn_sum3 fun i ↦ continuousOn_sum3 fun j ↦ ?_)
        have hg_ij : Continuous (fun y : Vec3 ↦ ∇ (fun x ↦ G x i) y j) :=
          (proj j : Vec3 →L[ℝ] ℝ).continuous.comp
            ((InnerProductSpace.toDual ℝ Vec3).symm.continuous.comp
              (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hG_cd).fderiv_right
                (m := ∞) (by simp)).continuous)
        exact (((proj i : Vec3 →L[ℝ] ℝ).continuous.comp_continuousOn hũ_c).mul
          ((proj j : Vec3 →L[ℝ] ℝ).continuous.comp_continuousOn hũ_c)).mul
          (hg_ij.comp continuous_fst).continuousOn
      exact ht1.sub ht2
    have hF_zero_out : ∀ z ∈ U ×ˢ Ioo c t, z ∉ K ×ˢ Ioo c t → F_sm z = 0 := fun z hzU hzK ↦ by
      have hG0 : G =ᶠ[𝓝 z.1] 0 := notMem_tsupport_iff_eventuallyEq.mp
        fun hm ↦ hzK ⟨tsupport_vecCurl_subset Φ hm, hzU.2⟩
      have hgradGz : ∀ i j, ∇ (fun x ↦ G x i) z.1 j = 0 := fun i j ↦ by
        have hi0 : (fun x ↦ G x i) =ᶠ[𝓝 z.1] 0 := hG0.mono fun x hx ↦ by simp [hx]
        simp [gradient, hi0.fderiv_eq]
      simp [F_sm, hG0.eq_of_nhds,
        (laplacian_congr_nhds hG0).eq_of_nhds.trans (laplacian_zero_at z.1), hgradGz,
        convPairing_apply]
    have hF_int_U : IntegrableOn F_sm (U ×ˢ Ioo c t) volume :=
      PaperLib.MeasureTheory.integrableOn_of_zero_compl
        (hU.measurableSet.prod measurableSet_Ioo)
        (hK_cpt.measurableSet.prod measurableSet_Ioo) (prod_mono hΦ_sub Subset.rfl)
        ((hF_cont_prod.integrableOn_compact (hK_cpt.prod isCompact_Icc)).mono_set
          (prod_mono Subset.rfl Ioo_subset_Icc_self))
        hF_zero_out
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hF_int_U
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hsm_int_zero
    rw [integral_prod_symm F_sm hF_int_U] at hsm_int_zero
    rw [setIntegral_congr_fun measurableSet_Ioo fun s hs_oo ↦
      integral_vortDt_slice_eq ν hU hũ_sp hũ_d0 hũ_d3 hũ_div hP_sp hvdt_sp
        hΦ hΦ_cs hΦ_sub b hs_oo] at hsm_int_zero
    have hi_db_neg : IntegrableOn (fun s ↦ -(deriv b s * g s)) (Ioo c t) volume :=
      (((hb_cd.continuous_deriv (by simp)).continuousOn.mul hg_cont).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self).neg
    have hi_b : IntegrableOn (fun s ↦ b s * h s) (Ioo c t) volume :=
      ((hb_cd.continuous.continuousOn.mul hh_cont).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    rw [integral_sub hi_db_neg hi_b, integral_neg] at hsm_int_zero; linarith
  have hh_int : Integrable h (volume.restrict (Ioo c t)) :=
    hh_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hlim_r : Tendsto (fun ε : ℝ ↦ -∫ s in Ioo c t, slabWindow c t ε s * h s)
      (𝓝[>] 0) (𝓝 (-∫ s in Ioo c t, h s)) :=
    (tendsto_integral_filter_of_dominated_convergence (F := fun ε s ↦ slabWindow c t ε s * h s)
      (fun s ↦ |h s|) (Eventually.of_forall fun ε ↦
        (contDiff_slabWindow c t ε).continuous.aestronglyMeasurable.mul hh_int.aestronglyMeasurable)
      (eventually_of_mem self_mem_nhdsWithin fun ε (_ : 0 < ε) ↦ Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (slabWindow_nonneg c t ε s)]
        exact mul_le_of_le_one_left (abs_nonneg _) (slabWindow_le_one c t ε s))
      hh_int.abs ((ae_restrict_mem measurableSet_Ioo).mono fun s hs_oo ↦ by
        simpa only [one_mul] using (tendsto_slabWindow_Ioo hs_oo).mul_const (h s))).neg
  have hres := tendsto_nhds_unique ((tendsto_integral_deriv_slabWindow_mul hct hg_cont).congr'
    (eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ h_ibp ε hε)) hlim_r
  change g t - g c = ∫ s in Ioo c t, h s; linarith

end PaperLib.IncompressibleNavierStokes

end

end

noncomputable section

open _root_.IncompressibleNavierStokes PaperLib.IncompressibleNavierStokes
open EuclideanSpace InnerProductSpace MeasureTheory Metric Set Filter
open scoped ContDiff Gradient Laplacian RealInnerProductSpace Topology

private def exVel (z : Spacetime3) : Vec3 :=
  WithLp.toLp 2 ![0, z.1 0 ^ 3 / 6 + z.2 * z.1 0, 0]

private def exBump : ContDiffBump (0 : Vec3) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private def exPhi (y : Vec3) : Vec3 :=
  exBump y • single (2 : Fin 3) (1 : ℝ)

private lemma exVel_slice_eq (s : ℝ) :
    (fun y : Vec3 ↦ exVel (y, s)) =
      (fun y : Vec3 ↦ (y 0 ^ 3 / 6) • single (1 : Fin 3) (1 : ℝ)) +
        s • (fun y : Vec3 ↦ y 0 • single (1 : Fin 3) (1 : ℝ)) := by
  ext y i; fin_cases i <;> simp [exVel]

private lemma exVel_contDiff (s : ℝ) : ContDiff ℝ ∞ (fun y : Vec3 ↦ exVel (y, s)) := by
  rw [exVel_slice_eq]
  exact ((((proj 0 : Vec3 →L[ℝ] ℝ).contDiff.pow 3).div_const 6).smul contDiff_const).add
    (((proj 0 : Vec3 →L[ℝ] ℝ).contDiff.smul contDiff_const).const_smul s)

private lemma exVel_continuous : Continuous exVel := by
  rw [show exVel = fun z : Spacetime3 ↦ (z.1 0 ^ 3 / 6 + z.2 * z.1 0) • single (1 : Fin 3) (1 : ℝ)
      from funext fun z ↦ by ext i; fin_cases i <;> simp [exVel]]
  exact (((((proj 0 : Vec3 →L[ℝ] ℝ).continuous.comp continuous_fst).pow 3).div_const 6).add
    (continuous_snd.mul ((proj 0 : Vec3 →L[ℝ] ℝ).continuous.comp continuous_fst))).smul
    continuous_const

private lemma exVel_iteratedFDeriv_cont (k : ℕ) :
    Continuous (fun z : Spacetime3 ↦ iteratedFDeriv ℝ k (fun y ↦ exVel (y, z.2)) z.1) := by
  let u₁ : Vec3 → Vec3 := fun y ↦ (y 0 ^ 3 / 6) • single (1 : Fin 3) (1 : ℝ)
  let u₂ : Vec3 → Vec3 := fun y ↦ y 0 • single (1 : Fin 3) (1 : ℝ)
  have hu₁ : ContDiff ℝ ∞ u₁ :=
    (((proj 0 : Vec3 →L[ℝ] ℝ).contDiff.pow 3).div_const 6).smul contDiff_const
  have hu₂ : ContDiff ℝ ∞ u₂ := (proj 0 : Vec3 →L[ℝ] ℝ).contDiff.smul contDiff_const
  have heq : (fun z : Spacetime3 ↦ iteratedFDeriv ℝ k (fun y ↦ exVel (y, z.2)) z.1) =
      fun z ↦ iteratedFDeriv ℝ k u₁ z.1 + z.2 • iteratedFDeriv ℝ k u₂ z.1 := by
    ext z v; rw [exVel_slice_eq]
    change (iteratedFDeriv ℝ k (u₁ + fun y ↦ z.2 • u₂ y) z.1 v : Vec3) _ = _
    rw [iteratedFDeriv_add (hu₁.of_le (by simp)) ((hu₂.of_le (by simp)).const_smul z.2)]
    change ((iteratedFDeriv ℝ k u₁ z.1 + iteratedFDeriv ℝ k (z.2 • u₂) z.1) v : Vec3) _ = _
    rw [iteratedFDeriv_const_smul_apply (hu₂.contDiffAt.of_le (by simp))]
  rw [heq]
  exact ((hu₁.continuous_iteratedFDeriv (by simp)).comp continuous_fst).add
    (continuous_snd.smul ((hu₂.continuous_iteratedFDeriv (by simp)).comp continuous_fst))

private lemma hasFDerivAt_exVel_one (s : ℝ) (y : Vec3) :
    HasFDerivAt (fun x : Vec3 ↦ exVel (x, s) 1)
      ((y 0 ^ 2 / 2 + s) • (proj 0 : Vec3 →L[ℝ] ℝ)) y := by
  have hL := (proj 0 : Vec3 →L[ℝ] ℝ).hasFDerivAt (x := y)
  convert ((hL.pow 3).const_mul (1 / 6 : ℝ)).add (hL.const_mul s) using 1 <;>
    [ext x; ext v] <;> simp [exVel] <;> ring

private lemma laplacian_of_fderiv_proj0 {g : Vec3 → ℝ} {h : ℝ → ℝ} {y : Vec3} {d : ℝ}
    (hg : ∀ z : Vec3, fderiv ℝ g z = h (z 0) • (proj 0 : Vec3 →L[ℝ] ℝ))
    (hd : HasDerivAt h d (y 0)) : Δ g y = d := by
  let L₀ : Vec3 →L[ℝ] ℝ := proj 0
  have hfd : HasFDerivAt (fderiv ℝ g) ((d • L₀).smulRight L₀) y := by
    rw [show fderiv ℝ g = fun z ↦ h (z 0) • L₀ from funext hg]
    exact (hd.comp_hasFDerivAt y L₀.hasFDerivAt).smul_const L₀
  have hc (v : Vec3) : fderiv ℝ (fun z ↦ fderiv ℝ g z v) y =
      (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ g) y) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y hfd.differentiableAt.hasFDerivAt).fderiv
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ)
    hfd.differentiableAt]
  simp_rw [hc, hfd.fderiv]; simp [L₀, Fin.sum_univ_three]

private lemma vecCurl_exVel (s : ℝ) (y : Vec3) :
    vecCurl (fun x ↦ exVel (x, s)) y = single (2 : Fin 3) (y 0 ^ 2 / 2 + s) := by
  have hd0 : fderiv ℝ (fun x : Vec3 ↦ exVel (x, s) 0) y = 0 := (hasFDerivAt_const (0 : ℝ) y).fderiv
  have hd2 : fderiv ℝ (fun x : Vec3 ↦ exVel (x, s) 2) y = 0 := (hasFDerivAt_const (0 : ℝ) y).fderiv
  ext m; fin_cases m <;>
    simp [vecCurl_apply, curlIndexPair, hd0, (hasFDerivAt_exVel_one s y).fderiv, hd2]

private lemma laplacian_exVel (s : ℝ) (y : Vec3) :
    Δ (fun x ↦ exVel (x, s)) y = single (1 : Fin 3) (y 0) := by
  have hcd2 : ContDiff ℝ 2 (fun x ↦ exVel (x, s)) := (exVel_contDiff s).of_le (by simp)
  ext m; rw [laplacian_coord_eq hcd2.contDiffAt m]
  fin_cases m
  · simp [exVel]
  · simp only [Fin.mk_one, PiLp.single_apply]
    exact laplacian_of_fderiv_proj0 (h := fun r ↦ r ^ 2 / 2 + s)
      (fun z ↦ (hasFDerivAt_exVel_one s z).fderiv)
      (by simpa using (((hasDerivAt_pow 2 (y 0)).div_const 2).add_const s))
  · simp [exVel]

private lemma vortDt_exVel (z : Spacetime3) : vortDt 1 exVel z = single (2 : Fin 3) (1 : ℝ) := by
  let ω₀ : Vec3 → Vec3 := fun y ↦ (y 0 ^ 2 / 2 + z.2) • single (2 : Fin 3) (1 : ℝ)
  have hω : (fun y ↦ vecCurl (fun x ↦ exVel (x, z.2)) y) = ω₀ := by
    ext y i; rw [vecCurl_exVel]; fin_cases i <;> simp [ω₀]
  have hω_cd : ContDiff ℝ 2 ω₀ :=
    ((((proj 0 : Vec3 →L[ℝ] ℝ).contDiff.pow 2).div_const 2).add contDiff_const).smul
      contDiff_const
  have hdω : ∀ y, HasFDerivAt (fun x : Vec3 ↦ x 0 ^ 2 / 2 + z.2)
      (y 0 • (proj 0 : Vec3 →L[ℝ] ℝ)) y := fun y ↦ by
    convert (((proj 0 : Vec3 →L[ℝ] ℝ).hasFDerivAt (x := y).pow 2).const_mul (1 / 2 : ℝ)).add
      (hasFDerivAt_const z.2 y) using 1 <;> [ext x; ext v] <;> simp <;> ring
  have hΔ : Δ ω₀ z.1 = single (2 : Fin 3) (1 : ℝ) := by
    ext m; rw [laplacian_coord_eq hω_cd.contDiffAt m]; fin_cases m
    · simp [ω₀]
    · simp [ω₀]
    · simp only [Fin.reduceFinMk, ω₀, PiLp.smul_apply, smul_eq_mul]
      simpa using laplacian_of_fderiv_proj0 (h := fun r ↦ r)
        (fun y ↦ by simpa using (hdω y).fderiv) (hasDerivAt_id (z.1 0))
  have hc1 : spatialConvection (fun y ↦ exVel (y, z.2)) ω₀ z.1 = 0 := by
    rw [spatialConvection_def]; ext i; fin_cases i <;> simp only [PiLp.zero_apply]
    · simp [ω₀, gradient]
    · simp [ω₀, gradient]
    · dsimp; rw [real_inner_comm, inner_gradient_left,
        show (fun y : Vec3 ↦ ω₀ y 2) = fun y ↦ y 0 ^ 2 / 2 + z.2 from funext fun y ↦ by simp [ω₀],
        (hdω z.1).fderiv]
      simp [exVel]
  have hc2 : spatialConvection ω₀ (fun y ↦ exVel (y, z.2)) z.1 = 0 := by
    rw [spatialConvection_def]; ext i; fin_cases i <;> simp only [PiLp.zero_apply]
    · simp [exVel, gradient]
    · dsimp; rw [real_inner_comm, inner_gradient_left, (hasFDerivAt_exVel_one z.2 z.1).fderiv]
      simp [ω₀]
    · simp [exVel, gradient]
  rw [vortDt_apply, hω, hΔ, hc1, hc2]; simp

private lemma exVel_hmom (ψ : Spacetime3 → Vec3) (hψ_cd : ContDiff ℝ ∞ ψ)
    (hψ_cs : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ ball (0 : Vec3) 1 ×ˢ Ioo (0 : ℝ) 1) :
    ∫ z in ball (0 : Vec3) 1 ×ˢ Ioo (0 : ℝ) 1,
      (-⟪exVel z + ∇ (fun _ : Vec3 ↦ (0 : ℝ)) z.1,
          timeDerivSpacetime ψ z + (1 : ℝ) • Δ (fun x ↦ ψ (x, z.2)) z.1⟫ -
        convPairing (exVel z) (spatialVelGrad ψ z)) = 0 := by
  let U : Set Vec3 := ball (0 : Vec3) 1
  let I : Set ℝ := Ioo (0 : ℝ) 1
  let inl : Vec3 →L[ℝ] Spacetime3 := ContinuousLinearMap.inl ℝ Vec3 ℝ
  have hslice_fd : ∀ (s : ℝ) (y : Vec3), HasFDerivAt (fun x : Vec3 ↦ (x, s)) inl y := fun s y ↦ by
    simpa [inl] using (inl.hasFDerivAt (x := y)).add_const ((0 : Vec3), s)
  have hint_supp : ∀ {f : Spacetime3 → ℝ}, Continuous f → (∀ z, z ∉ tsupport ψ → f z = 0) →
      IntegrableOn f (U ×ˢ I) volume := fun hf h0 ↦
    (hf.integrable_of_hasCompactSupport
      (hψ_cs.mono' fun z hz ↦ by_contra fun hn ↦ hz (h0 z hn))).integrableOn
  have hdt_eq : ∀ z : Spacetime3, timeDerivSpacetime ψ z = fderiv ℝ ψ z (0, 1) := fun z ↦ by
    rw [timeDerivSpacetime_apply]
    have ht : HasDerivAt (fun s : ℝ ↦ (z.1, s)) ((0 : Vec3), (1 : ℝ)) z.2 := by
      simpa using ((hasDerivAt_id z.2).smul_const ((0 : Vec3), (1 : ℝ))).const_add (z.1, (0 : ℝ))
    exact ((hψ_cd.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.2 ht).deriv
  have hdt_c : Continuous (timeDerivSpacetime ψ) :=
    (show timeDerivSpacetime ψ = fun z ↦ fderiv ℝ ψ z (0, 1) from funext hdt_eq) ▸
      ((hψ_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hΔ_c : Continuous (fun z : Spacetime3 ↦ Δ (fun x ↦ ψ (x, z.2)) z.1) := by
    rw [show (fun z : Spacetime3 ↦ Δ (fun x ↦ ψ (x, z.2)) z.1) = fun z ↦ ∑ i : Fin 3,
        fderiv ℝ (fun q : Spacetime3 ↦ fderiv ℝ ψ q (single i 1, 0)) z (single i 1, 0) from
      funext fun z ↦ by
        let e := EuclideanSpace.basisFun (Fin 3) ℝ
        have hfd2 : DifferentiableAt ℝ (fderiv ℝ (fun x ↦ ψ (x, z.2))) z.1 :=
          ((hψ_cd.comp (contDiff_id.prodMk contDiff_const)).fderiv_right (m := ∞)
            (by simp)).differentiable (by simp) z.1
        rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e hfd2]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have heq : (fun y ↦ fderiv ℝ (fun x ↦ ψ (x, z.2)) y (e i)) =
            fun y ↦ fderiv ℝ ψ (y, z.2) (single i 1, 0) := funext fun y ↦ by
          have h1 := ((hψ_cd.differentiable (by simp) (y, z.2)).hasFDerivAt.comp y
            (hslice_fd z.2 y)).fderiv
          change fderiv ℝ (ψ ∘ fun x ↦ (x, z.2)) y (e i) = _; rw [h1]; simp [inl, e]
        have hd := ((hψ_cd.fderiv_right (m := ∞) (by simp)).clm_apply
          (contDiff_const (c := (single i 1, (0 : ℝ))))).differentiable (by simp) z
        simp_rw [heq]
        change fderiv ℝ ((fun q ↦ fderiv ℝ ψ q (single i 1, 0)) ∘ fun y ↦ (y, z.2)) z.1 (e i) = _
        rw [(hd.hasFDerivAt.comp z.1 (hslice_fd z.2 z.1)).fderiv]; simp [inl, e]]
    simp_rw [Fin.sum_univ_three]
    have ht (i : Fin 3) : Continuous (fun z ↦
        fderiv ℝ (fun q : Spacetime3 ↦ fderiv ℝ ψ q (single i 1, 0)) z (single i 1, 0)) :=
      ((((hψ_cd.fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiff_const (c := (single i 1, (0 : ℝ))))).fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiff_const (c := (single i 1, (0 : ℝ))))).continuous
    exact ((ht 0).add (ht 1)).add (ht 2)
  have hconv_eq : ∀ z : Spacetime3, convPairing (exVel z) (spatialVelGrad ψ z) =
      exVel z 1 * exVel z 1 * fderiv ℝ (fun x ↦ ψ (x, z.2) 1) z.1 (single 1 1) := fun z ↦ by
    simp [convPairing_apply, Fin.sum_univ_three, exVel, spatialVelGrad_apply, fderiv_coord_single]
  have hconv_c : Continuous (fun z : Spacetime3 ↦ convPairing (exVel z) (spatialVelGrad ψ z)) := by
    rw [show (fun z ↦ convPairing (exVel z) (spatialVelGrad ψ z)) = fun z ↦
        exVel z 1 * exVel z 1 * fderiv ℝ (fun p : Spacetime3 ↦ ψ p 1) z (single 1 1, 0) from
      funext fun z ↦ by
        have hd := ((proj 1 : Vec3 →L[ℝ] ℝ).contDiff.comp hψ_cd).differentiable (by simp) z
        rw [hconv_eq, show (fun x ↦ ψ (x, z.2) 1) =
            ((proj 1 : Vec3 →L[ℝ] ℝ) ∘ ψ) ∘ fun x ↦ (x, z.2) from rfl,
          (hd.hasFDerivAt.comp z.1 (hslice_fd z.2 z.1)).fderiv]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, inl]; rfl]
    have hu1 := (proj 1 : Vec3 →L[ℝ] ℝ).continuous.comp exVel_continuous
    exact (hu1.mul hu1).mul ((((proj 1 : Vec3 →L[ℝ] ℝ).contDiff.comp hψ_cd).fderiv_right
      (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hi_dt : IntegrableOn (fun z : Spacetime3 ↦ ⟪exVel z, timeDerivSpacetime ψ z⟫) (U ×ˢ I)
      volume := hint_supp (exVel_continuous.inner hdt_c) fun z hz ↦ by
    rw [hdt_eq, (notMem_tsupport_iff_eventuallyEq.mp hz).fderiv_eq]; simp
  have hi_Δ : IntegrableOn (fun z : Spacetime3 ↦ ⟪exVel z, Δ (fun x ↦ ψ (x, z.2)) z.1⟫) (U ×ˢ I)
      volume := hint_supp (exVel_continuous.inner hΔ_c) fun z hz ↦ by
    have h0 : (fun x ↦ ψ (x, z.2)) =ᶠ[𝓝 z.1] 0 := (continuous_id.prodMk continuous_const
      ).continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp hz)
    rw [(laplacian_congr_nhds h0).eq_of_nhds.trans (laplacian_zero_at z.1), inner_zero_right]
  have hi_conv : IntegrableOn (fun z : Spacetime3 ↦ convPairing (exVel z) (spatialVelGrad ψ z))
      (U ×ˢ I) volume := hint_supp hconv_c fun z hz ↦ by
    have h0 : (fun x ↦ ψ (x, z.2) 1) =ᶠ[𝓝 z.1] 0 := ((continuous_id.prodMk continuous_const
      ).continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp hz)).mono fun x hx ↦
        congrArg (fun v : Vec3 ↦ v 1) hx
    rw [hconv_eq, h0.fderiv_eq]; simp
  have hi_rhs : IntegrableOn (fun z : Spacetime3 ↦ z.1 0 * ψ z 1) (U ×ˢ I) volume :=
    hint_supp (((proj 0 : Vec3 →L[ℝ] ℝ).continuous.comp continuous_fst).mul
      ((proj 1 : Vec3 →L[ℝ] ℝ).continuous.comp hψ_cd.continuous)) fun z hz ↦ by
      simp [image_eq_zero_of_notMem_tsupport hz]
  have hslice_sub : ∀ s, tsupport (fun x ↦ ψ (x, s)) ⊆ U := fun s y hy ↦ by
    by_contra hyU
    exact (notMem_tsupport_iff_eventuallyEq.mpr ((continuous_id.prodMk continuous_const
      ).continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp fun hm ↦
        hyU (hψ_sub hm).1))) hy
  have hslice_cs : ∀ s, HasCompactSupport (fun x ↦ ψ (x, s)) := fun s ↦
    HasCompactSupport.of_support_subset_isCompact (hψ_cs.isCompact.image continuous_fst)
      fun y hy ↦ ⟨(y, s), subset_tsupport _ hy, rfl⟩
  have hI_conv : ∫ z in U ×ˢ I, convPairing (exVel z) (spatialVelGrad ψ z) = 0 := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi_conv
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hi_conv]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ ?_
    simp_rw [hconv_eq]
    have hf : ContDiffOn ℝ ∞ (fun x : Vec3 ↦ exVel (x, s) 1 * exVel (x, s) 1) U :=
      (((proj 1 : Vec3 →L[ℝ] ℝ).contDiff.comp (exVel_contDiff s)).mul
        ((proj 1 : Vec3 →L[ℝ] ℝ).contDiff.comp (exVel_contDiff s))).contDiffOn
    have hg : ContDiff ℝ ∞ (fun x : Vec3 ↦ ψ (x, s) 1) :=
      (proj 1 : Vec3 →L[ℝ] ℝ).contDiff.comp (hψ_cd.comp (contDiff_id.prodMk contDiff_const))
    have hg_cs : HasCompactSupport (fun x : Vec3 ↦ ψ (x, s) 1) :=
      (hslice_cs s).comp_left (g := fun v : Vec3 ↦ v 1) rfl
    have hg_sub : tsupport (fun x ↦ ψ (x, s) 1) ⊆ U :=
      (tsupport_comp_subset (f := fun x ↦ ψ (x, s)) (g := fun v : Vec3 ↦ v 1) (by simp)).trans
        (hslice_sub s)
    rw [integral_fderiv_single_mul_on isOpen_ball hf hg hg_cs hg_sub 1,
      setIntegral_eq_zero_of_forall_eq_zero (fun y _ ↦ by
        change fderiv ℝ ((fun x ↦ exVel (x, s) 1) * (fun x ↦ exVel (x, s) 1)) y (single 1 1) *
          ψ (y, s) 1 = 0
        rw [((hasFDerivAt_exVel_one s y).mul (hasFDerivAt_exVel_one s y)).fderiv]; simp), neg_zero]
  have hI_Δ : ∫ z in U ×ˢ I, ⟪exVel z, Δ (fun x ↦ ψ (x, z.2)) z.1⟫ =
      ∫ z in U ×ˢ I, z.1 0 * ψ z 1 := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi_Δ hi_rhs
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hi_Δ,
      integral_prod_symm _ hi_rhs]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_; dsimp only
    rw [integral_inner_laplacian_eq_on (F := fun x ↦ ψ (x, s)) isOpen_ball
      (exVel_contDiff s).contDiffOn (hψ_cd.comp (contDiff_id.prodMk contDiff_const))
      (hslice_cs s) (hslice_sub s)]
    exact setIntegral_congr_fun isOpen_ball.measurableSet fun y _ ↦ by
      rw [laplacian_exVel, PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
  have hI_dt : ∫ z in U ×ˢ I, ⟪exVel z, timeDerivSpacetime ψ z⟫ =
      -∫ z in U ×ˢ I, z.1 0 * ψ z 1 := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi_dt hi_rhs
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hi_dt,
      integral_prod _ hi_rhs, ← integral_neg]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun y _ ↦ ?_
    have hpt : ∀ s, ⟪exVel (y, s), timeDerivSpacetime ψ (y, s)⟫ =
        (y 0 ^ 3 / 6 + s * y 0) * deriv (fun r ↦ ψ (y, r) 1) s := fun s ↦ by
      have hd_ψ : HasDerivAt (fun r ↦ ψ (y, r)) (timeDerivSpacetime ψ (y, s)) s :=
        ((hψ_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) s).hasDerivAt
      have hd_1 : deriv (fun r ↦ ψ (y, r) 1) s = timeDerivSpacetime ψ (y, s) 1 :=
        ((proj 1 : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hd_ψ).deriv
      rw [hd_1, PiLp.inner_apply, Fin.sum_univ_three]
      simp [RCLike.inner_apply, conj_trivial, exVel, mul_comm]
    simp_rw [hpt]
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hψ_s : ContDiff ℝ ∞ (fun r ↦ ψ (y, r) 1) :=
      (proj 1 : Vec3 →L[ℝ] ℝ).contDiff.comp (hψ_cd.comp (contDiff_const.prodMk contDiff_id))
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun s _ ↦ by simpa using ((hasDerivAt_id s).mul_const (y 0)).const_add (y 0 ^ 3 / 6))
        (fun s _ ↦ (hψ_s.differentiable (by simp) s).hasDerivAt)
        intervalIntegrable_const ((hψ_s.continuous_deriv (by simp)).intervalIntegrable 0 1),
      image_eq_zero_of_notMem_tsupport fun hm ↦ (lt_irrefl (1 : ℝ)) (hψ_sub hm).2.2,
      image_eq_zero_of_notMem_tsupport fun hm ↦ (lt_irrefl (0 : ℝ)) (hψ_sub hm).2.1]
    simp
  simp_rw [show ∀ z : Spacetime3,
      (-⟪exVel z + ∇ (fun _ : Vec3 ↦ (0 : ℝ)) z.1,
          timeDerivSpacetime ψ z + (1 : ℝ) • Δ (fun x ↦ ψ (x, z.2)) z.1⟫ -
        convPairing (exVel z) (spatialVelGrad ψ z)) =
      (-⟪exVel z, timeDerivSpacetime ψ z⟫ - ⟪exVel z, Δ (fun x ↦ ψ (x, z.2)) z.1⟫) -
        convPairing (exVel z) (spatialVelGrad ψ z) from fun z ↦ by
    rw [show ∇ (fun _ : Vec3 ↦ (0 : ℝ)) z.1 = 0 by simp [gradient], add_zero, one_smul,
      inner_add_right]; ring]
  have hi_dt_neg : IntegrableOn (fun z : Spacetime3 ↦ -⟪exVel z, timeDerivSpacetime ψ z⟫)
      (U ×ˢ I) volume := hi_dt.neg
  have hi_sub : IntegrableOn (fun z : Spacetime3 ↦
      -⟪exVel z, timeDerivSpacetime ψ z⟫ - ⟪exVel z, Δ (fun x ↦ ψ (x, z.2)) z.1⟫)
      (U ×ˢ I) volume := hi_dt_neg.sub hi_Δ
  rw [integral_sub hi_sub hi_conv, integral_sub hi_dt_neg hi_Δ,
    integral_neg, hI_dt, hI_Δ, hI_conv]
  ring

example : vortDt 1 exVel (0, 0) = single (2 : Fin 3) (1 : ℝ) :=
  vortDt_exVel (0, 0)

example : ContinuousOn (vortDt 1 exVel) (ball (0 : Vec3) 1 ×ˢ Icc (0 : ℝ) 1) :=
  continuousOn_vortDt 1 isOpen_ball (fun s _ ↦ (exVel_contDiff s).contDiffOn)
    exVel_continuous.continuousOn (exVel_iteratedFDeriv_cont 1).continuousOn
    (exVel_iteratedFDeriv_cont 2).continuousOn (exVel_iteratedFDeriv_cont 3).continuousOn

example :
    ((∫ y in ball (0 : Vec3) 1, ⟪vecCurl (fun x ↦ exVel (x, 1)) y, exPhi y⟫) -
        (∫ y in ball (0 : Vec3) 1, ⟪vecCurl (fun x ↦ exVel (x, 0)) y, exPhi y⟫) =
      ∫ s in Ioo (0 : ℝ) 1, ∫ y in ball (0 : Vec3) 1, ⟪vortDt 1 exVel (y, s), exPhi y⟫) ∧
    (0 < ∫ s in Ioo (0 : ℝ) 1, ∫ y in ball (0 : Vec3) 1, ⟪vortDt 1 exVel (y, s), exPhi y⟫) := by
  have hPhi_supp : Function.support exPhi ⊆ closedBall (0 : Vec3) (1 / 2) := fun y hy ↦
    exBump.tsupport_eq ▸ subset_tsupport exBump (fun h ↦ hy (by simp [exPhi, h]))
  constructor
  · refine integral_vecCurl_sub_eq_integral_vortDt 1 isOpen_ball (by norm_num)
      (ũ := exVel) (P := 0) (fun s _ ↦ (exVel_contDiff s).contDiffOn)
      exVel_continuous.continuousOn (exVel_iteratedFDeriv_cont 1).continuousOn
      (exVel_iteratedFDeriv_cont 2).continuousOn (exVel_iteratedFDeriv_cont 3).continuousOn
      ?_ (fun _ _ ↦ contDiffOn_const) ?_
      (fun ψ h1 h2 h3 _ ↦ exVel_hmom ψ h1 h2 h3) (exBump.contDiff.smul contDiff_const)
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1 / 2)) hPhi_supp)
      ((closure_minimal hPhi_supp isClosed_closedBall).trans (closedBall_subset_ball (by norm_num)))
    · intro s _ y _
      have hd0 : fderiv ℝ (fun _ : Vec3 ↦ (0 : ℝ)) y = 0 := (hasFDerivAt_const (0 : ℝ) y).fderiv
      rw [spatialDiv_apply, Fin.sum_univ_three]
      change fderiv ℝ (fun _ : Vec3 ↦ (0 : ℝ)) y (single 0 1) +
        fderiv ℝ (fun x : Vec3 ↦ exVel (x, s) 1) y (single 1 1) +
        fderiv ℝ (fun _ : Vec3 ↦ (0 : ℝ)) y (single 2 1) = 0
      rw [hd0, (hasFDerivAt_exVel_one s y).fderiv]; simp
    · simpa [iteratedFDeriv_const_of_ne] using
        (continuousOn_const : ContinuousOn (fun _ : Spacetime3 ↦ (0 : Vec3 [×1]→L[ℝ] ℝ)) _)
  · have hinner : ∀ (s : ℝ) (y : Vec3), ⟪vortDt 1 exVel (y, s), exPhi y⟫ = exBump y := fun s y ↦ by
      rw [vortDt_exVel, exPhi, real_inner_smul_right, real_inner_self_eq_norm_sq,
        PiLp.norm_single]; simp
    simp_rw [hinner, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo]
    simp only [sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
    have hle : ∫ y in ball (0 : Vec3) (1 / 4), (1 : ℝ) ≤
        ∫ y in ball (0 : Vec3) 1, (exBump : Vec3 → ℝ) y := by
      calc ∫ y in ball (0 : Vec3) (1 / 4), (1 : ℝ)
          = ∫ y in ball (0 : Vec3) (1 / 4), (exBump : Vec3 → ℝ) y :=
            setIntegral_congr_fun isOpen_ball.measurableSet fun y hy ↦
              (exBump.one_of_mem_closedBall (ball_subset_closedBall hy)).symm
        _ ≤ ∫ y in ball (0 : Vec3) 1, (exBump : Vec3 → ℝ) y :=
            setIntegral_mono_set
              (exBump.continuous.integrable_of_hasCompactSupport
                exBump.hasCompactSupport).integrableOn
              (Eventually.of_forall fun y ↦ exBump.nonneg)
              (Eventually.of_forall (ball_subset_ball (by norm_num)))
    have hpos : 0 < ∫ y in ball (0 : Vec3) (1 / 4), (1 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      exact ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Vec3) (by norm_num)).ne'
        measure_ball_lt_top.ne
    exact hpos.trans_le hle

end
