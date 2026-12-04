/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Holder.CircleSpaces
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.PDE.PlanarBiotSavart
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import PaperLib.Analysis.PlanarEuler.RotatingVortexPatch
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TestFunction.Integral

/-!
# Planar 2D Euler-$\alpha$ Equations, Active-Scalar Transport, and Vortex-Patch Contours

Foundational planar PDE and contour-dynamics operators for the two-dimensional Euler-$\alpha$
equations, classical and weak active-scalar transport, whole-space 2D Biot–Savart kernels, rigidly
rotating vortex-patch domains, and conformal exterior / polar radial V-state contour integrals:

1. **Planar 2D Euler-$\alpha$ and active-scalar PDE carriers**: `FluidMechanics.jacTransposeMul`,
   `FluidMechanics.IsEulerAlphaSolution`, `FluidMechanics.IsActiveScalarTransport`,
   `FluidMechanics.IsWeakActiveScalarTransport`, the rotational Bernoulli identity, and transport
   along perpendicular gradients.
2. **Planar 2D Green kernels, Biot–Savart operators, and rotating domains**:
   `FluidMechanics.eulerGreenKernel2D`, `FluidMechanics.qgswGreenKernel2D`,
   `FluidMechanics.eulerAlphaGreenKernel2D`, `FluidMechanics.biotSavartPotential2D`,
   `FluidMechanics.biotSavartVelocity2D`, `FluidMechanics.vortexPatchVorticity`,
   `FluidMechanics.rotatingPlanarDomain`, and `FluidMechanics.rotatingComplexDomain`.
3. **Conformal exterior and polar radial contour dynamics operators**:
   `FluidMechanics.conformalExteriorTrace`, `FluidMechanics.eulerContourIntegral`,
   `FluidMechanics.qgswContourIntegral`, `FluidMechanics.vStateContourFunctional`,
   `FluidMechanics.polarPatchRadius`, `FluidMechanics.polarChordDist`, and
   `FluidMechanics.polarAngularImpulse`.
4. **Exact unit-disc V-state equilibrium and sharpness witnesses**: proof that the unit disc is
   an exact V-state contour equilibrium for all $\alpha, \Omega \in \mathbb{R}$, together with
   positive and negative witnesses for the Euler-$\alpha$ Green kernel, rotating domains,
   Euler-$\alpha$ solutions, and classical/weak active-scalar transport.
-/

public section

noncomputable section

namespace FluidMechanics

open Filter InnerProductSpace Laplacian MeasureTheory Set
open scoped Distributions Gradient RealInnerProductSpace Topology

/-! ### Section 1: Planar 2D Euler-$\alpha$ and active-scalar PDE carriers -/

section PlanarEulerAlpha

private lemma euclideanFinTwo_ext {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma gradient_apply_coord (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  have h : ⟪gradient f x, EuclideanSpace.single i 1⟫_ℝ =
      fderiv ℝ f x (EuclideanSpace.single i 1) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [← h, PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases i <;> simp

/-- Transpose Jacobian product $((\nabla v)(x))^T u(x) \in \mathbb{R}^2$ with $i$-th component
$\langle \partial_i v(x), u(x) \rangle$. -/
def jacTransposeMul (v u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![⟪fderiv ℝ v x (EuclideanSpace.single 0 1), u x⟫_ℝ,
      ⟪fderiv ℝ v x (EuclideanSpace.single 1 1), u x⟫_ℝ]

/-- Unfolding equality for `FluidMechanics.jacTransposeMul`. -/
theorem jacTransposeMul_def (v u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    jacTransposeMul v u x =
      WithLp.toLp 2
        ![⟪fderiv ℝ v x (EuclideanSpace.single 0 1), u x⟫_ℝ,
          ⟪fderiv ℝ v x (EuclideanSpace.single 1 1), u x⟫_ℝ] := by rfl

@[simp, grind =]
theorem jacTransposeMul_apply_zero (v u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    jacTransposeMul v u x 0 = ⟪fderiv ℝ v x (EuclideanSpace.single 0 1), u x⟫_ℝ := by rfl

@[simp, grind =]
theorem jacTransposeMul_apply_one (v u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    jacTransposeMul v u x 1 = ⟪fderiv ℝ v x (EuclideanSpace.single 1 1), u x⟫_ℝ := by rfl

@[simp, grind =]
theorem jacTransposeMul_zero_left (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    jacTransposeMul 0 u x = 0 :=
  euclideanFinTwo_ext (by simp) (by simp)

@[simp, grind =]
theorem jacTransposeMul_zero_right (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    jacTransposeMul v 0 x = 0 :=
  euclideanFinTwo_ext (by simp) (by simp)

/-- Self transpose-Jacobian identity $(\nabla u(x))^T u(x) = \frac{1}{2} \nabla (\|u\|^2)(x)$. -/
theorem jacTransposeMul_self_eq_half_gradient_norm_sq
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u x) :
    jacTransposeMul u u x = (1 / 2 : ℝ) • gradient (fun y ↦ ‖u y‖ ^ 2) x := by
  have hfn : (fun y ↦ ‖u y‖ ^ 2) = fun y ↦ ⟪u y, u y⟫_ℝ := by
    ext y
    exact (real_inner_self_eq_norm_sq (u y)).symm
  have hderiv : ∀ i : Fin 2,
      fderiv ℝ (fun y ↦ ‖u y‖ ^ 2) x (EuclideanSpace.single i 1) =
        2 * ⟪fderiv ℝ u x (EuclideanSpace.single i 1), u x⟫_ℝ := by
    intro i
    rw [hfn, (hu.hasFDerivAt.inner ℝ hu.hasFDerivAt).fderiv]
    simp only [fderivInnerCLM_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, real_inner_comm (u x)]
    ring
  refine euclideanFinTwo_ext ?_ ?_
  · simp only [jacTransposeMul_apply_zero, PiLp.smul_apply, smul_eq_mul,
      gradient_apply_coord _ x 0, hderiv 0]
    ring
  · simp only [jacTransposeMul_apply_one, PiLp.smul_apply, smul_eq_mul,
      gradient_apply_coord _ x 1, hderiv 1]
    ring

/-- Rotational Bernoulli identity
$(u \cdot \nabla) u(x) + (\nabla u(x))^T u(x) = \nabla(\|u\|^2)(x) +
(\mathrm{curl}_{2\mathrm{D}}\,u)(x)\, J u(x)$. -/
theorem directionalConvection_add_jacTransposeMul_self
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u x) :
    TauCeti.PDE.directionalConvection u u x + jacTransposeMul u u x =
      gradient (fun y ↦ ‖u y‖ ^ 2) x +
        TauCeti.PDE.scalarCurl2D u x • EuclideanSpace.rotQuarterFinTwoₗᵢ (u x) := by
  rw [TauCeti.PDE.directionalConvection_self_eq_half_gradient_norm_sq_add_scalarCurl2D hu,
    jacTransposeMul_self_eq_half_gradient_norm_sq hu]
  module

/-- Classical 2D Euler-$\alpha$ solution predicate on $I \subseteq \mathbb{R}$ for unfiltered
velocity $u$, filtered velocity $v$, and modified pressure $\pi$, requiring $v(t) \in C^2$,
classical divergence-freeness of $v(t)$ and $u(t)$, differentiability of $\pi(t)$ in space,
and differentiability of $u(\cdot, x)$ in time. -/
def IsEulerAlphaSolution (α : ℝ) (I : Set ℝ)
    (u v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (π : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ t ∈ I,
    ContDiffOn ℝ 2 (v t) Set.univ ∧
    TauCeti.PDE.IsClassicalDivergenceFreeOn Set.univ (v t) ∧
    TauCeti.PDE.IsClassicalDivergenceFreeOn Set.univ (u t) ∧
    DifferentiableOn ℝ (π t) Set.univ ∧
    ∀ x : EuclideanSpace ℝ (Fin 2),
      DifferentiableAt ℝ (fun s ↦ u s x) t ∧
      u t x = v t x - α ^ 2 • Laplacian.laplacian (v t) x ∧
      deriv (fun s ↦ u s x) t + TauCeti.PDE.directionalConvection (v t) (u t) x +
        jacTransposeMul (v t) (u t) x + gradient (π t) x = 0

/-- Unfolding equality for `FluidMechanics.IsEulerAlphaSolution`. -/
theorem isEulerAlphaSolution_def (α : ℝ) (I : Set ℝ)
    (u v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (π : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsEulerAlphaSolution α I u v π =
      (∀ t ∈ I,
        ContDiffOn ℝ 2 (v t) Set.univ ∧
        TauCeti.PDE.IsClassicalDivergenceFreeOn Set.univ (v t) ∧
        TauCeti.PDE.IsClassicalDivergenceFreeOn Set.univ (u t) ∧
        DifferentiableOn ℝ (π t) Set.univ ∧
        ∀ x : EuclideanSpace ℝ (Fin 2),
          DifferentiableAt ℝ (fun s ↦ u s x) t ∧
          u t x = v t x - α ^ 2 • Laplacian.laplacian (v t) x ∧
          deriv (fun s ↦ u s x) t + TauCeti.PDE.directionalConvection (v t) (u t) x +
            jacTransposeMul (v t) (u t) x + gradient (π t) x = 0) := by rfl

/-- Characterization of `FluidMechanics.IsEulerAlphaSolution`. -/
@[simp, grind =]
theorem isEulerAlphaSolution_iff {α : ℝ} {I : Set ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {π : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsEulerAlphaSolution α I u v π ↔
      ∀ t ∈ I,
        ContDiffOn ℝ 2 (v t) Set.univ ∧
        TauCeti.PDE.IsClassicalDivergenceFreeOn Set.univ (v t) ∧
        TauCeti.PDE.IsClassicalDivergenceFreeOn Set.univ (u t) ∧
        DifferentiableOn ℝ (π t) Set.univ ∧
        ∀ x : EuclideanSpace ℝ (Fin 2),
          DifferentiableAt ℝ (fun s ↦ u s x) t ∧
          u t x = v t x - α ^ 2 • Laplacian.laplacian (v t) x ∧
          deriv (fun s ↦ u s x) t + TauCeti.PDE.directionalConvection (v t) (u t) x +
            jacTransposeMul (v t) (u t) x + gradient (π t) x = 0 := by rfl

theorem isEulerAlphaSolution_zero (α : ℝ) (I : Set ℝ) :
    IsEulerAlphaSolution α I 0 0 0 := by
  rw [isEulerAlphaSolution_iff]
  have hz : (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = fun _ ↦ 0 := rfl
  have hfd : (fderiv ℝ fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2))) =
      fun _ ↦ 0 :=
    funext fun y ↦ fderiv_const_apply (c := (0 : EuclideanSpace ℝ (Fin 2))) (x := y)
  refine fun t _ ↦ ⟨contDiffOn_const, TauCeti.PDE.isClassicalDivergenceFreeOn_zero Set.univ,
    TauCeti.PDE.isClassicalDivergenceFreeOn_zero Set.univ, differentiableOn_const 0,
    fun x ↦ ⟨differentiableAt_const _, ?_, ?_⟩⟩
  · simp only [Pi.zero_apply]
    rw [TauCeti.laplacian_eq_traceL, hz, hfd, fderiv_const_apply, map_zero, smul_zero, sub_zero]
  · simp [gradient]

/-- Classical planar 2D active-scalar transport equation
$\partial_t \omega + \langle v, \nabla \omega \rangle = 0$ on $I \subseteq \mathbb{R}$,
requiring time and spatial differentiability of $\omega$. -/
def IsActiveScalarTransport (I : Set ℝ)
    (ω : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin 2),
    DifferentiableAt ℝ (fun s ↦ ω s x) t ∧
    DifferentiableAt ℝ (ω t) x ∧
    deriv (fun s ↦ ω s x) t + ⟪v t x, gradient (ω t) x⟫_ℝ = 0

/-- Unfolding equality for `FluidMechanics.IsActiveScalarTransport`. -/
theorem isActiveScalarTransport_def (I : Set ℝ)
    (ω : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    IsActiveScalarTransport I ω v =
      (∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin 2),
        DifferentiableAt ℝ (fun s ↦ ω s x) t ∧
        DifferentiableAt ℝ (ω t) x ∧
        deriv (fun s ↦ ω s x) t + ⟪v t x, gradient (ω t) x⟫_ℝ = 0) := by rfl

/-- Characterization of `FluidMechanics.IsActiveScalarTransport`. -/
@[simp, grind =]
theorem isActiveScalarTransport_iff {I : Set ℝ}
    {ω : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} :
    IsActiveScalarTransport I ω v ↔
      ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin 2),
        DifferentiableAt ℝ (fun s ↦ ω s x) t ∧
        DifferentiableAt ℝ (ω t) x ∧
        deriv (fun s ↦ ω s x) t + ⟪v t x, gradient (ω t) x⟫_ℝ = 0 := by rfl

theorem isActiveScalarTransport_zero_left (I : Set ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    IsActiveScalarTransport I 0 v := by
  rw [isActiveScalarTransport_iff]
  intro t _ x
  refine ⟨differentiableAt_const _, differentiableAt_const _, ?_⟩
  simp [gradient]

/-- Any differentiable time-independent stream function $\psi$ is transported by its
perpendicular gradient $\nabla^\perp \psi$. -/
theorem isActiveScalarTransport_perpGrad2D_self (I : Set ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (hψ : Differentiable ℝ ψ) :
    IsActiveScalarTransport I (fun _ ↦ ψ) (fun _ ↦ TauCeti.PDE.perpGrad2D ψ) := by
  rw [isActiveScalarTransport_iff]
  intro t _ x
  refine ⟨differentiableAt_const _, hψ x, ?_⟩
  rw [deriv_const, zero_add, TauCeti.PDE.perpGrad2D_def,
    EuclideanSpace.inner_rotQuarterFinTwoₗᵢ_self]

/-- Weak (distributional) planar 2D active-scalar transport equation
$\partial_t \omega + \langle v, \nabla \omega \rangle = 0$ on $I \times \mathbb{R}^2$ for an
open time domain $I \subseteq \mathbb{R}$, suitable for vortex-patch solutions
$\omega(t, \cdot) = \mathbf{1}_{D_t}$: $\omega$ and $\omega v$ are locally integrable on
$I \times \mathbb{R}^2$, $v(t)$ is weakly divergence-free on $\mathbb{R}^2$ for every $t \in I$,
and $\int_{\mathbb{R} \times \mathbb{R}^2} \omega(t, x)\bigl(\partial_t \varphi(t, x) +
\langle v(t, x), \nabla_x \varphi(t, x)\rangle\bigr)\,dt\,dx = 0$ for every test function
$\varphi \in \mathcal{D}(I \times \mathbb{R}^2, \mathbb{R})$. -/
def IsWeakActiveScalarTransport (I : TopologicalSpace.Opens ℝ)
    (ω : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  LocallyIntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ω p.1 p.2)
      ((I : Set ℝ) ×ˢ Set.univ) (volume.prod volume) ∧
    LocallyIntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ω p.1 p.2 • v p.1 p.2)
      ((I : Set ℝ) ×ˢ Set.univ) (volume.prod volume) ∧
    (∀ t ∈ I, TauCeti.PDE.IsWeakDivergenceFreeOn volume ⊤ (v t)) ∧
    ∀ φ : 𝓓(⟨(I : Set ℝ) ×ˢ Set.univ, I.isOpen.prod isOpen_univ⟩, ℝ),
      ∫ p : ℝ × EuclideanSpace ℝ (Fin 2),
        ω p.1 p.2 *
          (deriv (fun s ↦ (φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (s, p.2)) p.1 +
            ⟪v p.1 p.2,
              gradient (fun y ↦ (φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (p.1, y)) p.2⟫_ℝ)
        ∂(volume.prod volume) = 0

/-- Unfolding equality for `FluidMechanics.IsWeakActiveScalarTransport`. -/
theorem isWeakActiveScalarTransport_def (I : TopologicalSpace.Opens ℝ)
    (ω : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    IsWeakActiveScalarTransport I ω v =
      (LocallyIntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ω p.1 p.2)
          ((I : Set ℝ) ×ˢ Set.univ) (volume.prod volume) ∧
        LocallyIntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ω p.1 p.2 • v p.1 p.2)
          ((I : Set ℝ) ×ˢ Set.univ) (volume.prod volume) ∧
        (∀ t ∈ I, TauCeti.PDE.IsWeakDivergenceFreeOn volume ⊤ (v t)) ∧
        ∀ φ : 𝓓(⟨(I : Set ℝ) ×ˢ Set.univ, I.isOpen.prod isOpen_univ⟩, ℝ),
          ∫ p : ℝ × EuclideanSpace ℝ (Fin 2),
            ω p.1 p.2 *
              (deriv (fun s ↦ (φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (s, p.2)) p.1 +
                ⟪v p.1 p.2,
                  gradient (fun y ↦ (φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (p.1, y)) p.2⟫_ℝ)
            ∂(volume.prod volume) = 0) := by rfl

/-- Characterization of `FluidMechanics.IsWeakActiveScalarTransport`. -/
@[simp, grind =]
theorem isWeakActiveScalarTransport_iff {I : TopologicalSpace.Opens ℝ}
    {ω : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} :
    IsWeakActiveScalarTransport I ω v ↔
      LocallyIntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ω p.1 p.2)
          ((I : Set ℝ) ×ˢ Set.univ) (volume.prod volume) ∧
        LocallyIntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ω p.1 p.2 • v p.1 p.2)
          ((I : Set ℝ) ×ˢ Set.univ) (volume.prod volume) ∧
        (∀ t ∈ I, TauCeti.PDE.IsWeakDivergenceFreeOn volume ⊤ (v t)) ∧
        ∀ φ : 𝓓(⟨(I : Set ℝ) ×ˢ Set.univ, I.isOpen.prod isOpen_univ⟩, ℝ),
          ∫ p : ℝ × EuclideanSpace ℝ (Fin 2),
            ω p.1 p.2 *
              (deriv (fun s ↦ (φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (s, p.2)) p.1 +
                ⟪v p.1 p.2,
                  gradient (fun y ↦ (φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (p.1, y)) p.2⟫_ℝ)
            ∂(volume.prod volume) = 0 := by rfl

/-- The zero scalar field $\omega = 0$ is a weak active-scalar transport solution for every
weakly divergence-free velocity field $v$. -/
theorem isWeakActiveScalarTransport_zero_left (I : TopologicalSpace.Opens ℝ)
    {v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hv : ∀ t ∈ I, TauCeti.PDE.IsWeakDivergenceFreeOn volume ⊤ (v t)) :
    IsWeakActiveScalarTransport I 0 v := by
  rw [isWeakActiveScalarTransport_iff]
  refine ⟨locallyIntegrableOn_zero, ?_, hv, fun φ ↦ by simp⟩
  simpa using (locallyIntegrableOn_zero :
    LocallyIntegrableOn (fun _ : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (0 : EuclideanSpace ℝ (Fin 2))) ((I : Set ℝ) ×ˢ Set.univ) (volume.prod volume))

end PlanarEulerAlpha

/-! ### Section 2: Planar 2D Green kernels, Biot–Savart operators, and rotating domains -/

section GreenKernelsAndRotatingDomains

/-- Whole-space 2D Euler / Newtonian Green kernel $G_E(x) = \frac{1}{2\pi} \log \|x\|$. -/
def eulerGreenKernel2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 * Real.pi)⁻¹ * Real.log ‖x‖

theorem eulerGreenKernel2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    eulerGreenKernel2D x = (2 * Real.pi)⁻¹ * Real.log ‖x‖ := by rfl

@[simp, grind =]
theorem eulerGreenKernel2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    eulerGreenKernel2D x = (2 * Real.pi)⁻¹ * Real.log ‖x‖ := by rfl

theorem eulerGreenKernel2D_zero : eulerGreenKernel2D 0 = 0 := by simp

/-- Whole-space 2D QGSW / Yukawa Green kernel
$G_{\mathrm{QGSW},\lambda}(x) = -\frac{1}{2\pi} K_0(\lambda \|x\|)$. -/
def qgswGreenKernel2D (lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(2 * Real.pi)⁻¹ * Real.besselK 0 (lam * ‖x‖)

theorem qgswGreenKernel2D_def (lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    qgswGreenKernel2D lam x = -(2 * Real.pi)⁻¹ * Real.besselK 0 (lam * ‖x‖) := by rfl

@[simp, grind =]
theorem qgswGreenKernel2D_apply (lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    qgswGreenKernel2D lam x = -(2 * Real.pi)⁻¹ * Real.besselK 0 (lam * ‖x‖) := by rfl

/-- Whole-space 2D Euler-$\alpha$ Green kernel
$G_\alpha(x) = G_E(x) - G_{\mathrm{QGSW},\alpha^{-1}}(x)$. -/
def eulerAlphaGreenKernel2D (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  eulerGreenKernel2D x - qgswGreenKernel2D α⁻¹ x

theorem eulerAlphaGreenKernel2D_def (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    eulerAlphaGreenKernel2D α x = eulerGreenKernel2D x - qgswGreenKernel2D α⁻¹ x := by rfl

@[simp, grind =]
theorem eulerAlphaGreenKernel2D_apply (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    eulerAlphaGreenKernel2D α x = eulerGreenKernel2D x - qgswGreenKernel2D α⁻¹ x := by rfl

/-- Additive formula
$G_\alpha(x) = \frac{1}{2\pi}\log\|x\| + \frac{1}{2\pi}K_0(\alpha^{-1}\|x\|)$. -/
theorem eulerAlphaGreenKernel2D_eq_add (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    eulerAlphaGreenKernel2D α x =
      (2 * Real.pi)⁻¹ * Real.log ‖x‖ + (2 * Real.pi)⁻¹ * Real.besselK 0 (α⁻¹ * ‖x‖) := by
  simp only [eulerAlphaGreenKernel2D_def, eulerGreenKernel2D_def, qgswGreenKernel2D_def]
  ring

/-- Orthogonal invariance $G_\alpha(Q x) = G_\alpha(x)$ for every linear isometry $Q$ of
$\mathbb{R}^2$. -/
theorem eulerAlphaGreenKernel2D_isometry (α : ℝ)
    (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    eulerAlphaGreenKernel2D α (Q x) = eulerAlphaGreenKernel2D α x := by
  simp only [eulerAlphaGreenKernel2D_eq_add, Q.norm_map]

/-- Planar 2D Biot–Savart stream-function potential
$\psi(x) = \int_{\mathbb{R}^2} G(x - y)\,\omega(y)\,dy$. -/
def biotSavartPotential2D (G : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ω : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ y, G (x - y) * ω y

theorem biotSavartPotential2D_def (G : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ω : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    biotSavartPotential2D G ω x = ∫ y, G (x - y) * ω y := by rfl

@[simp, grind =]
theorem biotSavartPotential2D_apply (G : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ω : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    biotSavartPotential2D G ω x = ∫ y, G (x - y) * ω y := by rfl

theorem biotSavartPotential2D_zero_kernel (ω : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    biotSavartPotential2D 0 ω x = 0 := by
  simp [biotSavartPotential2D_apply]

theorem biotSavartPotential2D_zero_vorticity (G : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    biotSavartPotential2D G 0 x = 0 := by
  simp

/-- Planar 2D Biot–Savart velocity field $u(x) = \nabla^\perp (G * \omega)(x)$. -/
def biotSavartVelocity2D (G : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ω : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  TauCeti.PDE.perpGrad2D (biotSavartPotential2D G ω) x

theorem biotSavartVelocity2D_def (G : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ω : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    biotSavartVelocity2D G ω x = TauCeti.PDE.perpGrad2D (biotSavartPotential2D G ω) x := by rfl

@[simp, grind =]
theorem biotSavartVelocity2D_apply (G : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ω : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    biotSavartVelocity2D G ω x = TauCeti.PDE.perpGrad2D (biotSavartPotential2D G ω) x := by rfl

theorem biotSavartVelocity2D_zero_kernel (ω : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    biotSavartVelocity2D 0 ω x = 0 := by
  rw [biotSavartVelocity2D_def,
    show biotSavartPotential2D 0 ω = 0 from funext (biotSavartPotential2D_zero_kernel ω),
    TauCeti.PDE.perpGrad2D_zero]

theorem biotSavartVelocity2D_zero_vorticity (G : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    biotSavartVelocity2D G 0 x = 0 := by
  rw [biotSavartVelocity2D_def,
    show biotSavartPotential2D G 0 = 0 from funext (biotSavartPotential2D_zero_vorticity G),
    TauCeti.PDE.perpGrad2D_zero]

/-- Unit-strength vortex-patch vorticity $\mathbf{1}_D$ associated with a planar set
$D \subseteq \mathbb{R}^2$. -/
def vortexPatchVorticity (D : Set (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  D.indicator (fun _ ↦ 1)

theorem vortexPatchVorticity_def (D : Set (EuclideanSpace ℝ (Fin 2))) :
    vortexPatchVorticity D = D.indicator (fun _ ↦ 1) := by rfl

@[simp, grind =]
theorem vortexPatchVorticity_apply (D : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    vortexPatchVorticity D x = D.indicator (fun _ ↦ 1) x := by rfl

@[simp]
theorem vortexPatchVorticity_empty :
    vortexPatchVorticity (∅ : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
  ext x
  simp

private lemma norm_cos_sin_euclid2 (θ : ℝ) :
    ‖WithLp.toLp 2 ![Real.cos θ, Real.sin θ]‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [Real.cos_sq_add_sin_sq]

/-- Rigidly rotating planar domain $D(t) = R_{\Omega t} D_0 \subseteq \mathbb{R}^2$ with angular
velocity $\Omega \in \mathbb{R}$, constructed via `TauCeti.PDE.linearIsometryEquivOfUnit`. -/
def rotatingPlanarDomain (Ω t : ℝ) (D₀ : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) |
    (TauCeti.PDE.linearIsometryEquivOfUnit
      (WithLp.toLp 2 ![Real.cos (Ω * t), Real.sin (Ω * t)])
      (norm_cos_sin_euclid2 (Ω * t))).symm x ∈ D₀}

theorem rotatingPlanarDomain_def (Ω t : ℝ) (D₀ : Set (EuclideanSpace ℝ (Fin 2))) :
    rotatingPlanarDomain Ω t D₀ =
      {x : EuclideanSpace ℝ (Fin 2) |
        WithLp.toLp 2
          ![Real.cos (Ω * t) * x 0 + Real.sin (Ω * t) * x 1,
            -Real.sin (Ω * t) * x 0 + Real.cos (Ω * t) * x 1] ∈ D₀} := by
  ext x
  simp [rotatingPlanarDomain, TauCeti.PDE.linearIsometryEquivOfUnit_symm_apply,
    PiLp.inner_apply, Fin.sum_univ_two, EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_zero,
    EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_one]
  ring_nf

@[simp, grind =]
theorem mem_rotatingPlanarDomain_iff (Ω t : ℝ) (D₀ : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ rotatingPlanarDomain Ω t D₀ ↔
      WithLp.toLp 2
        ![Real.cos (Ω * t) * x 0 + Real.sin (Ω * t) * x 1,
          -Real.sin (Ω * t) * x 0 + Real.cos (Ω * t) * x 1] ∈ D₀ := by
  rw [rotatingPlanarDomain_def]
  rfl

@[simp]
theorem rotatingPlanarDomain_zero (Ω : ℝ) (D₀ : Set (EuclideanSpace ℝ (Fin 2))) :
    rotatingPlanarDomain Ω 0 D₀ = D₀ := by
  ext x
  simp only [mem_rotatingPlanarDomain_iff, mul_zero, Real.cos_zero, one_mul, Real.sin_zero,
    zero_mul, add_zero, neg_zero, zero_add]
  have hx : WithLp.toLp 2 ![x 0, x 1] = x := euclideanFinTwo_ext rfl rfl
  rw [hx]

theorem rotatingPlanarDomain_add (Ω t₁ t₂ : ℝ) (D₀ : Set (EuclideanSpace ℝ (Fin 2))) :
    rotatingPlanarDomain Ω (t₁ + t₂) D₀ =
      rotatingPlanarDomain Ω t₁ (rotatingPlanarDomain Ω t₂ D₀) := by
  ext x
  simp only [mem_rotatingPlanarDomain_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_add, Real.cos_add, Real.sin_add]
  refine iff_of_eq (congrArg (· ∈ D₀) (euclideanFinTwo_ext ?_ ?_)) <;> simp <;> ring

/-- Rigidly rotating complex domain $D(t) = \{z \in \mathbb{C} \mid e^{-i \Omega t} z \in D_0\}$. -/
def rotatingComplexDomain (Ω t : ℝ) (D₀ : Set ℂ) : Set ℂ :=
  {z : ℂ | Complex.exp (-(Ω * t : ℝ) * Complex.I) * z ∈ D₀}

theorem rotatingComplexDomain_def (Ω t : ℝ) (D₀ : Set ℂ) :
    rotatingComplexDomain Ω t D₀ =
      {z : ℂ | Complex.exp (-(Ω * t : ℝ) * Complex.I) * z ∈ D₀} := by rfl

@[simp, grind =]
theorem mem_rotatingComplexDomain_iff (Ω t : ℝ) (D₀ : Set ℂ) (z : ℂ) :
    z ∈ rotatingComplexDomain Ω t D₀ ↔
      Complex.exp (-(Ω * t : ℝ) * Complex.I) * z ∈ D₀ := by rfl

@[simp]
theorem rotatingComplexDomain_zero (Ω : ℝ) (D₀ : Set ℂ) :
    rotatingComplexDomain Ω 0 D₀ = D₀ := by
  ext z
  simp

theorem rotatingComplexDomain_add (Ω t₁ t₂ : ℝ) (D₀ : Set ℂ) :
    rotatingComplexDomain Ω (t₁ + t₂) D₀ =
      rotatingComplexDomain Ω t₁ (rotatingComplexDomain Ω t₂ D₀) := by
  ext z
  simp only [mem_rotatingComplexDomain_iff]
  have hexp : Complex.exp (-(Ω * (t₁ + t₂) : ℝ) * Complex.I) * z =
      Complex.exp (-(Ω * t₂ : ℝ) * Complex.I) *
        (Complex.exp (-(Ω * t₁ : ℝ) * Complex.I) * z) := by
    rw [← mul_assoc, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
  rw [hexp]

end GreenKernelsAndRotatingDomains

/-! ### Section 3: Conformal exterior and polar radial contour dynamics operators -/

section ContourOperators

/-- Conformal exterior boundary trace $\Phi(w) = w + f(w)$ on $w \in \mathbb{S}^1$. -/
def conformalExteriorTrace (f : Circle → ℂ) (w : Circle) : ℂ :=
  (w : ℂ) + f w

theorem conformalExteriorTrace_def (f : Circle → ℂ) (w : Circle) :
    conformalExteriorTrace f w = (w : ℂ) + f w := by rfl

@[simp, grind =]
theorem conformalExteriorTrace_apply (f : Circle → ℂ) (w : Circle) :
    conformalExteriorTrace f w = (w : ℂ) + f w := by rfl

theorem conformalExteriorTrace_zero (w : Circle) :
    conformalExteriorTrace 0 w = (w : ℂ) := by
  simp

/-- 2D Euler contour integral operator
$\mathcal{I}_E[\Phi, d\Phi](w) = \frac{1}{2\pi i} \oint_{\mathbb{S}^1}
d\Phi(\tau) \log\|\Phi(w) - \Phi(\tau)\|\,d\tau$. -/
def eulerContourIntegral (Φ dΦ : Circle → ℂ) (w : Circle) : ℂ :=
  CircleAnalysis.circleLineMean
    (fun τ : Circle ↦ dΦ τ * (Real.log ‖Φ w - Φ τ‖ : ℂ))

theorem eulerContourIntegral_def (Φ dΦ : Circle → ℂ) (w : Circle) :
    eulerContourIntegral Φ dΦ w =
      CircleAnalysis.circleLineMean
        (fun τ : Circle ↦ dΦ τ * (Real.log ‖Φ w - Φ τ‖ : ℂ)) := by rfl

@[simp, grind =]
theorem eulerContourIntegral_apply (Φ dΦ : Circle → ℂ) (w : Circle) :
    eulerContourIntegral Φ dΦ w =
      CircleAnalysis.circleLineMean
        (fun τ : Circle ↦ dΦ τ * (Real.log ‖Φ w - Φ τ‖ : ℂ)) := by rfl

theorem eulerContourIntegral_zero_deriv (Φ : Circle → ℂ) (w : Circle) :
    eulerContourIntegral Φ 0 w = 0 := by
  simp

/-- 2D QGSW / Yukawa contour integral operator
$\mathcal{I}_{\mathrm{QGSW}}[\Phi, d\Phi; \alpha](w) = \frac{1}{2\pi i} \oint_{\mathbb{S}^1}
d\Phi(\tau) K_0(\alpha^{-1}\|\Phi(w) - \Phi(\tau)\|)\,d\tau$. -/
def qgswContourIntegral (Φ dΦ : Circle → ℂ) (α : ℝ) (w : Circle) : ℂ :=
  CircleAnalysis.circleLineMean
    (fun τ : Circle ↦ dΦ τ * (Real.besselK 0 (α⁻¹ * ‖Φ w - Φ τ‖) : ℂ))

theorem qgswContourIntegral_def (Φ dΦ : Circle → ℂ) (α : ℝ) (w : Circle) :
    qgswContourIntegral Φ dΦ α w =
      CircleAnalysis.circleLineMean
        (fun τ : Circle ↦ dΦ τ * (Real.besselK 0 (α⁻¹ * ‖Φ w - Φ τ‖) : ℂ)) := by rfl

@[simp, grind =]
theorem qgswContourIntegral_apply (Φ dΦ : Circle → ℂ) (α : ℝ) (w : Circle) :
    qgswContourIntegral Φ dΦ α w =
      CircleAnalysis.circleLineMean
        (fun τ : Circle ↦ dΦ τ * (Real.besselK 0 (α⁻¹ * ‖Φ w - Φ τ‖) : ℂ)) := by rfl

theorem qgswContourIntegral_zero_deriv (Φ : Circle → ℂ) (α : ℝ) (w : Circle) :
    qgswContourIntegral Φ 0 α w = 0 := by
  simp

/-- V-state contour equilibrium functional on $w \in \mathbb{S}^1$. -/
def vStateContourFunctional (Φ dΦ : Circle → ℂ) (α Ω : ℝ) (w : Circle) : ℝ :=
  (((Ω : ℂ) * Φ w + eulerContourIntegral Φ dΦ w + qgswContourIntegral Φ dΦ α w) *
    star (w : ℂ) * star (dΦ w)).im

theorem vStateContourFunctional_def (Φ dΦ : Circle → ℂ) (α Ω : ℝ) (w : Circle) :
    vStateContourFunctional Φ dΦ α Ω w =
      (((Ω : ℂ) * Φ w + eulerContourIntegral Φ dΦ w + qgswContourIntegral Φ dΦ α w) *
        star (w : ℂ) * star (dΦ w)).im := by rfl

@[simp, grind =]
theorem vStateContourFunctional_apply (Φ dΦ : Circle → ℂ) (α Ω : ℝ) (w : Circle) :
    vStateContourFunctional Φ dΦ α Ω w =
      (((Ω : ℂ) * Φ w + eulerContourIntegral Φ dΦ w + qgswContourIntegral Φ dΦ α w) *
        star (w : ℂ) * star (dΦ w)).im := by rfl

theorem vStateContourFunctional_zero_deriv (Φ : Circle → ℂ) (α Ω : ℝ) (w : Circle) :
    vStateContourFunctional Φ 0 α Ω w = 0 := by
  simp

/-- Polar radial patch parameterization $R_r(\theta) = \sqrt{1 + 2 r(\theta)}$. -/
def polarPatchRadius (r : ℝ → ℝ) (θ : ℝ) : ℝ :=
  Real.sqrt (1 + 2 * r θ)

theorem polarPatchRadius_def (r : ℝ → ℝ) (θ : ℝ) :
    polarPatchRadius r θ = Real.sqrt (1 + 2 * r θ) := by rfl

@[simp, grind =]
theorem polarPatchRadius_apply (r : ℝ → ℝ) (θ : ℝ) :
    polarPatchRadius r θ = Real.sqrt (1 + 2 * r θ) := by rfl

theorem polarPatchRadius_zero (θ : ℝ) :
    polarPatchRadius 0 θ = 1 := by
  simp

/-- Polar chord distance $d_r(\theta, \eta) = \|R_r(\theta) e^{i\theta} - R_r(\eta) e^{i\eta}\|$. -/
def polarChordDist (r : ℝ → ℝ) (θ η : ℝ) : ℝ :=
  ‖(polarPatchRadius r θ : ℂ) * Complex.exp (θ * Complex.I) -
    (polarPatchRadius r η : ℂ) * Complex.exp (η * Complex.I)‖

theorem polarChordDist_def (r : ℝ → ℝ) (θ η : ℝ) :
    polarChordDist r θ η =
      ‖(polarPatchRadius r θ : ℂ) * Complex.exp (θ * Complex.I) -
        (polarPatchRadius r η : ℂ) * Complex.exp (η * Complex.I)‖ := by rfl

@[simp, grind =]
theorem polarChordDist_apply (r : ℝ → ℝ) (θ η : ℝ) :
    polarChordDist r θ η =
      ‖(polarPatchRadius r θ : ℂ) * Complex.exp (θ * Complex.I) -
        (polarPatchRadius r η : ℂ) * Complex.exp (η * Complex.I)‖ := by rfl

theorem polarChordDist_symm (r : ℝ → ℝ) (θ η : ℝ) :
    polarChordDist r θ η = polarChordDist r η θ := by
  simp only [polarChordDist_def, norm_sub_rev]

theorem polarChordDist_self (r : ℝ → ℝ) (θ : ℝ) :
    polarChordDist r θ θ = 0 := by
  simp

private lemma norm_exp_mul_I_sub_exp_mul_I (θ η : ℝ) :
    ‖Complex.exp (θ * Complex.I) - Complex.exp (η * Complex.I)‖ =
      2 * |Real.sin ((θ - η) / 2)| := by
  set m : ℝ := (θ + η) / 2; set d : ℝ := (θ - η) / 2
  have hθ : (θ : ℂ) * Complex.I = ((m : ℂ) + (d : ℂ)) * Complex.I := by simp [m, d]; ring
  have hη : (η : ℂ) * Complex.I = ((m : ℂ) - (d : ℂ)) * Complex.I := by simp [m, d]; ring
  have hdiff : Complex.exp (θ * Complex.I) - Complex.exp (η * Complex.I) =
      Complex.exp ((m : ℂ) * Complex.I) *
        (Complex.exp ((d : ℂ) * Complex.I) - Complex.exp (((-d : ℝ) : ℂ) * Complex.I)) := by
    rw [hθ, hη, add_mul, sub_mul, Complex.exp_add, Complex.exp_sub, Complex.ofReal_neg,
      neg_mul, Complex.exp_neg]; ring
  have hsin : Complex.exp ((d : ℂ) * Complex.I) - Complex.exp (((-d : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.sin d : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring
  rw [hdiff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hsin, norm_mul,
    Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Exact unit-circle chord distance $d_0(\theta, \eta) = 2 |\sin((\theta - \eta)/2)|$. -/
theorem polarChordDist_zero (θ η : ℝ) :
    polarChordDist 0 θ η = 2 * |Real.sin ((θ - η) / 2)| := by
  simp only [polarChordDist_def, polarPatchRadius_zero, Complex.ofReal_one, one_mul]
  exact norm_exp_mul_I_sub_exp_mul_I θ η

/-- Polar angular impulse $J[r] = \frac{1}{8\pi} \int_0^{2\pi} (1 + 2 r(\theta))^2\,d\theta$. -/
def polarAngularImpulse (r : ℝ → ℝ) : ℝ :=
  (4 : ℝ)⁻¹ * (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 + 2 * r θ) ^ 2

theorem polarAngularImpulse_def (r : ℝ → ℝ) :
    polarAngularImpulse r =
      (4 : ℝ)⁻¹ * (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 + 2 * r θ) ^ 2 := by rfl

/-- Evaluation formula for `FluidMechanics.polarAngularImpulse`. -/
@[simp, grind =]
theorem polarAngularImpulse_apply (r : ℝ → ℝ) :
    polarAngularImpulse r =
      (4 : ℝ)⁻¹ * (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 + 2 * r θ) ^ 2 := by rfl

/-- Exact angular impulse $J[0] = \frac{1}{4}$ of the unit disc. -/
theorem polarAngularImpulse_zero :
    polarAngularImpulse 0 = 1 / 4 := by
  simp only [polarAngularImpulse_def, Pi.zero_apply, mul_zero, add_zero, one_pow,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

end ContourOperators

/-! ### Section 4: Exact unit-disc equilibrium and non-vacuity witnesses -/

section UnitDiscAndWitnesses

private lemma besselK_zero_le_abs_log_add (y : ℝ) :
    0 ≤ Real.besselK 0 y ∧ Real.besselK 0 y ≤ |Real.log y| + 2 := by
  rcases le_or_gt y 0 with hy | hy
  · have hnot : ¬ IntegrableOn (fun t : ℝ ↦ Real.exp (-y * Real.cosh t) * Real.cosh (0 * t))
        (Ioi 0) :=
      Real.not_integrableOn_exp_neg_mul_cosh_mul_cosh_of_nonpos 0 hy
    rw [Real.besselK_def, integral_undef hnot]
    exact ⟨le_rfl, by positivity⟩
  · refine ⟨(Real.besselK_pos 0 hy).le, ?_⟩
    set T : ℝ := max 0 (Real.log (2 / y))
    have hT_nonneg : 0 ≤ T := le_max_left _ _
    have hlog2_le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hT_le : T ≤ |Real.log y| + 1 := by
      refine max_le (by positivity) ?_
      rw [Real.log_div (by norm_num) hy.ne']
      linarith [neg_le_abs (Real.log y)]
    have hexp_T : 2 / y ≤ Real.exp T := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 / y)]
      exact Real.exp_le_exp.mpr (le_max_right _ _)
    have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-y * Real.cosh t)) (Ioi 0) := by
      simpa using Real.integrableOn_exp_neg_mul_cosh_mul_cosh 0 hy
    have hsplit : ∫ t in Ioi (0 : ℝ), Real.exp (-y * Real.cosh t) =
        (∫ t in Ioc 0 T, Real.exp (-y * Real.cosh t)) +
          (∫ t in Ioi T, Real.exp (-y * Real.cosh t)) := by
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hT_nonneg)),
        Ioc_union_Ioi_eq_Ioi hT_nonneg]
    have hpiece1 : ∫ t in Ioc 0 T, Real.exp (-y * Real.cosh t) ≤ T := by
      have hle : ∫ t in Ioc 0 T, Real.exp (-y * Real.cosh t) ≤ ∫ _ in Ioc 0 T, (1 : ℝ) :=
        setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun t _ ↦
          Real.exp_le_one_iff.mpr (by nlinarith [Real.cosh_pos t])
      simpa [Real.volume_Ioc, hT_nonneg] using hle
    have hpiece2 : ∫ t in Ioi T, Real.exp (-y * Real.cosh t) ≤ 1 := by
      have hint_dom : IntegrableOn (fun t : ℝ ↦ Real.exp T * Real.exp (-t)) (Ioi T) :=
        (integrableOn_exp_neg_Ioi T).const_mul (Real.exp T)
      have hle2 : ∫ t in Ioi T, Real.exp (-y * Real.cosh t) ≤
          ∫ t in Ioi T, Real.exp T * Real.exp (-t) := by
        refine setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi hT_nonneg))
          hint_dom measurableSet_Ioi fun t (ht : T < t) ↦ ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hs : 0 < t - T := sub_pos.mpr ht
        have hcosh : Real.exp T * Real.exp (t - T) / 2 ≤ Real.cosh t := by
          have hdecomp : t = T + (t - T) := by ring
          rw [hdecomp, Real.cosh_eq, Real.exp_add, show T + (t - T) - T = t - T by ring]
          linarith [Real.exp_pos (-(T + (t - T)))]
        have hyT : 1 ≤ y * Real.exp T / 2 := by
          have := mul_le_mul_of_nonneg_left hexp_T hy.le
          rw [mul_div_cancel₀ _ hy.ne'] at this; linarith
        have hexps : t - T ≤ Real.exp (t - T) := by linarith [Real.add_one_le_exp (t - T)]
        have hprod := mul_le_mul hyT hexps hs.le (by positivity)
        have h1 := mul_le_mul_of_nonneg_left hcosh hy.le
        linarith
      have hval : ∫ t in Ioi T, Real.exp T * Real.exp (-t) = 1 := by
        rw [integral_const_mul, integral_exp_neg_Ioi T, ← Real.exp_add, add_neg_cancel,
          Real.exp_zero]
      linarith
    have hK : Real.besselK 0 y = ∫ t in Ioi (0 : ℝ), Real.exp (-y * Real.cosh t) := by
      simp [Real.besselK_def]
    linarith

private lemma norm_one_sub_exp_mul_I (φ : ℝ) :
    ‖1 - Complex.exp (φ * Complex.I)‖ = 2 * |Real.sin (φ / 2)| := by
  have h1 : (1 : ℂ) = Complex.exp ((0 : ℝ) * Complex.I) := by simp
  rw [h1, norm_exp_mul_I_sub_exp_mul_I]
  simp only [zero_sub, neg_div, Real.sin_neg, abs_neg]

private lemma intervalIntegrable_log_norm_one_sub_exp :
    IntervalIntegrable (fun φ : ℝ ↦ Real.log ‖1 - Complex.exp (φ * Complex.I)‖)
      volume (-Real.pi) Real.pi := by
  have hsin : IntervalIntegrable (fun φ : ℝ ↦ Real.log (Real.sin (φ / 2)))
      volume (-Real.pi) Real.pi := by
    have h := (intervalIntegrable_log_sin (a := -Real.pi / 2) (b := Real.pi / 2)).comp_mul_left
      (c := (1 / 2 : ℝ)) (h := by simp) (h' := by simp)
    have hpi_eq : (-Real.pi / 2) / (1 / 2 : ℝ) = -Real.pi := by ring
    have hpi_eq2 : (Real.pi / 2) / (1 / 2 : ℝ) = Real.pi := by ring
    rw [hpi_eq, hpi_eq2] at h
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using h
  have hsum : IntervalIntegrable (fun φ : ℝ ↦ Real.log 2 + Real.log (Real.sin (φ / 2)))
      volume (-Real.pi) Real.pi :=
    intervalIntegrable_const.add hsin
  refine hsum.congr_ae ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  have hne0 : ∀ᵐ φ ∂volume, φ ≠ (0 : ℝ) := ae_iff.mpr (by simp)
  filter_upwards [hne0] with φ hφ0 hmem
  rw [uIoc_of_le (by linarith [Real.pi_pos])] at hmem
  have hsin_ne : Real.sin (φ / 2) ≠ 0 := by
    rcases lt_or_gt_of_ne hφ0 with hneg | hpos
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hmem.1])).ne
    · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hmem.2])).ne'
  rw [norm_one_sub_exp_mul_I, Real.log_mul (by norm_num) (abs_ne_zero.mpr hsin_ne), Real.log_abs]

private lemma intervalIntegrable_besselK_norm_one_sub_exp (α : ℝ) :
    IntervalIntegrable
      (fun φ : ℝ ↦ Real.besselK 0 (α⁻¹ * ‖1 - Complex.exp (φ * Complex.I)‖))
      volume (-Real.pi) Real.pi := by
  rcases le_or_gt α 0 with hα | hα
  · have hzero : (fun φ : ℝ ↦ Real.besselK 0 (α⁻¹ * ‖1 - Complex.exp (φ * Complex.I)‖)) =
        fun _ ↦ (0 : ℝ) := by
      ext φ
      have hle : α⁻¹ * ‖1 - Complex.exp (φ * Complex.I)‖ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hα) (norm_nonneg _)
      have hnot : ¬ IntegrableOn
          (fun t : ℝ ↦ Real.exp (-(α⁻¹ * ‖1 - Complex.exp (φ * Complex.I)‖) * Real.cosh t) *
            Real.cosh (0 * t)) (Ioi 0) :=
        Real.not_integrableOn_exp_neg_mul_cosh_mul_cosh_of_nonpos 0 hle
      rw [Real.besselK_def, integral_undef hnot]
    rw [hzero]
    exact intervalIntegrable_const
  · have hdom : IntervalIntegrable
        (fun φ : ℝ ↦ |Real.log α⁻¹| + |Real.log ‖1 - Complex.exp (φ * Complex.I)‖| + 2)
        volume (-Real.pi) Real.pi :=
      (intervalIntegrable_const.add intervalIntegrable_log_norm_one_sub_exp.abs).add
        intervalIntegrable_const
    have haesm : AEStronglyMeasurable
        (fun φ : ℝ ↦ Real.besselK 0 (α⁻¹ * ‖1 - Complex.exp (φ * Complex.I)‖))
        (volume.restrict (uIoc (-Real.pi) Real.pi)) := by
      set U : Set ℝ := Ioo (-Real.pi) 0 ∪ Ioo 0 Real.pi
      have hU_open : IsOpen U := isOpen_Ioo.union isOpen_Ioo
      have hcont : ContinuousOn
          (fun φ : ℝ ↦ Real.besselK 0 (α⁻¹ * ‖1 - Complex.exp (φ * Complex.I)‖)) U := by
        refine (Real.contDiffOn_besselK_Ioi 0).continuousOn.comp
          (by fun_prop) fun φ hφ ↦ ?_
        rw [mem_Ioi]
        have hsin_ne : Real.sin (φ / 2) ≠ 0 := by
          rcases hφ with h | h
          · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [h.2])
              (by linarith [h.1, Real.pi_pos])).ne
          · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1])
              (by linarith [h.2, Real.pi_pos])).ne'
        rw [norm_one_sub_exp_mul_I]
        positivity
      have hae_set : U =ᵐ[volume] uIoc (-Real.pi) Real.pi := by
        rw [uIoc_of_le (by linarith [Real.pi_pos]),
          ← Set.Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr Real.pi_pos.le) Real.pi_pos.le]
        exact Ioo_ae_eq_Ioc.union Ioo_ae_eq_Ioc
      rw [← Measure.restrict_congr_set hae_set]
      exact hcont.aestronglyMeasurable hU_open.measurableSet
    refine hdom.mono_fun haesm ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    have hne0 : ∀ᵐ φ ∂volume, φ ≠ (0 : ℝ) := ae_iff.mpr (by simp)
    filter_upwards [hne0] with φ hφ0 hmem
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at hmem
    have hsin_ne : Real.sin (φ / 2) ≠ 0 := by
      rcases lt_or_gt_of_ne hφ0 with hneg | hpos
      · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hmem.1])).ne
      · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hmem.2])).ne'
    have hr_pos : 0 < ‖1 - Complex.exp (φ * Complex.I)‖ := by
      rw [norm_one_sub_exp_mul_I]
      positivity
    obtain ⟨h0, hle⟩ := besselK_zero_le_abs_log_add (α⁻¹ * ‖1 - Complex.exp (φ * Complex.I)‖)
    rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (by positivity)]
    have hlog_eq : Real.log (α⁻¹ * ‖1 - Complex.exp (φ * Complex.I)‖) =
        Real.log α⁻¹ + Real.log ‖1 - Complex.exp (φ * Complex.I)‖ :=
      Real.log_mul (inv_ne_zero hα.ne') hr_pos.ne'
    rw [hlog_eq] at hle
    linarith [abs_add_le (Real.log α⁻¹) (Real.log ‖1 - Complex.exp (φ * Complex.I)‖)]

private lemma star_circle_exp (θ : ℝ) :
    star (Circle.exp θ : ℂ) = Complex.exp (-(θ : ℂ) * Complex.I) := by
  rw [Circle.coe_exp, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg, neg_mul]

private lemma im_circleLineMean_radial_mul_star (K : ℝ → ℝ)
    (hK : IntervalIntegrable (fun φ : ℝ ↦ K ‖1 - Complex.exp (φ * Complex.I)‖)
      volume (-Real.pi) Real.pi)
    (w : Circle) :
    (CircleAnalysis.circleLineMean (fun τ : Circle ↦ (K ‖(w : ℂ) - (τ : ℂ)‖ : ℂ)) *
      star (w : ℂ)).im = 0 := by
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective w
  rw [CircleAnalysis.circleLineMean_def, Complex.real_smul, mul_assoc,
    ← intervalIntegral.integral_mul_const]
  set F : ℝ → ℂ := fun φ ↦
    ((K ‖1 - Complex.exp (φ * Complex.I)‖ : ℝ) : ℂ) * Complex.exp (φ * Complex.I)
  have hint_shift :
      (fun θ : ℝ ↦ ((K ‖(Circle.exp θ₀ : ℂ) - (Circle.exp θ : ℂ)‖ : ℝ) : ℂ) *
        (Circle.exp θ : ℂ) * star (Circle.exp θ₀ : ℂ)) = fun θ : ℝ ↦ F (θ - θ₀) := by
    ext θ
    have hexp_mul : (Circle.exp θ : ℂ) * star (Circle.exp θ₀ : ℂ) =
        Complex.exp (((θ - θ₀ : ℝ) : ℂ) * Complex.I) := by
      rw [star_circle_exp θ₀, Circle.coe_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hnorm : ‖(Circle.exp θ₀ : ℂ) - (Circle.exp θ : ℂ)‖ =
        ‖1 - Complex.exp (((θ - θ₀ : ℝ) : ℂ) * Complex.I)‖ := by
      rw [Circle.coe_exp, Circle.coe_exp]
      have hfac : Complex.exp ((θ₀ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I) =
          Complex.exp ((θ₀ : ℂ) * Complex.I) *
            (1 - Complex.exp (((θ - θ₀ : ℝ) : ℂ) * Complex.I)) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [mul_assoc, hexp_mul, hnorm]
  rw [hint_shift]
  have hper : Function.Periodic (fun θ : ℝ ↦ F (θ - θ₀)) (2 * Real.pi) := fun θ ↦ by
    simp only [F]
    have hexp : Complex.exp (((θ + 2 * Real.pi - θ₀ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((θ - θ₀ : ℝ) : ℂ) * Complex.I) := by
      rw [show ((θ + 2 * Real.pi - θ₀ : ℝ) : ℂ) * Complex.I =
          ((θ - θ₀ : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]
  have hshift_int :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), F (θ - θ₀) = ∫ φ in (-Real.pi)..Real.pi, F φ := by
    have h1 := hper.intervalIntegral_add_eq 0 (θ₀ - Real.pi)
    rw [zero_add] at h1
    rw [h1, intervalIntegral.integral_comp_sub_right F θ₀,
      show θ₀ - Real.pi - θ₀ = -Real.pi by ring,
      show θ₀ - Real.pi + 2 * Real.pi - θ₀ = Real.pi by ring]
  rw [hshift_int]
  have hF_int : IntervalIntegrable F volume (-Real.pi) Real.pi :=
    IntervalIntegrable.mul_continuousOn
      ⟨Complex.ofRealCLM.integrable_comp hK.1, Complex.ofRealCLM.integrable_comp hK.2⟩
      (by fun_prop)
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hF_int]
  have hodd : ∀ φ : ℝ, Complex.imCLM (F (-φ)) = -Complex.imCLM (F φ) := by
    intro φ
    simp only [Complex.imCLM_apply, F, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.ofReal_neg, neg_mul]
    have hexp_im : (Complex.exp (-((φ : ℂ) * Complex.I))).im =
        -(Complex.exp ((φ : ℂ) * Complex.I)).im := by
      rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_im,
        Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    have hconj : 1 - Complex.exp (-((φ : ℂ) * Complex.I)) =
        starRingEnd ℂ (1 - Complex.exp ((φ : ℂ) * Complex.I)) := by
      rw [map_sub, map_one, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        mul_neg]
    rw [hexp_im, hconj, Complex.norm_conj]
    ring
  have hint_zero : ∫ φ in (-Real.pi)..Real.pi, Complex.imCLM (F φ) = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg (f := fun φ ↦ Complex.imCLM (F φ))
      (a := -Real.pi) (b := Real.pi)
    simp only [neg_neg, hodd, intervalIntegral.integral_neg] at hcomp
    linarith
  rw [hint_zero, mul_zero]

/-- **Exact unit-disc V-state equilibrium**: for every filter parameter $\alpha \in \mathbb{R}$,
every angular velocity $\Omega \in \mathbb{R}$, and every $w \in \mathbb{S}^1$, the unit-disc
conformal trace $\Phi(w) = w$ ($d\Phi \equiv 1$) annihilates `vStateContourFunctional`. -/
theorem vStateContourFunctional_unitDisc (α Ω : ℝ) (w : Circle) :
    vStateContourFunctional (fun w : Circle ↦ (w : ℂ)) (fun _ : Circle ↦ 1) α Ω w = 0 := by
  rw [vStateContourFunctional_def, eulerContourIntegral_def, qgswContourIntegral_def]
  simp only [one_mul, star_one, mul_one]
  rw [add_mul, add_mul, Complex.add_im, Complex.add_im]
  have h1 : ((Ω : ℂ) * (w : ℂ) * star (w : ℂ)).im = 0 := by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    have hzero : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
    rw [mul_assoc, star_circle_exp, Circle.coe_exp, ← Complex.exp_add, hzero,
      Complex.exp_zero, mul_one, Complex.ofReal_im]
  have h2 :
      (CircleAnalysis.circleLineMean (fun τ : Circle ↦ (Real.log ‖(w : ℂ) - (τ : ℂ)‖ : ℂ)) *
        star (w : ℂ)).im = 0 :=
    im_circleLineMean_radial_mul_star Real.log intervalIntegrable_log_norm_one_sub_exp w
  have h3 :
      (CircleAnalysis.circleLineMean
          (fun τ : Circle ↦ (Real.besselK 0 (α⁻¹ * ‖(w : ℂ) - (τ : ℂ)‖) : ℂ)) *
        star (w : ℂ)).im = 0 :=
    im_circleLineMean_radial_mul_star (fun r ↦ Real.besselK 0 (α⁻¹ * r))
      (intervalIntegrable_besselK_norm_one_sub_exp α) w
  rw [h1, h2, h3, zero_add, zero_add]

/-- Positive exterior bound: for $\alpha > 0$ and $\|x\| \ge 1$, the 2D Euler-$\alpha$ Green kernel
is strictly positive: $G_\alpha(x) > 0$. -/
theorem eulerAlphaGreenKernel2D_pos_of_one_le_norm {α : ℝ} (hα : 0 < α)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : 1 ≤ ‖x‖) :
    0 < eulerAlphaGreenKernel2D α x := by
  rw [eulerAlphaGreenKernel2D_eq_add]
  have hlog : 0 ≤ (2 * Real.pi)⁻¹ * Real.log ‖x‖ :=
    mul_nonneg (inv_nonneg.mpr (by positivity)) (Real.log_nonneg hx)
  have hK : 0 < Real.besselK 0 (α⁻¹ * ‖x‖) :=
    Real.besselK_pos 0 (mul_pos (inv_pos.mpr hα) (zero_lt_one.trans_le hx))
  have hKterm : 0 < (2 * Real.pi)⁻¹ * Real.besselK 0 (α⁻¹ * ‖x‖) :=
    mul_pos (inv_pos.mpr (by positivity)) hK
  linarith

/-- Non-vacuity witness for positivity of `eulerAlphaGreenKernel2D`. -/
theorem exists_eulerAlphaGreenKernel2D_pos :
    ∃ (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)), 0 < α ∧ 0 < eulerAlphaGreenKernel2D α x :=
  ⟨1, EuclideanSpace.single 0 1, zero_lt_one,
    eulerAlphaGreenKernel2D_pos_of_one_le_norm zero_lt_one (by simp)⟩

/-- Nontriviality witness for `rotatingComplexDomain`: a nonempty complex domain whose half-turn
rotation is nonempty and distinct from itself. -/
theorem exists_nontrivial_rotatingComplexDomain :
    ∃ (Ω t : ℝ) (D₀ : Set ℂ),
      D₀.Nonempty ∧ (rotatingComplexDomain Ω t D₀).Nonempty ∧
        rotatingComplexDomain Ω t D₀ ≠ D₀ := by
  refine ⟨1, Real.pi, {z : ℂ | 0 < z.re}, ⟨1, by simp⟩, ⟨-1, ?_⟩, ?_⟩
  · simp [mem_rotatingComplexDomain_iff]
  · intro heq
    have hmem : (-1 : ℂ) ∈ rotatingComplexDomain 1 Real.pi {z : ℂ | 0 < z.re} := by
      simp [mem_rotatingComplexDomain_iff]
    rw [heq] at hmem
    simp only [mem_ofPred_eq, Complex.neg_re, Complex.one_re] at hmem
    norm_num at hmem

/-- Nontriviality witness for `rotatingPlanarDomain`. -/
theorem exists_nontrivial_rotatingPlanarDomain :
    ∃ (Ω t : ℝ) (D₀ : Set (EuclideanSpace ℝ (Fin 2))),
      D₀.Nonempty ∧ (rotatingPlanarDomain Ω t D₀).Nonempty ∧
        rotatingPlanarDomain Ω t D₀ ≠ D₀ := by
  let D₀ : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0}
  refine ⟨1, Real.pi, D₀, ⟨EuclideanSpace.single 0 1, by simp [D₀]⟩,
    ⟨-EuclideanSpace.single 0 1, ?_⟩, ?_⟩
  · simp [D₀, mem_rotatingPlanarDomain_iff]
  · intro heq
    have hmem : -EuclideanSpace.single (0 : Fin 2) 1 ∈ rotatingPlanarDomain 1 Real.pi D₀ := by
      simp [D₀, mem_rotatingPlanarDomain_iff]
    rw [heq] at hmem
    simp only [D₀, mem_ofPred_eq, PiLp.neg_apply, PiLp.single_apply, Fin.isValue,
      ↓reduceIte] at hmem
    norm_num at hmem

private lemma fderiv_rotQuarterFinTwoₗᵢ (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ EuclideanSpace.rotQuarterFinTwoₗᵢ y) x v =
      EuclideanSpace.rotQuarterFinTwoₗᵢ v :=
  congrArg
    (fun f : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦ f v)
    (ContinuousLinearMap.fderiv
      (EuclideanSpace.rotQuarterFinTwoₗᵢ :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))

private lemma laplacian_rotQuarterFinTwoₗᵢ (x : EuclideanSpace ℝ (Fin 2)) :
    Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin 2) ↦ EuclideanSpace.rotQuarterFinTwoₗᵢ y) x =
      0 := by
  have hfderiv :
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ EuclideanSpace.rotQuarterFinTwoₗᵢ y) =
        fun _ ↦ (EuclideanSpace.rotQuarterFinTwoₗᵢ :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    ext y v
    exact congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u _)
      (fderiv_rotQuarterFinTwoₗᵢ y v)
  rw [TauCeti.laplacian_eq_traceL, hfderiv, fderiv_const_apply, map_zero]

private lemma jacTransposeMul_rotQuarterFinTwoₗᵢ (x : EuclideanSpace ℝ (Fin 2)) :
    jacTransposeMul (fun y ↦ EuclideanSpace.rotQuarterFinTwoₗᵢ y)
      (fun y ↦ EuclideanSpace.rotQuarterFinTwoₗᵢ y) x = x := by
  refine euclideanFinTwo_ext ?_ ?_
  · simp only [jacTransposeMul_apply_zero, fderiv_rotQuarterFinTwoₗᵢ]
    rw [EuclideanSpace.rotQuarterFinTwoₗᵢ.inner_map_map]
    simp [PiLp.inner_apply]
  · simp only [jacTransposeMul_apply_one, fderiv_rotQuarterFinTwoₗᵢ]
    rw [EuclideanSpace.rotQuarterFinTwoₗᵢ.inner_map_map]
    simp [PiLp.inner_apply]

/-- Positive witness for `IsEulerAlphaSolution`: rigid planar rotation $J x$ is an exact steady
2D Euler-$\alpha$ solution with zero modified pressure for all $\alpha \in \mathbb{R}$. -/
theorem isEulerAlphaSolution_rotQuarterFinTwoₗᵢ (α : ℝ) :
    IsEulerAlphaSolution α Set.univ
      (fun _ x ↦ EuclideanSpace.rotQuarterFinTwoₗᵢ x)
      (fun _ x ↦ EuclideanSpace.rotQuarterFinTwoₗᵢ x) 0 := by
  rw [isEulerAlphaSolution_iff]
  have hcont : ContDiffOn ℝ 2
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ EuclideanSpace.rotQuarterFinTwoₗᵢ x) Set.univ :=
    EuclideanSpace.rotQuarterFinTwoₗᵢ.contDiff.contDiffOn
  have hdiv : TauCeti.PDE.IsClassicalDivergenceFreeOn Set.univ
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ EuclideanSpace.rotQuarterFinTwoₗᵢ x) :=
    TauCeti.PDE.isClassicalDivergenceFreeOn_iff.mpr
      ⟨EuclideanSpace.rotQuarterFinTwoₗᵢ.differentiable.differentiableOn,
        fun x _ ↦ TauCeti.PDE.pointwiseDiv_rotQuarterFinTwoₗᵢ x⟩
  refine fun t _ ↦ ⟨hcont, hdiv, hdiv, differentiableOn_const 0,
    fun x ↦ ⟨differentiableAt_const _, ?_, ?_⟩⟩
  · rw [laplacian_rotQuarterFinTwoₗᵢ, smul_zero, sub_zero]
  · simp only [Pi.zero_apply, deriv_const, zero_add,
      TauCeti.PDE.directionalConvection_rotQuarterFinTwoₗᵢ_self,
      jacTransposeMul_rotQuarterFinTwoₗᵢ, neg_add_cancel]
    simp [gradient]

/-- Negative witness for `IsEulerAlphaSolution`: a constant nonzero filtered velocity paired with
zero unfiltered velocity violates the Helmholtz filter relation. -/
theorem not_isEulerAlphaSolution_witness (α : ℝ) :
    ¬ IsEulerAlphaSolution α Set.univ
      (fun _ (_ : EuclideanSpace ℝ (Fin 2)) ↦ EuclideanSpace.single 0 1) 0 0 := by
  rw [isEulerAlphaSolution_iff]
  intro h
  rcases h 0 (mem_univ 0) with ⟨_, _, _, _, hx⟩
  obtain ⟨_, hfilt, _⟩ := hx 0
  have hz : (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = fun _ ↦ 0 := rfl
  have hfd : (fderiv ℝ fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2))) =
      fun _ ↦ 0 :=
    funext fun y ↦ fderiv_const_apply (c := (0 : EuclideanSpace ℝ (Fin 2))) (x := y)
  simp only [Pi.zero_apply] at hfilt
  rw [TauCeti.laplacian_eq_traceL, hz, hfd, fderiv_const_apply, map_zero,
    smul_zero, sub_zero] at hfilt
  have hcomp := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hfilt
  simp at hcomp

/-- Negative witness for `IsEulerAlphaSolution`: a field jumping discontinuously at $t = 0$
fails time-differentiability despite satisfying totalized `deriv = 0`. -/
theorem not_isEulerAlphaSolution_jump (α : ℝ) :
    ¬ IsEulerAlphaSolution α Set.univ
      (fun t x ↦ if t = 0 then EuclideanSpace.rotQuarterFinTwoₗᵢ x else 0)
      (fun t x ↦ if t = 0 then EuclideanSpace.rotQuarterFinTwoₗᵢ x else 0) 0 := by
  rw [isEulerAlphaSolution_iff]
  intro h
  rcases h 0 (mem_univ 0) with ⟨_, _, _, _, hx⟩
  obtain ⟨hdiff, _, _⟩ := hx (EuclideanSpace.single 0 1)
  have ht1 : Tendsto
      (fun s : ℝ ↦ if s = 0 then EuclideanSpace.rotQuarterFinTwoₗᵢ (EuclideanSpace.single 0 1)
        else 0)
      (𝓝[≠] 0) (𝓝 (EuclideanSpace.rotQuarterFinTwoₗᵢ (EuclideanSpace.single 0 1))) := by
    simpa [ite_eq_left] using hdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto
      (fun s : ℝ ↦ if s = 0 then EuclideanSpace.rotQuarterFinTwoₗᵢ (EuclideanSpace.single 0 1)
        else 0)
      (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun s (hs : s ≠ 0) ↦ by simp [hs])
  have heq : EuclideanSpace.rotQuarterFinTwoₗᵢ (EuclideanSpace.single 0 1) = 0 :=
    tendsto_nhds_unique ht1 ht2
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
  simp at h1

/-- Positive witness for `IsActiveScalarTransport`: the radial profile $\|x\|^2$ is transported by
rigid planar rotation. -/
theorem isActiveScalarTransport_normSq_rotQuarterFinTwoₗᵢ :
    IsActiveScalarTransport Set.univ (fun _ x ↦ ‖x‖ ^ 2)
      (fun _ x ↦ EuclideanSpace.rotQuarterFinTwoₗᵢ x) := by
  rw [isActiveScalarTransport_iff]
  intro t _ x
  have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) = fun y ↦ ⟪id y, id y⟫_ℝ :=
    funext fun y ↦ (real_inner_self_eq_norm_sq y).symm
  have hdiffx : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x := by
    rw [hfn]; exact differentiableAt_id.inner ℝ differentiableAt_id
  refine ⟨differentiableAt_const _, hdiffx, ?_⟩
  have hgrad : gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
    refine euclideanFinTwo_ext ?_ ?_
    · rw [gradient_apply_coord _ x 0, hfn,
        (differentiableAt_id.hasFDerivAt.inner ℝ differentiableAt_id.hasFDerivAt).fderiv]
      simp [PiLp.inner_apply]; ring
    · rw [gradient_apply_coord _ x 1, hfn,
        (differentiableAt_id.hasFDerivAt.inner ℝ differentiableAt_id.hasFDerivAt).fderiv]
      simp [PiLp.inner_apply]; ring
  rw [deriv_const, zero_add, hgrad, real_inner_smul_right,
    EuclideanSpace.inner_rotQuarterFinTwoₗᵢ_self, mul_zero]

/-- Negative witness for `IsActiveScalarTransport`: linear advection of $x_0$ by unit velocity
$e_0$ has nonzero material derivative. -/
theorem not_isActiveScalarTransport_witness :
    ¬ IsActiveScalarTransport Set.univ (fun _ x ↦ x 0)
      (fun _ _ ↦ EuclideanSpace.single 0 1) := by
  rw [isActiveScalarTransport_iff]
  intro h
  obtain ⟨_, _, h0⟩ := h 0 (mem_univ 0) 0
  have hgrad : gradient (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) 0 =
      EuclideanSpace.single 0 1 := by
    have hlin : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) =
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := rfl
    refine euclideanFinTwo_ext ?_ ?_
    · rw [gradient_apply_coord _ 0 0, hlin, ContinuousLinearMap.fderiv]; simp
    · rw [gradient_apply_coord _ 0 1, hlin, ContinuousLinearMap.fderiv]; simp
  rw [deriv_const, zero_add, hgrad, EuclideanSpace.inner_single_left] at h0
  simp at h0

/-- Negative witness for `IsActiveScalarTransport`: a translating unit vortex patch fails
classical spatial differentiability on the patch boundary, preventing totalized `gradient = 0`
from accepting moving patches under arbitrary velocities. -/
theorem not_isActiveScalarTransport_movingBall
    (v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    ¬ IsActiveScalarTransport Set.univ
      (fun t ↦ vortexPatchVorticity (Metric.ball (t • EuclideanSpace.single 0 1) 1)) v := by
  rw [isActiveScalarTransport_iff]
  intro h
  obtain ⟨_, hdiffx, _⟩ := h 0 (mem_univ 0) (EuclideanSpace.single 0 1)
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦ (1 - r) • EuclideanSpace.single 0 1
  have hdiff0 : ContinuousAt (vortexPatchVorticity (Metric.ball 0 1)) (γ 0) := by
    simpa [γ] using hdiffx.continuousAt
  have hcont : ContinuousAt (fun r ↦ vortexPatchVorticity (Metric.ball 0 1) (γ r)) 0 :=
    hdiff0.comp ((continuous_const.sub continuous_id).smul continuous_const).continuousAt
  have ht1 : Tendsto (fun r ↦ vortexPatchVorticity (Metric.ball 0 1) (γ r)) (𝓝[>] 0) (𝓝 0) := by
    have hγ0 : vortexPatchVorticity (Metric.ball 0 1) (γ 0) = 0 := by
      simp [γ, vortexPatchVorticity_apply]
    have hres := hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    rwa [hγ0] at hres
  have ht2 : Tendsto (fun r ↦ vortexPatchVorticity (Metric.ball 0 1) (γ r)) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one)] with r hr
    have hsingle : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
    have hmem : γ r ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      simp only [γ, norm_smul, Real.norm_eq_abs, hsingle, mul_one]
      rw [abs_of_pos (sub_pos.mpr hr.2)]
      linarith [hr.1]
    simp [vortexPatchVorticity_apply, hmem]
  exact zero_ne_one (tendsto_nhds_unique ht1 ht2)

private lemma integral_deriv_testSlice_eq_zero {I : TopologicalSpace.Opens ℝ}
    (φ : 𝓓(⟨(I : Set ℝ) ×ˢ Set.univ, I.isOpen.prod isOpen_univ⟩, ℝ))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ t : ℝ, deriv (fun s ↦ (φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (s, x)) t = 0 := by
  let g : ℝ → ℝ := fun s ↦ (φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (s, x)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
    (φ.contDiff : ContDiff ℝ (⊤ : ℕ∞) _).comp (contDiff_id.prodMk contDiff_const)
  have hcomp : IsCompact (tsupport (φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) ∩
      (Set.univ ×ˢ ({x} : Set (EuclideanSpace ℝ (Fin 2))))) :=
    φ.hasCompactSupport.isCompact.inter_right (isClosed_univ.prod isClosed_singleton)
  have himg : IsCompact
      ((Prod.mk · x) ⁻¹' tsupport (φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)) := by
    have hsub : (Prod.mk · x) ⁻¹' tsupport (φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) =
        Prod.fst '' (tsupport (φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) ∩
          (Set.univ ×ˢ ({x} : Set (EuclideanSpace ℝ (Fin 2))))) := by
      ext t; simp only [mem_preimage, mem_image, mem_inter_iff, mem_prod, mem_univ,
        mem_singleton_iff, true_and, Prod.exists]
      exact ⟨fun ht ↦ ⟨t, x, ⟨ht, rfl⟩, rfl⟩, by rintro ⟨a, b, ⟨hab, rfl⟩, rfl⟩; exact hab⟩
    rw [hsub]; exact hcomp.image continuous_fst
  have hg_supp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact himg fun t ht ↦ by
      by_contra hnot
      have hnot' : (t, x) ∉ tsupport (φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) := hnot
      have hz : (φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (t, x) = 0 :=
        image_eq_zero_of_notMem_tsupport hnot'
      exact ht hz
  let gφ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ) := ⟨g, hg_cd, hg_supp, Set.subset_univ _⟩
  have hpt : ∀ t : ℝ, lineDeriv ℝ (gφ : ℝ → ℝ) t 1 = deriv g t := fun t ↦ by
    have hd :=
      ((hg_cd.differentiable (by simp) t).hasDerivAt.hasFDerivAt.hasLineDerivAt 1).lineDeriv
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hd
    exact hd
  simpa only [hpt] using (TestFunction.integral_lineDeriv_eq_zero gφ 1 :
    ∫ t : ℝ, lineDeriv ℝ (gφ : ℝ → ℝ) t 1 = 0)

/-- Positive non-trivial vortex-patch witness for `IsWeakActiveScalarTransport`: the stationary
unit-disc Rankine vortex patch $\mathbf{1}_{B(0, 1)}$ transported by rigid planar rotation $J x$. -/
theorem isWeakActiveScalarTransport_vortexPatch_unitDisc_rotQuarter :
    IsWeakActiveScalarTransport ⊤
      (fun _ ↦ vortexPatchVorticity (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (fun _ x ↦ EuclideanSpace.rotQuarterFinTwoₗᵢ x) := by
  rw [isWeakActiveScalarTransport_iff]
  let ω₀ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    vortexPatchVorticity (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hω_meas : Measurable ω₀ := Measurable.indicator measurable_const measurableSet_ball
  have hω_norm : ∀ x, ‖ω₀ x‖ ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 <;>
      simp [ω₀, vortexPatchVorticity_apply, hx]
  have hω_loc : LocallyIntegrable
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ω₀ p.2) (volume.prod volume) :=
    (locallyIntegrable_const (1 : ℝ)).mono (hω_meas.comp measurable_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg zero_le_one]
        exact hω_norm p.2)
  have hωv_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ω₀ x • EuclideanSpace.rotQuarterFinTwoₗᵢ x) :=
    hω_meas.smul EuclideanSpace.rotQuarterFinTwoₗᵢ.continuous.measurable
  have hωv_loc : LocallyIntegrable
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ω₀ p.2 • EuclideanSpace.rotQuarterFinTwoₗᵢ p.2)
      (volume.prod volume) := by
    refine (locallyIntegrable_const (1 : ℝ)).mono
      (hωv_meas.comp measurable_snd).aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg zero_le_one]
    by_cases hp : p.2 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    · rw [Metric.mem_ball, dist_zero_right] at hp
      simpa [ω₀, vortexPatchVorticity_apply, hp, EuclideanSpace.rotQuarterFinTwoₗᵢ.norm_map]
        using hp.le
    · simp [ω₀, vortexPatchVorticity_apply, hp]
  have hdiv : ∀ _ ∈ (⊤ : TopologicalSpace.Opens ℝ),
      TauCeti.PDE.IsWeakDivergenceFreeOn (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤
        (fun x ↦ EuclideanSpace.rotQuarterFinTwoₗᵢ x) := fun _ _ ↦
    (TauCeti.PDE.isClassicalDivergenceFreeOn_iff.mpr
      ⟨EuclideanSpace.rotQuarterFinTwoₗᵢ.differentiable.differentiableOn,
        fun x _ ↦ TauCeti.PDE.pointwiseDiv_rotQuarterFinTwoₗᵢ x⟩).isWeakDivergenceFreeOn
      EuclideanSpace.rotQuarterFinTwoₗᵢ.contDiff.contDiffOn
  refine ⟨hω_loc.locallyIntegrableOn _, hωv_loc.locallyIntegrableOn _, hdiv, fun φ ↦ ?_⟩
  let g₁ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
    deriv (fun s ↦ (φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (s, p.2)) p.1
  let g₂ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
    ⟪EuclideanSpace.rotQuarterFinTwoₗᵢ p.2,
      gradient (fun y ↦ (φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (p.1, y)) p.2⟫_ℝ
  have hg₁_eq : ∀ p : ℝ × EuclideanSpace ℝ (Fin 2),
      g₁ p = fderiv ℝ (φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) p (1, 0) := by
    intro p
    have hp : HasFDerivAt (fun s : ℝ ↦ (s, p.2))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))) p.1 :=
      (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
    exact ((φ.contDiff.differentiable (by simp) p).hasFDerivAt.comp p.1 hp).hasDerivAt.deriv
  have hg₁_cont : Continuous g₁ := by
    simp only [funext hg₁_eq]
    exact ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hg₁_supp : HasCompactSupport g₁ := by
    refine HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact fun p hp ↦ ?_
    by_contra hnot
    have hev : (φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) =ᶠ[𝓝 p] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hnot
    have hslice : (fun s ↦ (φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (s, p.2)) =ᶠ[𝓝 p.1] 0 :=
      (Continuous.prodMk_left p.2).continuousAt hev
    exact hp (by dsimp only [g₁]; simp [hslice.deriv_eq])
  have hg₂_eq : ∀ p : ℝ × EuclideanSpace ℝ (Fin 2),
      gradient (fun y ↦ (φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (p.1, y)) p.2 =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
          ((fderiv ℝ (φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) p).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2)))) := by
    intro p
    have hhid : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) p.2 := hasFDerivAt_id p.2
    have hcomp : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (p.1, y))
        ((fderiv ℝ (φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) p).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2)))) p.2 :=
      (φ.contDiff.differentiable (by simp) p).hasFDerivAt.comp p.2
        ((hasFDerivAt_const p.1 p.2).prodMk hhid)
    rw [gradient, hcomp.fderiv]
  have hg₂_cont : Continuous g₂ := by
    have hgrad_cont : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        gradient (fun y ↦ (φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (p.1, y)) p.2 := by
      simp only [funext hg₂_eq]
      refine (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp ?_
      exact ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
        (ℝ × EuclideanSpace ℝ (Fin 2)) ℝ).flip
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2)))).continuous.comp
            (φ.contDiff.continuous_fderiv (by simp))
    exact (EuclideanSpace.rotQuarterFinTwoₗᵢ.continuous.comp continuous_snd).inner hgrad_cont
  have hg₂_supp : HasCompactSupport g₂ := by
    refine HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact fun p hp ↦ ?_
    by_contra hnot
    have hev : (φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) =ᶠ[𝓝 p] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hnot
    have hslice : (fun y ↦ (φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (p.1, y)) =ᶠ[𝓝 p.2] 0 :=
      (Continuous.prodMk_right p.1).continuousAt hev
    have hg0 : gradient (fun y ↦ (φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (p.1, y)) p.2 = 0 := by
      simp [gradient, hslice.fderiv_eq]
    exact hp (by dsimp only [g₂]; rw [hg0, inner_zero_right])
  have hint₁ : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ω₀ p.2 * g₁ p)
      (volume.prod volume) :=
    (hg₁_cont.integrable_of_hasCompactSupport hg₁_supp).bdd_mul
      (hω_meas.comp measurable_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ hω_norm p.2)
  have hint₂ : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ω₀ p.2 * g₂ p)
      (volume.prod volume) :=
    (hg₂_cont.integrable_of_hasCompactSupport hg₂_supp).bdd_mul
      (hω_meas.comp measurable_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ hω_norm p.2)
  have hI₁ : ∫ p : ℝ × EuclideanSpace ℝ (Fin 2), ω₀ p.2 * g₁ p ∂(volume.prod volume) = 0 := by
    rw [integral_prod_symm _ hint₁]
    have hinner : ∀ x : EuclideanSpace ℝ (Fin 2), ∫ t : ℝ, ω₀ x * g₁ (t, x) = 0 := fun x ↦ by
      rw [integral_const_mul, integral_deriv_testSlice_eq_zero φ x, mul_zero]
    simp_rw [hinner, integral_zero]
  have hI₂ : ∫ p : ℝ × EuclideanSpace ℝ (Fin 2), ω₀ p.2 * g₂ p ∂(volume.prod volume) = 0 := by
    rw [integral_prod _ hint₂]
    have hinner : ∀ t : ℝ, ∫ x : EuclideanSpace ℝ (Fin 2), ω₀ x * g₂ (t, x) = 0 := fun t ↦ by
      have hind : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ω₀ x * g₂ (t, x)) =
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun x ↦ g₂ (t, x)) := by
        ext x
        by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 <;>
          simp [ω₀, vortexPatchVorticity_apply, hx]
      rw [hind, integral_indicator measurableSet_ball]
      exact PlanarEuler.integral_ball_zero_one_inner_rotQuarter_gradient_eq_zero
        (((φ.contDiff : ContDiff ℝ (⊤ : ℕ∞) _).comp
          (contDiff_const.prodMk contDiff_id)).of_le (by simp))
    simp_rw [hinner, integral_zero]
  change ∫ p : ℝ × EuclideanSpace ℝ (Fin 2), ω₀ p.2 * (g₁ p + g₂ p) ∂(volume.prod volume) = 0
  simp_rw [mul_add]
  rw [integral_add hint₁ hint₂, hI₁, hI₂, add_zero]

/-- Negative witness for `IsWeakActiveScalarTransport`: the linear-in-time scalar
$\omega(t, x) = t$ fails weak active-scalar transport under zero velocity. -/
theorem not_isWeakActiveScalarTransport_witness :
    ¬ IsWeakActiveScalarTransport ⊤
      (fun t (_ : EuclideanSpace ℝ (Fin 2)) ↦ t) 0 := by
  rw [isWeakActiveScalarTransport_iff]
  rintro ⟨_, _, _, htest⟩
  obtain ⟨η, _, _, hη_int⟩ := TestFunction.exists_nonneg_integral_eq_one
    (E := ℝ) (Ω := (⊤ : TopologicalSpace.Opens ℝ)) (n := (⊤ : ℕ∞)) (μ := volume)
    isOpen_univ ⟨0, mem_univ 0⟩ Subset.rfl
  obtain ⟨χ, _, _, hχ_int⟩ := TestFunction.exists_nonneg_integral_eq_one
    (E := EuclideanSpace ℝ (Fin 2)) (Ω := (⊤ : TopologicalSpace.Opens _)) (n := (⊤ : ℕ∞))
    (μ := volume) isOpen_univ ⟨0, mem_univ 0⟩ Subset.rfl
  let φ₀ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ η p.1 * χ p.2
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ₀ :=
    ((η.contDiff : ContDiff ℝ (⊤ : ℕ∞) _).comp contDiff_fst).mul
      ((χ.contDiff : ContDiff ℝ (⊤ : ℕ∞) _).comp contDiff_snd)
  have hφ_supp : HasCompactSupport φ₀ :=
    HasCompactSupport.of_support_subset_isCompact
      (η.hasCompactSupport.isCompact.prod χ.hasCompactSupport.isCompact) fun p hp ↦
        ⟨subset_tsupport _ (fun h ↦ hp (by simp [φ₀, h])),
          subset_tsupport _ (fun h ↦ hp (by simp [φ₀, h]))⟩
  let U : TopologicalSpace.Opens (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    ⟨((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ) ×ˢ Set.univ, isOpen_univ.prod isOpen_univ⟩
  let φ : 𝓓(U, ℝ) := ⟨φ₀, hφ_cd, hφ_supp, fun p _ ↦ ⟨mem_univ _, mem_univ _⟩⟩
  have hzero := htest φ
  let g₀ : ℝ → ℝ := fun t ↦ t * η t
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g₀ :=
    (contDiff_id : ContDiff ℝ (⊤ : ℕ∞) _).mul η.contDiff
  have hg_supp : HasCompactSupport g₀ := η.hasCompactSupport.mul_left
  let g : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ) := ⟨g₀, hg_cd, hg_supp, Set.subset_univ _⟩
  have hline : ∫ t : ℝ, lineDeriv ℝ (g : ℝ → ℝ) t 1 = 0 :=
    TestFunction.integral_lineDeriv_eq_zero g 1
  have hg_deriv : ∀ t : ℝ, lineDeriv ℝ (g : ℝ → ℝ) t 1 = η t + t * deriv (η : ℝ → ℝ) t := by
    intro t
    have hd : HasDerivAt g₀ (1 * η t + t * deriv (η : ℝ → ℝ) t) t :=
      (hasDerivAt_id t).mul (η.contDiff.differentiable (by simp) t).hasDerivAt
    have hld := (hd.hasFDerivAt.hasLineDerivAt 1).lineDeriv
    simpa [g, one_mul] using hld
  have hη_intable : Integrable (η : ℝ → ℝ) volume :=
    η.continuous.integrable_of_hasCompactSupport η.hasCompactSupport
  have hdη_supp : HasCompactSupport (fun t : ℝ ↦ t * deriv (η : ℝ → ℝ) t) :=
    HasCompactSupport.of_support_subset_isCompact η.hasCompactSupport.isCompact fun t ht ↦ by
      by_contra hnot
      have hev : (η : ℝ → ℝ) =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      exact ht (by simp [hev.deriv_eq])
  have htdη_intable : Integrable (fun t : ℝ ↦ t * deriv (η : ℝ → ℝ) t) volume :=
    (continuous_id.mul (η.contDiff.continuous_deriv (by simp))).integrable_of_hasCompactSupport
      hdη_supp
  simp_rw [hg_deriv] at hline
  rw [integral_add hη_intable htdη_intable, hη_int] at hline
  have htdη_val : ∫ t : ℝ, t * deriv (η : ℝ → ℝ) t = -1 := by linarith
  have hcongr :
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        p.1 * (deriv (fun s ↦ (φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (s, p.2)) p.1 +
          ⟪(0 : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) p.1 p.2,
            gradient (fun y ↦ (φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (p.1, y)) p.2⟫_ℝ)) =
        fun p ↦ (p.1 * deriv (η : ℝ → ℝ) p.1) * χ p.2 := by
    ext p
    simp only [Pi.zero_apply, inner_zero_left, add_zero]
    have hd : deriv (fun s ↦ η s * χ p.2) p.1 = deriv (η : ℝ → ℝ) p.1 * χ p.2 :=
      ((η.contDiff.differentiable (by simp) p.1).hasDerivAt.mul_const (χ p.2)).deriv
    change p.1 * deriv (fun s ↦ η s * χ p.2) p.1 = (p.1 * deriv (η : ℝ → ℝ) p.1) * χ p.2
    rw [hd, mul_assoc]
  rw [hcongr, integral_prod_mul (fun t : ℝ ↦ t * deriv (η : ℝ → ℝ) t) (fun x ↦ χ x),
    htdη_val, hχ_int, mul_one] at hzero
  norm_num at hzero

end UnitDiscAndWitnesses

end FluidMechanics
