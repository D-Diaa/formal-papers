/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.LorentzianSpacetime.EinsteinBlackHoles
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.ModelChart
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Static Spherically Symmetric 4D Lorentzian Spacetimes and Einstein Tensor

Four-dimensional static spherically symmetric Lorentzian geometry on the open coordinate domain
`staticSphericalDomain hU = {x ∈ ℝ⁴ | x₁ ∈ U ∧ x₂ ∈ (0, π)}` (`(t, r, θ, φ) = (x₀, x₁, x₂, x₃)`),
supporting general angular optical profiles and exact curvature under standard Lean axioms:

1. **Optical & static spherical metrics (`staticOpticalMetric`, `staticSphericalMetric`)**:
   smooth metrics `ds² = -f(r) dt² + f(r)⁻¹ dr² + C(r) (dθ² + sin²θ dφ²)` and `C(r) = r²`, with
   Lorentzian signature `(3, 1)` on both `f > 0` and `f < 0`.
2. **Coordinate frame, dual basis, brackets & connection**: constant vector fields
   `staticSphericalCoordVec`, basis `staticSphericalBasis`, dual bases, commuting Lie brackets
   (`mlieBracket_staticSphericalCoordVec`), and Koszul Levi-Civita connection.
3. **Curvature, Ricci, scalar, Einstein, mass profile & Schwarzschild**: closed-form Riemann,
   Ricci, scalar, and Einstein tensors, Misner–Sharp mass profile (`f(r) = 1 - 2 m(r) / r`), and
   exterior Schwarzschild vacuum solution (`Ric = 0`, `Scal = 0`, `G = 0`).

## Main declarations (`namespace Lorentzian`)

- Domain & metrics: `staticSphericalDomain`, `staticSphericalDomain_def`,
  `mem_staticSphericalDomain_iff`, `staticOpticalMetric`, `staticOpticalMetric_def`,
  `staticOpticalMetric_apply`, `staticSphericalMetric`, `staticSphericalMetric_def`,
  `staticSphericalMetric_apply`.
- Frame, dual & signature: `staticSphericalCoordVec`, `staticSphericalCoordVec_def`,
  `contMDiff_staticSphericalCoordVec`, `mdifferentiableAt_staticSphericalCoordVec`,
  `mlieBracket_staticSphericalCoordVec`, `linearIndependent_staticSphericalCoordVec`,
  `staticSphericalBasis`, `staticSphericalBasis_def`, `staticSphericalBasis_apply`,
  `staticSphericalBasis_repr`, `staticOpticalMetric_coordVec`, `staticSphericalMetric_coordVec`,
  `dualBasis_staticOpticalMetric_apply`, `dualBasis_staticSphericalMetric_apply`,
  `isLorentzianMetric_staticOpticalMetric`, `isLorentzianMetric_staticSphericalMetric`.
- Connection & curvature: `staticSphericalChristoffel`, `staticSphericalChristoffel_def`,
  `staticSphericalChristoffel_symm`, `leviCivitaConnection_staticSphericalCoordVec`,
  `staticSphericalCurv`, `staticSphericalCurv_def`, `curvatureTensor_staticSphericalCoordVec`,
  `ricciTensor_staticSphericalCoordVec`, `ricciTensor_staticSphericalMetric_apply`,
  `scalarCurvature_staticSphericalMetric`, `einsteinTensor_staticSphericalCoordVec`,
  `einsteinTensor_staticSphericalMetric_apply`,
  `einsteinTensor_staticSphericalCoordVec_massProfile`,
  `einsteinTensor_staticSphericalMetric_massProfile`, `schwarzschildMetric`,
  `schwarzschildMetric_def`, `schwarzschildMetric_apply`,
  `isLorentzianMetric_schwarzschildMetric`, `ricciTensor_schwarzschildMetric_eq_zero`,
  `scalarCurvature_schwarzschildMetric_eq_zero`, `einsteinTensor_schwarzschildMetric_eq_zero`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold TopologicalSpace
open VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Lorentzian

/-! ### 1. Domain, Coordinate Identification, Optical & Static Spherical Metrics -/

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

private def projE4 (i : Fin 4) : E4 →L[ℝ] ℝ := EuclideanSpace.proj i

private def toE4 {U : Opens E4} (x : U) : TangentSpace 𝓘(ℝ, E4) x ≃L[ℝ] E4 :=
  (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E4)) x).trans
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : E4))

private lemma toE4_apply {U : Opens E4} (x : U) (v : TangentSpace 𝓘(ℝ, E4) x) :
    toE4 x v = NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : E4)
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E4)) x v) := rfl

/-- Open 4D spherical coordinate domain `{x ∈ ℝ⁴ | x₁ ∈ U ∧ x₂ ∈ (0, π)}` for `(t, r, θ, φ)`. -/
def staticSphericalDomain {U : Set ℝ} (hU : IsOpen U) : Opens (EuclideanSpace ℝ (Fin 4)) :=
  ⟨{x : E4 | x 1 ∈ U ∧ x 2 ∈ Set.Ioo 0 Real.pi},
    (hU.preimage (projE4 1).continuous).inter (isOpen_Ioo.preimage (projE4 2).continuous)⟩

theorem staticSphericalDomain_def {U : Set ℝ} (hU : IsOpen U) :
    (staticSphericalDomain hU : Set (EuclideanSpace ℝ (Fin 4))) =
      {x : EuclideanSpace ℝ (Fin 4) | x 1 ∈ U ∧ x 2 ∈ Set.Ioo 0 Real.pi} := by rfl

@[simp, grind =] theorem mem_staticSphericalDomain_iff {U : Set ℝ} (hU : IsOpen U)
    (x : EuclideanSpace ℝ (Fin 4)) :
    x ∈ staticSphericalDomain hU ↔ x 1 ∈ U ∧ x 2 ∈ Set.Ioo 0 Real.pi := by rfl

private lemma sin_pos_of_mem_domain {U : Set ℝ} {hU : IsOpen U}
    (x : staticSphericalDomain hU) : 0 < Real.sin (x.1 2) :=
  Real.sin_pos_of_pos_of_lt_pi x.2.2.1 x.2.2.2

private lemma sin_ne_zero_of_mem_domain {U : Set ℝ} {hU : IsOpen U}
    (x : staticSphericalDomain hU) : Real.sin (x.1 2) ≠ 0 := (sin_pos_of_mem_domain x).ne'

private def staticOpticalBilinE4 (f C : ℝ → ℝ) (x : E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  (-f (x 1)) • (projE4 0).smulRight (projE4 0) +
    (f (x 1))⁻¹ • (projE4 1).smulRight (projE4 1) +
    C (x 1) • (projE4 2).smulRight (projE4 2) +
    (C (x 1) * Real.sin (x 2) ^ 2) • (projE4 3).smulRight (projE4 3)

private lemma staticOpticalBilinE4_apply (f C : ℝ → ℝ) (x u v : E4) :
    staticOpticalBilinE4 f C x u v =
      -f (x 1) * (u 0 * v 0) + (f (x 1))⁻¹ * (u 1 * v 1) +
        C (x 1) * (u 2 * v 2 + Real.sin (x 2) ^ 2 * (u 3 * v 3)) := by
  simp only [staticOpticalBilinE4, _root_.add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, projE4, EuclideanSpace.coe_proj, smul_eq_mul, neg_mul]
  ring

private lemma staticOpticalBilinE4_isSymm (f C : ℝ → ℝ) (x : E4) :
    (staticOpticalBilinE4 f C x).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, staticOpticalBilinE4_apply]; ring⟩

private lemma staticOpticalBilinE4_nondegenerate {f C : ℝ → ℝ} {x : E4}
    (hf : f (x 1) ≠ 0) (hC : C (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    (staticOpticalBilinE4 f C x).toBilinForm.Nondegenerate := by
  have hsep : ∀ u : E4, (∀ v, (staticOpticalBilinE4 f C x).toBilinForm u v = 0) → u = 0 := by
    intro u hu; ext i
    have hi := hu (EuclideanSpace.single i 1)
    simp only [ContinuousLinearMap.toBilinForm_apply, staticOpticalBilinE4_apply] at hi
    fin_cases i <;> simpa [PiLp.single_apply, hf, hC, hs] using hi
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by
    rw [(staticOpticalBilinE4_isSymm f C x).eq]; exact hv u⟩

private lemma contDiffOn_staticOpticalBilinE4 {U : Set ℝ} (hU : IsOpen U) {f C : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hf_ne : ∀ r ∈ U, f r ≠ 0) (hC : ContDiffOn ℝ ∞ C U) :
    ContDiffOn ℝ ∞ (staticOpticalBilinE4 f C) (staticSphericalDomain hU : Set E4) := by
  have hmaps1 : Set.MapsTo (fun x : E4 ↦ x 1) (staticSphericalDomain hU : Set E4) U := fun _ h ↦ h.1
  have hf_on := hf.comp (projE4 1).contDiff.contDiffOn hmaps1
  have hC_on := hC.comp (projE4 1).contDiff.contDiffOn hmaps1
  have hfinv_on := hf_on.inv fun x hx ↦ hf_ne _ hx.1
  have hsin2_on : ContDiffOn ℝ ∞ (fun x : E4 ↦ Real.sin (x 2) ^ 2)
      (staticSphericalDomain hU : Set E4) :=
    ((Real.contDiff_sin.comp (projE4 2).contDiff).pow 2).contDiffOn
  refine (((hf_on.neg.smul contDiffOn_const).add (hfinv_on.smul contDiffOn_const)).add
    (hC_on.smul contDiffOn_const)).add ((hC_on.mul hsin2_on).smul contDiffOn_const)

private def staticOpticalCLM {U : Set ℝ} (hU : IsOpen U) (f C : ℝ → ℝ)
    (x : staticSphericalDomain hU) :
    TangentSpace 𝓘(ℝ, E4) x →L[ℝ] TangentSpace 𝓘(ℝ, E4) x →L[ℝ] ℝ :=
  (toE4 x).symm.arrowCongr ((toE4 x).symm.arrowCongr (.refl ℝ ℝ)) (staticOpticalBilinE4 f C x.1)

private lemma contMDiff_openBilinSection {D : Opens E4}
    {B : E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ} (hB : ContDiffOn ℝ ∞ B (D : Set E4)) :
    let A : (x : D) → TangentSpace 𝓘(ℝ, E4) x →L[ℝ] TangentSpace 𝓘(ℝ, E4) x →L[ℝ] ℝ :=
      fun x ↦ (toE4 x).symm.arrowCongr ((toE4 x).symm.arrowCongr (.refl ℝ ℝ)) (B x.1)
    ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, E4 →L[ℝ] E4 →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E4 →L[ℝ] E4 →L[ℝ] ℝ) x (A x)) := by
  intro A x
  rw [contMDiffAt_section_iff]
  refine (((hB x.1 x.2).contDiffAt (D.isOpen.mem_nhds x.2)).contMDiffAt.comp x
    (contMDiff_subtype_val (I := 𝓘(ℝ, E4))).contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [
    (trivializationAt E4 (TangentSpace 𝓘(ℝ, E4) : D → Type _) x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E4 (TangentSpace 𝓘(ℝ, E4) : D → Type _) x),
    eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := 𝓘(ℝ, E4)) x]
    with y hyD hsymm
  have hsymm' (z : E4) :
      toE4 y ((trivializationAt E4 (TangentSpace 𝓘(ℝ, E4) : D → Type _) x).symm y z) = z := by
    have hz := hsymm z
    rw [Trivialization.symmL_apply _ hyD, TangentBundle.symmL_model_space] at hz
    rw [toE4_apply, hz]; rfl
  ext v w
  simp only [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ hyD hyD (Set.mem_univ y)]
  simp [A, Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization, hsymm']

/-- Smooth static spherically symmetric optical metric
`ds² = -f(r) dt² + (f(r))⁻¹ dr² + C(r) (dθ² + sin²θ dφ²)` on `staticSphericalDomain hU`. -/
def staticOpticalMetric {U : Set ℝ} (hU : IsOpen U) {f C : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hf_ne : ∀ r ∈ U, f r ≠ 0)
    (hC : ContDiffOn ℝ ∞ C U) (hC_ne : ∀ r ∈ U, C r ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (M := staticSphericalDomain hU) where
  toContMDiffSection := ⟨staticOpticalCLM hU f C,
    contMDiff_openBilinSection (D := staticSphericalDomain hU)
      (contDiffOn_staticOpticalBilinE4 hU hf hf_ne hC)⟩
  symm x := ⟨fun u v ↦ (staticOpticalBilinE4_isSymm f C x.1).eq (toE4 x u) (toE4 x v)⟩
  nondegenerate x := by
    have hnd := staticOpticalBilinE4_nondegenerate
      (hf_ne _ x.2.1) (hC_ne _ x.2.1) (sin_ne_zero_of_mem_domain x)
    convert hnd.congr (toE4 x).symm.toLinearEquiv using 1
    ext u v
    simp only [ContinuousLinearMap.toBilinForm_apply, LinearMap.BilinForm.congr_apply,
      ContinuousLinearEquiv.toLinearEquiv_symm, LinearEquiv.symm_symm,
      ContinuousLinearEquiv.coe_toLinearEquiv]
    rfl

theorem staticOpticalMetric_def {U : Set ℝ} (hU : IsOpen U) {f C : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hf_ne : ∀ r ∈ U, f r ≠ 0)
    (hC : ContDiffOn ℝ ∞ C U) (hC_ne : ∀ r ∈ U, C r ≠ 0)
    (x : staticSphericalDomain hU) (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    staticOpticalMetric hU hf hf_ne hC hC_ne x u v =
      -f (x.1 1) * (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x u) 0 *
        NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x v) 0) +
      (f (x.1 1))⁻¹ * (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x u) 1 *
        NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x v) 1) +
      C (x.1 1) * (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x u) 2 *
        NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x v) 2 +
        Real.sin (x.1 2) ^ 2 * (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
            (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x u) 3 *
          NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
            (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x v) 3)) :=
  staticOpticalBilinE4_apply f C x.1 (toE4 x u) (toE4 x v)

@[simp, grind =] theorem staticOpticalMetric_apply {U : Set ℝ} (hU : IsOpen U) {f C : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hf_ne : ∀ r ∈ U, f r ≠ 0)
    (hC : ContDiffOn ℝ ∞ C U) (hC_ne : ∀ r ∈ U, C r ≠ 0)
    (x : staticSphericalDomain hU) (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    staticOpticalMetric hU hf hf_ne hC hC_ne x u v =
      -f (x.1 1) * (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x u) 0 *
        NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x v) 0) +
      (f (x.1 1))⁻¹ * (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x u) 1 *
        NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x v) 1) +
      C (x.1 1) * (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x u) 2 *
        NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x v) 2 +
        Real.sin (x.1 2) ^ 2 * (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
            (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x u) 3 *
          NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
            (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x v) 3)) :=
  staticOpticalMetric_def hU hf hf_ne hC hC_ne x u v

/-- Smooth static spherically symmetric 4D metric
`ds² = -f(r) dt² + (f(r))⁻¹ dr² + r² (dθ² + sin²θ dφ²)` on `staticSphericalDomain hU`. -/
def staticSphericalMetric {U : Set ℝ} (hU : IsOpen U) (hUpos : ∀ r ∈ U, 0 < r)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hf_ne : ∀ r ∈ U, f r ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (M := staticSphericalDomain hU) :=
  staticOpticalMetric hU hf hf_ne (contDiff_id.pow 2).contDiffOn
    fun r hr ↦ pow_ne_zero 2 (hUpos r hr).ne'

theorem staticSphericalMetric_def {U : Set ℝ} (hU : IsOpen U) (hUpos : ∀ r ∈ U, 0 < r)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hf_ne : ∀ r ∈ U, f r ≠ 0) :
    staticSphericalMetric hU hUpos hf hf_ne =
      staticOpticalMetric hU hf hf_ne (contDiff_id.pow 2).contDiffOn
        fun r hr ↦ pow_ne_zero 2 (hUpos r hr).ne' := by rfl

@[simp, grind =] theorem staticSphericalMetric_apply {U : Set ℝ} (hU : IsOpen U)
    (hUpos : ∀ r ∈ U, 0 < r) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hf_ne : ∀ r ∈ U, f r ≠ 0) (x : staticSphericalDomain hU)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    staticSphericalMetric hU hUpos hf hf_ne x u v =
      -f (x.1 1) * (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x u) 0 *
        NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x v) 0) +
      (f (x.1 1))⁻¹ * (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x u) 1 *
        NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x v) 1) +
      x.1 1 ^ 2 * (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x u) 2 *
        NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x v) 2 +
        Real.sin (x.1 2) ^ 2 * (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
            (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x u) 3 *
          NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
            (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x v) 3)) :=
  staticOpticalMetric_apply hU hf hf_ne _ _ x u v

/-! ### 2. Coordinate Basis, Dual Basis, Lie Brackets, and Lorentzian Signature -/

/-- Constant `i`-th coordinate vector field `∂_i` (`∂_t, ∂_r, ∂_θ, ∂_φ`) on
`staticSphericalDomain hU`. -/
def staticSphericalCoordVec {U : Set ℝ} (hU : IsOpen U) (i : Fin 4)
    (x : staticSphericalDomain hU) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  (toE4 x).symm (EuclideanSpace.single i 1)

theorem staticSphericalCoordVec_def {U : Set ℝ} (hU : IsOpen U) (i : Fin 4)
    (x : staticSphericalDomain hU) :
    staticSphericalCoordVec hU i x =
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x).symm
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : EuclideanSpace ℝ (Fin 4))).symm
          (EuclideanSpace.single i 1)) := by rfl

private lemma toE4_staticSphericalCoordVec {U : Set ℝ} (hU : IsOpen U) (i : Fin 4)
    (x : staticSphericalDomain hU) :
    toE4 x (staticSphericalCoordVec hU i x) = EuclideanSpace.single i 1 :=
  (toE4 x).apply_symm_apply _

private lemma mpullback_constVectorField_eq {U : Set ℝ} (hU : IsOpen U) (i : Fin 4) :
    mpullback 𝓘(ℝ, E4) 𝓘(ℝ, E4) (Subtype.val : staticSphericalDomain hU → E4)
        (TauCeti.constVectorField (EuclideanSpace.single i (1 : ℝ))) =
      staticSphericalCoordVec hU i := by
  funext x
  rw [mpullback_apply, TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearMap.inverse_equiv,
    ContinuousLinearEquiv.coe_coe, TauCeti.constVectorField_apply]
  exact (staticSphericalCoordVec_def hU i x).symm

/-- Each coordinate vector field `staticSphericalCoordVec hU i` is `C^∞` on
`staticSphericalDomain hU`. -/
theorem contMDiff_staticSphericalCoordVec {U : Set ℝ} (hU : IsOpen U) (i : Fin 4) :
    CMDiff ∞ (T% (staticSphericalCoordVec hU i)) := by
  rw [← mpullback_constVectorField_eq hU i]
  exact (TauCeti.contMDiff_constVectorField (EuclideanSpace.single i (1 : ℝ))).mpullback_vectorField
    contMDiff_subtype_val
    (fun x ↦ by
      rw [TauCeti.Manifold.mfderiv_subtype_val]; exact ContinuousLinearMap.isInvertible_equiv)
    le_rfl

/-- Each coordinate vector field `staticSphericalCoordVec hU i` is differentiable at every point of
`staticSphericalDomain hU`. -/
theorem mdifferentiableAt_staticSphericalCoordVec {U : Set ℝ} (hU : IsOpen U) (i : Fin 4)
    (x : staticSphericalDomain hU) :
    MDiffAt (T% (staticSphericalCoordVec hU i)) x :=
  (contMDiff_staticSphericalCoordVec hU i x).mdifferentiableAt (by simp)

/-- All coordinate vector fields `staticSphericalCoordVec` commute: `[∂_i, ∂_j] = 0`. -/
@[simp, grind =] theorem mlieBracket_staticSphericalCoordVec {U : Set ℝ} (hU : IsOpen U)
    (i j : Fin 4) (x : staticSphericalDomain hU) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (staticSphericalCoordVec hU i) (staticSphericalCoordVec hU j) x = 0 := by
  have hconst (v : E4) :
      TauCeti.constVectorField v = (fun _ : E4 ↦ v : ∀ z : E4, TangentSpace 𝓘(ℝ, E4) z) :=
    funext fun z ↦ (TauCeti.constVectorField_apply v z).trans
      (NormedSpace.fromTangentSpace_symm_apply z v)
  rw [← mpullback_constVectorField_eq hU i, ← mpullback_constVectorField_eq hU j, hconst, hconst]
  have h := mpullback_mlieBracket (I := 𝓘(ℝ, E4)) (I' := 𝓘(ℝ, E4))
    (f := (Subtype.val : staticSphericalDomain hU → E4))
    (V := (fun _ : E4 ↦ EuclideanSpace.single i (1 : ℝ) : ∀ z : E4, TangentSpace 𝓘(ℝ, E4) z))
    (W := (fun _ : E4 ↦ EuclideanSpace.single j (1 : ℝ) : ∀ z : E4, TangentSpace 𝓘(ℝ, E4) z))
    (((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).2
      contDiffAt_const).mdifferentiableAt one_ne_zero)
    (((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).2
      contDiffAt_const).mdifferentiableAt one_ne_zero)
    (contMDiff_subtype_val (n := ∞) (x := x)) (by simp)
  rw [← h]; simp only [mpullback, mlieBracket_const_model_space, map_zero]

/-- Pointwise linear independence of `staticSphericalCoordVec` at every domain point. -/
theorem linearIndependent_staticSphericalCoordVec {U : Set ℝ} (hU : IsOpen U)
    (x : staticSphericalDomain hU) :
    LinearIndependent ℝ (fun i : Fin 4 ↦ staticSphericalCoordVec hU i x) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have h1 := congrArg (fun v ↦ (toE4 x v) i) hc
  simp only [map_sum, map_smul, map_zero, toE4_staticSphericalCoordVec] at h1
  simpa [Pi.single_apply] using h1

/-- Pointwise coordinate basis `(∂_t, ∂_r, ∂_θ, ∂_φ)` of the tangent space on
`staticSphericalDomain hU`. -/
def staticSphericalBasis {U : Set ℝ} (hU : IsOpen U) (x : staticSphericalDomain hU) :
    Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_staticSphericalCoordVec hU x)
    (by simp [TauCeti.finrank_tangentSpace])

theorem staticSphericalBasis_def {U : Set ℝ} (hU : IsOpen U) (x : staticSphericalDomain hU) :
    staticSphericalBasis hU x =
      basisOfLinearIndependentOfCardEqFinrank (linearIndependent_staticSphericalCoordVec hU x)
        (by simp [TauCeti.finrank_tangentSpace]) := by rfl

@[simp, grind =] theorem staticSphericalBasis_apply {U : Set ℝ} (hU : IsOpen U)
    (x : staticSphericalDomain hU) (i : Fin 4) :
    staticSphericalBasis hU x i = staticSphericalCoordVec hU i x := by
  simp [staticSphericalBasis_def]

@[simp, grind =] theorem staticSphericalBasis_repr {U : Set ℝ} (hU : IsOpen U)
    (x : staticSphericalDomain hU) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x)
    (i : Fin 4) :
    (staticSphericalBasis hU x).repr v i =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : EuclideanSpace ℝ (Fin 4))
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x v) i := by
  have hv : toE4 x v = ∑ j : Fin 4, ((staticSphericalBasis hU x).repr v j) •
      EuclideanSpace.single j (1 : ℝ) := by
    conv_lhs => rw [← (staticSphericalBasis hU x).sum_repr v]
    simp only [map_sum, map_smul, staticSphericalBasis_apply, toE4_staticSphericalCoordVec]
  rw [← toE4_apply]
  simpa [Pi.single_apply] using (congrArg (fun w : E4 ↦ w i) hv).symm

theorem staticOpticalMetric_coordVec {U : Set ℝ} (hU : IsOpen U) {f C : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hf_ne : ∀ r ∈ U, f r ≠ 0)
    (hC : ContDiffOn ℝ ∞ C U) (hC_ne : ∀ r ∈ U, C r ≠ 0)
    (x : staticSphericalDomain hU) (i j : Fin 4) :
    staticOpticalMetric hU hf hf_ne hC hC_ne x
        (staticSphericalCoordVec hU i x) (staticSphericalCoordVec hU j x) =
      if i = j then
        match i with
        | 0 => -f (x.1 1) | 1 => (f (x.1 1))⁻¹ | 2 => C (x.1 1)
        | 3 => C (x.1 1) * Real.sin (x.1 2) ^ 2
      else 0 := by
  rw [staticOpticalMetric_def, ← toE4_apply, ← toE4_apply,
    toE4_staticSphericalCoordVec, toE4_staticSphericalCoordVec]
  fin_cases i <;> fin_cases j <;> simp

theorem staticSphericalMetric_coordVec {U : Set ℝ} (hU : IsOpen U) (hUpos : ∀ r ∈ U, 0 < r)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hf_ne : ∀ r ∈ U, f r ≠ 0)
    (x : staticSphericalDomain hU) (i j : Fin 4) :
    staticSphericalMetric hU hUpos hf hf_ne x
        (staticSphericalCoordVec hU i x) (staticSphericalCoordVec hU j x) =
      if i = j then
        match i with
        | 0 => -f (x.1 1) | 1 => (f (x.1 1))⁻¹ | 2 => x.1 1 ^ 2
        | 3 => x.1 1 ^ 2 * Real.sin (x.1 2) ^ 2
      else 0 :=
  staticOpticalMetric_coordVec hU hf hf_ne _ _ x i j

/-- Explicit metric dual basis of `staticSphericalBasis` with respect to `staticOpticalMetric`. -/
theorem dualBasis_staticOpticalMetric_apply {U : Set ℝ} (hU : IsOpen U) {f C : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hf_ne : ∀ r ∈ U, f r ≠ 0)
    (hC : ContDiffOn ℝ ∞ C U) (hC_ne : ∀ r ∈ U, C r ≠ 0)
    (x : staticSphericalDomain hU) (i : Fin 4) :
    ((staticOpticalMetric hU hf hf_ne hC hC_ne x).toBilinForm.dualBasis
        ((staticOpticalMetric hU hf hf_ne hC hC_ne).nondegenerate x)
        (staticSphericalBasis hU x) i) =
      match i with
      | 0 => (-(f (x.1 1))⁻¹) • staticSphericalCoordVec hU 0 x
      | 1 => f (x.1 1) • staticSphericalCoordVec hU 1 x
      | 2 => (C (x.1 1))⁻¹ • staticSphericalCoordVec hU 2 x
      | 3 => (C (x.1 1) * Real.sin (x.1 2) ^ 2)⁻¹ • staticSphericalCoordVec hU 3 x := by
  set g := staticOpticalMetric hU hf hf_ne hC hC_ne
  refine congrFun (((g x).toBilinForm.dualBasis_eq_iff (g.nondegenerate x)
    (staticSphericalBasis hU x) fun j : Fin 4 ↦ match j with
    | 0 => (-(f (x.1 1))⁻¹) • staticSphericalCoordVec hU 0 x
    | 1 => f (x.1 1) • staticSphericalCoordVec hU 1 x
    | 2 => (C (x.1 1))⁻¹ • staticSphericalCoordVec hU 2 x
    | 3 => (C (x.1 1) * Real.sin (x.1 2) ^ 2)⁻¹ • staticSphericalCoordVec hU 3 x).2
    fun j k ↦ ?_) i
  have hf' : f (x.1 1) ≠ 0 := hf_ne _ x.2.1
  have hC' : C (x.1 1) ≠ 0 := hC_ne _ x.2.1
  have hsin : Real.sin (x.1 2) ≠ 0 := sin_ne_zero_of_mem_domain x
  fin_cases j <;> fin_cases k <;>
    simp only [g, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      ContinuousLinearMap.toBilinForm_apply, staticSphericalBasis_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, staticOpticalMetric_coordVec, ↓reduceIte, Fin.reduceEq,
      mul_zero] <;> field_simp [hf', hC', hsin]

/-- Explicit metric dual basis of `staticSphericalBasis` with respect to `staticSphericalMetric`.
-/
theorem dualBasis_staticSphericalMetric_apply {U : Set ℝ} (hU : IsOpen U)
    (hUpos : ∀ r ∈ U, 0 < r) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hf_ne : ∀ r ∈ U, f r ≠ 0) (x : staticSphericalDomain hU) (i : Fin 4) :
    ((staticSphericalMetric hU hUpos hf hf_ne x).toBilinForm.dualBasis
        ((staticSphericalMetric hU hUpos hf hf_ne).nondegenerate x)
        (staticSphericalBasis hU x) i) =
      match i with
      | 0 => (-(f (x.1 1))⁻¹) • staticSphericalCoordVec hU 0 x
      | 1 => f (x.1 1) • staticSphericalCoordVec hU 1 x
      | 2 => (x.1 1 ^ 2)⁻¹ • staticSphericalCoordVec hU 2 x
      | 3 => (x.1 1 ^ 2 * Real.sin (x.1 2) ^ 2)⁻¹ • staticSphericalCoordVec hU 3 x :=
  dualBasis_staticOpticalMetric_apply hU hf hf_ne _ _ x i

private lemma signature_three_one_of_frame {U : Set ℝ} {hU : IsOpen U}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E4)) (M := staticSphericalDomain hU))
    (x : staticSphericalDomain hU) (i0 : Fin 4) (v : Fin 3 → Fin 4)
    (hv : ∀ a b : Fin 3, a ≠ b → v a ≠ v b)
    (hortho : ∀ p q : Fin 4, p ≠ q →
      (g x).toBilinForm (staticSphericalCoordVec hU p x) (staticSphericalCoordVec hU q x) = 0)
    (hn : (g x).toBilinForm (staticSphericalCoordVec hU i0 x)
      (staticSphericalCoordVec hU i0 x) < 0)
    (hp : ∀ a : Fin 3, 0 < (g x).toBilinForm (staticSphericalCoordVec hU (v a) x)
      (staticSphericalCoordVec hU (v a) x)) :
    g.signature x = (3, 1) := by
  set B := (g x).toBilinForm
  have hQnd :=
    (g.nondegenerate x).toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp (g.symm x))
  have hsum : sigPos B.toQuadraticMap + sigNeg B.toQuadraticMap = 4 := by
    rw [QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _ hQnd, TauCeti.finrank_tangentSpace,
      finrank_euclideanSpace_fin]
  have h1 : 1 ≤ sigNeg B.toQuadraticMap := by
    simpa using B.card_le_sigNeg_toQuadraticMap_of_iIsOrtho
      (v := ![staticSphericalCoordVec hU i0 x])
      (LinearMap.BilinForm.iIsOrtho_def.mpr fun a b hab ↦ by
        fin_cases a; fin_cases b; exact (hab rfl).elim)
      fun a ↦ by fin_cases a; exact hn
  have h3 : 3 ≤ sigPos B.toQuadraticMap := by
    simpa using B.card_le_sigPos_toQuadraticMap_of_iIsOrtho
      (v := fun a : Fin 3 ↦ staticSphericalCoordVec hU (v a) x)
      (LinearMap.BilinForm.iIsOrtho_def.mpr fun a b hab ↦ hortho _ _ (hv a b hab))
      fun a ↦ hp a
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst]; dsimp only [B] at hsum h1 h3 ⊢; omega
  · rw [ContMDiffNondegenerateMetric.signature_snd]; dsimp only [B] at hsum h1 h3 ⊢; omega

/-- Every `staticOpticalMetric` with positive angular coefficient `C > 0` has Lorentzian
signature `(3, 1)` everywhere (on both `f > 0` and `f < 0` regions). -/
theorem isLorentzianMetric_staticOpticalMetric {U : Set ℝ} (hU : IsOpen U) {f C : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hf_ne : ∀ r ∈ U, f r ≠ 0)
    (hC : ContDiffOn ℝ ∞ C U) (hC_pos : ∀ r ∈ U, 0 < C r) :
    IsLorentzianMetric 3
      (staticOpticalMetric hU hf hf_ne hC fun r hr ↦ (hC_pos r hr).ne') := by
  rw [TauCeti.Manifold.isLorentzianMetric_iff]
  intro x
  set g := staticOpticalMetric hU hf hf_ne hC fun r hr ↦ (hC_pos r hr).ne'
  have hCr : 0 < C (x.1 1) := hC_pos _ x.2.1
  have hsin2 : 0 < Real.sin (x.1 2) ^ 2 := sq_pos_of_pos (sin_pos_of_mem_domain x)
  have hpair (i j : Fin 4) : (g x).toBilinForm (staticSphericalCoordVec hU i x)
      (staticSphericalCoordVec hU j x) =
      if i = j then match i with
        | 0 => -f (x.1 1) | 1 => (f (x.1 1))⁻¹ | 2 => C (x.1 1)
        | 3 => C (x.1 1) * Real.sin (x.1 2) ^ 2
      else 0 :=
    staticOpticalMetric_coordVec hU hf hf_ne hC (fun r hr ↦ (hC_pos r hr).ne') x i j
  have hortho (p q : Fin 4) (hpq : p ≠ q) :
      (g x).toBilinForm (staticSphericalCoordVec hU p x) (staticSphericalCoordVec hU q x) = 0 := by
    simp [hpair, hpq]
  have hCsin : 0 < C (x.1 1) * Real.sin (x.1 2) ^ 2 := mul_pos hCr hsin2
  rcases lt_or_gt_of_ne (hf_ne _ x.2.1) with hneg | hpos
  · exact signature_three_one_of_frame g x 1 ![0, 2, 3] (by decide) hortho
      (by simpa [hpair] using hneg) fun a ↦ by fin_cases a <;> simp [hpair, hneg, hCr, hCsin]
  · exact signature_three_one_of_frame g x 0 ![1, 2, 3] (by decide) hortho
      (by simpa [hpair] using hpos) fun a ↦ by fin_cases a <;> simp [hpair, hpos, hCr, hCsin]

/-- Every `staticSphericalMetric` has Lorentzian signature `(3, 1)` everywhere. -/
theorem isLorentzianMetric_staticSphericalMetric {U : Set ℝ} (hU : IsOpen U)
    (hUpos : ∀ r ∈ U, 0 < r) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hf_ne : ∀ r ∈ U, f r ≠ 0) :
    IsLorentzianMetric 3 (staticSphericalMetric hU hUpos hf hf_ne) :=
  isLorentzianMetric_staticOpticalMetric hU hf hf_ne (contDiff_id.pow 2).contDiffOn
    fun r hr ↦ pow_pos (hUpos r hr) 2

/-! ### 3. Coordinate Calculus, Christoffel Symbols, and Levi-Civita Connection -/

private lemma mvfderiv_comp_coord_staticSphericalCoordVec {U : Set ℝ} {hU : IsOpen U}
    {ψ : ℝ → ℝ} {d : ℝ} {j : Fin 4} {x : staticSphericalDomain hU}
    (hψ : HasDerivAt ψ d (x.1 j)) (i : Fin 4) :
    mvfderiv 𝓘(ℝ, E4) (fun y : staticSphericalDomain hU ↦ ψ (y.1 j)) x
        (staticSphericalCoordVec hU i x) = if i = j then d else 0 := by
  have hF : HasFDerivAt (fun z : E4 ↦ ψ (z j)) (d • projE4 j) x.1 :=
    hψ.comp_hasFDerivAt x.1 (projE4 j).hasFDerivAt
  have hsub : MDiffAt (Subtype.val : staticSphericalDomain hU → E4) x :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, E4)) (n := ∞) (x := x)).mdifferentiableAt (by simp)
  change mvfderiv 𝓘(ℝ, E4) ((fun z : E4 ↦ ψ (z j)) ∘ Subtype.val) x
      (staticSphericalCoordVec hU i x) = _
  rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt hF.differentiableAt hsub,
    mvfderiv_apply_eq_mfderiv_apply, TauCeti.Manifold.mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe, hF.fderiv]
  change d * (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : E4)
    (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E4)) x (staticSphericalCoordVec hU i x))) j = _
  rw [← toE4_apply, toE4_staticSphericalCoordVec]; simp [eq_comm]

private lemma hasDerivAt_f {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) {r : ℝ} (hr : r ∈ U) : HasDerivAt f (deriv f r) r :=
  (((hf r hr).contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt

private lemma contDiffOn_deriv_f {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (deriv f) U := hf.deriv_of_isOpen hU (by simp)

private lemma mdifferentiableAt_comp_coord {U : Set ℝ} {hU : IsOpen U} {p : Fin 4} {ψ : ℝ → ℝ}
    {x : staticSphericalDomain hU} (hψ : DifferentiableAt ℝ ψ (x.1 p)) :
    MDiffAt (fun y : staticSphericalDomain hU ↦ ψ (y.1 p)) x :=
  (hψ.comp x.1 (projE4 p).differentiableAt).mdifferentiableAt.comp x
    ((contMDiff_subtype_val (I := 𝓘(ℝ, E4)) (n := ∞) (x := x)).mdifferentiableAt (by simp))

private def metricDiagScalar (fx r s : ℝ) (m : Fin 4) : ℝ :=
  match m with | 0 => -fx | 1 => fx⁻¹ | 2 => r ^ 2 | 3 => r ^ 2 * s ^ 2

private def metricDerivScalar (fx dfx r s c : ℝ) (a p q : Fin 4) : ℝ :=
  match p, q with
  | 0, 0 => if a = 1 then -dfx else 0
  | 1, 1 => if a = 1 then -dfx / fx ^ 2 else 0
  | 2, 2 => if a = 1 then 2 * r else 0
  | 3, 3 => if a = 1 then 2 * r * s ^ 2 else if a = 2 then 2 * r ^ 2 * s * c else 0
  | _, _ => 0

private lemma mvfderiv_staticSphericalMetric_coordVec {U : Set ℝ} (hU : IsOpen U)
    (hUpos : ∀ r ∈ U, 0 < r) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hf_ne : ∀ r ∈ U, f r ≠ 0) (r p q : Fin 4) (x : staticSphericalDomain hU) :
    mvfderiv 𝓘(ℝ, E4)
        (fun y ↦ staticSphericalMetric hU hUpos hf hf_ne y
          (staticSphericalCoordVec hU p y) (staticSphericalCoordVec hU q y))
        x (staticSphericalCoordVec hU r x) =
      metricDerivScalar (f (x.1 1)) (deriv f (x.1 1)) (x.1 1)
        (Real.sin (x.1 2)) (Real.cos (x.1 2)) r p q := by
  have hfun :
      (fun y ↦ staticSphericalMetric hU hUpos hf hf_ne y
        (staticSphericalCoordVec hU p y) (staticSphericalCoordVec hU q y)) =
      fun y ↦ if p = q then match p with
        | 0 => -f (y.1 1) | 1 => (f (y.1 1))⁻¹ | 2 => y.1 1 ^ 2
        | 3 => y.1 1 ^ 2 * Real.sin (y.1 2) ^ 2
      else 0 := funext fun y ↦ staticSphericalMetric_coordVec hU hUpos hf hf_ne y p q
  rw [hfun]
  have hdf := hasDerivAt_f hU hf x.2.1
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x.1 1) (x.1 1) := by
    simpa using (hasDerivAt_id (x.1 1)).fun_pow 2
  fin_cases p <;> fin_cases q <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte, Fin.reduceEq,
      metricDerivScalar] <;>
    try rw [mvfderiv_const, zero_apply]
  · simpa using mvfderiv_comp_coord_staticSphericalCoordVec hdf.neg r
  · simpa using mvfderiv_comp_coord_staticSphericalCoordVec (hdf.inv (hf_ne _ x.2.1)) r
  · simpa using mvfderiv_comp_coord_staticSphericalCoordVec hsq r
  · have hsin2 : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2)
        (2 * Real.sin (x.1 2) * Real.cos (x.1 2)) (x.1 2) := by
      simpa [mul_assoc] using (Real.hasDerivAt_sin (x.1 2)).fun_pow 2
    have hmul := mvfderiv_fun_mul (I := 𝓘(ℝ, E4))
      (mdifferentiableAt_comp_coord hsq.differentiableAt)
      (mdifferentiableAt_comp_coord hsin2.differentiableAt)
    have hap := congrArg (fun L ↦ L (staticSphericalCoordVec hU r x)) hmul
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
      mvfderiv_comp_coord_staticSphericalCoordVec hsq r,
      mvfderiv_comp_coord_staticSphericalCoordVec hsin2 r] at hap
    exact hap.trans (by fin_cases r <;> simp <;> ring)

private lemma eq_of_forall_staticSphericalCoordVec_eq {U : Set ℝ} {hU : IsOpen U}
    (hUpos : ∀ r ∈ U, 0 < r) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hf_ne : ∀ r ∈ U, f r ≠ 0) {x : staticSphericalDomain hU} {u v : TangentSpace 𝓘(ℝ, E4) x}
    (h : ∀ k : Fin 4,
      staticSphericalMetric hU hUpos hf hf_ne x u (staticSphericalCoordVec hU k x) =
        staticSphericalMetric hU hUpos hf hf_ne x v (staticSphericalCoordVec hU k x)) :
    u = v := by
  rw [← sub_eq_zero]
  refine ((staticSphericalMetric hU hUpos hf hf_ne).nondegenerate x).1 _ fun w ↦ ?_
  rw [← (staticSphericalBasis hU x).sum_repr w]
  simp only [map_sum, map_smul, smul_eq_mul, staticSphericalBasis_apply, map_sub,
    LinearMap.sub_apply, ContinuousLinearMap.toBilinForm_apply, h, sub_self, mul_zero,
    Finset.sum_const_zero]

private def christoffelScalar (fx dfx r s c : ℝ) (k i j : Fin 4) : ℝ :=
  match k, i, j with
  | 0, 0, 1 => dfx / (2 * fx)
  | 0, 1, 0 => dfx / (2 * fx)
  | 1, 0, 0 => fx * dfx / 2
  | 1, 1, 1 => -dfx / (2 * fx)
  | 1, 2, 2 => -r * fx
  | 1, 3, 3 => -r * fx * s ^ 2
  | 2, 1, 2 => 1 / r
  | 2, 2, 1 => 1 / r
  | 2, 3, 3 => -s * c
  | 3, 1, 3 => 1 / r
  | 3, 3, 1 => 1 / r
  | 3, 2, 3 => c / s
  | 3, 3, 2 => c / s
  | _, _, _ => 0

/-- Exact closed-form Christoffel symbols `Γ^k_{ij}` of `staticSphericalMetric`. -/
def staticSphericalChristoffel (f df : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (k i j : Fin 4) : ℝ :=
  match k, i, j with
  | 0, 0, 1 => df (x 1) / (2 * f (x 1))
  | 0, 1, 0 => df (x 1) / (2 * f (x 1))
  | 1, 0, 0 => f (x 1) * df (x 1) / 2
  | 1, 1, 1 => -df (x 1) / (2 * f (x 1))
  | 1, 2, 2 => -x 1 * f (x 1)
  | 1, 3, 3 => -x 1 * f (x 1) * Real.sin (x 2) ^ 2
  | 2, 1, 2 => 1 / x 1
  | 2, 2, 1 => 1 / x 1
  | 2, 3, 3 => -Real.sin (x 2) * Real.cos (x 2)
  | 3, 1, 3 => 1 / x 1
  | 3, 3, 1 => 1 / x 1
  | 3, 2, 3 => Real.cos (x 2) / Real.sin (x 2)
  | 3, 3, 2 => Real.cos (x 2) / Real.sin (x 2)
  | _, _, _ => 0

theorem staticSphericalChristoffel_def (f df : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (k i j : Fin 4) :
    staticSphericalChristoffel f df x k i j =
      match k, i, j with
      | 0, 0, 1 => df (x 1) / (2 * f (x 1))
      | 0, 1, 0 => df (x 1) / (2 * f (x 1))
      | 1, 0, 0 => f (x 1) * df (x 1) / 2
      | 1, 1, 1 => -df (x 1) / (2 * f (x 1))
      | 1, 2, 2 => -x 1 * f (x 1)
      | 1, 3, 3 => -x 1 * f (x 1) * Real.sin (x 2) ^ 2
      | 2, 1, 2 => 1 / x 1
      | 2, 2, 1 => 1 / x 1
      | 2, 3, 3 => -Real.sin (x 2) * Real.cos (x 2)
      | 3, 1, 3 => 1 / x 1
      | 3, 3, 1 => 1 / x 1
      | 3, 2, 3 => Real.cos (x 2) / Real.sin (x 2)
      | 3, 3, 2 => Real.cos (x 2) / Real.sin (x 2)
      | _, _, _ => 0 := by rfl

private lemma staticSphericalChristoffel_eq_scalar (f df : ℝ → ℝ) (x : E4) (k i j : Fin 4) :
    staticSphericalChristoffel f df x k i j =
      christoffelScalar (f (x 1)) (df (x 1)) (x 1) (Real.sin (x 2)) (Real.cos (x 2)) k i j := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl

theorem staticSphericalChristoffel_symm (f df : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (k i j : Fin 4) :
    staticSphericalChristoffel f df x k i j = staticSphericalChristoffel f df x k j i := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl

private lemma koszulScalar_eq (fx dfx r s c : ℝ) (hfx : fx ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (k i j : Fin 4) :
    2 * ∑ m : Fin 4, christoffelScalar fx dfx r s c m i j *
        (if m = k then metricDiagScalar fx r s m else 0) =
      metricDerivScalar fx dfx r s c i j k + metricDerivScalar fx dfx r s c j k i -
        metricDerivScalar fx dfx r s c k i j := by
  simp only [Fin.sum_univ_four]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      christoffelScalar, metricDiagScalar, metricDerivScalar] <;> field_simp [hfx, hr, hs]

/-- Exact Levi-Civita covariant derivative `∇_{∂_i} ∂_j = ∑ k, Γ^k_{ij} ∂_k` for
`staticSphericalMetric` via Koszul's formula. -/
theorem leviCivitaConnection_staticSphericalCoordVec {U : Set ℝ} (hU : IsOpen U)
    (hUpos : ∀ r ∈ U, 0 < r) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hf_ne : ∀ r ∈ U, f r ≠ 0) (i j : Fin 4) (x : staticSphericalDomain hU) :
    (staticSphericalMetric hU hUpos hf hf_ne).leviCivitaConnection
        (staticSphericalCoordVec hU j) x (staticSphericalCoordVec hU i x) =
      ∑ k : Fin 4, staticSphericalChristoffel f (deriv f) x.1 k i j •
        staticSphericalCoordVec hU k x := by
  refine eq_of_forall_staticSphericalCoordVec_eq hUpos hf hf_ne fun k ↦ ?_
  have hkos := (staticSphericalMetric hU hUpos hf hf_ne).two_apply_leviCivitaConnection_eq_koszul
    (mdifferentiableAt_staticSphericalCoordVec hU i x)
    (mdifferentiableAt_staticSphericalCoordVec hU j x)
    (mdifferentiableAt_staticSphericalCoordVec hU k x)
  rw [ContMDiffNondegenerateMetric.koszul_apply,
    mvfderiv_staticSphericalMetric_coordVec hU hUpos hf hf_ne i j k x,
    mvfderiv_staticSphericalMetric_coordVec hU hUpos hf hf_ne j k i x,
    mvfderiv_staticSphericalMetric_coordVec hU hUpos hf hf_ne k i j x,
    mlieBracket_staticSphericalCoordVec, mlieBracket_staticSphericalCoordVec,
    mlieBracket_staticSphericalCoordVec] at hkos
  simp only [map_zero, zero_apply, add_zero, sub_zero] at hkos
  suffices h2 : 2 * staticSphericalMetric hU hUpos hf hf_ne x
      ((staticSphericalMetric hU hUpos hf hf_ne).leviCivitaConnection
        (staticSphericalCoordVec hU j) x (staticSphericalCoordVec hU i x))
      (staticSphericalCoordVec hU k x) = 2 * staticSphericalMetric hU hUpos hf hf_ne x
      (∑ m : Fin 4, staticSphericalChristoffel f (deriv f) x.1 m i j •
        staticSphericalCoordVec hU m x) (staticSphericalCoordVec hU k x) by linarith
  rw [hkos]
  simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul,
    staticSphericalMetric_coordVec, staticSphericalChristoffel_eq_scalar]
  have hdiag (m : Fin 4) : (if m = k then match m with
      | 0 => -f (x.1 1) | 1 => (f (x.1 1))⁻¹ | 2 => x.1 1 ^ 2
      | 3 => x.1 1 ^ 2 * Real.sin (x.1 2) ^ 2 else 0) =
      if m = k then metricDiagScalar (f (x.1 1)) (x.1 1) (Real.sin (x.1 2)) m else 0 := by
    fin_cases m <;> rfl
  simp_rw [hdiag]
  exact (koszulScalar_eq (f (x.1 1)) (deriv f (x.1 1)) (x.1 1) (Real.sin (x.1 2))
    (Real.cos (x.1 2)) (hf_ne _ x.2.1) (hUpos _ x.2.1).ne'
    (sin_ne_zero_of_mem_domain x) k i j).symm

/-! ### 4. Curvature, Ricci, Scalar Curvature, and Einstein Tensor -/

private def derivΓScalar (fx dfx ddfx r s c : ℝ) (a m j k : Fin 4) : ℝ :=
  match a, m, j, k with
  | 1, 0, 0, 1 => (ddfx * fx - dfx ^ 2) / (2 * fx ^ 2)
  | 1, 0, 1, 0 => (ddfx * fx - dfx ^ 2) / (2 * fx ^ 2)
  | 1, 1, 0, 0 => (dfx ^ 2 + fx * ddfx) / 2
  | 1, 1, 1, 1 => -(ddfx * fx - dfx ^ 2) / (2 * fx ^ 2)
  | 1, 1, 2, 2 => -(fx + r * dfx)
  | 1, 1, 3, 3 => -(fx + r * dfx) * s ^ 2
  | 2, 1, 3, 3 => -2 * r * fx * s * c
  | 1, 2, 1, 2 => -1 / r ^ 2
  | 1, 2, 2, 1 => -1 / r ^ 2
  | 2, 2, 3, 3 => -(c ^ 2 - s ^ 2)
  | 1, 3, 1, 3 => -1 / r ^ 2
  | 1, 3, 3, 1 => -1 / r ^ 2
  | 2, 3, 2, 3 => -1 / s ^ 2
  | 2, 3, 3, 2 => -1 / s ^ 2
  | _, _, _, _ => 0

private lemma christoffel_zero_case {U : Set ℝ} {hU : IsOpen U} {f : ℝ → ℝ}
    {m j k : Fin 4} {x : staticSphericalDomain hU}
    (h1 : ∀ z : E4, staticSphericalChristoffel f (deriv f) z m j k = 0)
    (h2 : ∀ a : Fin 4, derivΓScalar (f (x.1 1)) (deriv f (x.1 1))
      (deriv (deriv f) (x.1 1)) (x.1 1) (Real.sin (x.1 2)) (Real.cos (x.1 2)) a m j k = 0) :
    MDiffAt (fun y : staticSphericalDomain hU ↦
        staticSphericalChristoffel f (deriv f) y.1 m j k) x ∧
      ∀ a : Fin 4, mvfderiv 𝓘(ℝ, E4) (fun y : staticSphericalDomain hU ↦
          staticSphericalChristoffel f (deriv f) y.1 m j k) x (staticSphericalCoordVec hU a x) =
        derivΓScalar (f (x.1 1)) (deriv f (x.1 1)) (deriv (deriv f) (x.1 1)) (x.1 1)
          (Real.sin (x.1 2)) (Real.cos (x.1 2)) a m j k := by
  have hfun : (fun y : staticSphericalDomain hU ↦
      staticSphericalChristoffel f (deriv f) y.1 m j k) = fun _ ↦ 0 := funext fun y ↦ h1 y.1
  rw [hfun]; exact ⟨mdifferentiableAt_const, fun a ↦ by simp [mvfderiv_const, h2 a]⟩

private lemma christoffel_coord_case {U : Set ℝ} {hU : IsOpen U} {f : ℝ → ℝ}
    {p m j k : Fin 4} {x : staticSphericalDomain hU} {ψ : ℝ → ℝ} {d : ℝ}
    (h1 : ∀ z : E4, staticSphericalChristoffel f (deriv f) z m j k = ψ (z p))
    (hψ : HasDerivAt ψ d (x.1 p))
    (h2 : ∀ a : Fin 4, (if a = p then d else 0) = derivΓScalar (f (x.1 1)) (deriv f (x.1 1))
      (deriv (deriv f) (x.1 1)) (x.1 1) (Real.sin (x.1 2)) (Real.cos (x.1 2)) a m j k) :
    MDiffAt (fun y : staticSphericalDomain hU ↦
        staticSphericalChristoffel f (deriv f) y.1 m j k) x ∧
      ∀ a : Fin 4, mvfderiv 𝓘(ℝ, E4) (fun y : staticSphericalDomain hU ↦
          staticSphericalChristoffel f (deriv f) y.1 m j k) x (staticSphericalCoordVec hU a x) =
        derivΓScalar (f (x.1 1)) (deriv f (x.1 1)) (deriv (deriv f) (x.1 1)) (x.1 1)
          (Real.sin (x.1 2)) (Real.cos (x.1 2)) a m j k := by
  have hfun : (fun y : staticSphericalDomain hU ↦
      staticSphericalChristoffel f (deriv f) y.1 m j k) = fun y ↦ ψ (y.1 p) :=
    funext fun y ↦ h1 y.1
  rw [hfun]
  exact ⟨mdifferentiableAt_comp_coord hψ.differentiableAt, fun a ↦ by
    rw [mvfderiv_comp_coord_staticSphericalCoordVec hψ, h2]⟩

private lemma mdifferentiableAt_and_mvfderiv_christoffel {U : Set ℝ} (hU : IsOpen U)
    (hUpos : ∀ r ∈ U, 0 < r) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hf_ne : ∀ r ∈ U, f r ≠ 0) (m j k : Fin 4) (x : staticSphericalDomain hU) :
    MDiffAt (fun y : staticSphericalDomain hU ↦
        staticSphericalChristoffel f (deriv f) y.1 m j k) x ∧
      ∀ a : Fin 4, mvfderiv 𝓘(ℝ, E4) (fun y : staticSphericalDomain hU ↦
          staticSphericalChristoffel f (deriv f) y.1 m j k) x (staticSphericalCoordVec hU a x) =
        derivΓScalar (f (x.1 1)) (deriv f (x.1 1)) (deriv (deriv f) (x.1 1)) (x.1 1)
          (Real.sin (x.1 2)) (Real.cos (x.1 2)) a m j k := by
  have hr_ne : x.1 1 ≠ 0 := (hUpos _ x.2.1).ne'
  have hsin : Real.sin (x.1 2) ≠ 0 := sin_ne_zero_of_mem_domain x
  have h1 := hasDerivAt_f hU hf x.2.1
  have h2 := hasDerivAt_f hU (contDiffOn_deriv_f hU hf) x.2.1
  have h01 : HasDerivAt (fun t ↦ deriv f t / (2 * f t))
      ((deriv (deriv f) (x.1 1) * f (x.1 1) - deriv f (x.1 1) ^ 2) /
        (2 * f (x.1 1) ^ 2)) (x.1 1) := by
    convert h2.div (h1.const_mul 2) (mul_ne_zero two_ne_zero (hf_ne _ x.2.1)) using 1
    field_simp [hf_ne _ x.2.1]
  have h10 : HasDerivAt (fun t ↦ f t * deriv f t / 2)
      ((deriv f (x.1 1) ^ 2 + f (x.1 1) * deriv (deriv f) (x.1 1)) / 2) (x.1 1) := by
    convert (h1.mul h2).div_const 2 using 1; ring
  have h11 : HasDerivAt (fun t ↦ -deriv f t / (2 * f t))
      (-(deriv (deriv f) (x.1 1) * f (x.1 1) - deriv f (x.1 1) ^ 2) /
        (2 * f (x.1 1) ^ 2)) (x.1 1) := by
    rw [show (fun t ↦ -deriv f t / (2 * f t)) = -fun t ↦ deriv f t / (2 * f t) by
        ext t; simp [neg_div],
      show -(deriv (deriv f) (x.1 1) * f (x.1 1) - deriv f (x.1 1) ^ 2) / (2 * f (x.1 1) ^ 2) =
        -((deriv (deriv f) (x.1 1) * f (x.1 1) - deriv f (x.1 1) ^ 2) /
          (2 * f (x.1 1) ^ 2)) by ring]
    exact h01.neg
  have h12 : HasDerivAt (fun t ↦ -t * f t) (-(f (x.1 1) + x.1 1 * deriv f (x.1 1))) (x.1 1) := by
    rw [show (fun t ↦ -t * f t) = (-id) * f by ext t; simp,
      show -(f (x.1 1) + x.1 1 * deriv f (x.1 1)) =
        -1 * f (x.1 1) + (-id) (x.1 1) * deriv f (x.1 1) by simp; ring]
    exact (hasDerivAt_id (x.1 1)).neg.mul h1
  have h21 : HasDerivAt (fun t : ℝ ↦ 1 / t) (-1 / x.1 1 ^ 2) (x.1 1) := by
    simpa only [one_div] using (hasDerivAt_inv hr_ne).congr_deriv (by ring)
  have h23 : HasDerivAt (fun t : ℝ ↦ -Real.sin t * Real.cos t)
      (-(Real.cos (x.1 2) ^ 2 - Real.sin (x.1 2) ^ 2)) (x.1 2) := by
    rw [show (fun t : ℝ ↦ -Real.sin t * Real.cos t) = (-Real.sin) * Real.cos by ext t; simp,
      show -(Real.cos (x.1 2) ^ 2 - Real.sin (x.1 2) ^ 2) =
        -Real.cos (x.1 2) * Real.cos (x.1 2) + (-Real.sin) (x.1 2) * (-Real.sin) (x.1 2) by
          simp; ring]
    exact (Real.hasDerivAt_sin (x.1 2)).neg.mul (Real.hasDerivAt_cos (x.1 2))
  have h32 : HasDerivAt (fun t : ℝ ↦ Real.cos t / Real.sin t)
      (-1 / Real.sin (x.1 2) ^ 2) (x.1 2) := by
    have h := (Real.hasDerivAt_cos (x.1 2)).div (Real.hasDerivAt_sin (x.1 2)) hsin
    rwa [show -Real.sin (x.1 2) * Real.sin (x.1 2) - Real.cos (x.1 2) * Real.cos (x.1 2) = -1 by
      linear_combination -Real.sin_sq_add_cos_sq (x.1 2)] at h
  have hsin2 : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2)
      (2 * Real.sin (x.1 2) * Real.cos (x.1 2)) (x.1 2) := by
    simpa [mul_assoc] using (Real.hasDerivAt_sin (x.1 2)).fun_pow 2
  fin_cases m
  · fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      try exact christoffel_zero_case (fun _ ↦ rfl) (fun a ↦ by fin_cases a <;> rfl)
    · exact christoffel_coord_case (p := 1) (fun _ ↦ rfl) h01 (fun a ↦ by fin_cases a <;> rfl)
    · exact christoffel_coord_case (p := 1) (fun _ ↦ rfl) h01 (fun a ↦ by fin_cases a <;> rfl)
  · fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      try exact christoffel_zero_case (fun _ ↦ rfl) (fun a ↦ by fin_cases a <;> rfl)
    · exact christoffel_coord_case (p := 1) (fun _ ↦ rfl) h10 (fun a ↦ by fin_cases a <;> rfl)
    · exact christoffel_coord_case (p := 1) (fun _ ↦ rfl) h11 (fun a ↦ by fin_cases a <;> rfl)
    · exact christoffel_coord_case (p := 1) (fun _ ↦ rfl) h12 (fun a ↦ by fin_cases a <;> rfl)
    · have hfun : (fun y : staticSphericalDomain hU ↦
          staticSphericalChristoffel f (deriv f) y.1 1 3 3) =
          fun y ↦ (-y.1 1 * f (y.1 1)) * Real.sin (y.1 2) ^ 2 := rfl
      rw [hfun]
      have hmd1 := mdifferentiableAt_comp_coord (p := 1) h12.differentiableAt
      have hmd2 := mdifferentiableAt_comp_coord (p := 2) hsin2.differentiableAt
      refine ⟨hmd1.mul hmd2, fun a ↦ ?_⟩
      have hap := congrArg (fun L ↦ L (staticSphericalCoordVec hU a x))
        (mvfderiv_fun_mul (I := 𝓘(ℝ, E4)) hmd1 hmd2)
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
        mvfderiv_comp_coord_staticSphericalCoordVec h12 a,
        mvfderiv_comp_coord_staticSphericalCoordVec hsin2 a] at hap
      exact hap.trans (by
        fin_cases a <;> simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, derivΓScalar] <;> ring)
  · fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      try exact christoffel_zero_case (fun _ ↦ rfl) (fun a ↦ by fin_cases a <;> rfl)
    · exact christoffel_coord_case (p := 1) (fun _ ↦ rfl) h21 (fun a ↦ by fin_cases a <;> rfl)
    · exact christoffel_coord_case (p := 1) (fun _ ↦ rfl) h21 (fun a ↦ by fin_cases a <;> rfl)
    · exact christoffel_coord_case (p := 2) (fun _ ↦ rfl) h23 (fun a ↦ by fin_cases a <;> rfl)
  · fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      try exact christoffel_zero_case (fun _ ↦ rfl) (fun a ↦ by fin_cases a <;> rfl)
    · exact christoffel_coord_case (p := 1) (fun _ ↦ rfl) h21 (fun a ↦ by fin_cases a <;> rfl)
    · exact christoffel_coord_case (p := 2) (fun _ ↦ rfl) h32 (fun a ↦ by fin_cases a <;> rfl)
    · exact christoffel_coord_case (p := 1) (fun _ ↦ rfl) h21 (fun a ↦ by fin_cases a <;> rfl)
    · exact christoffel_coord_case (p := 2) (fun _ ↦ rfl) h32 (fun a ↦ by fin_cases a <;> rfl)

private lemma leviCivitaConnection_sum_smul_coordVec {U : Set ℝ} (hU : IsOpen U)
    (hUpos : ∀ r ∈ U, 0 < r) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hf_ne : ∀ r ∈ U, f r ≠ 0) {c : Fin 4 → staticSphericalDomain hU → ℝ}
    {x : staticSphericalDomain hU} (hc : ∀ s, MDiffAt (c s) x) (i : Fin 4) :
    (staticSphericalMetric hU hUpos hf hf_ne).leviCivitaConnection
        (fun y ↦ ∑ s : Fin 4, c s y • staticSphericalCoordVec hU s y) x
        (staticSphericalCoordVec hU i x) =
      ∑ l : Fin 4, (mvfderiv 𝓘(ℝ, E4) (c l) x (staticSphericalCoordVec hU i x) +
          ∑ s : Fin 4, c s x * staticSphericalChristoffel f (deriv f) x.1 l i s) •
        staticSphericalCoordVec hU l x := by
  set cov := (staticSphericalMetric hU hUpos hf hf_ne).leviCivitaConnection
  have hsum := TauCeti.Manifold.covariantDerivative_sum (s := Finset.univ)
    cov.isCovariantDerivativeOnUniv (Set.mem_univ x)
    (τ := fun s y ↦ c s y • staticSphericalCoordVec hU s y)
    fun s _ ↦ (hc s).smul_section (mdifferentiableAt_staticSphericalCoordVec hU s x)
  have hsum' : cov (fun y ↦ ∑ s : Fin 4, c s y • staticSphericalCoordVec hU s y) x =
      ∑ s : Fin 4, cov (fun y ↦ c s y • staticSphericalCoordVec hU s y) x := by
    convert hsum using 2; ext y; simp [Finset.sum_apply]
  rw [hsum', FunLike.coe_sum, Finset.sum_apply]
  have hleib (s : Fin 4) :
      cov (fun y ↦ c s y • staticSphericalCoordVec hU s y) x (staticSphericalCoordVec hU i x) =
        c s x • (∑ l : Fin 4, staticSphericalChristoffel f (deriv f) x.1 l i s •
          staticSphericalCoordVec hU l x) +
        mvfderiv 𝓘(ℝ, E4) (c s) x (staticSphericalCoordVec hU i x) •
          staticSphericalCoordVec hU s x := by
    rw [show (fun y ↦ c s y • staticSphericalCoordVec hU s y) =
        (c s • staticSphericalCoordVec hU s) from rfl,
      cov.covariantDerivative_smul_section_apply (hc s)
        (mdifferentiableAt_staticSphericalCoordVec hU s x),
      leviCivitaConnection_staticSphericalCoordVec hU hUpos hf hf_ne i s x]
  simp_rw [hleib, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, add_comm]
  rw [Finset.sum_comm]; simp_rw [← Finset.sum_add_distrib, ← Finset.sum_smul, ← add_smul]

private def riemScalar (fx dfx ddfx r s c : ℝ) (l k i j : Fin 4) : ℝ :=
  derivΓScalar fx dfx ddfx r s c i l j k - derivΓScalar fx dfx ddfx r s c j l i k +
    ∑ m : Fin 4, (christoffelScalar fx dfx r s c l i m * christoffelScalar fx dfx r s c m j k -
      christoffelScalar fx dfx r s c l j m * christoffelScalar fx dfx r s c m i k)

/-- Closed-form `(1, 3)` Riemann curvature tensor `R(∂_i, ∂_j) ∂_k` of `staticSphericalMetric`.
-/
def staticSphericalCurv {U : Set ℝ} (hU : IsOpen U) (f df ddf : ℝ → ℝ)
    (i j k : Fin 4) (x : staticSphericalDomain hU) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  match i, j, k with
  | 0, 1, 0 => (-(f (x.1 1) * ddf (x.1 1) / 2)) • staticSphericalCoordVec hU 1 x
  | 0, 1, 1 => (-(ddf (x.1 1) / (2 * f (x.1 1)))) • staticSphericalCoordVec hU 0 x
  | 1, 0, 0 => (f (x.1 1) * ddf (x.1 1) / 2) • staticSphericalCoordVec hU 1 x
  | 1, 0, 1 => (ddf (x.1 1) / (2 * f (x.1 1))) • staticSphericalCoordVec hU 0 x
  | 0, 2, 0 => (-(f (x.1 1) * df (x.1 1) / (2 * x.1 1))) • staticSphericalCoordVec hU 2 x
  | 0, 2, 2 => (-(x.1 1 * df (x.1 1) / 2)) • staticSphericalCoordVec hU 0 x
  | 2, 0, 0 => (f (x.1 1) * df (x.1 1) / (2 * x.1 1)) • staticSphericalCoordVec hU 2 x
  | 2, 0, 2 => (x.1 1 * df (x.1 1) / 2) • staticSphericalCoordVec hU 0 x
  | 0, 3, 0 => (-(f (x.1 1) * df (x.1 1) / (2 * x.1 1))) • staticSphericalCoordVec hU 3 x
  | 0, 3, 3 =>
    (-(x.1 1 * df (x.1 1) * Real.sin (x.1 2) ^ 2 / 2)) • staticSphericalCoordVec hU 0 x
  | 3, 0, 0 => (f (x.1 1) * df (x.1 1) / (2 * x.1 1)) • staticSphericalCoordVec hU 3 x
  | 3, 0, 3 =>
    (x.1 1 * df (x.1 1) * Real.sin (x.1 2) ^ 2 / 2) • staticSphericalCoordVec hU 0 x
  | 1, 2, 1 => (df (x.1 1) / (2 * x.1 1 * f (x.1 1))) • staticSphericalCoordVec hU 2 x
  | 1, 2, 2 => (-(x.1 1 * df (x.1 1) / 2)) • staticSphericalCoordVec hU 1 x
  | 2, 1, 1 => (-(df (x.1 1) / (2 * x.1 1 * f (x.1 1)))) • staticSphericalCoordVec hU 2 x
  | 2, 1, 2 => (x.1 1 * df (x.1 1) / 2) • staticSphericalCoordVec hU 1 x
  | 1, 3, 1 => (df (x.1 1) / (2 * x.1 1 * f (x.1 1))) • staticSphericalCoordVec hU 3 x
  | 1, 3, 3 =>
    (-(x.1 1 * df (x.1 1) * Real.sin (x.1 2) ^ 2 / 2)) • staticSphericalCoordVec hU 1 x
  | 3, 1, 1 => (-(df (x.1 1) / (2 * x.1 1 * f (x.1 1)))) • staticSphericalCoordVec hU 3 x
  | 3, 1, 3 =>
    (x.1 1 * df (x.1 1) * Real.sin (x.1 2) ^ 2 / 2) • staticSphericalCoordVec hU 1 x
  | 2, 3, 2 => (f (x.1 1) - 1) • staticSphericalCoordVec hU 3 x
  | 2, 3, 3 => ((1 - f (x.1 1)) * Real.sin (x.1 2) ^ 2) • staticSphericalCoordVec hU 2 x
  | 3, 2, 2 => (1 - f (x.1 1)) • staticSphericalCoordVec hU 3 x
  | 3, 2, 3 => ((f (x.1 1) - 1) * Real.sin (x.1 2) ^ 2) • staticSphericalCoordVec hU 2 x
  | _, _, _ => 0

theorem staticSphericalCurv_def {U : Set ℝ} (hU : IsOpen U) (f df ddf : ℝ → ℝ)
    (i j k : Fin 4) (x : staticSphericalDomain hU) :
    staticSphericalCurv hU f df ddf i j k x =
      match i, j, k with
      | 0, 1, 0 => (-(f (x.1 1) * ddf (x.1 1) / 2)) • staticSphericalCoordVec hU 1 x
      | 0, 1, 1 => (-(ddf (x.1 1) / (2 * f (x.1 1)))) • staticSphericalCoordVec hU 0 x
      | 1, 0, 0 => (f (x.1 1) * ddf (x.1 1) / 2) • staticSphericalCoordVec hU 1 x
      | 1, 0, 1 => (ddf (x.1 1) / (2 * f (x.1 1))) • staticSphericalCoordVec hU 0 x
      | 0, 2, 0 => (-(f (x.1 1) * df (x.1 1) / (2 * x.1 1))) • staticSphericalCoordVec hU 2 x
      | 0, 2, 2 => (-(x.1 1 * df (x.1 1) / 2)) • staticSphericalCoordVec hU 0 x
      | 2, 0, 0 => (f (x.1 1) * df (x.1 1) / (2 * x.1 1)) • staticSphericalCoordVec hU 2 x
      | 2, 0, 2 => (x.1 1 * df (x.1 1) / 2) • staticSphericalCoordVec hU 0 x
      | 0, 3, 0 => (-(f (x.1 1) * df (x.1 1) / (2 * x.1 1))) • staticSphericalCoordVec hU 3 x
      | 0, 3, 3 =>
        (-(x.1 1 * df (x.1 1) * Real.sin (x.1 2) ^ 2 / 2)) • staticSphericalCoordVec hU 0 x
      | 3, 0, 0 => (f (x.1 1) * df (x.1 1) / (2 * x.1 1)) • staticSphericalCoordVec hU 3 x
      | 3, 0, 3 =>
        (x.1 1 * df (x.1 1) * Real.sin (x.1 2) ^ 2 / 2) • staticSphericalCoordVec hU 0 x
      | 1, 2, 1 => (df (x.1 1) / (2 * x.1 1 * f (x.1 1))) • staticSphericalCoordVec hU 2 x
      | 1, 2, 2 => (-(x.1 1 * df (x.1 1) / 2)) • staticSphericalCoordVec hU 1 x
      | 2, 1, 1 => (-(df (x.1 1) / (2 * x.1 1 * f (x.1 1)))) • staticSphericalCoordVec hU 2 x
      | 2, 1, 2 => (x.1 1 * df (x.1 1) / 2) • staticSphericalCoordVec hU 1 x
      | 1, 3, 1 => (df (x.1 1) / (2 * x.1 1 * f (x.1 1))) • staticSphericalCoordVec hU 3 x
      | 1, 3, 3 =>
        (-(x.1 1 * df (x.1 1) * Real.sin (x.1 2) ^ 2 / 2)) • staticSphericalCoordVec hU 1 x
      | 3, 1, 1 => (-(df (x.1 1) / (2 * x.1 1 * f (x.1 1)))) • staticSphericalCoordVec hU 3 x
      | 3, 1, 3 =>
        (x.1 1 * df (x.1 1) * Real.sin (x.1 2) ^ 2 / 2) • staticSphericalCoordVec hU 1 x
      | 2, 3, 2 => (f (x.1 1) - 1) • staticSphericalCoordVec hU 3 x
      | 2, 3, 3 => ((1 - f (x.1 1)) * Real.sin (x.1 2) ^ 2) • staticSphericalCoordVec hU 2 x
      | 3, 2, 2 => (1 - f (x.1 1)) • staticSphericalCoordVec hU 3 x
      | 3, 2, 3 => ((f (x.1 1) - 1) * Real.sin (x.1 2) ^ 2) • staticSphericalCoordVec hU 2 x
      | _, _, _ => 0 := by rfl

private lemma staticSphericalCurv_antisymm {U : Set ℝ} (hU : IsOpen U) (f df ddf : ℝ → ℝ)
    (i j k : Fin 4) (x : staticSphericalDomain hU) :
    staticSphericalCurv hU f df ddf j i k x = -staticSphericalCurv hU f df ddf i j k x := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, staticSphericalCurv_def, neg_zero,
      ← neg_smul, neg_neg] <;>
    (congr 1; ring)

private lemma curvatureTensor_staticSphericalCoordVec_riem {U : Set ℝ} (hU : IsOpen U)
    (hUpos : ∀ r ∈ U, 0 < r) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hf_ne : ∀ r ∈ U, f r ≠ 0) (i j k : Fin 4) (x : staticSphericalDomain hU) :
    (staticSphericalMetric hU hUpos hf hf_ne).leviCivitaConnection.curvatureTensor x
        (staticSphericalCoordVec hU i x) (staticSphericalCoordVec hU j x)
        (staticSphericalCoordVec hU k x) =
      ∑ l : Fin 4,
        riemScalar (f (x.1 1)) (deriv f (x.1 1)) (deriv (deriv f) (x.1 1))
          (x.1 1) (Real.sin (x.1 2)) (Real.cos (x.1 2)) l k i j •
          staticSphericalCoordVec hU l x := by
  set g := staticSphericalMetric hU hUpos hf hf_ne
  set cov := g.leviCivitaConnection
  rw [cov.curvatureTensor_apply x (contMDiff_staticSphericalCoordVec hU i)
    (contMDiff_staticSphericalCoordVec hU j) (contMDiff_staticSphericalCoordVec hU k),
    curvatureOperator_apply, mlieBracket_staticSphericalCoordVec, map_zero, sub_zero]
  have hL (p : Fin 4) : (fun y ↦ cov (staticSphericalCoordVec hU k) y
      (staticSphericalCoordVec hU p y)) =
      fun y ↦ ∑ s : Fin 4, staticSphericalChristoffel f (deriv f) y.1 s p k •
        staticSphericalCoordVec hU s y :=
    funext fun y ↦ leviCivitaConnection_staticSphericalCoordVec hU hUpos hf hf_ne p k y
  rw [hL j, hL i,
    leviCivitaConnection_sum_smul_coordVec hU hUpos hf hf_ne
      (fun s ↦ (mdifferentiableAt_and_mvfderiv_christoffel hU hUpos hf hf_ne s j k x).1) i,
    leviCivitaConnection_sum_smul_coordVec hU hUpos hf hf_ne
      (fun s ↦ (mdifferentiableAt_and_mvfderiv_christoffel hU hUpos hf hf_ne s i k x).1) j,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← sub_smul]
  congr 1
  rw [(mdifferentiableAt_and_mvfderiv_christoffel hU hUpos hf hf_ne l j k x).2 i,
    (mdifferentiableAt_and_mvfderiv_christoffel hU hUpos hf hf_ne l i k x).2 j,
    riemScalar, add_sub_add_comm, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [staticSphericalChristoffel_eq_scalar]; ring

private lemma riemScalar_01 (fx dfx ddfx r s c : ℝ) (hfx : fx ≠ 0) (l k : Fin 4) :
    riemScalar fx dfx ddfx r s c l k 0 1 =
      match k, l with | 0, 1 => -(fx * ddfx / 2) | 1, 0 => -(ddfx / (2 * fx)) | _, _ => 0 := by
  simp only [riemScalar, Fin.sum_univ_four]
  fin_cases k <;> fin_cases l <;>
    simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      derivΓScalar, christoffelScalar] <;> field_simp [hfx] <;> ring

private lemma riemScalar_02 (fx dfx ddfx r s c : ℝ) (hfx : fx ≠ 0) (l k : Fin 4) :
    riemScalar fx dfx ddfx r s c l k 0 2 =
      match k, l with
      | 0, 2 => -(fx * dfx / (2 * r)) | 2, 0 => -(r * dfx / 2) | _, _ => 0 := by
  simp only [riemScalar, Fin.sum_univ_four]
  fin_cases k <;> fin_cases l <;>
    simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      derivΓScalar, christoffelScalar] <;> field_simp [hfx]

private lemma riemScalar_03 (fx dfx ddfx r s c : ℝ) (hfx : fx ≠ 0) (l k : Fin 4) :
    riemScalar fx dfx ddfx r s c l k 0 3 =
      match k, l with
      | 0, 3 => -(fx * dfx / (2 * r)) | 3, 0 => -(r * dfx * s ^ 2 / 2) | _, _ => 0 := by
  simp only [riemScalar, Fin.sum_univ_four]
  fin_cases k <;> fin_cases l <;>
    simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      derivΓScalar, christoffelScalar] <;> field_simp [hfx]

private lemma riemScalar_12 (fx dfx ddfx r s c : ℝ) (hfx : fx ≠ 0) (hr : r ≠ 0) (l k : Fin 4) :
    riemScalar fx dfx ddfx r s c l k 1 2 =
      match k, l with
      | 1, 2 => dfx / (2 * r * fx) | 2, 1 => -(r * dfx / 2) | _, _ => 0 := by
  simp only [riemScalar, Fin.sum_univ_four]
  fin_cases k <;> fin_cases l <;>
    simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      derivΓScalar, christoffelScalar] <;> field_simp [hfx, hr] <;> ring

private lemma riemScalar_13 (fx dfx ddfx r s c : ℝ) (hfx : fx ≠ 0) (hr : r ≠ 0) (l k : Fin 4) :
    riemScalar fx dfx ddfx r s c l k 1 3 =
      match k, l with
      | 1, 3 => dfx / (2 * r * fx) | 3, 1 => -(r * dfx * s ^ 2 / 2) | _, _ => 0 := by
  simp only [riemScalar, Fin.sum_univ_four]
  fin_cases k <;> fin_cases l <;>
    simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      derivΓScalar, christoffelScalar] <;> field_simp [hfx, hr] <;> ring

private lemma riemScalar_23 (fx dfx ddfx r s c : ℝ) (hr : r ≠ 0) (hs : s ≠ 0)
    (hsc : s ^ 2 + c ^ 2 = 1) (l k : Fin 4) :
    riemScalar fx dfx ddfx r s c l k 2 3 =
      match k, l with | 2, 3 => fx - 1 | 3, 2 => (1 - fx) * s ^ 2 | _, _ => 0 := by
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
  simp only [riemScalar, Fin.sum_univ_four]
  fin_cases k <;> fin_cases l <;>
    simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      derivΓScalar, christoffelScalar] <;> field_simp [hr, hs] <;> (try rw [hc2]) <;> ring

/-- Exact `(1, 3)` curvature tensor `R(∂_i, ∂_j) ∂_k` of `staticSphericalMetric`. -/
theorem curvatureTensor_staticSphericalCoordVec {U : Set ℝ} (hU : IsOpen U)
    (hUpos : ∀ r ∈ U, 0 < r) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hf_ne : ∀ r ∈ U, f r ≠ 0) (i j k : Fin 4) (x : staticSphericalDomain hU) :
    (staticSphericalMetric hU hUpos hf hf_ne).leviCivitaConnection.curvatureTensor x
        (staticSphericalCoordVec hU i x) (staticSphericalCoordVec hU j x)
        (staticSphericalCoordVec hU k x) =
      staticSphericalCurv hU f (deriv f) (deriv (deriv f)) i j k x := by
  have hlt (a b : Fin 4) (hab : a < b) :
      (staticSphericalMetric hU hUpos hf hf_ne).leviCivitaConnection.curvatureTensor x
          (staticSphericalCoordVec hU a x) (staticSphericalCoordVec hU b x)
          (staticSphericalCoordVec hU k x) =
        staticSphericalCurv hU f (deriv f) (deriv (deriv f)) a b k x := by
    have hf' : f (x.1 1) ≠ 0 := hf_ne _ x.2.1
    have hr : x.1 1 ≠ 0 := (hUpos _ x.2.1).ne'
    have hsin : Real.sin (x.1 2) ≠ 0 := sin_ne_zero_of_mem_domain x
    have hsc := Real.sin_sq_add_cos_sq (x.1 2)
    rw [curvatureTensor_staticSphericalCoordVec_riem hU hUpos hf hf_ne a b k x, Fin.sum_univ_four]
    fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
    · simp only [Fin.zero_eta, Fin.mk_one, riemScalar_01 _ _ _ _ _ _ hf']
      fin_cases k <;> simp [staticSphericalCurv_def]
    · simp only [Fin.zero_eta, Fin.reduceFinMk, riemScalar_02 _ _ _ _ _ _ hf']
      fin_cases k <;> simp [staticSphericalCurv_def]
    · simp only [Fin.zero_eta, Fin.reduceFinMk, riemScalar_03 _ _ _ _ _ _ hf']
      fin_cases k <;> simp [staticSphericalCurv_def]
    · simp only [Fin.mk_one, Fin.reduceFinMk, riemScalar_12 _ _ _ _ _ _ hf' hr]
      fin_cases k <;> simp [staticSphericalCurv_def]
    · simp only [Fin.mk_one, Fin.reduceFinMk, riemScalar_13 _ _ _ _ _ _ hf' hr]
      fin_cases k <;> simp [staticSphericalCurv_def]
    · simp only [Fin.reduceFinMk, riemScalar_23 _ _ _ _ _ _ hr hsin hsc]
      fin_cases k <;> simp [staticSphericalCurv_def]
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt i j hij
  · rw [CovariantDerivative.curvatureTensor_self, LinearMap.zero_apply]
    fin_cases i <;> fin_cases k <;> simp [staticSphericalCurv_def]
  · rw [CovariantDerivative.curvatureTensor_antisymm, LinearMap.neg_apply,
      hlt j i hji, staticSphericalCurv_antisymm, neg_neg]

private lemma staticSphericalBasis_repr_coordVec {U : Set ℝ} (hU : IsOpen U)
    (x : staticSphericalDomain hU) (l i : Fin 4) :
    (staticSphericalBasis hU x).repr (staticSphericalCoordVec hU l x) i =
      if i = l then 1 else 0 := by
  simp only [staticSphericalBasis_repr, ← toE4_apply, toE4_staticSphericalCoordVec,
    PiLp.single_apply]

private lemma bilin_eq_of_coordVec_diag {U : Set ℝ} {hU : IsOpen U}
    {x : staticSphericalDomain hU} (B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, E4) x))
    (d : Fin 4 → ℝ) (hB : ∀ j k : Fin 4,
      B (staticSphericalCoordVec hU j x) (staticSphericalCoordVec hU k x) =
        if j = k then d j else 0)
    (u v : TangentSpace 𝓘(ℝ, E4) x) :
    B u v =
      d 0 * ((staticSphericalBasis hU x).repr u 0 * (staticSphericalBasis hU x).repr v 0) +
      d 1 * ((staticSphericalBasis hU x).repr u 1 * (staticSphericalBasis hU x).repr v 1) +
      d 2 * ((staticSphericalBasis hU x).repr u 2 * (staticSphericalBasis hU x).repr v 2) +
      d 3 * ((staticSphericalBasis hU x).repr u 3 * (staticSphericalBasis hU x).repr v 3) := by
  conv_lhs =>
    rw [← (staticSphericalBasis hU x).sum_repr u, ← (staticSphericalBasis hU x).sum_repr v]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    staticSphericalBasis_apply, hB, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rw [Fin.sum_univ_four]; ring

/-- Exact Ricci tensor `Ric(∂_j, ∂_k)` of `staticSphericalMetric`. -/
theorem ricciTensor_staticSphericalCoordVec {U : Set ℝ} (hU : IsOpen U)
    (hUpos : ∀ r ∈ U, 0 < r) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hf_ne : ∀ r ∈ U, f r ≠ 0) (x : staticSphericalDomain hU) (j k : Fin 4) :
    (staticSphericalMetric hU hUpos hf hf_ne).leviCivitaConnection.ricciTensor x
        (staticSphericalCoordVec hU j x) (staticSphericalCoordVec hU k x) =
      if j = k then
        match j with
        | 0 => f (x.1 1) * (x.1 1 * deriv (deriv f) (x.1 1) + 2 * deriv f (x.1 1)) / (2 * x.1 1)
        | 1 => -(x.1 1 * deriv (deriv f) (x.1 1) + 2 * deriv f (x.1 1)) / (2 * x.1 1 * f (x.1 1))
        | 2 => 1 - f (x.1 1) - x.1 1 * deriv f (x.1 1)
        | 3 => (1 - f (x.1 1) - x.1 1 * deriv f (x.1 1)) * Real.sin (x.1 2) ^ 2
      else 0 := by
  rw [(staticSphericalMetric hU hUpos hf hf_ne).leviCivitaConnection.ricciTensor_eq_sum
    x (staticSphericalBasis hU x), Fin.sum_univ_four]
  simp only [staticSphericalBasis_apply, curvatureTensor_staticSphericalCoordVec]
  have hr : x.1 1 ≠ 0 := (hUpos _ x.2.1).ne'
  have hf' : f (x.1 1) ≠ 0 := hf_ne _ x.2.1
  fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      staticSphericalCurv_def, map_zero, Finsupp.coe_zero, Pi.zero_apply, map_smul,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, staticSphericalBasis_repr_coordVec,
      mul_one, mul_zero, add_zero, zero_add] <;>
    (generalize f (x.1 1) = fx at hf' ⊢; generalize deriv f (x.1 1) = dfx
     generalize deriv (deriv f) (x.1 1) = ddfx; generalize x.1 1 = r at hr ⊢
     field_simp [hf', hr]; ring)

/-- Coordinate formula for the Ricci tensor of `staticSphericalMetric`. -/
theorem ricciTensor_staticSphericalMetric_apply {U : Set ℝ} (hU : IsOpen U)
    (hUpos : ∀ r ∈ U, 0 < r) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hf_ne : ∀ r ∈ U, f r ≠ 0) (x : staticSphericalDomain hU)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    (staticSphericalMetric hU hUpos hf hf_ne).leviCivitaConnection.ricciTensor x u v =
      (f (x.1 1) * (x.1 1 * deriv (deriv f) (x.1 1) + 2 * deriv f (x.1 1)) / (2 * x.1 1)) *
        ((staticSphericalBasis hU x).repr u 0 * (staticSphericalBasis hU x).repr v 0) +
      (-(x.1 1 * deriv (deriv f) (x.1 1) + 2 * deriv f (x.1 1)) / (2 * x.1 1 * f (x.1 1))) *
        ((staticSphericalBasis hU x).repr u 1 * (staticSphericalBasis hU x).repr v 1) +
      (1 - f (x.1 1) - x.1 1 * deriv f (x.1 1)) *
        ((staticSphericalBasis hU x).repr u 2 * (staticSphericalBasis hU x).repr v 2 +
          Real.sin (x.1 2) ^ 2 *
            ((staticSphericalBasis hU x).repr u 3 * (staticSphericalBasis hU x).repr v 3)) := by
  have h := bilin_eq_of_coordVec_diag
    ((staticSphericalMetric hU hUpos hf hf_ne).leviCivitaConnection.ricciTensor x)
    (fun j ↦ match j with
      | 0 => f (x.1 1) * (x.1 1 * deriv (deriv f) (x.1 1) + 2 * deriv f (x.1 1)) / (2 * x.1 1)
      | 1 => -(x.1 1 * deriv (deriv f) (x.1 1) + 2 * deriv f (x.1 1)) / (2 * x.1 1 * f (x.1 1))
      | 2 => 1 - f (x.1 1) - x.1 1 * deriv f (x.1 1)
      | 3 => (1 - f (x.1 1) - x.1 1 * deriv f (x.1 1)) * Real.sin (x.1 2) ^ 2)
    (ricciTensor_staticSphericalCoordVec hU hUpos hf hf_ne x) u v
  exact h.trans (by ring)

/-- Exact scalar curvature of `staticSphericalMetric`. -/
theorem scalarCurvature_staticSphericalMetric {U : Set ℝ} (hU : IsOpen U)
    (hUpos : ∀ r ∈ U, 0 < r) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hf_ne : ∀ r ∈ U, f r ≠ 0) (x : staticSphericalDomain hU) :
    (staticSphericalMetric hU hUpos hf hf_ne).scalarCurvature
        (staticSphericalMetric hU hUpos hf hf_ne).leviCivitaConnection x =
      -(x.1 1 ^ 2 * deriv (deriv f) (x.1 1) + 4 * x.1 1 * deriv f (x.1 1) +
        2 * f (x.1 1) - 2) / x.1 1 ^ 2 := by
  rw [ContMDiffNondegenerateMetric.scalarCurvature_def,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ _ _ (staticSphericalBasis hU x),
    Fin.sum_univ_four]
  simp only [dualBasis_staticSphericalMetric_apply, staticSphericalBasis_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, ricciTensor_staticSphericalCoordVec, ↓reduceIte]
  have hf' : f (x.1 1) ≠ 0 := hf_ne _ x.2.1
  have hr : x.1 1 ≠ 0 := (hUpos _ x.2.1).ne'
  have hsin : Real.sin (x.1 2) ≠ 0 := sin_ne_zero_of_mem_domain x
  generalize f (x.1 1) = fx at hf' ⊢; generalize deriv f (x.1 1) = dfx
  generalize deriv (deriv f) (x.1 1) = ddfx; generalize x.1 1 = r at hr ⊢
  generalize Real.sin (x.1 2) = s at hsin ⊢
  field_simp [hf', hr, hsin]; ring

/-- Exact Einstein tensor `G(∂_j, ∂_k)` of `staticSphericalMetric`. -/
theorem einsteinTensor_staticSphericalCoordVec {U : Set ℝ} (hU : IsOpen U)
    (hUpos : ∀ r ∈ U, 0 < r) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hf_ne : ∀ r ∈ U, f r ≠ 0) (x : staticSphericalDomain hU) (j k : Fin 4) :
    PaperLib.PseudoRiemannian.einsteinTensor (staticSphericalMetric hU hUpos hf hf_ne)
        (staticSphericalMetric hU hUpos hf hf_ne).leviCivitaConnection x
        (staticSphericalCoordVec hU j x) (staticSphericalCoordVec hU k x) =
      if j = k then
        match j with
        | 0 => f (x.1 1) * (1 - f (x.1 1) - x.1 1 * deriv f (x.1 1)) / x.1 1 ^ 2
        | 1 => (x.1 1 * deriv f (x.1 1) + f (x.1 1) - 1) / (x.1 1 ^ 2 * f (x.1 1))
        | 2 => x.1 1 * (x.1 1 * deriv (deriv f) (x.1 1) + 2 * deriv f (x.1 1)) / 2
        | 3 => x.1 1 * (x.1 1 * deriv (deriv f) (x.1 1) + 2 * deriv f (x.1 1)) *
            Real.sin (x.1 2) ^ 2 / 2
      else 0 := by
  rw [PaperLib.PseudoRiemannian.einsteinTensor_apply, ricciTensor_staticSphericalCoordVec,
    scalarCurvature_staticSphericalMetric, staticSphericalMetric_coordVec]
  have hf' : f (x.1 1) ≠ 0 := hf_ne _ x.2.1
  have hr : x.1 1 ≠ 0 := (hUpos _ x.2.1).ne'
  fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      mul_zero, sub_zero] <;>
    (generalize f (x.1 1) = fx at hf' ⊢; generalize deriv f (x.1 1) = dfx
     generalize deriv (deriv f) (x.1 1) = ddfx; generalize x.1 1 = r at hr ⊢
     field_simp [hf', hr]; ring)

/-- Coordinate formula for the Einstein tensor of `staticSphericalMetric`. -/
theorem einsteinTensor_staticSphericalMetric_apply {U : Set ℝ} (hU : IsOpen U)
    (hUpos : ∀ r ∈ U, 0 < r) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hf_ne : ∀ r ∈ U, f r ≠ 0) (x : staticSphericalDomain hU)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    PaperLib.PseudoRiemannian.einsteinTensor (staticSphericalMetric hU hUpos hf hf_ne)
        (staticSphericalMetric hU hUpos hf hf_ne).leviCivitaConnection x u v =
      (f (x.1 1) * (1 - f (x.1 1) - x.1 1 * deriv f (x.1 1)) / x.1 1 ^ 2) *
        ((staticSphericalBasis hU x).repr u 0 * (staticSphericalBasis hU x).repr v 0) +
      ((x.1 1 * deriv f (x.1 1) + f (x.1 1) - 1) / (x.1 1 ^ 2 * f (x.1 1))) *
        ((staticSphericalBasis hU x).repr u 1 * (staticSphericalBasis hU x).repr v 1) +
      (x.1 1 * (x.1 1 * deriv (deriv f) (x.1 1) + 2 * deriv f (x.1 1)) / 2) *
        ((staticSphericalBasis hU x).repr u 2 * (staticSphericalBasis hU x).repr v 2 +
          Real.sin (x.1 2) ^ 2 *
            ((staticSphericalBasis hU x).repr u 3 * (staticSphericalBasis hU x).repr v 3)) := by
  have h := bilin_eq_of_coordVec_diag
    (PaperLib.PseudoRiemannian.einsteinTensor (staticSphericalMetric hU hUpos hf hf_ne)
      (staticSphericalMetric hU hUpos hf hf_ne).leviCivitaConnection x)
    (fun j ↦ match j with
      | 0 => f (x.1 1) * (1 - f (x.1 1) - x.1 1 * deriv f (x.1 1)) / x.1 1 ^ 2
      | 1 => (x.1 1 * deriv f (x.1 1) + f (x.1 1) - 1) / (x.1 1 ^ 2 * f (x.1 1))
      | 2 => x.1 1 * (x.1 1 * deriv (deriv f) (x.1 1) + 2 * deriv f (x.1 1)) / 2
      | 3 => x.1 1 * (x.1 1 * deriv (deriv f) (x.1 1) + 2 * deriv f (x.1 1)) *
          Real.sin (x.1 2) ^ 2 / 2)
    (einsteinTensor_staticSphericalCoordVec hU hUpos hf hf_ne x) u v
  exact h.trans (by ring)

/-! ### 5. Misner–Sharp Mass Profile and Schwarzschild Vacuum Metric -/

private lemma massProfile_deriv_eq {U : Set ℝ} (hU : IsOpen U) (hUpos : ∀ r ∈ U, 0 < r)
    {f m : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hm : ContDiffOn ℝ ∞ m U)
    (hfm : ∀ r ∈ U, f r = 1 - 2 * m r / r) {r : ℝ} (hr : r ∈ U) :
    1 - f r - r * deriv f r = 2 * deriv m r ∧
      r * deriv (deriv f) r + 2 * deriv f r = -2 * deriv (deriv m) r := by
  have hrel : ∀ t ∈ U, t * f t = t - 2 * m t := fun t ht ↦ by
    rw [hfm t ht]; have ht0 : t ≠ 0 := (hUpos t ht).ne'; field_simp [ht0]
  have hfirst : ∀ t ∈ U, f t + t * deriv f t = 1 - 2 * deriv m t := fun t ht ↦ by
    have hd_lhs : HasDerivAt (fun s ↦ s * f s) (1 * f t + t * deriv f t) t :=
      (hasDerivAt_id t).mul (hasDerivAt_f hU hf ht)
    have hd_rhs : HasDerivAt (fun s ↦ s - 2 * m s) (1 - 2 * deriv m t) t :=
      (hasDerivAt_id t).sub ((hasDerivAt_f hU hm ht).const_mul 2)
    have hdeq := (Filter.eventuallyEq_of_mem (hU.mem_nhds ht) hrel).deriv_eq
    rw [hd_lhs.deriv, hd_rhs.deriv] at hdeq
    linarith
  have hd2_lhs : HasDerivAt (fun t ↦ f t + t * deriv f t)
      (deriv f r + (1 * deriv f r + r * deriv (deriv f) r)) r :=
    (hasDerivAt_f hU hf hr).add
      ((hasDerivAt_id r).mul (hasDerivAt_f hU (contDiffOn_deriv_f hU hf) hr))
  have hd2_rhs : HasDerivAt (fun t ↦ 1 - 2 * deriv m t) (0 - 2 * deriv (deriv m) r) r :=
    (hasDerivAt_const r 1).sub ((hasDerivAt_f hU (contDiffOn_deriv_f hU hm) hr).const_mul 2)
  have hsecond := (Filter.eventuallyEq_of_mem (hU.mem_nhds hr) hfirst).deriv_eq
  rw [hd2_lhs.deriv, hd2_rhs.deriv] at hsecond
  exact ⟨by linarith [hfirst r hr], by linarith⟩

/-- Einstein tensor on coordinate vector fields for a Misner–Sharp mass profile
`f(r) = 1 - 2 m(r) / r`. -/
theorem einsteinTensor_staticSphericalCoordVec_massProfile {U : Set ℝ} (hU : IsOpen U)
    (hUpos : ∀ r ∈ U, 0 < r) {f m : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hf_ne : ∀ r ∈ U, f r ≠ 0) (hm : ContDiffOn ℝ ∞ m U)
    (hfm : ∀ r ∈ U, f r = 1 - 2 * m r / r) (x : staticSphericalDomain hU) (j k : Fin 4) :
    PaperLib.PseudoRiemannian.einsteinTensor (staticSphericalMetric hU hUpos hf hf_ne)
        (staticSphericalMetric hU hUpos hf hf_ne).leviCivitaConnection x
        (staticSphericalCoordVec hU j x) (staticSphericalCoordVec hU k x) =
      if j = k then
        match j with
        | 0 => 2 * f (x.1 1) * deriv m (x.1 1) / x.1 1 ^ 2
        | 1 => -2 * deriv m (x.1 1) / (x.1 1 ^ 2 * f (x.1 1))
        | 2 => -x.1 1 * deriv (deriv m) (x.1 1)
        | 3 => -x.1 1 * deriv (deriv m) (x.1 1) * Real.sin (x.1 2) ^ 2
      else 0 := by
  obtain ⟨hd1, hd2⟩ := massProfile_deriv_eq hU hUpos hf hm hfm x.2.1
  have hd1' : x.1 1 * deriv f (x.1 1) + f (x.1 1) - 1 = -2 * deriv m (x.1 1) := by linarith
  rw [einsteinTensor_staticSphericalCoordVec, hd1, hd1', hd2]
  fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.isValue, ↓reduceIte, Fin.reduceEq] <;> ring

/-- Coordinate formula for the Einstein tensor of `staticSphericalMetric` with mass profile
`f(r) = 1 - 2 m(r) / r`. -/
theorem einsteinTensor_staticSphericalMetric_massProfile {U : Set ℝ} (hU : IsOpen U)
    (hUpos : ∀ r ∈ U, 0 < r) {f m : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hf_ne : ∀ r ∈ U, f r ≠ 0) (hm : ContDiffOn ℝ ∞ m U)
    (hfm : ∀ r ∈ U, f r = 1 - 2 * m r / r) (x : staticSphericalDomain hU)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    PaperLib.PseudoRiemannian.einsteinTensor (staticSphericalMetric hU hUpos hf hf_ne)
        (staticSphericalMetric hU hUpos hf hf_ne).leviCivitaConnection x u v =
      (2 * f (x.1 1) * deriv m (x.1 1) / x.1 1 ^ 2) *
        ((staticSphericalBasis hU x).repr u 0 * (staticSphericalBasis hU x).repr v 0) +
      (-2 * deriv m (x.1 1) / (x.1 1 ^ 2 * f (x.1 1))) *
        ((staticSphericalBasis hU x).repr u 1 * (staticSphericalBasis hU x).repr v 1) +
      (-x.1 1 * deriv (deriv m) (x.1 1)) *
        ((staticSphericalBasis hU x).repr u 2 * (staticSphericalBasis hU x).repr v 2 +
          Real.sin (x.1 2) ^ 2 *
            ((staticSphericalBasis hU x).repr u 3 * (staticSphericalBasis hU x).repr v 3)) := by
  obtain ⟨hd1, hd2⟩ := massProfile_deriv_eq hU hUpos hf hm hfm x.2.1
  have hd1' : x.1 1 * deriv f (x.1 1) + f (x.1 1) - 1 = -2 * deriv m (x.1 1) := by linarith
  rw [einsteinTensor_staticSphericalMetric_apply, hd1, hd1', hd2]
  ring

private lemma schwarzschild_r_pos {M r : ℝ} (hM : 0 < M) (hr : r ∈ Set.Ioi (2 * M)) : 0 < r := by
  linarith [Set.mem_Ioi.mp hr]

private lemma schwarzschild_contDiffOn (M : ℝ) (hM : 0 < M) :
    ContDiffOn ℝ ∞ (fun r : ℝ ↦ 1 - 2 * M / r) (Set.Ioi (2 * M)) :=
  (contDiffOn_const (c := 1)).sub ((contDiffOn_const (c := 2 * M)).div
    (contDiffOn_id (s := Set.Ioi (2 * M)))
    fun _ hx ↦ ne_of_gt (lt_trans (by positivity) (Set.mem_Ioi.mp hx)))

private lemma schwarzschild_ne_zero (M : ℝ) (hM : 0 < M) :
    ∀ r ∈ Set.Ioi (2 * M), 1 - 2 * M / r ≠ 0 := fun r hr ↦ by
  linarith [(div_lt_one (schwarzschild_r_pos hM hr)).mpr (Set.mem_Ioi.mp hr)]

/-- Exterior Schwarzschild vacuum spacetime metric for mass `M > 0` on `r > 2 M`. -/
def schwarzschildMetric (M : ℝ) (hM : 0 < M) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (M := staticSphericalDomain (U := Set.Ioi (2 * M)) isOpen_Ioi) :=
  staticSphericalMetric isOpen_Ioi (fun _ hr ↦ schwarzschild_r_pos hM hr)
    (schwarzschild_contDiffOn M hM) (schwarzschild_ne_zero M hM)

theorem schwarzschildMetric_def (M : ℝ) (hM : 0 < M) :
    schwarzschildMetric M hM =
      staticSphericalMetric isOpen_Ioi (f := fun r : ℝ ↦ 1 - 2 * M / r)
        (fun _ hr ↦ by linarith [Set.mem_Ioi.mp hr])
        ((contDiffOn_const (c := 1)).sub ((contDiffOn_const (c := 2 * M)).div
          (contDiffOn_id (s := Set.Ioi (2 * M)))
          fun _ hx ↦ ne_of_gt (lt_trans (by positivity) (Set.mem_Ioi.mp hx))))
        (fun r hr ↦ by
          have hrpos : 0 < r := by linarith [Set.mem_Ioi.mp hr]
          linarith [(div_lt_one hrpos).mpr (Set.mem_Ioi.mp hr)]) := by rfl

@[simp, grind =] theorem schwarzschildMetric_apply (M : ℝ) (hM : 0 < M)
    (x : staticSphericalDomain (U := Set.Ioi (2 * M)) isOpen_Ioi)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    schwarzschildMetric M hM x u v =
      -(1 - 2 * M / x.1 1) * (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x u) 0 *
        NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x v) 0) +
      (1 - 2 * M / x.1 1)⁻¹ * (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x u) 1 *
        NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x v) 1) +
      x.1 1 ^ 2 * (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x u) 2 *
        NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x v) 2 +
        Real.sin (x.1 2) ^ 2 * (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
            (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x u) 3 *
          NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
            (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x v) 3)) :=
  staticSphericalMetric_apply isOpen_Ioi _ _ _ x u v

/-- The exterior Schwarzschild metric has Lorentzian signature `(3, 1)` on `r > 2 M`. -/
theorem isLorentzianMetric_schwarzschildMetric (M : ℝ) (hM : 0 < M) :
    IsLorentzianMetric 3 (schwarzschildMetric M hM) :=
  isLorentzianMetric_staticSphericalMetric isOpen_Ioi _ _ _

private lemma schwarzschild_derivs (M : ℝ) (hM : 0 < M) {r : ℝ} (hr : r ∈ Set.Ioi (2 * M)) :
    1 - (1 - 2 * M / r) - r * deriv (fun t ↦ 1 - 2 * M / t) r = 0 ∧
      r * deriv (deriv (fun t ↦ 1 - 2 * M / t)) r +
        2 * deriv (fun t ↦ 1 - 2 * M / t) r = 0 := by
  obtain ⟨hd1, hd2⟩ := massProfile_deriv_eq isOpen_Ioi
    (fun _ ht ↦ schwarzschild_r_pos hM ht) (schwarzschild_contDiffOn M hM)
    (contDiffOn_const (c := M)) (fun _ _ ↦ rfl) hr
  simp only [deriv_const', deriv_const, mul_zero] at hd1 hd2
  exact ⟨hd1, hd2⟩

/-- The exterior Schwarzschild spacetime is Ricci-flat (`Ric = 0`). -/
theorem ricciTensor_schwarzschildMetric_eq_zero (M : ℝ) (hM : 0 < M)
    (x : staticSphericalDomain (U := Set.Ioi (2 * M)) isOpen_Ioi) :
    (schwarzschildMetric M hM).leviCivitaConnection.ricciTensor x = 0 := by
  obtain ⟨hd1, hd2⟩ := schwarzschild_derivs M hM x.2.1
  ext u v
  rw [schwarzschildMetric_def, ricciTensor_staticSphericalMetric_apply, hd1, hd2]
  simp

/-- The exterior Schwarzschild spacetime has vanishing scalar curvature (`Scal = 0`). -/
theorem scalarCurvature_schwarzschildMetric_eq_zero (M : ℝ) (hM : 0 < M)
    (x : staticSphericalDomain (U := Set.Ioi (2 * M)) isOpen_Ioi) :
    (schwarzschildMetric M hM).scalarCurvature
      (schwarzschildMetric M hM).leviCivitaConnection x = 0 := by
  obtain ⟨hd1, hd2⟩ := schwarzschild_derivs M hM x.2.1
  rw [schwarzschildMetric_def, scalarCurvature_staticSphericalMetric]
  have hnum : x.1 1 ^ 2 * deriv (deriv (fun r ↦ 1 - 2 * M / r)) (x.1 1) +
      4 * x.1 1 * deriv (fun r ↦ 1 - 2 * M / r) (x.1 1) +
      2 * (1 - 2 * M / x.1 1) - 2 = 0 := by linear_combination x.1 1 * hd2 - 2 * hd1
  rw [hnum, neg_zero, zero_div]

/-- The exterior Schwarzschild spacetime solves the vacuum Einstein equations (`G = 0`). -/
theorem einsteinTensor_schwarzschildMetric_eq_zero (M : ℝ) (hM : 0 < M)
    (x : staticSphericalDomain (U := Set.Ioi (2 * M)) isOpen_Ioi) :
    PaperLib.PseudoRiemannian.einsteinTensor (schwarzschildMetric M hM)
      (schwarzschildMetric M hM).leviCivitaConnection x = 0 := by
  ext u v
  rw [PaperLib.PseudoRiemannian.einsteinTensor_apply,
    ricciTensor_schwarzschildMetric_eq_zero M hM x,
    scalarCurvature_schwarzschildMetric_eq_zero M hM x]
  simp

end Lorentzian

end
