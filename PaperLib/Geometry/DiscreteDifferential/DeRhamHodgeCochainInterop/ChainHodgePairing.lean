/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ExteriorCalculus.HodgeStar
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.InnerProductSpace.AlternatingForm
import TauCeti.Analysis.InnerProductSpace.Orientation
import TauCeti.Geometry.Convex.FullSimplex
import TauCeti.Geometry.Manifold.DeRham.Basic
import TauCeti.Geometry.Manifold.DeRham.Map
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.SmoothSingular.Chains
import TauCeti.Geometry.Manifold.SmoothSingular.Integral
import TauCeti.Geometry.Manifold.SmoothSingular.Stokes

/-!
# Smooth Singular Chain Integration, De Rham Pairing Cocycles, and Exterior Hodge Star

Interoperability bridge linking `ExteriorCalculus`
(`PaperLib.Geometry.ExteriorCalculus.HodgeStar`) with smooth singular chain integration, de Rham
cochain maps, and integration cocycles (`TauCeti.Geometry.Manifold.SmoothSingular.{Chains,DeRham}`)
on finite-dimensional oriented real inner product spaces `V` modeled via `𝓘(ℝ, V)`.

## Main declarations

* `PaperLib.Geometry.DeRhamSimplexHodgeInterop.diffFormEquivRoughForm`,
  `PaperLib.Geometry.DeRhamSimplexHodgeInterop.diffFormToSmoothForm`,
  `PaperLib.Geometry.DeRhamSimplexHodgeInterop.smoothFormToDiffForm`: canonical transport between
  `ExteriorCalculus.DiffForm V k`, `TauCeti.RoughForm 𝓘(ℝ, V) V ℝ k`, and
  `TauCeti.SmoothForm 𝓘(ℝ, V) V ℝ k`, preserving wedges and exterior derivatives.
* `PaperLib.Geometry.DeRhamSimplexHodgeInterop.smoothHodgeStar`,
  `PaperLib.Geometry.DeRhamSimplexHodgeInterop.smoothInvHodgeStar`: pointwise Hodge star and
  inverse Hodge star lifted to `TauCeti.SmoothForm 𝓘(ℝ, V) V ℝ k`, together with involutive sign
  and wedge-Gram identities.
* `PaperLib.Geometry.DeRhamSimplexHodgeInterop.smoothFormIntegration_invFormHodgeStar_adj`: cochain
  adjointness of `ExteriorCalculus.invFormHodgeStar` and `Orientation.formHodgeStar` under
  `TauCeti.smoothFormIntegration`.
* `PaperLib.Geometry.DeRhamSimplexHodgeInterop.deRhamIntegration_pullback_naturality_simp`:
  simplified naturality law for `TauCeti.deRhamIntegration` under smooth pullback
  `TauCeti.deRhamComplex.map`.
* `PaperLib.Geometry.DeRhamSimplexHodgeInterop.integrationCocycle_hodgeDual_pairing`: compatibility
  between `TauCeti.integrationCocycle` of Hodge-dual top wedges and pointwise
  `TauCeti.alternatingFormInner` pairings.
* `PaperLib.Geometry.DeRhamSimplexHodgeInterop.cochainPairingLinear`,
  `PaperLib.Geometry.DeRhamSimplexHodgeInterop.smoothCochainPairingLinear`,
  `PaperLib.Geometry.DeRhamSimplexHodgeInterop.formL2Inner_formL2Riesz_cochainPairing`,
  `PaperLib.Geometry.DeRhamSimplexHodgeInterop.rieszWedgeSolve_cochainPairing`: discrete-to-smooth
  cochain inner-product compatibility via `ExteriorCalculus.formL2Riesz` and
  `ExteriorCalculus.rieszWedgeSolve`.
-/

public section

noncomputable section

open CategoryTheory ExteriorCalculus MeasureTheory TauCeti
open scoped ContDiff Manifold RealInnerProductSpace Simplicial

namespace PaperLib.Geometry.DeRhamSimplexHodgeInterop

/-! ### Section 1: Canonical transport between `DiffForm`, `RoughForm`, and `SmoothForm` -/

section FormTransport

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k l : ℕ}

/-- Transport an `ExteriorCalculus.DiffForm V k` to a `TauCeti.RoughForm 𝓘(ℝ, V) V ℝ k` using
the canonical tangent-space identification `NormedSpace.fromTangentSpace`. -/
def diffFormToRoughForm (η : DiffForm V k) : RoughForm 𝓘(ℝ, V) V ℝ k :=
  fun x ↦ (η x).compContinuousLinearMap
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap

/-- Transport a `TauCeti.RoughForm 𝓘(ℝ, V) V ℝ k` back to an `ExteriorCalculus.DiffForm V k`. -/
def roughFormToDiffForm (φ : RoughForm 𝓘(ℝ, V) V ℝ k) : DiffForm V k :=
  fun x ↦ (φ x).compContinuousLinearMap
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap

theorem diffFormToRoughForm_def (η : DiffForm V k) :
    diffFormToRoughForm η =
      fun x ↦ (η x).compContinuousLinearMap
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap := by
  rfl

theorem roughFormToDiffForm_def (φ : RoughForm 𝓘(ℝ, V) V ℝ k) :
    roughFormToDiffForm φ =
      fun x ↦ (φ x).compContinuousLinearMap
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap := by
  rfl

@[simp, grind =]
theorem diffFormToRoughForm_apply (η : DiffForm V k) (x : V)
    (v : Fin k → TangentSpace 𝓘(ℝ, V) x) :
    diffFormToRoughForm η x v = η x (fun i ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) x (v i)) := by
  rfl

@[simp, grind =]
theorem roughFormToDiffForm_apply (φ : RoughForm 𝓘(ℝ, V) V ℝ k) (x : V) (v : Fin k → V) :
    roughFormToDiffForm φ x v =
      φ x (fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (v i)) := by
  rfl

@[simp]
theorem roughFormToDiffForm_diffFormToRoughForm (η : DiffForm V k) :
    roughFormToDiffForm (diffFormToRoughForm η) = η := by
  funext x
  ext v
  simp

@[simp]
theorem diffFormToRoughForm_roughFormToDiffForm (φ : RoughForm 𝓘(ℝ, V) V ℝ k) :
    diffFormToRoughForm (roughFormToDiffForm φ) = φ := by
  funext x
  ext v
  simp

@[simp]
theorem diffFormToRoughForm_zero :
    diffFormToRoughForm (0 : DiffForm V k) = 0 := by
  funext x
  ext v
  simp

@[simp]
theorem diffFormToRoughForm_add (η₁ η₂ : DiffForm V k) :
    diffFormToRoughForm (η₁ + η₂) = diffFormToRoughForm η₁ + diffFormToRoughForm η₂ := by
  funext x
  ext v
  simp

@[simp]
theorem diffFormToRoughForm_neg (η : DiffForm V k) :
    diffFormToRoughForm (-η) = -diffFormToRoughForm η := by
  funext x
  ext v
  simp

@[simp]
theorem diffFormToRoughForm_sub (η₁ η₂ : DiffForm V k) :
    diffFormToRoughForm (η₁ - η₂) = diffFormToRoughForm η₁ - diffFormToRoughForm η₂ := by
  funext x
  ext v
  simp

@[simp]
theorem diffFormToRoughForm_smul (c : ℝ) (η : DiffForm V k) :
    diffFormToRoughForm (c • η) = c • diffFormToRoughForm η := by
  funext x
  ext v
  simp

private theorem diffFormToRoughForm_eq_fun (η : DiffForm V k) :
    (diffFormToRoughForm η : V → V [⋀^Fin k]→L[ℝ] ℝ) = η := by
  funext x
  ext v
  rw [diffFormToRoughForm_apply]
  exact congrArg (η x) (funext fun i ↦ NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) x (v i))

private theorem roughFormToDiffForm_eq_fun (φ : RoughForm 𝓘(ℝ, V) V ℝ k) :
    roughFormToDiffForm φ = (φ : V → V [⋀^Fin k]→L[ℝ] ℝ) := by
  funext x
  ext v
  rw [roughFormToDiffForm_apply]
  exact congrArg (φ x) (funext fun i ↦ NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) x (v i))

/-- A flat form `η : DiffForm V k` defines a `C^n` section on `V` iff `η` is `C^n`. -/
theorem isSmoothForm_diffFormToRoughForm_iff {n : ℕ∞ω} {η : DiffForm V k} :
    IsSmoothForm 𝓘(ℝ, V) n (diffFormToRoughForm η) ↔ ContDiff ℝ n η := by
  rw [isSmoothForm_modelSpace_iff, diffFormToRoughForm_eq_fun]

/-- A `RoughForm 𝓘(ℝ, V) V ℝ k` is `C^n` iff its flat representation `roughFormToDiffForm φ` is
`C^n`. -/
@[simp]
theorem contDiff_roughFormToDiffForm_iff {n : ℕ∞ω} {φ : RoughForm 𝓘(ℝ, V) V ℝ k} :
    ContDiff ℝ n (roughFormToDiffForm φ) ↔ IsSmoothForm 𝓘(ℝ, V) n φ := by
  rw [isSmoothForm_modelSpace_iff, roughFormToDiffForm_eq_fun]

/-- Package a smooth `DiffForm V k` as a `TauCeti.SmoothForm 𝓘(ℝ, V) V ℝ k`. -/
def diffFormToSmoothForm (η : DiffForm V k) (hη : ContDiff ℝ ∞ η) :
    SmoothForm 𝓘(ℝ, V) V ℝ k :=
  ⟨diffFormToRoughForm η, (isSmoothForm_diffFormToRoughForm_iff.mpr hη).mem_smoothBundleForms⟩

/-- Extract the underlying flat `ExteriorCalculus.DiffForm V k` from a
`TauCeti.SmoothForm 𝓘(ℝ, V) V ℝ k`. -/
def smoothFormToDiffForm (φ : SmoothForm 𝓘(ℝ, V) V ℝ k) : DiffForm V k :=
  roughFormToDiffForm φ.1

theorem diffFormToSmoothForm_def (η : DiffForm V k) (hη : ContDiff ℝ ∞ η) :
    diffFormToSmoothForm η hη =
      ⟨diffFormToRoughForm η,
        (isSmoothForm_diffFormToRoughForm_iff.mpr hη).mem_smoothBundleForms⟩ := by
  rfl

theorem smoothFormToDiffForm_def (φ : SmoothForm 𝓘(ℝ, V) V ℝ k) :
    smoothFormToDiffForm φ = roughFormToDiffForm φ.1 := by
  rfl

@[simp]
theorem coe_diffFormToSmoothForm (η : DiffForm V k) (hη : ContDiff ℝ ∞ η) :
    (diffFormToSmoothForm η hη : RoughForm 𝓘(ℝ, V) V ℝ k) = diffFormToRoughForm η := by
  rfl

@[simp]
theorem smoothFormToDiffForm_apply (φ : SmoothForm 𝓘(ℝ, V) V ℝ k) (x : V) (v : Fin k → V) :
    smoothFormToDiffForm φ x v =
      φ.1 x (fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (v i)) := by
  rfl

theorem contDiff_smoothFormToDiffForm (φ : SmoothForm 𝓘(ℝ, V) V ℝ k) :
    ContDiff ℝ ∞ (smoothFormToDiffForm φ) :=
  contDiff_roughFormToDiffForm_iff.mpr φ.isSmoothForm

@[simp]
theorem smoothFormToDiffForm_diffFormToSmoothForm (η : DiffForm V k) (hη : ContDiff ℝ ∞ η) :
    smoothFormToDiffForm (diffFormToSmoothForm η hη) = η :=
  roughFormToDiffForm_diffFormToRoughForm η

@[simp]
theorem diffFormToSmoothForm_smoothFormToDiffForm (φ : SmoothForm 𝓘(ℝ, V) V ℝ k) :
    diffFormToSmoothForm (smoothFormToDiffForm φ) (contDiff_smoothFormToDiffForm φ) = φ := by
  apply Subtype.ext
  exact diffFormToRoughForm_roughFormToDiffForm φ.1

@[simp]
theorem smoothFormToDiffForm_zero :
    smoothFormToDiffForm (0 : SmoothForm 𝓘(ℝ, V) V ℝ k) = 0 := by
  funext x
  ext v
  simp

@[simp]
theorem smoothFormToDiffForm_add (φ ψ : SmoothForm 𝓘(ℝ, V) V ℝ k) :
    smoothFormToDiffForm (φ + ψ) = smoothFormToDiffForm φ + smoothFormToDiffForm ψ := by
  funext x
  ext v
  simp

@[simp]
theorem smoothFormToDiffForm_neg (φ : SmoothForm 𝓘(ℝ, V) V ℝ k) :
    smoothFormToDiffForm (-φ) = -smoothFormToDiffForm φ := by
  funext x
  ext v
  simp

@[simp]
theorem smoothFormToDiffForm_sub (φ ψ : SmoothForm 𝓘(ℝ, V) V ℝ k) :
    smoothFormToDiffForm (φ - ψ) = smoothFormToDiffForm φ - smoothFormToDiffForm ψ := by
  funext x
  ext v
  simp

@[simp]
theorem smoothFormToDiffForm_smul (c : ℝ) (φ : SmoothForm 𝓘(ℝ, V) V ℝ k) :
    smoothFormToDiffForm (c • φ) = c • smoothFormToDiffForm φ := by
  funext x
  ext v
  simp

@[simp]
theorem diffFormToSmoothForm_zero :
    diffFormToSmoothForm (0 : DiffForm V k) (contDiff_const : ContDiff ℝ ∞ (0 : DiffForm V k)) =
      0 := by
  apply Subtype.ext
  simp

@[simp]
theorem diffFormToSmoothForm_add {η₁ η₂ : DiffForm V k}
    (h₁ : ContDiff ℝ ∞ η₁) (h₂ : ContDiff ℝ ∞ η₂) :
    diffFormToSmoothForm (η₁ + η₂) (h₁.add h₂) =
      diffFormToSmoothForm η₁ h₁ + diffFormToSmoothForm η₂ h₂ := by
  apply Subtype.ext
  simp

@[simp]
theorem diffFormToSmoothForm_neg {η : DiffForm V k} (hη : ContDiff ℝ ∞ η) :
    diffFormToSmoothForm (-η) hη.neg = -diffFormToSmoothForm η hη := by
  apply Subtype.ext
  simp

@[simp]
theorem diffFormToSmoothForm_smul (c : ℝ) {η : DiffForm V k} (hη : ContDiff ℝ ∞ η) :
    diffFormToSmoothForm (c • η) (contDiff_const.smul hη) =
      c • diffFormToSmoothForm η hη := by
  apply Subtype.ext
  simp

@[simp]
theorem diffFormToSmoothForm_const (A : V [⋀^Fin k]→L[ℝ] ℝ) :
    diffFormToSmoothForm (fun _ ↦ A) contDiff_const = SmoothForm.const A := by
  apply Subtype.ext
  funext x
  ext v
  simp

/-- Pointwise wedge compatibility between `DiffForm.wedge` and `RoughForm.wedge`. -/
theorem diffFormToRoughForm_wedge (η : DiffForm V k) (μ : DiffForm V l) :
    diffFormToRoughForm (DiffForm.wedge η μ) =
      RoughForm.wedge (diffFormToRoughForm η) (diffFormToRoughForm μ) := by
  funext x
  ext v
  simp only [diffFormToRoughForm_apply, DiffForm.wedge_apply,
    ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply,
    RoughForm.wedge_apply, smul_eq_mul]
  rfl

/-- Compatibility between `DiffForm.wedge` and `SmoothForm.wedge`. -/
theorem diffFormToSmoothForm_wedge {η : DiffForm V k} {μ : DiffForm V l}
    (hη : ContDiff ℝ ∞ η) (hμ : ContDiff ℝ ∞ μ) :
    diffFormToSmoothForm (DiffForm.wedge η μ)
        (by
          have h1 : IsSmoothForm 𝓘(ℝ, V) ∞
              (RoughForm.wedge (diffFormToRoughForm η) (diffFormToRoughForm μ)) :=
            (isSmoothForm_diffFormToRoughForm_iff.mpr hη).wedge
              (isSmoothForm_diffFormToRoughForm_iff.mpr hμ)
          rw [← diffFormToRoughForm_wedge] at h1
          exact isSmoothForm_diffFormToRoughForm_iff.mp h1) =
      SmoothForm.wedge (diffFormToSmoothForm η hη) (diffFormToSmoothForm μ hμ) := by
  apply Subtype.ext
  rw [coe_diffFormToSmoothForm, SmoothForm.coe_wedge, coe_diffFormToSmoothForm,
    coe_diffFormToSmoothForm, diffFormToRoughForm_wedge]

/-- `smoothFormToDiffForm` distributes over `SmoothForm.wedge`. -/
@[simp]
theorem smoothFormToDiffForm_wedge (φ : SmoothForm 𝓘(ℝ, V) V ℝ k)
    (ψ : SmoothForm 𝓘(ℝ, V) V ℝ l) :
    smoothFormToDiffForm (SmoothForm.wedge φ ψ) =
      DiffForm.wedge (smoothFormToDiffForm φ) (smoothFormToDiffForm ψ) := by
  funext x
  ext v
  simp only [smoothFormToDiffForm_apply, SmoothForm.wedge_apply, DiffForm.wedge_apply,
    ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply,
    ContinuousLinearMap.mul_apply', smul_eq_mul]

/-- `smoothFormToDiffForm` intertwines the bundled manifold exterior derivative `mextDerivₗ` with
Mathlib's flat `extDeriv`. -/
theorem smoothFormToDiffForm_mextDerivₗ (φ : SmoothForm 𝓘(ℝ, V) V ℝ k) :
    smoothFormToDiffForm (mextDerivₗ 𝓘(ℝ, V) k φ) = extDeriv (smoothFormToDiffForm φ) := by
  funext x
  ext v
  rw [smoothFormToDiffForm_apply, mextDerivₗ_apply, mextDeriv_eq_extDeriv]
  congr 1

end FormTransport

section FormTransportEquiv

/-- Linear equivalence identifying `ExteriorCalculus.DiffForm V k` and
`TauCeti.RoughForm 𝓘(ℝ, V) V ℝ k`. -/
def diffFormEquivRoughForm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ) :
    DiffForm V k ≃ₗ[ℝ] RoughForm 𝓘(ℝ, V) V ℝ k where
  toFun := diffFormToRoughForm
  invFun := roughFormToDiffForm
  left_inv := roughFormToDiffForm_diffFormToRoughForm
  right_inv := diffFormToRoughForm_roughFormToDiffForm
  map_add' := diffFormToRoughForm_add
  map_smul' := diffFormToRoughForm_smul

@[simp]
theorem diffFormEquivRoughForm_apply (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ)
    (η : DiffForm V k) :
    diffFormEquivRoughForm V k η = diffFormToRoughForm η := by
  rfl

@[simp]
theorem diffFormEquivRoughForm_symm_apply (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : ℕ) (φ : RoughForm 𝓘(ℝ, V) V ℝ k) :
    (diffFormEquivRoughForm V k).symm φ = roughFormToDiffForm φ := by
  rfl

end FormTransportEquiv

/-! ### Section 2: Hodge star operators on `SmoothForm` and top-form wedge pairings -/

section SmoothHodge

section WedgeHelper

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k₁ k₂ : ℕ}

private theorem smoothForm_wedge_apply_fromTangent
    (φ : SmoothForm 𝓘(ℝ, V) V ℝ k₁) (ψ : SmoothForm 𝓘(ℝ, V) V ℝ k₂)
    (x : V) (v : Fin (k₁ + k₂) → TangentSpace 𝓘(ℝ, V) x) :
    (SmoothForm.wedge φ ψ).1 x v =
      ((smoothFormToDiffForm φ x).wedge (smoothFormToDiffForm ψ x))
        (fun i ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) x (v i)) := by
  simp only [SmoothForm.wedge_apply, ContinuousAlternatingMap.wedge_def,
    ContinuousAlternatingMap.pairedWedge_apply, ContinuousLinearMap.mul_apply', smul_eq_mul,
    smoothFormToDiffForm_apply, ContinuousLinearEquiv.symm_apply_apply]

end WedgeHelper

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {d : ℕ} [Fact (Module.finrank ℝ V = d)] {k l : ℕ}

private theorem finiteDimensional_continuousAlternatingMap (m : ℕ) :
    FiniteDimensional ℝ (V [⋀^Fin m]→L[ℝ] ℝ) :=
  (TauCeti.alternatingFormEquiv V m).finiteDimensional

/-- The pointwise Hodge star of a smooth `DiffForm V k` is smooth. -/
theorem contDiff_hodgeStar_diffForm (o : Orientation ℝ V (Fin d))
    (hkl : k + l = Module.finrank ℝ V) {η : DiffForm V k} (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (DiffForm.hodgeStar o hkl η) := by
  have : FiniteDimensional ℝ (V [⋀^Fin k]→L[ℝ] ℝ) :=
    finiteDimensional_continuousAlternatingMap k
  let L : (V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (V [⋀^Fin l]→L[ℝ] ℝ) :=
    (o.formHodgeStar hkl).toLinearMap.toContinuousLinearMap
  rw [DiffForm.hodgeStar_def]
  exact L.contDiff.comp hη

/-- The pointwise inverse Hodge star of a smooth `DiffForm V l` is smooth. -/
theorem contDiff_invHodgeStar_diffForm (o : Orientation ℝ V (Fin d))
    (hkl : k + l = Module.finrank ℝ V) {η : DiffForm V l} (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (DiffForm.invHodgeStar o hkl η) := by
  have : FiniteDimensional ℝ (V [⋀^Fin l]→L[ℝ] ℝ) :=
    finiteDimensional_continuousAlternatingMap l
  let L : (V [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] (V [⋀^Fin k]→L[ℝ] ℝ) :=
    (invFormHodgeStar o hkl).toLinearMap.toContinuousLinearMap
  rw [DiffForm.invHodgeStar_def]
  exact L.contDiff.comp hη

/-- Pointwise Hodge star lifted to `TauCeti.SmoothForm 𝓘(ℝ, V) V ℝ k`. -/
def smoothHodgeStar (o : Orientation ℝ V (Fin d)) (hkl : k + l = Module.finrank ℝ V) :
    SmoothForm 𝓘(ℝ, V) V ℝ k →ₗ[ℝ] SmoothForm 𝓘(ℝ, V) V ℝ l where
  toFun φ :=
    diffFormToSmoothForm (DiffForm.hodgeStar o hkl (smoothFormToDiffForm φ))
      (contDiff_hodgeStar_diffForm o hkl (contDiff_smoothFormToDiffForm φ))
  map_add' φ ψ := by
    apply Subtype.ext
    funext x
    ext v
    simp only [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      coe_diffFormToSmoothForm, diffFormToRoughForm_apply, smoothFormToDiffForm_add,
      DiffForm.hodgeStar_apply, map_add]
  map_smul' c φ := by
    apply Subtype.ext
    funext x
    ext v
    simp only [coe_diffFormToSmoothForm, diffFormToRoughForm_apply, smoothFormToDiffForm_smul,
      DiffForm.hodgeStar_apply, Pi.smul_apply, map_smul, RingHom.id_apply,
      Submodule.coe_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

/-- Pointwise inverse Hodge star lifted to `TauCeti.SmoothForm 𝓘(ℝ, V) V ℝ l`. -/
def smoothInvHodgeStar (o : Orientation ℝ V (Fin d)) (hkl : k + l = Module.finrank ℝ V) :
    SmoothForm 𝓘(ℝ, V) V ℝ l →ₗ[ℝ] SmoothForm 𝓘(ℝ, V) V ℝ k where
  toFun φ :=
    diffFormToSmoothForm (DiffForm.invHodgeStar o hkl (smoothFormToDiffForm φ))
      (contDiff_invHodgeStar_diffForm o hkl (contDiff_smoothFormToDiffForm φ))
  map_add' φ ψ := by
    apply Subtype.ext
    funext x
    ext v
    simp only [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      coe_diffFormToSmoothForm, diffFormToRoughForm_apply, smoothFormToDiffForm_add,
      DiffForm.invHodgeStar_apply, map_add]
  map_smul' c φ := by
    apply Subtype.ext
    funext x
    ext v
    simp only [coe_diffFormToSmoothForm, diffFormToRoughForm_apply, smoothFormToDiffForm_smul,
      DiffForm.invHodgeStar_apply, Pi.smul_apply, map_smul, RingHom.id_apply,
      Submodule.coe_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

theorem smoothHodgeStar_def (o : Orientation ℝ V (Fin d)) (hkl : k + l = Module.finrank ℝ V)
    (φ : SmoothForm 𝓘(ℝ, V) V ℝ k) :
    smoothHodgeStar o hkl φ =
      diffFormToSmoothForm (DiffForm.hodgeStar o hkl (smoothFormToDiffForm φ))
        (contDiff_hodgeStar_diffForm o hkl (contDiff_smoothFormToDiffForm φ)) := by
  rfl

theorem smoothInvHodgeStar_def (o : Orientation ℝ V (Fin d)) (hkl : k + l = Module.finrank ℝ V)
    (φ : SmoothForm 𝓘(ℝ, V) V ℝ l) :
    smoothInvHodgeStar o hkl φ =
      diffFormToSmoothForm (DiffForm.invHodgeStar o hkl (smoothFormToDiffForm φ))
        (contDiff_invHodgeStar_diffForm o hkl (contDiff_smoothFormToDiffForm φ)) := by
  rfl

@[simp]
theorem smoothHodgeStar_apply (o : Orientation ℝ V (Fin d)) (hkl : k + l = Module.finrank ℝ V)
    (φ : SmoothForm 𝓘(ℝ, V) V ℝ k) (x : V) (v : Fin l → TangentSpace 𝓘(ℝ, V) x) :
    (smoothHodgeStar o hkl φ).1 x v =
      o.formHodgeStar hkl (smoothFormToDiffForm φ x)
        (fun i ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) x (v i)) := by
  rw [smoothHodgeStar_def, coe_diffFormToSmoothForm, diffFormToRoughForm_apply,
    DiffForm.hodgeStar_apply]

@[simp]
theorem smoothInvHodgeStar_apply (o : Orientation ℝ V (Fin d)) (hkl : k + l = Module.finrank ℝ V)
    (φ : SmoothForm 𝓘(ℝ, V) V ℝ l) (x : V) (v : Fin k → TangentSpace 𝓘(ℝ, V) x) :
    (smoothInvHodgeStar o hkl φ).1 x v =
      invFormHodgeStar o hkl (smoothFormToDiffForm φ x)
        (fun i ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) x (v i)) := by
  rw [smoothInvHodgeStar_def, coe_diffFormToSmoothForm, diffFormToRoughForm_apply,
    DiffForm.invHodgeStar_apply]

@[simp]
theorem smoothFormToDiffForm_smoothHodgeStar (o : Orientation ℝ V (Fin d))
    (hkl : k + l = Module.finrank ℝ V) (φ : SmoothForm 𝓘(ℝ, V) V ℝ k) :
    smoothFormToDiffForm (smoothHodgeStar o hkl φ) =
      DiffForm.hodgeStar o hkl (smoothFormToDiffForm φ) := by
  rw [smoothHodgeStar_def, smoothFormToDiffForm_diffFormToSmoothForm]

@[simp]
theorem smoothFormToDiffForm_smoothInvHodgeStar (o : Orientation ℝ V (Fin d))
    (hkl : k + l = Module.finrank ℝ V) (φ : SmoothForm 𝓘(ℝ, V) V ℝ l) :
    smoothFormToDiffForm (smoothInvHodgeStar o hkl φ) =
      DiffForm.invHodgeStar o hkl (smoothFormToDiffForm φ) := by
  rw [smoothInvHodgeStar_def, smoothFormToDiffForm_diffFormToSmoothForm]

@[simp]
theorem smoothInvHodgeStar_smoothHodgeStar (o : Orientation ℝ V (Fin d))
    (hkl : k + l = Module.finrank ℝ V) (φ : SmoothForm 𝓘(ℝ, V) V ℝ k) :
    smoothInvHodgeStar o hkl (smoothHodgeStar o hkl φ) = φ := by
  apply Subtype.ext
  funext x
  ext v
  simp

@[simp]
theorem smoothHodgeStar_smoothInvHodgeStar (o : Orientation ℝ V (Fin d))
    (hkl : k + l = Module.finrank ℝ V) (φ : SmoothForm 𝓘(ℝ, V) V ℝ l) :
    smoothHodgeStar o hkl (smoothInvHodgeStar o hkl φ) = φ := by
  apply Subtype.ext
  funext x
  ext v
  simp

/-- Linear equivalence bundling `smoothHodgeStar` and `smoothInvHodgeStar` on `SmoothForm`. -/
def smoothHodgeStarL (o : Orientation ℝ V (Fin d)) (hkl : k + l = Module.finrank ℝ V) :
    SmoothForm 𝓘(ℝ, V) V ℝ k ≃ₗ[ℝ] SmoothForm 𝓘(ℝ, V) V ℝ l :=
  LinearEquiv.ofLinearMap (smoothHodgeStar o hkl) (smoothInvHodgeStar o hkl)
    (LinearMap.ext fun φ ↦ smoothHodgeStar_smoothInvHodgeStar o hkl φ)
    (LinearMap.ext fun φ ↦ smoothInvHodgeStar_smoothHodgeStar o hkl φ)

@[simp]
theorem smoothHodgeStarL_apply (o : Orientation ℝ V (Fin d)) (hkl : k + l = Module.finrank ℝ V)
    (φ : SmoothForm 𝓘(ℝ, V) V ℝ k) :
    smoothHodgeStarL o hkl φ = smoothHodgeStar o hkl φ := by
  rfl

@[simp]
theorem smoothHodgeStarL_symm_apply (o : Orientation ℝ V (Fin d)) (hkl : k + l = Module.finrank ℝ V)
    (ψ : SmoothForm 𝓘(ℝ, V) V ℝ l) :
    (smoothHodgeStarL o hkl).symm ψ = smoothInvHodgeStar o hkl ψ := by
  rfl

/-- Involutive sign relation on `SmoothForm`: `⋆⁻¹ φ = (-1)^(k * l) • ⋆ φ`. -/
theorem smoothInvHodgeStar_eq_smul_smoothHodgeStar (o : Orientation ℝ V (Fin d))
    (hkl : k + l = Module.finrank ℝ V) (hlk : l + k = Module.finrank ℝ V)
    (φ : SmoothForm 𝓘(ℝ, V) V ℝ l) :
    smoothInvHodgeStar o hkl φ = (-1 : ℝ) ^ (k * l) • smoothHodgeStar o hlk φ := by
  apply Subtype.ext
  funext x
  ext v
  simp [invFormHodgeStar_eq_smul_formHodgeStar]

@[simp]
theorem smoothHodgeStar_neg_orientation (o : Orientation ℝ V (Fin d))
    (hkl : k + l = Module.finrank ℝ V) (φ : SmoothForm 𝓘(ℝ, V) V ℝ k) :
    smoothHodgeStar (-o) hkl φ = -smoothHodgeStar o hkl φ := by
  apply Subtype.ext
  funext x
  ext v
  simp

@[simp]
theorem smoothInvHodgeStar_neg_orientation (o : Orientation ℝ V (Fin d))
    (hkl : k + l = Module.finrank ℝ V) (φ : SmoothForm 𝓘(ℝ, V) V ℝ l) :
    smoothInvHodgeStar (-o) hkl φ = -smoothInvHodgeStar o hkl φ := by
  apply Subtype.ext
  funext x
  ext v
  simp

private def hodgeInnerVol (o : Orientation ℝ V (Fin d)) (hkl : k + l = Module.finrank ℝ V) :
    V [⋀^Fin (k + l)]→L[ℝ] ℝ :=
  let hdeg : k + l = d := hkl.trans Fact.out
  AlternatingMap.mkContinuous
    (o.volumeFormL.toAlternatingMap.domDomCongr (finCongr hdeg.symm)) ‖o.volumeFormL‖
    fun v ↦ by
      simpa only [AlternatingMap.domDomCongr_apply, ContinuousAlternatingMap.coe_toAlternatingMap]
        using (o.volumeFormL.le_opNorm (v ∘ finCongr hdeg.symm)).trans_eq (by
          congr 1; exact (finCongr hdeg.symm).prod_comp fun i ↦ ‖v i‖)

private def hodgeInnerCoeff (α β : SmoothForm 𝓘(ℝ, V) V ℝ l) : C^∞⟮𝓘(ℝ, V), V; ℝ⟯ :=
  let b : OrthonormalBasis (Fin d) ℝ V := (stdOrthonormalBasis ℝ V).reindex (finCongr Fact.out)
  ⟨fun x ↦ alternatingFormInner V l (smoothFormToDiffForm α x) (smoothFormToDiffForm β x),
    by
      have hsum :
          (fun x ↦ alternatingFormInner V l
            (smoothFormToDiffForm α x) (smoothFormToDiffForm β x)) =
          fun x ↦ ∑ s : Set.powersetCard (Fin d) l,
            (ContinuousAlternatingMap.apply ℝ V ℝ
              (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s) (smoothFormToDiffForm α x)) *
            (ContinuousAlternatingMap.apply ℝ V ℝ
              (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s) (smoothFormToDiffForm β x)) := by
        funext x
        exact TauCeti.alternatingFormInner_eq_sum b _ _
      have hc : ContDiff ℝ ∞ fun x ↦
          ∑ s : Set.powersetCard (Fin d) l,
            (ContinuousAlternatingMap.apply ℝ V ℝ
              (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s) (smoothFormToDiffForm α x)) *
            (ContinuousAlternatingMap.apply ℝ V ℝ
              (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s) (smoothFormToDiffForm β x)) :=
        ContDiff.sum fun s _ ↦
          ((ContinuousAlternatingMap.apply ℝ V ℝ _).contDiff.comp
            (contDiff_smoothFormToDiffForm α)).mul
          ((ContinuousAlternatingMap.apply ℝ V ℝ _).contDiff.comp
            (contDiff_smoothFormToDiffForm β))
      rw [hsum]
      exact hc.contMDiff⟩

/-- The top-degree `SmoothForm` whose value at `x` is the pointwise Gram inner product
`alternatingFormInner V l (α_x) (β_x)` multiplied by the oriented volume form `o.volumeFormL`. -/
def hodgeInnerTopForm (o : Orientation ℝ V (Fin d)) (hkl : k + l = Module.finrank ℝ V)
    (α β : SmoothForm 𝓘(ℝ, V) V ℝ l) : SmoothForm 𝓘(ℝ, V) V ℝ (k + l) :=
  SmoothForm.funSMulₗ (hodgeInnerCoeff (d := d) α β) (SmoothForm.const (hodgeInnerVol o hkl))

theorem hodgeInnerTopForm_apply (o : Orientation ℝ V (Fin d)) (hkl : k + l = Module.finrank ℝ V)
    (α β : SmoothForm 𝓘(ℝ, V) V ℝ l) (x : V) (v : Fin (k + l) → TangentSpace 𝓘(ℝ, V) x) :
    (hodgeInnerTopForm o hkl α β).1 x v =
      alternatingFormInner V l (smoothFormToDiffForm α x) (smoothFormToDiffForm β x) *
        o.volumeForm (fun i ↦
          NormedSpace.fromTangentSpace (𝕜 := ℝ) x (v (Fin.cast (hkl.trans Fact.out).symm i))) := by
  have hcoe : (hodgeInnerTopForm o hkl α β).1 =
      fun x ↦ hodgeInnerCoeff (d := d) α β x • (SmoothForm.const (hodgeInnerVol o hkl)).1 x :=
    SmoothForm.coe_funSMulₗ (hodgeInnerCoeff (d := d) α β) (SmoothForm.const (hodgeInnerVol o hkl))
  rw [congrFun hcoe x]
  simp only [ContinuousAlternatingMap.smul_apply, SmoothForm.const_apply,
    hodgeInnerCoeff, hodgeInnerVol,
    AlternatingMap.coe_mkContinuous, AlternatingMap.domDomCongr_apply,
    ContinuousAlternatingMap.coe_toAlternatingMap, Orientation.volumeFormL_apply, smul_eq_mul]
  rfl

/-- Pointwise top-form identity on `SmoothForm`: `α ∧ ⋆ β = ⟨⋆ α, ⋆ β⟩ vol`. -/
theorem wedge_smoothHodgeStar_eq_hodgeInnerTopForm (o : Orientation ℝ V (Fin d))
    (hkl : k + l = Module.finrank ℝ V) (α β : SmoothForm 𝓘(ℝ, V) V ℝ k) :
    SmoothForm.wedge α (smoothHodgeStar o hkl β) =
      hodgeInnerTopForm o hkl (smoothHodgeStar o hkl α) (smoothHodgeStar o hkl β) := by
  apply Subtype.ext
  funext x
  ext v
  rw [hodgeInnerTopForm_apply, smoothFormToDiffForm_smoothHodgeStar,
    smoothFormToDiffForm_smoothHodgeStar, DiffForm.hodgeStar_apply, DiffForm.hodgeStar_apply,
    Orientation.alternatingFormInner_formHodgeStar, smoothForm_wedge_apply_fromTangent,
    smoothFormToDiffForm_smoothHodgeStar, DiffForm.hodgeStar_apply,
    o.wedge_formHodgeStar_apply hkl (smoothFormToDiffForm α x) (smoothFormToDiffForm β x)]
  congr 2

/-- Cast-transported pointwise top-form identity on `SmoothForm`:
`α ∧ ⋆ β = cast (⟨α, β⟩ vol)`. -/
theorem wedge_smoothHodgeStar_eq_cast_hodgeInnerTopForm (o : Orientation ℝ V (Fin d))
    (hkl : k + l = Module.finrank ℝ V) (hlk : l + k = Module.finrank ℝ V)
    (α β : SmoothForm 𝓘(ℝ, V) V ℝ k) :
    SmoothForm.wedge α (smoothHodgeStar o hkl β) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm 𝓘(ℝ, V) V ℝ q)
        (Nat.add_comm l k) (hodgeInnerTopForm o hlk α β) := by
  apply Subtype.ext
  funext x
  ext v
  rw [SmoothForm.cast_apply, hodgeInnerTopForm_apply, smoothForm_wedge_apply_fromTangent,
    smoothFormToDiffForm_smoothHodgeStar, DiffForm.hodgeStar_apply,
    o.wedge_formHodgeStar_apply hkl (smoothFormToDiffForm α x) (smoothFormToDiffForm β x)]
  congr 2

/-- Pointwise top-form identity on `SmoothForm`: `(⋆⁻¹ α) ∧ β = ⟨α, β⟩ vol`. -/
theorem smoothInvHodgeStar_wedge_eq_hodgeInnerTopForm (o : Orientation ℝ V (Fin d))
    (hkl : k + l = Module.finrank ℝ V) (α β : SmoothForm 𝓘(ℝ, V) V ℝ l) :
    SmoothForm.wedge (smoothInvHodgeStar o hkl α) β = hodgeInnerTopForm o hkl α β := by
  apply Subtype.ext
  funext x
  ext v
  rw [smoothForm_wedge_apply_fromTangent, smoothFormToDiffForm_smoothInvHodgeStar,
    DiffForm.invHodgeStar_apply, hodgeInnerTopForm_apply]
  have hb : smoothFormToDiffForm β x =
      o.formHodgeStar hkl (invFormHodgeStar o hkl (smoothFormToDiffForm β x)) :=
    (formHodgeStar_invFormHodgeStar o hkl _).symm
  conv_lhs => rw [hb]
  rw [o.wedge_formHodgeStar_apply hkl, alternatingFormInner_invFormHodgeStar]
  congr 2

/-- Top-degree Hodge transposition on `SmoothForm`: `(⋆⁻¹ α) ∧ β = cast (β ∧ ⋆ α)`. -/
theorem smoothInvHodgeStar_wedge_eq_cast_wedge_smoothHodgeStar
    (o : Orientation ℝ V (Fin d)) (hkl : k + l = Module.finrank ℝ V)
    (hlk : l + k = Module.finrank ℝ V) (α β : SmoothForm 𝓘(ℝ, V) V ℝ l) :
    SmoothForm.wedge (smoothInvHodgeStar o hkl α) β =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm 𝓘(ℝ, V) V ℝ q)
        (Nat.add_comm l k) (SmoothForm.wedge β (smoothHodgeStar o hlk α)) := by
  rw [smoothInvHodgeStar_wedge_eq_hodgeInnerTopForm]
  apply Subtype.ext
  funext x
  ext v
  rw [hodgeInnerTopForm_apply, SmoothForm.cast_apply, smoothForm_wedge_apply_fromTangent,
    smoothFormToDiffForm_smoothHodgeStar, DiffForm.hodgeStar_apply,
    o.wedge_formHodgeStar_apply hlk (smoothFormToDiffForm β x) (smoothFormToDiffForm α x),
    alternatingFormInner_comm]
  congr 2

/-- For complementary degrees `k + l = dim V`, `α ∧ β = (⋆⁻¹ β) ∧ (⋆ α)` on `SmoothForm`. -/
theorem wedge_eq_smoothInvHodgeStar_wedge_smoothHodgeStar
    (o : Orientation ℝ V (Fin d)) (hkl : k + l = Module.finrank ℝ V)
    (α : SmoothForm 𝓘(ℝ, V) V ℝ k) (β : SmoothForm 𝓘(ℝ, V) V ℝ l) :
    SmoothForm.wedge α β =
      SmoothForm.wedge (smoothInvHodgeStar o hkl β) (smoothHodgeStar o hkl α) := by
  calc SmoothForm.wedge α β
      = SmoothForm.wedge (smoothInvHodgeStar o hkl (smoothHodgeStar o hkl α)) β := by
        rw [smoothInvHodgeStar_smoothHodgeStar]
    _ = hodgeInnerTopForm o hkl (smoothHodgeStar o hkl α) β :=
        smoothInvHodgeStar_wedge_eq_hodgeInnerTopForm o hkl _ β
    _ = hodgeInnerTopForm o hkl β (smoothHodgeStar o hkl α) := by
        apply Subtype.ext; funext x; ext v
        simp only [hodgeInnerTopForm_apply, alternatingFormInner_comm]
    _ = SmoothForm.wedge (smoothInvHodgeStar o hkl β) (smoothHodgeStar o hkl α) :=
        (smoothInvHodgeStar_wedge_eq_hodgeInnerTopForm o hkl β (smoothHodgeStar o hkl α)).symm

end SmoothHodge

/-! ### Section 3: De Rham Integration, Pullback Naturality, and Hodge Dual Cocycles -/

section DeRhamBridge

/-- Simplified cochain naturality of `TauCeti.deRhamIntegration` under `TauCeti.deRhamComplex.map`
along any smooth map `f : M → N`. -/
theorem deRhamIntegration_pullback_naturality_simp
    {E H E' H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {M N : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
    {f : M → N} (hf : ContMDiff I J ∞ f) (k : ℕ) (x : (deRhamComplex J N).X k) :
    (deRhamIntegration I M).f k ((deRhamComplex.map f hf).f k x) =
      (SSet.chainComplexMap (smoothSingularSubcomplexMap f hf) (ModuleCat.of ℝ ℝ)).f k ≫
        (deRhamIntegration J N).f k x := by
  have h := congrArg (fun m ↦ (m.f k).hom x) (deRhamIntegration_naturality I M hf)
  simpa using h

/-- Explicit simplex-level naturality of `deRhamIntegration` under smooth pullback. -/
theorem deRhamIntegration_pullback_apply_simplex
    {E H E' H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {M N : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
    {f : M → N} (hf : ContMDiff I J ∞ f) (k : ℕ) (φ : SmoothForm J N ℝ k)
    (σ : SmoothSimplex I M k) (a : ℝ) :
    ((deRhamIntegration I M).f k ((deRhamComplexXIso I k).inv (SmoothForm.mpullback f hf φ))).hom
        (((smoothSingularSubcomplex I M : SSet).ιChainComplex (R := ModuleCat.of ℝ ℝ) σ).hom a) =
      ((deRhamIntegration J N).f k ((deRhamComplexXIso J k).inv φ)).hom
        (((smoothSingularSubcomplex J N : SSet).ιChainComplex (R := ModuleCat.of ℝ ℝ)
          ((smoothSingularSubcomplexMap f hf).app (Opposite.op ⦋k⦌) σ)).hom a) := by
  rw [deRhamIntegration_f_inv_apply, deRhamIntegration_f_inv_apply,
    integrationCochain_ιChainComplex, integrationCochain_ιChainComplex,
    SmoothForm.coe_mpullback, SmoothSimplex.integral_smoothSingularSubcomplexMap_app hf]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {d : ℕ} [Fact (Module.finrank ℝ V = d)] {k l : ℕ}

/-- **Cochain Hodge adjointness** under `TauCeti.smoothFormIntegration`: integrating `(⋆⁻¹ α) ∧ β`
agrees with integrating `β ∧ (⋆ α)` on all smooth singular `(k + l)`-chains. -/
theorem smoothFormIntegration_invFormHodgeStar_adj
    (o : Orientation ℝ V (Fin d)) (hkl : k + l = Module.finrank ℝ V)
    (hlk : l + k = Module.finrank ℝ V) (α β : SmoothForm 𝓘(ℝ, V) V ℝ l) :
    smoothFormIntegration 𝓘(ℝ, V) V (k + l)
        (SmoothForm.wedge (smoothInvHodgeStar o hkl α) β) =
      smoothFormIntegration 𝓘(ℝ, V) V (k + l)
        (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm 𝓘(ℝ, V) V ℝ q)
          (Nat.add_comm l k) (SmoothForm.wedge β (smoothHodgeStar o hlk α))) := by
  rw [smoothInvHodgeStar_wedge_eq_cast_wedge_smoothHodgeStar o hkl hlk α β]

/-- Involutive sign relation for `smoothFormIntegration` of `⋆⁻¹` vs `⋆` on a single form. -/
theorem smoothFormIntegration_invFormHodgeStar_eq_smul_hodgeStar
    (o : Orientation ℝ V (Fin d)) (hkl : k + l = Module.finrank ℝ V)
    (hlk : l + k = Module.finrank ℝ V) (α : SmoothForm 𝓘(ℝ, V) V ℝ l) :
    smoothFormIntegration 𝓘(ℝ, V) V k (smoothInvHodgeStar o hkl α) =
      (-1 : ℝ) ^ (k * l) • smoothFormIntegration 𝓘(ℝ, V) V k (smoothHodgeStar o hlk α) := by
  rw [smoothInvHodgeStar_eq_smul_smoothHodgeStar o hkl hlk α, map_smul]

/-- `DiffForm`-level cochain adjointness under `smoothFormIntegration`. -/
theorem smoothFormIntegration_diffForm_invFormHodgeStar_adj
    (o : Orientation ℝ V (Fin d)) (hkl : k + l = Module.finrank ℝ V)
    (hlk : l + k = Module.finrank ℝ V) {α β : DiffForm V l}
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (hw : ContDiff ℝ ∞ (DiffForm.wedge (DiffForm.invHodgeStar o hkl α) β)) :
    smoothFormIntegration 𝓘(ℝ, V) V (k + l)
        (diffFormToSmoothForm (DiffForm.wedge (DiffForm.invHodgeStar o hkl α) β) hw) =
      smoothFormIntegration 𝓘(ℝ, V) V (k + l)
        (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm 𝓘(ℝ, V) V ℝ q)
          (Nat.add_comm l k)
          (SmoothForm.wedge (diffFormToSmoothForm β hβ)
            (smoothHodgeStar o hlk (diffFormToSmoothForm α hα)))) := by
  have h1 : diffFormToSmoothForm (DiffForm.wedge (DiffForm.invHodgeStar o hkl α) β) hw =
      SmoothForm.wedge (smoothInvHodgeStar o hkl (diffFormToSmoothForm α hα))
        (diffFormToSmoothForm β hβ) := by
    apply Subtype.ext
    funext x
    ext v
    simp only [coe_diffFormToSmoothForm, diffFormToRoughForm_apply, DiffForm.wedge_apply,
      DiffForm.invHodgeStar_apply, SmoothForm.wedge_apply, ContinuousAlternatingMap.wedge_def,
      ContinuousAlternatingMap.pairedWedge_apply, ContinuousLinearMap.mul_apply', smul_eq_mul,
      smoothInvHodgeStar_apply, smoothFormToDiffForm_diffFormToSmoothForm]
  rw [h1]
  exact smoothFormIntegration_invFormHodgeStar_adj o hkl hlk
    (diffFormToSmoothForm α hα) (diffFormToSmoothForm β hβ)

/-- Symmetry of the Hodge-dual cochain pairing in `(α, β)`. -/
theorem smoothFormIntegration_invFormHodgeStar_wedge_symm
    (o : Orientation ℝ V (Fin d)) (hkl : k + l = Module.finrank ℝ V)
    (α β : SmoothForm 𝓘(ℝ, V) V ℝ l) :
    smoothFormIntegration 𝓘(ℝ, V) V (k + l)
        (SmoothForm.wedge (smoothInvHodgeStar o hkl α) β) =
      smoothFormIntegration 𝓘(ℝ, V) V (k + l)
        (SmoothForm.wedge (smoothInvHodgeStar o hkl β) α) := by
  rw [smoothInvHodgeStar_wedge_eq_hodgeInnerTopForm,
    smoothInvHodgeStar_wedge_eq_hodgeInnerTopForm]
  congr 1
  apply Subtype.ext
  funext x
  ext v
  simp only [hodgeInnerTopForm_apply, alternatingFormInner_comm]

/-- A smooth `(k + l)`-form on `V` when `k + l = finrank ℝ V` is automatically closed, hence
defines a smooth singular cocycle via `TauCeti.integrationCocycle`. -/
def closedHodgeDualWedge (o : Orientation ℝ V (Fin d)) (hkl : k + l = Module.finrank ℝ V)
    (α β : SmoothForm 𝓘(ℝ, V) V ℝ l) : closedForms 𝓘(ℝ, V) V (k + l) :=
  ⟨SmoothForm.wedge (smoothInvHodgeStar o hkl α) β,
    mem_closedForms_of_finrank_le 𝓘(ℝ, V) hkl.symm.le _⟩

@[simp]
theorem closedHodgeDualWedge_coe (o : Orientation ℝ V (Fin d)) (hkl : k + l = Module.finrank ℝ V)
    (α β : SmoothForm 𝓘(ℝ, V) V ℝ l) :
    (closedHodgeDualWedge o hkl α β).1 = SmoothForm.wedge (smoothInvHodgeStar o hkl α) β := by
  rfl

/-- The Gram inner-product top form `hodgeInnerTopForm o hkl α β` packaged in `closedForms`. -/
def closedHodgeInnerTopForm (o : Orientation ℝ V (Fin d)) (hkl : k + l = Module.finrank ℝ V)
    (α β : SmoothForm 𝓘(ℝ, V) V ℝ l) : closedForms 𝓘(ℝ, V) V (k + l) :=
  ⟨hodgeInnerTopForm o hkl α β, mem_closedForms_of_finrank_le 𝓘(ℝ, V) hkl.symm.le _⟩

@[simp]
theorem closedHodgeInnerTopForm_coe (o : Orientation ℝ V (Fin d))
    (hkl : k + l = Module.finrank ℝ V) (α β : SmoothForm 𝓘(ℝ, V) V ℝ l) :
    (closedHodgeInnerTopForm o hkl α β).1 = hodgeInnerTopForm o hkl α β := by
  rfl

/-- **Integration cocycle Hodge-dual pairing**: the `integrationCocycle` of `(⋆⁻¹ α) ∧ β`
evaluates on every smooth singular `(k + l)`-chain `c` identically to the `integrationCocycle`
of the Gram inner-product volume form `⟨α, β⟩ vol`. -/
theorem integrationCocycle_hodgeDual_pairing
    (o : Orientation ℝ V (Fin d)) (hkl : k + l = Module.finrank ℝ V)
    (α β : SmoothForm 𝓘(ℝ, V) V ℝ l)
    (c : (((smoothSingularSubcomplex 𝓘(ℝ, V) V : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X
      (k + l))) :
    ((((smoothSingularSubcomplex 𝓘(ℝ, V) V : SSet).chainComplex (ModuleCat.of ℝ ℝ)).linearYonedaObj
        ℝ (ModuleCat.of ℝ ℝ)).iCycles (k + l)
        (integrationCocycle 𝓘(ℝ, V) V (k + l) (closedHodgeDualWedge o hkl α β))).hom c =
      ((((smoothSingularSubcomplex 𝓘(ℝ, V) V : SSet).chainComplex
          (ModuleCat.of ℝ ℝ)).linearYonedaObj ℝ (ModuleCat.of ℝ ℝ)).iCycles (k + l)
        (integrationCocycle 𝓘(ℝ, V) V (k + l) (closedHodgeInnerTopForm o hkl α β))).hom c := by
  rw [iCycles_integrationCocycle, iCycles_integrationCocycle]
  simp only [closedHodgeDualWedge, closedHodgeInnerTopForm,
    smoothInvHodgeStar_wedge_eq_hodgeInnerTopForm]

/-- Cohomology-level Hodge-dual pairing under `TauCeti.deRhamCohomology.integration`. -/
theorem deRhamCohomology_integration_hodgeDual_pairing
    (o : Orientation ℝ V (Fin d)) (hkl : k + l = Module.finrank ℝ V)
    (α β : SmoothForm 𝓘(ℝ, V) V ℝ l) :
    deRhamCohomology.integration 𝓘(ℝ, V) V (k + l)
        (deRhamCohomology.mk 𝓘(ℝ, V) (k + l) (closedHodgeDualWedge o hkl α β)) =
      deRhamCohomology.integration 𝓘(ℝ, V) V (k + l)
        (deRhamCohomology.mk 𝓘(ℝ, V) (k + l) (closedHodgeInnerTopForm o hkl α β)) := by
  have hc : closedHodgeDualWedge o hkl α β = closedHodgeInnerTopForm o hkl α β := by
    apply Subtype.ext
    exact smoothInvHodgeStar_wedge_eq_hodgeInnerTopForm o hkl α β
  rw [hc]

/-- Because `integrationCocycle` is a cocycle, the Hodge-dual pairing vanishes on boundaries of
smooth singular `(k + l + 1)`-chains. -/
theorem integrationCocycle_hodgeDual_boundary_eq_zero
    (o : Orientation ℝ V (Fin d)) (hkl : k + l = Module.finrank ℝ V)
    (α β : SmoothForm 𝓘(ℝ, V) V ℝ l)
    (b : (((smoothSingularSubcomplex 𝓘(ℝ, V) V : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X
      (k + l + 1))) :
    ((((smoothSingularSubcomplex 𝓘(ℝ, V) V : SSet).chainComplex (ModuleCat.of ℝ ℝ)).linearYonedaObj
        ℝ (ModuleCat.of ℝ ℝ)).iCycles (k + l)
        (integrationCocycle 𝓘(ℝ, V) V (k + l) (closedHodgeDualWedge o hkl α β))).hom
        ((((smoothSingularSubcomplex 𝓘(ℝ, V) V : SSet).chainComplex (ModuleCat.of ℝ ℝ)).d
          (k + l + 1) (k + l)).hom b) = 0 := by
  rw [iCycles_integrationCocycle]
  have hd := d_comp_integrationCochain_eq_zero
    (I := 𝓘(ℝ, V)) (M := V) (F := ℝ) (p := k + l)
    ((closedHodgeDualWedge o hkl α β).1.isSmoothForm.of_le (by simp))
    ((mem_closedForms 𝓘(ℝ, V) (closedHodgeDualWedge o hkl α β).1).mp
      (closedHodgeDualWedge o hkl α β).2)
  have hb := ConcreteCategory.congr_hom hd b
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] using hb

end DeRhamBridge

/-! ### Section 4: Discrete-to-smooth cochain inner-product compatibility & Riesz bridge -/

section CochainInnerProductBridge

/-- The canonical identity smooth `d`-simplex on `EuclideanSpace ℝ (Fin d)`. -/
def stdSimplexMap (d : ℕ) :
    SmoothSimplex 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) d :=
  SmoothSimplex.ofContMDiff contMDiff_id

@[simp]
theorem toContinuousMap_stdSimplexMap_apply (d : ℕ) (x : fullSimplex d) :
    (stdSimplexMap d).toContinuousMap x = x.1 :=
  SmoothSimplex.toContinuousMap_ofContMDiff_apply contMDiff_id x

/-- Over `stdSimplexMap (k + l)` on `EuclideanSpace ℝ (Fin (k + l))`, `smoothFormIntegration` of
`(⋆⁻¹ α) ∧ β` computes the `ExteriorCalculus.formL2Inner` inner product on `fullSimplex (k + l)`. -/
theorem smoothFormIntegration_stdSimplexMap_invHodgeStar_wedge_eq_formL2Inner
    {k l : ℕ} [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + l))) = k + l)]
    (hkl : k + l = Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + l))))
    (α β : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l)))
      (EuclideanSpace ℝ (Fin (k + l))) ℝ l) :
    ((smoothFormIntegration 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l)))
        (EuclideanSpace ℝ (Fin (k + l))) (k + l)
        (SmoothForm.wedge (smoothInvHodgeStar (stdOrientation (k + l)) hkl α) β)).hom
      (((smoothSingularSubcomplex 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l)))
          (EuclideanSpace ℝ (Fin (k + l))) : SSet).ιChainComplex
        (R := ModuleCat.of ℝ ℝ) (stdSimplexMap (k + l))).hom 1)) =
      formL2Inner (fullSimplex (k + l)) l (smoothFormToDiffForm α) (smoothFormToDiffForm β) := by
  rw [smoothFormIntegration_apply, integrationCochain_ιChainComplex, one_smul,
    smoothInvHodgeStar_wedge_eq_hodgeInnerTopForm, stdSimplexMap,
    SmoothSimplex.integral_ofContMDiff contMDiff_id, mpullback_id, formL2Inner_def]
  refine setIntegral_congr_fun (isClosed_fullSimplex (k + l)).measurableSet fun x _ ↦ ?_
  let tv : Fin (k + l) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) x :=
    fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (EuclideanSpace.single i 1)
  have heval : ((hodgeInnerTopForm (stdOrientation (k + l)) hkl α β).1 x
      (fun i ↦ (EuclideanSpace.single i 1 :
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) x))) =
      (hodgeInnerTopForm (stdOrientation (k + l)) hkl α β).1 x tv :=
    congrArg ((hodgeInnerTopForm (stdOrientation (k + l)) hkl α β).1 x) (funext fun i ↦
      (NormedSpace.fromTangentSpace_symm_apply x (EuclideanSpace.single i 1)).symm)
  rw [heval, hodgeInnerTopForm_apply]
  have hvol : (stdOrientation (k + l)).volumeForm
      (fun i ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) x
        (tv (Fin.cast (hkl.trans Fact.out).symm i))) = 1 := by
    have hvec : (fun i : Fin (k + l) ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) x
        (tv (Fin.cast (hkl.trans Fact.out).symm i))) =
        (EuclideanSpace.basisFun (Fin (k + l)) ℝ) := by
      ext i j
      simp [tv, EuclideanSpace.basisFun_apply]
    rw [hvec, ← Orientation.volumeFormL_apply,
      (stdOrientation (k + l)).volumeFormL_apply_orthonormal
        (EuclideanSpace.basisFun (Fin (k + l)) ℝ) (stdOrientation_def (k + l)).symm]
  rw [hvol, mul_one]

section RieszBridge

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- Linear functional on a smooth submodule `X ⊆ DiffForm V k` induced by `chainIntegral` along a
smooth singular `k`-chain `c`. -/
def cochainPairingLinear (X : Submodule ℝ (DiffForm V k))
    (c : SmoothSimplex 𝓘(ℝ, V) V k →₀ ℝ)
    (hXsmooth : ∀ η : DiffForm V k, η ∈ X → ContDiff ℝ ∞ η) : X →ₗ[ℝ] ℝ where
  toFun η := chainIntegral c (diffFormToRoughForm η.1)
  map_add' η₁ η₂ := by
    have h1 : IsSmoothForm 𝓘(ℝ, V) 0 (diffFormToRoughForm η₁.1) :=
      (isSmoothForm_diffFormToRoughForm_iff.mpr (hXsmooth η₁.1 η₁.2)).of_le (by simp)
    have h2 : IsSmoothForm 𝓘(ℝ, V) 0 (diffFormToRoughForm η₂.1) :=
      (isSmoothForm_diffFormToRoughForm_iff.mpr (hXsmooth η₂.1 η₂.2)).of_le (by simp)
    change chainIntegral c (diffFormToRoughForm (η₁.1 + η₂.1)) = _
    rw [diffFormToRoughForm_add, chainIntegral_add_form c h1 h2]
  map_smul' a η := by
    change chainIntegral c (diffFormToRoughForm (a • η.1)) = _
    rw [diffFormToRoughForm_smul, chainIntegral_smul_form, smul_eq_mul]
    rfl

@[simp]
theorem cochainPairingLinear_apply (X : Submodule ℝ (DiffForm V k))
    (c : SmoothSimplex 𝓘(ℝ, V) V k →₀ ℝ)
    (hXsmooth : ∀ η : DiffForm V k, η ∈ X → ContDiff ℝ ∞ η) (η : X) :
    cochainPairingLinear X c hXsmooth η = chainIntegral c (diffFormToRoughForm η.1) := by
  rfl

end RieszBridge

section TypeZeroRieszBridge

section TypeZeroPairing

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- Linear functional on a smooth submodule `X ⊆ DiffForm V k` induced by `smoothFormIntegration`
along a canonical smooth singular chain `c`. -/
def smoothCochainPairingLinear (X : Submodule ℝ (DiffForm V k))
    (c : ((smoothSingularSubcomplex 𝓘(ℝ, V) V : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X k)
    (hXsmooth : ∀ η : DiffForm V k, η ∈ X → ContDiff ℝ ∞ η) : X →ₗ[ℝ] ℝ where
  toFun η :=
    (smoothFormIntegration 𝓘(ℝ, V) V k (diffFormToSmoothForm η.1 (hXsmooth η.1 η.2))).hom c
  map_add' η₁ η₂ := by
    change (smoothFormIntegration 𝓘(ℝ, V) V k
      (diffFormToSmoothForm (η₁.1 + η₂.1) (hXsmooth _ (X.add_mem η₁.2 η₂.2)))).hom c = _
    have hsum : diffFormToSmoothForm (η₁.1 + η₂.1) (hXsmooth _ (X.add_mem η₁.2 η₂.2)) =
        diffFormToSmoothForm η₁.1 (hXsmooth η₁.1 η₁.2) +
          diffFormToSmoothForm η₂.1 (hXsmooth η₂.1 η₂.2) := by
      apply Subtype.ext; simp
    rw [hsum, map_add]
    rfl
  map_smul' a η := by
    change (smoothFormIntegration 𝓘(ℝ, V) V k
      (diffFormToSmoothForm (a • η.1) (hXsmooth _ (X.smul_mem a η.2)))).hom c = _
    have hsm : diffFormToSmoothForm (a • η.1) (hXsmooth _ (X.smul_mem a η.2)) =
        a • diffFormToSmoothForm η.1 (hXsmooth η.1 η.2) := by
      apply Subtype.ext; simp
    rw [hsm, map_smul]
    rfl

@[simp]
theorem smoothCochainPairingLinear_apply (X : Submodule ℝ (DiffForm V k))
    (c : ((smoothSingularSubcomplex 𝓘(ℝ, V) V : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X k)
    (hXsmooth : ∀ η : DiffForm V k, η ∈ X → ContDiff ℝ ∞ η) (η : X) :
    smoothCochainPairingLinear X c hXsmooth η =
      (smoothFormIntegration 𝓘(ℝ, V) V k (diffFormToSmoothForm η.1 (hXsmooth η.1 η.2))).hom c := by
  rfl

/-- `smoothCochainPairingLinear` agrees with `cochainPairingLinear` along
`SSet.chainsLinearEquivFinsupp`. -/
theorem smoothCochainPairingLinear_eq_cochainPairingLinear (X : Submodule ℝ (DiffForm V k))
    (c : ((smoothSingularSubcomplex 𝓘(ℝ, V) V : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X k)
    (hXsmooth : ∀ η : DiffForm V k, η ∈ X → ContDiff ℝ ∞ η) (η : X) :
    smoothCochainPairingLinear X c hXsmooth η =
      cochainPairingLinear X
        ((smoothSingularSubcomplex 𝓘(ℝ, V) V : SSet).chainsLinearEquivFinsupp ℝ k c)
        hXsmooth η := by
  rw [smoothCochainPairingLinear_apply, smoothFormIntegration_apply, integrationCochain_apply,
    coe_diffFormToSmoothForm, cochainPairingLinear_apply]

end TypeZeroPairing

section TypeZeroRiesz

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {k l : ℕ}

/-- Discrete-to-smooth $L^2$ Riesz compatibility: on an $L^2$-admissible smooth subspace `X`,
every smooth singular cochain pairing is represented in `formL2Inner U k` by
`ExteriorCalculus.formL2Riesz`. -/
theorem formL2Inner_formL2Riesz_cochainPairing (U : Set V) {X : Submodule ℝ (DiffForm V k)}
    (hX : IsL2Admissible U X) (hXsmooth : ∀ η : DiffForm V k, η ∈ X → ContDiff ℝ ∞ η)
    (c : ((smoothSingularSubcomplex 𝓘(ℝ, V) V : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X k)
    (η : X) :
    formL2Inner U k (formL2Riesz U hX (smoothCochainPairingLinear X c hXsmooth)).1 η.1 =
      (smoothFormIntegration 𝓘(ℝ, V) V k (diffFormToSmoothForm η.1 (hXsmooth η.1 η.2))).hom c := by
  rw [formL2Inner_formL2Riesz, smoothCochainPairingLinear_apply]

/-- Discrete-to-smooth Riesz wedge duality: on an $L^2$-admissible smooth subspace `Y` of
`l`-forms, `ExteriorCalculus.rieszWedgeSolve` represents `smoothFormIntegration` on `Y` via
top-form wedge integration `formIntegral`. -/
theorem rieszWedgeSolve_cochainPairing {d : ℕ} [Fact (Module.finrank ℝ V = d)]
    (o : Orientation ℝ V (Fin d)) (U : Set V) (hkl : k + l = Module.finrank ℝ V)
    {Y : Submodule ℝ (DiffForm V l)} (hY : IsL2Admissible U Y)
    (hYsmooth : ∀ η : DiffForm V l, η ∈ Y → ContDiff ℝ ∞ η)
    (c : ((smoothSingularSubcomplex 𝓘(ℝ, V) V : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X l)
    (η : Y) :
    formIntegral o U hkl
        (DiffForm.wedge (rieszWedgeSolve o U hkl hY (smoothCochainPairingLinear Y c hYsmooth)).1
          η.1) =
      (smoothFormIntegration 𝓘(ℝ, V) V l (diffFormToSmoothForm η.1 (hYsmooth η.1 η.2))).hom c := by
  rw [formIntegral_rieszWedgeSolve_wedge, smoothCochainPairingLinear_apply]

end TypeZeroRiesz

end TypeZeroRieszBridge

end CochainInnerProductBridge

/-! ### Section 5: Non-Vacuity & Sharpness Witnesses on `EuclideanSpace ℝ (Fin 2)` and `ℝ` -/

section Witnesses

private def stdTwoBasisForm (i : Fin 2) :
    SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ 1 :=
  SmoothForm.const (ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ 0 (EuclideanSpace.proj i))

private theorem stdTwoBasisForm_apply (i : Fin 2) (x v : EuclideanSpace ℝ (Fin 2)) :
    smoothFormToDiffForm (stdTwoBasisForm i) x ![v] = v i := by
  simp [stdTwoBasisForm]

private theorem smoothHodgeStar_stdTwoBasisForm_zero
    (hfin : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2))
    (h11 : 1 + 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) :
    smoothHodgeStar (stdOrientation 2) h11 (stdTwoBasisForm 0) = stdTwoBasisForm 1 := by
  have := hfin
  apply Subtype.ext
  funext x
  ext v
  have hv : v = ![v 0] := by funext j; rw [Subsingleton.elim j 0]; rfl
  rw [hv]
  have hfn : (fun i : Fin 1 ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) x (![v 0] i)) =
      ![NormedSpace.fromTangentSpace (𝕜 := ℝ) x (v 0)] := by
    ext i; rw [Subsingleton.elim i 0]; rfl
  have hL : (smoothHodgeStar (stdOrientation 2) h11 (stdTwoBasisForm 0)).1 x ![v 0] =
      (stdOrientation 2).formHodgeStar h11
        (smoothFormToDiffForm (stdTwoBasisForm 0) x) ![NormedSpace.fromTangentSpace x (v 0)] := by
    simp only [smoothHodgeStar_apply, hfn]
  rw [hL, formHodgeStar_euclideanTwo_apply]
  have h0 : smoothFormToDiffForm (stdTwoBasisForm 0) x ![EuclideanSpace.basisFun (Fin 2) ℝ 0] =
      1 := by
    rw [stdTwoBasisForm_apply]; simp [EuclideanSpace.basisFun_apply]
  have h1 : smoothFormToDiffForm (stdTwoBasisForm 0) x ![EuclideanSpace.basisFun (Fin 2) ℝ 1] =
      0 := by
    rw [stdTwoBasisForm_apply]; simp [EuclideanSpace.basisFun_apply]
  rw [h0, h1]
  simp [stdTwoBasisForm]

private theorem smoothInvHodgeStar_stdTwoBasisForm_zero
    (hfin : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2))
    (h11 : 1 + 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) :
    smoothInvHodgeStar (stdOrientation 2) h11 (stdTwoBasisForm 0) = -stdTwoBasisForm 1 := by
  have := hfin
  rw [smoothInvHodgeStar_eq_smul_smoothHodgeStar (stdOrientation 2) h11 h11,
    smoothHodgeStar_stdTwoBasisForm_zero hfin h11]
  simp

private theorem volume_real_fullSimplex_two_pos : 0 < volume.real (fullSimplex 2) := by
  have hne : (interior (fullSimplex 2)).Nonempty := nonempty_interior_fullSimplex 2
  have hpos : 0 < volume (interior (fullSimplex 2)) := isOpen_interior.measure_pos volume hne
  have hle : volume (interior (fullSimplex 2)) ≤ volume (fullSimplex 2) :=
    measure_mono interior_subset
  have hlt : volume (fullSimplex 2) < ⊤ := (isCompact_fullSimplex 2).measure_lt_top
  exact ENNReal.toReal_pos (lt_of_lt_of_le hpos hle).ne' hlt.ne

private theorem alternatingFormInner_stdTwoBasisForm_one (x : EuclideanSpace ℝ (Fin 2)) :
    alternatingFormInner (EuclideanSpace ℝ (Fin 2)) 1
      (smoothFormToDiffForm (stdTwoBasisForm 1) x)
      (smoothFormToDiffForm (stdTwoBasisForm 1) x) = 1 := by
  have _hfin : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h11 : 1 + 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := finrank_euclideanSpace_fin.symm
  let u := smoothFormToDiffForm (stdTwoBasisForm 1) x
  rw [← topFormCoeff_invFormHodgeStar_wedge_eq_inner (stdOrientation 2) h11 u u,
    topFormCoeff_apply_orthonormal (stdOrientation 2) h11 _
      (EuclideanSpace.basisFun (Fin 2) ℝ) (stdOrientation_def 2).symm]
  have happ : (EuclideanSpace.basisFun (Fin 2) ℝ ∘ Fin.cast (h11.trans Fact.out)) =
      ![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1] := by
    ext i; fin_cases i <;> rfl
  rw [happ, ContinuousAlternatingMap.wedge_apply_one_one,
    invFormHodgeStar_euclideanTwo_apply, invFormHodgeStar_euclideanTwo_apply]
  have hu0 : u ![EuclideanSpace.basisFun (Fin 2) ℝ 0] = 0 := by
    change smoothFormToDiffForm (stdTwoBasisForm 1) x ![EuclideanSpace.basisFun (Fin 2) ℝ 0] = 0
    rw [stdTwoBasisForm_apply]; simp [EuclideanSpace.basisFun_apply]
  have hu1 : u ![EuclideanSpace.basisFun (Fin 2) ℝ 1] = 1 := by
    change smoothFormToDiffForm (stdTwoBasisForm 1) x ![EuclideanSpace.basisFun (Fin 2) ℝ 1] = 1
    rw [stdTwoBasisForm_apply]; simp [EuclideanSpace.basisFun_apply]
  rw [hu0, hu1]
  simp [EuclideanSpace.basisFun_apply]

/-- Non-vacuity witness: on `EuclideanSpace ℝ (Fin 2)`, the Hodge-dual wedge
`(⋆⁻¹ dx₁) ∧ dx₁` defines a nontrivial `integrationCocycle` whose pairing with `stdSimplexMap 2`
equals `volume.real (fullSimplex 2) > 0`, and agrees with `formL2Inner`. -/
private theorem exists_nontrivial_hodgeDeRham_cocycle_witness :
    let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
    ∃ (h11 : 1 + 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))
      (α β : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ 1)
      (c : ((smoothSingularSubcomplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X (1 + 1)),
      0 < ((((smoothSingularSubcomplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2)) : SSet).chainComplex (ModuleCat.of ℝ ℝ)).linearYonedaObj
          ℝ (ModuleCat.of ℝ ℝ)).iCycles (1 + 1)
          (integrationCocycle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) (1 + 1)
            (closedHodgeDualWedge (stdOrientation 2) h11 α β))).hom c ∧
      ((((smoothSingularSubcomplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2)) : SSet).chainComplex (ModuleCat.of ℝ ℝ)).linearYonedaObj
          ℝ (ModuleCat.of ℝ ℝ)).iCycles (1 + 1)
          (integrationCocycle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) (1 + 1)
            (closedHodgeDualWedge (stdOrientation 2) h11 α β))).hom c =
        formL2Inner (fullSimplex 2) 1 (smoothFormToDiffForm α) (smoothFormToDiffForm β) := by
  have _hfin : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h11 : 1 + 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := finrank_euclideanSpace_fin.symm
  let c := ((smoothSingularSubcomplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) : SSet).ιChainComplex
      (R := ModuleCat.of ℝ ℝ) (stdSimplexMap 2)).hom 1
  have hpair :
      ((((smoothSingularSubcomplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2)) : SSet).chainComplex (ModuleCat.of ℝ ℝ)).linearYonedaObj
          ℝ (ModuleCat.of ℝ ℝ)).iCycles (1 + 1)
          (integrationCocycle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) (1 + 1)
            (closedHodgeDualWedge (stdOrientation 2) h11 (stdTwoBasisForm 1)
              (stdTwoBasisForm 1)))).hom c =
        formL2Inner (fullSimplex 2) 1 (smoothFormToDiffForm (stdTwoBasisForm 1))
          (smoothFormToDiffForm (stdTwoBasisForm 1)) := by
    rw [iCycles_integrationCocycle]
    have hs := smoothFormIntegration_stdSimplexMap_invHodgeStar_wedge_eq_formL2Inner h11
      (stdTwoBasisForm 1) (stdTwoBasisForm 1)
    simpa only [smoothFormIntegration_apply, closedHodgeDualWedge] using hs
  have hval : formL2Inner (fullSimplex 2) 1 (smoothFormToDiffForm (stdTwoBasisForm 1))
      (smoothFormToDiffForm (stdTwoBasisForm 1)) = volume.real (fullSimplex 2) := by
    rw [formL2Inner_def]
    simp_rw [alternatingFormInner_stdTwoBasisForm_one, setIntegral_const, smul_eq_mul, mul_one]
  refine ⟨h11, stdTwoBasisForm 1, stdTwoBasisForm 1, c, ?_, hpair⟩
  rw [hpair, hval]
  exact volume_real_fullSimplex_two_pos

/-- Sharpness witness: on `EuclideanSpace ℝ (Fin 2)` in middle degree `1 + 1 = 2`,
`smoothInvHodgeStar` differs by `-1` from `smoothHodgeStar` on `stdTwoBasisForm 0`, and reversing
orientation negates `smoothFormIntegration` of `(⋆⁻¹ α) ∧ α`. -/
private theorem exists_invHodgeStar_sign_distinction_witness :
    let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
    ∃ (h11 : 1 + 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))
      (α : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ 1),
      smoothInvHodgeStar (stdOrientation 2) h11 α ≠
        smoothHodgeStar (stdOrientation 2) h11 α ∧
      smoothFormIntegration 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) (1 + 1)
          (SmoothForm.wedge (smoothInvHodgeStar (-stdOrientation 2) h11 α) α) =
        -smoothFormIntegration 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) (1 + 1)
          (SmoothForm.wedge (smoothInvHodgeStar (stdOrientation 2) h11 α) α) := by
  have _hfin : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h11 : 1 + 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := finrank_euclideanSpace_fin.symm
  refine ⟨h11, stdTwoBasisForm 0, ?_, ?_⟩
  · rw [smoothInvHodgeStar_stdTwoBasisForm_zero _hfin h11,
      smoothHodgeStar_stdTwoBasisForm_zero _hfin h11]
    intro heq
    have hv := congrArg (fun f : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) ℝ 1 ↦
        smoothFormToDiffForm f 0 ![EuclideanSpace.basisFun (Fin 2) ℝ 1]) heq
    rw [smoothFormToDiffForm_neg, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
      stdTwoBasisForm_apply] at hv
    simp only [EuclideanSpace.basisFun_apply] at hv
    norm_num at hv
  · rw [smoothInvHodgeStar_neg_orientation, SmoothForm.wedge.map_neg, LinearMap.neg_apply,
      map_neg]

private def realLineUnitOneForm : DiffForm ℝ 1 :=
  fun _ ↦ ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ 0 (ContinuousLinearMap.id ℝ ℝ)

private theorem realLineUnitOneForm_contDiff : ContDiff ℝ ∞ realLineUnitOneForm :=
  contDiff_const

private theorem realLineUnitOneForm_inner (a b x : ℝ) :
    alternatingFormInner ℝ 1 ((a • realLineUnitOneForm) x) ((b • realLineUnitOneForm) x) =
      a * b := by
  have h1 : ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ 0 (ContinuousLinearMap.id ℝ ℝ) =
      alternatingFormEquiv ℝ 1 (exteriorPower.ιMulti ℝ 1 ![1]) := by
    apply ContinuousAlternatingMap.ext
    intro v
    have hv : v = ![v 0] := by funext j; rw [Subsingleton.elim j 0]; rfl
    rw [hv, alternatingFormEquiv_ιMulti_apply, Matrix.det_unique]
    simp
  simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, realLineUnitOneForm, h1,
    alternatingFormInner_alternatingFormEquiv, exteriorPower.inner_ιMulti_ιMulti]
  simp [mul_comm]

private theorem isL2Admissible_realLineUnitOneForm :
    IsL2Admissible (Set.Ioo (0 : ℝ) 1) (ℝ ∙ realLineUnitOneForm) where
  finiteDimensional := inferInstance
  integrableOn := by
    rintro η₁ h₁ η₂ h₂
    rcases Submodule.mem_span_singleton.1 h₁ with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.1 h₂ with ⟨b, rfl⟩
    simp_rw [realLineUnitOneForm_inner]
    exact integrableOn_const (by simp)
  eq_zero_of_inner_self_eq_zero := by
    rintro η hη h0
    rcases Submodule.mem_span_singleton.1 hη with ⟨a, rfl⟩
    rw [formL2Inner_def] at h0
    simp_rw [realLineUnitOneForm_inner, setIntegral_const, smul_eq_mul] at h0
    have hvol : volume.real (Set.Ioo (0 : ℝ) 1) = 1 := by simp [Measure.real]
    rw [hvol, one_mul, mul_self_eq_zero] at h0
    rw [h0, zero_smul]

/-- Non-vacuity witness for the Riesz bridge: on the smooth `1`-form span of `dx` over `ℝ`,
`smoothCochainPairingLinear` along the unit interval `1`-simplex is strictly positive and
represented by `formL2Riesz`. -/
private theorem exists_nontrivial_cochainRiesz_witness :
    let : Fact (Module.finrank ℝ ℝ = 1) := ⟨Module.finrank_self ℝ⟩
    ∃ (X : Submodule ℝ (DiffForm ℝ 1)) (hX : IsL2Admissible (Set.Ioo (0 : ℝ) 1) X)
      (hXsmooth : ∀ η : DiffForm ℝ 1, η ∈ X → ContDiff ℝ ∞ η)
      (c : ((smoothSingularSubcomplex 𝓘(ℝ, ℝ) ℝ : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X 1)
      (η : X),
      formL2Inner (Set.Ioo (0 : ℝ) 1) 1
        (formL2Riesz (Set.Ioo (0 : ℝ) 1) hX (smoothCochainPairingLinear X c hXsmooth)).1 η.1 =
          1 := by
  have _hfin : Fact (Module.finrank ℝ ℝ = 1) := ⟨Module.finrank_self ℝ⟩
  have hXsmooth : ∀ η : DiffForm ℝ 1, η ∈ (ℝ ∙ realLineUnitOneForm) → ContDiff ℝ ∞ η := by
    rintro η hη
    rcases Submodule.mem_span_singleton.1 hη with ⟨a, rfl⟩
    exact contDiff_const.smul realLineUnitOneForm_contDiff
  let γ : SmoothSimplex 𝓘(ℝ, ℝ) ℝ 1 := SmoothSimplex.ofCurve contMDiff_id
  let c := ((smoothSingularSubcomplex 𝓘(ℝ, ℝ) ℝ : SSet).ιChainComplex
    (R := ModuleCat.of ℝ ℝ) γ).hom 1
  let η : (ℝ ∙ realLineUnitOneForm) := ⟨realLineUnitOneForm, Submodule.subset_span rfl⟩
  refine ⟨ℝ ∙ realLineUnitOneForm, isL2Admissible_realLineUnitOneForm, hXsmooth, c, η, ?_⟩
  rw [formL2Inner_formL2Riesz_cochainPairing (Set.Ioo (0 : ℝ) 1)
    isL2Admissible_realLineUnitOneForm hXsmooth c η,
    smoothFormIntegration_apply, integrationCochain_ιChainComplex, one_smul]
  have hform : (diffFormToSmoothForm realLineUnitOneForm realLineUnitOneForm_contDiff).1 =
      SmoothForm.realLineCoordForm.1 := by
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    have hv : v = ![v 0] := by funext j; rw [Subsingleton.elim j 0]; rfl
    rw [hv, SmoothForm.realLineCoordForm_apply]
    simp only [coe_diffFormToSmoothForm, Fin.isValue, diffFormToRoughForm_apply,
      realLineUnitOneForm, Matrix.cons_val_fin_one, NormedSpace.fromTangentSpace_apply]
    rfl
  rw [hform]
  exact SmoothSimplex.integral_ofCurve_id_realLineCoordForm

end Witnesses

end PaperLib.Geometry.DeRhamSimplexHodgeInterop
