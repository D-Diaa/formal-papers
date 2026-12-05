/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Contact.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Vertically Invariant Contact Forms, Lutz Twists, Overtwisted Disks, and Homotopy Shifts

This module develops two linked pillars of three-dimensional contact topology on canonical
`TauCeti` smooth differential forms and standard `Mathlib` types, under standard Lean axioms only:

1. **Vertically invariant contact 1-forms and radially symmetric Lutz twists on `ℝ³` / `S¹ × D²`.**
   We construct `verticallyInvariantForm u β₁ β₂` (`u dz + β₁ dx + β₂ dy`) on `ℝ × ℝ × ℝ`, compute
   its exterior derivative, prove positivity of `u (∂_x β₂ - ∂_y β₁) + β₁ ∂_y u - β₂ ∂_x u` implies
   `TauCeti.SmoothForm.IsContactForm`, partition `ℝ²` into `posRegion u`, `dividingSet u`, and
   `negRegion u`, and prove regularity of `0` along `Γ = {u = 0}`. We specialize to
   `lutzContactForm f g` (`f(r²) dz + g(r²)(x dy - y dx)`), prove `polarWronskian_of_radialProfile`
   and `lutzTwist_contactForm_positivity`, and instantiate the half (`density ≥ 1/2`), full
   (`density ≥ 4/3`), and trigonometric (`h₁(r) = cos(k r)`, `h₂(r) = r sin(k r)`) Lutz models.

2. **Embedded horizontal overtwisted disks and radial plane-field homotopy shifts.**
   We define `IsHorizontalOvertwistedDisk α r₀`, prove the half and full Lutz twists admit
   embedded horizontal overtwisted disks at `r₀ = 1` while `dz + x dy - y dx` admits none, and
   construct explicit continuous lifted radial phases `halfLutzPhase` (net shift `π`) and
   `fullLutzPhase` (net shift `2π`, winding number `+1`, boundary co-orientation preserved for
   `s > 3`).

## Main definitions

- `PaperLib.LowDimTopology.Contact.verticallyInvariantForm`,
  `PaperLib.LowDimTopology.Contact.verticallyInvariantContactDensity`,
  `PaperLib.LowDimTopology.Contact.dividingSet`,
  `PaperLib.LowDimTopology.Contact.posRegion`,
  `PaperLib.LowDimTopology.Contact.negRegion`: vertically invariant `1`-forms `u dz + β`, contact
  density, and dividing partition.
- `PaperLib.LowDimTopology.Contact.radialContactDensity`,
  `PaperLib.LowDimTopology.Contact.polarWronskian`,
  `PaperLib.LowDimTopology.Contact.lutzContactForm`,
  `PaperLib.LowDimTopology.Contact.halfLutzContactForm`,
  `PaperLib.LowDimTopology.Contact.fullLutzContactForm`: radial contact density, polar Wronskian,
  and explicit Lutz-twist `1`-forms.
- `PaperLib.LowDimTopology.Contact.IsHorizontalOvertwistedDisk`,
  `PaperLib.LowDimTopology.Contact.standardRadialContactForm`,
  `PaperLib.LowDimTopology.Contact.IsLiftedRadialPhase`,
  `PaperLib.LowDimTopology.Contact.halfLutzPhase`,
  `PaperLib.LowDimTopology.Contact.fullLutzPhase`: horizontal overtwisted disks and continuous
  lifted radial phases.

## Main results

- `PaperLib.LowDimTopology.Contact.mextDeriv_verticallyInvariantForm_apply`,
  `PaperLib.LowDimTopology.Contact.isContactForm_verticallyInvariantForm`,
  `PaperLib.LowDimTopology.Contact.dividingSet_partition_univ`,
  `PaperLib.LowDimTopology.Contact.dividingSet_regular_value`: exterior derivative, vertically
  invariant contact criterion, and dividing-set regularity.
- `PaperLib.LowDimTopology.Contact.polarWronskian_of_radialProfile`,
  `PaperLib.LowDimTopology.Contact.lutzTwist_contactForm_positivity`: polar Wronskian bridge and
  positivity for general, half, full, and trigonometric Lutz twists.
- `PaperLib.LowDimTopology.Contact.isHorizontalOvertwistedDisk_lutzContactForm`,
  `PaperLib.LowDimTopology.Contact.halfLutzContactForm_isHorizontalOvertwistedDisk`,
  `PaperLib.LowDimTopology.Contact.fullLutzContactForm_isHorizontalOvertwistedDisk`,
  `PaperLib.LowDimTopology.Contact.standardRadialContactForm_not_isHorizontalOvertwistedDisk`:
  overtwisted disks in Lutz twists versus the standard tight contact form.
- `PaperLib.LowDimTopology.Contact.halfLutzPhase_homotopy_shift`,
  `PaperLib.LowDimTopology.Contact.fullLutzPhase_homotopy_shift`: plane-field homotopy phase shifts
  of `π` and `2π`.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge University Press, 2008, Chapters 4–5.
* E. Giroux, *Convexité en topologie de contact*, Comment. Math. Helv. 66 (1991), 637–677.
* R. Lutz, *Structures de contact sur les fibrés principaux en cercles de dimension trois*,
  Ann. Inst. Fourier 27 (1977), 1–15.
-/

public section

noncomputable section

namespace PaperLib.LowDimTopology.Contact

open scoped Manifold ContDiff
open TauCeti

/-! ### Section 1: Vertically Invariant Contact Forms and Dividing Partitions on `ℝ³` -/

/-- The `x`-partial derivative `∂_x f(q)` of `f : ℝ × ℝ → ℝ`. -/
def partialX (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := fderiv ℝ f q (1, 0)

/-- The `y`-partial derivative `∂_y f(q)` of `f : ℝ × ℝ → ℝ`. -/
def partialY (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := fderiv ℝ f q (0, 1)

/-- Pointwise evaluation of `partialX`. -/
theorem partialX_apply (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : partialX f q = fderiv ℝ f q (1, 0) := by rfl

/-- Pointwise evaluation of `partialY`. -/
theorem partialY_apply (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : partialY f q = fderiv ℝ f q (0, 1) := by rfl

/-- Expansion of `fderiv ℝ f q v` in terms of `partialX` and `partialY`. -/
theorem fderiv_prod_apply (f : ℝ × ℝ → ℝ) (q v : ℝ × ℝ) :
    fderiv ℝ f q v = v.1 * partialX f q + v.2 * partialY f q := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, partialX_apply, partialY_apply]

/-- Contact density `u (∂_x β₂ - ∂_y β₁) + β₁ ∂_y u - β₂ ∂_x u` of `u dz + β₁ dx + β₂ dy`. -/
def verticallyInvariantContactDensity (u β₁ β₂ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  u q * (partialX β₂ q - partialY β₁ q) + β₁ q * partialY u q - β₂ q * partialX u q

/-- Pointwise evaluation of `verticallyInvariantContactDensity`. -/
theorem verticallyInvariantContactDensity_apply (u β₁ β₂ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    verticallyInvariantContactDensity u β₁ β₂ q =
      u q * (partialX β₂ q - partialY β₁ q) + β₁ q * partialY u q - β₂ q * partialX u q := by rfl

private def coordDx : (ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ × ℝ) ℝ (0 : Fin 1)
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))

private def coordDy : (ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ × ℝ) ℝ (0 : Fin 1)
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

private def coordDz : (ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ × ℝ) ℝ (0 : Fin 1)
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

private theorem coordDx_apply (u : Fin 1 → ℝ × ℝ × ℝ) : coordDx u = (u 0).1 :=
  ContinuousAlternatingMap.ofSubsingleton_apply_apply ..

private theorem coordDy_apply (u : Fin 1 → ℝ × ℝ × ℝ) : coordDy u = (u 0).2.1 :=
  ContinuousAlternatingMap.ofSubsingleton_apply_apply ..

private theorem coordDz_apply (u : Fin 1 → ℝ × ℝ × ℝ) : coordDz u = (u 0).2.2 :=
  ContinuousAlternatingMap.ofSubsingleton_apply_apply ..

private def projXY : ℝ × ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2.1)

private theorem contDiff_projXY : ContDiff ℝ ∞ projXY :=
  contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)

private def smoothScaleConstForm (h : ℝ × ℝ × ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (η : (ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) :
    SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1 :=
  ⟨fun p ↦ h p • (SmoothForm.const η).1 p,
    ((SmoothForm.const η).isSmoothForm.fun_smul hh.contMDiff).mem_smoothBundleForms⟩

private theorem smoothScaleConstForm_apply (h : ℝ × ℝ × ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (η : (ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) (p : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    (smoothScaleConstForm h hh η).1 p ![v] = h p * η ![v] := by
  simp only [smoothScaleConstForm, ContinuousAlternatingMap.smul_apply, SmoothForm.const_apply,
    smul_eq_mul]
  congr 1

private theorem mextDeriv_smoothScaleConstForm_apply (h : ℝ × ℝ × ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (η : (ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) (p : ℝ × ℝ × ℝ)
    (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    mextDeriv (smoothScaleConstForm h hh η).1 p ![v, w] =
      fderiv ℝ h p (NormedSpace.fromTangentSpace (𝕜 := ℝ) p v) *
          η ![NormedSpace.fromTangentSpace (𝕜 := ℝ) p w] -
        fderiv ℝ h p (NormedSpace.fromTangentSpace (𝕜 := ℝ) p w) *
          η ![NormedSpace.fromTangentSpace (𝕜 := ℝ) p v] := by
  have hη : mextDeriv (SmoothForm.const η).1 = 0 :=
    (SmoothForm.isClosed_def _).1 (SmoothForm.isClosed_const η)
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) h p :=
    hh.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  change mextDeriv (fun y ↦ h y • (SmoothForm.const η).1 y) p ![v, w] = _
  rw [mextDeriv_fun_smul_apply hmd ((SmoothForm.const η).mdifferentiableAt p), hη]
  simp only [Pi.zero_apply, ContinuousAlternatingMap.coe_zero, mul_zero, add_zero,
    SmoothForm.const_apply, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  have hv : (fun i : Fin 1 ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) p (![v] i)) =
      ![NormedSpace.fromTangentSpace (𝕜 := ℝ) p v] := by funext i; fin_cases i; rfl
  have hw : (fun i : Fin 1 ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) p (![w] i)) =
      ![NormedSpace.fromTangentSpace (𝕜 := ℝ) p w] := by funext i; fin_cases i; rfl
  rw [hv, hw]

private theorem fderiv_comp_projXY (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f (projXY q)) p v =
      v.1 * partialX f (p.1, p.2.1) + v.2.1 * partialY f (p.1, p.2.1) := by
  have hproj : HasFDerivAt projXY
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp p hasFDerivAt_snd)
  have hf' : HasFDerivAt f (fderiv ℝ f (projXY p)) (projXY p) :=
    (hf.differentiable (by simp) (projXY p)).hasFDerivAt
  have hcomp := hf'.comp p hproj
  change fderiv ℝ (f ∘ projXY) p v = _
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  exact fderiv_prod_apply f (p.1, p.2.1) (v.1, v.2.1)

/-- The smooth vertically invariant 1-form `u(x, y) dz + β₁(x, y) dx + β₂(x, y) dy` on `ℝ³`. -/
def verticallyInvariantForm (u β₁ β₂ : ℝ × ℝ → ℝ) (hu : ContDiff ℝ ∞ u)
    (hβ₁ : ContDiff ℝ ∞ β₁) (hβ₂ : ContDiff ℝ ∞ β₂) :
    SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1 :=
  smoothScaleConstForm (fun p ↦ u (projXY p)) (hu.comp contDiff_projXY) coordDz +
    smoothScaleConstForm (fun p ↦ β₁ (projXY p)) (hβ₁.comp contDiff_projXY) coordDx +
    smoothScaleConstForm (fun p ↦ β₂ (projXY p)) (hβ₂.comp contDiff_projXY) coordDy

/-- Pointwise evaluation of `verticallyInvariantForm`. -/
@[simp]
theorem verticallyInvariantForm_apply (u β₁ β₂ : ℝ × ℝ → ℝ) (hu : ContDiff ℝ ∞ u)
    (hβ₁ : ContDiff ℝ ∞ β₁) (hβ₂ : ContDiff ℝ ∞ β₂) (p : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    (verticallyInvariantForm u β₁ β₂ hu hβ₁ hβ₂).1 p ![v] =
      u (p.1, p.2.1) * v.2.2 + β₁ (p.1, p.2.1) * v.1 + β₂ (p.1, p.2.1) * v.2.1 := by
  simp only [verticallyInvariantForm, SmoothForm.add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, smoothScaleConstForm_apply, coordDx_apply, coordDy_apply,
    coordDz_apply, projXY]
  rfl

/-- Vertical (`z`-translation) invariance of `verticallyInvariantForm`. -/
theorem verticallyInvariantForm_z_invariant (u β₁ β₂ : ℝ × ℝ → ℝ) (hu : ContDiff ℝ ∞ u)
    (hβ₁ : ContDiff ℝ ∞ β₁) (hβ₂ : ContDiff ℝ ∞ β₂) (p : ℝ × ℝ × ℝ) (t : ℝ)
    (v : ℝ × ℝ × ℝ) :
    (verticallyInvariantForm u β₁ β₂ hu hβ₁ hβ₂).1 (p.1, p.2.1, p.2.2 + t) ![v] =
      (verticallyInvariantForm u β₁ β₂ hu hβ₁ hβ₂).1 p ![v] :=
  (verticallyInvariantForm_apply u β₁ β₂ hu hβ₁ hβ₂ (p.1, p.2.1, p.2.2 + t) v).trans
    (verticallyInvariantForm_apply u β₁ β₂ hu hβ₁ hβ₂ p v).symm

/-- Explicit exterior derivative of `verticallyInvariantForm`. -/
theorem mextDeriv_verticallyInvariantForm_apply (u β₁ β₂ : ℝ × ℝ → ℝ) (hu : ContDiff ℝ ∞ u)
    (hβ₁ : ContDiff ℝ ∞ β₁) (hβ₂ : ContDiff ℝ ∞ β₂) (p : ℝ × ℝ × ℝ)
    (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    mextDeriv (verticallyInvariantForm u β₁ β₂ hu hβ₁ hβ₂).1 p ![v, w] =
      (v.1 * partialX u (p.1, p.2.1) + v.2.1 * partialY u (p.1, p.2.1)) * w.2.2 -
      (w.1 * partialX u (p.1, p.2.1) + w.2.1 * partialY u (p.1, p.2.1)) * v.2.2 +
      (partialX β₂ (p.1, p.2.1) - partialY β₁ (p.1, p.2.1)) * (v.1 * w.2.1 - w.1 * v.2.1) := by
  let αz := smoothScaleConstForm (fun q ↦ u (projXY q)) (hu.comp contDiff_projXY) coordDz
  let αx := smoothScaleConstForm (fun q ↦ β₁ (projXY q)) (hβ₁.comp contDiff_projXY) coordDx
  let αy := smoothScaleConstForm (fun q ↦ β₂ (projXY q)) (hβ₂.comp contDiff_projXY) coordDy
  have hsum : mextDeriv (verticallyInvariantForm u β₁ β₂ hu hβ₁ hβ₂).1 =
      mextDeriv αz.1 + mextDeriv αx.1 + mextDeriv αy.1 := by
    rw [← mextDerivₗ_apply, verticallyInvariantForm, map_add, map_add,
      SmoothForm.add_toRoughForm, SmoothForm.add_toRoughForm,
      mextDerivₗ_apply, mextDerivₗ_apply, mextDerivₗ_apply]
  rw [hsum, Pi.add_apply, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.add_apply, mextDeriv_smoothScaleConstForm_apply,
    mextDeriv_smoothScaleConstForm_apply, mextDeriv_smoothScaleConstForm_apply,
    coordDz_apply, coordDz_apply, coordDx_apply, coordDx_apply, coordDy_apply, coordDy_apply]
  rw [fderiv_comp_projXY u hu p _, fderiv_comp_projXY u hu p _,
    fderiv_comp_projXY β₁ hβ₁ p _, fderiv_comp_projXY β₁ hβ₁ p _,
    fderiv_comp_projXY β₂ hβ₂ p _, fderiv_comp_projXY β₂ hβ₂ p _]
  simp only [Matrix.cons_val_zero]
  rw [NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) p v,
    NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) p w]; ring

/-- Positivity of `verticallyInvariantContactDensity` implies `IsContactForm`. -/
theorem isContactForm_verticallyInvariantForm {u β₁ β₂ : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hβ₁ : ContDiff ℝ ∞ β₁) (hβ₂ : ContDiff ℝ ∞ β₂)
    (hpos : ∀ q : ℝ × ℝ, 0 < verticallyInvariantContactDensity u β₁ β₂ q) :
    (verticallyInvariantForm u β₁ β₂ hu hβ₁ hβ₂).IsContactForm := by
  refine SmoothForm.isContactForm_iff.2 fun p ↦ ?_
  set q : ℝ × ℝ := (p.1, p.2.1)
  have hD : 0 < verticallyInvariantContactDensity u β₁ β₂ q := hpos q
  constructor
  · obtain ⟨e₁, he₁⟩ : ∃ e : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p, e = (1, 0, 0) := ⟨_, rfl⟩
    obtain ⟨e₂, he₂⟩ : ∃ e : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p, e = (0, 1, 0) := ⟨_, rfl⟩
    obtain ⟨e₃, he₃⟩ : ∃ e : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p, e = (0, 0, 1) := ⟨_, rfl⟩
    by_cases hu0 : u q ≠ 0
    · exact ⟨e₃, by rw [verticallyInvariantForm_apply, he₃]; simpa [q] using hu0⟩
    · push Not at hu0; by_cases h1 : β₁ q ≠ 0
      · exact ⟨e₁, by rw [verticallyInvariantForm_apply, he₁]; simpa [q] using h1⟩
      · push Not at h1; by_cases h2 : β₂ q ≠ 0
        · exact ⟨e₂, by rw [verticallyInvariantForm_apply, he₂]; simpa [q] using h2⟩
        · push Not at h2
          simp only [verticallyInvariantContactDensity_apply, hu0, h1, h2, zero_mul, add_zero,
            sub_zero, lt_self_iff_false] at hD
  · intro v hv hvw
    rw [verticallyInvariantForm_apply] at hv
    obtain ⟨w₁, hw₁⟩ : ∃ w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p, w = (u q, 0, -β₁ q) := ⟨_, rfl⟩
    obtain ⟨w₂, hw₂⟩ : ∃ w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p, w = (0, u q, -β₂ q) := ⟨_, rfl⟩
    obtain ⟨w₃, hw₃⟩ : ∃ w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p, w = (-β₂ q, β₁ q, 0) := ⟨_, rfl⟩
    have hd₁ := hvw w₁ (by rw [verticallyInvariantForm_apply, hw₁]; ring)
    have hd₂ := hvw w₂ (by rw [verticallyInvariantForm_apply, hw₂]; ring)
    have hd₃ := hvw w₃ (by rw [verticallyInvariantForm_apply, hw₃]; ring)
    rw [mextDeriv_verticallyInvariantForm_apply, hw₁] at hd₁
    rw [mextDeriv_verticallyInvariantForm_apply, hw₂] at hd₂
    rw [mextDeriv_verticallyInvariantForm_apply, hw₃] at hd₃
    dsimp only at hd₁ hd₂ hd₃
    have hD_ne : verticallyInvariantContactDensity u β₁ β₂ q ≠ 0 := ne_of_gt hD
    have hvy : -(verticallyInvariantContactDensity u β₁ β₂ q) * v.2.1 = 0 := by
      rw [verticallyInvariantContactDensity_apply]; linear_combination hd₁ + partialX u q * hv
    have hvx : verticallyInvariantContactDensity u β₁ β₂ q * v.1 = 0 := by
      rw [verticallyInvariantContactDensity_apply]; linear_combination hd₂ + partialY u q * hv
    have hvz : -(verticallyInvariantContactDensity u β₁ β₂ q) * v.2.2 = 0 := by
      rw [verticallyInvariantContactDensity_apply]
      linear_combination hd₃ - (partialX β₂ q - partialY β₁ q) * hv
    exact Prod.ext ((mul_eq_zero.mp hvx).resolve_left hD_ne)
      (Prod.ext ((mul_eq_zero.mp hvy).resolve_left (neg_ne_zero.mpr hD_ne))
        ((mul_eq_zero.mp hvz).resolve_left (neg_ne_zero.mpr hD_ne)))

/-- The Giroux dividing set `Γ = {q | u q = 0}`. -/
def dividingSet (u : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) := {q | u q = 0}

/-- The positive region `Σ_+ = {q | 0 < u q}`. -/
def posRegion (u : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) := {q | 0 < u q}

/-- The negative region `Σ_- = {q | u q < 0}`. -/
def negRegion (u : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) := {q | u q < 0}

/-- Membership in `dividingSet`. -/
@[simp] theorem mem_dividingSet {u : ℝ × ℝ → ℝ} {q : ℝ × ℝ} : q ∈ dividingSet u ↔ u q = 0 := by rfl

/-- Membership in `posRegion`. -/
@[simp] theorem mem_posRegion {u : ℝ × ℝ → ℝ} {q : ℝ × ℝ} : q ∈ posRegion u ↔ 0 < u q := by rfl

/-- Membership in `negRegion`. -/
@[simp] theorem mem_negRegion {u : ℝ × ℝ → ℝ} {q : ℝ × ℝ} : q ∈ negRegion u ↔ u q < 0 := by rfl

/-- The positive region, negative region, and dividing set are pairwise disjoint and partition
`ℝ × ℝ`. -/
theorem dividingSet_partition_univ (u : ℝ × ℝ → ℝ) :
    Disjoint (posRegion u) (negRegion u) ∧ Disjoint (posRegion u) (dividingSet u) ∧
      Disjoint (negRegion u) (dividingSet u) ∧
      posRegion u ∪ dividingSet u ∪ negRegion u = Set.univ := by
  refine ⟨Set.disjoint_left.2 fun q hp hn ↦ not_lt_of_gt (mem_posRegion.1 hp) (mem_negRegion.1 hn),
    Set.disjoint_left.2 fun q hp h0 ↦ ne_of_gt (mem_posRegion.1 hp) (mem_dividingSet.1 h0),
    Set.disjoint_left.2 fun q hn h0 ↦ ne_of_lt (mem_negRegion.1 hn) (mem_dividingSet.1 h0), ?_⟩
  ext q
  simp only [Set.mem_union, mem_posRegion, mem_dividingSet, mem_negRegion, Set.mem_univ, iff_true]
  rcases lt_trichotomy (u q) 0 with h | h | h
  · exact Or.inr h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl h)

/-- Along `Γ = {u = 0}`, positivity of the contact density implies `0 < β₁ ∂_y u - β₂ ∂_x u`
and `fderiv ℝ u q ≠ 0` (`0` is a regular value of `u`). -/
theorem dividingSet_regular_value {u β₁ β₂ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hq : q ∈ dividingSet u) (hpos : 0 < verticallyInvariantContactDensity u β₁ β₂ q) :
    0 < β₁ q * partialY u q - β₂ q * partialX u q ∧ fderiv ℝ u q ≠ 0 := by
  rw [mem_dividingSet] at hq
  rw [verticallyInvariantContactDensity_apply, hq, zero_mul, zero_add] at hpos
  refine ⟨hpos, fun h0 ↦ ?_⟩
  simp only [partialX_apply, partialY_apply, h0, zero_apply, mul_zero, sub_self,
    lt_self_iff_false] at hpos

/-! ### Section 2: Radial Contact Density, Polar Wronskian, and Lutz-Twist Contact Forms -/

/-- Desingularized radial contact density `f(s)(g(s) + s g'(s)) - s f'(s) g(s)` at `s = r²`. -/
def radialContactDensity (f g : ℝ → ℝ) (s : ℝ) : ℝ :=
  f s * (g s + s * deriv g s) - s * deriv f s * g s

/-- Pointwise evaluation of `radialContactDensity`. -/
theorem radialContactDensity_apply (f g : ℝ → ℝ) (s : ℝ) :
    radialContactDensity f g s = f s * (g s + s * deriv g s) - s * deriv f s * g s := by rfl

/-- At `s = 0`, `radialContactDensity f g 0 = f 0 * g 0`. -/
theorem radialContactDensity_zero (f g : ℝ → ℝ) : radialContactDensity f g 0 = f 0 * g 0 :=
  by simp [radialContactDensity_apply]

/-- Scaling both profiles by `c` scales `radialContactDensity` by `c²`. -/
theorem radialContactDensity_const_mul (c : ℝ) (f g : ℝ → ℝ) (s : ℝ) :
    radialContactDensity (fun t ↦ c * f t) (fun t ↦ c * g t) s =
      c ^ 2 * radialContactDensity f g s := by
  simp only [radialContactDensity_apply, deriv_const_mul_field]; ring

/-- The polar Wronskian `h₁(r) h₂'(r) - h₁'(r) h₂(r)`. -/
def polarWronskian (h₁ h₂ : ℝ → ℝ) (r : ℝ) : ℝ := h₁ r * deriv h₂ r - deriv h₁ r * h₂ r

/-- Pointwise evaluation of `polarWronskian`. -/
theorem polarWronskian_apply (h₁ h₂ : ℝ → ℝ) (r : ℝ) :
    polarWronskian h₁ h₂ r = h₁ r * deriv h₂ r - deriv h₁ r * h₂ r := by rfl

/-- Antisymmetry of the polar Wronskian. -/
theorem polarWronskian_swap (h₁ h₂ : ℝ → ℝ) (r : ℝ) :
    polarWronskian h₂ h₁ r = -polarWronskian h₁ h₂ r := by simp only [polarWronskian_apply]; ring

/-- Exact bridge between the polar Wronskian of `h₁(r) = f(r²)` and `h₂(r) = r² g(r²)` and
`radialContactDensity f g (r²)`. -/
theorem polarWronskian_of_radialProfile {f g : ℝ → ℝ} {r : ℝ}
    (hf : DifferentiableAt ℝ f (r ^ 2)) (hg : DifferentiableAt ℝ g (r ^ 2)) :
    polarWronskian (fun t ↦ f (t ^ 2)) (fun t ↦ t ^ 2 * g (t ^ 2)) r =
      2 * r * radialContactDensity f g (r ^ 2) := by
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
    convert hasDerivAt_pow 2 r using 1; norm_num
  have h1 : HasDerivAt (fun t : ℝ ↦ f (t ^ 2)) (deriv f (r ^ 2) * (2 * r)) r :=
    HasDerivAt.comp r hf.hasDerivAt hsq
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * g (t ^ 2))
      (2 * r * g (r ^ 2) + r ^ 2 * (deriv g (r ^ 2) * (2 * r))) r :=
    hsq.mul (HasDerivAt.comp r hg.hasDerivAt hsq)
  rw [polarWronskian_apply, h1.deriv, h2.deriv, radialContactDensity_apply]; ring

/-- Positivity of the polar Wronskian for `r > 0` when `radialContactDensity f g (r²) > 0`. -/
theorem polarWronskian_pos_of_radialContactDensity_pos {f g : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hf : DifferentiableAt ℝ f (r ^ 2)) (hg : DifferentiableAt ℝ g (r ^ 2))
    (hd : 0 < radialContactDensity f g (r ^ 2)) :
    0 < polarWronskian (fun t ↦ f (t ^ 2)) (fun t ↦ t ^ 2 * g (t ^ 2)) r := by
  rw [polarWronskian_of_radialProfile hf hg]; positivity

private def radSq : ℝ × ℝ → ℝ := fun q ↦ q.1 ^ 2 + q.2 ^ 2

private theorem contDiff_radSq : ContDiff ℝ ∞ radSq := (contDiff_fst.pow 2).add (contDiff_snd.pow 2)

private theorem hasFDerivAt_radSq (q : ℝ × ℝ) :
    HasFDerivAt radSq
      ((2 * q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2)
    ((2 * q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
    convert (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).mul
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)) using 1
    · ext p; simp [sq]
    · ext <;> simp [two_mul]
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 ^ 2)
    ((2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    convert (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).mul
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)) using 1
    · ext p; simp [sq]
    · ext <;> simp [two_mul]
  exact h1.add h2

private theorem partialX_comp_radSq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (q : ℝ × ℝ) :
    partialX (fun p ↦ f (p.1 ^ 2 + p.2 ^ 2)) q = 2 * q.1 * deriv f (q.1 ^ 2 + q.2 ^ 2) := by
  have hcomp := (hf.differentiable (by simp) (radSq q)).hasDerivAt.comp_hasFDerivAt q
    (hasFDerivAt_radSq q)
  change fderiv ℝ (f ∘ radSq) q (1, 0) = _; rw [hcomp.fderiv]; simp [radSq]; ring

private theorem partialY_comp_radSq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (q : ℝ × ℝ) :
    partialY (fun p ↦ f (p.1 ^ 2 + p.2 ^ 2)) q = 2 * q.2 * deriv f (q.1 ^ 2 + q.2 ^ 2) := by
  have hcomp := (hf.differentiable (by simp) (radSq q)).hasDerivAt.comp_hasFDerivAt q
    (hasFDerivAt_radSq q)
  change fderiv ℝ (f ∘ radSq) q (0, 1) = _; rw [hcomp.fderiv]; simp [radSq]; ring

private theorem partialX_fst_mul_comp_radSq {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (q : ℝ × ℝ) :
    partialX (fun p ↦ p.1 * g (p.1 ^ 2 + p.2 ^ 2)) q =
      g (q.1 ^ 2 + q.2 ^ 2) + 2 * q.1 ^ 2 * deriv g (q.1 ^ 2 + q.2 ^ 2) := by
  have hmul := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).mul
    ((hg.differentiable (by simp) (radSq q)).hasDerivAt.comp_hasFDerivAt q (hasFDerivAt_radSq q))
  change fderiv ℝ (Prod.fst * (g ∘ radSq)) q (1, 0) = _; rw [hmul.fderiv]; simp [radSq]; ring

private theorem partialY_neg_snd_mul_comp_radSq {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (q : ℝ × ℝ) :
    partialY (fun p ↦ -p.2 * g (p.1 ^ 2 + p.2 ^ 2)) q =
      -(g (q.1 ^ 2 + q.2 ^ 2) + 2 * q.2 ^ 2 * deriv g (q.1 ^ 2 + q.2 ^ 2)) := by
  have hmul := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).neg.mul
    ((hg.differentiable (by simp) (radSq q)).hasDerivAt.comp_hasFDerivAt q (hasFDerivAt_radSq q))
  change fderiv ℝ ((-Prod.snd) * (g ∘ radSq)) q (0, 1) = _; rw [hmul.fderiv]; simp [radSq]; ring

/-- The radially symmetric Lutz-twist smooth 1-form `f(x² + y²) dz + g(x² + y²)(x dy - y dx)` on
`ℝ³` (invariant under `z ↦ z + 2π`, so descending to `S¹ × D²`). -/
def lutzContactForm (f g : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1 :=
  verticallyInvariantForm
    (fun q ↦ f (q.1 ^ 2 + q.2 ^ 2)) (fun q ↦ -q.2 * g (q.1 ^ 2 + q.2 ^ 2))
    (fun q ↦ q.1 * g (q.1 ^ 2 + q.2 ^ 2))
    (hf.comp contDiff_radSq) (contDiff_snd.neg.mul (hg.comp contDiff_radSq))
    (contDiff_fst.mul (hg.comp contDiff_radSq))

/-- Pointwise evaluation of `lutzContactForm f g`. -/
@[simp] theorem lutzContactForm_apply (f g : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (p : ℝ × ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    (lutzContactForm f g hf hg).1 p ![v] =
      f (p.1 ^ 2 + p.2.1 ^ 2) * v.2.2 +
        g (p.1 ^ 2 + p.2.1 ^ 2) * (p.1 * v.2.1 - p.2.1 * v.1) := by
  rw [lutzContactForm, verticallyInvariantForm_apply]; ring

/-- `z`-translation invariance of `lutzContactForm f g`. -/
theorem lutzContactForm_z_invariant (f g : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (p : ℝ × ℝ × ℝ) (t : ℝ) (v : ℝ × ℝ × ℝ) :
    (lutzContactForm f g hf hg).1 (p.1, p.2.1, p.2.2 + t) ![v] =
      (lutzContactForm f g hf hg).1 p ![v] :=
  verticallyInvariantForm_z_invariant _ _ _ _ _ _ p t v

/-- Explicit exterior derivative of `lutzContactForm f g`. -/
theorem mextDeriv_lutzContactForm_apply (f g : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (p : ℝ × ℝ × ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    mextDeriv (lutzContactForm f g hf hg).1 p ![v, w] =
      2 * deriv f (p.1 ^ 2 + p.2.1 ^ 2) *
          ((p.1 * v.1 + p.2.1 * v.2.1) * w.2.2 - (p.1 * w.1 + p.2.1 * w.2.1) * v.2.2) +
        2 * (g (p.1 ^ 2 + p.2.1 ^ 2) + (p.1 ^ 2 + p.2.1 ^ 2) * deriv g (p.1 ^ 2 + p.2.1 ^ 2)) *
          (v.1 * w.2.1 - w.1 * v.2.1) := by
  rw [lutzContactForm, mextDeriv_verticallyInvariantForm_apply,
    partialX_comp_radSq hf, partialY_comp_radSq hf,
    partialX_fst_mul_comp_radSq hg, partialY_neg_snd_mul_comp_radSq hg]; ring

/-- Contact density of `lutzContactForm f g` equals `2 * radialContactDensity f g (x² + y²)`. -/
theorem lutzContactForm_density_eq (f g : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (q : ℝ × ℝ) :
    verticallyInvariantContactDensity
        (fun p ↦ f (p.1 ^ 2 + p.2 ^ 2)) (fun p ↦ -p.2 * g (p.1 ^ 2 + p.2 ^ 2))
        (fun p ↦ p.1 * g (p.1 ^ 2 + p.2 ^ 2)) q =
      2 * radialContactDensity f g (q.1 ^ 2 + q.2 ^ 2) := by
  rw [verticallyInvariantContactDensity_apply, radialContactDensity_apply,
    partialX_comp_radSq hf, partialY_comp_radSq hf,
    partialX_fst_mul_comp_radSq hg, partialY_neg_snd_mul_comp_radSq hg]; ring

/-- Positive `radialContactDensity` on `[0, ∞)` implies `(lutzContactForm f g).IsContactForm`. -/
theorem isContactForm_lutzContactForm {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hpos : ∀ s ≥ 0, 0 < radialContactDensity f g s) :
    (lutzContactForm f g hf hg).IsContactForm := by
  apply isContactForm_verticallyInvariantForm
  intro q; rw [lutzContactForm_density_eq f g hf hg q]
  linarith [hpos (q.1 ^ 2 + q.2 ^ 2) (by positivity)]

/-! ### Section 3: Half, Full, and Trigonometric Lutz-Twist Models -/

/-- Radial profile `f_half(s) = 1 - 2s` of the half Lutz twist. -/
def halfLutzF (s : ℝ) : ℝ := 1 - 2 * s

/-- Radial profile `g_half(s) = 1 - s` of the half Lutz twist. -/
def halfLutzG (s : ℝ) : ℝ := 1 - s

/-- Evaluation of `halfLutzF`. -/
theorem halfLutzF_apply (s : ℝ) : halfLutzF s = 1 - 2 * s := by rfl

/-- Evaluation of `halfLutzG`. -/
theorem halfLutzG_apply (s : ℝ) : halfLutzG s = 1 - s := by rfl

/-- Smoothness of `halfLutzF`. -/
theorem contDiff_halfLutzF : ContDiff ℝ ∞ halfLutzF :=
  contDiff_const.sub (contDiff_const.mul contDiff_id)

/-- Smoothness of `halfLutzG`. -/
theorem contDiff_halfLutzG : ContDiff ℝ ∞ halfLutzG := contDiff_const.sub contDiff_id

/-- Exact radial contact density of the half Lutz twist: `2 s² - 2 s + 1`. -/
theorem halfLutz_radialContactDensity_eq (s : ℝ) :
    radialContactDensity halfLutzF halfLutzG s = 2 * s ^ 2 - 2 * s + 1 := by
  have hf : HasDerivAt halfLutzF (-2) s := by
    convert (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).const_mul (2 : ℝ)) using 1
    · ext x; simp [halfLutzF_apply]
    · norm_num
  have hg : HasDerivAt halfLutzG (-1) s := by
    convert (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s) using 1
    · ext x; simp [halfLutzG_apply]
    · norm_num
  rw [radialContactDensity_apply, hf.deriv, hg.deriv, halfLutzF_apply, halfLutzG_apply]; ring

/-- Uniform lower bound `radialContactDensity halfLutzF halfLutzG s ≥ 1/2`. -/
theorem halfLutz_radialContactDensity_ge (s : ℝ) :
    (1 / 2 : ℝ) ≤ radialContactDensity halfLutzF halfLutzG s := by
  rw [halfLutz_radialContactDensity_eq]; nlinarith [sq_nonneg (s - 1 / 2)]

/-- Explicit smooth half Lutz-twist contact 1-form on `ℝ³`. -/
def halfLutzContactForm : SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1 :=
  lutzContactForm halfLutzF halfLutzG contDiff_halfLutzF contDiff_halfLutzG

/-- The half Lutz-twist 1-form is a contact form. -/
theorem isContactForm_halfLutzContactForm : halfLutzContactForm.IsContactForm :=
  isContactForm_lutzContactForm contDiff_halfLutzF contDiff_halfLutzG fun s _ ↦
    lt_of_lt_of_le (by norm_num) (halfLutz_radialContactDensity_ge s)

/-- Radial profile `f_full(s) = 2 s² - 5 s + 2` of the full Lutz twist. -/
def fullLutzF (s : ℝ) : ℝ := 2 * s ^ 2 - 5 * s + 2

/-- Radial profile `g_full(s) = s² - 4 s + 3` of the full Lutz twist. -/
def fullLutzG (s : ℝ) : ℝ := s ^ 2 - 4 * s + 3

/-- Evaluation of `fullLutzF`. -/
theorem fullLutzF_apply (s : ℝ) : fullLutzF s = 2 * s ^ 2 - 5 * s + 2 := by rfl

/-- Evaluation of `fullLutzG`. -/
theorem fullLutzG_apply (s : ℝ) : fullLutzG s = s ^ 2 - 4 * s + 3 := by rfl

/-- Smoothness of `fullLutzF`. -/
theorem contDiff_fullLutzF : ContDiff ℝ ∞ fullLutzF :=
  ((contDiff_const.mul (contDiff_id.pow 2)).sub (contDiff_const.mul contDiff_id)).add contDiff_const

/-- Smoothness of `fullLutzG`. -/
theorem contDiff_fullLutzG : ContDiff ℝ ∞ fullLutzG :=
  ((contDiff_id.pow 2).sub (contDiff_const.mul contDiff_id)).add contDiff_const

/-- Exact radial contact density of the full Lutz twist: `2 s⁴ - 10 s³ + 20 s² - 16 s + 6`. -/
theorem fullLutz_radialContactDensity_eq (s : ℝ) :
    radialContactDensity fullLutzF fullLutzG s =
      2 * s ^ 4 - 10 * s ^ 3 + 20 * s ^ 2 - 16 * s + 6 := by
  have hf : HasDerivAt fullLutzF (4 * s - 5) s := by
    convert (((hasDerivAt_pow 2 s).const_mul (2 : ℝ)).sub
      ((hasDerivAt_id s).const_mul (5 : ℝ))).add (hasDerivAt_const s (2 : ℝ)) using 1
    · ext x; simp [fullLutzF_apply]
    · norm_num; ring
  have hg : HasDerivAt fullLutzG (2 * s - 4) s := by
    convert ((hasDerivAt_pow 2 s).sub
      ((hasDerivAt_id s).const_mul (4 : ℝ))).add (hasDerivAt_const s (3 : ℝ)) using 1
    · ext x; simp [fullLutzG_apply]
    · norm_num
  rw [radialContactDensity_apply, hf.deriv, hg.deriv, fullLutzF_apply, fullLutzG_apply]; ring

/-- Uniform lower bound `radialContactDensity fullLutzF fullLutzG s ≥ 4/3`. -/
theorem fullLutz_radialContactDensity_ge (s : ℝ) :
    (4 / 3 : ℝ) ≤ radialContactDensity fullLutzF fullLutzG s := by
  rw [fullLutz_radialContactDensity_eq]
  have h1 : 0 ≤ 2 * (s ^ 2 - 5 / 2 * s + 3 / 2) ^ 2 := by positivity
  have h2 : 0 ≤ 3 / 2 * (s - 1 / 3) ^ 2 := by positivity
  linarith

/-- Explicit smooth full Lutz-twist contact 1-form on `ℝ³`. -/
def fullLutzContactForm : SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1 :=
  lutzContactForm fullLutzF fullLutzG contDiff_fullLutzF contDiff_fullLutzG

/-- The full Lutz-twist 1-form is a contact form. -/
theorem isContactForm_fullLutzContactForm : fullLutzContactForm.IsContactForm :=
  isContactForm_lutzContactForm contDiff_fullLutzF contDiff_fullLutzG fun s _ ↦
    lt_of_lt_of_le (by norm_num) (fullLutz_radialContactDensity_ge s)

/-- Exact polar Wronskian of `h₁(r) = cos(k r)`, `h₂(r) = r sin(k r)`. -/
theorem trigLutzWronskian_eq (k r : ℝ) :
    polarWronskian (fun t ↦ Real.cos (k * t)) (fun t ↦ t * Real.sin (k * t)) r =
      k * r + Real.sin (k * r) * Real.cos (k * r) := by
  have hlin : HasDerivAt (fun t : ℝ ↦ k * t) k r := by simpa using (hasDerivAt_id r).const_mul k
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.cos (k * t)) (-Real.sin (k * r) * k) r :=
    (Real.hasDerivAt_cos (k * r)).comp r hlin
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (k * t)) (Real.cos (k * r) * k) r :=
    (Real.hasDerivAt_sin (k * r)).comp r hlin
  have h2 : HasDerivAt (fun t : ℝ ↦ t * Real.sin (k * t))
      (1 * Real.sin (k * r) + r * (Real.cos (k * r) * k)) r :=
    (hasDerivAt_id r).mul hsin
  rw [polarWronskian_apply, h1.deriv, h2.deriv]
  have htrig := congrArg (fun t ↦ k * r * t) (Real.sin_sq_add_cos_sq (k * r))
  linarith

/-- Positivity of the trigonometric Lutz polar Wronskian for all `k > 0` and `r > 0`. -/
theorem trigLutzWronskian_pos {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    0 < polarWronskian (fun t ↦ Real.cos (k * t)) (fun t ↦ t * Real.sin (k * t)) r := by
  rw [trigLutzWronskian_eq]
  have h2kr : 0 < 2 * (k * r) := by positivity
  have hsin2 : 2 * (Real.sin (k * r) * Real.cos (k * r)) = Real.sin (2 * (k * r)) := by
    rw [Real.sin_two_mul]; ring
  have hbound : -(2 * (k * r)) < Real.sin (2 * (k * r)) := by
    by_cases hle : 2 * (k * r) ≤ Real.pi
    · linarith [Real.sin_nonneg_of_nonneg_of_le_pi h2kr.le hle]
    · push Not at hle; linarith [Real.neg_one_le_sin (2 * (k * r)), Real.pi_gt_three]
  linarith

/-- **Lutz-twist contact form positivity.** For any smooth radial profile `(f, g)` with
`radialContactDensity f g s > 0` for all `s ≥ 0`: (i) `polarWronskian` equals
`2 r · radialContactDensity f g (r²) > 0` for `r > 0`; (ii) the `z`-invariant 1-form
`lutzContactForm f g` is a contact form; and (iii) the half, full, and trigonometric Lutz models
satisfy positivity. -/
theorem lutzTwist_contactForm_positivity {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hpos : ∀ s ≥ 0, 0 < radialContactDensity f g s) :
    (∀ r > 0,
      polarWronskian (fun t ↦ f (t ^ 2)) (fun t ↦ t ^ 2 * g (t ^ 2)) r =
        2 * r * radialContactDensity f g (r ^ 2) ∧
      0 < polarWronskian (fun t ↦ f (t ^ 2)) (fun t ↦ t ^ 2 * g (t ^ 2)) r) ∧
    (lutzContactForm f g hf hg).IsContactForm ∧
    (∀ p t v,
      (lutzContactForm f g hf hg).1 (p.1, p.2.1, p.2.2 + t) ![v] =
        (lutzContactForm f g hf hg).1 p ![v]) ∧
    halfLutzContactForm.IsContactForm ∧
    fullLutzContactForm.IsContactForm ∧
    (∀ k > 0, ∀ r > 0,
      0 < polarWronskian (fun t ↦ Real.cos (k * t)) (fun t ↦ t * Real.sin (k * t)) r) := by
  refine ⟨fun r hr ↦ ?_, isContactForm_lutzContactForm hf hg hpos,
    lutzContactForm_z_invariant f g hf hg, isContactForm_halfLutzContactForm,
    isContactForm_fullLutzContactForm, fun k hk r hr ↦ trigLutzWronskian_pos hk hr⟩
  have hfr : DifferentiableAt ℝ f (r ^ 2) := hf.differentiable (by simp) (r ^ 2)
  have hgr : DifferentiableAt ℝ g (r ^ 2) := hg.differentiable (by simp) (r ^ 2)
  exact ⟨polarWronskian_of_radialProfile hfr hgr,
    polarWronskian_pos_of_radialContactDensity_pos hr hfr hgr (hpos (r ^ 2) (sq_nonneg r))⟩

/-! ### Section 4: Horizontal Overtwisted Disks and Radial Plane-Field Homotopy Shifts -/

/-- Embedded horizontal overtwisted disk `{(x, y, 0) : x² + y² ≤ r₀²}` for a smooth 1-form `α`
on `ℝ³`: `r₀ > 0`, `α.IsContactForm`, Legendrian boundary `r = r₀` where `ker α = T D_{r₀}` along
all of `∂D_{r₀}`, isolated horizontal tangency at the origin, non-vanishing azimuthal pairing on
`0 < r < r₀`, and opposite vertical co-orientations at the origin versus along the entire boundary
circle `∂D_{r₀}` (forcing `tb(∂D_{r₀}, D_{r₀}) = 0`). -/
def IsHorizontalOvertwistedDisk (α : SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1) (r₀ : ℝ) :
    Prop :=
  0 < r₀ ∧
  α.IsContactForm ∧
  (∀ θ v₁ v₂ : ℝ, α.1 (r₀ * Real.cos θ, r₀ * Real.sin θ, 0) ![(v₁, v₂, 0)] = 0) ∧
  (∀ v₁ v₂ : ℝ, α.1 (0, 0, 0) ![(v₁, v₂, 0)] = 0) ∧
  (∀ x y : ℝ, 0 < x ^ 2 + y ^ 2 → x ^ 2 + y ^ 2 < r₀ ^ 2 →
    α.1 (x, y, 0) ![(-y, x, 0)] ≠ 0) ∧
  0 < α.1 (0, 0, 0) ![(0, 0, 1)] ∧
  (∀ θ : ℝ, α.1 (r₀ * Real.cos θ, r₀ * Real.sin θ, 0) ![(0, 0, 1)] < 0)

/-- Definitional characterization of `IsHorizontalOvertwistedDisk`. -/
theorem isHorizontalOvertwistedDisk_iff (α : SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1)
    (r₀ : ℝ) :
    IsHorizontalOvertwistedDisk α r₀ ↔
      0 < r₀ ∧ α.IsContactForm ∧
      (∀ θ v₁ v₂ : ℝ,
        α.1 (r₀ * Real.cos θ, r₀ * Real.sin θ, 0) ![(v₁, v₂, 0)] = 0) ∧
      (∀ v₁ v₂ : ℝ, α.1 (0, 0, 0) ![(v₁, v₂, 0)] = 0) ∧
      (∀ x y : ℝ, 0 < x ^ 2 + y ^ 2 → x ^ 2 + y ^ 2 < r₀ ^ 2 →
        α.1 (x, y, 0) ![(-y, x, 0)] ≠ 0) ∧
      0 < α.1 (0, 0, 0) ![(0, 0, 1)] ∧
      (∀ θ : ℝ, α.1 (r₀ * Real.cos θ, r₀ * Real.sin θ, 0) ![(0, 0, 1)] < 0) := by rfl

/-- Criterion for `lutzContactForm f g` to admit a horizontal overtwisted disk of radius `r₀`. -/
theorem isHorizontalOvertwistedDisk_lutzContactForm {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos : ∀ s ≥ 0, 0 < radialContactDensity f g s)
    (hg0 : g (r₀ ^ 2) = 0) (hg_int : ∀ s, 0 < s → s < r₀ ^ 2 → g s ≠ 0)
    (hf0 : 0 < f 0) (hf1 : f (r₀ ^ 2) < 0) :
    IsHorizontalOvertwistedDisk (lutzContactForm f g hf hg) r₀ := by
  refine ⟨hr₀, isContactForm_lutzContactForm hf hg hpos, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ v₁ v₂
    refine (lutzContactForm_apply f g hf hg (r₀ * Real.cos θ, r₀ * Real.sin θ, 0)
      (v₁, v₂, 0)).trans ?_
    have hsq : (r₀ * Real.cos θ) ^ 2 + (r₀ * Real.sin θ) ^ 2 = r₀ ^ 2 := by
      have := Real.cos_sq_add_sin_sq θ; nlinarith
    dsimp only; rw [hsq, hg0]; ring
  · intro v₁ v₂
    refine (lutzContactForm_apply f g hf hg (0, 0, 0) (v₁, v₂, 0)).trans ?_
    dsimp only; ring
  · intro x y hpos_xy hlt_xy
    have hval := lutzContactForm_apply f g hf hg (x, y, 0) (-y, x, 0)
    have heq : (lutzContactForm f g hf hg).1 (x, y, 0) ![(-y, x, 0)] =
        g (x ^ 2 + y ^ 2) * (x ^ 2 + y ^ 2) := by
      refine hval.trans ?_; dsimp only; ring
    rw [heq]; exact mul_ne_zero (hg_int _ hpos_xy hlt_xy) (ne_of_gt hpos_xy)
  · have hval := lutzContactForm_apply f g hf hg (0, 0, 0) (0, 0, 1)
    have heq : (lutzContactForm f g hf hg).1 (0, 0, 0) ![(0, 0, 1)] = f 0 := by
      refine hval.trans ?_; simp
    exact heq.symm ▸ hf0
  · intro θ
    have hval := lutzContactForm_apply f g hf hg (r₀ * Real.cos θ, r₀ * Real.sin θ, 0) (0, 0, 1)
    have hsq : (r₀ * Real.cos θ) ^ 2 + (r₀ * Real.sin θ) ^ 2 = r₀ ^ 2 := by
      have := Real.cos_sq_add_sin_sq θ; nlinarith
    have heq : (lutzContactForm f g hf hg).1 (r₀ * Real.cos θ, r₀ * Real.sin θ, 0) ![(0, 0, 1)] =
        f (r₀ ^ 2) := by
      refine hval.trans ?_; dsimp only; rw [hsq]; ring
    exact heq.symm ▸ hf1

/-- The half Lutz-twist contact form admits a horizontal overtwisted disk of radius `1`. -/
theorem halfLutzContactForm_isHorizontalOvertwistedDisk :
    IsHorizontalOvertwistedDisk halfLutzContactForm 1 := by
  apply isHorizontalOvertwistedDisk_lutzContactForm contDiff_halfLutzF contDiff_halfLutzG
    zero_lt_one (fun s _ ↦ lt_of_lt_of_le (by norm_num) (halfLutz_radialContactDensity_ge s))
  · norm_num [halfLutzG_apply]
  · intro s _ hs; simp only [halfLutzG_apply]; linarith
  · norm_num [halfLutzF_apply]
  · norm_num [halfLutzF_apply]

/-- The full Lutz-twist contact form admits a horizontal overtwisted disk of radius `1`. -/
theorem fullLutzContactForm_isHorizontalOvertwistedDisk :
    IsHorizontalOvertwistedDisk fullLutzContactForm 1 := by
  apply isHorizontalOvertwistedDisk_lutzContactForm contDiff_fullLutzF contDiff_fullLutzG
    zero_lt_one (fun s _ ↦ lt_of_lt_of_le (by norm_num) (fullLutz_radialContactDensity_ge s))
  · norm_num [fullLutzG_apply]
  · intro s _ hs
    simp only [fullLutzG_apply]
    have hfac : s ^ 2 - 4 * s + 3 = (1 - s) * (3 - s) := by ring
    rw [hfac]; exact ne_of_gt (mul_pos (by linarith) (by linarith))
  · norm_num [fullLutzF_apply]
  · norm_num [fullLutzF_apply]

/-- The standard radial contact form `dz + x dy - y dx` on `ℝ³` (`f = 1`, `g = 1`). -/
def standardRadialContactForm : SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1 :=
  lutzContactForm (fun _ ↦ 1) (fun _ ↦ 1) contDiff_const contDiff_const

/-- The standard radial contact form is a contact form and admits no horizontal overtwisted
disk of any radius `r₀`. -/
theorem standardRadialContactForm_not_isHorizontalOvertwistedDisk (r₀ : ℝ) :
    standardRadialContactForm.IsContactForm ∧
      ¬ IsHorizontalOvertwistedDisk standardRadialContactForm r₀ := by
  refine ⟨isContactForm_lutzContactForm contDiff_const contDiff_const fun s _ ↦ ?_, fun h ↦ ?_⟩
  · simp [radialContactDensity_apply]
  · have hneg := h.2.2.2.2.2.2 0
    have hval : standardRadialContactForm.1 (r₀ * Real.cos 0, r₀ * Real.sin 0, 0) ![(0, 0, 1)] =
        1 := by
      refine (lutzContactForm_apply (fun _ ↦ 1) (fun _ ↦ 1) contDiff_const contDiff_const
        (r₀ * Real.cos 0, r₀ * Real.sin 0, 0) (0, 0, 1)).trans ?_
      dsimp only; ring
    linarith

/-- Non-vanishing of `(f(r²), r² g(r²)) ∈ ℝ² \ {0}` whenever `radialContactDensity f g > 0`. -/
theorem radialProfile_ne_zero {f g : ℝ → ℝ}
    (hpos : ∀ s ≥ 0, 0 < radialContactDensity f g s) (r : ℝ) :
    (f (r ^ 2), r ^ 2 * g (r ^ 2)) ≠ (0, 0) := by
  intro h
  have h1 : f (r ^ 2) = 0 := congrArg Prod.fst h
  have h2 : r ^ 2 * g (r ^ 2) = 0 := congrArg Prod.snd h
  have hd := hpos (r ^ 2) (sq_nonneg r)
  rw [radialContactDensity_apply, h1, zero_mul, zero_sub] at hd
  have hmul : r ^ 2 * deriv f (r ^ 2) * g (r ^ 2) = deriv f (r ^ 2) * (r ^ 2 * g (r ^ 2)) := by
    ring
  rw [hmul, h2, mul_zero, neg_zero] at hd
  exact lt_irrefl 0 hd

/-- Continuous lifted radial phase `θ` on `I ⊆ ℝ` for `(h₁, h₂)`:
`(h₁ r, h₂ r) = ρ (cos (θ r), sin (θ r))` with `ρ > 0`. -/
def IsLiftedRadialPhase (h₁ h₂ θ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ContinuousOn θ I ∧
  ∀ r ∈ I, ∃ ρ > 0, h₁ r = ρ * Real.cos (θ r) ∧ h₂ r = ρ * Real.sin (θ r)

/-- Definitional characterization of `IsLiftedRadialPhase`. -/
theorem isLiftedRadialPhase_iff (h₁ h₂ θ : ℝ → ℝ) (I : Set ℝ) :
    IsLiftedRadialPhase h₁ h₂ θ I ↔
      ContinuousOn θ I ∧
      ∀ r ∈ I, ∃ ρ > 0, h₁ r = ρ * Real.cos (θ r) ∧ h₂ r = ρ * Real.sin (θ r) := by rfl

private def radialNorm (h₁ h₂ : ℝ → ℝ) (r : ℝ) : ℝ := Real.sqrt (h₁ r ^ 2 + h₂ r ^ 2)

private theorem radialNorm_pos {h₁ h₂ : ℝ → ℝ} {r : ℝ} (hne : (h₁ r, h₂ r) ≠ (0, 0)) :
    0 < radialNorm h₁ h₂ r := by
  apply Real.sqrt_pos.mpr; by_contra hle; push Not at hle
  exact hne (Prod.ext (by nlinarith [sq_nonneg (h₁ r), sq_nonneg (h₂ r)])
    (by nlinarith [sq_nonneg (h₁ r), sq_nonneg (h₂ r)]))

private theorem div_radialNorm_abs_le_one (h₁ h₂ : ℝ → ℝ) (r : ℝ) :
    -1 ≤ h₁ r / radialNorm h₁ h₂ r ∧ h₁ r / radialNorm h₁ h₂ r ≤ 1 := by
  by_cases h0 : radialNorm h₁ h₂ r = 0
  · simp [h0]
  · have hpos : 0 < radialNorm h₁ h₂ r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    have hsq : h₁ r ^ 2 ≤ (radialNorm h₁ h₂ r) ^ 2 := by
      rw [radialNorm, Real.sq_sqrt (by positivity)]; linarith [sq_nonneg (h₂ r)]
    have habs : |h₁ r| ≤ radialNorm h₁ h₂ r := by
      have := sq_le_sq.mp hsq; rwa [abs_of_pos hpos] at this
    have ⟨hlo, hhi⟩ := abs_le.mp habs
    exact ⟨(le_div_iff₀ hpos).mpr (by linarith), (div_le_iff₀ hpos).mpr (by linarith)⟩

private theorem arccos_lift_upper {h₁ h₂ : ℝ → ℝ} {r : ℝ} (hne : (h₁ r, h₂ r) ≠ (0, 0))
    (h2nn : 0 ≤ h₂ r) :
    h₁ r = radialNorm h₁ h₂ r * Real.cos (Real.arccos (h₁ r / radialNorm h₁ h₂ r)) ∧
    h₂ r = radialNorm h₁ h₂ r * Real.sin (Real.arccos (h₁ r / radialNorm h₁ h₂ r)) := by
  have hρ : 0 < radialNorm h₁ h₂ r := radialNorm_pos hne
  have hρne : radialNorm h₁ h₂ r ≠ 0 := ne_of_gt hρ
  have ⟨hlo, hhi⟩ := div_radialNorm_abs_le_one h₁ h₂ r
  refine ⟨by rw [Real.cos_arccos hlo hhi]; field_simp, ?_⟩
  rw [Real.sin_arccos]
  have hsq : 1 - (h₁ r / radialNorm h₁ h₂ r) ^ 2 = (h₂ r / radialNorm h₁ h₂ r) ^ 2 := by
    have hρsq : (radialNorm h₁ h₂ r) ^ 2 = h₁ r ^ 2 + h₂ r ^ 2 := Real.sq_sqrt (by positivity)
    field_simp; linarith
  rw [hsq, Real.sqrt_sq (div_nonneg h2nn hρ.le)]; field_simp

private theorem arccos_lift_lower {h₁ h₂ : ℝ → ℝ} {r : ℝ} (hne : (h₁ r, h₂ r) ≠ (0, 0))
    (h2np : h₂ r ≤ 0) :
    h₁ r = radialNorm h₁ h₂ r *
        Real.cos (2 * Real.pi - Real.arccos (h₁ r / radialNorm h₁ h₂ r)) ∧
    h₂ r = radialNorm h₁ h₂ r *
        Real.sin (2 * Real.pi - Real.arccos (h₁ r / radialNorm h₁ h₂ r)) := by
  have hρ : 0 < radialNorm h₁ h₂ r := radialNorm_pos hne
  have hρne : radialNorm h₁ h₂ r ≠ 0 := ne_of_gt hρ
  have ⟨hlo, hhi⟩ := div_radialNorm_abs_le_one h₁ h₂ r
  refine ⟨by rw [Real.cos_two_pi_sub, Real.cos_arccos hlo hhi]; field_simp, ?_⟩
  rw [Real.sin_two_pi_sub, Real.sin_arccos]
  have hsq : 1 - (h₁ r / radialNorm h₁ h₂ r) ^ 2 = (-h₂ r / radialNorm h₁ h₂ r) ^ 2 := by
    have hρsq : (radialNorm h₁ h₂ r) ^ 2 = h₁ r ^ 2 + h₂ r ^ 2 := Real.sq_sqrt (by positivity)
    field_simp; linarith
  rw [hsq, Real.sqrt_sq (div_nonneg (neg_nonneg.mpr h2np) hρ.le)]; field_simp

private theorem continuous_arccos_div_radialNorm {h₁ h₂ : ℝ → ℝ}
    (hc₁ : Continuous h₁) (hc₂ : Continuous h₂) (hne : ∀ r, (h₁ r, h₂ r) ≠ (0, 0)) :
    Continuous (fun r ↦ Real.arccos (h₁ r / radialNorm h₁ h₂ r)) :=
  Real.continuous_arccos.comp (hc₁.div (Real.continuous_sqrt.comp ((hc₁.pow 2).add (hc₂.pow 2)))
    (fun r ↦ ne_of_gt (radialNorm_pos (hne r))))

/-- Continuous lifted radial phase angle for the half Lutz twist on `[0, 1]`. -/
def halfLutzPhase (r : ℝ) : ℝ :=
  Real.arccos (halfLutzF (r ^ 2) /
    radialNorm (fun t ↦ halfLutzF (t ^ 2)) (fun t ↦ t ^ 2 * halfLutzG (t ^ 2)) r)

/-- The half Lutz twist undergoes an exact half-turn (`0 → π/2 → π`) across `r ∈ [0, 1]`. -/
theorem halfLutzPhase_homotopy_shift :
    IsLiftedRadialPhase (fun t ↦ halfLutzF (t ^ 2)) (fun t ↦ t ^ 2 * halfLutzG (t ^ 2))
      halfLutzPhase (Set.Icc 0 1) ∧
    halfLutzPhase 0 = 0 ∧ halfLutzPhase (1 / Real.sqrt 2) = Real.pi / 2 ∧
    halfLutzPhase 1 = Real.pi ∧ halfLutzPhase 1 - halfLutzPhase 0 = Real.pi := by
  let h₁ : ℝ → ℝ := fun t ↦ halfLutzF (t ^ 2)
  let h₂ : ℝ → ℝ := fun t ↦ t ^ 2 * halfLutzG (t ^ 2)
  have hne : ∀ r, (h₁ r, h₂ r) ≠ (0, 0) := radialProfile_ne_zero fun s _ ↦
    lt_of_lt_of_le (by norm_num) (halfLutz_radialContactDensity_ge s)
  have hcont : Continuous halfLutzPhase := continuous_arccos_div_radialNorm
    (contDiff_halfLutzF.continuous.comp (continuous_pow 2))
    ((continuous_pow 2).mul (contDiff_halfLutzG.continuous.comp (continuous_pow 2))) hne
  have hlift : IsLiftedRadialPhase h₁ h₂ halfLutzPhase (Set.Icc 0 1) := by
    refine ⟨hcont.continuousOn, fun r hr ↦ ?_⟩
    have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
    have h2nn : 0 ≤ h₂ r := by simp only [h₂, halfLutzG_apply]; nlinarith [sq_nonneg r]
    exact ⟨radialNorm h₁ h₂ r, radialNorm_pos (hne r), arccos_lift_upper (hne r) h2nn⟩
  have h0 : halfLutzPhase 0 = 0 := by
    simp [halfLutzPhase, radialNorm, halfLutzF_apply, halfLutzG_apply]
  have hmid : halfLutzPhase (1 / Real.sqrt 2) = Real.pi / 2 := by
    have hsq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hf0 : halfLutzF ((1 / Real.sqrt 2) ^ 2) = 0 := by rw [hsq]; norm_num [halfLutzF_apply]
    simp only [halfLutzPhase, hf0, zero_div, Real.arccos_zero]
  have h1 : halfLutzPhase 1 = Real.pi := by
    have harg : halfLutzF (1 ^ 2) / radialNorm h₁ h₂ 1 = -1 := by
      simp only [radialNorm, h₁, h₂, halfLutzF_apply, halfLutzG_apply]; norm_num
    rw [halfLutzPhase, harg, Real.arccos_neg_one]
  exact ⟨hlift, h0, hmid, h1, by linarith⟩

/-- Continuous lifted radial phase angle for the full Lutz twist on `[0, √3]`. -/
def fullLutzPhase (r : ℝ) : ℝ :=
  if r ≤ 1 then
    Real.arccos (fullLutzF (r ^ 2) /
      radialNorm (fun t ↦ fullLutzF (t ^ 2)) (fun t ↦ t ^ 2 * fullLutzG (t ^ 2)) r)
  else
    2 * Real.pi - Real.arccos (fullLutzF (r ^ 2) /
      radialNorm (fun t ↦ fullLutzF (t ^ 2)) (fun t ↦ t ^ 2 * fullLutzG (t ^ 2)) r)

/-- The full Lutz twist completes a positive `2π` rotation (`0 → π/2 → π → 3π/2 → 2π`) across
`r ∈ [0, √3]`, adding winding number `+1` while preserving boundary co-orientation for `s > 3`. -/
theorem fullLutzPhase_homotopy_shift :
    IsLiftedRadialPhase (fun t ↦ fullLutzF (t ^ 2)) (fun t ↦ t ^ 2 * fullLutzG (t ^ 2))
      fullLutzPhase (Set.Icc 0 (Real.sqrt 3)) ∧
    fullLutzPhase 0 = 0 ∧ fullLutzPhase (1 / Real.sqrt 2) = Real.pi / 2 ∧
    fullLutzPhase 1 = Real.pi ∧ fullLutzPhase (Real.sqrt 2) = 3 * Real.pi / 2 ∧
    fullLutzPhase (Real.sqrt 3) = 2 * Real.pi ∧
    fullLutzPhase (Real.sqrt 3) - fullLutzPhase 0 = 2 * Real.pi ∧
    (∀ s > 3, 0 < fullLutzF s ∧ 0 < fullLutzG s) := by
  let h₁ : ℝ → ℝ := fun t ↦ fullLutzF (t ^ 2)
  let h₂ : ℝ → ℝ := fun t ↦ t ^ 2 * fullLutzG (t ^ 2)
  have hne : ∀ r, (h₁ r, h₂ r) ≠ (0, 0) := radialProfile_ne_zero fun s _ ↦
    lt_of_lt_of_le (by norm_num) (fullLutz_radialContactDensity_ge s)
  let α : ℝ → ℝ := fun r ↦ Real.arccos (h₁ r / radialNorm h₁ h₂ r)
  have hα_cont : Continuous α := continuous_arccos_div_radialNorm
    (contDiff_fullLutzF.continuous.comp (continuous_pow 2))
    ((continuous_pow 2).mul (contDiff_fullLutzG.continuous.comp (continuous_pow 2))) hne
  have hα1 : α 1 = Real.pi := by
    have harg : h₁ 1 / radialNorm h₁ h₂ 1 = -1 := by
      simp only [radialNorm, h₁, h₂, fullLutzF_apply, fullLutzG_apply]; norm_num
    rw [show α 1 = Real.arccos (h₁ 1 / radialNorm h₁ h₂ 1) from rfl, harg, Real.arccos_neg_one]
  have hcont : Continuous fullLutzPhase := by
    change Continuous (fun r ↦ if r ≤ 1 then α r else 2 * Real.pi - α r)
    exact Continuous.if_le hα_cont (continuous_const.sub hα_cont) continuous_id continuous_const
      fun r hr ↦ by subst hr; linarith [hα1]
  have hlift : IsLiftedRadialPhase h₁ h₂ fullLutzPhase (Set.Icc 0 (Real.sqrt 3)) := by
    refine ⟨hcont.continuousOn, fun r hr ↦ ?_⟩
    by_cases hle : r ≤ 1
    · have h2nn : 0 ≤ h₂ r := by
        simp only [h₂, fullLutzG_apply]
        have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hle]
        rw [show r ^ 2 * ((r ^ 2) ^ 2 - 4 * r ^ 2 + 3) =
            r ^ 2 * (1 - r ^ 2) * (3 - r ^ 2) by ring]
        have : 0 ≤ 1 - r ^ 2 := by linarith
        have : 0 ≤ 3 - r ^ 2 := by linarith
        positivity
      refine ⟨radialNorm h₁ h₂ r, radialNorm_pos (hne r), ?_⟩
      simp only [fullLutzPhase, hle, ↓reduceIte]; exact arccos_lift_upper (hne r) h2nn
    · push Not at hle
      have h2np : h₂ r ≤ 0 := by
        simp only [h₂, fullLutzG_apply]
        have h1lt : 1 < r ^ 2 := by nlinarith
        have hle3 : r ^ 2 ≤ 3 := by
          simpa [sq, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)] using
            mul_self_le_mul_self hr.1 hr.2
        rw [show r ^ 2 * ((r ^ 2) ^ 2 - 4 * r ^ 2 + 3) =
            -(r ^ 2 * (r ^ 2 - 1) * (3 - r ^ 2)) by ring]
        have : 0 ≤ r ^ 2 - 1 := by linarith
        have : 0 ≤ 3 - r ^ 2 := by linarith
        have : 0 ≤ r ^ 2 * (r ^ 2 - 1) * (3 - r ^ 2) := by positivity
        linarith
      refine ⟨radialNorm h₁ h₂ r, radialNorm_pos (hne r), ?_⟩
      simp only [fullLutzPhase, not_le.mpr hle, ↓reduceIte]; exact arccos_lift_lower (hne r) h2np
  have h0 : fullLutzPhase 0 = 0 := by
    have harg : h₁ 0 / radialNorm h₁ h₂ 0 = 1 := by
      simp only [radialNorm, h₁, h₂, fullLutzF_apply, fullLutzG_apply]; norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    simp only [fullLutzPhase, show (0 : ℝ) ≤ 1 by norm_num, ↓reduceIte]
    exact (congrArg Real.arccos harg).trans Real.arccos_one
  have hmid1 : fullLutzPhase (1 / Real.sqrt 2) = Real.pi / 2 := by
    have hle : 1 / Real.sqrt 2 ≤ 1 :=
      div_le_one_of_le₀ (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) (by positivity)
    have hsq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hf0 : fullLutzF ((1 / Real.sqrt 2) ^ 2) = 0 := by rw [hsq]; norm_num [fullLutzF_apply]
    simp only [fullLutzPhase, hle, ↓reduceIte, hf0, zero_div, Real.arccos_zero]
  have h1 : fullLutzPhase 1 = Real.pi := by simp only [fullLutzPhase, le_rfl, ↓reduceIte]; exact hα1
  have hmid2 : fullLutzPhase (Real.sqrt 2) = 3 * Real.pi / 2 := by
    have hgt : ¬ Real.sqrt 2 ≤ 1 := by rw [not_le, Real.lt_sqrt (by norm_num)]; norm_num
    have hf0 : fullLutzF ((Real.sqrt 2) ^ 2) = 0 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num [fullLutzF_apply]
    simp only [fullLutzPhase, hgt, ↓reduceIte, hf0, zero_div, Real.arccos_zero]; ring
  have h3 : fullLutzPhase (Real.sqrt 3) = 2 * Real.pi := by
    have hgt : ¬ Real.sqrt 3 ≤ 1 := by rw [not_le, Real.lt_sqrt (by norm_num)]; norm_num
    have harg : h₁ (Real.sqrt 3) / radialNorm h₁ h₂ (Real.sqrt 3) = 1 := by
      simp only [radialNorm, h₁, h₂, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        fullLutzF_apply, fullLutzG_apply]; norm_num
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    simp only [fullLutzPhase, hgt, ↓reduceIte]
    change 2 * Real.pi - Real.arccos (h₁ (Real.sqrt 3) / radialNorm h₁ h₂ (Real.sqrt 3)) = _
    rw [harg, Real.arccos_one, sub_zero]
  have hbdry : ∀ s > 3, 0 < fullLutzF s ∧ 0 < fullLutzG s := fun s hs ↦ by
    simp only [fullLutzF_apply, fullLutzG_apply]
    exact ⟨by nlinarith [show 2 * s ^ 2 - 5 * s + 2 = (2 * s - 1) * (s - 2) by ring],
      by nlinarith [show s ^ 2 - 4 * s + 3 = (s - 1) * (s - 3) by ring]⟩
  exact ⟨hlift, h0, hmid1, h1, hmid2, h3, by linarith, hbdry⟩

end PaperLib.LowDimTopology.Contact

end
