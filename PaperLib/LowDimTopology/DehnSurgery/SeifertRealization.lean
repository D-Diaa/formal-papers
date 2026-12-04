module

public import PaperLib.LowDimTopology.DehnSurgery.FramingChange
public import TauCeti.LowDimTopology.DehnSurgery.Orientation
public import TauCeti.LowDimTopology.DehnSurgery.Unknot

import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# Seifert Framing Transformations, Canonical `0`-Framed Realization, and Dehn Filling Transport

Seifert framing-number and preferred-framing transformation laws under meridian rotations, twists,
disc conjugation, and circle inversion, the canonical `0`-framed solid-torus neighborhood
`IsSolidTorusNeighborhood.preferredSolidTorusMap`, and orientation-preserving functorial transport
`DehnFilling.congrNeighborhood` across solid-torus re-framings sharing a common knot exterior.

## Main declarations

* `TauCeti.IsSolidTorusNeighborhood.framingNumber_comp_rotateDisc`,
  `TauCeti.IsSolidTorusNeighborhood.framingNumber_comp_twist`,
  `TauCeti.IsSolidTorusNeighborhood.framingNumber_comp_conjDisc`,
  `TauCeti.IsSolidTorusNeighborhood.framingNumber_comp_invCircle`,
  `TauCeti.IsSolidTorusNeighborhood.framingNumber_comp_conjDisc_comp_invCircle`
* `TauCeti.IsSolidTorusNeighborhood.boundaryHomologyCongr_comp_rotateDisc_preferred_basis_zero`,
  `TauCeti.IsSolidTorusNeighborhood.boundaryHomologyCongr_comp_rotateDisc_preferred_basis_one`,
  `TauCeti.IsSolidTorusNeighborhood.preferredCoord_comp_rotateDisc`,
  `TauCeti.IsSolidTorusNeighborhood.boundaryHomologyCongr_comp_twist_preferred_basis_zero`,
  `TauCeti.IsSolidTorusNeighborhood.boundaryHomologyCongr_comp_twist_preferred_basis_one`,
  `TauCeti.IsSolidTorusNeighborhood.preferredCoord_comp_twist`,
  `TauCeti.IsSolidTorusNeighborhood.boundaryHomologyCongr_comp_conjDisc_preferred_basis_zero`,
  `TauCeti.IsSolidTorusNeighborhood.boundaryHomologyCongr_comp_conjDisc_preferred_basis_one`,
  `TauCeti.IsSolidTorusNeighborhood.preferredCoord_comp_conjDisc`,
  `TauCeti.IsSolidTorusNeighborhood.boundaryHomologyCongr_comp_invCircle_preferred_basis_zero`,
  `TauCeti.IsSolidTorusNeighborhood.boundaryHomologyCongr_comp_invCircle_preferred_basis_one`,
  `TauCeti.IsSolidTorusNeighborhood.preferredCoord_comp_invCircle`,
  `boundaryHomologyCongr_comp_conjDisc_comp_invCircle_preferred_basis_zero`,
  `boundaryHomologyCongr_comp_conjDisc_comp_invCircle_preferred_basis_one`,
  `TauCeti.IsSolidTorusNeighborhood.preferredCoord_comp_conjDisc_comp_invCircle`,
  `boundarySlopeCongr_comp_conjDisc_comp_invCircle_preferred_longitude`,
  `TauCeti.IsSolidTorusNeighborhood.preferredValue_comp_twist`,
  `TauCeti.IsSolidTorusNeighborhood.preferredValue_comp_rotateDisc`,
  `TauCeti.IsSolidTorusNeighborhood.preferredValue_comp_conjDisc`,
  `TauCeti.IsSolidTorusNeighborhood.preferredValue_comp_invCircle`,
  `TauCeti.IsSolidTorusNeighborhood.preferredValue_comp_conjDisc_comp_invCircle`
* `TauCeti.IsSolidTorusNeighborhood.preferredSolidTorusMap`,
  `TauCeti.IsSolidTorusNeighborhood.isSolidTorusNeighborhood_preferredSolidTorusMap`,
  `TauCeti.IsSolidTorusNeighborhood.knotExterior_preferredSolidTorusMap`,
  `TauCeti.IsSolidTorusNeighborhood.framingNumber_preferredSolidTorusMap`,
  `TauCeti.IsSolidTorusNeighborhood.preferredFramedBoundaryTorus_preferredSolidTorusMap`,
  `TauCeti.IsSolidTorusNeighborhood.boundaryHomologyMap_preferredSolidTorusMap_basis_one`,
  `TauCeti.IsSolidTorusNeighborhood.value_preferredSolidTorusMap`,
  `TauCeti.framingNumber_unknotSolidTorus_comp_twist`
* `TauCeti.DehnFilling.congrNeighborhood`, `TauCeti.DehnFilling.congrNeighborhood_def`,
  `TauCeti.DehnFilling.isOrientationCompatible_congrNeighborhood_iff`,
  `TauCeti.DehnFilling.ofTwist`, `TauCeti.DehnFilling.ofRotateDisc`,
  `TauCeti.DehnFilling.ofConjDisc`, `TauCeti.DehnFilling.ofInvCircle`,
  `TauCeti.DehnFilling.isOrientationCompatible_ofTwist_iff`,
  `TauCeti.DehnFilling.isOrientationCompatible_ofRotateDisc_iff`,
  `TauCeti.DehnFilling.isOrientationCompatible_ofConjDisc_iff`,
  `TauCeti.DehnFilling.isOrientationCompatible_ofInvCircle_iff`
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Function Topology
open ContinuousMap (singularHomologyMap singularHomologyMap_comp)
open scoped OnePoint Matrix

namespace TauCeti

local notation "𝕋²" => Circle × Circle

namespace IsSolidTorusNeighborhood

/-! ### 1. Seifert framing numbers and canonical geometric realization -/

section SeifertFraming

variable {X : Type} [TopologicalSpace X] [T2Space X] {f f' : Circle → X} {Φ Φ' : SolidTorus → X}
  (h : IsSolidTorusNeighborhood f Φ)
  (h₁ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj (TopCat.of X)))
  (h₂ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj (TopCat.of X)))

private theorem framingNumber_of_basis (h' : IsSolidTorusNeighborhood f' Φ')
    (hext : knotExterior (Φ := Φ') = knotExterior (Φ := Φ)) (hrange : range f' = range f)
    (ε δ k : ℤ) (hε : ε = 1 ∨ ε = -1)
    (h0 : h.boundaryHomologyCongr h' hext (h'.framedBoundaryTorus.basis 0) =
      ε • h.framedBoundaryTorus.basis 0)
    (h1 : h.boundaryHomologyCongr h' hext (h'.framedBoundaryTorus.basis 1) =
      k • h.framedBoundaryTorus.basis 0 + δ • h.framedBoundaryTorus.basis 1) :
    h'.framingNumber h₁ h₂ = ε * (k + δ * h.framingNumber h₁ h₂) := by
  have hsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
  let c : C(↥(range f')ᶜ, ↥(range f)ᶜ) := Homeomorph.setCongr (congrArg compl hrange)
  have hmap (x : h'.framedBoundaryTorus.H) : singularHomologyMap ℤ 1 c (h'.boundaryHomologyMap x) =
      h.boundaryHomologyMap (h.boundaryHomologyCongr h' hext x) := by
    let g₁ : C(frontier (Φ' '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ,
        frontier (Φ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ) :=
      Homeomorph.setCongr (congrArg frontier (compl_image_eq_of_knotExterior_eq hext))
    let i' : C(frontier (Φ' '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ, ↥(range f')ᶜ) :=
      ContinuousMap.inclusion h'.frontier_subset_compl_range
    let i : C(frontier (Φ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ, ↥(range f)ᶜ) :=
      ContinuousMap.inclusion h.frontier_subset_compl_range
    let x₀ : ((singularChains ℤ).obj
        (TopCat.of ↥(frontier (Φ' '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ))).homology 1 := x
    have hi' : h'.boundaryHomologyMap x = singularHomologyMap ℤ 1 i' x₀ := by
      rw [h'.boundaryHomologyMap_def]; rfl
    have hi : h.boundaryHomologyMap (h.boundaryHomologyCongr h' hext x) =
        singularHomologyMap ℤ 1 i (singularHomologyMap ℤ 1 g₁ x₀) := by
      rw [h.boundaryHomologyMap_def, h.boundaryHomologyCongr_apply, h.exteriorFrontierCongr_def]
      rfl
    rw [hi', hi]
    exact (singularHomologyMap_comp (k := ℤ) (n := 1) c i' x₀).symm.trans
      (singularHomologyMap_comp (k := ℤ) (n := 1) i g₁ x₀)
  rw [h'.framingNumber_eq_iff h₁ h₂]
  let cIso : TopCat.of ↥(range f')ᶜ ≅ TopCat.of ↥(range f)ᶜ :=
    TopCat.isoOfHomeo (Homeomorph.setCongr (congrArg compl hrange))
  let cEquiv := (HomologicalComplex.homologyMapIso ((singularChains ℤ).mapIso cIso) 1).toLinearEquiv
  apply cEquiv.injective
  have hc (y) : cEquiv y = singularHomologyMap ℤ 1 c y := rfl
  rw [map_zsmul, hc, hc, hmap, hmap, h1, h0, map_add, map_zsmul, map_zsmul, map_zsmul,
    h.boundaryHomologyMap_framedBoundaryTorus_basis_one h₁ h₂, smul_smul, smul_smul, ← add_zsmul]
  congr 1; linear_combination -(k + δ * h.framingNumber h₁ h₂) * hsq

/-- Rotating the meridian discs leaves the Seifert framing number unchanged. -/
@[simp, grind =] theorem framingNumber_comp_rotateDisc (α : Circle) :
    (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_rotateDisc h α).framingNumber h₁ h₂ =
      h.framingNumber h₁ h₂ := by
  have hfn := h.framingNumber_of_basis h₁ h₂
    (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_rotateDisc h α)
    (PaperLib.LowDimTopology.knotExterior_comp_rotateDisc Φ α) rfl 1 1 0 (Or.inl rfl)
    (by simp [h.boundaryHomologyCongr_comp_rotateDisc_basis_zero α])
    (by simp [h.boundaryHomologyCongr_comp_rotateDisc_basis_one α])
  simpa using hfn

/-- Twisting the solid torus by `n` shifts the Seifert framing number by `+ n`. -/
@[simp, grind =] theorem framingNumber_comp_twist (n : ℤ) :
    (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist h n).framingNumber h₁ h₂ =
      h.framingNumber h₁ h₂ + n := by
  have hfn := h.framingNumber_of_basis h₁ h₂
    (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist h n)
    (PaperLib.LowDimTopology.knotExterior_comp_twist Φ n) rfl 1 1 n (Or.inl rfl)
    (by simp [h.boundaryHomologyCongr_comp_twist_basis_zero n])
    (by rw [h.boundaryHomologyCongr_comp_twist_basis_one n, one_zsmul, add_comm])
  linarith

/-- Conjugating the meridian discs negates the Seifert framing number. -/
@[simp, grind =] theorem framingNumber_comp_conjDisc :
    h.comp_conjDisc.framingNumber h₁ h₂ = -h.framingNumber h₁ h₂ := by
  have hfn := h.framingNumber_of_basis h₁ h₂ h.comp_conjDisc
    (PaperLib.LowDimTopology.knotExterior_comp_conjDisc Φ) rfl (-1) 1 0 (Or.inr rfl)
    (by simp [h.boundaryHomologyCongr_comp_conjDisc_basis_zero])
    (by simp [h.boundaryHomologyCongr_comp_conjDisc_basis_one])
  simpa using hfn

/-- Reversing the longitudinal orientation via `comp_invCircle` negates `framingNumber`. -/
@[simp] theorem framingNumber_comp_invCircle :
    (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h).framingNumber h₁ h₂ =
      -h.framingNumber h₁ h₂ := by
  have hfn := h.framingNumber_of_basis h₁ h₂
    (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h)
    (PaperLib.LowDimTopology.knotExterior_comp_invCircle Φ)
    ((Homeomorph.inv Circle).surjective.range_comp f) 1 (-1) 0 (Or.inl rfl)
    (by simp [h.boundaryHomologyCongr_comp_invCircle_basis_zero])
    (by simp [h.boundaryHomologyCongr_comp_invCircle_basis_one])
  simpa using hfn

/-- Combining disc conjugation with longitudinal inversion leaves `framingNumber` invariant. -/
@[simp] theorem framingNumber_comp_conjDisc_comp_invCircle :
    (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle
        h.comp_conjDisc).framingNumber h₁ h₂ =
      h.framingNumber h₁ h₂ := by
  have hfn := h.framingNumber_of_basis h₁ h₂
    (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h.comp_conjDisc)
    (knotExterior_comp_conjDisc_comp_invCircle Φ) ((Homeomorph.inv Circle).surjective.range_comp f)
    (-1) (-1) 0 (Or.inr rfl)
    (by simp [h.boundaryHomologyCongr_comp_conjDisc_comp_invCircle_basis_zero])
    (by simp [h.boundaryHomologyCongr_comp_conjDisc_comp_invCircle_basis_one])
  simpa using hfn

/-- Meridian-disc rotation preserves the preferred meridian basis vector `μ`. -/
theorem boundaryHomologyCongr_comp_rotateDisc_preferred_basis_zero (α : Circle) :
    h.boundaryHomologyCongr
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_rotateDisc h α)
        (PaperLib.LowDimTopology.knotExterior_comp_rotateDisc Φ α)
        (((PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_rotateDisc
          h α).preferredFramedBoundaryTorus h₁ h₂).basis 0) =
      (h.preferredFramedBoundaryTorus h₁ h₂).basis 0 := by
  rw [preferredFramedBoundaryTorus_basis_zero, preferredFramedBoundaryTorus_basis_zero]
  exact h.boundaryHomologyCongr_comp_rotateDisc_basis_zero α

/-- Meridian-disc rotation preserves the preferred Seifert longitude `λ₀`. -/
theorem boundaryHomologyCongr_comp_rotateDisc_preferred_basis_one (α : Circle) :
    h.boundaryHomologyCongr
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_rotateDisc h α)
        (PaperLib.LowDimTopology.knotExterior_comp_rotateDisc Φ α)
        (((PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_rotateDisc
          h α).preferredFramedBoundaryTorus h₁ h₂).basis 1) =
      (h.preferredFramedBoundaryTorus h₁ h₂).basis 1 := by
  rw [preferredFramedBoundaryTorus_basis_one, preferredFramedBoundaryTorus_basis_one, map_sub,
    map_zsmul, h.boundaryHomologyCongr_comp_rotateDisc_basis_one α,
    h.boundaryHomologyCongr_comp_rotateDisc_basis_zero α, h.framingNumber_comp_rotateDisc h₁ h₂ α]

/-- Meridian-disc rotation leaves preferred `(μ, λ₀)`-coordinates invariant. -/
theorem preferredCoord_comp_rotateDisc (α : Circle) (x : h.framedBoundaryTorus.H) :
    ((PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_rotateDisc
          h α).preferredFramedBoundaryTorus h₁ h₂).coord
        ((h.boundaryHomologyCongr
          (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_rotateDisc h α)
          (PaperLib.LowDimTopology.knotExterior_comp_rotateDisc Φ α)).symm x) =
      (h.preferredFramedBoundaryTorus h₁ h₂).coord x := by
  rw [FramedBoundaryTorus.coord_shiftLongitude, FramedBoundaryTorus.coord_shiftLongitude,
    h.coord_comp_rotateDisc α x, h.framingNumber_comp_rotateDisc h₁ h₂ α]

/-- Meridian-disc twisting preserves the preferred meridian basis vector `μ`. -/
theorem boundaryHomologyCongr_comp_twist_preferred_basis_zero (n : ℤ) :
    h.boundaryHomologyCongr (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist h n)
        (PaperLib.LowDimTopology.knotExterior_comp_twist Φ n)
        (((PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist
          h n).preferredFramedBoundaryTorus h₁ h₂).basis 0) =
      (h.preferredFramedBoundaryTorus h₁ h₂).basis 0 := by
  rw [preferredFramedBoundaryTorus_basis_zero, preferredFramedBoundaryTorus_basis_zero]
  exact h.boundaryHomologyCongr_comp_twist_basis_zero n

/-- Meridian-disc twisting preserves the preferred Seifert longitude `λ₀`. -/
theorem boundaryHomologyCongr_comp_twist_preferred_basis_one (n : ℤ) :
    h.boundaryHomologyCongr (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist h n)
        (PaperLib.LowDimTopology.knotExterior_comp_twist Φ n)
        (((PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist
          h n).preferredFramedBoundaryTorus h₁ h₂).basis 1) =
      (h.preferredFramedBoundaryTorus h₁ h₂).basis 1 := by
  rw [preferredFramedBoundaryTorus_basis_one, preferredFramedBoundaryTorus_basis_one, map_sub,
    map_zsmul, h.boundaryHomologyCongr_comp_twist_basis_one n,
    h.boundaryHomologyCongr_comp_twist_basis_zero n, h.framingNumber_comp_twist h₁ h₂ n, add_zsmul]
  abel

/-- Meridian-disc twisting leaves preferred `(μ, λ₀)`-coordinates invariant. -/
theorem preferredCoord_comp_twist (n : ℤ) (x : h.framedBoundaryTorus.H) :
    ((PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist
          h n).preferredFramedBoundaryTorus h₁ h₂).coord
        ((h.boundaryHomologyCongr
          (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist h n)
          (PaperLib.LowDimTopology.knotExterior_comp_twist Φ n)).symm x) =
      (h.preferredFramedBoundaryTorus h₁ h₂).coord x := by
  rw [FramedBoundaryTorus.coord_shiftLongitude, FramedBoundaryTorus.coord_shiftLongitude,
    h.coord_comp_twist n x, h.framingNumber_comp_twist h₁ h₂ n]
  exact Prod.ext (by dsimp only; ring) rfl

/-- Meridian-disc conjugation negates the preferred meridian basis vector `μ`. -/
theorem boundaryHomologyCongr_comp_conjDisc_preferred_basis_zero :
    h.boundaryHomologyCongr h.comp_conjDisc (PaperLib.LowDimTopology.knotExterior_comp_conjDisc Φ)
        ((h.comp_conjDisc.preferredFramedBoundaryTorus h₁ h₂).basis 0) =
      -(h.preferredFramedBoundaryTorus h₁ h₂).basis 0 := by
  rw [preferredFramedBoundaryTorus_basis_zero, preferredFramedBoundaryTorus_basis_zero]
  exact h.boundaryHomologyCongr_comp_conjDisc_basis_zero

/-- Meridian-disc conjugation preserves the preferred Seifert longitude `λ₀`. -/
theorem boundaryHomologyCongr_comp_conjDisc_preferred_basis_one :
    h.boundaryHomologyCongr h.comp_conjDisc (PaperLib.LowDimTopology.knotExterior_comp_conjDisc Φ)
        ((h.comp_conjDisc.preferredFramedBoundaryTorus h₁ h₂).basis 1) =
      (h.preferredFramedBoundaryTorus h₁ h₂).basis 1 := by
  rw [preferredFramedBoundaryTorus_basis_one, preferredFramedBoundaryTorus_basis_one, map_sub,
    map_zsmul, h.boundaryHomologyCongr_comp_conjDisc_basis_one,
    h.boundaryHomologyCongr_comp_conjDisc_basis_zero, h.framingNumber_comp_conjDisc h₁ h₂,
    neg_zsmul, zsmul_neg, neg_neg]

/-- Meridian-disc conjugation negates the first preferred coordinate: `(p, q) ↦ (-p, q)`. -/
theorem preferredCoord_comp_conjDisc (x : h.framedBoundaryTorus.H) :
    (h.comp_conjDisc.preferredFramedBoundaryTorus h₁ h₂).coord
        ((h.boundaryHomologyCongr h.comp_conjDisc
          (PaperLib.LowDimTopology.knotExterior_comp_conjDisc Φ)).symm x) =
      (-((h.preferredFramedBoundaryTorus h₁ h₂).coord x).1,
        ((h.preferredFramedBoundaryTorus h₁ h₂).coord x).2) := by
  rw [FramedBoundaryTorus.coord_shiftLongitude, FramedBoundaryTorus.coord_shiftLongitude,
    h.coord_comp_conjDisc x, h.framingNumber_comp_conjDisc h₁ h₂]
  exact Prod.ext (by dsimp only; ring) rfl

/-- Longitudinal inversion preserves the preferred meridian basis vector `μ`. -/
theorem boundaryHomologyCongr_comp_invCircle_preferred_basis_zero :
    h.boundaryHomologyCongr
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h)
        (PaperLib.LowDimTopology.knotExterior_comp_invCircle Φ)
        (((PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle
          h).preferredFramedBoundaryTorus h₁ h₂).basis 0) =
      (h.preferredFramedBoundaryTorus h₁ h₂).basis 0 := by
  rw [preferredFramedBoundaryTorus_basis_zero, preferredFramedBoundaryTorus_basis_zero]
  exact h.boundaryHomologyCongr_comp_invCircle_basis_zero

/-- Longitudinal inversion negates the preferred Seifert longitude `λ₀`. -/
theorem boundaryHomologyCongr_comp_invCircle_preferred_basis_one :
    h.boundaryHomologyCongr
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h)
        (PaperLib.LowDimTopology.knotExterior_comp_invCircle Φ)
        (((PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle
          h).preferredFramedBoundaryTorus h₁ h₂).basis 1) =
      -(h.preferredFramedBoundaryTorus h₁ h₂).basis 1 := by
  rw [preferredFramedBoundaryTorus_basis_one, preferredFramedBoundaryTorus_basis_one, map_sub,
    map_zsmul, h.boundaryHomologyCongr_comp_invCircle_basis_one,
    h.boundaryHomologyCongr_comp_invCircle_basis_zero, framingNumber_comp_invCircle h h₁ h₂,
    neg_zsmul]
  abel

/-- Longitudinal inversion negates the second preferred coordinate: `(p, q) ↦ (p, -q)`. -/
theorem preferredCoord_comp_invCircle (x : h.framedBoundaryTorus.H) :
    ((PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle
          h).preferredFramedBoundaryTorus h₁ h₂).coord
        ((h.boundaryHomologyCongr
          (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h)
          (PaperLib.LowDimTopology.knotExterior_comp_invCircle Φ)).symm x) =
      (((h.preferredFramedBoundaryTorus h₁ h₂).coord x).1,
        -((h.preferredFramedBoundaryTorus h₁ h₂).coord x).2) := by
  rw [FramedBoundaryTorus.coord_shiftLongitude, FramedBoundaryTorus.coord_shiftLongitude,
    h.coord_comp_invCircle x, framingNumber_comp_invCircle h h₁ h₂]
  exact Prod.ext (by dsimp only; ring) rfl

/-- Combining disc conjugation and longitudinal inversion negates the preferred meridian `μ`. -/
theorem boundaryHomologyCongr_comp_conjDisc_comp_invCircle_preferred_basis_zero :
    h.boundaryHomologyCongr
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h.comp_conjDisc)
        (knotExterior_comp_conjDisc_comp_invCircle Φ)
        (((PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle
          h.comp_conjDisc).preferredFramedBoundaryTorus h₁ h₂).basis 0) =
      -(h.preferredFramedBoundaryTorus h₁ h₂).basis 0 := by
  rw [preferredFramedBoundaryTorus_basis_zero, preferredFramedBoundaryTorus_basis_zero]
  exact h.boundaryHomologyCongr_comp_conjDisc_comp_invCircle_basis_zero

/-- Combining disc conjugation and longitudinal inversion negates the preferred longitude `λ₀`. -/
theorem boundaryHomologyCongr_comp_conjDisc_comp_invCircle_preferred_basis_one :
    h.boundaryHomologyCongr
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h.comp_conjDisc)
        (knotExterior_comp_conjDisc_comp_invCircle Φ)
        (((PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle
          h.comp_conjDisc).preferredFramedBoundaryTorus h₁ h₂).basis 1) =
      -(h.preferredFramedBoundaryTorus h₁ h₂).basis 1 := by
  rw [preferredFramedBoundaryTorus_basis_one, preferredFramedBoundaryTorus_basis_one, map_sub,
    map_zsmul, h.boundaryHomologyCongr_comp_conjDisc_comp_invCircle_basis_one,
    h.boundaryHomologyCongr_comp_conjDisc_comp_invCircle_basis_zero,
    framingNumber_comp_conjDisc_comp_invCircle h h₁ h₂, zsmul_neg]
  abel

/-- Combining disc conjugation and longitudinal inversion negates both preferred coordinates. -/
theorem preferredCoord_comp_conjDisc_comp_invCircle (x : h.framedBoundaryTorus.H) :
    ((PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle
          h.comp_conjDisc).preferredFramedBoundaryTorus h₁ h₂).coord
        ((h.boundaryHomologyCongr
          (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h.comp_conjDisc)
          (knotExterior_comp_conjDisc_comp_invCircle Φ)).symm x) =
      (-((h.preferredFramedBoundaryTorus h₁ h₂).coord x).1,
        -((h.preferredFramedBoundaryTorus h₁ h₂).coord x).2) := by
  rw [FramedBoundaryTorus.coord_shiftLongitude, FramedBoundaryTorus.coord_shiftLongitude,
    h.coord_comp_conjDisc_comp_invCircle x, framingNumber_comp_conjDisc_comp_invCircle h h₁ h₂]
  exact Prod.ext (by dsimp only; ring) rfl

private theorem value_preferredFramedBoundaryTorus_eq (s : Slope h.framedBoundaryTorus.H) :
    (h.preferredFramedBoundaryTorus h₁ h₂).value s =
      (h.framedBoundaryTorus.value s).map (· + (h.framingNumber h₁ h₂ : ℚ)) := by
  simpa [sub_eq_add_neg] using
    h.framedBoundaryTorus.value_shiftLongitude (-h.framingNumber h₁ h₂) s

/-- Preferred slope values are invariant under meridian-disc twists `comp_twist n`. -/
@[simp, grind =] theorem preferredValue_comp_twist (n : ℤ) (s : Slope h.framedBoundaryTorus.H) :
    ((PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist
          h n).preferredFramedBoundaryTorus h₁ h₂).value
        ((h.boundarySlopeCongr
          (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist h n)
          (PaperLib.LowDimTopology.knotExterior_comp_twist Φ n)).symm s) =
      (h.preferredFramedBoundaryTorus h₁ h₂).value s := by
  rw [(PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist
        h n).value_preferredFramedBoundaryTorus_eq h₁ h₂,
    h.value_preferredFramedBoundaryTorus_eq h₁ h₂, h.value_comp_twist n s,
    h.framingNumber_comp_twist h₁ h₂ n]
  rcases h.framedBoundaryTorus.value s with _ | r; · rfl
  exact congrArg some (by push_cast; ring)

/-- Preferred slope values are invariant under meridian-disc rotations `comp_rotateDisc α`. -/
@[simp, grind =] theorem preferredValue_comp_rotateDisc (α : Circle)
    (s : Slope h.framedBoundaryTorus.H) :
    ((PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_rotateDisc
          h α).preferredFramedBoundaryTorus h₁ h₂).value
        ((h.boundarySlopeCongr
          (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_rotateDisc h α)
          (PaperLib.LowDimTopology.knotExterior_comp_rotateDisc Φ α)).symm s) =
      (h.preferredFramedBoundaryTorus h₁ h₂).value s := by
  rw [(PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_rotateDisc
        h α).value_preferredFramedBoundaryTorus_eq h₁ h₂,
    h.value_preferredFramedBoundaryTorus_eq h₁ h₂, h.value_comp_rotateDisc α s,
    h.framingNumber_comp_rotateDisc h₁ h₂ α]

/-- Disc conjugation `comp_conjDisc` negates preferred finite slope values and fixes `∞`. -/
@[simp, grind =] theorem preferredValue_comp_conjDisc (s : Slope h.framedBoundaryTorus.H) :
    (h.comp_conjDisc.preferredFramedBoundaryTorus h₁ h₂).value
        ((h.boundarySlopeCongr h.comp_conjDisc
          (PaperLib.LowDimTopology.knotExterior_comp_conjDisc Φ)).symm s) =
      ((h.preferredFramedBoundaryTorus h₁ h₂).value s).map (- ·) := by
  rw [h.comp_conjDisc.value_preferredFramedBoundaryTorus_eq h₁ h₂,
    h.value_preferredFramedBoundaryTorus_eq h₁ h₂, h.value_comp_conjDisc s,
    h.framingNumber_comp_conjDisc h₁ h₂]
  rcases h.framedBoundaryTorus.value s with _ | r; · rfl
  exact congrArg some (by push_cast; ring)

/-- Longitudinal inversion `comp_invCircle` negates preferred finite slope values and fixes `∞`. -/
@[simp] theorem preferredValue_comp_invCircle (s : Slope h.framedBoundaryTorus.H) :
    ((PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle
          h).preferredFramedBoundaryTorus h₁ h₂).value
        ((h.boundarySlopeCongr
          (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h)
          (PaperLib.LowDimTopology.knotExterior_comp_invCircle Φ)).symm s) =
      ((h.preferredFramedBoundaryTorus h₁ h₂).value s).map (- ·) := by
  rw [(PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle
        h).value_preferredFramedBoundaryTorus_eq h₁ h₂,
    h.value_preferredFramedBoundaryTorus_eq h₁ h₂, h.value_comp_invCircle s,
    framingNumber_comp_invCircle h h₁ h₂]
  rcases h.framedBoundaryTorus.value s with _ | r; · rfl
  exact congrArg some (by push_cast; ring)

/-- Combining disc conjugation and longitudinal inversion leaves preferred slope values fixed. -/
@[simp] theorem preferredValue_comp_conjDisc_comp_invCircle (s : Slope h.framedBoundaryTorus.H) :
    ((PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle
          h.comp_conjDisc).preferredFramedBoundaryTorus h₁ h₂).value
        ((h.boundarySlopeCongr
          (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h.comp_conjDisc)
          (knotExterior_comp_conjDisc_comp_invCircle Φ)).symm s) =
      (h.preferredFramedBoundaryTorus h₁ h₂).value s := by
  rw [(PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle
        h.comp_conjDisc).value_preferredFramedBoundaryTorus_eq h₁ h₂,
    h.value_preferredFramedBoundaryTorus_eq h₁ h₂, h.value_comp_conjDisc_comp_invCircle s,
    framingNumber_comp_conjDisc_comp_invCircle h h₁ h₂]

/-- Disc conjugation followed by longitudinal inversion preserves the preferred longitude slope. -/
theorem boundarySlopeCongr_comp_conjDisc_comp_invCircle_preferred_longitude :
    h.boundarySlopeCongr
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h.comp_conjDisc)
        (knotExterior_comp_conjDisc_comp_invCircle Φ)
        ((PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle
          h.comp_conjDisc).preferredFramedBoundaryTorus h₁ h₂).longitude =
      (h.preferredFramedBoundaryTorus h₁ h₂).longitude := by
  rw [← Equiv.eq_symm_apply]
  apply ((PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle
    h.comp_conjDisc).preferredFramedBoundaryTorus h₁ h₂).slopeEquiv.injective
  rw [FramedBoundaryTorus.slopeEquiv_apply, FramedBoundaryTorus.slopeEquiv_apply,
    preferredValue_comp_conjDisc_comp_invCircle h h₁ h₂, FramedBoundaryTorus.value_longitude,
    FramedBoundaryTorus.value_longitude]

/-- **Canonical Seifert-framed solid-torus parametrization** `Φ ∘ SolidTorus.twist (-n)`. -/
def preferredSolidTorusMap : SolidTorus → X := Φ ∘ SolidTorus.twist (-h.framingNumber h₁ h₂)

/-- Definitional unfolding of `TauCeti.IsSolidTorusNeighborhood.preferredSolidTorusMap`. -/
theorem preferredSolidTorusMap_def :
    h.preferredSolidTorusMap h₁ h₂ = Φ ∘ SolidTorus.twist (-h.framingNumber h₁ h₂) := (rfl)

/-- Evaluating `preferredSolidTorusMap` at `p : SolidTorus` applies `Φ` to the `-n`-twisted
point `SolidTorus.twist (-h.framingNumber h₁ h₂) p`. -/
@[simp, grind =] theorem preferredSolidTorusMap_apply (p : SolidTorus) :
    h.preferredSolidTorusMap h₁ h₂ p = Φ (SolidTorus.twist (-h.framingNumber h₁ h₂) p) := (rfl)

/-- `preferredSolidTorusMap` is a solid-torus neighbourhood of the same knot `f`. -/
theorem isSolidTorusNeighborhood_preferredSolidTorusMap :
    IsSolidTorusNeighborhood f (h.preferredSolidTorusMap h₁ h₂) :=
  PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist h (-h.framingNumber h₁ h₂)

/-- `preferredSolidTorusMap` has the exact same `knotExterior` as `Φ`. -/
@[simp, grind =] theorem knotExterior_preferredSolidTorusMap :
    knotExterior (Φ := h.preferredSolidTorusMap h₁ h₂) = knotExterior (Φ := Φ) :=
  PaperLib.LowDimTopology.knotExterior_comp_twist Φ (-h.framingNumber h₁ h₂)

/-- The Seifert framing number of `preferredSolidTorusMap` is `0`. -/
@[simp, grind =] theorem framingNumber_preferredSolidTorusMap :
    (h.isSolidTorusNeighborhood_preferredSolidTorusMap h₁ h₂).framingNumber h₁ h₂ = 0 := by
  change (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist
    h (-h.framingNumber h₁ h₂)).framingNumber h₁ h₂ = 0
  rw [h.framingNumber_comp_twist h₁ h₂, add_neg_cancel]

/-- The preferred boundary framing of `preferredSolidTorusMap` equals its own geometric framing. -/
@[simp, grind =] theorem preferredFramedBoundaryTorus_preferredSolidTorusMap :
    (h.isSolidTorusNeighborhood_preferredSolidTorusMap h₁ h₂).preferredFramedBoundaryTorus h₁ h₂ =
      (h.isSolidTorusNeighborhood_preferredSolidTorusMap h₁ h₂).framedBoundaryTorus := by
  let hP := h.isSolidTorusNeighborhood_preferredSolidTorusMap h₁ h₂
  change hP.framedBoundaryTorus.shiftLongitude (-hP.framingNumber h₁ h₂) = hP.framedBoundaryTorus
  rw [h.framingNumber_preferredSolidTorusMap h₁ h₂, neg_zero,
    FramedBoundaryTorus.shiftLongitude_zero]

/-- The geometric longitude `basis 1` of `preferredSolidTorusMap` vanishes in `H₁(X \ range f)`. -/
@[simp, grind =] theorem boundaryHomologyMap_preferredSolidTorusMap_basis_one :
    (h.isSolidTorusNeighborhood_preferredSolidTorusMap h₁ h₂).boundaryHomologyMap
      ((h.isSolidTorusNeighborhood_preferredSolidTorusMap h₁ h₂).framedBoundaryTorus.basis 1) = 0 :=
  ((h.isSolidTorusNeighborhood_preferredSolidTorusMap h₁ h₂).framingNumber_eq_zero_iff h₁ h₂).mp
    (h.framingNumber_preferredSolidTorusMap h₁ h₂)

/-- Geometric boundary coordinates of `preferredSolidTorusMap` coincide with the preferred
coordinates of `h`. -/
@[simp, grind =] theorem coord_preferredSolidTorusMap (x : h.framedBoundaryTorus.H) :
    (h.isSolidTorusNeighborhood_preferredSolidTorusMap h₁ h₂).framedBoundaryTorus.coord
        ((h.boundaryHomologyCongr (h.isSolidTorusNeighborhood_preferredSolidTorusMap h₁ h₂)
          (h.knotExterior_preferredSolidTorusMap h₁ h₂)).symm x) =
      (h.preferredFramedBoundaryTorus h₁ h₂).coord x :=
  h.coord_comp_twist_eq_coord_shiftLongitude (-h.framingNumber h₁ h₂) x

/-- Geometric slope values of `preferredSolidTorusMap` match `preferredFramedBoundaryTorus`. -/
@[simp, grind =] theorem value_preferredSolidTorusMap (s : Slope h.framedBoundaryTorus.H) :
    (h.isSolidTorusNeighborhood_preferredSolidTorusMap h₁ h₂).framedBoundaryTorus.value
        ((h.boundarySlopeCongr (h.isSolidTorusNeighborhood_preferredSolidTorusMap h₁ h₂)
          (h.knotExterior_preferredSolidTorusMap h₁ h₂)).symm s) =
      (h.preferredFramedBoundaryTorus h₁ h₂).value s :=
  h.value_comp_twist_eq_value_shiftLongitude (-h.framingNumber h₁ h₂) s

end SeifertFraming

end IsSolidTorusNeighborhood

/-- **Concrete witness on `S³`**: twisting `unknotSolidTorus` by `n` realizes framing `n : ℤ`. -/
@[simp, grind =] theorem framingNumber_unknotSolidTorus_comp_twist
    (h₁ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))))
    (h₂ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))) (n : ℤ) :
    (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist
      isSolidTorusNeighborhood_unknotSolidTorus n).framingNumber h₁ h₂ = n := by
  rw [isSolidTorusNeighborhood_unknotSolidTorus.framingNumber_comp_twist h₁ h₂ n,
    framingNumber_unknotSolidTorus h₁ h₂, zero_add]

/-! ### 2. Functorial transport of `DehnFilling` across re-framings -/

namespace DehnFilling

section CongrNeighborhood

variable {X : Type} [TopologicalSpace X] [T2Space X] {f f' : Circle → X} {Φ Φ' : SolidTorus → X}
  {h : IsSolidTorusNeighborhood f Φ} {s : Slope h.framedBoundaryTorus.H}
  {Y : Type*} [TopologicalSpace Y] (F : DehnFilling h s Y) (h' : IsSolidTorusNeighborhood f' Φ')
  (hext : knotExterior (Φ := Φ') = knotExterior (Φ := Φ)) (ψ : 𝕋² ≃ₜ 𝕋²)
  (hψ : ∀ q, Φ' (SolidTorus.boundaryInclusion (ψ q)) = Φ (SolidTorus.boundaryInclusion q))

/-- **Functorial transport of a Dehn filling across solid-torus neighbourhoods with equal
exterior.** Given `F : DehnFilling h s Y` and `∀ q, Φ' (boundaryInclusion (ψ q)) =
Φ (boundaryInclusion q)`, `Y` is a `DehnFilling` of `h'` along `(h.boundarySlopeCongr h' hext).symm
s` with gluing `F.gluing.trans ψ`. -/
def congrNeighborhood : DehnFilling h' ((h.boundarySlopeCongr h' hext).symm s) Y where
  exteriorEmbedding := F.exteriorEmbedding ∘ Homeomorph.setCongr hext
  isClosedEmbedding_exteriorEmbedding :=
    F.isClosedEmbedding_exteriorEmbedding.comp (Homeomorph.setCongr hext).isClosedEmbedding
  solidTorusEmbedding := F.solidTorusEmbedding
  isClosedEmbedding_solidTorusEmbedding := F.isClosedEmbedding_solidTorusEmbedding
  gluing := F.gluing.trans ψ
  exteriorEmbedding_exteriorBoundaryInclusion q := by
    have hpt : Homeomorph.setCongr hext (h'.exteriorBoundaryInclusion (ψ (F.gluing q))) =
        h.exteriorBoundaryInclusion (F.gluing q) := Subtype.ext <|
      (h'.coe_exteriorBoundaryInclusion_apply _).trans
        ((hψ _).trans (h.coe_exteriorBoundaryInclusion_apply _).symm)
    change F.exteriorEmbedding (Homeomorph.setCongr hext
      (h'.exteriorBoundaryInclusion (ψ (F.gluing q)))) =
      F.solidTorusEmbedding (SolidTorus.boundaryInclusion q)
    rw [hpt, F.exteriorEmbedding_exteriorBoundaryInclusion]
  range_union_range := (Homeomorph.setCongr hext).surjective.range_comp _ ▸ F.range_union_range
  range_inter_range_subset :=
    (Homeomorph.setCongr hext).surjective.range_comp _ ▸ F.range_inter_range_subset
  fillingSlope_gluing := by
    apply (h.boundarySlopeCongr h' hext).injective; rw [Equiv.apply_symm_apply]
    have hψ' : ∀ q, Φ' (SolidTorus.boundaryInclusion q) =
        Φ (SolidTorus.boundaryInclusion (ψ.symm q)) := fun q ↦ by simpa using hψ (ψ.symm q)
    have hgl : (F.gluing.trans ψ).trans ψ.symm = F.gluing := by ext1 _; simp
    rw [h.boundarySlopeCongr_fillingSlope_of_apply h' hext hψ' (F.gluing.trans ψ),
      hgl, F.fillingSlope_gluing]

/-- Componentwise definitional characterization of `TauCeti.DehnFilling.congrNeighborhood`. -/
theorem congrNeighborhood_def :
    (F.congrNeighborhood h' hext ψ hψ).exteriorEmbedding =
        F.exteriorEmbedding ∘ Homeomorph.setCongr hext ∧
      (F.congrNeighborhood h' hext ψ hψ).solidTorusEmbedding = F.solidTorusEmbedding ∧
      (F.congrNeighborhood h' hext ψ hψ).gluing = F.gluing.trans ψ :=
  ⟨rfl, rfl, rfl⟩

/-- Pointwise evaluation of `(F.congrNeighborhood h' hext ψ hψ).exteriorEmbedding`. -/
@[simp, grind =] theorem congrNeighborhood_exteriorEmbedding_apply (x : knotExterior (Φ := Φ')) :
    (F.congrNeighborhood h' hext ψ hψ).exteriorEmbedding x =
      F.exteriorEmbedding (Homeomorph.setCongr hext x) := (rfl)

/-- Transporting `F` via `congrNeighborhood` preserves `solidTorusEmbedding`. -/
@[simp, grind =] theorem congrNeighborhood_solidTorusEmbedding :
    (F.congrNeighborhood h' hext ψ hψ).solidTorusEmbedding = F.solidTorusEmbedding := (rfl)

/-- Transporting `F` via `congrNeighborhood` post-composes `F.gluing` with `ψ`. -/
@[simp, grind =] theorem congrNeighborhood_gluing :
    (F.congrNeighborhood h' hext ψ hψ).gluing = F.gluing.trans ψ := (rfl)

end CongrNeighborhood

section OrientationCompatibility

variable {X Y E : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] [ChartedSpace E Y] {d : ℕ} {f f' : Circle → X} {Φ Φ' : SolidTorus → X}
  {h : IsSolidTorusNeighborhood f Φ} {s : Slope h.framedBoundaryTorus.H}

/-- Re-framing with equal knot exterior preserves `DehnFilling.IsOrientationCompatible`. -/
@[simp, grind =] theorem isOrientationCompatible_congrNeighborhood_iff
    (F : DehnFilling h s Y) (h' : IsSolidTorusNeighborhood f' Φ')
    (hext : knotExterior (Φ := Φ') = knotExterior (Φ := Φ)) (ψ : 𝕋² ≃ₜ 𝕋²)
    (hψ : ∀ q, Φ' (SolidTorus.boundaryInclusion (ψ q)) = Φ (SolidTorus.boundaryInclusion q))
    (o : HomologicalOrientation X E d) (oY : HomologicalOrientation Y E d) :
    (F.congrNeighborhood h' hext ψ hψ).IsOrientationCompatible o oY ↔
      F.IsOrientationCompatible o oY := by
  have hopen : (h'.openExterior : Set X) = (h.openExterior : Set X) := by
    rw [h'.coe_openExterior, h.coe_openExterior, h.range_eq_of_knotExterior_eq h' hext]
  let e : h'.openExterior ≃ₜ h.openExterior := Homeomorph.setCongr hopen
  have hL : oY.comap (F.congrNeighborhood h' hext ψ hψ).isOpenEmbedding_openExteriorEmbedding =
      (oY.comap F.isOpenEmbedding_openExteriorEmbedding).comap e.isOpenEmbedding := by
    rw [HomologicalOrientation.comap_comap]
    refine oY.comap_congr _ _ (funext fun x ↦ ?_)
    rw [openExteriorEmbedding_apply, congrNeighborhood_exteriorEmbedding_apply,
      Function.comp_apply, openExteriorEmbedding_apply]; rfl
  have hR : o.comap h'.openExterior.isOpenEmbedding' =
      (o.comap h.openExterior.isOpenEmbedding').comap e.isOpenEmbedding := by
    rw [HomologicalOrientation.comap_comap]; exact o.comap_congr _ _ rfl
  rw [isOrientationCompatible_iff, isOrientationCompatible_iff, hL, hR]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0]⟩
  have h1 := congrArg (fun ω ↦ ω.comap e.symm.isOpenEmbedding) h0
  rwa [HomologicalOrientation.comap_symm_comap, HomologicalOrientation.comap_symm_comap] at h1

end OrientationCompatibility

section Specializations

variable {X : Type} [TopologicalSpace X] [T2Space X] {f : Circle → X} {Φ : SolidTorus → X}
  {h : IsSolidTorusNeighborhood f Φ} {s : Slope h.framedBoundaryTorus.H}
  {Y : Type*} [TopologicalSpace Y] (F : DehnFilling h s Y)

/-- Transport a `DehnFilling` from `h` to the twisted neighbourhood `comp_twist h n`. -/
def ofTwist (n : ℤ) :
    DehnFilling (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist h n)
      ((h.boundarySlopeCongr (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist h n)
        (PaperLib.LowDimTopology.knotExterior_comp_twist Φ n)).symm s) Y :=
  F.congrNeighborhood (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist h n)
    (PaperLib.LowDimTopology.knotExterior_comp_twist Φ n)
    (Matrix.GeneralLinearGroup.transvection 0 1 (by decide) (-n)).torusHomeomorph fun q ↦ by
      simp only [Function.comp_apply, SolidTorus.twist_boundaryInclusion,
        Matrix.GeneralLinearGroup.torusHomeomorph_apply, Matrix.GeneralLinearGroup.transvection,
        Matrix.transvection]
      congr 1; ext <;> simp [mul_assoc]

/-- Definitional unfolding of `TauCeti.DehnFilling.ofTwist`. -/
theorem ofTwist_def (n : ℤ)
    (hψ : ∀ q, (Φ ∘ SolidTorus.twist n) (SolidTorus.boundaryInclusion
      ((Matrix.GeneralLinearGroup.transvection 0 1 (by decide) (-n)).torusHomeomorph q)) =
      Φ (SolidTorus.boundaryInclusion q)) :
    F.ofTwist n = F.congrNeighborhood
      (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist h n)
      (PaperLib.LowDimTopology.knotExterior_comp_twist Φ n)
      (Matrix.GeneralLinearGroup.transvection 0 1 (by decide) (-n)).torusHomeomorph hψ := (rfl)

/-- Pointwise evaluation of `(F.ofTwist n).exteriorEmbedding`. -/
@[simp, grind =] theorem ofTwist_exteriorEmbedding_apply (n : ℤ)
    (x : knotExterior (Φ := Φ ∘ SolidTorus.twist n)) :
    (F.ofTwist n).exteriorEmbedding x =
      F.exteriorEmbedding
        (Homeomorph.setCongr (PaperLib.LowDimTopology.knotExterior_comp_twist Φ n) x) := (rfl)

/-- `F.ofTwist n` preserves `solidTorusEmbedding`. -/
@[simp, grind =] theorem ofTwist_solidTorusEmbedding (n : ℤ) :
    (F.ofTwist n).solidTorusEmbedding = F.solidTorusEmbedding := (rfl)

/-- `F.ofTwist n` post-composes `F.gluing` with the `-n`-transvection torus homeomorphism. -/
@[simp, grind =] theorem ofTwist_gluing (n : ℤ) :
    (F.ofTwist n).gluing =
      F.gluing.trans
        (Matrix.GeneralLinearGroup.transvection 0 1 (by decide) (-n)).torusHomeomorph :=
  (rfl)

/-- Transport a `DehnFilling` from `h` to the disc-rotated neighbourhood `comp_rotateDisc h α`. -/
def ofRotateDisc (α : Circle) :
    DehnFilling (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_rotateDisc h α)
      ((h.boundarySlopeCongr
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_rotateDisc h α)
        (PaperLib.LowDimTopology.knotExterior_comp_rotateDisc Φ α)).symm s) Y :=
  F.congrNeighborhood (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_rotateDisc h α)
    (PaperLib.LowDimTopology.knotExterior_comp_rotateDisc Φ α)
    ((Homeomorph.mulLeft α⁻¹).prodCongr (Homeomorph.refl Circle)) fun _ ↦ by simp

/-- Definitional unfolding of `TauCeti.DehnFilling.ofRotateDisc`. -/
theorem ofRotateDisc_def (α : Circle)
    (hψ : ∀ q, (Φ ∘ PaperLib.LowDimTopology.SolidTorus.rotateDisc α) (SolidTorus.boundaryInclusion
      (((Homeomorph.mulLeft α⁻¹).prodCongr (Homeomorph.refl Circle)) q)) =
      Φ (SolidTorus.boundaryInclusion q)) :
    F.ofRotateDisc α = F.congrNeighborhood
      (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_rotateDisc h α)
      (PaperLib.LowDimTopology.knotExterior_comp_rotateDisc Φ α)
      ((Homeomorph.mulLeft α⁻¹).prodCongr (Homeomorph.refl Circle)) hψ := (rfl)

/-- Pointwise evaluation of `(F.ofRotateDisc α).exteriorEmbedding`. -/
@[simp, grind =] theorem ofRotateDisc_exteriorEmbedding_apply (α : Circle)
    (x : knotExterior (Φ := Φ ∘ PaperLib.LowDimTopology.SolidTorus.rotateDisc α)) :
    (F.ofRotateDisc α).exteriorEmbedding x =
      F.exteriorEmbedding
        (Homeomorph.setCongr (PaperLib.LowDimTopology.knotExterior_comp_rotateDisc Φ α) x) :=
  (rfl)

/-- `F.ofRotateDisc α` preserves `solidTorusEmbedding`. -/
@[simp, grind =] theorem ofRotateDisc_solidTorusEmbedding (α : Circle) :
    (F.ofRotateDisc α).solidTorusEmbedding = F.solidTorusEmbedding := (rfl)

/-- `F.ofRotateDisc α` post-composes `F.gluing` with meridian rotation by `α⁻¹`. -/
@[simp, grind =] theorem ofRotateDisc_gluing (α : Circle) :
    (F.ofRotateDisc α).gluing =
      F.gluing.trans ((Homeomorph.mulLeft α⁻¹).prodCongr (Homeomorph.refl Circle)) := (rfl)

/-- Transport a `DehnFilling` from `h` to the disc-conjugated neighbourhood `h.comp_conjDisc`. -/
def ofConjDisc : DehnFilling h.comp_conjDisc
    ((h.boundarySlopeCongr h.comp_conjDisc
      (PaperLib.LowDimTopology.knotExterior_comp_conjDisc Φ)).symm s) Y :=
  F.congrNeighborhood h.comp_conjDisc (PaperLib.LowDimTopology.knotExterior_comp_conjDisc Φ)
    ((Homeomorph.inv Circle).prodCongr (Homeomorph.refl Circle)) fun _ ↦
      congrArg Φ (Prod.ext (Subtype.ext (by simp [← Circle.coe_inv_eq_conj])) (by simp))

/-- Definitional unfolding of `TauCeti.DehnFilling.ofConjDisc`. -/
theorem ofConjDisc_def
    (hψ : ∀ q, (Φ ∘ SolidTorus.conjDisc) (SolidTorus.boundaryInclusion
      (((Homeomorph.inv Circle).prodCongr (Homeomorph.refl Circle)) q)) =
      Φ (SolidTorus.boundaryInclusion q)) :
    F.ofConjDisc = F.congrNeighborhood h.comp_conjDisc
      (PaperLib.LowDimTopology.knotExterior_comp_conjDisc Φ)
      ((Homeomorph.inv Circle).prodCongr (Homeomorph.refl Circle)) hψ := (rfl)

/-- Pointwise evaluation of `F.ofConjDisc.exteriorEmbedding`. -/
@[simp, grind =] theorem ofConjDisc_exteriorEmbedding_apply
    (x : knotExterior (Φ := Φ ∘ SolidTorus.conjDisc)) :
    F.ofConjDisc.exteriorEmbedding x =
      F.exteriorEmbedding
        (Homeomorph.setCongr (PaperLib.LowDimTopology.knotExterior_comp_conjDisc Φ) x) := (rfl)

/-- `F.ofConjDisc` preserves `solidTorusEmbedding`. -/
@[simp, grind =] theorem ofConjDisc_solidTorusEmbedding :
    F.ofConjDisc.solidTorusEmbedding = F.solidTorusEmbedding := (rfl)

/-- `F.ofConjDisc` post-composes `F.gluing` with inversion in the first circle factor. -/
@[simp, grind =] theorem ofConjDisc_gluing :
    F.ofConjDisc.gluing =
      F.gluing.trans ((Homeomorph.inv Circle).prodCongr (Homeomorph.refl Circle)) := (rfl)

/-- Transport a `DehnFilling` from `h` to `comp_invCircle h`. -/
def ofInvCircle : DehnFilling (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h)
    ((h.boundarySlopeCongr (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h)
      (PaperLib.LowDimTopology.knotExterior_comp_invCircle Φ)).symm s) Y :=
  F.congrNeighborhood (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h)
    (PaperLib.LowDimTopology.knotExterior_comp_invCircle Φ)
    ((Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle)) fun _ ↦ by simp

/-- Definitional unfolding of `TauCeti.DehnFilling.ofInvCircle`. -/
theorem ofInvCircle_def
    (hψ : ∀ q, (Φ ∘ PaperLib.LowDimTopology.SolidTorus.invCircle) (SolidTorus.boundaryInclusion
      (((Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle)) q)) =
      Φ (SolidTorus.boundaryInclusion q)) :
    F.ofInvCircle = F.congrNeighborhood
      (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h)
      (PaperLib.LowDimTopology.knotExterior_comp_invCircle Φ)
      ((Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle)) hψ := (rfl)

/-- Pointwise evaluation of `F.ofInvCircle.exteriorEmbedding`. -/
@[simp, grind =] theorem ofInvCircle_exteriorEmbedding_apply
    (x : knotExterior (Φ := Φ ∘ PaperLib.LowDimTopology.SolidTorus.invCircle)) :
    F.ofInvCircle.exteriorEmbedding x =
      F.exteriorEmbedding
        (Homeomorph.setCongr (PaperLib.LowDimTopology.knotExterior_comp_invCircle Φ) x) := (rfl)

/-- `F.ofInvCircle` preserves `solidTorusEmbedding`. -/
@[simp, grind =] theorem ofInvCircle_solidTorusEmbedding :
    F.ofInvCircle.solidTorusEmbedding = F.solidTorusEmbedding := (rfl)

/-- `F.ofInvCircle` post-composes `F.gluing` with inversion in the second circle factor. -/
@[simp, grind =] theorem ofInvCircle_gluing :
    F.ofInvCircle.gluing =
      F.gluing.trans ((Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle)) := (rfl)

end Specializations

section SpecializationOrientation

variable {X Y E : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] [ChartedSpace E Y] {d : ℕ} {f : Circle → X} {Φ : SolidTorus → X}
  {h : IsSolidTorusNeighborhood f Φ} {s : Slope h.framedBoundaryTorus.H}

/-- Twisting the neighbourhood preserves `DehnFilling.IsOrientationCompatible`. -/
@[simp, grind =] theorem isOrientationCompatible_ofTwist_iff (F : DehnFilling h s Y) (n : ℤ)
    (o : HomologicalOrientation X E d) (oY : HomologicalOrientation Y E d) :
    (F.ofTwist n).IsOrientationCompatible o oY ↔ F.IsOrientationCompatible o oY :=
  F.isOrientationCompatible_congrNeighborhood_iff _ _ _ _ o oY

/-- Rotating meridian discs preserves `DehnFilling.IsOrientationCompatible`. -/
@[simp, grind =] theorem isOrientationCompatible_ofRotateDisc_iff (F : DehnFilling h s Y)
    (α : Circle) (o : HomologicalOrientation X E d) (oY : HomologicalOrientation Y E d) :
    (F.ofRotateDisc α).IsOrientationCompatible o oY ↔ F.IsOrientationCompatible o oY :=
  F.isOrientationCompatible_congrNeighborhood_iff _ _ _ _ o oY

/-- Conjugating meridian discs preserves `DehnFilling.IsOrientationCompatible`. -/
@[simp, grind =] theorem isOrientationCompatible_ofConjDisc_iff (F : DehnFilling h s Y)
    (o : HomologicalOrientation X E d) (oY : HomologicalOrientation Y E d) :
    F.ofConjDisc.IsOrientationCompatible o oY ↔ F.IsOrientationCompatible o oY :=
  F.isOrientationCompatible_congrNeighborhood_iff _ _ _ _ o oY

/-- Inverting the longitudinal circle preserves `DehnFilling.IsOrientationCompatible`. -/
@[simp, grind =] theorem isOrientationCompatible_ofInvCircle_iff (F : DehnFilling h s Y)
    (o : HomologicalOrientation X E d) (oY : HomologicalOrientation Y E d) :
    F.ofInvCircle.IsOrientationCompatible o oY ↔ F.IsOrientationCompatible o oY :=
  F.isOrientationCompatible_congrNeighborhood_iff _ _ _ _ o oY

end SpecializationOrientation

end DehnFilling

end TauCeti
