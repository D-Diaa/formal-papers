module

public import PaperLib.LowDimTopology.DehnSurgery.Homology
public import PaperLib.LowDimTopology.Heegaard.SpincGrading.Basic
public import TauCeti.LowDimTopology.DehnSurgery.LensSpace

import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.LowDimTopology.DehnSurgery.Filling
import TauCeti.LowDimTopology.DehnSurgery.Framing
import TauCeti.LowDimTopology.DehnSurgery.SeifertFraming
import TauCeti.LowDimTopology.DehnSurgery.Slope
import TauCeti.LowDimTopology.DehnSurgery.Unknot
import TauCeti.LowDimTopology.Heegaard.CircleTimesSphere
import TauCeti.LowDimTopology.Heegaard.CurveHomology
import TauCeti.LowDimTopology.Heegaard.Domain
import TauCeti.LowDimTopology.Heegaard.LensSpace.Diagram
import TauCeti.LowDimTopology.SolidTorusNeighborhood.Basic
import TauCeti.LowDimTopology.SolidTorusNeighborhood.Exterior
import TauCeti.LowDimTopology.SolidTorusNeighborhood.Unknot

/-!
# Heegaard Region Systems and Dehn Surgery Homology Bridge

This module connects the homology of solid-torus knot exteriors and Dehn fillings with the
combinatorial periodic-domain, curve-homology, and `Spin^c` structures of Heegaard region systems.
All results are proved under standard Lean axioms.

## Main declarations

* `LowDimTopology.LensHeegaardSplittingInterop.complementRetractEndo`,
  `LowDimTopology.LensHeegaardSplittingInterop.solidTorusComplement_retractIdempotent`:
  idempotence of the radial retraction onto a knot exterior, boundary fixation under the
  deformation retraction homotopy, and mutual-inverse degree-`1` homology maps.
* `LowDimTopology.LensHeegaardSplittingInterop.solidTorusExterior_boundaryMap_meridianLong`,
  `LowDimTopology.LensHeegaardSplittingInterop.unknotExterior_boundaryMap_meridianLong`:
  evaluation of `exteriorBoundaryHomologyMap` on meridians, longitudes, preferred longitudes, and
  `(p, q)` curves, its kernel and surjectivity, and specialization to the unknot exterior.
* `LowDimTopology.LensHeegaardSplittingInterop.regionPeriodicObstacle`,
  `LowDimTopology.LensHeegaardSplittingInterop.heegaardRegion_periodicDomain_kernel`,
  `LowDimTopology.LensHeegaardSplittingInterop.lensSpace_periodicDomain_characterization`:
  characterization of periodic domains as the kernel of basepoint evaluation paired with domain
  boundary modulo curve cycles, together with the lens-space kernel evaluations.
* `LowDimTopology.LensHeegaardSplittingInterop.dehnFillingFirstHomologyZModEquiv`,
  `LowDimTopology.LensHeegaardSplittingInterop.slopeCokerEquiv`,
  `LowDimTopology.LensHeegaardSplittingInterop.dehnFilling_pqSlope_cokerEquiv_zmodP`:
  canonical `ℤ`-linear isomorphisms identifying `H₁(Y; ℤ)`, the exterior boundary-slope cokernel,
  and `ZMod p` for `(p, q)` Dehn surgery.
* `LowDimTopology.LensHeegaardSplittingInterop.unknotLensSpaceFirstHomologyEquivZMod`,
  `LowDimTopology.LensHeegaardSplittingInterop.unknotLensSpaceFirstHomologyEquivCurveHomology`,
  `LowDimTopology.LensHeegaardSplittingInterop.lensSpaceSpincVAdd`,
  `LowDimTopology.LensHeegaardSplittingInterop.lensSpaceSpincOrbit`:
  interoperability between unknot lens-space Dehn fillings and lens-space Heegaard region systems,
  the free transitive `ZMod p`-action on combinatorial `Spin^c` classes, and concrete witnesses for
  `p = 3` (`q = 1`), `p = 1` (`S³`), and `p = 0` (`S¹ × S²`).

## Source correspondence

Read against the companion blueprint `RegionSurgeryBridge.tex`:
* `\label{hrds:sec-retract}`: strong deformation retraction idempotence and boundary fixation.
* `\label{hrds:sec-boundary-map}`: exterior boundary homology map on meridians, longitudes, and
  `(p, q)` torus curves.
* `\label{hrds:sec-periodic-kernel}`: periodic domains as the boundary-modulo-curves kernel.
* `\label{hrds:sec-coker-spinc}`: `(p, q)` Dehn-surgery cokernel, lens-space bridge, `Spin^c`
  torsion orbits, and concrete witnesses.
-/

public section

noncomputable section

open Metric Set Topology Function CategoryTheory CategoryTheory.Limits ContinuousMap
open TauCeti

namespace LowDimTopology.LensHeegaardSplittingInterop

/-! ### 1. Strong deformation retraction and idempotence -/

section RetractionIdempotence

variable {X : Type} [TopologicalSpace X] [T2Space X]
  {f : Circle → X} {Φ : SolidTorus → X}

/-- Retraction endomorphism of `(Set.range f)ᶜ` factoring through `knotExterior (Φ := Φ)`. -/
def complementRetractEndo (h : IsSolidTorusNeighborhood f Φ) :
    C(↥(Set.range f)ᶜ, ↥(Set.range f)ᶜ) :=
  (ContinuousMap.inclusion h.knotExterior_subset_compl_range).comp h.complementRetract

/-- Definitional unfolding of `complementRetractEndo`. -/
theorem complementRetractEndo_def (h : IsSolidTorusNeighborhood f Φ) :
    complementRetractEndo h =
      (ContinuousMap.inclusion h.knotExterior_subset_compl_range).comp h.complementRetract := by
  rfl

/-- Pointwise evaluation of `complementRetractEndo`. -/
@[simp]
theorem complementRetractEndo_apply (h : IsSolidTorusNeighborhood f Φ) (x : ↥(Set.range f)ᶜ) :
    complementRetractEndo h x =
      ContinuousMap.inclusion h.knotExterior_subset_compl_range (h.complementRetract x) := by
  rfl

/-- Ambient coordinate of `complementRetractEndo h x` in `X`. -/
theorem coe_complementRetractEndo_apply (h : IsSolidTorusNeighborhood f Φ) (x : ↥(Set.range f)ᶜ) :
    (complementRetractEndo h x : X) = (h.complementRetract x : X) := by
  rfl

/-- `complementRetractEndo` fixes every point of `knotExterior (Φ := Φ)`. -/
theorem complementRetractEndo_inclusion (h : IsSolidTorusNeighborhood f Φ)
    (x : knotExterior (Φ := Φ)) :
    complementRetractEndo h (ContinuousMap.inclusion h.knotExterior_subset_compl_range x) =
      ContinuousMap.inclusion h.knotExterior_subset_compl_range x := by
  rw [complementRetractEndo_apply, h.complementRetract_inclusion]

/-- `complementRetract` absorbs precomposition with `complementRetractEndo`. -/
@[simp]
theorem complementRetract_comp_complementRetractEndo (h : IsSolidTorusNeighborhood f Φ) :
    h.complementRetract.comp (complementRetractEndo h) = h.complementRetract := by
  ext x
  simp only [ContinuousMap.comp_apply, complementRetractEndo_apply, h.complementRetract_inclusion]

/-- `complementRetractEndo` is idempotent under composition of continuous maps. -/
@[simp]
theorem complementRetractEndo_comp_self (h : IsSolidTorusNeighborhood f Φ) :
    (complementRetractEndo h).comp (complementRetractEndo h) = complementRetractEndo h := by
  ext x
  simp only [ContinuousMap.comp_apply, complementRetractEndo_apply, h.complementRetract_inclusion]

/-- Pointwise idempotence of `complementRetractEndo`. -/
theorem complementRetractEndo_idem (h : IsSolidTorusNeighborhood f Φ) (x : ↥(Set.range f)ᶜ) :
    complementRetractEndo h (complementRetractEndo h x) = complementRetractEndo h x := by
  rw [complementRetractEndo_apply, complementRetractEndo_apply, h.complementRetract_inclusion]

/-- `complementRetract` fixes every point on the exterior boundary torus. -/
theorem complementRetract_exteriorBoundaryInclusion (h : IsSolidTorusNeighborhood f Φ)
    (q : Circle × Circle) :
    h.complementRetract
        (ContinuousMap.inclusion h.knotExterior_subset_compl_range
          (h.exteriorBoundaryInclusion q)) =
      h.exteriorBoundaryInclusion q :=
  h.complementRetract_inclusion (h.exteriorBoundaryInclusion q)

/-- The strong deformation retraction homotopy fixes every boundary-torus point for all `t`. -/
theorem complementRetractHomotopy_exteriorBoundaryInclusion (h : IsSolidTorusNeighborhood f Φ)
    (t : unitInterval) (q : Circle × Circle) :
    h.complementRetractHomotopy
        (t, ContinuousMap.inclusion h.knotExterior_subset_compl_range
          (h.exteriorBoundaryInclusion q)) =
      ContinuousMap.inclusion h.knotExterior_subset_compl_range
        (h.exteriorBoundaryInclusion q) := by
  have hmem : (ContinuousMap.inclusion h.knotExterior_subset_compl_range
      (h.exteriorBoundaryInclusion q) : X) ∈ knotExterior (Φ := Φ) :=
    (h.exteriorBoundaryInclusion q).2
  change (h.complementRetractHomotopy.curry t)
      (ContinuousMap.inclusion h.knotExterior_subset_compl_range
        (h.exteriorBoundaryInclusion q)) = _
  rw [h.complementRetractHomotopy.prop t _ hmem]
  simp only [ContinuousMap.comp_apply, h.complementRetract_inclusion]

/-- On `H₁(-; ℤ)`, `complementRetract` is a left inverse to the exterior-to-complement inclusion. -/
theorem singularHomologyMap_complementRetract_comp_inclusion (h : IsSolidTorusNeighborhood f Φ) :
    (singularHomologyMap ℤ 1 h.complementRetract).comp
        (singularHomologyMap ℤ 1 (ContinuousMap.inclusion h.knotExterior_subset_compl_range)) =
      LinearMap.id := by
  ext c
  have hcomp : h.complementRetract.comp
      (ContinuousMap.inclusion h.knotExterior_subset_compl_range) =
      ContinuousMap.id (knotExterior (Φ := Φ)) :=
    ContinuousMap.ext h.complementRetract_inclusion
  calc
    (singularHomologyMap ℤ 1 h.complementRetract)
        (singularHomologyMap ℤ 1 (ContinuousMap.inclusion h.knotExterior_subset_compl_range) c)
      = singularHomologyMap ℤ 1
          (h.complementRetract.comp
            (ContinuousMap.inclusion h.knotExterior_subset_compl_range)) c :=
        (singularHomologyMap_comp (k := ℤ) (n := 1) h.complementRetract
          (ContinuousMap.inclusion h.knotExterior_subset_compl_range) c).symm
    _ = singularHomologyMap ℤ 1 (ContinuousMap.id (knotExterior (Φ := Φ))) c := by
        rw [hcomp]
    _ = c := singularHomologyMap_id (k := ℤ) (n := 1) c

/-- On `H₁(-; ℤ)`, `complementRetract` is a right inverse to the exterior-to-complement
inclusion. -/
theorem singularHomologyMap_inclusion_comp_complementRetract (h : IsSolidTorusNeighborhood f Φ) :
    (singularHomologyMap ℤ 1 (ContinuousMap.inclusion h.knotExterior_subset_compl_range)).comp
        (singularHomologyMap ℤ 1 h.complementRetract) =
      LinearMap.id := by
  ext c
  have hhom : ((ContinuousMap.inclusion h.knotExterior_subset_compl_range).comp
      h.complementRetract).Homotopic (ContinuousMap.id ↥(Set.range f)ᶜ) :=
    ⟨h.complementRetractHomotopy.toHomotopy⟩
  calc
    (singularHomologyMap ℤ 1 (ContinuousMap.inclusion h.knotExterior_subset_compl_range))
        (singularHomologyMap ℤ 1 h.complementRetract c)
      = singularHomologyMap ℤ 1
          ((ContinuousMap.inclusion h.knotExterior_subset_compl_range).comp
            h.complementRetract) c :=
        (singularHomologyMap_comp (k := ℤ) (n := 1)
          (ContinuousMap.inclusion h.knotExterior_subset_compl_range)
          h.complementRetract c).symm
    _ = singularHomologyMap ℤ 1 (ContinuousMap.id ↥(Set.range f)ᶜ) c := by
        rw [singularHomologyMap_eq_of_homotopic (k := ℤ) (n := 1) hhom]
    _ = c := singularHomologyMap_id (k := ℤ) (n := 1) c

/-- The retraction endomorphism induces the identity on `H₁((Set.range f)ᶜ; ℤ)`. -/
theorem singularHomologyMap_complementRetractEndo (h : IsSolidTorusNeighborhood f Φ) :
    singularHomologyMap ℤ 1 (complementRetractEndo h) = LinearMap.id := by
  ext c
  rw [complementRetractEndo_def,
    singularHomologyMap_comp (k := ℤ) (n := 1)
      (ContinuousMap.inclusion h.knotExterior_subset_compl_range) h.complementRetract c]
  exact LinearMap.congr_fun (singularHomologyMap_inclusion_comp_complementRetract h) c

/-- Summary of strong deformation retraction idempotence, boundary fixation, and mutual-inverse
degree-`1` homology maps for a solid-torus neighborhood. -/
theorem solidTorusComplement_retractIdempotent (h : IsSolidTorusNeighborhood f Φ) :
    (complementRetractEndo h).comp (complementRetractEndo h) = complementRetractEndo h ∧
    h.complementRetract.comp (complementRetractEndo h) = h.complementRetract ∧
    (∀ x, complementRetractEndo h (complementRetractEndo h x) = complementRetractEndo h x) ∧
    (∀ q : Circle × Circle,
      h.complementRetract
          (ContinuousMap.inclusion h.knotExterior_subset_compl_range
            (h.exteriorBoundaryInclusion q)) =
        h.exteriorBoundaryInclusion q) ∧
    (∀ (t : unitInterval) (q : Circle × Circle),
      h.complementRetractHomotopy
          (t, ContinuousMap.inclusion h.knotExterior_subset_compl_range
            (h.exteriorBoundaryInclusion q)) =
        ContinuousMap.inclusion h.knotExterior_subset_compl_range
          (h.exteriorBoundaryInclusion q)) ∧
    (singularHomologyMap ℤ 1 h.complementRetract).comp
        (singularHomologyMap ℤ 1 (ContinuousMap.inclusion h.knotExterior_subset_compl_range)) =
      LinearMap.id ∧
    (singularHomologyMap ℤ 1 (ContinuousMap.inclusion h.knotExterior_subset_compl_range)).comp
        (singularHomologyMap ℤ 1 h.complementRetract) =
      LinearMap.id :=
  ⟨complementRetractEndo_comp_self h,
    complementRetract_comp_complementRetractEndo h,
    complementRetractEndo_idem h,
    complementRetract_exteriorBoundaryInclusion h,
    complementRetractHomotopy_exteriorBoundaryInclusion h,
    singularHomologyMap_complementRetract_comp_inclusion h,
    singularHomologyMap_inclusion_comp_complementRetract h⟩

end RetractionIdempotence

/-! ### 2. Exterior boundary homology map on meridians, longitudes, and `(p, q)` curves -/

section BoundaryHomologyMap

variable {X : Type} [TopologicalSpace X] [T2Space X]
  {f : Circle → X} {Φ : SolidTorus → X}
  (h₁ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj (TopCat.of X)))
  (h₂ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj (TopCat.of X)))

/-- In `H₁(knotExterior; ℤ)`, the meridian `basis 0` equals `(exteriorHomologyEquiv).symm 1`. -/
theorem exteriorBoundaryHomologyMap_basis_zero (h : IsSolidTorusNeighborhood f Φ) :
    h.exteriorBoundaryHomologyMap (h.framedBoundaryTorus.basis 0) =
      (h.exteriorHomologyEquiv h₁ h₂).symm 1 := by
  rw [h.exteriorHomologyEquiv_symm_apply h₁ h₂, one_zsmul]

/-- In `H₁(knotExterior; ℤ)`, the framing longitude `basis 1` maps to `framingNumber` times the
meridian class. -/
theorem exteriorBoundaryHomologyMap_basis_one (h : IsSolidTorusNeighborhood f Φ) :
    h.exteriorBoundaryHomologyMap (h.framedBoundaryTorus.basis 1) =
      h.framingNumber h₁ h₂ •
        h.exteriorBoundaryHomologyMap (h.framedBoundaryTorus.basis 0) := by
  apply (h.exteriorHomologyEquiv h₁ h₂).injective
  rw [h.exteriorHomologyEquiv_exteriorBoundaryHomologyMap h₁ h₂,
    FramedBoundaryTorus.coord_basis_one, map_zsmul,
    h.exteriorHomologyEquiv_exteriorBoundaryHomologyMap_basis_zero h₁ h₂]
  simp

/-- The preferred Seifert longitude `(preferredFramedBoundaryTorus h₁ h₂).basis 1` vanishes in
`H₁(knotExterior; ℤ)`. -/
theorem exteriorBoundaryHomologyMap_preferred_basis_one (h : IsSolidTorusNeighborhood f Φ) :
    h.exteriorBoundaryHomologyMap ((h.preferredFramedBoundaryTorus h₁ h₂).basis 1) = 0 := by
  apply (h.exteriorHomologyEquiv h₁ h₂).injective
  rw [h.exteriorHomologyEquiv_exteriorBoundaryHomologyMap_preferred_basis_one h₁ h₂, map_zero]

/-- Under `exteriorHomologyEquiv`, the `(p, q)` torus curve maps to
`p + h.framingNumber h₁ h₂ * q`. -/
theorem exteriorHomologyEquiv_exteriorBoundaryHomologyMap_torusCurveClass
    (h : IsSolidTorusNeighborhood f Φ) (p q : ℤ) :
    h.exteriorHomologyEquiv h₁ h₂
        (h.exteriorBoundaryHomologyMap
          (FramedBoundaryTorus.torusCurveClass h.exteriorFrontierHomeomorph p q)) =
      p + h.framingNumber h₁ h₂ * q := by
  rw [h.exteriorHomologyEquiv_exteriorBoundaryHomologyMap h₁ h₂,
    FramedBoundaryTorus.coord_torusCurveClass]

/-- In `H₁(knotExterior; ℤ)`, the `(p, q)` boundary torus curve maps to
`(p + h.framingNumber h₁ h₂ * q)` times the meridian class. -/
theorem exteriorBoundaryHomologyMap_torusCurveClass (h : IsSolidTorusNeighborhood f Φ)
    (p q : ℤ) :
    h.exteriorBoundaryHomologyMap
        (FramedBoundaryTorus.torusCurveClass h.exteriorFrontierHomeomorph p q) =
      (p + h.framingNumber h₁ h₂ * q) •
        h.exteriorBoundaryHomologyMap (h.framedBoundaryTorus.basis 0) := by
  apply (h.exteriorHomologyEquiv h₁ h₂).injective
  rw [exteriorHomologyEquiv_exteriorBoundaryHomologyMap_torusCurveClass h₁ h₂ h p q,
    map_zsmul, h.exteriorHomologyEquiv_exteriorBoundaryHomologyMap_basis_zero h₁ h₂,
    smul_eq_mul, mul_one]

/-- The kernel of `h.exteriorBoundaryHomologyMap` is the `ℤ`-span of the preferred longitude. -/
theorem ker_exteriorBoundaryHomologyMap (h : IsSolidTorusNeighborhood f Φ) :
    LinearMap.ker h.exteriorBoundaryHomologyMap =
      Submodule.span ℤ {(h.preferredFramedBoundaryTorus h₁ h₂).basis 1} := by
  rw [← h.ker_boundaryHomologyMap h₁ h₂]
  ext x
  simp only [LinearMap.mem_ker]
  have hmap : singularHomologyMap ℤ 1
      (ContinuousMap.inclusion h.knotExterior_subset_compl_range)
      (h.exteriorBoundaryHomologyMap x) = h.boundaryHomologyMap x := by
    rw [h.exteriorBoundaryHomologyMap_def]
    exact (singularHomologyMap_comp (k := ℤ) (n := 1)
      (ContinuousMap.inclusion h.knotExterior_subset_compl_range)
      (ContinuousMap.inclusion h.frontier_compl_subset_knotExterior) x).symm.trans
      (LinearMap.congr_fun h.boundaryHomologyMap_def.symm x)
  constructor
  · intro hx
    have h0 := congrArg (h.exteriorHomologyEquiv h₁ h₂) hx
    rw [map_zero, h.exteriorHomologyEquiv_apply, hmap] at h0
    exact (h.complementHomologyEquiv h₁ h₂).injective (h0.trans (map_zero _).symm)
  · intro hx
    apply (h.exteriorHomologyEquiv h₁ h₂).injective
    rw [map_zero, h.exteriorHomologyEquiv_apply, hmap, hx, map_zero]

include h₁ h₂ in
/-- `h.exteriorBoundaryHomologyMap` is surjective onto `H₁(knotExterior; ℤ)`. -/
theorem surjective_exteriorBoundaryHomologyMap (h : IsSolidTorusNeighborhood f Φ) :
    Function.Surjective h.exteriorBoundaryHomologyMap := by
  intro c
  refine ⟨h.exteriorHomologyEquiv h₁ h₂ c • h.framedBoundaryTorus.basis 0, ?_⟩
  rw [map_zsmul, ← h.exteriorHomologyEquiv_symm_apply h₁ h₂, LinearEquiv.symm_apply_apply]

/-- Complete evaluation of `h.exteriorBoundaryHomologyMap` on the framing meridian, framing
longitude, preferred longitude, and `(p, q)` curves, together with its kernel and surjectivity. -/
theorem solidTorusExterior_boundaryMap_meridianLong (h : IsSolidTorusNeighborhood f Φ) :
    h.exteriorHomologyEquiv h₁ h₂
        (h.exteriorBoundaryHomologyMap (h.framedBoundaryTorus.basis 0)) = 1 ∧
    h.exteriorBoundaryHomologyMap (h.framedBoundaryTorus.basis 1) =
      h.framingNumber h₁ h₂ •
        h.exteriorBoundaryHomologyMap (h.framedBoundaryTorus.basis 0) ∧
    h.exteriorBoundaryHomologyMap ((h.preferredFramedBoundaryTorus h₁ h₂).basis 1) = 0 ∧
    (∀ p q : ℤ,
      h.exteriorBoundaryHomologyMap
          (FramedBoundaryTorus.torusCurveClass h.exteriorFrontierHomeomorph p q) =
        (p + h.framingNumber h₁ h₂ * q) •
          h.exteriorBoundaryHomologyMap (h.framedBoundaryTorus.basis 0)) ∧
    LinearMap.ker h.exteriorBoundaryHomologyMap =
      Submodule.span ℤ {(h.preferredFramedBoundaryTorus h₁ h₂).basis 1} ∧
    Function.Surjective h.exteriorBoundaryHomologyMap :=
  ⟨h.exteriorHomologyEquiv_exteriorBoundaryHomologyMap_basis_zero h₁ h₂,
    exteriorBoundaryHomologyMap_basis_one h₁ h₂ h,
    exteriorBoundaryHomologyMap_preferred_basis_one h₁ h₂ h,
    exteriorBoundaryHomologyMap_torusCurveClass h₁ h₂ h,
    ker_exteriorBoundaryHomologyMap h₁ h₂ h,
    surjective_exteriorBoundaryHomologyMap h₁ h₂ h⟩

/-- Vanishing of the first reduced singular homology of `S³ ⊂ ℝ⁴`. -/
theorem sphereFour_reducedH1 :
    IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
  isZero_reducedSingularHomologyFunctor_one_sphere_euclideanSpace_fin_four _

/-- Vanishing of the second reduced singular homology of `S³ ⊂ ℝ⁴`. -/
theorem sphereFour_reducedH2 :
    IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
  isZero_reducedSingularHomologyFunctor_two_sphere_euclideanSpace_fin_four _

/-- Specialization of `solidTorusExterior_boundaryMap_meridianLong` to the unknot solid torus:
`framingNumber = 0`, longitude kills in `H₁(E; ℤ)`, and `(p, q)` curves map to `p` meridians. -/
theorem unknotExterior_boundaryMap_meridianLong :
    isSolidTorusNeighborhood_unknotSolidTorus.framingNumber
        sphereFour_reducedH1 sphereFour_reducedH2 = 0 ∧
    isSolidTorusNeighborhood_unknotSolidTorus.exteriorBoundaryHomologyMap
        (isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.basis 1) = 0 ∧
    (∀ p q : ℤ,
      isSolidTorusNeighborhood_unknotSolidTorus.exteriorBoundaryHomologyMap
          (FramedBoundaryTorus.torusCurveClass
            isSolidTorusNeighborhood_unknotSolidTorus.exteriorFrontierHomeomorph p q) =
        p • isSolidTorusNeighborhood_unknotSolidTorus.exteriorBoundaryHomologyMap
          (isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.basis 0)) ∧
    LinearMap.ker isSolidTorusNeighborhood_unknotSolidTorus.exteriorBoundaryHomologyMap =
      Submodule.span ℤ
        {isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.basis 1} ∧
    Function.Surjective isSolidTorusNeighborhood_unknotSolidTorus.exteriorBoundaryHomologyMap := by
  have hfr : isSolidTorusNeighborhood_unknotSolidTorus.framingNumber
      sphereFour_reducedH1 sphereFour_reducedH2 = 0 :=
    framingNumber_unknotSolidTorus sphereFour_reducedH1 sphereFour_reducedH2
  refine ⟨hfr, ?_, ?_, ?_,
    surjective_exteriorBoundaryHomologyMap sphereFour_reducedH1 sphereFour_reducedH2
      isSolidTorusNeighborhood_unknotSolidTorus⟩
  · rw [exteriorBoundaryHomologyMap_basis_one sphereFour_reducedH1 sphereFour_reducedH2, hfr,
      zero_zsmul]
  · intro p q
    rw [exteriorBoundaryHomologyMap_torusCurveClass sphereFour_reducedH1 sphereFour_reducedH2,
      hfr, zero_mul, add_zero]
  · rw [ker_exteriorBoundaryHomologyMap sphereFour_reducedH1 sphereFour_reducedH2,
      IsSolidTorusNeighborhood.preferredFramedBoundaryTorus_basis_one, hfr, zero_zsmul, sub_zero]

end BoundaryHomologyMap

/-! ### 3. Periodic domains as the boundary-modulo-curves kernel -/

section PeriodicDomainKernel

universe u v w

/-- Obstruction homomorphism pairing basepoint multiplicities with `H.domainBoundary` modulo
`H.curveCycles`. -/
def regionPeriodicObstacle {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
    (H : HeegaardRegionSystem n Point Region Basepoint) :
    (Region → ℤ) →+ (Basepoint → ℤ) × (((Point → ℤ) × (Point → ℤ)) ⧸ H.curveCycles) where
  toFun P := (fun z ↦ P (H.basepoint z), QuotientAddGroup.mk' H.curveCycles (H.domainBoundary P))
  map_zero' := by
    apply Prod.ext
    · ext z; rfl
    · dsimp only; rw [map_zero, map_zero]; rfl
  map_add' P Q := by
    apply Prod.ext
    · ext z; rfl
    · dsimp only; rw [map_add, map_add]; rfl

/-- Definitional unfolding of `regionPeriodicObstacle`. -/
theorem regionPeriodicObstacle_def {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
    (H : HeegaardRegionSystem n Point Region Basepoint) :
    ⇑(regionPeriodicObstacle H) = fun P ↦
      (fun z ↦ P (H.basepoint z), QuotientAddGroup.mk' H.curveCycles (H.domainBoundary P)) := by
  rfl

/-- Evaluation of `regionPeriodicObstacle H` on a `2`-chain `P : Region → ℤ`. -/
@[simp]
theorem regionPeriodicObstacle_apply {n : ℕ} {Point : Type u} {Region : Type v}
    {Basepoint : Type w} (H : HeegaardRegionSystem n Point Region Basepoint) (P : Region → ℤ) :
    regionPeriodicObstacle H P =
      (fun z ↦ P (H.basepoint z), QuotientAddGroup.mk' H.curveCycles (H.domainBoundary P)) := by
  rfl

/-- First component of `regionPeriodicObstacle H P` is basepoint evaluation. -/
theorem regionPeriodicObstacle_apply_fst {n : ℕ} {Point : Type u} {Region : Type v}
    {Basepoint : Type w} (H : HeegaardRegionSystem n Point Region Basepoint) (P : Region → ℤ)
    (z : Basepoint) :
    (regionPeriodicObstacle H P).1 z = P (H.basepoint z) := by
  rfl

/-- Second component of `regionPeriodicObstacle H P` is `H.domainBoundary P` modulo curve cycles. -/
theorem regionPeriodicObstacle_apply_snd {n : ℕ} {Point : Type u} {Region : Type v}
    {Basepoint : Type w} (H : HeegaardRegionSystem n Point Region Basepoint) (P : Region → ℤ) :
    (regionPeriodicObstacle H P).2 =
      QuotientAddGroup.mk' H.curveCycles (H.domainBoundary P) := by
  rfl

/-- Periodic domains coincide with the kernel of `regionPeriodicObstacle H` in full universe
generality. -/
theorem heegaardRegion_periodicDomain_kernel {n : ℕ} {Point : Type u} {Region : Type v}
    {Basepoint : Type w} (H : HeegaardRegionSystem n Point Region Basepoint) :
    H.periodicDomains = AddMonoidHom.ker (regionPeriodicObstacle H) := by
  ext P
  rw [H.mem_periodicDomains_iff, AddMonoidHom.mem_ker, regionPeriodicObstacle_apply,
    Prod.mk_eq_zero, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
    H.mem_curveCycles_iff, H.domainBoundary_apply]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨funext h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨congrFun h1, h2, h3⟩⟩

/-- On `lensSpace p q r`, `AddMonoidHom.ker domainBoundary = AddSubgroup.zmultiples 1`. -/
theorem lensSpace_ker_domainBoundary (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (r : ZMod p) :
    AddMonoidHom.ker (HeegaardRegionSystem.lensSpace p q r).domainBoundary =
      AddSubgroup.zmultiples (1 : ZMod p → ℤ) := by
  ext D
  rw [AddMonoidHom.mem_ker, AddSubgroup.mem_zmultiples_iff]
  constructor
  · intro hD
    have hbeta : (HeegaardRegionSystem.lensSpace p q r).betaBoundary D = 0 := by
      have h := congrArg Prod.snd hD
      simpa [HeegaardRegionSystem.domainBoundary_apply] using h
    have hstep : ∀ j : ZMod p, D (j + 1) = D j := by
      intro j
      have hj := congrFun hbeta (j + 1)
      rw [HeegaardRegionSystem.betaBoundary_apply, HeegaardRegionSystem.lensSpace_betaLeft,
        HeegaardRegionSystem.lensSpace_betaRight, add_sub_cancel_right] at hj
      exact (sub_eq_zero.mp hj).symm
    have hnat : ∀ k : ℕ, D (k : ZMod p) = D 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ, hstep, ih]
    refine ⟨D 0, ?_⟩
    ext j
    have hval : ((j.val : ℕ) : ZMod p) = j := ZMod.natCast_zmod_val j
    rw [← hval, hnat j.val]
    simp
  · rintro ⟨k, rfl⟩
    rw [map_zsmul]
    have hone : (HeegaardRegionSystem.lensSpace p q r).domainBoundary 1 = 0 := by
      rw [HeegaardRegionSystem.domainBoundary_apply, HeegaardRegionSystem.alphaBoundary_one,
        HeegaardRegionSystem.betaBoundary_one]
      rfl
    rw [hone, zsmul_zero]

/-- On `lensSpace p q r`, `2`-chains whose `α`- and `β`-boundaries are both arc cycles are
precisely the constant `2`-chains `AddSubgroup.zmultiples 1`. -/
theorem lensSpace_arcBoundary_zero_eq_zmultiples_one (p : ℕ) [NeZero p] (q : (ZMod p)ˣ)
    (r : ZMod p) :
    {P : ZMod p → ℤ |
        (HeegaardRegionSystem.lensSpace p q r).alphaArcBoundary
            ((HeegaardRegionSystem.lensSpace p q r).alphaBoundary P) = 0 ∧
        (HeegaardRegionSystem.lensSpace p q r).betaArcBoundary
            ((HeegaardRegionSystem.lensSpace p q r).betaBoundary P) = 0} =
      (AddSubgroup.zmultiples (1 : ZMod p → ℤ) : Set (ZMod p → ℤ)) := by
  ext P
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨hα, hβ⟩
    have hmem : P - P r • (1 : ZMod p → ℤ) ∈
        (HeegaardRegionSystem.lensSpace p q r).periodicDomains := by
      rw [HeegaardRegionSystem.mem_periodicDomains_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro z; rw [HeegaardRegionSystem.lensSpace_basepoint]; simp
      · rw [map_sub, map_zsmul, HeegaardRegionSystem.alphaBoundary_one, zsmul_zero, sub_zero, hα]
      · rw [map_sub, map_zsmul, HeegaardRegionSystem.betaBoundary_one, zsmul_zero, sub_zero, hβ]
    rw [HeegaardRegionSystem.periodicDomains_lensSpace, AddSubgroup.mem_bot, sub_eq_zero] at hmem
    exact ⟨P r, hmem.symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨by rw [map_zsmul, HeegaardRegionSystem.alphaBoundary_one, zsmul_zero, map_zero],
      by rw [map_zsmul, HeegaardRegionSystem.betaBoundary_one, zsmul_zero, map_zero]⟩

/-- On `lensSpace p q r`, the subgroup of periodic domains is trivial (`⊥`). -/
theorem lensSpace_periodicDomains_eq_bot (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (r : ZMod p) :
    (HeegaardRegionSystem.lensSpace p q r).periodicDomains = ⊥ :=
  HeegaardRegionSystem.periodicDomains_lensSpace

/-- Combined periodic-domain and boundary-kernel characterization on `lensSpace p q r`. -/
theorem lensSpace_periodicDomain_characterization (p : ℕ) [NeZero p] (q : (ZMod p)ˣ)
    (r : ZMod p) :
    AddMonoidHom.ker (HeegaardRegionSystem.lensSpace p q r).domainBoundary =
      AddSubgroup.zmultiples (1 : ZMod p → ℤ) ∧
    {P : ZMod p → ℤ |
        (HeegaardRegionSystem.lensSpace p q r).alphaArcBoundary
            ((HeegaardRegionSystem.lensSpace p q r).alphaBoundary P) = 0 ∧
        (HeegaardRegionSystem.lensSpace p q r).betaArcBoundary
            ((HeegaardRegionSystem.lensSpace p q r).betaBoundary P) = 0} =
      (AddSubgroup.zmultiples (1 : ZMod p → ℤ) : Set (ZMod p → ℤ)) ∧
    (HeegaardRegionSystem.lensSpace p q r).periodicDomains = ⊥ ∧
    AddMonoidHom.ker (regionPeriodicObstacle (HeegaardRegionSystem.lensSpace p q r)) = ⊥ := by
  refine ⟨lensSpace_ker_domainBoundary p q r,
    lensSpace_arcBoundary_zero_eq_zmultiples_one p q r,
    lensSpace_periodicDomains_eq_bot p q r, ?_⟩
  rw [← heegaardRegion_periodicDomain_kernel, lensSpace_periodicDomains_eq_bot]

end PeriodicDomainKernel

/-! ### 4. Cokernel of `(p, q)` Dehn surgery, lens-space bridge, and `Spin^c` torsion orbits -/

section DehnSurgeryCokernel

variable {X : Type} [TopologicalSpace X] [T2Space X]
  {f : Circle → X} {Φ : SolidTorus → X}
  (h₁ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj (TopCat.of X)))
  (h₂ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj (TopCat.of X)))

private def intQuotientSpanNatLinearEquivZMod (n : ℕ) :
    (ℤ ⧸ Ideal.span {(n : ℤ)}) ≃ₗ[ℤ] ZMod n where
  toFun := Int.quotientSpanNatEquivZMod n
  invFun := (Int.quotientSpanNatEquivZMod n).symm
  left_inv := (Int.quotientSpanNatEquivZMod n).left_inv
  right_inv := (Int.quotientSpanNatEquivZMod n).right_inv
  map_add' := map_add (Int.quotientSpanNatEquivZMod n)
  map_smul' r x := map_zsmul (Int.quotientSpanNatEquivZMod n).toAddEquiv r x

private theorem intQuotientSpanNatLinearEquivZMod_mk (n : ℕ) (k : ℤ) :
    intQuotientSpanNatLinearEquivZMod n
        (Ideal.Quotient.mk (Ideal.span {(n : ℤ)}) k) = (k : ZMod n) :=
  map_intCast (Int.quotientSpanNatEquivZMod n) k

private theorem ideal_span_int_eq_span_natAbs (m : ℤ) :
    Ideal.span ({m} : Set ℤ) = Ideal.span ({(m.natAbs : ℤ)} : Set ℤ) := by
  rcases Int.natAbs_eq m with hm | hm
  · conv_lhs => rw [hm]
  · conv_lhs => rw [hm]
    exact Ideal.span_singleton_neg (m.natAbs : ℤ)

/-- Canonical `ℤ`-linear isomorphism `H₁(Y; ℤ) ≃ₗ[ℤ] ZMod (h.preferredMeridianOrder h₁ h₂ s)`
for any Dehn filling `F : DehnFilling h s Y`. -/
def dehnFillingFirstHomologyZModEquiv {h : IsSolidTorusNeighborhood f Φ}
    {s : Slope h.framedBoundaryTorus.H} {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (F : DehnFilling h s Y) :
    ((singularChains ℤ).obj (TopCat.of Y)).homology 1 ≃ₗ[ℤ]
      ZMod (h.preferredMeridianOrder h₁ h₂ s) :=
  (F.firstHomologyEquiv h₁ h₂).trans
    (intQuotientSpanNatLinearEquivZMod (h.preferredMeridianOrder h₁ h₂ s))

/-- `dehnFillingFirstHomologyZModEquiv` sends `F.meridianHomologyMap k` to `(k : ZMod _)`. -/
theorem dehnFillingFirstHomologyZModEquiv_meridianHomologyMap {h : IsSolidTorusNeighborhood f Φ}
    {s : Slope h.framedBoundaryTorus.H} {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (F : DehnFilling h s Y) (k : ℤ) :
    dehnFillingFirstHomologyZModEquiv h₁ h₂ F (F.meridianHomologyMap k) =
      (k : ZMod (h.preferredMeridianOrder h₁ h₂ s)) := by
  rw [dehnFillingFirstHomologyZModEquiv, LinearEquiv.trans_apply,
    F.firstHomologyEquiv_meridianHomologyMap h₁ h₂, intQuotientSpanNatLinearEquivZMod_mk]

/-- `dehnFillingFirstHomologyZModEquiv` sends `F.meridianHomologyMap 1` to `1`. -/
theorem dehnFillingFirstHomologyZModEquiv_meridian {h : IsSolidTorusNeighborhood f Φ}
    {s : Slope h.framedBoundaryTorus.H} {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (F : DehnFilling h s Y) :
    dehnFillingFirstHomologyZModEquiv h₁ h₂ F (F.meridianHomologyMap 1) = 1 := by
  simpa using dehnFillingFirstHomologyZModEquiv_meridianHomologyMap h₁ h₂ F 1

/-- The inverse of `dehnFillingFirstHomologyZModEquiv` sends `(k : ZMod _)` to
`F.meridianHomologyMap k`. -/
@[simp]
theorem dehnFillingFirstHomologyZModEquiv_symm_intCast {h : IsSolidTorusNeighborhood f Φ}
    {s : Slope h.framedBoundaryTorus.H} {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (F : DehnFilling h s Y) (k : ℤ) :
    (dehnFillingFirstHomologyZModEquiv h₁ h₂ F).symm
        (k : ZMod (h.preferredMeridianOrder h₁ h₂ s)) =
      F.meridianHomologyMap k := by
  apply (dehnFillingFirstHomologyZModEquiv h₁ h₂ F).injective
  rw [LinearEquiv.apply_symm_apply, dehnFillingFirstHomologyZModEquiv_meridianHomologyMap]

private theorem map_span_exteriorBoundaryHomologyMap {h : IsSolidTorusNeighborhood f Φ}
    (v : h.framedBoundaryTorus.H) (hv : IsPrimitive v) :
    (Submodule.span ℤ {h.exteriorBoundaryHomologyMap v}).map
        (h.exteriorHomologyEquiv h₁ h₂).toLinearMap =
      Ideal.span {(h.preferredMeridianOrder h₁ h₂ (Slope.mk v hv) : ℤ)} := by
  rw [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_toLinearMap,
    h.exteriorHomologyEquiv_exteriorBoundaryHomologyMap_preferred h₁ h₂,
    h.preferredMeridianOrder_mk h₁ h₂ v hv]
  exact ideal_span_int_eq_span_natAbs _

/-- Canonical `ℤ`-linear isomorphism from the exterior boundary-slope cokernel
`H₁(knotExterior; ℤ) ⧸ Submodule.span ℤ {h.exteriorBoundaryHomologyMap v}` to
`ZMod (h.preferredMeridianOrder h₁ h₂ (Slope.mk v hv))`. -/
def slopeCokerEquiv {h : IsSolidTorusNeighborhood f Φ}
    (v : h.framedBoundaryTorus.H) (hv : IsPrimitive v) :
    (((singularChains ℤ).obj (TopCat.of (knotExterior (Φ := Φ)))).homology 1 ⧸
        Submodule.span ℤ {h.exteriorBoundaryHomologyMap v}) ≃ₗ[ℤ]
      ZMod (h.preferredMeridianOrder h₁ h₂ (Slope.mk v hv)) :=
  let q₁ := Submodule.Quotient.equiv
    (Submodule.span ℤ {h.exteriorBoundaryHomologyMap v})
    (Ideal.span {(h.preferredMeridianOrder h₁ h₂ (Slope.mk v hv) : ℤ)})
    (h.exteriorHomologyEquiv h₁ h₂)
    (map_span_exteriorBoundaryHomologyMap h₁ h₂ v hv)
  let q₂ := Int.quotientSpanNatEquivZMod (h.preferredMeridianOrder h₁ h₂ (Slope.mk v hv))
  AddEquiv.toIntLinearEquiv
    { toFun := fun x ↦ q₂ (q₁ x)
      invFun := fun y ↦ q₁.symm (q₂.symm y)
      left_inv := fun x ↦ by dsimp only; rw [q₂.symm_apply_apply, q₁.symm_apply_apply]
      right_inv := fun y ↦ by dsimp only; rw [q₁.apply_symm_apply, q₂.apply_symm_apply]
      map_add' := fun x y ↦ by rw [map_add, map_add] }

/-- Evaluation of `slopeCokerEquiv` on a quotient class in `H₁(knotExterior; ℤ)`. -/
@[simp]
theorem slopeCokerEquiv_mk {h : IsSolidTorusNeighborhood f Φ}
    (v : h.framedBoundaryTorus.H) (hv : IsPrimitive v)
    (c : ((singularChains ℤ).obj (TopCat.of (knotExterior (Φ := Φ)))).homology 1) :
    slopeCokerEquiv h₁ h₂ v hv (Submodule.Quotient.mk c) =
      (h.exteriorHomologyEquiv h₁ h₂ c :
        ZMod (h.preferredMeridianOrder h₁ h₂ (Slope.mk v hv))) := by
  simp only [slopeCokerEquiv, AddEquiv.coe_toIntLinearEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk,
    Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
  exact map_intCast (Int.quotientSpanNatEquivZMod _) _

/-- `slopeCokerEquiv` sends the coset of the meridian class to `1 : ZMod _`. -/
theorem slopeCokerEquiv_mk_meridian {h : IsSolidTorusNeighborhood f Φ}
    (v : h.framedBoundaryTorus.H) (hv : IsPrimitive v) :
    slopeCokerEquiv h₁ h₂ v hv
        (Submodule.Quotient.mk
          (h.exteriorBoundaryHomologyMap (h.framedBoundaryTorus.basis 0))) = 1 := by
  rw [slopeCokerEquiv_mk, h.exteriorHomologyEquiv_exteriorBoundaryHomologyMap_basis_zero h₁ h₂,
    Int.cast_one]

/-- The preferred-framing boundary homology vector with coordinates `(p, q)`. -/
def pqSlopeVector (h : IsSolidTorusNeighborhood f Φ) (p : ℕ) (q : ℤ) :
    h.framedBoundaryTorus.H :=
  (h.preferredFramedBoundaryTorus h₁ h₂).coord.symm ((p : ℤ), q)

/-- Definitional unfolding of `pqSlopeVector`. -/
theorem pqSlopeVector_def (h : IsSolidTorusNeighborhood f Φ) (p : ℕ) (q : ℤ) :
    pqSlopeVector h₁ h₂ h p q =
      (h.preferredFramedBoundaryTorus h₁ h₂).coord.symm ((p : ℤ), q) := by
  rfl

/-- Preferred coordinates of `pqSlopeVector h₁ h₂ h p q` are `((p : ℤ), q)`. -/
theorem preferred_coord_pqSlopeVector (h : IsSolidTorusNeighborhood f Φ) (p : ℕ) (q : ℤ) :
    (h.preferredFramedBoundaryTorus h₁ h₂).coord (pqSlopeVector h₁ h₂ h p q) =
      ((p : ℤ), q) :=
  (h.preferredFramedBoundaryTorus h₁ h₂).coord.apply_symm_apply _

/-- `pqSlopeVector h₁ h₂ h p q` is primitive whenever `(p : ℤ)` and `q` are coprime. -/
theorem isPrimitive_pqSlopeVector (h : IsSolidTorusNeighborhood f Φ) {p : ℕ} {q : ℤ}
    (hpq : IsCoprime (p : ℤ) q) :
    IsPrimitive (pqSlopeVector h₁ h₂ h p q) :=
  (h.preferredFramedBoundaryTorus h₁ h₂).coord.symm.isPrimitive_iff.2
    (isPrimitive_prod_iff.2 hpq)

/-- The preferred-framing slope of value `slopeValue ((p : ℤ), q)` is represented by
`pqSlopeVector h₁ h₂ h p q`. -/
theorem preferredFramedBoundaryTorus_slopeEquiv_symm_eq_mk_pqSlopeVector
    (h : IsSolidTorusNeighborhood f Φ) {p : ℕ} {q : ℤ} (hpq : IsCoprime (p : ℤ) q) :
    (h.preferredFramedBoundaryTorus h₁ h₂).slopeEquiv.symm (slopeValue ((p : ℤ), q)) =
      Slope.mk (pqSlopeVector h₁ h₂ h p q) (isPrimitive_pqSlopeVector h₁ h₂ h hpq) := by
  apply (h.preferredFramedBoundaryTorus h₁ h₂).slopeEquiv.injective
  rw [Equiv.apply_symm_apply, FramedBoundaryTorus.slopeEquiv_apply,
    FramedBoundaryTorus.value_mk, preferred_coord_pqSlopeVector]

/-- The preferred meridian order of the `(p, q)` slope is `p`. -/
theorem preferredMeridianOrder_pqSlope (h : IsSolidTorusNeighborhood f Φ) {p : ℕ} {q : ℤ}
    (hpq : IsCoprime (p : ℤ) q) :
    h.preferredMeridianOrder h₁ h₂
        ((h.preferredFramedBoundaryTorus h₁ h₂).slopeEquiv.symm (slopeValue ((p : ℤ), q))) = p := by
  rw [preferredFramedBoundaryTorus_slopeEquiv_symm_eq_mk_pqSlopeVector h₁ h₂ h hpq,
    h.preferredMeridianOrder_mk h₁ h₂, preferred_coord_pqSlopeVector]
  exact Int.natAbs_natCast p

private def zmodLinearEquivOfEq {m n : ℕ} (hmn : m = n) : ZMod m ≃ₗ[ℤ] ZMod n :=
  (ZMod.ringEquivCongr hmn).toAddEquiv.toIntLinearEquiv

private theorem zmodLinearEquivOfEq_intCast {m n : ℕ} (hmn : m = n) (k : ℤ) :
    zmodLinearEquivOfEq hmn (k : ZMod m) = (k : ZMod n) := by
  subst hmn
  simp [zmodLinearEquivOfEq]

/-- Canonical `ℤ`-linear isomorphism `H₁(Y; ℤ) ≃ₗ[ℤ] ZMod p` for a `(p, q)` Dehn filling. -/
def dehnFillingPQFirstHomologyEquiv {h : IsSolidTorusNeighborhood f Φ}
    {p : ℕ} {q : ℤ} (hpq : IsCoprime (p : ℤ) q) {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (F : DehnFilling h
      ((h.preferredFramedBoundaryTorus h₁ h₂).slopeEquiv.symm (slopeValue ((p : ℤ), q))) Y) :
    ((singularChains ℤ).obj (TopCat.of Y)).homology 1 ≃ₗ[ℤ] ZMod p :=
  (dehnFillingFirstHomologyZModEquiv h₁ h₂ F).trans
    (zmodLinearEquivOfEq (preferredMeridianOrder_pqSlope h₁ h₂ h hpq))

/-- `dehnFillingPQFirstHomologyEquiv` sends `F.meridianHomologyMap k` to `(k : ZMod p)`. -/
theorem dehnFillingPQFirstHomologyEquiv_meridianHomologyMap {h : IsSolidTorusNeighborhood f Φ}
    {p : ℕ} {q : ℤ} (hpq : IsCoprime (p : ℤ) q) {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (F : DehnFilling h
      ((h.preferredFramedBoundaryTorus h₁ h₂).slopeEquiv.symm (slopeValue ((p : ℤ), q))) Y)
    (k : ℤ) :
    dehnFillingPQFirstHomologyEquiv h₁ h₂ hpq F (F.meridianHomologyMap k) = (k : ZMod p) := by
  rw [dehnFillingPQFirstHomologyEquiv, LinearEquiv.trans_apply,
    dehnFillingFirstHomologyZModEquiv_meridianHomologyMap, zmodLinearEquivOfEq_intCast]

/-- Canonical `ℤ`-linear isomorphism identifying the `(p, q)` exterior boundary-slope cokernel
with `ZMod p`. -/
def pqSlopeCokerEquivZMod (h : IsSolidTorusNeighborhood f Φ)
    (p : ℕ) (q : ℤ) (hpq : IsCoprime (p : ℤ) q) :
    (((singularChains ℤ).obj (TopCat.of (knotExterior (Φ := Φ)))).homology 1 ⧸
        Submodule.span ℤ {h.exteriorBoundaryHomologyMap (pqSlopeVector h₁ h₂ h p q)}) ≃ₗ[ℤ]
      ZMod p :=
  (slopeCokerEquiv h₁ h₂ (pqSlopeVector h₁ h₂ h p q)
      (isPrimitive_pqSlopeVector h₁ h₂ h hpq)).trans
    (zmodLinearEquivOfEq (by
      rw [← preferredFramedBoundaryTorus_slopeEquiv_symm_eq_mk_pqSlopeVector h₁ h₂ h hpq]
      exact preferredMeridianOrder_pqSlope h₁ h₂ h hpq))

/-- Evaluation of `pqSlopeCokerEquivZMod` on a quotient class in `H₁(knotExterior; ℤ)`. -/
@[simp]
theorem pqSlopeCokerEquivZMod_mk (h : IsSolidTorusNeighborhood f Φ)
    (p : ℕ) (q : ℤ) (hpq : IsCoprime (p : ℤ) q)
    (c : ((singularChains ℤ).obj (TopCat.of (knotExterior (Φ := Φ)))).homology 1) :
    pqSlopeCokerEquivZMod h₁ h₂ h p q hpq (Submodule.Quotient.mk c) =
      (h.exteriorHomologyEquiv h₁ h₂ c : ZMod p) := by
  rw [pqSlopeCokerEquivZMod, LinearEquiv.trans_apply, slopeCokerEquiv_mk,
    zmodLinearEquivOfEq_intCast]

/-- Canonical `ℤ`-linear isomorphism between `H₁(Y; ℤ)` and the exterior boundary-slope cokernel
for a `(p, q)` Dehn filling. -/
def dehnFillingPQEquivCoker {h : IsSolidTorusNeighborhood f Φ}
    {p : ℕ} {q : ℤ} (hpq : IsCoprime (p : ℤ) q) {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (F : DehnFilling h
      ((h.preferredFramedBoundaryTorus h₁ h₂).slopeEquiv.symm (slopeValue ((p : ℤ), q))) Y) :
    ((singularChains ℤ).obj (TopCat.of Y)).homology 1 ≃ₗ[ℤ]
      (((singularChains ℤ).obj (TopCat.of (knotExterior (Φ := Φ)))).homology 1 ⧸
        Submodule.span ℤ {h.exteriorBoundaryHomologyMap (pqSlopeVector h₁ h₂ h p q)}) :=
  (dehnFillingPQFirstHomologyEquiv h₁ h₂ hpq F).trans
    (pqSlopeCokerEquivZMod h₁ h₂ h p q hpq).symm

/-- For coprime `(p, q)` with `[NeZero p]`, the `(p, q)` Dehn filling has preferred meridian
order `p` and canonical `ℤ`-linear isomorphisms identifying `H₁(Y; ℤ)`, the exterior
boundary-slope cokernel, and `ZMod p`, sending the meridian class to `1 : ZMod p`, with
`H₁(Y; ℤ)` finite of cardinality `p`. -/
theorem dehnFilling_pqSlope_cokerEquiv_zmodP {h : IsSolidTorusNeighborhood f Φ}
    (p : ℕ) [NeZero p] (q : ℤ) (hpq : IsCoprime (p : ℤ) q)
    {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (F : DehnFilling h
      ((h.preferredFramedBoundaryTorus h₁ h₂).slopeEquiv.symm (slopeValue ((p : ℤ), q))) Y) :
    h.preferredMeridianOrder h₁ h₂
        ((h.preferredFramedBoundaryTorus h₁ h₂).slopeEquiv.symm (slopeValue ((p : ℤ), q))) = p ∧
    dehnFillingPQFirstHomologyEquiv h₁ h₂ hpq F (F.meridianHomologyMap 1) = 1 ∧
    pqSlopeCokerEquivZMod h₁ h₂ h p q hpq
        (Submodule.Quotient.mk
          (h.exteriorBoundaryHomologyMap (h.framedBoundaryTorus.basis 0))) = 1 ∧
    dehnFillingPQEquivCoker h₁ h₂ hpq F (F.meridianHomologyMap 1) =
      Submodule.Quotient.mk
        (h.exteriorBoundaryHomologyMap (h.framedBoundaryTorus.basis 0)) ∧
    (∀ c, pqSlopeCokerEquivZMod h₁ h₂ h p q hpq
        (dehnFillingPQEquivCoker h₁ h₂ hpq F c) =
      dehnFillingPQFirstHomologyEquiv h₁ h₂ hpq F c) ∧
    Finite (((singularChains ℤ).obj (TopCat.of Y)).homology 1) ∧
    Nat.card (((singularChains ℤ).obj (TopCat.of Y)).homology 1) = p := by
  refine ⟨preferredMeridianOrder_pqSlope h₁ h₂ h hpq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using dehnFillingPQFirstHomologyEquiv_meridianHomologyMap h₁ h₂ hpq F 1
  · rw [pqSlopeCokerEquivZMod_mk,
      h.exteriorHomologyEquiv_exteriorBoundaryHomologyMap_basis_zero h₁ h₂, Int.cast_one]
  · apply (pqSlopeCokerEquivZMod h₁ h₂ h p q hpq).injective
    rw [dehnFillingPQEquivCoker, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      pqSlopeCokerEquivZMod_mk,
      h.exteriorHomologyEquiv_exteriorBoundaryHomologyMap_basis_zero h₁ h₂]
    simpa using dehnFillingPQFirstHomologyEquiv_meridianHomologyMap h₁ h₂ hpq F 1
  · intro c
    rw [dehnFillingPQEquivCoker, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  · exact (dehnFillingPQFirstHomologyEquiv h₁ h₂ hpq F).toEquiv.finite_iff.mpr inferInstance
  · exact (Nat.card_congr (dehnFillingPQFirstHomologyEquiv h₁ h₂ hpq F).toEquiv).trans
      (Nat.card_zmod p)

end DehnSurgeryCokernel

/-! ### 5. Unknot lens-space Dehn surgery bridge and `Spin^c` torsion orbits -/

section LensSpaceBridgeAndSpincOrbits

private theorem preferredMeridianOrder_unknot_slopeValue (p : ℕ) {q s t : ℤ}
    (hst : s * p + t * q = 1) :
    isSolidTorusNeighborhood_unknotSolidTorus.preferredMeridianOrder
        sphereFour_reducedH1 sphereFour_reducedH2
        (isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.slopeEquiv.symm
          (slopeValue ((p : ℤ), q))) = p := by
  have hpq : IsCoprime (p : ℤ) q := ⟨s, t, hst⟩
  let T := isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus
  have hs : T.slopeEquiv.symm (slopeValue ((p : ℤ), q)) =
      Slope.mk (T.coord.symm ((p : ℤ), q))
        (T.coord.symm.isPrimitive_iff.2 (isPrimitive_prod_iff.2 hpq)) := by
    apply T.slopeEquiv.injective
    rw [Equiv.apply_symm_apply, FramedBoundaryTorus.slopeEquiv_apply,
      FramedBoundaryTorus.value_mk, LinearEquiv.apply_symm_apply]
  rw [hs, IsSolidTorusNeighborhood.preferredMeridianOrder_mk,
    FramedBoundaryTorus.coord_shiftLongitude, framingNumber_unknotSolidTorus]
  simp [T]

/-- Canonical `ℤ`-linear isomorphism `H₁(LensSpace p ℓ; ℤ) ≃ₗ[ℤ] ZMod p` from
`unknotLensSpaceDehnFilling p ℓ hst hℓ`. -/
def unknotLensSpaceFirstHomologyEquivZMod (p : ℕ) [NeZero p] (ℓ : Fin 2 → (ZMod p)ˣ)
    {q s t : ℤ} (hst : s * p + t * q = 1) (hℓ : (ℓ 1 : ZMod p) = -q * ℓ 0) :
    ((singularChains ℤ).obj (TopCat.of (LensSpace p ℓ))).homology 1 ≃ₗ[ℤ] ZMod p :=
  (dehnFillingFirstHomologyZModEquiv sphereFour_reducedH1 sphereFour_reducedH2
      (unknotLensSpaceDehnFilling p ℓ hst hℓ)).trans
    (zmodLinearEquivOfEq (preferredMeridianOrder_unknot_slopeValue p hst))

/-- `unknotLensSpaceFirstHomologyEquivZMod` sends the meridian class to `1 : ZMod p`. -/
theorem unknotLensSpaceFirstHomologyEquivZMod_meridian (p : ℕ) [NeZero p] (ℓ : Fin 2 → (ZMod p)ˣ)
    {q s t : ℤ} (hst : s * p + t * q = 1) (hℓ : (ℓ 1 : ZMod p) = -q * ℓ 0) :
    unknotLensSpaceFirstHomologyEquivZMod p ℓ hst hℓ
        ((unknotLensSpaceDehnFilling p ℓ hst hℓ).meridianHomologyMap 1) = 1 := by
  rw [unknotLensSpaceFirstHomologyEquivZMod, LinearEquiv.trans_apply,
    dehnFillingFirstHomologyZModEquiv_meridian]
  exact map_one (ZMod.ringEquivCongr (preferredMeridianOrder_unknot_slopeValue p hst))

/-- Canonical additive isomorphism identifying `H₁(LensSpace p ℓ; ℤ)` with the combinatorial curve
homology `(HeegaardRegionSystem.lensSpace p q₀ r).CurveHomology`. -/
def unknotLensSpaceFirstHomologyEquivCurveHomology (p : ℕ) [NeZero p] (ℓ : Fin 2 → (ZMod p)ˣ)
    {q s t : ℤ} (hst : s * p + t * q = 1) (hℓ : (ℓ 1 : ZMod p) = -q * ℓ 0)
    (q₀ : (ZMod p)ˣ) (r : ZMod p) :
    ((singularChains ℤ).obj (TopCat.of (LensSpace p ℓ))).homology 1 ≃+
      (HeegaardRegionSystem.lensSpace p q₀ r).CurveHomology :=
  (unknotLensSpaceFirstHomologyEquivZMod p ℓ hst hℓ).toAddEquiv.trans
    (HeegaardRegionSystem.lensSpaceCurveHomologyEquiv p q₀ r).symm

/-- `Nat.card H₁(LensSpace p ℓ; ℤ) = p` via `unknotLensSpaceDehnFilling`. -/
theorem natCard_firstHomology_unknotLensSpace (p : ℕ) [NeZero p] (ℓ : Fin 2 → (ZMod p)ˣ)
    {q s t : ℤ} (hst : s * p + t * q = 1) (hℓ : (ℓ 1 : ZMod p) = -q * ℓ 0) :
    Nat.card (((singularChains ℤ).obj (TopCat.of (LensSpace p ℓ))).homology 1) = p := by
  rw [Nat.card_congr (unknotLensSpaceFirstHomologyEquivZMod p ℓ hst hℓ).toEquiv, Nat.card_zmod]

/-- `Nat.card (HeegaardRegionSystem.lensSpace p q₀ r).CurveHomology = p`. -/
theorem natCard_curveHomology_lensSpace (p : ℕ) [NeZero p] (q₀ : (ZMod p)ˣ) (r : ZMod p) :
    Nat.card (HeegaardRegionSystem.lensSpace p q₀ r).CurveHomology = p := by
  rw [Nat.card_congr (HeegaardRegionSystem.lensSpaceCurveHomologyEquiv p q₀ r).toEquiv,
    Nat.card_zmod]

/-- Canonical bijection `(HeegaardRegionSystem.lensSpace p q₀ r).SpincQuotient ≃ ZMod p`
sending `[x_a] ↦ a`. -/
def lensSpaceSpincEquiv (p : ℕ) [NeZero p] (q₀ : (ZMod p)ˣ) (r : ZMod p) :
    (HeegaardRegionSystem.lensSpace p q₀ r).SpincQuotient ≃ ZMod p :=
  ((HeegaardRegionSystem.lensSpace p q₀ r).spincEquivCurveHomologyOfSurjective
    (HeegaardRegionSystem.lensSpaceGenerator p q₀ r 0)
    (HeegaardRegionSystem.epsilon_lensSpace_bijective _).2).trans
    (HeegaardRegionSystem.lensSpaceCurveHomologyEquiv p q₀ r).toEquiv

/-- Definitional formula for `lensSpaceSpincEquiv`. -/
theorem lensSpaceSpincEquiv_def (p : ℕ) [NeZero p] (q₀ : (ZMod p)ˣ) (r : ZMod p) :
    lensSpaceSpincEquiv p q₀ r =
      ((HeegaardRegionSystem.lensSpace p q₀ r).spincEquivCurveHomologyOfSurjective
        (HeegaardRegionSystem.lensSpaceGenerator p q₀ r 0)
        (HeegaardRegionSystem.epsilon_lensSpace_bijective _).2).trans
        (HeegaardRegionSystem.lensSpaceCurveHomologyEquiv p q₀ r).toEquiv := by
  rfl

/-- Evaluation of `lensSpaceSpincEquiv p q₀ r` on the `Spin^c` class of
`lensSpaceGenerator p q₀ r a` yields `a`. -/
@[simp]
theorem lensSpaceSpincEquiv_mk (p : ℕ) [NeZero p] (q₀ : (ZMod p)ˣ) (r a : ZMod p) :
    lensSpaceSpincEquiv p q₀ r
        ((HeegaardRegionSystem.lensSpace p q₀ r).spincMk
          (HeegaardRegionSystem.lensSpaceGenerator p q₀ r a)) = a := by
  simp [lensSpaceSpincEquiv, HeegaardRegionSystem.lensSpaceCurveHomologyEquiv_epsilon]

private theorem card_spincQuotient_lensSpace (p : ℕ) [NeZero p] (q₀ : (ZMod p)ˣ) (r : ZMod p) :
    Fintype.card (HeegaardRegionSystem.lensSpace p q₀ r).SpincQuotient = p := by
  rw [Fintype.card_congr (lensSpaceSpincEquiv p q₀ r), ZMod.card]

/-- Free transitive `ZMod p`-action on `(HeegaardRegionSystem.lensSpace p q₀ r).SpincQuotient`
transported along `lensSpaceSpincEquiv`. -/
def lensSpaceSpincVAdd (p : ℕ) [NeZero p] (q₀ : (ZMod p)ˣ) (r : ZMod p)
    (a : ZMod p) (s : (HeegaardRegionSystem.lensSpace p q₀ r).SpincQuotient) :
    (HeegaardRegionSystem.lensSpace p q₀ r).SpincQuotient :=
  (lensSpaceSpincEquiv p q₀ r).symm
    (a + lensSpaceSpincEquiv p q₀ r s)

/-- Definitional unfolding of `lensSpaceSpincVAdd`. -/
theorem lensSpaceSpincVAdd_def (p : ℕ) [NeZero p] (q₀ : (ZMod p)ˣ) (r : ZMod p) :
    lensSpaceSpincVAdd p q₀ r = fun a s ↦
      (lensSpaceSpincEquiv p q₀ r).symm
        (a + lensSpaceSpincEquiv p q₀ r s) := by
  rfl

/-- Applied evaluation of `lensSpaceSpincVAdd`. -/
@[simp]
theorem lensSpaceSpincVAdd_apply (p : ℕ) [NeZero p] (q₀ : (ZMod p)ˣ) (r : ZMod p)
    (a : ZMod p) (s : (HeegaardRegionSystem.lensSpace p q₀ r).SpincQuotient) :
    lensSpaceSpincVAdd p q₀ r a s =
      (lensSpaceSpincEquiv p q₀ r).symm
        (a + lensSpaceSpincEquiv p q₀ r s) := by
  rfl

/-- `lensSpaceSpincEquiv` intertwines `lensSpaceSpincVAdd` with addition in `ZMod p`. -/
theorem lensSpaceSpincEquiv_lensSpaceSpincVAdd (p : ℕ) [NeZero p] (q₀ : (ZMod p)ˣ) (r : ZMod p)
    (a : ZMod p) (s : (HeegaardRegionSystem.lensSpace p q₀ r).SpincQuotient) :
    lensSpaceSpincEquiv p q₀ r (lensSpaceSpincVAdd p q₀ r a s) =
      a + lensSpaceSpincEquiv p q₀ r s :=
  (lensSpaceSpincEquiv p q₀ r).apply_symm_apply _

/-- On generator classes, `lensSpaceSpincVAdd p q₀ r a` translates the generator index by `a`. -/
theorem lensSpaceSpincVAdd_mk (p : ℕ) [NeZero p] (q₀ : (ZMod p)ˣ) (r a b : ZMod p) :
    lensSpaceSpincVAdd p q₀ r a
        ((HeegaardRegionSystem.lensSpace p q₀ r).spincMk
          (HeegaardRegionSystem.lensSpaceGenerator p q₀ r b)) =
      (HeegaardRegionSystem.lensSpace p q₀ r).spincMk
        (HeegaardRegionSystem.lensSpaceGenerator p q₀ r (a + b)) := by
  apply (lensSpaceSpincEquiv p q₀ r).injective
  simp

/-- Zero acts trivially under `lensSpaceSpincVAdd`. -/
theorem lensSpaceSpincVAdd_zero (p : ℕ) [NeZero p] (q₀ : (ZMod p)ˣ) (r : ZMod p)
    (s : (HeegaardRegionSystem.lensSpace p q₀ r).SpincQuotient) :
    lensSpaceSpincVAdd p q₀ r 0 s = s := by
  apply (lensSpaceSpincEquiv p q₀ r).injective
  simp

/-- `lensSpaceSpincVAdd` is associative with respect to addition in `ZMod p`. -/
theorem lensSpaceSpincVAdd_add (p : ℕ) [NeZero p] (q₀ : (ZMod p)ˣ) (r a b : ZMod p)
    (s : (HeegaardRegionSystem.lensSpace p q₀ r).SpincQuotient) :
    lensSpaceSpincVAdd p q₀ r (a + b) s =
      lensSpaceSpincVAdd p q₀ r a (lensSpaceSpincVAdd p q₀ r b s) := by
  apply (lensSpaceSpincEquiv p q₀ r).injective
  simp [add_assoc]

/-- The `ZMod p`-action `lensSpaceSpincVAdd` is free on every `Spin^c` class. -/
theorem lensSpaceSpincVAdd_injective_left (p : ℕ) [NeZero p] (q₀ : (ZMod p)ˣ) (r : ZMod p)
    (s : (HeegaardRegionSystem.lensSpace p q₀ r).SpincQuotient) :
    Function.Injective (fun a : ZMod p ↦ lensSpaceSpincVAdd p q₀ r a s) := by
  intro a b hab
  have h := congrArg (lensSpaceSpincEquiv p q₀ r) hab
  simp only [lensSpaceSpincEquiv_lensSpaceSpincVAdd] at h
  exact add_right_cancel h

/-- An element `a : ZMod p` fixes a `Spin^c` class iff `a = 0`. -/
theorem lensSpaceSpincVAdd_eq_self_iff (p : ℕ) [NeZero p] (q₀ : (ZMod p)ˣ) (r a : ZMod p)
    (s : (HeegaardRegionSystem.lensSpace p q₀ r).SpincQuotient) :
    lensSpaceSpincVAdd p q₀ r a s = s ↔ a = 0 := by
  constructor
  · intro h
    exact lensSpaceSpincVAdd_injective_left p q₀ r s
      (h.trans (lensSpaceSpincVAdd_zero p q₀ r s).symm)
  · rintro rfl
    exact lensSpaceSpincVAdd_zero p q₀ r s

/-- The `ZMod p`-action `lensSpaceSpincVAdd` is transitive on `SpincQuotient`. -/
theorem lensSpaceSpincVAdd_surjective_left (p : ℕ) [NeZero p] (q₀ : (ZMod p)ˣ) (r : ZMod p)
    (s : (HeegaardRegionSystem.lensSpace p q₀ r).SpincQuotient) :
    Function.Surjective (fun a : ZMod p ↦ lensSpaceSpincVAdd p q₀ r a s) := by
  intro t
  refine ⟨lensSpaceSpincEquiv p q₀ r t -
      lensSpaceSpincEquiv p q₀ r s, ?_⟩
  apply (lensSpaceSpincEquiv p q₀ r).injective
  simp

/-- `SpincQuotient` is a `ZMod p`-torsor: any two `Spin^c` classes differ by a unique
`a : ZMod p`. -/
theorem existsUnique_lensSpaceSpincVAdd (p : ℕ) [NeZero p] (q₀ : (ZMod p)ˣ) (r : ZMod p)
    (s t : (HeegaardRegionSystem.lensSpace p q₀ r).SpincQuotient) :
    ∃! a : ZMod p, lensSpaceSpincVAdd p q₀ r a s = t := by
  obtain ⟨a, ha⟩ := lensSpaceSpincVAdd_surjective_left p q₀ r s t
  exact ⟨a, ha, fun b hb ↦ lensSpaceSpincVAdd_injective_left p q₀ r s (hb.trans ha.symm)⟩

/-- The `ZMod p`-orbit of a combinatorial `Spin^c` class `s` under `lensSpaceSpincVAdd`. -/
def lensSpaceSpincOrbit (p : ℕ) [NeZero p] (q₀ : (ZMod p)ˣ) (r : ZMod p)
    (s : (HeegaardRegionSystem.lensSpace p q₀ r).SpincQuotient) :
    Set (HeegaardRegionSystem.lensSpace p q₀ r).SpincQuotient :=
  Set.range (fun a : ZMod p ↦ lensSpaceSpincVAdd p q₀ r a s)

/-- Definitional unfolding of `lensSpaceSpincOrbit`. -/
theorem lensSpaceSpincOrbit_def (p : ℕ) [NeZero p] (q₀ : (ZMod p)ˣ) (r : ZMod p)
    (s : (HeegaardRegionSystem.lensSpace p q₀ r).SpincQuotient) :
    lensSpaceSpincOrbit p q₀ r s =
      Set.range (fun a : ZMod p ↦ lensSpaceSpincVAdd p q₀ r a s) := by
  rfl

/-- Membership characterization for `lensSpaceSpincOrbit`. -/
theorem mem_lensSpaceSpincOrbit_iff (p : ℕ) [NeZero p] (q₀ : (ZMod p)ˣ) (r : ZMod p)
    (s t : (HeegaardRegionSystem.lensSpace p q₀ r).SpincQuotient) :
    t ∈ lensSpaceSpincOrbit p q₀ r s ↔ ∃ a : ZMod p, lensSpaceSpincVAdd p q₀ r a s = t := by
  rfl

/-- Every `Spin^c` orbit under `lensSpaceSpincVAdd` is the entire type `Set.univ`. -/
@[simp]
theorem lensSpaceSpincOrbit_eq_univ (p : ℕ) [NeZero p] (q₀ : (ZMod p)ˣ) (r : ZMod p)
    (s : (HeegaardRegionSystem.lensSpace p q₀ r).SpincQuotient) :
    lensSpaceSpincOrbit p q₀ r s = Set.univ :=
  Set.range_eq_univ.mpr (lensSpaceSpincVAdd_surjective_left p q₀ r s)

/-- Every `Spin^c` orbit has cardinality `p`. -/
theorem natCard_lensSpaceSpincOrbit (p : ℕ) [NeZero p] (q₀ : (ZMod p)ˣ) (r : ZMod p)
    (s : (HeegaardRegionSystem.lensSpace p q₀ r).SpincQuotient) :
    Nat.card (lensSpaceSpincOrbit p q₀ r s) = p := by
  rw [lensSpaceSpincOrbit_eq_univ, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
    card_spincQuotient_lensSpace]

/-- On `unknotLensSpaceDehnFilling p ℓ hst hℓ`, every combinatorial `Spin^c` orbit of
`lensSpace p q₀ r` has cardinality `p`, matching `Nat.card H₁(LensSpace p ℓ; ℤ) = p` and
`Nat.card CurveHomology = p`. -/
theorem natCard_lensSpaceSpincOrbit_eq_natCard_firstHomology (p : ℕ) [NeZero p]
    (ℓ : Fin 2 → (ZMod p)ˣ) {q s t : ℤ} (hst : s * p + t * q = 1)
    (hℓ : (ℓ 1 : ZMod p) = -q * ℓ 0) (q₀ : (ZMod p)ˣ) (r : ZMod p)
    (σ : (HeegaardRegionSystem.lensSpace p q₀ r).SpincQuotient) :
    Nat.card (lensSpaceSpincOrbit p q₀ r σ) = p ∧
    Nat.card (((singularChains ℤ).obj (TopCat.of (LensSpace p ℓ))).homology 1) = p ∧
    Nat.card (HeegaardRegionSystem.lensSpace p q₀ r).CurveHomology = p ∧
    Nat.card (lensSpaceSpincOrbit p q₀ r σ) =
      Nat.card (((singularChains ℤ).obj (TopCat.of (LensSpace p ℓ))).homology 1) := by
  have h1 := natCard_lensSpaceSpincOrbit p q₀ r σ
  have h2 := natCard_firstHomology_unknotLensSpace p ℓ hst hℓ
  have h3 := natCard_curveHomology_lensSpace p q₀ r
  exact ⟨h1, h2, h3, h1.trans h2.symm⟩

end LensSpaceBridgeAndSpincOrbits

/-! ### 6. Concrete witnesses: `p = 3` (`q = 1`), `p = 1` (`S³`), and `p = 0` (`S¹ × S²`) -/

section ConcreteWitnesses

private theorem card_spincQuotient_circleTimesSphere_zero :
    Fintype.card (HeegaardRegionSystem.circleTimesSphere 0).SpincQuotient = 1 := by
  refine Fintype.card_eq_one_iff.mpr
    ⟨(HeegaardRegionSystem.circleTimesSphere 0).spincMk
      (HeegaardRegionSystem.circleTimesSphereGenerator 0 0), fun s ↦ ?_⟩
  obtain ⟨y, rfl⟩ := (HeegaardRegionSystem.circleTimesSphere 0).spincMk_surjective s
  rw [← HeegaardRegionSystem.circleTimesSphereGenerator_snd_zero 0 y]
  generalize (y.2 0 : Fin 2) = a
  by_cases ha : a = 0
  · subst ha; rfl
  · rw [Fin.eq_one_of_ne_zero a ha]
    exact (HeegaardRegionSystem.spincMk_eq_iff.mpr
      (HeegaardRegionSystem.sameSpinc_iff_exists_isDomainBetween.mpr
        ⟨Pi.single 1 1,
          HeegaardRegionSystem.isDomainBetween_circleTimesSphere_single_one 0⟩)).symm

/-- Concrete `p = 3, q = 1` witness: `(3, 1)`-surgery on the unknot yields `LensSpace 3 ![1, -1]`
with `Nat.card H₁ = 3`, matching the `3` pairwise distinct `Spin^c` torsion classes of
`lensSpace 3 1 0` forming a single order-`3` orbit under `lensSpaceSpincVAdd`. -/
theorem lensSpace_three_one_spinc_witness :
    let ℓ : Fin 2 → (ZMod 3)ˣ := ![1, -1]
    let s₀ := (HeegaardRegionSystem.lensSpace 3 1 0).spincMk
      (HeegaardRegionSystem.lensSpaceGenerator 3 1 0 0)
    let s₁ := (HeegaardRegionSystem.lensSpace 3 1 0).spincMk
      (HeegaardRegionSystem.lensSpaceGenerator 3 1 0 1)
    let s₂ := (HeegaardRegionSystem.lensSpace 3 1 0).spincMk
      (HeegaardRegionSystem.lensSpaceGenerator 3 1 0 2)
    Nat.card (((singularChains ℤ).obj (TopCat.of (LensSpace 3 ℓ))).homology 1) = 3 ∧
    Fintype.card (HeegaardRegionSystem.lensSpace 3 1 0).SpincQuotient = 3 ∧
    s₀ ≠ s₁ ∧ s₁ ≠ s₂ ∧ s₀ ≠ s₂ ∧
    lensSpaceSpincVAdd 3 1 0 1 s₀ = s₁ ∧
    lensSpaceSpincVAdd 3 1 0 1 s₁ = s₂ ∧
    lensSpaceSpincVAdd 3 1 0 1 s₂ = s₀ ∧
    lensSpaceSpincOrbit 3 1 0 s₀ = Set.univ ∧
    Nat.card (lensSpaceSpincOrbit 3 1 0 s₀) = 3 := by
  have hst : (0 : ℤ) * (3 : ℕ) + (1 : ℤ) * (1 : ℤ) = 1 := by norm_num
  have hℓ : ((![1, -1] : Fin 2 → (ZMod 3)ˣ) 1 : ZMod 3) =
      -(1 : ℤ) * ((![1, -1] : Fin 2 → (ZMod 3)ˣ) 0 : ZMod 3) := by
    simp
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  have h02 : (0 : ZMod 3) ≠ 2 := by decide
  have h10 : (1 : ZMod 3) + 0 = 1 := by decide
  have h11 : (1 : ZMod 3) + 1 = 2 := by decide
  have h12' : (1 : ZMod 3) + 2 = 0 := by decide
  refine ⟨natCard_firstHomology_unknotLensSpace 3 ![1, -1] hst hℓ,
    card_spincQuotient_lensSpace 3 1 0,
    ?_, ?_, ?_, ?_, ?_, ?_,
    lensSpaceSpincOrbit_eq_univ 3 1 0 _,
    natCard_lensSpaceSpincOrbit 3 1 0 _⟩
  · intro h
    exact h01 (by simpa using congrArg (lensSpaceSpincEquiv 3 1 0) h)
  · intro h
    exact h12 (by simpa using congrArg (lensSpaceSpincEquiv 3 1 0) h)
  · intro h
    exact h02 (by simpa using congrArg (lensSpaceSpincEquiv 3 1 0) h)
  · rw [lensSpaceSpincVAdd_mk, h10]
  · rw [lensSpaceSpincVAdd_mk, h11]
  · rw [lensSpaceSpincVAdd_mk, h12']

/-- Concrete `p = 1` (`S³`) witness: `1 / 0`-surgery on the unknot (`LensSpace 1 ![1, 1]`) and
`unknotInvIntDehnFilling 0` (`S³`) both have trivial `H₁` of cardinality `1`, matching the unique
`Spin^c` class and trivial curve homology of `lensSpace 1 1 0`. -/
theorem lensSpace_one_sphere_witness :
    Subsingleton (((singularChains ℤ).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))).homology 1) ∧
    Nat.card (((singularChains ℤ).obj
      (TopCat.of (LensSpace 1 (![1, 1] : Fin 2 → (ZMod 1)ˣ)))).homology 1) = 1 ∧
    Fintype.card (HeegaardRegionSystem.lensSpace 1 1 0).SpincQuotient = 1 ∧
    Nat.card (HeegaardRegionSystem.lensSpace 1 1 0).CurveHomology = 1 := by
  have hst : (1 : ℤ) * (1 : ℕ) + (0 : ℤ) * (0 : ℤ) = 1 := by norm_num
  have hℓ : ((![1, 1] : Fin 2 → (ZMod 1)ˣ) 1 : ZMod 1) =
      -(0 : ℤ) * ((![1, 1] : Fin 2 → (ZMod 1)ˣ) 0 : ZMod 1) :=
    Subsingleton.elim _ _
  exact ⟨subsingleton_firstHomology_unknotInvIntDehnFilling 0,
    natCard_firstHomology_unknotLensSpace 1 ![1, 1] hst hℓ,
    card_spincQuotient_lensSpace 1 1 0,
    natCard_curveHomology_lensSpace 1 1 0⟩

/-- Concrete `p = 0` (`S¹ × S²`) witness: `0`-surgery on the unknot (`unknotZeroDehnFilling`)
has preferred meridian order `0` and infinite first homology `H₁(S¹ × S²; ℤ) ≃ₗ[ℤ] ℤ`
(`Nat.card = 0`), whereas the genus-one diagram `circleTimesSphere 0` has a single
generator-inhabited `Spin^c` class (`Fintype.card = 1`) and nontrivial periodic domains. -/
theorem unknotZeroSurgery_vs_circleTimesSphere_zero_witness :
    isSolidTorusNeighborhood_unknotSolidTorus.preferredMeridianOrder
        sphereFour_reducedH1 sphereFour_reducedH2
        isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.longitude = 0 ∧
    Nonempty (((singularChains ℤ).obj
        (TopCat.of (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).homology 1 ≃ₗ[ℤ] ℤ) ∧
    Infinite (((singularChains ℤ).obj
        (TopCat.of (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).homology 1) ∧
    Nat.card (((singularChains ℤ).obj
        (TopCat.of (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).homology 1) = 0 ∧
    Fintype.card (HeegaardRegionSystem.circleTimesSphere 0).SpincQuotient = 1 ∧
    (HeegaardRegionSystem.circleTimesSphere 0).periodicDomains ≠ ⊥ := by
  have hord : isSolidTorusNeighborhood_unknotSolidTorus.preferredMeridianOrder
      sphereFour_reducedH1 sphereFour_reducedH2
      isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.longitude = 0 := by
    rw [← preferredFramedBoundaryTorus_unknotSolidTorus_longitude
        sphereFour_reducedH1 sphereFour_reducedH2]
    exact isSolidTorusNeighborhood_unknotSolidTorus.preferredMeridianOrder_preferred_longitude
      sphereFour_reducedH1 sphereFour_reducedH2
  have hlin := nonempty_firstHomology_unknotZeroDehnFilling_linearEquiv_int
  have hinf : Infinite (((singularChains ℤ).obj
      (TopCat.of (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).homology 1) := by
    rcases hlin with ⟨e⟩
    exact e.toEquiv.symm.infinite_iff.1 inferInstance
  have hcard : Nat.card (((singularChains ℤ).obj
      (TopCat.of (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).homology 1) = 0 :=
    Nat.card_eq_zero_of_infinite
  have hper : (HeegaardRegionSystem.circleTimesSphere 0).periodicDomains ≠ ⊥ := by
    rw [HeegaardRegionSystem.periodicDomains_circleTimesSphere_zero]
    intro hbot
    let v : Fin 3 → ℤ := Pi.single 1 1 - Pi.single 2 1
    have hmem : v ∈ AddSubgroup.zmultiples v := AddSubgroup.mem_zmultiples v
    rw [hbot, AddSubgroup.mem_bot] at hmem
    have h1 := congrFun hmem 1
    simp [v] at h1
  exact ⟨hord, hlin, hinf, hcard,
    card_spincQuotient_circleTimesSphere_zero, hper⟩

end ConcreteWitnesses

end LowDimTopology.LensHeegaardSplittingInterop

end
