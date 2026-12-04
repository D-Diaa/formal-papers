/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Action

import TauCeti.Geometry.Manifold.Riemannian.GeometricStructure.Basic
import TauCeti.Topology.Homotopy.Covering

/-!
# Two-Dimensional Hyperbolic Geometric Structures

This module defines two-dimensional hyperbolic geometric structures on topological spaces as orbit
quotients `ℍ² / Γ` of `TauCeti.UpperHalfSpace ℝ` under free, properly discontinuous subgroups of
Riemannian isometries, proves that `TauCeti.UpperHalfSpace ℝ` itself carries such a structure, and
deduces local path connectedness under standard Lean axioms.

## Main definitions

* `PaperLib.LowDimTopology.HasGeometricStructure2DHyperbolic`: predicate asserting that a
  topological space `S` is homeomorphic to `ℍ² / Γ` for a subgroup
  `Γ ≤ TauCeti.Isom 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (TauCeti.UpperHalfSpace ℝ)` acting freely and
  properly discontinuously on `TauCeti.UpperHalfSpace ℝ`.

## Main results

* `PaperLib.LowDimTopology.hasGeometricStructure2DHyperbolic_def`: definitional equivalence for
  `HasGeometricStructure2DHyperbolic`.
* `PaperLib.LowDimTopology.hasGeometricStructure2DHyperbolic_upperHalfSpace`: the model hyperbolic
  plane `TauCeti.UpperHalfSpace ℝ` carries a two-dimensional hyperbolic geometric structure.
* `PaperLib.LowDimTopology.HasGeometricStructure2DHyperbolic.locallyPathConnectedSpace`: any
  topological space carrying a two-dimensional hyperbolic geometric structure is locally path
  connected.

## References

* P. Scott, *The geometries of 3-manifolds*, Bull. London Math. Soc. 15 (1983), 401–487,
  doi:10.1112/blms/15.5.401.
* W. P. Thurston, *Three-Dimensional Geometry and Topology*, Vol. 1, Princeton Math. Ser. 35,
  Princeton Univ. Press (1997), ISBN 0-691-08304-5.
-/

public section

noncomputable section

open scoped Manifold

namespace PaperLib

namespace LowDimTopology

/-- A topological space `S` carries a two-dimensional hyperbolic geometric structure if it is
homeomorphic to `ℍ² / Γ` for a subgroup `Γ ≤ Isom (UpperHalfSpace ℝ)` acting freely and
properly discontinuously on `TauCeti.UpperHalfSpace ℝ`. -/
def HasGeometricStructure2DHyperbolic (S : Type*) [TopologicalSpace S] : Prop :=
  ∃ Γ : Subgroup (TauCeti.Isom 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (TauCeti.UpperHalfSpace ℝ)),
    ProperlyDiscontinuousSMul Γ (TauCeti.UpperHalfSpace ℝ) ∧
      IsCancelSMul Γ (TauCeti.UpperHalfSpace ℝ) ∧
      Nonempty (S ≃ₜ MulAction.orbitRel.Quotient Γ (TauCeti.UpperHalfSpace ℝ))

/-- Definitional characterization of `HasGeometricStructure2DHyperbolic`. -/
theorem hasGeometricStructure2DHyperbolic_def (S : Type*) [TopologicalSpace S] :
    HasGeometricStructure2DHyperbolic S ↔
      ∃ Γ : Subgroup (TauCeti.Isom 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (TauCeti.UpperHalfSpace ℝ)),
        ProperlyDiscontinuousSMul Γ (TauCeti.UpperHalfSpace ℝ) ∧
          IsCancelSMul Γ (TauCeti.UpperHalfSpace ℝ) ∧
          Nonempty (S ≃ₜ MulAction.orbitRel.Quotient Γ (TauCeti.UpperHalfSpace ℝ)) :=
  Iff.rfl

/-- The hyperbolic plane `TauCeti.UpperHalfSpace ℝ` has a 2D hyperbolic geometric structure. -/
@[simp]
theorem hasGeometricStructure2DHyperbolic_upperHalfSpace :
    HasGeometricStructure2DHyperbolic (TauCeti.UpperHalfSpace ℝ) := by
  refine ⟨⊥, inferInstance, ?_, ⟨?_⟩⟩
  · exact isCancelSMul_iff_eq_one_of_smul_eq.2 fun γ _ _ ↦ Subsingleton.elim γ 1
  · exact
      { toFun := Quotient.mk _
        invFun := Quotient.lift id fun x y hxy ↦ by
          obtain ⟨γ, rfl⟩ := hxy
          have hγ : γ = 1 := Subsingleton.elim γ 1
          subst hγ
          exact one_smul _ y
        left_inv _ := rfl
        right_inv q := Quotient.inductionOn' q fun _ ↦ rfl
        continuous_toFun := continuous_quotient_mk'
        continuous_invFun := continuous_id.quotient_lift _ }

/-- Any space carrying a 2D hyperbolic geometric structure is locally path connected. -/
theorem HasGeometricStructure2DHyperbolic.locallyPathConnectedSpace {S : Type*}
    [TopologicalSpace S] (h : HasGeometricStructure2DHyperbolic S) :
    LocallyPathConnectedSpace S := by
  obtain ⟨Γ, hΓ, hfree, ⟨e⟩⟩ := h
  have : LocallyCompactSpace (TauCeti.UpperHalfSpace ℝ) :=
    ChartedSpace.locallyCompactSpace (WithLp 2 (ℝ × ℝ)) _
  have : LocallyPathConnectedSpace (TauCeti.UpperHalfSpace ℝ) :=
    ChartedSpace.locallyPathConnectedSpace (WithLp 2 (ℝ × ℝ)) _
  have hcov :
      IsQuotientCoveringMap
        (Quotient.mk (MulAction.orbitRel Γ (TauCeti.UpperHalfSpace ℝ))) Γ :=
    isQuotientMap_quotient_mk'.isQuotientCoveringMap_of_properlyDiscontinuousSMul
      (fun {x y} ↦ Quotient.eq)
  have hloc : LocallyPathConnectedSpace
      (MulAction.orbitRel.Quotient Γ (TauCeti.UpperHalfSpace ℝ)) :=
    hcov.toIsQuotientMap.locallyPathConnectedSpace
  exact e.symm.isQuotientMap.locallyPathConnectedSpace

end LowDimTopology

end PaperLib

end
