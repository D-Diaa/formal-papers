/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import PaperLib.Topology.JordanCurve.Enclosure
public import TauCeti.Topology.JordanCurve.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.LevelSetSeparation
import PaperLib.Topology.Circle.Classification
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Module.Ball.Exterior
import TauCeti.Topology.ConnectedComponents

/-!
# Jordan Curve Theorem for Compact Connected Embedded One-Manifolds and Planar Level Sets

This module develops the Jordan curve separation theorem for compact connected `1`-dimensional
`C^r` embedded submanifolds (`r : ℕ∞ω`, in particular `C^2`) of `2`-dimensional real normed
spaces, together with its specialization to Euclidean `ℝ^2`, `ℂ`, and connected components of
compact regular scalar level sets.

## Main definitions

- `PaperLib.Manifold.jordanInterior`: the bounded interior `TauCeti.filledHull Γ \ Γ` of a
  subset `Γ ⊆ E` in a topological bornological space.
- `PaperLib.Manifold.jordanExterior`: the exterior `(TauCeti.filledHull Γ)ᶜ` of a subset `Γ ⊆ E`.
- `PaperLib.Manifold.connectedComponentsEquivComplLinearEquiv`: the canonical bijection between
  connected components of `Γᶜ` and `(Ψ '' Γ)ᶜ` induced by a linear isomorphism `Ψ : E ≃ₗ[ℝ] F`
  between finite-dimensional real normed spaces.

## Main results

- `PaperLib.Manifold.isBounded_image_linearEquiv`,
  `PaperLib.Manifold.image_connectedComponentIn_compl_linearEquiv`,
  `PaperLib.Manifold.image_filledHull_linearEquiv`,
  `PaperLib.Manifold.image_jordanInterior_linearEquiv`,
  `PaperLib.Manifold.image_jordanExterior_linearEquiv`: transfer of boundedness, complementary
  connected components, filled hulls, Jordan interiors, and Jordan exteriors under linear
  isomorphisms of finite-dimensional real normed spaces.
- `PaperLib.Manifold.nonempty_homeomorph_circle_of_isEmbeddedSubmanifold`,
  `PaperLib.Manifold.isJordanCurve_of_isEmbeddedSubmanifold`,
  `PaperLib.Manifold.isJordanCurve_image_linearEquiv_of_isEmbeddedSubmanifold`: every nonempty
  compact connected `1`-dimensional `C^r` embedded submanifold `Γ` of a real normed space is
  homeomorphic to `Circle` (hence a Jordan curve), and its image in `ℂ` under any real linear
  isomorphism is a planar Jordan curve.
- `PaperLib.Manifold.eq_of_isOpen_isBounded_frontier_eq`,
  `PaperLib.Manifold.eq_pair_of_compl_partition`: uniqueness of the bounded open interior and of
  the bounded/unbounded complementary decomposition.
- `PaperLib.Manifold.jordanCurve_separation_of_isEmbeddedSubmanifold`:
  every nonempty compact connected `1`-dimensional `C^r` embedded submanifold `Γ` of a
  `2`-dimensional real normed space separates `E` into exactly two nonempty connected open
  components—the bounded simply connected interior `jordanInterior Γ` and the unbounded exterior
  `jordanExterior Γ`—each having `Γ` as its topological boundary.
- `PaperLib.Manifold.jordanCurve_c2_euclidean`,
  `PaperLib.Manifold.isJordanCurve_c2_complex`: specializations to `C^2` curves in
  `EuclideanSpace ℝ (Fin 2)` and `ℂ`.
- `PaperLib.Manifold.jordanCurve_regular_levelSet_component`,
  `PaperLib.Manifold.exists_isolating_nbhd_jordanInterior_levelSet`,
  `PaperLib.Manifold.exists_fderiv_eq_zero_in_jordanInterior_levelSet`,
  `PaperLib.Manifold.jordanCurve_c2_levelSet_component_euclidean`: Jordan separation,
  two-sheeted-cover isolating co-orientation, and interior critical-point existence for compact
  connected components of regular scalar level sets.
- `PaperLib.Manifold.unitCircle_jordanSeparation`,
  `PaperLib.Manifold.empty_isEmbeddedSubmanifold_compl_connected`,
  `PaperLib.Manifold.concentricCircles_isEmbeddedSubmanifold_compl_three_components`,
  `PaperLib.Manifold.coordAxis_isEmbeddedSubmanifold_compl_unbounded_components`,
  `PaperLib.Manifold.singleton_zero_isEmbeddedSubmanifold_compl_connected`: concrete positive
  witness and hypothesis sharpness counterexamples in `EuclideanSpace ℝ (Fin 2)`.

## References

- C. Jordan, *Cours d'analyse de l'École Polytechnique*, Vol. 1, Gauthier-Villars, Paris, 1893.
- J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2012, doi:10.1007/978-1-4419-9982-5.
- M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  doi:10.1007/978-1-4684-9449-5.
- D. Gale, *The Classification of 1-Manifolds: A Take-Home Exam*, Amer. Math. Monthly **94**
  (1987), 170–175, doi:10.1080/00029890.1987.12000613.
- E. L. Lima, *The Jordan-Brouwer Separation Theorem for Smooth Hypersurfaces*, Amer. Math.
  Monthly **95** (1988), 39–42, doi:10.1080/00029890.1988.11971963.
- All results are proved unconditionally under standard Lean axioms.
-/

public section

open Bornology Filter Function Manifold Module Set Topology
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace PaperLib.Manifold

/-! ### 1. Filled Hull, Interior, Exterior, and Linear Equivalence Transfer -/

section InteriorExterior

variable {E : Type*} [TopologicalSpace E] [Bornology E]

/-- The **Jordan interior** `jordanInterior Γ := TauCeti.filledHull Γ \ Γ` of a subset `Γ ⊆ E`,
consisting of all points outside `Γ` whose connected component in `E \ Γ` is bounded. -/
@[expose] noncomputable def jordanInterior (Γ : Set E) : Set E :=
  TauCeti.filledHull Γ \ Γ

/-- Explicit unfolding of `PaperLib.Manifold.jordanInterior`. -/
theorem jordanInterior_def (Γ : Set E) : jordanInterior Γ = TauCeti.filledHull Γ \ Γ := rfl

/-- Membership characterization for `PaperLib.Manifold.jordanInterior`. -/
theorem mem_jordanInterior_iff {Γ : Set E} {x : E} :
    x ∈ jordanInterior Γ ↔ x ∈ TauCeti.filledHull Γ ∧ x ∉ Γ :=
  Iff.rfl

/-- The **Jordan exterior** `jordanExterior Γ := (TauCeti.filledHull Γ)ᶜ` of a subset `Γ ⊆ E`,
consisting of all points whose connected component in `E \ Γ` is unbounded. -/
@[expose] noncomputable def jordanExterior (Γ : Set E) : Set E :=
  (TauCeti.filledHull Γ)ᶜ

/-- Explicit unfolding of `PaperLib.Manifold.jordanExterior`. -/
theorem jordanExterior_def (Γ : Set E) : jordanExterior Γ = (TauCeti.filledHull Γ)ᶜ := rfl

/-- Membership characterization for `PaperLib.Manifold.jordanExterior`. -/
@[simp]
theorem mem_jordanExterior_iff {Γ : Set E} {x : E} :
    x ∈ jordanExterior Γ ↔ x ∉ TauCeti.filledHull Γ :=
  Iff.rfl

/-- Every point of `jordanInterior Γ` belongs to `TauCeti.filledHull Γ`. -/
theorem jordanInterior_subset_filledHull (Γ : Set E) :
    jordanInterior Γ ⊆ TauCeti.filledHull Γ :=
  sdiff_subset

/-- The Jordan interior `jordanInterior Γ` is disjoint from `Γ`. -/
theorem disjoint_jordanInterior_self (Γ : Set E) : Disjoint (jordanInterior Γ) Γ :=
  disjoint_sdiff_self_left

/-- Every point of `jordanExterior Γ` lies in `Γᶜ`. -/
theorem jordanExterior_subset_compl (Γ : Set E) : jordanExterior Γ ⊆ Γᶜ :=
  compl_subset_compl.mpr TauCeti.subset_filledHull

/-- `Γ` is disjoint from `jordanExterior Γ`. -/
theorem disjoint_self_jordanExterior (Γ : Set E) : Disjoint Γ (jordanExterior Γ) :=
  disjoint_compl_right.mono_left TauCeti.subset_filledHull

/-- `jordanInterior Γ` and `jordanExterior Γ` are disjoint. -/
theorem disjoint_jordanInterior_jordanExterior (Γ : Set E) :
    Disjoint (jordanInterior Γ) (jordanExterior Γ) :=
  disjoint_compl_right.mono_left sdiff_subset

/-- `jordanInterior Γ ∪ Γ = TauCeti.filledHull Γ`. -/
theorem jordanInterior_union_self (Γ : Set E) :
    jordanInterior Γ ∪ Γ = TauCeti.filledHull Γ :=
  sdiff_union_of_subset TauCeti.subset_filledHull

/-- `Γ ∪ jordanExterior Γ = (jordanInterior Γ)ᶜ`. -/
theorem self_union_jordanExterior (Γ : Set E) :
    Γ ∪ jordanExterior Γ = (jordanInterior Γ)ᶜ := by
  rw [jordanInterior_def, jordanExterior_def, sdiff_eq, compl_inter, compl_compl, union_comm]

/-- `jordanInterior Γ ∪ jordanExterior Γ = Γᶜ`. -/
theorem jordanInterior_union_jordanExterior (Γ : Set E) :
    jordanInterior Γ ∪ jordanExterior Γ = Γᶜ := by
  ext x
  simp only [mem_union, mem_jordanInterior_iff, mem_jordanExterior_iff, mem_compl_iff]
  constructor
  · rintro (⟨_, hx⟩ | hx)
    · exact hx
    · exact fun hxΓ ↦ hx (TauCeti.subset_filledHull hxΓ)
  · intro hx
    by_cases hfx : x ∈ TauCeti.filledHull Γ
    · exact Or.inl ⟨hfx, hx⟩
    · exact Or.inr hfx

/-- `jordanInterior Γ ∪ Γ ∪ jordanExterior Γ = Set.univ`. -/
theorem jordanInterior_union_self_union_jordanExterior (Γ : Set E) :
    jordanInterior Γ ∪ Γ ∪ jordanExterior Γ = Set.univ := by
  rw [jordanInterior_union_self, jordanExterior_def, union_compl_self]

/-- On `ℂ`, `jordanInterior` coincides with `TauCeti.jordanInside`. -/
@[simp]
theorem jordanInterior_complex_eq_jordanInside (C : Set ℂ) :
    jordanInterior C = TauCeti.jordanInside C := by
  ext z
  simp only [mem_jordanInterior_iff, TauCeti.mem_jordanInside_iff]

/-- On `ℂ`, `jordanExterior` coincides with `TauCeti.jordanOutside`. -/
@[simp]
theorem jordanExterior_complex_eq_jordanOutside (C : Set ℂ) :
    jordanExterior C = TauCeti.jordanOutside C := by
  ext z
  simp only [mem_jordanExterior_iff, TauCeti.mem_jordanOutside_iff]

end InteriorExterior

section LinearTransfer

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Homeomorphism induced by a real linear isomorphism from a finite-dimensional real normed
space to a real normed space. -/
@[expose] noncomputable def homeomorphOfLinearEquiv (Ψ : E ≃ₗ[ℝ] F) : E ≃ₜ F :=
  Ψ.toContinuousLinearEquiv.toHomeomorph

/-- Forward evaluation of `PaperLib.Manifold.homeomorphOfLinearEquiv`. -/
@[simp]
theorem homeomorphOfLinearEquiv_apply (Ψ : E ≃ₗ[ℝ] F) (x : E) :
    homeomorphOfLinearEquiv Ψ x = Ψ x :=
  rfl

/-- Inverse evaluation of `PaperLib.Manifold.homeomorphOfLinearEquiv`. -/
@[simp]
theorem homeomorphOfLinearEquiv_symm_apply (Ψ : E ≃ₗ[ℝ] F) (y : F) :
    (homeomorphOfLinearEquiv Ψ).symm y = Ψ.symm y :=
  rfl

/-- A real linear isomorphism between finite-dimensional real normed spaces preserves and reflects
boundedness of subsets. -/
theorem isBounded_image_linearEquiv [FiniteDimensional ℝ F] (Ψ : E ≃ₗ[ℝ] F) (A : Set E) :
    Bornology.IsBounded (Ψ '' A) ↔ Bornology.IsBounded A :=
  TauCeti.isBounded_image_homeomorph_of_properSpace (homeomorphOfLinearEquiv Ψ)

/-- Restriction of a linear isomorphism `Ψ : E ≃ₗ[ℝ] F` to a homeomorphism
`↥(Γᶜ) ≃ₜ ↥((Ψ '' Γ)ᶜ)`. -/
noncomputable def complHomeomorphOfLinearEquiv (Ψ : E ≃ₗ[ℝ] F) (Γ : Set E) :
    ↥(Γᶜ) ≃ₜ ↥((Ψ '' Γ)ᶜ) where
  toFun x := ⟨homeomorphOfLinearEquiv Ψ x.1, fun ⟨_w, hwΓ, hwe⟩ ↦
    x.2 (Ψ.injective hwe ▸ hwΓ)⟩
  invFun y := ⟨(homeomorphOfLinearEquiv Ψ).symm y.1, fun hx ↦
    y.2 ⟨(homeomorphOfLinearEquiv Ψ).symm y.1, hx,
      (homeomorphOfLinearEquiv Ψ).apply_symm_apply y.1⟩⟩
  left_inv x := Subtype.ext ((homeomorphOfLinearEquiv Ψ).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((homeomorphOfLinearEquiv Ψ).apply_symm_apply y.1)
  continuous_toFun :=
    ((homeomorphOfLinearEquiv Ψ).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((homeomorphOfLinearEquiv Ψ).symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- A real linear isomorphism `Ψ : E ≃ₗ[ℝ] F` maps the connected component of `x` in `Γᶜ` onto
the connected component of `Ψ x` in `(Ψ '' Γ)ᶜ`. -/
theorem image_connectedComponentIn_compl_linearEquiv (Ψ : E ≃ₗ[ℝ] F) (Γ : Set E) (x : E) :
    Ψ '' connectedComponentIn Γᶜ x = connectedComponentIn (Ψ '' Γ)ᶜ (Ψ x) := by
  let e := homeomorphOfLinearEquiv Ψ
  change e '' connectedComponentIn Γᶜ x = connectedComponentIn (e '' Γ)ᶜ (e x)
  by_cases hx : x ∈ Γᶜ
  · rw [← Set.image_compl_eq e.bijective, e.image_connectedComponentIn hx]
  · have hex : e x ∉ (e '' Γ)ᶜ := by
      rw [mem_compl_iff, not_not, e.injective.mem_set_image]
      exact not_not.mp hx
    rw [connectedComponentIn_eq_empty hx, connectedComponentIn_eq_empty hex, image_empty]

private noncomputable def connectedComponentsMap {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    ConnectedComponents X → ConnectedComponents Y :=
  Quotient.map' f fun _ _ hxy ↦
    connectedComponent_eq_iff_mem.mpr
      (f.continuous.image_connectedComponent_subset _ ⟨_, hxy ▸ mem_connectedComponent, rfl⟩)

private theorem connectedComponentsMap_mk {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (x : X) :
    connectedComponentsMap f (ConnectedComponents.mk x) = ConnectedComponents.mk (f x) := by
  rfl

/-- Bijection between connected components of `Γᶜ` and `(Ψ '' Γ)ᶜ` induced by a linear
isomorphism `Ψ : E ≃ₗ[ℝ] F`. -/
noncomputable def connectedComponentsEquivComplLinearEquiv (Ψ : E ≃ₗ[ℝ] F) (Γ : Set E) :
    ConnectedComponents ↥(Γᶜ) ≃ ConnectedComponents ↥((Ψ '' Γ)ᶜ) :=
  let h := complHomeomorphOfLinearEquiv Ψ Γ
  { toFun := connectedComponentsMap ⟨h, h.continuous⟩
    invFun := connectedComponentsMap ⟨h.symm, h.symm.continuous⟩
    left_inv := fun c ↦ by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      rw [connectedComponentsMap_mk, connectedComponentsMap_mk]
      exact congrArg ConnectedComponents.mk (h.symm_apply_apply x)
    right_inv := fun c ↦ by
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
      rw [connectedComponentsMap_mk, connectedComponentsMap_mk]
      exact congrArg ConnectedComponents.mk (h.apply_symm_apply y) }

/-- A real linear isomorphism `Ψ : E ≃ₗ[ℝ] F` preserves the cardinality of the set of connected
components of the complement of `Γ`. -/
theorem natCard_connectedComponents_compl_linearEquiv (Ψ : E ≃ₗ[ℝ] F) (Γ : Set E) :
    Nat.card (ConnectedComponents ↥((Ψ '' Γ)ᶜ)) = Nat.card (ConnectedComponents ↥(Γᶜ)) :=
  Nat.card_congr (connectedComponentsEquivComplLinearEquiv Ψ Γ).symm

/-- A real linear isomorphism `Ψ : E ≃ₗ[ℝ] F` commutes with `TauCeti.filledHull`. -/
theorem image_filledHull_linearEquiv [FiniteDimensional ℝ F] (Ψ : E ≃ₗ[ℝ] F) (Γ : Set E) :
    Ψ '' TauCeti.filledHull Γ = TauCeti.filledHull (Ψ '' Γ) :=
  TauCeti.image_filledHull_homeomorph_of_properSpace (homeomorphOfLinearEquiv Ψ) Γ

/-- A real linear isomorphism `Ψ : E ≃ₗ[ℝ] F` commutes with
`PaperLib.Manifold.jordanInterior`. -/
theorem image_jordanInterior_linearEquiv [FiniteDimensional ℝ F] (Ψ : E ≃ₗ[ℝ] F) (Γ : Set E) :
    Ψ '' jordanInterior Γ = jordanInterior (Ψ '' Γ) := by
  rw [jordanInterior_def, jordanInterior_def, image_sdiff Ψ.injective,
    image_filledHull_linearEquiv]

/-- A real linear isomorphism `Ψ : E ≃ₗ[ℝ] F` commutes with
`PaperLib.Manifold.jordanExterior`. -/
theorem image_jordanExterior_linearEquiv [FiniteDimensional ℝ F] (Ψ : E ≃ₗ[ℝ] F) (Γ : Set E) :
    Ψ '' jordanExterior Γ = jordanExterior (Ψ '' Γ) := by
  rw [jordanExterior_def, jordanExterior_def, Set.image_compl_eq Ψ.bijective,
    image_filledHull_linearEquiv]

end LinearTransfer

/-! ### 2. Jordan Curve Theorem for Compact Connected Embedded One-Manifolds -/

section CircleHomeomorphism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every nonempty compact connected `1`-dimensional `C^r` embedded submanifold `Γ` of a
real normed space `E` is homeomorphic (in its subspace topology) to `Circle`. -/
theorem nonempty_homeomorph_circle_of_isEmbeddedSubmanifold
    {r : ℕ∞ω} {Γ : Set E} (hΓc : IsCompact Γ) (hΓconn : IsConnected Γ)
    (hΓsub : IsEmbeddedSubmanifold 𝓘(ℝ, E) r 1 Γ) :
    Nonempty (↥Γ ≃ₜ Circle) := by
  obtain ⟨C, _, _⟩ := hΓsub.exists_inducedManifold
  let _ : ChartedSpace (Fin 1 → ℝ) ↥Γ := C
  have : CompactSpace ↥Γ := isCompact_iff_compactSpace.mp hΓc
  have : ConnectedSpace ↥Γ := isConnected_iff_connectedSpace.mp hΓconn
  exact TopologicalSpace.homeomorph_circle_of_compact_connected_finrank_one
    (E := Fin 1 → ℝ) (M := ↥Γ) (Module.finrank_fin_fun ℝ)

/-- Every nonempty compact connected `1`-dimensional `C^r` embedded submanifold `Γ` of a
real normed space `E` satisfies `TauCeti.IsJordanCurve Γ`. -/
theorem isJordanCurve_of_isEmbeddedSubmanifold
    {r : ℕ∞ω} {Γ : Set E} (hΓc : IsCompact Γ) (hΓconn : IsConnected Γ)
    (hΓsub : IsEmbeddedSubmanifold 𝓘(ℝ, E) r 1 Γ) :
    TauCeti.IsJordanCurve Γ :=
  TauCeti.isJordanCurve_iff.mpr
    (nonempty_homeomorph_circle_of_isEmbeddedSubmanifold hΓc hΓconn hΓsub)

/-- For any real linear isomorphism `Ψ : E ≃ₗ[ℝ] ℂ`, the image `Ψ '' Γ` of a nonempty compact
connected `1`-dimensional `C^r` embedded submanifold `Γ ⊆ E` is a planar Jordan curve in `ℂ`. -/
theorem isJordanCurve_image_linearEquiv_of_isEmbeddedSubmanifold [FiniteDimensional ℝ E]
    (Ψ : E ≃ₗ[ℝ] ℂ) {r : ℕ∞ω} {Γ : Set E} (hΓc : IsCompact Γ) (hΓconn : IsConnected Γ)
    (hΓsub : IsEmbeddedSubmanifold 𝓘(ℝ, E) r 1 Γ) :
    TauCeti.IsJordanCurve (Ψ '' Γ) :=
  (isJordanCurve_of_isEmbeddedSubmanifold hΓc hΓconn hΓsub).image_homeomorph
    (homeomorphOfLinearEquiv Ψ)

end CircleHomeomorphism

section Uniqueness

variable {E : Type*} [TopologicalSpace E] [Bornology E]

/-- Uniqueness of the bounded open domain with prescribed boundary `Γ` inside a complementary
open-connected decomposition `Ω₁ ∪ Ω₂ = Γᶜ` with `Ω₁` bounded and `Ω₂` unbounded. -/
theorem eq_of_isOpen_isBounded_frontier_eq
    {Γ Ω₁ Ω₂ U : Set E}
    (_hΩ₁_open : IsOpen Ω₁) (hΩ₁_conn : IsConnected Ω₁)
    (_hΩ₂_open : IsOpen Ω₂) (hΩ₂_conn : IsConnected Ω₂)
    (_hdisj : Disjoint Ω₁ Ω₂) (hunion : Ω₁ ∪ Ω₂ = Γᶜ)
    (hΩ₂_unbdd : ¬ Bornology.IsBounded Ω₂)
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) (hU_bdd : Bornology.IsBounded U)
    (hU_fr : frontier U = Γ) :
    U = Ω₁ := by
  have hU_compl : U ⊆ Γᶜ := fun x hxU hxΓ ↦ by
    rw [← hU_fr, hU_open.frontier_eq] at hxΓ
    exact hxΓ.2 hxU
  have hclU_compl : closure U ⊆ U ∪ Γ := by
    rw [← hU_fr, closure_eq_self_union_frontier]
  have hU_inter_Ω₂_empty : U ∩ Ω₂ = ∅ := by
    by_contra hne
    obtain ⟨x₀, hx₀U, hx₀Ω₂⟩ := nonempty_iff_ne_empty.mpr hne
    have hdisj_Γ_Ω₂ : Disjoint Γ Ω₂ := disjoint_left.mpr fun x hxΓ hxΩ₂ ↦
      (hunion ▸ Or.inr hxΩ₂ : x ∈ Γᶜ) hxΓ
    have hpre_open : IsOpen ((Subtype.val : Ω₂ → E) ⁻¹' U) :=
      hU_open.preimage continuous_subtype_val
    have hpre_closed : IsClosed ((Subtype.val : Ω₂ → E) ⁻¹' U) := by
      have h_eq : (Subtype.val : Ω₂ → E) ⁻¹' U = (Subtype.val : Ω₂ → E) ⁻¹' closure U := by
        ext ⟨x, hxΩ₂⟩
        refine ⟨fun hxU ↦ subset_closure hxU, fun hxcl ↦ ?_⟩
        rcases hclU_compl hxcl with hxU | hxΓ
        · exact hxU
        · exact False.elim (disjoint_left.mp hdisj_Γ_Ω₂ hxΓ hxΩ₂)
      exact h_eq ▸ isClosed_closure.preimage continuous_subtype_val
    have : ConnectedSpace Ω₂ := isConnected_iff_connectedSpace.mp hΩ₂_conn
    have hpre_univ : (Subtype.val : Ω₂ → E) ⁻¹' U = Set.univ :=
      IsClopen.eq_univ ⟨hpre_closed, hpre_open⟩ ⟨⟨x₀, hx₀Ω₂⟩, hx₀U⟩
    exact hΩ₂_unbdd (hU_bdd.subset fun x hxΩ₂ ↦ by
      have hxmem : (⟨x, hxΩ₂⟩ : Ω₂) ∈ (Subtype.val : Ω₂ → E) ⁻¹' U :=
        hpre_univ ▸ Set.mem_univ _
      exact hxmem)
  have hU_sub_Ω₁ : U ⊆ Ω₁ := fun x hxU ↦ by
    rcases (hunion ▸ hU_compl : U ⊆ Ω₁ ∪ Ω₂) hxU with hxΩ₁ | hxΩ₂
    · exact hxΩ₁
    · exact False.elim (Set.notMem_empty x (hU_inter_Ω₂_empty ▸ ⟨hxU, hxΩ₂⟩))
  have hdisj_Γ_Ω₁ : Disjoint Γ Ω₁ := disjoint_left.mpr fun x hxΓ hxΩ₁ ↦
    (hunion ▸ Or.inl hxΩ₁ : x ∈ Γᶜ) hxΓ
  have hpre_open₁ : IsOpen ((Subtype.val : Ω₁ → E) ⁻¹' U) :=
    hU_open.preimage continuous_subtype_val
  have hpre_closed₁ : IsClosed ((Subtype.val : Ω₁ → E) ⁻¹' U) := by
    have h_eq : (Subtype.val : Ω₁ → E) ⁻¹' U = (Subtype.val : Ω₁ → E) ⁻¹' closure U := by
      ext ⟨x, hxΩ₁⟩
      refine ⟨fun hxU ↦ subset_closure hxU, fun hxcl ↦ ?_⟩
      rcases hclU_compl hxcl with hxU | hxΓ
      · exact hxU
      · exact False.elim (disjoint_left.mp hdisj_Γ_Ω₁ hxΓ hxΩ₁)
    exact h_eq ▸ isClosed_closure.preimage continuous_subtype_val
  have : ConnectedSpace Ω₁ := isConnected_iff_connectedSpace.mp hΩ₁_conn
  obtain ⟨x₁, hx₁U⟩ := hU_ne
  have hpre_univ₁ : (Subtype.val : Ω₁ → E) ⁻¹' U = Set.univ :=
    IsClopen.eq_univ ⟨hpre_closed₁, hpre_open₁⟩ ⟨⟨x₁, hU_sub_Ω₁ hx₁U⟩, hx₁U⟩
  exact Subset.antisymm hU_sub_Ω₁ fun x hxΩ₁ ↦ by
    have hxmem : (⟨x, hxΩ₁⟩ : Ω₁) ∈ (Subtype.val : Ω₁ → E) ⁻¹' U :=
      hpre_univ₁ ▸ Set.mem_univ _
    exact hxmem

/-- Uniqueness of the decomposition of `Γᶜ` into two nonempty open connected disjoint subsets
`(Ω₁, Ω₂)` with `Ω₁` bounded and `Ω₂` unbounded. -/
theorem eq_pair_of_compl_partition
    {Γ Ω₁ Ω₂ U V : Set E}
    (hΩ₁_open : IsOpen Ω₁) (hΩ₁_conn : IsConnected Ω₁)
    (hΩ₂_open : IsOpen Ω₂) (hΩ₂_conn : IsConnected Ω₂)
    (hΩ_disj : Disjoint Ω₁ Ω₂) (hΩ_union : Ω₁ ∪ Ω₂ = Γᶜ)
    (_hΩ₁_bdd : Bornology.IsBounded Ω₁) (hΩ₂_unbdd : ¬ Bornology.IsBounded Ω₂)
    (_hU_open : IsOpen U) (hU_conn : IsConnected U)
    (_hV_open : IsOpen V) (hV_conn : IsConnected V)
    (_hUV_disj : Disjoint U V) (hUV_union : U ∪ V = Γᶜ)
    (hU_bdd : Bornology.IsBounded U) (_hV_unbdd : ¬ Bornology.IsBounded V) :
    U = Ω₁ ∧ V = Ω₂ := by
  have hU_dich : U ⊆ Ω₁ ∨ U ⊆ Ω₂ :=
    hU_conn.isPreconnected.subset_or_subset hΩ₁_open hΩ₂_open hΩ_disj
      (hΩ_union ▸ hUV_union ▸ subset_union_left)
  have hV_dich : V ⊆ Ω₁ ∨ V ⊆ Ω₂ :=
    hV_conn.isPreconnected.subset_or_subset hΩ₁_open hΩ₂_open hΩ_disj
      (hΩ_union ▸ hUV_union ▸ subset_union_right)
  have hU_sub_Ω₁ : U ⊆ Ω₁ := by
    rcases hU_dich with hU1 | hU2
    · exact hU1
    · rcases hV_dich with hV1 | hV2
      · refine False.elim (hΩ₂_unbdd (hU_bdd.subset fun x hxΩ₂ ↦ ?_))
        rcases (hUV_union ▸ hΩ_union ▸ Or.inr hxΩ₂ : x ∈ U ∪ V) with hxU | hxV
        · exact hxU
        · exact False.elim (disjoint_left.mp hΩ_disj (hV1 hxV) hxΩ₂)
      · exact False.elim (let ⟨x, hxΩ₁⟩ := hΩ₁_conn.nonempty
          disjoint_left.mp hΩ_disj hxΩ₁
            ((hUV_union ▸ union_subset hU2 hV2) (hΩ_union ▸ Or.inl hxΩ₁)))
  have hV_sub_Ω₂ : V ⊆ Ω₂ := by
    rcases hV_dich with hV1 | hV2
    · exact False.elim (let ⟨x, hxΩ₂⟩ := hΩ₂_conn.nonempty
        disjoint_left.mp hΩ_disj
          ((hUV_union ▸ union_subset hU_sub_Ω₁ hV1) (hΩ_union ▸ Or.inr hxΩ₂)) hxΩ₂)
    · exact hV2
  refine ⟨Subset.antisymm hU_sub_Ω₁ fun x hxΩ₁ ↦ ?_,
    Subset.antisymm hV_sub_Ω₂ fun x hxΩ₂ ↦ ?_⟩
  · rcases (hUV_union ▸ hΩ_union ▸ Or.inl hxΩ₁ : x ∈ U ∪ V) with hxU | hxV
    · exact hxU
    · exact False.elim (disjoint_left.mp hΩ_disj hxΩ₁ (hV_sub_Ω₂ hxV))
  · rcases (hUV_union ▸ hΩ_union ▸ Or.inr hxΩ₂ : x ∈ U ∪ V) with hxU | hxV
    · exact False.elim (disjoint_left.mp hΩ_disj (hU_sub_Ω₁ hxU) hxΩ₂)
    · exact hxV

end Uniqueness

section PlanarJordanCurveTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def linearEquivComplex (hdim : Module.finrank ℝ E = 2) : E ≃ₗ[ℝ] ℂ :=
  LinearEquiv.ofFinrankEq E ℂ (by rw [hdim, Complex.finrank_real_complex])

private theorem jordanCurve_transfer_setup
    (hdim : Module.finrank ℝ E = 2) {r : ℕ∞ω} {Γ : Set E}
    (hΓc : IsCompact Γ) (hΓconn : IsConnected Γ)
    (hΓsub : IsEmbeddedSubmanifold 𝓘(ℝ, E) r 1 Γ) :
    let Ψ := linearEquivComplex hdim
    TauCeti.IsJordanCurve (Ψ '' Γ) ∧
      (homeomorphOfLinearEquiv Ψ) '' jordanInterior Γ = TauCeti.jordanInside (Ψ '' Γ) ∧
      (homeomorphOfLinearEquiv Ψ) '' jordanExterior Γ = TauCeti.jordanOutside (Ψ '' Γ) := by
  let Ψ := linearEquivComplex hdim
  refine ⟨isJordanCurve_image_linearEquiv_of_isEmbeddedSubmanifold Ψ hΓc hΓconn hΓsub, ?_, ?_⟩
  · change Ψ '' jordanInterior Γ = TauCeti.jordanInside (Ψ '' Γ)
    rw [image_jordanInterior_linearEquiv Ψ Γ, jordanInterior_complex_eq_jordanInside]
  · change Ψ '' jordanExterior Γ = TauCeti.jordanOutside (Ψ '' Γ)
    rw [image_jordanExterior_linearEquiv Ψ Γ, jordanExterior_complex_eq_jordanOutside]

/-- Openness of `jordanInterior Γ` for a compact connected `1`-dimensional `C^r` embedded
submanifold `Γ` of a `2`-dimensional real normed space `E`. -/
theorem isOpen_jordanInterior_of_isEmbeddedSubmanifold
    (hdim : Module.finrank ℝ E = 2) {r : ℕ∞ω} {Γ : Set E}
    (hΓc : IsCompact Γ) (hΓconn : IsConnected Γ)
    (hΓsub : IsEmbeddedSubmanifold 𝓘(ℝ, E) r 1 Γ) :
    IsOpen (jordanInterior Γ) := by
  obtain ⟨hC, hIn, _⟩ := jordanCurve_transfer_setup hdim hΓc hΓconn hΓsub
  let e := homeomorphOfLinearEquiv (linearEquivComplex hdim)
  rw [← e.preimage_image (jordanInterior Γ), hIn]
  exact hC.isOpen_jordanInside.preimage e.continuous

/-- Openness of `jordanExterior Γ` for a compact connected `1`-dimensional `C^r` embedded
submanifold `Γ` of a `2`-dimensional real normed space `E`. -/
theorem isOpen_jordanExterior_of_isEmbeddedSubmanifold
    (hdim : Module.finrank ℝ E = 2) {r : ℕ∞ω} {Γ : Set E}
    (hΓc : IsCompact Γ) (hΓconn : IsConnected Γ)
    (hΓsub : IsEmbeddedSubmanifold 𝓘(ℝ, E) r 1 Γ) :
    IsOpen (jordanExterior Γ) := by
  obtain ⟨hC, _, hOut⟩ := jordanCurve_transfer_setup hdim hΓc hΓconn hΓsub
  let e := homeomorphOfLinearEquiv (linearEquivComplex hdim)
  rw [← e.preimage_image (jordanExterior Γ), hOut]
  exact hC.isOpen_jordanOutside.preimage e.continuous

/-- Connectedness of `jordanInterior Γ` for a compact connected `1`-dimensional `C^r` embedded
submanifold `Γ` of a `2`-dimensional real normed space `E`. -/
theorem isConnected_jordanInterior_of_isEmbeddedSubmanifold
    (hdim : Module.finrank ℝ E = 2) {r : ℕ∞ω} {Γ : Set E}
    (hΓc : IsCompact Γ) (hΓconn : IsConnected Γ)
    (hΓsub : IsEmbeddedSubmanifold 𝓘(ℝ, E) r 1 Γ) :
    IsConnected (jordanInterior Γ) := by
  obtain ⟨hC, hIn, _⟩ := jordanCurve_transfer_setup hdim hΓc hΓconn hΓsub
  let e := homeomorphOfLinearEquiv (linearEquivComplex hdim)
  have himg : jordanInterior Γ = e.symm '' (e '' jordanInterior Γ) :=
    (e.symm_image_image (jordanInterior Γ)).symm
  rw [himg, hIn]
  exact hC.isConnected_jordanInside.image _ e.symm.continuous.continuousOn

/-- Connectedness of `jordanExterior Γ` for a compact connected `1`-dimensional `C^r` embedded
submanifold `Γ` of a `2`-dimensional real normed space `E`. -/
theorem isConnected_jordanExterior_of_isEmbeddedSubmanifold
    (hdim : Module.finrank ℝ E = 2) {r : ℕ∞ω} {Γ : Set E}
    (hΓc : IsCompact Γ) (hΓconn : IsConnected Γ)
    (hΓsub : IsEmbeddedSubmanifold 𝓘(ℝ, E) r 1 Γ) :
    IsConnected (jordanExterior Γ) := by
  obtain ⟨hC, _, hOut⟩ := jordanCurve_transfer_setup hdim hΓc hΓconn hΓsub
  let e := homeomorphOfLinearEquiv (linearEquivComplex hdim)
  have himg : jordanExterior Γ = e.symm '' (e '' jordanExterior Γ) :=
    (e.symm_image_image (jordanExterior Γ)).symm
  rw [himg, hOut]
  exact hC.isConnected_jordanOutside.image _ e.symm.continuous.continuousOn

/-- Path-connectedness of `jordanInterior Γ`. -/
theorem isPathConnected_jordanInterior_of_isEmbeddedSubmanifold
    (hdim : Module.finrank ℝ E = 2) {r : ℕ∞ω} {Γ : Set E}
    (hΓc : IsCompact Γ) (hΓconn : IsConnected Γ)
    (hΓsub : IsEmbeddedSubmanifold 𝓘(ℝ, E) r 1 Γ) :
    IsPathConnected (jordanInterior Γ) :=
  (isOpen_jordanInterior_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub
    ).isConnected_iff_isPathConnected.mp
    (isConnected_jordanInterior_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub)

/-- Path-connectedness of `jordanExterior Γ`. -/
theorem isPathConnected_jordanExterior_of_isEmbeddedSubmanifold
    (hdim : Module.finrank ℝ E = 2) {r : ℕ∞ω} {Γ : Set E}
    (hΓc : IsCompact Γ) (hΓconn : IsConnected Γ)
    (hΓsub : IsEmbeddedSubmanifold 𝓘(ℝ, E) r 1 Γ) :
    IsPathConnected (jordanExterior Γ) :=
  (isOpen_jordanExterior_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub
    ).isConnected_iff_isPathConnected.mp
    (isConnected_jordanExterior_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub)

/-- Boundedness of `jordanInterior Γ`. -/
theorem isBounded_jordanInterior_of_isEmbeddedSubmanifold
    (hdim : Module.finrank ℝ E = 2) {r : ℕ∞ω} {Γ : Set E}
    (hΓc : IsCompact Γ) (hΓconn : IsConnected Γ)
    (hΓsub : IsEmbeddedSubmanifold 𝓘(ℝ, E) r 1 Γ) :
    Bornology.IsBounded (jordanInterior Γ) := by
  obtain ⟨hC, hIn, _⟩ := jordanCurve_transfer_setup hdim hΓc hΓconn hΓsub
  rw [← isBounded_image_linearEquiv (linearEquivComplex hdim) (jordanInterior Γ)]
  change Bornology.IsBounded
    ((homeomorphOfLinearEquiv (linearEquivComplex hdim)) '' jordanInterior Γ)
  rw [hIn]
  exact hC.isBounded_jordanInside

/-- Unboundedness of `jordanExterior Γ`. -/
theorem not_isBounded_jordanExterior_of_isEmbeddedSubmanifold
    (hdim : Module.finrank ℝ E = 2) {r : ℕ∞ω} {Γ : Set E}
    (hΓc : IsCompact Γ) (hΓconn : IsConnected Γ)
    (hΓsub : IsEmbeddedSubmanifold 𝓘(ℝ, E) r 1 Γ) :
    ¬ Bornology.IsBounded (jordanExterior Γ) := by
  obtain ⟨hC, _, hOut⟩ := jordanCurve_transfer_setup hdim hΓc hΓconn hΓsub
  rw [← isBounded_image_linearEquiv (linearEquivComplex hdim) (jordanExterior Γ)]
  change ¬ Bornology.IsBounded
    ((homeomorphOfLinearEquiv (linearEquivComplex hdim)) '' jordanExterior Γ)
  rw [hOut]
  exact hC.not_isBounded_jordanOutside

/-- Simple connectedness of `jordanInterior Γ`. -/
theorem isSimplyConnected_jordanInterior_of_isEmbeddedSubmanifold
    (hdim : Module.finrank ℝ E = 2) {r : ℕ∞ω} {Γ : Set E}
    (hΓc : IsCompact Γ) (hΓconn : IsConnected Γ)
    (hΓsub : IsEmbeddedSubmanifold 𝓘(ℝ, E) r 1 Γ) :
    IsSimplyConnected (jordanInterior Γ) := by
  obtain ⟨hC, hIn, _⟩ := jordanCurve_transfer_setup hdim hΓc hΓconn hΓsub
  let e := homeomorphOfLinearEquiv (linearEquivComplex hdim)
  have hsc : IsSimplyConnected (e '' jordanInterior Γ) := by
    rw [hIn]
    exact hC.isSimplyConnected_jordanInside
  exact (e.isSimplyConnected_image (s := jordanInterior Γ)).mp hsc

/-- Closure of `jordanInterior Γ`: `closure (jordanInterior Γ) = TauCeti.filledHull Γ`. -/
theorem closure_jordanInterior_of_isEmbeddedSubmanifold
    (hdim : Module.finrank ℝ E = 2) {r : ℕ∞ω} {Γ : Set E}
    (hΓc : IsCompact Γ) (hΓconn : IsConnected Γ)
    (hΓsub : IsEmbeddedSubmanifold 𝓘(ℝ, E) r 1 Γ) :
    closure (jordanInterior Γ) = TauCeti.filledHull Γ := by
  obtain ⟨hC, hIn, _⟩ := jordanCurve_transfer_setup hdim hΓc hΓconn hΓsub
  let Ψ := linearEquivComplex hdim
  let e := homeomorphOfLinearEquiv Ψ
  have hcl : e '' closure (jordanInterior Γ) = e '' TauCeti.filledHull Γ := by
    rw [e.image_closure, hIn, hC.closure_jordanInside]
    change _ = Ψ '' TauCeti.filledHull Γ
    rw [image_filledHull_linearEquiv Ψ Γ]
  exact e.injective.image_injective hcl

/-- Compactness of `closure (jordanInterior Γ)`. -/
theorem isCompact_closure_jordanInterior_of_isEmbeddedSubmanifold
    (hdim : Module.finrank ℝ E = 2) {r : ℕ∞ω} {Γ : Set E}
    (hΓc : IsCompact Γ) (hΓconn : IsConnected Γ)
    (hΓsub : IsEmbeddedSubmanifold 𝓘(ℝ, E) r 1 Γ) :
    IsCompact (closure (jordanInterior Γ)) := by
  obtain ⟨hC, _, _⟩ := jordanCurve_transfer_setup hdim hΓc hΓconn hΓsub
  let Ψ := linearEquivComplex hdim
  let e := homeomorphOfLinearEquiv Ψ
  have himg : TauCeti.filledHull Γ = e.symm '' TauCeti.filledHull (Ψ '' Γ) := by
    rw [← image_filledHull_linearEquiv Ψ Γ]
    exact (e.symm_image_image (TauCeti.filledHull Γ)).symm
  rw [closure_jordanInterior_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub, himg]
  exact hC.isCompact_filledHull.image e.symm.continuous

/-- Closure of `jordanExterior Γ`: `closure (jordanExterior Γ) = (jordanInterior Γ)ᶜ`. -/
theorem closure_jordanExterior_of_isEmbeddedSubmanifold
    (hdim : Module.finrank ℝ E = 2) {r : ℕ∞ω} {Γ : Set E}
    (hΓc : IsCompact Γ) (hΓconn : IsConnected Γ)
    (hΓsub : IsEmbeddedSubmanifold 𝓘(ℝ, E) r 1 Γ) :
    closure (jordanExterior Γ) = (jordanInterior Γ)ᶜ := by
  obtain ⟨hC, hIn, hOut⟩ := jordanCurve_transfer_setup hdim hΓc hΓconn hΓsub
  let e := homeomorphOfLinearEquiv (linearEquivComplex hdim)
  have hcl : e '' closure (jordanExterior Γ) = e '' (jordanInterior Γ)ᶜ := by
    rw [e.image_closure, hOut, hC.closure_jordanOutside, Set.image_compl_eq e.bijective, hIn]
  exact e.injective.image_injective hcl

/-- Topological boundary of `jordanInterior Γ`: `frontier (jordanInterior Γ) = Γ`. -/
theorem frontier_jordanInterior_of_isEmbeddedSubmanifold
    (hdim : Module.finrank ℝ E = 2) {r : ℕ∞ω} {Γ : Set E}
    (hΓc : IsCompact Γ) (hΓconn : IsConnected Γ)
    (hΓsub : IsEmbeddedSubmanifold 𝓘(ℝ, E) r 1 Γ) :
    frontier (jordanInterior Γ) = Γ := by
  obtain ⟨hC, hIn, _⟩ := jordanCurve_transfer_setup hdim hΓc hΓconn hΓsub
  let e := homeomorphOfLinearEquiv (linearEquivComplex hdim)
  have hfr : e '' frontier (jordanInterior Γ) = e '' Γ := by
    rw [e.image_frontier, hIn, hC.frontier_jordanInside]
    rfl
  exact e.injective.image_injective hfr

/-- Topological boundary of `jordanExterior Γ`: `frontier (jordanExterior Γ) = Γ`. -/
theorem frontier_jordanExterior_of_isEmbeddedSubmanifold
    (hdim : Module.finrank ℝ E = 2) {r : ℕ∞ω} {Γ : Set E}
    (hΓc : IsCompact Γ) (hΓconn : IsConnected Γ)
    (hΓsub : IsEmbeddedSubmanifold 𝓘(ℝ, E) r 1 Γ) :
    frontier (jordanExterior Γ) = Γ := by
  obtain ⟨hC, _, hOut⟩ := jordanCurve_transfer_setup hdim hΓc hΓconn hΓsub
  let e := homeomorphOfLinearEquiv (linearEquivComplex hdim)
  have hfr : e '' frontier (jordanExterior Γ) = e '' Γ := by
    rw [e.image_frontier, hOut, hC.frontier_jordanOutside]
    rfl
  exact e.injective.image_injective hfr

/-- Regular openness of `jordanInterior Γ`:
`interior (closure (jordanInterior Γ)) = jordanInterior Γ`. -/
theorem interior_closure_jordanInterior_of_isEmbeddedSubmanifold
    (hdim : Module.finrank ℝ E = 2) {r : ℕ∞ω} {Γ : Set E}
    (hΓc : IsCompact Γ) (hΓconn : IsConnected Γ)
    (hΓsub : IsEmbeddedSubmanifold 𝓘(ℝ, E) r 1 Γ) :
    interior (closure (jordanInterior Γ)) = jordanInterior Γ := by
  obtain ⟨hC, hIn, _⟩ := jordanCurve_transfer_setup hdim hΓc hΓconn hΓsub
  let e := homeomorphOfLinearEquiv (linearEquivComplex hdim)
  have hint : e '' interior (closure (jordanInterior Γ)) = e '' jordanInterior Γ := by
    rw [e.image_interior, e.image_closure, hIn, hC.interior_closure_jordanInside]
  exact e.injective.image_injective hint

/-- Regular openness of `jordanExterior Γ`:
`interior (closure (jordanExterior Γ)) = jordanExterior Γ`. -/
theorem interior_closure_jordanExterior_of_isEmbeddedSubmanifold
    (hdim : Module.finrank ℝ E = 2) {r : ℕ∞ω} {Γ : Set E}
    (hΓc : IsCompact Γ) (hΓconn : IsConnected Γ)
    (hΓsub : IsEmbeddedSubmanifold 𝓘(ℝ, E) r 1 Γ) :
    interior (closure (jordanExterior Γ)) = jordanExterior Γ := by
  obtain ⟨hC, _, hOut⟩ := jordanCurve_transfer_setup hdim hΓc hΓconn hΓsub
  let e := homeomorphOfLinearEquiv (linearEquivComplex hdim)
  have hint : e '' interior (closure (jordanExterior Γ)) = e '' jordanExterior Γ := by
    rw [e.image_interior, e.image_closure, hOut, hC.interior_closure_jordanOutside]
  exact e.injective.image_injective hint

/-- For `x ∈ jordanInterior Γ`, the connected component of `x` in `Γᶜ` is `jordanInterior Γ`. -/
theorem connectedComponentIn_compl_eq_jordanInterior_of_isEmbeddedSubmanifold
    (hdim : Module.finrank ℝ E = 2) {r : ℕ∞ω} {Γ : Set E}
    (hΓc : IsCompact Γ) (hΓconn : IsConnected Γ)
    (hΓsub : IsEmbeddedSubmanifold 𝓘(ℝ, E) r 1 Γ)
    {x : E} (hx : x ∈ jordanInterior Γ) :
    connectedComponentIn Γᶜ x = jordanInterior Γ := by
  obtain ⟨hC, hIn, _⟩ := jordanCurve_transfer_setup hdim hΓc hΓconn hΓsub
  let Ψ := linearEquivComplex hdim
  let e := homeomorphOfLinearEquiv Ψ
  have hxe : e x ∈ TauCeti.jordanInside (Ψ '' Γ) := by
    rw [← hIn]
    exact mem_image_of_mem e hx
  have hcomp := hC.connectedComponentIn_compl_eq_jordanInside hxe
  have heq : e '' connectedComponentIn Γᶜ x = e '' jordanInterior Γ := by
    change Ψ '' connectedComponentIn Γᶜ x = _
    rw [image_connectedComponentIn_compl_linearEquiv Ψ Γ x]
    change connectedComponentIn (Ψ '' Γ)ᶜ (e x) = e '' jordanInterior Γ
    rw [hcomp, hIn]
  exact e.injective.image_injective heq

/-- For `x ∈ jordanExterior Γ`, the connected component of `x` in `Γᶜ` is `jordanExterior Γ`. -/
theorem connectedComponentIn_compl_eq_jordanExterior_of_isEmbeddedSubmanifold
    (hdim : Module.finrank ℝ E = 2) {r : ℕ∞ω} {Γ : Set E}
    (hΓc : IsCompact Γ) (hΓconn : IsConnected Γ)
    (hΓsub : IsEmbeddedSubmanifold 𝓘(ℝ, E) r 1 Γ)
    {x : E} (hx : x ∈ jordanExterior Γ) :
    connectedComponentIn Γᶜ x = jordanExterior Γ := by
  obtain ⟨hC, _, hOut⟩ := jordanCurve_transfer_setup hdim hΓc hΓconn hΓsub
  let Ψ := linearEquivComplex hdim
  let e := homeomorphOfLinearEquiv Ψ
  have hxe : e x ∈ TauCeti.jordanOutside (Ψ '' Γ) := by
    rw [← hOut]
    exact mem_image_of_mem e hx
  have hcomp := hC.connectedComponentIn_compl_eq_jordanOutside hxe
  have heq : e '' connectedComponentIn Γᶜ x = e '' jordanExterior Γ := by
    change Ψ '' connectedComponentIn Γᶜ x = _
    rw [image_connectedComponentIn_compl_linearEquiv Ψ Γ x]
    change connectedComponentIn (Ψ '' Γ)ᶜ (e x) = e '' jordanExterior Γ
    rw [hcomp, hOut]
  exact e.injective.image_injective heq

/-- The complement `E \ Γ` of a compact connected `1`-dimensional `C^r` embedded submanifold `Γ`
in a `2`-dimensional real normed space `E` has exactly `2` connected components. -/
theorem natCard_connectedComponents_compl_eq_two_of_isEmbeddedSubmanifold
    (hdim : Module.finrank ℝ E = 2) {r : ℕ∞ω} {Γ : Set E}
    (hΓc : IsCompact Γ) (hΓconn : IsConnected Γ)
    (hΓsub : IsEmbeddedSubmanifold 𝓘(ℝ, E) r 1 Γ) :
    Nat.card (ConnectedComponents ↥(Γᶜ)) = 2 := by
  let Ψ := linearEquivComplex hdim
  have hC := isJordanCurve_image_linearEquiv_of_isEmbeddedSubmanifold Ψ hΓc hΓconn hΓsub
  rw [← natCard_connectedComponents_compl_linearEquiv Ψ Γ]
  exact hC.natCard_connectedComponents_compl_eq_two

/-- Uniqueness of the bounded open domain with boundary `Γ`: any nonempty bounded open set
`U ⊆ E` with `frontier U = Γ` coincides with `jordanInterior Γ`. -/
theorem eq_jordanInterior_of_isOpen_isBounded_frontier_eq
    (hdim : Module.finrank ℝ E = 2) {r : ℕ∞ω} {Γ U : Set E}
    (hΓc : IsCompact Γ) (hΓconn : IsConnected Γ)
    (hΓsub : IsEmbeddedSubmanifold 𝓘(ℝ, E) r 1 Γ)
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) (hU_bdd : Bornology.IsBounded U)
    (hU_fr : frontier U = Γ) :
    U = jordanInterior Γ :=
  eq_of_isOpen_isBounded_frontier_eq
    (isOpen_jordanInterior_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub)
    (isConnected_jordanInterior_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub)
    (isOpen_jordanExterior_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub)
    (isConnected_jordanExterior_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub)
    (disjoint_jordanInterior_jordanExterior Γ)
    (jordanInterior_union_jordanExterior Γ)
    (not_isBounded_jordanExterior_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub)
    hU_open hU_ne hU_bdd hU_fr

/-- Uniqueness of the complementary separation `(U, V)` of `E \ Γ` into a bounded and an
unbounded connected open component. -/
theorem eq_jordanInterior_jordanExterior_of_compl_partition
    (hdim : Module.finrank ℝ E = 2) {r : ℕ∞ω} {Γ U V : Set E}
    (hΓc : IsCompact Γ) (hΓconn : IsConnected Γ)
    (hΓsub : IsEmbeddedSubmanifold 𝓘(ℝ, E) r 1 Γ)
    (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hV_open : IsOpen V) (hV_conn : IsConnected V)
    (hUV_disj : Disjoint U V) (hUV_union : U ∪ V = Γᶜ)
    (hU_bdd : Bornology.IsBounded U) (hV_unbdd : ¬ Bornology.IsBounded V) :
    U = jordanInterior Γ ∧ V = jordanExterior Γ :=
  eq_pair_of_compl_partition
    (isOpen_jordanInterior_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub)
    (isConnected_jordanInterior_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub)
    (isOpen_jordanExterior_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub)
    (isConnected_jordanExterior_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub)
    (disjoint_jordanInterior_jordanExterior Γ)
    (jordanInterior_union_jordanExterior Γ)
    (isBounded_jordanInterior_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub)
    (not_isBounded_jordanExterior_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub)
    hU_open hU_conn hV_open hV_conn hUV_disj hUV_union hU_bdd hV_unbdd

/-- **Jordan Curve Theorem for compact connected `1`-dimensional `C^r` embedded submanifolds
in `2`-dimensional real normed spaces**: `Γ` separates `E` into two nonempty connected open
components `jordanInterior Γ` (bounded, simply connected) and `jordanExterior Γ` (unbounded),
each having `Γ` as its topological boundary, with `Nat.card (ConnectedComponents ↥(Γᶜ)) = 2`. -/
theorem jordanCurve_separation_of_isEmbeddedSubmanifold
    (hdim : Module.finrank ℝ E = 2) {r : ℕ∞ω} {Γ : Set E}
    (hΓc : IsCompact Γ) (hΓconn : IsConnected Γ)
    (hΓsub : IsEmbeddedSubmanifold 𝓘(ℝ, E) r 1 Γ) :
    (IsOpen (jordanInterior Γ) ∧ IsOpen (jordanExterior Γ) ∧
      Disjoint (jordanInterior Γ) (jordanExterior Γ) ∧
      jordanInterior Γ ∪ jordanExterior Γ = Γᶜ) ∧
    (IsConnected (jordanInterior Γ) ∧ Bornology.IsBounded (jordanInterior Γ) ∧
      IsSimplyConnected (jordanInterior Γ)) ∧
    (IsConnected (jordanExterior Γ) ∧ ¬ Bornology.IsBounded (jordanExterior Γ)) ∧
    (frontier (jordanInterior Γ) = Γ ∧ frontier (jordanExterior Γ) = Γ) ∧
    Nat.card (ConnectedComponents ↥(Γᶜ)) = 2 := by
  refine ⟨⟨isOpen_jordanInterior_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub,
      isOpen_jordanExterior_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub,
      disjoint_jordanInterior_jordanExterior Γ,
      jordanInterior_union_jordanExterior Γ⟩,
    ⟨isConnected_jordanInterior_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub,
      isBounded_jordanInterior_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub,
      isSimplyConnected_jordanInterior_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub⟩,
    ⟨isConnected_jordanExterior_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub,
      not_isBounded_jordanExterior_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub⟩,
    ⟨frontier_jordanInterior_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub,
      frontier_jordanExterior_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub⟩,
    natCard_connectedComponents_compl_eq_two_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub⟩

/-- **`C^2` Jordan Curve Theorem in Euclidean `ℝ^2`**: any nonempty compact connected
`1`-dimensional `C^2` embedded submanifold `Γ ⊆ EuclideanSpace ℝ (Fin 2)` separates `ℝ^2` into
two connected open components `jordanInterior Γ` (bounded) and `jordanExterior Γ` (unbounded),
each having `Γ` as its topological boundary. -/
theorem jordanCurve_c2_euclidean
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} (hΓc : IsCompact Γ) (hΓconn : IsConnected Γ)
    (hΓsub : IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 2 1 Γ) :
    (IsOpen (jordanInterior Γ) ∧ IsOpen (jordanExterior Γ) ∧
      Disjoint (jordanInterior Γ) (jordanExterior Γ) ∧
      jordanInterior Γ ∪ jordanExterior Γ = Γᶜ) ∧
    (IsConnected (jordanInterior Γ) ∧ Bornology.IsBounded (jordanInterior Γ) ∧
      IsSimplyConnected (jordanInterior Γ)) ∧
    (IsConnected (jordanExterior Γ) ∧ ¬ Bornology.IsBounded (jordanExterior Γ)) ∧
    (frontier (jordanInterior Γ) = Γ ∧ frontier (jordanExterior Γ) = Γ) ∧
    Nat.card (ConnectedComponents ↥(Γᶜ)) = 2 :=
  jordanCurve_separation_of_isEmbeddedSubmanifold finrank_euclideanSpace_fin hΓc hΓconn hΓsub

/-- **`C^2` embedded one-manifolds in `ℂ` are planar Jordan curves**: any nonempty compact
connected `1`-dimensional `C^2` embedded submanifold `Γ ⊆ ℂ` satisfies `TauCeti.IsJordanCurve Γ`,
with interior `jordanInterior Γ = TauCeti.jordanInside Γ` and exterior
`jordanExterior Γ = TauCeti.jordanOutside Γ`. -/
theorem isJordanCurve_c2_complex
    {Γ : Set ℂ} (hΓc : IsCompact Γ) (hΓconn : IsConnected Γ)
    (hΓsub : IsEmbeddedSubmanifold 𝓘(ℝ, ℂ) 2 1 Γ) :
    TauCeti.IsJordanCurve Γ ∧
      jordanInterior Γ = TauCeti.jordanInside Γ ∧
      jordanExterior Γ = TauCeti.jordanOutside Γ :=
  ⟨isJordanCurve_of_isEmbeddedSubmanifold hΓc hΓconn hΓsub,
    jordanInterior_complex_eq_jordanInside Γ,
    jordanExterior_complex_eq_jordanOutside Γ⟩

end PlanarJordanCurveTheorem

/-! ### 3. Connected Components of Compact Regular Level Sets in `ℝ^2` -/

section RegularLevelSets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A connected component `Γ = connectedComponentIn {y ∈ O | u y = c} p₀` of a regular
scalar level set of a `C^r` function `u : E → ℝ` (`1 ≤ r`) on an open subset `O ⊆ E` with
`finrank ℝ E = 2` is a nonempty connected `1`-dimensional `C^r` embedded submanifold of `E`. -/
theorem isEmbeddedSubmanifold_connectedComponentIn_levelSet
    (hdim : Module.finrank ℝ E = 2) {O : Set E} (hO : IsOpen O) {r : ℕ∞ω} (hr : 1 ≤ r)
    {u : E → ℝ} {c : ℝ} (hu : ContDiffOn ℝ r u O)
    (hreg : ∀ y ∈ O, u y = c → fderiv ℝ u y ≠ 0)
    {p₀ : E} (hp₀ : p₀ ∈ {y ∈ O | u y = c}) :
    let Γ := connectedComponentIn {y ∈ O | u y = c} p₀
    Γ.Nonempty ∧ IsConnected Γ ∧ IsEmbeddedSubmanifold 𝓘(ℝ, E) r 1 Γ := by
  have hZ : IsEmbeddedSubmanifold 𝓘(ℝ, E) r 1 {y ∈ O | u y = c} := by
    have h := Manifold.isEmbeddedSubmanifold_setOf_mem_and_eq_of_fderiv_ne_zero
      (by omega) hO hr hu hreg
    rwa [hdim] at h
  have hΓ_sub : IsEmbeddedSubmanifold 𝓘(ℝ, E) r 1 (connectedComponentIn {y ∈ O | u y = c} p₀) :=
    hZ.connectedComponentIn p₀
  have hΓ_conn : IsConnected (connectedComponentIn {y ∈ O | u y = c} p₀) :=
    ⟨⟨p₀, mem_connectedComponentIn hp₀⟩, isPreconnected_connectedComponentIn⟩
  exact ⟨hΓ_conn.nonempty, hΓ_conn, hΓ_sub⟩

/-- **Jordan Curve Theorem for compact regular level-set components in `2`-dimensional real
normed spaces**: for a `C^r` function `u : E → ℝ` (`1 ≤ r`) on an open set `O ⊆ E` with
`finrank ℝ E = 2`, if `Z = {y ∈ O | u y = c}` is regular along `Z` and the connected component
`Γ = connectedComponentIn Z p₀` (`p₀ ∈ Z`) is compact, then `Γ` separates `E` into
`jordanInterior Γ` and `jordanExterior Γ`. -/
theorem jordanCurve_regular_levelSet_component
    (hdim : Module.finrank ℝ E = 2) {O : Set E} (hO : IsOpen O) {r : ℕ∞ω} (hr : 1 ≤ r)
    {u : E → ℝ} {c : ℝ} (hu : ContDiffOn ℝ r u O)
    (hreg : ∀ y ∈ O, u y = c → fderiv ℝ u y ≠ 0)
    {p₀ : E} (hp₀ : p₀ ∈ {y ∈ O | u y = c})
    (hΓc : IsCompact (connectedComponentIn {y ∈ O | u y = c} p₀)) :
    let Γ := connectedComponentIn {y ∈ O | u y = c} p₀
    IsEmbeddedSubmanifold 𝓘(ℝ, E) r 1 Γ ∧
      (IsOpen (jordanInterior Γ) ∧ IsOpen (jordanExterior Γ) ∧
        Disjoint (jordanInterior Γ) (jordanExterior Γ) ∧
        jordanInterior Γ ∪ jordanExterior Γ = Γᶜ) ∧
      (IsConnected (jordanInterior Γ) ∧ Bornology.IsBounded (jordanInterior Γ) ∧
        IsSimplyConnected (jordanInterior Γ)) ∧
      (IsConnected (jordanExterior Γ) ∧ ¬ Bornology.IsBounded (jordanExterior Γ)) ∧
      (frontier (jordanInterior Γ) = Γ ∧ frontier (jordanExterior Γ) = Γ) ∧
      Nat.card (ConnectedComponents ↥(Γᶜ)) = 2 := by
  obtain ⟨_, hΓconn, hΓsub⟩ :=
    isEmbeddedSubmanifold_connectedComponentIn_levelSet hdim hO hr hu hreg hp₀
  exact ⟨hΓsub, jordanCurve_separation_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub⟩

/-- **Interior critical point inside a regular planar level-set component**: under the hypotheses
of `PaperLib.Manifold.jordanCurve_regular_levelSet_component`, if
`closure (jordanInterior Γ) ⊆ O`, then there exists `x₀ ∈ jordanInterior Γ` with
`fderiv ℝ u x₀ = 0`. -/
theorem exists_fderiv_eq_zero_in_jordanInterior_levelSet
    (hdim : Module.finrank ℝ E = 2) {O : Set E} (hO : IsOpen O) {r : ℕ∞ω} (hr : 1 ≤ r)
    {u : E → ℝ} {c : ℝ} (hu : ContDiffOn ℝ r u O)
    (hreg : ∀ y ∈ O, u y = c → fderiv ℝ u y ≠ 0)
    {p₀ : E} (hp₀ : p₀ ∈ {y ∈ O | u y = c})
    (hΓc : IsCompact (connectedComponentIn {y ∈ O | u y = c} p₀))
    (hclo : closure (jordanInterior (connectedComponentIn {y ∈ O | u y = c} p₀)) ⊆ O) :
    ∃ x₀ ∈ jordanInterior (connectedComponentIn {y ∈ O | u y = c} p₀), fderiv ℝ u x₀ = 0 := by
  let Γ := connectedComponentIn {y ∈ O | u y = c} p₀
  let Ω := jordanInterior Γ
  obtain ⟨_, hΓconn, hΓsub⟩ :=
    isEmbeddedSubmanifold_connectedComponentIn_levelSet hdim hO hr hu hreg hp₀
  have hΩ_open : IsOpen Ω := isOpen_jordanInterior_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub
  have hΩ_conn : IsConnected Ω :=
    isConnected_jordanInterior_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub
  have hcl_cpt : IsCompact (closure Ω) :=
    isCompact_closure_jordanInterior_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub
  have hcl_eq : closure Ω = Ω ∪ Γ :=
    (closure_jordanInterior_of_isEmbeddedSubmanifold hdim hΓc hΓconn hΓsub).trans
      (jordanInterior_union_self Γ).symm
  have hcl_ne : (closure Ω).Nonempty := hΩ_conn.nonempty.mono subset_closure
  obtain ⟨x_min, hx_min_cl, hmin⟩ := hcl_cpt.exists_isMinOn hcl_ne (hu.continuousOn.mono hclo)
  obtain ⟨x_max, hx_max_cl, hmax⟩ := hcl_cpt.exists_isMaxOn hcl_ne (hu.continuousOn.mono hclo)
  have hΓ_val : ∀ y ∈ Γ, u y = c := fun y hy ↦ (connectedComponentIn_subset _ _ hy).2
  by_cases h_const : u x_min = c ∧ u x_max = c
  · obtain ⟨q, hqΩ⟩ := hΩ_conn.nonempty
    have hq_isMin : IsMinOn u (closure Ω) q := fun y hy ↦
      (h_const.2 ▸ hmax (subset_closure hqΩ)).trans (h_const.1 ▸ hmin hy)
    exact ⟨q, hqΩ, (hq_isMin.isLocalMin (mem_nhds_iff.mpr ⟨Ω, subset_closure, hΩ_open, hqΩ⟩)
      ).fderiv_eq_zero⟩
  · have h_not_both : u x_min < c ∨ c < u x_max := by
      have hp₀_cl : p₀ ∈ closure Ω := hcl_eq ▸ Or.inr (mem_connectedComponentIn hp₀)
      have hmin_le : u x_min ≤ c := hp₀.2 ▸ hmin hp₀_cl
      have hc_le_max : c ≤ u x_max := hp₀.2 ▸ hmax hp₀_cl
      rcases lt_or_eq_of_le hmin_le with hlt | heq
      · exact Or.inl hlt
      · rcases lt_or_eq_of_le hc_le_max with hgt | heq2
        · exact Or.inr hgt
        · exact False.elim (h_const ⟨heq, heq2.symm⟩)
    rcases h_not_both with hlt | hgt
    · have hx_min_Ω : x_min ∈ Ω := by
        rcases (hcl_eq ▸ hx_min_cl : x_min ∈ Ω ∪ Γ) with hxΩ | hxΓ
        · exact hxΩ
        · exact False.elim (hlt.ne (hΓ_val x_min hxΓ))
      exact ⟨x_min, hx_min_Ω, (hmin.isLocalMin
        (mem_nhds_iff.mpr ⟨Ω, subset_closure, hΩ_open, hx_min_Ω⟩)).fderiv_eq_zero⟩
    · have hx_max_Ω : x_max ∈ Ω := by
        rcases (hcl_eq ▸ hx_max_cl : x_max ∈ Ω ∪ Γ) with hxΩ | hxΓ
        · exact hxΩ
        · exact False.elim (hgt.ne' (hΓ_val x_max hxΓ))
      exact ⟨x_max, hx_max_Ω, (hmax.isLocalMax
        (mem_nhds_iff.mpr ⟨Ω, subset_closure, hΩ_open, hx_max_Ω⟩)).fderiv_eq_zero⟩

/-- **Agreement with the two-sheeted covering separation domain and isolating co-orientation**:
when the regular level set `Z = {y ∈ O | u y = c}` is compact, `jordanInterior Γ` coincides with
the bounded open domain from `Manifold.exists_bounded_open_frontier_eq_connectedComponentIn` and
admits an open isolating neighborhood `V ⊆ O` on which `jordanInterior Γ` is cut out uniformly by
`u x < c` or `c < u x`. -/
theorem exists_isolating_nbhd_jordanInterior_levelSet
    (hdim : Module.finrank ℝ E = 2) {O : Set E} (hO : IsOpen O) {r : ℕ∞ω} (hr : 1 ≤ r)
    {u : E → ℝ} {c : ℝ} (hu : ContDiffOn ℝ r u O)
    (hZc : IsCompact {y ∈ O | u y = c})
    (hreg : ∀ y ∈ O, u y = c → fderiv ℝ u y ≠ 0)
    {p₀ : E} (hp₀ : p₀ ∈ {y ∈ O | u y = c}) :
    let Γ := connectedComponentIn {y ∈ O | u y = c} p₀
    ∃ V : Set E,
      IsOpen V ∧ Γ ⊆ V ∧ V ⊆ O ∧ {x ∈ V | u x = c} = Γ ∧
      ((∀ x ∈ V, x ∈ jordanInterior Γ ↔ u x < c) ∨
        (∀ x ∈ V, x ∈ jordanInterior Γ ↔ c < u x)) := by
  let Γ := connectedComponentIn {y ∈ O | u y = c} p₀
  have hΓc : IsCompact Γ := Manifold.isCompact_connectedComponentIn_of_isCompact hZc p₀
  obtain ⟨_, hΓconn, hΓsub⟩ :=
    isEmbeddedSubmanifold_connectedComponentIn_levelSet hdim hO hr hu hreg hp₀
  obtain ⟨Ω, V, hΩ_open, hΩ_ne, hΩ_bdd, hΩ_fr, -, -, -, -, hV_open, hΓV, hVO, hV_eq, hsign⟩ :=
    Manifold.exists_bounded_open_frontier_eq_connectedComponentIn
      (by omega : 2 ≤ Module.finrank ℝ E) hO hr hu hZc hreg hp₀
  have hΩ_eq : Ω = jordanInterior Γ :=
    eq_jordanInterior_of_isOpen_isBounded_frontier_eq hdim hΓc hΓconn hΓsub
      hΩ_open hΩ_ne hΩ_bdd hΩ_fr
  refine ⟨V, hV_open, hΓV, hVO, hV_eq, ?_⟩
  rwa [← hΩ_eq]

/-- **`C^2` compact regular level-set components in `ℝ^2`**: for a `C^2` function
`u : EuclideanSpace ℝ (Fin 2) → ℝ` with compact regular level set `Z = {x | u x = c}`
(`gradient u x ≠ 0` along `Z`), the connected component `Γ = connectedComponentIn Z p₀` of any
`p₀ ∈ Z` separates `ℝ^2` into `jordanInterior Γ` (bounded) and `jordanExterior Γ` (unbounded)
with boundary `Γ`, and `u` attains a critical point `gradient u x₀ = 0` at some
`x₀ ∈ jordanInterior Γ`. -/
theorem jordanCurve_c2_levelSet_component_euclidean
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u) (c : ℝ)
    (hZc : IsCompact {x : EuclideanSpace ℝ (Fin 2) | u x = c})
    (hreg : ∀ x : EuclideanSpace ℝ (Fin 2), u x = c → gradient u x ≠ 0)
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : u p₀ = c) :
    let Γ := connectedComponentIn {x : EuclideanSpace ℝ (Fin 2) | u x = c} p₀
    IsCompact Γ ∧ IsConnected Γ ∧
      IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 2 1 Γ ∧
      (IsOpen (jordanInterior Γ) ∧ IsOpen (jordanExterior Γ) ∧
        Disjoint (jordanInterior Γ) (jordanExterior Γ) ∧
        jordanInterior Γ ∪ jordanExterior Γ = Γᶜ) ∧
      (IsConnected (jordanInterior Γ) ∧ Bornology.IsBounded (jordanInterior Γ)) ∧
      (IsConnected (jordanExterior Γ) ∧ ¬ Bornology.IsBounded (jordanExterior Γ)) ∧
      (frontier (jordanInterior Γ) = Γ ∧ frontier (jordanExterior Γ) = Γ) ∧
      Nat.card (ConnectedComponents ↥(Γᶜ)) = 2 ∧
      (∃ x₀ ∈ jordanInterior Γ, gradient u x₀ = 0) := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  have hZ_eq : {y : E₂ | y ∈ Set.univ ∧ u y = c} = {x : E₂ | u x = c} := by ext x; simp
  have hΓ_eq : connectedComponentIn {y : E₂ | y ∈ Set.univ ∧ u y = c} p₀ =
      connectedComponentIn {x : E₂ | u x = c} p₀ := by rw [hZ_eq]
  have hZc' : IsCompact {y ∈ (Set.univ : Set E₂) | u y = c} := hZ_eq ▸ hZc
  have hreg' : ∀ y ∈ (Set.univ : Set E₂), u y = c → fderiv ℝ u y ≠ 0 := by
    intro y _ hy hf
    apply hreg y hy
    rw [← (InnerProductSpace.toDual ℝ E₂).injective.eq_iff, toDual_gradient, map_zero]
    exact hf
  have hp₀' : p₀ ∈ {y ∈ (Set.univ : Set E₂) | u y = c} := ⟨Set.mem_univ p₀, hp₀⟩
  have hΓc : IsCompact (connectedComponentIn {y ∈ (Set.univ : Set E₂) | u y = c} p₀) :=
    Manifold.isCompact_connectedComponentIn_of_isCompact hZc' p₀
  obtain ⟨_, hΓconn, hΓsub⟩ :=
    isEmbeddedSubmanifold_connectedComponentIn_levelSet
      finrank_euclideanSpace_fin isOpen_univ (by norm_num) hu.contDiffOn hreg' hp₀'
  have hsep := jordanCurve_separation_of_isEmbeddedSubmanifold
    finrank_euclideanSpace_fin hΓc hΓconn hΓsub
  obtain ⟨x₀, hx₀, hx₀_fd⟩ :=
    exists_fderiv_eq_zero_in_jordanInterior_levelSet
      finrank_euclideanSpace_fin isOpen_univ (by norm_num) hu.contDiffOn hreg' hp₀' hΓc
      (subset_univ _)
  have hx₀_grad : gradient u x₀ = 0 := by
    rw [← (InnerProductSpace.toDual ℝ E₂).injective.eq_iff, toDual_gradient, map_zero]
    exact hx₀_fd
  rw [hΓ_eq] at hΓc hΓconn hΓsub hsep hx₀
  exact ⟨hΓc, hΓconn, hΓsub, hsep.1, ⟨hsep.2.1.1, hsep.2.1.2.1⟩, hsep.2.2.1,
    hsep.2.2.2.1, hsep.2.2.2.2, ⟨x₀, hx₀, hx₀_grad⟩⟩

end RegularLevelSets

/-! ### 4. Concrete Witness and Sharpness Counterexamples -/

section Witnesses

private theorem isConnected_sphere_eucl_two {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact (isPathConnected_sphere hrank 0 hr.le).isConnected

/-- **Positive witness**: the unit circle `S(0, 1) ⊆ EuclideanSpace ℝ (Fin 2)` is the regular
zero level set of `u x = ‖x‖ ^ 2 - 1` (`ContDiff ℝ 2 u`), with `jordanInterior S = ball 0 1`,
`jordanExterior S = {x | 1 < ‖x‖}`, boundary `S`, and interior critical point `0`. -/
theorem unitCircle_jordanSeparation :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let u : E₂ → ℝ := fun x ↦ ‖x‖ ^ 2 - 1
    let S : Set E₂ := Metric.sphere (0 : E₂) 1
    {x : E₂ | u x = 0} = S ∧
      ContDiff ℝ 2 u ∧
      (∀ x ∈ S, gradient u x ≠ 0) ∧
      IsCompact S ∧ IsConnected S ∧ IsEmbeddedSubmanifold 𝓘(ℝ, E₂) 2 1 S ∧
      jordanInterior S = Metric.ball (0 : E₂) 1 ∧
      jordanExterior S = {x : E₂ | 1 < ‖x‖} ∧
      frontier (Metric.ball (0 : E₂) 1) = S ∧
      frontier {x : E₂ | 1 < ‖x‖} = S ∧
      (0 : E₂) ∈ Metric.ball (0 : E₂) 1 ∧ gradient u 0 = 0 := by
  intro E₂ u S
  have hZ : {x : E₂ | u x = 0} = S := by
    ext x
    simp only [u, S, mem_ofPred_eq, Metric.mem_sphere, dist_zero_right, sub_eq_zero,
      sq_eq_one_iff]
    exact ⟨fun h ↦ h.resolve_right (by linarith [norm_nonneg x]), fun h ↦ Or.inl h⟩
  have hu : ContDiff ℝ 2 u :=
    ((contDiff_norm_sq ℝ).sub contDiff_const).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have hfd : ∀ x : E₂, fderiv ℝ u x = 2 • innerSL ℝ x := fun x ↦
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1).fderiv
  have hgrad : ∀ x : E₂, gradient u x = (2 : ℝ) • x := fun x ↦ by
    apply (InnerProductSpace.toDual ℝ E₂).injective
    rw [toDual_gradient, hfd x]
    ext v
    simp [innerSL_apply_apply]
  have hreg_grad : ∀ x ∈ S, gradient u x ≠ 0 := by
    intro x hx hgx
    rw [hgrad x, smul_eq_zero] at hgx
    rcases hgx with h2 | hx0
    · norm_num at h2
    · simp only [S, Metric.mem_sphere, dist_zero_right, hx0, norm_zero] at hx
      norm_num at hx
  have hreg : ∀ x ∈ (Set.univ : Set E₂), u x = 0 → fderiv ℝ u x ≠ 0 := by
    intro x _ hx hf
    apply hreg_grad x (hZ ▸ hx)
    rw [← (InnerProductSpace.toDual ℝ E₂).injective.eq_iff, toDual_gradient, map_zero]
    exact hf
  have hSc : IsCompact S := isCompact_sphere 0 1
  have hSconn : IsConnected S := isConnected_sphere_eucl_two zero_lt_one
  have hSsub : IsEmbeddedSubmanifold 𝓘(ℝ, E₂) 2 1 S := by
    have h := Manifold.isEmbeddedSubmanifold_setOf_mem_and_eq_of_fderiv_ne_zero
      (by rw [finrank_euclideanSpace_fin]; norm_num) isOpen_univ
      (by norm_num) hu.contDiffOn hreg
    have hset : {y : E₂ | y ∈ Set.univ ∧ u y = 0} = S := by rw [← hZ]; ext x; simp
    rwa [finrank_euclideanSpace_fin, hset] at h
  have hball_fr : frontier (Metric.ball (0 : E₂) 1) = S := frontier_ball 0 one_ne_zero
  have hIn_eq : jordanInterior S = Metric.ball (0 : E₂) 1 :=
    (eq_jordanInterior_of_isOpen_isBounded_frontier_eq finrank_euclideanSpace_fin
      hSc hSconn hSsub Metric.isOpen_ball ⟨0, Metric.mem_ball_self zero_lt_one⟩
      Metric.isBounded_ball hball_fr).symm
  have hOut_eq : jordanExterior S = {x : E₂ | 1 < ‖x‖} := by
    ext x
    have htri : x ∈ jordanInterior S ∨ x ∈ S ∨ x ∈ jordanExterior S := by
      have huniv : x ∈ jordanInterior S ∪ S ∪ jordanExterior S :=
        jordanInterior_union_self_union_jordanExterior S ▸ Set.mem_univ x
      simpa only [mem_union, or_assoc] using huniv
    constructor
    · intro hxOut
      by_contra hle
      rw [mem_ofPred_eq, not_lt] at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact disjoint_left.mp (disjoint_jordanInterior_jordanExterior S)
          (hIn_eq ▸ Metric.mem_ball.mpr (by simpa [dist_zero_right] using hlt)) hxOut
      · exact disjoint_left.mp (disjoint_self_jordanExterior S)
          (Metric.mem_sphere.mpr (by simpa [dist_zero_right] using heq)) hxOut
    · intro hxgt
      rcases htri with hxIn | hxS | hxOut
      · rw [hIn_eq, Metric.mem_ball, dist_zero_right] at hxIn
        exact False.elim (lt_asymm hxgt hxIn)
      · rw [Metric.mem_sphere, dist_zero_right] at hxS
        exact False.elim (ne_of_gt hxgt hxS)
      · exact hxOut
  have hOut_fr : frontier {x : E₂ | 1 < ‖x‖} = S :=
    hOut_eq ▸ frontier_jordanExterior_of_isEmbeddedSubmanifold
      finrank_euclideanSpace_fin hSc hSconn hSsub
  refine ⟨hZ, hu, hreg_grad, hSc, hSconn, hSsub, hIn_eq, hOut_eq, hball_fr, hOut_fr,
    Metric.mem_ball_self zero_lt_one, ?_⟩
  rw [hgrad 0, smul_zero]

/-- **Nonemptiness sharpness**: `∅ ⊆ EuclideanSpace ℝ (Fin 2)` is a compact `1`-dimensional
`C^2` embedded submanifold, yet `(∅ : Set E₂)ᶜ` is connected and has `1` connected
component. -/
theorem empty_isEmbeddedSubmanifold_compl_connected :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    IsCompact (∅ : Set E₂) ∧
      IsEmbeddedSubmanifold 𝓘(ℝ, E₂) 2 1 (∅ : Set E₂) ∧
      IsConnected ((∅ : Set E₂)ᶜ) ∧
      Nat.card (ConnectedComponents ↥((∅ : Set E₂)ᶜ)) = 1 := by
  intro E₂
  have hconn : IsConnected ((∅ : Set E₂)ᶜ) := by
    rw [compl_empty]
    exact isConnected_univ
  have : ConnectedSpace ↥((∅ : Set E₂)ᶜ) := isConnected_iff_connectedSpace.mp hconn
  exact ⟨isCompact_empty,
    Manifold.isEmbeddedSubmanifold_empty 𝓘(ℝ, E₂) 2 (by rw [finrank_euclideanSpace_fin]; norm_num),
    hconn, Nat.card_unique⟩

private theorem isConnected_radial_eucl_two {I : Set ℝ} (hIc : IsConnected I)
    (hIpos : ∀ r ∈ I, 0 < r) :
    IsConnected {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ∈ I} := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  have hprod : IsConnected (I ×ˢ Metric.sphere (0 : E₂) 1) :=
    hIc.prod (isConnected_sphere_eucl_two zero_lt_one)
  have himg : (fun p : ℝ × E₂ ↦ p.1 • p.2) '' (I ×ˢ Metric.sphere (0 : E₂) 1) =
      {x : E₂ | ‖x‖ ∈ I} := by
    ext x
    simp only [mem_image, mem_prod, Metric.mem_sphere, dist_zero_right, Prod.exists,
      mem_ofPred_eq]
    refine ⟨?_, fun hx ↦ ⟨‖x‖, ‖x‖⁻¹ • x, ⟨hx, ?_⟩, ?_⟩⟩
    · rintro ⟨r, v, ⟨hr, hv⟩, rfl⟩
      rwa [norm_smul, hv, mul_one, Real.norm_of_nonneg (hIpos r hr).le]
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ (hIpos ‖x‖ hx).ne']
    · rw [smul_smul, mul_inv_cancel₀ (hIpos ‖x‖ hx).ne', one_smul]
  rw [← himg]
  exact hprod.image _ (continuous_fst.smul continuous_snd).continuousOn

private theorem natCard_connectedComponents_of_three_cover {X : Type*} [TopologicalSpace X]
    {A B C : Set X} (hAo : IsOpen A) (hAc : IsConnected A)
    (hBo : IsOpen B) (hBc : IsConnected B)
    (hCo : IsOpen C) (hCc : IsConnected C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : A ∪ B ∪ C = Set.univ) :
    Nat.card (ConnectedComponents X) = 3 := by
  classical
  have mkClopen : ∀ {S T U : Set X}, IsOpen S → IsOpen T → IsOpen U →
      Disjoint S T → Disjoint S U → S ∪ T ∪ U = Set.univ → IsClopen S := by
    intro S T U hSo hTo hUo hST hSU hSTUc
    refine ⟨isOpen_compl_iff.mp ?_, hSo⟩
    have hcompl : Sᶜ = T ∪ U := by
      ext x; constructor
      · intro hxS
        rcases (hSTUc ▸ Set.mem_univ x : x ∈ S ∪ T ∪ U) with (hS | hT) | hU
        · exact False.elim (hxS hS)
        · exact Or.inl hT
        · exact Or.inr hU
      · rintro (hT | hU) hS
        · exact disjoint_left.mp hST hS hT
        · exact disjoint_left.mp hSU hS hU
    rw [hcompl]; exact hTo.union hUo
  have hAcl : IsClopen A := mkClopen hAo hBo hCo hAB hAC hcov
  have hBcl : IsClopen B :=
    mkClopen hBo hAo hCo hAB.symm hBC (by rw [union_comm B A]; exact hcov)
  let idx : X → Fin 3 := fun x ↦ if x ∈ A then 0 else if x ∈ B then 1 else 2
  have hidx_const : ∀ x y : X, connectedComponentSetoid X x y → idx x = idx y := by
    intro x y hxy
    have hyx : y ∈ connectedComponent x := hxy ▸ mem_connectedComponent
    have hxy' : x ∈ connectedComponent y := hxy.symm ▸ mem_connectedComponent
    have himpA : x ∈ A ↔ y ∈ A :=
      ⟨fun hx ↦ hAcl.connectedComponent_subset hx hyx,
       fun hy ↦ hAcl.connectedComponent_subset hy hxy'⟩
    have himpB : x ∈ B ↔ y ∈ B :=
      ⟨fun hx ↦ hBcl.connectedComponent_subset hx hyx,
       fun hy ↦ hBcl.connectedComponent_subset hy hxy'⟩
    simp only [idx, himpA, himpB]
  obtain ⟨a, ha⟩ := hAc.nonempty
  obtain ⟨b, hb⟩ := hBc.nonempty
  obtain ⟨c, hc⟩ := hCc.nonempty
  let toFin : ConnectedComponents X → Fin 3 := Quotient.lift idx hidx_const
  let ofFin : Fin 3 → ConnectedComponents X := fun i ↦
    if i = 0 then ConnectedComponents.mk a
    else if i = 1 then ConnectedComponents.mk b else ConnectedComponents.mk c
  have heq : ConnectedComponents X ≃ Fin 3 :=
    { toFun := toFin
      invFun := ofFin
      left_inv := fun q ↦ by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
        change ofFin (idx x) = ConnectedComponents.mk x
        by_cases hxA : x ∈ A
        · simp only [idx, hxA, ↓reduceIte, ofFin]
          exact ConnectedComponents.coe_eq_coe.mpr
            (connectedComponent_eq (hAc.isPreconnected.subset_connectedComponent ha hxA))
        · by_cases hxB : x ∈ B
          · simp only [idx, hxA, hxB, ↓reduceIte, ofFin]
            exact ConnectedComponents.coe_eq_coe.mpr
              (connectedComponent_eq (hBc.isPreconnected.subset_connectedComponent hb hxB))
          · have hxC : x ∈ C := by
              rcases (hcov ▸ Set.mem_univ x : x ∈ A ∪ B ∪ C) with (hA | hB) | hC
              · exact False.elim (hxA hA)
              · exact False.elim (hxB hB)
              · exact hC
            simp only [idx, hxA, hxB, ↓reduceIte, ofFin]
            exact ConnectedComponents.coe_eq_coe.mpr
              (connectedComponent_eq (hCc.isPreconnected.subset_connectedComponent hc hxC))
      right_inv := fun i ↦ by
        fin_cases i
        · change idx a = 0; simp [idx, ha]
        · have hbnA : b ∉ A := fun hbA ↦ disjoint_left.mp hAB hbA hb
          change idx b = 1; simp [idx, hbnA, hb]
        · have hcnA : c ∉ A := fun hcA ↦ disjoint_left.mp hAC hcA hc
          have hcnB : c ∉ B := fun hcB ↦ disjoint_left.mp hBC hcB hc
          change idx c = 2; simp [idx, hcnA, hcnB] }
  rw [Nat.card_congr heq, Nat.card_fin]

/-- **Connectedness sharpness**: `Γ = S(0, 1) ∪ S(0, 2) ⊆ EuclideanSpace ℝ (Fin 2)` is a
nonempty compact `1`-dimensional `C^2` embedded submanifold (zero locus of
`(‖x‖ ^ 2 - 1) * (‖x‖ ^ 2 - 4)`), yet `Γᶜ` has `3` connected open components: `B(0, 1)`,
`{x | 1 < ‖x‖ ∧ ‖x‖ < 2}`, and `{x | 2 < ‖x‖}`. -/
theorem concentricCircles_isEmbeddedSubmanifold_compl_three_components :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let Γ : Set E₂ := Metric.sphere (0 : E₂) 1 ∪ Metric.sphere (0 : E₂) 2
    let U₁ : Set E₂ := Metric.ball (0 : E₂) 1
    let U₂ : Set E₂ := {x : E₂ | 1 < ‖x‖ ∧ ‖x‖ < 2}
    let U₃ : Set E₂ := {x : E₂ | 2 < ‖x‖}
    Γ.Nonempty ∧ IsCompact Γ ∧ IsEmbeddedSubmanifold 𝓘(ℝ, E₂) 2 1 Γ ∧
      IsOpen U₁ ∧ IsConnected U₁ ∧ IsOpen U₂ ∧ IsConnected U₂ ∧
      IsOpen U₃ ∧ IsConnected U₃ ∧
      Disjoint U₁ U₂ ∧ Disjoint U₁ U₃ ∧ Disjoint U₂ U₃ ∧
      U₁ ∪ U₂ ∪ U₃ = Γᶜ ∧
      Nat.card (ConnectedComponents ↥(Γᶜ)) = 3 := by
  intro E₂ Γ U₁ U₂ U₃
  let u : E₂ → ℝ := fun x ↦ (‖x‖ ^ 2 - 1) * (‖x‖ ^ 2 - 4)
  have hZ : {y : E₂ | y ∈ Set.univ ∧ u y = 0} = Γ := by
    ext x
    simp only [u, Γ, mem_ofPred_eq, mem_univ, true_and, mem_union, Metric.mem_sphere,
      dist_zero_right, mul_eq_zero, sub_eq_zero]
    constructor
    · rintro (h | h)
      · left; nlinarith [norm_nonneg x]
      · right; nlinarith [norm_nonneg x]
    · rintro (h | h)
      · left; rw [h]; norm_num
      · right; rw [h]; norm_num
  have hu : ContDiff ℝ 2 u :=
    (((contDiff_norm_sq ℝ).sub contDiff_const).mul
      ((contDiff_norm_sq ℝ).sub contDiff_const)).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have hreg : ∀ x ∈ (Set.univ : Set E₂), u x = 0 → fderiv ℝ u x ≠ 0 := by
    intro x _ hx hf
    have hf1 : HasFDerivAt (fun y : E₂ ↦ ‖y‖ ^ 2 - 1) (2 • innerSL ℝ x) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1
    have hf2 : HasFDerivAt (fun y : E₂ ↦ ‖y‖ ^ 2 - 4) (2 • innerSL ℝ x) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 4
    have hfd_eq : fderiv ℝ u x =
        (‖x‖ ^ 2 - 1) • (2 • innerSL ℝ x) + (‖x‖ ^ 2 - 4) • (2 • innerSL ℝ x) :=
      (hf1.mul hf2).fderiv
    have heval : fderiv ℝ u x x = 2 * (2 * ‖x‖ ^ 2 - 5) * ‖x‖ ^ 2 := by
      rw [hfd_eq]
      simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
        real_inner_self_eq_norm_sq]
      ring
    rw [hf, zero_apply] at heval
    rcases (hZ ▸ ⟨Set.mem_univ x, hx⟩ : x ∈ Γ) with h1 | h2
    · rw [Metric.mem_sphere, dist_zero_right] at h1; rw [h1] at heval; norm_num at heval
    · rw [Metric.mem_sphere, dist_zero_right] at h2; rw [h2] at heval; norm_num at heval
  have hΓsub : IsEmbeddedSubmanifold 𝓘(ℝ, E₂) 2 1 Γ := by
    have h := Manifold.isEmbeddedSubmanifold_setOf_mem_and_eq_of_fderiv_ne_zero
      (by rw [finrank_euclideanSpace_fin]; norm_num) isOpen_univ (by norm_num) hu.contDiffOn hreg
    rwa [finrank_euclideanSpace_fin, hZ] at h
  have hΓne : Γ.Nonempty := ⟨EuclideanSpace.single 0 1, Or.inl (by
    rw [Metric.mem_sphere, dist_zero_right]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0)⟩
  have hΓc : IsCompact Γ := (isCompact_sphere 0 1).union (isCompact_sphere 0 2)
  have hU₁_open : IsOpen U₁ := Metric.isOpen_ball
  have hU₁_conn : IsConnected U₁ :=
    (convex_ball (0 : E₂) 1).isConnected ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hU₂_open : IsOpen U₂ :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hU₂_conn : IsConnected U₂ :=
    isConnected_radial_eucl_two (isConnected_Ioo (by norm_num)) fun _ hr ↦ lt_trans zero_lt_one hr.1
  have hU₃_open : IsOpen U₃ := isOpen_lt continuous_const continuous_norm
  have hU₃_conn : IsConnected U₃ :=
    isConnected_radial_eucl_two isConnected_Ioi fun _ hr ↦ lt_trans (by norm_num) hr
  have hd12 : Disjoint U₁ U₂ := disjoint_left.mpr fun x h1 h2 ↦ by
    rw [Metric.mem_ball, dist_zero_right] at h1; linarith [h2.1]
  have hd13 : Disjoint U₁ U₃ := disjoint_left.mpr fun x h1 h3 ↦ by
    rw [Metric.mem_ball, dist_zero_right] at h1; linarith [show (2 : ℝ) < ‖x‖ from h3]
  have hd23 : Disjoint U₂ U₃ := disjoint_left.mpr fun x h2 h3 ↦ by
    linarith [h2.2, show (2 : ℝ) < ‖x‖ from h3]
  have hunion : U₁ ∪ U₂ ∪ U₃ = Γᶜ := by
    ext x
    simp only [U₁, U₂, U₃, Γ, mem_union, Metric.mem_ball, dist_zero_right, mem_ofPred_eq,
      mem_compl_iff, Metric.mem_sphere, not_or]
    constructor
    · rintro ((h | ⟨h1, h2⟩) | h)
      · exact ⟨ne_of_lt h, ne_of_lt (by linarith)⟩
      · exact ⟨ne_of_gt h1, ne_of_lt h2⟩
      · exact ⟨ne_of_gt (by linarith), ne_of_gt h⟩
    · rintro ⟨hn1, hn2⟩
      rcases lt_or_gt_of_ne hn1 with hlt1 | hgt1
      · exact Or.inl (Or.inl hlt1)
      · rcases lt_or_gt_of_ne hn2 with hlt2 | hgt2
        · exact Or.inl (Or.inr ⟨hgt1, hlt2⟩)
        · exact Or.inr hgt2
  have hcard : Nat.card (ConnectedComponents ↥(Γᶜ)) = 3 := by
    let val : ↥(Γᶜ) → E₂ := Subtype.val
    let A : Set ↥(Γᶜ) := val ⁻¹' U₁
    let B : Set ↥(Γᶜ) := val ⁻¹' U₂
    let C : Set ↥(Γᶜ) := val ⁻¹' U₃
    have hsub1 : U₁ ⊆ Γᶜ := hunion ▸ subset_union_left.trans subset_union_left
    have hsub2 : U₂ ⊆ Γᶜ := hunion ▸ subset_union_right.trans subset_union_left
    have hsub3 : U₃ ⊆ Γᶜ := hunion ▸ subset_union_right
    have himgA : val '' A = U₁ :=
      (Subtype.image_preimage_val _ _).trans (inter_eq_self_of_subset_right hsub1)
    have himgB : val '' B = U₂ :=
      (Subtype.image_preimage_val _ _).trans (inter_eq_self_of_subset_right hsub2)
    have himgC : val '' C = U₃ :=
      (Subtype.image_preimage_val _ _).trans (inter_eq_self_of_subset_right hsub3)
    have hAc : IsConnected A :=
      ⟨let ⟨x, hx⟩ := hU₁_conn.nonempty; ⟨⟨x, hsub1 hx⟩, hx⟩,
        Topology.IsInducing.subtypeVal.isPreconnected_image.mp
          (himgA.symm ▸ hU₁_conn.isPreconnected)⟩
    have hBc : IsConnected B :=
      ⟨let ⟨x, hx⟩ := hU₂_conn.nonempty; ⟨⟨x, hsub2 hx⟩, hx⟩,
        Topology.IsInducing.subtypeVal.isPreconnected_image.mp
          (himgB.symm ▸ hU₂_conn.isPreconnected)⟩
    have hCc : IsConnected C :=
      ⟨let ⟨x, hx⟩ := hU₃_conn.nonempty; ⟨⟨x, hsub3 hx⟩, hx⟩,
        Topology.IsInducing.subtypeVal.isPreconnected_image.mp
          (himgC.symm ▸ hU₃_conn.isPreconnected)⟩
    have hcov : A ∪ B ∪ C = Set.univ := by
      ext ⟨x, hx⟩
      have hx' : x ∈ U₁ ∪ U₂ ∪ U₃ := hunion.symm ▸ hx
      simpa [A, B, C, val] using hx'
    exact natCard_connectedComponents_of_three_cover
      (hU₁_open.preimage continuous_subtype_val) hAc
      (hU₂_open.preimage continuous_subtype_val) hBc
      (hU₃_open.preimage continuous_subtype_val) hCc
      (hd12.preimage val) (hd13.preimage val) (hd23.preimage val) hcov
  exact ⟨hΓne, hΓc, hΓsub, hU₁_open, hU₁_conn, hU₂_open, hU₂_conn, hU₃_open, hU₃_conn,
    hd12, hd13, hd23, hunion, hcard⟩

/-- **Compactness sharpness**: the coordinate axis `Γ = {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0}`
is a nonempty connected `1`-dimensional `C^2` embedded submanifold of `ℝ^2`, yet both connected
open components `{x | 0 < x 0}` and `{x | x 0 < 0}` of `Γᶜ` are unbounded. -/
theorem coordAxis_isEmbeddedSubmanifold_compl_unbounded_components :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let Γ : Set E₂ := {x : E₂ | x 0 = 0}
    let Hpos : Set E₂ := {x : E₂ | 0 < x 0}
    let Hneg : Set E₂ := {x : E₂ | x 0 < 0}
    Γ.Nonempty ∧ IsConnected Γ ∧ IsEmbeddedSubmanifold 𝓘(ℝ, E₂) 2 1 Γ ∧
      IsOpen Hpos ∧ IsConnected Hpos ∧ ¬ Bornology.IsBounded Hpos ∧
      IsOpen Hneg ∧ IsConnected Hneg ∧ ¬ Bornology.IsBounded Hneg ∧
      Disjoint Hpos Hneg ∧ Hpos ∪ Hneg = Γᶜ := by
  intro E₂ Γ Hpos Hneg
  let ℓ : E₂ →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hℓ_apply : ∀ x : E₂, ℓ x = x 0 := fun _ ↦ rfl
  let e₀ : E₂ := EuclideanSpace.single 0 1
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have hℓ_ne : ℓ ≠ 0 := fun h0 ↦ by
    have heval : ℓ e₀ = 0 := by rw [h0]; rfl
    rw [hℓ_apply, he₀_0] at heval; norm_num at heval
  have hZ : {y : E₂ | y ∈ Set.univ ∧ ℓ y = 0} = Γ := by ext x; simp [hℓ_apply, Γ]
  have hreg : ∀ y ∈ (Set.univ : Set E₂), ℓ y = 0 → fderiv ℝ ℓ y ≠ 0 := fun y _ _ ↦ by
    rw [ℓ.fderiv]; exact hℓ_ne
  have hΓsub : IsEmbeddedSubmanifold 𝓘(ℝ, E₂) 2 1 Γ := by
    have h := Manifold.isEmbeddedSubmanifold_setOf_mem_and_eq_of_fderiv_ne_zero
      (r := 2) (by rw [finrank_euclideanSpace_fin]; norm_num) isOpen_univ
      (by norm_num) ℓ.contDiff.contDiffOn hreg
    rwa [finrank_euclideanSpace_fin, hZ] at h
  have hΓconv : Convex ℝ Γ := fun x hx y hy a b _ _ _ ↦ by
    change a * x 0 + b * y 0 = 0
    change x 0 = 0 at hx; change y 0 = 0 at hy
    rw [hx, hy]; ring
  have hΓconn : IsConnected Γ := hΓconv.isConnected ⟨0, by simp [Γ]⟩
  have hHpos_open : IsOpen Hpos := isOpen_lt continuous_const ℓ.continuous
  have hHneg_open : IsOpen Hneg := isOpen_lt ℓ.continuous continuous_const
  have hHpos_conv : Convex ℝ Hpos := fun x hx y hy a b ha hb hab ↦ by
    change 0 < a * x 0 + b * y 0; change 0 < x 0 at hx; change 0 < y 0 at hy
    rcases eq_or_lt_of_le ha with rfl | _
    · rw [zero_add] at hab; rw [hab]; nlinarith
    · nlinarith
  have hHneg_conv : Convex ℝ Hneg := fun x hx y hy a b ha hb hab ↦ by
    change a * x 0 + b * y 0 < 0; change x 0 < 0 at hx; change y 0 < 0 at hy
    rcases eq_or_lt_of_le ha with rfl | _
    · rw [zero_add] at hab; rw [hab]; nlinarith
    · nlinarith
  have hHpos_conn : IsConnected Hpos :=
    hHpos_conv.isConnected ⟨e₀, by change 0 < e₀ 0; linarith [he₀_0]⟩
  have hHneg_conn : IsConnected Hneg :=
    hHneg_conv.isConnected ⟨-e₀, by change (-e₀) 0 < 0; change -(e₀ 0) < 0; linarith [he₀_0]⟩
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have hHpos_unbdd : ¬ Bornology.IsBounded Hpos := by
    rintro hb; obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    let p : E₂ := (max R 0 + 1) • e₀
    have hp : p ∈ Hpos := by
      change 0 < (max R 0 + 1) * e₀ 0; rw [he₀_0, mul_one]; linarith [le_max_right R 0]
    have hnorm : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hp
    have hnorm_eq : ‖p‖ = max R 0 + 1 := by
      rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by linarith [le_max_right R 0])]
    linarith [le_max_left R 0]
  have hHneg_unbdd : ¬ Bornology.IsBounded Hneg := by
    rintro hb; obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    let p : E₂ := (-(max R 0 + 1)) • e₀
    have hp : p ∈ Hneg := by
      change (-(max R 0 + 1)) * e₀ 0 < 0; rw [he₀_0, mul_one]; linarith [le_max_right R 0]
    have hnorm : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hp
    have hnorm_eq : ‖p‖ = max R 0 + 1 := by
      rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (by linarith [le_max_right R 0])]
    linarith [le_max_left R 0]
  have hdisj : Disjoint Hpos Hneg := disjoint_left.mpr fun x h1 h2 ↦
    lt_asymm (show 0 < x 0 from h1) (show x 0 < 0 from h2)
  have hunion : Hpos ∪ Hneg = Γᶜ := by
    ext x
    simp only [Hpos, Hneg, Γ, mem_union, mem_ofPred_eq, mem_compl_iff]
    exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
  exact ⟨hΓconn.nonempty, hΓconn, hΓsub, hHpos_open, hHpos_conn, hHpos_unbdd,
    hHneg_open, hHneg_conn, hHneg_unbdd, hdisj, hunion⟩

/-- **Dimension-`1` sharpness**: the singleton `{0} ⊆ EuclideanSpace ℝ (Fin 2)` is a nonempty
compact connected `0`-dimensional `C^2` embedded submanifold of `ℝ^2`, yet `{0}ᶜ` is
path-connected and has only `1` connected component. -/
theorem singleton_zero_isEmbeddedSubmanifold_compl_connected :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let Γ : Set E₂ := {0}
    Γ.Nonempty ∧ IsCompact Γ ∧ IsConnected Γ ∧
      IsEmbeddedSubmanifold 𝓘(ℝ, E₂) 2 0 Γ ∧
      IsPathConnected Γᶜ ∧ IsConnected Γᶜ ∧
      Nat.card (ConnectedComponents ↥(Γᶜ)) = 1 := by
  intro E₂ Γ
  have hrank : 1 < Module.rank ℝ E₂ := by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hpc : IsPathConnected Γᶜ := isPathConnected_compl_singleton_of_one_lt_rank hrank 0
  have hconn : IsConnected Γᶜ := hpc.isConnected
  have : ConnectedSpace ↥(Γᶜ) := isConnected_iff_connectedSpace.mp hconn
  exact ⟨Set.singleton_nonempty 0, isCompact_singleton, isConnected_singleton,
    Manifold.isEmbeddedSubmanifold_singleton 0, hpc, hconn, Nat.card_unique⟩

end Witnesses

end PaperLib.Manifold
