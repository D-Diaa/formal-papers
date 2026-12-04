/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import PaperLib.Analysis.FreeBoundary.LongRangeSegregation
public import PaperLib.Analysis.BoundedVariation.BVCaccioppoliPerimeter
public import PaperLib.Geometry.Sphere.CapVolume
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.MeasureTheory.Covering.EssentialBoundary

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Free-Boundary Decomposition, Asymptotic Cone, and Generalized Angle for Long-Range Segregation

Canonical definitions and geometric theory for the free boundary of `K`-population long-range
segregation configurations:

1. Positivity sets `S_i`, competing unions `C_i`, internal free boundaries `∂S_i ∩ Ω`, and
   distance-`R` partner sets `Γ_i(x₀)`.
2. Decomposition of the free boundary into regular points (`|Γ_i(x₀)| = 1`) and singular points
   (`|Γ_i(x₀)| ≥ 2`), further split into Type 1 (multi-component) and Type 2 (single-component)
   singular points, plus zero-density cusp points.
3. Closed semi-spheres `S⁺(x₀; y)`, the asymptotic convex cone
   `⋂_{y ∈ Γ_i(x₀)} {p | ⟪p - x₀, y - x₀⟫ ≤ 0}`, the higher-dimensional free-boundary angle `Θ(x₀)`,
   `|S⁺(x₀; y)|_{n-1} = (ω_{n-1}/2) R^{n-1}`, angle bounds `0 ≤ Θ(x₀) ≤ ω_{n-1}/2`, and
   equality `Θ(x₀) = ω_{n-1}/2` at regular free-boundary points.
4. The bundled geometric configuration predicate `HasLongRangeSegregationGeometry` with exterior
   tangent ball disjointness `B_R(y) ∩ S_i = ∅` and two-population exclusion of Type 1 points.
5. Differentiable boundary points via uniqueness of supporting hyperplanes, together with positive
   and negative witnesses in `ℝ^2`.

All theorems are proved under standard Lean axioms with zero external axioms.

## Main declarations

* `FreeBoundary.positivitySet`, `FreeBoundary.competingUnion`, `FreeBoundary.freeBoundary`,
  `FreeBoundary.partnerSet`: segregated phase sets and partner geometry.
* `FreeBoundary.IsRegularFreeBoundaryPoint`, `FreeBoundary.IsSingularFreeBoundaryPoint`,
  `FreeBoundary.regularFreeBoundary`, `FreeBoundary.singularFreeBoundary`,
  `FreeBoundary.IsType1SingularPoint`, `FreeBoundary.IsType2SingularPoint`,
  `FreeBoundary.type1SingularFreeBoundary`, `FreeBoundary.type2SingularFreeBoundary`,
  `FreeBoundary.IsCuspFreeBoundaryPoint`, `FreeBoundary.cuspFreeBoundary`: free-boundary strata.
* `FreeBoundary.closedSemiSphere`, `FreeBoundary.asymptoticConvexCone`,
  `FreeBoundary.freeBoundaryAngle`, `FreeBoundary.euclideanHausdorffMeasure_closedSemiSphere`,
  `FreeBoundary.freeBoundaryAngle_le_half_unitSphereArea`,
  `FreeBoundary.freeBoundaryAngle_eq_half_unitSphereArea_of_regular`: generalized free-boundary
  angle and sharp bounds.
* `FreeBoundary.HasLongRangeSegregationGeometry`,
  `FreeBoundary.HasLongRangeSegregationGeometry.ball_partner_disjoint_positivitySet`,
  `FreeBoundary.type1_empty_of_two_populations`: geometric configuration API.
* `FreeBoundary.IsDifferentiableBoundaryPoint`: supporting-hyperplane differentiability.
* Positive and negative witnesses for regular points (`Θ = π`), Type 1 singular points,
  differentiable disk boundary points, and non-differentiable square corners in `ℝ^2`.
-/

public section

noncomputable section

namespace FreeBoundary

open MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace

/-! ### Phase Supports, Competing Unions, and Free-Boundary Partners -/

section PhaseSets

/-- Positivity set `S_v = {x ∈ Ω | 0 < v x}` of a function `v` inside a domain `Ω`. -/
def positivitySet {E : Type*} (Ω : Set E) (v : E → ℝ) : Set E :=
  {x ∈ Ω | 0 < v x}

/-- Definitional unfolding of `FreeBoundary.positivitySet`. -/
theorem positivitySet_def {E : Type*} (Ω : Set E) (v : E → ℝ) :
    positivitySet Ω v = {x ∈ Ω | 0 < v x} := by
  rw [positivitySet]

/-- Membership characterization for `FreeBoundary.positivitySet`. -/
@[simp, grind =]
theorem mem_positivitySet {E : Type*} {Ω : Set E} {v : E → ℝ} {x : E} :
    x ∈ positivitySet Ω v ↔ x ∈ Ω ∧ 0 < v x := by
  rw [positivitySet_def]
  rfl

/-- Competing union `C_i = ⋃_{j ≠ i} S_j` of all populations other than `i`. -/
def competingUnion {E : Type*} {K : ℕ} (Ω : Set E) (u : Fin K → E → ℝ) (i : Fin K) : Set E :=
  ⋃ j ∈ Finset.univ.erase i, positivitySet Ω (u j)

/-- Definitional unfolding of `FreeBoundary.competingUnion`. -/
theorem competingUnion_def {E : Type*} {K : ℕ} (Ω : Set E) (u : Fin K → E → ℝ) (i : Fin K) :
    competingUnion Ω u i = ⋃ j ∈ Finset.univ.erase i, positivitySet Ω (u j) := by
  rw [competingUnion]

/-- Membership characterization for `FreeBoundary.competingUnion`. -/
@[simp, grind =]
theorem mem_competingUnion {E : Type*} {K : ℕ} {Ω : Set E} {u : Fin K → E → ℝ} {i : Fin K}
    {x : E} :
    x ∈ competingUnion Ω u i ↔ ∃ j : Fin K, j ≠ i ∧ x ∈ positivitySet Ω (u j) := by
  rw [competingUnion_def, Set.mem_iUnion₂]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, exists_prop]

/-- Internal free boundary `∂S_i ∩ Ω` of population `i` inside `Ω`. -/
def freeBoundary {E : Type*} [TopologicalSpace E] {K : ℕ} (Ω : Set E) (u : Fin K → E → ℝ)
    (i : Fin K) : Set E :=
  frontier (positivitySet Ω (u i)) ∩ Ω

/-- Definitional unfolding of `FreeBoundary.freeBoundary`. -/
theorem freeBoundary_def {E : Type*} [TopologicalSpace E] {K : ℕ} (Ω : Set E)
    (u : Fin K → E → ℝ) (i : Fin K) :
    freeBoundary Ω u i = frontier (positivitySet Ω (u i)) ∩ Ω := by
  rw [freeBoundary]

/-- Membership characterization for `FreeBoundary.freeBoundary`. -/
@[simp, grind =]
theorem mem_freeBoundary {E : Type*} [TopologicalSpace E] {K : ℕ} {Ω : Set E}
    {u : Fin K → E → ℝ} {i : Fin K} {x : E} :
    x ∈ freeBoundary Ω u i ↔ x ∈ frontier (positivitySet Ω (u i)) ∧ x ∈ Ω := by
  rw [freeBoundary_def]
  rfl

/-- Partner set `Γ_i(x₀) = {y ∈ ∂C_i ∩ Ω | dist x₀ y = R}` of distance-`R` competing points. -/
def partnerSet {E : Type*} [PseudoMetricSpace E] {K : ℕ} (Ω : Set E) (R : ℝ)
    (u : Fin K → E → ℝ) (i : Fin K) (x₀ : E) : Set E :=
  {y ∈ frontier (competingUnion Ω u i) ∩ Ω | dist x₀ y = R}

/-- Definitional unfolding of `FreeBoundary.partnerSet`. -/
theorem partnerSet_def {E : Type*} [PseudoMetricSpace E] {K : ℕ} (Ω : Set E) (R : ℝ)
    (u : Fin K → E → ℝ) (i : Fin K) (x₀ : E) :
    partnerSet Ω R u i x₀ = {y ∈ frontier (competingUnion Ω u i) ∩ Ω | dist x₀ y = R} := by
  rw [partnerSet]

/-- Membership characterization for `FreeBoundary.partnerSet`. -/
@[simp, grind =]
theorem mem_partnerSet {E : Type*} [PseudoMetricSpace E] {K : ℕ} {Ω : Set E} {R : ℝ}
    {u : Fin K → E → ℝ} {i : Fin K} {x₀ y : E} :
    y ∈ partnerSet Ω R u i x₀ ↔
      y ∈ frontier (competingUnion Ω u i) ∧ y ∈ Ω ∧ dist x₀ y = R := by
  rw [partnerSet_def]
  simp only [Set.mem_sep_iff, Set.mem_inter_iff, and_assoc]

/-- For every singular-limit configuration `u`, each positivity set `positivitySet Ω (u i)` is
open. -/
theorem isOpen_positivitySet_of_isSegregationLimitConfig {n K : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ} {kind : NonlocalInteractionKind}
    {f u : Fin K → EuclideanSpace ℝ (Fin n) → ℝ} (h : IsSegregationLimitConfig Ω R kind f u)
    (i : Fin K) : IsOpen (positivitySet Ω (u i)) := by
  have hopen : IsOpen Ω := (isSegregationLimitConfig_iff.mp h).1.isOpen
  have hcont : ContinuousOn (u i) Ω := continuousOn_of_isSegregationLimitConfig h i
  have hsub : positivitySet Ω (u i) = Ω ∩ u i ⁻¹' Set.Ioi 0 := by
    ext x
    simp
  rw [hsub]
  exact hcont.isOpen_inter_preimage hopen isOpen_Ioi

end PhaseSets

/-! ### Regular, Singular, Type 1, Type 2, and Cusp Free-Boundary Strata -/

section Strata

section GeneralMetric

variable {E : Type*} [PseudoMetricSpace E] {K : ℕ}

/-- A free-boundary point `x₀ ∈ freeBoundary Ω u i` is regular if it has a unique partner
`y ∈ partnerSet Ω R u i x₀`. -/
def IsRegularFreeBoundaryPoint (Ω : Set E) (R : ℝ) (u : Fin K → E → ℝ) (i : Fin K)
    (x₀ : E) : Prop :=
  x₀ ∈ freeBoundary Ω u i ∧ ∃! y, y ∈ partnerSet Ω R u i x₀

/-- Definitional unfolding of `FreeBoundary.IsRegularFreeBoundaryPoint`. -/
theorem isRegularFreeBoundaryPoint_def (Ω : Set E) (R : ℝ) (u : Fin K → E → ℝ) (i : Fin K)
    (x₀ : E) :
    IsRegularFreeBoundaryPoint Ω R u i x₀ =
      (x₀ ∈ freeBoundary Ω u i ∧ ∃! y, y ∈ partnerSet Ω R u i x₀) := by
  rw [IsRegularFreeBoundaryPoint]

/-- Characterization of `FreeBoundary.IsRegularFreeBoundaryPoint`. -/
@[simp, grind =]
theorem isRegularFreeBoundaryPoint_iff {Ω : Set E} {R : ℝ} {u : Fin K → E → ℝ} {i : Fin K}
    {x₀ : E} :
    IsRegularFreeBoundaryPoint Ω R u i x₀ ↔
      x₀ ∈ freeBoundary Ω u i ∧ ∃! y, y ∈ partnerSet Ω R u i x₀ := by
  rw [isRegularFreeBoundaryPoint_def]

/-- A free-boundary point `x₀ ∈ freeBoundary Ω u i` is singular if it is not regular. -/
def IsSingularFreeBoundaryPoint (Ω : Set E) (R : ℝ) (u : Fin K → E → ℝ) (i : Fin K)
    (x₀ : E) : Prop :=
  x₀ ∈ freeBoundary Ω u i ∧ ¬ IsRegularFreeBoundaryPoint Ω R u i x₀

/-- Definitional unfolding of `FreeBoundary.IsSingularFreeBoundaryPoint`. -/
theorem isSingularFreeBoundaryPoint_def (Ω : Set E) (R : ℝ) (u : Fin K → E → ℝ) (i : Fin K)
    (x₀ : E) :
    IsSingularFreeBoundaryPoint Ω R u i x₀ =
      (x₀ ∈ freeBoundary Ω u i ∧ ¬ IsRegularFreeBoundaryPoint Ω R u i x₀) := by
  rw [IsSingularFreeBoundaryPoint]

/-- Characterization of `FreeBoundary.IsSingularFreeBoundaryPoint`. -/
@[simp, grind =]
theorem isSingularFreeBoundaryPoint_iff {Ω : Set E} {R : ℝ} {u : Fin K → E → ℝ} {i : Fin K}
    {x₀ : E} :
    IsSingularFreeBoundaryPoint Ω R u i x₀ ↔
      x₀ ∈ freeBoundary Ω u i ∧ ¬ (x₀ ∈ freeBoundary Ω u i ∧ ∃! y, y ∈ partnerSet Ω R u i x₀) := by
  rw [isSingularFreeBoundaryPoint_def, isRegularFreeBoundaryPoint_iff]

/-- Set of regular free-boundary points `Γ_i^{reg}`. -/
def regularFreeBoundary (Ω : Set E) (R : ℝ) (u : Fin K → E → ℝ) (i : Fin K) : Set E :=
  {x₀ | IsRegularFreeBoundaryPoint Ω R u i x₀}

/-- Definitional unfolding of `FreeBoundary.regularFreeBoundary`. -/
theorem regularFreeBoundary_def (Ω : Set E) (R : ℝ) (u : Fin K → E → ℝ) (i : Fin K) :
    regularFreeBoundary Ω R u i = {x₀ | IsRegularFreeBoundaryPoint Ω R u i x₀} := by
  rw [regularFreeBoundary]

/-- Membership characterization for `FreeBoundary.regularFreeBoundary`. -/
@[simp, grind =]
theorem mem_regularFreeBoundary {Ω : Set E} {R : ℝ} {u : Fin K → E → ℝ} {i : Fin K} {x₀ : E} :
    x₀ ∈ regularFreeBoundary Ω R u i ↔ IsRegularFreeBoundaryPoint Ω R u i x₀ := by
  rw [regularFreeBoundary_def]
  rfl

/-- Set of singular free-boundary points `Γ_i^{sin}`. -/
def singularFreeBoundary (Ω : Set E) (R : ℝ) (u : Fin K → E → ℝ) (i : Fin K) : Set E :=
  {x₀ | IsSingularFreeBoundaryPoint Ω R u i x₀}

/-- Definitional unfolding of `FreeBoundary.singularFreeBoundary`. -/
theorem singularFreeBoundary_def (Ω : Set E) (R : ℝ) (u : Fin K → E → ℝ) (i : Fin K) :
    singularFreeBoundary Ω R u i = {x₀ | IsSingularFreeBoundaryPoint Ω R u i x₀} := by
  rw [singularFreeBoundary]

/-- Membership characterization for `FreeBoundary.singularFreeBoundary`. -/
@[simp, grind =]
theorem mem_singularFreeBoundary {Ω : Set E} {R : ℝ} {u : Fin K → E → ℝ} {i : Fin K} {x₀ : E} :
    x₀ ∈ singularFreeBoundary Ω R u i ↔ IsSingularFreeBoundaryPoint Ω R u i x₀ := by
  rw [singularFreeBoundary_def]
  rfl

/-- A singular free-boundary point is of Type 1 if it lies at distance `R` from the internal
free boundaries of at least two distinct competing populations `j ≠ k`. -/
def IsType1SingularPoint (Ω : Set E) (R : ℝ) (u : Fin K → E → ℝ) (i : Fin K) (x₀ : E) : Prop :=
  x₀ ∈ singularFreeBoundary Ω R u i ∧
    ∃ j k : Fin K, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      (∃ y₁ ∈ frontier (positivitySet Ω (u j)) ∩ Ω, dist x₀ y₁ = R) ∧
      (∃ y₂ ∈ frontier (positivitySet Ω (u k)) ∩ Ω, dist x₀ y₂ = R)

/-- Definitional unfolding of `FreeBoundary.IsType1SingularPoint`. -/
theorem isType1SingularPoint_def (Ω : Set E) (R : ℝ) (u : Fin K → E → ℝ) (i : Fin K) (x₀ : E) :
    IsType1SingularPoint Ω R u i x₀ =
      (x₀ ∈ singularFreeBoundary Ω R u i ∧
        ∃ j k : Fin K, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
          (∃ y₁ ∈ frontier (positivitySet Ω (u j)) ∩ Ω, dist x₀ y₁ = R) ∧
          (∃ y₂ ∈ frontier (positivitySet Ω (u k)) ∩ Ω, dist x₀ y₂ = R)) := by
  rw [IsType1SingularPoint]

/-- Characterization of `FreeBoundary.IsType1SingularPoint`. -/
@[simp, grind =]
theorem isType1SingularPoint_iff {Ω : Set E} {R : ℝ} {u : Fin K → E → ℝ} {i : Fin K} {x₀ : E} :
    IsType1SingularPoint Ω R u i x₀ ↔
      x₀ ∈ singularFreeBoundary Ω R u i ∧
        ∃ j k : Fin K, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
          (∃ y₁ ∈ frontier (positivitySet Ω (u j)) ∩ Ω, dist x₀ y₁ = R) ∧
          (∃ y₂ ∈ frontier (positivitySet Ω (u k)) ∩ Ω, dist x₀ y₂ = R) := by
  rw [isType1SingularPoint_def]

/-- A singular free-boundary point is of Type 2 if it is not of Type 1. -/
def IsType2SingularPoint (Ω : Set E) (R : ℝ) (u : Fin K → E → ℝ) (i : Fin K) (x₀ : E) : Prop :=
  x₀ ∈ singularFreeBoundary Ω R u i ∧ ¬ IsType1SingularPoint Ω R u i x₀

/-- Definitional unfolding of `FreeBoundary.IsType2SingularPoint`. -/
theorem isType2SingularPoint_def (Ω : Set E) (R : ℝ) (u : Fin K → E → ℝ) (i : Fin K) (x₀ : E) :
    IsType2SingularPoint Ω R u i x₀ =
      (x₀ ∈ singularFreeBoundary Ω R u i ∧ ¬ IsType1SingularPoint Ω R u i x₀) := by
  rw [IsType2SingularPoint]

/-- Characterization of `FreeBoundary.IsType2SingularPoint`. -/
@[simp, grind =]
theorem isType2SingularPoint_iff {Ω : Set E} {R : ℝ} {u : Fin K → E → ℝ} {i : Fin K} {x₀ : E} :
    IsType2SingularPoint Ω R u i x₀ ↔
      x₀ ∈ singularFreeBoundary Ω R u i ∧
        ¬ (x₀ ∈ singularFreeBoundary Ω R u i ∧
          ∃ j k : Fin K, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
            (∃ y₁ ∈ frontier (positivitySet Ω (u j)) ∩ Ω, dist x₀ y₁ = R) ∧
            (∃ y₂ ∈ frontier (positivitySet Ω (u k)) ∩ Ω, dist x₀ y₂ = R)) := by
  rw [isType2SingularPoint_def, isType1SingularPoint_iff]

/-- Set of Type 1 singular free-boundary points `Γ_{i,1}^{sin}`. -/
def type1SingularFreeBoundary (Ω : Set E) (R : ℝ) (u : Fin K → E → ℝ) (i : Fin K) : Set E :=
  {x₀ | IsType1SingularPoint Ω R u i x₀}

/-- Definitional unfolding of `FreeBoundary.type1SingularFreeBoundary`. -/
theorem type1SingularFreeBoundary_def (Ω : Set E) (R : ℝ) (u : Fin K → E → ℝ) (i : Fin K) :
    type1SingularFreeBoundary Ω R u i = {x₀ | IsType1SingularPoint Ω R u i x₀} := by
  rw [type1SingularFreeBoundary]

/-- Membership characterization for `FreeBoundary.type1SingularFreeBoundary`. -/
@[simp, grind =]
theorem mem_type1SingularFreeBoundary {Ω : Set E} {R : ℝ} {u : Fin K → E → ℝ} {i : Fin K}
    {x₀ : E} :
    x₀ ∈ type1SingularFreeBoundary Ω R u i ↔ IsType1SingularPoint Ω R u i x₀ := by
  rw [type1SingularFreeBoundary_def]
  rfl

/-- Set of Type 2 singular free-boundary points `Γ_{i,2}^{sin}`. -/
def type2SingularFreeBoundary (Ω : Set E) (R : ℝ) (u : Fin K → E → ℝ) (i : Fin K) : Set E :=
  {x₀ | IsType2SingularPoint Ω R u i x₀}

/-- Definitional unfolding of `FreeBoundary.type2SingularFreeBoundary`. -/
theorem type2SingularFreeBoundary_def (Ω : Set E) (R : ℝ) (u : Fin K → E → ℝ) (i : Fin K) :
    type2SingularFreeBoundary Ω R u i = {x₀ | IsType2SingularPoint Ω R u i x₀} := by
  rw [type2SingularFreeBoundary]

/-- Membership characterization for `FreeBoundary.type2SingularFreeBoundary`. -/
@[simp, grind =]
theorem mem_type2SingularFreeBoundary {Ω : Set E} {R : ℝ} {u : Fin K → E → ℝ} {i : Fin K}
    {x₀ : E} :
    x₀ ∈ type2SingularFreeBoundary Ω R u i ↔ IsType2SingularPoint Ω R u i x₀ := by
  rw [type2SingularFreeBoundary_def]
  rfl

/-- The free boundary decomposes as the union of its regular and singular parts. -/
theorem freeBoundary_eq_regular_union_singular (Ω : Set E) (R : ℝ) (u : Fin K → E → ℝ)
    (i : Fin K) :
    freeBoundary Ω u i = regularFreeBoundary Ω R u i ∪ singularFreeBoundary Ω R u i := by
  ext x₀
  simp only [Set.mem_union, mem_regularFreeBoundary, mem_singularFreeBoundary,
    isRegularFreeBoundaryPoint_iff, isSingularFreeBoundaryPoint_iff]
  constructor
  · intro hx
    by_cases hreg : x₀ ∈ freeBoundary Ω u i ∧ ∃! y, y ∈ partnerSet Ω R u i x₀
    · exact Or.inl hreg
    · exact Or.inr ⟨hx, hreg⟩
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx

/-- The regular and singular free-boundary strata are disjoint. -/
theorem disjoint_regular_singular (Ω : Set E) (R : ℝ) (u : Fin K → E → ℝ) (i : Fin K) :
    Disjoint (regularFreeBoundary Ω R u i) (singularFreeBoundary Ω R u i) := by
  refine Set.disjoint_left.mpr fun x₀ hreg hsin ↦ ?_
  rw [mem_regularFreeBoundary, isRegularFreeBoundaryPoint_iff] at hreg
  rw [mem_singularFreeBoundary, isSingularFreeBoundaryPoint_iff] at hsin
  exact hsin.2 hreg

/-- The singular free boundary decomposes as the union of Type 1 and Type 2 singular points. -/
theorem singularFreeBoundary_eq_type1_union_type2 (Ω : Set E) (R : ℝ) (u : Fin K → E → ℝ)
    (i : Fin K) :
    singularFreeBoundary Ω R u i =
      type1SingularFreeBoundary Ω R u i ∪ type2SingularFreeBoundary Ω R u i := by
  ext x₀
  simp only [Set.mem_union, mem_type1SingularFreeBoundary, mem_type2SingularFreeBoundary,
    isType1SingularPoint_iff, isType2SingularPoint_iff]
  constructor
  · intro hx
    by_cases h1 : x₀ ∈ singularFreeBoundary Ω R u i ∧
        ∃ j k : Fin K, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
          (∃ y₁ ∈ frontier (positivitySet Ω (u j)) ∩ Ω, dist x₀ y₁ = R) ∧
          (∃ y₂ ∈ frontier (positivitySet Ω (u k)) ∩ Ω, dist x₀ y₂ = R)
    · exact Or.inl h1
    · exact Or.inr ⟨hx, h1⟩
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx

/-- The Type 1 and Type 2 singular free-boundary strata are disjoint. -/
theorem disjoint_type1_type2 (Ω : Set E) (R : ℝ) (u : Fin K → E → ℝ) (i : Fin K) :
    Disjoint (type1SingularFreeBoundary Ω R u i) (type2SingularFreeBoundary Ω R u i) := by
  refine Set.disjoint_left.mpr fun x₀ h1 h2 ↦ ?_
  rw [mem_type1SingularFreeBoundary, isType1SingularPoint_iff] at h1
  rw [mem_type2SingularFreeBoundary, isType2SingularPoint_iff] at h2
  exact h2.2 h1

/-- When `partnerSet Ω R u i x₀` is nonempty, `x₀` is a singular free-boundary point if and only
if `x₀ ∈ freeBoundary Ω u i` and `partnerSet Ω R u i x₀` contains at least two distinct points. -/
theorem isSingularFreeBoundaryPoint_iff_exists_two {Ω : Set E} {R : ℝ} {u : Fin K → E → ℝ}
    {i : Fin K} {x₀ : E} (hne : (partnerSet Ω R u i x₀).Nonempty) :
    IsSingularFreeBoundaryPoint Ω R u i x₀ ↔
      x₀ ∈ freeBoundary Ω u i ∧
        ∃ y₁ ∈ partnerSet Ω R u i x₀, ∃ y₂ ∈ partnerSet Ω R u i x₀, y₁ ≠ y₂ := by
  rw [isSingularFreeBoundaryPoint_iff]
  constructor
  · rintro ⟨hx, hnot⟩
    refine ⟨hx, ?_⟩
    obtain ⟨y₁, hy₁⟩ := hne
    by_contra hall
    push Not at hall
    exact hnot ⟨hx, y₁, hy₁, fun y₂ hy₂ ↦ (hall y₁ hy₁ y₂ hy₂).symm⟩
  · rintro ⟨hx, y₁, hy₁, y₂, hy₂, hne12⟩
    refine ⟨hx, fun ⟨_, y, _, hunique⟩ ↦ ?_⟩
    exact hne12 ((hunique y₁ hy₁).trans (hunique y₂ hy₂).symm)

end GeneralMetric

/-- A singular free-boundary point `x₀` is a cusp point if `positivitySet Ω (u i)` has Lebesgue
density `0` at `x₀`. -/
def IsCuspFreeBoundaryPoint {n K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (R : ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin K) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Prop :=
  x₀ ∈ singularFreeBoundary Ω R u i ∧
    TauCeti.HasDensityAt volume (positivitySet Ω (u i)) x₀ 0

/-- Definitional unfolding of `FreeBoundary.IsCuspFreeBoundaryPoint`. -/
theorem isCuspFreeBoundaryPoint_def {n K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (R : ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin K) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsCuspFreeBoundaryPoint Ω R u i x₀ =
      (x₀ ∈ singularFreeBoundary Ω R u i ∧
        TauCeti.HasDensityAt volume (positivitySet Ω (u i)) x₀ 0) := by
  rw [IsCuspFreeBoundaryPoint]

/-- Characterization of `FreeBoundary.IsCuspFreeBoundaryPoint`. -/
@[simp, grind =]
theorem isCuspFreeBoundaryPoint_iff {n K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    {u : Fin K → EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin K} {x₀ : EuclideanSpace ℝ (Fin n)} :
    IsCuspFreeBoundaryPoint Ω R u i x₀ ↔
      x₀ ∈ singularFreeBoundary Ω R u i ∧
        TauCeti.HasDensityAt volume (positivitySet Ω (u i)) x₀ 0 := by
  rw [isCuspFreeBoundaryPoint_def]

/-- Set of cusp free-boundary points `Γ_i^{cusp}`. -/
def cuspFreeBoundary {n K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (R : ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin K) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x₀ | IsCuspFreeBoundaryPoint Ω R u i x₀}

/-- Definitional unfolding of `FreeBoundary.cuspFreeBoundary`. -/
theorem cuspFreeBoundary_def {n K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (R : ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin K) :
    cuspFreeBoundary Ω R u i = {x₀ | IsCuspFreeBoundaryPoint Ω R u i x₀} := by
  rw [cuspFreeBoundary]

/-- Membership characterization for `FreeBoundary.cuspFreeBoundary`. -/
@[simp, grind =]
theorem mem_cuspFreeBoundary {n K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    {u : Fin K → EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin K} {x₀ : EuclideanSpace ℝ (Fin n)} :
    x₀ ∈ cuspFreeBoundary Ω R u i ↔ IsCuspFreeBoundaryPoint Ω R u i x₀ := by
  rw [cuspFreeBoundary_def]
  rfl

end Strata

/-! ### Closed Semi-Spheres, Asymptotic Convex Cones, and Free-Boundary Angle -/

section FreeBoundaryAngle

/-- Closed semi-sphere `S⁺(x₀; y) = {x ∈ sphere x₀ R | ⟪x - x₀, y - x₀⟫ ≤ 0}`. -/
def closedSemiSphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : ℝ) (x₀ y : E) : Set E :=
  {x ∈ Metric.sphere x₀ R | ⟪x - x₀, y - x₀⟫_ℝ ≤ 0}

/-- Definitional unfolding of `FreeBoundary.closedSemiSphere`. -/
theorem closedSemiSphere_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : ℝ) (x₀ y : E) :
    closedSemiSphere R x₀ y = {x ∈ Metric.sphere x₀ R | ⟪x - x₀, y - x₀⟫_ℝ ≤ 0} := by
  rw [closedSemiSphere]

/-- Membership characterization for `FreeBoundary.closedSemiSphere`. -/
@[simp, grind =]
theorem mem_closedSemiSphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} {x₀ y x : E} :
    x ∈ closedSemiSphere R x₀ y ↔ x ∈ Metric.sphere x₀ R ∧ ⟪x - x₀, y - x₀⟫_ℝ ≤ 0 := by
  rw [closedSemiSphere_def]
  rfl

/-- Asymptotic convex cone `⋂_{y ∈ Γ_i(x₀)} {p | ⟪p - x₀, y - x₀⟫ ≤ 0}` at `x₀`. -/
def asymptoticConvexCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}
    (Ω : Set E) (R : ℝ) (u : Fin K → E → ℝ) (i : Fin K) (x₀ : E) : Set E :=
  ⋂ y ∈ partnerSet Ω R u i x₀, {p : E | ⟪p - x₀, y - x₀⟫_ℝ ≤ 0}

/-- Definitional unfolding of `FreeBoundary.asymptoticConvexCone`. -/
theorem asymptoticConvexCone_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (Ω : Set E) (R : ℝ) (u : Fin K → E → ℝ) (i : Fin K) (x₀ : E) :
    asymptoticConvexCone Ω R u i x₀ =
      ⋂ y ∈ partnerSet Ω R u i x₀, {p : E | ⟪p - x₀, y - x₀⟫_ℝ ≤ 0} := by
  rw [asymptoticConvexCone]

/-- Membership characterization for `FreeBoundary.asymptoticConvexCone`. -/
@[simp, grind =]
theorem mem_asymptoticConvexCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} {Ω : Set E} {R : ℝ} {u : Fin K → E → ℝ} {i : Fin K} {x₀ p : E} :
    p ∈ asymptoticConvexCone Ω R u i x₀ ↔
      ∀ y ∈ partnerSet Ω R u i x₀, ⟪p - x₀, y - x₀⟫_ℝ ≤ 0 := by
  rw [asymptoticConvexCone_def, Set.mem_iInter₂]
  rfl

/-- Generalized higher-dimensional free-boundary angle
`Θ(x₀) = μHE[n - 1] (⋂_{y ∈ Γ_i(x₀)} S⁺(x₀; y)) / R^{n - 1}` in `ℝ^n`. -/
def freeBoundaryAngle {n K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (R : ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin K) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℝ :=
  (μHE[n - 1] (⋂ y ∈ partnerSet Ω R u i x₀, closedSemiSphere R x₀ y)).toReal / R ^ (n - 1)

/-- Unapplied definitional equality for `FreeBoundary.freeBoundaryAngle`. -/
theorem freeBoundaryAngle_def {n K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (R : ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin K) :
    freeBoundaryAngle Ω R u i = fun x₀ ↦
      (μHE[n - 1] (⋂ y ∈ partnerSet Ω R u i x₀, closedSemiSphere R x₀ y)).toReal /
        R ^ (n - 1) := by
  ext x₀
  rw [freeBoundaryAngle]

/-- Evaluation formula for `FreeBoundary.freeBoundaryAngle`. -/
@[simp, grind =]
theorem freeBoundaryAngle_apply {n K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (R : ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin K) (x₀ : EuclideanSpace ℝ (Fin n)) :
    freeBoundaryAngle Ω R u i x₀ =
      (μHE[n - 1] (⋂ y ∈ partnerSet Ω R u i x₀, closedSemiSphere R x₀ y)).toReal /
        R ^ (n - 1) := by
  rw [freeBoundaryAngle_def]

/-- When `partnerSet Ω R u i x₀` is nonempty, intersecting the sphere `Metric.sphere x₀ R` with
the asymptotic convex cone equals the intersection of closed semi-spheres over partners. -/
theorem sphere_inter_asymptoticConvexCone_eq_iInter_closedSemiSphere {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ} {Ω : Set E} {R : ℝ}
    {u : Fin K → E → ℝ} {i : Fin K} {x₀ : E} (hne : (partnerSet Ω R u i x₀).Nonempty) :
    Metric.sphere x₀ R ∩ asymptoticConvexCone Ω R u i x₀ =
      ⋂ y ∈ partnerSet Ω R u i x₀, closedSemiSphere R x₀ y := by
  ext p
  simp only [Set.mem_inter_iff, mem_asymptoticConvexCone, Set.mem_iInter, mem_closedSemiSphere]
  refine ⟨fun ⟨hp, h⟩ y hy ↦ ⟨hp, h y hy⟩, fun h ↦ ?_⟩
  obtain ⟨y₀, hy₀⟩ := hne
  exact ⟨(h y₀ hy₀).1, fun y hy ↦ (h y hy).2⟩

/-- When `partnerSet Ω R u i x₀` is nonempty, `freeBoundaryAngle` equals the normalized
`(n - 1)`-dimensional measure of `Metric.sphere x₀ R ∩ asymptoticConvexCone Ω R u i x₀`. -/
theorem freeBoundaryAngle_eq_sphere_inter_cone {n K : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ} {u : Fin K → EuclideanSpace ℝ (Fin n) → ℝ}
    {i : Fin K} {x₀ : EuclideanSpace ℝ (Fin n)} (hne : (partnerSet Ω R u i x₀).Nonempty) :
    freeBoundaryAngle Ω R u i x₀ =
      (μHE[n - 1] (Metric.sphere x₀ R ∩ asymptoticConvexCone Ω R u i x₀)).toReal /
        R ^ (n - 1) := by
  rw [freeBoundaryAngle_apply, sphere_inter_asymptoticConvexCone_eq_iInter_closedSemiSphere hne]

private lemma euclideanHausdorffMeasure_equator_eq_zero {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R)
    (x₀ y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ Metric.sphere x₀ R) :
    μHE[n - 1] {x ∈ Metric.sphere x₀ R | ⟪x - x₀, y - x₀⟫_ℝ = 0} = 0 := by
  by_cases hn1 : n = 1
  · subst hn1
    have hsub : {x ∈ Metric.sphere x₀ R | ⟪x - x₀, y - x₀⟫_ℝ = 0} = ∅ := by
      ext x
      simp only [Metric.mem_sphere, dist_eq_norm, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hx, hinner⟩
      have hprod : (y - x₀) 0 * (x - x₀) 0 = 0 := by
        simpa [PiLp.inner_apply, Fin.sum_univ_one] using hinner
      have hx_norm : ‖x - x₀‖ = |(x - x₀) 0| := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
        simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
      have hy_norm : ‖y - x₀‖ = |(y - x₀) 0| := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
        simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
      have hy_eq : ‖y - x₀‖ = R := by
        rw [← dist_eq_norm]
        exact Metric.mem_sphere.mp hy
      rcases mul_eq_zero.mp hprod with hy0 | hx0
      · rw [hy0, abs_zero] at hy_norm
        linarith
      · rw [hx0, abs_zero] at hx_norm
        linarith
    rw [hsub, measure_empty]
  · have hn2 : 2 ≤ n := by omega
    let v : EuclideanSpace ℝ (Fin n) := R⁻¹ • (y - x₀)
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ← dist_eq_norm,
        Metric.mem_sphere.mp hy, inv_mul_cancel₀ hR.ne']
    let c : ℝ := ⟪x₀, v⟫_ℝ
    have heq_set : {x ∈ Metric.sphere x₀ R | ⟪x - x₀, y - x₀⟫_ℝ = 0} =
        Metric.sphere x₀ R ∩ {x : EuclideanSpace ℝ (Fin n) | ⟪x, v⟫_ℝ = c} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hx, h0⟩
        refine ⟨hx, ?_⟩
        have hv0 : ⟪x - x₀, v⟫_ℝ = 0 := by
          simp [v, real_inner_smul_right, h0]
        rw [inner_sub_left, sub_eq_zero] at hv0
        exact hv0
      · rintro ⟨hx, hcv⟩
        refine ⟨hx, ?_⟩
        have hv0 : ⟪x - x₀, v⟫_ℝ = 0 := by
          rw [inner_sub_left, hcv, sub_self]
        rw [real_inner_smul_right, mul_eq_zero] at hv0
        exact hv0.resolve_left (inv_ne_zero hR.ne')
    have hm : μHE[n - 1]
        (Metric.sphere x₀ R ∩ {x : EuclideanSpace ℝ (Fin n) | ⟪x, v⟫_ℝ = c}) =
        (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1].restrict
          {x : EuclideanSpace ℝ (Fin n) | ⟪x, v⟫_ℝ = c}) (Metric.sphere x₀ R) := by
      rw [finrank_euclideanSpace_fin, Measure.restrict_apply isClosed_sphere.measurableSet]
    rw [heq_set, hm, TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hv c,
      Measure.map_apply (TauCeti.isometry_smul_add_coe c).continuous.measurable
        isClosed_sphere.measurableSet]
    let w₀ : EuclideanSpace ℝ (Fin n) := x₀ - c • v
    have hw₀ : w₀ ∈ (ℝ ∙ v)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv, one_pow, mul_one,
        sub_self]
    have hpre : (fun z : (ℝ ∙ v)ᗮ ↦ c • v + (z : EuclideanSpace ℝ (Fin n))) ⁻¹'
        Metric.sphere x₀ R = Metric.sphere (⟨w₀, hw₀⟩ : (ℝ ∙ v)ᗮ) R := by
      ext z
      simp only [Set.mem_preimage, Metric.mem_sphere, dist_eq_norm]
      have hsub : c • v + (z : EuclideanSpace ℝ (Fin n)) - x₀ =
          ((z - ⟨w₀, hw₀⟩ : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin n)) := by
        simp [w₀]
        abel
      rw [hsub]
      rfl
    have hdim_sum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
    rw [finrank_euclideanSpace_fin] at hdim_sum
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv
    have hspan : Module.finrank ℝ (ℝ ∙ v) = 1 := finrank_span_singleton hv_ne
    have hpos : 0 < Module.finrank ℝ (ℝ ∙ v)ᗮ := by omega
    have : Nontrivial (ℝ ∙ v)ᗮ := Module.finrank_pos_iff.mp hpos
    rw [hpre, Measure.addHaar_sphere]

/-- For `1 ≤ n`, `0 < R`, and `y ∈ Metric.sphere x₀ R`, the `(n - 1)`-dimensional Euclidean
Hausdorff measure of the closed semi-sphere `closedSemiSphere R x₀ y` equals
`ENNReal.ofReal ((Metric.unitSphereArea n / 2) * R ^ (n - 1))`. -/
theorem euclideanHausdorffMeasure_closedSemiSphere {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R)
    (x₀ y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ Metric.sphere x₀ R) :
    μHE[n - 1] (closedSemiSphere R x₀ y) =
      ENNReal.ofReal ((Metric.unitSphereArea n / 2) * R ^ (n - 1)) := by
  let Splus : Set (EuclideanSpace ℝ (Fin n)) := closedSemiSphere R x₀ y
  let Sminus : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ Metric.sphere x₀ R | 0 ≤ ⟪x - x₀, y - x₀⟫_ℝ}
  let Seq : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ Metric.sphere x₀ R | ⟪x - x₀, y - x₀⟫_ℝ = 0}
  have hunion : Splus ∪ Sminus = Metric.sphere x₀ R := by
    ext x
    simp only [Splus, Sminus, Set.mem_union, mem_closedSemiSphere, Set.mem_sep_iff]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hx ↦ (le_total ⟪x - x₀, y - x₀⟫_ℝ 0).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩)⟩
  have hinter : Splus ∩ Sminus = Seq := by
    ext x
    simp only [Splus, Sminus, Seq, Set.mem_inter_iff, mem_closedSemiSphere, Set.mem_sep_iff]
    exact ⟨fun ⟨⟨hx, h1⟩, _, h2⟩ ↦ ⟨hx, le_antisymm h1 h2⟩,
      fun ⟨hx, heq⟩ ↦ ⟨⟨hx, heq.le⟩, hx, heq.ge⟩⟩
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (ℝ ∙ (y - x₀))ᗮ
  let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ x₀ + K.reflection (x - x₀)
  have hT_iso : Isometry T := isometry_iff_dist_eq.mpr fun a b ↦ by
    simp only [T, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, K.reflection.norm_map,
      sub_sub_sub_cancel_right]
  have hT_invol : ∀ x, T (T x) = x := fun x ↦ by
    simp [T]
  have hT_inner : ∀ x, ⟪T x - x₀, y - x₀⟫_ℝ = -⟪x - x₀, y - x₀⟫_ℝ := fun x ↦ by
    have hTx : T x - x₀ = K.reflection (x - x₀) := by simp [T]
    have hrefl : K.reflection (-(y - x₀)) = y - x₀ := by
      rw [map_neg, Submodule.reflection_orthogonalComplement_singleton_eq_neg, neg_neg]
    calc ⟪T x - x₀, y - x₀⟫_ℝ
        = ⟪K.reflection (x - x₀), K.reflection (-(y - x₀))⟫_ℝ := by rw [hTx, hrefl]
      _ = ⟪x - x₀, -(y - x₀)⟫_ℝ := K.reflection.inner_map_map _ _
      _ = -⟪x - x₀, y - x₀⟫_ℝ := inner_neg_right _ _
  have himg : T '' Splus = Sminus := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_closedSemiSphere] at hz
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_sphere, dist_eq_norm, show T z - x₀ = K.reflection (z - x₀) by simp [T],
          K.reflection.norm_map]
        exact mem_sphere.mp hz.1
      · rw [hT_inner z]
        exact neg_nonneg.mpr hz.2
    · intro hx
      refine ⟨T x, ?_, hT_invol x⟩
      refine mem_closedSemiSphere.mpr ⟨?_, ?_⟩
      · rw [Metric.mem_sphere, dist_eq_norm, show T x - x₀ = K.reflection (x - x₀) by simp [T],
          K.reflection.norm_map]
        exact mem_sphere.mp hx.1
      · rw [hT_inner x]
        exact neg_nonpos.mpr hx.2
  have hμ_eq : μHE[n - 1] Sminus = μHE[n - 1] Splus := by
    rw [← himg, hT_iso.euclideanHausdorffMeasure_image Splus]
  have hSminus_meas : MeasurableSet Sminus := by
    have hc : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x - x₀, y - x₀⟫_ℝ) :=
      (continuous_sub_right x₀).inner continuous_const
    exact (isClosed_sphere.inter (isClosed_le continuous_const hc)).measurableSet
  have hsum := measure_union_add_inter Splus hSminus_meas (μ := (μHE[n - 1] :
    Measure (EuclideanSpace ℝ (Fin n))))
  rw [hunion, hinter, euclideanHausdorffMeasure_equator_eq_zero hn hR x₀ y hy, add_zero, hμ_eq,
    ← two_mul] at hsum
  have hsphere : μHE[n - 1] (Metric.sphere x₀ R) =
      2 * ENNReal.ofReal ((Metric.unitSphereArea n / 2) * R ^ (n - 1)) := by
    have hs := TauCeti.euclideanHausdorffMeasure_sphere x₀ hR
    rw [finrank_euclideanSpace_fin] at hs
    have hvol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
        ENNReal.ofReal (Metric.unitBallVolume n) := by
      rw [← Metric.volume_real_unitBall_euclideanSpace n,
        MeasureTheory.ofReal_measureReal measure_ball_lt_top.ne]
    rw [hs, hvol, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
      ← Metric.unitSphereArea_def, ← ENNReal.ofReal_pow hR.le,
      ← ENNReal.ofReal_mul (Metric.unitSphereArea_nonneg n),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [hsphere] at hsum
  have hfin : μHE[n - 1] Splus ≠ ⊤ := by
    intro htop
    have htop' : 2 * ENNReal.ofReal ((Metric.unitSphereArea n / 2) * R ^ (n - 1)) = ⊤ :=
      hsum.symm ▸ by simp [htop]
    exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top htop'
  have hnonneg : 0 ≤ (Metric.unitSphereArea n / 2) * R ^ (n - 1) :=
    mul_nonneg (div_nonneg (Metric.unitSphereArea_nonneg n) zero_le_two) (pow_nonneg hR.le _)
  have hreal : (μHE[n - 1] Splus).toReal = (Metric.unitSphereArea n / 2) * R ^ (n - 1) := by
    have hcongr := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal hnonneg] at hcongr
    linarith
  rw [← ENNReal.ofReal_toReal hfin, hreal]

/-- `freeBoundaryAngle` is nonnegative whenever `0 ≤ R`. -/
theorem freeBoundaryAngle_nonneg {n K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) {R : ℝ}
    (hR : 0 ≤ R) (u : Fin K → EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin K)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ freeBoundaryAngle Ω R u i x₀ := by
  rw [freeBoundaryAngle_apply]
  exact div_nonneg ENNReal.toReal_nonneg (pow_nonneg hR _)

/-- When `1 ≤ n`, `0 < R`, and `partnerSet Ω R u i x₀` is nonempty, `freeBoundaryAngle` is at
most half the `(n - 1)`-dimensional unit sphere area `Metric.unitSphereArea n / 2`. -/
theorem freeBoundaryAngle_le_half_unitSphereArea {n K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {R : ℝ} (hn : 1 ≤ n) (hR : 0 < R) {u : Fin K → EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin K}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hne : (partnerSet Ω R u i x₀).Nonempty) :
    freeBoundaryAngle Ω R u i x₀ ≤ Metric.unitSphereArea n / 2 := by
  obtain ⟨y₀, hy₀⟩ := hne
  have hy₀_sph : y₀ ∈ Metric.sphere x₀ R := by
    rw [Metric.mem_sphere, dist_comm]
    exact (mem_partnerSet.mp hy₀).2.2
  have hsub : (⋂ y ∈ partnerSet Ω R u i x₀, closedSemiSphere R x₀ y) ⊆
      closedSemiSphere R x₀ y₀ :=
    Set.biInter_subset_of_mem hy₀
  have hle := measure_mono hsub (μ := (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))))
  rw [euclideanHausdorffMeasure_closedSemiSphere hn hR x₀ y₀ hy₀_sph] at hle
  have hR_pow : 0 < R ^ (n - 1) := pow_pos hR _
  have hnonneg : 0 ≤ (Metric.unitSphereArea n / 2) * R ^ (n - 1) :=
    mul_nonneg (div_nonneg (Metric.unitSphereArea_nonneg n) zero_le_two) hR_pow.le
  have htoReal : (μHE[n - 1] (⋂ y ∈ partnerSet Ω R u i x₀, closedSemiSphere R x₀ y)).toReal ≤
      (Metric.unitSphereArea n / 2) * R ^ (n - 1) := by
    calc (μHE[n - 1] (⋂ y ∈ partnerSet Ω R u i x₀, closedSemiSphere R x₀ y)).toReal
        ≤ (ENNReal.ofReal ((Metric.unitSphereArea n / 2) * R ^ (n - 1))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = (Metric.unitSphereArea n / 2) * R ^ (n - 1) := ENNReal.toReal_ofReal hnonneg
  rw [freeBoundaryAngle_apply]
  exact (div_le_iff₀ hR_pow).mpr htoReal

/-- At any regular free-boundary point, `freeBoundaryAngle` equals `Metric.unitSphereArea n / 2`
when `1 ≤ n` and `0 < R`. -/
theorem freeBoundaryAngle_eq_half_unitSphereArea_of_regular {n K : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ} (hn : 1 ≤ n) (hR : 0 < R)
    {u : Fin K → EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin K} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hreg : IsRegularFreeBoundaryPoint Ω R u i x₀) :
    freeBoundaryAngle Ω R u i x₀ = Metric.unitSphereArea n / 2 := by
  obtain ⟨y₀, hy₀, hunique⟩ := (isRegularFreeBoundaryPoint_iff.mp hreg).2
  have hy₀_sph : y₀ ∈ Metric.sphere x₀ R := by
    rw [Metric.mem_sphere, dist_comm]
    exact (mem_partnerSet.mp hy₀).2.2
  have hinter : (⋂ y ∈ partnerSet Ω R u i x₀, closedSemiSphere R x₀ y) =
      closedSemiSphere R x₀ y₀ := by
    ext p
    simp only [Set.mem_iInter]
    exact ⟨fun h ↦ h y₀ hy₀, fun hp y hy ↦ (hunique y hy) ▸ hp⟩
  have hR_pow : R ^ (n - 1) ≠ 0 := (pow_pos hR _).ne'
  have hnonneg : 0 ≤ (Metric.unitSphereArea n / 2) * R ^ (n - 1) :=
    mul_nonneg (div_nonneg (Metric.unitSphereArea_nonneg n) zero_le_two) (pow_nonneg hR.le _)
  rw [freeBoundaryAngle_apply, hinter,
    euclideanHausdorffMeasure_closedSemiSphere hn hR x₀ y₀ hy₀_sph,
    ENNReal.toReal_ofReal hnonneg, mul_div_cancel_right₀ _ hR_pow]

end FreeBoundaryAngle

/-! ### Geometric Segregated Configuration Bundle -/

section GeometryBundle

/-- Bundled geometric properties of a `K`-population long-range segregation configuration on a
bounded open domain `Ω` in `ℝ^n`. -/
structure HasLongRangeSegregationGeometry {n K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (R : ℝ) (u : Fin K → EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  /-- The ambient domain `Ω` is open. -/
  isOpen_domain : IsOpen Ω
  /-- The ambient domain `Ω` is bounded. -/
  isBounded_domain : Bornology.IsBounded Ω
  /-- The interaction radius `R` is strictly positive. -/
  radius_pos : 0 < R
  /-- Each population `u i` is continuous on `Ω`. -/
  continuousOn : ∀ i, ContinuousOn (u i) Ω
  /-- Each population `u i` is nonnegative on `Ω`. -/
  nonneg : ∀ i, ∀ x ∈ Ω, 0 ≤ u i x
  /-- Each positivity set `S_i` has finite perimeter in `Ω`. -/
  finite_perimeter :
    ∀ i,
      PaperLib.MeasureTheory.HasFinitePerimeterOn volume ⟨Ω, isOpen_domain⟩
        (positivitySet Ω (u i))
  /-- Distinct positivity sets are separated by distance at least `R`. -/
  separated :
    ∀ i j, i ≠ j → ∀ x ∈ positivitySet Ω (u i), ∀ y ∈ positivitySet Ω (u j), R ≤ dist x y
  /-- Every free-boundary point has at least one competing partner at distance `R`. -/
  partner_nonempty :
    ∀ i, ∀ x₀ ∈ freeBoundary Ω u i, (partnerSet Ω R u i x₀).Nonempty

/-- Under `HasLongRangeSegregationGeometry`, every positivity set `positivitySet Ω (u i)` is
open. -/
theorem HasLongRangeSegregationGeometry.isOpen_positivitySet {n K : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ} {u : Fin K → EuclideanSpace ℝ (Fin n) → ℝ}
    (h : HasLongRangeSegregationGeometry Ω R u) (i : Fin K) :
    IsOpen (positivitySet Ω (u i)) := by
  have hsub : positivitySet Ω (u i) = Ω ∩ u i ⁻¹' Set.Ioi 0 := by
    ext x
    simp
  rw [hsub]
  exact (h.continuousOn i).isOpen_inter_preimage h.isOpen_domain isOpen_Ioi

/-- Distinct positivity sets in `HasLongRangeSegregationGeometry` are disjoint. -/
theorem HasLongRangeSegregationGeometry.disjoint_positivitySet {n K : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ} {u : Fin K → EuclideanSpace ℝ (Fin n) → ℝ}
    (h : HasLongRangeSegregationGeometry Ω R u) {i j : Fin K} (hij : i ≠ j) :
    Disjoint (positivitySet Ω (u i)) (positivitySet Ω (u j)) := by
  refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
  have hR := h.separated i j hij x hxi x hxj
  rw [dist_self] at hR
  linarith [h.radius_pos]

/-- Exterior tangent ball property: for every `y ∈ frontier (competingUnion Ω u i) ∩ Ω`, the open
ball `Metric.ball y R` is disjoint from `positivitySet Ω (u i)`. -/
theorem HasLongRangeSegregationGeometry.ball_partner_disjoint_positivitySet {n K : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ} {u : Fin K → EuclideanSpace ℝ (Fin n) → ℝ}
    (h : HasLongRangeSegregationGeometry Ω R u) {i : Fin K}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ frontier (competingUnion Ω u i) ∩ Ω) :
    Disjoint (Metric.ball y R) (positivitySet Ω (u i)) := by
  refine Set.disjoint_left.mpr fun z hz_ball hz_pos ↦ ?_
  rw [Metric.mem_ball] at hz_ball
  have hy_cl : y ∈ closure (competingUnion Ω u i) := hy.1.1
  have hδ : 0 < R - dist z y := sub_pos.mpr hz_ball
  obtain ⟨w, hw_comp, hyw⟩ := Metric.mem_closure_iff.mp hy_cl (R - dist z y) hδ
  obtain ⟨j, hji, hwj⟩ := mem_competingUnion.mp hw_comp
  have hzw : dist z w < R :=
    (dist_triangle z y w).trans_lt (by linarith [dist_comm y w])
  linarith [h.separated i j hji.symm z hz_pos w hwj]

/-- When there are only two populations (`K = 2`), the Type 1 singular free-boundary stratum is
empty. -/
theorem type1_empty_of_two_populations {E : Type*} [PseudoMetricSpace E] (Ω : Set E) (R : ℝ)
    (u : Fin 2 → E → ℝ) (i : Fin 2) :
    type1SingularFreeBoundary Ω R u i = ∅ := by
  ext x₀
  simp only [mem_type1SingularFreeBoundary, isType1SingularPoint_iff, Set.mem_empty_iff_false,
    iff_false, not_and]
  rintro _ ⟨j, k, hji, hki, hjk, _, _⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

end GeometryBundle

/-! ### Differentiable Boundary Points -/

section DifferentiableBoundary

/-- A point `x₀ ∈ frontier C` is a differentiable boundary point of `C` if `closure C` has a
unique supporting hyperplane passing through `x₀`. -/
def IsDifferentiableBoundaryPoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (x₀ : E) : Prop :=
  x₀ ∈ frontier C ∧ ∃! H : Set E, TauCeti.PDE.IsSupportingHyperplane (closure C) H ∧ x₀ ∈ H

/-- Definitional unfolding of `FreeBoundary.IsDifferentiableBoundaryPoint`. -/
theorem isDifferentiableBoundaryPoint_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (C : Set E) (x₀ : E) :
    IsDifferentiableBoundaryPoint C x₀ =
      (x₀ ∈ frontier C ∧ ∃! H : Set E, TauCeti.PDE.IsSupportingHyperplane (closure C) H ∧
        x₀ ∈ H) := by
  rw [IsDifferentiableBoundaryPoint]

/-- Characterization of `FreeBoundary.IsDifferentiableBoundaryPoint`. -/
@[simp, grind =]
theorem isDifferentiableBoundaryPoint_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} {x₀ : E} :
    IsDifferentiableBoundaryPoint C x₀ ↔
      x₀ ∈ frontier C ∧ ∃! H : Set E, TauCeti.PDE.IsSupportingHyperplane (closure C) H ∧
        x₀ ∈ H := by
  rw [isDifferentiableBoundaryPoint_def]

end DifferentiableBoundary

/-! ### Positive and Negative Witnesses in `ℝ^2` -/

section Witnesses

private lemma witness_coord_frontier {c r : ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} (hy_ball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (hy0 : y 0 = c) (dir : ℝ) (hdir : dir = 1 ∨ dir = -1) :
    y ∈ frontier {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r | 0 < dir * (x 0 - c)} := by
  let s : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r | 0 < dir * (x 0 - c)}
  have hy_notMem : y ∉ s := by
    intro hmem
    have hlt := hmem.2
    rw [hy0, sub_self, mul_zero] at hlt
    exact lt_irrefl 0 hlt
  refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun hy_int ↦ hy_notMem (interior_subset hy_int)⟩
  rw [Metric.mem_ball, dist_zero_right] at hy_ball
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set δ := min (ε / 2) ((r - ‖y‖) / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hy_ball))
  let z : EuclideanSpace ℝ (Fin 2) := y + (δ * dir) • e0
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hdir_abs : |dir| = 1 := by rcases hdir with rfl | rfl <;> norm_num
  have hz_ball : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖y + (δ * dir) • e0‖ ≤ ‖y‖ + ‖(δ * dir) • e0‖ := norm_add_le _ _
      _ = ‖y‖ + δ := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hδ, hdir_abs, mul_one, he0, mul_one]
      _ < r := by linarith [min_le_right (ε / 2) ((r - ‖y‖) / 2), hy_ball]
  have hz_sign : 0 < dir * (z 0 - c) := by
    have hz0 : z 0 = c + δ * dir := by simp [z, e0, hy0]
    have hdir_sq : dir ^ 2 = 1 := by rcases hdir with rfl | rfl <;> norm_num
    rw [hz0, show dir * (c + δ * dir - c) = δ * dir ^ 2 by ring, hdir_sq, mul_one]
    exact hδ
  refine ⟨z, ⟨hz_ball, hz_sign⟩, ?_⟩
  rw [dist_eq_norm, show y - z = -((δ * dir) • e0) by simp [z], norm_neg, norm_smul,
    Real.norm_eq_abs, abs_mul, abs_of_pos hδ, hdir_abs, mul_one, he0, mul_one]
  exact (min_le_left _ _).trans_lt (half_lt_self hε)

private lemma witness_eq_zero_of_frontier_pos {r : ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} (hy_ball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (hy_fr : y ∈ frontier {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r | 0 < x 0}) :
    y 0 = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 < 0}
    have hU_open : IsOpen U := isOpen_lt (EuclideanSpace.proj 0).continuous continuous_const
    obtain ⟨w, hw_U, hw_s⟩ := mem_closure_iff.mp hy_fr.1 U hU_open hlt
    have hw1 : w 0 < 0 := hw_U
    have hw2 : 0 < w 0 := hw_s.2
    linarith
  · let V : Set (EuclideanSpace ℝ (Fin 2)) :=
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r ∩ {x | 0 < x 0}
    have hV_open : IsOpen V :=
      isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous)
    have hV_sub : V ⊆ {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r | 0 < x 0} := fun _ hx ↦ hx
    exact hy_fr.2 (interior_maximal hV_sub hV_open ⟨hy_ball, hgt⟩)

/-- Positive witness in `ℝ^2`: the half-disk configuration `(max(0, -x₀ - 1), max(0, x₀))` on
`Metric.ball 0 4` has a regular free-boundary point at `(-1, 0)` with free-boundary angle `π`. -/
theorem exists_regularFreeBoundary_angle_pi_witness :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (R : ℝ)
      (u : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin 2)
      (x₀ : EuclideanSpace ℝ (Fin 2)),
      IsRegularFreeBoundaryPoint Ω R u i x₀ ∧ freeBoundaryAngle Ω R u i x₀ = Real.pi := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 4
  let u : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦
    if i = 0 then max 0 (-x 0 - 1) else max 0 (x 0)
  let x₀ : EuclideanSpace ℝ (Fin 2) := -EuclideanSpace.single 0 1
  have hreg : IsRegularFreeBoundaryPoint Ω 1 u 0 x₀ := by
    have hx₀_ball : x₀ ∈ Ω := by
      rw [Metric.mem_ball, dist_zero_right, norm_neg]
      norm_num [x₀]
    have hx₀_0 : x₀ 0 = -1 := by simp [x₀]
    have hx₀_1 : x₀ 1 = 0 := by simp [x₀]
    have hS0 : positivitySet Ω (u 0) =
        {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4 | 0 < (-1 : ℝ) * (x 0 - (-1))} := by
      ext x
      simp only [mem_positivitySet, Set.mem_sep_iff, u, ↓reduceIte, lt_max_iff, lt_self_iff_false,
        false_or]
      exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨hx, by linarith⟩, fun ⟨hx, hlt⟩ ↦ ⟨hx, by linarith⟩⟩
    have hC0 : competingUnion Ω u 0 =
        {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4 | 0 < x 0} := by
      ext x
      simp only [mem_competingUnion, mem_positivitySet, Set.mem_sep_iff]
      constructor
      · rintro ⟨j, hji, hx, hlt⟩
        obtain rfl : j = 1 := by fin_cases j <;> simp_all
        simp only [u, Fin.isValue, Fin.reduceEq, ↓reduceIte, lt_max_iff, lt_self_iff_false,
          false_or] at hlt
        exact ⟨hx, hlt⟩
      · rintro ⟨hx, hlt⟩
        refine ⟨1, by decide, hx, ?_⟩
        simp [u, hlt]
    have hx₀_fb : x₀ ∈ freeBoundary Ω u 0 := by
      refine mem_freeBoundary.mpr ⟨?_, hx₀_ball⟩
      rw [hS0]
      exact witness_coord_frontier hx₀_ball hx₀_0 (-1) (Or.inr rfl)
    have h0_ball : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω := Metric.mem_ball_self (by norm_num)
    have h0_part : (0 : EuclideanSpace ℝ (Fin 2)) ∈ partnerSet Ω 1 u 0 x₀ := by
      refine mem_partnerSet.mpr ⟨?_, h0_ball, ?_⟩
      · rw [hC0]
        simpa using witness_coord_frontier h0_ball rfl 1 (Or.inl rfl)
      · rw [dist_zero_right, norm_neg]
        simp
    refine isRegularFreeBoundaryPoint_iff.mpr ⟨hx₀_fb, 0, h0_part, fun y hy ↦ ?_⟩
    dsimp at hy
    rw [mem_partnerSet, hC0] at hy
    have hy0 : y 0 = 0 := witness_eq_zero_of_frontier_pos hy.2.1 hy.1
    have hdist_sq : (y 0 - x₀ 0) ^ 2 + (y 1 - x₀ 1) ^ 2 = 1 := by
      have h1 : ‖x₀ - y‖ ^ 2 = 1 := by
        rw [← dist_eq_norm, hy.2.2, one_pow]
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_two] at h1
      simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply] at h1
      linarith
    rw [hy0, hx₀_0, hx₀_1] at hdist_sq
    have hy1 : y 1 = 0 := by nlinarith
    ext k
    fin_cases k
    · exact hy0
    · exact hy1
  refine ⟨Ω, 1, u, 0, x₀, hreg, ?_⟩
  rw [freeBoundaryAngle_eq_half_unitSphereArea_of_regular (by decide) one_pos hreg,
    Metric.unitSphereArea_def, Nat.cast_ofNat, Metric.unitBallVolume_two]
  ring

/-- Positive witness in `ℝ^2`: a three-population configuration on `Metric.ball 0 4` with a
Type 1 singular free-boundary point at the origin `0`. -/
theorem exists_type1SingularPoint_witness :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (R : ℝ)
      (u : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin 3)
      (x₀ : EuclideanSpace ℝ (Fin 2)),
      IsType1SingularPoint Ω R u i x₀ := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 4
  let u : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦
    if i = 0 then max 0 (-x 0)
    else if i = 1 then max 0 (x 0 - 1)
    else max 0 (x 1 - 1)
  refine ⟨Ω, 1, u, 0, 0, ?_⟩
  have hS0 : positivitySet Ω (u 0) =
      {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4 | 0 < (-1 : ℝ) * (x 0 - 0)} := by
    ext x
    simp only [mem_positivitySet, Set.mem_sep_iff, u, ↓reduceIte, lt_max_iff, lt_self_iff_false,
      false_or]
    exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨hx, by linarith⟩, fun ⟨hx, hlt⟩ ↦ ⟨hx, by linarith⟩⟩
  have hS1 : positivitySet Ω (u 1) =
      {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4 | 0 < (1 : ℝ) * (x 0 - 1)} := by
    ext x
    simp only [mem_positivitySet, Set.mem_sep_iff, u, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      lt_max_iff, lt_self_iff_false, false_or]
    exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨hx, by linarith⟩, fun ⟨hx, hlt⟩ ↦ ⟨hx, by linarith⟩⟩
  have h0_ball : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω := Metric.mem_ball_self (by norm_num)
  have h0_fb : (0 : EuclideanSpace ℝ (Fin 2)) ∈ freeBoundary Ω u 0 := by
    refine mem_freeBoundary.mpr ⟨?_, h0_ball⟩
    rw [hS0]
    exact witness_coord_frontier h0_ball rfl (-1) (Or.inr rfl)
  let y₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let y₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hy₁_ball : y₁ ∈ Ω := by
    rw [Metric.mem_ball, dist_zero_right]
    norm_num [y₁]
  have hy₂_ball : y₂ ∈ Ω := by
    rw [Metric.mem_ball, dist_zero_right]
    norm_num [y₂]
  have hy₁_fr1 : y₁ ∈ frontier (positivitySet Ω (u 1)) ∩ Ω := by
    refine ⟨?_, hy₁_ball⟩
    rw [hS1]
    exact witness_coord_frontier hy₁_ball (by simp [y₁]) 1 (Or.inl rfl)
  have hy₂_fr2 : y₂ ∈ frontier (positivitySet Ω (u 2)) ∩ Ω := by
    refine ⟨⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun hy_int ↦ ?_⟩, hy₂_ball⟩
    · rw [Metric.mem_ball, dist_zero_right] at hy₂_ball
      set δ := min (ε / 2) ((4 - ‖y₂‖) / 2)
      have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hy₂_ball))
      let z : EuclideanSpace ℝ (Fin 2) := y₂ + δ • EuclideanSpace.single 1 1
      have hz_ball : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4 := by
        rw [Metric.mem_ball, dist_zero_right]
        calc ‖y₂ + δ • EuclideanSpace.single 1 (1 : ℝ)‖
            ≤ ‖y₂‖ + ‖δ • EuclideanSpace.single 1 (1 : ℝ)‖ := norm_add_le _ _
          _ = ‖y₂‖ + δ := by
              rw [norm_smul, Real.norm_of_nonneg hδ.le]; simp
          _ < 4 := by linarith [min_le_right (ε / 2) ((4 - ‖y₂‖) / 2), hy₂_ball]
      have hz_pos : z ∈ positivitySet Ω (u 2) := by
        refine mem_positivitySet.mpr ⟨hz_ball, ?_⟩
        have hz1 : z 1 = 1 + δ := by simp [z, y₂]
        simp only [u, Fin.isValue, Fin.reduceEq, ↓reduceIte, hz1, lt_max_iff, lt_self_iff_false,
          false_or]
        linarith
      refine ⟨z, hz_pos, ?_⟩
      have hsing : ‖(EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
      rw [dist_eq_norm, show y₂ - z = -(δ • EuclideanSpace.single 1 (1 : ℝ)) by simp [z],
        norm_neg, norm_smul, Real.norm_of_nonneg hδ.le, hsing, mul_one]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · have hy_pos := interior_subset hy_int
      rw [mem_positivitySet] at hy_pos
      have hy2_1 : y₂ 1 = 1 := by simp [y₂]
      simp [u, hy2_1] at hy_pos
  have hy₁_part : y₁ ∈ partnerSet Ω 1 u 0 0 := by
    refine mem_partnerSet.mpr ⟨⟨?_, fun hy_int ↦ ?_⟩, hy₁_ball, ?_⟩
    · rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨z, hz1, hdist⟩ := Metric.mem_closure_iff.mp hy₁_fr1.1.1 ε hε
      exact ⟨z, mem_competingUnion.mpr ⟨1, by decide, hz1⟩, hdist⟩
    · obtain ⟨j, hji, hj⟩ := mem_competingUnion.mp (interior_subset hy_int)
      rw [mem_positivitySet] at hj
      have hy1_0 : y₁ 0 = 1 := by simp [y₁]
      have hy1_1 : y₁ 1 = 0 := by simp [y₁]
      fin_cases j <;> simp_all [u]
    · rw [dist_zero_left]
      simp [y₁]
  have hy₂_part : y₂ ∈ partnerSet Ω 1 u 0 0 := by
    refine mem_partnerSet.mpr ⟨⟨?_, fun hy_int ↦ ?_⟩, hy₂_ball, ?_⟩
    · rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨z, hz2, hdist⟩ := Metric.mem_closure_iff.mp hy₂_fr2.1.1 ε hε
      exact ⟨z, mem_competingUnion.mpr ⟨2, by decide, hz2⟩, hdist⟩
    · obtain ⟨j, hji, hj⟩ := mem_competingUnion.mp (interior_subset hy_int)
      rw [mem_positivitySet] at hj
      have hy2_0 : y₂ 0 = 0 := by simp [y₂]
      have hy2_1 : y₂ 1 = 1 := by simp [y₂]
      fin_cases j <;> simp_all [u]
    · rw [dist_zero_left]
      simp [y₂]
  have hne12 : y₁ ≠ y₂ := by
    intro h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    simp [y₁, y₂] at h0
  have hsing : IsSingularFreeBoundaryPoint Ω 1 u 0 0 :=
    (isSingularFreeBoundaryPoint_iff_exists_two ⟨y₁, hy₁_part⟩).mpr
      ⟨h0_fb, y₁, hy₁_part, y₂, hy₂_part, hne12⟩
  refine isType1SingularPoint_iff.mpr ⟨mem_singularFreeBoundary.mpr hsing, 1, 2, by decide,
    by decide, by decide, ⟨y₁, hy₁_fr1, ?_⟩, ⟨y₂, hy₂_fr2, ?_⟩⟩
  · rw [dist_zero_left]; simp [y₁]
  · rw [dist_zero_left]; simp [y₂]

/-- Positive witness: `(1, 0)` is a differentiable boundary point of the unit disk in `ℝ^2`. -/
theorem isDifferentiableBoundaryPoint_unitDisk_e0 :
    IsDifferentiableBoundaryPoint (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (EuclideanSpace.single 0 1) := by
  have hx_fr : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ∈
      frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, Metric.mem_sphere,
      dist_zero_right]
    simp
  exact isDifferentiableBoundaryPoint_iff.mpr ⟨hx_fr,
    TauCeti.PDE.existsUnique_isSupportingHyperplane_of_isC1Domain
      (TauCeti.PDE.isC1Domain_ball (by decide) 0 one_pos) (convex_ball 0 1) hx_fr⟩

/-- Negative witness: the corner `(0, 0)` lies on the boundary of `[0, 1] × [0, 1]` in `ℝ^2`
and fails `IsDifferentiableBoundaryPoint`. -/
theorem not_isDifferentiableBoundaryPoint_square_corner :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1}
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier Q ∧ ¬ IsDifferentiableBoundaryPoint Q 0 := by
  intro Q
  have hQ_closed : IsClosed Q :=
    (isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj 1).continuous)
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Q := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have h0_not_int : (0 : EuclideanSpace ℝ (Fin 2)) ∉ interior Q := by
    intro hint
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hint
    let z : EuclideanSpace ℝ (Fin 2) := (-(r / 2)) • EuclideanSpace.single 0 1
    have hz_ball : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (half_pos hr)]
      simpa using half_lt_self hr
    have hz_mem : z ∈ Q := interior_subset (hr_sub hz_ball)
    have hz0 : z 0 = -(r / 2) := by simp [z]
    linarith [hz_mem.1.1]
  refine ⟨⟨subset_closure h0_mem, h0_not_int⟩, fun hdiff ↦ ?_⟩
  obtain ⟨_, H, _, hunique⟩ := isDifferentiableBoundaryPoint_iff.mp hdiff
  let q₁ : EuclideanSpace ℝ (Fin 2) := -EuclideanSpace.single 0 1
  let q₂ : EuclideanSpace ℝ (Fin 2) := -EuclideanSpace.single 1 1
  let H₁ : Set (EuclideanSpace ℝ (Fin 2)) := {z | ⟪q₁, z⟫_ℝ = 0}
  let H₂ : Set (EuclideanSpace ℝ (Fin 2)) := {z | ⟪q₂, z⟫_ℝ = 0}
  have hH₁ : TauCeti.PDE.IsSupportingHyperplane (closure Q) H₁ ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ H₁ := by
    refine ⟨(TauCeti.PDE.isSupportingHyperplane_iff (closure Q) H₁).mpr
        ⟨q₁, 0, ?_, rfl, ?_, ?_⟩, by simp [H₁]⟩
    · intro hq
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hq
      simp [q₁] at h0
    · intro z hz
      rw [hQ_closed.closure_eq] at hz
      have hinner : ⟪q₁, z⟫_ℝ = -z 0 := by simp [q₁, EuclideanSpace.inner_single_left]
      rw [hinner]
      linarith [hz.1.1]
    · exact ⟨0, by rw [hQ_closed.closure_eq]; exact h0_mem, by simp [H₁]⟩
  have hH₂ : TauCeti.PDE.IsSupportingHyperplane (closure Q) H₂ ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ H₂ := by
    refine ⟨(TauCeti.PDE.isSupportingHyperplane_iff (closure Q) H₂).mpr
        ⟨q₂, 0, ?_, rfl, ?_, ?_⟩, by simp [H₂]⟩
    · intro hq
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hq
      simp [q₂] at h0
    · intro z hz
      rw [hQ_closed.closure_eq] at hz
      have hinner : ⟪q₂, z⟫_ℝ = -z 1 := by simp [q₂, EuclideanSpace.inner_single_left]
      rw [hinner]
      linarith [hz.2.1]
    · exact ⟨0, by rw [hQ_closed.closure_eq]; exact h0_mem, by simp [H₂]⟩
  have hH_eq : H₁ = H₂ := (hunique H₁ hH₁).trans (hunique H₂ hH₂).symm
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he1_H₁ : e1 ∈ H₁ := by
    simp [H₁, q₁, e1, EuclideanSpace.inner_single_left]
  have he1_H₂ : e1 ∈ H₂ := hH_eq ▸ he1_H₁
  simp [H₂, q₂, e1, EuclideanSpace.inner_single_left] at he1_H₂

end Witnesses

end FreeBoundary
