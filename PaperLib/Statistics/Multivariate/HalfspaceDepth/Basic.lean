module

public import PaperLib.Geometry.Convex.FlagHalfspace
public import PaperLib.Statistics.Depth.HalfspaceDepth.Defs
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity

/-!
# Euclidean Halfspace Depth, Signed Halfspace Depth, and Angular Halfspace Depth

Foundational theory for Euclidean halfspace (Tukey) depth, its signed-measure extension, and
angular halfspace depth (`ahD`) on unit spheres of real inner product spaces:

1. **Euclidean & signed halfspace depth**: `halfspaceDepth_eq_iInf_closedHalfspace_sphere`
   (reusing `PaperLib.ProbabilityTheory.halfspaceDepth` from
   `PaperLib.Statistics.Depth.HalfspaceDepth.Defs`), `signedHalfspaceDepth`, `halfspaceRegion`,
   equivalence over closed halfspaces containing `x`, and Jordan lower bound.
2. **Angular halfspace depth & predicates**: `angularHalfspaceDepth`, `angularHalfspaceRegion`,
   `angularHalfspaceMaxDepth`, `angularHalfspaceMedian`, `IsRotSymmetricSphereMeasure`,
   `IsSmoothSphereMeasure`, `HasDominantHemisphere`.
3. **Invariance**: `angularHalfspaceDepth_map_unitSphereEquiv`, `radialLinearEquiv`, and
   `angularHalfspaceDepth_map_radialLinearEquiv`.
4. **Central regions & spherical convexity**: `angularHalfspaceRegion_eq_iInter_openHemisphere`,
   `isSphericalConvex_angularHalfspaceRegion_of_ne_univ`,
   `isSphericalConvex_angularHalfspaceRegion_of_iInf_lt`, and
   `iInter_closedHemisphere_subset_angularHalfspaceRegion`.
5. **Flag-halfspace attainment & `(D₄)`**: `exists_flagHalfspace_angularHalfspaceDepth_eq`,
   `angularHalfspaceDepth_eq_iInf_flagHalfspace`, `exists_flagHalfspace_min_angularHalfspaceDepth`,
   `min_angularHalfspaceDepth_neg_eq_iInf`, and `angularHalfspaceDepth_neg_eq_iInf_of_isMax`.
6. **Rotational symmetry & `(D₂)`**: `exists_linearIsometryEquiv_fix_apply_eq_of_inner_eq`,
   `angularHalfspaceDepth_eq_of_inner_eq_of_isRotSymmetric`, and
   `max_angularHalfspaceDepth_neg_of_isRotSymmetricSphereMeasure`.
7. **Nontrivial `EuclideanSpace ℝ (Fin 2)` witnesses**.

## Main declarations

* `ProbabilityTheory.halfspaceDepth_eq_iInf_closedHalfspace_sphere`,
  `ProbabilityTheory.signedHalfspaceDepth`, `ProbabilityTheory.halfspaceRegion`,
  `ProbabilityTheory.angularHalfspaceDepth`, `ProbabilityTheory.angularHalfspaceRegion`,
  `ProbabilityTheory.angularHalfspaceMaxDepth`, `ProbabilityTheory.angularHalfspaceMedian`.
* `ProbabilityTheory.IsRotSymmetricSphereMeasure`, `ProbabilityTheory.IsSmoothSphereMeasure`,
  `ProbabilityTheory.HasDominantHemisphere`, `ProbabilityTheory.radialLinearEquiv`.
* `ProbabilityTheory.angularHalfspaceDepth_map_unitSphereEquiv`,
  `ProbabilityTheory.angularHalfspaceDepth_map_radialLinearEquiv`,
  `ProbabilityTheory.angularHalfspaceRegion_eq_iInter_openHemisphere`,
  `ProbabilityTheory.isSphericalConvex_angularHalfspaceRegion_of_ne_univ`,
  `ProbabilityTheory.iInter_closedHemisphere_subset_angularHalfspaceRegion`.
* `ProbabilityTheory.exists_flagHalfspace_angularHalfspaceDepth_eq`,
  `ProbabilityTheory.angularHalfspaceDepth_eq_iInf_flagHalfspace`,
  `ProbabilityTheory.exists_flagHalfspace_min_angularHalfspaceDepth`,
  `ProbabilityTheory.min_angularHalfspaceDepth_neg_eq_iInf`,
  `ProbabilityTheory.angularHalfspaceDepth_neg_eq_iInf_of_isMax`,
  `ProbabilityTheory.max_angularHalfspaceDepth_neg_of_isRotSymmetricSphereMeasure`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory

/-! ### 1. Euclidean and Signed Halfspace Depth -/

section EuclideanDepth

private lemma neg_negPart_real_univ_le_signedMeasure {E : Type*} [MeasurableSpace E]
    (Q : SignedMeasure E) (s : Set E) :
    -(Q.toJordanDecomposition.negPart.real Set.univ) ≤ Q s := by
  by_cases hs : MeasurableSet s
  · rw [Q.apply_eq_posPart_real_sub_negPart_real hs]
    have hpos : 0 ≤ Q.toJordanDecomposition.posPart.real s := measureReal_nonneg
    have hneg : Q.toJordanDecomposition.negPart.real s ≤
        Q.toJordanDecomposition.negPart.real Set.univ := measureReal_mono (Set.subset_univ s)
    linarith
  · rw [VectorMeasure.not_measurable Q hs]; exact neg_nonpos.2 measureReal_nonneg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- For any real normed inner product space `E`, `halfspaceDepth P x` equals the infimum of
`P.real (Metric.closedHalfspace x (u : E))` over unit directions `u : Metric.sphere (0 : E) 1`. -/
theorem halfspaceDepth_eq_iInf_closedHalfspace_sphere (P : Measure E) (x : E) :
    halfspaceDepth P x =
      ⨅ u : Metric.sphere (0 : E) 1, P.real (Metric.closedHalfspace x (u : E)) := by
  have himg : Measure.real P '' closedHalfspacesThrough x =
      Set.range fun u : Metric.sphere (0 : E) 1 ↦ P.real (Metric.closedHalfspace x (u : E)) := by
    ext r
    simp only [Set.mem_image, mem_closedHalfspacesThrough_iff, Set.mem_range]
    constructor
    · rintro ⟨H, ⟨u, hu, rfl⟩, rfl⟩
      have hpos : 0 < ‖u‖ := norm_pos_iff.2 hu
      refine ⟨⟨‖u‖⁻¹ • (-u), mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
          inv_mul_cancel₀ hpos.ne'])⟩, ?_⟩
      congr 1
      ext y
      change ⟪x, ‖u‖⁻¹ • (-u)⟫ ≤ ⟪y, ‖u‖⁻¹ • (-u)⟫ ↔ ⟪y - x, u⟫ ≤ 0
      rw [real_inner_smul_right, real_inner_smul_right, inner_neg_right, inner_neg_right,
        inner_sub_left, sub_nonpos]
      have hinv : 0 < ‖u‖⁻¹ := inv_pos.2 hpos
      exact ⟨fun h ↦ by have h' := le_of_mul_le_mul_left h hinv; linarith,
        fun h ↦ mul_le_mul_of_nonneg_left (neg_le_neg h) hinv.le⟩
    · rintro ⟨u, rfl⟩
      have hu_ne : -(u : E) ≠ 0 := neg_ne_zero.2 fun h0 ↦ by
        have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1
      refine ⟨Metric.closedHalfspace x (u : E), ⟨-(u : E), hu_ne, ?_⟩, rfl⟩
      ext y
      rw [Metric.mem_closedHalfspace, Set.mem_ofPred_eq, inner_sub_left, inner_neg_right,
        inner_neg_right, sub_nonpos, neg_le_neg_iff]
  rw [halfspaceDepth_def, himg, iInf]

theorem halfspaceDepth_le_measureReal_closedHalfspace (P : Measure E) (x : E)
    (u : Metric.sphere (0 : E) 1) :
    halfspaceDepth P x ≤ P.real (Metric.closedHalfspace x (u : E)) :=
  halfspaceDepth_eq_iInf_closedHalfspace_sphere P x ▸
    ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ measureReal_nonneg⟩ u

/-- For a finite measure `P`, `halfspaceDepth P x` equals the infimum of `P.real H` over all
closed halfspaces `H` containing `x` with unit inward normal. -/
theorem halfspaceDepth_eq_iInf_closedHalfspace (P : Measure E) [IsFiniteMeasure P] (x : E) :
    halfspaceDepth P x = ⨅ H : {H : Set E // (∃ y : E, ∃ u : Metric.sphere (0 : E) 1,
      H = Metric.closedHalfspace y (u : E)) ∧ x ∈ H}, P.real H.1 := by
  by_cases hne : Nonempty (Metric.sphere (0 : E) 1)
  · have hneH : Nonempty {H : Set E // (∃ y : E, ∃ u : Metric.sphere (0 : E) 1,
        H = Metric.closedHalfspace y (u : E)) ∧ x ∈ H} := let ⟨u⟩ := hne
      ⟨⟨Metric.closedHalfspace x (u : E), ⟨x, u, rfl⟩, Metric.mem_closedHalfspace.2 le_rfl⟩⟩
    have hb : BddBelow (Set.range fun H : {H : Set E // (∃ y : E, ∃ u : Metric.sphere (0 : E) 1,
        H = Metric.closedHalfspace y (u : E)) ∧ x ∈ H} ↦ P.real H.1) :=
      ⟨0, Set.forall_mem_range.2 fun _ ↦ measureReal_nonneg⟩
    refine le_antisymm (le_ciInf fun H ↦ ?_) ?_
    · obtain ⟨⟨y, u, heq⟩, hx⟩ := H.2; rw [heq] at hx ⊢
      exact (halfspaceDepth_le_measureReal_closedHalfspace P x u).trans (measureReal_mono
        fun z hz ↦ Metric.mem_closedHalfspace.2
          ((Metric.mem_closedHalfspace.1 hx).trans (Metric.mem_closedHalfspace.1 hz)))
    · rw [halfspaceDepth_eq_iInf_closedHalfspace_sphere]
      exact le_ciInf fun u ↦ ciInf_le hb
        ⟨Metric.closedHalfspace x (u : E), ⟨x, u, rfl⟩, Metric.mem_closedHalfspace.2 le_rfl⟩
  · have hEmptyS : IsEmpty (Metric.sphere (0 : E) 1) := not_nonempty_iff.1 hne
    have hEmptyH : IsEmpty {H : Set E // (∃ y : E, ∃ u : Metric.sphere (0 : E) 1,
        H = Metric.closedHalfspace y (u : E)) ∧ x ∈ H} :=
      ⟨fun H ↦ hne ⟨H.2.1.choose_spec.choose⟩⟩
    rw [halfspaceDepth_eq_iInf_closedHalfspace_sphere, iInf, Set.range_eq_empty, Real.sInf_empty,
      iInf, Set.range_eq_empty, Real.sInf_empty]

/-- The **signed halfspace depth** of `x : E` with respect to `Q : SignedMeasure E`. -/
noncomputable def signedHalfspaceDepth (Q : SignedMeasure E) (x : E) : ℝ :=
  ⨅ H : {H : Set E // (∃ y : E, ∃ u : Metric.sphere (0 : E) 1,
    H = Metric.closedHalfspace y (u : E)) ∧ x ∈ H}, Q H.1

theorem signedHalfspaceDepth_def (Q : SignedMeasure E) (x : E) : signedHalfspaceDepth Q x =
    ⨅ H : {H : Set E // (∃ y : E, ∃ u : Metric.sphere (0 : E) 1,
      H = Metric.closedHalfspace y (u : E)) ∧ x ∈ H}, Q H.1 := rfl

/-- The values `Q H` over closed halfspaces containing `x` are bounded below by
`-Q.toJordanDecomposition.negPart.real Set.univ`. -/
theorem signedHalfspaceDepth_bddBelow (Q : SignedMeasure E) (x : E) :
    BddBelow (Set.range fun H : {H : Set E // (∃ y : E, ∃ u : Metric.sphere (0 : E) 1,
      H = Metric.closedHalfspace y (u : E)) ∧ x ∈ H} ↦ Q H.1) :=
  ⟨-(Q.toJordanDecomposition.negPart.real Set.univ),
    Set.forall_mem_range.2 fun H ↦ neg_negPart_real_univ_le_signedMeasure Q H.1⟩

/-- Signed halfspace depth is bounded below by `-Q.toJordanDecomposition.negPart.real Set.univ`. -/
theorem neg_negPart_real_univ_le_signedHalfspaceDepth (Q : SignedMeasure E) (x : E) :
    -(Q.toJordanDecomposition.negPart.real Set.univ) ≤ signedHalfspaceDepth Q x := by
  rw [signedHalfspaceDepth_def]
  by_cases hne : Nonempty {H : Set E // (∃ y : E, ∃ u : Metric.sphere (0 : E) 1,
      H = Metric.closedHalfspace y (u : E)) ∧ x ∈ H}
  · exact le_ciInf fun H ↦ neg_negPart_real_univ_le_signedMeasure Q H.1
  · have : IsEmpty {H : Set E // (∃ y : E, ∃ u : Metric.sphere (0 : E) 1,
        H = Metric.closedHalfspace y (u : E)) ∧ x ∈ H} := not_nonempty_iff.1 hne
    rw [iInf, Set.range_eq_empty, Real.sInf_empty]; exact neg_nonpos.2 measureReal_nonneg

theorem signedHalfspaceDepth_le (Q : SignedMeasure E) (x y : E) (u : Metric.sphere (0 : E) 1)
    (hx : x ∈ Metric.closedHalfspace y (u : E)) :
    signedHalfspaceDepth Q x ≤ Q (Metric.closedHalfspace y (u : E)) := by
  rw [signedHalfspaceDepth_def]
  exact ciInf_le (signedHalfspaceDepth_bddBelow Q x)
    ⟨Metric.closedHalfspace y (u : E), ⟨y, u, rfl⟩, hx⟩

private lemma measurableSet_closedHalfspace [OpensMeasurableSpace E] (y u : E) :
    MeasurableSet (Metric.closedHalfspace y u) := by
  have heq : Metric.closedHalfspace y u = {z : E | ⟪y, u⟫ ≤ ⟪z, u⟫} :=
    Metric.closedHalfspace_def y u
  rw [heq]
  exact (isClosed_le continuous_const (continuous_id.inner continuous_const)).measurableSet

/-- For a finite Borel measure `P`, `halfspaceDepth P x` agrees with
`signedHalfspaceDepth P.toSignedMeasure x`. -/
theorem halfspaceDepth_eq_signedHalfspaceDepth (P : Measure E) [IsFiniteMeasure P]
    [OpensMeasurableSpace E] (x : E) :
    halfspaceDepth P x = signedHalfspaceDepth P.toSignedMeasure x := by
  rw [halfspaceDepth_eq_iInf_closedHalfspace P x, signedHalfspaceDepth_def]
  have heq : ∀ H : {H : Set E // (∃ y : E, ∃ u : Metric.sphere (0 : E) 1,
      H = Metric.closedHalfspace y (u : E)) ∧ x ∈ H}, P.toSignedMeasure H.1 = P.real H.1 :=
    fun ⟨_, ⟨y, u, he⟩, _⟩ ↦
      Measure.toSignedMeasure_apply_measurable (he ▸ measurableSet_closedHalfspace y (u : E))
  simp_rw [heq]

/-- The Euclidean **halfspace depth region** `{x | α ≤ halfspaceDepth P x}` at level `α : ℝ`. -/
def halfspaceRegion (P : Measure E) (α : ℝ) : Set E := {x | α ≤ halfspaceDepth P x}

theorem halfspaceRegion_def (P : Measure E) (α : ℝ) :
    halfspaceRegion P α = {x | α ≤ halfspaceDepth P x} := rfl

@[simp, grind =] theorem mem_halfspaceRegion {P : Measure E} {α : ℝ} {x : E} :
    x ∈ halfspaceRegion P α ↔ α ≤ halfspaceDepth P x := Iff.rfl

theorem halfspaceRegion_anti (P : Measure E) : Antitone (halfspaceRegion P) :=
  fun _ _ hab _ hx ↦ mem_halfspaceRegion.2 (hab.trans (mem_halfspaceRegion.1 hx))

end EuclideanDepth

/-! ### 2. Angular Halfspace Depth, Regions, Medians, and Measure Predicates -/

section SphereGeometryHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma mem_closedHemisphere_self (x : Metric.sphere (0 : E) 1) :
    x ∈ Metric.closedHemisphere (x : E) := Metric.mem_closedHemisphere.2 real_inner_self_nonneg

private lemma nonempty_closedHemisphere_subtype (x : Metric.sphere (0 : E) 1) :
    Nonempty {u : Metric.sphere (0 : E) 1 // x ∈ Metric.closedHemisphere (u : E)} :=
  ⟨⟨x, mem_closedHemisphere_self x⟩⟩

private lemma notMem_closedHemisphere_iff {x u : Metric.sphere (0 : E) 1} :
    x ∉ Metric.closedHemisphere (u : E) ↔ x ∈ Metric.openHemisphere (-u : E) := by
  rw [Metric.mem_closedHemisphere, Metric.mem_openHemisphere, inner_neg_right, not_le, neg_pos]

end SphereGeometryHelpers

section AngularDepth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The **angular halfspace depth** (`ahD`) of `x : Metric.sphere (0 : E) 1` with respect to a
measure `P` on `Metric.sphere (0 : E) 1`. -/
noncomputable def angularHalfspaceDepth (P : Measure (Metric.sphere (0 : E) 1))
    (x : Metric.sphere (0 : E) 1) : ℝ :=
  ⨅ u : {u : Metric.sphere (0 : E) 1 // x ∈ Metric.closedHemisphere (u : E)},
    P.real (Metric.closedHemisphere (u.1 : E))

theorem angularHalfspaceDepth_def (P : Measure (Metric.sphere (0 : E) 1))
    (x : Metric.sphere (0 : E) 1) : angularHalfspaceDepth P x =
    ⨅ u : {u : Metric.sphere (0 : E) 1 // x ∈ Metric.closedHemisphere (u : E)},
      P.real (Metric.closedHemisphere (u.1 : E)) := rfl

theorem angularHalfspaceDepth_nonneg (P : Measure (Metric.sphere (0 : E) 1))
    (x : Metric.sphere (0 : E) 1) : 0 ≤ angularHalfspaceDepth P x := by
  have := nonempty_closedHemisphere_subtype x
  rw [angularHalfspaceDepth_def]; exact le_ciInf fun _ ↦ measureReal_nonneg

theorem angularHalfspaceDepth_le_measureReal_closedHemisphere
    (P : Measure (Metric.sphere (0 : E) 1)) {x u : Metric.sphere (0 : E) 1}
    (hx : x ∈ Metric.closedHemisphere (u : E)) :
    angularHalfspaceDepth P x ≤ P.real (Metric.closedHemisphere (u : E)) := by
  rw [angularHalfspaceDepth_def]
  have hb : BddBelow (Set.range fun v :
      {v : Metric.sphere (0 : E) 1 // x ∈ Metric.closedHemisphere (v : E)} ↦
        P.real (Metric.closedHemisphere (v.1 : E))) :=
    ⟨0, Set.forall_mem_range.2 fun _ ↦ measureReal_nonneg⟩
  exact ciInf_le hb ⟨u, hx⟩

theorem angularHalfspaceDepth_le_measureReal_univ (P : Measure (Metric.sphere (0 : E) 1))
    [IsFiniteMeasure P] (x : Metric.sphere (0 : E) 1) :
    angularHalfspaceDepth P x ≤ P.real Set.univ :=
  (angularHalfspaceDepth_le_measureReal_closedHemisphere P (mem_closedHemisphere_self x)).trans
    (measureReal_mono (Set.subset_univ _))

theorem angularHalfspaceDepth_le_one (P : Measure (Metric.sphere (0 : E) 1))
    [IsProbabilityMeasure P] (x : Metric.sphere (0 : E) 1) : angularHalfspaceDepth P x ≤ 1 := by
  simpa [probReal_univ] using angularHalfspaceDepth_le_measureReal_univ P x

theorem le_angularHalfspaceDepth_iff (P : Measure (Metric.sphere (0 : E) 1))
    (x : Metric.sphere (0 : E) 1) (α : ℝ) : α ≤ angularHalfspaceDepth P x ↔
      ∀ u : Metric.sphere (0 : E) 1,
        x ∈ Metric.closedHemisphere (u : E) → α ≤ P.real (Metric.closedHemisphere (u : E)) := by
  have := nonempty_closedHemisphere_subtype x
  rw [angularHalfspaceDepth_def, le_ciInf_iff
    ⟨0, Set.forall_mem_range.2 fun _ ↦ measureReal_nonneg⟩, Subtype.forall]

/-- Bridge expressing `angularHalfspaceDepth P x` via `Metric.originHalfspace`. -/
theorem angularHalfspaceDepth_eq_iInf_originHalfspace (P : Measure (Metric.sphere (0 : E) 1))
    (x : Metric.sphere (0 : E) 1) : angularHalfspaceDepth P x =
      ⨅ u : {u : Metric.sphere (0 : E) 1 // (x : E) ∈ Metric.originHalfspace (u : E)},
        P.real {y : Metric.sphere (0 : E) 1 | (y : E) ∈ Metric.originHalfspace (u.1 : E)} := by
  have hmem : ∀ z u : Metric.sphere (0 : E) 1,
      z ∈ Metric.closedHemisphere (u : E) ↔ (z : E) ∈ Metric.originHalfspace (u : E) :=
    fun z u ↦ by rw [Metric.mem_closedHemisphere, Metric.mem_originHalfspace]
  let e : {u : Metric.sphere (0 : E) 1 // x ∈ Metric.closedHemisphere (u : E)} ≃
      {u : Metric.sphere (0 : E) 1 // (x : E) ∈ Metric.originHalfspace (u : E)} :=
    Equiv.subtypeEquivRight fun u ↦ hmem x u
  rw [angularHalfspaceDepth_def]; refine e.iInf_congr fun u ↦ congrArg P.real ?_
  ext y; exact (hmem y u.1).symm

/-- The **angular halfspace central region** `{x | α ≤ angularHalfspaceDepth P x}`. -/
def angularHalfspaceRegion (P : Measure (Metric.sphere (0 : E) 1)) (α : ℝ) :
    Set (Metric.sphere (0 : E) 1) := {x | α ≤ angularHalfspaceDepth P x}

theorem angularHalfspaceRegion_def (P : Measure (Metric.sphere (0 : E) 1)) (α : ℝ) :
    angularHalfspaceRegion P α = {x | α ≤ angularHalfspaceDepth P x} := rfl

@[simp, grind =] theorem mem_angularHalfspaceRegion {P : Measure (Metric.sphere (0 : E) 1)}
    {α : ℝ} {x : Metric.sphere (0 : E) 1} :
    x ∈ angularHalfspaceRegion P α ↔ α ≤ angularHalfspaceDepth P x := Iff.rfl

theorem angularHalfspaceRegion_anti (P : Measure (Metric.sphere (0 : E) 1)) :
    Antitone (angularHalfspaceRegion P) :=
  fun _ _ hab _ hx ↦ mem_angularHalfspaceRegion.2 (hab.trans (mem_angularHalfspaceRegion.1 hx))

/-- The **maximum angular halfspace depth** `⨆ x, angularHalfspaceDepth P x`. -/
noncomputable def angularHalfspaceMaxDepth (P : Measure (Metric.sphere (0 : E) 1)) : ℝ :=
  ⨆ x : Metric.sphere (0 : E) 1, angularHalfspaceDepth P x

theorem angularHalfspaceMaxDepth_def (P : Measure (Metric.sphere (0 : E) 1)) :
    angularHalfspaceMaxDepth P = ⨆ x : Metric.sphere (0 : E) 1, angularHalfspaceDepth P x := rfl

theorem le_angularHalfspaceMaxDepth (P : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure P]
    (x : Metric.sphere (0 : E) 1) : angularHalfspaceDepth P x ≤ angularHalfspaceMaxDepth P :=
  angularHalfspaceMaxDepth_def P ▸ le_ciSup
    ⟨P.real Set.univ, Set.forall_mem_range.2 (angularHalfspaceDepth_le_measureReal_univ P)⟩ x

theorem angularHalfspaceMaxDepth_le_measureReal_univ (P : Measure (Metric.sphere (0 : E) 1))
    [IsFiniteMeasure P] : angularHalfspaceMaxDepth P ≤ P.real Set.univ := by
  rw [angularHalfspaceMaxDepth_def]
  by_cases hne : Nonempty (Metric.sphere (0 : E) 1)
  · exact ciSup_le (angularHalfspaceDepth_le_measureReal_univ P)
  · have : IsEmpty (Metric.sphere (0 : E) 1) := not_nonempty_iff.1 hne
    rw [iSup, Set.range_eq_empty, Real.sSup_empty]; exact measureReal_nonneg

/-- The **angular halfspace median set**
`{x | angularHalfspaceDepth P x = angularHalfspaceMaxDepth P}`. -/
def angularHalfspaceMedian (P : Measure (Metric.sphere (0 : E) 1)) :
    Set (Metric.sphere (0 : E) 1) := {x | angularHalfspaceDepth P x = angularHalfspaceMaxDepth P}

theorem angularHalfspaceMedian_def (P : Measure (Metric.sphere (0 : E) 1)) :
    angularHalfspaceMedian P = {x | angularHalfspaceDepth P x = angularHalfspaceMaxDepth P} := rfl

@[simp, grind =] theorem mem_angularHalfspaceMedian {P : Measure (Metric.sphere (0 : E) 1)}
    {x : Metric.sphere (0 : E) 1} :
    x ∈ angularHalfspaceMedian P ↔ angularHalfspaceDepth P x = angularHalfspaceMaxDepth P := Iff.rfl

theorem angularHalfspaceMedian_eq_angularHalfspaceRegion (P : Measure (Metric.sphere (0 : E) 1))
    [IsFiniteMeasure P] :
    angularHalfspaceMedian P = angularHalfspaceRegion P (angularHalfspaceMaxDepth P) := by
  ext x; rw [mem_angularHalfspaceMedian, mem_angularHalfspaceRegion]
  exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (le_angularHalfspaceMaxDepth P x) h⟩

/-- A measure `P` on `Metric.sphere (0 : E) 1` is **rotationally symmetric** around
`μ : Metric.sphere (0 : E) 1` if it is invariant under all `O : E ≃ₗᵢ[ℝ] E` fixing `(μ : E)`. -/
def IsRotSymmetricSphereMeasure (P : Measure (Metric.sphere (0 : E) 1))
    (μ : Metric.sphere (0 : E) 1) : Prop :=
  ∀ O : E ≃ₗᵢ[ℝ] E, O (μ : E) = (μ : E) → P.map O.unitSphereEquiv = P

theorem isRotSymmetricSphereMeasure_def (P : Measure (Metric.sphere (0 : E) 1))
    (μ : Metric.sphere (0 : E) 1) :
    IsRotSymmetricSphereMeasure P μ =
      (∀ O : E ≃ₗᵢ[ℝ] E, O (μ : E) = (μ : E) → P.map O.unitSphereEquiv = P) := rfl

@[simp, grind =] theorem isRotSymmetricSphereMeasure_iff {P : Measure (Metric.sphere (0 : E) 1)}
    {μ : Metric.sphere (0 : E) 1} :
    IsRotSymmetricSphereMeasure P μ ↔
      ∀ O : E ≃ₗᵢ[ℝ] E, O (μ : E) = (μ : E) → P.map O.unitSphereEquiv = P := Iff.rfl

theorem isRotSymmetricSphereMeasure_neg (P : Measure (Metric.sphere (0 : E) 1))
    (μ : Metric.sphere (0 : E) 1) :
    IsRotSymmetricSphereMeasure P (-μ) ↔ IsRotSymmetricSphereMeasure P μ := by
  simp only [isRotSymmetricSphereMeasure_iff, coe_neg_sphere, map_neg, neg_inj]

theorem IsRotSymmetricSphereMeasure.neg {P : Measure (Metric.sphere (0 : E) 1)}
    {μ : Metric.sphere (0 : E) 1} (h : IsRotSymmetricSphereMeasure P μ) :
    IsRotSymmetricSphereMeasure P (-μ) :=
  (isRotSymmetricSphereMeasure_neg P μ).2 h

/-- A measure `P` on `Metric.sphere (0 : E) 1` is **smooth** if every equator
`TauCeti.sphereEquator (u : E)` has zero `P`-measure. -/
def IsSmoothSphereMeasure (P : Measure (Metric.sphere (0 : E) 1)) : Prop :=
  ∀ u : Metric.sphere (0 : E) 1, P (TauCeti.sphereEquator (u : E)) = 0

theorem isSmoothSphereMeasure_def (P : Measure (Metric.sphere (0 : E) 1)) :
    IsSmoothSphereMeasure P =
      (∀ u : Metric.sphere (0 : E) 1, P (TauCeti.sphereEquator (u : E)) = 0) := rfl

@[simp, grind =] theorem isSmoothSphereMeasure_iff {P : Measure (Metric.sphere (0 : E) 1)} :
    IsSmoothSphereMeasure P ↔
      ∀ u : Metric.sphere (0 : E) 1, P (TauCeti.sphereEquator (u : E)) = 0 := Iff.rfl

theorem IsSmoothSphereMeasure.measure_closedHemisphere_eq_openHemisphere
    {P : Measure (Metric.sphere (0 : E) 1)} (hP : IsSmoothSphereMeasure P)
    (u : Metric.sphere (0 : E) 1) :
    P (Metric.closedHemisphere (u : E)) = P (Metric.openHemisphere (u : E)) := by
  rw [← Metric.closedHemisphere_diff_sphereEquator_eq_openHemisphere (u : E),
    measure_sdiff_null (hP u)]

theorem IsSmoothSphereMeasure.measureReal_closedHemisphere_eq_openHemisphere
    {P : Measure (Metric.sphere (0 : E) 1)} (hP : IsSmoothSphereMeasure P)
    (u : Metric.sphere (0 : E) 1) :
    P.real (Metric.closedHemisphere (u : E)) = P.real (Metric.openHemisphere (u : E)) := by
  simp only [measureReal_def, hP.measure_closedHemisphere_eq_openHemisphere u]

/-- A measure `P` on `Metric.sphere (0 : E) 1` **has a dominant hemisphere** if some `u` satisfies
`P ((- ·) '' B) < P B` for all measurable `B ⊆ Metric.closedHemisphere (u : E)` with positive
`(volume : Measure E).toSphere B`. -/
def HasDominantHemisphere [FiniteDimensional ℝ E] [BorelSpace E]
    (P : Measure (Metric.sphere (0 : E) 1)) : Prop :=
  ∃ u : Metric.sphere (0 : E) 1, ∀ B : Set (Metric.sphere (0 : E) 1),
    MeasurableSet B → B ⊆ Metric.closedHemisphere (u : E) →
      0 < (volume : Measure E).toSphere B → P ((- ·) '' B) < P B

theorem hasDominantHemisphere_def [FiniteDimensional ℝ E] [BorelSpace E]
    (P : Measure (Metric.sphere (0 : E) 1)) : HasDominantHemisphere P =
      (∃ u : Metric.sphere (0 : E) 1, ∀ B : Set (Metric.sphere (0 : E) 1),
        MeasurableSet B → B ⊆ Metric.closedHemisphere (u : E) →
          0 < (volume : Measure E).toSphere B → P ((- ·) '' B) < P B) := rfl

@[simp, grind =] theorem hasDominantHemisphere_iff [FiniteDimensional ℝ E] [BorelSpace E]
    {P : Measure (Metric.sphere (0 : E) 1)} : HasDominantHemisphere P ↔
      ∃ u : Metric.sphere (0 : E) 1, ∀ B : Set (Metric.sphere (0 : E) 1),
        MeasurableSet B → B ⊆ Metric.closedHemisphere (u : E) →
          0 < (volume : Measure E).toSphere B → P ((- ·) '' B) < P B := Iff.rfl

end AngularDepth

/-! ### 3. Orthogonal and Nonsingular Linear Invariance -/

section LinearInvariance

private lemma continuousLinearEquiv_apply_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : E ≃L[ℝ] E) (x : Metric.sphere (0 : E) 1) : A (x : E) ≠ 0 := fun h0 ↦ by
  have hx0 : (x : E) = 0 := A.injective (by simpa using h0)
  have h1 := norm_eq_of_mem_sphere x; simp [hx0] at h1

private lemma measurable_unitSphereEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (O : E ≃ₗᵢ[ℝ] E) :
    Measurable (O.unitSphereEquiv : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) := by
  have hfun : (O.unitSphereEquiv : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) =
      O.unitSphereIsometryEquiv := funext fun y ↦ Subtype.ext (by simp)
  exact hfun ▸ O.unitSphereIsometryEquiv.continuous.measurable

private lemma angularHalfspaceDepth_map_equiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure (Metric.sphere (0 : E) 1))
    (φ ψ : Metric.sphere (0 : E) 1 ≃ Metric.sphere (0 : E) 1) (hφ : Measurable φ)
    (hmem : ∀ y u, φ y ∈ Metric.closedHemisphere (ψ u : E) ↔ y ∈ Metric.closedHemisphere (u : E))
    (x : Metric.sphere (0 : E) 1) :
    angularHalfspaceDepth (P.map φ) (φ x) = angularHalfspaceDepth P x := by
  let e : {u : Metric.sphere (0 : E) 1 // x ∈ Metric.closedHemisphere (u : E)} ≃
      {v : Metric.sphere (0 : E) 1 // φ x ∈ Metric.closedHemisphere (v : E)} :=
    { toFun := fun u ↦ ⟨ψ u.1, (hmem x u.1).2 u.2⟩
      invFun := fun v ↦ ⟨ψ.symm v.1, (hmem x (ψ.symm v.1)).1
        (by rw [Equiv.apply_symm_apply]; exact v.2)⟩
      left_inv := fun u ↦ Subtype.ext (ψ.left_inv u.1)
      right_inv := fun v ↦ Subtype.ext (ψ.right_inv v.1) }
  rw [angularHalfspaceDepth_def, angularHalfspaceDepth_def]
  refine (e.iInf_congr fun u ↦ ?_).symm
  rw [measureReal_def, Measure.map_apply hφ (Metric.isClosed_closedHemisphere _).measurableSet,
    ← measureReal_def]
  congr 1; ext y; exact hmem y u.1

/-- The radial-linear homeomorphism `φ_A(x) = ‖A x‖⁻¹ • A x` on the unit sphere induced by
`A : E ≃L[ℝ] E`, with explicit inverse `φ_{A.symm}`. -/
noncomputable def radialLinearEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E ≃L[ℝ] E) : Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : E) 1 where
  toFun x := ⟨‖A (x : E)‖⁻¹ • A (x : E), by
    have hpos : 0 < ‖A (x : E)‖ := norm_pos_iff.2 fun h0 ↦ by
      have h1 := norm_eq_of_mem_sphere x; simp [A.injective (by simpa using h0)] at h1
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
      inv_mul_cancel₀ hpos.ne']⟩
  invFun x := ⟨‖A.symm (x : E)‖⁻¹ • A.symm (x : E), by
    have hpos : 0 < ‖A.symm (x : E)‖ := norm_pos_iff.2 fun h0 ↦ by
      have h1 := norm_eq_of_mem_sphere x; simp [A.symm.injective (by simpa using h0)] at h1
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
      inv_mul_cancel₀ hpos.ne']⟩
  left_inv x := Subtype.ext <| by
    dsimp only
    have hpos : 0 < ‖A (x : E)‖ := norm_pos_iff.2 fun h0 ↦ by
      have h1 := norm_eq_of_mem_sphere x; simp [A.injective (by simpa using h0)] at h1
    rw [map_smul, A.symm_apply_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
      norm_eq_of_mem_sphere x, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  right_inv x := Subtype.ext <| by
    dsimp only
    have hpos : 0 < ‖A.symm (x : E)‖ := norm_pos_iff.2 fun h0 ↦ by
      have h1 := norm_eq_of_mem_sphere x; simp [A.symm.injective (by simpa using h0)] at h1
    rw [map_smul, A.apply_symm_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
      norm_eq_of_mem_sphere x, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  continuous_toFun := Continuous.subtype_mk (Continuous.smul ((continuous_norm.comp
    (A.continuous.comp continuous_subtype_val)).inv₀ fun x ↦ norm_ne_zero_iff.2 fun h0 ↦ by
      have h1 := norm_eq_of_mem_sphere x; simp [A.injective (by simpa using h0)] at h1)
    (A.continuous.comp continuous_subtype_val)) _
  continuous_invFun := Continuous.subtype_mk (Continuous.smul ((continuous_norm.comp
    (A.symm.continuous.comp continuous_subtype_val)).inv₀ fun x ↦ norm_ne_zero_iff.2 fun h0 ↦ by
      have h1 := norm_eq_of_mem_sphere x; simp [A.symm.injective (by simpa using h0)] at h1)
    (A.symm.continuous.comp continuous_subtype_val)) _

@[simp, grind =] theorem coe_radialLinearEquiv_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : E ≃L[ℝ] E) (x : Metric.sphere (0 : E) 1) :
    (radialLinearEquiv A x : E) = ‖A (x : E)‖⁻¹ • A (x : E) := rfl

@[simp, grind =] theorem coe_radialLinearEquiv_symm_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : E ≃L[ℝ] E) (x : Metric.sphere (0 : E) 1) :
    ((radialLinearEquiv A).symm x : E) = ‖A.symm (x : E)‖⁻¹ • A.symm (x : E) := rfl

theorem radialLinearEquiv_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E ≃L[ℝ] E) : (radialLinearEquiv A).symm = radialLinearEquiv A.symm := rfl

@[simp] theorem radialLinearEquiv_refl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    radialLinearEquiv (ContinuousLinearEquiv.refl ℝ E) = Homeomorph.refl _ := by
  ext x; simp [norm_eq_of_mem_sphere x]

@[simp] theorem radialLinearEquiv_trans {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E ≃L[ℝ] E) :
    radialLinearEquiv (A.trans B) = (radialLinearEquiv A).trans (radialLinearEquiv B) := by
  ext x; have hpos : 0 < ‖A (x : E)‖ := norm_pos_iff.2 (continuousLinearEquiv_apply_ne_zero A x)
  simp only [coe_radialLinearEquiv_apply, Homeomorph.trans_apply,
    ContinuousLinearEquiv.trans_apply, map_smul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hpos.le), mul_inv, inv_inv, smul_smul]
  rw [mul_right_comm ‖A (x : E)‖, mul_inv_cancel₀ hpos.ne', one_mul]

/-- **Orthogonal invariance (`D₁`)** of angular halfspace depth under `O : E ≃ₗᵢ[ℝ] E`. -/
theorem angularHalfspaceDepth_map_unitSphereEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure (Metric.sphere (0 : E) 1)) (O : E ≃ₗᵢ[ℝ] E) (x : Metric.sphere (0 : E) 1) :
    angularHalfspaceDepth (P.map O.unitSphereEquiv) (O.unitSphereEquiv x) =
      angularHalfspaceDepth P x :=
  angularHalfspaceDepth_map_equiv P O.unitSphereEquiv O.unitSphereEquiv
    (measurable_unitSphereEquiv O) (fun y u ↦ by
      simp only [Metric.mem_closedHemisphere, LinearIsometryEquiv.coe_unitSphereEquiv_apply,
        O.inner_map_map]) x

private noncomputable def adjointSymmEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (A : E ≃L[ℝ] E) : E ≃L[ℝ] E where
  toLinearMap := (ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E)).toLinearMap
  invFun := ContinuousLinearMap.adjoint (A : E →L[ℝ] E)
  left_inv x := ext_inner_right ℝ fun w ↦ by
    change ⟪ContinuousLinearMap.adjoint (A : E →L[ℝ] E)
      (ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) x), w⟫ = ⟪x, w⟫
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, A.symm_apply_apply w]
  right_inv x := ext_inner_right ℝ fun w ↦ by
    change ⟪ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E)
      (ContinuousLinearMap.adjoint (A : E →L[ℝ] E) x), w⟫ = ⟪x, w⟫
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, A.apply_symm_apply w]
  continuous_toFun := (ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E)).continuous
  continuous_invFun := (ContinuousLinearMap.adjoint (A : E →L[ℝ] E)).continuous

/-- **Nonsingular linear invariance** of angular halfspace depth under `radialLinearEquiv A`. -/
theorem angularHalfspaceDepth_map_radialLinearEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure (Metric.sphere (0 : E) 1)) (A : E ≃L[ℝ] E) (x : Metric.sphere (0 : E) 1) :
    angularHalfspaceDepth (P.map (radialLinearEquiv A)) (radialLinearEquiv A x) =
      angularHalfspaceDepth P x := by
  let Astar := adjointSymmEquiv A; let ψ := radialLinearEquiv Astar
  refine angularHalfspaceDepth_map_equiv P (radialLinearEquiv A).toEquiv ψ.toEquiv
    (radialLinearEquiv A).continuous.measurable (fun y u ↦ ?_) x
  have hy_pos : 0 < ‖A (y : E)‖⁻¹ :=
    inv_pos.2 (norm_pos_iff.2 (continuousLinearEquiv_apply_ne_zero A y))
  have hu_pos : 0 < ‖Astar (u : E)‖⁻¹ :=
    inv_pos.2 (norm_pos_iff.2 (continuousLinearEquiv_apply_ne_zero Astar u))
  have hinner : ⟪(radialLinearEquiv A y : E), (ψ u : E)⟫ =
      ‖Astar (u : E)‖⁻¹ * (‖A (y : E)‖⁻¹ * ⟪(y : E), (u : E)⟫) := by
    simp only [coe_radialLinearEquiv_apply, ψ, real_inner_smul_left, real_inner_smul_right]
    have hadj : ⟪A (y : E), Astar (u : E)⟫ = ⟪(y : E), (u : E)⟫ := by
      change ⟪A (y : E), ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) (u : E)⟫ = _
      rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearEquiv.coe_coe,
        A.symm_apply_apply]
    rw [hadj]
  rw [Metric.mem_closedHemisphere, Metric.mem_closedHemisphere]
  change 0 ≤ ⟪(radialLinearEquiv A y : E), (ψ u : E)⟫ ↔ 0 ≤ ⟪(y : E), (u : E)⟫
  rw [hinner]
  exact ⟨fun h ↦ nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h hu_pos) hy_pos,
    fun h ↦ mul_nonneg hu_pos.le (mul_nonneg hy_pos.le h)⟩

end LinearInvariance

/-! ### 4. Central Regions, Spherical Convexity, and Closed-Hemisphere Approximation -/

section CentralRegions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- **Open-hemisphere representation of central regions**: `angularHalfspaceRegion P α` equals
the intersection of `Metric.openHemisphere (-u : E)` over `P.real (Metric.closedHemisphere u) < α`.
-/
theorem angularHalfspaceRegion_eq_iInter_openHemisphere (P : Measure (Metric.sphere (0 : E) 1))
    (α : ℝ) : angularHalfspaceRegion P α =
      ⋂ u ∈ {u : Metric.sphere (0 : E) 1 | P.real (Metric.closedHemisphere (u : E)) < α},
        Metric.openHemisphere (-u : E) := by
  ext x; rw [mem_angularHalfspaceRegion, le_angularHalfspaceDepth_iff]
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]; constructor
  · intro h u hu; by_contra hx
    exact not_lt_of_ge (h u (by_contra fun hnot ↦ hx (notMem_closedHemisphere_iff.1 hnot))) hu
  · intro h u hxu; by_contra hlt
    exact (notMem_closedHemisphere_iff.2 (h u (not_le.1 hlt))) hxu

/-- **Quasi-concavity (`D₆`)**: whenever `angularHalfspaceRegion P α ≠ Set.univ`, it is
spherically convex (`Metric.IsSphericalConvex`). -/
theorem isSphericalConvex_angularHalfspaceRegion_of_ne_univ
    {P : Measure (Metric.sphere (0 : E) 1)} {α : ℝ}
    (hne : angularHalfspaceRegion P α ≠ Set.univ) :
    Metric.IsSphericalConvex (angularHalfspaceRegion P α) := by
  let S : Set (Metric.sphere (0 : E) 1) :=
    {u : Metric.sphere (0 : E) 1 | P.real (Metric.closedHemisphere (u : E)) < α}
  have heq : angularHalfspaceRegion P α = ⋂ u : S, Metric.openHemisphere (-u.1 : E) := by
    rw [angularHalfspaceRegion_eq_iInter_openHemisphere]; ext x; simp [S]
  have hSne : S.Nonempty := by
    by_contra hSe; rw [Set.not_nonempty_iff_eq_empty] at hSe; apply hne
    rw [angularHalfspaceRegion_eq_iInter_openHemisphere]
    change (⋂ u ∈ S, Metric.openHemisphere (-u : E)) = Set.univ; rw [hSe]; simp
  have : Nonempty S := hSne.to_subtype
  rw [heq]
  exact Metric.isSphericalConvex_iInter fun u ↦ Metric.isSphericalConvex_openHemisphere (-u.1 : E)

/-- For every level `α` strictly above the global infimum depth,
`angularHalfspaceRegion P α` is spherically convex. -/
theorem isSphericalConvex_angularHalfspaceRegion_of_iInf_lt
    (P : Measure (Metric.sphere (0 : E) 1)) {α : ℝ}
    (hα : (⨅ x : Metric.sphere (0 : E) 1, angularHalfspaceDepth P x) < α) :
    Metric.IsSphericalConvex (angularHalfspaceRegion P α) := by
  by_cases hne : Nonempty (Metric.sphere (0 : E) 1)
  · rw [ciInf_lt_iff ⟨0, Set.forall_mem_range.2 (angularHalfspaceDepth_nonneg P)⟩] at hα
    obtain ⟨x, hx⟩ := hα
    refine isSphericalConvex_angularHalfspaceRegion_of_ne_univ fun huniv ↦ ?_
    exact not_le_of_gt hx (mem_angularHalfspaceRegion.1 (huniv ▸ Set.mem_univ x))
  · have : IsEmpty (Metric.sphere (0 : E) 1) := not_nonempty_iff.1 hne
    rw [Set.eq_empty_of_isEmpty (angularHalfspaceRegion P α)]; exact Metric.isSphericalConvex_empty

private lemma exists_closedSphericalCap_measureReal_lt [OpensMeasurableSpace E]
    (P : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure P] {u : Metric.sphere (0 : E) 1}
    {α : ℝ} (hu : P.real (Metric.closedHemisphere (u : E)) < α) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ P.real (Metric.closedSphericalCap (u : E) (-δ)) < α := by
  let s : ℕ → Set (Metric.sphere (0 : E) 1) :=
    fun n ↦ Metric.closedSphericalCap (u : E) (-(1 / ((n : ℝ) + 1)))
  have hs_anti : Antitone s := fun m n hmn ↦ Metric.closedSphericalCap_anti (u : E) (by gcongr)
  have hs_inter : (⋂ n : ℕ, s n) = Metric.closedHemisphere (u : E) := by
    ext y; simp only [s, Set.mem_iInter, Metric.mem_closedSphericalCap, Metric.mem_closedHemisphere]
    refine ⟨fun hy ↦ le_of_tendsto_of_tendsto ?_ (tendsto_const_nhds (f := atTop))
        (Eventually.of_forall hy), fun hy n ↦ le_trans (neg_nonpos.2 (by positivity)) hy⟩
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) |>.neg
  have htend : Tendsto (fun n ↦ P.real (s n)) atTop
      (𝓝 (P.real (Metric.closedHemisphere (u : E)))) := by
    rw [← hs_inter]
    exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
      (MeasureTheory.tendsto_measure_iInter_atTop
        (fun n ↦ (Metric.isClosed_closedSphericalCap _ _).measurableSet.nullMeasurableSet)
        hs_anti ⟨0, measure_ne_top P _⟩)
  obtain ⟨N, hN⟩ := (htend.eventually (Iio_mem_nhds hu)).exists
  exact ⟨1 / ((N : ℝ) + 1), by positivity, div_le_self zero_le_one (by norm_cast; omega), hN⟩

/-- **Closed-hemisphere inner approximation**: the intersection of all closed hemispheres whose
open complement has `P.real` mass strictly less than `α` is contained in
`angularHalfspaceRegion P α`. -/
theorem iInter_closedHemisphere_subset_angularHalfspaceRegion [OpensMeasurableSpace E]
    (P : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure P] (α : ℝ) :
    (⋂ u ∈ {u : Metric.sphere (0 : E) 1 | P.real (Metric.openHemisphere (-u : E)) < α},
      Metric.closedHemisphere (u : E)) ⊆ angularHalfspaceRegion P α := by
  intro x hx; by_contra hx_not
  rw [mem_angularHalfspaceRegion, le_angularHalfspaceDepth_iff, not_forall] at hx_not
  obtain ⟨u, hxu⟩ := hx_not; rw [not_imp, not_le] at hxu; obtain ⟨hxu, hu_lt⟩ := hxu
  have h_tilt : ∃ w : Metric.sphere (0 : E) 1,
      x ∈ Metric.openHemisphere (w : E) ∧ P.real (Metric.closedHemisphere (w : E)) < α := by
    rcases lt_or_eq_of_le (Metric.mem_closedHemisphere.1 hxu) with hx_pos | hx_zero
    · exact ⟨u, Metric.mem_openHemisphere.2 hx_pos, hu_lt⟩
    · obtain ⟨δ, hδ_pos, hδ_le, hcap⟩ := exists_closedSphericalCap_measureReal_lt P hu_lt
      let θ : ℝ := δ / 2
      have hθ_pos : 0 < θ := half_pos hδ_pos
      have hθ_le_half : θ ≤ 1 / 2 := by dsimp only [θ]; linarith
      have hθ_lt_pi : θ < Real.pi := hθ_le_half.trans_lt (by linarith [Real.two_le_pi])
      have hu_orth : ⟪(u : E), (x : E)⟫ = 0 := by rw [real_inner_comm]; exact hx_zero.symm
      let w : Metric.sphere (0 : E) 1 := TauCeti.greatCircle u x hu_orth θ
      refine ⟨w, Metric.mem_openHemisphere.2 ?_, ?_⟩
      · rw [real_inner_comm, TauCeti.inner_greatCircle_right u x hu_orth θ]
        exact Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
      · refine (measureReal_mono fun y hy ↦ ?_).trans_lt hcap
        rw [Metric.mem_closedHemisphere, show (w : E) = Real.cos θ • (u : E) + Real.sin θ • (x : E)
            from TauCeti.coe_greatCircle_apply u x hu_orth θ,
          inner_add_right, real_inner_smul_right, real_inner_smul_right] at hy
        have hcos : 1 / 2 ≤ Real.cos θ := by
          have h : Real.cos (Real.pi / 3) ≤ Real.cos θ :=
            Real.strictAntiOn_cos.antitoneOn ⟨hθ_pos.le, hθ_lt_pi.le⟩
              ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
              (hθ_le_half.trans (by linarith [Real.two_le_pi]))
          simpa [Real.cos_pi_div_three] using h
        have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
        have hsin_le : Real.sin θ ≤ δ / 2 := (Real.sin_le hθ_pos.le).trans_eq rfl
        have hyx : ⟪(y : E), (x : E)⟫ ≤ 1 := by
          have h := abs_real_inner_le_norm (y : E) (x : E)
          rw [norm_eq_of_mem_sphere y, norm_eq_of_mem_sphere x, mul_one] at h; exact (abs_le.1 h).2
        have hsin_term : Real.sin θ * ⟪(y : E), (x : E)⟫ ≤ δ / 2 :=
          (mul_le_mul_of_nonneg_left hyx hsin_pos.le).trans (by linarith)
        rw [Metric.mem_closedSphericalCap]; by_contra hy_lt; rw [not_le] at hy_lt
        have hcos_term : Real.cos θ * ⟪(y : E), (u : E)⟫ < -(δ / 2) := by nlinarith
        linarith
  obtain ⟨w, hxw, hw_lt⟩ := h_tilt
  have hnegw_lt : P.real (Metric.openHemisphere (-(-w) : E)) < α := by
    rw [neg_neg]
    exact (measureReal_mono fun _ hy ↦
      Metric.mem_closedHemisphere.2 (Metric.mem_openHemisphere.1 hy).le).trans_lt hw_lt
  exact notMem_closedHemisphere_iff.2 (by simpa using hxw) ((Set.mem_iInter₂.1 hx) (-w) hnegw_lt)

end CentralRegions

/-! ### 5. Flag-Halfspace Attainment and Anti-Median Minimality -/

section FlagAttainment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma tendsto_measureReal_of_tendsto_indicator {α V : Type*} [MeasurableSpace α]
    [MeasurableSpace V] (P : Measure α) [IsFiniteMeasure P] (g : α → V) (hg : Measurable g)
    {S : ℕ → Set V} (hS : ∀ n, MeasurableSet (S n)) {T : Set V} (hT : MeasurableSet T)
    (htend : ∀ y : V, Tendsto (fun n ↦ (S n).indicator (1 : V → ℝ) y) atTop
      (𝓝 (T.indicator (1 : V → ℝ) y))) :
    Tendsto (fun n ↦ P.real {y : α | g y ∈ S n}) atTop (𝓝 (P.real {y : α | g y ∈ T})) := by
  have heq : ∀ U : Set V, MeasurableSet U →
      P.real {y : α | g y ∈ U} = ∫ y : α, U.indicator (1 : V → ℝ) (g y) ∂P := fun U hU ↦ by
    change P.real (g ⁻¹' U) = _; rw [← integral_indicator_one (hU.preimage hg)]; rfl
  simp_rw [fun n ↦ heq (S n) (hS n), heq T hT]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun n ↦ ?_)
    (integrable_const 1) (fun n ↦ ae_of_all P fun y ↦ by by_cases hy : g y ∈ S n <;> simp [hy])
    (ae_of_all P fun y ↦ htend (g y))
  have hind : (fun y : α ↦ (S n).indicator (1 : V → ℝ) (g y)) =
      {y : α | g y ∈ S n}.indicator (1 : α → ℝ) := by ext y; by_cases hy : g y ∈ S n <;> simp [hy]
  rw [hind]; exact (measurable_const.indicator ((hS n).preimage hg)).aestronglyMeasurable

/-- **Pointwise flag-halfspace attainment**: for any finite Borel measure `P` on the unit sphere
and any `x`, some `F : Convex.FlagHalfspace E` containing `(x : E)` attains
`angularHalfspaceDepth P x`. -/
theorem exists_flagHalfspace_angularHalfspaceDepth_eq (P : Measure (Metric.sphere (0 : E) 1))
    [IsFiniteMeasure P] (x : Metric.sphere (0 : E) 1) :
    ∃ F : Convex.FlagHalfspace E, (x : E) ∈ F.toSet ∧
      angularHalfspaceDepth P x = P.real {y : Metric.sphere (0 : E) 1 | (y : E) ∈ F.toSet} := by
  obtain ⟨F, hxF, hF⟩ := Convex.exists_flagHalfspace_measureReal_eq_iInf_mem P x
  exact ⟨F, hxF, (angularHalfspaceDepth_eq_iInf_originHalfspace P x).trans hF.symm⟩

/-- **Flag-halfspace infimum formula**: `angularHalfspaceDepth P x` equals the infimum of `P.real`
over all flag halfspaces containing `(x : E)`. -/
theorem angularHalfspaceDepth_eq_iInf_flagHalfspace (P : Measure (Metric.sphere (0 : E) 1))
    [IsFiniteMeasure P] (x : Metric.sphere (0 : E) 1) :
    angularHalfspaceDepth P x = ⨅ F : {F : Convex.FlagHalfspace E // (x : E) ∈ F.toSet},
      P.real {y : Metric.sphere (0 : E) 1 | (y : E) ∈ F.1.toSet} := by
  obtain ⟨F₀, hxF₀, hF₀⟩ := exists_flagHalfspace_angularHalfspaceDepth_eq P x
  have : Nonempty {F : Convex.FlagHalfspace E // (x : E) ∈ F.toSet} := ⟨⟨F₀, hxF₀⟩⟩
  have hx_ne : (x : E) ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere x; simp [h0] at h1
  have : Nontrivial E := ⟨⟨(x : E), 0, hx_ne⟩⟩
  have hbF : BddBelow (Set.range fun F : {F : Convex.FlagHalfspace E // (x : E) ∈ F.toSet} ↦
      P.real {y : Metric.sphere (0 : E) 1 | (y : E) ∈ F.1.toSet}) :=
    ⟨0, Set.forall_mem_range.2 fun _ ↦ measureReal_nonneg⟩
  have hbU : BddBelow (Set.range fun u :
      {u : Metric.sphere (0 : E) 1 // (x : E) ∈ Metric.originHalfspace (u : E)} ↦
        P.real {y : Metric.sphere (0 : E) 1 | (y : E) ∈ Metric.originHalfspace (u.1 : E)}) :=
    ⟨0, Set.forall_mem_range.2 fun _ ↦ measureReal_nonneg⟩
  refine le_antisymm (le_ciInf fun G ↦ ?_) (hF₀ ▸ ciInf_le hbF ⟨F₀, hxF₀⟩)
  obtain ⟨u, hu⟩ := G.1.exists_tendsto_originHalfspace_indicator
  have hev : ∀ᶠ n in atTop, (x : E) ∈ Metric.originHalfspace (u n : E) := by
    have hlim := hu (x : E)
    rw [show G.1.toSet.indicator (1 : E → ℝ) (x : E) = 1 by simp [G.2]] at hlim
    filter_upwards [hlim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn
    by_contra hnot; simp [hnot] at hn; linarith
  refine ge_of_tendsto (tendsto_measureReal_of_tendsto_indicator P Subtype.val
    continuous_subtype_val.measurable (fun n ↦ Metric.measurableSet_originHalfspace _)
    G.1.measurableSet_toSet hu) (hev.mono fun n hn ↦ ?_)
  rw [angularHalfspaceDepth_eq_iInf_originHalfspace]; exact ciInf_le hbU ⟨u n, hn⟩

/-- **Global minimum flag halfspace**: some `F : Convex.FlagHalfspace E` minimizes `P.real`
among all flag halfspaces, and `angularHalfspaceDepth P` is constant and minimal on `F`. -/
theorem exists_flagHalfspace_min_angularHalfspaceDepth (P : Measure (Metric.sphere (0 : E) 1))
    [IsFiniteMeasure P] :
    ∃ F : Convex.FlagHalfspace E,
      P.real {y : Metric.sphere (0 : E) 1 | (y : E) ∈ F.toSet} =
        (⨅ G : Convex.FlagHalfspace E,
          P.real {y : Metric.sphere (0 : E) 1 | (y : E) ∈ G.toSet}) ∧
      ∀ x : Metric.sphere (0 : E) 1, (x : E) ∈ F.toSet →
        angularHalfspaceDepth P x = ⨅ y : Metric.sphere (0 : E) 1, angularHalfspaceDepth P y := by
  obtain ⟨F, hF⟩ := Convex.exists_flagHalfspace_measureReal_eq_iInf P
  have hbG : BddBelow (Set.range fun G : Convex.FlagHalfspace E ↦
      P.real {y : Metric.sphere (0 : E) 1 | (y : E) ∈ G.toSet}) :=
    ⟨0, Set.forall_mem_range.2 fun _ ↦ measureReal_nonneg⟩
  refine ⟨F, hF, fun x hxF ↦ ?_⟩
  have : Nonempty (Metric.sphere (0 : E) 1) := ⟨x⟩
  have hbF : BddBelow (Set.range fun G : {G : Convex.FlagHalfspace E // (x : E) ∈ G.toSet} ↦
      P.real {y : Metric.sphere (0 : E) 1 | (y : E) ∈ G.1.toSet}) :=
    ⟨0, Set.forall_mem_range.2 fun _ ↦ measureReal_nonneg⟩
  have hmin : ∀ y : Metric.sphere (0 : E) 1,
      P.real {z : Metric.sphere (0 : E) 1 | (z : E) ∈ F.toSet} ≤ angularHalfspaceDepth P y := by
    intro y
    have : Nonempty {G : Convex.FlagHalfspace E // (y : E) ∈ G.toSet} :=
      let ⟨G, hyG, _⟩ := exists_flagHalfspace_angularHalfspaceDepth_eq P y; ⟨⟨G, hyG⟩⟩
    rw [angularHalfspaceDepth_eq_iInf_flagHalfspace P y, hF]
    exact le_ciInf fun G ↦ ciInf_le hbG G.1
  have hle : angularHalfspaceDepth P x ≤
      P.real {z : Metric.sphere (0 : E) 1 | (z : E) ∈ F.toSet} := by
    rw [angularHalfspaceDepth_eq_iInf_flagHalfspace P x]; exact ciInf_le hbF ⟨F, hxF⟩
  have hEq : angularHalfspaceDepth P x =
      P.real {z : Metric.sphere (0 : E) 1 | (z : E) ∈ F.toSet} := le_antisymm hle (hmin x)
  rw [hEq]
  exact le_antisymm (le_ciInf hmin)
    ((ciInf_le ⟨0, Set.forall_mem_range.2 (angularHalfspaceDepth_nonneg P)⟩ x).trans_eq hEq)

/-- **Antipodal minimum identity**: at least one of `x` and `-x` attains the global minimum
angular halfspace depth. -/
theorem min_angularHalfspaceDepth_neg_eq_iInf (P : Measure (Metric.sphere (0 : E) 1))
    [IsFiniteMeasure P] (x : Metric.sphere (0 : E) 1) :
    min (angularHalfspaceDepth P x) (angularHalfspaceDepth P (-x)) =
      ⨅ y : Metric.sphere (0 : E) 1, angularHalfspaceDepth P y := by
  obtain ⟨F, _, hF⟩ := exists_flagHalfspace_min_angularHalfspaceDepth P
  have hx0 : (x : E) ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere x; simp [h0] at h1
  have hb : BddBelow (Set.range (angularHalfspaceDepth P)) :=
    ⟨0, Set.forall_mem_range.2 (angularHalfspaceDepth_nonneg P)⟩
  refine le_antisymm ?_ (le_min (ciInf_le hb x) (ciInf_le hb (-x)))
  by_cases hx : (x : E) ∈ F.toSet
  · exact (min_le_left _ _).trans_eq (hF x hx)
  · have hnx : ((-x : Metric.sphere (0 : E) 1) : E) ∈ F.toSet := by
      rw [coe_neg_sphere]; exact (F.mem_iff_neg_notMem (neg_ne_zero.2 hx0)).2 (by simpa using hx)
    exact (min_le_right _ _).trans_eq (hF (-x) hnx)

/-- **Minimality at the anti-median (`D₄`)**: any maximizer `μ` of `angularHalfspaceDepth P`
satisfies `angularHalfspaceDepth P (-μ) = ⨅ y, angularHalfspaceDepth P y`. -/
theorem angularHalfspaceDepth_neg_eq_iInf_of_isMax (P : Measure (Metric.sphere (0 : E) 1))
    [IsFiniteMeasure P] {μ : Metric.sphere (0 : E) 1}
    (hmax : ∀ y : Metric.sphere (0 : E) 1, angularHalfspaceDepth P y ≤ angularHalfspaceDepth P μ) :
    angularHalfspaceDepth P (-μ) = ⨅ y : Metric.sphere (0 : E) 1, angularHalfspaceDepth P y := by
  have h := min_angularHalfspaceDepth_neg_eq_iInf P μ; rwa [min_eq_right (hmax (-μ))] at h

/-- **Minimality at the anti-median (`D₄`, median-set form)**: if `μ ∈ angularHalfspaceMedian P`,
then `-μ` attains the global infimum depth. -/
theorem angularHalfspaceDepth_neg_eq_iInf_of_mem_median (P : Measure (Metric.sphere (0 : E) 1))
    [IsFiniteMeasure P] {μ : Metric.sphere (0 : E) 1} (hμ : μ ∈ angularHalfspaceMedian P) :
    angularHalfspaceDepth P (-μ) = ⨅ y : Metric.sphere (0 : E) 1, angularHalfspaceDepth P y :=
  angularHalfspaceDepth_neg_eq_iInf_of_isMax P fun y ↦
    (le_angularHalfspaceMaxDepth P y).trans_eq (mem_angularHalfspaceMedian.1 hμ).symm

end FlagAttainment

/-! ### 6. Rotational Symmetry and Maximality at the Center (`D₂`) -/

section RotationalSymmetry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Two unit vectors `x, y` with equal inner product against `μ` are related by a linear isometric
equivalence fixing `(μ : E)`. -/
theorem exists_linearIsometryEquiv_fix_apply_eq_of_inner_eq (μ x y : Metric.sphere (0 : E) 1)
    (hxy : ⟪(x : E), (μ : E)⟫ = ⟪(y : E), (μ : E)⟫) :
    ∃ O : E ≃ₗᵢ[ℝ] E, O (μ : E) = (μ : E) ∧ O (x : E) = (y : E) := by
  let v : Fin 2 → E := fun i ↦ if i = 0 then (μ : E) else (x : E)
  let w : Fin 2 → E := fun i ↦ if i = 0 then (μ : E) else (y : E)
  have hgram : ∀ i j : Fin 2, ⟪v i, v j⟫ = ⟪w i, w j⟫ := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [v, w, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      one_ne_zero, ↓reduceIte]
    · rw [real_inner_comm]; rw [hxy, real_inner_comm]
    · exact hxy
    · rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x,
        norm_eq_of_mem_sphere y]
  obtain ⟨O, hO⟩ := TauCeti.exists_linearIsometryEquiv_of_inner_eq hgram
  exact ⟨O, hO 0, hO 1⟩

/-- For `P` rotationally symmetric around `μ`, `angularHalfspaceDepth P x` depends only on
`⟪(x : E), (μ : E)⟫`. -/
theorem angularHalfspaceDepth_eq_of_inner_eq_of_isRotSymmetric [MeasurableSpace E] [BorelSpace E]
    {P : Measure (Metric.sphere (0 : E) 1)} {μ x y : Metric.sphere (0 : E) 1}
    (hP : IsRotSymmetricSphereMeasure P μ)
    (hxy : ⟪(x : E), (μ : E)⟫ = ⟪(y : E), (μ : E)⟫) :
    angularHalfspaceDepth P x = angularHalfspaceDepth P y := by
  obtain ⟨O, hOμ, hOxy⟩ := exists_linearIsometryEquiv_fix_apply_eq_of_inner_eq μ x y hxy
  have hmap : P.map O.unitSphereEquiv = P := (isRotSymmetricSphereMeasure_iff.1 hP) O hOμ
  have hOe : O.unitSphereEquiv x = y := Subtype.ext (by simp [hOxy])
  have h := angularHalfspaceDepth_map_unitSphereEquiv P O x
  rw [hmap, hOe] at h; exact h.symm

/-- **Maximality at the center (`D₂`)**: if `P` is a finite Borel measure on
`Metric.sphere (0 : E) 1` rotationally symmetric around `μ`, then
`max (angularHalfspaceDepth P μ) (angularHalfspaceDepth P (-μ)) = angularHalfspaceMaxDepth P`. -/
theorem max_angularHalfspaceDepth_neg_of_isRotSymmetricSphereMeasure [MeasurableSpace E]
    [BorelSpace E] (P : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure P]
    {μ : Metric.sphere (0 : E) 1} (hP : IsRotSymmetricSphereMeasure P μ) :
    max (angularHalfspaceDepth P μ) (angularHalfspaceDepth P (-μ)) =
      angularHalfspaceMaxDepth P := by
  have : Nonempty (Metric.sphere (0 : E) 1) := ⟨μ⟩
  refine le_antisymm (max_le (le_angularHalfspaceMaxDepth P μ) (le_angularHalfspaceMaxDepth P (-μ)))
    (ciSup_le fun y ↦ ?_)
  by_contra hlt; rw [not_le] at hlt
  set α : ℝ := angularHalfspaceDepth P y
  have hμ_not : μ ∉ angularHalfspaceRegion P α :=
    by rw [mem_angularHalfspaceRegion, not_le]; exact (le_max_left _ _).trans_lt hlt
  have hnegμ_not : -μ ∉ angularHalfspaceRegion P α :=
    by rw [mem_angularHalfspaceRegion, not_le]; exact (le_max_right _ _).trans_lt hlt
  have hconv : Convex ℝ (Metric.posRadialCone (Subtype.val '' angularHalfspaceRegion P α)) :=
    Metric.isSphericalConvex_iff.1 (isSphericalConvex_angularHalfspaceRegion_of_ne_univ
      fun huniv ↦ hμ_not (huniv ▸ Set.mem_univ μ))
  let O : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (μ : E)).reflection
  have hOμ : O (μ : E) = (μ : E) :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  have hOy_depth : angularHalfspaceDepth P (O.unitSphereEquiv y) = α := by
    have h := angularHalfspaceDepth_map_unitSphereEquiv P O y
    rwa [(isRotSymmetricSphereMeasure_iff.1 hP) O hOμ] at h
  have hcomb : (1 / 2 : ℝ) • (y : E) + (1 / 2 : ℝ) • (O.unitSphereEquiv y : E) =
      ⟪(y : E), (μ : E)⟫ • (μ : E) := by
    rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply]
    have hO_apply : O (y : E) = (2 * ⟪(y : E), (μ : E)⟫) • (μ : E) - (y : E) := by
      dsimp only [O]
      rw [Submodule.reflection_singleton_apply, RCLike.ofReal_real_eq_id, id_eq,
        norm_eq_of_mem_sphere μ, one_pow, div_one, real_inner_comm (μ : E) (y : E), ← smul_assoc]
      norm_num
    rw [hO_apply, smul_sub, smul_smul]; module
  have hrad_comb : ⟪(y : E), (μ : E)⟫ • (μ : E) ∈
      Metric.posRadialCone (Subtype.val '' angularHalfspaceRegion P α) := by
    rw [← hcomb]
    exact hconv (Metric.subset_posRadialCone _ ⟨y, mem_angularHalfspaceRegion.2 le_rfl, rfl⟩)
      (Metric.subset_posRadialCone _ ⟨O.unitSphereEquiv y,
        mem_angularHalfspaceRegion.2 hOy_depth.ge, rfl⟩) (by norm_num) (by norm_num) (by norm_num)
  rcases lt_trichotomy ⟪(y : E), (μ : E)⟫ 0 with hc_neg | hc_zero | hc_pos
  · obtain ⟨_, ⟨a, ha, rfl⟩, t, ht, heq⟩ := Metric.mem_posRadialCone.1 hrad_comb
    refine hnegμ_not (Metric.coe_mem_posRadialCone_iff.1 (Metric.mem_posRadialCone.2
      ⟨(a : E), ⟨a, ha, rfl⟩, t / (-⟪(y : E), (μ : E)⟫), div_pos ht (neg_pos.2 hc_neg), ?_⟩))
    rw [coe_neg_sphere, div_eq_inv_mul, mul_smul, ← heq, smul_smul,
      show (-⟪(y : E), (μ : E)⟫)⁻¹ * ⟪(y : E), (μ : E)⟫ = -1 from by
        rw [inv_neg, neg_mul, inv_mul_cancel₀ hc_neg.ne],
      neg_one_smul]
  · have hOy_eq_neg : O.unitSphereEquiv y = -y := Subtype.ext <| by
      rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, coe_neg_sphere]
      dsimp only [O]; rw [Submodule.reflection_singleton_apply, real_inner_comm, hc_zero]; simp
    have hmin_y := min_angularHalfspaceDepth_neg_eq_iInf P y
    rw [← hOy_eq_neg, hOy_depth, min_self] at hmin_y
    exact hμ_not (mem_angularHalfspaceRegion.2 (le_of_eq_of_le hmin_y
      (ciInf_le ⟨0, Set.forall_mem_range.2 (angularHalfspaceDepth_nonneg P)⟩ μ)))
  · obtain ⟨_, ⟨a, ha, rfl⟩, t, ht, heq⟩ := Metric.mem_posRadialCone.1 hrad_comb
    refine hμ_not (Metric.coe_mem_posRadialCone_iff.1 (Metric.mem_posRadialCone.2
      ⟨(a : E), ⟨a, ha, rfl⟩, t / ⟪(y : E), (μ : E)⟫, div_pos ht hc_pos, ?_⟩))
    rw [div_eq_inv_mul, mul_smul, ← heq, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]

end RotationalSymmetry

/-! ### 7. Nontrivial Witnesses on `EuclideanSpace ℝ (Fin 2)` and General Spheres -/

section Witnesses

private lemma neg_unitSphereEquiv_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (y : Metric.sphere (0 : E) 1) :
    (LinearIsometryEquiv.neg ℝ (E := E)).unitSphereEquiv y = -y :=
  Subtype.ext (by rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply]; rfl)

private lemma map_unitSphereEquiv_uniformSphereMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (O : E ≃ₗᵢ[ℝ] E) :
    (TauCeti.Probability.uniformSphereMeasure E).map O.unitSphereEquiv =
      TauCeti.Probability.uniformSphereMeasure E := by
  have heq : (O.unitSphereEquiv : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) =
      Subtype.map O fun x hx ↦ by simpa using hx :=
    funext fun x ↦ Subtype.ext (O.coe_unitSphereEquiv_apply x)
  rw [heq]; exact O.map_uniformSphereMeasure

/-- Every `TauCeti.Probability.uniformSphereMeasure E` is rotationally symmetric around every
`μ : Metric.sphere (0 : E) 1`. -/
theorem isRotSymmetricSphereMeasure_uniformSphereMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Metric.sphere (0 : E) 1) :
    IsRotSymmetricSphereMeasure (TauCeti.Probability.uniformSphereMeasure E) μ :=
  fun O _ ↦ map_unitSphereEquiv_uniformSphereMeasure O

/-- Every `TauCeti.Probability.uniformSphereMeasure E` is smooth (equator-null). -/
theorem isSmoothSphereMeasure_uniformSphereMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsSmoothSphereMeasure (TauCeti.Probability.uniformSphereMeasure E) := by
  intro u
  have hsub : Ioo (0 : ℝ) 1 • (Subtype.val '' TauCeti.sphereEquator (u : E)) ⊆
      ((ℝ ∙ (u : E))ᗮ : Set E) := by
    rintro _ ⟨r, _, _, ⟨q, hq, rfl⟩, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.2
      (by rw [real_inner_smul_left, TauCeti.mem_sphereEquator.1 hq, mul_zero])
  have hne_top : (ℝ ∙ (u : E))ᗮ ≠ ⊤ := fun heq ↦ by
    have h0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1
      (heq ▸ Submodule.mem_top : (u : E) ∈ (ℝ ∙ (u : E))ᗮ)
    have h1 : ⟪(u : E), (u : E)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow]
    linarith
  have hvol0 : (volume : Measure E)
      (Ioo (0 : ℝ) 1 • (Subtype.val '' TauCeti.sphereEquator (u : E))) = 0 :=
    measure_mono_null hsub (Measure.addHaar_submodule volume (ℝ ∙ (u : E))ᗮ hne_top)
  have htoSphere0 : (volume : Measure E).toSphere (TauCeti.sphereEquator (u : E)) = 0 := by
    rw [Measure.toSphere_apply' _ (TauCeti.isClosed_sphereEquator _).measurableSet, hvol0, mul_zero]
  rw [TauCeti.Probability.uniformSphereMeasure_def, _root_.smul_apply, smul_eq_mul, htoSphere0,
    mul_zero]

/-- No `TauCeti.Probability.uniformSphereMeasure E` has a dominant hemisphere in a nontrivial
finite-dimensional real inner product space `E`. -/
theorem not_hasDominantHemisphere_uniformSphereMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ¬ HasDominantHemisphere (TauCeti.Probability.uniformSphereMeasure E) := by
  rintro ⟨u, hu⟩; let B := Metric.closedHemisphere (u : E)
  have hB_meas : MeasurableSet B := (Metric.isClosed_closedHemisphere _).measurableSet
  have hU_pos : 0 < (volume : Measure E).toSphere (Metric.openHemisphere (u : E)) :=
    (Metric.isOpen_openHemisphere _).measure_pos _ ⟨u, Metric.mem_openHemisphere.2 (by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u]; norm_num)⟩
  have hU_sub : Metric.openHemisphere (u : E) ⊆ B := by
    dsimp only [B]; rw [Metric.openHemisphere_def, Metric.closedHemisphere_def]
    exact Metric.openSphericalCap_subset_closedSphericalCap (u : E) 0
  have hlt := hu B hB_meas Subset.rfl (lt_of_lt_of_le hU_pos (measure_mono hU_sub))
  let O := LinearIsometryEquiv.neg ℝ (E := E)
  have hO_meas := measurable_unitSphereEquiv O
  have hB'_eq : (- ·) '' B = O.unitSphereEquiv ⁻¹' B := by
    ext y; simp only [Set.mem_image, Set.mem_preimage]; rw [neg_unitSphereEquiv_apply]
    exact ⟨fun ⟨z, hz, hz_eq⟩ ↦ by rw [← hz_eq, neg_neg]; exact hz, fun hy ↦ ⟨-y, hy, neg_neg y⟩⟩
  have heq : TauCeti.Probability.uniformSphereMeasure E ((- ·) '' B) =
      TauCeti.Probability.uniformSphereMeasure E B := by
    conv_lhs => rw [← map_unitSphereEquiv_uniformSphereMeasure O]
    rw [Measure.map_apply hO_meas (hB'_eq ▸ hO_meas hB_meas), hB'_eq]
    congr 1; ext y; rw [Set.mem_preimage, Set.mem_preimage, neg_unitSphereEquiv_apply,
      neg_unitSphereEquiv_apply, neg_neg]
  exact hlt.ne heq

private lemma uniformSphereMeasure_closedHemisphere_eq_half {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (u : Metric.sphere (0 : E) 1) :
    TauCeti.Probability.uniformSphereMeasure E (Metric.closedHemisphere (u : E)) = 2⁻¹ := by
  let P := TauCeti.Probability.uniformSphereMeasure E; let O := LinearIsometryEquiv.neg ℝ (E := E)
  have hO_pre : O.unitSphereEquiv ⁻¹' Metric.closedHemisphere (u : E) =
      Metric.closedHemisphere (-u : E) := by
    ext y; rw [Set.mem_preimage, neg_unitSphereEquiv_apply, Metric.mem_closedHemisphere,
      Metric.mem_closedHemisphere, coe_neg_sphere, inner_neg_left, inner_neg_right]
  have hsym : P (Metric.closedHemisphere (u : E)) = P (Metric.closedHemisphere (-u : E)) := by
    dsimp only [P]; conv_lhs => rw [← map_unitSphereEquiv_uniformSphereMeasure O]
    rw [Measure.map_apply (measurable_unitSphereEquiv O)
      (Metric.isClosed_closedHemisphere _).measurableSet, hO_pre]
  have hsmooth : P (Metric.closedHemisphere (-u : E)) = P (Metric.openHemisphere (-u : E)) :=
    isSmoothSphereMeasure_uniformSphereMeasure.measure_closedHemisphere_eq_openHemisphere (-u)
  have hcompl : (Metric.closedHemisphere (u : E))ᶜ = Metric.openHemisphere (-u : E) := by
    simpa only [Metric.closedHemisphere_def, Metric.openHemisphere_def, neg_zero] using
      Metric.compl_closedSphericalCap (u : E) 0
  have hadd : P (Metric.closedHemisphere (u : E)) + P (Metric.openHemisphere (-u : E)) = 1 := by
    rw [← hcompl, measure_add_measure_compl (Metric.isClosed_closedHemisphere _).measurableSet,
      measure_univ]
  rw [← hsmooth, ← hsym, ← two_mul] at hadd
  have := congrArg ((2⁻¹ : ℝ≥0∞) * ·) hadd
  rwa [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul, mul_one] at this

/-- Every closed hemisphere has mass `1 / 2` under `TauCeti.Probability.uniformSphereMeasure E`. -/
theorem angularHalfspaceDepth_uniformSphereMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (x : Metric.sphere (0 : E) 1) :
    angularHalfspaceDepth (TauCeti.Probability.uniformSphereMeasure E) x = 1 / 2 := by
  have hx_ne : (x : E) ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere x; simp [h0] at h1
  have : Nontrivial E := ⟨⟨(x : E), 0, hx_ne⟩⟩
  have hhemi : ∀ u : Metric.sphere (0 : E) 1,
      (TauCeti.Probability.uniformSphereMeasure E).real (Metric.closedHemisphere (u : E)) =
        1 / 2 := fun u ↦ by
    rw [measureReal_def, uniformSphereMeasure_closedHemisphere_eq_half u,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  rw [angularHalfspaceDepth_def]; simp_rw [hhemi]
  have := nonempty_closedHemisphere_subtype x; exact ciInf_const

private noncomputable def finTwoUnit (i : Fin 2) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single i 1, by simp⟩

private lemma finTwoUnit_ne_neg (i : Fin 2) : finTwoUnit i ≠ -finTwoUnit i := by
  intro h
  have hc := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
    (x : EuclideanSpace ℝ (Fin 2)) i) h
  simp only [finTwoUnit, coe_neg_sphere, PiLp.neg_apply, EuclideanSpace.single] at hc
  norm_num at hc

/-- Positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)` for
`IsRotSymmetricSphereMeasure`. -/
theorem exists_isRotSymmetricSphereMeasure_and_not_euclideanFinTwo :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (P₁ P₂ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
        (μ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
        IsProbabilityMeasure P₁ ∧ IsRotSymmetricSphereMeasure P₁ μ ∧
        IsProbabilityMeasure P₂ ∧ ¬ IsRotSymmetricSphereMeasure P₂ μ := by
  let e₁ := finTwoUnit 0; let e₂ := finTwoUnit 1
  refine ⟨inferInstance, TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)),
    Measure.dirac e₂, e₁, inferInstance,
    isRotSymmetricSphereMeasure_uniformSphereMeasure e₁, inferInstance, fun hrot ↦ ?_⟩
  let O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ℝ ∙ (e₁ : EuclideanSpace ℝ (Fin 2))).reflection
  have hOμ : O (e₁ : EuclideanSpace ℝ (Fin 2)) = (e₁ : EuclideanSpace ℝ (Fin 2)) :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  have hOe₂ : O.unitSphereEquiv e₂ = -e₂ := Subtype.ext <| by
    rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, coe_neg_sphere]
    refine Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [e₁, e₂, finTwoUnit, EuclideanSpace.inner_single_right]
  have hmap := (isRotSymmetricSphereMeasure_iff.1 hrot) O hOμ
  rw [Measure.map_dirac' (measurable_unitSphereEquiv O) e₂, hOe₂] at hmap
  have hval := congrArg (fun ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ↦
    ν ({e₂} : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) hmap
  have hnot : (-e₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∉
      ({e₂} : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
    simpa [e₂] using (finTwoUnit_ne_neg 1).symm
  rw [Measure.dirac_apply' _ (measurableSet_singleton e₂),
    Measure.dirac_apply' _ (measurableSet_singleton e₂),
    Set.indicator_of_mem (Set.mem_singleton e₂), Set.indicator_of_notMem hnot] at hval
  exact zero_ne_one hval

/-- Positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)` for `IsSmoothSphereMeasure`. -/
theorem exists_isSmoothSphereMeasure_and_not_euclideanFinTwo :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ P₁ P₂ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
        IsProbabilityMeasure P₁ ∧ IsSmoothSphereMeasure P₁ ∧
        IsProbabilityMeasure P₂ ∧ ¬ IsSmoothSphereMeasure P₂ := by
  let e₁ := finTwoUnit 0; let e₂ := finTwoUnit 1
  refine ⟨inferInstance, TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)),
    Measure.dirac e₁, inferInstance, isSmoothSphereMeasure_uniformSphereMeasure,
    inferInstance, fun hsm ↦ ?_⟩
  have hmem : e₁ ∈ TauCeti.sphereEquator (e₂ : EuclideanSpace ℝ (Fin 2)) := by
    rw [TauCeti.mem_sphereEquator]; simp [e₁, e₂, finTwoUnit, EuclideanSpace.inner_single_right]
  have h0 := hsm e₂
  rw [Measure.dirac_apply' _ (TauCeti.isClosed_sphereEquator _).measurableSet,
    Set.indicator_of_mem hmem, Pi.one_apply] at h0
  exact one_ne_zero h0

/-- Positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)` for
`HasDominantHemisphere`, using a `withDensity` tilt of `uniformSphereMeasure`. -/
theorem exists_hasDominantHemisphere_and_not_euclideanFinTwo :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ P₁ P₂ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
        IsProbabilityMeasure P₁ ∧ HasDominantHemisphere P₁ ∧
        IsProbabilityMeasure P₂ ∧ ¬ HasDominantHemisphere P₂ := by
  classical
  let E₂ := EuclideanSpace ℝ (Fin 2); let S₁ := Metric.sphere (0 : E₂) 1
  let e₁ : S₁ := finTwoUnit 0; let μ₀ := TauCeti.Probability.uniformSphereMeasure E₂
  let U₁ : Set S₁ := Metric.openHemisphere (e₁ : E₂)
  let U₂ : Set S₁ := Metric.openHemisphere (-e₁ : E₂)
  let Eq₀ : Set S₁ := TauCeti.sphereEquator (e₁ : E₂)
  let w : S₁ → ℝ≥0∞ := fun x ↦ if x ∈ U₁ then 3 / 2 else if x ∈ U₂ then 1 / 2 else 1
  let P₁ := μ₀.withDensity w
  let O := LinearIsometryEquiv.neg ℝ (E := E₂)
  have hO_meas := measurable_unitSphereEquiv O
  have hU_disj : Disjoint U₁ U₂ := Set.disjoint_left.2 fun x hx₁ hx₂ ↦ by
    rw [Metric.mem_openHemisphere] at hx₁
    dsimp only [U₂] at hx₂; rw [Metric.mem_openHemisphere, inner_neg_right] at hx₂; linarith
  have hμ₀_Eq : μ₀ Eq₀ = 0 := isSmoothSphereMeasure_uniformSphereMeasure e₁
  have hμ₀_U₁ : μ₀ U₁ = 2⁻¹ :=
    (isSmoothSphereMeasure_uniformSphereMeasure.measure_closedHemisphere_eq_openHemisphere
      e₁).symm.trans (uniformSphereMeasure_closedHemisphere_eq_half e₁)
  have hμ₀_U₂ : μ₀ U₂ = 2⁻¹ := by
    have hpre : O.unitSphereEquiv ⁻¹' U₂ = U₁ := by
      ext x; rw [Set.mem_preimage, neg_unitSphereEquiv_apply, Metric.mem_openHemisphere,
        Metric.mem_openHemisphere, coe_neg_sphere, inner_neg_left, inner_neg_right, neg_neg]
    dsimp only [μ₀]
    rw [← map_unitSphereEquiv_uniformSphereMeasure O,
      Measure.map_apply hO_meas (Metric.isOpen_openHemisphere _).measurableSet, hpre, hμ₀_U₁]
  have hU_compl : (U₁ ∪ U₂)ᶜ = Eq₀ := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_union, not_or]
    rw [show x ∈ U₁ ↔ 0 < ⟪(x : E₂), (e₁ : E₂)⟫ from Metric.mem_openHemisphere,
      show x ∈ U₂ ↔ 0 < ⟪(x : E₂), -(e₁ : E₂)⟫ from by
        dsimp only [U₂]; rw [Metric.mem_openHemisphere],
      inner_neg_right, TauCeti.mem_sphereEquator]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm (not_lt.1 h₁) (neg_nonpos.1 (not_lt.1 h₂)),
      fun h ↦ by simp [h]⟩
  have hP₁_prob : IsProbabilityMeasure P₁ := ⟨by
    rw [withDensity_apply w MeasurableSet.univ, setLIntegral_univ]
    have hsplit : ∫⁻ x, w x ∂μ₀ = ∫⁻ x in U₁ ∪ U₂, w x ∂μ₀ := by
      rw [← lintegral_add_compl w ((Metric.isOpen_openHemisphere _).measurableSet.union
        (Metric.isOpen_openHemisphere _).measurableSet), hU_compl,
        setLIntegral_measure_zero Eq₀ w hμ₀_Eq, add_zero]
    rw [hsplit, Measure.restrict_union hU_disj (Metric.isOpen_openHemisphere _).measurableSet,
      lintegral_add_measure]
    have hw₁ : ∫⁻ x in U₁, w x ∂μ₀ = (3 / 2) * 2⁻¹ := by
      rw [setLIntegral_congr_fun (g := fun _ ↦ (3 / 2 : ℝ≥0∞))
        (Metric.isOpen_openHemisphere _).measurableSet
        (fun _ hx ↦ ite_eq_left_iff.2 fun h ↦ absurd hx h), setLIntegral_const, hμ₀_U₁]
    have hw₂ : ∫⁻ x in U₂, w x ∂μ₀ = (1 / 2) * 2⁻¹ := by
      rw [setLIntegral_congr_fun (g := fun _ ↦ (1 / 2 : ℝ≥0∞))
        (Metric.isOpen_openHemisphere _).measurableSet (fun _ hx ↦
          (ite_eq_right_iff.2 fun h ↦ absurd hx (Set.disjoint_left.1 hU_disj h)).trans
            (ite_eq_left_iff.2 fun h ↦ absurd hx h)),
        setLIntegral_const, hμ₀_U₂]
    rw [hw₁, hw₂, ← add_mul, ← ENNReal.add_div, show (3 + 1 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_div_cancel_right (by norm_num) (by norm_num),
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩
  refine ⟨inferInstance, P₁, μ₀, hP₁_prob, ⟨e₁, fun B hB hBsub hBvol ↦ ?_⟩, inferInstance,
    not_hasDominantHemisphere_uniformSphereMeasure⟩
  let B₀ := B ∩ U₁
  have hB₀_meas : MeasurableSet B₀ := hB.inter (Metric.isOpen_openHemisphere _).measurableSet
  have hB_sdiff : B \ B₀ ⊆ Eq₀ := fun x ⟨hxB, hxnot⟩ ↦ by
    have hxcl := hBsub hxB; have hx_notU₁ : x ∉ U₁ := fun h ↦ hxnot ⟨hxB, h⟩
    rw [Metric.mem_closedHemisphere] at hxcl; rw [Metric.mem_openHemisphere, not_lt] at hx_notU₁
    exact TauCeti.mem_sphereEquator.2 (le_antisymm hx_notU₁ hxcl)
  have hμ₀_sdiff : μ₀ (B \ B₀) = 0 := measure_mono_null hB_sdiff hμ₀_Eq
  have hvol_sdiff : (volume : Measure E₂).toSphere (B \ B₀) = 0 := by
    have h0 : ((volume : Measure E₂).toSphere Set.univ)⁻¹ *
        (volume : Measure E₂).toSphere (B \ B₀) = 0 := by
      dsimp only [μ₀] at hμ₀_sdiff
      simpa only [TauCeti.Probability.uniformSphereMeasure_def, _root_.smul_apply, smul_eq_mul]
        using hμ₀_sdiff
    exact (mul_eq_zero.1 h0).resolve_left (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
  have hBvol₀ : 0 < (volume : Measure E₂).toSphere B₀ := by
    have hle : (volume : Measure E₂).toSphere B ≤
        (volume : Measure E₂).toSphere B₀ + (volume : Measure E₂).toSphere (B \ B₀) := by
      calc (volume : Measure E₂).toSphere B
          = (volume : Measure E₂).toSphere (B₀ ∪ (B \ B₀)) := by
            rw [Set.union_sdiff_cancel Set.inter_subset_left]
        _ ≤ _ := measure_union_le _ _
    rw [hvol_sdiff, add_zero] at hle; exact lt_of_lt_of_le hBvol hle
  have hμ₀_B₀_pos : 0 < μ₀ B₀ := by
    dsimp only [μ₀]; rw [TauCeti.Probability.uniformSphereMeasure_def, _root_.smul_apply,
      smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) hBvol₀.ne'
  have hP₁_B : P₁ B = (3 / 2) * μ₀ B₀ := by
    have hP₁_sdiff : P₁ (B \ B₀) = 0 := withDensity_absolutelyContinuous μ₀ w hμ₀_sdiff
    have hP₁_B₀ : P₁ B₀ = (3 / 2) * μ₀ B₀ := by
      rw [withDensity_apply w hB₀_meas, setLIntegral_congr_fun (g := fun _ ↦ (3 / 2 : ℝ≥0∞))
        hB₀_meas (fun _ hx ↦ ite_eq_left_iff.2 fun h ↦ absurd hx.2 h), setLIntegral_const]
    rw [← Set.union_sdiff_cancel (Set.inter_subset_left (s := B) (t := U₁)),
      measure_union disjoint_sdiff_self_right (hB.diff hB₀_meas), hP₁_B₀, hP₁_sdiff, add_zero]
  let B' := O.unitSphereEquiv ⁻¹' B; let B₀' := O.unitSphereEquiv ⁻¹' B₀
  have hB'_eq : (- ·) '' B = B' := by
    ext y; simp only [Set.mem_image, Set.mem_preimage, B']; rw [neg_unitSphereEquiv_apply]
    exact ⟨fun ⟨z, hz, hz_eq⟩ ↦ by rw [← hz_eq, neg_neg]; exact hz, fun hy ↦ ⟨-y, hy, neg_neg y⟩⟩
  have hμ₀_B₀' : μ₀ B₀' = μ₀ B₀ := by
    dsimp only [μ₀, B₀']; conv_rhs => rw [← map_unitSphereEquiv_uniformSphereMeasure O]
    rw [Measure.map_apply hO_meas hB₀_meas]
  have hμ₀_sdiff' : μ₀ (B' \ B₀') = 0 := by
    have heq : B' \ B₀' = O.unitSphereEquiv ⁻¹' (B \ B₀) := rfl
    rw [heq]; dsimp only [μ₀]
    rw [← Measure.map_apply hO_meas (hB.diff hB₀_meas), map_unitSphereEquiv_uniformSphereMeasure O]
    exact hμ₀_sdiff
  have hP₁_B' : P₁ ((- ·) '' B) = (1 / 2) * μ₀ B₀ := by
    have hP₁_sdiff' : P₁ (B' \ B₀') = 0 := withDensity_absolutelyContinuous μ₀ w hμ₀_sdiff'
    have hsub' : B₀' ⊆ U₂ := fun x hx ↦ by
      have hxU₁ : -x ∈ U₁ := by
        rw [← neg_unitSphereEquiv_apply (E := E₂)]; exact (hx : O.unitSphereEquiv x ∈ B₀).2
      rw [Metric.mem_openHemisphere, coe_neg_sphere, inner_neg_left] at hxU₁
      dsimp only [U₂]; rw [Metric.mem_openHemisphere, inner_neg_right]; exact hxU₁
    have hP₁_B₀' : P₁ B₀' = (1 / 2) * μ₀ B₀ := by
      rw [withDensity_apply w (hO_meas hB₀_meas),
        setLIntegral_congr_fun (g := fun _ ↦ (1 / 2 : ℝ≥0∞)) (hO_meas hB₀_meas) (fun _ hx ↦
          (ite_eq_right_iff.2 fun h ↦ absurd (hsub' hx) (Set.disjoint_left.1 hU_disj h)).trans
            (ite_eq_left_iff.2 fun h ↦ absurd (hsub' hx) h)),
        setLIntegral_const, hμ₀_B₀']
    rw [hB'_eq, ← Set.union_sdiff_cancel (show B₀' ⊆ B' from
          Set.preimage_mono Set.inter_subset_left),
      measure_union disjoint_sdiff_self_right ((hO_meas hB).diff (hO_meas hB₀_meas)),
      hP₁_B₀', hP₁_sdiff', add_zero]
  rw [hP₁_B, hP₁_B', ← ENNReal.toReal_lt_toReal
    (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num)) (measure_ne_top _ _))
    (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num)) (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hpos : 0 < (μ₀ B₀).toReal := ENNReal.toReal_pos hμ₀_B₀_pos.ne' (measure_ne_top _ _)
  have h12 : ((1 / 2 : ℝ≥0∞).toReal) = 1 / 2 := by norm_num
  have h32 : ((3 / 2 : ℝ≥0∞).toReal) = 3 / 2 := by norm_num
  rw [h12, h32]; linarith

/-- Active witnesses on `EuclideanSpace ℝ (Fin 2)` for `halfspaceDepth`, `halfspaceRegion`,
`signedHalfspaceDepth`, `angularHalfspaceDepth`, `angularHalfspaceMaxDepth`,
`angularHalfspaceMedian`, and `max_angularHalfspaceDepth_neg_of_isRotSymmetricSphereMeasure`. -/
theorem exists_depth_and_median_witnesses_euclideanFinTwo :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let e₁ : Metric.sphere (0 : E₂) 1 :=
      ⟨EuclideanSpace.single (0 : Fin 2) 1, by dsimp only [E₂]; simp⟩
    let P_euc : Measure E₂ := Measure.dirac 0
    let Q_euc : SignedMeasure E₂ := -(Measure.dirac (e₁ : E₂)).toSignedMeasure
    let P_sph : Measure (Metric.sphere (0 : E₂) 1) := Measure.dirac e₁
    halfspaceDepth P_euc 0 = 1 ∧ halfspaceDepth P_euc (e₁ : E₂) = 0 ∧
      (0 : E₂) ∈ halfspaceRegion P_euc 1 ∧ (e₁ : E₂) ∉ halfspaceRegion P_euc 1 ∧
      signedHalfspaceDepth Q_euc (e₁ : E₂) = -1 ∧
      angularHalfspaceDepth P_sph e₁ = 1 ∧ angularHalfspaceDepth P_sph (-e₁) = 0 ∧
      angularHalfspaceMaxDepth P_sph = 1 ∧ e₁ ∈ angularHalfspaceMedian P_sph ∧
      max (angularHalfspaceDepth (TauCeti.Probability.uniformSphereMeasure E₂) e₁)
        (angularHalfspaceDepth (TauCeti.Probability.uniformSphereMeasure E₂) (-e₁)) =
        angularHalfspaceMaxDepth (TauCeti.Probability.uniformSphereMeasure E₂) := by
  intro E₂ e₁ P_euc Q_euc P_sph
  have : Nonempty (Metric.sphere (0 : E₂) 1) := ⟨e₁⟩
  have he₁_0 : (0 : E₂) ∉ Metric.closedHalfspace (e₁ : E₂) (e₁ : E₂) := by
    rw [Metric.mem_closedHalfspace, inner_zero_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere e₁]; norm_num
  have hP_euc_0 : halfspaceDepth P_euc 0 = 1 := le_antisymm
    ((halfspaceDepth_le_measureReal_univ P_euc 0).trans_eq probReal_univ)
    (by rw [halfspaceDepth_eq_iInf_closedHalfspace_sphere]; refine le_ciInf fun u ↦ ?_
        have h0 : (0 : E₂) ∈ Metric.closedHalfspace 0 (u : E₂) :=
          Metric.mem_closedHalfspace.2 le_rfl
        simp [P_euc, measureReal_def, Measure.dirac_apply' _ (measurableSet_closedHalfspace _ _),
          h0])
  have hP_euc_1 : halfspaceDepth P_euc (e₁ : E₂) = 0 := le_antisymm
    (le_of_le_of_eq (halfspaceDepth_le_measureReal_closedHalfspace P_euc (e₁ : E₂) e₁) (by
      simp [P_euc, measureReal_def, Measure.dirac_apply' _ (measurableSet_closedHalfspace _ _),
        he₁_0]))
    (halfspaceDepth_nonneg P_euc (e₁ : E₂))
  have hQ_euc : signedHalfspaceDepth Q_euc (e₁ : E₂) = -1 := by
    have : Nonempty {H : Set E₂ // (∃ y : E₂, ∃ u : Metric.sphere (0 : E₂) 1,
        H = Metric.closedHalfspace y (u : E₂)) ∧ (e₁ : E₂) ∈ H} :=
      ⟨⟨Metric.closedHalfspace (e₁ : E₂) (e₁ : E₂), ⟨(e₁ : E₂), e₁, rfl⟩,
        Metric.mem_closedHalfspace.2 le_rfl⟩⟩
    have hle : signedHalfspaceDepth Q_euc (e₁ : E₂) ≤ -1 :=
      (signedHalfspaceDepth_le Q_euc (e₁ : E₂) (e₁ : E₂) e₁
        (Metric.mem_closedHalfspace.2 le_rfl)).trans_eq (by
          simp [Q_euc, Measure.toSignedMeasure_apply_measurable (measurableSet_closedHalfspace _ _),
            measureReal_def, Measure.dirac_apply' _ (measurableSet_closedHalfspace _ _),
            Metric.mem_closedHalfspace])
    have hge : -1 ≤ signedHalfspaceDepth Q_euc (e₁ : E₂) := by
      rw [signedHalfspaceDepth_def]; refine le_ciInf fun H ↦ ?_
      obtain ⟨⟨y, u, heq⟩, _⟩ := H.2
      have hmeas : MeasurableSet H.1 := heq ▸ measurableSet_closedHalfspace y (u : E₂)
      dsimp only [Q_euc]; rw [neg_apply, Measure.toSignedMeasure_apply_measurable hmeas]
      have hle1 : (Measure.dirac (e₁ : E₂)).real H.1 ≤ 1 := by
        simpa [probReal_univ] using measureReal_mono (μ := Measure.dirac (e₁ : E₂))
          (Set.subset_univ H.1)
      linarith
    exact le_antisymm hle hge
  have hP_sph_pos : angularHalfspaceDepth P_sph e₁ = 1 := le_antisymm
    (angularHalfspaceDepth_le_one P_sph e₁)
    ((le_angularHalfspaceDepth_iff P_sph e₁ 1).2 fun u hu ↦ by
      simp [P_sph, measureReal_def, Measure.dirac_apply' _
        (Metric.isClosed_closedHemisphere _).measurableSet, hu])
  have hP_sph_neg : angularHalfspaceDepth P_sph (-e₁) = 0 := le_antisymm
    (le_of_le_of_eq (angularHalfspaceDepth_le_measureReal_closedHemisphere P_sph (u := -e₁)
      (mem_closedHemisphere_self (-e₁))) (by
        have hnot : e₁ ∉ Metric.closedHemisphere ((-e₁ : Metric.sphere (0 : E₂) 1) : E₂) := by
          rw [Metric.mem_closedHemisphere, coe_neg_sphere, inner_neg_right,
            real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e₁]; norm_num
        rw [measureReal_def,
          Measure.dirac_apply' _ (Metric.isClosed_closedHemisphere _).measurableSet,
          Set.indicator_of_notMem hnot]; simp))
    (angularHalfspaceDepth_nonneg P_sph (-e₁))
  have hmax_sph : angularHalfspaceMaxDepth P_sph = 1 := le_antisymm
    (by simpa [probReal_univ] using angularHalfspaceMaxDepth_le_measureReal_univ P_sph)
    (hP_sph_pos ▸ le_angularHalfspaceMaxDepth P_sph e₁)
  exact ⟨hP_euc_0, hP_euc_1, by simp [hP_euc_0], by simp [hP_euc_1], hQ_euc,
    hP_sph_pos, hP_sph_neg, hmax_sph, by simp [hP_sph_pos, hmax_sph],
    max_angularHalfspaceDepth_neg_of_isRotSymmetricSphereMeasure _
      (isRotSymmetricSphereMeasure_uniformSphereMeasure e₁)⟩

end Witnesses

end ProbabilityTheory
