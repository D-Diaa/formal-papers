/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.NonlinearParabolicRegularity.FullyNonlinear.EllipticLiouville
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.UniformSpace.UniformApproximation

import PaperLib.Analysis.Variational.Hemivariational.ConvexBoxDomain
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Long-Range Segregation Elliptic PDE Systems and Singular-Limit Configurations

Canonical carriers and foundational API for long-range segregation elliptic PDE systems in
`EuclideanSpace ℝ (Fin n)`: outer `R`-neighborhoods of a domain, average-type and supremum-type
nonlocal interaction operators `H_R`, boundary supports and admissible Hölder boundary data with
uniform support density and mutual `R`-separation, viscosity solutions of the penalized elliptic
system, and singular-limit configurations as `ε → 0⁺`.

All theorems are proved under standard Lean axioms with zero external axioms.

## Main declarations

* `FreeBoundary.boundaryNeighborhood`, `FreeBoundary.frontier_subset_boundaryNeighborhood`,
  `FreeBoundary.disjoint_boundaryNeighborhood`, `FreeBoundary.isClosed_boundaryNeighborhood`,
  `FreeBoundary.isBounded_boundaryNeighborhood`: outer `R`-neighborhood of `Ω`.
* `FreeBoundary.NonlocalInteractionKind`, `FreeBoundary.ballAverageInteraction`,
  `FreeBoundary.ballSupInteraction`, `FreeBoundary.nonlocalInteraction`: average and supremum
  nonlocal interaction operators and nonnegativity/vanishing properties.
* `FreeBoundary.boundarySupport`, `FreeBoundary.IsAdmissibleSegregationBoundaryData`: boundary
  supports and admissible boundary data for `K` segregated populations.
* `FreeBoundary.segregationEllipticOp`, `FreeBoundary.IsSegregationViscositySolution`,
  `FreeBoundary.IsSegregationLimitConfig`, `FreeBoundary.nonneg_of_isSegregationLimitConfig`,
  `FreeBoundary.continuousOn_of_isSegregationLimitConfig`: viscosity system and singular-limit
  configurations.
* `FreeBoundary.exists_isAdmissibleSegregationBoundaryData_witness`: positive witness for
  admissible boundary data.
* `FreeBoundary.exists_isSegregationViscositySolution_witness`,
  `FreeBoundary.not_isSegregationViscositySolution_neg_const`,
  `FreeBoundary.not_isAdmissibleSegregationBoundaryData_radius_two`: solution and sharpness
  witnesses.
-/

public section

noncomputable section

namespace FreeBoundary

open Filter MeasureTheory Metric Set
open scoped NNReal ENNReal MatrixOrder Topology

/-! ### Outer Boundary Neighborhoods -/

section BoundaryNeighborhood

variable {E : Type*} [PseudoMetricSpace E]

/-- Outer `R`-neighborhood `{x ∈ Ωᶜ | dist(x, ∂Ω) ≤ R}` of a set `Ω` in a pseudometric space. -/
def boundaryNeighborhood (Ω : Set E) (R : ℝ) : Set E :=
  {x ∈ Ωᶜ | Metric.infDist x (frontier Ω) ≤ R}

/-- Definitional unfolding of `FreeBoundary.boundaryNeighborhood`. -/
theorem boundaryNeighborhood_def (Ω : Set E) (R : ℝ) :
    boundaryNeighborhood Ω R = {x ∈ Ωᶜ | Metric.infDist x (frontier Ω) ≤ R} := by
  rw [boundaryNeighborhood]

/-- Membership characterization for `FreeBoundary.boundaryNeighborhood`. -/
@[simp, grind =]
theorem mem_boundaryNeighborhood {Ω : Set E} {R : ℝ} {x : E} :
    x ∈ boundaryNeighborhood Ω R ↔ x ∉ Ω ∧ Metric.infDist x (frontier Ω) ≤ R := by
  rw [boundaryNeighborhood_def]
  rfl

/-- For an open set `Ω` and `0 ≤ R`, `frontier Ω` is contained in `boundaryNeighborhood Ω R`. -/
theorem frontier_subset_boundaryNeighborhood {Ω : Set E} (hΩ : IsOpen Ω)
    {R : ℝ} (hR : 0 ≤ R) (_hne : (frontier Ω).Nonempty) :
    frontier Ω ⊆ boundaryNeighborhood Ω R := by
  intro x hx
  refine mem_boundaryNeighborhood.mpr ⟨?_, ?_⟩
  · intro hxΩ
    have hnot := hx.2
    rw [hΩ.interior_eq] at hnot
    exact hnot hxΩ
  · rw [Metric.infDist_zero_of_mem hx]
    exact hR

/-- `Ω` is disjoint from its outer neighborhood `boundaryNeighborhood Ω R`. -/
theorem disjoint_boundaryNeighborhood (Ω : Set E) (R : ℝ) :
    Disjoint Ω (boundaryNeighborhood Ω R) :=
  Set.disjoint_left.mpr fun _ hx hmem ↦ (mem_boundaryNeighborhood.mp hmem).1 hx

/-- When `Ω` is open, `boundaryNeighborhood Ω R` is closed. -/
theorem isClosed_boundaryNeighborhood {Ω : Set E} (hΩ : IsOpen Ω) (R : ℝ) :
    IsClosed (boundaryNeighborhood Ω R) := by
  rw [boundaryNeighborhood_def]
  exact hΩ.isClosed_compl.inter
    (isClosed_le (Metric.continuous_infDist_pt (frontier Ω)) continuous_const)

/-- When `Ω` is bounded and `frontier Ω` is nonempty, `boundaryNeighborhood Ω R` is bounded. -/
theorem isBounded_boundaryNeighborhood {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    (hne : (frontier Ω).Nonempty) (R : ℝ) :
    Bornology.IsBounded (boundaryNeighborhood Ω R) := by
  obtain ⟨y₀, hy₀⟩ := hne
  have hfb : Bornology.IsBounded (frontier Ω) := hΩ.closure.subset frontier_subset_closure
  obtain ⟨C, hC⟩ := hfb.subset_closedBall y₀
  refine (isBounded_closedBall (x := y₀) (r := max R 0 + 1 + C)).subset fun x hx ↦ ?_
  have hinf : Metric.infDist x (frontier Ω) < max R 0 + 1 :=
    lt_of_le_of_lt ((mem_boundaryNeighborhood.mp hx).2.trans (le_max_left R 0)) (lt_add_one _)
  obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff ⟨y₀, hy₀⟩).mp hinf
  have hyC : dist y y₀ ≤ C := mem_closedBall.mp (hC hy)
  rw [mem_closedBall]
  exact (dist_triangle x y y₀).trans (add_le_add hxy.le hyC)

end BoundaryNeighborhood

/-! ### Nonlocal Interaction Operators -/

section NonlocalInteraction

/-- Type of nonlocal interaction operator `H_R`: ball average `(H1)` or ball supremum `(H2)`. -/
inductive NonlocalInteractionKind
  | ballAverage
  | ballSup
  deriving DecidableEq, Repr

/-- Ball-average interaction `H_R(w)(x) = ⨍ y in B_R(x), w(y) dy` in `ℝ^n`. -/
def ballAverageInteraction {n : ℕ} (R : ℝ) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⨍ y in Metric.ball x R, w y ∂volume

/-- Unapplied definitional equality for `FreeBoundary.ballAverageInteraction`. -/
theorem ballAverageInteraction_def {n : ℕ} (R : ℝ) (w : EuclideanSpace ℝ (Fin n) → ℝ) :
    ballAverageInteraction R w = fun x ↦ ⨍ y in Metric.ball x R, w y ∂volume := by
  ext x
  rw [ballAverageInteraction]

/-- Evaluation formula for `FreeBoundary.ballAverageInteraction`. -/
@[simp, grind =]
theorem ballAverageInteraction_apply {n : ℕ} (R : ℝ) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ballAverageInteraction R w x = ⨍ y in Metric.ball x R, w y ∂volume := by
  rw [ballAverageInteraction_def]

/-- Ball-supremum interaction `H_R(w)(x) = sup_{y ∈ B_R(x)} w(y)`. -/
def ballSupInteraction {E : Type*} [PseudoMetricSpace E] (R : ℝ) (w : E → ℝ) (x : E) : ℝ :=
  sSup (w '' Metric.ball x R)

/-- Unapplied definitional equality for `FreeBoundary.ballSupInteraction`. -/
theorem ballSupInteraction_def {E : Type*} [PseudoMetricSpace E] (R : ℝ) (w : E → ℝ) :
    ballSupInteraction R w = fun x ↦ sSup (w '' Metric.ball x R) := by
  ext x
  rw [ballSupInteraction]

/-- Evaluation formula for `FreeBoundary.ballSupInteraction`. -/
@[simp, grind =]
theorem ballSupInteraction_apply {E : Type*} [PseudoMetricSpace E] (R : ℝ) (w : E → ℝ) (x : E) :
    ballSupInteraction R w x = sSup (w '' Metric.ball x R) := by
  rw [ballSupInteraction_def]

/-- Unified nonlocal interaction operator `H_R` of kind `ballAverage` or `ballSup`. -/
def nonlocalInteraction {n : ℕ} (kind : NonlocalInteractionKind) (R : ℝ)
    (w : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  match kind with
  | .ballAverage => ballAverageInteraction R w x
  | .ballSup => ballSupInteraction R w x

/-- Unapplied definitional equality for `FreeBoundary.nonlocalInteraction`. -/
theorem nonlocalInteraction_def {n : ℕ} (kind : NonlocalInteractionKind) (R : ℝ)
    (w : EuclideanSpace ℝ (Fin n) → ℝ) :
    nonlocalInteraction kind R w = fun x ↦
      match kind with
      | .ballAverage => ballAverageInteraction R w x
      | .ballSup => ballSupInteraction R w x := by
  ext x
  rw [nonlocalInteraction.eq_def]
  rfl

/-- Evaluation formula for `FreeBoundary.nonlocalInteraction`. -/
@[simp, grind =]
theorem nonlocalInteraction_apply {n : ℕ} (kind : NonlocalInteractionKind) (R : ℝ)
    (w : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    nonlocalInteraction kind R w x =
      match kind with
      | .ballAverage => ballAverageInteraction R w x
      | .ballSup => ballSupInteraction R w x := by
  rw [nonlocalInteraction_def]

/-- Specialization of `nonlocalInteraction` to `NonlocalInteractionKind.ballAverage`. -/
theorem nonlocalInteraction_ballAverage {n : ℕ} (R : ℝ) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    nonlocalInteraction .ballAverage R w x = ballAverageInteraction R w x := by
  rw [nonlocalInteraction_apply]

/-- Specialization of `nonlocalInteraction` to `NonlocalInteractionKind.ballSup`. -/
theorem nonlocalInteraction_ballSup {n : ℕ} (R : ℝ) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    nonlocalInteraction .ballSup R w x = ballSupInteraction R w x := by
  rw [nonlocalInteraction_apply]

/-- Nonnegativity of `ballAverageInteraction` for functions nonnegative on `Metric.ball x R`. -/
theorem ballAverageInteraction_nonneg {n : ℕ} {R : ℝ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hw : ∀ y ∈ Metric.ball x R, 0 ≤ w y) :
    0 ≤ ballAverageInteraction R w x := by
  rw [ballAverageInteraction_apply, setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (setIntegral_nonneg measurableSet_ball hw)

/-- Nonnegativity of `ballSupInteraction` for functions nonnegative on `Metric.ball x R`. -/
theorem ballSupInteraction_nonneg {E : Type*} [PseudoMetricSpace E] {R : ℝ} {w : E → ℝ} {x : E}
    (hw : ∀ y ∈ Metric.ball x R, 0 ≤ w y) :
    0 ≤ ballSupInteraction R w x := by
  rw [ballSupInteraction_apply]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hw y hy

/-- Nonnegativity of `nonlocalInteraction` for functions nonnegative on `Metric.ball x R`. -/
theorem nonlocalInteraction_nonneg {n : ℕ} (kind : NonlocalInteractionKind) {R : ℝ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hw : ∀ y ∈ Metric.ball x R, 0 ≤ w y) :
    0 ≤ nonlocalInteraction kind R w x := by
  cases kind with
  | ballAverage => exact ballAverageInteraction_nonneg hw
  | ballSup => exact ballSupInteraction_nonneg hw

/-- The ball-average interaction of the zero function vanishes everywhere. -/
theorem ballAverageInteraction_zero {n : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ballAverageInteraction R 0 x = 0 := by
  simp [ballAverageInteraction_apply]

/-- The ball-supremum interaction of the zero function vanishes everywhere. -/
theorem ballSupInteraction_zero {E : Type*} [PseudoMetricSpace E] (R : ℝ) (x : E) :
    ballSupInteraction R (0 : E → ℝ) x = 0 := by
  rw [ballSupInteraction_apply]
  by_cases hne : (Metric.ball x R).Nonempty
  · have himg : ((0 : E → ℝ) '' Metric.ball x R) = {0} := by
      ext z
      simp only [mem_image, Pi.zero_apply, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hz⟩ ↦ hz.symm, fun hz ↦ let ⟨y, hy⟩ := hne; ⟨y, hy, hz.symm⟩⟩
    rw [himg, csSup_singleton]
  · rw [not_nonempty_iff_eq_empty.mp hne, image_empty, Real.sSup_empty]

/-- The nonlocal interaction of the zero function vanishes everywhere. -/
theorem nonlocalInteraction_zero {n : ℕ} (kind : NonlocalInteractionKind) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    nonlocalInteraction kind R 0 x = 0 := by
  cases kind with
  | ballAverage => exact ballAverageInteraction_zero R x
  | ballSup => exact ballSupInteraction_zero R x

end NonlocalInteraction

/-! ### Boundary Supports and Admissible Boundary Data -/

section BoundaryData

/-- Closed support `supp_∂(f) = closure {x ∈ boundaryNeighborhood Ω R | f x ≠ 0}`. -/
def boundarySupport {E : Type*} [PseudoMetricSpace E] (Ω : Set E) (R : ℝ) (f : E → ℝ) : Set E :=
  closure {x ∈ boundaryNeighborhood Ω R | f x ≠ 0}

/-- Unapplied definitional equality for `FreeBoundary.boundarySupport`. -/
theorem boundarySupport_def {E : Type*} [PseudoMetricSpace E] (Ω : Set E) (R : ℝ) (f : E → ℝ) :
    boundarySupport Ω R f = closure {x ∈ boundaryNeighborhood Ω R | f x ≠ 0} := by
  rw [boundarySupport]

/-- Membership characterization for `FreeBoundary.boundarySupport`. -/
@[simp, grind =]
theorem mem_boundarySupport {E : Type*} [PseudoMetricSpace E] {Ω : Set E} {R : ℝ} {f : E → ℝ}
    {x : E} :
    x ∈ boundarySupport Ω R f ↔ x ∈ closure {y ∈ boundaryNeighborhood Ω R | f y ≠ 0} := by
  rw [boundarySupport_def]

/-- `boundarySupport Ω R f` is closed. -/
theorem isClosed_boundarySupport {E : Type*} [PseudoMetricSpace E] (Ω : Set E) (R : ℝ)
    (f : E → ℝ) : IsClosed (boundarySupport Ω R f) := by
  rw [boundarySupport_def]
  exact isClosed_closure

/-- For an open set `Ω`, `boundarySupport Ω R f` is contained in `boundaryNeighborhood Ω R`. -/
theorem boundarySupport_subset_boundaryNeighborhood {E : Type*} [PseudoMetricSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) (R : ℝ) (f : E → ℝ) :
    boundarySupport Ω R f ⊆ boundaryNeighborhood Ω R := by
  rw [boundarySupport_def]
  exact closure_minimal (fun _ hx ↦ hx.1) (isClosed_boundaryNeighborhood hΩ R)

/-- Admissible boundary data `f = (f_0, …, f_{K-1})` on `boundaryNeighborhood Ω R`:
nonnegative, nontrivial, Hölder continuous, with uniform positive density of each support near
`frontier Ω`, mutual `R`-separation between distinct supports, and finitely many connected
components of `boundarySupport Ω R (f i) ∩ frontier Ω`. -/
def IsAdmissibleSegregationBoundaryData {n K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (R : ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (0 < R ∧ R ≤ 1) ∧
  (∀ i, ∀ x ∈ boundaryNeighborhood Ω R, 0 ≤ f i x) ∧
  (∀ i, ∃ x ∈ boundaryNeighborhood Ω R, f i x ≠ 0) ∧
  (∀ i, ∃ C α : ℝ≥0, 0 < α ∧ α ≤ 1 ∧ HolderOnWith C α (f i) (boundaryNeighborhood Ω R)) ∧
  (∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧
    ∀ i, ∀ x ∈ frontier Ω ∩ boundarySupport Ω R (f i), ∀ r ∈ Set.Ioo 0 r₀,
      ENNReal.ofReal c * volume (Metric.ball x r) ≤
        volume (Metric.ball x r ∩ boundarySupport Ω R (f i))) ∧
  (∀ i j, i ≠ j → ∀ x ∈ boundarySupport Ω R (f i), ∀ y ∈ boundarySupport Ω R (f j),
    R ≤ dist x y) ∧
  (∀ i, Set.Finite (Set.range (connectedComponent :
    ↥(boundarySupport Ω R (f i) ∩ frontier Ω) →
      Set ↥(boundarySupport Ω R (f i) ∩ frontier Ω))))

/-- Definitional unfolding of `FreeBoundary.IsAdmissibleSegregationBoundaryData`. -/
theorem isAdmissibleSegregationBoundaryData_def {n K : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (R : ℝ) (f : Fin K → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsAdmissibleSegregationBoundaryData Ω R f =
      ((0 < R ∧ R ≤ 1) ∧
      (∀ i, ∀ x ∈ boundaryNeighborhood Ω R, 0 ≤ f i x) ∧
      (∀ i, ∃ x ∈ boundaryNeighborhood Ω R, f i x ≠ 0) ∧
      (∀ i, ∃ C α : ℝ≥0, 0 < α ∧ α ≤ 1 ∧
        HolderOnWith C α (f i) (boundaryNeighborhood Ω R)) ∧
      (∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧
        ∀ i, ∀ x ∈ frontier Ω ∩ boundarySupport Ω R (f i), ∀ r ∈ Set.Ioo 0 r₀,
          ENNReal.ofReal c * volume (Metric.ball x r) ≤
            volume (Metric.ball x r ∩ boundarySupport Ω R (f i))) ∧
      (∀ i j, i ≠ j → ∀ x ∈ boundarySupport Ω R (f i), ∀ y ∈ boundarySupport Ω R (f j),
        R ≤ dist x y) ∧
      (∀ i, Set.Finite (Set.range (connectedComponent :
        ↥(boundarySupport Ω R (f i) ∩ frontier Ω) →
          Set ↥(boundarySupport Ω R (f i) ∩ frontier Ω))))) := by
  rw [IsAdmissibleSegregationBoundaryData]

/-- Characterization of `FreeBoundary.IsAdmissibleSegregationBoundaryData`. -/
@[simp, grind =]
theorem isAdmissibleSegregationBoundaryData_iff {n K : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ} {f : Fin K → EuclideanSpace ℝ (Fin n) → ℝ} :
    IsAdmissibleSegregationBoundaryData Ω R f ↔
      (0 < R ∧ R ≤ 1) ∧
      (∀ i, ∀ x ∈ boundaryNeighborhood Ω R, 0 ≤ f i x) ∧
      (∀ i, ∃ x ∈ boundaryNeighborhood Ω R, f i x ≠ 0) ∧
      (∀ i, ∃ C α : ℝ≥0, 0 < α ∧ α ≤ 1 ∧
        HolderOnWith C α (f i) (boundaryNeighborhood Ω R)) ∧
      (∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧
        ∀ i, ∀ x ∈ frontier Ω ∩ boundarySupport Ω R (f i), ∀ r ∈ Set.Ioo 0 r₀,
          ENNReal.ofReal c * volume (Metric.ball x r) ≤
            volume (Metric.ball x r ∩ boundarySupport Ω R (f i))) ∧
      (∀ i j, i ≠ j → ∀ x ∈ boundarySupport Ω R (f i), ∀ y ∈ boundarySupport Ω R (f j),
        R ≤ dist x y) ∧
      (∀ i, Set.Finite (Set.range (connectedComponent :
        ↥(boundarySupport Ω R (f i) ∩ frontier Ω) →
          Set ↥(boundarySupport Ω R (f i) ∩ frontier Ω)))) := by
  rw [isAdmissibleSegregationBoundaryData_def]

/-- Positivity of `R` from admissible boundary data. -/
theorem IsAdmissibleSegregationBoundaryData.radius_pos {n K : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ} {f : Fin K → EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAdmissibleSegregationBoundaryData Ω R f) : 0 < R :=
  (isAdmissibleSegregationBoundaryData_iff.mp h).1.1

/-- Upper bound `R ≤ 1` from admissible boundary data. -/
theorem IsAdmissibleSegregationBoundaryData.radius_le_one {n K : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ} {f : Fin K → EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAdmissibleSegregationBoundaryData Ω R f) : R ≤ 1 :=
  (isAdmissibleSegregationBoundaryData_iff.mp h).1.2

/-- Nonnegativity of boundary data from admissibility. -/
theorem IsAdmissibleSegregationBoundaryData.nonneg {n K : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ} {f : Fin K → EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAdmissibleSegregationBoundaryData Ω R f) :
    ∀ i, ∀ x ∈ boundaryNeighborhood Ω R, 0 ≤ f i x :=
  (isAdmissibleSegregationBoundaryData_iff.mp h).2.1

/-- Mutual `R`-separation of boundary supports from admissibility. -/
theorem IsAdmissibleSegregationBoundaryData.separated {n K : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ} {f : Fin K → EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAdmissibleSegregationBoundaryData Ω R f) :
    ∀ i j, i ≠ j → ∀ x ∈ boundarySupport Ω R (f i), ∀ y ∈ boundarySupport Ω R (f j),
      R ≤ dist x y :=
  (isAdmissibleSegregationBoundaryData_iff.mp h).2.2.2.2.2.1

end BoundaryData

/-! ### Elliptic Segregation Operator, Viscosity Solutions, and Singular Limits -/

section SegregationPDE

/-- Elliptic operator for component `i` in the penalized long-range segregation PDE system:
`-tr(D² u_i) + ε⁻² u_i ∑_{j ≠ i} H_R(u_j) = 0`. -/
def segregationEllipticOp {n K : ℕ} (R : ℝ) (kind : NonlocalInteractionKind) (ε : ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin K) (x : EuclideanSpace ℝ (Fin n))
    (r : ℝ) (_p : EuclideanSpace ℝ (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  -Matrix.trace X +
    (ε ^ 2)⁻¹ * r * ∑ j ∈ Finset.univ.erase i, nonlocalInteraction kind R (u j) x

/-- Unapplied definitional equality for `FreeBoundary.segregationEllipticOp`. -/
theorem segregationEllipticOp_def {n K : ℕ} (R : ℝ) (kind : NonlocalInteractionKind) (ε : ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin K) :
    segregationEllipticOp R kind ε u i = fun x r _p X ↦
      -Matrix.trace X +
        (ε ^ 2)⁻¹ * r * ∑ j ∈ Finset.univ.erase i, nonlocalInteraction kind R (u j) x := by
  ext x r p X
  rw [segregationEllipticOp]

/-- Evaluation formula for `FreeBoundary.segregationEllipticOp`. -/
@[simp, grind =]
theorem segregationEllipticOp_apply {n K : ℕ} (R : ℝ) (kind : NonlocalInteractionKind) (ε : ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin K) (x : EuclideanSpace ℝ (Fin n))
    (r : ℝ) (p : EuclideanSpace ℝ (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) :
    segregationEllipticOp R kind ε u i x r p X =
      -Matrix.trace X +
        (ε ^ 2)⁻¹ * r * ∑ j ∈ Finset.univ.erase i, nonlocalInteraction kind R (u j) x := by
  rw [segregationEllipticOp_def]

/-- A viscosity solution `u = (u_0, …, u_{K-1})` of the `ε`-penalized long-range segregation
elliptic system on `Ω` with exterior boundary data `f` on `boundaryNeighborhood Ω R`. -/
def IsSegregationViscositySolution {n K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (R : ℝ)
    (kind : NonlocalInteractionKind) (ε : ℝ)
    (f u : Fin K → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  0 < ε ∧
  (∀ i, ContinuousOn (u i) (closure Ω)) ∧
  (∀ i, ∀ x ∈ Ω ∪ boundaryNeighborhood Ω R, 0 ≤ u i x) ∧
  (∀ i, Set.EqOn (u i) (f i) (boundaryNeighborhood Ω R)) ∧
  (∀ i, TauCeti.PDE.IsEllipticViscositySolutionOn Ω (segregationEllipticOp R kind ε u i) (u i))

/-- Definitional unfolding of `FreeBoundary.IsSegregationViscositySolution`. -/
theorem isSegregationViscositySolution_def {n K : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (R : ℝ) (kind : NonlocalInteractionKind) (ε : ℝ)
    (f u : Fin K → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSegregationViscositySolution Ω R kind ε f u =
      (0 < ε ∧
      (∀ i, ContinuousOn (u i) (closure Ω)) ∧
      (∀ i, ∀ x ∈ Ω ∪ boundaryNeighborhood Ω R, 0 ≤ u i x) ∧
      (∀ i, Set.EqOn (u i) (f i) (boundaryNeighborhood Ω R)) ∧
      (∀ i, TauCeti.PDE.IsEllipticViscositySolutionOn Ω
        (segregationEllipticOp R kind ε u i) (u i))) := by
  rw [IsSegregationViscositySolution]

/-- Characterization of `FreeBoundary.IsSegregationViscositySolution`. -/
@[simp, grind =]
theorem isSegregationViscositySolution_iff {n K : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ} {kind : NonlocalInteractionKind} {ε : ℝ}
    {f u : Fin K → EuclideanSpace ℝ (Fin n) → ℝ} :
    IsSegregationViscositySolution Ω R kind ε f u ↔
      0 < ε ∧
      (∀ i, ContinuousOn (u i) (closure Ω)) ∧
      (∀ i, ∀ x ∈ Ω ∪ boundaryNeighborhood Ω R, 0 ≤ u i x) ∧
      (∀ i, Set.EqOn (u i) (f i) (boundaryNeighborhood Ω R)) ∧
      (∀ i, TauCeti.PDE.IsEllipticViscositySolutionOn Ω
        (segregationEllipticOp R kind ε u i) (u i)) := by
  rw [isSegregationViscositySolution_def]

/-- A singular-limit configuration `u` obtained as a locally uniform limit on `Ω` of viscosity
solutions `u^{(k)}` for `ε_k → 0⁺` on a bounded Lipschitz domain `Ω` with admissible data `f`. -/
def IsSegregationLimitConfig {n K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (R : ℝ)
    (kind : NonlocalInteractionKind) (f u : Fin K → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MeasureTheory.IsBoundedLipschitzDomain Ω ∧
  IsAdmissibleSegregationBoundaryData Ω R f ∧
  ∃ (ε : ℕ → ℝ) (uSeq : ℕ → Fin K → EuclideanSpace ℝ (Fin n) → ℝ),
    (∀ k, 0 < ε k) ∧
    Filter.Tendsto ε Filter.atTop (nhds 0) ∧
    (∀ k, IsSegregationViscositySolution Ω R kind (ε k) f (uSeq k)) ∧
    (∀ i, TendstoLocallyUniformlyOn (fun k ↦ uSeq k i) (u i) Filter.atTop Ω)

/-- Definitional unfolding of `FreeBoundary.IsSegregationLimitConfig`. -/
theorem isSegregationLimitConfig_def {n K : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (R : ℝ) (kind : NonlocalInteractionKind)
    (f u : Fin K → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSegregationLimitConfig Ω R kind f u =
      (MeasureTheory.IsBoundedLipschitzDomain Ω ∧
      IsAdmissibleSegregationBoundaryData Ω R f ∧
      ∃ (ε : ℕ → ℝ) (uSeq : ℕ → Fin K → EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ k, 0 < ε k) ∧
        Filter.Tendsto ε Filter.atTop (nhds 0) ∧
        (∀ k, IsSegregationViscositySolution Ω R kind (ε k) f (uSeq k)) ∧
        (∀ i, TendstoLocallyUniformlyOn (fun k ↦ uSeq k i) (u i) Filter.atTop Ω)) := by
  rw [IsSegregationLimitConfig]

/-- Characterization of `FreeBoundary.IsSegregationLimitConfig`. -/
@[simp, grind =]
theorem isSegregationLimitConfig_iff {n K : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ} {kind : NonlocalInteractionKind}
    {f u : Fin K → EuclideanSpace ℝ (Fin n) → ℝ} :
    IsSegregationLimitConfig Ω R kind f u ↔
      MeasureTheory.IsBoundedLipschitzDomain Ω ∧
      IsAdmissibleSegregationBoundaryData Ω R f ∧
      ∃ (ε : ℕ → ℝ) (uSeq : ℕ → Fin K → EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ k, 0 < ε k) ∧
        Filter.Tendsto ε Filter.atTop (nhds 0) ∧
        (∀ k, IsSegregationViscositySolution Ω R kind (ε k) f (uSeq k)) ∧
        (∀ i, TendstoLocallyUniformlyOn (fun k ↦ uSeq k i) (u i) Filter.atTop Ω) := by
  rw [isSegregationLimitConfig_def]

/-- Every component of a singular-limit configuration is nonnegative on `Ω`. -/
theorem nonneg_of_isSegregationLimitConfig {n K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    {kind : NonlocalInteractionKind} {f u : Fin K → EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsSegregationLimitConfig Ω R kind f u) :
    ∀ i, ∀ x ∈ Ω, 0 ≤ u i x := by
  rcases isSegregationLimitConfig_iff.mp h with ⟨_, _, _, uSeq, _, _, hsol, htend⟩
  intro i x hx
  exact ge_of_tendsto ((htend i).tendsto_at hx)
    (Filter.Eventually.of_forall fun k ↦
      (isSegregationViscositySolution_iff.mp (hsol k)).2.2.1 i x (Or.inl hx))

/-- Every component of a singular-limit configuration is continuous on `Ω`. -/
theorem continuousOn_of_isSegregationLimitConfig {n K : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ} {kind : NonlocalInteractionKind}
    {f u : Fin K → EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsSegregationLimitConfig Ω R kind f u) :
    ∀ i, ContinuousOn (u i) Ω := by
  rcases isSegregationLimitConfig_iff.mp h with ⟨_, _, _, uSeq, _, _, hsol, htend⟩
  intro i
  exact (htend i).continuousOn
    (Filter.Eventually.of_forall fun k ↦
      ((isSegregationViscositySolution_iff.mp (hsol k)).2.1 i).mono subset_closure).frequently

end SegregationPDE

/-! ### Positive and Negative Witnesses -/

section Witnesses

private noncomputable def witnessSign (i : Fin 2) : ℝ :=
  if i = 0 then 1 else -1

private lemma witnessSign_sq (i : Fin 2) : witnessSign i ^ 2 = 1 := by
  fin_cases i <;> simp [witnessSign]

private lemma abs_witnessSign (i : Fin 2) : |witnessSign i| = 1 := by
  fin_cases i <;> simp [witnessSign]

private noncomputable def witnessCapData (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max 0 (witnessSign i * x 0 - 1)

private lemma witness_ball_frontier :
    frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 2 :=
  frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) two_ne_zero

private lemma witness_mem_bhd_of_norm {x : EuclideanSpace ℝ (Fin 2)}
    (hx_ge : 2 ≤ ‖x‖) (hx_le : ‖x‖ ≤ 3) :
    x ∈ boundaryNeighborhood (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) 1 := by
  refine mem_boundaryNeighborhood.mpr ⟨fun hx ↦ ?_, ?_⟩
  · rw [mem_ball, dist_zero_right] at hx
    linarith
  · rw [witness_ball_frontier]
    let y : EuclideanSpace ℝ (Fin 2) := (2 / ‖x‖) • x
    have hy_mem : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
      rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (by linarith)]
    have hx_ne : ‖x‖ ≠ 0 := by linarith
    have hsub : x - y = ((‖x‖ - 2) / ‖x‖) • x := by
      calc x - (2 / ‖x‖) • x = (1 : ℝ) • x - (2 / ‖x‖) • x := by rw [one_smul]
        _ = (1 - 2 / ‖x‖) • x := (sub_smul _ _ _).symm
        _ = ((‖x‖ - 2) / ‖x‖) • x := by rw [one_sub_div hx_ne]
    have hdist : dist x y ≤ 1 := by
      rw [dist_eq_norm, hsub, norm_smul,
        Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hx_ge) (by linarith)),
        div_mul_cancel₀ _ hx_ne]
      linarith
    exact (Metric.infDist_le_dist_of_mem hy_mem).trans hdist

private lemma witness_support_le_zero_of_mem {i : Fin 2} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ boundarySupport (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) 1 (witnessCapData i)) :
    1 ≤ witnessSign i * x 0 := by
  have hsub : {y ∈ boundaryNeighborhood (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) 1 |
      witnessCapData i y ≠ 0} ⊆ {y : EuclideanSpace ℝ (Fin 2) | 1 ≤ witnessSign i * y 0} := by
    intro y hy
    have hne : max 0 (witnessSign i * y 0 - 1) ≠ 0 := hy.2
    have hlt : 0 < witnessSign i * y 0 - 1 := by
      by_contra hle
      exact hne (max_eq_left (not_lt.mp hle))
    change 1 ≤ witnessSign i * y 0
    linarith
  have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin 2) | 1 ≤ witnessSign i * y 0} :=
    isClosed_le continuous_const (continuous_const.mul (EuclideanSpace.proj 0).continuous)
  exact closure_minimal hsub hclosed hx

private lemma witness_perturbed_ball_subset {i : Fin 2} {x : EuclideanSpace ℝ (Fin 2)}
    (hx_norm : ‖x‖ = 2) (hx_cap : 1 ≤ witnessSign i * x 0)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let w : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • x + witnessSign i • e0
    Metric.ball (x + (r / 4) • w) (r / 8) ⊆
      Metric.ball x r ∩
        {z ∈ boundaryNeighborhood (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) 1 |
          witnessCapData i z ≠ 0} := by
  intro e0 w z hz
  rw [mem_ball, dist_eq_norm] at hz
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hw_norm : ‖w‖ ≤ 2 := by
    calc ‖(1 / 2 : ℝ) • x + witnessSign i • e0‖
        ≤ ‖(1 / 2 : ℝ) • x‖ + ‖witnessSign i • e0‖ := norm_add_le _ _
      _ = 1 / 2 * 2 + 1 := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), hx_norm,
            norm_smul, Real.norm_eq_abs, abs_witnessSign, he0_norm, mul_one]
      _ = 2 := by norm_num
  set p : EuclideanSpace ℝ (Fin 2) := x + (r / 4) • w
  have hpx : ‖p - x‖ ≤ r / 2 := by
    rw [show p - x = (r / 4) • w by simp [p], norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith
  have hzx : dist z x < r := by
    rw [dist_eq_norm, show z - x = (z - p) + (p - x) by abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hz_le3 : ‖z‖ ≤ 3 := by
    have htri := dist_triangle z x 0
    rw [dist_zero_right, dist_zero_right, hx_norm] at htri
    linarith [htri, hzx]
  have hxw : 3 ≤ inner ℝ x w := by
    dsimp [w]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hx_norm]
    have hxe : inner ℝ x e0 = x 0 := by simp [e0, EuclideanSpace.inner_single_right]
    rw [hxe]
    linarith
  have hp_sq : (2 + r / 4) ^ 2 < ‖p‖ ^ 2 := by
    dsimp [p]
    rw [norm_add_sq_real, hx_norm, norm_smul, Real.norm_of_nonneg (by positivity),
      real_inner_smul_right]
    have hnonneg : 0 ≤ (r / 4 * ‖w‖) ^ 2 := sq_nonneg _
    nlinarith
  have hp_gt : 2 + r / 4 < ‖p‖ := by
    by_contra hle
    have : ‖p‖ ^ 2 ≤ (2 + r / 4) ^ 2 := by nlinarith [norm_nonneg p, le_of_not_gt hle]
    linarith
  have hz_ge2 : 2 ≤ ‖z‖ := by
    have htri : ‖p‖ ≤ ‖z‖ + ‖z - p‖ := by
      have h := norm_add_le z (p - z)
      rw [add_sub_cancel, norm_sub_rev] at h
      exact h
    linarith
  refine ⟨hzx, witness_mem_bhd_of_norm hz_ge2 hz_le3, ?_⟩
  have hzp0 : |witnessSign i * (z 0 - p 0)| < r / 8 := by
    rw [abs_mul, abs_witnessSign, one_mul, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (z - p) 0).trans_lt hz
  have hp0 : p 0 = x 0 + r / 4 * (1 / 2 * x 0 + witnessSign i) := by simp [p, w, e0]; ring
  have hp_prod : witnessSign i * p 0 =
      witnessSign i * x 0 + r / 8 * (witnessSign i * x 0) + r / 4 := by
    rw [hp0]
    linear_combination (r / 4) * witnessSign_sq i
  have hlt : 0 < witnessSign i * z 0 - 1 := by
    have hlow := (abs_lt.mp hzp0).1
    nlinarith
  dsimp [witnessCapData]
  exact ne_of_gt (lt_max_of_lt_right hlt)

private lemma witness_frontier_cap_eq (i : Fin 2) :
    boundarySupport (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) 1 (witnessCapData i) ∩
        frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) =
      {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ = 2 ∧ 1 ≤ witnessSign i * x 0} := by
  ext x
  constructor
  · rintro ⟨hx_sup, hx_fr⟩
    rw [witness_ball_frontier, mem_sphere, dist_zero_right] at hx_fr
    exact ⟨hx_fr, witness_support_le_zero_of_mem hx_sup⟩
  · rintro ⟨hx_norm, hx_cap⟩
    refine ⟨?_, ?_⟩
    · rw [boundarySupport_def, Metric.mem_closure_iff]
      intro ε hε
      set r := min (ε / 2) (1 / 2 : ℝ)
      have hr0 : 0 < r := lt_min (half_pos hε) (by norm_num)
      have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
      let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      let w : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • x + witnessSign i • e0
      let p : EuclideanSpace ℝ (Fin 2) := x + (r / 4) • w
      have hsub := witness_perturbed_ball_subset hx_norm hx_cap hr0 hr1
        (Metric.mem_ball_self (by positivity))
      refine ⟨p, hsub.2, ?_⟩
      rw [dist_eq_norm, show x - p = -(p - x) by abel, norm_neg]
      have hdist := hsub.1
      rw [mem_ball, dist_eq_norm] at hdist
      exact hdist.trans_le ((min_le_left _ _).trans (half_lt_self hε).le)
    · rw [witness_ball_frontier, mem_sphere, dist_zero_right]
      exact hx_norm

private lemma witness_isConnected_cap (i : Fin 2) :
    IsConnected
      {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ = 2 ∧ 1 ≤ witnessSign i * x 0} := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he00 : e0 0 = 1 := by simp [e0]
  have he01 : e0 1 = 0 := by simp [e0]
  have he10 : e1 0 = 0 := by simp [e1]
  have he11 : e1 1 = 1 := by simp [e1]
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    (witnessSign i * Real.sqrt (4 - t ^ 2)) • e0 + t • e1
  have hsq : Continuous fun t : ℝ ↦ Real.sqrt (4 - t ^ 2) :=
    (continuous_const.sub (continuous_id.pow 2)).sqrt
  have hcont : Continuous γ :=
    ((continuous_const.mul hsq).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have himg : γ '' Set.Icc (-Real.sqrt 3) (Real.sqrt 3) =
      {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ = 2 ∧ 1 ≤ witnessSign i * x 0} := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht_sq : t ^ 2 ≤ 3 := by
        have h1 : |t| ≤ Real.sqrt 3 := abs_le.mpr ht
        calc t ^ 2 = |t| ^ 2 := (sq_abs t).symm
          _ ≤ (Real.sqrt 3) ^ 2 := by nlinarith [abs_nonneg t, Real.sqrt_nonneg 3]
          _ = 3 := Real.sq_sqrt (by norm_num)
      have h4t : 0 ≤ 4 - t ^ 2 := by linarith
      have h0 : γ t 0 = witnessSign i * Real.sqrt (4 - t ^ 2) := by simp [γ, he00, he10]
      have h1 : γ t 1 = t := by simp [γ, he01, he11]
      refine ⟨?_, ?_⟩
      · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h0, h1]
        simp only [Real.norm_eq_abs, sq_abs, mul_pow, witnessSign_sq, one_mul, Real.sq_sqrt h4t]
        rw [show 4 - t ^ 2 + t ^ 2 = 2 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
      · rw [h0, ← mul_assoc, ← sq, witnessSign_sq, one_mul, ← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith)
    · rintro ⟨hx_norm, hx_cap⟩
      have hx_sq : x 0 ^ 2 + x 1 ^ 2 = 4 := by
        have h := congrArg (· ^ 2) hx_norm
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Fin.sum_univ_two] at h
        have h' : x 0 ^ 2 + x 1 ^ 2 = 2 ^ 2 := by simpa [Real.norm_eq_abs, sq_abs] using h
        linarith
      have h0_sq : 1 ≤ x 0 ^ 2 := by
        have h1 : 1 ≤ (witnessSign i * x 0) ^ 2 := by nlinarith
        rw [mul_pow, witnessSign_sq, one_mul] at h1
        exact h1
      have h1_sq : x 1 ^ 2 ≤ 3 := by linarith
      have hx1_mem : x 1 ∈ Set.Icc (-Real.sqrt 3) (Real.sqrt 3) := by
        rw [mem_Icc, ← abs_le, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt h1_sq
      refine ⟨x 1, hx1_mem, ?_⟩
      have hsqrt_eq : Real.sqrt (4 - x 1 ^ 2) = |x 0| := by
        rw [show 4 - x 1 ^ 2 = x 0 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
      ext k
      fin_cases k
      · change γ (x 1) 0 = x 0
        have h0 : γ (x 1) 0 = witnessSign i * Real.sqrt (4 - x 1 ^ 2) := by simp [γ, he00, he10]
        rw [h0, hsqrt_eq]
        obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
        · simp only [witnessSign, ↓reduceIte, one_mul] at hx_cap ⊢
          exact abs_of_nonneg (by linarith)
        · simp only [witnessSign, Fin.isValue, Fin.reduceEq, ↓reduceIte] at hx_cap ⊢
          rw [abs_of_nonpos (by linarith)]
          ring
      · change γ (x 1) 1 = x 1
        simp [γ, he01, he11]
  rw [← himg]
  exact IsConnected.image ⟨⟨0, by simp [Real.sqrt_nonneg]⟩, isPreconnected_Icc⟩ _
    hcont.continuousOn

/-- Positive witness: `IsAdmissibleSegregationBoundaryData` holds for two `1`-separated
Lipschitz caps on the outer `1`-neighborhood of `Metric.ball 0 2` in `ℝ^2`. -/
theorem exists_isAdmissibleSegregationBoundaryData_witness :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (R : ℝ)
      (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsBoundedLipschitzDomain Ω ∧ IsAdmissibleSegregationBoundaryData Ω R f := by
  refine ⟨Metric.ball 0 2, 1, witnessCapData, ?_, ?_⟩
  · exact PaperLib.Variational.Hemivariational.isBoundedLipschitzDomain_of_convex
      (by decide) (convex_ball 0 2) isOpen_ball isBounded_ball
  · rw [isAdmissibleSegregationBoundaryData_iff]
    refine ⟨⟨zero_lt_one, le_rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i x _
      exact le_max_left _ _
    · intro i
      let x : EuclideanSpace ℝ (Fin 2) := (2 * witnessSign i) • EuclideanSpace.single 0 1
      have hx_norm : ‖x‖ = 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num), abs_witnessSign,
          mul_one]
        simp
      refine ⟨x, witness_mem_bhd_of_norm hx_norm.ge (hx_norm.le.trans (by norm_num)), ?_⟩
      have hx0 : x 0 = 2 * witnessSign i := by simp [x]
      dsimp [witnessCapData]
      rw [hx0]
      have hpos : 0 < witnessSign i * (2 * witnessSign i) - 1 := by
        rw [show witnessSign i * (2 * witnessSign i) = 2 * witnessSign i ^ 2 by ring,
          witnessSign_sq]
        norm_num
      exact ne_of_gt (lt_max_of_lt_right hpos)
    · intro i
      refine ⟨1, 1, zero_lt_one, le_rfl,
        (LipschitzWith.of_dist_le_mul fun x y ↦ ?_).holderWith.holderOnWith _⟩
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      have hcoord : |x 0 - y 0| ≤ dist x y := by
        rw [← Real.norm_eq_abs, dist_eq_norm]
        exact PiLp.norm_apply_le (x - y) 0
      dsimp [witnessCapData]
      have h1 : |max 0 (witnessSign i * x 0 - 1) - max 0 (witnessSign i * y 0 - 1)| ≤
          |(witnessSign i * x 0 - 1) - (witnessSign i * y 0 - 1)| := by
        simpa only [max_comm (0 : ℝ)] using
          abs_max_sub_max_le_abs (witnessSign i * x 0 - 1) (witnessSign i * y 0 - 1) 0
      have h2 : |(witnessSign i * x 0 - 1) - (witnessSign i * y 0 - 1)| = |x 0 - y 0| := by
        rw [show (witnessSign i * x 0 - 1) - (witnessSign i * y 0 - 1) =
            witnessSign i * (x 0 - y 0) by ring, abs_mul, abs_witnessSign, one_mul]
      linarith
    · refine ⟨(1 / 64 : ℝ), 1, by norm_num, zero_lt_one, fun i x hx r hr ↦ ?_⟩
      have hx' : x ∈ boundarySupport (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) 1
          (witnessCapData i) ∩ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) :=
        ⟨hx.2, hx.1⟩
      rw [witness_frontier_cap_eq i] at hx'
      let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      let w : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • x + witnessSign i • e0
      let p : EuclideanSpace ℝ (Fin 2) := x + (r / 4) • w
      have hsub := witness_perturbed_ball_subset hx'.1 hx'.2 hr.1 hr.2
      have hsub_sup : Metric.ball p (r / 8) ⊆
          Metric.ball x r ∩
            boundarySupport (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) 1
              (witnessCapData i) := fun z hz ↦
        ⟨(hsub hz).1, subset_closure (hsub hz).2⟩
      have hvol : ENNReal.ofReal (1 / 64 : ℝ) * volume (Metric.ball x r) =
          volume (Metric.ball p (r / 8)) := by
        rw [Measure.addHaar_ball_of_pos volume x hr.1,
          Measure.addHaar_ball_of_pos volume p (by linarith [hr.1] : 0 < r / 8),
          finrank_euclideanSpace_fin, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
        congr 2
        ring
      exact hvol.symm ▸ measure_mono hsub_sup
    · intro i j hij x hx y hy
      have hx0 := witness_support_le_zero_of_mem hx
      have hy0 := witness_support_le_zero_of_mem hy
      have hcoord : |x 0 - y 0| ≤ dist x y := by
        rw [← Real.norm_eq_abs, dist_eq_norm]
        exact PiLp.norm_apply_le (x - y) 0
      have hsgn : witnessSign j = -witnessSign i := by
        fin_cases i <;> fin_cases j <;> simp_all [witnessSign]
      rw [hsgn] at hy0
      have hdiff : 2 ≤ |witnessSign i * (x 0 - y 0)| := by
        calc (2 : ℝ) ≤ witnessSign i * (x 0 - y 0) := by linarith
          _ ≤ |witnessSign i * (x 0 - y 0)| := le_abs_self _
      rw [abs_mul, abs_witnessSign, one_mul] at hdiff
      linarith
    · intro i
      have hconn : IsConnected
          (boundarySupport (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) 1 (witnessCapData i) ∩
            frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2)) := by
        rw [witness_frontier_cap_eq i]
        exact witness_isConnected_cap i
      have : PreconnectedSpace
          ↥(boundarySupport (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) 1 (witnessCapData i) ∩
            frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2)) :=
        isPreconnected_iff_preconnectedSpace.mp hconn.isPreconnected
      have hsub : (Set.range (connectedComponent :
          ↥(boundarySupport (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) 1 (witnessCapData i) ∩
            frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2)) →
          Set _)).Subsingleton := by
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
        exact (PreconnectedSpace.connectedComponent_eq_univ a).trans
          (PreconnectedSpace.connectedComponent_eq_univ b).symm
      exact hsub.finite

/-- Positive witness: `IsSegregationViscositySolution` holds on `Metric.ball 0 1` in `ℝ^2`
for a single population (`K = 1`) with constant profile `1`. -/
theorem exists_isSegregationViscositySolution_witness (kind : NonlocalInteractionKind) :
    IsSegregationViscositySolution (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 kind 1
      (fun (_ : Fin 1) _ ↦ (1 : ℝ)) (fun (_ : Fin 1) _ ↦ (1 : ℝ)) := by
  rw [isSegregationViscositySolution_iff]
  refine ⟨zero_lt_one, fun _ ↦ continuousOn_const, fun _ _ _ ↦ zero_le_one,
    fun _ _ _ ↦ rfl, fun i ↦ ?_⟩
  have herase : Finset.univ.erase i = ∅ := by
    fin_cases i
    decide
  have hF : ∀ ⦃y⦄, y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      ∀ (r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) ⦃M N : Matrix (Fin 2) (Fin 2) ℝ⦄,
        M.IsSymm → N.IsSymm → M ≤ N →
          segregationEllipticOp 1 kind 1 (fun (_ : Fin 1) _ ↦ (1 : ℝ)) i y r p N ≤
            segregationEllipticOp 1 kind 1 (fun (_ : Fin 1) _ ↦ (1 : ℝ)) i y r p M := by
    intro y _ r p M N _ _ hMN
    simp only [segregationEllipticOp_apply, herase, Finset.sum_empty, mul_zero, add_zero,
      neg_le_neg_iff]
    have hpsd : (N - M).PosSemidef := Matrix.le_iff.mp hMN
    have htr : 0 ≤ (N - M).trace := hpsd.trace_nonneg
    rw [Matrix.trace_sub] at htr
    linarith
  have hcont : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) y := fun _ _ ↦ contDiffAt_const
  rw [TauCeti.PDE.isEllipticViscositySolutionOn_iff_classical isOpen_ball hF hcont]
  intro y _
  simp only [segregationEllipticOp_apply, TauCeti.PDE.ellipticHessianMatrix_const,
    Matrix.trace_zero, neg_zero, herase, Finset.sum_empty, mul_zero, add_zero]

/-- Negative witness: the constant `-1` function fails `IsSegregationViscositySolution`. -/
theorem not_isSegregationViscositySolution_neg_const (kind : NonlocalInteractionKind) :
    ¬ IsSegregationViscositySolution (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 kind 1
      (fun (_ : Fin 1) _ ↦ (-1 : ℝ)) (fun (_ : Fin 1) _ ↦ (-1 : ℝ)) := by
  intro h
  have h0 := (isSegregationViscositySolution_iff.mp h).2.2.1 0 0
    (Or.inl (Metric.mem_ball_self zero_lt_one))
  norm_num at h0

/-- Negative witness: radius `R = 2` violates `IsAdmissibleSegregationBoundaryData`. -/
theorem not_isAdmissibleSegregationBoundaryData_radius_two
    (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) :
    ¬ IsAdmissibleSegregationBoundaryData (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) 2 f := by
  intro h
  linarith [h.radius_le_one]

end Witnesses

end FreeBoundary

