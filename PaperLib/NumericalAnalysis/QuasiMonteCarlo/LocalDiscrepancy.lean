module

public import PaperLib.NumberTheory.BracketingCover.Discrepancy
public import PaperLib.NumberTheory.Discrepancy.MeasureDiscrepancy
public import PaperLib.Statistics.Dependence.LowerOrthant

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Signed Local Discrepancy, Projection Regularity, and Orthant Bounds

This module develops signed open and closed anchored local discrepancy functions for finite point
configurations `P : Fin n → Fin d → ℝ`, point sets with everywhere nonnegative (`NNLD`) or
everywhere nonpositive (`NPLD`) local discrepancy on `[0, 1]^d`, one-dimensional reflection
duality, empirical-measure positive lower orthant dependence (`PLOD`) and positive association
criteria for `NNLD`, structural constraints and projection regularity of `NNLD` configurations,
and closure of `NNLD` and `NPLD` under Cartesian products.

All results are proved under standard Lean axioms.

## Main declarations

* `QMC.openLocalDiscrepancy`, `QMC.closedLocalDiscrepancy`,
  `QMC.openLocalDiscrepancy_le_closedLocalDiscrepancy`,
  `QMC.starDiscrepancy_eq_sSup_abs_openLocalDiscrepancy`: signed local discrepancy on `[0, z)` and
  `[0, z]`, monotonicity, and recovery of `NumberTheory.BracketingCover.starDiscrepancy`.
* `QMC.HasNonnegLocalDiscrepancy`, `QMC.HasNonposLocalDiscrepancy`,
  `QMC.HasClosedNonnegLocalDiscrepancy`, `QMC.HasClosedNonposLocalDiscrepancy`: open and closed
  `NNLD` and `NPLD` predicates.
* `QMC.hasNonnegLocalDiscrepancy_iff_closed`,
  `QMC.hasNonposLocalDiscrepancy_iff_closed_of_mem_unitCube_or_one`,
  `QMC.hasNonposLocalDiscrepancy_finOne_iff_closed`,
  `QMC.exists_hasNonposLocalDiscrepancy_not_closed_finTwo`: exact equivalence of open and closed
  `NNLD`, domain-restricted equivalence for `NPLD`, unconditional equivalence in dimension `1`,
  and an explicit two-dimensional boundary counterexample.
* `QMC.reflectPoints`,
  `QMC.closedLocalDiscrepancy_add_openLocalDiscrepancy_reflectPoints_finOne`,
  `QMC.hasNonnegLocalDiscrepancy_reflectPoints_finOne_iff`,
  `QMC.hasNonposLocalDiscrepancy_reflectPoints_finOne_iff`: reflection `i ↦ 1 - P i` and exact
  one-dimensional duality between `NNLD` and `NPLD`.
* `QMC.hasNonnegLocalDiscrepancy_of_isPosLowerOrthantDep`,
  `QMC.hasNonnegLocalDiscrepancy_of_isAssociated`: sufficient conditions for `NNLD` via
  `NumberTheory.Discrepancy.empiricalPointMeasure` from `PLOD` or positive association under
  uniform marginal stochastic dominance, together with a sharpness witness when `0 ≤ P i` is
  omitted.
* `QMC.zero_mem_range_of_hasNonnegLocalDiscrepancy`,
  `QMC.le_one_sub_inv_of_hasNonnegLocalDiscrepancy`, `QMC.IsProjectionRegular`,
  `QMC.isProjectionRegular_iff_existsUnique`,
  `QMC.upperDiag_mem_range_of_isProjectionRegular_nnld`: origin membership, `1 - 1 / n` coordinate
  cap, projection regularity, and forced upper-diagonal point `((n - 1) / n, …, (n - 1) / n)`.
* `QMC.cartesianProductPoints`, `QMC.HasNonnegLocalDiscrepancy.cartesianProduct`,
  `QMC.HasNonposLocalDiscrepancy.cartesianProduct`, `QMC.leftGridFinOne`,
  `QMC.hasNonnegLocalDiscrepancy_leftGridFinOne`: Cartesian product preservation of `NNLD` and
  `NPLD`, and the one-dimensional left-endpoint grid.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Function MeasureTheory NumberTheory.BracketingCover NumberTheory.Discrepancy
open PaperLib.MeasureTheory
open ProbabilityTheory Set
open scoped BigOperators ENNReal MeasureTheory ProbabilityTheory Topology

namespace QMC

/-! ### 1. Signed Open and Closed Anchored Local Discrepancy -/

/-- Signed normalized local discrepancy of `P : Fin n → Fin d → ℝ` on the half-open anchored box
`[0, z)`, equal to `|P ∩ [0, z)| / n - λ([0, z))` for `n ≠ 0` (and `0` for `n = 0`). -/
def openLocalDiscrepancy {d n : ℕ} (P : Fin n → Fin d → ℝ) (z : Fin d → ℝ) : ℝ :=
  -normLocalDiscrepancy P (anchoredBox z)

/-- Definitional unfolding of `QMC.openLocalDiscrepancy`. -/
theorem openLocalDiscrepancy_def {d n : ℕ} (P : Fin n → Fin d → ℝ) (z : Fin d → ℝ) :
    openLocalDiscrepancy P z = -normLocalDiscrepancy P (anchoredBox z) := by rfl

/-- Signed normalized local discrepancy of `P : Fin n → Fin d → ℝ` on the closed anchored box
`[0, z]`, equal to `|P ∩ [0, z]| / n - λ([0, z])` for `n ≠ 0` (and `0` for `n = 0`). -/
def closedLocalDiscrepancy {d n : ℕ} (P : Fin n → Fin d → ℝ) (z : Fin d → ℝ) : ℝ :=
  -normLocalDiscrepancy P (closedBox 0 z)

/-- Definitional unfolding of `QMC.closedLocalDiscrepancy`. -/
theorem closedLocalDiscrepancy_def {d n : ℕ} (P : Fin n → Fin d → ℝ) (z : Fin d → ℝ) :
    closedLocalDiscrepancy P z = -normLocalDiscrepancy P (closedBox 0 z) := by rfl

/-- For `n = 0` points, `openLocalDiscrepancy` vanishes identically. -/
@[simp, grind =] theorem openLocalDiscrepancy_zero_points {d : ℕ} (P : Fin 0 → Fin d → ℝ)
    (z : Fin d → ℝ) : openLocalDiscrepancy P z = 0 := by
  simp [openLocalDiscrepancy_def, normLocalDiscrepancy_zero_points]

/-- For `n = 0` points, `closedLocalDiscrepancy` vanishes identically. -/
@[simp, grind =] theorem closedLocalDiscrepancy_zero_points {d : ℕ} (P : Fin 0 → Fin d → ℝ)
    (z : Fin d → ℝ) : closedLocalDiscrepancy P z = 0 := by
  simp [closedLocalDiscrepancy_def, normLocalDiscrepancy_zero_points]

/-- `openLocalDiscrepancy` is the unnormalized `localDiscrepancy` on `[0, z)` divided by `n`. -/
theorem openLocalDiscrepancy_eq_localDiscrepancy_div {d n : ℕ} (P : Fin n → Fin d → ℝ)
    (z : Fin d → ℝ) :
    openLocalDiscrepancy P z = localDiscrepancy P (anchoredBox z) / (n : ℝ) := by
  rw [openLocalDiscrepancy_def, normLocalDiscrepancy_def, neg_neg]

/-- `closedLocalDiscrepancy` is the unnormalized `localDiscrepancy` on `[0, z]` divided by `n`. -/
theorem closedLocalDiscrepancy_eq_localDiscrepancy_div {d n : ℕ} (P : Fin n → Fin d → ℝ)
    (z : Fin d → ℝ) :
    closedLocalDiscrepancy P z = localDiscrepancy P (closedBox 0 z) / (n : ℝ) := by
  rw [closedLocalDiscrepancy_def, normLocalDiscrepancy_def, neg_neg]

/-- For `n ≠ 0` and `0 ≤ z`,
`openLocalDiscrepancy P z = pointCount P (anchoredBox z) / n - ∏ j, z j`. -/
theorem openLocalDiscrepancy_eq_sub {d n : ℕ} (P : Fin n → Fin d → ℝ) {z : Fin d → ℝ}
    (hn : n ≠ 0) (hz : 0 ≤ z) :
    openLocalDiscrepancy P z = (pointCount P (anchoredBox z) : ℝ) / (n : ℝ) - ∏ j, z j := by
  rw [openLocalDiscrepancy_def, neg_normLocalDiscrepancy_eq_sub P _ hn,
    volume_real_anchoredBox hz, cornerVolume_def]

/-- For `n ≠ 0` and `0 ≤ z`,
`closedLocalDiscrepancy P z = pointCount P (closedBox 0 z) / n - ∏ j, z j`. -/
theorem closedLocalDiscrepancy_eq_sub {d n : ℕ} (P : Fin n → Fin d → ℝ) {z : Fin d → ℝ}
    (hn : n ≠ 0) (hz : 0 ≤ z) :
    closedLocalDiscrepancy P z = (pointCount P (closedBox 0 z) : ℝ) / (n : ℝ) - ∏ j, z j := by
  rw [closedLocalDiscrepancy_def, neg_normLocalDiscrepancy_eq_sub P _ hn,
    volume_real_closedBox_zero hz, cornerVolume_def]

/-- Whenever some coordinate satisfies `z j ≤ 0`, `[0, z)` is empty and `openLocalDiscrepancy`
vanishes. -/
theorem openLocalDiscrepancy_eq_zero_of_exists_nonpos {d n : ℕ} (P : Fin n → Fin d → ℝ)
    {z : Fin d → ℝ} (hz : ∃ j, z j ≤ 0) : openLocalDiscrepancy P z = 0 := by
  have hemp : anchoredBox z = ∅ := by rw [anchoredBox_def, axisBox_eq_empty_iff]; exact hz
  rw [openLocalDiscrepancy_def, hemp, normLocalDiscrepancy_empty, neg_zero]

/-- Open anchored local discrepancy never exceeds closed anchored local discrepancy. -/
theorem openLocalDiscrepancy_le_closedLocalDiscrepancy {d n : ℕ} (P : Fin n → Fin d → ℝ)
    (z : Fin d → ℝ) : openLocalDiscrepancy P z ≤ closedLocalDiscrepancy P z := by
  rw [openLocalDiscrepancy_eq_localDiscrepancy_div, closedLocalDiscrepancy_eq_localDiscrepancy_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  rw [localDiscrepancy_def, localDiscrepancy_def, anchoredBox_def,
    volume_real_axisBox_eq_boxVolume, volume_real_closedBox_eq_boxVolume]
  have hcnt : (pointCount P (axisBox 0 z) : ℝ) ≤ pointCount P (closedBox 0 z) :=
    Nat.cast_le.mpr (pointCount_mono P (axisBox_subset_closedBox 0 z))
  linarith

/-- The supremum of `|openLocalDiscrepancy P z|` over `z ∈ [0, 1]^d` equals `starDiscrepancy P`. -/
theorem starDiscrepancy_eq_sSup_abs_openLocalDiscrepancy {d n : ℕ} (P : Fin n → Fin d → ℝ) :
    starDiscrepancy P = sSup ((fun z ↦ |openLocalDiscrepancy P z|) '' closedUnitCube d) := by
  rw [starDiscrepancy_def, discrepancy_def]; congr 1; ext r
  simp only [Set.mem_image, mem_anchoredBoxes_iff, openLocalDiscrepancy_def, abs_neg]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨anchoredBox z, ⟨z, hz, rfl⟩, rfl⟩

/-! ### 2. Nonnegative and Nonpositive Local Discrepancy Predicates -/

/-- A point configuration `P` has **nonnegative local discrepancy** (`NNLD`) if
`0 ≤ openLocalDiscrepancy P z` for every `z ∈ [0, 1]^d`. -/
def HasNonnegLocalDiscrepancy {d n : ℕ} (P : Fin n → Fin d → ℝ) : Prop :=
  ∀ z ∈ closedUnitCube d, 0 ≤ openLocalDiscrepancy P z

/-- Definitional unfolding of `QMC.HasNonnegLocalDiscrepancy`. -/
theorem hasNonnegLocalDiscrepancy_def {d n : ℕ} (P : Fin n → Fin d → ℝ) :
    HasNonnegLocalDiscrepancy P = ∀ z ∈ closedUnitCube d, 0 ≤ openLocalDiscrepancy P z := by rfl

@[simp, grind =] theorem hasNonnegLocalDiscrepancy_iff {d n : ℕ} {P : Fin n → Fin d → ℝ} :
    HasNonnegLocalDiscrepancy P ↔ ∀ z ∈ closedUnitCube d, 0 ≤ openLocalDiscrepancy P z := by rfl

/-- A point configuration `P` has **nonpositive local discrepancy** (`NPLD`) if
`openLocalDiscrepancy P z ≤ 0` for every `z ∈ [0, 1]^d`. -/
def HasNonposLocalDiscrepancy {d n : ℕ} (P : Fin n → Fin d → ℝ) : Prop :=
  ∀ z ∈ closedUnitCube d, openLocalDiscrepancy P z ≤ 0

/-- Definitional unfolding of `QMC.HasNonposLocalDiscrepancy`. -/
theorem hasNonposLocalDiscrepancy_def {d n : ℕ} (P : Fin n → Fin d → ℝ) :
    HasNonposLocalDiscrepancy P = ∀ z ∈ closedUnitCube d, openLocalDiscrepancy P z ≤ 0 := by rfl

@[simp, grind =] theorem hasNonposLocalDiscrepancy_iff {d n : ℕ} {P : Fin n → Fin d → ℝ} :
    HasNonposLocalDiscrepancy P ↔ ∀ z ∈ closedUnitCube d, openLocalDiscrepancy P z ≤ 0 := by rfl

/-- Closed-box counterpart of `NNLD`: `0 ≤ closedLocalDiscrepancy P z` for all `z ∈ [0, 1]^d`. -/
def HasClosedNonnegLocalDiscrepancy {d n : ℕ} (P : Fin n → Fin d → ℝ) : Prop :=
  ∀ z ∈ closedUnitCube d, 0 ≤ closedLocalDiscrepancy P z

/-- Definitional unfolding of `QMC.HasClosedNonnegLocalDiscrepancy`. -/
theorem hasClosedNonnegLocalDiscrepancy_def {d n : ℕ} (P : Fin n → Fin d → ℝ) :
    HasClosedNonnegLocalDiscrepancy P =
      ∀ z ∈ closedUnitCube d, 0 ≤ closedLocalDiscrepancy P z := by rfl

@[simp, grind =] theorem hasClosedNonnegLocalDiscrepancy_iff {d n : ℕ} {P : Fin n → Fin d → ℝ} :
    HasClosedNonnegLocalDiscrepancy P ↔
      ∀ z ∈ closedUnitCube d, 0 ≤ closedLocalDiscrepancy P z := by rfl

/-- Closed-box counterpart of `NPLD`: `closedLocalDiscrepancy P z ≤ 0` for all `z ∈ [0, 1]^d`. -/
def HasClosedNonposLocalDiscrepancy {d n : ℕ} (P : Fin n → Fin d → ℝ) : Prop :=
  ∀ z ∈ closedUnitCube d, closedLocalDiscrepancy P z ≤ 0

/-- Definitional unfolding of `QMC.HasClosedNonposLocalDiscrepancy`. -/
theorem hasClosedNonposLocalDiscrepancy_def {d n : ℕ} (P : Fin n → Fin d → ℝ) :
    HasClosedNonposLocalDiscrepancy P =
      ∀ z ∈ closedUnitCube d, closedLocalDiscrepancy P z ≤ 0 := by rfl

@[simp, grind =] theorem hasClosedNonposLocalDiscrepancy_iff {d n : ℕ} {P : Fin n → Fin d → ℝ} :
    HasClosedNonposLocalDiscrepancy P ↔
      ∀ z ∈ closedUnitCube d, closedLocalDiscrepancy P z ≤ 0 := by rfl

/-! ### 3. Closed-Box Equivalences and Two-Dimensional Boundary Counterexample -/

private lemma tendsto_finset_prod_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : α → ι → ℝ} {g : ι → ℝ} (h : ∀ j ∈ s, Tendsto (fun k ↦ f k j) l (𝓝 (g j))) :
    Tendsto (fun k ↦ ∏ j ∈ s, f k j) l (𝓝 (∏ j ∈ s, g j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert j s hj ih =>
    simp_rw [Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Open `NNLD` immediately implies closed `NNLD`. -/
theorem HasNonnegLocalDiscrepancy.hasClosedNonnegLocalDiscrepancy {d n : ℕ}
    {P : Fin n → Fin d → ℝ} (h : HasNonnegLocalDiscrepancy P) :
    HasClosedNonnegLocalDiscrepancy P :=
  fun z hz ↦ (h z hz).trans (openLocalDiscrepancy_le_closedLocalDiscrepancy P z)

/-- Closed `NNLD` implies open `NNLD` for any point configuration `P`. -/
theorem HasClosedNonnegLocalDiscrepancy.hasNonnegLocalDiscrepancy {d n : ℕ}
    {P : Fin n → Fin d → ℝ} (h : HasClosedNonnegLocalDiscrepancy P) :
    HasNonnegLocalDiscrepancy P := by
  intro z hz
  by_cases hn : n = 0
  · subst hn; simp
  · by_cases hzero : ∃ j, z j ≤ 0
    · rw [openLocalDiscrepancy_eq_zero_of_exists_nonpos P hzero]
    · push Not at hzero
      have hz_le : 0 ≤ z ∧ z ≤ 1 := mem_closedUnitCube_iff_le.mp hz
      let w : ℕ → Fin d → ℝ := fun k j ↦ max 0 (z j - 1 / ((k : ℝ) + 1))
      have hw_mem : ∀ k, w k ∈ closedUnitCube d := fun k ↦
        mem_closedUnitCube_iff.mpr fun j ↦ by
          have hz1 : z j ≤ 1 := hz_le.2 j
          have hpos : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
          exact ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩
      have hw_sub : ∀ k, closedBox 0 (w k) ⊆ anchoredBox z := fun k x hx ↦ by
        rw [mem_anchoredBox_iff]; intro j
        have hxj := mem_closedBox_iff_forall.mp hx j
        refine ⟨hxj.1, hxj.2.trans_lt (max_lt (hzero j) ?_)⟩
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      have hbound : ∀ k, (∏ j, w k j) ≤ (pointCount P (anchoredBox z) : ℝ) / (n : ℝ) := fun k ↦ by
        have hcl := h (w k) (hw_mem k)
        rw [closedLocalDiscrepancy_eq_sub P hn (mem_closedUnitCube_iff_le.mp (hw_mem k)).1] at hcl
        have hdiv : (pointCount P (closedBox 0 (w k)) : ℝ) / (n : ℝ) ≤
            (pointCount P (anchoredBox z) : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (pointCount_mono P (hw_sub k)))
            (Nat.cast_nonneg n)
        linarith
      have hlim_coord : ∀ j, Tendsto (fun k : ℕ ↦ w k j) atTop (𝓝 (z j)) := fun j ↦ by
        have hsub : Tendsto (fun k : ℕ ↦ z j - 1 / ((k : ℝ) + 1)) atTop (𝓝 (z j - 0)) :=
          tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
        rw [sub_zero] at hsub
        have hmax := (tendsto_const_nhds (x := (0 : ℝ))).max hsub
        have hz0 : 0 ≤ z j := hz_le.1 j
        rw [max_eq_right hz0] at hmax; exact hmax
      have hprod_le : (∏ j, z j) ≤ (pointCount P (anchoredBox z) : ℝ) / (n : ℝ) :=
        le_of_tendsto' (tendsto_finset_prod_real Finset.univ fun j _ ↦ hlim_coord j) hbound
      rw [openLocalDiscrepancy_eq_sub P hn hz_le.1]; linarith

/-- Unconditional equivalence between open and closed `NNLD`. -/
theorem hasNonnegLocalDiscrepancy_iff_closed {d n : ℕ} (P : Fin n → Fin d → ℝ) :
    HasNonnegLocalDiscrepancy P ↔ HasClosedNonnegLocalDiscrepancy P :=
  ⟨HasNonnegLocalDiscrepancy.hasClosedNonnegLocalDiscrepancy,
    HasClosedNonnegLocalDiscrepancy.hasNonnegLocalDiscrepancy⟩

/-- Closed `NPLD` unconditionally implies open `NPLD`. -/
theorem HasClosedNonposLocalDiscrepancy.hasNonposLocalDiscrepancy {d n : ℕ}
    {P : Fin n → Fin d → ℝ} (h : HasClosedNonposLocalDiscrepancy P) :
    HasNonposLocalDiscrepancy P :=
  fun z hz ↦ (openLocalDiscrepancy_le_closedLocalDiscrepancy P z).trans (h z hz)

/-- For configurations supported in `[0, 1)^d ∪ {1}`, open `NPLD` is equivalent to closed `NPLD`. -/
theorem hasNonposLocalDiscrepancy_iff_closed_of_mem_unitCube_or_one {d n : ℕ}
    {P : Fin n → Fin d → ℝ} (hP : ∀ i, P i ∈ PaperLib.MeasureTheory.unitCube d ∨ P i = 1) :
    HasNonposLocalDiscrepancy P ↔ HasClosedNonposLocalDiscrepancy P := by
  refine ⟨fun h z hz ↦ ?_, HasClosedNonposLocalDiscrepancy.hasNonposLocalDiscrepancy⟩
  by_cases hn : n = 0
  · subst hn; simp
  · have hz_le : 0 ≤ z ∧ z ≤ 1 := mem_closedUnitCube_iff_le.mp hz
    by_cases hz1 : z = 1
    · subst hz1
      rw [closedLocalDiscrepancy_eq_sub P hn hz_le.1]
      have hprod : (∏ j : Fin d, (1 : Fin d → ℝ) j) = 1 := by simp
      have hcnt : (pointCount P (closedBox 0 1) : ℝ) / (n : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact Nat.cast_le.mpr (pointCount_le P _)
      linarith
    · have hex : ∃ j₀ : Fin d, z j₀ < 1 := by
        by_contra hall; push Not at hall
        exact hz1 (funext fun j ↦ le_antisymm (hz_le.2 j) (hall j))
      obtain ⟨j₀, hj₀⟩ := hex
      let w : ℕ → Fin d → ℝ := fun k j ↦ min 1 (z j + 1 / ((k : ℝ) + 1))
      have hw_mem : ∀ k, w k ∈ closedUnitCube d := fun k ↦
        mem_closedUnitCube_iff.mpr fun j ↦ by
          have hz0 : 0 ≤ z j := hz_le.1 j
          have hpos : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
          exact ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩
      have hcnt_le : ∀ k, pointCount P (closedBox 0 z) ≤ pointCount P (anchoredBox (w k)) := by
        classical
        intro k; rw [pointCount_eq_card_filter, pointCount_eq_card_filter]
        refine Finset.card_le_card fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have hi_box := mem_closedBox_iff_forall.mp hi
        have hPi_ne_one : P i ≠ 1 := fun h1 ↦ by
          have hle := (hi_box j₀).2; rw [h1, Pi.one_apply] at hle; linarith
        have hPi_uc : P i ∈ PaperLib.MeasureTheory.unitCube d := (hP i).resolve_right hPi_ne_one
        rw [mem_anchoredBox_iff]; intro j
        refine ⟨(hi_box j).1, lt_min (PaperLib.MeasureTheory.mem_unitCube.mp hPi_uc j).2 ?_⟩
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith [(hi_box j).2]
      have hbound : ∀ k, (pointCount P (closedBox 0 z) : ℝ) / (n : ℝ) ≤ ∏ j, w k j := fun k ↦ by
        have hop := h (w k) (hw_mem k)
        rw [openLocalDiscrepancy_eq_sub P hn (mem_closedUnitCube_iff_le.mp (hw_mem k)).1] at hop
        have hdiv : (pointCount P (closedBox 0 z) : ℝ) / (n : ℝ) ≤
            (pointCount P (anchoredBox (w k)) : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (hcnt_le k)) (Nat.cast_nonneg n)
        linarith
      have hlim_coord : ∀ j, Tendsto (fun k : ℕ ↦ w k j) atTop (𝓝 (z j)) := fun j ↦ by
        have hadd : Tendsto (fun k : ℕ ↦ z j + 1 / ((k : ℝ) + 1)) atTop (𝓝 (z j + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at hadd
        have hmin := (tendsto_const_nhds (x := (1 : ℝ))).min hadd
        have hz1' : z j ≤ 1 := hz_le.2 j
        rw [min_eq_right hz1'] at hmin; exact hmin
      have hle_prod : (pointCount P (closedBox 0 z) : ℝ) / (n : ℝ) ≤ ∏ j, z j :=
        ge_of_tendsto' (tendsto_finset_prod_real Finset.univ fun j _ ↦ hlim_coord j) hbound
      rw [closedLocalDiscrepancy_eq_sub P hn hz_le.1]; linarith

/-- In dimension `1`, `[0, 1]^1 = [0, 1)^1 ∪ {1}`, so open and closed `NPLD` coincide for all
configurations in `[0, 1]^1`. -/
theorem hasNonposLocalDiscrepancy_finOne_iff_closed {n : ℕ} {P : Fin n → Fin 1 → ℝ}
    (hP : ∀ i, P i ∈ closedUnitCube 1) :
    HasNonposLocalDiscrepancy P ↔ HasClosedNonposLocalDiscrepancy P := by
  refine hasNonposLocalDiscrepancy_iff_closed_of_mem_unitCube_or_one fun i ↦ ?_
  have hi := mem_closedUnitCube_iff.mp (hP i) 0
  rcases lt_or_eq_of_le hi.2 with hlt | heq
  · left; rw [mem_unitCube]; intro j; rw [Subsingleton.elim j 0]; exact ⟨hi.1, hlt⟩
  · right; ext j; rw [Subsingleton.elim j 0]; exact heq

/-- Explicit `d = 2, n = 1` witness `P 0 = (1, 1 / 2) ∈ [0, 1]^2` satisfying open `NPLD` while
violating closed `NPLD` with `closedLocalDiscrepancy P (P 0) = 1 / 2`. -/
theorem exists_hasNonposLocalDiscrepancy_not_closed_finTwo :
    ∃ P : Fin 1 → Fin 2 → ℝ,
      (∀ i, P i ∈ closedUnitCube 2) ∧ HasNonposLocalDiscrepancy P ∧
      closedLocalDiscrepancy P (P 0) = 1 / 2 ∧ ¬ HasClosedNonposLocalDiscrepancy P := by
  let P : Fin 1 → Fin 2 → ℝ := fun _ j ↦ if j = 0 then 1 else 1 / 2
  have hP_cube : ∀ i, P i ∈ closedUnitCube 2 := fun _ ↦
    mem_closedUnitCube_iff.mpr fun j ↦ by dsimp [P]; split_ifs <;> constructor <;> norm_num
  have hopen : HasNonposLocalDiscrepancy P := fun z hz ↦ by
    have hz_le := mem_closedUnitCube_iff_le.mp hz
    rw [openLocalDiscrepancy_eq_sub P one_ne_zero hz_le.1]
    have hcnt : pointCount P (anchoredBox z) = 0 := by
      classical
      rw [pointCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hi
      have h0 := (mem_anchoredBox_iff.mp hi 0).2
      have hz0 := (mem_closedUnitCube_iff.mp hz 0).2
      dsimp [P] at h0; linarith
    have hprod_nonneg : 0 ≤ ∏ j : Fin 2, z j := Finset.prod_nonneg fun j _ ↦ hz_le.1 j
    rw [hcnt]; linarith
  have hclosed_val : closedLocalDiscrepancy P (P 0) = 1 / 2 := by
    rw [closedLocalDiscrepancy_eq_sub P one_ne_zero (mem_closedUnitCube_iff_le.mp (hP_cube 0)).1]
    have hcnt : pointCount P (closedBox 0 (P 0)) = 1 := by
      classical
      rw [pointCount_eq_card_filter]
      have hfilt : (Finset.univ.filter fun i : Fin 1 ↦ P i ∈ closedBox 0 (P 0)) = Finset.univ := by
        refine Finset.eq_univ_iff_forall.mpr fun i ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Subsingleton.elim i 0, mem_closedBox_iff]
        exact ⟨(mem_closedUnitCube_iff_le.mp (hP_cube 0)).1, le_rfl⟩
      rw [hfilt, Finset.card_fin]
    rw [hcnt, Fin.prod_univ_two]; dsimp [P]; norm_num
  refine ⟨P, hP_cube, hopen, hclosed_val, fun hcl ↦ ?_⟩
  linarith [hcl (P 0) (hP_cube 0)]

/-! ### 4. One-Dimensional Reflection Duality -/

/-- Coordinatewise reflection `i ↦ 1 - P i` of a point configuration across the center of
`[0, 1]^d`. -/
def reflectPoints {d n : ℕ} (P : Fin n → Fin d → ℝ) : Fin n → Fin d → ℝ := fun i ↦ 1 - P i

/-- Definitional unfolding of `QMC.reflectPoints`. -/
theorem reflectPoints_def {d n : ℕ} (P : Fin n → Fin d → ℝ) :
    reflectPoints P = fun i ↦ 1 - P i := by rfl

@[simp, grind =] theorem reflectPoints_apply {d n : ℕ} (P : Fin n → Fin d → ℝ) (i : Fin n) :
    reflectPoints P i = 1 - P i := by rfl

/-- Double reflection restores the original point configuration. -/
@[simp, grind =] theorem reflectPoints_reflectPoints {d n : ℕ} (P : Fin n → Fin d → ℝ) :
    reflectPoints (reflectPoints P) = P := by ext i j; simp

/-- `reflectPoints` is an involution on `Fin n → Fin d → ℝ`. -/
theorem reflectPoints_involutive (d n : ℕ) :
    Function.Involutive (reflectPoints (d := d) (n := n)) :=
  reflectPoints_reflectPoints

private lemma one_sub_mem_closedUnitCube {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ closedUnitCube d) :
    1 - x ∈ closedUnitCube d :=
  mem_closedUnitCube_iff.mpr fun j ↦ by
    have hj := mem_closedUnitCube_iff.mp hx j
    simp only [Pi.sub_apply, Pi.one_apply]
    exact ⟨sub_nonneg.mpr hj.2, sub_le_self 1 hj.1⟩

/-- `reflectPoints` preserves membership in `closedUnitCube d`. -/
theorem reflectPoints_mem_closedUnitCube {d n : ℕ} {P : Fin n → Fin d → ℝ}
    (hP : ∀ i, P i ∈ closedUnitCube d) (i : Fin n) :
    reflectPoints P i ∈ closedUnitCube d := by
  rw [reflectPoints_apply]; exact one_sub_mem_closedUnitCube (hP i)

/-- **One-dimensional reflection identity**: for `P : Fin n → Fin 1 → ℝ` in `[0, 1]^1` and
`z ∈ [0, 1]^1`,
`closedLocalDiscrepancy P z + openLocalDiscrepancy (reflectPoints P) (1 - z) = 0`. -/
theorem closedLocalDiscrepancy_add_openLocalDiscrepancy_reflectPoints_finOne {n : ℕ}
    {P : Fin n → Fin 1 → ℝ} (hP : ∀ i, P i ∈ closedUnitCube 1) {z : Fin 1 → ℝ}
    (hz : z ∈ closedUnitCube 1) :
    closedLocalDiscrepancy P z + openLocalDiscrepancy (reflectPoints P) (1 - z) = 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hz_le := mem_closedUnitCube_iff_le.mp hz
    have h1z_le := mem_closedUnitCube_iff_le.mp (one_sub_mem_closedUnitCube hz)
    rw [closedLocalDiscrepancy_eq_sub P hn hz_le.1, openLocalDiscrepancy_eq_sub _ hn h1z_le.1]
    have hcnt_sum : pointCount P (closedBox 0 z) +
        pointCount (reflectPoints P) (anchoredBox (1 - z)) = n := by
      classical
      rw [pointCount_eq_card_filter, pointCount_eq_card_filter]
      have hcompl : (Finset.univ.filter fun i : Fin n ↦
          reflectPoints P i ∈ anchoredBox (1 - z)) =
          Finset.univ.filter fun i : Fin n ↦ ¬ P i ∈ closedBox 0 z := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hPi := mem_closedUnitCube_iff.mp (hP i) 0
        rw [mem_anchoredBox_iff, mem_closedBox_iff_forall]
        refine ⟨fun h hcl ↦ ?_, fun hnot j ↦ ?_⟩
        · have h0 := (h 0).2; have hcl0 := (hcl 0).2
          simp only [reflectPoints_apply, Pi.sub_apply, Pi.one_apply] at h0; linarith
        · rw [Subsingleton.elim j 0]; simp only [reflectPoints_apply, Pi.sub_apply, Pi.one_apply]
          have hgt : z 0 < P i 0 := by
            by_contra hle; push Not at hle
            exact hnot fun k ↦ Subsingleton.elim k 0 ▸ ⟨hPi.1, hle⟩
          exact ⟨sub_nonneg.mpr hPi.2, by linarith⟩
      rw [hcompl, Finset.card_filter_add_card_filter_not, Finset.card_fin]
    have hcnt_real : (pointCount P (closedBox 0 z) : ℝ) +
        (pointCount (reflectPoints P) (anchoredBox (1 - z)) : ℝ) = (n : ℝ) := by
      exact_mod_cast hcnt_sum
    rw [Fin.prod_univ_one z, Fin.prod_univ_one (1 - z)]
    have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    calc
      ((pointCount P (closedBox 0 z) : ℝ) / (n : ℝ) - z 0) +
          ((pointCount (reflectPoints P) (anchoredBox (1 - z)) : ℝ) / (n : ℝ) - (1 - z 0))
        = ((pointCount P (closedBox 0 z) : ℝ) +
            (pointCount (reflectPoints P) (anchoredBox (1 - z)) : ℝ)) / (n : ℝ) - 1 := by ring
      _ = (n : ℝ) / (n : ℝ) - 1 := by rw [hcnt_real]
      _ = 0 := by rw [div_self hn_real, sub_self]

/-- In dimension `1`, `reflectPoints P` has `NNLD` if and only if `P` has `NPLD`. -/
theorem hasNonnegLocalDiscrepancy_reflectPoints_finOne_iff {n : ℕ} {P : Fin n → Fin 1 → ℝ}
    (hP : ∀ i, P i ∈ closedUnitCube 1) :
    HasNonnegLocalDiscrepancy (reflectPoints P) ↔ HasNonposLocalDiscrepancy P := by
  rw [hasNonposLocalDiscrepancy_finOne_iff_closed hP]
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · linarith [closedLocalDiscrepancy_add_openLocalDiscrepancy_reflectPoints_finOne hP hz,
      h (1 - z) (one_sub_mem_closedUnitCube hz)]
  · have h1z : 1 - z ∈ closedUnitCube 1 := one_sub_mem_closedUnitCube hz
    have hid := closedLocalDiscrepancy_add_openLocalDiscrepancy_reflectPoints_finOne hP h1z
    have h11 : 1 - (1 - z) = z := by ext j; simp
    rw [h11] at hid; linarith [h (1 - z) h1z]

/-- In dimension `1`, `reflectPoints P` has `NPLD` if and only if `P` has `NNLD`. -/
theorem hasNonposLocalDiscrepancy_reflectPoints_finOne_iff {n : ℕ} {P : Fin n → Fin 1 → ℝ}
    (hP : ∀ i, P i ∈ closedUnitCube 1) :
    HasNonposLocalDiscrepancy (reflectPoints P) ↔ HasNonnegLocalDiscrepancy P := by
  have hrefl := hasNonnegLocalDiscrepancy_reflectPoints_finOne_iff
    (P := reflectPoints P) (reflectPoints_mem_closedUnitCube hP)
  rw [reflectPoints_reflectPoints] at hrefl; exact hrefl.symm

/-! ### 5. Empirical Measure, Orthant Dependence, and Association Bounds -/

private lemma isProbabilityMeasure_volume_restrict_Icc :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) where
  measure_univ := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]; norm_num

private lemma cdf_volume_restrict_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) t = t := by
  let hprob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_restrict_Icc
  rw [cdf_eq_real, measureReal_def, Measure.restrict_apply measurableSet_Iic]
  have hinter : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 t := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun ⟨hxt, hx0, _⟩ ↦ ⟨hx0, hxt⟩, fun ⟨hx0, hxt⟩ ↦ ⟨hxt, hx0, hxt.trans ht.2⟩⟩
  rw [hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal ht.1]

private lemma pointCount_forall_Iic_eq_closedBox {d n : ℕ} {P : Fin n → Fin d → ℝ}
    (hP : ∀ i, 0 ≤ P i) (z : Fin d → ℝ) :
    pointCount P {x | ∀ j, x j ≤ z j} = pointCount P (closedBox 0 z) := by
  classical
  rw [pointCount_eq_card_filter, pointCount_eq_card_filter]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
    mem_closedBox_iff_forall]
  exact ⟨fun h j ↦ ⟨hP i j, h j⟩, fun h j ↦ (h j).2⟩

/-- **PLOD + uniform marginal stochastic dominance implies closed NNLD**: if `1 ≤ n`, `0 ≤ P i`
for all `i`, `empiricalPointMeasure P` is `PLOD`, and each coordinate marginal is stochastically
dominated by `Unif([0, 1])`, then `P` satisfies `HasClosedNonnegLocalDiscrepancy`. -/
theorem hasClosedNonnegLocalDiscrepancy_of_isPosLowerOrthantDep {d n : ℕ} {P : Fin n → Fin d → ℝ}
    (hn : 1 ≤ n) (hP : ∀ i, 0 ≤ P i) (hplod : IsPosLowerOrthantDep (empiricalPointMeasure P))
    (hdom : ∀ j : Fin d, StochasticallyLe ((empiricalPointMeasure P).map fun x ↦ x j)
      (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    HasClosedNonnegLocalDiscrepancy P := by
  have : NeZero n := ⟨by omega⟩
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_restrict_Icc
  intro z hz
  have hprod := hplod.prod_cdf_le_of_stochasticallyLe (volume.restrict (Set.Icc (0 : ℝ) 1)) hdom z
  have hcdf_eq : (∏ j : Fin d, cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) (z j)) = ∏ j, z j :=
    Finset.prod_congr rfl fun j _ ↦ cdf_volume_restrict_Icc (mem_closedUnitCube_iff.mp hz j)
  have hmeas : MeasurableSet {x : Fin d → ℝ | ∀ j, x j ≤ z j} := by
    have hpi : {x : Fin d → ℝ | ∀ j, x j ≤ z j} = Set.univ.pi fun j ↦ Set.Iic (z j) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Iic, true_implies]
    exact hpi ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
  rw [hcdf_eq, empiricalPointMeasure_real_eq_pointCount_div P hmeas,
    pointCount_forall_Iic_eq_closedBox hP z] at hprod
  rw [closedLocalDiscrepancy_eq_sub P (by omega) (mem_closedUnitCube_iff_le.mp hz).1]; linarith

/-- **PLOD + uniform marginal stochastic dominance implies NNLD**: under the hypotheses of
`hasClosedNonnegLocalDiscrepancy_of_isPosLowerOrthantDep`, `P` satisfies
`HasNonnegLocalDiscrepancy`. -/
theorem hasNonnegLocalDiscrepancy_of_isPosLowerOrthantDep {d n : ℕ} {P : Fin n → Fin d → ℝ}
    (hn : 1 ≤ n) (hP : ∀ i, 0 ≤ P i) (hplod : IsPosLowerOrthantDep (empiricalPointMeasure P))
    (hdom : ∀ j : Fin d, StochasticallyLe ((empiricalPointMeasure P).map fun x ↦ x j)
      (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    HasNonnegLocalDiscrepancy P :=
  (hasClosedNonnegLocalDiscrepancy_of_isPosLowerOrthantDep hn hP hplod
    hdom).hasNonnegLocalDiscrepancy

/-- **Random-index association + uniform lower-tail bound implies closed NNLD**: if `1 ≤ n`,
`0 ≤ P i` for all `i`, `P` is positively associated under the uniform empirical measure on
`Fin n`, and `t ≤ (empiricalPointMeasure id).real {i | P i j ≤ t}` for all `j` and `t ∈ [0, 1]`,
then `P` satisfies `HasClosedNonnegLocalDiscrepancy`. -/
theorem hasClosedNonnegLocalDiscrepancy_of_isAssociated {d n : ℕ} {P : Fin n → Fin d → ℝ}
    (hn : 1 ≤ n) (hP : ∀ i, 0 ≤ P i)
    (hassoc : IsAssociated P (empiricalPointMeasure (id : Fin n → Fin n)))
    (hdom : ∀ (j : Fin d), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t ≤ (empiricalPointMeasure (id : Fin n → Fin n)).real {i : Fin n | P i j ≤ t}) :
    HasClosedNonnegLocalDiscrepancy P := by
  classical
  have : NeZero n := ⟨by omega⟩
  let μ : Measure (Fin n) := empiricalPointMeasure (id : Fin n → Fin n)
  have hplod_fun : IsPosLowerOrthantDepFun P μ :=
    hassoc.isPosLowerOrthantDepFun fun _ ↦ Measurable.of_discrete.aemeasurable
  intro z hz
  have hz_le := mem_closedUnitCube_iff_le.mp hz
  have hprod_le : (∏ j : Fin d, z j) ≤ μ.real {i : Fin n | ∀ j, P i j ≤ z j} :=
    (Finset.prod_le_prod₀ (fun j _ ↦ hz_le.1 j)
      (fun j _ ↦ hdom j (z j) (mem_closedUnitCube_iff.mp hz j))).trans
      (isPosLowerOrthantDepFun_iff.mp hplod_fun z)
  have hjoint_eq : μ.real {i : Fin n | ∀ j, P i j ≤ z j} =
      (pointCount P (closedBox 0 z) : ℝ) / (n : ℝ) := by
    rw [empiricalPointMeasure_real_apply (id : Fin n → Fin n) MeasurableSet.of_discrete,
      pointCount_eq_card_filter]
    congr 3; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, id_eq,
      Set.mem_ofPred_eq, mem_closedBox_iff_forall]
    exact ⟨fun h j ↦ ⟨hP i j, h j⟩, fun h j ↦ (h j).2⟩
  rw [hjoint_eq] at hprod_le
  rw [closedLocalDiscrepancy_eq_sub P (by omega) hz_le.1]; linarith

/-- **Random-index association + uniform lower-tail bound implies NNLD**. -/
theorem hasNonnegLocalDiscrepancy_of_isAssociated {d n : ℕ} {P : Fin n → Fin d → ℝ}
    (hn : 1 ≤ n) (hP : ∀ i, 0 ≤ P i)
    (hassoc : IsAssociated P (empiricalPointMeasure (id : Fin n → Fin n)))
    (hdom : ∀ (j : Fin d), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t ≤ (empiricalPointMeasure (id : Fin n → Fin n)).real {i : Fin n | P i j ≤ t}) :
    HasNonnegLocalDiscrepancy P :=
  (hasClosedNonnegLocalDiscrepancy_of_isAssociated hn hP hassoc hdom).hasNonnegLocalDiscrepancy

/-- **Sharpness of `0 ≤ P i`**: without nonnegativity of coordinates, a point configuration can
satisfy `IsPosLowerOrthantDep (empiricalPointMeasure P)` and coordinatewise stochastic dominance by
`Unif([0, 1])` while failing `HasNonnegLocalDiscrepancy`. -/
theorem exists_isPosLowerOrthantDep_stochasticallyLe_not_nnld :
    ∃ P : Fin 1 → Fin 1 → ℝ,
      IsPosLowerOrthantDep (empiricalPointMeasure P) ∧
      (∀ j : Fin 1, StochasticallyLe ((empiricalPointMeasure P).map fun x ↦ x j)
        (volume.restrict (Set.Icc (0 : ℝ) 1))) ∧
      ¬ HasNonnegLocalDiscrepancy P := by
  let P : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ -1
  have hplod : IsPosLowerOrthantDep (empiricalPointMeasure P) := by
    rw [isPosLowerOrthantDep_iff]; intro z; rw [Fin.prod_univ_one]; apply le_of_eq; congr 1
    ext x; exact ⟨fun h j ↦ Subsingleton.elim j 0 ▸ h, fun h ↦ h 0⟩
  have hdom : ∀ j : Fin 1, StochasticallyLe ((empiricalPointMeasure P).map fun x ↦ x j)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := fun j ↦ by
    rw [stochasticallyLe_iff]; intro t
    have hmap : ((empiricalPointMeasure P).map fun x : Fin 1 → ℝ ↦ x j) =
        Measure.dirac (-1 : ℝ) := by
      classical
      ext s hs
      rw [Measure.map_apply (measurable_pi_apply j) hs,
        empiricalPointMeasure_apply P ((measurable_pi_apply j) hs)]
      by_cases hs1 : (-1 : ℝ) ∈ s <;> simp [P, Measure.dirac_apply' _ hs, hs1]
    rw [hmap, Measure.dirac_apply' (-1) measurableSet_Ici]
    by_cases ht : t ≤ -1
    · have hmem : (-1 : ℝ) ∈ Set.Ici t := ht
      have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.Ici t := fun x hx ↦ ht.trans (by linarith [hx.1])
      rw [Set.indicator_of_mem hmem, Pi.one_apply, Measure.restrict_apply measurableSet_Ici,
        Set.inter_eq_right.mpr hsub, Real.volume_Icc]; norm_num
    · have hmem : (-1 : ℝ) ∉ Set.Ici t := ht
      simp [Set.indicator_of_notMem hmem]
  have hnot_nnld : ¬ HasNonnegLocalDiscrepancy P := fun hnnld ↦ by
    let z : Fin 1 → ℝ := fun _ ↦ 1 / 2
    have hz : z ∈ closedUnitCube 1 := mem_closedUnitCube_iff.mpr fun _ ↦ by dsimp [z]; norm_num
    have hval := hnnld z hz
    rw [openLocalDiscrepancy_eq_sub P one_ne_zero (mem_closedUnitCube_iff_le.mp hz).1] at hval
    have hcnt : pointCount P (anchoredBox z) = 0 := by
      classical
      rw [pointCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hi; have h0 := (mem_anchoredBox_iff.mp hi 0).1; dsimp [P] at h0; linarith
    rw [hcnt, Fin.prod_univ_one] at hval; dsimp [z] at hval; norm_num at hval
  exact ⟨P, hplod, hdom, hnot_nnld⟩

/-! ### 6. Structural Properties of NNLD, Projection Regularity, and Cartesian Products -/

/-- Every nonempty `NNLD` configuration in `[0, 1]^d` must contain the origin `0`. -/
theorem zero_mem_range_of_hasNonnegLocalDiscrepancy {d n : ℕ} {P : Fin n → Fin d → ℝ}
    (hn : 1 ≤ n) (hP : ∀ i, P i ∈ closedUnitCube d) (h : HasNonnegLocalDiscrepancy P) :
    (0 : Fin d → ℝ) ∈ Set.range P := by
  by_contra h0
  have hex_pos : ∀ i : Fin n, ∃ j : Fin d, 0 < P i j := fun i ↦ by
    by_contra hall; push Not at hall
    exact h0 ⟨i, funext fun j ↦ le_antisymm (hall j) (mem_closedUnitCube_iff.mp (hP i) j).1⟩
  choose j_of hj_of using hex_pos
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let δ : ℝ := Finset.univ.inf' hne fun i ↦ P i (j_of i)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hj_of i
  have hδ_le_one : δ ≤ 1 :=
    (Finset.inf'_le (fun i ↦ P i (j_of i)) (Finset.mem_univ ⟨0, hn⟩)).trans
      (mem_closedUnitCube_iff.mp (hP ⟨0, hn⟩) _).2
  let z : Fin d → ℝ := fun _ ↦ δ
  have hz : z ∈ closedUnitCube d := mem_closedUnitCube_iff.mpr fun _ ↦ ⟨hδ_pos.le, hδ_le_one⟩
  have hcnt : pointCount P (anchoredBox z) = 0 := by
    classical
    rw [pointCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hi
    have hlt := (mem_anchoredBox_iff.mp hi (j_of i)).2
    have hle : δ ≤ P i (j_of i) := Finset.inf'_le (fun k ↦ P k (j_of k)) (Finset.mem_univ i)
    dsimp [z] at hlt; linarith
  have hop := h z hz
  rw [openLocalDiscrepancy_eq_sub P (by omega) (mem_closedUnitCube_iff_le.mp hz).1, hcnt] at hop
  have hprod : (∏ j : Fin d, z j) = δ ^ d := by simp [z]
  have hpow_pos : 0 < δ ^ d := pow_pos hδ_pos d
  have hzero_div : ((0 : ℕ) : ℝ) / (n : ℝ) = 0 := by simp
  rw [hprod] at hop; linarith

/-- Every point of a nonempty `NNLD` configuration in `[0, 1]^d` satisfies
`P i j ≤ 1 - 1 / n` in every coordinate. -/
theorem le_one_sub_inv_of_hasNonnegLocalDiscrepancy {d n : ℕ} {P : Fin n → Fin d → ℝ}
    (hn : 1 ≤ n) (hP : ∀ i, P i ∈ closedUnitCube d) (h : HasNonnegLocalDiscrepancy P)
    (i : Fin n) (j : Fin d) :
    P i j ≤ 1 - 1 / (n : ℝ) := by
  classical
  let z : Fin d → ℝ := Function.update 1 j (P i j)
  have hz : z ∈ closedUnitCube d := mem_closedUnitCube_iff.mpr fun k ↦ by
    by_cases hk : k = j
    · subst hk; simpa [z] using mem_closedUnitCube_iff.mp (hP i) k
    · simp [z, hk]
  have hop := h z hz
  rw [openLocalDiscrepancy_eq_sub P (by omega) (mem_closedUnitCube_iff_le.mp hz).1] at hop
  have hprod : (∏ k : Fin d, z k) = P i j := by
    rw [Finset.prod_update_of_mem (Finset.mem_univ j)]; simp
  have hcnt_le : pointCount P (anchoredBox z) ≤ n - 1 := by
    rw [pointCount_eq_card_filter]
    have hsub : (Finset.univ.filter fun m : Fin n ↦ P m ∈ anchoredBox z) ⊆
        Finset.univ.erase i := fun m hm ↦ by
      rw [Finset.mem_erase]
      refine ⟨fun hmi ↦ ?_, Finset.mem_univ m⟩
      subst hmi
      have hlt := (mem_anchoredBox_iff.mp (Finset.mem_filter.mp hm).2 j).2
      simp [z] at hlt
    exact (Finset.card_le_card hsub).trans_eq
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin])
  have hcnt_real : (pointCount P (anchoredBox z) : ℝ) ≤ (n : ℝ) - 1 :=
    (Nat.cast_le.mpr hcnt_le).trans_eq (by rw [Nat.cast_sub hn, Nat.cast_one])
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hdiv_le : (pointCount P (anchoredBox z) : ℝ) / (n : ℝ) ≤ 1 - 1 / (n : ℝ) :=
    (div_le_div_of_nonneg_right hcnt_real hn_pos.le).trans_eq
      (by rw [sub_div, div_self hn_pos.ne'])
  linarith

/-- Every nonempty `NNLD` configuration in `[0, 1]^d` lies strictly inside `[0, 1)^d`. -/
theorem mem_unitCube_of_hasNonnegLocalDiscrepancy {d n : ℕ} {P : Fin n → Fin d → ℝ}
    (hn : 1 ≤ n) (hP : ∀ i, P i ∈ closedUnitCube d) (h : HasNonnegLocalDiscrepancy P)
    (i : Fin n) : P i ∈ PaperLib.MeasureTheory.unitCube d := by
  rw [PaperLib.MeasureTheory.mem_unitCube]; intro j
  have hlo := (mem_closedUnitCube_iff.mp (hP i) j).1
  have hhi := le_one_sub_inv_of_hasNonnegLocalDiscrepancy hn hP h i j
  have hinv_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  exact ⟨hlo, by linarith⟩

/-- A point configuration `P : Fin n → Fin d → ℝ` is **projection regular** if every coordinate
projection `{P i j | i : Fin n}` equals `{k / n | k ∈ {0, …, n - 1}}`. -/
def IsProjectionRegular {d n : ℕ} (P : Fin n → Fin d → ℝ) : Prop :=
  ∀ j : Fin d,
    Set.range (fun i : Fin n ↦ P i j) = Set.range (fun k : Fin n ↦ (k.val : ℝ) / (n : ℝ))

/-- Definitional unfolding of `QMC.IsProjectionRegular`. -/
theorem isProjectionRegular_def {d n : ℕ} (P : Fin n → Fin d → ℝ) :
    IsProjectionRegular P =
      ∀ j : Fin d, Set.range (fun i : Fin n ↦ P i j) =
        Set.range (fun k : Fin n ↦ (k.val : ℝ) / (n : ℝ)) := by rfl

@[simp, grind =] theorem isProjectionRegular_iff {d n : ℕ} {P : Fin n → Fin d → ℝ} :
    IsProjectionRegular P ↔
      ∀ j : Fin d, Set.range (fun i : Fin n ↦ P i j) =
        Set.range (fun k : Fin n ↦ (k.val : ℝ) / (n : ℝ)) := by rfl

/-- By finite pigeonhole, `IsProjectionRegular P` holds iff each level `k / n` (`k : Fin n`) is
attained at a unique point index `i : Fin n` in every coordinate `j : Fin d`. -/
theorem isProjectionRegular_iff_existsUnique {d n : ℕ} {P : Fin n → Fin d → ℝ} :
    IsProjectionRegular P ↔
      ∀ (j : Fin d) (k : Fin n), ∃! i : Fin n, P i j = (k.val : ℝ) / (n : ℝ) := by
  by_cases hn : n = 0
  · subst hn; simp [IsProjectionRegular]
  · have hg_inj : Function.Injective (fun k : Fin n ↦ (k.val : ℝ) / (n : ℝ)) := fun k₁ k₂ hk ↦
      Fin.ext (Nat.cast_injective ((div_left_inj₀ (Nat.cast_ne_zero.mpr hn)).mp hk))
    rw [isProjectionRegular_iff]
    refine forall_congr' fun j ↦ ⟨fun hrange k ↦ ?_, fun hex ↦ ?_⟩
    · have hsurj_onto : ∀ m : Fin n, ∃ i : Fin n, P i j = (m.val : ℝ) / (n : ℝ) := fun m ↦ by
        change (m.val : ℝ) / (n : ℝ) ∈ Set.range (fun i : Fin n ↦ P i j)
        rw [hrange]; exact ⟨m, rfl⟩
      choose ψ hψ using hsurj_onto
      have hψ_inj : Function.Injective ψ := fun m₁ m₂ hm ↦
        hg_inj (by dsimp only; rw [← hψ m₁, ← hψ m₂, hm])
      refine ⟨ψ k, hψ k, fun i hi ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Finite.surjective_of_injective hψ_inj i
      have hmk : m = k := hg_inj (by dsimp only; rw [← hψ m, hi])
      rw [hmk]
    · choose φ hφ _ using hex
      have hφ_surj : Function.Surjective φ := Finite.surjective_of_injective fun m₁ m₂ hm ↦
        hg_inj (by dsimp only; rw [← hφ m₁, ← hφ m₂, hm])
      ext r; simp only [Set.mem_range]
      refine ⟨?_, fun ⟨k, hk⟩ ↦ ⟨φ k, hk ▸ hφ k⟩⟩
      rintro ⟨i, rfl⟩; obtain ⟨k, rfl⟩ := hφ_surj i; exact ⟨k, (hφ k).symm⟩

/-- Every projection-regular point configuration lies in `PaperLib.MeasureTheory.unitCube d`. -/
theorem IsProjectionRegular.mem_unitCube {d n : ℕ} {P : Fin n → Fin d → ℝ}
    (hreg : IsProjectionRegular P) (i : Fin n) : P i ∈ PaperLib.MeasureTheory.unitCube d := by
  rw [PaperLib.MeasureTheory.mem_unitCube]; intro j
  have hmem : P i j ∈ Set.range (fun k : Fin n ↦ (k.val : ℝ) / (n : ℝ)) := by
    rw [← isProjectionRegular_iff.mp hreg j]; exact ⟨i, rfl⟩
  rcases hmem with ⟨k, hkj⟩; rw [← hkj]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_le k.val |>.trans_lt k.isLt)
  exact ⟨by positivity, (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr k.isLt)⟩

/-- **Upper-diagonal point theorem**: every nonempty projection-regular `NNLD` configuration `P`
contains the upper-diagonal point `((n - 1) / n, …, (n - 1) / n)`. -/
theorem upperDiag_mem_range_of_isProjectionRegular_nnld {d n : ℕ} {P : Fin n → Fin d → ℝ}
    (hn : 1 ≤ n) (hreg : IsProjectionRegular P) (hnnld : HasNonnegLocalDiscrepancy P) :
    (fun _ : Fin d ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ)) ∈ Set.range P := by
  classical
  by_cases hd : d = 0
  · subst hd; exact ⟨⟨0, hn⟩, Subsingleton.elim _ _⟩
  · let r : ℝ := ((n - 1 : ℕ) : ℝ) / (n : ℝ)
    let k_max : Fin n := ⟨n - 1, by omega⟩
    have hr_nonneg : 0 ≤ r := by positivity
    have hr_le_one : r ≤ 1 := by
      dsimp [r]; rw [div_le_one (by positivity)]; exact Nat.cast_le.mpr (Nat.sub_le n 1)
    let j₀ : Fin d := ⟨0, by omega⟩
    obtain ⟨i₀, hi₀, _⟩ := (isProjectionRegular_iff_existsUnique.mp hreg) j₀ k_max
    change P i₀ j₀ = r at hi₀
    by_contra hnot
    have hex_j₁ : ∃ j₁ : Fin d, P i₀ j₁ ≠ r := by
      by_contra hall; push Not at hall; exact hnot ⟨i₀, funext hall⟩
    obtain ⟨j₁, hj₁⟩ := hex_j₁
    have hj₁₀ : j₁ ≠ j₀ := fun h ↦ hj₁ (h ▸ hi₀)
    obtain ⟨i₁, hi₁, _⟩ := (isProjectionRegular_iff_existsUnique.mp hreg) j₁ k_max
    change P i₁ j₁ = r at hi₁
    have hi₁₀ : i₁ ≠ i₀ := fun h ↦ hj₁ (h ▸ hi₁)
    let z : Fin d → ℝ := Function.update (Function.update 1 j₀ r) j₁ r
    have hz : z ∈ closedUnitCube d := mem_closedUnitCube_iff.mpr fun j ↦ by
      by_cases h1 : j = j₁
      · subst h1; simp [z, hr_nonneg, hr_le_one]
      · by_cases h0 : j = j₀
        · subst h0; simp [z, h1, hr_nonneg, hr_le_one]
        · simp [z, h1, h0]
    have hz_j₀ : z j₀ = r := by simp [z, hj₁₀.symm]
    have hz_j₁ : z j₁ = r := by simp [z]
    have hprod : (∏ j : Fin d, z j) = r ^ 2 := by
      let pair_j : Finset (Fin d) := {j₀, j₁}
      have hsub : (∏ j ∈ pair_j, z j) = ∏ j : Fin d, z j :=
        Finset.prod_subset (Finset.subset_univ pair_j) fun j _ hj_not ↦ by
          have hj0 : j ≠ j₀ := fun h ↦ hj_not (by simp [pair_j, h])
          have hj1 : j ≠ j₁ := fun h ↦ hj_not (by simp [pair_j, h])
          simp [z, hj0, hj1]
      rw [← hsub, Finset.prod_pair hj₁₀.symm, hz_j₀, hz_j₁, sq]
    have hcnt_two : pointCount P (anchoredBox z) + 2 ≤ n := by
      rw [pointCount_eq_card_filter]
      let pair : Finset (Fin n) := {i₀, i₁}
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ P i ∈ anchoredBox z) pair := by
        rw [Finset.disjoint_right]; intro i hip hif
        have hbox := mem_anchoredBox_iff.mp (Finset.mem_filter.mp hif).2
        rcases Finset.mem_insert.mp hip with rfl | hi_s
        · linarith [(hbox j₀).2, hi₀, hz_j₀]
        · rw [Finset.mem_singleton] at hi_s; subst hi_s; linarith [(hbox j₁).2, hi₁, hz_j₁]
      have hunion_le : ((Finset.univ.filter fun i : Fin n ↦ P i ∈ anchoredBox z) ∪ pair).card ≤
          (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      rwa [Finset.card_union_of_disjoint hdisj, Finset.card_pair hi₁₀.symm,
        Finset.card_fin] at hunion_le
    have hop := hnnld z hz
    rw [openLocalDiscrepancy_eq_sub P (by omega) (mem_closedUnitCube_iff_le.mp hz).1, hprod] at hop
    have hcnt_real : (pointCount P (anchoredBox z) : ℝ) ≤ (n : ℝ) - 2 := by
      have hle : ((pointCount P (anchoredBox z) + 2 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hcnt_two
      push_cast at hle; linarith
    have hr_eq : r = ((n : ℝ) - 1) / (n : ℝ) := by dsimp [r]; rw [Nat.cast_sub hn, Nat.cast_one]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hdiv_le : (pointCount P (anchoredBox z) : ℝ) / (n : ℝ) ≤ ((n : ℝ) - 2) / (n : ℝ) :=
      div_le_div_of_nonneg_right hcnt_real hn_pos.le
    have hcontra : (0 : ℝ) ≤ ((n : ℝ) - 2) / (n : ℝ) - (((n : ℝ) - 1) / (n : ℝ)) ^ 2 := by
      rw [← hr_eq]; linarith
    have hneg : ((n : ℝ) - 2) / (n : ℝ) - (((n : ℝ) - 1) / (n : ℝ)) ^ 2 = -(1 / (n : ℝ) ^ 2) := by
      field_simp; ring
    have hpos_inv : (0 : ℝ) < 1 / (n : ℝ) ^ 2 := by positivity
    linarith

/-- Cartesian product of two point configurations `P₁ : Fin n₁ → Fin d₁ → ℝ` and
`P₂ : Fin n₂ → Fin d₂ → ℝ`, indexed via `finProdFinEquiv` and concatenated via `Fin.append`. -/
def cartesianProductPoints {d₁ d₂ n₁ n₂ : ℕ}
    (P₁ : Fin n₁ → Fin d₁ → ℝ) (P₂ : Fin n₂ → Fin d₂ → ℝ) :
    Fin (n₁ * n₂) → Fin (d₁ + d₂) → ℝ :=
  fun k ↦ Fin.append (P₁ (finProdFinEquiv.symm k).1) (P₂ (finProdFinEquiv.symm k).2)

/-- Definitional unfolding of `QMC.cartesianProductPoints`. -/
theorem cartesianProductPoints_def {d₁ d₂ n₁ n₂ : ℕ}
    (P₁ : Fin n₁ → Fin d₁ → ℝ) (P₂ : Fin n₂ → Fin d₂ → ℝ) :
    cartesianProductPoints P₁ P₂ =
      fun k ↦ Fin.append (P₁ (finProdFinEquiv.symm k).1) (P₂ (finProdFinEquiv.symm k).2) := by rfl

@[simp, grind =] theorem cartesianProductPoints_apply {d₁ d₂ n₁ n₂ : ℕ}
    (P₁ : Fin n₁ → Fin d₁ → ℝ) (P₂ : Fin n₂ → Fin d₂ → ℝ) (k : Fin (n₁ * n₂)) :
    cartesianProductPoints P₁ P₂ k =
      Fin.append (P₁ (finProdFinEquiv.symm k).1) (P₂ (finProdFinEquiv.symm k).2) := by rfl

/-- Evaluation of `cartesianProductPoints P₁ P₂` at `finProdFinEquiv (i₁, i₂)`. -/
theorem cartesianProductPoints_finProdFinEquiv {d₁ d₂ n₁ n₂ : ℕ}
    (P₁ : Fin n₁ → Fin d₁ → ℝ) (P₂ : Fin n₂ → Fin d₂ → ℝ) (i₁ : Fin n₁) (i₂ : Fin n₂) :
    cartesianProductPoints P₁ P₂ (finProdFinEquiv (i₁, i₂)) = Fin.append (P₁ i₁) (P₂ i₂) := by
  simp [cartesianProductPoints_apply]

/-- `cartesianProductPoints` preserves membership in `closedUnitCube`. -/
theorem cartesianProductPoints_mem_closedUnitCube {d₁ d₂ n₁ n₂ : ℕ}
    {P₁ : Fin n₁ → Fin d₁ → ℝ} {P₂ : Fin n₂ → Fin d₂ → ℝ}
    (hP₁ : ∀ i₁, P₁ i₁ ∈ closedUnitCube d₁) (hP₂ : ∀ i₂, P₂ i₂ ∈ closedUnitCube d₂)
    (k : Fin (n₁ * n₂)) : cartesianProductPoints P₁ P₂ k ∈ closedUnitCube (d₁ + d₂) := by
  rw [mem_closedUnitCube_iff, Fin.forall_fin_add]; refine ⟨fun j₁ ↦ ?_, fun j₂ ↦ ?_⟩
  · simpa [cartesianProductPoints_apply] using mem_closedUnitCube_iff.mp (hP₁ _) j₁
  · simpa [cartesianProductPoints_apply] using mem_closedUnitCube_iff.mp (hP₂ _) j₂

/-- `cartesianProductPoints` preserves membership in `PaperLib.MeasureTheory.unitCube`. -/
theorem cartesianProductPoints_mem_unitCube {d₁ d₂ n₁ n₂ : ℕ}
    {P₁ : Fin n₁ → Fin d₁ → ℝ} {P₂ : Fin n₂ → Fin d₂ → ℝ}
    (hP₁ : ∀ i₁, P₁ i₁ ∈ PaperLib.MeasureTheory.unitCube d₁)
    (hP₂ : ∀ i₂, P₂ i₂ ∈ PaperLib.MeasureTheory.unitCube d₂) (k : Fin (n₁ * n₂)) :
    cartesianProductPoints P₁ P₂ k ∈ PaperLib.MeasureTheory.unitCube (d₁ + d₂) := by
  rw [PaperLib.MeasureTheory.mem_unitCube, Fin.forall_fin_add]; refine ⟨fun j₁ ↦ ?_, fun j₂ ↦ ?_⟩
  · simpa [cartesianProductPoints_apply] using PaperLib.MeasureTheory.mem_unitCube.mp (hP₁ _) j₁
  · simpa [cartesianProductPoints_apply] using PaperLib.MeasureTheory.mem_unitCube.mp (hP₂ _) j₂

private lemma pointCount_cartesianProductPoints_box {d₁ d₂ n₁ n₂ : ℕ}
    (P₁ : Fin n₁ → Fin d₁ → ℝ) (P₂ : Fin n₂ → Fin d₂ → ℝ)
    (B₁ : Set (Fin d₁ → ℝ)) (B₂ : Set (Fin d₂ → ℝ)) (B : Set (Fin (d₁ + d₂) → ℝ))
    (hiff : ∀ i₁ i₂, Fin.append (P₁ i₁) (P₂ i₂) ∈ B ↔ P₁ i₁ ∈ B₁ ∧ P₂ i₂ ∈ B₂) :
    pointCount (cartesianProductPoints P₁ P₂) B = pointCount P₁ B₁ * pointCount P₂ B₂ := by
  apply Nat.cast_injective (R := ℝ); push_cast
  rw [cast_pointCount_eq_sum_indicator, cast_pointCount_eq_sum_indicator,
    cast_pointCount_eq_sum_indicator, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [cartesianProductPoints_finProdFinEquiv]
  by_cases h1 : P₁ i₁ ∈ B₁ <;> by_cases h2 : P₂ i₂ ∈ B₂ <;> simp [hiff i₁ i₂, h1, h2]

private lemma openLocalDiscrepancy_cartesianProductPoints_eq {d₁ d₂ n₁ n₂ : ℕ}
    (P₁ : Fin n₁ → Fin d₁ → ℝ) (P₂ : Fin n₂ → Fin d₂ → ℝ) {z : Fin (d₁ + d₂) → ℝ}
    (hn : n₁ * n₂ ≠ 0) (hz : 0 ≤ z) :
    openLocalDiscrepancy (cartesianProductPoints P₁ P₂) z =
      ((pointCount P₁ (anchoredBox fun j₁ ↦ z (Fin.castAdd d₂ j₁)) : ℝ) / (n₁ : ℝ)) *
        ((pointCount P₂ (anchoredBox fun j₂ ↦ z (Fin.natAdd d₁ j₂)) : ℝ) / (n₂ : ℝ)) -
      (∏ j₁ : Fin d₁, z (Fin.castAdd d₂ j₁)) * (∏ j₂ : Fin d₂, z (Fin.natAdd d₁ j₂)) := by
  have hcnt : pointCount (cartesianProductPoints P₁ P₂) (anchoredBox z) =
      pointCount P₁ (anchoredBox fun j₁ ↦ z (Fin.castAdd d₂ j₁)) *
        pointCount P₂ (anchoredBox fun j₂ ↦ z (Fin.natAdd d₁ j₂)) :=
    pointCount_cartesianProductPoints_box P₁ P₂ _ _ _ fun i₁ i₂ ↦ by
      rw [mem_anchoredBox_iff, Fin.forall_fin_add, mem_anchoredBox_iff, mem_anchoredBox_iff]; simp
  rw [openLocalDiscrepancy_eq_sub _ hn hz, hcnt, Fin.prod_univ_add]; push_cast
  rw [mul_div_mul_comm]

private lemma closedLocalDiscrepancy_cartesianProductPoints_eq {d₁ d₂ n₁ n₂ : ℕ}
    (P₁ : Fin n₁ → Fin d₁ → ℝ) (P₂ : Fin n₂ → Fin d₂ → ℝ) {z : Fin (d₁ + d₂) → ℝ}
    (hn : n₁ * n₂ ≠ 0) (hz : 0 ≤ z) :
    closedLocalDiscrepancy (cartesianProductPoints P₁ P₂) z =
      ((pointCount P₁ (closedBox 0 fun j₁ ↦ z (Fin.castAdd d₂ j₁)) : ℝ) / (n₁ : ℝ)) *
        ((pointCount P₂ (closedBox 0 fun j₂ ↦ z (Fin.natAdd d₁ j₂)) : ℝ) / (n₂ : ℝ)) -
      (∏ j₁ : Fin d₁, z (Fin.castAdd d₂ j₁)) * (∏ j₂ : Fin d₂, z (Fin.natAdd d₁ j₂)) := by
  have hcnt : pointCount (cartesianProductPoints P₁ P₂) (closedBox 0 z) =
      pointCount P₁ (closedBox 0 fun j₁ ↦ z (Fin.castAdd d₂ j₁)) *
        pointCount P₂ (closedBox 0 fun j₂ ↦ z (Fin.natAdd d₁ j₂)) :=
    pointCount_cartesianProductPoints_box P₁ P₂ _ _ _ fun i₁ i₂ ↦ by
      rw [mem_closedBox_iff_forall, Fin.forall_fin_add, mem_closedBox_iff_forall,
        mem_closedBox_iff_forall]; simp
  rw [closedLocalDiscrepancy_eq_sub _ hn hz, hcnt, Fin.prod_univ_add]; push_cast
  rw [mul_div_mul_comm]

private lemma castAdd_mem_closedUnitCube {d₁ d₂ : ℕ} {z : Fin (d₁ + d₂) → ℝ}
    (hz : z ∈ closedUnitCube (d₁ + d₂)) :
    (fun j₁ ↦ z (Fin.castAdd d₂ j₁)) ∈ closedUnitCube d₁ :=
  mem_closedUnitCube_iff.mpr fun j₁ ↦ mem_closedUnitCube_iff.mp hz (Fin.castAdd d₂ j₁)

private lemma natAdd_mem_closedUnitCube {d₁ d₂ : ℕ} {z : Fin (d₁ + d₂) → ℝ}
    (hz : z ∈ closedUnitCube (d₁ + d₂)) :
    (fun j₂ ↦ z (Fin.natAdd d₁ j₂)) ∈ closedUnitCube d₂ :=
  mem_closedUnitCube_iff.mpr fun j₂ ↦ mem_closedUnitCube_iff.mp hz (Fin.natAdd d₁ j₂)

/-- `HasNonnegLocalDiscrepancy` (`NNLD`) is preserved under `cartesianProductPoints`. -/
theorem HasNonnegLocalDiscrepancy.cartesianProduct {d₁ d₂ n₁ n₂ : ℕ}
    {P₁ : Fin n₁ → Fin d₁ → ℝ} {P₂ : Fin n₂ → Fin d₂ → ℝ}
    (h₁ : HasNonnegLocalDiscrepancy P₁) (h₂ : HasNonnegLocalDiscrepancy P₂) :
    HasNonnegLocalDiscrepancy (cartesianProductPoints P₁ P₂) := by
  intro z hz
  by_cases hn : n₁ * n₂ = 0
  · have hn_cast : ((n₁ * n₂ : ℕ) : ℝ) = 0 := by exact_mod_cast hn
    rw [openLocalDiscrepancy_eq_localDiscrepancy_div, hn_cast, div_zero]
  · obtain ⟨hn₁, hn₂⟩ := mul_ne_zero_iff.mp hn
    have hz₁ := castAdd_mem_closedUnitCube hz
    have hz₂ := natAdd_mem_closedUnitCube hz
    have hop₁ := h₁ _ hz₁; have hop₂ := h₂ _ hz₂
    rw [openLocalDiscrepancy_eq_sub P₁ hn₁ (mem_closedUnitCube_iff_le.mp hz₁).1] at hop₁
    rw [openLocalDiscrepancy_eq_sub P₂ hn₂ (mem_closedUnitCube_iff_le.mp hz₂).1] at hop₂
    rw [openLocalDiscrepancy_cartesianProductPoints_eq P₁ P₂ hn (mem_closedUnitCube_iff_le.mp hz).1]
    have hv₁ : 0 ≤ ∏ j₁ : Fin d₁, z (Fin.castAdd d₂ j₁) :=
      Finset.prod_nonneg fun j₁ _ ↦ (mem_closedUnitCube_iff_le.mp hz₁).1 j₁
    have hv₂ : 0 ≤ ∏ j₂ : Fin d₂, z (Fin.natAdd d₁ j₂) :=
      Finset.prod_nonneg fun j₂ _ ↦ (mem_closedUnitCube_iff_le.mp hz₂).1 j₂
    exact sub_nonneg.mpr (mul_le_mul (by linarith) (by linarith) hv₂ (by linarith))

/-- `HasClosedNonnegLocalDiscrepancy` is preserved under `cartesianProductPoints`. -/
theorem HasClosedNonnegLocalDiscrepancy.cartesianProduct {d₁ d₂ n₁ n₂ : ℕ}
    {P₁ : Fin n₁ → Fin d₁ → ℝ} {P₂ : Fin n₂ → Fin d₂ → ℝ}
    (h₁ : HasClosedNonnegLocalDiscrepancy P₁) (h₂ : HasClosedNonnegLocalDiscrepancy P₂) :
    HasClosedNonnegLocalDiscrepancy (cartesianProductPoints P₁ P₂) :=
  (h₁.hasNonnegLocalDiscrepancy.cartesianProduct
    h₂.hasNonnegLocalDiscrepancy).hasClosedNonnegLocalDiscrepancy

/-- `HasNonposLocalDiscrepancy` (`NPLD`) is preserved under `cartesianProductPoints`. -/
theorem HasNonposLocalDiscrepancy.cartesianProduct {d₁ d₂ n₁ n₂ : ℕ}
    {P₁ : Fin n₁ → Fin d₁ → ℝ} {P₂ : Fin n₂ → Fin d₂ → ℝ}
    (h₁ : HasNonposLocalDiscrepancy P₁) (h₂ : HasNonposLocalDiscrepancy P₂) :
    HasNonposLocalDiscrepancy (cartesianProductPoints P₁ P₂) := by
  intro z hz
  by_cases hn : n₁ * n₂ = 0
  · have hn_cast : ((n₁ * n₂ : ℕ) : ℝ) = 0 := by exact_mod_cast hn
    rw [openLocalDiscrepancy_eq_localDiscrepancy_div, hn_cast, div_zero]
  · obtain ⟨hn₁, hn₂⟩ := mul_ne_zero_iff.mp hn
    have hz₁ := castAdd_mem_closedUnitCube hz
    have hz₂ := natAdd_mem_closedUnitCube hz
    have hop₁ := h₁ _ hz₁; have hop₂ := h₂ _ hz₂
    rw [openLocalDiscrepancy_eq_sub P₁ hn₁ (mem_closedUnitCube_iff_le.mp hz₁).1] at hop₁
    rw [openLocalDiscrepancy_eq_sub P₂ hn₂ (mem_closedUnitCube_iff_le.mp hz₂).1] at hop₂
    rw [openLocalDiscrepancy_cartesianProductPoints_eq P₁ P₂ hn (mem_closedUnitCube_iff_le.mp hz).1]
    have ha₂ : 0 ≤ (pointCount P₂ (anchoredBox fun j₂ ↦ z (Fin.natAdd d₁ j₂)) : ℝ) / (n₂ : ℝ) :=
      by positivity
    have hv₁ : 0 ≤ ∏ j₁ : Fin d₁, z (Fin.castAdd d₂ j₁) :=
      Finset.prod_nonneg fun j₁ _ ↦ (mem_closedUnitCube_iff_le.mp hz₁).1 j₁
    exact sub_nonpos.mpr (mul_le_mul (by linarith) (by linarith) ha₂ hv₁)

/-- `HasClosedNonposLocalDiscrepancy` is preserved under `cartesianProductPoints`. -/
theorem HasClosedNonposLocalDiscrepancy.cartesianProduct {d₁ d₂ n₁ n₂ : ℕ}
    {P₁ : Fin n₁ → Fin d₁ → ℝ} {P₂ : Fin n₂ → Fin d₂ → ℝ}
    (h₁ : HasClosedNonposLocalDiscrepancy P₁) (h₂ : HasClosedNonposLocalDiscrepancy P₂) :
    HasClosedNonposLocalDiscrepancy (cartesianProductPoints P₁ P₂) := by
  intro z hz
  by_cases hn : n₁ * n₂ = 0
  · have hn_cast : ((n₁ * n₂ : ℕ) : ℝ) = 0 := by exact_mod_cast hn
    rw [closedLocalDiscrepancy_eq_localDiscrepancy_div, hn_cast, div_zero]
  · obtain ⟨hn₁, hn₂⟩ := mul_ne_zero_iff.mp hn
    have hz₁ := castAdd_mem_closedUnitCube hz
    have hz₂ := natAdd_mem_closedUnitCube hz
    have hcl₁ := h₁ _ hz₁; have hcl₂ := h₂ _ hz₂
    rw [closedLocalDiscrepancy_eq_sub P₁ hn₁ (mem_closedUnitCube_iff_le.mp hz₁).1] at hcl₁
    rw [closedLocalDiscrepancy_eq_sub P₂ hn₂ (mem_closedUnitCube_iff_le.mp hz₂).1] at hcl₂
    rw [closedLocalDiscrepancy_cartesianProductPoints_eq P₁ P₂ hn
      (mem_closedUnitCube_iff_le.mp hz).1]
    have ha₂ : 0 ≤ (pointCount P₂ (closedBox 0 fun j₂ ↦ z (Fin.natAdd d₁ j₂)) : ℝ) / (n₂ : ℝ) :=
      by positivity
    have hv₁ : 0 ≤ ∏ j₁ : Fin d₁, z (Fin.castAdd d₂ j₁) :=
      Finset.prod_nonneg fun j₁ _ ↦ (mem_closedUnitCube_iff_le.mp hz₁).1 j₁
    exact sub_nonpos.mpr (mul_le_mul (by linarith) (by linarith) ha₂ hv₁)

/-- The one-dimensional left-endpoint grid `i ↦ i / n` (`0 ≤ i < n`) in `[0, 1)^1`. -/
def leftGridFinOne (n : ℕ) : Fin n → Fin 1 → ℝ := fun i _ ↦ (i.val : ℝ) / (n : ℝ)

/-- Definitional unfolding of `QMC.leftGridFinOne`. -/
theorem leftGridFinOne_def (n : ℕ) :
    leftGridFinOne n = fun i : Fin n ↦ fun _ : Fin 1 ↦ (i.val : ℝ) / (n : ℝ) := by rfl

@[simp, grind =] theorem leftGridFinOne_apply (n : ℕ) (i : Fin n) (j : Fin 1) :
    leftGridFinOne n i j = (i.val : ℝ) / (n : ℝ) := by rfl

/-- The one-dimensional left-endpoint grid is projection regular for every `n`. -/
theorem isProjectionRegular_leftGridFinOne (n : ℕ) : IsProjectionRegular (leftGridFinOne n) := by
  intro _; rfl

/-- Every point of `leftGridFinOne n` belongs to `closedUnitCube 1`. -/
theorem leftGridFinOne_mem_closedUnitCube (n : ℕ) (i : Fin n) :
    leftGridFinOne n i ∈ closedUnitCube 1 := by
  have huc := (isProjectionRegular_leftGridFinOne n).mem_unitCube i
  exact mem_closedUnitCube_iff.mpr fun j ↦
    ⟨(mem_unitCube.mp huc j).1, (mem_unitCube.mp huc j).2.le⟩

/-- The one-dimensional left-endpoint grid `i ↦ i / n` satisfies `HasNonnegLocalDiscrepancy`. -/
theorem hasNonnegLocalDiscrepancy_leftGridFinOne (n : ℕ) :
    HasNonnegLocalDiscrepancy (leftGridFinOne n) := by
  intro z hz
  by_cases hn : n = 0
  · subst hn; simp
  · by_cases hz0 : z 0 ≤ 0
    · exact (openLocalDiscrepancy_eq_zero_of_exists_nonpos _ ⟨0, hz0⟩).ge
    · push Not at hz0
      have hz_le := mem_closedUnitCube_iff_le.mp hz
      rw [openLocalDiscrepancy_eq_sub _ hn hz_le.1, Fin.prod_univ_one]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      let m : ℕ := ⌈(n : ℝ) * z 0⌉₊
      have hm_le : m ≤ n := Nat.ceil_le.mpr (mul_le_of_le_one_right hn_pos.le (hz_le.2 0))
      have hcnt : pointCount (leftGridFinOne n) (anchoredBox z) = m := by
        classical
        rw [pointCount_eq_card_filter]
        let emb : Fin m ↪ Fin n := ⟨fun k ↦ ⟨k.val, k.isLt.trans_le hm_le⟩,
          fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩
        have hset : (Finset.univ.filter fun i : Fin n ↦ leftGridFinOne n i ∈ anchoredBox z) =
            Finset.univ.map emb := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
          have hbox_iff : leftGridFinOne n i ∈ anchoredBox z ↔ i.val < m := by
            rw [mem_anchoredBox_iff]
            refine ⟨fun h ↦ ?_, fun him j ↦ ?_⟩
            · have hlt := (h 0).2; rw [leftGridFinOne_apply, div_lt_iff₀ hn_pos] at hlt
              exact Nat.lt_ceil.mpr (by linarith)
            · rw [Subsingleton.elim j 0, leftGridFinOne_apply]
              exact ⟨by positivity, (div_lt_iff₀ hn_pos).mpr (by linarith [Nat.lt_ceil.mp him])⟩
          rw [hbox_iff]
          exact ⟨fun him ↦ ⟨⟨i.val, him⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
        rw [hset, Finset.card_map, Finset.card_fin]
      rw [hcnt]
      have hdiv : z 0 ≤ (m : ℝ) / (n : ℝ) :=
        (le_div_iff₀ hn_pos).mpr (by linarith [Nat.le_ceil ((n : ℝ) * z 0)])
      linarith

/-- The reflected one-dimensional grid `i ↦ 1 - i / n` satisfies `HasNonposLocalDiscrepancy`. -/
theorem hasNonposLocalDiscrepancy_reflectPoints_leftGridFinOne (n : ℕ) :
    HasNonposLocalDiscrepancy (reflectPoints (leftGridFinOne n)) :=
  (hasNonposLocalDiscrepancy_reflectPoints_finOne_iff (leftGridFinOne_mem_closedUnitCube n)).mpr
    (hasNonnegLocalDiscrepancy_leftGridFinOne n)

end QMC
