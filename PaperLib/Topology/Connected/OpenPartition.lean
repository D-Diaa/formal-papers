module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Topology.Connected.Basic

/-!
# Open Disconnection Partitions with Disjoint Closures and Finite-Measure Additivity

This module establishes topological partitions of non-preconnected open sets into nonempty disjoint
open pieces with disjoint closures and boundary inclusion, building directly on
`IsOpen.not_isPreconnected_iff` from `TauCeti.Topology.Connected.Basic`, together with real-valued
finite-measure additivity across disjoint open unions on spaces where open sets are measurable.

## Main declarations

- `TopologicalSpace.frontier_subset_frontier_of_disjoint_isOpen`: boundary inclusion
  `frontier Ω₁ ⊆ frontier (Ω₁ ∪ Ω₂)` for disjoint open sets `Ω₁, Ω₂`.
- `TopologicalSpace.exists_open_partition_disjoint_closure_of_not_isPreconnected`: decomposition of
  a non-preconnected open set `Ω` into nonempty disjoint open sets `Ω₁, Ω₂` with
  `Disjoint (closure Ω₁) Ω₂`, `Disjoint Ω₁ (closure Ω₂)`, and `frontier Ωᵢ ⊆ frontier Ω`.
- `MeasureTheory.measureReal_union_of_disjoint_isOpen`,
  `MeasureTheory.exists_open_partition_disjoint_closure_measureReal_eq_add`: real-valued
  finite-measure additivity across disjoint open unions (`μ (Ω₁ ∪ Ω₂) ≠ ⊤`) and open disconnection
  partitions (`μ Ω ≠ ⊤`).
- `MeasureTheory.exists_open_partition_disjoint_closure_Ioo_union_volume_real`: active
  `[Nontrivial ℝ]` witness on `Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioo 1 2` with `MeasureTheory.volume`.
-/

public section

namespace TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- For disjoint open sets `Ω₁` and `Ω₂`, the topological boundary of `Ω₁` is contained in the
topological boundary of `Ω₁ ∪ Ω₂`. -/
theorem frontier_subset_frontier_of_disjoint_isOpen {Ω₁ Ω₂ : Set X}
    (hopen₁ : IsOpen Ω₁) (hopen₂ : IsOpen Ω₂) (hdisj : Disjoint Ω₁ Ω₂) :
    frontier Ω₁ ⊆ frontier (Ω₁ ∪ Ω₂) := by
  intro x hx
  rw [frontier, hopen₁.interior_eq] at hx
  rw [frontier, (hopen₁.union hopen₂).interior_eq]
  refine ⟨closure_mono Set.subset_union_left hx.1, ?_⟩
  rintro (hx₁ | hx₂)
  · exact hx.2 hx₁
  · exact Set.disjoint_left.mp (hdisj.closure_left hopen₂) hx.1 hx₂

/-- Any open set `Ω` that is not preconnected can be partitioned into two disjoint nonempty open
sets `Ω₁, Ω₂` with `Ω = Ω₁ ∪ Ω₂`, `Disjoint (closure Ω₁) Ω₂`, `Disjoint Ω₁ (closure Ω₂)`,
`frontier Ω₁ ⊆ frontier Ω`, and `frontier Ω₂ ⊆ frontier Ω`. -/
theorem exists_open_partition_disjoint_closure_of_not_isPreconnected {Ω : Set X}
    (hopen : IsOpen Ω) (hnot : ¬ IsPreconnected Ω) :
    ∃ Ω₁ Ω₂ : Set X,
      IsOpen Ω₁ ∧ IsOpen Ω₂ ∧ Ω₁.Nonempty ∧ Ω₂.Nonempty ∧
        Disjoint Ω₁ Ω₂ ∧ Disjoint (closure Ω₁) Ω₂ ∧ Disjoint Ω₁ (closure Ω₂) ∧
        frontier Ω₁ ⊆ frontier Ω ∧ frontier Ω₂ ⊆ frontier Ω ∧ Ω = Ω₁ ∪ Ω₂ := by
  obtain ⟨Ω₁, Ω₂, hopen₁, hopen₂, hne₁, hne₂, hdisj, hunion⟩ :=
    hopen.not_isPreconnected_iff.mp hnot
  have hfront₁ : frontier Ω₁ ⊆ frontier Ω := by
    rw [hunion]
    exact frontier_subset_frontier_of_disjoint_isOpen hopen₁ hopen₂ hdisj
  have hfront₂ : frontier Ω₂ ⊆ frontier Ω := by
    rw [hunion, Set.union_comm]
    exact frontier_subset_frontier_of_disjoint_isOpen hopen₂ hopen₁ hdisj.symm
  exact ⟨Ω₁, Ω₂, hopen₁, hopen₂, hne₁, hne₂, hdisj, hdisj.closure_left hopen₂,
    hdisj.closure_right hopen₁, hfront₁, hfront₂, hunion⟩

end TopologicalSpace

namespace MeasureTheory

section General

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- If `Ω₁` and `Ω₂` are disjoint, `Ω₂` is open, and `μ (Ω₁ ∪ Ω₂) ≠ ⊤`, then the real-valued
measure satisfies `μ.real (Ω₁ ∪ Ω₂) = μ.real Ω₁ + μ.real Ω₂`. -/
theorem measureReal_union_of_disjoint_isOpen (μ : Measure X) {Ω₁ Ω₂ : Set X}
    (hdisj : Disjoint Ω₁ Ω₂) (hopen₂ : IsOpen Ω₂) (hfin : μ (Ω₁ ∪ Ω₂) ≠ ⊤) :
    μ.real (Ω₁ ∪ Ω₂) = μ.real Ω₁ + μ.real Ω₂ := by
  have hfin₁ : μ Ω₁ ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono Set.subset_union_left)
  have hfin₂ : μ Ω₂ ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono Set.subset_union_right)
  exact measureReal_union hdisj hopen₂.measurableSet hfin₁ hfin₂

/-- Any non-preconnected open set `Ω` of finite measure `μ Ω ≠ ⊤` decomposes into two disjoint
nonempty open sets `Ω₁, Ω₂` with disjoint closures from the opposite piece,
`frontier Ωᵢ ⊆ frontier Ω`, `Ω = Ω₁ ∪ Ω₂`, and `μ.real Ω = μ.real Ω₁ + μ.real Ω₂`. -/
theorem exists_open_partition_disjoint_closure_measureReal_eq_add (μ : Measure X) {Ω : Set X}
    (hopen : IsOpen Ω) (hnot : ¬ IsPreconnected Ω) (hfin : μ Ω ≠ ⊤) :
    ∃ Ω₁ Ω₂ : Set X,
      IsOpen Ω₁ ∧ IsOpen Ω₂ ∧ Ω₁.Nonempty ∧ Ω₂.Nonempty ∧
        Disjoint Ω₁ Ω₂ ∧ Disjoint (closure Ω₁) Ω₂ ∧ Disjoint Ω₁ (closure Ω₂) ∧
        frontier Ω₁ ⊆ frontier Ω ∧ frontier Ω₂ ⊆ frontier Ω ∧
        Ω = Ω₁ ∪ Ω₂ ∧ μ.real Ω = μ.real Ω₁ + μ.real Ω₂ := by
  obtain ⟨Ω₁, Ω₂, hopen₁, hopen₂, hne₁, hne₂, hdisj, hcl₁, hcl₂, hfr₁, hfr₂, hunion⟩ :=
    TopologicalSpace.exists_open_partition_disjoint_closure_of_not_isPreconnected hopen hnot
  have hmeas_add : μ.real Ω = μ.real Ω₁ + μ.real Ω₂ := by
    rw [hunion] at hfin ⊢
    exact measureReal_union_of_disjoint_isOpen μ hdisj hopen₂ hfin
  exact ⟨Ω₁, Ω₂, hopen₁, hopen₂, hne₁, hne₂, hdisj, hcl₁, hcl₂, hfr₁, hfr₂, hunion, hmeas_add⟩

end General

/-- Active `[Nontrivial ℝ]` witness on `Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioo 1 2` with Lebesgue
`volume`, satisfying all hypotheses and conclusions of
`MeasureTheory.exists_open_partition_disjoint_closure_measureReal_eq_add` with total real measure
`2`. -/
theorem exists_open_partition_disjoint_closure_Ioo_union_volume_real :
    IsOpen (Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioo 1 2) ∧
      ¬ IsPreconnected (Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioo 1 2) ∧
      volume (Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioo 1 2) ≠ ⊤ ∧
      ∃ Ω₁ Ω₂ : Set ℝ,
        IsOpen Ω₁ ∧ IsOpen Ω₂ ∧ Ω₁.Nonempty ∧ Ω₂.Nonempty ∧
          Disjoint Ω₁ Ω₂ ∧ Disjoint (closure Ω₁) Ω₂ ∧ Disjoint Ω₁ (closure Ω₂) ∧
          frontier Ω₁ ⊆ frontier (Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioo 1 2) ∧
          frontier Ω₂ ⊆ frontier (Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioo 1 2) ∧
          Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioo 1 2 = Ω₁ ∪ Ω₂ ∧
          volume.real (Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioo 1 2) =
            volume.real Ω₁ + volume.real Ω₂ ∧
          volume.real (Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioo 1 2) = 2 := by
  have hopen : IsOpen (Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioo 1 2) := isOpen_Ioo.union isOpen_Ioo
  have hdisj_Ioo : Disjoint (Set.Ioo (-2 : ℝ) (-1)) (Set.Ioo 1 2) :=
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by linarith [hx₁.2, hx₂.1]
  have hnot : ¬ IsPreconnected (Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioo 1 2) :=
    hopen.not_isPreconnected_iff.mpr
      ⟨Set.Ioo (-2) (-1), Set.Ioo 1 2, isOpen_Ioo, isOpen_Ioo,
        ⟨-3 / 2, by norm_num, by norm_num⟩, ⟨3 / 2, by norm_num, by norm_num⟩, hdisj_Ioo, rfl⟩
  have hlt : volume (Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioo 1 2) < ⊤ := by
    refine lt_of_le_of_lt (measure_union_le _ _) ?_
    rw [Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
  have hfin : volume (Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioo 1 2) ≠ ⊤ := hlt.ne
  have hval : volume.real (Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioo 1 2) = 2 := by
    rw [measureReal_union_of_disjoint_isOpen volume hdisj_Ioo isOpen_Ioo hfin,
      Real.volume_real_Ioo, Real.volume_real_Ioo]
    norm_num
  obtain ⟨Ω₁, Ω₂, h₁, h₂, hne₁, hne₂, hd, hcl₁, hcl₂, hfr₁, hfr₂, hun, hadd⟩ :=
    exists_open_partition_disjoint_closure_measureReal_eq_add volume hopen hnot hfin
  exact ⟨hopen, hnot, hfin, Ω₁, Ω₂, h₁, h₂, hne₁, hne₂, hd, hcl₁, hcl₂, hfr₁, hfr₂, hun, hadd,
    hval⟩

end MeasureTheory
