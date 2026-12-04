module

public import PaperLib.Topology.Sets.CantorBendixson.Rank
public import Mathlib.Topology.Metrizable.Basic

import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Cantor--Bendixson Rank of Countable Compact Spaces

Every nonempty countable compact Hausdorff subset of a second-countable topological space, and
more generally every nonempty countable compact metrizable space, has a successor ordinal
Cantor--Bendixson rank `β + 1`, proved under standard Lean axioms.

## Main results

* `PaperLib.CantorBendixson.perfectKernel_eq_empty_of_isCompact_countable`: a countable compact
  subset of a second-countable Hausdorff space has empty perfect kernel.
* `PaperLib.CantorBendixson.cbRank_exists_succ_of_isCompact_countable`: every nonempty countable
  compact subset of a second-countable Hausdorff space has Cantor--Bendixson rank `β + 1`.
* `PaperLib.CantorBendixson.cbRank_univ_exists_succ_of_countable_compact`: every nonempty countable
  compact metrizable space has ambient Cantor--Bendixson rank `β + 1`.
* `PaperLib.CantorBendixson.cbRank_univ_empty`, `PaperLib.CantorBendixson.cbRank_univ_unit`,
  `PaperLib.CantorBendixson.cbRank_univ_harmonic`: ambient Cantor--Bendixson ranks of `Empty`,
  `Unit`, and the harmonic compactum, accompanied by unnamed sharpness and positive `example`s for
  the nonemptiness and countability hypotheses.

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics, vol. 156,
  Springer-Verlag, 1995. DOI: `10.1007/978-1-4612-4190-4`.
* R. Engelking, *General Topology*, Heldermann Verlag, 1989. ISBN: `3-88538-006-4`.
* R. D. Mauldin, *The boundedness of the Cantor-Bendixson order of some analytic sets*,
  Pacific J. Math. 74 (1978), 167–177. DOI: `10.2140/pjm.1978.74.167`.
-/

public section

open Filter Set TopologicalSpace Topology
open scoped CantorBendixson Topology

universe u

namespace PaperLib.CantorBendixson

private lemma polishSpace_of_compact_t2_secondCountable (Z : Type u) [TopologicalSpace Z]
    [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z] : PolishSpace Z := by
  have : MetrizableSpace Z := metrizableSpace_of_t3_secondCountable Z
  let m : MetricSpace Z := metrizableSpaceMetric Z
  have hcomp : @CompleteSpace Z m.toUniformSpace :=
    (@completeSpace_iff_isComplete_univ Z m.toUniformSpace).mpr isCompact_univ.isComplete
  have hcm : IsCompletelyMetrizableSpace Z := ⟨⟨m, rfl, hcomp⟩⟩
  exact @PolishSpace.mk Z _ _ hcm

/-- A countable compact subset of a second-countable Hausdorff space has empty perfect kernel. -/
theorem perfectKernel_eq_empty_of_isCompact_countable {X : Type u} [TopologicalSpace X]
    [T2Space X] [SecondCountableTopology X] {s : Set X} (hcomp : IsCompact s)
    (hc : s.Countable) : _root_.perfectKernel s = ∅ := by
  have : CompactSpace s := isCompact_iff_compactSpace.mp hcomp
  have : PolishSpace s := polishSpace_of_compact_t2_secondCountable s
  have : Countable s := hc.to_subtype
  have hker : _root_.perfectKernel (Set.univ : Set s) = ∅ :=
    perfectKernel_eq_empty_of_isClosed_of_countable isClosed_univ (Set.to_countable _)
  rw [← image_val_perfectKernel_univ s, hker, Set.image_empty]

/-- Every nonempty countable compact subset of a second-countable Hausdorff space has a
successor ordinal Cantor--Bendixson rank `β + 1`. -/
theorem cbRank_exists_succ_of_isCompact_countable {X : Type u} [TopologicalSpace X]
    [T2Space X] [SecondCountableTopology X] {s : Set X} (hne : s.Nonempty)
    (hcomp : IsCompact s) (hc : s.Countable) :
    ∃ β : Ordinal.{u}, cbRank s = β + 1 := by
  have hclosed : IsClosed s := hcomp.isClosed
  have hker : _root_.perfectKernel s = ∅ :=
    perfectKernel_eq_empty_of_isCompact_countable hcomp hc
  rcases cbRank_eq_zero_or_exists_succ_of_isCompact hcomp hclosed hker with h0 | hsucc
  · exfalso
    have hperf : Perfect s := ⟨hclosed, cbRank_eq_zero_iff.mp h0⟩
    have hsub : s ⊆ ∅ := hker ▸ hperf.subset_perfectKernel Subset.rfl
    exact hne.ne_empty (Set.subset_empty_iff.mp hsub)
  · exact hsucc

/-- Every nonempty countable compact metrizable space has a successor ordinal ambient
Cantor--Bendixson rank `β + 1`. -/
theorem cbRank_univ_exists_succ_of_countable_compact {Y : Type u} [TopologicalSpace Y]
    [Nonempty Y] [CompactSpace Y] [MetrizableSpace Y] [Countable Y] :
    ∃ β : Ordinal.{u}, cbRank (Set.univ : Set Y) = β + 1 :=
  cbRank_exists_succ_of_isCompact_countable Set.univ_nonempty isCompact_univ
    (Set.to_countable _)

/-! ### Sharpness and non-trivial compact countable witnesses -/

section Witnesses

/-- The empty space has ambient Cantor--Bendixson rank `0`. -/
theorem cbRank_univ_empty : cbRank (Set.univ : Set Empty) = 0 := by
  rw [Set.univ_eq_empty_iff.mpr inferInstance, cbRank_empty]

/-- The one-point compact space `Unit` has ambient Cantor--Bendixson rank `1`. -/
theorem cbRank_univ_unit : cbRank (Set.univ : Set Unit) = 1 := by
  rw [Set.univ_unique]
  exact cbRank_singleton ()

/-- The compact harmonic sequence subspace `{0} ∪ {1 / (n + 1) | n : ℕ} ⊆ ℝ` has ambient
Cantor--Bendixson rank `2`. -/
theorem cbRank_univ_harmonic :
    cbRank (Set.univ : Set ↥({0} ∪ Set.range (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)))) = 2 := by
  rw [cbRank_subtype_univ]
  exact cbRank_harmonic_zero

/- Sharpness witness for nonemptiness: `Empty` is compact, metrizable, and countable, yet its
ambient Cantor--Bendixson rank is `0` rather than a successor ordinal. -/
example :
    IsEmpty Empty ∧ CompactSpace Empty ∧ MetrizableSpace Empty ∧ Countable Empty ∧
      cbRank (Set.univ : Set Empty) = 0 :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, cbRank_univ_empty⟩

/- Sharpness witness for countability: the Cantor space `ℕ → Bool` is nonempty, compact, and
metrizable, yet it is uncountable and has ambient Cantor--Bendixson rank `0`. -/
example :
    Nonempty (ℕ → Bool) ∧ CompactSpace (ℕ → Bool) ∧ MetrizableSpace (ℕ → Bool) ∧
      ¬ Countable (ℕ → Bool) ∧ cbRank (Set.univ : Set (ℕ → Bool)) = 0 := by
  refine ⟨inferInstance, inferInstance, inferInstance, fun hc ↦ ?_, cbRank_univ_natBool⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨k, hk⟩ := hg fun n ↦ !(g n n)
  have hkk : g k k = !(g k k) := congrFun hk k
  cases h : g k k <;> simp [h] at hkk

/- Positive infinite countable compact metrizable witness: the harmonic compactum
`{0} ∪ {1 / (n + 1) | n : ℕ}` is nonempty, compact, metrizable, and countable, with ambient
Cantor--Bendixson rank `2 = 1 + 1`. -/
example :
    let S : Set ℝ := {0} ∪ Set.range (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
    Nonempty S ∧ CompactSpace S ∧ MetrizableSpace S ∧ Countable S ∧
      cbRank (Set.univ : Set S) = 2 := by
  let S : Set ℝ := {0} ∪ Set.range (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
  have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hcomp : IsCompact S := by
    have hS : S = insert 0 (Set.range fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) := by
      ext x
      simp [S]
    rw [hS]
    exact htend.isCompact_insert_range
  have hcnt : S.Countable := (Set.countable_singleton 0).union (Set.countable_range _)
  exact ⟨⟨⟨0, Or.inl rfl⟩⟩, isCompact_iff_compactSpace.mp hcomp, inferInstance, hcnt.to_subtype,
    cbRank_univ_harmonic⟩

end Witnesses

end PaperLib.CantorBendixson
