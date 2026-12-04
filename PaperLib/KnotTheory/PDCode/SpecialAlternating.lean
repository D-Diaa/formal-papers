/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.PDCode.Benchmarks
public import PaperLib.KnotTheory.PDCode.SeifertGraph
public import PaperLib.KnotTheory.PDCode.TaitGraph.Checkerboard

import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Positive, Negative, Uniform-Sign, and Special Alternating Planar Diagram Codes

This module develops positive, negative, uniform-sign, and special alternating oriented planar
diagram codes (`TauCeti.OrientedPDCode`). All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Positive and negative diagrams**: `PaperLib.OrientedPDCode.IsPositiveDiagram` (`∀ i,
   D.crossingSign i = 1`) and `PaperLib.OrientedPDCode.IsNegativeDiagram` (`∀ i,
   D.crossingSign i = -1`), with decidability, mirror duality, orientation-reversal, relabelling,
   crossing-rotation, and disjoint-union laws, writhe formulas (`D.writhe = n` and
   `D.writhe = -n`), and Seifert-circle / signed-Seifert-graph specializations (`seifertCircleCount
   = allALoopCount` / `allBLoopCount`).
2. **Uniform-sign and special alternating diagrams**: `PaperLib.OrientedPDCode.IsUniformSign`
   (`IsPositiveDiagram D ∨ IsNegativeDiagram D`, equivalently constant Seifert state so that
   Seifert's algorithm produces the all-`A` or all-`B` smoothing),
   `PaperLib.OrientedPDCode.IsUniformSignAlternating`
   (`IsUniformSign D ∧ D.toPDCode.IsAlternating`),
   and `PaperLib.OrientedPDCode.IsSpecialAlternating` (`D.toPDCode.IsPlanar ∧
   KnotTheory.TaitGraph.IsNonSplitDiagram D.toPDCode ∧ IsUniformSign D ∧ D.toPDCode.IsAlternating`),
   together with mirroring into a positive alternating diagram
   (`IsSpecialAlternating.isPositiveDiagram_or_mirror`). In classical knot theory (Murasugi 1958;
   Crowell 1959; Burde–Zieschang 2003), a diagram is *special* when no Seifert circle separates
   other Seifert circles; on non-split planar alternating diagrams this coincides with uniform
   crossing sign (`IsUniformSign`, constant Seifert state), while diverging on non-alternating,
   non-planar, or split diagrams.
3. **Benchmarks and sharpness counterexamples**: positive witnesses on `rightHandedTrefoilPDCode`,
   `rightHandedTrefoilPDCode.mirror`, and `hopfLinkPDCode`; figure-eight sharpness
   (`figureEightPDCode` is alternating and reduced, yet neither uniform-sign nor special
   alternating); non-planar sharpness (`toroidalGridLink` is connected and
   `IsUniformSignAlternating`, yet non-planar and not special alternating); and split sharpness
   (`hopfLinkPDCode.disjointUnion hopfLinkPDCode.mirror` is alternating, yet fails `IsUniformSign`
   and `IsSpecialAlternating`).

## Main definitions

* `PaperLib.OrientedPDCode.IsPositiveDiagram`: oriented PD-code whose crossings all have sign `+1`.
* `PaperLib.OrientedPDCode.IsNegativeDiagram`: oriented PD-code whose crossings all have sign `-1`.
* `PaperLib.OrientedPDCode.IsUniformSign`: oriented PD-code that is either positive or negative
  (equivalently, constant Seifert state).
* `PaperLib.OrientedPDCode.IsUniformSignAlternating`: uniform-sign oriented PD-code whose
  underlying unoriented PD-code is alternating.
* `PaperLib.OrientedPDCode.IsSpecialAlternating`: planar, non-split, uniform-sign, alternating
  oriented PD-code (coinciding on non-split planar alternating diagrams with classical
  Seifert-circle non-separation).

## Main results

* `PaperLib.OrientedPDCode.isPositiveDiagram_mirror_iff`,
  `PaperLib.OrientedPDCode.isNegativeDiagram_mirror_iff`,
  `PaperLib.OrientedPDCode.isUniformSign_mirror_iff`,
  `PaperLib.OrientedPDCode.isUniformSignAlternating_mirror_iff`,
  `PaperLib.OrientedPDCode.isSpecialAlternating_mirror_iff`: mirror-reflection laws.
* `PaperLib.OrientedPDCode.isPositiveDiagram_reverse_iff`,
  `PaperLib.OrientedPDCode.isPositiveDiagram_relabel_iff`,
  `PaperLib.OrientedPDCode.isPositiveDiagram_rotateCrossing_iff`,
  `PaperLib.OrientedPDCode.isPositiveDiagram_disjointUnion_iff`: orientation-reversal,
  relabelling, crossing-rotation, and disjoint-union laws (with negative, uniform-sign,
  uniform-sign alternating, and special alternating variants).
* `PaperLib.OrientedPDCode.IsPositiveDiagram.writhe_eq`,
  `PaperLib.OrientedPDCode.IsNegativeDiagram.writhe_eq`,
  `PaperLib.OrientedPDCode.not_isPositiveDiagram_and_isNegativeDiagram_of_pos`: writhe formulas and
  mutual exclusivity for `0 < n`.
* `PaperLib.OrientedPDCode.isUniformSign_iff_seifertState_const`,
  `PaperLib.OrientedPDCode.IsPositiveDiagram.seifertCircleCount_eq_allALoopCount`,
  `PaperLib.OrientedPDCode.IsNegativeDiagram.seifertCircleCount_eq_allBLoopCount`,
  `PaperLib.OrientedPDCode.IsUniformSign.seifertCircleCount_eq_allALoopCount_or_allBLoopCount`,
  `PaperLib.OrientedPDCode.IsUniformSignAlternating.isPositiveDiagram_or_mirror`,
  `PaperLib.OrientedPDCode.IsSpecialAlternating.isPositiveDiagram_or_mirror`: Seifert-state
  characterization, extremal circle counts, and positive alternating mirror normalization.
* `PaperLib.OrientedPDCode.isSpecialAlternating_rightHandedTrefoilPDCode`,
  `PaperLib.OrientedPDCode.isSpecialAlternating_mirror_rightHandedTrefoilPDCode`,
  `PaperLib.OrientedPDCode.isSpecialAlternating_hopfLinkPDCode`,
  `PaperLib.OrientedPDCode.not_isUniformSign_figureEightPDCode`,
  `PaperLib.OrientedPDCode.not_isSpecialAlternating_figureEightPDCode`,
  `PaperLib.OrientedPDCode.isUniformSignAlternating_toroidalGridLink`,
  `PaperLib.OrientedPDCode.not_isSpecialAlternating_toroidalGridLink`,
  `PaperLib.OrientedPDCode.not_isUniformSign_hopfLink_disjointUnion_mirror`,
  `PaperLib.OrientedPDCode.not_isSpecialAlternating_hopfLink_disjointUnion_mirror`: benchmarks and
  sharpness counterexamples.

## References

* G. Burde and H. Zieschang, *Knots*, 2nd ed., De Gruyter Studies in Mathematics **5**, Walter de
  Gruyter, Berlin, 2003, doi:10.1515/9783110198034.
* P. R. Cromwell, *Homogeneous links*, J. London Math. Soc. (2) **39** (1989), no. 3, 535–552,
  doi:10.1112/jlms/s2-39.3.535.
* R. Crowell, *Genus of alternating link types*, Ann. of Math. (2) **69** (1959), 258–275,
  doi:10.2307/1970181.
* W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics **175**,
  Springer-Verlag, New York, 1997, doi:10.1007/978-1-4612-0691-0.
* K. Murasugi, *On the genus of the alternating knot, I*, J. Math. Soc. Japan **10** (1958),
  94–105, doi:10.2969/jmsj/01010094.

## Tags

knot theory, planar diagram code, positive diagram, negative diagram, uniform crossing sign,
special alternating diagram, Seifert circle
-/

public section

namespace PaperLib.OrientedPDCode

open Equiv Equiv.Perm TauCeti TauCeti.PDCode TauCeti.OrientedPDCode

section Definitions

variable {n m : ℕ}

/-- An oriented PD-code is **positive** when every crossing has positive sign (`+1`). -/
@[expose] def IsPositiveDiagram (D : OrientedPDCode n) : Prop :=
  ∀ i : Fin n, D.crossingSign i = 1

/-- Definitional unfolding of `PaperLib.OrientedPDCode.IsPositiveDiagram`. -/
theorem isPositiveDiagram_def (D : OrientedPDCode n) :
    IsPositiveDiagram D = ∀ i : Fin n, D.crossingSign i = 1 := rfl

/-- Characterization of `PaperLib.OrientedPDCode.IsPositiveDiagram`. -/
@[grind =]
theorem isPositiveDiagram_iff {D : OrientedPDCode n} :
    IsPositiveDiagram D ↔ ∀ i : Fin n, D.crossingSign i = 1 := Iff.rfl

instance instDecidablePredIsPositiveDiagram : DecidablePred (IsPositiveDiagram (n := n)) :=
  fun D ↦ inferInstanceAs (Decidable (∀ i : Fin n, D.crossingSign i = 1))

/-- An oriented PD-code is **negative** when every crossing has negative sign (`-1`). -/
@[expose] def IsNegativeDiagram (D : OrientedPDCode n) : Prop :=
  ∀ i : Fin n, D.crossingSign i = -1

/-- Definitional unfolding of `PaperLib.OrientedPDCode.IsNegativeDiagram`. -/
theorem isNegativeDiagram_def (D : OrientedPDCode n) :
    IsNegativeDiagram D = ∀ i : Fin n, D.crossingSign i = -1 := rfl

/-- Characterization of `PaperLib.OrientedPDCode.IsNegativeDiagram`. -/
@[grind =]
theorem isNegativeDiagram_iff {D : OrientedPDCode n} :
    IsNegativeDiagram D ↔ ∀ i : Fin n, D.crossingSign i = -1 := Iff.rfl

instance instDecidablePredIsNegativeDiagram : DecidablePred (IsNegativeDiagram (n := n)) :=
  fun D ↦ inferInstanceAs (Decidable (∀ i : Fin n, D.crossingSign i = -1))

/-- An oriented PD-code has **uniform crossing sign** when all crossings have the same sign (all
positive or all negative), equivalently when its Seifert state is constant (`fun _ ↦ true` or
`fun _ ↦ false`). -/
@[expose] def IsUniformSign (D : OrientedPDCode n) : Prop :=
  IsPositiveDiagram D ∨ IsNegativeDiagram D

/-- Definitional unfolding of `PaperLib.OrientedPDCode.IsUniformSign`. -/
theorem isUniformSign_def (D : OrientedPDCode n) :
    IsUniformSign D = (IsPositiveDiagram D ∨ IsNegativeDiagram D) := rfl

/-- Characterization of `PaperLib.OrientedPDCode.IsUniformSign`. -/
@[grind =]
theorem isUniformSign_iff {D : OrientedPDCode n} :
    IsUniformSign D ↔ IsPositiveDiagram D ∨ IsNegativeDiagram D := Iff.rfl

instance instDecidablePredIsUniformSign : DecidablePred (IsUniformSign (n := n)) :=
  fun D ↦ inferInstanceAs (Decidable (IsPositiveDiagram D ∨ IsNegativeDiagram D))

/-- An oriented PD-code is **uniform-sign alternating** when all crossings have uniform sign and
its underlying unoriented diagram is alternating. Note that without planarity and non-splitness,
this predicate is strictly broader than classical special alternating diagrams. -/
@[expose] def IsUniformSignAlternating (D : OrientedPDCode n) : Prop :=
  IsUniformSign D ∧ D.toPDCode.IsAlternating

/-- Definitional unfolding of `PaperLib.OrientedPDCode.IsUniformSignAlternating`. -/
theorem isUniformSignAlternating_def (D : OrientedPDCode n) :
    IsUniformSignAlternating D = (IsUniformSign D ∧ D.toPDCode.IsAlternating) := rfl

/-- Characterization of `PaperLib.OrientedPDCode.IsUniformSignAlternating`. -/
@[grind =]
theorem isUniformSignAlternating_iff {D : OrientedPDCode n} :
    IsUniformSignAlternating D ↔ IsUniformSign D ∧ D.toPDCode.IsAlternating := Iff.rfl

instance instDecidablePredIsUniformSignAlternating :
    DecidablePred (IsUniformSignAlternating (n := n)) :=
  fun D ↦ inferInstanceAs (Decidable (IsUniformSign D ∧ D.toPDCode.IsAlternating))

/-- An oriented PD-code is **special alternating** when it is planar, non-split, of uniform
crossing sign, and alternating. On non-split planar alternating diagrams, uniform crossing sign
(equivalently, constant Seifert state) coincides with the classical Seifert-circle non-separation
condition (Murasugi 1958; Crowell 1959; Burde–Zieschang 2003), whereas on non-alternating,
non-planar, or split diagrams the two notions diverge. -/
@[expose] def IsSpecialAlternating (D : OrientedPDCode n) : Prop :=
  D.toPDCode.IsPlanar ∧ KnotTheory.TaitGraph.IsNonSplitDiagram D.toPDCode ∧
    IsUniformSign D ∧ D.toPDCode.IsAlternating

/-- Definitional unfolding of `PaperLib.OrientedPDCode.IsSpecialAlternating`. -/
theorem isSpecialAlternating_def (D : OrientedPDCode n) :
    IsSpecialAlternating D =
      (D.toPDCode.IsPlanar ∧ KnotTheory.TaitGraph.IsNonSplitDiagram D.toPDCode ∧
        IsUniformSign D ∧ D.toPDCode.IsAlternating) := rfl

/-- Characterization of `PaperLib.OrientedPDCode.IsSpecialAlternating`. -/
@[grind =]
theorem isSpecialAlternating_iff {D : OrientedPDCode n} :
    IsSpecialAlternating D ↔
      D.toPDCode.IsPlanar ∧ KnotTheory.TaitGraph.IsNonSplitDiagram D.toPDCode ∧
        IsUniformSign D ∧ D.toPDCode.IsAlternating := Iff.rfl

@[simp]
theorem isPositiveDiagram_of_zero (D : OrientedPDCode 0) : IsPositiveDiagram D :=
  fun i ↦ i.elim0

@[simp]
theorem isNegativeDiagram_of_zero (D : OrientedPDCode 0) : IsNegativeDiagram D :=
  fun i ↦ i.elim0

@[simp]
theorem isUniformSign_of_zero (D : OrientedPDCode 0) : IsUniformSign D :=
  .inl (isPositiveDiagram_of_zero D)

@[simp]
theorem isUniformSignAlternating_of_zero (D : OrientedPDCode 0) :
    IsUniformSignAlternating D :=
  ⟨isUniformSign_of_zero D, PDCode.isAlternating_of_zero D.toPDCode⟩

/-- Any planar, non-split crossing-free oriented PD-code is special alternating. -/
theorem isSpecialAlternating_of_zero {D : OrientedPDCode 0}
    (hP : D.toPDCode.IsPlanar)
    (hns : KnotTheory.TaitGraph.IsNonSplitDiagram D.toPDCode) :
    IsSpecialAlternating D :=
  ⟨hP, hns, isUniformSign_of_zero D, PDCode.isAlternating_of_zero D.toPDCode⟩

/-- The empty `0`-crossing oriented PD-code is special alternating. -/
theorem isSpecialAlternating_empty : IsSpecialAlternating empty := by
  refine isSpecialAlternating_of_zero (PDCode.isPlanar_of_zero _)
    (KnotTheory.TaitGraph.IsNonSplitDiagram.of_componentCount_le_one ?_)
  rw [PDCode.componentCount_eq, PDCode.crossingComponentCount_eq_zero, zero_add,
    ← OrientedPDCode.card_crossinglessComponents, OrientedPDCode.crossinglessComponents_empty]
  simp only [Multiset.card_zero, Nat.zero_le]

/-- The crossing-free oriented unknot diagram `unknot o` is special alternating. -/
theorem isSpecialAlternating_unknot (o : Bool) : IsSpecialAlternating (unknot o) := by
  refine isSpecialAlternating_of_zero (PDCode.isPlanar_of_zero _)
    (KnotTheory.TaitGraph.IsNonSplitDiagram.of_componentCount_le_one ?_)
  rw [PDCode.componentCount_eq, PDCode.crossingComponentCount_eq_zero, zero_add,
    ← OrientedPDCode.card_crossinglessComponents, OrientedPDCode.crossinglessComponents_unknot]
  simp only [Multiset.card_singleton, le_refl]

end Definitions

section SymmetriesAndProperties

variable {n m : ℕ}

/-- A positive diagram has uniform crossing sign. -/
theorem IsPositiveDiagram.isUniformSign {D : OrientedPDCode n} (h : IsPositiveDiagram D) :
    IsUniformSign D := .inl h

/-- A negative diagram has uniform crossing sign. -/
theorem IsNegativeDiagram.isUniformSign {D : OrientedPDCode n} (h : IsNegativeDiagram D) :
    IsUniformSign D := .inr h

/-- A uniform-sign alternating diagram has uniform crossing sign. -/
theorem IsUniformSignAlternating.isUniformSign {D : OrientedPDCode n}
    (h : IsUniformSignAlternating D) : IsUniformSign D := h.1

/-- A uniform-sign alternating diagram is alternating. -/
theorem IsUniformSignAlternating.isAlternating {D : OrientedPDCode n}
    (h : IsUniformSignAlternating D) : D.toPDCode.IsAlternating := h.2

/-- A special alternating diagram is planar. -/
theorem IsSpecialAlternating.isPlanar {D : OrientedPDCode n}
    (h : IsSpecialAlternating D) : D.toPDCode.IsPlanar := h.1

/-- A special alternating diagram is non-split. -/
theorem IsSpecialAlternating.isNonSplitDiagram {D : OrientedPDCode n}
    (h : IsSpecialAlternating D) : KnotTheory.TaitGraph.IsNonSplitDiagram D.toPDCode := h.2.1

/-- A special alternating diagram has uniform crossing sign. -/
theorem IsSpecialAlternating.isUniformSign {D : OrientedPDCode n}
    (h : IsSpecialAlternating D) : IsUniformSign D := h.2.2.1

/-- A special alternating diagram is alternating. -/
theorem IsSpecialAlternating.isAlternating {D : OrientedPDCode n}
    (h : IsSpecialAlternating D) : D.toPDCode.IsAlternating := h.2.2.2

/-- Every special alternating diagram is uniform-sign alternating. -/
theorem IsSpecialAlternating.isUniformSignAlternating {D : OrientedPDCode n}
    (h : IsSpecialAlternating D) : IsUniformSignAlternating D :=
  ⟨h.2.2.1, h.2.2.2⟩

/-- Mirror reflection exchanges positive and negative diagrams. -/
@[simp]
theorem isPositiveDiagram_mirror_iff (D : OrientedPDCode n) :
    IsPositiveDiagram D.mirror ↔ IsNegativeDiagram D := by
  simp only [isPositiveDiagram_iff, isNegativeDiagram_iff, crossingSign_mirror]
  exact forall_congr' fun i ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- Mirror reflection exchanges negative and positive diagrams. -/
@[simp]
theorem isNegativeDiagram_mirror_iff (D : OrientedPDCode n) :
    IsNegativeDiagram D.mirror ↔ IsPositiveDiagram D := by
  simp only [isNegativeDiagram_iff, isPositiveDiagram_iff, crossingSign_mirror]
  exact forall_congr' fun i ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- Mirror reflection preserves and reflects uniform crossing sign. -/
@[simp]
theorem isUniformSign_mirror_iff (D : OrientedPDCode n) :
    IsUniformSign D.mirror ↔ IsUniformSign D := by
  rw [isUniformSign_iff, isUniformSign_iff, isPositiveDiagram_mirror_iff,
    isNegativeDiagram_mirror_iff, or_comm]

/-- Mirror reflection preserves and reflects being uniform-sign alternating. -/
@[simp]
theorem isUniformSignAlternating_mirror_iff (D : OrientedPDCode n) :
    IsUniformSignAlternating D.mirror ↔ IsUniformSignAlternating D := by
  rw [isUniformSignAlternating_iff, isUniformSignAlternating_iff, isUniformSign_mirror_iff,
    mirror_toPDCode, PDCode.isAlternating_mirror_iff]

/-- Mirror reflection preserves and reflects being special alternating. -/
@[simp]
theorem isSpecialAlternating_mirror_iff (D : OrientedPDCode n) :
    IsSpecialAlternating D.mirror ↔ IsSpecialAlternating D := by
  rw [isSpecialAlternating_iff, isSpecialAlternating_iff, mirror_toPDCode,
    PDCode.isPlanar_mirror, KnotTheory.TaitGraph.isNonSplitDiagram_mirror_iff,
    isUniformSign_mirror_iff, PDCode.isAlternating_mirror_iff]

/-- Global orientation reversal preserves and reflects positive diagrams. -/
@[simp]
theorem isPositiveDiagram_reverse_iff (D : OrientedPDCode n) :
    IsPositiveDiagram D.reverse ↔ IsPositiveDiagram D := by
  simp only [isPositiveDiagram_iff, crossingSign_reverse]

/-- Global orientation reversal preserves and reflects negative diagrams. -/
@[simp]
theorem isNegativeDiagram_reverse_iff (D : OrientedPDCode n) :
    IsNegativeDiagram D.reverse ↔ IsNegativeDiagram D := by
  simp only [isNegativeDiagram_iff, crossingSign_reverse]

/-- Global orientation reversal preserves and reflects uniform-sign diagrams. -/
@[simp]
theorem isUniformSign_reverse_iff (D : OrientedPDCode n) :
    IsUniformSign D.reverse ↔ IsUniformSign D := by
  rw [isUniformSign_iff, isUniformSign_iff, isPositiveDiagram_reverse_iff,
    isNegativeDiagram_reverse_iff]

/-- Global orientation reversal preserves and reflects uniform-sign alternating diagrams. -/
@[simp]
theorem isUniformSignAlternating_reverse_iff (D : OrientedPDCode n) :
    IsUniformSignAlternating D.reverse ↔ IsUniformSignAlternating D := by
  rw [isUniformSignAlternating_iff, isUniformSignAlternating_iff,
    isUniformSign_reverse_iff, reverse_toPDCode]

/-- Global orientation reversal preserves and reflects special alternating diagrams. -/
@[simp]
theorem isSpecialAlternating_reverse_iff (D : OrientedPDCode n) :
    IsSpecialAlternating D.reverse ↔ IsSpecialAlternating D := by
  rw [isSpecialAlternating_iff, isSpecialAlternating_iff, reverse_toPDCode,
    isUniformSign_reverse_iff]

/-- Relabelling half-edges and crossings preserves and reflects positive diagrams. -/
@[simp]
theorem isPositiveDiagram_relabel_iff (D : OrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    IsPositiveDiagram (D.relabel half cross) ↔ IsPositiveDiagram D := by
  simp only [isPositiveDiagram_iff, crossingSign_relabel]
  exact ⟨fun h i ↦ by simpa only [Equiv.symm_apply_apply] using h (cross i),
    fun h j ↦ h (cross.symm j)⟩

/-- Relabelling half-edges and crossings preserves and reflects negative diagrams. -/
@[simp]
theorem isNegativeDiagram_relabel_iff (D : OrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    IsNegativeDiagram (D.relabel half cross) ↔ IsNegativeDiagram D := by
  simp only [isNegativeDiagram_iff, crossingSign_relabel]
  exact ⟨fun h i ↦ by simpa only [Equiv.symm_apply_apply] using h (cross i),
    fun h j ↦ h (cross.symm j)⟩

/-- Relabelling preserves and reflects uniform-sign diagrams. -/
@[simp]
theorem isUniformSign_relabel_iff (D : OrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    IsUniformSign (D.relabel half cross) ↔ IsUniformSign D := by
  rw [isUniformSign_iff, isUniformSign_iff, isPositiveDiagram_relabel_iff,
    isNegativeDiagram_relabel_iff]

/-- Relabelling preserves and reflects uniform-sign alternating diagrams. -/
@[simp]
theorem isUniformSignAlternating_relabel_iff (D : OrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    IsUniformSignAlternating (D.relabel half cross) ↔ IsUniformSignAlternating D := by
  rw [isUniformSignAlternating_iff, isUniformSignAlternating_iff, isUniformSign_relabel_iff,
    relabel_toPDCode, PDCode.isAlternating_relabel_iff]

/-- Relabelling preserves and reflects special alternating diagrams. -/
@[simp]
theorem isSpecialAlternating_relabel_iff (D : OrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    IsSpecialAlternating (D.relabel half cross) ↔ IsSpecialAlternating D := by
  rw [isSpecialAlternating_iff, isSpecialAlternating_iff, relabel_toPDCode,
    PDCode.isPlanar_relabel, KnotTheory.TaitGraph.isNonSplitDiagram_relabel_iff,
    isUniformSign_relabel_iff, PDCode.isAlternating_relabel_iff]

/-- Rotating the starting slot at crossing `i` preserves and reflects positive diagrams. -/
@[simp]
theorem isPositiveDiagram_rotateCrossing_iff (D : OrientedPDCode n) (i : Fin n) :
    IsPositiveDiagram (D.rotateCrossing i) ↔ IsPositiveDiagram D := by
  simp only [isPositiveDiagram_iff, crossingSign_rotateCrossing]

/-- Rotating the starting slot at crossing `i` preserves and reflects negative diagrams. -/
@[simp]
theorem isNegativeDiagram_rotateCrossing_iff (D : OrientedPDCode n) (i : Fin n) :
    IsNegativeDiagram (D.rotateCrossing i) ↔ IsNegativeDiagram D := by
  simp only [isNegativeDiagram_iff, crossingSign_rotateCrossing]

/-- Rotating a crossing preserves and reflects uniform-sign diagrams. -/
@[simp]
theorem isUniformSign_rotateCrossing_iff (D : OrientedPDCode n) (i : Fin n) :
    IsUniformSign (D.rotateCrossing i) ↔ IsUniformSign D := by
  rw [isUniformSign_iff, isUniformSign_iff, isPositiveDiagram_rotateCrossing_iff,
    isNegativeDiagram_rotateCrossing_iff]

/-- Rotating a crossing preserves and reflects uniform-sign alternating diagrams. -/
@[simp]
theorem isUniformSignAlternating_rotateCrossing_iff (D : OrientedPDCode n) (i : Fin n) :
    IsUniformSignAlternating (D.rotateCrossing i) ↔ IsUniformSignAlternating D := by
  rw [isUniformSignAlternating_iff, isUniformSignAlternating_iff,
    isUniformSign_rotateCrossing_iff, toPDCode_rotateCrossing,
    PDCode.isAlternating_rotateCrossing_iff]

/-- Rotating a crossing preserves and reflects special alternating diagrams. -/
@[simp]
theorem isSpecialAlternating_rotateCrossing_iff (D : OrientedPDCode n) (i : Fin n) :
    IsSpecialAlternating (D.rotateCrossing i) ↔ IsSpecialAlternating D := by
  rw [isSpecialAlternating_iff, isSpecialAlternating_iff, toPDCode_rotateCrossing,
    PDCode.isPlanar_rotateCrossing, KnotTheory.TaitGraph.isNonSplitDiagram_rotateCrossing_iff,
    isUniformSign_rotateCrossing_iff, PDCode.isAlternating_rotateCrossing_iff]

/-- A disjoint union is positive iff both summands are positive. -/
@[simp]
theorem isPositiveDiagram_disjointUnion_iff (D : OrientedPDCode n) (E : OrientedPDCode m) :
    IsPositiveDiagram (D.disjointUnion E) ↔ IsPositiveDiagram D ∧ IsPositiveDiagram E := by
  simp only [isPositiveDiagram_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨hD, hE⟩ k ↦ ?_⟩
  · simpa only [crossingSign_disjointUnion_castAdd] using h (Fin.castAdd m i)
  · simpa only [crossingSign_disjointUnion_natAdd] using h (Fin.natAdd n j)
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simpa only [crossingSign_disjointUnion_castAdd] using hD i
    · simpa only [crossingSign_disjointUnion_natAdd] using hE j

/-- A disjoint union is negative iff both summands are negative. -/
@[simp]
theorem isNegativeDiagram_disjointUnion_iff (D : OrientedPDCode n) (E : OrientedPDCode m) :
    IsNegativeDiagram (D.disjointUnion E) ↔ IsNegativeDiagram D ∧ IsNegativeDiagram E := by
  simp only [isNegativeDiagram_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨hD, hE⟩ k ↦ ?_⟩
  · simpa only [crossingSign_disjointUnion_castAdd] using h (Fin.castAdd m i)
  · simpa only [crossingSign_disjointUnion_natAdd] using h (Fin.natAdd n j)
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simpa only [crossingSign_disjointUnion_castAdd] using hD i
    · simpa only [crossingSign_disjointUnion_natAdd] using hE j

/-- A positive diagram on `n` crossings has writhe `n`. -/
theorem IsPositiveDiagram.writhe_eq {D : OrientedPDCode n} (h : IsPositiveDiagram D) :
    D.writhe = n := by
  rw [writhe_def, Finset.sum_congr rfl fun i _ ↦ isPositiveDiagram_iff.mp h i]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- A negative diagram on `n` crossings has writhe `-n`. -/
theorem IsNegativeDiagram.writhe_eq {D : OrientedPDCode n} (h : IsNegativeDiagram D) :
    D.writhe = -(n : ℤ) := by
  rw [writhe_def, Finset.sum_congr rfl fun i _ ↦ isNegativeDiagram_iff.mp h i]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg, mul_one]

/-- A diagram with `0 < n` crossings cannot be simultaneously positive and negative. -/
theorem not_isPositiveDiagram_and_isNegativeDiagram_of_pos {D : OrientedPDCode n} (hn : 0 < n) :
    ¬ (IsPositiveDiagram D ∧ IsNegativeDiagram D) := by
  rintro ⟨hpos, hneg⟩
  have h1 := hpos ⟨0, hn⟩
  have h2 := hneg ⟨0, hn⟩
  omega

/-- On a positive diagram, `seifertState` is identically `true` (the all-`A` state). -/
theorem IsPositiveDiagram.seifertState_eq {D : OrientedPDCode n} (h : IsPositiveDiagram D) :
    D.seifertState = fun _ ↦ true := by
  funext i
  exact D.seifertState_eq_true_iff.mpr (h i)

/-- On a negative diagram, `seifertState` is identically `false` (the all-`B` state). -/
theorem IsNegativeDiagram.seifertState_eq {D : OrientedPDCode n} (h : IsNegativeDiagram D) :
    D.seifertState = fun _ ↦ false := by
  funext i
  exact D.seifertState_eq_false_iff.mpr (h i)

/-- An oriented PD-code has uniform crossing sign iff its Seifert state is constant (`fun _ ↦ b`
for some `b : Bool`), i.e., Seifert's algorithm produces one of the two constant-state smoothings.
-/
theorem isUniformSign_iff_seifertState_const (D : OrientedPDCode n) :
    IsUniformSign D ↔ ∃ b : Bool, D.seifertState = fun _ ↦ b := by
  rw [isUniformSign_iff]
  refine ⟨?_, ?_⟩
  · rintro (hpos | hneg)
    · exact ⟨true, hpos.seifertState_eq⟩
    · exact ⟨false, hneg.seifertState_eq⟩
  · rintro ⟨b, hb⟩
    cases b
    · right
      intro i
      exact D.seifertState_eq_false_iff.mp (congrFun hb i)
    · left
      intro i
      exact D.seifertState_eq_true_iff.mp (congrFun hb i)

/-- On a positive diagram, the Seifert circle count equals the all-`A` smoothing circle count. -/
theorem IsPositiveDiagram.seifertCircleCount_eq_allALoopCount {D : OrientedPDCode n}
    (h : IsPositiveDiagram D) :
    D.seifertCircleCount = D.toPDCode.allALoopCount := by
  rw [seifertCircleCount_def, PDCode.allALoopCount_def, h.seifertState_eq]

/-- On a negative diagram, the Seifert circle count equals the all-`B` smoothing circle count. -/
theorem IsNegativeDiagram.seifertCircleCount_eq_allBLoopCount {D : OrientedPDCode n}
    (h : IsNegativeDiagram D) :
    D.seifertCircleCount = D.toPDCode.allBLoopCount := by
  rw [seifertCircleCount_def, PDCode.allBLoopCount_def, h.seifertState_eq]

/-- On a uniform-sign diagram, the Seifert circle count coincides with either `allALoopCount` or
`allBLoopCount`. -/
theorem IsUniformSign.seifertCircleCount_eq_allALoopCount_or_allBLoopCount
    {D : OrientedPDCode n} (h : IsUniformSign D) :
    D.seifertCircleCount = D.toPDCode.allALoopCount ∨
      D.seifertCircleCount = D.toPDCode.allBLoopCount :=
  h.imp IsPositiveDiagram.seifertCircleCount_eq_allALoopCount
    IsNegativeDiagram.seifertCircleCount_eq_allBLoopCount

/-- Every uniform-sign diagram is either positive or has a positive mirror image. -/
theorem IsUniformSign.isPositiveDiagram_or_mirror {D : OrientedPDCode n}
    (h : IsUniformSign D) :
    IsPositiveDiagram D ∨ IsPositiveDiagram D.mirror :=
  h.imp id fun hneg ↦ (isPositiveDiagram_mirror_iff D).mpr hneg

/-- Every uniform-sign alternating diagram is either a positive alternating diagram or mirrors to
a positive alternating diagram. -/
theorem IsUniformSignAlternating.isPositiveDiagram_or_mirror {D : OrientedPDCode n}
    (h : IsUniformSignAlternating D) :
    (IsPositiveDiagram D ∧ D.toPDCode.IsAlternating) ∨
      (IsPositiveDiagram D.mirror ∧ D.mirror.toPDCode.IsAlternating) := by
  rcases h.isUniformSign.isPositiveDiagram_or_mirror with hpos | hmpos
  · exact .inl ⟨hpos, h.isAlternating⟩
  · exact .inr ⟨hmpos, by rw [mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact h.2⟩

/-- Every special alternating diagram is either a positive alternating diagram or mirrors to a
positive alternating diagram. -/
theorem IsSpecialAlternating.isPositiveDiagram_or_mirror {D : OrientedPDCode n}
    (h : IsSpecialAlternating D) :
    (IsPositiveDiagram D ∧ D.toPDCode.IsAlternating) ∨
      (IsPositiveDiagram D.mirror ∧ D.mirror.toPDCode.IsAlternating) :=
  h.isUniformSignAlternating.isPositiveDiagram_or_mirror

end SymmetriesAndProperties

/-! ### Benchmarks and Sharpness Counterexamples -/

section Benchmarks

/-- The standard `3`-crossing right-handed trefoil diagram is positive. -/
theorem isPositiveDiagram_rightHandedTrefoilPDCode :
    IsPositiveDiagram rightHandedTrefoilPDCode :=
  rightHandedTrefoilPDCode_crossingSign

/-- Positive knot witness: `rightHandedTrefoilPDCode` is special alternating. -/
theorem isSpecialAlternating_rightHandedTrefoilPDCode :
    IsSpecialAlternating rightHandedTrefoilPDCode :=
  ⟨isPlanar_rightHandedTrefoilPDCode,
    KnotTheory.TaitGraph.IsNonSplitDiagram.of_componentCount_le_one
      (le_of_eq rightHandedTrefoilPDCode_componentCount),
    isPositiveDiagram_rightHandedTrefoilPDCode.isUniformSign,
    PDCode.isAlternating_rightHandedTrefoilPDCode⟩

/-- Negative-sign knot witness: the mirrored trefoil `rightHandedTrefoilPDCode.mirror` is negative
and special alternating. -/
theorem isSpecialAlternating_mirror_rightHandedTrefoilPDCode :
    IsNegativeDiagram rightHandedTrefoilPDCode.mirror ∧
      IsSpecialAlternating rightHandedTrefoilPDCode.mirror :=
  ⟨(isNegativeDiagram_mirror_iff rightHandedTrefoilPDCode).mpr
      isPositiveDiagram_rightHandedTrefoilPDCode,
    (isSpecialAlternating_mirror_iff rightHandedTrefoilPDCode).mpr
      isSpecialAlternating_rightHandedTrefoilPDCode⟩

/-- Non-split link witness: `hopfLinkPDCode` is positive and special alternating. -/
theorem isSpecialAlternating_hopfLinkPDCode :
    IsPositiveDiagram hopfLinkPDCode ∧ IsSpecialAlternating hopfLinkPDCode := by
  have h0 := hopfLinkPDCode.crossingSign_eq_one_or_neg_one 0
  have h1 := hopfLinkPDCode.crossingSign_eq_one_or_neg_one 1
  have hw := writhe_hopfLinkPDCode
  rw [writhe_def, Fin.sum_univ_two] at hw
  have hpos : IsPositiveDiagram hopfLinkPDCode :=
    Fin.forall_fin_two.mpr ⟨by rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> omega,
      by rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> omega⟩
  have hns : KnotTheory.TaitGraph.IsNonSplitDiagram hopfLinkPDCode.toPDCode := by
    have : MulAction.IsPretransitive
        hopfLinkPDCode.toPDCode.toPermutationTriple.monodromyGroup (Fin (4 * 2)) :=
      isConnected_hopfLinkPDCode.isPretransitive
    have : Nonempty (Fin (4 * 2)) := ⟨0⟩
    rw [KnotTheory.TaitGraph.isNonSplitDiagram_iff, MulAction.card_orbitRelQuotient_eq_one,
      crossinglessComponentCount_hopfLinkPDCode]
  exact ⟨hpos, isPlanar_hopfLinkPDCode, hns, hpos.isUniformSign, isAlternating_hopfLinkPDCode⟩

/-- Figure-eight sharpness witness: the `4`-crossing alternating `figureEightPDCode` does not have
uniform crossing sign (it has writhe `0`, hence both positive and negative crossings). -/
theorem not_isUniformSign_figureEightPDCode : ¬ IsUniformSign figureEightPDCode := by
  rintro (hpos | hneg)
  · have hw := hpos.writhe_eq
    rw [writhe_figureEightPDCode] at hw
    omega
  · have hw := hneg.writhe_eq
    rw [writhe_figureEightPDCode] at hw
    omega

/-- Figure-eight sharpness witness: `figureEightPDCode` is alternating and reduced, yet not
special alternating. -/
theorem not_isSpecialAlternating_figureEightPDCode :
    figureEightPDCode.toPDCode.IsAlternating ∧ ¬ IsSpecialAlternating figureEightPDCode :=
  ⟨isAlternating_figureEightPDCode,
    fun h ↦ not_isUniformSign_figureEightPDCode h.isUniformSign⟩

/-- Planarity sharpness witness: the connected `4`-crossing `toroidalGridLink` has uniform
crossing sign and is alternating (`IsUniformSignAlternating`). -/
theorem isUniformSignAlternating_toroidalGridLink :
    IsUniformSignAlternating toroidalGridLink := by
  have hconst : ∀ i : Fin 4,
      toroidalGridLink.crossingSign i = toroidalGridLink.crossingSign 0 := by
    intro i
    simp only [crossingSign_def, PDCode.crossing_apply, halfEdge_toroidalGridLink,
      Equiv.Perm.one_apply, orientation_toroidalGridLink, overPair_toroidalGridLink]
  have huni : IsUniformSign toroidalGridLink := by
    rcases toroidalGridLink.crossingSign_eq_one_or_neg_one 0 with h0 | h0
    · exact .inl fun i ↦ (hconst i).trans h0
    · exact .inr fun i ↦ (hconst i).trans h0
  exact ⟨huni, isAlternating_toroidalGridLink⟩

/-- Planarity sharpness witness: `toroidalGridLink` is connected (`isConnected_toroidalGridLink`)
and `IsUniformSignAlternating`, yet fails `IsSpecialAlternating` because it is non-planar. -/
theorem not_isSpecialAlternating_toroidalGridLink :
    ¬ IsSpecialAlternating toroidalGridLink :=
  fun h ↦ not_isPlanar_toroidalGridLink h.isPlanar

/-- Split-link sharpness witness: the split alternating link `hopfLinkPDCode.disjointUnion
hopfLinkPDCode.mirror` fails uniform crossing sign. -/
theorem not_isUniformSign_hopfLink_disjointUnion_mirror :
    ¬ IsUniformSign (hopfLinkPDCode.disjointUnion hopfLinkPDCode.mirror) := by
  have hpos := isSpecialAlternating_hopfLinkPDCode.1
  have hneg : IsNegativeDiagram hopfLinkPDCode.mirror :=
    (isNegativeDiagram_mirror_iff hopfLinkPDCode).mpr hpos
  rintro (hp | hn)
  · have h1 := hp (Fin.natAdd 2 0)
    rw [crossingSign_disjointUnion_natAdd, hneg 0] at h1
    omega
  · have h1 := hn (Fin.castAdd 2 0)
    rw [crossingSign_disjointUnion_castAdd, hpos 0] at h1
    omega

/-- Split-link sharpness witness: `hopfLinkPDCode.disjointUnion hopfLinkPDCode.mirror` is
alternating, yet fails `IsSpecialAlternating`. -/
theorem not_isSpecialAlternating_hopfLink_disjointUnion_mirror :
    (hopfLinkPDCode.disjointUnion hopfLinkPDCode.mirror).toPDCode.IsAlternating ∧
      ¬ IsSpecialAlternating (hopfLinkPDCode.disjointUnion hopfLinkPDCode.mirror) := by
  refine ⟨?_, fun h ↦ not_isUniformSign_hopfLink_disjointUnion_mirror h.isUniformSign⟩
  rw [toPDCode_disjointUnion, PDCode.isAlternating_disjointUnion_iff]
  exact ⟨isAlternating_hopfLinkPDCode, isAlternating_mirror_hopfLinkPDCode⟩

end Benchmarks

end PaperLib.OrientedPDCode
