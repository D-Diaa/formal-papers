module

public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.KnotTheory.Alexander
public import TauCeti.KnotTheory.Grid.Differential.Square.Zero
public import TauCeti.KnotTheory.Grid.FigureEight
public import TauCeti.KnotTheory.Grid.Homology.Commutation.FullyBlocked
public import TauCeti.KnotTheory.Grid.Stabilization.Grading
public import TauCeti.KnotTheory.Grid.TorusLink.Basic

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.Bigraded.Basic
import TauCeti.Algebra.Bigraded.Stabilization
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Homology.SquareZero
import TauCeti.Algebra.Module.GradedModule.Internal
import TauCeti.KnotTheory.Grid.BlockedRectangle
import TauCeti.KnotTheory.Grid.CyclicInterval
import TauCeti.KnotTheory.Grid.Differential.Square.Annulus
import TauCeti.KnotTheory.Grid.Differential.Square.Count
import TauCeti.KnotTheory.Grid.Differential.Square.Disjoint
import TauCeti.KnotTheory.Grid.Differential.Square.DoubleTransposition
import TauCeti.KnotTheory.Grid.Differential.Square.Recut.Pairing
import TauCeti.KnotTheory.Grid.Differential.Square.Repartition
import TauCeti.KnotTheory.Grid.Differential.Square.SideOverlap
import TauCeti.KnotTheory.Grid.EulerCharacteristic
import TauCeti.KnotTheory.Grid.Grading.Complex
import TauCeti.KnotTheory.Grid.Grading.Parity
import TauCeti.KnotTheory.Grid.Homology.Basic
import TauCeti.KnotTheory.Grid.Homology.EulerCharacteristic
import TauCeti.KnotTheory.Grid.Homology.FullyBlockedBigraded
import TauCeti.KnotTheory.Grid.Rectangle.Basic
import TauCeti.KnotTheory.Grid.Rectangle.Swap
import TauCeti.KnotTheory.Grid.Stabilization.Basic
import TauCeti.KnotTheory.Grid.Stabilization.FullyBlocked.Homology
import TauCeti.KnotTheory.Grid.TorusLink.EulerCharacteristic
import TauCeti.KnotTheory.Grid.Unblocked
import TauCeti.KnotTheory.Grid.Unknot.Basic
import TauCeti.KnotTheory.Grid.Unknot.PoincareSeries

/-!
# Grid Rectangle Recut Pairing, Square-Zero Cancellation, and Alexander Euler Characteristic Bridge

This module under standard Lean axioms bridges the juxtaposition recut pairing on two-step grid
rectangle decompositions, mod-2 cancellation and diagonal vanishing for the unblocked and fully
blocked grid differentials, and the specialization of the graded grid homology Euler
characteristic to the compressed Alexander Laurent polynomial and Seifert-matrix Alexander
polynomial.

## Main definitions

* `KnotTheory.GridRecutPairingInterop.EmptyOneCommonSideDecomp`, `recutPairing`, `recutEquiv`:
  fixed-point-free recut involution on empty one-common-side two-step decompositions.
* `KnotTheory.GridRecutPairingInterop.EmptyRectangleDecomp`, `juxtapositionPairing`,
  `juxtapositionEquiv`: off-diagonal juxtaposition involution combining column commutation and
  recutting.
* `KnotTheory.GridRecutPairingInterop.gridAlexanderLaurent`: compressed Alexander Euler
  characteristic `∑ a ∈ G.alexanderSupport, G.alexanderHomologyEulerChar a • T a ∈ ℤ[T;T⁻¹]`.

## Main results

* `sameSideOverlap_iff_recutOrientation`, `mixedSideOverlap_iff_recutOrientation`,
  `sameMixedOverlap_dichotomy_partition`, `offDiagonal_threeWay_partition`: side-overlap
  orientation dichotomy and three-way Finset partitions.
* `recutPairing_fixedPointFree_involution`, `juxtapositionPairing_fixedPointFree_involution`,
  `unblockedDecompositions_evenCard_modTwo`, `fullyBlockedCount_modTwo_diagonal`,
  `fullyBlockedDecompositions_evenCard_modTwo`: fixed-point-free involutions, diagonal annulus
  vanishing, and mod-2 pair cancellation.
* `gradedHomologyEulerChar_eq_euler_poincareSeries`, `gradedHomologyEulerChar_stabilizeX`,
  `gradedHomologyEulerChar_swapColumns`, `gradedHomologyEulerChar_eq_of_isColumnCommutation`,
  `gridEulerChar_alexanderPoly_specialization`, `gridEulerChar_trefoil_alexander_bridge`,
  `gridEulerChar_figureEight_alexander_bridge`, `gridEulerChar_unknot_stabilization_bridge`:
  Poincaré series Euler bridge, stabilization and column-commutation laws, universal
  specialization `s ↦ s ^ 2`, and trefoil, figure-eight, and unknot Seifert-matrix bridges.

## References

* P. Ozsváth, A. Stipsicz, and Z. Szabó, *Grid Homology for Knots and Links*, Mathematical
  Surveys and Monographs 208, AMS (2015), Chapters 3–5.
-/

public section

noncomputable section

open scoped LaurentPolynomial

open CategoryTheory LaurentPolynomial TauCeti

namespace KnotTheory.GridRecutPairingInterop

/-! ### Side Overlap and Recut Orientation Bridge -/

section SideOverlapBridge

variable {n : ℕ} {x z : GridState n}

/-- Having one common side is equivalent to `commonSideColumns` having cardinality `1`. -/
theorem hasOneCommonSide_iff_card_commonSideColumns_eq_one (D : GridRectangleDecomposition x z) :
    D.HasOneCommonSide ↔ D.commonSideColumns.card = 1 := by
  rw [D.hasOneCommonSide_iff_existsUnique, Finset.card_eq_one_iff_existsUnique]
  simp only [D.mem_commonSideColumns]

/-- `commonSideColumns` has cardinality `1` iff the two rectangles have a same- or mixed-side
overlap. -/
theorem commonSideColumns_card_eq_one_iff_sameOrMixed (D : GridRectangleDecomposition x z) :
    D.commonSideColumns.card = 1 ↔ D.HasSameSideOverlap ∨ D.HasMixedSideOverlap := by
  rw [← hasOneCommonSide_iff_card_commonSideColumns_eq_one D]
  exact D.hasOneCommonSide_iff_sameSideOverlap_or_mixedSideOverlap

/-- A one-common-side decomposition has a same-side overlap iff its recut carries `left = left` or
`right = right` side data. -/
theorem sameSideOverlap_iff_recutOrientation (D : GridRectangleDecomposition x z)
    (hone : D.HasOneCommonSide) (hf : D.first.IsEmpty) (hs : D.second.IsEmpty) :
    D.HasSameSideOverlap ↔
      D.IsRecutOfLeftEqLeft (D.recut hone hf hs) ∨
        D.IsRecutOfRightEqRight (D.recut hone hf hs) := by
  rw [D.hasSameSideOverlap_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h.imp (D.isRecutOfLeftEqLeft_recut · hone hf hs)
      (D.isRecutOfRightEqRight_recut · hone hf hs),
    fun h ↦ ⟨hone, h.imp (·.side_eq) (·.side_eq)⟩⟩

/-- A one-common-side decomposition has a mixed-side overlap iff its recut carries `left = right` or
`right = left` side data. -/
theorem mixedSideOverlap_iff_recutOrientation (D : GridRectangleDecomposition x z)
    (hone : D.HasOneCommonSide) (hf : D.first.IsEmpty) (hs : D.second.IsEmpty) :
    D.HasMixedSideOverlap ↔
      D.IsRecutOfLeftEqRight (D.recut hone hf hs) ∨
        D.IsRecutOfRightEqLeft (D.recut hone hf hs) := by
  rw [D.hasMixedSideOverlap_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h.imp (D.isRecutOfLeftEqRight_recut · hone hf hs)
      (D.isRecutOfRightEqLeft_recut · hone hf hs),
    fun h ↦ ⟨hone, h.imp (·.side_eq) (·.side_eq)⟩⟩

/-- For any recut `D.IsRecut E`, `D` has a same-side overlap iff `E` has `left = left` or
`right = right` recut orientation. -/
theorem isRecut_sameSideOverlap_iff {D E : GridRectangleDecomposition x z} (h : D.IsRecut E) :
    D.HasSameSideOverlap ↔ D.IsRecutOfLeftEqLeft E ∨ D.IsRecutOfRightEqRight E := by
  rw [D.hasSameSideOverlap_iff]
  exact ⟨fun ⟨_, hs⟩ ↦ hs.imp h.isRecutOfLeftEqLeft h.isRecutOfRightEqRight,
    fun hs ↦ ⟨GridRectangleDecomposition.hasOneCommonSide_of_isRecut h,
      hs.imp (·.side_eq) (·.side_eq)⟩⟩

private theorem hasMixedSideOverlap_recut_of_hasSameSideOverlap
    (D : GridRectangleDecomposition x z) (hone : D.HasOneCommonSide)
    (hf : D.first.IsEmpty) (hs : D.second.IsEmpty) (hsame : D.HasSameSideOverlap) :
    (D.recut hone hf hs).HasMixedSideOverlap := by
  rw [(D.recut hone hf hs).hasMixedSideOverlap_iff]
  refine ⟨D.hasOneCommonSide_recut hone hf hs, ?_⟩
  rcases (sameSideOverlap_iff_recutOrientation D hone hf hs).mp hsame with hL | hR
  · obtain ⟨hr₁, hr₂⟩ := hL.recut_sides
    exact hL.recut_branch.elim (fun ⟨_, _, hl₁, _⟩ ↦ Or.inl (hl₁.trans hr₂.symm))
      (fun ⟨_, _, _, hl₂⟩ ↦ Or.inr (hr₁.trans hl₂.symm))
  · obtain ⟨hl₁, hl₂⟩ := hR.recut_sides
    exact hR.recut_branch.elim (fun ⟨_, _, hr₁, _⟩ ↦ Or.inr (hr₁.trans hl₂.symm))
      (fun ⟨_, _, _, hr₂⟩ ↦ Or.inl (hl₁.trans hr₂.symm))

private theorem hasSameSideOverlap_of_swapRows_branch {n : ℕ} {x z : GridState n}
    (E : GridRectangleDecomposition x z) (honeE : E.HasOneCommonSide)
    {b t : Fin n} (hmid : E.middle = x.swapRows b t)
    (hb₁ : E.first.bottom = b) (ht₁ : E.first.top = t)
    (hside : E.second.bottom = t ∨ E.second.top = b) :
    E.HasSameSideOverlap := by
  have hmid' : E.middle = x.swapColumns E.first.left E.first.right :=
    hmid.trans (by rw [← hb₁, ← ht₁, E.first.bottom_def, E.first.top_def,
      GridState.swapColumns_eq_swapRows])
  refine (E.hasSameSideOverlap_iff).mpr ⟨honeE, ?_⟩
  rcases hside with hbot | htop
  · have h1 := congrArg (fun s : GridState n ↦ s E.first.left) hmid'
    rw [GridState.swapColumns_apply, Equiv.swap_apply_left] at h1
    refine Or.inl (E.middle.toPerm.injective ?_).symm
    rw [← E.second.bottom_def, hbot, ← ht₁, E.first.top_def]; exact h1.symm
  · have h2 := congrArg (fun s : GridState n ↦ s E.first.right) hmid'
    rw [GridState.swapColumns_apply, Equiv.swap_apply_right] at h2
    refine Or.inr (E.middle.toPerm.injective ?_).symm
    rw [← E.second.top_def, htop, ← hb₁, E.first.bottom_def]; exact h2.symm

private theorem hasSameSideOverlap_recut_of_hasMixedSideOverlap
    (D : GridRectangleDecomposition x z) (hone : D.HasOneCommonSide)
    (hf : D.first.IsEmpty) (hs : D.second.IsEmpty)
    (hmix : D.HasMixedSideOverlap) :
    (D.recut hone hf hs).HasSameSideOverlap := by
  set E := D.recut hone hf hs
  have honeE : E.HasOneCommonSide := D.hasOneCommonSide_recut hone hf hs
  rcases (mixedSideOverlap_iff_recutOrientation D hone hf hs).mp hmix with hLR | hRL
  · obtain ⟨hb₁, hb₂⟩ := hLR.recut_sides
    rcases hLR.recut_branch with ⟨-, hmid, ht₁, -⟩ | ⟨-, hmid, ht₁, ht₂⟩
    · exact hasSameSideOverlap_of_swapRows_branch E honeE hmid hb₁ ht₁ (Or.inl hb₂)
    · exact hasSameSideOverlap_of_swapRows_branch E honeE hmid hb₁ ht₁ (Or.inr ht₂)
  · obtain ⟨ht₁, ht₂⟩ := hRL.recut_sides
    rcases hRL.recut_branch with ⟨-, hmid, hb₁, -⟩ | ⟨-, hmid, hb₁, hb₂⟩
    · exact hasSameSideOverlap_of_swapRows_branch E honeE hmid hb₁ ht₁ (Or.inr ht₂)
    · exact hasSameSideOverlap_of_swapRows_branch E honeE hmid hb₁ ht₁ (Or.inl hb₂)

/-- Recutting a one-common-side decomposition of empty rectangles turns a same-side overlap into
a mixed-side overlap. -/
theorem hasMixedSideOverlap_recut_iff_hasSameSideOverlap
    (D : GridRectangleDecomposition x z) (hone : D.HasOneCommonSide)
    (hf : D.first.IsEmpty) (hs : D.second.IsEmpty) :
    (D.recut hone hf hs).HasMixedSideOverlap ↔ D.HasSameSideOverlap := by
  refine ⟨fun hmix ↦ ?_, hasMixedSideOverlap_recut_of_hasSameSideOverlap D hone hf hs⟩
  have hrec := D.isRecut_recut hone hf hs
  have hsame := hasSameSideOverlap_recut_of_hasMixedSideOverlap (D.recut hone hf hs)
    (D.hasOneCommonSide_recut hone hf hs) hrec.isEmpty_first hrec.isEmpty_second hmix
  simpa only [D.recut_recut hone hf hs] using hsame

/-- Recutting a one-common-side decomposition of empty rectangles turns a mixed-side overlap into
a same-side overlap. -/
theorem hasSameSideOverlap_recut_iff_hasMixedSideOverlap
    (D : GridRectangleDecomposition x z) (hone : D.HasOneCommonSide)
    (hf : D.first.IsEmpty) (hs : D.second.IsEmpty) :
    (D.recut hone hf hs).HasSameSideOverlap ↔ D.HasMixedSideOverlap := by
  refine ⟨fun hsame ↦ ?_, hasSameSideOverlap_recut_of_hasMixedSideOverlap D hone hf hs⟩
  have hrec := D.isRecut_recut hone hf hs
  have hmix := hasMixedSideOverlap_recut_of_hasSameSideOverlap (D.recut hone hf hs)
    (D.hasOneCommonSide_recut hone hf hs) hrec.isEmpty_first hrec.isEmpty_second hsame
  simpa only [D.recut_recut hone hf hs] using hmix

/-- Same-side and mixed-side overlaps cut out disjoint subsets of any finite decomposition
family. -/
theorem disjoint_filter_hasSameSideOverlap_hasMixedSideOverlap
    (S : Finset (GridRectangleDecomposition x z))
    [DecidablePred fun D : GridRectangleDecomposition x z ↦ D.HasSameSideOverlap]
    [DecidablePred fun D : GridRectangleDecomposition x z ↦ D.HasMixedSideOverlap] :
    Disjoint (S.filter (·.HasSameSideOverlap)) (S.filter (·.HasMixedSideOverlap)) := by
  rw [Finset.disjoint_filter]
  exact fun D _ hsame ↦ D.not_hasMixedSideOverlap_of_hasSameSideOverlap hsame

/-- The union of same-side and mixed-side overlaps in `S` is the one-common-side subset of
`S`. -/
theorem filter_hasSameSideOverlap_union_hasMixedSideOverlap
    (S : Finset (GridRectangleDecomposition x z))
    [DecidablePred fun D : GridRectangleDecomposition x z ↦ D.HasSameSideOverlap]
    [DecidablePred fun D : GridRectangleDecomposition x z ↦ D.HasMixedSideOverlap]
    [DecidablePred fun D : GridRectangleDecomposition x z ↦ D.HasOneCommonSide] :
    S.filter (·.HasSameSideOverlap) ∪ S.filter (·.HasMixedSideOverlap) =
      S.filter (·.HasOneCommonSide) := by
  ext D
  simp only [Finset.mem_union, Finset.mem_filter, ← and_or_left,
    ← D.hasOneCommonSide_iff_sameSideOverlap_or_mixedSideOverlap]

/-- Cardinality additivity for the same-side / mixed-side dichotomy on one-common-side
decompositions. -/
theorem card_filter_hasOneCommonSide_eq_add
    (S : Finset (GridRectangleDecomposition x z))
    [DecidablePred fun D : GridRectangleDecomposition x z ↦ D.HasSameSideOverlap]
    [DecidablePred fun D : GridRectangleDecomposition x z ↦ D.HasMixedSideOverlap]
    [DecidablePred fun D : GridRectangleDecomposition x z ↦ D.HasOneCommonSide] :
    (S.filter (·.HasOneCommonSide)).card =
      (S.filter (·.HasSameSideOverlap)).card + (S.filter (·.HasMixedSideOverlap)).card := by
  rw [← filter_hasSameSideOverlap_union_hasMixedSideOverlap S,
    Finset.card_union_of_disjoint (disjoint_filter_hasSameSideOverlap_hasMixedSideOverlap S)]

/-- **Same-side / mixed-side dichotomy partition**: on any finite set `S` of two-step
decompositions, `HasSameSideOverlap` and `HasMixedSideOverlap` form a disjoint partition of
`S.filter (·.HasOneCommonSide)` with additive cardinalities. -/
theorem sameMixedOverlap_dichotomy_partition
    (S : Finset (GridRectangleDecomposition x z))
    [DecidablePred fun D : GridRectangleDecomposition x z ↦ D.HasSameSideOverlap]
    [DecidablePred fun D : GridRectangleDecomposition x z ↦ D.HasMixedSideOverlap]
    [DecidablePred fun D : GridRectangleDecomposition x z ↦ D.HasOneCommonSide] :
    Disjoint (S.filter (·.HasSameSideOverlap)) (S.filter (·.HasMixedSideOverlap)) ∧
      S.filter (·.HasSameSideOverlap) ∪ S.filter (·.HasMixedSideOverlap) =
        S.filter (·.HasOneCommonSide) ∧
      (S.filter (·.HasOneCommonSide)).card =
        (S.filter (·.HasSameSideOverlap)).card + (S.filter (·.HasMixedSideOverlap)).card :=
  ⟨disjoint_filter_hasSameSideOverlap_hasMixedSideOverlap S,
    filter_hasSameSideOverlap_union_hasMixedSideOverlap S,
    card_filter_hasOneCommonSide_eq_add S⟩

/-- **Off-diagonal three-way partition**: when `z ≠ x`, every finite set `S` of two-step
decompositions from `x` to `z` partitions into pairwise disjoint subsets with disjoint sides,
same-side overlap, and mixed-side overlap, with additive cardinalities. -/
theorem offDiagonal_threeWay_partition (hzx : z ≠ x)
    (S : Finset (GridRectangleDecomposition x z))
    [DecidablePred fun D : GridRectangleDecomposition x z ↦ D.HasDisjointSides]
    [DecidablePred fun D : GridRectangleDecomposition x z ↦ D.HasSameSideOverlap]
    [DecidablePred fun D : GridRectangleDecomposition x z ↦ D.HasMixedSideOverlap] :
    Disjoint (S.filter (·.HasDisjointSides)) (S.filter (·.HasSameSideOverlap)) ∧
      Disjoint (S.filter (·.HasDisjointSides)) (S.filter (·.HasMixedSideOverlap)) ∧
      Disjoint (S.filter (·.HasSameSideOverlap)) (S.filter (·.HasMixedSideOverlap)) ∧
      S.filter (·.HasDisjointSides) ∪ S.filter (·.HasSameSideOverlap) ∪
        S.filter (·.HasMixedSideOverlap) = S ∧
      S.card = (S.filter (·.HasDisjointSides)).card +
        (S.filter (·.HasSameSideOverlap)).card +
        (S.filter (·.HasMixedSideOverlap)).card := by
  have hds : Disjoint (S.filter (·.HasDisjointSides)) (S.filter (·.HasSameSideOverlap)) :=
    Finset.disjoint_filter.mpr fun D _ hdis hs ↦
      D.not_hasDisjointSides_of_hasOneCommonSide
        (D.hasOneCommonSide_iff_sameSideOverlap_or_mixedSideOverlap.mpr (Or.inl hs)) hdis
  have hdm : Disjoint (S.filter (·.HasDisjointSides)) (S.filter (·.HasMixedSideOverlap)) :=
    Finset.disjoint_filter.mpr fun D _ hdis hm ↦
      D.not_hasDisjointSides_of_hasOneCommonSide
        (D.hasOneCommonSide_iff_sameSideOverlap_or_mixedSideOverlap.mpr (Or.inr hm)) hdis
  have hsm := disjoint_filter_hasSameSideOverlap_hasMixedSideOverlap S
  have hunion :
      S.filter (·.HasDisjointSides) ∪ S.filter (·.HasSameSideOverlap) ∪
        S.filter (·.HasMixedSideOverlap) = S := by
    ext D
    simp only [Finset.mem_union, Finset.mem_filter, ← and_or_left, or_assoc,
      ← D.hasOneCommonSide_iff_sameSideOverlap_or_mixedSideOverlap]
    exact and_iff_left_of_imp fun _ ↦ D.hasDisjointSides_or_hasOneCommonSide_of_ne hzx
  have hcard :
      S.card = (S.filter (·.HasDisjointSides)).card +
        (S.filter (·.HasSameSideOverlap)).card +
        (S.filter (·.HasMixedSideOverlap)).card := by
    conv_lhs => rw [← hunion]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdm, hsm⟩),
      Finset.card_union_of_disjoint hds]
  exact ⟨hds, hdm, hsm, hunion, hcard⟩

/-- On the diagonal `z = x`, no decomposition has a single common side. -/
theorem diagonal_filter_hasOneCommonSide_eq_empty
    (S : Finset (GridRectangleDecomposition x x))
    [DecidablePred fun D : GridRectangleDecomposition x x ↦ D.HasOneCommonSide] :
    S.filter (·.HasOneCommonSide) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  exact fun D _ hone ↦ D.target_ne_source_of_hasOneCommonSide hone rfl

end SideOverlapBridge

/-! ### Fixed-Point-Free Recut and Juxtaposition Involutions -/

section Involutions

variable {n : ℕ} {x z : GridState n}

/-- Two-step decompositions from `x` to `z` into two empty rectangles sharing a unique side
column. -/
abbrev EmptyOneCommonSideDecomp {n : ℕ} (x z : GridState n) : Type :=
  { D : GridRectangleDecomposition x z //
    D.HasOneCommonSide ∧ D.first.IsEmpty ∧ D.second.IsEmpty }

/-- The recut pairing on `EmptyOneCommonSideDecomp x z`. -/
def recutPairing (D : EmptyOneCommonSideDecomp x z) : EmptyOneCommonSideDecomp x z :=
  ⟨D.1.recut D.2.1 D.2.2.1 D.2.2.2, D.1.hasOneCommonSide_recut D.2.1 D.2.2.1 D.2.2.2,
    (D.1.isRecut_recut D.2.1 D.2.2.1 D.2.2.2).isEmpty_first,
    (D.1.isRecut_recut D.2.1 D.2.2.1 D.2.2.2).isEmpty_second⟩

/-- Definitional unfolding of `recutPairing`. -/
theorem recutPairing_def (D : EmptyOneCommonSideDecomp x z) :
    recutPairing D =
      ⟨D.1.recut D.2.1 D.2.2.1 D.2.2.2, D.1.hasOneCommonSide_recut D.2.1 D.2.2.1 D.2.2.2,
        (D.1.isRecut_recut D.2.1 D.2.2.1 D.2.2.2).isEmpty_first,
        (D.1.isRecut_recut D.2.1 D.2.2.1 D.2.2.2).isEmpty_second⟩ := (rfl)

/-- Coercion of `recutPairing D` to `GridRectangleDecomposition x z`. -/
@[simp]
theorem coe_recutPairing (D : EmptyOneCommonSideDecomp x z) :
    (recutPairing D : GridRectangleDecomposition x z) = D.1.recut D.2.1 D.2.2.1 D.2.2.2 := (rfl)

/-- `recutPairing` strictly changes the intermediate grid state. -/
theorem recutPairing_middle_ne (D : EmptyOneCommonSideDecomp x z) :
    (recutPairing D).1.middle ≠ D.1.middle :=
  (D.1.isRecut_recut D.2.1 D.2.2.1 D.2.2.2).middle_ne

/-- `recutPairing` has no fixed points. -/
theorem recutPairing_ne (D : EmptyOneCommonSideDecomp x z) : recutPairing D ≠ D :=
  fun h ↦ D.1.recut_ne D.2.1 D.2.2.1 D.2.2.2 (congrArg Subtype.val h)

/-- Applying `recutPairing` twice returns the original decomposition. -/
@[simp]
theorem recutPairing_recutPairing (D : EmptyOneCommonSideDecomp x z) :
    recutPairing (recutPairing D) = D :=
  Subtype.ext (D.1.recut_recut D.2.1 D.2.2.1 D.2.2.2)

/-- `recutPairing` is an involution. -/
theorem recutPairing_involutive : Function.Involutive (recutPairing (x := x) (z := z)) :=
  recutPairing_recutPairing

/-- **`recutPairing` is a fixed-point-free involution** on empty one-common-side two-step
decompositions. -/
theorem recutPairing_fixedPointFree_involution :
    (∀ D : EmptyOneCommonSideDecomp x z, recutPairing D ≠ D) ∧
      Function.Involutive (recutPairing (x := x) (z := z)) :=
  ⟨recutPairing_ne, recutPairing_involutive⟩

/-- The self-inverse equivalence induced by `recutPairing` on `EmptyOneCommonSideDecomp x z`. -/
def recutEquiv (x z : GridState n) :
    EmptyOneCommonSideDecomp x z ≃ EmptyOneCommonSideDecomp x z :=
  Function.Involutive.toPerm recutPairing recutPairing_involutive

/-- Forward application of `recutEquiv`. -/
@[simp]
theorem recutEquiv_apply (D : EmptyOneCommonSideDecomp x z) :
    recutEquiv x z D = recutPairing D := (rfl)

/-- Inverse application of `recutEquiv`. -/
@[simp]
theorem recutEquiv_symm_apply (D : EmptyOneCommonSideDecomp x z) :
    (recutEquiv x z).symm D = recutPairing D := (rfl)

private theorem recut_mem_unblockedDecompositions (G : GridDiagram n)
    (D : GridRectangleDecomposition x z) (hone : D.HasOneCommonSide)
    (hfirst : D.first.IsEmpty) (hsecond : D.second.IsEmpty)
    (hmem : D ∈ G.unblockedDecompositions x z) :
    D.recut hone hfirst hsecond ∈ G.unblockedDecompositions x z := by
  obtain ⟨h₁, h₂⟩ := (G.mem_unblockedDecompositions x z D).mp hmem
  have hrec := D.isRecut_recut hone hfirst hsecond
  have hX₁ := G.disjoint_XSet_of_mem_unblockedRectangles h₁
  have hX₂ := G.disjoint_XSet_of_mem_unblockedRectangles h₂
  exact (G.mem_unblockedDecompositions x z _).mpr
    ⟨(G.mem_unblockedRectangles _).mpr
      ⟨hrec.isEmpty_first, hrec.isRepartition.disjoint_coveredSquares_first hX₁ hX₂⟩,
     (G.mem_unblockedRectangles _).mpr
      ⟨hrec.isEmpty_second, hrec.isRepartition.disjoint_coveredSquares_second hX₁ hX₂⟩⟩

/-- Recutting preserves membership in `G.unblockedDecompositions x z`. -/
theorem recut_mem_unblockedDecompositions_iff (G : GridDiagram n)
    (D : GridRectangleDecomposition x z) (hone : D.HasOneCommonSide)
    (hfirst : D.first.IsEmpty) (hsecond : D.second.IsEmpty) :
    D.recut hone hfirst hsecond ∈ G.unblockedDecompositions x z ↔
      D ∈ G.unblockedDecompositions x z := by
  refine ⟨fun h ↦ ?_, recut_mem_unblockedDecompositions G D hone hfirst hsecond⟩
  have hrec := D.isRecut_recut hone hfirst hsecond
  simpa only [D.recut_recut hone hfirst hsecond] using recut_mem_unblockedDecompositions G _
    (D.hasOneCommonSide_recut hone hfirst hsecond) hrec.isEmpty_first hrec.isEmpty_second h

private theorem recut_mem_fullyBlockedDecompositions (G : GridDiagram n)
    (D : GridRectangleDecomposition x z) (hone : D.HasOneCommonSide)
    (hfirst : D.first.IsEmpty) (hsecond : D.second.IsEmpty)
    (hmem : D ∈ G.fullyBlockedDecompositions x z) :
    D.recut hone hfirst hsecond ∈ G.fullyBlockedDecompositions x z := by
  obtain ⟨h₁, h₂⟩ := (G.mem_fullyBlockedDecompositions x z D).mp hmem
  have hrec := D.isRecut_recut hone hfirst hsecond
  have ha₁ := G.avoidsMarkings_of_mem_fullyBlockedRectangles x D.middle h₁
  have ha₂ := G.avoidsMarkings_of_mem_fullyBlockedRectangles D.middle z h₂
  have hO₁ := D.first.disjoint_coveredSquares_OSet_of_avoidsMarkings ha₁
  have hX₁ := D.first.disjoint_coveredSquares_XSet_of_avoidsMarkings ha₁
  have hO₂ := D.second.disjoint_coveredSquares_OSet_of_avoidsMarkings ha₂
  have hX₂ := D.second.disjoint_coveredSquares_XSet_of_avoidsMarkings ha₂
  exact (G.mem_fullyBlockedDecompositions x z _).mpr
    ⟨(G.mem_fullyBlockedRectangles x _ _).mpr ⟨hrec.isEmpty_first,
      (GridRectangleBetween.avoidsMarkings_iff _ G).mpr
        ⟨hrec.isRepartition.disjoint_coveredSquares_first hO₁ hO₂,
         hrec.isRepartition.disjoint_coveredSquares_first hX₁ hX₂⟩⟩,
     (G.mem_fullyBlockedRectangles _ z _).mpr ⟨hrec.isEmpty_second,
      (GridRectangleBetween.avoidsMarkings_iff _ G).mpr
        ⟨hrec.isRepartition.disjoint_coveredSquares_second hO₁ hO₂,
         hrec.isRepartition.disjoint_coveredSquares_second hX₁ hX₂⟩⟩⟩

/-- Recutting preserves membership in `G.fullyBlockedDecompositions x z`. -/
theorem recut_mem_fullyBlockedDecompositions_iff (G : GridDiagram n)
    (D : GridRectangleDecomposition x z) (hone : D.HasOneCommonSide)
    (hfirst : D.first.IsEmpty) (hsecond : D.second.IsEmpty) :
    D.recut hone hfirst hsecond ∈ G.fullyBlockedDecompositions x z ↔
      D ∈ G.fullyBlockedDecompositions x z := by
  refine ⟨fun h ↦ ?_, recut_mem_fullyBlockedDecompositions G D hone hfirst hsecond⟩
  have hrec := D.isRecut_recut hone hfirst hsecond
  simpa only [D.recut_recut hone hfirst hsecond] using recut_mem_fullyBlockedDecompositions G _
    (D.hasOneCommonSide_recut hone hfirst hsecond) hrec.isEmpty_first hrec.isEmpty_second h

/-- Two-step decompositions from `x` to `z` into two empty rectangles. -/
abbrev EmptyRectangleDecomp {n : ℕ} (x z : GridState n) : Type :=
  { D : GridRectangleDecomposition x z // D.first.IsEmpty ∧ D.second.IsEmpty }

/-- The off-diagonal juxtaposition pairing for `hzx : z ≠ x`: acts by `D.commute` when `D` has
disjoint sides and by `D.recut` when `D` has one common side. -/
def juxtapositionPairing (hzx : z ≠ x) (D : EmptyRectangleDecomp x z) :
    EmptyRectangleDecomp x z := by
  classical
  exact if h : D.1.HasDisjointSides then
    ⟨D.1.commute h, D.1.isEmpty_commute_first h D.2.1 D.2.2,
      D.1.isEmpty_commute_second h D.2.1 D.2.2⟩
  else
    let hone := (D.1.hasDisjointSides_or_hasOneCommonSide_of_ne hzx).resolve_left h
    ⟨D.1.recut hone D.2.1 D.2.2, (D.1.isRecut_recut hone D.2.1 D.2.2).isEmpty_first,
      (D.1.isRecut_recut hone D.2.1 D.2.2).isEmpty_second⟩

/-- Action of `juxtapositionPairing` on a disjoint-side decomposition. -/
theorem coe_juxtapositionPairing_of_hasDisjointSides (hzx : z ≠ x)
    (D : EmptyRectangleDecomp x z) (h : D.1.HasDisjointSides) :
    (juxtapositionPairing hzx D : GridRectangleDecomposition x z) = D.1.commute h := by
  classical simp [juxtapositionPairing, h]

/-- Action of `juxtapositionPairing` on a one-common-side decomposition. -/
theorem coe_juxtapositionPairing_of_hasOneCommonSide (hzx : z ≠ x)
    (D : EmptyRectangleDecomp x z) (hone : D.1.HasOneCommonSide) :
    (juxtapositionPairing hzx D : GridRectangleDecomposition x z) =
      D.1.recut hone D.2.1 D.2.2 := by
  classical simp [juxtapositionPairing, D.1.not_hasDisjointSides_of_hasOneCommonSide hone]

/-- `juxtapositionPairing` strictly changes the intermediate grid state. -/
theorem juxtapositionPairing_middle_ne (hzx : z ≠ x) (D : EmptyRectangleDecomp x z) :
    (juxtapositionPairing hzx D).1.middle ≠ D.1.middle := by
  rcases D.1.hasDisjointSides_or_hasOneCommonSide_of_ne hzx with hdis | hone
  · rw [coe_juxtapositionPairing_of_hasDisjointSides hzx D hdis]; exact D.1.commute_middle_ne hdis
  · rw [coe_juxtapositionPairing_of_hasOneCommonSide hzx D hone]
    exact (D.1.isRecut_recut hone D.2.1 D.2.2).middle_ne

/-- `juxtapositionPairing` has no fixed points. -/
theorem juxtapositionPairing_ne (hzx : z ≠ x) (D : EmptyRectangleDecomp x z) :
    juxtapositionPairing hzx D ≠ D :=
  fun h ↦ juxtapositionPairing_middle_ne hzx D (congrArg (fun E ↦ E.1.middle) h)

/-- `juxtapositionPairing` is self-inverse. -/
@[simp]
theorem juxtapositionPairing_juxtapositionPairing (hzx : z ≠ x)
    (D : EmptyRectangleDecomp x z) :
    juxtapositionPairing hzx (juxtapositionPairing hzx D) = D := by
  ext1
  rcases D.1.hasDisjointSides_or_hasOneCommonSide_of_ne hzx with hdis | hone
  · have hdis' : (juxtapositionPairing hzx D).1.HasDisjointSides := by
      rw [coe_juxtapositionPairing_of_hasDisjointSides hzx D hdis]
      exact D.1.hasDisjointSides_commute hdis
    rw [coe_juxtapositionPairing_of_hasDisjointSides hzx _ hdis']
    simp only [coe_juxtapositionPairing_of_hasDisjointSides hzx D hdis, D.1.commute_commute hdis]
  · have hone' : (juxtapositionPairing hzx D).1.HasOneCommonSide := by
      rw [coe_juxtapositionPairing_of_hasOneCommonSide hzx D hone]
      exact D.1.hasOneCommonSide_recut hone D.2.1 D.2.2
    rw [coe_juxtapositionPairing_of_hasOneCommonSide hzx _ hone']
    simp only [coe_juxtapositionPairing_of_hasOneCommonSide hzx D hone,
      D.1.recut_recut hone D.2.1 D.2.2]

/-- `juxtapositionPairing` is an involution. -/
theorem juxtapositionPairing_involutive (hzx : z ≠ x) :
    Function.Involutive (juxtapositionPairing hzx) :=
  juxtapositionPairing_juxtapositionPairing hzx

/-- **`juxtapositionPairing` is a fixed-point-free involution** on off-diagonal empty two-step
decompositions. -/
theorem juxtapositionPairing_fixedPointFree_involution (hzx : z ≠ x) :
    (∀ D : EmptyRectangleDecomp x z, juxtapositionPairing hzx D ≠ D) ∧
      Function.Involutive (juxtapositionPairing hzx) :=
  ⟨juxtapositionPairing_ne hzx, juxtapositionPairing_involutive hzx⟩

/-- The self-inverse equivalence induced by `juxtapositionPairing hzx`. -/
def juxtapositionEquiv (hzx : z ≠ x) :
    EmptyRectangleDecomp x z ≃ EmptyRectangleDecomp x z :=
  Function.Involutive.toPerm (juxtapositionPairing hzx) (juxtapositionPairing_involutive hzx)

/-- Forward application of `juxtapositionEquiv`. -/
@[simp]
theorem juxtapositionEquiv_apply (hzx : z ≠ x) (D : EmptyRectangleDecomp x z) :
    juxtapositionEquiv hzx D = juxtapositionPairing hzx D := (rfl)

/-- Inverse application of `juxtapositionEquiv`. -/
@[simp]
theorem juxtapositionEquiv_symm_apply (hzx : z ≠ x) (D : EmptyRectangleDecomp x z) :
    (juxtapositionEquiv hzx).symm D = juxtapositionPairing hzx D := (rfl)

/-- `juxtapositionPairing` preserves the unblocked decomposition weight over any commutative
semiring. -/
theorem unblockedDecompositionWeight_juxtapositionPairing (G : GridDiagram n)
    (R : Type*) [CommSemiring R] (hzx : z ≠ x) (D : EmptyRectangleDecomp x z) :
    G.unblockedDecompositionWeight R (juxtapositionPairing hzx D).1 =
      G.unblockedDecompositionWeight R D.1 := by
  rcases D.1.hasDisjointSides_or_hasOneCommonSide_of_ne hzx with hdis | hone
  · rw [coe_juxtapositionPairing_of_hasDisjointSides hzx D hdis]
    exact G.unblockedDecompositionWeight_commute R D.1 hdis
  · rw [coe_juxtapositionPairing_of_hasOneCommonSide hzx D hone]
    exact G.unblockedDecompositionWeight_recut R D.1 hone D.2.1 D.2.2

/-- `juxtapositionPairing` preserves membership in `G.unblockedDecompositions x z`. -/
theorem juxtapositionPairing_mem_unblockedDecompositions_iff (G : GridDiagram n)
    (hzx : z ≠ x) (D : EmptyRectangleDecomp x z) :
    (juxtapositionPairing hzx D).1 ∈ G.unblockedDecompositions x z ↔
      D.1 ∈ G.unblockedDecompositions x z := by
  rcases D.1.hasDisjointSides_or_hasOneCommonSide_of_ne hzx with hdis | hone
  · rw [coe_juxtapositionPairing_of_hasDisjointSides hzx D hdis]
    exact G.commute_mem_unblockedDecompositions_iff D.1 hdis
  · rw [coe_juxtapositionPairing_of_hasOneCommonSide hzx D hone]
    exact recut_mem_unblockedDecompositions_iff G D.1 hone D.2.1 D.2.2

/-- `juxtapositionPairing` preserves membership in `G.fullyBlockedDecompositions x z`. -/
theorem juxtapositionPairing_mem_fullyBlockedDecompositions_iff (G : GridDiagram n)
    (hzx : z ≠ x) (D : EmptyRectangleDecomp x z) :
    (juxtapositionPairing hzx D).1 ∈ G.fullyBlockedDecompositions x z ↔
      D.1 ∈ G.fullyBlockedDecompositions x z := by
  rcases D.1.hasDisjointSides_or_hasOneCommonSide_of_ne hzx with hdis | hone
  · rw [coe_juxtapositionPairing_of_hasDisjointSides hzx D hdis]
    exact G.commute_mem_fullyBlockedDecompositions_iff D.1 hdis
  · rw [coe_juxtapositionPairing_of_hasOneCommonSide hzx D hone]
    exact recut_mem_fullyBlockedDecompositions_iff G D.1 hone D.2.1 D.2.2

end Involutions

/-! ### Pair-Cancellation Mod-2 Formulas and Diagonal Vanishing -/

section ModTwoCancellation

variable {n : ℕ} (G : GridDiagram n)

/-- **Diagonal annulus vanishing (unblocked)**: there are no two-step unblocked decompositions
from `x` back to `x`, as composable rectangles cover a toroidal annulus meeting an `X`-marking. -/
theorem unblockedDecompositions_diagonal_eq_empty (x : GridState n) :
    G.unblockedDecompositions x x = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun D hD ↦ ?_
  obtain ⟨h₁, h₂⟩ := (G.mem_unblockedDecompositions x x D).mp hD
  rcases G.unblockedRectangles_eq_empty_or_unblockedRectangles_eq_empty x D.middle with he | he
  · exact (Finset.eq_empty_iff_forall_notMem.mp he) D.first h₁
  · exact (Finset.eq_empty_iff_forall_notMem.mp he) D.second h₂

/-- **Unblocked pair-cancellation mod-2 formula**: for every pair of grid states `x` and `z`, the
set `G.unblockedDecompositions x z` has even cardinality and vanishes in `ZMod 2`. -/
theorem unblockedDecompositions_evenCard_modTwo (x z : GridState n) :
    Even (G.unblockedDecompositions x z).card ∧
      ((G.unblockedDecompositions x z).card : ZMod 2) = 0 := by
  have hmod : ((G.unblockedDecompositions x z).card : ZMod 2) = 0 := by
    rcases eq_or_ne z x with rfl | hzx
    · rw [unblockedDecompositions_diagonal_eq_empty G z, Finset.card_empty, Nat.cast_zero]
    · have hempty : ∀ D ∈ G.unblockedDecompositions x z, D.first.IsEmpty ∧ D.second.IsEmpty :=
        fun D hD ↦ let ⟨h₁, h₂⟩ := (G.mem_unblockedDecompositions x z D).mp hD
          ⟨G.isEmpty_of_mem_unblockedRectangles h₁, G.isEmpty_of_mem_unblockedRectangles h₂⟩
      have hsum : ∑ _D ∈ G.unblockedDecompositions x z, (1 : ZMod 2) = 0 :=
        Finset.sum_involution (fun D hD ↦ (juxtapositionPairing hzx ⟨D, hempty D hD⟩).1)
          (fun _ _ ↦ CharTwo.add_self_eq_zero 1)
          (fun D hD _ h ↦ juxtapositionPairing_ne hzx ⟨D, hempty D hD⟩ (Subtype.ext h))
          (fun D hD ↦ (juxtapositionPairing_mem_unblockedDecompositions_iff G hzx
            ⟨D, hempty D hD⟩).mpr hD)
          (fun D hD ↦ congrArg Subtype.val
            (juxtapositionPairing_juxtapositionPairing hzx ⟨D, hempty D hD⟩))
      simpa using hsum
  exact ⟨ZMod.natCast_eq_zero_iff_even.mp hmod, hmod⟩

/-- **Weighted mod-2 cancellation**: over any commutative semiring `R` of characteristic `2`, the
weights of `G.unblockedDecompositions x z` sum to zero. -/
theorem sum_unblockedDecompositionWeight_eq_zero (R : Type*) [CommSemiring R] [CharP R 2]
    (x z : GridState n) :
    ∑ D ∈ G.unblockedDecompositions x z, G.unblockedDecompositionWeight R D = 0 := by
  rw [← G.sum_unblockedCoefficient_mul_unblockedCoefficient R x z]
  exact G.sum_unblockedCoefficient_mul_unblockedCoefficient_eq_zero R x z

/-- Every fully blocked two-step decomposition is also an unblocked two-step decomposition. -/
theorem fullyBlockedDecompositions_subset_unblockedDecompositions (x z : GridState n) :
    G.fullyBlockedDecompositions x z ⊆ G.unblockedDecompositions x z := fun D hD ↦ by
  obtain ⟨h₁, h₂⟩ := (G.mem_fullyBlockedDecompositions x z D).mp hD
  exact (G.mem_unblockedDecompositions x z D).mpr
    ⟨(G.mem_unblockedRectangles D.first).mpr
      ⟨G.isEmpty_of_mem_fullyBlockedRectangles x D.middle h₁,
       D.first.disjoint_coveredSquares_XSet_of_avoidsMarkings
         (G.avoidsMarkings_of_mem_fullyBlockedRectangles x D.middle h₁)⟩,
     (G.mem_unblockedRectangles D.second).mpr
      ⟨G.isEmpty_of_mem_fullyBlockedRectangles D.middle z h₂,
       D.second.disjoint_coveredSquares_XSet_of_avoidsMarkings
         (G.avoidsMarkings_of_mem_fullyBlockedRectangles D.middle z h₂)⟩⟩

/-- **Diagonal annulus vanishing (fully blocked)**: there are no fully blocked two-step
decompositions from a grid state `x` back to itself. -/
theorem fullyBlockedDecompositions_diagonal_eq_empty (x : GridState n) :
    G.fullyBlockedDecompositions x x = ∅ :=
  Finset.subset_empty.mp ((fullyBlockedDecompositions_subset_unblockedDecompositions G x x).trans_eq
    (unblockedDecompositions_diagonal_eq_empty G x))

/-- **Diagonal mod-2 count vanishing**: the mod-2 count of fully blocked two-step decompositions
from a grid state `x` back to itself vanishes. -/
theorem fullyBlockedCount_modTwo_diagonal (x : GridState n) :
    G.fullyBlockedDecompositionCount x x = 0 := by
  rw [G.fullyBlockedDecompositionCount_def x x, fullyBlockedDecompositions_diagonal_eq_empty G x,
    Finset.card_empty, Nat.cast_zero]

/-- **Diagonal square-zero entry**: applying the fully blocked differential twice to a generator
`Finsupp.single x 1` has zero coefficient at `x`. -/
theorem fullyBlockedDifferential_sq_diagonal_eq_zero (x : GridState n) :
    G.fullyBlockedDifferential (G.fullyBlockedDifferential (Finsupp.single x (1 : ZMod 2))) x =
      0 := by
  rw [G.fullyBlockedDifferential_sq_single_apply_eq_decompositionCount x x,
    fullyBlockedCount_modTwo_diagonal G x]

/-- **Fully blocked pair-cancellation mod-2 formula**: for every pair of grid states `x` and `z`,
`G.fullyBlockedDecompositions x z` has even cardinality and `G.fullyBlockedDecompositionCount x z`
vanishes. -/
theorem fullyBlockedDecompositions_evenCard_modTwo (x z : GridState n) :
    Even (G.fullyBlockedDecompositions x z).card ∧ G.fullyBlockedDecompositionCount x z = 0 :=
  ⟨(G.fullyBlockedDecompositionCount_eq_zero_iff_even x z).mp
    (G.fullyBlockedDecompositionCount_eq_zero x z), G.fullyBlockedDecompositionCount_eq_zero x z⟩

end ModTwoCancellation

/-! ### Graded Grid Euler Characteristic, Stabilization, and Alexander Specialization -/

section EulerAlexanderBridge

open TauCeti.OddComponentGridDiagram

/-- The compressed Alexander Euler characteristic of an odd-component grid diagram `G` in the
integer Alexander variable `t = T`, defined by summing `G.alexanderHomologyEulerChar a • T a` over
occupied Alexander degrees `a ∈ G.alexanderSupport`. -/
def gridAlexanderLaurent {n : ℕ} (G : OddComponentGridDiagram n) : ℤ[T;T⁻¹] :=
  ∑ a ∈ G.alexanderSupport, G.alexanderHomologyEulerChar a • T a

/-- Definitional unfolding of `gridAlexanderLaurent`. -/
theorem gridAlexanderLaurent_def {n : ℕ} (G : OddComponentGridDiagram n) :
    gridAlexanderLaurent G =
      ∑ a ∈ G.alexanderSupport, G.alexanderHomologyEulerChar a • T a := (rfl)

/-- In any unoccupied Alexander degree, the coefficient of `gridAlexanderLaurent G` vanishes. -/
theorem coeff_gridAlexanderLaurent_of_notMem {n : ℕ} (G : OddComponentGridDiagram n)
    {a : ℤ} (ha : a ∉ G.alexanderSupport) : (gridAlexanderLaurent G).coeff a = 0 := by
  rw [gridAlexanderLaurent_def]
  simp only [AddMonoidAlgebra.coeff_sum, Finset.sum_apply', AddMonoidAlgebra.coeff_smul_apply,
    T_apply, smul_eq_mul]
  exact Finset.sum_eq_zero fun b hb ↦ by simp [show b ≠ a from fun h ↦ ha (h ▸ hb)]

/-- The degree-`a` Laurent coefficient of `gridAlexanderLaurent G` is
`G.alexanderHomologyEulerChar a`. -/
@[simp]
theorem coeff_gridAlexanderLaurent {n : ℕ} (G : OddComponentGridDiagram n) (a : ℤ) :
    (gridAlexanderLaurent G).coeff a = G.alexanderHomologyEulerChar a := by
  by_cases ha : a ∈ G.alexanderSupport
  · rw [gridAlexanderLaurent_def]
    simp only [AddMonoidAlgebra.coeff_sum, Finset.sum_apply', AddMonoidAlgebra.coeff_smul_apply,
      T_apply, smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem a ha fun b _ hba ↦ by simp [hba]]; simp
  · rw [coeff_gridAlexanderLaurent_of_notMem G ha,
    G.alexanderHomologyEulerChar_eq_zero_of_notMem ha]

/-- Expansion of `G.gradedHomologyEulerChar` over `G.alexanderSupport` with homology Euler
characteristics as coefficients. -/
theorem gradedHomologyEulerChar_eq_sum_alexanderSupport {n : ℕ} (G : OddComponentGridDiagram n) :
    G.gradedHomologyEulerChar =
      ∑ a ∈ G.alexanderSupport, G.alexanderHomologyEulerChar a • T (2 * a) := by
  rw [G.gradedHomologyEulerChar_eq_gradedEulerChar,
    G.gradedEulerChar_eq_sum_alexanderSupport (ZMod 2)]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [G.alexanderHomologyEulerChar_eq_alexanderEulerChar]

/-- Doubling exponents via `AddMonoidHom.mulRight 2` sends `gridAlexanderLaurent G` to
`G.gradedHomologyEulerChar`. -/
theorem mapDomainAlgHom_mulRight_two_gridAlexanderLaurent {n : ℕ} (G : OddComponentGridDiagram n) :
    AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight 2) (gridAlexanderLaurent G) =
      G.gradedHomologyEulerChar := by
  rw [gridAlexanderLaurent_def, gradedHomologyEulerChar_eq_sum_alexanderSupport G, map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [map_smul, LaurentPolynomial.mapDomainAlgHom_mulRight_T, mul_comm a 2]

/-- Evaluating `gridAlexanderLaurent G` at `genericUnit ℤ ^ 2` recovers
`G.gradedHomologyEulerChar`. -/
@[simp]
theorem eval₂_sq_gridAlexanderLaurent {n : ℕ} (G : OddComponentGridDiagram n) :
    LaurentPolynomial.eval₂ LaurentPolynomial.C (genericUnit ℤ ^ 2) (gridAlexanderLaurent G) =
      G.gradedHomologyEulerChar := by
  rw [gridAlexanderLaurent_def, gradedHomologyEulerChar_eq_sum_alexanderSupport G, map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [map_zsmul, LaurentPolynomial.eval₂_T, ← zpow_natCast, ← zpow_mul, genericUnit_zpow_val,
      Nat.cast_ofNat]

/-- The `(2 * a)`-th Laurent coefficient of `G.gradedHomologyEulerChar` equals
`G.alexanderHomologyEulerChar a`. -/
theorem coeff_gradedHomologyEulerChar_two_mul {n : ℕ} (G : OddComponentGridDiagram n) (a : ℤ) :
    G.gradedHomologyEulerChar.coeff (2 * a) = G.alexanderHomologyEulerChar a := by
  rw [G.gradedHomologyEulerChar_eq_gradedEulerChar, G.coeff_gradedEulerChar_two_mul (ZMod 2) a,
    G.alexanderHomologyEulerChar_eq_alexanderEulerChar]

/-- Every odd-degree Laurent coefficient of `G.gradedHomologyEulerChar` vanishes. -/
theorem coeff_gradedHomologyEulerChar_of_odd {n : ℕ} (G : OddComponentGridDiagram n)
    {k : ℤ} (hk : Odd k) : G.gradedHomologyEulerChar.coeff k = 0 := by
  rw [G.gradedHomologyEulerChar_eq_gradedEulerChar]
  exact G.coeff_gradedEulerChar_of_odd (ZMod 2) hk

/-! #### Chain-Complex Homology vs. Bigraded Homology Piece Comparison -/

private def gradedComplexPieceEquiv {n : ℕ}
    (G : OddComponentGridDiagram n) (a k : ℤ) :
    ((G.gradedFullyBlockedComplex a).X k : Type _) ≃ₗ[ZMod 2]
      G.BigradedChainPiece (ZMod 2) (k, a) :=
  (eqToIso (G.gradedFullyBlockedComplex_X a k)).toLinearEquiv

private theorem gradedComplexPieceEquiv_d_add_one {n : ℕ}
    (G : OddComponentGridDiagram n) (a m : ℤ)
    (x : (G.gradedFullyBlockedComplex a).X (m + 1)) :
    gradedComplexPieceEquiv G a m (((G.gradedFullyBlockedComplex a).d (m + 1) m).hom x) =
      G.gradedFullyBlockedDifferential a m (gradedComplexPieceEquiv G a (m + 1) x) := by
  simp only [gradedComplexPieceEquiv]
  rw [Iso.toLinearEquiv_apply, Iso.toLinearEquiv_apply, eqToIso.hom, eqToIso.hom,
    ← ModuleCat.comp_apply, G.gradedFullyBlockedComplex_d, Category.assoc, Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id, ModuleCat.comp_apply]
  rfl

private theorem gradedComplexPieceEquiv_d_sub_one {n : ℕ}
    (G : OddComponentGridDiagram n) (a m : ℤ)
    (x : (G.gradedFullyBlockedComplex a).X m) :
    gradedComplexPieceEquiv G a (m - 1) (((G.gradedFullyBlockedComplex a).d m (m - 1)).hom x) =
      G.gradedFullyBlockedDifferential a (m - 1)
        ((eqToIso (congrArg (fun k : ℤ ↦ ModuleCat.of (ZMod 2)
          (G.BigradedChainPiece (ZMod 2) (k, a))) (sub_add_cancel m 1).symm)).toLinearEquiv
          (gradedComplexPieceEquiv G a m x)) := by
  have hd : ∀ (k : ℤ) (hk : (m - 1) + 1 = k) (y : (G.gradedFullyBlockedComplex a).X k),
      gradedComplexPieceEquiv G a (m - 1) (((G.gradedFullyBlockedComplex a).d k (m - 1)).hom y) =
        G.gradedFullyBlockedDifferential a (m - 1)
          ((eqToIso (congrArg (fun j : ℤ ↦ ModuleCat.of (ZMod 2)
            (G.BigradedChainPiece (ZMod 2) (j, a))) hk.symm)).toLinearEquiv
            (gradedComplexPieceEquiv G a k y)) := by
    rintro k rfl y; exact gradedComplexPieceEquiv_d_add_one G a (m - 1) y
  exact hd m (sub_add_cancel m 1) x

private theorem bigradedChainInclusion_sub_add_cancel {n : ℕ}
    (G : OddComponentGridDiagram n) (a m : ℤ)
    (c : G.BigradedChainPiece (ZMod 2) (m, a)) :
    G.bigradedChainInclusion (ZMod 2) ((m - 1) + 1, a)
        ((eqToIso (congrArg (fun k : ℤ ↦ ModuleCat.of (ZMod 2)
          (G.BigradedChainPiece (ZMod 2) (k, a))) (sub_add_cancel m 1).symm)).toLinearEquiv c) =
      G.bigradedChainInclusion (ZMod 2) (m, a) c := by
  have hgen : ∀ (k : ℤ) (hk : (m - 1) + 1 = k) (d : G.BigradedChainPiece (ZMod 2) (k, a)),
      G.bigradedChainInclusion (ZMod 2) ((m - 1) + 1, a)
          ((eqToIso (congrArg (fun j : ℤ ↦ ModuleCat.of (ZMod 2)
            (G.BigradedChainPiece (ZMod 2) (j, a))) hk.symm)).toLinearEquiv d) =
        G.bigradedChainInclusion (ZMod 2) (k, a) d := by
    rintro k rfl d; rfl
  exact hgen m (sub_add_cancel m 1) c

private theorem mem_ker_gradedComplex_d_iff {n : ℕ}
    (G : OddComponentGridDiagram n) (a m : ℤ)
    (x : (G.gradedFullyBlockedComplex a).X m) :
    x ∈ LinearMap.ker ((G.gradedFullyBlockedComplex a).d m (m - 1)).hom ↔
      G.bigradedChainInclusion (ZMod 2) (m, a) (gradedComplexPieceEquiv G a m x) ∈
        G.1.fullyBlockedCycles := by
  rw [LinearMap.mem_ker, G.1.mem_fullyBlockedCycles]
  have hstep :
      G.1.fullyBlockedDifferential
          (G.bigradedChainInclusion (ZMod 2) (m, a) (gradedComplexPieceEquiv G a m x)) =
        G.bigradedChainInclusion (ZMod 2) (m - 1, a)
          (gradedComplexPieceEquiv G a (m - 1)
            (((G.gradedFullyBlockedComplex a).d m (m - 1)).hom x)) := by
    rw [gradedComplexPieceEquiv_d_sub_one, G.bigradedChainInclusion_gradedFullyBlockedDifferential,
      bigradedChainInclusion_sub_add_cancel]
  rw [hstep]
  exact ⟨fun hx ↦ by rw [hx, map_zero, map_zero], fun hx ↦
    (gradedComplexPieceEquiv G a (m - 1)).injective <|
      G.bigradedChainInclusion_injective (ZMod 2) (m - 1, a) (by rw [map_zero, map_zero, hx])⟩

private theorem mem_range_gradedComplex_d_iff {n : ℕ}
    (G : OddComponentGridDiagram n) (a m : ℤ)
    (x : (G.gradedFullyBlockedComplex a).X m) :
    x ∈ LinearMap.range ((G.gradedFullyBlockedComplex a).d (m + 1) m).hom ↔
      G.bigradedChainInclusion (ZMod 2) (m, a) (gradedComplexPieceEquiv G a m x) ∈
        G.1.fullyBlockedBoundaries := by
  rw [LinearMap.mem_range, G.1.mem_fullyBlockedBoundaries]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨G.bigradedChainInclusion (ZMod 2) (m + 1, a) (gradedComplexPieceEquiv G a (m + 1) w),
      ?_⟩
    rw [← G.bigradedChainInclusion_gradedFullyBlockedDifferential,
      ← gradedComplexPieceEquiv_d_add_one, hw]
  · rintro ⟨w, hw⟩
    refine ⟨(gradedComplexPieceEquiv G a (m + 1)).symm
      (G.bigradedChainProjection (ZMod 2) (m + 1, a) w), ?_⟩
    apply (gradedComplexPieceEquiv G a m).injective
    rw [gradedComplexPieceEquiv_d_add_one, LinearEquiv.apply_symm_apply]
    apply G.bigradedChainInclusion_injective (ZMod 2) (m, a)
    rw [G.bigradedChainInclusion_gradedFullyBlockedDifferential]
    have hcomm := G.fullyBlockedDifferential_bigradedChainInclusion_bigradedChainProjection
      (m + 1, a) w
    have hsub : ((m + 1, a) : ℤ × ℤ) - (1, 0) = (m, a) := by ext <;> simp
    rw [hsub, hw, G.bigradedChainProjection_bigradedChainInclusion] at hcomm
    exact hcomm

private def gradedComplexHomologyEquivPiece {n : ℕ}
    (G : OddComponentGridDiagram n) (a m : ℤ) :
    ((G.gradedFullyBlockedComplex a).homology m : Type _) ≃ₗ[ZMod 2]
      G.bigradedFullyBlockedHomologyPiece (m, a) := by
  let K := G.gradedFullyBlockedComplex a
  let hm : (ComplexShape.down ℤ).next m = m - 1 := by simp
  let hp : (ComplexShape.down ℤ).prev m = m + 1 := by simp
  let f₁ : LinearMap.ker (K.d m (m - 1)).hom →ₗ[ZMod 2] (K.homology m : Type _) :=
    K.moduleCatKerHomologyClass hm
  let incl : LinearMap.ker (K.d m (m - 1)).hom →ₗ[ZMod 2] G.1.fullyBlockedCycles :=
    { toFun := fun x ↦
        ⟨G.bigradedChainInclusion (ZMod 2) (m, a) (gradedComplexPieceEquiv G a m x.1),
          (mem_ker_gradedComplex_d_iff G a m x.1).mp x.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  let f₂ : LinearMap.ker (K.d m (m - 1)).hom →ₗ[ZMod 2]
      G.bigradedFullyBlockedHomologyPiece (m, a) :=
    (G.1.fullyBlockedBoundariesInCycles.mkQ.comp incl).codRestrict _ fun x ↦
      G.mem_bigradedFullyBlockedHomologyPiece_iff_exists.mpr ⟨incl x, ⟨_, rfl⟩, rfl⟩
  have hf₂ : Function.Surjective f₂ := by
    rintro ⟨y, hy⟩
    obtain ⟨z, ⟨c, hc⟩, rfl⟩ := G.mem_bigradedFullyBlockedHomologyPiece_iff_exists.mp hy
    let x := (gradedComplexPieceEquiv G a m).symm c
    have hx_eq : gradedComplexPieceEquiv G a m x = c :=
      (gradedComplexPieceEquiv G a m).apply_symm_apply c
    have hker : x ∈ LinearMap.ker (K.d m (m - 1)).hom :=
      (mem_ker_gradedComplex_d_iff G a m x).mpr (by rw [hx_eq, hc]; exact z.2)
    refine ⟨⟨x, hker⟩, Subtype.ext ?_⟩
    change Submodule.Quotient.mk (incl ⟨x, hker⟩) = Submodule.Quotient.mk z
    exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp [incl, hx_eq, hc]))
  have hker : LinearMap.ker f₁ = LinearMap.ker f₂ := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero]
    change K.moduleCatKerHomologyClass hm x = 0 ↔
      (Submodule.Quotient.mk (incl x) : G.1.fullyBlockedHomology) = 0
    rw [K.moduleCatKerHomologyClass_eq_moduleCatHomologyClass hm,
      K.moduleCatHomologyClass_eq_zero_iff hm (Submodule.subtype _) (fun z ↦ z.2) hp x,
      G.1.fullyBlockedHomology_mk_eq_zero_iff]
    exact (by simp [LinearMap.mem_range] :
      (∃ y : K.X (m + 1), (K.d (m + 1) m).hom y = x.1) ↔
        x.1 ∈ LinearMap.range (K.d (m + 1) m).hom).trans (mem_range_gradedComplex_d_iff G a m x.1)
  have hf₁ := K.moduleCatKerHomologyClass_surjective hm
  exact (LinearMap.quotKerEquivOfSurjective f₁ hf₁).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (LinearMap.quotKerEquivOfSurjective f₂ hf₂))

private theorem finrank_gradedComplex_homology_eq {n : ℕ}
    (G : OddComponentGridDiagram n) (a m : ℤ) :
    Module.finrank (ZMod 2) ((G.gradedFullyBlockedComplex a).homology m) =
      Module.finrank (ZMod 2) (G.bigradedFullyBlockedHomologyPiece (m, a)) :=
  (gradedComplexHomologyEquivPiece G a m).finrank_eq

/-- The `Bigraded.euler` series of `G.bigradedFullyBlockedHomologyPoincareSeries` equals
`gridAlexanderLaurent G`. -/
theorem euler_poincareSeries_eq_gridAlexanderLaurent {n : ℕ}
    (G : OddComponentGridDiagram n) :
    Bigraded.euler G.bigradedFullyBlockedHomologyPoincareSeries =
      gridAlexanderLaurent G := by
  classical
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun a ↦ ?_)
  rw [coeff_gridAlexanderLaurent, G.alexanderHomologyEulerChar_eq_finsum_finrank a,
    Bigraded.coeff_euler]
  simp_rw [finrank_gradedComplex_homology_eq G a,
    ← G.coeff_bigradedFullyBlockedHomologyPoincareSeries]
  set P := G.bigradedFullyBlockedHomologyPoincareSeries
  have hP_supp : ∀ m b : ℤ, (m, b) ∉ G.bidegreeSupport → P.coeff (m, b) = 0 := fun m b hmb ↦ by
    rw [G.coeff_bigradedFullyBlockedHomologyPoincareSeries,
      G.bigradedFullyBlockedHomologyPiece_eq_bot hmb, finrank_bot]
  have hfinsum :
      (∑ᶠ m : ℤ, (m.negOnePow : ℤ) * (P.coeff (m, a) : ℤ)) =
        ∑ m ∈ G.maslovSupport a, (m.negOnePow : ℤ) * (P.coeff (m, a) : ℤ) := by
    refine finsum_eq_sum_of_support_subset _ fun m hm ↦ ?_
    rw [Function.mem_support, ne_eq, mul_eq_zero, Int.natCast_eq_zero] at hm
    push Not at hm; by_contra hnot
    exact hm.2 (hP_supp m a fun hmem ↦ hnot <| Finset.mem_coe.mpr <|
      (G.mem_maslovSupport_iff a m).mpr ((G.mem_bidegreeSupport_iff _).mp hmem))
  have hsum_supp :
      (P.coeff.sum fun g c ↦ if g.2 = a then (g.1.negOnePow : ℤ) * (c : ℤ) else 0) =
        ∑ g ∈ G.bidegreeSupport,
          if g.2 = a then (g.1.negOnePow : ℤ) * (P.coeff g : ℤ) else 0 :=
    Finsupp.sum_of_support_subset _ (fun ⟨m, b⟩ hmb ↦ by
      by_contra hnot; exact (Finsupp.mem_support_iff.mp hmb) (hP_supp m b hnot)) _ fun _ _ ↦ by simp
  rw [hfinsum, hsum_supp, ← Finset.sum_filter]
  refine (Finset.sum_nbij' (fun m : ℤ ↦ (m, a)) (fun g : ℤ × ℤ ↦ g.1) ?_ ?_
    (fun _ _ ↦ rfl) ?_ (fun _ _ ↦ rfl)).symm
  · intro m hm
    exact Finset.mem_filter.mpr
      ⟨(G.mem_bidegreeSupport_iff (m, a)).mpr ((G.mem_maslovSupport_iff a m).mp hm), rfl⟩
  · rintro ⟨m, b⟩ hg
    obtain ⟨hg_supp, rfl : b = a⟩ := Finset.mem_filter.mp hg
    exact (G.mem_maslovSupport_iff b m).mpr ((G.mem_bidegreeSupport_iff (m, b)).mp hg_supp)
  · rintro ⟨m, b⟩ hg
    exact Prod.ext rfl (Finset.mem_filter.mp hg).2.symm

/-- **Graded grid homology Euler characteristic via bigraded Poincaré series**:
`G.gradedHomologyEulerChar` equals the exponent-doubled `Bigraded.euler` of
`G.bigradedFullyBlockedHomologyPoincareSeries`. -/
theorem gradedHomologyEulerChar_eq_euler_poincareSeries {n : ℕ}
    (G : OddComponentGridDiagram n) :
    G.gradedHomologyEulerChar =
      AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight 2)
        (Bigraded.euler G.bigradedFullyBlockedHomologyPoincareSeries) := by
  rw [euler_poincareSeries_eq_gridAlexanderLaurent,
    mapDomainAlgHom_mulRight_two_gridAlexanderLaurent]

/-- Ring-homomorphism `nsmulAddMonoidHom 2` form of
`gradedHomologyEulerChar_eq_euler_poincareSeries`. -/
theorem gradedHomologyEulerChar_eq_mapDomainRingHom_euler_poincareSeries {n : ℕ}
    (G : OddComponentGridDiagram n) :
    G.gradedHomologyEulerChar =
      AddMonoidAlgebra.mapDomainRingHom ℤ (nsmulAddMonoidHom 2 : ℤ →+ ℤ)
        (Bigraded.euler G.bigradedFullyBlockedHomologyPoincareSeries) := by
  rw [gradedHomologyEulerChar_eq_euler_poincareSeries, AddMonoidAlgebra.mapDomainAlgHom_apply,
    AddMonoidAlgebra.mapDomainRingHom_apply]
  congr 1; ext a; simp [mul_comm]

/-- Square-unit `eval₂` form of `gradedHomologyEulerChar_eq_euler_poincareSeries`. -/
theorem gradedHomologyEulerChar_eq_eval₂_sq_euler_poincareSeries {n : ℕ}
    (G : OddComponentGridDiagram n) :
    G.gradedHomologyEulerChar =
      LaurentPolynomial.eval₂ LaurentPolynomial.C (genericUnit ℤ ^ 2)
        (Bigraded.euler G.bigradedFullyBlockedHomologyPoincareSeries) := by
  rw [euler_poincareSeries_eq_gridAlexanderLaurent, eval₂_sq_gridAlexanderLaurent]

/-- Elementary `X`-stabilization multiplies `gridAlexanderLaurent` by `1 - T (-1)`. -/
theorem gridAlexanderLaurent_stabilizeX {n : ℕ}
    (G : OddComponentGridDiagram n) (s : Fin n) :
    gridAlexanderLaurent (G.stabilizeX s) = (1 - T (-1)) * gridAlexanderLaurent G := by
  rw [← euler_poincareSeries_eq_gridAlexanderLaurent,
    ← euler_poincareSeries_eq_gridAlexanderLaurent,
    G.bigradedFullyBlockedHomologyPoincareSeries_stabilizeX s,
    ← pow_one Bigraded.W, Bigraded.euler_mul_W_pow, pow_one, mul_comm]

/-- **Elementary `X`-stabilization factorization**: `(G.stabilizeX s).gradedHomologyEulerChar`
equals `(1 - T (-2)) * G.gradedHomologyEulerChar`. -/
theorem gradedHomologyEulerChar_stabilizeX {n : ℕ}
    (G : OddComponentGridDiagram n) (s : Fin n) :
    (G.stabilizeX s).gradedHomologyEulerChar = (1 - T (-2)) * G.gradedHomologyEulerChar := by
  rw [← mapDomainAlgHom_mulRight_two_gridAlexanderLaurent,
    ← mapDomainAlgHom_mulRight_two_gridAlexanderLaurent,
    gridAlexanderLaurent_stabilizeX, map_mul, map_sub, map_one,
    LaurentPolynomial.mapDomainAlgHom_mulRight_T]
  norm_num

/-- **Column-commutation invariance (explicit data)**: swapping adjacent non-interleaving columns
preserves `G.gradedHomologyEulerChar`. -/
theorem gradedHomologyEulerChar_swapColumns {n : ℕ}
    (G : OddComponentGridDiagram n) (C : GridDiagram.ColumnCommutationData G.1) :
    (G.swapColumns C).gradedHomologyEulerChar = G.gradedHomologyEulerChar := by
  rw [gradedHomologyEulerChar_eq_euler_poincareSeries,
    gradedHomologyEulerChar_eq_euler_poincareSeries,
    G.bigradedFullyBlockedHomologyPoincareSeries_swapColumns C]

/-- **Column-commutation invariance**: odd-component grid diagrams related by an elementary
column commutation have equal `gradedHomologyEulerChar`. -/
theorem gradedHomologyEulerChar_eq_of_isColumnCommutation {n : ℕ}
    {G G' : OddComponentGridDiagram n} (h : GridDiagram.IsColumnCommutation G.1 G'.1) :
    G.gradedHomologyEulerChar = G'.gradedHomologyEulerChar := by
  rw [gradedHomologyEulerChar_eq_euler_poincareSeries,
    gradedHomologyEulerChar_eq_euler_poincareSeries,
    OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_eq_of_isColumnCommutation h]

/-- **Universal Alexander polynomial specialization**: for any odd-component grid diagram `G`,
any commutative ring `R`, and any unit `s : Rˣ`, specializing `G.gradedHomologyEulerChar` at
`s` equals specializing `gridAlexanderLaurent G` at `s ^ 2`. -/
theorem gridEulerChar_alexanderPoly_specialization {n : ℕ}
    (G : OddComponentGridDiagram n) {R : Type*} [CommRing R] (s : Rˣ) :
    LaurentPolynomial.eval₂ (Int.castRingHom R) s G.gradedHomologyEulerChar =
      LaurentPolynomial.eval₂ (Int.castRingHom R) (s ^ 2) (gridAlexanderLaurent G) := by
  rw [gradedHomologyEulerChar_eq_sum_alexanderSupport G, gridAlexanderLaurent_def,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_zsmul, map_zsmul, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T,
    ← zpow_natCast, ← zpow_mul, Nat.cast_ofNat]

/-- For any odd-component grid diagram `G` of size `n ≥ 2` and any commutative ring `R`,
specializing `gridAlexanderLaurent G` at `s = 1` vanishes. -/
theorem gridAlexanderLaurent_eval₂_one_eq_zero {n : ℕ}
    (G : OddComponentGridDiagram n) (hn : 2 ≤ n) {R : Type*} [CommRing R] :
    LaurentPolynomial.eval₂ (Int.castRingHom R) (1 : Rˣ) (gridAlexanderLaurent G) = 0 := by
  rw [gridAlexanderLaurent_def, map_sum]
  have hsum : ∑ a ∈ G.alexanderSupport,
      LaurentPolynomial.eval₂ (Int.castRingHom R) (1 : Rˣ)
        (G.alexanderHomologyEulerChar a • T a) =
      Int.castRingHom R (∑ a ∈ G.alexanderSupport, G.alexanderHomologyEulerChar a) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [map_zsmul, LaurentPolynomial.eval₂_T, one_zpow, Units.val_one, zsmul_one, eq_intCast]
  have hzero : ∑ a ∈ G.alexanderSupport, G.alexanderHomologyEulerChar a = 0 := by
    simp_rw [G.alexanderHomologyEulerChar_eq_alexanderEulerChar]
    exact G.sum_alexanderEulerChar_eq_zero (ZMod 2) hn
  rw [hsum, hzero, map_zero]

/-- For any odd-component grid diagram `G` of size `n ≥ 2` and any commutative ring `R`,
specializing `G.gradedHomologyEulerChar` at `s = 1` vanishes. -/
theorem gridEulerChar_eval₂_one_eq_zero {n : ℕ}
    (G : OddComponentGridDiagram n) (hn : 2 ≤ n) {R : Type*} [CommRing R] :
    LaurentPolynomial.eval₂ (Int.castRingHom R) (1 : Rˣ) G.gradedHomologyEulerChar = 0 := by
  rw [gridEulerChar_alexanderPoly_specialization G (1 : Rˣ), one_pow]
  exact gridAlexanderLaurent_eval₂_one_eq_zero G hn

private theorem mapDomainAlgHom_mulRight_two_injective :
    Function.Injective
      (AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight (2 : ℤ))) := by
  intro p q hpq
  have hpq' : AddMonoidAlgebra.mapDomain (⇑(AddMonoidHom.mulRight (2 : ℤ))) p =
      AddMonoidAlgebra.mapDomain (⇑(AddMonoidHom.mulRight (2 : ℤ))) q := by
    simpa [AddMonoidAlgebra.mapDomainAlgHom_apply] using hpq
  exact AddMonoidAlgebra.mapDomain_injective (f := (⇑(AddMonoidHom.mulRight (2 : ℤ))))
    (fun a b hab ↦ by simp only [AddMonoidHom.mulRight_apply] at hab; omega) hpq'

private theorem gridEulerChar_bridge_of_graded {n k : ℕ} (G : OddComponentGridDiagram n)
    (P : ℤ[T;T⁻¹])
    (h1 : G.gradedHomologyEulerChar =
      (1 - T (-2)) ^ k * AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight 2) P) :
    G.gradedHomologyEulerChar =
        (1 - T (-2)) ^ k * AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight 2) P ∧
      gridAlexanderLaurent G = (1 - T (-1)) ^ k * P := by
  refine ⟨h1, mapDomainAlgHom_mulRight_two_injective ?_⟩
  rw [mapDomainAlgHom_mulRight_two_gridAlexanderLaurent, h1, map_mul, map_pow, map_sub, map_one,
    LaurentPolynomial.mapDomainAlgHom_mulRight_T]
  norm_num

/-- **Trefoil Seifert–Alexander stabilization bridge**: connects the graded grid homology Euler
characteristic and compressed Alexander Laurent polynomial of the `5 × 5` trefoil grid
`GridDiagram.torusLink 1 2` to `TauCeti.KnotTheory.alexander trefoilSeifertMatrix`. -/
theorem gridEulerChar_trefoil_alexander_bridge :
    (GridDiagram.isKnot_torusLink_one_two.toOddComponentGridDiagram).gradedHomologyEulerChar =
        (1 - T (-2)) ^ 4 *
          AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight 2)
            (TauCeti.KnotTheory.alexander TauCeti.KnotTheory.trefoilSeifertMatrix) ∧
      gridAlexanderLaurent (GridDiagram.isKnot_torusLink_one_two.toOddComponentGridDiagram) =
        (1 - T (-1)) ^ 4 *
          TauCeti.KnotTheory.alexander TauCeti.KnotTheory.trefoilSeifertMatrix := by
  refine gridEulerChar_bridge_of_graded _ _ ?_
  rw [OddComponentGridDiagram.gradedHomologyEulerChar_torusLink_one_two,
    TauCeti.KnotTheory.alexander_trefoilSeifertMatrix, map_add, map_sub, map_one,
    LaurentPolynomial.mapDomainAlgHom_mulRight_T, LaurentPolynomial.mapDomainAlgHom_mulRight_T]
  norm_num

/-- **Figure-eight Seifert–Alexander stabilization bridge**: connects the graded grid homology
Euler characteristic and compressed Alexander Laurent polynomial of the `6 × 6` figure-eight grid
`GridDiagram.figureEight` to `TauCeti.KnotTheory.alexander figureEightSeifertMatrix`. -/
theorem gridEulerChar_figureEight_alexander_bridge :
    (GridDiagram.isKnot_figureEight.toOddComponentGridDiagram).gradedHomologyEulerChar =
        (1 - T (-2)) ^ 5 *
          AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight 2)
            (TauCeti.KnotTheory.alexander TauCeti.KnotTheory.figureEightSeifertMatrix) ∧
      gridAlexanderLaurent (GridDiagram.isKnot_figureEight.toOddComponentGridDiagram) =
        (1 - T (-1)) ^ 5 *
          TauCeti.KnotTheory.alexander TauCeti.KnotTheory.figureEightSeifertMatrix := by
  refine gridEulerChar_bridge_of_graded _ _ ?_
  rw [OddComponentGridDiagram.gradedHomologyEulerChar_figureEight,
    TauCeti.KnotTheory.alexander_figureEightSeifertMatrix, map_sub, map_add, map_neg, map_ofNat,
    LaurentPolynomial.mapDomainAlgHom_mulRight_T, LaurentPolynomial.mapDomainAlgHom_mulRight_T]
  norm_num

/-- **Unknot Seifert–Alexander stabilization bridge**: connects the graded grid homology Euler
characteristic and compressed Alexander Laurent polynomial of the `(m + 2) × (m + 2)` standard
unknot grid `GridDiagram.unknot m` to `TauCeti.KnotTheory.alexander` of the empty `0 × 0` Seifert
matrix. -/
theorem gridEulerChar_unknot_stabilization_bridge (m : ℕ) :
    (GridDiagram.isKnot_unknot m).toOddComponentGridDiagram.gradedHomologyEulerChar =
        (1 - T (-2)) ^ (m + 1) *
          AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight 2)
            (TauCeti.KnotTheory.alexander (Matrix.of ![] : Matrix (Fin 0) (Fin 0) ℤ)) ∧
      gridAlexanderLaurent (GridDiagram.isKnot_unknot m).toOddComponentGridDiagram =
        (1 - T (-1)) ^ (m + 1) *
          TauCeti.KnotTheory.alexander (Matrix.of ![] : Matrix (Fin 0) (Fin 0) ℤ) := by
  have h2 :
      gridAlexanderLaurent (GridDiagram.isKnot_unknot m).toOddComponentGridDiagram =
        (1 - T (-1)) ^ (m + 1) *
          TauCeti.KnotTheory.alexander (Matrix.of ![] : Matrix (Fin 0) (Fin 0) ℤ) := by
    rw [← euler_poincareSeries_eq_gridAlexanderLaurent,
      OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_unknot m,
      ← one_mul (Bigraded.W ^ (m + 1)), Bigraded.euler_mul_W_pow, map_one, one_mul,
      TauCeti.KnotTheory.alexander_of_isEmpty, mul_one]
  refine ⟨?_, h2⟩
  rw [← mapDomainAlgHom_mulRight_two_gridAlexanderLaurent, h2, map_mul, map_pow, map_sub, map_one,
    LaurentPolynomial.mapDomainAlgHom_mulRight_T]
  norm_num

end EulerAlexanderBridge

/-! ### Concrete Non-Degenerate Recut and Alexander Non-Vanishing Witnesses -/

section ConcreteWitnesses

/-- Source grid state `⟨finRotate 5⟩` on the `5 × 5` trefoil grid `GridDiagram.torusLink 1 2`. -/
def trefoilRecutSource : GridState 5 :=
  ⟨finRotate 5⟩

/-- Intermediate grid state obtained by swapping columns `0` and `1` of `trefoilRecutSource`. -/
def trefoilRecutMiddle : GridState 5 :=
  trefoilRecutSource.swapColumns 0 1

/-- Target grid state obtained by swapping columns `0` and `2` of `trefoilRecutMiddle`. -/
def trefoilRecutTarget : GridState 5 :=
  trefoilRecutMiddle.swapColumns 0 2

private def trefoilRecutFirst :
    GridRectangleBetween trefoilRecutSource trefoilRecutMiddle :=
  GridRectangleBetween.ofSwapColumns trefoilRecutSource trefoilRecutMiddle 0 1 (by decide) rfl

private def trefoilRecutSecond :
    GridRectangleBetween trefoilRecutMiddle trefoilRecutTarget :=
  GridRectangleBetween.ofSwapColumns trefoilRecutMiddle trefoilRecutTarget 0 2 (by decide) rfl

/-- Explicit two-step rectangle decomposition on `GridDiagram.torusLink 1 2` whose two empty
rectangles share initial column `0`. -/
def trefoilRecutExample :
    GridRectangleDecomposition trefoilRecutSource trefoilRecutTarget :=
  ⟨trefoilRecutMiddle, trefoilRecutFirst, trefoilRecutSecond⟩

private theorem trefoilRecutExample_first_left : trefoilRecutExample.first.left = 0 :=
  GridRectangleBetween.ofSwapColumns_left _ _ _ _ _ rfl

private theorem trefoilRecutExample_first_right : trefoilRecutExample.first.right = 1 :=
  GridRectangleBetween.ofSwapColumns_right _ _ _ _ _ rfl

private theorem trefoilRecutExample_second_left : trefoilRecutExample.second.left = 0 :=
  GridRectangleBetween.ofSwapColumns_left _ _ _ _ _ rfl

private theorem trefoilRecutExample_second_right : trefoilRecutExample.second.right = 2 :=
  GridRectangleBetween.ofSwapColumns_right _ _ _ _ _ rfl

/-- `trefoilRecutExample` has one common side column (`0`). -/
theorem trefoilRecutExample_hasOneCommonSide : trefoilRecutExample.HasOneCommonSide :=
  trefoilRecutExample.hasOneCommonSide_of_left_eq_left
    (trefoilRecutExample_first_left.trans trefoilRecutExample_second_left.symm)
    (by rw [trefoilRecutExample_first_right, trefoilRecutExample_second_right]; decide)

/-- `trefoilRecutExample` has a same-side overlap (`first.left = second.left = 0`). -/
theorem trefoilRecutExample_hasSameSideOverlap : trefoilRecutExample.HasSameSideOverlap :=
  (trefoilRecutExample.hasSameSideOverlap_iff).mpr ⟨trefoilRecutExample_hasOneCommonSide,
    Or.inl (trefoilRecutExample_first_left.trans trefoilRecutExample_second_left.symm)⟩

/-- Both constituent rectangles of `trefoilRecutExample` are empty. -/
theorem trefoilRecutExample_isEmpty :
    trefoilRecutExample.first.IsEmpty ∧ trefoilRecutExample.second.IsEmpty := by
  constructor
  · rw [GridRectangleBetween.isEmpty_iff_forall_notMem_cIoo]
    intro c hc
    rw [trefoilRecutExample_first_left, trefoilRecutExample_first_right, Grid.mem_cIoo] at hc
    fin_cases c <;> simp at hc
  · rw [GridRectangleBetween.isEmpty_iff_forall_notMem_cIoo]
    intro c hc hrow
    have hb : trefoilRecutExample.second.bottom = 2 := by
      rw [GridRectangleBetween.bottom_def, trefoilRecutExample_second_left]; decide
    have ht : trefoilRecutExample.second.top = 3 := by
      rw [GridRectangleBetween.top_def, trefoilRecutExample_second_right]; decide
    rw [trefoilRecutExample_second_left, trefoilRecutExample_second_right, Grid.mem_cIoo] at hc
    rw [hb, ht, Grid.mem_cIoo] at hrow
    have hc1 : c = 1 := by fin_cases c <;> simp_all
    subst hc1
    have hmid1 : trefoilRecutExample.middle 1 = 1 := by decide
    rw [hmid1] at hrow; revert hrow; decide

/-- Recutting `trefoilRecutExample` produces a decomposition with a mixed-side overlap. -/
theorem trefoilRecutExample_recut_hasMixedSideOverlap :
    (trefoilRecutExample.recut trefoilRecutExample_hasOneCommonSide
      trefoilRecutExample_isEmpty.1 trefoilRecutExample_isEmpty.2).HasMixedSideOverlap :=
  (hasMixedSideOverlap_recut_iff_hasSameSideOverlap trefoilRecutExample
    trefoilRecutExample_hasOneCommonSide trefoilRecutExample_isEmpty.1
    trefoilRecutExample_isEmpty.2).mpr trefoilRecutExample_hasSameSideOverlap

/-- `trefoilRecutExample` belongs to the fully blocked decompositions of
`GridDiagram.torusLink 1 2`. -/
theorem trefoilRecutExample_mem_fullyBlockedDecompositions :
    trefoilRecutExample ∈
      (GridDiagram.torusLink 1 2).fullyBlockedDecompositions
        trefoilRecutSource trefoilRecutTarget := by
  refine ((GridDiagram.torusLink 1 2).mem_fullyBlockedDecompositions
    trefoilRecutSource trefoilRecutTarget trefoilRecutExample).mpr ⟨?_, ?_⟩
  · refine ((GridDiagram.torusLink 1 2).mem_fullyBlockedRectangles _ _ _).mpr
      ⟨trefoilRecutExample_isEmpty.1, ?_⟩
    rw [GridRectangleBetween.avoidsMarkings_iff, ← GridRectangle.avoidsMarkings_iff,
      GridRectangle.avoidsMarkings_iff_forall]
    intro c hc
    rw [GridRectangle.mem_coveredColumns, GridRectangleBetween.toGridRectangle_eq,
      trefoilRecutExample_first_left, trefoilRecutExample_first_right, Grid.mem_cIco] at hc
    rw [GridRectangle.mem_coveredRows, GridRectangle.mem_coveredRows,
      GridRectangleBetween.toGridRectangle_eq, trefoilRecutExample_first_left,
      trefoilRecutExample_first_right, Grid.mem_cIco, Grid.mem_cIco,
      GridDiagram.torusLink_O_apply, GridDiagram.torusLink_X_apply,
      show (trefoilRecutSource (0 : Fin 5) : Fin 5) = 1 by decide,
      show (trefoilRecutSource (1 : Fin 5) : Fin 5) = 2 by decide]
    fin_cases c <;> revert hc <;> decide
  · refine ((GridDiagram.torusLink 1 2).mem_fullyBlockedRectangles _ _ _).mpr
      ⟨trefoilRecutExample_isEmpty.2, ?_⟩
    rw [GridRectangleBetween.avoidsMarkings_iff, ← GridRectangle.avoidsMarkings_iff,
      GridRectangle.avoidsMarkings_iff_forall]
    intro c hc
    rw [GridRectangle.mem_coveredColumns, GridRectangleBetween.toGridRectangle_eq,
      trefoilRecutExample_second_left, trefoilRecutExample_second_right, Grid.mem_cIco] at hc
    rw [GridRectangle.mem_coveredRows, GridRectangle.mem_coveredRows,
      GridRectangleBetween.toGridRectangle_eq, trefoilRecutExample_second_left,
      trefoilRecutExample_second_right, Grid.mem_cIco, Grid.mem_cIco,
      GridDiagram.torusLink_O_apply, GridDiagram.torusLink_X_apply,
      show (trefoilRecutExample.middle (0 : Fin 5) : Fin 5) = 2 by decide,
      show (trefoilRecutExample.middle (2 : Fin 5) : Fin 5) = 3 by decide]
    fin_cases c <;> revert hc <;> decide

/-- The recut of `trefoilRecutExample` also belongs to the fully blocked decompositions of
`GridDiagram.torusLink 1 2`, giving at least two paired decompositions. -/
theorem trefoilRecutExample_recut_mem_fullyBlockedDecompositions :
    trefoilRecutExample.recut trefoilRecutExample_hasOneCommonSide
      trefoilRecutExample_isEmpty.1 trefoilRecutExample_isEmpty.2 ∈
        (GridDiagram.torusLink 1 2).fullyBlockedDecompositions
          trefoilRecutSource trefoilRecutTarget :=
  (recut_mem_fullyBlockedDecompositions_iff (GridDiagram.torusLink 1 2) trefoilRecutExample
    trefoilRecutExample_hasOneCommonSide trefoilRecutExample_isEmpty.1
    trefoilRecutExample_isEmpty.2).mpr trefoilRecutExample_mem_fullyBlockedDecompositions

/-- The fully blocked decomposition set between `trefoilRecutSource` and `trefoilRecutTarget`
on `GridDiagram.torusLink 1 2` is non-empty of even cardinality at least `2`. -/
theorem two_le_card_fullyBlockedDecompositions_trefoilRecut :
    2 ≤ ((GridDiagram.torusLink 1 2).fullyBlockedDecompositions
      trefoilRecutSource trefoilRecutTarget).card :=
  Finset.one_lt_card.mpr ⟨_, trefoilRecutExample_recut_mem_fullyBlockedDecompositions,
    _, trefoilRecutExample_mem_fullyBlockedDecompositions,
    trefoilRecutExample.recut_ne trefoilRecutExample_hasOneCommonSide
      trefoilRecutExample_isEmpty.1 trefoilRecutExample_isEmpty.2⟩

/-- The unblocked decomposition set between `trefoilRecutSource` and `trefoilRecutTarget` on
`GridDiagram.torusLink 1 2` also has even cardinality at least `2`. -/
theorem two_le_card_unblockedDecompositions_trefoilRecut :
    2 ≤ ((GridDiagram.torusLink 1 2).unblockedDecompositions
      trefoilRecutSource trefoilRecutTarget).card :=
  two_le_card_fullyBlockedDecompositions_trefoilRecut.trans
    (Finset.card_le_card (fullyBlockedDecompositions_subset_unblockedDecompositions
      (GridDiagram.torusLink 1 2) trefoilRecutSource trefoilRecutTarget))

private def ratTwoUnit : ℚˣ := Units.mk 2 (1 / 2) (by norm_num) (by norm_num)

private theorem eval_ratTwoUnit_trefoil :
    LaurentPolynomial.eval₂ (Int.castRingHom ℚ) ratTwoUnit
      (gridAlexanderLaurent GridDiagram.isKnot_torusLink_one_two.toOddComponentGridDiagram) =
      3 / 32 := by
  rw [gridEulerChar_trefoil_alexander_bridge.2, TauCeti.KnotTheory.alexander_trefoilSeifertMatrix]
  simp only [map_mul, map_pow, map_sub, map_one, map_add, LaurentPolynomial.eval₂_T,
    show ((ratTwoUnit ^ (1 : ℤ) : ℚˣ) : ℚ) = 2 by norm_num [ratTwoUnit],
    show ((ratTwoUnit ^ (-1 : ℤ) : ℚˣ) : ℚ) = 1 / 2 by norm_num [ratTwoUnit]]
  norm_num

private theorem eval_ratTwoUnit_figureEight :
    LaurentPolynomial.eval₂ (Int.castRingHom ℚ) ratTwoUnit
      (gridAlexanderLaurent GridDiagram.isKnot_figureEight.toOddComponentGridDiagram) = 1 / 64 := by
  rw [gridEulerChar_figureEight_alexander_bridge.2,
    TauCeti.KnotTheory.alexander_figureEightSeifertMatrix]
  simp only [map_mul, map_pow, map_sub, map_one, map_add, map_neg, map_ofNat,
    LaurentPolynomial.eval₂_T,
    show ((ratTwoUnit ^ (1 : ℤ) : ℚˣ) : ℚ) = 2 by norm_num [ratTwoUnit],
    show ((ratTwoUnit ^ (-1 : ℤ) : ℚˣ) : ℚ) = 1 / 2 by norm_num [ratTwoUnit]]
  norm_num

/-- Non-vanishing of `gridAlexanderLaurent` on the `5 × 5` trefoil grid. -/
theorem gridAlexanderLaurent_trefoil_ne_zero :
    gridAlexanderLaurent (GridDiagram.isKnot_torusLink_one_two.toOddComponentGridDiagram) ≠ 0 := by
  intro h0
  have heval := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) ratTwoUnit) h0
  rw [eval_ratTwoUnit_trefoil, map_zero] at heval; norm_num at heval

/-- Non-vanishing of `gridAlexanderLaurent` on the `6 × 6` figure-eight grid. -/
theorem gridAlexanderLaurent_figureEight_ne_zero :
    gridAlexanderLaurent (GridDiagram.isKnot_figureEight.toOddComponentGridDiagram) ≠ 0 := by
  intro h0
  have heval := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) ratTwoUnit) h0
  rw [eval_ratTwoUnit_figureEight, map_zero] at heval; norm_num at heval

/-- The compressed Alexander Laurent invariants of the trefoil and figure-eight grids are
distinct (`3 / 32 ≠ 1 / 64` at `t = 2`). -/
theorem gridAlexanderLaurent_trefoil_ne_figureEight :
    gridAlexanderLaurent (GridDiagram.isKnot_torusLink_one_two.toOddComponentGridDiagram) ≠
      gridAlexanderLaurent (GridDiagram.isKnot_figureEight.toOddComponentGridDiagram) := by
  intro heq
  have heval := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) ratTwoUnit) heq
  rw [eval_ratTwoUnit_trefoil, eval_ratTwoUnit_figureEight] at heval; norm_num at heval

end ConcreteWitnesses

end KnotTheory.GridRecutPairingInterop
