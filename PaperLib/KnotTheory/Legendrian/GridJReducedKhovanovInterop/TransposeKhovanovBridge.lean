/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Khovanov.Reduced
public import TauCeti.KnotTheory.Grid.SmallGrid.Homology
public import TauCeti.KnotTheory.Grid.TorusLink.EulerCharacteristic
public import TauCeti.KnotTheory.PDCode.Trefoil

import PaperLib.KnotTheory.FloerHomology.TrefoilKhovanov
import PaperLib.KnotTheory.PDCode.Alternating
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.Algebra.Homology.EulerCharacteristic.Basic
import TauCeti.KnotTheory.Grid.BasicCycles
import TauCeti.KnotTheory.Grid.BlockedRectangle
import TauCeti.KnotTheory.Grid.Chain.Basic
import TauCeti.KnotTheory.Grid.CycleSymmetry
import TauCeti.KnotTheory.Grid.Differential.Symmetry
import TauCeti.KnotTheory.Grid.Grading.Chain
import TauCeti.KnotTheory.Grid.Grading.Change
import TauCeti.KnotTheory.Grid.Grading.Integer
import TauCeti.KnotTheory.Grid.Grading.MarkingCount
import TauCeti.KnotTheory.Grid.Grading.Parity
import TauCeti.KnotTheory.Grid.Gradings
import TauCeti.KnotTheory.Grid.Homology.Basic
import TauCeti.KnotTheory.Grid.Homology.Symmetry
import TauCeti.KnotTheory.Grid.JFunction.Basic
import TauCeti.KnotTheory.Grid.JFunction.Center
import TauCeti.KnotTheory.Grid.JFunction.Count
import TauCeti.KnotTheory.Grid.JFunction.Diagonal
import TauCeti.KnotTheory.Grid.Rectangle.Swap
import TauCeti.KnotTheory.Khovanov.EulerCharacteristic
import TauCeti.KnotTheory.Khovanov.Unlink
import TauCeti.KnotTheory.PDCode.Jones.Basic
import TauCeti.KnotTheory.PDCode.Planar

/-!
# Grid `J`-Function, Diagonal Transpose Duality, and Reduced Khovanov–Jones Bridge

This module develops four interconnected bridges between toroidal grid homology, the grid
`J`-function, and reduced Khovanov cohomology (in particular in characteristic `2`), proved
entirely under standard Lean axioms:

1. **Diagonal transpose duality on `GridChain` and fully blocked homology**:
   the chain-level involution `GridChain.transposeEquiv` intertwines `G.fullyBlockedDifferential`
   with `G.transpose.fullyBlockedDifferential`, preserves cycles and boundaries, induces the
   involutive linear equivalence `fullyBlockedHomologyTransposeEquiv` preserving dimension, and
   identifies the bigraded Poincaré series `bigradedFullyBlockedHomologyPoincareSeries_transpose`.
2. **`JNumMixed` symmetry, monotonicity, duality, and general rectangle-increment formulas**:
   connects `TauCeti.GridPoint.IsSouthWest`, `TauCeti.GridPoint.ICount`, `TauCeti.GridPoint.I`,
   and `TauCeti.GridPoint.JNumMixed`, establishes diagonal reflection invariance, commutativity,
   monotonicity, and diagonal pairing identities, and proves the four-corner rectangle-increment
   formulas `gridRectangle_jNumMixed_sub_eq` and `gridRectangle_jMixed_sub_eq` for an arbitrary
   decidable relation `r`, specializing to `JNum`, `JNumCenter`, and the Alexander grading
   increment `G.alexander x - G.alexander y`.
3. **Shumakovitch `ν`-acyclicity mod `2`, exact triangle splitting, and reduced Khovanov–Jones Euler
   characteristic**:
   connects `TauCeti.Khovanov.circleShumakovitchNu`, `TauCeti.PDCode.resolutionCubeNu`,
   `TauCeti.OrientedPDCode.reducedKhovanovHomology`, and
   `TauCeti.OrientedPDCode.reducedKhovanovQuotientHomologyIso`, proves `ker ν = range ν` on circle
   tensors with a chosen circle and exactness of the `ν`-sequences on the Khovanov complex and
   Khovanov cohomology for `(2 : R) = 0`, proves the exact-triangle splitting theorem
   `shumakovitchNu_exactTriangle_splitting` together with the quotient-model isomorphism
   `shumakovitchNuQuotientSplittingIso` and field-dimension splitting
   `shumakovitchNu_finrank_splitting`, and packages the Jones-polynomial categorification and
   quotient Euler characteristic agreement in `reducedKhovanov_gradedEulerChar_jones`.
4. **Explicit unknot and trefoil bigraded grid–Khovanov comparisons**:
   gives the non-vacuity and bigraded comparison witness `twoByTwoUnknot_gridKhovanov_witness`
   relating `GridDiagram.twoByTwo` to `OrientedPDCode.unknot o`, defines `rightHandedTrefoilMark`
   on `rightHandedTrefoilPDCode`, evaluates `reducedKhovanovEulerChar_rightHandedTrefoil`,
   separates the right-handed trefoil from the unknot via
   `reducedKhovanovEulerChar_rightHandedTrefoil_ne_unknot`, and compares the size-`5` trefoil grid
   `GridDiagram.torusLink 1 2` with `rightHandedTrefoilPDCode` in
   `trefoil_grid_reducedKhovanov_comparison`.

## References

* M. Khovanov, *Patterns in knot cohomology I*, Experiment. Math. 12 (2003), 365–374.
* A. N. Shumakovitch, *Torsion of Khovanov homology*, Fund. Math. 225 (2014), 343–364.
* P. Ozsváth, A. Stipsicz, and Z. Szabó, *Grid Homology for Knots and Links*, Mathematical
  Surveys and Monographs 208, AMS, 2015.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits LaurentPolynomial TauCeti

namespace KnotTheory.GridXHomotopyKhovanovInterop

universe u

/-! ### 1. Diagonal transpose duality on `GridChain` and fully blocked homology -/

section TransposeDuality

/-- Reflecting a grid chain twice across the main diagonal returns the original chain. -/
@[scoped simp]
theorem gridChain_transposeEquiv_involutive_simp {R : Type*} [Semiring R] {n : ℕ}
    (c : GridChain R n) :
    GridChain.transposeEquiv R n (GridChain.transposeEquiv R n c) = c := by
  have hsymm : (GridChain.transposeEquiv R n).symm c = GridChain.transposeEquiv R n c := by
    rw [GridChain.transposeEquiv_symm]
  rw [← hsymm, LinearEquiv.apply_symm_apply]

/-- As an endomorphism of `GridChain R n`, `GridChain.transposeEquiv R n` squares to the identity.
-/
theorem gridChain_transposeEquiv_comp_self {R : Type*} [Semiring R] {n : ℕ} :
    (GridChain.transposeEquiv R n).toLinearMap.comp
        (GridChain.transposeEquiv R n).toLinearMap =
      LinearMap.id :=
  LinearMap.ext gridChain_transposeEquiv_involutive_simp

/-- The diagonal chain involution intertwines the generator row of the fully blocked differential
with that of the transposed grid diagram. -/
theorem gridChain_transposeEquiv_fullyBlockedDiffOnGenerator {n : ℕ} (G : GridDiagram n)
    (x : GridState n) :
    GridChain.transposeEquiv (ZMod 2) n (G.fullyBlockedDifferentialOnGenerator x) =
      G.transpose.fullyBlockedDifferentialOnGenerator x.transpose :=
  (G.fullyBlockedDifferentialOnGenerator_transpose x).symm

/-- Diagonal transposition preserves the mod-`2` count of fully blocked empty rectangles between
grid states. -/
theorem gridDiagram_fullyBlockedRectangleCount_transpose {n : ℕ} (G : GridDiagram n)
    (x y : GridState n) :
    G.transpose.fullyBlockedRectangleCount x.transpose y.transpose =
      G.fullyBlockedRectangleCount x y :=
  G.fullyBlockedRectangleCount_transpose x y

/-- The diagonal chain involution intertwines the fully blocked differential of `G` with that of
`G.transpose`. -/
theorem gridChain_transposeEquiv_fullyBlockedDiff {n : ℕ} (G : GridDiagram n)
    (c : GridChain (ZMod 2) n) :
    GridChain.transposeEquiv (ZMod 2) n (G.fullyBlockedDifferential c) =
      G.transpose.fullyBlockedDifferential (GridChain.transposeEquiv (ZMod 2) n c) :=
  (DFunLike.congr_fun G.fullyBlockedDifferential_transpose c).symm

/-- A grid chain is a fully blocked cycle for `G` if and only if its diagonal transpose is a
fully blocked cycle for `G.transpose`. -/
theorem gridChain_transposeEquiv_mem_cycles_iff {n : ℕ} (G : GridDiagram n)
    (c : GridChain (ZMod 2) n) :
    GridChain.transposeEquiv (ZMod 2) n c ∈ G.transpose.fullyBlockedCycles ↔
      c ∈ G.fullyBlockedCycles := by
  rw [GridDiagram.mem_fullyBlockedCycles, GridDiagram.mem_fullyBlockedCycles,
    ← gridChain_transposeEquiv_fullyBlockedDiff, LinearEquiv.map_eq_zero_iff]

/-- A grid chain is a fully blocked boundary for `G` if and only if its diagonal transpose is a
fully blocked boundary for `G.transpose`. -/
theorem gridChain_transposeEquiv_mem_boundaries_iff {n : ℕ} (G : GridDiagram n)
    (c : GridChain (ZMod 2) n) :
    GridChain.transposeEquiv (ZMod 2) n c ∈ G.transpose.fullyBlockedBoundaries ↔
      c ∈ G.fullyBlockedBoundaries := by
  constructor
  · intro hc
    rw [← G.fullyBlockedBoundaries_transpose, Submodule.mem_map] at hc
    obtain ⟨b, hb, hbc⟩ := hc
    have hinj := (GridChain.transposeEquiv (ZMod 2) n).injective hbc
    exact hinj ▸ hb
  · intro hc
    rw [← G.fullyBlockedBoundaries_transpose]
    exact Submodule.mem_map_of_mem hc

/-- Diagonal transpose induces a `ZMod 2`-linear equivalence between the fully blocked grid
homology of `G` and that of `G.transpose`. -/
def fullyBlockedHomologyTransposeEquiv {n : ℕ} (G : GridDiagram n) :
    G.fullyBlockedHomology ≃ₗ[ZMod 2] G.transpose.fullyBlockedHomology :=
  G.fullyBlockedHomologyEquivOfIntertwining G.transpose (GridChain.transposeEquiv (ZMod 2) n)
    fun c ↦ (gridChain_transposeEquiv_fullyBlockedDiff G c).symm

/-- Action of `fullyBlockedHomologyTransposeEquiv` on the homology class of a cycle. -/
theorem fullyBlockedHomologyTransposeEquiv_mk {n : ℕ} (G : GridDiagram n)
    (z : G.fullyBlockedCycles) :
    fullyBlockedHomologyTransposeEquiv G (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨GridChain.transposeEquiv (ZMod 2) n z,
        (gridChain_transposeEquiv_mem_cycles_iff G z).mpr z.2⟩ := by
  rw [fullyBlockedHomologyTransposeEquiv,
    GridDiagram.fullyBlockedHomologyEquivOfIntertwining_apply_mk]
  congr 1
  ext1
  simp

/-- Action of the inverse `(fullyBlockedHomologyTransposeEquiv G).symm` on the homology class of a
cycle of `G.transpose`. -/
theorem fullyBlockedHomologyTransposeEquiv_symm_mk {n : ℕ} (G : GridDiagram n)
    (z : G.transpose.fullyBlockedCycles) :
    (fullyBlockedHomologyTransposeEquiv G).symm (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨GridChain.transposeEquiv (ZMod 2) n z,
        (gridChain_transposeEquiv_mem_cycles_iff G
          (GridChain.transposeEquiv (ZMod 2) n z)).mp
          (by simpa only [gridChain_transposeEquiv_involutive_simp] using z.2)⟩ := by
  rw [fullyBlockedHomologyTransposeEquiv,
    GridDiagram.fullyBlockedHomologyEquivOfIntertwining_symm_apply_mk]
  congr 1
  ext1
  simp

/-- Applying `fullyBlockedHomologyTransposeEquiv` for `G` and then for `G.transpose` recovers the
original homology class. -/
theorem fullyBlockedHomologyTransposeEquiv_involutive {n : ℕ} (G : GridDiagram n)
    (y : G.fullyBlockedHomology) :
    fullyBlockedHomologyTransposeEquiv G.transpose
      (fullyBlockedHomologyTransposeEquiv G y) = y := by
  induction y using Submodule.Quotient.induction_on with
  | H z =>
    rw [fullyBlockedHomologyTransposeEquiv_mk, fullyBlockedHomologyTransposeEquiv_mk]
    congr 1
    ext1
    simp

/-- Diagonal transposition preserves the `ZMod 2`-dimension of fully blocked grid homology. -/
theorem finrank_fullyBlockedHomology_transpose {n : ℕ} (G : GridDiagram n) :
    Module.finrank (ZMod 2) G.transpose.fullyBlockedHomology =
      Module.finrank (ZMod 2) G.fullyBlockedHomology :=
  (fullyBlockedHomologyTransposeEquiv G).symm.finrank_eq

/-- Diagonal transposition preserves the bigraded Poincaré series of fully blocked grid homology
on odd-component grid diagrams. -/
theorem bigradedFullyBlockedHomologyPoincareSeries_transpose {n : ℕ}
    (G : OddComponentGridDiagram n) :
    G.transpose.bigradedFullyBlockedHomologyPoincareSeries =
      G.bigradedFullyBlockedHomologyPoincareSeries := by
  refine (G.bigradedFullyBlockedHomologyPoincareSeries_eq_of_linearEquiv
    (fullyBlockedHomologyTransposeEquiv G.1) fun g y ↦ ?_).symm
  induction y using Submodule.Quotient.induction_on with
  | H z =>
    rw [OddComponentGridDiagram.bigradedFullyBlockedHomologyProjection_mk,
      fullyBlockedHomologyTransposeEquiv_mk, fullyBlockedHomologyTransposeEquiv_mk,
      OddComponentGridDiagram.bigradedFullyBlockedHomologyProjection_mk]
    congr 1
    ext1
    have hdeg (x : GridState n) : G.transpose.bidegree x.transpose = G.bidegree x :=
      Prod.ext
        (by rw [OddComponentGridDiagram.bidegree_fst, OddComponentGridDiagram.bidegree_fst,
          OddComponentGridDiagram.val_transpose, GridDiagram.maslovOℤ_transpose])
        (by rw [OddComponentGridDiagram.bidegree_snd, OddComponentGridDiagram.bidegree_snd,
          OddComponentGridDiagram.alexanderℤ_transpose])
    have hmap := G.map_bigradedChainInclusion_bigradedChainProjection G.transpose
      (GridChain.transposeEquiv (ZMod 2) n).toLinearMap 0 (fun x y hy ↦ by
        rw [add_zero] at hy
        rw [LinearEquiv.coe_coe, GridChain.transposeEquiv_single]
        exact Finsupp.single_eq_of_ne' fun hxy ↦ hy (hxy ▸ hdeg x)) g z
    rw [add_zero] at hmap
    exact hmap

end TransposeDuality

/-! ### 2. `JNumMixed` symmetry, monotonicity, duality, and rectangle-increment formulas -/

section JNumMixedTheory

/-- Coordinate characterization of the strict southwest relation `GridPoint.IsSouthWest`. -/
theorem gridPoint_isSouthWest_iff_lt {n : ℕ} (p q : Fin n × Fin n) :
    GridPoint.IsSouthWest p q ↔ p.1.val < q.1.val ∧ p.2.val < q.2.val :=
  GridPoint.isSouthWest_iff p q

/-- The ordered relation count `GridPoint.ICount` at `GridPoint.IsSouthWest` equals `GridPoint.I`.
-/
theorem gridPoint_icount_isSouthWest_eq_i {n : ℕ} (s t : Finset (Fin n × Fin n)) :
    GridPoint.ICount GridPoint.IsSouthWest s t = GridPoint.I s t := by
  rw [GridPoint.I_def, GridPoint.ICount_def]

/-- Expansion of `GridPoint.JNumMixed` into its variable forward count `ICount` and reverse
southwest count `I`. -/
theorem gridPoint_jNumMixed_eq_add {n : ℕ}
    (r : (Fin n × Fin n) → (Fin n × Fin n) → Prop) [DecidableRel r]
    (s t : Finset (Fin n × Fin n)) :
    GridPoint.JNumMixed r s t = GridPoint.ICount r s t + GridPoint.I t s :=
  GridPoint.JNumMixed_def r s t

/-- Fiberwise singleton decomposition of `GridPoint.JNumMixed` over the left point set. -/
theorem gridPoint_jNumMixed_eq_sum_singleton_left {n : ℕ}
    (r : (Fin n × Fin n) → (Fin n × Fin n) → Prop) [DecidableRel r]
    (s t : Finset (Fin n × Fin n)) :
    GridPoint.JNumMixed r s t = ∑ p ∈ s, GridPoint.JNumMixed r {p} t :=
  GridPoint.JNumMixed_eq_sum_singleton_left r s t

/-- Diagonal reflection invariance of `GridPoint.JNumMixed` at the strict southwest relation. -/
@[scoped simp]
theorem gridPoint_jNumMixed_symmetric_simp {n : ℕ} (s t : Finset (Fin n × Fin n)) :
    GridPoint.JNumMixed GridPoint.IsSouthWest (s.image Prod.swap) (t.image Prod.swap) =
      GridPoint.JNumMixed GridPoint.IsSouthWest s t :=
  GridPoint.JNumMixed_image_swap GridPoint.IsSouthWest GridPoint.isSouthWest_swap s t

/-- Commutativity of `GridPoint.JNumMixed` at the strict southwest relation. -/
theorem gridPoint_jNumMixed_isSouthWest_comm {n : ℕ} (s t : Finset (Fin n × Fin n)) :
    GridPoint.JNumMixed GridPoint.IsSouthWest s t =
      GridPoint.JNumMixed GridPoint.IsSouthWest t s := by
  rw [GridPoint.JNumMixed_def, GridPoint.JNumMixed_def, GridPoint.I_def, GridPoint.I_def,
    GridPoint.ICount_def, GridPoint.ICount_def, Nat.add_comm]

/-- `GridPoint.JNumMixed` at the strict southwest relation coincides with `GridPoint.JNum`. -/
theorem gridPoint_jNumMixed_isSouthWest_eq_jNum {n : ℕ} (s t : Finset (Fin n × Fin n)) :
    GridPoint.JNumMixed GridPoint.IsSouthWest s t = GridPoint.JNum s t := by
  rw [GridPoint.JNum_def, GridPoint.JNumMixed_def, GridPoint.I_def, GridPoint.I_def,
    GridPoint.ICount_def]

/-- Diagonal reflection invariance of `GridPoint.JNumMixed` at the weak product order `(· ≤ ·)`.
-/
theorem gridPoint_jNumMixed_le_image_swap {n : ℕ} (s t : Finset (Fin n × Fin n)) :
    GridPoint.JNumMixed (· ≤ ·) (s.image Prod.swap) (t.image Prod.swap) =
      GridPoint.JNumMixed (· ≤ ·) s t := by
  rw [← GridPoint.JNumCenter_eq_JNumMixed, ← GridPoint.JNumCenter_eq_JNumMixed,
    GridPoint.JNumCenter_image_swap]

/-- Monotonicity of `GridPoint.JNumMixed` in its left point set for an arbitrary decidable
relation `r`. -/
theorem gridPoint_jNumMixed_mono_left {n : ℕ}
    (r : (Fin n × Fin n) → (Fin n × Fin n) → Prop) [DecidableRel r]
    {s₁ s₂ t : Finset (Fin n × Fin n)} (h : s₁ ⊆ s₂) :
    GridPoint.JNumMixed r s₁ t ≤ GridPoint.JNumMixed r s₂ t := by
  rw [GridPoint.JNumMixed_def, GridPoint.JNumMixed_def]
  exact Nat.add_le_add (GridPoint.ICount_mono_left r h) (GridPoint.I_mono_right h)

/-- Monotonicity of `GridPoint.JNumMixed` in its right point set for an arbitrary decidable
relation `r`. -/
theorem gridPoint_jNumMixed_mono_right {n : ℕ}
    (r : (Fin n × Fin n) → (Fin n × Fin n) → Prop) [DecidableRel r]
    {s t₁ t₂ : Finset (Fin n × Fin n)} (h : t₁ ⊆ t₂) :
    GridPoint.JNumMixed r s t₁ ≤ GridPoint.JNumMixed r s t₂ := by
  rw [GridPoint.JNumMixed_def, GridPoint.JNumMixed_def]
  exact Nat.add_le_add (GridPoint.ICount_mono_right r h) (GridPoint.I_mono_left h)

/-- Evaluation of `GridPoint.JNumMixed` on singleton point sets for an arbitrary decidable relation
`r`. -/
theorem gridPoint_jNumMixed_singleton_singleton {n : ℕ}
    (r : (Fin n × Fin n) → (Fin n × Fin n) → Prop) [DecidableRel r]
    (p q : Fin n × Fin n) :
    GridPoint.JNumMixed r {p} {q} =
      (if r p q then 1 else 0) + (if GridPoint.IsSouthWest q p then 1 else 0) := by
  rw [GridPoint.JNumMixed_def, GridPoint.ICount_singleton_singleton,
    GridPoint.I_singleton_singleton]

/-- Closed-form sum for the weak-order mixed numerator `GridPoint.JNumMixed (· ≤ ·)` pairing the
diagonal state against any grid state `m`. -/
theorem gridPoint_jNumMixed_diagonal_pointSet_eq_sum {n : ℕ} (m : GridState n) :
    GridPoint.JNumMixed (· ≤ ·) (GridState.mk 1).pointSet m.pointSet =
      ∑ c : Fin n, ((min c (m c) : Fin n).val + 1 +
        (n - 1 - (max c (m c) : Fin n).val)) := by
  rw [← GridPoint.JNumCenter_eq_JNumMixed, GridState.JNumCenter_diagonal_pointSet_eq_sum]

/-- Half-turn coordinate reversal preserves the weak-order mixed numerator pairing the diagonal
state against any grid state `m`. -/
theorem gridPoint_jNumMixed_diagonal_rotate {n : ℕ} (m : GridState n) :
    GridPoint.JNumMixed (· ≤ ·) (GridState.mk 1).pointSet m.rotate.pointSet =
      GridPoint.JNumMixed (· ≤ ·) (GridState.mk 1).pointSet m.pointSet := by
  rw [← GridPoint.JNumCenter_eq_JNumMixed, ← GridPoint.JNumCenter_eq_JNumMixed,
    GridState.JNumCenter_diagonal_rotate]

private theorem left_bottom_notMem_insert_inter {n : ℕ} {x y : GridState n}
    (R : GridRectangleBetween x y) :
    (R.left, R.bottom) ∉ insert (R.right, R.top) (x.pointSet ∩ y.pointSet) := by
  simp only [Finset.mem_insert, not_or]
  exact ⟨fun h ↦ R.left_ne_right (Prod.ext_iff.mp h).1, R.left_bottom_notMem_inter⟩

private theorem left_top_notMem_insert_inter {n : ℕ} {x y : GridState n}
    (R : GridRectangleBetween x y) :
    (R.left, R.top) ∉ insert (R.right, R.bottom) (x.pointSet ∩ y.pointSet) := by
  simp only [Finset.mem_insert, not_or]
  exact ⟨fun h ↦ R.left_ne_right (Prod.ext_iff.mp h).1, R.left_top_notMem_inter⟩

/-- **General rectangle-increment formula for `GridPoint.JNumMixed`**: for any decidable relation
`r`, any oriented grid rectangle `R` from `x` to `y`, and any fixed point set `P`, the difference
in `JNumMixed r · P` collapses to the four moving corners of `R`. -/
theorem gridRectangle_jNumMixed_sub_eq {n : ℕ}
    (r : (Fin n × Fin n) → (Fin n × Fin n) → Prop) [DecidableRel r]
    {x y : GridState n} (R : GridRectangleBetween x y) (P : Finset (Fin n × Fin n)) :
    (GridPoint.JNumMixed r x.pointSet P : ℤ) - (GridPoint.JNumMixed r y.pointSet P : ℤ) =
      ((GridPoint.JNumMixed r {(R.left, R.bottom)} P : ℤ) +
          GridPoint.JNumMixed r {(R.right, R.top)} P) -
        (GridPoint.JNumMixed r {(R.left, R.top)} P +
          GridPoint.JNumMixed r {(R.right, R.bottom)} P) := by
  have hx : GridPoint.JNumMixed r x.pointSet P =
      GridPoint.JNumMixed r {(R.left, R.bottom)} P +
        GridPoint.JNumMixed r {(R.right, R.top)} P +
        GridPoint.JNumMixed r (x.pointSet ∩ y.pointSet) P := by
    conv_lhs => rw [R.source_pointSet_eq]
    rw [GridPoint.JNumMixed_insert_left r (left_bottom_notMem_insert_inter R),
      GridPoint.JNumMixed_insert_left r R.right_top_notMem_inter, add_assoc]
  have hy : GridPoint.JNumMixed r y.pointSet P =
      GridPoint.JNumMixed r {(R.left, R.top)} P +
        GridPoint.JNumMixed r {(R.right, R.bottom)} P +
        GridPoint.JNumMixed r (x.pointSet ∩ y.pointSet) P := by
    conv_lhs => rw [R.target_pointSet_eq]
    rw [GridPoint.JNumMixed_insert_left r (left_top_notMem_insert_inter R),
      GridPoint.JNumMixed_insert_left r R.right_bottom_notMem_inter, add_assoc]
  rw [hx, hy]
  push_cast
  ring

/-- **Rational rectangle-increment formula for `GridPoint.JMixed`**: for any decidable relation
`r`, any oriented grid rectangle `R` from `x` to `y`, and any fixed point set `P`, the change in
`JMixed r · P` collapses to the four corners of `R`. -/
theorem gridRectangle_jMixed_sub_eq {n : ℕ}
    (r : (Fin n × Fin n) → (Fin n × Fin n) → Prop) [DecidableRel r]
    {x y : GridState n} (R : GridRectangleBetween x y) (P : Finset (Fin n × Fin n)) :
    GridPoint.JMixed r x.pointSet P - GridPoint.JMixed r y.pointSet P =
      (GridPoint.JMixed r {(R.left, R.bottom)} P + GridPoint.JMixed r {(R.right, R.top)} P) -
        (GridPoint.JMixed r {(R.left, R.top)} P + GridPoint.JMixed r {(R.right, R.bottom)} P) := by
  have hZ := gridRectangle_jNumMixed_sub_eq r R P
  have hQ : ((GridPoint.JNumMixed r x.pointSet P : ℕ) : ℚ) -
        ((GridPoint.JNumMixed r y.pointSet P : ℕ) : ℚ) =
      (((GridPoint.JNumMixed r {(R.left, R.bottom)} P : ℕ) : ℚ) +
          ((GridPoint.JNumMixed r {(R.right, R.top)} P : ℕ) : ℚ)) -
        (((GridPoint.JNumMixed r {(R.left, R.top)} P : ℕ) : ℚ) +
          ((GridPoint.JNumMixed r {(R.right, R.bottom)} P : ℕ) : ℚ)) := by
    exact_mod_cast hZ
  simp only [GridPoint.JMixed_def]
  linarith

/-- Specialization of `gridRectangle_jNumMixed_sub_eq` to the strict southwest numerator
`GridPoint.JNum`. -/
theorem gridRectangle_jNum_sub_eq {n : ℕ} {x y : GridState n}
    (R : GridRectangleBetween x y) (P : Finset (Fin n × Fin n)) :
    (GridPoint.JNum x.pointSet P : ℤ) - (GridPoint.JNum y.pointSet P : ℤ) =
      ((GridPoint.JNum {(R.left, R.bottom)} P : ℤ) + GridPoint.JNum {(R.right, R.top)} P) -
        (GridPoint.JNum {(R.left, R.top)} P + GridPoint.JNum {(R.right, R.bottom)} P) := by
  simp only [← gridPoint_jNumMixed_isSouthWest_eq_jNum]
  exact gridRectangle_jNumMixed_sub_eq GridPoint.IsSouthWest R P

/-- Specialization of `gridRectangle_jNumMixed_sub_eq` to the center-shifted marking numerator
`GridPoint.JNumCenter`. -/
theorem gridRectangle_jNumCenter_sub_eq {n : ℕ} {x y : GridState n}
    (R : GridRectangleBetween x y) (P : Finset (Fin n × Fin n)) :
    (GridPoint.JNumCenter x.pointSet P : ℤ) - (GridPoint.JNumCenter y.pointSet P : ℤ) =
      ((GridPoint.JNumCenter {(R.left, R.bottom)} P : ℤ) +
          GridPoint.JNumCenter {(R.right, R.top)} P) -
        (GridPoint.JNumCenter {(R.left, R.top)} P +
          GridPoint.JNumCenter {(R.right, R.bottom)} P) := by
  simp only [GridPoint.JNumCenter_eq_JNumMixed]
  exact gridRectangle_jNumMixed_sub_eq (· ≤ ·) R P

/-- Recovery of the Alexander grading difference `G.alexander x - G.alexander y` across an oriented
rectangle `R` from `gridRectangle_jMixed_sub_eq` at `(· ≤ ·)`, and equivalence with the covered
marking-count difference. -/
theorem gridRectangle_alexander_sub_eq_jMixed {n : ℕ} (G : GridDiagram n)
    {x y : GridState n} (R : GridRectangleBetween x y) :
    G.alexander x - G.alexander y =
      ((GridPoint.JMixed (· ≤ ·) {(R.left, R.bottom)} G.XSet +
          GridPoint.JMixed (· ≤ ·) {(R.right, R.top)} G.XSet) -
        (GridPoint.JMixed (· ≤ ·) {(R.left, R.top)} G.XSet +
          GridPoint.JMixed (· ≤ ·) {(R.right, R.bottom)} G.XSet)) -
      ((GridPoint.JMixed (· ≤ ·) {(R.left, R.bottom)} G.OSet +
          GridPoint.JMixed (· ≤ ·) {(R.right, R.top)} G.OSet) -
        (GridPoint.JMixed (· ≤ ·) {(R.left, R.top)} G.OSet +
          GridPoint.JMixed (· ≤ ·) {(R.right, R.bottom)} G.OSet)) := by
  rw [G.alexander_sub_alexander_eq x y, G.JX_def, G.JX_def, G.JO_def, G.JO_def,
    GridPoint.JCenter_eq_JMixed, GridPoint.JCenter_eq_JMixed,
    GridPoint.JCenter_eq_JMixed, GridPoint.JCenter_eq_JMixed,
    gridRectangle_jMixed_sub_eq (· ≤ ·) R G.XSet,
    gridRectangle_jMixed_sub_eq (· ≤ ·) R G.OSet]

/-- Consistency between the four-corner `JMixed` increment formula and the covered-square marking
count formula for the Alexander grading difference. -/
theorem gridRectangle_alexander_sub_eq_card_sub_card {n : ℕ} (G : GridDiagram n)
    {x y : GridState n} (R : GridRectangleBetween x y) :
    ((GridPoint.JMixed (· ≤ ·) {(R.left, R.bottom)} G.XSet +
          GridPoint.JMixed (· ≤ ·) {(R.right, R.top)} G.XSet) -
        (GridPoint.JMixed (· ≤ ·) {(R.left, R.top)} G.XSet +
          GridPoint.JMixed (· ≤ ·) {(R.right, R.bottom)} G.XSet)) -
      ((GridPoint.JMixed (· ≤ ·) {(R.left, R.bottom)} G.OSet +
          GridPoint.JMixed (· ≤ ·) {(R.right, R.top)} G.OSet) -
        (GridPoint.JMixed (· ≤ ·) {(R.left, R.top)} G.OSet +
          GridPoint.JMixed (· ≤ ·) {(R.right, R.bottom)} G.OSet)) =
      ((G.XSet ∩ R.toGridRectangle.coveredSquares).card : ℚ) -
        ((G.OSet ∩ R.toGridRectangle.coveredSquares).card : ℚ) := by
  rw [← gridRectangle_alexander_sub_eq_jMixed G R,
    G.alexander_sub_alexander_eq_card_sub_card R]

end JNumMixedTheory

/-! ### 3. Shumakovitch `ν`-acyclicity mod `2`, splitting, and reduced Khovanov Euler char -/

section ShumakovitchNuBridge

/-- **Circle-tensor `ν`-acyclicity in characteristic `2`**: whenever `(2 : R) = 0` and at least
one circle `c₀ : ι` is present, `ker(circleShumakovitchNu) = range(circleShumakovitchNu)`. -/
theorem circleShumakovitchNu_ker_eq_range {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    {ι : Type*} [Fintype ι] (c₀ : ι) :
    LinearMap.ker (Khovanov.circleShumakovitchNu R (ι := ι)) =
      LinearMap.range (Khovanov.circleShumakovitchNu R (ι := ι)) := by
  classical
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    have hid := DFunLike.congr_fun
      (Khovanov.circleShumakovitchNu_circleX_add_circleX_circleShumakovitchNu h2 c₀) x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hx, map_zero,
      add_zero] at hid
    exact ⟨Khovanov.circleX R c₀ x, hid⟩
  · rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    exact DFunLike.congr_fun (Khovanov.circleShumakovitchNu_comp_self h2) y

/-- **Resolution-cube `ν`-exactness in characteristic `2`**: at every smoothing vertex `S` of a
marked planar PD-code `(D, p, hD)` and quantum degree `q`, the `ν`-sequence on `D.resolutionCube`
is exact. -/
theorem resolutionCubeNu_app_exact {n : ℕ} (D : PDCode n) (p : D.Mark) (hD : D.IsPlanar)
    (R : Type u) [CommRing R] (h2 : (2 : R) = 0) (q : ℤ) (S : Finset (Fin n)) :
    (ShortComplex.mk
      ((D.resolutionCubeNu hD R h2 (j := q - 2) (j' := q) (by omega)).app S)
      ((D.resolutionCubeNu hD R h2 (j := q) (j' := q + 2) rfl).app S)
      (by
        simpa only [NatTrans.comp_app, NatTrans.app_zero] using
          congrArg (fun η ↦ η.app S)
            (D.resolutionCubeNu_comp_self hD R h2
              (j := q - 2) (j' := q) (j'' := q + 2) (by omega) rfl))).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  let c₀ := p.resolvedCircle (PDCode.cubeState S)
  let x₀ := (D.resolutionCubeι hD R q S).hom x
  have hx₀ : Khovanov.circleShumakovitchNu R x₀ = 0 := by
    have hcomp := congrArg (fun f ↦ f.hom x)
      (D.resolutionCubeNu_app_comp_resolutionCubeι hD R h2 (j := q) (j' := q + 2) rfl S)
    simpa [ModuleCat.hom_comp, hx] using hcomp.symm
  have hid := DFunLike.congr_fun
    (Khovanov.circleShumakovitchNu_circleX_add_circleX_circleShumakovitchNu h2 c₀) x₀
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hx₀, map_zero,
    add_zero] at hid
  let y := (D.resolutionCubeMarkX p hD R (j := q) (j' := q - 2) rfl).app S x
  refine ⟨y, D.resolutionCubeι_injective hD R q S ?_⟩
  have h1 := congrArg (fun f ↦ f.hom y)
    (D.resolutionCubeNu_app_comp_resolutionCubeι hD R h2 (j := q - 2) (j' := q) (by omega) S)
  have h2' := congrArg (fun f ↦ f.hom x)
    (D.resolutionCubeMarkX_app_comp_resolutionCubeι p hD R (j := q) (j' := q - 2) rfl S)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at h1 h2'
  rw [h1, show (D.resolutionCubeι hD R (q - 2) S).hom y = Khovanov.circleX R c₀ x₀ from h2', hid]

/-- **Chain-level `ν`-acyclicity of Khovanov cochain complexes in characteristic `2`**: for any
marked planar oriented diagram `(D, p, hD)` and `(2 : R) = 0`, the `ν`-sequence
`C^{•, j-2}(D; R) ⟶ C^{•, j}(D; R) ⟶ C^{•, j+2}(D; R)` is exact. -/
theorem khovanovComplexNu_exact {n : ℕ} (D : OrientedPDCode n) (p : D.toPDCode.Mark)
    (hD : D.toPDCode.IsPlanar) (R : Type u) [CommRing R] (h2 : (2 : R) = 0) (j : ℤ) :
    (ShortComplex.mk
      (D.khovanovComplexNu hD R h2 (j := j - 2) (j' := j) (by omega))
      (D.khovanovComplexNu hD R h2 (j := j) (j' := j + 2) rfl)
      (D.khovanovComplexNu_comp_self hD R h2 (by omega) rfl)).Exact := by
  apply HomologicalComplex.exact_of_degreewise_exact
  intro i
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  have hid := congrArg (fun φ ↦ (φ.f i).hom x)
    (D.khovanovComplexNu_comp_markX_add_markX_comp_nu p hD R h2 j)
  have hnu : ((D.khovanovComplexNu hD R h2 (j := j) (j' := j + 2) rfl).f i).hom x = 0 := hx
  simp only [HomologicalComplex.add_f_apply, HomologicalComplex.comp_f, HomologicalComplex.id_f,
    ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.id_apply, hnu, map_zero, zero_add] at hid
  exact ⟨((D.khovanovComplexMarkX p hD R (j := j) (j' := j - 2) rfl).f i).hom x, hid⟩

/-- **Cohomology `ν`-acyclicity in characteristic `2`**: for any marked planar oriented diagram
`(D, p, hD)` and `(2 : R) = 0`, the induced `ν`-sequence on Khovanov cohomology
`H^{i, j-2}(D; R) ⟶ H^{i, j}(D; R) ⟶ H^{i, j+2}(D; R)` is exact at every bidegree `(i, j)`. -/
theorem khovanovHomologyNu_exact {n : ℕ} (D : OrientedPDCode n) (p : D.toPDCode.Mark)
    (hD : D.toPDCode.IsPlanar) (R : Type u) [CommRing R] (h2 : (2 : R) = 0) (i j : ℤ) :
    (ShortComplex.mk
      (HomologicalComplex.homologyMap
        (D.khovanovComplexNu hD R h2 (j := j - 2) (j' := j) (by omega)) i)
      (HomologicalComplex.homologyMap
        (D.khovanovComplexNu hD R h2 (j := j) (j' := j + 2) rfl) i)
      (by
        rw [← HomologicalComplex.homologyMap_comp,
          D.khovanovComplexNu_comp_self hD R h2 (by omega) rfl,
          HomologicalComplex.homologyMap_zero])).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) i
  have hid := congrArg (fun φ ↦ (H.map φ).hom x)
    (D.khovanovComplexNu_comp_markX_add_markX_comp_nu p hD R h2 j)
  rw [Functor.map_add, Functor.map_comp, Functor.map_comp,
    CategoryTheory.Functor.map_id] at hid
  have hx' : (H.map (D.khovanovComplexNu hD R h2 (j := j) (j' := j + 2) rfl)).hom x = 0 := hx
  simp only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.id_apply, hx', map_zero, zero_add] at hid
  exact ⟨(H.map (D.khovanovComplexMarkX p hD R (j := j) (j' := j - 2) rfl)).hom x, hid⟩

/-- **Explicit quotient-model Shumakovitch splitting isomorphism**: when `(2 : R) = 0`, unreduced
Khovanov cohomology in bidegree `(i, j)` splits into the quotient-model reduced cohomologies in
bidegrees `(i, j + 1)` and `(i, j - 1)`. -/
def shumakovitchNuQuotientSplittingIso {n : ℕ} (D : OrientedPDCode n)
    (p : D.toPDCode.Mark) (hD : D.toPDCode.IsPlanar) (R : Type u) [CommRing R]
    (h2 : (2 : R) = 0) (i j : ℤ) :
    D.khovanovHomology hD R i j ≅
      (D.reducedKhovanovQuotientComplex p hD R (j + 1)).homology i ⊞
        (D.reducedKhovanovQuotientComplex p hD R (j - 1)).homology i :=
  D.khovanovHomologyCharTwoIso p hD R h2 i j ≪≫
    biprod.mapIso (D.reducedKhovanovQuotientHomologyIso p hD R i (j + 1)).symm
      (D.reducedKhovanovQuotientHomologyIso p hD R i (j - 1)).symm

/-- First biproduct projection compatibility for `shumakovitchNuQuotientSplittingIso`. -/
@[reassoc (attr := simp)]
theorem shumakovitchNuQuotientSplittingIso_hom_fst {n : ℕ} (D : OrientedPDCode n)
    (p : D.toPDCode.Mark) (hD : D.toPDCode.IsPlanar) (R : Type u) [CommRing R]
    (h2 : (2 : R) = 0) (i j : ℤ) :
    (shumakovitchNuQuotientSplittingIso D p hD R h2 i j).hom ≫ biprod.fst =
      HomologicalComplex.homologyMap
        (D.khovanovComplexNu hD R h2 (j := j) (j' := j + 2) rfl ≫
          D.reducedKhovanovComplexπ p hD R (j + 2) ≫
          eqToHom (congrArg (D.reducedKhovanovComplex p hD R) (by omega))) i ≫
        (D.reducedKhovanovQuotientHomologyIso p hD R i (j + 1)).inv := by
  simp only [shumakovitchNuQuotientSplittingIso, Iso.trans_hom, Category.assoc,
    biprod.mapIso_hom, biprod.map_fst, Iso.symm_hom,
    D.khovanovHomologyCharTwoIso_hom_fst_assoc p hD R h2 i j]

/-- Second biproduct projection compatibility for `shumakovitchNuQuotientSplittingIso`. -/
@[reassoc (attr := simp)]
theorem shumakovitchNuQuotientSplittingIso_hom_snd {n : ℕ} (D : OrientedPDCode n)
    (p : D.toPDCode.Mark) (hD : D.toPDCode.IsPlanar) (R : Type u) [CommRing R]
    (h2 : (2 : R) = 0) (i j : ℤ) :
    (shumakovitchNuQuotientSplittingIso D p hD R h2 i j).hom ≫ biprod.snd =
      D.reducedKhovanovHomologyπ p hD R i j ≫
        (D.reducedKhovanovQuotientHomologyIso p hD R i (j - 1)).inv := by
  simp only [shumakovitchNuQuotientSplittingIso, Iso.trans_hom, Category.assoc,
    biprod.mapIso_hom, biprod.map_snd, Iso.symm_hom,
    D.khovanovHomologyCharTwoIso_hom_snd_assoc p hD R h2 i j]

/-- First biproduct inclusion compatibility for `shumakovitchNuQuotientSplittingIso`. -/
@[reassoc (attr := simp)]
theorem inl_shumakovitchNuQuotientSplittingIso_inv {n : ℕ} (D : OrientedPDCode n)
    (p : D.toPDCode.Mark) (hD : D.toPDCode.IsPlanar) (R : Type u) [CommRing R]
    (h2 : (2 : R) = 0) (i j : ℤ) :
    biprod.inl ≫ (shumakovitchNuQuotientSplittingIso D p hD R h2 i j).inv =
      (D.reducedKhovanovQuotientHomologyIso p hD R i (j + 1)).hom ≫
        D.reducedKhovanovHomologyι p hD R i j := by
  simp only [shumakovitchNuQuotientSplittingIso, Iso.trans_inv, biprod.mapIso_inv,
    biprod.inl_map_assoc, Iso.symm_inv,
    D.inl_khovanovHomologyCharTwoIso_inv p hD R h2 i j]

/-- Second biproduct inclusion compatibility for `shumakovitchNuQuotientSplittingIso`. -/
@[reassoc (attr := simp)]
theorem inr_shumakovitchNuQuotientSplittingIso_inv {n : ℕ} (D : OrientedPDCode n)
    (p : D.toPDCode.Mark) (hD : D.toPDCode.IsPlanar) (R : Type u) [CommRing R]
    (h2 : (2 : R) = 0) (i j : ℤ) :
    biprod.inr ≫ (shumakovitchNuQuotientSplittingIso D p hD R h2 i j).inv =
      (D.reducedKhovanovQuotientHomologyIso p hD R i (j - 1)).hom ≫
        HomologicalComplex.homologyMap
          (eqToHom (congrArg (D.reducedKhovanovComplex p hD R) (by omega)) ≫
            D.reducedKhovanovComplexι p hD R (j - 2) ≫
            D.khovanovComplexNu hD R h2 (j := j - 2) (j' := j) (by omega)) i := by
  simp only [shumakovitchNuQuotientSplittingIso, Iso.trans_inv, biprod.mapIso_inv,
    biprod.inr_map_assoc, Iso.symm_inv,
    D.inr_khovanovHomologyCharTwoIso_inv p hD R h2 i j]

/-- **Shumakovitch characteristic-`2` exact-triangle splitting theorem**:
when `(2 : R) = 0`, the reduced/unreduced long exact sequence splits at every bidegree `(i, j)`
with vanishing connecting homomorphism `δ = 0`, canonical biproduct isomorphism, and full
retraction/section compatibility with `reducedKhovanovHomologyι`, `reducedKhovanovHomologyπ`, and
`khovanovComplexNu`. -/
theorem shumakovitchNu_exactTriangle_splitting {n : ℕ} (D : OrientedPDCode n)
    (p : D.toPDCode.Mark) (hD : D.toPDCode.IsPlanar) (R : Type u) [CommRing R]
    (h2 : (2 : R) = 0) (i j : ℤ) :
    (ShortComplex.mk (D.reducedKhovanovHomologyι p hD R i j)
      (D.reducedKhovanovHomologyπ p hD R i j)
      (D.reducedKhovanovHomologyι_comp_π p hD R i j)).Exact ∧
    (ShortComplex.mk (D.reducedKhovanovHomologyπ p hD R i j)
      (D.reducedKhovanovHomologyδ p hD R i j)
      (D.reducedKhovanovHomologyπ_comp_δ p hD R i j)).Exact ∧
    (ShortComplex.mk (D.reducedKhovanovHomologyδ p hD R i j)
      (D.reducedKhovanovHomologyι p hD R (i + 1) j)
      (D.reducedKhovanovHomologyδ_comp_ι p hD R i j)).Exact ∧
    D.reducedKhovanovHomologyδ p hD R i j = 0 ∧
    Nonempty (D.khovanovHomology hD R i j ≅
      D.reducedKhovanovHomology p hD R i (j + 1) ⊞
        D.reducedKhovanovHomology p hD R i (j - 1)) ∧
    ((D.khovanovHomologyCharTwoIso p hD R h2 i j).hom ≫ biprod.fst =
      HomologicalComplex.homologyMap
        (D.khovanovComplexNu hD R h2 (j := j) (j' := j + 2) rfl ≫
          D.reducedKhovanovComplexπ p hD R (j + 2) ≫
          eqToHom (congrArg (D.reducedKhovanovComplex p hD R) (by omega))) i) ∧
    ((D.khovanovHomologyCharTwoIso p hD R h2 i j).hom ≫ biprod.snd =
      D.reducedKhovanovHomologyπ p hD R i j) ∧
    (biprod.inl ≫ (D.khovanovHomologyCharTwoIso p hD R h2 i j).inv =
      D.reducedKhovanovHomologyι p hD R i j) ∧
    (biprod.inr ≫ (D.khovanovHomologyCharTwoIso p hD R h2 i j).inv =
      HomologicalComplex.homologyMap
        (eqToHom (congrArg (D.reducedKhovanovComplex p hD R) (by omega)) ≫
          D.reducedKhovanovComplexι p hD R (j - 2) ≫
          D.khovanovComplexNu hD R h2 (j := j - 2) (j' := j) (by omega)) i) ∧
    (D.reducedKhovanovHomologyι p hD R i j ≫
      HomologicalComplex.homologyMap
        (D.khovanovComplexNu hD R h2 (j := j) (j' := j + 2) rfl ≫
          D.reducedKhovanovComplexπ p hD R (j + 2) ≫
          eqToHom (congrArg (D.reducedKhovanovComplex p hD R) (by omega))) i = 𝟙 _) ∧
    (HomologicalComplex.homologyMap
        (eqToHom (congrArg (D.reducedKhovanovComplex p hD R) (by omega)) ≫
          D.reducedKhovanovComplexι p hD R (j - 2) ≫
          D.khovanovComplexNu hD R h2 (j := j - 2) (j' := j) (by omega)) i ≫
      D.reducedKhovanovHomologyπ p hD R i j = 𝟙 _) := by
  refine ⟨D.reducedKhovanovHomology_exact_middle p hD R i j,
    D.reducedKhovanovHomology_exact_right p hD R i j,
    D.reducedKhovanovHomology_exact_left p hD R i j,
    D.reducedKhovanovHomologyδ_eq_zero_of_two_eq_zero p hD R h2 i j,
    ⟨D.khovanovHomologyCharTwoIso p hD R h2 i j⟩,
    D.khovanovHomologyCharTwoIso_hom_fst p hD R h2 i j,
    D.khovanovHomologyCharTwoIso_hom_snd p hD R h2 i j,
    D.inl_khovanovHomologyCharTwoIso_inv p hD R h2 i j,
    D.inr_khovanovHomologyCharTwoIso_inv p hD R h2 i j, ?_, ?_⟩
  · rw [← D.inl_khovanovHomologyCharTwoIso_inv p hD R h2 i j,
      ← D.khovanovHomologyCharTwoIso_hom_fst p hD R h2 i j, Category.assoc, Iso.inv_hom_id_assoc]
    exact biprod.inl_fst
  · rw [← D.inr_khovanovHomologyCharTwoIso_inv p hD R h2 i j,
      ← D.khovanovHomologyCharTwoIso_hom_snd p hD R h2 i j, Category.assoc, Iso.inv_hom_id_assoc]
    exact biprod.inr_snd

/-- Over any field `K` of characteristic `2`, unreduced Khovanov cohomology has dimension equal to
the sum of the shifted reduced Khovanov cohomology dimensions. -/
theorem shumakovitchNu_finrank_splitting {n : ℕ} (D : OrientedPDCode n)
    (p : D.toPDCode.Mark) (hD : D.toPDCode.IsPlanar) (K : Type u) [Field K] [CharP K 2]
    (i j : ℤ) :
    Module.finrank K (D.khovanovHomology hD K i j) =
      Module.finrank K (D.reducedKhovanovHomology p hD K i (j + 1)) +
        Module.finrank K (D.reducedKhovanovHomology p hD K i (j - 1)) := by
  rw [(D.khovanovHomologyCharTwoIsoOfCharTwo p hD K i j).toLinearEquiv.finrank_eq]
  exact ModuleCat.finrank_biprod _ _

/-- **Reduced Khovanov–Jones graded Euler characteristic package**: direct Jones categorification,
loop-factor relation to unreduced Khovanov Euler characteristic, mark independence, and agreement
with the quotient-model homology Euler characteristic. -/
theorem reducedKhovanov_gradedEulerChar_jones {n : ℕ} (D : OrientedPDCode n)
    (p : D.toPDCode.Mark) (hD : D.toPDCode.IsPlanar)
    (R : Type u) [CommRing R] [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{u} R] :
    D.reducedKhovanovEulerChar p hD R =
      LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹])
        (-LaurentPolynomial.genericUnit ℤ) D.jonesPolynomial ∧
    (T 1 + T (-1)) * D.reducedKhovanovEulerChar p hD R = D.khovanovEulerChar hD R ∧
    (∀ p' : D.toPDCode.Mark,
      D.reducedKhovanovEulerChar p hD R = D.reducedKhovanovEulerChar p' hD R) ∧
    (∀ j : ℤ,
      (D.reducedKhovanovQuotientComplex p hD R j).homologyEulerChar =
        (D.reducedKhovanovEulerChar p hD R).coeff j) :=
  ⟨D.reducedKhovanovEulerChar_eq_eval₂_jonesPolynomial p hD R,
   D.mul_reducedKhovanovEulerChar_eq_khovanovEulerChar p hD R,
   fun p' ↦ D.reducedKhovanovEulerChar_eq_of_mark p hD R p',
   fun j ↦ (HomologicalComplex.homologyEulerChar_eq_of_iso
     (D.reducedKhovanovQuotientIso p hD R j)).trans
     (D.coeff_reducedKhovanovEulerChar p hD R j).symm⟩

end ShumakovitchNuBridge

/-! ### 4. Explicit unknot and trefoil bigraded grid–Khovanov comparisons -/

section UnknotTrefoilComparisons

/-- Planarity of the crossing-free unknot PD-code. -/
theorem unknot_isPlanar (o : Bool) : (OrientedPDCode.unknot o).toPDCode.IsPlanar :=
  PDCode.isPlanar_of_zero _

/-- Planarity of the standard three-crossing right-handed trefoil PD-code. -/
theorem rightHandedTrefoil_isPlanar : rightHandedTrefoilPDCode.toPDCode.IsPlanar :=
  isPlanar_rightHandedTrefoilPDCode

/-- **Explicit unknot witness comparing `GridDiagram.twoByTwo` and `OrientedPDCode.unknot o`**:
verifies diagonal transpose self-duality, total dimension `2`, Poincaré series `W`, state
bigradings `(0, 0)` and `(-1, -1)`, reduced and unreduced Khovanov Euler characteristics, and
degreewise dimensions over `ZMod 2`. -/
theorem twoByTwoUnknot_gridKhovanov_witness (o : Bool)
    (hU : (OrientedPDCode.unknot o).toPDCode.IsPlanar := unknot_isPlanar o) :
    GridDiagram.twoByTwo.transpose = GridDiagram.twoByTwo ∧
    Module.finrank (ZMod 2) GridDiagram.twoByTwo.fullyBlockedHomology = 2 ∧
    OddComponentGridDiagram.twoByTwo.bigradedFullyBlockedHomologyPoincareSeries = Bigraded.W ∧
    OddComponentGridDiagram.twoByTwo.bidegree GridState.twoByTwoSwap = (0, 0) ∧
    OddComponentGridDiagram.twoByTwo.bidegree GridState.twoByTwoId = (-1, -1) ∧
    (OrientedPDCode.unknot o).reducedKhovanovEulerChar (OrientedPDCode.unknotMark o) hU (ZMod 2) =
      1 ∧
    (OrientedPDCode.unknot o).khovanovEulerChar hU (ZMod 2) = T 1 + T (-1) ∧
    Module.finrank (ZMod 2)
      ((OrientedPDCode.unknot o).reducedKhovanovHomology
        (OrientedPDCode.unknotMark o) hU (ZMod 2) 0 0) = 1 ∧
    Module.finrank (ZMod 2) ((OrientedPDCode.unknot o).khovanovHomology hU (ZMod 2) 0 1) = 1 ∧
    Module.finrank (ZMod 2) ((OrientedPDCode.unknot o).khovanovHomology hU (ZMod 2) 0 (-1)) = 1 ∧
    Module.finrank (ZMod 2) ((OrientedPDCode.unknot o).khovanovHomology hU (ZMod 2) 0 1) +
      Module.finrank (ZMod 2) ((OrientedPDCode.unknot o).khovanovHomology hU (ZMod 2) 0 (-1)) =
      Module.finrank (ZMod 2) GridDiagram.twoByTwo.fullyBlockedHomology := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htr : GridDiagram.twoByTwo.transpose = GridDiagram.twoByTwo := by
    ext c <;> simp only [GridDiagram.transpose_O, GridDiagram.transpose_X,
      GridState.transpose_apply] <;>
      fin_cases c <;> decide
  have hfb : Module.finrank (ZMod 2) GridDiagram.twoByTwo.fullyBlockedHomology = 2 :=
    GridDiagram.finrank_fullyBlockedHomology_of_two GridDiagram.twoByTwo
  have hred : (OrientedPDCode.unknot o).reducedKhovanovEulerChar
      (OrientedPDCode.unknotMark o) hU (ZMod 2) = 1 := by
    rw [(OrientedPDCode.unknot o).reducedKhovanovEulerChar_eq_eval₂_jonesPolynomial
      (OrientedPDCode.unknotMark o) hU (ZMod 2), OrientedPDCode.jonesPolynomial_unknot o, map_one]
  have hunred : (OrientedPDCode.unknot o).khovanovEulerChar hU (ZMod 2) = T 1 + T (-1) := by
    have hcc : 0 < (OrientedPDCode.unknot o).toPDCode.componentCount := by
      rw [PDCode.componentCount_eq, PDCode.crossingComponentCount_eq_zero, zero_add,
        ← OrientedPDCode.card_crossinglessComponents, OrientedPDCode.crossinglessComponents_unknot,
        Multiset.card_singleton]
      norm_num
    rw [(OrientedPDCode.unknot o).khovanovEulerChar_eq_mul_eval₂_jonesPolynomial hU (ZMod 2) hcc,
      OrientedPDCode.jonesPolynomial_unknot o, map_one, mul_one]
  have hr00 : Module.finrank (ZMod 2)
      ((OrientedPDCode.unknot o).reducedKhovanovHomology
        (OrientedPDCode.unknotMark o) hU (ZMod 2) 0 0) = 1 :=
    (OrientedPDCode.reducedKhovanovHomologyUnknotIso (ZMod 2) o
      (OrientedPDCode.unknotMark o) hU).toLinearEquiv.finrank_eq.trans
      (ModuleCat.finrank_of_self (ZMod 2))
  have hk01 : Module.finrank (ZMod 2)
      ((OrientedPDCode.unknot o).khovanovHomology hU (ZMod 2) 0 1) = 1 :=
    (OrientedPDCode.khovanovComplexHomologyUnknotIso (ZMod 2) o hU
      (.inl rfl)).toLinearEquiv.finrank_eq.trans (ModuleCat.finrank_of_self (ZMod 2))
  have hk0m1 : Module.finrank (ZMod 2)
      ((OrientedPDCode.unknot o).khovanovHomology hU (ZMod 2) 0 (-1)) = 1 :=
    (OrientedPDCode.khovanovComplexHomologyUnknotIso (ZMod 2) o hU
      (.inr rfl)).toLinearEquiv.finrank_eq.trans (ModuleCat.finrank_of_self (ZMod 2))
  refine ⟨htr, hfb, OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_twoByTwo,
    OddComponentGridDiagram.bidegree_twoByTwo_twoByTwoSwap,
    OddComponentGridDiagram.bidegree_twoByTwo_twoByTwoId, hred, hunred, hr00, hk01, hk0m1, ?_⟩
  omega

/-- Canonical mark on the arc of half-edge `0` of `TauCeti.rightHandedTrefoilPDCode`. -/
def rightHandedTrefoilMark : rightHandedTrefoilPDCode.toPDCode.Mark :=
  PDCode.Mark.onArc rightHandedTrefoilPDCode.toPDCode 0

/-- Definitional unfolding of `rightHandedTrefoilMark`. -/
theorem rightHandedTrefoilMark_def :
    rightHandedTrefoilMark = PDCode.Mark.onArc rightHandedTrefoilPDCode.toPDCode 0 :=
  (rfl)

/-- **Reduced Khovanov Euler characteristic of the right-handed trefoil**: over any nontrivial
Noetherian commutative ring `R` satisfying `HasRankNullity`,
`χ_q Kh_red(D_tref, p_0; R) = T² + T⁶ - T⁸`. -/
theorem reducedKhovanovEulerChar_rightHandedTrefoil
    (R : Type u) [CommRing R] [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{u} R]
    (hPlanar : rightHandedTrefoilPDCode.toPDCode.IsPlanar := rightHandedTrefoil_isPlanar) :
    rightHandedTrefoilPDCode.reducedKhovanovEulerChar rightHandedTrefoilMark hPlanar R =
      T 2 + T 6 - T 8 := by
  rw [rightHandedTrefoilPDCode.reducedKhovanovEulerChar_eq_eval₂_jonesPolynomial
      rightHandedTrefoilMark hPlanar R, jonesPolynomial_rightHandedTrefoilPDCode]
  simp only [map_add, map_sub, eval₂_T, Even.neg_zpow (by decide : Even (2 : ℤ)),
    Even.neg_zpow (by decide : Even (6 : ℤ)), Even.neg_zpow (by decide : Even (8 : ℤ)),
    genericUnit_zpow_val]

/-- The reduced Khovanov Euler characteristic separates the right-handed trefoil from the
crossing-free unknot over every nontrivial Noetherian commutative ring with `HasRankNullity`. -/
theorem reducedKhovanovEulerChar_rightHandedTrefoil_ne_unknot
    (R : Type u) [CommRing R] [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{u} R]
    (o : Bool)
    (hPlanar : rightHandedTrefoilPDCode.toPDCode.IsPlanar := rightHandedTrefoil_isPlanar)
    (hU : (OrientedPDCode.unknot o).toPDCode.IsPlanar := unknot_isPlanar o) :
    rightHandedTrefoilPDCode.reducedKhovanovEulerChar rightHandedTrefoilMark hPlanar R ≠
      (OrientedPDCode.unknot o).reducedKhovanovEulerChar
        (OrientedPDCode.unknotMark o) hU R := by
  intro heq
  have h2 := congrArg (fun f : ℤ[T;T⁻¹] ↦ f.coeff 2) heq
  rw [reducedKhovanovEulerChar_rightHandedTrefoil R hPlanar,
    (OrientedPDCode.unknot o).reducedKhovanovEulerChar_eq_eval₂_jonesPolynomial
      (OrientedPDCode.unknotMark o) hU R,
    OrientedPDCode.jonesPolynomial_unknot o, map_one] at h2
  simp at h2

/-- **Explicit trefoil grid–Khovanov comparison**: pairs the exact fully blocked grid homology
Euler characteristic `(1 - T⁻²)⁴ (T² - 1 + T⁻²)` of `GridDiagram.torusLink 1 2` with the reduced
and unreduced Khovanov Euler characteristics `T² + T⁶ - T⁸` and `T + T³ + T⁵ - T⁹` of
`rightHandedTrefoilPDCode`. -/
theorem trefoil_grid_reducedKhovanov_comparison
    (R : Type u) [CommRing R] [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{u} R]
    (hPlanar : rightHandedTrefoilPDCode.toPDCode.IsPlanar := rightHandedTrefoil_isPlanar) :
    (GridDiagram.isKnot_torusLink_one_two.toOddComponentGridDiagram).gradedHomologyEulerChar =
      (1 - T (-2)) ^ 4 * (T 2 - 1 + T (-2)) ∧
    rightHandedTrefoilPDCode.reducedKhovanovEulerChar rightHandedTrefoilMark hPlanar R =
      T 2 + T 6 - T 8 ∧
    rightHandedTrefoilPDCode.khovanovEulerChar hPlanar R = T 1 + T 3 + T 5 - T 9 ∧
    (T 1 + T (-1)) *
        rightHandedTrefoilPDCode.reducedKhovanovEulerChar rightHandedTrefoilMark hPlanar R =
      rightHandedTrefoilPDCode.khovanovEulerChar hPlanar R :=
  ⟨OddComponentGridDiagram.gradedHomologyEulerChar_torusLink_one_two,
   reducedKhovanovEulerChar_rightHandedTrefoil R hPlanar,
   OrientedPDCode.khovanovEulerChar_rightHandedTrefoilPDCode R hPlanar,
   rightHandedTrefoilPDCode.mul_reducedKhovanovEulerChar_eq_khovanovEulerChar
     rightHandedTrefoilMark hPlanar R⟩

end UnknotTrefoilComparisons

end KnotTheory.GridXHomotopyKhovanovInterop
