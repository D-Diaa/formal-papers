module

public import PaperLib.Meta.Megatheorem
public import PaperLib.KnotTheory.FloerHomology.GridRealization.Basic
public import PaperLib.KnotTheory.FloerHomology.GridRealization.Bigraded
public import PaperLib.KnotTheory.FloerHomology.GridRealization.Polygon
public import TauCeti.KnotTheory.Grid.Homology.Series.SimplyBlocked
public import TauCeti.KnotTheory.Grid.TorusLink.Basic
public import TauCeti.KnotTheory.Grid.Unknot.PoincareSeries
public import TauCeti.KnotTheory.SeifertSurface.Basic
public import TauCeti.KnotTheory.TorusKnot

import PaperLib.KnotTheory.FloerHomology.PropertyP.TrefoilGroup
import TauCeti.KnotTheory.Grid.Homology.Commutation.Bigraded
import TauCeti.KnotTheory.Grid.SmallGrid.SimplyBlocked.Series
import TauCeti.KnotTheory.Grid.Stabilization.SimplyBlocked.Bigraded
import TauCeti.KnotTheory.Grid.TorusLink.Homology
import TauCeti.KnotTheory.Grid.XHomotopy.SimplyBlocked

/-!
# Ozsváth–Szabó Knot Genus Detection and Ghiggini–Ni Fiberedness Detection

This module records two classical theorems of Heegaard Floer knot homology in their combinatorial
grid-homology formulation
(`TauCeti.GridDiagram.IsKnot.bigradedSimplyBlockedHomologyPoincareSeries`), together with
unconditional base-case computations, hypothesis-sharpness counterexamples, and formal
consequences under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Ozsváth–Szabó Knot Genus Detection (2004)**
   (`PaperLib.KnotTheory.FloerHomology.GenusFiberedness.ozsvathSzabo_knotGenus_detection`):
   for every knot grid diagram `G` presenting a smooth knot `K : S¹ → S³`
   (`GridDiagram.IsKnot.Presents hG K`), every blocked column `i`, and every field `R` of
   characteristic `2`, the Seifert genus `seifertGenus K` is finite and equals the maximal
   supported Alexander degree `Bigraded.maxAlexanderDegree` of the simply blocked grid homology
   Poincaré series `hG.bigradedSimplyBlockedHomologyPoincareSeries R i`.
2. **Ozsváth–Szabó (2005) / Ghiggini (2008) / Ni (2007) Fiberedness Detection**
   (`PaperLib.KnotTheory.FloerHomology.GenusFiberedness.ozsvathSzabo_ni_fiberedness_detection`):
   under the same hypotheses, `K` is a fibered knot
   (`PaperLib.KnotTheory.FloerHomology.IsFiberedKnot`) if and only if the top-Alexander-degree
   dimension `Bigraded.topAlexanderDim` of `hG.bigradedSimplyBlockedHomologyPoincareSeries R i`
   equals `1`.

Before introducing either `megatheorem`, Part 1 establishes unconditional base-case computations
and sharpness counterexamples under standard Lean axioms:

* **Simply blocked Poincaré series of standard unknot grids**: by induction on `n` via south-west
  `X`-stabilization (`bigradedSimplyBlockedHomologyPoincareSeries_stabilizeX`) and column
  commutation (`bigradedSimplyBlockedHomologyPoincareSeries_swapColumns`), every standard unknot
  grid `GridDiagram.unknot n` of size `n + 2` has simply blocked Poincaré series `1` at column `0`
  (`bigradedSimplyBlockedHomologyPoincareSeries_unknot`). Combining this with
  `PaperLib.KnotTheory.FloerHomology.presents_unknot_twoByTwo`, `TauCeti.seifertGenus_unknot`,
  and `PaperLib.KnotTheory.FloerHomology.isFiberedKnot_unknot` yields direct base-case witnesses
  on `unknot` and on every ambient diffeomorphism image `unknot.transDiffeomorph φ`.
* **Exact top Alexander degree of torus knot grids**: for every coprime pair `(p + 1, q + 1)`,
  every column `i`, and every field `R` of characteristic `2`, the `X`-marking state `G.X` of
  `GridDiagram.torusLink p q` has maximal Alexander degree `p * q / 2` among all grid states and
  survives as a nonzero homogeneous class in simply blocked grid homology, giving
  `Bigraded.maxAlexanderDegree = p * q / 2` (`maxAlexanderDegree_torusLink`), specialized to `1`
  on the `5 × 5` trefoil grid and `3` on the `7 × 7` `(3, 4)` torus knot grid.
* **Sharpness counterexamples**:
  1. Dropping `GridDiagram.IsKnot.Presents hG K` in genus detection fails on
     `GridDiagram.torusLink 1 2` versus `unknot` (`1 ≠ 0`), and `GridDiagram.twoByTwo` does not
     present `rightHandedTrefoil`.
  2. Replacing simply blocked `G-hat` by fully blocked `GH~` on `GridDiagram.unknot n` multiplies
     total dimension to `2 ^ (n + 1) ≠ 1`, destroying total-rank detection
     (`Bigraded.totalDim = 1`) even though `maxAlexanderDegree` and `topAlexanderDim` are preserved
     by tensoring with `Bigraded.W ^ (n + 1)`.
  3. The Alexander-graded Euler characteristic alone cannot detect genus or fiberedness:
     `alexOneGenusOneSeries` has `euler = 1` yet `maxAlexanderDegree = 1` and
     `topAlexanderDim = 2`, and `fiveTwoKnotSeries` models a genus-`1` non-fibered knot
     with top Alexander rank `2 ≠ 1` and total dimension `7`.

Part 3 derives `@[megatheorem_corollary]` consequences including finiteness of `seifertGenus`,
nonvanishing and grid-presentation invariance of `maxAlexanderDegree` and `topAlexanderDim = 1`,
genus-zero and fiberedness criteria, Alexander-slice and Euler-characteristic genus lower bounds,
and exact Seifert genus `p * q / 2` and non-unknottedness for every smooth knot presented by a
nontrivial torus knot grid.

## Main definitions

All public declarations live in `namespace PaperLib.KnotTheory.FloerHomology.GenusFiberedness`.

* `alexOneGenusOneSeries`: model bigraded Poincaré series with trivial Alexander-graded Euler
  characteristic `1`, maximal Alexander degree `1`, and top Alexander dimension `2`.
* `fiveTwoKnotSeries`: model bigraded Poincaré series for the non-fibered genus-`1` twist knot
  `5₂`.

## Main results

### Unconditional results (standard Lean axioms)

* `bigradedSimplyBlockedHomologyPoincareSeries_unknot`: simply blocked Poincaré series of
  `GridDiagram.unknot n` (at blocked column `0`) equals `1` for all `n`.
* `maxAlexanderDegree_twoByTwo`, `topAlexanderDim_twoByTwo`, `totalDim_twoByTwo`,
  `maxAlexanderDegree_unknot_grid`, `topAlexanderDim_unknot_grid`, `totalDim_unknot_grid`:
  Alexander-degree and rank computations on standard unknot grids.
* `not_presents_rightHandedTrefoil_twoByTwo`: negative witness refuting `Presents` on
  `(twoByTwo, rightHandedTrefoil)`.
* `alexanderDim_torusLink_eq_zero_of_gt`, `alexanderDim_torusLink_top_pos`,
  `maxAlexanderDegree_torusLink`, `maxAlexanderDegree_torusLink_one_two`,
  `maxAlexanderDegree_torusLink_two_three`: exact top Alexander degree `p * q / 2` for all
  torus knot grids `GridDiagram.torusLink p q`.
* `genus_detection_sharpness_drop_presents`, `fullyBlocked_unknot_sharpness`,
  `alexOneGenusOneSeries_def`, `euler_alexOneGenusOneSeries`,
  `maxAlexanderDegree_alexOneGenusOneSeries`, `topAlexanderDim_alexOneGenusOneSeries`,
  `fiveTwoKnotSeries_def`, `maxAlexanderDegree_fiveTwoKnotSeries`,
  `topAlexanderDim_fiveTwoKnotSeries`, `totalDim_fiveTwoKnotSeries`,
  `coeff_euler_fiveTwoKnotSeries_one`: hypothesis-sharpness counterexamples.

### Published `megatheorem` pillars

* `ozsvathSzabo_knotGenus_detection`: Ozsváth–Szabó (2004) knot genus detection in its
  combinatorial grid-homology formulation (Manolescu–Ozsváth–Szabó–Thurston 2007).
* `ozsvathSzabo_ni_fiberedness_detection`: Ozsváth–Szabó (2005) / Ghiggini (2008) /
  Ni (2007) fiberedness detection in its combinatorial grid-homology formulation.

### `@[megatheorem_corollary]` consequences

* `seifertGenus_lt_top_of_presents`,
  `bigradedSimplyBlockedHomologyPoincareSeries_ne_zero_of_presents`,
  `maxAlexanderDegree_eq_seifertGenus_of_presents`,
  `maxAlexanderDegree_eq_of_presents_both`,
  `topAlexanderDim_eq_one_iff_of_presents_both`,
  `seifertGenus_eq_zero_iff_maxAlexanderDegree_eq_zero`,
  `isFiberedKnot_of_totalDim_eq_one`,
  `seifertGenus_eq_zero_and_isFiberedKnot_of_poincareSeries_eq_one`,
  `not_isFiberedKnot_of_topAlexanderDim_ne_one`,
  `le_seifertGenus_of_alexanderDim_ne_zero`,
  `le_seifertGenus_of_coeff_gradedSimplyBlockedHomologyEulerChar_ne_zero`,
  `seifertGenus_eq_of_presents_torusLink`,
  `seifertGenus_eq_one_of_presents_torusLink_one_two`,
  `not_presents_torusLink_unknot`,
  `not_smoothAmbientIsotopic_unknot_of_presents_torusLink`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and genus bounds*, *Geom. Topol.* **8** (2004),
  311–334, Theorem 1.2, `doi:10.2140/gt.2004.8.311` (`arXiv:math/0311496`).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and knot invariants*, *Adv. Math.* **186** (2004),
  no. 1, 58–116, `doi:10.1016/j.aim.2003.05.001` (`arXiv:math/0209056`).
* C. Manolescu, P. Ozsváth, Z. Szabó, and D. Thurston, *On combinatorial link Floer homology*,
  *Geom. Topol.* **11** (2007), 2339–2412, Theorem 1.2, `doi:10.2140/gt.2007.11.2339`
  (`arXiv:math/0610559`).
* P. S. Ozsváth, A. I. Stipsicz, and Z. Szabó, *Grid Homology for Knots and Links*, Mathematical
  Surveys and Monographs **208**, American Mathematical Society, Providence, RI, 2015,
  `doi:10.1090/surv/208`.
* P. Ozsváth and Z. Szabó, *Heegaard Floer homology and contact structures*, *Duke Math. J.*
  **129** (2005), no. 1, 39–61, `doi:10.1215/S0012-7094-04-12912-4` (`arXiv:math/0210127`).
* P. Ghiggini, *Knot Floer homology detects genus-one fibred knots*, *Amer. J. Math.* **130**
  (2008), no. 5, 1151–1169, `doi:10.1353/ajm.0.0016` (`arXiv:math/0603445`).
* Y. Ni, *Knot Floer homology detects fibred knots*, *Invent. Math.* **170** (2007), no. 3,
  577–608, Theorem 1.1, `doi:10.1007/s00222-007-0075-9` (`arXiv:math/0607156`).
-/

public section

noncomputable section

open Metric MvPolynomial Set Topology
open scoped Manifold ContDiff

namespace PaperLib.KnotTheory.FloerHomology.GenusFiberedness

open TauCeti PaperLib.KnotTheory.FloerHomology

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-! ### Part 1: Unconditional base-case witnesses and sharpness counterexamples -/

section UnknotBaseCases

private theorem bigradedSimplyBlockedHomologyPoincareSeries_congr {n : ℕ}
    {G₁ G₂ : GridDiagram n} (hG₁ : G₁.IsKnot) (hG₂ : G₂.IsKnot) (h : G₁ = G₂)
    (R : Type*) [Field R] [CharP R 2] (i : Fin n) :
    hG₁.bigradedSimplyBlockedHomologyPoincareSeries R i =
      hG₂.bigradedSimplyBlockedHomologyPoincareSeries R i := by
  subst h
  rfl

/-- **Simply blocked Poincaré series of every standard unknot grid**: for every `n : ℕ` and every
field `R` of characteristic `2`, the standard unknot grid `GridDiagram.unknot n` of size `n + 2`
(blocking column `0`) has simply blocked grid homology Poincaré series `1`, concentrated with rank
`1` in bidegree `(0, 0)`. -/
theorem bigradedSimplyBlockedHomologyPoincareSeries_unknot (n : ℕ) (R : Type*)
    [Field R] [CharP R 2] :
    (GridDiagram.isKnot_unknot n).bigradedSimplyBlockedHomologyPoincareSeries R 0 = 1 := by
  induction n with
  | zero =>
    rw [bigradedSimplyBlockedHomologyPoincareSeries_congr (GridDiagram.isKnot_unknot 0)
      GridDiagram.twoByTwo.isKnot_of_two GridDiagram.unknot_zero R 0]
    exact GridDiagram.bigradedSimplyBlockedHomologyPoincareSeries_twoByTwo R
  | succ n ih =>
    let G := GridDiagram.unknot n
    let hG : G.IsKnot := GridDiagram.isKnot_unknot n
    let G_stab := G.stabilizeX (0 : Fin (n + 2)).castSucc (G.X 0).castSucc 0
    let hG_stab : G_stab.IsKnot := (GridDiagram.isKnot_stabilizeX G _ _ 0).mpr hG
    have hstab : hG_stab.bigradedSimplyBlockedHomologyPoincareSeries R
        (Fin.succAbove (0 : Fin (n + 2)).castSucc 0) =
        hG.bigradedSimplyBlockedHomologyPoincareSeries R 0 :=
      hG.bigradedSimplyBlockedHomologyPoincareSeries_stabilizeX 0 0 R
    have h01 : (0 : Fin (n + 3)) ≠ finRotate (n + 3) 0 := by
      rw [← Fin.castSucc_zero, Fin.finRotate_castSucc]
      exact Fin.castSucc_lt_succ.ne
    have hX0 : G_stab.X 0 = finRotate (n + 3) (G_stab.O 0) := by
      change G_stab.X (0 : Fin (n + 2)).castSucc =
        finRotate (n + 3) (G_stab.O (0 : Fin (n + 2)).castSucc)
      dsimp only [G_stab]
      rw [GridDiagram.stabilizeX_castSucc_X, GridDiagram.stabilizeX_O,
        GridState.insertPoint_apply_newColumn, ← Fin.succAbove_succ_self (0 : Fin (n + 2)),
        GridState.insertPoint_apply_succAbove, Fin.succAbove_castSucc_self, Fin.finRotate_castSucc]
    have hNI : G_stab.ColumnsNoninterleaving 0 (finRotate (n + 3) 0) :=
      GridDiagram.columnsNoninterleaving_of_X_eq_finRotate_O G_stab hX0 _
    let C : GridDiagram.ColumnCommutationData G_stab :=
      GridDiagram.ColumnCommutationData.ofNoninterleaving (G := G_stab) 0 h01 hNI
    have hCcol : C.column = 0 :=
      GridDiagram.ColumnCommutationData.ofNoninterleaving_column 0 h01 hNI
    have hrot0 : finRotate (n + 3) (0 : Fin (n + 3)) = 1 := by
      change finRotate (n + 3) (0 : Fin (n + 2)).castSucc = (0 : Fin (n + 2)).succ
      exact Fin.finRotate_castSucc (0 : Fin (n + 2))
    have hswapEq : G_stab.swapColumns C.column (finRotate (n + 3) C.column) =
        GridDiagram.unknot (n + 1) := by
      rw [hCcol, hrot0]
      dsimp only [G_stab, G]
      have hXval : ((GridDiagram.unknot n).X 0).castSucc = (1 : Fin (n + 3)) := by
        rw [GridDiagram.unknot_X_apply_eq_add_one, zero_add]
        rfl
      rw [← Fin.castSucc_zero, show (1 : Fin (n + 3)) = (0 : Fin (n + 2)).succ from rfl,
        GridDiagram.stabilizeX_castSucc_swapColumns, hXval, Fin.succ_zero_eq_one,
        ← GridDiagram.unknot_succ_eq_stabilizeX]
    have hidx : Equiv.swap C.column (finRotate (n + 3) C.column)
        (Fin.succAbove (0 : Fin (n + 2)).castSucc 0) = (0 : Fin (n + 3)) := by
      rw [hCcol, hrot0]
      have hsucc : Fin.succAbove (0 : Fin (n + 2)).castSucc (0 : Fin (n + 2)) =
          (1 : Fin (n + 3)) := by
        ext; simp [Fin.succAbove]
      rw [hsucc, Equiv.swap_apply_right]
    have hcomm := hG_stab.bigradedSimplyBlockedHomologyPoincareSeries_swapColumns C
      (Fin.succAbove (0 : Fin (n + 2)).castSucc 0) R
    rw [hidx] at hcomm
    rw [← bigradedSimplyBlockedHomologyPoincareSeries_congr
      (C.isColumnCommutation.isKnot_iff.mpr hG_stab)
      (GridDiagram.isKnot_unknot (n + 1)) hswapEq R 0, hcomm, hstab, ih]

/-- On `GridDiagram.twoByTwo`, the maximal Alexander degree of simply blocked homology is `0`. -/
theorem maxAlexanderDegree_twoByTwo (R : Type*) [Field R] [CharP R 2] :
    Bigraded.maxAlexanderDegree
      (GridDiagram.twoByTwo.isKnot_of_two.bigradedSimplyBlockedHomologyPoincareSeries R 0) =
      (0 : ℤ) := by
  rw [GridDiagram.bigradedSimplyBlockedHomologyPoincareSeries_twoByTwo,
    Bigraded.maxAlexanderDegree_one]

/-- On `GridDiagram.twoByTwo`, the top Alexander-degree dimension of simply blocked homology is
`1`. -/
theorem topAlexanderDim_twoByTwo (R : Type*) [Field R] [CharP R 2] :
    Bigraded.topAlexanderDim
      (GridDiagram.twoByTwo.isKnot_of_two.bigradedSimplyBlockedHomologyPoincareSeries R 0) =
      1 := by
  rw [GridDiagram.bigradedSimplyBlockedHomologyPoincareSeries_twoByTwo,
    Bigraded.topAlexanderDim_one]

/-- On `GridDiagram.twoByTwo`, the total dimension of simply blocked homology is `1`. -/
theorem totalDim_twoByTwo (R : Type*) [Field R] [CharP R 2] :
    Bigraded.totalDim
      (GridDiagram.twoByTwo.isKnot_of_two.bigradedSimplyBlockedHomologyPoincareSeries R 0) = 1 := by
  rw [GridDiagram.bigradedSimplyBlockedHomologyPoincareSeries_twoByTwo, map_one]

/-- On `GridDiagram.unknot n`, the maximal Alexander degree of simply blocked homology is `0`. -/
theorem maxAlexanderDegree_unknot_grid (n : ℕ) (R : Type*) [Field R] [CharP R 2] :
    Bigraded.maxAlexanderDegree
      ((GridDiagram.isKnot_unknot n).bigradedSimplyBlockedHomologyPoincareSeries R 0) =
      (0 : ℤ) := by
  rw [bigradedSimplyBlockedHomologyPoincareSeries_unknot, Bigraded.maxAlexanderDegree_one]

/-- On `GridDiagram.unknot n`, the top Alexander-degree dimension of simply blocked homology is
`1`. -/
theorem topAlexanderDim_unknot_grid (n : ℕ) (R : Type*) [Field R] [CharP R 2] :
    Bigraded.topAlexanderDim
      ((GridDiagram.isKnot_unknot n).bigradedSimplyBlockedHomologyPoincareSeries R 0) = 1 := by
  rw [bigradedSimplyBlockedHomologyPoincareSeries_unknot, Bigraded.topAlexanderDim_one]

/-- On `GridDiagram.unknot n`, the total dimension of simply blocked homology is `1`. -/
theorem totalDim_unknot_grid (n : ℕ) (R : Type*) [Field R] [CharP R 2] :
    Bigraded.totalDim
      ((GridDiagram.isKnot_unknot n).bigradedSimplyBlockedHomologyPoincareSeries R 0) = 1 := by
  rw [bigradedSimplyBlockedHomologyPoincareSeries_unknot, map_one]

/-- **Base-case witness for Ozsváth–Szabó genus detection and Ghiggini–Ni fiberedness detection
on the unknot**: `GridDiagram.twoByTwo` presents `TauCeti.unknot`, which has Seifert genus `0` and
is fibered, while its simply blocked homology has maximal Alexander degree `0` and top Alexander
dimension `1`. -/
private theorem unknot_genus_and_fiberedness_base_witness (R : Type*) [Field R] [CharP R 2] :
    GridDiagram.IsKnot.Presents GridDiagram.twoByTwo.isKnot_of_two unknot ∧
      seifertGenus unknot = 0 ∧
      IsFiberedKnot (unknot : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      Bigraded.maxAlexanderDegree
        (GridDiagram.twoByTwo.isKnot_of_two.bigradedSimplyBlockedHomologyPoincareSeries R 0) =
        (0 : ℤ) ∧
      Bigraded.topAlexanderDim
        (GridDiagram.twoByTwo.isKnot_of_two.bigradedSimplyBlockedHomologyPoincareSeries R 0) =
        1 :=
  ⟨presents_unknot_twoByTwo, seifertGenus_unknot, isFiberedKnot_unknot,
    maxAlexanderDegree_twoByTwo R, topAlexanderDim_twoByTwo R⟩

/-- **Second base-case witness (ambient diffeomorphism orbit of the unknot)**: for every ambient
diffeomorphism `φ` of `S³`, the knot `unknot.transDiffeomorph φ` is presented by
`GridDiagram.twoByTwo`, has Seifert genus `0`, is fibered, and matches `maxAlexanderDegree = 0`
and `topAlexanderDim = 1`. -/
private theorem unknot_transDiffeomorph_genus_and_fiberedness_witness
    (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (R : Type*) [Field R] [CharP R 2] :
    GridDiagram.IsKnot.Presents GridDiagram.twoByTwo.isKnot_of_two (unknot.transDiffeomorph φ) ∧
      seifertGenus (unknot.transDiffeomorph φ) = 0 ∧
      IsFiberedKnot
        (unknot.transDiffeomorph φ : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      Bigraded.maxAlexanderDegree
        (GridDiagram.twoByTwo.isKnot_of_two.bigradedSimplyBlockedHomologyPoincareSeries R 0) =
        (0 : ℤ) ∧
      Bigraded.topAlexanderDim
        (GridDiagram.twoByTwo.isKnot_of_two.bigradedSimplyBlockedHomologyPoincareSeries R 0) =
        1 :=
  ⟨presents_unknot_twoByTwo.transDiffeomorph φ,
    by rw [seifertGenus_transDiffeomorph, seifertGenus_unknot],
    isFiberedKnot_transDiffeomorph isFiberedKnot_unknot φ,
    maxAlexanderDegree_twoByTwo R, topAlexanderDim_twoByTwo R⟩

end UnknotBaseCases

section TorusGridExactDegree

private lemma alexanderℤ_torusLink_X_eq {p q : ℕ} (h : (p + 1).Coprime (q + 1)) :
    ((GridDiagram.isKnot_torusLink_iff p q).mpr h).toOddComponentGridDiagram.alexanderℤ
        (GridDiagram.torusLink p q).X =
      ((p * q / 2 : ℕ) : ℤ) := by
  have h2 := GridDiagram.two_mul_alexanderℤ_torusLink_X h
  omega

private lemma bigradedHatHomologyPiece_torusLink_eq_bot_of_gt {p q : ℕ}
    (h : (p + 1).Coprime (q + 1)) (R : Type*) [Field R] [CharP R 2]
    (i : Fin (p + 1 + (q + 1))) {m b : ℤ} (hb : ((p * q / 2 : ℕ) : ℤ) < b) :
    ((GridDiagram.isKnot_torusLink_iff p q).mpr
      h).toOddComponentGridDiagram.bigradedHatHomologyPiece R i (m, b) = ⊥ := by
  let hG := (GridDiagram.isKnot_torusLink_iff p q).mpr h
  let H := hG.toOddComponentGridDiagram
  rw [Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨z, hz, rfl⟩ := (H.mem_bigradedHatHomologyPiece_iff R i).mp hy
  have hz0 : (GridDiagram.torusLink p q).simplyBlockedChainEquiv R i z = 0 := by
    by_contra hne
    obtain ⟨x, hx⟩ := Finsupp.ne_iff.mp hne
    obtain ⟨e, he⟩ := (MvPolynomial.support_nonempty (p :=
      (GridDiagram.torusLink p q).simplyBlockedChainEquiv R i z x)).mpr (by simpa using hx)
    have hdeg := (H.mem_bigradedChainHatPiece.mp hz) x e he
    have ha : H.alexanderℤ x - (e.degree : ℤ) = b := by
      have hsnd := congrArg Prod.snd hdeg
      simpa only [Prod.snd_sub, OddComponentGridDiagram.bidegree_snd] using hsnd
    have hle : H.alexanderℤ x ≤ ((p * q / 2 : ℕ) : ℤ) := by
      rw [← alexanderℤ_torusLink_X_eq h]
      exact GridDiagram.alexanderℤ_le_torusLink_X h x
    omega
  have hz_zero : z = 0 :=
    Subtype.ext (((GridDiagram.torusLink p q).simplyBlockedChainEquiv R i).injective
      (hz0.trans (map_zero _).symm))
  rw [hz_zero, map_zero]
  rfl

/-- On every torus knot grid `GridDiagram.torusLink p q`, all Alexander slices strictly above
`p * q / 2` vanish in simply blocked grid homology. -/
theorem alexanderDim_torusLink_eq_zero_of_gt {p q : ℕ} (h : (p + 1).Coprime (q + 1))
    (R : Type*) [Field R] [CharP R 2] (i : Fin (p + 1 + (q + 1))) {b : ℤ}
    (hb : ((p * q / 2 : ℕ) : ℤ) < b) :
    Bigraded.alexanderDim
      (((GridDiagram.isKnot_torusLink_iff p q).mpr h).bigradedSimplyBlockedHomologyPoincareSeries
        R i) b = 0 := by
  rw [Bigraded.alexanderDim_eq_zero_iff]
  intro m
  rw [GridDiagram.IsKnot.coeff_bigradedSimplyBlockedHomologyPoincareSeries,
    bigradedHatHomologyPiece_torusLink_eq_bot_of_gt h R i hb, finrank_bot]

private lemma simplyBlockedSpecialization_single_one {n : ℕ} (R : Type*) [CommSemiring R]
    (i : Fin n) (x : GridState n) :
    simplyBlockedSpecialization R i (Finsupp.single x 1 : GridChainMinus R n) =
      Finsupp.single x 1 := by
  apply Finsupp.ext
  intro y
  rw [simplyBlockedSpecialization_apply]
  by_cases hxy : y = x
  · subst hxy
    simp
  · simp [Ne.symm hxy]

private lemma decompose_X_smul_eq_zero_of_torusLink {p q : ℕ} (h : (p + 1).Coprime (q + 1))
    (R : Type*) [CommRing R] (i : Fin (p + 1 + (q + 1)))
    (u : GridChainMinus R (p + 1 + (q + 1))) :
    let H := ((GridDiagram.isKnot_torusLink_iff p q).mpr h).toOddComponentGridDiagram
    (DirectSum.decompose (H.alexanderChainMinusGrading R).piece
      ((MvPolynomial.X i : MvPolynomial (Fin (p + 1 + (q + 1))) R) • u)
      (H.alexanderℤ (GridDiagram.torusLink p q).X) :
        GridChainMinus R (p + 1 + (q + 1))) = 0 := by
  let hG := (GridDiagram.isKnot_torusLink_iff p q).mpr h
  let H := hG.toOddComponentGridDiagram
  let a₀ := H.alexanderℤ (GridDiagram.torusLink p q).X
  change (DirectSum.decompose (H.alexanderChainMinusGrading R).piece
      ((MvPolynomial.X i : MvPolynomial (Fin (p + 1 + (q + 1))) R) • u) a₀ :
        GridChainMinus R (p + 1 + (q + 1))) = 0
  induction u using DirectSum.Decomposition.inductionOn (H.alexanderChainMinusGrading R).piece with
  | zero => simp
  | add u₁ u₂ hu₁ hu₂ =>
    rw [smul_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, hu₁, hu₂,
      add_zero]
  | @homogeneous a x =>
    by_cases hx0 : (x : GridChainMinus R (p + 1 + (q + 1))) = 0
    · simp [hx0]
    · have hxmem : (x : GridChainMinus R (p + 1 + (q + 1))) ∈ H.alexanderChainMinusPiece R a := by
        simpa only [OddComponentGridDiagram.alexanderChainMinusGrading_piece] using x.2
      have ha_le : a ≤ a₀ :=
        hG.le_of_mem_alexanderChainMinusPiece_of_ne_zero (GridDiagram.alexanderℤ_le_torusLink_X h)
          hxmem hx0
      have hmem : (MvPolynomial.X i : MvPolynomial (Fin (p + 1 + (q + 1))) R) •
          (x : GridChainMinus R (p + 1 + (q + 1))) ∈
          (H.alexanderChainMinusGrading R).piece (a - 1) := by
        rw [OddComponentGridDiagram.alexanderChainMinusGrading_piece]
        exact H.X_smul_mem_alexanderChainMinusPiece i hxmem
      have hne : a - 1 ≠ a₀ := by omega
      rw [DirectSum.decompose_of_mem_ne (H.alexanderChainMinusGrading R).piece hmem hne]

/-- **Nonvanishing of the top Alexander slice of every torus knot grid**: for every coprime pair
`(p + 1, q + 1)`, every field `R` of characteristic `2`, and every column `i`, the Alexander-degree
`p * q / 2` slice of the simply blocked homology of `GridDiagram.torusLink p q` has positive
dimension (witnessed by the surviving `X`-marking cycle). -/
theorem alexanderDim_torusLink_top_pos {p q : ℕ} (h : (p + 1).Coprime (q + 1))
    (R : Type*) [Field R] [CharP R 2] (i : Fin (p + 1 + (q + 1))) :
    0 < Bigraded.alexanderDim
      (((GridDiagram.isKnot_torusLink_iff p q).mpr h).bigradedSimplyBlockedHomologyPoincareSeries
        R i) ((p * q / 2 : ℕ) : ℤ) := by
  let G := GridDiagram.torusLink p q
  let hG : G.IsKnot := (GridDiagram.isKnot_torusLink_iff p q).mpr h
  let H := hG.toOddComponentGridDiagram
  let a₀ := H.alexanderℤ G.X
  have ha₀ : a₀ = ((p * q / 2 : ℕ) : ℤ) := alexanderℤ_torusLink_X_eq h
  rw [← ha₀, Bigraded.alexanderDim_pos_iff]
  refine ⟨G.maslovOℤ G.X, ?_⟩
  rw [GridDiagram.IsKnot.coeff_bigradedSimplyBlockedHomologyPoincareSeries]
  have hdiffHat : G.simplyBlockedDifferential R i (Finsupp.single G.X 1) = 0 := by
    rw [← simplyBlockedSpecialization_single_one R i G.X,
      ← GridDiagram.simplyBlockedSpecialization_unblockedDifferential,
      G.unblockedDifferential_single_X R, map_zero]
  let zX : LinearMap.ker ((G.simplyBlockedComplex R i).d () ()).hom :=
    ⟨(G.simplyBlockedChainEquiv R i).symm (Finsupp.single G.X 1),
      (G.mem_ker_simplyBlockedComplex_d_iff R i _).mpr (by
        rw [LinearEquiv.apply_symm_apply]; exact hdiffHat)⟩
  have hzX_mem : G.simplyBlockedChainEquiv R i zX ∈
      H.bigradedChainHatPiece R i (G.maslovOℤ G.X, a₀) := by
    have heq : G.simplyBlockedChainEquiv R i zX =
        Finsupp.single G.X (MvPolynomial.monomial 0 (1 : R)) := by
      change G.simplyBlockedChainEquiv R i
          ((G.simplyBlockedChainEquiv R i).symm (Finsupp.single G.X 1)) = _
      rw [LinearEquiv.apply_symm_apply, MvPolynomial.monomial_zero', map_one]
    rw [heq]
    have hdeg := H.single_monomial_mem_bigradedChainHatPiece R i G.X 0 (1 : R)
    have hdeg0 : ((0 : {c : Fin (p + 1 + (q + 1)) // c ≠ i} →₀ ℕ).degree : ℤ) = 0 := by
      simp [Finsupp.degree]
    simpa only [hdeg0, mul_zero, show ((0 : ℤ), (0 : ℤ)) = 0 from rfl, sub_zero,
      show H.bidegree G.X = (G.maslovOℤ G.X, a₀) from
        Prod.ext (H.bidegree_fst G.X) (H.bidegree_snd G.X)] using hdeg
  let yX : (ModuleCat.restrictScalars (MvPolynomial.C :
      R →+* MvPolynomial {c : Fin (p + 1 + (q + 1)) // c ≠ i} R)).obj
        (hG.simplyBlockedHomology R i) :=
    G.oneVariableSpecializationHomologyClass R i zX
  have hyX_mem : yX ∈ H.bigradedHatHomologyPiece R i (G.maslovOℤ G.X, a₀) :=
    H.oneVariableSpecializationHomologyClass_mem_bigradedHatHomologyPiece R i hzX_mem
  have hyX_ne : yX ≠ 0 := by
    intro hzero
    change G.oneVariableSpecializationHomologyClass R i zX = 0 at hzero
    rw [G.oneVariableSpecializationHomologyClass_eq_zero_iff,
      G.mem_range_moduleCatToCycles_simplyBlockedComplex_iff] at hzero
    obtain ⟨w, hw⟩ := hzero
    have hw' : G.simplyBlockedDifferential R i w = Finsupp.single G.X 1 := by
      simpa only [zX, LinearEquiv.apply_symm_apply] using hw
    obtain ⟨b, rfl⟩ := simplyBlockedSpecialization_surjective R i w
    have hker : simplyBlockedSpecialization R i
        (G.unblockedDifferential R b - Finsupp.single G.X 1) = 0 := by
      rw [map_sub, GridDiagram.simplyBlockedSpecialization_unblockedDifferential, hw',
        simplyBlockedSpecialization_single_one, sub_self]
    obtain ⟨u, hu⟩ := (exact_X_smul_simplyBlockedSpecialization R i _).mp hker
    have hu_add :
        (MvPolynomial.X i : MvPolynomial (Fin (p + 1 + (q + 1))) R) • u +
          Finsupp.single G.X 1 = G.unblockedDifferential R b :=
      eq_sub_iff_add_eq.mp hu
    have hdec := congrArg (fun c : GridChainMinus R (p + 1 + (q + 1)) ↦
      (DirectSum.decompose (H.alexanderChainMinusGrading R).piece c a₀ :
        GridChainMinus R (p + 1 + (q + 1)))) hu_add
    have hX_mem : (Finsupp.single G.X 1 : GridChainMinus R (p + 1 + (q + 1))) ∈
        (H.alexanderChainMinusGrading R).piece a₀ := by
      have h1 := H.single_one_mem_bigradedChainMinusPiece R G.X
      have hle := H.bigradedChainMinusPiece_le_alexanderChainMinusPiece R (H.bidegree G.X).1
        (H.bidegree G.X).2
      have hmem := hle (by rw [Prod.mk.eta]; exact h1)
      simpa only [OddComponentGridDiagram.alexanderChainMinusGrading_piece,
        OddComponentGridDiagram.bidegree_snd] using hmem
    have hdb : (DirectSum.decompose (H.alexanderChainMinusGrading R).piece
        (G.unblockedDifferential R b) a₀ : GridChainMinus R (p + 1 + (q + 1))) =
        G.unblockedDifferential R
          (DirectSum.decompose (H.alexanderChainMinusGrading R).piece b a₀ :
            GridChainMinus R (p + 1 + (q + 1))) := by
      have hhom :=
        (H.isHomogeneous_unblockedDifferential_alexanderChainMinusGrading R).map_decompose a₀ b
      rw [add_zero] at hhom
      exact hhom.symm
    have hsingle : (DirectSum.decompose (H.alexanderChainMinusGrading R).piece
        (Finsupp.single G.X 1 : GridChainMinus R (p + 1 + (q + 1))) a₀ :
          GridChainMinus R (p + 1 + (q + 1))) = Finsupp.single G.X 1 := by
      rw [DirectSum.decompose_of_mem_same (H.alexanderChainMinusGrading R).piece hX_mem]
    have hXu : (DirectSum.decompose (H.alexanderChainMinusGrading R).piece
        ((MvPolynomial.X i : MvPolynomial (Fin (p + 1 + (q + 1))) R) • u) a₀ :
          GridChainMinus R (p + 1 + (q + 1))) = 0 :=
      decompose_X_smul_eq_zero_of_torusLink h R i u
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, hXu, hsingle, zero_add,
      hdb] at hdec
    have hrange : (MvPolynomial.monomial (0 : Fin (p + 1 + (q + 1)) →₀ ℕ) (1 : R)) •
        (Finsupp.single G.X 1 : GridChainMinus R (p + 1 + (q + 1))) ∈
        LinearMap.range (G.unblockedDifferential R) := by
      refine ⟨(DirectSum.decompose (H.alexanderChainMinusGrading R).piece b a₀ :
        GridChainMinus R (p + 1 + (q + 1))), ?_⟩
      rw [MvPolynomial.monomial_zero', map_one, one_smul]
      exact hdec.symm
    exact G.monomial_smul_single_notMem_range R
      GridDiagram.even_card_unblockedRectangles_torusLink_X 0 hrange
  have : Module.Finite R ((ModuleCat.restrictScalars (MvPolynomial.C :
      R →+* MvPolynomial {c : Fin (p + 1 + (q + 1)) // c ≠ i} R)).obj
        (hG.simplyBlockedHomology R i)) :=
    hG.finite_restrictScalars_simplyBlockedHomology R i
  have : Nontrivial (H.bigradedHatHomologyPiece R i (G.maslovOℤ G.X, a₀)) :=
    ⟨⟨⟨yX, hyX_mem⟩, 0, fun heq ↦ hyX_ne (congrArg Subtype.val heq)⟩⟩
  exact (Module.finrank_pos (R := R)
    (M := H.bigradedHatHomologyPiece R i (G.maslovOℤ G.X, a₀))).ne'

/-- **Maximal Alexander degree of every torus knot grid**: for every coprime pair
`(p + 1, q + 1)`, every field `R` of characteristic `2`, and every column `i`, the maximal
supported Alexander degree of the simply blocked homology of `GridDiagram.torusLink p q` equals
`p * q / 2`. -/
theorem maxAlexanderDegree_torusLink {p q : ℕ} (h : (p + 1).Coprime (q + 1))
    (R : Type*) [Field R] [CharP R 2] (i : Fin (p + 1 + (q + 1))) :
    Bigraded.maxAlexanderDegree
      (((GridDiagram.isKnot_torusLink_iff p q).mpr h).bigradedSimplyBlockedHomologyPoincareSeries
        R i) = (((p * q / 2 : ℕ) : ℤ) : WithBot ℤ) :=
  Bigraded.maxAlexanderDegree_eq_coe_iff.mpr
    ⟨(alexanderDim_torusLink_top_pos h R i).ne',
      fun _ hb ↦ alexanderDim_torusLink_eq_zero_of_gt h R i hb⟩

/-- On the `5 × 5` trefoil grid `GridDiagram.torusLink 1 2`, the maximal Alexander degree of simply
blocked homology is `1`. -/
theorem maxAlexanderDegree_torusLink_one_two (R : Type*) [Field R] [CharP R 2]
    (i : Fin (1 + 1 + (2 + 1))) :
    Bigraded.maxAlexanderDegree
      (((GridDiagram.isKnot_torusLink_iff 1 2).mpr
        (by decide)).bigradedSimplyBlockedHomologyPoincareSeries R i) = (1 : ℤ) := by
  simpa using maxAlexanderDegree_torusLink (p := 1) (q := 2) (by decide) R i

/-- On the `7 × 7` `(3, 4)` torus knot grid `GridDiagram.torusLink 2 3`, the maximal Alexander
degree of simply blocked homology is `3`. -/
theorem maxAlexanderDegree_torusLink_two_three (R : Type*) [Field R] [CharP R 2]
    (i : Fin (2 + 1 + (3 + 1))) :
    Bigraded.maxAlexanderDegree
      (((GridDiagram.isKnot_torusLink_iff 2 3).mpr
        (by decide)).bigradedSimplyBlockedHomologyPoincareSeries R i) = (3 : ℤ) := by
  simpa using maxAlexanderDegree_torusLink (p := 2) (q := 3) (by decide) R i

end TorusGridExactDegree

section SharpnessCounterexamples

/-- **Sharpness counterexample 1 (dropping `GridDiagram.IsKnot.Presents hG K` in Ozsváth–Szabó
genus detection)**: on the `5 × 5` trefoil grid `GridDiagram.torusLink 1 2` and the unknot
`K = unknot`, the grid has maximal Alexander degree `1` whereas `seifertGenus unknot = 0`, so the
conclusion of genus detection fails when `GridDiagram.IsKnot.Presents hG K` is omitted. -/
theorem genus_detection_sharpness_drop_presents (R : Type*) [Field R] [CharP R 2]
    (i : Fin (1 + 1 + (2 + 1))) :
    Bigraded.maxAlexanderDegree
        (((GridDiagram.isKnot_torusLink_iff 1 2).mpr
          (by decide)).bigradedSimplyBlockedHomologyPoincareSeries R i) = (1 : ℤ) ∧
      seifertGenus unknot = 0 ∧
      ¬ ∃ g : ℕ,
        seifertGenus unknot = (g : ℕ∞) ∧
        Bigraded.maxAlexanderDegree
          (((GridDiagram.isKnot_torusLink_iff 1 2).mpr
            (by decide)).bigradedSimplyBlockedHomologyPoincareSeries R i) =
            ((g : ℤ) : WithBot ℤ) := by
  refine ⟨maxAlexanderDegree_torusLink_one_two R i, seifertGenus_unknot, ?_⟩
  rintro ⟨g, hg, hdeg⟩
  rw [seifertGenus_unknot] at hg
  have hg0 : g = 0 := by exact_mod_cast hg.symm
  rw [hg0, maxAlexanderDegree_torusLink_one_two R i] at hdeg
  norm_num at hdeg

/-- **Negative witness for `PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.Presents`**: the
standard `2 × 2` unknot grid does not present `TauCeti.rightHandedTrefoil`, because it presents
`TauCeti.unknot` whereas the right-handed trefoil and unknot complements are not homeomorphic
(`TauCeti.isEmpty_compl_homeomorph_rightHandedTrefoil_unknot`). -/
theorem not_presents_rightHandedTrefoil_twoByTwo :
    ¬ GridDiagram.IsKnot.Presents GridDiagram.twoByTwo.isKnot_of_two rightHandedTrefoil := by
  intro hpres
  obtain ⟨e₁⟩ := hpres.nonempty_compl_homeomorph
  obtain ⟨e₂⟩ := presents_unknot_twoByTwo.nonempty_compl_homeomorph
  exact isEmpty_compl_homeomorph_rightHandedTrefoil_unknot.false (e₁.symm.trans e₂)

/-- **Sharpness counterexample 2 (fully blocked vs simply blocked homology on unknot grids)**:
for every `n : ℕ`, on `GridDiagram.unknot n` (of size `n + 2`), the fully blocked grid homology
`GH~` has Poincaré series `W ^ (n + 1)` of total dimension `2 ^ (n + 1) ≠ 1`, whereas the simply
blocked grid homology `G-hat` (at blocked column `0`) has total dimension `1`. While tensoring
with `W ^ (n + 1)` preserves `Bigraded.maxAlexanderDegree` and `Bigraded.topAlexanderDim`,
replacing `G-hat` with `GH~` destroys total-rank detection (`Bigraded.totalDim = 1`). -/
theorem fullyBlocked_unknot_sharpness (n : ℕ) (R : Type*) [Field R] [CharP R 2] :
    Bigraded.totalDim
        (GridDiagram.isKnot_unknot
          n).toOddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries =
        2 ^ (n + 1) ∧
      Bigraded.totalDim
        (GridDiagram.isKnot_unknot
          n).toOddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries ≠
        1 ∧
      Bigraded.totalDim
        ((GridDiagram.isKnot_unknot n).bigradedSimplyBlockedHomologyPoincareSeries R 0) =
        1 := by
  have hfull : Bigraded.totalDim
      (GridDiagram.isKnot_unknot
        n).toOddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries =
      2 ^ (n + 1) := by
    rw [OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_unknot,
      Bigraded.totalDim_W_pow]
  have hne : 2 ^ (n + 1) ≠ 1 := by
    have : 2 ≤ 2 ^ (n + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact ⟨hfull, hfull ▸ hne, totalDim_unknot_grid n R⟩

/-- A model bigraded Poincaré series with trivial Alexander-graded Euler characteristic `1` yet
maximal Alexander degree `1` and top Alexander rank `2` (modeling a genus-`1` knot with trivial
Alexander polynomial, showing that the Alexander polynomial alone detects neither genus nor
fiberedness). -/
noncomputable def alexOneGenusOneSeries : Bigraded.Series :=
  1 + AddMonoidAlgebra.single (0, 1) 1 + AddMonoidAlgebra.single (1, 1) 1 +
    AddMonoidAlgebra.single (0, -1) 1 + AddMonoidAlgebra.single (1, -1) 1

/-- Defining formula for
`PaperLib.KnotTheory.FloerHomology.GenusFiberedness.alexOneGenusOneSeries`. -/
theorem alexOneGenusOneSeries_def :
    alexOneGenusOneSeries =
      1 + AddMonoidAlgebra.single (0, 1) 1 + AddMonoidAlgebra.single (1, 1) 1 +
        AddMonoidAlgebra.single (0, -1) 1 + AddMonoidAlgebra.single (1, -1) 1 :=
  (rfl)

/-- The Alexander-graded Euler characteristic of `alexOneGenusOneSeries` is `1`. -/
theorem euler_alexOneGenusOneSeries : Bigraded.euler alexOneGenusOneSeries = 1 := by
  simp [alexOneGenusOneSeries, map_add, map_one, Bigraded.euler_single]

/-- The maximal Alexander degree of `alexOneGenusOneSeries` is `1`. -/
theorem maxAlexanderDegree_alexOneGenusOneSeries :
    Bigraded.maxAlexanderDegree alexOneGenusOneSeries = (1 : ℤ) := by
  rw [Bigraded.maxAlexanderDegree_eq_coe_iff]
  refine ⟨?_, fun b hb ↦ ?_⟩
  · simp [alexOneGenusOneSeries]
  · simp only [alexOneGenusOneSeries, Bigraded.alexanderDim_add, Bigraded.alexanderDim_one,
      Bigraded.alexanderDim_single]
    split_ifs <;> omega

/-- The top Alexander-degree dimension of `alexOneGenusOneSeries` is `2`. -/
theorem topAlexanderDim_alexOneGenusOneSeries :
    Bigraded.topAlexanderDim alexOneGenusOneSeries = 2 := by
  rw [Bigraded.topAlexanderDim_eq_alexanderDim_of_maxAlexanderDegree_eq
    maxAlexanderDegree_alexOneGenusOneSeries]
  simp [alexOneGenusOneSeries]

/-- A model bigraded Poincaré series for the non-fibered genus-`1` twist knot `5₂`: rank `2` in
bidegree `(0, 1)`, rank `3` in `(-1, 0)`, and rank `2` in `(-2, -1)`. -/
noncomputable def fiveTwoKnotSeries : Bigraded.Series :=
  AddMonoidAlgebra.single (0, 1) 2 + AddMonoidAlgebra.single (-1, 0) 3 +
    AddMonoidAlgebra.single (-2, -1) 2

/-- Defining formula for
`PaperLib.KnotTheory.FloerHomology.GenusFiberedness.fiveTwoKnotSeries`. -/
theorem fiveTwoKnotSeries_def :
    fiveTwoKnotSeries =
      AddMonoidAlgebra.single (0, 1) 2 + AddMonoidAlgebra.single (-1, 0) 3 +
        AddMonoidAlgebra.single (-2, -1) 2 :=
  (rfl)

/-- The maximal Alexander degree of `fiveTwoKnotSeries` is `1`. -/
theorem maxAlexanderDegree_fiveTwoKnotSeries :
    Bigraded.maxAlexanderDegree fiveTwoKnotSeries = (1 : ℤ) := by
  rw [Bigraded.maxAlexanderDegree_eq_coe_iff]
  refine ⟨?_, fun b hb ↦ ?_⟩
  · simp [fiveTwoKnotSeries]
  · simp only [fiveTwoKnotSeries, Bigraded.alexanderDim_add, Bigraded.alexanderDim_single]
    split_ifs <;> omega

/-- The top Alexander-degree dimension of `fiveTwoKnotSeries` is `2` (`≠ 1`, reflecting
non-fiberedness). -/
theorem topAlexanderDim_fiveTwoKnotSeries :
    Bigraded.topAlexanderDim fiveTwoKnotSeries = 2 := by
  rw [Bigraded.topAlexanderDim_eq_alexanderDim_of_maxAlexanderDegree_eq
    maxAlexanderDegree_fiveTwoKnotSeries]
  simp [fiveTwoKnotSeries]

/-- The total dimension of `fiveTwoKnotSeries` is `7`. -/
theorem totalDim_fiveTwoKnotSeries : Bigraded.totalDim fiveTwoKnotSeries = 7 := by
  simp [fiveTwoKnotSeries, map_add]

/-- The leading `T¹` coefficient of the Alexander-graded Euler characteristic of
`fiveTwoKnotSeries` is `2`. -/
theorem coeff_euler_fiveTwoKnotSeries_one :
    (Bigraded.euler fiveTwoKnotSeries).coeff 1 = 2 := by
  simp only [fiveTwoKnotSeries, map_add, Bigraded.euler_single, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.coeff_single, zero_add, Finsupp.single_apply]
  norm_num

end SharpnessCounterexamples

/-! ### Part 2: Canonical `megatheorem` pillars -/

section Megatheorems

/-- **Ozsváth–Szabó Knot Genus Detection Theorem (2004)**: for any knot grid diagram `G` presenting
a smooth knot `K : S¹ → S³`, any blocked column `i`, and any field `R` of characteristic `2`, the
Seifert genus of `K` is finite and equals the maximal supported Alexander degree of the simply
blocked grid homology `G-hat(G; R)`.

Literature references:
* P. Ozsváth and Z. Szabó, *Holomorphic disks and genus bounds*, *Geom. Topol.* **8** (2004),
  311–334, Theorem 1.2 (`doi:10.2140/gt.2004.8.311`);
* P. Ozsváth and Z. Szabó, *Holomorphic disks and knot invariants*, *Adv. Math.* **186** (2004),
  no. 1, 58–116 (`doi:10.1016/j.aim.2003.05.001`);
* C. Manolescu, P. Ozsváth, Z. Szabó, and D. Thurston, *On combinatorial link Floer homology*,
  *Geom. Topol.* **11** (2007), 2339–2412, Theorem 1.2 (`doi:10.2140/gt.2007.11.2339`);
* P. S. Ozsváth, A. I. Stipsicz, and Z. Szabó, *Grid Homology for Knots and Links*, Mathematical
  Surveys and Monographs **208**, American Mathematical Society, 2015 (`doi:10.1090/surv/208`).

By Manolescu–Ozsváth–Szabó–Thurston (2007, Theorem 1.2) and universal coefficients over `𝔽₂`,
`G-hat(G, i; R)` is bigraded isomorphic to `HFK-hat(K; R)` for every field `R` of characteristic
`2`, and Ozsváth–Szabó (2004, Theorem 1.2) establishes that the maximal supported Alexander degree
equals the Seifert genus `g(K)`. -/
megatheorem ozsvathSzabo_knotGenus_detection
    {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot) (i : Fin n)
    (R : Type*) [Field R] [CharP R 2]
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hGK : GridDiagram.IsKnot.Presents hG K) :
    ∃ g : ℕ,
      seifertGenus K = (g : ℕ∞) ∧
      Bigraded.maxAlexanderDegree
        (hG.bigradedSimplyBlockedHomologyPoincareSeries R i) = ((g : ℤ) : WithBot ℤ)

/-- **Ozsváth–Szabó (2005) / Ghiggini (2008) / Ni (2007) Fiberedness Detection Theorem**: for any
knot grid diagram `G` presenting a smooth knot `K : S¹ → S³`, any blocked column `i`, and any field
`R` of characteristic `2`, `K` is fibered if and only if the top-Alexander-degree dimension of the
simply blocked grid homology `G-hat(G; R)` equals `1`.

Literature references:
* P. Ozsváth and Z. Szabó, *Heegaard Floer homology and contact structures*, *Duke Math. J.*
  **129** (2005), no. 1, 39–61 (`doi:10.1215/S0012-7094-04-12912-4`);
* P. Ghiggini, *Knot Floer homology detects genus-one fibred knots*, *Amer. J. Math.* **130**
  (2008), no. 5, 1151–1169 (`doi:10.1353/ajm.0.0016`);
* Y. Ni, *Knot Floer homology detects fibred knots*, *Invent. Math.* **170** (2007), no. 3,
  577–608, Theorem 1.1 (`doi:10.1007/s00222-007-0075-9`);
* C. Manolescu, P. Ozsváth, Z. Szabó, and D. Thurston, *On combinatorial link Floer homology*,
  *Geom. Topol.* **11** (2007), 2339–2412, Theorem 1.2 (`doi:10.2140/gt.2007.11.2339`).

By Manolescu–Ozsváth–Szabó–Thurston (2007, Theorem 1.2) and universal coefficients over `𝔽₂`,
`G-hat(G, i; R)` is bigraded isomorphic to `HFK-hat(K; R)`. The forward direction is due to
Ozsváth–Szabó (2005), the genus-one converse to Ghiggini (2008), and the general converse to
Ni (2007, Theorem 1.1). -/
megatheorem ozsvathSzabo_ni_fiberedness_detection
    {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot) (i : Fin n)
    (R : Type*) [Field R] [CharP R 2]
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hGK : GridDiagram.IsKnot.Presents hG K) :
    IsFiberedKnot (K : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔
      Bigraded.topAlexanderDim
        (hG.bigradedSimplyBlockedHomologyPoincareSeries R i) = 1

end Megatheorems

/-! ### Part 3: Corollaries of Ozsváth–Szabó genus detection and Ghiggini–Ni fiberedness -/

section Corollaries

/-- **Finiteness of Seifert genus for grid-presented knots**: every smooth knot `K : S¹ → S³`
presented by a knot grid diagram has finite Seifert genus (`seifertGenus K < ⊤`). -/
@[megatheorem_corollary]
theorem seifertGenus_lt_top_of_presents
    {n : ℕ} {G : GridDiagram n} {hG : G.IsKnot}
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : GridDiagram.IsKnot.Presents hG K) :
    seifertGenus K < ⊤ := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero hG.ne_zero⟩
  obtain ⟨g, hg, -⟩ := ozsvathSzabo_knotGenus_detection hG i (ZMod 2) K hGK
  rw [hg]
  exact WithTop.coe_lt_top g

/-- **Nonvanishing of simply blocked grid homology**: if a knot grid `G` presents a smooth knot
`K : S¹ → S³`, then its simply blocked Poincaré series over any field `R` of characteristic `2` is
nonzero. -/
@[megatheorem_corollary]
theorem bigradedSimplyBlockedHomologyPoincareSeries_ne_zero_of_presents
    {n : ℕ} {G : GridDiagram n} {hG : G.IsKnot} (i : Fin n)
    (R : Type*) [Field R] [CharP R 2]
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : GridDiagram.IsKnot.Presents hG K) :
    hG.bigradedSimplyBlockedHomologyPoincareSeries R i ≠ 0 := by
  obtain ⟨g, -, hdeg⟩ := ozsvathSzabo_knotGenus_detection hG i R K hGK
  intro h0
  rw [h0, Bigraded.maxAlexanderDegree_zero] at hdeg
  cases hdeg

/-- **Explicit equality of maximal Alexander degree and Seifert genus**: if `G` presents `K`, then
`Bigraded.maxAlexanderDegree (hG.bigradedSimplyBlockedHomologyPoincareSeries R i)` equals
`(seifertGenus K).toNat`. -/
@[megatheorem_corollary]
theorem maxAlexanderDegree_eq_seifertGenus_of_presents
    {n : ℕ} {G : GridDiagram n} {hG : G.IsKnot} (i : Fin n)
    (R : Type*) [Field R] [CharP R 2]
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : GridDiagram.IsKnot.Presents hG K) :
    Bigraded.maxAlexanderDegree (hG.bigradedSimplyBlockedHomologyPoincareSeries R i) =
      (((seifertGenus K).toNat : ℤ) : WithBot ℤ) := by
  obtain ⟨g, hg, hdeg⟩ := ozsvathSzabo_knotGenus_detection hG i R K hGK
  rw [hg, ENat.toNat_natCast, hdeg]

/-- **Grid-presentation, column, and field invariance of `maxAlexanderDegree`**: if two knot grids
`G₁` and `G₂` both present the same smooth knot `K : S¹ → S³`, then their simply blocked Poincaré
series (over any columns `i₁, i₂` and any characteristic-`2` fields `R₁, R₂`) have the same
maximal Alexander degree. -/
@[megatheorem_corollary]
theorem maxAlexanderDegree_eq_of_presents_both
    {n₁ n₂ : ℕ} {G₁ : GridDiagram n₁} {G₂ : GridDiagram n₂}
    {hG₁ : G₁.IsKnot} {hG₂ : G₂.IsKnot} (i₁ : Fin n₁) (i₂ : Fin n₂)
    (R₁ : Type*) [Field R₁] [CharP R₁ 2] (R₂ : Type*) [Field R₂] [CharP R₂ 2]
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h₁ : GridDiagram.IsKnot.Presents hG₁ K) (h₂ : GridDiagram.IsKnot.Presents hG₂ K) :
    Bigraded.maxAlexanderDegree (hG₁.bigradedSimplyBlockedHomologyPoincareSeries R₁ i₁) =
      Bigraded.maxAlexanderDegree (hG₂.bigradedSimplyBlockedHomologyPoincareSeries R₂ i₂) := by
  rw [maxAlexanderDegree_eq_seifertGenus_of_presents i₁ R₁ h₁,
    maxAlexanderDegree_eq_seifertGenus_of_presents i₂ R₂ h₂]

/-- **Grid-presentation, column, and field invariance of `topAlexanderDim = 1`**: if `G₁` and `G₂`
both present `K`, then `topAlexanderDim = 1` holds for `G₁` (over `R₁, i₁`) if and only if it holds
for `G₂` (over `R₂, i₂`). -/
@[megatheorem_corollary]
theorem topAlexanderDim_eq_one_iff_of_presents_both
    {n₁ n₂ : ℕ} {G₁ : GridDiagram n₁} {G₂ : GridDiagram n₂}
    {hG₁ : G₁.IsKnot} {hG₂ : G₂.IsKnot} (i₁ : Fin n₁) (i₂ : Fin n₂)
    (R₁ : Type*) [Field R₁] [CharP R₁ 2] (R₂ : Type*) [Field R₂] [CharP R₂ 2]
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h₁ : GridDiagram.IsKnot.Presents hG₁ K) (h₂ : GridDiagram.IsKnot.Presents hG₂ K) :
    Bigraded.topAlexanderDim (hG₁.bigradedSimplyBlockedHomologyPoincareSeries R₁ i₁) = 1 ↔
      Bigraded.topAlexanderDim (hG₂.bigradedSimplyBlockedHomologyPoincareSeries R₂ i₂) = 1 :=
  (ozsvathSzabo_ni_fiberedness_detection hG₁ i₁ R₁ K h₁).symm.trans
    (ozsvathSzabo_ni_fiberedness_detection hG₂ i₂ R₂ K h₂)

/-- **Genus-zero detection**: a smooth knot `K` presented by `G` has Seifert genus `0` if and only
if the maximal Alexander degree of `G-hat(G; R)` is `0`. -/
@[megatheorem_corollary]
theorem seifertGenus_eq_zero_iff_maxAlexanderDegree_eq_zero
    {n : ℕ} {G : GridDiagram n} {hG : G.IsKnot} (i : Fin n)
    (R : Type*) [Field R] [CharP R 2]
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : GridDiagram.IsKnot.Presents hG K) :
    seifertGenus K = 0 ↔
      Bigraded.maxAlexanderDegree (hG.bigradedSimplyBlockedHomologyPoincareSeries R i) =
        (0 : ℤ) := by
  obtain ⟨g, hg, hdeg⟩ := ozsvathSzabo_knotGenus_detection hG i R K hGK
  rw [hg, hdeg]
  constructor
  · intro hg0
    have hgnat : g = 0 := by exact_mod_cast hg0
    rw [hgnat]; rfl
  · intro h0
    have hgnat : g = 0 := by
      have : (g : ℤ) = 0 := WithBot.coe_injective h0
      omega
    rw [hgnat]; rfl

/-- **Total rank `1` implies fiberedness**: if the total dimension of `G-hat(G; R)` is `1` and `G`
presents `K`, then `K` is a fibered knot. -/
@[megatheorem_corollary]
theorem isFiberedKnot_of_totalDim_eq_one
    {n : ℕ} {G : GridDiagram n} {hG : G.IsKnot} (i : Fin n)
    (R : Type*) [Field R] [CharP R 2]
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : GridDiagram.IsKnot.Presents hG K)
    (hdim : Bigraded.totalDim (hG.bigradedSimplyBlockedHomologyPoincareSeries R i) = 1) :
    IsFiberedKnot (K : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  (ozsvathSzabo_ni_fiberedness_detection hG i R K hGK).mpr
    (Bigraded.topAlexanderDim_eq_one_of_totalDim_eq_one hdim)

/-- **Unit Poincaré series forces genus `0` and fiberedness**: if `G` presents `K` and
`hG.bigradedSimplyBlockedHomologyPoincareSeries R i = 1`, then `seifertGenus K = 0` and `K` is a
fibered knot. -/
@[megatheorem_corollary]
theorem seifertGenus_eq_zero_and_isFiberedKnot_of_poincareSeries_eq_one
    {n : ℕ} {G : GridDiagram n} {hG : G.IsKnot} (i : Fin n)
    (R : Type*) [Field R] [CharP R 2]
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : GridDiagram.IsKnot.Presents hG K)
    (hP : hG.bigradedSimplyBlockedHomologyPoincareSeries R i = 1) :
    seifertGenus K = 0 ∧
      IsFiberedKnot (K : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  refine ⟨(seifertGenus_eq_zero_iff_maxAlexanderDegree_eq_zero i R hGK).mpr ?_,
    (ozsvathSzabo_ni_fiberedness_detection hG i R K hGK).mpr ?_⟩
  · rw [hP, Bigraded.maxAlexanderDegree_one]
  · rw [hP, Bigraded.topAlexanderDim_one]

/-- **Obstruction to fiberedness**: if the top Alexander-degree dimension of `G-hat(G; R)` differs
from `1`, then any knot `K` presented by `G` is not fibered. -/
@[megatheorem_corollary]
theorem not_isFiberedKnot_of_topAlexanderDim_ne_one
    {n : ℕ} {G : GridDiagram n} {hG : G.IsKnot} (i : Fin n)
    (R : Type*) [Field R] [CharP R 2]
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : GridDiagram.IsKnot.Presents hG K)
    (hdim : Bigraded.topAlexanderDim (hG.bigradedSimplyBlockedHomologyPoincareSeries R i) ≠ 1) :
    ¬ IsFiberedKnot (K : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  fun hfib ↦ hdim ((ozsvathSzabo_ni_fiberedness_detection hG i R K hGK).mp hfib)

/-- **Alexander-slice lower bound on Seifert genus**: every supported Alexander degree `a` of
`G-hat(G; R)` satisfies `a ≤ (seifertGenus K).toNat`. -/
@[megatheorem_corollary]
theorem le_seifertGenus_of_alexanderDim_ne_zero
    {n : ℕ} {G : GridDiagram n} {hG : G.IsKnot} (i : Fin n)
    (R : Type*) [Field R] [CharP R 2]
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : GridDiagram.IsKnot.Presents hG K) {a : ℤ}
    (ha : Bigraded.alexanderDim (hG.bigradedSimplyBlockedHomologyPoincareSeries R i) a ≠ 0) :
    a ≤ ((seifertGenus K).toNat : ℤ) := by
  have hle := Bigraded.le_maxAlexanderDegree_of_alexanderDim_ne_zero ha
  rw [maxAlexanderDegree_eq_seifertGenus_of_presents i R hGK] at hle
  exact WithBot.coe_le_coe.mp hle

/-- **Alexander-polynomial / Euler-characteristic genus bound**: every degree `a` with nonzero
coefficient in the Alexander-graded Euler characteristic `gradedSimplyBlockedHomologyEulerChar`
satisfies `a ≤ (seifertGenus K).toNat`. -/
@[megatheorem_corollary]
theorem le_seifertGenus_of_coeff_gradedSimplyBlockedHomologyEulerChar_ne_zero
    {n : ℕ} {G : GridDiagram n} {hG : G.IsKnot} (i : Fin n)
    (R : Type*) [Field R] [CharP R 2]
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : GridDiagram.IsKnot.Presents hG K) {a : ℤ}
    (ha : (hG.gradedSimplyBlockedHomologyEulerChar R i).coeff a ≠ 0) :
    a ≤ ((seifertGenus K).toNat : ℤ) := by
  apply le_seifertGenus_of_alexanderDim_ne_zero i R hGK
  intro hdim
  have habs := Bigraded.abs_coeff_euler_le_alexanderDim
    (hG.bigradedSimplyBlockedHomologyPoincareSeries R i) a
  rw [← GridDiagram.IsKnot.gradedSimplyBlockedHomologyEulerChar_eq_euler, hdim, Nat.cast_zero]
    at habs
  exact ha (abs_nonpos_iff.mp habs)

/-- **Exact Seifert genus of every torus-grid-presented knot**: if the torus knot grid
`GridDiagram.torusLink p q` (with `p + 1` and `q + 1` coprime) presents a smooth knot
`K : S¹ → S³`, then `seifertGenus K = p * q / 2`. -/
@[megatheorem_corollary]
theorem seifertGenus_eq_of_presents_torusLink {p q : ℕ} (h : (p + 1).Coprime (q + 1))
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : GridDiagram.IsKnot.Presents ((GridDiagram.isKnot_torusLink_iff p q).mpr h) K) :
    seifertGenus K = ((p * q / 2 : ℕ) : ℕ∞) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let i : Fin (p + 1 + (q + 1)) := ⟨0, by omega⟩
  obtain ⟨g, hg, hdeg⟩ := ozsvathSzabo_knotGenus_detection
    ((GridDiagram.isKnot_torusLink_iff p q).mpr h) i (ZMod 2) K hK
  rw [maxAlexanderDegree_torusLink h (ZMod 2) i] at hdeg
  have hgnat : g = p * q / 2 := by
    have hint : ((p * q / 2 : ℕ) : ℤ) = (g : ℤ) := WithBot.coe_injective hdeg
    exact_mod_cast hint.symm
  rw [hg, hgnat]

/-- **Genus of the trefoil grid**: any smooth knot `K : S¹ → S³` presented by the `5 × 5` trefoil
grid `GridDiagram.torusLink 1 2` has Seifert genus `1`. -/
@[megatheorem_corollary]
theorem seifertGenus_eq_one_of_presents_torusLink_one_two
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : GridDiagram.IsKnot.Presents
      ((GridDiagram.isKnot_torusLink_iff 1 2).mpr (by decide)) K) :
    seifertGenus K = 1 := by
  simpa using seifertGenus_eq_of_presents_torusLink (p := 1) (q := 2) (by decide) hK

/-- **Nontrivial torus knot grids do not present the unknot**: for `1 ≤ p`, `1 ≤ q`, and
`(p + 1).Coprime (q + 1)`, `GridDiagram.torusLink p q` does not present `TauCeti.unknot`. -/
@[megatheorem_corollary]
theorem not_presents_torusLink_unknot {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h : (p + 1).Coprime (q + 1)) :
    ¬ GridDiagram.IsKnot.Presents ((GridDiagram.isKnot_torusLink_iff p q).mpr h) unknot := by
  intro hpres
  have hgen := seifertGenus_eq_of_presents_torusLink h hpres
  rw [seifertGenus_unknot] at hgen
  have hzero : p * q / 2 = 0 := by exact_mod_cast hgen.symm
  have h2 := GridDiagram.two_mul_alexanderℤ_torusLink_X h
  have hpos : 1 ≤ p * q := Nat.mul_pos hp hq
  omega

/-- **Nontrivial torus-grid knots are knotted**: for `1 ≤ p`, `1 ≤ q`, and
`(p + 1).Coprime (q + 1)`, no smooth knot `K : S¹ → S³` presented by `GridDiagram.torusLink p q`
is smoothly ambient isotopic to `TauCeti.unknot`. -/
@[megatheorem_corollary]
theorem not_smoothAmbientIsotopic_unknot_of_presents_torusLink {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (h : (p + 1).Coprime (q + 1))
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : GridDiagram.IsKnot.Presents ((GridDiagram.isKnot_torusLink_iff p q).mpr h) K) :
    ¬ SmoothEmbedding.SmoothAmbientIsotopic K unknot :=
  fun hiso ↦ not_presents_torusLink_unknot hp hq h (hK.of_smoothAmbientIsotopic hiso)

end Corollaries

section UniverseChecks

example (R : Type*) [Field R] [CharP R 2] :
    ∃ g : ℕ,
      seifertGenus unknot = (g : ℕ∞) ∧
      Bigraded.maxAlexanderDegree
        (GridDiagram.twoByTwo.isKnot_of_two.bigradedSimplyBlockedHomologyPoincareSeries R 0) =
        ((g : ℤ) : WithBot ℤ) :=
  ozsvathSzabo_knotGenus_detection GridDiagram.twoByTwo.isKnot_of_two 0 R unknot
    presents_unknot_twoByTwo

example :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∃ g : ℕ,
      seifertGenus unknot = (g : ℕ∞) ∧
      Bigraded.maxAlexanderDegree
        (GridDiagram.twoByTwo.isKnot_of_two.bigradedSimplyBlockedHomologyPoincareSeries
          (ULift.{1} (ZMod 2)) 0) = ((g : ℤ) : WithBot ℤ) :=
  ozsvathSzabo_knotGenus_detection GridDiagram.twoByTwo.isKnot_of_two 0 (ULift.{1} (ZMod 2))
    unknot presents_unknot_twoByTwo

example (R : Type*) [Field R] [CharP R 2] :
    IsFiberedKnot (unknot : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔
      Bigraded.topAlexanderDim
        (GridDiagram.twoByTwo.isKnot_of_two.bigradedSimplyBlockedHomologyPoincareSeries R 0) =
        1 :=
  ozsvathSzabo_ni_fiberedness_detection GridDiagram.twoByTwo.isKnot_of_two 0 R unknot
    presents_unknot_twoByTwo

example :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    IsFiberedKnot (unknot : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔
      Bigraded.topAlexanderDim
        (GridDiagram.twoByTwo.isKnot_of_two.bigradedSimplyBlockedHomologyPoincareSeries
          (ULift.{1} (ZMod 2)) 0) = 1 :=
  ozsvathSzabo_ni_fiberedness_detection GridDiagram.twoByTwo.isKnot_of_two 0 (ULift.{1} (ZMod 2))
    unknot presents_unknot_twoByTwo

end UniverseChecks

end PaperLib.KnotTheory.FloerHomology.GenusFiberedness
