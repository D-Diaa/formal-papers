module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.UnitInterval

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.ProjIcc

/-!
# Continuum Random Tree and Snake Planar Map Metric Quotients

This module constructs (under standard Lean axioms) the compact metric measure spaces encoded by
continuous excursion contours and tree-compatible snake labels on `[0, a]`:

1. **Contour tree pseudometric and continuum tree quotient (`ProbabilityTheory.contourTreeDist`,
   `ProbabilityTheory.ContourPoint`, `ProbabilityTheory.ContinuumTree`)**:
   given `e : C(Icc (0 : ℝ) a, ℝ)`, the contour pseudometric
   `d_e(x, y) = e(x) + e(y) - 2 inf_{r ∈ uIcc x y} e(r)` satisfies reflexivity, symmetry,
   non-negativity, scaling homogeneity, and the triangle inequality unconditionally, endowing
   `ContinuumTree a e := SeparationQuotient (ContourPoint a e)` with `MetricSpace` and
   `CompactSpace` instances together with the Borel pushforward continuum measure
   `ProbabilityTheory.continuumTreeMeasure` of total mass `ENNReal.ofReal a`.
2. **Cyclic chordal pre-distance and Brownian-snake planar map quotient
   (`ProbabilityTheory.snakeCyclicDist`, `ProbabilityTheory.snakeTreePreDist`,
   `ProbabilityTheory.snakeChainDist`, `ProbabilityTheory.SnakeMapPoint`,
   `ProbabilityTheory.SnakePlanarMap`)**:
   the cyclic interval pre-distance
   `d°_Y(x, y) = Y(x) + Y(y) - 2 max(inf_{uIcc x y} Y, inf_{cyclicOuterSubArc x y} Y)`, its
   tree-quotient infimum `d°_T`, and its finite-chain quotient pseudometric `d`, endowing
   `SnakePlanarMap a e Y := SeparationQuotient (SnakeMapPoint a e Y)` with `MetricSpace` and
   `CompactSpace` instances and Borel pushforward area measure
   `ProbabilityTheory.snakePlanarMeasure` of total mass `ENNReal.ofReal a`.
3. **Cactus lower bound, geodesic root distance identity, and diameter bounds
   (`ProbabilityTheory.IsTreeCompatibleLabel`, `ProbabilityTheory.abs_sub_le_dist_snakePlanarQuot`,
   `ProbabilityTheory.dist_snakePlanarQuot_of_isMinOn`,
   `ProbabilityTheory.diam_snakePlanarMap_le_four_mul_norm`)**:
   for any tree-compatible label `Y`, `|Y(x) - Y(y)| ≤ d(ρ(x), ρ(y))` (Cactus bound), exact
   geodesic distance `d(ρ(x), ρ(x*)) = Y(x) - Y(x*)` to any global minimum `x*` of `Y`, diameter
   bounds `diam ≤ 2 (sup Y - inf Y) ≤ 4 ‖Y‖`, and a non-degenerate positive-diameter witness on
   `unitInterval` paired with an incompatibility sharpness counterexample.

## Main declarations

* `ProbabilityTheory.contourTreeDist`, `ProbabilityTheory.ContourPoint`,
  `ProbabilityTheory.ContinuumTree`, `ProbabilityTheory.contourTreeQuot`,
  `ProbabilityTheory.continuumTreeMeasure`, `ProbabilityTheory.continuumTreeMeasure_univ`.
* `ProbabilityTheory.cyclicOuterSubArc`, `ProbabilityTheory.snakeCyclicDist`,
  `ProbabilityTheory.snakeTreePreDist`, `ProbabilityTheory.snakeChainSum`,
  `ProbabilityTheory.snakeChainDist`, `ProbabilityTheory.SnakeMapPoint`,
  `ProbabilityTheory.SnakePlanarMap`, `ProbabilityTheory.snakePlanarQuot`,
  `ProbabilityTheory.snakePlanarMeasure`, `ProbabilityTheory.snakePlanarMeasure_univ`.
* `ProbabilityTheory.IsTreeCompatibleLabel`, `ProbabilityTheory.isTreeCompatibleLabel_self`,
  `ProbabilityTheory.abs_sub_le_dist_snakePlanarQuot`,
  `ProbabilityTheory.dist_snakePlanarQuot_of_isMinOn`,
  `ProbabilityTheory.diam_snakePlanarMap_le_two_mul_osc`,
  `ProbabilityTheory.diam_snakePlanarMap_le_four_mul_norm`,
  `ProbabilityTheory.parabolicContour`,
  `ProbabilityTheory.quarter_le_diam_snakePlanarMap_parabolic`,
  `ProbabilityTheory.not_isTreeCompatibleLabel_constZero_id`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Topology unitInterval

namespace ProbabilityTheory

/-! ### 1. Excursion Contour Tree Pseudometric and Continuum Tree Quotient -/

section ContourTree

variable {a : ℝ}

/-- Contour tree pseudometric `d_e(x, y) = e(x) + e(y) - 2 inf_{z ∈ uIcc x y} e(z)` on
`Icc (0 : ℝ) a` associated with a continuous contour `e : C(Icc (0 : ℝ) a, ℝ)`. -/
def contourTreeDist (e : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) : ℝ :=
  e x + e y - 2 * sInf (e '' uIcc x y)

/-- Definitional unfolding of `contourTreeDist`. -/
theorem contourTreeDist_def (e : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) :
    contourTreeDist e x y = e x + e y - 2 * sInf (e '' uIcc x y) := by
  rfl

private theorem isCompact_image_uIcc (e : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) :
    IsCompact (e '' uIcc x y) :=
  (isClosed_Icc : IsClosed (uIcc x y)).isCompact.image e.continuous

private theorem bddBelow_image_uIcc (e : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) :
    BddBelow (e '' uIcc x y) :=
  (isCompact_image_uIcc e x y).bddBelow

private theorem sInf_image_uIcc_le_left (e : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) :
    sInf (e '' uIcc x y) ≤ e x :=
  csInf_le (bddBelow_image_uIcc e x y) ⟨x, left_mem_uIcc, rfl⟩

private theorem sInf_image_uIcc_le_right (e : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) :
    sInf (e '' uIcc x y) ≤ e y :=
  csInf_le (bddBelow_image_uIcc e x y) ⟨y, right_mem_uIcc, rfl⟩

/-- Reflexivity `d_e(x, x) = 0` of the contour tree pseudometric. -/
@[simp, grind =]
theorem contourTreeDist_self (e : C(Icc (0 : ℝ) a, ℝ)) (x : Icc (0 : ℝ) a) :
    contourTreeDist e x x = 0 := by
  rw [contourTreeDist, uIcc_self, image_singleton, csInf_singleton]
  ring

/-- Symmetry `d_e(x, y) = d_e(y, x)` of the contour tree pseudometric. -/
theorem contourTreeDist_comm (e : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) :
    contourTreeDist e x y = contourTreeDist e y x := by
  rw [contourTreeDist, contourTreeDist, uIcc_comm, add_comm (e x) (e y)]

/-- Pointwise Cactus lower bound `|e(x) - e(y)| ≤ d_e(x, y)` for the contour pseudometric. -/
theorem abs_sub_le_contourTreeDist (e : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) :
    |e x - e y| ≤ contourTreeDist e x y := by
  have hx := sInf_image_uIcc_le_left e x y
  have hy := sInf_image_uIcc_le_right e x y
  rw [contourTreeDist, abs_le]
  constructor <;> linarith

/-- Nonnegativity `0 ≤ d_e(x, y)` of the contour tree pseudometric. -/
theorem contourTreeDist_nonneg (e : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) :
    0 ≤ contourTreeDist e x y :=
  (abs_nonneg _).trans (abs_sub_le_contourTreeDist e x y)

/-- Triangle inequality `d_e(x, z) ≤ d_e(x, y) + d_e(y, z)` of the contour tree pseudometric. -/
theorem contourTreeDist_triangle (e : C(Icc (0 : ℝ) a, ℝ)) (x y z : Icc (0 : ℝ) a) :
    contourTreeDist e x z ≤ contourTreeDist e x y + contourTreeDist e y z := by
  obtain ⟨w, hw, hw_eq⟩ := (isCompact_image_uIcc e x z).sInf_mem (nonempty_uIcc.image e)
  rcases uIcc_subset_uIcc_union_uIcc hw with hwxy | hwyz
  · have h1 : sInf (e '' uIcc x y) ≤ e w :=
      csInf_le (bddBelow_image_uIcc e x y) ⟨w, hwxy, rfl⟩
    have h2 : sInf (e '' uIcc y z) ≤ e y := sInf_image_uIcc_le_left e y z
    rw [contourTreeDist, contourTreeDist, contourTreeDist, ← hw_eq]
    linarith
  · have h1 : sInf (e '' uIcc y z) ≤ e w :=
      csInf_le (bddBelow_image_uIcc e y z) ⟨w, hwyz, rfl⟩
    have h2 : sInf (e '' uIcc x y) ≤ e y := sInf_image_uIcc_le_right e x y
    rw [contourTreeDist, contourTreeDist, contourTreeDist, ← hw_eq]
    linarith

/-- Nonnegative rescaling homogeneity `d_{c • e}(x, y) = c * d_e(x, y)` for `c : ℝ≥0`. -/
@[simp, grind =]
theorem contourTreeDist_smul (c : ℝ≥0) (e : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) :
    contourTreeDist (c • e) x y = (c : ℝ) * contourTreeDist e x y := by
  obtain ⟨w, hw, hw_eq⟩ := (isCompact_image_uIcc e x y).sInf_mem (nonempty_uIcc.image e)
  have hsInf : sInf (⇑(c • e) '' uIcc x y) = (c : ℝ) * e w := by
    apply le_antisymm
    · exact csInf_le (bddBelow_image_uIcc (c • e) x y) ⟨w, hw, rfl⟩
    · refine le_csInf (nonempty_uIcc.image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact mul_le_mul_of_nonneg_left
        (hw_eq ▸ csInf_le (bddBelow_image_uIcc e x y) ⟨z, hz, rfl⟩) c.2
  rw [contourTreeDist, contourTreeDist, hsInf, ← hw_eq]
  simp only [ContinuousMap.smul_apply, NNReal.smul_def, smul_eq_mul]
  ring

/-- Point carrier on `Icc (0 : ℝ) a` endowed with the `contourTreeDist e` pseudometric. -/
@[ext]
structure ContourPoint (a : ℝ) (e : C(Icc (0 : ℝ) a, ℝ)) where
  /-- Underlying contour parameter in `[0, a]`. -/
  val : Icc (0 : ℝ) a

/-- Pseudometric space structure on `ContourPoint a e` induced by `contourTreeDist e`. -/
instance instPseudoMetricSpaceContourPoint (a : ℝ) (e : C(Icc (0 : ℝ) a, ℝ)) :
    PseudoMetricSpace (ContourPoint a e) where
  dist x y := contourTreeDist e x.val y.val
  dist_self x := contourTreeDist_self e x.val
  dist_comm x y := contourTreeDist_comm e x.val y.val
  dist_triangle x y z := contourTreeDist_triangle e x.val y.val z.val
  edist x y := ENNReal.ofReal (contourTreeDist e x.val y.val)
  edist_dist _ _ := rfl

@[simp, grind =]
theorem dist_contourPoint (e : C(Icc (0 : ℝ) a, ℝ)) (x y : ContourPoint a e) :
    dist x y = contourTreeDist e x.val y.val := by
  rfl

/-- Continuity of the canonical map `x ↦ ⟨x⟩` from `[0, a]` into `ContourPoint a e`. -/
theorem continuous_contourPoint (e : C(Icc (0 : ℝ) a, ℝ)) :
    Continuous (ContourPoint.mk : Icc (0 : ℝ) a → ContourPoint a e) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp e.continuous.continuousAt (ε / 4)
    (by positivity)
  refine ⟨δ, hδ, fun y hyx ↦ ?_⟩
  obtain ⟨w, hw, hw_eq⟩ := (isCompact_image_uIcc e y x).sInf_mem (nonempty_uIcc.image e)
  have hwx : dist w x ≤ dist y x := by
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    rcases le_total y x with hyx_le | hxy_le
    · have hw1 : (y : ℝ) ≤ (w : ℝ) := Subtype.coe_le_coe.mpr ((uIcc_of_le hyx_le ▸ hw).1)
      have hw2 : (w : ℝ) ≤ (x : ℝ) := Subtype.coe_le_coe.mpr ((uIcc_of_le hyx_le ▸ hw).2)
      rw [abs_of_nonpos (sub_nonpos.mpr hw2), abs_of_nonpos (sub_nonpos.mpr
        (Subtype.coe_le_coe.mpr hyx_le))]
      linarith
    · have hw1 : (x : ℝ) ≤ (w : ℝ) := Subtype.coe_le_coe.mpr ((uIcc_of_ge hxy_le ▸ hw).1)
      have hw2 : (w : ℝ) ≤ (y : ℝ) := Subtype.coe_le_coe.mpr ((uIcc_of_ge hxy_le ▸ hw).2)
      rw [abs_of_nonneg (sub_nonneg.mpr hw1), abs_of_nonneg (sub_nonneg.mpr
        (Subtype.coe_le_coe.mpr hxy_le))]
      linarith
  have hew : |e w - e x| < ε / 4 := by
    simpa [Real.dist_eq] using hcont (hwx.trans_lt hyx)
  have hey : |e y - e x| < ε / 4 := by
    simpa [Real.dist_eq] using hcont hyx
  rw [dist_contourPoint, contourTreeDist, ← hw_eq]
  linarith [abs_lt.mp hew, abs_lt.mp hey]

/-- Compactness of `ContourPoint a e` as a continuous image of `[0, a]`. -/
instance instCompactSpaceContourPoint (a : ℝ) (e : C(Icc (0 : ℝ) a, ℝ)) :
    CompactSpace (ContourPoint a e) := by
  rw [← isCompact_univ_iff]
  have huniv :
      (univ : Set (ContourPoint a e)) = ContourPoint.mk '' (univ : Set (Icc (0 : ℝ) a)) := by
    ext ⟨x⟩
    simp
  rw [huniv]
  exact isCompact_univ.image (continuous_contourPoint e)

/-- **Continuum tree metric space** `(𝒯_e, d_e)` encoded by `e : C(Icc (0 : ℝ) a, ℝ)`, defined as
the metric separation quotient of `ContourPoint a e`. -/
abbrev ContinuumTree (a : ℝ) (e : C(Icc (0 : ℝ) a, ℝ)) :=
  SeparationQuotient (ContourPoint a e)

/-- Compactness of `ContinuumTree a e`. -/
instance instCompactSpaceContinuumTree (a : ℝ) (e : C(Icc (0 : ℝ) a, ℝ)) :
    CompactSpace (ContinuumTree a e) := by
  rw [← isCompact_univ_iff, ← SeparationQuotient.surjective_mk.range_eq, ← image_univ]
  exact isCompact_univ.image SeparationQuotient.continuous_mk

/-- Canonical contour-to-tree quotient map `ρ_CRT : Icc (0 : ℝ) a → ContinuumTree a e`. -/
def contourTreeQuot (e : C(Icc (0 : ℝ) a, ℝ)) (x : Icc (0 : ℝ) a) : ContinuumTree a e :=
  SeparationQuotient.mk ⟨x⟩

/-- Definitional unfolding of `contourTreeQuot`. -/
theorem contourTreeQuot_def (e : C(Icc (0 : ℝ) a, ℝ)) (x : Icc (0 : ℝ) a) :
    contourTreeQuot e x = SeparationQuotient.mk ⟨x⟩ := by
  rfl

@[simp, grind =]
theorem dist_contourTreeQuot (e : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) :
    dist (contourTreeQuot e x) (contourTreeQuot e y) = contourTreeDist e x y := by
  exact SeparationQuotient.dist_mk (⟨x⟩ : ContourPoint a e) ⟨y⟩

/-- Surjectivity of `contourTreeQuot e` onto `ContinuumTree a e`. -/
theorem surjective_contourTreeQuot (e : C(Icc (0 : ℝ) a, ℝ)) :
    Function.Surjective (contourTreeQuot e) := by
  intro p
  obtain ⟨⟨x⟩, rfl⟩ := SeparationQuotient.surjective_mk p
  exact ⟨x, rfl⟩

/-- Continuity of `contourTreeQuot e` from `[0, a]` onto `ContinuumTree a e`. -/
theorem continuous_contourTreeQuot (e : C(Icc (0 : ℝ) a, ℝ)) :
    Continuous (contourTreeQuot e) :=
  SeparationQuotient.continuous_mk.comp (continuous_contourPoint e)

/-- Characterization of equality in `ContinuumTree a e` by zero contour pseudometric. -/
theorem contourTreeQuot_eq_iff (e : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) :
    contourTreeQuot e x = contourTreeQuot e y ↔ contourTreeDist e x y = 0 := by
  rw [← dist_eq_zero, dist_contourTreeQuot]

/-- Canonical Borel continuum mass measure on `ContinuumTree a e` (`0 ≤ a`), defined as the
pushforward of restricted Lebesgue measure on `[0, a]` along `contourTreeQuot e ∘ projIcc`. -/
def continuumTreeMeasure (ha : 0 ≤ a) (e : C(Icc (0 : ℝ) a, ℝ)) :
    @Measure (ContinuumTree a e) (borel (ContinuumTree a e)) :=
  @Measure.map ℝ (ContinuumTree a e) _ (borel (ContinuumTree a e))
    (contourTreeQuot e ∘ Set.projIcc 0 a ha) (volume.restrict (Icc (0 : ℝ) a))

/-- Definitional unfolding of `continuumTreeMeasure`. -/
theorem continuumTreeMeasure_def (ha : 0 ≤ a) (e : C(Icc (0 : ℝ) a, ℝ)) :
    continuumTreeMeasure ha e =
      @Measure.map ℝ (ContinuumTree a e) _ (borel (ContinuumTree a e))
        (contourTreeQuot e ∘ Set.projIcc 0 a ha) (volume.restrict (Icc (0 : ℝ) a)) := by
  rfl

/-- Total mass of `continuumTreeMeasure ha e` is `ENNReal.ofReal a`. -/
@[simp, grind =]
theorem continuumTreeMeasure_univ (ha : 0 ≤ a) (e : C(Icc (0 : ℝ) a, ℝ)) :
    continuumTreeMeasure ha e univ = ENNReal.ofReal a := by
  let _ : MeasurableSpace (ContinuumTree a e) := borel (ContinuumTree a e)
  have _ : BorelSpace (ContinuumTree a e) := ⟨rfl⟩
  have hmeas : Measurable (contourTreeQuot e ∘ Set.projIcc 0 a ha) :=
    ((continuous_contourTreeQuot e).comp continuous_projIcc).measurable
  rw [continuumTreeMeasure_def, Measure.map_apply hmeas MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]

end ContourTree

/-! ### 2. Cyclic Chordal Pre-Distance and Brownian-Snake Planar Map Quotient -/

section SnakePlanarMap

variable {a : ℝ}

/-- Complementary cyclic outer sub-arc `{z ∈ [0, a] : z ≤ min x y ∨ max x y ≤ z}` on
`Icc (0 : ℝ) a`. -/
def cyclicOuterSubArc (x y : Icc (0 : ℝ) a) : Set (Icc (0 : ℝ) a) :=
  Iic (min x y) ∪ Ici (max x y)

/-- Definitional unfolding of `cyclicOuterSubArc`. -/
theorem cyclicOuterSubArc_def (x y : Icc (0 : ℝ) a) :
    cyclicOuterSubArc x y = Iic (min x y) ∪ Ici (max x y) := by
  rfl

private theorem isCompact_cyclicOuterSubArc (x y : Icc (0 : ℝ) a) :
    IsCompact (cyclicOuterSubArc x y) :=
  (isClosed_Iic.union isClosed_Ici).isCompact

private theorem left_mem_cyclicOuterSubArc (x y : Icc (0 : ℝ) a) :
    x ∈ cyclicOuterSubArc x y := by
  rcases le_total x y with hxy | hyx
  · exact Or.inl (by simp [min_eq_left hxy])
  · exact Or.inr (by simp [max_eq_left hyx])

private theorem right_mem_cyclicOuterSubArc (x y : Icc (0 : ℝ) a) :
    y ∈ cyclicOuterSubArc x y := by
  rcases le_total x y with hxy | hyx
  · exact Or.inr (by simp [max_eq_right hxy])
  · exact Or.inl (by simp [min_eq_right hyx])

@[simp]
theorem cyclicOuterSubArc_self (x : Icc (0 : ℝ) a) :
    cyclicOuterSubArc x x = univ := by
  ext z
  simp [cyclicOuterSubArc]

/-- Symmetry `cyclicOuterSubArc x y = cyclicOuterSubArc y x`. -/
theorem cyclicOuterSubArc_comm (x y : Icc (0 : ℝ) a) :
    cyclicOuterSubArc x y = cyclicOuterSubArc y x := by
  rw [cyclicOuterSubArc, cyclicOuterSubArc, min_comm, max_comm]

/-- Cyclic chordal pre-distance
`d°_Y(x, y) = Y(x) + Y(y) - 2 max(inf_{uIcc x y} Y, inf_{cyclicOuterSubArc x y} Y)` on
`Icc (0 : ℝ) a`. -/
def snakeCyclicDist (Y : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) : ℝ :=
  Y x + Y y - 2 * max (sInf (Y '' uIcc x y)) (sInf (Y '' cyclicOuterSubArc x y))

/-- Definitional unfolding of `snakeCyclicDist`. -/
theorem snakeCyclicDist_def (Y : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) :
    snakeCyclicDist Y x y =
      Y x + Y y - 2 * max (sInf (Y '' uIcc x y)) (sInf (Y '' cyclicOuterSubArc x y)) := by
  rfl

private theorem bddBelow_image_cyclicOuter (Y : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) :
    BddBelow (Y '' cyclicOuterSubArc x y) :=
  ((isCompact_cyclicOuterSubArc x y).image Y.continuous).bddBelow

@[simp, grind =]
theorem snakeCyclicDist_self (Y : C(Icc (0 : ℝ) a, ℝ)) (x : Icc (0 : ℝ) a) :
    snakeCyclicDist Y x x = 0 := by
  have hle : sInf (Y '' univ) ≤ Y x :=
    csInf_le (isCompact_univ.image Y.continuous).bddBelow ⟨x, mem_univ x, rfl⟩
  rw [snakeCyclicDist, uIcc_self, image_singleton, csInf_singleton, cyclicOuterSubArc_self,
    max_eq_left hle]
  ring

/-- Symmetry `snakeCyclicDist Y x y = snakeCyclicDist Y y x`. -/
theorem snakeCyclicDist_comm (Y : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) :
    snakeCyclicDist Y x y = snakeCyclicDist Y y x := by
  rw [snakeCyclicDist, snakeCyclicDist, uIcc_comm, cyclicOuterSubArc_comm, add_comm (Y x) (Y y)]

/-- Pointwise Cactus bound on the cyclic pre-distance: `|Y x - Y y| ≤ snakeCyclicDist Y x y`. -/
theorem abs_sub_le_snakeCyclicDist (Y : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) :
    |Y x - Y y| ≤ snakeCyclicDist Y x y := by
  have hx1 := sInf_image_uIcc_le_left Y x y
  have hy1 := sInf_image_uIcc_le_right Y x y
  have hx2 : sInf (Y '' cyclicOuterSubArc x y) ≤ Y x :=
    csInf_le (bddBelow_image_cyclicOuter Y x y) ⟨x, left_mem_cyclicOuterSubArc x y, rfl⟩
  have hy2 : sInf (Y '' cyclicOuterSubArc x y) ≤ Y y :=
    csInf_le (bddBelow_image_cyclicOuter Y x y) ⟨y, right_mem_cyclicOuterSubArc x y, rfl⟩
  have hmx : max (sInf (Y '' uIcc x y)) (sInf (Y '' cyclicOuterSubArc x y)) ≤ Y x :=
    max_le hx1 hx2
  have hmy : max (sInf (Y '' uIcc x y)) (sInf (Y '' cyclicOuterSubArc x y)) ≤ Y y :=
    max_le hy1 hy2
  rw [snakeCyclicDist, abs_le]
  constructor <;> linarith

/-- Nonnegativity `0 ≤ snakeCyclicDist Y x y`. -/
theorem snakeCyclicDist_nonneg (Y : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) :
    0 ≤ snakeCyclicDist Y x y :=
  (abs_nonneg _).trans (abs_sub_le_snakeCyclicDist Y x y)

/-- Dominance by the contour pseudometric of `Y`:
`snakeCyclicDist Y x y ≤ contourTreeDist Y x y`. -/
theorem snakeCyclicDist_le_contourTreeDist (Y : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) :
    snakeCyclicDist Y x y ≤ contourTreeDist Y x y := by
  rw [snakeCyclicDist, contourTreeDist]
  linarith [le_max_left (sInf (Y '' uIcc x y)) (sInf (Y '' cyclicOuterSubArc x y))]

/-- Exact evaluation at any global minimum `x_min` of `Y`:
`snakeCyclicDist Y x x_min = Y x - Y x_min`. -/
theorem snakeCyclicDist_of_isMinOn {Y : C(Icc (0 : ℝ) a, ℝ)} {x_min : Icc (0 : ℝ) a}
    (hmin : IsMinOn Y univ x_min) (x : Icc (0 : ℝ) a) :
    snakeCyclicDist Y x x_min = Y x - Y x_min := by
  have hs1 : sInf (Y '' uIcc x x_min) = Y x_min := by
    apply le_antisymm (sInf_image_uIcc_le_right Y x x_min)
    refine le_csInf (nonempty_uIcc.image Y) ?_
    rintro _ ⟨z, _, rfl⟩
    exact hmin (mem_univ z)
  have hs2 : sInf (Y '' cyclicOuterSubArc x x_min) = Y x_min := by
    apply le_antisymm
    · exact csInf_le (bddBelow_image_cyclicOuter Y x x_min)
        ⟨x_min, right_mem_cyclicOuterSubArc x x_min, rfl⟩
    · refine le_csInf ⟨Y x_min, x_min, right_mem_cyclicOuterSubArc x x_min, rfl⟩ ?_
      rintro _ ⟨z, _, rfl⟩
      exact hmin (mem_univ z)
  rw [snakeCyclicDist, hs1, hs2, max_self]
  ring

/-- Tree-quotient chordal pre-distance
`d°_𝒯(p, q) = inf {d°_Y(x, y) : ρ_CRT(x) = p ∧ ρ_CRT(y) = q}` on `ContinuumTree a e`. -/
def snakeTreePreDist (e Y : C(Icc (0 : ℝ) a, ℝ)) (p q : ContinuumTree a e) : ℝ :=
  sInf {d : ℝ | ∃ x y : Icc (0 : ℝ) a,
    contourTreeQuot e x = p ∧ contourTreeQuot e y = q ∧ d = snakeCyclicDist Y x y}

/-- Definitional unfolding of `snakeTreePreDist`. -/
theorem snakeTreePreDist_def (e Y : C(Icc (0 : ℝ) a, ℝ)) (p q : ContinuumTree a e) :
    snakeTreePreDist e Y p q =
      sInf {d : ℝ | ∃ x y : Icc (0 : ℝ) a,
        contourTreeQuot e x = p ∧ contourTreeQuot e y = q ∧ d = snakeCyclicDist Y x y} := by
  rfl

private theorem nonempty_snakeTreePreDist_set (e Y : C(Icc (0 : ℝ) a, ℝ))
    (p q : ContinuumTree a e) :
    {d : ℝ | ∃ x y : Icc (0 : ℝ) a,
      contourTreeQuot e x = p ∧ contourTreeQuot e y = q ∧ d = snakeCyclicDist Y x y}.Nonempty := by
  obtain ⟨x, rfl⟩ := surjective_contourTreeQuot e p
  obtain ⟨y, rfl⟩ := surjective_contourTreeQuot e q
  exact ⟨snakeCyclicDist Y x y, x, y, rfl, rfl, rfl⟩

private theorem bddBelow_snakeTreePreDist_set (e Y : C(Icc (0 : ℝ) a, ℝ))
    (p q : ContinuumTree a e) :
    BddBelow {d : ℝ | ∃ x y : Icc (0 : ℝ) a,
      contourTreeQuot e x = p ∧ contourTreeQuot e y = q ∧ d = snakeCyclicDist Y x y} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, y, _, _, rfl⟩
  exact snakeCyclicDist_nonneg Y x y

/-- Nonnegativity `0 ≤ snakeTreePreDist e Y p q`. -/
theorem snakeTreePreDist_nonneg (e Y : C(Icc (0 : ℝ) a, ℝ)) (p q : ContinuumTree a e) :
    0 ≤ snakeTreePreDist e Y p q := by
  refine le_csInf (nonempty_snakeTreePreDist_set e Y p q) ?_
  rintro _ ⟨x, y, _, _, rfl⟩
  exact snakeCyclicDist_nonneg Y x y

/-- Upper bound `snakeTreePreDist e Y (ρ x) (ρ y) ≤ snakeCyclicDist Y x y`. -/
theorem snakeTreePreDist_le_snakeCyclicDist (e Y : C(Icc (0 : ℝ) a, ℝ))
    (x y : Icc (0 : ℝ) a) :
    snakeTreePreDist e Y (contourTreeQuot e x) (contourTreeQuot e y) ≤ snakeCyclicDist Y x y :=
  csInf_le (bddBelow_snakeTreePreDist_set e Y _ _) ⟨x, y, rfl, rfl, rfl⟩

@[simp, grind =]
theorem snakeTreePreDist_self (e Y : C(Icc (0 : ℝ) a, ℝ)) (p : ContinuumTree a e) :
    snakeTreePreDist e Y p p = 0 := by
  obtain ⟨x, rfl⟩ := surjective_contourTreeQuot e p
  apply le_antisymm _ (snakeTreePreDist_nonneg e Y _ _)
  exact (snakeTreePreDist_le_snakeCyclicDist e Y x x).trans_eq (snakeCyclicDist_self Y x)

/-- Symmetry `snakeTreePreDist e Y p q = snakeTreePreDist e Y q p`. -/
theorem snakeTreePreDist_comm (e Y : C(Icc (0 : ℝ) a, ℝ)) (p q : ContinuumTree a e) :
    snakeTreePreDist e Y p q = snakeTreePreDist e Y q p := by
  rw [snakeTreePreDist, snakeTreePreDist]
  congr 1
  ext d
  constructor
  · rintro ⟨x, y, rfl, rfl, rfl⟩
    exact ⟨y, x, rfl, rfl, snakeCyclicDist_comm Y x y⟩
  · rintro ⟨y, x, rfl, rfl, rfl⟩
    exact ⟨x, y, rfl, rfl, snakeCyclicDist_comm Y y x⟩

/-- Cost of a finite chain `p = a_0, a_1, ..., a_k = q` in `ContinuumTree a e` parameterized by
its interior waypoints `rs = [a_1, ..., a_{k-1}]`. -/
def snakeChainSum (e Y : C(Icc (0 : ℝ) a, ℝ)) :
    ContinuumTree a e → List (ContinuumTree a e) → ContinuumTree a e → ℝ
  | p, [], q => snakeTreePreDist e Y p q
  | p, r :: rs, q => snakeTreePreDist e Y p r + snakeChainSum e Y r rs q

@[simp, grind =]
theorem snakeChainSum_nil (e Y : C(Icc (0 : ℝ) a, ℝ)) (p q : ContinuumTree a e) :
    snakeChainSum e Y p [] q = snakeTreePreDist e Y p q := by
  rfl

@[simp, grind =]
theorem snakeChainSum_cons (e Y : C(Icc (0 : ℝ) a, ℝ)) (p r : ContinuumTree a e)
    (rs : List (ContinuumTree a e)) (q : ContinuumTree a e) :
    snakeChainSum e Y p (r :: rs) q = snakeTreePreDist e Y p r + snakeChainSum e Y r rs q := by
  rfl

/-- Nonnegativity of `snakeChainSum`. -/
theorem snakeChainSum_nonneg (e Y : C(Icc (0 : ℝ) a, ℝ)) :
    ∀ (p : ContinuumTree a e) (rs : List (ContinuumTree a e)) (q : ContinuumTree a e),
      0 ≤ snakeChainSum e Y p rs q
  | p, [], q => snakeTreePreDist_nonneg e Y p q
  | p, r :: rs, q =>
    add_nonneg (snakeTreePreDist_nonneg e Y p r) (snakeChainSum_nonneg e Y r rs q)

/-- Concatenation additivity of `snakeChainSum` across an intermediate vertex `r`. -/
theorem snakeChainSum_append (e Y : C(Icc (0 : ℝ) a, ℝ)) :
    ∀ (p : ContinuumTree a e) (rs₁ : List (ContinuumTree a e)) (r : ContinuumTree a e)
      (rs₂ : List (ContinuumTree a e)) (q : ContinuumTree a e),
      snakeChainSum e Y p (rs₁ ++ r :: rs₂) q =
        snakeChainSum e Y p rs₁ r + snakeChainSum e Y r rs₂ q
  | p, [], r, rs₂, q => by simp
  | p, w :: rs₁, r, rs₂, q => by
    simp only [List.cons_append, snakeChainSum_cons, snakeChainSum_append e Y w rs₁ r rs₂ q,
      add_assoc]

/-- Reversal symmetry of `snakeChainSum`. -/
theorem snakeChainSum_reverse (e Y : C(Icc (0 : ℝ) a, ℝ)) :
    ∀ (rs : List (ContinuumTree a e)) (p q : ContinuumTree a e),
      snakeChainSum e Y q rs.reverse p = snakeChainSum e Y p rs q
  | [], p, q => snakeTreePreDist_comm e Y q p
  | r :: rs, p, q => by
    rw [List.reverse_cons, snakeChainSum_append, snakeChainSum_nil, snakeChainSum_cons,
      snakeChainSum_reverse e Y rs r q, snakeTreePreDist_comm e Y r p, add_comm]

/-- Finite-chain Brownian-map pseudometric `d(p, q) = inf_{rs} snakeChainSum e Y p rs q` on
`ContinuumTree a e`. -/
def snakeChainDist (e Y : C(Icc (0 : ℝ) a, ℝ)) (p q : ContinuumTree a e) : ℝ :=
  sInf (range fun rs : List (ContinuumTree a e) ↦ snakeChainSum e Y p rs q)

/-- Definitional unfolding of `snakeChainDist`. -/
theorem snakeChainDist_def (e Y : C(Icc (0 : ℝ) a, ℝ)) (p q : ContinuumTree a e) :
    snakeChainDist e Y p q =
      sInf (range fun rs : List (ContinuumTree a e) ↦ snakeChainSum e Y p rs q) := by
  rfl

private theorem bddBelow_snakeChainSum_range (e Y : C(Icc (0 : ℝ) a, ℝ))
    (p q : ContinuumTree a e) :
    BddBelow (range fun rs : List (ContinuumTree a e) ↦ snakeChainSum e Y p rs q) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨rs, rfl⟩
  exact snakeChainSum_nonneg e Y p rs q

/-- Nonnegativity `0 ≤ snakeChainDist e Y p q`. -/
theorem snakeChainDist_nonneg (e Y : C(Icc (0 : ℝ) a, ℝ)) (p q : ContinuumTree a e) :
    0 ≤ snakeChainDist e Y p q := by
  refine le_csInf (range_nonempty _) ?_
  rintro _ ⟨rs, rfl⟩
  exact snakeChainSum_nonneg e Y p rs q

/-- Single-step upper bound `snakeChainDist e Y p q ≤ snakeTreePreDist e Y p q`. -/
theorem snakeChainDist_le_snakeTreePreDist (e Y : C(Icc (0 : ℝ) a, ℝ))
    (p q : ContinuumTree a e) :
    snakeChainDist e Y p q ≤ snakeTreePreDist e Y p q :=
  csInf_le (bddBelow_snakeChainSum_range e Y p q) ⟨[], rfl⟩

@[simp, grind =]
theorem snakeChainDist_self (e Y : C(Icc (0 : ℝ) a, ℝ)) (p : ContinuumTree a e) :
    snakeChainDist e Y p p = 0 :=
  le_antisymm
    ((snakeChainDist_le_snakeTreePreDist e Y p p).trans_eq (snakeTreePreDist_self e Y p))
    (snakeChainDist_nonneg e Y p p)

/-- Symmetry `snakeChainDist e Y p q = snakeChainDist e Y q p`. -/
theorem snakeChainDist_comm (e Y : C(Icc (0 : ℝ) a, ℝ)) (p q : ContinuumTree a e) :
    snakeChainDist e Y p q = snakeChainDist e Y q p := by
  rw [snakeChainDist, snakeChainDist]
  congr 1
  ext d
  constructor
  · rintro ⟨rs, rfl⟩
    exact ⟨rs.reverse, snakeChainSum_reverse e Y rs p q⟩
  · rintro ⟨rs, rfl⟩
    exact ⟨rs.reverse, snakeChainSum_reverse e Y rs q p⟩

/-- Triangle inequality for `snakeChainDist`. -/
theorem snakeChainDist_triangle (e Y : C(Icc (0 : ℝ) a, ℝ)) (p q r : ContinuumTree a e) :
    snakeChainDist e Y p r ≤ snakeChainDist e Y p q + snakeChainDist e Y q r := by
  -- Use `csInf_add` / pairwise upper bound: for all `rs₁, rs₂`,
  -- `snakeChainDist e Y p r ≤ snakeChainSum e Y p rs₁ q + snakeChainSum e Y q rs₂ r`.
  have hpair : ∀ (rs₁ rs₂ : List (ContinuumTree a e)),
      snakeChainDist e Y p r ≤ snakeChainSum e Y p rs₁ q + snakeChainSum e Y q rs₂ r := by
    intro rs₁ rs₂
    rw [← snakeChainSum_append e Y p rs₁ q rs₂ r]
    exact csInf_le (bddBelow_snakeChainSum_range e Y p r) ⟨rs₁ ++ q :: rs₂, rfl⟩
  have hleft : ∀ rs₁ : List (ContinuumTree a e),
      snakeChainDist e Y p r - snakeChainSum e Y p rs₁ q ≤ snakeChainDist e Y q r := by
    intro rs₁
    refine le_csInf (range_nonempty _) ?_
    rintro _ ⟨rs₂, rfl⟩
    linarith [hpair rs₁ rs₂]
  have hright : snakeChainDist e Y p r - snakeChainDist e Y q r ≤ snakeChainDist e Y p q := by
    refine le_csInf (range_nonempty _) ?_
    rintro _ ⟨rs₁, rfl⟩
    linarith [hleft rs₁]
  linarith

/-- Point carrier on `ContinuumTree a e` endowed with the `snakeChainDist e Y` pseudometric. -/
@[ext]
structure SnakeMapPoint (a : ℝ) (e Y : C(Icc (0 : ℝ) a, ℝ)) where
  /-- Underlying tree quotient element. -/
  val : ContinuumTree a e

/-- Pseudometric space structure on `SnakeMapPoint a e Y` induced by `snakeChainDist e Y`. -/
instance instPseudoMetricSpaceSnakeMapPoint (a : ℝ) (e Y : C(Icc (0 : ℝ) a, ℝ)) :
    PseudoMetricSpace (SnakeMapPoint a e Y) where
  dist p q := snakeChainDist e Y p.val q.val
  dist_self p := snakeChainDist_self e Y p.val
  dist_comm p q := snakeChainDist_comm e Y p.val q.val
  dist_triangle p q r := snakeChainDist_triangle e Y p.val q.val r.val
  edist p q := ENNReal.ofReal (snakeChainDist e Y p.val q.val)
  edist_dist _ _ := rfl

@[simp, grind =]
theorem dist_snakeMapPoint (e Y : C(Icc (0 : ℝ) a, ℝ)) (p q : SnakeMapPoint a e Y) :
    dist p q = snakeChainDist e Y p.val q.val := by
  rfl

/-- Continuity of `x ↦ ⟨contourTreeQuot e x⟩` from `Icc (0 : ℝ) a` into `SnakeMapPoint a e Y`. -/
theorem continuous_toSnakeMapPoint (e Y : C(Icc (0 : ℝ) a, ℝ)) :
    Continuous (fun x : Icc (0 : ℝ) a ↦ (⟨contourTreeQuot e x⟩ : SnakeMapPoint a e Y)) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuousAt_iff.mp (continuous_contourPoint Y).continuousAt ε hε
  refine ⟨δ, hδ, fun y hyx ↦ ?_⟩
  have hle : dist (⟨contourTreeQuot e y⟩ : SnakeMapPoint a e Y) ⟨contourTreeQuot e x⟩ ≤
      dist (⟨y⟩ : ContourPoint a Y) ⟨x⟩ :=
    (snakeChainDist_le_snakeTreePreDist e Y _ _).trans
      ((snakeTreePreDist_le_snakeCyclicDist e Y y x).trans
        (snakeCyclicDist_le_contourTreeDist Y y x))
  exact hle.trans_lt (hcont hyx)

/-- Compactness of `SnakeMapPoint a e Y` as a continuous image of `[0, a]`. -/
instance instCompactSpaceSnakeMapPoint (a : ℝ) (e Y : C(Icc (0 : ℝ) a, ℝ)) :
    CompactSpace (SnakeMapPoint a e Y) := by
  rw [← isCompact_univ_iff]
  have huniv : (univ : Set (SnakeMapPoint a e Y)) =
      (fun x : Icc (0 : ℝ) a ↦ (⟨contourTreeQuot e x⟩ : SnakeMapPoint a e Y)) '' univ := by
    ext ⟨p⟩
    obtain ⟨x, rfl⟩ := surjective_contourTreeQuot e p
    exact ⟨fun _ ↦ ⟨x, mem_univ x, rfl⟩, fun _ ↦ mem_univ _⟩
  rw [huniv]
  exact isCompact_univ.image (continuous_toSnakeMapPoint e Y)

/-- **Brownian-snake planar map metric space** `(𝒮, d)` encoded by `(e, Y)` on `[0, a]`, defined
as the metric separation quotient of `SnakeMapPoint a e Y`. -/
abbrev SnakePlanarMap (a : ℝ) (e Y : C(Icc (0 : ℝ) a, ℝ)) :=
  SeparationQuotient (SnakeMapPoint a e Y)

/-- Compactness of `SnakePlanarMap a e Y`. -/
instance instCompactSpaceSnakePlanarMap (a : ℝ) (e Y : C(Icc (0 : ℝ) a, ℝ)) :
    CompactSpace (SnakePlanarMap a e Y) := by
  rw [← isCompact_univ_iff, ← SeparationQuotient.surjective_mk.range_eq, ← image_univ]
  exact isCompact_univ.image SeparationQuotient.continuous_mk

/-- Canonical contour-to-planar-map quotient projection `ρ_BM : Icc (0 : ℝ) a → SnakePlanarMap`. -/
def snakePlanarQuot (e Y : C(Icc (0 : ℝ) a, ℝ)) (x : Icc (0 : ℝ) a) : SnakePlanarMap a e Y :=
  SeparationQuotient.mk ⟨contourTreeQuot e x⟩

/-- Definitional unfolding of `snakePlanarQuot`. -/
theorem snakePlanarQuot_def (e Y : C(Icc (0 : ℝ) a, ℝ)) (x : Icc (0 : ℝ) a) :
    snakePlanarQuot e Y x = SeparationQuotient.mk ⟨contourTreeQuot e x⟩ := by
  rfl

@[simp, grind =]
theorem dist_snakePlanarQuot (e Y : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) :
    dist (snakePlanarQuot e Y x) (snakePlanarQuot e Y y) =
      snakeChainDist e Y (contourTreeQuot e x) (contourTreeQuot e y) := by
  exact SeparationQuotient.dist_mk
    (⟨contourTreeQuot e x⟩ : SnakeMapPoint a e Y) ⟨contourTreeQuot e y⟩

/-- Surjectivity of `snakePlanarQuot e Y` onto `SnakePlanarMap a e Y`. -/
theorem surjective_snakePlanarQuot (e Y : C(Icc (0 : ℝ) a, ℝ)) :
    Function.Surjective (snakePlanarQuot e Y) := by
  intro z
  obtain ⟨⟨p⟩, rfl⟩ := SeparationQuotient.surjective_mk z
  obtain ⟨x, rfl⟩ := surjective_contourTreeQuot e p
  exact ⟨x, rfl⟩

/-- Continuity of `snakePlanarQuot e Y` from `[0, a]` onto `SnakePlanarMap a e Y`. -/
theorem continuous_snakePlanarQuot (e Y : C(Icc (0 : ℝ) a, ℝ)) :
    Continuous (snakePlanarQuot e Y) :=
  SeparationQuotient.continuous_mk.comp (continuous_toSnakeMapPoint e Y)

/-- Upper bound `d(ρ_BM(x), ρ_BM(y)) ≤ snakeCyclicDist Y x y`. -/
theorem dist_snakePlanarQuot_le_snakeCyclicDist (e Y : C(Icc (0 : ℝ) a, ℝ))
    (x y : Icc (0 : ℝ) a) :
    dist (snakePlanarQuot e Y x) (snakePlanarQuot e Y y) ≤ snakeCyclicDist Y x y := by
  rw [dist_snakePlanarQuot]
  exact (snakeChainDist_le_snakeTreePreDist e Y _ _).trans
    (snakeTreePreDist_le_snakeCyclicDist e Y x y)

/-- Canonical Borel area measure `ν` on `SnakePlanarMap a e Y` (`0 ≤ a`), pushing forward
restricted Lebesgue measure on `[0, a]` along `snakePlanarQuot e Y ∘ projIcc`. -/
def snakePlanarMeasure (ha : 0 ≤ a) (e Y : C(Icc (0 : ℝ) a, ℝ)) :
    @Measure (SnakePlanarMap a e Y) (borel (SnakePlanarMap a e Y)) :=
  @Measure.map ℝ (SnakePlanarMap a e Y) _ (borel (SnakePlanarMap a e Y))
    (snakePlanarQuot e Y ∘ Set.projIcc 0 a ha) (volume.restrict (Icc (0 : ℝ) a))

/-- Definitional unfolding of `snakePlanarMeasure`. -/
theorem snakePlanarMeasure_def (ha : 0 ≤ a) (e Y : C(Icc (0 : ℝ) a, ℝ)) :
    snakePlanarMeasure ha e Y =
      @Measure.map ℝ (SnakePlanarMap a e Y) _ (borel (SnakePlanarMap a e Y))
        (snakePlanarQuot e Y ∘ Set.projIcc 0 a ha) (volume.restrict (Icc (0 : ℝ) a)) := by
  rfl

/-- Total area mass `ν(𝒮) = ENNReal.ofReal a` on `SnakePlanarMap a e Y`. -/
@[simp, grind =]
theorem snakePlanarMeasure_univ (ha : 0 ≤ a) (e Y : C(Icc (0 : ℝ) a, ℝ)) :
    snakePlanarMeasure ha e Y univ = ENNReal.ofReal a := by
  let _ : MeasurableSpace (SnakePlanarMap a e Y) := borel (SnakePlanarMap a e Y)
  have _ : BorelSpace (SnakePlanarMap a e Y) := ⟨rfl⟩
  have hmeas : Measurable (snakePlanarQuot e Y ∘ Set.projIcc 0 a ha) :=
    ((continuous_snakePlanarQuot e Y).comp continuous_projIcc).measurable
  rw [snakePlanarMeasure_def, Measure.map_apply hmeas MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]

/-! ### 3. Tree Compatibility, Cactus Bound, Geodesic Root Distance, and Diameter Bounds -/

/-- Tree-compatibility predicate expressing that the snake label `Y` is constant along fibers of
the continuum tree quotient `contourTreeQuot e`. -/
def IsTreeCompatibleLabel (e Y : C(Icc (0 : ℝ) a, ℝ)) : Prop :=
  ∀ ⦃x y : Icc (0 : ℝ) a⦄, contourTreeDist e x y = 0 → Y x = Y y

/-- Definitional characterization of `IsTreeCompatibleLabel`. -/
theorem isTreeCompatibleLabel_iff (e Y : C(Icc (0 : ℝ) a, ℝ)) :
    IsTreeCompatibleLabel e Y ↔
      ∀ ⦃x y : Icc (0 : ℝ) a⦄, contourTreeDist e x y = 0 → Y x = Y y := by
  rfl

/-- Every continuous contour `e` is tree-compatible with itself. -/
theorem isTreeCompatibleLabel_self (e : C(Icc (0 : ℝ) a, ℝ)) :
    IsTreeCompatibleLabel e e := by
  intro x y h0
  have h := (abs_sub_le_contourTreeDist e x y).trans_eq h0
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- Well-defined label function induced on `ContinuumTree a e` by a tree-compatible `Y`. -/
def treeQuotientLabel {e Y : C(Icc (0 : ℝ) a, ℝ)} (hY : IsTreeCompatibleLabel e Y)
    (p : ContinuumTree a e) : ℝ :=
  Quotient.liftOn' p (fun x ↦ Y x.val) fun x y hxy ↦
    hY (by
      have hmk : SeparationQuotient.mk x = SeparationQuotient.mk y := Quotient.sound' hxy
      have hd : dist (SeparationQuotient.mk x) (SeparationQuotient.mk y) = 0 := by
        rw [hmk, dist_self]
      rwa [SeparationQuotient.dist_mk, dist_contourPoint] at hd)

@[simp, grind =]
theorem treeQuotientLabel_mk {e Y : C(Icc (0 : ℝ) a, ℝ)} (hY : IsTreeCompatibleLabel e Y)
    (x : Icc (0 : ℝ) a) :
    treeQuotientLabel hY (contourTreeQuot e x) = Y x := by
  rfl

private theorem abs_sub_treeQuotientLabel_le_preDist {e Y : C(Icc (0 : ℝ) a, ℝ)}
    (hY : IsTreeCompatibleLabel e Y) (p q : ContinuumTree a e) :
    |treeQuotientLabel hY p - treeQuotientLabel hY q| ≤ snakeTreePreDist e Y p q := by
  refine le_csInf (nonempty_snakeTreePreDist_set e Y p q) ?_
  rintro _ ⟨x, y, rfl, rfl, rfl⟩
  simpa using abs_sub_le_snakeCyclicDist Y x y

private theorem abs_sub_treeQuotientLabel_le_chainSum {e Y : C(Icc (0 : ℝ) a, ℝ)}
    (hY : IsTreeCompatibleLabel e Y) :
    ∀ (p : ContinuumTree a e) (rs : List (ContinuumTree a e)) (q : ContinuumTree a e),
      |treeQuotientLabel hY p - treeQuotientLabel hY q| ≤ snakeChainSum e Y p rs q
  | p, [], q => abs_sub_treeQuotientLabel_le_preDist hY p q
  | p, r :: rs, q =>
    (abs_sub_le (treeQuotientLabel hY p) (treeQuotientLabel hY r) (treeQuotientLabel hY q)).trans
      (add_le_add (abs_sub_treeQuotientLabel_le_preDist hY p r)
        (abs_sub_treeQuotientLabel_le_chainSum hY r rs q))

/-- **Cactus Lower Bound**: for any tree-compatible label `Y`, the planar-map distance dominates
label differences `|Y(x) - Y(y)| ≤ d(ρ_BM(x), ρ_BM(y))` for all `x, y ∈ [0, a]`. -/
theorem abs_sub_le_dist_snakePlanarQuot {e Y : C(Icc (0 : ℝ) a, ℝ)}
    (hY : IsTreeCompatibleLabel e Y) (x y : Icc (0 : ℝ) a) :
    |Y x - Y y| ≤ dist (snakePlanarQuot e Y x) (snakePlanarQuot e Y y) := by
  rw [dist_snakePlanarQuot, snakeChainDist]
  refine le_csInf (range_nonempty _) ?_
  rintro _ ⟨rs, rfl⟩
  simpa using
    abs_sub_treeQuotientLabel_le_chainSum hY (contourTreeQuot e x) rs (contourTreeQuot e y)

/-- **Geodesic Root Distance Identity**: if `Y` is tree-compatible with `e` and attains its global
minimum on `[0, a]` at `x_min`, then `d(ρ_BM(x), ρ_BM(x_min)) = Y(x) - Y(x_min)` for every
`x ∈ [0, a]`. -/
theorem dist_snakePlanarQuot_of_isMinOn {e Y : C(Icc (0 : ℝ) a, ℝ)}
    (hY : IsTreeCompatibleLabel e Y) {x_min : Icc (0 : ℝ) a} (hmin : IsMinOn Y univ x_min)
    (x : Icc (0 : ℝ) a) :
    dist (snakePlanarQuot e Y x) (snakePlanarQuot e Y x_min) = Y x - Y x_min := by
  apply le_antisymm
  · exact (dist_snakePlanarQuot_le_snakeCyclicDist e Y x x_min).trans_eq
      (snakeCyclicDist_of_isMinOn hmin x)
  · have hnn : 0 ≤ Y x - Y x_min := sub_nonneg.mpr (hmin (mem_univ x))
    exact (abs_of_nonneg hnn) ▸ abs_sub_le_dist_snakePlanarQuot hY x x_min

/-- **Oscillation Diameter Upper Bound**: for `0 ≤ a` and any `e, Y : C(Icc (0 : ℝ) a, ℝ)`,
`diam(SnakePlanarMap a e Y) ≤ 2 * (sSup (range Y) - sInf (range Y))`. -/
theorem diam_snakePlanarMap_le_two_mul_osc (ha : 0 ≤ a) (e Y : C(Icc (0 : ℝ) a, ℝ)) :
    Metric.diam (univ : Set (SnakePlanarMap a e Y)) ≤
      2 * (sSup (range Y) - sInf (range Y)) := by
  have _ : Nonempty (Icc (0 : ℝ) a) := ⟨⟨0, left_mem_Icc.mpr ha⟩⟩
  have hcomp_range : IsCompact (range Y) := isCompact_range Y.continuous
  obtain ⟨x_min, -, hmin_eq⟩ :=
    (isCompact_univ.image Y.continuous).sInf_mem (univ_nonempty.image Y)
  have hmin : IsMinOn Y univ x_min := by
    intro z _
    rw [hmin_eq]
    exact csInf_le (isCompact_univ.image Y.continuous).bddBelow ⟨z, mem_univ z, rfl⟩
  have hsInf_eq : sInf (range Y) = Y x_min := by
    rw [← image_univ, hmin_eq]
  have hosc_nn : 0 ≤ 2 * (sSup (range Y) - sInf (range Y)) := by
    have hle : Y x_min ≤ sSup (range Y) := le_csSup hcomp_range.bddAbove (mem_range_self x_min)
    linarith [hsInf_eq]
  refine Metric.diam_le_of_forall_dist_le hosc_nn fun p _ q _ ↦ ?_
  obtain ⟨x, rfl⟩ := surjective_snakePlanarQuot e Y p
  obtain ⟨y, rfl⟩ := surjective_snakePlanarQuot e Y q
  have hx_le : dist (snakePlanarQuot e Y x) (snakePlanarQuot e Y x_min) ≤ Y x - Y x_min :=
    (dist_snakePlanarQuot_le_snakeCyclicDist e Y x x_min).trans_eq
      (snakeCyclicDist_of_isMinOn hmin x)
  have hy_le : dist (snakePlanarQuot e Y x_min) (snakePlanarQuot e Y y) ≤ Y y - Y x_min := by
    rw [dist_comm]
    exact (dist_snakePlanarQuot_le_snakeCyclicDist e Y y x_min).trans_eq
      (snakeCyclicDist_of_isMinOn hmin y)
  have hx_sup : Y x ≤ sSup (range Y) := le_csSup hcomp_range.bddAbove (mem_range_self x)
  have hy_sup : Y y ≤ sSup (range Y) := le_csSup hcomp_range.bddAbove (mem_range_self y)
  calc dist (snakePlanarQuot e Y x) (snakePlanarQuot e Y y)
      ≤ dist (snakePlanarQuot e Y x) (snakePlanarQuot e Y x_min) +
          dist (snakePlanarQuot e Y x_min) (snakePlanarQuot e Y y) := dist_triangle _ _ _
    _ ≤ (Y x - Y x_min) + (Y y - Y x_min) := add_le_add hx_le hy_le
    _ ≤ 2 * (sSup (range Y) - sInf (range Y)) := by linarith [hsInf_eq]

/-- **Supremum-Norm Diameter Upper Bound**: for `0 ≤ a` and any `e, Y : C(Icc (0 : ℝ) a, ℝ)`,
`diam(SnakePlanarMap a e Y) ≤ 4 * ‖Y‖`. -/
theorem diam_snakePlanarMap_le_four_mul_norm (ha : 0 ≤ a) (e Y : C(Icc (0 : ℝ) a, ℝ)) :
    Metric.diam (univ : Set (SnakePlanarMap a e Y)) ≤ 4 * ‖Y‖ := by
  have _ : Nonempty (Icc (0 : ℝ) a) := ⟨⟨0, left_mem_Icc.mpr ha⟩⟩
  have hsup : sSup (range Y) ≤ ‖Y‖ := by
    refine csSup_le (range_nonempty Y) ?_
    rintro _ ⟨x, rfl⟩
    exact (le_abs_self (Y x)).trans (Y.norm_coe_le_norm x)
  have hinf : -‖Y‖ ≤ sInf (range Y) := by
    refine le_csInf (range_nonempty Y) ?_
    rintro _ ⟨x, rfl⟩
    have := Y.norm_coe_le_norm x
    rw [Real.norm_eq_abs, abs_le] at this
    exact this.1
  calc Metric.diam (univ : Set (SnakePlanarMap a e Y))
      ≤ 2 * (sSup (range Y) - sInf (range Y)) := diam_snakePlanarMap_le_two_mul_osc ha e Y
    _ ≤ 4 * ‖Y‖ := by linarith

/-- Canonical parabolic excursion `t ↦ t * (1 - t)` on `unitInterval = Icc (0 : ℝ) 1`. -/
def parabolicContour : C(unitInterval, ℝ) where
  toFun t := (t : ℝ) * (1 - (t : ℝ))
  continuous_toFun := continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val)

@[simp, grind =]
theorem parabolicContour_apply (t : unitInterval) :
    parabolicContour t = (t : ℝ) * (1 - (t : ℝ)) := by
  rfl

/-- Non-degenerate realization: the planar map `SnakePlanarMap 1 parabolicContour parabolicContour`
has strictly positive diameter `≥ 1 / 4`. -/
theorem quarter_le_diam_snakePlanarMap_parabolic :
    (1 / 4 : ℝ) ≤
      Metric.diam (univ : Set (SnakePlanarMap 1 parabolicContour parabolicContour)) := by
  let x₀ : unitInterval := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let x_half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hmin : IsMinOn parabolicContour univ x₀ := by
    intro t _
    change (0 : ℝ) * (1 - 0) ≤ (t : ℝ) * (1 - (t : ℝ))
    nlinarith [t.2.1, t.2.2]
  have hd : dist (snakePlanarQuot parabolicContour parabolicContour x_half)
      (snakePlanarQuot parabolicContour parabolicContour x₀) = 1 / 4 := by
    rw [dist_snakePlanarQuot_of_isMinOn (isTreeCompatibleLabel_self parabolicContour) hmin]
    change (1 / 2 : ℝ) * (1 - 1 / 2) - 0 * (1 - 0) = 1 / 4
    norm_num
  rw [← hd]
  exact Metric.dist_le_diam_of_mem isBounded_of_compactSpace (mem_univ _) (mem_univ _)

/-- Sharpness counterexample: a constant contour `0` and the identity function `t ↦ t` on
`unitInterval` violate `IsTreeCompatibleLabel`. -/
theorem not_isTreeCompatibleLabel_constZero_id :
    ¬ IsTreeCompatibleLabel (ContinuousMap.const unitInterval 0)
        ⟨Subtype.val, continuous_subtype_val⟩ := by
  intro hcompat
  let x₀ : unitInterval := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let x₁ : unitInterval := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have hd0 : contourTreeDist (ContinuousMap.const unitInterval 0) x₀ x₁ = 0 := by
    rw [contourTreeDist]
    have hs : sInf (⇑(ContinuousMap.const unitInterval (0 : ℝ)) '' uIcc x₀ x₁) = 0 := by
      have himg : ⇑(ContinuousMap.const unitInterval (0 : ℝ)) '' uIcc x₀ x₁ = {0} := by
        ext v
        simp only [mem_image, ContinuousMap.const_apply, mem_singleton_iff]
        exact ⟨fun ⟨_, _, hv⟩ ↦ hv.symm, fun hv ↦ ⟨x₀, left_mem_uIcc, hv.symm⟩⟩
      rw [himg, csInf_singleton]
    rw [hs]
    simp
  have heq := hcompat hd0
  change (0 : ℝ) = 1 at heq
  norm_num at heq

end SnakePlanarMap

end ProbabilityTheory
