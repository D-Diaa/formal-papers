/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.MetricSpace.BoundedCompleteCat
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.UnitInterval

/-!
# Contraction and Parameterized Fixed-Point Combinators on 1-Bounded Metric Spaces

Develops Banach contraction and parameterized fixed-point combinators on nonempty 1-bounded
complete metric spaces equipped with the rescaling combinator `Metric.BoundedScaled` and the
truncated $\ell^1$ tensor product `Metric.BoundedTensor`, together with their morphisms in
`CategoryTheory.BoundedCompleteMetricCat`. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Metric.BoundedScaled.fixPoint`: unique Banach fixed point of `y ↦ g (mk p y)` for a
  non-expansive map `g : BoundedScaled p Y → Y` with `p < 1`.
* `PaperLib.Metric.BoundedScaled.fixMap`: non-expansive fixed-point combinator
  `[BoundedScaled p Y, Y] → BoundedScaled (1 - p) Y`.
* `PaperLib.Metric.BoundedScaled.fpFun`, `PaperLib.Metric.BoundedScaled.fpMap`: parameterized
  fixed-point combinator sending a non-expansive map
  `BoundedScaled (1 - p) X ⊗ BoundedScaled p Y → Y` to a non-expansive map `X → Y`.
* `PaperLib.CategoryTheory.BoundedCompleteMetricCat.fixHom`,
  `PaperLib.CategoryTheory.BoundedCompleteMetricCat.fpHom`: categorical fixed-point morphisms in
  `BoundedCompleteMetricCat`.
* `PaperLib.Metric.BoundedScaled.unitIntervalAffineMap`,
  `PaperLib.Metric.BoundedScaled.boolNotScaledOneMap`: concrete contraction map on `unitInterval`
  and non-expansive fixed-point-free map at `p = 1` on `BoundedDiscrete Bool`.

## Main results

* `PaperLib.Metric.BoundedScaled.contractingWith_of_nonExpansive`: every non-expansive map
  `BoundedScaled p Y → Y` with `p < 1` induces a `p`-contraction on `Y` (uniformly covering
  both `p = 0` and `0 < p < 1`).
* `PaperLib.Metric.BoundedScaled.fixPoint_eq`, `PaperLib.Metric.BoundedScaled.fixPoint_unique`,
  `PaperLib.Metric.BoundedScaled.mul_dist_fixPoint_le`: fixed-point identity, uniqueness, and
  quantitative Lipschitz dependence on the contraction map.
* `PaperLib.Metric.BoundedScaled.fpFun_eq`, `PaperLib.Metric.BoundedScaled.fpFun_unique`,
  `PaperLib.Metric.BoundedScaled.dist_fpFun_le`: fixed-point identity, uniqueness, and
  non-expansiveness for the parameterized fixed-point combinator.
* `PaperLib.CategoryTheory.BoundedCompleteMetricCat.fixHom_isFixedPt`,
  `PaperLib.CategoryTheory.BoundedCompleteMetricCat.fixHom_unique`,
  `PaperLib.CategoryTheory.BoundedCompleteMetricCat.fpHom_isFixedPt`,
  `PaperLib.CategoryTheory.BoundedCompleteMetricCat.fpHom_unique`,
  `PaperLib.CategoryTheory.BoundedCompleteMetricCat.curryMap_comp_fixHom`,
  `PaperLib.CategoryTheory.BoundedCompleteMetricCat.curryMap_comp_fixHom_apply`,
  `PaperLib.CategoryTheory.BoundedCompleteMetricCat.curry_braiding_comp_fixHom`: categorical
  fixed-point equations, uniqueness, and currying coherence in `BoundedCompleteMetricCat`.
* `PaperLib.Metric.BoundedScaled.fixPoint_unitIntervalAffineMap`,
  `PaperLib.Metric.BoundedScaled.no_fixedPoint_boolNotScaledOneMap`: positive contraction
  evaluation on `unitInterval` and sharpness counterexample at `p = 1`.

## References

* S. Banach, *Sur les opérations dans les ensembles abstraits et leur application aux équations
  intégrales* (1922), Fundamenta Mathematicae **3**, 133–181, doi:10.4064/fm-3-1-133-181.
* P. America and J. Rutten, *Solving reflexive domain equations in a category of complete metric
  spaces* (1989), Journal of Computer and System Sciences **39**, 343–375,
  doi:10.1016/0022-0000(89)90027-5.
* K. Goebel and W. A. Kirk, *Topics in Metric Fixed Point Theory* (1990), Cambridge University
  Press, ISBN 9780521382892, doi:10.1017/cbo9780511526152.
* J. J. M. M. Rutten, *Elements of generalized ultrametric domain theory* (1996), Theoretical
  Computer Science **170**, 349–381, doi:10.1016/0304-3975(95)00013-5.
* A. Granas and J. Dugundji, *Fixed Point Theory* (2003), Springer Monographs in Mathematics,
  Springer-Verlag, New York, ISBN 9781441918055, doi:10.1007/978-0-387-21593-8.

## Tags

fixed point, Banach contraction, 1-bounded metric space, parameterized fixed point,
monoidal closed category
-/

public section

open Metric
open CategoryTheory
open CategoryTheory.BoundedCompleteMetricCat hiding tensorObj comp_apply
open scoped ENNReal NNReal

universe u v

namespace PaperLib

namespace Metric.BoundedScaled

/-! ### Contraction and Fixed-Point Combinator on `BoundedScaled` -/

private theorem one_sub_coe_ne_zero {p : ℝ≥0} (hp : p < 1) :
    (((1 - p : ℝ≥0) : ℝ≥0∞)) ≠ 0 :=
  ENNReal.coe_ne_zero.mpr (tsub_pos_of_lt hp).ne'

private theorem one_sub_coe_toReal {p : ℝ≥0} (hp : p < 1) :
    ((((1 - p : ℝ≥0) : ℝ≥0∞)).toReal) = 1 - (p : ℝ) := by
  rw [ENNReal.coe_toReal, NNReal.coe_sub hp.le, NNReal.coe_one]

section Contraction

variable {Y : Type v} [MetricSpace Y] [IsOneBoundedMetric Y]

/-- Every non-expansive map `BoundedScaled p Y → Y` with `p < 1` induces a `p`-contraction on
`Y` via precomposition with `BoundedScaled.mk (p : ℝ≥0∞)`. -/
theorem contractingWith_of_nonExpansive {p : ℝ≥0} (hp : p < 1)
    (g : BoundedNonExpansiveMap (BoundedScaled (p : ℝ≥0∞) Y) Y) :
    ContractingWith p (fun y : Y ↦ g (BoundedScaled.mk (p : ℝ≥0∞) y)) := by
  refine ⟨hp, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  have hle := g.dist_le (BoundedScaled.mk (p : ℝ≥0∞) y₁) (BoundedScaled.mk (p : ℝ≥0∞) y₂)
  by_cases hp0 : p = 0
  · subst hp0
    have heq : BoundedScaled.mk (0 : ℝ≥0∞) y₁ = BoundedScaled.mk (0 : ℝ≥0∞) y₂ :=
      Subsingleton.elim _ _
    simp [heq]
  · have hne0 : (p : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hp0
    have hnetop : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    rw [BoundedScaled.dist_mk_of_ne_zero_ne_top hne0 hnetop, ENNReal.coe_toReal] at hle
    exact hle.trans (min_le_left _ _)

section FixPoint

variable [CompleteSpace Y] [Nonempty Y]

/-- Unique Banach fixed point of `y ↦ g (BoundedScaled.mk p y)` for a non-expansive map
`g : BoundedScaled p Y → Y` with `p < 1` on a nonempty 1-bounded complete metric space `Y`. -/
noncomputable def fixPoint {p : ℝ≥0} (hp : p < 1)
    (g : BoundedNonExpansiveMap (BoundedScaled (p : ℝ≥0∞) Y) Y) : Y :=
  (contractingWith_of_nonExpansive hp g).fixedPoint (fun y : Y ↦ g (BoundedScaled.mk (p : ℝ≥0∞) y))

/-- Fixed-point identity for `fixPoint`. -/
theorem fixPoint_eq {p : ℝ≥0} (hp : p < 1)
    (g : BoundedNonExpansiveMap (BoundedScaled (p : ℝ≥0∞) Y) Y) :
    g (BoundedScaled.mk (p : ℝ≥0∞) (fixPoint hp g)) = fixPoint hp g :=
  (contractingWith_of_nonExpansive hp g).fixedPoint_isFixedPt

/-- Uniqueness of the fixed point `fixPoint hp g`. -/
theorem fixPoint_unique {p : ℝ≥0} (hp : p < 1)
    (g : BoundedNonExpansiveMap (BoundedScaled (p : ℝ≥0∞) Y) Y) {y : Y}
    (hy : g (BoundedScaled.mk (p : ℝ≥0∞) y) = y) : y = fixPoint hp g :=
  (contractingWith_of_nonExpansive hp g).fixedPoint_unique hy

/-- Quantitative stability estimate for `fixPoint`:
`(1 - p) * dist (fixPoint hp g) (fixPoint hp g') ≤ dist g g'`. -/
theorem mul_dist_fixPoint_le {p : ℝ≥0} (hp : p < 1)
    (g g' : BoundedNonExpansiveMap (BoundedScaled (p : ℝ≥0∞) Y) Y) :
    (1 - (p : ℝ)) * dist (fixPoint hp g) (fixPoint hp g') ≤ dist g g' := by
  have hle : dist (fixPoint hp g) (fixPoint hp g') ≤
      dist g g' + (p : ℝ) * dist (fixPoint hp g) (fixPoint hp g') := by
    calc dist (fixPoint hp g) (fixPoint hp g')
      _ = dist (g (BoundedScaled.mk (p : ℝ≥0∞) (fixPoint hp g)))
            (g' (BoundedScaled.mk (p : ℝ≥0∞) (fixPoint hp g'))) := by
          rw [fixPoint_eq hp g, fixPoint_eq hp g']
      _ ≤ dist (g (BoundedScaled.mk (p : ℝ≥0∞) (fixPoint hp g)))
            (g' (BoundedScaled.mk (p : ℝ≥0∞) (fixPoint hp g))) +
          dist (g' (BoundedScaled.mk (p : ℝ≥0∞) (fixPoint hp g)))
            (g' (BoundedScaled.mk (p : ℝ≥0∞) (fixPoint hp g'))) := dist_triangle _ _ _
      _ ≤ dist g g' + (p : ℝ) * dist (fixPoint hp g) (fixPoint hp g') :=
          add_le_add
            (BoundedNonExpansiveMap.dist_apply_le_dist g g'
              (BoundedScaled.mk (p : ℝ≥0∞) (fixPoint hp g)))
            ((contractingWith_of_nonExpansive hp g').2.dist_le_mul (fixPoint hp g)
              (fixPoint hp g'))
  linarith

/-- Non-expansive fixed-point combinator sending `g : BoundedScaled p Y → Y` (`p < 1`) to its
unique fixed point viewed inside `BoundedScaled (1 - p) Y`. -/
noncomputable def fixMap {p : ℝ≥0} (hp : p < 1) :
    NonExpansiveMap (BoundedNonExpansiveMap (BoundedScaled (p : ℝ≥0∞) Y) Y)
      (BoundedScaled (((1 - p : ℝ≥0) : ℝ≥0∞)) Y) :=
  NonExpansiveMap.ofDistLe
    (fun g ↦ BoundedScaled.mk (((1 - p : ℝ≥0) : ℝ≥0∞)) (fixPoint hp g)) fun g g' ↦ by
      rw [BoundedScaled.dist_mk_of_ne_zero_ne_top (one_sub_coe_ne_zero hp) ENNReal.coe_ne_top,
        one_sub_coe_toReal hp]
      exact (min_le_left _ _).trans (mul_dist_fixPoint_le hp g g')

/-- Application of `fixMap` evaluates to `BoundedScaled.mk (1 - p) (fixPoint hp g)`. -/
@[simp, grind =]
theorem fixMap_apply {p : ℝ≥0} (hp : p < 1)
    (g : BoundedNonExpansiveMap (BoundedScaled (p : ℝ≥0∞) Y) Y) :
    fixMap hp g = BoundedScaled.mk (((1 - p : ℝ≥0) : ℝ≥0∞)) (fixPoint hp g) := by rfl

/-! ### Parameterized Fixed-Point Combinator -/

section Parameterized

variable {X : Type u} [MetricSpace X]

/-- Parameterized Banach fixed point: given a non-expansive map
`f : BoundedScaled (1 - p) X ⊗ BoundedScaled p Y → Y` with `p < 1`, sends `x : X` to the unique
fixed point of `y ↦ f ⟨mk (1 - p) x, mk p y⟩`. -/
noncomputable def fpFun {p : ℝ≥0} (hp : p < 1)
    (f : NonExpansiveMap
      (BoundedTensor (BoundedScaled (((1 - p : ℝ≥0) : ℝ≥0∞)) X)
        (BoundedScaled (p : ℝ≥0∞) Y)) Y) (x : X) : Y :=
  fixPoint hp (BoundedNonExpansiveMap.curryMap f (BoundedScaled.mk (((1 - p : ℝ≥0) : ℝ≥0∞)) x))

/-- Parameterized fixed-point identity for `fpFun`. -/
theorem fpFun_eq {p : ℝ≥0} (hp : p < 1)
    (f : NonExpansiveMap
      (BoundedTensor (BoundedScaled (((1 - p : ℝ≥0) : ℝ≥0∞)) X)
        (BoundedScaled (p : ℝ≥0∞) Y)) Y) (x : X) :
    f ⟨BoundedScaled.mk (((1 - p : ℝ≥0) : ℝ≥0∞)) x, BoundedScaled.mk (p : ℝ≥0∞) (fpFun hp f x)⟩ =
      fpFun hp f x := by
  have h := fixPoint_eq hp
    (BoundedNonExpansiveMap.curryMap f (BoundedScaled.mk (((1 - p : ℝ≥0) : ℝ≥0∞)) x))
  rw [BoundedNonExpansiveMap.curryMap_apply] at h
  exact h

/-- Pointwise uniqueness of `fpFun hp f x`. -/
theorem fpFun_unique {p : ℝ≥0} (hp : p < 1)
    (f : NonExpansiveMap
      (BoundedTensor (BoundedScaled (((1 - p : ℝ≥0) : ℝ≥0∞)) X)
        (BoundedScaled (p : ℝ≥0∞) Y)) Y) (x : X) {y : Y}
    (hy : f ⟨BoundedScaled.mk (((1 - p : ℝ≥0) : ℝ≥0∞)) x, BoundedScaled.mk (p : ℝ≥0∞) y⟩ = y) :
    y = fpFun hp f x := by
  refine fixPoint_unique hp
    (BoundedNonExpansiveMap.curryMap f (BoundedScaled.mk (((1 - p : ℝ≥0) : ℝ≥0∞)) x)) ?_
  simpa only [BoundedNonExpansiveMap.curryMap_apply] using hy

/-- Non-expansiveness of the parameterized fixed point `fpFun hp f`. -/
theorem dist_fpFun_le {p : ℝ≥0} (hp : p < 1)
    (f : NonExpansiveMap
      (BoundedTensor (BoundedScaled (((1 - p : ℝ≥0) : ℝ≥0∞)) X)
        (BoundedScaled (p : ℝ≥0∞) Y)) Y) (x x' : X) :
    dist (fpFun hp f x) (fpFun hp f x') ≤ dist x x' := by
  have h1 := mul_dist_fixPoint_le hp
    (BoundedNonExpansiveMap.curryMap f (BoundedScaled.mk (((1 - p : ℝ≥0) : ℝ≥0∞)) x))
    (BoundedNonExpansiveMap.curryMap f (BoundedScaled.mk (((1 - p : ℝ≥0) : ℝ≥0∞)) x'))
  have h2 := (BoundedNonExpansiveMap.curryMap f).dist_le
    (BoundedScaled.mk (((1 - p : ℝ≥0) : ℝ≥0∞)) x)
    (BoundedScaled.mk (((1 - p : ℝ≥0) : ℝ≥0∞)) x')
  have h3 : dist (BoundedScaled.mk (((1 - p : ℝ≥0) : ℝ≥0∞)) x)
      (BoundedScaled.mk (((1 - p : ℝ≥0) : ℝ≥0∞)) x') ≤ (1 - (p : ℝ)) * dist x x' := by
    rw [BoundedScaled.dist_mk_of_ne_zero_ne_top (one_sub_coe_ne_zero hp) ENNReal.coe_ne_top,
      one_sub_coe_toReal hp]
    exact min_le_left _ _
  have hpos : (0 : ℝ) < 1 - (p : ℝ) := by
    have hpReal : (p : ℝ) < 1 := by exact_mod_cast hp
    linarith
  exact le_of_mul_le_mul_left (h1.trans (h2.trans h3)) hpos

/-- Parameterized fixed-point combinator as a non-expansive map `X → Y`. -/
noncomputable def fpMap {p : ℝ≥0} (hp : p < 1)
    (f : NonExpansiveMap
      (BoundedTensor (BoundedScaled (((1 - p : ℝ≥0) : ℝ≥0∞)) X)
        (BoundedScaled (p : ℝ≥0∞) Y)) Y) : NonExpansiveMap X Y :=
  NonExpansiveMap.ofDistLe (fpFun hp f) (dist_fpFun_le hp f)

/-- Application of `fpMap` agrees pointwise with `fpFun`. -/
@[simp, grind =]
theorem fpMap_apply {p : ℝ≥0} (hp : p < 1)
    (f : NonExpansiveMap
      (BoundedTensor (BoundedScaled (((1 - p : ℝ≥0) : ℝ≥0∞)) X)
        (BoundedScaled (p : ℝ≥0∞) Y)) Y) (x : X) : fpMap hp f x = fpFun hp f x := by rfl

end Parameterized

end FixPoint

end Contraction

/-! ### Positive and Sharpness Witnesses -/

/-- The affine contraction `y ↦ y / 2 + 1 / 4` on `unitInterval`, lifted to a non-expansive map
out of `BoundedScaled (1 / 2) unitInterval`. -/
noncomputable def unitIntervalAffineMap :
    BoundedNonExpansiveMap (BoundedScaled ((1 / 2 : ℝ≥0) : ℝ≥0∞) unitInterval) unitInterval :=
  ⟨NonExpansiveMap.ofDistLe
    (BoundedScaled.lift (fun y : unitInterval ↦
        ⟨(1 / 2 : ℝ) * y + 1 / 4, by constructor <;> linarith [y.2.1, y.2.2]⟩)
      fun _ _ h ↦ by
        rcases h with h0 | rfl
        · exfalso; norm_num at h0
        · rfl)
    fun p q ↦ BoundedScaled.ind (fun x ↦ BoundedScaled.ind (fun y ↦ by
      have hne0 : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by norm_num
      have hnetop : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
      rw [BoundedScaled.lift_mk, BoundedScaled.lift_mk,
        BoundedScaled.dist_mk_of_ne_zero_ne_top hne0 hnetop, ENNReal.coe_toReal]
      refine le_min ?_ (IsOneBoundedMetric.dist_le_one _ _)
      rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
      have hdiff : ((1 / 2 : ℝ) * (x : ℝ) + 1 / 4) - ((1 / 2 : ℝ) * (y : ℝ) + 1 / 4) =
          (1 / 2 : ℝ) * ((x : ℝ) - (y : ℝ)) := by ring
      rw [hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact le_rfl) q) p⟩

/-- Evaluation of `unitIntervalAffineMap` on `mk (1 / 2) y`. -/
@[simp, grind =]
theorem unitIntervalAffineMap_mk (y : unitInterval) :
    (unitIntervalAffineMap (BoundedScaled.mk ((1 / 2 : ℝ≥0) : ℝ≥0∞) y) : ℝ) =
      (1 / 2 : ℝ) * y + 1 / 4 := by
  dsimp only [unitIntervalAffineMap]
  rw [BoundedNonExpansiveMap.coe_mk, NonExpansiveMap.ofDistLe_apply, BoundedScaled.lift_mk]

/-- Positive witness: `y ↦ y / 2 + 1 / 4` on `unitInterval` has Banach fixed point `1 / 2`. -/
theorem fixPoint_unitIntervalAffineMap :
    fixPoint (by norm_num : (1 / 2 : ℝ≥0) < 1) unitIntervalAffineMap =
      ⟨(1 / 2 : ℝ), by constructor <;> norm_num⟩ := by
  symm
  refine fixPoint_unique (by norm_num : (1 / 2 : ℝ≥0) < 1) unitIntervalAffineMap ?_
  apply Subtype.ext
  rw [unitIntervalAffineMap_mk]
  norm_num

/-- Boolean negation lifted to a non-expansive map
`BoundedScaled 1 (BoundedDiscrete Bool) → BoundedDiscrete Bool`. -/
noncomputable def boolNotScaledOneMap :
    BoundedNonExpansiveMap (BoundedScaled (1 : ℝ≥0∞) (BoundedDiscrete Bool))
      (BoundedDiscrete Bool) :=
  ⟨NonExpansiveMap.ofDistLe
    (BoundedScaled.lift (fun b : BoundedDiscrete Bool ↦ ⟨!b.val⟩) fun _ _ h ↦ by
      rcases h with h0 | rfl
      · exfalso; exact one_ne_zero h0
      · rfl)
    fun p q ↦ BoundedScaled.ind (fun a ↦ BoundedScaled.ind (fun b ↦ by
      rw [BoundedScaled.lift_mk, BoundedScaled.lift_mk,
        BoundedScaled.dist_mk_of_ne_zero_ne_top one_ne_zero ENNReal.one_ne_top,
        ENNReal.toReal_one, one_mul, min_eq_left (IsOneBoundedMetric.dist_le_one a b)]
      by_cases hab : a = b
      · subst hab; simp
      · rw [BoundedDiscrete.dist_of_ne hab]
        exact IsOneBoundedMetric.dist_le_one _ _) q) p⟩

/-- Evaluation of `boolNotScaledOneMap` on `mk 1 b`. -/
@[simp, grind =]
theorem boolNotScaledOneMap_mk (b : BoundedDiscrete Bool) :
    boolNotScaledOneMap (BoundedScaled.mk (1 : ℝ≥0∞) b) = ⟨!b.val⟩ := by
  dsimp only [boolNotScaledOneMap]
  rw [BoundedNonExpansiveMap.coe_mk, NonExpansiveMap.ofDistLe_apply, BoundedScaled.lift_mk]

/-- Sharpness counterexample at `p = 1`: `boolNotScaledOneMap` is a non-expansive map
`BoundedScaled 1 (BoundedDiscrete Bool) → BoundedDiscrete Bool` with no fixed point. -/
theorem no_fixedPoint_boolNotScaledOneMap (b : BoundedDiscrete Bool) :
    boolNotScaledOneMap (BoundedScaled.mk (1 : ℝ≥0∞) b) ≠ b := by
  rw [boolNotScaledOneMap_mk]
  rcases b with ⟨b⟩
  intro h
  cases b <;> cases h

end Metric.BoundedScaled

/-! ### Fixed-Point Morphisms in `BoundedCompleteMetricCat` -/

namespace CategoryTheory.BoundedCompleteMetricCat

open MonoidalCategory

/-- Categorical fixed-point morphism
`[BoundedScaled p Y, Y] ⟶ BoundedScaled (1 - p) Y` in `BoundedCompleteMetricCat`. -/
noncomputable def fixHom {p : ℝ≥0} (hp : p < 1) (Y : BoundedCompleteMetricCat.{u}) :
    ihomObj (of (BoundedScaled (p : ℝ≥0∞) Y)) Y ⟶
      of (BoundedScaled (((1 - p : ℝ≥0) : ℝ≥0∞)) Y) :=
  ofHom (PaperLib.Metric.BoundedScaled.fixMap hp)

/-- Application of `fixHom` evaluates to `BoundedScaled.mk (1 - p) (fixPoint hp g)`. -/
@[simp, grind =]
theorem fixHom_apply {p : ℝ≥0} (hp : p < 1) (Y : BoundedCompleteMetricCat.{u})
    (g : ihomObj (of (BoundedScaled (p : ℝ≥0∞) Y)) Y) :
    fixHom hp Y g =
      BoundedScaled.mk (((1 - p : ℝ≥0) : ℝ≥0∞)) (PaperLib.Metric.BoundedScaled.fixPoint hp g) := by
  rfl

/-- The underlying point of `fixHom hp Y g` in `Y` is a fixed point of `y ↦ g (mk p y)`. -/
theorem fixHom_isFixedPt {p : ℝ≥0} (hp : p < 1) (Y : BoundedCompleteMetricCat.{u})
    (g : ihomObj (of (BoundedScaled (p : ℝ≥0∞) Y)) Y) :
    g (BoundedScaled.mk (p : ℝ≥0∞)
        (BoundedScaled.unmk (ENNReal.coe_ne_zero.mpr (tsub_pos_of_lt hp).ne')
          (fixHom hp Y g))) =
      BoundedScaled.unmk (ENNReal.coe_ne_zero.mpr (tsub_pos_of_lt hp).ne')
        (fixHom hp Y g) := by
  rw [fixHom_apply, BoundedScaled.unmk_mk]
  exact PaperLib.Metric.BoundedScaled.fixPoint_eq hp g

/-- Any fixed point `y : Y` of `y ↦ g (mk p y)` maps to `fixHom hp Y g` under
`BoundedScaled.mk (1 - p)`. -/
theorem fixHom_unique {p : ℝ≥0} (hp : p < 1) (Y : BoundedCompleteMetricCat.{u})
    (g : ihomObj (of (BoundedScaled (p : ℝ≥0∞) Y)) Y) {y : Y}
    (hy : g (BoundedScaled.mk (p : ℝ≥0∞) y) = y) :
    BoundedScaled.mk (((1 - p : ℝ≥0) : ℝ≥0∞)) y = fixHom hp Y g := by
  rw [fixHom_apply, PaperLib.Metric.BoundedScaled.fixPoint_unique hp g hy]

/-- Parameterized fixed-point morphism `X ⟶ Y` induced by
`f : BoundedScaled (1 - p) X ⊗ BoundedScaled p Y ⟶ Y` with `p < 1`. -/
noncomputable def fpHom {p : ℝ≥0} (hp : p < 1) {X Y : BoundedCompleteMetricCat.{u}}
    (f : BoundedCompleteMetricCat.tensorObj (of (BoundedScaled (((1 - p : ℝ≥0) : ℝ≥0∞)) X))
      (of (BoundedScaled (p : ℝ≥0∞) Y)) ⟶ Y) : X ⟶ Y :=
  ⟨PaperLib.Metric.BoundedScaled.fpMap hp f.hom'⟩

/-- Application of `fpHom` agrees pointwise with `fpFun`. -/
@[simp, grind =]
theorem fpHom_apply {p : ℝ≥0} (hp : p < 1) {X Y : BoundedCompleteMetricCat.{u}}
    (f : BoundedCompleteMetricCat.tensorObj (of (BoundedScaled (((1 - p : ℝ≥0) : ℝ≥0∞)) X))
      (of (BoundedScaled (p : ℝ≥0∞) Y)) ⟶ Y) (x : X) :
    fpHom hp f x = PaperLib.Metric.BoundedScaled.fpFun hp f.hom' x := by rfl

/-- Pointwise fixed-point equation for `fpHom hp f`. -/
theorem fpHom_isFixedPt {p : ℝ≥0} (hp : p < 1) {X Y : BoundedCompleteMetricCat.{u}}
    (f : BoundedCompleteMetricCat.tensorObj (of (BoundedScaled (((1 - p : ℝ≥0) : ℝ≥0∞)) X))
      (of (BoundedScaled (p : ℝ≥0∞) Y)) ⟶ Y) (x : X) :
    f ⟨BoundedScaled.mk (((1 - p : ℝ≥0) : ℝ≥0∞)) x,
        BoundedScaled.mk (p : ℝ≥0∞) (fpHom hp f x)⟩ = fpHom hp f x :=
  PaperLib.Metric.BoundedScaled.fpFun_eq hp f.hom' x

/-- Uniqueness of `fpHom hp f` among morphisms `X ⟶ Y` solving the parameterized fixed-point
equation. -/
theorem fpHom_unique {p : ℝ≥0} (hp : p < 1) {X Y : BoundedCompleteMetricCat.{u}}
    (f : BoundedCompleteMetricCat.tensorObj (of (BoundedScaled (((1 - p : ℝ≥0) : ℝ≥0∞)) X))
      (of (BoundedScaled (p : ℝ≥0∞) Y)) ⟶ Y) {h : X ⟶ Y}
    (hh : ∀ x : X,
      f ⟨BoundedScaled.mk (((1 - p : ℝ≥0) : ℝ≥0∞)) x,
          BoundedScaled.mk (p : ℝ≥0∞) (h x)⟩ = h x) : h = fpHom hp f :=
  hom_ext fun x ↦ PaperLib.Metric.BoundedScaled.fpFun_unique hp f.hom' x (hh x)

/-- Currying characterization: composing the curried morphism of `f` with `fixHom hp Y` equals
the `(1 - p)`-rescaled morphism of `fpHom hp f`. -/
theorem curryMap_comp_fixHom {p : ℝ≥0} (hp : p < 1) {X Y : BoundedCompleteMetricCat.{u}}
    (f : BoundedCompleteMetricCat.tensorObj (of (BoundedScaled (((1 - p : ℝ≥0) : ℝ≥0∞)) X))
      (of (BoundedScaled (p : ℝ≥0∞) Y)) ⟶ Y) :
    ofHom (BoundedNonExpansiveMap.curryMap f.hom') ≫ fixHom hp Y =
      ofHom (BoundedScaled.map (((1 - p : ℝ≥0) : ℝ≥0∞)) (fpHom hp f).hom') := by
  refine hom_ext fun q ↦ BoundedScaled.ind (fun x ↦ ?_) q
  rw [BoundedCompleteMetricCat.comp_apply, fixHom_apply]
  change BoundedScaled.mk (((1 - p : ℝ≥0) : ℝ≥0∞))
      (PaperLib.Metric.BoundedScaled.fixPoint hp
        (BoundedNonExpansiveMap.curryMap f.hom'
          (BoundedScaled.mk (((1 - p : ℝ≥0) : ℝ≥0∞)) x))) =
    BoundedScaled.map (((1 - p : ℝ≥0) : ℝ≥0∞)) (fpHom hp f).hom'
      (BoundedScaled.mk (((1 - p : ℝ≥0) : ℝ≥0∞)) x)
  rw [BoundedScaled.map_mk]
  rfl

/-- Pointwise currying characterization linking `fixHom` and `fpHom`:
applying `(curry f) ≫ fixHom hp Y` to `mk (1 - p) x` gives `mk (1 - p) (fpHom hp f x)`. -/
theorem curryMap_comp_fixHom_apply {p : ℝ≥0} (hp : p < 1) {X Y : BoundedCompleteMetricCat.{u}}
    (f : BoundedCompleteMetricCat.tensorObj (of (BoundedScaled (((1 - p : ℝ≥0) : ℝ≥0∞)) X))
      (of (BoundedScaled (p : ℝ≥0∞) Y)) ⟶ Y) (x : X) :
    (ofHom (BoundedNonExpansiveMap.curryMap f.hom') ≫ fixHom hp Y)
        (BoundedScaled.mk (((1 - p : ℝ≥0) : ℝ≥0∞)) x) =
      BoundedScaled.mk (((1 - p : ℝ≥0) : ℝ≥0∞)) (fpHom hp f x) := by
  rw [curryMap_comp_fixHom hp f]
  exact BoundedScaled.map_mk (((1 - p : ℝ≥0) : ℝ≥0∞)) (fpHom hp f).hom' x

/-- Adjunction currying characterization: currying `β ≫ f` via `tensorLeftAdjIhom` and
postcomposing with `fixHom hp Y` yields `BoundedScaled.map (1 - p)` of `fpHom hp f`. -/
theorem curry_braiding_comp_fixHom {p : ℝ≥0} (hp : p < 1) {X Y : BoundedCompleteMetricCat.{u}}
    (f : BoundedCompleteMetricCat.tensorObj (of (BoundedScaled (((1 - p : ℝ≥0) : ℝ≥0∞)) X))
      (of (BoundedScaled (p : ℝ≥0∞) Y)) ⟶ Y) :
    ((tensorLeftAdjIhom (of (BoundedScaled (p : ℝ≥0∞) Y))).homEquiv
        (of (BoundedScaled (((1 - p : ℝ≥0) : ℝ≥0∞)) X)) Y
        ((β_ (of (BoundedScaled (p : ℝ≥0∞) Y))
          (of (BoundedScaled (((1 - p : ℝ≥0) : ℝ≥0∞)) X))).hom ≫ f)) ≫ fixHom hp Y =
      ofHom (BoundedScaled.map (((1 - p : ℝ≥0) : ℝ≥0∞)) (fpHom hp f).hom') := by
  have hcurry :
      (tensorLeftAdjIhom (of (BoundedScaled (p : ℝ≥0∞) Y))).homEquiv
          (of (BoundedScaled (((1 - p : ℝ≥0) : ℝ≥0∞)) X)) Y
          ((β_ (of (BoundedScaled (p : ℝ≥0∞) Y))
            (of (BoundedScaled (((1 - p : ℝ≥0) : ℝ≥0∞)) X))).hom ≫ f) =
        ofHom (BoundedNonExpansiveMap.curryMap f.hom') := by
    rw [Adjunction.homEquiv_unit, tensorLeftAdjIhom_unit_app, ihomFunctor_map]
    refine hom_ext fun q ↦ BoundedNonExpansiveMap.ext fun r ↦ ?_
    rw [BoundedCompleteMetricCat.comp_apply, ihomMap_apply, coeval_apply,
      BoundedCompleteMetricCat.comp_apply, braiding_hom_apply]
    exact (BoundedNonExpansiveMap.curryMap_apply f.hom' q r).symm
  rw [hcurry]
  exact curryMap_comp_fixHom hp f

end CategoryTheory.BoundedCompleteMetricCat

end PaperLib
