/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Planar Parabolae and Archimedes' Quadrature Characterization

This module develops the implicit and branch geometry of nondegenerate planar parabolae together
with Archimedes' `4/3` parabolic quadrature theorem and its smooth converse due to Bényi,
Szeptycki, and Van Vleck, all proved under standard Lean axioms.

## Main declarations

* `Geometry.PlanarParabola`: implicit planar parabola `(a x + b y)^2 + c x + d y + e = 0` with
  nondegeneracy `δ := a d - b c ≠ 0`, invariants `delta`, `eval`, `mem`, `vertexCurvatureRadius`,
  graph branches `verticalGraph`, `branchDisc`, `branchPlus`, `branchMinus`, `vertexX`, and
  canonical affine normalization `toStandard`.
* `Geometry.chordLine`, `Geometry.chordSegment`, `Geometry.chordTriangleLower`,
  `Geometry.chordTriangleSet`, `Geometry.chordSegmentArea`, `Geometry.chordTriangleArea`:
  planar chord-segment and inscribed chord-triangle regions and their `2`-dimensional Lebesgue
  areas.
* `Geometry.HasArchimedesPropertyOn`, `Geometry.archimedes_quadrature_of_parabola`,
  `Geometry.eq_parabola_of_hasArchimedesPropertyOn`, `Geometry.archimedes_parabola_iff`,
  `Geometry.archimedes_parabola_iff_contDiffOn`, `Geometry.archimedes_parabola_neg_iff`:
  Archimedes' `3/4` quadrature property, its proof for vertical and tilted parabola branches, and
  the Bényi–Szeptycki–Van Vleck `C^5` characterization (convex and concave), with concrete
  positive and negative non-vacuity witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Geometry

private theorem hasDerivAt_fun_congr {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hd : HasDerivAt f f' x) (hfg : ∀ t, g t = f t) (hfg' : g' = f') :
    HasDerivAt g g' x :=
  (hfg'.symm ▸ hd).congr_of_eventuallyEq (Eventually.of_forall hfg)

/-! ### Part 1: Implicit Planar Parabolae -/

/-- A nondegenerate planar parabola defined implicitly by
`(a * x + b * y)^2 + c * x + d * y + e = 0` with `a * d - b * c ≠ 0`. -/
@[ext]
structure PlanarParabola where
  /-- Coefficient of `x` inside the squared linear form. -/
  a : ℝ
  /-- Coefficient of `y` inside the squared linear form. -/
  b : ℝ
  /-- Linear `x`-coefficient. -/
  c : ℝ
  /-- Linear `y`-coefficient. -/
  d : ℝ
  /-- Constant term. -/
  e : ℝ
  /-- Nondegeneracy determinant condition `a * d - b * c ≠ 0`. -/
  delta_ne_zero : a * d - b * c ≠ 0

namespace PlanarParabola

/-- The nondegeneracy determinant `δ = a * d - b * c` of a planar parabola. -/
def delta (P : PlanarParabola) : ℝ := P.a * P.d - P.b * P.c

/-- Definitional unfolding of `PlanarParabola.delta`. -/
theorem delta_def : delta = fun P ↦ P.a * P.d - P.b * P.c := by rfl

@[simp] theorem delta_apply (P : PlanarParabola) : P.delta = P.a * P.d - P.b * P.c := by rfl

/-- The nondegeneracy determinant `P.delta` is nonzero. -/
theorem delta_ne_zero' (P : PlanarParabola) : P.delta ≠ 0 := P.delta_ne_zero

/-- At least one of `P.a` and `P.b` is nonzero. -/
theorem a_ne_zero_or_b_ne_zero (P : PlanarParabola) : P.a ≠ 0 ∨ P.b ≠ 0 := by
  by_contra h; push Not at h; exact P.delta_ne_zero (by simp [h.1, h.2])

/-- The squared norm `P.a ^ 2 + P.b ^ 2` of the axis-normal coefficients is positive. -/
theorem sq_add_sq_pos (P : PlanarParabola) : 0 < P.a ^ 2 + P.b ^ 2 := by
  rcases P.a_ne_zero_or_b_ne_zero with ha | hb
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)

/-- The defining implicit quadratic polynomial `(a * x + b * y)^2 + c * x + d * y + e`. -/
def eval (P : PlanarParabola) (p : ℝ × ℝ) : ℝ :=
  (P.a * p.1 + P.b * p.2) ^ 2 + P.c * p.1 + P.d * p.2 + P.e

/-- Definitional unfolding of `PlanarParabola.eval`. -/
theorem eval_def :
    eval = fun P p ↦ (P.a * p.1 + P.b * p.2) ^ 2 + P.c * p.1 + P.d * p.2 + P.e := by rfl

@[simp] theorem eval_apply (P : PlanarParabola) (p : ℝ × ℝ) :
    P.eval p = (P.a * p.1 + P.b * p.2) ^ 2 + P.c * p.1 + P.d * p.2 + P.e := by rfl

/-- Membership of a planar point `p : ℝ × ℝ` in the locus of `P`. -/
def mem (P : PlanarParabola) (p : ℝ × ℝ) : Prop := P.eval p = 0

/-- Definitional unfolding of `PlanarParabola.mem`. -/
theorem mem_def : mem = fun P p ↦ P.eval p = 0 := by rfl

@[simp] theorem mem_iff (P : PlanarParabola) (p : ℝ × ℝ) : P.mem p ↔ P.eval p = 0 := by rfl

/-- The radius of curvature at the vertex of a planar parabola. -/
def vertexCurvatureRadius (P : PlanarParabola) : ℝ :=
  |P.delta| / (2 * (P.a ^ 2 + P.b ^ 2) ^ ((3 : ℝ) / 2))

/-- Definitional unfolding of `PlanarParabola.vertexCurvatureRadius`. -/
theorem vertexCurvatureRadius_def : vertexCurvatureRadius =
    fun P ↦ |P.delta| / (2 * (P.a ^ 2 + P.b ^ 2) ^ ((3 : ℝ) / 2)) := by rfl

@[simp] theorem vertexCurvatureRadius_apply (P : PlanarParabola) :
    P.vertexCurvatureRadius = |P.delta| / (2 * (P.a ^ 2 + P.b ^ 2) ^ ((3 : ℝ) / 2)) := by rfl

/-- The vertex curvature radius of any nondegenerate planar parabola is strictly positive. -/
theorem vertexCurvatureRadius_pos (P : PlanarParabola) : 0 < P.vertexCurvatureRadius := by
  rw [vertexCurvatureRadius_apply]
  exact div_pos (abs_pos.mpr P.delta_ne_zero')
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos P.sq_add_sq_pos _))

/-- Explicit vertical-axis graph `y = verticalGraph x` when `P.b = 0`. -/
def verticalGraph (P : PlanarParabola) (x : ℝ) : ℝ :=
  -P.e / P.d - P.c / P.d * x - P.a ^ 2 / P.d * x ^ 2

/-- Definitional unfolding of `PlanarParabola.verticalGraph`. -/
theorem verticalGraph_def :
    verticalGraph = fun P x ↦ -P.e / P.d - P.c / P.d * x - P.a ^ 2 / P.d * x ^ 2 := by rfl

@[simp] theorem verticalGraph_apply (P : PlanarParabola) (x : ℝ) :
    P.verticalGraph x = -P.e / P.d - P.c / P.d * x - P.a ^ 2 / P.d * x ^ 2 := by rfl

/-- Discriminant in `y` for the implicit equation of `P` at abscissa `x`. -/
def branchDisc (P : PlanarParabola) (x : ℝ) : ℝ :=
  4 * P.b * (P.delta * x - P.b * P.e) + P.d ^ 2

/-- Definitional unfolding of `PlanarParabola.branchDisc`. -/
theorem branchDisc_def :
    branchDisc = fun P x ↦ 4 * P.b * (P.delta * x - P.b * P.e) + P.d ^ 2 := by rfl

@[simp] theorem branchDisc_apply (P : PlanarParabola) (x : ℝ) :
    P.branchDisc x = 4 * P.b * (P.delta * x - P.b * P.e) + P.d ^ 2 := by rfl

/-- Upper graph branch `y = branchPlus x` when `P.b ≠ 0`. -/
def branchPlus (P : PlanarParabola) (x : ℝ) : ℝ :=
  -P.a / P.b * x - P.d / (2 * P.b ^ 2) + √(P.branchDisc x) / (2 * P.b ^ 2)

/-- Definitional unfolding of `PlanarParabola.branchPlus`. -/
theorem branchPlus_def : branchPlus =
    fun P x ↦ -P.a / P.b * x - P.d / (2 * P.b ^ 2) + √(P.branchDisc x) / (2 * P.b ^ 2) := by rfl

@[simp] theorem branchPlus_apply (P : PlanarParabola) (x : ℝ) : P.branchPlus x =
    -P.a / P.b * x - P.d / (2 * P.b ^ 2) + √(P.branchDisc x) / (2 * P.b ^ 2) := by rfl

/-- Lower graph branch `y = branchMinus x` when `P.b ≠ 0`. -/
def branchMinus (P : PlanarParabola) (x : ℝ) : ℝ :=
  -P.a / P.b * x - P.d / (2 * P.b ^ 2) - √(P.branchDisc x) / (2 * P.b ^ 2)

/-- Definitional unfolding of `PlanarParabola.branchMinus`. -/
theorem branchMinus_def : branchMinus =
    fun P x ↦ -P.a / P.b * x - P.d / (2 * P.b ^ 2) - √(P.branchDisc x) / (2 * P.b ^ 2) := by rfl

@[simp] theorem branchMinus_apply (P : PlanarParabola) (x : ℝ) : P.branchMinus x =
    -P.a / P.b * x - P.d / (2 * P.b ^ 2) - √(P.branchDisc x) / (2 * P.b ^ 2) := by rfl

/-- Vertical-tangent `x`-coordinate where `branchDisc` vanishes when `P.b ≠ 0`. -/
def vertexX (P : PlanarParabola) : ℝ :=
  (4 * P.b ^ 2 * P.e - P.d ^ 2) / (4 * P.b * P.delta)

/-- Definitional unfolding of `PlanarParabola.vertexX`. -/
theorem vertexX_def :
    vertexX = fun P ↦ (4 * P.b ^ 2 * P.e - P.d ^ 2) / (4 * P.b * P.delta) := by rfl

@[simp] theorem vertexX_apply (P : PlanarParabola) :
    P.vertexX = (4 * P.b ^ 2 * P.e - P.d ^ 2) / (4 * P.b * P.delta) := by rfl

/-- When `P.b = 0`, `P.d` is nonzero and the locus of `P` is the graph of `P.verticalGraph`. -/
theorem mem_iff_verticalGraph (P : PlanarParabola) (hb : P.b = 0) (p : ℝ × ℝ) :
    P.mem p ↔ p.2 = P.verticalGraph p.1 := by
  have hd : P.d ≠ 0 := fun hd0 ↦ P.delta_ne_zero (by simp [hb, hd0])
  rw [mem_iff, eval_apply, verticalGraph_apply, hb]
  exact ⟨fun hp ↦ by field_simp [hd] at hp ⊢; linarith,
    fun hp ↦ by rw [hp]; field_simp [hd]; ring⟩

/-- Any point `p` on `P` with `P.b ≠ 0` satisfies `0 ≤ P.branchDisc p.1`. -/
theorem branchDisc_nonneg_of_mem (P : PlanarParabola) (_hb : P.b ≠ 0) {p : ℝ × ℝ}
    (hp : P.mem p) : 0 ≤ P.branchDisc p.1 := by
  rw [mem_iff, eval_apply] at hp
  have hsq : (2 * P.b ^ 2 * p.2 + 2 * P.a * P.b * p.1 + P.d) ^ 2 = P.branchDisc p.1 := by
    rw [branchDisc_apply, delta_apply]; linear_combination 4 * P.b ^ 2 * hp
  exact hsq ▸ sq_nonneg _

/-- Factorization of `branchDisc` around the vertical-tangent abscissa `vertexX`. -/
theorem branchDisc_eq_four_mul (P : PlanarParabola) (hb : P.b ≠ 0) (x : ℝ) :
    P.branchDisc x = 4 * P.b * P.delta * (x - P.vertexX) := by
  have hδ := P.delta_ne_zero'
  rw [branchDisc_apply, vertexX_apply]; field_simp [hb, hδ]; ring

/-- When `P.b ≠ 0` and `0 ≤ P.branchDisc p.1`, `p` lies on `P` iff `p.2` lies on `branchPlus` or
`branchMinus`. -/
theorem mem_iff_branchPlus_or_branchMinus (P : PlanarParabola) (hb : P.b ≠ 0) {p : ℝ × ℝ}
    (hx : 0 ≤ P.branchDisc p.1) :
    P.mem p ↔ p.2 = P.branchPlus p.1 ∨ p.2 = P.branchMinus p.1 := by
  have hb2 : 2 * P.b ^ 2 ≠ 0 := by positivity
  have h4b2 : 4 * P.b ^ 2 ≠ 0 := by positivity
  have hsq : (2 * P.b ^ 2 * p.2 + 2 * P.a * P.b * p.1 + P.d) ^ 2 - P.branchDisc p.1 =
      4 * P.b ^ 2 * P.eval p := by rw [branchDisc_apply, delta_apply, eval_apply]; ring
  have hiff : P.eval p = 0 ↔
      (2 * P.b ^ 2 * p.2 + 2 * P.a * P.b * p.1 + P.d) ^ 2 = (√(P.branchDisc p.1)) ^ 2 := by
    rw [← mul_eq_zero_iff_left h4b2, ← hsq, sub_eq_zero, Real.sq_sqrt hx]
  rw [mem_iff, hiff, sq_eq_sq_iff_eq_or_eq_neg, branchPlus_apply, branchMinus_apply]
  refine ⟨?_, ?_⟩
  · rintro (h | h) <;> [left; right] <;> (field_simp [hb, hb2]; linear_combination h)
  · rintro (h | h) <;> [left; right] <;> (rw [h]; field_simp [hb, hb2]; ring)

/-- Smoothness of `P.verticalGraph` to any order `n : WithTop ℕ∞`. -/
theorem contDiffAt_verticalGraph (P : PlanarParabola) {n : WithTop ℕ∞} (x : ℝ) :
    ContDiffAt ℝ n P.verticalGraph x := by
  rw [funext P.verticalGraph_apply]
  exact ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).sub
    (contDiffAt_const.mul (contDiffAt_id.pow 2)))

/-- Constant second derivative of `P.verticalGraph`. -/
theorem deriv_deriv_verticalGraph (P : PlanarParabola) (x : ℝ) :
    deriv (deriv P.verticalGraph) x = -2 * P.a ^ 2 / P.d := by
  have h1 : deriv P.verticalGraph = fun t ↦ -P.c / P.d - 2 * P.a ^ 2 / P.d * t := funext fun t ↦
    (hasDerivAt_fun_congr (((hasDerivAt_const t (-P.e / P.d)).sub
      ((hasDerivAt_id t).const_mul (P.c / P.d))).sub
      ((hasDerivAt_pow 2 t).const_mul (P.a ^ 2 / P.d)))
      (fun s ↦ by dsimp; rw [P.verticalGraph_apply]) (by ring)).deriv
  rw [h1]
  exact (hasDerivAt_fun_congr ((hasDerivAt_const x (-P.c / P.d)).sub
    ((hasDerivAt_id x).const_mul (2 * P.a ^ 2 / P.d))) (fun _ ↦ by dsimp) (by ring)).deriv

private theorem contDiffAt_branchDisc (P : PlanarParabola) {n : WithTop ℕ∞} (x : ℝ) :
    ContDiffAt ℝ n P.branchDisc x := by
  rw [funext P.branchDisc_apply]
  exact (contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const)).add
    contDiffAt_const

/-- Smoothness of `P.branchMinus` to any order `n : WithTop ℕ∞` where `0 < P.branchDisc x`. -/
theorem contDiffAt_branchMinus (P : PlanarParabola) {n : WithTop ℕ∞} {x : ℝ}
    (hx : 0 < P.branchDisc x) : ContDiffAt ℝ n P.branchMinus x := by
  rw [funext P.branchMinus_apply]
  exact ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const).sub
    (((P.contDiffAt_branchDisc x).sqrt hx.ne').div_const _)

/-- Smoothness of `P.branchPlus` to any order `n : WithTop ℕ∞` where `0 < P.branchDisc x`. -/
theorem contDiffAt_branchPlus (P : PlanarParabola) {n : WithTop ℕ∞} {x : ℝ}
    (hx : 0 < P.branchDisc x) : ContDiffAt ℝ n P.branchPlus x := by
  rw [funext P.branchPlus_apply]
  exact ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const).add
    (((P.contDiffAt_branchDisc x).sqrt hx.ne').div_const _)

private theorem hasDerivAt_branchDisc (P : PlanarParabola) (x : ℝ) :
    HasDerivAt P.branchDisc (4 * P.b * P.delta) x :=
  hasDerivAt_fun_congr ((((hasDerivAt_id x).const_mul P.delta).sub_const (P.b * P.e)).const_mul
    (4 * P.b) |>.add_const (P.d ^ 2)) (fun s ↦ by dsimp; rw [P.branchDisc_apply]) (by ring)

private theorem deriv_branchMinus_eq_on (P : PlanarParabola) (hb : P.b ≠ 0) {t : ℝ}
    (ht : 0 < P.branchDisc t) :
    HasDerivAt P.branchMinus
      (-P.a / P.b - P.delta / P.b * (P.branchDisc t) ^ (-(1 : ℝ) / 2)) t := by
  have hlin : HasDerivAt (fun s ↦ -P.a / P.b * s - P.d / (2 * P.b ^ 2)) (-P.a / P.b) t :=
    hasDerivAt_fun_congr (((hasDerivAt_id t).const_mul (-P.a / P.b)).sub_const
      (P.d / (2 * P.b ^ 2))) (fun _ ↦ by dsimp) (by ring)
  refine hasDerivAt_fun_congr (hlin.sub (((P.hasDerivAt_branchDisc t).sqrt ht.ne').div_const
    (2 * P.b ^ 2))) (fun s ↦ by dsimp; rw [P.branchMinus_apply]) ?_
  rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
  field_simp [hb, (Real.sqrt_pos.mpr ht).ne']; ring

/-- Second derivative formula for `P.branchMinus` on `{x | 0 < P.branchDisc x}`. -/
theorem deriv_deriv_branchMinus (P : PlanarParabola) (hb : P.b ≠ 0) {x : ℝ}
    (hx : 0 < P.branchDisc x) :
    deriv (deriv P.branchMinus) x = 2 * P.delta ^ 2 / (P.branchDisc x) ^ ((3 : ℝ) / 2) := by
  let g : ℝ → ℝ := fun t ↦ -P.a / P.b - P.delta / P.b * (P.branchDisc t) ^ (-(1 : ℝ) / 2)
  have hcont : Continuous P.branchDisc :=
    continuous_iff_continuousAt.mpr fun t ↦ (P.contDiffAt_branchDisc (n := 0) t).continuousAt
  have hev : deriv P.branchMinus =ᶠ[𝓝 x] g :=
    Eventually.mono ((isOpen_Ioi.preimage hcont).mem_nhds hx)
      fun _ ht ↦ (P.deriv_branchMinus_eq_on hb ht).deriv
  have hg : HasDerivAt g (2 * P.delta ^ 2 / (P.branchDisc x) ^ ((3 : ℝ) / 2)) x := by
    refine hasDerivAt_fun_congr ((hasDerivAt_const x (-P.a / P.b)).sub
      (((P.hasDerivAt_branchDisc x).rpow_const (p := -(1 : ℝ) / 2) (Or.inl hx.ne')).const_mul
        (P.delta / P.b))) (fun _ ↦ rfl) ?_
    rw [show (-(1 : ℝ) / 2 - 1) = -((3 : ℝ) / 2) by norm_num, Real.rpow_neg hx.le]
    field_simp [hb, (Real.rpow_pos_of_pos hx ((3 : ℝ) / 2)).ne']; ring
  rw [hev.deriv_eq, hg.deriv]

/-- Strict convexity (`deriv (deriv P.branchMinus) x > 0`) on `{x | 0 < P.branchDisc x}`. -/
theorem deriv_deriv_branchMinus_pos (P : PlanarParabola) (hb : P.b ≠ 0) {x : ℝ}
    (hx : 0 < P.branchDisc x) : 0 < deriv (deriv P.branchMinus) x := by
  rw [P.deriv_deriv_branchMinus hb hx]
  exact div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero P.delta_ne_zero'))
    (Real.rpow_pos_of_pos hx _)

/-- Second derivative formula for `P.branchPlus` on `{x | 0 < P.branchDisc x}`. -/
theorem deriv_deriv_branchPlus (P : PlanarParabola) (hb : P.b ≠ 0) {x : ℝ}
    (hx : 0 < P.branchDisc x) :
    deriv (deriv P.branchPlus) x = -(2 * P.delta ^ 2 / (P.branchDisc x) ^ ((3 : ℝ) / 2)) := by
  let Q : PlanarParabola := ⟨P.a, -P.b, P.c, -P.d, P.e, by
    intro h; apply P.delta_ne_zero; linear_combination -h⟩
  have hQ_disc : ∀ t, Q.branchDisc t = P.branchDisc t := fun t ↦ by
    simp [Q, branchDisc_apply, delta_apply]; ring
  have hQ_eq : Q.branchMinus = -P.branchPlus := funext fun t ↦ by
    simp only [Pi.neg_apply, branchMinus_apply, branchPlus_apply, hQ_disc t]
    dsimp [Q]; field_simp [hb]; ring
  have hQ_d : Q.delta ^ 2 = P.delta ^ 2 := by
    rw [show Q.delta = -P.delta by simp [Q, delta_apply]; ring, neg_sq]
  have hval :=
    Q.deriv_deriv_branchMinus (by simpa [Q] using neg_ne_zero.mpr hb) (by rwa [hQ_disc])
  rw [hQ_disc, hQ_d, hQ_eq, show deriv (-P.branchPlus) = -deriv P.branchPlus from
    funext fun _ ↦ deriv.neg, deriv.neg] at hval; linarith

/-- Strict concavity (`deriv (deriv P.branchPlus) x < 0`) on `{x | 0 < P.branchDisc x}`. -/
theorem deriv_deriv_branchPlus_neg (P : PlanarParabola) (hb : P.b ≠ 0) {x : ℝ}
    (hx : 0 < P.branchDisc x) : deriv (deriv P.branchPlus) x < 0 := by
  rw [P.deriv_deriv_branchPlus hb hx, neg_lt_zero]
  exact div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero P.delta_ne_zero'))
    (Real.rpow_pos_of_pos hx _)

/-- Canonical affine transformation mapping `P` to the standard parabola `v^2 = u`. -/
def toStandard (P : PlanarParabola) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-P.c * p.1 - P.d * p.2 - P.e, P.a * p.1 + P.b * p.2)

/-- Definitional unfolding of `PlanarParabola.toStandard`. -/
theorem toStandard_def :
    toStandard = fun P p ↦ (-P.c * p.1 - P.d * p.2 - P.e, P.a * p.1 + P.b * p.2) := by rfl

@[simp] theorem toStandard_apply (P : PlanarParabola) (p : ℝ × ℝ) :
    P.toStandard p = (-P.c * p.1 - P.d * p.2 - P.e, P.a * p.1 + P.b * p.2) := by rfl

/-- `P.toStandard` sends the locus of `P` onto the canonical parabola `{(u, v) | v^2 = u}`. -/
theorem mem_iff_toStandard (P : PlanarParabola) (p : ℝ × ℝ) :
    P.mem p ↔ (P.toStandard p).2 ^ 2 = (P.toStandard p).1 := by
  rw [mem_iff, eval_apply, toStandard_apply]; constructor <;> intro h <;> linarith

/-- The canonical affine normalization `P.toStandard` is a bijection `ℝ × ℝ → ℝ × ℝ`. -/
theorem toStandard_bijective (P : PlanarParabola) : Function.Bijective P.toStandard := by
  let inv : ℝ × ℝ → ℝ × ℝ := fun q ↦
    ((P.b * (q.1 + P.e) + P.d * q.2) / P.delta, -(P.a * (q.1 + P.e) + P.c * q.2) / P.delta)
  have hδ := P.delta_ne_zero'
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩ <;> intro p <;>
    ext <;> dsimp [inv] <;> rw [toStandard_apply] <;> field_simp [hδ] <;>
    simp [delta_apply] <;> ring

end PlanarParabola

/-! ### Part 2: Chord-Segment and Chord-Triangle Areas -/

/-- Secant chord line connecting `(u, f u)` and `(v, f v)`. -/
def chordLine (f : ℝ → ℝ) (u v x : ℝ) : ℝ := f u + ((f v - f u) / (v - u)) * (x - u)

/-- Definitional unfolding of `Geometry.chordLine`. -/
theorem chordLine_def :
    chordLine = fun f u v x ↦ f u + ((f v - f u) / (v - u)) * (x - u) := by rfl

@[simp] theorem chordLine_apply (f : ℝ → ℝ) (u v x : ℝ) :
    chordLine f u v x = f u + ((f v - f u) / (v - u)) * (x - u) := by rfl

/-- Value of `chordLine f u v` at the left endpoint `u`. -/
theorem chordLine_left (f : ℝ → ℝ) (u v : ℝ) : chordLine f u v u = f u := by simp

/-- Value of `chordLine f u v` at the right endpoint `v` when `u ≠ v`. -/
theorem chordLine_right (f : ℝ → ℝ) {u v : ℝ} (huv : u ≠ v) : chordLine f u v v = f v := by
  have hne : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  rw [chordLine_apply]; field_simp [hne]; ring

/-- Value of a convex function on `[u, v]` lies below its chord line. -/
theorem convexOn_le_chordLine {f : ℝ → ℝ} {s : Set ℝ} (hf : ConvexOn ℝ s f)
    {u v x : ℝ} (hu : u ∈ s) (hv : v ∈ s) (huv : u < v) (hx : x ∈ Set.Icc u v) :
    f x ≤ chordLine f u v x := by
  have hden : 0 < v - u := sub_pos.mpr huv
  let t : ℝ := (x - u) / (v - u)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hx.2 u)
  have hxcomb : (1 - t) • u + t • v = x := by
    simp only [smul_eq_mul, t]; field_simp [hden.ne']; ring
  have hconv := hf.2 hu hv (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  rw [hxcomb] at hconv
  exact hconv.trans_eq
    (by simp only [smul_eq_mul, chordLine_apply, t]; field_simp [hden.ne']; ring)

/-- Planar region bounded between the graph of `f` and the secant chord on `[u, v]`. -/
def chordSegment (f : ℝ → ℝ) (u v : ℝ) : Set (ℝ × ℝ) :=
  regionBetween f (chordLine f u v) (Set.Icc u v)

/-- Definitional unfolding of `Geometry.chordSegment`. -/
theorem chordSegment_def :
    chordSegment = fun f u v ↦ regionBetween f (chordLine f u v) (Set.Icc u v) := by rfl

@[simp] theorem chordSegment_apply (f : ℝ → ℝ) (u v : ℝ) :
    chordSegment f u v = regionBetween f (chordLine f u v) (Set.Icc u v) := by rfl

/-- Lower boundary of the inscribed triangle with vertices at `u`, `c`, `v`. -/
def chordTriangleLower (f : ℝ → ℝ) (u c v x : ℝ) : ℝ :=
  if x ≤ c then chordLine f u c x else chordLine f c v x

/-- Definitional unfolding of `Geometry.chordTriangleLower`. -/
theorem chordTriangleLower_def : chordTriangleLower =
    fun f u c v x ↦ if x ≤ c then chordLine f u c x else chordLine f c v x := by rfl

@[simp] theorem chordTriangleLower_apply (f : ℝ → ℝ) (u c v x : ℝ) :
    chordTriangleLower f u c v x =
      if x ≤ c then chordLine f u c x else chordLine f c v x := by rfl

/-- Planar triangle enclosed by vertices `(u, f u)`, `(c, f c)`, and `(v, f v)`. -/
def chordTriangleSet (f : ℝ → ℝ) (u c v : ℝ) : Set (ℝ × ℝ) :=
  regionBetween (chordTriangleLower f u c v) (chordLine f u v) (Set.Icc u v)

/-- Definitional unfolding of `Geometry.chordTriangleSet`. -/
theorem chordTriangleSet_def : chordTriangleSet =
    fun f u c v ↦ regionBetween (chordTriangleLower f u c v) (chordLine f u v) (Set.Icc u v) := by
  rfl

@[simp] theorem chordTriangleSet_apply (f : ℝ → ℝ) (u c v : ℝ) : chordTriangleSet f u c v =
    regionBetween (chordTriangleLower f u c v) (chordLine f u v) (Set.Icc u v) := by rfl

/-- Two-dimensional Lebesgue area of `chordSegment f u v`. -/
def chordSegmentArea (f : ℝ → ℝ) (u v : ℝ) : ℝ :=
  (MeasureTheory.volume.prod MeasureTheory.volume).real (chordSegment f u v)

/-- Definitional unfolding of `Geometry.chordSegmentArea`. -/
theorem chordSegmentArea_def : chordSegmentArea = fun f u v ↦
    (MeasureTheory.volume.prod MeasureTheory.volume).real (chordSegment f u v) := by rfl

@[simp] theorem chordSegmentArea_apply (f : ℝ → ℝ) (u v : ℝ) : chordSegmentArea f u v =
    (MeasureTheory.volume.prod MeasureTheory.volume).real (chordSegment f u v) := by rfl

/-- Two-dimensional Lebesgue area of `chordTriangleSet f u c v`. -/
def chordTriangleArea (f : ℝ → ℝ) (u c v : ℝ) : ℝ :=
  (MeasureTheory.volume.prod MeasureTheory.volume).real (chordTriangleSet f u c v)

/-- Definitional unfolding of `Geometry.chordTriangleArea`. -/
theorem chordTriangleArea_def : chordTriangleArea = fun f u c v ↦
    (MeasureTheory.volume.prod MeasureTheory.volume).real (chordTriangleSet f u c v) := by rfl

@[simp] theorem chordTriangleArea_apply (f : ℝ → ℝ) (u c v : ℝ) : chordTriangleArea f u c v =
    (MeasureTheory.volume.prod MeasureTheory.volume).real (chordTriangleSet f u c v) := by rfl

private theorem continuous_chordLine (f : ℝ → ℝ) (u v : ℝ) : Continuous (chordLine f u v) := by
  rw [funext (chordLine_apply f u v)]; fun_prop

/-- Integral formula for `chordSegmentArea` when `f` lies below the chord on `[u, v]`. -/
theorem chordSegmentArea_eq_integral {f : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hf : ContinuousOn f (Set.Icc u v))
    (hchord : ∀ x ∈ Set.Icc u v, f x ≤ chordLine f u v x) :
    chordSegmentArea f u v = ∫ x in u..v, (chordLine f u v x - f x) := by
  have hvol := volume_regionBetween_eq_integral (hf.integrableOn_Icc (μ := volume))
    ((continuous_chordLine f u v).continuousOn.integrableOn_Icc (μ := volume))
    measurableSet_Icc hchord
  simp only [Pi.sub_apply] at hvol
  have hnn : 0 ≤ ∫ x in Set.Icc u v, (chordLine f u v x - f x) :=
    MeasureTheory.setIntegral_nonneg measurableSet_Icc fun x hx ↦ sub_nonneg.mpr (hchord x hx)
  rw [chordSegmentArea_apply, chordSegment_apply, Measure.real_def, hvol,
    ENNReal.toReal_ofReal hnn, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le huv]

private theorem intervalIntegral_chordLine (f : ℝ → ℝ) (u v : ℝ) :
    ∫ x in u..v, chordLine f u v x = ((f u + f v) / 2) * (v - u) := by
  have hderiv : ∀ x ∈ Set.uIcc u v,
      HasDerivAt (fun t ↦ f u * t + ((f v - f u) / (v - u)) * ((t - u) ^ 2 / 2))
        (chordLine f u v x) x := fun x _ ↦
    hasDerivAt_fun_congr (((hasDerivAt_id x).const_mul (f u)).add
      ((((hasDerivAt_id x).sub_const u).pow 2 |>.div_const 2).const_mul
        ((f v - f u) / (v - u)))) (fun _ ↦ by dsimp) (by dsimp; rw [chordLine_apply]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_chordLine f u v).intervalIntegrable u v)]
  rcases eq_or_ne u v with rfl | huv
  · simp
  · field_simp [sub_ne_zero.mpr huv.symm]; ring

/-- Area formula `(1 / 2) * (v - u) * (chordLine f u v c - f c)` for `chordTriangleArea`. -/
theorem chordTriangleArea_eq {f : ℝ → ℝ} {u c v : ℝ} (huc : u ≤ c) (hcv : c ≤ v)
    (hfc : f c ≤ chordLine f u v c) :
    chordTriangleArea f u c v = (1 / 2) * (v - u) * (chordLine f u v c - f c) := by
  have huv : u ≤ v := huc.trans hcv
  have huc_diff : ∀ x ∈ Set.Icc u c, u < c →
      chordLine f u v x - chordLine f u c x =
        ((x - u) / (c - u)) * (chordLine f u v c - f c) := fun x _ hlt ↦ by
    simp only [chordLine_apply]
    field_simp [(sub_pos.mpr hlt).ne', (sub_pos.mpr (lt_of_lt_of_le hlt hcv)).ne']; ring
  have hcv_diff : ∀ x ∈ Set.Icc c v, c < v →
      chordLine f u v x - chordLine f c v x =
        ((v - x) / (v - c)) * (chordLine f u v c - f c) := fun x _ hlt ↦ by
    simp only [chordLine_apply]
    field_simp [(sub_pos.mpr hlt).ne', (sub_pos.mpr (lt_of_le_of_lt huc hlt)).ne']; ring
  have hle : ∀ x ∈ Set.Icc u v, chordTriangleLower f u c v x ≤ chordLine f u v x := fun x hx ↦ by
    rw [chordTriangleLower_apply]; split_ifs with hxc
    · rcases eq_or_lt_of_le huc with rfl | hlt
      · rw [le_antisymm hxc hx.1]; simp
      · rw [← sub_nonneg, huc_diff x ⟨hx.1, hxc⟩ hlt]
        exact mul_nonneg (div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hlt).le)
          (sub_nonneg.mpr hfc)
    · rcases eq_or_lt_of_le hcv with rfl | hlt
      · exact absurd hx.2 hxc
      · rw [← sub_nonneg, hcv_diff x ⟨(not_le.mp hxc).le, hx.2⟩ hlt]
        exact mul_nonneg (div_nonneg (sub_nonneg.mpr hx.2) (sub_pos.mpr hlt).le)
          (sub_nonneg.mpr hfc)
  have hlow_int : IntegrableOn (chordTriangleLower f u c v) (Set.Icc u v) := by
    rw [← Set.Icc_union_Ioc_eq_Icc huc hcv, integrableOn_union]
    exact ⟨((continuous_chordLine f u c).continuousOn.integrableOn_Icc).congr_fun
      (fun x hx ↦ by simp [chordTriangleLower_apply, hx.2]) measurableSet_Icc,
      ((continuous_chordLine f c v).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self).congr_fun
      (fun x hx ↦ by simp [chordTriangleLower_apply, not_le.mpr hx.1]) measurableSet_Ioc⟩
  have hvol := volume_regionBetween_eq_integral hlow_int
    ((continuous_chordLine f u v).continuousOn.integrableOn_Icc (μ := volume))
    measurableSet_Icc hle
  simp only [Pi.sub_apply] at hvol
  have hnn : 0 ≤ ∫ x in Set.Icc u v, (chordLine f u v x - chordTriangleLower f u c v x) :=
    MeasureTheory.setIntegral_nonneg measurableSet_Icc fun x hx ↦ sub_nonneg.mpr (hle x hx)
  rw [chordTriangleArea_apply, chordTriangleSet_apply, Measure.real_def, hvol,
    ENNReal.toReal_ofReal hnn, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le huv]
  have hi1 : IntervalIntegrable (fun x ↦ chordLine f u v x - chordTriangleLower f u c v x)
      MeasureTheory.volume u c :=
    ((continuous_chordLine f u v).sub
      (continuous_chordLine f u c)).continuousOn.intervalIntegrable.congr
      fun x hx ↦ by rw [Set.uIoc_of_le huc] at hx; simp [chordTriangleLower_apply, hx.2]
  have hi2 : IntervalIntegrable (fun x ↦ chordLine f u v x - chordTriangleLower f u c v x)
      MeasureTheory.volume c v :=
    ((continuous_chordLine f u v).sub
      (continuous_chordLine f c v)).continuousOn.intervalIntegrable.congr fun x hx ↦ by
      rw [Set.uIoc_of_le hcv] at hx; simp [chordTriangleLower_apply, not_le.mpr hx.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hint1 : ∫ x in u..c, (chordLine f u v x - chordTriangleLower f u c v x) =
      (1 / 2) * (c - u) * (chordLine f u v c - f c) := by
    rcases eq_or_lt_of_le huc with rfl | hlt
    · simp
    · have hcu : c - u ≠ 0 := (sub_pos.mpr hlt).ne'
      have heq1 : Set.EqOn (fun x ↦ chordLine f u v x - chordTriangleLower f u c v x)
          (fun x ↦ ((x - u) / (c - u)) * (chordLine f u v c - f c)) (Set.Ioc u c) := fun x hx ↦ by
        simp only [chordTriangleLower_apply]
        split_ifs with hxc
        · exact huc_diff x ⟨hx.1.le, hxc⟩ hlt
        · exact absurd hx.2 hxc
      rw [intervalIntegral.integral_of_le huc,
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioc heq1,
        ← intervalIntegral.integral_of_le huc]
      have hderiv : ∀ x ∈ Set.uIcc u c,
          HasDerivAt (fun t ↦ (t - u) ^ 2 / (2 * (c - u)) * (chordLine f u v c - f c))
            ((x - u) / (c - u) * (chordLine f u v c - f c)) x := fun x _ ↦
        hasDerivAt_fun_congr ((((hasDerivAt_id x).sub_const u).pow 2 |>.div_const
          (2 * (c - u))).mul_const _) (fun _ ↦ by dsimp) (by dsimp; field_simp [hcu])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) u c)]
      field_simp [hcu]; ring
  have hint2 : ∫ x in c..v, (chordLine f u v x - chordTriangleLower f u c v x) =
      (1 / 2) * (v - c) * (chordLine f u v c - f c) := by
    rcases eq_or_lt_of_le hcv with rfl | hlt
    · simp
    · have hvc : v - c ≠ 0 := (sub_pos.mpr hlt).ne'
      have heq2 : Set.EqOn (fun x ↦ chordLine f u v x - chordTriangleLower f u c v x)
          (fun x ↦ ((v - x) / (v - c)) * (chordLine f u v c - f c)) (Set.Ioc c v) := fun x hx ↦ by
        simp only [chordTriangleLower_apply]
        split_ifs with hxc
        · exact absurd hx.1 (not_lt.mpr hxc)
        · exact hcv_diff x ⟨hx.1.le, hx.2⟩ hlt
      rw [intervalIntegral.integral_of_le hcv,
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioc heq2,
        ← intervalIntegral.integral_of_le hcv]
      have hderiv : ∀ x ∈ Set.uIcc c v,
          HasDerivAt (fun t ↦ -((v - t) ^ 2 / (2 * (v - c)) * (chordLine f u v c - f c)))
            ((v - x) / (v - c) * (chordLine f u v c - f c)) x := fun x _ ↦
        hasDerivAt_fun_congr (((((hasDerivAt_const x v).sub (hasDerivAt_id x)).pow 2).div_const
          (2 * (v - c))).mul_const _ |>.neg) (fun _ ↦ by dsimp)
          (by dsimp; field_simp [hvc]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) c v)]
      field_simp [hvc]; ring
  rw [hint1, hint2]; ring

/-! ### Part 3: Archimedes' Quadrature and the Bényi–Szeptycki–Van Vleck Converse -/

/-- A function `f : ℝ → ℝ` has Archimedes' `3/4` property on `I` if at every secant `[u, v]`
with `u, v ∈ I` (`u < v`) and every interior tangency point `c ∈ (u, v)`, the inscribed chord
triangle has area `3/4` of the chord segment area. -/
def HasArchimedesPropertyOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, u < v → ∀ c ∈ Set.Ioo u v,
    deriv f c = (f v - f u) / (v - u) →
      chordTriangleArea f u c v = (3 / 4) * chordSegmentArea f u v

/-- Definitional unfolding of `Geometry.HasArchimedesPropertyOn`. -/
theorem hasArchimedesPropertyOn_def :
    HasArchimedesPropertyOn = fun f I ↦
      ∀ u ∈ I, ∀ v ∈ I, u < v → ∀ c ∈ Set.Ioo u v,
        deriv f c = (f v - f u) / (v - u) →
          chordTriangleArea f u c v = (3 / 4) * chordSegmentArea f u v := by rfl

/-- Pointwise characterization of `Geometry.HasArchimedesPropertyOn`. -/
theorem hasArchimedesPropertyOn_iff (f : ℝ → ℝ) (I : Set ℝ) :
    HasArchimedesPropertyOn f I ↔
      ∀ u ∈ I, ∀ v ∈ I, u < v → ∀ c ∈ Set.Ioo u v,
        deriv f c = (f v - f u) / (v - u) →
          chordTriangleArea f u c v = (3 / 4) * chordSegmentArea f u v := by rfl

/-- `HasArchimedesPropertyOn` is invariant under replacing `f` by a function agreeing with `f`
on a convex set `I`. -/
theorem HasArchimedesPropertyOn.congr {f g : ℝ → ℝ} {I : Set ℝ}
    (hIconv : Convex ℝ I) (heq : Set.EqOn f g I) (hf : HasArchimedesPropertyOn f I) :
    HasArchimedesPropertyOn g I := by
  intro u hu v hv huv c hc hderiv
  have hIcc : Set.Icc u v ⊆ I := hIconv.ordConnected.out hu hv
  have hcI : c ∈ I := hIcc ⟨hc.1.le, hc.2.le⟩
  have hnhds : I ∈ 𝓝 c :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hc) (Set.Ioo_subset_Icc_self.trans hIcc)
  have hfev : f =ᶠ[𝓝 c] g := Filter.eventually_of_mem hnhds fun x hx ↦ heq hx
  have hderiv_f : deriv f c = (f v - f u) / (v - u) := by
    rw [hfev.deriv_eq, heq hu, heq hv]; exact hderiv
  have hcl : ∀ a b, a ∈ I → b ∈ I → ∀ x, chordLine f a b x = chordLine g a b x :=
    fun a b ha hb x ↦ by simp only [chordLine_apply, heq ha, heq hb]
  have hseg : chordSegment f u v = chordSegment g u v := by
    ext ⟨x, y⟩; simp only [chordSegment_apply, regionBetween, Set.mem_ofPred_eq, Set.mem_Ioo]
    exact and_congr_right fun hx ↦ by rw [heq (hIcc hx), hcl u v hu hv x]
  have htri : chordTriangleSet f u c v = chordTriangleSet g u c v := by
    ext ⟨x, y⟩
    simp only [chordTriangleSet_apply, regionBetween, Set.mem_ofPred_eq, Set.mem_Ioo,
      chordTriangleLower_apply]
    exact and_congr_right fun _ ↦ by rw [hcl u c hu hcI x, hcl c v hcI hv x, hcl u v hu hv x]
  have harea := hf u hu v hv huv c hc hderiv_f
  rwa [chordTriangleArea_apply, chordSegmentArea_apply, hseg, htri] at harea

/-- Archimedes' quadrature theorem for a strictly convex quadratic polynomial
`x ↦ A * x ^ 2 + B * x + C` (`0 < A`). -/
theorem hasArchimedesPropertyOn_quadratic {A B C : ℝ} (hA : 0 < A) :
    HasArchimedesPropertyOn (fun x ↦ A * x ^ 2 + B * x + C) Set.univ := by
  let f : ℝ → ℝ := fun x ↦ A * x ^ 2 + B * x + C
  intro u _ v _ huv c _ hderiv
  have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
  have hf_deriv : deriv f c = 2 * A * c + B :=
    (hasDerivAt_fun_congr ((((hasDerivAt_pow 2 c).const_mul A).add
      ((hasDerivAt_id c).const_mul B)).add_const C) (fun _ ↦ by dsimp) (by ring)).deriv
  have hslope : (f v - f u) / (v - u) = A * (v + u) + B := by
    simp only [f]; field_simp [hvu]; ring
  have hc_mid : c = (u + v) / 2 := by
    rw [hf_deriv, hslope] at hderiv
    exact mul_left_cancel₀ (by positivity : 2 * A ≠ 0) (by linarith)
  have hchord : ∀ x ∈ Set.Icc u v, f x ≤ chordLine f u v x := fun x hx ↦ by
    rw [← sub_nonneg, show chordLine f u v x - f x = A * (x - u) * (v - x) by
      simp only [chordLine_apply, f]; field_simp [hvu]; ring]
    exact mul_nonneg (mul_nonneg hA.le (sub_nonneg.mpr hx.1)) (sub_nonneg.mpr hx.2)
  have htri : chordTriangleArea f u c v = A * (v - u) ^ 3 / 8 := by
    rw [chordTriangleArea_eq (by linarith) (by linarith) (hchord c ⟨by linarith, by linarith⟩),
      show chordLine f u v c - f c = A * (v - u) ^ 2 / 4 by
        rw [hc_mid]; simp only [chordLine_apply, f]; field_simp [hvu]; ring]
    ring
  have hseg : chordSegmentArea f u v = A * (v - u) ^ 3 / 6 := by
    rw [chordSegmentArea_eq_integral huv.le (by fun_prop) hchord,
      intervalIntegral.integral_congr (fun x _ ↦ show chordLine f u v x - f x =
        A * (x - u) * (v - x) by simp only [chordLine_apply, f]; field_simp [hvu]; ring)]
    have hderiv_ant : ∀ x ∈ Set.uIcc u v,
        HasDerivAt (fun t ↦ A * ((t - u) ^ 2 * (v - u) / 2 - (t - u) ^ 3 / 3))
          (A * (x - u) * (v - x)) x := fun x _ ↦
      hasDerivAt_fun_congr (((((hasDerivAt_id x).sub_const u).pow 2 |>.mul_const (v - u)
        |>.div_const 2).sub (((hasDerivAt_id x).sub_const u).pow 3 |>.div_const 3)).const_mul A)
        (fun _ ↦ by dsimp) (by dsimp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_ant
      (Continuous.intervalIntegrable (by fun_prop) u v)]; ring
  rw [htri, hseg]; ring

/-- Archimedes' quadrature theorem for a shifted square-root branch
`x ↦ m * x + q - C * √(α * x + β)` (`0 < C`, `α ≠ 0`) on `{x | 0 < α * x + β}`. -/
theorem hasArchimedesPropertyOn_affine_sub_sqrt {m q C α β : ℝ} (hC : 0 < C) (hα : α ≠ 0) :
    HasArchimedesPropertyOn (fun x ↦ m * x + q - C * √(α * x + β)) {x | 0 < α * x + β} := by
  let f : ℝ → ℝ := fun x ↦ m * x + q - C * √(α * x + β)
  let D : ℝ → ℝ := fun x ↦ α * x + β
  have hD_deriv : ∀ x, HasDerivAt D α x := fun x ↦ by
    simpa [D] using ((hasDerivAt_id x).const_mul α).add_const β
  have hf_deriv : ∀ x, 0 < D x → HasDerivAt f (m - C * α / (2 * √(D x))) x := fun x hx ↦
    hasDerivAt_fun_congr ((((hasDerivAt_id x).const_mul m).add_const q).sub
      (((hD_deriv x).sqrt hx.ne').const_mul C)) (fun _ ↦ by dsimp) (by ring)
  intro u hu v hv huv c hc hderiv
  change 0 < D u at hu; change 0 < D v at hv
  have hD_convex_Icc : ∀ x ∈ Set.Icc u v, 0 < D x := fun x hx ↦ by
    rw [show D x = ((x - u) * D v + (v - x) * D u) / (v - u) by
      simp only [D]; field_simp [sub_ne_zero.mpr huv.ne']; ring]
    rcases eq_or_lt_of_le hx.1 with rfl | hux
    · simp [sub_ne_zero.mpr huv.ne', hu]
    · exact div_pos (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hux) hv)
        (mul_nonneg (sub_nonneg.mpr hx.2) hu.le)) (sub_pos.mpr huv)
  have hc_pos : 0 < D c := hD_convex_Icc c (Set.Ioo_subset_Icc_self hc)
  let s : ℝ := √(D u); let t : ℝ := √(D v); let w : ℝ := √(D c)
  have hs : 0 < s := Real.sqrt_pos.mpr hu; have ht : 0 < t := Real.sqrt_pos.mpr hv
  have hs2 : s ^ 2 = D u := Real.sq_sqrt hu.le; have ht2 : t ^ 2 = D v := Real.sq_sqrt hv.le
  have hw2 : w ^ 2 = D c := Real.sq_sqrt hc_pos.le
  have hvu_eq : v - u = (t ^ 2 - s ^ 2) / α := by
    rw [ht2, hs2]; simp only [D]; field_simp [hα]; ring
  have hst_ne : s + t ≠ 0 := (add_pos hs ht).ne'
  have hts_ne : t - s ≠ 0 := fun h ↦ huv.ne <| mul_left_cancel₀ hα
    (by linarith [show D u = D v by rw [← hs2, ← ht2, sub_eq_zero.mp h]])
  have hdiff_sq : t ^ 2 - s ^ 2 = (t - s) * (t + s) := by ring
  have ht2s2 : t ^ 2 - s ^ 2 ≠ 0 := hdiff_sq ▸ mul_ne_zero hts_ne (add_pos ht hs).ne'
  have hslope : (f v - f u) / (v - u) = m - C * α / (s + t) := by
    rw [show f v - f u = m * (v - u) - C * (t - s) by simp only [f, D, s, t]; ring,
      sub_div, mul_div_cancel_right₀ _ (sub_ne_zero.mpr huv.ne'), hvu_eq, hdiff_sq]
    field_simp [hα, hst_ne, hts_ne]; ring
  have hw_mid : w = (s + t) / 2 := by
    rw [(hf_deriv c hc_pos).deriv, hslope] at hderiv
    have h2 : (2 * w)⁻¹ = (s + t)⁻¹ := mul_left_cancel₀ (mul_ne_zero hC.ne' hα)
      (by simpa [div_eq_mul_inv] using show C * α / (2 * w) = C * α / (s + t) by linarith)
    linarith [inv_injective h2]
  have hf_convex : StrictConvexOn ℝ {x | 0 < D x} f := by
    have hconvD : Convex ℝ {x | 0 < D x} := fun x hx y hy a b ha hb hab ↦ by
      change 0 < α * (a • x + b • y) + β; simp only [smul_eq_mul]
      rw [show α * (a * x + b * y) + β = a * (α * x + β) + b * (α * y + β) by
        linear_combination -β * hab]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_add] at hab; subst hab; simpa using hy
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)
    refine strictConvexOn_of_deriv2_pos' hconvD
      (fun x hx ↦ (hf_deriv x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    have hopen : IsOpen {x | 0 < D x} := isOpen_lt continuous_const (by fun_prop)
    have hev : deriv f =ᶠ[𝓝 x] fun z ↦ m - C * α / (2 * √(D z)) :=
      Eventually.mono (hopen.mem_nhds hx) fun z hz ↦ (hf_deriv z hz).deriv
    have hcongr : (fun z ↦ m - C * α / (2 * √(D z))) =ᶠ[𝓝 x]
        ((fun _ ↦ m) - fun y ↦ C * α / 2 * D y ^ (-(1 : ℝ) / 2)) :=
      Eventually.mono (hopen.mem_nhds hx) fun z hz ↦ by
        simp only [Pi.sub_apply]
        rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hz.le,
          ← Real.sqrt_eq_rpow]; ring
    have hd' := ((hasDerivAt_const x m).sub
      (((hD_deriv x).rpow_const (p := -(1 : ℝ) / 2) (Or.inl hx.ne')).const_mul
        (C * α / 2))).congr_of_eventuallyEq hcongr
    rw [Function.iterate_succ', Function.iterate_one, Function.comp_apply,
      hev.deriv_eq, hd'.deriv, show (-(1 : ℝ) / 2 - 1) = -((3 : ℝ) / 2) by norm_num,
      Real.rpow_neg hx.le, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hx,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hDx : D x ≠ 0 := hx.ne'; have hsqx : √(D x) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    rw [show 0 - C * α / 2 * (α * (-(1 : ℝ) / 2) * (D x * √(D x))⁻¹) =
        C * α ^ 2 / (4 * D x * √(D x)) by field_simp [hDx, hsqx]; ring]
    exact div_pos (mul_pos hC (sq_pos_of_ne_zero hα))
      (mul_pos (mul_pos (by norm_num) hx) (Real.sqrt_pos.mpr hx))
  have hchord : ∀ x ∈ Set.Icc u v, f x ≤ chordLine f u v x :=
    fun x hx ↦ convexOn_le_chordLine hf_convex.convexOn hu hv huv hx
  have htri : chordTriangleArea f u c v = (C / α) * ((t - s) ^ 3 / 8) := by
    rw [chordTriangleArea_eq hc.1.le hc.2.le (hchord c ⟨hc.1.le, hc.2.le⟩)]
    have hratio_c : (c - u) / (v - u) = ((w - s) * (w + s)) / ((t - s) * (t + s)) := by
      rw [show c - u = (w ^ 2 - s ^ 2) / α by rw [hw2, hs2]; simp only [D]; field_simp [hα]; ring,
        hvu_eq]; field_simp [hα, ht2s2]; ring
    have hcdiff : chordLine f u v c - f c = C * (t - s) ^ 2 / (4 * (t + s)) := by
      rw [show chordLine f u v c - f c = C * (w - s - (t - s) * ((c - u) / (v - u))) by
        simp only [chordLine_apply, f, D, s, t, w]
        field_simp [sub_ne_zero.mpr huv.ne']; ring, hratio_c, hw_mid]
      field_simp [hts_ne, hst_ne]; ring
    rw [hcdiff, hvu_eq, hdiff_sq]; field_simp [hα, hst_ne]; ring
  have hseg : chordSegmentArea f u v = (C / α) * ((t - s) ^ 3 / 6) := by
    have hf_cont : ContinuousOn f (Set.Icc u v) :=
      fun x hx ↦ (hf_deriv x (hD_convex_Icc x hx)).continuousAt.continuousWithinAt
    rw [chordSegmentArea_eq_integral huv.le hf_cont hchord,
      intervalIntegral.integral_sub ((continuous_chordLine f u v).intervalIntegrable u v)
        (hf_cont.intervalIntegrable_of_Icc huv.le), intervalIntegral_chordLine]
    have hderiv_ant : ∀ x ∈ Set.uIcc u v,
        HasDerivAt (fun x ↦ m * x ^ 2 / 2 + q * x - C * (2 / (3 * α)) * (D x) ^ ((3 : ℝ) / 2))
          (f x) x := fun x hx ↦ by
      have hx' : 0 < D x := hD_convex_Icc x (Set.uIcc_of_le huv.le ▸ hx)
      have hlin : HasDerivAt (fun t ↦ m * t ^ 2 / 2 + q * t) (m * x + q) x :=
        hasDerivAt_fun_congr ((((hasDerivAt_pow 2 x).const_mul m).div_const 2).add
          ((hasDerivAt_id x).const_mul q)) (fun _ ↦ by dsimp) (by ring)
      refine hasDerivAt_fun_congr (hlin.sub (((hD_deriv x).rpow_const (p := (3 : ℝ) / 2)
        (Or.inl hx'.ne')).const_mul (C * (2 / (3 * α))))) (fun _ ↦ by dsimp) ?_
      rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      simp only [f, D]; field_simp [hα]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_ant
      (hf_cont.intervalIntegrable_of_Icc huv.le),
      show (D u) ^ ((3 : ℝ) / 2) = s ^ 3 by
        rw [← hs2, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]; norm_num,
      show (D v) ^ ((3 : ℝ) / 2) = t ^ 3 by
        rw [← ht2, ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]; norm_num,
      show ((f u + f v) / 2) * (v - u) -
        (m * v ^ 2 / 2 + q * v - C * (2 / (3 * α)) * t ^ 3 -
          (m * u ^ 2 / 2 + q * u - C * (2 / (3 * α)) * s ^ 3)) =
        C * (2 / (3 * α)) * (t ^ 3 - s ^ 3) - (C / 2) * (s + t) * (v - u) by
        simp only [f, D, s, t]; ring, hvu_eq]
    field_simp [hα]; ring
  rw [htri, hseg]; ring

/-- **Archimedes' quadrature theorem** for a vertical planar parabola (`P.b = 0`, `P.d < 0`). -/
theorem PlanarParabola.hasArchimedesPropertyOn_verticalGraph (P : PlanarParabola)
    (hb : P.b = 0) (hd : P.d < 0) : HasArchimedesPropertyOn P.verticalGraph Set.univ := by
  have ha : P.a ≠ 0 := fun ha0 ↦ P.delta_ne_zero (by simp [ha0, hb])
  rw [show P.verticalGraph = fun x ↦ (-P.a ^ 2 / P.d) * x ^ 2 + (-P.c / P.d) * x + (-P.e / P.d)
    from funext fun x ↦ by rw [P.verticalGraph_apply]; ring]
  exact hasArchimedesPropertyOn_quadratic
    (div_pos_of_neg_of_neg (neg_lt_zero.mpr (sq_pos_of_ne_zero ha)) hd)

/-- **Archimedes' quadrature theorem** for the strictly convex branch `P.branchMinus`
(`P.b ≠ 0`). -/
theorem PlanarParabola.hasArchimedesPropertyOn_branchMinus (P : PlanarParabola) (hb : P.b ≠ 0) :
    HasArchimedesPropertyOn P.branchMinus {x | 0 < P.branchDisc x} := by
  have hC : 0 < 1 / (2 * P.b ^ 2) := by positivity
  have hα : 4 * P.b * P.delta ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hb) P.delta_ne_zero'
  have hdom : {x | 0 < P.branchDisc x} =
      {x | 0 < (4 * P.b * P.delta) * x + (P.d ^ 2 - 4 * P.b ^ 2 * P.e)} := by
    ext x; simp only [Set.mem_ofPred_eq, P.branchDisc_apply]
    constructor <;> intro hx <;> linarith
  have hfn : P.branchMinus = fun x ↦ (-P.a / P.b) * x + (-P.d / (2 * P.b ^ 2)) -
      (1 / (2 * P.b ^ 2)) * √((4 * P.b * P.delta) * x + (P.d ^ 2 - 4 * P.b ^ 2 * P.e)) := by
    ext x; rw [P.branchMinus_apply, P.branchDisc_apply]
    rw [show 4 * P.b * (P.delta * x - P.b * P.e) + P.d ^ 2 =
      4 * P.b * P.delta * x + (P.d ^ 2 - 4 * P.b ^ 2 * P.e) by ring]; ring
  rw [hdom, hfn]; exact hasArchimedesPropertyOn_affine_sub_sqrt hC hα

/-- **Archimedes' quadrature theorem** for any convex planar parabola graph (`b = 0, d < 0` or
`b ≠ 0`). -/
theorem archimedes_quadrature_of_parabola (P : PlanarParabola) :
    (P.b = 0 → P.d < 0 → HasArchimedesPropertyOn P.verticalGraph Set.univ) ∧
    (P.b ≠ 0 → HasArchimedesPropertyOn P.branchMinus {x | 0 < P.branchDisc x}) :=
  ⟨P.hasArchimedesPropertyOn_verticalGraph, P.hasArchimedesPropertyOn_branchMinus⟩

/-- Concave forward corollary for `-P.verticalGraph` when `P.b = 0` and `0 < P.d`. -/
theorem PlanarParabola.hasArchimedesPropertyOn_neg_verticalGraph (P : PlanarParabola)
    (hb : P.b = 0) (hd : 0 < P.d) : HasArchimedesPropertyOn (-P.verticalGraph) Set.univ := by
  let Q : PlanarParabola := ⟨P.a, -P.b, P.c, -P.d, P.e, by
    intro h; apply P.delta_ne_zero; linear_combination -h⟩
  rw [← show Q.verticalGraph = -P.verticalGraph from funext fun x ↦ by
    simp [Q, PlanarParabola.verticalGraph_apply]; ring]
  exact Q.hasArchimedesPropertyOn_verticalGraph (by simp [Q, hb]) (by simp [Q, hd])

/-- Concave forward corollary for `-P.branchPlus` when `P.b ≠ 0`. -/
theorem PlanarParabola.hasArchimedesPropertyOn_neg_branchPlus (P : PlanarParabola)
    (hb : P.b ≠ 0) : HasArchimedesPropertyOn (-P.branchPlus) {x | 0 < P.branchDisc x} := by
  let Q : PlanarParabola := ⟨P.a, -P.b, P.c, -P.d, P.e, by
    intro h; apply P.delta_ne_zero; linear_combination -h⟩
  have hQ_disc : ∀ x, Q.branchDisc x = P.branchDisc x := fun x ↦ by
    simp [Q, PlanarParabola.branchDisc_apply, PlanarParabola.delta_apply]; ring
  rw [← show Q.branchMinus = -P.branchPlus from funext fun x ↦ by
      simp only [Pi.neg_apply, PlanarParabola.branchMinus_apply, PlanarParabola.branchPlus_apply,
        hQ_disc x]; dsimp [Q]; field_simp [hb]; ring,
    ← show {x | 0 < Q.branchDisc x} = {x | 0 < P.branchDisc x} by
      ext x; simp only [Set.mem_ofPred_eq, hQ_disc x]]
  exact Q.hasArchimedesPropertyOn_branchMinus (by simpa [Q] using neg_ne_zero.mpr hb)

/-! #### Converse (Bényi–Szeptycki–Van Vleck) -/

private theorem taylorWithinEval_univ_one (f : ℝ → ℝ) (x y : ℝ) :
    taylorWithinEval f 1 Set.univ x y = f x + deriv f x * (y - x) := by
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
    iteratedDeriv_one, Nat.cast_zero, zero_add, Nat.factorial_zero, pow_one, smul_eq_mul]; ring

private theorem taylorWithinEval_univ_two' (f : ℝ → ℝ) (x y : ℝ) :
    taylorWithinEval f 2 Set.univ x y =
      f x + deriv f x * (y - x) + iteratedDeriv 2 f x / 2 * (y - x) ^ 2 := by
  rw [TauCeti.taylorWithinEval_univ_two, show iteratedDeriv 2 f x = deriv (deriv f) x by
    simp [iteratedDeriv_succ]]; ring

private theorem taylorWithinEval_univ_four (f : ℝ → ℝ) (x y : ℝ) :
    taylorWithinEval f 4 Set.univ x y =
      f x + deriv f x * (y - x) + iteratedDeriv 2 f x / 2 * (y - x) ^ 2 +
        iteratedDeriv 3 f x / 6 * (y - x) ^ 3 + iteratedDeriv 4 f x / 24 * (y - x) ^ 4 := by
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
    zero_add, iteratedDeriv_one, Nat.factorial_zero, Nat.factorial_succ, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, smul_eq_mul]; ring

private theorem exists_affine_add_of_deriv_deriv_eq {f F₀ : ℝ → ℝ} {I : Set ℝ}
    (hIopen : IsOpen I) (hIconv : Convex ℝ I)
    (hf2 : ∀ x ∈ I, ContDiffAt ℝ 2 f x) (hF2 : ∀ x ∈ I, ContDiffAt ℝ 2 F₀ x)
    (heq'' : ∀ x ∈ I, deriv (deriv f) x = deriv (deriv F₀) x) :
    ∃ m q : ℝ, ∀ x ∈ I, f x = m * x + q + F₀ x := by
  let h : ℝ → ℝ := fun x ↦ f x - F₀ x
  have hh_diff : DifferentiableOn ℝ h I := fun x hx ↦
    ((hf2 x hx).differentiableAt (by norm_num)).sub
      ((hF2 x hx).differentiableAt (by norm_num)) |>.differentiableWithinAt
  have hev_h' : ∀ x ∈ I, deriv h =ᶠ[𝓝 x] fun t ↦ deriv f t - deriv F₀ t := fun x hx ↦
    Eventually.mono (hIopen.mem_nhds hx) fun t ht ↦
      deriv_sub ((hf2 t ht).differentiableAt (by norm_num))
        ((hF2 t ht).differentiableAt (by norm_num))
  have hh'_diff : DifferentiableOn ℝ (deriv h) I := fun x hx ↦
    ((hev_h' x hx).differentiableAt_iff.mpr
      ((((hf2 x hx).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).sub
        (((hF2 x hx).derivWithin (m := 1) (by norm_num)).differentiableAt
          (by norm_num)))).differentiableWithinAt
  have hh''_zero : I.EqOn (deriv (deriv h)) 0 := fun x hx ↦ by
    have hdt : HasDerivAt (fun t ↦ deriv f t - deriv F₀ t)
        (deriv (deriv f) x - deriv (deriv F₀) x) x :=
      ((((hf2 x hx).derivWithin (m := 1) (by norm_num)).differentiableAt
        (by norm_num)).hasDerivAt).sub
        ((((hF2 x hx).derivWithin (m := 1) (by norm_num)).differentiableAt
          (by norm_num)).hasDerivAt)
    rw [(hev_h' x hx).deriv_eq, hdt.deriv, heq'' x hx, sub_self]; rfl
  obtain ⟨m, hm⟩ :=
    hIopen.exists_is_const_of_deriv_eq_zero hIconv.isPreconnected hh'_diff hh''_zero
  let h₁ : ℝ → ℝ := fun x ↦ h x - m * x
  have hh₁'_zero : I.EqOn (deriv h₁) 0 := fun x hx ↦ by
    have hdt : HasDerivAt h₁ (deriv h x - m) x := hasDerivAt_fun_congr
      (((hh_diff x hx).differentiableAt (hIopen.mem_nhds hx)).hasDerivAt.sub
        ((hasDerivAt_id x).const_mul m)) (fun _ ↦ by dsimp [h₁]) (by ring)
    rw [hdt.deriv, hm x hx, sub_self]; rfl
  obtain ⟨q, hq⟩ := hIopen.exists_is_const_of_deriv_eq_zero hIconv.isPreconnected
    (hh_diff.sub (differentiable_id.const_mul m).differentiableOn) hh₁'_zero
  exact ⟨m, q, fun x hx ↦ by have := hq x hx; dsimp [h₁, h] at this; linarith⟩

/-- **Step 1 of Bényi–Szeptycki–Van Vleck**: any `C^5` strictly convex function satisfying
Archimedes' property on a convex open set `I` obeys `5 (f''')^2 - 3 f'' f'''' = 0` on `I`. -/
theorem iteratedDeriv_relation_of_hasArchimedesPropertyOn {f : ℝ → ℝ} {I : Set ℝ}
    (hIopen : IsOpen I) (_hIconv : Convex ℝ I)
    (hf5 : ∀ x ∈ I, ContDiffAt ℝ 5 f x) (hf2 : ∀ x ∈ I, 0 < deriv (deriv f) x)
    (harch : HasArchimedesPropertyOn f I) {x₀ : ℝ} (hx₀ : x₀ ∈ I) :
    5 * (iteratedDeriv 3 f x₀) ^ 2 - 3 * iteratedDeriv 2 f x₀ * iteratedDeriv 4 f x₀ = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hIopen x₀ hx₀
  let δ : ℝ := ε / 2; have hδ : 0 < δ := half_pos hε
  let K : Set ℝ := Set.Icc (x₀ - δ) (x₀ + δ)
  have hKI : K ⊆ I := fun t ht ↦ hball <| by
    have ht' := ht; dsimp [K, δ] at ht'
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht'.1, ht'.2]
  have hf_on : ContDiffOn ℝ 5 f I := fun t ht ↦ (hf5 t ht).contDiffWithinAt
  have hcont_m : ∀ {m : ℕ}, m ≤ 5 → ContinuousOn (iteratedDeriv m f) K := fun {m} hm ↦
    ((hf_on.continuousOn_iteratedDerivWithin (mod_cast hm) hIopen.uniqueDiffOn).congr
      fun t ht ↦ (iteratedDerivWithin_of_isOpen hIopen ht).symm).mono hKI
  obtain ⟨M₅, hM₅_nn, hM₅_le⟩ : ∃ M₅ : ℝ, 0 ≤ M₅ ∧ ∀ t ∈ K, |iteratedDeriv 5 f t| ≤ M₅ := by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image ((hcont_m (by decide : 5 ≤ 5)).abs)
    exact ⟨max M 0, le_max_right _ _, fun t ht ↦ (hM ⟨t, ht, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨M₃, hM₃_nn, hM₃_le⟩ : ∃ M₃ : ℝ, 0 ≤ M₃ ∧ ∀ t ∈ K, |iteratedDeriv 3 f t| ≤ M₃ := by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image ((hcont_m (by decide : 3 ≤ 5)).abs)
    exact ⟨max M 0, le_max_right _ _, fun t ht ↦ (hM ⟨t, ht, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨m₂, hm₂_pos, hm₂_le⟩ : ∃ m₂ : ℝ, 0 < m₂ ∧ ∀ t ∈ K, m₂ ≤ deriv (deriv f) t := by
    have hcont2 : ContinuousOn (deriv (deriv f)) K := by
      simpa [iteratedDeriv_succ] using hcont_m (by decide : 2 ≤ 5)
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x₀, by linarith, by linarith⟩ hcont2
    exact ⟨deriv (deriv f) t₀, hf2 t₀ (hKI ht₀), fun t ht ↦ hmin ht⟩
  have hf_sc : StrictConvexOn ℝ K f := strictConvexOn_of_deriv2_pos' (convex_Icc _ _)
    ((hcont_m (by decide : 0 ≤ 5)).congr fun _ _ ↦ by simp) fun t ht ↦ hf2 t (hKI ht)
  let f₀ := f x₀; let f₁ := deriv f x₀; let f₂ := iteratedDeriv 2 f x₀
  let f₃ := iteratedDeriv 3 f x₀; let f₄ := iteratedDeriv 4 f x₀
  have hf₂_pos : 0 < f₂ :=
    (show f₂ = deriv (deriv f) x₀ by simp [f₂, iteratedDeriv_succ]) ▸ hf2 x₀ hx₀
  let L : ℝ := (5 * f₃ ^ 2 - 3 * f₂ * f₄) / (360 * f₂); let K₁ : ℝ := M₅ / 120
  let Kd : ℝ := (|f₃| / 6 + K₁ * δ ^ 2) / m₂; let Ke : ℝ := (K₁ + (M₃ / 2) * Kd ^ 2) / f₂
  let C_tot : ℝ := 4 * K₁ + K₁ * Kd * δ + (M₃ / 6) * Kd ^ 3 * δ + (f₂ / 2) * Ke ^ 2 * δ ^ 3
  have hT4_cont : Continuous (fun x ↦ taylorWithinEval f 4 Set.univ x₀ x) := by
    rw [funext (taylorWithinEval_univ_four f x₀)]; fun_prop
  have hbound : ∀ h : ℝ, 0 < h → h ≤ δ → |L| ≤ C_tot * h := by
    intro h hh hhδ; let u := x₀ - h; let v := x₀ + h
    have huv : u < v := by dsimp [u, v]; linarith
    have huK : u ∈ K := ⟨by dsimp [u, K]; linarith, by dsimp [u, K]; linarith⟩
    have hvK : v ∈ K := ⟨by dsimp [v, K]; linarith, by dsimp [v, K]; linarith⟩
    have hIccK : Set.Icc u v ⊆ K :=
      fun t ht ↦ ⟨by linarith [huK.1, ht.1], by linarith [hvK.2, ht.2]⟩
    have hf_cont_uv : ContinuousOn f (Set.Icc u v) :=
      ((hcont_m (by decide : 0 ≤ 5)).congr fun _ _ ↦ by simp).mono hIccK
    obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope f huv hf_cont_uv fun t ht ↦
      ((hf5 t (hKI (hIccK (Set.Ioo_subset_Icc_self ht)))).differentiableAt
        (by norm_num)).differentiableWithinAt
    have hcK : c ∈ K := hIccK (Set.Ioo_subset_Icc_self hc); let d := c - x₀
    have hTaylor_x : ∀ x ∈ Set.Icc u v,
        |f x - taylorWithinEval f 4 Set.univ x₀ x| ≤ K₁ * |x - x₀| ^ 5 := fun x hx ↦ by
      have huIcc : Set.uIcc x₀ x ⊆ K := fun t ht ↦ by
        rcases Set.mem_uIcc.mp ht with ⟨_, _⟩ | ⟨_, _⟩ <;>
          exact ⟨by linarith [huK.1, hx.1], by linarith [hvK.2, hx.2]⟩
      have hle := TauCeti.abs_sub_taylorWithinEval_le (n := 4)
        (fun t ht ↦ hf5 t (hKI (huIcc ht)))
        (fun t ht ↦ hM₅_le t (huIcc (Set.uIoo_subset_uIcc_self ht)))
      rw [show ((Nat.factorial (4 + 1) : ℕ) : ℝ) = 120 by norm_num [Nat.factorial]] at hle
      exact hle.trans_eq (by dsimp [K₁]; ring)
    let rp := f v - taylorWithinEval f 4 Set.univ x₀ v
    let rm := f u - taylorWithinEval f 4 Set.univ x₀ u
    have hrp : |rp| ≤ K₁ * h ^ 5 := by
      have h1 := hTaylor_x v ⟨huv.le, le_rfl⟩
      rwa [show |v - x₀| = h by dsimp [v]; rw [add_sub_cancel_left, abs_of_pos hh]] at h1
    have hrm : |rm| ≤ K₁ * h ^ 5 := by
      have h1 := hTaylor_x u ⟨le_rfl, huv.le⟩
      rwa [show |u - x₀| = h by
        dsimp [u]; rw [show x₀ - h - x₀ = -h by ring, abs_neg, abs_of_pos hh]] at h1
    have hTp : taylorWithinEval f 4 Set.univ x₀ v =
        f₀ + f₁ * h + f₂ / 2 * h ^ 2 + f₃ / 6 * h ^ 3 + f₄ / 24 * h ^ 4 := by
      rw [taylorWithinEval_univ_four, show v - x₀ = h by dsimp [v]; ring]
    have hTm : taylorWithinEval f 4 Set.univ x₀ u =
        f₀ - f₁ * h + f₂ / 2 * h ^ 2 - f₃ / 6 * h ^ 3 + f₄ / 24 * h ^ 4 := by
      rw [taylorWithinEval_univ_four, show u - x₀ = -h by dsimp [u]; ring]; ring
    let r_slope := (rp - rm) / (2 * h)
    have hr_slope : |r_slope| ≤ K₁ * h ^ 4 := by
      rw [show |r_slope| = |rp - rm| / (2 * h) by
        dsimp [r_slope]; rw [abs_div, abs_of_pos (mul_pos (by norm_num) hh)]]
      exact ((div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hrp hrm))
        (by positivity)).trans_eq (by field_simp [hh.ne']; ring))
    have hderiv_exp : deriv f c = f₁ + f₃ / 6 * h ^ 2 + r_slope := by
      rw [hderiv, show v - u = 2 * h by dsimp [u, v]; ring,
        show f v = taylorWithinEval f 4 Set.univ x₀ v + rp by dsimp [rp]; ring,
        show f u = taylorWithinEval f 4 Set.univ x₀ u + rm by dsimp [rm]; ring, hTp, hTm]
      dsimp [r_slope]; field_simp [hh.ne']; ring
    have hd_bound : |d| ≤ Kd * h ^ 2 := by
      have hmv_lb : ∀ {a b : ℝ}, a < b → a ∈ K → b ∈ K →
          m₂ * (b - a) ≤ deriv f b - deriv f a := fun {a b} hab ha hb ↦ by
        have hI : Set.Icc a b ⊆ K := fun t ht ↦ ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
        obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope (deriv f) hab
          (by simpa using (hcont_m (by decide : 1 ≤ 5)).mono hI)
          fun t ht ↦ (((hf5 t (hKI (hI (Set.Ioo_subset_Icc_self ht)))).derivWithin
            (m := 1) (by norm_num)).differentiableAt (by norm_num)).differentiableWithinAt
        exact (le_div_iff₀ (sub_pos.mpr hab)).mp
          (hξeq ▸ hm₂_le ξ (hI (Set.Ioo_subset_Icc_self hξ)))
      have hx₀K : x₀ ∈ K := ⟨by linarith, by linarith⟩
      have hm_mul : m₂ * |d| ≤ |deriv f c - f₁| := by
        rcases lt_trichotomy x₀ c with hxc | rfl | hcx
        · rw [abs_of_nonneg (sub_pos.mpr hxc).le]
          exact (hmv_lb hxc hx₀K hcK).trans (le_abs_self _)
        · simp [d]
        · rw [abs_of_nonpos (by dsimp [d]; linarith), neg_sub]
          exact ((hmv_lb hcx hcK hx₀K).trans (le_abs_self _)).trans_eq (abs_sub_comm _ _)
      have hdiff_est : |deriv f c - f₁| ≤ (|f₃| / 6 + K₁ * δ ^ 2) * h ^ 2 := by
        rw [hderiv_exp, add_assoc, add_sub_cancel_left]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_nonneg (sq_nonneg h)]
        calc |f₃| / 6 * h ^ 2 + |r_slope| ≤ |f₃| / 6 * h ^ 2 + K₁ * h ^ 2 * h ^ 2 := by
              linarith [hr_slope]
          _ ≤ |f₃| / 6 * h ^ 2 + K₁ * δ ^ 2 * h ^ 2 := by gcongr
          _ = (|f₃| / 6 + K₁ * δ ^ 2) * h ^ 2 := by ring
      have hdiv : |d| ≤ ((|f₃| / 6 + K₁ * δ ^ 2) * h ^ 2) / m₂ :=
        (le_div_iff₀ hm₂_pos).mpr (by rw [mul_comm]; exact hm_mul.trans hdiff_est)
      exact hdiv.trans_eq (by dsimp [Kd]; ring)
    have huIcc_c : Set.uIcc x₀ c ⊆ K := fun t ht ↦ by
      rcases Set.mem_uIcc.mp ht with ⟨_, _⟩ | ⟨_, _⟩ <;>
        exact ⟨by linarith [hcK.1], by linarith [hcK.2]⟩
    let r_d1 := deriv f c - taylorWithinEval (deriv f) 1 Set.univ x₀ c
    have hr_d1 : |r_d1| ≤ (M₃ / 2) * Kd ^ 2 * h ^ 4 := by
      have hle := TauCeti.abs_sub_taylorWithinEval_le (n := 1)
        (fun t ht ↦ (hf5 t (hKI (huIcc_c ht))).derivWithin (by norm_num))
        (fun t ht ↦ by
          rw [← iteratedDeriv_succ']; exact hM₃_le t (huIcc_c (Set.uIoo_subset_uIcc_self ht)))
      rw [show ((Nat.factorial (1 + 1) : ℕ) : ℝ) = 2 by norm_num [Nat.factorial]] at hle
      have hle' : M₃ * |d| ^ (1 + 1) / 2 ≤ M₃ * (Kd * h ^ 2) ^ 2 / 2 := by gcongr
      exact (hle.trans hle').trans_eq (by ring)
    let e_d := d - (f₃ / (6 * f₂)) * h ^ 2
    have he_d : |e_d| ≤ Ke * h ^ 4 := by
      have hT1 : taylorWithinEval (deriv f) 1 Set.univ x₀ c = f₁ + f₂ * d := by
        rw [taylorWithinEval_univ_one]
        simp only [f₁, f₂, d, iteratedDeriv_succ, iteratedDeriv_zero]
      have heq : f₂ * e_d = r_slope - r_d1 := by
        dsimp [r_d1, e_d]; rw [hT1, hderiv_exp]; field_simp [hf₂_pos.ne']; ring
      calc |e_d| = |r_slope - r_d1| / f₂ := by
            rw [← heq, abs_mul, abs_of_pos hf₂_pos]; field_simp [hf₂_pos.ne']
        _ ≤ (|r_slope| + |r_d1|) / f₂ := by gcongr; exact abs_sub _ _
        _ ≤ (K₁ * h ^ 4 + (M₃ / 2) * Kd ^ 2 * h ^ 4) / f₂ := by gcongr
        _ = Ke * h ^ 4 := by dsimp [Ke]; ring
    have hchord_uv : ∀ x ∈ Set.Icc u v, f x ≤ chordLine f u v x :=
      fun x hx ↦ convexOn_le_chordLine hf_sc.convexOn huK hvK huv hx
    have hfv_u : f v + f u = (2 * f₀ + f₂ * h ^ 2 + f₄ / 12 * h ^ 4) + (rp + rm) := by
      rw [show f v = taylorWithinEval f 4 Set.univ x₀ v + rp by dsimp [rp]; ring,
        show f u = taylorWithinEval f 4 Set.univ x₀ u + rm by dsimp [rm]; ring, hTp, hTm]; ring
    have hseg_approx :
        |(3 / 4) * chordSegmentArea f u v - (f₂ / 2 * h ^ 3 + f₄ / 20 * h ^ 5)| ≤
          3 * K₁ * h ^ 6 := by
      have hseg_eq : chordSegmentArea f u v = h * (f v + f u) - ∫ x in u..v, f x := by
        rw [chordSegmentArea_eq_integral huv.le hf_cont_uv hchord_uv,
          intervalIntegral.integral_sub ((continuous_chordLine f u v).intervalIntegrable u v)
            (hf_cont_uv.intervalIntegrable_of_Icc huv.le), intervalIntegral_chordLine,
          show v - u = 2 * h by dsimp [u, v]; ring]; ring
      have hint_f_err :
          |∫ x in u..v, (f x - taylorWithinEval f 4 Set.univ x₀ x)| ≤ 2 * K₁ * h ^ 6 := by
        have hle_const : ∀ x ∈ Set.uIoc u v,
            ‖f x - taylorWithinEval f 4 Set.univ x₀ x‖ ≤ K₁ * h ^ 5 := fun x hx ↦ by
          rw [Set.uIoc_of_le huv.le] at hx
          have hxx : |x - x₀| ≤ h := by
            rw [abs_le]; dsimp [u, v] at hx; constructor <;> linarith [hx.1, hx.2]
          rw [Real.norm_eq_abs]
          exact (hTaylor_x x (Set.Ioc_subset_Icc_self hx)).trans (by gcongr)
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hle_const
        rw [Real.norm_eq_abs, show |v - u| = 2 * h by
          dsimp [u, v]; rw [show x₀ + h - (x₀ - h) = 2 * h by ring, abs_of_pos (by positivity)]]
          at hnorm
        exact hnorm.trans_eq (by ring)
      have hint_T : ∫ x in u..v, taylorWithinEval f 4 Set.univ x₀ x =
          2 * f₀ * h + f₂ / 3 * h ^ 3 + f₄ / 60 * h ^ 5 := by
        have hderiv_Q : ∀ x ∈ Set.uIcc u v,
            HasDerivAt (fun x ↦ f₀ * (x - x₀) + f₁ / 2 * (x - x₀) ^ 2 + f₂ / 6 * (x - x₀) ^ 3 +
              f₃ / 24 * (x - x₀) ^ 4 + f₄ / 120 * (x - x₀) ^ 5)
              (taylorWithinEval f 4 Set.univ x₀ x) x := fun x _ ↦
          hasDerivAt_fun_congr (((((((hasDerivAt_id x).sub_const x₀).const_mul f₀).add
            ((((hasDerivAt_id x).sub_const x₀).pow 2).const_mul (f₁ / 2))).add
            ((((hasDerivAt_id x).sub_const x₀).pow 3).const_mul (f₂ / 6))).add
            ((((hasDerivAt_id x).sub_const x₀).pow 4).const_mul (f₃ / 24))).add
            ((((hasDerivAt_id x).sub_const x₀).pow 5).const_mul (f₄ / 120)))
            (fun _ ↦ by dsimp) (by dsimp; rw [taylorWithinEval_univ_four]; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_Q
          (hT4_cont.intervalIntegrable u v), show v - x₀ = h by dsimp [v]; ring,
          show u - x₀ = -h by dsimp [u]; ring]; ring
      rw [show (3 / 4) * chordSegmentArea f u v - (f₂ / 2 * h ^ 3 + f₄ / 20 * h ^ 5) =
          (3 / 4) * (h * (rp + rm) - ∫ x in u..v, (f x - taylorWithinEval f 4 Set.univ x₀ x)) by
        rw [hseg_eq, hfv_u, intervalIntegral.integral_sub
          (hf_cont_uv.intervalIntegrable_of_Icc huv.le) (hT4_cont.intervalIntegrable u v),
          hint_T]; ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
      calc (3 / 4) * |h * (rp + rm) - ∫ x in u..v, (f x - taylorWithinEval f 4 Set.univ x₀ x)|
          ≤ (3 / 4) * (h * (|rp| + |rm|) + 2 * K₁ * h ^ 6) := by
              gcongr; refine (abs_sub _ _).trans (add_le_add ?_ hint_f_err)
              rw [abs_mul, abs_of_pos hh]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hh.le
        _ ≤ (3 / 4) * (h * (K₁ * h ^ 5 + K₁ * h ^ 5) + 2 * K₁ * h ^ 6) := by gcongr
        _ = 3 * K₁ * h ^ 6 := by ring
    let r_c := f c - taylorWithinEval f 2 Set.univ x₀ c
    have hr_c : |r_c| ≤ (M₃ / 6) * Kd ^ 3 * h ^ 6 := by
      have hle := TauCeti.abs_sub_taylorWithinEval_le (n := 2)
        (fun t ht ↦ (hf5 t (hKI (huIcc_c ht))).of_le (by norm_num))
        (fun t ht ↦ hM₃_le t (huIcc_c (Set.uIoo_subset_uIcc_self ht)))
      rw [show ((Nat.factorial (2 + 1) : ℕ) : ℝ) = 6 by norm_num [Nat.factorial]] at hle
      have hle' : M₃ * |d| ^ (2 + 1) / 6 ≤ M₃ * (Kd * h ^ 2) ^ 3 / 6 := by gcongr
      exact (hle.trans hle').trans_eq (by ring)
    have htri_approx :
        |chordTriangleArea f u c v - (f₂ / 2 * h ^ 3 + (f₄ / 24 + f₃ ^ 2 / (72 * f₂)) * h ^ 5)| ≤
          (K₁ + K₁ * Kd * δ + (M₃ / 6) * Kd ^ 3 * δ + (f₂ / 2) * Ke ^ 2 * δ ^ 3) * h ^ 6 := by
      have htri_eq : chordTriangleArea f u c v = h * (chordLine f u v c - f c) := by
        rw [chordTriangleArea_eq hc.1.le hc.2.le (hchord_uv c (Set.Ioo_subset_Icc_self hc)),
          show v - u = 2 * h by dsimp [u, v]; ring]; ring
      have hchord_c : chordLine f u v c = (f v + f u) / 2 + ((f v - f u) / (2 * h)) * d := by
        rw [chordLine_apply, show v - u = 2 * h by dsimp [u, v]; ring,
          show c - u = h + d by dsimp [u, d]; ring]; field_simp [hh.ne']; ring
      have hed_sq : f₃ / 6 * h ^ 2 * d - f₂ / 2 * d ^ 2 =
          f₃ ^ 2 / (72 * f₂) * h ^ 4 - f₂ / 2 * e_d ^ 2 := by
        dsimp [e_d]; field_simp [hf₂_pos.ne']; ring
      have hident :
          chordTriangleArea f u c v - (f₂ / 2 * h ^ 3 + (f₄ / 24 + f₃ ^ 2 / (72 * f₂)) * h ^ 5) =
            h * ((rp + rm) / 2 + r_slope * d - r_c - f₂ / 2 * e_d ^ 2) := by
        rw [htri_eq, hchord_c, hfv_u,
          show (f v - f u) / (2 * h) = f₁ + f₃ / 6 * h ^ 2 + r_slope by
            rw [← show v - u = 2 * h by dsimp [u, v]; ring, ← hderiv, hderiv_exp],
          show f c = f₀ + f₁ * d + f₂ / 2 * d ^ 2 + r_c by
            rw [show f c = taylorWithinEval f 2 Set.univ x₀ c + r_c by dsimp [r_c]; ring,
              taylorWithinEval_univ_two']]
        linear_combination h * hed_sq
      rw [hident, abs_mul, abs_of_pos hh]
      have h1 : |(rp + rm) / 2| ≤ K₁ * h ^ 5 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hrp hrm))
          (by norm_num)).trans_eq (by ring)
      have h2 : |r_slope * d| ≤ K₁ * Kd * δ * h ^ 5 := by
        rw [abs_mul]
        exact (mul_le_mul hr_slope hd_bound (abs_nonneg d) (by positivity)).trans
          ((by ring : (K₁ * h ^ 4) * (Kd * h ^ 2) = K₁ * Kd * h * h ^ 5).le.trans (by gcongr))
      have h3 : |r_c| ≤ (M₃ / 6) * Kd ^ 3 * δ * h ^ 5 :=
        hr_c.trans ((by ring : (M₃ / 6) * Kd ^ 3 * h ^ 6 =
          (M₃ / 6) * Kd ^ 3 * h * h ^ 5).le.trans (by gcongr))
      have h4 : |f₂ / 2 * e_d ^ 2| ≤ (f₂ / 2) * Ke ^ 2 * δ ^ 3 * h ^ 5 := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < f₂ / 2), abs_pow]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) he_d 2)
          (by positivity)).trans ((by ring : (f₂ / 2) * (Ke * h ^ 4) ^ 2 =
            (f₂ / 2) * Ke ^ 2 * h ^ 3 * h ^ 5).le.trans (by gcongr))
      have hsum : |(rp + rm) / 2 + r_slope * d - r_c - f₂ / 2 * e_d ^ 2| ≤
          (K₁ + K₁ * Kd * δ + (M₃ / 6) * Kd ^ 3 * δ + (f₂ / 2) * Ke ^ 2 * δ ^ 3) * h ^ 5 :=
        ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)) h4)).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_left hsum hh.le).trans_eq (by ring)
    have hL_h5 : L * h ^ 5 =
        ((3 / 4) * chordSegmentArea f u v - (f₂ / 2 * h ^ 3 + f₄ / 20 * h ^ 5)) -
          (chordTriangleArea f u c v -
            (f₂ / 2 * h ^ 3 + (f₄ / 24 + f₃ ^ 2 / (72 * f₂)) * h ^ 5)) := by
      rw [harch u (hKI huK) v (hKI hvK) huv c hc hderiv]; dsimp [L]
      field_simp [hf₂_pos.ne']; ring
    have hL_abs : |L| * h ^ 5 ≤ (C_tot * h) * h ^ 5 := by
      rw [show |L| * h ^ 5 = |L * h ^ 5| by rw [abs_mul, abs_of_pos (pow_pos hh 5)], hL_h5]
      exact (abs_sub _ _).trans ((add_le_add hseg_approx htri_approx).trans_eq
        (by dsimp [C_tot]; ring))
    exact le_of_mul_le_mul_right hL_abs (pow_pos hh 5)
  have hL0 : L = 0 := by
    by_contra hne
    let h := min δ (|L| / (2 * (C_tot + 1)))
    have hLpos := abs_pos.mpr hne
    have h1 := hbound h (lt_min hδ (by positivity)) (min_le_left _ _)
    have h2 : C_tot * h ≤ |L| / 2 :=
      (mul_le_mul (by linarith : C_tot ≤ C_tot + 1) (min_le_right _ _)
        (lt_min hδ (by positivity)).le (by positivity)).trans_eq
        (by field_simp [(by positivity : C_tot + 1 ≠ 0)])
    linarith
  exact (div_eq_zero_iff.mp hL0).resolve_right (by positivity)

/-- **Step 2a of Bényi–Szeptycki–Van Vleck**: if `f` is `C^5` with `0 < f''` on open `I` and
obeys `5 (f''')^2 - 3 f'' f'''' = 0` on `I`, then `(f'')^(-2/3)` has zero second derivative on
`I`. -/
theorem deriv_deriv_rpow_neg_two_thirds_eq_zero {f : ℝ → ℝ} {I : Set ℝ}
    (hIopen : IsOpen I) (hf5 : ∀ x ∈ I, ContDiffAt ℝ 5 f x)
    (hf2 : ∀ x ∈ I, 0 < deriv (deriv f) x)
    (hode : ∀ x ∈ I,
      5 * (iteratedDeriv 3 f x) ^ 2 - 3 * iteratedDeriv 2 f x * iteratedDeriv 4 f x = 0)
    {x : ℝ} (hx : x ∈ I) :
    deriv (deriv (fun t ↦ (deriv (deriv f) t) ^ (-(2 : ℝ) / 3))) x = 0 := by
  let g := deriv (deriv f); let φ : ℝ → ℝ := fun t ↦ (g t) ^ (-(2 : ℝ) / 3)
  have hg_cd : ∀ t ∈ I, ContDiffAt ℝ 3 g t := fun t ht ↦
    ((hf5 t ht).derivWithin (by norm_num : (4 : WithTop ℕ∞) + 1 ≤ 5)).derivWithin
      (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4)
  have hg_diff : ∀ t ∈ I, DifferentiableAt ℝ g t :=
    fun t ht ↦ (hg_cd t ht).differentiableAt (by norm_num)
  have hg'_diff : DifferentiableAt ℝ (deriv g) x :=
    ((hg_cd x hx).derivWithin (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).differentiableAt
      (by norm_num)
  let ψ : ℝ → ℝ := fun t ↦ -(2 / 3 : ℝ) * deriv g t * (g t) ^ (-(5 : ℝ) / 3)
  have hev : deriv φ =ᶠ[𝓝 x] ψ := Eventually.mono (hIopen.mem_nhds hx) fun t ht ↦ by
    have hdt := (hg_diff t ht).hasDerivAt.rpow_const (p := -(2 : ℝ) / 3) (Or.inl (hf2 t ht).ne')
    rw [hdt.deriv]; dsimp [ψ]; rw [show (-(2 : ℝ) / 3 - 1) = -(5 : ℝ) / 3 by norm_num]; ring
  have hd_pow := (hg_diff x hx).hasDerivAt.rpow_const (p := -(5 : ℝ) / 3) (Or.inl (hf2 x hx).ne')
  have hd_ψ : HasDerivAt ψ (-(2 / 3 : ℝ) * deriv (deriv g) x * (g x) ^ (-(5 : ℝ) / 3) +
      -(2 / 3 : ℝ) * deriv g x * (deriv g x * (-(5 : ℝ) / 3) * (g x) ^ (-(5 : ℝ) / 3 - 1))) x :=
    hasDerivAt_fun_congr ((hg'_diff.hasDerivAt.const_mul (-(2 / 3 : ℝ))).mul hd_pow)
      (fun _ ↦ by dsimp [ψ]) (by ring)
  change deriv (deriv φ) x = 0
  rw [hev.deriv_eq, hd_ψ.deriv, show (-(5 : ℝ) / 3 - 1) = -(8 : ℝ) / 3 by norm_num,
    show (g x) ^ (-(5 : ℝ) / 3) = g x * (g x) ^ (-(8 : ℝ) / 3) by
      rw [show (-(5 : ℝ) / 3 : ℝ) = 1 + -(8 : ℝ) / 3 by norm_num,
        Real.rpow_add (hf2 x hx) 1 _, Real.rpow_one]]
  have hg_eq : g = iteratedDeriv 2 f := funext fun _ ↦ by simp [g, iteratedDeriv_succ]
  have hode_x := hode x hx
  rw [← congrFun hg_eq x,
    ← show deriv g x = iteratedDeriv 3 f x by rw [hg_eq, ← iteratedDeriv_succ],
    ← show deriv (deriv g) x = iteratedDeriv 4 f x by
      rw [hg_eq, ← iteratedDeriv_succ, ← iteratedDeriv_succ]] at hode_x
  linear_combination (2 / 9 : ℝ) * (g x) ^ (-(8 : ℝ) / 3) * hode_x

/-- **Step 2b of Bényi–Szeptycki–Van Vleck**: integrating `(f'')^(-2/3)'' = 0` on a nonempty
open convex interval yields `f''(x) = (α x + β)^(-3/2)` with `α x + β > 0` on `I`. -/
theorem eq_affine_rpow_of_deriv_deriv_rpow_eq_zero {f : ℝ → ℝ} {I : Set ℝ}
    (hIopen : IsOpen I) (hIconv : Convex ℝ I)
    (hf5 : ∀ x ∈ I, ContDiffAt ℝ 5 f x) (hf2 : ∀ x ∈ I, 0 < deriv (deriv f) x)
    (hode : ∀ x ∈ I,
      5 * (iteratedDeriv 3 f x) ^ 2 - 3 * iteratedDeriv 2 f x * iteratedDeriv 4 f x = 0) :
    ∃ α β : ℝ, ∀ x ∈ I, 0 < α * x + β ∧ deriv (deriv f) x = (α * x + β) ^ (-(3 : ℝ) / 2) := by
  let g := deriv (deriv f); let φ : ℝ → ℝ := fun t ↦ (g t) ^ (-(2 : ℝ) / 3)
  have hφ_cd : ∀ t ∈ I, ContDiffAt ℝ 3 φ t := fun t ht ↦
    (((hf5 t ht).derivWithin (by norm_num : (4 : WithTop ℕ∞) + 1 ≤ 5)).derivWithin
      (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4)).rpow_const_of_ne (hf2 t ht).ne'
  have hφ_diff : DifferentiableOn ℝ φ I :=
    fun t ht ↦ ((hφ_cd t ht).differentiableAt (by norm_num)).differentiableWithinAt
  have hφ'_diff : DifferentiableOn ℝ (deriv φ) I := fun t ht ↦
    (((hφ_cd t ht).derivWithin (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).differentiableAt
      (by norm_num)).differentiableWithinAt
  obtain ⟨α, hα⟩ := hIopen.exists_is_const_of_deriv_eq_zero hIconv.isPreconnected hφ'_diff
    fun x hx ↦ deriv_deriv_rpow_neg_two_thirds_eq_zero hIopen hf5 hf2 hode hx
  let ψ : ℝ → ℝ := fun t ↦ φ t - α * t
  have hψ'_zero : I.EqOn (deriv ψ) 0 := fun x hx ↦ by
    have hdt : HasDerivAt ψ (deriv φ x - α) x := hasDerivAt_fun_congr
      (((hφ_diff x hx).differentiableAt (hIopen.mem_nhds hx)).hasDerivAt.sub
        ((hasDerivAt_id x).const_mul α)) (fun _ ↦ by dsimp [ψ]) (by ring)
    rw [hdt.deriv, hα x hx, sub_self]; rfl
  obtain ⟨β, hβ⟩ := hIopen.exists_is_const_of_deriv_eq_zero hIconv.isPreconnected
    (hφ_diff.sub (differentiable_id.const_mul α).differentiableOn) hψ'_zero
  refine ⟨α, β, fun x hx ↦ ?_⟩
  have hφ_eq : φ x = α * x + β := by have := hβ x hx; simp only [Pi.sub_apply] at this; linarith
  refine ⟨hφ_eq ▸ Real.rpow_pos_of_pos (hf2 x hx) _, ?_⟩
  rw [← hφ_eq, ← Real.rpow_mul (hf2 x hx).le]; norm_num

/-- **Bényi–Szeptycki–Van Vleck Converse Theorem**: every `C^5` strictly convex function on a
nonempty open interval `I` satisfying Archimedes' quadrature property agrees on `I` with a
nondegenerate vertical parabola (`b = 0, d < 0, δ > 0`) or the convex branch `branchMinus`
(`b ≠ 0, δ > 0, branchDisc > 0` on `I`). -/
theorem eq_parabola_of_hasArchimedesPropertyOn {f : ℝ → ℝ} {I : Set ℝ}
    (hIopen : IsOpen I) (hIconv : Convex ℝ I) (hIne : I.Nonempty)
    (hf5 : ∀ x ∈ I, ContDiffAt ℝ 5 f x) (hf2 : ∀ x ∈ I, 0 < deriv (deriv f) x)
    (harch : HasArchimedesPropertyOn f I) :
    (∃ P : PlanarParabola, P.b = 0 ∧ P.d < 0 ∧ 0 < P.delta ∧
      ∀ x ∈ I, f x = P.verticalGraph x) ∨
    (∃ P : PlanarParabola, P.b ≠ 0 ∧ 0 < P.delta ∧
      (∀ x ∈ I, 0 < P.branchDisc x) ∧ ∀ x ∈ I, f x = P.branchMinus x) := by
  have hode : ∀ x ∈ I,
      5 * (iteratedDeriv 3 f x) ^ 2 - 3 * iteratedDeriv 2 f x * iteratedDeriv 4 f x = 0 :=
    fun x hx ↦ iteratedDeriv_relation_of_hasArchimedesPropertyOn hIopen hIconv hf5 hf2 harch hx
  obtain ⟨α, β, hαβ⟩ := eq_affine_rpow_of_deriv_deriv_rpow_eq_zero hIopen hIconv hf5 hf2 hode
  have hf2_cd : ∀ x ∈ I, ContDiffAt ℝ 2 f x := fun x hx ↦ (hf5 x hx).of_le (by norm_num)
  by_cases hα0 : α = 0
  · subst hα0; obtain ⟨x₀, hx₀⟩ := hIne
    let κ : ℝ := β ^ (-(3 : ℝ) / 2)
    have hκ_pos : 0 < κ := Real.rpow_pos_of_pos (by simpa using (hαβ x₀ hx₀).1) _
    let F₀ : ℝ → ℝ := fun x ↦ (κ / 2) * x ^ 2
    have heq'' : ∀ x ∈ I, deriv (deriv f) x = deriv (deriv F₀) x := fun x hx ↦ by
      have h1 : deriv F₀ = fun t ↦ κ * t := funext fun t ↦
        (hasDerivAt_fun_congr ((hasDerivAt_pow 2 t).const_mul (κ / 2)) (fun _ ↦ rfl)
          (by ring)).deriv
      rw [h1, show deriv (fun t ↦ κ * t) x = κ by simp, (hαβ x hx).2, zero_mul, zero_add]
    have hF₀_cd : ∀ x ∈ I, ContDiffAt ℝ 2 F₀ x :=
      fun _ _ ↦ contDiffAt_const.mul (contDiffAt_id.pow 2)
    obtain ⟨m, q, hm⟩ := exists_affine_add_of_deriv_deriv_eq hIopen hIconv hf2_cd hF₀_cd heq''
    let aP : ℝ := -√(κ / 2)
    have haP : aP < 0 := neg_lt_zero.mpr (Real.sqrt_pos.mpr (by positivity))
    let P : PlanarParabola := ⟨aP, 0, m, -1, q, by intro h; linarith⟩
    refine Or.inl ⟨P, rfl, by simp [P], by simp only [P, PlanarParabola.delta_apply]; linarith,
      fun x hx ↦ ?_⟩
    have haP2 : aP ^ 2 = κ / 2 := by dsimp [aP]; rw [neg_sq, Real.sq_sqrt (by positivity)]
    rw [hm x hx, P.verticalGraph_apply]; simp only [P, F₀, haP2]; ring
  · let F₀ : ℝ → ℝ := fun x ↦ -(4 / α ^ 2) * √(α * x + β)
    have hD_deriv : ∀ x, HasDerivAt (fun t ↦ α * t + β) α x := fun x ↦ by
      simpa using ((hasDerivAt_id x).const_mul α).add_const β
    have hF₀_cd : ∀ x ∈ I, ContDiffAt ℝ 2 F₀ x := fun x hx ↦ contDiffAt_const.mul
      (((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).sqrt (hαβ x hx).1.ne')
    have heq'' : ∀ x ∈ I, deriv (deriv f) x = deriv (deriv F₀) x := fun x hx ↦ by
      let G : ℝ → ℝ := fun t ↦ -(2 / α) * (α * t + β) ^ (-(1 : ℝ) / 2)
      have hev : deriv F₀ =ᶠ[𝓝 x] G := by
        have hopen : IsOpen {t | 0 < α * t + β} :=
          isOpen_lt continuous_const ((continuous_const.mul continuous_id).add continuous_const)
        refine Eventually.mono (hopen.mem_nhds (hαβ x hx).1) fun t ht ↦ ?_
        rw [(((hD_deriv t).sqrt ht.ne').const_mul (-(4 / α ^ 2))).deriv]
        dsimp [G]
        rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
        field_simp [hα0]; ring
      have hdG := ((hD_deriv x).rpow_const (p := -(1 : ℝ) / 2)
        (Or.inl (hαβ x hx).1.ne')).const_mul (-(2 / α))
      rw [hev.deriv_eq, hdG.deriv, show (-(1 : ℝ) / 2 - 1) = -(3 : ℝ) / 2 by norm_num,
        (hαβ x hx).2]; field_simp [hα0]
    obtain ⟨m, q, hm⟩ := exists_affine_add_of_deriv_deriv_eq hIopen hIconv hf2_cd hF₀_cd heq''
    let bP := α / 2; have hbP : bP ≠ 0 := div_ne_zero hα0 (by norm_num)
    let aP := -m * bP; let dP := -2 * bP ^ 2 * q
    let cP := (aP * dP - 2) / bP; let eP := (dP ^ 2 - 4 * β) / (4 * bP ^ 2)
    have hdelta2 : aP * dP - bP * cP = 2 := by dsimp [cP]; field_simp [hbP]; ring
    let P : PlanarParabola := ⟨aP, bP, cP, dP, eP, by rw [hdelta2]; norm_num⟩
    have hP_delta : P.delta = 2 := by simpa [P, PlanarParabola.delta_apply] using hdelta2
    have hP_disc : ∀ x, P.branchDisc x = 4 * (α * x + β) := fun x ↦ by
      rw [P.branchDisc_apply, hP_delta]; simp only [P]; dsimp [eP, bP]
      field_simp [hbP, hα0]; ring
    refine Or.inr ⟨P, hbP, by rw [hP_delta]; norm_num,
      fun x hx ↦ by rw [hP_disc x]; exact mul_pos (by norm_num) (hαβ x hx).1, fun x hx ↦ ?_⟩
    rw [hm x hx, P.branchMinus_apply, hP_disc x,
      show √(4 * (α * x + β)) = 2 * √(α * x + β) by
        rw [Real.sqrt_mul (by norm_num),
          show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
    simp only [P, F₀]; dsimp [aP, bP, dP]; field_simp [hbP, hα0]; ring

/-- `ContDiffOn ℝ ⊤` specialization of `eq_parabola_of_hasArchimedesPropertyOn`. -/
theorem eq_parabola_of_hasArchimedesPropertyOn_contDiffOn {f : ℝ → ℝ} {I : Set ℝ}
    (hIopen : IsOpen I) (hIconv : Convex ℝ I) (hIne : I.Nonempty)
    (hf : ContDiffOn ℝ ⊤ f I) (hf2 : ∀ x ∈ I, 0 < deriv (deriv f) x)
    (harch : HasArchimedesPropertyOn f I) :
    (∃ P : PlanarParabola, P.b = 0 ∧ P.d < 0 ∧ 0 < P.delta ∧
      ∀ x ∈ I, f x = P.verticalGraph x) ∨
    (∃ P : PlanarParabola, P.b ≠ 0 ∧ 0 < P.delta ∧
      (∀ x ∈ I, 0 < P.branchDisc x) ∧ ∀ x ∈ I, f x = P.branchMinus x) :=
  eq_parabola_of_hasArchimedesPropertyOn hIopen hIconv hIne
    (fun _ hx ↦ ((hf.contDiffAt (hIopen.mem_nhds hx)).of_le le_top)) hf2 harch

/-- **Archimedes–Bényi–Szeptycki–Van Vleck characterization**: a `C^5` strictly convex graph on a
nonempty open interval `I` satisfies Archimedes' `3/4` property on `I` if and only if it agrees on
`I` with a vertical parabola (`b = 0, d < 0, δ > 0`) or a tilted convex branch `branchMinus`
(`b ≠ 0, δ > 0, branchDisc > 0` on `I`). -/
theorem archimedes_parabola_iff {f : ℝ → ℝ} {I : Set ℝ}
    (hIopen : IsOpen I) (hIconv : Convex ℝ I) (hIne : I.Nonempty)
    (hf5 : ∀ x ∈ I, ContDiffAt ℝ 5 f x) (hf2 : ∀ x ∈ I, 0 < deriv (deriv f) x) :
    HasArchimedesPropertyOn f I ↔
      (∃ P : PlanarParabola, P.b = 0 ∧ P.d < 0 ∧ 0 < P.delta ∧
        ∀ x ∈ I, f x = P.verticalGraph x) ∨
      (∃ P : PlanarParabola, P.b ≠ 0 ∧ 0 < P.delta ∧
        (∀ x ∈ I, 0 < P.branchDisc x) ∧ ∀ x ∈ I, f x = P.branchMinus x) := by
  refine ⟨eq_parabola_of_hasArchimedesPropertyOn hIopen hIconv hIne hf5 hf2, ?_⟩
  rintro (⟨P, hb, hd, _, hEq⟩ | ⟨P, hb, _, hdisc, hEq⟩)
  · exact HasArchimedesPropertyOn.congr hIconv (fun x hx ↦ (hEq x hx).symm)
      fun u _ v _ huv c hc hderiv ↦
        P.hasArchimedesPropertyOn_verticalGraph hb hd u trivial v trivial huv c hc hderiv
  · exact HasArchimedesPropertyOn.congr hIconv (fun x hx ↦ (hEq x hx).symm)
      fun u hu v hv huv c hc hderiv ↦ P.hasArchimedesPropertyOn_branchMinus hb u (hdisc u hu) v
        (hdisc v hv) huv c hc hderiv

/-- `ContDiffOn ℝ ⊤` version of `archimedes_parabola_iff`. -/
theorem archimedes_parabola_iff_contDiffOn {f : ℝ → ℝ} {I : Set ℝ}
    (hIopen : IsOpen I) (hIconv : Convex ℝ I) (hIne : I.Nonempty)
    (hf : ContDiffOn ℝ ⊤ f I) (hf2 : ∀ x ∈ I, 0 < deriv (deriv f) x) :
    HasArchimedesPropertyOn f I ↔
      (∃ P : PlanarParabola, P.b = 0 ∧ P.d < 0 ∧ 0 < P.delta ∧
        ∀ x ∈ I, f x = P.verticalGraph x) ∨
      (∃ P : PlanarParabola, P.b ≠ 0 ∧ 0 < P.delta ∧
        (∀ x ∈ I, 0 < P.branchDisc x) ∧ ∀ x ∈ I, f x = P.branchMinus x) :=
  archimedes_parabola_iff hIopen hIconv hIne
    (fun _ hx ↦ ((hf.contDiffAt (hIopen.mem_nhds hx)).of_le le_top)) hf2

/-- Concave converse corollary: for strictly concave `C^5` functions (`deriv (deriv f) x < 0` on
`I`), `HasArchimedesPropertyOn (-f) I` characterizes planar parabola branches `verticalGraph`
(`b = 0, d > 0`) and `branchPlus` (`b ≠ 0`). -/
theorem eq_parabola_of_hasArchimedesPropertyOn_neg {f : ℝ → ℝ} {I : Set ℝ}
    (hIopen : IsOpen I) (hIconv : Convex ℝ I) (hIne : I.Nonempty)
    (hf5 : ∀ x ∈ I, ContDiffAt ℝ 5 f x) (hf2 : ∀ x ∈ I, deriv (deriv f) x < 0)
    (harch : HasArchimedesPropertyOn (-f) I) :
    (∃ P : PlanarParabola, P.b = 0 ∧ 0 < P.d ∧ 0 < P.delta ∧
      ∀ x ∈ I, f x = P.verticalGraph x) ∨
    (∃ P : PlanarParabola, P.b ≠ 0 ∧ 0 < P.delta ∧
      (∀ x ∈ I, 0 < P.branchDisc x) ∧ ∀ x ∈ I, f x = P.branchPlus x) := by
  have hneg2 : ∀ x ∈ I, 0 < deriv (deriv (-f)) x := fun x hx ↦ by
    rw [show deriv (-f) = -deriv f from funext fun _ ↦ deriv.neg, deriv.neg]
    exact neg_pos.mpr (hf2 x hx)
  rcases eq_parabola_of_hasArchimedesPropertyOn hIopen hIconv hIne
    (fun x hx ↦ (hf5 x hx).neg) hneg2 harch with
    ⟨Q, hQb, hQd, hQδ, hQeq⟩ | ⟨Q, hQb, hQδ, hQdisc, hQeq⟩
  · let P : PlanarParabola := ⟨-Q.a, Q.b, Q.c, -Q.d, Q.e, by
      intro h; apply Q.delta_ne_zero; linear_combination h⟩
    have hPδ : P.delta = Q.delta := by simp [P, PlanarParabola.delta_apply]
    refine Or.inl ⟨P, hQb, by dsimp [P]; linarith, hPδ.symm ▸ hQδ, fun x hx ↦ ?_⟩
    have hfx : f x = -Q.verticalGraph x := by have := hQeq x hx; change -f x = _ at this; linarith
    rw [hfx, P.verticalGraph_apply, Q.verticalGraph_apply]; dsimp [P]; ring
  · let P : PlanarParabola := ⟨-Q.a, Q.b, Q.c, -Q.d, Q.e, by
      intro h; apply Q.delta_ne_zero; linear_combination h⟩
    have hP_delta : P.delta = Q.delta := by simp [P, PlanarParabola.delta_apply]
    have hP_disc : ∀ x, P.branchDisc x = Q.branchDisc x := fun x ↦ by
      rw [P.branchDisc_apply, Q.branchDisc_apply, hP_delta]; dsimp [P]; ring
    refine Or.inr ⟨P, hQb, hP_delta.symm ▸ hQδ,
      fun x hx ↦ (hP_disc x).symm ▸ hQdisc x hx, fun x hx ↦ ?_⟩
    have hfx : f x = -Q.branchMinus x := by have := hQeq x hx; change -f x = _ at this; linarith
    rw [hfx, P.branchPlus_apply, Q.branchMinus_apply, hP_disc x]; dsimp [P]; ring

/-- Concave iff characterization for `HasArchimedesPropertyOn (-f) I`. -/
theorem archimedes_parabola_neg_iff {f : ℝ → ℝ} {I : Set ℝ}
    (hIopen : IsOpen I) (hIconv : Convex ℝ I) (hIne : I.Nonempty)
    (hf5 : ∀ x ∈ I, ContDiffAt ℝ 5 f x) (hf2 : ∀ x ∈ I, deriv (deriv f) x < 0) :
    HasArchimedesPropertyOn (-f) I ↔
      (∃ P : PlanarParabola, P.b = 0 ∧ 0 < P.d ∧ 0 < P.delta ∧
        ∀ x ∈ I, f x = P.verticalGraph x) ∨
      (∃ P : PlanarParabola, P.b ≠ 0 ∧ 0 < P.delta ∧
        (∀ x ∈ I, 0 < P.branchDisc x) ∧ ∀ x ∈ I, f x = P.branchPlus x) := by
  refine ⟨eq_parabola_of_hasArchimedesPropertyOn_neg hIopen hIconv hIne hf5 hf2, ?_⟩
  rintro (⟨P, hb, hd, _, hEq⟩ | ⟨P, hb, _, hdisc, hEq⟩)
  · exact HasArchimedesPropertyOn.congr hIconv (fun x hx ↦ by simp [hEq x hx])
      fun u _ v _ huv c hc hderiv ↦
        P.hasArchimedesPropertyOn_neg_verticalGraph hb hd u trivial v trivial huv c hc hderiv
  · exact HasArchimedesPropertyOn.congr hIconv (fun x hx ↦ by simp [hEq x hx])
      fun u hu v hv huv c hc hderiv ↦ P.hasArchimedesPropertyOn_neg_branchPlus hb u (hdisc u hu)
        v (hdisc v hv) huv c hc hderiv

/-! ### Non-Vacuity Witnesses -/

/-- Standard parabola `y = x^2` (`(-1 * x + 0 * y)^2 - y = 0`) satisfies all properties:
`b = 0`, `d = -1 < 0`, `delta = 1 > 0`, `vertexCurvatureRadius = 1 / 2`, and
`HasArchimedesPropertyOn P.verticalGraph Set.univ`. -/
theorem planarParabola_standard_witness :
    ∃ P : PlanarParabola, P.b = 0 ∧ P.d < 0 ∧ 0 < P.delta ∧
      (∀ x, P.verticalGraph x = x ^ 2) ∧ P.vertexCurvatureRadius = 1 / 2 ∧
      HasArchimedesPropertyOn P.verticalGraph Set.univ := by
  let P : PlanarParabola := ⟨-1, 0, 0, -1, 0, by norm_num⟩
  refine ⟨P, rfl, by simp [P], by simp [P, PlanarParabola.delta_apply],
    fun x ↦ by simp [P, PlanarParabola.verticalGraph_apply],
    by simp [P, PlanarParabola.vertexCurvatureRadius_apply, PlanarParabola.delta_apply],
    P.hasArchimedesPropertyOn_verticalGraph rfl (by simp [P])⟩

/-- Tilted nondegenerate parabola `(x + y)^2 - x + y = 0` (`a = 1, b = 1, c = -1, d = 1, e = 0`)
passes through `(0, 0)`, has `P.b ≠ 0`, `0 < P.delta`, `0 < P.branchDisc x` on `Set.Ioi 0`, and
`HasArchimedesPropertyOn P.branchMinus (Set.Ioi 0)`. -/
theorem planarParabola_tilted_witness :
    ∃ P : PlanarParabola, P.b ≠ 0 ∧ 0 < P.delta ∧ P.mem (0, 0) ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), 0 < P.branchDisc x) ∧
      HasArchimedesPropertyOn P.branchMinus (Set.Ioi (0 : ℝ)) := by
  let P : PlanarParabola := ⟨1, 1, -1, 1, 0, by norm_num⟩
  have hdisc : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < P.branchDisc x := fun x hx ↦ by
    simp only [P, PlanarParabola.branchDisc_apply, PlanarParabola.delta_apply]
    linarith [Set.mem_Ioi.mp hx]
  refine ⟨P, by simp [P], by simp [P, PlanarParabola.delta_apply], by simp [P], hdisc,
    fun u hu v hv huv c hc hderiv ↦ P.hasArchimedesPropertyOn_branchMinus (by simp [P]) u
      (hdisc u hu) v (hdisc v hv) huv c hc hderiv⟩

/-- Negative non-vacuity check: `x ↦ x ^ 4` is strictly convex and smooth on `Set.Ioi (0 : ℝ)`
yet fails `HasArchimedesPropertyOn`. -/
theorem not_hasArchimedesPropertyOn_pow_four :
    ¬ HasArchimedesPropertyOn (fun x : ℝ ↦ x ^ 4) (Set.Ioi 0) := by
  intro harch; let f : ℝ → ℝ := fun x ↦ x ^ 4
  have hf1 : deriv f = fun x ↦ 4 * x ^ 3 := funext fun x ↦
    (hasDerivAt_fun_congr (hasDerivAt_pow 4 x) (fun _ ↦ rfl) (by ring)).deriv
  have hf2 : deriv (deriv f) = fun x ↦ 12 * x ^ 2 := by
    rw [hf1]; exact funext fun x ↦
      (hasDerivAt_fun_congr ((hasDerivAt_pow 3 x).const_mul 4) (fun _ ↦ rfl) (by ring)).deriv
  have hode := iteratedDeriv_relation_of_hasArchimedesPropertyOn (f := f) isOpen_Ioi
    (convex_Ioi 0) (fun _ _ ↦ (contDiff_id.pow 4).contDiffAt)
    (fun x hx ↦ by
      rw [hf2]; exact mul_pos (by norm_num) (sq_pos_of_ne_zero (Set.mem_Ioi.mp hx).ne'))
    harch (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
  have h3 : iteratedDeriv 3 f = fun x ↦ 24 * x := by
    rw [iteratedDeriv_succ, show iteratedDeriv 2 f = deriv (deriv f) from funext fun _ ↦ by
      simp [iteratedDeriv_succ], hf2]
    exact funext fun x ↦ (hasDerivAt_fun_congr ((hasDerivAt_pow 2 x).const_mul 12)
      (fun _ ↦ rfl) (by ring)).deriv
  rw [show iteratedDeriv 2 f 1 = 12 by rw [iteratedDeriv_succ, iteratedDeriv_one, hf2]; norm_num,
    show iteratedDeriv 3 f 1 = 24 by rw [h3]; norm_num,
    show iteratedDeriv 4 f 1 = 24 by
      rw [iteratedDeriv_succ, h3, show deriv (fun x : ℝ ↦ 24 * x) 1 = 24 by simp]] at hode
  norm_num at hode

/-- Negative non-vacuity check: `Real.exp` is strictly convex and smooth on `Set.univ` yet fails
`HasArchimedesPropertyOn`. -/
theorem not_hasArchimedesPropertyOn_exp : ¬ HasArchimedesPropertyOn Real.exp Set.univ := by
  intro harch
  have hode := iteratedDeriv_relation_of_hasArchimedesPropertyOn isOpen_univ convex_univ
    (fun _ _ ↦ Real.contDiff_exp.contDiffAt)
    (fun x _ ↦ by rw [Real.deriv_exp, Real.deriv_exp]; exact Real.exp_pos x) harch
    (Set.mem_univ 0)
  have hiter : ∀ n : ℕ, iteratedDeriv n Real.exp = Real.exp := fun n ↦ by
    induction n with
    | zero => exact funext fun _ ↦ rfl
    | succ k ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]
  rw [hiter 2, hiter 3, hiter 4, Real.exp_zero] at hode; norm_num at hode

end Geometry
