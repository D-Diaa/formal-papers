/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ParabolicEllipticSchauder.UnitBallDomain

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Orthogonal Slice-Convex Domains and Two-Dimensional $L^4$ Interpolation

This module develops directional and orthogonal slice convexity for planar Euclidean domains,
proves the boundary slice-endpoint flux inequality via Gauss--Green divergence and smooth local
midpoint cutoffs under standard Lean axioms, and establishes Payne--Schaefer's two-dimensional
$L^4(\Omega)$ trace--gradient interpolation inequality and $L^3(\Omega)$ Hölder bound.

## Main definitions

* `PaperLib.StarShapedSobolev.IsSliceConvex`, `PaperLib.StarShapedSobolev.IsOrthogonalSliceConvex`:
  directional slice convexity along a vector `e` and orthogonal slice convexity of a planar
  Gauss--Green domain along both axes of an orthonormal basis `b`.
* `PaperLib.StarShapedSobolev.lShapeSet`: non-convex open L-shaped planar domain witness.
* `PaperLib.StarShapedSobolev.sliceFiber`, `PaperLib.StarShapedSobolev.sliceProj`,
  `PaperLib.StarShapedSobolev.sliceLower`, `PaperLib.StarShapedSobolev.sliceUpper`: directional
  slice fibers, transverse projection, and lower/upper endpoint graphs.

## Main results

* `PaperLib.StarShapedSobolev.isSliceConvex_of_convex`,
  `PaperLib.StarShapedSobolev.isSliceConvex_ball`,
  `PaperLib.StarShapedSobolev.isOrthogonalSliceConvex_of_convex`,
  `PaperLib.StarShapedSobolev.isOrthogonalSliceConvex_ball`,
  `PaperLib.StarShapedSobolev.isOrthogonalSliceConvex_unitBall`: convexity and Euclidean ball
  criteria for directional and orthogonal slice convexity.
* `PaperLib.StarShapedSobolev.isSliceConvex_lShapeSet_fst`,
  `PaperLib.StarShapedSobolev.isSliceConvex_lShapeSet_snd`,
  `PaperLib.StarShapedSobolev.not_convex_lShapeSet`,
  `PaperLib.StarShapedSobolev.not_isSliceConvex_annulus`,
  `PaperLib.StarShapedSobolev.not_isOrthogonalSliceConvex_annulus`: non-convex L-shaped witness
  and planar annulus counterexamples.
* `PaperLib.StarShapedSobolev.sq_le_half_endpoints_add_integral_abs_mul_deriv`,
  `PaperLib.StarShapedSobolev.integrableOn_sliceProj_endpoints`,
  `PaperLib.StarShapedSobolev.setIntegral_sliceProj_endpoints_le_boundary`: symmetric 1D FTC
  bound, slice-endpoint measurability/integrability, and Gauss--Green boundary flux inequality.
* `PaperLib.StarShapedSobolev.setIntegral_mul_le_sqrt_mul_sqrt_of_continuousOn`,
  `PaperLib.StarShapedSobolev.IsOrthogonalSliceConvex.sqrt_integral_pow_four_le_mul_slice`,
  `PaperLib.StarShapedSobolev.IsOrthogonalSliceConvex.sqrt_integral_pow_four_le_cs_sum`,
  `PaperLib.StarShapedSobolev.IsOrthogonalSliceConvex.sqrt_integral_pow_four_le_trace_add_grad`,
  `PaperLib.StarShapedSobolev.setIntegral_abs_pow_three_le_sqrt_mul`,
  `PaperLib.StarShapedSobolev.IsOrthogonalSliceConvex.integral_abs_pow_three_le_sqrt_mul`,
  `PaperLib.StarShapedSobolev.IsOrthogonalSliceConvex.integral_pow_three_le_sqrt_mul`:
  Payne--Schaefer two-dimensional $L^4$ trace--gradient interpolation and $L^3$ Hölder bounds.

## References

* G. Leoni, *A First Course in Sobolev Spaces*, Amer. Math. Soc., 2017 (`doi:10.1090/gsm/181`).
* V. Maz'ya, *Sobolev Spaces*, Springer, 2011 (`doi:10.1007/978-3-642-15564-2`).
* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, SIAM, 2011
  (`doi:10.1137/1.9781611972030`).
* L. C. Evans, *Partial Differential Equations*, Amer. Math. Soc., 2010 (`doi:10.1090/gsm/019`).
* T. Runst and W. Sickel, *Sobolev Spaces of Fractional Order, Nemytskij Operators, and Nonlinear
  Partial Differential Equations*, De Gruyter, 1996 (`doi:10.1515/9783110812411`).
-/

public section

noncomputable section

namespace PaperLib.StarShapedSobolev

open Filter MeasureTheory Metric Set TauCeti.PDE Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Real

/-! ### Directional and Orthogonal Slice Convexity -/

section SliceConvexity

section GeneralSliceConvex

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A subset `Ω` is slice-convex along a direction `e` if every affine line `t ↦ y + t • e`
intersects `Ω` in a convex subset of `ℝ`. -/
def IsSliceConvex (Ω : Set E) (e : E) : Prop :=
  ∀ y : E, Convex ℝ {t : ℝ | y + t • e ∈ Ω}

/-- Definitional unfolding of `IsSliceConvex`. -/
theorem isSliceConvex_def (Ω : Set E) (e : E) :
    IsSliceConvex Ω e = ∀ y : E, Convex ℝ {t : ℝ | y + t • e ∈ Ω} := by rfl

/-- Characterization of directional slice convexity `IsSliceConvex Ω e`. -/
@[grind =] theorem isSliceConvex_iff {Ω : Set E} {e : E} :
    IsSliceConvex Ω e ↔ ∀ y : E, Convex ℝ {t : ℝ | y + t • e ∈ Ω} := by rfl

/-- Every convex set is slice-convex along every direction `e`. -/
theorem isSliceConvex_of_convex {Ω : Set E} (hΩ : Convex ℝ Ω) (e : E) : IsSliceConvex Ω e := by
  intro y t₁ ht₁ t₂ ht₂ a b ha hb hab
  have hmem : a • (y + t₁ • e) + b • (y + t₂ • e) ∈ Ω := hΩ ht₁ ht₂ ha hb hab
  have heq : a • (y + t₁ • e) + b • (y + t₂ • e) = y + (a * t₁ + b * t₂) • e := by
    calc a • (y + t₁ • e) + b • (y + t₂ • e)
      _ = (a + b) • y + (a * t₁ + b * t₂) • e := by
          rw [smul_add, smul_add, add_smul, add_smul, smul_smul, smul_smul]; abel
      _ = y + (a * t₁ + b * t₂) • e := by rw [hab, one_smul]
  simpa only [Set.mem_ofPred_eq, smul_eq_mul, ← heq] using hmem

end GeneralSliceConvex

/-- Every open ball in a seminormed real vector space is slice-convex along every direction. -/
theorem isSliceConvex_ball {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) (r : ℝ) (e : E) : IsSliceConvex (ball x₀ r) e :=
  isSliceConvex_of_convex (convex_ball x₀ r) e

/-- A planar Gauss--Green domain `D` is orthogonally slice-convex with respect to an orthonormal
basis `b` of `ℝ²` if `D` satisfies `IsGaussGreenBoundaryDomain`, its interior is open, bounded,
and nonempty, and `D.interiorSet` is slice-convex along both `b 0` and `b 1`. -/
def IsOrthogonalSliceConvex (D : GaussGreenBundle 2)
    (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsGaussGreenBoundaryDomain D.interiorSet D ∧ IsOpen D.interiorSet ∧
    Bornology.IsBounded D.interiorSet ∧ D.interiorSet.Nonempty ∧
    IsSliceConvex D.interiorSet (b 0) ∧ IsSliceConvex D.interiorSet (b 1)

/-- Definitional unfolding of `IsOrthogonalSliceConvex`. -/
theorem isOrthogonalSliceConvex_def (D : GaussGreenBundle 2)
    (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsOrthogonalSliceConvex D b =
      (IsGaussGreenBoundaryDomain D.interiorSet D ∧ IsOpen D.interiorSet ∧
        Bornology.IsBounded D.interiorSet ∧ D.interiorSet.Nonempty ∧
        IsSliceConvex D.interiorSet (b 0) ∧ IsSliceConvex D.interiorSet (b 1)) := by rfl

/-- Characterization of `IsOrthogonalSliceConvex D b`. -/
@[grind =] theorem isOrthogonalSliceConvex_iff {D : GaussGreenBundle 2}
    {b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))} :
    IsOrthogonalSliceConvex D b ↔
      IsGaussGreenBoundaryDomain D.interiorSet D ∧ IsOpen D.interiorSet ∧
        Bornology.IsBounded D.interiorSet ∧ D.interiorSet.Nonempty ∧
        IsSliceConvex D.interiorSet (b 0) ∧ IsSliceConvex D.interiorSet (b 1) := by rfl

section Projections

variable {D : GaussGreenBundle 2} {b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))}

/-- An orthogonally slice-convex domain satisfies `IsGaussGreenBoundaryDomain`. -/
theorem IsOrthogonalSliceConvex.isGaussGreen (hD : IsOrthogonalSliceConvex D b) :
    IsGaussGreenBoundaryDomain D.interiorSet D := hD.1

/-- The interior set of an orthogonally slice-convex domain is open. -/
theorem IsOrthogonalSliceConvex.isOpen (hD : IsOrthogonalSliceConvex D b) :
    IsOpen D.interiorSet := hD.2.1

/-- The interior set of an orthogonally slice-convex domain is bounded. -/
theorem IsOrthogonalSliceConvex.isBounded (hD : IsOrthogonalSliceConvex D b) :
    Bornology.IsBounded D.interiorSet := hD.2.2.1

/-- The interior set of an orthogonally slice-convex domain is nonempty. -/
theorem IsOrthogonalSliceConvex.nonempty (hD : IsOrthogonalSliceConvex D b) :
    D.interiorSet.Nonempty := hD.2.2.2.1

/-- An orthogonally slice-convex domain is slice-convex along `b 0`. -/
theorem IsOrthogonalSliceConvex.sliceConvex_fst (hD : IsOrthogonalSliceConvex D b) :
    IsSliceConvex D.interiorSet (b 0) := hD.2.2.2.2.1

/-- An orthogonally slice-convex domain is slice-convex along `b 1`. -/
theorem IsOrthogonalSliceConvex.sliceConvex_snd (hD : IsOrthogonalSliceConvex D b) :
    IsSliceConvex D.interiorSet (b 1) := hD.2.2.2.2.2

/-- The boundary set of an orthogonally slice-convex domain equals `frontier D.interiorSet`. -/
theorem IsOrthogonalSliceConvex.boundarySet_eq (hD : IsOrthogonalSliceConvex D b) :
    D.boundarySet = frontier D.interiorSet :=
  (isGaussGreenBoundaryDomain_iff.mp hD.isGaussGreen).2.1

/-- The interior measure of an orthogonally slice-convex domain equals Lebesgue volume. -/
theorem IsOrthogonalSliceConvex.interiorMeasure_eq (hD : IsOrthogonalSliceConvex D b) :
    D.interiorMeasure = volume :=
  (isGaussGreenBoundaryDomain_iff.mp hD.isGaussGreen).2.2.1

/-- The outward normal of an orthogonally slice-convex domain has unit Euclidean norm on
`D.boundarySet`. -/
theorem IsOrthogonalSliceConvex.norm_outwardNormal_eq_one (hD : IsOrthogonalSliceConvex D b) :
    ∀ x ∈ D.boundarySet, ‖D.outwardNormal x‖ = 1 := by
  intro x hx; rw [hD.boundarySet_eq] at hx
  exact (isGaussGreenBoundaryDomain_iff.mp hD.isGaussGreen).2.2.2.2.2.2.1 x hx

end Projections

/-- Every open, bounded, nonempty convex Gauss--Green domain in `ℝ²` is orthogonally slice-convex
with respect to every orthonormal basis `b`. -/
theorem isOrthogonalSliceConvex_of_convex {D : GaussGreenBundle 2}
    (hgg : IsGaussGreenBoundaryDomain D.interiorSet D) (hopen : IsOpen D.interiorSet)
    (hbdd : Bornology.IsBounded D.interiorSet) (hne : D.interiorSet.Nonempty)
    (hconv : Convex ℝ D.interiorSet)
    (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsOrthogonalSliceConvex D b :=
  ⟨hgg, hopen, hbdd, hne, isSliceConvex_of_convex hconv (b 0), isSliceConvex_of_convex hconv (b 1)⟩

/-- Positive witness: every open Euclidean ball `ballGaussGreenBundle x₀ R` (`0 < R`) in `ℝ²`
is orthogonally slice-convex with respect to every orthonormal basis `b`. -/
theorem isOrthogonalSliceConvex_ball (x₀ : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R)
    (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsOrthogonalSliceConvex (ballGaussGreenBundle x₀ R) b :=
  isOrthogonalSliceConvex_of_convex
    (by simpa using isGaussGreenBoundaryDomain_ball (n := 2) (by omega) x₀ hR)
    (by simp [isOpen_ball]) (by simp [isBounded_ball])
    (by simp [nonempty_ball, hR]) (by simp [convex_ball]) b

/-- Positive witness: the canonical two-dimensional unit ball `unitBallNeumannDomain 2` is
orthogonally slice-convex with respect to every orthonormal basis `b`. -/
theorem isOrthogonalSliceConvex_unitBall
    (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsOrthogonalSliceConvex (unitBallNeumannDomain 2) b :=
  unitBallNeumannDomain_def 2 ▸ isOrthogonalSliceConvex_ball 0 zero_lt_one b

/-- Open L-shaped planar domain `(0, 1) × (0, 2) ∪ (0, 2) × (0, 1) ⊆ ℝ²`, providing a
non-convex witness that is slice-convex along both standard coordinate axes. -/
def lShapeSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < x 0 ∧ 0 < x 1 ∧ ((x 0 < 1 ∧ x 1 < 2) ∨ (x 0 < 2 ∧ x 1 < 1))}

/-- Definitional unfolding of `lShapeSet`. -/
theorem lShapeSet_def :
    lShapeSet = {x : EuclideanSpace ℝ (Fin 2) |
      0 < x 0 ∧ 0 < x 1 ∧ ((x 0 < 1 ∧ x 1 < 2) ∨ (x 0 < 2 ∧ x 1 < 1))} := by rfl

/-- Membership characterization for `lShapeSet`. -/
@[grind =] theorem mem_lShapeSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ lShapeSet ↔ 0 < x 0 ∧ 0 < x 1 ∧ ((x 0 < 1 ∧ x 1 < 2) ∨ (x 0 < 2 ∧ x 1 < 1)) := by
  rfl

/-- `lShapeSet` is slice-convex along the horizontal coordinate vector `EuclideanSpace.single 0 1`.
-/
theorem isSliceConvex_lShapeSet_fst :
    IsSliceConvex lShapeSet (EuclideanSpace.single (0 : Fin 2) 1) := by
  intro y
  have heq : {t : ℝ | y + t • EuclideanSpace.single (0 : Fin 2) 1 ∈ lShapeSet} =
      if 0 < y 1 ∧ y 1 < 1 then Ioo (-y 0) (2 - y 0)
      else if 1 ≤ y 1 ∧ y 1 < 2 then Ioo (-y 0) (1 - y 0) else ∅ := by
    ext t
    have h1 : ((1 : Fin 2) ≠ 0) := by decide
    simp only [Set.mem_ofPred_eq, mem_lShapeSet_iff, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.single_apply, Fin.isValue, ↓reduceIte, mul_one, h1, mul_zero, add_zero]
    split_ifs with hc1 hc2 <;> simp only [mem_Ioo, mem_empty_iff_false, iff_false]
    · exact ⟨fun ⟨_, _, h⟩ ↦ h.elim (fun _ ↦ ⟨by linarith, by linarith⟩)
        (fun _ ↦ ⟨by linarith, by linarith⟩),
        fun ⟨_, _⟩ ↦ ⟨by linarith, hc1.1, Or.inr ⟨by linarith, hc1.2⟩⟩⟩
    · exact ⟨fun ⟨_, _, h⟩ ↦ h.elim (fun _ ↦ ⟨by linarith, by linarith⟩)
        (fun _ ↦ ⟨by linarith, by linarith⟩),
        fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith, Or.inl ⟨by linarith, hc2.2⟩⟩⟩
    · rintro ⟨_, ht1, ⟨_, hb⟩ | ⟨_, hb⟩⟩
      · by_cases hlt : y 1 < 1
        · exact hc1 ⟨ht1, hlt⟩
        · exact hc2 ⟨not_lt.mp hlt, hb⟩
      · exact hc1 ⟨ht1, hb⟩
  rw [heq]; split_ifs <;> [exact convex_Ioo _ _; exact convex_Ioo _ _; exact convex_empty]

/-- `lShapeSet` is slice-convex along the vertical coordinate vector `EuclideanSpace.single 1 1`.
-/
theorem isSliceConvex_lShapeSet_snd :
    IsSliceConvex lShapeSet (EuclideanSpace.single (1 : Fin 2) 1) := by
  intro y
  have heq : {t : ℝ | y + t • EuclideanSpace.single (1 : Fin 2) 1 ∈ lShapeSet} =
      if 0 < y 0 ∧ y 0 < 1 then Ioo (-y 1) (2 - y 1)
      else if 1 ≤ y 0 ∧ y 0 < 2 then Ioo (-y 1) (1 - y 1) else ∅ := by
    ext t
    have h0 : ((0 : Fin 2) ≠ 1) := by decide
    simp only [Set.mem_ofPred_eq, mem_lShapeSet_iff, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.single_apply, Fin.isValue, h0, ↓reduceIte, mul_zero, add_zero, mul_one]
    split_ifs with hc1 hc2 <;> simp only [mem_Ioo, mem_empty_iff_false, iff_false]
    · exact ⟨fun ⟨_, _, h⟩ ↦ h.elim (fun _ ↦ ⟨by linarith, by linarith⟩)
        (fun _ ↦ ⟨by linarith, by linarith⟩),
        fun ⟨_, _⟩ ↦ ⟨hc1.1, by linarith, Or.inl ⟨hc1.2, by linarith⟩⟩⟩
    · exact ⟨fun ⟨_, _, h⟩ ↦ h.elim (fun _ ↦ ⟨by linarith, by linarith⟩)
        (fun _ ↦ ⟨by linarith, by linarith⟩),
        fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith, Or.inr ⟨hc2.2, by linarith⟩⟩⟩
    · rintro ⟨ht0, _, ⟨ha, _⟩ | ⟨ha, _⟩⟩
      · exact hc1 ⟨ht0, ha⟩
      · by_cases hlt : y 0 < 1
        · exact hc1 ⟨ht0, hlt⟩
        · exact hc2 ⟨not_lt.mp hlt, ha⟩
  rw [heq]; split_ifs <;> [exact convex_Ioo _ _; exact convex_Ioo _ _; exact convex_empty]

/-- `lShapeSet` is not convex: it contains `(3/2, 1/2)` and `(1/2, 3/2)` but not their midpoint
`(1, 1)`. -/
theorem not_convex_lShapeSet : ¬ Convex ℝ lShapeSet := by
  intro hconv
  let p : EuclideanSpace ℝ (Fin 2) := !₂[3 / 2, 1 / 2]
  let q : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 3 / 2]
  have hp : p ∈ lShapeSet := by
    simp only [mem_lShapeSet_iff, p, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hq : q ∈ lShapeSet := by
    simp only [mem_lShapeSet_iff, q, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hmid := hconv hp hq (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [mem_lShapeSet_iff] at hmid
  have hm0 : ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) 0 = 1 := by
    simp only [p, q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]; norm_num
  have hm1 : ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) 1 = 1 := by
    simp only [p, q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one]; norm_num
  rw [hm0, hm1] at hmid; rcases hmid with ⟨_, _, ⟨h1, _⟩ | ⟨_, h1⟩⟩ <;> linarith

/-- Negative witness: the planar annulus `ball 0 2 \ closedBall 0 1` fails directional slice
convexity along every unit vector `u`. -/
theorem not_isSliceConvex_annulus {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    ¬ IsSliceConvex (ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \ closedBall 0 1) u := by
  intro hsc
  have hmem_pos : (3 / 2 : ℝ) ∈
      {t : ℝ | (0 : EuclideanSpace ℝ (Fin 2)) + t • u ∈ ball 0 2 \ closedBall 0 1} := by
    simp only [zero_add, Set.mem_ofPred_eq, Set.mem_sdiff, mem_ball, mem_closedBall,
      dist_zero_right, norm_smul, hu, mul_one]; norm_num
  have hmem_neg : (-3 / 2 : ℝ) ∈
      {t : ℝ | (0 : EuclideanSpace ℝ (Fin 2)) + t • u ∈ ball 0 2 \ closedBall 0 1} := by
    simp only [zero_add, Set.mem_ofPred_eq, Set.mem_sdiff, mem_ball, mem_closedBall,
      dist_zero_right, norm_smul, hu, mul_one]; norm_num
  have hmid := (hsc 0) hmem_pos hmem_neg (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [Set.mem_ofPred_eq, smul_eq_mul, zero_add] at hmid
  rw [show (1 / 2 : ℝ) * (3 / 2) + (1 / 2 : ℝ) * (-3 / 2) = 0 by ring, zero_smul] at hmid
  simp at hmid

/-- Negative witness: any Gauss--Green bundle whose interior is the annulus
`ball 0 2 \ closedBall 0 1` fails `IsOrthogonalSliceConvex` for every orthonormal basis `b`. -/
theorem not_isOrthogonalSliceConvex_annulus {D : GaussGreenBundle 2}
    (hD : D.interiorSet = ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \ closedBall 0 1)
    (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    ¬ IsOrthogonalSliceConvex D b := fun hosc ↦
  not_isSliceConvex_annulus (b.norm_eq_one 0) (hD ▸ hosc.sliceConvex_fst)

end SliceConvexity

/-! ### One-Dimensional Symmetric Slice FTC -/

section OneDimSliceFTC

/-- Symmetric one-dimensional fundamental theorem of calculus bound: for `a ≤ x ≤ c`, if `f` has
derivative `f'` on `[a, c]` and `s ↦ f s * f' s` is interval-integrable on `[a, c]`, then
`f(x)² ≤ (f(a)² + f(c)²) / 2 + ∫_a^c |f(s) f'(s)| ds`. -/
theorem sq_le_half_endpoints_add_integral_abs_mul_deriv {f f' : ℝ → ℝ} {a x c : ℝ}
    (hax : a ≤ x) (hxc : x ≤ c) (hderiv : ∀ s ∈ Icc a c, HasDerivAt f (f' s) s)
    (hint : IntervalIntegrable (fun s ↦ f s * f' s) volume a c) :
    f x ^ 2 ≤ (f a ^ 2 + f c ^ 2) / 2 + ∫ s in a..c, |f s * f' s| := by
  have hhas : ∀ s ∈ Icc a c, HasDerivAt (fun t ↦ f t ^ 2) (2 * (f s * f' s)) s := fun s hs ↦ by
    simpa [mul_assoc] using (hderiv s hs).fun_pow 2
  have hax_sub : uIcc a x ⊆ Icc a c := by
    rw [uIcc_of_le hax]; exact Icc_subset_Icc_right hxc
  have hxc_sub : uIcc x c ⊆ Icc a c := by
    rw [uIcc_of_le hxc]; exact Icc_subset_Icc_left hax
  have hint_ax : IntervalIntegrable (fun s ↦ f s * f' s) volume a x :=
    hint.mono_set (by rw [uIcc_of_le (hax.trans hxc)]; exact hax_sub)
  have hint_xc : IntervalIntegrable (fun s ↦ f s * f' s) volume x c :=
    hint.mono_set (by rw [uIcc_of_le (hax.trans hxc)]; exact hxc_sub)
  have hleft_eq : f x ^ 2 - f a ^ 2 = 2 * ∫ s in a..x, f s * f' s := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hhas s (hax_sub hs)) (hint_ax.const_mul 2)]
  have hright_eq : f c ^ 2 - f x ^ 2 = 2 * ∫ s in x..c, f s * f' s := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hhas s (hxc_sub hs)) (hint_xc.const_mul 2)]
  have hleft_abs : ∫ s in a..x, f s * f' s ≤ ∫ s in a..x, |f s * f' s| :=
    (le_abs_self _).trans (intervalIntegral.abs_integral_le_integral_abs hax)
  have hright_abs : -(∫ s in x..c, f s * f' s) ≤ ∫ s in x..c, |f s * f' s| :=
    (neg_le_abs _).trans (intervalIntegral.abs_integral_le_integral_abs hxc)
  have hsplit : (∫ s in a..x, |f s * f' s|) + ∫ s in x..c, |f s * f' s| =
      ∫ s in a..c, |f s * f' s| :=
    intervalIntegral.integral_add_adjacent_intervals hint_ax.abs hint_xc.abs
  linarith

end OneDimSliceFTC

/-! ### Slice Geometry and Gauss--Green Flux Bound -/

section SliceGeometryAndFlux

/-- One-dimensional fiber `{t : ℝ | t • u + x₁ • v ∈ Ω}` of `Ω ⊆ ℝ²` along direction `u` at
transverse coordinate `x₁` along `v`. -/
def sliceFiber (Ω : Set (EuclideanSpace ℝ (Fin 2))) (u v : EuclideanSpace ℝ (Fin 2)) (x₁ : ℝ) :
    Set ℝ :=
  {t : ℝ | t • u + x₁ • v ∈ Ω}

/-- Definitional unfolding of `sliceFiber`. -/
theorem sliceFiber_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) (u v : EuclideanSpace ℝ (Fin 2))
    (x₁ : ℝ) : sliceFiber Ω u v x₁ = {t : ℝ | t • u + x₁ • v ∈ Ω} := by rfl

/-- Membership characterization for `sliceFiber`. -/
@[simp, grind =] theorem mem_sliceFiber_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u v : EuclideanSpace ℝ (Fin 2)} {x₁ t : ℝ} :
    t ∈ sliceFiber Ω u v x₁ ↔ t • u + x₁ • v ∈ Ω := by rfl

/-- Transverse projection `{x₁ : ℝ | (sliceFiber Ω u v x₁).Nonempty}` of `Ω` onto the `v`-axis
along direction `u`. -/
def sliceProj (Ω : Set (EuclideanSpace ℝ (Fin 2))) (u v : EuclideanSpace ℝ (Fin 2)) : Set ℝ :=
  {x₁ : ℝ | (sliceFiber Ω u v x₁).Nonempty}

/-- Definitional unfolding of `sliceProj`. -/
theorem sliceProj_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) (u v : EuclideanSpace ℝ (Fin 2)) :
    sliceProj Ω u v = {x₁ : ℝ | (sliceFiber Ω u v x₁).Nonempty} := by rfl

/-- Membership characterization for `sliceProj`. -/
@[grind =] theorem mem_sliceProj_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u v : EuclideanSpace ℝ (Fin 2)} {x₁ : ℝ} :
    x₁ ∈ sliceProj Ω u v ↔ ∃ t : ℝ, t • u + x₁ • v ∈ Ω := by rfl

/-- Lower slice endpoint `sInf (sliceFiber Ω u v x₁)` along direction `u` at coordinate `x₁`. -/
def sliceLower (Ω : Set (EuclideanSpace ℝ (Fin 2))) (u v : EuclideanSpace ℝ (Fin 2)) (x₁ : ℝ) :
    ℝ :=
  sInf (sliceFiber Ω u v x₁)

/-- Definitional unfolding of `sliceLower`. -/
theorem sliceLower_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) (u v : EuclideanSpace ℝ (Fin 2)) :
    sliceLower Ω u v = fun x₁ ↦ sInf (sliceFiber Ω u v x₁) := by rfl

/-- Pointwise evaluation of `sliceLower`. -/
@[grind =] theorem sliceLower_apply (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2)) (x₁ : ℝ) :
    sliceLower Ω u v x₁ = sInf (sliceFiber Ω u v x₁) := by rfl

/-- Upper slice endpoint `sSup (sliceFiber Ω u v x₁)` along direction `u` at coordinate `x₁`. -/
def sliceUpper (Ω : Set (EuclideanSpace ℝ (Fin 2))) (u v : EuclideanSpace ℝ (Fin 2)) (x₁ : ℝ) :
    ℝ :=
  sSup (sliceFiber Ω u v x₁)

/-- Definitional unfolding of `sliceUpper`. -/
theorem sliceUpper_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) (u v : EuclideanSpace ℝ (Fin 2)) :
    sliceUpper Ω u v = fun x₁ ↦ sSup (sliceFiber Ω u v x₁) := by rfl

/-- Pointwise evaluation of `sliceUpper`. -/
@[grind =] theorem sliceUpper_apply (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2)) (x₁ : ℝ) :
    sliceUpper Ω u v x₁ = sSup (sliceFiber Ω u v x₁) := by rfl

private lemma norm_sq_add_smul_of_orthonormal {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) (t s : ℝ) :
    ‖t • u + s • v‖ ^ 2 = t ^ 2 + s ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu, hv,
    mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right, huv]
  ring

/-- Every slice fiber of an open set `Ω ⊆ ℝ²` is open in `ℝ`. -/
theorem isOpen_sliceFiber {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hopen : IsOpen Ω)
    (u v : EuclideanSpace ℝ (Fin 2)) (x₁ : ℝ) : IsOpen (sliceFiber Ω u v x₁) :=
  hopen.preimage (by fun_prop)

/-- Every slice fiber of a `u`-slice-convex set `Ω ⊆ ℝ²` is convex in `ℝ`. -/
theorem convex_sliceFiber {Ω : Set (EuclideanSpace ℝ (Fin 2))} {u : EuclideanSpace ℝ (Fin 2)}
    (hslice : IsSliceConvex Ω u) (v : EuclideanSpace ℝ (Fin 2)) (x₁ : ℝ) :
    Convex ℝ (sliceFiber Ω u v x₁) := by
  have heq : sliceFiber Ω u v x₁ = {t : ℝ | x₁ • v + t • u ∈ Ω} := by
    ext t; simp [sliceFiber_def, add_comm]
  rw [heq]; exact hslice (x₁ • v)

/-- The transverse projection `sliceProj Ω u v` of an open set `Ω ⊆ ℝ²` is open in `ℝ`. -/
theorem isOpen_sliceProj {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hopen : IsOpen Ω)
    (u v : EuclideanSpace ℝ (Fin 2)) : IsOpen (sliceProj Ω u v) := by
  have heq : sliceProj Ω u v = ⋃ t : ℝ, {s : ℝ | t • u + s • v ∈ Ω} := by
    ext s; simp [mem_sliceProj_iff]
  rw [heq]; exact isOpen_iUnion fun t ↦ hopen.preimage (by fun_prop)

/-- The transverse projection `sliceProj Ω u v` of a bounded set `Ω ⊆ ℝ²` along an orthonormal
pair `(u, v)` is bounded in `ℝ`. -/
theorem isBounded_sliceProj {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hbdd : Bornology.IsBounded Ω)
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    Bornology.IsBounded (sliceProj Ω u v) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  refine isBounded_iff_forall_norm_le.mpr ⟨max R 0, fun x₁ hx₁ ↦ ?_⟩
  obtain ⟨t, ht⟩ := hx₁
  have hle : ‖t • u + x₁ • v‖ ≤ R := by simpa [dist_zero_right] using hR ht
  have hsq : x₁ ^ 2 ≤ (max R 0) ^ 2 := by
    have hnsq := norm_sq_add_smul_of_orthonormal hu hv huv t x₁
    have hRsq : ‖t • u + x₁ • v‖ ^ 2 ≤ (max R 0) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hle.trans (le_max_left R 0)) 2
    nlinarith [sq_nonneg t]
  rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg x₁) (le_max_right R 0), sq_abs]
  exact hsq

private lemma bddBelow_bddAbove_sliceFiber {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded Ω) {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) (x₁ : ℝ) :
    BddBelow (sliceFiber Ω u v x₁) ∧ BddAbove (sliceFiber Ω u v x₁) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  have hsub : sliceFiber Ω u v x₁ ⊆ Icc (-max R 0) (max R 0) := fun t ht ↦ by
    have hle : ‖t • u + x₁ • v‖ ≤ R := by simpa [dist_zero_right] using hR ht
    have hsq : t ^ 2 ≤ (max R 0) ^ 2 := by
      have hnsq := norm_sq_add_smul_of_orthonormal hu hv huv t x₁
      have hRsq : ‖t • u + x₁ • v‖ ^ 2 ≤ (max R 0) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hle.trans (le_max_left R 0)) 2
      nlinarith [sq_nonneg x₁]
    exact abs_le.mp ((sq_le_sq₀ (abs_nonneg t) (le_max_right R 0)).mp (by rwa [sq_abs]))
  exact ⟨bddBelow_Icc.mono hsub, bddAbove_Icc.mono hsub⟩

/-- On any nonempty slice fiber of a bounded open `u`-slice-convex set `Ω`, the fiber equals the
nonempty open interval `(sliceLower Ω u v x₁, sliceUpper Ω u v x₁)`. -/
theorem sliceFiber_eq_Ioo {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) (hslice : IsSliceConvex Ω u) {x₁ : ℝ}
    (hx₁ : x₁ ∈ sliceProj Ω u v) :
    sliceFiber Ω u v x₁ = Ioo (sliceLower Ω u v x₁) (sliceUpper Ω u v x₁) := by
  set S := sliceFiber Ω u v x₁
  have hS_open : IsOpen S := isOpen_sliceFiber hopen u v x₁
  have hS_conv : Convex ℝ S := convex_sliceFiber hslice v x₁
  obtain ⟨hS_bb, hS_ba⟩ := bddBelow_bddAbove_sliceFiber hbdd hu hv huv x₁
  ext t
  refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS_open t ht
    have hm : t - ε / 2 ∈ S := hball (by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    have hp : t + ε / 2 ∈ S := hball (by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    exact ⟨lt_of_le_of_lt (csInf_le hS_bb hm) (by linarith),
      lt_of_lt_of_le (by linarith) (le_csSup hS_ba hp)⟩
  · obtain ⟨t₁, ht₁, ht₁t⟩ := exists_lt_of_csInf_lt hx₁ ht.1
    obtain ⟨t₂, ht₂, htt₂⟩ := exists_lt_of_lt_csSup hx₁ ht.2
    exact hS_conv.ordConnected.out ht₁ ht₂ ⟨ht₁t.le, htt₂.le⟩

/-- For every `x₁ ∈ sliceProj Ω u v`, `sliceLower Ω u v x₁ < sliceUpper Ω u v x₁`. -/
theorem sliceLower_lt_sliceUpper {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) (hslice : IsSliceConvex Ω u) {x₁ : ℝ}
    (hx₁ : x₁ ∈ sliceProj Ω u v) :
    sliceLower Ω u v x₁ < sliceUpper Ω u v x₁ := by
  obtain ⟨t₀, ht₀⟩ := show (sliceFiber Ω u v x₁).Nonempty from hx₁
  rw [sliceFiber_eq_Ioo hopen hbdd hu hv huv hslice hx₁] at ht₀
  exact ht₀.1.trans ht₀.2

private lemma sliceEndpoint_mem_frontier {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) (hslice : IsSliceConvex Ω u) {x₁ : ℝ}
    (hx₁ : x₁ ∈ sliceProj Ω u v) (isUpper : Bool) :
    (if isUpper then sliceUpper Ω u v x₁ else sliceLower Ω u v x₁) • u + x₁ • v ∈
      frontier Ω := by
  have hIoo := sliceFiber_eq_Ioo hopen hbdd hu hv huv hslice hx₁
  have hlt := sliceLower_lt_sliceUpper hopen hbdd hu hv huv hslice hx₁
  set a := sliceLower Ω u v x₁; set c := sliceUpper Ω u v x₁
  let seq : ℕ → ℝ := fun k ↦
    if isUpper then c - (c - a) / ((k : ℝ) + 2) else a + (c - a) / ((k : ℝ) + 2)
  have hdiv : Tendsto (fun k : ℕ ↦ (c - a) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hmem : ∀ k : ℕ, seq k • u + x₁ • v ∈ Ω := fun k ↦ by
    change seq k ∈ sliceFiber Ω u v x₁; rw [hIoo]
    have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpos : 0 < (c - a) / ((k : ℝ) + 2) := div_pos (sub_pos.mpr hlt) (by linarith)
    have hlt_ca : (c - a) / ((k : ℝ) + 2) < c - a := div_lt_self (sub_pos.mpr hlt) hk
    cases isUpper <;> simp only [seq, Bool.false_eq_true, ↓reduceIte, mem_Ioo] <;>
      exact ⟨by linarith, by linarith⟩
  have htend : Tendsto (fun k : ℕ ↦ seq k • u + x₁ • v) atTop
      (𝓝 ((if isUpper then c else a) • u + x₁ • v)) := by
    refine ((Tendsto.smul_const ?_ u).add tendsto_const_nhds)
    cases isUpper <;> simp only [seq, Bool.false_eq_true, ↓reduceIte]
    · simpa using tendsto_const_nhds.add hdiv
    · simpa using tendsto_const_nhds.sub hdiv
  rw [hopen.frontier_eq]
  refine ⟨mem_closure_iff_seq_limit.mpr ⟨_, hmem, htend⟩, fun hx ↦ ?_⟩
  change (if isUpper then c else a) ∈ sliceFiber Ω u v x₁ at hx
  rw [hIoo] at hx; cases isUpper <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx <;>
    linarith [hx.1, hx.2]

/-- For every `x₁ ∈ sliceProj Ω u v`, the lower slice endpoint lies in `frontier Ω`. -/
theorem sliceLower_mem_frontier {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) (hslice : IsSliceConvex Ω u) {x₁ : ℝ}
    (hx₁ : x₁ ∈ sliceProj Ω u v) :
    sliceLower Ω u v x₁ • u + x₁ • v ∈ frontier Ω :=
  sliceEndpoint_mem_frontier hopen hbdd hu hv huv hslice hx₁ false

/-- For every `x₁ ∈ sliceProj Ω u v`, the upper slice endpoint lies in `frontier Ω`. -/
theorem sliceUpper_mem_frontier {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) (hslice : IsSliceConvex Ω u) {x₁ : ℝ}
    (hx₁ : x₁ ∈ sliceProj Ω u v) :
    sliceUpper Ω u v x₁ • u + x₁ • v ∈ frontier Ω :=
  sliceEndpoint_mem_frontier hopen hbdd hu hv huv hslice hx₁ true

private lemma measurableSet_slice_endpoint_union {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hopen : IsOpen Ω) {u v : EuclideanSpace ℝ (Fin 2)} {P : ℚ → Prop} {Q : Prop} :
    MeasurableSet ((sliceProj Ω u v ∩ ⋃ q : {q : ℚ // P q}, {x₁ : ℝ | (q : ℝ) • u + x₁ • v ∈ Ω}) ∪
      ((sliceProj Ω u v)ᶜ ∩ {_x₁ : ℝ | Q})) := by
  have hproj := (isOpen_sliceProj hopen u v).measurableSet
  exact (hproj.inter (MeasurableSet.iUnion fun _ ↦
    (hopen.preimage (by fun_prop)).measurableSet)).union
    (hproj.compl.inter (MeasurableSet.const Q))

/-- The lower slice endpoint map `sliceLower Ω u v : ℝ → ℝ` is Borel-measurable. -/
theorem measurable_sliceLower {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) (hslice : IsSliceConvex Ω u) :
    Measurable (sliceLower Ω u v) := by
  refine measurable_of_Iio fun r ↦ ?_
  have heq : sliceLower Ω u v ⁻¹' Iio r =
      (sliceProj Ω u v ∩ ⋃ q : {q : ℚ // (q : ℝ) < r}, {x₁ : ℝ | (q : ℝ) • u + x₁ • v ∈ Ω}) ∪
        ((sliceProj Ω u v)ᶜ ∩ {_x₁ : ℝ | (0 : ℝ) < r}) := by
    ext x₁
    simp only [mem_preimage, mem_Iio, mem_union, mem_inter_iff, mem_iUnion, mem_compl_iff,
      mem_ofPred_eq]
    by_cases hx₁ : x₁ ∈ sliceProj Ω u v
    · have hIoo := sliceFiber_eq_Ioo hopen hbdd hu hv huv hslice hx₁
      have hlt := sliceLower_lt_sliceUpper hopen hbdd hu hv huv hslice hx₁
      refine ⟨fun hr ↦ Or.inl ⟨hx₁, ?_⟩, fun h ↦ h.elim (fun ⟨_, ⟨q, hqr⟩, hqmem⟩ ↦ ?_)
        (fun ⟨hnot, _⟩ ↦ absurd hx₁ hnot)⟩
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hr hlt)
        refine ⟨⟨q, hq2.trans_le (min_le_left _ _)⟩, ?_⟩
        change (q : ℝ) ∈ sliceFiber Ω u v x₁; rw [hIoo]
        exact ⟨hq1, hq2.trans_le (min_le_right _ _)⟩
      · change (q : ℝ) ∈ sliceFiber Ω u v x₁ at hqmem; rw [hIoo] at hqmem
        exact hqmem.1.trans hqr
    · have h0 : sliceLower Ω u v x₁ = 0 := by
        simp [sliceLower_apply, Set.not_nonempty_iff_eq_empty.mp hx₁]
      rw [h0]; exact ⟨fun hr ↦ Or.inr ⟨hx₁, hr⟩, fun h ↦ h.elim (fun ⟨hm, _⟩ ↦ absurd hm hx₁) (·.2)⟩
  rw [heq]; exact measurableSet_slice_endpoint_union hopen

/-- The upper slice endpoint map `sliceUpper Ω u v : ℝ → ℝ` is Borel-measurable. -/
theorem measurable_sliceUpper {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) (hslice : IsSliceConvex Ω u) :
    Measurable (sliceUpper Ω u v) := by
  refine measurable_of_Ioi fun r ↦ ?_
  have heq : sliceUpper Ω u v ⁻¹' Ioi r =
      (sliceProj Ω u v ∩ ⋃ q : {q : ℚ // r < (q : ℝ)}, {x₁ : ℝ | (q : ℝ) • u + x₁ • v ∈ Ω}) ∪
        ((sliceProj Ω u v)ᶜ ∩ {_x₁ : ℝ | r < (0 : ℝ)}) := by
    ext x₁
    simp only [mem_preimage, mem_Ioi, mem_union, mem_inter_iff, mem_iUnion, mem_compl_iff,
      mem_ofPred_eq]
    by_cases hx₁ : x₁ ∈ sliceProj Ω u v
    · have hIoo := sliceFiber_eq_Ioo hopen hbdd hu hv huv hslice hx₁
      have hlt := sliceLower_lt_sliceUpper hopen hbdd hu hv huv hslice hx₁
      refine ⟨fun hr ↦ Or.inl ⟨hx₁, ?_⟩, fun h ↦ h.elim (fun ⟨_, ⟨q, hrq⟩, hqmem⟩ ↦ ?_)
        (fun ⟨hnot, _⟩ ↦ absurd hx₁ hnot)⟩
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hr hlt)
        refine ⟨⟨q, (le_max_left _ _).trans_lt hq1⟩, ?_⟩
        change (q : ℝ) ∈ sliceFiber Ω u v x₁; rw [hIoo]
        exact ⟨(le_max_right _ _).trans_lt hq1, hq2⟩
      · change (q : ℝ) ∈ sliceFiber Ω u v x₁ at hqmem; rw [hIoo] at hqmem
        exact hrq.trans hqmem.2
    · have h0 : sliceUpper Ω u v x₁ = 0 := by
        simp [sliceUpper_apply, Set.not_nonempty_iff_eq_empty.mp hx₁]
      rw [h0]; exact ⟨fun hr ↦ Or.inr ⟨hx₁, hr⟩, fun h ↦ h.elim (fun ⟨hm, _⟩ ↦ absurd hm hx₁) (·.2)⟩
  rw [heq]; exact measurableSet_slice_endpoint_union hopen

/-- For a continuous function `g`, the sum of `g` at the lower and upper slice endpoints is
integrable over the transverse projection `sliceProj Ω u v`. -/
theorem integrableOn_sliceProj_endpoints {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) (hslice : IsSliceConvex Ω u)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : Continuous g) :
    IntegrableOn (fun x₁ ↦ g (sliceLower Ω u v x₁ • u + x₁ • v) +
        g (sliceUpper Ω u v x₁ • u + x₁ • v)) (sliceProj Ω u v) volume := by
  have hproj_bdd := isBounded_sliceProj hbdd hu hv huv
  have : IsFiniteMeasure (volume.restrict (sliceProj Ω u v)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hproj_bdd.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  have hmeas_l : Measurable fun x₁ ↦ g (sliceLower Ω u v x₁ • u + x₁ • v) :=
    hg.measurable.comp (((measurable_sliceLower hopen hbdd hu hv huv hslice).smul_const u).add
      (measurable_id.smul_const v))
  have hmeas_u : Measurable fun x₁ ↦ g (sliceUpper Ω u v x₁ • u + x₁ • v) :=
    hg.measurable.comp (((measurable_sliceUpper hopen hbdd hu hv huv hslice).smul_const u).add
      (measurable_id.smul_const v))
  refine Integrable.mono' (integrable_const (2 * |C|)) (hmeas_l.add hmeas_u).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (isOpen_sliceProj hopen u v).measurableSet] with x₁ hx₁
  have hl_bd : |g (sliceLower Ω u v x₁ • u + x₁ • v)| ≤ |C| :=
    (hC _ (frontier_subset_closure
      (sliceLower_mem_frontier hopen hbdd hu hv huv hslice hx₁))).trans (le_abs_self C)
  have hu_bd : |g (sliceUpper Ω u v x₁ • u + x₁ • v)| ≤ |C| :=
    (hC _ (frontier_subset_closure
      (sliceUpper_mem_frontier hopen hbdd hu hv huv hslice hx₁))).trans (le_abs_self C)
  rw [Real.norm_eq_abs]; exact (abs_add_le _ _).trans (by linarith)

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

private lemma integrableOn_continuous_bounded {Ω : Set E2} (hbdd : Bornology.IsBounded Ω)
    {f : E2 → ℝ} (hf : Continuous f) : IntegrableOn f Ω volume :=
  (hf.continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure

private def basisProdEquiv (b : OrthonormalBasis (Fin 2) ℝ E2) : E2 ≃ᵐ ℝ × ℝ :=
  b.measurableEquiv.trans
    ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow)

private lemma measurePreserving_basisProdEquiv (b : OrthonormalBasis (Fin 2) ℝ E2) :
    MeasurePreserving (basisProdEquiv b) volume volume :=
  ((volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))).comp
    b.measurePreserving_measurableEquiv

private lemma basisProdEquiv_symm_apply (b : OrthonormalBasis (Fin 2) ℝ E2) (p : ℝ × ℝ) :
    (basisProdEquiv b).symm p = p.1 • b 0 + p.2 • b 1 := by
  change b.repr.symm (WithLp.toLp 2 ![p.1, p.2]) = p.1 • b 0 + p.2 • b 1
  rw [← b.sum_repr_symm, Fin.sum_univ_two]; simp

private lemma slice_fubini_integral (b : OrthonormalBasis (Fin 2) ℝ E2) {Ω : Set E2}
    (hΩ : MeasurableSet Ω) {f : E2 → ℝ} (hf : IntegrableOn f Ω volume) :
    IntegrableOn (fun x₁ ↦ ∫ t in sliceFiber Ω (b 0) (b 1) x₁, f (t • b 0 + x₁ • b 1))
      (sliceProj Ω (b 0) (b 1)) volume ∧
      ∫ x₁ in sliceProj Ω (b 0) (b 1),
          ∫ t in sliceFiber Ω (b 0) (b 1) x₁, f (t • b 0 + x₁ • b 1) =
        ∫ x in Ω, f x := by
  let e := basisProdEquiv b
  have hmp := (measurePreserving_basisProdEquiv b).symm
  have hpre_eq : e.symm ⁻¹' Ω = {p : ℝ × ℝ | p.1 ∈ sliceFiber Ω (b 0) (b 1) p.2} := by
    ext p; simp [mem_sliceFiber_iff, e, basisProdEquiv_symm_apply]
  have hpre_meas : MeasurableSet (e.symm ⁻¹' Ω) := e.symm.measurable hΩ
  have hf_pre : IntegrableOn (f ∘ e.symm) (e.symm ⁻¹' Ω) volume :=
    (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hf
  have hf_ind : Integrable ((e.symm ⁻¹' Ω).indicator (f ∘ e.symm)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact (integrable_indicator_iff hpre_meas).mpr hf_pre
  have houter_swap := hf_ind.swap.integral_prod_left
  have hinner_eq : ∀ x₁ : ℝ,
      (∫ t : ℝ, (e.symm ⁻¹' Ω).indicator (f ∘ e.symm) (t, x₁)) =
        ∫ t in sliceFiber Ω (b 0) (b 1) x₁, f (t • b 0 + x₁ • b 1) := fun x₁ ↦ by
    have hslice_meas : MeasurableSet (sliceFiber Ω (b 0) (b 1) x₁) :=
      hΩ.preimage ((measurable_id.smul_const (b 0)).add_const (x₁ • b 1))
    rw [← integral_indicator hslice_meas]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases ht : t ∈ sliceFiber Ω (b 0) (b 1) x₁
    · have hmem : (t, x₁) ∈ e.symm ⁻¹' Ω := by rw [hpre_eq]; exact ht
      simp [Set.indicator_of_mem hmem, Set.indicator_of_mem ht, e, basisProdEquiv_symm_apply]
    · have hnot : (t, x₁) ∉ e.symm ⁻¹' Ω := by rw [hpre_eq]; exact ht
      simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem ht]
  have hprod_eq : ∫ x₁ : ℝ, (∫ t in sliceFiber Ω (b 0) (b 1) x₁, f (t • b 0 + x₁ • b 1)) =
      ∫ x in Ω, f x := by
    have hs1 : (∫ x₁ : ℝ, ∫ t in sliceFiber Ω (b 0) (b 1) x₁, f (t • b 0 + x₁ • b 1)) =
        ∫ x₁ : ℝ, ∫ t : ℝ, (e.symm ⁻¹' Ω).indicator (f ∘ e.symm) (t, x₁) :=
      integral_congr_ae (ae_of_all _ fun x₁ ↦ (hinner_eq x₁).symm)
    rw [hs1, ← integral_prod_symm _ hf_ind, ← Measure.volume_eq_prod,
      integral_indicator hpre_meas, ← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding]
    rfl
  refine ⟨(houter_swap.congr (ae_of_all _ fun x₁ ↦ hinner_eq x₁)).integrableOn, ?_⟩
  rw [← hprod_eq]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x₁ hx₁ ↦ ?_
  simp [Set.not_nonempty_iff_eq_empty.mp hx₁]

private lemma fderivDivergence_smul_const {H : E2 → ℝ} (u x : E2)
    (hH : DifferentiableAt ℝ H x) :
    fderivDivergence (fun y ↦ H y • u) x = fderiv ℝ H x u := by
  rw [fderivDivergence_apply]
  have hterm : ∀ j : Fin 2,
      fderiv ℝ (fun y ↦ (H y • u) j) x (EuclideanSpace.single j 1) =
        u j * fderiv ℝ H x (EuclideanSpace.single j 1) := fun j ↦ by
    have heq : (fun y ↦ (H y • u) j) = fun y ↦ u j * H y := funext fun y ↦ by simp [mul_comm]
    rw [heq, fderiv_const_mul hH, smul_apply, smul_eq_mul]
  simp_rw [hterm, ← smul_eq_mul, ← map_smul, ← map_sum]
  congr 1; ext j; fin_cases j <;> simp [Fin.sum_univ_two]

private lemma setIntegral_fderivDivergence_smul_eq (b : OrthonormalBasis (Fin 2) ℝ E2)
    {Ω : Set E2} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hslice : IsSliceConvex Ω (b 0))
    {H : E2 → ℝ} (hH : ContDiff ℝ 1 H) :
    ∫ x in Ω, fderivDivergence (fun y ↦ H y • b 0) x =
      ∫ x₁ in sliceProj Ω (b 0) (b 1),
        (H (sliceUpper Ω (b 0) (b 1) x₁ • b 0 + x₁ • b 1) -
          H (sliceLower Ω (b 0) (b 1) x₁ • b 0 + x₁ • b 1)) := by
  have hu := b.norm_eq_one 0; have hv := b.norm_eq_one 1
  have huv := b.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
  have hdiff : Differentiable ℝ H := hH.differentiable one_ne_zero
  have hdiv_eq : ∀ x, fderivDivergence (fun y ↦ H y • b 0) x = fderiv ℝ H x (b 0) :=
    fun x ↦ fderivDivergence_smul_const (b 0) x (hdiff x)
  have hdiv_cont : Continuous (fderivDivergence (fun y ↦ H y • b 0)) := by
    rw [show fderivDivergence (fun y ↦ H y • b 0) = fun x ↦ fderiv ℝ H x (b 0) from funext hdiv_eq]
    exact (hH.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint := integrableOn_continuous_bounded hbdd hdiv_cont
  rw [← (slice_fubini_integral b hopen.measurableSet hint).2]
  refine setIntegral_congr_fun (isOpen_sliceProj hopen (b 0) (b 1)).measurableSet fun x₁ hx₁ ↦ ?_
  rw [sliceFiber_eq_Ioo hopen hbdd hu hv huv hslice hx₁]
  have hlt := sliceLower_lt_sliceUpper hopen hbdd hu hv huv hslice hx₁
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt.le]
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ H (s • b 0 + x₁ • b 1))
      (fderivDivergence (fun y ↦ H y • b 0) (t • b 0 + x₁ • b 1)) t := fun t ↦ by
    rw [hdiv_eq]
    have haff : HasDerivAt (fun s : ℝ ↦ s • b 0 + x₁ • b 1) (b 0) t := by
      simpa using ((hasDerivAt_id t).smul_const (b 0)).add_const (x₁ • b 1)
    exact (hdiff _).hasFDerivAt.comp_hasDerivAt t haff
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hline t)
    ((hdiv_cont.comp (by fun_prop)).intervalIntegrable _ _)

private lemma exists_compact_exhaustion_open_bounded {U : Set ℝ} (hopen : IsOpen U)
    (hbdd : Bornology.IsBounded U) :
    ∃ K : ℕ → Set ℝ, (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ U) ∧ Monotone K ∧
      ⋃ n, K n = U := by
  let K : ℕ → Set ℝ := fun n ↦ closure U ∩ ⋂ y ∈ Uᶜ, (ball y (1 / ((n : ℝ) + 1)))ᶜ
  have hKsub : ∀ n, K n ⊆ U := fun n x hx ↦ by
    by_contra hxU
    have hball : x ∈ (ball x (1 / ((n : ℝ) + 1)))ᶜ := (mem_iInter₂.mp hx.2) x hxU
    simp only [mem_compl_iff, mem_ball, dist_self] at hball
    exact hball (one_div_pos.mpr (by positivity))
  refine ⟨K, fun n ↦ hbdd.isCompact_closure.inter_right
      (isClosed_biInter fun y _ ↦ isOpen_ball.isClosed_compl),
    hKsub, fun m n hmn x hx ↦ ?_, ?_⟩
  · refine ⟨hx.1, mem_iInter₂.mpr fun y hy ↦ ?_⟩
    have hm := (mem_iInter₂.mp hx.2) y hy
    simp only [mem_compl_iff, mem_ball] at hm ⊢
    exact fun hlt ↦ hm (hlt.trans_le (one_div_le_one_div_of_le (by positivity) (by gcongr)))
  · ext x; simp only [mem_iUnion]
    refine ⟨fun ⟨n, hn⟩ ↦ hKsub n hn, fun hx ↦ ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    refine ⟨n, subset_closure hx, mem_iInter₂.mpr fun y hy ↦ ?_⟩
    simp only [mem_compl_iff, mem_ball]
    intro hlt; rw [dist_comm] at hlt; exact hy (hball (mem_ball.mpr (hlt.trans hn)))

private lemma exists_cutoff_and_midpoint_on_compact {Ω : Set E2} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {u v : E2} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫_ℝ = 0) (hslice : IsSliceConvex Ω u) {K : Set ℝ} (hKc : IsCompact K)
    (hKne : K.Nonempty) (hKsub : K ⊆ sliceProj Ω u v) :
    ∃ (θ m : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ m ∧
      (∀ s, 0 ≤ θ s ∧ θ s ≤ 1) ∧ EqOn θ 1 K ∧
      (∀ s, θ s ≠ 0 → sliceLower Ω u v s < m s - δ ∧ m s + δ < sliceUpper Ω u v s) := by
  classical
  let Φ : ℝ × ℝ → E2 := fun p ↦ p.1 • u + p.2 • v
  have hΦ_open : IsOpen (Φ ⁻¹' Ω) := hopen.preimage (by fun_prop)
  have hbox : ∀ c : K, ∃ (m_c r_c : ℝ), 0 < r_c ∧
      ∀ t ∈ Icc (m_c - 2 * r_c) (m_c + 2 * r_c),
        ∀ s ∈ Icc (c.1 - 2 * r_c) (c.1 + 2 * r_c), t • u + s • v ∈ Ω := by
    intro c
    obtain ⟨m_c, hm_c⟩ := hKsub c.2
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΦ_open (m_c, c.1) hm_c
    refine ⟨m_c, ε / 3, by positivity, fun t ht s hs ↦ ?_⟩
    change (t, s) ∈ Φ ⁻¹' Ω; refine hball (Metric.mem_ball.mpr ?_)
    rw [Prod.dist_eq, max_lt_iff]; rw [mem_Icc] at ht hs
    exact ⟨by rw [Real.dist_eq, abs_lt]; constructor <;> linarith,
      by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
  choose mc rc hrc_pos hrc_box using hbox
  have hcov : K ⊆ ⋃ c : K, ball c.1 (rc c) := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hrc_pos ⟨x, hx⟩)⟩
  obtain ⟨t, ht_cov⟩ := hKc.elim_finite_subcover (fun c : K ↦ ball c.1 (rc c))
    (fun _ ↦ isOpen_ball) hcov
  have ht_ne : t.Nonempty := by
    obtain ⟨x, hx⟩ := hKne; obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (ht_cov hx); exact ⟨i, hi⟩
  let δ : ℝ := t.inf' ht_ne rc
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff ht_ne).mpr fun i _ ↦ hrc_pos i
  have hδ_le : ∀ i ∈ t, δ ≤ rc i := fun i hi ↦ Finset.inf'_le rc hi
  let β : K → ContDiffBump (0 : ℝ) := fun i ↦
    ⟨rc i, 3 * rc i / 2, hrc_pos i, by linarith [hrc_pos i]⟩
  let S : ℝ → ℝ := fun s ↦ ∑ i ∈ t, β i (s - i.1)
  have hS_smooth : ContDiff ℝ ∞ S :=
    ContDiff.sum fun i _ ↦ (β i).contDiff.comp (contDiff_id.sub contDiff_const)
  have hS_nonneg : ∀ s, 0 ≤ S s := fun s ↦ Finset.sum_nonneg fun i _ ↦ (β i).nonneg
  let D : ℝ → ℝ := fun s ↦ S s + Real.smoothTransition (1 - 2 * S s)
  have hD_smooth : ContDiff ℝ ∞ D := hS_smooth.add
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul hS_smooth)))
  have hD_pos : ∀ s, 0 < D s := fun s ↦ by
    dsimp only [D]
    by_cases hhalf : 1 / 2 ≤ S s
    · linarith [Real.smoothTransition.nonneg (1 - 2 * S s)]
    · linarith [Real.smoothTransition.pos_of_pos (by linarith : 0 < 1 - 2 * S s), hS_nonneg s]
  let θ : ℝ → ℝ := fun s ↦ Real.smoothTransition (2 * S s - 1)
  let m : ℝ → ℝ := fun s ↦ ∑ i ∈ t, (β i (s - i.1) / D s) * mc i
  refine ⟨θ, m, δ, hδ_pos,
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul hS_smooth).sub contDiff_const),
    ContDiff.sum fun i _ ↦ (((β i).contDiff.comp (contDiff_id.sub contDiff_const)).div
      hD_smooth (fun s ↦ (hD_pos s).ne')).mul contDiff_const,
    fun s ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun s hs ↦ ?_, fun s hθs ↦ ?_⟩
  · obtain ⟨i₀, hi₀, hmem⟩ := mem_iUnion₂.mp (ht_cov hs)
    have hbi : β i₀ (s - i₀.1) = 1 := (β i₀).one_of_mem_closedBall (by
      rw [mem_closedBall, Real.dist_eq, sub_zero]
      rw [mem_ball, Real.dist_eq] at hmem; exact hmem.le)
    have hS1 : 1 ≤ S s := hbi ▸ Finset.single_le_sum (fun i _ ↦ (β i).nonneg' (s - i.1)) hi₀
    exact Real.smoothTransition.one_of_one_le (by linarith)
  · have hpos_arg : 0 < 2 * S s - 1 := by
      by_contra! hle; exact hθs (Real.smoothTransition.zero_of_nonpos hle)
    have hD_eq : D s = S s := by
      dsimp only [D]; rw [Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]
    let t' := t.filter (fun i ↦ β i (s - i.1) ≠ 0)
    have ht'_sum : ∑ i ∈ t', β i (s - i.1) = S s :=
      Finset.sum_filter_of_ne fun _ _ hi ↦ hi
    have hw_sum : ∑ i ∈ t', (β i (s - i.1) / D s) = 1 := by
      rw [← Finset.sum_div, ht'_sum, hD_eq, div_self (by linarith)]
    have hm_eq : m s = ∑ i ∈ t', (β i (s - i.1) / D s) * mc i :=
      (Finset.sum_filter_of_ne (s := t) (p := fun i ↦ β i (s - i.1) ≠ 0)
        (f := fun i ↦ (β i (s - i.1) / D s) * mc i) fun i _ hi ↦ fun hz ↦ hi (by simp [hz])).symm
    have hfib_sub : ∀ h ∈ Icc (-δ) δ, m s + h ∈ sliceFiber Ω u v s := fun h hh ↦ by
      have hmem_i : ∀ i ∈ t', mc i + h ∈ sliceFiber Ω u v s := fun i hi ↦ by
        have hit : i ∈ t := (Finset.mem_filter.mp hi).1
        have hs_dist : |s - i.1| < 3 * rc i / 2 := by
          by_contra! hge
          exact (Finset.mem_filter.mp hi).2
            ((β i).zero_of_le_dist (by simpa [Real.dist_eq] using hge))
        rw [abs_lt] at hs_dist; rw [mem_Icc] at hh
        exact hrc_box i (mc i + h) ⟨by linarith [hδ_le i hit], by linarith [hδ_le i hit]⟩
          s ⟨by linarith [hrc_pos i], by linarith [hrc_pos i]⟩
      have hcomb := (convex_sliceFiber hslice v s).sum_mem
        (fun i _ ↦ div_nonneg (β i).nonneg (hD_pos s).le) hw_sum hmem_i
      have hcomb_eq : (∑ i ∈ t', (β i (s - i.1) / D s) • (mc i + h)) = m s + h := by
        simp only [smul_eq_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum,
          one_mul, ← hm_eq]
      rwa [hcomb_eq] at hcomb
    have hs_proj : s ∈ sliceProj Ω u v :=
      ⟨m s, by simpa using hfib_sub 0 ⟨by linarith, by linarith⟩⟩
    have hIoo := sliceFiber_eq_Ioo hopen hbdd hu hv huv hslice hs_proj
    have hlo : m s - δ ∈ sliceFiber Ω u v s := by
      simpa [sub_eq_add_neg] using hfib_sub (-δ) ⟨le_rfl, by linarith⟩
    have hhi : m s + δ ∈ sliceFiber Ω u v s := hfib_sub δ ⟨by linarith, le_rfl⟩
    rw [hIoo] at hlo hhi; exact ⟨hlo.1, hhi.2⟩

private lemma integrableOn_cutoff_mul_endpoint {Ω : Set E2} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {u v : E2} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫_ℝ = 0) (hslice : IsSliceConvex Ω u) {g : E2 → ℝ} (hg : ContDiff ℝ 1 g)
    (hg_nonneg : ∀ x ∈ Ω, 0 ≤ g x) {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hθ_bd : ∀ s, 0 ≤ θ s ∧ θ s ≤ 1)
    (hproj_int : IntegrableOn (fun x₁ ↦ g (sliceLower Ω u v x₁ • u + x₁ • v) +
        g (sliceUpper Ω u v x₁ • u + x₁ • v)) (sliceProj Ω u v) volume)
    (isUpper : Bool) :
    IntegrableOn (fun x₁ ↦ θ x₁ *
        g ((if isUpper then sliceUpper Ω u v x₁ else sliceLower Ω u v x₁) • u + x₁ • v))
      (sliceProj Ω u v) volume := by
  have hm_ep : Measurable fun x₁ ↦
      (if isUpper then sliceUpper Ω u v x₁ else sliceLower Ω u v x₁) • u + x₁ • v := by
    have hm_s : Measurable fun x₁ ↦
        if isUpper then sliceUpper Ω u v x₁ else sliceLower Ω u v x₁ := by
      cases isUpper
      · exact measurable_sliceLower hopen hbdd hu hv huv hslice
      · exact measurable_sliceUpper hopen hbdd hu hv huv hslice
    exact (hm_s.smul_const u).add (measurable_id.smul_const v)
  refine Integrable.mono' hproj_int
    (hθ.measurable.mul (hg.continuous.measurable.comp hm_ep)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (isOpen_sliceProj hopen u v).measurableSet] with x₁ hx₁
  have hg_cl : ∀ x ∈ closure Ω, 0 ≤ g x :=
    (isClosed_le continuous_const hg.continuous).closure_subset_iff.mpr hg_nonneg
  have hg_l : 0 ≤ g (sliceLower Ω u v x₁ • u + x₁ • v) :=
    hg_cl _ (frontier_subset_closure (sliceLower_mem_frontier hopen hbdd hu hv huv hslice hx₁))
  have hg_u : 0 ≤ g (sliceUpper Ω u v x₁ • u + x₁ • v) :=
    hg_cl _ (frontier_subset_closure (sliceUpper_mem_frontier hopen hbdd hu hv huv hslice hx₁))
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hθ_bd x₁).1]
  cases isUpper
  · simp only [Bool.false_eq_true, ↓reduceIte, abs_of_nonneg hg_l]; nlinarith [(hθ_bd x₁).2]
  · simp only [↓reduceIte, abs_of_nonneg hg_u]; nlinarith [(hθ_bd x₁).2]

private lemma integrableOn_boundary_mul_abs_inner {D : GaussGreenBundle 2}
    (hgg : IsGaussGreenBoundaryDomain D.interiorSet D) (hbdd : Bornology.IsBounded D.interiorSet)
    {u : E2} (hu : ‖u‖ = 1) {g : E2 → ℝ} (hg : Continuous g) :
    IntegrableOn (fun x ↦ g x * |⟪u, D.outwardNormal x⟫_ℝ|)
      (frontier D.interiorSet) D.boundaryMeasure := by
  have : IsFiniteMeasure D.boundaryMeasure := (isGaussGreenBoundaryDomain_iff.mp hgg).2.2.2.1
  have hmeas_ν : Measurable D.outwardNormal := (isGaussGreenBoundaryDomain_iff.mp hgg).2.2.2.2.2.1
  have hunit_ν := (isGaussGreenBoundaryDomain_iff.mp hgg).2.2.2.2.2.2.1
  obtain ⟨C, hC⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  have hmeas : Measurable fun x ↦ g x * |⟪u, D.outwardNormal x⟫_ℝ| :=
    hg.measurable.mul (continuous_abs.measurable.comp
      ((continuous_inner (𝕜 := ℝ)).measurable.comp (measurable_const.prodMk hmeas_ν)))
  refine Integrable.mono' (integrable_const |C|) hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
  have hg_bd : |g x| ≤ |C| := by
    simpa [Real.norm_eq_abs] using (hC x (frontier_subset_closure hx)).trans (le_abs_self C)
  have hinn : |⟪u, D.outwardNormal x⟫_ℝ| ≤ 1 := by
    have := norm_inner_le_norm (𝕜 := ℝ) u (D.outwardNormal x)
    rwa [hu, hunit_ν x hx, mul_one, Real.norm_eq_abs] at this
  rw [Real.norm_eq_abs, abs_mul, abs_abs]
  exact (mul_le_mul hg_bd hinn (abs_nonneg _) (abs_nonneg _)).trans_eq (mul_one _)

private lemma sliceFlux_cutoff_step {D : GaussGreenBundle 2}
    (hgg : IsGaussGreenBoundaryDomain D.interiorSet D) (hopen : IsOpen D.interiorSet)
    (hbdd : Bornology.IsBounded D.interiorSet) (b : OrthonormalBasis (Fin 2) ℝ E2)
    (hslice : IsSliceConvex D.interiorSet (b 0)) {g : E2 → ℝ} (hg : ContDiff ℝ 1 g)
    (hg_nonneg : ∀ x ∈ D.interiorSet, 0 ≤ g x) {θ m : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hθ_smooth : ContDiff ℝ ∞ θ) (hm_smooth : ContDiff ℝ ∞ m)
    (hθ_bd : ∀ s, 0 ≤ θ s ∧ θ s ≤ 1)
    (hθ_supp : ∀ s, θ s ≠ 0 →
      sliceLower D.interiorSet (b 0) (b 1) s < m s - δ ∧
        m s + δ < sliceUpper D.interiorSet (b 0) (b 1) s) :
    ∫ x₁ in sliceProj D.interiorSet (b 0) (b 1),
        θ x₁ * (g (sliceLower D.interiorSet (b 0) (b 1) x₁ • b 0 + x₁ • b 1) +
          g (sliceUpper D.interiorSet (b 0) (b 1) x₁ • b 0 + x₁ • b 1)) ≤
      ∫ x in frontier D.interiorSet, g x * |⟪b 0, D.outwardNormal x⟫_ℝ| ∂D.boundaryMeasure := by
  let Ω := D.interiorSet; let u := b 0; let v := b 1
  have hu : ‖u‖ = 1 := b.norm_eq_one 0; have hv : ‖v‖ = 1 := b.norm_eq_one 1
  have huv : ⟪u, v⟫_ℝ = 0 := b.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
  let ψ : ℝ → ℝ := fun t ↦ Real.smoothTransition ((t + δ) / (2 * δ))
  have hψ_smooth : ContDiff ℝ ∞ ψ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const (2 * δ))
  have hψ_zero : ∀ t, t ≤ -δ → ψ t = 0 := fun t ht ↦ Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hψ_one : ∀ t, δ ≤ t → ψ t = 1 := fun t ht ↦
    Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 (by linarith))
  let x₀c : E2 → ℝ := fun x ↦ ⟪u, x⟫_ℝ
  let x₁c : E2 → ℝ := fun x ↦ ⟪v, x⟫_ℝ
  have hx₀c : ContDiff ℝ ∞ x₀c := (innerSL ℝ u).contDiff (n := (∞ : WithTop ℕ∞))
  have hx₁c : ContDiff ℝ ∞ x₁c := (innerSL ℝ v).contDiff (n := (∞ : WithTop ℕ∞))
  let H_right : E2 → ℝ := fun x ↦ θ (x₁c x) * g x * ψ (x₀c x - m (x₁c x))
  let H_left : E2 → ℝ := fun x ↦ -(θ (x₁c x) * g x * (1 - ψ (x₀c x - m (x₁c x))))
  have hH_right : ContDiff ℝ 1 H_right := (((hθ_smooth.comp hx₁c).of_le (by simp)).mul hg).mul
    ((hψ_smooth.comp (hx₀c.sub (hm_smooth.comp hx₁c))).of_le (by simp))
  have hH_left : ContDiff ℝ 1 H_left := ((((hθ_smooth.comp hx₁c).of_le (by simp)).mul hg).mul
    (contDiff_const.sub ((hψ_smooth.comp (hx₀c.sub (hm_smooth.comp hx₁c))).of_le (by simp)))).neg
  have hx_eval : ∀ t s : ℝ, x₀c (t • u + s • v) = t ∧ x₁c (t • u + s • v) = s := fun t s ↦
    ⟨by dsimp only [x₀c]; rw [inner_add_right, inner_smul_right, inner_smul_right,
          real_inner_self_eq_norm_sq, hu, huv]; ring,
     by dsimp only [x₁c]; rw [inner_add_right, inner_smul_right, inner_smul_right,
          real_inner_self_eq_norm_sq, hv, real_inner_comm, huv]; ring⟩
  have hdiv_right := setIntegral_fderivDivergence_smul_eq b hopen hbdd hslice hH_right
  have hdiv_left := setIntegral_fderivDivergence_smul_eq b hopen hbdd hslice hH_left
  have hψ_ep : ∀ x₁, θ x₁ ≠ 0 →
      ψ (sliceUpper Ω u v x₁ - m x₁) = 1 ∧ ψ (sliceLower Ω u v x₁ - m x₁) = 0 := fun x₁ hθ ↦
    let ⟨hlo, hhi⟩ := hθ_supp x₁ hθ; ⟨hψ_one _ (by linarith), hψ_zero _ (by linarith)⟩
  have hr_eq : ∀ x₁, H_right (sliceUpper Ω u v x₁ • u + x₁ • v) -
      H_right (sliceLower Ω u v x₁ • u + x₁ • v) = θ x₁ * g (sliceUpper Ω u v x₁ • u + x₁ • v) :=
    fun x₁ ↦ by
      by_cases hθ : θ x₁ = 0 <;>
        simp [H_right, (hx_eval _ x₁).1, (hx_eval _ x₁).2, hθ]
      simp only [(hψ_ep x₁ hθ).1, (hψ_ep x₁ hθ).2]; ring
  have hl_eq : ∀ x₁, H_left (sliceUpper Ω u v x₁ • u + x₁ • v) -
      H_left (sliceLower Ω u v x₁ • u + x₁ • v) = θ x₁ * g (sliceLower Ω u v x₁ • u + x₁ • v) :=
    fun x₁ ↦ by
      by_cases hθ : θ x₁ = 0 <;>
        simp [H_left, (hx_eval _ x₁).1, (hx_eval _ x₁).2, hθ]
      simp only [(hψ_ep x₁ hθ).1, (hψ_ep x₁ hθ).2]; ring
  have hgg_fn := (isGaussGreenBoundaryDomain_iff.mp hgg).2.2.2.2.2.2.2
  obtain ⟨_, hfr_int, hfr_eq⟩ := hgg_fn (fun y ↦ H_right y • u) (hH_right.smul contDiff_const)
  obtain ⟨_, hfl_int, hfl_eq⟩ := hgg_fn (fun y ↦ H_left y • u) (hH_left.smul contDiff_const)
  have hproj_int := integrableOn_sliceProj_endpoints hopen hbdd hu hv huv hslice hg.continuous
  have h_l_int := integrableOn_cutoff_mul_endpoint hopen hbdd hu hv huv hslice hg hg_nonneg
    hθ_smooth.continuous hθ_bd hproj_int false
  have h_r_int := integrableOn_cutoff_mul_endpoint hopen hbdd hu hv huv hslice hg hg_nonneg
    hθ_smooth.continuous hθ_bd hproj_int true
  simp only [Bool.false_eq_true, ↓reduceIte] at h_l_int h_r_int
  have hadd_lhs :
      ∫ x₁ in sliceProj Ω u v,
          θ x₁ * (g (sliceLower Ω u v x₁ • u + x₁ • v) + g (sliceUpper Ω u v x₁ • u + x₁ • v)) =
        (∫ x in Ω, fderivDivergence (fun y ↦ H_right y • u) x) +
          ∫ x in Ω, fderivDivergence (fun y ↦ H_left y • u) x := by
    dsimp only [Ω, u, v] at hr_eq hl_eq h_l_int h_r_int ⊢
    rw [hdiv_right, hdiv_left]; simp_rw [hr_eq, hl_eq]; rw [← integral_add h_r_int h_l_int]
    exact setIntegral_congr_fun (isOpen_sliceProj hopen (b 0) (b 1)).measurableSet fun x₁ _ ↦ by
      ring
  rw [hadd_lhs, hfr_eq, hfl_eq, ← integral_add hfr_int hfl_int]
  have hrhs_int := integrableOn_boundary_mul_abs_inner hgg hbdd hu hg.continuous
  refine setIntegral_mono_on (hfr_int.add hfl_int) hrhs_int isClosed_frontier.measurableSet ?_
  intro x hx
  have hg_nn : 0 ≤ g x :=
    (isClosed_le continuous_const hg.continuous).closure_subset_iff.mpr hg_nonneg
      (frontier_subset_closure hx)
  have hθ_nn := (hθ_bd (x₁c x)).1; have hθ_le := (hθ_bd (x₁c x)).2
  have h2ψ : |2 * ψ (x₀c x - m (x₁c x)) - 1| ≤ 1 := abs_le.mpr
    ⟨by linarith [Real.smoothTransition.nonneg ((x₀c x - m (x₁c x) + δ) / (2 * δ))],
     by linarith [Real.smoothTransition.le_one ((x₀c x - m (x₁c x) + δ) / (2 * δ))]⟩
  simp only [H_right, H_left, real_inner_smul_left, neg_mul]
  rw [show θ (x₁c x) * g x * ψ (x₀c x - m (x₁c x)) * ⟪u, D.outwardNormal x⟫_ℝ +
      -(θ (x₁c x) * g x * (1 - ψ (x₀c x - m (x₁c x))) * ⟪u, D.outwardNormal x⟫_ℝ) =
      θ (x₁c x) * g x * (2 * ψ (x₀c x - m (x₁c x)) - 1) * ⟪u, D.outwardNormal x⟫_ℝ by ring]
  calc θ (x₁c x) * g x * (2 * ψ (x₀c x - m (x₁c x)) - 1) * ⟪u, D.outwardNormal x⟫_ℝ
    _ ≤ |θ (x₁c x) * g x * (2 * ψ (x₀c x - m (x₁c x)) - 1) * ⟪u, D.outwardNormal x⟫_ℝ| :=
        le_abs_self _
    _ = θ (x₁c x) * g x * |2 * ψ (x₀c x - m (x₁c x)) - 1| * |⟪u, D.outwardNormal x⟫_ℝ| := by
        simp only [abs_mul, abs_of_nonneg hθ_nn, abs_of_nonneg hg_nn]
    _ ≤ 1 * g x * 1 * |⟪u, D.outwardNormal x⟫_ℝ| := by gcongr
    _ = g x * |⟪u, D.outwardNormal x⟫_ℝ| := by ring

private lemma setIntegral_sliceProj_endpoints_le_boundary_basis {D : GaussGreenBundle 2}
    (hgg : IsGaussGreenBoundaryDomain D.interiorSet D) (hopen : IsOpen D.interiorSet)
    (hbdd : Bornology.IsBounded D.interiorSet) (b : OrthonormalBasis (Fin 2) ℝ E2)
    (hslice : IsSliceConvex D.interiorSet (b 0)) {g : E2 → ℝ} (hg : ContDiff ℝ 1 g)
    (hg_nonneg : ∀ x ∈ D.interiorSet, 0 ≤ g x) :
    ∫ x₁ in sliceProj D.interiorSet (b 0) (b 1),
        (g (sliceLower D.interiorSet (b 0) (b 1) x₁ • b 0 + x₁ • b 1) +
          g (sliceUpper D.interiorSet (b 0) (b 1) x₁ • b 0 + x₁ • b 1)) ≤
      ∫ x in D.boundarySet, g x * |⟪b 0, D.outwardNormal x⟫_ℝ| ∂D.boundaryMeasure := by
  let Ω := D.interiorSet; let u := b 0; let v := b 1
  have hu : ‖u‖ = 1 := b.norm_eq_one 0; have hv : ‖v‖ = 1 := b.norm_eq_one 1
  have huv : ⟪u, v⟫_ℝ = 0 := b.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
  rw [(isGaussGreenBoundaryDomain_iff.mp hgg).2.1]
  let U₁ := sliceProj Ω u v
  have hg_cl : ∀ x ∈ closure Ω, 0 ≤ g x :=
    (isClosed_le continuous_const hg.continuous).closure_subset_iff.mpr hg_nonneg
  have hrhs_nn : 0 ≤ ∫ x in frontier Ω, g x * |⟪u, D.outwardNormal x⟫_ℝ| ∂D.boundaryMeasure :=
    setIntegral_nonneg isClosed_frontier.measurableSet fun x hx ↦
      mul_nonneg (hg_cl x (frontier_subset_closure hx)) (abs_nonneg _)
  by_cases hU₁_ne : U₁.Nonempty
  swap
  · dsimp only [U₁, Ω, u, v] at hU₁_ne
    rw [Set.not_nonempty_iff_eq_empty.mp hU₁_ne, setIntegral_empty]; exact hrhs_nn
  obtain ⟨K, hKc, hKsub, hKmono, hKunion⟩ :=
    exists_compact_exhaustion_open_bounded (isOpen_sliceProj hopen u v)
      (isBounded_sliceProj hbdd hu hv huv)
  have hstep : ∀ n : ℕ, ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ s, 0 ≤ θ s ∧ θ s ≤ 1) ∧
      ((K n).Nonempty → EqOn θ 1 (K n)) ∧
      ∫ x₁ in U₁, θ x₁ * (g (sliceLower Ω u v x₁ • u + x₁ • v) +
          g (sliceUpper Ω u v x₁ • u + x₁ • v)) ≤
        ∫ x in frontier Ω, g x * |⟪u, D.outwardNormal x⟫_ℝ| ∂D.boundaryMeasure := fun n ↦ by
    by_cases hKne : (K n).Nonempty
    · obtain ⟨θ, m, δ, hδ, hθ_sm, hm_sm, hθ_bd, hθ_one, hθ_supp⟩ :=
        exists_cutoff_and_midpoint_on_compact hopen hbdd hu hv huv hslice (hKc n) hKne (hKsub n)
      exact ⟨θ, hθ_sm, hθ_bd, fun _ ↦ hθ_one,
        sliceFlux_cutoff_step hgg hopen hbdd b hslice hg hg_nonneg hδ hθ_sm hm_sm hθ_bd hθ_supp⟩
    · refine ⟨0, contDiff_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun h ↦ absurd h hKne, ?_⟩
      simpa using hrhs_nn
  choose θ hθ_sm hθ_bd hθ_one hθ_le using hstep
  let G : ℝ → ℝ := fun x₁ ↦
    g (sliceLower Ω u v x₁ • u + x₁ • v) + g (sliceUpper Ω u v x₁ • u + x₁ • v)
  have hG_int := integrableOn_sliceProj_endpoints hopen hbdd hu hv huv hslice hg.continuous
  have hG_meas : Measurable G :=
    (hg.continuous.measurable.comp (((measurable_sliceLower hopen hbdd hu hv huv hslice).smul_const
      u).add (measurable_id.smul_const v))).add
      (hg.continuous.measurable.comp
        (((measurable_sliceUpper hopen hbdd hu hv huv hslice).smul_const u).add
          (measurable_id.smul_const v)))
  have hlim : Tendsto (fun n ↦ ∫ x₁ in U₁, θ n x₁ * G x₁) atTop (𝓝 (∫ x₁ in U₁, G x₁)) := by
    refine tendsto_integral_of_dominated_convergence (fun x₁ ↦ ‖G x₁‖)
      (fun n ↦ ((hθ_sm n).continuous.measurable.mul hG_meas).aestronglyMeasurable)
      hG_int.norm ?_ ?_
    · intro n; filter_upwards [ae_restrict_mem (isOpen_sliceProj hopen u v).measurableSet]
      with x₁ _; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hθ_bd n x₁).1]
      exact mul_le_of_le_one_left (abs_nonneg (G x₁)) (hθ_bd n x₁).2
    · filter_upwards [ae_restrict_mem (isOpen_sliceProj hopen u v).measurableSet] with x₁ hx₁
      dsimp only [U₁, Ω, u, v] at hx₁
      rw [← hKunion] at hx₁; obtain ⟨N, hN⟩ := mem_iUnion.mp hx₁
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hxn : x₁ ∈ K n := hKmono hn hN
      simp [hθ_one n ⟨x₁, hxn⟩ hxn]
  exact le_of_tendsto hlim (Eventually.of_forall hθ_le)

/-- Gauss--Green slice-endpoint flux inequality (under standard Lean axioms): for an open
bounded Gauss--Green domain `D` in `ℝ²` slice-convex along a unit vector `u` and orthogonal unit
vector `v`, and any
`g ∈ C¹(ℝ²)` nonnegative on `D.interiorSet`, the integral over `sliceProj D.interiorSet u v` of the
endpoint values `g(lower • u + x₁ • v) + g(upper • u + x₁ • v)` is bounded by
`∫_{∂D} g(x) |⟪u, ν(x)⟫| dσ`. -/
theorem setIntegral_sliceProj_endpoints_le_boundary {D : GaussGreenBundle 2}
    (hgg : IsGaussGreenBoundaryDomain D.interiorSet D) (hopen : IsOpen D.interiorSet)
    (hbdd : Bornology.IsBounded D.interiorSet) {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0)
    (hslice : IsSliceConvex D.interiorSet u) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContDiff ℝ 1 g) (hg_nonneg : ∀ x ∈ D.interiorSet, 0 ≤ g x) :
    ∫ x₁ in sliceProj D.interiorSet u v,
        (g (sliceLower D.interiorSet u v x₁ • u + x₁ • v) +
          g (sliceUpper D.interiorSet u v x₁ • u + x₁ • v)) ≤
      ∫ x in D.boundarySet, g x * |⟪u, D.outwardNormal x⟫_ℝ| ∂D.boundaryMeasure := by
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![u, v]
  have hon : Orthonormal ℝ f := orthonormal_iff_ite.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [f, hu, hv, huv, real_inner_comm]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    refine le_of_eq (Submodule.eq_top_of_finrank_eq ?_).symm
    rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin, finrank_euclideanSpace_fin]
  let b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := OrthonormalBasis.mk hon hsp
  have hb0 : b 0 = u := by simp [b, f]
  have hb1 : b 1 = v := by simp [b, f]
  have h := setIntegral_sliceProj_endpoints_le_boundary_basis hgg hopen hbdd b
    (hb0 ▸ hslice) hg hg_nonneg
  simpa only [hb0, hb1] using h

end SliceGeometryAndFlux

/-! ### Payne--Schaefer $L^4$ Interpolation and $L^3$ Bound -/

section PayneSchaeferInterpolation

private lemma directional_slice_bound {D : GaussGreenBundle 2}
    (hgg : IsGaussGreenBoundaryDomain D.interiorSet D) (hopen : IsOpen D.interiorSet)
    (hbdd : Bornology.IsBounded D.interiorSet) (b : OrthonormalBasis (Fin 2) ℝ E2)
    (hslice : IsSliceConvex D.interiorSet (b 0)) {V : E2 → ℝ} (hV : ContDiff ℝ 1 V) :
    ∃ A : ℝ → ℝ, (∀ x₁ ∈ sliceProj D.interiorSet (b 0) (b 1), 0 ≤ A x₁) ∧
      IntegrableOn A (sliceProj D.interiorSet (b 0) (b 1)) volume ∧
      (∀ x₀ x₁ : ℝ, x₀ • b 0 + x₁ • b 1 ∈ D.interiorSet →
        V (x₀ • b 0 + x₁ • b 1) ^ 2 ≤ A x₁) ∧
      ∫ x₁ in sliceProj D.interiorSet (b 0) (b 1), A x₁ ≤
        (1 / 2) * ∫ x in D.boundarySet, V x ^ 2 * |⟪b 0, D.outwardNormal x⟫_ℝ| ∂D.boundaryMeasure +
          ∫ x in D.interiorSet, |V x| * |⟪gradient V x, b 0⟫_ℝ| := by
  let Ω := D.interiorSet; let u := b 0; let v := b 1
  have hu : ‖u‖ = 1 := b.norm_eq_one 0; have hv : ‖v‖ = 1 := b.norm_eq_one 1
  have huv : ⟪u, v⟫_ℝ = 0 := b.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
  let U₁ := sliceProj Ω u v
  let A_bd : ℝ → ℝ := fun x₁ ↦
    (V (sliceLower Ω u v x₁ • u + x₁ • v) ^ 2 + V (sliceUpper Ω u v x₁ • u + x₁ • v) ^ 2) / 2
  let F : E2 → ℝ := fun x ↦ |V x| * |⟪gradient V x, u⟫_ℝ|
  let A_int : ℝ → ℝ := fun x₁ ↦ ∫ t in sliceFiber Ω u v x₁, F (t • u + x₁ • v)
  let A : ℝ → ℝ := fun x₁ ↦ A_bd x₁ + A_int x₁
  have hV_diff : Differentiable ℝ V := hV.differentiable one_ne_zero
  have hgrad_cont : Continuous (gradient V) := (contDiff_gradient (k := 0) hV).continuous
  have hF_int : IntegrableOn F Ω volume := integrableOn_continuous_bounded hbdd
    (hV.continuous.abs.mul (continuous_abs.comp ((continuous_inner (𝕜 := ℝ)).comp
      (hgrad_cont.prodMk continuous_const))))
  obtain ⟨hA_int_int, hA_int_eq⟩ := slice_fubini_integral b hopen.measurableSet hF_int
  have hA_bd_int : IntegrableOn A_bd U₁ volume := by
    dsimp only [A_bd, U₁, Ω]
    exact (integrableOn_sliceProj_endpoints hopen hbdd hu hv huv hslice
      (hV.continuous.pow 2)).div_const 2
  have hflux := setIntegral_sliceProj_endpoints_le_boundary_basis hgg hopen hbdd b hslice
    (hV.pow 2) (fun _ _ ↦ sq_nonneg _)
  refine ⟨A, fun x₁ _ ↦ add_nonneg (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      zero_le_two) (setIntegral_nonneg (isOpen_sliceFiber hopen u v x₁).measurableSet fun _ _ ↦
        mul_nonneg (abs_nonneg _) (abs_nonneg _)),
    hA_bd_int.add hA_int_int, fun x₀ x₁ hx ↦ ?_, ?_⟩
  · have hx₁ : x₁ ∈ U₁ := ⟨x₀, hx⟩
    have hIoo := sliceFiber_eq_Ioo hopen hbdd hu hv huv hslice hx₁
    have hx₀_mem : x₀ ∈ Ioo (sliceLower Ω u v x₁) (sliceUpper Ω u v x₁) := hIoo ▸ hx
    have hlt := sliceLower_lt_sliceUpper hopen hbdd hu hv huv hslice hx₁
    let f : ℝ → ℝ := fun t ↦ V (t • u + x₁ • v)
    let f' : ℝ → ℝ := fun s ↦ ⟪gradient V (s • u + x₁ • v), u⟫_ℝ
    have hf_deriv : ∀ s : ℝ, HasDerivAt f (f' s) s := fun s ↦ by
      have haff : HasDerivAt (fun t : ℝ ↦ t • u + x₁ • v) u s := by
        simpa using ((hasDerivAt_id s).smul_const u).add_const (x₁ • v)
      have hgd : HasFDerivAt V (InnerProductSpace.toDual ℝ E2 (gradient V (s • u + x₁ • v)))
          (s • u + x₁ • v) := (hV_diff (s • u + x₁ • v)).hasGradientAt
      simpa [f, f', Function.comp_def] using hgd.comp_hasDerivAt s haff
    have hf_cont : Continuous (fun s : ℝ ↦ f s * f' s) :=
      (hV.continuous.comp ((continuous_id.smul continuous_const).add continuous_const)).mul
        (((contDiff_gradient (k := 0) hV).continuous.comp
          ((continuous_id.smul continuous_const).add continuous_const)).inner (𝕜 := ℝ)
          continuous_const)
    have hftc := sq_le_half_endpoints_add_integral_abs_mul_deriv hx₀_mem.1.le hx₀_mem.2.le
      (fun s _ ↦ hf_deriv s) (hf_cont.intervalIntegrable _ _)
    have h_int_eq :
        ∫ s in sliceLower Ω u v x₁..sliceUpper Ω u v x₁, |f s * f' s| = A_int x₁ := by
      rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo, ← hIoo]
      refine setIntegral_congr_fun (isOpen_sliceFiber hopen u v x₁).measurableSet fun s _ ↦ ?_
      simp [f, f', F, abs_mul]
    simpa only [f, A, A_bd, h_int_eq] using hftc
  · dsimp only [U₁, Ω, u, v] at hA_bd_int hA_int_int ⊢
    change ∫ x₁ in sliceProj D.interiorSet (b 0) (b 1), (A_bd x₁ + A_int x₁) ≤ _
    rw [integral_add hA_bd_int hA_int_int]
    have hbd_int_eq : ∫ x₁ in sliceProj D.interiorSet (b 0) (b 1), A_bd x₁ =
        (1 / 2) * ∫ x₁ in sliceProj D.interiorSet (b 0) (b 1),
          (V (sliceLower D.interiorSet (b 0) (b 1) x₁ • b 0 + x₁ • b 1) ^ 2 +
            V (sliceUpper D.interiorSet (b 0) (b 1) x₁ • b 0 + x₁ • b 1) ^ 2) := by
      rw [show (fun x₁ ↦ A_bd x₁) = fun x₁ ↦ (1 / 2 : ℝ) *
          (V (sliceLower D.interiorSet (b 0) (b 1) x₁ • b 0 + x₁ • b 1) ^ 2 +
            V (sliceUpper D.interiorSet (b 0) (b 1) x₁ • b 0 + x₁ • b 1) ^ 2) by
          ext x₁; dsimp only [A_bd]; ring,
        integral_const_mul]
    rw [hbd_int_eq, hA_int_eq]; linarith

private lemma abs_add_abs_le_sqrt_two_mul_norm (b : OrthonormalBasis (Fin 2) ℝ E2) (w : E2) :
    |⟪b 0, w⟫_ℝ| + |⟪b 1, w⟫_ℝ| ≤ Real.sqrt 2 * ‖w‖ := by
  have hsum : ⟪b 0, w⟫_ℝ ^ 2 + ⟪b 1, w⟫_ℝ ^ 2 = ‖w‖ ^ 2 := by
    simpa [Fin.sum_univ_two] using b.sum_sq_inner_right w
  have hsq : (|⟪b 0, w⟫_ℝ| + |⟪b 1, w⟫_ℝ|) ^ 2 ≤ (Real.sqrt 2 * ‖w‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two, ← hsum]
    nlinarith [sq_nonneg (|⟪b 0, w⟫_ℝ| - |⟪b 1, w⟫_ℝ|), sq_abs ⟪b 0, w⟫_ℝ, sq_abs ⟪b 1, w⟫_ℝ]
  exact (sq_le_sq₀ (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

/-- Product form of Payne--Schaefer's two-dimensional $L^4$ interpolation inequality on an
orthogonally slice-convex Gauss--Green domain `D`:
$\|V\|_{L^4(\Omega)}^2 \le \prod_{i=0}^1 \left(\frac12 \int_{\partial\Omega} V^2 |\langle b_i,
\nu\rangle|\,d\sigma + \int_\Omega |V|\,|\langle \nabla V, b_i\rangle|\,dx\right)^{1/2}$. -/
theorem IsOrthogonalSliceConvex.sqrt_integral_pow_four_le_mul_slice {D : GaussGreenBundle 2}
    {b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))} (hD : IsOrthogonalSliceConvex D b)
    {V : EuclideanSpace ℝ (Fin 2) → ℝ} (hV : ContDiff ℝ 1 V) :
    Real.sqrt (∫ x in D.interiorSet, V x ^ 4 ∂D.interiorMeasure) ≤
      Real.sqrt ((1 / 2) * ∫ x in D.boundarySet, V x ^ 2 *
          |⟪b 0, D.outwardNormal x⟫_ℝ| ∂D.boundaryMeasure +
        ∫ x in D.interiorSet, |V x| * |⟪gradient V x, b 0⟫_ℝ| ∂D.interiorMeasure) *
      Real.sqrt ((1 / 2) * ∫ x in D.boundarySet, V x ^ 2 *
          |⟪b 1, D.outwardNormal x⟫_ℝ| ∂D.boundaryMeasure +
        ∫ x in D.interiorSet, |V x| * |⟪gradient V x, b 1⟫_ℝ| ∂D.interiorMeasure) := by
  let Ω := D.interiorSet
  let b' := b.reindex (Equiv.swap (0 : Fin 2) 1)
  have hb'0 : b' 0 = b 1 := by simp [b']
  have hb'1 : b' 1 = b 0 := by simp [b']
  obtain ⟨A₀, hA₀_nn, hA₀_int, hA₀_pt, hA₀_bd⟩ :=
    directional_slice_bound hD.isGaussGreen hD.isOpen hD.isBounded b hD.sliceConvex_fst hV
  obtain ⟨A₁, hA₁_nn, hA₁_int, hA₁_pt, hA₁_bd⟩ :=
    directional_slice_bound hD.isGaussGreen hD.isOpen hD.isBounded b'
      (hb'0 ▸ hD.sliceConvex_snd) hV
  simp only [hb'0, hb'1] at hA₁_nn hA₁_int hA₁_pt hA₁_bd
  let e := basisProdEquiv b
  have hmp := (measurePreserving_basisProdEquiv b).symm
  let U₁ := sliceProj Ω (b 0) (b 1)
  let U₀ := sliceProj Ω (b 1) (b 0)
  have hpre_sub : e.symm ⁻¹' Ω ⊆ U₀ ×ˢ U₁ := fun p hp ↦ by
    have hmem : p.1 • b 0 + p.2 • b 1 ∈ Ω := by simpa [e, basisProdEquiv_symm_apply] using hp
    exact ⟨⟨p.2, by simpa [add_comm] using hmem⟩, ⟨p.1, hmem⟩⟩
  have hV4_pre_int : IntegrableOn (fun p ↦ V (e.symm p) ^ 4) (e.symm ⁻¹' Ω) volume :=
    (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr
      (integrableOn_continuous_bounded hD.isBounded (hV.continuous.pow 4))
  have hprod_int : IntegrableOn (fun p : ℝ × ℝ ↦ A₁ p.1 * A₀ p.2) (U₀ ×ˢ U₁) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hA₁_int.integrable.mul_prod hA₀_int.integrable
  have h_pt : ∀ p ∈ e.symm ⁻¹' Ω, V (e.symm p) ^ 4 ≤ A₁ p.1 * A₀ p.2 := fun p hp ↦ by
    have hmem : p.1 • b 0 + p.2 • b 1 ∈ Ω := by simpa [e, basisProdEquiv_symm_apply] using hp
    have h0 := hA₀_pt p.1 p.2 hmem
    have h1 : V (p.1 • b 0 + p.2 • b 1) ^ 2 ≤ A₁ p.1 := by
      simpa [add_comm] using hA₁_pt p.2 p.1 (by simpa [add_comm] using hmem)
    calc V (e.symm p) ^ 4 = V (p.1 • b 0 + p.2 • b 1) ^ 2 * V (p.1 • b 0 + p.2 • b 1) ^ 2 := by
          simp only [e, basisProdEquiv_symm_apply]; ring
      _ ≤ A₁ p.1 * A₀ p.2 := mul_le_mul h1 h0 (sq_nonneg _) (hA₁_nn p.1 (hpre_sub hp).1)
  have hV4_le_prod : ∫ x in Ω, V x ^ 4 ≤ (∫ x₀ in U₀, A₁ x₀) * ∫ x₁ in U₁, A₀ x₁ := calc
    ∫ x in Ω, V x ^ 4 = ∫ p in e.symm ⁻¹' Ω, V (e.symm p) ^ 4 :=
      (hmp.setIntegral_preimage_emb e.symm.measurableEmbedding _ _).symm
    _ ≤ ∫ p in e.symm ⁻¹' Ω, A₁ p.1 * A₀ p.2 := setIntegral_mono_on hV4_pre_int
        (hprod_int.mono_set hpre_sub) (e.symm.measurable hD.isOpen.measurableSet) h_pt
    _ ≤ ∫ p in U₀ ×ˢ U₁, A₁ p.1 * A₀ p.2 := by
        refine setIntegral_mono_set hprod_int ?_ hpre_sub.eventuallySubset
        filter_upwards [ae_restrict_mem
          ((isOpen_sliceProj hD.isOpen (b 1) (b 0)).measurableSet.prod
            (isOpen_sliceProj hD.isOpen (b 0) (b 1)).measurableSet)] with p hp
        exact mul_nonneg (hA₁_nn p.1 hp.1) (hA₀_nn p.2 hp.2)
    _ = (∫ x₀ in U₀, A₁ x₀) * ∫ x₁ in U₁, A₀ x₁ := by
        rw [Measure.volume_eq_prod]; exact setIntegral_prod_mul A₁ A₀ U₀ U₁
  have hI₀_nn := setIntegral_nonneg (μ := volume)
    (isOpen_sliceProj hD.isOpen (b 0) (b 1)).measurableSet hA₀_nn
  have hI₁_nn := setIntegral_nonneg (μ := volume)
    (isOpen_sliceProj hD.isOpen (b 1) (b 0)).measurableSet hA₁_nn
  let M₀ := (1 / 2) * ∫ x in D.boundarySet, V x ^ 2 *
      |⟪b 0, D.outwardNormal x⟫_ℝ| ∂D.boundaryMeasure +
    ∫ x in D.interiorSet, |V x| * |⟪gradient V x, b 0⟫_ℝ|
  let M₁ := (1 / 2) * ∫ x in D.boundarySet, V x ^ 2 *
      |⟪b 1, D.outwardNormal x⟫_ℝ| ∂D.boundaryMeasure +
    ∫ x in D.interiorSet, |V x| * |⟪gradient V x, b 1⟫_ℝ|
  have hV4_le : ∫ x in Ω, V x ^ 4 ≤ M₀ * M₁ := by
    calc ∫ x in Ω, V x ^ 4 ≤ (∫ x₀ in U₀, A₁ x₀) * ∫ x₁ in U₁, A₀ x₁ := hV4_le_prod
      _ ≤ M₁ * M₀ := mul_le_mul hA₁_bd hA₀_bd hI₀_nn (hI₁_nn.trans hA₁_bd)
      _ = M₀ * M₁ := mul_comm M₁ M₀
  rw [hD.interiorMeasure_eq]
  exact (Real.sqrt_le_sqrt hV4_le).trans_eq (Real.sqrt_mul (hI₀_nn.trans hA₀_bd) M₁)

/-- Intermediate Cauchy--Schwarz / AM--GM form of Payne--Schaefer's two-dimensional $L^4$
interpolation inequality on an orthogonally slice-convex Gauss--Green domain `D`:
$\|V\|_{L^4(\Omega)}^2 \le \frac{\sqrt{2}}{4}\int_{\partial\Omega} V^2\,d\sigma +
\frac{\sqrt{2}}{2}\int_\Omega |V|\,\|\nabla V\|\,dx$. -/
theorem IsOrthogonalSliceConvex.sqrt_integral_pow_four_le_cs_sum {D : GaussGreenBundle 2}
    {b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))} (hD : IsOrthogonalSliceConvex D b)
    {V : EuclideanSpace ℝ (Fin 2) → ℝ} (hV : ContDiff ℝ 1 V) :
    Real.sqrt (∫ x in D.interiorSet, V x ^ 4 ∂D.interiorMeasure) ≤
      (Real.sqrt 2 / 4) * ∫ x in D.boundarySet, V x ^ 2 ∂D.boundaryMeasure +
        (Real.sqrt 2 / 2) *
          ∫ x in D.interiorSet, |V x| * ‖gradient V x‖ ∂D.interiorMeasure := by
  let Ω := D.interiorSet; let Γ := D.boundarySet
  let ν := D.outwardNormal; let σ := D.boundaryMeasure
  have hΓ_eq : Γ = frontier D.interiorSet := hD.boundarySet_eq
  have hΓ_meas : MeasurableSet Γ := hΓ_eq ▸ isClosed_frontier.measurableSet
  let M₀ := (1 / 2) * ∫ x in Γ, V x ^ 2 * |⟪b 0, ν x⟫_ℝ| ∂σ +
    ∫ x in Ω, |V x| * |⟪gradient V x, b 0⟫_ℝ| ∂D.interiorMeasure
  let M₁ := (1 / 2) * ∫ x in Γ, V x ^ 2 * |⟪b 1, ν x⟫_ℝ| ∂σ +
    ∫ x in Ω, |V x| * |⟪gradient V x, b 1⟫_ℝ| ∂D.interiorMeasure
  have hM_nn : ∀ i : Fin 2, 0 ≤ (1 / 2) * ∫ x in Γ, V x ^ 2 * |⟪b i, ν x⟫_ℝ| ∂σ +
      ∫ x in Ω, |V x| * |⟪gradient V x, b i⟫_ℝ| ∂D.interiorMeasure := fun i ↦ by
    rw [hD.interiorMeasure_eq]
    exact add_nonneg (mul_nonneg (by norm_num) (setIntegral_nonneg hΓ_meas fun _ _ ↦
        mul_nonneg (sq_nonneg _) (abs_nonneg _)))
      (setIntegral_nonneg hD.isOpen.measurableSet fun _ _ ↦
        mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hM0_nn : 0 ≤ M₀ := hM_nn 0; have hM1_nn : 0 ≤ M₁ := hM_nn 1
  have h_amgm : Real.sqrt M₀ * Real.sqrt M₁ ≤ (M₀ + M₁) / 2 := by
    nlinarith [sq_nonneg (Real.sqrt M₀ - Real.sqrt M₁), Real.sq_sqrt hM0_nn, Real.sq_sqrt hM1_nn]
  have : IsFiniteMeasure σ := (isGaussGreenBoundaryDomain_iff.mp hD.isGaussGreen).2.2.2.1
  have hgrad_cont : Continuous (gradient V) := (contDiff_gradient (k := 0) hV).continuous
  have hbd_int : ∀ i : Fin 2, IntegrableOn (fun x ↦ V x ^ 2 * |⟪b i, ν x⟫_ℝ|) Γ σ := fun i ↦
    hΓ_eq ▸ integrableOn_boundary_mul_abs_inner hD.isGaussGreen hD.isBounded
      (b.norm_eq_one i) (hV.continuous.pow 2)
  have hbd_V2_int : IntegrableOn (fun x ↦ V x ^ 2) Γ σ :=
    (hV.continuous.pow 2).continuousOn.integrableOn_compact
      (hΓ_eq ▸ hD.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier
        frontier_subset_closure)
  have h_in_int : ∀ i : Fin 2,
      IntegrableOn (fun x ↦ |V x| * |⟪gradient V x, b i⟫_ℝ|) Ω volume := fun i ↦
    integrableOn_continuous_bounded hD.isBounded
      (hV.continuous.abs.mul (continuous_abs.comp ((continuous_inner (𝕜 := ℝ)).comp
        (hgrad_cont.prodMk continuous_const))))
  have h_in_norm_int : IntegrableOn (fun x ↦ |V x| * ‖gradient V x‖) Ω volume :=
    integrableOn_continuous_bounded hD.isBounded (hV.continuous.abs.mul hgrad_cont.norm)
  have hbd_le : (∫ x in Γ, V x ^ 2 * |⟪b 0, ν x⟫_ℝ| ∂σ) +
      (∫ x in Γ, V x ^ 2 * |⟪b 1, ν x⟫_ℝ| ∂σ) ≤ Real.sqrt 2 * ∫ x in Γ, V x ^ 2 ∂σ := by
    rw [← integral_add (hbd_int 0) (hbd_int 1), ← integral_const_mul]
    refine setIntegral_mono_on ((hbd_int 0).add (hbd_int 1)) (hbd_V2_int.const_mul _)
      hΓ_meas fun x hx ↦ ?_
    have hcs := abs_add_abs_le_sqrt_two_mul_norm b (ν x)
    rw [hD.norm_outwardNormal_eq_one x hx, mul_one] at hcs
    calc V x ^ 2 * |⟪b 0, ν x⟫_ℝ| + V x ^ 2 * |⟪b 1, ν x⟫_ℝ|
      _ = V x ^ 2 * (|⟪b 0, ν x⟫_ℝ| + |⟪b 1, ν x⟫_ℝ|) := by ring
      _ ≤ Real.sqrt 2 * V x ^ 2 := by
          rw [mul_comm (Real.sqrt 2)]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
  have h_in_le : (∫ x in Ω, |V x| * |⟪gradient V x, b 0⟫_ℝ|) +
      (∫ x in Ω, |V x| * |⟪gradient V x, b 1⟫_ℝ|) ≤
      Real.sqrt 2 * ∫ x in Ω, |V x| * ‖gradient V x‖ := by
    rw [← integral_add (h_in_int 0) (h_in_int 1), ← integral_const_mul]
    refine setIntegral_mono_on ((h_in_int 0).add (h_in_int 1)) (h_in_norm_int.const_mul _)
      hD.isOpen.measurableSet fun x _ ↦ ?_
    have hcs : |⟪gradient V x, b 0⟫_ℝ| + |⟪gradient V x, b 1⟫_ℝ| ≤
        Real.sqrt 2 * ‖gradient V x‖ := by
      simpa only [real_inner_comm] using abs_add_abs_le_sqrt_two_mul_norm b (gradient V x)
    calc |V x| * |⟪gradient V x, b 0⟫_ℝ| + |V x| * |⟪gradient V x, b 1⟫_ℝ|
      _ = |V x| * (|⟪gradient V x, b 0⟫_ℝ| + |⟪gradient V x, b 1⟫_ℝ|) := by ring
      _ ≤ Real.sqrt 2 * (|V x| * ‖gradient V x‖) := by
          nlinarith [mul_le_mul_of_nonneg_left hcs (abs_nonneg (V x))]
  refine (hD.sqrt_integral_pow_four_le_mul_slice hV).trans (h_amgm.trans ?_)
  change (M₀ + M₁) / 2 ≤ _
  rw [hD.interiorMeasure_eq]; dsimp only [M₀, M₁]; rw [hD.interiorMeasure_eq]; linarith

private lemma memLp_two_of_continuousOn_bounded {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f (closure Ω)) : MemLp f 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hbdd.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hf
  refine MemLp.of_bound ((hf.mono subset_closure).aestronglyMeasurable hopen.measurableSet) |C| ?_
  filter_upwards [ae_restrict_mem hopen.measurableSet] with x hx
  exact (hC x (subset_closure hx)).trans (le_abs_self C)

/-- Cauchy--Schwarz inequality on a bounded open Euclidean set `Ω` for nonnegative functions
continuous on `closure Ω`:
$\int_\Omega f g\,dx \le \bigl(\int_\Omega f^2\,dx\bigr)^{1/2}
\bigl(\int_\Omega g^2\,dx\bigr)^{1/2}$. -/
theorem setIntegral_mul_le_sqrt_mul_sqrt_of_continuousOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f (closure Ω))
    (hg : ContinuousOn g (closure Ω)) (hf_nn : ∀ x ∈ Ω, 0 ≤ f x) (hg_nn : ∀ x ∈ Ω, 0 ≤ g x) :
    ∫ x in Ω, f x * g x ≤ Real.sqrt (∫ x in Ω, f x ^ 2) * Real.sqrt (∫ x in Ω, g x ^ 2) := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_two_of_continuousOn_bounded hopen hbdd hf)
    (memLp_two_of_continuousOn_bounded hopen hbdd hg)
  have hnn1 : 0 ≤ ∫ x in Ω, f x * g x :=
    setIntegral_nonneg hopen.measurableSet fun x hx ↦ mul_nonneg (hf_nn x hx) (hg_nn x hx)
  have hnn2 : 0 ≤ ∫ x in Ω, f x ^ 2 :=
    setIntegral_nonneg hopen.measurableSet fun x _ ↦ sq_nonneg (f x)
  rw [← Real.sqrt_mul hnn2]
  exact (Real.sqrt_sq hnn1).symm.trans_le (Real.sqrt_le_sqrt hcs)

/-- Two-dimensional $L^4$ trace--gradient interpolation inequality on an orthogonally
slice-convex Gauss--Green domain `D`:
$\|V\|_{L^4(\Omega)}^2 \le \frac{\sqrt{2}}{4}\int_{\partial\Omega} V^2\,d\sigma +
\frac{\sqrt{2}}{2}\,\|V\|_{L^2(\Omega)}\,\|\nabla V\|_{L^2(\Omega)}$ for every $V \in C^1$. -/
theorem IsOrthogonalSliceConvex.sqrt_integral_pow_four_le_trace_add_grad
    {D : GaussGreenBundle 2} {b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))}
    (hD : IsOrthogonalSliceConvex D b) {V : EuclideanSpace ℝ (Fin 2) → ℝ} (hV : ContDiff ℝ 1 V) :
    Real.sqrt (∫ x in D.interiorSet, V x ^ 4 ∂D.interiorMeasure) ≤
      (Real.sqrt 2 / 4) * ∫ x in D.boundarySet, V x ^ 2 ∂D.boundaryMeasure +
        (Real.sqrt 2 / 2) *
          (Real.sqrt (∫ x in D.interiorSet, V x ^ 2 ∂D.interiorMeasure) *
            Real.sqrt (∫ x in D.interiorSet, ‖gradient V x‖ ^ 2 ∂D.interiorMeasure)) := by
  have hcs := hD.sqrt_integral_pow_four_le_cs_sum hV
  have hgrad_cont : Continuous (gradient V) := (contDiff_gradient (k := 0) hV).continuous
  have h_prod := setIntegral_mul_le_sqrt_mul_sqrt_of_continuousOn hD.isOpen hD.isBounded
    hV.continuous.abs.continuousOn hgrad_cont.norm.continuousOn
    (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ norm_nonneg _)
  simp only [sq_abs] at h_prod
  rw [hD.interiorMeasure_eq] at hcs ⊢
  exact hcs.trans (add_le_add_right (mul_le_mul_of_nonneg_left h_prod (by positivity)) _)

/-- General $L^3$ Cauchy--Schwarz bound on any bounded open Euclidean set `Ω`:
$\int_\Omega |V|^3\,dx \le \left(\int_\Omega V^4\,dx\right)^{1/2}
\left(\int_\Omega V^2\,dx\right)^{1/2}$. -/
theorem setIntegral_abs_pow_three_le_sqrt_mul {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ContinuousOn V (closure Ω)) :
    ∫ x in Ω, |V x| ^ 3 ≤
      Real.sqrt (∫ x in Ω, V x ^ 4) * Real.sqrt (∫ x in Ω, V x ^ 2) := by
  have hcs := setIntegral_mul_le_sqrt_mul_sqrt_of_continuousOn hopen hbdd (hV.pow 2) hV.abs
    (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ abs_nonneg _)
  have h_eq : (fun x ↦ |V x| ^ 3) = fun x ↦ V x ^ 2 * |V x| := funext fun x ↦ by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, sq_abs]
  rw [h_eq]; simpa only [Pi.pow_apply, sq_abs, ← pow_mul] using hcs

/-- $L^3$ Cauchy--Schwarz bound for `|V|^3` on an orthogonally slice-convex Gauss--Green domain
`D`: $\int_\Omega |V|^3\,dx \le \left(\int_\Omega V^4\,dx\right)^{1/2}
\left(\int_\Omega V^2\,dx\right)^{1/2}$. -/
theorem IsOrthogonalSliceConvex.integral_abs_pow_three_le_sqrt_mul {D : GaussGreenBundle 2}
    {b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))} (hD : IsOrthogonalSliceConvex D b)
    {V : EuclideanSpace ℝ (Fin 2) → ℝ} (hV : ContDiff ℝ 1 V) :
    ∫ x in D.interiorSet, |V x| ^ 3 ∂D.interiorMeasure ≤
      Real.sqrt (∫ x in D.interiorSet, V x ^ 4 ∂D.interiorMeasure) *
        Real.sqrt (∫ x in D.interiorSet, V x ^ 2 ∂D.interiorMeasure) := by
  rw [hD.interiorMeasure_eq]
  exact setIntegral_abs_pow_three_le_sqrt_mul hD.isOpen hD.isBounded hV.continuous.continuousOn

/-- $L^3$ Cauchy--Schwarz bound for `V^3` on an orthogonally slice-convex Gauss--Green domain `D`:
$\int_\Omega V^3\,dx \le \left(\int_\Omega V^4\,dx\right)^{1/2}
\left(\int_\Omega V^2\,dx\right)^{1/2}$. -/
theorem IsOrthogonalSliceConvex.integral_pow_three_le_sqrt_mul {D : GaussGreenBundle 2}
    {b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))} (hD : IsOrthogonalSliceConvex D b)
    {V : EuclideanSpace ℝ (Fin 2) → ℝ} (hV : ContDiff ℝ 1 V) :
    ∫ x in D.interiorSet, V x ^ 3 ∂D.interiorMeasure ≤
      Real.sqrt (∫ x in D.interiorSet, V x ^ 4 ∂D.interiorMeasure) *
        Real.sqrt (∫ x in D.interiorSet, V x ^ 2 ∂D.interiorMeasure) := by
  have hle : ∫ x in D.interiorSet, V x ^ 3 ∂D.interiorMeasure ≤
      ∫ x in D.interiorSet, |V x| ^ 3 ∂D.interiorMeasure := by
    rw [hD.interiorMeasure_eq]
    refine setIntegral_mono_on
      (integrableOn_continuous_bounded hD.isBounded (hV.continuous.pow 3))
      (integrableOn_continuous_bounded hD.isBounded (hV.continuous.abs.pow 3))
      hD.isOpen.measurableSet fun x _ ↦ (le_abs_self _).trans (by rw [abs_pow])
  exact hle.trans (hD.integral_abs_pow_three_le_sqrt_mul hV)

end PayneSchaeferInterpolation

end PaperLib.StarShapedSobolev

end
