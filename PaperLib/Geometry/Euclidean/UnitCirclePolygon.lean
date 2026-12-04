/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Polygon.Convex.Basic

/-!
# Strictly Positively Convex Unit-Circle Polygons

This module defines the planar $n$-gon inscribed in the unit circle of `EuclideanSpace ℝ (Fin 2)`
at an angle sequence `θ : Fin n → ℝ` (`PaperLib.Polygon.ofUnitCircleAngles`), and proves under
standard Lean axioms that whenever `3 ≤ n` and `θ` is strictly increasing with total angular span
strictly less than `2 * Real.pi`, the resulting polygon is strictly positively convex with respect
to the standard right-handed orientation `EuclideanGeometry.stdPlaneOrientation`.

## Main definitions

* `PaperLib.Polygon.ofUnitCircleAngles`: planar `n`-gon inscribed in the unit circle of
  `EuclideanSpace ℝ (Fin 2)` with `i`-th vertex `(Real.cos (θ i), Real.sin (θ i))`.

## Main results

* `PaperLib.Polygon.ofUnitCircleAngles_apply`: pointwise vertex evaluation formula for
  `PaperLib.Polygon.ofUnitCircleAngles`.
* `PaperLib.Polygon.isStrictlyPosConvex_ofUnitCircleAngles`: strict positive convexity of
  `PaperLib.Polygon.ofUnitCircleAngles θ` with respect to `EuclideanGeometry.stdPlaneOrientation`
  for `3 ≤ n`, `StrictMono θ`, and `∀ i j, θ j - θ i < 2 * Real.pi`.

## References

* H. G. Eggleston, *Convexity*, Cambridge University Press, 1958,
  DOI `10.1017/cbo9780511566172`.
* M. de Berg, O. Cheong, M. van Kreveld, and M. Overmars, *Computational Geometry: Algorithms and
  Applications*, 3rd ed., Springer, 2008, DOI `10.1007/978-3-540-77974-2`.
-/

public section

open Set EuclideanGeometry
open scoped EuclideanGeometry

namespace PaperLib.Polygon

section UnitCirclePolygons

/-- Planar `n`-gon inscribed in the unit circle of `EuclideanSpace ℝ (Fin 2)` at angle sequence
`θ : Fin n → ℝ`. -/
noncomputable def ofUnitCircleAngles {n : ℕ} (θ : Fin n → ℝ) :
    _root_.Polygon (EuclideanSpace ℝ (Fin 2)) n :=
  ⟨fun i ↦ WithLp.toLp 2 ![Real.cos (θ i), Real.sin (θ i)]⟩

/-- Pointwise vertex evaluation formula for `PaperLib.Polygon.ofUnitCircleAngles`. -/
@[simp, grind =]
theorem ofUnitCircleAngles_apply {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) :
    ofUnitCircleAngles θ i = WithLp.toLp 2 ![Real.cos (θ i), Real.sin (θ i)] := by
  rfl

private lemma trig_det_unit_circle (α β γ : ℝ) :
    (Real.cos β - Real.cos α) * (Real.sin γ - Real.sin α) -
      (Real.sin β - Real.sin α) * (Real.cos γ - Real.cos α) =
      4 * Real.sin ((β - α) / 2) * Real.sin ((γ - β) / 2) * Real.sin ((γ - α) / 2) := by
  have lhs_eq :
      (Real.cos β - Real.cos α) * (Real.sin γ - Real.sin α) -
        (Real.sin β - Real.sin α) * (Real.cos γ - Real.cos α) =
        Real.sin (β - α) + Real.sin (γ - β) - Real.sin (γ - α) := by
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
    ring
  rw [lhs_eq]
  set u := (β - α) / 2
  set v := (γ - β) / 2
  have h1 : β - α = 2 * u := by dsimp [u]; ring
  have h2 : γ - β = 2 * v := by dsimp [v]; ring
  have h3 : γ - α = 2 * (u + v) := by dsimp [u, v]; ring
  have h4 : (γ - α) / 2 = u + v := by dsimp [u, v]; ring
  rw [h4, h1, h2, h3, Real.sin_two_mul u, Real.sin_two_mul v, Real.sin_two_mul (u + v),
    Real.sin_add, Real.cos_add]
  linear_combination
    -2 * Real.sin u * Real.cos u * Real.sin_sq_add_cos_sq v -
      2 * Real.sin v * Real.cos v * Real.sin_sq_add_cos_sq u

private lemma four_sin_pos_of_lt {α β γ : ℝ} (hαβ : α < β) (hβγ : β < γ)
    (hspan : γ - α < 2 * Real.pi) :
    0 < 4 * Real.sin ((β - α) / 2) * Real.sin ((γ - β) / 2) * Real.sin ((γ - α) / 2) := by
  have s1 : 0 < Real.sin ((β - α) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s2 : 0 < Real.sin ((γ - β) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s3 : 0 < Real.sin ((γ - α) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  positivity

/-- **Strict positive convexity of strictly increasing unit-circle angle polygons**: for every
`n ≥ 3` and strictly increasing `θ : Fin n → ℝ` with total span `< 2 * Real.pi`,
`PaperLib.Polygon.ofUnitCircleAngles θ` is strictly positively convex with respect to
`EuclideanGeometry.stdPlaneOrientation`. -/
theorem isStrictlyPosConvex_ofUnitCircleAngles {n : ℕ} (hn : 3 ≤ n) {θ : Fin n → ℝ}
    (hmono : StrictMono θ)
    (hspan : ∀ i j : Fin n, θ j - θ i < 2 * Real.pi) :
    (ofUnitCircleAngles θ).IsStrictlyPosConvex stdPlaneOrientation := by
  refine ⟨hn, fun i k hki hkr ↦ ?_⟩
  rw [_root_.Polygon.mem_openEdgeHalfPlane_iff, _root_.Polygon.edgeVec_def, vsub_eq_sub,
    vsub_eq_sub, stdPlaneOrientation_areaForm_apply]
  simp only [PiLp.sub_apply, ofUnitCircleAngles_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  -- Split into `i.1 + 1 < n` (forward edge `i → i+1`) vs `i.1 + 1 = n` (closing edge `n-1 → 0`)
  have hrot : ((finRotate n i : ℕ) = i.1 + 1 ∧ i.1 + 1 < n) ∨
      ((finRotate n i : ℕ) = 0 ∧ i.1 + 1 = n) := by
    have hc := Fin.coe_finRotate_eq_ite i
    split_ifs at hc with hlast
    · exact Or.inr ⟨hc, hlast⟩
    · exact Or.inl ⟨hc, by omega⟩
  rcases hrot with ⟨hnext, hlt_n⟩ | ⟨hzero, hlast⟩
  · let j : Fin n := finRotate n i
    have hij_lt : i < j := by change i.1 < (finRotate n i).1; omega
    rcases lt_or_gt_of_ne hki with hki_lt | hik_lt
    · -- `k < i < j`: triangle `(k, i, j)`
      have h1 := four_sin_pos_of_lt (hmono hki_lt) (hmono hij_lt) (hspan k j)
      have heq :
          (Real.cos (θ j) - Real.cos (θ i)) * (Real.sin (θ k) - Real.sin (θ i)) -
            (Real.sin (θ j) - Real.sin (θ i)) * (Real.cos (θ k) - Real.cos (θ i)) =
          (Real.cos (θ i) - Real.cos (θ k)) * (Real.sin (θ j) - Real.sin (θ k)) -
            (Real.sin (θ i) - Real.sin (θ k)) * (Real.cos (θ j) - Real.cos (θ k)) := by ring
      change 0 < (Real.cos (θ j) - Real.cos (θ i)) * (Real.sin (θ k) - Real.sin (θ i)) -
        (Real.sin (θ j) - Real.sin (θ i)) * (Real.cos (θ k) - Real.cos (θ i))
      rw [heq, trig_det_unit_circle]
      exact h1
    · rcases lt_or_gt_of_ne (show k ≠ j from hkr) with hkj_lt | hjk_lt
      · -- impossible since `i < k < j` and `j = i + 1`!
        exfalso
        have : i.1 < k.1 := hik_lt
        have : k.1 < j.1 := hkj_lt
        omega
      · -- `i < j < k`: directly `trig_det_unit_circle`!
        change 0 < (Real.cos (θ j) - Real.cos (θ i)) * (Real.sin (θ k) - Real.sin (θ i)) -
          (Real.sin (θ j) - Real.sin (θ i)) * (Real.cos (θ k) - Real.cos (θ i))
        rw [trig_det_unit_circle]
        exact four_sin_pos_of_lt (hmono hij_lt) (hmono hjk_lt) (hspan i k)
  · -- Closing edge: `i` is last (`i.1 + 1 = n`), `finRotate n i = 0`, and `0 < k < i`!
    let z0 : Fin n := finRotate n i
    have hz0_lt_k : z0 < k := by
      refine lt_of_le_of_ne (by change (finRotate n i).1 ≤ k.1; omega) fun heq ↦ hkr heq.symm
    have hk_lt_i : k < i := by
      refine lt_of_le_of_ne (by change k.1 ≤ i.1; omega) hki
    have h1 := four_sin_pos_of_lt (hmono hz0_lt_k) (hmono hk_lt_i) (hspan z0 i)
    change 0 < (Real.cos (θ z0) - Real.cos (θ i)) * (Real.sin (θ k) - Real.sin (θ i)) -
      (Real.sin (θ z0) - Real.sin (θ i)) * (Real.cos (θ k) - Real.cos (θ i))
    have heq :
        (Real.cos (θ z0) - Real.cos (θ i)) * (Real.sin (θ k) - Real.sin (θ i)) -
          (Real.sin (θ z0) - Real.sin (θ i)) * (Real.cos (θ k) - Real.cos (θ i)) =
        (Real.cos (θ k) - Real.cos (θ z0)) * (Real.sin (θ i) - Real.sin (θ z0)) -
          (Real.sin (θ k) - Real.sin (θ z0)) * (Real.cos (θ i) - Real.cos (θ z0)) := by ring
    rw [heq, trig_det_unit_circle]
    exact h1

end UnitCirclePolygons

end PaperLib.Polygon
