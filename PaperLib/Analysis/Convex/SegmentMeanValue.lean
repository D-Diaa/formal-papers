/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# First-Order Strict Monotonicity and Segment Rolle Theorems on Convex Sets

Affine line-segment pullback differentiability and its first-order scalar consequences in real
normed spaces:

1. **Line-segment pullback differentiability**: `τ ↦ g (AffineMap.lineMap x y τ)` inherits
   `HasDerivWithinAt`, `HasDerivAt`, and `deriv` equal to
   `fderiv ℝ g (AffineMap.lineMap x y t) (y - x)`.
2. **Strict directional monotonicity on convex segments**: continuity on `segment ℝ x y` and
   positivity of `fderiv ℝ g z (y - x)` on `openSegment ℝ x y` yield `StrictMonoOn` on `[0, 1]`,
   `g x < g y`, and `g x ≠ g y`, with convex-set and globally differentiable specializations.
3. **Directional and coordinate segment Rolle theorems**: continuity on `segment ℝ x y`,
   differentiability on `openSegment ℝ x y`, and `g x = g y` yield `c ∈ openSegment ℝ x y` with
   `fderiv ℝ g c (y - x) = 0`, convex-set specializations, coordinate Rolle theorems on
   `EuclideanSpace ℝ ι`, and `TauCeti.coordinateDeriv [i] g c = 0` on `TauCeti.CoordinateSpace n`.
4. **Non-vacuity and sharpness witnesses**: `[Nontrivial]` planar witnesses on
   `EuclideanSpace ℝ (Fin 2)` and sharpness counterexamples on `ℝ` for missing convexity, sign
   changes, and endpoint discontinuity.

## Main declarations

* Pullback: `Convex.hasDerivWithinAt_lineMap_of_fderiv`, `Convex.hasDerivAt_lineMap_of_fderiv`,
  `Convex.deriv_lineMap_of_fderiv`
* Strict monotonicity: `Convex.strictMonoOn_lineMap_of_fderiv_pos`,
  `Convex.lt_of_fderiv_pos_on_segment`, `Convex.ne_of_fderiv_pos_on_segment`,
  `Convex.lt_of_fderiv_pos`, `Convex.ne_of_fderiv_pos`,
  `Convex.lt_of_fderiv_pos_of_differentiable`, `Convex.ne_of_fderiv_pos_of_differentiable`,
  `Convex.lt_of_differentiable_fderiv_pos_on_segment`,
  `Convex.ne_of_differentiable_fderiv_pos_on_segment`
* Segment and coordinate Rolle: `Convex.exists_fderiv_eq_zero_of_eq_on_segment`,
  `Convex.exists_mem_fderiv_eq_zero_of_eq_on_segment`, `Convex.exists_mem_fderiv_eq_zero_of_eq`,
  `Convex.exists_fderiv_eq_zero_of_eq`, `Convex.exists_fderiv_single_eq_zero_of_eq_add_smul`,
  `Convex.exists_mem_fderiv_single_eq_zero_of_eq_add_smul`,
  `Convex.exists_coordinateDeriv_eq_zero_of_eq_add_smul`
* Witnesses: `Convex.strictMono_witness_euclideanFinTwo`,
  `Convex.coordinateRolle_witness_euclideanFinTwo`,
  `Convex.not_lt_of_fderiv_pos_of_nonconvex_witness`,
  `Convex.not_rolle_of_endpoint_discontinuity_witness`
-/

public section

namespace Convex

/-! ### Line-segment pullback differentiability -/

section Pullback

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pullback `HasDerivWithinAt` of `g : E → F` along `AffineMap.lineMap x y` at `t` within `T`. -/
theorem hasDerivWithinAt_lineMap_of_fderiv {g : E → F} {x y : E} {T : Set ℝ} {t : ℝ}
    (hg : DifferentiableAt ℝ g (AffineMap.lineMap x y t)) :
    HasDerivWithinAt (fun τ : ℝ ↦ g (AffineMap.lineMap x y τ))
      (fderiv ℝ g (AffineMap.lineMap x y t) (y - x)) T t :=
  hg.hasFDerivAt.comp_hasDerivWithinAt t AffineMap.hasDerivWithinAt_lineMap

/-- Pullback `HasDerivAt` of `g : E → F` along `AffineMap.lineMap x y` at `t`. -/
theorem hasDerivAt_lineMap_of_fderiv {g : E → F} {x y : E} {t : ℝ}
    (hg : DifferentiableAt ℝ g (AffineMap.lineMap x y t)) :
    HasDerivAt (fun τ : ℝ ↦ g (AffineMap.lineMap x y τ))
      (fderiv ℝ g (AffineMap.lineMap x y t) (y - x)) t :=
  hg.hasFDerivAt.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap

/-- Formula for `deriv (fun τ : ℝ ↦ g (AffineMap.lineMap x y τ)) t` via `fderiv`. -/
theorem deriv_lineMap_of_fderiv {g : E → F} {x y : E} {t : ℝ}
    (hg : DifferentiableAt ℝ g (AffineMap.lineMap x y t)) :
    deriv (fun τ : ℝ ↦ g (AffineMap.lineMap x y τ)) t =
      fderiv ℝ g (AffineMap.lineMap x y t) (y - x) :=
  (hasDerivAt_lineMap_of_fderiv hg).deriv

end Pullback

/-! ### Strict directional monotonicity on convex segments -/

section StrictMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `g : E → ℝ` is continuous on `segment ℝ x y`, differentiable on `openSegment ℝ x y`, and
satisfies `0 < fderiv ℝ g z (y - x)` there, `t ↦ g (AffineMap.lineMap x y t)` is strictly
monotone on `Set.Icc 0 1`. -/
theorem strictMonoOn_lineMap_of_fderiv_pos {g : E → ℝ} {x y : E}
    (hg_cont : ContinuousOn g (segment ℝ x y))
    (hg_diff : ∀ z ∈ openSegment ℝ x y, DifferentiableAt ℝ g z)
    (hpos : ∀ z ∈ openSegment ℝ x y, 0 < fderiv ℝ g z (y - x)) :
    StrictMonoOn (fun t : ℝ ↦ g (AffineMap.lineMap x y t)) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1) ?_ fun t ht ↦ ?_
  · exact hg_cont.comp AffineMap.lineMap_continuous.continuousOn
      fun t ht ↦ lineMap_mem_segment ℝ x y ht
  · rw [interior_Icc] at ht
    have hz : AffineMap.lineMap x y t ∈ openSegment ℝ x y := lineMap_mem_openSegment ℝ x y ht
    rw [deriv_lineMap_of_fderiv (hg_diff _ hz)]
    exact hpos _ hz

/-- Strict increase `g x < g y` from continuity on `segment ℝ x y` and positivity of
`fderiv ℝ g z (y - x)` on `openSegment ℝ x y`. -/
theorem lt_of_fderiv_pos_on_segment {g : E → ℝ} {x y : E}
    (hg_cont : ContinuousOn g (segment ℝ x y))
    (hg_diff : ∀ z ∈ openSegment ℝ x y, DifferentiableAt ℝ g z)
    (hpos : ∀ z ∈ openSegment ℝ x y, 0 < fderiv ℝ g z (y - x)) :
    g x < g y := by
  have hmono := strictMonoOn_lineMap_of_fderiv_pos hg_cont hg_diff hpos
  simpa [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using
    hmono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one

/-- Distinctness `g x ≠ g y` from continuity on `segment ℝ x y` and positivity of
`fderiv ℝ g z (y - x)` on `openSegment ℝ x y`. -/
theorem ne_of_fderiv_pos_on_segment {g : E → ℝ} {x y : E}
    (hg_cont : ContinuousOn g (segment ℝ x y))
    (hg_diff : ∀ z ∈ openSegment ℝ x y, DifferentiableAt ℝ g z)
    (hpos : ∀ z ∈ openSegment ℝ x y, 0 < fderiv ℝ g z (y - x)) :
    g x ≠ g y :=
  (lt_of_fderiv_pos_on_segment hg_cont hg_diff hpos).ne

/-- Strict increase `g x < g y` on a convex set `s` when `g` is differentiable on `s` and
`0 < fderiv ℝ g z (y - x)` on `s`. -/
theorem lt_of_fderiv_pos {s : Set E} (hs : Convex ℝ s) {g : E → ℝ} {x y : E}
    (hg : ∀ z ∈ s, DifferentiableAt ℝ g z)
    (hpos : ∀ z ∈ s, 0 < fderiv ℝ g z (y - x)) (hx : x ∈ s) (hy : y ∈ s) :
    g x < g y :=
  lt_of_fderiv_pos_on_segment
    (fun z hz ↦ (hg z (hs.segment_subset hx hy hz)).continuousAt.continuousWithinAt)
    (fun z hz ↦ hg z (hs.openSegment_subset hx hy hz))
    (fun z hz ↦ hpos z (hs.openSegment_subset hx hy hz))

/-- Distinctness `g x ≠ g y` on a convex set `s` when `g` is differentiable on `s` and
`0 < fderiv ℝ g z (y - x)` on `s`. -/
theorem ne_of_fderiv_pos {s : Set E} (hs : Convex ℝ s) {g : E → ℝ} {x y : E}
    (hg : ∀ z ∈ s, DifferentiableAt ℝ g z)
    (hpos : ∀ z ∈ s, 0 < fderiv ℝ g z (y - x)) (hx : x ∈ s) (hy : y ∈ s) :
    g x ≠ g y :=
  (hs.lt_of_fderiv_pos hg hpos hx hy).ne

/-- Strict increase `g x < g y` on a convex set `s` for globally differentiable `g : E → ℝ` with
`0 < fderiv ℝ g z (y - x)` on `s`. -/
theorem lt_of_fderiv_pos_of_differentiable {s : Set E} (hs : Convex ℝ s) {g : E → ℝ} {x y : E}
    (hg : Differentiable ℝ g) (hpos : ∀ z ∈ s, 0 < fderiv ℝ g z (y - x))
    (hx : x ∈ s) (hy : y ∈ s) : g x < g y :=
  hs.lt_of_fderiv_pos (fun z _ ↦ hg z) hpos hx hy

/-- Distinctness `g x ≠ g y` on a convex set `s` for globally differentiable `g : E → ℝ` with
`0 < fderiv ℝ g z (y - x)` on `s`. -/
theorem ne_of_fderiv_pos_of_differentiable {s : Set E} (hs : Convex ℝ s) {g : E → ℝ} {x y : E}
    (hg : Differentiable ℝ g) (hpos : ∀ z ∈ s, 0 < fderiv ℝ g z (y - x))
    (hx : x ∈ s) (hy : y ∈ s) : g x ≠ g y :=
  (hs.lt_of_fderiv_pos_of_differentiable hg hpos hx hy).ne

/-- Strict increase `g x < g y` for globally differentiable `g : E → ℝ` with
`0 < fderiv ℝ g z (y - x)` on `openSegment ℝ x y`. -/
theorem lt_of_differentiable_fderiv_pos_on_segment {g : E → ℝ} {x y : E}
    (hg : Differentiable ℝ g) (hpos : ∀ z ∈ openSegment ℝ x y, 0 < fderiv ℝ g z (y - x)) :
    g x < g y :=
  lt_of_fderiv_pos_on_segment hg.continuous.continuousOn (fun z _ ↦ hg z) hpos

/-- Distinctness `g x ≠ g y` for globally differentiable `g : E → ℝ` with
`0 < fderiv ℝ g z (y - x)` on `openSegment ℝ x y`. -/
theorem ne_of_differentiable_fderiv_pos_on_segment {g : E → ℝ} {x y : E}
    (hg : Differentiable ℝ g) (hpos : ∀ z ∈ openSegment ℝ x y, 0 < fderiv ℝ g z (y - x)) :
    g x ≠ g y :=
  (lt_of_differentiable_fderiv_pos_on_segment hg hpos).ne

end StrictMonotonicity

/-! ### Directional and coordinate Rolle theorems on convex segments -/

section Rolle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Directional Rolle theorem on a segment**: returns `c ∈ openSegment ℝ x y` with
`fderiv ℝ g c (y - x) = 0`. -/
theorem exists_fderiv_eq_zero_of_eq_on_segment {g : E → ℝ} {x y : E}
    (hg_cont : ContinuousOn g (segment ℝ x y))
    (hg_diff : ∀ z ∈ openSegment ℝ x y, DifferentiableAt ℝ g z) (heq : g x = g y) :
    ∃ c ∈ openSegment ℝ x y, fderiv ℝ g c (y - x) = 0 := by
  have hcont : ContinuousOn (fun t : ℝ ↦ g (AffineMap.lineMap x y t)) (Set.Icc (0 : ℝ) 1) :=
    hg_cont.comp AffineMap.lineMap_continuous.continuousOn
      fun t ht ↦ lineMap_mem_segment ℝ x y ht
  have hend : g (AffineMap.lineMap x y (0 : ℝ)) = g (AffineMap.lineMap x y (1 : ℝ)) := by
    simp [heq]
  obtain ⟨t, ht, hzero⟩ := exists_hasDerivAt_eq_zero zero_lt_one hcont hend fun t ht ↦
    hasDerivAt_lineMap_of_fderiv (hg_diff _ (lineMap_mem_openSegment ℝ x y ht))
  exact ⟨AffineMap.lineMap x y t, lineMap_mem_openSegment ℝ x y ht, hzero⟩

/-- **Directional Rolle theorem on a convex set** under segment regularity: returns
`c ∈ openSegment ℝ x y ∩ s` with `fderiv ℝ g c (y - x) = 0`. -/
theorem exists_mem_fderiv_eq_zero_of_eq_on_segment {s : Set E} (hs : Convex ℝ s) {g : E → ℝ}
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) (hg_cont : ContinuousOn g (segment ℝ x y))
    (hg_diff : ∀ z ∈ openSegment ℝ x y, DifferentiableAt ℝ g z) (heq : g x = g y) :
    ∃ c ∈ openSegment ℝ x y ∩ s, fderiv ℝ g c (y - x) = 0 := by
  obtain ⟨c, hc, hzero⟩ := exists_fderiv_eq_zero_of_eq_on_segment hg_cont hg_diff heq
  exact ⟨c, ⟨hc, hs.openSegment_subset hx hy hc⟩, hzero⟩

/-- **Directional Rolle theorem on a convex set** for `g` differentiable on `s`: returns
`c ∈ openSegment ℝ x y ∩ s` with `fderiv ℝ g c (y - x) = 0`. -/
theorem exists_mem_fderiv_eq_zero_of_eq {s : Set E} (hs : Convex ℝ s) {g : E → ℝ}
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) (hg : ∀ z ∈ s, DifferentiableAt ℝ g z) (heq : g x = g y) :
    ∃ c ∈ openSegment ℝ x y ∩ s, fderiv ℝ g c (y - x) = 0 :=
  hs.exists_mem_fderiv_eq_zero_of_eq_on_segment hx hy
    (fun z hz ↦ (hg z (hs.segment_subset hx hy hz)).continuousAt.continuousWithinAt)
    (fun z hz ↦ hg z (hs.openSegment_subset hx hy hz)) heq

/-- **Directional Rolle theorem** for globally differentiable `g : E → ℝ`. -/
theorem exists_fderiv_eq_zero_of_eq {g : E → ℝ} {x y : E} (hg : Differentiable ℝ g)
    (heq : g x = g y) :
    ∃ c ∈ openSegment ℝ x y, fderiv ℝ g c (y - x) = 0 :=
  exists_fderiv_eq_zero_of_eq_on_segment hg.continuous.continuousOn (fun z _ ↦ hg z) heq

/-- **Coordinate Rolle theorem on `EuclideanSpace ℝ ι`**: equal values at `x` and
`x + t • EuclideanSpace.single i 1` (`t ≠ 0`) yield `c` in the open segment where
`fderiv ℝ g c (EuclideanSpace.single i 1) = 0`. -/
theorem exists_fderiv_single_eq_zero_of_eq_add_smul {ι : Type*} [Finite ι] [DecidableEq ι]
    {g : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι} {i : ι} {t : ℝ} (ht : t ≠ 0)
    (hg_cont : ContinuousOn g (segment ℝ x (x + t • EuclideanSpace.single i 1)))
    (hg_diff : ∀ z ∈ openSegment ℝ x (x + t • EuclideanSpace.single i 1),
      DifferentiableAt ℝ g z)
    (heq : g x = g (x + t • EuclideanSpace.single i 1)) :
    ∃ c ∈ openSegment ℝ x (x + t • EuclideanSpace.single i 1),
      fderiv ℝ g c (EuclideanSpace.single i 1) = 0 := by
  have hfin : Fintype ι := Fintype.ofFinite ι
  obtain ⟨c, hc, hzero⟩ := exists_fderiv_eq_zero_of_eq_on_segment hg_cont hg_diff heq
  rw [add_sub_cancel_left, map_smul, smul_eq_mul] at hzero
  exact ⟨c, hc, (mul_eq_zero.mp hzero).resolve_left ht⟩

/-- **Coordinate Rolle theorem on a convex subset of `EuclideanSpace ℝ ι`**: returns a critical
point in `openSegment ℝ x (x + t • EuclideanSpace.single i 1) ∩ s`. -/
theorem exists_mem_fderiv_single_eq_zero_of_eq_add_smul {ι : Type*} [Finite ι] [DecidableEq ι]
    {s : Set (EuclideanSpace ℝ ι)} (hs : Convex ℝ s) {g : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} {i : ι} {t : ℝ} (hx : x ∈ s)
    (hy : x + t • EuclideanSpace.single i 1 ∈ s) (ht : t ≠ 0)
    (hg_cont : ContinuousOn g (segment ℝ x (x + t • EuclideanSpace.single i 1)))
    (hg_diff : ∀ z ∈ openSegment ℝ x (x + t • EuclideanSpace.single i 1),
      DifferentiableAt ℝ g z)
    (heq : g x = g (x + t • EuclideanSpace.single i 1)) :
    ∃ c ∈ openSegment ℝ x (x + t • EuclideanSpace.single i 1) ∩ s,
      fderiv ℝ g c (EuclideanSpace.single i 1) = 0 := by
  obtain ⟨c, hc, hzero⟩ := exists_fderiv_single_eq_zero_of_eq_add_smul ht hg_cont hg_diff heq
  exact ⟨c, ⟨hc, hs.openSegment_subset hx hy hc⟩, hzero⟩

/-- **Coordinate Rolle theorem for `TauCeti.coordinateDeriv`**: on a convex subset `s` of
`TauCeti.CoordinateSpace n`, equal values at `x` and `x + t • EuclideanSpace.single i 1` (`t ≠ 0`)
yield `c ∈ s` with `TauCeti.coordinateDeriv [i] g c = 0`. -/
theorem exists_coordinateDeriv_eq_zero_of_eq_add_smul {n : ℕ}
    {s : Set (TauCeti.CoordinateSpace n)} (hs : Convex ℝ s)
    {g : TauCeti.CoordinateSpace n → ℝ} {x : TauCeti.CoordinateSpace n}
    {i : Fin n} {t : ℝ} (hx : x ∈ s) (hy : x + t • EuclideanSpace.single i 1 ∈ s) (ht : t ≠ 0)
    (hg_cont : ContinuousOn g (segment ℝ x (x + t • EuclideanSpace.single i 1)))
    (hg_diff : ∀ z ∈ openSegment ℝ x (x + t • EuclideanSpace.single i 1),
      DifferentiableAt ℝ g z)
    (heq : g x = g (x + t • EuclideanSpace.single i 1)) :
    ∃ c ∈ s, TauCeti.coordinateDeriv [i] g c = 0 := by
  obtain ⟨c, hc, hzero⟩ :=
    hs.exists_mem_fderiv_single_eq_zero_of_eq_add_smul hx hy ht hg_cont hg_diff heq
  refine ⟨c, hc.2, ?_⟩
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  exact hzero

end Rolle

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive strict monotonicity witness on the closed unit ball in `EuclideanSpace ℝ (Fin 2)`. -/
theorem strictMono_witness_euclideanFinTwo :
    let s : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let x : EuclideanSpace ℝ (Fin 2) := (-1 / 2 : ℝ) • EuclideanSpace.single 0 1
    let y : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single 1 1
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ v 0 + 2 * v 1
    Convex ℝ s ∧ x ∈ s ∧ y ∈ s ∧
      (∀ z ∈ s, DifferentiableAt ℝ g z ∧ 0 < fderiv ℝ g z (y - x)) ∧ g x < g y := by
  let s : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let x : EuclideanSpace ℝ (Fin 2) := (-1 / 2 : ℝ) • EuclideanSpace.single 0 1
  let y : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single 1 1
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ v 0 + 2 * v 1
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := p0 + (2 : ℝ) • p1
  have hs : Convex ℝ s := convex_closedBall 0 1
  have hsingle (i : Fin 2) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
  have hx : x ∈ s := by
    simp only [s, Metric.mem_closedBall, dist_zero_right, x, norm_smul, hsingle 0, mul_one,
      Real.norm_eq_abs]; norm_num
  have hy : y ∈ s := by
    simp only [s, Metric.mem_closedBall, dist_zero_right, y, norm_smul, hsingle 1, mul_one,
      Real.norm_eq_abs]; norm_num
  have hg_eq : g = ⇑L := by funext v; simp [g, L, p0, p1]
  have hdiff (z : EuclideanSpace ℝ (Fin 2)) : DifferentiableAt ℝ g z := by
    rw [hg_eq]; exact L.differentiableAt
  have hpos (z : EuclideanSpace ℝ (Fin 2)) : 0 < fderiv ℝ g z (y - x) := by
    rw [hg_eq, L.hasFDerivAt.fderiv]
    simp only [L, p0, p1, add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, PiLp.sub_apply,
      x, y, PiLp.smul_apply, PiLp.single_apply]; norm_num
  exact ⟨hs, hx, hy, fun z _ ↦ ⟨hdiff z, hpos z⟩,
    hs.lt_of_fderiv_pos (fun z _ ↦ hdiff z) (fun z _ ↦ hpos z) hx hy⟩

/-- Positive coordinate Rolle witness on the closed unit ball in `TauCeti.CoordinateSpace 2`. -/
theorem coordinateRolle_witness_euclideanFinTwo :
    let s : Set (TauCeti.CoordinateSpace 2) := Metric.closedBall 0 1
    let x : TauCeti.CoordinateSpace 2 := 0
    let e0 : TauCeti.CoordinateSpace 2 := EuclideanSpace.single 0 1
    let g : TauCeti.CoordinateSpace 2 → ℝ := fun v ↦ v 0 * (1 - v 0)
    Convex ℝ s ∧ x ∈ s ∧ x + (1 : ℝ) • e0 ∈ s ∧ g x = g (x + (1 : ℝ) • e0) ∧
      ∃ c ∈ s, TauCeti.coordinateDeriv [0] g c = 0 := by
  let s : Set (TauCeti.CoordinateSpace 2) := Metric.closedBall 0 1
  let x : TauCeti.CoordinateSpace 2 := 0
  let e0 : TauCeti.CoordinateSpace 2 := EuclideanSpace.single 0 1
  let g : TauCeti.CoordinateSpace 2 → ℝ := fun v ↦ v 0 * (1 - v 0)
  let p0 : TauCeti.CoordinateSpace 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hs : Convex ℝ s := convex_closedBall 0 1
  have hx : x ∈ s := Metric.mem_closedBall_self zero_le_one
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hy : x + (1 : ℝ) • e0 ∈ s := by
    simp [s, x, Metric.mem_closedBall, dist_zero_right, he0_norm]
  have hdiff (z : TauCeti.CoordinateSpace 2) : DifferentiableAt ℝ g z :=
    p0.differentiableAt.mul ((differentiableAt_const (1 : ℝ)).sub p0.differentiableAt)
  have heq : g x = g (x + (1 : ℝ) • e0) := by simp [g, x, e0]
  have hrolle := hs.exists_coordinateDeriv_eq_zero_of_eq_add_smul hx hy one_ne_zero
    (fun z _ ↦ (hdiff z).continuousAt.continuousWithinAt) (fun z _ ↦ hdiff z) heq
  exact ⟨hs, hx, hy, heq, hrolle⟩

/-- Sharpness counterexample: on `{0, 1} ⊆ ℝ`, `g x = 2 * x ^ 3 - 3 * x ^ 2 + x` has positive
derivative `1` on `{0, 1}` yet `g 0 = g 1`, while on `[0, 1]` its derivative changes sign at
`1 / 2` and fails `StrictMonoOn`. -/
theorem not_lt_of_fderiv_pos_of_nonconvex_witness :
    let s : Set ℝ := {0, 1}
    let g : ℝ → ℝ := fun x ↦ 2 * x ^ 3 - 3 * x ^ 2 + x
    ¬ Convex ℝ s ∧ (0 : ℝ) ∈ s ∧ (1 : ℝ) ∈ s ∧ Differentiable ℝ g ∧
      (∀ z ∈ s, 0 < fderiv ℝ g z (1 - 0)) ∧ g 0 = g 1 ∧
      ¬ (∃ c ∈ s, fderiv ℝ g c (1 - 0) = 0) ∧
      fderiv ℝ g (1 / 2) (1 - 0) < 0 ∧
      ¬ StrictMonoOn (fun t : ℝ ↦ g (AffineMap.lineMap 0 1 t)) (Set.Icc 0 1) := by
  let s : Set ℝ := {0, 1}
  let g : ℝ → ℝ := fun x ↦ 2 * x ^ 3 - 3 * x ^ 2 + x
  have hnotconv : ¬ Convex ℝ s := by
    intro hs
    have hmid : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) ∈ s :=
      hs (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        (by norm_num) (by norm_num) (by norm_num)
    simp only [s, smul_eq_mul, mul_zero, zero_add, mul_one, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hmid
    norm_num at hmid
  have hderiv (z : ℝ) : HasDerivAt g (6 * z ^ 2 - 6 * z + 1) z :=
    ((((hasDerivAt_pow 3 z).const_mul (2 : ℝ)).sub
      ((hasDerivAt_pow 2 z).const_mul (3 : ℝ))).add (hasDerivAt_id z)).congr_deriv (by ring)
  have hdiff : Differentiable ℝ g := fun z ↦ (hderiv z).differentiableAt
  have hfderiv (z : ℝ) : fderiv ℝ g z (1 - 0) = 6 * z ^ 2 - 6 * z + 1 := by
    rw [sub_zero, fderiv_apply_one_eq_deriv, (hderiv z).deriv]
  have hs_pos : ∀ z ∈ s, 0 < fderiv ℝ g z (1 - 0) := by
    rintro z (rfl | rfl) <;> rw [hfderiv] <;> norm_num
  have heq : g 0 = g 1 := by simp [g]; norm_num
  have hnozero : ¬ (∃ c ∈ s, fderiv ℝ g c (1 - 0) = 0) :=
    fun ⟨c, hc, hc0⟩ ↦ (hs_pos c hc).ne' hc0
  have hneg : fderiv ℝ g (1 / 2) (1 - 0) < 0 := by rw [hfderiv]; norm_num
  have hnotmono : ¬ StrictMonoOn (fun t : ℝ ↦ g (AffineMap.lineMap 0 1 t)) (Set.Icc 0 1) := by
    intro hm
    have hlt := hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      zero_lt_one
    simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, heq] at hlt
    exact lt_irrefl _ hlt
  exact ⟨hnotconv, Set.mem_insert _ _, Set.mem_insert_of_mem _ (Set.mem_singleton _),
    hdiff, hs_pos, heq, hnozero, hneg, hnotmono⟩

/-- Sharpness counterexample: dropping endpoint continuity at `1`, `h x = if x < 1 then x else 0`
has derivative `1 > 0` on `openSegment ℝ 0 1` and `h 0 = h 1`, yet fails continuity on
`segment ℝ 0 1`, Rolle's conclusion, and `h 0 < h 1`. -/
theorem not_rolle_of_endpoint_discontinuity_witness :
    let h : ℝ → ℝ := fun x ↦ if x < 1 then x else 0
    (∀ z ∈ openSegment ℝ (0 : ℝ) 1, DifferentiableAt ℝ h z ∧ 0 < fderiv ℝ h z (1 - 0)) ∧
      h 0 = h 1 ∧ ¬ ContinuousOn h (segment ℝ 0 1) ∧
      ¬ (∃ c ∈ openSegment ℝ (0 : ℝ) 1, fderiv ℝ h c (1 - 0) = 0) ∧ ¬ h 0 < h 1 := by
  let h : ℝ → ℝ := fun x ↦ if x < 1 then x else 0
  have hlocal (z : ℝ) (hz : z ∈ openSegment ℝ (0 : ℝ) 1) :
      DifferentiableAt ℝ h z ∧ fderiv ℝ h z (1 - 0) = 1 := by
    have hev : h =ᶠ[nhds z] id := by
      filter_upwards [isOpen_Iio.mem_nhds ((openSegment_subset_Ioo zero_lt_one) hz).2] with y hy
      simp [h, Set.mem_Iio.mp hy]
    refine ⟨differentiableAt_id.congr_of_eventuallyEq hev, ?_⟩
    rw [sub_zero, fderiv_apply_one_eq_deriv, hev.deriv_eq, deriv_id z]
  have hnotcont : ¬ ContinuousOn h (segment ℝ 0 1) := by
    intro hcont
    have hcont_at : ContinuousWithinAt h (Set.Icc 0 1) 1 := by
      rw [← segment_eq_Icc (zero_le_one : (0 : ℝ) ≤ 1)]; exact hcont 1 (right_mem_segment ℝ 0 1)
    have hlt_tend : Filter.Tendsto h (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
      have h1 : h 1 = 0 := by simp [h]
      exact h1 ▸ hcont_at.tendsto.mono_left (nhdsWithin_le_iff.mpr (Filter.mem_of_superset
        (Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)) Set.Ioo_subset_Icc_self))
    have hid_tend : Filter.Tendsto (id : ℝ → ℝ) (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 1) :=
      continuousAt_id.continuousWithinAt.tendsto
    have heq_ev : h =ᶠ[nhdsWithin (1 : ℝ) (Set.Iio 1)] id := by
      filter_upwards [self_mem_nhdsWithin] with y hy; simp [h, Set.mem_Iio.mp hy]
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hlt_tend (hid_tend.congr' heq_ev.symm)
    norm_num at h01
  have heq : h 0 = h 1 := by simp [h]
  exact ⟨fun z hz ↦ ⟨(hlocal z hz).1, by rw [(hlocal z hz).2]; norm_num⟩, heq, hnotcont,
    fun ⟨c, hc, hc0⟩ ↦ by linarith [(hlocal c hc).2], heq.not_lt⟩

end Witnesses

end Convex
