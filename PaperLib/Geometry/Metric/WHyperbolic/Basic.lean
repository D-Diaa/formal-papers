/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.MetricSpace.TakahashiConvex

import Mathlib.Analysis.Normed.Module.Convex

/-!
# $W$-Spaces and $W$-Hyperbolic Spaces

This module (`PaperLib.Geometry.Metric.WHyperbolic.Basic`) develops Takahashi's convexity
structures ($W$-spaces) and Kohlenbach's $W$-hyperbolic spaces over
`PaperLib.Topology.MetricSpace.TakahashiConvex` and `Mathlib`:

- Bundled convex-combination structures `PaperLib.Metric.WSpaceStructure` (`@[ext]` on `combo`),
  subset convexity `PaperLib.Metric.WSpaceStructure.IsConvex`, and subspace restriction `restrict`.
- Kohlenbach's $W$-hyperbolic axioms `(W1)`–`(W4)` packaged as the `Prop` mixin
  `PaperLib.Metric.WSpaceStructure.IsWHyperbolic`, together with the canonical distance identities
  `dist_left_combo_eq`, `dist_right_combo_eq`, `combo_self`, `combo_zero`, `combo_one`, joint
  convexity `isConvex_closedBall`, joint continuity on `X × X × [0, 1]`, and the four-point
  mixed-parameter estimates `dist_combo_combo_le_add_abs` and
  `dist_combo_combo_le_add_abs_symm`.
- Canonical bridge to `Metric.TakahashiConvexStructure` (`toTakahashiConvexStructure`).
- The canonical affine $W$-hyperbolic structure on real seminormed spaces (`ofNormedSpace`), plus
  positive and negative witnesses on `ℝ`, `[0, 1]`, and `Bool`.

## Main declarations

- `PaperLib.Metric.WSpaceStructure`, `PaperLib.Metric.WSpaceStructure.IsConvex`,
  `PaperLib.Metric.WSpaceStructure.restrict`
- `PaperLib.Metric.WSpaceStructure.IsWHyperbolic`
- `PaperLib.Metric.WSpaceStructure.dist_left_combo_eq`,
  `PaperLib.Metric.WSpaceStructure.dist_right_combo_eq`,
  `PaperLib.Metric.WSpaceStructure.combo_self`, `PaperLib.Metric.WSpaceStructure.combo_zero`,
  `PaperLib.Metric.WSpaceStructure.combo_one`,
  `PaperLib.Metric.WSpaceStructure.dist_combo_combo_le_add_abs`,
  `PaperLib.Metric.WSpaceStructure.dist_combo_combo_le_add_abs_symm`,
  `PaperLib.Metric.WSpaceStructure.isConvex_closedBall`,
  `PaperLib.Metric.WSpaceStructure.continuousOn_combo`
- `PaperLib.Metric.WSpaceStructure.toTakahashiConvexStructure`,
  `PaperLib.Metric.WSpaceStructure.ofNormedSpace`
- `PaperLib.Metric.nonempty_wHyperbolic_real`,
  `PaperLib.Metric.isConvex_Icc_zero_one_ofNormedSpace`,
  `PaperLib.Metric.not_exists_isWHyperbolic_bool`
-/

public section

open Function Metric Set
open scoped Topology unitInterval

namespace PaperLib.Metric

/-- A *$W$-space structure* on a pseudometric space `(X, d)` is a convex-combination map
`combo : X → X → ℝ → X`, where `combo x y t` represents `(1 - t) x + t y` for `t ∈ [0, 1]`. -/
@[ext]
structure WSpaceStructure (X : Type*) [PseudoMetricSpace X] where
  /-- Abstract convex combination `(1 - t) x + t y`. -/
  combo : X → X → ℝ → X

namespace WSpaceStructure

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X] (W : WSpaceStructure X)

/-- A subset `C ⊆ X` is *$W$-convex* if `W.combo x y t ∈ C` for all `x, y ∈ C` and
`t ∈ [0, 1]`. -/
def IsConvex (C : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t⦄, t ∈ Icc (0 : ℝ) 1 → W.combo x y t ∈ C

/-- Definitional equality for `WSpaceStructure.IsConvex`. -/
theorem isConvex_def (C : Set X) :
    W.IsConvex C =
      (∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t⦄, t ∈ Icc (0 : ℝ) 1 → W.combo x y t ∈ C) := by
  rfl

/-- Characterization of `WSpaceStructure.IsConvex`. -/
@[grind =]
theorem isConvex_iff {C : Set X} :
    W.IsConvex C ↔
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t⦄, t ∈ Icc (0 : ℝ) 1 → W.combo x y t ∈ C :=
  Iff.rfl

/-- The empty subset `∅` is $W$-convex. -/
theorem isConvex_empty : W.IsConvex (∅ : Set X) := fun _ hx ↦ hx.elim

/-- The ambient space `Set.univ` is $W$-convex. -/
theorem isConvex_univ : W.IsConvex (univ : Set X) := fun _ _ _ _ _ _ ↦ mem_univ _

/-- Binary intersection of $W$-convex subsets is $W$-convex. -/
theorem IsConvex.inter {C₁ C₂ : Set X} (h₁ : W.IsConvex C₁) (h₂ : W.IsConvex C₂) :
    W.IsConvex (C₁ ∩ C₂) :=
  fun _ hx _ hy _ ht ↦ ⟨h₁ hx.1 hy.1 ht, h₂ hx.2 hy.2 ht⟩

/-- Arbitrary intersection of $W$-convex subsets is $W$-convex. -/
theorem isConvex_iInter {ι : Sort*} {C : ι → Set X} (h : ∀ i, W.IsConvex (C i)) :
    W.IsConvex (⋂ i, C i) :=
  fun _ hx _ hy _ ht ↦ mem_iInter.2 fun i ↦ h i (mem_iInter.1 hx i) (mem_iInter.1 hy i) ht

/-- Restriction of a `WSpaceStructure` to a $W$-convex subset `C`. -/
noncomputable def restrict {C : Set X} (hC : W.IsConvex C) : WSpaceStructure C where
  combo x y t := if ht : t ∈ Icc (0 : ℝ) 1 then ⟨W.combo x y t, hC x.2 y.2 ht⟩ else x

@[simp, grind =]
theorem restrict_combo_of_mem {C : Set X} (hC : W.IsConvex C) (x y : C) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ((W.restrict hC).combo x y t : X) = W.combo x y t := by
  dsimp [restrict]
  split_ifs
  rfl

/-- Kohlenbach's $W$-hyperbolic space axioms `(W1)`–`(W4)` for a `WSpaceStructure`. -/
class IsWHyperbolic (W : WSpaceStructure X) : Prop where
  /-- `(W1)`: `d(z, W(x, y, t)) ≤ (1 - t) d(z, x) + t d(z, y)` for `t ∈ [0, 1]`. -/
  dist_combo_le : ∀ (z x y : X) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
    dist z (W.combo x y t) ≤ (1 - t) * dist z x + t * dist z y
  /-- `(W2)`: `d(W(x, y, s), W(x, y, t)) = |s - t| d(x, y)` for `s, t ∈ [0, 1]`. -/
  dist_combo_combo_left : ∀ (x y : X) {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
    dist (W.combo x y s) (W.combo x y t) = |s - t| * dist x y
  /-- `(W3)`: symmetry `W(x, y, t) = W(y, x, 1 - t)` for `t ∈ [0, 1]`. -/
  combo_symm : ∀ (x y : X) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
    W.combo x y t = W.combo y x (1 - t)
  /-- `(W4)`: `d(W(x, z, t), W(y, w, t)) ≤ (1 - t) d(x, y) + t d(z, w)` for `t ∈ [0, 1]`. -/
  dist_combo_combo_le : ∀ (x z y w : X) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
    dist (W.combo x z t) (W.combo y w t) ≤ (1 - t) * dist x y + t * dist z w

variable [W.IsWHyperbolic]

/-- Exact distance from the left endpoint: `d(x, W(x, y, t)) = t d(x, y)` for `t ∈ [0, 1]`. -/
theorem dist_left_combo_eq (x y : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist x (W.combo x y t) = t * dist x y := by
  have h1 : dist x (W.combo x y t) ≤ t * dist x y := by
    simpa only [dist_self, mul_zero, zero_add] using IsWHyperbolic.dist_combo_le (W := W) x x y ht
  have h2 : dist y (W.combo x y t) ≤ (1 - t) * dist x y := by
    simpa only [dist_self, mul_zero, add_zero, dist_comm y x] using
      IsWHyperbolic.dist_combo_le (W := W) y x y ht
  have htri : dist x y ≤ dist x (W.combo x y t) + dist y (W.combo x y t) := by
    rw [dist_comm y]; exact dist_triangle x (W.combo x y t) y
  linarith

/-- Exact distance from the right endpoint: `d(y, W(x, y, t)) = (1 - t) d(x, y)` for
`t ∈ [0, 1]`. -/
theorem dist_right_combo_eq (x y : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist y (W.combo x y t) = (1 - t) * dist x y := by
  have h1 : dist x (W.combo x y t) ≤ t * dist x y := by
    simpa only [dist_self, mul_zero, zero_add] using IsWHyperbolic.dist_combo_le (W := W) x x y ht
  have h2 : dist y (W.combo x y t) ≤ (1 - t) * dist x y := by
    simpa only [dist_self, mul_zero, add_zero, dist_comm y x] using
      IsWHyperbolic.dist_combo_le (W := W) y x y ht
  have htri : dist x y ≤ dist x (W.combo x y t) + dist y (W.combo x y t) := by
    rw [dist_comm y]; exact dist_triangle x (W.combo x y t) y
  linarith

/-- Closed balls are $W$-convex in any $W$-hyperbolic space. -/
theorem isConvex_closedBall (p : X) (r : ℝ) : W.IsConvex (closedBall p r) := by
  intro x hx y hy t ht
  rw [mem_closedBall, dist_comm] at hx hy ⊢
  have h := IsWHyperbolic.dist_combo_le (W := W) p x y ht
  nlinarith [ht.1, ht.2]

/-- Mixed-parameter `(W2)` + `(W4)` inequality:
`d(W(x, z, s), W(y, w, t)) ≤ (1 - s) d(x, y) + s d(z, w) + |s - t| d(y, w)`. -/
theorem dist_combo_combo_le_add_abs (x z y w : X) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (W.combo x z s) (W.combo y w t) ≤
      (1 - s) * dist x y + s * dist z w + |s - t| * dist y w := by
  have htri := dist_triangle (W.combo x z s) (W.combo y w s) (W.combo y w t)
  have h4 := IsWHyperbolic.dist_combo_combo_le (W := W) x z y w hs
  have h2 := IsWHyperbolic.dist_combo_combo_left (W := W) y w hs ht
  linarith

/-- Symmetric mixed-parameter `(W2)` + `(W4)` inequality (using `(W3)`):
`d(W(z, x, 1 - s), W(w, y, 1 - t)) ≤ s d(x, y) + (1 - s) d(z, w) + |s - t| d(y, w)`,
written in `W(x, z, s)` form as
`d(W(z, x, 1 - s), ...)` or directly for `s x + (1 - s) z = W(z, x, 1 - s)`. -/
theorem dist_combo_combo_le_add_abs_symm (x z y w : X) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (W.combo z x s) (W.combo w y t) ≤
      s * dist x y + (1 - s) * dist z w + |s - t| * dist y w := by
  have h := W.dist_combo_combo_le_add_abs z x w y hs ht
  rw [dist_comm w y] at h
  linarith

/-- Continuity of `(x, y, t) ↦ W.combo x y t` on `X × X × [0, 1]`. -/
theorem continuousOn_combo :
    ContinuousOn (fun p : X × X × ℝ ↦ W.combo p.1 p.2.1 p.2.2)
      (univ ×ˢ (univ ×ˢ Icc 0 1)) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨x, y, t⟩ ⟨_, _, ht⟩ ε hε
  set M := dist x y + 1
  have hM : 0 < M := by positivity
  set δ := min 1 (ε / (4 * M))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨x', y', s⟩ ⟨_, _, hs⟩ hdist
  rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at hdist
  obtain ⟨hxx', hyy', hst⟩ := hdist
  dsimp only at hxx' hyy' hst ⊢
  have hmix := W.dist_combo_combo_le_add_abs x' y' x y hs ht
  have h1 : dist x' x < δ := hxx'
  have h2 : dist y' y < δ := hyy'
  have h3 : |s - t| < δ := by rwa [Real.dist_eq] at hst
  have hlin : (1 - s) * dist x' x + s * dist y' y ≤ δ := by
    have ha := mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 hs.2)
    have hb := mul_le_mul_of_nonneg_left h2.le hs.1
    linarith
  have h3_le : |s - t| * dist x y ≤ δ * M :=
    mul_le_mul h3.le (by linarith [dist_nonneg (x := x) (y := y)]) dist_nonneg hδ.le
  have hδM : δ * M ≤ ε / 4 := by
    calc δ * M ≤ (ε / (4 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
      _ = ε / 4 := by field_simp
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδM' : δ ≤ δ * M :=
    le_mul_of_one_le_right hδ.le (by linarith [dist_nonneg (x := x) (y := y)])
  linarith

/-- Restriction of a $W$-hyperbolic space structure to a $W$-convex subset is $W$-hyperbolic. -/
instance instIsWHyperbolicRestrict {C : Set X} (hC : W.IsConvex C) :
    (W.restrict hC).IsWHyperbolic where
  dist_combo_le z x y {t} ht := by
    change dist (z : X) ((W.restrict hC).combo x y t : X) ≤ _
    rw [W.restrict_combo_of_mem hC x y ht]
    exact IsWHyperbolic.dist_combo_le (W := W) (z : X) (x : X) (y : X) ht
  dist_combo_combo_left x y {s t} hs ht := by
    change dist ((W.restrict hC).combo x y s : X) ((W.restrict hC).combo x y t : X) = _
    rw [W.restrict_combo_of_mem hC x y hs, W.restrict_combo_of_mem hC x y ht]
    exact IsWHyperbolic.dist_combo_combo_left (W := W) (x : X) (y : X) hs ht
  combo_symm x y {t} ht := by
    apply Subtype.ext
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
    rw [W.restrict_combo_of_mem hC x y ht, W.restrict_combo_of_mem hC y x ht']
    exact IsWHyperbolic.combo_symm (W := W) (x : X) (y : X) ht
  dist_combo_combo_le x z y w {t} ht := by
    change dist ((W.restrict hC).combo x z t : X) ((W.restrict hC).combo y w t : X) ≤ _
    rw [W.restrict_combo_of_mem hC x z ht, W.restrict_combo_of_mem hC y w ht]
    exact IsWHyperbolic.dist_combo_combo_le (W := W) (x : X) (z : X) (y : X) (w : X) ht

end PseudoMetricSpace

section MetricSpace

variable {X : Type*} [MetricSpace X] (W : WSpaceStructure X) [W.IsWHyperbolic]

/-- Idempotence `W(x, x, t) = x` for `t ∈ [0, 1]` in a $W$-hyperbolic metric space. -/
@[simp, grind =]
theorem combo_self (x : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : W.combo x x t = x := by
  have h := W.dist_left_combo_eq x x ht
  rw [dist_self, mul_zero] at h
  exact (dist_eq_zero.mp h).symm

/-- Left endpoint `W(x, y, 0) = x` in a $W$-hyperbolic metric space. -/
@[simp, grind =]
theorem combo_zero (x y : X) : W.combo x y 0 = x := by
  have h := W.dist_left_combo_eq x y (left_mem_Icc.mpr zero_le_one)
  rw [zero_mul] at h
  exact (dist_eq_zero.mp h).symm

/-- Right endpoint `W(x, y, 1) = y` in a $W$-hyperbolic metric space. -/
@[simp, grind =]
theorem combo_one (x y : X) : W.combo x y 1 = y := by
  have h := W.dist_right_combo_eq x y (right_mem_Icc.mpr zero_le_one)
  rw [sub_self, zero_mul] at h
  exact (dist_eq_zero.mp h).symm

/-- Canonical `Metric.TakahashiConvexStructure` induced by a $W$-hyperbolic structure, matching
Takahashi's left-weighted convention `t x + (1 - t) y = W(x, y, 1 - t)`. -/
def toTakahashiConvexStructure : TakahashiConvexStructure X where
  combo x y t := W.combo x y (1 - (t : ℝ))
  continuous_combo := by
    have hcomp : (fun p : X × X × unitInterval ↦ W.combo p.1 p.2.1 (1 - (p.2.2 : ℝ))) =
        (fun p : X × X × ℝ ↦ W.combo p.1 p.2.1 p.2.2) ∘
          (fun p : X × X × unitInterval ↦ (p.1, p.2.1, 1 - (p.2.2 : ℝ))) :=
      rfl
    rw [hcomp]
    refine W.continuousOn_combo.comp_continuous (by fun_prop) fun p ↦
      ⟨mem_univ _, mem_univ _, ⟨sub_nonneg.mpr p.2.2.2.2, sub_le_self _ p.2.2.2.1⟩⟩
  dist_combo_le u x y t := by
    have ht : 1 - (t : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr t.2.2, sub_le_self _ t.2.1⟩
    have h := IsWHyperbolic.dist_combo_le (W := W) u x y ht
    rwa [sub_sub_cancel] at h

@[simp, grind =]
theorem toTakahashiConvexStructure_combo (x y : X) (t : unitInterval) :
    W.toTakahashiConvexStructure.combo x y t = W.combo x y (1 - (t : ℝ)) := by
  rfl

end MetricSpace

section NormedSpace

/-- Canonical affine `WSpaceStructure` on any real seminormed vector space:
`W(x, y, t) = (1 - t) • x + t • y`. -/
def ofNormedSpace (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    WSpaceStructure E where
  combo x y t := (1 - t) • x + t • y

@[simp, grind =]
theorem ofNormedSpace_combo (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) (t : ℝ) : (ofNormedSpace E).combo x y t = (1 - t) • x + t • y := by
  rfl

/-- Every real seminormed vector space with its canonical affine structure is $W$-hyperbolic. -/
instance instIsWHyperbolicOfNormedSpace (E : Type*) [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] : (ofNormedSpace E).IsWHyperbolic where
  dist_combo_le z x y {t} ht := by
    rw [ofNormedSpace_combo, dist_eq_norm, dist_eq_norm, dist_eq_norm,
      show z - ((1 - t) • x + t • y) = (1 - t) • (z - x) + t • (z - y) by module]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2), Real.norm_of_nonneg ht.1]
  dist_combo_combo_left x y {s t} _ _ := by
    rw [ofNormedSpace_combo, ofNormedSpace_combo, dist_eq_norm, dist_comm x y, dist_eq_norm,
      show ((1 - s) • x + s • y) - ((1 - t) • x + t • y) = (s - t) • (y - x) by module,
      norm_smul, Real.norm_eq_abs]
  combo_symm x y {_} _ := by
    simp only [ofNormedSpace_combo, sub_sub_cancel, add_comm]
  dist_combo_combo_le x z y w {t} ht := by
    rw [ofNormedSpace_combo, ofNormedSpace_combo, dist_eq_norm, dist_eq_norm, dist_eq_norm,
      show ((1 - t) • x + t • z) - ((1 - t) • y + t • w) =
        (1 - t) • (x - y) + t • (z - w) by module]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2), Real.norm_of_nonneg ht.1]

/-- On a real seminormed space, `(ofNormedSpace E).IsConvex C` coincides with `Convex ℝ C`. -/
theorem isConvex_ofNormedSpace_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} : (ofNormedSpace E).IsConvex C ↔ Convex ℝ C := by
  refine ⟨fun hC x hx y hy a b ha hb hab ↦ ?_,
    fun hC x hx y hy t ht ↦ hC hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)⟩
  have hb_mem : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  rw [show a = 1 - b by linarith]
  exact hC hx hy hb_mem

end NormedSpace

end WSpaceStructure

section Witnesses

/-- Positive witness: `ℝ` with its canonical affine structure is $W$-hyperbolic. -/
theorem nonempty_wHyperbolic_real :
    ∃ W : WSpaceStructure ℝ, W.IsWHyperbolic :=
  ⟨WSpaceStructure.ofNormedSpace ℝ, inferInstance⟩

/-- Positive convexity witness: `[0, 1] ⊆ ℝ` is $W$-convex for `ofNormedSpace ℝ`. -/
theorem isConvex_Icc_zero_one_ofNormedSpace :
    (WSpaceStructure.ofNormedSpace ℝ).IsConvex (Icc (0 : ℝ) 1) :=
  WSpaceStructure.isConvex_ofNormedSpace_iff.mpr (convex_Icc 0 1)

/-- Negative sharpness witness: `Bool` under any `MetricSpace` admits no $W$-hyperbolic
structure, since `(W2)` injects `ℕ` into `Bool`. -/
theorem not_exists_isWHyperbolic_bool (m : MetricSpace Bool) :
    ¬ ∃ W : @WSpaceStructure Bool m.toPseudoMetricSpace, @WSpaceStructure.IsWHyperbolic Bool
      m.toPseudoMetricSpace W := by
  rintro ⟨W, hW⟩
  let f : ℕ → Bool := fun n ↦ W.combo false true (1 / ((n : ℝ) + 1))
  have hinj : Injective f := fun a b hab ↦ by
    have ha : (1 / ((a : ℝ) + 1)) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) a]) (by positivity)⟩
    have hb : (1 / ((b : ℝ) + 1)) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) b]) (by positivity)⟩
    have hd : @dist Bool m.toPseudoMetricSpace.toDist (f a) (f b) = 0 := by rw [hab, dist_self]
    have hw2 := @WSpaceStructure.IsWHyperbolic.dist_combo_combo_left Bool m.toPseudoMetricSpace W
      hW false true (1 / ((a : ℝ) + 1)) (1 / ((b : ℝ) + 1)) ha hb
    change @dist Bool m.toPseudoMetricSpace.toDist (f a) (f b) =
      |1 / ((a : ℝ) + 1) - 1 / ((b : ℝ) + 1)| *
        @dist Bool m.toPseudoMetricSpace.toDist false true at hw2
    rw [hd] at hw2
    have hne : @dist Bool m.toPseudoMetricSpace.toDist false true ≠ 0 :=
      (@dist_ne_zero Bool m false true).mpr (by decide)
    have hinv : (1 / ((a : ℝ) + 1) : ℝ) = 1 / ((b : ℝ) + 1) :=
      sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp hw2.symm).resolve_right hne))
    have h1 : (a : ℝ) + 1 = (b : ℝ) + 1 := inv_inj.mp (by simpa [one_div] using hinv)
    exact_mod_cast (by linarith : (a : ℝ) = (b : ℝ))
  have hinf := Infinite.of_injective f hinj
  exact not_finite_iff_infinite.mpr hinf inferInstance

end Witnesses

end PaperLib.Metric
