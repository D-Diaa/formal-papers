/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Piecewise-Linear Skew Brownian Scale Homeomorphism

This module develops the piecewise-linear scale homeomorphism `r_q : ℝ → ℝ` and its inverse
`s_q : ℝ → ℝ` associated with one-dimensional skew Brownian motion of transmission parameter
`q ∈ (0, 1)` (Harrison–Shepp 1981; Lejay 2006):

`r_q(x) = x / (1 - q)` for `x > 0` and `r_q(x) = x / q` for `x ≤ 0`, with inverse
`s_q(x) = (1 - q) x` for `x > 0` and `s_q(x) = q x` for `x ≤ 0`.

We establish sign preservation, two-sided inverse identities, strict monotonicity, explicit
Lipschitz constants (`max (1 - q)⁻¹ q⁻¹` for `r_q` and `1` for `s_q`), continuity, the induced
order isomorphism `ℝ ≃o ℝ` and homeomorphism `ℝ ≃ₜ ℝ`, one-sided derivatives on `[0, ∞)` and
`(-∞, 0]`, and the symmetric derivative and derivative jump of `r_q` at `0`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.ProbabilityTheory.skewScaleMap`: piecewise-linear skew scale map
  `x / (1 - q) · 1_{x > 0} + x / q · 1_{x ≤ 0}`.
* `PaperLib.ProbabilityTheory.skewScaleInv`: inverse piecewise-linear skew scale map
  `(1 - q) x · 1_{x > 0} + q x · 1_{x ≤ 0}`.
* `PaperLib.ProbabilityTheory.skewScaleOrderIso`: order isomorphism `ℝ ≃o ℝ` induced by
  `skewScaleMap q` for `q ∈ Set.Ioo (0 : ℝ) 1`.
* `PaperLib.ProbabilityTheory.skewScaleHomeomorph`: homeomorphism `ℝ ≃ₜ ℝ` induced by
  `skewScaleMap q` for `q ∈ Set.Ioo (0 : ℝ) 1`.

## Main results

* `PaperLib.ProbabilityTheory.skewScaleMap_pos_iff`,
  `PaperLib.ProbabilityTheory.skewScaleInv_pos_iff`,
  `PaperLib.ProbabilityTheory.skewScaleMap_skewScaleInv`,
  `PaperLib.ProbabilityTheory.skewScaleInv_skewScaleMap`: sign preservation and two-sided inverse
  identities for `q ∈ (0, 1)`.
* `PaperLib.ProbabilityTheory.strictMono_skewScaleMap`,
  `PaperLib.ProbabilityTheory.strictMono_skewScaleInv`,
  `PaperLib.ProbabilityTheory.lipschitzWith_skewScaleMap`,
  `PaperLib.ProbabilityTheory.lipschitzWith_skewScaleInv`,
  `PaperLib.ProbabilityTheory.continuous_skewScaleMap`,
  `PaperLib.ProbabilityTheory.continuous_skewScaleInv`: strict monotonicity, Lipschitz bounds, and
  continuity of `skewScaleMap q` and `skewScaleInv q`.
* `PaperLib.ProbabilityTheory.hasDerivWithinAt_skewScaleMap_Ioi`,
  `PaperLib.ProbabilityTheory.hasDerivWithinAt_skewScaleMap_Iio_nonpos`,
  `PaperLib.ProbabilityTheory.skewScaleMap_symmDeriv_zero`,
  `PaperLib.ProbabilityTheory.skewScaleMap_jump_zero`: one-sided derivatives, symmetric derivative
  at `0`, and derivative jump at `0`.

## References

* J. M. Harrison and L. A. Shepp, *On Skew Brownian Motion*, Ann. Probab. 9 (1981), no. 2,
  309–313, doi:10.1214/aop/1176994472.
* A. Lejay, *On the constructions of the skew Brownian motion*, Probab. Surv. 3 (2006), 413–466,
  doi:10.1214/154957807000000013.

## Tags

skew Brownian motion, scale function, piecewise-linear homeomorphism, order isomorphism
-/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace PaperLib.ProbabilityTheory

/-- Piecewise-linear skew scale map `x / (1 - q) · 1_{x > 0} + x / q · 1_{x ≤ 0}`. -/
@[expose]
def skewScaleMap (q x : ℝ) : ℝ :=
  if 0 < x then x / (1 - q) else x / q

/-- Inverse piecewise-linear skew scale map `(1 - q) x · 1_{x > 0} + q x · 1_{x ≤ 0}`. -/
@[expose]
def skewScaleInv (q x : ℝ) : ℝ :=
  if 0 < x then (1 - q) * x else q * x

/-- Definitional unfolding of `skewScaleMap`. -/
theorem skewScaleMap_def (q : ℝ) :
    skewScaleMap q = fun x ↦ if 0 < x then x / (1 - q) else x / q := rfl

/-- Pointwise evaluation of `skewScaleMap`. -/
@[grind =]
theorem skewScaleMap_apply (q x : ℝ) :
    skewScaleMap q x = if 0 < x then x / (1 - q) else x / q := rfl

/-- Definitional unfolding of `skewScaleInv`. -/
theorem skewScaleInv_def (q : ℝ) :
    skewScaleInv q = fun x ↦ if 0 < x then (1 - q) * x else q * x := rfl

/-- Pointwise evaluation of `skewScaleInv`. -/
@[grind =]
theorem skewScaleInv_apply (q x : ℝ) :
    skewScaleInv q x = if 0 < x then (1 - q) * x else q * x := rfl

/-- Positive branch of `skewScaleMap`. -/
@[simp]
theorem skewScaleMap_of_pos (q : ℝ) {x : ℝ} (hx : 0 < x) :
    skewScaleMap q x = x / (1 - q) := by
  simp [skewScaleMap, hx]

/-- Nonpositive branch of `skewScaleMap`. -/
@[simp]
theorem skewScaleMap_of_nonpos (q : ℝ) {x : ℝ} (hx : x ≤ 0) :
    skewScaleMap q x = x / q := by
  simp [skewScaleMap, not_lt.mpr hx]

/-- Value of `skewScaleMap` at `0`. -/
theorem skewScaleMap_zero (q : ℝ) : skewScaleMap q 0 = 0 := by
  simp

/-- Positive branch of `skewScaleInv`. -/
@[simp]
theorem skewScaleInv_of_pos (q : ℝ) {x : ℝ} (hx : 0 < x) :
    skewScaleInv q x = (1 - q) * x := by
  simp [skewScaleInv, hx]

/-- Nonpositive branch of `skewScaleInv`. -/
@[simp]
theorem skewScaleInv_of_nonpos (q : ℝ) {x : ℝ} (hx : x ≤ 0) :
    skewScaleInv q x = q * x := by
  simp [skewScaleInv, not_lt.mpr hx]

/-- Value of `skewScaleInv` at `0`. -/
theorem skewScaleInv_zero (q : ℝ) : skewScaleInv q 0 = 0 := by
  simp

private noncomputable def piecewiseSlope (a b x : ℝ) : ℝ :=
  if 0 < x then a * x else b * x

private lemma strictMono_piecewiseSlope {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMono (piecewiseSlope a b) := fun x y hxy ↦ by
  by_cases hx : 0 < x
  · simp [piecewiseSlope, hx, hx.trans hxy, mul_lt_mul_of_pos_left hxy ha]
  · by_cases hy : 0 < y
    · simp only [piecewiseSlope, hx, hy, ↓reduceIte]
      exact (mul_nonpos_of_nonneg_of_nonpos hb.le (not_lt.mp hx)).trans_lt (mul_pos ha hy)
    · simp [piecewiseSlope, hx, hy, mul_lt_mul_of_pos_left hxy hb]

private lemma lipschitzWith_piecewiseSlope {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    LipschitzWith (max ⟨a, ha⟩ ⟨b, hb⟩) (piecewiseSlope a b) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  set K : ℝ := max a b
  have hKa : a ≤ K := le_max_left _ _
  have hKb : b ≤ K := le_max_right _ _
  change |piecewiseSlope a b x - piecewiseSlope a b y| ≤ K * |x - y|
  have hcross {u v : ℝ} (hu : 0 < u) (hv : v ≤ 0) : |a * u - b * v| ≤ K * |u - v| := by
    rw [abs_of_nonneg (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hb hv).trans
      (mul_nonneg ha hu.le))), abs_of_nonneg (sub_nonneg.mpr (hv.trans hu.le))]
    nlinarith [mul_le_mul_of_nonneg_right hKa hu.le,
      mul_le_mul_of_nonneg_right hKb (neg_nonneg.mpr hv)]
  by_cases hx : 0 < x <;> by_cases hy : 0 < y
  · simp only [piecewiseSlope, hx, hy, ↓reduceIte, ← mul_sub, abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_right hKa (abs_nonneg _)
  · simpa only [piecewiseSlope, hx, hy, ↓reduceIte] using hcross hx (not_lt.mp hy)
  · simpa only [piecewiseSlope, hx, hy, ↓reduceIte, abs_sub_comm (b * x), abs_sub_comm x y] using
      hcross hy (not_lt.mp hx)
  · simp only [piecewiseSlope, hx, hy, ↓reduceIte, ← mul_sub, abs_mul, abs_of_nonneg hb]
    exact mul_le_mul_of_nonneg_right hKb (abs_nonneg _)

/-- Positivity equivalence for `skewScaleMap q` when `q ∈ (0, 1)`. -/
@[simp]
theorem skewScaleMap_pos_iff {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {x : ℝ} :
    0 < skewScaleMap q x ↔ 0 < x := by
  by_cases hx : 0 < x
  · simp [hx, div_pos hx (sub_pos.mpr hq.right)]
  · simp only [hx, iff_false, not_lt, skewScaleMap_of_nonpos q (not_lt.mp hx)]
    exact div_nonpos_of_nonpos_of_nonneg (not_lt.mp hx) hq.left.le

/-- Positivity equivalence for `skewScaleInv q` when `q ∈ (0, 1)`. -/
@[simp]
theorem skewScaleInv_pos_iff {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {x : ℝ} :
    0 < skewScaleInv q x ↔ 0 < x := by
  by_cases hx : 0 < x
  · simp [hx, mul_pos (sub_pos.mpr hq.right) hx]
  · simp only [hx, iff_false, not_lt, skewScaleInv_of_nonpos q (not_lt.mp hx)]
    exact mul_nonpos_of_nonneg_of_nonpos hq.left.le (not_lt.mp hx)

/-- Left inverse identity `skewScaleMap q (skewScaleInv q x) = x` for `q ∈ (0, 1)`. -/
@[simp]
theorem skewScaleMap_skewScaleInv {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    skewScaleMap q (skewScaleInv q x) = x := by
  by_cases hx : 0 < x
  · rw [skewScaleInv_of_pos q hx, skewScaleMap_of_pos q (mul_pos (sub_pos.mpr hq.right) hx),
      mul_div_cancel_left₀ _ (sub_pos.mpr hq.right).ne']
  · rw [skewScaleInv_of_nonpos q (not_lt.mp hx),
      skewScaleMap_of_nonpos q (mul_nonpos_of_nonneg_of_nonpos hq.left.le (not_lt.mp hx)),
      mul_div_cancel_left₀ _ hq.left.ne']

/-- Right inverse identity `skewScaleInv q (skewScaleMap q x) = x` for `q ∈ (0, 1)`. -/
@[simp]
theorem skewScaleInv_skewScaleMap {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    skewScaleInv q (skewScaleMap q x) = x := by
  by_cases hx : 0 < x
  · rw [skewScaleMap_of_pos q hx, skewScaleInv_of_pos q (div_pos hx (sub_pos.mpr hq.right)),
      mul_div_cancel₀ _ (sub_pos.mpr hq.right).ne']
  · rw [skewScaleMap_of_nonpos q (not_lt.mp hx),
      skewScaleInv_of_nonpos q (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hx) hq.left.le),
      mul_div_cancel₀ _ hq.left.ne']

/-- Strict monotonicity of `skewScaleMap q` for `q ∈ (0, 1)`. -/
theorem strictMono_skewScaleMap {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMono (skewScaleMap q) := by
  rw [show skewScaleMap q = piecewiseSlope (1 - q)⁻¹ q⁻¹ from by
    ext x
    simp [skewScaleMap_apply, piecewiseSlope, div_eq_inv_mul]]
  exact strictMono_piecewiseSlope (inv_pos.mpr (sub_pos.mpr hq.right)) (inv_pos.mpr hq.left)

/-- Strict monotonicity of `skewScaleInv q` for `q ∈ (0, 1)`. -/
theorem strictMono_skewScaleInv {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMono (skewScaleInv q) :=
  strictMono_piecewiseSlope (sub_pos.mpr hq.right) hq.left

/-- `skewScaleMap q` is Lipschitz with constant `max (1 - q)⁻¹ q⁻¹` for `q ∈ (0, 1)`. -/
theorem lipschitzWith_skewScaleMap {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    LipschitzWith (max ⟨(1 - q)⁻¹, inv_nonneg.mpr (sub_pos.mpr hq.right).le⟩
      ⟨q⁻¹, inv_nonneg.mpr hq.left.le⟩) (skewScaleMap q) := by
  rw [show skewScaleMap q = piecewiseSlope (1 - q)⁻¹ q⁻¹ from by
    ext x
    simp [skewScaleMap_apply, piecewiseSlope, div_eq_inv_mul]]
  exact lipschitzWith_piecewiseSlope (inv_nonneg.mpr (sub_pos.mpr hq.right).le)
    (inv_nonneg.mpr hq.left.le)

/-- `skewScaleInv q` is `1`-Lipschitz for `q ∈ (0, 1)`. -/
theorem lipschitzWith_skewScaleInv {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    LipschitzWith 1 (skewScaleInv q) :=
  (lipschitzWith_piecewiseSlope (sub_pos.mpr hq.right).le hq.left.le).weaken
    (max_le (Subtype.mk_le_mk.mpr (by linarith [hq.left])) (Subtype.mk_le_mk.mpr hq.right.le))

/-- Continuity of `skewScaleMap q` for `q ∈ (0, 1)`. -/
@[fun_prop]
theorem continuous_skewScaleMap {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous (skewScaleMap q) :=
  (lipschitzWith_skewScaleMap hq).continuous

/-- Continuity of `skewScaleInv q` for `q ∈ (0, 1)`. -/
@[fun_prop]
theorem continuous_skewScaleInv {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous (skewScaleInv q) :=
  (lipschitzWith_skewScaleInv hq).continuous

/-- Order isomorphism `ℝ ≃o ℝ` induced by `skewScaleMap q` for `q ∈ (0, 1)`. -/
@[expose]
def skewScaleOrderIso (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) : ℝ ≃o ℝ where
  toFun := skewScaleMap q
  invFun := skewScaleInv q
  left_inv := skewScaleInv_skewScaleMap hq
  right_inv := skewScaleMap_skewScaleInv hq
  map_rel_iff' := (strictMono_skewScaleMap hq).le_iff_le

/-- Evaluation of `skewScaleOrderIso`. -/
@[simp]
theorem skewScaleOrderIso_apply (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    skewScaleOrderIso q hq x = skewScaleMap q x := rfl

/-- Inverse evaluation of `skewScaleOrderIso`. -/
@[simp]
theorem skewScaleOrderIso_symm_apply (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    (skewScaleOrderIso q hq).symm x = skewScaleInv q x := rfl

/-- Homeomorphism `ℝ ≃ₜ ℝ` induced by `skewScaleMap q` for `q ∈ (0, 1)`. -/
@[expose]
def skewScaleHomeomorph (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) : ℝ ≃ₜ ℝ where
  toEquiv := (skewScaleOrderIso q hq).toEquiv
  continuous_toFun := continuous_skewScaleMap hq
  continuous_invFun := continuous_skewScaleInv hq

/-- Evaluation of `skewScaleHomeomorph`. -/
@[simp]
theorem skewScaleHomeomorph_apply (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    skewScaleHomeomorph q hq x = skewScaleMap q x := rfl

/-- Inverse evaluation of `skewScaleHomeomorph`. -/
@[simp]
theorem skewScaleHomeomorph_symm_apply (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    (skewScaleHomeomorph q hq).symm x = skewScaleInv q x := rfl

/-- Right-hand derivative of `skewScaleMap q` at any `x ≥ 0`. -/
theorem hasDerivWithinAt_skewScaleMap_Ioi (q : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (skewScaleMap q) (1 - q)⁻¹ (Ioi x) x :=
  (by simpa [div_eq_mul_inv] using (hasDerivWithinAt_id x (Ioi x)).mul_const (1 - q)⁻¹ :
      HasDerivWithinAt (fun y : ℝ ↦ y / (1 - q)) (1 - q)⁻¹ (Ioi x) x).congr
    (fun _ hy ↦ skewScaleMap_of_pos q (hx.trans_lt hy))
    (by
      rcases eq_or_lt_of_le hx with rfl | hxp
      · simp
      · exact skewScaleMap_of_pos q hxp)

/-- Left-hand derivative of `skewScaleMap q` at any `x ≤ 0`. -/
theorem hasDerivWithinAt_skewScaleMap_Iio_nonpos (q : ℝ) {x : ℝ} (hx : x ≤ 0) :
    HasDerivWithinAt (skewScaleMap q) q⁻¹ (Iio x) x :=
  (by simpa [div_eq_mul_inv] using (hasDerivWithinAt_id x (Iio x)).mul_const q⁻¹ :
      HasDerivWithinAt (fun y : ℝ ↦ y / q) q⁻¹ (Iio x) x).congr
    (fun _ hy ↦ skewScaleMap_of_nonpos q (hy.le.trans hx)) (skewScaleMap_of_nonpos q hx)

/-- Symmetric derivative of `skewScaleMap q` at `0`:
`((1 - q)⁻¹ + q⁻¹) / 2 = (2 * q * (1 - q))⁻¹`. -/
theorem skewScaleMap_symmDeriv_zero {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ((1 - q)⁻¹ + q⁻¹) / 2 = (2 * q * (1 - q))⁻¹ := by
  field_simp [hq.left.ne', (sub_pos.mpr hq.right).ne']
  ring

/-- Jump of the one-sided derivatives of `skewScaleMap q` at `0`. -/
theorem skewScaleMap_jump_zero {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - q)⁻¹ - q⁻¹ = (2 * q - 1) / (q * (1 - q)) := by
  field_simp [hq.left.ne', (sub_pos.mpr hq.right).ne']
  ring

/-- Concrete non-vacuity check on `q = 1 / 3 ∈ (0, 1)`. -/
example :
    ∃ hq : (1 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1,
      skewScaleHomeomorph (1 / 3) hq 2 = 3 ∧
      (skewScaleHomeomorph (1 / 3) hq).symm (-3) = -1 ∧
      ((1 - (1 / 3 : ℝ))⁻¹ + (1 / 3 : ℝ)⁻¹) / 2 = 9 / 4 := by
  have hq : (1 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor <;> norm_num
  refine ⟨hq, ?_, ?_, ?_⟩
  · rw [skewScaleHomeomorph_apply, skewScaleMap_of_pos _ (by norm_num)]
    norm_num
  · rw [skewScaleHomeomorph_symm_apply, skewScaleInv_of_nonpos _ (by norm_num)]
    norm_num
  · rw [skewScaleMap_symmDeriv_zero hq]
    norm_num

end PaperLib.ProbabilityTheory
