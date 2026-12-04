/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.Algebra.Field.LinearFractional
import TauCeti.Analysis.Complex.UpperHalfPlane.Log

/-!
# Three-Point Möbius Normalization, Haar Densities, and the Exponential Strip

This module develops three foundational geometric and measure-theoretic tools for Möbius actions
on the complex plane, the real line, and the upper half-plane:

1. **Explicit three-point Möbius normalization and derivative identities**:
   `Complex.moebiusThreePoint` sends `(0, 1, -1)` to any triple `(p, q, r)` of pairwise distinct
   complex numbers, satisfies the derivative product identity
   `deriv M 0 * deriv M 1 * deriv M (-1) = (1 / 2) * (p - q) * (q - r) * (r - p)` (together
   with its norm and squared-modulus forms), and preserves the real axis and upper half-plane
   whenever `p, q, r ∈ ℝ` satisfy `0 < (p - q) * (q - r) * (r - p)`.
2. **Möbius invariance of the three-point Haar densities**: the densities
   `Complex.threePointHaarDensity p q r = ‖(p - q) * (q - r) * (r - p)‖⁻²` on `ℂ × ℂ × ℂ` and
   `Real.threePointHaarDensity p q r = |(p - q) * (q - r) * (r - p)|⁻¹` on `ℝ × ℝ × ℝ` define
   measures `volume.withDensity ...` invariant under translations `z ↦ z + b`, nonzero dilations
   `z ↦ a * z`, and inversion `z ↦ -z⁻¹`, yielding a Haar-measure pushforward uniqueness theorem
   for second-countable locally compact Hausdorff groups acting by generated Möbius transformations
   via `MeasureTheory.Measure.haarMeasure_unique`.
3. **Strip-to-half-plane conformal isomorphism**: `Complex.exp` maps the open horizontal strip
   `Complex.stripSet = {z : ℂ | 0 < z.im ∧ z.im < Real.pi}` (and `Complex.stripOpens`)
   biholomorphically onto `UpperHalfPlane.upperHalfPlaneSet`, with inverse `Complex.log` and
   derivative norm `‖deriv Complex.exp z‖ = Real.exp z.re`.

## Main declarations

* Three-point Möbius map & derivatives: `Complex.moebiusThreePoint`,
  `Complex.moebiusThreePoint_def`, `Complex.moebiusThreePoint_zero`,
  `Complex.moebiusThreePoint_one`, `Complex.moebiusThreePoint_neg_one`,
  `Complex.moebiusThreePoint_sub_moebiusThreePoint`, `Complex.hasDerivAt_moebiusThreePoint`,
  `Complex.deriv_moebiusThreePoint`, `Complex.deriv_moebiusThreePoint_zero`,
  `Complex.deriv_moebiusThreePoint_one`, `Complex.deriv_moebiusThreePoint_neg_one`,
  `Complex.deriv_moebiusThreePoint_prod`, `Complex.norm_deriv_moebiusThreePoint_prod`,
  `Complex.normSq_deriv_moebiusThreePoint_prod`, `Complex.moebiusThreePoint_ofReal_im_eq_zero`,
  `Complex.moebiusThreePoint_ofReal_apply`, `Complex.moebiusThreePoint_im_of_real`,
  `Complex.moebiusThreePoint_im_pos_of_im_pos`,
  `Complex.mapsTo_moebiusThreePoint_upperHalfPlaneSet`,
  `Complex.bijOn_moebiusThreePoint_upperHalfPlaneSet`, and witnesses
  `Complex.moebiusThreePoint_zero_one_neg_one`, `Complex.moebiusThreePoint_zero_neg_one_one`,
  `Complex.moebiusThreePoint_zero_neg_one_one_im_neg`.
* Three-point Haar densities & uniqueness: `Complex.threePointHaarDensity`,
  `Complex.threePointHaarDensity_def`, `Real.threePointHaarDensity`,
  `Real.threePointHaarDensity_def`, `Complex.IsGeneratedMoebiusMap`,
  `Real.IsGeneratedMoebiusMap`, `Complex.isGeneratedMoebiusMap_affine`,
  `Complex.not_isGeneratedMoebiusMap_zero`,
  `Complex.map_add_volume_withDensity_threePointHaarDensity`,
  `Complex.map_mul_volume_withDensity_threePointHaarDensity`,
  `Complex.map_neg_inv_volume_withDensity_threePointHaarDensity`,
  `Complex.map_volume_withDensity_threePointHaarDensity_of_isGeneratedMoebiusMap`,
  `Real.map_add_volume_withDensity_threePointHaarDensity`,
  `Real.map_mul_volume_withDensity_threePointHaarDensity`,
  `Real.map_neg_inv_volume_withDensity_threePointHaarDensity`,
  `Real.map_volume_withDensity_threePointHaarDensity_of_isGeneratedMoebiusMap`,
  `Complex.haarMeasure_comap_threePointHaarDensity_eq`,
  `Complex.map_haarMeasure_threePointHaarDensity_eq`,
  `Real.haarMeasure_comap_threePointHaarDensity_eq`,
  `Real.map_haarMeasure_threePointHaarDensity_eq`.
* Exponential strip biholomorphism: `Complex.stripSet`, `Complex.stripSet_def`,
  `Complex.stripOpens`, `Complex.stripOpens_def`, `Complex.bijOn_exp_stripSet`,
  `Complex.bijOn_log_upperHalfPlaneSet`, `Complex.invOn_exp_log_stripSet`,
  `Complex.differentiableOn_exp_stripSet`, `Complex.differentiableOn_log_upperHalfPlaneSet`,
  `Complex.norm_deriv_exp`, `Complex.I_mem_stripSet`, `Complex.zero_not_mem_stripSet`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal UpperHalfPlane

/-! ### Section 1: Three-point Möbius normalization and derivatives -/

namespace Complex

/-- The explicit Möbius transformation sending `0 ↦ p`, `1 ↦ q`, and `-1 ↦ r` whenever `p`, `q`,
and `r` are pairwise distinct. -/
noncomputable def moebiusThreePoint (p q r z : ℂ) : ℂ :=
  ((p * q - 2 * q * r + r * p) * z + p * (q - r)) / ((2 * p - q - r) * z + q - r)

/-- Definitional unfolding of `Complex.moebiusThreePoint`. -/
theorem moebiusThreePoint_def (p q r z : ℂ) :
    moebiusThreePoint p q r z =
      ((p * q - 2 * q * r + r * p) * z + p * (q - r)) / ((2 * p - q - r) * z + q - r) :=
  rfl

private lemma moebiusThreePoint_det_identity (p q r : ℂ) :
    (p * q - 2 * q * r + r * p) * (q - r) - p * (q - r) * (2 * p - q - r) =
      2 * ((p - q) * (q - r) * (r - p)) := by
  ring

/-- `Complex.moebiusThreePoint p q r` maps `0` to `p` when `q ≠ r`. -/
@[simp]
theorem moebiusThreePoint_zero {p q r : ℂ} (hqr : q ≠ r) :
    moebiusThreePoint p q r 0 = p := by
  rw [moebiusThreePoint_def]
  simp [mul_div_cancel_right₀ p (sub_ne_zero.mpr hqr)]

/-- `Complex.moebiusThreePoint p q r` maps `1` to `q` when `r ≠ p`. -/
@[simp]
theorem moebiusThreePoint_one {p q r : ℂ} (hrp : r ≠ p) :
    moebiusThreePoint p q r 1 = q := by
  have hden : (2 * p - q - r) * 1 + q - r ≠ 0 := by
    have heq : (2 * p - q - r) * 1 + q - r = 2 * (p - r) := by ring
    rw [heq]; exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr hrp.symm)
  rw [moebiusThreePoint_def, div_eq_iff hden]; ring

/-- `Complex.moebiusThreePoint p q r` maps `-1` to `r` when `p ≠ q`. -/
@[simp]
theorem moebiusThreePoint_neg_one {p q r : ℂ} (hpq : p ≠ q) :
    moebiusThreePoint p q r (-1) = r := by
  have hden : (2 * p - q - r) * (-1) + q - r ≠ 0 := by
    have heq : (2 * p - q - r) * (-1) + q - r = 2 * (q - p) := by ring
    rw [heq]; exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr hpq.symm)
  rw [moebiusThreePoint_def, div_eq_iff hden]; ring

/-- Difference formula for `Complex.moebiusThreePoint p q r` via `TauCeti.moebius_sub_moebius`. -/
theorem moebiusThreePoint_sub_moebiusThreePoint {p q r z w : ℂ}
    (hz : (2 * p - q - r) * z + q - r ≠ 0) (hw : (2 * p - q - r) * w + q - r ≠ 0) :
    moebiusThreePoint p q r z - moebiusThreePoint p q r w =
      2 * ((p - q) * (q - r) * (r - p)) * (z - w) /
        (((2 * p - q - r) * z + q - r) * ((2 * p - q - r) * w + q - r)) := by
  have hsub := TauCeti.moebius_sub_moebius (a := p * q - 2 * q * r + r * p)
    (b := p * (q - r)) (by simpa [add_sub_assoc] using hw) (by simpa [add_sub_assoc] using hz)
  rw [moebiusThreePoint_det_identity] at hsub
  simpa only [moebiusThreePoint_def, add_sub_assoc] using hsub

/-- Positive witness: `Complex.moebiusThreePoint 0 1 (-1)` is the identity function on `ℂ`. -/
@[simp]
theorem moebiusThreePoint_zero_one_neg_one : moebiusThreePoint 0 1 (-1) = id := by
  ext z; rw [moebiusThreePoint_def]
  simp only [zero_mul, neg_mul, mul_one, mul_neg, sub_neg_eq_add, zero_add, id_eq]; ring

/-- Negative witness formula: `Complex.moebiusThreePoint 0 (-1) 1` is negation `z ↦ -z`. -/
theorem moebiusThreePoint_zero_neg_one_one (z : ℂ) :
    moebiusThreePoint 0 (-1) 1 z = -z := by
  rw [moebiusThreePoint_def]; ring_nf

/-- Negative witness: `(0, -1, 1)` reverses the upper half-plane. -/
theorem moebiusThreePoint_zero_neg_one_one_im_neg {z : ℂ} (hz : 0 < z.im) :
    (moebiusThreePoint 0 (-1) 1 z).im < 0 := by
  rw [moebiusThreePoint_zero_neg_one_one, neg_im]; linarith

/-- Exact complex derivative of `Complex.moebiusThreePoint p q r` wherever its denominator is
nonzero. -/
theorem hasDerivAt_moebiusThreePoint (p q r z : ℂ)
    (hz : (2 * p - q - r) * z + q - r ≠ 0) :
    HasDerivAt (moebiusThreePoint p q r)
      (2 * ((p - q) * (q - r) * (r - p)) / ((2 * p - q - r) * z + q - r) ^ 2) z := by
  have hnum : HasDerivAt (fun w : ℂ ↦ (p * q - 2 * q * r + r * p) * w + p * (q - r))
      (p * q - 2 * q * r + r * p) z := by
    simpa using ((hasDerivAt_id z).const_mul (p * q - 2 * q * r + r * p)).add_const (p * (q - r))
  have hden : HasDerivAt (fun w : ℂ ↦ (2 * p - q - r) * w + q - r) (2 * p - q - r) z := by
    simpa [add_sub_assoc] using ((hasDerivAt_id z).const_mul (2 * p - q - r)).add_const (q - r)
  have hval :
      ((p * q - 2 * q * r + r * p) * ((2 * p - q - r) * z + q - r) -
          ((p * q - 2 * q * r + r * p) * z + p * (q - r)) * (2 * p - q - r)) /
        ((2 * p - q - r) * z + q - r) ^ 2 =
      2 * ((p - q) * (q - r) * (r - p)) / ((2 * p - q - r) * z + q - r) ^ 2 := by
    congr 1; ring
  have hfn : moebiusThreePoint p q r =
      (fun w : ℂ ↦ (p * q - 2 * q * r + r * p) * w + p * (q - r)) /
        (fun w : ℂ ↦ (2 * p - q - r) * w + q - r) := rfl
  rw [hfn, ← hval]
  exact hnum.div hden hz

/-- Formula for `deriv (Complex.moebiusThreePoint p q r) z` off the pole. -/
theorem deriv_moebiusThreePoint (p q r z : ℂ) (hz : (2 * p - q - r) * z + q - r ≠ 0) :
    deriv (moebiusThreePoint p q r) z =
      2 * ((p - q) * (q - r) * (r - p)) / ((2 * p - q - r) * z + q - r) ^ 2 :=
  (hasDerivAt_moebiusThreePoint p q r z hz).deriv

/-- Derivative of `Complex.moebiusThreePoint p q r` at `0` when `q ≠ r`. -/
theorem deriv_moebiusThreePoint_zero {p q r : ℂ} (hqr : q ≠ r) :
    deriv (moebiusThreePoint p q r) 0 = 2 * (p - q) * (r - p) / (q - r) := by
  have hqr' : q - r ≠ 0 := sub_ne_zero.mpr hqr
  rw [deriv_moebiusThreePoint p q r 0 (by simpa using hqr'), mul_zero, zero_add]
  field_simp [hqr']

/-- Derivative of `Complex.moebiusThreePoint p q r` at `1` when `r ≠ p`. -/
theorem deriv_moebiusThreePoint_one {p q r : ℂ} (hrp : r ≠ p) :
    deriv (moebiusThreePoint p q r) 1 = (p - q) * (q - r) / (2 * (r - p)) := by
  have hrp' : r - p ≠ 0 := sub_ne_zero.mpr hrp
  have heq : (2 * p - q - r) * 1 + q - r = -2 * (r - p) := by ring
  rw [deriv_moebiusThreePoint p q r 1 (by rw [heq]; exact mul_ne_zero (by norm_num) hrp'), heq]
  field_simp [hrp']

/-- Derivative of `Complex.moebiusThreePoint p q r` at `-1` when `p ≠ q`. -/
theorem deriv_moebiusThreePoint_neg_one {p q r : ℂ} (hpq : p ≠ q) :
    deriv (moebiusThreePoint p q r) (-1) = (q - r) * (r - p) / (2 * (p - q)) := by
  have hpq' : p - q ≠ 0 := sub_ne_zero.mpr hpq
  have heq : (2 * p - q - r) * (-1) + q - r = -2 * (p - q) := by ring
  rw [deriv_moebiusThreePoint p q r (-1) (by rw [heq]; exact mul_ne_zero (by norm_num) hpq'), heq]
  field_simp [hpq']

/-- Product identity for the derivatives of `Complex.moebiusThreePoint` at `0`, `1`, and `-1`. -/
theorem deriv_moebiusThreePoint_prod {p q r : ℂ} (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p) :
    deriv (moebiusThreePoint p q r) 0 * deriv (moebiusThreePoint p q r) 1 *
        deriv (moebiusThreePoint p q r) (-1) =
      (1 / 2 : ℂ) * ((p - q) * (q - r) * (r - p)) := by
  rw [deriv_moebiusThreePoint_zero hqr, deriv_moebiusThreePoint_one hrp,
    deriv_moebiusThreePoint_neg_one hpq]
  have hpq' : p - q ≠ 0 := sub_ne_zero.mpr hpq
  have hqr' : q - r ≠ 0 := sub_ne_zero.mpr hqr
  have hrp' : r - p ≠ 0 := sub_ne_zero.mpr hrp
  field_simp [hpq', hqr', hrp']

/-- Norm form of the three-point derivative product identity. -/
theorem norm_deriv_moebiusThreePoint_prod {p q r : ℂ} (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p) :
    ‖deriv (moebiusThreePoint p q r) 0‖ * ‖deriv (moebiusThreePoint p q r) 1‖ *
        ‖deriv (moebiusThreePoint p q r) (-1)‖ =
      (1 / 2 : ℝ) * ‖(p - q) * (q - r) * (r - p)‖ := by
  simpa [norm_mul, norm_div] using congrArg norm (deriv_moebiusThreePoint_prod hpq hqr hrp)

/-- Squared-modulus (`Complex.normSq`) form of the three-point derivative product identity. -/
theorem normSq_deriv_moebiusThreePoint_prod {p q r : ℂ} (hpq : p ≠ q) (hqr : q ≠ r)
    (hrp : r ≠ p) :
    Complex.normSq (deriv (moebiusThreePoint p q r) 0) *
        Complex.normSq (deriv (moebiusThreePoint p q r) 1) *
        Complex.normSq (deriv (moebiusThreePoint p q r) (-1)) =
      (1 / 4 : ℝ) * Complex.normSq ((p - q) * (q - r) * (r - p)) := by
  have h := congrArg Complex.normSq (deriv_moebiusThreePoint_prod hpq hqr hrp)
  have hhalf : Complex.normSq (1 / 2 : ℂ) = 1 / 4 := by norm_num [Complex.normSq_apply]
  have hsq : Complex.normSq ((1 / 2 : ℂ) * ((p - q) * (q - r) * (r - p))) =
      (1 / 4 : ℝ) * Complex.normSq ((p - q) * (q - r) * (r - p)) := by
    rw [Complex.normSq_mul, hhalf]
  simpa [Complex.normSq_mul] using h.trans hsq

/-- For real boundary points `p, q, r : ℝ`, `Complex.moebiusThreePoint` maps real arguments to the
real axis. -/
theorem moebiusThreePoint_ofReal_im_eq_zero (p q r x : ℝ) :
    (moebiusThreePoint (p : ℂ) q r x).im = 0 := by
  rw [moebiusThreePoint_def]
  have hnum : ((p : ℂ) * q - 2 * q * r + r * p) * x + p * (q - r) =
      (((p * q - 2 * q * r + r * p) * x + p * (q - r) : ℝ) : ℂ) := by push_cast; ring
  have hden : (2 * (p : ℂ) - q - r) * x + q - r =
      (((2 * p - q - r) * x + q - r : ℝ) : ℂ) := by push_cast; ring
  rw [hnum, hden, ← ofReal_div, ofReal_im]

/-- Real-argument formula for `Complex.moebiusThreePoint` at real points `p, q, r, x : ℝ`. -/
theorem moebiusThreePoint_ofReal_apply (p q r x : ℝ) :
    moebiusThreePoint (p : ℂ) q r x =
      (((p * q - 2 * q * r + r * p) * x + p * (q - r)) /
        ((2 * p - q - r) * x + q - r) : ℝ) := by
  rw [moebiusThreePoint_def]; push_cast; ring

/-- Imaginary-part formula for `Complex.moebiusThreePoint` with real parameters `p, q, r : ℝ`. -/
theorem moebiusThreePoint_im_of_real (p q r : ℝ) (z : ℂ) :
    (moebiusThreePoint (p : ℂ) q r z).im =
      2 * (p - q) * (q - r) * (r - p) * z.im /
        Complex.normSq ((2 * (p : ℂ) - q - r) * z + q - r) := by
  set c : ℝ := 2 * p - q - r; set d : ℝ := q - r
  set a : ℝ := p * q - 2 * q * r + r * p; set b : ℝ := p * (q - r)
  have hden_eq : (2 * (p : ℂ) - q - r) * z + q - r = (c : ℂ) * z + (d : ℂ) := by
    simp only [c, d]; push_cast; ring
  have hnum_eq : ((p : ℂ) * q - 2 * q * r + r * p) * z + p * (q - r) = (a : ℂ) * z + (b : ℂ) := by
    simp only [a, b]; push_cast; ring
  rw [moebiusThreePoint_def, hnum_eq, hden_eq, div_im]
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
  have hdet : a * d - b * c = 2 * (p - q) * (q - r) * (r - p) := by
    simp only [a, b, c, d]; ring
  rw [← hdet]; ring

/-- Positively oriented real triples `(p, q, r)` give a Möbius map preserving the upper half-plane
`0 < z.im`. -/
theorem moebiusThreePoint_im_pos_of_im_pos {p q r : ℝ}
    (hpos : 0 < (p - q) * (q - r) * (r - p)) {z : ℂ} (hz : 0 < z.im) :
    0 < (moebiusThreePoint (p : ℂ) q r z).im := by
  have hqr : q - r ≠ 0 := by
    intro h; rw [sub_eq_zero.mp h, sub_self, mul_zero, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have hden_ne : (2 * (p : ℂ) - q - r) * z + q - r ≠ 0 := by
    intro hzero
    have hcast : (2 * (p : ℂ) - q - r) * z + q - r =
        ((2 * p - q - r : ℝ) : ℂ) * z + ((q - r : ℝ) : ℂ) := by push_cast; ring
    rw [hcast] at hzero
    have him := congrArg Complex.im hzero
    have hre := congrArg Complex.re hzero
    simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, zero_im] at him
    simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, zero_re] at hre
    have hc : 2 * p - q - r = 0 := (mul_eq_zero.mp him).resolve_right hz.ne'
    rw [hc, zero_mul, zero_add] at hre
    exact hqr hre
  rw [moebiusThreePoint_im_of_real]
  have hns : 0 < Complex.normSq ((2 * (p : ℂ) - q - r) * z + q - r) :=
    Complex.normSq_pos.mpr hden_ne
  exact div_pos (by linarith [mul_pos (mul_pos two_pos hpos) hz]) hns

/-- For real `p, q, r` with `0 < (p - q) * (q - r) * (r - p)`, `Complex.moebiusThreePoint` maps
`UpperHalfPlane.upperHalfPlaneSet` into itself. -/
theorem mapsTo_moebiusThreePoint_upperHalfPlaneSet {p q r : ℝ}
    (hpos : 0 < (p - q) * (q - r) * (r - p)) :
    MapsTo (moebiusThreePoint (p : ℂ) q r)
      UpperHalfPlane.upperHalfPlaneSet UpperHalfPlane.upperHalfPlaneSet :=
  fun _ hz ↦ moebiusThreePoint_im_pos_of_im_pos hpos hz

/-- For real `p, q, r` with `0 < (p - q) * (q - r) * (r - p)`, `Complex.moebiusThreePoint` maps
`UpperHalfPlane.upperHalfPlaneSet` bijectively onto itself. -/
theorem bijOn_moebiusThreePoint_upperHalfPlaneSet {p q r : ℝ}
    (hpos : 0 < (p - q) * (q - r) * (r - p)) :
    BijOn (moebiusThreePoint (p : ℂ) q r)
      UpperHalfPlane.upperHalfPlaneSet UpperHalfPlane.upperHalfPlaneSet := by
  let a : ℝ := p * q - 2 * q * r + r * p; let b : ℝ := p * (q - r)
  let c : ℝ := 2 * p - q - r; let d : ℝ := q - r
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)
  have hdet_pos : 0 < M.det := by
    rw [Matrix.det_fin_two]
    have heq : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 2 * ((p - q) * (q - r) * (r - p)) := by
      simp only [M, Matrix.of_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq, a, b, c, d]; ring
    rw [heq]; exact mul_pos two_pos hpos
  let g : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet_pos.ne'
  have hg : 0 < g.det.val := by
    simpa [g, Matrix.GeneralLinearGroup.mkOfDetNeZero,
      Matrix.GeneralLinearGroup.val_det_apply] using hdet_pos
  have h00 : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = a := by simp [g, M]
  have h01 : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = b := by simp [g, M]
  have h10 : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = c := by simp [g, M]
  have h11 : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = d := by simp [g, M]
  have hsemi : Function.Semiconj ((↑) : ℍ → ℂ) (fun z ↦ g • z) (moebiusThreePoint (p : ℂ) q r) := by
    intro z
    rw [UpperHalfPlane.coe_smul_of_det_pos hg, UpperHalfPlane.num, UpperHalfPlane.denom,
      h00, h01, h10, h11, moebiusThreePoint_def]
    simp only [a, b, c, d]; push_cast; ring_nf
  simpa only [UpperHalfPlane.range_coe] using
    hsemi.bijOn_range (MulAction.toPerm g).bijective UpperHalfPlane.coe_injective

end Complex

/-! ### Section 2: Möbius invariance of the three-point Haar densities -/

section HaarDensities

namespace Complex

/-- The complex three-point Haar density `|(p - q)(q - r)(r - p)|⁻²` on `ℂ × ℂ × ℂ`. -/
noncomputable def threePointHaarDensity (p q r : ℂ) : ℝ :=
  (‖(p - q) * (q - r) * (r - p)‖ ^ 2)⁻¹

/-- Definitional unfolding of `Complex.threePointHaarDensity`. -/
theorem threePointHaarDensity_def (p q r : ℂ) :
    threePointHaarDensity p q r = (‖(p - q) * (q - r) * (r - p)‖ ^ 2)⁻¹ :=
  rfl

/-- `Complex.threePointHaarDensity` is nonnegative everywhere. -/
theorem threePointHaarDensity_nonneg (p q r : ℂ) : 0 ≤ threePointHaarDensity p q r := by
  rw [threePointHaarDensity_def]
  positivity

/-- `Complex.threePointHaarDensity` is strictly positive on pairwise distinct triples. -/
theorem threePointHaarDensity_pos {p q r : ℂ} (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p) :
    0 < threePointHaarDensity p q r := by
  rw [threePointHaarDensity_def]
  have hne : (p - q) * (q - r) * (r - p) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hpq) (sub_ne_zero.mpr hqr)) (sub_ne_zero.mpr hrp)
  positivity

/-- `Complex.threePointHaarDensity` is measurable in `(p, q, r)`. -/
@[fun_prop]
theorem measurable_threePointHaarDensity :
    Measurable (fun x : ℂ × ℂ × ℂ ↦ threePointHaarDensity x.1 x.2.1 x.2.2) := by
  unfold threePointHaarDensity
  fun_prop

/-- `Complex.threePointHaarDensity` is invariant under simultaneous translations. -/
@[simp]
theorem threePointHaarDensity_add (p q r b : ℂ) :
    threePointHaarDensity (p + b) (q + b) (r + b) = threePointHaarDensity p q r := by
  simp only [threePointHaarDensity_def, add_sub_add_right_eq_sub]

/-- `Complex.threePointHaarDensity` scales by `‖a‖⁻⁶` under simultaneous multiplication by `a`. -/
theorem threePointHaarDensity_mul (a p q r : ℂ) :
    threePointHaarDensity (a * p) (a * q) (a * r) =
      (‖a‖ ^ 6)⁻¹ * threePointHaarDensity p q r := by
  rw [threePointHaarDensity_def, threePointHaarDensity_def]
  have hprod : (a * p - a * q) * (a * q - a * r) * (a * r - a * p) =
      a ^ 3 * ((p - q) * (q - r) * (r - p)) := by ring
  rw [hprod, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_inv, mul_comm]

/-- Transformation law for `Complex.threePointHaarDensity` under inversion `z ↦ -z⁻¹`. -/
theorem threePointHaarDensity_neg_inv {p q r : ℂ} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    threePointHaarDensity (-p⁻¹) (-q⁻¹) (-r⁻¹) =
      (‖p‖ ^ 4 * ‖q‖ ^ 4 * ‖r‖ ^ 4) * threePointHaarDensity p q r := by
  rw [threePointHaarDensity_def, threePointHaarDensity_def]
  have h1 : -p⁻¹ - -q⁻¹ = (p - q) / (p * q) := by field_simp [hp, hq]; ring
  have h2 : -q⁻¹ - -r⁻¹ = (q - r) / (q * r) := by field_simp [hq, hr]; ring
  have h3 : -r⁻¹ - -p⁻¹ = (r - p) / (r * p) := by field_simp [hr, hp]; ring
  rw [h1, h2, h3]
  have hprod : ((p - q) / (p * q)) * ((q - r) / (q * r)) * ((r - p) / (r * p)) =
      ((p - q) * (q - r) * (r - p)) / (p ^ 2 * q ^ 2 * r ^ 2) := by
    field_simp [hp, hq, hr]
  rw [hprod, norm_div, div_pow, inv_div]
  simp only [norm_mul, norm_pow]
  have hn : ‖p‖ ^ 4 * ‖q‖ ^ 4 * ‖r‖ ^ 4 ≠ 0 := by positivity
  field_simp [hn]

/-- Transformation law for `Complex.threePointHaarDensity` under a general Möbius transformation
`z ↦ (a * z + b) / (c * z + d)`. -/
theorem threePointHaarDensity_moebius {a b c d p q r : ℂ}
    (hdet : a * d - b * c ≠ 0) (hp : c * p + d ≠ 0) (hq : c * q + d ≠ 0) (hr : c * r + d ≠ 0) :
    threePointHaarDensity ((a * p + b) / (c * p + d)) ((a * q + b) / (c * q + d))
        ((a * r + b) / (c * r + d)) =
      (‖c * p + d‖ ^ 4 * ‖c * q + d‖ ^ 4 * ‖c * r + d‖ ^ 4 / ‖a * d - b * c‖ ^ 6) *
        threePointHaarDensity p q r := by
  rw [threePointHaarDensity_def, threePointHaarDensity_def,
    TauCeti.moebius_sub_moebius hq hp, TauCeti.moebius_sub_moebius hr hq,
    TauCeti.moebius_sub_moebius hp hr]
  have hprod :
      ((a * d - b * c) * (p - q) / ((c * p + d) * (c * q + d))) *
        ((a * d - b * c) * (q - r) / ((c * q + d) * (c * r + d))) *
        ((a * d - b * c) * (r - p) / ((c * r + d) * (c * p + d))) =
      ((a * d - b * c) ^ 3 * ((p - q) * (q - r) * (r - p))) /
        ((c * p + d) ^ 2 * (c * q + d) ^ 2 * (c * r + d) ^ 2) := by
    field_simp [hp, hq, hr]
  rw [hprod, norm_div, div_pow, inv_div, norm_mul, norm_pow, mul_pow, ← pow_mul]
  simp only [norm_mul, norm_pow]
  have h1 : ‖a * d - b * c‖ ^ 6 ≠ 0 := by positivity
  have h2 : ‖c * p + d‖ ^ 4 * ‖c * q + d‖ ^ 4 * ‖c * r + d‖ ^ 4 ≠ 0 := by positivity
  field_simp [h1, h2]

end Complex

namespace Real

/-- The real three-point Haar density `|(p - q)(q - r)(r - p)|⁻¹` on `ℝ × ℝ × ℝ`. -/
noncomputable def threePointHaarDensity (p q r : ℝ) : ℝ :=
  |((p - q) * (q - r) * (r - p))|⁻¹

/-- Definitional unfolding of `Real.threePointHaarDensity`. -/
theorem threePointHaarDensity_def (p q r : ℝ) :
    threePointHaarDensity p q r = |((p - q) * (q - r) * (r - p))|⁻¹ :=
  rfl

/-- `Real.threePointHaarDensity` is nonnegative everywhere. -/
theorem threePointHaarDensity_nonneg (p q r : ℝ) : 0 ≤ threePointHaarDensity p q r := by
  rw [threePointHaarDensity_def]
  positivity

/-- `Real.threePointHaarDensity` is strictly positive on pairwise distinct triples. -/
theorem threePointHaarDensity_pos {p q r : ℝ} (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p) :
    0 < threePointHaarDensity p q r := by
  rw [threePointHaarDensity_def]
  have hne : (p - q) * (q - r) * (r - p) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hpq) (sub_ne_zero.mpr hqr)) (sub_ne_zero.mpr hrp)
  positivity

/-- `Real.threePointHaarDensity` is measurable in `(p, q, r)`. -/
@[fun_prop]
theorem measurable_threePointHaarDensity :
    Measurable (fun x : ℝ × ℝ × ℝ ↦ threePointHaarDensity x.1 x.2.1 x.2.2) := by
  unfold threePointHaarDensity
  fun_prop

/-- Relation between `Complex.threePointHaarDensity` on real arguments and
`Real.threePointHaarDensity`. -/
theorem complex_threePointHaarDensity_ofReal (p q r : ℝ) :
    Complex.threePointHaarDensity (p : ℂ) q r = (threePointHaarDensity p q r) ^ 2 := by
  rw [Complex.threePointHaarDensity_def, threePointHaarDensity_def]
  have hcast : ((p : ℂ) - q) * (q - r) * (r - p) = (((p - q) * (q - r) * (r - p) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, inv_pow]

/-- `Real.threePointHaarDensity` is invariant under simultaneous translations. -/
@[simp]
theorem threePointHaarDensity_add (p q r b : ℝ) :
    threePointHaarDensity (p + b) (q + b) (r + b) = threePointHaarDensity p q r := by
  simp only [threePointHaarDensity_def, add_sub_add_right_eq_sub]

/-- `Real.threePointHaarDensity` scales by `|a|⁻³` under simultaneous multiplication by `a`. -/
theorem threePointHaarDensity_mul (a p q r : ℝ) :
    threePointHaarDensity (a * p) (a * q) (a * r) =
      (|a| ^ 3)⁻¹ * threePointHaarDensity p q r := by
  rw [threePointHaarDensity_def, threePointHaarDensity_def]
  have hprod : (a * p - a * q) * (a * q - a * r) * (a * r - a * p) =
      a ^ 3 * ((p - q) * (q - r) * (r - p)) := by ring
  rw [hprod, abs_mul, abs_pow, mul_inv, mul_comm]

/-- Transformation law for `Real.threePointHaarDensity` under inversion `x ↦ -x⁻¹`. -/
theorem threePointHaarDensity_neg_inv {p q r : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    threePointHaarDensity (-p⁻¹) (-q⁻¹) (-r⁻¹) =
      (p ^ 2 * q ^ 2 * r ^ 2) * threePointHaarDensity p q r := by
  rw [threePointHaarDensity_def, threePointHaarDensity_def]
  have h1 : -p⁻¹ - -q⁻¹ = (p - q) / (p * q) := by field_simp [hp, hq]; ring
  have h2 : -q⁻¹ - -r⁻¹ = (q - r) / (q * r) := by field_simp [hq, hr]; ring
  have h3 : -r⁻¹ - -p⁻¹ = (r - p) / (r * p) := by field_simp [hr, hp]; ring
  rw [h1, h2, h3]
  have hprod : ((p - q) / (p * q)) * ((q - r) / (q * r)) * ((r - p) / (r * p)) =
      ((p - q) * (q - r) * (r - p)) / (p ^ 2 * q ^ 2 * r ^ 2) := by
    field_simp [hp, hq, hr]
  rw [hprod, abs_div, inv_div]
  have hpos : 0 ≤ p ^ 2 * q ^ 2 * r ^ 2 := by positivity
  rw [abs_of_nonneg hpos]
  have hne : p ^ 2 * q ^ 2 * r ^ 2 ≠ 0 := by positivity
  field_simp [hne]

end Real

/-! #### Change-of-variables and measure invariance on `ℂ × ℂ × ℂ` and `ℝ × ℝ × ℝ` -/

private lemma ae_eq_inter_of_compl_null {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s t : Set α} (hsc : μ sᶜ = 0) : (t ∩ s : Set α) =ᵐ[μ] t := by
  rw [MeasureTheory.ae_eq_set]
  refine ⟨by rw [Set.sdiff_eq_empty.mpr Set.inter_subset_left, measure_empty],
    measure_mono_null (fun x hx ↦ ?_) hsc⟩
  exact fun hxs ↦ hx.2 ⟨hx.1, hxs⟩

private lemma isAddHaarMeasure_volume_triple {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] :
    Measure.IsAddHaarMeasure (volume : Measure (E × E × E)) := by
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]; infer_instance

private lemma map_withDensity_eq_of_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {f : E → E} {f' : E → E →L[ℝ] E} {s : Set E} {ρ : E → ℝ≥0∞}
    (hs : MeasurableSet s) (hsc : volume sᶜ = 0) (hf_meas : Measurable f)
    (hf_inj : Set.InjOn f s) (hf_img : f '' s = s)
    (hf' : ∀ x ∈ s, HasFDerivAt f (f' x) x)
    (hρ : ∀ x ∈ s, ENNReal.ofReal |(f' x).det| * ρ (f x) = ρ x) :
    Measure.map f (volume.withDensity ρ) = volume.withDensity ρ := by
  have : Measure.IsAddHaarMeasure (volume : Measure E) := inferInstance
  ext t ht
  rw [Measure.map_apply hf_meas ht, withDensity_apply _ (hf_meas ht), withDensity_apply _ ht]
  have h1 := ae_eq_inter_of_compl_null volume hsc (t := f ⁻¹' t)
  have h2 := ae_eq_inter_of_compl_null volume hsc (t := t)
  have himg : f '' (f ⁻¹' t ∩ s) = t ∩ s := by
    rw [Set.image_preimage_inter, hf_img, Set.inter_comm]
  rw [← setLIntegral_congr h1, ← setLIntegral_congr h2, ← himg,
    MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      ((hf_meas ht).inter hs) (fun x hx ↦ (hf' x hx.2).hasFDerivWithinAt)
      (hf_inj.mono Set.inter_subset_right) ρ]
  exact setLIntegral_congr_fun ((hf_meas ht).inter hs) (fun x hx ↦ (hρ x hx.2).symm)

private lemma hasFDerivAt_triple {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {f' : E → E →L[ℝ] E} {x : E × E × E}
    (hf₁ : HasFDerivAt f (f' x.1) x.1) (hf₂ : HasFDerivAt f (f' x.2.1) x.2.1)
    (hf₃ : HasFDerivAt f (f' x.2.2) x.2.2) :
    HasFDerivAt (fun p : E × E × E ↦ (f p.1, f p.2.1, f p.2.2))
      ((f' x.1).prodMap ((f' x.2.1).prodMap (f' x.2.2))) x := by
  have h23 : HasFDerivAt (fun p : E × E × E ↦ (f p.2.1, f p.2.2))
      (((f' x.2.1).prodMap (f' x.2.2)).comp (ContinuousLinearMap.snd ℝ E (E × E))) x :=
    ((hf₂.comp (x.2.1, x.2.2) (ContinuousLinearMap.fst ℝ E E).hasFDerivAt).prodMk
      (hf₃.comp (x.2.1, x.2.2) (ContinuousLinearMap.snd ℝ E E).hasFDerivAt)).comp x
      (ContinuousLinearMap.snd ℝ E (E × E)).hasFDerivAt
  have h1 : HasFDerivAt (fun p : E × E × E ↦ f p.1)
      ((f' x.1).comp (ContinuousLinearMap.fst ℝ E (E × E))) x :=
    hf₁.comp x (ContinuousLinearMap.fst ℝ E (E × E)).hasFDerivAt
  convert h1.prodMk h23 using 1
  ext p <;> simp

private lemma det_prodMap_triple {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L₁ L₂ L₃ : E →L[ℝ] E) :
    (L₁.prodMap (L₂.prodMap L₃)).det = L₁.det * L₂.det * L₃.det := by
  simp only [ContinuousLinearMap.det]
  change (L₁.toLinearMap.prodMap (L₂.toLinearMap.prodMap L₃.toLinearMap)).det = _
  rw [LinearMap.det_prodMap, LinearMap.det_prodMap, mul_assoc]

private lemma volume_triple_nonzero_compl_eq_zero
    {E : Type*} [Zero E] [MeasureSpace E] [SigmaFinite (volume : Measure E)]
    (h0 : (volume : Measure E) ({0} : Set E) = 0) :
    (volume : Measure (E × E × E)) {x : E × E × E | x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0}ᶜ = 0 := by
  have hsub : {x : E × E × E | x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0}ᶜ ⊆
      ({0} ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({0} ×ˢ Set.univ)) ∪
        (Set.univ ×ˢ (Set.univ ×ˢ ({0} : Set E))) := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_not] at hx
    by_cases h1 : x.1 = 0
    · exact Or.inl (Or.inl ⟨h1, trivial⟩)
    · by_cases h2 : x.2.1 = 0
      · exact Or.inl (Or.inr ⟨trivial, h2, trivial⟩)
      · exact Or.inr ⟨trivial, trivial, hx h1 h2⟩
  refine measure_mono_null hsub (measure_union_null (measure_union_null ?_ ?_) ?_)
  · rw [Measure.volume_eq_prod, Measure.prod_prod, h0, zero_mul]
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod, h0,
      zero_mul, mul_zero]
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod, h0,
      mul_zero, mul_zero]

private lemma map_add_triple_withDensity_eq
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] (ρ : E × E × E → ℝ≥0∞) (b : E)
    (hρ : ∀ x : E × E × E, ρ (x.1 + b, x.2.1 + b, x.2.2 + b) = ρ x) :
    Measure.map (fun x : E × E × E ↦ (x.1 + b, x.2.1 + b, x.2.2 + b)) (volume.withDensity ρ) =
      volume.withDensity ρ := by
  have : Measure.IsAddHaarMeasure (volume : Measure (E × E × E)) := isAddHaarMeasure_volume_triple
  have hf_eq : (fun x : E × E × E ↦ (x.1 + b, x.2.1 + b, x.2.2 + b)) = (· + (b, b, b)) := rfl
  rw [hf_eq]
  have hmp := MeasureTheory.measurePreserving_add_right (volume : Measure (E × E × E)) (b, b, b)
  ext t ht
  rw [Measure.map_apply (measurable_add_const _) ht,
    withDensity_apply _ ((measurable_add_const _) ht), withDensity_apply _ ht]
  rw [setLIntegral_congr_fun ((measurable_add_const _) ht) (fun x _ ↦ (hρ x).symm)]
  exact hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.addRight (b, b, b)).measurableEmbedding
    ρ t

private lemma map_mul_triple_withDensity_eq
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜] [FiniteDimensional ℝ 𝕜]
    [MeasureSpace 𝕜] [BorelSpace 𝕜] [Measure.IsAddHaarMeasure (volume : Measure 𝕜)]
    {a : 𝕜} (ha : a ≠ 0) (L : 𝕜 →L[ℝ] 𝕜) (hL : ∀ z : 𝕜, HasFDerivAt (fun w : 𝕜 ↦ a * w) L z)
    (ρ : 𝕜 × 𝕜 × 𝕜 → ℝ≥0∞)
    (hρ : ∀ x : 𝕜 × 𝕜 × 𝕜,
      ENNReal.ofReal |L.det * L.det * L.det| * ρ (a * x.1, a * x.2.1, a * x.2.2) = ρ x) :
    Measure.map (fun x : 𝕜 × 𝕜 × 𝕜 ↦ (a * x.1, a * x.2.1, a * x.2.2)) (volume.withDensity ρ) =
      volume.withDensity ρ := by
  have : Measure.IsAddHaarMeasure (volume : Measure (𝕜 × 𝕜 × 𝕜)) := isAddHaarMeasure_volume_triple
  refine map_withDensity_eq_of_hasFDerivAt (f' := fun _ ↦ L.prodMap (L.prodMap L))
    (s := Set.univ) MeasurableSet.univ (by simp) (by fun_prop) ?_ ?_ (fun x _ ↦ ?_)
    (fun x _ ↦ ?_)
  · intro x _ y _ hxy
    simp only [Prod.mk.injEq, mul_eq_mul_left_iff] at hxy
    ext <;> simp [hxy.1.resolve_right ha, hxy.2.1.resolve_right ha, hxy.2.2.resolve_right ha]
  · ext y
    simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨(a⁻¹ * y.1, a⁻¹ * y.2.1, a⁻¹ * y.2.2), by simp [mul_inv_cancel_left₀ ha]⟩
  · exact hasFDerivAt_triple (f' := fun _ ↦ L) (hL x.1) (hL x.2.1) (hL x.2.2)
  · rw [det_prodMap_triple]; exact hρ x

private lemma map_neg_inv_triple_withDensity_eq
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜] [FiniteDimensional ℝ 𝕜]
    [MeasureSpace 𝕜] [BorelSpace 𝕜] [Measure.IsAddHaarMeasure (volume : Measure 𝕜)]
    (h0 : (volume : Measure 𝕜) ({0} : Set 𝕜) = 0)
    (f' : 𝕜 → 𝕜 →L[ℝ] 𝕜) (hf' : ∀ {z : 𝕜}, z ≠ 0 → HasFDerivAt (fun w : 𝕜 ↦ -w⁻¹) (f' z) z)
    (ρ : 𝕜 × 𝕜 × 𝕜 → ℝ≥0∞)
    (hρ : ∀ x : 𝕜 × 𝕜 × 𝕜, x.1 ≠ 0 → x.2.1 ≠ 0 → x.2.2 ≠ 0 →
      ENNReal.ofReal |(f' x.1).det * (f' x.2.1).det * (f' x.2.2).det| *
        ρ (-x.1⁻¹, -x.2.1⁻¹, -x.2.2⁻¹) = ρ x) :
    Measure.map (fun x : 𝕜 × 𝕜 × 𝕜 ↦ (-x.1⁻¹, -x.2.1⁻¹, -x.2.2⁻¹)) (volume.withDensity ρ) =
      volume.withDensity ρ := by
  have : Measure.IsAddHaarMeasure (volume : Measure (𝕜 × 𝕜 × 𝕜)) := isAddHaarMeasure_volume_triple
  let s : Set (𝕜 × 𝕜 × 𝕜) := {x | x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0}
  have hs : MeasurableSet s :=
    ((isOpen_compl_singleton.preimage continuous_fst).inter
      ((isOpen_compl_singleton.preimage (continuous_fst.comp continuous_snd)).inter
        (isOpen_compl_singleton.preimage (continuous_snd.comp continuous_snd)))).measurableSet
  refine map_withDensity_eq_of_hasFDerivAt
    (f' := fun x ↦ (f' x.1).prodMap ((f' x.2.1).prodMap (f' x.2.2)))
    hs (volume_triple_nonzero_compl_eq_zero h0) (by fun_prop) ?_ ?_ (fun x hx ↦ ?_)
    (fun x hx ↦ ?_)
  · intro x _ y _ hxy
    simp only [Prod.mk.injEq, neg_inj, inv_inj] at hxy
    ext <;> simp [hxy.1, hxy.2.1, hxy.2.2]
  · ext y
    simp only [Set.mem_image, s, Set.mem_ofPred_eq]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨(-y.1⁻¹, -y.2.1⁻¹, -y.2.2⁻¹), ?_, ?_⟩⟩
    · rw [← hxy]; exact ⟨by simp [hx.1], by simp [hx.2.1], by simp [hx.2.2]⟩
    · exact ⟨by simp [hy.1], by simp [hy.2.1], by simp [hy.2.2]⟩
    · ext <;> simp
  · exact hasFDerivAt_triple (hf' hx.1) (hf' hx.2.1) (hf' hx.2.2)
  · rw [det_prodMap_triple]; exact hρ x hx.1 hx.2.1 hx.2.2

private lemma map_comp_triple_eq {X : Type*} [MeasurableSpace X] {f g : X → X}
    (hf : Measurable f) (hg : Measurable g) (μ : Measure (X × X × X))
    (ihf : Measure.map (fun x : X × X × X ↦ (f x.1, f x.2.1, f x.2.2)) μ = μ)
    (ihg : Measure.map (fun x : X × X × X ↦ (g x.1, g x.2.1, g x.2.2)) μ = μ) :
    Measure.map (fun x : X × X × X ↦ (f (g x.1), f (g x.2.1), f (g x.2.2))) μ = μ := by
  have hcomp : (fun x : X × X × X ↦ (f (g x.1), f (g x.2.1), f (g x.2.2))) =
      (fun x : X × X × X ↦ (f x.1, f x.2.1, f x.2.2)) ∘
        (fun x : X × X × X ↦ (g x.1, g x.2.1, g x.2.2)) := rfl
  have hf_m : Measurable (fun x : X × X × X ↦ (f x.1, f x.2.1, f x.2.2)) := by fun_prop
  have hg_m : Measurable (fun x : X × X × X ↦ (g x.1, g x.2.1, g x.2.2)) := by fun_prop
  rw [hcomp, ← Measure.map_map hf_m hg_m, ihg, ihf]

namespace Complex

private lemma det_toSpanSingleton_restrictScalars (c : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_apply,
    Complex.normSq_eq_norm_sq]

/-- Translation invariance of the complex three-point Haar measure
`volume.withDensity (fun x ↦ ENNReal.ofReal (threePointHaarDensity x.1 x.2.1 x.2.2))`. -/
theorem map_add_volume_withDensity_threePointHaarDensity (b : ℂ) :
    Measure.map (fun x : ℂ × ℂ × ℂ ↦ (x.1 + b, x.2.1 + b, x.2.2 + b))
        (volume.withDensity fun x : ℂ × ℂ × ℂ ↦
          ENNReal.ofReal (threePointHaarDensity x.1 x.2.1 x.2.2)) =
      volume.withDensity fun x : ℂ × ℂ × ℂ ↦
        ENNReal.ofReal (threePointHaarDensity x.1 x.2.1 x.2.2) :=
  map_add_triple_withDensity_eq _ b (fun x ↦ by simp)

/-- Dilation invariance (`a ≠ 0`) of the complex three-point Haar measure via Lebesgue
change-of-variables. -/
theorem map_mul_volume_withDensity_threePointHaarDensity {a : ℂ} (ha : a ≠ 0) :
    Measure.map (fun x : ℂ × ℂ × ℂ ↦ (a * x.1, a * x.2.1, a * x.2.2))
        (volume.withDensity fun x : ℂ × ℂ × ℂ ↦
          ENNReal.ofReal (threePointHaarDensity x.1 x.2.1 x.2.2)) =
      volume.withDensity fun x : ℂ × ℂ × ℂ ↦
        ENNReal.ofReal (threePointHaarDensity x.1 x.2.1 x.2.2) := by
  let L : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ
  refine map_mul_triple_withDensity_eq ha L (fun z ↦ by
    simpa using ((hasDerivAt_id z).const_mul a).hasFDerivAt.restrictScalars ℝ) _ (fun x ↦ ?_)
  simp only [L, det_toSpanSingleton_restrictScalars, threePointHaarDensity_mul]
  have hnonneg : 0 ≤ ‖a‖ ^ 2 * ‖a‖ ^ 2 * ‖a‖ ^ 2 := by positivity
  rw [abs_of_nonneg hnonneg, ← ENNReal.ofReal_mul hnonneg, ← mul_assoc]
  have hpow : (‖a‖ ^ 2 * ‖a‖ ^ 2 * ‖a‖ ^ 2) * (‖a‖ ^ 6)⁻¹ = 1 := by
    field_simp [(norm_pos_iff.mpr ha).ne']
  rw [hpow, one_mul]

/-- Inversion invariance (`z ↦ -z⁻¹`) of the complex three-point Haar measure via Lebesgue
change-of-variables. -/
theorem map_neg_inv_volume_withDensity_threePointHaarDensity :
    Measure.map (fun x : ℂ × ℂ × ℂ ↦ (-x.1⁻¹, -x.2.1⁻¹, -x.2.2⁻¹))
        (volume.withDensity fun x : ℂ × ℂ × ℂ ↦
          ENNReal.ofReal (threePointHaarDensity x.1 x.2.1 x.2.2)) =
      volume.withDensity fun x : ℂ × ℂ × ℂ ↦
        ENNReal.ofReal (threePointHaarDensity x.1 x.2.1 x.2.2) := by
  let f' : ℂ → ℂ →L[ℝ] ℂ := fun z ↦
    (ContinuousLinearMap.toSpanSingleton ℂ (z ^ 2)⁻¹).restrictScalars ℝ
  refine map_neg_inv_triple_withDensity_eq (measure_singleton 0) f' (fun {z} hz ↦ ?_) _
    (fun x hx1 hx2 hx3 ↦ ?_)
  · have hinv := (hasDerivAt_inv hz).neg
    rw [neg_neg] at hinv
    exact hinv.hasFDerivAt.restrictScalars ℝ
  · simp only [f', det_toSpanSingleton_restrictScalars, norm_inv, norm_pow,
      threePointHaarDensity_neg_inv hx1 hx2 hx3]
    have hnonneg : 0 ≤ (‖x.1‖ ^ 2)⁻¹ ^ 2 * (‖x.2.1‖ ^ 2)⁻¹ ^ 2 * (‖x.2.2‖ ^ 2)⁻¹ ^ 2 := by
      positivity
    rw [abs_of_nonneg hnonneg, ← ENNReal.ofReal_mul hnonneg, ← mul_assoc]
    have hpow :
        ((‖x.1‖ ^ 2)⁻¹ ^ 2 * (‖x.2.1‖ ^ 2)⁻¹ ^ 2 * (‖x.2.2‖ ^ 2)⁻¹ ^ 2) *
          (‖x.1‖ ^ 4 * ‖x.2.1‖ ^ 4 * ‖x.2.2‖ ^ 4) = 1 := by
      field_simp [norm_ne_zero_iff.mpr hx1, norm_ne_zero_iff.mpr hx2, norm_ne_zero_iff.mpr hx3]
    rw [hpow, one_mul]

/-- The class of self-maps of `ℂ` generated under composition by translations `z ↦ z + b`,
nonzero dilations `z ↦ a * z` (`a ≠ 0`), and inversion `z ↦ -z⁻¹`. -/
inductive IsGeneratedMoebiusMap : (ℂ → ℂ) → Prop
  | trans (b : ℂ) : IsGeneratedMoebiusMap (fun z ↦ z + b)
  | dil {a : ℂ} (ha : a ≠ 0) : IsGeneratedMoebiusMap (fun z ↦ a * z)
  | inv : IsGeneratedMoebiusMap (fun z ↦ -z⁻¹)
  | comp {f g : ℂ → ℂ} :
      IsGeneratedMoebiusMap f → IsGeneratedMoebiusMap g → IsGeneratedMoebiusMap (f ∘ g)

/-- Every map generated by translations, nonzero dilations, and inversion is measurable on `ℂ`. -/
theorem IsGeneratedMoebiusMap.measurable {f : ℂ → ℂ} (hf : IsGeneratedMoebiusMap f) :
    Measurable f := by
  induction hf with
  | trans b => fun_prop
  | dil _ => fun_prop
  | inv => fun_prop
  | comp _ _ hf_meas hg_meas => exact hf_meas.comp hg_meas

/-- Positive witness for `Complex.IsGeneratedMoebiusMap`: affine maps `z ↦ a * z + b` with
`a ≠ 0`. -/
theorem isGeneratedMoebiusMap_affine {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    IsGeneratedMoebiusMap (fun z : ℂ ↦ a * z + b) :=
  (IsGeneratedMoebiusMap.trans b).comp (IsGeneratedMoebiusMap.dil ha)

/-- Measure-level invariance of the complex three-point Haar measure under every map generated by
translations, nonzero dilations, and inversion. -/
theorem map_volume_withDensity_threePointHaarDensity_of_isGeneratedMoebiusMap
    {f : ℂ → ℂ} (hf : IsGeneratedMoebiusMap f) :
    Measure.map (fun x : ℂ × ℂ × ℂ ↦ (f x.1, f x.2.1, f x.2.2))
        (volume.withDensity fun x : ℂ × ℂ × ℂ ↦
          ENNReal.ofReal (threePointHaarDensity x.1 x.2.1 x.2.2)) =
      volume.withDensity fun x : ℂ × ℂ × ℂ ↦
        ENNReal.ofReal (threePointHaarDensity x.1 x.2.1 x.2.2) := by
  induction hf with
  | trans b => exact map_add_volume_withDensity_threePointHaarDensity b
  | dil ha => exact map_mul_volume_withDensity_threePointHaarDensity ha
  | inv => exact map_neg_inv_volume_withDensity_threePointHaarDensity
  | @comp f g hf hg ihf ihg => exact map_comp_triple_eq hf.measurable hg.measurable _ ihf ihg

/-- Negative witness: the constant zero map does not preserve the complex three-point Haar measure,
and therefore is not in `Complex.IsGeneratedMoebiusMap`. -/
theorem not_isGeneratedMoebiusMap_zero : ¬ IsGeneratedMoebiusMap (fun _ : ℂ ↦ 0) := by
  intro hf
  have hmap := map_volume_withDensity_threePointHaarDensity_of_isGeneratedMoebiusMap hf
  let μ : Measure (ℂ × ℂ × ℂ) := volume.withDensity fun x : ℂ × ℂ × ℂ ↦
    ENNReal.ofReal (threePointHaarDensity x.1 x.2.1 x.2.2)
  let t : Set (ℂ × ℂ × ℂ) := {(0, 0, 0)}ᶜ
  have h1 : Measure.map (fun _ : ℂ × ℂ × ℂ ↦ (0, 0, 0)) μ t = 0 := by
    rw [Measure.map_apply measurable_const (measurableSet_singleton _).compl]
    have hpre : (fun _ : ℂ × ℂ × ℂ ↦ (0, 0, 0)) ⁻¹' t = ∅ := by ext x; simp [t]
    rw [hpre, measure_empty]
  have h2 : μ t = 0 := by simpa [μ] using (congrArg (fun ν : Measure _ ↦ ν t) hmap).symm.trans h1
  let B : Set (ℂ × ℂ × ℂ) :=
    Metric.ball (0 : ℂ) (1 / 4) ×ˢ Metric.ball (1 : ℂ) (1 / 4) ×ˢ Metric.ball (-1 : ℂ) (1 / 4)
  have hB_open : IsOpen B := Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hB_sub : B ⊆ t := fun x hx hxeq ↦ by
    have hmem : (0 : ℂ) ∈ Metric.ball (1 : ℂ) (1 / 4) := by
      simpa [show x.2.1 = 0 from congrArg (fun p : ℂ × ℂ × ℂ ↦ p.2.1) hxeq] using hx.2.1
    norm_num [Metric.mem_ball, dist_zero_left] at hmem
  have hsep : ∀ {u v c₁ c₂ : ℂ}, 1 ≤ dist c₁ c₂ →
      dist u c₁ < 1 / 4 → dist v c₂ < 1 / 4 → u ≠ v := fun {u v c₁ c₂} hc h1 h2 huv ↦ by
    have : dist c₁ c₂ < 1 / 2 := by
      calc dist c₁ c₂ ≤ dist c₁ u + dist u c₂ := dist_triangle _ _ _
      _ = dist u c₁ + dist v c₂ := by rw [dist_comm, huv]
      _ < 1 / 4 + 1 / 4 := add_lt_add h1 h2
      _ = 1 / 2 := by norm_num
    linarith
  have hdens_pos : ∀ x ∈ B, 0 < ENNReal.ofReal (threePointHaarDensity x.1 x.2.1 x.2.2) := by
    intro x hx
    rw [ENNReal.ofReal_pos]
    refine threePointHaarDensity_pos
      (hsep (by norm_num [dist_zero_left]) hx.1 hx.2.1)
      (hsep (by norm_num [Complex.dist_eq]) hx.2.1 hx.2.2)
      (hsep (by norm_num [Complex.dist_eq]) hx.2.2 hx.1)
  have hB_pos : 0 < μ B := by
    have hm : Measurable (fun x : ℂ × ℂ × ℂ ↦
        ENNReal.ofReal (threePointHaarDensity x.1 x.2.1 x.2.2)) :=
      ENNReal.measurable_ofReal.comp measurable_threePointHaarDensity
    rw [withDensity_apply _ hB_open.measurableSet, MeasureTheory.setLIntegral_pos_iff hm]
    exact (hB_open.measure_pos volume ⟨(0, 1, -1), by simp [B]⟩).trans_le
      (measure_mono fun x hx ↦ ⟨(hdens_pos x hx).ne', hx⟩)
  exact absurd ((measure_mono hB_sub).trans h2.le) (not_le.mpr hB_pos)

end Complex

namespace Real

private lemma det_toSpanSingleton (c : ℝ) :
    (ContinuousLinearMap.toSpanSingleton ℝ c).det = c := by
  simp [ContinuousLinearMap.det]

/-- Translation invariance of the real three-point Haar measure
`volume.withDensity (fun x ↦ ENNReal.ofReal (threePointHaarDensity x.1 x.2.1 x.2.2))`. -/
theorem map_add_volume_withDensity_threePointHaarDensity (b : ℝ) :
    Measure.map (fun x : ℝ × ℝ × ℝ ↦ (x.1 + b, x.2.1 + b, x.2.2 + b))
        (volume.withDensity fun x : ℝ × ℝ × ℝ ↦
          ENNReal.ofReal (threePointHaarDensity x.1 x.2.1 x.2.2)) =
      volume.withDensity fun x : ℝ × ℝ × ℝ ↦
        ENNReal.ofReal (threePointHaarDensity x.1 x.2.1 x.2.2) :=
  map_add_triple_withDensity_eq _ b (fun x ↦ by simp)

/-- Dilation invariance (`a ≠ 0`) of the real three-point Haar measure via Lebesgue
change-of-variables. -/
theorem map_mul_volume_withDensity_threePointHaarDensity {a : ℝ} (ha : a ≠ 0) :
    Measure.map (fun x : ℝ × ℝ × ℝ ↦ (a * x.1, a * x.2.1, a * x.2.2))
        (volume.withDensity fun x : ℝ × ℝ × ℝ ↦
          ENNReal.ofReal (threePointHaarDensity x.1 x.2.1 x.2.2)) =
      volume.withDensity fun x : ℝ × ℝ × ℝ ↦
        ENNReal.ofReal (threePointHaarDensity x.1 x.2.1 x.2.2) := by
  let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.toSpanSingleton ℝ a
  refine map_mul_triple_withDensity_eq ha L (fun z ↦ by
    simpa using ((hasDerivAt_id z).const_mul a).hasFDerivAt) _ (fun x ↦ ?_)
  simp only [L, det_toSpanSingleton, threePointHaarDensity_mul]
  have habs : |a * a * a| = |a| ^ 3 := by rw [abs_mul, abs_mul]; ring
  rw [habs, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 3 (abs_ne_zero.mpr ha)), one_mul]

/-- Inversion invariance (`x ↦ -x⁻¹`) of the real three-point Haar measure via Lebesgue
change-of-variables. -/
theorem map_neg_inv_volume_withDensity_threePointHaarDensity :
    Measure.map (fun x : ℝ × ℝ × ℝ ↦ (-x.1⁻¹, -x.2.1⁻¹, -x.2.2⁻¹))
        (volume.withDensity fun x : ℝ × ℝ × ℝ ↦
          ENNReal.ofReal (threePointHaarDensity x.1 x.2.1 x.2.2)) =
      volume.withDensity fun x : ℝ × ℝ × ℝ ↦
        ENNReal.ofReal (threePointHaarDensity x.1 x.2.1 x.2.2) := by
  let f' : ℝ → ℝ →L[ℝ] ℝ := fun z ↦ ContinuousLinearMap.toSpanSingleton ℝ (z ^ 2)⁻¹
  refine map_neg_inv_triple_withDensity_eq Real.volume_singleton f' (fun {z} hz ↦ ?_) _
    (fun x hx1 hx2 hx3 ↦ ?_)
  · have hinv := (hasDerivAt_inv hz).neg; rw [neg_neg] at hinv; exact hinv.hasFDerivAt
  · simp only [f', det_toSpanSingleton, threePointHaarDensity_neg_inv hx1 hx2 hx3]
    have hnonneg : 0 ≤ (x.1 ^ 2)⁻¹ * (x.2.1 ^ 2)⁻¹ * (x.2.2 ^ 2)⁻¹ := by positivity
    rw [abs_of_nonneg hnonneg, ← ENNReal.ofReal_mul hnonneg, ← mul_assoc]
    have hpow : ((x.1 ^ 2)⁻¹ * (x.2.1 ^ 2)⁻¹ * (x.2.2 ^ 2)⁻¹) *
        (x.1 ^ 2 * x.2.1 ^ 2 * x.2.2 ^ 2) = 1 := by field_simp [hx1, hx2, hx3]
    rw [hpow, one_mul]

/-- The class of self-maps of `ℝ` generated under composition by translations `x ↦ x + b`,
nonzero dilations `x ↦ a * x` (`a ≠ 0`), and inversion `x ↦ -x⁻¹`. -/
inductive IsGeneratedMoebiusMap : (ℝ → ℝ) → Prop
  | trans (b : ℝ) : IsGeneratedMoebiusMap (fun x ↦ x + b)
  | dil {a : ℝ} (ha : a ≠ 0) : IsGeneratedMoebiusMap (fun x ↦ a * x)
  | inv : IsGeneratedMoebiusMap (fun x ↦ -x⁻¹)
  | comp {f g : ℝ → ℝ} :
      IsGeneratedMoebiusMap f → IsGeneratedMoebiusMap g → IsGeneratedMoebiusMap (f ∘ g)

/-- Every map generated by translations, nonzero dilations, and inversion is measurable on `ℝ`. -/
theorem IsGeneratedMoebiusMap.measurable {f : ℝ → ℝ} (hf : IsGeneratedMoebiusMap f) :
    Measurable f := by
  induction hf with
  | trans b => fun_prop
  | dil _ => fun_prop
  | inv => fun_prop
  | comp _ _ hf_meas hg_meas => exact hf_meas.comp hg_meas

/-- Measure-level invariance of the real three-point Haar measure under every map generated by
translations, nonzero dilations, and inversion. -/
theorem map_volume_withDensity_threePointHaarDensity_of_isGeneratedMoebiusMap
    {f : ℝ → ℝ} (hf : IsGeneratedMoebiusMap f) :
    Measure.map (fun x : ℝ × ℝ × ℝ ↦ (f x.1, f x.2.1, f x.2.2))
        (volume.withDensity fun x : ℝ × ℝ × ℝ ↦
          ENNReal.ofReal (threePointHaarDensity x.1 x.2.1 x.2.2)) =
      volume.withDensity fun x : ℝ × ℝ × ℝ ↦
        ENNReal.ofReal (threePointHaarDensity x.1 x.2.1 x.2.2) := by
  induction hf with
  | trans b => exact map_add_volume_withDensity_threePointHaarDensity b
  | dil ha => exact map_mul_volume_withDensity_threePointHaarDensity ha
  | inv => exact map_neg_inv_volume_withDensity_threePointHaarDensity
  | @comp f g hf hg ihf ihg => exact map_comp_triple_eq hf.measurable hg.measurable _ ihf ihg

end Real

/-! #### Haar-measure pushforward uniqueness -/

private lemma isMulLeftInvariant_comap_of_equivariant
    {G X : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] [MeasurableSpace X]
    {Φ : G → X × X × X} (hΦ : MeasurableEmbedding Φ) {act : G → X → X}
    (hact_mul : ∀ g h : G, ∀ x : X, act (g * h) x = act g (act h x))
    (hact_one : ∀ x : X, act 1 x = x) (hact_meas : ∀ g : G, Measurable (act g))
    (hΦ_eq : ∀ g h : G, Φ (g * h) = (act g (Φ h).1, act g (Φ h).2.1, act g (Φ h).2.2))
    {ν : Measure (X × X × X)}
    (hν : ∀ g : G, Measure.map (fun x : X × X × X ↦ (act g x.1, act g x.2.1, act g x.2.2)) ν = ν) :
    Measure.IsMulLeftInvariant (Measure.comap Φ ν) := by
  rw [← MeasureTheory.forall_measure_preimage_mul_iff]
  intro g s hs
  have hpre : (g * ·) ⁻¹' s = (g⁻¹ * ·) '' s := by
    ext h; simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun hgs ↦ ⟨g * h, hgs, by simp⟩, by rintro ⟨k, hks, rfl⟩; simpa using hks⟩
  have himg : Φ '' ((g * ·) ⁻¹' s) =
      (fun x : X × X × X ↦ (act g x.1, act g x.2.1, act g x.2.2)) ⁻¹' (Φ '' s) := by
    ext y; simp only [hpre, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨k, ⟨h, hhs, rfl⟩, rfl⟩
      refine ⟨h, hhs, ?_⟩
      rw [hΦ_eq]
      have hid : ∀ x : X, act g (act g⁻¹ x) = x := fun x ↦ by
        rw [← hact_mul, mul_inv_cancel, hact_one]
      simp [hid]
    · rintro ⟨h, hhs, hh⟩
      refine ⟨g⁻¹ * h, ⟨h, hhs, rfl⟩, ?_⟩
      rw [hΦ_eq, hh]
      have hid : ∀ x : X, act g⁻¹ (act g x) = x := fun x ↦ by
        rw [← hact_mul, inv_mul_cancel, hact_one]
      simp [hid]
  have hm : Measurable (fun x : X × X × X ↦ (act g x.1, act g x.2.1, act g x.2.2)) := by
    have := hact_meas g; fun_prop
  rw [hΦ.comap_apply, hΦ.comap_apply, himg, ← Measure.map_apply hm
    (hΦ.measurableSet_image.mpr hs), hν g]

private lemma sigmaFinite_comap_of_sigmaFinite
    {G Y : Type*} [MeasurableSpace G] [MeasurableSpace Y]
    {Φ : G → Y} (hΦ : MeasurableEmbedding Φ) {ν : Measure Y} [SigmaFinite ν] :
    SigmaFinite (Measure.comap Φ ν) :=
  ⟨⟨{
    set := fun n ↦ Φ ⁻¹' (MeasureTheory.spanningSets ν n)
    set_mem := fun _ ↦ Set.mem_univ _
    finite := fun n ↦ by
      rw [hΦ.comap_apply]
      exact (measure_mono (Set.image_preimage_subset Φ _)).trans_lt
        (MeasureTheory.measure_spanningSets_lt_top ν n)
    spanning := by
      rw [← Set.preimage_iUnion, MeasureTheory.iUnion_spanningSets, Set.preimage_univ]
  }⟩⟩

private lemma haarMeasure_comap_eq_and_map_eq
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [MeasurableSpace X] {Φ : G → X × X × X} (hΦ : MeasurableEmbedding Φ) {act : G → X → X}
    (hact_mul : ∀ g h : G, ∀ x : X, act (g * h) x = act g (act h x))
    (hact_one : ∀ x : X, act 1 x = x) (hact_meas : ∀ g : G, Measurable (act g))
    (hΦ_eq : ∀ g h : G, Φ (g * h) = (act g (Φ h).1, act g (Φ h).2.1, act g (Φ h).2.2))
    {ν : Measure (X × X × X)} [SigmaFinite ν]
    (hν : ∀ g : G, Measure.map (fun x : X × X × X ↦ (act g x.1, act g x.2.1, act g x.2.2)) ν = ν)
    (K₀ : TopologicalSpace.PositiveCompacts G) :
    Measure.comap Φ ν = Measure.comap Φ ν K₀ • Measure.haarMeasure K₀ ∧
      ν.restrict (Set.range Φ) = Measure.comap Φ ν K₀ • Measure.map Φ (Measure.haarMeasure K₀) := by
  have : Measure.IsMulLeftInvariant (Measure.comap Φ ν) :=
    isMulLeftInvariant_comap_of_equivariant hΦ hact_mul hact_one hact_meas hΦ_eq hν
  have : SigmaFinite (Measure.comap Φ ν) := sigmaFinite_comap_of_sigmaFinite hΦ
  have huniq : Measure.comap Φ ν = Measure.comap Φ ν K₀ • Measure.haarMeasure K₀ :=
    MeasureTheory.Measure.haarMeasure_unique (Measure.comap Φ ν) K₀
  refine ⟨huniq, ?_⟩
  have hmap := congrArg (Measure.map Φ) huniq
  rwa [hΦ.map_comap, Measure.map_smul _ hΦ.measurable.aemeasurable] at hmap

namespace Complex

/-- **Haar-measure pushforward uniqueness on `ℂ × ℂ × ℂ`**: if a second-countable topological
group `G` acts on `ℂ` by maps generated by translations, nonzero dilations, and inversion, and
`Φ : G → ℂ × ℂ × ℂ` is a `G`-equivariant measurable embedding, then the pullback of the complex
three-point Haar measure along `Φ` is a scalar multiple of `Measure.haarMeasure K₀`. -/
theorem haarMeasure_comap_threePointHaarDensity_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [MulAction G ℂ] (hgen : ∀ g : G, IsGeneratedMoebiusMap (fun z : ℂ ↦ g • z))
    {Φ : G → ℂ × ℂ × ℂ} (hΦ : MeasurableEmbedding Φ)
    (hΦ_eq : ∀ g h : G, Φ (g * h) = (g • (Φ h).1, g • (Φ h).2.1, g • (Φ h).2.2))
    (K₀ : TopologicalSpace.PositiveCompacts G) :
    Measure.comap Φ (volume.withDensity fun x : ℂ × ℂ × ℂ ↦
        ENNReal.ofReal (threePointHaarDensity x.1 x.2.1 x.2.2)) =
      Measure.comap Φ (volume.withDensity fun x : ℂ × ℂ × ℂ ↦
        ENNReal.ofReal (threePointHaarDensity x.1 x.2.1 x.2.2)) K₀ • Measure.haarMeasure K₀ :=
  (haarMeasure_comap_eq_and_map_eq hΦ (fun g h x ↦ mul_smul g h x) (fun x ↦ one_smul G x)
    (fun g ↦ (hgen g).measurable) hΦ_eq
    (fun g ↦ map_volume_withDensity_threePointHaarDensity_of_isGeneratedMoebiusMap (hgen g)) K₀).1

/-- Pushforward form of `Complex.haarMeasure_comap_threePointHaarDensity_eq`: the restriction of the
complex three-point Haar measure to `Set.range Φ` is a scalar multiple of
`Measure.map Φ (MeasureTheory.Measure.haarMeasure K₀)`. -/
theorem map_haarMeasure_threePointHaarDensity_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [MulAction G ℂ] (hgen : ∀ g : G, IsGeneratedMoebiusMap (fun z : ℂ ↦ g • z))
    {Φ : G → ℂ × ℂ × ℂ} (hΦ : MeasurableEmbedding Φ)
    (hΦ_eq : ∀ g h : G, Φ (g * h) = (g • (Φ h).1, g • (Φ h).2.1, g • (Φ h).2.2))
    (K₀ : TopologicalSpace.PositiveCompacts G) :
    (volume.withDensity fun x : ℂ × ℂ × ℂ ↦
        ENNReal.ofReal (threePointHaarDensity x.1 x.2.1 x.2.2)).restrict (Set.range Φ) =
      Measure.comap Φ (volume.withDensity fun x : ℂ × ℂ × ℂ ↦
        ENNReal.ofReal (threePointHaarDensity x.1 x.2.1 x.2.2)) K₀ •
        Measure.map Φ (Measure.haarMeasure K₀) :=
  (haarMeasure_comap_eq_and_map_eq hΦ (fun g h x ↦ mul_smul g h x) (fun x ↦ one_smul G x)
    (fun g ↦ (hgen g).measurable) hΦ_eq
    (fun g ↦ map_volume_withDensity_threePointHaarDensity_of_isGeneratedMoebiusMap (hgen g)) K₀).2

end Complex

namespace Real

/-- **Haar-measure pushforward uniqueness on `ℝ × ℝ × ℝ`**: if a second-countable topological
group `G` acts on `ℝ` by maps generated by translations, nonzero dilations, and inversion, and
`Φ : G → ℝ × ℝ × ℝ` is a `G`-equivariant measurable embedding, then the pullback of the real
three-point Haar measure along `Φ` is a scalar multiple of `Measure.haarMeasure K₀`. -/
theorem haarMeasure_comap_threePointHaarDensity_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [MulAction G ℝ] (hgen : ∀ g : G, IsGeneratedMoebiusMap (fun x : ℝ ↦ g • x))
    {Φ : G → ℝ × ℝ × ℝ} (hΦ : MeasurableEmbedding Φ)
    (hΦ_eq : ∀ g h : G, Φ (g * h) = (g • (Φ h).1, g • (Φ h).2.1, g • (Φ h).2.2))
    (K₀ : TopologicalSpace.PositiveCompacts G) :
    Measure.comap Φ (volume.withDensity fun x : ℝ × ℝ × ℝ ↦
        ENNReal.ofReal (threePointHaarDensity x.1 x.2.1 x.2.2)) =
      Measure.comap Φ (volume.withDensity fun x : ℝ × ℝ × ℝ ↦
        ENNReal.ofReal (threePointHaarDensity x.1 x.2.1 x.2.2)) K₀ • Measure.haarMeasure K₀ :=
  (haarMeasure_comap_eq_and_map_eq hΦ (fun g h x ↦ mul_smul g h x) (fun x ↦ one_smul G x)
    (fun g ↦ (hgen g).measurable) hΦ_eq
    (fun g ↦ map_volume_withDensity_threePointHaarDensity_of_isGeneratedMoebiusMap (hgen g)) K₀).1

/-- Pushforward form of `Real.haarMeasure_comap_threePointHaarDensity_eq`: the restriction of the
real three-point Haar measure to `Set.range Φ` is a scalar multiple of
`Measure.map Φ (MeasureTheory.Measure.haarMeasure K₀)`. -/
theorem map_haarMeasure_threePointHaarDensity_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [MulAction G ℝ] (hgen : ∀ g : G, IsGeneratedMoebiusMap (fun x : ℝ ↦ g • x))
    {Φ : G → ℝ × ℝ × ℝ} (hΦ : MeasurableEmbedding Φ)
    (hΦ_eq : ∀ g h : G, Φ (g * h) = (g • (Φ h).1, g • (Φ h).2.1, g • (Φ h).2.2))
    (K₀ : TopologicalSpace.PositiveCompacts G) :
    (volume.withDensity fun x : ℝ × ℝ × ℝ ↦
        ENNReal.ofReal (threePointHaarDensity x.1 x.2.1 x.2.2)).restrict (Set.range Φ) =
      Measure.comap Φ (volume.withDensity fun x : ℝ × ℝ × ℝ ↦
        ENNReal.ofReal (threePointHaarDensity x.1 x.2.1 x.2.2)) K₀ •
        Measure.map Φ (Measure.haarMeasure K₀) :=
  (haarMeasure_comap_eq_and_map_eq hΦ (fun g h x ↦ mul_smul g h x) (fun x ↦ one_smul G x)
    (fun g ↦ (hgen g).measurable) hΦ_eq
    (fun g ↦ map_volume_withDensity_threePointHaarDensity_of_isGeneratedMoebiusMap (hgen g)) K₀).2

end Real

end HaarDensities

/-! ### Section 3: Strip-to-half-plane conformal isomorphism -/

namespace Complex

/-- The open horizontal strip `{z : ℂ | 0 < z.im ∧ z.im < Real.pi}` of height `π`. -/
def stripSet : Set ℂ := {z : ℂ | 0 < z.im ∧ z.im < Real.pi}

/-- Definitional unfolding of `Complex.stripSet`. -/
theorem stripSet_def : stripSet = {z : ℂ | 0 < z.im ∧ z.im < Real.pi} :=
  rfl

/-- Membership criterion for `Complex.stripSet`. -/
@[simp]
theorem mem_stripSet {z : ℂ} : z ∈ stripSet ↔ 0 < z.im ∧ z.im < Real.pi :=
  Iff.rfl

/-- `Complex.stripSet` equals `Complex.im ⁻¹' Set.Ioo 0 Real.pi`. -/
theorem stripSet_eq_im_preimage : stripSet = Complex.im ⁻¹' Set.Ioo 0 Real.pi :=
  rfl

/-- `Complex.stripSet` is an open subset of `ℂ`. -/
theorem isOpen_stripSet : IsOpen stripSet :=
  isOpen_Ioo.preimage Complex.continuous_im

/-- The open horizontal strip `{z : ℂ | 0 < z.im ∧ z.im < Real.pi}` bundled as a
`TopologicalSpace.Opens ℂ`. -/
def stripOpens : TopologicalSpace.Opens ℂ :=
  ⟨stripSet, isOpen_stripSet⟩

/-- Definitional unfolding of `Complex.stripOpens`. -/
theorem stripOpens_def : stripOpens = ⟨stripSet, isOpen_stripSet⟩ :=
  rfl

/-- Underlying set coercion for `Complex.stripOpens`. -/
@[simp]
theorem coe_stripOpens : (stripOpens : Set ℂ) = stripSet :=
  rfl

/-- Membership criterion for `Complex.stripOpens`. -/
@[simp]
theorem mem_stripOpens {z : ℂ} : z ∈ stripOpens ↔ 0 < z.im ∧ z.im < Real.pi :=
  Iff.rfl

/-- Positive witness for `Complex.stripSet`: `Complex.I ∈ Complex.stripSet`. -/
theorem I_mem_stripSet : Complex.I ∈ stripSet :=
  ⟨by simp, by simp only [I_im]; linarith [Real.two_le_pi]⟩

/-- Negative witness for `Complex.stripSet`: `(0 : ℂ) ∉ Complex.stripSet`. -/
theorem zero_not_mem_stripSet : (0 : ℂ) ∉ stripSet := by
  simp

/-- `Complex.exp` maps `Complex.stripSet` into `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem mapsTo_exp_stripSet :
    MapsTo Complex.exp stripSet UpperHalfPlane.upperHalfPlaneSet := by
  intro z hz
  rw [UpperHalfPlane.upperHalfPlaneSet, Set.mem_ofPred_eq, Complex.exp_im]
  exact mul_pos (Real.exp_pos z.re) (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2)

/-- `Complex.log` maps `UpperHalfPlane.upperHalfPlaneSet` into `Complex.stripSet`. -/
theorem mapsTo_log_upperHalfPlaneSet :
    MapsTo Complex.log UpperHalfPlane.upperHalfPlaneSet stripSet :=
  TauCeti.bijOn_log_upperHalfPlaneSet.mapsTo

/-- `Complex.log` and `Complex.exp` are mutual inverses between `Complex.stripSet` and
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem invOn_exp_log_stripSet :
    InvOn Complex.log Complex.exp stripSet UpperHalfPlane.upperHalfPlaneSet :=
  ⟨fun _ hz ↦ Complex.log_exp ((neg_neg_of_pos Real.pi_pos).trans hz.1) hz.2.le,
    fun _ hw ↦ Complex.exp_log (ne_of_apply_ne Complex.im hw.ne')⟩

/-- `Complex.exp` maps `Complex.stripSet` bijectively onto `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem bijOn_exp_stripSet :
    BijOn Complex.exp stripSet UpperHalfPlane.upperHalfPlaneSet :=
  invOn_exp_log_stripSet.bijOn mapsTo_exp_stripSet mapsTo_log_upperHalfPlaneSet

/-- `Complex.log` maps `UpperHalfPlane.upperHalfPlaneSet` bijectively onto `Complex.stripSet`. -/
theorem bijOn_log_upperHalfPlaneSet :
    BijOn Complex.log UpperHalfPlane.upperHalfPlaneSet stripSet :=
  TauCeti.bijOn_log_upperHalfPlaneSet

/-- `Complex.exp` is complex-differentiable on `Complex.stripSet`. -/
theorem differentiableOn_exp_stripSet : DifferentiableOn ℂ Complex.exp stripSet :=
  Complex.differentiable_exp.differentiableOn

/-- `Complex.log` is complex-differentiable on `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem differentiableOn_log_upperHalfPlaneSet :
    DifferentiableOn ℂ Complex.log UpperHalfPlane.upperHalfPlaneSet := by
  intro w hw
  have hw' : 0 < w.im := hw
  have hmem : w ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    exact Or.inr hw'.ne'
  exact (Complex.differentiableAt_log hmem).differentiableWithinAt

/-- The modulus of the derivative of `Complex.exp` at `z` is `Real.exp z.re`. -/
theorem norm_deriv_exp (z : ℂ) : ‖deriv Complex.exp z‖ = Real.exp z.re := by
  rw [Complex.deriv_exp, Complex.norm_exp]

end Complex
