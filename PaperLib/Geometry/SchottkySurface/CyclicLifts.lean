/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.SchottkySurface.BowenSeriesCoding

import Mathlib.Tactic.FinCases

/-!
# Circular Order Compatibility, Cyclic Lifts, and Geometric Self-Intersection Quotient

Completes Section `\label{sec:bowen-series-coding}` of `SchottkySurface.tex`: counterclockwise
cyclic order on `Circle`, Beltrami–Klein chord intersection criterion, Schottky boundary order
compatibility with the Birman–Series order
(Theorem `\label{thm:bowen-series-bijection-and-crossing}`(d)), cyclic lifts crossing the
fundamental domain, and the geometric lift-intersection quotient identity
$\#(I_\gamma / {\sim}) = i_\tau(\gamma)$
(Proposition `\label{prop:cyclic-lifts-and-quotient-count}`).

## Main declarations
* `IsCircleCCW`, `isCircleCCW_boundaryMap_iff`, `poincareGeodesic_inter_nonempty_iff`.
* `IsFin4CCW`, `IsBoundaryOrder`, `isBoundaryOrder_rotOrder`, `orderedPantsA/B`, `orderedTorusA/B`,
  `IsSchottkyPair.exists_rotOrder_eq_of_isBoundaryOrder`, `not_isBoundaryOrder_torus_of_pants`,
  `IsSchottkyPair.isCircleCCW_bowenSeriesMap_iff`,
  `IsSchottkyPair.poincareGeodesic_inter_iff_isChordLinking`.
* `cyclicLiftGeodesic`, `cyclicLiftAxes`, `cyclicLiftGeodesic_inter_fundamentalDomain_nonempty`,
  `image_cyclicLiftGeodesic_inter_fundamentalDomain_iff`, `cyclicLiftGeodesic_injective`,
  `natCard_cyclicLiftAxes`.
* `cyclicLiftIntersections`, `cyclicLiftOrbitRel`, `cyclicLiftOrbitSetoid`,
  `exists_rep_inter_fundamentalDomain`, `schottkySelfIntersection`,
  `schottkySelfIntersection_eq_wordSelfIntersection`,
  `schottkySelfIntersection_eq_curveSelfIntersection`.
-/

public section
namespace TauCeti.PoincareDisc
open _root_.Complex Metric Set SymbolicCoding
open scoped ComplexConjugate

/-! ### Section 1: Counterclockwise Cyclic Order on `Circle` and Beltrami–Klein Chords -/

/-- Positive counterclockwise cyclic order on three points `u, v, w : Circle`, defined via
twice the signed area of the Euclidean triangle `(u, v, w)` in `ℂ`. -/
def IsCircleCCW (u v w : Circle) : Prop :=
  0 < ((u : ℂ).re * (v : ℂ).im - (u : ℂ).im * (v : ℂ).re) +
      ((v : ℂ).re * (w : ℂ).im - (v : ℂ).im * (w : ℂ).re) +
      ((w : ℂ).re * (u : ℂ).im - (w : ℂ).im * (u : ℂ).re)

section CircleCCW
lemma isCircleCCW_def (u v w : Circle) :
    IsCircleCCW u v w ↔
      0 < ((u : ℂ).re * (v : ℂ).im - (u : ℂ).im * (v : ℂ).re) +
          ((v : ℂ).re * (w : ℂ).im - (v : ℂ).im * (w : ℂ).re) +
          ((w : ℂ).re * (u : ℂ).im - (w : ℂ).im * (u : ℂ).re) := Iff.rfl

private def signedArea2 (u v w : ℂ) : ℝ :=
  (u.re * v.im - u.im * v.re) + (v.re * w.im - v.im * w.re) + (w.re * u.im - w.im * u.re)

private lemma isCircleCCW_iff_signedArea2 (u v w : Circle) :
    IsCircleCCW u v w ↔ 0 < signedArea2 (u : ℂ) (v : ℂ) (w : ℂ) := Iff.rfl

private lemma signedArea2_eq_im (u v w : ℂ) : signedArea2 u v w = (conj (v - u) * (w - u)).im := by
  dsimp only [signedArea2]; simp only [mul_im, sub_re, sub_im, conj_re, conj_im]; ring

private lemma signedArea2_cyclic (u v w : ℂ) : signedArea2 u v w = signedArea2 v w u := by
  dsimp only [signedArea2]; ring

private lemma signedArea2_swap (u v w : ℂ) : signedArea2 u w v = -signedArea2 u v w := by
  dsimp only [signedArea2]; ring

private lemma circle_re_sq_add_im_sq' (u : Circle) : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  simpa [normSq_apply, sq] using
    (normSq_eq_norm_sq (u : ℂ)).trans (by rw [Circle.norm_coe]; norm_num)

private lemma signedArea2_mul_circle (r : Circle) (u v w : ℂ) :
    signedArea2 ((r : ℂ) * u) ((r : ℂ) * v) ((r : ℂ) * w) = signedArea2 u v w := by
  simp only [signedArea2, mul_re, mul_im]
  linear_combination (u.re * v.im - u.im * v.re + (v.re * w.im - v.im * w.re) +
    (w.re * u.im - w.im * u.re)) * circle_re_sq_add_im_sq' r

private lemma norm_affine_circle_sq (u v : Circle) (t : ℝ) :
    ‖((1 - t : ℝ) : ℂ) * (u : ℂ) + (t : ℂ) * (v : ℂ)‖ ^ 2 =
      1 - t * (1 - t) * ‖(v : ℂ) - (u : ℂ)‖ ^ 2 := by
  simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im,
    ofReal_re, ofReal_im]
  linear_combination ((1 - t) ^ 2 + t * (1 - t)) * circle_re_sq_add_im_sq' u +
    (t ^ 2 + t * (1 - t)) * circle_re_sq_add_im_sq' v

private lemma circle_signedArea2_ne_zero_of_pairwise_ne {u v w : Circle}
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) : signedArea2 (u : ℂ) (v : ℂ) (w : ℂ) ≠ 0 := by
  intro h0; rw [signedArea2_eq_im] at h0
  have hvu : (v : ℂ) - (u : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ huv (Subtype.ext h.symm)
  set a : ℂ := conj ((v : ℂ) - (u : ℂ))
  set t : ℝ := (a * ((w : ℂ) - (u : ℂ))).re / ‖(v : ℂ) - (u : ℂ)‖ ^ 2
  have hvu2 : ‖(v : ℂ) - (u : ℂ)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hvu)
  have hw_eq : (w : ℂ) = ((1 - t : ℝ) : ℂ) * (u : ℂ) + (t : ℂ) * (v : ℂ) := by
    have h1 : a * ((w : ℂ) - (u : ℂ)) = (((a * ((w : ℂ) - (u : ℂ))).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simpa [a] using h0)
    have hmul : a * ((v : ℂ) - (u : ℂ)) = ((‖(v : ℂ) - (u : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [a]; rw [conj_mul']; push_cast; rfl
    have h2 : a * (((1 - t : ℝ) : ℂ) * (u : ℂ) + (t : ℂ) * (v : ℂ) - (u : ℂ)) =
        (((a * ((w : ℂ) - (u : ℂ))).re : ℝ) : ℂ) := by
      rw [show ((1 - t : ℝ) : ℂ) * (u : ℂ) + (t : ℂ) * (v : ℂ) - (u : ℂ) =
          (t : ℂ) * ((v : ℂ) - (u : ℂ)) by push_cast; ring, mul_left_comm, hmul,
        show (t : ℂ) = (((a * ((w : ℂ) - (u : ℂ))).re : ℝ) : ℂ) /
          ((‖(v : ℂ) - (u : ℂ)‖ ^ 2 : ℝ) : ℂ) by dsimp [t]; push_cast; rfl,
        div_mul_cancel₀ _ (ofReal_ne_zero.mpr hvu2)]
    have ha0 : a ≠ 0 := star_ne_zero.mpr hvu
    exact mul_left_cancel₀ ha0 (by linear_combination h1 - h2)
  have hnw := norm_affine_circle_sq u v t; rw [← hw_eq, Circle.norm_coe, one_pow] at hnw
  rcases mul_eq_zero.mp ((mul_eq_zero.mp (show t * (1 - t) * ‖(v : ℂ) - (u : ℂ)‖ ^ 2 = 0 by
    linarith)).resolve_right hvu2) with ht0 | ht1
  · exact hwu (Subtype.ext (by simpa [ht0] using hw_eq))
  · exact hvw (Subtype.ext (by simpa [show t = 1 by linarith] using hw_eq)).symm

/-- Cyclic invariance of `IsCircleCCW`. -/
lemma isCircleCCW_cyclic (u v w : Circle) : IsCircleCCW u v w ↔ IsCircleCCW v w u := by
  rw [isCircleCCW_iff_signedArea2, isCircleCCW_iff_signedArea2, signedArea2_cyclic]

/-- Asymmetry of `IsCircleCCW`: swapping two points negates the orientation. -/
lemma isCircleCCW_asymm {u v w : Circle} (h : IsCircleCCW u v w) : ¬ IsCircleCCW u w v := by
  rw [isCircleCCW_iff_signedArea2, signedArea2_swap]; linarith [show 0 < signedArea2 _ _ _ from h]

lemma isCircleCCW_ne_left {u v w : Circle} (h : IsCircleCCW u v w) : u ≠ v := by
  rintro rfl; rw [isCircleCCW_iff_signedArea2, signedArea2_eq_im] at h; simp at h

lemma isCircleCCW_ne_right {u v w : Circle} (h : IsCircleCCW u v w) : v ≠ w :=
  isCircleCCW_ne_left ((isCircleCCW_cyclic u v w).mp h)

lemma isCircleCCW_ne_outer {u v w : Circle} (h : IsCircleCCW u v w) : w ≠ u :=
  isCircleCCW_ne_left ((isCircleCCW_cyclic v w u).mp ((isCircleCCW_cyclic u v w).mp h))

/-- Trichotomy of `IsCircleCCW` on pairwise distinct points of `Circle`. -/
lemma isCircleCCW_or_swap_of_pairwise_ne {u v w : Circle}
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) : IsCircleCCW u v w ∨ IsCircleCCW u w v :=
  (lt_or_gt_of_ne (circle_signedArea2_ne_zero_of_pairwise_ne huv hvw hwu)).elim
    (fun h ↦ Or.inr (by rw [isCircleCCW_iff_signedArea2, signedArea2_swap]; linarith)) Or.inl

private lemma isCircleCCW_interleave_right {x₁ y₁ x₂ y₂ : Circle}
    (ha : IsCircleCCW x₁ x₂ y₁) (hb : IsCircleCCW y₁ y₂ x₁) : IsCircleCCW x₂ y₁ y₂ := by
  let rot (z : Circle) : Circle := x₁⁻¹ * z
  have hrot (a b c : Circle) : signedArea2 (rot a : ℂ) (rot b : ℂ) (rot c : ℂ) =
      signedArea2 (a : ℂ) (b : ℂ) (c : ℂ) := by
    simpa [rot, Circle.coe_mul] using signedArea2_mul_circle x₁⁻¹ (a : ℂ) (b : ℂ) (c : ℂ)
  have hp1 : (rot x₁ : ℂ) = 1 := by dsimp only [rot]; rw [inv_mul_cancel]; rfl
  have h1re (z : Circle) (hz : z ≠ x₁) : 0 < 1 - (rot z : ℂ).re := by
    have hne : (rot z : ℂ) ≠ 1 := by rw [← hp1]; exact fun h ↦ hz (mul_left_cancel (Subtype.ext h))
    have hsq := circle_re_sq_add_im_sq' (rot z); by_contra hle; push Not at hle
    exact hne (Complex.ext (by simp only [one_re]; nlinarith [sq_nonneg (rot z : ℂ).im])
      (by simp only [one_im]; nlinarith [sq_nonneg (rot z : ℂ).im]))
  have hp2 := h1re x₂ (isCircleCCW_ne_left ha).symm
  have hq1 := h1re y₁ (isCircleCCW_ne_outer ha); have hq2 := h1re y₂ (isCircleCCW_ne_right hb)
  have ha' : 0 < signedArea2 1 (rot x₂ : ℂ) (rot y₁ : ℂ) := by rw [← hp1, hrot]; exact ha
  have hb' : 0 < signedArea2 (rot y₁ : ℂ) (rot y₂ : ℂ) 1 := by rw [← hp1, hrot]; exact hb
  dsimp only [signedArea2] at ha' hb'; simp only [one_re, one_im] at ha' hb'
  set c₁ := (rot x₂ : ℂ).im / (1 - (rot x₂ : ℂ).re)
  set c₂ := (rot y₁ : ℂ).im / (1 - (rot y₁ : ℂ).re)
  set c₃ := (rot y₂ : ℂ).im / (1 - (rot y₂ : ℂ).re)
  have hc12 : c₂ < c₁ := by rw [div_lt_div_iff₀ hq1 hp2]; linarith
  have hc23 : c₃ < c₂ := by rw [div_lt_div_iff₀ hq2 hq1]; linarith
  have hparam (z : Circle) (hz : 0 < 1 - (z : ℂ).re) :
      (z : ℂ) = ⟨(((z : ℂ).im / (1 - (z : ℂ).re)) ^ 2 - 1) /
          (((z : ℂ).im / (1 - (z : ℂ).re)) ^ 2 + 1),
        2 * ((z : ℂ).im / (1 - (z : ℂ).re)) / (((z : ℂ).im / (1 - (z : ℂ).re)) ^ 2 + 1)⟩ := by
    have hsq := circle_re_sq_add_im_sq' z
    have hc1 : ((z : ℂ).im / (1 - (z : ℂ).re)) ^ 2 + 1 = 2 / (1 - (z : ℂ).re) := by
      field_simp [hz.ne']; linear_combination hsq
    refine Complex.ext ?_ ?_ <;> rw [hc1, eq_div_iff (div_ne_zero two_ne_zero hz.ne')] <;>
      field_simp [hz.ne']; linear_combination -hsq
  have harea : signedArea2 (rot x₂ : ℂ) (rot y₁ : ℂ) (rot y₂ : ℂ) =
      4 * (c₁ - c₂) * (c₂ - c₃) * (c₁ - c₃) / ((c₁ ^ 2 + 1) * (c₂ ^ 2 + 1) * (c₃ ^ 2 + 1)) := by
    rw [hparam (rot x₂) hp2, hparam (rot y₁) hq1, hparam (rot y₂) hq2]
    dsimp only [signedArea2, c₁, c₂, c₃]; field_simp [c₁, c₂, c₃]; ring
  rw [isCircleCCW_iff_signedArea2, ← hrot x₂ y₁ y₂, harea]
  exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hc12)) (sub_pos.mpr hc23))
    (sub_pos.mpr (hc23.trans hc12))) (by positivity)

/-- Orientation-preserving Möbius boundary maps preserve `IsCircleCCW`. -/
theorem isCircleCCW_boundaryMap_iff {h : PoincareDisc ≃ᵢ PoincareDisc} (hh : IsHolomorphicAuto h)
    (u v w : Circle) :
    IsCircleCCW (boundaryMap h hh u) (boundaryMap h hh v) (boundaryMap h hh w) ↔
      IsCircleCCW u v w := by
  obtain ⟨r, c, rfl⟩ := (isHolomorphicAuto_def h).mp hh
  simp only [isCircleCCW_iff_signedArea2, coe_boundaryMap,
    moebiusExtend_unitDiscStandardAutomorphismIsometryEquiv]
  set uc : ℂ := (u : ℂ); set vc : ℂ := (v : ℂ); set xc : ℂ := (w : ℂ)
  set cc : ℂ := (c : ℂ); set wc : ℂ := (r : ℂ); set s : ℝ := 1 - ‖cc‖ ^ 2
  set du : ℂ := 1 - conj cc * uc; set dv : ℂ := 1 - conj cc * vc; set dx : ℂ := 1 - conj cc * xc
  have hdn (p : Circle) : 1 - conj cc * (p : ℂ) ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (Circle.norm_coe p).le c.norm_lt_one
  have hc1 (p : Circle) : conj (p : ℂ) * (p : ℂ) = 1 := by rw [conj_mul', Circle.norm_coe]; norm_num
  have hconj2 (z : ℂ) : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [conj_mul']; push_cast; rfl
  have hsub (p q : Circle) : moebiusFormula r c (p : ℂ) - moebiusFormula r c (q : ℂ) =
      wc * (((s : ℝ) : ℂ) * ((p : ℂ) - (q : ℂ)) /
        ((1 - conj cc * (p : ℂ)) * (1 - conj cc * (q : ℂ)))) := by
    rw [moebiusFormula_def, moebiusFormula_def, ← mul_sub,
      unitDiscMoebiusFormula_sub_unitDiscMoebiusFormula cc (hdn p) (hdn q),
      show (1 : ℂ) - conj cc * cc = ((s : ℝ) : ℂ) by rw [conj_mul']; push_cast [s]; ring]
  have hprod : conj (moebiusFormula r c vc - moebiusFormula r c uc) *
      (moebiusFormula r c xc - moebiusFormula r c uc) =
      (((s ^ 2 : ℝ) : ℂ) * (conj (vc - uc) * (xc - uc) * dv * conj dx)) /
        (((‖du‖ ^ 2 * ‖dv‖ ^ 2 * ‖dx‖ ^ 2 : ℝ) : ℂ)) := by
    have hdu : du ≠ 0 := hdn u; have hdv : dv ≠ 0 := hdn v; have hdx : dx ≠ 0 := hdn w
    rw [hsub v u, hsub w u, map_mul, map_div₀, map_mul, map_mul, conj_ofReal,
      show (((‖du‖ ^ 2 * ‖dv‖ ^ 2 * ‖dx‖ ^ 2 : ℝ) : ℂ)) =
        ((‖du‖ ^ 2 : ℝ) : ℂ) * ((‖dv‖ ^ 2 : ℝ) : ℂ) * ((‖dx‖ ^ 2 : ℝ) : ℂ) by push_cast; ring]
    calc (conj wc * (((s : ℝ) : ℂ) * conj (vc - uc) / (conj dv * conj du))) *
          (wc * (((s : ℝ) : ℂ) * (xc - uc) / (dx * du)))
        = (conj wc * wc) * ((((s : ℝ) : ℂ) * ((s : ℝ) : ℂ)) *
            (conj (vc - uc) * (xc - uc) * dv * conj dx)) /
            ((conj du * du) * (conj dv * dv) * (conj dx * dx)) := by
          field_simp [star_ne_zero.mpr hdu, star_ne_zero.mpr hdv, star_ne_zero.mpr hdx, hdu, hdv,
            hdx]
      _ = _ := by rw [hc1 r, one_mul, hconj2 du, hconj2 dv, hconj2 dx]; push_cast; ring
  have him_prod : (conj (vc - uc) * (xc - uc) * dv * conj dx).im =
      s * (conj (vc - uc) * (xc - uc)).im := by
    set A : ℂ := (1 - conj uc * vc) * (xc - uc); set t : ℂ := ((‖cc‖ ^ 2 : ℝ) : ℂ)
    set R : ℂ := 2 + (conj vc * xc + vc * conj xc) -
      (conj vc * uc + conj uc * vc) - (conj uc * xc + uc * conj xc)
    have hA_conj : conj A = conj (vc - uc) * (1 - uc * conj xc) := by
      dsimp only [A]; simp only [map_mul, map_sub, map_one, RingHomCompTriple.comp_apply,
        RingHom.id_apply]; linear_combination (conj vc - conj xc) * hc1 u
    have hreal_A : (conj cc * A + cc * conj A).im = 0 := by
      rw [← show conj (conj cc * A) = cc * conj A by simp, add_im, conj_im]; ring
    have hreal_R : R.im = 0 := by
      have h1 : conj R = R := by
        simp only [R, map_add, map_sub, map_mul, map_ofNat, RingHomCompTriple.comp_apply,
          RingHom.id_apply]; ring
      linarith [show (conj R).im = R.im from congrArg Complex.im h1, conj_im R]
    have halg : conj (vc - uc) * (xc - uc) * dv * conj dx =
        ((s : ℝ) : ℂ) * (conj (vc - uc) * (xc - uc)) - (conj cc * A + cc * conj A) + t * R := by
      have h1 : conj (vc - uc) * vc = 1 - conj uc * vc := by
        simp only [map_sub]; linear_combination hc1 v
      have h2 : (xc - uc) * conj xc = 1 - uc * conj xc := by linear_combination hc1 w
      have h3 : conj (vc - uc) * (xc - uc) + (1 - conj uc * vc) * (1 - uc * conj xc) = R := by
        simp only [R, map_sub]; linear_combination (1 + vc * conj xc) * hc1 u
      have hdvx : dv * conj dx = 1 - conj cc * vc - cc * conj xc + t * (vc * conj xc) := by
        simp only [dv, dx, map_sub, map_one, map_mul, RingHomCompTriple.comp_apply,
          RingHom.id_apply]; linear_combination (vc * conj xc) * hconj2 cc
      rw [mul_assoc (conj (vc - uc) * (xc - uc)) dv (conj dx), hdvx, hA_conj,
        show ((s : ℝ) : ℂ) = 1 - t by dsimp only [s, t]; push_cast; rfl]; dsimp only [A]
      linear_combination -(conj cc * (xc - uc)) * h1 - (cc * conj (vc - uc)) * h2 +
        t * ((xc - uc) * conj xc * h1 + (1 - conj uc * vc) * h2 + h3)
    rw [halg, add_im, sub_im, hreal_A, sub_zero,
      show (t * R).im = ‖cc‖ ^ 2 * R.im by dsimp only [t]; rw [im_ofReal_mul],
      hreal_R, mul_zero, add_zero, im_ofReal_mul]
  rw [show signedArea2 (moebiusFormula r c uc) (moebiusFormula r c vc) (moebiusFormula r c xc) =
      s ^ 3 / (‖du‖ ^ 2 * ‖dv‖ ^ 2 * ‖dx‖ ^ 2) * signedArea2 uc vc xc by
    rw [signedArea2_eq_im, signedArea2_eq_im, hprod, div_ofReal_im, im_ofReal_mul, him_prod]; ring]
  have hd (p : Circle) : 0 < ‖1 - conj cc * (p : ℂ)‖ :=
    norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one (Circle.norm_coe p).le c.norm_lt_one
  exact mul_pos_iff_of_pos_left (div_pos (pow_pos (one_sub_sq_norm_pos_of_norm_lt_one c.norm_lt_one)
    3) (mul_pos (mul_pos (sq_pos_of_pos (hd u)) (sq_pos_of_pos (hd v))) (sq_pos_of_pos (hd w))))

/-- **Beltrami–Klein chord intersection criterion**: two complete Poincaré geodesics with distinct
unordered endpoint pairs `{u₁, v₁} ≠ {u₂, v₂}` intersect in `PoincareDisc` if and only if their
ideal endpoints alternate strictly in counterclockwise order on `Circle`. -/
theorem poincareGeodesic_inter_nonempty_iff {u₁ v₁ u₂ v₂ : Circle}
    (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂)
    (hne : ¬ ((u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂))) :
    (poincareGeodesic u₁ v₁ ∩ poincareGeodesic u₂ v₂).Nonempty ↔
      (IsCircleCCW u₁ u₂ v₁ ∧ IsCircleCCW v₁ v₂ u₁) ∨
        (IsCircleCCW u₁ v₂ v₁ ∧ IsCircleCCW v₁ u₂ u₁) := by
  set d₁ := signedArea2 (u₁ : ℂ) (u₂ : ℂ) (v₁ : ℂ); set d₂ := signedArea2 (v₁ : ℂ) (v₂ : ℂ) (u₁ : ℂ)
  refine ⟨fun ⟨z, hz₁, hz₂⟩ ↦ ?_, fun halt ↦ ?_⟩
  · obtain ⟨t, -, hkt⟩ := (mem_poincareGeodesic_iff_exists_klein h1 z).mp hz₁
    obtain ⟨s, hs, hks⟩ := (mem_poincareGeodesic_iff_exists_klein h2 z).mp hz₂
    have hre := congrArg Complex.re (hkt.symm.trans hks)
    have him := congrArg Complex.im (hkt.symm.trans hks)
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero,
      add_zero] at hre him
    have hrel_s : (1 - s) * d₁ = s * d₂ := by
      dsimp only [d₁, d₂, signedArea2]
      linear_combination -((v₁ : ℂ).im - (u₁ : ℂ).im) * hre + ((v₁ : ℂ).re - (u₁ : ℂ).re) * him
    have hd_ne : d₁ ≠ 0 := fun hd1 ↦ by
      have hd2 : d₂ = 0 := by
        rw [hd1, mul_zero] at hrel_s; exact (mul_eq_zero.mp hrel_s.symm).resolve_left hs.1.ne'
      have hU2 : u₂ = u₁ ∨ u₂ = v₁ := by
        by_contra hnor; push Not at hnor
        exact circle_signedArea2_ne_zero_of_pairwise_ne hnor.1.symm hnor.2 h1.symm hd1
      have hV2 : v₂ = u₁ ∨ v₂ = v₁ := by
        by_contra hnor; push Not at hnor
        exact circle_signedArea2_ne_zero_of_pairwise_ne hnor.2.symm hnor.1 h1 hd2
      rcases hU2 with rfl | rfl <;> rcases hV2 with rfl | rfl <;>
        first | exact h2 rfl | exact hne (Or.inl ⟨rfl, rfl⟩) | exact hne (Or.inr ⟨rfl, rfl⟩)
    rcases lt_or_gt_of_ne hd_ne with hneg | hpos
    · have : d₂ < 0 := by nlinarith [hs.1, hs.2]
      refine Or.inr ⟨?_, ?_⟩ <;>
        rw [isCircleCCW_iff_signedArea2, signedArea2_swap, signedArea2_cyclic] <;>
        first | (change 0 < -d₂; linarith) | (change 0 < -d₁; linarith)
    · exact Or.inl ⟨hpos, by change 0 < d₂; nlinarith [hs.1, hs.2]⟩
  · have hsolve (x₁ y₁ x₂ y₂ : Circle) (hx₁ : x₁ ≠ y₁) (hx₂ : x₂ ≠ y₂)
        (ha : IsCircleCCW x₁ x₂ y₁) (hb : IsCircleCCW y₁ y₂ x₁) :
        (poincareGeodesic x₁ y₁ ∩ poincareGeodesic x₂ y₂).Nonempty := by
      have he1 : 0 < signedArea2 (x₂ : ℂ) (y₁ : ℂ) (y₂ : ℂ) := isCircleCCW_interleave_right ha hb
      have he2 : 0 < signedArea2 (y₂ : ℂ) (x₁ : ℂ) (x₂ : ℂ) := isCircleCCW_interleave_right hb ha
      set D := signedArea2 (x₁ : ℂ) (x₂ : ℂ) (y₁ : ℂ) + signedArea2 (y₁ : ℂ) (y₂ : ℂ) (x₁ : ℂ)
      have hD : 0 < D := add_pos ha hb
      have hsum : D = signedArea2 (x₂ : ℂ) (y₁ : ℂ) (y₂ : ℂ) +
          signedArea2 (y₂ : ℂ) (x₁ : ℂ) (x₂ : ℂ) := by dsimp only [D, signedArea2]; ring
      set s := signedArea2 (x₁ : ℂ) (x₂ : ℂ) (y₁ : ℂ) / D
      set t := signedArea2 (y₂ : ℂ) (x₁ : ℂ) (x₂ : ℂ) / D
      have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨div_pos ha hD, (div_lt_one hD).mpr (lt_add_of_pos_right _ hb)⟩
      have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨div_pos he2 hD, (div_lt_one hD).mpr (by linarith)⟩
      set k : ℂ := ((1 - t : ℝ) : ℂ) * (x₁ : ℂ) + (t : ℂ) * (y₁ : ℂ)
      have hk_lt : ‖k‖ < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one <| by
        have hpos : 0 < t * (1 - t) * ‖(y₁ : ℂ) - (x₁ : ℂ)‖ ^ 2 := mul_pos (mul_pos ht.1
          (sub_pos.mpr ht.2)) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
            (sub_ne_zero.mpr fun h ↦ hx₁ (Subtype.ext h.symm))))
        linarith [norm_affine_circle_sq x₁ y₁ t]
      have hk_eq : k = ((1 - s : ℝ) : ℂ) * (x₂ : ℂ) + (s : ℂ) * (y₂ : ℂ) := by
        have hDt : D * t = signedArea2 (y₂ : ℂ) (x₁ : ℂ) (x₂ : ℂ) := mul_div_cancel₀ _ hD.ne'
        have hDs : D * s = signedArea2 (x₁ : ℂ) (x₂ : ℂ) (y₁ : ℂ) := mul_div_cancel₀ _ hD.ne'
        refine Complex.ext ?_ ?_ <;>
          [simp only [k, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero];
           simp only [k, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]] <;>
          exact mul_left_cancel₀ hD.ne' <| by
            dsimp only [D, signedArea2] at hDt hDs ⊢
            first
              | linear_combination ((y₁ : ℂ).re - (x₁ : ℂ).re) * hDt -
                  ((y₂ : ℂ).re - (x₂ : ℂ).re) * hDs
              | linear_combination ((y₁ : ℂ).im - (x₁ : ℂ).im) * hDt -
                  ((y₂ : ℂ).im - (x₂ : ℂ).im) * hDs
      set r := Real.sqrt (1 - ‖k‖ ^ 2); have hr0 : 0 ≤ r := Real.sqrt_nonneg _
      have hr2 : r ^ 2 = 1 - ‖k‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg k])
      have hd : 0 < 1 + r := by linarith
      let z := Complex.UnitDisc.toPoincare <| Complex.UnitDisc.mk (k / ((1 + r : ℝ) : ℂ)) <| by
        rw [norm_div, norm_real, Real.norm_of_nonneg hd.le, div_lt_iff₀ hd]; linarith
      have hkz : 2 * (z.toUnitDisc : ℂ) / ((1 + ‖(z.toUnitDisc : ℂ)‖ ^ 2 : ℝ) : ℂ) = k := by
        have hdc : (1 : ℂ) + (r : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
        have hn2 : 1 + ‖k / ((1 + r : ℝ) : ℂ)‖ ^ 2 = 2 / (1 + r) := by
          rw [norm_div, norm_real, Real.norm_of_nonneg hd.le, div_pow,
            one_add_div (pow_ne_zero 2 hd.ne')]; field_simp [hd.ne']; nlinarith
        rw [show (z.toUnitDisc : ℂ) = k / ((1 + r : ℝ) : ℂ) by simp [z], hn2]; push_cast
        field_simp [hdc]
      exact ⟨z, (mem_poincareGeodesic_iff_exists_klein hx₁ z).mpr ⟨t, ht, hkz⟩,
        (mem_poincareGeodesic_iff_exists_klein hx₂ z).mpr ⟨s, hs, hkz.trans hk_eq⟩⟩
    exact halt.elim (fun ⟨h1', h2'⟩ ↦ hsolve u₁ v₁ u₂ v₂ h1 h2 h1' h2') fun ⟨h1', h2'⟩ ↦ by
      rw [poincareGeodesic_symm u₂ v₂]; exact hsolve u₁ v₁ v₂ u₂ h1 h2.symm h1' h2'
end CircleCCW

/-! ### Section 2: Schottky Boundary Order and Birman–Series Compatibility -/

/-- Counterclockwise cyclic triple relation on `Fin 4`: `(i, j, k)` appear in strict
counterclockwise order around `ℤ/4ℤ`. -/
def IsFin4CCW (i j k : Fin 4) : Prop :=
  ((j.val + 4 - i.val) % 4 < (k.val + 4 - i.val) % 4) ∧ i ≠ j ∧ j ≠ k ∧ k ≠ i

/-- A pair `(a, b)` of Poincaré isometries realizes the cyclic half-edge boundary order
`ord : Fin 2 × Bool ≃ Fin 4` when the four Ford boundary arcs `fordBoundaryArc (genEquiv a b e)`
appear in strict counterclockwise order matching `ord` on `Circle`. -/
def IsBoundaryOrder (a b : PoincareDisc ≃ᵢ PoincareDisc) (ord : Fin 2 × Bool ≃ Fin 4) : Prop :=
  ∀ {e₁ e₂ e₃ : Fin 2 × Bool}, IsFin4CCW (ord e₁) (ord e₂) (ord e₃) →
    ∀ {u₁ u₂ u₃ : Circle}, u₁ ∈ fordBoundaryArc (genEquiv a b e₁) →
      u₂ ∈ fordBoundaryArc (genEquiv a b e₂) → u₃ ∈ fordBoundaryArc (genEquiv a b e₃) →
      IsCircleCCW u₁ u₂ u₃

section BoundaryOrder
lemma isFin4CCW_def (i j k : Fin 4) :
    IsFin4CCW i j k ↔
      ((j.val + 4 - i.val) % 4 < (k.val + 4 - i.val) % 4) ∧ i ≠ j ∧ j ≠ k ∧ k ≠ i := Iff.rfl

instance (i j k : Fin 4) : Decidable (IsFin4CCW i j k) :=
  inferInstanceAs (Decidable
    (((j.val + 4 - i.val) % 4 < (k.val + 4 - i.val) % 4) ∧ i ≠ j ∧ j ≠ k ∧ k ≠ i))

lemma isBoundaryOrder_def (a b : PoincareDisc ≃ᵢ PoincareDisc) (ord : Fin 2 × Bool ≃ Fin 4) :
    IsBoundaryOrder a b ord ↔
      ∀ {e₁ e₂ e₃ : Fin 2 × Bool}, IsFin4CCW (ord e₁) (ord e₂) (ord e₃) →
        ∀ {u₁ u₂ u₃ : Circle}, u₁ ∈ fordBoundaryArc (genEquiv a b e₁) →
          u₂ ∈ fordBoundaryArc (genEquiv a b e₂) → u₃ ∈ fordBoundaryArc (genEquiv a b e₃) →
          IsCircleCCW u₁ u₂ u₃ := Iff.rfl

private lemma isFin4CCW_cyclic (i j k : Fin 4) : IsFin4CCW i j k ↔ IsFin4CCW j k i := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

private lemma isFin4CCW_iff_cyclicRank_lt (ord : Fin 2 × Bool ≃ Fin 4) {c e₁ e₂ : Fin 2 × Bool}
    (h1 : e₁ ≠ c) (h2 : e₂ ≠ c) :
    IsFin4CCW (ord e₁) (ord e₂) (ord c) ↔ cyclicRank ord c e₁ < cyclicRank ord c e₂ := by
  rw [isFin4CCW_cyclic, isFin4CCW_cyclic, isFin4CCW_def, cyclicRank_def, cyclicRank_def]
  exact ⟨(·.1), fun hlt ↦ ⟨hlt, ord.injective.ne h1.symm, fun h ↦ lt_irrefl _ (h ▸ hlt),
    ord.injective.ne h2⟩⟩

lemma isBoundaryOrder_rotOrder {a b : PoincareDisc ≃ᵢ PoincareDisc} {ord : Fin 2 × Bool ≃ Fin 4}
    (hord : IsBoundaryOrder a b ord) (c : Fin 4) : IsBoundaryOrder a b (rotOrder c ord) := by
  intro _ _ _ hccw _ _ _ hu₁ hu₂ hu₃
  exact hord ((show ∀ x y z d : Fin 4, IsFin4CCW (x + d) (y + d) (z + d) → IsFin4CCW x y z by
    decide) _ _ _ c hccw) hu₁ hu₂ hu₃

private noncomputable def ccwCardinal : Fin 4 → Circle
  | 0 => 1
  | 1 => ⟨I, mem_sphere_zero_iff_norm.mpr norm_I⟩
  | 2 => ⟨-1, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, norm_one])⟩
  | 3 => ⟨-I, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, norm_I])⟩

private lemma isCircleCCW_of_ccwCardinal_shift (d : Fin 4) {x y z : Circle}
    (hx : (4 / 5 : ℝ) ≤ (conj (ccwCardinal d : ℂ) * (x : ℂ)).re)
    (hy : (4 / 5 : ℝ) ≤ (conj (ccwCardinal (d + 1) : ℂ) * (y : ℂ)).re)
    (hz : (4 / 5 : ℝ) ≤ (conj (ccwCardinal (d + 2) : ℂ) * (z : ℂ)).re) : IsCircleCCW x y z := by
  let r : Circle := (ccwCardinal d)⁻¹
  have hmul (m : Fin 4) : (r : ℂ) * (ccwCardinal (d + m) : ℂ) = (ccwCardinal m : ℂ) := by
    rw [show (r : ℂ) = conj (ccwCardinal d : ℂ) from Circle.coe_inv_eq_conj _]
    fin_cases d <;> fin_cases m <;> simp [ccwCardinal]
  have hre (m : Fin 4) (p : Circle) :
      (conj (ccwCardinal m : ℂ) * ((r * p : Circle) : ℂ)).re =
        (conj (ccwCardinal (d + m) : ℂ) * (p : ℂ)).re := by
    have hr1 : conj (r : ℂ) * (r : ℂ) = 1 := by rw [conj_mul', Circle.norm_coe]; norm_num
    have h1 : conj (ccwCardinal m : ℂ) * ((r : ℂ) * (p : ℂ)) =
        conj (ccwCardinal (d + m) : ℂ) * (p : ℂ) := by
      rw [← hmul m, map_mul]; linear_combination (conj (ccwCardinal (d + m) : ℂ) * (p : ℂ)) * hr1
    simpa [Circle.coe_mul] using congrArg Complex.re h1
  set u : Circle := r * x; set v : Circle := r * y; set w : Circle := r * z
  have hu : (4 / 5 : ℝ) ≤ (u : ℂ).re := by
    have h0 := hre 0 x; rw [add_zero] at h0; rw [← h0] at hx; simpa [ccwCardinal, u] using hx
  have hv : (4 / 5 : ℝ) ≤ (v : ℂ).im := by rw [← hre 1 y] at hy; simpa [ccwCardinal, v] using hy
  have hw : (w : ℂ).re ≤ -(4 / 5 : ℝ) := by
    rw [← hre 2 z] at hz
    simp only [ccwCardinal, map_neg, map_one, neg_mul, one_mul, neg_re] at hz; linarith
  have hu2 := circle_re_sq_add_im_sq' u; have hv2 := circle_re_sq_add_im_sq' v
  have hw2 := circle_re_sq_add_im_sq' w
  have huim : (u : ℂ).im ≤ 3 / 5 := by nlinarith
  have hwim : (w : ℂ).im ≤ 3 / 5 := by nlinarith
  have hvre_lo : -(3 / 5 : ℝ) ≤ (v : ℂ).re := by nlinarith
  have hvre_hi : (v : ℂ).re ≤ 3 / 5 := by nlinarith
  rw [isCircleCCW_iff_signedArea2, ← signedArea2_mul_circle r]
  simpa [u, v, w, Circle.coe_mul] using show 0 < signedArea2 (u : ℂ) (v : ℂ) (w : ℂ) by
    rw [show signedArea2 (u : ℂ) (v : ℂ) (w : ℂ) = (v : ℂ).im * ((u : ℂ).re - (w : ℂ).re) -
      (u : ℂ).im * ((v : ℂ).re - (w : ℂ).re) - (w : ℂ).im * ((u : ℂ).re - (v : ℂ).re) by
        dsimp only [signedArea2]; ring]; nlinarith

private lemma norm_four_fifths_ccwCardinal_eq (k : Fin 4) :
    ‖(4 / 5 : ℂ) * (ccwCardinal k : ℂ)‖ = 4 / 5 := by
  rw [norm_mul, Circle.norm_coe, mul_one]; norm_num

private lemma isBoundaryOrder_of_ccwCardinal {a b : PoincareDisc ≃ᵢ PoincareDisc}
    (ord : Fin 2 × Bool ≃ Fin 4) (hcoe : ∀ e, ((genEquiv a b e origin).toUnitDisc : ℂ) =
      (4 / 5 : ℂ) * (ccwCardinal (ord e) : ℂ)) : IsBoundaryOrder a b ord := by
  have hre (e : Fin 2 × Bool) {u : Circle} (hu : u ∈ fordBoundaryArc (genEquiv a b e)) :
      (4 / 5 : ℝ) ≤ (conj (ccwCardinal (ord e) : ℂ) * (u : ℂ)).re := by
    have hh : genEquiv a b e origin ≠ origin := by
      rw [origin_ne_iff_coe_ne_zero, hcoe e]; exact mul_ne_zero (by norm_num) (Circle.coe_ne_zero _)
    have h1 := (mem_fordClosedDisk_iff_norm_one_sub hh (u : ℂ)).mp (mem_fordBoundaryArc.mp hu)
    rw [hcoe e, norm_four_fifths_ccwCardinal_eq] at h1
    have hsq : ‖(1 : ℂ) - conj ((4 / 5 : ℂ) * (ccwCardinal (ord e) : ℂ)) * (u : ℂ)‖ ^ 2 ≤
        1 - (4 / 5 : ℝ) ^ 2 := by
      have hle := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr h1
      rwa [Real.sq_sqrt (by norm_num)] at hle
    have hexp : ‖(1 : ℂ) - conj ((4 / 5 : ℂ) * (ccwCardinal (ord e) : ℂ)) * (u : ℂ)‖ ^ 2 =
        1 + (4 / 5 : ℝ) ^ 2 -
          2 * ((4 / 5 : ℝ) * (conj (ccwCardinal (ord e) : ℂ) * (u : ℂ)).re) := by
      rw [map_mul, show conj (4 / 5 : ℂ) = ((4 / 5 : ℝ) : ℂ) by
        rw [show (4 / 5 : ℂ) = ((4 / 5 : ℝ) : ℂ) by norm_num, conj_ofReal], mul_assoc]
      set z : ℂ := conj (ccwCardinal (ord e) : ℂ) * (u : ℂ)
      have hz : z.re ^ 2 + z.im ^ 2 = 1 := by
        simpa [normSq_apply, sq, z, Circle.norm_coe] using normSq_eq_norm_sq z
      simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, one_re, one_im, mul_re, mul_im,
        ofReal_re, ofReal_im]; linear_combination (16 / 25 : ℝ) * hz
    linarith
  intro e₁ e₂ e₃ hccw u₁ u₂ u₃ hu₁ hu₂ hu₃
  have h1 := hre e₁ hu₁; have h2 := hre e₂ hu₂; have h3 := hre e₃ hu₃
  rcases (show ∀ x y z : Fin 4, IsFin4CCW x y z → (∃ d : Fin 4, x = d ∧ y = d + 1 ∧ z = d + 2) ∨
      (∃ d : Fin 4, y = d ∧ z = d + 1 ∧ x = d + 2) ∨
      (∃ d : Fin 4, z = d ∧ x = d + 1 ∧ y = d + 2) by decide) _ _ _ hccw with
    ⟨d, hi, hj, hk⟩ | ⟨d, hj, hk, hi⟩ | ⟨d, hk, hi, hj⟩
  · exact isCircleCCW_of_ccwCardinal_shift d (hi ▸ h1) (hj ▸ h2) (hk ▸ h3)
  · exact (isCircleCCW_cyclic _ _ _).mpr
      (isCircleCCW_of_ccwCardinal_shift d (hj ▸ h2) (hk ▸ h3) (hi ▸ h1))
  · exact (isCircleCCW_cyclic _ _ _).mpr ((isCircleCCW_cyclic _ _ _).mpr
      (isCircleCCW_of_ccwCardinal_shift d (hk ▸ h3) (hi ▸ h1) (hj ▸ h2)))

private lemma isSchottkyPair_of_ccwCardinal {a b : PoincareDisc ≃ᵢ PoincareDisc}
    (ha : IsHolomorphicAuto a) (hb : IsHolomorphicAuto b) (ord : Fin 2 × Bool ≃ Fin 4)
    (hcoe : ∀ e, ((genEquiv a b e origin).toUnitDisc : ℂ) =
      (4 / 5 : ℂ) * (ccwCardinal (ord e) : ℂ)) : IsSchottkyPair a b := by
  have hne0 (e : Fin 2 × Bool) : genEquiv a b e origin ≠ origin := by
    rw [origin_ne_iff_coe_ne_zero, hcoe e]; exact mul_ne_zero (by norm_num) (Circle.coe_ne_zero _)
  have hfd (e : Fin 2 × Bool) : fordClosedDisk (genEquiv a b e) =
      closedBall ((5 / 4 : ℂ) * (ccwCardinal (ord e) : ℂ)) (3 / 4) := by
    rw [fordClosedDisk_def, fordCenter_def, fordRadius_def, hcoe e,
      norm_four_fifths_ccwCardinal_eq]; congr 1
    · rw [show (((4 / 5 : ℝ) ^ 2 : ℝ) : ℂ) = (16 / 25 : ℂ) by push_cast; norm_num]; ring
    · rw [show 1 - (4 / 5 : ℝ) ^ 2 = (3 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
  rw [isSchottkyPair_def]
  refine ⟨ha, hb, by simpa using hne0 (0, true), by simpa using hne0 (1, true),
    fun e₁ e₂ hne ↦ Disjoint.mono inter_subset_left inter_subset_left ?_⟩
  rw [hfd e₁, hfd e₂, disjoint_left]; intro z hz₁ hz₂
  have hnsq : normSq ((5 / 4 : ℂ) * (ccwCardinal (ord e₁) : ℂ) -
      (5 / 4 : ℂ) * (ccwCardinal (ord e₂) : ℂ)) ≤ 9 / 4 := by
    have hle : dist ((5 / 4 : ℂ) * (ccwCardinal (ord e₁) : ℂ))
        ((5 / 4 : ℂ) * (ccwCardinal (ord e₂) : ℂ)) ≤ 3 / 2 := by
      have := dist_triangle ((5 / 4 : ℂ) * (ccwCardinal (ord e₁) : ℂ)) z
        ((5 / 4 : ℂ) * (ccwCardinal (ord e₂) : ℂ))
      rw [dist_comm _ z] at this; linarith [mem_closedBall.mp hz₁, mem_closedBall.mp hz₂]
    rw [normSq_eq_norm_sq, ← dist_eq_norm]
    linarith [(sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)).mpr hle]
  have hne' : ord e₁ ≠ ord e₂ := ord.injective.ne hne
  generalize ord e₁ = i at hne' hnsq; generalize ord e₂ = j at hne' hnsq
  fin_cases i <;> fin_cases j <;>
    first | exact hne' rfl | (simp [ccwCardinal, normSq_apply, mul_re, mul_im] at hnsq
                              norm_num at hnsq)

private noncomputable def stdGen (r : Circle) (k : Fin 4) : PoincareDisc ≃ᵢ PoincareDisc :=
  unitDiscStandardAutomorphismIsometryEquiv r (Complex.UnitDisc.mk
    ((4 / 5 : ℂ) * (ccwCardinal k : ℂ)) (by rw [norm_four_fifths_ccwCardinal_eq]; norm_num))

private lemma stdGen_symm_origin (r : Circle) (k : Fin 4) :
    (((stdGen r k).symm origin).toUnitDisc : ℂ) = (4 / 5 : ℂ) * (ccwCardinal k : ℂ) := by
  simp [stdGen]

private lemma stdGen_origin (r : Circle) (k : Fin 4) :
    ((stdGen r k origin).toUnitDisc : ℂ) = (r : ℂ) * -((4 / 5 : ℂ) * (ccwCardinal k : ℂ)) := by
  simp [stdGen]

/-- Concrete generator `a` for a pair-of-pants Schottky pair realizing `pantsOrder`. -/
noncomputable def orderedPantsA : PoincareDisc ≃ᵢ PoincareDisc := stdGen (ccwCardinal 3) 3

/-- Concrete generator `b` for a pair-of-pants Schottky pair realizing `pantsOrder`. -/
noncomputable def orderedPantsB : PoincareDisc ≃ᵢ PoincareDisc := stdGen (ccwCardinal 3) 1

private lemma orderedPants_coe : ∀ e : Fin 2 × Bool,
    ((genEquiv orderedPantsA orderedPantsB e origin).toUnitDisc : ℂ) =
      (4 / 5 : ℂ) * (ccwCardinal (pantsOrder e) : ℂ)
  | (⟨0, _⟩, false) => by simpa [show ((⟨0, by decide⟩ : Fin 2), false) = (0, false) from rfl,
      pantsOrder, orderedPantsA] using stdGen_symm_origin (ccwCardinal 3) 3
  | (⟨0, _⟩, true) => by
    rw [show ((⟨0, by decide⟩ : Fin 2), true) = (0, true) from rfl, genEquiv_zero_true,
      orderedPantsA, stdGen_origin, show pantsOrder (0, true) = 0 from rfl]
    simp only [ccwCardinal, Circle.coe_one]; linear_combination -(4 / 5 : ℂ) * I_sq
  | (⟨1, _⟩, false) => by simpa [show ((⟨1, by decide⟩ : Fin 2), false) = (1, false) from rfl,
      pantsOrder, orderedPantsB] using stdGen_symm_origin (ccwCardinal 3) 1
  | (⟨1, _⟩, true) => by
    rw [show ((⟨1, by decide⟩ : Fin 2), true) = (1, true) from rfl, genEquiv_one_true,
      orderedPantsB, stdGen_origin, show pantsOrder (1, true) = 2 from rfl]
    simp only [ccwCardinal]; linear_combination (4 / 5 : ℂ) * I_sq

/-- `(orderedPantsA, orderedPantsB)` is a rank-2 Schottky pair. -/
theorem isSchottkyPair_orderedPants : IsSchottkyPair orderedPantsA orderedPantsB :=
  isSchottkyPair_of_ccwCardinal ((isHolomorphicAuto_def _).mpr ⟨ccwCardinal 3, _, rfl⟩)
    ((isHolomorphicAuto_def _).mpr ⟨ccwCardinal 3, _, rfl⟩) pantsOrder orderedPants_coe

/-- Concrete pants boundary-order witness: `(orderedPantsA, orderedPantsB)` realizes
`pantsOrder`. -/
theorem isBoundaryOrder_orderedPants : IsBoundaryOrder orderedPantsA orderedPantsB pantsOrder :=
  isBoundaryOrder_of_ccwCardinal pantsOrder orderedPants_coe

/-- Concrete generator `a` for a punctured-torus Schottky pair realizing `torusOrder`. -/
noncomputable def orderedTorusA : PoincareDisc ≃ᵢ PoincareDisc := stdGen 1 2

/-- Concrete generator `b` for a punctured-torus Schottky pair realizing `torusOrder`. -/
noncomputable def orderedTorusB : PoincareDisc ≃ᵢ PoincareDisc := stdGen 1 1

private lemma orderedTorus_coe : ∀ e : Fin 2 × Bool,
    ((genEquiv orderedTorusA orderedTorusB e origin).toUnitDisc : ℂ) =
      (4 / 5 : ℂ) * (ccwCardinal (torusOrder e) : ℂ)
  | (⟨0, _⟩, false) => by simpa [show ((⟨0, by decide⟩ : Fin 2), false) = (0, false) from rfl,
      torusOrder, orderedTorusA] using stdGen_symm_origin 1 2
  | (⟨0, _⟩, true) => by
    rw [show ((⟨0, by decide⟩ : Fin 2), true) = (0, true) from rfl, genEquiv_zero_true,
      orderedTorusA, stdGen_origin, show torusOrder (0, true) = 0 from rfl]; simp [ccwCardinal]
  | (⟨1, _⟩, false) => by simpa [show ((⟨1, by decide⟩ : Fin 2), false) = (1, false) from rfl,
      torusOrder, orderedTorusB] using stdGen_symm_origin 1 1
  | (⟨1, _⟩, true) => by
    rw [show ((⟨1, by decide⟩ : Fin 2), true) = (1, true) from rfl, genEquiv_one_true,
      orderedTorusB, stdGen_origin, show torusOrder (1, true) = 3 from rfl]; simp [ccwCardinal]

/-- `(orderedTorusA, orderedTorusB)` is a rank-2 Schottky pair. -/
theorem isSchottkyPair_orderedTorus : IsSchottkyPair orderedTorusA orderedTorusB :=
  isSchottkyPair_of_ccwCardinal ((isHolomorphicAuto_def _).mpr ⟨1, _, rfl⟩)
    ((isHolomorphicAuto_def _).mpr ⟨1, _, rfl⟩) torusOrder orderedTorus_coe

/-- Concrete punctured-torus boundary-order witness: `(orderedTorusA, orderedTorusB)` realizes
`torusOrder`. -/
theorem isBoundaryOrder_orderedTorus : IsBoundaryOrder orderedTorusA orderedTorusB torusOrder :=
  isBoundaryOrder_of_ccwCardinal torusOrder orderedTorus_coe

/-- Uniqueness of the cyclic boundary order of a rank-2 Schottky pair up to rotation in `Fin 4`. -/
theorem IsSchottkyPair.exists_rotOrder_eq_of_isBoundaryOrder {a b : PoincareDisc ≃ᵢ PoincareDisc}
    (h : IsSchottkyPair a b) {ord₁ ord₂ : Fin 2 × Bool ≃ Fin 4}
    (h1 : IsBoundaryOrder a b ord₁) (h2 : IsBoundaryOrder a b ord₂) :
    ∃ c : Fin 4, ord₂ = rotOrder c ord₁ := by
  let cw (e : Fin 2 × Bool) : InfiniteReducedWord (Fin 2) :=
    ⟨fun _ ↦ e, fun _ ↦ (FreeGroup.SignedGen.bar_ne_self e).symm⟩
  have hmem (e : Fin 2 × Bool) := h.bowenSeriesMap_mem_fordBoundaryArc (cw e)
  have hiff (e₁ e₂ e₃ : Fin 2 × Bool) (hc₁ : IsFin4CCW (ord₁ e₁) (ord₁ e₂) (ord₁ e₃)) :
      IsFin4CCW (ord₂ e₁) (ord₂ e₂) (ord₂ e₃) :=
    (show ∀ x y z : Fin 4, x ≠ y → y ≠ z → z ≠ x → IsFin4CCW x y z ∨ IsFin4CCW x z y by decide)
      _ _ _ (fun h ↦ hc₁.2.1 (congrArg ord₁ (ord₂.injective h)))
      (fun h ↦ hc₁.2.2.1 (congrArg ord₁ (ord₂.injective h)))
      (fun h ↦ hc₁.2.2.2 (congrArg ord₁ (ord₂.injective h))) |>.resolve_right fun hrev ↦
        isCircleCCW_asymm (h1 hc₁ (hmem e₁) (hmem e₂) (hmem e₃))
          (h2 hrev (hmem e₁) (hmem e₃) (hmem e₂))
  let σ : Fin 4 ≃ Fin 4 := ord₁.symm.trans ord₂
  have hσ (x y z : Fin 4) (hxyz : IsFin4CCW x y z) : IsFin4CCW (σ x) (σ y) (σ z) := by
    simpa [σ] using hiff (ord₁.symm x) (ord₁.symm y) (ord₁.symm z) (by simpa using hxyz)
  obtain ⟨h1', h2', h3'⟩ := (show ∀ a₀ a₁ a₂ a₃ : Fin 4, IsFin4CCW a₀ a₁ a₂ → IsFin4CCW a₁ a₂ a₃ →
      IsFin4CCW a₂ a₃ a₀ → a₁ = 1 + a₀ ∧ a₂ = 2 + a₀ ∧ a₃ = 3 + a₀ by decide)
    (σ 0) (σ 1) (σ 2) (σ 3) (hσ 0 1 2 (by decide)) (hσ 1 2 3 (by decide)) (hσ 2 3 0 (by decide))
  refine ⟨σ 0, Equiv.ext fun e ↦ ?_⟩
  rw [← show σ (ord₁ e) = ord₂ e by simp [σ], rotOrder_apply]
  generalize ord₁ e = x; fin_cases x <;> simp [h1', h2', h3']

/-- Separation witness: no rank-2 Schottky pair can satisfy both `pantsOrder` and `torusOrder`. -/
theorem not_isBoundaryOrder_torus_of_pants {a b : PoincareDisc ≃ᵢ PoincareDisc}
    (h : IsSchottkyPair a b) (hp : IsBoundaryOrder a b pantsOrder) :
    ¬ IsBoundaryOrder a b torusOrder := by
  intro ht; obtain ⟨c, hc⟩ := h.exists_rotOrder_eq_of_isBoundaryOrder hp ht
  have h0 := congrArg (fun f : Fin 2 × Bool ≃ Fin 4 ↦ f (0, true)) hc
  have h1 := congrArg (fun f : Fin 2 × Bool ≃ Fin 4 ↦ f (0, false)) hc
  rw [rotOrder_apply, show torusOrder (0, true) = 0 from rfl,
    show pantsOrder (0, true) = 0 from rfl] at h0
  rw [rotOrder_apply, show torusOrder (0, false) = 2 from rfl,
    show pantsOrder (0, false) = 3 from rfl] at h1; fin_cases c <;> simp at h0 h1

/-! ### Birman–Series Circular Order Compatibility -/

private def tailRay (w : InfiniteReducedWord (Fin 2)) : InfiniteReducedWord (Fin 2) :=
  ⟨fun n ↦ w (n + 1), fun n ↦ w.reduced (n + 1)⟩

private lemma tailRay_zero_ne {e : Fin 2 × Bool} {w : InfiniteReducedWord (Fin 2)} (hw : w 0 = e) :
    tailRay w 0 ≠ FreeGroup.SignedGen.bar e := hw ▸ w.reduced 0

private lemma consWord_tailRay_eq {e : Fin 2 × Bool} {w : InfiniteReducedWord (Fin 2)}
    (hw : w 0 = e) : consWord e (tailRay w) (tailRay_zero_ne hw) = w :=
  InfiniteReducedWord.ext fun | 0 => hw.symm | _ + 1 => rfl

private lemma bowenSeriesMap_eq_cons_tail {a b : PoincareDisc ≃ᵢ PoincareDisc}
    (h : IsSchottkyPair a b) {e : Fin 2 × Bool} {w : InfiniteReducedWord (Fin 2)} (hw : w 0 = e) :
    h.bowenSeriesMap w = boundaryMap (genEquiv a b e) (h.isHolomorphicAuto_genEquiv e)
      (h.bowenSeriesMap (tailRay w)) := by
  have hcw := h.bowenSeriesMap_consWord e (tailRay w) (tailRay_zero_ne hw)
  rwa [consWord_tailRay_eq hw] at hcw

private lemma isCircleCCW_bowenSeriesMap_anchor_iff {a b : PoincareDisc ≃ᵢ PoincareDisc}
    (h : IsSchottkyPair a b) {ord : Fin 2 × Bool ≃ Fin 4} (hord : IsBoundaryOrder a b ord) :
    ∀ (n : ℕ) (x y : InfiniteReducedWord (Fin 2)) (c : Fin 2 × Bool) (ζ : Circle),
      ζ ∈ fordBoundaryArc (genEquiv a b c) → x 0 ≠ c → y 0 ≠ c → x n ≠ y n →
      (IsCircleCCW (h.bowenSeriesMap x) (h.bowenSeriesMap y) ζ ↔ birmanSeriesLt ord c x y)
  | 0, x, y, c, ζ, hζ, hx, hy, hxy => by
    have hlt_iff : birmanSeriesLt ord c x y ↔ cyclicRank ord c (x 0) < cyclicRank ord c (y 0) := by
      rw [birmanSeriesLt_iff]
      exact ⟨fun h ↦ h.elim (·.2) (fun ⟨_, hk, heq, _⟩ ↦ (hxy (heq 0 hk)).elim),
        fun hlt ↦ Or.inl ⟨hxy, hlt⟩⟩
    rw [hlt_iff, ← isFin4CCW_iff_cyclicRank_lt ord hx hy]
    refine ⟨fun hccw ↦ ?_, fun h4 ↦ hord h4 (h.bowenSeriesMap_mem_fordBoundaryArc x)
      (h.bowenSeriesMap_mem_fordBoundaryArc y) hζ⟩
    exact ((show ∀ i j k : Fin 4, i ≠ j → j ≠ k → k ≠ i → IsFin4CCW i j k ∨ IsFin4CCW i k j by
      decide) _ _ _ (ord.injective.ne hxy) (ord.injective.ne hy)
      (ord.injective.ne hx.symm)).resolve_right fun hrev ↦ isCircleCCW_asymm hccw
        (hord hrev (h.bowenSeriesMap_mem_fordBoundaryArc x) hζ
          (h.bowenSeriesMap_mem_fordBoundaryArc y))
  | n + 1, x, y, c, ζ, hζ, hx, hy, hxy => by
    by_cases h0 : x 0 = y 0
    · set e := x 0; have hx0 : x 0 = e := rfl; have hy0 : y 0 = e := h0.symm
      set ζ' := boundaryMap (genEquiv a b e).symm (h.isHolomorphicAuto_genEquiv e).symm ζ
      have hζ' : ζ' ∈ fordBoundaryArc (genEquiv a b (FreeGroup.SignedGen.bar e)) := by
        rw [mem_fordBoundaryArc, genEquiv_bar, coe_boundaryMap]
        refine (moebiusExtend_mem_fordClosedDisk (h.isHolomorphicAuto_genEquiv e).symm
          ((symm_origin_ne_iff _).mpr (h.genEquiv_origin_ne e)) (by simp [Circle.norm_coe]) ?_).1
        rw [IsometryEquiv.symm_symm]; intro hball
        exact disjoint_left.mp (h.disjoint_fordClosedDisk hx)
          ⟨mem_fordClosedDisk.mpr (ball_subset_closedBall hball), by simp [Circle.norm_coe]⟩
          ⟨mem_fordBoundaryArc.mp hζ, by simp [Circle.norm_coe]⟩
      rw [bowenSeriesMap_eq_cons_tail h hx0, bowenSeriesMap_eq_cons_tail h hy0,
        show ζ = boundaryMap (genEquiv a b e) (h.isHolomorphicAuto_genEquiv e) ζ' by
          dsimp only [ζ']; rw [← boundaryMap_symm (h.isHolomorphicAuto_genEquiv e)]
          exact ((boundaryMap _ _).apply_symm_apply ζ).symm,
        isCircleCCW_boundaryMap_iff, isCircleCCW_bowenSeriesMap_anchor_iff h hord n (tailRay x)
          (tailRay y) (FreeGroup.SignedGen.bar e) ζ' hζ' (tailRay_zero_ne hx0)
          (tailRay_zero_ne hy0) hxy]
      have hbc := (birmanSeriesLt_consWord ord c e (tailRay_zero_ne hx0) (tailRay_zero_ne hy0)).symm
      rwa [consWord_tailRay_eq hx0, consWord_tailRay_eq hy0] at hbc
    · exact isCircleCCW_bowenSeriesMap_anchor_iff h hord 0 x y c ζ hζ hx hy h0

private lemma isCircleCCW_bowenSeriesMap_of_distinct_third {a b : PoincareDisc ≃ᵢ PoincareDisc}
    (h : IsSchottkyPair a b) {ord : Fin 2 × Bool ≃ Fin 4} (hord : IsBoundaryOrder a b ord)
    {p q r : InfiniteReducedWord (Fin 2)} (hpq : p ≠ q) (hpr : p 0 ≠ r 0) (hqr : q 0 ≠ r 0) :
    IsCircleCCW (h.bowenSeriesMap p) (h.bowenSeriesMap q) (h.bowenSeriesMap r) ↔
      IsCyclicThreeLt ord p q r := by
  obtain ⟨j, hj⟩ : ∃ j, p j ≠ q j := by
    by_contra hall; push Not at hall; exact hpq (InfiniteReducedWord.ext hall)
  rw [isCircleCCW_bowenSeriesMap_anchor_iff h hord j p q (r 0) (h.bowenSeriesMap r)
    (h.bowenSeriesMap_mem_fordBoundaryArc r) hpr hqr hj, isCyclicThreeLt_indep_base ord (r 0)]
  have hrp : birmanSeriesLt ord (r 0) r p := (birmanSeriesLt_iff ord (r 0) r p).mpr <|
    Or.inl ⟨hpr.symm, by rw [cyclicRank_self]; exact cyclicRank_pos_of_ne ord hpr⟩
  have hrq : birmanSeriesLt ord (r 0) r q := (birmanSeriesLt_iff ord (r 0) r q).mpr <|
    Or.inl ⟨hqr.symm, by rw [cyclicRank_self]; exact cyclicRank_pos_of_ne ord hqr⟩
  have hasym : ∀ a' b', birmanSeriesLt ord (r 0) a' b' → ¬ birmanSeriesLt ord (r 0) b' a' :=
    fun _ _ ↦ birmanSeriesLt_asymm ord
  grind

/-- **Birman–Series circular order compatibility**: for a rank-2 Schottky pair realizing boundary
order `ord`, the Bowen–Series boundary map `h.bowenSeriesMap` preserves strict counterclockwise
cyclic triple order. -/
theorem IsSchottkyPair.isCircleCCW_bowenSeriesMap_iff {a b : PoincareDisc ≃ᵢ PoincareDisc}
    (h : IsSchottkyPair a b) {ord : Fin 2 × Bool ≃ Fin 4} (hord : IsBoundaryOrder a b ord)
    (x y z : InfiniteReducedWord (Fin 2)) :
    IsCircleCCW (h.bowenSeriesMap x) (h.bowenSeriesMap y) (h.bowenSeriesMap z) ↔
      IsCyclicThreeLt ord x y z := by
  by_cases hxy : x = y
  · subst hxy
    exact ⟨(isCircleCCW_ne_left · rfl |>.elim), (isCyclicThreeLt_ne_left ord · rfl |>.elim)⟩
  by_cases hyz : y = z
  · subst hyz
    exact ⟨(isCircleCCW_ne_right · rfl |>.elim),
      fun c ↦ (isCyclicThreeLt_ne_left ord ((isCyclicThreeLt_cyclic ord _ _ _).mp c) rfl).elim⟩
  by_cases hzx : z = x
  · subst hzx
    exact ⟨(isCircleCCW_ne_outer · rfl |>.elim),
      fun c ↦ (isCyclicThreeLt_ne_left ord ((isCyclicThreeLt_cyclic ord _ _ _).mp
        ((isCyclicThreeLt_cyclic ord _ _ _).mp c)) rfl).elim⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, x n ≠ y n := by
    by_contra hall; push Not at hall; exact hxy (InfiniteReducedWord.ext hall)
  have hnotall {u v w : InfiniteReducedWord (Fin 2)} (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u)
      (h0 : ¬ (u 0 = v 0 ∧ v 0 = w 0)) :
      IsCircleCCW (h.bowenSeriesMap u) (h.bowenSeriesMap v) (h.bowenSeriesMap w) ↔
        IsCyclicThreeLt ord u v w := by
    by_cases huv0 : u 0 = v 0
    · exact isCircleCCW_bowenSeriesMap_of_distinct_third h hord huv (huv0 ▸ fun h' ↦ h0 ⟨huv0, h'⟩)
        (fun h' ↦ h0 ⟨huv0, h'⟩)
    · by_cases hwu0 : w 0 = u 0
      · rw [isCircleCCW_cyclic, isCircleCCW_cyclic, isCyclicThreeLt_cyclic, isCyclicThreeLt_cyclic]
        exact isCircleCCW_bowenSeriesMap_of_distinct_third h hord hwu (hwu0 ▸ huv0) huv0
      · by_cases hwv0 : w 0 = v 0
        · rw [isCircleCCW_cyclic, isCyclicThreeLt_cyclic]
          exact isCircleCCW_bowenSeriesMap_of_distinct_third h hord hvw (Ne.symm huv0)
            (hwv0 ▸ Ne.symm huv0)
        · exact isCircleCCW_bowenSeriesMap_of_distinct_third h hord huv (Ne.symm hwu0)
            (Ne.symm hwv0)
  suffices hstep : ∀ (m : ℕ) (u v w : InfiniteReducedWord (Fin 2)), u ≠ v → v ≠ w → w ≠ u →
      u m ≠ v m → (IsCircleCCW (h.bowenSeriesMap u) (h.bowenSeriesMap v) (h.bowenSeriesMap w) ↔
        IsCyclicThreeLt ord u v w) from hstep n x y z hxy hyz hzx hn
  intro m; induction m with
  | zero => exact fun _ _ _ huv hvw hwu h0 ↦ hnotall huv hvw hwu (fun h' ↦ h0 h'.1)
  | succ k ih =>
    intro u v w huv hvw hwu hk
    by_cases h0 : u 0 = v 0 ∧ v 0 = w 0
    · set e := u 0; have hu0 : u 0 = e := rfl; have hv0 : v 0 = e := h0.1.symm
      have hw0 : w 0 = e := (h0.1.trans h0.2).symm
      have hne_tail {p q : InfiniteReducedWord (Fin 2)} (hp : p 0 = e) (hq : q 0 = e)
          (hpq : p ≠ q) : tailRay p ≠ tailRay q := fun heq ↦ hpq <| by
        rw [← consWord_tailRay_eq hp, ← consWord_tailRay_eq hq]; simp [heq]
      rw [bowenSeriesMap_eq_cons_tail h hu0, bowenSeriesMap_eq_cons_tail h hv0,
        bowenSeriesMap_eq_cons_tail h hw0, isCircleCCW_boundaryMap_iff,
        ih _ _ _ (hne_tail hu0 hv0 huv) (hne_tail hv0 hw0 hvw) (hne_tail hw0 hu0 hwu) hk]
      have hcc := (isCyclicThreeLt_consWord ord e (tailRay_zero_ne hu0) (tailRay_zero_ne hv0)
        (tailRay_zero_ne hw0)).symm
      rwa [consWord_tailRay_eq hu0, consWord_tailRay_eq hv0, consWord_tailRay_eq hw0] at hcc
    · exact hnotall huv hvw hwu h0

/-- **Geodesic intersection equals symbolic chord linking**: two bi-infinite reduced words
representing distinct unoriented geodesics (`W₁ ≠ W₂` and `W₁ ≠ revBi W₂`) have intersecting
Poincaré geodesics if and only if `IsChordLinking ord W₁ W₂`. -/
theorem IsSchottkyPair.poincareGeodesic_inter_iff_isChordLinking
    {a b : PoincareDisc ≃ᵢ PoincareDisc} (h : IsSchottkyPair a b)
    {ord : Fin 2 × Bool ≃ Fin 4} (hord : IsBoundaryOrder a b ord)
    {W₁ W₂ : BiInfiniteReducedWord (Fin 2)} (hne : W₁ ≠ W₂) (hrev : W₁ ≠ revBi W₂) :
    (poincareGeodesic (h.bowenSeriesMap (negRay W₁)) (h.bowenSeriesMap (posRay W₁)) ∩
        poincareGeodesic (h.bowenSeriesMap (negRay W₂)) (h.bowenSeriesMap (posRay W₂))).Nonempty ↔
      IsChordLinking ord W₁ W₂ := by
  have h1 : h.bowenSeriesMap (negRay W₁) ≠ h.bowenSeriesMap (posRay W₁) := fun heq ↦
    negRay_zero_ne_posRay_zero W₁ (congrArg (· 0) (h.bowenSeriesMap_injective heq))
  have h2 : h.bowenSeriesMap (negRay W₂) ≠ h.bowenSeriesMap (posRay W₂) := fun heq ↦
    negRay_zero_ne_posRay_zero W₂ (congrArg (· 0) (h.bowenSeriesMap_injective heq))
  have hpair : ¬ ((h.bowenSeriesMap (negRay W₁) = h.bowenSeriesMap (negRay W₂) ∧
        h.bowenSeriesMap (posRay W₁) = h.bowenSeriesMap (posRay W₂)) ∨
      (h.bowenSeriesMap (negRay W₁) = h.bowenSeriesMap (posRay W₂) ∧
        h.bowenSeriesMap (posRay W₁) = h.bowenSeriesMap (negRay W₂))) := by
    rintro (⟨hn, hp⟩ | ⟨hn, hp⟩)
    · exact hne <| by rw [← splice_negRay_posRay W₁, ← splice_negRay_posRay W₂]
                      simp [h.bowenSeriesMap_injective hn, h.bowenSeriesMap_injective hp]
    · exact hrev <| by rw [← splice_negRay_posRay W₁, ← splice_negRay_posRay (revBi W₂)]
                       simp [h.bowenSeriesMap_injective hn, h.bowenSeriesMap_injective hp]
  rw [poincareGeodesic_inter_nonempty_iff h1 h2 hpair, isChordLinking_def,
    h.isCircleCCW_bowenSeriesMap_iff hord, h.isCircleCCW_bowenSeriesMap_iff hord,
    h.isCircleCCW_bowenSeriesMap_iff hord, h.isCircleCCW_bowenSeriesMap_iff hord]

end BoundaryOrder

/-! ### Section 3: Cyclic Lifts Crossing the Fundamental Domain -/

section CyclicLifts
private lemma liftWord_eq {w : List (Fin 2 × Bool)} (hne : w ≠ [])
    (hcr : FreeGroup.IsCyclicallyReduced w) (i : Fin w.length) :
    liftWord w hne hcr i = shiftInt (i.val : ℤ) (periodicBiWord w hne hcr) := rfl

private lemma liftWord_shift_sub {w : List (Fin 2 × Bool)} (hne : w ≠ [])
    (hcr : FreeGroup.IsCyclicallyReduced w) (i j : Fin w.length) (p : ℤ) :
    shiftInt (p + ((i.val : ℤ) - j.val)) (liftWord w hne hcr j) =
      shiftInt p (liftWord w hne hcr i) := by
  rw [liftWord_eq, liftWord_eq, shiftInt_add, shiftInt_add,
    show p + ((i.val : ℤ) - j.val) + j.val = p + i.val by ring]

private lemma boundaryMap_inv_tilePrefixElem_posRay' {a b : PoincareDisc ≃ᵢ PoincareDisc}
    (h : IsSchottkyPair a b) (W : BiInfiniteReducedWord (Fin 2)) (n : ℤ) :
    boundaryMap (schottkyHom a b (tilePrefixElem W n)⁻¹) (h.isHolomorphicAuto_schottkyHom _)
      (h.bowenSeriesMap (posRay W)) = h.bowenSeriesMap (posRay (shiftInt n W)) := by
  have hsmul (e : Fin 2 × Bool) (g : FreeGroup (Fin 2)) (u : Circle) :
      boundaryMap (schottkyHom a b (FreeGroup.mk [e] * g)) (h.isHolomorphicAuto_schottkyHom _) u =
        boundaryMap (genEquiv a b e) (h.isHolomorphicAuto_genEquiv e)
          (boundaryMap (schottkyHom a b g) (h.isHolomorphicAuto_schottkyHom g) u) :=
    (Subtype.ext (by simp [coe_boundaryMap, map_mul])).trans <|
      (boundaryMap_mul (h.isHolomorphicAuto_schottkyHom (FreeGroup.mk [e]))
        (h.isHolomorphicAuto_schottkyHom g) u).trans
        (Subtype.ext (by simp [coe_boundaryMap, schottkyHom_mk_singleton]))
  induction n using Int.induction_on with
  | zero => simp [map_one]
  | succ m ih =>
    have hinv : (tilePrefixElem W (m + 1))⁻¹ =
        FreeGroup.mk [FreeGroup.SignedGen.bar (W m)] * (tilePrefixElem W m)⁻¹ := by
      rw [tilePrefixElem_add_one, mul_inv_rev, ← show FreeGroup.mk [FreeGroup.SignedGen.bar (W m)] =
        (FreeGroup.mk [W m])⁻¹ by rw [← mk_invWord]; rfl]
    rw [show boundaryMap (schottkyHom a b (tilePrefixElem W (m + 1))⁻¹)
        (h.isHolomorphicAuto_schottkyHom _) (h.bowenSeriesMap (posRay W)) =
        boundaryMap (genEquiv a b (FreeGroup.SignedGen.bar (W m))) (h.isHolomorphicAuto_genEquiv _)
          (h.bowenSeriesMap (posRay (shiftInt m W))) by rw [← ih, ← hsmul]; simp only [hinv],
      bowenSeriesMap_eq_cons_tail h (e := W m) (by simp),
      show boundaryMap (genEquiv a b (FreeGroup.SignedGen.bar (W m)))
        (h.isHolomorphicAuto_genEquiv _) (boundaryMap (genEquiv a b (W m))
          (h.isHolomorphicAuto_genEquiv _) (h.bowenSeriesMap (tailRay (posRay (shiftInt m W))))) =
        (boundaryMap (genEquiv a b (W m)) (h.isHolomorphicAuto_genEquiv _)).symm
          (boundaryMap (genEquiv a b (W m)) (h.isHolomorphicAuto_genEquiv _)
            (h.bowenSeriesMap (tailRay (posRay (shiftInt m W))))) by
        rw [boundaryMap_symm]; exact Subtype.ext (by simp [coe_boundaryMap, genEquiv_bar]),
        Equiv.symm_apply_apply]
    exact congrArg h.bowenSeriesMap <| InfiniteReducedWord.ext fun k ↦ by
      simp only [tailRay, posRay_apply, shiftInt_apply]; exact congrArg W (by omega)
  | pred m ih =>
    have hinv : (tilePrefixElem W (-↑m - 1))⁻¹ =
        FreeGroup.mk [W (-↑m - 1)] * (tilePrefixElem W (-↑m))⁻¹ := by
      rw [tilePrefixElem_sub_one, mul_inv_rev, inv_inv]
    have hne : posRay (shiftInt (-↑m) W) 0 ≠ FreeGroup.SignedGen.bar (W (-↑m - 1)) := by
      simpa [posRay_apply, shiftInt_apply, show (-↑m - 1 : ℤ) + 1 = -↑m by omega]
        using W.reduced (-↑m - 1)
    rw [show boundaryMap (schottkyHom a b (tilePrefixElem W (-↑m - 1))⁻¹)
        (h.isHolomorphicAuto_schottkyHom _) (h.bowenSeriesMap (posRay W)) =
        boundaryMap (genEquiv a b (W (-↑m - 1))) (h.isHolomorphicAuto_genEquiv _)
          (h.bowenSeriesMap (posRay (shiftInt (-↑m) W))) by rw [← ih, ← hsmul]; simp only [hinv],
      ← h.bowenSeriesMap_consWord (W (-↑m - 1)) (posRay (shiftInt (-↑m) W)) hne]
    exact congrArg h.bowenSeriesMap <| InfiniteReducedWord.ext fun k ↦ by
      cases k with | zero => simp | succ j => exact congrArg W (by omega)

private lemma image_inv_tilePrefixElem_poincareGeodesic' {a b : PoincareDisc ≃ᵢ PoincareDisc}
    (h : IsSchottkyPair a b) (W : BiInfiniteReducedWord (Fin 2)) (n : ℤ) :
    schottkyHom a b (tilePrefixElem W n)⁻¹ ''
        poincareGeodesic (h.bowenSeriesMap (negRay W)) (h.bowenSeriesMap (posRay W)) =
      poincareGeodesic (h.bowenSeriesMap (negRay (shiftInt n W)))
        (h.bowenSeriesMap (posRay (shiftInt n W))) := by
  have hrev : tilePrefixElem (revBi W) (-n) = tilePrefixElem W n := by
    cases n with
    | ofNat m => change tilePrefixElem (revBi W) (-(m : ℤ)) = tilePrefixElem W (m : ℤ)
                 rw [tilePrefixElem_neg_natCast, negRay_revBi, tilePrefixElem_natCast]
    | negSucc m => rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) from rfl, neg_neg,
        tilePrefixElem_natCast, tilePrefixElem_neg_natCast, posRay_revBi]
  have hneg := boundaryMap_inv_tilePrefixElem_posRay' h (revBi W) (-n)
  rw [hrev, posRay_revBi, ← revBi_shiftInt, posRay_revBi] at hneg
  rw [image_poincareGeodesic (h.isHolomorphicAuto_schottkyHom _), hneg,
    boundaryMap_inv_tilePrefixElem_posRay']

/-- The `i`-th cyclic lift geodesic of a nonempty cyclically reduced word `w`. -/
noncomputable def cyclicLiftGeodesic {a b : PoincareDisc ≃ᵢ PoincareDisc} (h : IsSchottkyPair a b)
    (w : List (Fin 2 × Bool)) (hne : w ≠ []) (hcr : FreeGroup.IsCyclicallyReduced w)
    (i : Fin w.length) : Set PoincareDisc :=
  poincareGeodesic (h.bowenSeriesMap (negRay (liftWord w hne hcr i)))
    (h.bowenSeriesMap (posRay (liftWord w hne hcr i)))

/-- The set of cyclic lift geodesics of `w` crossing `fundamentalDomain a b`. -/
noncomputable def cyclicLiftAxes {a b : PoincareDisc ≃ᵢ PoincareDisc} (h : IsSchottkyPair a b)
    (w : List (Fin 2 × Bool)) (hne : w ≠ []) (hcr : FreeGroup.IsCyclicallyReduced w) :
    Set (Set PoincareDisc) := range (cyclicLiftGeodesic h w hne hcr)

lemma cyclicLiftGeodesic_def {a b : PoincareDisc ≃ᵢ PoincareDisc} (h : IsSchottkyPair a b)
    (w : List (Fin 2 × Bool)) (hne : w ≠ []) (hcr : FreeGroup.IsCyclicallyReduced w)
    (i : Fin w.length) :
    cyclicLiftGeodesic h w hne hcr i =
      poincareGeodesic (h.bowenSeriesMap (negRay (liftWord w hne hcr i)))
        (h.bowenSeriesMap (posRay (liftWord w hne hcr i))) := by rfl

lemma cyclicLiftAxes_def {a b : PoincareDisc ≃ᵢ PoincareDisc} (h : IsSchottkyPair a b)
    (w : List (Fin 2 × Bool)) (hne : w ≠ []) (hcr : FreeGroup.IsCyclicallyReduced w) :
    cyclicLiftAxes h w hne hcr = range (cyclicLiftGeodesic h w hne hcr) := by rfl

@[simp, grind =] lemma mem_cyclicLiftAxes_iff {a b : PoincareDisc ≃ᵢ PoincareDisc}
    (h : IsSchottkyPair a b) {w : List (Fin 2 × Bool)} (hne : w ≠ [])
    (hcr : FreeGroup.IsCyclicallyReduced w) {L : Set PoincareDisc} :
    L ∈ cyclicLiftAxes h w hne hcr ↔ ∃ i : Fin w.length, cyclicLiftGeodesic h w hne hcr i = L :=
  Iff.rfl

/-- Every cyclic lift geodesic intersects `fundamentalDomain a b`. -/
theorem cyclicLiftGeodesic_inter_fundamentalDomain_nonempty {a b : PoincareDisc ≃ᵢ PoincareDisc}
    (h : IsSchottkyPair a b) {w : List (Fin 2 × Bool)} (hne : w ≠ [])
    (hcr : FreeGroup.IsCyclicallyReduced w) (i : Fin w.length) :
    (cyclicLiftGeodesic h w hne hcr i ∩ fundamentalDomain a b).Nonempty := by
  set W := liftWord w hne hcr i; have h0 := negRay_zero_ne_posRay_zero W
  simpa [cyclicLiftGeodesic_def, W] using (h.poincareGeodesic_inter_fundamentalDomain_nonempty_iff
    (u := h.bowenSeriesEquiv (negRay W)) (v := h.bowenSeriesEquiv (posRay W))
    (fun e ↦ h0 (congrArg (· 0) (h.bowenSeriesEquiv.injective e)))).mpr (by simpa using h0)

private lemma liftWord_cross {a b : PoincareDisc ≃ᵢ PoincareDisc} (h : IsSchottkyPair a b)
    {w : List (Fin 2 × Bool)} (hne : w ≠ []) (hcr : FreeGroup.IsCyclicallyReduced w)
    (i : Fin w.length) :
    (poincareGeodesic ((h.bowenSeriesEquiv (negRay (liftWord w hne hcr i)) : limitSet a b) : Circle)
      ((h.bowenSeriesEquiv (posRay (liftWord w hne hcr i)) : limitSet a b) : Circle) ∩
        fundamentalDomain a b).Nonempty := by
  simpa [cyclicLiftGeodesic_def] using
    cyclicLiftGeodesic_inter_fundamentalDomain_nonempty h hne hcr i

private lemma geodesicCoding_liftWord {a b : PoincareDisc ≃ᵢ PoincareDisc} (h : IsSchottkyPair a b)
    {w : List (Fin 2 × Bool)} (hne : w ≠ []) (hcr : FreeGroup.IsCyclicallyReduced w)
    (i : Fin w.length) (huv : h.bowenSeriesEquiv (negRay (liftWord w hne hcr i)) ≠
      h.bowenSeriesEquiv (posRay (liftWord w hne hcr i))) :
    geodesicCoding h huv (liftWord_cross h hne hcr i) = liftWord w hne hcr i := by
  set G := geodesicCoding h huv (liftWord_cross h hne hcr i)
  rw [← splice_negRay_posRay G, ← splice_negRay_posRay (liftWord w hne hcr i)]
  simp only [show negRay G = negRay (liftWord w hne hcr i) by simp [G],
    show posRay G = posRay (liftWord w hne hcr i) by simp [G]]

private lemma image_tilePrefixElem_cyclicLiftGeodesic {a b : PoincareDisc ≃ᵢ PoincareDisc}
    (h : IsSchottkyPair a b) {w : List (Fin 2 × Bool)} (hne : w ≠ [])
    (hcr : FreeGroup.IsCyclicallyReduced w) (i : Fin w.length) (p : ℤ) :
    schottkyHom a b (tilePrefixElem (liftWord w hne hcr i) p)⁻¹ ''
        cyclicLiftGeodesic h w hne hcr i =
      cyclicLiftGeodesic h w hne hcr ⟨((p + i.val) % (w.length : ℤ)).toNat,
        mod_toNat_lt (List.length_pos_iff.mpr hne) _⟩ := by
  have hsh : shiftInt p (liftWord w hne hcr i) = liftWord w hne hcr
      ⟨((p + i.val) % (w.length : ℤ)).toNat, mod_toNat_lt (List.length_pos_iff.mpr hne) _⟩ :=
    BiInfiniteReducedWord.ext fun n ↦ by
      have hp := List.length_pos_iff.mpr hne
      simp only [shiftInt_apply, liftWord_eq, periodicBiWord_apply]; congr 1
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
        show (n + (p + i.val) % (w.length : ℤ)) % (w.length : ℤ) =
          (n + p + i.val) % (w.length : ℤ) by
          rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, add_assoc]]
  rw [cyclicLiftGeodesic_def, image_inv_tilePrefixElem_poincareGeodesic', hsh]; rfl

/-- **Characterization of cyclic lifts crossing the fundamental domain**: a
`schottkyHom`-translate of the base lift intersects `fundamentalDomain a b` if and only if it
belongs to `cyclicLiftAxes h w hne hcr`. -/
theorem image_cyclicLiftGeodesic_inter_fundamentalDomain_iff {a b : PoincareDisc ≃ᵢ PoincareDisc}
    (h : IsSchottkyPair a b) {w : List (Fin 2 × Bool)} (hne : w ≠ [])
    (hcr : FreeGroup.IsCyclicallyReduced w) (g : FreeGroup (Fin 2)) :
    (schottkyHom a b g '' cyclicLiftGeodesic h w hne hcr ⟨0, List.length_pos_iff.mpr hne⟩ ∩
        fundamentalDomain a b).Nonempty ↔
      schottkyHom a b g '' cyclicLiftGeodesic h w hne hcr ⟨0, List.length_pos_iff.mpr hne⟩ ∈
        cyclicLiftAxes h w hne hcr := by
  set i0 : Fin w.length := ⟨0, List.length_pos_iff.mpr hne⟩
  refine ⟨fun hinter ↦ ?_, fun ⟨i, hi⟩ ↦
    hi ▸ cyclicLiftGeodesic_inter_fundamentalDomain_nonempty h hne hcr i⟩
  let u := h.bowenSeriesEquiv (negRay (liftWord w hne hcr i0))
  let v := h.bowenSeriesEquiv (posRay (liftWord w hne hcr i0))
  have huv : u ≠ v := fun e ↦
    negRay_zero_ne_posRay_zero _ (congrArg (· 0) (h.bowenSeriesEquiv.injective e))
  let u' : limitSet a b := ⟨boundaryMap _ (h.isHolomorphicAuto_schottkyHom g) (u : Circle),
    h.boundaryMap_mem_limitSet g u.2⟩
  let v' : limitSet a b := ⟨boundaryMap _ (h.isHolomorphicAuto_schottkyHom g) (v : Circle),
    h.boundaryMap_mem_limitSet g v.2⟩
  have himg : schottkyHom a b g '' poincareGeodesic (u : Circle) (v : Circle) =
      poincareGeodesic (u' : Circle) (v' : Circle) :=
    image_poincareGeodesic (h.isHolomorphicAuto_schottkyHom g) _ _
  obtain ⟨p, hg, -⟩ := h.exists_shiftInt_eq_of_image_poincareGeodesic huv
    (fun e ↦ huv (Subtype.ext ((boundaryMap _ _).injective (congrArg Subtype.val e))))
    (liftWord_cross h hne hcr i0)
    (by rw [← himg]; simpa [u, v, cyclicLiftGeodesic_def] using hinter) himg rfl
  rw [geodesicCoding_liftWord h hne hcr i0 huv] at hg
  exact ⟨_, by rw [hg, image_tilePrefixElem_cyclicLiftGeodesic]⟩

/-- For a primitive nonempty cyclically reduced word `w`, the `w.length` cyclic lifts
`cyclicLiftGeodesic h w hne hcr i` are pairwise distinct. -/
theorem cyclicLiftGeodesic_injective {a b : PoincareDisc ≃ᵢ PoincareDisc} (h : IsSchottkyPair a b)
    {w : List (Fin 2 × Bool)} (hne : w ≠ []) (hcr : FreeGroup.IsCyclicallyReduced w)
    (hprim : ¬ Group.IsProperPower (FreeGroup.mk w)) :
    Function.Injective (cyclicLiftGeodesic h w hne hcr) := by
  intro i j hij
  have hne_lt {x y : Fin w.length} (hlt : x.val < y.val)
      (heq : liftWord w hne hcr x = liftWord w hne hcr y) : False := by
    have h' := congrArg (shiftInt (-(x.val : ℤ))) heq
    rw [liftWord_eq, liftWord_eq, shiftInt_add, shiftInt_add,
      show (-(x.val : ℤ)) + x.val = 0 by omega, shiftInt_zero,
      show (-(x.val : ℤ)) + y.val = ((y.val - x.val : ℕ) : ℤ) by omega] at h'
    exact shiftInt_periodicBiWord_ne_of_not_isProperPower
      hne hcr hprim (by omega) (by omega) h'.symm
  have h1 : h.bowenSeriesMap (negRay (liftWord w hne hcr i)) ≠
      h.bowenSeriesMap (posRay (liftWord w hne hcr i)) := fun e ↦
    negRay_zero_ne_posRay_zero _ (congrArg (· 0) (h.bowenSeriesMap_injective e))
  rcases (poincareGeodesic_eq_iff h1).mp hij with ⟨hn, hp⟩ | ⟨hn, hp⟩
  · have hweq : liftWord w hne hcr i = liftWord w hne hcr j := by
      rw [← splice_negRay_posRay (liftWord w hne hcr i),
        ← splice_negRay_posRay (liftWord w hne hcr j)]
      simp only [h.bowenSeriesMap_injective hn, h.bowenSeriesMap_injective hp]
    by_contra hne_ij
    exact (lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij)).elim (hne_lt · hweq) (hne_lt · hweq.symm)
  · have hrev : liftWord w hne hcr i = revBi (liftWord w hne hcr j) := by
      rw [← splice_negRay_posRay (liftWord w hne hcr i),
        ← splice_negRay_posRay (revBi (liftWord w hne hcr j))]
      simp only [negRay_revBi, posRay_revBi, h.bowenSeriesMap_injective hn,
        h.bowenSeriesMap_injective hp]
    have hsh := liftWord_shift_sub hne hcr j i 0; rw [zero_add, shiftInt_zero] at hsh
    exact (revBi_shiftInt_ne (liftWord w hne hcr i) ((j.val : ℤ) - i.val)
      (by rw [hsh, ← hrev])).elim

/-- For a primitive nonempty cyclically reduced word `w`, there are exactly `w.length` distinct
cyclic lifts crossing `fundamentalDomain a b`. -/
theorem natCard_cyclicLiftAxes {a b : PoincareDisc ≃ᵢ PoincareDisc} (h : IsSchottkyPair a b)
    {w : List (Fin 2 × Bool)} (hne : w ≠ []) (hcr : FreeGroup.IsCyclicallyReduced w)
    (hprim : ¬ Group.IsProperPower (FreeGroup.mk w)) :
    Nat.card (cyclicLiftAxes h w hne hcr) = w.length := by
  have heq : Fin w.length ≃ cyclicLiftAxes h w hne hcr :=
    Equiv.ofBijective (fun i ↦ ⟨cyclicLiftGeodesic h w hne hcr i, ⟨i, rfl⟩⟩)
      ⟨fun _ _ h' ↦ cyclicLiftGeodesic_injective h hne hcr hprim (congrArg Subtype.val h'),
        fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
  rw [← Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fin]
end CyclicLifts

/-! ### Section 4: Geometric Lift-Intersection Quotient -/

section LiftIntersectionQuotient
/-- The set `I_γ` of unordered pairs `{L₁, L₂}` of distinct intersecting cyclic lifts of `w`. -/
def cyclicLiftIntersections {a b : PoincareDisc ≃ᵢ PoincareDisc} (h : IsSchottkyPair a b)
    (w : List (Fin 2 × Bool)) (hne : w ≠ []) (hcr : FreeGroup.IsCyclicallyReduced w) :
    Set (Sym2 (Set PoincareDisc)) :=
  {p | ∃ L₁ ∈ cyclicLiftAxes h w hne hcr, ∃ L₂ ∈ cyclicLiftAxes h w hne hcr,
    L₁ ≠ L₂ ∧ (L₁ ∩ L₂).Nonempty ∧ p = s(L₁, L₂)}

lemma cyclicLiftIntersections_def {a b : PoincareDisc ≃ᵢ PoincareDisc} (h : IsSchottkyPair a b)
    (w : List (Fin 2 × Bool)) (hne : w ≠ []) (hcr : FreeGroup.IsCyclicallyReduced w) :
    cyclicLiftIntersections h w hne hcr =
      {p | ∃ L₁ ∈ cyclicLiftAxes h w hne hcr, ∃ L₂ ∈ cyclicLiftAxes h w hne hcr,
        L₁ ≠ L₂ ∧ (L₁ ∩ L₂).Nonempty ∧ p = s(L₁, L₂)} := by rfl

@[simp, grind =] lemma mem_cyclicLiftIntersections_iff {a b : PoincareDisc ≃ᵢ PoincareDisc}
    (h : IsSchottkyPair a b) {w : List (Fin 2 × Bool)} (hne : w ≠ [])
    (hcr : FreeGroup.IsCyclicallyReduced w) {p : Sym2 (Set PoincareDisc)} :
    p ∈ cyclicLiftIntersections h w hne hcr ↔
      ∃ L₁ ∈ cyclicLiftAxes h w hne hcr, ∃ L₂ ∈ cyclicLiftAxes h w hne hcr,
        L₁ ≠ L₂ ∧ (L₁ ∩ L₂).Nonempty ∧ p = s(L₁, L₂) := Iff.rfl

/-- The deck-group orbit equivalence relation `~` on `cyclicLiftIntersections h w hne hcr`. -/
def cyclicLiftOrbitRel {a b : PoincareDisc ≃ᵢ PoincareDisc} (h : IsSchottkyPair a b)
    (w : List (Fin 2 × Bool)) (hne : w ≠ []) (hcr : FreeGroup.IsCyclicallyReduced w)
    (p q : cyclicLiftIntersections h w hne hcr) : Prop :=
  ∃ g : FreeGroup (Fin 2), Sym2.map (fun L ↦ schottkyHom a b g '' L) p.val = q.val

lemma cyclicLiftOrbitRel_def {a b : PoincareDisc ≃ᵢ PoincareDisc} (h : IsSchottkyPair a b)
    {w : List (Fin 2 × Bool)} (hne : w ≠ []) (hcr : FreeGroup.IsCyclicallyReduced w)
    (p q : cyclicLiftIntersections h w hne hcr) :
    cyclicLiftOrbitRel h w hne hcr p q ↔
      ∃ g : FreeGroup (Fin 2), Sym2.map (fun L ↦ schottkyHom a b g '' L) p.val = q.val := Iff.rfl

private lemma schottkyHom_image_mul {a b : PoincareDisc ≃ᵢ PoincareDisc}
    (g₁ g₂ : FreeGroup (Fin 2)) (S : Set PoincareDisc) :
    schottkyHom a b g₁ '' (schottkyHom a b g₂ '' S) = schottkyHom a b (g₁ * g₂) '' S := by
  ext z; simp [image_image, map_mul, IsometryEquiv.mul_apply]

private lemma schottkyHom_image_one {a b : PoincareDisc ≃ᵢ PoincareDisc} (S : Set PoincareDisc) :
    schottkyHom a b 1 '' S = S := by ext z; simp [map_one]

private lemma sym2_map_schottkyHom_one {a b : PoincareDisc ≃ᵢ PoincareDisc}
    (s : Sym2 (Set PoincareDisc)) : Sym2.map (fun L ↦ schottkyHom a b 1 '' L) s = s := by
  rw [show (fun L : Set PoincareDisc ↦ schottkyHom a b 1 '' L) = id from
    funext (schottkyHom_image_one (a := a) (b := b)), Sym2.map_id, id_eq]

private lemma sym2_map_schottkyHom_mul {a b : PoincareDisc ≃ᵢ PoincareDisc}
    (g₁ g₂ : FreeGroup (Fin 2)) (s : Sym2 (Set PoincareDisc)) :
    Sym2.map (fun L ↦ schottkyHom a b g₁ '' L) (Sym2.map (fun L ↦ schottkyHom a b g₂ '' L) s) =
      Sym2.map (fun L ↦ schottkyHom a b (g₁ * g₂) '' L) s := by
  rw [Sym2.map_map, show ((fun L : Set PoincareDisc ↦ schottkyHom a b g₁ '' L) ∘
    (fun L ↦ schottkyHom a b g₂ '' L)) = fun L ↦ schottkyHom a b (g₁ * g₂) '' L from
      funext (schottkyHom_image_mul g₁ g₂)]

/-- Setoid on `cyclicLiftIntersections h w hne hcr` given by `cyclicLiftOrbitRel`. -/
def cyclicLiftOrbitSetoid {a b : PoincareDisc ≃ᵢ PoincareDisc} (h : IsSchottkyPair a b)
    (w : List (Fin 2 × Bool)) (hne : w ≠ []) (hcr : FreeGroup.IsCyclicallyReduced w) :
    Setoid (cyclicLiftIntersections h w hne hcr) where
  r := cyclicLiftOrbitRel h w hne hcr
  iseqv :=
    { refl := fun p ↦ ⟨1, sym2_map_schottkyHom_one p.val⟩
      symm := fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by
        rw [← hg, sym2_map_schottkyHom_mul, inv_mul_cancel, sym2_map_schottkyHom_one]⟩
      trans := fun ⟨g₁, h1⟩ ⟨g₂, h2⟩ ↦ ⟨g₂ * g₁, by rw [← h2, ← h1, sym2_map_schottkyHom_mul]⟩ }

/-- Every `~`-equivalence class in `I_γ / ~` has a representative pair `{L₁, L₂}` whose
intersection point lies inside `fundamentalDomain a b`. -/
theorem exists_rep_inter_fundamentalDomain {a b : PoincareDisc ≃ᵢ PoincareDisc}
    (h : IsSchottkyPair a b) {w : List (Fin 2 × Bool)} (hne : w ≠ [])
    (hcr : FreeGroup.IsCyclicallyReduced w)
    (c : Quotient (cyclicLiftOrbitSetoid h w hne hcr)) :
    ∃ (L₁ L₂ : Set PoincareDisc) (h1 : L₁ ∈ cyclicLiftAxes h w hne hcr)
      (h2 : L₂ ∈ cyclicLiftAxes h w hne hcr) (hneL : L₁ ≠ L₂) (hinter : (L₁ ∩ L₂).Nonempty),
      (L₁ ∩ L₂ ∩ fundamentalDomain a b).Nonempty ∧
      Quotient.mk (cyclicLiftOrbitSetoid h w hne hcr)
        ⟨s(L₁, L₂), (mem_cyclicLiftIntersections_iff h hne hcr).mpr
          ⟨L₁, h1, L₂, h2, hneL, hinter, rfl⟩⟩ = c := by
  induction c using Quotient.ind with | _ p =>
  rcases p with ⟨s, L₁, ⟨i₁, rfl⟩, L₂, ⟨i₂, rfl⟩, hneL, ⟨z, hz1, hz2⟩, rfl⟩
  obtain ⟨g, y, hy_fund, rfl⟩ := mem_iUnion.mp (h.iUnion_fundamentalDomain.symm ▸ mem_univ z)
  set L₁' := schottkyHom a b g⁻¹ '' cyclicLiftGeodesic h w hne hcr i₁
  set L₂' := schottkyHom a b g⁻¹ '' cyclicLiftGeodesic h w hne hcr i₂
  have hinv_y : schottkyHom a b g⁻¹ (schottkyHom a b g y) = y := by
    rw [← IsometryEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  have hy1 : y ∈ L₁' := ⟨schottkyHom a b g y, hz1, hinv_y⟩
  have hy2 : y ∈ L₂' := ⟨schottkyHom a b g y, hz2, hinv_y⟩
  have hmem_axes (i : Fin w.length) (hi : (schottkyHom a b g⁻¹ '' cyclicLiftGeodesic h w hne hcr i
      ∩ fundamentalDomain a b).Nonempty) :
      schottkyHom a b g⁻¹ '' cyclicLiftGeodesic h w hne hcr i ∈ cyclicLiftAxes h w hne hcr := by
    set i0 : Fin w.length := ⟨0, List.length_pos_iff.mpr hne⟩
    have hi_eq : cyclicLiftGeodesic h w hne hcr i =
        schottkyHom a b (tilePrefixElem (liftWord w hne hcr i0) (i.val : ℤ))⁻¹ ''
          cyclicLiftGeodesic h w hne hcr i0 := by
      rw [image_tilePrefixElem_cyclicLiftGeodesic]; congr 1; apply Fin.ext
      simp only [i0, Nat.cast_zero, add_zero]
      rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.isLt), Int.toNat_natCast]
    rw [hi_eq, schottkyHom_image_mul] at hi ⊢
    exact (image_cyclicLiftGeodesic_inter_fundamentalDomain_iff h hne hcr _).mp hi
  refine ⟨L₁', L₂', hmem_axes i₁ ⟨y, hy1, hy_fund⟩, hmem_axes i₂ ⟨y, hy2, hy_fund⟩,
    fun e ↦ hneL (Set.image_injective.mpr (EquivLike.injective _) e),
    ⟨y, hy1, hy2⟩, ⟨y, ⟨hy1, hy2⟩, hy_fund⟩, Quotient.sound ⟨g, ?_⟩⟩
  change s(schottkyHom a b g '' L₁', schottkyHom a b g '' L₂') = _
  simp only [L₁', L₂', schottkyHom_image_mul, mul_inv_cancel, schottkyHom_image_one]

/-- The geometric self-intersection count `#(I_γ / ~)` of `w` under `h : IsSchottkyPair a b`. -/
noncomputable def schottkySelfIntersection {a b : PoincareDisc ≃ᵢ PoincareDisc}
    (h : IsSchottkyPair a b) (w : List (Fin 2 × Bool)) (hne : w ≠ [])
    (hcr : FreeGroup.IsCyclicallyReduced w) : ℕ :=
  Nat.card (Quotient (cyclicLiftOrbitSetoid h w hne hcr))

lemma schottkySelfIntersection_def {a b : PoincareDisc ≃ᵢ PoincareDisc} (h : IsSchottkyPair a b)
    (w : List (Fin 2 × Bool)) (hne : w ≠ []) (hcr : FreeGroup.IsCyclicallyReduced w) :
    schottkySelfIntersection h w hne hcr =
      Nat.card (Quotient (cyclicLiftOrbitSetoid h w hne hcr)) := by rfl

private lemma shiftInt_liftWord_pos {w : List (Fin 2 × Bool)} (hne : w ≠ [])
    (hcr : FreeGroup.IsCyclicallyReduced w) (i : Fin w.length) :
    ∀ m : ℕ, shiftInt (m : ℤ) (liftWord w hne hcr i) = liftWord w hne hcr (finNext^[m] i)
  | 0 => by simp
  | k + 1 => by
    rw [Nat.cast_add, Nat.cast_one, add_comm, ← shiftInt_add, shiftInt_liftWord_pos hne hcr i k,
      ← shift_def, shift_liftWord, Function.iterate_succ_apply']

private lemma shiftInt_liftWord_neg {w : List (Fin 2 × Bool)} (hne : w ≠ [])
    (hcr : FreeGroup.IsCyclicallyReduced w) (i : Fin w.length) :
    ∀ m : ℕ, shiftInt (-(m : ℤ)) (liftWord w hne hcr i) = liftWord w hne hcr (finPrev^[m] i)
  | 0 => by simp
  | k + 1 => by
    rw [show -(((k + 1 : ℕ) : ℤ)) = (-1 : ℤ) + -(k : ℤ) by omega, ← shiftInt_add,
      shiftInt_liftWord_neg hne hcr i k, shiftInt_neg_one_liftWord, Function.iterate_succ_apply']

private lemma eq_of_prefixWord_eq {u v : InfiniteReducedWord (Fin 2)} {m : ℕ}
    (heq : prefixWord u m = prefixWord v m) {t : ℕ} (ht : t < m) : u t = v t := by
  simpa [prefixWord_def] using show (prefixWord u m)[t]'(by rw [length_prefixWord]; exact ht) =
    (prefixWord v m)[t]'(by rw [length_prefixWord]; exact ht) by simp [heq]

private lemma image_pairStep_cyclicLiftGeodesic {a b : PoincareDisc ≃ᵢ PoincareDisc}
    (h : IsSchottkyPair a b) {w : List (Fin 2 × Bool)} (hne : w ≠ [])
    (hcr : FreeGroup.IsCyclicallyReduced w) {p q : DistinctPair w.length} (hstep : pairStep w p q) :
    ∃ g : FreeGroup (Fin 2), Sym2.map (fun L ↦ schottkyHom a b g '' L)
        (Sym2.map (cyclicLiftGeodesic h w hne hcr) p.val) =
      Sym2.map (cyclicLiftGeodesic h w hne hcr) q.val := by
  have hnext_img (i : Fin w.length) :
      schottkyHom a b (FreeGroup.mk [w[i.val]])⁻¹ '' cyclicLiftGeodesic h w hne hcr i =
        cyclicLiftGeodesic h w hne hcr (finNext i) := by
    rw [← show tilePrefixElem (liftWord w hne hcr i) 1 = FreeGroup.mk [w[i.val]] by
        rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by omega, tilePrefixElem_natCast, prefixElem_succ,
          prefixElem_zero, one_mul, posRay_apply, Nat.cast_zero, liftWord_zero],
      image_tilePrefixElem_cyclicLiftGeodesic]; congr 1; apply Fin.ext; dsimp only
    rw [show (1 + (i.val : ℤ)) = ((i.val + 1 : ℕ) : ℤ) by omega, ← Int.natCast_emod,
      Int.toNat_natCast, finNext_val]
  rcases hstep with ⟨k, m, -, hkm, hp, hq⟩ | ⟨k, m, -, hkm, hp, hq⟩
  · refine ⟨(FreeGroup.mk [w[k.val]])⁻¹, ?_⟩
    rw [hp, hq]; change s(_, _) = s(_, _); dsimp only; rw [hnext_img k, hkm, hnext_img m]
  · refine ⟨(FreeGroup.mk [w[k.val]])⁻¹, ?_⟩
    rw [hp, hq]; change s(_, _) = s(_, _); dsimp only
    have hm1 : schottkyHom a b (FreeGroup.mk [w[k.val]])⁻¹ ''
        cyclicLiftGeodesic h w hne hcr (finNext m) = cyclicLiftGeodesic h w hne hcr m := by
      have hL : 0 < w.length := List.length_pos_iff.mpr hne
      rw [← show tilePrefixElem (liftWord w hne hcr (finNext m)) (-1) = FreeGroup.mk [w[k.val]] by
          rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) by omega, tilePrefixElem_neg_natCast, prefixElem_succ,
            prefixElem_zero, one_mul, negRay_apply, Nat.cast_zero, sub_zero,
            ← shift_liftWord w hne hcr m, shift_apply, show (-1 : ℤ) + 1 = 0 by omega,
            liftWord_zero, ← hkm],
        image_tilePrefixElem_cyclicLiftGeodesic]; congr 1; apply Fin.ext; dsimp only
      rw [← Int.add_emod_right (-1 + ((finNext m).val : ℤ)) (w.length : ℤ),
        show (-1 + ((finNext m).val : ℤ)) + (w.length : ℤ) =
          (((finNext m).val + (w.length - 1) : ℕ) : ℤ) by omega,
        ← Int.natCast_emod, Int.toNat_natCast, ← finPrev_val, finPrev_finNext]
    rw [hnext_img k, hm1]

private lemma pairEquiv_of_chain {w : List (Fin 2 × Bool)} (f₁ f₂ : Fin w.length → Fin w.length)
    (m : ℕ) {i₁ i₂ : Fin w.length} (hne : ∀ t ≤ m, f₁^[t] i₁ ≠ f₂^[t] i₂)
    (hstep : ∀ t (ht : t < m), pairEquiv w (mkPair (hne t ht.le)) (mkPair (hne (t + 1) ht))) :
    pairEquiv w (mkPair (hne 0 (Nat.zero_le m))) (mkPair (hne m le_rfl)) := by
  induction m with
  | zero => exact Relation.EqvGen.refl _
  | succ k ih =>
    exact Relation.EqvGen.trans _ _ _ (ih (fun t ht ↦ hne t (ht.trans (Nat.le_succ k)))
      (fun t ht ↦ hstep t (Nat.lt_succ_of_lt ht))) (hstep k (Nat.lt_succ_self k))

private lemma pairEquiv_of_cyclicLiftOrbitRel {a b : PoincareDisc ≃ᵢ PoincareDisc}
    (h : IsSchottkyPair a b) {w : List (Fin 2 × Bool)} (hne : w ≠ [])
    (hcr : FreeGroup.IsCyclicallyReduced w) (hprim : ¬ Group.IsProperPower (FreeGroup.mk w))
    {i₁ i₂ j₁ j₂ : Fin w.length} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) {g : FreeGroup (Fin 2)}
    (hg : Sym2.map (fun L ↦ schottkyHom a b g '' L)
        s(cyclicLiftGeodesic h w hne hcr i₁, cyclicLiftGeodesic h w hne hcr i₂) =
        s(cyclicLiftGeodesic h w hne hcr j₁, cyclicLiftGeodesic h w hne hcr j₂)) :
    pairEquiv w (mkPair hi) (mkPair hj) := by
  have hli : Function.Injective (liftWord w hne hcr) := fun _ _ hxy ↦
    cyclicLiftGeodesic_injective h hne hcr hprim (by simp [cyclicLiftGeodesic_def, hxy])
  have hpos_val (x : Fin w.length) (t : ℕ) :
      posRay (liftWord w hne hcr x) t = w[(finNext^[t] x).val] := by
    rw [posRay_apply, ← liftWord_zero w hne hcr (finNext^[t] x), ← shiftInt_liftWord_pos,
      shiftInt_apply, zero_add]
  have hneg_val (x : Fin w.length) (t : ℕ) :
      negRay (liftWord w hne hcr x) t = FreeGroup.SignedGen.bar (w[(finPrev^[t + 1] x).val]) := by
    rw [negRay_apply, ← liftWord_zero w hne hcr (finPrev^[t + 1] x), ← shiftInt_liftWord_neg,
      shiftInt_apply, zero_add, show (-1 - (t : ℤ)) = -((t + 1 : ℕ) : ℤ) by omega]
  have hex_shift (i j : Fin w.length)
      (hij : schottkyHom a b g '' cyclicLiftGeodesic h w hne hcr i =
        cyclicLiftGeodesic h w hne hcr j) :
      ∃ p : ℤ, g = (tilePrefixElem (liftWord w hne hcr i) p)⁻¹ ∧
        shiftInt p (liftWord w hne hcr i) = liftWord w hne hcr j := by
    let u := h.bowenSeriesEquiv (negRay (liftWord w hne hcr i))
    let v := h.bowenSeriesEquiv (posRay (liftWord w hne hcr i))
    let u' := h.bowenSeriesEquiv (negRay (liftWord w hne hcr j))
    let v' := h.bowenSeriesEquiv (posRay (liftWord w hne hcr j))
    have hneq (k : Fin w.length) : h.bowenSeriesEquiv (negRay (liftWord w hne hcr k)) ≠
        h.bowenSeriesEquiv (posRay (liftWord w hne hcr k)) :=
      fun e ↦ negRay_zero_ne_posRay_zero _ (congrArg (· 0) (h.bowenSeriesEquiv.injective e))
    have huv : u ≠ v := hneq i; have huv' : u' ≠ v' := hneq j
    have hij' : schottkyHom a b g '' poincareGeodesic (u : Circle) (v : Circle) =
        poincareGeodesic (u' : Circle) (v' : Circle) := by
      simpa [u, v, u', v', cyclicLiftGeodesic_def] using hij
    have hguv := (boundaryMap _ (h.isHolomorphicAuto_schottkyHom g)).injective.ne
      (Subtype.coe_injective.ne huv)
    rcases (poincareGeodesic_eq_iff hguv).mp ((image_poincareGeodesic
        (h.isHolomorphicAuto_schottkyHom g) (u : Circle) (v : Circle)).symm.trans hij') with
      ⟨_, hv⟩ | ⟨_, hv⟩
    · obtain ⟨p, hg', hp⟩ := h.exists_shiftInt_eq_of_image_poincareGeodesic huv huv'
        (liftWord_cross h hne hcr i) (liftWord_cross h hne hcr j) hij' hv
      rw [geodesicCoding_liftWord h hne hcr i huv] at hg' hp
      rw [geodesicCoding_liftWord h hne hcr j huv'] at hp; exact ⟨p, hg', hp.symm⟩
    · obtain ⟨p, _, hp⟩ := h.exists_shiftInt_eq_of_image_poincareGeodesic huv huv'.symm
        (liftWord_cross h hne hcr i) (poincareGeodesic_symm _ _ ▸ liftWord_cross h hne hcr j)
        (hij'.trans (poincareGeodesic_symm _ _)) hv
      rw [geodesicCoding_symm h huv' (liftWord_cross h hne hcr j),
        geodesicCoding_liftWord h hne hcr i huv, geodesicCoding_liftWord h hne hcr j huv'] at hp
      exact (revBi_shiftInt_ne (liftWord w hne hcr j) (p + ((i.val : ℤ) - j.val))
        (by rw [liftWord_shift_sub hne hcr i j p, ← hp, revBi_revBi])).elim
  have hpos_neg (x₁ x₂ y₁ y₂ : Fin w.length) (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) (m : ℕ)
      (hp : shiftInt (m : ℤ) (liftWord w hne hcr x₁) = liftWord w hne hcr y₁)
      (hq : shiftInt (-(m : ℤ)) (liftWord w hne hcr x₂) = liftWord w hne hcr y₂)
      (htw : prefixWord (posRay (liftWord w hne hcr x₁)) m =
        prefixWord (negRay (liftWord w hne hcr x₂)) m) : pairEquiv w (mkPair hx) (mkPair hy) := by
    have hy1 : y₁ = finNext^[m] x₁ := hli (by rw [← hp, ← shiftInt_liftWord_pos])
    have hy2 : y₂ = finPrev^[m] x₂ := hli (by rw [← hq, ← shiftInt_liftWord_neg])
    have hne_s (t : ℕ) (ht : t ≤ m) : finNext^[t] x₁ ≠ finPrev^[t] x₂ := fun heq' ↦ by
      have htp : tilePrefixElem (liftWord w hne hcr x₁) (t : ℤ) =
          tilePrefixElem (liftWord w hne hcr x₂) (-(t : ℤ)) := by
        rw [tilePrefixElem_natCast, tilePrefixElem_neg_natCast, prefixElem_def, prefixElem_def]
        congr 1; exact List.ext_getElem (by simp) fun r hr _ ↦ by
          simpa [prefixWord_def] using
            eq_of_prefixWord_eq htw (lt_of_lt_of_le (by simpa using hr) ht)
      have hL1 : schottkyHom a b (tilePrefixElem (liftWord w hne hcr x₁) (t : ℤ))⁻¹ ''
          cyclicLiftGeodesic h w hne hcr x₁ = cyclicLiftGeodesic h w hne hcr (finNext^[t] x₁) := by
        rw [cyclicLiftGeodesic_def, image_inv_tilePrefixElem_poincareGeodesic',
          shiftInt_liftWord_pos]; rfl
      have hL2 : schottkyHom a b (tilePrefixElem (liftWord w hne hcr x₁) (t : ℤ))⁻¹ ''
          cyclicLiftGeodesic h w hne hcr x₂ = cyclicLiftGeodesic h w hne hcr (finPrev^[t] x₂) := by
        rw [htp, cyclicLiftGeodesic_def, image_inv_tilePrefixElem_poincareGeodesic',
          shiftInt_liftWord_neg]; rfl
      exact hx (cyclicLiftGeodesic_injective h hne hcr hprim
        (Set.image_injective.mpr (EquivLike.injective _) (by rw [hL1, hL2, heq'])))
    exact (show mkPair (hne_s m le_rfl) = mkPair hy from
      Subtype.ext (by simp [mkPair_val, hy1, hy2])) ▸ pairEquiv_of_chain finNext finPrev m hne_s
        fun t ht ↦ by
          have heq := eq_of_prefixWord_eq htw ht; rw [hpos_val, hneg_val] at heq
          exact Relation.EqvGen.rel _ _ (Or.inr ⟨finNext^[t] x₁, finPrev^[t + 1] x₂,
            fun h' ↦ FreeGroup.SignedGen.bar_ne_self _ (by rw [← heq]; simp [h']), heq,
            by simp [Function.iterate_succ_apply'], by simp [Function.iterate_succ_apply']⟩)
  have hmain (k₁ k₂ : Fin w.length) (hk : k₁ ≠ k₂)
      (h1 : schottkyHom a b g '' cyclicLiftGeodesic h w hne hcr i₁ =
        cyclicLiftGeodesic h w hne hcr k₁)
      (h2 : schottkyHom a b g '' cyclicLiftGeodesic h w hne hcr i₂ =
        cyclicLiftGeodesic h w hne hcr k₂) : pairEquiv w (mkPair hi) (mkPair hk) := by
    obtain ⟨p, hgp, hp⟩ := hex_shift i₁ k₁ h1; obtain ⟨q, hgq, hq⟩ := hex_shift i₂ k₂ h2
    have htw := congrArg FreeGroup.toWord (inv_injective (hgp.symm.trans hgq))
    cases p with
    | ofNat m => cases q with
      | ofNat n =>
        simp only [Int.ofNat_eq_natCast, tilePrefixElem_natCast, toWord_prefixElem] at htw
        obtain rfl : m = n := by simpa using congrArg List.length htw
        have hk1 : k₁ = finNext^[m] i₁ := hli (by rw [← hp, ← shiftInt_liftWord_pos]; rfl)
        have hk2 : k₂ = finNext^[m] i₂ := hli (by rw [← hq, ← shiftInt_liftWord_pos]; rfl)
        have hne_s (t : ℕ) (_ : t ≤ m) := (finNext_injective.iterate t).ne hi
        exact (show mkPair (hne_s m le_rfl) = mkPair hk from
          Subtype.ext (by simp [mkPair_val, hk1, hk2])) ▸ pairEquiv_of_chain finNext finNext m hne_s
            fun t ht ↦ Relation.EqvGen.rel _ _ (Or.inl ⟨finNext^[t] i₁, finNext^[t] i₂,
              hne_s t ht.le, by have e := eq_of_prefixWord_eq htw ht; rwa [hpos_val, hpos_val] at e,
              rfl, by simp [Function.iterate_succ_apply']⟩)
      | negSucc n =>
        rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) from rfl, Int.ofNat_eq_natCast,
          tilePrefixElem_natCast, tilePrefixElem_neg_natCast, toWord_prefixElem,
          toWord_prefixElem] at htw
        obtain rfl : m = n + 1 := by simpa using congrArg List.length htw
        exact hpos_neg i₁ i₂ k₁ k₂ hi hk (n + 1) hp hq htw
    | negSucc m => cases q with
      | ofNat n =>
        rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) from rfl, Int.ofNat_eq_natCast,
          tilePrefixElem_neg_natCast, tilePrefixElem_natCast, toWord_prefixElem,
          toWord_prefixElem] at htw
        obtain rfl : n = m + 1 := by simpa using (congrArg List.length htw).symm
        exact (show mkPair hi.symm = mkPair hi from Subtype.ext Sym2.eq_swap) ▸
          (show mkPair hk.symm = mkPair hk from Subtype.ext Sym2.eq_swap) ▸
          hpos_neg i₂ i₁ k₂ k₁ hi.symm hk.symm (m + 1) hq hp htw.symm
      | negSucc n =>
        rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) from rfl,
          show Int.negSucc n = -((n + 1 : ℕ) : ℤ) from rfl, tilePrefixElem_neg_natCast,
          tilePrefixElem_neg_natCast, toWord_prefixElem, toWord_prefixElem] at htw
        obtain rfl : m = n := by have := congrArg List.length htw; simp at this; omega
        have hk1 : k₁ = finPrev^[m + 1] i₁ := hli (by rw [← hp, ← shiftInt_liftWord_neg]; rfl)
        have hk2 : k₂ = finPrev^[m + 1] i₂ := hli (by rw [← hq, ← shiftInt_liftWord_neg]; rfl)
        have hne_s (t : ℕ) (_ : t ≤ m + 1) := (finPrev_injective.iterate t).ne hi
        exact (show mkPair (hne_s (m + 1) le_rfl) = mkPair hk from
          Subtype.ext (by simp [mkPair_val, hk1, hk2])) ▸ pairEquiv_of_chain finPrev finPrev (m + 1)
            hne_s fun t ht ↦ Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
              (Or.inl ⟨finPrev^[t + 1] i₁, finPrev^[t + 1] i₂, hne_s (t + 1) ht, by
                have e := eq_of_prefixWord_eq htw ht; rw [hneg_val, hneg_val] at e
                simpa using congrArg FreeGroup.SignedGen.bar e,
                rfl, by simp [Function.iterate_succ_apply']⟩))
  change s(_, _) = s(_, _) at hg
  exact (Sym2.eq_iff.mp hg).elim (fun ⟨h1, h2⟩ ↦ hmain j₁ j₂ hj h1 h2) fun ⟨h1, h2⟩ ↦
    (show mkPair hj.symm = mkPair hj from Subtype.ext Sym2.eq_swap) ▸ hmain j₂ j₁ hj.symm h1 h2

/-- **Geometric lift-intersection quotient equals combinatorial word self-intersection**: for any
rank-2 Schottky pair realizing boundary order `ord` and any primitive nonempty cyclically reduced
word `w`, `#(I_γ / ~) = wordSelfIntersection ord w`. -/
theorem schottkySelfIntersection_eq_wordSelfIntersection {a b : PoincareDisc ≃ᵢ PoincareDisc}
    (h : IsSchottkyPair a b) {ord : Fin 2 × Bool ≃ Fin 4} (hord : IsBoundaryOrder a b ord)
    {w : List (Fin 2 × Bool)} (hne : w ≠ []) (hcr : FreeGroup.IsCyclicallyReduced w)
    (hprim : ¬ Group.IsProperPower (FreeGroup.mk w)) :
    schottkySelfIntersection h w hne hcr = wordSelfIntersection ord w := by
  rw [schottkySelfIntersection_def, wordSelfIntersection_eq ord hne hcr]
  have hinj := cyclicLiftGeodesic_injective h hne hcr hprim
  have hlink_iff {i j : Fin w.length} (hij : i ≠ j) :
      (cyclicLiftGeodesic h w hne hcr i ∩ cyclicLiftGeodesic h w hne hcr j).Nonempty ↔
        IsChordLinking ord (liftWord w hne hcr i) (liftWord w hne hcr j) :=
    h.poincareGeodesic_inter_iff_isChordLinking hord
      (fun e ↦ hij (hinj (by simp [cyclicLiftGeodesic_def, e]))) fun e ↦ by
        have hsh := liftWord_shift_sub hne hcr j i 0; rw [zero_add, shiftInt_zero] at hsh
        exact revBi_shiftInt_ne (liftWord w hne hcr i) ((j.val : ℤ) - i.val) (by rw [hsh, ← e])
  have hmem (p : DistinctPair w.length) (hlink : isLinkingPair ord w hne hcr p) :
      Sym2.map (cyclicLiftGeodesic h w hne hcr) p.val ∈ cyclicLiftIntersections h w hne hcr := by
    rcases p with ⟨s, hs⟩; induction s using Sym2.ind with | _ i j =>
    have hij : i ≠ j := by simpa [Sym2.mk_isDiag_iff] using hs
    exact ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hinj.ne hij, (hlink_iff hij).mpr hlink, by rfl⟩
  have hrel_map {p q : DistinctPair w.length} (hpq : pairEquiv w p q) :
      ∃ g : FreeGroup (Fin 2), Sym2.map (fun L ↦ schottkyHom a b g '' L)
          (Sym2.map (cyclicLiftGeodesic h w hne hcr) p.val) =
        Sym2.map (cyclicLiftGeodesic h w hne hcr) q.val := by
    induction hpq with
    | rel _ _ hs => exact image_pairStep_cyclicLiftGeodesic h hne hcr hs
    | refl _ => exact ⟨1, sym2_map_schottkyHom_one _⟩
    | symm _ _ _ ih => obtain ⟨g, hg⟩ := ih; exact ⟨g⁻¹, by
        rw [← hg, sym2_map_schottkyHom_mul, inv_mul_cancel, sym2_map_schottkyHom_one]⟩
    | trans _ _ _ _ _ ih1 ih2 => obtain ⟨g₁, h1⟩ := ih1; obtain ⟨g₂, h2⟩ := ih2
                                 exact ⟨g₂ * g₁, by rw [← h2, ← h1, sym2_map_schottkyHom_mul]⟩
  let toQuot : {c : Quotient (pairEquivSetoid w) // isLinkingClass ord w hne hcr c} →
      Quotient (cyclicLiftOrbitSetoid h w hne hcr) := fun ⟨c, hc⟩ ↦
    Quotient.hrecOn c (fun p hp ↦ Quotient.mk _ ⟨_, hmem p hp⟩)
      (fun p q hpq ↦ Function.hfunext (propext <| by
          induction hpq with
          | rel _ _ hs => exact isLinkingPair_of_pairStep ord w hne hcr hs
          | refl _ => exact Iff.rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ h1 h2 => exact h1.trans h2)
        fun _ _ _ ↦ heq_of_eq (Quotient.sound (hrel_map hpq))) hc
  have hbij : Function.Bijective toQuot := ⟨by
    rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hEq
    induction c₁, c₂ using Quotient.ind₂ with | _ p₁ p₂ =>
    rcases p₁ with ⟨s₁, hs₁⟩; rcases p₂ with ⟨s₂, hs₂⟩
    induction s₁ using Sym2.ind with | _ i₁ i₂ =>
    induction s₂ using Sym2.ind with | _ j₁ j₂ =>
    obtain ⟨g, hg⟩ := Quotient.exact hEq
    exact Subtype.ext (Quotient.sound (pairEquiv_of_cyclicLiftOrbitRel h hne hcr hprim
      (by simpa [Sym2.mk_isDiag_iff] using hs₁) (by simpa [Sym2.mk_isDiag_iff] using hs₂) hg)),
    fun q ↦ by
      induction q using Quotient.ind with | _ p =>
      rcases p with ⟨s, L₁, ⟨i, rfl⟩, L₂, ⟨j, rfl⟩, hneL, hinter, rfl⟩
      have hij : i ≠ j := fun e ↦ hneL (congrArg _ e)
      exact ⟨⟨Quotient.mk (pairEquivSetoid w) (mkPair hij), (hlink_iff hij).mp hinter⟩,
        congrArg (Quotient.mk _) (Subtype.ext rfl)⟩⟩
  exact (Nat.card_congr (Equiv.ofBijective toQuot hbij)).symm

/-- Curve-level self-intersection identity: `#(I_γ / ~) = curveSelfIntersection ord γ` for the
unoriented primitive curve `γ = mkCurve (FreeGroup.mk w)`. -/
theorem schottkySelfIntersection_eq_curveSelfIntersection {a b : PoincareDisc ≃ᵢ PoincareDisc}
    (h : IsSchottkyPair a b) {ord : Fin 2 × Bool ≃ Fin 4} (hord : IsBoundaryOrder a b ord)
    {w : List (Fin 2 × Bool)} (hne : w ≠ []) (hcr : FreeGroup.IsCyclicallyReduced w)
    (hprim : ¬ Group.IsProperPower (FreeGroup.mk w)) :
    schottkySelfIntersection h w hne hcr =
      curveSelfIntersection ord (mkCurve (FreeGroup.mk w)) := by
  rw [schottkySelfIntersection_eq_wordSelfIntersection h hord hne hcr hprim,
    curveSelfIntersection_mk_of_isCyclicallyReduced ord hcr]
end LiftIntersectionQuotient
end TauCeti.PoincareDisc
