/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickEdge

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Cell-Local 5-Patch $C^2$ Skeleton Frame Model

This module completes the cell-local 5-patch `C²` skeleton frame model built atop `WickEdge`:
- 5-patch overlap gluing of `(frameA, frameB)` on `inFrame`,
- collar cutoff `frameEta` and complete cell model `cellModel` / `cellModelPolar`,
- boundary-edge matching (`cellModel_eq_edgeB/R/T/L`), inner unitary winding
  (`cellModel_eq_inner`), amplitude bounds (`norm_cellModel_bounds`), `C²` regularity
  (`contDiffAt_cellModelPolar`), and the `g₁'`-free polar `∂̄` bound
  (`norm_conjWirtingerDeriv_cellModelPolar_le`).
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter Function Metric Real
open scoped ComplexConjugate Topology ENNReal NNReal

namespace Complex.WickFrame

open Complex.WickDbar Complex.WickCutoff Complex.WickComplex Complex.WickDyadic
open PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickEdge

/-! ### Section 4: 5-Patch Frame Geometry, Overlap Gluing, and `cellModel` -/

/-- Centered complex coordinate `ζ(x, y) = (x - xc) + i y`. -/
def frameZeta (xc : ℝ) (p : ℝ × ℝ) : ℂ := ((p.1 - xc : ℝ) : ℂ) + (p.2 : ℂ) * I

/-- SW ray vector `vSW = (-1 - xc) - i`. -/
def frameVSW (xc : ℝ) : ℂ := ((-1 - xc : ℝ) : ℂ) - I

/-- Unit SW direction `uSW = vSW / ‖vSW‖`. -/
def frameUSW (xc : ℝ) : ℂ := frameVSW xc / (‖frameVSW xc‖ : ℂ)

/-- Rotated coordinate `rot(x, y) = -ζ(x, y) * conj(uSW)`, whose negative real ray points
strictly through the SW corner `(-1, -1)`. -/
def frameRot (xc : ℝ) (p : ℝ × ℝ) : ℂ := -frameZeta xc p * conj (frameUSW xc)

/-- Unitary winding factor `(-rot(x, y) / ‖ζ(x, y)‖)^w`. -/
def frameUnitPow (xc : ℝ) (w : ℤ) (p : ℝ × ℝ) : ℂ :=
  (-frameRot xc p / (‖frameZeta xc p‖ : ℂ)) ^ w

lemma norm_frameVSW_pos (xc : ℝ) : 0 < ‖frameVSW xc‖ := by
  rw [norm_pos_iff]
  intro h0
  have him := congrArg Complex.im h0
  simp [frameVSW] at him

lemma norm_frameUSW (xc : ℝ) : ‖frameUSW xc‖ = 1 := by
  unfold frameUSW
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_frameVSW_pos xc).ne']

lemma norm_frameRot (xc : ℝ) (p : ℝ × ℝ) : ‖frameRot xc p‖ = ‖frameZeta xc p‖ := by
  unfold frameRot
  rw [norm_mul, norm_neg, RCLike.norm_conj, norm_frameUSW, mul_one]

lemma norm_frameUnitPow {xc : ℝ} {w : ℤ} {p : ℝ × ℝ} (hζ : frameZeta xc p ≠ 0) :
    ‖frameUnitPow xc w p‖ = 1 := by
  unfold frameUnitPow
  rw [norm_zpow, norm_div, norm_neg, norm_frameRot, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), div_self (norm_pos_iff.mpr hζ).ne', one_zpow]

lemma frameRot_re_mul_norm (xc : ℝ) (p : ℝ × ℝ) :
    (frameRot xc p).re * ‖frameVSW xc‖ = (p.1 - xc) * (1 + xc) + p.2 := by
  have hpos := (norm_frameVSW_pos xc).ne'
  have h1 : frameRot xc p * (‖frameVSW xc‖ : ℂ) = -frameZeta xc p * conj (frameVSW xc) := by
    unfold frameRot frameUSW
    rw [map_div₀, Complex.conj_ofReal]
    have hc : (‖frameVSW xc‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos
    field_simp [hc]
  have hre : (frameRot xc p).re * ‖frameVSW xc‖ =
      (-frameZeta xc p * conj (frameVSW xc)).re := by
    simpa [Complex.mul_re] using congrArg Complex.re h1
  rw [hre]
  simp only [frameZeta, frameVSW, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
    Complex.I_im]
  ring

lemma frameRot_im_mul_norm (xc : ℝ) (p : ℝ × ℝ) :
    (frameRot xc p).im * ‖frameVSW xc‖ = -(p.1 - xc) + p.2 * (1 + xc) := by
  have hpos := (norm_frameVSW_pos xc).ne'
  have h1 : frameRot xc p * (‖frameVSW xc‖ : ℂ) = -frameZeta xc p * conj (frameVSW xc) := by
    unfold frameRot frameUSW
    rw [map_div₀, Complex.conj_ofReal]
    have hc : (‖frameVSW xc‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos
    field_simp [hc]
  have him : (frameRot xc p).im * ‖frameVSW xc‖ =
      (-frameZeta xc p * conj (frameVSW xc)).im := by
    simpa [Complex.mul_im] using congrArg Complex.im h1
  rw [him]
  simp only [frameZeta, frameVSW, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
    Complex.I_im]
  ring

/-- Open frame collar `Ω_frame = (-17/16, 17/16)² ∩ {max |x| |y| > 13/16}`. -/
def inFrame (p : ℝ × ℝ) : Prop :=
  |p.1| < 17 / 16 ∧ |p.2| < 17 / 16 ∧ 13 / 16 < max |p.1| |p.2|

private lemma norm_frameZeta_gt_quarter {xc : ℝ} {p : ℝ × ℝ}
    (hxc1 : -1 / 2 ≤ xc) (hxc2 : xc ≤ 0) (hf : inFrame p) :
    1 / 4 < ‖frameZeta xc p‖ := by
  have hre : |p.1 - xc| ≤ ‖frameZeta xc p‖ := by
    have := Complex.abs_re_le_norm (frameZeta xc p)
    simpa [frameZeta] using this
  have him : |p.2| ≤ ‖frameZeta xc p‖ := by
    have := Complex.abs_im_le_norm (frameZeta xc p)
    simpa [frameZeta] using this
  rcases lt_max_iff.mp hf.2.2 with hx | hy
  · rcases lt_or_ge p.1 0 with hneg | hnn
    · rw [abs_of_neg hneg] at hx
      have : 5 / 16 < -(p.1 - xc) := by linarith
      have : 5 / 16 < |p.1 - xc| := lt_of_lt_of_le this (neg_le_abs _)
      linarith
    · rw [abs_of_nonneg hnn] at hx
      have : 13 / 16 < p.1 - xc := by linarith
      have : 13 / 16 < |p.1 - xc| := lt_of_lt_of_le this (le_abs_self _)
      linarith
  · linarith

/-- Southwest corner open patch covering the cut corner of `inFrame`. -/
def patchSW (p : ℝ × ℝ) : Prop := p.1 < -1 / 2 ∧ p.2 < -1 / 2

/-- Bottom open patch of `inFrame`. -/
def patchB (p : ℝ × ℝ) : Prop := -9 / 16 < p.1 ∧ p.1 < 17 / 16 ∧ -17 / 16 < p.2 ∧ p.2 < -13 / 16

/-- Right open patch of `inFrame`. -/
def patchR (p : ℝ × ℝ) : Prop := 13 / 16 < p.1 ∧ p.1 < 17 / 16 ∧ -17 / 16 < p.2 ∧ p.2 < 17 / 16

/-- Top open patch of `inFrame`. -/
def patchT (p : ℝ × ℝ) : Prop := -17 / 16 < p.1 ∧ p.1 < 17 / 16 ∧ 13 / 16 < p.2 ∧ p.2 < 17 / 16

/-- Left open patch of `inFrame`. -/
def patchL (p : ℝ × ℝ) : Prop := -17 / 16 < p.1 ∧ p.1 < -13 / 16 ∧ -9 / 16 < p.2 ∧ p.2 < 17 / 16

private lemma neg_frameRot_slitPlane_of_patchSW {xc : ℝ} {p : ℝ × ℝ}
    (hxc1 : -1 / 2 ≤ xc) (h : patchSW p) : -frameRot xc p ∈ Complex.slitPlane := by
  left
  rw [Complex.neg_re, neg_pos]
  have hmul := frameRot_re_mul_norm xc p
  have hpos := norm_frameVSW_pos xc
  have hneg : (p.1 - xc) * (1 + xc) + p.2 < 0 := by nlinarith [h.1, h.2]
  nlinarith

private lemma frameRot_im_neg_of_patchB {xc : ℝ} {p : ℝ × ℝ}
    (hxc1 : -1 / 2 ≤ xc) (hxc2 : xc ≤ 0) (h : patchB p) : (frameRot xc p).im < 0 := by
  have hmul := frameRot_im_mul_norm xc p
  have hpos := norm_frameVSW_pos xc
  have hneg : -(p.1 - xc) + p.2 * (1 + xc) < 0 := by nlinarith [h.1, h.2.2.1, h.2.2.2]
  nlinarith

private lemma frameRot_im_pos_of_patchL {xc : ℝ} {p : ℝ × ℝ}
    (hxc1 : -1 / 2 ≤ xc) (h : patchL p) : 0 < (frameRot xc p).im := by
  have hmul := frameRot_im_mul_norm xc p
  have hpos := norm_frameVSW_pos xc
  have hgt : 0 < -(p.1 - xc) + p.2 * (1 + xc) := by nlinarith [h.2.1, h.2.2.1]
  nlinarith

private lemma frameRot_slitPlane_of_patchR {xc : ℝ} {p : ℝ × ℝ}
    (hxc1 : -1 / 2 ≤ xc) (hxc2 : xc ≤ 0) (h : patchR p) : frameRot xc p ∈ Complex.slitPlane := by
  by_cases him : (frameRot xc p).im = 0
  · left
    have hre := frameRot_re_mul_norm xc p
    have him' := frameRot_im_mul_norm xc p
    rw [him, zero_mul] at him'
    have hpos := norm_frameVSW_pos xc
    have hy : 0 < p.2 := by nlinarith [h.1]
    have hgt : 0 < (p.1 - xc) * (1 + xc) + p.2 := by nlinarith [h.1]
    nlinarith
  · exact Or.inr him

private lemma frameRot_slitPlane_of_patchT {xc : ℝ} {p : ℝ × ℝ}
    (hxc1 : -1 / 2 ≤ xc) (h : patchT p) : frameRot xc p ∈ Complex.slitPlane := by
  by_cases him : (frameRot xc p).im = 0
  · left
    have hre := frameRot_re_mul_norm xc p
    have him' := frameRot_im_mul_norm xc p
    rw [him, zero_mul] at him'
    have hpos := norm_frameVSW_pos xc
    have hx : 0 < p.1 - xc := by nlinarith [h.2.2.1]
    have hgt : 0 < (p.1 - xc) * (1 + xc) + p.2 := by nlinarith [h.2.2.1]
    nlinarith
  · exact Or.inr him

/-- Frame real `L_S`-coefficient `a_S(x, y)` on `inFrame`. -/
def frameA (s : CellFrameSpec) (p : ℝ × ℝ) : ℝ :=
  if p.1 < -1 / 2 ∧ p.2 < -1 / 2 then boolBit s.lSW
  else if p.2 < -13 / 16 then sideAB s p.1
  else if 13 / 16 < p.1 then sideAR s p.2
  else if 13 / 16 < p.2 then sideAT s p.1
  else sideAL s p.2

/-- Frame imaginary phase `b_S(x, y)` on `inFrame`. -/
def frameB (s : CellFrameSpec) (p : ℝ × ℝ) : ℝ :=
  if p.1 < -1 / 2 ∧ p.2 < -1 / 2 then -(s.winding : ℝ) * (-frameRot s.xc p).arg
  else if p.2 < -13 / 16 then sideBB s p.1 - (s.winding : ℝ) * ((frameRot s.xc p).arg + π)
  else if 13 / 16 < p.1 then sideBR s p.2 - (s.winding : ℝ) * ((frameRot s.xc p).arg + π)
  else if 13 / 16 < p.2 then sideBT s p.1 - (s.winding : ℝ) * ((frameRot s.xc p).arg + π)
  else sideBL s p.2 - (s.winding : ℝ) * ((frameRot s.xc p).arg + π)

lemma frameA_mem_Icc (s : CellFrameSpec) (p : ℝ × ℝ) : 0 ≤ frameA s p ∧ frameA s p ≤ 1 := by
  unfold frameA
  split_ifs
  · exact boolBit_mem_Icc _
  · exact sideAB_mem_Icc _ _
  · exact sideAR_mem_Icc _ _
  · exact sideAT_mem_Icc _ _
  · exact sideAL_mem_Icc _ _

lemma abs_frameB_le {s : CellFrameSpec} (h : s.Valid) (p : ℝ × ℝ) : |frameB s p| ≤ 88 := by
  have hw : |(s.winding : ℝ)| ≤ 5 := by exact_mod_cast s.abs_winding_le h
  have harg_neg : |(-frameRot s.xc p).arg| ≤ π :=
    abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  have harg_pos : |(frameRot s.xc p).arg + π| ≤ 2 * π := by
    have h1 := Complex.neg_pi_lt_arg (frameRot s.xc p)
    have h2 := Complex.arg_le_pi (frameRot s.xc p)
    rw [abs_le]; constructor <;> linarith
  have hwm : |(s.winding : ℝ) * ((frameRot s.xc p).arg + π)| ≤ 10 * π := by
    rw [abs_mul]
    calc |(s.winding : ℝ)| * |(frameRot s.xc p).arg + π|
        ≤ 5 * (2 * π) := mul_le_mul hw harg_pos (abs_nonneg _) (by norm_num)
      _ = 10 * π := by ring
  unfold frameB
  split_ifs
  · rw [abs_mul, abs_neg]
    have : |(s.winding : ℝ)| * |(-frameRot s.xc p).arg| ≤ 5 * π :=
      mul_le_mul hw harg_neg (abs_nonneg _) (by norm_num)
    linarith [Real.pi_lt_four]
  · have := abs_sub (sideBB s p.1) ((s.winding : ℝ) * ((frameRot s.xc p).arg + π))
    linarith [abs_sideBB_le h p.1, Real.pi_lt_four]
  · have := abs_sub (sideBR s p.2) ((s.winding : ℝ) * ((frameRot s.xc p).arg + π))
    linarith [abs_sideBR_le h p.2, Real.pi_lt_four]
  · have := abs_sub (sideBT s p.1) ((s.winding : ℝ) * ((frameRot s.xc p).arg + π))
    linarith [abs_sideBT_le h p.1, Real.pi_lt_four]
  · have := abs_sub (sideBL s p.2) ((s.winding : ℝ) * ((frameRot s.xc p).arg + π))
    linarith [abs_sideBL_le h p.2, Real.pi_lt_four]

/-! Exact patch-identity lemmas showing `(frameA, frameB)` equals its smooth formula on EVERY
point of each of the five open patches. -/

lemma frame_eq_on_patchSW (s : CellFrameSpec) {p : ℝ × ℝ} (hp : patchSW p) :
    frameA s p = boolBit s.lSW ∧ frameB s p = -(s.winding : ℝ) * (-frameRot s.xc p).arg := by
  simp [frameA, frameB, hp.1, hp.2]

lemma frame_eq_on_patchB {s : CellFrameSpec} (h : s.Valid) {p : ℝ × ℝ} (hp : patchB p) :
    frameA s p = sideAB s p.1 ∧
      frameB s p = sideBB s p.1 - (s.winding : ℝ) * ((frameRot s.xc p).arg + π) := by
  unfold frameA frameB
  by_cases hx : p.1 < -1 / 2
  · have hy : p.2 < -1 / 2 := by linarith [hp.2.2.2]
    simp only [hx, hy, and_self, ↓reduceIte]
    have him := frameRot_im_neg_of_patchB h.2.2.2.2.2.1 h.2.2.2.2.2.2 hp
    have harg := Complex.arg_neg_eq_arg_add_pi_of_im_neg him
    rw [sideAB_le_neg_half s hx.le, sideBB_le_neg_half s hx.le, harg]; simp
  · simp [hx, hp.2.2.2]

lemma frame_eq_on_patchR (s : CellFrameSpec) {p : ℝ × ℝ} (hp : patchR p) :
    frameA s p = sideAR s p.2 ∧
      frameB s p = sideBR s p.2 - (s.winding : ℝ) * ((frameRot s.xc p).arg + π) := by
  unfold frameA frameB
  have hx1 : ¬ (p.1 < -1 / 2) := by linarith [hp.1]
  simp only [hx1, false_and, ↓reduceIte]
  by_cases hy : p.2 < -13 / 16
  · simp only [hy, ↓reduceIte]
    rw [sideAB_ge_half s (by linarith [hp.1]), sideAR_le_neg_half s (by linarith),
      sideBB_ge_half s (by linarith [hp.1]), sideBR_le_neg_half s (by linarith)]
    exact ⟨rfl, rfl⟩
  · simp [hy, hp.1]

lemma frame_eq_on_patchT (s : CellFrameSpec) {p : ℝ × ℝ} (hp : patchT p) :
    frameA s p = sideAT s p.1 ∧
      frameB s p = sideBT s p.1 - (s.winding : ℝ) * ((frameRot s.xc p).arg + π) := by
  unfold frameA frameB
  have hy1 : ¬ (p.2 < -1 / 2) := by linarith [hp.2.2.1]
  have hy2 : ¬ (p.2 < -13 / 16) := by linarith [hp.2.2.1]
  simp only [hy1, and_false, hy2, ↓reduceIte]
  by_cases hx : 13 / 16 < p.1
  · simp only [hx, ↓reduceIte]
    rw [sideAR_ge_half s (by linarith [hp.2.2.1]), sideAT_ge_three_quarters s (by linarith),
      sideBR_ge_half s (by linarith [hp.2.2.1]), sideBT_ge_three_quarters s (by linarith)]
    exact ⟨rfl, rfl⟩
  · simp [hx, hp.2.2.1]

lemma frame_eq_on_patchL {s : CellFrameSpec} (h : s.Valid) {p : ℝ × ℝ} (hp : patchL p) :
    frameA s p = sideAL s p.2 ∧
      frameB s p = sideBL s p.2 - (s.winding : ℝ) * ((frameRot s.xc p).arg + π) := by
  unfold frameA frameB
  have hx_lt : p.1 < -1 / 2 := by linarith [hp.2.1]
  have hx_not_gt : ¬ (13 / 16 < p.1) := by linarith [hp.2.1]
  by_cases hy : p.2 < -1 / 2
  · simp only [hx_lt, hy, and_self, ↓reduceIte]
    have him := frameRot_im_pos_of_patchL h.2.2.2.2.2.1 hp
    have harg := Complex.arg_neg_eq_arg_sub_pi_of_im_pos him
    rw [sideAL_le_neg_half s hy.le, sideBL_le_neg_half s hy.le, harg]
    exact ⟨rfl, by ring⟩
  · have hy2 : ¬ (p.2 < -13 / 16) := by linarith
    simp only [hy, and_false, hy2, hx_not_gt, ↓reduceIte]
    by_cases hyt : 13 / 16 < p.2
    · simp only [hyt, ↓reduceIte]
      rw [sideAT_le_neg_three_quarters s (by linarith [hp.2.1]),
        sideAL_ge_half s (by linarith),
        sideBT_le_neg_three_quarters s (by linarith [hp.2.1]),
        sideBL_ge_half s (by linarith)]
      exact ⟨rfl, rfl⟩
    · simp [hyt]

private lemma inFrame_mem_patches {p : ℝ × ℝ} (hf : inFrame p) :
    patchSW p ∨ patchB p ∨ patchR p ∨ patchT p ∨ patchL p := by
  have hx := abs_lt.mp hf.1
  have hy := abs_lt.mp hf.2.1
  rcases lt_max_iff.mp hf.2.2 with hxm | hym
  · rcases lt_or_ge p.1 0 with hneg | hnn
    · rw [abs_of_neg hneg] at hxm
      by_cases hy2 : p.2 < -1 / 2
      · exact Or.inl ⟨by linarith, hy2⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, by linarith, hy.2⟩)))
    · rw [abs_of_nonneg hnn] at hxm
      exact Or.inr (Or.inr (Or.inl ⟨hxm, hx.2, by linarith, hy.2⟩))
  · rcases lt_or_ge p.2 0 with hneg | hnn
    · rw [abs_of_neg hneg] at hym
      by_cases hx2 : p.1 < -1 / 2
      · exact Or.inl ⟨hx2, by linarith⟩
      · exact Or.inr (Or.inl ⟨by linarith, hx.2, by linarith, by linarith⟩)
    · rw [abs_of_nonneg hnn] at hym
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, hx.2, hym, hy.2⟩)))

/-- Smooth `C²` 1D transition pin: `1` for `u ≤ 7/8`, `0` for `u ≥ 15/16`. -/
def framePin (u : ℝ) : ℝ := quinticStep (16 * (u - 7 / 8))

@[simp] lemma framePin_of_le {u : ℝ} (hu : u ≤ 7 / 8) : framePin u = 1 :=
  quinticStep_of_nonpos (by linarith)

@[simp] lemma framePin_of_ge {u : ℝ} (hu : 15 / 16 ≤ u) : framePin u = 0 :=
  quinticStep_of_one_le (by linarith)

lemma framePin_mem_Icc (u : ℝ) : 0 ≤ framePin u ∧ framePin u ≤ 1 := quinticStep_mem_Icc _

lemma contDiff_framePin : ContDiff ℝ 2 framePin :=
  contDiff_quinticStep.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

lemma abs_deriv_framePin_le (u : ℝ) : |deriv framePin u| ≤ 32 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 16 * (t - 7 / 8)) 16 u := by
    simpa using ((hasDerivAt_id u).sub_const (7 / 8 : ℝ)).const_mul (16 : ℝ)
  have hd := (hasDerivAt_quinticStep (16 * (u - 7 / 8))).comp u hlin
  change |deriv (quinticStep ∘ fun t : ℝ ↦ 16 * (t - 7 / 8)) u| ≤ 32
  rw [hd.deriv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  linarith [abs_quinticStepDeriv_le (16 * (u - 7 / 8))]

/-- Smooth `C²` square collar cutoff: `0` on `[-7/8, 7/8]²`, `1` on `{max |x| |y| ≥ 15/16}`. -/
def frameEta (p : ℝ × ℝ) : ℝ :=
  1 - framePin p.1 * framePin (-p.1) * framePin p.2 * framePin (-p.2)

lemma frameEta_mem_Icc (p : ℝ × ℝ) : 0 ≤ frameEta p ∧ frameEta p ≤ 1 := by
  have h1 := framePin_mem_Icc p.1
  have h2 := framePin_mem_Icc (-p.1)
  have h3 := framePin_mem_Icc p.2
  have h4 := framePin_mem_Icc (-p.2)
  have h12_nn : 0 ≤ framePin p.1 * framePin (-p.1) := mul_nonneg h1.1 h2.1
  have h34_nn : 0 ≤ framePin p.2 * framePin (-p.2) := mul_nonneg h3.1 h4.1
  have hprod0 : 0 ≤ framePin p.1 * framePin (-p.1) * framePin p.2 * framePin (-p.2) := by
    nlinarith [mul_nonneg h12_nn h34_nn]
  have hprod1 : framePin p.1 * framePin (-p.1) * framePin p.2 * framePin (-p.2) ≤ 1 := by
    have h12 : framePin p.1 * framePin (-p.1) ≤ 1 := by nlinarith
    have h34 : framePin p.2 * framePin (-p.2) ≤ 1 := by nlinarith
    nlinarith
  unfold frameEta; constructor <;> linarith

lemma frameEta_eq_zero {p : ℝ × ℝ} (hp : max |p.1| |p.2| ≤ 7 / 8) : frameEta p = 0 := by
  have hx := abs_le.mp (le_trans (le_max_left _ _) hp)
  have hy := abs_le.mp (le_trans (le_max_right _ _) hp)
  unfold frameEta
  rw [framePin_of_le hx.2, framePin_of_le (by linarith [hx.1]),
    framePin_of_le hy.2, framePin_of_le (by linarith [hy.1])]
  ring

lemma frameEta_eq_one {p : ℝ × ℝ} (hp : 15 / 16 ≤ max |p.1| |p.2|) : frameEta p = 1 := by
  unfold frameEta
  rcases le_max_iff.mp hp with hx | hy
  · rcases le_or_gt 0 p.1 with hnn | hneg
    · rw [abs_of_nonneg hnn] at hx; rw [framePin_of_ge hx]; ring
    · rw [abs_of_neg hneg] at hx; rw [framePin_of_ge hx]; ring
  · rcases le_or_gt 0 p.2 with hnn | hneg
    · rw [abs_of_nonneg hnn] at hy; rw [framePin_of_ge hy]; ring
    · rw [abs_of_neg hneg] at hy; rw [framePin_of_ge hy]; ring

lemma contDiff_frameEta : ContDiff ℝ 2 frameEta := by
  unfold frameEta
  have h1 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ framePin p.1) := contDiff_framePin.comp contDiff_fst
  have h2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ framePin (-p.1)) :=
    contDiff_framePin.comp contDiff_fst.neg
  have h3 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ framePin p.2) := contDiff_framePin.comp contDiff_snd
  have h4 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ framePin (-p.2)) :=
    contDiff_framePin.comp contDiff_snd.neg
  exact contDiff_const.sub (((h1.mul h2).mul h3).mul h4)

/-- Complete cell-local 5-patch `C²` model on `(-17/16, 17/16)² \ {(xc, 0)}`. -/
def cellModel (s : CellFrameSpec) (wS : ℂ) (p : ℝ × ℝ) (w : ℂ) : ℂ :=
  frameUnitPow s.xc s.winding p *
    if 13 / 16 < max |p.1| |p.2| then
      cexp ((frameEta p : ℂ) * ((frameA s p : ℂ) * smallLog wS w + I * (frameB s p : ℂ)))
    else 1

lemma cellModel_eq_inner (s : CellFrameSpec) (wS : ℂ) {p : ℝ × ℝ} (w : ℂ)
    (hp : max |p.1| |p.2| ≤ 7 / 8) :
    cellModel s wS p w = frameUnitPow s.xc s.winding p := by
  unfold cellModel
  split_ifs
  · rw [frameEta_eq_zero hp]; simp
  · rw [mul_one]

private lemma frameUnitPow_mul_cexp_neg_arg {xc : ℝ} {m : ℤ} {p : ℝ × ℝ}
    (hζ : frameZeta xc p ≠ 0) :
    frameUnitPow xc m p * cexp (I * (-(m : ℝ) * (-frameRot xc p).arg : ℝ)) = 1 := by
  have hne : -frameRot xc p ≠ 0 := by
    rw [ne_eq, ← norm_eq_zero, norm_neg, norm_frameRot]
    exact norm_pos_iff.mpr hζ |>.ne'
  have hnorm : ‖-frameRot xc p‖ = ‖frameZeta xc p‖ := by rw [norm_neg, norm_frameRot]
  have hunit : -frameRot xc p / (‖frameZeta xc p‖ : ℂ) = cexp (I * ((-frameRot xc p).arg : ℂ)) := by
    have hpolar := Complex.norm_mul_exp_arg_mul_I (-frameRot xc p)
    rw [hnorm] at hpolar
    have hn0 : (‖frameZeta xc p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hζ).ne'
    calc -frameRot xc p / (‖frameZeta xc p‖ : ℂ)
        = (‖frameZeta xc p‖ : ℂ) * cexp (((-frameRot xc p).arg : ℂ) * I) /
            (‖frameZeta xc p‖ : ℂ) := by rw [hpolar]
      _ = cexp (((-frameRot xc p).arg : ℂ) * I) := by field_simp [hn0]
      _ = cexp (I * ((-frameRot xc p).arg : ℂ)) := by rw [mul_comm]
  unfold frameUnitPow
  rw [hunit, ← Complex.exp_int_mul, ← Complex.exp_add]
  have hz : (m : ℂ) * (I * ((-frameRot xc p).arg : ℂ)) +
      I * ((-(m : ℝ) * (-frameRot xc p).arg : ℝ) : ℂ) = 0 := by push_cast; ring
  rw [hz, Complex.exp_zero]

private lemma frameUnitPow_mul_cexp_arg_add_pi {xc : ℝ} {m : ℤ} {p : ℝ × ℝ}
    (hζ : frameZeta xc p ≠ 0) :
    frameUnitPow xc m p * cexp (I * (-(m : ℝ) * ((frameRot xc p).arg + π) : ℝ)) = 1 := by
  have hne : frameRot xc p ≠ 0 := by
    rw [ne_eq, ← norm_eq_zero, norm_frameRot]
    exact norm_pos_iff.mpr hζ |>.ne'
  have hpolar := Complex.norm_mul_exp_arg_mul_I (frameRot xc p)
  rw [norm_frameRot] at hpolar
  have hn0 : (‖frameZeta xc p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hζ).ne'
  have hunit : -frameRot xc p / (‖frameZeta xc p‖ : ℂ) =
      cexp (I * (((frameRot xc p).arg + π : ℝ) : ℂ)) := by
    calc -frameRot xc p / (‖frameZeta xc p‖ : ℂ)
        = -((‖frameZeta xc p‖ : ℂ) * cexp (((frameRot xc p).arg : ℂ) * I)) /
            (‖frameZeta xc p‖ : ℂ) := by rw [hpolar]
      _ = -cexp (((frameRot xc p).arg : ℂ) * I) := by field_simp [hn0]
      _ = cexp (π * I) * cexp (((frameRot xc p).arg : ℂ) * I) := by rw [Complex.exp_pi_mul_I]; ring
      _ = cexp (I * (((frameRot xc p).arg + π : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
  unfold frameUnitPow
  rw [hunit, ← Complex.exp_int_mul, ← Complex.exp_add]
  have hz : (m : ℂ) * (I * (((frameRot xc p).arg + π : ℝ) : ℂ)) +
      I * ((-(m : ℝ) * ((frameRot xc p).arg + π) : ℝ) : ℂ) = 0 := by push_cast; ring
  rw [hz, Complex.exp_zero]

private lemma cellModel_eq_collar {s : CellFrameSpec} (h : s.Valid) (wS w : ℂ) {p : ℝ × ℝ}
    (hf : inFrame p) (hmax : 15 / 16 ≤ max |p.1| |p.2|) :
    cellModel s wS p w = frameUnitPow s.xc s.winding p *
      cexp ((frameA s p : ℂ) * smallLog wS w + I * (frameB s p : ℂ)) ∧
    frameZeta s.xc p ≠ 0 := by
  have hζ : frameZeta s.xc p ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num)
    (norm_frameZeta_gt_quarter h.2.2.2.2.2.1 h.2.2.2.2.2.2 hf))
  have h13 : 13 / 16 < max |p.1| |p.2| := by linarith
  refine ⟨?_, hζ⟩
  unfold cellModel
  simp only [h13, ↓reduceIte]
  rw [frameEta_eq_one hmax, Complex.ofReal_one, one_mul]

/-- On the bottom collar `y ≤ -15/16` (with `|x| ≤ 1, |y| ≤ 1`), `cellModel` matches the
bottom edge formula identically. -/
lemma cellModel_eq_edgeB {s : CellFrameSpec} (h : s.Valid) (wS w : ℂ) {p : ℝ × ℝ}
    (hx : |p.1| ≤ 1) (hy_lo : -1 ≤ p.2) (hy_hi : p.2 ≤ -15 / 16) :
    cellModel s wS p w =
      cexp ((sideAB s p.1 : ℂ) * (smallLog wS w + (s.kB : ℂ) * (2 * π * I))) := by
  have hmax : 15 / 16 ≤ max |p.1| |p.2| := by
    have : 15 / 16 ≤ |p.2| := by rw [abs_of_neg (by linarith)]; linarith
    exact this.trans (le_max_right _ _)
  have hf : inFrame p := ⟨by linarith, by rw [abs_of_neg (by linarith)]; linarith, by linarith⟩
  obtain ⟨hcol, hζ⟩ := cellModel_eq_collar h wS w hf hmax
  rw [hcol]
  by_cases hsw : p.1 < -1 / 2
  · obtain ⟨hA, hB⟩ := frame_eq_on_patchSW s ⟨hsw, by linarith⟩
    rw [hA, hB, Complex.exp_add, ← mul_assoc, mul_comm (frameUnitPow _ _ _), mul_assoc,
      frameUnitPow_mul_cexp_neg_arg hζ, mul_one, ← sideAB_le_neg_half s hsw.le]
    have hb0 := sideBB_le_neg_half s hsw.le
    have := cexp_side_eq_edge (sideAB s p.1) s.kB s.cB (smallLog wS w)
    change cexp ((sideAB s p.1 : ℂ) * smallLog wS w + I * (sideBB s p.1 : ℂ)) = _ at this
    rw [hb0] at this; simpa using this
  · obtain ⟨hA, hB⟩ := frame_eq_on_patchB h (p := p) ⟨by linarith, by linarith [(abs_le.mp hx).2],
      by linarith, by linarith⟩
    rw [hA, hB]
    have hsplit : (sideAB s p.1 : ℂ) * smallLog wS w +
        I * ((sideBB s p.1 - (s.winding : ℝ) * ((frameRot s.xc p).arg + π) : ℝ) : ℂ) =
        ((sideAB s p.1 : ℂ) * smallLog wS w + I * (sideBB s p.1 : ℂ)) +
          I * ((-(s.winding : ℝ) * ((frameRot s.xc p).arg + π) : ℝ) : ℂ) := by push_cast; ring
    rw [hsplit, Complex.exp_add, ← mul_assoc, mul_comm (frameUnitPow _ _ _), mul_assoc,
      frameUnitPow_mul_cexp_arg_add_pi hζ, mul_one]
    exact cexp_side_eq_edge (sideAB s p.1) s.kB s.cB (smallLog wS w)

/-- On the right collar `x ≥ 15/16` (with `|x| ≤ 1, |y| ≤ 1`), `cellModel` matches the
right edge formula identically. -/
lemma cellModel_eq_edgeR {s : CellFrameSpec} (h : s.Valid) (wS w : ℂ) {p : ℝ × ℝ}
    (hx_lo : 15 / 16 ≤ p.1) (hx_hi : p.1 ≤ 1) (hy : |p.2| ≤ 1) :
    cellModel s wS p w =
      cexp ((sideAR s p.2 : ℂ) * (smallLog wS w + (s.kR : ℂ) * (2 * π * I))) := by
  have hmax : 15 / 16 ≤ max |p.1| |p.2| := by
    have : 15 / 16 ≤ |p.1| := by rw [abs_of_pos (by linarith)]; linarith
    exact this.trans (le_max_left _ _)
  have hf : inFrame p := ⟨by rw [abs_of_pos (by linarith)]; linarith, by linarith, by linarith⟩
  obtain ⟨hcol, hζ⟩ := cellModel_eq_collar h wS w hf hmax
  rw [hcol]
  obtain ⟨hA, hB⟩ := frame_eq_on_patchR s (p := p) ⟨by linarith, by linarith,
    by linarith [(abs_le.mp hy).1], by linarith [(abs_le.mp hy).2]⟩
  rw [hA, hB]
  have hsplit : (sideAR s p.2 : ℂ) * smallLog wS w +
      I * ((sideBR s p.2 - (s.winding : ℝ) * ((frameRot s.xc p).arg + π) : ℝ) : ℂ) =
      ((sideAR s p.2 : ℂ) * smallLog wS w + I * (sideBR s p.2 : ℂ)) +
        I * ((-(s.winding : ℝ) * ((frameRot s.xc p).arg + π) : ℝ) : ℂ) := by push_cast; ring
  rw [hsplit, Complex.exp_add, ← mul_assoc, mul_comm (frameUnitPow _ _ _), mul_assoc,
    frameUnitPow_mul_cexp_arg_add_pi hζ, mul_one]
  exact cexp_side_eq_edge (sideAR s p.2) s.kR s.cR (smallLog wS w)

/-- On the top collar `y ≥ 15/16` (with `|x| ≤ 1, |y| ≤ 1`), `cellModel` matches the top edge
formula identically (both split and unsplit). -/
lemma cellModel_eq_edgeT {s : CellFrameSpec} (h : s.Valid) (wS w : ℂ) {p : ℝ × ℝ}
    (hx : |p.1| ≤ 1) (hy_lo : 15 / 16 ≤ p.2) (hy_hi : p.2 ≤ 1) :
    cellModel s wS p w =
      if s.splitTop then
        if p.1 < 0 then
          cexp ((edgeWeight s.lNW s.lTM (p.1 + 1) : ℂ) *
            (smallLog wS w + (s.kTL : ℂ) * (2 * π * I)))
        else
          cexp ((edgeWeight s.lTM s.lNE p.1 : ℂ) *
            (smallLog wS w + (s.kTR : ℂ) * (2 * π * I)))
      else
        cexp ((edgeWeight s.lNW s.lNE ((p.1 + 1) / 2) : ℂ) *
          (smallLog wS w + (s.kTR : ℂ) * (2 * π * I))) := by
  have hmax : 15 / 16 ≤ max |p.1| |p.2| := by
    have : 15 / 16 ≤ |p.2| := by rw [abs_of_pos (by linarith)]; linarith
    exact this.trans (le_max_right _ _)
  have hf : inFrame p := ⟨by linarith, by rw [abs_of_pos (by linarith)]; linarith, by linarith⟩
  obtain ⟨hcol, hζ⟩ := cellModel_eq_collar h wS w hf hmax
  rw [hcol]
  obtain ⟨hA, hB⟩ := frame_eq_on_patchT s (p := p) ⟨by linarith [(abs_le.mp hx).1],
    by linarith [(abs_le.mp hx).2], by linarith, by linarith⟩
  rw [hA, hB]
  have hsplit : (sideAT s p.1 : ℂ) * smallLog wS w +
      I * ((sideBT s p.1 - (s.winding : ℝ) * ((frameRot s.xc p).arg + π) : ℝ) : ℂ) =
      ((sideAT s p.1 : ℂ) * smallLog wS w + I * (sideBT s p.1 : ℂ)) +
        I * ((-(s.winding : ℝ) * ((frameRot s.xc p).arg + π) : ℝ) : ℂ) := by push_cast; ring
  rw [hsplit, Complex.exp_add, ← mul_assoc, mul_comm (frameUnitPow _ _ _), mul_assoc,
    frameUnitPow_mul_cexp_arg_add_pi hζ, mul_one]
  exact cexp_sideAT_add_sideBT s p.1 (smallLog wS w)

/-- On the left collar `x ≤ -15/16` (with `|x| ≤ 1, |y| ≤ 1`), `cellModel` matches the left
edge formula identically. -/
lemma cellModel_eq_edgeL {s : CellFrameSpec} (h : s.Valid) (wS w : ℂ) {p : ℝ × ℝ}
    (hx_lo : -1 ≤ p.1) (hx_hi : p.1 ≤ -15 / 16) (hy : |p.2| ≤ 1) :
    cellModel s wS p w =
      cexp ((sideAL s p.2 : ℂ) * (smallLog wS w + (s.kL : ℂ) * (2 * π * I))) := by
  have hmax : 15 / 16 ≤ max |p.1| |p.2| := by
    have : 15 / 16 ≤ |p.1| := by rw [abs_of_neg (by linarith)]; linarith
    exact this.trans (le_max_left _ _)
  have hf : inFrame p := ⟨by rw [abs_of_neg (by linarith)]; linarith, by linarith, by linarith⟩
  obtain ⟨hcol, hζ⟩ := cellModel_eq_collar h wS w hf hmax
  rw [hcol]
  by_cases hsw : p.2 < -1 / 2
  · obtain ⟨hA, hB⟩ := frame_eq_on_patchSW s ⟨by linarith, hsw⟩
    rw [hA, hB, Complex.exp_add, ← mul_assoc, mul_comm (frameUnitPow _ _ _), mul_assoc,
      frameUnitPow_mul_cexp_neg_arg hζ, mul_one, ← sideAL_le_neg_half s hsw.le]
    have hbl := sideBL_le_neg_half s hsw.le
    have h1 := cexp_side_eq_edge (sideAL s p.2) s.kL s.cL (smallLog wS w)
    change cexp ((sideAL s p.2 : ℂ) * smallLog wS w + I * (sideBL s p.2 : ℂ)) = _ at h1
    rw [hbl] at h1
    rw [← h1, Complex.exp_add]
    have h2 : cexp (I * ((2 * π * (s.winding : ℝ) : ℝ) : ℂ)) = 1 := by
      rw [show I * ((2 * π * (s.winding : ℝ) : ℝ) : ℂ) = (s.winding : ℂ) * (2 * π * I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
    rw [h2, mul_one]
  · obtain ⟨hA, hB⟩ := frame_eq_on_patchL h (p := p) ⟨by linarith, by linarith, by linarith,
      by linarith [(abs_le.mp hy).2]⟩
    rw [hA, hB]
    have hsplit : (sideAL s p.2 : ℂ) * smallLog wS w +
        I * ((sideBL s p.2 - (s.winding : ℝ) * ((frameRot s.xc p).arg + π) : ℝ) : ℂ) =
        ((sideAL s p.2 : ℂ) * smallLog wS w + I * (sideBL s p.2 : ℂ)) +
          I * ((-(s.winding : ℝ) * ((frameRot s.xc p).arg + π) : ℝ) : ℂ) := by push_cast; ring
    rw [hsplit, Complex.exp_add, ← mul_assoc, mul_comm (frameUnitPow _ _ _), mul_assoc,
      frameUnitPow_mul_cexp_arg_add_pi hζ, mul_one]
    exact cexp_side_eq_edge (sideAL s p.2) s.kL s.cL (smallLog wS w)

/-- Amplitude preservation on the entire punctured box: if `c₀ ≤ ‖w‖ ≤ 1` (`0 < c₀`), then
`c₀ ≤ ‖cellModel s wS p w‖ ≤ 1`. -/
lemma norm_cellModel_bounds (s : CellFrameSpec) {wS w : ℂ} {p : ℝ × ℝ} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hwS : wS ≠ 0) (hw_lo : c₀ ≤ ‖w‖) (hw_hi : ‖w‖ ≤ 1)
    (hζ : frameZeta s.xc p ≠ 0) :
    c₀ ≤ ‖cellModel s wS p w‖ ∧ ‖cellModel s wS p w‖ ≤ 1 := by
  unfold cellModel
  rw [norm_mul, norm_frameUnitPow hζ, one_mul]
  split_ifs
  · have hre : ((frameEta p : ℂ) * ((frameA s p : ℂ) * smallLog wS w + I * (frameB s p : ℂ))).re =
        ((frameEta p * frameA s p : ℝ) : ℂ).re * (smallLog wS w).re := by
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have heq : ‖cexp ((frameEta p : ℂ) *
          ((frameA s p : ℂ) * smallLog wS w + I * (frameB s p : ℂ)))‖ =
        ‖cexp (((frameEta p * frameA s p : ℝ) : ℂ) * smallLog wS w)‖ := by
      rw [Complex.norm_exp, Complex.norm_exp, hre]
      simp [Complex.mul_re]
    rw [heq]
    have hη := frameEta_mem_Icc p
    have hA := frameA_mem_Icc s p
    exact norm_cexp_real_mul_smallLog_le_of_le_one hc₀ hwS hw_lo hw_hi
      (mul_nonneg hη.1 hA.1) (by nlinarith)
  · rw [norm_one]
    exact ⟨hw_lo.trans hw_hi, le_rfl⟩

/-! ### Section 5: $C^2$ Smoothness and $g_1'$-Free Polar $\bar\partial$ Bound -/

private lemma contDiff_frameZeta (xc : ℝ) : ContDiff ℝ 2 (frameZeta xc) := by
  unfold frameZeta
  have h1 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ ((p.1 - xc : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_fst.sub contDiff_const)
  have h2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (p.2 : ℂ) * I) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const
  exact h1.add h2

private lemma contDiff_frameRot (xc : ℝ) : ContDiff ℝ 2 (frameRot xc) :=
  (contDiff_frameZeta xc).neg.mul contDiff_const

private lemma hasFDerivAt_frameZeta (xc : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (frameZeta xc)
      (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) I)) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ ((q.1 - xc : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp p
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).sub (hasFDerivAt_const xc p))
    rw [sub_zero] at h
    exact h
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.2 : ℂ) * I)
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) I) p := by
    have h := (Complex.ofRealCLM.hasFDerivAt.comp p
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))).mul_const I
    have heq : (I : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) =
        ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) I := by
      apply ContinuousLinearMap.ext; intro v
      simp [Complex.real_smul, mul_comm]
    rw [heq] at h
    exact h
  exact h1.add h2

private lemma norm_fderiv_frameRot_basis (xc : ℝ) (p : ℝ × ℝ) (e : ℝ × ℝ) (he : ‖e‖ ≤ 1)
    (he_unit : e = (1, 0) ∨ e = (0, 1)) :
    ‖fderiv ℝ (frameRot xc) p e‖ = 1 := by
  have hfd := ((hasFDerivAt_frameZeta xc p).neg).mul_const (conj (frameUSW xc))
  have hf : frameRot xc = fun y ↦ (-frameZeta xc) y * conj (frameUSW xc) := rfl
  rw [hf, hfd.fderiv]
  rcases he_unit with rfl | rfl
  · simp [norm_frameUSW]
  · simp [norm_frameUSW]

private lemma contDiffAt_arg_of_slitPlane {u : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) (hslit : u p ∈ Complex.slitPlane) :
    ContDiffAt ℝ 2 (fun q ↦ (u q).arg) p := by
  have hlog : ContDiffAt ℝ 2 Complex.log (u p) := by
    have hdo : DifferentiableOn ℂ Complex.log Complex.slitPlane :=
      fun w hw ↦ (Complex.hasDerivAt_log hw).differentiableAt.differentiableWithinAt
    exact (((hdo.contDiffOn Complex.isOpen_slitPlane) _ hslit).contDiffAt
      (Complex.isOpen_slitPlane.mem_nhds hslit)).restrict_scalars ℝ
  have hcomp : ContDiffAt ℝ 2 (fun q ↦ (Complex.log (u q)).im) p :=
    Complex.imCLM.contDiff.contDiffAt.comp p (hlog.comp p hu)
  convert hcomp using 1
  ext q; exact (Complex.log_im (u q)).symm

private lemma abs_fderiv_arg_le_of_slitPlane {u : ℝ × ℝ → ℂ} {p e : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u p) (hslit : u p ∈ Complex.slitPlane) :
    |fderiv ℝ (fun q ↦ (u q).arg) p e| ≤ ‖fderiv ℝ u p e‖ / ‖u p‖ := by
  have hlog : HasFDerivAt Complex.log
      (((u p)⁻¹ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) (u p) := by
    have h1 := (Complex.hasDerivAt_log hslit).hasFDerivAt.restrictScalars ℝ
    convert h1 using 1
    ext v; simp [smul_eq_mul, mul_comm]
  have hfd : HasFDerivAt (fun q ↦ (u q).arg)
      (Complex.imCLM.comp ((((u p)⁻¹ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
        (fderiv ℝ u p))) p := by
    have hcomp := Complex.imCLM.hasFDerivAt.comp p (hlog.comp p hu.hasFDerivAt)
    convert hcomp using 1
    ext q; exact (Complex.log_im (u q)).symm
  have hact : ∀ v : ℂ,
      (((u p)⁻¹ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) v = (u p)⁻¹ * v := fun _ ↦ rfl
  rw [hfd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, hact, Complex.imCLM_apply]
  calc |((u p)⁻¹ * fderiv ℝ u p e).im|
      ≤ ‖(u p)⁻¹ * fderiv ℝ u p e‖ := Complex.abs_im_le_norm _
    _ = ‖fderiv ℝ u p e‖ / ‖u p‖ := by rw [norm_mul, norm_inv, div_eq_inv_mul]

private lemma contDiffAt_norm_frameZeta {xc : ℝ} {p : ℝ × ℝ} (hζ : frameZeta xc p ≠ 0) :
    ContDiffAt ℝ 2 (fun q ↦ ‖frameZeta xc q‖) p := by
  have hsq : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ (q.1 - xc) ^ 2 + q.2 ^ 2) p :=
    (((contDiff_fst.sub contDiff_const).pow 2).add (contDiff_snd.pow 2)).contDiffAt
  have hpos : (p.1 - xc) ^ 2 + p.2 ^ 2 ≠ 0 := by
    intro h0
    apply hζ
    have hre : p.1 - xc = 0 := by nlinarith [sq_nonneg (p.1 - xc), sq_nonneg p.2]
    have him : p.2 = 0 := by nlinarith [sq_nonneg (p.1 - xc), sq_nonneg p.2]
    simp [frameZeta, hre, him]
  have hsqrt := (contDiffAt_sqrt hpos).comp p hsq
  refine hsqrt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [frameZeta, sq]

private lemma abs_fderiv_norm_frameZeta_le {xc : ℝ} {p e : ℝ × ℝ}
    (hζ : frameZeta xc p ≠ 0) (he : e = (1, 0) ∨ e = (0, 1)) :
    |fderiv ℝ (fun q ↦ ‖frameZeta xc q‖) p e| ≤ 1 := by
  have hsq_pos : 0 < (p.1 - xc) ^ 2 + p.2 ^ 2 := by
    by_contra hle; push Not at hle
    apply hζ
    have h1 : p.1 - xc = 0 := by nlinarith [sq_nonneg (p.1 - xc), sq_nonneg p.2]
    have h2 : p.2 = 0 := by nlinarith [sq_nonneg (p.1 - xc), sq_nonneg p.2]
    simp [frameZeta, h1, h2]
  have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).sub
    (hasFDerivAt_const xc p)).pow 2
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 2
  have hsq_fd := h1.add h2
  have hsqrt_d : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt ((p.1 - xc) ^ 2 + p.2 ^ 2)))
      ((p.1 - xc) ^ 2 + p.2 ^ 2) := hasDerivAt_sqrt hsq_pos.ne'
  have hfd : HasFDerivAt (fun q ↦ ‖frameZeta xc q‖) _ p :=
    (hsqrt_d.hasFDerivAt.comp p hsq_fd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by
        dsimp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply]
        rw [Complex.norm_def, Complex.normSq_apply]; simp [frameZeta, sq])
  rw [hfd.fderiv]
  set r := Real.sqrt ((p.1 - xc) ^ 2 + p.2 ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hsq_pos
  have hr_sq : r ^ 2 = (p.1 - xc) ^ 2 + p.2 ^ 2 := Real.sq_sqrt hsq_pos.le
  rcases he with rfl | rfl
  · simp only [ContinuousLinearMap.comp_apply, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, Pi.sub_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, sub_zero,
      mul_one, mul_zero, add_zero]
    rw [show 2 * (p.1 - xc) * (1 / (2 * r)) = (p.1 - xc) / r by field_simp [hr_pos.ne'],
      abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
    have : (p.1 - xc) ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg p.2]
    nlinarith [sq_abs (p.1 - xc)]
  · simp only [ContinuousLinearMap.comp_apply, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, Pi.sub_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, sub_zero,
      mul_one, mul_zero, zero_add]
    rw [show 2 * p.2 * (1 / (2 * r)) = p.2 / r by field_simp [hr_pos.ne'],
      abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
    have : p.2 ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg (p.1 - xc)]
    nlinarith [sq_abs p.2]

lemma contDiffAt_frameUnitPow {xc : ℝ} {w : ℤ} {p : ℝ × ℝ} (hζ : frameZeta xc p ≠ 0) :
    ContDiffAt ℝ 2 (frameUnitPow xc w) p := by
  have hnum : ContDiffAt ℝ 2 (fun q ↦ -frameRot xc q) p := (contDiff_frameRot xc).neg.contDiffAt
  have hden : ContDiffAt ℝ 2 (fun q ↦ (‖frameZeta xc q‖ : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p (contDiffAt_norm_frameZeta hζ)
  have hden_ne : (‖frameZeta xc p‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hζ).ne'
  have hdiv : ContDiffAt ℝ 2 (fun q ↦ -frameRot xc q / (‖frameZeta xc q‖ : ℂ)) p := by
    have hmul : ContDiffAt ℝ 2 (fun q ↦ -frameRot xc q * ((‖frameZeta xc q‖ : ℂ))⁻¹) p :=
      hnum.mul (hden.inv hden_ne)
    exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ div_eq_mul_inv _ _)
  have hdiv_ne : -frameRot xc p / (‖frameZeta xc p‖ : ℂ) ≠ 0 := by
    refine div_ne_zero ?_ hden_ne
    rw [ne_eq, ← norm_eq_zero, norm_neg, norm_frameRot]
    exact (norm_pos_iff.mpr hζ).ne'
  cases w with
  | ofNat n =>
    exact (hdiv.pow n).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by simp [frameUnitPow])
  | negSucc n =>
    have hpow := (hdiv.pow (n + 1)).inv (pow_ne_zero (n + 1) hdiv_ne)
    exact hpow.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by simp [frameUnitPow])

lemma norm_fderiv_frameUnitPow_le {xc : ℝ} {w : ℤ} {p e : ℝ × ℝ}
    (hζ : 1 / 16 ≤ ‖frameZeta xc p‖) (hw : |w| ≤ 5) (he : e = (1, 0) ∨ e = (0, 1)) :
    ‖fderiv ℝ (frameUnitPow xc w) p e‖ ≤ 160 := by
  have hζ_ne : frameZeta xc p ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hζ)
  set f : ℝ × ℝ → ℂ := fun q ↦ -frameRot xc q
  set g : ℝ × ℝ → ℂ := fun q ↦ (‖frameZeta xc q‖ : ℂ)
  have hf_d : DifferentiableAt ℝ f p := ((contDiff_frameRot xc).neg.differentiable (by norm_num)) p
  have hg_d : DifferentiableAt ℝ g p :=
    (Complex.ofRealCLM.differentiableAt.comp p
      ((contDiffAt_norm_frameZeta hζ_ne).differentiableAt (by norm_num)))
  have hg_ne : g p ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hζ_ne).ne'
  have hinv_d : HasFDerivAt (fun z : ℂ ↦ z⁻¹)
      (((-(g p ^ 2)⁻¹) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) (g p) := by
    have h1 := (hasDerivAt_inv hg_ne).hasFDerivAt.restrictScalars ℝ
    convert h1 using 1; ext v; simp [smul_eq_mul, mul_comm]
  have hginv_fd : HasFDerivAt (fun q ↦ (g q)⁻¹)
      ((((-(g p ^ 2)⁻¹) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp (fderiv ℝ g p)) p :=
    hinv_d.comp p hg_d.hasFDerivAt
  have hdiv_fd : HasFDerivAt (fun q ↦ f q / g q)
      (f p • ((((-(g p ^ 2)⁻¹) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
          (fderiv ℝ g p)) + (g p)⁻¹ • fderiv ℝ f p) p :=
    (hf_d.hasFDerivAt.mul hginv_fd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ div_eq_mul_inv _ _)
  have hu_ne : f p / g p ≠ 0 := by
    refine div_ne_zero ?_ hg_ne
    rw [ne_eq, ← norm_eq_zero]; dsimp only [f]; rw [norm_neg, norm_frameRot]
    exact (norm_pos_iff.mpr hζ_ne).ne'
  have hu_norm : ‖f p / g p‖ = 1 := by
    dsimp only [f, g]
    rw [norm_div, norm_neg, norm_frameRot, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_pos_iff.mpr hζ_ne).ne']
  have hzpow_fd : HasFDerivAt (fun z : ℂ ↦ z ^ w)
      ((((w : ℂ) * (f p / g p) ^ (w - 1)) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)
      (f p / g p) := by
    have h1 := (hasDerivAt_zpow w (f p / g p) (Or.inl hu_ne)).hasFDerivAt.restrictScalars ℝ
    convert h1 using 1; ext v; simp [smul_eq_mul, mul_comm]
  have hcomp_fd : HasFDerivAt (frameUnitPow xc w) _ p :=
    (hzpow_fd.comp p hdiv_fd).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hact1 : ∀ v : ℂ,
      ((((w : ℂ) * (f p / g p) ^ (w - 1)) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) v =
        (w : ℂ) * (f p / g p) ^ (w - 1) * v := fun _ ↦ rfl
  have hact2 : ∀ v : ℂ,
      ((((-(g p ^ 2)⁻¹) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) v) =
        (-(g p ^ 2)⁻¹) * v := fun _ ↦ rfl
  rw [hcomp_fd.fderiv, ContinuousLinearMap.comp_apply, hact1]
  have hfd_f : ‖fderiv ℝ f p e‖ = 1 := by
    have : fderiv ℝ f p = -fderiv ℝ (frameRot xc) p :=
      (((contDiff_frameRot xc).differentiable (by norm_num) p).hasFDerivAt.neg).fderiv
    rw [this, FunLike.coe_neg, Pi.neg_apply, norm_neg]
    exact norm_fderiv_frameRot_basis xc p e (by rcases he with rfl | rfl <;> simp) he
  have hfd_g : ‖fderiv ℝ g p e‖ ≤ 1 := by
    have h1 : fderiv ℝ g p =
        Complex.ofRealCLM.comp (fderiv ℝ (fun q ↦ ‖frameZeta xc q‖) p) :=
      (Complex.ofRealCLM.hasFDerivAt.comp p
        ((contDiffAt_norm_frameZeta hζ_ne).differentiableAt (by norm_num)).hasFDerivAt).fderiv
    rw [h1, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real,
      Real.norm_eq_abs]
    exact abs_fderiv_norm_frameZeta_le hζ_ne he
  have hnorm_f : ‖f p‖ = ‖frameZeta xc p‖ := by dsimp only [f]; rw [norm_neg, norm_frameRot]
  have hnorm_g : ‖g p‖ = ‖frameZeta xc p‖ := by
    dsimp only [g]; rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hdiv_norm : ‖(f p • ((((-(g p ^ 2)⁻¹) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
      (fderiv ℝ g p)) + (g p)⁻¹ • fderiv ℝ f p) e‖ ≤ 2 / ‖frameZeta xc p‖ := by
    have heq : (f p • ((((-(g p ^ 2)⁻¹) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
        (fderiv ℝ g p)) + (g p)⁻¹ • fderiv ℝ f p) e =
        (fderiv ℝ f p e * g p - f p * fderiv ℝ g p e) / (g p) ^ 2 := by
      simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.comp_apply, hact2, smul_eq_mul]
      field_simp [hg_ne]
      ring
    rw [heq, norm_div, norm_pow, hnorm_g]
    have hnum : ‖fderiv ℝ f p e * g p - f p * fderiv ℝ g p e‖ ≤ 2 * ‖frameZeta xc p‖ := by
      calc ‖fderiv ℝ f p e * g p - f p * fderiv ℝ g p e‖
          ≤ ‖fderiv ℝ f p e * g p‖ + ‖f p * fderiv ℝ g p e‖ := norm_sub_le _ _
        _ = ‖fderiv ℝ f p e‖ * ‖g p‖ + ‖f p‖ * ‖fderiv ℝ g p e‖ := by rw [norm_mul, norm_mul]
        _ ≤ 1 * ‖frameZeta xc p‖ + ‖frameZeta xc p‖ * 1 := by
            rw [hfd_f, hnorm_g, hnorm_f]
            linarith [mul_le_mul_of_nonneg_left hfd_g (norm_nonneg (frameZeta xc p))]
        _ = 2 * ‖frameZeta xc p‖ := by ring
    have hr : 0 < ‖frameZeta xc p‖ := norm_pos_iff.mpr hζ_ne
    calc ‖fderiv ℝ f p e * g p - f p * fderiv ℝ g p e‖ / ‖frameZeta xc p‖ ^ 2
        ≤ (2 * ‖frameZeta xc p‖) / ‖frameZeta xc p‖ ^ 2 := by
          exact div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ = 2 / ‖frameZeta xc p‖ := by field_simp [hr.ne']
  rw [norm_mul, norm_mul, Complex.norm_intCast, norm_zpow, hu_norm, one_zpow, mul_one]
  have hwR : |(w : ℝ)| ≤ 5 := by exact_mod_cast hw
  have hinv : 2 / ‖frameZeta xc p‖ ≤ 32 := by
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hζ)]; linarith
  calc |(w : ℝ)| * ‖(f p • ((((-(g p ^ 2)⁻¹) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
        (fderiv ℝ g p)) + (g p)⁻¹ • fderiv ℝ f p) e‖
      ≤ 5 * 32 := mul_le_mul hwR (hdiv_norm.trans hinv) (norm_nonneg _) (by norm_num)
    _ = 160 := by norm_num

private lemma abs_fderiv_frameEta_le (p e : ℝ × ℝ) (he : e = (1, 0) ∨ e = (0, 1)) :
    |fderiv ℝ frameEta p e| ≤ 64 := by
  let f1 : ℝ × ℝ → ℝ := fun q ↦ framePin q.1
  let f2 : ℝ × ℝ → ℝ := fun q ↦ framePin (-q.1)
  let f3 : ℝ × ℝ → ℝ := fun q ↦ framePin q.2
  let f4 : ℝ × ℝ → ℝ := fun q ↦ framePin (-q.2)
  have hf1_d : HasFDerivAt f1 ((deriv framePin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have hd := (contDiff_framePin.differentiable (by norm_num) p.1).hasDerivAt.hasFDerivAt.comp p
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
    have heq : ContinuousLinearMap.toSpanSingleton ℝ (deriv framePin p.1) ∘L
        ContinuousLinearMap.fst ℝ ℝ ℝ = (deriv framePin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
      apply ContinuousLinearMap.ext; intro v; simp [mul_comm]
    rw [heq] at hd
    exact hd
  have hf2_d : HasFDerivAt f2 ((-deriv framePin (-p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have hd := (contDiff_framePin.differentiable (by norm_num) (-p.1)).hasDerivAt.hasFDerivAt.comp
      p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).neg
    have heq : ContinuousLinearMap.toSpanSingleton ℝ (deriv framePin (-p.1)) ∘L
        (-ContinuousLinearMap.fst ℝ ℝ ℝ) =
        (-deriv framePin (-p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
      apply ContinuousLinearMap.ext; intro v; simp [mul_comm]
    rw [heq] at hd
    exact hd
  have hf3_d : HasFDerivAt f3 ((deriv framePin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hd := (contDiff_framePin.differentiable (by norm_num) p.2).hasDerivAt.hasFDerivAt.comp p
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
    have heq : ContinuousLinearMap.toSpanSingleton ℝ (deriv framePin p.2) ∘L
        ContinuousLinearMap.snd ℝ ℝ ℝ = (deriv framePin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      apply ContinuousLinearMap.ext; intro v; simp [mul_comm]
    rw [heq] at hd
    exact hd
  have hf4_d : HasFDerivAt f4 ((-deriv framePin (-p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hd := (contDiff_framePin.differentiable (by norm_num) (-p.2)).hasDerivAt.hasFDerivAt.comp
      p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).neg
    have heq : ContinuousLinearMap.toSpanSingleton ℝ (deriv framePin (-p.2)) ∘L
        (-ContinuousLinearMap.snd ℝ ℝ ℝ) =
        (-deriv framePin (-p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      apply ContinuousLinearMap.ext; intro v; simp [mul_comm]
    rw [heq] at hd
    exact hd
  have h12_d := hf1_d.mul hf2_d
  have h34_d := hf3_d.mul hf4_d
  have hprod_d := h12_d.mul h34_d
  have hsub_d : HasFDerivAt frameEta _ p :=
    ((hasFDerivAt_const (1 : ℝ) p).sub hprod_d).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by
        unfold frameEta; dsimp only [Pi.sub_apply, Pi.mul_apply, f1, f2, f3, f4]; ring)
  rw [hsub_d.fderiv]
  have hb1 := framePin_mem_Icc p.1; have hb2 := framePin_mem_Icc (-p.1)
  have hb3 := framePin_mem_Icc p.2; have hb4 := framePin_mem_Icc (-p.2)
  have hd1 := abs_deriv_framePin_le p.1; have hd2 := abs_deriv_framePin_le (-p.1)
  have hd3 := abs_deriv_framePin_le p.2; have hd4 := abs_deriv_framePin_le (-p.2)
  have h34 : 0 ≤ f3 p * f4 p ∧ f3 p * f4 p ≤ 1 := ⟨mul_nonneg hb3.1 hb4.1, by nlinarith⟩
  have h12 : 0 ≤ f1 p * f2 p ∧ f1 p * f2 p ≤ 1 := ⟨mul_nonneg hb1.1 hb2.1, by nlinarith⟩
  rcases he with rfl | rfl
  · simp only [zero_sub, FunLike.coe_neg, Pi.neg_apply, abs_neg, FunLike.coe_add,
      Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Pi.mul_apply, smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add]
    calc |(f3 p * f4 p) * (f1 p * -deriv framePin (-p.1) + f2 p * deriv framePin p.1)|
        = |f3 p * f4 p| * |f1 p * -deriv framePin (-p.1) + f2 p * deriv framePin p.1| := abs_mul _ _
      _ ≤ 1 * (|f1 p * -deriv framePin (-p.1)| + |f2 p * deriv framePin p.1|) := by
          refine mul_le_mul (by rw [abs_of_nonneg h34.1]; exact h34.2) (abs_add_le _ _)
            (abs_nonneg _) zero_le_one
      _ ≤ 1 * (1 * 32 + 1 * 32) := by
          rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hb1.1, abs_of_nonneg hb2.1]
          have m1 : f1 p * |deriv framePin (-p.1)| ≤ 1 * 32 :=
            mul_le_mul hb1.2 hd2 (abs_nonneg _) zero_le_one
          have m2 : f2 p * |deriv framePin p.1| ≤ 1 * 32 :=
            mul_le_mul hb2.2 hd1 (abs_nonneg _) zero_le_one
          linarith
      _ = 64 := by norm_num
  · simp only [zero_sub, FunLike.coe_neg, Pi.neg_apply, abs_neg, FunLike.coe_add,
      Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Pi.mul_apply, smul_eq_mul, mul_one, mul_zero, add_zero]
    calc |(f1 p * f2 p) * (f3 p * -deriv framePin (-p.2) + f4 p * deriv framePin p.2)|
        = |f1 p * f2 p| * |f3 p * -deriv framePin (-p.2) + f4 p * deriv framePin p.2| := abs_mul _ _
      _ ≤ 1 * (|f3 p * -deriv framePin (-p.2)| + |f4 p * deriv framePin p.2|) := by
          refine mul_le_mul (by rw [abs_of_nonneg h12.1]; exact h12.2) (abs_add_le _ _)
            (abs_nonneg _) zero_le_one
      _ ≤ 1 * (1 * 32 + 1 * 32) := by
          rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hb3.1, abs_of_nonneg hb4.1]
          have m1 : f3 p * |deriv framePin (-p.2)| ≤ 1 * 32 :=
            mul_le_mul hb3.2 hd4 (abs_nonneg _) zero_le_one
          have m2 : f4 p * |deriv framePin p.2| ≤ 1 * 32 :=
            mul_le_mul hb4.2 hd3 (abs_nonneg _) zero_le_one
          linarith
      _ = 64 := by norm_num

private lemma isOpen_patchSW : IsOpen {p : ℝ × ℝ | patchSW p} :=
  (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_snd continuous_const)

private lemma isOpen_patchB : IsOpen {p : ℝ × ℝ | patchB p} :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)))

private lemma isOpen_patchR : IsOpen {p : ℝ × ℝ | patchR p} :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)))

private lemma isOpen_patchT : IsOpen {p : ℝ × ℝ | patchT p} :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)))

private lemma isOpen_patchL : IsOpen {p : ℝ × ℝ | patchL p} :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)))

private lemma abs_fderiv_comp_fst_le {f : ℝ → ℝ} {p e : ℝ × ℝ} {M : ℝ}
    (hf : DifferentiableAt ℝ f p.1) (hM : |deriv f p.1| ≤ M) (hM0 : 0 ≤ M)
    (he : e = (1, 0) ∨ e = (0, 1)) :
    |fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1) p e| ≤ M := by
  have hfd : HasFDerivAt (fun q : ℝ × ℝ ↦ f q.1) _ p :=
    hf.hasDerivAt.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
  rw [hfd.fderiv]
  rcases he with rfl | rfl <;> simp [hM, hM0]

private lemma abs_fderiv_comp_snd_le {f : ℝ → ℝ} {p e : ℝ × ℝ} {M : ℝ}
    (hf : DifferentiableAt ℝ f p.2) (hM : |deriv f p.2| ≤ M) (hM0 : 0 ≤ M)
    (he : e = (1, 0) ∨ e = (0, 1)) :
    |fderiv ℝ (fun q : ℝ × ℝ ↦ f q.2) p e| ≤ M := by
  have hfd : HasFDerivAt (fun q : ℝ × ℝ ↦ f q.2) _ p :=
    hf.hasDerivAt.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
  rw [hfd.fderiv]
  rcases he with rfl | rfl <;> simp [hM, hM0]

private lemma abs_fderiv_sub_winding_arg_le {s : CellFrameSpec} {g : ℝ × ℝ → ℝ}
    {p e : ℝ × ℝ} (h : s.Valid) (hf : inFrame p)
    (hg : DifferentiableAt ℝ g p) (hg_bd : |fderiv ℝ g p e| ≤ 32)
    (hslit : frameRot s.xc p ∈ Complex.slitPlane) (he : e = (1, 0) ∨ e = (0, 1)) :
    |fderiv ℝ (fun q ↦ g q - (s.winding : ℝ) * ((frameRot s.xc q).arg + π)) p e| ≤ 52 := by
  have harg_d : DifferentiableAt ℝ (fun q ↦ (frameRot s.xc q).arg) p :=
    (contDiffAt_arg_of_slitPlane (contDiff_frameRot s.xc).contDiffAt hslit).differentiableAt
      (by norm_num)
  have hfd : HasFDerivAt (fun q ↦ g q - (s.winding : ℝ) * ((frameRot s.xc q).arg + π)) _ p :=
    hg.hasFDerivAt.sub
      ((harg_d.hasFDerivAt.add (hasFDerivAt_const π p)).const_mul (s.winding : ℝ))
  rw [hfd.fderiv]
  simp only [add_zero, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  have harg_bd : |fderiv ℝ (fun q ↦ (frameRot s.xc q).arg) p e| ≤ 4 := by
    have h1 := abs_fderiv_arg_le_of_slitPlane (e := e)
      ((contDiff_frameRot s.xc).differentiable (by norm_num) p) hslit
    rw [norm_fderiv_frameRot_basis s.xc p e (by rcases he with rfl | rfl <;> simp) he,
      norm_frameRot] at h1
    have hq := norm_frameZeta_gt_quarter h.2.2.2.2.2.1 h.2.2.2.2.2.2 hf
    have h2 : 1 / ‖frameZeta s.xc p‖ ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    exact h1.trans h2
  have hwR : |(s.winding : ℝ)| ≤ 5 := by exact_mod_cast s.abs_winding_le h
  have htri := abs_sub (fderiv ℝ g p e)
    ((s.winding : ℝ) * fderiv ℝ (fun q ↦ (frameRot s.xc q).arg) p e)
  rw [abs_mul] at htri
  have hm : |(s.winding : ℝ)| * |fderiv ℝ (fun q ↦ (frameRot s.xc q).arg) p e| ≤ 20 := by
    calc |(s.winding : ℝ)| * |fderiv ℝ (fun q ↦ (frameRot s.xc q).arg) p e|
        ≤ 5 * 4 := mul_le_mul hwR harg_bd (abs_nonneg _) (by norm_num)
      _ = 20 := by norm_num
  linarith

lemma frame_contDiffAt_and_fderiv_le {s : CellFrameSpec} (h : s.Valid) {p : ℝ × ℝ}
    (hf : inFrame p) :
    ContDiffAt ℝ 2 (frameA s) p ∧ ContDiffAt ℝ 2 (frameB s) p ∧
      ∀ e : ℝ × ℝ, e = (1, 0) ∨ e = (0, 1) →
        |fderiv ℝ (frameA s) p e| ≤ 4 ∧ |fderiv ℝ (frameB s) p e| ≤ 52 := by
  have hxc1 := h.2.2.2.2.2.1
  have hxc2 := h.2.2.2.2.2.2
  rcases inFrame_mem_patches hf with hSW | hB | hR | hT | hL
  · have hevA : frameA s =ᶠ[𝓝 p] fun _ ↦ boolBit s.lSW := by
      filter_upwards [isOpen_patchSW.mem_nhds hSW] with q hq
      exact (frame_eq_on_patchSW s hq).1
    have hevB : frameB s =ᶠ[𝓝 p] fun q ↦ -(s.winding : ℝ) * (-frameRot s.xc q).arg := by
      filter_upwards [isOpen_patchSW.mem_nhds hSW] with q hq
      exact (frame_eq_on_patchSW s hq).2
    have hslit := neg_frameRot_slitPlane_of_patchSW hxc1 hSW
    have harg_cd := contDiffAt_arg_of_slitPlane (contDiff_frameRot s.xc).neg.contDiffAt hslit
    refine ⟨contDiffAt_const.congr_of_eventuallyEq hevA,
      (contDiffAt_const.mul harg_cd).congr_of_eventuallyEq hevB, fun e he ↦ ?_⟩
    rw [hevA.fderiv_eq, hevB.fderiv_eq, fderiv_const_apply, zero_apply, abs_zero]
    refine ⟨by norm_num, ?_⟩
    have hfd := (harg_cd.differentiableAt (by norm_num)).hasFDerivAt.const_mul (-(s.winding : ℝ))
    rw [hfd.fderiv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_neg]
    have harg_bd : |fderiv ℝ (fun q ↦ (-frameRot s.xc q).arg) p e| ≤ 4 := by
      have h1 := abs_fderiv_arg_le_of_slitPlane (e := e)
        ((contDiff_frameRot s.xc).neg.differentiable (by norm_num) p) hslit
      have hfn : ‖fderiv ℝ (fun q ↦ -frameRot s.xc q) p e‖ = 1 := by
        have : fderiv ℝ (fun q ↦ -frameRot s.xc q) p = -fderiv ℝ (frameRot s.xc) p :=
          (((contDiff_frameRot s.xc).differentiable (by norm_num) p).hasFDerivAt.neg).fderiv
        rw [this, FunLike.coe_neg, Pi.neg_apply, norm_neg]
        exact norm_fderiv_frameRot_basis s.xc p e (by rcases he with rfl | rfl <;> simp) he
      rw [hfn, norm_neg, norm_frameRot] at h1
      have hq := norm_frameZeta_gt_quarter hxc1 hxc2 hf
      have h2 : 1 / ‖frameZeta s.xc p‖ ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
      exact h1.trans h2
    have hwR : |(s.winding : ℝ)| ≤ 5 := by exact_mod_cast s.abs_winding_le h
    calc |(s.winding : ℝ)| * |fderiv ℝ (fun q ↦ (-frameRot s.xc q).arg) p e|
        ≤ 5 * 4 := mul_le_mul hwR harg_bd (abs_nonneg _) (by norm_num)
      _ ≤ 52 := by norm_num
  · have hevA : frameA s =ᶠ[𝓝 p] fun q ↦ sideAB s q.1 := by
      filter_upwards [isOpen_patchB.mem_nhds hB] with q hq; exact (frame_eq_on_patchB h hq).1
    have hevB : frameB s =ᶠ[𝓝 p]
        fun q ↦ sideBB s q.1 - (s.winding : ℝ) * ((frameRot s.xc q).arg + π) := by
      filter_upwards [isOpen_patchB.mem_nhds hB] with q hq; exact (frame_eq_on_patchB h hq).2
    have hslit : frameRot s.xc p ∈ Complex.slitPlane :=
      Or.inr (frameRot_im_neg_of_patchB hxc1 hxc2 hB).ne
    have hA_cd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ sideAB s q.1) p :=
      (contDiff_sideAB s).contDiffAt.comp p contDiff_fst.contDiffAt
    have hB_cd : ContDiffAt ℝ 2
        (fun q : ℝ × ℝ ↦ sideBB s q.1 - (s.winding : ℝ) * ((frameRot s.xc q).arg + π)) p :=
      ((contDiff_sideBB s).contDiffAt.comp p contDiff_fst.contDiffAt).sub
        (contDiffAt_const.mul ((contDiffAt_arg_of_slitPlane
          (contDiff_frameRot s.xc).contDiffAt hslit).add contDiffAt_const))
    refine ⟨hA_cd.congr_of_eventuallyEq hevA, hB_cd.congr_of_eventuallyEq hevB, fun e he ↦ ?_⟩
    rw [hevA.fderiv_eq, hevB.fderiv_eq]
    exact ⟨abs_fderiv_comp_fst_le ((contDiff_sideAB s).differentiable (by norm_num) p.1)
        (abs_deriv_sideAB_le s p.1) (by norm_num) he,
      abs_fderiv_sub_winding_arg_le h hf
        (((contDiff_sideBB s).differentiable (by norm_num) p.1).comp p differentiableAt_fst)
        (abs_fderiv_comp_fst_le ((contDiff_sideBB s).differentiable (by norm_num) p.1)
          (abs_deriv_sideBB_le h p.1) (by norm_num) he) hslit he⟩
  · have hevA : frameA s =ᶠ[𝓝 p] fun q ↦ sideAR s q.2 := by
      filter_upwards [isOpen_patchR.mem_nhds hR] with q hq; exact (frame_eq_on_patchR s hq).1
    have hevB : frameB s =ᶠ[𝓝 p]
        fun q ↦ sideBR s q.2 - (s.winding : ℝ) * ((frameRot s.xc q).arg + π) := by
      filter_upwards [isOpen_patchR.mem_nhds hR] with q hq; exact (frame_eq_on_patchR s hq).2
    have hslit := frameRot_slitPlane_of_patchR hxc1 hxc2 hR
    have hA_cd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ sideAR s q.2) p :=
      (contDiff_sideAR s).contDiffAt.comp p contDiff_snd.contDiffAt
    have hB_cd : ContDiffAt ℝ 2
        (fun q : ℝ × ℝ ↦ sideBR s q.2 - (s.winding : ℝ) * ((frameRot s.xc q).arg + π)) p :=
      ((contDiff_sideBR s).contDiffAt.comp p contDiff_snd.contDiffAt).sub
        (contDiffAt_const.mul ((contDiffAt_arg_of_slitPlane
          (contDiff_frameRot s.xc).contDiffAt hslit).add contDiffAt_const))
    refine ⟨hA_cd.congr_of_eventuallyEq hevA, hB_cd.congr_of_eventuallyEq hevB, fun e he ↦ ?_⟩
    rw [hevA.fderiv_eq, hevB.fderiv_eq]
    exact ⟨abs_fderiv_comp_snd_le ((contDiff_sideAR s).differentiable (by norm_num) p.2)
        (abs_deriv_sideAR_le s p.2) (by norm_num) he,
      abs_fderiv_sub_winding_arg_le h hf
        (((contDiff_sideBR s).differentiable (by norm_num) p.2).comp p differentiableAt_snd)
        (abs_fderiv_comp_snd_le ((contDiff_sideBR s).differentiable (by norm_num) p.2)
          (abs_deriv_sideBR_le h p.2) (by norm_num) he) hslit he⟩
  · have hevA : frameA s =ᶠ[𝓝 p] fun q ↦ sideAT s q.1 := by
      filter_upwards [isOpen_patchT.mem_nhds hT] with q hq; exact (frame_eq_on_patchT s hq).1
    have hevB : frameB s =ᶠ[𝓝 p]
        fun q ↦ sideBT s q.1 - (s.winding : ℝ) * ((frameRot s.xc q).arg + π) := by
      filter_upwards [isOpen_patchT.mem_nhds hT] with q hq; exact (frame_eq_on_patchT s hq).2
    have hslit := frameRot_slitPlane_of_patchT hxc1 hT
    have hA_cd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ sideAT s q.1) p :=
      (contDiff_sideAT s).contDiffAt.comp p contDiff_fst.contDiffAt
    have hB_cd : ContDiffAt ℝ 2
        (fun q : ℝ × ℝ ↦ sideBT s q.1 - (s.winding : ℝ) * ((frameRot s.xc q).arg + π)) p :=
      ((contDiff_sideBT s).contDiffAt.comp p contDiff_fst.contDiffAt).sub
        (contDiffAt_const.mul ((contDiffAt_arg_of_slitPlane
          (contDiff_frameRot s.xc).contDiffAt hslit).add contDiffAt_const))
    refine ⟨hA_cd.congr_of_eventuallyEq hevA, hB_cd.congr_of_eventuallyEq hevB, fun e he ↦ ?_⟩
    rw [hevA.fderiv_eq, hevB.fderiv_eq]
    exact ⟨abs_fderiv_comp_fst_le ((contDiff_sideAT s).differentiable (by norm_num) p.1)
        (abs_deriv_sideAT_le s p.1) (by norm_num) he,
      abs_fderiv_sub_winding_arg_le h hf
        (((contDiff_sideBT s).differentiable (by norm_num) p.1).comp p differentiableAt_fst)
        (abs_fderiv_comp_fst_le ((contDiff_sideBT s).differentiable (by norm_num) p.1)
          (abs_deriv_sideBT_le h p.1) (by norm_num) he) hslit he⟩
  · have hevA : frameA s =ᶠ[𝓝 p] fun q ↦ sideAL s q.2 := by
      filter_upwards [isOpen_patchL.mem_nhds hL] with q hq; exact (frame_eq_on_patchL h hq).1
    have hevB : frameB s =ᶠ[𝓝 p]
        fun q ↦ sideBL s q.2 - (s.winding : ℝ) * ((frameRot s.xc q).arg + π) := by
      filter_upwards [isOpen_patchL.mem_nhds hL] with q hq; exact (frame_eq_on_patchL h hq).2
    have hslit : frameRot s.xc p ∈ Complex.slitPlane :=
      Or.inr (frameRot_im_pos_of_patchL hxc1 hL).ne'
    have hA_cd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ sideAL s q.2) p :=
      (contDiff_sideAL s).contDiffAt.comp p contDiff_snd.contDiffAt
    have hB_cd : ContDiffAt ℝ 2
        (fun q : ℝ × ℝ ↦ sideBL s q.2 - (s.winding : ℝ) * ((frameRot s.xc q).arg + π)) p :=
      ((contDiff_sideBL s).contDiffAt.comp p contDiff_snd.contDiffAt).sub
        (contDiffAt_const.mul ((contDiffAt_arg_of_slitPlane
          (contDiff_frameRot s.xc).contDiffAt hslit).add contDiffAt_const))
    refine ⟨hA_cd.congr_of_eventuallyEq hevA, hB_cd.congr_of_eventuallyEq hevB, fun e he ↦ ?_⟩
    rw [hevA.fderiv_eq, hevB.fderiv_eq]
    exact ⟨abs_fderiv_comp_snd_le ((contDiff_sideAL s).differentiable (by norm_num) p.2)
        (abs_deriv_sideAL_le s p.2) (by norm_num) he,
      abs_fderiv_sub_winding_arg_le h hf
        (((contDiff_sideBL s).differentiable (by norm_num) p.2).comp p differentiableAt_snd)
        (abs_fderiv_comp_snd_le ((contDiff_sideBL s).differentiable (by norm_num) p.2)
          (abs_deriv_sideBL_le h p.2) (by norm_num) he) hslit he⟩

/-- Universal numerical constant in the cell-model polar `∂̄` bound. -/
def frameDerivConst : ℝ := 6400

/-- Polar-pulled cell model `z ↦ cellModel s wS (boxCoords rMid Δr θMid Δθ z) (g₁ z)`. -/
def cellModelPolar (s : CellFrameSpec) (rMid Δr θMid Δθ : ℝ) (wS : ℂ) (g₁ : ℂ → ℂ) : ℂ → ℂ :=
  fun z ↦ cellModel s wS (boxCoords rMid Δr θMid Δθ z) (g₁ z)

lemma cellModelPolar_polar (s : CellFrameSpec) {rMid Δr θMid Δθ r θ : ℝ} (wS : ℂ) (g₁ : ℂ → ℂ)
    (hr : 0 < r) (hθ : |θ - θMid| < π) :
    cellModelPolar s rMid Δr θMid Δθ wS g₁ (polar r θ) =
      cellModel s wS (2 * (θ - θMid) / Δθ, 2 * (r - rMid) / Δr) (g₁ (polar r θ)) := by
  unfold cellModelPolar
  rw [boxCoords_polar hr hθ]

private lemma cellModelPolar_eq_pullbacks_near {s : CellFrameSpec}
    {rMid Δr θMid Δθ r₀ θ₀ : ℝ} {wS : ℂ} {g₁ : ℂ → ℂ}
    (hr₀ : 0 < r₀) (hθ₀ : |θ₀ - θMid| < π) :
    let x₀ := 2 * (θ₀ - θMid) / Δθ
    let y₀ := 2 * (r₀ - rMid) / Δr
    (max |x₀| |y₀| < 7 / 8 →
      cellModelPolar s rMid Δr θMid Δθ wS g₁ =ᶠ[𝓝 (polar r₀ θ₀)]
        boxPullback rMid Δr θMid Δθ (frameUnitPow s.xc s.winding)) ∧
    (13 / 16 < max |x₀| |y₀| →
      cellModelPolar s rMid Δr θMid Δθ wS g₁ =ᶠ[𝓝 (polar r₀ θ₀)]
        fun z ↦ boxPullback rMid Δr θMid Δθ (frameUnitPow s.xc s.winding) z *
          cexp (boxPullback rMid Δr θMid Δθ (fun p ↦ ((frameEta p * frameA s p : ℝ) : ℂ)) z *
            smallLog wS (g₁ z) +
            I * boxPullback rMid Δr θMid Δθ (fun p ↦ ((frameEta p * frameB s p : ℝ) : ℂ)) z)) := by
  intro x₀ y₀
  have hne0 : polar r₀ θ₀ ≠ 0 := by
    rw [ne_eq, ← norm_eq_zero, norm_polar hr₀.le]; exact hr₀.ne'
  have hcont_xy : ContinuousAt (boxCoords rMid Δr θMid Δθ) (polar r₀ θ₀) := by
    let Q := boxPullback rMid Δr θMid Δθ (fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * I)
    have hcd := contDiffAt_boxPullback (rMid := rMid) (Δr := Δr) (θMid := θMid) (Δθ := Δθ)
      (K := fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * I) hr₀ hθ₀
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)).contDiffAt
    have hcontQ : ContinuousAt (fun z ↦ ((Q z).re, (Q z).im)) (polar r₀ θ₀) :=
      (Complex.continuous_re.continuousAt.comp hcd.continuousAt).prodMk
        (Complex.continuous_im.continuousAt.comp hcd.continuousAt)
    have hev : (fun z ↦ ((Q z).re, (Q z).im)) =ᶠ[𝓝 (polar r₀ θ₀)]
        boxCoords rMid Δr θMid Δθ := by
      filter_upwards [isOpen_ne.mem_nhds hne0] with z hz
      dsimp only [Q]
      rw [boxPullback_eq_of_ne_zero hz]
      ext <;> simp
    exact hcontQ.congr hev
  have hval_xy : boxCoords rMid Δr θMid Δθ (polar r₀ θ₀) = (x₀, y₀) := boxCoords_polar hr₀ hθ₀
  constructor
  · intro hlt
    have hopen : IsOpen {p : ℝ × ℝ | max |p.1| |p.2| < 7 / 8} :=
      isOpen_lt ((continuous_abs.comp continuous_fst).max (continuous_abs.comp continuous_snd))
        continuous_const
    have hmem : boxCoords rMid Δr θMid Δθ (polar r₀ θ₀) ∈
        {p : ℝ × ℝ | max |p.1| |p.2| < 7 / 8} := by
      rw [hval_xy]; exact hlt
    filter_upwards [hcont_xy.preimage_mem_nhds (hopen.mem_nhds hmem),
      isOpen_ne.mem_nhds hne0] with z hz hzne
    rw [boxPullback_eq_of_ne_zero hzne]
    exact cellModel_eq_inner s wS (g₁ z) (le_of_lt hz)
  · intro hgt
    have hopen : IsOpen {p : ℝ × ℝ | 13 / 16 < max |p.1| |p.2|} :=
      isOpen_lt continuous_const
        ((continuous_abs.comp continuous_fst).max (continuous_abs.comp continuous_snd))
    have hmem : boxCoords rMid Δr θMid Δθ (polar r₀ θ₀) ∈
        {p : ℝ × ℝ | 13 / 16 < max |p.1| |p.2|} := by
      rw [hval_xy]; exact hgt
    filter_upwards [hcont_xy.preimage_mem_nhds (hopen.mem_nhds hmem),
      isOpen_ne.mem_nhds hne0] with z hz hzne
    rw [boxPullback_eq_of_ne_zero hzne, boxPullback_eq_of_ne_zero hzne,
      boxPullback_eq_of_ne_zero hzne]
    unfold cellModelPolar cellModel
    have hz' : 13 / 16 < max |(boxCoords rMid Δr θMid Δθ z).1|
        |(boxCoords rMid Δr θMid Δθ z).2| := hz
    simp only [hz', ↓reduceIte]
    congr 2; push_cast; ring

/-- **`C²` Smoothness of `cellModelPolar`** on `(-17/16, 17/16)² \ {(xc, 0)}`. -/
theorem contDiffAt_cellModelPolar {s : CellFrameSpec} (h : s.Valid)
    {rMid Δr θMid Δθ r₀ θ₀ : ℝ} {wS : ℂ} {g₁ : ℂ → ℂ}
    (hr₀ : 0 < r₀) (hθ₀ : |θ₀ - θMid| < π)
    (hx₀ : |2 * (θ₀ - θMid) / Δθ| < 17 / 16) (hy₀ : |2 * (r₀ - rMid) / Δr| < 17 / 16)
    (hζ : frameZeta s.xc (2 * (θ₀ - θMid) / Δθ, 2 * (r₀ - rMid) / Δr) ≠ 0)
    (hwS : wS ≠ 0) (hg₁ : ∀ᶠ u in 𝓝 (polar r₀ θ₀), DifferentiableAt ℂ g₁ u)
    (hosc : ‖g₁ (polar r₀ θ₀) - wS‖ < ‖wS‖) :
    ContDiffAt ℝ 2 (cellModelPolar s rMid Δr θMid Δθ wS g₁) (polar r₀ θ₀) := by
  set x₀ := 2 * (θ₀ - θMid) / Δθ
  set y₀ := 2 * (r₀ - rMid) / Δr
  obtain ⟨hev_in, hev_out⟩ := cellModelPolar_eq_pullbacks_near (s := s) (wS := wS) (g₁ := g₁)
    (rMid := rMid) (Δr := Δr) (θMid := θMid) (Δθ := Δθ) hr₀ hθ₀
  have hup_cd := contDiffAt_boxPullback (rMid := rMid) (Δr := Δr) (θMid := θMid) (Δθ := Δθ)
    hr₀ hθ₀ (contDiffAt_frameUnitPow (w := s.winding) hζ)
  by_cases hmax : max |x₀| |y₀| < 7 / 8
  · exact hup_cd.congr_of_eventuallyEq (hev_in hmax)
  · have hgt : 13 / 16 < max |x₀| |y₀| := by linarith
    obtain ⟨hA_cd, hB_cd, _⟩ := frame_contDiffAt_and_fderiv_le h (p := (x₀, y₀)) ⟨hx₀, hy₀, hgt⟩
    have huA_cd := contDiffAt_boxPullback (rMid := rMid) (Δr := Δr) (θMid := θMid) (Δθ := Δθ)
      hr₀ hθ₀ (Complex.ofRealCLM.contDiff.contDiffAt.comp (x₀, y₀)
        (contDiff_frameEta.contDiffAt.mul hA_cd))
    have huB_cd := contDiffAt_boxPullback (rMid := rMid) (Δr := Δr) (θMid := θMid) (Δθ := Δθ)
      hr₀ hθ₀ (Complex.ofRealCLM.contDiff.contDiffAt.comp (x₀, y₀)
        (contDiff_frameEta.contDiffAt.mul hB_cd))
    have hL_cd := contDiffAt_smallLog hwS hg₁ hosc
    have hexp_cd := ((Complex.contDiff_exp (𝕜 := ℂ) (n := 2)).restrict_scalars ℝ).contDiffAt.comp
      (polar r₀ θ₀) ((huA_cd.mul hL_cd).add ((contDiffAt_const (c := Complex.I)).mul huB_cd))
    exact (hup_cd.mul hexp_cd).congr_of_eventuallyEq (hev_out hgt)

/-- **`g₁'`-Free Polar `∂̄` Bound for `cellModelPolar`**: on `(-17/16, 17/16)² \ {‖ζ‖ < 1/16}`,
the `∂̄` derivative depends ONLY on `c₀` and `(Δr, r₀ * Δθ)`, never on `g₁'`. -/
theorem norm_conjWirtingerDeriv_cellModelPolar_le {s : CellFrameSpec} (h : s.Valid)
    {rMid Δr θMid Δθ r₀ θ₀ c₀ : ℝ} {wS : ℂ} {g₁ : ℂ → ℂ}
    (hr₀ : 0 < r₀) (hΔr : 0 < Δr) (hΔθ : 0 < Δθ) (hθ₀ : |θ₀ - θMid| < π)
    (hx₀ : |2 * (θ₀ - θMid) / Δθ| < 17 / 16) (hy₀ : |2 * (r₀ - rMid) / Δr| < 17 / 16)
    (hζ : 1 / 16 ≤ ‖frameZeta s.xc (2 * (θ₀ - θMid) / Δθ, 2 * (r₀ - rMid) / Δr)‖)
    (hc₀ : 0 < c₀) (hwS : wS ≠ 0) (hg₁ : DifferentiableAt ℂ g₁ (polar r₀ θ₀))
    (hg_lo : c₀ ≤ ‖g₁ (polar r₀ θ₀)‖) (hg_hi : ‖g₁ (polar r₀ θ₀)‖ ≤ 1)
    (hosc : ‖g₁ (polar r₀ θ₀) - wS‖ < ‖wS‖) :
    ‖TauCeti.conjWirtingerDeriv (cellModelPolar s rMid Δr θMid Δθ wS g₁) (polar r₀ θ₀) 1‖ ≤
      frameDerivConst * (1 + |Real.log c₀|) * (1 / Δr + 1 / (r₀ * Δθ)) := by
  set x₀ := 2 * (θ₀ - θMid) / Δθ
  set y₀ := 2 * (r₀ - rMid) / Δr
  set z₀ := polar r₀ θ₀
  have hζ_ne : frameZeta s.xc (x₀, y₀) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hζ)
  obtain ⟨hev_in, hev_out⟩ := cellModelPolar_eq_pullbacks_near (s := s) (wS := wS) (g₁ := g₁)
    (rMid := rMid) (Δr := Δr) (θMid := θMid) (Δθ := Δθ) hr₀ hθ₀
  have hup_dbar : ‖TauCeti.conjWirtingerDeriv
      (boxPullback rMid Δr θMid Δθ (frameUnitPow s.xc s.winding)) z₀ 1‖ ≤
      160 * (1 / Δr + 1 / (r₀ * Δθ)) := by
    have h1 := norm_conjWirtingerDeriv_boxPullback_le (rMid := rMid) (Δr := Δr)
      (θMid := θMid) (Δθ := Δθ) (K := frameUnitPow s.xc s.winding)
      hr₀ hΔr hΔθ hθ₀ ((contDiffAt_frameUnitPow hζ_ne).differentiableAt (by norm_num))
    have hb01 := norm_fderiv_frameUnitPow_le hζ (s.abs_winding_le h) (Or.inr rfl)
    have hb10 := norm_fderiv_frameUnitPow_le hζ (s.abs_winding_le h) (Or.inl rfl)
    have hr1 : 0 ≤ 1 / Δr := by positivity
    have hr2 : 0 ≤ 1 / (r₀ * Δθ) := by positivity
    nlinarith
  have hgeom_nn : 0 ≤ 1 / Δr + 1 / (r₀ * Δθ) := by positivity
  by_cases hmax : max |x₀| |y₀| < 7 / 8
  · have hfd_eq : TauCeti.conjWirtingerDeriv (cellModelPolar s rMid Δr θMid Δθ wS g₁) z₀ 1 =
        TauCeti.conjWirtingerDeriv (boxPullback rMid Δr θMid Δθ (frameUnitPow s.xc s.winding))
          z₀ 1 := by
      dsimp only [z₀]
      rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply,
        (hev_in hmax).fderiv_eq]
    rw [hfd_eq]; unfold frameDerivConst; nlinarith [abs_nonneg (Real.log c₀)]
  · have hgt : 13 / 16 < max |x₀| |y₀| := by linarith
    obtain ⟨hA_cd, hB_cd, hAB_fd⟩ := frame_contDiffAt_and_fderiv_le h (p := (x₀, y₀))
      ⟨hx₀, hy₀, hgt⟩
    let U : ℂ → ℂ := boxPullback rMid Δr θMid Δθ (frameUnitPow s.xc s.winding)
    let uA : ℂ → ℂ := boxPullback rMid Δr θMid Δθ (fun p ↦ ((frameEta p * frameA s p : ℝ) : ℂ))
    let uB : ℂ → ℂ := boxPullback rMid Δr θMid Δθ (fun p ↦ ((frameEta p * frameB s p : ℝ) : ℂ))
    let L : ℂ → ℂ := fun z ↦ smallLog wS (g₁ z)
    let E : ℂ → ℂ := fun z ↦ cexp (uA z * L z + I * uB z)
    have hU_d : DifferentiableAt ℝ U z₀ :=
      (contDiffAt_boxPullback hr₀ hθ₀ (contDiffAt_frameUnitPow hζ_ne)).differentiableAt
        (by norm_num)
    have huA_d : DifferentiableAt ℝ uA z₀ :=
      (contDiffAt_boxPullback hr₀ hθ₀
        (Complex.ofRealCLM.contDiff.contDiffAt.comp (x₀, y₀)
          (contDiff_frameEta.contDiffAt.mul hA_cd))).differentiableAt (by norm_num)
    have huB_d : DifferentiableAt ℝ uB z₀ :=
      (contDiffAt_boxPullback hr₀ hθ₀
        (Complex.ofRealCLM.contDiff.contDiffAt.comp (x₀, y₀)
          (contDiff_frameEta.contDiffAt.mul hB_cd))).differentiableAt (by norm_num)
    have hL_dc : DifferentiableAt ℂ L z₀ := differentiableAt_smallLog hwS hg₁ hosc
    have hL_dr : DifferentiableAt ℝ L z₀ := hL_dc.restrictScalars ℝ
    have huAL_d : DifferentiableAt ℝ (fun z ↦ uA z * L z) z₀ := huA_d.mul hL_dr
    have hIuB_d : DifferentiableAt ℝ (fun z ↦ I * uB z) z₀ :=
      (differentiableAt_const I).mul huB_d
    have harg_d : DifferentiableAt ℝ (fun z ↦ uA z * L z + I * uB z) z₀ := huAL_d.add hIuB_d
    have hE_d : DifferentiableAt ℝ E z₀ :=
      ((Complex.hasDerivAt_exp _).differentiableAt.restrictScalars ℝ).comp z₀ harg_d
    have hfd_eq : TauCeti.conjWirtingerDeriv (cellModelPolar s rMid Δr θMid Δθ wS g₁) z₀ 1 =
        TauCeti.conjWirtingerDeriv (fun z ↦ U z * E z) z₀ 1 := by
      dsimp only [z₀, U, E, uA, uB, L]
      rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply,
        (hev_out hgt).fderiv_eq]
    rw [hfd_eq, conjWirtingerDeriv_mul_apply hU_d hE_d, conjWirtingerDeriv_cexp_apply harg_d,
      conjWirtingerDeriv_add_apply huAL_d hIuB_d, conjWirtingerDeriv_mul_apply huA_d hL_dr,
      conjWirtingerDeriv_holo_apply hL_dc, conjWirtingerDeriv_const_mul_apply I huB_d,
      mul_zero, zero_add]
    have hU_norm : ‖U z₀‖ = 1 := by
      dsimp only [U]; rw [boxPullback_polar hr₀ hθ₀]; exact norm_frameUnitPow hζ_ne
    have hE_norm : ‖E z₀‖ ≤ 1 := by
      dsimp only [E, uA, uB, L]
      rw [boxPullback_polar hr₀ hθ₀, boxPullback_polar hr₀ hθ₀]
      have hre : (((frameEta (x₀, y₀) * frameA s (x₀, y₀) : ℝ) : ℂ) * smallLog wS (g₁ z₀) +
          I * ((frameEta (x₀, y₀) * frameB s (x₀, y₀) : ℝ) : ℂ)).re =
          (((frameEta (x₀, y₀) * frameA s (x₀, y₀) : ℝ) : ℂ) * smallLog wS (g₁ z₀)).re := by
        simp [Complex.add_re, Complex.mul_re]
      rw [Complex.norm_exp, hre, ← Complex.norm_exp]
      have hη := frameEta_mem_Icc (x₀, y₀)
      have hA := frameA_mem_Icc s (x₀, y₀)
      exact (norm_cexp_real_mul_smallLog_le_of_le_one hc₀ hwS hg_lo hg_hi
        (mul_nonneg hη.1 hA.1) (by nlinarith)).2
    have hL_norm : ‖L z₀‖ ≤ |Real.log c₀| + 7 := by
      have h1 := norm_smallLog_le hc₀ hwS hg_lo hg_hi hosc
      rw [Real.log_one, abs_zero, max_eq_left (abs_nonneg (Real.log c₀))] at h1
      linarith [Real.pi_lt_four]
    have huA_dbar : ‖TauCeti.conjWirtingerDeriv uA z₀ 1‖ ≤ 68 * (1 / Δr + 1 / (r₀ * Δθ)) := by
      have h1 := norm_conjWirtingerDeriv_boxPullback_le (rMid := rMid) (Δr := Δr)
        (θMid := θMid) (Δθ := Δθ) (K := fun p ↦ ((frameEta p * frameA s p : ℝ) : ℂ))
        hr₀ hΔr hΔθ hθ₀ ((Complex.ofRealCLM.contDiff.contDiffAt.comp (x₀, y₀)
          (contDiff_frameEta.contDiffAt.mul hA_cd)).differentiableAt (by norm_num))
      have hbd_e : ∀ e : ℝ × ℝ, e = (1, 0) ∨ e = (0, 1) →
          ‖fderiv ℝ (fun p ↦ ((frameEta p * frameA s p : ℝ) : ℂ)) (x₀, y₀) e‖ ≤ 68 := by
        intro e he
        have hfd : HasFDerivAt (fun p ↦ ((frameEta p * frameA s p : ℝ) : ℂ)) _ (x₀, y₀) :=
          Complex.ofRealCLM.hasFDerivAt.comp (x₀, y₀)
            ((contDiff_frameEta.differentiable (by norm_num) (x₀, y₀)).hasFDerivAt.mul
              (hA_cd.differentiableAt (by norm_num)).hasFDerivAt)
        rw [hfd.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real,
          Real.norm_eq_abs, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
          FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        have hη := frameEta_mem_Icc (x₀, y₀); have hA := frameA_mem_Icc s (x₀, y₀)
        have hdη := abs_fderiv_frameEta_le (x₀, y₀) e he; have hdA := (hAB_fd e he).1
        calc |frameEta (x₀, y₀) * fderiv ℝ (frameA s) (x₀, y₀) e +
              frameA s (x₀, y₀) * fderiv ℝ frameEta (x₀, y₀) e|
            ≤ |frameEta (x₀, y₀)| * |fderiv ℝ (frameA s) (x₀, y₀) e| +
              |frameA s (x₀, y₀)| * |fderiv ℝ frameEta (x₀, y₀) e| := by
                simpa only [abs_mul] using abs_add_le
                  (frameEta (x₀, y₀) * fderiv ℝ (frameA s) (x₀, y₀) e)
                  (frameA s (x₀, y₀) * fderiv ℝ frameEta (x₀, y₀) e)
          _ ≤ 1 * 4 + 1 * 64 := by
              rw [abs_of_nonneg hη.1, abs_of_nonneg hA.1]
              have m1 := mul_le_mul hη.2 hdA (abs_nonneg _) zero_le_one
              have m2 := mul_le_mul hA.2 hdη (abs_nonneg _) zero_le_one
              linarith
          _ = 68 := by norm_num
      have hr1 : 0 ≤ 1 / Δr := by positivity
      have hr2 : 0 ≤ 1 / (r₀ * Δθ) := by positivity
      nlinarith [hbd_e (0, 1) (Or.inr rfl), hbd_e (1, 0) (Or.inl rfl)]
    have huB_dbar : ‖TauCeti.conjWirtingerDeriv uB z₀ 1‖ ≤ 5684 * (1 / Δr + 1 / (r₀ * Δθ)) := by
      have h1 := norm_conjWirtingerDeriv_boxPullback_le (rMid := rMid) (Δr := Δr)
        (θMid := θMid) (Δθ := Δθ) (K := fun p ↦ ((frameEta p * frameB s p : ℝ) : ℂ))
        hr₀ hΔr hΔθ hθ₀ ((Complex.ofRealCLM.contDiff.contDiffAt.comp (x₀, y₀)
          (contDiff_frameEta.contDiffAt.mul hB_cd)).differentiableAt (by norm_num))
      have hbd_e : ∀ e : ℝ × ℝ, e = (1, 0) ∨ e = (0, 1) →
          ‖fderiv ℝ (fun p ↦ ((frameEta p * frameB s p : ℝ) : ℂ)) (x₀, y₀) e‖ ≤ 5684 := by
        intro e he
        have hfd : HasFDerivAt (fun p ↦ ((frameEta p * frameB s p : ℝ) : ℂ)) _ (x₀, y₀) :=
          Complex.ofRealCLM.hasFDerivAt.comp (x₀, y₀)
            ((contDiff_frameEta.differentiable (by norm_num) (x₀, y₀)).hasFDerivAt.mul
              (hB_cd.differentiableAt (by norm_num)).hasFDerivAt)
        rw [hfd.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real,
          Real.norm_eq_abs, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
          FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        have hη := frameEta_mem_Icc (x₀, y₀); have hB := abs_frameB_le h (x₀, y₀)
        have hdη := abs_fderiv_frameEta_le (x₀, y₀) e he; have hdB := (hAB_fd e he).2
        calc |frameEta (x₀, y₀) * fderiv ℝ (frameB s) (x₀, y₀) e +
              frameB s (x₀, y₀) * fderiv ℝ frameEta (x₀, y₀) e|
            ≤ |frameEta (x₀, y₀)| * |fderiv ℝ (frameB s) (x₀, y₀) e| +
              |frameB s (x₀, y₀)| * |fderiv ℝ frameEta (x₀, y₀) e| := by
                simpa only [abs_mul] using abs_add_le
                  (frameEta (x₀, y₀) * fderiv ℝ (frameB s) (x₀, y₀) e)
                  (frameB s (x₀, y₀) * fderiv ℝ frameEta (x₀, y₀) e)
          _ ≤ 1 * 52 + 88 * 64 := by
              rw [abs_of_nonneg hη.1]
              have m1 := mul_le_mul hη.2 hdB (abs_nonneg _) zero_le_one
              have m2 := mul_le_mul hB hdη (abs_nonneg _) (by norm_num)
              linarith
          _ = 5684 := by norm_num
      have hr1 : 0 ≤ 1 / Δr := by positivity
      have hr2 : 0 ≤ 1 / (r₀ * Δθ) := by positivity
      nlinarith [hbd_e (0, 1) (Or.inr rfl), hbd_e (1, 0) (Or.inl rfl)]
    have htri : ‖U z₀ * (E z₀ * (L z₀ * TauCeti.conjWirtingerDeriv uA z₀ 1 +
          I * TauCeti.conjWirtingerDeriv uB z₀ 1)) +
        E z₀ * TauCeti.conjWirtingerDeriv U z₀ 1‖ ≤
        ‖L z₀‖ * ‖TauCeti.conjWirtingerDeriv uA z₀ 1‖ +
          ‖TauCeti.conjWirtingerDeriv uB z₀ 1‖ + ‖TauCeti.conjWirtingerDeriv U z₀ 1‖ := by
      have hinner : ‖L z₀ * TauCeti.conjWirtingerDeriv uA z₀ 1 +
          I * TauCeti.conjWirtingerDeriv uB z₀ 1‖ ≤
          ‖L z₀‖ * ‖TauCeti.conjWirtingerDeriv uA z₀ 1‖ +
            ‖TauCeti.conjWirtingerDeriv uB z₀ 1‖ := by
        simpa only [norm_mul, Complex.norm_I, one_mul] using norm_add_le
          (L z₀ * TauCeti.conjWirtingerDeriv uA z₀ 1)
          (I * TauCeti.conjWirtingerDeriv uB z₀ 1)
      have h1 := mul_le_mul hE_norm hinner (norm_nonneg _) zero_le_one
      have h2 := mul_le_mul_of_nonneg_right hE_norm
        (norm_nonneg (TauCeti.conjWirtingerDeriv U z₀ 1))
      have h3 := norm_add_le (U z₀ * (E z₀ * (L z₀ * TauCeti.conjWirtingerDeriv uA z₀ 1 +
        I * TauCeti.conjWirtingerDeriv uB z₀ 1))) (E z₀ * TauCeti.conjWirtingerDeriv U z₀ 1)
      simp only [norm_mul, hU_norm, one_mul] at h3
      linarith
    refine htri.trans ?_
    have hLA : ‖L z₀‖ * ‖TauCeti.conjWirtingerDeriv uA z₀ 1‖ ≤
        (|Real.log c₀| + 7) * (68 * (1 / Δr + 1 / (r₀ * Δθ))) :=
      mul_le_mul hL_norm huA_dbar (norm_nonneg _) (by linarith [abs_nonneg (Real.log c₀)])
    unfold frameDerivConst
    nlinarith [abs_nonneg (Real.log c₀)]

end Complex.WickFrame
