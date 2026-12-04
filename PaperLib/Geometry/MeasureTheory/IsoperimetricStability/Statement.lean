/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MeasureTheory.IsoperimetricStability.Basic
public import TauCeti.Analysis.BoundedVariation.Perimeter

import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Isoperimetric
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Canonical Statement of the Figalli–Maggi–Pratelli Quantitative Isoperimetric Inequality

Defines the canonical `Prop` statement
`PaperLib.Geometry.MeasureTheory.QuantitativeIsoperimetricFMP` for the sharp quantitative
Euclidean isoperimetric inequality with dimensional constant
`PaperLib.Geometry.MeasureTheory.fmpIsoperimetricConst n`, its positive-volume formulation
`PaperLib.Geometry.MeasureTheory.QuantitativeIsoperimetricFMPPos` (which avoids the
`0 ^ (0 : ℝ) = 1` degeneracy at `n = 1` and is equivalent for `n ≥ 2`), their real-valued and
squared consequences, and the base cases for zero-asymmetry sets and Euclidean balls.

## Main declarations

* `PaperLib.Geometry.MeasureTheory.QuantitativeIsoperimetricFMP`,
  `PaperLib.Geometry.MeasureTheory.quantitativeIsoperimetricFMP_def`,
  `PaperLib.Geometry.MeasureTheory.quantitativeIsoperimetricFMP_iff`.
* `PaperLib.Geometry.MeasureTheory.QuantitativeIsoperimetricFMPPos`,
  `PaperLib.Geometry.MeasureTheory.QuantitativeIsoperimetricFMP.toPos`,
  `PaperLib.Geometry.MeasureTheory.quantitativeIsoperimetricFMP_iff_pos`.
* Dot-notation consequences:
  `QuantitativeIsoperimetricFMP.mul_one_add_sq_div_le_perimeter_toReal`,
  `QuantitativeIsoperimetricFMP.sq_mul_one_add_two_div_le_perimeter_toReal_sq`,
  `QuantitativeIsoperimetricFMPPos.mul_one_add_sq_div_le_perimeter_toReal`,
  `QuantitativeIsoperimetricFMPPos.sq_mul_one_add_two_div_le_perimeter_toReal_sq`.
* `PaperLib.Geometry.MeasureTheory.quantitativeIsoperimetricFMP_of_fraenkelAsymmetry_eq_zero`,
  `PaperLib.Geometry.MeasureTheory.quantitativeIsoperimetricFMP_ball`.
-/

public section

noncomputable section

namespace PaperLib.Geometry.MeasureTheory

open _root_.MeasureTheory Metric Module Set TauCeti
open scoped ENNReal Pointwise

/-- The **Figalli–Maggi–Pratelli quantitative isoperimetric inequality** in dimension `n`: every
null-measurable set `s ⊆ ℝ^n` of finite volume satisfies
`n ω_n^(1/n) |s|^((n-1)/n) (1 + α(s)^2 / γ_n) ≤ P(s)`.

This statement is intended for dimensions `n ≥ 2`. At `n = 1`, the empty set falsifies it because
`0 ^ ((1 - 1) / 1) = 0 ^ (0 : ℝ) = 1` in Mathlib while `P(∅) = 0`; at `n = 0`, it is degenerate.
For the positive-volume formulation excluding null sets, see `QuantitativeIsoperimetricFMPPos`
and `quantitativeIsoperimetricFMP_iff_pos`. -/
@[expose] def QuantitativeIsoperimetricFMP (n : ℕ) : Prop :=
  ∀ (s : Set (EuclideanSpace ℝ (Fin n))), NullMeasurableSet s volume → volume s ≠ ∞ →
    ENNReal.ofReal ((n : ℝ) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ^ ((n : ℝ)⁻¹) *
        (volume.real s) ^ (((n : ℝ) - 1) / (n : ℝ)) *
        (1 + fraenkelAsymmetry volume s ^ 2 / fmpIsoperimetricConst n)) ≤
      TauCeti.perimeter volume ⊤ s

/-- Definitional unfolding of `QuantitativeIsoperimetricFMP`. -/
theorem quantitativeIsoperimetricFMP_def (n : ℕ) :
    QuantitativeIsoperimetricFMP n =
      (∀ (s : Set (EuclideanSpace ℝ (Fin n))), NullMeasurableSet s volume → volume s ≠ ∞ →
        ENNReal.ofReal ((n : ℝ) *
            volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ^ ((n : ℝ)⁻¹) *
            (volume.real s) ^ (((n : ℝ) - 1) / (n : ℝ)) *
            (1 + fraenkelAsymmetry volume s ^ 2 / fmpIsoperimetricConst n)) ≤
          TauCeti.perimeter volume ⊤ s) := rfl

/-- Characterization of `QuantitativeIsoperimetricFMP`. -/
theorem quantitativeIsoperimetricFMP_iff (n : ℕ) :
    QuantitativeIsoperimetricFMP n ↔
      ∀ (s : Set (EuclideanSpace ℝ (Fin n))), NullMeasurableSet s volume → volume s ≠ ∞ →
        ENNReal.ofReal ((n : ℝ) *
            volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ^ ((n : ℝ)⁻¹) *
            (volume.real s) ^ (((n : ℝ) - 1) / (n : ℝ)) *
            (1 + fraenkelAsymmetry volume s ^ 2 / fmpIsoperimetricConst n)) ≤
          TauCeti.perimeter volume ⊤ s := Iff.rfl

/-- The non-degenerate **Figalli–Maggi–Pratelli quantitative isoperimetric inequality** in
dimension `n`: every null-measurable set `s ⊆ ℝ^n` of positive finite volume
(`volume s ≠ 0` and `volume s ≠ ∞`) satisfies
`n ω_n^(1/n) |s|^((n-1)/n) (1 + α(s)^2 / γ_n) ≤ P(s)`.

Requiring `volume s ≠ 0` avoids the `0 ^ (0 : ℝ) = 1` degeneracy at `n = 1` on null sets; for
`n ≥ 2` this formulation is equivalent to `QuantitativeIsoperimetricFMP n` (see
`quantitativeIsoperimetricFMP_iff_pos`). -/
@[expose] def QuantitativeIsoperimetricFMPPos (n : ℕ) : Prop :=
  ∀ (s : Set (EuclideanSpace ℝ (Fin n))), NullMeasurableSet s volume →
    volume s ≠ 0 → volume s ≠ ∞ →
    ENNReal.ofReal ((n : ℝ) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ^ ((n : ℝ)⁻¹) *
        (volume.real s) ^ (((n : ℝ) - 1) / (n : ℝ)) *
        (1 + fraenkelAsymmetry volume s ^ 2 / fmpIsoperimetricConst n)) ≤
      TauCeti.perimeter volume ⊤ s

/-- `QuantitativeIsoperimetricFMP n` implies the positive-volume formulation
`QuantitativeIsoperimetricFMPPos n`. -/
theorem QuantitativeIsoperimetricFMP.toPos {n : ℕ} (h : QuantitativeIsoperimetricFMP n) :
    QuantitativeIsoperimetricFMPPos n :=
  fun s hs _ hfin => h s hs hfin

/-- In dimension `n ≥ 2`, `QuantitativeIsoperimetricFMP n` is equivalent to the positive-volume
formulation `QuantitativeIsoperimetricFMPPos n`, since sets of zero volume satisfy the inequality
trivially when `(n - 1) / n > 0`. -/
theorem quantitativeIsoperimetricFMP_iff_pos {n : ℕ} (hn : 2 ≤ n) :
    QuantitativeIsoperimetricFMP n ↔ QuantitativeIsoperimetricFMPPos n := by
  refine ⟨fun h => h.toPos, fun h s hs hfin => ?_⟩
  rcases eq_or_ne (volume s) 0 with hs0 | hs0
  · have hexp_pos : (0 : ℝ) < ((n : ℝ) - 1) / (n : ℝ) := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.2 hn
      exact div_pos (by linarith) (by linarith)
    rw [show volume.real s = 0 by simp [measureReal_def, hs0], Real.zero_rpow hexp_pos.ne',
      mul_zero, zero_mul, ENNReal.ofReal_zero]
    exact zero_le
  · exact h s hs hs0 hfin

/-- Real-valued form of `QuantitativeIsoperimetricFMP` for sets of finite perimeter (intended for
`n ≥ 2`; at `n = 1` the hypothesis `QuantitativeIsoperimetricFMP 1` is vacuous). -/
theorem QuantitativeIsoperimetricFMP.mul_one_add_sq_div_le_perimeter_toReal {n : ℕ}
    (h : QuantitativeIsoperimetricFMP n) {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ∞) (hP : perimeter volume ⊤ s ≠ ∞) :
    (n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ^ ((n : ℝ)⁻¹) *
        (volume.real s) ^ (((n : ℝ) - 1) / (n : ℝ)) *
        (1 + fraenkelAsymmetry volume s ^ 2 / fmpIsoperimetricConst n) ≤
      (perimeter volume ⊤ s).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hP).1 (h s hs hfin)

/-- Squared real-valued form of `QuantitativeIsoperimetricFMP` in dimension `n ≥ 2` for sets of
finite perimeter, dropping the nonnegative `(α(s)^2 / γ_n)^2` term. -/
theorem QuantitativeIsoperimetricFMP.sq_mul_one_add_two_div_le_perimeter_toReal_sq {n : ℕ}
    (h : QuantitativeIsoperimetricFMP n) (hn : 2 ≤ n) {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ∞) (hP : perimeter volume ⊤ s ≠ ∞) :
    ((n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ^ ((n : ℝ)⁻¹) *
          (volume.real s) ^ (((n : ℝ) - 1) / (n : ℝ))) ^ 2 *
        (1 + 2 * fraenkelAsymmetry volume s ^ 2 / fmpIsoperimetricConst n) ≤
      (perimeter volume ⊤ s).toReal ^ 2 := by
  have hlin := h.mul_one_add_sq_div_le_perimeter_toReal hs hfin hP
  set A : ℝ := (n : ℝ) *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ^ ((n : ℝ)⁻¹) *
      (volume.real s) ^ (((n : ℝ) - 1) / (n : ℝ))
  set t : ℝ := fraenkelAsymmetry volume s ^ 2 / fmpIsoperimetricConst n
  have hA_nn : 0 ≤ A :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg measureReal_nonneg _))
      (Real.rpow_nonneg measureReal_nonneg _)
  have ht_nn : 0 ≤ t := div_nonneg (sq_nonneg _) (fmpIsoperimetricConst_pos hn).le
  have hsq : (A * (1 + t)) ^ 2 ≤ (perimeter volume ⊤ s).toReal ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hA_nn (by linarith)) hlin 2
  have hexpand : A ^ 2 * (1 + 2 * t) ≤ (A * (1 + t)) ^ 2 := by
    nlinarith [sq_nonneg A, sq_nonneg t]
  rw [show 2 * fraenkelAsymmetry volume s ^ 2 / fmpIsoperimetricConst n = 2 * t by
    simp only [t]; ring]
  exact hexpand.trans hsq

/-- Real-valued form of `QuantitativeIsoperimetricFMPPos` for sets of positive finite volume and
finite perimeter. -/
theorem QuantitativeIsoperimetricFMPPos.mul_one_add_sq_div_le_perimeter_toReal {n : ℕ}
    (h : QuantitativeIsoperimetricFMPPos n) {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : NullMeasurableSet s volume) (hs0 : volume s ≠ 0) (hfin : volume s ≠ ∞)
    (hP : perimeter volume ⊤ s ≠ ∞) :
    (n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ^ ((n : ℝ)⁻¹) *
        (volume.real s) ^ (((n : ℝ) - 1) / (n : ℝ)) *
        (1 + fraenkelAsymmetry volume s ^ 2 / fmpIsoperimetricConst n) ≤
      (perimeter volume ⊤ s).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hP).1 (h s hs hs0 hfin)

/-- Squared real-valued form of `QuantitativeIsoperimetricFMPPos` in dimension `n ≥ 2` for sets of
finite volume and finite perimeter, dropping the nonnegative `(α(s)^2 / γ_n)^2` term. -/
theorem QuantitativeIsoperimetricFMPPos.sq_mul_one_add_two_div_le_perimeter_toReal_sq {n : ℕ}
    (h : QuantitativeIsoperimetricFMPPos n) (hn : 2 ≤ n) {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ∞) (hP : perimeter volume ⊤ s ≠ ∞) :
    ((n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ^ ((n : ℝ)⁻¹) *
          (volume.real s) ^ (((n : ℝ) - 1) / (n : ℝ))) ^ 2 *
        (1 + 2 * fraenkelAsymmetry volume s ^ 2 / fmpIsoperimetricConst n) ≤
      (perimeter volume ⊤ s).toReal ^ 2 :=
  ((quantitativeIsoperimetricFMP_iff_pos hn).2 h).sq_mul_one_add_two_div_le_perimeter_toReal_sq
    hn hs hfin hP

/-- The Figalli–Maggi–Pratelli quantitative isoperimetric inequality holds for every finite-volume
null-measurable set of zero Fraenkel asymmetry in dimension `n ≥ 2`. -/
theorem quantitativeIsoperimetricFMP_of_fraenkelAsymmetry_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ∞)
    (hα : fraenkelAsymmetry volume s = 0) :
    ENNReal.ofReal ((n : ℝ) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ^ ((n : ℝ)⁻¹) *
        (volume.real s) ^ (((n : ℝ) - 1) / (n : ℝ)) *
        (1 + fraenkelAsymmetry volume s ^ 2 / fmpIsoperimetricConst n)) ≤
      perimeter volume ⊤ s := by
  rw [hα, sq, mul_zero, zero_div, add_zero, mul_one]
  rcases eq_or_ne (volume s) 0 with hs0 | hs0
  · have hexp_pos : (0 : ℝ) < ((n : ℝ) - 1) / (n : ℝ) := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.2 hn
      exact div_pos (by linarith) (by linarith)
    rw [show volume.real s = 0 by simp [measureReal_def, hs0], Real.zero_rpow hexp_pos.ne',
      mul_zero, ENNReal.ofReal_zero]
    exact zero_le
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [show ((n : ℝ) - 1) / (n : ℝ) = 1 - (n : ℝ)⁻¹ by rw [sub_div, div_self hn_ne, one_div]]
    simpa only [finrank_euclideanSpace_fin] using
      hs.ofReal_mul_volume_real_rpow_mul_le_perimeter hfin hs0

/-- The Figalli–Maggi–Pratelli quantitative isoperimetric inequality holds for every open ball
`Metric.ball c r` in dimension `n ≥ 2`. -/
theorem quantitativeIsoperimetricFMP_ball {n : ℕ} (hn : 2 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ENNReal.ofReal ((n : ℝ) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ^ ((n : ℝ)⁻¹) *
        (volume.real (Metric.ball c r)) ^ (((n : ℝ) - 1) / (n : ℝ)) *
        (1 + fraenkelAsymmetry volume (Metric.ball c r) ^ 2 / fmpIsoperimetricConst n)) ≤
      perimeter volume ⊤ (Metric.ball c r) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact quantitativeIsoperimetricFMP_of_fraenkelAsymmetry_eq_zero hn
    measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne (fraenkelAsymmetry_ball volume c r)

end PaperLib.Geometry.MeasureTheory
