/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Planar Axis-Parallel Squares

This module defines closed axis-parallel planar squares `axisSquare z₀ ℓ` in `ℂ` and establishes
their compactness, closedness, Borel measurability, planar Lebesgue measure, emptiness and
nonemptiness characterizations, and monotonicity in the side length.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Complex.axisSquare`: closed axis-parallel planar square centered at `z₀ : ℂ` with side
  length `ℓ : ℝ`.

## Main results

* `PaperLib.Complex.mem_axisSquare_iff`: membership characterization in terms of real and imaginary
  parts.
* `PaperLib.Complex.isCompact_axisSquare`, `PaperLib.Complex.isClosed_axisSquare`,
  `PaperLib.Complex.measurableSet_axisSquare`: topological and measurability properties of
  `axisSquare z₀ ℓ`.
* `PaperLib.Complex.volume_axisSquare`, `PaperLib.Complex.volume_real_axisSquare`: exact planar
  Lebesgue measure `ENNReal.ofReal (max ℓ 0 ^ 2)` and real-valued measure `max ℓ 0 ^ 2`.
* `PaperLib.Complex.axisSquare_zero`, `PaperLib.Complex.axisSquare_eq_empty_iff`,
  `PaperLib.Complex.axisSquare_nonempty_iff`: degenerate, emptiness, and nonemptiness
  characterizations.
* `PaperLib.Complex.axisSquare_mono`, `PaperLib.Complex.axisSquare_subset_two_mul`: monotonicity
  in the side length and doubling inclusion.

## References

* Loukas Grafakos, *Classical Fourier Analysis*, 3rd edition, Graduate Texts in Mathematics,
  Springer, New York (2014), `doi:10.1007/978-1-4939-1194-3`.
-/

public section

namespace PaperLib.Complex

open MeasureTheory Set

/-- The closed axis-parallel planar square centered at `z₀ : ℂ` with side length `ℓ : ℝ`. -/
@[expose] def axisSquare (z₀ : ℂ) (ℓ : ℝ) : Set ℂ :=
  {z : ℂ | |(z - z₀).re| ≤ ℓ / 2 ∧ |(z - z₀).im| ≤ ℓ / 2}

/-- Membership characterization for `axisSquare`. -/
@[simp, grind =]
lemma mem_axisSquare_iff {z₀ z : ℂ} {ℓ : ℝ} :
    z ∈ axisSquare z₀ ℓ ↔ |(z - z₀).re| ≤ ℓ / 2 ∧ |(z - z₀).im| ≤ ℓ / 2 :=
  Iff.rfl

private lemma axisSquare_eq_preimage_prod (z₀ : ℂ) (ℓ : ℝ) :
    axisSquare z₀ ℓ =
      _root_.Complex.equivRealProdCLM ⁻¹'
        (Icc (z₀.re - ℓ / 2) (z₀.re + ℓ / 2) ×ˢ Icc (z₀.im - ℓ / 2) (z₀.im + ℓ / 2)) := by
  ext z
  simp only [mem_axisSquare_iff, mem_preimage, mem_prod, mem_Icc,
    _root_.Complex.equivRealProdCLM_apply, _root_.Complex.sub_re, _root_.Complex.sub_im,
    abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Every closed axis-parallel planar square `axisSquare z₀ ℓ` is compact in `ℂ`. -/
theorem isCompact_axisSquare (z₀ : ℂ) (ℓ : ℝ) : IsCompact (axisSquare z₀ ℓ) := by
  rw [axisSquare_eq_preimage_prod]
  exact _root_.Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
    (isCompact_Icc.prod isCompact_Icc)

/-- Every closed axis-parallel planar square `axisSquare z₀ ℓ` is closed in `ℂ`. -/
theorem isClosed_axisSquare (z₀ : ℂ) (ℓ : ℝ) : IsClosed (axisSquare z₀ ℓ) :=
  (isCompact_axisSquare z₀ ℓ).isClosed

/-- Every closed axis-parallel planar square `axisSquare z₀ ℓ` is Borel measurable in `ℂ`. -/
@[measurability]
theorem measurableSet_axisSquare (z₀ : ℂ) (ℓ : ℝ) : MeasurableSet (axisSquare z₀ ℓ) :=
  (isClosed_axisSquare z₀ ℓ).measurableSet

/-- Planar Lebesgue measure of `axisSquare z₀ ℓ` equals `ENNReal.ofReal (max ℓ 0 ^ 2)`. -/
@[simp]
theorem volume_axisSquare (z₀ : ℂ) (ℓ : ℝ) :
    MeasureTheory.volume (axisSquare z₀ ℓ) = ENNReal.ofReal (max ℓ 0 ^ 2) := by
  have hpre : axisSquare z₀ ℓ =
      _root_.Complex.measurableEquivRealProd ⁻¹'
        (Icc (z₀.re - ℓ / 2) (z₀.re + ℓ / 2) ×ˢ Icc (z₀.im - ℓ / 2) (z₀.im + ℓ / 2)) := by
    rw [axisSquare_eq_preimage_prod]
    rfl
  have hmp : MeasurePreserving _root_.Complex.measurableEquivRealProd
      MeasureTheory.volume (MeasureTheory.volume.prod MeasureTheory.volume) := by
    rw [← Measure.volume_eq_prod]
    exact _root_.Complex.volume_preserving_equiv_real_prod
  rw [hpre, hmp.measure_preimage
    ((measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet),
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  have h1 : z₀.re + ℓ / 2 - (z₀.re - ℓ / 2) = ℓ := by ring
  have h2 : z₀.im + ℓ / 2 - (z₀.im - ℓ / 2) = ℓ := by ring
  rw [h1, h2]
  have hmax : ENNReal.ofReal ℓ = ENNReal.ofReal (max ℓ 0) := by
    rcases le_total ℓ 0 with hℓ | hℓ
    · simp [max_eq_right hℓ, ENNReal.ofReal_of_nonpos hℓ]
    · simp [max_eq_left hℓ]
  rw [hmax, ← ENNReal.ofReal_mul (le_max_right ℓ 0), sq]

/-- Real-valued planar Lebesgue measure of `axisSquare z₀ ℓ` equals `max ℓ 0 ^ 2`. -/
@[simp]
theorem volume_real_axisSquare (z₀ : ℂ) (ℓ : ℝ) :
    MeasureTheory.volume.real (axisSquare z₀ ℓ) = max ℓ 0 ^ 2 := by
  rw [Measure.real, volume_axisSquare, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- An axis-parallel square of side length `0` is the singleton `{z₀}`. -/
@[simp]
theorem axisSquare_zero (z₀ : ℂ) : axisSquare z₀ 0 = {z₀} := by
  ext z
  simp only [mem_axisSquare_iff, zero_div, abs_nonpos_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hre, him⟩
    exact sub_eq_zero.mp (_root_.Complex.ext hre him)
  · rintro rfl
    simp

/-- `axisSquare z₀ ℓ` is empty if and only if `ℓ < 0`. -/
@[simp]
theorem axisSquare_eq_empty_iff {z₀ : ℂ} {ℓ : ℝ} : axisSquare z₀ ℓ = ∅ ↔ ℓ < 0 := by
  rw [eq_empty_iff_forall_notMem]
  constructor
  · intro h
    by_contra hle
    have h0 : 0 ≤ ℓ := not_lt.mp hle
    exact h z₀ (by
      simp only [mem_axisSquare_iff, sub_self, _root_.Complex.zero_re,
        _root_.Complex.zero_im, abs_zero]
      exact ⟨by linarith, by linarith⟩)
  · intro hℓ z hz
    rw [mem_axisSquare_iff] at hz
    linarith [abs_nonneg (z - z₀).re]

/-- `axisSquare z₀ ℓ` is nonempty if and only if `0 ≤ ℓ`. -/
@[simp]
theorem axisSquare_nonempty_iff {z₀ : ℂ} {ℓ : ℝ} : (axisSquare z₀ ℓ).Nonempty ↔ 0 ≤ ℓ := by
  constructor
  · rintro ⟨z, hz⟩
    rw [mem_axisSquare_iff] at hz
    linarith [abs_nonneg (z - z₀).re]
  · intro hℓ
    refine ⟨z₀, ?_⟩
    simp only [mem_axisSquare_iff, sub_self, _root_.Complex.zero_re,
      _root_.Complex.zero_im, abs_zero]
    exact ⟨by linarith, by linarith⟩

/-- Monotonicity of `axisSquare` in the side length. -/
@[gcongr]
theorem axisSquare_mono {z₀ : ℂ} {ℓ₁ ℓ₂ : ℝ} (h : ℓ₁ ≤ ℓ₂) :
    axisSquare z₀ ℓ₁ ⊆ axisSquare z₀ ℓ₂ := by
  intro z hz
  rw [mem_axisSquare_iff] at hz ⊢
  exact ⟨hz.1.trans (by linarith), hz.2.trans (by linarith)⟩

/-- Every nonnegative-side-length square is contained in the concentric square of double side
length. -/
theorem axisSquare_subset_two_mul {z₀ : ℂ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    axisSquare z₀ ℓ ⊆ axisSquare z₀ (2 * ℓ) :=
  axisSquare_mono (by linarith)

end PaperLib.Complex
