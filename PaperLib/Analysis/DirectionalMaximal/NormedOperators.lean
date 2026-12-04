module

public import PaperLib.Analysis.DirectionalMaximal.LineMaximal

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Normed-Space Directional and Line Maximal Operators

This module defines normed-space (`F`-valued, for `[NormedAddCommGroup F]`) versions of the
uncentered angle-based and slope-based directional maximal operators, the angle-based line maximal
operator, and their $L^p(\\mathbb{R}^2; F)$ operator norms and boundedness predicates, extending
`PaperLib.Analysis.DirectionalMaximal.Defs` and
`PaperLib.Analysis.DirectionalMaximal.LineMaximal`.

When `[NormedSpace ℝ F]` and `[Nontrivial F]` hold (in particular for `F = ℂ`), every operator norm
coincides identically with its real-valued counterpart, yielding normed-space boundedness
equivalences and Kakeya-type unboundedness for `1 ≤ p < ∞`.
-/

public section

namespace MeasureTheory

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Real

/-! ### Normed-space maximal operators -/

section NormedMaximalOps

variable {F : Type*} [NormedAddCommGroup F]

/-- The uncentered planar directional maximal operator associated with an angle set `Θ`, acting on
functions taking values in a normed additive commutative group `F`. -/
noncomputable def directionalMaximalAngleOpOn (Θ : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ :=
  ⨆ (R : PlanarRect) (_ : R.angle ∈ Θ) (_ : x ∈ R.toSet),
    (volume R.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖f y‖ₑ

lemma directionalMaximalAngleOpOn_def (Θ : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalAngleOpOn Θ f x =
      ⨆ (R : PlanarRect) (_ : R.angle ∈ Θ) (_ : x ∈ R.toSet),
        (volume R.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖f y‖ₑ := by rfl

/-- The uncentered planar directional maximal operator associated with a slope set `Ω`, acting on
functions taking values in a normed additive commutative group `F`. -/
noncomputable def directionalMaximalOpOn (Ω : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ :=
  ⨆ (R : PlanarRect) (_ : R.HasSlopeIn Ω) (_ : x ∈ R.toSet),
    (volume R.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖f y‖ₑ

lemma directionalMaximalOpOn_def (Ω : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalOpOn Ω f x =
      ⨆ (R : PlanarRect) (_ : R.HasSlopeIn Ω) (_ : x ∈ R.toSet),
        (volume R.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖f y‖ₑ := by rfl

/-- The angle-based line maximal operator along angles `Θ ⊆ ℝ`, taking the supremum of
one-dimensional averages over unit-speed segments `{x + s • dirVec θ | s ∈ [-h, h]}`. -/
noncomputable def lineMaximalAngleOp (Θ : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ :=
  ⨆ (θ ∈ Θ) (h : ℝ) (_ : 0 < h),
    (ENNReal.ofReal (2 * h))⁻¹ *
      ∫⁻ s in Set.Icc (-h) h, ‖f (x + s • PlanarRect.dirVec θ)‖ₑ

lemma lineMaximalAngleOp_def (Θ : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) :
    lineMaximalAngleOp Θ f x =
      ⨆ (θ ∈ Θ) (h : ℝ) (_ : 0 < h),
        (ENNReal.ofReal (2 * h))⁻¹ *
          ∫⁻ s in Set.Icc (-h) h, ‖f (x + s • PlanarRect.dirVec θ)‖ₑ := by rfl

lemma directionalMaximalAngleOpOn_real (Θ : Set ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalAngleOpOn Θ f x = directionalMaximalAngleOp Θ f x := by
  rw [directionalMaximalAngleOpOn_def, directionalMaximalAngleOp_def]

lemma directionalMaximalOpOn_real (Ω : Set ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalOpOn Ω f x = directionalMaximalOp Ω f x := by
  rw [directionalMaximalOpOn_def, directionalMaximalOp_def]

lemma directionalMaximalAngleOpOn_eq_norm (Θ : Set ℝ) (f : EuclideanSpace ℝ (Fin 2) → F)
    (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalAngleOpOn Θ f x =
      directionalMaximalAngleOp Θ (fun y ↦ ‖f y‖) x := by
  simp [directionalMaximalAngleOpOn_def, directionalMaximalAngleOp_def]

lemma directionalMaximalOpOn_eq_norm (Ω : Set ℝ) (f : EuclideanSpace ℝ (Fin 2) → F)
    (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalOpOn Ω f x = directionalMaximalOp Ω (fun y ↦ ‖f y‖) x := by
  simp [directionalMaximalOpOn_def, directionalMaximalOp_def]

lemma lineMaximalOp_eq_norm (Ω : Set ℝ) (f : EuclideanSpace ℝ (Fin 2) → F)
    (x : EuclideanSpace ℝ (Fin 2)) :
    lineMaximalOp Ω f x = lineMaximalOp Ω (fun y ↦ ‖f y‖) x := by
  simp [lineMaximalOp_def]

lemma centeredDirectionalMaximalOp_eq_norm (Ω : Set ℝ) (f : EuclideanSpace ℝ (Fin 2) → F)
    (x : EuclideanSpace ℝ (Fin 2)) :
    centeredDirectionalMaximalOp Ω f x =
      centeredDirectionalMaximalOp Ω (fun y ↦ ‖f y‖) x := by
  simp [centeredDirectionalMaximalOp_def]

lemma lineMaximalAngleOp_eq_norm (Θ : Set ℝ) (f : EuclideanSpace ℝ (Fin 2) → F)
    (x : EuclideanSpace ℝ (Fin 2)) :
    lineMaximalAngleOp Θ f x = lineMaximalAngleOp Θ (fun y ↦ ‖f y‖) x := by
  simp [lineMaximalAngleOp_def]

lemma directionalMaximalOpOn_eq_angleOp (Ω : Set ℝ) (f : EuclideanSpace ℝ (Fin 2) → F)
    (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalOpOn Ω f x = directionalMaximalAngleOpOn (slopeToAngle '' Ω) f x := by
  simp only [directionalMaximalOpOn, directionalMaximalAngleOpOn,
    hasSlopeIn_iff_angle_mem_slopeToAngle_image]

/-- Equivalence between the slope-based line maximal operator and the angle-based line maximal
operator evaluated on `slopeToAngle '' Ω`. -/
lemma lineMaximalOp_eq_angleOp (Ω : Set ℝ) (f : EuclideanSpace ℝ (Fin 2) → F)
    (x : EuclideanSpace ℝ (Fin 2)) :
    lineMaximalOp Ω f x = lineMaximalAngleOp (slopeToAngle '' Ω) f x := by
  rw [lineMaximalOp_eq_iSup_dirVec, lineMaximalAngleOp_def]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ω ↦ iSup_le fun hω ↦ iSup_le fun h ↦ iSup_le fun hh ↦ ?_
    exact le_iSup_of_le (slopeToAngle ω) (le_iSup_of_le ⟨ω, hω, rfl⟩
      (le_iSup_of_le h (le_iSup_of_le hh le_rfl)))
  · refine iSup_le fun θ ↦ iSup_le fun ⟨ω, hω, hθ⟩ ↦ iSup_le fun h ↦ iSup_le fun hh ↦ ?_
    rw [← hθ]
    exact le_iSup_of_le ω (le_iSup_of_le hω (le_iSup_of_le h (le_iSup_of_le hh le_rfl)))

lemma avg_le_directionalMaximalAngleOpOn {Θ : Set ℝ} {f : EuclideanSpace ℝ (Fin 2) → F}
    {R : PlanarRect} (hθ : R.angle ∈ Θ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ R.toSet) :
    (volume R.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖f y‖ₑ ≤ directionalMaximalAngleOpOn Θ f x :=
  le_iSup_of_le R (le_iSup_of_le hθ (le_iSup_of_le hx le_rfl))

lemma directionalMaximalAngleOpOn_le_iff {Θ : Set ℝ} {f : EuclideanSpace ℝ (Fin 2) → F}
    {x : EuclideanSpace ℝ (Fin 2)} {C : ℝ≥0∞} :
    directionalMaximalAngleOpOn Θ f x ≤ C ↔
      ∀ R : PlanarRect, R.angle ∈ Θ → x ∈ R.toSet →
        (volume R.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖f y‖ₑ ≤ C := by
  simp only [directionalMaximalAngleOpOn, iSup_le_iff]

lemma directionalMaximalAngleOpOn_mono_angles {Θ₁ Θ₂ : Set ℝ} (h : Θ₁ ⊆ Θ₂)
    (f : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalAngleOpOn Θ₁ f x ≤ directionalMaximalAngleOpOn Θ₂ f x :=
  directionalMaximalAngleOpOn_le_iff.mpr fun _ hθ hx ↦
    avg_le_directionalMaximalAngleOpOn (h hθ) hx

lemma directionalMaximalAngleOpOn_mono_fun {Θ : Set ℝ} {f g : EuclideanSpace ℝ (Fin 2) → F}
    (h : ∀ y, ‖f y‖ₑ ≤ ‖g y‖ₑ) (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalAngleOpOn Θ f x ≤ directionalMaximalAngleOpOn Θ g x :=
  directionalMaximalAngleOpOn_le_iff.mpr fun _ hθ hx ↦
    (mul_le_mul_right (lintegral_mono h) _).trans (avg_le_directionalMaximalAngleOpOn hθ hx)

@[simp] lemma directionalMaximalAngleOpOn_zero (Θ : Set ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalAngleOpOn Θ (0 : EuclideanSpace ℝ (Fin 2) → F) x = 0 := by
  simp [directionalMaximalAngleOpOn]

@[simp] lemma directionalMaximalAngleOpOn_empty (f : EuclideanSpace ℝ (Fin 2) → F)
    (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalAngleOpOn ∅ f x = 0 := by
  simp [directionalMaximalAngleOpOn]

lemma avg_le_directionalMaximalOpOn {Ω : Set ℝ} {f : EuclideanSpace ℝ (Fin 2) → F}
    {R : PlanarRect} (hR : R.HasSlopeIn Ω) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ R.toSet) :
    (volume R.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖f y‖ₑ ≤ directionalMaximalOpOn Ω f x :=
  le_iSup_of_le R (le_iSup_of_le hR (le_iSup_of_le hx le_rfl))

lemma directionalMaximalOpOn_le_iff {Ω : Set ℝ} {f : EuclideanSpace ℝ (Fin 2) → F}
    {x : EuclideanSpace ℝ (Fin 2)} {C : ℝ≥0∞} :
    directionalMaximalOpOn Ω f x ≤ C ↔
      ∀ R : PlanarRect, R.HasSlopeIn Ω → x ∈ R.toSet →
        (volume R.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖f y‖ₑ ≤ C := by
  simp only [directionalMaximalOpOn, iSup_le_iff]

lemma directionalMaximalOpOn_mono_slopes {Ω₁ Ω₂ : Set ℝ} (h : Ω₁ ⊆ Ω₂)
    (f : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalOpOn Ω₁ f x ≤ directionalMaximalOpOn Ω₂ f x := by
  rw [directionalMaximalOpOn_eq_angleOp, directionalMaximalOpOn_eq_angleOp]
  exact directionalMaximalAngleOpOn_mono_angles (image_mono h) f x

lemma directionalMaximalOpOn_mono_fun {Ω : Set ℝ} {f g : EuclideanSpace ℝ (Fin 2) → F}
    (h : ∀ y, ‖f y‖ₑ ≤ ‖g y‖ₑ) (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalOpOn Ω f x ≤ directionalMaximalOpOn Ω g x := by
  rw [directionalMaximalOpOn_eq_angleOp, directionalMaximalOpOn_eq_angleOp]
  exact directionalMaximalAngleOpOn_mono_fun h x

@[simp] lemma directionalMaximalOpOn_zero (Ω : Set ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalOpOn Ω (0 : EuclideanSpace ℝ (Fin 2) → F) x = 0 := by
  simp [directionalMaximalOpOn]

@[simp] lemma directionalMaximalOpOn_empty (f : EuclideanSpace ℝ (Fin 2) → F)
    (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalOpOn ∅ f x = 0 := by
  simp [directionalMaximalOpOn, PlanarRect.hasSlopeIn_iff]

lemma avg_le_lineMaximalAngleOp {Θ : Set ℝ} {f : EuclideanSpace ℝ (Fin 2) → F}
    {θ : ℝ} (hθ : θ ∈ Θ) {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin 2)) :
    (ENNReal.ofReal (2 * h))⁻¹ *
        ∫⁻ s in Set.Icc (-h) h, ‖f (x + s • PlanarRect.dirVec θ)‖ₑ ≤
      lineMaximalAngleOp Θ f x :=
  le_iSup_of_le θ (le_iSup_of_le hθ (le_iSup_of_le h (le_iSup_of_le hh le_rfl)))

lemma lineMaximalAngleOp_le_iff {Θ : Set ℝ} {f : EuclideanSpace ℝ (Fin 2) → F}
    {x : EuclideanSpace ℝ (Fin 2)} {C : ℝ≥0∞} :
    lineMaximalAngleOp Θ f x ≤ C ↔
      ∀ θ ∈ Θ, ∀ h : ℝ, 0 < h →
        (ENNReal.ofReal (2 * h))⁻¹ *
          ∫⁻ s in Set.Icc (-h) h, ‖f (x + s • PlanarRect.dirVec θ)‖ₑ ≤ C := by
  simp only [lineMaximalAngleOp, iSup_le_iff]

lemma lineMaximalAngleOp_mono_angles {Θ₁ Θ₂ : Set ℝ} (h : Θ₁ ⊆ Θ₂)
    (f : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) :
    lineMaximalAngleOp Θ₁ f x ≤ lineMaximalAngleOp Θ₂ f x :=
  lineMaximalAngleOp_le_iff.mpr fun _ hθ _ hh ↦ avg_le_lineMaximalAngleOp (h hθ) hh x

lemma lineMaximalAngleOp_mono_fun {Θ : Set ℝ} {f g : EuclideanSpace ℝ (Fin 2) → F}
    (h : ∀ y, ‖f y‖ₑ ≤ ‖g y‖ₑ) (x : EuclideanSpace ℝ (Fin 2)) :
    lineMaximalAngleOp Θ f x ≤ lineMaximalAngleOp Θ g x :=
  lineMaximalAngleOp_le_iff.mpr fun _ hθ _ hh ↦
    (mul_le_mul_right (lintegral_mono fun _ ↦ h _) _).trans (avg_le_lineMaximalAngleOp hθ hh x)

@[simp] lemma lineMaximalAngleOp_zero (Θ : Set ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lineMaximalAngleOp Θ (0 : EuclideanSpace ℝ (Fin 2) → F) x = 0 := by
  simp [lineMaximalAngleOp]

@[simp] lemma lineMaximalAngleOp_empty (f : EuclideanSpace ℝ (Fin 2) → F)
    (x : EuclideanSpace ℝ (Fin 2)) : lineMaximalAngleOp ∅ f x = 0 := by
  simp [lineMaximalAngleOp]

/-- Every strict superlevel set of `directionalMaximalAngleOpOn Θ f` is open. -/
theorem isOpen_lt_directionalMaximalAngleOpOn (Θ : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → F) (t : ℝ≥0∞) :
    IsOpen {x | t < directionalMaximalAngleOpOn Θ f x} := by
  have h : {x | t < directionalMaximalAngleOpOn Θ f x} =
      {x | t < directionalMaximalAngleOp Θ (fun y ↦ ‖f y‖) x} := by
    ext x; simp only [mem_ofPred_eq, directionalMaximalAngleOpOn_eq_norm]
  rw [h]
  exact isOpen_lt_directionalMaximalAngleOp Θ (fun y ↦ ‖f y‖) t

/-- The normed-space angle-based directional maximal operator is Borel measurable. -/
theorem measurable_directionalMaximalAngleOpOn (Θ : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → F) :
    Measurable (directionalMaximalAngleOpOn Θ f) :=
  measurable_of_Ioi fun t ↦ (isOpen_lt_directionalMaximalAngleOpOn Θ f t).measurableSet

/-- Every strict superlevel set of `directionalMaximalOpOn Ω f` is open. -/
theorem isOpen_lt_directionalMaximalOpOn (Ω : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → F) (t : ℝ≥0∞) :
    IsOpen {x | t < directionalMaximalOpOn Ω f x} := by
  have h : {x | t < directionalMaximalOpOn Ω f x} =
      {x | t < directionalMaximalOp Ω (fun y ↦ ‖f y‖) x} := by
    ext x; simp only [mem_ofPred_eq, directionalMaximalOpOn_eq_norm]
  rw [h, show {x | t < directionalMaximalOp Ω (fun y ↦ ‖f y‖) x} =
      {x | t < directionalMaximalAngleOp (slopeToAngle '' Ω) (fun y ↦ ‖f y‖) x} by
    ext x; simp [directionalMaximalOp_eq_angleOp]]
  exact isOpen_lt_directionalMaximalAngleOp (slopeToAngle '' Ω) (fun y ↦ ‖f y‖) t

/-- The normed-space slope-based directional maximal operator is Borel measurable. -/
theorem measurable_directionalMaximalOpOn (Ω : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → F) :
    Measurable (directionalMaximalOpOn Ω f) :=
  measurable_of_Ioi fun t ↦ (isOpen_lt_directionalMaximalOpOn Ω f t).measurableSet

/-- Pointwise comparison between `centeredDirectionalMaximalOp` and `directionalMaximalOpOn` for
functions taking values in `F`. -/
theorem centeredDirectionalMaximalOp_le_directionalMaximalOpOn (Ω : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) :
    centeredDirectionalMaximalOp Ω f x ≤ directionalMaximalOpOn Ω f x := by
  rw [centeredDirectionalMaximalOp_eq_norm, directionalMaximalOpOn_eq_norm]
  exact centeredDirectionalMaximalOp_le_directionalMaximalOp Ω (fun y ↦ ‖f y‖) x

/-- Pointwise comparison `directionalMaximalOpOn Ω f x ≤ 4 * centeredDirectionalMaximalOp Ω f x`
for functions taking values in `F`. -/
theorem directionalMaximalOpOn_le_four_mul_centeredDirectionalMaximalOp (Ω : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalOpOn Ω f x ≤ 4 * centeredDirectionalMaximalOp Ω f x := by
  rw [centeredDirectionalMaximalOp_eq_norm, directionalMaximalOpOn_eq_norm]
  exact directionalMaximalOp_le_four_mul_centeredDirectionalMaximalOp Ω (fun y ↦ ‖f y‖) x

end NormedMaximalOps

/-! ### Normed-space $L^p$ operator norms and real equivalence -/

section NormedLpNorms

/-- The $L^p(\mathbb{R}^2; F)$ operator norm of the slope-based line maximal operator. -/
noncomputable def lineMaximalLpNormOn (F : Type*) [NormedAddCommGroup F]
    (Ω : Set ℝ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (f : EuclideanSpace ℝ (Fin 2) → F) (_ : MemLp f p volume) (_ : eLpNorm f p volume ≠ 0),
    eLpNorm (lineMaximalOp Ω f) p volume / eLpNorm f p volume

lemma lineMaximalLpNormOn_def (F : Type*) [NormedAddCommGroup F] (Ω : Set ℝ) (p : ℝ≥0∞) :
    lineMaximalLpNormOn F Ω p =
      ⨆ (f : EuclideanSpace ℝ (Fin 2) → F) (_ : MemLp f p volume) (_ : eLpNorm f p volume ≠ 0),
        eLpNorm (lineMaximalOp Ω f) p volume / eLpNorm f p volume := by rfl

/-- Predicate expressing $L^p(\mathbb{R}^2; F)$ boundedness of the line maximal operator. -/
def IsLineMaximalBoundedOn (F : Type*) [NormedAddCommGroup F]
    (Ω : Set ℝ) (p : ℝ≥0∞) : Prop :=
  lineMaximalLpNormOn F Ω p < ⊤

lemma isLineMaximalBoundedOn_def (F : Type*) [NormedAddCommGroup F] (Ω : Set ℝ) (p : ℝ≥0∞) :
    IsLineMaximalBoundedOn F Ω p ↔ lineMaximalLpNormOn F Ω p < ⊤ := by rfl

/-- The $L^p(\mathbb{R}^2; F)$ operator norm of the centered directional maximal operator. -/
noncomputable def centeredDirectionalMaximalLpNormOn (F : Type*) [NormedAddCommGroup F]
    (Ω : Set ℝ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (f : EuclideanSpace ℝ (Fin 2) → F) (_ : MemLp f p volume) (_ : eLpNorm f p volume ≠ 0),
    eLpNorm (centeredDirectionalMaximalOp Ω f) p volume / eLpNorm f p volume

lemma centeredDirectionalMaximalLpNormOn_def (F : Type*) [NormedAddCommGroup F]
    (Ω : Set ℝ) (p : ℝ≥0∞) :
    centeredDirectionalMaximalLpNormOn F Ω p =
      ⨆ (f : EuclideanSpace ℝ (Fin 2) → F) (_ : MemLp f p volume) (_ : eLpNorm f p volume ≠ 0),
        eLpNorm (centeredDirectionalMaximalOp Ω f) p volume / eLpNorm f p volume := by rfl

/-- Predicate expressing $L^p(\mathbb{R}^2; F)$ boundedness of the centered directional maximal
operator. -/
def IsCenteredDirectionalMaximalBoundedOn (F : Type*) [NormedAddCommGroup F]
    (Ω : Set ℝ) (p : ℝ≥0∞) : Prop :=
  centeredDirectionalMaximalLpNormOn F Ω p < ⊤

lemma isCenteredDirectionalMaximalBoundedOn_def (F : Type*) [NormedAddCommGroup F]
    (Ω : Set ℝ) (p : ℝ≥0∞) :
    IsCenteredDirectionalMaximalBoundedOn F Ω p ↔
      centeredDirectionalMaximalLpNormOn F Ω p < ⊤ := by rfl

/-- The $L^p(\mathbb{R}^2; F)$ operator norm of the uncentered slope-based directional maximal
operator. -/
noncomputable def directionalMaximalLpNormOn (F : Type*) [NormedAddCommGroup F]
    (Ω : Set ℝ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (f : EuclideanSpace ℝ (Fin 2) → F) (_ : MemLp f p volume) (_ : eLpNorm f p volume ≠ 0),
    eLpNorm (directionalMaximalOpOn Ω f) p volume / eLpNorm f p volume

lemma directionalMaximalLpNormOn_def (F : Type*) [NormedAddCommGroup F]
    (Ω : Set ℝ) (p : ℝ≥0∞) :
    directionalMaximalLpNormOn F Ω p =
      ⨆ (f : EuclideanSpace ℝ (Fin 2) → F) (_ : MemLp f p volume) (_ : eLpNorm f p volume ≠ 0),
        eLpNorm (directionalMaximalOpOn Ω f) p volume / eLpNorm f p volume := by rfl

/-- Predicate expressing $L^p(\mathbb{R}^2; F)$ boundedness of the uncentered slope-based
directional maximal operator. -/
def IsDirectionalMaximalBoundedOn (F : Type*) [NormedAddCommGroup F]
    (Ω : Set ℝ) (p : ℝ≥0∞) : Prop :=
  directionalMaximalLpNormOn F Ω p < ⊤

lemma isDirectionalMaximalBoundedOn_def (F : Type*) [NormedAddCommGroup F]
    (Ω : Set ℝ) (p : ℝ≥0∞) :
    IsDirectionalMaximalBoundedOn F Ω p ↔ directionalMaximalLpNormOn F Ω p < ⊤ := by rfl

/-- The $L^p(\mathbb{R}^2; F)$ operator norm of the uncentered angle-based directional maximal
operator. -/
noncomputable def directionalMaximalAngleLpNormOn (F : Type*) [NormedAddCommGroup F]
    (Θ : Set ℝ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (f : EuclideanSpace ℝ (Fin 2) → F) (_ : MemLp f p volume) (_ : eLpNorm f p volume ≠ 0),
    eLpNorm (directionalMaximalAngleOpOn Θ f) p volume / eLpNorm f p volume

lemma directionalMaximalAngleLpNormOn_def (F : Type*) [NormedAddCommGroup F]
    (Θ : Set ℝ) (p : ℝ≥0∞) :
    directionalMaximalAngleLpNormOn F Θ p =
      ⨆ (f : EuclideanSpace ℝ (Fin 2) → F) (_ : MemLp f p volume) (_ : eLpNorm f p volume ≠ 0),
        eLpNorm (directionalMaximalAngleOpOn Θ f) p volume / eLpNorm f p volume := by rfl

/-- Predicate expressing $L^p(\mathbb{R}^2; F)$ boundedness of the uncentered angle-based
directional maximal operator. -/
def IsDirectionalMaximalAngleBoundedOn (F : Type*) [NormedAddCommGroup F]
    (Θ : Set ℝ) (p : ℝ≥0∞) : Prop :=
  directionalMaximalAngleLpNormOn F Θ p < ⊤

lemma isDirectionalMaximalAngleBoundedOn_def (F : Type*) [NormedAddCommGroup F]
    (Θ : Set ℝ) (p : ℝ≥0∞) :
    IsDirectionalMaximalAngleBoundedOn F Θ p ↔
      directionalMaximalAngleLpNormOn F Θ p < ⊤ := by rfl

/-- The $L^p(\mathbb{R}^2; F)$ operator norm of the angle-based line maximal operator. -/
noncomputable def lineMaximalAngleLpNormOn (F : Type*) [NormedAddCommGroup F]
    (Θ : Set ℝ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (f : EuclideanSpace ℝ (Fin 2) → F) (_ : MemLp f p volume) (_ : eLpNorm f p volume ≠ 0),
    eLpNorm (lineMaximalAngleOp Θ f) p volume / eLpNorm f p volume

lemma lineMaximalAngleLpNormOn_def (F : Type*) [NormedAddCommGroup F]
    (Θ : Set ℝ) (p : ℝ≥0∞) :
    lineMaximalAngleLpNormOn F Θ p =
      ⨆ (f : EuclideanSpace ℝ (Fin 2) → F) (_ : MemLp f p volume) (_ : eLpNorm f p volume ≠ 0),
        eLpNorm (lineMaximalAngleOp Θ f) p volume / eLpNorm f p volume := by rfl

/-- Predicate expressing $L^p(\mathbb{R}^2; F)$ boundedness of the angle-based line maximal
operator. -/
def IsLineMaximalAngleBoundedOn (F : Type*) [NormedAddCommGroup F]
    (Θ : Set ℝ) (p : ℝ≥0∞) : Prop :=
  lineMaximalAngleLpNormOn F Θ p < ⊤

lemma isLineMaximalAngleBoundedOn_def (F : Type*) [NormedAddCommGroup F]
    (Θ : Set ℝ) (p : ℝ≥0∞) :
    IsLineMaximalAngleBoundedOn F Θ p ↔ lineMaximalAngleLpNormOn F Θ p < ⊤ := by rfl

lemma lineMaximalLpNormOn_real (Ω : Set ℝ) (p : ℝ≥0∞) :
    lineMaximalLpNormOn ℝ Ω p = lineMaximalLpNorm Ω p := by
  rw [lineMaximalLpNormOn_def, lineMaximalLpNorm_def]

lemma isLineMaximalBoundedOn_real (Ω : Set ℝ) (p : ℝ≥0∞) :
    IsLineMaximalBoundedOn ℝ Ω p ↔ IsLineMaximalBounded Ω p := by
  rw [isLineMaximalBoundedOn_def, isLineMaximalBounded_iff, lineMaximalLpNormOn_real]

lemma centeredDirectionalMaximalLpNormOn_real (Ω : Set ℝ) (p : ℝ≥0∞) :
    centeredDirectionalMaximalLpNormOn ℝ Ω p = centeredDirectionalMaximalLpNorm Ω p := by
  rw [centeredDirectionalMaximalLpNormOn_def, centeredDirectionalMaximalLpNorm_def]

lemma isCenteredDirectionalMaximalBoundedOn_real (Ω : Set ℝ) (p : ℝ≥0∞) :
    IsCenteredDirectionalMaximalBoundedOn ℝ Ω p ↔
      IsCenteredDirectionalMaximalBounded Ω p := by
  rw [isCenteredDirectionalMaximalBoundedOn_def, isCenteredDirectionalMaximalBounded_def,
    centeredDirectionalMaximalLpNormOn_real]

lemma directionalMaximalLpNormOn_real (Ω : Set ℝ) (p : ℝ≥0∞) :
    directionalMaximalLpNormOn ℝ Ω p = directionalMaximalLpNorm Ω p := by
  rw [directionalMaximalLpNormOn_def, directionalMaximalLpNorm_def]
  congr 1; ext f
  have h : directionalMaximalOpOn Ω f = directionalMaximalOp Ω f :=
    funext (directionalMaximalOpOn_real Ω f)
  rw [h]

lemma isDirectionalMaximalBoundedOn_real (Ω : Set ℝ) (p : ℝ≥0∞) :
    IsDirectionalMaximalBoundedOn ℝ Ω p ↔ IsDirectionalMaximalBounded Ω p := by
  rw [isDirectionalMaximalBoundedOn_def, isDirectionalMaximalBounded_iff,
    directionalMaximalLpNormOn_real]

lemma directionalMaximalAngleLpNormOn_real (Θ : Set ℝ) (p : ℝ≥0∞) :
    directionalMaximalAngleLpNormOn ℝ Θ p = directionalMaximalAngleLpNorm Θ p := by
  rw [directionalMaximalAngleLpNormOn_def, directionalMaximalAngleLpNorm_def]
  congr 1; ext f
  have h : directionalMaximalAngleOpOn Θ f = directionalMaximalAngleOp Θ f :=
    funext (directionalMaximalAngleOpOn_real Θ f)
  rw [h]

lemma isDirectionalMaximalAngleBoundedOn_real (Θ : Set ℝ) (p : ℝ≥0∞) :
    IsDirectionalMaximalAngleBoundedOn ℝ Θ p ↔ IsDirectionalMaximalAngleBounded Θ p := by
  rw [isDirectionalMaximalAngleBoundedOn_def, isDirectionalMaximalAngleBounded_iff,
    directionalMaximalAngleLpNormOn_real]

lemma lineMaximalLpNormOn_eq_angleLpNormOn {F : Type*} [NormedAddCommGroup F]
    (Ω : Set ℝ) (p : ℝ≥0∞) :
    lineMaximalLpNormOn F Ω p = lineMaximalAngleLpNormOn F (slopeToAngle '' Ω) p := by
  simp only [lineMaximalLpNormOn_def, lineMaximalAngleLpNormOn_def]
  congr 1; ext f
  have h : lineMaximalOp Ω f = lineMaximalAngleOp (slopeToAngle '' Ω) f :=
    funext (lineMaximalOp_eq_angleOp Ω f)
  rw [h]

lemma isLineMaximalBoundedOn_iff_angleBoundedOn {F : Type*} [NormedAddCommGroup F]
    (Ω : Set ℝ) (p : ℝ≥0∞) :
    IsLineMaximalBoundedOn F Ω p ↔ IsLineMaximalAngleBoundedOn F (slopeToAngle '' Ω) p := by
  rw [isLineMaximalBoundedOn_def, isLineMaximalAngleBoundedOn_def,
    lineMaximalLpNormOn_eq_angleLpNormOn]

lemma directionalMaximalLpNormOn_eq_angleLpNormOn {F : Type*} [NormedAddCommGroup F]
    (Ω : Set ℝ) (p : ℝ≥0∞) :
    directionalMaximalLpNormOn F Ω p =
      directionalMaximalAngleLpNormOn F (slopeToAngle '' Ω) p := by
  simp only [directionalMaximalLpNormOn_def, directionalMaximalAngleLpNormOn_def]
  congr 1; ext f
  have h : directionalMaximalOpOn Ω f = directionalMaximalAngleOpOn (slopeToAngle '' Ω) f :=
    funext (directionalMaximalOpOn_eq_angleOp Ω f)
  rw [h]

lemma isDirectionalMaximalBoundedOn_iff_angleBoundedOn {F : Type*} [NormedAddCommGroup F]
    (Ω : Set ℝ) (p : ℝ≥0∞) :
    IsDirectionalMaximalBoundedOn F Ω p ↔
      IsDirectionalMaximalAngleBoundedOn F (slopeToAngle '' Ω) p := by
  rw [isDirectionalMaximalBoundedOn_def, isDirectionalMaximalAngleBoundedOn_def,
    directionalMaximalLpNormOn_eq_angleLpNormOn]

@[simp] lemma lineMaximalAngleLpNormOn_empty (F : Type*) [NormedAddCommGroup F] (p : ℝ≥0∞) :
    lineMaximalAngleLpNormOn F ∅ p = 0 := by
  rw [lineMaximalAngleLpNormOn_def]
  refine le_antisymm (iSup_le fun f ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ ?_) bot_le
  have hf0 : lineMaximalAngleOp ∅ f = 0 := funext (lineMaximalAngleOp_empty f)
  simp [hf0]

@[simp] lemma lineMaximalLpNormOn_empty (F : Type*) [NormedAddCommGroup F] (p : ℝ≥0∞) :
    lineMaximalLpNormOn F ∅ p = 0 := by
  rw [lineMaximalLpNormOn_eq_angleLpNormOn, Set.image_empty, lineMaximalAngleLpNormOn_empty]

@[simp] lemma centeredDirectionalMaximalLpNormOn_empty (F : Type*) [NormedAddCommGroup F]
    (p : ℝ≥0∞) : centeredDirectionalMaximalLpNormOn F ∅ p = 0 := by
  rw [centeredDirectionalMaximalLpNormOn_def]
  refine le_antisymm (iSup_le fun f ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ ?_) bot_le
  have hf0 : centeredDirectionalMaximalOp ∅ f = 0 :=
    funext (centeredDirectionalMaximalOp_empty f)
  simp [hf0]

@[simp] lemma directionalMaximalAngleLpNormOn_empty (F : Type*) [NormedAddCommGroup F]
    (p : ℝ≥0∞) : directionalMaximalAngleLpNormOn F ∅ p = 0 := by
  rw [directionalMaximalAngleLpNormOn_def]
  refine le_antisymm (iSup_le fun f ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ ?_) bot_le
  have hf0 : directionalMaximalAngleOpOn ∅ f = 0 :=
    funext (directionalMaximalAngleOpOn_empty f)
  simp [hf0]

@[simp] lemma directionalMaximalLpNormOn_empty (F : Type*) [NormedAddCommGroup F] (p : ℝ≥0∞) :
    directionalMaximalLpNormOn F ∅ p = 0 := by
  rw [directionalMaximalLpNormOn_eq_angleLpNormOn, Set.image_empty,
    directionalMaximalAngleLpNormOn_empty]

lemma isLineMaximalAngleBoundedOn_empty (F : Type*) [NormedAddCommGroup F] (p : ℝ≥0∞) :
    IsLineMaximalAngleBoundedOn F ∅ p := by simp [IsLineMaximalAngleBoundedOn]

lemma isLineMaximalBoundedOn_empty (F : Type*) [NormedAddCommGroup F] (p : ℝ≥0∞) :
    IsLineMaximalBoundedOn F ∅ p := by simp [IsLineMaximalBoundedOn]

lemma isCenteredDirectionalMaximalBoundedOn_empty (F : Type*) [NormedAddCommGroup F]
    (p : ℝ≥0∞) : IsCenteredDirectionalMaximalBoundedOn F ∅ p := by
  simp [IsCenteredDirectionalMaximalBoundedOn]

lemma isDirectionalMaximalAngleBoundedOn_empty (F : Type*) [NormedAddCommGroup F] (p : ℝ≥0∞) :
    IsDirectionalMaximalAngleBoundedOn F ∅ p := by simp [IsDirectionalMaximalAngleBoundedOn]

lemma isDirectionalMaximalBoundedOn_empty (F : Type*) [NormedAddCommGroup F] (p : ℝ≥0∞) :
    IsDirectionalMaximalBoundedOn F ∅ p := by simp [IsDirectionalMaximalBoundedOn]

@[simp] lemma lineMaximalAngleLpNormOn_exponent_zero (F : Type*) [NormedAddCommGroup F]
    (Θ : Set ℝ) : lineMaximalAngleLpNormOn F Θ 0 = 0 := by
  rw [lineMaximalAngleLpNormOn_def]
  refine le_antisymm (iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hne ↦ ?_) bot_le
  exact False.elim (hne (by simp [eLpNorm_exponent_zero hf.aestronglyMeasurable]))

@[simp] lemma lineMaximalLpNormOn_exponent_zero (F : Type*) [NormedAddCommGroup F]
    (Ω : Set ℝ) : lineMaximalLpNormOn F Ω 0 = 0 := by
  rw [lineMaximalLpNormOn_eq_angleLpNormOn, lineMaximalAngleLpNormOn_exponent_zero]

@[simp] lemma centeredDirectionalMaximalLpNormOn_exponent_zero (F : Type*) [NormedAddCommGroup F]
    (Ω : Set ℝ) : centeredDirectionalMaximalLpNormOn F Ω 0 = 0 := by
  rw [centeredDirectionalMaximalLpNormOn_def]
  refine le_antisymm (iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hne ↦ ?_) bot_le
  exact False.elim (hne (by simp [eLpNorm_exponent_zero hf.aestronglyMeasurable]))

@[simp] lemma directionalMaximalAngleLpNormOn_exponent_zero (F : Type*) [NormedAddCommGroup F]
    (Θ : Set ℝ) : directionalMaximalAngleLpNormOn F Θ 0 = 0 := by
  rw [directionalMaximalAngleLpNormOn_def]
  refine le_antisymm (iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hne ↦ ?_) bot_le
  exact False.elim (hne (by simp [eLpNorm_exponent_zero hf.aestronglyMeasurable]))

@[simp] lemma directionalMaximalLpNormOn_exponent_zero (F : Type*) [NormedAddCommGroup F]
    (Ω : Set ℝ) : directionalMaximalLpNormOn F Ω 0 = 0 := by
  rw [directionalMaximalLpNormOn_eq_angleLpNormOn, directionalMaximalAngleLpNormOn_exponent_zero]

lemma centeredDirectionalMaximalLpNormOn_mono_slopes {F : Type*} [NormedAddCommGroup F]
    {Ω₁ Ω₂ : Set ℝ} (h : Ω₁ ⊆ Ω₂) (p : ℝ≥0∞) :
    centeredDirectionalMaximalLpNormOn F Ω₁ p ≤ centeredDirectionalMaximalLpNormOn F Ω₂ p := by
  refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hne ↦ ?_
  refine le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hne ?_))
  gcongr
  exact eLpNorm_mono_eNorm (measurable_centeredDirectionalMaximalOp Ω₁ f).aestronglyMeasurable
    fun x ↦ centeredDirectionalMaximalOp_mono_slopes h f x

lemma directionalMaximalAngleLpNormOn_mono {F : Type*} [NormedAddCommGroup F]
    {Θ₁ Θ₂ : Set ℝ} (h : Θ₁ ⊆ Θ₂) (p : ℝ≥0∞) :
    directionalMaximalAngleLpNormOn F Θ₁ p ≤ directionalMaximalAngleLpNormOn F Θ₂ p := by
  refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hne ↦ ?_
  refine le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hne ?_))
  gcongr
  exact eLpNorm_mono_eNorm (measurable_directionalMaximalAngleOpOn Θ₁ f).aestronglyMeasurable
    fun x ↦ directionalMaximalAngleOpOn_mono_angles h f x

lemma directionalMaximalLpNormOn_mono_slopes {F : Type*} [NormedAddCommGroup F]
    {Ω₁ Ω₂ : Set ℝ} (h : Ω₁ ⊆ Ω₂) (p : ℝ≥0∞) :
    directionalMaximalLpNormOn F Ω₁ p ≤ directionalMaximalLpNormOn F Ω₂ p := by
  rw [directionalMaximalLpNormOn_eq_angleLpNormOn, directionalMaximalLpNormOn_eq_angleLpNormOn]
  exact directionalMaximalAngleLpNormOn_mono (image_mono h) p

/-- The centered directional maximal $L^p(\mathbb{R}^2; F)$ operator norm is bounded by the
uncentered directional maximal $L^p(\mathbb{R}^2; F)$ operator norm. -/
theorem centeredDirectionalMaximalLpNormOn_le_directionalMaximalLpNormOn
    (F : Type*) [NormedAddCommGroup F] (Ω : Set ℝ) (p : ℝ≥0∞) :
    centeredDirectionalMaximalLpNormOn F Ω p ≤ directionalMaximalLpNormOn F Ω p := by
  rw [directionalMaximalLpNormOn_def]
  refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hne ↦ ?_
  refine le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hne ?_))
  gcongr
  exact eLpNorm_mono_eNorm (measurable_centeredDirectionalMaximalOp Ω f).aestronglyMeasurable
    fun x ↦ centeredDirectionalMaximalOp_le_directionalMaximalOpOn Ω f x

/-- The uncentered directional maximal $L^p(\mathbb{R}^2; F)$ operator norm is bounded by `4`
times the centered directional maximal $L^p(\mathbb{R}^2; F)$ operator norm. -/
theorem directionalMaximalLpNormOn_le_four_mul_centeredDirectionalMaximalLpNormOn
    (F : Type*) [NormedAddCommGroup F] (Ω : Set ℝ) (p : ℝ≥0∞) :
    directionalMaximalLpNormOn F Ω p ≤ 4 * centeredDirectionalMaximalLpNormOn F Ω p := by
  rw [directionalMaximalLpNormOn_def]
  refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hne ↦ ?_
  have hle : eLpNorm (directionalMaximalOpOn Ω f) p volume ≤
      4 * eLpNorm (centeredDirectionalMaximalOp Ω f) p volume := by
    calc eLpNorm (directionalMaximalOpOn Ω f) p volume
        ≤ eLpNorm (fun x ↦ (4 : ℝ≥0∞) * centeredDirectionalMaximalOp Ω f x) p volume :=
          eLpNorm_mono_eNorm (measurable_directionalMaximalOpOn Ω f).aestronglyMeasurable
            fun x ↦ directionalMaximalOpOn_le_four_mul_centeredDirectionalMaximalOp Ω f x
      _ = 4 * eLpNorm (centeredDirectionalMaximalOp Ω f) p volume :=
          eLpNorm_const_mul_ennreal
            (measurable_centeredDirectionalMaximalOp Ω f).aestronglyMeasurable
  rw [centeredDirectionalMaximalLpNormOn_def]
  calc eLpNorm (directionalMaximalOpOn Ω f) p volume / eLpNorm f p volume
      ≤ (4 * eLpNorm (centeredDirectionalMaximalOp Ω f) p volume) / eLpNorm f p volume :=
        ENNReal.div_le_div_right hle _
    _ = 4 * (eLpNorm (centeredDirectionalMaximalOp Ω f) p volume / eLpNorm f p volume) := by
        simp only [ENNReal.div_eq_inv_mul, mul_left_comm]
    _ ≤ 4 * ⨆ (f : EuclideanSpace ℝ (Fin 2) → F) (_ : MemLp f p volume)
          (_ : eLpNorm f p volume ≠ 0),
          eLpNorm (centeredDirectionalMaximalOp Ω f) p volume / eLpNorm f p volume := by
        gcongr
        exact le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hne le_rfl))

/-- Centered and uncentered directional maximal operators have the same $L^p(\mathbb{R}^2; F)$
boundedness for every slope set `Ω` and every exponent `p`. -/
theorem isCenteredDirectionalMaximalBoundedOn_iff
    (F : Type*) [NormedAddCommGroup F] (Ω : Set ℝ) (p : ℝ≥0∞) :
    IsCenteredDirectionalMaximalBoundedOn F Ω p ↔ IsDirectionalMaximalBoundedOn F Ω p := by
  rw [isCenteredDirectionalMaximalBoundedOn_def, isDirectionalMaximalBoundedOn_def]
  exact ⟨fun h ↦ lt_of_le_of_lt
    (directionalMaximalLpNormOn_le_four_mul_centeredDirectionalMaximalLpNormOn F Ω p)
    (ENNReal.mul_lt_top (by norm_num) h),
    fun h ↦ lt_of_le_of_lt
      (centeredDirectionalMaximalLpNormOn_le_directionalMaximalLpNormOn F Ω p) h⟩

private lemma operatorLpNorm_le_real_of_eq_norm {F : Type*} [NormedAddCommGroup F]
    (TF : (EuclideanSpace ℝ (Fin 2) → F) → EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
    (TR : (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
    (hnorm : ∀ f x, TF f x = TR (fun y ↦ ‖f y‖) x) (p : ℝ≥0∞) :
    (⨆ (f : EuclideanSpace ℝ (Fin 2) → F) (_ : MemLp f p volume) (_ : eLpNorm f p volume ≠ 0),
        eLpNorm (TF f) p volume / eLpNorm f p volume) ≤
      ⨆ (g : EuclideanSpace ℝ (Fin 2) → ℝ) (_ : MemLp g p volume) (_ : eLpNorm g p volume ≠ 0),
        eLpNorm (TR g) p volume / eLpNorm g p volume := by
  refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hne ↦ ?_
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖f y‖
  have hg_mem : MemLp g p volume := hf.norm
  have hg_norm : eLpNorm g p volume = eLpNorm f p volume :=
    eLpNorm_norm f hf.aestronglyMeasurable
  have hg_ne : eLpNorm g p volume ≠ 0 := by rwa [hg_norm]
  have hT : TF f = TR g := funext (hnorm f)
  rw [hT, ← hg_norm]
  exact le_iSup_of_le g (le_iSup_of_le hg_mem (le_iSup_of_le hg_ne le_rfl))

private lemma real_le_operatorLpNorm_of_eq_norm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Nontrivial F]
    (TF : (EuclideanSpace ℝ (Fin 2) → F) → EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
    (TR : (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
    (hnorm : ∀ f x, TF f x = TR (fun y ↦ ‖f y‖) x)
    (hnorm_real : ∀ (g : EuclideanSpace ℝ (Fin 2) → ℝ) x, TR (fun y ↦ ‖g y‖) x = TR g x)
    (p : ℝ≥0∞) :
    (⨆ (g : EuclideanSpace ℝ (Fin 2) → ℝ) (_ : MemLp g p volume) (_ : eLpNorm g p volume ≠ 0),
        eLpNorm (TR g) p volume / eLpNorm g p volume) ≤
      ⨆ (f : EuclideanSpace ℝ (Fin 2) → F) (_ : MemLp f p volume) (_ : eLpNorm f p volume ≠ 0),
        eLpNorm (TF f) p volume / eLpNorm f p volume := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  let u : F := (‖v₀‖⁻¹) • v₀
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  refine iSup_le fun g ↦ iSup_le fun hg ↦ iSup_le fun hne ↦ ?_
  let f : EuclideanSpace ℝ (Fin 2) → F := fun y ↦ g y • u
  have hf_meas : AEStronglyMeasurable f volume := hg.aestronglyMeasurable.smul_const u
  have hfnorm : ∀ y, ‖f y‖ = ‖g y‖ := fun y ↦ by
    simp only [f, norm_smul, hu, mul_one, Real.norm_eq_abs]
  have hf_el : eLpNorm f p volume = eLpNorm g p volume :=
    eLpNorm_congr_norm_ae hf_meas hg.aestronglyMeasurable (Eventually.of_forall hfnorm)
  have hf_mem : MemLp f p volume := by
    rw [MemLp, hf_el]; exact hg.eLpNorm_lt_top
  have hf_ne : eLpNorm f p volume ≠ 0 := by rwa [hf_el]
  have hT : TF f = TR g := by
    ext x
    rw [hnorm f x]
    have hgn : (fun y ↦ ‖f y‖) = fun y ↦ ‖g y‖ := funext hfnorm
    rw [hgn, hnorm_real g x]
  rw [← hT, ← hf_el]
  exact le_iSup_of_le f (le_iSup_of_le hf_mem (le_iSup_of_le hf_ne le_rfl))

/-- For any nontrivial normed real vector space `F` (e.g., `F = ℂ`), the $L^p(\mathbb{R}^2; F)$
operator norm of `lineMaximalOp Ω` equals its real-valued $L^p$ operator norm. -/
theorem lineMaximalLpNormOn_eq_real (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Nontrivial F] (Ω : Set ℝ) (p : ℝ≥0∞) :
    lineMaximalLpNormOn F Ω p = lineMaximalLpNorm Ω p := by
  rw [lineMaximalLpNormOn_def, lineMaximalLpNorm_def]
  exact le_antisymm
    (operatorLpNorm_le_real_of_eq_norm (lineMaximalOp Ω) (lineMaximalOp Ω)
      (lineMaximalOp_eq_norm Ω) p)
    (real_le_operatorLpNorm_of_eq_norm (lineMaximalOp Ω) (lineMaximalOp Ω)
      (lineMaximalOp_eq_norm Ω) (fun g x ↦ (lineMaximalOp_eq_norm Ω g x).symm) p)

/-- Equivalence between $L^p(\mathbb{R}^2; F)$ and $L^p(\mathbb{R}^2; ℝ)$ boundedness of
`lineMaximalOp Ω`. -/
theorem isLineMaximalBoundedOn_iff_real (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Nontrivial F] (Ω : Set ℝ) (p : ℝ≥0∞) :
    IsLineMaximalBoundedOn F Ω p ↔ IsLineMaximalBounded Ω p := by
  rw [isLineMaximalBoundedOn_def, isLineMaximalBounded_iff, lineMaximalLpNormOn_eq_real]

/-- For any nontrivial normed real vector space `F`, the $L^p(\mathbb{R}^2; F)$ operator norm of
`centeredDirectionalMaximalOp Ω` equals its real-valued $L^p$ operator norm. -/
theorem centeredDirectionalMaximalLpNormOn_eq_real (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Nontrivial F] (Ω : Set ℝ) (p : ℝ≥0∞) :
    centeredDirectionalMaximalLpNormOn F Ω p = centeredDirectionalMaximalLpNorm Ω p := by
  rw [centeredDirectionalMaximalLpNormOn_def, centeredDirectionalMaximalLpNorm_def]
  exact le_antisymm
    (operatorLpNorm_le_real_of_eq_norm
      (centeredDirectionalMaximalOp Ω) (centeredDirectionalMaximalOp Ω)
      (centeredDirectionalMaximalOp_eq_norm Ω) p)
    (real_le_operatorLpNorm_of_eq_norm
      (centeredDirectionalMaximalOp Ω) (centeredDirectionalMaximalOp Ω)
      (centeredDirectionalMaximalOp_eq_norm Ω)
      (fun g x ↦ (centeredDirectionalMaximalOp_eq_norm Ω g x).symm) p)

/-- Equivalence between $L^p(\mathbb{R}^2; F)$ and $L^p(\mathbb{R}^2; ℝ)$ boundedness of
`centeredDirectionalMaximalOp Ω`. -/
theorem isCenteredDirectionalMaximalBoundedOn_iff_real (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Nontrivial F] (Ω : Set ℝ) (p : ℝ≥0∞) :
    IsCenteredDirectionalMaximalBoundedOn F Ω p ↔ IsCenteredDirectionalMaximalBounded Ω p := by
  rw [isCenteredDirectionalMaximalBoundedOn_def, isCenteredDirectionalMaximalBounded_def,
    centeredDirectionalMaximalLpNormOn_eq_real]

/-- For any nontrivial normed real vector space `F`, the $L^p(\mathbb{R}^2; F)$ operator norm of
`directionalMaximalOpOn Ω` equals its real-valued $L^p$ operator norm. -/
theorem directionalMaximalLpNormOn_eq_real (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Nontrivial F] (Ω : Set ℝ) (p : ℝ≥0∞) :
    directionalMaximalLpNormOn F Ω p = directionalMaximalLpNorm Ω p := by
  rw [directionalMaximalLpNormOn_def, directionalMaximalLpNorm_def]
  exact le_antisymm
    (operatorLpNorm_le_real_of_eq_norm
      (directionalMaximalOpOn Ω) (directionalMaximalOp Ω)
      (directionalMaximalOpOn_eq_norm Ω) p)
    (real_le_operatorLpNorm_of_eq_norm
      (directionalMaximalOpOn Ω) (directionalMaximalOp Ω)
      (directionalMaximalOpOn_eq_norm Ω)
      (fun g x ↦ by simp [directionalMaximalOp_def]) p)

/-- Equivalence between $L^p(\mathbb{R}^2; F)$ and $L^p(\mathbb{R}^2; ℝ)$ boundedness of
`directionalMaximalOpOn Ω`. -/
theorem isDirectionalMaximalBoundedOn_iff_real (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Nontrivial F] (Ω : Set ℝ) (p : ℝ≥0∞) :
    IsDirectionalMaximalBoundedOn F Ω p ↔ IsDirectionalMaximalBounded Ω p := by
  rw [isDirectionalMaximalBoundedOn_def, isDirectionalMaximalBounded_iff,
    directionalMaximalLpNormOn_eq_real]

/-- For any nontrivial normed real vector space `F`, the $L^p(\mathbb{R}^2; F)$ operator norm of
`directionalMaximalAngleOpOn Θ` equals its real-valued $L^p$ operator norm. -/
theorem directionalMaximalAngleLpNormOn_eq_real (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Nontrivial F] (Θ : Set ℝ) (p : ℝ≥0∞) :
    directionalMaximalAngleLpNormOn F Θ p = directionalMaximalAngleLpNorm Θ p := by
  rw [directionalMaximalAngleLpNormOn_def, directionalMaximalAngleLpNorm_def]
  exact le_antisymm
    (operatorLpNorm_le_real_of_eq_norm
      (directionalMaximalAngleOpOn Θ) (directionalMaximalAngleOp Θ)
      (directionalMaximalAngleOpOn_eq_norm Θ) p)
    (real_le_operatorLpNorm_of_eq_norm
      (directionalMaximalAngleOpOn Θ) (directionalMaximalAngleOp Θ)
      (directionalMaximalAngleOpOn_eq_norm Θ)
      (fun g x ↦ by simp [directionalMaximalAngleOp_def]) p)

/-- Equivalence between $L^p(\mathbb{R}^2; F)$ and $L^p(\mathbb{R}^2; ℝ)$ boundedness of
`directionalMaximalAngleOpOn Θ`. -/
theorem isDirectionalMaximalAngleBoundedOn_iff_real (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Nontrivial F] (Θ : Set ℝ) (p : ℝ≥0∞) :
    IsDirectionalMaximalAngleBoundedOn F Θ p ↔ IsDirectionalMaximalAngleBounded Θ p := by
  rw [isDirectionalMaximalAngleBoundedOn_def, isDirectionalMaximalAngleBounded_iff,
    directionalMaximalAngleLpNormOn_eq_real]

/-- For any nontrivial normed real vector space `F`, `lineMaximalAngleLpNormOn F Θ p` equals
`lineMaximalAngleLpNormOn ℝ Θ p`. -/
theorem lineMaximalAngleLpNormOn_eq_real (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Nontrivial F] (Θ : Set ℝ) (p : ℝ≥0∞) :
    lineMaximalAngleLpNormOn F Θ p = lineMaximalAngleLpNormOn ℝ Θ p := by
  rw [lineMaximalAngleLpNormOn_def, lineMaximalAngleLpNormOn_def]
  exact le_antisymm
    (operatorLpNorm_le_real_of_eq_norm
      (lineMaximalAngleOp Θ) (lineMaximalAngleOp Θ)
      (lineMaximalAngleOp_eq_norm Θ) p)
    (real_le_operatorLpNorm_of_eq_norm
      (lineMaximalAngleOp Θ) (lineMaximalAngleOp Θ)
      (lineMaximalAngleOp_eq_norm Θ)
      (fun g x ↦ (lineMaximalAngleOp_eq_norm Θ g x).symm) p)

/-- Equivalence between $L^p(\mathbb{R}^2; F)$ and $L^p(\mathbb{R}^2; ℝ)$ boundedness of
`lineMaximalAngleOp Θ`. -/
theorem isLineMaximalAngleBoundedOn_iff_real (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Nontrivial F] (Θ : Set ℝ) (p : ℝ≥0∞) :
    IsLineMaximalAngleBoundedOn F Θ p ↔ IsLineMaximalAngleBoundedOn ℝ Θ p := by
  rw [isLineMaximalAngleBoundedOn_def, isLineMaximalAngleBoundedOn_def,
    lineMaximalAngleLpNormOn_eq_real]

/-- If `Ω` admits Kakeya-type sets, then `lineMaximalOp Ω` is unbounded on `L^p(ℝ²; F)` for
every `1 ≤ p < ∞` and nontrivial normed real vector space `F`. -/
theorem AdmitsKakeyaTypeSets.not_isLineMaximalBoundedOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Nontrivial F] {Ω : Set ℝ} (hK : AdmitsKakeyaTypeSets Ω)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p < ⊤) :
    ¬ IsLineMaximalBoundedOn F Ω p := by
  rw [isLineMaximalBoundedOn_iff_real]
  exact hK.not_isLineMaximalBounded hp1 hp_top

/-- If `Ω` admits Kakeya-type sets, then `centeredDirectionalMaximalOp Ω` is unbounded on
`L^p(ℝ²; F)` for every `1 ≤ p < ∞` and nontrivial normed real vector space `F`. -/
theorem AdmitsKakeyaTypeSets.not_isCenteredDirectionalMaximalBoundedOn
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F]
    {Ω : Set ℝ} (hK : AdmitsKakeyaTypeSets Ω) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p < ⊤) :
    ¬ IsCenteredDirectionalMaximalBoundedOn F Ω p := by
  rw [isCenteredDirectionalMaximalBoundedOn_iff_real]
  exact hK.not_isCenteredDirectionalMaximalBounded hp1 hp_top

/-- If `Ω` admits Kakeya-type sets, then `directionalMaximalOpOn Ω` is unbounded on `L^p(ℝ²; F)`
for every `1 ≤ p < ∞` and nontrivial normed real vector space `F`. -/
theorem AdmitsKakeyaTypeSets.not_isDirectionalMaximalBoundedOn
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F]
    {Ω : Set ℝ} (hK : AdmitsKakeyaTypeSets Ω) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p < ⊤) :
    ¬ IsDirectionalMaximalBoundedOn F Ω p := by
  rw [isDirectionalMaximalBoundedOn_iff_real]
  exact hK.not_isDirectionalMaximalBounded hp1 hp_top

end NormedLpNorms

end MeasureTheory
