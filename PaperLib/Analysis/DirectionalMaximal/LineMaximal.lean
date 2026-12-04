module

public import PaperLib.Analysis.DirectionalMaximal.Defs

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Sequences

/-!
# Line Maximal Operators, Centered Directional Maximal Operators, and Kakeya-Type Sets

This module extends `PaperLib.Analysis.DirectionalMaximal.Defs` with rectangle geometry
(`length`, `width`, `slopeVec`, `translate`, `reach`, and chord containment), the slope-based
line maximal operator `lineMaximalOp`, the centered directional maximal operator
`centeredDirectionalMaximalOp` with Borel measurability and `L^p` equivalence to the uncentered
operator, and Kakeya-type sets `AdmitsKakeyaTypeSets` together with `L^p` unboundedness
(`1 ≤ p < ∞`) for all three maximal operators.

## Main declarations

* `MeasureTheory.PlanarRect.length`, `MeasureTheory.PlanarRect.width`,
  `MeasureTheory.PlanarRect.slopeVec`, `MeasureTheory.PlanarRect.translate`,
  `MeasureTheory.PlanarRect.reach`, `MeasureTheory.PlanarRect.chord_subset_toSet_of_mem_reach`,
  `MeasureTheory.PlanarRect.slopeChord_subset_toSet_of_mem_reach`: geometric extensions and chord
  containment on `PlanarRect`.
* `MeasureTheory.lineMaximalOp`, `MeasureTheory.lineMaximalOp_eq_iSup_dirVec`,
  `MeasureTheory.isOpen_lt_lineMaximalOp_indicator_of_isOpen`: slope-parameterized line maximal
  operator, unit-speed equivalence, and openness of strict superlevel sets on open indicators.
* `MeasureTheory.centeredDirectionalMaximalOp`,
  `MeasureTheory.isOpen_lt_centeredDirectionalMaximalOp`,
  `MeasureTheory.measurable_centeredDirectionalMaximalOp`,
  `MeasureTheory.centeredDirectionalMaximalOp_le_directionalMaximalOp`,
  `MeasureTheory.directionalMaximalOp_le_four_mul_centeredDirectionalMaximalOp`: centered
  directional maximal operator, measurability, and pointwise equivalence.
* `MeasureTheory.lineMaximalLpNorm`, `MeasureTheory.IsLineMaximalBounded`,
  `MeasureTheory.centeredDirectionalMaximalLpNorm`,
  `MeasureTheory.IsCenteredDirectionalMaximalBounded`,
  `MeasureTheory.centeredDirectionalMaximalLpNorm_le_directionalMaximalLpNorm`,
  `MeasureTheory.directionalMaximalLpNorm_le_four_mul_centeredDirectionalMaximalLpNorm`,
  `MeasureTheory.isCenteredDirectionalMaximalBounded_iff`: `L^p` norms and boundedness
  equivalence.
* `MeasureTheory.AdmitsKakeyaTypeSets`, `MeasureTheory.lineMaximalOp_indicator_reach_ge`,
  `MeasureTheory.centeredDirectionalMaximalOp_indicator_reach_ge`,
  `MeasureTheory.directionalMaximalOp_indicator_reach_ge`,
  `MeasureTheory.AdmitsKakeyaTypeSets.not_isLineMaximalBounded`,
  `MeasureTheory.AdmitsKakeyaTypeSets.not_isCenteredDirectionalMaximalBounded`,
  `MeasureTheory.AdmitsKakeyaTypeSets.not_isDirectionalMaximalBounded`: Kakeya-type sets and
  `L^p` unboundedness (`1 ≤ p < ∞`).
-/

public section

namespace MeasureTheory

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Real

/-! ### Geometric extensions on `PlanarRect` -/

namespace PlanarRect

/-- Full length of a planar rectangle along its long axis. -/
def length (R : PlanarRect) : ℝ := 2 * R.halfLength

lemma length_def (R : PlanarRect) : R.length = 2 * R.halfLength := by rfl

@[simp, grind =] lemma length_eq (R : PlanarRect) : R.length = 2 * R.halfLength := by rfl

/-- The length of a planar rectangle is strictly positive. -/
lemma length_pos (R : PlanarRect) : 0 < R.length := by rw [length_eq]; linarith [R.halfLength_pos]

@[grind =] lemma length_dilate (c : ℝ) (hc : 0 < c) (R : PlanarRect) :
    (R.dilate c hc).length = c * R.length := by rw [length_eq, length_eq, dilate_halfLength]; ring

/-- Full width of a planar rectangle along its perpendicular axis. -/
def width (R : PlanarRect) : ℝ := 2 * R.halfWidth

lemma width_def (R : PlanarRect) : R.width = 2 * R.halfWidth := by rfl

@[simp, grind =] lemma width_eq (R : PlanarRect) : R.width = 2 * R.halfWidth := by rfl

/-- The width of a planar rectangle is strictly positive. -/
lemma width_pos (R : PlanarRect) : 0 < R.width := by rw [width_eq]; linarith [R.halfWidth_pos]

/-- The width of a planar rectangle does not exceed its length. -/
lemma width_le_length (R : PlanarRect) : R.width ≤ R.length := by
  rw [width_eq, length_eq]; linarith [R.halfWidth_le_halfLength]

@[grind =] lemma width_dilate (c : ℝ) (hc : 0 < c) (R : PlanarRect) :
    (R.dilate c hc).width = c * R.width := by rw [width_eq, width_eq, dilate_halfWidth]; ring

/-- Slope-parameterized direction vector `(1, ω)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def slopeVec (ω : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, ω]

lemma slopeVec_def (ω : ℝ) : slopeVec ω = WithLp.toLp 2 ![1, ω] := by rfl

@[simp, grind =] lemma slopeVec_apply_zero (ω : ℝ) : slopeVec ω 0 = 1 := by rfl

@[simp, grind =] lemma slopeVec_apply_one (ω : ℝ) : slopeVec ω 1 = ω := by rfl

/-- Euclidean norm of `slopeVec ω`. -/
theorem norm_slopeVec (ω : ℝ) : ‖slopeVec ω‖ = Real.sqrt (1 + ω ^ 2) := by
  rw [norm_eq_sqrt_real_inner, PiLp.inner_apply, Fin.sum_univ_two]
  simp [slopeVec_apply_zero, slopeVec_apply_one, sq]

/-- Relation between `slopeVec ω` and `dirVec (slopeToAngle ω)`. -/
theorem slopeVec_eq_smul_dirVec (ω : ℝ) :
    slopeVec ω =
      ((if 0 ≤ ω then (1 : ℝ) else -1) * Real.sqrt (1 + ω ^ 2)) • dirVec (slopeToAngle ω) := by
  have hpos : 0 < Real.sqrt (1 + ω ^ 2) := Real.sqrt_pos.mpr (by positivity)
  ext i
  fin_cases i
  · change slopeVec ω 0 =
      ((if 0 ≤ ω then (1 : ℝ) else -1) * Real.sqrt (1 + ω ^ 2)) * dirVec (slopeToAngle ω) 0
    rw [slopeVec_apply_zero, dirVec_apply_zero, slopeToAngle_def]
    split_ifs <;> simp [Real.cos_add, Real.cos_arctan] <;> field_simp [hpos.ne']
  · change slopeVec ω 1 =
      ((if 0 ≤ ω then (1 : ℝ) else -1) * Real.sqrt (1 + ω ^ 2)) * dirVec (slopeToAngle ω) 1
    rw [slopeVec_apply_one, dirVec_apply_one, slopeToAngle_def]
    split_ifs <;> simp [Real.sin_add, Real.sin_arctan] <;> field_simp [hpos.ne']

/-- Translate a planar rectangle by a vector `v`. -/
def translate (R : PlanarRect) (v : EuclideanSpace ℝ (Fin 2)) : PlanarRect where
  center := R.center + v
  angle := R.angle
  halfLength := R.halfLength
  halfWidth := R.halfWidth
  angle_nonneg := R.angle_nonneg
  angle_lt_pi := R.angle_lt_pi
  halfWidth_pos := R.halfWidth_pos
  halfWidth_le_halfLength := R.halfWidth_le_halfLength

lemma translate_def (R : PlanarRect) (v : EuclideanSpace ℝ (Fin 2)) :
    R.translate v = ⟨R.center + v, R.angle, R.halfLength, R.halfWidth, R.angle_nonneg,
      R.angle_lt_pi, R.halfWidth_pos, R.halfWidth_le_halfLength⟩ := by rfl

@[simp, grind =] lemma translate_center (R : PlanarRect) (v : EuclideanSpace ℝ (Fin 2)) :
    (R.translate v).center = R.center + v := by rfl

@[simp, grind =] lemma translate_angle (R : PlanarRect) (v : EuclideanSpace ℝ (Fin 2)) :
    (R.translate v).angle = R.angle := by rfl

@[simp, grind =] lemma translate_halfLength (R : PlanarRect) (v : EuclideanSpace ℝ (Fin 2)) :
    (R.translate v).halfLength = R.halfLength := by rfl

@[simp, grind =] lemma translate_halfWidth (R : PlanarRect) (v : EuclideanSpace ℝ (Fin 2)) :
    (R.translate v).halfWidth = R.halfWidth := by rfl

@[simp, grind =] lemma translate_slope (R : PlanarRect) (v : EuclideanSpace ℝ (Fin 2)) :
    (R.translate v).slope = R.slope := by rw [slope_def, slope_def, translate_angle]

@[grind =] lemma mem_translate_toSet_iff (R : PlanarRect) (v x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ (R.translate v).toSet ↔ x - v ∈ R.toSet := by
  simp only [mem_toSet_iff, translate_center, translate_angle, translate_halfLength,
    translate_halfWidth]
  have hsub : x - (R.center + v) = (x - v) - R.center := by abel
  rw [hsub]

@[grind =] lemma translate_hasSlopeIn_iff (R : PlanarRect) (v : EuclideanSpace ℝ (Fin 2))
    (Ω : Set ℝ) : (R.translate v).HasSlopeIn Ω ↔ R.HasSlopeIn Ω := by
  rw [hasSlopeIn_iff, hasSlopeIn_iff, translate_angle]

@[simp, grind =] lemma volume_translate_toSet (R : PlanarRect) (v : EuclideanSpace ℝ (Fin 2)) :
    volume (R.translate v).toSet = volume R.toSet := by
  rw [volume_toSet, volume_toSet, translate_halfLength, translate_halfWidth]

/-- Extend a planar rectangle concentrically along its long axis by factor `A ≥ 1` while
preserving its width. -/
def reach (A : ℝ) (hA : 1 ≤ A) (R : PlanarRect) : PlanarRect where
  center := R.center
  angle := R.angle
  halfLength := A * R.halfLength
  halfWidth := R.halfWidth
  angle_nonneg := R.angle_nonneg
  angle_lt_pi := R.angle_lt_pi
  halfWidth_pos := R.halfWidth_pos
  halfWidth_le_halfLength :=
    R.halfWidth_le_halfLength.trans (le_mul_of_one_le_left R.halfLength_pos.le hA)

lemma reach_def (A : ℝ) (hA : 1 ≤ A) (R : PlanarRect) :
    R.reach A hA = ⟨R.center, R.angle, A * R.halfLength, R.halfWidth, R.angle_nonneg,
      R.angle_lt_pi, R.halfWidth_pos,
      R.halfWidth_le_halfLength.trans (le_mul_of_one_le_left R.halfLength_pos.le hA)⟩ := by rfl

@[simp, grind =] lemma reach_center (A : ℝ) (hA : 1 ≤ A) (R : PlanarRect) :
    (R.reach A hA).center = R.center := by rfl

@[simp, grind =] lemma reach_angle (A : ℝ) (hA : 1 ≤ A) (R : PlanarRect) :
    (R.reach A hA).angle = R.angle := by rfl

@[simp, grind =] lemma reach_halfLength (A : ℝ) (hA : 1 ≤ A) (R : PlanarRect) :
    (R.reach A hA).halfLength = A * R.halfLength := by rfl

@[simp, grind =] lemma reach_halfWidth (A : ℝ) (hA : 1 ≤ A) (R : PlanarRect) :
    (R.reach A hA).halfWidth = R.halfWidth := by rfl

@[simp, grind =] lemma reach_slope (A : ℝ) (hA : 1 ≤ A) (R : PlanarRect) :
    (R.reach A hA).slope = R.slope := by rw [slope_def, slope_def, reach_angle]

@[grind =] lemma reach_hasSlopeIn_iff (A : ℝ) (hA : 1 ≤ A) (R : PlanarRect) (Ω : Set ℝ) :
    (R.reach A hA).HasSlopeIn Ω ↔ R.HasSlopeIn Ω := by
  rw [hasSlopeIn_iff, hasSlopeIn_iff, reach_angle]

/-- Extending a rectangle along its long axis by `A ≥ 1` contains the original rectangle. -/
lemma toSet_subset_reach {A : ℝ} (hA : 1 ≤ A) (R : PlanarRect) :
    R.toSet ⊆ (R.reach A hA).toSet := by
  intro x hx
  simp only [mem_toSet_iff, reach_center, reach_angle, reach_halfLength, reach_halfWidth] at hx ⊢
  exact ⟨hx.1.trans (le_mul_of_one_le_left R.halfLength_pos.le hA), hx.2⟩

/-- Extending a rectangle along its long axis by `A ≥ 1` scales its area by `A`. -/
theorem volume_reach_toSet {A : ℝ} (hA : 1 ≤ A) (R : PlanarRect) :
    volume (R.reach A hA).toSet = ENNReal.ofReal A * volume R.toSet := by
  rw [volume_toSet, volume_toSet, reach_halfLength, reach_halfWidth,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

/-- Every point in the `A`-reach of `R` lies on a segment in direction `dirVec R.angle`
containing a full `R.length`-chord of `R.toSet` within `[-A * R.length, A * R.length]`. -/
theorem chord_subset_toSet_of_mem_reach {A : ℝ} (hA : 1 ≤ A) {R : PlanarRect}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (R.reach A hA).toSet) :
    ∃ t₀ : ℝ, |t₀| ≤ A * R.halfLength ∧
      Set.Icc (t₀ - R.halfLength) (t₀ + R.halfLength) ⊆
        Set.Icc (-(A * R.length)) (A * R.length) ∧
      ∀ s ∈ Set.Icc (t₀ - R.halfLength) (t₀ + R.halfLength),
        x + s • dirVec R.angle ∈ R.toSet := by
  simp only [mem_toSet_iff, reach_center, reach_angle, reach_halfLength, reach_halfWidth] at hx
  refine ⟨-inner ℝ (x - R.center) (dirVec R.angle), by simpa using hx.1, ?_, ?_⟩
  · intro s hs
    have ht₀ := abs_le.mp hx.1
    rw [length_eq]
    refine ⟨?_, ?_⟩ <;> nlinarith [hs.1, hs.2, ht₀.1, ht₀.2, R.halfLength_pos]
  · intro s hs
    rw [mem_toSet_iff]
    have hdiff : x + s • dirVec R.angle - R.center = (x - R.center) + s • dirVec R.angle := by
      abel
    rw [hdiff, inner_add_left, real_inner_smul_left, inner_dirVec_self, inner_add_left,
      real_inner_smul_left, inner_dirVec_perpVec, mul_zero, add_zero, mul_one]
    exact ⟨abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩, hx.2⟩

/-- Slope-parameterized version of `chord_subset_toSet_of_mem_reach` for non-vertical
rectangles. -/
theorem slopeChord_subset_toSet_of_mem_reach {A : ℝ} (hA : 1 ≤ A) {R : PlanarRect}
    (hne : R.angle ≠ Real.pi / 2) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (R.reach A hA).toSet) :
    ∃ a b : ℝ,
      b - a = R.length / Real.sqrt (1 + R.slope ^ 2) ∧
      Set.Icc a b ⊆
        Set.Icc (-(A * R.length / Real.sqrt (1 + R.slope ^ 2)))
          (A * R.length / Real.sqrt (1 + R.slope ^ 2)) ∧
      Set.Icc a b ⊆ Set.Icc (-(A * R.length)) (A * R.length) ∧
      ∀ t ∈ Set.Icc a b, x + t • slopeVec R.slope ∈ R.toSet := by
  obtain ⟨t₀, ht₀, -, hchord⟩ := chord_subset_toSet_of_mem_reach hA hx
  set ω : ℝ := R.slope
  set σ : ℝ := if 0 ≤ ω then (1 : ℝ) else -1
  set r : ℝ := Real.sqrt (1 + ω ^ 2)
  have hr_ge : 1 ≤ r := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ω])
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge
  have hσ_abs : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσt₀ : -(A * R.halfLength) ≤ σ * t₀ ∧ σ * t₀ ≤ A * R.halfLength := by
    rw [← abs_le, abs_mul, hσ_abs, one_mul]; exact ht₀
  have hvec : slopeVec R.slope = (σ * r) • dirVec R.angle := by
    have h := slopeVec_eq_smul_dirVec R.slope
    have htan : slopeToAngle R.slope = R.angle := by
      rw [slope_def]; exact slopeToAngle_tan R.angle_nonneg R.angle_lt_pi hne
    rwa [htan] at h
  have hlo : -(A * R.length / r) ≤ (σ * t₀ - R.halfLength) / r := by
    rw [← neg_div, length_eq]
    exact div_le_div_of_nonneg_right (by nlinarith [hσt₀.1, R.halfLength_pos]) hr_pos.le
  have hhi : (σ * t₀ + R.halfLength) / r ≤ A * R.length / r := by
    rw [length_eq]
    exact div_le_div_of_nonneg_right (by nlinarith [hσt₀.2, R.halfLength_pos]) hr_pos.le
  have hdiv : A * R.length / r ≤ A * R.length :=
    div_le_self (mul_nonneg (by linarith) R.length_pos.le) hr_ge
  refine ⟨(σ * t₀ - R.halfLength) / r, (σ * t₀ + R.halfLength) / r,
    by rw [length_eq]; ring, fun _ ht ↦ ⟨hlo.trans ht.1, ht.2.trans hhi⟩,
    fun _ ht ↦ ⟨by linarith [hlo.trans ht.1], by linarith [ht.2.trans hhi]⟩, fun t ht ↦ ?_⟩
  rw [hvec, smul_smul, mul_comm t (σ * r)]
  refine hchord ((σ * r) * t) ?_
  have hmul : σ * t₀ - R.halfLength ≤ r * t ∧ r * t ≤ σ * t₀ + R.halfLength :=
    ⟨((div_le_iff₀ hr_pos).mp ht.1).trans_eq (mul_comm t r),
      (mul_comm r t).symm ▸ (le_div_iff₀ hr_pos).mp ht.2⟩
  dsimp only [σ] at hmul ⊢
  split_ifs at hmul ⊢
  · rw [one_mul] at hmul ⊢
    exact hmul
  · rw [neg_one_mul] at hmul
    rw [neg_one_mul, neg_mul]
    exact ⟨by linarith [hmul.2], by linarith [hmul.1]⟩

end PlanarRect

/-! ### Line maximal operator and centered directional maximal operator -/

section MaximalOps

variable {F : Type*} [NormedAddCommGroup F]

/-- The line maximal operator along slopes `Ω ⊆ ℝ`, taking the supremum of one-dimensional
averages over centered segments `{x + t • slopeVec ω | t ∈ [-h, h]}` with `ω ∈ Ω` and `h > 0`. -/
noncomputable def lineMaximalOp (Ω : Set ℝ) (f : EuclideanSpace ℝ (Fin 2) → F)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ :=
  ⨆ (ω ∈ Ω) (h : ℝ) (_ : 0 < h),
    (ENNReal.ofReal (2 * h))⁻¹ *
      ∫⁻ t in Set.Icc (-h) h, ‖f (x + t • PlanarRect.slopeVec ω)‖ₑ

lemma lineMaximalOp_def (Ω : Set ℝ) (f : EuclideanSpace ℝ (Fin 2) → F)
    (x : EuclideanSpace ℝ (Fin 2)) :
    lineMaximalOp Ω f x =
      ⨆ (ω ∈ Ω) (h : ℝ) (_ : 0 < h),
        (ENNReal.ofReal (2 * h))⁻¹ *
          ∫⁻ t in Set.Icc (-h) h, ‖f (x + t • PlanarRect.slopeVec ω)‖ₑ := by rfl

/-- Lower bound for `lineMaximalOp` by the average over any admissible line segment. -/
lemma avg_le_lineMaximalOp {Ω : Set ℝ} {f : EuclideanSpace ℝ (Fin 2) → F}
    {ω : ℝ} (hω : ω ∈ Ω) {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin 2)) :
    (ENNReal.ofReal (2 * h))⁻¹ *
        ∫⁻ t in Set.Icc (-h) h, ‖f (x + t • PlanarRect.slopeVec ω)‖ₑ ≤
      lineMaximalOp Ω f x :=
  le_iSup_of_le ω (le_iSup_of_le hω (le_iSup_of_le h (le_iSup_of_le hh le_rfl)))

lemma lineMaximalOp_le_iff {Ω : Set ℝ} {f : EuclideanSpace ℝ (Fin 2) → F}
    {x : EuclideanSpace ℝ (Fin 2)} {C : ℝ≥0∞} :
    lineMaximalOp Ω f x ≤ C ↔
      ∀ ω ∈ Ω, ∀ h : ℝ, 0 < h →
        (ENNReal.ofReal (2 * h))⁻¹ *
          ∫⁻ t in Set.Icc (-h) h, ‖f (x + t • PlanarRect.slopeVec ω)‖ₑ ≤ C := by
  simp only [lineMaximalOp, iSup_le_iff]

/-- Monotonicity of `lineMaximalOp` with respect to the slope set. -/
lemma lineMaximalOp_mono_slopes {Ω₁ Ω₂ : Set ℝ} (h : Ω₁ ⊆ Ω₂)
    (f : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) :
    lineMaximalOp Ω₁ f x ≤ lineMaximalOp Ω₂ f x :=
  lineMaximalOp_le_iff.mpr fun _ hω _ hh ↦ avg_le_lineMaximalOp (h hω) hh x

/-- Monotonicity of `lineMaximalOp` with respect to the function's pointwise enorm. -/
lemma lineMaximalOp_mono_fun {Ω : Set ℝ} {f g : EuclideanSpace ℝ (Fin 2) → F}
    (h : ∀ y, ‖f y‖ₑ ≤ ‖g y‖ₑ) (x : EuclideanSpace ℝ (Fin 2)) :
    lineMaximalOp Ω f x ≤ lineMaximalOp Ω g x :=
  lineMaximalOp_le_iff.mpr fun _ hω _ hh ↦
    (mul_le_mul_right (lintegral_mono fun _ ↦ h _) _).trans (avg_le_lineMaximalOp hω hh x)

@[simp] lemma lineMaximalOp_zero (Ω : Set ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lineMaximalOp Ω (0 : EuclideanSpace ℝ (Fin 2) → F) x = 0 := by simp [lineMaximalOp]

@[simp] lemma lineMaximalOp_empty (f : EuclideanSpace ℝ (Fin 2) → F)
    (x : EuclideanSpace ℝ (Fin 2)) : lineMaximalOp ∅ f x = 0 := by simp [lineMaximalOp]

/-- Equivalence between `lineMaximalOp` and unit-speed parameterization along
`PlanarRect.dirVec (slopeToAngle ω)`. -/
theorem lineMaximalOp_eq_iSup_dirVec (Ω : Set ℝ) (f : EuclideanSpace ℝ (Fin 2) → F)
    (x : EuclideanSpace ℝ (Fin 2)) :
    lineMaximalOp Ω f x =
      ⨆ (ω ∈ Ω) (h : ℝ) (_ : 0 < h),
        (ENNReal.ofReal (2 * h))⁻¹ *
          ∫⁻ s in Set.Icc (-h) h,
            ‖f (x + s • PlanarRect.dirVec (slopeToAngle ω))‖ₑ := by
  have hchange : ∀ (ω h : ℝ), 0 < h →
      (ENNReal.ofReal (2 * h))⁻¹ *
          ∫⁻ t in Set.Icc (-h) h, ‖f (x + t • PlanarRect.slopeVec ω)‖ₑ =
        (ENNReal.ofReal (2 * (Real.sqrt (1 + ω ^ 2) * h)))⁻¹ *
          ∫⁻ s in Set.Icc (-(Real.sqrt (1 + ω ^ 2) * h)) (Real.sqrt (1 + ω ^ 2) * h),
            ‖f (x + s • PlanarRect.dirVec (slopeToAngle ω))‖ₑ := by
    intro ω h hh
    set σ : ℝ := if 0 ≤ ω then (1 : ℝ) else -1
    set r : ℝ := Real.sqrt (1 + ω ^ 2)
    set c : ℝ := σ * r
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hc_ne : c ≠ 0 := mul_ne_zero (by dsimp only [σ]; split_ifs <;> norm_num) hr_pos.ne'
    have hc_abs : |c| = r := by
      dsimp only [c, σ]; rw [abs_mul, abs_of_pos hr_pos]; split_ifs <;> norm_num
    have hsmul : ∀ t : ℝ,
        t • PlanarRect.slopeVec ω = (c * t) • PlanarRect.dirVec (slopeToAngle ω) := fun t ↦ by
      rw [PlanarRect.slopeVec_eq_smul_dirVec, smul_smul, mul_comm t c]
    simp_rw [hsmul]
    let g : ℝ → ℝ≥0∞ := fun s ↦ ‖f (x + s • PlanarRect.dirVec (slopeToAngle ω))‖ₑ
    have hmp : MeasurePreserving (c * ·) (volume : Measure ℝ)
        (ENNReal.ofReal (|c|⁻¹) • (volume : Measure ℝ)) := by
      refine ⟨measurable_const_mul c, ?_⟩
      simpa [Module.finrank_self, pow_one, smul_eq_mul] using
        Measure.map_addHaar_smul (volume : Measure ℝ) hc_ne
    have himage : (c * ·) '' Set.Icc (-h) h = Set.Icc (-(r * h)) (r * h) := by
      ext s
      simp only [Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
        dsimp only [c, σ]; split_ifs <;> constructor <;> nlinarith [hr_pos]
      · intro ⟨hs1, hs2⟩
        refine ⟨s / c, ?_, mul_div_cancel₀ s hc_ne⟩
        dsimp only [c, σ]; split_ifs
        · rw [one_mul]; exact ⟨(le_div_iff₀ hr_pos).mpr (by linarith),
            (div_le_iff₀ hr_pos).mpr (by linarith)⟩
        · rw [neg_one_mul, div_neg]
          exact ⟨neg_le_neg ((div_le_iff₀ hr_pos).mpr (by linarith)),
            neg_le.mpr ((le_div_iff₀ hr_pos).mpr (by linarith))⟩
    have hint : ∫⁻ t in Set.Icc (-h) h, g (c * t) =
        ENNReal.ofReal r⁻¹ * ∫⁻ s in Set.Icc (-(r * h)) (r * h), g s := by
      simpa only [himage, Measure.restrict_smul, lintegral_smul_measure, hc_abs,
        smul_eq_mul] using
        hmp.setLIntegral_comp_emb (measurableEmbedding_mulLeft₀ hc_ne) g (Set.Icc (-h) h)
    change (ENNReal.ofReal (2 * h))⁻¹ * ∫⁻ t in Set.Icc (-h) h, g (c * t) =
      (ENNReal.ofReal (2 * (r * h)))⁻¹ * ∫⁻ s in Set.Icc (-(r * h)) (r * h), g s
    rw [hint, ← mul_assoc, ENNReal.ofReal_inv_of_pos hr_pos,
      ← ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (by linarith)).ne')
        (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by linarith)]
    congr 3; ring
  rw [lineMaximalOp_def]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ω ↦ iSup_le fun hω ↦ iSup_le fun h ↦ iSup_le fun hh ↦ ?_
    rw [hchange ω h hh]
    have hr_pos : 0 < Real.sqrt (1 + ω ^ 2) := Real.sqrt_pos.mpr (by positivity)
    exact le_iSup_of_le ω (le_iSup_of_le hω (le_iSup_of_le (Real.sqrt (1 + ω ^ 2) * h)
      (le_iSup_of_le (mul_pos hr_pos hh) le_rfl)))
  · refine iSup_le fun ω ↦ iSup_le fun hω ↦ iSup_le fun h' ↦ iSup_le fun hh' ↦ ?_
    have hr_pos : 0 < Real.sqrt (1 + ω ^ 2) := Real.sqrt_pos.mpr (by positivity)
    set h : ℝ := h' / Real.sqrt (1 + ω ^ 2)
    have hh : 0 < h := div_pos hh' hr_pos
    rw [← mul_div_cancel₀ h' hr_pos.ne', ← hchange ω h hh]
    exact le_iSup_of_le ω (le_iSup_of_le hω (le_iSup_of_le h (le_iSup_of_le hh le_rfl)))

/-- The centered directional maximal operator along slopes `Ω ⊆ ℝ`, taking the supremum over
origin-centered rectangles translated to `x`. -/
noncomputable def centeredDirectionalMaximalOp (Ω : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ :=
  ⨆ (R : PlanarRect) (_ : R.center = 0) (_ : R.HasSlopeIn Ω),
    (volume R.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖f (x + y)‖ₑ

lemma centeredDirectionalMaximalOp_def (Ω : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) :
    centeredDirectionalMaximalOp Ω f x =
      ⨆ (R : PlanarRect) (_ : R.center = 0) (_ : R.HasSlopeIn Ω),
        (volume R.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖f (x + y)‖ₑ := by rfl

/-- Lower bound for `centeredDirectionalMaximalOp` by the average over any origin-centered
admissible rectangle. -/
lemma avg_le_centeredDirectionalMaximalOp {Ω : Set ℝ} {f : EuclideanSpace ℝ (Fin 2) → F}
    {R : PlanarRect} (h0 : R.center = 0) (hR : R.HasSlopeIn Ω)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (volume R.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖f (x + y)‖ₑ ≤
      centeredDirectionalMaximalOp Ω f x :=
  le_iSup_of_le R (le_iSup_of_le h0 (le_iSup_of_le hR le_rfl))

lemma centeredDirectionalMaximalOp_le_iff {Ω : Set ℝ} {f : EuclideanSpace ℝ (Fin 2) → F}
    {x : EuclideanSpace ℝ (Fin 2)} {C : ℝ≥0∞} :
    centeredDirectionalMaximalOp Ω f x ≤ C ↔
      ∀ R : PlanarRect, R.center = 0 → R.HasSlopeIn Ω →
        (volume R.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖f (x + y)‖ₑ ≤ C := by
  simp only [centeredDirectionalMaximalOp, iSup_le_iff]

/-- Monotonicity of `centeredDirectionalMaximalOp` with respect to the slope set. -/
lemma centeredDirectionalMaximalOp_mono_slopes {Ω₁ Ω₂ : Set ℝ} (h : Ω₁ ⊆ Ω₂)
    (f : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) :
    centeredDirectionalMaximalOp Ω₁ f x ≤ centeredDirectionalMaximalOp Ω₂ f x := by
  refine centeredDirectionalMaximalOp_le_iff.mpr fun R h0 hR ↦ ?_
  rw [PlanarRect.hasSlopeIn_iff] at hR
  exact avg_le_centeredDirectionalMaximalOp h0
    ((PlanarRect.hasSlopeIn_iff R Ω₂).mpr ⟨hR.1, h hR.2⟩) x

/-- Monotonicity of `centeredDirectionalMaximalOp` with respect to the function's pointwise
enorm. -/
lemma centeredDirectionalMaximalOp_mono_fun {Ω : Set ℝ} {f g : EuclideanSpace ℝ (Fin 2) → F}
    (h : ∀ y, ‖f y‖ₑ ≤ ‖g y‖ₑ) (x : EuclideanSpace ℝ (Fin 2)) :
    centeredDirectionalMaximalOp Ω f x ≤ centeredDirectionalMaximalOp Ω g x :=
  centeredDirectionalMaximalOp_le_iff.mpr fun _ h0 hR ↦
    (mul_le_mul_right (lintegral_mono fun _ ↦ h _) _).trans
      (avg_le_centeredDirectionalMaximalOp h0 hR x)

@[simp] lemma centeredDirectionalMaximalOp_zero (Ω : Set ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    centeredDirectionalMaximalOp Ω (0 : EuclideanSpace ℝ (Fin 2) → F) x = 0 := by
  simp [centeredDirectionalMaximalOp]

@[simp] lemma centeredDirectionalMaximalOp_empty (f : EuclideanSpace ℝ (Fin 2) → F)
    (x : EuclideanSpace ℝ (Fin 2)) :
    centeredDirectionalMaximalOp ∅ f x = 0 := by
  simp [centeredDirectionalMaximalOp, PlanarRect.hasSlopeIn_iff]

private lemma setLIntegral_translate_eq {R : PlanarRect}
    (f : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) :
    ∫⁻ y in R.toSet, ‖f (x + y)‖ₑ = ∫⁻ z in (R.translate x).toSet, ‖f z‖ₑ := by
  have hpre : (x + ·) ⁻¹' (R.translate x).toSet = R.toSet := by
    ext y; rw [Set.mem_preimage, PlanarRect.mem_translate_toSet_iff, add_sub_cancel_left]
  simpa [hpre] using (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin 2))) x)
    |>.setLIntegral_comp_preimage_emb (Homeomorph.addLeft x).measurableEmbedding
    (fun z ↦ ‖f z‖ₑ) (R.translate x).toSet

private lemma exists_dilate_factor_lt {t A : ℝ≥0∞} (htA : t < A) :
    ∃ c : ℝ, 1 < c ∧ t < (ENNReal.ofReal (c ^ 2))⁻¹ * A := by
  have ht_ne_top : t ≠ ⊤ := ne_top_of_lt htA
  by_cases hA_top : A = ⊤
  · refine ⟨2, by norm_num, ?_⟩
    have h4_nz : (ENNReal.ofReal ((2 : ℝ) ^ 2))⁻¹ ≠ 0 := by simp [ENNReal.inv_eq_zero]
    rw [hA_top, ENNReal.mul_top h4_nz]; exact lt_top_iff_ne_top.mpr ht_ne_top
  · have ht_lt_A : t.toReal < A.toReal := ENNReal.toReal_strict_mono hA_top htA
    let m : ℝ := (t.toReal + A.toReal) / 2
    have hm_pos : 0 < m := by dsimp only [m]; linarith [ENNReal.toReal_nonneg (a := t)]
    let r : ℝ := A.toReal / m
    have hr1 : 1 < r := (one_lt_div hm_pos).mpr (by dsimp only [m]; linarith)
    let c : ℝ := Real.sqrt r
    have hc1 : 1 < c := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hr1
    have hc_sq : c ^ 2 = r := Real.sq_sqrt (le_trans zero_le_one hr1.le)
    have hc2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (c ^ 2) :=
      ENNReal.ofReal_pos.mpr (by rw [hc_sq]; linarith)
    refine ⟨c, hc1, ?_⟩
    have hmul : t * ENNReal.ofReal (c ^ 2) < A := by
      rw [← ENNReal.ofReal_toReal ht_ne_top, ← ENNReal.ofReal_toReal hA_top,
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := t)]), hc_sq]
      have hmr : m * r = A.toReal := mul_div_cancel₀ A.toReal hm_pos.ne'
      nlinarith [mul_lt_mul_of_pos_right (show t.toReal < m by dsimp only [m]; linarith)
        (zero_lt_one.trans hr1)]
    have hlt' := ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr hc2_pos.ne') hmul
    rwa [mul_assoc, ENNReal.mul_inv_cancel hc2_pos.ne' ENNReal.ofReal_ne_top, mul_one,
      mul_comm A] at hlt'

/-- Every strict superlevel set of `centeredDirectionalMaximalOp Ω f` is open. -/
theorem isOpen_lt_centeredDirectionalMaximalOp (Ω : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → F) (t : ℝ≥0∞) :
    IsOpen {x | t < centeredDirectionalMaximalOp Ω f x} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  simp only [mem_ofPred_eq, centeredDirectionalMaximalOp, lt_iSup_iff] at hx
  rcases hx with ⟨R, h0, hR, htA⟩
  set A : ℝ≥0∞ := (volume R.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖f (x + y)‖ₑ
  obtain ⟨c, hc1, htc⟩ := exists_dilate_factor_lt htA
  have hc0 : 0 < c := zero_lt_one.trans hc1
  let R' := R.dilate c hc0
  refine Filter.mem_of_superset (Metric.ball_mem_nhds x
    (mul_pos (sub_pos.mpr hc1) R.halfWidth_pos)) fun z hz ↦ ?_
  have hdist : ‖x - z‖ ≤ (c - 1) * R.halfWidth := by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hz; exact hz.le
  have hsub : (R.translate x).toSet ⊆ (R'.translate z).toSet := by
    intro y hy
    rw [PlanarRect.mem_translate_toSet_iff, PlanarRect.mem_toSet_iff] at hy ⊢
    simp only [R', PlanarRect.dilate_center, PlanarRect.dilate_angle,
      PlanarRect.dilate_halfLength, PlanarRect.dilate_halfWidth, h0, sub_zero] at hy ⊢
    have hdiff : y - z = (y - x) + (x - z) := by abel
    have hlen : (c - 1) * R.halfWidth ≤ (c - 1) * R.halfLength :=
      mul_le_mul_of_nonneg_left R.halfWidth_le_halfLength (sub_nonneg.mpr hc1.le)
    have hcs1 : |inner ℝ (x - z) (PlanarRect.dirVec R.angle)| ≤ ‖x - z‖ := by
      simpa [PlanarRect.norm_dirVec] using
        abs_real_inner_le_norm (x - z) (PlanarRect.dirVec R.angle)
    have hcs2 : |inner ℝ (x - z) (PlanarRect.perpVec R.angle)| ≤ ‖x - z‖ := by
      simpa [PlanarRect.norm_perpVec] using
        abs_real_inner_le_norm (x - z) (PlanarRect.perpVec R.angle)
    have hadd1 := abs_add_le (inner ℝ (y - x) (PlanarRect.dirVec R.angle))
      (inner ℝ (x - z) (PlanarRect.dirVec R.angle))
    have hadd2 := abs_add_le (inner ℝ (y - x) (PlanarRect.perpVec R.angle))
      (inner ℝ (x - z) (PlanarRect.perpVec R.angle))
    rw [hdiff, inner_add_left, inner_add_left]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hA_eq : A = (volume R.toSet)⁻¹ * ∫⁻ w in (R.translate x).toSet, ‖f w‖ₑ := by
    dsimp only [A]; rw [setLIntegral_translate_eq]
  have hc2_nz : ENNReal.ofReal (c ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc0)).ne'
  have havg : (ENNReal.ofReal (c ^ 2))⁻¹ * A ≤
      (volume R'.toSet)⁻¹ * ∫⁻ y in R'.toSet, ‖f (z + y)‖ₑ := by
    rw [hA_eq, setLIntegral_translate_eq f z, PlanarRect.volume_dilate c hc0 R,
      ENNReal.mul_inv (Or.inl hc2_nz) (Or.inl ENNReal.ofReal_ne_top), mul_assoc]
    exact mul_le_mul_right (mul_le_mul_right (lintegral_mono_set hsub) _) _
  exact (htc.trans_le havg).trans_le
    (avg_le_centeredDirectionalMaximalOp (R := R') (by simpa [R'] using h0)
      ((R.dilate_hasSlopeIn_iff c hc0 Ω).mpr hR) z)

/-- The centered directional maximal operator is Borel measurable for every function `f`. -/
theorem measurable_centeredDirectionalMaximalOp (Ω : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → F) : Measurable (centeredDirectionalMaximalOp Ω f) :=
  measurable_of_Ioi fun t ↦ (isOpen_lt_centeredDirectionalMaximalOp Ω f t).measurableSet

end MaximalOps

section RealOps

private lemma volume_le_setLIntegral_indicator {R : PlanarRect}
    {S V : Set (EuclideanSpace ℝ (Fin 2))} (hRS : R.toSet ⊆ S) (hRV : R.toSet ⊆ V) :
    volume R.toSet ≤ ∫⁻ z in S, ‖V.indicator (fun _ ↦ (1 : ℝ)) z‖ₑ := by
  calc volume R.toSet
      = ∫⁻ _ in R.toSet, (1 : ℝ≥0∞) := by simp
    _ = ∫⁻ z in R.toSet, ‖V.indicator (fun _ ↦ (1 : ℝ)) z‖ₑ :=
        setLIntegral_congr_fun R.measurableSet_toSet fun z hz ↦ by simp [hRV hz]
    _ ≤ ∫⁻ z in S, ‖V.indicator (fun _ ↦ (1 : ℝ)) z‖ₑ := lintegral_mono_set hRS

/-- The line maximal function of any indicator `X.indicator 1` is at most `1`. -/
lemma lineMaximalOp_indicator_one_le (Ω : Set ℝ)
    (X : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    lineMaximalOp Ω (X.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) x ≤ 1 := by
  rw [lineMaximalOp_le_iff]
  intro ω _ h hh
  have hint : ∫⁻ t in Set.Icc (-h) h,
      ‖X.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (x + t • PlanarRect.slopeVec ω)‖ₑ ≤
      ENNReal.ofReal (2 * h) := by
    calc ∫⁻ t in Set.Icc (-h) h,
          ‖X.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (x + t • PlanarRect.slopeVec ω)‖ₑ
        ≤ ∫⁻ _ in Set.Icc (-h) h, (1 : ℝ≥0∞) :=
          lintegral_mono fun t ↦ by by_cases ht : x + t • PlanarRect.slopeVec ω ∈ X <;> simp [ht]
      _ = volume (Set.Icc (-h) h) := by simp
      _ = ENNReal.ofReal (2 * h) := by rw [Real.volume_Icc]; congr 1; ring
  calc (ENNReal.ofReal (2 * h))⁻¹ *
        ∫⁻ t in Set.Icc (-h) h,
          ‖X.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (x + t • PlanarRect.slopeVec ω)‖ₑ
      ≤ (ENNReal.ofReal (2 * h))⁻¹ * ENNReal.ofReal (2 * h) := mul_le_mul_right hint _
    _ = 1 :=
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top

/-- The centered directional maximal function of any indicator `X.indicator 1` is at most `1`. -/
lemma centeredDirectionalMaximalOp_indicator_one_le (Ω : Set ℝ)
    (X : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    centeredDirectionalMaximalOp Ω (X.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) x ≤ 1 := by
  rw [centeredDirectionalMaximalOp_le_iff]
  intro R _ _
  have hint : ∫⁻ y in R.toSet,
      ‖X.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (x + y)‖ₑ ≤ volume R.toSet := by
    calc ∫⁻ y in R.toSet, ‖X.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (x + y)‖ₑ
        ≤ ∫⁻ _ in R.toSet, (1 : ℝ≥0∞) :=
          lintegral_mono fun y ↦ by by_cases hy : x + y ∈ X <;> simp [hy]
      _ = volume R.toSet := by simp
  calc (volume R.toSet)⁻¹ *
        ∫⁻ y in R.toSet, ‖X.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (x + y)‖ₑ
      ≤ (volume R.toSet)⁻¹ * volume R.toSet := mul_le_mul_right hint _
    _ = 1 := ENNReal.inv_mul_cancel R.volume_toSet_pos.ne' R.volume_toSet_ne_top

/-- For every open set `V`, every strict superlevel set of `lineMaximalOp Ω (V.indicator 1)` is
open (and hence Borel measurable). -/
theorem isOpen_lt_lineMaximalOp_indicator_of_isOpen (Ω : Set ℝ)
    {V : Set (EuclideanSpace ℝ (Fin 2))} (hV : IsOpen V) (t : ℝ≥0∞) :
    IsOpen {x | t < lineMaximalOp Ω (V.indicator (fun _ ↦ (1 : ℝ))) x} := by
  rw [← isClosed_compl_iff, ← isSeqClosed_iff_isClosed]
  intro u x hu hux
  simp only [mem_compl_iff, mem_ofPred_eq, not_lt] at hu ⊢
  rw [lineMaximalOp_le_iff]
  intro ω hω h hh
  let g : ℕ → ℝ → ℝ≥0∞ := fun n s ↦
    ‖V.indicator (fun _ ↦ (1 : ℝ)) (u n + s • PlanarRect.slopeVec ω)‖ₑ
  let gLim : ℝ → ℝ≥0∞ := fun s ↦
    ‖V.indicator (fun _ ↦ (1 : ℝ)) (x + s • PlanarRect.slopeVec ω)‖ₑ
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦
    ((measurable_one.indicator hV.measurableSet).comp
      (continuous_const.add (continuous_id.smul continuous_const)).measurable).eNorm
  have hliminf : ∀ s : ℝ, gLim s ≤ Filter.liminf (fun n ↦ g n s) Filter.atTop := by
    intro s
    by_cases hs : x + s • PlanarRect.slopeVec ω ∈ V
    · have htend := hux.add (tendsto_const_nhds (x := s • PlanarRect.slopeVec ω))
      have hev : ∀ᶠ n in Filter.atTop, g n s = gLim s := by
        filter_upwards [htend.eventually (hV.mem_nhds hs)] with n hn
        have hn' : u n + s • PlanarRect.slopeVec ω ∈ V := hn
        simp [g, gLim, hs, hn']
      exact (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)).liminf_eq.ge
    · simp [gLim, hs]
  have h2h_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * h) := ENNReal.ofReal_pos.mpr (by linarith)
  have hI_bound : ∀ n, ∫⁻ s in Set.Icc (-h) h, g n s ≤ ENNReal.ofReal (2 * h) * t := by
    intro n
    have hle := (lineMaximalOp_le_iff.mp (hu n)) ω hω h hh
    calc ∫⁻ s in Set.Icc (-h) h, g n s
        = ENNReal.ofReal (2 * h) *
            ((ENNReal.ofReal (2 * h))⁻¹ * ∫⁻ s in Set.Icc (-h) h, g n s) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel h2h_pos.ne' ENNReal.ofReal_ne_top, one_mul]
      _ ≤ ENNReal.ofReal (2 * h) * t := mul_le_mul_right hle _
  have hfatou : ∫⁻ s in Set.Icc (-h) h, gLim s ≤ ENNReal.ofReal (2 * h) * t :=
    (lintegral_mono hliminf).trans ((lintegral_liminf_le hg_meas).trans
      (Filter.liminf_le_of_frequently_le' (Filter.Eventually.of_forall hI_bound).frequently))
  calc (ENNReal.ofReal (2 * h))⁻¹ * ∫⁻ s in Set.Icc (-h) h, gLim s
      ≤ (ENNReal.ofReal (2 * h))⁻¹ * (ENNReal.ofReal (2 * h) * t) := mul_le_mul_right hfatou _
    _ = t := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h2h_pos.ne' ENNReal.ofReal_ne_top, one_mul]

/-- The centered directional maximal operator is bounded pointwise by the uncentered directional
maximal operator. -/
theorem centeredDirectionalMaximalOp_le_directionalMaximalOp (Ω : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    centeredDirectionalMaximalOp Ω f x ≤ directionalMaximalOp Ω f x := by
  rw [centeredDirectionalMaximalOp_le_iff]
  intro R h0 hR
  let R' := R.translate x
  have hxR' : x ∈ R'.toSet := by
    rw [PlanarRect.mem_translate_toSet_iff, sub_self, ← h0]; exact R.center_mem_toSet
  rw [setLIntegral_translate_eq f x, ← PlanarRect.volume_translate_toSet R x]
  exact avg_le_directionalMaximalOp ((R.translate_hasSlopeIn_iff x Ω).mpr hR) hxR'

/-- The uncentered directional maximal operator is bounded pointwise by `4` times the centered
directional maximal operator. -/
theorem directionalMaximalOp_le_four_mul_centeredDirectionalMaximalOp (Ω : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalOp Ω f x ≤ 4 * centeredDirectionalMaximalOp Ω f x := by
  rw [directionalMaximalOp_le_iff]
  intro R hR hxR
  let R₀ := (R.dilate 2 (by norm_num)).translate (-R.center)
  have hR₀_center : R₀.center = 0 := by simp [R₀]
  have hR₀_slope : R₀.HasSlopeIn Ω := by
    simpa [R₀, PlanarRect.translate_hasSlopeIn_iff, PlanarRect.dilate_hasSlopeIn_iff] using hR
  have hsub : R.toSet ⊆ (R₀.translate x).toSet := by
    intro y hy
    rw [PlanarRect.mem_toSet_iff] at hy hxR
    rw [PlanarRect.mem_translate_toSet_iff, PlanarRect.mem_toSet_iff, hR₀_center, sub_zero]
    have hdiff : y - x = (y - R.center) - (x - R.center) := by abel
    have h1 : inner ℝ (y - x) (PlanarRect.dirVec R.angle) =
        inner ℝ (y - R.center) (PlanarRect.dirVec R.angle) -
          inner ℝ (x - R.center) (PlanarRect.dirVec R.angle) := by rw [hdiff, inner_sub_left]
    have h2 : inner ℝ (y - x) (PlanarRect.perpVec R.angle) =
        inner ℝ (y - R.center) (PlanarRect.perpVec R.angle) -
          inner ℝ (x - R.center) (PlanarRect.perpVec R.angle) := by rw [hdiff, inner_sub_left]
    simp only [R₀, PlanarRect.translate_angle, PlanarRect.translate_halfLength,
      PlanarRect.translate_halfWidth, PlanarRect.dilate_angle, PlanarRect.dilate_halfLength,
      PlanarRect.dilate_halfWidth]
    exact ⟨by rw [h1]; exact (abs_sub _ _).trans (by linarith [hy.1, hxR.1]),
      by rw [h2]; exact (abs_sub _ _).trans (by linarith [hy.2, hxR.2])⟩
  have hvol : volume R₀.toSet = 4 * volume R.toSet := by
    rw [PlanarRect.volume_translate_toSet, PlanarRect.volume_dilate 2 (by norm_num) R]; norm_num
  have h4_ne : (4 : ℝ≥0∞) ≠ 0 := by norm_num
  have h4_top : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  calc (volume R.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖f y‖ₑ
      = 4 * ((4 * volume R.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖f y‖ₑ) := by
          rw [ENNReal.mul_inv (Or.inl h4_ne) (Or.inl h4_top), ← mul_assoc, ← mul_assoc,
            ENNReal.mul_inv_cancel h4_ne h4_top, one_mul]
    _ = 4 * ((volume R₀.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖f y‖ₑ) := by rw [hvol]
    _ ≤ 4 * ((volume R₀.toSet)⁻¹ * ∫⁻ y in (R₀.translate x).toSet, ‖f y‖ₑ) := by gcongr
    _ = 4 * ((volume R₀.toSet)⁻¹ * ∫⁻ y in R₀.toSet, ‖f (x + y)‖ₑ) := by
          rw [setLIntegral_translate_eq f x]
    _ ≤ 4 * centeredDirectionalMaximalOp Ω f x :=
          mul_le_mul_right (avg_le_centeredDirectionalMaximalOp hR₀_center hR₀_slope x) _

/-! ### `L^p` operator norms and boundedness equivalence -/

/-- The `L^p` operator norm of the line maximal operator along slopes `Ω`. -/
noncomputable def lineMaximalLpNorm (Ω : Set ℝ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (_ : MemLp f p volume) (_ : eLpNorm f p volume ≠ 0),
    eLpNorm (lineMaximalOp Ω f) p volume / eLpNorm f p volume

lemma lineMaximalLpNorm_def (Ω : Set ℝ) (p : ℝ≥0∞) :
    lineMaximalLpNorm Ω p =
      ⨆ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (_ : MemLp f p volume) (_ : eLpNorm f p volume ≠ 0),
        eLpNorm (lineMaximalOp Ω f) p volume / eLpNorm f p volume := by rfl

/-- Predicate expressing `L^p` boundedness of the line maximal operator along `Ω`. -/
def IsLineMaximalBounded (Ω : Set ℝ) (p : ℝ≥0∞) : Prop :=
  lineMaximalLpNorm Ω p < ⊤

lemma isLineMaximalBounded_iff (Ω : Set ℝ) (p : ℝ≥0∞) :
    IsLineMaximalBounded Ω p ↔ lineMaximalLpNorm Ω p < ⊤ := by rfl

@[simp] lemma lineMaximalLpNorm_empty (p : ℝ≥0∞) : lineMaximalLpNorm ∅ p = 0 := by
  rw [lineMaximalLpNorm_def]
  refine le_antisymm (iSup_le fun f ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ ?_) bot_le
  have hf0 : lineMaximalOp ∅ f = 0 := funext (lineMaximalOp_empty f)
  simp [hf0]

lemma isLineMaximalBounded_empty (p : ℝ≥0∞) : IsLineMaximalBounded ∅ p := by
  simp [IsLineMaximalBounded]

/-- The `L^p` operator norm of the centered directional maximal operator along slopes `Ω`. -/
noncomputable def centeredDirectionalMaximalLpNorm (Ω : Set ℝ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (_ : MemLp f p volume) (_ : eLpNorm f p volume ≠ 0),
    eLpNorm (centeredDirectionalMaximalOp Ω f) p volume / eLpNorm f p volume

lemma centeredDirectionalMaximalLpNorm_def (Ω : Set ℝ) (p : ℝ≥0∞) :
    centeredDirectionalMaximalLpNorm Ω p =
      ⨆ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (_ : MemLp f p volume) (_ : eLpNorm f p volume ≠ 0),
        eLpNorm (centeredDirectionalMaximalOp Ω f) p volume / eLpNorm f p volume := by rfl

/-- Predicate expressing `L^p` boundedness of the centered directional maximal operator along
`Ω`. -/
def IsCenteredDirectionalMaximalBounded (Ω : Set ℝ) (p : ℝ≥0∞) : Prop :=
  centeredDirectionalMaximalLpNorm Ω p < ⊤

lemma isCenteredDirectionalMaximalBounded_def (Ω : Set ℝ) (p : ℝ≥0∞) :
    IsCenteredDirectionalMaximalBounded Ω p ↔
      centeredDirectionalMaximalLpNorm Ω p < ⊤ := by rfl

lemma centeredDirectionalMaximalLpNorm_mono_slopes {Ω₁ Ω₂ : Set ℝ} (h : Ω₁ ⊆ Ω₂)
    (p : ℝ≥0∞) :
    centeredDirectionalMaximalLpNorm Ω₁ p ≤ centeredDirectionalMaximalLpNorm Ω₂ p := by
  refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hne ↦ ?_
  refine le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hne ?_))
  gcongr
  exact eLpNorm_mono_eNorm (measurable_centeredDirectionalMaximalOp Ω₁ f).aestronglyMeasurable
    fun x ↦ centeredDirectionalMaximalOp_mono_slopes h f x

@[simp] lemma centeredDirectionalMaximalLpNorm_empty (p : ℝ≥0∞) :
    centeredDirectionalMaximalLpNorm ∅ p = 0 := by
  rw [centeredDirectionalMaximalLpNorm_def]
  refine le_antisymm (iSup_le fun f ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ ?_) bot_le
  have hf0 : centeredDirectionalMaximalOp ∅ f = 0 := funext (centeredDirectionalMaximalOp_empty f)
  simp [hf0]

lemma isCenteredDirectionalMaximalBounded_empty (p : ℝ≥0∞) :
    IsCenteredDirectionalMaximalBounded ∅ p := by simp [IsCenteredDirectionalMaximalBounded]

/-- The centered directional maximal `L^p` norm is bounded by the uncentered directional maximal
`L^p` norm. -/
theorem centeredDirectionalMaximalLpNorm_le_directionalMaximalLpNorm (Ω : Set ℝ) (p : ℝ≥0∞) :
    centeredDirectionalMaximalLpNorm Ω p ≤ directionalMaximalLpNorm Ω p := by
  rw [directionalMaximalLpNorm_def]
  refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hne ↦ ?_
  refine le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hne ?_))
  gcongr
  exact eLpNorm_mono_eNorm (measurable_centeredDirectionalMaximalOp Ω f).aestronglyMeasurable
    fun x ↦ centeredDirectionalMaximalOp_le_directionalMaximalOp Ω f x

/-- The uncentered directional maximal `L^p` norm is bounded by `4` times the centered
directional maximal `L^p` norm. -/
theorem directionalMaximalLpNorm_le_four_mul_centeredDirectionalMaximalLpNorm
    (Ω : Set ℝ) (p : ℝ≥0∞) :
    directionalMaximalLpNorm Ω p ≤ 4 * centeredDirectionalMaximalLpNorm Ω p := by
  rw [directionalMaximalLpNorm_def]
  refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hne ↦ ?_
  have hle : eLpNorm (directionalMaximalOp Ω f) p volume ≤
      4 * eLpNorm (centeredDirectionalMaximalOp Ω f) p volume := by
    calc eLpNorm (directionalMaximalOp Ω f) p volume
        ≤ eLpNorm (fun x ↦ (4 : ℝ≥0∞) * centeredDirectionalMaximalOp Ω f x) p volume :=
          eLpNorm_mono_eNorm (measurable_directionalMaximalOp Ω f).aestronglyMeasurable
            fun x ↦ directionalMaximalOp_le_four_mul_centeredDirectionalMaximalOp Ω f x
      _ = 4 * eLpNorm (centeredDirectionalMaximalOp Ω f) p volume :=
          eLpNorm_const_mul_ennreal
            (measurable_centeredDirectionalMaximalOp Ω f).aestronglyMeasurable
  rw [centeredDirectionalMaximalLpNorm_def]
  calc eLpNorm (directionalMaximalOp Ω f) p volume / eLpNorm f p volume
      ≤ (4 * eLpNorm (centeredDirectionalMaximalOp Ω f) p volume) / eLpNorm f p volume :=
        ENNReal.div_le_div_right hle _
    _ = 4 * (eLpNorm (centeredDirectionalMaximalOp Ω f) p volume / eLpNorm f p volume) := by
        simp only [ENNReal.div_eq_inv_mul, mul_left_comm]
    _ ≤ 4 * ⨆ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (_ : MemLp f p volume)
          (_ : eLpNorm f p volume ≠ 0),
          eLpNorm (centeredDirectionalMaximalOp Ω f) p volume / eLpNorm f p volume := by
        gcongr
        exact le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hne le_rfl))

/-- The centered and uncentered directional maximal operators have the same `L^p` boundedness for
every slope set `Ω` and every exponent `p : ℝ≥0∞`. -/
theorem isCenteredDirectionalMaximalBounded_iff (Ω : Set ℝ) (p : ℝ≥0∞) :
    IsCenteredDirectionalMaximalBounded Ω p ↔ IsDirectionalMaximalBounded Ω p := by
  rw [isCenteredDirectionalMaximalBounded_def, isDirectionalMaximalBounded_iff]
  exact ⟨fun h ↦ lt_of_le_of_lt
    (directionalMaximalLpNorm_le_four_mul_centeredDirectionalMaximalLpNorm Ω p)
    (ENNReal.mul_lt_top (by norm_num) h),
    fun h ↦ lt_of_le_of_lt (centeredDirectionalMaximalLpNorm_le_directionalMaximalLpNorm Ω p) h⟩

/-! ### Kakeya-type sets and `L^p` unboundedness for `1 ≤ p < ∞` -/

/-- A slope set `Ω` admits Kakeya-type sets if for some reach parameter `A₀ > 1` and width scale
sequence `δ n → 0` in `(0, 1)`, there exist collections `R_col n` of rectangles of length `≥ 1`,
width `≤ δ n`, and slopes in `Ω` whose `A₀`-reaches achieve arbitrarily large volume expansion
relative to the union of the rectangles. -/
def AdmitsKakeyaTypeSets (Ω : Set ℝ) : Prop :=
  ∃ (A₀ : ℝ) (hA₀ : 1 < A₀),
    ∃ δ : ℕ → ℝ,
      (∀ n, δ n ∈ Set.Ioo 0 1) ∧ Antitone δ ∧ Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∃ R_col : ℕ → Set PlanarRect,
        (∀ n, ∀ R ∈ R_col n, R.HasSlopeIn Ω ∧ 1 ≤ R.length ∧ R.width ≤ δ n) ∧
        (∀ C : ℝ≥0, ∀ᶠ n in Filter.atTop,
          (C : ℝ≥0∞) ≤
            volume (⋃ R ∈ R_col n, (R.reach A₀ hA₀.le).toSet) /
              volume (⋃ R ∈ R_col n, R.toSet))

lemma admitsKakeyaTypeSets_iff (Ω : Set ℝ) :
    AdmitsKakeyaTypeSets Ω ↔
      ∃ (A₀ : ℝ) (hA₀ : 1 < A₀),
        ∃ δ : ℕ → ℝ,
          (∀ n, δ n ∈ Set.Ioo 0 1) ∧ Antitone δ ∧ Filter.Tendsto δ Filter.atTop (nhds 0) ∧
          ∃ R_col : ℕ → Set PlanarRect,
            (∀ n, ∀ R ∈ R_col n, R.HasSlopeIn Ω ∧ 1 ≤ R.length ∧ R.width ≤ δ n) ∧
            (∀ C : ℝ≥0, ∀ᶠ n in Filter.atTop,
              (C : ℝ≥0∞) ≤
                volume (⋃ R ∈ R_col n, (R.reach A₀ hA₀.le).toSet) /
                  volume (⋃ R ∈ R_col n, R.toSet)) := by rfl

/-- On the `A`-reach of an admissible rectangle `R` contained in `V`, `lineMaximalOp` of `1_V`
is at least `(2 * A)⁻¹`. -/
theorem lineMaximalOp_indicator_reach_ge {Ω : Set ℝ} {R : PlanarRect} (hR : R.HasSlopeIn Ω)
    {A : ℝ} (hA : 1 ≤ A) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (R.reach A hA).toSet)
    {V : Set (EuclideanSpace ℝ (Fin 2))} (hRV : R.toSet ⊆ V) :
    (ENNReal.ofReal (2 * A))⁻¹ ≤ lineMaximalOp Ω (V.indicator (fun _ ↦ (1 : ℝ))) x := by
  rw [PlanarRect.hasSlopeIn_iff] at hR
  obtain ⟨a, b, hba, hab_sub, -, hchord⟩ :=
    PlanarRect.slopeChord_subset_toSet_of_mem_reach hA hR.1 hx
  set r : ℝ := Real.sqrt (1 + R.slope ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  set h : ℝ := A * R.length / r
  have hh_pos : 0 < h := div_pos (mul_pos (by linarith) R.length_pos) hr_pos
  have hab_Icc : Set.Icc a b ⊆ Set.Icc (-h) h := fun _ ht ↦ by simpa [h, neg_div] using hab_sub ht
  have hint_ge : ENNReal.ofReal (R.length / r) ≤
      ∫⁻ t in Set.Icc (-h) h,
        ‖V.indicator (fun _ ↦ (1 : ℝ)) (x + t • PlanarRect.slopeVec R.slope)‖ₑ := by
    calc ENNReal.ofReal (R.length / r)
        = volume (Set.Icc a b) := by rw [← hba, Real.volume_Icc]
      _ = ∫⁻ _ in Set.Icc a b, (1 : ℝ≥0∞) := by simp
      _ = ∫⁻ t in Set.Icc a b,
            ‖V.indicator (fun _ ↦ (1 : ℝ)) (x + t • PlanarRect.slopeVec R.slope)‖ₑ :=
          setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ by simp [hRV (hchord t ht)]
      _ ≤ ∫⁻ t in Set.Icc (-h) h,
            ‖V.indicator (fun _ ↦ (1 : ℝ)) (x + t • PlanarRect.slopeVec R.slope)‖ₑ :=
          lintegral_mono_set hab_Icc
  have h2h : ENNReal.ofReal (2 * h) = ENNReal.ofReal (2 * A) * ENNReal.ofReal (R.length / r) := by
    rw [← ENNReal.ofReal_mul (by linarith)]; congr 1; dsimp only [h]; ring
  have hLr_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (R.length / r) :=
    ENNReal.ofReal_pos.mpr (div_pos R.length_pos hr_pos)
  have havg : (ENNReal.ofReal (2 * A))⁻¹ ≤
      (ENNReal.ofReal (2 * h))⁻¹ *
        ∫⁻ t in Set.Icc (-h) h,
          ‖V.indicator (fun _ ↦ (1 : ℝ)) (x + t • PlanarRect.slopeVec R.slope)‖ₑ := by
    calc (ENNReal.ofReal (2 * A))⁻¹
        = (ENNReal.ofReal (2 * A))⁻¹ *
            ((ENNReal.ofReal (R.length / r))⁻¹ * ENNReal.ofReal (R.length / r)) := by
          rw [ENNReal.inv_mul_cancel hLr_pos.ne' ENNReal.ofReal_ne_top, mul_one]
      _ = (ENNReal.ofReal (2 * h))⁻¹ * ENNReal.ofReal (R.length / r) := by
          rw [h2h, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (by linarith)).ne')
            (Or.inl ENNReal.ofReal_ne_top), mul_assoc]
      _ ≤ _ := mul_le_mul_right hint_ge _
  have hslope : R.slope ∈ Ω := by rw [PlanarRect.slope_def]; exact hR.2
  exact havg.trans (avg_le_lineMaximalOp hslope hh_pos x)

/-- On the `A`-reach of an admissible rectangle `R` contained in `V`,
`centeredDirectionalMaximalOp` of `1_V` is at least `(2 * (A + 1))⁻¹`. -/
theorem centeredDirectionalMaximalOp_indicator_reach_ge {Ω : Set ℝ} {R : PlanarRect}
    (hR : R.HasSlopeIn Ω) {A : ℝ} (hA : 1 ≤ A) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (R.reach A hA).toSet) {V : Set (EuclideanSpace ℝ (Fin 2))} (hRV : R.toSet ⊆ V) :
    (ENNReal.ofReal (2 * (A + 1)))⁻¹ ≤
      centeredDirectionalMaximalOp Ω (V.indicator (fun _ ↦ (1 : ℝ))) x := by
  let R₀ : PlanarRect :=
    { center := 0
      angle := R.angle
      halfLength := (A + 1) * R.halfLength
      halfWidth := 2 * R.halfWidth
      angle_nonneg := R.angle_nonneg
      angle_lt_pi := R.angle_lt_pi
      halfWidth_pos := by positivity [R.halfWidth_pos]
      halfWidth_le_halfLength := by nlinarith [R.halfWidth_le_halfLength, hA, R.halfLength_pos] }
  have hR₀_slope : R₀.HasSlopeIn Ω := by simpa [R₀, PlanarRect.hasSlopeIn_iff] using hR
  have hsub : R.toSet ⊆ (R₀.translate x).toSet := by
    intro y hy
    rw [PlanarRect.mem_toSet_iff] at hy
    rw [PlanarRect.mem_toSet_iff, PlanarRect.reach_center, PlanarRect.reach_angle,
      PlanarRect.reach_halfLength, PlanarRect.reach_halfWidth] at hx
    rw [PlanarRect.mem_translate_toSet_iff, PlanarRect.mem_toSet_iff]
    have hdiff : y - x = (y - R.center) - (x - R.center) := by abel
    have h1 : inner ℝ (y - x) (PlanarRect.dirVec R.angle) =
        inner ℝ (y - R.center) (PlanarRect.dirVec R.angle) -
          inner ℝ (x - R.center) (PlanarRect.dirVec R.angle) := by rw [hdiff, inner_sub_left]
    have h2 : inner ℝ (y - x) (PlanarRect.perpVec R.angle) =
        inner ℝ (y - R.center) (PlanarRect.perpVec R.angle) -
          inner ℝ (x - R.center) (PlanarRect.perpVec R.angle) := by rw [hdiff, inner_sub_left]
    simp only [R₀, sub_zero]
    exact ⟨by rw [h1]; exact (abs_sub _ _).trans (by linarith [hy.1, hx.1]),
      by rw [h2]; exact (abs_sub _ _).trans (by linarith [hy.2, hx.2])⟩
  have hvol : volume R₀.toSet = ENNReal.ofReal (2 * (A + 1)) * volume R.toSet := by
    rw [PlanarRect.volume_toSet, PlanarRect.volume_toSet, ← ENNReal.ofReal_mul (by linarith)]
    congr 1; dsimp only [R₀]; ring
  have hint_ge : volume R.toSet ≤
      ∫⁻ y in R₀.toSet, ‖V.indicator (fun _ ↦ (1 : ℝ)) (x + y)‖ₑ := by
    rw [setLIntegral_translate_eq]; exact volume_le_setLIntegral_indicator hsub hRV
  have h2A_ne : ENNReal.ofReal (2 * (A + 1)) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have havg : (ENNReal.ofReal (2 * (A + 1)))⁻¹ ≤
      (volume R₀.toSet)⁻¹ * ∫⁻ y in R₀.toSet, ‖V.indicator (fun _ ↦ (1 : ℝ)) (x + y)‖ₑ := by
    calc (ENNReal.ofReal (2 * (A + 1)))⁻¹
        = (ENNReal.ofReal (2 * (A + 1)))⁻¹ * ((volume R.toSet)⁻¹ * volume R.toSet) := by
          rw [ENNReal.inv_mul_cancel R.volume_toSet_pos.ne' R.volume_toSet_ne_top, mul_one]
      _ = (volume R₀.toSet)⁻¹ * volume R.toSet := by
          rw [hvol, ENNReal.mul_inv (Or.inl h2A_ne) (Or.inl ENNReal.ofReal_ne_top), mul_assoc]
      _ ≤ _ := mul_le_mul_right hint_ge _
  exact havg.trans (avg_le_centeredDirectionalMaximalOp (R := R₀) rfl hR₀_slope x)

/-- On the `A`-reach of an admissible rectangle `R` contained in `V`, `directionalMaximalOp`
of `1_V` is at least `A⁻¹`. -/
theorem directionalMaximalOp_indicator_reach_ge {Ω : Set ℝ} {R : PlanarRect}
    (hR : R.HasSlopeIn Ω) {A : ℝ} (hA : 1 ≤ A) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (R.reach A hA).toSet) {V : Set (EuclideanSpace ℝ (Fin 2))} (hRV : R.toSet ⊆ V) :
    (ENNReal.ofReal A)⁻¹ ≤ directionalMaximalOp Ω (V.indicator (fun _ ↦ (1 : ℝ))) x := by
  have hint_ge := volume_le_setLIntegral_indicator (R.toSet_subset_reach hA) hRV
  have hA_ne : ENNReal.ofReal A ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have havg : (ENNReal.ofReal A)⁻¹ ≤
      (volume (R.reach A hA).toSet)⁻¹ *
        ∫⁻ y in (R.reach A hA).toSet, ‖V.indicator (fun _ ↦ (1 : ℝ)) y‖ₑ := by
    calc (ENNReal.ofReal A)⁻¹
        = (ENNReal.ofReal A)⁻¹ * ((volume R.toSet)⁻¹ * volume R.toSet) := by
          rw [ENNReal.inv_mul_cancel R.volume_toSet_pos.ne' R.volume_toSet_ne_top, mul_one]
      _ = (volume (R.reach A hA).toSet)⁻¹ * volume R.toSet := by
          rw [PlanarRect.volume_reach_toSet hA R,
            ENNReal.mul_inv (Or.inl hA_ne) (Or.inl ENNReal.ofReal_ne_top), mul_assoc]
      _ ≤ _ := mul_le_mul_right hint_ge _
  exact havg.trans (avg_le_directionalMaximalOp ((R.reach_hasSlopeIn_iff A hA Ω).mpr hR) hx)

private theorem not_lpBounded_of_admitsKakeyaTypeSets {Ω : Set ℝ}
    (hK : AdmitsKakeyaTypeSets Ω) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p < ⊤)
    (T : (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
    (hT_bound : ∀ {A : ℝ} (hA : 1 ≤ A), ∃ tReal : ℝ, 0 < tReal ∧
      ∀ (R : PlanarRect), R.HasSlopeIn Ω →
        ∀ (x : EuclideanSpace ℝ (Fin 2)), x ∈ (R.reach A hA).toSet →
          ∀ (V : Set (EuclideanSpace ℝ (Fin 2))), R.toSet ⊆ V →
            ENNReal.ofReal tReal < T (V.indicator (fun _ ↦ (1 : ℝ))) x)
    (hLp : (⨆ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (_ : MemLp f p volume)
      (_ : eLpNorm f p volume ≠ 0), eLpNorm (T f) p volume / eLpNorm f p volume) < ⊤) :
    False := by
  obtain ⟨A₀, hA₀, δ, -, -, -, R_col, hR_col, hblow⟩ := hK
  obtain ⟨tReal, htReal_pos, ht_lower⟩ := hT_bound hA₀.le
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hp_ne_top : p ≠ ⊤ := hp_top.ne
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_ne_top
  set M : ℝ≥0∞ := ⨆ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (_ : MemLp f p volume)
    (_ : eLpNorm f p volume ≠ 0), eLpNorm (T f) p volume / eLpNorm f p volume
  have hMpow_ne_top : M ^ p.toReal ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg hp_pos.le hLp.ne).ne
  set t : ℝ≥0∞ := ENNReal.ofReal tReal
  have htpow_pos : 0 < tReal ^ p.toReal := Real.rpow_pos_of_pos htReal_pos p.toReal
  set C_real : ℝ := 2 * (M ^ p.toReal).toReal / (tReal ^ p.toReal) + 2
  have hnonneg : 0 ≤ 2 * (M ^ p.toReal).toReal / (tReal ^ p.toReal) :=
    div_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) htpow_pos.le
  let C : ℝ≥0 := ⟨C_real, by linarith⟩
  have hC1 : (1 : ℝ≥0∞) ≤ C := by exact_mod_cast (by linarith : (1 : ℝ) ≤ C_real)
  obtain ⟨n, hn⟩ := (hblow C).exists
  set E : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ R ∈ R_col n, R.toSet
  set E_star : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ R ∈ R_col n, (R.reach A₀ hA₀.le).toSet
  have hE_ne_top : volume E ≠ ⊤ := fun htop ↦ by
    rw [htop, ENNReal.div_top] at hn; exact not_lt_of_ge (hC1.trans hn) zero_lt_one
  have hE_pos : 0 < volume E := by
    by_contra hzero
    rw [not_lt, nonpos_iff_eq_zero] at hzero
    have hR_empty : R_col n = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro R hR
      have hle : volume R.toSet ≤ volume E :=
        measure_mono (Set.subset_biUnion_of_mem (u := fun R : PlanarRect ↦ R.toSet) hR)
      rw [hzero, nonpos_iff_eq_zero] at hle
      exact R.volume_toSet_pos.ne' hle
    have hE_star_empty : E_star = ∅ := by simp [E_star, hR_empty]
    rw [hE_star_empty, measure_empty, hzero, ENNReal.zero_div] at hn
    exact not_lt_of_ge (hC1.trans hn) zero_lt_one
  obtain ⟨V, hEV, hV_open, hV_lt⟩ := E.exists_isOpen_lt_add hE_ne_top hE_pos.ne'
  have hV_pos : 0 < volume V := lt_of_lt_of_le hE_pos (measure_mono hEV)
  have hV_ne_top : volume V ≠ ⊤ := ne_top_of_lt (hV_lt.trans (ENNReal.add_lt_top.mpr
    ⟨lt_top_iff_ne_top.mpr hE_ne_top, lt_top_iff_ne_top.mpr hE_ne_top⟩))
  have hV_le_two : volume V ≤ 2 * volume E := hV_lt.le.trans_eq (two_mul (volume E)).symm
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := V.indicator (fun _ ↦ (1 : ℝ))
  have hnorm_f : eLpNorm f p volume = (volume V) ^ (1 / p.toReal) := by
    simpa [f, Pi.one_def] using eLpNorm_indicator_const
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      (s := V) (c := (1 : ℝ)) hV_open.measurableSet.nullMeasurableSet hp0 hp_ne_top
  have hf_mem : MemLp f p volume := by
    rw [MemLp, hnorm_f]; exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hV_ne_top
  have hf_ne_zero : eLpNorm f p volume ≠ 0 := by
    rw [hnorm_f]; exact (ENNReal.rpow_pos hV_pos hV_ne_top).ne'
  have hpow_f : (eLpNorm f p volume) ^ p.toReal = volume V := by
    rw [hnorm_f, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
  have hE_star_sub : E_star ⊆ {x | t < T f x} := by
    intro x hx
    simp only [E_star, Set.mem_iUnion, exists_prop] at hx
    rcases hx with ⟨R, hR, hxR⟩
    exact ht_lower R (hR_col n R hR).1 x hxR V
      ((Set.subset_biUnion_of_mem (u := fun R : PlanarRect ↦ R.toSet) hR).trans hEV)
  have hcheb : t ^ p.toReal * volume E_star ≤ (eLpNorm (T f) p volume) ^ p.toReal := by
    calc t ^ p.toReal * volume E_star
        ≤ t ^ p.toReal * volume {x | t < T f x} := mul_le_mul_right (measure_mono hE_star_sub) _
      _ ≤ t ^ p.toReal * volume {x | t ≤ ‖T f x‖ₑ} := by gcongr; exact fun hx ↦ le_of_lt hx
      _ ≤ (eLpNorm (T f) p volume) ^ p.toReal :=
          mul_meas_ge_le_pow_eLpNorm' volume hp0 hp_ne_top t
  have hle_M : eLpNorm (T f) p volume / eLpNorm f p volume ≤ M :=
    le_iSup_of_le f (le_iSup_of_le hf_mem (le_iSup_of_le hf_ne_zero le_rfl))
  have hbound : t ^ p.toReal * (volume E_star / (2 * volume E)) ≤ M ^ p.toReal := by
    calc t ^ p.toReal * (volume E_star / (2 * volume E))
        ≤ t ^ p.toReal * (volume E_star / volume V) := by gcongr
      _ = (t ^ p.toReal * volume E_star) / volume V := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_left_comm]
      _ ≤ (eLpNorm (T f) p volume) ^ p.toReal / volume V := ENNReal.div_le_div_right hcheb _
      _ = (eLpNorm (T f) p volume / eLpNorm f p volume) ^ p.toReal := by
          rw [ENNReal.div_rpow_of_nonneg _ _ hp_pos.le, hpow_f]
      _ ≤ M ^ p.toReal := ENNReal.rpow_le_rpow hle_M hp_pos.le
  have hC_le_ratio : (C : ℝ≥0∞) / 2 ≤ volume E_star / (2 * volume E) := by
    calc (C : ℝ≥0∞) / 2
        = 2⁻¹ * (C : ℝ≥0∞) := ENNReal.div_eq_inv_mul
      _ ≤ 2⁻¹ * (volume E_star / volume E) := mul_le_mul_right hn _
      _ = volume E_star / (2 * volume E) := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
            ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_assoc]
  have hstrict : M ^ p.toReal < t ^ p.toReal * ((C : ℝ≥0∞) / 2) := by
    have hC2 : (C : ℝ≥0∞) / 2 = ENNReal.ofReal (C_real / 2) := by
      have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [ENNReal.coe_nnreal_eq, h2, ← ENNReal.ofReal_div_of_pos (by norm_num)]; rfl
    rw [show t ^ p.toReal = ENNReal.ofReal (tReal ^ p.toReal) from
        ENNReal.ofReal_rpow_of_pos htReal_pos,
      hC2, ← ENNReal.ofReal_mul htpow_pos.le, ← ENNReal.ofReal_toReal hMpow_ne_top,
      ENNReal.ofReal_lt_ofReal_iff (mul_pos htpow_pos (by linarith))]
    have hcalc : tReal ^ p.toReal * (C_real / 2) = (M ^ p.toReal).toReal + tReal ^ p.toReal := by
      dsimp only [C_real]; field_simp [htpow_pos.ne']
    linarith
  exact not_lt_of_ge ((mul_le_mul_right hC_le_ratio _).trans hbound) hstrict

/-- If a slope set `Ω` admits Kakeya-type sets, then `lineMaximalOp Ω` is unbounded on `L^p(ℝ²)`
for every `1 ≤ p < ∞`. -/
theorem AdmitsKakeyaTypeSets.not_isLineMaximalBounded {Ω : Set ℝ}
    (hK : AdmitsKakeyaTypeSets Ω) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p < ⊤) :
    ¬ IsLineMaximalBounded Ω p := by
  intro hB
  refine not_lpBounded_of_admitsKakeyaTypeSets hK hp1 hp_top (lineMaximalOp Ω)
    (fun {A} hA ↦ ⟨(4 * A)⁻¹, by positivity, fun R hR x hx V hRV ↦ ?_⟩) hB
  have hlt : ENNReal.ofReal (4 * A)⁻¹ < (ENNReal.ofReal (2 * A))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (by linarith)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (inv_strictAnti₀ (by linarith) (by linarith))
  exact hlt.trans_le (lineMaximalOp_indicator_reach_ge hR hA hx hRV)

/-- If a slope set `Ω` admits Kakeya-type sets, then `centeredDirectionalMaximalOp Ω` is
unbounded on `L^p(ℝ²)` for every `1 ≤ p < ∞`. -/
theorem AdmitsKakeyaTypeSets.not_isCenteredDirectionalMaximalBounded {Ω : Set ℝ}
    (hK : AdmitsKakeyaTypeSets Ω) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p < ⊤) :
    ¬ IsCenteredDirectionalMaximalBounded Ω p := by
  intro hB
  refine not_lpBounded_of_admitsKakeyaTypeSets hK hp1 hp_top (centeredDirectionalMaximalOp Ω)
    (fun {A} hA ↦ ⟨(4 * (A + 1))⁻¹, by positivity, fun R hR x hx V hRV ↦ ?_⟩) hB
  have hlt : ENNReal.ofReal (4 * (A + 1))⁻¹ < (ENNReal.ofReal (2 * (A + 1)))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (by linarith)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (inv_strictAnti₀ (by linarith) (by linarith))
  exact hlt.trans_le (centeredDirectionalMaximalOp_indicator_reach_ge hR hA hx hRV)

/-- If a slope set `Ω` admits Kakeya-type sets, then `directionalMaximalOp Ω` is unbounded on
`L^p(ℝ²)` for every `1 ≤ p < ∞`. -/
theorem AdmitsKakeyaTypeSets.not_isDirectionalMaximalBounded {Ω : Set ℝ}
    (hK : AdmitsKakeyaTypeSets Ω) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p < ⊤) :
    ¬ IsDirectionalMaximalBounded Ω p := by
  rw [← isCenteredDirectionalMaximalBounded_iff]
  exact hK.not_isCenteredDirectionalMaximalBounded hp1 hp_top

end RealOps

end MeasureTheory
