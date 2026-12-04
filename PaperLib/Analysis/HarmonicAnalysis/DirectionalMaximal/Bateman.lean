module

public import PaperLib.Analysis.DirectionalMaximal.Defs
public import PaperLib.Analysis.DirectionalMaximal.Lacunary
public import PaperLib.Meta.Megatheorem

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Bateman's Characterization of Planar Directional Maximal Operators

This module formalizes Michael Bateman's characterization (2009) of `L^p(ℝ²)` boundedness
(`1 < p < ∞`) for planar directional maximal operators: an angle set `Θ ⊆ [0, π)` yields an
`L^p`-bounded directional maximal operator for every `1 < p < ∞` (equivalently, for some
`1 < p < ∞`) if and only if `Θ` is finitely lacunary, and otherwise `Θ` admits Kakeya blows.

Alongside the canonical megatheorem pillar and its standard `@[megatheorem_corollary]` consequences
for angle and slope sets, this module establishes the unmarked sharpness (under standard Lean
axioms) result `PaperLib.MeasureTheory.isDirectionalMaximalAngleBounded_top` showing that
`L^∞(ℝ²)` boundedness holds for every angle set `Θ` regardless of finite lacunarity.

## Main declarations

* `PaperLib.MeasureTheory.isDirectionalMaximalAngleBounded_top`: unconditional `L^∞(ℝ²)`
  boundedness for every angle set `Θ ⊆ ℝ` (sharpness of `p < ⊤`).
* `PaperLib.MeasureTheory.isDirectionalMaximalAngleBounded_of_disjoint_Ico_zero_pi`,
  `PaperLib.MeasureTheory.not_isFinitelyLacunary_and_bounded_Icc_two_pi`: unmarked sharpness
  witnesses showing that `Θ ⊆ [0, π)` cannot be omitted from `bateman_directionalMaximal_iff`.
* `PaperLib.MeasureTheory.bateman_directionalMaximal_iff`: Bateman's characterization for angle
  sets `Θ ⊆ [0, π)`.
* `PaperLib.MeasureTheory.bateman_tfae_not_isFinitelyLacunary`,
  `PaperLib.MeasureTheory.bateman_isFinitelyLacunary_iff_bounded`,
  `PaperLib.MeasureTheory.bateman_isFinitelyLacunary_iff_exists_bounded`: three-way equivalence
  and `∀ p` / `∃ p` boundedness characterizations for angle sets `Θ ⊆ [0, π)`.
* `PaperLib.MeasureTheory.bateman_isDirectionalMaximalBounded_of_isFinitelyLacunary`,
  `PaperLib.MeasureTheory.bateman_not_isFinitelyLacunary_of_unbounded_slope`,
  `PaperLib.MeasureTheory.bateman_hasKakeyaBlow_of_unbounded_slope`: slope-set consequences
  obtained via `MeasureTheory.IsFinitelyLacunary.image_slopeToAngle`.

## Formalization notes

None.
-/

public section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Real

namespace PaperLib.MeasureTheory

/-! ### Unmarked endpoint and domain sharpness under standard Lean axioms -/

/-- Sharpness of `p < ⊤`: for every angle set `Θ ⊆ ℝ` (including non-finitely-lacunary sets
such as `Set.Ico 0 Real.pi`), the angle-based directional maximal operator is bounded on
`L^∞(ℝ²)`. -/
theorem isDirectionalMaximalAngleBounded_top (Θ : Set ℝ) :
    IsDirectionalMaximalAngleBounded Θ ⊤ := by
  rw [isDirectionalMaximalAngleBounded_iff, directionalMaximalAngleLpNorm_def]
  refine lt_of_le_of_lt (iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun _ ↦ ?_) ENNReal.one_lt_top
  have hpoint : ∀ x : EuclideanSpace ℝ (Fin 2),
      directionalMaximalAngleOp Θ f x ≤ eLpNormEssSup f volume := by
    intro x
    rw [directionalMaximalAngleOp_le_iff]
    intro R _ _
    have hint : ∫⁻ y in R.toSet, ‖f y‖ₑ ≤ volume R.toSet * eLpNormEssSup f volume := by
      calc ∫⁻ y in R.toSet, ‖f y‖ₑ
          ≤ ∫⁻ _ in R.toSet, eLpNormEssSup f volume :=
            setLIntegral_mono_ae' R.measurableSet_toSet
              (ae_le_eLpNormEssSup.mono fun _ hy _ ↦ hy)
        _ = volume R.toSet * eLpNormEssSup f volume := by rw [setLIntegral_const, mul_comm]
    calc (volume R.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖f y‖ₑ
        ≤ (volume R.toSet)⁻¹ * (volume R.toSet * eLpNormEssSup f volume) :=
          mul_le_mul_right hint _
      _ = eLpNormEssSup f volume := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel R.volume_toSet_pos.ne' R.volume_toSet_ne_top,
            one_mul]
  have hop_le : eLpNorm (directionalMaximalAngleOp Θ f) ⊤ volume ≤ eLpNorm f ⊤ volume := by
    rw [eLpNorm_exponent_top
        (measurable_directionalMaximalAngleOp Θ f).aestronglyMeasurable,
      eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x ↦ by
      simpa only [eNorm_eq_self] using hpoint x)
  exact ENNReal.div_le_of_le_mul (by simpa only [one_mul] using hop_le)

/-- If `Θ : Set ℝ` is disjoint from `[0, π)`, then `directionalMaximalAngleOp Θ` vanishes
identically and is therefore bounded on `L^p(ℝ²)` for every `p : ℝ≥0∞`. -/
theorem isDirectionalMaximalAngleBounded_of_disjoint_Ico_zero_pi {Θ : Set ℝ}
    (hΘ : Disjoint Θ (Set.Ico 0 Real.pi)) (p : ℝ≥0∞) :
    IsDirectionalMaximalAngleBounded Θ p := by
  rw [isDirectionalMaximalAngleBounded_iff, directionalMaximalAngleLpNorm_def]
  refine lt_of_le_of_lt (iSup_le fun f ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ ?_) ENNReal.one_lt_top
  have hzero : directionalMaximalAngleOp Θ f = 0 := by
    ext x
    rw [Pi.zero_apply, ← bot_eq_zero, ← le_bot_iff, bot_eq_zero, directionalMaximalAngleOp_le_iff]
    intro R hR _
    exact False.elim (Set.disjoint_left.mp hΘ hR ⟨R.angle_nonneg, R.angle_lt_pi⟩)
  simp [hzero]

/-- Sharpness of `Θ ⊆ [0, π)`: the interval `[2 * π, 2 * π + 1]` is not finitely lacunary, yet
its angle-based directional maximal operator is bounded on `L^p(ℝ²)` for every `p : ℝ≥0∞`. -/
theorem not_isFinitelyLacunary_and_bounded_Icc_two_pi :
    ¬ IsFinitelyLacunary (Set.Icc (2 * Real.pi) (2 * Real.pi + 1)) ∧
      ∀ p : ℝ≥0∞, IsDirectionalMaximalAngleBounded (Set.Icc (2 * Real.pi) (2 * Real.pi + 1)) p :=
  ⟨fun hL ↦ not_isFinitelyLacunary_Ioo (by linarith : 2 * Real.pi < 2 * Real.pi + 1)
      (isFinitelyLacunary_mono Set.Ioo_subset_Icc_self hL),
    isDirectionalMaximalAngleBounded_of_disjoint_Ico_zero_pi (Set.disjoint_left.mpr fun _ hx h0 ↦ by
      linarith [hx.1, h0.2, Real.pi_pos])⟩

/-! ### Bateman's characterization and standard corollaries -/

/-- **Bateman's characterization of planar directional maximal operators** (2009): for any set
of angles `Θ ⊆ [0, π)`, `directionalMaximalAngleOp Θ` is bounded on `L^p(ℝ²)` for every
`1 < p < ∞` if and only if `Θ` is finitely lacunary, and otherwise `Θ` admits Kakeya blows.

Reference: Michael Bateman (2009), "Kakeya sets and directional maximal operators in the plane",
*Duke Math. J.* 147(1), 55–77. -/
megatheorem bateman_directionalMaximal_iff {Θ : Set ℝ} (hΘ : Θ ⊆ Set.Ico 0 Real.pi) :
    (IsFinitelyLacunary Θ ↔
      ∀ p : ℝ≥0∞, 1 < p → p < ⊤ → IsDirectionalMaximalAngleBounded Θ p) ∧
    (¬ IsFinitelyLacunary Θ ↔ HasKakeyaBlowAngle Θ)

/-- Three-way equivalence for non-finitely-lacunary angle sets `Θ ⊆ [0, π)`: failure of finite
lacunarity, existence of Kakeya blows, and `L^p(ℝ²)` unboundedness for every `1 < p < ∞`. -/
@[megatheorem_corollary]
theorem bateman_tfae_not_isFinitelyLacunary {Θ : Set ℝ} (hΘ : Θ ⊆ Set.Ico 0 Real.pi) :
    List.TFAE [¬ IsFinitelyLacunary Θ, HasKakeyaBlowAngle Θ,
      ∀ p : ℝ≥0∞, 1 < p → p < ⊤ → ¬ IsDirectionalMaximalAngleBounded Θ p] := by
  tfae_have 1 → 2 := (bateman_directionalMaximal_iff hΘ).2.mp
  tfae_have 2 → 3 := fun hK _ hp1 hp_top ↦ hK.not_isDirectionalMaximalAngleBounded hp1 hp_top
  tfae_have 3 → 1 := fun hU hL ↦
    hU 2 (by norm_num) (by norm_num)
      ((bateman_directionalMaximal_iff hΘ).1.mp hL 2 (by norm_num) (by norm_num))
  tfae_finish

/-- An angle set `Θ ⊆ [0, π)` is finitely lacunary if and only if its directional maximal
operator is `L^p(ℝ²)`-bounded for every `1 < p < ∞`. -/
@[megatheorem_corollary]
theorem bateman_isFinitelyLacunary_iff_bounded {Θ : Set ℝ} (hΘ : Θ ⊆ Set.Ico 0 Real.pi) :
    IsFinitelyLacunary Θ ↔
      ∀ p : ℝ≥0∞, 1 < p → p < ⊤ → IsDirectionalMaximalAngleBounded Θ p :=
  (bateman_directionalMaximal_iff hΘ).1

/-- An angle set `Θ ⊆ [0, π)` is finitely lacunary if and only if its directional maximal
operator is `L^p(ℝ²)`-bounded for some `1 < p < ∞`. -/
@[megatheorem_corollary]
theorem bateman_isFinitelyLacunary_iff_exists_bounded {Θ : Set ℝ}
    (hΘ : Θ ⊆ Set.Ico 0 Real.pi) :
    IsFinitelyLacunary Θ ↔
      ∃ p : ℝ≥0∞, 1 < p ∧ p < ⊤ ∧ IsDirectionalMaximalAngleBounded Θ p := by
  constructor
  · intro hL
    exact ⟨2, by norm_num, by norm_num,
      (bateman_directionalMaximal_iff hΘ).1.mp hL 2 (by norm_num) (by norm_num)⟩
  · rintro ⟨p, hp1, hp_top, hB⟩
    by_contra hnot
    exact ((bateman_directionalMaximal_iff hΘ).2.mp hnot).not_isDirectionalMaximalAngleBounded
      hp1 hp_top hB

private lemma slopeToAngle_image_subset_Ico (Ω : Set ℝ) :
    slopeToAngle '' Ω ⊆ Set.Ico 0 Real.pi := by
  rintro _ ⟨s, _, rfl⟩
  exact ⟨slopeToAngle_nonneg s, slopeToAngle_lt_pi s⟩

/-- Every finitely lacunary set of slopes `Ω ⊆ ℝ` yields an `L^p(ℝ²)`-bounded directional
maximal operator for every `1 < p < ∞`. -/
@[megatheorem_corollary]
theorem bateman_isDirectionalMaximalBounded_of_isFinitelyLacunary {Ω : Set ℝ}
    (hΩ : IsFinitelyLacunary Ω) {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p < ⊤) :
    IsDirectionalMaximalBounded Ω p := by
  rw [isDirectionalMaximalBounded_iff_angleBounded]
  exact (bateman_directionalMaximal_iff (slopeToAngle_image_subset_Ico Ω)).1.mp
    hΩ.image_slopeToAngle p hp1 hp_top

/-- If the directional maximal operator for a slope set `Ω ⊆ ℝ` is unbounded on `L^p(ℝ²)` for
some `1 < p < ∞`, then `Ω` is not finitely lacunary. -/
@[megatheorem_corollary]
theorem bateman_not_isFinitelyLacunary_of_unbounded_slope {Ω : Set ℝ} {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp_top : p < ⊤) (hU : ¬ IsDirectionalMaximalBounded Ω p) :
    ¬ IsFinitelyLacunary Ω :=
  fun hΩ ↦ hU (bateman_isDirectionalMaximalBounded_of_isFinitelyLacunary hΩ hp1 hp_top)

/-- If the directional maximal operator for a slope set `Ω ⊆ ℝ` is unbounded on `L^p(ℝ²)` for
some `1 < p < ∞`, then `Ω` admits Kakeya blows. -/
@[megatheorem_corollary]
theorem bateman_hasKakeyaBlow_of_unbounded_slope {Ω : Set ℝ} {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp_top : p < ⊤) (hU : ¬ IsDirectionalMaximalBounded Ω p) :
    HasKakeyaBlow Ω := by
  rw [hasKakeyaBlow_iff_angle]
  rw [isDirectionalMaximalBounded_iff_angleBounded] at hU
  have hsub := slopeToAngle_image_subset_Ico Ω
  refine (bateman_directionalMaximal_iff hsub).2.mp fun hL ↦ ?_
  exact hU ((bateman_directionalMaximal_iff hsub).1.mp hL p hp1 hp_top)

end PaperLib.MeasureTheory
