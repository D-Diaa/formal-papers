/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.GradientFlow.Nonautonomous.Defs
public import PaperLib.Analysis.Variational.MoreauDecomposition

import PaperLib.Analysis.Variational.BrezisChainRule
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Order.Monotone
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Regularity and Measurability of Nonautonomous Moreau–Yosida Approximations

Foundational slicewise regularity, uniform bounds, time-increment estimates, co-countable time
continuity, and Bochner/Borel measurability for a Yotsutani potential family
`GradientFlow.IsYotsutaniPotentialFamily T Z α φ` and its slicewise Moreau–Yosida regularization
`TauCeti.moreauEnvelope (φ t) τ x`, proximal map `TauCeti.proximalMap (φ t) τ x`, and Yosida
approximation `(τ : ℝ)⁻¹ • (x - TauCeti.proximalMap (φ t) τ x)`, valid on arbitrary (not
necessarily separable) real Hilbert spaces `H` under standard Lean axioms.

## Main definitions

* `PaperLib.GradientFlow.variationOnZero`: cumulative total variation
  `t ↦ (eVariationOn h (Icc 0 t)).toReal` on `[0, T]`.

## Main results

* `PaperLib.GradientFlow.IsYotsutaniPotentialFamily.isProper`: every slice `φ t`
  (`t ∈ [0, T] \ Z`) is proper in the sense of `TauCeti.IsProper`.
* `PaperLib.GradientFlow.monotoneOn_variationOnZero` and
  `PaperLib.GradientFlow.abs_sub_le_variationOnZero_sub`: monotonicity and increment control for
  cumulative total variation.
* `PaperLib.GradientFlow.IsYotsutaniPotentialFamily.exists_reference_curve`,
  `PaperLib.GradientFlow.IsYotsutaniPotentialFamily.exists_uniform_affine_lower_bound`, and
  `PaperLib.GradientFlow.IsYotsutaniPotentialFamily.exists_uniform_moreau_bounds`: bounded
  reference curve, uniform affine lower bound, and uniform Moreau–Yosida bounds for `0 < τ ≤ 1`.
* `PaperLib.GradientFlow.moreauEnvelope_add_nonneg_of_norm_proximalMap_le`,
  `PaperLib.GradientFlow.norm_proximalMap_sub_sq_div_le_of_regularity`, and
  `PaperLib.GradientFlow.moreauEnvelope_sub_le_of_regularity`: quantitative forward-in-time
  increment estimates for the Moreau envelope and proximal map under Yotsutani regularity.
* `IsYotsutaniPotentialFamily.exists_countable_continuousWithinAt_moreau_fixed` and
  `IsYotsutaniPotentialFamily.exists_countable_continuousWithinAt_moreau_comp`:
  co-countable continuity in time on `[0, T] \ Z` at fixed points and along continuous curves.
* `PaperLib.GradientFlow.IsYotsutaniPotentialFamily.aestronglyMeasurable_proximalMap_const`,
  `PaperLib.GradientFlow.IsYotsutaniPotentialFamily.aestronglyMeasurable_proximalMap_comp`,
  `PaperLib.GradientFlow.IsYotsutaniPotentialFamily.aestronglyMeasurable_yosidaApprox_comp`,
  `PaperLib.GradientFlow.IsYotsutaniPotentialFamily.aestronglyMeasurable_moreauEnvelope_comp`,
  `PaperLib.GradientFlow.IsYotsutaniPotentialFamily.aemeasurable_apply_comp`, and
  `PaperLib.GradientFlow.IsYotsutaniPotentialFamily.aemeasurable_toReal_apply_comp`: strong and
  Borel measurability in time without separability hypotheses on `H`.

## References

* S. Yotsutani, *Evolution equations associated with the subdifferentials*, J. Math. Soc. Japan
  31 (1979), 623–646.
-/

public section

noncomputable section

open Filter GradientFlow MeasureTheory Set TauCeti Topology
open scoped ENNReal NNReal InnerProductSpace

namespace PaperLib.GradientFlow

/-! ### Properness accessor and cumulative total variation -/

section Basic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ} {Z : Set ℝ} {α : ℝ} {φ : ℝ → H → EReal}

/-- Every slice `φ t` (`t ∈ [0, T] \ Z`) of a Yotsutani potential family is proper. -/
theorem IsYotsutaniPotentialFamily.isProper (hφ : IsYotsutaniPotentialFamily T Z α φ)
    {t : ℝ} (ht : t ∈ Icc 0 T \ Z) : TauCeti.IsProper (φ t) :=
  TauCeti.isProper_iff.2 ⟨hφ.ne_bot t ht, hφ.proper_nonempty t ht⟩

/-- Cumulative total variation of `h : ℝ → ℝ` on `[0, t]`. -/
def variationOnZero (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  (eVariationOn h (Icc 0 t)).toReal

/-- Defining formula for `PaperLib.GradientFlow.variationOnZero`. -/
theorem variationOnZero_def (h : ℝ → ℝ) (t : ℝ) :
    variationOnZero h t = (eVariationOn h (Icc 0 t)).toReal := by
  rfl

/-- `variationOnZero h t` is nonnegative. -/
theorem variationOnZero_nonneg (h : ℝ → ℝ) (t : ℝ) : 0 ≤ variationOnZero h t :=
  ENNReal.toReal_nonneg

/-- `variationOnZero h 0 = 0`. -/
@[simp]
theorem variationOnZero_zero (h : ℝ → ℝ) : variationOnZero h 0 = 0 := by
  rw [variationOnZero_def, Icc_self]
  simp [eVariationOn.subsingleton]

/-- On `[0, T]`, `variationOnZero h` is monotone whenever `h` has bounded variation on `[0, T]`. -/
theorem monotoneOn_variationOnZero {h : ℝ → ℝ} {T : ℝ} (hh : BoundedVariationOn h (Icc 0 T)) :
    MonotoneOn (variationOnZero h) (Icc 0 T) := by
  intro s _ t ht hst
  rw [variationOnZero_def, variationOnZero_def]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top hh
    (eVariationOn.mono h (Icc_subset_Icc_right ht.2)))
    (eVariationOn.mono h (Icc_subset_Icc_right hst))

/-- Increments of a function of bounded variation on `[0, T]` are controlled by increments of
`variationOnZero`. -/
theorem abs_sub_le_variationOnZero_sub {h : ℝ → ℝ} {T s t : ℝ}
    (hh : BoundedVariationOn h (Icc 0 T)) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    |h t - h s| ≤ variationOnZero h t - variationOnZero h s := by
  have hadd := eVariationOn.Icc_add_Icc h (s := univ) hs hst (mem_univ s)
  simp only [univ_inter] at hadd
  have hfin_t : eVariationOn h (Icc 0 t) ≠ ⊤ :=
    ne_top_of_le_ne_top hh (eVariationOn.mono h (Icc_subset_Icc_right ht))
  have hfin_s : eVariationOn h (Icc 0 s) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_t (eVariationOn.mono h (Icc_subset_Icc_right hst))
  have hfin_st : eVariationOn h (Icc s t) ≠ ⊤ :=
    ne_top_of_le_ne_top hh (eVariationOn.mono h (Icc_subset_Icc hs ht))
  have htoReal : variationOnZero h s + (eVariationOn h (Icc s t)).toReal = variationOnZero h t := by
    rw [variationOnZero_def, variationOnZero_def, ← ENNReal.toReal_add hfin_s hfin_st, hadd]
  have hdist : |h t - h s| ≤ (eVariationOn h (Icc s t)).toReal := by
    simpa only [Real.dist_eq] using
      (hh.mono (Icc_subset_Icc hs ht)).dist_le ⟨hst, le_rfl⟩ ⟨le_rfl, hst⟩
  linarith

end Basic

/-! ### Reference curve, uniform affine lower bound, and uniform Moreau bounds -/

section UniformBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ} {Z : Set ℝ} {α : ℝ} {φ : ℝ → H → EReal}

/-- **Bounded reference curve in the effective domains.** Every Yotsutani potential family admits
constants `R₀ ≥ 0` and `M₀` such that every slice `φ t` (`t ∈ [0, T] \ Z`) attains a finite value
`≤ M₀` at some point `w` with `‖w‖ ≤ R₀`. -/
theorem IsYotsutaniPotentialFamily.exists_reference_curve
    (hφ : IsYotsutaniPotentialFamily T Z α φ) :
    ∃ R₀ M₀ : ℝ, 0 ≤ R₀ ∧ ∀ t ∈ Icc 0 T \ Z,
      ∃ w : H, φ t w ≠ ⊤ ∧ ‖w‖ ≤ R₀ ∧ (φ t w).toReal ≤ M₀ := by
  obtain ⟨w₀, hw₀⟩ := hφ.proper_nonempty 0 hφ.zero_mem_sdiff
  obtain ⟨K, _, g, h, hg_ac, _, hh_bv, hreg⟩ := hφ.regularity (‖w₀‖ + 1) (by positivity)
  have hg_bv : BoundedVariationOn g (Icc 0 T) := by
    simpa only [uIcc_of_le hφ.T_pos.le] using hg_ac.boundedVariationOn
  have hw₀_mem : w₀ ∈ {x : H | φ 0 x ≠ ⊤} ∩ Metric.closedBall (0 : H) (‖w₀‖ + 1) :=
    ⟨hw₀, by rw [Metric.mem_closedBall, dist_zero_right]; linarith⟩
  obtain ⟨hnn, hstep⟩ := hreg 0 hφ.zero_mem_sdiff w₀ hw₀_mem
  set Φ₀ : ℝ := (φ 0 w₀).toReal + K
  refine ⟨‖w₀‖ + variationOnZero g T * Φ₀ ^ α, (φ 0 w₀).toReal + variationOnZero h T * Φ₀,
    add_nonneg (norm_nonneg _) (mul_nonneg (variationOnZero_nonneg _ _) (Real.rpow_nonneg hnn _)),
    fun t ht ↦ ?_⟩
  obtain ⟨w, hw_top, hw_dist, hw_val⟩ := hstep t ht
  have hvar_le : ∀ {f : ℝ → ℝ}, BoundedVariationOn f (Icc 0 T) →
      |f t - f 0| ≤ variationOnZero f T := fun hf ↦ by
    have h1 := abs_sub_le_variationOnZero_sub hf le_rfl ht.1.1 ht.1.2
    rw [variationOnZero_zero, sub_zero] at h1
    exact h1.trans (monotoneOn_variationOnZero hf ht.1 ⟨hφ.T_pos.le, le_rfl⟩ ht.1.2)
  have hg_le := hvar_le hg_bv
  have hh_le := hvar_le hh_bv
  refine ⟨w, hw_top, ?_, ?_⟩
  · calc ‖w‖ = ‖w₀ + (w - w₀)‖ := by abel_nf
      _ ≤ ‖w₀‖ + ‖w - w₀‖ := norm_add_le _ _
      _ ≤ ‖w₀‖ + |g t - g 0| * Φ₀ ^ α := by linarith
      _ ≤ ‖w₀‖ + variationOnZero g T * Φ₀ ^ α := by gcongr
  · exact hw_val.trans (add_le_add_right (mul_le_mul_of_nonneg_right hh_le hnn) _)

/-- **Uniform affine lower bound.** Every Yotsutani potential family is uniformly bounded below by
an affine function `-C₁ ‖x‖ - C₂` across all slices `t ∈ [0, T] \ Z` and all `x ∈ dom (φ t)`. -/
theorem IsYotsutaniPotentialFamily.exists_uniform_affine_lower_bound
    (hφ : IsYotsutaniPotentialFamily T Z α φ) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ t ∈ Icc 0 T \ Z, ∀ x : H,
      φ t x ≠ ⊤ → -C₁ * ‖x‖ - C₂ ≤ (φ t x).toReal := by
  obtain ⟨R₀, M₀, hR₀, href⟩ := IsYotsutaniPotentialFamily.exists_reference_curve hφ
  obtain ⟨K, hK, _, _, _, _, _, hreg⟩ := hφ.regularity (R₀ + 1) (by linarith)
  set M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  refine ⟨K + M, (K + M) * R₀ + K, by positivity, by positivity, fun t ht x hx ↦ ?_⟩
  obtain ⟨w, hw_top, hw_norm, hw_val⟩ := href t ht
  have hw_le_M : (φ t w).toReal ≤ M := hw_val.trans (le_max_left _ _)
  by_cases hdist : ‖x - w‖ ≤ 1
  · have hx_norm : ‖x‖ ≤ R₀ + 1 := by
      calc ‖x‖ = ‖w + (x - w)‖ := by abel_nf
        _ ≤ ‖w‖ + ‖x - w‖ := norm_add_le _ _
        _ ≤ R₀ + 1 := by linarith
    have hnn := (hreg t ht x ⟨hx, by rwa [Metric.mem_closedBall, dist_zero_right]⟩).1
    nlinarith [norm_nonneg x]
  · push Not at hdist
    have hpos : 0 < ‖x - w‖ := by linarith
    set θ : ℝ := (‖x - w‖)⁻¹
    have hθ_pos : 0 < θ := inv_pos.2 hpos
    have hθ_lt : θ < 1 := inv_lt_one_of_one_lt₀ hdist
    set y : H := (1 - θ) • w + θ • x
    have hy_sub : y - w = θ • (x - w) := by simp only [y, sub_smul, one_smul, smul_sub]; abel
    have hy_norm : ‖y‖ ≤ R₀ + 1 := by
      have h1 : ‖y - w‖ = 1 := by
        rw [hy_sub, norm_smul, Real.norm_of_nonneg hθ_pos.le, inv_mul_cancel₀ hpos.ne']
      calc ‖y‖ = ‖w + (y - w)‖ := by abel_nf
        _ ≤ ‖w‖ + ‖y - w‖ := norm_add_le _ _
        _ ≤ R₀ + 1 := by linarith
    have hconv := TauCeti.convexOn_toReal (hφ.convex_epigraph t ht) (hφ.ne_bot t ht)
    have hy_dom : φ t y ≠ ⊤ := hconv.1 hw_top hx (by linarith) hθ_pos.le (by ring)
    have hy_conv : (φ t y).toReal ≤ (1 - θ) * (φ t w).toReal + θ * (φ t x).toReal := by
      simpa only [smul_eq_mul] using hconv.2 hw_top hx (by linarith) hθ_pos.le (by ring)
    have hy_lb : -K ≤ (φ t y).toReal := by
      linarith [(hreg t ht y ⟨hy_dom, by rwa [Metric.mem_closedBall, dist_zero_right]⟩).1]
    have hmul : -K * ‖x - w‖ ≤ (‖x - w‖ - 1) * (φ t w).toReal + (φ t x).toReal := by
      have h1 := mul_le_mul_of_nonneg_right (hy_lb.trans hy_conv) hpos.le
      have hθn : θ * ‖x - w‖ = 1 := inv_mul_cancel₀ hpos.ne'
      have h2 : ((1 - θ) * (φ t w).toReal + θ * (φ t x).toReal) * ‖x - w‖ =
          (‖x - w‖ - 1) * (φ t w).toReal + (φ t x).toReal := by
        linear_combination (-(φ t w).toReal + (φ t x).toReal) * hθn
      linarith
    have hxw_le : ‖x - w‖ ≤ ‖x‖ + R₀ := (norm_sub_le x w).trans (by linarith)
    nlinarith [norm_nonneg x]

/-- **Uniform Moreau–Yosida bounds for `0 < τ ≤ 1`.** For every Yotsutani potential family, the
Moreau envelope satisfies uniform affine-lower and quadratic-upper bounds, and the proximal map
satisfies a uniform linear growth bound `‖proximalMap (φ t) τ x‖ ≤ C₃ * (‖x‖ + 1)` across all
`t ∈ [0, T] \ Z`, `0 < τ ≤ 1`, and `x ∈ H`. -/
theorem IsYotsutaniPotentialFamily.exists_uniform_moreau_bounds
    (hφ : IsYotsutaniPotentialFamily T Z α φ) :
    ∃ C₁ C₂ C₃ M₀ R₀ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ R₀ ∧
      ∀ t ∈ Icc 0 T \ Z, ∀ τ : ℝ≥0, 0 < τ → τ ≤ 1 → ∀ x : H,
        -C₁ * ‖x‖ - C₂ ≤ moreauEnvelope (φ t) τ x ∧
        moreauEnvelope (φ t) τ x ≤ M₀ + (‖x‖ + R₀) ^ 2 / (2 * (τ : ℝ)) ∧
        ‖proximalMap (φ t) τ x‖ ≤ C₃ * (‖x‖ + 1) := by
  obtain ⟨R₀, M₀, hR₀, href⟩ := IsYotsutaniPotentialFamily.exists_reference_curve hφ
  obtain ⟨c₁, c₂, hc₁, hc₂, haff⟩ := IsYotsutaniPotentialFamily.exists_uniform_affine_lower_bound hφ
  set M' : ℝ := max (M₀ + c₂) 0
  have hM' : 0 ≤ M' := le_max_right _ _
  set B : ℝ := R₀ + c₁ + M' + 1
  have hB : 0 ≤ B := by positivity
  refine ⟨c₁, c₂ + c₁ ^ 2 / 2, 2 + B + c₁, M₀, R₀, hc₁, by positivity, by positivity, hR₀,
    fun t ht τ hτ hτ1 x ↦ ?_⟩
  have hprop := IsYotsutaniPotentialFamily.isProper hφ ht
  have hconv := hφ.convex_epigraph t ht
  have hlsc := hφ.lsc t ht
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := hτ
  have hτ_le : (τ : ℝ) ≤ 1 := hτ1
  set p : H := proximalMap (φ t) τ x
  have hme_eq := TauCeti.moreauEnvelope_eq_toReal_add_div hprop hconv hlsc hτ x
  have hp_lb := haff t ht p (TauCeti.apply_proximalMap_ne_top hprop hconv hlsc hτ x)
  have hp_norm_le : ‖p‖ ≤ ‖x‖ + ‖x - p‖ := by
    calc ‖p‖ = ‖x - (x - p)‖ := by abel_nf
      _ ≤ ‖x‖ + ‖x - p‖ := norm_sub_le _ _
  have hupper : moreauEnvelope (φ t) τ x ≤ M₀ + (‖x‖ + R₀) ^ 2 / (2 * (τ : ℝ)) := by
    obtain ⟨w, hw_top, hw_norm, hw_val⟩ := href t ht
    have hle := TauCeti.moreauEnvelope_le_toReal_add_div hprop hconv hlsc hτ x hw_top
    have hxw : ‖x - w‖ ^ 2 ≤ (‖x‖ + R₀) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le x w).trans (by linarith)) 2
    have hdiv := div_le_div_of_nonneg_right hxw (show (0 : ℝ) ≤ 2 * (τ : ℝ) by positivity)
    linarith
  have hlower : -c₁ * ‖x‖ - (c₂ + c₁ ^ 2 / 2) ≤ moreauEnvelope (φ t) τ x := by
    have hquad : ‖x - p‖ ^ 2 / 2 ≤ ‖x - p‖ ^ 2 / (2 * (τ : ℝ)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    nlinarith [sq_nonneg (‖x - p‖ - c₁)]
  have hp_bound : ‖p‖ ≤ (2 + B + c₁) * (‖x‖ + 1) := by
    have hcomb : -c₁ * ‖p‖ - c₂ + ‖x - p‖ ^ 2 / (2 * (τ : ℝ)) ≤
        M₀ + (‖x‖ + R₀) ^ 2 / (2 * (τ : ℝ)) := by linarith
    have hmul : ‖x - p‖ ^ 2 ≤ 2 * (τ : ℝ) * (M₀ + c₂ + c₁ * ‖p‖) + (‖x‖ + R₀) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hcomb (show (0 : ℝ) ≤ 2 * (τ : ℝ) by positivity)
      have h2 : 2 * (τ : ℝ) ≠ 0 := by positivity
      field_simp [h2] at h1
      linarith
    have htau_drop : 2 * (τ : ℝ) * (M₀ + c₂ + c₁ * ‖p‖) ≤ 2 * (M' + c₁ * ‖p‖) := by
      have h0 : 0 ≤ M' + c₁ * ‖p‖ := by positivity
      have h1 : M₀ + c₂ + c₁ * ‖p‖ ≤ M' + c₁ * ‖p‖ := by linarith [le_max_left (M₀ + c₂) 0]
      nlinarith
    have hsq : (‖x - p‖ - c₁) ^ 2 ≤ (‖x‖ + B) ^ 2 := by
      have hdiff : (‖x‖ + B) ^ 2 - (c₁ ^ 2 + 2 * M' + 2 * c₁ * ‖x‖ + (‖x‖ + R₀) ^ 2) =
          2 * (M' + 1) * ‖x‖ +
            (2 * R₀ * c₁ + 2 * R₀ * M' + 2 * R₀ + 2 * c₁ * M' + 2 * c₁ + M' ^ 2 + 1) := by
        simp only [B]; ring
      have hnn : 0 ≤ (‖x‖ + B) ^ 2 - (c₁ ^ 2 + 2 * M' + 2 * c₁ * ‖x‖ + (‖x‖ + R₀) ^ 2) := by
        rw [hdiff]; positivity
      nlinarith
    have hxp : ‖x - p‖ - c₁ ≤ ‖x‖ + B := by
      nlinarith [norm_nonneg x, sq_nonneg (‖x - p‖ - c₁)]
    nlinarith [norm_nonneg x]
  exact ⟨hlower, hupper, hp_bound⟩

end UniformBounds

/-! ### Forward-in-time Moreau–Yosida increment inequalities -/

section TimeIncrements

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ} {Z : Set ℝ} {α : ℝ} {φ : ℝ → H → EReal}

/-- Nonnegativity and domination of `(φ s (proximalMap (φ s) τ x)).toReal + K` by
`moreauEnvelope (φ s) τ x + K` whenever `‖proximalMap (φ s) τ x‖ ≤ r`. -/
theorem moreauEnvelope_add_nonneg_of_norm_proximalMap_le
    (hφ : IsYotsutaniPotentialFamily T Z α φ) {r K : ℝ} {g_r h_r : ℝ → ℝ}
    (hreg : ∀ t ∈ Icc 0 T \ Z,
      ∀ w ∈ {x : H | φ t x ≠ ⊤} ∩ Metric.closedBall (0 : H) r,
        0 ≤ (φ t w).toReal + K ∧
        ∀ s ∈ Icc t T \ Z, ∃ w' : H, φ s w' ≠ ⊤ ∧
          ‖w' - w‖ ≤ |g_r s - g_r t| * ((φ t w).toReal + K) ^ α ∧
          (φ s w').toReal ≤ (φ t w).toReal + |h_r s - h_r t| * ((φ t w).toReal + K))
    {τ : ℝ≥0} (hτ : 0 < τ) {s : ℝ} (hs : s ∈ Icc 0 T \ Z) {x : H}
    (hp : ‖proximalMap (φ s) τ x‖ ≤ r) :
    0 ≤ (φ s (proximalMap (φ s) τ x)).toReal + K ∧
      (φ s (proximalMap (φ s) τ x)).toReal + K ≤ moreauEnvelope (φ s) τ x + K ∧
      0 ≤ moreauEnvelope (φ s) τ x + K := by
  have hp_mem : proximalMap (φ s) τ x ∈
      {z : H | φ s z ≠ ⊤} ∩ Metric.closedBall (0 : H) r :=
    ⟨TauCeti.apply_proximalMap_ne_top (IsYotsutaniPotentialFamily.isProper hφ hs)
      (hφ.convex_epigraph s hs) (hφ.lsc s hs)
      hτ x, by rwa [Metric.mem_closedBall, dist_zero_right]⟩
  have hnn : 0 ≤ (φ s (proximalMap (φ s) τ x)).toReal + K := (hreg s hs _ hp_mem).1
  have hme := TauCeti.moreauEnvelope_eq_toReal_add_div (IsYotsutaniPotentialFamily.isProper hφ hs)
    (hφ.convex_epigraph s hs)
    (hφ.lsc s hs) hτ x
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := hτ
  have hdiv : 0 ≤ ‖x - proximalMap (φ s) τ x‖ ^ 2 / (2 * (τ : ℝ)) := by positivity
  exact ⟨hnn, by linarith, by linarith⟩

/-- **Forward-in-time proximal increment estimate.** For `s ≤ t` in `[0, T] \ Z` with
`‖proximalMap (φ s) τ x‖ ≤ r`, there exists a perturbed point `w'` close to `proximalMap (φ s) τ x`
whose squared distance to `proximalMap (φ t) τ x` is controlled by the Moreau envelope drop plus
Yotsutani `g_r` and `h_r` increments. -/
theorem norm_proximalMap_sub_sq_div_le_of_regularity
    (hφ : IsYotsutaniPotentialFamily T Z α φ) {r K : ℝ} {g_r h_r : ℝ → ℝ}
    (hreg : ∀ t ∈ Icc 0 T \ Z,
      ∀ w ∈ {x : H | φ t x ≠ ⊤} ∩ Metric.closedBall (0 : H) r,
        0 ≤ (φ t w).toReal + K ∧
        ∀ s ∈ Icc t T \ Z, ∃ w' : H, φ s w' ≠ ⊤ ∧
          ‖w' - w‖ ≤ |g_r s - g_r t| * ((φ t w).toReal + K) ^ α ∧
          (φ s w').toReal ≤ (φ t w).toReal + |h_r s - h_r t| * ((φ t w).toReal + K))
    {τ : ℝ≥0} (hτ : 0 < τ) {s t : ℝ} (hs : s ∈ Icc 0 T \ Z) (ht : t ∈ Icc 0 T \ Z)
    (hst : s ≤ t) {x : H} (hp : ‖proximalMap (φ s) τ x‖ ≤ r) :
    let p := proximalMap (φ s) τ x
    let A := (τ : ℝ)⁻¹ • (x - p)
    let Φ := moreauEnvelope (φ s) τ x + K
    ∃ w' : H, ‖w' - p‖ ≤ |g_r t - g_r s| * Φ ^ α ∧
      ‖w' - proximalMap (φ t) τ x‖ ^ 2 / (2 * (τ : ℝ)) ≤
        (moreauEnvelope (φ s) τ x - moreauEnvelope (φ t) τ x) +
        ‖A‖ * |g_r t - g_r s| * Φ ^ α +
        (|g_r t - g_r s| ^ 2 / (2 * (τ : ℝ))) * Φ ^ (2 * α) +
        |h_r t - h_r s| * Φ := by
  intro p A Φ
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := hτ
  have hp_mem : p ∈ {z : H | φ s z ≠ ⊤} ∩ Metric.closedBall (0 : H) r :=
    ⟨TauCeti.apply_proximalMap_ne_top (IsYotsutaniPotentialFamily.isProper hφ hs)
      (hφ.convex_epigraph s hs) (hφ.lsc s hs)
      hτ x, by rwa [Metric.mem_closedBall, dist_zero_right]⟩
  obtain ⟨hnn, hle_Φ, hΦ_nn⟩ :=
    moreauEnvelope_add_nonneg_of_norm_proximalMap_le hφ hreg hτ hs hp
  obtain ⟨w', hw'_top, hw'_dist, hw'_val⟩ := (hreg s hs p hp_mem).2 t ⟨⟨hst, ht.1.2⟩, ht.2⟩
  have hw'_dist_Φ : ‖w' - p‖ ≤ |g_r t - g_r s| * Φ ^ α :=
    hw'_dist.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnn hle_Φ hφ.alpha_mem.1)
      (abs_nonneg _))
  refine ⟨w', hw'_dist_Φ, ?_⟩
  have hme_s := TauCeti.moreauEnvelope_eq_toReal_add_div (IsYotsutaniPotentialFamily.isProper hφ hs)
    (hφ.convex_epigraph s hs) (hφ.lsc s hs) hτ x
  have hme_t := TauCeti.moreauEnvelope_add_div_le_toReal_add_div
    (IsYotsutaniPotentialFamily.isProper hφ ht)
    (hφ.convex_epigraph t ht) (hφ.lsc t ht) hτ x hw'_top
  have hnorm_id : ‖x - w'‖ ^ 2 - ‖x - p‖ ^ 2 = -2 * ⟪x - p, w' - p⟫_ℝ + ‖w' - p‖ ^ 2 := by
    have hsub : x - w' = (x - p) - (w' - p) := by abel
    rw [hsub, norm_sub_sq_real]; ring
  have hinner_le : -⟪x - p, w' - p⟫_ℝ / (τ : ℝ) ≤ ‖A‖ * ‖w' - p‖ := by
    have h1 : -⟪x - p, w' - p⟫_ℝ / (τ : ℝ) = ⟪A, -(w' - p)⟫_ℝ := by
      simp only [A, inner_smul_left, inner_neg_right, RCLike.conj_to_real]; ring
    rw [h1]
    simpa only [norm_neg] using real_inner_le_norm A (-(w' - p))
  have hquad_diff : ‖x - w'‖ ^ 2 / (2 * (τ : ℝ)) - ‖x - p‖ ^ 2 / (2 * (τ : ℝ)) ≤
      ‖A‖ * ‖w' - p‖ + ‖w' - p‖ ^ 2 / (2 * (τ : ℝ)) := by
    have hdiv_eq : ‖x - w'‖ ^ 2 / (2 * (τ : ℝ)) - ‖x - p‖ ^ 2 / (2 * (τ : ℝ)) =
        -⟪x - p, w' - p⟫_ℝ / (τ : ℝ) + ‖w' - p‖ ^ 2 / (2 * (τ : ℝ)) := by
      rw [← sub_div, hnorm_id]
      have hτ0 : (τ : ℝ) ≠ 0 := hτ_pos.ne'
      field_simp [hτ0]
    linarith
  have hsq_le : ‖w' - p‖ ^ 2 ≤ |g_r t - g_r s| ^ 2 * Φ ^ (2 * α) := by
    calc ‖w' - p‖ ^ 2 ≤ (|g_r t - g_r s| * Φ ^ α) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hw'_dist_Φ 2
      _ = |g_r t - g_r s| ^ 2 * (Φ ^ α) ^ 2 := mul_pow _ _ 2
      _ = |g_r t - g_r s| ^ 2 * Φ ^ (2 * α) := by
          rw [← Real.rpow_two (Φ ^ α), ← Real.rpow_mul hΦ_nn, mul_comm α 2]
  have hterm1 : ‖A‖ * ‖w' - p‖ ≤ ‖A‖ * |g_r t - g_r s| * Φ ^ α := by
    linarith [mul_le_mul_of_nonneg_left hw'_dist_Φ (norm_nonneg A)]
  have hterm2 : ‖w' - p‖ ^ 2 / (2 * (τ : ℝ)) ≤
      (|g_r t - g_r s| ^ 2 / (2 * (τ : ℝ))) * Φ ^ (2 * α) := by
    have h1 := div_le_div_of_nonneg_right hsq_le (show (0 : ℝ) ≤ 2 * (τ : ℝ) by positivity)
    linarith [mul_div_right_comm (|g_r t - g_r s| ^ 2) (Φ ^ (2 * α)) (2 * (τ : ℝ))]
  have hterm3 : (φ t w').toReal - (φ s p).toReal ≤ |h_r t - h_r s| * Φ := by
    linarith [mul_le_mul_of_nonneg_left hle_Φ (abs_nonneg (h_r t - h_r s))]
  linarith

/-- **Forward-in-time Moreau envelope increment estimate.** Under Yotsutani regularity, the upward
increment `moreauEnvelope (φ t) τ x - moreauEnvelope (φ s) τ x` for `s ≤ t` is controlled by
`|g_r t - g_r s|` and `|h_r t - h_r s|`. -/
theorem moreauEnvelope_sub_le_of_regularity
    (hφ : IsYotsutaniPotentialFamily T Z α φ) {r K : ℝ} {g_r h_r : ℝ → ℝ}
    (hreg : ∀ t ∈ Icc 0 T \ Z,
      ∀ w ∈ {x : H | φ t x ≠ ⊤} ∩ Metric.closedBall (0 : H) r,
        0 ≤ (φ t w).toReal + K ∧
        ∀ s ∈ Icc t T \ Z, ∃ w' : H, φ s w' ≠ ⊤ ∧
          ‖w' - w‖ ≤ |g_r s - g_r t| * ((φ t w).toReal + K) ^ α ∧
          (φ s w').toReal ≤ (φ t w).toReal + |h_r s - h_r t| * ((φ t w).toReal + K))
    {τ : ℝ≥0} (hτ : 0 < τ) {s t : ℝ} (hs : s ∈ Icc 0 T \ Z) (ht : t ∈ Icc 0 T \ Z)
    (hst : s ≤ t) {x : H} (hp : ‖proximalMap (φ s) τ x‖ ≤ r) :
    let p := proximalMap (φ s) τ x
    let A := (τ : ℝ)⁻¹ • (x - p)
    let Φ := moreauEnvelope (φ s) τ x + K
    moreauEnvelope (φ t) τ x - moreauEnvelope (φ s) τ x ≤
      ‖A‖ * |g_r t - g_r s| * Φ ^ α +
      (|g_r t - g_r s| ^ 2 / (2 * (τ : ℝ))) * Φ ^ (2 * α) +
      |h_r t - h_r s| * Φ := by
  intro p A Φ
  obtain ⟨w', _, hle⟩ :=
    norm_proximalMap_sub_sq_div_le_of_regularity hφ hreg hτ hs ht hst hp
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := hτ
  have hnn : 0 ≤ ‖w' - proximalMap (φ t) τ x‖ ^ 2 / (2 * (τ : ℝ)) := by positivity
  linarith

end TimeIncrements

/-! ### Co-countable continuity in time -/

section Continuity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ} {Z : Set ℝ} {α : ℝ} {φ : ℝ → H → EReal}

private lemma exists_fixed_variation_step_bound
    (hφ : IsYotsutaniPotentialFamily T Z α φ) {τ : ℝ≥0} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (x : H) :
    ∃ (g_r h_r : ℝ → ℝ) (L_g M_Φ : ℝ),
      BoundedVariationOn g_r (Icc 0 T) ∧ BoundedVariationOn h_r (Icc 0 T) ∧
      0 ≤ L_g ∧ 0 ≤ M_Φ ∧
      ∀ s ∈ Icc 0 T \ Z, ∀ t ∈ Icc 0 T \ Z, s ≤ t →
        ∃ w' : H, ‖w' - proximalMap (φ s) τ x‖ ≤
          (variationOnZero g_r t - variationOnZero g_r s) * M_Φ ^ α ∧
        ‖w' - proximalMap (φ t) τ x‖ ^ 2 / (2 * (τ : ℝ)) ≤
          (moreauEnvelope (φ s) τ x - moreauEnvelope (φ t) τ x) +
          L_g * (variationOnZero g_r t - variationOnZero g_r s) +
          M_Φ * (variationOnZero h_r t - variationOnZero h_r s) := by
  obtain ⟨_, _, C₃, M₀, R₀, _, _, hC₃, hR₀, hbdd⟩ :=
    IsYotsutaniPotentialFamily.exists_uniform_moreau_bounds hφ
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := hτ
  set r : ℝ := C₃ * (‖x‖ + 1) + 1
  obtain ⟨K, _, g_r, h_r, hg_ac, _, hh_bv, hreg⟩ := hφ.regularity r (by positivity)
  have hg_bv : BoundedVariationOn g_r (Icc 0 T) := by
    simpa only [uIcc_of_le hφ.T_pos.le] using hg_ac.boundedVariationOn
  set C_A : ℝ := (τ : ℝ)⁻¹ * (‖x‖ + r)
  set M_Φ : ℝ := max (M₀ + (‖x‖ + R₀) ^ 2 / (2 * (τ : ℝ)) + K) 0
  set V_g : ℝ := variationOnZero g_r T
  set L_g : ℝ := C_A * M_Φ ^ α + (V_g / (2 * (τ : ℝ))) * M_Φ ^ (2 * α)
  have hCA : 0 ≤ C_A := by positivity
  have hMΦ : 0 ≤ M_Φ := le_max_right _ _
  have hVg : 0 ≤ V_g := variationOnZero_nonneg g_r T
  have hLg : 0 ≤ L_g :=
    add_nonneg (mul_nonneg hCA (Real.rpow_nonneg hMΦ α))
      (mul_nonneg (div_nonneg hVg (by positivity)) (Real.rpow_nonneg hMΦ (2 * α)))
  refine ⟨g_r, h_r, L_g, M_Φ, hg_bv, hh_bv, hLg, hMΦ, fun s hs t ht hst ↦ ?_⟩
  have hp_le : ‖proximalMap (φ s) τ x‖ ≤ r := by linarith [(hbdd s hs τ hτ hτ1 x).2.2]
  have hA_le : ‖(τ : ℝ)⁻¹ • (x - proximalMap (φ s) τ x)‖ ≤ C_A := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hτ_pos.le)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) (inv_nonneg.2 hτ_pos.le)
  have hΦ_nn : 0 ≤ moreauEnvelope (φ s) τ x + K :=
    (moreauEnvelope_add_nonneg_of_norm_proximalMap_le hφ hreg hτ hs hp_le).2.2
  have hΦ_le : moreauEnvelope (φ s) τ x + K ≤ M_Φ :=
    (by linarith [(hbdd s hs τ hτ hτ1 x).2.1] : moreauEnvelope (φ s) τ x + K ≤
      M₀ + (‖x‖ + R₀) ^ 2 / (2 * (τ : ℝ)) + K).trans (le_max_left _ _)
  obtain ⟨w', hw'_d, hw'_q⟩ :=
    norm_proximalMap_sub_sq_div_le_of_regularity hφ hreg hτ hs ht hst hp_le
  have hdg := abs_sub_le_variationOnZero_sub hg_bv hs.1.1 hst ht.1.2
  have hdh := abs_sub_le_variationOnZero_sub hh_bv hs.1.1 hst ht.1.2
  have hdg_nn : 0 ≤ variationOnZero g_r t - variationOnZero g_r s :=
    (abs_nonneg _).trans hdg
  have hdg_le_Vg : |g_r t - g_r s| ≤ V_g := by
    have hvt := monotoneOn_variationOnZero hg_bv ht.1 ⟨hφ.T_pos.le, le_rfl⟩ ht.1.2
    linarith [variationOnZero_nonneg g_r s]
  have hdg_sq : |g_r t - g_r s| ^ 2 ≤ V_g * (variationOnZero g_r t - variationOnZero g_r s) := by
    rw [sq]; exact mul_le_mul hdg_le_Vg hdg (abs_nonneg _) hVg
  have hr1 := Real.rpow_le_rpow hΦ_nn hΦ_le hφ.alpha_mem.1
  have hr2 := Real.rpow_le_rpow hΦ_nn hΦ_le (by linarith [hφ.alpha_mem.1] : 0 ≤ 2 * α)
  have ht1 : ‖(τ : ℝ)⁻¹ • (x - proximalMap (φ s) τ x)‖ * |g_r t - g_r s| *
      (moreauEnvelope (φ s) τ x + K) ^ α ≤
      C_A * M_Φ ^ α * (variationOnZero g_r t - variationOnZero g_r s) := by
    have h1 := mul_le_mul (mul_le_mul hA_le hdg (abs_nonneg _) hCA) hr1
      (Real.rpow_nonneg hΦ_nn α) (mul_nonneg hCA hdg_nn)
    linarith
  have ht2 : (|g_r t - g_r s| ^ 2 / (2 * (τ : ℝ))) * (moreauEnvelope (φ s) τ x + K) ^ (2 * α) ≤
      (V_g / (2 * (τ : ℝ))) * M_Φ ^ (2 * α) * (variationOnZero g_r t - variationOnZero g_r s) := by
    have hdiv : |g_r t - g_r s| ^ 2 / (2 * (τ : ℝ)) ≤
        (V_g / (2 * (τ : ℝ))) * (variationOnZero g_r t - variationOnZero g_r s) := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hdg_sq (by positivity)
    have h1 := mul_le_mul hdiv hr2 (Real.rpow_nonneg hΦ_nn _)
      (mul_nonneg (div_nonneg hVg (by positivity)) hdg_nn)
    linarith
  have ht3 : |h_r t - h_r s| * (moreauEnvelope (φ s) τ x + K) ≤
      M_Φ * (variationOnZero h_r t - variationOnZero h_r s) := by
    have h1 := mul_le_mul hdh hΦ_le hΦ_nn ((abs_nonneg _).trans hdh)
    linarith
  refine ⟨w', hw'_d.trans (mul_le_mul hdg hr1 (Real.rpow_nonneg hΦ_nn α) hdg_nn), ?_⟩
  have hLg_eq : L_g * (variationOnZero g_r t - variationOnZero g_r s) =
      C_A * M_Φ ^ α * (variationOnZero g_r t - variationOnZero g_r s) +
      (V_g / (2 * (τ : ℝ))) * M_Φ ^ (2 * α) * (variationOnZero g_r t - variationOnZero g_r s) := by
    simp only [L_g]; ring
  linarith

/-- **Co-countable time continuity at a fixed point.** For fixed `0 < τ ≤ 1` and `x : H` (with no
separability hypothesis on `H`), there is a countable set `D ⊆ ℝ` outside which both
`s ↦ moreauEnvelope (φ s) τ x` and `s ↦ proximalMap (φ s) τ x` are continuous within `[0, T] \ Z`.
-/
theorem IsYotsutaniPotentialFamily.exists_countable_continuousWithinAt_moreau_fixed
    (hφ : IsYotsutaniPotentialFamily T Z α φ) {τ : ℝ≥0} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (x : H) :
    ∃ D : Set ℝ, D.Countable ∧ ∀ t ∈ Icc 0 T \ (Z ∪ D),
      ContinuousWithinAt (fun s ↦ moreauEnvelope (φ s) τ x) (Icc 0 T \ Z) t ∧
      ContinuousWithinAt (fun s ↦ proximalMap (φ s) τ x) (Icc 0 T \ Z) t := by
  obtain ⟨g_r, h_r, L_g, M_Φ, hg_bv, hh_bv, _, _, hstep_bound⟩ :=
    exists_fixed_variation_step_bound hφ hτ hτ1 x
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := hτ
  set ψ : ℝ → ℝ := fun s ↦
    moreauEnvelope (φ s) τ x - L_g * variationOnZero g_r s - M_Φ * variationOnZero h_r s
  have hψ_anti : AntitoneOn ψ (Icc 0 T \ Z) := by
    intro s hs t ht hst
    obtain ⟨w', _, hq⟩ := hstep_bound s hs t ht hst
    have hnn : 0 ≤ ‖w' - proximalMap (φ t) τ x‖ ^ 2 / (2 * (τ : ℝ)) := by positivity
    simp only [ψ]; linarith
  set D₁ : Set ℝ := {t ∈ Icc 0 T \ Z | ¬ ContinuousWithinAt ψ (Icc 0 T \ Z) t}
  set D₂ : Set ℝ := {t ∈ Icc 0 T | ¬ ContinuousWithinAt (variationOnZero g_r) (Icc 0 T) t}
  set D₃ : Set ℝ := {t ∈ Icc 0 T | ¬ ContinuousWithinAt (variationOnZero h_r) (Icc 0 T) t}
  refine ⟨D₁ ∪ D₂ ∪ D₃,
    ((hψ_anti.countable_not_continuousWithinAt.union
      (monotoneOn_variationOnZero hg_bv).countable_not_continuousWithinAt).union
      (monotoneOn_variationOnZero hh_bv).countable_not_continuousWithinAt),
    fun t ht ↦ ?_⟩
  have ht_sdiff : t ∈ Icc 0 T \ Z := ⟨ht.1, fun hz ↦ ht.2 (Or.inl hz)⟩
  have hψ_cont : ContinuousWithinAt ψ (Icc 0 T \ Z) t :=
    by_contra fun hnc ↦ ht.2 (Or.inr (Or.inl (Or.inl ⟨ht_sdiff, hnc⟩)))
  have hVg_cont : ContinuousWithinAt (variationOnZero g_r) (Icc 0 T \ Z) t :=
    (by_contra fun hnc ↦ ht.2 (Or.inr (Or.inl (Or.inr ⟨ht.1, hnc⟩))) :
      ContinuousWithinAt (variationOnZero g_r) (Icc 0 T) t).mono sdiff_subset
  have hVh_cont : ContinuousWithinAt (variationOnZero h_r) (Icc 0 T \ Z) t :=
    (by_contra fun hnc ↦ ht.2 (Or.inr (Or.inr ⟨ht.1, hnc⟩)) :
      ContinuousWithinAt (variationOnZero h_r) (Icc 0 T) t).mono sdiff_subset
  have hme_cont : ContinuousWithinAt (fun s ↦ moreauEnvelope (φ s) τ x) (Icc 0 T \ Z) t := by
    have heq : (fun s ↦ moreauEnvelope (φ s) τ x) =
        fun s ↦ ψ s + L_g * variationOnZero g_r s + M_Φ * variationOnZero h_r s := by
      ext s; simp only [ψ]; ring
    rw [heq]
    exact (hψ_cont.add (continuousWithinAt_const.mul hVg_cont)).add
      (continuousWithinAt_const.mul hVh_cont)
  refine ⟨hme_cont, ?_⟩
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  set E : ℝ → ℝ := fun s ↦
    |moreauEnvelope (φ s) τ x - moreauEnvelope (φ t) τ x| +
    L_g * |variationOnZero g_r s - variationOnZero g_r t| +
    M_Φ * |variationOnZero h_r s - variationOnZero h_r t|
  set δ : ℝ → ℝ := fun s ↦ |variationOnZero g_r s - variationOnZero g_r t| * M_Φ ^ α
  have h1 : Tendsto (fun s ↦ |moreauEnvelope (φ s) τ x - moreauEnvelope (φ t) τ x|)
      (𝓝[Icc 0 T \ Z] t) (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.1 hme_cont.tendsto
  have h2 : Tendsto (fun s ↦ |variationOnZero g_r s - variationOnZero g_r t|)
      (𝓝[Icc 0 T \ Z] t) (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.1 hVg_cont.tendsto
  have h3 : Tendsto (fun s ↦ |variationOnZero h_r s - variationOnZero h_r t|)
      (𝓝[Icc 0 T \ Z] t) (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.1 hVh_cont.tendsto
  have hE_tendsto : Tendsto E (𝓝[Icc 0 T \ Z] t) (𝓝 0) := by
    simpa only [E, mul_zero, add_zero] using (h1.add (h2.const_mul L_g)).add (h3.const_mul M_Φ)
  have hδ_tendsto : Tendsto δ (𝓝[Icc 0 T \ Z] t) (𝓝 0) := by
    simpa only [δ, zero_mul] using h2.mul_const (M_Φ ^ α)
  have hrhs_tendsto : Tendsto (fun s ↦ Real.sqrt (2 * (τ : ℝ) * E s) + δ s)
      (𝓝[Icc 0 T \ Z] t) (𝓝 0) := by
    have hmul : Tendsto (fun s ↦ 2 * (τ : ℝ) * E s) (𝓝[Icc 0 T \ Z] t) (𝓝 0) := by
      simpa only [mul_zero] using hE_tendsto.const_mul (2 * (τ : ℝ))
    have hsq := (Real.continuous_sqrt.tendsto 0).comp hmul
    simpa only [Function.comp_def, Real.sqrt_zero, add_zero] using hsq.add hδ_tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrhs_tendsto
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hnorm_le_sqrt : ∀ (u v : H) (c : ℝ),
      ‖u - v‖ ^ 2 / (2 * (τ : ℝ)) ≤ c → ‖u - v‖ ≤ Real.sqrt (2 * (τ : ℝ) * c) := fun u v c h ↦ by
    have hsq : ‖u - v‖ ^ 2 ≤ 2 * (τ : ℝ) * c := by
      have h1 := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 2 * (τ : ℝ) by positivity)
      have h2 : 2 * (τ : ℝ) ≠ 0 := by positivity
      field_simp [h2] at h1
      linarith
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  rcases le_total t s with hts | hst
  · obtain ⟨w', hw'_d, hw'_q⟩ := hstep_bound t ht_sdiff s hs hts
    have hvg := abs_of_nonneg (sub_nonneg.2 (monotoneOn_variationOnZero hg_bv ht.1 hs.1 hts))
    have hvh := abs_of_nonneg (sub_nonneg.2 (monotoneOn_variationOnZero hh_bv ht.1 hs.1 hts))
    have hqE : ‖w' - proximalMap (φ s) τ x‖ ^ 2 / (2 * (τ : ℝ)) ≤ E s := by
      have hm : moreauEnvelope (φ t) τ x - moreauEnvelope (φ s) τ x ≤
          |moreauEnvelope (φ s) τ x - moreauEnvelope (φ t) τ x| := by
        rw [abs_sub_comm]; exact le_abs_self _
      simp only [E, hvg, hvh]; linarith
    have hws : ‖proximalMap (φ s) τ x - w'‖ ≤ Real.sqrt (2 * (τ : ℝ) * E s) := by
      rw [norm_sub_rev]; exact hnorm_le_sqrt _ _ _ hqE
    have hwt : ‖w' - proximalMap (φ t) τ x‖ ≤ δ s := by simpa only [δ, hvg] using hw'_d
    calc ‖proximalMap (φ s) τ x - proximalMap (φ t) τ x‖
        = ‖(proximalMap (φ s) τ x - w') + (w' - proximalMap (φ t) τ x)‖ := by abel_nf
      _ ≤ ‖proximalMap (φ s) τ x - w'‖ + ‖w' - proximalMap (φ t) τ x‖ := norm_add_le _ _
      _ ≤ Real.sqrt (2 * (τ : ℝ) * E s) + δ s := add_le_add hws hwt
  · obtain ⟨w', hw'_d, hw'_q⟩ := hstep_bound s hs t ht_sdiff hst
    have hvg : variationOnZero g_r t - variationOnZero g_r s =
        |variationOnZero g_r s - variationOnZero g_r t| := by
      rw [abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 (monotoneOn_variationOnZero hg_bv hs.1 ht.1 hst))]
    have hvh : variationOnZero h_r t - variationOnZero h_r s =
        |variationOnZero h_r s - variationOnZero h_r t| := by
      rw [abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 (monotoneOn_variationOnZero hh_bv hs.1 ht.1 hst))]
    have hqE : ‖w' - proximalMap (φ t) τ x‖ ^ 2 / (2 * (τ : ℝ)) ≤ E s := by
      have hm := le_abs_self (moreauEnvelope (φ s) τ x - moreauEnvelope (φ t) τ x)
      simp only [E, ← hvg, ← hvh]; linarith
    have hwt := hnorm_le_sqrt _ _ _ hqE
    have hws : ‖proximalMap (φ s) τ x - w'‖ ≤ δ s := by
      rw [norm_sub_rev]; simpa only [δ, hvg] using hw'_d
    calc ‖proximalMap (φ s) τ x - proximalMap (φ t) τ x‖
        = ‖(proximalMap (φ s) τ x - w') + (w' - proximalMap (φ t) τ x)‖ := by abel_nf
      _ ≤ ‖proximalMap (φ s) τ x - w'‖ + ‖w' - proximalMap (φ t) τ x‖ := norm_add_le _ _
      _ ≤ δ s + Real.sqrt (2 * (τ : ℝ) * E s) := add_le_add hws hwt
      _ = Real.sqrt (2 * (τ : ℝ) * E s) + δ s := add_comm _ _

private lemma abs_moreauEnvelope_sub_le_of_norm_le
    (hφ : IsYotsutaniPotentialFamily T Z α φ) {τ : ℝ≥0} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ L > 0, ∀ s ∈ Icc 0 T \ Z, ∀ x₁ x₂ : H, ‖x₁‖ ≤ R → ‖x₂‖ ≤ R →
      |moreauEnvelope (φ s) τ x₁ - moreauEnvelope (φ s) τ x₂| ≤ L * ‖x₁ - x₂‖ := by
  obtain ⟨_, _, C₃, _, _, _, _, hC₃, _, hbdd⟩ :=
    IsYotsutaniPotentialFamily.exists_uniform_moreau_bounds hφ
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := hτ
  set L : ℝ := (τ : ℝ)⁻¹ * (R + C₃ * (R + 1)) + R / (τ : ℝ) + 1
  refine ⟨L, by positivity, fun s hs x₁ x₂ hx₁ hx₂ ↦ ?_⟩
  have hhalf : ∀ a b : H, ‖a‖ ≤ R → ‖b‖ ≤ R →
      moreauEnvelope (φ s) τ b - moreauEnvelope (φ s) τ a ≤ L * ‖a - b‖ := fun a b ha hb ↦ by
    have hsub := TauCeti.moreauEnvelope_sub_le_div_norm_sq
      (IsYotsutaniPotentialFamily.isProper hφ hs)
      (hφ.convex_epigraph s hs) (hφ.lsc s hs) hτ a (b - a)
    rw [add_sub_cancel] at hsub
    have hgrad : ‖(τ : ℝ)⁻¹ • (a - proximalMap (φ s) τ a)‖ ≤
        (τ : ℝ)⁻¹ * (R + C₃ * (R + 1)) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hτ_pos.le)]
      have hp : ‖proximalMap (φ s) τ a‖ ≤ C₃ * (R + 1) :=
        (hbdd s hs τ hτ hτ1 a).2.2.trans (mul_le_mul_of_nonneg_left (by linarith) hC₃)
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith))
        (inv_nonneg.2 hτ_pos.le)
    have hinner : ⟪(τ : ℝ)⁻¹ • (a - proximalMap (φ s) τ a), b - a⟫_ℝ ≤
        (τ : ℝ)⁻¹ * (R + C₃ * (R + 1)) * ‖a - b‖ := by
      calc ⟪(τ : ℝ)⁻¹ • (a - proximalMap (φ s) τ a), b - a⟫_ℝ
          ≤ ‖(τ : ℝ)⁻¹ • (a - proximalMap (φ s) τ a)‖ * ‖b - a‖ := real_inner_le_norm _ _
        _ = ‖(τ : ℝ)⁻¹ • (a - proximalMap (φ s) τ a)‖ * ‖a - b‖ := by rw [norm_sub_rev]
        _ ≤ (τ : ℝ)⁻¹ * (R + C₃ * (R + 1)) * ‖a - b‖ :=
            mul_le_mul_of_nonneg_right hgrad (norm_nonneg _)
    have hsq : ‖b - a‖ ^ 2 / (2 * (τ : ℝ)) ≤ (R / (τ : ℝ)) * ‖a - b‖ := by
      have hab : ‖a - b‖ ≤ 2 * R := (norm_sub_le a b).trans (by linarith)
      rw [norm_sub_rev b a, sq]
      calc ‖a - b‖ * ‖a - b‖ / (2 * (τ : ℝ))
          ≤ (2 * R) * ‖a - b‖ / (2 * (τ : ℝ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hab (norm_nonneg _))
              (by positivity)
        _ = (R / (τ : ℝ)) * ‖a - b‖ := by
            have hτ0 : (τ : ℝ) ≠ 0 := hτ_pos.ne'
            field_simp [hτ0]
    nlinarith [norm_nonneg (a - b)]
  rw [abs_sub_le_iff]
  exact ⟨by simpa only [norm_sub_rev x₂ x₁] using hhalf x₂ x₁ hx₂ hx₁, hhalf x₁ x₂ hx₁ hx₂⟩

/-- **Co-countable time continuity along a continuous curve.** For fixed `0 < τ ≤ 1` and
`u : ℝ → H` continuous on `[0, T]`, there exists a countable set `D ⊆ ℝ` outside which the Moreau
envelope, proximal map, and Yosida approximation evaluated along `u` are continuous within
`[0, T] \ Z`. -/
theorem IsYotsutaniPotentialFamily.exists_countable_continuousWithinAt_moreau_comp
    (hφ : IsYotsutaniPotentialFamily T Z α φ) {τ : ℝ≥0} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {u : ℝ → H} (hu : ContinuousOn u (Icc 0 T)) :
    ∃ D : Set ℝ, D.Countable ∧ ∀ t ∈ Icc 0 T \ (Z ∪ D),
      ContinuousWithinAt (fun s ↦ moreauEnvelope (φ s) τ (u s)) (Icc 0 T \ Z) t ∧
      ContinuousWithinAt (fun s ↦ proximalMap (φ s) τ (u s)) (Icc 0 T \ Z) t ∧
      ContinuousWithinAt (fun s ↦ (τ : ℝ)⁻¹ • (u s - proximalMap (φ s) τ (u s)))
        (Icc 0 T \ Z) t := by
  obtain ⟨R₀, hR₀_bdd⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  set R : ℝ := max R₀ 0 + 1
  have hu_le : ∀ s ∈ Icc 0 T, ‖u s‖ ≤ max R₀ 0 := fun s hs ↦
    (hR₀_bdd s hs).trans (le_max_left _ _)
  obtain ⟨L, hL_pos, hLip⟩ := abs_moreauEnvelope_sub_le_of_norm_le hφ hτ hτ1 (by positivity : 0 ≤ R)
  obtain ⟨S, hS_cnt, hS_dense⟩ := (isCompact_Icc.image_of_continuousOn hu).isSeparable
  choose D_pt hD_cnt hD_cont using fun y : H ↦
    IsYotsutaniPotentialFamily.exists_countable_continuousWithinAt_moreau_fixed hφ hτ hτ1 y
  refine ⟨⋃ y ∈ S, D_pt y, hS_cnt.biUnion fun y _ ↦ hD_cnt y, fun t ht ↦ ?_⟩
  have ht_sdiff : t ∈ Icc 0 T \ Z := ⟨ht.1, fun hz ↦ ht.2 (Or.inl hz)⟩
  have ht_pt : ∀ y ∈ S, t ∈ Icc 0 T \ (Z ∪ D_pt y) := fun y hy ↦
    ⟨ht.1, fun h ↦ h.elim (fun hz ↦ ht.2 (Or.inl hz))
      (fun hd ↦ ht.2 (Or.inr (mem_biUnion hy hd)))⟩
  have hu_t : ContinuousWithinAt u (Icc 0 T \ Z) t := (hu t ht.1).mono sdiff_subset
  have hprox_cont : ContinuousWithinAt (fun s ↦ proximalMap (φ s) τ (u s)) (Icc 0 T \ Z) t := by
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨y, hyS, hydist⟩ :=
      Metric.mem_closure_iff.1 (hS_dense ⟨t, ht.1, rfl⟩) (ε / 4) (by positivity)
    have hev_u := Metric.tendsto_nhds.1 hu_t.tendsto (ε / 4) (by positivity)
    have hev_p := Metric.tendsto_nhds.1 (hD_cont y t (ht_pt y hyS)).2.tendsto (ε / 4)
      (by positivity)
    filter_upwards [self_mem_nhdsWithin, hev_u, hev_p] with s hs hsu hsp
    have h1 : dist (proximalMap (φ s) τ (u s)) (proximalMap (φ s) τ y) ≤ dist (u s) y := by
      simpa only [NNReal.coe_one, one_mul] using
        (TauCeti.lipschitzWith_proximalMap (IsYotsutaniPotentialFamily.isProper hφ hs)
          (hφ.convex_epigraph s hs)
          (hφ.lsc s hs) hτ).dist_le_mul (u s) y
    have h2 : dist (proximalMap (φ t) τ y) (proximalMap (φ t) τ (u t)) ≤ dist y (u t) := by
      simpa only [NNReal.coe_one, one_mul] using
        (TauCeti.lipschitzWith_proximalMap (IsYotsutaniPotentialFamily.isProper hφ ht_sdiff)
          (hφ.convex_epigraph t ht_sdiff)
          (hφ.lsc t ht_sdiff) hτ).dist_le_mul y (u t)
    have h3 := dist_triangle (u s) (u t) y
    have h4 := dist_comm y (u t)
    calc dist (proximalMap (φ s) τ (u s)) (proximalMap (φ t) τ (u t))
        ≤ dist (proximalMap (φ s) τ (u s)) (proximalMap (φ s) τ y) +
          dist (proximalMap (φ s) τ y) (proximalMap (φ t) τ y) +
          dist (proximalMap (φ t) τ y) (proximalMap (φ t) τ (u t)) := dist_triangle4 _ _ _ _
      _ < ε := by linarith
  have hme_cont : ContinuousWithinAt (fun s ↦ moreauEnvelope (φ s) τ (u s)) (Icc 0 T \ Z) t := by
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    set η : ℝ := min (ε / (4 * L)) 1
    have hη_pos : 0 < η := lt_min (by positivity) zero_lt_one
    obtain ⟨y, hyS, hydist⟩ := Metric.mem_closure_iff.1 (hS_dense ⟨t, ht.1, rfl⟩) η hη_pos
    have hy_norm : ‖y‖ ≤ R := by
      have h1 : ‖y - u t‖ < 1 := by
        rw [← dist_eq_norm, dist_comm]
        exact hydist.trans_le (min_le_right _ _)
      calc ‖y‖ = ‖u t + (y - u t)‖ := by abel_nf
        _ ≤ ‖u t‖ + ‖y - u t‖ := norm_add_le _ _
        _ ≤ max R₀ 0 + 1 := by linarith [hu_le t ht.1]
    have hev_u := Metric.tendsto_nhds.1 hu_t.tendsto η hη_pos
    have hev_m := Metric.tendsto_nhds.1 (hD_cont y t (ht_pt y hyS)).1.tendsto (ε / 4)
      (by positivity)
    filter_upwards [self_mem_nhdsWithin, hev_u, hev_m] with s hs hsu hsm
    have h1 : dist (moreauEnvelope (φ s) τ (u s)) (moreauEnvelope (φ s) τ y) ≤
        L * dist (u s) y := by
      rw [Real.dist_eq, dist_eq_norm]
      exact hLip s hs (u s) y ((hu_le s hs.1).trans (by linarith)) hy_norm
    have h2 : dist (moreauEnvelope (φ t) τ y) (moreauEnvelope (φ t) τ (u t)) ≤
        L * dist y (u t) := by
      rw [Real.dist_eq, dist_eq_norm]
      exact hLip t ht_sdiff y (u t) hy_norm ((hu_le t ht.1).trans (by linarith))
    have h3 := dist_triangle (u s) (u t) y
    have h4 := dist_comm y (u t)
    have hLη : L * η ≤ ε / 4 := by
      calc L * η ≤ L * (ε / (4 * L)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hL_pos.le
        _ = ε / 4 := by field_simp [hL_pos.ne']
    calc dist (moreauEnvelope (φ s) τ (u s)) (moreauEnvelope (φ t) τ (u t))
        ≤ dist (moreauEnvelope (φ s) τ (u s)) (moreauEnvelope (φ s) τ y) +
          dist (moreauEnvelope (φ s) τ y) (moreauEnvelope (φ t) τ y) +
          dist (moreauEnvelope (φ t) τ y) (moreauEnvelope (φ t) τ (u t)) := dist_triangle4 _ _ _ _
      _ ≤ L * (dist (u s) (u t) + dist (u t) y) +
          dist (moreauEnvelope (φ s) τ y) (moreauEnvelope (φ t) τ y) +
          L * dist (u t) y := by nlinarith
      _ < L * (η + η) + ε / 4 + L * η := by nlinarith
      _ ≤ ε := by linarith
  exact ⟨hme_cont, hprox_cont, (hu_t.sub hprox_cont).const_smul (τ : ℝ)⁻¹⟩

end Continuity

/-! ### Strong and Borel measurability in time -/

section Measurability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ} {Z : Set ℝ} {α : ℝ} {φ : ℝ → H → EReal}

private lemma aestronglyMeasurable_of_coCountable_continuousWithinAt
    {E : Type*} [NormedAddCommGroup E] (hZ : volume Z = 0) {f : ℝ → E}
    (hf : ∃ D : Set ℝ, D.Countable ∧ ∀ t ∈ Icc 0 T \ (Z ∪ D),
      ContinuousWithinAt f (Icc 0 T \ Z) t) :
    AEStronglyMeasurable f (volume.restrict (Ioo 0 T)) := by
  obtain ⟨D, hD_cnt, hD_cont⟩ := hf
  have hnull : volume (Z ∪ D) = 0 := measure_union_null hZ (hD_cnt.measure_zero volume)
  obtain ⟨N, hZN, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hnull
  have hS_cont : ContinuousOn f (Ioo 0 T \ N) := fun t ht ↦
    (hD_cont t ⟨Ioo_subset_Icc_self ht.1, fun h ↦ ht.2 (hZN h)⟩).mono fun s hs ↦
      ⟨Ioo_subset_Icc_self hs.1, fun hz ↦ hs.2 (hZN (Or.inl hz))⟩
  have hmeas : AEStronglyMeasurable f (volume.restrict (Ioo 0 T \ N)) :=
    hS_cont.aestronglyMeasurable (measurableSet_Ioo.diff hN_meas)
  have hcongr : (Ioo 0 T \ N : Set ℝ) =ᵐ[volume] Ioo 0 T := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null
        ((sdiff_subset_sdiff_left sdiff_subset).trans (by simp)) measure_empty,
      measure_mono_null (fun t ht ↦ ?_) hN_null⟩
    simp only [Set.mem_sdiff, not_and, Classical.not_not] at ht
    exact ht.2 ht.1
  rwa [Measure.restrict_congr_set hcongr] at hmeas

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma aestronglyMeasurable_caratheodory
    {E : Type*} [NormedAddCommGroup E] {μ : Measure ℝ} {F : ℝ → H → E} {u : ℝ → H}
    (hF_const : ∀ c : H, AEStronglyMeasurable (fun t ↦ F t c) μ)
    (hF_cont : ∀ᵐ t ∂μ, Continuous (F t))
    (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun t ↦ F t (u t)) μ := by
  set u₀ : ℝ → H := hu.mk u
  have hu₀_meas : StronglyMeasurable u₀ := hu.stronglyMeasurable_mk
  have happrox : ∀ n : ℕ, AEStronglyMeasurable (fun t ↦ F t (hu₀_meas.approx n t)) μ := fun n ↦ by
    set g : SimpleFunc ℝ H := hu₀_meas.approx n
    have hsum_eq : (fun t ↦ F t (g t)) =
        fun t ↦ ∑ c ∈ g.range, (g ⁻¹' {c}).indicator (fun s ↦ F s c) t := by
      ext t
      rw [Finset.sum_eq_single (g t)]
      · simp [Set.indicator_of_mem]
      · intro c _ hne
        rw [Set.indicator_of_notMem]
        simp [Ne.symm hne]
      · exact fun hnot ↦ absurd (g.mem_range_self t) hnot
    rw [hsum_eq]
    exact Finset.aestronglyMeasurable_fun_sum g.range fun c _ ↦
      (hF_const c).indicator (g.measurableSet_fiber c)
  refine aestronglyMeasurable_of_tendsto_ae atTop happrox ?_
  filter_upwards [hF_cont, hu.ae_eq_mk] with t ht hteq
  rw [hteq]
  exact (ht.tendsto (u₀ t)).comp (hu₀_meas.tendsto_approx t)

/-- For fixed `0 < τ ≤ 1` and `x : H`, `t ↦ proximalMap (φ t) τ x` is `AEStronglyMeasurable` on
`(0, T)`, without any separability assumption on `H`. -/
theorem IsYotsutaniPotentialFamily.aestronglyMeasurable_proximalMap_const
    (hφ : IsYotsutaniPotentialFamily T Z α φ) {τ : ℝ≥0} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (x : H) :
    AEStronglyMeasurable (fun t ↦ proximalMap (φ t) τ x) (volume.restrict (Ioo 0 T)) := by
  obtain ⟨D, hD_cnt, hD_cont⟩ :=
    IsYotsutaniPotentialFamily.exists_countable_continuousWithinAt_moreau_fixed hφ hτ hτ1 x
  exact aestronglyMeasurable_of_coCountable_continuousWithinAt hφ.measure_null
    ⟨D, hD_cnt, fun t ht ↦ (hD_cont t ht).2⟩

/-- For `0 < τ ≤ 1`, `0 ≤ a`, `b ≤ T`, and `AEStronglyMeasurable u (volume.restrict (Ioo a b))`,
the slicewise proximal map `t ↦ proximalMap (φ t) τ (u t)` is `AEStronglyMeasurable` on `(a, b)`.
-/
theorem IsYotsutaniPotentialFamily.aestronglyMeasurable_proximalMap_comp
    (hφ : IsYotsutaniPotentialFamily T Z α φ) {τ : ℝ≥0} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) {u : ℝ → H}
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo a b))) :
    AEStronglyMeasurable (fun t ↦ proximalMap (φ t) τ (u t)) (volume.restrict (Ioo a b)) := by
  have hle : volume.restrict (Ioo a b) ≤ volume.restrict (Ioo 0 T) :=
    Measure.restrict_mono (Ioo_subset_Ioo ha hb) le_rfl
  refine aestronglyMeasurable_caratheodory
    (fun c ↦ (IsYotsutaniPotentialFamily.aestronglyMeasurable_proximalMap_const
      hφ hτ hτ1 c).mono_measure hle) ?_ hu
  filter_upwards [ae_mono hle hφ.ae_mem_sdiff] with t ht
  exact (TauCeti.lipschitzWith_proximalMap (IsYotsutaniPotentialFamily.isProper hφ ht)
    (hφ.convex_epigraph t ht)
    (hφ.lsc t ht) hτ).continuous

/-- For `0 < τ ≤ 1`, `0 ≤ a`, `b ≤ T`, and `AEStronglyMeasurable u (volume.restrict (Ioo a b))`,
the slicewise Yosida approximation `t ↦ (τ : ℝ)⁻¹ • (u t - proximalMap (φ t) τ (u t))` is
`AEStronglyMeasurable` on `(a, b)`. -/
theorem IsYotsutaniPotentialFamily.aestronglyMeasurable_yosidaApprox_comp
    (hφ : IsYotsutaniPotentialFamily T Z α φ) {τ : ℝ≥0} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) {u : ℝ → H}
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo a b))) :
    AEStronglyMeasurable (fun t ↦ (τ : ℝ)⁻¹ • (u t - proximalMap (φ t) τ (u t)))
      (volume.restrict (Ioo a b)) :=
  (hu.sub (IsYotsutaniPotentialFamily.aestronglyMeasurable_proximalMap_comp
    hφ hτ hτ1 ha hb hu)).const_smul (τ : ℝ)⁻¹

/-- For `0 < τ ≤ 1`, `0 ≤ a`, `b ≤ T`, and `AEStronglyMeasurable u (volume.restrict (Ioo a b))`,
the slicewise Moreau envelope `t ↦ moreauEnvelope (φ t) τ (u t)` is `AEStronglyMeasurable` on
`(a, b)`. -/
theorem IsYotsutaniPotentialFamily.aestronglyMeasurable_moreauEnvelope_comp
    (hφ : IsYotsutaniPotentialFamily T Z α φ) {τ : ℝ≥0} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) {u : ℝ → H}
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo a b))) :
    AEStronglyMeasurable (fun t ↦ moreauEnvelope (φ t) τ (u t)) (volume.restrict (Ioo a b)) := by
  have hle : volume.restrict (Ioo a b) ≤ volume.restrict (Ioo 0 T) :=
    Measure.restrict_mono (Ioo_subset_Ioo ha hb) le_rfl
  refine aestronglyMeasurable_caratheodory (fun c ↦ ?_) ?_ hu
  · obtain ⟨D, hD_cnt, hD_cont⟩ :=
    IsYotsutaniPotentialFamily.exists_countable_continuousWithinAt_moreau_fixed hφ hτ hτ1 c
    exact (aestronglyMeasurable_of_coCountable_continuousWithinAt hφ.measure_null
      ⟨D, hD_cnt, fun t ht ↦ (hD_cont t ht).1⟩).mono_measure hle
  · filter_upwards [ae_mono hle hφ.ae_mem_sdiff] with t ht
    exact (TauCeti.differentiable_moreauEnvelope (IsYotsutaniPotentialFamily.isProper hφ ht)
      (hφ.convex_epigraph t ht)
      (hφ.lsc t ht) hτ).continuous

/-- For `0 ≤ a`, `b ≤ T`, and `AEStronglyMeasurable u (volume.restrict (Ioo a b))`, the composed
potential `t ↦ φ t (u t)` is `AEMeasurable` on `(a, b)`. -/
theorem IsYotsutaniPotentialFamily.aemeasurable_apply_comp
    (hφ : IsYotsutaniPotentialFamily T Z α φ) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) {u : ℝ → H}
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo a b))) :
    AEMeasurable (fun t ↦ φ t (u t)) (volume.restrict (Ioo a b)) := by
  let τ : ℕ → ℝ≥0 := fun k ↦ ⟨1 / ((k : ℝ) + 1), by positivity⟩
  have hτ_pos : ∀ k : ℕ, 0 < τ k := fun k ↦ by change (0 : ℝ) < 1 / ((k : ℝ) + 1); positivity
  have hτ_le : ∀ k : ℕ, τ k ≤ 1 := fun k ↦ by
    change (1 / ((k : ℝ) + 1) : ℝ) ≤ 1
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hτ_tendsto : Tendsto τ atTop (𝓝[>] (0 : ℝ≥0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hτ_pos⟩
    rw [← NNReal.tendsto_coe]
    change Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ))
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hsup_meas : AEMeasurable
      (fun t ↦ ⨆ k : ℕ, ((moreauEnvelope (φ t) (τ k) (u t) : ℝ) : EReal))
      (volume.restrict (Ioo a b)) :=
    AEMeasurable.iSup fun k ↦
      continuous_coe_real_ereal.measurable.comp_aemeasurable
        (IsYotsutaniPotentialFamily.aestronglyMeasurable_moreauEnvelope_comp hφ (hτ_pos k)
          (hτ_le k) ha hb hu).aemeasurable
  have hle : volume.restrict (Ioo a b) ≤ volume.restrict (Ioo 0 T) :=
    Measure.restrict_mono (Ioo_subset_Ioo ha hb) le_rfl
  refine hsup_meas.congr ?_
  filter_upwards [ae_mono hle hφ.ae_mem_sdiff] with t ht
  have hprop := IsYotsutaniPotentialFamily.isProper hφ ht
  have hconv := hφ.convex_epigraph t ht
  have hlsc := hφ.lsc t ht
  apply le_antisymm
  · refine iSup_le fun k ↦ ?_
    rw [TauCeti.coe_moreauEnvelope_eq_moreauYosida hprop hconv hlsc (hτ_pos k) (u t)]
    exact TauCeti.moreauYosida_le_self (φ t) (τ k) (u t)
  · by_cases htop : φ t (u t) = ⊤
    · rw [htop, top_le_iff, EReal.eq_top_iff_forall_lt]
      intro M
      have htend := (TauCeti.tendsto_moreauEnvelope_atTop_of_eq_top hprop hconv hlsc htop).comp
        hτ_tendsto
      obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.1 htend (M + 1)).exists
      dsimp only [Function.comp_def] at hk
      exact (EReal.coe_lt_coe_iff.2 (by linarith)).trans_le
        (le_iSup (fun j : ℕ ↦ ((moreauEnvelope (φ t) (τ j) (u t) : ℝ) : EReal)) k)
    · have htend := (continuous_coe_real_ereal.tendsto _).comp
        ((TauCeti.tendsto_moreauEnvelope_nhdsGT hprop hconv hlsc htop).comp hτ_tendsto)
      rw [EReal.coe_toReal htop (hφ.ne_bot t ht (u t))] at htend
      exact le_of_tendsto' htend fun k ↦
        le_iSup (fun j : ℕ ↦ ((moreauEnvelope (φ t) (τ j) (u t) : ℝ) : EReal)) k

/-- For `0 ≤ a`, `b ≤ T`, and `AEStronglyMeasurable u (volume.restrict (Ioo a b))`, the real
representative `t ↦ (φ t (u t)).toReal` is `AEMeasurable` on `(a, b)`. -/
theorem IsYotsutaniPotentialFamily.aemeasurable_toReal_apply_comp
    (hφ : IsYotsutaniPotentialFamily T Z α φ) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) {u : ℝ → H}
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo a b))) :
    AEMeasurable (fun t ↦ (φ t (u t)).toReal) (volume.restrict (Ioo a b)) :=
  measurable_ereal_toReal.comp_aemeasurable
    (IsYotsutaniPotentialFamily.aemeasurable_apply_comp hφ ha hb hu)

end Measurability

end PaperLib.GradientFlow

end
