/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Function.PseudoRearrangement
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.BoundedVariation.Perimeter
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Covering.OneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Stieltjes
import TauCeti.Analysis.BoundedVariation.Truncation
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.MeasureTheory.Function.Holder

/-!
# Fleming–Rishel Coarea Shell Identity and Distribution-Function Derivative Bounds

This module provides reusable (under standard Lean axioms) coarea shell, distribution-function
derivative, and radial
measure/spherical-average machinery for `u ∈ W^{1,p}_0(Ω)` (`1 ≤ p < ∞` and `1 < p < ∞`) on bounded
open subsets `Ω ⊆ ℝⁿ`:

1. **Fleming–Rishel coarea shell identity**: for `0 ≤ t₁` and `u ∈ W^{1,p}_0(Ω)` (`1 ≤ p < ∞`),
   superlevel sets `{x ∈ Ω | t < |u x|}` have finite perimeter for almost every `t ∈ (0, ∞)` and
   `∫_{t₁}^{t₂} P({x ∈ Ω | t < |u x|}) dt = ∫_{{x ∈ Ω | t₁ < |u x| ≤ t₂}} ‖∇u x‖ dx`
   (together with the `0 ≤ u` version without `|·|`).
2. **Shell Hölder and distribution-function derivative bounds**: for `1 < p < ∞`,
   `(∫_{t₁}^{t₂} P({x ∈ Ω | t < |u x|}) dt)^p ≤ (μ_u(t₁) - μ_u(t₂))^{p-1} ∫_{t₁ < |u| ≤ t₂} ‖∇u‖^p`
   (and `p = 2`), plus differentiation to the pointwise / integral inequality
   `∫_A P({t < |u|})^p / (-μ_u'(t))^{p-1} dt ≤ ∫_{|u| ∈ A} ‖∇u‖^p`.
3. **Measure and radial spherical-average helpers**: `measure_le_volume_of_Ioc_le`,
   `antitoneOn_of_continuousOn_ae_eq`, `norm_integral_rpow_le_of_isFiniteMeasure`,
   and `radialAvg_measurable_and_integrableOn`.

## Main declarations

* `TauCeti.distributionFun_restrict_eq`, `TauCeti.distributionFun_restrict_eq_of_nonneg`,
  `TauCeti.measureReal_shell_abs_eq`.
* `TauCeti.ae_perimeter_setOf_lt_abs_lt_top`,
  `TauCeti.ae_perimeter_setOf_lt_abs_lt_top_Ioi`,
  `TauCeti.ae_perimeter_setOf_lt_lt_top_of_nonneg`,
  `TauCeti.integrableOn_perimeter_setOf_lt_abs_Ioo`,
  `TauCeti.setIntegral_perimeter_setOf_lt_abs_Ioo`,
  `TauCeti.setIntegral_perimeter_setOf_lt_Ioo_of_nonneg`.
* `TauCeti.rpow_setIntegral_perimeter_Ioo_le`, `TauCeti.sq_setIntegral_perimeter_Ioo_le`,
  `TauCeti.rpow_setIntegral_perimeter_Ioo_le_of_nonneg`,
  `TauCeti.sq_setIntegral_perimeter_Ioo_le_of_nonneg`.
* `TauCeti.ae_hasDerivAt_distributionFun`, `TauCeti.deriv_distributionFun_nonpos`,
  `TauCeti.integrable_neg_deriv_distributionFun`,
  `TauCeti.setIntegral_neg_deriv_distributionFun_le`,
  `TauCeti.ae_neg_deriv_distributionFun_pos_of_perimeter_pos`,
  `TauCeti.integrableOn_perimeter_rpow_div_neg_deriv_distributionFun`,
  `TauCeti.setIntegral_perimeter_rpow_div_neg_deriv_distributionFun_le`,
  `TauCeti.setIntegral_perimeter_rpow_div_neg_deriv_distributionFun_le_of_nonneg`.
* `TauCeti.measure_le_volume_of_Ioc_le`, `TauCeti.exists_mem_Ioo_ae_eq`,
  `TauCeti.antitoneOn_of_continuousOn_ae_eq`,
  `TauCeti.norm_integral_rpow_le_of_isFiniteMeasure`,
  `TauCeti.radialAvg_measurable_and_integrableOn`.
-/

public section

noncomputable section

namespace TauCeti

open Bornology Filter _root_.MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

/-! ### 1. Distribution Function and Fleming–Rishel Coarea Shell Identity -/

section CoareaShell

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Modifying a function a.e. on `Ω` does not change its sub/superlevel sets up to null sets. -/
theorem ae_eq_set_sep_of_ae_eq {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : g₁ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] g₂) (P : ℝ → Prop) :
    {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | P (g₁ x)} =ᵐ[volume]
      {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | P (g₂ x)} := by
  have h0 := (ae_restrict_iff' Ω.isOpen.measurableSet).1 h
  refine ae_eq_set.2 ⟨measure_eq_zero_iff_ae_notMem.2 (h0.mono fun x hx hm ↦
      hm.2 ⟨hm.1.1, (hx hm.1.1) ▸ hm.1.2⟩),
    measure_eq_zero_iff_ae_notMem.2 (h0.mono fun x hx hm ↦
      hm.2 ⟨hm.1.1, (hx hm.1.1).symm ▸ hm.1.2⟩)⟩

/-- For `a.e.` nonnegative `f` on `Ω`, `{x ∈ Ω | f x ∈ A}` agrees a.e. with
`{x ∈ Ω | |f x| ∈ A}`. -/
theorem ae_eq_set_mem_abs_of_nonneg {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] f) (A : Set ℝ) :
    {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | f x ∈ A} =ᵐ[volume]
      {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | |f x| ∈ A} := by
  have h0 := (ae_restrict_iff' Ω.isOpen.measurableSet).1 hf
  refine ae_eq_set.2 ⟨measure_eq_zero_iff_ae_notMem.2 (h0.mono fun x hx hm ↦
      hm.2 ⟨hm.1.1, by simpa [abs_of_nonneg (hx hm.1.1)] using hm.1.2⟩),
    measure_eq_zero_iff_ae_notMem.2 (h0.mono fun x hx hm ↦
      hm.2 ⟨hm.1.1, by simpa [abs_of_nonneg (hx hm.1.1)] using hm.1.2⟩)⟩

/-- For `a.e.` nonnegative `f` on `Ω`, `{x ∈ Ω | t < f x}` agrees a.e. with
`{x ∈ Ω | t < |f x|}`. -/
theorem ae_eq_set_lt_abs_of_nonneg {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] f) (t : ℝ) :
    {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | t < f x} =ᵐ[volume]
      {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | t < |f x|} :=
  ae_eq_set_mem_abs_of_nonneg hf (Ioi t)

/-- For `a.e.` nonnegative `f` on `Ω`, `{x ∈ Ω | t₁ < f x ∧ f x ≤ t₂}` agrees a.e. with
`{x ∈ Ω | t₁ < |f x| ∧ |f x| ≤ t₂}`. -/
theorem ae_eq_set_shell_abs_of_nonneg {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] f) (t₁ t₂ : ℝ) :
    {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | t₁ < f x ∧ f x ≤ t₂} =ᵐ[volume]
      {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | t₁ < |f x| ∧ |f x| ≤ t₂} :=
  ae_eq_set_mem_abs_of_nonneg hf (Ioc t₁ t₂)

/-- Unfolding of `MeasureTheory.distributionFun` against `volume.restrict Ω` as the
`volume.real`-measure of `{x ∈ Ω | t < |f x|}`. -/
@[simp]
theorem distributionFun_restrict_eq (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) f t =
      volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | t < |f x|} := by
  rw [distributionFun_def, Measure.real_def, Measure.real_def,
    Measure.restrict_apply' Ω.isOpen.measurableSet, inter_comm]
  rfl

/-- For `a.e.` nonnegative `f` on `Ω`, `distributionFun (volume.restrict Ω) f t` equals
`volume.real {x ∈ Ω | t < f x}`. -/
theorem distributionFun_restrict_eq_of_nonneg {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] f) (t : ℝ) :
    distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) f t =
      volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | t < f x} := by
  rw [distributionFun_restrict_eq]
  exact (measureReal_congr (ae_eq_set_lt_abs_of_nonneg hf t)).symm

private lemma value_abs_extendByZero_ae (hp_top : p ≠ ∞) (u : W1p0 volume Ω p) :
    ⇑(W1p.value (W1p.abs hp_top (W1p0.extendByZeroL le_top u :
        W1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) p).1)) =ᵐ[volume]
      (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
        (fun x ↦ |W1p.value (u : W1p volume Ω p) x|) := by
  have h1 := W1p.value_abs_ae hp_top (W1p0.extendByZeroL le_top u :
    W1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) p).1
  have h2 : ⇑(W1p.value (W1p0.extendByZeroL le_top u :
      W1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) p).1) =ᵐ[volume]
      (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (⇑(W1p.value (u : W1p volume Ω p))) := by
    rw [W1p0.value_extendByZeroL]
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) (W1p.value (u : W1p volume Ω p))
  simp only [Opens.coe_top, Measure.restrict_univ] at h1
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2]; by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) <;> simp [hx]

private lemma gradient_extendByZero_ae (u : W1p0 volume Ω p) :
    ⇑(W1p.gradient (W1p0.extendByZeroL le_top u :
        W1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) p).1) =ᵐ[volume]
      (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (⇑(W1p.gradient (u : W1p volume Ω p))) := by
  rw [W1p0.gradient_extendByZeroL]
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) (W1p.gradient (u : W1p volume Ω p))

private lemma totalVariation_shell_eq_lintegral_perimeter (hp_top : p ≠ ∞)
    (u : W1p0 volume Ω p) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    let v := W1p.abs hp_top (W1p0.extendByZeroL le_top u :
      W1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) p).1
    let w := W1p.posPartAbove hp_top ht₁ v - W1p.posPartAbove hp_top (ht₁.trans ht₁₂) v
    totalVariationOn volume ⊤ (⇑(W1p.value w)) =
      ∫⁻ t in Ioo t₁ t₂,
        perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
          t < |W1p.value (u : W1p volume Ω p) x|} := by
  intro v w
  have hv_ae := value_abs_extendByZero_ae hp_top u
  have h1 := W1p.value_posPartAbove_ae hp_top ht₁ v
  have h2 := W1p.value_posPartAbove_ae hp_top (ht₁.trans ht₁₂) v
  have hs := W1p.value_sub_ae (W1p.posPartAbove hp_top ht₁ v)
    (W1p.posPartAbove hp_top (ht₁.trans ht₁₂) v)
  simp only [Opens.coe_top, Measure.restrict_univ] at h1 h2 hs
  have hw_val : ⇑(W1p.value w) =ᵐ[volume] fun x ↦ max t₁ (min (W1p.value v x) t₂) - t₁ := by
    filter_upwards [hs, h1, h2] with x hxs hx1 hx2
    rw [hxs, Pi.sub_apply, hx1, hx2]
    rcases le_total (W1p.value v x) t₁ with hvt₁ | ht₁v
    · simp [hvt₁, hvt₁.trans ht₁₂]
    · rcases le_total (W1p.value v x) t₂ with hvt₂ | ht₂v
      · simp [ht₁v, hvt₂]
      · rw [max_eq_left (sub_nonneg.2 ht₁v), max_eq_left (sub_nonneg.2 ht₂v),
          min_eq_right ht₂v, max_eq_right ht₁₂]; ring
  have hv_loc : LocallyIntegrableOn (⇑(W1p.value v))
      (⊤ : Opens (EuclideanSpace ℝ (Fin n))) volume :=
    ((show MemLp (⇑(W1p.value v)) p volume by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.memLp (W1p.value v)).locallyIntegrable Fact.out).locallyIntegrableOn _
  rw [totalVariationOn_congr_ae (by simpa only [Opens.coe_top, Measure.restrict_univ] using hw_val),
    show (fun x ↦ max t₁ (min (W1p.value v x) t₂) - t₁) =
      fun x ↦ max t₁ (min (W1p.value v x) t₂) + (-t₁) from rfl,
    totalVariationOn_add_const, totalVariationOn_max_min_const_eq_lintegral_perimeter hv_loc t₁ t₂,
    setLIntegral_congr Ioo_ae_eq_Ico.symm]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ perimeter_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hv_ae] with x hx
  rw [hx]; by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
  · simp [hxΩ]
  · simp [hxΩ, (ht₁.trans_lt ht.1).not_gt]

private lemma totalVariation_shell_eq_lintegral_gradient (hp_top : p ≠ ∞)
    (u : W1p0 volume Ω p) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    let v := W1p.abs hp_top (W1p0.extendByZeroL le_top u :
      W1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) p).1
    let w := W1p.posPartAbove hp_top ht₁ v - W1p.posPartAbove hp_top (ht₁.trans ht₁₂) v
    totalVariationOn volume ⊤ (⇑(W1p.value w)) =
      ∫⁻ x in {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
          t₁ < |W1p.value (u : W1p volume Ω p) x| ∧
          |W1p.value (u : W1p volume Ω p) x| ≤ t₂},
        ‖W1p.gradient (u : W1p volume Ω p) x‖ₑ := by
  intro v w
  have hweak : totalVariationOn volume ⊤ (⇑(W1p.value w)) =
      ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖innerSL ℝ (W1p.gradient w x)‖ₑ := by
    simpa only [Opens.coe_top, setLIntegral_univ] using
      (W1p.hasWeakFDerivOn w).totalVariationOn_eq_setLIntegral_enorm
  have hg_sub : ⇑(W1p.gradient w) =ᵐ[volume]
      ⇑(W1p.gradient (W1p.posPartAbove hp_top ht₁ v)) -
        ⇑(W1p.gradient (W1p.posPartAbove hp_top (ht₁.trans ht₁₂) v)) := by
    have h := Lp.coeFn_sub (W1p.gradient (W1p.posPartAbove hp_top ht₁ v))
      (W1p.gradient (W1p.posPartAbove hp_top (ht₁.trans ht₁₂) v))
    rw [← W1p.gradient_sub] at h
    simpa only [Opens.coe_top, Measure.restrict_univ] using h
  have h1 := W1p.gradient_posPartAbove_ae hp_top ht₁ v
  have h2 := W1p.gradient_posPartAbove_ae hp_top (ht₁.trans ht₁₂) v
  have hg_abs := W1p.norm_gradient_abs_ae hp_top (W1p0.extendByZeroL le_top u :
    W1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) p).1
  simp only [Opens.coe_top, Measure.restrict_univ] at h1 h2 hg_abs
  have hm_u : AEMeasurable (W1p.value (u : W1p volume Ω p)) (volume.restrict Ω) :=
    (Lp.aestronglyMeasurable _).aemeasurable
  let g := hm_u.mk (W1p.value (u : W1p volume Ω p))
  let S_g := {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | t₁ < |g x| ∧ |g x| ≤ t₂}
  have hS_g_m : MeasurableSet S_g := Ω.isOpen.measurableSet.inter
    ((measurableSet_lt measurable_const hm_u.measurable_mk.norm).inter
      (measurableSet_le hm_u.measurable_mk.norm measurable_const))
  have heq_enorm : (fun x ↦ ‖innerSL ℝ (W1p.gradient w x)‖ₑ) =ᵐ[volume]
      S_g.indicator (fun x ↦ ‖W1p.gradient (u : W1p volume Ω p) x‖ₑ) := by
    filter_upwards [hg_sub, h1, h2, hg_abs, value_abs_extendByZero_ae hp_top u,
      gradient_extendByZero_ae u,
      (ae_restrict_iff' Ω.isOpen.measurableSet).1 hm_u.ae_eq_mk]
      with x hs hx1 hx2 hax hvx hux hxg
    have hni : ‖innerSL ℝ (W1p.gradient w x)‖ₑ = ‖W1p.gradient w x‖ₑ := by
      rw [← ofReal_norm, innerSL_apply_norm, ofReal_norm]
    have hwx : W1p.gradient w x =
        {y | t₁ < W1p.value v y ∧ W1p.value v y ≤ t₂}.indicator (⇑(W1p.gradient v)) x := by
      rw [hs, Pi.sub_apply, hx1, hx2]
      by_cases hlt1 : t₁ < W1p.value v x <;> by_cases hlt2 : t₂ < W1p.value v x
      · simp [hlt1, hlt2, not_le.2 hlt2]
      · simp [hlt1, hlt2, not_lt.1 hlt2]
      · exact absurd (ht₁₂.trans_lt hlt2) hlt1
      · simp [hlt1, hlt2]
    rw [hni, hwx]
    by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · have hv_eq : W1p.value v x = |g x| := by rw [hvx, indicator_of_mem hxΩ, hxg hxΩ]
      by_cases hmem : t₁ < |g x| ∧ |g x| ≤ t₂
      · rw [indicator_of_mem (show t₁ < W1p.value v x ∧ W1p.value v x ≤ t₂ from hv_eq ▸ hmem),
          indicator_of_mem (show x ∈ S_g from ⟨hxΩ, hmem⟩), ← ofReal_norm, ← ofReal_norm,
          hax, hux, indicator_of_mem hxΩ]
      · rw [indicator_of_notMem fun h ↦ hmem (hv_eq ▸ h),
          indicator_of_notMem fun (h : x ∈ S_g) ↦ hmem h.2, eNorm_zero]
    · have hv0 : W1p.value v x = 0 := by rw [hvx, indicator_of_notMem hxΩ]
      rw [indicator_of_notMem fun (h : t₁ < W1p.value v x ∧ W1p.value v x ≤ t₂) ↦
          ht₁.not_gt (hv0 ▸ h.1),
        indicator_of_notMem fun (h : x ∈ S_g) ↦ hxΩ h.1, eNorm_zero]
  rw [hweak, lintegral_congr_ae heq_enorm, lintegral_indicator hS_g_m]
  exact setLIntegral_congr (ae_eq_set_sep_of_ae_eq hm_u.ae_eq_mk.symm fun r ↦ t₁ < |r| ∧ |r| ≤ t₂)

private lemma setLIntegral_perimeter_setOf_lt_abs_Ioo (hp_top : p ≠ ∞) (u : W1p0 volume Ω p)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) :
    ∫⁻ t in Ioo t₁ t₂,
        perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
          t < |W1p.value (u : W1p volume Ω p) x|} =
      ∫⁻ x in {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
          t₁ < |W1p.value (u : W1p volume Ω p) x| ∧
          |W1p.value (u : W1p volume Ω p) x| ≤ t₂},
        ‖W1p.gradient (u : W1p volume Ω p) x‖ₑ := by
  rcases le_or_gt t₁ t₂ with ht₁₂ | ht₂₁
  · exact (totalVariation_shell_eq_lintegral_perimeter hp_top u ht₁ ht₁₂).symm.trans
      (totalVariation_shell_eq_lintegral_gradient hp_top u ht₁ ht₁₂)
  · rw [Ioo_eq_empty ht₂₁.not_gt, show {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t₁ < |W1p.value (u : W1p volume Ω p) x| ∧ |W1p.value (u : W1p volume Ω p) x| ≤ t₂} = ∅ from
      eq_empty_of_forall_notMem fun _ h ↦ ht₂₁.not_ge (h.2.1.le.trans h.2.2),
      setLIntegral_empty, setLIntegral_empty]

private lemma integrableOn_norm_gradient_of_isBounded
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p) :
    IntegrableOn (fun x ↦ ‖W1p.gradient (u : W1p volume Ω p) x‖)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) volume := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  exact (memLp_one_iff_integrable.1
    ((Lp.memLp (W1p.gradient (u : W1p volume Ω p))).mono_exponent Fact.out)).norm

/-- Almost-everywhere measurability of `t ↦ P({x ∈ Ω | t < |u x|})` on `(0, ∞)`. -/
theorem aemeasurable_perimeter_setOf_lt_abs_Ioi (u : W1p0 volume Ω p) :
    AEMeasurable (fun t : ℝ ↦ perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
      t < |W1p.value (u : W1p volume Ω p) x|}) (volume.restrict (Ioi 0)) := by
  let f := (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
    (fun x ↦ |W1p.value (u : W1p volume Ω p) x|)
  have hf_meas : AEMeasurable f (volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin n)))) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact (aemeasurable_indicator_iff Ω.isOpen.measurableSet).2
      (Lp.aestronglyMeasurable (W1p.value (u : W1p volume Ω p))).norm.aemeasurable
  refine (((measurable_perimeter_setOf_lt hf_meas).aemeasurable (μ := volume)).restrict).congr
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht ↦ congrArg (perimeter volume ⊤)
      (ext fun x ↦ by
        simp only [mem_ofPred_eq, f]
        by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) <;> simp [hx, ht.not_gt])))

private lemma setLIntegral_perimeter_setOf_lt_abs_Ioo_ne_top (hp_top : p ≠ ∞)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p)
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (t₂ : ℝ) :
    ∫⁻ t in Ioo t₁ t₂, perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < |W1p.value (u : W1p volume Ω p) x|} ≠ ∞ := by
  rw [setLIntegral_perimeter_setOf_lt_abs_Ioo hp_top u ht₁]
  have hfi : ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient (u : W1p volume Ω p) x‖ₑ ≠ ∞ := by
    simpa only [eNorm_norm] using
      (integrableOn_norm_gradient_of_isBounded hΩ u).hasFiniteIntegral.ne
  exact ne_top_of_le_ne_top hfi (lintegral_mono_set (sep_subset _ _))

/-- **Fleming–Rishel finite-perimeter a.e. level property**: for `u ∈ W^{1,p}_0(Ω)`
(`1 ≤ p < ∞`) on a bounded open set `Ω ⊆ ℝⁿ` and `0 ≤ t₁`, almost every superlevel set
`{x ∈ Ω | t < |u x|}` for `t ∈ (t₁, t₂)` has finite perimeter in `ℝⁿ`. -/
theorem ae_perimeter_setOf_lt_abs_lt_top (hp_top : p ≠ ∞)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p)
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (t₂ : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
      perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < |W1p.value (u : W1p volume Ω p) x|} < ∞ :=
  ae_lt_top' ((aemeasurable_perimeter_setOf_lt_abs_Ioi u).mono_measure
      (Measure.restrict_mono (fun _ h ↦ ht₁.trans_lt (mem_Ioo.1 h).1) le_rfl))
    (setLIntegral_perimeter_setOf_lt_abs_Ioo_ne_top hp_top hΩ u ht₁ t₂)

/-- Almost everywhere on `(0, ∞)`, superlevel sets `{x ∈ Ω | t < |u x|}` have finite perimeter. -/
theorem ae_perimeter_setOf_lt_abs_lt_top_Ioi (hp_top : p ≠ ∞)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p) :
    ∀ᵐ t ∂volume.restrict (Ioi 0),
      perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < |W1p.value (u : W1p volume Ω p) x|} < ∞ := by
  rw [ae_restrict_iff' measurableSet_Ioi]
  have hcov : ∀ k : ℕ, ∀ᵐ t, t ∈ Ioo 0 ((k : ℝ) + 1) →
      perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < |W1p.value (u : W1p volume Ω p) x|} < ∞ := fun k ↦
    (ae_restrict_iff' measurableSet_Ioo).1
      (ae_perimeter_setOf_lt_abs_lt_top hp_top hΩ u le_rfl ((k : ℝ) + 1))
  filter_upwards [ae_all_iff.2 hcov] with t ht ht_pos
  obtain ⟨k, hk⟩ := exists_nat_gt t
  exact ht k ⟨ht_pos, by linarith⟩

/-- For nonnegative `u ∈ W^{1,p}_0(Ω)` (`1 ≤ p < ∞`) on bounded open `Ω` and `0 ≤ t₁`, almost
every superlevel set `{x ∈ Ω | t < u x}` for `t ∈ (t₁, t₂)` has finite perimeter. -/
theorem ae_perimeter_setOf_lt_lt_top_of_nonneg (hp_top : p ≠ ∞)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p)
    (hu_nn : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.value (u : W1p volume Ω p))
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (t₂ : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
      perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < W1p.value (u : W1p volume Ω p) x} < ∞ :=
  (ae_perimeter_setOf_lt_abs_lt_top hp_top hΩ u ht₁ t₂).mono fun t ht ↦ by
    rwa [perimeter_congr_ae (ae_restrict_of_ae (ae_eq_set_lt_abs_of_nonneg hu_nn t))]

/-- **Integrability of the level-set perimeter** `t ↦ P({x ∈ Ω | t < |u x|})` on `(t₁, t₂)` for
`0 ≤ t₁` and `u ∈ W^{1,p}_0(Ω)` (`1 ≤ p < ∞`) on bounded open `Ω`. -/
theorem integrableOn_perimeter_setOf_lt_abs_Ioo (hp_top : p ≠ ∞)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p)
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (t₂ : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
      t < |W1p.value (u : W1p volume Ω p) x|}).toReal) (Ioo t₁ t₂) volume :=
  integrable_toReal_of_lintegral_ne_top
    ((aemeasurable_perimeter_setOf_lt_abs_Ioi u).mono_measure
      (Measure.restrict_mono (fun _ h ↦ ht₁.trans_lt (mem_Ioo.1 h).1) le_rfl))
    (setLIntegral_perimeter_setOf_lt_abs_Ioo_ne_top hp_top hΩ u ht₁ t₂)

/-- **Fleming–Rishel coarea shell identity**: for `u ∈ W^{1,p}_0(Ω)` (`1 ≤ p < ∞`) on a bounded
open set `Ω ⊆ ℝⁿ` and `0 ≤ t₁`,
`∫ t in Ioo t₁ t₂, P({x ∈ Ω | t < |u x|}) = ∫ x in {x ∈ Ω | t₁ < |u x| ≤ t₂}, ‖∇u x‖`. -/
theorem setIntegral_perimeter_setOf_lt_abs_Ioo (hp_top : p ≠ ∞)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p)
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (t₂ : ℝ) :
    ∫ t in Ioo t₁ t₂, (perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < |W1p.value (u : W1p volume Ω p) x|}).toReal =
      ∫ x in {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
          t₁ < |W1p.value (u : W1p volume Ω p) x| ∧
          |W1p.value (u : W1p volume Ω p) x| ≤ t₂},
        ‖W1p.gradient (u : W1p volume Ω p) x‖ := by
  let S := {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
    t₁ < |W1p.value (u : W1p volume Ω p) x| ∧ |W1p.value (u : W1p volume Ω p) x| ≤ t₂}
  have hS_int : IntegrableOn (fun x ↦ ‖W1p.gradient (u : W1p volume Ω p) x‖) S volume :=
    (integrableOn_norm_gradient_of_isBounded hΩ u).mono_set (sep_subset _ _)
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      (integrableOn_perimeter_setOf_lt_abs_Ioo hp_top hΩ u ht₁ t₂).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
      hS_int.aestronglyMeasurable]
  congr 1
  calc ∫⁻ t in Ioo t₁ t₂, ENNReal.ofReal ((perimeter volume ⊤
        {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
          t < |W1p.value (u : W1p volume Ω p) x|}).toReal)
      = ∫⁻ t in Ioo t₁ t₂, perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
          t < |W1p.value (u : W1p volume Ω p) x|} :=
        setLIntegral_congr_fun_ae measurableSet_Ioo (by
          filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1
            (ae_perimeter_setOf_lt_abs_lt_top hp_top hΩ u ht₁ t₂)] with t ht hmem
          exact ENNReal.ofReal_toReal (ht hmem).ne)
    _ = ∫⁻ x in S, ‖W1p.gradient (u : W1p volume Ω p) x‖ₑ :=
        setLIntegral_perimeter_setOf_lt_abs_Ioo hp_top u ht₁
    _ = ∫⁻ x in S, ENNReal.ofReal ‖W1p.gradient (u : W1p volume Ω p) x‖ := by simp [ofReal_norm]

/-- **Fleming–Rishel coarea shell identity for nonnegative functions**: for `a.e.` nonnegative
`u ∈ W^{1,p}_0(Ω)` (`1 ≤ p < ∞`) on bounded open `Ω` and `0 ≤ t₁`,
`∫ t in Ioo t₁ t₂, P({x ∈ Ω | t < u x}) = ∫ x in {x ∈ Ω | t₁ < u x ≤ t₂}, ‖∇u x‖`. -/
theorem setIntegral_perimeter_setOf_lt_Ioo_of_nonneg (hp_top : p ≠ ∞)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p)
    (hu_nn : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.value (u : W1p volume Ω p))
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (t₂ : ℝ) :
    ∫ t in Ioo t₁ t₂, (perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < W1p.value (u : W1p volume Ω p) x}).toReal =
      ∫ x in {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
          t₁ < W1p.value (u : W1p volume Ω p) x ∧
          W1p.value (u : W1p volume Ω p) x ≤ t₂},
        ‖W1p.gradient (u : W1p volume Ω p) x‖ := by
  have hL : ∫ t in Ioo t₁ t₂, (perimeter volume ⊤
      {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < W1p.value (u : W1p volume Ω p) x}).toReal =
      ∫ t in Ioo t₁ t₂, (perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < |W1p.value (u : W1p volume Ω p) x|}).toReal :=
    setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
      rw [perimeter_congr_ae (ae_restrict_of_ae (ae_eq_set_lt_abs_of_nonneg hu_nn t))]
  rw [hL, setIntegral_perimeter_setOf_lt_abs_Ioo hp_top hΩ u ht₁ t₂,
    setIntegral_congr_set (ae_eq_set_shell_abs_of_nonneg hu_nn t₁ t₂).symm]

end CoareaShell

/-! ### 2. Shell Hölder, Distribution-Function Derivative, and Coarea-Perimeter Bounds -/

section ShellHolderAndDeriv

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Volume of the level shell `{x ∈ Ω | t₁ < |u x| ≤ t₂}` equals `μ_u(t₁) - μ_u(t₂)` for
`t₁ ≤ t₂` on a bounded open set `Ω`. -/
theorem measureReal_shell_abs_eq (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω p) {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂) :
    volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t₁ < |W1p.value (u : W1p volume Ω p) x| ∧
        |W1p.value (u : W1p volume Ω p) x| ≤ t₂} =
      distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (W1p.value (u : W1p volume Ω p)) t₁ -
        distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (W1p.value (u : W1p volume Ω p)) t₂ := by
  have hm_u : AEMeasurable (W1p.value (u : W1p volume Ω p)) (volume.restrict Ω) :=
    (Lp.aestronglyMeasurable _).aemeasurable
  let g := hm_u.mk (W1p.value (u : W1p volume Ω p))
  have hsdiff : {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | t₁ < |g x| ∧ |g x| ≤ t₂} =
      {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | t₁ < |g x|} \
        {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | t₂ < |g x|} := by
    ext x; simp only [mem_ofPred_eq, Set.mem_sdiff]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, fun h ↦ h3.not_gt h.2⟩,
      fun ⟨⟨h1, h2⟩, hn⟩ ↦ ⟨h1, h2, not_lt.1 fun h ↦ hn ⟨h1, h⟩⟩⟩
  have hsub : {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | t₂ < |g x|} ⊆
      {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | t₁ < |g x|} := fun _ h ↦
    ⟨h.1, ht₁₂.trans_lt h.2⟩
  rw [measureReal_congr (ae_eq_set_sep_of_ae_eq hm_u.ae_eq_mk (fun r ↦ t₁ < |r| ∧ |r| ≤ t₂)),
    hsdiff, measureReal_sdiff hsub
      (Ω.isOpen.measurableSet.inter (measurableSet_lt measurable_const hm_u.measurable_mk.norm))
      ((measure_mono (sep_subset _ _)).trans_lt hΩ.measure_lt_top).ne,
    ← distributionFun_restrict_eq g t₁, ← distributionFun_restrict_eq g t₂,
    distributionFun_congr_ae (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
      hm_u.ae_eq_mk]

/-- **Shell Hölder / coarea-perimeter lower bound (`1 < p < ∞`)**: for `0 ≤ t₁ ≤ t₂` and
`u ∈ W^{1,p}_0(Ω)` on a bounded open set `Ω ⊆ ℝⁿ`,
`(∫ t in Ioo t₁ t₂, P({t < |u|})) ^ p ≤
(μ_u(t₁) - μ_u(t₂)) ^ (p - 1) * ∫_{t₁ < |u| ≤ t₂} ‖∇u‖ ^ p`. -/
theorem rpow_setIntegral_perimeter_Ioo_le (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    (∫ t in Ioo t₁ t₂, (perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < |W1p.value (u : W1p volume Ω p) x|}).toReal) ^ p.toReal ≤
      (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (W1p.value (u : W1p volume Ω p)) t₁ -
        distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (W1p.value (u : W1p volume Ω p)) t₂) ^ (p.toReal - 1) *
        ∫ x in {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
            t₁ < |W1p.value (u : W1p volume Ω p) x| ∧
            |W1p.value (u : W1p volume Ω p) x| ≤ t₂},
          ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal := by
  let S := {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
    t₁ < |W1p.value (u : W1p volume Ω p) x| ∧ |W1p.value (u : W1p volume Ω p) x| ≤ t₂}
  have hS_sub : S ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) := sep_subset _ _
  have hpr1 : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hp_top hp1
  have hpr0 : 0 < p.toReal := zero_lt_one.trans hpr1
  have hq_pos : 0 < p.toReal - 1 := sub_pos.2 hpr1
  let q : ℝ := p.toReal / (p.toReal - 1)
  have hconj : q.HolderConjugate p.toReal := Real.holderConjugate_iff.2
    ⟨by dsimp only [q]; rw [one_lt_div hq_pos]; linarith,
      by dsimp only [q]; field_simp [hq_pos.ne', hpr0.ne']; ring⟩
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hS_sub).trans_lt hΩ.measure_lt_top).ne
  have hg_mem : MemLp (fun x ↦ ‖W1p.gradient (u : W1p volume Ω p) x‖) (ENNReal.ofReal p.toReal)
      (volume.restrict S) := by
    rw [ENNReal.ofReal_toReal hp_top]
    exact (Lp.memLp (W1p.gradient (u : W1p volume Ω p))).norm.mono_measure
      (Measure.restrict_mono hS_sub le_rfl)
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (.of_forall fun _ ↦ zero_le_one) (.of_forall fun _ ↦ norm_nonneg _) (memLp_const 1) hg_mem
  have hL_eq : ∫ t in Ioo t₁ t₂, (perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < |W1p.value (u : W1p volume Ω p) x|}).toReal =
      ∫ x in S, (1 : ℝ) * ‖W1p.gradient (u : W1p volume Ω p) x‖ := by
    rw [setIntegral_perimeter_setOf_lt_abs_Ioo hp_top hΩ u ht₁ t₂]; simp only [S, one_mul]
  have hA_eq : ∫ x in S, (1 : ℝ) ^ q =
      distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (W1p.value (u : W1p volume Ω p)) t₁ -
        distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (W1p.value (u : W1p volume Ω p)) t₂ := by
    simp only [Real.one_rpow, integral_const, Measure.real_def, MeasurableSet.univ,
      Measure.restrict_apply, univ_inter, smul_eq_mul, mul_one]
    exact measureReal_shell_abs_eq hΩ u ht₁₂
  rw [← hL_eq] at hholder
  have hA_nn : 0 ≤ ∫ x in S, (1 : ℝ) ^ q := integral_nonneg fun _ ↦ Real.rpow_nonneg zero_le_one _
  have hB_nn : 0 ≤ ∫ x in S, ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hrpow := Real.rpow_le_rpow
    (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ ENNReal.toReal_nonneg) hholder hpr0.le
  rw [Real.mul_rpow (Real.rpow_nonneg hA_nn _) (Real.rpow_nonneg hB_nn _), ← Real.rpow_mul hA_nn,
    ← Real.rpow_mul hB_nn, show (1 / q) * p.toReal = p.toReal - 1 by
      dsimp only [q]; field_simp [hq_pos.ne', hpr0.ne'],
    one_div_mul_cancel hpr0.ne', Real.rpow_one, hA_eq] at hrpow
  exact hrpow

/-- **Quadratic (`p = 2`) shell Hölder / coarea-perimeter lower bound**: for `0 ≤ t₁ ≤ t₂` and
`u ∈ W^{1,2}_0(Ω)` on bounded open `Ω ⊆ ℝⁿ`,
`(∫ t in Ioo t₁ t₂, P({t < |u|})) ^ 2 ≤ (μ_u(t₁) - μ_u(t₂)) * ∫_{t₁ < |u| ≤ t₂} ‖∇u‖ ^ 2`. -/
theorem sq_setIntegral_perimeter_Ioo_le
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    (∫ t in Ioo t₁ t₂, (perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < |W1p.value (u : W1p volume Ω 2) x|}).toReal) ^ 2 ≤
      (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (W1p.value (u : W1p volume Ω 2)) t₁ -
        distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (W1p.value (u : W1p volume Ω 2)) t₂) *
        ∫ x in {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
            t₁ < |W1p.value (u : W1p volume Ω 2) x| ∧
            |W1p.value (u : W1p volume Ω 2) x| ≤ t₂},
          ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have h := rpow_setIntegral_perimeter_Ioo_le (by norm_num : (1 : ℝ≥0∞) < 2)
    (by decide : (2 : ℝ≥0∞) ≠ ∞) hΩ u ht₁ ht₁₂
  simpa [show (2 : ℝ≥0∞).toReal = 2 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num] using h

/-- **Shell Hölder / coarea-perimeter lower bound for nonnegative functions (`1 < p < ∞`)**:
for `a.e.` nonnegative `u ∈ W^{1,p}_0(Ω)` on bounded open `Ω` and `0 ≤ t₁ ≤ t₂`,
`(∫ t in Ioo t₁ t₂, P({t < u})) ^ p ≤ (μ_u(t₁) - μ_u(t₂)) ^ (p - 1) * ∫_{t₁ < u ≤ t₂} ‖∇u‖ ^ p`. -/
theorem rpow_setIntegral_perimeter_Ioo_le_of_nonneg (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p)
    (hu_nn : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.value (u : W1p volume Ω p))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    (∫ t in Ioo t₁ t₂, (perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < W1p.value (u : W1p volume Ω p) x}).toReal) ^ p.toReal ≤
      (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (W1p.value (u : W1p volume Ω p)) t₁ -
        distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (W1p.value (u : W1p volume Ω p)) t₂) ^ (p.toReal - 1) *
        ∫ x in {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
            t₁ < W1p.value (u : W1p volume Ω p) x ∧
            W1p.value (u : W1p volume Ω p) x ≤ t₂},
          ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal := by
  have hL : ∫ t in Ioo t₁ t₂, (perimeter volume ⊤
      {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < W1p.value (u : W1p volume Ω p) x}).toReal =
      ∫ t in Ioo t₁ t₂, (perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < |W1p.value (u : W1p volume Ω p) x|}).toReal :=
    setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
      rw [perimeter_congr_ae (ae_restrict_of_ae (ae_eq_set_lt_abs_of_nonneg hu_nn t))]
  rw [hL, setIntegral_congr_set (ae_eq_set_shell_abs_of_nonneg hu_nn t₁ t₂)]
  exact rpow_setIntegral_perimeter_Ioo_le hp1 hp_top hΩ u ht₁ ht₁₂

/-- **Quadratic (`p = 2`) shell Hölder lower bound for nonnegative functions**. -/
theorem sq_setIntegral_perimeter_Ioo_le_of_nonneg
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2)
    (hu_nn : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.value (u : W1p volume Ω 2))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    (∫ t in Ioo t₁ t₂, (perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < W1p.value (u : W1p volume Ω 2) x}).toReal) ^ 2 ≤
      (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (W1p.value (u : W1p volume Ω 2)) t₁ -
        distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (W1p.value (u : W1p volume Ω 2)) t₂) *
        ∫ x in {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
            t₁ < W1p.value (u : W1p volume Ω 2) x ∧
            W1p.value (u : W1p volume Ω 2) x ≤ t₂},
          ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have h := rpow_setIntegral_perimeter_Ioo_le_of_nonneg (by norm_num : (1 : ℝ≥0∞) < 2)
    (by decide : (2 : ℝ≥0∞) ≠ ∞) hΩ u hu_nn ht₁ ht₁₂
  simpa [show (2 : ℝ≥0∞).toReal = 2 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num] using h

private lemma antitone_neg_distributionFun (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω p) :
    Monotone (fun t ↦ -distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (⇑(W1p.value (u : W1p volume Ω p))) t) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  exact fun _ _ h ↦ neg_le_neg (antitone_distributionFun _ _ h)

private lemma ae_neg_deriv_distributionFun_eq_rnDeriv
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p) :
    ∀ᵐ t : ℝ,
      HasDerivAt (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (W1p.value (u : W1p volume Ω p)))
        (-((antitone_neg_distributionFun hΩ u).stieltjesFunction.measure.rnDeriv volume t).toReal)
        t :=
  (antitone_neg_distributionFun hΩ u).ae_hasDerivAt.mono fun _ ht ↦
    ht.neg.congr_of_eventuallyEq (.of_forall fun _ ↦ (neg_neg _).symm)

/-- The distribution function `μ_u(t) := volume.real {x ∈ Ω | t < |u x|}` of a Sobolev function
`u ∈ W^{1,p}_0(Ω)` on a bounded open set `Ω ⊆ ℝⁿ` is differentiable almost everywhere on `ℝ`
with nonpositive derivative (`deriv μ_u t ≤ 0`). -/
theorem ae_hasDerivAt_distributionFun
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p) :
    ∀ᵐ t : ℝ,
      HasDerivAt
          (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
            (W1p.value (u : W1p volume Ω p)))
          (deriv (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
            (W1p.value (u : W1p volume Ω p))) t) t ∧
        deriv (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (W1p.value (u : W1p volume Ω p))) t ≤ 0 :=
  (ae_neg_deriv_distributionFun_eq_rnDeriv hΩ u).mono fun _ ht ↦
    ⟨ht.deriv ▸ ht, by rw [ht.deriv]; exact neg_nonpos.2 ENNReal.toReal_nonneg⟩

/-- The derivative `deriv μ_u t` of the distribution function is everywhere nonpositive. -/
theorem deriv_distributionFun_nonpos
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p) (t : ℝ) :
    deriv (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (W1p.value (u : W1p volume Ω p))) t ≤ 0 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  by_cases hd : DifferentiableAt ℝ (distributionFun (volume.restrict
      (Ω : Set (EuclideanSpace ℝ (Fin n)))) (W1p.value (u : W1p volume Ω p))) t
  · refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt).mono_left
      (nhdsGT_le_nhdsNE t)) ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : t < y)
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (antitone_distributionFun _ _ hy.le))
      (sub_pos.2 hy).le
  · rw [deriv_zero_of_not_differentiableAt hd]

private lemma stieltjes_neg_distributionFun_apply
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p) :
    ⇑(antitone_neg_distributionFun hΩ u).stieltjesFunction = fun t ↦
      -distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (⇑(W1p.value (u : W1p volume Ω p))) t := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  ext t
  exact (continuousWithinAt_distributionFun_Ici _ _ t).neg.rightLim_eq

private lemma isFiniteMeasure_stieltjes_neg_distributionFun
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p) :
    IsFiniteMeasure (antitone_neg_distributionFun hΩ u).stieltjesFunction.measure := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hU : (univ : Set ℝ) = ⋃ k : ℕ, Ioc (-(k : ℝ)) (k : ℝ) := by
    ext t; simp only [mem_univ, mem_iUnion, mem_Ioc, true_iff]
    obtain ⟨k, _⟩ := exists_nat_ge |t|
    exact ⟨k + 1, by push_cast; linarith [neg_abs_le t], by push_cast; linarith [le_abs_self t]⟩
  have hm : Monotone (fun k : ℕ ↦ Ioc (-(k : ℝ)) (k : ℝ)) := fun _ _ hij ↦
    Ioc_subset_Ioc (neg_le_neg (Nat.cast_le.2 hij)) (Nat.cast_le.2 hij)
  refine ⟨?_⟩
  rw [hU, hm.measure_iUnion]
  refine (iSup_le fun k ↦ ?_).trans_lt (ENNReal.ofReal_lt_top
    (r := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))))
  rw [(antitone_neg_distributionFun hΩ u).stieltjesFunction.measure_Ioc,
    stieltjes_neg_distributionFun_apply hΩ u]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := distributionFun_nonneg (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (⇑(W1p.value (u : W1p volume Ω p))) (k : ℝ)
  have h2 := distributionFun_le_measureReal_univ (volume.restrict
    (Ω : Set (EuclideanSpace ℝ (Fin n)))) (⇑(W1p.value (u : W1p volume Ω p))) (-(k : ℝ))
  rw [Measure.real_def, Measure.restrict_apply' Ω.isOpen.measurableSet, univ_inter] at h2
  dsimp only; rw [Measure.real_def]; linarith

private lemma neg_deriv_distributionFun_ae_eq_rnDeriv
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p) :
    (fun t ↦ -deriv (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (W1p.value (u : W1p volume Ω p))) t) =ᵐ[volume]
      fun t ↦ ((antitone_neg_distributionFun hΩ u).stieltjesFunction.measure.rnDeriv
        volume t).toReal :=
  (ae_neg_deriv_distributionFun_eq_rnDeriv hΩ u).mono fun _ ht ↦ by
    dsimp only; rw [ht.deriv, neg_neg]

/-- Total variation bound on the negative derivative of `μ_u`: `-deriv μ_u` is integrable on `ℝ`. -/
theorem integrable_neg_deriv_distributionFun
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p) :
    Integrable (fun t ↦ -deriv (distributionFun (volume.restrict
      (Ω : Set (EuclideanSpace ℝ (Fin n)))) (W1p.value (u : W1p volume Ω p))) t) volume := by
  let M : Measure ℝ := (antitone_neg_distributionFun hΩ u).stieltjesFunction.measure
  have hM_fin := isFiniteMeasure_stieltjes_neg_distributionFun hΩ u
  refine (integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv M volume).aemeasurable
    (lt_of_le_of_lt ?_ (measure_lt_top M univ)).ne).congr
      (neg_deriv_distributionFun_ae_eq_rnDeriv hΩ u).symm
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
  exact Measure.withDensity_rnDeriv_le M volume univ

/-- Integrating `-deriv μ_u` over `(t₁, t₂)` (`t₁ ≤ t₂`) is bounded above by `μ_u(t₁) - μ_u(t₂)`. -/
theorem setIntegral_neg_deriv_distributionFun_le
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p)
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂) :
    ∫ t in Ioo t₁ t₂, -deriv (distributionFun (volume.restrict
      (Ω : Set (EuclideanSpace ℝ (Fin n)))) (W1p.value (u : W1p volume Ω p))) t ≤
      distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (W1p.value (u : W1p volume Ω p)) t₁ -
        distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (W1p.value (u : W1p volume Ω p)) t₂ := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hmono := antitone_neg_distributionFun hΩ u
  let M : Measure ℝ := hmono.stieltjesFunction.measure
  have hM_fin := isFiniteMeasure_stieltjes_neg_distributionFun hΩ u
  have hM_eq : M.real (Ioc t₁ t₂) =
      distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (W1p.value (u : W1p volume Ω p)) t₁ -
        distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (W1p.value (u : W1p volume Ω p)) t₂ := by
    rw [Measure.real_def, hmono.stieltjesFunction.measure_Ioc,
      stieltjes_neg_distributionFun_apply hΩ u, ENNReal.toReal_ofReal (by
        linarith [antitone_distributionFun (volume.restrict (Ω : Set _))
          (⇑(W1p.value (u : W1p volume Ω p))) ht₁₂])]
    ring
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
    integral_congr_ae (ae_restrict_of_ae (neg_deriv_distributionFun_ae_eq_rnDeriv hΩ u)),
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      (Measure.integrableOn_toReal_rnDeriv (measure_ne_top M _)).aestronglyMeasurable,
    ← hM_eq, Measure.real_def]
  exact ENNReal.toReal_mono (measure_ne_top M _) (by
    calc ∫⁻ t in Ioc t₁ t₂, ENNReal.ofReal (M.rnDeriv volume t).toReal
        ≤ ∫⁻ t in Ioc t₁ t₂, M.rnDeriv volume t :=
          setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ ENNReal.ofReal_toReal_le
      _ = volume.withDensity (M.rnDeriv volume) (Ioc t₁ t₂) :=
          (withDensity_apply _ measurableSet_Ioc).symm
      _ ≤ M (Ioc t₁ t₂) := Measure.withDensity_rnDeriv_le M volume _)

private def gradRpowPushforward (u : W1p0 volume Ω p) : Measure ℝ :=
  let hm_u : AEMeasurable (W1p.value (u : W1p volume Ω p)) (volume.restrict Ω) :=
    (Lp.aestronglyMeasurable _).aemeasurable
  ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).withDensity
    (fun x ↦ ENNReal.ofReal (‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal))).map
    (fun x ↦ |hm_u.mk (W1p.value (u : W1p volume Ω p)) x|)

private lemma isFiniteMeasure_gradRpowPushforward (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : W1p0 volume Ω p) : IsFiniteMeasure (gradRpowPushforward u) := by
  have hpr0 : 0 < p.toReal :=
    zero_lt_one.trans (by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hp_top hp1)
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hm_u : AEMeasurable (W1p.value (u : W1p volume Ω p)) (volume.restrict Ω) :=
    (Lp.aestronglyMeasurable _).aemeasurable
  have hw_int : ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ENNReal.ofReal (‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal) ≠ ∞ := by
    have hpow : (fun x ↦ ENNReal.ofReal (‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal)) =
        fun x ↦ ‖W1p.gradient (u : W1p volume Ω p) x‖ₑ ^ p.toReal := by
      ext x; simp only [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpr0.le]
    rw [hpow]
    have hlt := (Lp.memLp (W1p.gradient (u : W1p volume Ω p))).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable _)] at hlt
    intro htop; rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.2 hpr0)] at hlt; exact hlt.ne rfl
  let hm_abs : Measurable (fun x ↦ |hm_u.mk (W1p.value (u : W1p volume Ω p)) x|) :=
    continuous_abs.measurable.comp hm_u.measurable_mk
  refine ⟨?_⟩
  rw [gradRpowPushforward, Measure.map_apply hm_abs MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact hw_int.lt_top

private lemma gradRpowPushforward_real_eq (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : W1p0 volume Ω p) {A : Set ℝ} (hAm : MeasurableSet A) :
    (gradRpowPushforward u).real A =
      ∫ x in {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
          |W1p.value (u : W1p volume Ω p) x| ∈ A},
        ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hm_u : AEMeasurable (W1p.value (u : W1p volume Ω p)) (volume.restrict Ω) :=
    (Lp.aestronglyMeasurable _).aemeasurable
  let g := hm_u.mk (W1p.value (u : W1p volume Ω p))
  have hg_abs_m : Measurable (fun x ↦ |g x|) := continuous_abs.measurable.comp hm_u.measurable_mk
  let S := {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | |W1p.value (u : W1p volume Ω p) x| ∈ A}
  have hS_sub : S ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) := sep_subset _ _
  have hS_int :=
    ((Lp.memLp (W1p.gradient (u : W1p volume Ω p))).integrable_norm_rpow hp0 hp_top).mono_measure
      (Measure.restrict_mono hS_sub le_rfl)
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    hS_int.aestronglyMeasurable, Measure.real_def]
  congr 1
  rw [gradRpowPushforward, Measure.map_apply hg_abs_m hAm, withDensity_apply _ (hg_abs_m hAm),
    Measure.restrict_restrict (hg_abs_m hAm), inter_comm ((fun x ↦ |g x|) ⁻¹' A)]
  exact setLIntegral_congr (ae_eq_set_sep_of_ae_eq hm_u.ae_eq_mk.symm (fun r ↦ |r| ∈ A))

private lemma ae_perimeter_rpow_le_neg_deriv_mul_rnDeriv (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p) :
    ∀ᵐ t ∂volume.restrict (Ioi 0),
      (perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
          t < |W1p.value (u : W1p volume Ω p) x|}).toReal ^ p.toReal ≤
        (-deriv (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (W1p.value (u : W1p volume Ω p))) t) ^ (p.toReal - 1) *
          ((gradRpowPushforward u).rnDeriv volume t).toReal := by
  have hpr1 : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hp_top hp1
  have hpr0 : 0 < p.toReal := zero_lt_one.trans hpr1
  have hν_fin := isFiniteMeasure_gradRpowPushforward hp1 hp_top u
  let P_fn : ℝ → ℝ := fun t ↦ (perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
    t < |W1p.value (u : W1p volume Ω p) x|}).toReal
  let μu := distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (⇑(W1p.value (u : W1p volume Ω p)))
  have hL_ae : ∀ᵐ t ∂volume.restrict (Ioi 0),
      Tendsto (fun y ↦ (∫ r in Ioo t y, P_fn r) / (y - t)) (𝓝[>] t) (𝓝 (P_fn t)) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    have hcov : ∀ k : ℕ, ∀ᵐ t, t ∈ Ioo 0 ((k : ℝ) + 1) →
        Tendsto (fun y ↦ (∫ r in Ioo t y, P_fn r) / (y - t)) (𝓝[>] t) (𝓝 (P_fn t)) := fun k ↦ by
      have hint : IntervalIntegrable P_fn volume 0 ((k : ℝ) + 1) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).2
          (integrableOn_perimeter_setOf_lt_abs_Ioo hp_top hΩ u le_rfl ((k : ℝ) + 1))
      filter_upwards [hint.ae_hasDerivAt_integral] with t ht hmem
      have hk_mem : t ∈ uIcc (0 : ℝ) ((k : ℝ) + 1) :=
        (uIcc_of_le (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)) ▸ Ioo_subset_Icc_self hmem
      refine ((hasDerivAt_iff_tendsto_slope.1 (ht hk_mem 0 left_mem_uIcc)).mono_left
        (nhdsGT_le_nhdsNE t)).congr' ?_
      filter_upwards [eventually_nhdsWithin_iff.2 (Filter.Eventually.mono (Iio_mem_nhds hmem.2)
        fun y hy ht_lt ↦ (⟨ht_lt, hy⟩ : y ∈ Ioo t ((k : ℝ) + 1)))] with y hy
      have hy_mem : y ∈ uIcc (0 : ℝ) ((k : ℝ) + 1) :=
        (uIcc_of_le (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)) ▸
          ⟨(hmem.1.trans hy.1).le, hy.2.le⟩
      have hsub := intervalIntegral.integral_interval_sub_left
        (hint.mono_set (uIcc_subset_uIcc_left hy_mem))
        (hint.mono_set (uIcc_subset_uIcc_left hk_mem))
      rw [slope_def_field, hsub, intervalIntegral.integral_of_le hy.1.le,
        setIntegral_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_all_iff.2 hcov] with t ht ht_pos
    obtain ⟨k, hk⟩ := exists_nat_gt t
    exact ht k ⟨ht_pos, by linarith⟩
  have hμ_ae : ∀ᵐ t ∂volume.restrict (Ioi 0),
      Tendsto (fun y ↦ (μu t - μu y) / (y - t)) (𝓝[>] t) (𝓝 (-deriv μu t)) :=
    ae_restrict_of_ae ((ae_hasDerivAt_distributionFun hΩ u).mono fun t ⟨ht, _⟩ ↦
      (((hasDerivAt_iff_tendsto_slope.1 ht).mono_left (nhdsGT_le_nhdsNE t)).neg).congr
        fun y ↦ by change -(slope μu t y) = (μu t - μu y) / (y - t); rw [slope_def_field]; ring)
  have hν_ae : ∀ᵐ t ∂volume.restrict (Ioi 0),
      Tendsto (fun y ↦ (gradRpowPushforward u).real (Icc t y) / (y - t))
        (𝓝[>] t) (𝓝 ((gradRpowPushforward u).rnDeriv volume t).toReal) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [(IsUnifLocDoublingMeasure.vitaliFamily volume 1).ae_tendsto_rnDeriv
        (gradRpowPushforward u),
      Measure.rnDeriv_ne_top (gradRpowPushforward u) volume] with t ht htop
    refine ((ENNReal.tendsto_toReal htop).comp
      (ht.comp (Real.tendsto_Icc_vitaliFamily_right t))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : t < y)
    dsimp only [Function.comp_apply]
    rw [ENNReal.toReal_div, ← Measure.real_def, ← Measure.real_def,
      Real.volume_real_Icc, max_eq_left (sub_nonneg.2 hy.le)]
  filter_upwards [hL_ae, hμ_ae, hν_ae, ae_restrict_mem measurableSet_Ioi] with t hL hμ hν ht_pos
  refine le_of_tendsto_of_tendsto
    (((Real.continuousAt_rpow_const _ _ (Or.inr hpr0.le)).tendsto).comp hL)
    ((((Real.continuousAt_rpow_const _ _ (Or.inr (sub_pos.2 hpr1).le)).tendsto).comp hμ).mul hν)
    ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : t < y)
  have hsub_pos : 0 < y - t := sub_pos.2 hy
  have hA_nn : 0 ≤ ∫ r in Ioo t y, P_fn r :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ ENNReal.toReal_nonneg
  have hB_nn : 0 ≤ μu t - μu y := by
    have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
    exact sub_nonneg.2 (antitone_distributionFun _ _ hy.le)
  have hS_eq : ∫ x in {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < |W1p.value (u : W1p volume Ω p) x| ∧
        |W1p.value (u : W1p volume Ω p) x| ≤ y},
        ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal =
      (gradRpowPushforward u).real (Ioc t y) := by
    simpa only [mem_Ioc] using (gradRpowPushforward_real_eq hp1 hp_top u measurableSet_Ioc).symm
  have hpow_split : (y - t) ^ (p.toReal - 1) * (y - t) = (y - t) ^ p.toReal := by
    conv_lhs => rhs; rw [← Real.rpow_one (y - t)]
    rw [← Real.rpow_add hsub_pos, sub_add_cancel]
  dsimp only [Function.comp_apply]
  rw [Real.div_rpow hA_nn hsub_pos.le, Real.div_rpow hB_nn hsub_pos.le,
    div_mul_div_comm, hpow_split, div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos hsub_pos _)]
  exact (rpow_setIntegral_perimeter_Ioo_le hp1 hp_top hΩ u (le_of_lt ht_pos) hy.le).trans
    (mul_le_mul_of_nonneg_left (hS_eq ▸ measureReal_mono Ioc_subset_Icc_self)
      (Real.rpow_nonneg hB_nn _))

/-- Almost everywhere on `(0, ∞)`, strictly positive superlevel perimeter forces `-deriv μ_u t > 0`.
Equivalently, wherever `-deriv μ_u t = 0`, the superlevel perimeter vanishes a.e. -/
theorem ae_neg_deriv_distributionFun_pos_of_perimeter_pos (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p) :
    ∀ᵐ t ∂volume.restrict (Ioi 0),
      0 < (perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < |W1p.value (u : W1p volume Ω p) x|}).toReal →
        0 < -deriv (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (W1p.value (u : W1p volume Ω p))) t := by
  have hpr1 : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hp_top hp1
  have hpr0 : 0 < p.toReal := zero_lt_one.trans hpr1
  filter_upwards [ae_perimeter_rpow_le_neg_deriv_mul_rnDeriv hp1 hp_top hΩ u] with t ht hP
  have hnn : 0 ≤ -deriv (distributionFun (volume.restrict
      (Ω : Set (EuclideanSpace ℝ (Fin n)))) (W1p.value (u : W1p volume Ω p))) t :=
    neg_nonneg.2 (deriv_distributionFun_nonpos hΩ u t)
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  have hpow : (perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
      t < |W1p.value (u : W1p volume Ω p) x|}).toReal ^ p.toReal ≤ 0 := by
    simpa [← h0, Real.zero_rpow (sub_pos.2 hpr1).ne'] using ht
  exact hpow.not_gt (Real.rpow_pos_of_pos hP _)

/-- Pointwise a.e. bound on `(0, ∞)` and integral coarea-derivative bound for `1 < p < ∞`:
on any measurable `A ⊆ Ioi 0`, `t ↦ P({x ∈ Ω | t < |u x|})^p / (-deriv μ_u t)^(p - 1)` is
integrable on `A` and its integral is at most `∫_{x ∈ Ω, |u x| ∈ A} ‖∇u x‖^p`. -/
theorem integrableOn_perimeter_rpow_div_neg_deriv_distributionFun (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p)
    {A : Set ℝ} (hAm : MeasurableSet A) (hA : A ⊆ Ioi 0) :
    IntegrableOn (fun t ↦ (perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < |W1p.value (u : W1p volume Ω p) x|}).toReal ^ p.toReal /
      (-deriv (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (W1p.value (u : W1p volume Ω p))) t) ^ (p.toReal - 1)) A volume ∧
    ∫ t in A, (perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < |W1p.value (u : W1p volume Ω p) x|}).toReal ^ p.toReal /
      (-deriv (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (W1p.value (u : W1p volume Ω p))) t) ^ (p.toReal - 1) ≤
      ∫ x in {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
          |W1p.value (u : W1p volume Ω p) x| ∈ A},
        ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal := by
  have hpr1 : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hp_top hp1
  have hpr0 : 0 < p.toReal := zero_lt_one.trans hpr1
  let ν : Measure ℝ := gradRpowPushforward u
  have hν_fin := isFiniteMeasure_gradRpowPushforward hp1 hp_top u
  have hrn_int : Integrable (fun t ↦ (ν.rnDeriv volume t).toReal) volume := by
    refine integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv ν volume).aemeasurable
      (lt_of_le_of_lt ?_ (measure_lt_top ν univ)).ne
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
    exact Measure.withDensity_rnDeriv_le ν volume univ
  let F : ℝ → ℝ := fun t ↦ (perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
      t < |W1p.value (u : W1p volume Ω p) x|}).toReal ^ p.toReal /
    (-deriv (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (W1p.value (u : W1p volume Ω p))) t) ^ (p.toReal - 1)
  have hF_meas : AEStronglyMeasurable F (volume.restrict A) :=
    ((((aemeasurable_perimeter_setOf_lt_abs_Ioi u).ennreal_toReal).mono_measure
        (Measure.restrict_mono hA le_rfl)).pow_const p.toReal |>.div
      (((integrable_neg_deriv_distributionFun hΩ u).aestronglyMeasurable.aemeasurable.mono_measure
        Measure.restrict_le_self).pow_const (p.toReal - 1))).aestronglyMeasurable
  have hF_ae : ∀ᵐ t ∂volume.restrict A, F t ≤ (ν.rnDeriv volume t).toReal := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hA
      (ae_perimeter_rpow_le_neg_deriv_mul_rnDeriv hp1 hp_top hΩ u)] with t ht
    dsimp only [F]
    have hD_nn : 0 ≤ -deriv (distributionFun (volume.restrict
        (Ω : Set (EuclideanSpace ℝ (Fin n)))) (W1p.value (u : W1p volume Ω p))) t :=
      neg_nonneg.2 (deriv_distributionFun_nonpos hΩ u t)
    rcases eq_or_lt_of_le hD_nn with hD0 | hDpos
    · have hpow0 : (perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
          t < |W1p.value (u : W1p volume Ω p) x|}).toReal ^ p.toReal ≤ 0 := by
        simpa [← hD0, Real.zero_rpow (sub_pos.2 hpr1).ne'] using ht
      have hP0 := (Real.rpow_eq_zero ENNReal.toReal_nonneg hpr0.ne').1
        (le_antisymm hpow0 (Real.rpow_nonneg ENNReal.toReal_nonneg _))
      rw [hP0, Real.zero_rpow hpr0.ne', zero_div]; exact ENNReal.toReal_nonneg
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos hDpos _)).2 (by simpa [mul_comm] using ht)
  have hF_int : IntegrableOn F A volume := hrn_int.integrableOn.mono' hF_meas (hF_ae.mono fun t ht ↦
    by rwa [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg (neg_nonneg.2 (deriv_distributionFun_nonpos hΩ u t)) _))])
  refine ⟨hF_int, (integral_mono_ae hF_int hrn_int.integrableOn hF_ae).trans ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    hrn_int.integrableOn.aestronglyMeasurable, ← gradRpowPushforward_real_eq hp1 hp_top u hAm,
    Measure.real_def]
  exact ENNReal.toReal_mono (measure_ne_top ν A) (by
    calc ∫⁻ t in A, ENNReal.ofReal (ν.rnDeriv volume t).toReal
        ≤ ∫⁻ t in A, ν.rnDeriv volume t :=
          setLIntegral_mono' hAm fun _ _ ↦ ENNReal.ofReal_toReal_le
      _ = volume.withDensity (ν.rnDeriv volume) A := (withDensity_apply _ hAm).symm
      _ ≤ ν A := Measure.withDensity_rnDeriv_le ν volume A)

/-- Integral coarea-derivative inequality (`1 < p < ∞`) on any measurable `A ⊆ Ioi 0`:
`∫ t in A, P({t < |u|})^p / (-deriv μ_u t)^(p - 1) ≤ ∫_{x ∈ Ω, |u x| ∈ A} ‖∇u x‖^p`. -/
theorem setIntegral_perimeter_rpow_div_neg_deriv_distributionFun_le (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p)
    {A : Set ℝ} (hAm : MeasurableSet A) (hA : A ⊆ Ioi 0) :
    ∫ t in A, (perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < |W1p.value (u : W1p volume Ω p) x|}).toReal ^ p.toReal /
      (-deriv (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (W1p.value (u : W1p volume Ω p))) t) ^ (p.toReal - 1) ≤
      ∫ x in {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
          |W1p.value (u : W1p volume Ω p) x| ∈ A},
        ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal :=
  (integrableOn_perimeter_rpow_div_neg_deriv_distributionFun hp1 hp_top hΩ u hAm hA).2

/-- Integral coarea-derivative inequality for `a.e.` nonnegative `u ∈ W^{1,p}_0(Ω)` (`1 < p < ∞`)
on any measurable `A ⊆ Ioi 0`. -/
theorem setIntegral_perimeter_rpow_div_neg_deriv_distributionFun_le_of_nonneg
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω p)
    (hu_nn : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.value (u : W1p volume Ω p))
    {A : Set ℝ} (hAm : MeasurableSet A) (hA : A ⊆ Ioi 0) :
    ∫ t in A, (perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < W1p.value (u : W1p volume Ω p) x}).toReal ^ p.toReal /
      (-deriv (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (W1p.value (u : W1p volume Ω p))) t) ^ (p.toReal - 1) ≤
      ∫ x in {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
          W1p.value (u : W1p volume Ω p) x ∈ A},
        ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal := by
  have hL : ∫ t in A, (perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < W1p.value (u : W1p volume Ω p) x}).toReal ^ p.toReal /
      (-deriv (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (W1p.value (u : W1p volume Ω p))) t) ^ (p.toReal - 1) =
      ∫ t in A, (perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < |W1p.value (u : W1p volume Ω p) x|}).toReal ^ p.toReal /
      (-deriv (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (W1p.value (u : W1p volume Ω p))) t) ^ (p.toReal - 1) :=
    setIntegral_congr_fun hAm fun t _ ↦ by
      rw [perimeter_congr_ae (ae_restrict_of_ae (ae_eq_set_lt_abs_of_nonneg hu_nn t))]
  rw [hL, setIntegral_congr_set (ae_eq_set_mem_abs_of_nonneg hu_nn A)]
  exact setIntegral_perimeter_rpow_div_neg_deriv_distributionFun_le hp1 hp_top hΩ u hAm hA

end ShellHolderAndDeriv

/-! ### 3. Measure Comparison, Polar Integration, and Radial Spherical Averages -/

section RadialAndMeasureHelpers

/-- If a finite measure `σ` on `ℝ` satisfies `σ (Ioc a b) ≤ volume (Ioc a b)` for all `a ≤ b`,
then `σ ≤ volume`. -/
theorem measure_le_volume_of_Ioc_le {σ : Measure ℝ} [IsFiniteMeasure σ]
    (hIoc : ∀ a b : ℝ, a ≤ b → σ (Ioc a b) ≤ volume (Ioc a b)) : σ ≤ volume := by
  let f : ℝ → ℝ := fun t ↦ σ.real (Iic t)
  have hdiff_eq : ∀ {a b : ℝ}, a ≤ b → f b - f a = σ.real (Ioc a b) := fun {a b} hab ↦ by
    dsimp only [f]
    have hdisj : Disjoint (Iic a) (Ioc a b) := disjoint_left.2 fun _ hx1 hx2 ↦ hx2.1.not_ge hx1
    have hsub : σ (Iic b) = σ (Iic a) + σ (Ioc a b) := by
      rw [← measure_union hdisj measurableSet_Ioc, Iic_union_Ioc_eq_Iic hab]
    have hreal := congrArg ENNReal.toReal hsub
    rw [ENNReal.toReal_add (measure_ne_top σ _) (measure_ne_top σ _)] at hreal
    change σ.real (Iic b) = σ.real (Iic a) + σ.real (Ioc a b) at hreal
    linarith
  have hf_diff : ∀ {a b : ℝ}, a ≤ b → 0 ≤ f b - f a ∧ f b - f a ≤ b - a := fun {a b} hab ↦ by
    rw [hdiff_eq hab]
    refine ⟨measureReal_nonneg, ?_⟩
    have hle := hIoc a b hab
    rw [Real.volume_Ioc] at hle
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (sub_nonneg.2 hab))
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun x ↦
    Metric.tendsto_nhds.2 fun ε hε ↦ eventually_nhds_iff.2 ⟨Ioo (x - ε) (x + ε), fun y hy ↦ by
      rw [Real.dist_eq]
      rcases le_total x y with hxy | hyx
      · obtain ⟨h0, _⟩ := hf_diff hxy; rw [abs_of_nonneg h0]; linarith [hy.2]
      · obtain ⟨h0, _⟩ := hf_diff hyx; rw [abs_sub_comm, abs_of_nonneg h0]; linarith [hy.1],
      isOpen_Ioo, ⟨sub_lt_self x hε, lt_add_of_pos_right x hε⟩⟩
  let g_st : StieltjesFunction ℝ :=
    { toFun := fun t ↦ t - f t
      mono' := fun a b hab ↦ by linarith [(hf_diff hab).2]
      right_continuous' := fun x ↦ (continuousAt_id.sub hf_cont.continuousAt).continuousWithinAt }
  have hg_cont : Continuous g_st := continuous_id.sub hf_cont
  have hsing : ∀ a : ℝ, σ {a} = 0 := fun a ↦ by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
    rw [zero_add]
    refine (measure_mono (singleton_subset_iff.2 (mem_Ioc.2 ⟨sub_lt_self a hε, le_rfl⟩))).trans
      ((hIoc (a - (ε : ℝ)) a (sub_le_self a hε.le)).trans_eq ?_)
    rw [Real.volume_Ioc, sub_sub_cancel, ENNReal.ofReal_coe_nnreal]
  have hsum : σ + g_st.measure = volume := by
    refine Measure.ext_of_Icc' (σ + g_st.measure) volume (fun a b _ ↦
      (ENNReal.add_lt_top.2 ⟨measure_lt_top σ _, measure_Icc_lt_top⟩).ne) (fun a b hab ↦ ?_)
    have hσ_Icc : σ (Icc a b) = ENNReal.ofReal (f b - f a) := by
      rw [← Ioc_union_left hab, measure_union (disjoint_singleton_right.2 left_notMem_Ioc)
        (measurableSet_singleton a), hsing a, add_zero, hdiff_eq hab, Measure.real_def,
        ENNReal.ofReal_toReal (measure_ne_top σ _)]
    have hg_Icc : g_st.measure (Icc a b) = ENNReal.ofReal (g_st b - g_st a) := by
      rw [StieltjesFunction.measure_Icc, hg_cont.continuousAt.continuousWithinAt.leftLim_eq]
    rw [add_apply, hσ_Icc, hg_Icc,
      ← ENNReal.ofReal_add (hf_diff hab).1 (sub_nonneg.2 (g_st.mono hab)), Real.volume_Icc]
    congr 1; change (f b - f a) + ((b - f b) - (a - f a)) = b - a; ring
  intro s; rw [← hsum, add_apply]; exact le_self_add

/-- Any two functions equal a.e. on `(0, ∞)` agree at some point of every nonempty
`(a, b) ⊆ (0, ∞)`. -/
theorem exists_mem_Ioo_ae_eq {β : Type*} {f g : ℝ → β} {a b : ℝ} (hab : a < b)
    (hI : Ioo a b ⊆ Ioi 0) (hae : f =ᵐ[volume.restrict (Ioi 0)] g) :
    ∃ s ∈ Ioo a b, f s = g s := by
  by_contra hnone
  push Not at hnone
  have h0 : volume (Ioo a b) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1 hae] with s hs hsI
    exact hnone s hsI (hs (hI hsI))
  have hne : volume (Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
  exact hne h0

/-- A nonnegative continuous function on `(0, ∞)` vanishing on `[R, ∞)` that agrees a.e. with an
antitone function on `(0, ∞)` is everywhere antitone on `(0, ∞)`. -/
theorem antitoneOn_of_continuousOn_ae_eq {v g₀ : ℝ → ℝ} {R : ℝ}
    (hv_cont : ContinuousOn v (Ioi 0)) (hv_nn : ∀ r, 0 ≤ v r) (hv_zero : ∀ r, R ≤ r → v r = 0)
    (hg₀_anti : AntitoneOn g₀ (Ioi 0)) (hae : v =ᵐ[volume.restrict (Ioi 0)] g₀) :
    AntitoneOn v (Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  rcases le_or_gt R r₂ with hRr₂ | _
  · rw [hv_zero r₂ hRr₂]; exact hv_nn r₁
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  let δ : ℕ → ℝ := fun k ↦ min ((r₂ - r₁) / 3) (1 / ((k : ℝ) + 1))
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ lt_min (by linarith) (by positivity)
  have hxy : ∀ k : ℕ, ∃ x y : ℝ, x ∈ Ioo r₁ (r₁ + δ k) ∧ y ∈ Ioo (r₂ - δ k) r₂ ∧
      v x = g₀ x ∧ v y = g₀ y := fun k ↦ by
    have hδ_le : δ k ≤ (r₂ - r₁) / 3 := min_le_left _ _
    obtain ⟨x, hxI, hxv⟩ := exists_mem_Ioo_ae_eq (lt_add_of_pos_right r₁ (hδ_pos k))
      (fun s hs ↦ hr₁.trans hs.1) hae
    obtain ⟨y, hyI, hyv⟩ := exists_mem_Ioo_ae_eq (sub_lt_self r₂ (hδ_pos k))
      (fun s hs ↦ show 0 < s by linarith [mem_Ioi.1 hr₁, hδ_le, hs.1]) hae
    exact ⟨x, y, hxI, hyI, hxv, hyv⟩
  choose x y hxy using hxy
  have hx_tend : Tendsto x atTop (𝓝 r₁) := tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero
    (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [Real.norm_of_nonneg (sub_nonneg.2 (hxy k).1.1.le)]
      linarith [(hxy k).1.2, min_le_right ((r₂ - r₁) / 3) (1 / ((k : ℝ) + 1))])
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hy_tend : Tendsto y atTop (𝓝 r₂) := tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero
    (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [Real.norm_of_nonpos (sub_nonpos.2 (hxy k).2.1.2.le), neg_sub]
      linarith [(hxy k).2.1.1, min_le_right ((r₂ - r₁) / 3) (1 / ((k : ℝ) + 1))])
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine le_of_tendsto_of_tendsto ((hv_cont.continuousAt (isOpen_Ioi.mem_nhds hr₂)).tendsto.comp
    hy_tend) ((hv_cont.continuousAt (isOpen_Ioi.mem_nhds hr₁)).tendsto.comp hx_tend) (.of_forall
    fun k ↦ ?_)
  have hdm := min_le_left ((r₂ - r₁) / 3) (1 / ((k : ℝ) + 1))
  dsimp only [Function.comp_apply]
  rw [(hxy k).2.2.1, (hxy k).2.2.2]
  exact hg₀_anti (hr₁.trans (hxy k).1.1)
    (show 0 < y k by linarith [mem_Ioi.1 hr₁, hdm, (hxy k).2.1.1])
    (by linarith [(hxy k).1.2, (hxy k).2.1.1, hdm])

/-- Finite-measure `L^p` Hölder bound `|∫ f dν|^p ≤ (ν univ)^(p - 1) * ∫ |f|^p dν`. -/
theorem norm_integral_rpow_le_of_isFiniteMeasure {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {f : α → ℝ} (hf_m : AEStronglyMeasurable f ν)
    (hf_int : Integrable (fun a ↦ |f a| ^ p.toReal) ν) :
    |∫ a, f a ∂ν| ^ p.toReal ≤ (ν.real univ) ^ (p.toReal - 1) * ∫ a, |f a| ^ p.toReal ∂ν := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hpr1 : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hp_top hp1
  have hpr0 : 0 < p.toReal := zero_lt_one.trans hpr1
  have hq_pos : 0 < p.toReal - 1 := sub_pos.2 hpr1
  let q : ℝ := p.toReal / (p.toReal - 1)
  have hconj : q.HolderConjugate p.toReal := Real.holderConjugate_iff.2
    ⟨by dsimp only [q]; rw [one_lt_div hq_pos]; linarith,
      by dsimp only [q]; field_simp [hq_pos.ne', hpr0.ne']; ring⟩
  have hmem : MemLp (fun a ↦ |f a|) (ENNReal.ofReal p.toReal) ν := by
    rw [ENNReal.ofReal_toReal hp_top]
    exact (integrable_norm_rpow_iff hf_m.norm hp0 hp_top).1
      (hf_int.congr (.of_forall fun a ↦ by simp [Real.norm_eq_abs]))
  have h1 : |∫ a, f a ∂ν| ≤ ∫ a, (1 : ℝ) * |f a| ∂ν := by
    simpa only [Real.norm_eq_abs, one_mul] using norm_integral_le_integral_norm f
  have h2 := Real.rpow_le_rpow (abs_nonneg _) (h1.trans (integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (.of_forall fun _ ↦ zero_le_one) (.of_forall fun _ ↦ abs_nonneg _) (memLp_const 1) hmem))
    hpr0.le
  have hA_nn : 0 ≤ ∫ _ : α, (1 : ℝ) ^ q ∂ν := integral_nonneg fun _ ↦ Real.rpow_nonneg zero_le_one _
  have hB_nn : 0 ≤ ∫ a : α, |f a| ^ p.toReal ∂ν :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [Real.mul_rpow (Real.rpow_nonneg hA_nn _) (Real.rpow_nonneg hB_nn _),
    ← Real.rpow_mul hA_nn, ← Real.rpow_mul hB_nn,
    show (1 / q) * p.toReal = p.toReal - 1 by dsimp only [q]; field_simp [hq_pos.ne', hpr0.ne'],
    one_div_mul_cancel hpr0.ne', Real.rpow_one,
    show ∫ _ : α, (1 : ℝ) ^ q ∂ν = ν.real univ by
      simp only [Real.one_rpow, integral_const, smul_eq_mul, mul_one]] at h2
  exact h2

/-- Measurability, radial `L^p`-integrability, and local integrability of the spherical radial
average `g'(r) = ω⁻¹ ∫_{S^{n-1}} ⟨G(r θ), θ⟩ dσ(θ)` for `G ∈ L^p(ℝⁿ)`. -/
theorem radialAvg_measurable_and_integrableOn {n : ℕ} (hn : 0 < n)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hGm : Measurable G)
    (hGint : Integrable (fun x ↦ ‖G x‖ ^ p.toReal) volume) (R : ℝ) :
    let ω : ℝ := (n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
    let g' : ℝ → ℝ := fun r ↦ ω⁻¹ * ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ⟪G (r • θ.1), θ.1⟫_ℝ ∂volume.toSphere
    Measurable g' ∧
    IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * |g' r| ^ p.toReal) (Ioi 0) volume ∧
    (∀ a : ℝ, 0 < a →
      IntegrableOn (fun r : ℝ ↦ |g' r| ^ p.toReal) (Ioo a R) volume ∧
      IntegrableOn g' (Ioo a (R + 1)) volume) ∧
    LocallyIntegrableOn g' (Ioi 0) volume := by
  intro ω g'
  let E := EuclideanSpace ℝ (Fin n)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hω_pos : 0 < ω := mul_pos (Nat.cast_pos.2 hn)
    (ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne)
  have hsp_univ : (volume : Measure E).toSphere.real univ = ω := by
    rw [Measure.real_def, Measure.toSphere_apply_univ, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hsp_fin : IsFiniteMeasure (volume : Measure E).toSphere :=
    ⟨by rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]
        exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) measure_ball_lt_top⟩
  have hg'_meas : Measurable g' := by
    have hsm : StronglyMeasurable (Function.uncurry fun (r : ℝ) (θ : sphere (0 : E) 1) ↦
        ⟪G (r • θ.1), θ.1⟫_ℝ) :=
      (continuous_inner.measurable.comp ((hGm.comp
        ((measurable_fst : Measurable (Prod.fst : ℝ × sphere (0 : E) 1 → ℝ)).smul
          (continuous_subtype_val.measurable.comp measurable_snd))).prodMk
        (continuous_subtype_val.measurable.comp measurable_snd))).stronglyMeasurable
    exact (StronglyMeasurable.integral_prod_right hsm).measurable.const_mul ω⁻¹
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hpr0 : 0 < p.toReal :=
    zero_lt_one.trans (by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hp_top hp1)
  have hmp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hmp
  let F_pol : sphere (0 : E) 1 × Ioi (0 : ℝ) → ℝ := fun q ↦ ‖G (q.2.1 • q.1.1)‖ ^ p.toReal
  have hF_pol_int : Integrable F_pol
      ((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    have hc : Integrable (fun x : ({(0 : E)}ᶜ : Set E) ↦ ‖G x.1‖ ^ p.toReal)
        ((volume : Measure E).comap Subtype.val) := by
      change Integrable ((fun x ↦ ‖G x‖ ^ p.toReal) ∘ Subtype.val) _
      rw [← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
      exact hGint.integrableOn
    rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
    refine hc.congr (.of_forall fun x ↦ ?_)
    simp only [F_pol, Function.comp_apply, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 x.2), one_smul]
  have hF_swap := hF_pol_int.swap
  have hF_ae_vol : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      ∫⁻ θ : sphere (0 : E) 1, ‖G (r • θ.1)‖ₑ ^ p.toReal ∂(volume : Measure E).toSphere < ∞ := by
    have hmeas_int : Measurable (fun r : ℝ ↦ ∫⁻ θ : sphere (0 : E) 1,
        ‖G (r • θ.1)‖ₑ ^ p.toReal ∂(volume : Measure E).toSphere) :=
      Measurable.lintegral_prod_right'
        (f := fun q : ℝ × sphere (0 : E) 1 ↦ ‖G (q.1 • q.2.1)‖ₑ ^ p.toReal)
        ((hGm.comp ((measurable_fst : Measurable (Prod.fst : ℝ × sphere (0 : E) 1 → ℝ)).smul
          (continuous_subtype_val.measurable.comp measurable_snd))).eNorm.pow_const _)
    let S_int : Set ℝ := (fun r : ℝ ↦ ∫⁻ θ : sphere (0 : E) 1,
        ‖G (r • θ.1)‖ₑ ^ p.toReal ∂(volume : Measure E).toSphere) ⁻¹' Iio ∞
    have hF_ae_s : ∀ᵐ r : Ioi (0 : ℝ) ∂(Measure.volumeIoiPow (n - 1)), r.1 ∈ S_int := by
      filter_upwards [hF_swap.prod_right_ae] with r hr
      have hf := hr.hasFiniteIntegral
      rw [HasFiniteIntegral] at hf
      dsimp only [Function.comp_apply, Prod.swap, F_pol] at hf
      have hlin : ∫⁻ θ : sphere (0 : E) 1,
            ‖‖G (r.1 • θ.1)‖ ^ p.toReal‖ₑ ∂(volume : Measure E).toSphere =
          ∫⁻ θ : sphere (0 : E) 1, ‖G (r.1 • θ.1)‖ₑ ^ p.toReal ∂(volume : Measure E).toSphere :=
        lintegral_congr fun θ ↦ by
          rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
            ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpr0.le]
      change ∫⁻ θ : sphere (0 : E) 1, ‖G (r.1 • θ.1)‖ₑ ^ p.toReal ∂(volume : Measure E).toSphere < ∞
      rwa [← hlin]
    rw [ae_iff, Measure.volumeIoiPow] at hF_ae_s
    have h0 := (withDensity_apply_eq_zero (μ := Measure.comap Subtype.val volume)
      (ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const (n - 1)))).1 hF_ae_s
    change ∀ᵐ r ∂volume.restrict (Ioi 0), r ∈ S_int
    rw [ae_iff, ← map_comap_subtype_coe measurableSet_Ioi (μ := volume)]
    change (Measure.map Subtype.val (Measure.comap Subtype.val volume)) S_intᶜ = 0
    rw [Measure.map_apply measurable_subtype_coe (hmeas_int measurableSet_Iio).compl]
    exact le_antisymm ((measure_mono (t := {x : Ioi (0 : ℝ) |
        (ENNReal.ofReal ∘ fun x : Ioi (0 : ℝ) ↦ x.1 ^ (n - 1)) x ≠ 0} ∩
        Subtype.val ⁻¹' S_intᶜ)
      fun r hr ↦ ⟨(ENNReal.ofReal_pos.2 (pow_pos r.2 _)).ne', hr⟩).trans h0.le) zero_le
  have houter_Ioi : IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * ∫ θ : sphere (0 : E) 1,
      ‖G (r • θ.1)‖ ^ p.toReal ∂(volume : Measure E).toSphere) (Ioi 0) volume := by
    refine (integrableOn_iff_comap_subtypeVal (f := fun r : ℝ ↦ r ^ (n - 1) *
      ∫ θ : sphere (0 : E) 1, ‖G (r • θ.1)‖ ^ p.toReal ∂(volume : Measure E).toSphere)
      measurableSet_Ioi).2 ?_
    have h1 := hF_swap.integral_prod_left
    simp only [Measure.volumeIoiPow, ENNReal.ofReal] at h1
    refine ((integrable_withDensity_iff_integrable_smul₀
      ((measurable_subtype_coe.pow_const _).real_toNNReal.aemeasurable)).1 h1).congr
      (.of_forall fun r ↦ ?_)
    dsimp only [Function.comp_apply, Prod.swap, F_pol]
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg r.2.le _), smul_eq_mul]
  have hbound_ae : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), r ^ (n - 1) * |g' r| ^ p.toReal ≤
      r ^ (n - 1) * (ω⁻¹ * ∫ θ : sphere (0 : E) 1,
        ‖G (r • θ.1)‖ ^ p.toReal ∂(volume : Measure E).toSphere) := by
    filter_upwards [hF_ae_vol, ae_restrict_mem measurableSet_Ioi] with r hr_lt hr_pos
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr_pos.le _)
    have hr_m : Measurable (fun θ : sphere (0 : E) 1 ↦ r • θ.1) :=
      (measurable_const_smul r).comp measurable_subtype_coe
    have hr_int : Integrable (fun θ : sphere (0 : E) 1 ↦ ‖G (r • θ.1)‖ ^ p.toReal)
        (volume : Measure E).toSphere := by
      refine ⟨((hGm.comp hr_m).norm.pow_const _).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hlin : ∫⁻ θ : sphere (0 : E) 1,
            ‖‖G (r • θ.1)‖ ^ p.toReal‖ₑ ∂(volume : Measure E).toSphere =
          ∫⁻ θ : sphere (0 : E) 1, ‖G (r • θ.1)‖ₑ ^ p.toReal ∂(volume : Measure E).toSphere :=
        lintegral_congr fun θ ↦ by
          rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
            ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpr0.le]
      rwa [hlin]
    let f : sphere (0 : E) 1 → ℝ := fun θ ↦ ⟪G (r • θ.1), θ.1⟫_ℝ
    have hf_m : AEStronglyMeasurable f (volume : Measure E).toSphere :=
      (continuous_inner.measurable.comp ((hGm.comp hr_m).prodMk
        measurable_subtype_coe)).aestronglyMeasurable
    have hf_le : ∀ θ : sphere (0 : E) 1, |f θ| ^ p.toReal ≤ ‖G (r • θ.1)‖ ^ p.toReal := fun θ ↦
      Real.rpow_le_rpow (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
        (by rw [norm_eq_of_mem_sphere θ, mul_one])) hpr0.le
    have h2 := norm_integral_rpow_le_of_isFiniteMeasure hp1 hp_top hf_m (hr_int.mono'
      (hf_m.norm.aemeasurable.pow_const _).aestronglyMeasurable (.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hf_le θ))
    have hf_int_le := integral_mono_of_nonneg (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      hr_int (.of_forall hf_le)
    rw [hsp_univ] at h2
    dsimp only [g']
    rw [abs_mul, abs_of_pos (inv_pos.2 hω_pos), Real.mul_rpow (inv_pos.2 hω_pos).le (abs_nonneg _)]
    calc ω⁻¹ ^ p.toReal * |∫ θ : sphere (0 : E) 1, f θ ∂(volume : Measure E).toSphere| ^ p.toReal
        ≤ ω⁻¹ ^ p.toReal * (ω ^ (p.toReal - 1) * ∫ θ : sphere (0 : E) 1,
            ‖G (r • θ.1)‖ ^ p.toReal ∂(volume : Measure E).toSphere) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hf_int_le
            (Real.rpow_nonneg hω_pos.le _))) (Real.rpow_nonneg (inv_pos.2 hω_pos).le _)
      _ = ω⁻¹ * ∫ θ : sphere (0 : E) 1, ‖G (r • θ.1)‖ ^ p.toReal
            ∂(volume : Measure E).toSphere := by
          rw [← mul_assoc, Real.inv_rpow hω_pos.le, ← Real.rpow_neg hω_pos.le,
            ← Real.rpow_add hω_pos, show -p.toReal + (p.toReal - 1) = -1 by ring, Real.rpow_neg_one]
  have hg'_pow_int : IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * |g' r| ^ p.toReal) (Ioi 0) volume := by
    refine (houter_Ioi.const_mul ω⁻¹).mono'
      ((measurable_id.pow_const _).mul ((continuous_abs.measurable.comp hg'_meas).pow_const
        _)).aestronglyMeasurable ?_
    filter_upwards [hbound_ae, ae_restrict_mem measurableSet_Ioi] with r hr hr_pos
    rw [Real.norm_of_nonneg
      (mul_nonneg (pow_nonneg hr_pos.le _) (Real.rpow_nonneg (abs_nonneg _) _))]
    exact hr.trans_eq (mul_left_comm _ _ _)
  have hIoo_pow : ∀ a b : ℝ, 0 < a → IntegrableOn (fun r : ℝ ↦ |g' r| ^ p.toReal) (Ioo a b) volume ∧
      IntegrableOn g' (Ioo a b) volume := fun a b ha ↦ by
    have hpow_Ioo : IntegrableOn (fun r : ℝ ↦ |g' r| ^ p.toReal) (Ioo a b) volume := by
      refine ((hg'_pow_int.mono_set (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le))).const_mul
        (a ^ (n - 1))⁻¹).mono'
        ((continuous_abs.measurable.comp hg'_meas).pow_const _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), inv_mul_eq_div,
        le_div_iff₀ (pow_pos ha _), mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hr.1.le _)
        (Real.rpow_nonneg (abs_nonneg _) _)
    have hIoo_fin : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
      isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have hg'_mem : MemLp g' (ENNReal.ofReal p.toReal) (volume.restrict (Ioo a b)) := by
      rw [ENNReal.ofReal_toReal hp_top]
      exact (integrable_norm_rpow_iff hg'_meas.aestronglyMeasurable hp0 hp_top).1
        (hpow_Ioo.congr (.of_forall fun r ↦ by simp [Real.norm_eq_abs]))
    exact ⟨hpow_Ioo, memLp_one_iff_integrable.1 (hg'_mem.mono_exponent (by
      rw [ENNReal.ofReal_toReal hp_top]; exact hp1.le))⟩
  refine ⟨hg'_meas, hg'_pow_int, fun a ha ↦
    ⟨(hIoo_pow a R ha).1.mono_set (Ioo_subset_Ioo_right (by linarith)),
      (hIoo_pow a (R + 1) ha).2⟩, ?_⟩
  refine (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).2 fun K hKsub hKc ↦ ?_
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact integrableOn_empty
  · obtain ⟨a, haK, ha_min⟩ := hKc.exists_isMinOn hKne continuousOn_id
    obtain ⟨b, _, hb_max⟩ := hKc.exists_isMaxOn hKne continuousOn_id
    exact (hIoo_pow (a / 2) (b + 1) (half_pos (hKsub haK))).2.mono_set fun r hrK ↦
      ⟨lt_of_lt_of_le (half_lt_self (hKsub haK)) (ha_min hrK),
        lt_of_le_of_lt (hb_max hrK) (lt_add_one b)⟩

end RadialAndMeasureHelpers

end TauCeti

end
