/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.CalibrationField
public import PaperLib.Analysis.SobolevSymmetrization.CoareaShell

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Half-Space Sobolev Coarea Flux Inequality

This module establishes the half-space Sobolev coarea flux inequality on `W^{1,2}_0(Ω)` against the
quartic-profile radial calibration vector field `calField x_* ρ_*`: for bounded open `Ω ⊆ ℝⁿ`,
nonnegative `w ∈ W^{1,2}_0(Ω)`, unit `e ∈ ℝⁿ`, and measurable `I ⊆ (0, ∞)`,
`∫_I (max(a_+(t), 0)² / (-μ_+'(t)) + max(a_-(t), 0)² / (-μ_-'(t))) dt ≤ ∫_{w ∈ I} ‖∇w‖²`,
with `μ_w = μ_+ + μ_-` and `-μ_w' = -μ_+' - μ_-'` a.e. (`\label{thm:hsc-coarea-flux}`).

## Main results

* `PaperLib.Analysis.Sobolev.setIntegral_halfSpace_flux_sq_div_le`
-/

public section

noncomputable section

namespace PaperLib.Analysis.Sobolev

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise

/-- Smooth `C¹` Hermite ramp `ψ_ε(τ) = 3 (τ / ε)² - 2 (τ / ε)³` on `[0, ε]`, clamped to `[0, 1]`. -/
private def hermiteRamp (ε τ : ℝ) : ℝ :=
  if τ ≤ 0 then 0 else if τ < ε then 3 * (τ / ε) ^ 2 - 2 * (τ / ε) ^ 3 else 1

private def hermiteRampDeriv (ε τ : ℝ) : ℝ :=
  max (6 * τ * (ε - τ) / ε ^ 3) 0

private lemma hermiteRamp_bounds {ε : ℝ} (hε : 0 < ε) (τ : ℝ) :
    0 ≤ hermiteRamp ε τ ∧ hermiteRamp ε τ ≤ 1 := by
  unfold hermiteRamp; split_ifs with h1 h2
  · exact ⟨le_rfl, zero_le_one⟩
  · push Not at h1; set s := τ / ε
    have hs0 : 0 < s := div_pos h1 hε
    have hs1 : s < 1 := (div_lt_one hε).2 h2
    refine ⟨by nlinarith [sq_nonneg s], ?_⟩
    have hid : 1 - (3 * s ^ 2 - 2 * s ^ 3) = (1 - s) ^ 2 * (1 + 2 * s) := by ring
    nlinarith [sq_nonneg (1 - s)]
  · exact ⟨zero_le_one, le_rfl⟩

private lemma hermiteRampDeriv_eq_zero_of_not_Ioo {ε τ : ℝ} (hε : 0 < ε)
    (h : ¬ (0 < τ ∧ τ < ε)) : hermiteRampDeriv ε τ = 0 := by
  unfold hermiteRampDeriv
  refine max_eq_right (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
  by_cases h0 : 0 < τ
  · have hge : ε ≤ τ := le_of_not_gt fun hlt ↦ h ⟨h0, hlt⟩
    nlinarith
  · push Not at h0; have hετ : 0 ≤ ε - τ := by linarith
    nlinarith

private lemma hermiteRampDeriv_le {ε : ℝ} (hε : 0 < ε) (τ : ℝ) :
    0 ≤ hermiteRampDeriv ε τ ∧ hermiteRampDeriv ε τ ≤ 3 / (2 * ε) := by
  unfold hermiteRampDeriv; refine ⟨le_max_right _ _, max_le ?_ (by positivity)⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg (2 * τ - ε)]

private lemma hasDerivAt_hermiteRamp {ε : ℝ} (hε : 0 < ε) (τ : ℝ) :
    HasDerivAt (hermiteRamp ε) (hermiteRampDeriv ε τ) τ := by
  rcases lt_trichotomy τ 0 with hlt0 | rfl | hgt0
  · rw [hermiteRampDeriv_eq_zero_of_not_Ioo hε (fun h ↦ hlt0.not_gt h.1)]
    have hloc : hermiteRamp ε =ᶠ[𝓝 τ] fun _ ↦ 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt0) fun t (ht : t < 0) ↦ by simp [hermiteRamp, ht.le]
    exact (hasDerivAt_const τ 0).congr_of_eventuallyEq hloc
  · rw [hermiteRampDeriv_eq_zero_of_not_Ioo hε (fun h ↦ lt_irrefl 0 h.1),
      hasDerivAt_iff_tendsto_slope]
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ 5 * ‖t‖ / ε ^ 2) ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)] with t (ht : t < ε)
      have h0 : hermiteRamp ε 0 = 0 := by simp [hermiteRamp]
      rw [slope_def_field, sub_zero, h0, sub_zero]
      rcases le_or_gt t 0 with ht0 | ht0
      · rw [show hermiteRamp ε t = 0 from ite_eq_left ht0, zero_div, norm_zero]; positivity
      · have hval : hermiteRamp ε t / t = (3 - 2 * (t / ε)) * t / ε ^ 2 := by
          unfold hermiteRamp; rw [ite_eq_right ht0.not_ge, ite_eq_left ht]
          field_simp [ht0.ne', hε.ne']
        rw [hval, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul,
          abs_of_pos (sq_pos_of_pos hε)]
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (abs_nonneg t))
          (sq_nonneg ε)
        have hs1 : t / ε < 1 := (div_lt_one hε).2 ht
        have hs0 : 0 < t / ε := div_pos ht0 hε
        rw [abs_le]; constructor <;> linarith
    · have hc : Continuous fun t : ℝ ↦ 5 * ‖t‖ / ε ^ 2 := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · rcases lt_trichotomy τ ε with hltε | heqε | hgtε
    · have hd_pos : 0 ≤ 6 * τ * (ε - τ) / ε ^ 3 := by
        have : 0 < ε - τ := sub_pos.2 hltε; positivity
      rw [show hermiteRampDeriv ε τ = 6 * τ * (ε - τ) / ε ^ 3 from max_eq_left hd_pos]
      have hloc : hermiteRamp ε =ᶠ[𝓝 τ] fun t ↦ 3 * (t / ε) ^ 2 - 2 * (t / ε) ^ 3 :=
        Filter.eventually_of_mem (Ioo_mem_nhds hgt0 hltε) fun t ⟨ht1, ht2⟩ ↦ by
          simp [hermiteRamp, ht1.not_ge, ht2]
      have hd_id : HasDerivAt (fun t : ℝ ↦ t / ε) (1 / ε) τ := (hasDerivAt_id τ).div_const ε
      refine ((((hd_id.pow 2).const_mul 3).fun_sub ((hd_id.pow 3).const_mul 2))
        |>.congr_of_eventuallyEq hloc).congr_deriv ?_
      simp only [Nat.reduceSub, pow_one]; field_simp [hε.ne']; ring
    · rw [heqε, hermiteRampDeriv_eq_zero_of_not_Ioo hε (fun h ↦ lt_irrefl ε h.2),
        hasDerivAt_iff_tendsto_slope]
      refine squeeze_zero_norm' (a := fun t : ℝ ↦ 3 * ‖t - ε‖ / ε ^ 2) ?_ ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hε)] with t (ht0 : 0 < t)
        have h1 : hermiteRamp ε ε = 1 := by simp [hermiteRamp, hε.not_ge]
        rw [slope_def_field, h1]
        rcases lt_or_ge t ε with htε | htε
        · have hne : t - ε ≠ 0 := sub_ne_zero.2 htε.ne
          have hval : (hermiteRamp ε t - 1) / (t - ε) = -(t - ε) * (2 * t + ε) / ε ^ 3 := by
            unfold hermiteRamp; rw [ite_eq_right ht0.not_ge, ite_eq_left htε]
            field_simp [hne, hε.ne']; ring
          rw [hval, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_neg,
            abs_of_pos (pow_pos hε 3), abs_of_pos (by positivity : 0 < 2 * t + ε)]
          have h2t : 2 * t + ε ≤ 3 * ε := by linarith
          calc |t - ε| * (2 * t + ε) / ε ^ 3
              ≤ |t - ε| * (3 * ε) / ε ^ 3 := div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h2t (abs_nonneg _)) (by positivity)
            _ = 3 * |t - ε| / ε ^ 2 := by field_simp [hε.ne']
        · have hv : hermiteRamp ε t = 1 := by simp [hermiteRamp, ht0.not_ge, htε.not_gt]
          rw [hv, sub_self, zero_div, norm_zero]; positivity
      · have hc : Continuous fun t : ℝ ↦ 3 * ‖t - ε‖ / ε ^ 2 := by fun_prop
        simpa using (hc.tendsto ε).mono_left nhdsWithin_le_nhds
    · rw [hermiteRampDeriv_eq_zero_of_not_Ioo hε (fun h ↦ hgtε.not_gt h.2)]
      have hloc : hermiteRamp ε =ᶠ[𝓝 τ] fun _ ↦ 1 :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgtε) fun t (ht : ε < t) ↦ by
          have ht0 : ¬ t ≤ 0 := not_le.2 (hε.trans ht); simp [hermiteRamp, ht0, ht.not_gt]
      exact (hasDerivAt_const τ 1).congr_of_eventuallyEq hloc

private lemma continuous_hermiteRamp {ε : ℝ} (hε : 0 < ε) : Continuous (hermiteRamp ε) :=
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_hermiteRamp hε x).continuousAt

private lemma exists_measurable_ae_value_w1p0 {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (w : W1p0 volume Ω 2) :
    ∃ v_mk : EuclideanSpace ℝ (Fin n) → ℝ, Measurable v_mk ∧
      W1p.value (w : W1p volume Ω 2)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] v_mk := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hm_w : AEMeasurable (W1p.value (w : W1p volume Ω 2))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.aestronglyMeasurable _).aemeasurable
  exact ⟨hm_w.mk _, hm_w.measurable_mk, hm_w.ae_eq_mk⟩

private lemma gradient_sub_ae {n : ℕ} {U : Opens (EuclideanSpace ℝ (Fin n))}
    (u₁ u₂ : W1p volume U 2) :
    ⇑(W1p.gradient (u₁ - u₂)) =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ W1p.gradient u₁ x - W1p.gradient u₂ x := by
  rw [W1p.gradient_sub]
  exact (Lp.coeFn_sub (W1p.gradient u₁) (W1p.gradient u₂)).mono fun x hx ↦
    hx.trans (Pi.sub_apply _ _ x)

private lemma shell_val_eq (r t h : ℝ) (hh : 0 < h) :
    max (r - t) 0 - max (r - (t + h)) 0 = min (max (r - t) 0) h := by
  rcases le_or_gt r t with hle | hgt
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_zero, min_eq_left hh.le]
  · rcases le_or_gt r (t + h) with hle2 | hgt2
    · rw [max_eq_left (by linarith), max_eq_right (by linarith), sub_zero,
        min_eq_left (by linarith)]
    · rw [max_eq_left (by linarith), max_eq_left (by linarith), min_eq_right (by linarith)]; ring

private lemma shell_indicator_sub_eq {E α : Type*} [AddGroup α]
    (f : E → ℝ) (g : E → α) (t h : ℝ) (hh : 0 < h) (x : E) :
    {y | t < f y}.indicator g x - {y | t + h < f y}.indicator g x =
      {y | t < f y ∧ f y ≤ t + h}.indicator g x := by
  by_cases ht1 : t < f x
  · have hm1 : x ∈ {y | t < f y} := ht1
    by_cases ht2 : t + h < f x
    · have hm2 : x ∈ {y | t + h < f y} := ht2
      have hnsh : x ∉ {y | t < f y ∧ f y ≤ t + h} := fun hc ↦ not_le.2 ht2 hc.2
      rw [indicator_of_mem hm1, indicator_of_mem hm2, sub_self, indicator_of_notMem hnsh]
    · have hnm2 : x ∉ {y | t + h < f y} := ht2
      have hmsh : x ∈ {y | t < f y ∧ f y ≤ t + h} := ⟨ht1, not_lt.1 ht2⟩
      rw [indicator_of_mem hm1, indicator_of_notMem hnm2, sub_zero, indicator_of_mem hmsh]
  · have hnm1 : x ∉ {y | t < f y} := ht1
    have hnm2 : x ∉ {y | t + h < f y} :=
      fun hc ↦ ht1 (lt_trans (by linarith) (show t + h < f x from hc))
    have hnsh : x ∉ {y | t < f y ∧ f y ≤ t + h} := fun hc ↦ ht1 hc.1
    rw [indicator_of_notMem hnm1, indicator_of_notMem hnm2, sub_zero, indicator_of_notMem hnsh]

private lemma indicator_eq_of_eq_on {E α : Type*} [Zero α] {s : Set E}
    {g f₁ f₂ : E → α} {x : E} (hx1 : g x = s.indicator f₁ x)
    (hx2 : x ∈ s → f₁ x = f₂ x) : g x = s.indicator f₂ x := by
  by_cases hx : x ∈ s
  · rw [hx1, indicator_of_mem hx, indicator_of_mem hx, hx2 hx]
  · rw [hx1, indicator_of_notMem hx, indicator_of_notMem hx]

private lemma exists_shell_w1p0 {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (w : W1p0 volume Ω 2)
    {t h : ℝ} (ht : 0 ≤ t) (hh : 0 < h) :
    let E := EuclideanSpace ℝ (Fin n)
    ∃ wSh : W1p0 volume Ω 2,
      (⇑(W1p.value (wSh : W1p volume Ω 2)) =ᵐ[volume.restrict (Ω : Set E)]
        fun x ↦ min (max (W1p.value (w : W1p volume Ω 2) x - t) 0) h) ∧
      (⇑(W1p.gradient (wSh : W1p volume Ω 2)) =ᵐ[volume.restrict (Ω : Set E)]
        fun x ↦ {y : E | t < W1p.value (w : W1p volume Ω 2) y ∧
          W1p.value (w : W1p volume Ω 2) y ≤ t + h}.indicator
          (W1p.gradient (w : W1p volume Ω 2)) x) := by
  intro E
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hth : 0 ≤ t + h := by linarith
  let u₁ : W1p volume Ω 2 := W1p.posPartAbove hp_top ht (w : W1p volume Ω 2)
  let u₂ : W1p volume Ω 2 := W1p.posPartAbove hp_top hth (w : W1p volume Ω 2)
  have hu₁_mem : u₁ ∈ W1p0 volume Ω 2 :=
    W1p.posPartAbove_mem_w1p0Submodule hp_top ht w.2
  have hu₂_mem : u₂ ∈ W1p0 volume Ω 2 :=
    W1p.posPartAbove_mem_w1p0Submodule hp_top hth w.2
  have hw₁_val : W1p.value u₁ =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ max (W1p.value (w : W1p volume Ω 2) x - t) 0 :=
    W1p.value_posPartAbove_ae hp_top ht (w : W1p volume Ω 2)
  have hw₂_val : W1p.value u₂ =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ max (W1p.value (w : W1p volume Ω 2) x - (t + h)) 0 :=
    W1p.value_posPartAbove_ae hp_top hth (w : W1p volume Ω 2)
  have hw₁_grad : W1p.gradient u₁ =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ {y | t < W1p.value (w : W1p volume Ω 2) y}.indicator
        (W1p.gradient (w : W1p volume Ω 2)) x :=
    W1p.gradient_posPartAbove_ae hp_top ht (w : W1p volume Ω 2)
  have hw₂_grad : W1p.gradient u₂ =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ {y | t + h < W1p.value (w : W1p volume Ω 2) y}.indicator
        (W1p.gradient (w : W1p volume Ω 2)) x :=
    W1p.gradient_posPartAbove_ae hp_top hth (w : W1p volume Ω 2)
  clear_value u₁ u₂
  refine ⟨⟨u₁ - u₂, Submodule.sub_mem _ hu₁_mem hu₂_mem⟩, ?_, ?_⟩
  · filter_upwards [W1p.value_sub_ae u₁ u₂, hw₁_val, hw₂_val] with x hx h1 h2
    exact (hx.trans (Pi.sub_apply _ _ x)).trans
      ((congrArg₂ (· - ·) h1 h2).trans (shell_val_eq _ t h hh))
  · filter_upwards [gradient_sub_ae u₁ u₂, hw₁_grad, hw₂_grad] with x hx h1 h2
    exact (hx.trans (congrArg₂ (· - ·) h1 h2)).trans (shell_indicator_sub_eq _ _ t h hh x)

/-- Almost-everywhere value and gradient formulas for the zero-extended shell truncation
`(w - t)⁺ - (w - (t + h))⁺` on `ℝⁿ`. -/
private lemma exists_shell_extendByZero_w1p0 {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (w : W1p0 volume Ω 2)
    {t h : ℝ} (ht : 0 ≤ t) (hh : 0 < h) :
    let E := EuclideanSpace ℝ (Fin n)
    ∃ wExt : W1p0 volume (⊤ : Opens E) 2,
      (⇑(W1p.value (wExt : W1p volume (⊤ : Opens E) 2)) =ᵐ[volume]
        (Ω : Set E).indicator fun x ↦ min (max (W1p.value (w : W1p volume Ω 2) x - t) 0) h) ∧
      (⇑(W1p.gradient (wExt : W1p volume (⊤ : Opens E) 2)) =ᵐ[volume]
        (Ω : Set E).indicator fun x ↦
          {y : E | t < W1p.value (w : W1p volume Ω 2) y ∧
            W1p.value (w : W1p volume Ω 2) y ≤ t + h}.indicator
            (W1p.gradient (w : W1p volume Ω 2)) x) := by
  intro E
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨wSh, hwSh_val, hwSh_grad⟩ := exists_shell_w1p0 w ht hh
  let wExt : W1p0 volume (⊤ : Opens E) 2 := W1p0.extendByZeroL (Omega' := (⊤ : Opens E)) le_top wSh
  have hv_ext0 : ⇑(W1p.value (wExt : W1p volume (⊤ : Opens E) 2)) =ᵐ[volume]
      (Ω : Set E).indicator (⇑(W1p.value (wSh : W1p volume Ω 2))) := by
    dsimp only [wExt]; rw [W1p0.value_extendByZeroL]
    have h0 := coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) (W1p.value (wSh : W1p volume Ω 2))
    exact ((ae_restrict_iff' (⊤ : Opens E).isOpen.measurableSet).1 h0).mono fun _ hx ↦ hx trivial
  have hg_ext0 : ⇑(W1p.gradient (wExt : W1p volume (⊤ : Opens E) 2)) =ᵐ[volume]
      (Ω : Set E).indicator (⇑(W1p.gradient (wSh : W1p volume Ω 2))) := by
    dsimp only [wExt]; rw [W1p0.gradient_extendByZeroL]
    have h0 := coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) (W1p.gradient (wSh : W1p volume Ω 2))
    exact ((ae_restrict_iff' (⊤ : Opens E).isOpen.measurableSet).1 h0).mono fun _ hx ↦ hx trivial
  clear_value wExt; refine ⟨wExt, ?_, ?_⟩
  · filter_upwards [hv_ext0, (ae_restrict_iff' Ω.isOpen.measurableSet).1 hwSh_val] with x hx1 hx2
    exact indicator_eq_of_eq_on hx1 hx2
  · filter_upwards [hg_ext0, (ae_restrict_iff' Ω.isOpen.measurableSet).1 hwSh_grad] with x hx1 hx2
    exact indicator_eq_of_eq_on hx1 hx2

private lemma hermiteRamp_calField_div_and_lip {n : ℕ}
    (xStar e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) {ρStar ε : ℝ}
    (hρStar : 0 < ρStar) (hε : 0 < ε) :
    let E := EuclideanSpace ℝ (Fin n)
    let g : Fin n → E → ℝ := fun j x ↦
      hermiteRamp ε ⟪x - xStar, e⟫_ℝ * (calField xStar ρStar x).ofLp j
    let ej : Fin n → E := fun j ↦ EuclideanSpace.single j (1 : ℝ)
    (∀ j : Fin n, HasCompactSupport (g j)) ∧
      (∀ j : Fin n, LipschitzWith (3 / (2 * ε) + 20 / ρStar).toNNReal (g j)) ∧
      (∀ x : E, ∑ j : Fin n, lineDeriv ℝ (g j) x (ej j) =
        hermiteRamp ε ⟪x - xStar, e⟫_ℝ * calDiv xStar ρStar x +
          hermiteRampDeriv ε ⟪x - xStar, e⟫_ℝ * ⟪calField xStar ρStar x, e⟫_ℝ) := by
  intro E g ej
  let ψ : E → ℝ := fun x ↦ hermiteRamp ε ⟪x - xStar, e⟫_ℝ
  let ψ' : E → ℝ := fun x ↦ hermiteRampDeriv ε ⟪x - xStar, e⟫_ℝ
  have hψ_fd : ∀ x : E, HasFDerivAt ψ (ψ' x • innerSL ℝ e) x := fun x ↦ by
    have hin : HasFDerivAt (fun y : E ↦ ⟪y - xStar, e⟫_ℝ) (innerSL ℝ e) x := by
      have h1 : (fun y : E ↦ ⟪y - xStar, e⟫_ℝ) = fun y ↦ innerSL ℝ e y - ⟪e, xStar⟫_ℝ := by
        ext y; simp [inner_sub_right, real_inner_comm]
      rw [h1]; exact (innerSL ℝ e).hasFDerivAt.sub_const _
    simpa only [Function.comp_def] using
      (hasDerivAt_hermiteRamp hε ⟪x - xStar, e⟫_ℝ).comp_hasFDerivAt x hin
  let gj' : Fin n → E → (E →L[ℝ] ℝ) := fun j x ↦
    ((calField xStar ρStar x).ofLp j) • (ψ' x • innerSL ℝ e) +
      ψ x • (((calProfileDeriv (‖x - xStar‖ ^ 2 / ρStar ^ 2) * (2 / ρStar ^ 2)) •
          ((ρStar⁻¹ * (x - xStar).ofLp j) • innerSL ℝ (x - xStar)) +
        (calProfile (‖x - xStar‖ ^ 2 / ρStar ^ 2) * ρStar⁻¹) •
          innerSL ℝ (EuclideanSpace.single j (1 : ℝ))))
  have hg_fd : ∀ j : Fin n, ∀ x : E, HasFDerivAt (g j) (gj' j x) x := fun j x ↦ by
    refine ((hψ_fd x).mul (hasFDerivAt_calField_coord xStar ρStar j x)).congr_fderiv ?_
    ext v; simp only [gj', add_apply, smul_apply, smul_eq_mul]; ring
  have hg_supp : ∀ j : Fin n, HasCompactSupport (g j) := fun j ↦ by
    refine .of_support_subset_isCompact (isCompact_closedBall xStar (3 * ρStar)) fun x hx ↦ ?_
    rw [Function.mem_support] at hx; rw [mem_closedBall, dist_eq_norm]; by_contra hgt
    exact hx (by simp [g, calField_eq_zero_of_dist_ge xStar hρStar (le_of_not_ge hgt)])
  set M_lip : ℝ := 3 / (2 * ε) + 20 / ρStar
  have hM_nn : 0 ≤ M_lip := by positivity
  have hcoord_le : ∀ (z : E) (i : Fin n), |z.ofLp i| ≤ ‖z‖ := fun z i ↦ by
    rw [← Real.sqrt_sq_eq_abs, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    have hle := Finset.single_le_sum (f := fun k : Fin n ↦ ‖z.ofLp k‖ ^ 2)
      (fun k _ ↦ sq_nonneg ‖z.ofLp k‖) (Finset.mem_univ i)
    simpa only [Real.norm_eq_abs, sq_abs] using hle
  have hg_lip : ∀ j : Fin n, LipschitzWith M_lip.toNNReal (g j) := fun j ↦ by
    rw [← lipschitzOnWith_univ]
    refine convex_univ.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ (hg_fd j x).differentiableAt) fun x _ ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hM_nn, (hg_fd j x).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hM_nn fun v ↦ ?_
    by_cases hx3 : 3 * ρStar ≤ ‖x - xStar‖
    · have hcf := calField_eq_zero_of_dist_ge xStar hρStar hx3
      have hu5 : 5 < ‖x - xStar‖ ^ 2 / ρStar ^ 2 := by
        rw [lt_div_iff₀ (sq_pos_of_pos hρStar)]; nlinarith
      simp only [gj', hcf, PiLp.zero_apply, zero_smul, calProfileDeriv_of_gt hu5,
        calProfile_of_gt hu5, zero_mul, add_zero, smul_zero, zero_apply, norm_zero]
      exact mul_nonneg hM_nn (norm_nonneg v)
    · push Not at hx3
      have hcf_j : |(calField xStar ρStar x).ofLp j| ≤ 1 :=
        (hcoord_le (calField xStar ρStar x) j).trans (norm_calField_le_one xStar hρStar x)
      have hψ_b := hermiteRamp_bounds hε ⟪x - xStar, e⟫_ℝ
      have hψ'_b := hermiteRampDeriv_le hε ⟪x - xStar, e⟫_ℝ
      have hpd_b := abs_calProfileDeriv_le_one (by positivity : 0 ≤ ‖x - xStar‖ ^ 2 / ρStar ^ 2)
      have hp_b := abs_calProfile_le_two (by positivity : 0 ≤ ‖x - xStar‖ ^ 2 / ρStar ^ 2)
      have hxj : |(x - xStar).ofLp j| ≤ 3 * ρStar := (hcoord_le (x - xStar) j).trans hx3.le
      simp only [gj', add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, Real.norm_eq_abs]
      have hej_norm : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
      have h1 : |(calField xStar ρStar x).ofLp j * (ψ' x * ⟪e, v⟫_ℝ)| ≤ (3 / (2 * ε)) * ‖v‖ := by
        rw [abs_mul, abs_mul, abs_of_nonneg hψ'_b.1]
        have hiv : |⟪e, v⟫_ℝ| ≤ ‖v‖ := by simpa [he] using abs_real_inner_le_norm e v
        exact (mul_le_mul hcf_j (mul_le_mul hψ'_b.2 hiv (abs_nonneg _) (by positivity))
          (mul_nonneg hψ'_b.1 (abs_nonneg _)) zero_le_one).trans_eq (one_mul _)
      have h2 : |ψ x * (calProfileDeriv (‖x - xStar‖ ^ 2 / ρStar ^ 2) * (2 / ρStar ^ 2) *
            (ρStar⁻¹ * (x - xStar).ofLp j * ⟪x - xStar, v⟫_ℝ) +
          calProfile (‖x - xStar‖ ^ 2 / ρStar ^ 2) * ρStar⁻¹ *
            ⟪EuclideanSpace.single j (1 : ℝ), v⟫_ℝ)| ≤ (20 / ρStar) * ‖v‖ := by
        rw [abs_mul, abs_of_nonneg hψ_b.1]
        have hxv : |⟪x - xStar, v⟫_ℝ| ≤ 3 * ρStar * ‖v‖ :=
          (abs_real_inner_le_norm _ v).trans (mul_le_mul_of_nonneg_right hx3.le (norm_nonneg v))
        have hejv : |⟪EuclideanSpace.single j (1 : ℝ), v⟫_ℝ| ≤ ‖v‖ := by
          simpa [hej_norm] using abs_real_inner_le_norm (EuclideanSpace.single j (1 : ℝ)) v
        have hsub1 : |calProfileDeriv (‖x - xStar‖ ^ 2 / ρStar ^ 2) * (2 / ρStar ^ 2) *
            (ρStar⁻¹ * (x - xStar).ofLp j * ⟪x - xStar, v⟫_ℝ)| ≤ (18 / ρStar) * ‖v‖ := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / ρStar ^ 2),
            abs_of_pos (inv_pos.2 hρStar)]
          calc |calProfileDeriv (‖x - xStar‖ ^ 2 / ρStar ^ 2)| * (2 / ρStar ^ 2) *
                (ρStar⁻¹ * |(x - xStar).ofLp j| * |⟪x - xStar, v⟫_ℝ|)
              ≤ 1 * (2 / ρStar ^ 2) * (ρStar⁻¹ * (3 * ρStar) * (3 * ρStar * ‖v‖)) := by gcongr
            _ = (18 / ρStar) * ‖v‖ := by field_simp [hρStar.ne']; ring
        have hsub2 : |calProfile (‖x - xStar‖ ^ 2 / ρStar ^ 2) * ρStar⁻¹ *
            ⟪EuclideanSpace.single j (1 : ℝ), v⟫_ℝ| ≤ (2 / ρStar) * ‖v‖ := by
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hρStar)]
          calc |calProfile (‖x - xStar‖ ^ 2 / ρStar ^ 2)| * ρStar⁻¹ *
                |⟪EuclideanSpace.single j (1 : ℝ), v⟫_ℝ|
              ≤ 2 * ρStar⁻¹ * ‖v‖ := by gcongr
            _ = (2 / ρStar) * ‖v‖ := by ring
        calc ψ x * |calProfileDeriv (‖x - xStar‖ ^ 2 / ρStar ^ 2) * (2 / ρStar ^ 2) *
              (ρStar⁻¹ * (x - xStar).ofLp j * ⟪x - xStar, v⟫_ℝ) +
            calProfile (‖x - xStar‖ ^ 2 / ρStar ^ 2) * ρStar⁻¹ *
              ⟪EuclideanSpace.single j (1 : ℝ), v⟫_ℝ|
            ≤ 1 * ((18 / ρStar) * ‖v‖ + (2 / ρStar) * ‖v‖) :=
              mul_le_mul hψ_b.2 ((abs_add_le _ _).trans (add_le_add hsub1 hsub2))
                (abs_nonneg _) zero_le_one
          _ = (20 / ρStar) * ‖v‖ := by ring
      calc |((calField xStar ρStar x).ofLp j * (ψ' x * ⟪e, v⟫_ℝ)) +
            ψ x * (calProfileDeriv (‖x - xStar‖ ^ 2 / ρStar ^ 2) * (2 / ρStar ^ 2) *
                (ρStar⁻¹ * (x - xStar).ofLp j * ⟪x - xStar, v⟫_ℝ) +
              calProfile (‖x - xStar‖ ^ 2 / ρStar ^ 2) * ρStar⁻¹ *
                ⟪EuclideanSpace.single j (1 : ℝ), v⟫_ℝ)|
          ≤ (3 / (2 * ε)) * ‖v‖ + (20 / ρStar) * ‖v‖ := (abs_add_le _ _).trans (add_le_add h1 h2)
        _ = M_lip * ‖v‖ := by dsimp only [M_lip]; ring
  refine ⟨hg_supp, hg_lip, fun x ↦ ?_⟩
  have hsplit_j : ∀ j : Fin n, lineDeriv ℝ (g j) x (ej j) =
      (calField xStar ρStar x).ofLp j * (ψ' x * ⟪e, ej j⟫_ℝ) +
        ψ x * (((calProfileDeriv (‖x - xStar‖ ^ 2 / ρStar ^ 2) * (2 / ρStar ^ 2)) •
            ((ρStar⁻¹ * (x - xStar).ofLp j) • innerSL ℝ (x - xStar)) +
          (calProfile (‖x - xStar‖ ^ 2 / ρStar ^ 2) * ρStar⁻¹) •
            innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) : E →L[ℝ] ℝ) (ej j) := fun j ↦ by
    rw [(hg_fd j x).differentiableAt.lineDeriv_eq_fderiv, (hg_fd j x).fderiv]; dsimp only [gj']
    rw [add_apply, smul_apply, smul_apply, smul_apply, innerSL_apply_apply]
    simp only [smul_eq_mul]
  simp_rw [hsplit_j, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcal := sum_fderiv_calField_coord_eq_calDiv xStar hρStar x
  dsimp only [ej]; rw [hcal, add_comm]; congr 1
  have h1 : ∑ j : Fin n, (calField xStar ρStar x).ofLp j * (ψ' x *
        ⟪e, EuclideanSpace.single j (1 : ℝ)⟫_ℝ) =
      ψ' x * ∑ j : Fin n, (calField xStar ρStar x).ofLp j * e.ofLp j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]; ring
  rw [h1]; congr 1; rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]

private lemma integrable_hermiteRamp_grad_and_inner {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {TopΩ : Opens (EuclideanSpace ℝ (Fin n))} (hTop : TopΩ = ⊤)
    (wExt : W1p0 volume TopΩ 2)
    (hsupp_grad : ∀ᵐ x : EuclideanSpace ℝ (Fin n),
      x ∉ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        ‖W1p.gradient (wExt : W1p volume TopΩ 2) x‖ = 0)
    (xStar e : EuclideanSpace ℝ (Fin n)) {ρStar ε : ℝ}
    (hρStar : 0 < ρStar) (hε : 0 < ε) :
    let E := EuclideanSpace ℝ (Fin n)
    Integrable (fun x : E ↦
        hermiteRamp ε ⟪x - xStar, e⟫_ℝ * ‖W1p.gradient (wExt : W1p volume TopΩ 2) x‖) volume ∧
      Integrable (fun x : E ↦ -(hermiteRamp ε ⟪x - xStar, e⟫_ℝ) *
        ⟪W1p.gradient (wExt : W1p volume TopΩ 2) x, calField xStar ρStar x⟫_ℝ) volume := by
  intro E
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hTop_univ : (TopΩ : Set E) = univ := by rw [hTop, Opens.coe_top]
  let ψ : E → ℝ := fun x ↦ hermiteRamp ε ⟪x - xStar, e⟫_ℝ
  have hcd_ψ : Continuous ψ :=
    (continuous_hermiteRamp hε).comp ((continuous_id.sub continuous_const).inner continuous_const)
  have hint_grad : Integrable (fun x : E ↦ ‖W1p.gradient (wExt : W1p volume TopΩ 2) x‖) volume := by
    have hL2 : MemLp (fun x : E ↦ ‖W1p.gradient (wExt : W1p volume TopΩ 2) x‖) 2 volume := by
      simpa only [hTop_univ, Measure.restrict_univ] using
        (Lp.memLp (W1p.gradient (wExt : W1p volume TopΩ 2))).norm
    have hind_eq : (fun x : E ↦ ‖W1p.gradient (wExt : W1p volume TopΩ 2) x‖) =ᵐ[volume]
        (Ω : Set E).indicator (fun x ↦ ‖W1p.gradient (wExt : W1p volume TopΩ 2) x‖) := by
      filter_upwards [hsupp_grad] with x hx
      by_cases hm : x ∈ (Ω : Set E)
      · rw [indicator_of_mem hm]
      · rw [indicator_of_notMem hm]; exact hx hm
    have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
      isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
    have hint_on : IntegrableOn
        (fun x : E ↦ ‖W1p.gradient (wExt : W1p volume TopΩ 2) x‖) (Ω : Set E) volume :=
      (hL2.restrict (Ω : Set E)).integrable one_le_two
    exact (hint_on.integrable_indicator Ω.isOpen.measurableSet).congr hind_eq.symm
  have hint_rhs_norm : Integrable
      (fun x : E ↦ ψ x * ‖W1p.gradient (wExt : W1p volume TopΩ 2) x‖) volume :=
    hint_grad.bdd_mul hcd_ψ.aestronglyMeasurable (.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg (hermiteRamp_bounds hε _).1]; exact (hermiteRamp_bounds hε _).2)
  have hg_asm : AEStronglyMeasurable (W1p.gradient (wExt : W1p volume TopΩ 2)) volume := by
    simpa only [hTop_univ, Measure.restrict_univ] using
      Lp.aestronglyMeasurable (W1p.gradient (wExt : W1p volume TopΩ 2))
  refine ⟨hint_rhs_norm, hint_rhs_norm.mono'
    (hcd_ψ.neg.aestronglyMeasurable.mul
      (hg_asm.inner (continuous_calField xStar ρStar).aestronglyMeasurable))
    (.of_forall fun x ↦ ?_)⟩
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (hermiteRamp_bounds hε _).1]
  refine mul_le_mul_of_nonneg_left ?_ (hermiteRamp_bounds hε _).1
  calc |⟪W1p.gradient (wExt : W1p volume TopΩ 2) x, calField xStar ρStar x⟫_ℝ|
      ≤ ‖W1p.gradient (wExt : W1p volume TopΩ 2) x‖ * ‖calField xStar ρStar x‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖W1p.gradient (wExt : W1p volume TopΩ 2) x‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_calField_le_one xStar hρStar x) (norm_nonneg _)
    _ = ‖W1p.gradient (wExt : W1p volume TopΩ 2) x‖ := mul_one _

/-- Coordinatewise Sobolev integration by parts on `ℝⁿ` against the `C¹_c` Hermite-ramped
calibration field `Ψ_ε(x) = hermiteRamp ε ⟪x - x_*, e⟫ • calField x_* ρ_* x`. -/
private lemma ibp_hermiteRamp_calField_le {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {TopΩ : Opens (EuclideanSpace ℝ (Fin n))} (hTop : TopΩ = ⊤)
    (wExt : W1p0 volume TopΩ 2)
    (hsupp_grad : ∀ᵐ x : EuclideanSpace ℝ (Fin n),
      x ∉ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        ‖W1p.gradient (wExt : W1p volume TopΩ 2) x‖ = 0)
    (xStar e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) {ρStar ε : ℝ}
    (hρStar : 0 < ρStar) (hε : 0 < ε) :
    let E := EuclideanSpace ℝ (Fin n)
    (∫ x : E, hermiteRamp ε ⟪x - xStar, e⟫_ℝ * calDiv xStar ρStar x *
        W1p.value (wExt : W1p volume TopΩ 2) x) +
      (∫ x : E, hermiteRampDeriv ε ⟪x - xStar, e⟫_ℝ * ⟪calField xStar ρStar x, e⟫_ℝ *
        W1p.value (wExt : W1p volume TopΩ 2) x) ≤
    ∫ x : E, hermiteRamp ε ⟪x - xStar, e⟫_ℝ *
      ‖W1p.gradient (wExt : W1p volume TopΩ 2) x‖ := by
  intro E
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hTop_univ : (TopΩ : Set E) = univ := by rw [hTop, Opens.coe_top]
  let ψ : E → ℝ := fun x ↦ hermiteRamp ε ⟪x - xStar, e⟫_ℝ
  let ψ' : E → ℝ := fun x ↦ hermiteRampDeriv ε ⟪x - xStar, e⟫_ℝ
  have hcd_ψ : Continuous ψ :=
    (continuous_hermiteRamp hε).comp ((continuous_id.sub continuous_const).inner continuous_const)
  let g : Fin n → E → ℝ := fun j x ↦ ψ x * (calField xStar ρStar x).ofLp j
  let ej : Fin n → E := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  obtain ⟨hg_supp, hg_lip, hsum_div⟩ := hermiteRamp_calField_div_and_lip xStar e he hρStar hε
  have hibp : ∀ j : Fin n,
      ∫ x : E, lineDeriv ℝ (g j) x (ej j) * W1p.value (wExt : W1p volume TopΩ 2) x =
        -∫ x : E, g j x * ⟪W1p.gradient (wExt : W1p volume TopΩ 2) x, ej j⟫_ℝ := fun j ↦ by
    have h := W1p.setIntegral_lineDeriv_mul_value_eq_neg (mu := volume) (Omega := TopΩ) hp_top
      (wExt : W1p volume TopΩ 2) (hg_lip j) (hg_supp j)
      (by rw [hTop_univ]; exact subset_univ _) (ej j)
    simpa only [hTop_univ, Measure.restrict_univ] using h
  have hint_lhs : ∀ j : Fin n, Integrable (fun x : E ↦
      lineDeriv ℝ (g j) x (ej j) * W1p.value (wExt : W1p volume TopΩ 2) x) volume := fun j ↦ by
    simpa only [hTop_univ, Measure.restrict_univ] using W1p.integrable_lineDeriv_mul_value
      (wExt : W1p volume TopΩ 2) (hg_lip j) (hg_supp j) (ej j)
  have hint_rhs : ∀ j : Fin n, Integrable (fun x : E ↦
      g j x * ⟪W1p.gradient (wExt : W1p volume TopΩ 2) x, ej j⟫_ℝ) volume := fun j ↦ by
    simpa only [hTop_univ, Measure.restrict_univ] using W1p.integrable_mul_inner_gradient
      (wExt : W1p volume TopΩ 2) (hg_lip j).continuous (hg_supp j) (ej j)
  have hsum_ibp :
      ∫ x : E, (∑ j : Fin n, lineDeriv ℝ (g j) x (ej j)) *
          W1p.value (wExt : W1p volume TopΩ 2) x =
        -∫ x : E, ψ x * ⟪W1p.gradient (wExt : W1p volume TopΩ 2) x,
          calField xStar ρStar x⟫_ℝ := by
    have hL : (∫ x : E, (∑ j : Fin n, lineDeriv ℝ (g j) x (ej j)) *
          W1p.value (wExt : W1p volume TopΩ 2) x) =
        ∑ j : Fin n, ∫ x : E, lineDeriv ℝ (g j) x (ej j) *
          W1p.value (wExt : W1p volume TopΩ 2) x := by
      simp_rw [Finset.sum_mul]; exact integral_finsetSum Finset.univ fun j _ ↦ hint_lhs j
    have hR : (∑ j : Fin n, -∫ x : E, g j x *
          ⟪W1p.gradient (wExt : W1p volume TopΩ 2) x, ej j⟫_ℝ) =
        -∫ x : E, ψ x * ⟪W1p.gradient (wExt : W1p volume TopΩ 2) x,
          calField xStar ρStar x⟫_ℝ := by
      rw [Finset.sum_neg_distrib, ← integral_finsetSum Finset.univ fun j _ ↦ hint_rhs j]
      congr 1; refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp_rw [g, ej, mul_assoc, ← Finset.mul_sum]; congr 1
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm, EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul,
        RCLike.inner_apply, RCLike.conj_to_real]
    exact hL.trans ((Finset.sum_congr rfl fun j _ ↦ hibp j).trans hR)
  have hv_mem : MemLp (W1p.value (wExt : W1p volume TopΩ 2)) 2 volume := by
    simpa only [hTop_univ, Measure.restrict_univ] using
      Lp.memLp (W1p.value (wExt : W1p volume TopΩ 2))
  have hint1 : Integrable (fun x : E ↦ ψ x * calDiv xStar ρStar x *
      W1p.value (wExt : W1p volume TopΩ 2) x) volume := by
    have hc : Continuous fun x : E ↦ ψ x * calDiv xStar ρStar x :=
      hcd_ψ.mul (continuous_calDiv xStar ρStar)
    have hsupp : HasCompactSupport fun x : E ↦ ψ x * calDiv xStar ρStar x := by
      refine .of_support_subset_isCompact (isCompact_closedBall xStar (3 * ρStar)) fun x hx ↦ ?_
      rw [Function.mem_support] at hx; rw [mem_closedBall, dist_eq_norm]
      by_contra hgt; exact hx (by simp [calDiv_eq_zero_of_dist_ge xStar hρStar (le_of_not_ge hgt)])
    exact (hc.memLp_of_hasCompactSupport (p := 2) hsupp).integrable_mul hv_mem
  have hint2 : Integrable (fun x : E ↦ ψ' x * ⟪calField xStar ρStar x, e⟫_ℝ *
      W1p.value (wExt : W1p volume TopΩ 2) x) volume := by
    have hc : Continuous fun x : E ↦ ψ' x * ⟪calField xStar ρStar x, e⟫_ℝ := by
      unfold ψ' hermiteRampDeriv; fun_prop
    have hsupp : HasCompactSupport fun x : E ↦ ψ' x * ⟪calField xStar ρStar x, e⟫_ℝ := by
      refine .of_support_subset_isCompact (isCompact_closedBall xStar (3 * ρStar)) fun x hx ↦ ?_
      rw [Function.mem_support] at hx; rw [mem_closedBall, dist_eq_norm]
      by_contra hgt
      exact hx (by simp [calField_eq_zero_of_dist_ge xStar hρStar (le_of_not_ge hgt)])
    exact (hc.memLp_of_hasCompactSupport (p := 2) hsupp).integrable_mul hv_mem
  have hLHS_split :
      (∫ x : E, ψ x * calDiv xStar ρStar x * W1p.value (wExt : W1p volume TopΩ 2) x) +
        (∫ x : E, ψ' x * ⟪calField xStar ρStar x, e⟫_ℝ *
          W1p.value (wExt : W1p volume TopΩ 2) x) =
      ∫ x : E, (∑ j : Fin n, lineDeriv ℝ (g j) x (ej j)) *
          W1p.value (wExt : W1p volume TopΩ 2) x := by
    rw [← integral_add hint1 hint2]; refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [hsum_div x]; ring
  obtain ⟨hint_rhs_norm, hint_rhs_ip⟩ :=
    integrable_hermiteRamp_grad_and_inner hΩ hTop wExt hsupp_grad xStar e hρStar hε
  change (∫ x : E, ψ x * calDiv xStar ρStar x * W1p.value (wExt : W1p volume TopΩ 2) x) +
      (∫ x : E, ψ' x * ⟪calField xStar ρStar x, e⟫_ℝ * W1p.value (wExt : W1p volume TopΩ 2) x) ≤
    ∫ x : E, ψ x * ‖W1p.gradient (wExt : W1p volume TopΩ 2) x‖
  have hneg_eq : -∫ x : E, ψ x *
        ⟪W1p.gradient (wExt : W1p volume TopΩ 2) x, calField xStar ρStar x⟫_ℝ =
      ∫ x : E, -(ψ x) *
        ⟪W1p.gradient (wExt : W1p volume TopΩ 2) x, calField xStar ρStar x⟫_ℝ :=
    (integral_neg _).symm.trans (integral_congr_ae (.of_forall fun _ ↦ (neg_mul _ _).symm))
  refine (hLHS_split.trans (hsum_ibp.trans hneg_eq)).trans_le
    (integral_mono hint_rhs_ip hint_rhs_norm fun x ↦ ?_)
  have hb_ψ := (hermiteRamp_bounds hε ⟪x - xStar, e⟫_ℝ).1
  have hip : -⟪W1p.gradient (wExt : W1p volume TopΩ 2) x, calField xStar ρStar x⟫_ℝ ≤
      ‖W1p.gradient (wExt : W1p volume TopΩ 2) x‖ := by
    calc -⟪W1p.gradient (wExt : W1p volume TopΩ 2) x, calField xStar ρStar x⟫_ℝ
        ≤ |⟪W1p.gradient (wExt : W1p volume TopΩ 2) x, calField xStar ρStar x⟫_ℝ| := neg_le_abs _
      _ ≤ ‖W1p.gradient (wExt : W1p volume TopΩ 2) x‖ * ‖calField xStar ρStar x‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖W1p.gradient (wExt : W1p volume TopΩ 2) x‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_calField_le_one xStar hρStar x) (norm_nonneg _)
      _ = ‖W1p.gradient (wExt : W1p volume TopΩ 2) x‖ := mul_one _
  nlinarith

private lemma tendsto_integral_hermiteRamp_mul {n : ℕ}
    (xStar e : EuclideanSpace ℝ (Fin n)) {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Integrable F volume) :
    Tendsto (fun k : ℕ ↦ ∫ x : EuclideanSpace ℝ (Fin n),
      hermiteRamp (1 / ((k : ℝ) + 1)) ⟪x - xStar, e⟫_ℝ * F x)
      atTop (𝓝 (∫ x in {x : EuclideanSpace ℝ (Fin n) | 0 < ⟪x - xStar, e⟫_ℝ}, F x)) := by
  let H := {x : EuclideanSpace ℝ (Fin n) | 0 < ⟪x - xStar, e⟫_ℝ}
  have hm_H : MeasurableSet H := (isOpen_lt continuous_const
    ((continuous_id.sub continuous_const).inner continuous_const)).measurableSet
  let εSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k : ℕ, 0 < εSeq k := fun _ ↦ by dsimp only [εSeq]; positivity
  have hε_lim : Tendsto εSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  rw [← integral_indicator hm_H]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ |F x|) (fun k ↦ ?_) hF.abs
    (fun k ↦ ?_) ?_
  · exact (((continuous_hermiteRamp (hε_pos k)).comp
      ((continuous_id.sub continuous_const).inner continuous_const)).aestronglyMeasurable).mul
      hF.aestronglyMeasurable
  · refine .of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hermiteRamp_bounds (hε_pos k) _).1]
    exact (mul_le_mul_of_nonneg_right (hermiteRamp_bounds (hε_pos k) _).2 (abs_nonneg _)).trans_eq
      (one_mul _)
  · refine .of_forall fun x ↦ ?_
    by_cases hxH : x ∈ H
    · have hpos : 0 < ⟪x - xStar, e⟫_ℝ := hxH
      rw [indicator_of_mem hxH]; refine tendsto_const_nhds.congr' ?_
      filter_upwards [hε_lim.eventually (Iio_mem_nhds hpos)] with k hk
      change F x = hermiteRamp (εSeq k) _ * F x; unfold hermiteRamp
      rw [ite_eq_right hpos.not_ge, ite_eq_right hk.not_gt, one_mul]
    · have hnp : ⟪x - xStar, e⟫_ℝ ≤ 0 := not_lt.1 hxH
      rw [indicator_of_notMem hxH]; refine tendsto_const_nhds.congr fun k ↦ ?_
      change (0 : ℝ) = hermiteRamp (εSeq k) _ * F x; unfold hermiteRamp
      rw [ite_eq_left hnp, zero_mul]

private lemma tendsto_integral_hermiteRampDeriv_mul_zero {n : ℕ}
    (xStar e : EuclideanSpace ℝ (Fin n)) {ρStar h : ℝ} (hρStar : 0 < ρStar) (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_m : AEStronglyMeasurable f volume)
    (hf_bdd : ∀ x, |f x| ≤ h) :
    Tendsto (fun k : ℕ ↦ ∫ x : EuclideanSpace ℝ (Fin n),
      hermiteRampDeriv (1 / ((k : ℝ) + 1)) ⟪x - xStar, e⟫_ℝ *
        ⟪calField xStar ρStar x, e⟫_ℝ * f x) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin n)
  let εSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k : ℕ, 0 < εSeq k := fun _ ↦ by dsimp only [εSeq]; positivity
  have hε_lim : Tendsto εSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let B_dom : E → ℝ := (closedBall xStar (3 * ρStar)).indicator fun _ ↦ (6 * h) / ρStar
  have hB_int : Integrable B_dom volume :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  have hconv0 : Tendsto (fun k : ℕ ↦ ∫ x : E,
      hermiteRampDeriv (εSeq k) ⟪x - xStar, e⟫_ℝ * ⟪calField xStar ρStar x, e⟫_ℝ * f x)
      atTop (𝓝 (∫ _x : E, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence B_dom (fun k ↦ ?_) hB_int (fun k ↦ ?_) ?_
    · have hcd : Continuous fun x : E ↦
          hermiteRampDeriv (εSeq k) ⟪x - xStar, e⟫_ℝ * ⟪calField xStar ρStar x, e⟫_ℝ := by
        unfold hermiteRampDeriv; fun_prop
      exact hcd.aestronglyMeasurable.mul hf_m
    · refine .of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs]
      by_cases hxB : x ∈ closedBall xStar (3 * ρStar)
      · rw [show B_dom x = (6 * h) / ρStar from indicator_of_mem hxB _]
        by_cases hxI : 0 < ⟪x - xStar, e⟫_ℝ ∧ ⟪x - xStar, e⟫_ℝ < εSeq k
        · have hd_b := hermiteRampDeriv_le (hε_pos k) ⟪x - xStar, e⟫_ℝ
          have hcf_e : |⟪calField xStar ρStar x, e⟫_ℝ| ≤ 2 * (εSeq k) / ρStar := by
            refine (abs_inner_calField_le xStar e hρStar x).trans ?_
            rw [abs_of_pos hxI.1]; gcongr; exact hxI.2.le
          have hfb := hf_bdd x
          rw [abs_mul, abs_mul, abs_of_nonneg hd_b.1]
          calc hermiteRampDeriv (εSeq k) ⟪x - xStar, e⟫_ℝ * |⟪calField xStar ρStar x, e⟫_ℝ| * |f x|
              ≤ (3 / (2 * εSeq k)) * (2 * εSeq k / ρStar) * h := by gcongr; exact hd_b.2
            _ = 3 * h / ρStar := by field_simp [(hε_pos k).ne', hρStar.ne']
            _ ≤ 6 * h / ρStar := by gcongr; norm_num
        · rw [hermiteRampDeriv_eq_zero_of_not_Ioo (hε_pos k) hxI, zero_mul, zero_mul, abs_zero]
          positivity
      · have hnotB : x ∉ closedBall xStar (3 * ρStar) := hxB
        rw [mem_closedBall, dist_eq_norm, not_le] at hxB
        have hcf0 : hermiteRampDeriv (εSeq k) ⟪x - xStar, e⟫_ℝ *
            ⟪calField xStar ρStar x, e⟫_ℝ = 0 := by
          rw [calField_eq_zero_of_dist_ge xStar hρStar hxB.le, inner_zero_left, mul_zero]
        dsimp only [B_dom]; rw [hcf0, zero_mul, abs_zero, indicator_of_notMem hnotB]
    · refine .of_forall fun x ↦ ?_
      by_cases hxpos : 0 < ⟪x - xStar, e⟫_ℝ
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hε_lim.eventually (Iio_mem_nhds hxpos)] with k hk
        rw [hermiteRampDeriv_eq_zero_of_not_Ioo (hε_pos k) (fun hc ↦ hk.not_gt hc.2), zero_mul,
          zero_mul]
      · exact tendsto_const_nhds.congr fun k ↦ by
          rw [hermiteRampDeriv_eq_zero_of_not_Ioo (hε_pos k) (fun hc ↦ hxpos hc.1), zero_mul,
            zero_mul]
  rwa [integral_zero] at hconv0

private lemma tendsto_hermiteRamp_norm_gradient_shell {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (w : W1p0 volume Ω 2)
    (wExt : W1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 2)
    {t h : ℝ}
    (hwExt_grad : ⇑(W1p.gradient (wExt : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 2))
      =ᵐ[volume] (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator fun x ↦
        {y : EuclideanSpace ℝ (Fin n) | t < W1p.value (w : W1p volume Ω 2) y ∧
          W1p.value (w : W1p volume Ω 2) y ≤ t + h}.indicator
          (W1p.gradient (w : W1p volume Ω 2)) x)
    (xStar e : EuclideanSpace ℝ (Fin n)) :
    let E := EuclideanSpace ℝ (Fin n)
    let H := {x : E | 0 < ⟪x - xStar, e⟫_ℝ}
    Tendsto (fun k : ℕ ↦ ∫ x : E,
        hermiteRamp (1 / ((k : ℝ) + 1)) ⟪x - xStar, e⟫_ℝ *
          ‖W1p.gradient (wExt : W1p volume (⊤ : Opens E) 2) x‖) atTop
      (𝓝 (∫ x in {x ∈ (Ω : Set E) ∩ H |
          t < W1p.value (w : W1p volume Ω 2) x ∧ W1p.value (w : W1p volume Ω 2) x ≤ t + h},
        ‖W1p.gradient (w : W1p volume Ω 2) x‖)) := by
  intro E H
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hm_H : MeasurableSet H := (isOpen_lt continuous_const
    ((continuous_id.sub continuous_const).inner continuous_const)).measurableSet
  obtain ⟨v_mk, hv_m, hv_ae⟩ := exists_measurable_ae_value_w1p0 w
  let S_mk : Set E := {x ∈ (Ω : Set E) | t < v_mk x ∧ v_mk x ≤ t + h}
  have hm_Smk : MeasurableSet S_mk := Ω.isOpen.measurableSet.inter
    ((measurableSet_lt measurable_const hv_m).inter (measurableSet_le hv_m measurable_const))
  let G_sh : E → ℝ := S_mk.indicator fun x ↦ ‖W1p.gradient (w : W1p volume Ω 2) x‖
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hG_int : Integrable G_sh volume := by
    have h0 : IntegrableOn (fun x : E ↦ ‖W1p.gradient (w : W1p volume Ω 2) x‖) (Ω : Set E) volume :=
      ((Lp.memLp (W1p.gradient (w : W1p volume Ω 2))).norm).integrable one_le_two
    exact (h0.mono_set (sep_subset _ _)).integrable_indicator hm_Smk
  have hc := tendsto_integral_hermiteRamp_mul xStar e hG_int
  have hS_ae : {x ∈ (Ω : Set E) ∩ H |
      t < W1p.value (w : W1p volume Ω 2) x ∧ W1p.value (w : W1p volume Ω 2) x ≤ t + h}
      =ᵐ[volume] S_mk ∩ H := by
    have hv_all := (ae_restrict_iff' Ω.isOpen.measurableSet).1 hv_ae
    refine ae_eq_set.2 ⟨?_, ?_⟩ <;> rw [measure_eq_zero_iff_ae_notMem] <;>
      filter_upwards [hv_all] with x hx hm
    · exact hm.2 ⟨⟨hm.1.1.1, by linarith [hx hm.1.1.1, hm.1.2.1],
        by linarith [hx hm.1.1.1, hm.1.2.2]⟩, hm.1.1.2⟩
    · exact hm.2 ⟨⟨hm.1.1.1, hm.1.2⟩, by linarith [hx hm.1.1.1, hm.1.1.2.1],
        by linarith [hx hm.1.1.1, hm.1.1.2.2]⟩
  have heq_r : ∫ x in H, G_sh x = ∫ x in {x ∈ (Ω : Set E) ∩ H |
      t < W1p.value (w : W1p volume Ω 2) x ∧ W1p.value (w : W1p volume Ω 2) x ≤ t + h},
      ‖W1p.gradient (w : W1p volume Ω 2) x‖ := by
    rw [setIntegral_congr_set hS_ae, ← integral_indicator hm_H,
      ← integral_indicator (hm_Smk.inter hm_H)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only [G_sh]
    by_cases hxS : x ∈ S_mk <;> by_cases hxH : x ∈ H
    · have hxSH : x ∈ S_mk ∩ H := ⟨hxS, hxH⟩
      rw [indicator_of_mem hxH, indicator_of_mem hxS, indicator_of_mem hxSH]
    · have hnSH : x ∉ S_mk ∩ H := fun hc ↦ hxH hc.2
      rw [indicator_of_notMem hxH, indicator_of_notMem hnSH]
    · have hnSH : x ∉ S_mk ∩ H := fun hc ↦ hxS hc.1
      rw [indicator_of_mem hxH, indicator_of_notMem hxS, indicator_of_notMem hnSH]
    · have hnSH : x ∉ S_mk ∩ H := fun hc ↦ hxS hc.1
      rw [indicator_of_notMem hxH, indicator_of_notMem hnSH]
  rw [heq_r] at hc
  refine hc.congr fun k ↦ integral_congr_ae ?_
  filter_upwards [hwExt_grad, (ae_restrict_iff' Ω.isOpen.measurableSet).1 hv_ae] with x hx1 hx2
  rw [hx1]; dsimp only [G_sh]
  by_cases hxΩ : x ∈ (Ω : Set E)
  · have hv := hx2 hxΩ
    by_cases hc_t : t < v_mk x ∧ v_mk x ≤ t + h
    · have hm_w : x ∈ {y : E | t < W1p.value (w : W1p volume Ω 2) y ∧
          W1p.value (w : W1p volume Ω 2) y ≤ t + h} := by
        rw [mem_ofPred_eq]; rwa [hv]
      have hmS : x ∈ S_mk := ⟨hxΩ, hc_t⟩
      rw [indicator_of_mem hmS, indicator_of_mem hxΩ, indicator_of_mem hm_w]
    · have hnm_w : x ∉ {y : E | t < W1p.value (w : W1p volume Ω 2) y ∧
          W1p.value (w : W1p volume Ω 2) y ≤ t + h} := by
        rw [mem_ofPred_eq]; rwa [hv]
      have hnmS : x ∉ S_mk := fun hm ↦ hc_t hm.2
      rw [indicator_of_notMem hnmS, indicator_of_mem hxΩ, indicator_of_notMem hnm_w, norm_zero,
        mul_zero]
  · have hnmS : x ∉ S_mk := fun hm ↦ hxΩ hm.1
    rw [indicator_of_notMem hnmS, indicator_of_notMem hxΩ, norm_zero, mul_zero]

/-- Integration by parts of a nonnegative shell truncation `(w - t)⁺ - (w - (t + h))⁺` on `Ω ∩ H_+`
against `calDiv xStar ρStar`, obtained by letting the Hermite ramp width `ε → 0⁺`. -/
private lemma setIntegral_shell_calDiv_halfSpace_le {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (w : W1p0 volume Ω 2)
    (xStar e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) {ρStar : ℝ} (hρStar : 0 < ρStar)
    {t h : ℝ} (ht : 0 ≤ t) (hh : 0 < h) :
    let E := EuclideanSpace ℝ (Fin n)
    let H := {x : E | 0 < ⟪x - xStar, e⟫_ℝ}
    (∫ x in (Ω : Set E) ∩ H,
        (min (max (W1p.value (w : W1p volume Ω 2) x - t) 0) h / h) * calDiv xStar ρStar x) ≤
      (1 / h) * ∫ x in {x ∈ (Ω : Set E) ∩ H |
          t < W1p.value (w : W1p volume Ω 2) x ∧ W1p.value (w : W1p volume Ω 2) x ≤ t + h},
        ‖W1p.gradient (w : W1p volume Ω 2) x‖ := by
  intro E H
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hm_H : MeasurableSet H := (isOpen_lt continuous_const
    ((continuous_id.sub continuous_const).inner continuous_const)).measurableSet
  obtain ⟨wExt, hwExt_val, hwExt_grad⟩ := exists_shell_extendByZero_w1p0 w ht hh
  have hsupp_grad : ∀ᵐ x : E, x ∉ (Ω : Set E) →
      ‖W1p.gradient (wExt : W1p volume (⊤ : Opens E) 2) x‖ = 0 := by
    filter_upwards [hwExt_grad] with x hx hnot
    exact (congrArg norm (hx.trans (indicator_of_notMem hnot _))).trans norm_zero
  let f_val : E → ℝ := (Ω : Set E).indicator fun y ↦
    min (max (W1p.value (w : W1p volume Ω 2) y - t) 0) h
  have hfm : AEStronglyMeasurable f_val volume :=
    (aestronglyMeasurable_indicator_iff Ω.isOpen.measurableSet).2
      ((((Lp.aestronglyMeasurable (W1p.value (w : W1p volume Ω 2))).sub
        aestronglyMeasurable_const).sup aestronglyMeasurable_const).inf aestronglyMeasurable_const)
  have hf_bdd : ∀ x : E, |f_val x| ≤ h := fun x ↦ by
    dsimp only [f_val]; by_cases hxΩ : x ∈ (Ω : Set E)
    · rw [indicator_of_mem hxΩ, abs_of_nonneg (le_min (le_max_right _ _) hh.le)]
      exact min_le_right _ _
    · rw [indicator_of_notMem hxΩ, abs_zero]; exact hh.le
  have hF1_int : Integrable (fun x : E ↦ calDiv xStar ρStar x * f_val x) volume :=
    ((integrable_calDiv xStar hρStar).abs.const_mul h).mono'
      ((continuous_calDiv xStar ρStar).aestronglyMeasurable.mul hfm)
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm h]
        exact mul_le_mul_of_nonneg_left (hf_bdd x) (abs_nonneg _))
  have hlim1 : Tendsto (fun k : ℕ ↦ ∫ x : E,
        hermiteRamp (1 / ((k : ℝ) + 1)) ⟪x - xStar, e⟫_ℝ * calDiv xStar ρStar x *
          W1p.value (wExt : W1p volume (⊤ : Opens E) 2) x) atTop
      (𝓝 (∫ x in (Ω : Set E) ∩ H,
        min (max (W1p.value (w : W1p volume Ω 2) x - t) 0) h * calDiv xStar ρStar x)) := by
    have hc := tendsto_integral_hermiteRamp_mul xStar e hF1_int
    have heq_lim : ∫ x in H, calDiv xStar ρStar x * f_val x =
        ∫ x in (Ω : Set E) ∩ H,
          min (max (W1p.value (w : W1p volume Ω 2) x - t) 0) h * calDiv xStar ρStar x := by
      rw [← integral_indicator hm_H, ← integral_indicator (Ω.isOpen.measurableSet.inter hm_H)]
      refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only [f_val]
      by_cases hxΩ : x ∈ (Ω : Set E) <;> by_cases hxH : x ∈ H
      · have hxΩH : x ∈ (Ω : Set E) ∩ H := ⟨hxΩ, hxH⟩
        rw [indicator_of_mem hxH, indicator_of_mem hxΩ, indicator_of_mem hxΩH, mul_comm]
      · have hnΩH : x ∉ (Ω : Set E) ∩ H := fun hc ↦ hxH hc.2
        rw [indicator_of_notMem hxH, indicator_of_notMem hnΩH]
      · have hnΩH : x ∉ (Ω : Set E) ∩ H := fun hc ↦ hxΩ hc.1
        rw [indicator_of_mem hxH, indicator_of_notMem hxΩ, indicator_of_notMem hnΩH, mul_zero]
      · have hnΩH : x ∉ (Ω : Set E) ∩ H := fun hc ↦ hxΩ hc.1
        rw [indicator_of_notMem hxH, indicator_of_notMem hnΩH]
    rw [heq_lim] at hc
    refine hc.congr fun k ↦ integral_congr_ae ?_
    filter_upwards [hwExt_val] with x hx; rw [hx]; dsimp only [f_val]; ring
  have hlim2 : Tendsto (fun k : ℕ ↦ ∫ x : E,
        hermiteRampDeriv (1 / ((k : ℝ) + 1)) ⟪x - xStar, e⟫_ℝ * ⟪calField xStar ρStar x, e⟫_ℝ *
          W1p.value (wExt : W1p volume (⊤ : Opens E) 2) x) atTop (𝓝 0) := by
    refine (tendsto_integral_hermiteRampDeriv_mul_zero xStar e hρStar hh hfm hf_bdd).congr
      fun k ↦ integral_congr_ae ?_
    filter_upwards [hwExt_val] with x hx; rw [hx]
  have hlim_rhs := tendsto_hermiteRamp_norm_gradient_shell hΩ w wExt hwExt_grad xStar e
  have hlim_le := le_of_tendsto_of_tendsto (hlim1.add hlim2) hlim_rhs
    (Eventually.of_forall fun k ↦ ibp_hermiteRamp_calField_le hΩ rfl wExt hsupp_grad xStar e he
      hρStar (by positivity : 0 < 1 / ((k : ℝ) + 1)))
  rw [add_zero] at hlim_le
  have hdiv := div_le_div_of_nonneg_right hlim_le hh.le
  have hL_div :
      (∫ x in (Ω : Set E) ∩ H,
          (min (max (W1p.value (w : W1p volume Ω 2) x - t) 0) h / h) * calDiv xStar ρStar x) =
        (∫ x in (Ω : Set E) ∩ H,
          min (max (W1p.value (w : W1p volume Ω 2) x - t) 0) h * calDiv xStar ρStar x) / h := by
    simp_rw [div_mul_eq_mul_div, integral_div]
  rw [hL_div, one_div, inv_mul_eq_div]; exact hdiv

private lemma deriv_antitone_nonpos {f : ℝ → ℝ} (hf : Antitone f) (t : ℝ) :
    deriv f t ≤ 0 := by
  by_cases hd : DifferentiableAt ℝ f t
  · refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt).mono_left
      (nhdsGT_le_nhdsNE t)) ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : t < y)
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hf hy.le)) (sub_pos.2 hy).le
  · rw [deriv_zero_of_not_differentiableAt hd]

private lemma tendsto_shell_calDiv_atTop {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (w : W1p0 volume Ω 2)
    (H : Set (EuclideanSpace ℝ (Fin n))) (hm_H : MeasurableSet H)
    (xStar : EuclideanSpace ℝ (Fin n)) {ρStar t : ℝ} (hρStar : 0 < ρStar) :
    let E := EuclideanSpace ℝ (Fin n)
    Tendsto (fun k : ℕ ↦ ∫ x in (Ω : Set E) ∩ H,
        (min (max (W1p.value (w : W1p volume Ω 2) x - t) 0) (1 / ((k : ℝ) + 1)) /
          (1 / ((k : ℝ) + 1))) * calDiv xStar ρStar x) atTop
      (𝓝 (∫ x in {x ∈ (Ω : Set E) | t < W1p.value (w : W1p volume Ω 2) x} ∩ H,
        calDiv xStar ρStar x)) := by
  intro E
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let hSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hh_pos : ∀ k : ℕ, 0 < hSeq k := fun _ ↦ by dsimp only [hSeq]; positivity
  obtain ⟨v_mk, hv_m, hv_ae⟩ := exists_measurable_ae_value_w1p0 w
  have hv_ae_H : W1p.value (w : W1p volume Ω 2) =ᵐ[volume.restrict ((Ω : Set E) ∩ H)] v_mk :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left hv_ae
  have hdom : IntegrableOn (fun x : E ↦ |calDiv xStar ρStar x|) ((Ω : Set E) ∩ H) volume :=
    (integrable_calDiv xStar hρStar).abs.integrableOn
  have hconv := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict ((Ω : Set E) ∩ H))
    (f := fun x ↦ {y : E | t < W1p.value (w : W1p volume Ω 2) y}.indicator
      (calDiv xStar ρStar) x)
    (fun x ↦ |calDiv xStar ρStar x|)
    (fun k ↦ by
      have hm0 : AEStronglyMeasurable
          (fun x ↦ min (max (W1p.value (w : W1p volume Ω 2) x - t) 0) (hSeq k) * (hSeq k)⁻¹)
          (volume.restrict ((Ω : Set E) ∩ H)) :=
        (((((Lp.aestronglyMeasurable (W1p.value (w : W1p volume Ω 2))).mono_measure
          (Measure.restrict_mono inter_subset_left le_rfl)).sub
          aestronglyMeasurable_const).sup aestronglyMeasurable_const).inf
          aestronglyMeasurable_const).mul_const _
      exact (hm0.congr (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)).mul
        (continuous_calDiv xStar ρStar).aestronglyMeasurable)
    hdom
    (fun k ↦ .of_forall fun x ↦ by
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      have hq : |min (max (W1p.value (w : W1p volume Ω 2) x - t) 0) (hSeq k) / hSeq k| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg (le_min (le_max_right _ _) (hh_pos k).le) (hh_pos k).le),
          div_le_one (hh_pos k)]; exact min_le_right _ _
      exact (mul_le_mul_of_nonneg_right hq (abs_nonneg _)).trans_eq (one_mul _))
    (.of_forall fun x ↦ by
      by_cases hwx : x ∈ {y : E | t < W1p.value (w : W1p volume Ω 2) y}
      · have hpos_d : 0 < W1p.value (w : W1p volume Ω 2) x - t := sub_pos.2 hwx
        rw [indicator_of_mem hwx]; refine tendsto_const_nhds.congr' ?_
        filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
          (Iio_mem_nhds hpos_d)] with k hk
        change _ = min (max _ 0) (hSeq k) / hSeq k * _
        rw [max_eq_left hpos_d.le, min_eq_right hk.le, div_self (hh_pos k).ne', one_mul]
      · rw [indicator_of_notMem hwx]; refine tendsto_const_nhds.congr fun k ↦ ?_
        change 0 = min (max _ 0) (hSeq k) / hSeq k * _
        rw [max_eq_right (sub_nonpos.2 (not_lt.1 hwx)), min_eq_left (hh_pos k).le, zero_div,
          zero_mul])
  refine hconv.trans_eq (congrArg 𝓝 ?_)
  have hset_eq : {x ∈ (Ω : Set E) | t < W1p.value (w : W1p volume Ω 2) x} ∩ H =
      {x : E | t < W1p.value (w : W1p volume Ω 2) x} ∩ ((Ω : Set E) ∩ H) := by
    ext x; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
  have hmk_ae : {x : E | t < W1p.value (w : W1p volume Ω 2) x} ∩ ((Ω : Set E) ∩ H) =ᵐ[volume]
      {x : E | t < v_mk x} ∩ ((Ω : Set E) ∩ H) := by
    have hv_all := (ae_restrict_iff' (Ω.isOpen.measurableSet.inter hm_H)).1 hv_ae_H
    refine ae_eq_set.2 ⟨?_, ?_⟩ <;> rw [measure_eq_zero_iff_ae_notMem] <;>
      filter_upwards [hv_all] with x hx hm
    · exact hm.2 ⟨show t < v_mk x by linarith [hx hm.1.2, show t < _ from hm.1.1], hm.1.2⟩
    · exact hm.2 ⟨show t < W1p.value (w : W1p volume Ω 2) x by
        linarith [hx hm.1.2, show t < v_mk x from hm.1.1], hm.1.2⟩
  have hm_mk : MeasurableSet {x : E | t < v_mk x} := measurableSet_lt measurable_const hv_m
  rw [hset_eq, setIntegral_congr_set hmk_ae, ← Measure.restrict_restrict hm_mk,
    ← integral_indicator hm_mk]; refine integral_congr_ae ?_
  filter_upwards [hv_ae_H] with x hx
  by_cases hwx : x ∈ {y : E | t < W1p.value (w : W1p volume Ω 2) y}
  · have hmk : x ∈ {y : E | t < v_mk y} := show t < v_mk x by linarith [hx, show t < _ from hwx]
    rw [indicator_of_mem hwx, indicator_of_mem hmk]
  · have hnmk : x ∉ {y : E | t < v_mk y} := fun hm ↦
      hwx (show t < W1p.value (w : W1p volume Ω 2) x by linarith [hx, show t < v_mk x from hm])
    rw [indicator_of_notMem hwx, indicator_of_notMem hnmk]

private lemma measurable_setIntegral_calDiv_halfSpace {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (w : W1p0 volume Ω 2)
    (H : Set (EuclideanSpace ℝ (Fin n)))
    (xStar : EuclideanSpace ℝ (Fin n)) {ρStar : ℝ} (hρStar : 0 < ρStar) :
    Measurable (fun t : ℝ ↦
      ∫ x in {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < W1p.value (w : W1p volume Ω 2) x} ∩ H, calDiv xStar ρStar x) := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let cPos : E → ℝ := fun x ↦ max (calDiv xStar ρStar x) 0
  let cNeg : E → ℝ := fun x ↦ max (-calDiv xStar ρStar x) 0
  have hcP : Integrable cPos volume := (integrable_calDiv xStar hρStar).abs.mono'
    ((continuous_calDiv xStar ρStar).max continuous_const).aestronglyMeasurable
    (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _))
  have hcN : Integrable cNeg volume := (integrable_calDiv xStar hρStar).abs.mono'
    ((continuous_calDiv xStar ρStar).neg.max continuous_const).aestronglyMeasurable
    (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (le_max_right _ _)]; exact max_le (neg_le_abs _) (abs_nonneg _))
  have haP : Antitone (fun t ↦ ∫ x in {x ∈ (Ω : Set E) |
      t < W1p.value (w : W1p volume Ω 2) x} ∩ H, cPos x) := fun _ _ hle ↦
    setIntegral_mono_set hcP.integrableOn (.of_forall fun _ ↦ le_max_right _ _)
      (Eventually.of_forall fun _ ⟨⟨hxΩ, hxt⟩, hxH⟩ ↦ ⟨⟨hxΩ, hle.trans_lt hxt⟩, hxH⟩)
  have haN : Antitone (fun t ↦ ∫ x in {x ∈ (Ω : Set E) |
      t < W1p.value (w : W1p volume Ω 2) x} ∩ H, cNeg x) := fun _ _ hle ↦
    setIntegral_mono_set hcN.integrableOn (.of_forall fun _ ↦ le_max_right _ _)
      (Eventually.of_forall fun _ ⟨⟨hxΩ, hxt⟩, hxH⟩ ↦ ⟨⟨hxΩ, hle.trans_lt hxt⟩, hxH⟩)
  have ha_eq : (fun t : ℝ ↦ ∫ x in {x ∈ (Ω : Set E) |
        t < W1p.value (w : W1p volume Ω 2) x} ∩ H, calDiv xStar ρStar x) =
      fun t ↦ (∫ x in {x ∈ (Ω : Set E) |
          t < W1p.value (w : W1p volume Ω 2) x} ∩ H, cPos x) -
        (∫ x in {x ∈ (Ω : Set E) |
          t < W1p.value (w : W1p volume Ω 2) x} ∩ H, cNeg x) := by
    ext t; rw [← integral_sub hcP.integrableOn hcN.integrableOn]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only [cPos, cNeg]
    rcases le_or_gt 0 (calDiv xStar ρStar x) with hc | hc
    · rw [max_eq_left hc, max_eq_right (neg_nonpos.2 hc), sub_zero]
    · rw [max_eq_right hc.le, max_eq_left (neg_nonneg.2 hc.le)]; ring
  rw [ha_eq]; exact haP.measurable.sub haN.measurable

private lemma sq_setIntegral_shell_grad_le_mul_slopes {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (w : W1p0 volume Ω 2)
    {H : Set (EuclideanSpace ℝ (Fin n))} (hm_H : MeasurableSet H)
    {v_mk : EuclideanSpace ℝ (Fin n) → ℝ} (hv_m : Measurable v_mk)
    (hw_max_H : W1p.value (w : W1p volume Ω 2)
      =ᵐ[volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ H)] fun x ↦ max (v_mk x) 0)
    {t h : ℝ} (ht0 : 0 < t) (hh : 0 < h) :
    let E := EuclideanSpace ℝ (Fin n)
    let μH := distributionFun (volume.restrict ((Ω : Set E) ∩ H)) (W1p.value (w : W1p volume Ω 2))
    let μ_grad : Measure E := (volume.restrict ((Ω : Set E) ∩ H)).withDensity
      fun x ↦ ENNReal.ofReal (‖W1p.gradient (w : W1p volume Ω 2) x‖ ^ 2)
    let NH := distributionFun μ_grad (W1p.value (w : W1p volume Ω 2))
    ((1 / h) * ∫ x in {x ∈ (Ω : Set E) ∩ H |
        t < W1p.value (w : W1p volume Ω 2) x ∧ W1p.value (w : W1p volume Ω 2) x ≤ t + h},
      ‖W1p.gradient (w : W1p volume Ω 2) x‖) ^ 2 ≤
      ((μH t - μH (t + h)) / h) * ((-NH (t + h) - -NH t) / h) := by
  intro E μH μ_grad NH
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hΩH_bdd : IsBounded ((Ω : Set E) ∩ H) := hΩ.subset inter_subset_left
  have hgrad_sq_int : Integrable (fun x : E ↦ ‖W1p.gradient (w : W1p volume Ω 2) x‖ ^ 2)
      (volume.restrict ((Ω : Set E) ∩ H)) := by
    have h0 := (Lp.memLp (W1p.gradient (w : W1p volume Ω 2))).integrable_norm_rpow
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    simp only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] at h0
    exact h0.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hμ_grad_fin : IsFiniteMeasure μ_grad := by
    refine ⟨?_⟩; rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hgrad_sq_int (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hv_nn_grad : W1p.value (w : W1p volume Ω 2) =ᵐ[μ_grad] fun x ↦ max (v_mk x) 0 :=
    (withDensity_absolutelyContinuous (volume.restrict ((Ω : Set E) ∩ H)) _).ae_eq hw_max_H
  let S_mk : Set E := {x ∈ (Ω : Set E) ∩ H | t < max (v_mk x) 0 ∧ max (v_mk x) 0 ≤ t + h}
  have hm_Smk : MeasurableSet S_mk := (Ω.isOpen.measurableSet.inter hm_H).inter
    ((measurableSet_lt measurable_const (hv_m.max measurable_const)).inter
      (measurableSet_le (hv_m.max measurable_const) measurable_const))
  have hS_ae : {x ∈ (Ω : Set E) ∩ H |
      t < W1p.value (w : W1p volume Ω 2) x ∧
        W1p.value (w : W1p volume Ω 2) x ≤ t + h} =ᵐ[volume] S_mk := by
    have hw_all := (ae_restrict_iff' (Ω.isOpen.measurableSet.inter hm_H)).1 hw_max_H
    refine ae_eq_set.2 ⟨?_, ?_⟩ <;> rw [measure_eq_zero_iff_ae_notMem] <;>
      filter_upwards [hw_all] with x hx hm
    · exact hm.2 ⟨hm.1.1, by linarith [hx hm.1.1, hm.1.2.1], by linarith [hx hm.1.1, hm.1.2.2]⟩
    · exact hm.2 ⟨hm.1.1, by linarith [hx hm.1.1, hm.1.2.1], by linarith [hx hm.1.1, hm.1.2.2]⟩
  have hS_fin : volume S_mk ≠ ∞ :=
    measure_ne_top_of_subset (fun _ hx ↦ hx.1) hΩH_bdd.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict S_mk) := isFiniteMeasure_restrict.2 hS_fin
  have hf1 : MemLp (fun _ : E ↦ (1 : ℝ)) 2 (volume.restrict S_mk) := memLp_const 1
  have hf2 : MemLp (fun x : E ↦ ‖W1p.gradient (w : W1p volume Ω 2) x‖) 2
      (volume.restrict S_mk) :=
    ((Lp.memLp (W1p.gradient (w : W1p volume Ω 2))).norm).mono_measure
      (Measure.restrict_mono (show S_mk ⊆ (Ω : Set E) from fun _ hx ↦ hx.1.1) le_rfl)
  have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq hf1 hf2
  simp only [one_mul, one_pow, setIntegral_const, smul_eq_mul, mul_one] at hcs
  rw [setIntegral_congr_set hS_ae]
  have hvol_S : volume.real S_mk = μH t - μH (t + h) := by
    have hμ_s : ∀ s : ℝ, 0 ≤ s →
        μH s = volume.real {x ∈ (Ω : Set E) ∩ H | s < max (v_mk x) 0} := fun s _ ↦ by
      dsimp only [μH]
      rw [distributionFun_congr_ae (volume.restrict ((Ω : Set E) ∩ H)) hw_max_H,
        distributionFun_def, Measure.real_def, Measure.real_def,
        Measure.restrict_apply' (Ω.isOpen.measurableSet.inter hm_H)]
      congr 2; ext x
      change s < |max (v_mk x) 0| ∧ x ∈ (Ω : Set E) ∩ H ↔
        x ∈ (Ω : Set E) ∩ H ∧ s < max (v_mk x) 0
      rw [abs_of_nonneg (le_max_right (v_mk x) 0)]; exact and_comm
    rw [hμ_s t ht0.le, hμ_s (t + h) (by positivity)]
    have hsub_s : {x ∈ (Ω : Set E) ∩ H | t + h < max (v_mk x) 0} ⊆
        {x ∈ (Ω : Set E) ∩ H | t < max (v_mk x) 0} :=
      fun _ ⟨hx1, hx2⟩ ↦ ⟨hx1, (lt_add_of_pos_right t hh).trans hx2⟩
    have hm_hi : MeasurableSet {x ∈ (Ω : Set E) ∩ H | t + h < max (v_mk x) 0} :=
      (Ω.isOpen.measurableSet.inter hm_H).inter
        (measurableSet_lt measurable_const (hv_m.max measurable_const))
    rw [← measureReal_sdiff hsub_s hm_hi
      (measure_ne_top_of_subset (sep_subset _ _) hΩH_bdd.measure_lt_top.ne)]; congr 1; ext x
    exact ⟨fun ⟨hx1, hx2, hx3⟩ ↦ ⟨⟨hx1, hx2⟩, fun ⟨_, hgt⟩ ↦ not_lt.2 hx3 hgt⟩,
      fun ⟨⟨hx1, hx2⟩, hx3⟩ ↦ ⟨hx1, hx2, not_lt.1 fun hgt ↦ hx3 ⟨hx1, hgt⟩⟩⟩
  have hgrad_S : ∫ x in S_mk, ‖W1p.gradient (w : W1p volume Ω 2) x‖ ^ 2 =
      -NH (t + h) - -NH t := by
    have hNH : ∀ s : ℝ, 0 ≤ s → NH s = μ_grad.real {x : E | s < max (v_mk x) 0} := fun s _ ↦ by
      dsimp only [NH]; rw [distributionFun_congr_ae μ_grad hv_nn_grad, distributionFun_def]
      congr 1; ext x; change s < |max (v_mk x) 0| ↔ s < max (v_mk x) 0
      rw [abs_of_nonneg (le_max_right (v_mk x) 0)]
    have hsub_g : {x : E | t + h < max (v_mk x) 0} ⊆ {x : E | t < max (v_mk x) 0} :=
      fun _ hx ↦ (lt_add_of_pos_right t hh).trans hx
    have hm_ghi : MeasurableSet {x : E | t + h < max (v_mk x) 0} :=
      measurableSet_lt measurable_const (hv_m.max measurable_const)
    have hsdiff : {x : E | t < max (v_mk x) 0} \ {x : E | t + h < max (v_mk x) 0} =
        (fun x : E ↦ max (v_mk x) 0) ⁻¹' Ioc t (t + h) := by
      ext x; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, not_lt.1 h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, not_lt.2 h2⟩⟩
    have hrhs_eq : -NH (t + h) - -NH t =
        μ_grad.real ((fun x : E ↦ max (v_mk x) 0) ⁻¹' Ioc t (t + h)) := by
      rw [hNH t ht0.le, hNH (t + h) (by positivity), neg_sub_neg,
        ← measureReal_sdiff hsub_g hm_ghi (measure_ne_top μ_grad _), hsdiff]
    have hm_pre : MeasurableSet ((fun x : E ↦ max (v_mk x) 0) ⁻¹' Ioc t (t + h)) :=
      (hv_m.max measurable_const) measurableSet_Ioc
    rw [hrhs_eq, measureReal_def, withDensity_apply _ hm_pre, Measure.restrict_restrict hm_pre]
    have hset_eq : (fun x : E ↦ max (v_mk x) 0) ⁻¹' Ioc t (t + h) ∩ ((Ω : Set E) ∩ H) = S_mk := by
      ext x; exact and_comm
    rw [hset_eq, ← ofReal_integral_eq_lintegral_ofReal
      (hgrad_sq_int.mono_measure
        (Measure.restrict_mono (show S_mk ⊆ (Ω : Set E) ∩ H from fun _ hx ↦ hx.1) le_rfl))
      (.of_forall fun _ ↦ sq_nonneg _),
      ENNReal.toReal_ofReal (setIntegral_nonneg hm_Smk fun _ _ ↦ sq_nonneg _)]
  rw [mul_pow, one_div, inv_pow, ← hvol_S, ← hgrad_S]
  have hsq_pos : 0 < h ^ 2 := sq_pos_of_pos hh
  calc (h ^ 2)⁻¹ * (∫ x in S_mk, ‖W1p.gradient (w : W1p volume Ω 2) x‖) ^ 2
      ≤ (h ^ 2)⁻¹ * (volume.real S_mk * ∫ x in S_mk, ‖W1p.gradient (w : W1p volume Ω 2) x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (inv_nonneg.2 hsq_pos.le)
    _ = (volume.real S_mk / h) *
          ((∫ x in S_mk, ‖W1p.gradient (w : W1p volume Ω 2) x‖ ^ 2) / h) := by
        field_simp [hh.ne']

/-- Single-half-space Sobolev coarea flux bound for any unit direction `e`. -/
private lemma setIntegral_single_halfSpace_flux_sq_div_le {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (w : W1p0 volume Ω 2)
    (hnn : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.value (w : W1p volume Ω 2))
    (xStar e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) {ρStar : ℝ} (hρStar : 0 < ρStar)
    {I : Set ℝ} (hIm : MeasurableSet I) (hI_sub : I ⊆ Ioi 0) :
    let E := EuclideanSpace ℝ (Fin n)
    let H := {x : E | 0 < ⟪x - xStar, e⟫_ℝ}
    let μH := distributionFun (volume.restrict ((Ω : Set E) ∩ H)) (W1p.value (w : W1p volume Ω 2))
    let aH : ℝ → ℝ := fun t ↦
      ∫ x in {x ∈ (Ω : Set E) | t < W1p.value (w : W1p volume Ω 2) x} ∩ H, calDiv xStar ρStar x
    IntegrableOn (fun t ↦ max (aH t) 0 ^ 2 / (-deriv μH t)) I volume ∧
      (∀ᵐ t ∂volume.restrict I, -deriv μH t = 0 → max (aH t) 0 = 0) ∧
      (∫ t in I, max (aH t) 0 ^ 2 / (-deriv μH t) ≤
        ∫ x in {x ∈ (Ω : Set E) ∩ H | W1p.value (w : W1p volume Ω 2) x ∈ I},
          ‖W1p.gradient (w : W1p volume Ω 2) x‖ ^ 2) := by
  intro E H μH aH
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hm_H : MeasurableSet H := (isOpen_lt continuous_const
    ((continuous_id.sub continuous_const).inner continuous_const)).measurableSet
  have hΩH_bdd : IsBounded ((Ω : Set E) ∩ H) := hΩ.subset inter_subset_left
  have : IsFiniteMeasure (volume.restrict ((Ω : Set E) ∩ H)) :=
    isFiniteMeasure_restrict.2 hΩH_bdd.measure_lt_top.ne
  have hanti_μ : Monotone (fun t : ℝ ↦ -μH t) :=
    fun _ _ hle ↦ neg_le_neg (antitone_distributionFun _ _ hle)
  let M_μ : Measure ℝ := hanti_μ.stieltjesFunction.measure
  have hst_μ_apply : ⇑hanti_μ.stieltjesFunction = fun t ↦ -μH t :=
    funext fun t ↦ (continuousWithinAt_distributionFun_Ici _ _ t).neg.rightLim_eq
  let μ_grad : Measure E :=
    (volume.restrict ((Ω : Set E) ∩ H)).withDensity
      fun x ↦ ENNReal.ofReal (‖W1p.gradient (w : W1p volume Ω 2) x‖ ^ 2)
  have hgrad_sq_int : Integrable (fun x : E ↦ ‖W1p.gradient (w : W1p volume Ω 2) x‖ ^ 2)
      (volume.restrict ((Ω : Set E) ∩ H)) := by
    have h0 := (Lp.memLp (W1p.gradient (w : W1p volume Ω 2))).integrable_norm_rpow
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    simp only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] at h0
    exact h0.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hμ_grad_fin : IsFiniteMeasure μ_grad := by
    refine ⟨?_⟩; rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hgrad_sq_int (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  let NH := distributionFun μ_grad (W1p.value (w : W1p volume Ω 2))
  have hanti_N : Monotone (fun t : ℝ ↦ -NH t) :=
    fun _ _ hle ↦ neg_le_neg (antitone_distributionFun _ _ hle)
  let M_N : Measure ℝ := hanti_N.stieltjesFunction.measure
  have hst_N_apply : ⇑hanti_N.stieltjesFunction = fun t ↦ -NH t :=
    funext fun t ↦ (continuousWithinAt_distributionFun_Ici _ _ t).neg.rightLim_eq
  have hM_N_fin : IsFiniteMeasure M_N := by
    have hU : (univ : Set ℝ) = ⋃ k : ℕ, Ioc (-(k : ℝ)) (k : ℝ) := by
      ext t; simp only [mem_univ, mem_iUnion, mem_Ioc, true_iff]
      obtain ⟨k, _⟩ := exists_nat_ge |t|
      exact ⟨k + 1, by push_cast; linarith [neg_abs_le t], by push_cast; linarith [le_abs_self t]⟩
    have hm : Monotone (fun k : ℕ ↦ Ioc (-(k : ℝ)) (k : ℝ)) := fun _ _ hij ↦
      Ioc_subset_Ioc (neg_le_neg (Nat.cast_le.2 hij)) (Nat.cast_le.2 hij)
    refine ⟨?_⟩; rw [hU, hm.measure_iUnion]
    refine (iSup_le fun k ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := μ_grad.real univ))
    rw [hanti_N.stieltjesFunction.measure_Ioc, hst_N_apply]; refine ENNReal.ofReal_le_ofReal ?_
    have h1 := distributionFun_nonneg μ_grad (⇑(W1p.value (w : W1p volume Ω 2))) (k : ℝ)
    have h2 := distributionFun_le_measureReal_univ μ_grad
      (⇑(W1p.value (w : W1p volume Ω 2))) (-(k : ℝ))
    dsimp only; linarith
  obtain ⟨v_mk, hv_m, hv_ae⟩ := exists_measurable_ae_value_w1p0 w
  have hnn_H : 0 ≤ᵐ[volume.restrict ((Ω : Set E) ∩ H)] W1p.value (w : W1p volume Ω 2) :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left hnn
  have hv_ae_H : W1p.value (w : W1p volume Ω 2) =ᵐ[volume.restrict ((Ω : Set E) ∩ H)] v_mk :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left hv_ae
  let ν_grad : Measure ℝ := μ_grad.map (fun x ↦ max (v_mk x) 0)
  have hw_max_H : W1p.value (w : W1p volume Ω 2) =ᵐ[volume.restrict ((Ω : Set E) ∩ H)]
      fun x ↦ max (v_mk x) 0 := by
    filter_upwards [hv_ae_H, hnn_H] with x hx1 (hx2 : 0 ≤ _)
    exact hx1.trans (max_eq_left (by linarith)).symm
  have hv_nn_grad : W1p.value (w : W1p volume Ω 2) =ᵐ[μ_grad] fun x ↦ max (v_mk x) 0 :=
    (withDensity_absolutelyContinuous (volume.restrict ((Ω : Set E) ∩ H)) _).ae_eq hw_max_H
  have hM_N_eq_ν : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → M_N (Ioc a b) = ν_grad (Ioc a b) := by
    intro a b ha hab
    rw [hanti_N.stieltjesFunction.measure_Ioc, hst_N_apply,
      Measure.map_apply (hv_m.max measurable_const) measurableSet_Ioc]
    have hNH : ∀ s : ℝ, 0 ≤ s → NH s = μ_grad.real {x : E | s < max (v_mk x) 0} := fun s _ ↦ by
      dsimp only [NH]; rw [distributionFun_congr_ae μ_grad hv_nn_grad, distributionFun_def]
      congr 1; ext x; change s < |max (v_mk x) 0| ↔ s < max (v_mk x) 0
      rw [abs_of_nonneg (le_max_right (v_mk x) 0)]
    dsimp only; rw [hNH a ha, hNH b (ha.trans hab)]
    have hsub_set : {x : E | b < max (v_mk x) 0} ⊆ {x : E | a < max (v_mk x) 0} :=
      fun _ hx ↦ hab.trans_lt hx
    have hm_b : MeasurableSet {x : E | b < max (v_mk x) 0} :=
      measurableSet_lt measurable_const (hv_m.max measurable_const)
    have hsdiff : {x : E | a < max (v_mk x) 0} \ {x : E | b < max (v_mk x) 0} =
        (fun x : E ↦ max (v_mk x) 0) ⁻¹' Ioc a b := by
      ext x; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, not_lt.1 h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, not_lt.2 h2⟩⟩
    rw [show -μ_grad.real {x : E | b < max (v_mk x) 0} - -μ_grad.real {x : E | a < max (v_mk x) 0} =
        μ_grad.real {x : E | a < max (v_mk x) 0} - μ_grad.real {x : E | b < max (v_mk x) 0} by ring,
      ← measureReal_sdiff hsub_set hm_b (measure_ne_top μ_grad _), hsdiff,
      ofReal_measureReal (measure_ne_top μ_grad _)]
  have hM_N_restrict : M_N.restrict (Ioi 0) = ν_grad.restrict (Ioi 0) := by
    refine Measure.ext_of_Ioc _ _ fun a b hab ↦ ?_
    rcases le_or_gt b 0 with hb0 | hb0
    · have hempty : Ioc a b ∩ Ioi 0 = ∅ := by
        ext s; simp only [mem_inter_iff, mem_Ioc, mem_Ioi, mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, hsb⟩, hs0⟩; linarith
      rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
        hempty, measure_empty, measure_empty]
    · rcases le_or_gt 0 a with ha0 | ha0
      · have hinter : Ioc a b ∩ Ioi 0 = Ioc a b := inter_eq_left.2 fun _ hs ↦ ha0.trans_lt hs.1
        rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
          hinter, hM_N_eq_ν ha0 hab.le]
      · have hinter : Ioc a b ∩ Ioi 0 = Ioc 0 b := by
          ext s; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
          exact ⟨fun ⟨⟨_, hsb⟩, hs0⟩ ↦ ⟨hs0, hsb⟩, fun ⟨hs0, hsb⟩ ↦ ⟨⟨ha0.trans hs0, hsb⟩, hs0⟩⟩
        rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
          hinter, hM_N_eq_ν le_rfl hb0.le]
  have hae_pt : ∀ᵐ t ∂volume.restrict (Ioi 0),
      max (aH t) 0 ^ 2 ≤ (-deriv μH t) * (M_N.rnDeriv volume t).toReal := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hanti_μ.stieltjesFunction.ae_hasDerivAt,
      hanti_N.stieltjesFunction.ae_hasDerivAt] with t hd_μ hd_N (ht0 : 0 < t)
    have hd_μ' : HasDerivAt μH (-(M_μ.rnDeriv volume t).toReal) t := by
      have h1 : HasDerivAt (fun s ↦ -μH s) ((M_μ.rnDeriv volume t).toReal) t := by
        simpa only [hst_μ_apply] using hd_μ
      simpa only [neg_neg] using h1.fun_neg
    have hd_N' : HasDerivAt (fun s ↦ -NH s) ((M_N.rnDeriv volume t).toReal) t := by
      simpa only [hst_N_apply] using hd_N
    rw [show -deriv μH t = (M_μ.rnDeriv volume t).toReal by rw [hd_μ'.deriv, neg_neg]]
    rcases le_or_gt (aH t) 0 with ha_np | ha_pos
    · rw [max_eq_right ha_np, sq, zero_mul]; positivity
    rw [max_eq_left ha_pos.le]
    let hSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hh_pos : ∀ k : ℕ, 0 < hSeq k := fun _ ↦ by dsimp only [hSeq]; positivity
    have ht_add_lim : Tendsto (fun k : ℕ ↦ t + hSeq k) atTop (𝓝[≠] t) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun k ↦ (lt_add_of_pos_right t (hh_pos k)).ne')
      simpa only [add_zero] using
        (tendsto_const_nhds (x := t)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hLHS_lim : Tendsto (fun k : ℕ ↦ ∫ x in (Ω : Set E) ∩ H,
        (min (max (W1p.value (w : W1p volume Ω 2) x - t) 0) (hSeq k) / hSeq k) *
          calDiv xStar ρStar x) atTop (𝓝 (aH t)) :=
      tendsto_shell_calDiv_atTop w H hm_H xStar hρStar
    have hslope_μ : Tendsto (fun k : ℕ ↦ (μH t - μH (t + hSeq k)) / hSeq k) atTop
        (𝓝 ((M_μ.rnDeriv volume t).toReal)) := by
      have hneg := ((hasDerivAt_iff_tendsto_slope.1 hd_μ').comp ht_add_lim).neg
      rw [neg_neg] at hneg
      refine hneg.congr fun k ↦ ?_; dsimp only [Function.comp_apply]; rw [slope_def_field]; ring
    have hslope_N : Tendsto (fun k : ℕ ↦ (-NH (t + hSeq k) - -NH t) / hSeq k) atTop
        (𝓝 ((M_N.rnDeriv volume t).toReal)) := by
      refine ((hasDerivAt_iff_tendsto_slope.1 hd_N').comp ht_add_lim).congr fun k ↦ ?_
      dsimp only [Function.comp_apply]; rw [slope_def_field]; ring
    have hev_pos : ∀ᶠ k : ℕ in atTop,
        0 ≤ ∫ x in (Ω : Set E) ∩ H,
          (min (max (W1p.value (w : W1p volume Ω 2) x - t) 0) (hSeq k) / hSeq k) *
            calDiv xStar ρStar x :=
      (hLHS_lim.eventually (Ioi_mem_nhds ha_pos)).mono fun _ (hk : 0 < _) ↦ hk.le
    have hev_sq : ∀ᶠ k : ℕ in atTop,
        (∫ x in (Ω : Set E) ∩ H,
          (min (max (W1p.value (w : W1p volume Ω 2) x - t) 0) (hSeq k) / hSeq k) *
            calDiv xStar ρStar x) ^ 2 ≤
          ((μH t - μH (t + hSeq k)) / hSeq k) * ((-NH (t + hSeq k) - -NH t) / hSeq k) := by
      filter_upwards [hev_pos] with k hk_nn
      exact (pow_le_pow_left₀ hk_nn
        (setIntegral_shell_calDiv_halfSpace_le hΩ w xStar e he hρStar ht0.le (hh_pos k)) 2).trans
        (sq_setIntegral_shell_grad_le_mul_slopes hΩ w hm_H hv_m hw_max_H ht0 (hh_pos k))
    exact le_of_tendsto_of_tendsto (hLHS_lim.pow 2) (hslope_μ.mul hslope_N) hev_sq
  have hanti_μH : Antitone μH := antitone_distributionFun _ _
  have hae_div : ∀ᵐ t ∂volume.restrict I,
      max (aH t) 0 ^ 2 / (-deriv μH t) ≤ (M_N.rnDeriv volume t).toReal := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hI_sub hae_pt] with t ht
    rcases eq_or_lt_of_le (neg_nonneg.2 (deriv_antitone_nonpos hanti_μH t))
      with hd0 | hd_pos
    · rw [← hd0, div_zero]; exact ENNReal.toReal_nonneg
    · rw [div_le_iff₀ hd_pos, mul_comm]; exact ht
  have hm_aH : Measurable aH := measurable_setIntegral_calDiv_halfSpace w H xStar hρStar
  have hrn_lint_le : ∫⁻ t in I, M_N.rnDeriv volume t ≤ M_N I := by
    rw [← withDensity_apply _ hIm]; exact Measure.withDensity_rnDeriv_le M_N volume I
  have hrn_int : IntegrableOn (fun t ↦ (M_N.rnDeriv volume t).toReal) I volume :=
    integrable_toReal_of_lintegral_ne_top
      (Measure.measurable_rnDeriv M_N volume).aemeasurable.restrict
      (ne_top_of_le_ne_top (measure_ne_top M_N I) hrn_lint_le)
  have hm_FH : Measurable (fun t ↦ max (aH t) 0 ^ 2 / (-deriv μH t)) :=
    (((hm_aH.max measurable_const).pow_const 2).div (measurable_deriv μH).neg)
  have hFH_nn : ∀ t : ℝ, 0 ≤ max (aH t) 0 ^ 2 / (-deriv μH t) := fun t ↦
    div_nonneg (sq_nonneg _) (neg_nonneg.2 (deriv_antitone_nonpos hanti_μH t))
  have hFH_int : IntegrableOn (fun t ↦ max (aH t) 0 ^ 2 / (-deriv μH t)) I volume :=
    hrn_int.mono' hm_FH.aestronglyMeasurable
      (hae_div.mono fun t ht ↦ by rw [Real.norm_of_nonneg (hFH_nn t)]; exact ht)
  have hae_zero : ∀ᵐ t ∂volume.restrict I, -deriv μH t = 0 → max (aH t) 0 = 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hI_sub hae_pt] with t ht hd0
    rw [hd0, zero_mul] at ht; nlinarith [le_max_right (aH t) 0]
  refine ⟨hFH_int, hae_zero, ?_⟩
  have hint_le_rn : ∫ t in I, max (aH t) 0 ^ 2 / (-deriv μH t) ≤
      ∫ t in I, (M_N.rnDeriv volume t).toReal := integral_mono_ae hFH_int hrn_int hae_div
  have hMN_eq_νI : M_N I = ν_grad I := by
    rw [← inter_eq_left.2 hI_sub, ← Measure.restrict_apply hIm, hM_N_restrict,
      Measure.restrict_apply hIm, inter_eq_left.2 hI_sub]
  let S_I_mk : Set E := {x ∈ (Ω : Set E) ∩ H | max (v_mk x) 0 ∈ I}
  have hSI_ae : {x ∈ (Ω : Set E) ∩ H | W1p.value (w : W1p volume Ω 2) x ∈ I} =ᵐ[volume] S_I_mk := by
    have hw_all := (ae_restrict_iff' (Ω.isOpen.measurableSet.inter hm_H)).1 hw_max_H
    refine ae_eq_set.2 ⟨?_, ?_⟩ <;> rw [measure_eq_zero_iff_ae_notMem] <;>
      filter_upwards [hw_all] with x hx hm
    · have hmem : W1p.value (w : W1p volume Ω 2) x ∈ I := hm.1.2
      rw [hx hm.1.1] at hmem; exact hm.2 ⟨hm.1.1, hmem⟩
    · have hmem : max (v_mk x) 0 ∈ I := hm.1.2
      rw [← hx hm.1.1] at hmem; exact hm.2 ⟨hm.1.1, hmem⟩
  have hνI_eq : ν_grad I = ENNReal.ofReal
      (∫ x in {x ∈ (Ω : Set E) ∩ H | W1p.value (w : W1p volume Ω 2) x ∈ I},
        ‖W1p.gradient (w : W1p volume Ω 2) x‖ ^ 2) := by
    rw [setIntegral_congr_set hSI_ae, Measure.map_apply (hv_m.max measurable_const) hIm,
      withDensity_apply _ ((hv_m.max measurable_const) hIm),
      Measure.restrict_restrict ((hv_m.max measurable_const) hIm)]
    have hset_eq : (fun x : E ↦ max (v_mk x) 0) ⁻¹' I ∩ ((Ω : Set E) ∩ H) = S_I_mk := by
      ext x; exact and_comm
    rw [hset_eq, ofReal_integral_eq_lintegral_ofReal
      (hgrad_sq_int.mono_measure
        (Measure.restrict_mono (show S_I_mk ⊆ (Ω : Set E) ∩ H from fun _ hx ↦ hx.1) le_rfl))
      (.of_forall fun _ ↦ sq_nonneg _)]
  have hrn_le_rhs : ∫ t in I, (M_N.rnDeriv volume t).toReal ≤
      ∫ x in {x ∈ (Ω : Set E) ∩ H | W1p.value (w : W1p volume Ω 2) x ∈ I},
        ‖W1p.gradient (w : W1p volume Ω 2) x‖ ^ 2 := by
    refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).1 ?_
    calc ENNReal.ofReal (∫ t in I, (M_N.rnDeriv volume t).toReal)
        = ∫⁻ t in I, ENNReal.ofReal ((M_N.rnDeriv volume t).toReal) :=
          ofReal_integral_eq_lintegral_ofReal hrn_int (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      _ = ∫⁻ t in I, M_N.rnDeriv volume t := by
          refine setLIntegral_congr_fun_ae hIm ?_
          filter_upwards [Measure.rnDeriv_ne_top M_N volume] with t hnt _
          exact ENNReal.ofReal_toReal hnt
      _ ≤ M_N I := hrn_lint_le
      _ = ENNReal.ofReal (∫ x in {x ∈ (Ω : Set E) ∩ H | W1p.value (w : W1p volume Ω 2) x ∈ I},
            ‖W1p.gradient (w : W1p volume Ω 2) x‖ ^ 2) := hMN_eq_νI.trans hνI_eq
  exact hint_le_rn.trans hrn_le_rhs

/-- **Half-space Sobolev coarea flux inequality** (`\label{thm:hsc-coarea-flux}`): for `n ≥ 2`,
bounded open `Ω ⊆ ℝⁿ`, nonnegative `w ∈ W^{1,2}_0(Ω)`, `x_* ∈ ℝⁿ`, `ρ_* > 0`, unit `e ∈ ℝⁿ`, and
measurable `I ⊆ (0, ∞)`, `μ_+` and `μ_-` sum to `μ_w` (hence `-μ_+' - μ_-' = -μ_w'` a.e.) and
`∫_I (max(a_+(t), 0)² / (-μ_+'(t)) + max(a_-(t), 0)² / (-μ_-'(t))) dt ≤ ∫_{w ∈ I} ‖∇w‖²`. -/
theorem setIntegral_halfSpace_flux_sq_div_le {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (w : W1p0 volume Ω 2)
    (hnn : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.value (w : W1p volume Ω 2))
    (xStar e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) {ρStar : ℝ} (hρStar : 0 < ρStar)
    {I : Set ℝ} (hIm : MeasurableSet I) (hI_sub : I ⊆ Ioi 0) :
    let E := EuclideanSpace ℝ (Fin n)
    let Hpos := {x : E | 0 < ⟪x - xStar, e⟫_ℝ}
    let Hneg := {x : E | ⟪x - xStar, e⟫_ℝ < 0}
    let μw := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (w : W1p volume Ω 2))
    let μpos := distributionFun (volume.restrict ((Ω : Set E) ∩ Hpos))
      (W1p.value (w : W1p volume Ω 2))
    let μneg := distributionFun (volume.restrict ((Ω : Set E) ∩ Hneg))
      (W1p.value (w : W1p volume Ω 2))
    let apos : ℝ → ℝ := fun t ↦
      ∫ x in {x ∈ (Ω : Set E) | t < W1p.value (w : W1p volume Ω 2) x} ∩ Hpos, calDiv xStar ρStar x
    let aneg : ℝ → ℝ := fun t ↦
      ∫ x in {x ∈ (Ω : Set E) | t < W1p.value (w : W1p volume Ω 2) x} ∩ Hneg, calDiv xStar ρStar x
    Antitone μpos ∧ Antitone μneg ∧
      (∀ t : ℝ, deriv μpos t ≤ 0 ∧ deriv μneg t ≤ 0) ∧
      (∀ t : ℝ, μw t = μpos t + μneg t) ∧
      (∀ᵐ t ∂volume, -deriv μw t = -deriv μpos t + -deriv μneg t) ∧
      (∀ᵐ t ∂volume.restrict I, -deriv μpos t = 0 → max (apos t) 0 = 0) ∧
      (∀ᵐ t ∂volume.restrict I, -deriv μneg t = 0 → max (aneg t) 0 = 0) ∧
      IntegrableOn (fun t ↦ max (apos t) 0 ^ 2 / (-deriv μpos t) +
        max (aneg t) 0 ^ 2 / (-deriv μneg t)) I volume ∧
      (∫ t in I, (max (apos t) 0 ^ 2 / (-deriv μpos t) + max (aneg t) 0 ^ 2 / (-deriv μneg t)) ≤
        ∫ x in {x ∈ (Ω : Set E) | W1p.value (w : W1p volume Ω 2) x ∈ I},
          ‖W1p.gradient (w : W1p volume Ω 2) x‖ ^ 2) := by
  intro E Hpos Hneg μw μpos μneg apos aneg
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hm_Hpos : MeasurableSet Hpos := (isOpen_lt continuous_const
    ((continuous_id.sub continuous_const).inner continuous_const)).measurableSet
  have hm_Hneg : MeasurableSet Hneg := (isOpen_lt
    ((continuous_id.sub continuous_const).inner continuous_const) continuous_const).measurableSet
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict ((Ω : Set E) ∩ Hpos)) :=
    isFiniteMeasure_restrict.2 (hΩ.subset inter_subset_left).measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict ((Ω : Set E) ∩ Hneg)) :=
    isFiniteMeasure_restrict.2 (hΩ.subset inter_subset_left).measure_lt_top.ne
  have hanti_pos : Antitone μpos := antitone_distributionFun _ _
  have hanti_neg : Antitone μneg := antitone_distributionFun _ _
  have hderiv_np : ∀ t : ℝ, deriv μpos t ≤ 0 ∧ deriv μneg t ≤ 0 := fun t ↦
    ⟨deriv_antitone_nonpos hanti_pos t, deriv_antitone_nonpos hanti_neg t⟩
  set Hzero : Set E := {x : E | ⟪x - xStar, e⟫_ℝ = 0}
  have hHzero_null : volume Hzero = 0 := by
    have hm0 : MeasurableSet {y : E | ⟪y, e⟫_ℝ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const |>.measurableSet
    have hpre : Hzero = (· - xStar) ⁻¹' {y : E | ⟪y, e⟫_ℝ = 0} := rfl
    rw [hpre, (measurePreserving_sub_right volume xStar).measure_preimage hm0.nullMeasurableSet]
    exact volume_hyperplane_ortho_eq_zero he
  have hdisj_H : Disjoint Hpos Hneg := Set.disjoint_left.2 fun x h1 h2 ↦ by
    have hp : 0 < ⟪x - xStar, e⟫_ℝ := h1; have hn : ⟪x - xStar, e⟫_ℝ < 0 := h2; linarith
  obtain ⟨v_mk, hv_m, hv_ae⟩ := exists_measurable_ae_value_w1p0 w
  have hae_split : ∀ S : Set E, S =ᵐ[volume] (S ∩ Hpos) ∪ (S ∩ Hneg) := fun S ↦ by
    refine ae_eq_set.2 ⟨?_, measure_mono_null (fun x ⟨hx, hnot⟩ ↦
        False.elim (hnot (hx.elim And.left And.left))) measure_empty⟩
    refine measure_mono_null (fun x ⟨hxS, hnot⟩ ↦ ?_) hHzero_null; change ⟪x - xStar, e⟫_ℝ = 0
    rcases lt_trichotomy ⟪x - xStar, e⟫_ℝ 0 with hlt | heq0 | hgt
    · exact False.elim (hnot (Or.inr ⟨hxS, hlt⟩))
    · exact heq0
    · exact False.elim (hnot (Or.inl ⟨hxS, hgt⟩))
  have hμ_sum : ∀ t : ℝ, μw t = μpos t + μneg t := fun t ↦ by
    have hw_eq : μw t = volume.real {x ∈ (Ω : Set E) | t < |v_mk x|} := by
      dsimp only [μw]
      rw [distributionFun_congr_ae (volume.restrict (Ω : Set E)) hv_ae, distributionFun_restrict_eq]
    have hside : ∀ {H : Set E} (_hmH : MeasurableSet H),
        distributionFun (volume.restrict ((Ω : Set E) ∩ H)) (W1p.value (w : W1p volume Ω 2)) t =
          volume.real ({x ∈ (Ω : Set E) | t < |v_mk x|} ∩ H) := fun {H} hmH ↦ by
      rw [distributionFun_congr_ae (volume.restrict ((Ω : Set E) ∩ H))
        (ae_restrict_of_ae_restrict_of_subset inter_subset_left hv_ae),
        distributionFun_def, Measure.real_def, Measure.real_def,
        Measure.restrict_apply' (Ω.isOpen.measurableSet.inter hmH)]
      congr 2; ext x; exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h2, h1⟩, h3⟩, fun ⟨⟨h2, h1⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
    dsimp only [μpos, μneg]; rw [hw_eq, hside hm_Hpos, hside hm_Hneg]
    let St : Set E := {x ∈ (Ω : Set E) | t < |v_mk x|}
    have hm_St : MeasurableSet St :=
      Ω.isOpen.measurableSet.inter (measurableSet_lt measurable_const hv_m.norm)
    have hfin_St : volume St ≠ ∞ := measure_ne_top_of_subset (sep_subset _ _) hΩ.measure_lt_top.ne
    rw [measureReal_congr (hae_split St), measureReal_def,
      measure_union (hdisj_H.mono inter_subset_right inter_subset_right) (hm_St.inter hm_Hneg),
      ENNReal.toReal_add (measure_ne_top_of_subset inter_subset_left hfin_St)
        (measure_ne_top_of_subset inter_subset_left hfin_St), ← measureReal_def, ← measureReal_def]
  have hderiv_sum : ∀ᵐ t ∂volume, -deriv μw t = -deriv μpos t + -deriv μneg t := by
    have hm_pos : Monotone (fun t : ℝ ↦ -μpos t) := fun _ _ h ↦ neg_le_neg (hanti_pos h)
    have hm_neg : Monotone (fun t : ℝ ↦ -μneg t) := fun _ _ h ↦ neg_le_neg (hanti_neg h)
    filter_upwards [Monotone.ae_hasDerivAt hm_pos, Monotone.ae_hasDerivAt hm_neg] with t hdp hdn
    have hdp' := hdp.fun_neg.congr_of_eventuallyEq (.of_forall fun s ↦ (neg_neg (μpos s)).symm)
    have hdn' := hdn.fun_neg.congr_of_eventuallyEq (.of_forall fun s ↦ (neg_neg (μneg s)).symm)
    have hdw := (hdp'.fun_add hdn').congr_of_eventuallyEq (.of_forall hμ_sum)
    rw [hdp'.deriv, hdn'.deriv, hdw.deriv]; ring
  obtain ⟨hInt_pos, hZero_pos, hLe_pos⟩ :=
    setIntegral_single_halfSpace_flux_sq_div_le hΩ w hnn xStar e he hρStar hIm hI_sub
  have hne_norm : ‖-e‖ = 1 := by rw [norm_neg]; exact he
  have hHneg_eq : {x : E | 0 < ⟪x - xStar, -e⟫_ℝ} = Hneg := by ext x; simp [Hneg]
  obtain ⟨hInt_neg0, hZero_neg0, hLe_neg0⟩ :=
    setIntegral_single_halfSpace_flux_sq_div_le hΩ w hnn xStar (-e) hne_norm hρStar hIm hI_sub
  dsimp only at hInt_neg0 hZero_neg0 hLe_neg0
  rw [hHneg_eq] at hInt_neg0 hZero_neg0 hLe_neg0
  refine ⟨hanti_pos, hanti_neg, hderiv_np, hμ_sum, hderiv_sum, hZero_pos, hZero_neg0,
    hInt_pos.add hInt_neg0, ?_⟩
  rw [integral_add hInt_pos hInt_neg0]
  have hRHS_split :
      (∫ x in {x ∈ (Ω : Set E) ∩ Hpos | W1p.value (w : W1p volume Ω 2) x ∈ I},
          ‖W1p.gradient (w : W1p volume Ω 2) x‖ ^ 2) +
        (∫ x in {x ∈ (Ω : Set E) ∩ Hneg | W1p.value (w : W1p volume Ω 2) x ∈ I},
          ‖W1p.gradient (w : W1p volume Ω 2) x‖ ^ 2) =
      ∫ x in {x ∈ (Ω : Set E) | W1p.value (w : W1p volume Ω 2) x ∈ I},
        ‖W1p.gradient (w : W1p volume Ω 2) x‖ ^ 2 := by
    let A_mk : Set E := {x ∈ (Ω : Set E) | v_mk x ∈ I}
    have hm_Amk : MeasurableSet A_mk := Ω.isOpen.measurableSet.inter (hv_m hIm)
    have hv_all := (ae_restrict_iff' Ω.isOpen.measurableSet).1 hv_ae
    have hA_ae : {x ∈ (Ω : Set E) | W1p.value (w : W1p volume Ω 2) x ∈ I} =ᵐ[volume] A_mk := by
      refine ae_eq_set.2 ⟨?_, ?_⟩ <;> rw [measure_eq_zero_iff_ae_notMem] <;>
        filter_upwards [hv_all] with x hx hm
      · have h2 : W1p.value (w : W1p volume Ω 2) x ∈ I := hm.1.2
        rw [hx hm.1.1] at h2; exact hm.2 ⟨hm.1.1, h2⟩
      · have h2 : v_mk x ∈ I := hm.1.2
        rw [← hx hm.1.1] at h2; exact hm.2 ⟨hm.1.1, h2⟩
    have hside_ae : ∀ H : Set E,
        {x ∈ (Ω : Set E) ∩ H | W1p.value (w : W1p volume Ω 2) x ∈ I} =ᵐ[volume] A_mk ∩ H :=
      fun H ↦ by
        refine ae_eq_set.2 ⟨?_, ?_⟩ <;> rw [measure_eq_zero_iff_ae_notMem] <;>
          filter_upwards [hv_all] with x hx hm
        · have h2 : W1p.value (w : W1p volume Ω 2) x ∈ I := hm.1.2
          rw [hx hm.1.1.1] at h2; exact hm.2 ⟨⟨hm.1.1.1, h2⟩, hm.1.1.2⟩
        · have h2 : v_mk x ∈ I := hm.1.1.2
          rw [← hx hm.1.1.1] at h2; exact hm.2 ⟨⟨hm.1.1.1, hm.1.2⟩, h2⟩
    have hgrad_Ω : IntegrableOn
        (fun x : E ↦ ‖W1p.gradient (w : W1p volume Ω 2) x‖ ^ 2) (Ω : Set E) volume := by
      have h0 := (Lp.memLp (W1p.gradient (w : W1p volume Ω 2))).integrable_norm_rpow
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      simp only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] at h0; exact h0
    have heq1 := setIntegral_congr_set
      (f := fun x : E ↦ ‖W1p.gradient (w : W1p volume Ω 2) x‖ ^ 2) (hside_ae Hpos)
    have heq2 := setIntegral_congr_set
      (f := fun x : E ↦ ‖W1p.gradient (w : W1p volume Ω 2) x‖ ^ 2) (hside_ae Hneg)
    have heq3 := setIntegral_congr_set
      (f := fun x : E ↦ ‖W1p.gradient (w : W1p volume Ω 2) x‖ ^ 2)
      (hA_ae.trans (hae_split A_mk))
    exact (congrArg₂ (· + ·) heq1 heq2).trans
      ((setIntegral_union (s := A_mk ∩ Hpos) (t := A_mk ∩ Hneg)
        (hdisj_H.mono inter_subset_right inter_subset_right)
        (hm_Amk.inter hm_Hneg) (hgrad_Ω.mono_set fun _ hx ↦ hx.1.1)
        (hgrad_Ω.mono_set fun _ hx ↦ hx.1.1)).symm.trans heq3.symm)
  linarith [add_le_add hLe_pos hLe_neg0]

end PaperLib.Analysis.Sobolev

end
