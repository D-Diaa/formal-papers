/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Hysteresis.Preisach
public import TauCeti.Analysis.Green.Examples.CurveArea.SignedArea

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Preisach Monotone-Period Decomposition and Fubini Stieltjes Signed Area

This module develops compactly supported integrability and the monotone-period integral-geometric
decomposition of the scalar Preisach hysteresis operator `PaperLib.Hysteresis.preisachOperator`:

1. **Compactly supported integrability**:
   `PaperLib.Hysteresis.integrableOn_preisachPlane_of_bounded_support` for Borel weights bounded on
   `preisachPlane` and supported in `[-R, R]²`.
2. **Monotone-period cross-branch difference and Fubini Stieltjes signed area**:
   `PaperLib.Hysteresis.preisachOperator_sub_eq_of_monotone_period`,
   `PaperLib.Hysteresis.preisachOperator_integral_deriv_eq_of_monotone_period`, and
   `PaperLib.Hysteresis.preisachOperator_signedArea_eq_of_monotone_period` equating the loop
   Stieltjes / `TauCeti.signedArea` integral with `2 ∬_{P₁} μ(α, β) (α - β) dα dβ`.

## Main declarations

* `PaperLib.Hysteresis.integrableOn_preisachPlane_of_bounded_support`
* `PaperLib.Hysteresis.preisachOperator_sub_eq_of_monotone_period`
* `PaperLib.Hysteresis.preisachOperator_integral_deriv_eq_of_monotone_period`
* `PaperLib.Hysteresis.preisachOperator_signedArea_eq_of_monotone_period`
-/

public section

namespace PaperLib.Hysteresis

open Filter MeasureTheory Set
open scoped Interval NNReal Topology

/-! ### 1. Null-line helpers and compactly supported integrability -/

section Helpers

private lemma volume_fst_eq_zero (c : ℝ) : volume {p : ℝ × ℝ | p.1 = c} = 0 := by
  have hEq : {p : ℝ × ℝ | p.1 = c} = ({c} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
    ext p; simp
  rw [hEq, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma volume_snd_eq_zero (c : ℝ) : volume {p : ℝ × ℝ | p.2 = c} = 0 := by
  have hEq : {p : ℝ × ℝ | p.2 = c} = (Set.univ : Set ℝ) ×ˢ ({c} : Set ℝ) := by
    ext p; simp
  rw [hEq, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma volume_restrict_fst_eq_zero {S : Set (ℝ × ℝ)} (c : ℝ) :
    volume.restrict S {p : ℝ × ℝ | p.1 = c} = 0 :=
  le_antisymm ((Measure.restrict_le_self _).trans (volume_fst_eq_zero c).le) bot_le

private lemma volume_restrict_snd_eq_zero {S : Set (ℝ × ℝ)} (c : ℝ) :
    volume.restrict S {p : ℝ × ℝ | p.2 = c} = 0 :=
  le_antisymm ((Measure.restrict_le_self _).trans (volume_snd_eq_zero c).le) bot_le

/-- A Borel-measurable weight `μ` that is bounded on `preisachPlane` and vanishes outside
`[-R, R]² ∩ preisachPlane` is integrable on `preisachPlane`. -/
theorem integrableOn_preisachPlane_of_bounded_support {μ : ℝ × ℝ → ℝ}
    (hμ_meas : Measurable μ) {R M : ℝ}
    (hμ_supp : ∀ p ∈ preisachPlane, R < |p.1| ∨ R < |p.2| → μ p = 0)
    (hμ_bdd : ∀ p ∈ preisachPlane, |μ p| ≤ M) :
    IntegrableOn μ preisachPlane := by
  let B : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
  have hB_meas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hB_vol : volume B ≠ ⊤ := by
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hInt_B : IntegrableOn μ (preisachPlane ∩ B) := by
    refine Integrable.mono' (integrableOn_const (C := M) (hs := ?_))
      hμ_meas.aestronglyMeasurable ?_
    · exact ((measure_mono inter_subset_right).trans_lt hB_vol.lt_top).ne
    · filter_upwards [ae_restrict_mem (measurableSet_preisachPlane.inter hB_meas)] with p hp
      rw [Real.norm_eq_abs]
      exact hμ_bdd p hp.1
  have hInt_off : IntegrableOn μ (preisachPlane \ B) := by
    refine (integrableOn_zero (μ := volume) (s := preisachPlane \ B) :
      IntegrableOn (fun _ : ℝ × ℝ ↦ (0 : ℝ)) _ _).congr_fun ?_
      (measurableSet_preisachPlane.diff hB_meas)
    intro p hp
    have hp_notB : p ∉ B := hp.2
    have hgt : R < |p.1| ∨ R < |p.2| := by
      by_contra hle
      push Not at hle
      exact hp_notB ⟨abs_le.mp hle.1, abs_le.mp hle.2⟩
    exact (hμ_supp p hp.1 hgt).symm
  have hUnion : (preisachPlane ∩ B) ∪ (preisachPlane \ B) = preisachPlane :=
    inter_union_sdiff preisachPlane B
  rw [← hUnion]
  exact hInt_B.union hInt_off

end Helpers

/-! ### 2. Monotone-period decomposition and Fubini Stieltjes signed area -/

section MonotonePeriodArea

private lemma sSup_inter_Ioi_eq' {S : Set ℝ} {a : ℝ} (hne : S.Nonempty) (hbdd : BddAbove S)
    (hgt : a < sSup S) : (S ∩ Ioi a).Nonempty ∧ sSup (S ∩ Ioi a) = sSup S := by
  have hne' : (S ∩ Ioi a).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    refine not_le_of_gt hgt (csSup_le hne fun r hr ↦ ?_)
    by_contra hlt
    push Not at hlt
    have hmem : r ∈ S ∩ Ioi a := ⟨hr, hlt⟩
    rw [hempty] at hmem
    exact hmem
  refine ⟨hne', le_antisymm (csSup_le_csSup hbdd hne' inter_subset_left) ?_⟩
  refine csSup_le hne fun r hr ↦ ?_
  by_cases hra : a < r
  · exact le_csSup (hbdd.mono inter_subset_left) ⟨hr, hra⟩
  · obtain ⟨r', hr'⟩ := hne'
    exact le_trans (le_trans (le_of_not_gt hra) hr'.2.le)
      (le_csSup (hbdd.mono inter_subset_left) hr')

private lemma mem_closed_of_mem_closure_of_continuousOn' {u : ℝ → ℝ} {A C : Set ℝ} {x : ℝ}
    (hu : ContinuousOn u (Ici 0)) (hx0 : 0 ≤ x) (hx : x ∈ closure A) (hA : A ⊆ Ici 0)
    (hC : IsClosed C) (hmap : ∀ r ∈ A, u r ∈ C) : u x ∈ C := by
  have hcont : ContinuousWithinAt u A x := (hu x hx0).mono hA
  refine (hC.closure_subset_iff.mpr ?_) (hcont.mem_closure_image hx)
  rintro _ ⟨r, hr, rfl⟩
  exact hmap r hr

private lemma relayCCW_eq_ite_ascending {α β : ℝ} (hβα : β < α) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (r₀ : ℝ) {t₁ t₂ : ℝ} (ht₁0 : 0 ≤ t₁)
    (hu_mono : MonotoneOn u (Icc t₁ t₂)) (hmin : u t₁ < β) {t : ℝ} (ht : t ∈ Icc t₁ t₂) :
    relayCCW α β u r₀ t = if α < u t then (1 : ℝ) else -1 := by
  by_cases hgt : α < u t
  · simp [hgt, relayCCW_of_gt hgt]
  · simp only [hgt, ↓reduceIte]
    by_cases hlt : u t < β
    · exact relayCCW_of_not_gt_of_lt hgt hlt
    · set S := relaySwitchSet α β u t
      have ht₁_mem : t₁ ∈ S := mem_relaySwitchSet.mpr ⟨⟨ht₁0, ht.1⟩, Or.inr hmin⟩
      have hne : S.Nonempty := ⟨t₁, ht₁_mem⟩
      have hbdd : BddAbove S := ⟨t, fun _ hs ↦ (mem_relaySwitchSet.mp hs).1.2⟩
      have hsSup_ge : t₁ ≤ sSup S := le_csSup hbdd ht₁_mem
      have hu_sSup_lt : u (sSup S) < α := by
        rcases eq_or_lt_of_le hsSup_ge with heq | hlt_s
        · rw [← heq]; exact lt_trans hmin hβα
        · obtain ⟨hS'_ne, hS'_eq⟩ := sSup_inter_Ioi_eq' hne hbdd hlt_s
          have hclos : sSup S ∈ closure (S ∩ Ioi t₁) :=
            hS'_eq ▸ csSup_mem_closure hS'_ne (hbdd.mono inter_subset_left)
          have hleβ : u (sSup S) ≤ β :=
            mem_closed_of_mem_closure_of_continuousOn' hu_cont (le_trans ht₁0 hsSup_ge) hclos
              (fun _ hr ↦ (mem_relaySwitchSet.mp hr.1).1.1) isClosed_Iic fun r ⟨hr, hrt₁⟩ ↦ by
                have hrm := mem_relaySwitchSet.mp hr
                have hr_mem : r ∈ Icc t₁ t₂ := ⟨hrt₁.le, le_trans hrm.1.2 ht.2⟩
                have hr_le : u r ≤ α :=
                  (hu_mono hr_mem ht hrm.1.2).trans (not_lt.mp hgt)
                exact (hrm.2.resolve_left (not_lt.mpr hr_le)).le
          exact lt_of_le_of_lt hleβ hβα
      rw [relayCCW_of_mem_Icc_nonempty hgt hlt hne]
      dsimp only [S] at hu_sSup_lt
      simp [not_le.mpr hu_sSup_lt]

private lemma relayCCW_eq_ite_descending {α β : ℝ} (hβα : β < α) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (r₀ : ℝ) {t₂ t₃ : ℝ} (ht₂0 : 0 ≤ t₂)
    (hu_anti : AntitoneOn u (Icc t₂ t₃)) (hmax : α < u t₂) {t : ℝ} (ht : t ∈ Icc t₂ t₃) :
    relayCCW α β u r₀ t = if u t < β then (-1 : ℝ) else 1 := by
  have hneg := relayCCW_eq_ite_ascending (neg_lt_neg hβα) hu_cont.neg (-r₀) ht₂0
    hu_anti.neg (neg_lt_neg hmax) ht
  rw [relayCCW_neg hβα hu_cont] at hneg
  simp only [Pi.neg_apply, neg_lt_neg_iff] at hneg
  by_cases hlt : u t < β <;> simp [hlt] at hneg ⊢ <;> linarith

private lemma exists_mem_Icc_periodic_eq' {u : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu : ∀ t ≥ 0, u (t + T) = u t) {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) :
    ∃ t ∈ Icc a (a + T), u t = u s := by
  by_cases hsa : a ≤ s
  · set n : ℕ := ⌊(s - a) / T⌋₊
    have hn_le : (n : ℝ) * T ≤ s - a :=
      (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hsa) hT.le))
    have hlt_n : s - a < ((n : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one _)
    have hadd : ∀ k : ℕ, ∀ x ≥ 0, u (x + k * T) = u x := by
      intro k x hx
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show x + ((k + 1 : ℕ) : ℝ) * T = (x + k * T) + T by push_cast; ring,
          hu _ (by positivity), ih]
    refine ⟨s - n * T, ⟨by linarith, by linarith⟩, ?_⟩
    exact (hadd n (s - n * T) (by linarith)).symm.trans (congrArg u (sub_add_cancel s _))
  · push Not at hsa
    set m : ℕ := ⌊(a - s) / T⌋₊
    have hm_le : (m : ℝ) * T ≤ a - s :=
      (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hsa.le) hT.le))
    have hlt_m : a - s < ((m : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one _)
    have hadd : ∀ k : ℕ, ∀ x ≥ 0, u (x + k * T) = u x := by
      intro k x hx
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show x + ((k + 1 : ℕ) : ℝ) * T = (x + k * T) + T by push_cast; ring,
          hu _ (by positivity), ih]
    exact ⟨s + ((m + 1 : ℕ) : ℝ) * T, ⟨by push_cast; linarith, by push_cast; linarith⟩,
      hadd (m + 1) s hs⟩

private lemma relayCCW_const_outside_range {α β T t₁ t₂ : ℝ} (hβα : β < α) (hT : 0 < T)
    (ht₁ : T ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ ≤ t₁ + T) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (hu_per : ∀ t ≥ 0, u (t + T) = u t)
    (hu_mono : MonotoneOn u (Icc t₁ t₂)) (hu_anti : AntitoneOn u (Icc t₂ (t₁ + T)))
    (hnot : ¬ (u t₁ < β ∧ α < u t₂)) (r₀ : ℝ) :
    ∀ t ≥ T, relayCCW α β u r₀ t = relayCCW α β u r₀ T := by
  have ht₁0 : 0 ≤ t₁ := le_trans hT.le ht₁
  have hu_end : u (t₁ + T) = u t₁ := hu_per t₁ ht₁0
  have hbounds : ∀ t ∈ Icc t₁ (t₁ + T), u t₁ ≤ u t ∧ u t ≤ u t₂ := fun t ht ↦ by
    by_cases hle : t ≤ t₂
    · exact ⟨hu_mono (left_mem_Icc.mpr ht₁₂) ⟨ht.1, hle⟩ ht.1,
        hu_mono ⟨ht.1, hle⟩ (right_mem_Icc.mpr ht₁₂) hle⟩
    · have hge : t₂ ≤ t := le_of_not_ge hle
      exact ⟨hu_end ▸ hu_anti ⟨hge, ht.2⟩ (right_mem_Icc.mpr ht₂₃) ht.2,
        hu_anti (left_mem_Icc.mpr ht₂₃) ⟨hge, ht.2⟩ hge⟩
  have hnot_both : (∀ s ∈ Icc 0 T, u s ≤ α) ∨ (∀ s ∈ Icc 0 T, β ≤ u s) := by
    by_cases h1 : u t₁ < β
    · refine Or.inl fun s hs ↦ ?_
      obtain ⟨t, ht, heq⟩ := exists_mem_Icc_periodic_eq' hT hu_per ht₁0 hs.1
      exact heq ▸ le_trans (hbounds t ht).2 (le_of_not_gt fun h ↦ hnot ⟨h1, h⟩)
    · refine Or.inr fun s hs ↦ ?_
      obtain ⟨t, ht, heq⟩ := exists_mem_Icc_periodic_eq' hT hu_per ht₁0 hs.1
      exact heq ▸ le_trans (le_of_not_gt h1) (hbounds t ht).1
  exact relayCCW_const_of_not_both hβα hT hu_cont hu_per hnot_both r₀

/-- **Cross-branch output difference** (`\label{thm:hyst-preisach-area}`(i)): for a continuous
`T`-periodic input with monotone partition `T ≤ t₁ ≤ t₂ ≤ t₁ + T` and times `τ₁ ∈ [t₁, t₂]`,
`τ₂ ∈ [t₂, t₁ + T]` where `u τ₁ = u τ₂ = u_c`, the difference
`preisachOperator μ u L₀ τ₂ - preisachOperator μ u L₀ τ₁` equals
`2 * ∫ p in Ω_c, μ p` on the switching rectangle
`Ω_c = {(α, β) ∈ P | u_c < α < u t₂, u t₁ < β < u_c}`. -/
theorem preisachOperator_sub_eq_of_monotone_period {μ : ℝ × ℝ → ℝ}
    (hμ : IntegrableOn μ preisachPlane) {T t₁ t₂ τ₁ τ₂ u_c : ℝ} (hT : 0 < T)
    (ht₁ : T ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ ≤ t₁ + T) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (hu_per : ∀ t ≥ 0, u (t + T) = u t)
    (hu_mono : MonotoneOn u (Icc t₁ t₂)) (hu_anti : AntitoneOn u (Icc t₂ (t₁ + T)))
    (hτ₁ : τ₁ ∈ Icc t₁ t₂) (hτ₂ : τ₂ ∈ Icc t₂ (t₁ + T)) (hu₁ : u τ₁ = u_c) (hu₂ : u τ₂ = u_c)
    (L₀ : PreisachInterface) :
    preisachOperator μ u L₀ τ₂ - preisachOperator μ u L₀ τ₁ =
      2 * ∫ p in {p : ℝ × ℝ | p ∈ preisachPlane ∧
        u_c < p.1 ∧ p.1 < u t₂ ∧ u t₁ < p.2 ∧ p.2 < u_c}, μ p := by
  let Ω_c : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p ∈ preisachPlane ∧ u_c < p.1 ∧ p.1 < u t₂ ∧ u t₁ < p.2 ∧ p.2 < u_c}
  have hΩ_meas : MeasurableSet Ω_c := by
    have hΩ_eq : Ω_c = preisachPlane ∩ (({p : ℝ × ℝ | u_c < p.1} ∩ {p : ℝ × ℝ | p.1 < u t₂}) ∩
        ({p : ℝ × ℝ | u t₁ < p.2} ∩ {p : ℝ × ℝ | p.2 < u_c})) := by
      ext p; simp only [Ω_c, mem_inter_iff, mem_ofPred_eq, and_assoc]
    rw [hΩ_eq]
    exact measurableSet_preisachPlane.inter
      (((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_const)).inter
        ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const)))
  have hΩ_sub : Ω_c ⊆ preisachPlane := fun _ h ↦ h.1
  have ht₁0 : 0 ≤ t₁ := le_trans hT.le ht₁
  have ht₂0 : 0 ≤ t₂ := le_trans ht₁0 ht₁₂
  have hτ₁0 : 0 ≤ τ₁ := le_trans ht₁0 hτ₁.1
  have hτ₂0 : 0 ≤ τ₂ := le_trans ht₂0 hτ₂.1
  have hInt₁ := integrableOn_preisachOperator hμ hu_cont L₀ hτ₁0
  have hInt₂ := integrableOn_preisachOperator hμ hu_cont L₀ hτ₂0
  rw [preisachOperator_def, preisachOperator_def, ← integral_sub hInt₂ hInt₁]
  have hae_ne_uc₁ : ∀ᵐ p ∂(volume.restrict preisachPlane), p.1 ≠ u_c :=
    ae_iff.mpr (by simpa using volume_restrict_fst_eq_zero (S := preisachPlane) u_c)
  have hae_ne_uc₂ : ∀ᵐ p ∂(volume.restrict preisachPlane), p.2 ≠ u_c :=
    ae_iff.mpr (by simpa using volume_restrict_snd_eq_zero (S := preisachPlane) u_c)
  have hae_ne_max : ∀ᵐ p ∂(volume.restrict preisachPlane), p.1 ≠ u t₂ :=
    ae_iff.mpr (by simpa using volume_restrict_fst_eq_zero (S := preisachPlane) (u t₂))
  have hae_ne_min : ∀ᵐ p ∂(volume.restrict preisachPlane), p.2 ≠ u t₁ :=
    ae_iff.mpr (by simpa using volume_restrict_snd_eq_zero (S := preisachPlane) (u t₁))
  have hae_eq : (fun p : ℝ × ℝ ↦
      μ p * relayCCW p.1 p.2 u (preisachInitState L₀ p.1 p.2) τ₂ -
      μ p * relayCCW p.1 p.2 u (preisachInitState L₀ p.1 p.2) τ₁)
      =ᵐ[volume.restrict preisachPlane]
      Set.indicator Ω_c (fun p ↦ (2 : ℝ) * μ p) := by
    filter_upwards [ae_restrict_mem measurableSet_preisachPlane,
      hae_ne_uc₁, hae_ne_uc₂, hae_ne_max, hae_ne_min] with p hp hne1 hne2 hnemax hnemin
    have hβα : p.2 < p.1 := mem_preisachPlane.mp hp
    by_cases hcross : u t₁ < p.2 ∧ p.1 < u t₂
    · have h1_eq : relayCCW p.1 p.2 u (preisachInitState L₀ p.1 p.2) τ₁ =
          if p.1 < u_c then (1 : ℝ) else -1 := by
        simpa [hu₁] using
          relayCCW_eq_ite_ascending hβα hu_cont (preisachInitState L₀ p.1 p.2) ht₁0
            hu_mono hcross.1 hτ₁
      have h2_eq : relayCCW p.1 p.2 u (preisachInitState L₀ p.1 p.2) τ₂ =
          if u_c < p.2 then (-1 : ℝ) else 1 := by
        simpa [hu₂] using
          relayCCW_eq_ite_descending hβα hu_cont (preisachInitState L₀ p.1 p.2) ht₂0
            hu_anti hcross.2 hτ₂
      rcases lt_or_gt_of_ne hne1 with hp1_lt | huc_lt1
      · have hp2_lt : p.2 < u_c := lt_trans hβα hp1_lt
        have hnot_uc2 : ¬ u_c < p.2 := not_lt.mpr hp2_lt.le
        have hp_not : p ∉ Ω_c := fun h ↦ absurd h.2.1 (not_lt.mpr hp1_lt.le)
        rw [h1_eq, h2_eq, Set.indicator_of_notMem hp_not]
        simp [hp1_lt, hnot_uc2]
      · rcases lt_or_gt_of_ne hne2 with hp2_lt | huc_lt2
        · have hp_mem : p ∈ Ω_c := ⟨hp, huc_lt1, hcross.2, hcross.1, hp2_lt⟩
          have hnot_p1 : ¬ p.1 < u_c := not_lt.mpr huc_lt1.le
          have hnot_uc2 : ¬ u_c < p.2 := not_lt.mpr hp2_lt.le
          rw [h1_eq, h2_eq, Set.indicator_of_mem hp_mem]
          simp only [hnot_p1, ↓reduceIte, hnot_uc2]
          ring
        · have hnot_p1 : ¬ p.1 < u_c := not_lt.mpr huc_lt1.le
          have hp_not : p ∉ Ω_c := fun h ↦ absurd h.2.2.2.2 (not_lt.mpr huc_lt2.le)
          rw [h1_eq, h2_eq, Set.indicator_of_notMem hp_not]
          simp [hnot_p1, huc_lt2]
    · have hc := relayCCW_const_outside_range hβα hT ht₁ ht₁₂ ht₂₃ hu_cont hu_per hu_mono hu_anti
        hcross (preisachInitState L₀ p.1 p.2)
      have hp_not : p ∉ Ω_c := fun h ↦ hcross ⟨h.2.2.2.1, h.2.2.1⟩
      rw [hc τ₂ (le_trans ht₁ (le_trans ht₁₂ hτ₂.1)),
        hc τ₁ (le_trans ht₁ hτ₁.1), sub_self, Set.indicator_of_notMem hp_not]
  have h1 : ∫ p in preisachPlane,
      (μ p * relayCCW p.1 p.2 u (preisachInitState L₀ p.1 p.2) τ₂ -
       μ p * relayCCW p.1 p.2 u (preisachInitState L₀ p.1 p.2) τ₁) =
      ∫ p in preisachPlane, Set.indicator Ω_c (fun p ↦ (2 : ℝ) * μ p) p :=
    integral_congr_ae hae_eq
  rw [h1, setIntegral_indicator hΩ_meas,
    inter_eq_self_of_subset_right hΩ_sub, integral_const_mul]

/-- **Fubini Stieltjes signed area** (`\label{thm:hyst-preisach-area}`(ii)): for a continuous
`T`-periodic input `u` that is AC on `[t₁, t₁ + T]` with monotone partition `T ≤ t₁ ≤ t₂ ≤ t₁ + T`,
`-∫ t in t₁..(t₁ + T), preisachOperator μ u L₀ t * deriv u t = 2 * ∫ p in P₁, μ p * (p.1 - p.2)`
where `P₁ = {(α, β) ∈ P | u t₁ < β ∧ α < u t₂}`. -/
theorem preisachOperator_integral_deriv_eq_of_monotone_period {μ : ℝ × ℝ → ℝ}
    (hμ : IntegrableOn μ preisachPlane) {T t₁ t₂ : ℝ} (hT : 0 < T) (ht₁ : T ≤ t₁)
    (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ ≤ t₁ + T) {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ici 0))
    (hu_ac : AbsolutelyContinuousOnInterval u t₁ (t₁ + T))
    (hu_per : ∀ t ≥ 0, u (t + T) = u t) (hu_mono : MonotoneOn u (Icc t₁ t₂))
    (hu_anti : AntitoneOn u (Icc t₂ (t₁ + T))) (L₀ : PreisachInterface) :
    -∫ t in t₁..(t₁ + T), preisachOperator μ u L₀ t * deriv u t =
      2 * ∫ p in {p : ℝ × ℝ | p ∈ preisachPlane ∧ u t₁ < p.2 ∧ p.1 < u t₂},
        μ p * (p.1 - p.2) := by
  let P₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ preisachPlane ∧ u t₁ < p.2 ∧ p.1 < u t₂}
  have hP₁_meas : MeasurableSet P₁ :=
    measurableSet_preisachPlane.inter
      ((measurableSet_lt measurable_const measurable_snd).inter
       (measurableSet_lt measurable_fst measurable_const))
  have hP₁_sub : P₁ ⊆ preisachPlane := fun _ hp ↦ hp.1
  have ht₁0 : 0 ≤ t₁ := le_trans hT.le ht₁
  have ht₂0 : 0 ≤ t₂ := le_trans ht₁0 ht₁₂
  have ht₁T : t₁ ≤ t₁ + T := by linarith
  have hu_end : u (t₁ + T) = u t₁ := hu_per t₁ ht₁0
  have hμ_P₁ : IntegrableOn μ P₁ := hμ.mono_set hP₁_sub
  let g_out : ℝ × ℝ → ℝ := fun p ↦ μ p * relayCCW p.1 p.2 u (preisachInitState L₀ p.1 p.2) T
  let C₀ : ℝ := ∫ p in preisachPlane \ P₁, g_out p
  have hy_cont : ContinuousOn (preisachOperator μ u L₀) (Ici 0) :=
    continuousOn_preisachOperator hμ hu_cont L₀
  have hsplit_y : ∀ t ∈ Icc t₁ (t₁ + T),
      preisachOperator μ u L₀ t =
        (∫ p in P₁, μ p * relayCCW p.1 p.2 u (preisachInitState L₀ p.1 p.2) t) + C₀ := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans ht₁0 ht.1
    have hInt_t := integrableOn_preisachOperator hμ hu_cont L₀ ht0
    have hInt_P₁ : IntegrableOn
        (fun p : ℝ × ℝ ↦ μ p * relayCCW p.1 p.2 u (preisachInitState L₀ p.1 p.2) t) P₁ :=
      hInt_t.mono_set hP₁_sub
    have hInt_diff : IntegrableOn
        (fun p : ℝ × ℝ ↦ μ p * relayCCW p.1 p.2 u (preisachInitState L₀ p.1 p.2) t)
        (preisachPlane \ P₁) :=
      hInt_t.mono_set sdiff_subset
    have hdecomp : preisachOperator μ u L₀ t =
        (∫ p in P₁, μ p * relayCCW p.1 p.2 u (preisachInitState L₀ p.1 p.2) t) +
        (∫ p in preisachPlane \ P₁,
          μ p * relayCCW p.1 p.2 u (preisachInitState L₀ p.1 p.2) t) := by
      conv_lhs => rw [preisachOperator_def, ← union_sdiff_cancel hP₁_sub]
      exact setIntegral_union disjoint_sdiff_self_right (measurableSet_preisachPlane.diff hP₁_meas)
        hInt_P₁ hInt_diff
    rw [hdecomp]
    congr 1
    refine setIntegral_congr_fun (measurableSet_preisachPlane.diff hP₁_meas) fun p hp ↦ ?_
    have hnot : ¬ (u t₁ < p.2 ∧ p.1 < u t₂) := fun h ↦ hp.2 ⟨hp.1, h.1, h.2⟩
    have hc := relayCCW_const_outside_range (mem_preisachPlane.mp hp.1) hT ht₁ ht₁₂ ht₂₃
      hu_cont hu_per hu_mono hu_anti hnot (preisachInitState L₀ p.1 p.2) t (le_trans ht₁ ht.1)
    dsimp only [g_out]
    rw [hc]
  have hy_ac_int : IntervalIntegrable (fun t ↦ preisachOperator μ u L₀ t * deriv u t)
      volume t₁ (t₁ + T) := by
    refine hu_ac.intervalIntegrable_deriv.continuousOn_mul ?_
    rw [uIcc_of_le ht₁T]
    exact hy_cont.mono fun _ ht ↦ le_trans ht₁0 ht.1
  have hu_ac₁ : AbsolutelyContinuousOnInterval u t₁ t₂ :=
    hu_ac.mono (by rw [uIcc_of_le ht₁₂, uIcc_of_le ht₁T]; exact Icc_subset_Icc_right ht₂₃)
  have hu_ac₂ : AbsolutelyContinuousOnInterval u t₂ (t₁ + T) :=
    hu_ac.mono (by rw [uIcc_of_le ht₂₃, uIcc_of_le ht₁T]; exact Icc_subset_Icc_left ht₁₂)
  let I_P₁ : ℝ → ℝ := fun t ↦
    ∫ p in P₁, μ p * relayCCW p.1 p.2 u (preisachInitState L₀ p.1 p.2) t
  have hC₀_int : ∫ t in t₁..(t₁ + T), C₀ * deriv u t = 0 := by
    rw [intervalIntegral.integral_const_mul, hu_ac.integral_deriv_eq_sub, hu_end, sub_self,
      mul_zero]
  have hI_P₁_int : IntervalIntegrable (fun t ↦ I_P₁ t * deriv u t) volume t₁ (t₁ + T) := by
    have hsub_fn : ∀ t ∈ uIcc t₁ (t₁ + T),
        I_P₁ t * deriv u t = preisachOperator μ u L₀ t * deriv u t - C₀ * deriv u t := by
      intro t ht
      rw [uIcc_of_le ht₁T] at ht
      rw [hsplit_y t ht]
      ring
    exact (hy_ac_int.sub (hu_ac.intervalIntegrable_deriv.const_mul C₀)).congr fun t ht ↦
      (hsub_fn t (uIoc_subset_uIcc ht)).symm
  have hmain_split :
      ∫ t in t₁..(t₁ + T), preisachOperator μ u L₀ t * deriv u t =
        ∫ t in t₁..(t₁ + T), I_P₁ t * deriv u t := by
    calc ∫ t in t₁..(t₁ + T), preisachOperator μ u L₀ t * deriv u t
        = ∫ t in t₁..(t₁ + T), (I_P₁ t * deriv u t + C₀ * deriv u t) := by
            refine intervalIntegral.integral_congr fun t ht ↦ ?_
            rw [uIcc_of_le ht₁T] at ht
            rw [hsplit_y t ht]
            ring
      _ = (∫ t in t₁..(t₁ + T), I_P₁ t * deriv u t) + ∫ t in t₁..(t₁ + T), C₀ * deriv u t :=
            intervalIntegral.integral_add hI_P₁_int (hu_ac.intervalIntegrable_deriv.const_mul C₀)
      _ = ∫ t in t₁..(t₁ + T), I_P₁ t * deriv u t := by rw [hC₀_int, add_zero]
  have hI_P₁_split :
      (∫ t in t₁..(t₁ + T), I_P₁ t * deriv u t) =
        (∫ t in t₁..t₂, I_P₁ t * deriv u t) + (∫ t in t₂..(t₁ + T), I_P₁ t * deriv u t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hI_P₁_int.mono_set
        (by rw [uIcc_of_le ht₁₂, uIcc_of_le ht₁T]; exact Icc_subset_Icc_right ht₂₃))
      (hI_P₁_int.mono_set
        (by rw [uIcc_of_le ht₂₃, uIcc_of_le ht₁T]; exact Icc_subset_Icc_left ht₁₂))).symm
  have huExt_meas : Measurable (fun t : ℝ ↦ u (max t 0)) :=
    (continuousOn_univ.mp (hu_cont.comp (continuous_id.continuousOn.sup continuousOn_const)
      fun _ _ ↦ le_max_right _ _)).measurable
  let F₁ : ℝ → ℝ × ℝ → ℝ := fun t p ↦ μ p * (if p.1 < u t then (1 : ℝ) else -1) * deriv u t
  have hF₁_meas : AEStronglyMeasurable (Function.uncurry F₁)
      ((volume.restrict (uIoc t₁ t₂)).prod (volume.restrict P₁)) := by
    rw [uIoc_of_le ht₁₂]
    have hmeas_ite : Measurable (fun z : ℝ × (ℝ × ℝ) ↦
        if z.2.1 < u (max z.1 0) then (1 : ℝ) else -1) := by
      refine Measurable.ite ?_ measurable_const measurable_const
      exact measurableSet_lt (measurable_fst.comp measurable_snd) (huExt_meas.comp measurable_fst)
    have hae_ite : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) ↦
        if z.2.1 < u z.1 then (1 : ℝ) else -1)
        ((volume.restrict (Ioc t₁ t₂)).prod (volume.restrict P₁)) := by
      refine hmeas_ite.aestronglyMeasurable.congr ?_
      have hmem : ∀ᵐ t ∂(volume.restrict (Ioc t₁ t₂)), t ∈ Ioc t₁ t₂ :=
        ae_restrict_mem measurableSet_Ioc
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hmem] with z hz
      have hz0 : 0 ≤ z.1 := le_trans ht₁0 hz.1.le
      rw [max_eq_left hz0]
    have hμ_snd : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) ↦ μ z.2)
        ((volume.restrict (Ioc t₁ t₂)).prod (volume.restrict P₁)) :=
      hμ_P₁.aestronglyMeasurable.comp_snd
    have hd_fst : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) ↦ deriv u z.1)
        ((volume.restrict (Ioc t₁ t₂)).prod (volume.restrict P₁)) :=
      (hu_ac₁.intervalIntegrable_deriv.1).aestronglyMeasurable.comp_fst
    exact ((hμ_snd.mul hae_ite).mul hd_fst).congr
      (Eventually.of_forall fun _ ↦ by simp [Function.uncurry, F₁])
  have hF₁_int : Integrable (Function.uncurry F₁)
      ((volume.restrict (uIoc t₁ t₂)).prod (volume.restrict P₁)) := by
    have hmaj : Integrable (fun z : ℝ × (ℝ × ℝ) ↦ ‖deriv u z.1‖ * ‖μ z.2‖)
        ((volume.restrict (uIoc t₁ t₂)).prod (volume.restrict P₁)) := by
      rw [uIoc_of_le ht₁₂]
      exact (hu_ac₁.intervalIntegrable_deriv.1.norm).mul_prod hμ_P₁.norm
    refine Integrable.mono' hmaj hF₁_meas ?_
    filter_upwards with z
    dsimp only [Function.uncurry, F₁]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hite : |if z.2.1 < u z.1 then (1 : ℝ) else -1| ≤ 1 := by split_ifs <;> simp
    calc |μ z.2| * |if z.2.1 < u z.1 then (1 : ℝ) else -1| * |deriv u z.1|
        ≤ |μ z.2| * 1 * |deriv u z.1| := by gcongr
      _ = |deriv u z.1| * |μ z.2| := by ring
  let F₂ : ℝ → ℝ × ℝ → ℝ := fun t p ↦ μ p * (if u t < p.2 then (-1 : ℝ) else 1) * deriv u t
  have hF₂_meas : AEStronglyMeasurable (Function.uncurry F₂)
      ((volume.restrict (uIoc t₂ (t₁ + T))).prod (volume.restrict P₁)) := by
    rw [uIoc_of_le ht₂₃]
    have hmeas_ite : Measurable (fun z : ℝ × (ℝ × ℝ) ↦
        if u (max z.1 0) < z.2.2 then (-1 : ℝ) else 1) := by
      refine Measurable.ite ?_ measurable_const measurable_const
      exact measurableSet_lt (huExt_meas.comp measurable_fst) (measurable_snd.comp measurable_snd)
    have hae_ite : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) ↦
        if u z.1 < z.2.2 then (-1 : ℝ) else 1)
        ((volume.restrict (Ioc t₂ (t₁ + T))).prod (volume.restrict P₁)) := by
      refine hmeas_ite.aestronglyMeasurable.congr ?_
      have hmem : ∀ᵐ t ∂(volume.restrict (Ioc t₂ (t₁ + T))), t ∈ Ioc t₂ (t₁ + T) :=
        ae_restrict_mem measurableSet_Ioc
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hmem] with z hz
      have hz0 : 0 ≤ z.1 := le_trans ht₂0 hz.1.le
      rw [max_eq_left hz0]
    have hμ_snd : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) ↦ μ z.2)
        ((volume.restrict (Ioc t₂ (t₁ + T))).prod (volume.restrict P₁)) :=
      hμ_P₁.aestronglyMeasurable.comp_snd
    have hd_fst : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) ↦ deriv u z.1)
        ((volume.restrict (Ioc t₂ (t₁ + T))).prod (volume.restrict P₁)) :=
      (hu_ac₂.intervalIntegrable_deriv.1).aestronglyMeasurable.comp_fst
    exact ((hμ_snd.mul hae_ite).mul hd_fst).congr
      (Eventually.of_forall fun _ ↦ by simp [Function.uncurry, F₂])
  have hF₂_int : Integrable (Function.uncurry F₂)
      ((volume.restrict (uIoc t₂ (t₁ + T))).prod (volume.restrict P₁)) := by
    have hmaj : Integrable (fun z : ℝ × (ℝ × ℝ) ↦ ‖deriv u z.1‖ * ‖μ z.2‖)
        ((volume.restrict (uIoc t₂ (t₁ + T))).prod (volume.restrict P₁)) := by
      rw [uIoc_of_le ht₂₃]
      exact (hu_ac₂.intervalIntegrable_deriv.1.norm).mul_prod hμ_P₁.norm
    refine Integrable.mono' hmaj hF₂_meas ?_
    filter_upwards with z
    dsimp only [Function.uncurry, F₂]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hite : |if u z.1 < z.2.2 then (-1 : ℝ) else 1| ≤ 1 := by split_ifs <;> simp
    calc |μ z.2| * |if u z.1 < z.2.2 then (-1 : ℝ) else 1| * |deriv u z.1|
        ≤ |μ z.2| * 1 * |deriv u z.1| := by gcongr
      _ = |deriv u z.1| * |μ z.2| := by ring
  have h_asc_swap :
      (∫ t in t₁..t₂, I_P₁ t * deriv u t) =
        ∫ p in P₁, μ p * ∫ t in t₁..t₂,
          relayCCW p.1 p.2 u (preisachInitState L₀ p.1 p.2) t * deriv u t := by
    calc (∫ t in t₁..t₂, I_P₁ t * deriv u t)
        = ∫ t in t₁..t₂, ∫ p in P₁, F₁ t p := by
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards with t ht
            rw [uIoc_of_le ht₁₂] at ht
            rw [← integral_mul_const]
            refine setIntegral_congr_fun hP₁_meas fun p hp ↦ ?_
            dsimp only [F₁]
            rw [relayCCW_eq_ite_ascending (mem_preisachPlane.mp hp.1) hu_cont
              (preisachInitState L₀ p.1 p.2) ht₁0 hu_mono hp.2.1 ⟨ht.1.le, ht.2⟩]
      _ = ∫ p in P₁, ∫ t in t₁..t₂, F₁ t p := intervalIntegral_integral_swap hF₁_int
      _ = ∫ p in P₁, μ p * ∫ t in t₁..t₂,
            relayCCW p.1 p.2 u (preisachInitState L₀ p.1 p.2) t * deriv u t := by
          refine setIntegral_congr_fun hP₁_meas fun p hp ↦ ?_
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [uIcc_of_le ht₁₂] at ht
          dsimp only [F₁]
          rw [relayCCW_eq_ite_ascending (mem_preisachPlane.mp hp.1) hu_cont
            (preisachInitState L₀ p.1 p.2) ht₁0 hu_mono hp.2.1 ht]
          ring
  have h_desc_swap :
      (∫ t in t₂..(t₁ + T), I_P₁ t * deriv u t) =
        ∫ p in P₁, μ p * ∫ t in t₂..(t₁ + T),
          relayCCW p.1 p.2 u (preisachInitState L₀ p.1 p.2) t * deriv u t := by
    calc (∫ t in t₂..(t₁ + T), I_P₁ t * deriv u t)
        = ∫ t in t₂..(t₁ + T), ∫ p in P₁, F₂ t p := by
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards with t ht
            rw [uIoc_of_le ht₂₃] at ht
            rw [← integral_mul_const]
            refine setIntegral_congr_fun hP₁_meas fun p hp ↦ ?_
            dsimp only [F₂]
            rw [relayCCW_eq_ite_descending (mem_preisachPlane.mp hp.1) hu_cont
              (preisachInitState L₀ p.1 p.2) ht₂0 hu_anti hp.2.2 ⟨ht.1.le, ht.2⟩]
      _ = ∫ p in P₁, ∫ t in t₂..(t₁ + T), F₂ t p := intervalIntegral_integral_swap hF₂_int
      _ = ∫ p in P₁, μ p * ∫ t in t₂..(t₁ + T),
            relayCCW p.1 p.2 u (preisachInitState L₀ p.1 p.2) t * deriv u t := by
          refine setIntegral_congr_fun hP₁_meas fun p hp ↦ ?_
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [uIcc_of_le ht₂₃] at ht
          dsimp only [F₂]
          rw [relayCCW_eq_ite_descending (mem_preisachPlane.mp hp.1) hu_cont
            (preisachInitState L₀ p.1 p.2) ht₂0 hu_anti hp.2.2 ht]
          ring
  have hInt_piece₁ : IntegrableOn (fun p : ℝ × ℝ ↦
      μ p * ∫ t in t₁..t₂, relayCCW p.1 p.2 u (preisachInitState L₀ p.1 p.2) t * deriv u t) P₁ := by
    refine hF₁_int.integral_prod_right.congr ?_
    filter_upwards [ae_restrict_mem hP₁_meas] with p hp
    rw [intervalIntegral.integral_of_le ht₁₂, uIoc_of_le ht₁₂, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    dsimp only [Function.uncurry, F₁]
    rw [relayCCW_eq_ite_ascending (mem_preisachPlane.mp hp.1) hu_cont
      (preisachInitState L₀ p.1 p.2) ht₁0 hu_mono hp.2.1 ⟨ht.1.le, ht.2⟩]
    ring
  have hInt_piece₂ : IntegrableOn (fun p : ℝ × ℝ ↦
      μ p * ∫ t in t₂..(t₁ + T),
        relayCCW p.1 p.2 u (preisachInitState L₀ p.1 p.2) t * deriv u t) P₁ := by
    refine hF₂_int.integral_prod_right.congr ?_
    filter_upwards [ae_restrict_mem hP₁_meas] with p hp
    rw [intervalIntegral.integral_of_le ht₂₃, uIoc_of_le ht₂₃, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    dsimp only [Function.uncurry, F₂]
    rw [relayCCW_eq_ite_descending (mem_preisachPlane.mp hp.1) hu_cont
      (preisachInitState L₀ p.1 p.2) ht₂0 hu_anti hp.2.2 ⟨ht.1.le, ht.2⟩]
    ring
  rw [hmain_split, hI_P₁_split, h_asc_swap, h_desc_swap, ← integral_add hInt_piece₁ hInt_piece₂,
    ← integral_neg]
  have hfinal_congr : (∫ p in P₁, -((μ p * ∫ t in t₁..t₂,
        relayCCW p.1 p.2 u (preisachInitState L₀ p.1 p.2) t * deriv u t) +
      (μ p * ∫ t in t₂..(t₁ + T),
        relayCCW p.1 p.2 u (preisachInitState L₀ p.1 p.2) t * deriv u t))) =
      ∫ p in P₁, (2 : ℝ) * (μ p * (p.1 - p.2)) := by
    refine setIntegral_congr_fun hP₁_meas fun p hp ↦ ?_
    have hβα : p.2 < p.1 := mem_preisachPlane.mp hp.1
    have hcomb := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_relayCCW_mul_deriv hβα hu_cont (preisachInitState L₀ p.1 p.2)
        ht₁0 ht₁₂ hu_ac₁)
      (intervalIntegrable_relayCCW_mul_deriv hβα hu_cont (preisachInitState L₀ p.1 p.2)
        ht₂0 ht₂₃ hu_ac₂)
    have hrel := relayCCW_integral_deriv_eq_of_monotone_period hβα hT ht₁ ht₁₂ ht₂₃
      hu_cont hu_ac hu_per hu_mono hu_anti (preisachInitState L₀ p.1 p.2)
    simp only [hp.2.1, hp.2.2, and_self, ↓reduceIte] at hrel
    calc -((μ p * ∫ t in t₁..t₂, relayCCW p.1 p.2 u (preisachInitState L₀ p.1 p.2) t * deriv u t) +
          (μ p * ∫ t in t₂..(t₁ + T),
            relayCCW p.1 p.2 u (preisachInitState L₀ p.1 p.2) t * deriv u t))
        = μ p * (-∫ t in t₁..(t₁ + T),
            relayCCW p.1 p.2 u (preisachInitState L₀ p.1 p.2) t * deriv u t) := by
          rw [← mul_add, hcomb]; ring
      _ = μ p * (2 * (p.1 - p.2)) := by rw [hrel]
      _ = 2 * (μ p * (p.1 - p.2)) := by ring
  rw [hfinal_congr, integral_const_mul]

/-- **Green signed area formula for Preisach loops** (`\label{thm:hyst-preisach-area}`(ii)):
under the hypotheses of `preisachOperator_integral_deriv_eq_of_monotone_period`, if
`y := preisachOperator μ u L₀` is also absolutely continuous on `[t₁, t₁ + T]`, then
`TauCeti.signedArea (fun t ↦ (u t : ℂ) + Complex.I * (y t : ℂ)) t₁ (t₁ + T)` equals
`2 * ∫ p in P₁, μ p * (p.1 - p.2)`. -/
theorem preisachOperator_signedArea_eq_of_monotone_period {μ : ℝ × ℝ → ℝ}
    (hμ : IntegrableOn μ preisachPlane) {T t₁ t₂ : ℝ} (hT : 0 < T) (ht₁ : T ≤ t₁)
    (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ ≤ t₁ + T) {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ici 0))
    (hu_ac : AbsolutelyContinuousOnInterval u t₁ (t₁ + T))
    (hu_per : ∀ t ≥ 0, u (t + T) = u t) (hu_mono : MonotoneOn u (Icc t₁ t₂))
    (hu_anti : AntitoneOn u (Icc t₂ (t₁ + T))) (L₀ : PreisachInterface)
    (hy_ac : AbsolutelyContinuousOnInterval (preisachOperator μ u L₀) t₁ (t₁ + T)) :
    TauCeti.signedArea
        (fun t ↦ (u t : ℂ) + Complex.I * (preisachOperator μ u L₀ t : ℂ)) t₁ (t₁ + T) =
      2 * ∫ p in {p : ℝ × ℝ | p ∈ preisachPlane ∧ u t₁ < p.2 ∧ p.1 < u t₂},
        μ p * (p.1 - p.2) := by
  let y : ℝ → ℝ := preisachOperator μ u L₀
  let γ : ℝ → ℂ := fun t ↦ (u t : ℂ) + Complex.I * (y t : ℂ)
  let γ' : ℝ → ℂ := fun t ↦ Complex.ofReal (deriv u t) + Complex.I * Complex.ofReal (deriv y t)
  have hγ' : ∀ᵐ t, t ∈ uIoc t₁ (t₁ + T) → HasDerivAt γ (γ' t) t := by
    filter_upwards [hu_ac.ae_differentiableAt, hy_ac.ae_differentiableAt] with t hdu hdy ht
    have htc : t ∈ uIcc t₁ (t₁ + T) := uIoc_subset_uIcc ht
    have hu1 : HasDerivAt (fun s ↦ (u s : ℂ)) (Complex.ofReal (deriv u t)) t :=
      (hdu htc).hasDerivAt.ofReal_comp
    have hy1 : HasDerivAt (fun s ↦ Complex.I * (y s : ℂ))
        (Complex.I * Complex.ofReal (deriv y t)) t := by
      simpa using (hdy htc).hasDerivAt.ofReal_comp.const_mul Complex.I
    exact hu1.add hy1
  rw [TauCeti.signedArea_eq_of_ae_hasDerivAt hγ']
  have hcomp : ∫ t in t₁..(t₁ + T), ((γ t).re * (γ' t).im - (γ t).im * (γ' t).re) =
      ∫ t in t₁..(t₁ + T), (u t * deriv y t - y t * deriv u t) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [γ, γ', Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, one_mul, zero_add]
  have hy_end : preisachOperator μ u L₀ (t₁ + T) = preisachOperator μ u L₀ t₁ :=
    preisachOperator_periodic_of_periodic μ hT.le hu_per L₀ ht₁
  have hu_end : u (t₁ + T) = u t₁ := hu_per t₁ (le_trans hT.le ht₁)
  have hibp := hu_ac.integral_mul_deriv_eq_deriv_mul hy_ac
  rw [hu_end, hy_end, sub_self, zero_sub] at hibp
  have hcomm : ∫ t in t₁..(t₁ + T), deriv u t * y t = ∫ t in t₁..(t₁ + T), y t * deriv u t :=
    intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
  rw [hcomp, intervalIntegral.integral_sub
      (hy_ac.intervalIntegrable_deriv.continuousOn_mul hu_ac.continuousOn)
      (hu_ac.intervalIntegrable_deriv.continuousOn_mul hy_ac.continuousOn),
    hibp, hcomm]
  have harea := preisachOperator_integral_deriv_eq_of_monotone_period hμ hT ht₁ ht₁₂ ht₂₃ hu_cont
    hu_ac hu_per hu_mono hu_anti L₀
  change ((-∫ t in t₁..(t₁ + T), y t * deriv u t) - ∫ t in t₁..(t₁ + T), y t * deriv u t) / 2 = _
  calc ((-∫ t in t₁..(t₁ + T), y t * deriv u t) - ∫ t in t₁..(t₁ + T), y t * deriv u t) / 2
      = -∫ t in t₁..(t₁ + T), y t * deriv u t := by ring
    _ = 2 * ∫ p in {p : ℝ × ℝ | p ∈ preisachPlane ∧ u t₁ < p.2 ∧ p.1 < u t₂},
          μ p * (p.1 - p.2) := harea

end MonotonePeriodArea

end PaperLib.Hysteresis

end
