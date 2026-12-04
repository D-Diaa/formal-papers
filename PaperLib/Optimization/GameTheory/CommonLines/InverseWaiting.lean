/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.GameTheory.CommonLines.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Inverse Social Waiting Functions in Congested Common-Lines Networks

This module develops the existence, regularity, differential calculus, concavity criteria, and
boundary derivative limits of the inverse social waiting function
`w = (v ↦ v / f(v))⁻¹ : [0, ∞) → [0, vBar)` associated with a congested line frequency function `f`
having saturation capacity `vBar ∈ (0, ∞]`.

## Main declarations

* `PaperLib.Optimization.CommonLines.socialWaiting`: the social waiting ratio `v ↦ v / f v`.
* `PaperLib.Optimization.CommonLines.strictMonoOn_socialWaiting`,
  `PaperLib.Optimization.CommonLines.continuousOn_socialWaiting`,
  `PaperLib.Optimization.CommonLines.tendsto_socialWaiting_atCap`,
  `PaperLib.Optimization.CommonLines.existsUnique_socialWaiting_eq`: monotonicity, continuity,
  saturation divergence, and bijectivity `[0, vBar) ≃ [0, ∞)` of `socialWaiting`.
* `PaperLib.Optimization.CommonLines.invWaiting`: canonical inverse social waiting function
  `w : ℝ → ℝ` (totalized to `0` off `[0, ∞)`).
* `PaperLib.Optimization.CommonLines.strictMonoOn_invWaiting`,
  `PaperLib.Optimization.CommonLines.continuousOn_invWaiting`,
  `PaperLib.Optimization.CommonLines.tendsto_invWaiting_atTop`: strict monotonicity, continuity on
  `[0, ∞)`, and convergence `w(α) → vBar` as `α → ∞`.
* `PaperLib.Optimization.CommonLines.hasDerivAt_invWaiting`,
  `PaperLib.Optimization.CommonLines.deriv_invWaiting_eq`,
  `PaperLib.Optimization.CommonLines.deriv_invWaiting_pos`,
  `PaperLib.Optimization.CommonLines.continuousOn_deriv_invWaiting`: inverse-function derivative
  formula `w'(α) = f(w(α)) / (1 - α f'(w(α))) > 0` and continuity of `w'` on `(0, ∞)`.
* `PaperLib.Optimization.CommonLines.hasDerivAt_deriv_invWaiting`,
  `PaperLib.Optimization.CommonLines.concaveOn_invWaiting_iff_deriv2`,
  `PaperLib.Optimization.CommonLines.strictConcaveOn_invWaiting_of_deriv2`: exact second-derivative
  characterization of concavity (`2 f'(w(α)) + α f''(w(α)) w'(α) ≤ 0`) and strict concavity.
* `PaperLib.Optimization.CommonLines.deriv_invWaiting_le_freq`,
  `PaperLib.Optimization.CommonLines.deriv_invWaiting_lt_freq_zero`,
  `PaperLib.Optimization.CommonLines.tendsto_deriv_invWaiting_zero`,
  `PaperLib.Optimization.CommonLines.tendsto_deriv_invWaiting_atTop`: concavity slope bound
  `w'(α) ≤ f(w(α)) < f(0)` and limits `w'(α) → f(0)` as `α ↓ 0` and `w'(α) → 0` as `α → ∞`.
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Optimization.CommonLines

/-! ### 1. Social Waiting Ratio `v ↦ v / f(v)` -/

section SocialWaiting

/-- The line social waiting cost ratio `v / f(v)`. -/
@[expose] noncomputable def socialWaiting (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  v / f v

/-- Definitional expansion of `socialWaiting`. -/
theorem socialWaiting_def (f : ℝ → ℝ) (v : ℝ) :
    socialWaiting f v = v / f v := rfl

@[simp, grind =]
theorem socialWaiting_zero (f : ℝ → ℝ) : socialWaiting f 0 = 0 := by
  simp [socialWaiting_def]

/-- For a congested frequency function `f`, `socialWaiting f` is strictly increasing on
`[0, vBar)`. -/
theorem strictMonoOn_socialWaiting {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) :
    StrictMonoOn (socialWaiting f) {v | IsDomainVal vBar v} := by
  intro v₁ hv₁ v₂ hv₂ hlt
  have hf1 : 0 < f v₁ := hf.pos hv₁
  have hf2 : 0 < f v₂ := hf.pos hv₂
  have hf_lt : f v₂ < f v₁ := hf.strictAntiOn hv₁ hv₂ hlt
  have hv₂_pos : 0 < v₂ := lt_of_le_of_lt hv₁.1 hlt
  calc
    socialWaiting f v₁ = v₁ / f v₁ := rfl
    _ < v₂ / f v₁ := div_lt_div_of_pos_right hlt hf1
    _ < v₂ / f v₂ := div_lt_div_of_pos_left hv₂_pos hf2 hf_lt

/-- Continuity of `socialWaiting f` on `[0, vBar)`. -/
theorem continuousOn_socialWaiting {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) :
    ContinuousOn (socialWaiting f) {v | IsDomainVal vBar v} :=
  continuousOn_id.div hf.continuousOn (fun _ hv ↦ ne_of_gt (hf.pos hv))

/-- Nonnegativity of `socialWaiting f v` for `v ∈ [0, vBar)`. -/
theorem socialWaiting_nonneg {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) {v : ℝ} (hv : IsDomainVal vBar v) :
    0 ≤ socialWaiting f v :=
  div_nonneg hv.1 (hf.pos hv).le

/-- Strict positivity of `socialWaiting f v` for `v ∈ (0, vBar)`. -/
theorem socialWaiting_pos {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) {v : ℝ} (hv : IsOpenDomainVal vBar v) :
    0 < socialWaiting f v :=
  div_pos hv.1 (hf.pos hv.isDomainVal)

/-- Divergence `v / f(v) → +∞` as `v` approaches `vBar` from below (or `v → +∞` when
`vBar = ⊤`). -/
theorem tendsto_socialWaiting_atCap {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) :
    match vBar with
    | ⊤ => Filter.Tendsto (socialWaiting f) Filter.atTop Filter.atTop
    | (b : ℝ) => Filter.Tendsto (socialWaiting f) (𝓝[<] b) Filter.atTop := by
  cases vBar with
  | top =>
    have hf0 : 0 < f 0 := hf.pos (isDomainVal_zero hf.satFlow_pos)
    have hge : ∀ᶠ v in Filter.atTop, v / f 0 ≤ socialWaiting f v := by
      refine Filter.eventually_atTop.mpr ⟨0, fun v hv ↦ ?_⟩
      have hv_dom : IsDomainVal ⊤ v := ⟨hv, WithTop.coe_lt_top v⟩
      exact div_le_div_of_nonneg_left hv (hf.pos hv_dom) (hf.le_zero hv_dom)
    have hdiv : Filter.Tendsto (fun v : ℝ ↦ v / f 0) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const hf0 tendsto_id
    exact Filter.tendsto_atTop_mono' Filter.atTop hge hdiv
  | coe b =>
    have hb_pos : 0 < b := WithTop.coe_pos.mp hf.satFlow_pos
    have hf_lim : Filter.Tendsto f (𝓝[<] b) (𝓝 0) := by simpa using hf.tendstoZero
    have hinv : Filter.Tendsto (fun v ↦ (f v)⁻¹) (𝓝[<] b) Filter.atTop := by
      refine tendsto_inv_nhdsGT_zero.comp ?_
      refine tendsto_nhdsWithin_iff.mpr ⟨hf_lim, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hb_pos] with v hv
      exact hf.pos ⟨hv.1.le, WithTop.coe_lt_coe.mpr hv.2⟩
    have hmul : Filter.Tendsto (fun v ↦ (b / 2) * (f v)⁻¹) (𝓝[<] b) Filter.atTop :=
      hinv.const_mul_atTop (half_pos hb_pos)
    have hge : ∀ᶠ v in 𝓝[<] b, (b / 2) * (f v)⁻¹ ≤ socialWaiting f v := by
      filter_upwards [Ioo_mem_nhdsLT (half_lt_self hb_pos)] with v hv
      have hv_dom : IsDomainVal (b : WithTop ℝ) v :=
        ⟨le_trans (half_pos hb_pos).le hv.1.le, WithTop.coe_lt_coe.mpr hv.2⟩
      rw [socialWaiting_def, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hv.1.le (inv_nonneg.mpr (hf.pos hv_dom).le)
    exact Filter.tendsto_atTop_mono' (𝓝[<] b) hge hmul

/-- Bijectivity of `socialWaiting f` from `[0, vBar)` onto `[0, ∞)`: for every `α ≥ 0`, there is a
unique `v ∈ [0, vBar)` with `v / f(v) = α`. -/
theorem existsUnique_socialWaiting_eq {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) {α : ℝ} (hα : 0 ≤ α) :
    ∃! v : ℝ, IsDomainVal vBar v ∧ socialWaiting f v = α := by
  have htend := tendsto_socialWaiting_atCap hf
  have h_ex_top : ∃ u : ℝ, IsDomainVal vBar u ∧ α ≤ socialWaiting f u := by
    cases vBar with
    | top =>
      obtain ⟨u, hu⟩ := (Filter.tendsto_atTop.mp htend (max α 0)).exists_forall_of_atTop
      refine ⟨max u 0, ⟨le_max_right _ _, WithTop.coe_lt_top _⟩, ?_⟩
      exact le_trans (le_max_left _ _) (hu (max u 0) (le_max_left _ _))
    | coe b =>
      have hb_pos : 0 < b := WithTop.coe_pos.mp hf.satFlow_pos
      have hev := (Filter.tendsto_atTop.mp htend (max α 0)).and (Ioo_mem_nhdsLT hb_pos)
      obtain ⟨u, hαu, hu_Ioo⟩ := hev.exists
      exact ⟨u, ⟨hu_Ioo.1.le, WithTop.coe_lt_coe.mpr hu_Ioo.2⟩,
        le_trans (le_max_left _ _) hαu⟩
  obtain ⟨u, hu_dom, hαu⟩ := h_ex_top
  have hsub : Set.Icc 0 u ⊆ {v | IsDomainVal vBar v} := fun v hv ↦ by
    refine ⟨hv.1, lt_of_le_of_lt ?_ hu_dom.2⟩
    exact WithTop.coe_le_coe.mpr hv.2
  have hcont : ContinuousOn (socialWaiting f) (Set.Icc 0 u) :=
    (continuousOn_socialWaiting hf).mono hsub
  have hmem : α ∈ Set.Icc (socialWaiting f 0) (socialWaiting f u) := by
    rw [socialWaiting_zero]
    exact ⟨hα, hαu⟩
  obtain ⟨v, hv_Icc, hv_eq⟩ := intermediate_value_Icc hu_dom.1 hcont hmem
  refine ⟨v, ⟨hsub hv_Icc, hv_eq⟩, fun w ⟨hw_dom, hw_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_socialWaiting hf).injOn hw_dom (hsub hv_Icc) (hw_eq.trans hv_eq.symm)

end SocialWaiting

/-! ### 2. Inverse Social Waiting Function `w` -/

section InvWaitingBasic

/-- Canonical inverse social waiting function `w = (v ↦ v / f(v))⁻¹ : [0, ∞) → [0, vBar)` for a
congested frequency function `f`, totalized to `0` for `α < 0` or `¬ IsCongestedFreq f vBar`. -/
noncomputable def invWaiting (f : ℝ → ℝ) (vBar : WithTop ℝ) (α : ℝ) : ℝ := by
  classical
  exact if h : IsCongestedFreq f vBar ∧ 0 ≤ α then
    Classical.choose (existsUnique_socialWaiting_eq h.1 h.2).exists
  else 0

/-- Membership specification `IsDomainVal vBar (invWaiting f vBar α)` for `α ≥ 0`. -/
theorem invWaiting_mem_domain {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) {α : ℝ} (hα : 0 ≤ α) :
    IsDomainVal vBar (invWaiting f vBar α) := by
  classical
  have h : IsCongestedFreq f vBar ∧ 0 ≤ α := ⟨hf, hα⟩
  simp only [invWaiting, h]
  exact (Classical.choose_spec (existsUnique_socialWaiting_eq hf hα).exists).1

/-- Defining equation `socialWaiting f (invWaiting f vBar α) = α` for `α ≥ 0`. -/
theorem socialWaiting_invWaiting {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) {α : ℝ} (hα : 0 ≤ α) :
    socialWaiting f (invWaiting f vBar α) = α := by
  classical
  have h : IsCongestedFreq f vBar ∧ 0 ≤ α := ⟨hf, hα⟩
  simp only [invWaiting, h]
  exact (Classical.choose_spec (existsUnique_socialWaiting_eq hf hα).exists).2

/-- Uniqueness characterization: for `v ∈ [0, vBar)` and `α ≥ 0`, `invWaiting f vBar α = v` iff
`socialWaiting f v = α`. -/
theorem invWaiting_eq_iff {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) {α : ℝ} (hα : 0 ≤ α) {v : ℝ} (hv : IsDomainVal vBar v) :
    invWaiting f vBar α = v ↔ socialWaiting f v = α := by
  constructor
  · intro h
    rw [← h]
    exact socialWaiting_invWaiting hf hα
  · intro h
    exact (existsUnique_socialWaiting_eq hf hα).unique
      ⟨invWaiting_mem_domain hf hα, socialWaiting_invWaiting hf hα⟩ ⟨hv, h⟩

/-- Fixed-point equation `invWaiting f vBar α = α * f (invWaiting f vBar α)` for `α ≥ 0`. -/
theorem invWaiting_eq_mul_freq {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) {α : ℝ} (hα : 0 ≤ α) :
    invWaiting f vBar α = α * f (invWaiting f vBar α) := by
  have hpos : f (invWaiting f vBar α) ≠ 0 :=
    ne_of_gt (hf.pos (invWaiting_mem_domain hf hα))
  have hsw := socialWaiting_invWaiting hf hα
  rw [socialWaiting_def, div_eq_iff hpos] at hsw
  exact hsw

/-- Left inverse identity `invWaiting f vBar (socialWaiting f v) = v` for `v ∈ [0, vBar)`. -/
theorem invWaiting_socialWaiting {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) {v : ℝ} (hv : IsDomainVal vBar v) :
    invWaiting f vBar (socialWaiting f v) = v :=
  (invWaiting_eq_iff hf (socialWaiting_nonneg hf hv) hv).mpr rfl

/-- Evaluation at zero: `invWaiting f vBar 0 = 0`. -/
@[simp, grind =]
theorem invWaiting_zero (f : ℝ → ℝ) (vBar : WithTop ℝ) :
    invWaiting f vBar 0 = 0 := by
  classical
  by_cases hf : IsCongestedFreq f vBar
  · exact (invWaiting_eq_iff hf le_rfl (isDomainVal_zero hf.satFlow_pos)).mpr
      (socialWaiting_zero f)
  · dsimp only [invWaiting]
    exact dite_eq_right fun h ↦ absurd h.1 hf

/-- Strict positivity `0 < invWaiting f vBar α` for `α > 0`. -/
theorem invWaiting_pos {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) {α : ℝ} (hα : 0 < α) :
    0 < invWaiting f vBar α := by
  rw [invWaiting_eq_mul_freq hf hα.le]
  exact mul_pos hα (hf.pos (invWaiting_mem_domain hf hα.le))

/-- Open-domain membership `IsOpenDomainVal vBar (invWaiting f vBar α)` for `α > 0`. -/
theorem invWaiting_mem_openDomain {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) {α : ℝ} (hα : 0 < α) :
    IsOpenDomainVal vBar (invWaiting f vBar α) :=
  ⟨invWaiting_pos hf hα, (invWaiting_mem_domain hf hα.le).2⟩

/-- Strict monotonicity of `invWaiting f vBar` on `[0, ∞)`. -/
theorem strictMonoOn_invWaiting {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) :
    StrictMonoOn (invWaiting f vBar) (Set.Ici 0) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  have h1 := invWaiting_mem_domain hf hα₁
  have h2 := invWaiting_mem_domain hf hα₂
  by_contra! hle
  have hle' := (strictMonoOn_socialWaiting hf).monotoneOn h2 h1 hle
  rw [socialWaiting_invWaiting hf hα₁, socialWaiting_invWaiting hf hα₂] at hle'
  exact not_lt_of_ge hle' hlt

private theorem continuousWithinAt_right_invWaiting {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) {α : ℝ} (hα : 0 ≤ α) :
    ContinuousWithinAt (invWaiting f vBar) (Set.Ici α) α := by
  have hmono := strictMonoOn_invWaiting hf
  have hmono_right : StrictMonoOn (invWaiting f vBar) (Set.Ici α) :=
    hmono.mono (Set.Ici_subset_Ici.mpr hα)
  refine hmono_right.continuousWithinAt_right_of_exists_between self_mem_nhdsWithin fun y hy ↦ ?_
  have hw_dom := invWaiting_mem_domain hf hα
  by_cases hy_cap : (y : WithTop ℝ) < vBar
  · let m := (invWaiting f vBar α + y) / 2
    have hwm : invWaiting f vBar α < m := by dsimp only [m]; linarith
    have hmy : m < y := by dsimp only [m]; linarith
    have hm_dom : IsDomainVal vBar m :=
      ⟨le_trans hw_dom.1 hwm.le, lt_trans (WithTop.coe_lt_coe.mpr hmy) hy_cap⟩
    let c := socialWaiting f m
    have hαc : α < c := by
      rw [← socialWaiting_invWaiting hf hα]
      exact strictMonoOn_socialWaiting hf hw_dom hm_dom hwm
    refine ⟨c, hαc.le, ?_, ?_⟩ <;> rw [invWaiting_socialWaiting hf hm_dom]
    · exact hwm
    · exact hmy.le
  · have hvBar_ne : vBar ≠ ⊤ := by
      intro htop
      rw [htop] at hy_cap
      exact hy_cap (WithTop.coe_lt_top y)
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hvBar_ne
    have hwb : invWaiting f vBar α < b := by
      have h2 : (invWaiting f vBar α : WithTop ℝ) < (b : WithTop ℝ) := hb ▸ hw_dom.2
      exact WithTop.coe_lt_coe.mp h2
    have hby : b ≤ y := by
      have hnot := not_lt.mp hy_cap
      rw [← hb] at hnot
      exact WithTop.coe_le_coe.mp hnot
    let m := (invWaiting f vBar α + b) / 2
    have hwm : invWaiting f vBar α < m := by dsimp only [m]; linarith [hwb]
    have hmb : m < b := by dsimp only [m]; linarith [hwb]
    have hm_dom : IsDomainVal vBar m :=
      ⟨le_trans hw_dom.1 hwm.le, hb ▸ WithTop.coe_lt_coe.mpr hmb⟩
    let c := socialWaiting f m
    have hαc : α < c := by
      rw [← socialWaiting_invWaiting hf hα]
      exact strictMonoOn_socialWaiting hf hw_dom hm_dom hwm
    refine ⟨c, hαc.le, ?_, ?_⟩ <;> rw [invWaiting_socialWaiting hf hm_dom]
    · exact hwm
    · exact (lt_of_lt_of_le hmb hby).le

private theorem continuousWithinAt_left_invWaiting {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) {α : ℝ} (hα : 0 < α) :
    ContinuousWithinAt (invWaiting f vBar) (Set.Iic α) α := by
  have hmono := strictMonoOn_invWaiting hf
  have hIcc : Set.Icc 0 α ∈ 𝓝[≤] α := Icc_mem_nhdsLE hα
  have hmono_left : StrictMonoOn (invWaiting f vBar) (Set.Icc 0 α) :=
    hmono.mono Set.Icc_subset_Ici_self
  refine hmono_left.continuousWithinAt_left_of_exists_between hIcc fun y hy ↦ ?_
  · have hw_dom := invWaiting_mem_domain hf hα.le
    by_cases hy0 : y ≤ 0
    · refine ⟨0, ⟨le_rfl, hα.le⟩, ?_, ?_⟩
      · rw [invWaiting_zero]; exact hy0
      · rw [invWaiting_zero]; exact invWaiting_pos hf hα
    · push Not at hy0
      let m := (y + invWaiting f vBar α) / 2
      have hym : y < m := by dsimp only [m]; linarith
      have hmw : m < invWaiting f vBar α := by dsimp only [m]; linarith
      have hm_dom : IsDomainVal vBar m :=
        ⟨le_trans hy0.le hym.le, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hmw) hw_dom.2.le⟩
      let c := socialWaiting f m
      have hc0 : 0 ≤ c := socialWaiting_nonneg hf hm_dom
      have hcα : c < α := by
        rw [← socialWaiting_invWaiting hf hα.le]
        exact strictMonoOn_socialWaiting hf hm_dom hw_dom hmw
      refine ⟨c, ⟨hc0, hcα.le⟩, ?_, ?_⟩ <;> rw [invWaiting_socialWaiting hf hm_dom]
      · exact hym.le
      · exact hmw

/-- Continuity of `invWaiting f vBar` at every strictly positive `α > 0`. -/
theorem continuousAt_invWaiting {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) {α : ℝ} (hα : 0 < α) :
    ContinuousAt (invWaiting f vBar) α :=
  continuousAt_iff_continuous_left_right.mpr
    ⟨continuousWithinAt_left_invWaiting hf hα, continuousWithinAt_right_invWaiting hf hα.le⟩

/-- Continuity of `invWaiting f vBar` on `[0, ∞)`. -/
theorem continuousOn_invWaiting {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) :
    ContinuousOn (invWaiting f vBar) (Set.Ici 0) := by
  intro α hα
  rcases eq_or_lt_of_le hα with rfl | hpos
  · exact continuousWithinAt_right_invWaiting hf le_rfl
  · exact (continuousAt_invWaiting hf hpos).continuousWithinAt

/-- Convergence `invWaiting f vBar α → vBar` as `α → ∞` (both for finite `vBar` and `vBar = ⊤`). -/
theorem tendsto_invWaiting_atTop {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) :
    match vBar with
    | ⊤ => Filter.Tendsto (invWaiting f ⊤) Filter.atTop Filter.atTop
    | (b : ℝ) => Filter.Tendsto (invWaiting f b) Filter.atTop (𝓝[<] b) := by
  cases vBar with
  | top =>
    refine Filter.tendsto_atTop.mpr fun M ↦ ?_
    let v := max M 0
    have hv_dom : IsDomainVal ⊤ v := ⟨le_max_right _ _, WithTop.coe_lt_top v⟩
    let A := socialWaiting f v
    have hA_nonneg : 0 ≤ A := socialWaiting_nonneg hf hv_dom
    refine Filter.eventually_atTop.mpr ⟨A, fun α hα ↦ ?_⟩
    calc
      M ≤ v := le_max_left _ _
      _ = invWaiting f ⊤ A := (invWaiting_socialWaiting hf hv_dom).symm
      _ ≤ invWaiting f ⊤ α :=
        (strictMonoOn_invWaiting hf).monotoneOn hA_nonneg (hA_nonneg.trans hα) hα
  | coe b =>
    have hb_pos : 0 < b := WithTop.coe_pos.mp hf.satFlow_pos
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨fun a ha ↦ ?_, fun c hc ↦ ?_⟩, ?_⟩
    · by_cases hva : a < b
      · have hv' : max (a + (b - a) / 2) 0 < b := max_lt (by linarith) hb_pos
        let v' := max (a + (b - a) / 2) 0
        have hv'_dom : IsDomainVal (b : WithTop ℝ) v' :=
          ⟨le_max_right _ _, WithTop.coe_lt_coe.mpr hv'⟩
        let A' := socialWaiting f v'
        have hA'_nonneg : 0 ≤ A' := socialWaiting_nonneg hf hv'_dom
        refine Filter.eventually_atTop.mpr ⟨A', fun α hα ↦ ?_⟩
        calc
          a < a + (b - a) / 2 := by linarith
          _ ≤ v' := le_max_left _ _
          _ = invWaiting f b A' := (invWaiting_socialWaiting hf hv'_dom).symm
          _ ≤ invWaiting f b α :=
            (strictMonoOn_invWaiting hf).monotoneOn hA'_nonneg (hA'_nonneg.trans hα) hα
      · exact absurd ha hva
    · refine Filter.eventually_atTop.mpr ⟨0, fun α hα ↦ ?_⟩
      exact lt_trans (WithTop.coe_lt_coe.mp (invWaiting_mem_domain hf hα).2) hc
    · refine Filter.eventually_atTop.mpr ⟨0, fun α hα ↦ ?_⟩
      exact WithTop.coe_lt_coe.mp (invWaiting_mem_domain hf hα).2

end InvWaitingBasic

/-! ### 3. Differential Calculus and Concavity of `w` -/

section InvWaitingCalculus

/-- First-derivative formula for `invWaiting f vBar`: if `f` has derivative `f' ≤ 0` at
`v = invWaiting f vBar α` for some `α > 0`, then `invWaiting f vBar` is differentiable at `α` with
derivative `f(v) / (1 - α * f')`. -/
theorem hasDerivAt_invWaiting {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) {α f' : ℝ} (hα : 0 < α)
    (hf' : HasDerivAt f f' (invWaiting f vBar α)) (hf'_nonpos : f' ≤ 0) :
    HasDerivAt (invWaiting f vBar)
      (f (invWaiting f vBar α) / (1 - α * f')) α := by
  set v := invWaiting f vBar α
  have hv_dom : IsDomainVal vBar v := invWaiting_mem_domain hf hα.le
  have hfv_pos : 0 < f v := hf.pos hv_dom
  have hfv_ne : f v ≠ 0 := hfv_pos.ne'
  have hsw_deriv : HasDerivAt (socialWaiting f) ((1 * f v - v * f') / f v ^ 2) v := by
    change HasDerivAt (fun u ↦ u / f u) _ v
    exact (hasDerivAt_id' v).div hf' hfv_ne
  have hv_eq : v = α * f v := invWaiting_eq_mul_freq hf hα.le
  have hderiv_val : (1 * f v - v * f') / f v ^ 2 = (1 - α * f') / f v := by
    calc
      (1 * f v - v * f') / f v ^ 2 = (1 * f v - (α * f v) * f') / f v ^ 2 := by
        nth_rw 2 [hv_eq]
      _ = (1 - α * f') / f v := by field_simp [hfv_ne]
  rw [hderiv_val] at hsw_deriv
  have hdenom_pos : 0 < 1 - α * f' := by
    nlinarith
  have hsw_ne : (1 - α * f') / f v ≠ 0 := (div_pos hdenom_pos hfv_pos).ne'
  have hleft_inv : ∀ᶠ y in 𝓝 α, socialWaiting f (invWaiting f vBar y) = y := by
    filter_upwards [Ioi_mem_nhds hα] with y hy
    exact socialWaiting_invWaiting hf hy.le
  have hres := hsw_deriv.of_local_left_inverse (continuousAt_invWaiting hf hα) hsw_ne hleft_inv
  simpa [inv_div] using hres

/-- Exact value of `deriv (invWaiting f vBar) α` for `α > 0` under a derivative hypothesis on `f`
at `invWaiting f vBar α`. -/
theorem deriv_invWaiting_eq {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) {α f' : ℝ} (hα : 0 < α)
    (hf' : HasDerivAt f f' (invWaiting f vBar α)) (hf'_nonpos : f' ≤ 0) :
    deriv (invWaiting f vBar) α = f (invWaiting f vBar α) / (1 - α * f') :=
  (hasDerivAt_invWaiting hf hα hf' hf'_nonpos).deriv

/-- Strict positivity `0 < deriv (invWaiting f vBar) α` for `α > 0`. -/
theorem deriv_invWaiting_pos {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) {α f' : ℝ} (hα : 0 < α)
    (hf' : HasDerivAt f f' (invWaiting f vBar α)) (hf'_nonpos : f' ≤ 0) :
    0 < deriv (invWaiting f vBar) α := by
  rw [deriv_invWaiting_eq hf hα hf' hf'_nonpos]
  exact div_pos (hf.pos (invWaiting_mem_domain hf hα.le)) (by nlinarith)

/-- Continuity of `deriv (invWaiting f vBar)` on `(0, ∞)` when `f` is `C^1` with `f' ≤ 0` on
`(0, vBar)`. -/
theorem continuousOn_deriv_invWaiting {f f' : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar)
    (hf' : ∀ v, IsOpenDomainVal vBar v → HasDerivAt f (f' v) v)
    (hf'_nonpos : ∀ v, IsOpenDomainVal vBar v → f' v ≤ 0)
    (hf'_cont : ContinuousOn f' {v | IsOpenDomainVal vBar v}) :
    ContinuousOn (deriv (invWaiting f vBar)) (Set.Ioi 0) := by
  have heq : Set.EqOn (deriv (invWaiting f vBar))
      (fun α ↦ f (invWaiting f vBar α) / (1 - α * f' (invWaiting f vBar α))) (Set.Ioi 0) := by
    intro α hα
    have hv_open := invWaiting_mem_openDomain hf hα
    exact deriv_invWaiting_eq hf hα (hf' _ hv_open) (hf'_nonpos _ hv_open)
  refine ContinuousOn.congr ?_ heq
  have hw_cont : ContinuousOn (invWaiting f vBar) (Set.Ioi 0) :=
    (continuousOn_invWaiting hf).mono Ioi_subset_Ici_self
  have hmaps_dom : Set.MapsTo (invWaiting f vBar) (Set.Ioi 0) {v | IsDomainVal vBar v} :=
    fun α hα ↦ invWaiting_mem_domain hf hα.le
  have hmaps_open : Set.MapsTo (invWaiting f vBar) (Set.Ioi 0) {v | IsOpenDomainVal vBar v} :=
    fun α hα ↦ invWaiting_mem_openDomain hf hα
  have hnum : ContinuousOn (fun α ↦ f (invWaiting f vBar α)) (Set.Ioi 0) :=
    hf.continuousOn.comp hw_cont hmaps_dom
  have hden : ContinuousOn (fun α ↦ 1 - α * f' (invWaiting f vBar α)) (Set.Ioi 0) :=
    continuousOn_const.sub (continuousOn_id.mul (hf'_cont.comp hw_cont hmaps_open))
  refine hnum.div hden fun α hα ↦ ?_
  have hv_open := invWaiting_mem_openDomain hf hα
  have hle := hf'_nonpos _ hv_open
  have hpos : 0 < 1 - α * f' (invWaiting f vBar α) := by nlinarith [Set.mem_Ioi.mp hα]
  exact hpos.ne'

/-- Second-derivative formula for `invWaiting f vBar` at `α > 0`:
`w''(α) = (2 f'(w(α)) w'(α) + α f''(w(α)) w'(α)^2) / (1 - α f'(w(α)))`. -/
theorem hasDerivAt_deriv_invWaiting {f f' f'' : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar)
    (hf' : ∀ v, IsOpenDomainVal vBar v → HasDerivAt f (f' v) v)
    (hf'_nonpos : ∀ v, IsOpenDomainVal vBar v → f' v ≤ 0)
    {α : ℝ} (hα : 0 < α)
    (hf'' : HasDerivAt f' (f'' (invWaiting f vBar α)) (invWaiting f vBar α)) :
    HasDerivAt (deriv (invWaiting f vBar))
      ((2 * f' (invWaiting f vBar α) * deriv (invWaiting f vBar) α +
          α * f'' (invWaiting f vBar α) * (deriv (invWaiting f vBar) α) ^ 2) /
        (1 - α * f' (invWaiting f vBar α))) α := by
  set w := invWaiting f vBar
  set v := w α
  have hv_open : IsOpenDomainVal vBar v := invWaiting_mem_openDomain hf hα
  have hw_deriv : HasDerivAt w (f v / (1 - α * f' v)) α :=
    hasDerivAt_invWaiting hf hα (hf' v hv_open) (hf'_nonpos v hv_open)
  have hdw_eq : deriv w α = f v / (1 - α * f' v) := hw_deriv.deriv
  have hden_pos : 0 < 1 - α * f' v := by nlinarith [hf'_nonpos v hv_open]
  have hden_ne : 1 - α * f' v ≠ 0 := hden_pos.ne'
  have hnum : HasDerivAt (fun u ↦ f (w u)) (f' v * deriv w α) α := by
    rw [hdw_eq]
    exact (hf' v hv_open).comp α hw_deriv
  have hf'_comp : HasDerivAt (fun u ↦ f' (w u)) (f'' v * deriv w α) α := by
    rw [hdw_eq]
    exact hf''.comp α hw_deriv
  have hden : HasDerivAt (fun u ↦ 1 - u * f' (w u)) (-(1 * f' v + α * (f'' v * deriv w α))) α :=
    (hasDerivAt_const α (1 : ℝ)).sub ((hasDerivAt_id' α).mul hf'_comp) |>.congr_deriv (by ring)
  have hquot :
      HasDerivAt (fun u ↦ f (w u) / (1 - u * f' (w u)))
        (((f' v * deriv w α) * (1 - α * f' v) -
            f v * (-(1 * f' v + α * (f'' v * deriv w α)))) / (1 - α * f' v) ^ 2) α :=
    hnum.div hden hden_ne
  have heq_nhds :
      deriv w =ᶠ[𝓝 α] (fun u ↦ f (w u) / (1 - u * f' (w u))) := by
    filter_upwards [Ioi_mem_nhds hα] with u hu
    have hu_open := invWaiting_mem_openDomain hf hu
    exact deriv_invWaiting_eq hf hu (hf' _ hu_open) (hf'_nonpos _ hu_open)
  have hquot' := hquot.congr_of_eventuallyEq heq_nhds
  refine hquot'.congr_deriv ?_
  have hfv_eq : f v = deriv w α * (1 - α * f' v) := by
    rw [hdw_eq, div_mul_cancel₀ _ hden_ne]
  rw [hfv_eq]
  field_simp [hden_ne]
  ring

private theorem deriv_nonpos_of_antitoneOn_Ioi {g : ℝ → ℝ} {α g' : ℝ}
    (hg_anti : AntitoneOn g (Set.Ioi 0)) (hα : 0 < α) (hg' : HasDerivAt g g' α) :
    g' ≤ 0 := by
  have hslope_le : ∀ᶠ t in 𝓝[>] α, slope g α t ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : α < t)
    have hgt : g t ≤ g α := hg_anti hα (hα.trans ht) ht.le
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hgt) (sub_nonneg.mpr ht.le)
  have htend : Filter.Tendsto (slope g α) (𝓝[>] α) (𝓝 g') :=
    (hasDerivAt_iff_tendsto_slope.mp hg').mono_left (nhdsGT_le_nhdsNE α)
  exact le_of_tendsto htend hslope_le

/-- Exact second-derivative characterization of concavity of `invWaiting f vBar` on `[0, ∞)` when
`f` is twice differentiable with `f' ≤ 0` on `(0, vBar)`:
`ConcaveOn ℝ (Set.Ici 0) (invWaiting f vBar)` iff
`2 f'(w(α)) + α f''(w(α)) w'(α) ≤ 0` for all `α > 0`. -/
theorem concaveOn_invWaiting_iff_deriv2 {f f' f'' : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar)
    (hf' : ∀ v, IsOpenDomainVal vBar v → HasDerivAt f (f' v) v)
    (hf'_nonpos : ∀ v, IsOpenDomainVal vBar v → f' v ≤ 0)
    (hf'' : ∀ v, IsOpenDomainVal vBar v → HasDerivAt f' (f'' v) v) :
    ConcaveOn ℝ (Set.Ici 0) (invWaiting f vBar) ↔
      ∀ α > 0, 2 * f' (invWaiting f vBar α) +
        α * f'' (invWaiting f vBar α) * deriv (invWaiting f vBar) α ≤ 0 := by
  set w := invWaiting f vBar
  have hw_cont : ContinuousOn w (Set.Ici 0) := continuousOn_invWaiting hf
  have hw_diff : ∀ α ∈ Set.Ioi 0, DifferentiableAt ℝ w α := fun α hα ↦
    (hasDerivAt_invWaiting hf hα (hf' _ (invWaiting_mem_openDomain hf hα))
      (hf'_nonpos _ (invWaiting_mem_openDomain hf hα))).differentiableAt
  have hw''_hasDeriv : ∀ α ∈ Set.Ioi 0, HasDerivAt (deriv w)
      ((2 * f' (w α) * deriv w α + α * f'' (w α) * (deriv w α) ^ 2) /
        (1 - α * f' (w α))) α := fun α hα ↦
    hasDerivAt_deriv_invWaiting hf hf' hf'_nonpos hα (hf'' _ (invWaiting_mem_openDomain hf hα))
  constructor
  · intro hw_conc α hα
    have hconc_Ioi : ConcaveOn ℝ (Set.Ioi 0) w :=
      ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦
        hw_conc.2 (Ioi_subset_Ici_self hx) (Ioi_subset_Ici_self hy) ha hb hab⟩
    have hanti : AntitoneOn (deriv w) (Set.Ioi 0) := hconc_Ioi.antitoneOn_deriv hw_diff
    have hw''_nonpos : (2 * f' (w α) * deriv w α + α * f'' (w α) * (deriv w α) ^ 2) /
        (1 - α * f' (w α)) ≤ 0 :=
      deriv_nonpos_of_antitoneOn_Ioi hanti hα (hw''_hasDeriv α hα)
    have hv_open := invWaiting_mem_openDomain hf hα
    have hden_pos : 0 < 1 - α * f' (w α) := by nlinarith [hf'_nonpos _ hv_open]
    have hdw_pos : 0 < deriv w α :=
      deriv_invWaiting_pos hf hα (hf' _ hv_open) (hf'_nonpos _ hv_open)
    have hnum_nonpos : 2 * f' (w α) * deriv w α + α * f'' (w α) * (deriv w α) ^ 2 ≤ 0 :=
      (div_nonpos_iff.mp hw''_nonpos).elim (fun h ↦ absurd h.2 hden_pos.not_ge) (fun h ↦ h.1)
    have hfact : 2 * f' (w α) * deriv w α + α * f'' (w α) * (deriv w α) ^ 2 =
        deriv w α * (2 * f' (w α) + α * f'' (w α) * deriv w α) := by ring
    rw [hfact] at hnum_nonpos
    exact (mul_nonpos_iff.mp hnum_nonpos).elim (fun h ↦ h.2) (fun h ↦ absurd h.1 hdw_pos.not_ge)
  · intro hcond
    refine concaveOn_of_deriv2_nonpos (convex_Ici 0) hw_cont ?_ ?_ ?_
    · rw [interior_Ici]
      exact fun α hα ↦ (hw_diff α hα).differentiableWithinAt
    · rw [interior_Ici]
      exact fun α hα ↦ (hw''_hasDeriv α hα).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro α hα
      have hα_pos : 0 < α := Set.mem_Ioi.mp hα
      change deriv (deriv w) α ≤ 0
      rw [(hw''_hasDeriv α hα).deriv]
      have hv_open := invWaiting_mem_openDomain hf hα_pos
      have hden_pos : 0 < 1 - α * f' (w α) := by nlinarith [hf'_nonpos _ hv_open, hα_pos]
      have hdw_pos : 0 < deriv w α :=
        deriv_invWaiting_pos hf hα_pos (hf' _ hv_open) (hf'_nonpos _ hv_open)
      refine div_nonpos_of_nonpos_of_nonneg ?_ hden_pos.le
      have hfact : 2 * f' (w α) * deriv w α + α * f'' (w α) * (deriv w α) ^ 2 =
          deriv w α * (2 * f' (w α) + α * f'' (w α) * deriv w α) := by ring
      rw [hfact]
      exact mul_nonpos_of_nonneg_of_nonpos hdw_pos.le (hcond α hα_pos)

/-- Strict second-derivative criterion for strict concavity of `invWaiting f vBar` on `[0, ∞)`:
if `2 f'(w(α)) + α f''(w(α)) w'(α) < 0` for all `α > 0`, then `w` is strictly concave on
`[0, ∞)`. -/
theorem strictConcaveOn_invWaiting_of_deriv2 {f f' f'' : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar)
    (hf' : ∀ v, IsOpenDomainVal vBar v → HasDerivAt f (f' v) v)
    (hf'_nonpos : ∀ v, IsOpenDomainVal vBar v → f' v ≤ 0)
    (hf'' : ∀ v, IsOpenDomainVal vBar v → HasDerivAt f' (f'' v) v)
    (hstrict : ∀ α > 0, 2 * f' (invWaiting f vBar α) +
      α * f'' (invWaiting f vBar α) * deriv (invWaiting f vBar) α < 0) :
    StrictConcaveOn ℝ (Set.Ici 0) (invWaiting f vBar) := by
  set w := invWaiting f vBar
  refine strictConcaveOn_of_deriv2_neg (convex_Ici 0) (continuousOn_invWaiting hf) ?_
  rw [interior_Ici]
  intro α hα
  have hα_pos : 0 < α := Set.mem_Ioi.mp hα
  change deriv (deriv w) α < 0
  have hv_open := invWaiting_mem_openDomain hf hα_pos
  have hw''_hasDeriv :=
    hasDerivAt_deriv_invWaiting hf hf' hf'_nonpos hα_pos (hf'' _ hv_open)
  rw [hw''_hasDeriv.deriv]
  have hden_pos : 0 < 1 - α * f' (w α) := by nlinarith [hf'_nonpos _ hv_open, hα_pos]
  have hdw_pos : 0 < deriv w α :=
    deriv_invWaiting_pos hf hα_pos (hf' _ hv_open) (hf'_nonpos _ hv_open)
  refine div_neg_of_neg_of_pos ?_ hden_pos
  have hfact : 2 * f' (w α) * deriv w α + α * f'' (w α) * (deriv w α) ^ 2 =
      deriv w α * (2 * f' (w α) + α * f'' (w α) * deriv w α) := by ring
  rw [hfact]
  exact mul_neg_of_pos_of_neg hdw_pos (hstrict α hα_pos)

end InvWaitingCalculus

/-! ### 4. Concavity Derivative Bounds and Boundary Limits -/

section InvWaitingBounds

/-- Whenever `invWaiting f vBar` is concave on `[0, ∞)` and differentiable at `α > 0`, its
derivative satisfies `w'(α) ≤ f(w(α))`. -/
theorem deriv_invWaiting_le_freq {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar)
    (hw_conc : ConcaveOn ℝ (Set.Ici 0) (invWaiting f vBar))
    {α : ℝ} (hα : 0 < α) (hw_diff : DifferentiableAt ℝ (invWaiting f vBar) α) :
    deriv (invWaiting f vBar) α ≤ f (invWaiting f vBar α) := by
  have hle := hw_conc.deriv_le_slope (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hα.le) hα hw_diff
  have hslope : slope (invWaiting f vBar) 0 α = f (invWaiting f vBar α) := by
    rw [slope_def_field, invWaiting_zero, sub_zero, sub_zero]
    conv_lhs => rw [invWaiting_eq_mul_freq hf hα.le]
    exact mul_div_cancel_left₀ _ hα.ne'
  exact hle.trans_eq hslope

/-- Strict upper bound `w'(α) < f(0)` for every `α > 0` when `w` is concave and differentiable at
`α`. -/
theorem deriv_invWaiting_lt_freq_zero {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar)
    (hw_conc : ConcaveOn ℝ (Set.Ici 0) (invWaiting f vBar))
    {α : ℝ} (hα : 0 < α) (hw_diff : DifferentiableAt ℝ (invWaiting f vBar) α) :
    deriv (invWaiting f vBar) α < f 0 := by
  have hle := deriv_invWaiting_le_freq hf hw_conc hα hw_diff
  have hlt : f (invWaiting f vBar α) < f 0 :=
    hf.strictAntiOn (isDomainVal_zero hf.satFlow_pos) (invWaiting_mem_domain hf hα.le)
      (invWaiting_pos hf hα)
  exact lt_of_le_of_lt hle hlt

/-- Nonnegativity `0 ≤ deriv (invWaiting f vBar) α` on `[0, ∞)`. -/
theorem deriv_invWaiting_nonneg {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) {α : ℝ} (hα : 0 < α) :
    0 ≤ deriv (invWaiting f vBar) α := by
  by_cases hd : DifferentiableAt ℝ (invWaiting f vBar) α
  · have htend : Filter.Tendsto (slope (invWaiting f vBar) α) (𝓝[>] α)
        (𝓝 (deriv (invWaiting f vBar) α)) :=
      (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left (nhdsGT_le_nhdsNE α)
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : α < t)
    have hmono := (strictMonoOn_invWaiting hf).monotoneOn hα.le (hα.le.trans ht.le) ht.le
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr hmono) (sub_nonneg.mpr ht.le)
  · rw [deriv_zero_of_not_differentiableAt hd]

/-- Convergence `w'(α) → f(0)` as `α → 0⁺` for any concave `w` differentiable on `(0, ∞)`, without
requiring differentiability of `f` at `0`. -/
theorem tendsto_deriv_invWaiting_zero {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar)
    (hw_conc : ConcaveOn ℝ (Set.Ici 0) (invWaiting f vBar))
    (hw_diff : ∀ α > 0, DifferentiableAt ℝ (invWaiting f vBar) α) :
    Filter.Tendsto (deriv (invWaiting f vBar)) (𝓝[>] 0) (𝓝 (f 0)) := by
  set w := invWaiting f vBar
  have hf_w_lim : Filter.Tendsto (fun α ↦ f (w α)) (𝓝[>] 0) (𝓝 (f 0)) := by
    have hw_cont0 : ContinuousWithinAt w (Set.Ici 0) 0 :=
      (continuousOn_invWaiting hf).continuousWithinAt (Set.mem_Ici.mpr le_rfl)
    have hf0 : ContinuousWithinAt f {v | IsDomainVal vBar v} 0 :=
      hf.continuousOn.continuousWithinAt (isDomainVal_zero hf.satFlow_pos)
    have hmaps : Set.MapsTo w (Set.Ici 0) {v | IsDomainVal vBar v} :=
      fun α hα ↦ invWaiting_mem_domain hf hα
    have hcomp : ContinuousWithinAt (f ∘ w) (Set.Ici 0) 0 := by
      have hf0' : ContinuousWithinAt f {v | IsDomainVal vBar v} (w 0) := by
        simpa [w, invWaiting_zero] using hf0
      exact hf0'.comp hw_cont0 hmaps
    have ht : Filter.Tendsto (fun α ↦ f (w α)) (𝓝[Set.Ici 0] 0) (𝓝 (f 0)) := by
      simpa [w, Function.comp_def, invWaiting_zero] using hcomp.tendsto
    exact ht.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hbelow : ∀ᶠ δ in 𝓝[>] 0, f 0 - ε < f (w δ) :=
    (tendsto_order.mp hf_w_lim).1 (f 0 - ε) (by linarith)
  obtain ⟨δ, hδ_lt, hδ_pos⟩ := (hbelow.and self_mem_nhdsWithin).exists
  have hIcc_cont : ContinuousOn w (Set.Icc 0 δ) :=
    (continuousOn_invWaiting hf).mono fun α hα ↦ Set.mem_Ici.mpr hα.1
  have hIoo_diff : DifferentiableOn ℝ w (Set.Ioo 0 δ) :=
    fun α hα ↦ (hw_diff α hα.1).differentiableWithinAt
  obtain ⟨c, hc_Ioo, hc_eq⟩ := exists_deriv_eq_slope w (a := 0) (b := δ) hδ_pos hIcc_cont hIoo_diff
  have hw0 : w 0 = 0 := invWaiting_zero f vBar
  have hwδ : w δ = δ * f (w δ) := invWaiting_eq_mul_freq hf hδ_pos.le
  have hc_val : deriv w c = f (w δ) := by
    rw [hc_eq, hw0, sub_zero, sub_zero]
    nth_rw 1 [hwδ]
    exact mul_div_cancel_left₀ _ hδ_pos.ne'
  have hconc_Ioi : ConcaveOn ℝ (Set.Ioi 0) w :=
    ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦
      hw_conc.2 (Ioi_subset_Ici_self hx) (Ioi_subset_Ici_self hy) ha hb hab⟩
  have hanti : AntitoneOn (deriv w) (Set.Ioi 0) :=
    hconc_Ioi.antitoneOn_deriv (fun α hα ↦ hw_diff α hα)
  filter_upwards [Ioo_mem_nhdsGT hc_Ioo.1] with α hα_Ioo
  have hlow : f 0 - ε < deriv w α := by
    calc
      f 0 - ε < f (w δ) := hδ_lt
      _ = deriv w c := hc_val.symm
      _ ≤ deriv w α := hanti hα_Ioo.1 hc_Ioo.1 hα_Ioo.2.le
  have hhigh : deriv w α < f 0 + ε :=
    lt_trans (deriv_invWaiting_lt_freq_zero hf hw_conc hα_Ioo.1 (hw_diff α hα_Ioo.1))
      (by linarith)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Convergence `w'(α) → 0` as `α → ∞` for any concave `w` differentiable on `(0, ∞)`, for both
finite saturation `vBar < ∞` and uncapacitated `vBar = ⊤`. -/
theorem tendsto_deriv_invWaiting_atTop {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar)
    (hw_conc : ConcaveOn ℝ (Set.Ici 0) (invWaiting f vBar))
    (hw_diff : ∀ α > 0, DifferentiableAt ℝ (invWaiting f vBar) α) :
    Filter.Tendsto (deriv (invWaiting f vBar)) Filter.atTop (𝓝 0) := by
  have hfw_zero : Filter.Tendsto (fun α ↦ f (invWaiting f vBar α)) Filter.atTop (𝓝 0) := by
    have hlim := tendsto_invWaiting_atTop hf
    have htz := hf.tendstoZero
    cases vBar with
    | top =>
      simp only [tendstoZeroAtCap_top] at htz
      exact htz.comp hlim
    | coe b =>
      simp only [tendstoZeroAtCap_coe] at htz
      exact htz.comp hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfw_zero ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with α hα
    exact deriv_invWaiting_nonneg hf hα
  · filter_upwards [Filter.eventually_gt_atTop 0] with α hα
    exact deriv_invWaiting_le_freq hf hw_conc hα (hw_diff α hα)

end InvWaitingBounds

end PaperLib.Optimization.CommonLines
