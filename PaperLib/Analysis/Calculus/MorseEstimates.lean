/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# One-Dimensional Quantitative Morse Estimates

Quantitative first-derivative lower bounds, one-sided quadratic separation estimates, and
sublevel-set Lebesgue measure bounds for $C^2$ functions on intervals satisfying a uniform
nondegeneracy condition near critical points.

## Main declarations

* `Analysis.Morse.HasUniformMorseCondition`: uniform nondegeneracy condition
  `|E' θ| ≤ δ → |E'' θ| ≥ c` with constant sign of `E''` on `[a, b]`.
* `Analysis.Morse.abs_deriv_ge_min_of_morse_pos`,
  `Analysis.Morse.abs_deriv_ge_min_of_morse_general`, `Analysis.Morse.abs_deriv_ge_min_of_morse`:
  quantitative derivative lower bound `min δ (c * |θ - θ_s|) ≤ |E' θ|` and sign monotonicity on
  each side of a critical point `θ_s`.
* `Analysis.Morse.abs_sub_ge_sq_of_morse`, `Analysis.Morse.abs_sub_ge_half_sq_of_morse`,
  `Analysis.Morse.abs_deriv_ge_min_of_contDiff`, `Analysis.Morse.abs_sub_ge_half_sq_of_contDiff`:
  one-sided quadratic separation `(c / 4) * |θ₂ - θ₁| ^ 2 ≤ |E θ₂ - E θ₁|` (and
  `(1 / 2) * |θ₂ - θ₁| ^ 2` for `c = 2`) and `ContDiffOn` wrappers.
* `Analysis.Morse.abs_sub_le_two_sqrt_of_morse_sublevel`,
  `Analysis.Morse.volume_preimage_Icc_le_of_morse`: sublevel diameter and Lebesgue measure
  bounds on `{θ ∈ Icc a b | |E θ - E₀| ≤ r}`.
* `Analysis.Morse.morse_sq_witness`: concrete quadratic witness.
-/

public section

noncomputable section

namespace Analysis.Morse

open Filter MeasureTheory Metric Set Topology

/-! ### 1. One-Dimensional Quantitative Morse Estimates -/

/-- Uniform 1D Morse nondegeneracy condition on `[a, b]`: whenever `|E' θ| ≤ δ`, the second
derivative `E'' θ` stays bounded away from zero with constant sign
(`c ≤ E'' θ` or `E'' θ ≤ -c`). -/
@[expose]
def HasUniformMorseCondition (E' E'' : ℝ → ℝ) (a b δ c : ℝ) : Prop :=
  (∀ θ ∈ Icc a b, |E' θ| ≤ δ → c ≤ E'' θ) ∨
    (∀ θ ∈ Icc a b, |E' θ| ≤ δ → E'' θ ≤ -c)

theorem hasUniformMorseCondition_def (E' E'' : ℝ → ℝ) (a b δ c : ℝ) :
    HasUniformMorseCondition E' E'' a b δ c =
      ((∀ θ ∈ Icc a b, |E' θ| ≤ δ → c ≤ E'' θ) ∨
        (∀ θ ∈ Icc a b, |E' θ| ≤ δ → E'' θ ≤ -c)) :=
  rfl

@[simp]
theorem hasUniformMorseCondition_iff (E' E'' : ℝ → ℝ) (a b δ c : ℝ) :
    HasUniformMorseCondition E' E'' a b δ c ↔
      (∀ θ ∈ Icc a b, |E' θ| ≤ δ → c ≤ E'' θ) ∨
        (∀ θ ∈ Icc a b, |E' θ| ≤ δ → E'' θ ≤ -c) :=
  Iff.rfl

private lemma strictMono_locally_of_hasDerivAt_pos {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (hf' : 0 < f') :
    ∃ r > 0, (∀ t, x < t → t < x + r → f x < f t) ∧
      (∀ t, x - r < t → t < x → f t < f x) := by
  have htend := hasDerivAt_iff_tendsto_slope.mp hf
  have hev : ∀ᶠ t in 𝓝[≠] x, (0 : ℝ) < (f t - f x) / (t - x) := by
    simpa [slope_def_field] using (tendsto_order.1 htend).1 0 hf'
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hball⟩ := hev
  refine ⟨r, hr, fun t hxt htr ↦ ?_, fun t htx htx' ↦ ?_⟩
  · have hpos := hball (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxt)]; linarith) hxt.ne'
    exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hxt)).mp hpos)
  · have hpos := hball (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr htx')]; linarith) htx'.ne
    rw [div_pos_iff] at hpos
    rcases hpos with ⟨hnum, hden⟩ | ⟨hnum, hden⟩
    · exfalso; linarith [sub_neg.mpr htx']
    · exact sub_neg.mp hnum

private lemma right_morse_aux {E E' E'' : ℝ → ℝ} {θ_s b δ c : ℝ}
    (hb : θ_s ≤ b) (hδ : 0 < δ) (hc : 0 < c)
    (hderiv : ∀ θ ∈ Icc θ_s b, HasDerivAt E (E' θ) θ ∧ HasDerivAt E' (E'' θ) θ)
    (hcont : ContinuousOn E'' (Icc θ_s b))
    (hzero : E' θ_s = 0)
    (hmorse : ∀ θ ∈ Icc θ_s b, |E' θ| ≤ δ → c ≤ E'' θ) :
    ∃ θ_d ∈ Icc θ_s b,
      (∀ x ∈ Icc θ_s θ_d, c ≤ E'' x) ∧
      (∀ θ ∈ Icc θ_s θ_d, min δ (c * (θ - θ_s)) ≤ E' θ) ∧
      (∀ θ₁ ∈ Icc θ_s θ_d, ∀ θ₂ ∈ Icc θ_s θ_d, θ₁ ≤ θ₂ →
        (c / 2) * (θ₂ - θ₁) ^ 2 ≤ E θ₂ - E θ₁) ∧
      (θ_d < b → ∀ θ ∈ Ioc θ_d b, δ < E' θ) := by
  let S : Set ℝ := {t ∈ Icc θ_s b | ∀ x ∈ Icc θ_s t, c ≤ E'' x}
  have hθs_mem : θ_s ∈ S := by
    refine ⟨⟨le_rfl, hb⟩, fun x hx ↦ ?_⟩
    have hx_eq : x = θ_s := le_antisymm hx.2 hx.1
    rw [hx_eq]
    exact hmorse θ_s ⟨le_rfl, hb⟩ (by simpa [hzero] using hδ.le)
  have hS_ne : S.Nonempty := ⟨θ_s, hθs_mem⟩
  have hS_bdd : BddAbove S := ⟨b, fun t ht ↦ ht.1.2⟩
  set θ_d := sSup S
  have hθd_mem : θ_d ∈ Icc θ_s b := ⟨le_csSup hS_bdd hθs_mem, csSup_le hS_ne fun t ht ↦ ht.1.2⟩
  have hE''_le : ∀ x ∈ Icc θ_s θ_d, c ≤ E'' x := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with hx_eq | hxlt
    · rw [hx_eq]
      rcases eq_or_lt_of_le hθd_mem.1 with hEq | hlt
      · rw [← hEq]; exact hθs_mem.2 θ_s ⟨le_rfl, le_rfl⟩
      · have hne : (𝓝[Ico θ_s θ_d] θ_d).NeBot := right_nhdsWithin_Ico_neBot hlt
        have htend : Tendsto E'' (𝓝[Ico θ_s θ_d] θ_d) (𝓝 (E'' θ_d)) :=
          (hcont θ_d hθd_mem).mono_left
            (nhdsWithin_mono θ_d fun y hy ↦ ⟨hy.1, hy.2.le.trans hθd_mem.2⟩)
        have hlt_ev : ∀ᶠ y in 𝓝[Ico θ_s θ_d] θ_d, c ≤ E'' y :=
          eventually_nhdsWithin_of_forall fun y hy ↦ by
            obtain ⟨t, htS, hyt⟩ := exists_lt_of_lt_csSup hS_ne hy.2
            exact htS.2 y ⟨hy.1, hyt.le⟩
        exact ge_of_tendsto htend hlt_ev
    · obtain ⟨t, htS, hxt⟩ := exists_lt_of_lt_csSup hS_ne hxlt
      exact htS.2 x ⟨hx.1, hxt.le⟩
  have hE'_diff_le : ∀ θ₁ ∈ Icc θ_s θ_d, ∀ θ₂ ∈ Icc θ_s θ_d, θ₁ ≤ θ₂ →
      c * (θ₂ - θ₁) ≤ E' θ₂ - E' θ₁ := by
    intro θ₁ hθ₁ θ₂ hθ₂ h12
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · simp
    · have hcont' : ContinuousOn E' (Icc θ₁ θ₂) := fun x hx ↦
        (hderiv x ⟨hθ₁.1.trans hx.1,
          (hx.2.trans hθ₂.2).trans hθd_mem.2⟩).2.continuousAt.continuousWithinAt
      have hderiv' : ∀ x ∈ Ioo θ₁ θ₂, HasDerivAt E' (E'' x) x := fun x hx ↦
        (hderiv x ⟨hθ₁.1.trans hx.1.le, (hx.2.le.trans hθ₂.2).trans hθd_mem.2⟩).2
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope E' E'' hlt hcont' hderiv'
      have hξ_mem : ξ ∈ Icc θ_s θ_d := ⟨hθ₁.1.trans hξ.1.le, hξ.2.le.trans hθ₂.2⟩
      have hcξ : c ≤ (E' θ₂ - E' θ₁) / (θ₂ - θ₁) := hslope ▸ hE''_le ξ hξ_mem
      exact (le_div_iff₀ (sub_pos.mpr hlt)).mp hcξ
  have hE'_ge : ∀ θ ∈ Icc θ_s θ_d, min δ (c * (θ - θ_s)) ≤ E' θ := by
    intro θ hθ
    have h := hE'_diff_le θ_s ⟨le_rfl, hθd_mem.1⟩ θ hθ hθ.1
    rw [hzero, sub_zero] at h
    exact min_le_of_right_le h
  have hE_sq : ∀ θ₁ ∈ Icc θ_s θ_d, ∀ θ₂ ∈ Icc θ_s θ_d, θ₁ ≤ θ₂ →
      (c / 2) * (θ₂ - θ₁) ^ 2 ≤ E θ₂ - E θ₁ := by
    intro θ₁ hθ₁ θ₂ hθ₂ h12
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · simp
    · let g : ℝ → ℝ := fun t ↦ E t - E θ₁ - E' θ₁ * (t - θ₁) - (c / 2) * (t - θ₁) ^ 2
      let g' : ℝ → ℝ := fun t ↦ E' t - E' θ₁ - c * (t - θ₁)
      have hgderiv : ∀ t ∈ Icc θ₁ θ₂, HasDerivAt g (g' t) t := by
        intro t ht
        have hdE := (hderiv t ⟨hθ₁.1.trans ht.1, (ht.2.trans hθ₂.2).trans hθd_mem.2⟩).1
        have h1 : HasDerivAt (fun x ↦ E' θ₁ * (x - θ₁)) (E' θ₁ * 1) t :=
          ((hasDerivAt_id' t).sub_const θ₁).const_mul (E' θ₁)
        have h2 : HasDerivAt (fun x ↦ (c / 2) * (x - θ₁) ^ 2)
            ((c / 2) * (2 * (t - θ₁) ^ 1 * 1)) t :=
          (((hasDerivAt_id' t).sub_const θ₁).pow 2).const_mul (c / 2)
        have hsub := ((hdE.sub_const (E θ₁)).sub h1).sub h2
        refine hsub.congr_deriv ?_
        dsimp [g']
        ring
      have hgcont : ContinuousOn g (Icc θ₁ θ₂) :=
        fun t ht ↦ (hgderiv t ht).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ :=
        exists_hasDerivAt_eq_slope g g' hlt hgcont (fun t ht ↦ hgderiv t ⟨ht.1.le, ht.2.le⟩)
      have hg'ξ : 0 ≤ g' ξ := by
        have h := hE'_diff_le θ₁ hθ₁ ξ ⟨hθ₁.1.trans hξ.1.le, hξ.2.le.trans hθ₂.2⟩ hξ.1.le
        dsimp [g']; linarith
      have hg_nonneg : 0 ≤ g θ₂ - g θ₁ :=
        (div_nonneg_iff.mp (hslope ▸ hg'ξ)).elim (fun h ↦ h.1)
          (fun h ↦ absurd h.2 (not_le.mpr (sub_pos.mpr hlt)))
      have hg1 : g θ₁ = 0 := by simp [g]
      have hE'1 : 0 ≤ E' θ₁ := by
        have h := hE'_diff_le θ_s ⟨le_rfl, hθd_mem.1⟩ θ₁ hθ₁ hθ₁.1
        rw [hzero, sub_zero] at h
        exact le_trans (mul_nonneg hc.le (sub_nonneg.mpr hθ₁.1)) h
      have hterm : 0 ≤ E' θ₁ * (θ₂ - θ₁) := mul_nonneg hE'1 (sub_nonneg.mpr h12)
      dsimp [g] at hg_nonneg
      linarith
  refine ⟨θ_d, hθd_mem, hE''_le, hE'_ge, hE_sq, fun hθdb θ hθ ↦ ?_⟩
  have hδ_le_d : δ ≤ E' θ_d := by
    by_contra! hlt
    have hE'd_nonneg : 0 ≤ E' θ_d := by
      have h := hE'_diff_le θ_s ⟨le_rfl, hθd_mem.1⟩ θ_d ⟨hθd_mem.1, le_rfl⟩ hθd_mem.1
      rw [hzero, sub_zero] at h
      exact le_trans (mul_nonneg hc.le (sub_nonneg.mpr hθd_mem.1)) h
    have hcont' : ContinuousAt (fun x ↦ |E' x|) θ_d :=
      (hderiv θ_d hθd_mem).2.continuousAt.abs
    obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hcont' (δ - |E' θ_d|) (by
      rw [abs_of_nonneg hE'd_nonneg]; linarith)
    set t₁ := min b (θ_d + r / 2)
    have ht₁_gt : θ_d < t₁ := lt_min hθdb (by linarith)
    have ht₁_mem : t₁ ∈ S := by
      refine ⟨⟨hθd_mem.1.trans ht₁_gt.le, min_le_left _ _⟩, fun x hx ↦ ?_⟩
      rcases le_or_gt x θ_d with hxd | hdx
      · exact hE''_le x ⟨hx.1, hxd⟩
      · have hdist : dist x θ_d < r := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hdx)]
          have : x ≤ θ_d + r / 2 := hx.2.trans (min_le_right _ _)
          linarith
        have hltδ : |E' x| < δ := by
          have := hball hdist
          rw [Real.dist_eq] at this
          linarith [le_abs_self (|E' x| - |E' θ_d|)]
        exact hmorse x ⟨hx.1, hx.2.trans (min_le_left _ _)⟩ hltδ.le
    exact absurd (le_csSup hS_bdd ht₁_mem) (not_le.mpr ht₁_gt)
  by_contra! hθ_le
  have hc_d : c ≤ E'' θ_d := hE''_le θ_d ⟨hθd_mem.1, le_rfl⟩
  have hnot_all_gt : ¬ (∀ x ∈ Ioc θ_d θ, δ < E' x) := by
    intro hall
    exact absurd (hall θ ⟨hθ.1, le_rfl⟩) (not_lt.mpr hθ_le)
  push Not at hnot_all_gt
  let T : Set ℝ := {x ∈ Ioc θ_d b | E' x ≤ δ}
  have hT_ne : T.Nonempty := by
    obtain ⟨x₀, hx₀, hx₀_le⟩ := hnot_all_gt
    exact ⟨x₀, ⟨hx₀.1, hx₀.2.trans hθ.2⟩, hx₀_le⟩
  have hT_bdd : BddBelow T := ⟨θ_d, fun x hx ↦ hx.1.1.le⟩
  set θ_star := sInf T
  have hθstar_ge : θ_d ≤ θ_star := le_csInf hT_ne fun x hx ↦ hx.1.1.le
  have hθstar_le : θ_star ≤ b :=
    (csInf_le hT_bdd hT_ne.some_mem).trans hT_ne.some_mem.1.2
  have hθstar_mem : θ_star ∈ Icc θ_s b := ⟨hθd_mem.1.trans hθstar_ge, hθstar_le⟩
  have hE'_star_le : E' θ_star ≤ δ := by
    rcases eq_or_lt_of_le hθstar_ge with hEq | hlt
    · rw [← hEq]
      by_contra! hgt
      have hpos_eps : 0 < E' θ_d - δ := sub_pos.mpr hgt
      obtain ⟨r₃, hr₃, hball₃⟩ :=
        Metric.continuousAt_iff.mp (hderiv θ_d hθd_mem).2.continuousAt (E' θ_d - δ) hpos_eps
      obtain ⟨x, hxT, hxlt⟩ := exists_lt_of_csInf_lt hT_ne (by linarith : θ_star < θ_star + r₃)
      have hdist : dist x θ_d < r₃ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxT.1.1)]
        have hxlt' : x - θ_star < r₃ := sub_lt_iff_lt_add'.mpr hxlt
        linarith
      have h1 := hball₃ hdist
      rw [Real.dist_eq] at h1
      have h2 : δ < E' x := by linarith [(abs_lt.mp h1).1]
      linarith [hxT.2]
    · have hcont' : ContinuousAt E' θ_star := (hderiv θ_star hθstar_mem).2.continuousAt
      by_contra! hgt
      obtain ⟨r₃, hr₃, hball₃⟩ :=
        Metric.continuousAt_iff.mp hcont' (E' θ_star - δ) (sub_pos.mpr hgt)
      obtain ⟨x, hxT, hxlt⟩ := exists_lt_of_csInf_lt hT_ne (by linarith : θ_star < θ_star + r₃)
      have hdist : dist x θ_star < r₃ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hT_bdd hxT))]
        exact sub_lt_iff_lt_add'.mpr hxlt
      have h1 := hball₃ hdist
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).1, hxT.2]
  have hθstar_gt_d : θ_d < θ_star := by
    by_contra! hle
    have hEq : θ_star = θ_d := le_antisymm hle hθstar_ge
    obtain ⟨r₃, hr₃, hmono_r, _⟩ :=
      strictMono_locally_of_hasDerivAt_pos (hderiv θ_d hθd_mem).2 (by linarith)
    set m := min b (θ_d + r₃ / 2)
    have hm_gt : θ_d < m := lt_min hθdb (by linarith)
    have hm_le : m ≤ b := min_le_left _ _
    have hm_not_T : m ∉ T := by
      rintro ⟨_, hm_le_δ⟩
      have hm_lt : m < θ_d + r₃ := by
        have : m ≤ θ_d + r₃ / 2 := min_le_right _ _
        linarith
      have hlt := hmono_r m hm_gt hm_lt
      linarith
    have hm_le_star : m ≤ θ_star := by
      refine le_csInf hT_ne fun x hxT ↦ ?_
      by_contra! hxm
      have hx_lt : x < θ_d + r₃ := by
        have : m ≤ θ_d + r₃ / 2 := min_le_right _ _
        linarith
      have hlt := hmono_r x hxT.1.1 hx_lt
      linarith [hxT.2]
    linarith
  have hE'_star_ge : δ ≤ E' θ_star := by
    by_contra! hlt
    have hhalf : θ_d < (θ_d + θ_star) / 2 ∧ (θ_d + θ_star) / 2 < θ_star := by
      constructor <;> linarith
    have hnotT : (θ_d + θ_star) / 2 ∉ T := fun hmem ↦
      absurd (csInf_le hT_bdd hmem) (not_le.mpr hhalf.2)
    have hgt : δ < E' ((θ_d + θ_star) / 2) := by
      by_contra! hle
      exact hnotT ⟨⟨hhalf.1, hhalf.2.le.trans hθstar_le⟩, hle⟩
    have hcont' : ContinuousOn E' (Icc ((θ_d + θ_star) / 2) θ_star) := fun x hx ↦
      (hderiv x ⟨hθd_mem.1.trans (hhalf.1.le.trans hx.1),
        hx.2.trans hθstar_le⟩).2.continuousAt.continuousWithinAt
    obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc' hhalf.2.le hcont' ⟨hlt.le, hgt.le⟩
    have hy_T : y ∈ T := ⟨⟨hhalf.1.trans_le hy_mem.1, hy_mem.2.trans hθstar_le⟩, hy_eq.le⟩
    have hlt_y : y < θ_star := by
      rcases eq_or_lt_of_le hy_mem.2 with hy_eq_s | hlt_y
      · exfalso
        have h1 : E' θ_star = δ := hy_eq_s ▸ hy_eq
        linarith
      · exact hlt_y
    exact absurd (csInf_le hT_bdd hy_T) (not_le.mpr hlt_y)
  have hE'_star_eq : E' θ_star = δ := le_antisymm hE'_star_le hE'_star_ge
  have hE''_star : c ≤ E'' θ_star :=
    hmorse θ_star hθstar_mem (by rw [hE'_star_eq, abs_of_pos hδ])
  obtain ⟨r₃, hr₃, _, hmono_l⟩ :=
    strictMono_locally_of_hasDerivAt_pos (hderiv θ_star hθstar_mem).2 (by linarith)
  set y := max ((θ_d + θ_star) / 2) (θ_star - r₃ / 2)
  have hy_gt : θ_d < y := lt_max_of_lt_left (by linarith)
  have hy_lt : y < θ_star := max_lt (by linarith) (by linarith)
  have hy_gt_r : θ_star - r₃ < y := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hy_lt_δ : E' y < δ := by
    have h := hmono_l y hy_gt_r hy_lt
    linarith
  have hy_T : y ∈ T := ⟨⟨hy_gt, hy_lt.le.trans hθstar_le⟩, hy_lt_δ.le⟩
  exact absurd (csInf_le hT_bdd hy_T) (not_le.mpr hy_lt)

/-- **Quantitative First-Derivative Lower Bound (Positive Curvature Case)**.
If `|E' θ| ≤ δ → c ≤ E'' θ` on `[a, b]` with `δ > 0`, `c > 0`, and `E' θ_s = 0` (`θ_s ∈ [a, b]`),
then `min δ (c * |θ - θ_s|) ≤ |E' θ|` for all `θ ∈ [a, b]`, `0 ≤ E' θ` on `[θ_s, b]`, and
`E' θ ≤ 0` on `[a, θ_s]`. -/
theorem abs_deriv_ge_min_of_morse_pos {E E' E'' : ℝ → ℝ} {a b θ_s δ c : ℝ}
    (hθs : θ_s ∈ Icc a b) (hδ : 0 < δ) (hc : 0 < c)
    (hderiv : ∀ θ ∈ Icc a b, HasDerivAt E (E' θ) θ ∧ HasDerivAt E' (E'' θ) θ)
    (hcont : ContinuousOn E'' (Icc a b))
    (hzero : E' θ_s = 0)
    (hmorse : ∀ θ ∈ Icc a b, |E' θ| ≤ δ → c ≤ E'' θ) :
    (∀ θ ∈ Icc a b, min δ (c * |θ - θ_s|) ≤ |E' θ|) ∧
      (∀ θ ∈ Icc θ_s b, 0 ≤ E' θ) ∧
      (∀ θ ∈ Icc a θ_s, E' θ ≤ 0) := by
  have hderivR : ∀ θ ∈ Icc θ_s b, HasDerivAt E (E' θ) θ ∧ HasDerivAt E' (E'' θ) θ :=
    fun θ hθ ↦ hderiv θ ⟨hθs.1.trans hθ.1, hθ.2⟩
  have hcontR : ContinuousOn E'' (Icc θ_s b) :=
    hcont.mono (fun θ hθ ↦ ⟨hθs.1.trans hθ.1, hθ.2⟩)
  have hmorseR : ∀ θ ∈ Icc θ_s b, |E' θ| ≤ δ → c ≤ E'' θ :=
    fun θ hθ ↦ hmorse θ ⟨hθs.1.trans hθ.1, hθ.2⟩
  obtain ⟨θ_dR, hθdR, _, hE'_geR, _, hbeyondR⟩ :=
    right_morse_aux hθs.2 hδ hc hderivR hcontR hzero hmorseR
  have hR_nonneg : ∀ θ ∈ Icc θ_s b, 0 ≤ E' θ := by
    intro θ hθ
    rcases le_or_gt θ θ_dR with hle | hgt
    · have h1 := hE'_geR θ ⟨hθ.1, hle⟩
      have hmin : 0 ≤ min δ (c * (θ - θ_s)) :=
        le_min hδ.le (mul_nonneg hc.le (sub_nonneg.mpr hθ.1))
      exact hmin.trans h1
    · have hdb : θ_dR < b := hgt.trans_le hθ.2
      exact hδ.le.trans (hbeyondR hdb θ ⟨hgt, hθ.2⟩).le
  let G : ℝ → ℝ := fun t ↦ E (-t)
  let G' : ℝ → ℝ := fun t ↦ -E' (-t)
  let G'' : ℝ → ℝ := fun t ↦ E'' (-t)
  have hderivL : ∀ t ∈ Icc (-θ_s) (-a), HasDerivAt G (G' t) t ∧ HasDerivAt G' (G'' t) t := by
    intro t ht
    have hmt : -t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1, hθs.2]⟩
    have h1 := (hderiv (-t) hmt).1.comp t (hasDerivAt_neg t)
    have h2 := (hderiv (-t) hmt).2.comp t (hasDerivAt_neg t)
    refine ⟨?_, ?_⟩
    · exact h1.congr_deriv (by dsimp [G']; ring)
    · exact h2.neg.congr_deriv (by dsimp [G'']; ring)
  have hcontL : ContinuousOn G'' (Icc (-θ_s) (-a)) :=
    hcont.comp continuous_neg.continuousOn fun t ht ↦
      ⟨by linarith [ht.2], by linarith [ht.1, hθs.2]⟩
  have hmorseL : ∀ t ∈ Icc (-θ_s) (-a), |G' t| ≤ δ → c ≤ G'' t := by
    intro t ht hle
    have hmt : -t ∈ Icc a b :=
      ⟨by linarith [ht.2], by linarith [ht.1, hθs.2]⟩
    rw [show |G' t| = |E' (-t)| by simp [G']] at hle
    exact hmorse (-t) hmt hle
  obtain ⟨θ_dL, hθdL, _, hG'_geL, _, hbeyondL⟩ :=
    right_morse_aux (neg_le_neg hθs.1) hδ hc hderivL hcontL (by simp [G', hzero]) hmorseL
  have hL_nonpos : ∀ θ ∈ Icc a θ_s, E' θ ≤ 0 := by
    intro θ hθ
    have hmθ : -θ ∈ Icc (-θ_s) (-a) := ⟨neg_le_neg hθ.2, neg_le_neg hθ.1⟩
    have hG_nonneg : 0 ≤ G' (-θ) := by
      rcases le_or_gt (-θ) θ_dL with hle | hgt
      · have h1 := hG'_geL (-θ) ⟨hmθ.1, hle⟩
        have hmin : 0 ≤ min δ (c * (-θ - -θ_s)) :=
          le_min hδ.le (mul_nonneg hc.le (sub_nonneg.mpr hmθ.1))
        exact hmin.trans h1
      · have hdb : θ_dL < -a := hgt.trans_le hmθ.2
        exact hδ.le.trans (hbeyondL hdb (-θ) ⟨hgt, hmθ.2⟩).le
    change 0 ≤ -E' (-(-θ)) at hG_nonneg
    simp only [neg_neg] at hG_nonneg
    linarith
  refine ⟨fun θ hθ ↦ ?_, hR_nonneg, hL_nonpos⟩
  rcases le_total θ_s θ with hle | hle
  · have h1 := hR_nonneg θ ⟨hle, hθ.2⟩
    rw [abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.mpr hle)]
    rcases le_or_gt θ θ_dR with hleR | hgtR
    · exact hE'_geR θ ⟨hle, hleR⟩
    · have hdb : θ_dR < b := hgtR.trans_le hθ.2
      exact (min_le_left δ (c * (θ - θ_s))).trans (hbeyondR hdb θ ⟨hgtR, hθ.2⟩).le
  · have h1 := hL_nonpos θ ⟨hθ.1, hle⟩
    rw [abs_of_nonpos h1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    have hmθ : -θ ∈ Icc (-θ_s) (-a) := ⟨neg_le_neg hle, neg_le_neg hθ.1⟩
    rcases le_or_gt (-θ) θ_dL with hleL | hgtL
    · have h2 := hG'_geL (-θ) ⟨hmθ.1, hleL⟩
      change min δ (c * (-θ - -θ_s)) ≤ -E' (-(-θ)) at h2
      have hdiff : -θ - -θ_s = θ_s - θ := by ring
      simpa [hdiff] using h2
    · have hdb : θ_dL < -a := hgtL.trans_le hmθ.2
      have h2 := (hbeyondL hdb (-θ) ⟨hgtL, hmθ.2⟩).le
      change δ ≤ -E' (-(-θ)) at h2
      simp only [neg_neg] at h2
      exact (min_le_left δ (c * (θ_s - θ))).trans (by linarith)

/-- **Quantitative First-Derivative Lower Bound (General Morse Condition, Arbitrary `c > 0`)**.
Given `HasUniformMorseCondition E' E'' a b δ c` with `δ > 0`, `c > 0`, and `E' θ_s = 0` at
`θ_s ∈ [a, b]`:
* For every `θ ∈ [a, b]`, `min δ (c * |θ - θ_s|) ≤ |E' θ|`.
* `E'` has opposite constant signs on `[θ_s, b]` and `[a, θ_s]` (`0 ≤ E' θ₁ * E' θ₂` whenever
  `θ₁, θ₂` lie on the same side of `θ_s`). -/
theorem abs_deriv_ge_min_of_morse_general {E E' E'' : ℝ → ℝ} {a b θ_s δ c : ℝ}
    (hθs : θ_s ∈ Icc a b) (hδ : 0 < δ) (hc : 0 < c)
    (hderiv : ∀ θ ∈ Icc a b, HasDerivAt E (E' θ) θ ∧ HasDerivAt E' (E'' θ) θ)
    (hcont : ContinuousOn E'' (Icc a b))
    (hzero : E' θ_s = 0)
    (hmorse : HasUniformMorseCondition E' E'' a b δ c) :
    (∀ θ ∈ Icc a b, min δ (c * |θ - θ_s|) ≤ |E' θ|) ∧
      (∀ θ₁ ∈ Icc θ_s b, ∀ θ₂ ∈ Icc θ_s b, 0 ≤ E' θ₁ * E' θ₂) ∧
      (∀ θ₁ ∈ Icc a θ_s, ∀ θ₂ ∈ Icc a θ_s, 0 ≤ E' θ₁ * E' θ₂) := by
  rcases hmorse with hpos | hneg
  · obtain ⟨habs, hR, hL⟩ :=
      abs_deriv_ge_min_of_morse_pos hθs hδ hc hderiv hcont hzero hpos
    refine ⟨habs, fun θ₁ h₁ θ₂ h₂ ↦ mul_nonneg (hR θ₁ h₁) (hR θ₂ h₂),
      fun θ₁ h₁ θ₂ h₂ ↦ mul_nonneg_of_nonpos_of_nonpos (hL θ₁ h₁) (hL θ₂ h₂)⟩
  · have hderivN : ∀ θ ∈ Icc a b, HasDerivAt (-E) (-E' θ) θ ∧ HasDerivAt (-E') (-E'' θ) θ :=
      fun θ hθ ↦ ⟨(hderiv θ hθ).1.neg, (hderiv θ hθ).2.neg⟩
    have hcontN : ContinuousOn (-E'') (Icc a b) := hcont.neg
    have hzeroN : (-E') θ_s = 0 := by simp [hzero]
    have hmorseN : ∀ θ ∈ Icc a b, |(-E') θ| ≤ δ → c ≤ (-E'') θ := by
      intro θ hθ hle
      rw [Pi.neg_apply, abs_neg] at hle
      have h1 := hneg θ hθ hle
      change c ≤ -E'' θ
      linarith
    obtain ⟨habsN, hRN, hLN⟩ :=
      abs_deriv_ge_min_of_morse_pos hθs hδ hc hderivN hcontN hzeroN hmorseN
    refine ⟨fun θ hθ ↦ by simpa using habsN θ hθ, fun θ₁ h₁ θ₂ h₂ ↦ ?_,
      fun θ₁ h₁ θ₂ h₂ ↦ ?_⟩
    · have h1 := hRN θ₁ h₁
      have h2 := hRN θ₂ h₂
      change 0 ≤ -E' θ₁ at h1
      change 0 ≤ -E' θ₂ at h2
      nlinarith
    · have h1 := hLN θ₁ h₁
      have h2 := hLN θ₂ h₂
      change -E' θ₁ ≤ 0 at h1
      change -E' θ₂ ≤ 0 at h2
      nlinarith

/-- **Derivative Lower Bound (`c = 2`)**.
If `HasUniformMorseCondition E' E'' a b δ 2` with `δ > 0` and `E' θ_s = 0` (`θ_s ∈ [a, b]`), then
`min δ |θ - θ_s| ≤ |E' θ|` for all `θ ∈ [a, b]` (in fact `min δ (2 * |θ - θ_s|) ≤ |E' θ|`). -/
theorem abs_deriv_ge_min_of_morse {E E' E'' : ℝ → ℝ} {a b θ_s δ : ℝ}
    (hθs : θ_s ∈ Icc a b) (hδ : 0 < δ)
    (hderiv : ∀ θ ∈ Icc a b, HasDerivAt E (E' θ) θ ∧ HasDerivAt E' (E'' θ) θ)
    (hcont : ContinuousOn E'' (Icc a b))
    (hzero : E' θ_s = 0)
    (hmorse : HasUniformMorseCondition E' E'' a b δ 2) :
    ∀ θ ∈ Icc a b, min δ |θ - θ_s| ≤ |E' θ| := by
  intro θ hθ
  have h := (abs_deriv_ge_min_of_morse_general hθs hδ (by norm_num : (0 : ℝ) < 2)
    hderiv hcont hzero hmorse).1 θ hθ
  have hle : min δ |θ - θ_s| ≤ min δ (2 * |θ - θ_s|) :=
    min_le_min_left δ (by linarith [abs_nonneg (θ - θ_s)])
  exact hle.trans h

private lemma one_sided_sq_pos_right {E E' E'' : ℝ → ℝ} {θ_s b δ c : ℝ}
    (hb : θ_s ≤ b) (hδ : 0 < δ) (hc : 0 < c)
    (hderiv : ∀ θ ∈ Icc θ_s b, HasDerivAt E (E' θ) θ ∧ HasDerivAt E' (E'' θ) θ)
    (hcont : ContinuousOn E'' (Icc θ_s b))
    (hzero : E' θ_s = 0)
    (hmorse : ∀ θ ∈ Icc θ_s b, |E' θ| ≤ δ → c ≤ E'' θ)
    {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Icc θ_s b) (h₂ : θ₂ ∈ Icc θ_s b) (h12 : θ₁ ≤ θ₂)
    (hgap : θ₂ - θ₁ ≤ δ / c) :
    (c / 4) * (θ₂ - θ₁) ^ 2 ≤ E θ₂ - E θ₁ := by
  obtain ⟨θ_d, hθd, _, _, hsq, hbeyond⟩ :=
    right_morse_aux hb hδ hc hderiv hcont hzero hmorse
  rcases le_or_gt θ₂ θ_d with h2d | hd2
  · have h := hsq θ₁ ⟨h₁.1, h12.trans h2d⟩ θ₂ ⟨h₂.1, h2d⟩ h12
    have hnonneg : 0 ≤ (c / 4) * (θ₂ - θ₁) ^ 2 := by positivity
    linarith
  · have hdb : θ_d < b := hd2.trans_le h₂.2
    have hbeyond_case : ∀ u v : ℝ, θ_d ≤ u → u ≤ v → v ≤ b → v - u ≤ δ / c →
        (c / 2) * (v - u) ^ 2 ≤ E v - E u := by
      intro u v hdu huv hvb hvu
      rcases eq_or_lt_of_le huv with rfl | huv_lt
      · simp
      · have hcontE : ContinuousOn E (Icc u v) := fun x hx ↦
          (hderiv x ⟨hθd.1.trans (hdu.trans hx.1),
            hx.2.trans hvb⟩).1.continuousAt.continuousWithinAt
        have hderivE : ∀ x ∈ Ioo u v, HasDerivAt E (E' x) x := fun x hx ↦
          (hderiv x ⟨hθd.1.trans (hdu.trans hx.1.le), hx.2.le.trans hvb⟩).1
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope E E' huv_lt hcontE hderivE
        have hξ_mem : ξ ∈ Ioc θ_d b := ⟨hdu.trans_lt hξ.1, hξ.2.le.trans hvb⟩
        have hE'ξ : δ < E' ξ := hbeyond hdb ξ hξ_mem
        have hdiv : δ ≤ (E v - E u) / (v - u) := hslope ▸ hE'ξ.le
        have hlin : δ * (v - u) ≤ E v - E u := (le_div_iff₀ (sub_pos.mpr huv_lt)).mp hdiv
        have hmul_gap : c * (v - u) ≤ δ := (le_div_iff₀' hc).mp hvu
        nlinarith [sub_nonneg.mpr huv]
    rcases le_or_gt θ_d θ₁ with hd1 | h1d
    · have h := hbeyond_case θ₁ θ₂ hd1 h12 h₂.2 hgap
      have hnonneg : 0 ≤ (c / 4) * (θ₂ - θ₁) ^ 2 := by positivity
      linarith
    · have hsub1 : θ_d - θ₁ ≤ δ / c := by linarith
      have hsub2 : θ₂ - θ_d ≤ δ / c := by linarith
      have hpart1 := hsq θ₁ ⟨h₁.1, h1d.le⟩ θ_d ⟨hθd.1, le_rfl⟩ h1d.le
      have hpart2 := hbeyond_case θ_d θ₂ le_rfl hd2.le h₂.2 hsub2
      have hquad : (c / 4) * (θ₂ - θ₁) ^ 2 ≤
          (c / 2) * (θ₂ - θ_d) ^ 2 + (c / 2) * (θ_d - θ₁) ^ 2 := by
        have hdiff : 0 ≤ (c / 4) * ((θ₂ - θ_d) - (θ_d - θ₁)) ^ 2 := by positivity
        linarith
      linarith

private lemma reflect_morse_setup {a b θ_s δ c : ℝ} (hθs : θ_s ∈ Icc a b)
    {F F' F'' : ℝ → ℝ}
    (hdF : ∀ θ ∈ Icc a b, HasDerivAt F (F' θ) θ ∧ HasDerivAt F' (F'' θ) θ)
    (hcF : ContinuousOn F'' (Icc a b)) (hzF : F' θ_s = 0)
    (hmF : ∀ θ ∈ Icc a b, |F' θ| ≤ δ → c ≤ F'' θ) :
    let G : ℝ → ℝ := fun t ↦ F (-t)
    let G' : ℝ → ℝ := fun t ↦ -F' (-t)
    let G'' : ℝ → ℝ := fun t ↦ F'' (-t)
    (∀ t ∈ Icc (-θ_s) (-a), HasDerivAt G (G' t) t ∧ HasDerivAt G' (G'' t) t) ∧
      ContinuousOn G'' (Icc (-θ_s) (-a)) ∧
      G' (-θ_s) = 0 ∧
      (∀ t ∈ Icc (-θ_s) (-a), |G' t| ≤ δ → c ≤ G'' t) := by
  intro G G' G''
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    have hmt : -t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1, hθs.2]⟩
    have h1 := (hdF (-t) hmt).1.comp t (hasDerivAt_neg t)
    have h2 := (hdF (-t) hmt).2.comp t (hasDerivAt_neg t)
    exact ⟨h1.congr_deriv (by dsimp [G']; ring), h2.neg.congr_deriv (by dsimp [G'']; ring)⟩
  · exact hcF.comp continuous_neg.continuousOn fun t ht ↦
      ⟨by linarith [ht.2], by linarith [ht.1, hθs.2]⟩
  · simp [G', hzF]
  · intro t ht hle
    exact hmF (-t) ⟨by linarith [ht.2], by linarith [ht.1, hθs.2]⟩ (by simpa [G'] using hle)

/-- **One-Sided Quantitative Quadratic Separation (General Positive Constants `δ, c > 0`)**.
If `HasUniformMorseCondition E' E'' a b δ c` with `δ > 0`, `c > 0`, and `E' θ_s = 0`
(`θ_s ∈ [a, b]`), and if `θ₁, θ₂ ∈ [a, b]` lie on the same side of `θ_s` (both `≥ θ_s` or both
`≤ θ_s`) with `|θ₂ - θ₁| ≤ δ / c`, then `(c / 4) * |θ₂ - θ₁| ^ 2 ≤ |E θ₂ - E θ₁|`. -/
theorem abs_sub_ge_sq_of_morse {E E' E'' : ℝ → ℝ} {a b θ_s δ c : ℝ}
    (hθs : θ_s ∈ Icc a b) (hδ : 0 < δ) (hc : 0 < c)
    (hderiv : ∀ θ ∈ Icc a b, HasDerivAt E (E' θ) θ ∧ HasDerivAt E' (E'' θ) θ)
    (hcont : ContinuousOn E'' (Icc a b))
    (hzero : E' θ_s = 0)
    (hmorse : HasUniformMorseCondition E' E'' a b δ c)
    {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Icc a b) (h₂ : θ₂ ∈ Icc a b)
    (hside : (θ_s ≤ θ₁ ∧ θ_s ≤ θ₂) ∨ (θ₁ ≤ θ_s ∧ θ₂ ≤ θ_s))
    (hgap : |θ₂ - θ₁| ≤ δ / c) :
    (c / 4) * |θ₂ - θ₁| ^ 2 ≤ |E θ₂ - E θ₁| := by
  have wlog_pos : ∀ (F F' F'' : ℝ → ℝ) (u v : ℝ),
      (∀ θ ∈ Icc a b, HasDerivAt F (F' θ) θ ∧ HasDerivAt F' (F'' θ) θ) →
      ContinuousOn F'' (Icc a b) → F' θ_s = 0 →
      (∀ θ ∈ Icc a b, |F' θ| ≤ δ → c ≤ F'' θ) →
      u ∈ Icc a b → v ∈ Icc a b →
      ((θ_s ≤ u ∧ θ_s ≤ v) ∨ (u ≤ θ_s ∧ v ≤ θ_s)) →
      |v - u| ≤ δ / c →
      (c / 4) * |v - u| ^ 2 ≤ |F v - F u| := by
    intro F F' F'' u v hdF hcF hzF hmF hu hv hsd hgp
    have hderivR : ∀ θ ∈ Icc θ_s b, HasDerivAt F (F' θ) θ ∧ HasDerivAt F' (F'' θ) θ :=
      fun θ hθ ↦ hdF θ ⟨hθs.1.trans hθ.1, hθ.2⟩
    have hcontR : ContinuousOn F'' (Icc θ_s b) :=
      hcF.mono (fun θ hθ ↦ ⟨hθs.1.trans hθ.1, hθ.2⟩)
    have hmorseR : ∀ θ ∈ Icc θ_s b, |F' θ| ≤ δ → c ≤ F'' θ :=
      fun θ hθ ↦ hmF θ ⟨hθs.1.trans hθ.1, hθ.2⟩
    rcases hsd with ⟨hsu, hsv⟩ | ⟨hus, hvs⟩
    · rcases le_total u v with huv | hvu
      · rw [abs_of_nonneg (sub_nonneg.mpr huv)] at hgp ⊢
        exact (one_sided_sq_pos_right hθs.2 hδ hc hderivR hcontR hzF hmorseR
          ⟨hsu, hu.2⟩ ⟨hsv, hv.2⟩ huv hgp).trans (le_abs_self _)
      · rw [abs_sub_comm v u, abs_of_nonneg (sub_nonneg.mpr hvu)] at hgp ⊢
        rw [abs_sub_comm (F v) (F u)]
        exact (one_sided_sq_pos_right hθs.2 hδ hc hderivR hcontR hzF hmorseR
          ⟨hsv, hv.2⟩ ⟨hsu, hu.2⟩ hvu hgp).trans (le_abs_self _)
    · obtain ⟨hdG, hcG, hzG, hmG⟩ := reflect_morse_setup hθs hdF hcF hzF hmF
      let G : ℝ → ℝ := fun t ↦ F (-t)
      have hmu : -u ∈ Icc (-θ_s) (-a) := ⟨neg_le_neg hus, neg_le_neg hu.1⟩
      have hmv : -v ∈ Icc (-θ_s) (-a) := ⟨neg_le_neg hvs, neg_le_neg hv.1⟩
      rcases le_total (-u) (-v) with huv | hvu
      · have hgp' : -v - -u ≤ δ / c := by
          have habs : |-v - -u| = |v - u| := by rw [show -v - -u = -(v - u) by ring, abs_neg]
          rw [← abs_of_nonneg (sub_nonneg.mpr huv), habs]
          exact hgp
        have hres := one_sided_sq_pos_right (neg_le_neg hθs.1) hδ hc hdG hcG hzG hmG
          hmu hmv huv hgp'
        have heqF : G (-v) - G (-u) = F v - F u := by simp [G]
        have heqsq : (-v - -u) ^ 2 = |v - u| ^ 2 := by rw [sq_abs]; ring
        rw [heqF, heqsq] at hres
        exact hres.trans (le_abs_self _)
      · have hgp' : -u - -v ≤ δ / c := by
          have habs : |-u - -v| = |v - u| := by rw [show -u - -v = v - u by ring]
          rw [← abs_of_nonneg (sub_nonneg.mpr hvu), habs]
          exact hgp
        have hres := one_sided_sq_pos_right (neg_le_neg hθs.1) hδ hc hdG hcG hzG hmG
          hmv hmu hvu hgp'
        have heqF : G (-u) - G (-v) = F u - F v := by simp [G]
        have heqsq : (-u - -v) ^ 2 = |v - u| ^ 2 := by rw [sq_abs]; ring
        rw [heqF, heqsq] at hres
        rw [abs_sub_comm (F v) (F u)]
        exact hres.trans (le_abs_self _)
  rcases hmorse with hpos | hneg
  · exact wlog_pos E E' E'' θ₁ θ₂ hderiv hcont hzero hpos h₁ h₂ hside hgap
  · have hderivN : ∀ θ ∈ Icc a b, HasDerivAt (-E) (-E' θ) θ ∧ HasDerivAt (-E') (-E'' θ) θ :=
      fun θ hθ ↦ ⟨(hderiv θ hθ).1.neg, (hderiv θ hθ).2.neg⟩
    have hmorseN : ∀ θ ∈ Icc a b, |(-E') θ| ≤ δ → c ≤ (-E'') θ := by
      intro θ hθ hle
      rw [Pi.neg_apply, abs_neg] at hle
      have h1 := hneg θ hθ hle
      change c ≤ -E'' θ
      linarith
    have hres := wlog_pos (-E) (-E') (-E'') θ₁ θ₂ hderivN hcont.neg (by simp [hzero]) hmorseN
      h₁ h₂ hside hgap
    have heq : |(-E) θ₂ - (-E) θ₁| = |E θ₂ - E θ₁| := by
      rw [show (-E) θ₂ - (-E) θ₁ = -(E θ₂ - E θ₁) by simp; ring, abs_neg]
    rwa [heq] at hres

/-- **One-Sided Quadratic Separation (`c = 2`)**.
Let `E : ℝ → ℝ` have `HasDerivAt E (E' θ) θ` and `HasDerivAt E' (E'' θ) θ` with `E''`
continuous on `[a, b]`, a critical point `θ_s ∈ [a, b]` (`E' θ_s = 0`), and
`HasUniformMorseCondition E' E'' a b δ 2` (`δ > 0`). If `θ₁, θ₂ ∈ [a, b]` lie on the same side
of `θ_s` and `|θ₁ - θ₂| ≤ δ`, then `(1 / 2) * |θ₂ - θ₁| ^ 2 ≤ |E θ₂ - E θ₁|`. -/
theorem abs_sub_ge_half_sq_of_morse {E E' E'' : ℝ → ℝ} {a b θ_s δ : ℝ}
    (hθs : θ_s ∈ Icc a b) (hδ : 0 < δ)
    (hderiv : ∀ θ ∈ Icc a b, HasDerivAt E (E' θ) θ ∧ HasDerivAt E' (E'' θ) θ)
    (hcont : ContinuousOn E'' (Icc a b))
    (hzero : E' θ_s = 0)
    (hmorse : HasUniformMorseCondition E' E'' a b δ 2)
    {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Icc a b) (h₂ : θ₂ ∈ Icc a b)
    (hside : (θ_s ≤ θ₁ ∧ θ_s ≤ θ₂) ∨ (θ₁ ≤ θ_s ∧ θ₂ ≤ θ_s))
    (hgap : |θ₁ - θ₂| ≤ δ) :
    (1 / 2 : ℝ) * |θ₂ - θ₁| ^ 2 ≤ |E θ₂ - E θ₁| := by
  have hpos_half_sq : ∀ (F F' F'' : ℝ → ℝ) (u v : ℝ),
      (∀ θ ∈ Icc a b, HasDerivAt F (F' θ) θ ∧ HasDerivAt F' (F'' θ) θ) →
      ContinuousOn F'' (Icc a b) → F' θ_s = 0 →
      (∀ θ ∈ Icc a b, |F' θ| ≤ δ → (2 : ℝ) ≤ F'' θ) →
      u ∈ Icc a b → v ∈ Icc a b →
      ((θ_s ≤ u ∧ θ_s ≤ v) ∨ (u ≤ θ_s ∧ v ≤ θ_s)) →
      |u - v| ≤ δ →
      (1 / 2 : ℝ) * |v - u| ^ 2 ≤ |F v - F u| := by
    intro F F' F'' u v hdF hcF hzF hmF hu hv hsd hgp
    have hderivR : ∀ θ ∈ Icc θ_s b, HasDerivAt F (F' θ) θ ∧ HasDerivAt F' (F'' θ) θ :=
      fun θ hθ ↦ hdF θ ⟨hθs.1.trans hθ.1, hθ.2⟩
    have hcontR : ContinuousOn F'' (Icc θ_s b) :=
      hcF.mono (fun θ hθ ↦ ⟨hθs.1.trans hθ.1, hθ.2⟩)
    have hmorseR : ∀ θ ∈ Icc θ_s b, |F' θ| ≤ δ → (2 : ℝ) ≤ F'' θ :=
      fun θ hθ ↦ hmF θ ⟨hθs.1.trans hθ.1, hθ.2⟩
    have hright : ∀ x y : ℝ, θ_s ≤ x → x ≤ y → y ≤ b → y - x ≤ δ →
        (1 / 2 : ℝ) * (y - x) ^ 2 ≤ F y - F x := by
      intro x y hsx hxy hyb hyx
      obtain ⟨θ_d, hθd, _, _, hsq, hbeyond⟩ :=
        right_morse_aux hθs.2 hδ (by norm_num : (0 : ℝ) < 2) hderivR hcontR hzF hmorseR
      rcases le_or_gt y θ_d with hyd | hdy
      · have h := hsq x ⟨hsx, hxy.trans hyd⟩ y ⟨hsx.trans hxy, hyd⟩ hxy
        nlinarith [sq_nonneg (y - x)]
      · have hdb : θ_d < b := hdy.trans_le hyb
        have hbeyond_sq : ∀ p q : ℝ, θ_d ≤ p → p ≤ q → q ≤ b → q - p ≤ δ →
            (q - p) ^ 2 ≤ F q - F p := by
          intro p q hdp hpq hqb hqp
          rcases eq_or_lt_of_le hpq with rfl | hpq_lt
          · simp
          · have hcontE : ContinuousOn F (Icc p q) := fun t ht ↦
              (hderivR t ⟨hθd.1.trans (hdp.trans ht.1),
                ht.2.trans hqb⟩).1.continuousAt.continuousWithinAt
            have hderivE : ∀ t ∈ Ioo p q, HasDerivAt F (F' t) t := fun t ht ↦
              (hderivR t ⟨hθd.1.trans (hdp.trans ht.1.le), ht.2.le.trans hqb⟩).1
            obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope F F' hpq_lt hcontE hderivE
            have hξ_mem : ξ ∈ Ioc θ_d b := ⟨hdp.trans_lt hξ.1, hξ.2.le.trans hqb⟩
            have hF'ξ : δ ≤ F' ξ := (hbeyond hdb ξ hξ_mem).le
            have hdiv : δ ≤ (F q - F p) / (q - p) := hslope ▸ hF'ξ
            have hlin : δ * (q - p) ≤ F q - F p := (le_div_iff₀ (sub_pos.mpr hpq_lt)).mp hdiv
            nlinarith [sub_nonneg.mpr hpq]
        rcases le_or_gt θ_d x with hdx | hxd
        · have h := hbeyond_sq x y hdx hxy hyb hyx
          nlinarith [sq_nonneg (y - x)]
        · have hy_d : y - θ_d ≤ δ := by linarith
          have h1 := hsq x ⟨hsx, hxd.le⟩ θ_d ⟨hθd.1, le_rfl⟩ hxd.le
          have h2 := hbeyond_sq θ_d y le_rfl hdy.le hyb hy_d
          nlinarith [sq_nonneg ((y - θ_d) - (θ_d - x))]
    rcases hsd with ⟨hsu, hsv⟩ | ⟨hus, hvs⟩
    · rcases le_total u v with huv | hvu
      · have hgp' : v - u ≤ δ := by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)] at hgp
        rw [abs_of_nonneg (sub_nonneg.mpr huv)]
        exact (hright u v hsu huv hv.2 hgp').trans (le_abs_self _)
      · have hgp' : u - v ≤ δ := by rwa [abs_of_nonneg (sub_nonneg.mpr hvu)] at hgp
        rw [abs_sub_comm v u, abs_of_nonneg (sub_nonneg.mpr hvu), abs_sub_comm (F v) (F u)]
        exact (hright v u hsv hvu hu.2 hgp').trans (le_abs_self _)
    · obtain ⟨hdG, hcG, hzG, hmG⟩ := reflect_morse_setup hθs hdF hcF hzF hmF
      let G : ℝ → ℝ := fun t ↦ F (-t)
      let G' : ℝ → ℝ := fun t ↦ -F' (-t)
      have hderivRG : ∀ t ∈ Icc (-θ_s) (-a), HasDerivAt G (G' t) t ∧ HasDerivAt G' (F'' (-t)) t :=
        hdG
      have hcontRG : ContinuousOn (fun t ↦ F'' (-t)) (Icc (-θ_s) (-a)) := hcG
      have hmorseRG : ∀ t ∈ Icc (-θ_s) (-a), |G' t| ≤ δ → (2 : ℝ) ≤ F'' (-t) := hmG
      have hrightG : ∀ x y : ℝ, -θ_s ≤ x → x ≤ y → y ≤ -a → y - x ≤ δ →
          (1 / 2 : ℝ) * (y - x) ^ 2 ≤ G y - G x := by
        intro x y hsx hxy hyb hyx
        obtain ⟨θ_d, hθd, _, _, hsq, hbeyond⟩ :=
          right_morse_aux (neg_le_neg hθs.1) hδ (by norm_num : (0 : ℝ) < 2)
            hderivRG hcontRG hzG hmorseRG
        rcases le_or_gt y θ_d with hyd | hdy
        · have h := hsq x ⟨hsx, hxy.trans hyd⟩ y ⟨hsx.trans hxy, hyd⟩ hxy
          nlinarith [sq_nonneg (y - x)]
        · have hdb : θ_d < -a := hdy.trans_le hyb
          have hbeyond_sq : ∀ p q : ℝ, θ_d ≤ p → p ≤ q → q ≤ -a → q - p ≤ δ →
              (q - p) ^ 2 ≤ G q - G p := by
            intro p q hdp hpq hqb hqp
            rcases eq_or_lt_of_le hpq with rfl | hpq_lt
            · simp
            · have hcontE : ContinuousOn G (Icc p q) := fun t ht ↦
                (hderivRG t ⟨hθd.1.trans (hdp.trans ht.1),
                  ht.2.trans hqb⟩).1.continuousAt.continuousWithinAt
              have hderivE : ∀ t ∈ Ioo p q, HasDerivAt G (G' t) t := fun t ht ↦
                (hderivRG t ⟨hθd.1.trans (hdp.trans ht.1.le), ht.2.le.trans hqb⟩).1
              obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope G G' hpq_lt hcontE hderivE
              have hξ_mem : ξ ∈ Ioc θ_d (-a) := ⟨hdp.trans_lt hξ.1, hξ.2.le.trans hqb⟩
              have hG'ξ : δ ≤ G' ξ := (hbeyond hdb ξ hξ_mem).le
              have hdiv : δ ≤ (G q - G p) / (q - p) := hslope ▸ hG'ξ
              have hlin : δ * (q - p) ≤ G q - G p := (le_div_iff₀ (sub_pos.mpr hpq_lt)).mp hdiv
              nlinarith [sub_nonneg.mpr hpq]
          rcases le_or_gt θ_d x with hdx | hxd
          · have h := hbeyond_sq x y hdx hxy hyb hyx
            nlinarith [sq_nonneg (y - x)]
          · have hy_d : y - θ_d ≤ δ := by linarith
            have h1 := hsq x ⟨hsx, hxd.le⟩ θ_d ⟨hθd.1, le_rfl⟩ hxd.le
            have h2 := hbeyond_sq θ_d y le_rfl hdy.le hyb hy_d
            nlinarith [sq_nonneg ((y - θ_d) - (θ_d - x))]
      rcases le_total (-u) (-v) with huv | hvu
      · have hgp' : -v - -u ≤ δ := by
          have heq : |-v - -u| = |u - v| := by rw [show -v - -u = u - v by ring]
          have habs : |-v - -u| ≤ δ := heq ▸ hgp
          rwa [abs_of_nonneg (sub_nonneg.mpr huv)] at habs
        have hres := hrightG (-u) (-v) (neg_le_neg hus) huv (neg_le_neg hv.1) hgp'
        have heq1 : G (-v) - G (-u) = F v - F u := by simp [G]
        have heq2 : (-v - -u) ^ 2 = |v - u| ^ 2 := by rw [sq_abs]; ring
        rw [heq1, heq2] at hres
        exact hres.trans (le_abs_self _)
      · have hgp' : -u - -v ≤ δ := by
          have heq : |-u - -v| = |u - v| := by rw [show -u - -v = -(u - v) by ring, abs_neg]
          have habs : |-u - -v| ≤ δ := heq ▸ hgp
          rwa [abs_of_nonneg (sub_nonneg.mpr hvu)] at habs
        have hres := hrightG (-v) (-u) (neg_le_neg hvs) hvu (neg_le_neg hu.1) hgp'
        have heq1 : G (-u) - G (-v) = F u - F v := by simp [G]
        have heq2 : (-u - -v) ^ 2 = |v - u| ^ 2 := by rw [sq_abs]; ring
        rw [heq1, heq2] at hres
        rw [abs_sub_comm (F v) (F u)]
        exact hres.trans (le_abs_self _)
  rcases hmorse with hpos | hneg
  · exact hpos_half_sq E E' E'' θ₁ θ₂ hderiv hcont hzero hpos h₁ h₂ hside hgap
  · have hderivN : ∀ θ ∈ Icc a b, HasDerivAt (-E) (-E' θ) θ ∧ HasDerivAt (-E') (-E'' θ) θ :=
      fun θ hθ ↦ ⟨(hderiv θ hθ).1.neg, (hderiv θ hθ).2.neg⟩
    have hmorseN : ∀ θ ∈ Icc a b, |(-E') θ| ≤ δ → (2 : ℝ) ≤ (-E'') θ := by
      intro θ hθ hle
      rw [Pi.neg_apply, abs_neg] at hle
      have h1 := hneg θ hθ hle
      change (2 : ℝ) ≤ -E'' θ
      linarith
    have hres := hpos_half_sq (-E) (-E') (-E'') θ₁ θ₂ hderivN hcont.neg (by simp [hzero]) hmorseN
      h₁ h₂ hside hgap
    have heq : |(-E) θ₂ - (-E) θ₁| = |E θ₂ - E θ₁| := by
      rw [show (-E) θ₂ - (-E) θ₁ = -(E θ₂ - E θ₁) by simp; ring, abs_neg]
    rwa [heq] at hres

/-- **Open-Neighborhood `ContDiffOn` Wrapper (First Derivative)**. -/
theorem abs_deriv_ge_min_of_contDiff {E : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {a b θ_s δ : ℝ}
    (hIcc : Icc a b ⊆ U) (hθs : θ_s ∈ Icc a b) (hδ : 0 < δ)
    (hE : ContDiffOn ℝ 2 E U)
    (hzero : deriv E θ_s = 0)
    (hmorse : HasUniformMorseCondition (deriv E) (iteratedDeriv 2 E) a b δ 2) :
    ∀ θ ∈ Icc a b, min δ |θ - θ_s| ≤ |deriv E θ| := by
  have h1 : DifferentiableOn ℝ E U :=
    (hE.of_le (m := 1) (by norm_num)).differentiableOn one_ne_zero
  have h2_cont : ContDiffOn ℝ 1 (deriv E) U :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hU).mp hE).2.2
  have hd1 : DifferentiableOn ℝ (deriv E) U := h2_cont.differentiableOn one_ne_zero
  have hcont : ContinuousOn (iteratedDeriv 2 E) (Icc a b) := by
    have hcontU : ContinuousOn (deriv (deriv E)) U :=
      ((contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hU).mp h2_cont).2.2.continuousOn
    refine (hcontU.mono hIcc).congr fun θ _ ↦ ?_
    simp [iteratedDeriv_succ]
  have hderiv : ∀ θ ∈ Icc a b,
      HasDerivAt E (deriv E θ) θ ∧ HasDerivAt (deriv E) (iteratedDeriv 2 E θ) θ := by
    intro θ hθ
    have hmem : θ ∈ U := hIcc hθ
    have hdE : DifferentiableAt ℝ E θ := (h1 θ hmem).differentiableAt (hU.mem_nhds hmem)
    have hdE' : DifferentiableAt ℝ (deriv E) θ := (hd1 θ hmem).differentiableAt (hU.mem_nhds hmem)
    refine ⟨hdE.hasDerivAt, ?_⟩
    simpa [iteratedDeriv_succ] using hdE'.hasDerivAt
  exact abs_deriv_ge_min_of_morse hθs hδ hderiv hcont hzero hmorse

/-- **Open-Neighborhood `ContDiffOn` Wrapper (Quadratic Separation)**. -/
theorem abs_sub_ge_half_sq_of_contDiff {E : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {a b θ_s δ : ℝ}
    (hIcc : Icc a b ⊆ U) (hθs : θ_s ∈ Icc a b) (hδ : 0 < δ)
    (hE : ContDiffOn ℝ 2 E U)
    (hzero : deriv E θ_s = 0)
    (hmorse : HasUniformMorseCondition (deriv E) (iteratedDeriv 2 E) a b δ 2)
    {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Icc a b) (h₂ : θ₂ ∈ Icc a b)
    (hside : (θ_s ≤ θ₁ ∧ θ_s ≤ θ₂) ∨ (θ₁ ≤ θ_s ∧ θ₂ ≤ θ_s))
    (hgap : |θ₁ - θ₂| ≤ δ) :
    (1 / 2 : ℝ) * |θ₂ - θ₁| ^ 2 ≤ |E θ₂ - E θ₁| := by
  have h1 : DifferentiableOn ℝ E U :=
    (hE.of_le (m := 1) (by norm_num)).differentiableOn one_ne_zero
  have h2_cont : ContDiffOn ℝ 1 (deriv E) U :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hU).mp hE).2.2
  have hd1 : DifferentiableOn ℝ (deriv E) U := h2_cont.differentiableOn one_ne_zero
  have hcont : ContinuousOn (iteratedDeriv 2 E) (Icc a b) := by
    have hcontU : ContinuousOn (deriv (deriv E)) U :=
      ((contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hU).mp h2_cont).2.2.continuousOn
    refine (hcontU.mono hIcc).congr fun θ _ ↦ ?_
    simp [iteratedDeriv_succ]
  have hderiv : ∀ θ ∈ Icc a b,
      HasDerivAt E (deriv E θ) θ ∧ HasDerivAt (deriv E) (iteratedDeriv 2 E θ) θ := by
    intro θ hθ
    have hmem : θ ∈ U := hIcc hθ
    have hdE : DifferentiableAt ℝ E θ := (h1 θ hmem).differentiableAt (hU.mem_nhds hmem)
    have hdE' : DifferentiableAt ℝ (deriv E) θ := (hd1 θ hmem).differentiableAt (hU.mem_nhds hmem)
    refine ⟨hdE.hasDerivAt, ?_⟩
    simpa [iteratedDeriv_succ] using hdE'.hasDerivAt
  exact abs_sub_ge_half_sq_of_morse hθs hδ hderiv hcont hzero hmorse h₁ h₂ hside hgap

/-! ### 2. Sublevel Diameter and Lebesgue Measure Estimates -/

/-- **One-Sided Sublevel Diameter Bound**.
On each monotonicity half-interval `[θ_s, b]` or `[a, θ_s]`, any two points in the `r`-sublevel set
`{θ | |E θ - E₀| ≤ r}` (with `4 * r ≤ δ ^ 2`) satisfy `|θ₂ - θ₁| ≤ 2 * √r`. -/
theorem abs_sub_le_two_sqrt_of_morse_sublevel {E E' E'' : ℝ → ℝ} {a b θ_s δ E₀ r : ℝ}
    (hθs : θ_s ∈ Icc a b) (hδ : 0 < δ) (hr : 0 ≤ r) (hrδ : 4 * r ≤ δ ^ 2)
    (hderiv : ∀ θ ∈ Icc a b, HasDerivAt E (E' θ) θ ∧ HasDerivAt E' (E'' θ) θ)
    (hcont : ContinuousOn E'' (Icc a b))
    (hzero : E' θ_s = 0)
    (hmorse : HasUniformMorseCondition E' E'' a b δ 2)
    {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Icc a b) (h₂ : θ₂ ∈ Icc a b)
    (hside : (θ_s ≤ θ₁ ∧ θ_s ≤ θ₂) ∨ (θ₁ ≤ θ_s ∧ θ₂ ≤ θ_s))
    (hsub₁ : |E θ₁ - E₀| ≤ r) (hsub₂ : |E θ₂ - E₀| ≤ r) :
    |θ₂ - θ₁| ≤ 2 * Real.sqrt r := by
  have hE_diff : |E θ₂ - E θ₁| ≤ 2 * r := by
    calc
      |E θ₂ - E θ₁| = |(E θ₂ - E₀) - (E θ₁ - E₀)| := by ring_nf
      _ ≤ |E θ₂ - E₀| + |E θ₁ - E₀| := abs_sub _ _
      _ ≤ r + r := add_le_add hsub₂ hsub₁
      _ = 2 * r := by ring
  rcases le_or_gt |θ₁ - θ₂| δ with hgap | hgt
  · have hquad := abs_sub_ge_half_sq_of_morse hθs hδ hderiv hcont hzero hmorse h₁ h₂ hside hgap
    have hsq : |θ₂ - θ₁| ^ 2 ≤ (2 * Real.sqrt r) ^ 2 := by
      calc
        |θ₂ - θ₁| ^ 2 = 2 * ((1 / 2 : ℝ) * |θ₂ - θ₁| ^ 2) := by ring
        _ ≤ 2 * |E θ₂ - E θ₁| := by linarith
        _ ≤ 2 * (2 * r) := by linarith
        _ = 4 * r := by ring
        _ = (2 * Real.sqrt r) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hr]
            ring
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq
  · exfalso
    have hmono_diff : ∀ (F F' F'' : ℝ → ℝ),
        (∀ θ ∈ Icc a b, HasDerivAt F (F' θ) θ ∧ HasDerivAt F' (F'' θ) θ) →
        ContinuousOn F'' (Icc a b) → F' θ_s = 0 →
        (∀ θ ∈ Icc a b, |F' θ| ≤ δ → (2 : ℝ) ≤ F'' θ) →
        ∀ u v : ℝ, u ∈ Icc a b → v ∈ Icc a b →
        ((θ_s ≤ u ∧ θ_s ≤ v) ∨ (u ≤ θ_s ∧ v ≤ θ_s)) →
        |u - v| > δ →
        (1 / 2 : ℝ) * δ ^ 2 < |F v - F u| := by
      intro F F' F'' hdF hcF hzF hmF u v hu hv hsd hgt_uv
      have hright_gap : ∀ p q : ℝ, θ_s ≤ p → p < q → q ≤ b → δ < q - p →
          (1 / 2 : ℝ) * δ ^ 2 < F q - F p := by
        intro p q hsp hpq hqb hqp
        let m := p + δ
        have hpm : p ≤ m := le_add_of_nonneg_right hδ.le
        have hmb : m ≤ b := by linarith
        have h1 := abs_sub_ge_half_sq_of_morse hθs hδ hdF hcF hzF (Or.inl hmF)
          ⟨hθs.1.trans hsp, hpm.trans hmb⟩ ⟨hθs.1.trans (hsp.trans hpm), hmb⟩
          (Or.inl ⟨hsp, hsp.trans hpm⟩) (by simp [m, abs_of_pos hδ])
        have hFmono : MonotoneOn F (Icc θ_s b) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc θ_s b)
            (fun θ hθ ↦ (hdF θ ⟨hθs.1.trans hθ.1, hθ.2⟩).1.continuousAt.continuousWithinAt)
            (fun θ hθ ↦
              (hdF θ ⟨hθs.1.trans (interior_subset hθ).1,
                (interior_subset hθ).2⟩).1.differentiableAt.differentiableWithinAt)
            fun θ hθ ↦ ?_
          have hR := (abs_deriv_ge_min_of_morse_pos hθs hδ (by norm_num : (0 : ℝ) < 2)
            hdF hcF hzF hmF).2.1 θ (interior_subset hθ)
          rwa [(hdF θ ⟨hθs.1.trans (interior_subset hθ).1,
            (interior_subset hθ).2⟩).1.deriv]
        have hFp_le_Fm : F p ≤ F m :=
          hFmono ⟨hsp, hpm.trans hmb⟩ ⟨hsp.trans hpm, hmb⟩ hpm
        have hmv_pos : 0 < F q - F m := by
          have hcontF : ContinuousOn F (Icc m q) := fun t ht ↦
            (hdF t ⟨hθs.1.trans (hsp.trans (hpm.trans ht.1)),
              ht.2.trans hqb⟩).1.continuousAt.continuousWithinAt
          have hderivF : ∀ t ∈ Ioo m q, HasDerivAt F (F' t) t := fun t ht ↦
            (hdF t ⟨hθs.1.trans (hsp.trans (hpm.trans ht.1.le)), ht.2.le.trans hqb⟩).1
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope F F' (by linarith : m < q)
            hcontF hderivF
          have hξ_mem : ξ ∈ Icc a b :=
            ⟨hθs.1.trans (hsp.trans (hpm.trans hξ.1.le)), hξ.2.le.trans hqb⟩
          have hge := (abs_deriv_ge_min_of_morse_pos hθs hδ (by norm_num : (0 : ℝ) < 2)
            hdF hcF hzF hmF).1 ξ hξ_mem
          have hR := (abs_deriv_ge_min_of_morse_pos hθs hδ (by norm_num : (0 : ℝ) < 2)
            hdF hcF hzF hmF).2.1 ξ ⟨hsp.trans (hpm.trans hξ.1.le), hξ.2.le.trans hqb⟩
          have hξ_pos : 0 < ξ - θ_s := by linarith [hξ.1]
          have hF'ξ_pos : 0 < F' ξ := by
            rw [abs_of_nonneg hR, abs_of_pos hξ_pos] at hge
            exact lt_of_lt_of_le (lt_min hδ (by linarith)) hge
          exact (div_pos_iff_of_pos_right (by linarith : 0 < q - m)).mp (hslope ▸ hF'ξ_pos)
        have h1' : (1 / 2 : ℝ) * δ ^ 2 ≤ F m - F p := by
          have habs : |m - p| = δ := by simp [m, abs_of_pos hδ]
          rw [habs, abs_of_nonneg (sub_nonneg.mpr hFp_le_Fm)] at h1
          exact h1
        linarith
      rcases hsd with ⟨hsu, hsv⟩ | ⟨hus, hvs⟩
      · rcases lt_trichotomy u v with huv | rfl | hvu
        · have hqp : δ < v - u := by rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr huv)] at hgt_uv
          exact (hright_gap u v hsu huv hv.2 hqp).trans_le (le_abs_self _)
        · simp at hgt_uv; linarith
        · have hqp : δ < u - v := by rwa [abs_of_pos (sub_pos.mpr hvu)] at hgt_uv
          rw [abs_sub_comm (F v) (F u)]
          exact (hright_gap v u hsv hvu hu.2 hqp).trans_le (le_abs_self _)
      · obtain ⟨hdG, hcG, hzG, hmG⟩ := reflect_morse_setup hθs hdF hcF hzF hmF
        let G : ℝ → ℝ := fun t ↦ F (-t)
        let G' : ℝ → ℝ := fun t ↦ -F' (-t)
        have hGm : ∀ x y : ℝ, -θ_s ≤ x → x < y → y ≤ -a → δ < y - x →
            (1 / 2 : ℝ) * δ ^ 2 < G y - G x := by
          intro x y hsx hxy hyb hyx
          have hGmono : MonotoneOn G (Icc (-θ_s) (-a)) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc (-θ_s) (-a))
              (fun t ht ↦ (hdG t ht).1.continuousAt.continuousWithinAt)
              (fun t ht ↦
                (hdG t (interior_subset ht)).1.differentiableAt.differentiableWithinAt)
              fun t ht ↦ ?_
            have hR := (abs_deriv_ge_min_of_morse_pos (a := -θ_s) (b := -a) (θ_s := -θ_s)
              ⟨le_rfl, neg_le_neg hθs.1⟩ hδ (by norm_num : (0 : ℝ) < 2)
              hdG hcG hzG hmG).2.1 t (interior_subset ht)
            rwa [(hdG t (interior_subset ht)).1.deriv]
          let mx := x + δ
          have hxm : x ≤ mx := le_add_of_nonneg_right hδ.le
          have hmb : mx ≤ -a := by linarith
          have hGx_le_Gm : G x ≤ G mx := hGmono ⟨hsx, hxm.trans hmb⟩ ⟨hsx.trans hxm, hmb⟩ hxm
          have hmy_pos : 0 < G y - G mx := by
            have hcontG : ContinuousOn G (Icc mx y) := fun t ht ↦
              (hdG t ⟨hsx.trans (hxm.trans ht.1), ht.2.trans hyb⟩).1.continuousAt.continuousWithinAt
            have hderivG : ∀ t ∈ Ioo mx y, HasDerivAt G (G' t) t := fun t ht ↦
              (hdG t ⟨hsx.trans (hxm.trans ht.1.le), ht.2.le.trans hyb⟩).1
            obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope G G' (by linarith : mx < y)
              hcontG hderivG
            have hξ_mem : ξ ∈ Icc (-θ_s) (-a) :=
              ⟨hsx.trans (hxm.trans hξ.1.le), hξ.2.le.trans hyb⟩
            have hge := (abs_deriv_ge_min_of_morse_pos (a := -θ_s) (b := -a) (θ_s := -θ_s)
              ⟨le_rfl, neg_le_neg hθs.1⟩ hδ (by norm_num : (0 : ℝ) < 2)
              hdG hcG hzG hmG).1 ξ hξ_mem
            have hR := (abs_deriv_ge_min_of_morse_pos (a := -θ_s) (b := -a) (θ_s := -θ_s)
              ⟨le_rfl, neg_le_neg hθs.1⟩ hδ (by norm_num : (0 : ℝ) < 2)
              hdG hcG hzG hmG).2.1 ξ hξ_mem
            have hξ_pos : 0 < ξ - (-θ_s) := by linarith [hξ.1]
            have hG'ξ_pos : 0 < G' ξ := by
              rw [abs_of_nonneg hR, abs_of_pos hξ_pos] at hge
              exact lt_of_lt_of_le (lt_min hδ (by linarith)) hge
            exact (div_pos_iff_of_pos_right (by linarith : 0 < y - mx)).mp (hslope ▸ hG'ξ_pos)
          have h1' : (1 / 2 : ℝ) * δ ^ 2 ≤ G mx - G x := by
            have h1 := abs_sub_ge_half_sq_of_morse (a := -θ_s) (b := -a) (θ_s := -θ_s)
              ⟨le_rfl, neg_le_neg hθs.1⟩ hδ hdG hcG hzG (Or.inl hmG)
              ⟨hsx, hxm.trans hmb⟩ ⟨hsx.trans hxm, hmb⟩ (Or.inl ⟨hsx, hsx.trans hxm⟩)
              (by simp [mx, abs_of_pos hδ])
            have habs : |mx - x| = δ := by simp [mx, abs_of_pos hδ]
            rw [habs, abs_of_nonneg (sub_nonneg.mpr hGx_le_Gm)] at h1
            exact h1
          linarith
        rcases lt_trichotomy (-u) (-v) with huv | heq | hvu
        · have hqp : δ < -v - -u := by
            have heq1 : |-v - -u| = |u - v| := by rw [show -v - -u = u - v by ring]
            have hgt1 : δ < |-v - -u| := heq1 ▸ hgt_uv
            rwa [abs_of_pos (sub_pos.mpr huv)] at hgt1
          have hres := hGm (-u) (-v) (neg_le_neg hus) huv (neg_le_neg hv.1) hqp
          have heq1 : G (-v) - G (-u) = F v - F u := by simp [G]
          rw [heq1] at hres
          exact hres.trans_le (le_abs_self _)
        · have huv_eq : u = v := neg_inj.mp heq
          subst huv_eq
          simp at hgt_uv
          linarith
        · have hqp : δ < -u - -v := by
            have heq1 : |-u - -v| = |u - v| := by rw [show -u - -v = -(u - v) by ring, abs_neg]
            have hgt1 : δ < |-u - -v| := heq1 ▸ hgt_uv
            rwa [abs_of_pos (sub_pos.mpr hvu)] at hgt1
          have hres := hGm (-v) (-u) (neg_le_neg hvs) hvu (neg_le_neg hu.1) hqp
          have heq1 : G (-u) - G (-v) = F u - F v := by simp [G]
          rw [heq1] at hres
          rw [abs_sub_comm (F v) (F u)]
          exact hres.trans_le (le_abs_self _)
    rcases hmorse with hpos | hneg
    · have h1 := hmono_diff E E' E'' hderiv hcont hzero hpos θ₁ θ₂ h₁ h₂ hside hgt
      linarith
    · have hderivN : ∀ θ ∈ Icc a b, HasDerivAt (-E) (-E' θ) θ ∧ HasDerivAt (-E') (-E'' θ) θ :=
        fun θ hθ ↦ ⟨(hderiv θ hθ).1.neg, (hderiv θ hθ).2.neg⟩
      have hmorseN : ∀ θ ∈ Icc a b, |(-E') θ| ≤ δ → (2 : ℝ) ≤ (-E'') θ := by
        intro θ hθ hle
        rw [Pi.neg_apply, abs_neg] at hle
        have hle2 := hneg θ hθ hle
        change 2 ≤ -E'' θ
        linarith
      have h1 := hmono_diff (-E) (-E') (-E'') hderivN hcont.neg (by simp [hzero]) hmorseN
        θ₁ θ₂ h₁ h₂ hside hgt
      have heq : |(-E) θ₂ - (-E) θ₁| = |E θ₂ - E θ₁| := by
        rw [show (-E) θ₂ - (-E) θ₁ = -(E θ₂ - E θ₁) by simp; ring, abs_neg]
      linarith

private lemma c2_taylor_extension {E : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hE : ContDiffOn ℝ 2 E (Icc a b)) :
    ∃ E_ext E'_ext E''_ext : ℝ → ℝ,
      EqOn E_ext E (Icc a b) ∧
      EqOn E'_ext (derivWithin E (Icc a b)) (Icc a b) ∧
      EqOn E''_ext (iteratedDerivWithin 2 E (Icc a b)) (Icc a b) ∧
      (∀ θ ∈ Icc a b, HasDerivAt E_ext (E'_ext θ) θ ∧ HasDerivAt E'_ext (E''_ext θ) θ) ∧
      ContinuousOn E''_ext (Icc a b) := by
  have huniq := uniqueDiffOn_Icc hab
  have hE1 : ContDiffOn ℝ 1 E (Icc a b) := hE.of_le (by norm_num)
  have hcont0 : ContinuousOn E (Icc a b) := hE.continuousOn
  have hcont1 : ContinuousOn (derivWithin E (Icc a b)) (Icc a b) :=
    hE1.continuousOn_derivWithin huniq (by norm_num)
  have hcont2 : ContinuousOn (iteratedDerivWithin 2 E (Icc a b)) (Icc a b) :=
    hE.continuousOn_iteratedDerivWithin (by norm_num) huniq
  let E' := derivWithin E (Icc a b)
  let E'' := iteratedDerivWithin 2 E (Icc a b)
  have hd1_in : ∀ θ ∈ Ioo a b, HasDerivAt E (E' θ) θ := fun θ hθ ↦ by
    have hd : DifferentiableAt ℝ E θ :=
      ((hE1.differentiableOn one_ne_zero) θ (Ioo_subset_Icc_self hθ)).differentiableAt
        (Icc_mem_nhds hθ.1 hθ.2)
    have heq : derivWithin E (Icc a b) θ = deriv E θ :=
      derivWithin_of_mem_nhds (Icc_mem_nhds hθ.1 hθ.2)
    rw [show E' θ = deriv E θ from heq]
    exact hd.hasDerivAt
  have hd1_icc : ∀ θ ∈ Icc a b, HasDerivWithinAt E (E' θ) (Icc a b) θ := fun θ hθ ↦
    TauCeti.hasDerivWithinAt_Icc_of_continuousOn hcont0 hcont1 hd1_in hθ
  have hd2_in : ∀ θ ∈ Ioo a b, HasDerivAt E' (E'' θ) θ := fun θ hθ ↦ by
    simpa [E', E'', iteratedDerivWithin_succ] using
      hE.hasDerivAt_iteratedDerivWithin (k := 1) (by norm_num) (Icc_mem_nhds hθ.1 hθ.2)
  have hd2_icc : ∀ θ ∈ Icc a b, HasDerivWithinAt E' (E'' θ) (Icc a b) θ := fun θ hθ ↦
    TauCeti.hasDerivWithinAt_Icc_of_continuousOn hcont1 hcont2 hd2_in hθ
  let E_ext : ℝ → ℝ := fun t ↦
    if t < a then E a + E' a * (t - a) + (E'' a / 2) * (t - a) ^ 2
    else if t ≤ b then E t
    else E b + E' b * (t - b) + (E'' b / 2) * (t - b) ^ 2
  let E'_ext : ℝ → ℝ := fun t ↦
    if t < a then E' a + E'' a * (t - a)
    else if t ≤ b then E' t
    else E' b + E'' b * (t - b)
  let E''_ext : ℝ → ℝ := fun t ↦
    if t < a then E'' a else if t ≤ b then E'' t else E'' b
  have hE_eq : EqOn E_ext E (Icc a b) := fun t ht ↦ by
    simp [E_ext, not_lt.mpr ht.1, ht.2]
  have hE'_eq : EqOn E'_ext E' (Icc a b) := fun t ht ↦ by
    simp [E'_ext, not_lt.mpr ht.1, ht.2]
  have hE''_eq : EqOn E''_ext E'' (Icc a b) := fun t ht ↦ by
    simp [E''_ext, not_lt.mpr ht.1, ht.2]
  refine ⟨E_ext, E'_ext, E''_ext, hE_eq, hE'_eq, hE''_eq, fun θ hθ ↦ ?_, hcont2.congr hE''_eq⟩
  have hasDerivAt_quad_pt (x₀ c₀ c₁ c₂ : ℝ) :
      HasDerivAt (fun t ↦ c₀ + c₁ * (t - x₀) + (c₂ / 2) * (t - x₀) ^ 2) c₁ x₀ := by
    have hd := (((hasDerivAt_id' x₀).sub_const x₀).const_mul c₁ |>.const_add c₀).add
      ((((hasDerivAt_id' x₀).sub_const x₀).pow 2).const_mul (c₂ / 2))
    exact hd.congr_deriv (by ring)
  have hasDerivAt_lin_pt (x₀ c₁ c₂ : ℝ) :
      HasDerivAt (fun t ↦ c₁ + c₂ * (t - x₀)) c₂ x₀ := by
    have hd := (((hasDerivAt_id' x₀).sub_const x₀).const_mul c₂).const_add c₁
    exact hd.congr_deriv (by ring)
  have stitch_pt {f : ℝ → ℝ} {d x : ℝ}
      (hL : HasDerivWithinAt f d (Iic x) x) (hR : HasDerivWithinAt f d (Ici x) x) :
      HasDerivAt f d x := by
    have hu : Iic x ∪ Ici x = Set.univ := Iic_union_Ici
    have hU := hL.union hR
    rwa [hu, hasDerivWithinAt_univ] at hU
  have hna_b : ¬ b < a := not_lt.mpr hab.le
  have h1_full : ∀ θ ∈ Icc a b, HasDerivAt E_ext (E'_ext θ) θ := by
    intro θ hθ
    rw [hE'_eq hθ]
    rcases eq_or_lt_of_le hθ.1 with hEq | hgt_a
    · have hL : HasDerivWithinAt E_ext (E' a) (Iic a) a := by
        refine (hasDerivAt_quad_pt a (E a) (E' a) (E'' a)).hasDerivWithinAt.congr_of_eventuallyEq
          (eventually_nhdsWithin_of_forall fun t ht ↦ ?_) (by simp [E_ext, hab.le])
        rcases lt_or_eq_of_le ht with hlt | rfl
        · simp [E_ext, hlt]
        · simp [E_ext, hab.le]
      have hR : HasDerivWithinAt E_ext (E' a) (Ici a) a := by
        have hsub : HasDerivWithinAt E_ext (E' a) (Icc a b) a :=
          (hd1_icc a ⟨le_rfl, hab.le⟩).congr hE_eq (hE_eq ⟨le_rfl, hab.le⟩)
        exact hsub.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hab)
      rw [← hEq]
      exact stitch_pt hL hR
    · rcases eq_or_lt_of_le hθ.2 with hEq | hlt_b
      · have hL : HasDerivWithinAt E_ext (E' b) (Iic b) b := by
          have hsub : HasDerivWithinAt E_ext (E' b) (Icc a b) b :=
            (hd1_icc b ⟨hab.le, le_rfl⟩).congr hE_eq (hE_eq ⟨hab.le, le_rfl⟩)
          exact hsub.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hab)
        have hR : HasDerivWithinAt E_ext (E' b) (Ici b) b := by
          refine (hasDerivAt_quad_pt b (E b) (E' b) (E'' b)).hasDerivWithinAt.congr_of_eventuallyEq
            (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
            (by simp [E_ext, hna_b])
          rcases eq_or_lt_of_le ht with rfl | hgt
          · simp [E_ext, hna_b]
          · have hna : ¬ t < a := not_lt.mpr (hab.le.trans hgt.le)
            simp [E_ext, hna, hgt.not_ge]
        rw [hEq]
        exact stitch_pt hL hR
      · exact (hd1_in θ ⟨hgt_a, hlt_b⟩).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hgt_a hlt_b) fun t ht ↦
            hE_eq (Ioo_subset_Icc_self ht))
  have h2_full : ∀ θ ∈ Icc a b, HasDerivAt E'_ext (E''_ext θ) θ := by
    intro θ hθ
    rw [hE''_eq hθ]
    rcases eq_or_lt_of_le hθ.1 with hEq | hgt_a
    · have hL : HasDerivWithinAt E'_ext (E'' a) (Iic a) a := by
        refine (hasDerivAt_lin_pt a (E' a) (E'' a)).hasDerivWithinAt.congr_of_eventuallyEq
          (eventually_nhdsWithin_of_forall fun t ht ↦ ?_) (by simp [E'_ext, hab.le])
        rcases lt_or_eq_of_le ht with hlt | rfl
        · simp [E'_ext, hlt]
        · simp [E'_ext, hab.le]
      have hR : HasDerivWithinAt E'_ext (E'' a) (Ici a) a := by
        have hsub : HasDerivWithinAt E'_ext (E'' a) (Icc a b) a :=
          (hd2_icc a ⟨le_rfl, hab.le⟩).congr hE'_eq (hE'_eq ⟨le_rfl, hab.le⟩)
        exact hsub.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hab)
      rw [← hEq]
      exact stitch_pt hL hR
    · rcases eq_or_lt_of_le hθ.2 with hEq | hlt_b
      · have hL : HasDerivWithinAt E'_ext (E'' b) (Iic b) b := by
          have hsub : HasDerivWithinAt E'_ext (E'' b) (Icc a b) b :=
            (hd2_icc b ⟨hab.le, le_rfl⟩).congr hE'_eq (hE'_eq ⟨hab.le, le_rfl⟩)
          exact hsub.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hab)
        have hR : HasDerivWithinAt E'_ext (E'' b) (Ici b) b := by
          refine (hasDerivAt_lin_pt b (E' b) (E'' b)).hasDerivWithinAt.congr_of_eventuallyEq
            (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
            (by simp [E'_ext, hna_b])
          rcases eq_or_lt_of_le ht with rfl | hgt
          · simp [E'_ext, hna_b]
          · have hna : ¬ t < a := not_lt.mpr (hab.le.trans hgt.le)
            simp [E'_ext, hna, hgt.not_ge]
        rw [hEq]
        exact stitch_pt hL hR
      · exact (hd2_in θ ⟨hgt_a, hlt_b⟩).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hgt_a hlt_b) fun t ht ↦
            hE'_eq (Ioo_subset_Icc_self ht))
  exact ⟨h1_full θ hθ, h2_full θ hθ⟩

/-- **Closed-Interval `ContDiffOn` Wrapper (First Derivative)**. -/
theorem abs_deriv_ge_min_of_contDiffOn_Icc {E : ℝ → ℝ} {a b θ_s δ : ℝ}
    (hθs : θ_s ∈ Ioo a b) (hδ : 0 < δ)
    (hE : ContDiffOn ℝ 2 E (Icc a b))
    (hzero : derivWithin E (Icc a b) θ_s = 0)
    (hmorse : HasUniformMorseCondition (derivWithin E (Icc a b))
      (iteratedDerivWithin 2 E (Icc a b)) a b δ 2) :
    ∀ θ ∈ Icc a b, min δ |θ - θ_s| ≤ |derivWithin E (Icc a b) θ| := by
  obtain ⟨E_ext, E'_ext, E''_ext, _, hE'_eq, hE''_eq, hderiv, hcont⟩ :=
    c2_taylor_extension (hθs.1.trans hθs.2) hE
  have hzero' : E'_ext θ_s = 0 := by rw [hE'_eq (Ioo_subset_Icc_self hθs), hzero]
  have hmorse' : HasUniformMorseCondition E'_ext E''_ext a b δ 2 := by
    rcases hmorse with hpos | hneg
    · refine Or.inl fun θ hθ hle ↦ ?_
      rw [hE'_eq hθ] at hle
      rw [hE''_eq hθ]
      exact hpos θ hθ hle
    · refine Or.inr fun θ hθ hle ↦ ?_
      rw [hE'_eq hθ] at hle
      rw [hE''_eq hθ]
      exact hneg θ hθ hle
  intro θ hθ
  have hres := abs_deriv_ge_min_of_morse (Ioo_subset_Icc_self hθs) hδ hderiv hcont hzero' hmorse'
    θ hθ
  rwa [hE'_eq hθ] at hres

/-- **Closed-Interval `ContDiffOn` Wrapper (Quadratic Separation)**. -/
theorem abs_sub_ge_half_sq_of_contDiffOn_Icc {E : ℝ → ℝ} {a b θ_s δ : ℝ}
    (hθs : θ_s ∈ Ioo a b) (hδ : 0 < δ)
    (hE : ContDiffOn ℝ 2 E (Icc a b))
    (hzero : derivWithin E (Icc a b) θ_s = 0)
    (hmorse : HasUniformMorseCondition (derivWithin E (Icc a b))
      (iteratedDerivWithin 2 E (Icc a b)) a b δ 2)
    {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Icc a b) (h₂ : θ₂ ∈ Icc a b)
    (hside : (θ_s ≤ θ₁ ∧ θ_s ≤ θ₂) ∨ (θ₁ ≤ θ_s ∧ θ₂ ≤ θ_s))
    (hgap : |θ₁ - θ₂| ≤ δ) :
    (1 / 2 : ℝ) * |θ₂ - θ₁| ^ 2 ≤ |E θ₂ - E θ₁| := by
  obtain ⟨E_ext, E'_ext, E''_ext, hE_eq, hE'_eq, hE''_eq, hderiv, hcont⟩ :=
    c2_taylor_extension (hθs.1.trans hθs.2) hE
  have hzero' : E'_ext θ_s = 0 := by rw [hE'_eq (Ioo_subset_Icc_self hθs), hzero]
  have hmorse' : HasUniformMorseCondition E'_ext E''_ext a b δ 2 := by
    rcases hmorse with hpos | hneg
    · refine Or.inl fun θ hθ hle ↦ ?_
      rw [hE'_eq hθ] at hle
      rw [hE''_eq hθ]
      exact hpos θ hθ hle
    · refine Or.inr fun θ hθ hle ↦ ?_
      rw [hE'_eq hθ] at hle
      rw [hE''_eq hθ]
      exact hneg θ hθ hle
  have hres := abs_sub_ge_half_sq_of_morse (Ioo_subset_Icc_self hθs) hδ hderiv hcont hzero' hmorse'
    h₁ h₂ hside hgap
  rwa [hE_eq h₂, hE_eq h₁] at hres

/-- **Sublevel Lebesgue Measure Bound for 1D Morse Functions**.
Under `HasUniformMorseCondition E' E'' a b δ 2` and `E' θ_s = 0` with `θ_s ∈ [a, b]`, for any
`E₀ : ℝ` and `0 ≤ r` with `4 * r ≤ δ ^ 2`, the sublevel set `{θ ∈ Icc a b | |E θ - E₀| ≤ r}`
has Lebesgue measure at most `ENNReal.ofReal (4 * Real.sqrt r)`. -/
theorem volume_preimage_Icc_le_of_morse {E E' E'' : ℝ → ℝ} {a b θ_s δ E₀ r : ℝ}
    (hθs : θ_s ∈ Icc a b) (hδ : 0 < δ) (hr : 0 ≤ r) (hrδ : 4 * r ≤ δ ^ 2)
    (hderiv : ∀ θ ∈ Icc a b, HasDerivAt E (E' θ) θ ∧ HasDerivAt E' (E'' θ) θ)
    (hcont : ContinuousOn E'' (Icc a b))
    (hzero : E' θ_s = 0)
    (hmorse : HasUniformMorseCondition E' E'' a b δ 2) :
    volume {θ ∈ Icc a b | |E θ - E₀| ≤ r} ≤ ENNReal.ofReal (4 * Real.sqrt r) := by
  let S_R : Set ℝ := {θ ∈ Icc a b | θ_s ≤ θ ∧ |E θ - E₀| ≤ r}
  let S_L : Set ℝ := {θ ∈ Icc a b | θ ≤ θ_s ∧ |E θ - E₀| ≤ r}
  have hsub : {θ ∈ Icc a b | |E θ - E₀| ≤ r} ⊆ S_R ∪ S_L := by
    intro θ hθ
    rcases le_total θ_s θ with hle | hle
    · exact Or.inl ⟨hθ.1, hle, hθ.2⟩
    · exact Or.inr ⟨hθ.1, hle, hθ.2⟩
  have hvol_diam : ∀ (S : Set ℝ),
      (∀ x ∈ S, ∀ y ∈ S, |x - y| ≤ 2 * Real.sqrt r) →
      volume S ≤ ENNReal.ofReal (2 * Real.sqrt r) := by
    intro S hdiam
    rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    · have hbddA : BddAbove S := ⟨x₀ + 2 * Real.sqrt r, fun x hx ↦ by
        have := (abs_sub_le_iff.mp (hdiam x hx x₀ hx₀)).1; linarith⟩
      have hbddB : BddBelow S := ⟨x₀ - 2 * Real.sqrt r, fun x hx ↦ by
        have := (abs_sub_le_iff.mp (hdiam x hx x₀ hx₀)).2; linarith⟩
      have hS_sub : S ⊆ Icc (sInf S) (sSup S) :=
        fun x hx ↦ ⟨csInf_le hbddB hx, le_csSup hbddA hx⟩
      have hspan : sSup S - sInf S ≤ 2 * Real.sqrt r := by
        by_contra! hlt
        set ε := (sSup S - sInf S - 2 * Real.sqrt r) / 3
        have hε : 0 < ε := by dsimp [ε]; linarith
        obtain ⟨y, hyS, hy⟩ := exists_lt_of_lt_csSup ⟨x₀, hx₀⟩ (sub_lt_self (sSup S) hε)
        obtain ⟨x, hxS, hx⟩ := exists_lt_of_csInf_lt ⟨x₀, hx₀⟩ (lt_add_of_pos_right (sInf S) hε)
        have hxy := (abs_sub_le_iff.mp (hdiam y hyS x hxS)).1
        dsimp [ε] at hy hx
        linarith
      calc
        volume S ≤ volume (Icc (sInf S) (sSup S)) := measure_mono hS_sub
        _ = ENNReal.ofReal (sSup S - sInf S) := Real.volume_Icc
        _ ≤ ENNReal.ofReal (2 * Real.sqrt r) := ENNReal.ofReal_le_ofReal hspan
  have hSR_vol : volume S_R ≤ ENNReal.ofReal (2 * Real.sqrt r) := by
    refine hvol_diam S_R fun x hx y hy ↦ ?_
    rw [abs_sub_comm]
    exact abs_sub_le_two_sqrt_of_morse_sublevel hθs hδ hr hrδ hderiv hcont hzero hmorse
      hx.1 hy.1 (Or.inl ⟨hx.2.1, hy.2.1⟩) hx.2.2 hy.2.2
  have hSL_vol : volume S_L ≤ ENNReal.ofReal (2 * Real.sqrt r) := by
    refine hvol_diam S_L fun x hx y hy ↦ ?_
    rw [abs_sub_comm]
    exact abs_sub_le_two_sqrt_of_morse_sublevel hθs hδ hr hrδ hderiv hcont hzero hmorse
      hx.1 hy.1 (Or.inr ⟨hx.2.1, hy.2.1⟩) hx.2.2 hy.2.2
  calc
    volume {θ ∈ Icc a b | |E θ - E₀| ≤ r}
      ≤ volume (S_R ∪ S_L) := measure_mono hsub
    _ ≤ volume S_R + volume S_L := measure_union_le S_R S_L
    _ ≤ ENNReal.ofReal (2 * Real.sqrt r) + ENNReal.ofReal (2 * Real.sqrt r) :=
        add_le_add hSR_vol hSL_vol
    _ = ENNReal.ofReal (2 * Real.sqrt r + 2 * Real.sqrt r) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ = ENNReal.ofReal (4 * Real.sqrt r) := by ring_nf

/-! ### 3. Concrete Quadratic Witness -/

/-- Concrete algebraic witness verifying `abs_sub_ge_half_sq_of_morse` on `E θ = θ ^ 2`. -/
theorem morse_sq_witness :
    HasUniformMorseCondition (fun θ ↦ 2 * θ) (fun _ ↦ 2) (-2) 2 1 2 ∧
      (∀ θ ∈ Icc (-2 : ℝ) 2, min 1 |θ - 0| ≤ |2 * θ|) ∧
      (∀ θ₁ ∈ Icc (-2 : ℝ) 2, ∀ θ₂ ∈ Icc (-2 : ℝ) 2,
        ((0 ≤ θ₁ ∧ 0 ≤ θ₂) ∨ (θ₁ ≤ 0 ∧ θ₂ ≤ 0)) →
        |θ₁ - θ₂| ≤ 1 →
        (1 / 2 : ℝ) * |θ₂ - θ₁| ^ 2 ≤ |θ₂ ^ 2 - θ₁ ^ 2|) := by
  have hm : HasUniformMorseCondition (fun θ ↦ 2 * θ) (fun _ ↦ 2) (-2) 2 1 2 :=
    Or.inl (fun _ _ _ ↦ le_rfl)
  have hd : ∀ θ ∈ Icc (-2 : ℝ) 2, HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * θ) θ ∧
      HasDerivAt (fun x : ℝ ↦ 2 * x) 2 θ := by
    intro θ _
    refine ⟨?_, ?_⟩
    · simpa using hasDerivAt_pow 2 θ
    · simpa using (hasDerivAt_id θ).const_mul 2
  refine ⟨hm, abs_deriv_ge_min_of_morse (by norm_num) zero_lt_one hd continuousOn_const
    (by norm_num) hm, fun θ₁ h₁ θ₂ h₂ hside hgap ↦
    abs_sub_ge_half_sq_of_morse (by norm_num) zero_lt_one hd continuousOn_const
      (by norm_num) hm h₁ h₂ hside hgap⟩

end Analysis.Morse

end
end
