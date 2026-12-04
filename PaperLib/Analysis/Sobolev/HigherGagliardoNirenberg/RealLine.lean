/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.HigherGagliardoNirenberg.Covering
public import PaperLib.Analysis.Sobolev.OneDimensionalExtension.LocalSpace

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# One-Dimensional Higher-Order Gagliardo--Nirenberg Inequality on ℝ

This module formalizes Subsection 2 ("Full One-Dimensional Gagliardo--Nirenberg Inequality on ℝ") on
top of the
covering and
balanced-exponent machinery in `PaperLib.Analysis.Sobolev.HigherGagliardoNirenberg.Covering`:

1. **Full one-dimensional Gagliardo--Nirenberg inequality on `ℝ`**:
* `HigherGagliardoNirenberg.gagliardoNirenberg_realLine` (for `u ∈ W^{m,1}_{loc}(ℝ)` with `u ∈
   L^q(ℝ)` and
`u^{(m)} ∈ L^r(ℝ)`), combining `HigherGagliardoNirenberg.exists_balanced_realLine_bound` (`θ = j /
     m`),
     the `L^∞` endpoint estimate (`θ_max = (j + 1/q) / (m - 1/r + 1/q)`), polynomial rigidity
(`HigherGagliardoNirenberg.eq_zero_of_contDiff_weakDeriv_top_ae_zero`), and `L^{p₀}`–`L^∞` Hölder
     interpolation (`HigherGagliardoNirenberg.realLineLpNorm_le_of_lt_top_of_top`).
* `HigherGagliardoNirenberg.gagliardoNirenberg_realLine_wkp` (specialization to `u : Wkp volume ⊤ r
   m`).
2. **Active positive and sharpness witnesses**:
   * Gaussian witness `x ↦ Real.exp (-x ^ 2)` in `Wkp volume ⊤ 2 2` satisfying the inequality
     with strictly positive norms (`HigherGagliardoNirenberg.exists_wkp_gaussian_realLine`,
     `HigherGagliardoNirenberg.exists_gaussian_gagliardoNirenberg_witness`).
* Sharpness of the scaling identity
   (`HigherGagliardoNirenberg.not_gagliardoNirenberg_realLine_of_ne_scaling`),
sharpness of `j / m ≤ θ` (`HigherGagliardoNirenberg.not_gagliardoNirenberg_realLine_lt_ratio`), and
necessity of `u ∈ L^q(ℝ)`
     (`HigherGagliardoNirenberg.not_gagliardoNirenberg_realLine_without_memLp`).

## Main declarations

* `HigherGagliardoNirenberg.gagliardoNirenberg_realLine`,
  `HigherGagliardoNirenberg.gagliardoNirenberg_realLine_wkp`
* `HigherGagliardoNirenberg.exists_wkp_gaussian_realLine`,
  `HigherGagliardoNirenberg.exists_gaussian_gagliardoNirenberg_witness`,
  `HigherGagliardoNirenberg.not_gagliardoNirenberg_realLine_of_ne_scaling`,
  `HigherGagliardoNirenberg.not_gagliardoNirenberg_realLine_lt_ratio`,
  `HigherGagliardoNirenberg.not_gagliardoNirenberg_realLine_without_memLp`
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open TopologicalSpace intervalIntegral OneDimensionalSobolev TauCeti
open scoped ContDiff ENNReal Interval Topology

namespace HigherGagliardoNirenberg

/-! ### Section 1: `L^∞` endpoint and full whole-line Gagliardo--Nirenberg inequality -/

section MainTheorem

private lemma abs_le_intervalLpNorm_top_of_continuous {a b x : ℝ} (hx : x ∈ Ioo a b)
    {f : ℝ → ℝ} (hf : Continuous f) :
    |f x| ≤ intervalLpNorm ⊤ a b f := by
  by_contra hlt; rw [not_le] at hlt
  have hmem : MemLp f ⊤ (volume.restrict (Ioo a b)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact hf.continuousOn isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self ⊤
  have hae : ∀ᵐ y ∂volume.restrict (Ioo a b), |f y| ≤ intervalLpNorm ⊤ a b f := by
    simpa only [intervalLpNorm_def, MeasureTheory.toReal_eLpNorm, Real.norm_eq_abs] using
      ae_le_lpNorm_exponent_top hmem
  let U : Set ℝ := Ioo a b ∩ {y : ℝ | intervalLpNorm ⊤ a b f < |f y|}
  have hU_pos : volume U ≠ 0 :=
    (isOpen_Ioo.inter (isOpen_lt continuous_const hf.abs)).measure_ne_zero volume ⟨x, ⟨hx, hlt⟩⟩
  have hU_zero : volume U = 0 := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo, inter_comm] at hae
    refine measure_mono_null (fun y hy ↦ ?_) hae
    simp only [U, mem_inter_iff, mem_ofPred_eq, not_le] at hy ⊢
    exact hy
  exact hU_pos hU_zero

private lemma stepTwo_linfty_bound
    {q r : ℝ≥0∞} (hq_lo : 1 ≤ q) (hq_hi : q ≠ ⊤) (hr_lo : 1 ≤ r) (hr_hi : r ≠ ⊤)
    {m j : ℕ} (hjm : j < m) :
    ∃ (θ_max C_inf : ℝ), 0 < θ_max ∧ θ_max ≤ 1 ∧ 0 < C_inf ∧
      θ_max = ((j : ℝ) + 1 / q.toReal) / ((m : ℝ) - 1 / r.toReal + 1 / q.toReal) ∧
      ∀ {g um : ℝ → ℝ}, ContDiff ℝ (m - 1 : ℕ) g →
        HasWeakLineDerivOn volume ⊤ (iteratedDeriv (m - 1) g) um 1 →
        MemLp g q volume → MemLp um r volume →
        0 < realLineLpNorm q g → 0 < realLineLpNorm r um →
        MemLp (iteratedDeriv j g) ⊤ volume ∧
        realLineLpNorm ⊤ (iteratedDeriv j g) ≤
          C_inf * realLineLpNorm r um ^ θ_max * realLineLpNorm q g ^ (1 - θ_max) := by
  have hm : 1 ≤ m := Nat.one_le_of_lt hjm
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq_lo).ne' hq_hi
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hr_lo).ne' hr_hi
  have h1r_le : 1 / r.toReal ≤ 1 :=
    div_le_one_of_le₀ (by simpa using ENNReal.toReal_mono hr_hi hr_lo) hr_pos.le
  have hm_sub_jr : 0 ≤ (m : ℝ) - j - 1 / r.toReal := by
    have hjm' : (j : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : j + 1 ≤ m)
    linarith
  have hnum_pos : 0 < (j : ℝ) + 1 / q.toReal := by positivity
  have hden_pos : 0 < (m : ℝ) - 1 / r.toReal + 1 / q.toReal := by linarith
  let θ_max : ℝ := ((j : ℝ) + 1 / q.toReal) / ((m : ℝ) - 1 / r.toReal + 1 / q.toReal)
  obtain ⟨C_top, hC_top, hInt⟩ :=
    exists_interval_interpolation_const_of_contDiff hq_lo hq_hi hm hjm
  refine ⟨θ_max, 2 * C_top, div_pos hnum_pos hden_pos, (div_le_one hden_pos).mpr (by linarith),
    by positivity, rfl, fun {g um} hgCD hweak hg_mem hum_mem hg_pos hum_pos ↦ ?_⟩
  have hcont_j : Continuous (iteratedDeriv j g) :=
    hgCD.continuous_iteratedDeriv j (by exact_mod_cast (by omega : j ≤ m - 1))
  let A : ℝ := realLineLpNorm r um; let B : ℝ := realLineLpNorm q g
  have hpt_h : ∀ x h : ℝ, 0 < h → |iteratedDeriv j g x| ≤
      C_top * (h ^ ((m : ℝ) - j - 1 / r.toReal) * A + h ^ (-(j : ℝ) - 1 / q.toReal) * B) :=
    fun x h hh ↦ by
      have hI := (hInt (p := ⊤) (r := r) (by linarith : x - h / 2 < x + h / 2) le_top hr_lo hgCD
        (hweak.mono le_top) (hum_mem.restrict _)).2
      rw [show (x + h / 2) - (x - h / 2) = h by ring,
        show (1 : ℝ) / (⊤ : ℝ≥0∞).toReal = 0 by simp] at hI
      have hsub1 : (m : ℝ) - j + (0 - 1 / r.toReal) = (m : ℝ) - j - 1 / r.toReal := by ring
      have hsub2 : -(j : ℝ) + (0 - 1 / q.toReal) = -(j : ℝ) - 1 / q.toReal := by ring
      rw [hsub1, hsub2] at hI
      have hbound :
          h ^ ((m : ℝ) - j - 1 / r.toReal) * intervalLpNorm r (x - h / 2) (x + h / 2) um +
            h ^ (-(j : ℝ) - 1 / q.toReal) * intervalLpNorm q (x - h / 2) (x + h / 2) g ≤
          h ^ ((m : ℝ) - j - 1 / r.toReal) * A + h ^ (-(j : ℝ) - 1 / q.toReal) * B := by
        gcongr
        · exact intervalLpNorm_le_realLineLpNorm _ _ hum_mem
        · exact intervalLpNorm_le_realLineLpNorm _ _ hg_mem
      exact (abs_le_intervalLpNorm_top_of_continuous ⟨by linarith, by linarith⟩ hcont_j).trans
        (hI.trans (mul_le_mul_of_nonneg_left hbound hC_top.le))
  have hpt_bound : ∀ x : ℝ, |iteratedDeriv j g x| ≤ 2 * C_top * A ^ θ_max * B ^ (1 - θ_max) := by
    rcases eq_or_lt_of_le hm_sub_jr with heq0 | _
    · have hθ1 : θ_max = 1 := by
        dsimp [θ_max]; rw [div_eq_one_iff_eq hden_pos.ne']; linarith
      rw [hθ1, sub_self, Real.rpow_one, Real.rpow_zero, mul_one]
      intro x; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let E2 : ℝ := (j : ℝ) + 1 / q.toReal; have hE2 : 0 < E2 := by positivity
      let h : ℝ := max 1 ((C_top * B / ε) ^ (1 / E2))
      have hh_pos : 0 < h := lt_of_lt_of_le one_pos (le_max_left _ _)
      have hpow_ge : C_top * B / ε ≤ h ^ E2 := by
        have hle : (C_top * B / ε) ^ (1 / E2) ≤ h := le_max_right _ _
        have h1 := Real.rpow_le_rpow (by positivity) hle hE2.le
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hE2.ne', Real.rpow_one] at h1
      have hinv_le : h ^ (-E2) ≤ ε / (C_top * B) := by
        rw [Real.rpow_neg hh_pos.le]
        have := (inv_le_inv₀ (Real.rpow_pos_of_pos hh_pos _) (by positivity)).mpr hpow_ge
        rwa [inv_div] at this
      have hterm2 : C_top * (h ^ (-(j : ℝ) - 1 / q.toReal) * B) ≤ ε := by
        rw [show -(j : ℝ) - 1 / q.toReal = -E2 by dsimp [E2]; ring]
        calc C_top * (h ^ (-E2) * B) = (C_top * B) * h ^ (-E2) := by ring
          _ ≤ (C_top * B) * (ε / (C_top * B)) :=
              mul_le_mul_of_nonneg_left hinv_le (mul_nonneg hC_top.le hg_pos.le)
          _ = ε := mul_div_cancel₀ _ (mul_pos hC_top hg_pos).ne'
      have hx := hpt_h x h hh_pos; rw [← heq0, Real.rpow_zero, one_mul, mul_add] at hx
      linarith [mul_nonneg hC_top.le hum_pos.le]
    · let h : ℝ := (B / A) ^ (1 / ((m : ℝ) - 1 / r.toReal + 1 / q.toReal))
      have hh_pos : 0 < h := Real.rpow_pos_of_pos (div_pos hg_pos hum_pos) _
      have h1 : h ^ ((m : ℝ) - j - 1 / r.toReal) * A = A ^ θ_max * B ^ (1 - θ_max) := by
        have h1θ : 1 - θ_max = ((m : ℝ) - j - 1 / r.toReal) /
            ((m : ℝ) - 1 / r.toReal + 1 / q.toReal) := by
          dsimp [θ_max]
          rw [eq_div_iff hden_pos.ne', sub_mul, div_mul_cancel₀ _ hden_pos.ne']
          ring
        dsimp [h]
        rw [← Real.rpow_mul (div_pos hg_pos hum_pos).le, one_div_mul_eq_div, ← h1θ,
          Real.div_rpow hg_pos.le hum_pos.le, div_mul_eq_mul_div, mul_comm _ A,
          ← div_mul_eq_mul_div, ← Real.rpow_one A, ← Real.rpow_sub hum_pos (1 : ℝ) (1 - θ_max),
          Real.rpow_one, sub_sub_cancel]
      have h2 : h ^ (-(j : ℝ) - 1 / q.toReal) * B = A ^ θ_max * B ^ (1 - θ_max) := by
        dsimp [h]
        rw [← Real.rpow_mul (div_pos hg_pos hum_pos).le,
          show (1 / ((m : ℝ) - 1 / r.toReal + 1 / q.toReal)) * (-(j : ℝ) - 1 / q.toReal) =
            -θ_max by dsimp [θ_max]; ring,
          Real.div_rpow hg_pos.le hum_pos.le, Real.rpow_neg hg_pos.le,
          Real.rpow_neg hum_pos.le, inv_div_inv, div_mul_eq_mul_div,
          mul_div_assoc, ← Real.rpow_one B, ← Real.rpow_sub hg_pos 1 θ_max, Real.rpow_one]
      intro x
      calc |iteratedDeriv j g x|
          ≤ C_top * (h ^ ((m : ℝ) - j - 1 / r.toReal) * A +
              h ^ (-(j : ℝ) - 1 / q.toReal) * B) := hpt_h x h hh_pos
        _ = 2 * C_top * A ^ θ_max * B ^ (1 - θ_max) := by rw [h1, h2]; ring
  exact ⟨memLp_top_of_bound hcont_j.aestronglyMeasurable
      (2 * C_top * A ^ θ_max * B ^ (1 - θ_max))
      (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hpt_bound x),
    realLineLpNorm_le_of_ae_bound_top (by positivity) (Eventually.of_forall hpt_bound)⟩

/-- **Full One-Dimensional Gagliardo--Nirenberg Inequality on `ℝ`.**
Let `1 ≤ p, q, r < ∞`, `j < m` (`j, m : ℕ`), `j / m ≤ θ < 1`, and
`1 / p.toReal = j + θ * (1 / r.toReal - m) + (1 - θ) / q.toReal`. Then there exists `C > 0`
(depending only on `q, r, m, j, θ`) such that every `u ∈ W^{m,1}_{loc}(ℝ)` with `u ∈ L^q(ℝ)`
and `u^{(m)} ∈ L^r(ℝ)` satisfies `u^{(j)} ∈ L^p(ℝ)` and
`‖u^{(j)}‖_{L^p(ℝ)} ≤ C * ‖u^{(m)}‖_{L^r(ℝ)} ^ θ * ‖u‖_{L^q(ℝ)} ^ (1 - θ)`. -/
theorem gagliardoNirenberg_realLine
    {p q r : ℝ≥0∞} (hp_lo : 1 ≤ p) (hp_hi : p ≠ ⊤)
    (hq_lo : 1 ≤ q) (hq_hi : q ≠ ⊤) (hr_lo : 1 ≤ r) (hr_hi : r ≠ ⊤)
    {j m : ℕ} (hjm : j < m) {θ : ℝ} (hθ_lo : (j : ℝ) / m ≤ θ) (hθ_hi : θ < 1)
    (hscale : 1 / p.toReal = (j : ℝ) + θ * (1 / r.toReal - m) + (1 - θ) / q.toReal) :
    ∃ C > 0, ∀ (u : ℝ → ℝ),
      MemWkpLoc m 1 u → MemLp u q volume → MemLp (weakDerivLoc m 1 m u) r volume →
      MemLp (weakDerivLoc m 1 j u) p volume ∧
      realLineLpNorm p (weakDerivLoc m 1 j u) ≤
        C * realLineLpNorm r (weakDerivLoc m 1 m u) ^ θ * realLineLpNorm q u ^ (1 - θ) := by
  have hm : 1 ≤ m := Nat.one_le_of_lt hjm
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp_lo).ne' hp_hi
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq_lo).ne'
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr_lo).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_hi
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_hi
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_hi
  obtain ⟨p₀, C₀, hp₀_lo, hp₀_hi, hC₀_pos, hp₀_def, hstep1⟩ :=
    exists_balanced_realLine_bound hq_lo hq_hi hr_lo hr_hi hjm
  obtain ⟨θ_max, C_inf, _, _, hC_inf_pos, hθ_max_def, hstep2⟩ :=
    stepTwo_linfty_bound hq_lo hq_hi hr_lo hr_hi hjm
  let θ₀ : ℝ := (j : ℝ) / m
  let D : ℝ := (m : ℝ) - 1 / r.toReal + 1 / q.toReal
  have hD_pos : 0 < D := by
    have h1r : 1 / r.toReal ≤ 1 :=
      div_le_one_of_le₀ (by simpa using ENNReal.toReal_mono hr_hi hr_lo) hr_pos.le
    have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp [D]; linarith [one_div_pos.mpr hq_pos]
  have hθ_max_D : θ_max = ((j : ℝ) + 1 / q.toReal) / D := hθ_max_def
  have hθ_sub_pos : 0 < θ_max - θ₀ := by
    have hdiff : θ_max - θ₀ = (1 / p₀.toReal) / D := by
      rw [hθ_max_D, hp₀_def]
      have hstep : ((j : ℝ) + 1 / q.toReal) / D - θ₀ =
          (((j : ℝ) + 1 / q.toReal) - θ₀ * D) / D := by
        field_simp [hD_pos.ne']
      rw [hstep]
      congr 1
      dsimp [D, θ₀]
      field_simp [hm_ne, hr_pos.ne', hq_pos.ne']
      ring
    have hp₀_pos : 0 < p₀.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp₀_lo).ne' hp₀_hi
    rw [hdiff]; exact div_pos (one_div_pos.mpr hp₀_pos) hD_pos
  have hinv_id : ∀ t : ℝ, (j : ℝ) + t * (1 / r.toReal - m) + (1 - t) / q.toReal =
      D * (θ_max - t) := fun t ↦ by
    rw [hθ_max_D, mul_sub D, mul_div_cancel₀ _ hD_pos.ne']
    dsimp [D]; ring
  have hinv_p_id : 1 / p.toReal = D * (θ_max - θ) := hscale.trans (hinv_id θ)
  have hinv_p₀_id : 1 / p₀.toReal = D * (θ_max - θ₀) := by
    have hp₀_scale : 1 / p₀.toReal = (j : ℝ) + θ₀ * (1 / r.toReal - m) + (1 - θ₀) / q.toReal := by
      rw [hp₀_def]; dsimp [θ₀]; field_simp [hm_ne]; ring
    exact hp₀_scale.trans (hinv_id θ₀)
  let α : ℝ := p₀.toReal / p.toReal
  have hp₀_pos : 0 < p₀.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp₀_lo).ne' hp₀_hi
  have hα_eq : α = (θ_max - θ) / (θ_max - θ₀) := by
    have h1 : α = (1 / p.toReal) / (1 / p₀.toReal) := by
      dsimp [α]; field_simp [hp_pos.ne', hp₀_pos.ne']
    rw [h1, hinv_p_id, hinv_p₀_id, mul_div_mul_left _ _ hD_pos.ne']
  have hα_pos : 0 < α := div_pos hp₀_pos hp_pos
  have hα_le : α ≤ 1 := by rw [hα_eq, div_le_one hθ_sub_pos]; linarith [hθ_lo]
  have hp₀p : p₀ ≤ p := by
    rw [← ENNReal.ofReal_toReal hp₀_hi, ← ENNReal.ofReal_toReal hp_hi]
    exact ENNReal.ofReal_le_ofReal ((div_le_one hp_pos).mp hα_le)
  have hθ_comb : α * θ₀ + (1 - α) * θ_max = θ := by
    rw [hα_eq]; field_simp [hθ_sub_pos.ne']; ring
  have h1θ_comb : α * (1 - θ₀) + (1 - α) * (1 - θ_max) = 1 - θ := by linarith
  let C : ℝ := C₀ ^ α * C_inf ^ (1 - α)
  have hC_pos : 0 < C :=
    mul_pos (Real.rpow_pos_of_pos hC₀_pos _) (Real.rpow_pos_of_pos hC_inf_pos _)
  refine ⟨C, hC_pos, fun u hu_loc hu_mem hum_mem ↦ ?_⟩
  obtain ⟨g, hgCD, hgu, hgIter, hgTop⟩ :=
    exists_contDiff_representative_of_memWkpLoc hm hu_loc
  have hg_mem : MemLp g q volume := hu_mem.ae_eq hgu.symm
  have hgj_ae : iteratedDeriv j g =ᵐ[volume] weakDerivLoc m 1 j u := hgIter j hjm
  have hg_norm_eq : realLineLpNorm q g = realLineLpNorm q u := realLineLpNorm_congr_ae hgu
  have hum_nn : 0 ≤ realLineLpNorm r (weakDerivLoc m 1 m u) := realLineLpNorm_nonneg _ _
  have hu_nn : 0 ≤ realLineLpNorm q u := realLineLpNorm_nonneg _ _
  by_cases hzero : realLineLpNorm q u = 0 ∨ realLineLpNorm r (weakDerivLoc m 1 m u) = 0
  · have hg0 : g = 0 := by
      rcases hzero with hq_zero | hr_zero
      · have he0 : eLpNorm g q volume = 0 := by
          rwa [← hg_norm_eq, realLineLpNorm_def, ENNReal.toReal_eq_zero_iff,
            or_iff_left hg_mem.eLpNorm_ne_top] at hq_zero
        exact (Continuous.ae_eq_iff_eq volume hgCD.continuous continuous_zero).mp
          ((eLpNorm_eq_zero_iff hq0).mp he0)
      · have he0 : eLpNorm (weakDerivLoc m 1 m u) r volume = 0 := by
          rwa [realLineLpNorm_def, ENNReal.toReal_eq_zero_iff,
            or_iff_left hum_mem.eLpNorm_ne_top] at hr_zero
        exact eq_zero_of_contDiff_weakDeriv_top_ae_zero hq_lo hq_hi hgCD hgTop hg_mem
          ((eLpNorm_eq_zero_iff hr0).mp he0)
    have hgj0 : iteratedDeriv j g = 0 := by rw [hg0]; ext x; simp
    have huj0 : weakDerivLoc m 1 j u =ᵐ[volume] 0 := hgj_ae.symm.trans (EventuallyEq.of_eq hgj0)
    refine ⟨MemLp.zero.ae_eq huj0.symm, ?_⟩
    rw [realLineLpNorm_congr_ae huj0, realLineLpNorm_zero]
    exact mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg hum_nn _))
      (Real.rpow_nonneg hu_nn _)
  · push Not at hzero
    have hg_pos : 0 < realLineLpNorm q g := hg_norm_eq ▸ lt_of_le_of_ne hu_nn (Ne.symm hzero.1)
    have hum_pos : 0 < realLineLpNorm r (weakDerivLoc m 1 m u) :=
      lt_of_le_of_ne hum_nn (Ne.symm hzero.2)
    obtain ⟨hmem_p₀, hbound_p₀⟩ := hstep1 hgCD hgTop hg_mem hum_mem hg_pos hum_pos
    obtain ⟨hmem_top, hbound_top⟩ := hstep2 hgCD hgTop hg_mem hum_mem hg_pos hum_pos
    obtain ⟨hmem_p, hbound_p⟩ :=
      realLineLpNorm_le_of_lt_top_of_top hp₀_lo hp₀p hp_hi hmem_p₀ hmem_top
    have hbound_g : realLineLpNorm p (iteratedDeriv j g) ≤
        C * realLineLpNorm r (weakDerivLoc m 1 m u) ^ θ * realLineLpNorm q g ^ (1 - θ) := by
      have hmul := mul_le_mul
        (Real.rpow_le_rpow (realLineLpNorm_nonneg _ _) hbound_p₀ hα_pos.le)
        (Real.rpow_le_rpow (realLineLpNorm_nonneg _ _) hbound_top (sub_nonneg.mpr hα_le))
        (Real.rpow_nonneg (realLineLpNorm_nonneg _ _) _) (Real.rpow_nonneg (by positivity) _)
      refine hbound_p.trans (hmul.trans_eq ?_)
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hg_pos.le _),
        Real.mul_rpow hC₀_pos.le (Real.rpow_nonneg hum_pos.le _),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hg_pos.le _),
        Real.mul_rpow hC_inf_pos.le (Real.rpow_nonneg hum_pos.le _),
        ← Real.rpow_mul hum_pos.le, ← Real.rpow_mul hg_pos.le,
        ← Real.rpow_mul hum_pos.le, ← Real.rpow_mul hg_pos.le]
      have hA_comb : realLineLpNorm r (weakDerivLoc m 1 m u) ^ (θ₀ * α) *
          realLineLpNorm r (weakDerivLoc m 1 m u) ^ (θ_max * (1 - α)) =
          realLineLpNorm r (weakDerivLoc m 1 m u) ^ θ := by
        rw [← Real.rpow_add hum_pos, mul_comm θ₀ α, mul_comm θ_max (1 - α), hθ_comb]
      have hB_comb : realLineLpNorm q g ^ ((1 - θ₀) * α) *
          realLineLpNorm q g ^ ((1 - θ_max) * (1 - α)) =
          realLineLpNorm q g ^ (1 - θ) := by
        rw [← Real.rpow_add hg_pos, mul_comm (1 - θ₀) α, mul_comm (1 - θ_max) (1 - α), h1θ_comb]
      calc _ = (C₀ ^ α * C_inf ^ (1 - α)) *
              (realLineLpNorm r (weakDerivLoc m 1 m u) ^ (θ₀ * α) *
                realLineLpNorm r (weakDerivLoc m 1 m u) ^ (θ_max * (1 - α))) *
              (realLineLpNorm q g ^ ((1 - θ₀) * α) *
                realLineLpNorm q g ^ ((1 - θ_max) * (1 - α))) := by ring
        _ = C * realLineLpNorm r (weakDerivLoc m 1 m u) ^ θ *
              realLineLpNorm q g ^ (1 - θ) := by rw [hA_comb, hB_comb]
    refine ⟨hmem_p.ae_eq hgj_ae, ?_⟩
    rw [← realLineLpNorm_congr_ae hgj_ae, ← hg_norm_eq]
    exact hbound_g

private lemma weakDerivLoc_one_ae_eq_partialIter_wkp_top
    {r : ℝ≥0∞} [Fact (1 ≤ r)] {m : ℕ} (u : Wkp volume ⊤ r m) {k : ℕ} (hk : k ≤ m) :
    weakDerivLoc m 1 k (Wkp.value m u) =ᵐ[volume] partialIter m k hk u := by
  let symmIoo : ℕ → Set ℝ := fun n ↦ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1)
  have hU : (⋃ n, symmIoo n) = univ := eq_univ_of_forall fun x ↦ mem_iUnion.mpr
    ⟨Nat.floor |x|, ⟨by linarith [neg_abs_le x, Nat.lt_floor_add_one |x|],
      by linarith [le_abs_self x, Nat.lt_floor_add_one |x|]⟩⟩
  have hae : ∀ n : ℕ, weakDerivLoc m 1 k (Wkp.value m u) =ᵐ[volume.restrict (symmIoo n)]
      partialIter m k hk u := fun n ↦ by
    have hlt : -((n : ℝ) + 1) < (n : ℝ) + 1 := by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    let w := Wkp.restrictL (le_top : (⟨symmIoo n, isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) m u
    obtain ⟨v, hv⟩ := exists_ofExponentLE_interval (Fact.out : 1 ≤ r) m w
    have hv0 : (Wkp.value m v : ℝ → ℝ) =ᵐ[volume.restrict (symmIoo n)] Wkp.value m u := by
      have h0 := hv 0 (Nat.zero_le m)
      rw [partialIter_zero, partialIter_zero] at h0
      exact h0.trans (Wkp.value_restrictL_ae le_top m u)
    have hu_loc : MemWkpLoc m 1 (Wkp.value m u) :=
      (memWkpLoc_of_wkp_top u).mono_exponent Fact.out
    exact (weakDerivLoc_ae_eq_partialIter hu_loc hk hlt v hv0).trans
      ((hv k hk).trans (partialIter_restrictL_ae le_top m k hk u))
  have hres := (ae_restrict_iUnion_iff (μ := volume) symmIoo fun x ↦
    weakDerivLoc m 1 k (Wkp.value m u) x = (partialIter m k hk u : ℝ → ℝ) x).mpr hae
  rwa [hU, Measure.restrict_univ] at hres

/-- **Global `Wkp` specialization of the 1D Gagliardo--Nirenberg Inequality on `ℝ`.**
For `1 ≤ p, q, r < ∞`, `j < m`, `j / m ≤ θ < 1`, and
`1 / p.toReal = j + θ * (1 / r.toReal - m) + (1 - θ) / q.toReal`, there exists `C > 0`
(depending only on `q, r, m, j, θ`) such that every `u : Wkp volume ⊤ r m` with
`Wkp.value m u ∈ L^q(ℝ)` satisfies `partialIter m j _ u ∈ L^p(ℝ)` and
`‖u^{(j)}‖_{L^p(ℝ)} ≤ C * ‖u^{(m)}‖_{L^r(ℝ)} ^ θ * ‖u‖_{L^q(ℝ)} ^ (1 - θ)`. -/
theorem gagliardoNirenberg_realLine_wkp
    {p q r : ℝ≥0∞} (hp_lo : 1 ≤ p) (hp_hi : p ≠ ⊤)
    (hq_lo : 1 ≤ q) (hq_hi : q ≠ ⊤) [Fact (1 ≤ r)] (hr_hi : r ≠ ⊤)
    {j m : ℕ} (hjm : j < m) {θ : ℝ} (hθ_lo : (j : ℝ) / m ≤ θ) (hθ_hi : θ < 1)
    (hscale : 1 / p.toReal = (j : ℝ) + θ * (1 / r.toReal - m) + (1 - θ) / q.toReal) :
    ∃ C > 0, ∀ (u : Wkp volume ⊤ r m),
      MemLp (Wkp.value m u) q volume →
      MemLp (partialIter m j (Nat.le_of_lt hjm) u) p volume ∧
      realLineLpNorm p (partialIter m j (Nat.le_of_lt hjm) u) ≤
        C * ‖partialIter m m le_rfl u‖ ^ θ *
          realLineLpNorm q (Wkp.value m u) ^ (1 - θ) := by
  obtain ⟨C, hC, hGN⟩ := gagliardoNirenberg_realLine hp_lo hp_hi hq_lo hq_hi
    (Fact.out : 1 ≤ r) hr_hi hjm hθ_lo hθ_hi hscale
  refine ⟨C, hC, fun u huq ↦ ?_⟩
  have hu_loc : MemWkpLoc m 1 (Wkp.value m u) :=
    (memWkpLoc_of_wkp_top u).mono_exponent Fact.out
  have htop_ae := weakDerivLoc_one_ae_eq_partialIter_wkp_top u le_rfl
  have hvol : (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hm_mem : MemLp (weakDerivLoc m 1 m (Wkp.value m u)) r volume :=
    ((Lp.memLp (partialIter m m le_rfl u)).mono_measure hvol.symm.le).ae_eq htop_ae.symm
  obtain ⟨hmem_j, hbound_j⟩ := hGN (Wkp.value m u) hu_loc huq hm_mem
  have hj_ae := weakDerivLoc_one_ae_eq_partialIter_wkp_top u (Nat.le_of_lt hjm)
  refine ⟨hmem_j.ae_eq hj_ae, ?_⟩
  rwa [realLineLpNorm_congr_ae hj_ae, realLineLpNorm_congr_ae htop_ae,
    realLineLpNorm_eq_norm_Lp_top (partialIter m m le_rfl u)] at hbound_j

end MainTheorem

/-! ### Section 2: Active positive and sharpness witnesses -/

section Witnesses

private lemma hasDerivAt_gaussian (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2)) (-2 * x * Real.exp (-x ^ 2)) x := by
  have h := ((hasDerivAt_pow 2 x).neg).exp
  convert h using 1
  simp only [Pi.neg_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring

private lemma memLp_pow_mul_gaussian (k : ℕ) :
    MemLp (fun x : ℝ ↦ x ^ k * Real.exp (-x ^ 2)) 2 (volume : Measure ℝ) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have hs : (-1 : ℝ) < ((2 * k : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)]
  refine (integrable_rpow_mul_exp_neg_mul_sq (b := (2 : ℝ)) (by norm_num) hs).congr
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [Real.rpow_natCast, mul_pow, ← pow_mul, mul_comm k 2]
  congr 1; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- **Positive `W^{2,2}(ℝ)` Gaussian witness:** `x ↦ Real.exp (-x ^ 2)` gives a nontrivial element
of `Wkp volume ⊤ 2 2` with explicit iterated weak derivatives. -/
theorem exists_wkp_gaussian_realLine :
    ∃ u : Wkp volume ⊤ 2 2,
      (Wkp.value 2 u : ℝ → ℝ) =ᵐ[volume] (fun x ↦ Real.exp (-x ^ 2)) ∧
      (partialIter 2 1 (by omega) u : ℝ → ℝ) =ᵐ[volume]
        (fun x ↦ -2 * x * Real.exp (-x ^ 2)) ∧
      (partialIter 2 2 le_rfl u : ℝ → ℝ) =ᵐ[volume]
        (fun x ↦ (4 * x ^ 2 - 2) * Real.exp (-x ^ 2)) := by
  have hvol : (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  let g₀ : ℝ → ℝ := fun x ↦ Real.exp (-x ^ 2)
  let g₁ : ℝ → ℝ := fun x ↦ -2 * x * Real.exp (-x ^ 2)
  let g₂ : ℝ → ℝ := fun x ↦ (4 * x ^ 2 - 2) * Real.exp (-x ^ 2)
  let f : Fin 3 → ℝ → ℝ := fun j ↦ if j.1 = 0 then g₀ else if j.1 = 1 then g₁ else g₂
  have hf0 : MemLp g₀ 2 volume := by simpa [g₀] using memLp_pow_mul_gaussian 0
  have hf1 : MemLp g₁ 2 volume :=
    ((memLp_pow_mul_gaussian 1).const_mul (-2 : ℝ)).ae_eq
      (Eventually.of_forall fun x ↦ by simp [g₁, mul_assoc])
  have hf2 : MemLp g₂ 2 volume :=
    (((memLp_pow_mul_gaussian 2).const_mul (4 : ℝ)).sub (hf0.const_mul (2 : ℝ))).ae_eq
      (Eventually.of_forall fun x ↦ by dsimp only [Pi.sub_apply, g₂, g₀]; ring)
  have hf : ∀ j : Fin 3, MemLp (f j) 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
    fun j ↦ by rw [hvol]; fin_cases j <;> [exact hf0; exact hf1; exact hf2]
  have hd : ∀ j : Fin 2, HasWeakLineDerivOn volume ⊤ (f j.castSucc) (f j.succ) 1 := by
    intro j; fin_cases j
    · change HasWeakLineDerivOn volume ⊤ g₀ g₁ 1
      refine hasWeakLineDerivOn_of_hasLineDerivAt
        ((by fun_prop : Continuous g₀).continuousOn.locallyIntegrableOn
          (⊤ : Opens ℝ).isOpen.measurableSet)
        ((by fun_prop : Continuous g₁).continuousOn.locallyIntegrableOn
          (⊤ : Opens ℝ).isOpen.measurableSet) fun x _ ↦ ?_
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        (hasDerivAt_gaussian x).hasFDerivAt.hasLineDerivAt (1 : ℝ)
    · change HasWeakLineDerivOn volume ⊤ g₁ g₂ 1
      refine hasWeakLineDerivOn_of_hasLineDerivAt
        ((by fun_prop : Continuous g₁).continuousOn.locallyIntegrableOn
          (⊤ : Opens ℝ).isOpen.measurableSet)
        ((by fun_prop : Continuous g₂).continuousOn.locallyIntegrableOn
          (⊤ : Opens ℝ).isOpen.measurableSet) fun x _ ↦ ?_
      have hderiv_g1 : HasDerivAt g₁ (g₂ x) x := by
        have hd1 : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) x := by
          simpa only [mul_one] using (hasDerivAt_id' x).const_mul (-2 : ℝ)
        convert hd1.mul (hasDerivAt_gaussian x) using 1
        dsimp [g₂]; ring
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        hderiv_g1.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  obtain ⟨u, hu, -⟩ := exists_wkp_of_hasWeakLineDerivOn_fin 2 f hf hd
  have hf0' : f 0 = g₀ := rfl
  have hf1' : f 1 = g₁ := rfl
  have hf2' : f 2 = g₂ := rfl
  have hu0 : (Wkp.value 2 u : ℝ → ℝ) =ᵐ[volume] g₀ := by
    simpa only [Fin.val_zero, partialIter_zero, hvol, hf0'] using hu 0
  have hu1 : (partialIter 2 1 (by omega) u : ℝ → ℝ) =ᵐ[volume] g₁ := by
    simpa only [Fin.val_one, hvol, hf1'] using hu 1
  have hu2 : (partialIter 2 2 le_rfl u : ℝ → ℝ) =ᵐ[volume] g₂ := by
    simpa only [Fin.val_two, hvol, hf2'] using hu 2
  exact ⟨u, hu0, hu1, hu2⟩

/-- **Active non-vacuity witness on `ℝ`:** at `p = q = r = 2`, `j = 1`, `m = 2`, `θ = 1 / 2`, the
Gaussian `u` from `exists_wkp_gaussian_realLine` jointly satisfies every hypothesis of
`HigherGagliardoNirenberg.gagliardoNirenberg_realLine_wkp` with strictly positive `L^2(ℝ)` norms of
`u`, `u'`, and
`u''`. -/
theorem exists_gaussian_gagliardoNirenberg_witness :
    ∃ (C : ℝ) (u : Wkp volume ⊤ 2 2), 0 < C ∧
      0 < realLineLpNorm 2 (Wkp.value 2 u) ∧
      0 < realLineLpNorm 2 (partialIter 2 1 (by omega) u) ∧
      0 < ‖partialIter 2 2 le_rfl u‖ ∧
      realLineLpNorm 2 (partialIter 2 1 (by omega) u) ≤
        C * ‖partialIter 2 2 le_rfl u‖ ^ (1 / 2 : ℝ) *
          realLineLpNorm 2 (Wkp.value 2 u) ^ (1 - 1 / 2 : ℝ) := by
  have hscale : (1 : ℝ) / (2 : ℝ≥0∞).toReal =
      (1 : ℕ) + (1 / 2 : ℝ) * ((1 : ℝ) / (2 : ℝ≥0∞).toReal - (2 : ℕ)) +
        (1 - 1 / 2 : ℝ) / (2 : ℝ≥0∞).toReal := by norm_num
  obtain ⟨C, hC, hGN⟩ := gagliardoNirenberg_realLine_wkp (p := 2) (q := 2) (r := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (j := 1) (m := 2) (by omega) (θ := 1 / 2) (by norm_num) (by norm_num) hscale
  obtain ⟨u, hu0, hu1, hu2⟩ := exists_wkp_gaussian_realLine
  have hvol : (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hu_mem : MemLp (Wkp.value 2 u) 2 volume :=
    (Lp.memLp (Wkp.value 2 u)).mono_measure hvol.symm.le
  have hpos_of_cont_ne : ∀ (f g : ℝ → ℝ), Continuous g → (∃ x, g x ≠ 0) →
      MemLp f 2 volume → f =ᵐ[volume] g → 0 < realLineLpNorm 2 f := by
    intro f g hg ⟨x₀, hx₀⟩ hmem hae
    refine lt_of_le_of_ne (realLineLpNorm_nonneg 2 f) (fun h0 ↦ hx₀ ?_)
    have he0 : eLpNorm g 2 volume = 0 := by
      have h0' := h0.symm
      rwa [realLineLpNorm_congr_ae hae, realLineLpNorm_def, ENNReal.toReal_eq_zero_iff,
        or_iff_left (hmem.ae_eq hae).eLpNorm_ne_top] at h0'
    exact congrFun ((Continuous.ae_eq_iff_eq volume hg continuous_zero).mp
      ((eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp he0)) x₀
  have hp0 : 0 < realLineLpNorm 2 (Wkp.value 2 u) :=
    hpos_of_cont_ne _ _ (by fun_prop) ⟨0, by norm_num⟩ hu_mem hu0
  have hp1 : 0 < realLineLpNorm 2 (partialIter 2 1 (by omega) u) :=
    hpos_of_cont_ne _ _ (by fun_prop) ⟨1, by positivity⟩
      ((Lp.memLp (partialIter 2 1 (by omega) u)).mono_measure hvol.symm.le) hu1
  have hp2 : 0 < ‖partialIter 2 2 le_rfl u‖ := by
    rw [← realLineLpNorm_eq_norm_Lp_top]
    exact hpos_of_cont_ne _ _ (by fun_prop) ⟨0, by norm_num⟩
      ((Lp.memLp (partialIter 2 2 le_rfl u)).mono_measure hvol.symm.le) hu2
  exact ⟨C, u, hC, hp0, hp1, hp2, (hGN u hu_mem).2⟩

private lemma exists_smooth_bump_unit :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x ∉ Ioo (0 : ℝ) 1, φ x = 0) ∧
      (∀ k : ℕ, ∀ x ∉ Icc (0 : ℝ) 1, iteratedDeriv k φ x = 0) ∧
      (∀ k : ℕ, HasCompactSupport (iteratedDeriv k φ)) ∧
      ∀ (k : ℕ) {s : ℝ≥0∞}, 1 ≤ s → s ≠ ⊤ →
        MemLp (iteratedDeriv k φ) s volume ∧ 0 < realLineLpNorm s (iteratedDeriv k φ) := by
  obtain ⟨φ, hφ_cd, -, -, hφ_out, hφ_in, -⟩ :=
    TauCeti.exists_contDiff_plateau (a := (0 : ℝ)) (b := 1) (δ := 1 / 4) (by norm_num)
  have hderiv_out : ∀ k : ℕ, ∀ x ∉ Icc (0 : ℝ) 1, iteratedDeriv k φ x = 0 := fun k x hx ↦ by
    have hnhds : φ =ᶠ[𝓝 x] fun _ ↦ 0 := eventually_of_mem ((isClosed_Icc.isOpen_compl).mem_nhds hx)
      fun y hy ↦ hφ_out y fun h ↦ hy (Ioo_subset_Icc_self h)
    rw [hnhds.iteratedDeriv_eq k]; simp
  have hcs_k : ∀ k : ℕ, HasCompactSupport (iteratedDeriv k φ) := fun k ↦
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (Function.support_subset_iff'.mpr (hderiv_out k)) isClosed_Icc)
  refine ⟨φ, hφ_cd, hφ_out, hderiv_out, hcs_k, fun k {s} hs_lo _ ↦ ?_⟩
  have hcont_k : Continuous (iteratedDeriv k φ) := hφ_cd.continuous_iteratedDeriv k (by simp)
  have hmem_k : MemLp (iteratedDeriv k φ) s volume := hcont_k.memLp_of_hasCompactSupport (hcs_k k)
  refine ⟨hmem_k, lt_of_le_of_ne (realLineLpNorm_nonneg s _) (fun h0 ↦ ?_)⟩
  have he0 : eLpNorm (iteratedDeriv k φ) s volume = 0 := by
    have h0' := h0.symm
    rwa [realLineLpNorm_def, ENNReal.toReal_eq_zero_iff, or_iff_left hmem_k.eLpNorm_ne_top] at h0'
  have hk_all : ∀ x : ℝ, iteratedDeriv k φ x = 0 := congrFun
    ((Continuous.ae_eq_iff_eq volume hcont_k continuous_zero).mp
      ((eLpNorm_eq_zero_iff (zero_lt_one.trans_le hs_lo).ne').mp he0))
  have hφ_zero : ∀ j : ℕ, (∀ x : ℝ, iteratedDeriv j φ x = 0) → False := by
    intro j; induction j with
    | zero =>
        intro h0
        have h1 := hφ_in (1 / 2) (by norm_num)
        simp only [iteratedDeriv_zero] at h0
        rw [h0] at h1; norm_num at h1
    | succ j ih =>
        intro hj1
        have hdiff := hφ_cd.differentiable_iteratedDeriv j
          (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j))
        have hd0 : ∀ x : ℝ, deriv (iteratedDeriv j φ) x = 0 := fun x ↦ by
          rw [← iteratedDeriv_succ]; exact hj1 x
        refine ih fun x ↦ ?_
        rw [is_const_of_deriv_eq_zero hdiff hd0 x (-1), hderiv_out j (-1) (by norm_num)]
  exact hφ_zero k hk_all

private lemma iteratedDeriv_comp_mul_left :
    ∀ (k : ℕ) (f : ℝ → ℝ), ContDiff ℝ ∞ f → ∀ (lam x : ℝ),
      iteratedDeriv k (fun y ↦ f (lam * y)) x = lam ^ k * iteratedDeriv k f (lam * x)
  | 0, _, _, _, _ => by simp
  | k + 1, f, hf, lam, x => by
      have hderiv : deriv (fun y ↦ f (lam * y)) = fun y ↦ lam * deriv f (lam * y) := by
        ext y
        have hda := ((hf.differentiable (by simp) (lam * y)).hasDerivAt.comp y
          (by simpa using (hasDerivAt_id' y).const_mul lam)).deriv
        have hcomp : (fun z ↦ f (lam * z)) = f ∘ (lam * ·) := rfl
        rw [← hcomp] at hda; rw [hda]; ring
      rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field,
        iteratedDeriv_comp_mul_left k (deriv f) hf.deriv' lam x, ← iteratedDeriv_succ']
      ring

/-- **Sharpness witness 1 (necessity of the scaling identity):** whenever
`1 / p.toReal ≠ j + θ * (1 / r.toReal - m) + (1 - θ) / q.toReal` (`1 ≤ p, q, r < ∞`,
`j < m`), no constant `C` can make the whole-line Gagliardo--Nirenberg bound hold. -/
theorem not_gagliardoNirenberg_realLine_of_ne_scaling
    {p q r : ℝ≥0∞} (hp_lo : 1 ≤ p) (hp_hi : p ≠ ⊤)
    (hq_lo : 1 ≤ q) (hq_hi : q ≠ ⊤) (hr_lo : 1 ≤ r) (hr_hi : r ≠ ⊤)
    {j m : ℕ} (hjm : j < m) (θ : ℝ)
    (hne : 1 / p.toReal ≠ (j : ℝ) + θ * (1 / r.toReal - m) + (1 - θ) / q.toReal) :
    ¬ ∃ C : ℝ, ∀ (u : ℝ → ℝ),
      MemWkpLoc m 1 u → MemLp u q volume → MemLp (weakDerivLoc m 1 m u) r volume →
      MemLp (weakDerivLoc m 1 j u) p volume ∧
      realLineLpNorm p (weakDerivLoc m 1 j u) ≤
        C * realLineLpNorm r (weakDerivLoc m 1 m u) ^ θ * realLineLpNorm q u ^ (1 - θ) := by
  rintro ⟨C, hC⟩
  obtain ⟨φ, hφ_cd, _, hφ_out_k, hφ_hcs, hφ_deriv⟩ := exists_smooth_bump_unit
  obtain ⟨_, hpos_j⟩ := hφ_deriv j hp_lo hp_hi
  obtain ⟨_, hpos_m⟩ := hφ_deriv m hr_lo hr_hi
  obtain ⟨_, hpos_q⟩ := by simpa only [iteratedDeriv_zero] using hφ_deriv 0 hq_lo hq_hi
  let J : ℝ := realLineLpNorm p (iteratedDeriv j φ)
  let A : ℝ := realLineLpNorm r (iteratedDeriv m φ)
  let B : ℝ := realLineLpNorm q φ
  have hB_pos : 0 < B := by simpa only [B, iteratedDeriv_zero] using hpos_q
  let δ : ℝ := ((j : ℝ) + θ * (1 / r.toReal - m) + (1 - θ) / q.toReal) - 1 / p.toReal
  have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let K : ℝ := (C * A ^ θ * B ^ (1 - θ)) / J
  let lam : ℝ := (max K 0 + 1) ^ (1 / δ)
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (by positivity) _
  let u : ℝ → ℝ := fun x ↦ φ (lam * x)
  have hu_cd : ContDiff ℝ ∞ u := hφ_cd.comp (contDiff_const.mul contDiff_id)
  have hu_loc : MemWkpLoc m 1 u := memWkpLoc_of_contDiff (hu_cd.of_le (by simp))
  have hφ0_hcs : HasCompactSupport φ := by simpa only [iteratedDeriv_zero] using hφ_hcs 0
  have hu_hcs : HasCompactSupport u :=
    hφ0_hcs.comp_isClosedEmbedding (Homeomorph.mulLeft₀ lam hlam_pos.ne').isClosedEmbedding
  have hu_mem : MemLp u q volume := hu_cd.continuous.memLp_of_hasCompactSupport hu_hcs
  have hu_wd : ∀ k ≤ m, weakDerivLoc m 1 k u =ᵐ[volume]
      fun x ↦ lam ^ k * iteratedDeriv k φ (lam * x) := fun k hk ↦
    (weakDerivLoc_of_contDiff (p := 1) (hu_cd.of_le (by simp)) hk).trans
      (EventuallyEq.of_eq (funext fun x ↦ iteratedDeriv_comp_mul_left k φ hφ_cd lam x))
  have hum_hcs : HasCompactSupport (iteratedDeriv m u) := isCompact_Icc.of_isClosed_subset
    (isClosed_tsupport _) (closure_minimal (Function.support_subset_iff'.mpr fun x hx ↦ by
      rw [iteratedDeriv_comp_mul_left m φ hφ_cd lam x, hφ_out_k m _ (fun h ↦ hx
        ⟨(mul_nonneg_iff_of_pos_left hlam_pos).mp h.1, (le_div_iff₀' hlam_pos).mpr h.2⟩),
        mul_zero]) (isClosed_Icc (a := (0 : ℝ)) (b := 1 / lam)))
  have hum_mem : MemLp (weakDerivLoc m 1 m u) r volume :=
    ((hu_cd.continuous_iteratedDeriv m (by simp)).memLp_of_hasCompactSupport hum_hcs).ae_eq
      (weakDerivLoc_of_contDiff (p := 1) (hu_cd.of_le (by simp)) le_rfl).symm
  have hbound := (hC u hu_loc hu_mem hum_mem).2
  have hnorm_j : realLineLpNorm p (weakDerivLoc m 1 j u) =
      lam ^ ((j : ℝ) - 1 / p.toReal) * J := by
    rw [realLineLpNorm_congr_ae (hu_wd j hjm.le), realLineLpNorm_const_mul, abs_pow,
      abs_of_pos hlam_pos, realLineLpNorm_comp_mul_left hlam_pos, ← mul_assoc,
      ← Real.rpow_natCast lam j, ← Real.rpow_add hlam_pos, ← sub_eq_add_neg]
  have hnorm_m : realLineLpNorm r (weakDerivLoc m 1 m u) =
      lam ^ ((m : ℝ) - 1 / r.toReal) * A := by
    rw [realLineLpNorm_congr_ae (hu_wd m le_rfl), realLineLpNorm_const_mul, abs_pow,
      abs_of_pos hlam_pos, realLineLpNorm_comp_mul_left hlam_pos, ← mul_assoc,
      ← Real.rpow_natCast lam m, ← Real.rpow_add hlam_pos, ← sub_eq_add_neg]
  have hnorm_q : realLineLpNorm q u = lam ^ (-(1 / q.toReal)) * B :=
    realLineLpNorm_comp_mul_left hlam_pos q φ
  rw [hnorm_j, hnorm_m, hnorm_q] at hbound
  rw [Real.mul_rpow (Real.rpow_pos_of_pos hlam_pos _).le hpos_m.le,
    Real.mul_rpow (Real.rpow_pos_of_pos hlam_pos _).le hB_pos.le,
    ← Real.rpow_mul hlam_pos.le, ← Real.rpow_mul hlam_pos.le] at hbound
  have hpow_le : lam ^ δ * J ≤ C * A ^ θ * B ^ (1 - θ) := by
    let E_rhs : ℝ := θ * ((m : ℝ) - 1 / r.toReal) + (1 - θ) * (-(1 / q.toReal))
    have hpos_rpow : 0 < lam ^ E_rhs := Real.rpow_pos_of_pos hlam_pos _
    have hmul := div_le_div_of_nonneg_right hbound hpos_rpow.le
    calc lam ^ δ * J
        = lam ^ (((j : ℝ) - 1 / p.toReal) - E_rhs) * J := by
          congr 2; dsimp [δ, E_rhs]; ring
      _ = (lam ^ ((j : ℝ) - 1 / p.toReal) * J) / lam ^ E_rhs := by
          rw [Real.rpow_sub hlam_pos, div_mul_eq_mul_div]
      _ ≤ (C * (lam ^ (((m : ℝ) - 1 / r.toReal) * θ) * A ^ θ) *
            (lam ^ ((-(1 / q.toReal)) * (1 - θ)) * B ^ (1 - θ))) / lam ^ E_rhs := hmul
      _ = C * A ^ θ * B ^ (1 - θ) := by
          have hl : lam ^ (((m : ℝ) - 1 / r.toReal) * θ) *
              lam ^ ((-(1 / q.toReal)) * (1 - θ)) = lam ^ E_rhs := by
            rw [← Real.rpow_add hlam_pos]; congr 1; dsimp [E_rhs]; ring
          calc _ = (lam ^ (((m : ℝ) - 1 / r.toReal) * θ) *
                  lam ^ ((-(1 / q.toReal)) * (1 - θ))) * (C * A ^ θ * B ^ (1 - θ)) /
                  lam ^ E_rhs := by ring
            _ = lam ^ E_rhs * (C * A ^ θ * B ^ (1 - θ)) / lam ^ E_rhs := by rw [hl]
            _ = _ := by field_simp [hpos_rpow.ne']
  have hK_le : max K 0 + 1 ≤ K := by
    rw [← show lam ^ δ = max K 0 + 1 by
      dsimp [lam]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ_ne, Real.rpow_one] ]
    exact (le_div_iff₀ hpos_j).mpr hpow_le
  linarith [le_max_left K 0]

private lemma iteratedDeriv_sum_translates (φ : ℝ → ℝ) (hφ_cd : ContDiff ℝ ∞ φ) (d N : ℕ)
    (x : ℝ) :
    iteratedDeriv d (fun y ↦ ∑ k ∈ Finset.range N, φ (y - k)) x =
      ∑ k ∈ Finset.range N, iteratedDeriv d φ (x - k) := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hsplit : (fun y ↦ ∑ k ∈ Finset.range (N + 1), φ (y - k)) =
          fun y ↦ (∑ k ∈ Finset.range N, φ (y - k)) + φ (y - N) := by
        ext y; exact Finset.sum_range_succ _ _
      have hcd1 : ContDiff ℝ d (fun y ↦ ∑ k ∈ Finset.range N, φ (y - k)) :=
        ContDiff.sum fun _ _ ↦ (hφ_cd.of_le (by simp)).comp (contDiff_id.sub contDiff_const)
      have hcd2 : ContDiff ℝ d (fun y ↦ φ (y - N)) :=
        (hφ_cd.of_le (by simp)).comp (contDiff_id.sub contDiff_const)
      rw [hsplit, iteratedDeriv_fun_add hcd1.contDiffAt hcd2.contDiffAt, ih, Finset.sum_range_succ]
      congr 1
      have hev : (fun y : ℝ ↦ φ (y - N)) = fun y : ℝ ↦ φ (y + (-(N : ℝ))) := by ext y; ring_nf
      rw [hev, iteratedDeriv_comp_add_const]; ring_nf

private lemma realLineLpNorm_sum_translates_unit {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_out : ∀ k : ℕ, ∀ x ∉ Icc (0 : ℝ) 1, iteratedDeriv k φ x = 0)
    (hφ_hcs : ∀ k : ℕ, HasCompactSupport (iteratedDeriv k φ))
    (d N : ℕ) {s : ℝ≥0∞} (hs_lo : 1 ≤ s) (hs_hi : s ≠ ⊤) :
    let u : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.range N, φ (x - k)
    MemLp (iteratedDeriv d u) s volume ∧
    realLineLpNorm s (iteratedDeriv d u) =
      (N : ℝ) ^ (1 / s.toReal) * realLineLpNorm s (iteratedDeriv d φ) := by
  intro u
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le hs_lo).ne'
  have hs_pos : 0 < s.toReal := ENNReal.toReal_pos hs0 hs_hi
  have hu_cd : ContDiff ℝ ∞ u := ContDiff.sum fun _ _ ↦ hφ_cd.comp (contDiff_id.sub contDiff_const)
  have hu_iter := iteratedDeriv_sum_translates φ hφ_cd d N
  have hcs_du : HasCompactSupport (iteratedDeriv d u) := isCompact_Icc.of_isClosed_subset
    (isClosed_tsupport _) (closure_minimal (Function.support_subset_iff'.mpr fun x hx ↦ by
      rw [hu_iter]
      refine Finset.sum_eq_zero fun k hk ↦ hφ_out d _ fun ⟨h1, h2⟩ ↦ hx ⟨?_, ?_⟩
      · have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
      · have : (k : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp hk
        linarith) (isClosed_Icc (a := (0 : ℝ)) (b := N)))
  have hu_mem : MemLp (iteratedDeriv d u) s volume :=
    (hu_cd.continuous_iteratedDeriv d (by simp)).memLp_of_hasCompactSupport hcs_du
  refine ⟨hu_mem, ?_⟩
  have hae_eq : (fun x : ℝ ↦ ‖iteratedDeriv d u x‖ₑ ^ s.toReal) =ᵐ[volume]
      fun x : ℝ ↦ ∑ k ∈ Finset.range N, (Ioo (k : ℝ) ((k : ℝ) + 1)).indicator
        (fun y ↦ ‖iteratedDeriv d φ (y - k)‖ₑ ^ s.toReal) x := by
    have hbad_null : volume (⋃ k ∈ Finset.range (N + 1), ({(k : ℝ)} : Set ℝ)) = 0 :=
      ((Finset.finite_toSet _).biUnion fun _ _ ↦ Set.finite_singleton _).measure_zero volume
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hbad_null] with x hx_not
    by_cases hmem : ∃ k ∈ Finset.range N, x ∈ Ioo (k : ℝ) ((k : ℝ) + 1)
    · obtain ⟨k₀, hk₀, hxk₀⟩ := hmem
      have hout_k : ∀ k ∈ Finset.range N, k ≠ k₀ → x - k ∉ Icc (0 : ℝ) 1 :=
        fun k _ hk_ne ⟨_, _⟩ ↦ by
          rcases Nat.lt_or_gt_of_ne hk_ne with hlt | hgt
          · have hk : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast hlt
            linarith [hxk₀.1]
          · have hk : (k₀ : ℝ) + 1 ≤ k := by exact_mod_cast hgt
            linarith [hxk₀.2]
      have hL : iteratedDeriv d u x = iteratedDeriv d φ (x - k₀) := by
        rw [hu_iter]
        exact Finset.sum_eq_single k₀ (fun k hk hk_ne ↦ hφ_out d _ (hout_k k hk hk_ne))
          (fun hnot ↦ absurd hk₀ hnot)
      have hR : ∑ k ∈ Finset.range N, (Ioo (k : ℝ) ((k : ℝ) + 1)).indicator
          (fun y ↦ ‖iteratedDeriv d φ (y - k)‖ₑ ^ s.toReal) x =
          ‖iteratedDeriv d φ (x - k₀)‖ₑ ^ s.toReal := by
        refine (Finset.sum_eq_single k₀ (fun k hk hk_ne ↦ ?_) (fun hnot ↦ absurd hk₀ hnot)).trans
          (indicator_of_mem hxk₀ _)
        exact indicator_of_notMem (fun hx_in ↦ hout_k k hk hk_ne
          ⟨by linarith [hx_in.1], by linarith [hx_in.2]⟩) _
      rw [hL, hR]
    · push Not at hmem
      have hnot_Icc : ∀ k ∈ Finset.range N, x - k ∉ Icc (0 : ℝ) 1 := fun k hk ⟨h1, h2⟩ ↦ by
        rcases eq_or_lt_of_le h1 with heq | hlt0
        · exact hx_not (mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr
            (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)), by simp; linarith⟩)
        rcases eq_or_lt_of_le h2 with heq | hlt1
        · exact hx_not (mem_iUnion₂.mpr ⟨k + 1, Finset.mem_range.mpr
            (Nat.succ_lt_succ (Finset.mem_range.mp hk)), by simp; linarith⟩)
        exact hmem k hk ⟨by linarith, by linarith⟩
      rw [hu_iter, Finset.sum_eq_zero fun k hk ↦ hφ_out d _ (hnot_Icc k hk),
        Finset.sum_eq_zero fun k hk ↦ indicator_of_notMem (hmem k hk) _, eNorm_zero,
        ENNReal.zero_rpow_of_pos hs_pos]
  have hmeas_ind : ∀ k : ℕ, Measurable fun x : ℝ ↦ (Ioo (k : ℝ) ((k : ℝ) + 1)).indicator
      (fun y ↦ ‖iteratedDeriv d φ (y - k)‖ₑ ^ s.toReal) x := fun k ↦
    (((hφ_cd.continuous_iteratedDeriv d (by simp)).measurable.comp
      (measurable_id.sub_const _)).eNorm.pow_const _).indicator measurableSet_Ioo
  have hlint_eq : ∫⁻ x : ℝ, ‖iteratedDeriv d u x‖ₑ ^ s.toReal ∂volume =
      (N : ℝ≥0∞) * ∫⁻ x : ℝ, ‖iteratedDeriv d φ x‖ₑ ^ s.toReal ∂volume := by
    rw [lintegral_congr_ae hae_eq, lintegral_finsetSum' _ fun k _ ↦ (hmeas_ind k).aemeasurable]
    have hterm : ∀ k ∈ Finset.range N,
        ∫⁻ x : ℝ, (Ioo (k : ℝ) ((k : ℝ) + 1)).indicator
          (fun y ↦ ‖iteratedDeriv d φ (y - k)‖ₑ ^ s.toReal) x ∂volume =
        ∫⁻ x : ℝ, ‖iteratedDeriv d φ x‖ₑ ^ s.toReal ∂volume := fun k _ ↦ by
      rw [lintegral_indicator measurableSet_Ioo]
      have hsub :
          ∫⁻ x in Ioo (k : ℝ) ((k : ℝ) + 1), ‖iteratedDeriv d φ (x - k)‖ₑ ^ s.toReal ∂volume =
          ∫⁻ y in Ioo (0 : ℝ) 1, ‖iteratedDeriv d φ y‖ₑ ^ s.toReal ∂volume := by
        have hmp := measurePreserving_sub_right (volume : Measure ℝ) (k : ℝ)
        have hcomp := hmp.setLIntegral_comp_preimage_emb
          (measurableEmbedding_subRight (k : ℝ)) (s := Ioo 0 1)
          (f := fun y ↦ ‖iteratedDeriv d φ y‖ₑ ^ s.toReal)
        have hpre : (fun x : ℝ ↦ x - k) ⁻¹' Ioo 0 1 = Ioo (k : ℝ) ((k : ℝ) + 1) := by
          ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;>
            constructor <;> linarith
        rwa [hpre] at hcomp
      rw [hsub, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr_ae ?_
      have h01_null : volume ({(0 : ℝ), (1 : ℝ)} : Set ℝ) = 0 :=
        (({(0 : ℝ), (1 : ℝ)} : Set ℝ).toFinite).measure_zero volume
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp h01_null] with y hy
      by_cases hy_in : y ∈ Ioo (0 : ℝ) 1
      · exact indicator_of_mem hy_in _
      · rw [indicator_of_notMem hy_in, hφ_out d y fun hy_icc ↦ by
          rcases eq_or_lt_of_le hy_icc.1 with rfl | h1
          · exact hy (by simp)
          · rcases eq_or_lt_of_le hy_icc.2 with rfl | h2
            · exact hy (by simp)
            · exact hy_in ⟨h1, h2⟩]
        rw [eNorm_zero, ENNReal.zero_rpow_of_pos hs_pos]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hφ_mem : MemLp (iteratedDeriv d φ) s volume :=
    (hφ_cd.continuous_iteratedDeriv d (by simp)).memLp_of_hasCompactSupport (hφ_hcs d)
  have hel : eLpNorm (iteratedDeriv d u) s volume =
      (N : ℝ≥0∞) ^ (1 / s.toReal) * eLpNorm (iteratedDeriv d φ) s volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hs0 hs_hi hu_mem.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hs0 hs_hi hφ_mem.aestronglyMeasurable,
      hlint_eq, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  rw [realLineLpNorm_def, realLineLpNorm_def, hel, ENNReal.toReal_mul, ← ENNReal.toReal_rpow]
  simp

/-- **Sharpness witness 2 (necessity of the lower ratio bound `j / m ≤ θ`):** at `p = 1`,
`q = 2`, `r = 2`, `j = 1`, `m = 2`, and `θ = 1 / 4 < 1 / 2`, all exponent bounds and the
scaling identity `1 / 1 = 1 + (1 / 4) * (1 / 2 - 2) + (1 - 1 / 4) / 2` hold, yet no constant
`C` satisfies the Gagliardo--Nirenberg bound. -/
theorem not_gagliardoNirenberg_realLine_lt_ratio :
    ¬ ∃ C : ℝ, ∀ (u : ℝ → ℝ),
      MemWkpLoc 2 1 u → MemLp u 2 volume → MemLp (weakDerivLoc 2 1 2 u) 2 volume →
      MemLp (weakDerivLoc 2 1 1 u) 1 volume ∧
      realLineLpNorm 1 (weakDerivLoc 2 1 1 u) ≤
        C * realLineLpNorm 2 (weakDerivLoc 2 1 2 u) ^ (1 / 4 : ℝ) *
          realLineLpNorm 2 u ^ (1 - 1 / 4 : ℝ) := by
  rintro ⟨C, hC⟩
  obtain ⟨φ, hφ_cd, _, hφ_out, hφ_hcs, hφ_deriv⟩ := exists_smooth_bump_unit
  obtain ⟨_, hpos_1⟩ := hφ_deriv 1 (s := 1) (by norm_num) (by norm_num)
  let J : ℝ := realLineLpNorm 1 (iteratedDeriv 1 φ)
  let A : ℝ := realLineLpNorm 2 (iteratedDeriv 2 φ)
  let B : ℝ := realLineLpNorm 2 φ
  let K : ℝ := C * A ^ (1 / 4 : ℝ) * B ^ (1 - 1 / 4 : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt ((max K 0 / J + 1) ^ 2)
  have hN_pos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  let u : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.range N, φ (x - k)
  have hu_cd : ContDiff ℝ ∞ u := ContDiff.sum fun _ _ ↦ hφ_cd.comp (contDiff_id.sub contDiff_const)
  have hu_loc : MemWkpLoc 2 1 u := memWkpLoc_of_contDiff (hu_cd.of_le (by simp))
  obtain ⟨hu_mem, hu_n0⟩ := by
    simpa only [iteratedDeriv_zero] using realLineLpNorm_sum_translates_unit
      hφ_cd hφ_out hφ_hcs 0 N (s := 2) (by norm_num) (by norm_num)
  obtain ⟨_, hu_n1⟩ := realLineLpNorm_sum_translates_unit
    hφ_cd hφ_out hφ_hcs 1 N (s := 1) (by norm_num) (by norm_num)
  obtain ⟨hu2_mem, hu_n2⟩ := realLineLpNorm_sum_translates_unit
    hφ_cd hφ_out hφ_hcs 2 N (s := 2) (by norm_num) (by norm_num)
  have hwd1 : weakDerivLoc 2 1 1 u =ᵐ[volume] iteratedDeriv 1 u :=
    weakDerivLoc_of_contDiff (hu_cd.of_le (by simp)) (by omega)
  have hwd2 : weakDerivLoc 2 1 2 u =ᵐ[volume] iteratedDeriv 2 u :=
    weakDerivLoc_of_contDiff (hu_cd.of_le (by simp)) le_rfl
  have hbound := (hC u hu_loc hu_mem (hu2_mem.ae_eq hwd2.symm)).2
  rw [realLineLpNorm_congr_ae hwd1, realLineLpNorm_congr_ae hwd2, hu_n1, hu_n2, hu_n0] at hbound
  simp only [ENNReal.toReal_one, div_one, Real.rpow_one, ENNReal.toReal_ofNat] at hbound
  rw [Real.mul_rpow (Real.rpow_nonneg hN_pos.le _) (realLineLpNorm_nonneg _ _),
    Real.mul_rpow (Real.rpow_nonneg hN_pos.le _) (realLineLpNorm_nonneg _ _),
    ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hN_pos.le] at hbound
  have hpow_comb : (N : ℝ) ^ (1 / 2 * (1 / 4 : ℝ)) * (N : ℝ) ^ (1 / 2 * (1 - 1 / 4 : ℝ)) =
      (N : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hN_pos]; congr 1; norm_num
  have hN_le : (N : ℝ) * J ≤ K * (N : ℝ) ^ (1 / 2 : ℝ) := by
    calc (N : ℝ) * J ≤ C * ((N : ℝ) ^ (1 / 2 * (1 / 4 : ℝ)) * A ^ (1 / 4 : ℝ)) *
          ((N : ℝ) ^ (1 / 2 * (1 - 1 / 4 : ℝ)) * B ^ (1 - 1 / 4 : ℝ)) := hbound
      _ = K * ((N : ℝ) ^ (1 / 2 * (1 / 4 : ℝ)) * (N : ℝ) ^ (1 / 2 * (1 - 1 / 4 : ℝ))) := by
          dsimp [K]; ring
      _ = K * (N : ℝ) ^ (1 / 2 : ℝ) := by rw [hpow_comb]
  have hsqrt_pos : 0 < (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hN_pos _
  have hsqrt_le : (N : ℝ) ^ (1 / 2 : ℝ) ≤ max K 0 / J := by
    have hdiv := div_le_div_of_nonneg_right hN_le (mul_pos hpos_1 hsqrt_pos).le
    have h1 : (N : ℝ) * J / (J * (N : ℝ) ^ (1 / 2 : ℝ)) = (N : ℝ) ^ (1 / 2 : ℝ) := by
      have hN_sq : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = N := by
        rw [← Real.rpow_add hN_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
      nth_rw 1 [← hN_sq]
      field_simp [hpos_1.ne', hsqrt_pos.ne']
      exact div_self hpos_1.ne'
    have h2 : K * (N : ℝ) ^ (1 / 2 : ℝ) / (J * (N : ℝ) ^ (1 / 2 : ℝ)) ≤ max K 0 / J := by
      rw [mul_div_mul_right _ _ hsqrt_pos.ne']
      exact div_le_div_of_nonneg_right (le_max_left K 0) hpos_1.le
    linarith
  have hsq : (N : ℝ) ≤ (max K 0 / J) ^ 2 := by
    have h2 := pow_le_pow_left₀ hsqrt_pos.le hsqrt_le 2
    rwa [← Real.rpow_natCast ((N : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hN_pos.le,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at h2
  have hlt_sq : (max K 0 / J) ^ 2 < (max K 0 / J + 1) ^ 2 := by
    have hnn : 0 ≤ max K 0 / J := div_nonneg (le_max_right K 0) hpos_1.le; nlinarith
  linarith

/-- **Sharpness witness 3 (necessity of `u ∈ L^q(ℝ)`):** the affine function `u(x) = x`
belongs to `MemWkpLoc 2 1` with `weakDerivLoc 2 1 2 u =ᵐ 0 ∈ L^2(ℝ)`, yet
`weakDerivLoc 2 1 1 u =ᵐ 1 ∉ L^2(ℝ)`. -/
theorem not_gagliardoNirenberg_realLine_without_memLp :
    MemWkpLoc 2 1 (fun x : ℝ ↦ x) ∧
    MemLp (weakDerivLoc 2 1 2 (fun x : ℝ ↦ x)) 2 volume ∧
    ¬ MemLp (weakDerivLoc 2 1 1 (fun x : ℝ ↦ x)) 2 volume := by
  have hid : ContDiff ℝ (2 : ℕ) (fun x : ℝ ↦ x) := contDiff_id.of_le le_top
  have h2 : weakDerivLoc 2 1 2 (fun x : ℝ ↦ x) =ᵐ[volume] (0 : ℝ → ℝ) := by
    refine (weakDerivLoc_of_contDiff hid le_rfl).trans (EventuallyEq.of_eq ?_)
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]; simp
  have h1 : weakDerivLoc 2 1 1 (fun x : ℝ ↦ x) =ᵐ[volume] fun _ ↦ (1 : ℝ) := by
    refine (weakDerivLoc_of_contDiff hid (by omega)).trans (EventuallyEq.of_eq ?_)
    ext x; rw [iteratedDeriv_one]; simp
  refine ⟨memWkpLoc_of_contDiff hid, MemLp.zero.ae_eq h2.symm, fun hmem ↦ ?_⟩
  have hlt := (hmem.ae_eq h1).eLpNorm_lt_top
  have hne : (volume : Measure ℝ) ≠ 0 := by
    intro h
    have h0 := congrArg (fun μ : Measure ℝ ↦ μ (Ioo 0 1)) h
    simp at h0
  rw [eLpNorm_const (1 : ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ 0) hne] at hlt
  simp at hlt

end Witnesses

end HigherGagliardoNirenberg

end
