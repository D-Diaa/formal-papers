/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Ultradifferentiable.Class

import PaperLib.Analysis.Ultradifferentiable.CarlemanTransform
import PaperLib.Analysis.Ultradifferentiable.Division
import Mathlib.Analysis.Complex.JensenFormula

/-!
# Carleman's Quasianalyticity Theorem in One and Several Variables

This module proves the forward direction of the Denjoy–Carleman quasianalyticity theorem under
standard Lean axioms
: if `M` is a quasianalytic weight sequence (`∑_k M_k / ((k + 1) M_{k + 1}) = ∞`), then any
`C^M` function vanishing to infinite order at a point vanishes identically on a connected domain.

## Proof strategy

1. **Cayley map and Jensen's formula**: Pulling the Fourier–Laplace transform `H` from
   `PaperLib.Analysis.Ultradifferentiable.CarlemanTransform` back along a Cayley map sending
   `ball 0 1` into `{Im z < 0}` and `0` to a non-root `-y₀ I`, Jensen's formula
   (`AnalyticOnNhd.circleAverage_log_norm`) on `closedBall 0 r` (`r → 1⁻`) combined with the
   quotient-counting lower bound `sum_max_log_le_assocWeight` bounds partial sums
   `∑_{k=1}^K 1 / λ_k` uniformly, contradicting `IsQuasianalyticWeight M`.
2. **Connectedness propagation on `[a, b]`**: Quarter-step vanishing on `[c, c + (b - c) / 4]`
   propagates vanishing of all `iteratedDerivWithin k f (Set.Icc a b)` from `a` across `[a, b]`.
3. **`d`-dimensional globalization**: Line-segment slices give openness of the infinite-order zero
   locus in an open set `U ⊆ Fin d → ℝ`; continuity of `∂^α f` gives closedness in `U`, so
   clopenness forces `f = 0` on preconnected open sets.

## Main declarations

* `Ultradifferentiable.eq_zero_on_Icc_of_iteratedDerivWithin_eq_zero`: 1D Carleman quasianalyticity
  on
  `[a, b]` (`a < b`) using intrinsic `iteratedDerivWithin` on `Set.Icc a b`.
* `Ultradifferentiable.eq_zero_on_Icc_of_iteratedDeriv_eq_zero`: 1D Carleman quasianalyticity on
  `[a, b]` for functions smooth at every point of `Set.Icc a b` (`ContDiffAt ℝ ∞ f x`).
* `Ultradifferentiable.IsDenjoyCarlemanOn.eq_zero_of_forall_partialDerivVec_eq_zero`:
  `d`-dimensional
  Carleman quasianalyticity on preconnected open sets `U ⊆ Fin d → ℝ`.
* `Ultradifferentiable.IsDenjoyCarlemanAt.eventuallyEq_zero_of_forall_partialDerivVec_eq_zero`:
  germ-level quasianalyticity at a point `x₀`.

## Source correspondence

* `def:QDC`, `eq:standing-qa`, `rem:QDCbasic-properties`: Denjoy–Carleman quasianalyticity.
-/

open Filter Finset Function MeasureTheory Metric Set Topology
open scoped ContDiff Nat Real

namespace Ultradifferentiable

@[expose] public section

/-! ### Cayley map, Jensen inequality, and 1D Carleman quasianalyticity -/

section Carleman1D

private noncomputable def cayleyLower (y₀ : ℝ) (w : ℂ) : ℂ :=
  -(y₀ : ℂ) * Complex.I * (1 + w) * (1 - w)⁻¹

private lemma cayleyLower_zero (y₀ : ℝ) :
    cayleyLower y₀ 0 = -(y₀ : ℂ) * Complex.I := by
  simp [cayleyLower]

private lemma one_sub_ne_zero_of_mem_ball {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    1 - w ≠ 0 := by
  intro heq
  have hw1 : w = 1 := (sub_eq_zero.mp heq).symm
  rw [hw1, mem_ball_zero_iff, norm_one] at hw
  exact lt_irrefl _ hw

private lemma cayleyLower_ne_zero {y₀ : ℝ} (hy₀ : 0 < y₀) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    cayleyLower y₀ w ≠ 0 := by
  have h1pw : 1 + w ≠ 0 := by
    intro heq
    have hw_neg1 : w = -1 := eq_neg_of_add_eq_zero_right heq
    rw [hw_neg1, mem_ball_zero_iff, norm_neg, norm_one] at hw
    exact lt_irrefl _ hw
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr
    (Complex.ofReal_ne_zero.mpr hy₀.ne')) Complex.I_ne_zero) h1pw)
    (inv_ne_zero (one_sub_ne_zero_of_mem_ball hw))

private lemma cayleyLower_im_neg {y₀ : ℝ} (hy₀ : 0 < y₀) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (cayleyLower y₀ w).im < 0 := by
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hw_sq : w.re ^ 2 + w.im ^ 2 < 1 := by
    have : Complex.normSq w < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
    simpa [Complex.normSq_apply, sq] using this
  have h1mw_ne : 1 - w ≠ 0 := one_sub_ne_zero_of_mem_ball hw
  have hns_pos : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr h1mw_ne
  have him : (cayleyLower y₀ w).im =
      -y₀ * (1 - (w.re ^ 2 + w.im ^ 2)) / Complex.normSq (1 - w) := by
    rw [cayleyLower, Complex.inv_def]
    simp only [Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
    ring
  rw [him]
  exact div_neg_of_neg_of_pos (by nlinarith) hns_pos

private lemma analyticOnNhd_cayleyLower (y₀ : ℝ) :
    AnalyticOnNhd ℂ (cayleyLower y₀) (ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro w hw
  refine DifferentiableAt.differentiableWithinAt ?_
  exact (((differentiableAt_const _).mul (differentiableAt_id.const_add 1)).mul
    ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id |>.inv
      (one_sub_ne_zero_of_mem_ball hw)))

private lemma norm_cayleyLower_ge {y₀ r θ : ℝ} (hy₀ : 0 < y₀) (hr0 : 0 < r) (hr1 : r < 1)
    (hθ1 : 1 - r ≤ θ) (hθ2 : θ ≤ π / 2) :
    y₀ / (2 * θ) ≤ ‖cayleyLower y₀ (circleMap 0 r θ)‖ := by
  have hθ_pos : 0 < θ := lt_of_lt_of_le (sub_pos.mpr hr1) hθ1
  let w : ℂ := circleMap 0 r θ
  have hw_re : w.re = r * Real.cos θ := by
    simp [w, circleMap, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have hw_im : w.im = r * Real.sin θ := by
    simp [w, circleMap, Complex.exp_mul_I, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ2⟩
  have hnum : 1 ≤ ‖1 + w‖ := by
    calc (1 : ℝ) ≤ 1 + r * Real.cos θ := le_add_of_nonneg_right (mul_nonneg hr0.le hcos_nn)
      _ = (1 + w).re := by simp [hw_re]
      _ ≤ ‖1 + w‖ := Complex.re_le_norm (1 + w)
  have h1mcos_nn : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
  have h1mcos : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
    have hsin : |Real.sin (θ / 2)| ≤ θ / 2 := by
      calc |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
        _ = θ / 2 := abs_of_pos (half_pos hθ_pos)
    have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      have hsq : Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 := Real.cos_sq' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      linarith
    have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    linarith
  have hden_sq : ‖1 - w‖ ^ 2 ≤ (2 * θ) ^ 2 := by
    have hns : ‖1 - w‖ ^ 2 = (1 - r) ^ 2 + 2 * r * (1 - Real.cos θ) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hw_re, hw_im]
      have htrig := Real.sin_sq_add_cos_sq θ
      nlinarith [htrig]
    rw [hns]
    have h1mr_sq : (1 - r) ^ 2 ≤ θ ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hr1.le) hθ1 2
    have h2r : 2 * r * (1 - Real.cos θ) ≤ θ ^ 2 := by
      have hr_le : r ≤ 1 := hr1.le
      calc 2 * r * (1 - Real.cos θ) ≤ 2 * 1 * (θ ^ 2 / 2) := by gcongr
        _ = θ ^ 2 := by ring
    nlinarith
  have hden_pos : 0 < ‖1 - w‖ :=
    norm_pos_iff.mpr (one_sub_ne_zero_of_mem_ball (by simp [w, circleMap, abs_of_pos hr0, hr1]))
  have hden_le : ‖1 - w‖ ≤ 2 * θ := by
    nlinarith [sq_nonneg (2 * θ - ‖1 - w‖)]
  have hcay_norm : ‖cayleyLower y₀ w‖ = y₀ * ‖1 + w‖ / ‖1 - w‖ := by
    simp [cayleyLower, abs_of_pos hy₀, div_eq_mul_inv, mul_assoc]
  rw [hcay_norm]
  calc y₀ / (2 * θ)
      ≤ y₀ / ‖1 - w‖ := by gcongr
    _ = y₀ * 1 / ‖1 - w‖ := by rw [mul_one]
    _ ≤ y₀ * ‖1 + w‖ / ‖1 - w‖ := by gcongr

private lemma integral_max_log_ge {c δ : ℝ} (hc_pos : 0 < c) (hc_pi : c ≤ π / 2)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ c / 8) :
    c / 2 ≤ ∫ θ in δ..(π / 2), max (0 : ℝ) (Real.log (c / θ)) := by
  have hc_ge : δ ≤ c := by linarith
  have hcont : ContinuousOn (fun θ : ℝ ↦ max (0 : ℝ) (Real.log (c / θ))) (Set.Icc δ (π / 2)) := by
    refine continuousOn_const.sup ?_
    refine ContinuousOn.log (continuousOn_const.div continuousOn_id fun θ hθ ↦ ?_) fun θ hθ ↦ ?_
    · linarith [hθ.1]
    · exact (div_pos hc_pos (lt_of_lt_of_le hδ_pos hθ.1)).ne'
  have hint_sub : ∫ θ in δ..c, max (0 : ℝ) (Real.log (c / θ)) ≤
      ∫ θ in δ..(π / 2), max (0 : ℝ) (Real.log (c / θ)) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := δ) (b := c) (c := π / 2)
      ((hcont.mono (Set.Icc_subset_Icc_right hc_pi)).intervalIntegrable_of_Icc hc_ge)
      ((hcont.mono (Set.Icc_subset_Icc_left hc_ge)).intervalIntegrable_of_Icc hc_pi)
    have hnonneg : 0 ≤ ∫ θ in c..(π / 2), max (0 : ℝ) (Real.log (c / θ)) :=
      intervalIntegral.integral_nonneg hc_pi fun θ _ ↦ le_max_left 0 _
    linarith
  have heq_on : ∫ θ in δ..c, max (0 : ℝ) (Real.log (c / θ)) =
      ∫ θ in δ..c, (Real.log c - Real.log θ) := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le hc_ge] at hθ
    have hθ_pos : 0 < θ := lt_of_lt_of_le hδ_pos hθ.1
    rw [max_eq_right (Real.log_nonneg ((one_le_div hθ_pos).mpr hθ.2)),
      Real.log_div hc_pos.ne' hθ_pos.ne']
  have hint_eval : ∫ θ in δ..c, (Real.log c - Real.log θ) = c - δ * (1 + Real.log (c / δ)) := by
    have hint1 : IntervalIntegrable (fun _ : ℝ ↦ Real.log c) volume δ c := intervalIntegrable_const
    have hint2 : IntervalIntegrable Real.log volume δ c :=
      (Real.continuousOn_log.mono (fun θ hθ ↦ by
        rw [Set.uIcc_of_le hc_ge] at hθ; exact (lt_of_lt_of_le hδ_pos hθ.1).ne')).intervalIntegrable
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const, integral_log,
      smul_eq_mul, Real.log_div hc_pos.ne' hδ_pos.ne']
    ring
  have hrem_le : δ * (1 + Real.log (c / δ)) ≤ c / 2 := by
    let u : ℝ := c / δ
    have hu_pos : 0 < u := div_pos hc_pos hδ_pos
    have hu8 : 8 ≤ u := by
      dsimp [u]; rw [le_div_iff₀ hδ_pos]; linarith
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) * 2 := by norm_num
      rw [h4, Real.log_mul two_ne_zero two_ne_zero]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlogu : Real.log u ≤ 1 + u / 4 := by
      have hdecomp : u = 4 * (u / 4) := by ring
      have h1 := Real.log_le_sub_one_of_pos (div_pos hu_pos (by norm_num : (0 : ℝ) < 4))
      rw [hdecomp, Real.log_mul (by norm_num) (div_pos hu_pos (by norm_num)).ne']
      linarith
    have h1logu : 1 + Real.log u ≤ u / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1logu hδ_pos.le
    dsimp [u] at hmul
    rwa [show δ * (c / δ / 2) = c / 2 by field_simp [hδ_pos.ne']] at hmul
  linarith

private lemma exists_neg_imag_ne_zero_of_entire {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    {z₀ : ℂ} (hz₀ : H z₀ ≠ 0) :
    ∃ y₀ : ℝ, 0 < y₀ ∧ H (-(y₀ : ℂ) * Complex.I) ≠ 0 := by
  by_contra! hall
  have han : AnalyticOnNhd ℂ H Set.univ := hH.differentiableOn.analyticOnNhd isOpen_univ
  have hfreq : ∃ᶠ z in 𝓝[≠] (-Complex.I), H z = 0 := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    obtain ⟨W, hW_open, hmemW, hWV⟩ := hV
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hW_open.mem_nhds hmemW)
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    let y₀ : ℝ := 1 + δ
    have hy₀_pos : 0 < y₀ := by positivity
    let z : ℂ := -(y₀ : ℂ) * Complex.I
    have hz_ne : z ≠ -Complex.I := by
      intro heq
      have him := congr_arg Complex.im heq
      simp only [z, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero] at him
      linarith
    have hz_dist : dist z (-Complex.I) < ε := by
      rw [dist_eq_norm]
      have hsub : z - (-Complex.I) = -(δ : ℂ) * Complex.I := by dsimp [z, y₀]; push_cast; ring
      rw [hsub, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le,
        Complex.norm_I, mul_one]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    exact ⟨z, hWV ⟨hball hz_dist, hz_ne⟩, hall y₀ hy₀_pos⟩
  have hzero := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ (-Complex.I)) hfreq (Set.mem_univ z₀)
  exact hz₀ hzero

/-- Core Jensen step: an entire function bounded by `A * exp (-ω_N(‖z‖ / B))` in `{Im z ≤ 0}`
must vanish identically when `∑_k (weightQuot N (k + 1))⁻¹ = ∞`. -/
private lemma entire_eq_zero_of_lowerHalfPlane_assocWeight_bound {N : ℕ → ℝ}
    (hN : IsWeightSeq N) (hp : IsProperWeight N)
    (hdiv : ¬ Summable (fun k : ℕ ↦ (weightQuot N (k + 1))⁻¹))
    {H : ℂ → ℂ} (hH : Differentiable ℂ H) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hbd : ∀ z : ℂ, z.im ≤ 0 → z ≠ 0 → ‖H z‖ ≤ A * Real.exp (-assocWeight N (‖z‖ / B)))
    {z₀ : ℂ} (hz₀ : H z₀ ≠ 0) : False := by
  obtain ⟨y₀, hy₀, hHy₀⟩ := exists_neg_imag_ne_zero_of_entire hH hz₀
  let B' : ℝ := max B y₀
  have hB' : 0 < B' := lt_of_lt_of_le hy₀ (le_max_right _ _)
  have hB_le : B ≤ B' := le_max_left _ _
  have hy₀_le : y₀ ≤ B' := le_max_right _ _
  let G : ℂ → ℂ := fun w ↦ (A : ℂ)⁻¹ * H (cayleyLower y₀ w)
  have hG_an : AnalyticOnNhd ℂ G (ball 0 1) := by
    have hH_an : AnalyticOnNhd ℂ H Set.univ := hH.differentiableOn.analyticOnNhd isOpen_univ
    exact analyticOnNhd_const.mul
      (hH_an.comp (analyticOnNhd_cayleyLower y₀) (mapsTo_univ _ _))
  have hG0_ne : G 0 ≠ 0 :=
    mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hA.ne'))
      (by rwa [cayleyLower_zero])
  have hG_bound : ∀ w ∈ ball (0 : ℂ) 1,
      ‖G w‖ ≤ Real.exp (-assocWeight N (‖cayleyLower y₀ w‖ / B')) := by
    intro w hw
    have hc_im : (cayleyLower y₀ w).im ≤ 0 := (cayleyLower_im_neg hy₀ hw).le
    have hc_ne : cayleyLower y₀ w ≠ 0 := cayleyLower_ne_zero hy₀ hw
    have hc_pos : 0 < ‖cayleyLower y₀ w‖ := norm_pos_iff.mpr hc_ne
    have h1 := hbd (cayleyLower y₀ w) hc_im hc_ne
    have hmono : assocWeight N (‖cayleyLower y₀ w‖ / B') ≤
        assocWeight N (‖cayleyLower y₀ w‖ / B) :=
      hN.monotoneOn_assocWeight hp (div_pos hc_pos hB') (div_pos hc_pos hB)
        (div_le_div_of_nonneg_left hc_pos.le hB hB_le)
    rw [show ‖G w‖ = A⁻¹ * ‖H (cayleyLower y₀ w)‖ by
      simp [G, abs_of_pos hA]]
    calc A⁻¹ * ‖H (cayleyLower y₀ w)‖
        ≤ A⁻¹ * (A * Real.exp (-assocWeight N (‖cayleyLower y₀ w‖ / B))) :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hA).le
      _ = Real.exp (-assocWeight N (‖cayleyLower y₀ w‖ / B)) := inv_mul_cancel_left₀ hA.ne' _
      _ ≤ Real.exp (-assocWeight N (‖cayleyLower y₀ w‖ / B')) :=
          Real.exp_le_exp.mpr (neg_le_neg hmono)
  have hsum_bdd : ∀ K : ℕ, 1 ≤ K →
      ∑ k ∈ Finset.range K, (weightQuot N (k + 1))⁻¹ ≤
        (8 * π * B' / y₀) * (-Real.log ‖G 0‖) := by
    intro K _
    let c : ℕ → ℝ := fun k ↦ y₀ / (2 * B' * weightQuot N k)
    have hc_pos : ∀ k : ℕ, 0 < c k := fun k ↦
      div_pos hy₀ (mul_pos (mul_pos two_pos hB') (hN.weightQuot_pos k))
    have hq_ge1 : ∀ k ≥ 1, 1 ≤ weightQuot N k := fun k hk ↦ by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [weightQuot_succ, one_le_div (hN.pos m)]
      exact hN.2.1 (Nat.le_succ m)
    have hc_le_half : ∀ k ≥ 1, c k ≤ 1 / 2 := fun k hk ↦ by
      dsimp [c]
      rw [div_le_iff₀ (mul_pos (mul_pos two_pos hB') (hN.weightQuot_pos k))]
      have h1 : B' ≤ B' * weightQuot N k := le_mul_of_one_le_right hB'.le (hq_ge1 k hk)
      linarith
    have hc_le_pi2 : ∀ k ≥ 1, c k ≤ π / 2 := fun k hk ↦
      (hc_le_half k hk).trans (by linarith [Real.two_le_pi])
    have hc_anti : ∀ k ∈ Finset.Icc 1 K, c K ≤ c k := fun k hk ↦ by
      simp only [Finset.mem_Icc] at hk
      dsimp [c]
      exact div_le_div_of_nonneg_left hy₀.le
        (mul_pos (mul_pos two_pos hB') (hN.weightQuot_pos k))
        (mul_le_mul_of_nonneg_left (hN.weightQuot_mono hk.1 hk.2) (mul_pos two_pos hB').le)
    let δ : ℝ := min (c K / 8) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (div_pos (hc_pos K) (by norm_num)) (by norm_num)
    have hδ_lt1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    let r : ℝ := 1 - δ
    have hr0 : 0 < r := sub_pos.mpr hδ_lt1
    have hr1 : r < 1 := sub_lt_self 1 hδ_pos
    have h1mr : 1 - r = δ := by ring
    have hG_cb : AnalyticOnNhd ℂ G (closedBall 0 |r|) := by
      rw [abs_of_pos hr0]
      exact hG_an.mono (closedBall_subset_ball hr1)
    have hjensen := hG_cb.circleAverage_log_norm (R := r) hG0_ne
    have hdiv_nonneg :
        0 ≤ ∑ᶠ (u : ℂ),
          (MeromorphicOn.divisor G (closedBall 0 |r|) u : ℝ) * Real.log (r * ‖0 - u‖⁻¹) := by
      refine finsum_nonneg fun u ↦ ?_
      by_cases hu : u ∈ closedBall (0 : ℂ) |r|
      · have hord_nn : 0 ≤ (MeromorphicOn.divisor G (closedBall 0 |r|) u : ℝ) := by
          exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hG_cb u
        by_cases hdiv0 : MeromorphicOn.divisor G (closedBall 0 |r|) u = 0
        · rw [hdiv0]; simp
        · have hu_ne0 : u ≠ 0 := by
            intro hu0; subst hu0
            apply hdiv0
            rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hG_cb
                (mem_closedBall_self (abs_nonneg r)),
              (hG_cb 0 (mem_closedBall_self (abs_nonneg r))).analyticOrderAt_eq_zero.mpr hG0_ne]
            simp
          have hu_le : ‖u‖ ≤ r := by simpa [abs_of_pos hr0] using mem_closedBall_zero_iff.mp hu
          have hlog_nn : 0 ≤ Real.log (r * ‖(0 : ℂ) - u‖⁻¹) := by
            rw [zero_sub, norm_neg, ← div_eq_mul_inv]
            exact Real.log_nonneg ((one_le_div (norm_pos_iff.mpr hu_ne0)).mpr hu_le)
          exact mul_nonneg hord_nn hlog_nn
      · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
    have hint_log : IntervalIntegrable
        (fun θ ↦ Real.log ‖G (circleMap 0 r θ)‖) volume 0 (2 * π) :=
      (hG_cb.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
    have hint_neg_log : IntervalIntegrable
        (fun θ ↦ -Real.log ‖G (circleMap 0 r θ)‖) volume 0 (2 * π) := hint_log.neg
    have hcod_ball : ∀ᶠ z in codiscreteWithin (ball (0 : ℂ) 1), G z ≠ 0 :=
      (hG_an.eqOn_zero_or_eventually_ne_zero_of_preconnected
        (convex_ball (0 : ℂ) 1).isPreconnected).resolve_left fun hz0 ↦
          hG0_ne (hz0 (mem_ball_self zero_lt_one))
    have hsp_sub : sphere (0 : ℂ) |r| ⊆ ball (0 : ℂ) 1 := by
      rw [abs_of_pos hr0]; exact sphere_subset_closedBall.trans (closedBall_subset_ball hr1)
    have hcod_sp : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) |r|), G z ≠ 0 :=
      Filter.eventually_of_mem (codiscreteWithin_mono hsp_sub hcod_ball) fun _ h ↦ h
    have hae_ne : ∀ᵐ θ ∂(volume.restrict (Set.Icc 0 (2 * π))), G (circleMap 0 r θ) ≠ 0 :=
      ae_restrict_le_codiscreteWithin measurableSet_Icc
        (codiscreteWithin_mono (Set.subset_univ _) (circleMap_preimage_codiscrete hr0.ne' hcod_sp))
    have hae_nonneg : ∀ᵐ θ ∂(volume.restrict (Set.Icc 0 (2 * π))),
        (0 : ℝ) ≤ -Real.log ‖G (circleMap 0 r θ)‖ := by
      filter_upwards [hae_ne] with θ hθ_ne
      have hw_ball : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
        simp [circleMap, abs_of_pos hr0, hr1]
      have hGw_pos : 0 < ‖G (circleMap 0 r θ)‖ := norm_pos_iff.mpr hθ_ne
      have hcay_pos : 0 < ‖cayleyLower y₀ (circleMap 0 r θ)‖ / B' :=
        div_pos (norm_pos_iff.mpr (cayleyLower_ne_zero hy₀ hw_ball)) hB'
      have hle1 : ‖G (circleMap 0 r θ)‖ ≤ 1 :=
        (hG_bound _ hw_ball).trans (Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (hN.assocWeight_nonneg hp hcay_pos)))
      exact neg_nonneg.mpr (Real.log_nonpos hGw_pos.le hle1)
    have hδ_le_pi2 : δ ≤ π / 2 := (min_le_right _ _).trans (by linarith [Real.two_le_pi])
    have hpi2_le : π / 2 ≤ 2 * π := by linarith [Real.pi_pos]
    have hint_0_δ : IntervalIntegrable
        (fun θ ↦ -Real.log ‖G (circleMap 0 r θ)‖) volume 0 δ :=
      hint_neg_log.mono_set (by
        rw [Set.uIcc_of_le hδ_pos.le, Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
        exact Set.Icc_subset_Icc le_rfl (hδ_le_pi2.trans hpi2_le))
    have hint_δ_pi2 : IntervalIntegrable
        (fun θ ↦ -Real.log ‖G (circleMap 0 r θ)‖) volume δ (π / 2) :=
      hint_neg_log.mono_set (by
        rw [Set.uIcc_of_le hδ_le_pi2, Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
        exact Set.Icc_subset_Icc hδ_pos.le hpi2_le)
    have hint_pi2_2pi : IntervalIntegrable
        (fun θ ↦ -Real.log ‖G (circleMap 0 r θ)‖) volume (π / 2) (2 * π) :=
      hint_neg_log.mono_set (by
        rw [Set.uIcc_of_le hpi2_le, Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
        exact Set.Icc_subset_Icc (by positivity) le_rfl)
    have hnonneg_0_δ : 0 ≤ ∫ θ in (0 : ℝ)..δ, -Real.log ‖G (circleMap 0 r θ)‖ := by
      have hae_sub : (fun _ : ℝ ↦ (0 : ℝ)) ≤ᵐ[volume.restrict (Set.Icc 0 δ)]
          fun θ ↦ -Real.log ‖G (circleMap 0 r θ)‖ :=
        ae_mono (Measure.restrict_mono
          (Set.Icc_subset_Icc_right (hδ_le_pi2.trans hpi2_le)) le_rfl) hae_nonneg
      simpa using intervalIntegral.integral_mono_ae_restrict hδ_pos.le
        intervalIntegrable_const hint_0_δ hae_sub
    have hnonneg_pi2_2pi : 0 ≤ ∫ θ in (π / 2)..(2 * π), -Real.log ‖G (circleMap 0 r θ)‖ := by
      have hae_sub : (fun _ : ℝ ↦ (0 : ℝ)) ≤ᵐ[volume.restrict (Set.Icc (π / 2) (2 * π))]
          fun θ ↦ -Real.log ‖G (circleMap 0 r θ)‖ :=
        ae_mono (Measure.restrict_mono
          (Set.Icc_subset_Icc_left (by positivity)) le_rfl) hae_nonneg
      simpa using intervalIntegral.integral_mono_ae_restrict hpi2_le
        intervalIntegrable_const hint_pi2_2pi hae_sub
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hint_0_δ hint_δ_pi2
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_0_δ.trans hint_δ_pi2) hint_pi2_2pi
    have hsub_int : ∫ θ in δ..(π / 2), -Real.log ‖G (circleMap 0 r θ)‖ ≤
        ∫ θ in (0 : ℝ)..(2 * π), -Real.log ‖G (circleMap 0 r θ)‖ := by
      linarith
    have hterm_cont : ∀ k ∈ Finset.Icc 1 K,
        ContinuousOn (fun θ : ℝ ↦ max (0 : ℝ) (Real.log (c k / θ))) (Set.Icc δ (π / 2)) := by
      intro k _
      refine continuousOn_const.sup ?_
      refine ContinuousOn.log (continuousOn_const.div continuousOn_id fun θ hθ ↦ ?_) fun θ hθ ↦ ?_
      · linarith [hθ.1]
      · exact (div_pos (hc_pos k) (lt_of_lt_of_le hδ_pos hθ.1)).ne'
    have hsum_int : IntervalIntegrable
        (fun θ : ℝ ↦ ∑ k ∈ Finset.Icc 1 K, max (0 : ℝ) (Real.log (c k / θ)))
        volume δ (π / 2) :=
      (continuousOn_finsetSum _ hterm_cont).intervalIntegrable_of_Icc hδ_le_pi2
    have hae_dom :
        (fun θ : ℝ ↦ ∑ k ∈ Finset.Icc 1 K, max (0 : ℝ) (Real.log (c k / θ)))
          ≤ᵐ[volume.restrict (Set.Icc δ (π / 2))]
          fun θ ↦ -Real.log ‖G (circleMap 0 r θ)‖ := by
      have hae_ne_sub : ∀ᵐ θ ∂(volume.restrict (Set.Icc δ (π / 2))), G (circleMap 0 r θ) ≠ 0 :=
        ae_mono (Measure.restrict_mono (Set.Icc_subset_Icc hδ_pos.le hpi2_le) le_rfl) hae_ne
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      rw [ae_restrict_iff' measurableSet_Icc] at hae_ne_sub
      filter_upwards [hae_ne_sub] with θ hθ_ne hθ_mem
      have hθ_pos : 0 < θ := lt_of_lt_of_le hδ_pos hθ_mem.1
      have hw_ball : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
        simp [circleMap, abs_of_pos hr0, hr1]
      have hGw_pos : 0 < ‖G (circleMap 0 r θ)‖ := norm_pos_iff.mpr (hθ_ne hθ_mem)
      have hlog_le : Real.log ‖G (circleMap 0 r θ)‖ ≤
          -assocWeight N (‖cayleyLower y₀ (circleMap 0 r θ)‖ / B') := by
        have h := Real.log_le_log hGw_pos (hG_bound _ hw_ball)
        rwa [Real.log_exp] at h
      have hcay_ge : y₀ / (2 * B' * θ) ≤ ‖cayleyLower y₀ (circleMap 0 r θ)‖ / B' := by
        have h1 := norm_cayleyLower_ge hy₀ hr0 hr1 (by linarith [h1mr, hθ_mem.1]) hθ_mem.2
        calc y₀ / (2 * B' * θ) = (y₀ / (2 * θ)) / B' := by ring
          _ ≤ ‖cayleyLower y₀ (circleMap 0 r θ)‖ / B' :=
              div_le_div_of_nonneg_right h1 hB'.le
      have hyθ_pos : 0 < y₀ / (2 * B' * θ) := div_pos hy₀ (by positivity)
      have hcay_pos : 0 < ‖cayleyLower y₀ (circleMap 0 r θ)‖ / B' :=
        lt_of_lt_of_le hyθ_pos hcay_ge
      have hω_mono : assocWeight N (y₀ / (2 * B' * θ)) ≤
          assocWeight N (‖cayleyLower y₀ (circleMap 0 r θ)‖ / B') :=
        hN.monotoneOn_assocWeight hp hyθ_pos hcay_pos hcay_ge
      have hsum_le := sum_max_log_le_assocWeight hN hp K hyθ_pos
      have hck_eq : ∀ k : ℕ, y₀ / (2 * B' * θ) / weightQuot N k = c k / θ := fun k ↦ by
        dsimp [c]; ring
      simp_rw [hck_eq] at hsum_le
      linarith
    have hint_ge := intervalIntegral.integral_mono_ae_restrict hδ_le_pi2
      hsum_int hint_δ_pi2 hae_dom
    rw [intervalIntegral.integral_finsetSum (fun k hk ↦
      (hterm_cont k hk).intervalIntegrable_of_Icc hδ_le_pi2)] at hint_ge
    have hsum_c : ∑ k ∈ Finset.Icc 1 K, c k / 2 ≤
        ∑ k ∈ Finset.Icc 1 K, ∫ θ in δ..(π / 2), max (0 : ℝ) (Real.log (c k / θ)) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hδ_ck : δ ≤ c k / 8 :=
        (min_le_left _ _).trans (div_le_div_of_nonneg_right (hc_anti k hk) (by norm_num))
      exact integral_max_log_ge (hc_pos k) (hc_le_pi2 k hk1) hδ_pos hδ_ck
    have hjensen_le : ∫ θ in (0 : ℝ)..(2 * π), -Real.log ‖G (circleMap 0 r θ)‖ ≤
        2 * π * (-Real.log ‖G 0‖) := by
      have hcavg : Real.log ‖G 0‖ ≤ Real.circleAverage (fun z ↦ Real.log ‖G z‖) 0 r := by
        linarith [hjensen, hdiv_nonneg]
      rw [Real.circleAverage_def, smul_eq_mul] at hcavg
      have hmul := mul_le_mul_of_nonneg_left hcavg (by positivity : (0 : ℝ) ≤ 2 * π)
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0), one_mul] at hmul
      rw [intervalIntegral.integral_neg]
      linarith
    have htot_le : ∑ k ∈ Finset.Icc 1 K, c k / 2 ≤ 2 * π * (-Real.log ‖G 0‖) :=
      hsum_c.trans (hint_ge.trans (hsub_int.trans hjensen_le))
    have hreindex : ∑ k ∈ Finset.Icc 1 K, c k / 2 =
        (y₀ / (4 * B')) * ∑ k ∈ Finset.range K, (weightQuot N (k + 1))⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; simp only [Finset.mem_Icc] at hk
        rw [Nat.sub_add_cancel hk.1]; dsimp [c]; ring
    rw [hreindex] at htot_le
    have hpos_fac : 0 < y₀ / (4 * B') := div_pos hy₀ (by positivity)
    have hmul := mul_le_mul_of_nonneg_left htot_le (inv_pos.mpr hpos_fac).le
    rw [← mul_assoc, inv_mul_cancel₀ hpos_fac.ne', one_mul] at hmul
    calc ∑ k ∈ Finset.range K, (weightQuot N (k + 1))⁻¹
        ≤ (y₀ / (4 * B'))⁻¹ * (2 * π * -Real.log ‖G 0‖) := hmul
      _ = (8 * π * B' / y₀) * (-Real.log ‖G 0‖) := by field_simp [hy₀.ne', hB'.ne']; ring
  have htend := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun k ↦ inv_nonneg.mpr (hN.weightQuot_pos (k + 1)).le)).mp hdiv
  rcases eventually_atTop.mp
    (htend.eventually (eventually_gt_atTop ((8 * π * B' / y₀) * (-Real.log ‖G 0‖) + 1)))
    with ⟨K₀, hK₀⟩
  let K := max K₀ 1
  have hgt := hK₀ K (le_max_left _ _)
  have hle := hsum_bdd K (le_max_right _ _)
  linarith

/-- Quarter-step 1D vanishing: on `[0, 1]`, if `g ∈ C^∞([0, 1])` has `C^M` bounds and vanishes
to infinite order at `0`, then `g` vanishes on `[0, 1 / 4]`. -/
private lemma eq_zero_on_quarter_of_unit {M : ℕ → ℝ} (hM : IsWeightSeq M)
    (hqa : IsQuasianalyticWeight M) {A B : ℝ} {g : ℝ → ℝ}
    (hg_cd : ContDiffOn ℝ ∞ g (Set.Icc 0 1)) (hA : 0 < A) (hB : 0 < B)
    (hbd : ∀ k : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin k g (Set.Icc 0 1) s| ≤ A * B ^ k * (k.factorial : ℝ) * M k)
    (hzero : ∀ k : ℕ, iteratedDerivWithin k g (Set.Icc 0 1) 0 = 0) :
    ∀ u ∈ Set.Icc (0 : ℝ) (1 / 4), g u = 0 := by
  obtain ⟨hh_cd, hh0, hh1, hh_bd⟩ := quad_comp_properties hM hg_cd hA hB hbd hzero
  let h : ℝ → ℝ := g ∘ quadMap
  have hh_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, h t = 0 := by
    intro t₀ ht₀
    by_contra hne
    have hh_cont : ContinuousOn h (Set.Icc 0 1) := hh_cd.continuousOn
    have h0_val : h 0 = 0 := by simpa [h] using hh0 0
    have h1_val : h 1 = 0 := by simpa [h] using hh1 0
    obtain ⟨n₀, hn₀⟩ := exists_flTransform_ne_zero hh_cont h0_val h1_val ht₀ hne
    exact entire_eq_zero_of_lowerHalfPlane_assocWeight_bound
      (isWeightSeq_facWeight hM) (isProperWeight_facWeight hM)
      (not_summable_inv_weightQuot_facWeight hM hqa)
      (differentiable_flTransform hh_cont) hA (by positivity : 0 < 4 * max B 1)
      (fun z hz_im hz_ne ↦
        norm_flTransform_le_exp_neg_assocWeight hM hh_cd hh0 hh1 hA (by positivity)
          hh_bd hz_im hz_ne)
      hn₀
  intro u hu
  let s : ℝ := Real.sqrt (1 - 4 * u)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_le1 : s ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith [hu.1]
  have hs_sq : s ^ 2 = 1 - 4 * u := Real.sq_sqrt (by linarith [hu.2])
  let t : ℝ := (1 - s) / 2
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  have hqt : quadMap t = u := by
    rw [quadMap_def]; dsimp [t]; linear_combination -hs_sq / 4
  rw [← hqt]
  exact hh_zero t ht_mem

/-- **1D Carleman quasianalyticity theorem** (intrinsic `iteratedDerivWithin` form on `[a, b]`):
if `M` is a quasianalytic weight sequence, `f ∈ C^∞([a, b])` (`a < b`) satisfies
`|f^{(k)}(x)| ≤ A B^k k! M_k` on `[a, b]` and `f^{(k)}(a) = 0` for all `k : ℕ`, then `f = 0`
on `[a, b]`. -/
theorem eq_zero_on_Icc_of_iteratedDerivWithin_eq_zero {M : ℕ → ℝ} (hM : IsWeightSeq M)
    (hqa : IsQuasianalyticWeight M) {a b A B : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cd : ContDiffOn ℝ ∞ f (Set.Icc a b)) (hA : 0 < A) (hB : 0 < B)
    (hbd : ∀ k : ℕ, ∀ x ∈ Set.Icc a b,
      |iteratedDerivWithin k f (Set.Icc a b) x| ≤ A * B ^ k * (k.factorial : ℝ) * M k)
    (hzero : ∀ k : ℕ, iteratedDerivWithin k f (Set.Icc a b) a = 0) :
    ∀ x ∈ Set.Icc a b, f x = 0 := by
  have hudab : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have hstep : ∀ c ∈ Set.Ico a b,
      (∀ k : ℕ, iteratedDerivWithin k f (Set.Icc a b) c = 0) →
      ∀ x ∈ Set.Icc c (c + (b - c) / 4),
        ∀ k : ℕ, iteratedDerivWithin k f (Set.Icc a b) x = 0 := by
    intro c hc hcz
    let L : ℝ := b - c
    have hL : 0 < L := sub_pos.mpr hc.2
    let aff : ℝ → ℝ := fun s ↦ c + L * s
    have hφ_maps : MapsTo aff (Set.Icc 0 1) (Set.Icc a b) := fun s hs ↦
      ⟨by dsimp [aff, L]; nlinarith [hc.1, hs.1], by dsimp [aff, L]; nlinarith [hs.2]⟩
    let g : ℝ → ℝ := f ∘ aff
    have hg_cd : ContDiffOn ℝ ∞ g (Set.Icc 0 1) :=
      hf_cd.comp ((contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn.of_le le_top)
        hφ_maps
    have hg_deriv : ∀ (k : ℕ), ∀ s ∈ Set.Icc (0 : ℝ) 1,
        iteratedDerivWithin k g (Set.Icc 0 1) s =
          L ^ k * iteratedDerivWithin k f (Set.Icc a b) (aff s) := by
      intro k
      induction k with
      | zero => intro s _; simp [g]
      | succ k ih =>
        intro s hs
        rw [iteratedDerivWithin_succ]
        have hud01 : UniqueDiffWithinAt ℝ (Set.Icc 0 1) s := uniqueDiffOn_Icc zero_lt_one s hs
        have hcongr : derivWithin (iteratedDerivWithin k g (Set.Icc 0 1)) (Set.Icc 0 1) s =
            derivWithin (fun u ↦ L ^ k * iteratedDerivWithin k f (Set.Icc a b) (aff u))
              (Set.Icc 0 1) s :=
          derivWithin_congr (fun u hu ↦ ih u hu) (ih s hs)
        rw [hcongr]
        have hf_diff : HasDerivWithinAt (iteratedDerivWithin k f (Set.Icc a b))
            (iteratedDerivWithin (k + 1) f (Set.Icc a b) (aff s)) (Set.Icc a b) (aff s) := by
          rw [iteratedDerivWithin_succ]
          have hlt : ((k : ℕ) : WithTop ℕ∞) < ∞ :=
            WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _)
          exact (hf_cd.differentiableOn_iteratedDerivWithin hlt hudab
            (aff s) (hφ_maps hs)).hasDerivWithinAt
        have hφ_diff : HasDerivWithinAt aff L (Set.Icc 0 1) s := by
          have hd0 := ((hasDerivAt_id s).const_mul L).const_add c
          exact (hd0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).hasDerivWithinAt
            |>.congr_deriv (mul_one L)
        have hcomp : HasDerivWithinAt
            (fun u ↦ L ^ k * iteratedDerivWithin k f (Set.Icc a b) (aff u))
            (L ^ k * (iteratedDerivWithin (k + 1) f (Set.Icc a b) (aff s) * L))
            (Set.Icc 0 1) s :=
          ((hf_diff.comp s hφ_diff hφ_maps).const_mul (L ^ k)).congr (fun _ _ ↦ rfl) rfl
        rw [hcomp.derivWithin hud01, pow_succ]
        ring
    have hg_bd : ∀ k : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDerivWithin k g (Set.Icc 0 1) s| ≤
          A * (L * B) ^ k * (k.factorial : ℝ) * M k := by
      intro k s hs
      rw [hg_deriv k s hs, abs_mul, abs_of_pos (pow_pos hL k)]
      calc L ^ k * |iteratedDerivWithin k f (Set.Icc a b) (aff s)|
          ≤ L ^ k * (A * B ^ k * (k.factorial : ℝ) * M k) :=
            mul_le_mul_of_nonneg_left (hbd k (aff s) (hφ_maps hs)) (pow_nonneg hL.le k)
        _ = A * (L * B) ^ k * (k.factorial : ℝ) * M k := by rw [mul_pow]; ring
    have hg_zero : ∀ k : ℕ, iteratedDerivWithin k g (Set.Icc 0 1) 0 = 0 := by
      intro k; rw [hg_deriv k 0 ⟨le_rfl, zero_le_one⟩]; simp [aff, hcz k]
    have hg_quarter := eq_zero_on_quarter_of_unit hM hqa hg_cd hA (mul_pos hL hB) hg_bd hg_zero
    have hf_quarter : ∀ y ∈ Set.Icc c (c + L / 4), f y = 0 := by
      intro y hy
      let u : ℝ := (y - c) / L
      have hu : u ∈ Set.Icc (0 : ℝ) (1 / 4) :=
        ⟨div_nonneg (sub_nonneg.mpr hy.1) hL.le,
          (div_le_iff₀ hL).mpr (by linarith [hy.2])⟩
      have hφu : aff u = y := by dsimp [aff, u]; field_simp [hL.ne']; ring
      rw [← hφu]
      exact hg_quarter u hu
    have hsub_Icc : Set.Icc c (c + L / 4) ⊆ Set.Icc a b :=
      fun y hy ↦ ⟨hc.1.trans hy.1, by dsimp [L] at hy; linarith [hy.2]⟩
    have hiter_sub : ∀ k : ℕ, ∀ y ∈ Set.Icc c (c + L / 4),
        iteratedDerivWithin k f (Set.Icc a b) y = 0 := by
      intro k
      induction k with
      | zero => intro y hy; simpa using hf_quarter y hy
      | succ k ih =>
        have hopen_zero : ∀ y ∈ Set.Ioo c (c + L / 4),
            iteratedDerivWithin (k + 1) f (Set.Icc a b) y = 0 := by
          intro y hy
          rw [iteratedDerivWithin_succ]
          have hev : iteratedDerivWithin k f (Set.Icc a b) =ᶠ[𝓝[Set.Icc a b] y]
              fun _ ↦ (0 : ℝ) := by
            filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hy.1 hy.2)] with z hz
            exact ih z ⟨hz.1.le, hz.2.le⟩
          rw [hev.derivWithin_eq (ih y ⟨hy.1.le, hy.2.le⟩)]
          exact (hasDerivWithinAt_const y (Set.Icc a b) (0 : ℝ)).derivWithin
            (hudab y (hsub_Icc ⟨hy.1.le, hy.2.le⟩))
        intro y hy
        have hcont_k1 : ContinuousOn (iteratedDerivWithin (k + 1) f (Set.Icc a b))
            (Set.Icc c (c + L / 4)) :=
          (hf_cd.continuousOn_iteratedDerivWithin (by norm_cast; exact le_top) hudab).mono hsub_Icc
        have hclos : Set.Icc c (c + L / 4) = closure (Set.Ioo c (c + L / 4)) :=
          (closure_Ioo (by linarith : c ≠ c + L / 4)).symm
        have heq_on : EqOn (iteratedDerivWithin (k + 1) f (Set.Icc a b)) 0
            (Set.Icc c (c + L / 4)) := by
          rw [hclos]
          exact EqOn.of_subset_closure hopen_zero
            (by rw [← hclos]; exact hcont_k1) continuousOn_const
            subset_closure Subset.rfl
        exact heq_on hy
    exact fun x hx k ↦ hiter_sub k x hx
  let S : Set ℝ := {c ∈ Set.Icc a b |
    ∀ x ∈ Set.Icc a c, ∀ k : ℕ, iteratedDerivWithin k f (Set.Icc a b) x = 0}
  have haS : a ∈ S := ⟨⟨le_rfl, hab.le⟩, fun x hx k ↦ by
    have hxa : x = a := le_antisymm hx.2 hx.1
    subst hxa; exact hzero k⟩
  have hS_bdd : BddAbove S := ⟨b, fun c hc ↦ hc.1.2⟩
  let c₀ : ℝ := sSup S
  have hac₀ : a ≤ c₀ := le_csSup hS_bdd haS
  have hc₀b : c₀ ≤ b := csSup_le ⟨a, haS⟩ fun c hc ↦ hc.1.2
  have hc₀_mem : c₀ ∈ S := by
    refine ⟨⟨hac₀, hc₀b⟩, fun x hx k ↦ ?_⟩
    rcases lt_or_eq_of_le hx.2 with hlt | hx_eq
    · obtain ⟨c, hcS, hxc⟩ := exists_lt_of_lt_csSup ⟨a, haS⟩ hlt
      exact hcS.2 x ⟨hx.1, hxc.le⟩ k
    · rw [hx_eq]
      rcases eq_or_lt_of_le hac₀ with heq | hlt_ac₀
      · rw [← heq]; exact hzero k
      · have hzero_left : ∀ y ∈ Set.Ico a c₀,
            iteratedDerivWithin k f (Set.Icc a b) y = 0 := by
          intro y hy
          obtain ⟨c, hcS, hyc⟩ := exists_lt_of_lt_csSup ⟨a, haS⟩ hy.2
          exact hcS.2 y ⟨hy.1, hyc.le⟩ k
        have hcont_sub : ContinuousOn (iteratedDerivWithin k f (Set.Icc a b)) (Set.Icc a c₀) :=
          (hf_cd.continuousOn_iteratedDerivWithin (by norm_cast; exact le_top) hudab).mono
            (Set.Icc_subset_Icc_right hc₀b)
        have heq_on : EqOn (iteratedDerivWithin k f (Set.Icc a b)) 0 (Set.Icc a c₀) := by
          rw [← closure_Ico hlt_ac₀.ne]
          exact EqOn.of_subset_closure hzero_left
            (by rw [closure_Ico hlt_ac₀.ne]; exact hcont_sub) continuousOn_const
            subset_closure Subset.rfl
        exact heq_on ⟨hac₀, le_rfl⟩
  have hc₀_eq_b : c₀ = b := by
    by_contra hne
    have hlt : c₀ < b := lt_of_le_of_ne hc₀b hne
    have hprop := hstep c₀ ⟨hac₀, hlt⟩ (fun k ↦ hc₀_mem.2 c₀ ⟨hac₀, le_rfl⟩ k)
    let c₁ : ℝ := c₀ + (b - c₀) / 4
    have hc₁S : c₁ ∈ S := by
      refine ⟨⟨by dsimp [c₁]; linarith, by dsimp [c₁]; linarith⟩, fun x hx k ↦ ?_⟩
      by_cases hxc₀ : x ≤ c₀
      · exact hc₀_mem.2 x ⟨hx.1, hxc₀⟩ k
      · exact hprop x ⟨by linarith, hx.2⟩ k
    have hc₁_le : c₁ ≤ c₀ := le_csSup hS_bdd hc₁S
    dsimp [c₁] at hc₁_le
    linarith
  intro x hx
  simpa using hc₀_mem.2 x (hc₀_eq_b ▸ hx) 0

/-- **1D Carleman quasianalyticity theorem** (global `iteratedDeriv` form): if `M` is a
quasianalytic weight sequence, `f : ℝ → ℝ` is `C^∞` at every point of `[a, b]` (`a < b`),
satisfies `|iteratedDeriv k f x| ≤ A B^k k! M_k` on `[a, b]`, and `iteratedDeriv k f a = 0`
for all `k : ℕ`, then `f = 0` on `[a, b]`. -/
theorem eq_zero_on_Icc_of_iteratedDeriv_eq_zero {M : ℕ → ℝ} (hM : IsWeightSeq M)
    (hqa : IsQuasianalyticWeight M) {a b A B : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cd : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ ∞ f x) (hA : 0 < A) (hB : 0 < B)
    (hbd : ∀ k : ℕ, ∀ x ∈ Set.Icc a b,
      |iteratedDeriv k f x| ≤ A * B ^ k * (k.factorial : ℝ) * M k)
    (hzero : ∀ k : ℕ, iteratedDeriv k f a = 0) :
    ∀ x ∈ Set.Icc a b, f x = 0 := by
  have hud : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have heq_deriv : ∀ (k : ℕ), ∀ x ∈ Set.Icc a b,
      iteratedDerivWithin k f (Set.Icc a b) x = iteratedDeriv k f x := by
    intro k x hx
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv hud
        ((hf_cd x hx).of_le (by norm_cast; exact le_top)) hx]
  refine eq_zero_on_Icc_of_iteratedDerivWithin_eq_zero hM hqa hab
    (fun x hx ↦ (hf_cd x hx).contDiffWithinAt) hA hB
    (fun k x hx ↦ by rw [heq_deriv k x hx]; exact hbd k x hx)
    (fun k ↦ by rw [heq_deriv k a ⟨le_rfl, hab.le⟩]; exact hzero k)

end Carleman1D

/-! ### Multivariate Carleman quasianalyticity on connected open sets -/

section CarlemanMultivariate

private lemma iteratedDeriv_comp_one_dim {d : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f U) (x₀ v : Fin d → ℝ) :
    ∀ (k : ℕ) {t : ℝ}, x₀ + t • v ∈ U →
      iteratedDeriv k (fun s : ℝ ↦ f (x₀ + s • v)) t =
        iteratedFDeriv ℝ k f (x₀ + t • v) (fun _ ↦ v) := by
  let L : ℝ →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
  have hL_apply : ∀ s : ℝ, L s = s • v := fun _ ↦ rfl
  intro k t ht
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have hshift_eq : (fun s : ℝ ↦ f (x₀ + s • v)) = (fun w ↦ f (w + x₀)) ∘ L := by
    funext s; simp [hL_apply, add_comm]
  have hf_at : ContDiffAt ℝ ∞ f (L t + x₀) :=
    hf.contDiffAt (hU.mem_nhds (by simpa [hL_apply, add_comm] using ht))
  have hwb : ContDiffAt ℝ k (fun w ↦ f (w + x₀)) (L t) :=
    (hf_at.comp (L t) (contDiffAt_id.add contDiffAt_const)).of_le (by norm_cast; exact le_top)
  have hne : ((k : ℕ) : WithTop ℕ∞) ≠ ∞ :=
    fun hc ↦ ENat.natCast_ne_top _ (WithTop.coe_injective hc)
  obtain ⟨U₀, hU₀_nhds, hU₀_cd⟩ := hwb.contDiffOn (m := k) le_rfl (fun hc ↦ (hne hc).elim)
  obtain ⟨V₀, hVU₀, hV₀_open, hyV₀⟩ := _root_.mem_nhds_iff.mp hU₀_nhds
  have hW₀_open : IsOpen (L ⁻¹' V₀) := hV₀_open.preimage L.continuous
  have hyW₀ : t ∈ L ⁻¹' V₀ := hyV₀
  have hcomp_cd : ContDiffAt ℝ k ((fun w ↦ f (w + x₀)) ∘ L) t := hwb.comp t L.contDiff.contDiffAt
  have hchain : iteratedFDeriv ℝ k ((fun w ↦ f (w + x₀)) ∘ L) t =
      (iteratedFDeriv ℝ k (fun w ↦ f (w + x₀)) (L t)).compContinuousLinearMap (fun _ ↦ L) := by
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv hW₀_open.uniqueDiffOn hcomp_cd hyW₀,
      ← iteratedFDerivWithin_eq_iteratedFDeriv hV₀_open.uniqueDiffOn hwb hyV₀]
    exact L.iteratedFDerivWithin_comp_right (hU₀_cd.mono hVU₀) hV₀_open.uniqueDiffOn
      hW₀_open.uniqueDiffOn hyW₀ le_rfl
  rw [hshift_eq, hchain, iteratedFDeriv_comp_add_right k x₀,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hpt : L t + x₀ = x₀ + t • v := by simp [hL_apply, add_comm]
  rw [hpt]
  congr 1; funext _; simp [L]

/-- **`d`-dimensional Carleman quasianalyticity theorem**: if `M` is a quasianalytic weight
sequence, `U ⊆ Fin d → ℝ` is preconnected and open, `f ∈ C^M(U)`, and all partial derivatives
`∂^α f(x₀)` vanish at some `x₀ ∈ U`, then `f` vanishes identically on `U`. -/
theorem IsDenjoyCarlemanOn.eq_zero_of_forall_partialDerivVec_eq_zero {d : ℕ} {M : ℕ → ℝ}
    (hM : IsWeightSeq M) (hqa : IsQuasianalyticWeight M) {U : Set (Fin d → ℝ)}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U) {f : (Fin d → ℝ) → ℝ}
    (hf : IsDenjoyCarlemanOn M U f) {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ U)
    (hzero : ∀ α : MultiIndex d, _root_.partialDerivVec ℝ α f x₀ = 0) :
    ∀ x ∈ U, f x = 0 := by
  let Z : Set U := {p : U | ∀ α : MultiIndex d, _root_.partialDerivVec ℝ α f p.1 = 0}
  have hZ_closed : IsClosed Z := by
    have hZ_eq : Z = ⋂ α : MultiIndex d,
        (fun p : U ↦ _root_.partialDerivVec ℝ α f p.1) ⁻¹' {0} := by
      ext p; simp [Z]
    rw [hZ_eq]
    refine isClosed_iInter fun α ↦ isClosed_singleton.preimage ?_
    have hcont : ContinuousOn (_root_.partialDerivVec ℝ α f) U := fun y hy ↦
      (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin α.degree ↦ Fin d → ℝ) ℝ
        (fun k ↦ Pi.single (α.coordFun k) 1)).contDiff.of_le le_top).contDiffAt.comp y
        ((hf.1.contDiffAt (hU_open.mem_nhds hy)).iteratedFDeriv_right (m := 0)
          (by norm_cast; exact le_top))).continuousAt.continuousWithinAt
    exact hcont.comp_continuous continuous_subtype_val fun p ↦ p.2
  have hZ_open : IsOpen Z := by
    rw [Metric.isOpen_iff]
    intro p hp
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds p.2)
    have hr2 : 0 < r / 2 := half_pos hr
    refine ⟨r / 2, hr2, ?_⟩
    have hf_ball_zero : ∀ y ∈ ball p.1 (r / 2), f y = 0 := by
      intro y hy
      by_cases hyp : y = p.1
      · subst hyp; simpa using hp 0
      · let v : Fin d → ℝ := y - p.1
        let L : ℝ →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
        let Lpi : (Fin 1 → ℝ) →L[ℝ] (Fin d → ℝ) :=
          L.comp (ContinuousLinearMap.proj (0 : Fin 1))
        have hv_lt : ‖v‖ < r / 2 := by simpa [v, dist_eq_norm] using mem_ball.mp hy
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyp)
        let δ : ℝ := (r / 2) / ‖v‖
        have hδ_gt1 : 1 < δ := (one_lt_div hv_pos).mpr hv_lt
        have hmaps_open : MapsTo (fun u : Fin 1 → ℝ ↦ Lpi u + p.1)
            (ball (0 : Fin 1 → ℝ) δ) U := by
          intro u hu
          apply hball
          rw [mem_ball, dist_eq_norm]
          have hu_lt : |u 0| < δ := by
            simpa [Real.norm_eq_abs] using
              (norm_le_pi_norm u 0).trans_lt (mem_ball_zero_iff.mp hu)
          have hsub : Lpi u + p.1 - p.1 = u 0 • v := by ext j; simp [Lpi, L]
          rw [hsub, norm_smul, Real.norm_eq_abs]
          calc |u 0| * ‖v‖ < δ * ‖v‖ := mul_lt_mul_of_pos_right hu_lt hv_pos
            _ = r / 2 := div_mul_cancel₀ _ hv_pos.ne'
            _ < r := half_lt_self hr
        have hdc_1d : IsDenjoyCarlemanOn M (ball (0 : Fin 1 → ℝ) δ)
            (fun u : Fin 1 → ℝ ↦ f (Lpi u + p.1)) :=
          hf.comp_affine hM hU_open Lpi p.1 hmaps_open
        have hcb1_sub : closedBall (0 : Fin 1 → ℝ) 1 ⊆ ball (0 : Fin 1 → ℝ) δ :=
          closedBall_subset_ball hδ_gt1
        obtain ⟨A, B, hA, hB, hbd1⟩ :=
          hdc_1d.2 (closedBall 0 1) hcb1_sub (isCompact_closedBall 0 1)
        let ψ : ℝ → ℝ := fun t ↦ f (p.1 + t • v)
        have hψ_eq : ∀ t : ℝ, ψ t = (fun u : Fin 1 → ℝ ↦ f (Lpi u + p.1)) (fun _ ↦ t) :=
          fun t ↦ by
            have harg : p.1 + t • v = Lpi (fun _ ↦ t) + p.1 := by ext j; simp [Lpi, L, add_comm]
            dsimp [ψ]; rw [harg]
        have hψ_iter : ∀ (k : ℕ) {t : ℝ}, |t| < δ →
            iteratedDeriv k ψ t =
              _root_.partialDerivVec ℝ (fun _ : Fin 1 ↦ k)
                (fun u : Fin 1 → ℝ ↦ f (Lpi u + p.1)) (fun _ ↦ t) := by
          intro k t ht
          let P : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
          have hψ_comp : ψ = (fun u : Fin 1 → ℝ ↦ f (Lpi u + p.1)) ∘ P :=
            funext fun s ↦ hψ_eq s
          have ht_ball : P t ∈ ball (0 : Fin 1 → ℝ) δ := by
            rw [mem_ball_zero_iff, pi_norm_lt_iff (by linarith : 0 < δ)]
            intro _; simpa [P, Real.norm_eq_abs] using ht
          have hg_at : ContDiffAt ℝ k (fun u : Fin 1 → ℝ ↦ f (Lpi u + p.1)) (P t) :=
            (hdc_1d.1.contDiffAt (isOpen_ball.mem_nhds ht_ball)).of_le
              (by norm_cast; exact le_top)
          have hne : ((k : ℕ) : WithTop ℕ∞) ≠ ∞ :=
            fun hc ↦ ENat.natCast_ne_top _ (WithTop.coe_injective hc)
          obtain ⟨U₀, hU₀_nhds, hU₀_cd⟩ := hg_at.contDiffOn (m := k) le_rfl (fun hc ↦ (hne hc).elim)
          obtain ⟨V₀, hVU₀, hV₀_open, hyV₀⟩ := _root_.mem_nhds_iff.mp hU₀_nhds
          have hW₀_open : IsOpen (P ⁻¹' V₀) := hV₀_open.preimage P.continuous
          have hcomp_cd : ContDiffAt ℝ k (((fun u : Fin 1 → ℝ ↦ f (Lpi u + p.1)) ∘ P)) t :=
            hg_at.comp t P.contDiff.contDiffAt
          have hchain : iteratedFDeriv ℝ k ((fun u : Fin 1 → ℝ ↦ f (Lpi u + p.1)) ∘ P) t =
              (iteratedFDeriv ℝ k (fun u ↦ f (Lpi u + p.1)) (P t)).compContinuousLinearMap
                (fun _ ↦ P) := by
            rw [← iteratedFDerivWithin_eq_iteratedFDeriv hW₀_open.uniqueDiffOn hcomp_cd hyV₀,
              ← iteratedFDerivWithin_eq_iteratedFDeriv hV₀_open.uniqueDiffOn hg_at hyV₀]
            exact P.iteratedFDerivWithin_comp_right (hU₀_cd.mono hVU₀) hV₀_open.uniqueDiffOn
              hW₀_open.uniqueDiffOn hyV₀ le_rfl
          rw [iteratedDeriv_eq_iteratedFDeriv, hψ_comp, hchain,
            ContinuousMultilinearMap.compContinuousLinearMap_apply]
          have haux : ∀ (α : MultiIndex 1), α.degree = k →
              (iteratedFDeriv ℝ k (fun u ↦ f (Lpi u + p.1)) (P t)) (fun _ ↦ P 1) =
                _root_.partialDerivVec ℝ α (fun u ↦ f (Lpi u + p.1)) (fun _ ↦ t) := by
            intro α hdeg
            rw [partialDerivVec_def]
            subst hdeg
            have hPt : P t = (fun _ : Fin 1 ↦ t) := rfl
            rw [hPt]
            congr 1; funext j; ext i
            have hi : i = 0 := Subsingleton.elim i 0
            subst hi
            have hc0 : α.coordFun j = 0 := Subsingleton.elim _ 0
            rw [hc0]; simp [P]
          exact haux (fun _ ↦ k) (by simp [MultiIndex.degree_def])
        have hψ_zero : ∀ k : ℕ, iteratedDeriv k ψ 0 = 0 := by
          intro k
          rw [iteratedDeriv_comp_one_dim hU_open hf.1 p.1 v k (by simp)]
          simp only [zero_smul, add_zero]
          have hdecomp : (fun _ : Fin k ↦ v) =
              fun _ ↦ ∑ j : Fin d, v j • Pi.single j (1 : ℝ) := by
            funext _; ext j; simp [Finset.sum_apply, Pi.single_apply]
          rw [hdecomp, ContinuousMultilinearMap.map_sum_finset]
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
          have hbasis : ∀ {m : ℕ} (b : Fin m → Fin d),
              ∃ β : MultiIndex d, β.degree = m ∧
                ∀ {x : Fin d → ℝ}, ContDiffAt ℝ m f x →
                  iteratedFDeriv ℝ m f x (fun i ↦ Pi.single (b i) 1) =
                    _root_.partialDerivVec ℝ β f x := by
            intro m
            induction m with
            | zero => intro _; exact ⟨0, MultiIndex.degree_zero, fun {_} _ ↦ by
                rw [iteratedFDeriv_zero_apply, partialDerivVec_zero]⟩
            | succ m ih =>
              intro b
              obtain ⟨β', hdeg', hβ'⟩ := ih (b ∘ Fin.succ)
              refine ⟨Pi.single (b 0) 1 + β',
                by rw [MultiIndex.degree_add, MultiIndex.degree_single, hdeg', add_comm],
                fun {x} hfx ↦ ?_⟩
              have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) x :=
                (hfx.iteratedFDeriv_right (m := 1) (by norm_cast; omega)).differentiableAt
                  one_ne_zero
              rw [hdiff.iteratedFDeriv_succ_apply_left']
              have hne_i : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ ∞ :=
                fun hc ↦ ENat.natCast_ne_top _ (WithTop.coe_injective hc)
              let wv : Fin (m + 1) → Fin d → ℝ := fun i ↦ Pi.single (b i) (1 : ℝ)
              have hev : (fun z ↦ iteratedFDeriv ℝ m f z (Fin.tail wv)) =ᶠ[𝓝 x]
                  _root_.partialDerivVec ℝ β' f := by
                filter_upwards [hfx.eventually hne_i] with z hz
                exact hβ' (hz.of_le (by norm_cast; omega))
              change fderiv ℝ (fun z ↦ iteratedFDeriv ℝ m f z (Fin.tail wv)) x (wv 0) = _
              rw [hev.fderiv_eq, ← partialDerivVec_single_add (b 0) β' (by rwa [hdeg'])]
          obtain ⟨β, _, hβeq⟩ := hbasis a
          rw [hβeq ((hf.1.contDiffAt (hU_open.mem_nhds p.2)).of_le (by norm_cast; exact le_top)),
            hp β, mul_zero]
        have hψ_cd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ ψ t := by
          intro t ht
          have ht_ball : (fun _ : Fin 1 ↦ t) ∈ ball (0 : Fin 1 → ℝ) δ := by
            rw [mem_ball_zero_iff, pi_norm_lt_iff (by linarith : 0 < δ)]
            intro _
            rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
            exact ht.2.trans_lt hδ_gt1
          have hcomp_eq : ψ = (fun u : Fin 1 → ℝ ↦ f (Lpi u + p.1)) ∘ (fun s : ℝ ↦ fun _ ↦ s) :=
            funext hψ_eq
          rw [hcomp_eq]
          exact (hdc_1d.1.contDiffAt (isOpen_ball.mem_nhds ht_ball)).comp t
            ((contDiff_pi.mpr fun _ ↦ contDiff_id).of_le le_top).contDiffAt
        have hψ_bd : ∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
            |iteratedDeriv k ψ t| ≤ A * B ^ k * (k.factorial : ℝ) * M k := by
          intro k t ht
          have ht_lt : |t| < δ := by rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt hδ_gt1
          rw [hψ_iter k ht_lt]
          have ht_cb : (fun _ : Fin 1 ↦ t) ∈ closedBall (0 : Fin 1 → ℝ) 1 := by
            rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
            intro _; rw [Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2
          have hdeg_k : (MultiIndex.degree (fun _ : Fin 1 ↦ k)) = k := by
            simp [MultiIndex.degree_def]
          simpa [hdeg_k] using hbd1 (fun _ ↦ k) (fun _ ↦ t) ht_cb
        have h1d := eq_zero_on_Icc_of_iteratedDeriv_eq_zero hM hqa zero_lt_one
          hψ_cd hA hB hψ_bd hψ_zero 1 ⟨zero_le_one, le_rfl⟩
        simpa [ψ, v] using h1d
    intro q hq
    have hq_ball : q.1 ∈ ball p.1 (r / 2) := hq
    intro α
    have hev_zero : f =ᶠ[𝓝 q.1] 0 :=
      eventually_of_mem (isOpen_ball.mem_nhds hq_ball) fun z hz ↦ hf_ball_zero z hz
    rw [partialDerivVec_congr_of_eventuallyEq hev_zero α, partialDerivVec_zero_fun]
  have : PreconnectedSpace U := Subtype.preconnectedSpace hU_conn
  have hZ_clopen : IsClopen Z := ⟨hZ_closed, hZ_open⟩
  have hZ_univ : Z = Set.univ :=
    (isClopen_iff.mp hZ_clopen).resolve_left
      (Set.nonempty_iff_ne_empty.mp ⟨⟨x₀, hx₀⟩, hzero⟩)
  intro x hx
  have hxZ : (⟨x, hx⟩ : U) ∈ Z := by rw [hZ_univ]; trivial
  simpa using hxZ 0

/-- Germ-level Carleman quasianalyticity: if `M` is a quasianalytic weight sequence,
`IsDenjoyCarlemanAt M x₀ f`, and all partial derivatives `∂^α f(x₀) = 0`, then `f =ᶠ[𝓝 x₀] 0`. -/
theorem IsDenjoyCarlemanAt.eventuallyEq_zero_of_forall_partialDerivVec_eq_zero {d : ℕ}
    {M : ℕ → ℝ} (hM : IsWeightSeq M) (hqa : IsQuasianalyticWeight M) {x₀ : Fin d → ℝ}
    {f : (Fin d → ℝ) → ℝ} (hf : IsDenjoyCarlemanAt M x₀ f)
    (hzero : ∀ α : MultiIndex d, _root_.partialDerivVec ℝ α f x₀ = 0) :
    f =ᶠ[𝓝 x₀] 0 := by
  rcases hf with ⟨U, hU_nhds, _, hU_dc⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hf_ball := (hU_dc.mono hball).eq_zero_of_forall_partialDerivVec_eq_zero
    hM hqa isOpen_ball (convex_ball x₀ r).isPreconnected (mem_ball_self hr) hzero
  exact eventually_of_mem (ball_mem_nhds x₀ hr) hf_ball

end CarlemanMultivariate

end

end Ultradifferentiable
