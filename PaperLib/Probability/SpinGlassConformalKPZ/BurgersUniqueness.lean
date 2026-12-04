/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SpinGlassConformalKPZ.KPZSpaces

import PaperLib.Probability.SpinGlassConformalKPZ.BurgersTrace
import PaperLib.Probability.SpinGlassConformalKPZ.BurgersDoubling
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Kruzhkov Uniqueness for 1D Inviscid Burgers via Doubling of Variables

This module proves almost-everywhere uniqueness of bounded Kruzhkov entropy weak solutions of
$\partial_t \rho + \partial_u(\rho(1 - \rho)) = 0$ on $(0, \infty) \times \mathbb{R}$ with
prescribed measurable initial datum $\rho_0 : \mathbb{R} \to [0, 1]$.

## Main results

- `ProbabilityTheory.ae_eq_of_isKruzhkovEntropySolution`: any two Kruzhkov entropy weak solutions
  with the same initial density $\rho_0$ agree almost everywhere on $(0, \infty) \times \mathbb{R}$.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory


/-! ### 2. Kato Cone Estimate and Almost-Everywhere Uniqueness -/

section KatoConeUniqueness

private def katoConeCut (R₀ t u : ℝ) : ℝ :=
  (1 - Real.smoothTransition (u + t - R₀)) * (1 - Real.smoothTransition (-u + t - R₀))

private lemma katoConeCut_contDiff (R₀ : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ katoConeCut R₀ p.1 p.2) :=
  (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_snd.add contDiff_fst).sub contDiff_const))).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_snd.neg.add contDiff_fst).sub contDiff_const)))

private lemma katoConeCut_nonneg (R₀ t u : ℝ) : 0 ≤ katoConeCut R₀ t u :=
  mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))
    (sub_nonneg.mpr (Real.smoothTransition.le_one _))

private lemma katoConeCut_le_one (R₀ t u : ℝ) : katoConeCut R₀ t u ≤ 1 := by
  dsimp only [katoConeCut]
  have h1 : 1 - Real.smoothTransition (u + t - R₀) ≤ 1 := by
    linarith [Real.smoothTransition.nonneg (u + t - R₀)]
  have h2 : 1 - Real.smoothTransition (-u + t - R₀) ≤ 1 := by
    linarith [Real.smoothTransition.nonneg (-u + t - R₀)]
  have h3 := sub_nonneg.mpr (Real.smoothTransition.le_one (u + t - R₀))
  have h4 := sub_nonneg.mpr (Real.smoothTransition.le_one (-u + t - R₀))
  nlinarith

private lemma katoConeCut_eq_zero (R₀ : ℝ) {t u : ℝ} (ht : 0 ≤ t) (hu : R₀ + 1 ≤ |u|) :
    katoConeCut R₀ t u = 0 := by
  dsimp only [katoConeCut]
  rcases le_or_gt 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0] at hu
    rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ u + t - R₀), sub_self, zero_mul]
  · rw [abs_of_neg hu0] at hu
    rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ -u + t - R₀), sub_self, mul_zero]

private lemma hasDerivAt_katoConeCut_fst (R₀ t u : ℝ) :
    HasDerivAt (fun s ↦ katoConeCut R₀ s u)
      (-(st' (u + t - R₀) * (1 - Real.smoothTransition (-u + t - R₀)) +
        (1 - Real.smoothTransition (u + t - R₀)) * st' (-u + t - R₀))) t := by
  have hd1 : HasDerivAt (fun s ↦ 1 - Real.smoothTransition (u + s - R₀))
      (-st' (u + t - R₀)) t := by
    have ha' : HasDerivAt (fun s ↦ u + s - R₀) 1 t := ((hasDerivAt_id t).const_add u).sub_const R₀
    simpa [Function.comp_def] using ((hasDerivAt_st (u + t - R₀)).comp t ha').const_sub (1 : ℝ)
  have hd2 : HasDerivAt (fun s ↦ 1 - Real.smoothTransition (-u + s - R₀))
      (-st' (-u + t - R₀)) t := by
    have ha' : HasDerivAt (fun s ↦ -u + s - R₀) 1 t :=
      ((hasDerivAt_id t).const_add (-u)).sub_const R₀
    simpa [Function.comp_def] using ((hasDerivAt_st (-u + t - R₀)).comp t ha').const_sub (1 : ℝ)
  have hmul : HasDerivAt (fun s ↦ katoConeCut R₀ s u) _ t := hd1.mul hd2
  convert hmul using 1; ring

private lemma hasDerivAt_katoConeCut_snd (R₀ t u : ℝ) :
    HasDerivAt (fun v ↦ katoConeCut R₀ t v)
      (-(st' (u + t - R₀) * (1 - Real.smoothTransition (-u + t - R₀))) +
        (1 - Real.smoothTransition (u + t - R₀)) * st' (-u + t - R₀)) u := by
  have hd1 : HasDerivAt (fun v ↦ 1 - Real.smoothTransition (v + t - R₀))
      (-st' (u + t - R₀)) u := by
    have ha' : HasDerivAt (fun v ↦ v + t - R₀) 1 u := ((hasDerivAt_id u).add_const t).sub_const R₀
    simpa [Function.comp_def] using ((hasDerivAt_st (u + t - R₀)).comp u ha').const_sub (1 : ℝ)
  have hd2 : HasDerivAt (fun v ↦ 1 - Real.smoothTransition (-v + t - R₀))
      (st' (-u + t - R₀)) u := by
    have ha' : HasDerivAt (fun v ↦ -v + t - R₀) (-1) u :=
      ((hasDerivAt_id u).neg.add_const t).sub_const R₀
    simpa [Function.comp_def] using ((hasDerivAt_st (-u + t - R₀)).comp u ha').const_sub (1 : ℝ)
  have hmul : HasDerivAt (fun v ↦ katoConeCut R₀ t v) _ u := hd1.mul hd2
  convert hmul using 1; ring

private lemma katoConeCut_cone {R₀ t u r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Icc (0 : ℝ) 1) (hr₂ : r₂ ∈ Icc (0 : ℝ) 1) :
    |r₁ - r₂| * deriv (fun s ↦ katoConeCut R₀ s u) t +
      kruzhkovEntropyFlux r₁ r₂ * deriv (fun v ↦ katoConeCut R₀ t v) u ≤ 0 := by
  rw [(hasDerivAt_katoConeCut_fst R₀ t u).deriv, (hasDerivAt_katoConeCut_snd R₀ t u).deriv]
  have hq0 := abs_kruzhkovEntropyFlux_le hr₁ hr₂
  rw [abs_sub_comm] at hq0
  have hq := abs_le.mp hq0
  have ha1 : 0 ≤ st' (u + t - R₀) * (1 - Real.smoothTransition (-u + t - R₀)) :=
    mul_nonneg (st'_nonneg _) (sub_nonneg.mpr (Real.smoothTransition.le_one _))
  have ha2 : 0 ≤ (1 - Real.smoothTransition (u + t - R₀)) * st' (-u + t - R₀) :=
    mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _)) (st'_nonneg _)
  nlinarith

private lemma kato_cone_avg_le {ρ₀ : ℝ → ℝ} {ρ₁ ρ₂ : ℝ → ℝ → ℝ}
    (h₁ : IsKruzhkovEntropySolution ρ₀ ρ₁) (h₂ : IsKruzhkovEntropySolution ρ₀ ρ₂)
    {R₀ h T : ℝ} (hR₀_pos : 0 < R₀) (hh : 0 < h) (h3h : 3 * h < T) :
    (∫ s in Icc (0 : ℝ) 1, st' s * ∫ u : ℝ, |ρ₁ (T + h * s) u - ρ₂ (T + h * s) u| *
        katoConeCut R₀ (T + h * s) u) ≤
      (∫ t in Ioi (0 : ℝ), (1 / h) * st' ((t - h) / h) *
        ∫ u in Icc (-(R₀ + 1)) (R₀ + 1), |ρ₁ t u - ρ₀ u|) +
      (∫ t in Ioi (0 : ℝ), (1 / h) * st' ((t - h) / h) *
        ∫ u in Icc (-(R₀ + 1)) (R₀ + 1), |ρ₂ t u - ρ₀ u|) := by
  let F : ℝ → ℝ := fun t ↦ ∫ u : ℝ, |ρ₁ t u - ρ₂ t u| * katoConeCut R₀ t u
  have hF_m : Measurable F :=
    (((continuous_abs.measurable.comp (h₁.2.2.1.sub h₂.2.2.1)).mul
      (katoConeCut_contDiff R₀).continuous.measurable).stronglyMeasurable
    ).integral_prod_right.measurable
  have hF_nn : ∀ t : ℝ, 0 ≤ F t := fun t ↦
    integral_nonneg fun u ↦ mul_nonneg (abs_nonneg _) (katoConeCut_nonneg R₀ t u)
  have hF_bd : ∀ t : ℝ, 0 ≤ t → F t ≤ 2 * (R₀ + 1) := fun t ht ↦ by
    dsimp only [F]
    have hout : ∀ u ∉ Icc (-(R₀ + 1)) (R₀ + 1),
        |ρ₁ t u - ρ₂ t u| * katoConeCut R₀ t u = 0 := fun u hu ↦ by
      rw [katoConeCut_eq_zero R₀ ht (abs_gt_of_not_mem_Icc hu).le, mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (-(R₀ + 1)) (R₀ + 1))
      measure_Icc_lt_top (f := fun u ↦ |ρ₁ t u - ρ₂ t u| * katoConeCut R₀ t u) (C := (1 : ℝ))
      fun u _ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (katoConeCut_nonneg R₀ t u))]
        have hr1 := h₁.2.2.2.1 t u ht
        have hr2 := h₂.2.2.2.1 t u ht
        have hd : |ρ₁ t u - ρ₂ t u| ≤ 1 :=
          abs_le.mpr ⟨by linarith [hr1.1, hr2.2], by linarith [hr1.2, hr2.1]⟩
        nlinarith [katoConeCut_le_one R₀ t u, katoConeCut_nonneg R₀ t u]
    rw [Real.norm_eq_abs, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      at h1
    linarith [le_abs_self (∫ u in Icc (-(R₀ + 1)) (R₀ + 1), |ρ₁ t u - ρ₂ t u| * katoConeCut R₀ t u)]
  obtain ⟨Cs, hCs0, hst'_le⟩ := exists_st'_bound
  let α : ℝ → ℝ := fun t ↦
    Real.smoothTransition ((t - h) / h) * (1 - Real.smoothTransition ((t - T) / h))
  have hα_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const h)).mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const h)))
  have hα_nn : ∀ t : ℝ, 0 ≤ α t := fun t ↦
    mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (Real.smoothTransition.le_one _))
  have hα_low : ∀ t : ℝ, t ≤ h → α t = 0 := fun t ht ↦ by
    dsimp only [α]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le),
      zero_mul]
  have hα_high : ∀ t : ℝ, T + h ≤ t → α t = 0 := fun t ht ↦ by
    dsimp only [α]
    rw [Real.smoothTransition.one_of_one_le (x := (t - T) / h)
      ((le_div_iff₀ hh).mpr (by linarith)), sub_self, mul_zero]
  have hα_deriv : ∀ t : ℝ, HasDerivAt α
      ((1 / h) * st' ((t - h) / h) - (1 / h) * st' ((t - T) / h)) t := fun t ↦ by
    have hd1 : HasDerivAt (fun s ↦ Real.smoothTransition ((s - h) / h))
        ((1 / h) * st' ((t - h) / h)) t := by
      simpa [Function.comp_def, mul_comm] using
        (hasDerivAt_st ((t - h) / h)).comp t (((hasDerivAt_id t).sub_const h).div_const h)
    have hd2 : HasDerivAt (fun s ↦ 1 - Real.smoothTransition ((s - T) / h))
        (-((1 / h) * st' ((t - T) / h))) t := by
      simpa [Function.comp_def, mul_comm] using
        ((hasDerivAt_st ((t - T) / h)).comp t
          (((hasDerivAt_id t).sub_const T).div_const h)).const_sub (1 : ℝ)
    have hmul := hd1.mul hd2
    have hterm1 : (1 / h) * st' ((t - h) / h) * (1 - Real.smoothTransition ((t - T) / h)) =
        (1 / h) * st' ((t - h) / h) := by
      by_cases ht2 : t ≤ 2 * h
      · have hle : (t - T) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le
        rw [Real.smoothTransition.zero_of_nonpos hle, sub_zero, mul_one]
      · have hge : 1 ≤ (t - h) / h := (le_div_iff₀ hh).mpr (by linarith)
        rw [st'_eq_zero_of_one_le hge, mul_zero, zero_mul]
    have hterm2 : Real.smoothTransition ((t - h) / h) * (-((1 / h) * st' ((t - T) / h))) =
        -((1 / h) * st' ((t - T) / h)) := by
      by_cases htT : T ≤ t
      · have hge : 1 ≤ (t - h) / h := (le_div_iff₀ hh).mpr (by linarith)
        rw [Real.smoothTransition.one_of_one_le hge, one_mul]
      · have hle : (t - T) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le
        rw [st'_eq_zero_of_nonpos hle, mul_zero, neg_zero, mul_zero]
    convert hmul using 1
    rw [hterm1, hterm2]; ring
  let Φ : ℝ × ℝ → ℝ := fun p ↦ α p.1 * katoConeCut R₀ p.1 p.2
  have hΦ_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ :=
    (hα_cd.comp contDiff_fst).mul (katoConeCut_contDiff R₀)
  have hΦ_nn : ∀ p : ℝ × ℝ, 0 ≤ Φ p := fun p ↦
    mul_nonneg (hα_nn p.1) (katoConeCut_nonneg R₀ p.1 p.2)
  have hΦ_h : ∀ t u : ℝ, t ≤ h → Φ (t, u) = 0 := fun t u ht ↦ by
    dsimp only [Φ]; rw [hα_low t ht, zero_mul]
  have hΦ_supp : HasCompactSupport Φ := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := h) (b := T + h)).prod (isCompact_Icc (a := -(R₀ + 1)) (b := R₀ + 1)))
      fun p hp ↦ ?_
    by_contra hnot
    refine hp ?_
    dsimp only [Φ]
    by_cases ht : p.1 ∈ Icc h (T + h)
    · have hu : p.2 ∉ Icc (-(R₀ + 1)) (R₀ + 1) := fun hu' ↦ hnot ⟨ht, hu'⟩
      rw [katoConeCut_eq_zero R₀ (by linarith [ht.1]) (abs_gt_of_not_mem_Icc hu).le, mul_zero]
    · rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h1 | h1
      · rw [hα_low p.1 h1.le, zero_mul]
      · rw [hα_high p.1 h1.le, zero_mul]
  have hdoub := kruzhkov_doubled_ineq h₁ h₂ hΦ_cd hΦ_supp hΦ_nn hh hΦ_h
  have hΦt_eq : ∀ t u : ℝ, deriv (fun s ↦ Φ (s, u)) t =
      ((1 / h) * st' ((t - h) / h) - (1 / h) * st' ((t - T) / h)) * katoConeCut R₀ t u +
        α t * deriv (fun s ↦ katoConeCut R₀ s u) t := fun t u ↦ by
    have h1 : HasDerivAt (fun s ↦ katoConeCut R₀ s u)
        (deriv (fun s ↦ katoConeCut R₀ s u) t) t :=
      ((hasDerivAt_katoConeCut_fst R₀ t u).differentiableAt).hasDerivAt
    exact ((hα_deriv t).mul h1).deriv
  have hΦu_eq : ∀ t u : ℝ, deriv (fun v ↦ Φ (t, v)) u =
      α t * deriv (fun v ↦ katoConeCut R₀ t v) u := fun t u ↦ by
    have h1 : HasDerivAt (fun v ↦ katoConeCut R₀ t v)
        (deriv (fun v ↦ katoConeCut R₀ t v) u) u :=
      ((hasDerivAt_katoConeCut_snd R₀ t u).differentiableAt).hasDerivAt
    exact (h1.const_mul (α t)).deriv
  have hpt_cone : ∀ {t u : ℝ}, 0 < t →
      |ρ₁ t u - ρ₂ t u| * deriv (fun s ↦ Φ (s, u)) t +
        kruzhkovEntropyFlux (ρ₁ t u) (ρ₂ t u) * deriv (fun v ↦ Φ (t, v)) u ≤
      ((1 / h) * st' ((t - h) / h) - (1 / h) * st' ((t - T) / h)) *
        (|ρ₁ t u - ρ₂ t u| * katoConeCut R₀ t u) := fun {t u} ht ↦ by
    rw [hΦt_eq t u, hΦu_eq t u]
    have hcone := katoConeCut_cone (R₀ := R₀) (t := t) (u := u)
      (h₁.2.2.2.1 t u ht.le) (h₂.2.2.2.1 t u ht.le)
    have hmul := mul_nonpos_of_nonneg_of_nonpos (hα_nn t) hcone
    linarith
  have hΦt_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ Φ (s, p.2)) p.1) :=
    (contDiff_partial_fst hΦ_cd).continuous
  have hΦu_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun v ↦ Φ (p.1, v)) p.2) :=
    (contDiff_partial_snd hΦ_cd).continuous
  have hKΦ : IsCompact (Icc (0 : ℝ) (T + h + 1) ×ˢ Icc (-(R₀ + 2)) (R₀ + 2)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₁, hM₁⟩ := hKΦ.exists_bound_of_continuousOn hΦt_c.continuousOn
  obtain ⟨M₂, hM₂⟩ := hKΦ.exists_bound_of_continuousOn hΦu_c.continuousOn
  have hΦd_out : ∀ t u : ℝ, 0 < t → (T + h < t ∨ R₀ + 1 < |u|) →
      deriv (fun s ↦ Φ (s, u)) t = 0 ∧ deriv (fun v ↦ Φ (t, v)) u = 0 := fun t u ht hor ↦ by
    rw [hΦt_eq t u, hΦu_eq t u]
    rcases hor with ht' | hu'
    · have h1 : st' ((t - h) / h) = 0 :=
        st'_eq_zero_of_one_le ((le_div_iff₀ hh).mpr (by linarith))
      have h2 : st' ((t - T) / h) = 0 :=
        st'_eq_zero_of_one_le ((le_div_iff₀ hh).mpr (by linarith))
      simp [h1, h2, hα_high t ht'.le]
    · have hβ0 : katoConeCut R₀ t u = 0 := katoConeCut_eq_zero R₀ ht.le hu'.le
      have hdt0 : deriv (fun s ↦ katoConeCut R₀ s u) t = 0 := by
        have hev : (fun s ↦ katoConeCut R₀ s u) =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
          filter_upwards [lt_mem_nhds ht] with s hs
          exact katoConeCut_eq_zero R₀ hs.le hu'.le
        rw [hev.deriv_eq, deriv_const]
      have hdu0 : deriv (fun v ↦ katoConeCut R₀ t v) u = 0 := by
        have hev : (fun v ↦ katoConeCut R₀ t v) =ᶠ[nhds u] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Metric.ball_mem_nhds u (sub_pos.mpr hu')] with v hv
          have htri : |u| ≤ |v| + |v - u| := by
            have := abs_add_le v (u - v); rw [add_sub_cancel, abs_sub_comm] at this; exact this
          have hv' : |v - u| < |u| - (R₀ + 1) := by simpa [Real.dist_eq] using hv
          exact katoConeCut_eq_zero R₀ ht.le (by linarith)
        rw [hev.deriv_eq, deriv_const]
      simp [hβ0, hdt0, hdu0]
  have hinner1 : ∀ t : ℝ, 0 < t →
      Integrable (fun u : ℝ ↦ |ρ₁ t u - ρ₂ t u| * deriv (fun s ↦ Φ (s, u)) t) volume :=
    fun t ht ↦ by
      by_cases ht' : t ≤ T + h
      · refine integrable_of_bounded_support (isCompact_Icc (a := -(R₀ + 1)) (b := R₀ + 1))
          (max M₁ 0)
          (((continuous_abs.measurable.comp
              ((h₁.2.2.1.comp (measurable_const.prodMk measurable_id)).sub
                (h₂.2.2.1.comp (measurable_const.prodMk measurable_id)))).mul
            (hΦt_c.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
          (fun u ↦ by
            rw [abs_mul, abs_abs]
            have hr1 := h₁.2.2.2.1 t u ht.le
            have hr2 := h₂.2.2.2.1 t u ht.le
            have hd : |ρ₁ t u - ρ₂ t u| ≤ 1 :=
              abs_le.mpr ⟨by linarith [hr1.1, hr2.2], by linarith [hr1.2, hr2.1]⟩
            have hb : |deriv (fun s ↦ Φ (s, u)) t| ≤ max M₁ 0 := by
              by_cases hu : |u| ≤ R₀ + 1
              · have hbm := hM₁ (t, u) ⟨⟨ht.le, by linarith⟩,
                  ⟨by linarith [(abs_le.mp hu).1], by linarith [(abs_le.mp hu).2]⟩⟩
                rw [Real.norm_eq_abs] at hbm; exact hbm.trans (le_max_left _ _)
              · rw [(hΦd_out t u ht (Or.inr (not_le.mp hu))).1, abs_zero]; exact le_max_right _ _
            nlinarith [abs_nonneg (deriv (fun s ↦ Φ (s, u)) t)])
          fun u hu ↦ by
            rw [(hΦd_out t u ht (Or.inr (abs_gt_of_not_mem_Icc hu))).1, mul_zero]
      · have : (fun u : ℝ ↦ |ρ₁ t u - ρ₂ t u| * deriv (fun s ↦ Φ (s, u)) t) = fun _ ↦ 0 :=
          funext fun u ↦ by rw [(hΦd_out t u ht (Or.inl (not_le.mp ht'))).1, mul_zero]
        rw [this]; exact integrable_zero _ _ _
  have hinner2 : ∀ t : ℝ, 0 < t →
      Integrable (fun u : ℝ ↦
        kruzhkovEntropyFlux (ρ₁ t u) (ρ₂ t u) * deriv (fun v ↦ Φ (t, v)) u) volume :=
    fun t ht ↦ by
      by_cases ht' : t ≤ T + h
      · have hqm : Measurable (fun u : ℝ ↦ kruzhkovEntropyFlux (ρ₁ t u) (ρ₂ t u)) := by
          have : (fun u : ℝ ↦ kruzhkovEntropyFlux (ρ₁ t u) (ρ₂ t u)) =
              fun u ↦ if ρ₁ t u ≤ ρ₂ t u then tasepFlux (ρ₂ t u) - tasepFlux (ρ₁ t u)
                else tasepFlux (ρ₁ t u) - tasepFlux (ρ₂ t u) :=
            funext fun u ↦ kruzhkovEntropyFlux_def _ _
          rw [this]
          have hm1 : Measurable (fun u : ℝ ↦ ρ₁ t u) :=
            h₁.2.2.1.comp (measurable_const.prodMk measurable_id)
          have hm2 : Measurable (fun u : ℝ ↦ ρ₂ t u) :=
            h₂.2.2.1.comp (measurable_const.prodMk measurable_id)
          exact Measurable.ite (measurableSet_le hm1 hm2)
            ((hm2.mul (measurable_const.sub hm2)).sub (hm1.mul (measurable_const.sub hm1)))
            ((hm1.mul (measurable_const.sub hm1)).sub (hm2.mul (measurable_const.sub hm2)))
        refine integrable_of_bounded_support (isCompact_Icc (a := -(R₀ + 1)) (b := R₀ + 1))
          (max M₂ 0)
          ((hqm.mul (hΦu_c.measurable.comp
            (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
          (fun u ↦ by
            rw [abs_mul]
            have hr1 := h₁.2.2.2.1 t u ht.le
            have hr2 := h₂.2.2.2.1 t u ht.le
            have hq : |kruzhkovEntropyFlux (ρ₁ t u) (ρ₂ t u)| ≤ 1 :=
              (abs_kruzhkovEntropyFlux_le hr1 hr2).trans
                (abs_le.mpr ⟨by linarith [hr2.1, hr1.2], by linarith [hr2.2, hr1.1]⟩)
            have hb : |deriv (fun v ↦ Φ (t, v)) u| ≤ max M₂ 0 := by
              by_cases hu : |u| ≤ R₀ + 1
              · have hbm := hM₂ (t, u) ⟨⟨ht.le, by linarith⟩,
                  ⟨by linarith [(abs_le.mp hu).1], by linarith [(abs_le.mp hu).2]⟩⟩
                rw [Real.norm_eq_abs] at hbm; exact hbm.trans (le_max_left _ _)
              · rw [(hΦd_out t u ht (Or.inr (not_le.mp hu))).2, abs_zero]; exact le_max_right _ _
            nlinarith [abs_nonneg (deriv (fun v ↦ Φ (t, v)) u)])
          fun u hu ↦ by
            rw [(hΦd_out t u ht (Or.inr (abs_gt_of_not_mem_Icc hu))).2, mul_zero]
      · have : (fun u : ℝ ↦
            kruzhkovEntropyFlux (ρ₁ t u) (ρ₂ t u) * deriv (fun v ↦ Φ (t, v)) u) = fun _ ↦ 0 :=
          funext fun u ↦ by rw [(hΦd_out t u ht (Or.inl (not_le.mp ht'))).2, mul_zero]
        rw [this]; exact integrable_zero _ _ _
  have hinnerF : ∀ t : ℝ, 0 < t →
      Integrable (fun u : ℝ ↦ |ρ₁ t u - ρ₂ t u| * katoConeCut R₀ t u) volume :=
    fun t ht ↦ integrable_of_bounded_support (isCompact_Icc (a := -(R₀ + 1)) (b := R₀ + 1)) 1
      (((continuous_abs.measurable.comp
          ((h₁.2.2.1.comp (measurable_const.prodMk measurable_id)).sub
            (h₂.2.2.1.comp (measurable_const.prodMk measurable_id)))).mul
        ((katoConeCut_contDiff R₀).continuous.measurable.comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
      (fun u ↦ by
        rw [abs_mul, abs_abs, abs_of_nonneg (katoConeCut_nonneg R₀ t u)]
        have hr1 := h₁.2.2.2.1 t u ht.le
        have hr2 := h₂.2.2.2.1 t u ht.le
        have hd : |ρ₁ t u - ρ₂ t u| ≤ 1 :=
          abs_le.mpr ⟨by linarith [hr1.1, hr2.2], by linarith [hr1.2, hr2.1]⟩
        nlinarith [katoConeCut_le_one R₀ t u, katoConeCut_nonneg R₀ t u])
      fun u hu ↦ by rw [katoConeCut_eq_zero R₀ ht.le (abs_gt_of_not_mem_Icc hu).le, mul_zero]
  have hslice_le : ∀ t ∈ Ioi (0 : ℝ),
      (∫ u : ℝ, |ρ₁ t u - ρ₂ t u| * deriv (fun s ↦ Φ (s, u)) t) +
        (∫ u : ℝ, kruzhkovEntropyFlux (ρ₁ t u) (ρ₂ t u) * deriv (fun v ↦ Φ (t, v)) u) ≤
      ((1 / h) * st' ((t - h) / h) - (1 / h) * st' ((t - T) / h)) * F t := fun t ht ↦ by
    rw [← integral_add (hinner1 t ht) (hinner2 t ht), ← integral_const_mul]
    exact integral_mono ((hinner1 t ht).add (hinner2 t ht))
      ((hinnerF t ht).const_mul _) fun u ↦ hpt_cone ht
  have houter1 : IntegrableOn
      (fun t : ℝ ↦ ∫ u : ℝ, |ρ₁ t u - ρ₂ t u| * deriv (fun s ↦ Φ (s, u)) t)
      (Ioi 0) volume := by
    refine (integrable_of_bounded_support (isCompact_Icc (a := 0) (b := T + h))
      (2 * (R₀ + 1) * max M₁ 0) ?_ ?_ ?_).integrableOn
    · exact ((continuous_abs.measurable.comp (h₁.2.2.1.sub h₂.2.2.1)).mul
        hΦt_c.measurable).stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    · intro t
      by_cases ht : t ∈ Icc (0 : ℝ) (T + h)
      · by_cases ht0 : 0 < t
        · have hout : ∀ u ∉ Icc (-(R₀ + 1)) (R₀ + 1),
              |ρ₁ t u - ρ₂ t u| * deriv (fun s ↦ Φ (s, u)) t = 0 := fun u hu ↦ by
            rw [(hΦd_out t u ht0 (Or.inr (abs_gt_of_not_mem_Icc hu))).1, mul_zero]
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
          have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume)
            (s := Icc (-(R₀ + 1)) (R₀ + 1)) measure_Icc_lt_top
            (f := fun u ↦ |ρ₁ t u - ρ₂ t u| * deriv (fun s ↦ Φ (s, u)) t) (C := max M₁ 0)
            fun u hu ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_abs]
              have hr1 := h₁.2.2.2.1 t u ht0.le
              have hr2 := h₂.2.2.2.1 t u ht0.le
              have hd : |ρ₁ t u - ρ₂ t u| ≤ 1 :=
                abs_le.mpr ⟨by linarith [hr1.1, hr2.2], by linarith [hr1.2, hr2.1]⟩
              have hbm := hM₁ (t, u) ⟨⟨ht.1, by linarith [ht.2]⟩,
                ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
              rw [Real.norm_eq_abs] at hbm
              have hb : |deriv (fun s ↦ Φ (s, u)) t| ≤ max M₁ 0 := hbm.trans (le_max_left _ _)
              nlinarith [abs_nonneg (deriv (fun s ↦ Φ (s, u)) t)]
          rw [Real.norm_eq_abs, Measure.real_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith)] at h1
          linarith
        · have hz : ∀ u : ℝ, deriv (fun s ↦ Φ (s, u)) t = 0 := fun u ↦ by
            have hev : (fun s ↦ Φ (s, u)) =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
              filter_upwards [gt_mem_nhds (by linarith [not_lt.mp ht0] : t < h)] with s hs
              exact hΦ_h s u hs.le
            rw [hev.deriv_eq, deriv_const]
          simp only [hz, mul_zero, integral_zero, abs_zero]
          positivity
      · rw [mem_Icc, not_and_or, not_le, not_le] at ht
        have hz : ∀ u : ℝ, deriv (fun s ↦ Φ (s, u)) t = 0 := fun u ↦ by
          rcases ht with hlt | hgt
          · have hev : (fun s ↦ Φ (s, u)) =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
              filter_upwards [gt_mem_nhds (by linarith : t < h)] with s hs
              exact hΦ_h s u hs.le
            rw [hev.deriv_eq, deriv_const]
          · exact (hΦd_out t u (by linarith) (Or.inl hgt)).1
        simp only [hz, mul_zero, integral_zero, abs_zero]
        positivity
    · intro t ht
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      have hz : ∀ u : ℝ, deriv (fun s ↦ Φ (s, u)) t = 0 := fun u ↦ by
        rcases ht with hlt | hgt
        · have hev : (fun s ↦ Φ (s, u)) =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
            filter_upwards [gt_mem_nhds (by linarith : t < h)] with s hs
            exact hΦ_h s u hs.le
          rw [hev.deriv_eq, deriv_const]
        · exact (hΦd_out t u (by linarith) (Or.inl hgt)).1
      simp [hz]
  have houter2 : IntegrableOn
      (fun t : ℝ ↦ ∫ u : ℝ,
        kruzhkovEntropyFlux (ρ₁ t u) (ρ₂ t u) * deriv (fun v ↦ Φ (t, v)) u)
      (Ioi 0) volume := by
    have hqm : Measurable (fun p : ℝ × ℝ ↦ kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ p.1 p.2)) := by
      have : (fun p : ℝ × ℝ ↦ kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ p.1 p.2)) =
          fun p ↦ if ρ₁ p.1 p.2 ≤ ρ₂ p.1 p.2 then tasepFlux (ρ₂ p.1 p.2) - tasepFlux (ρ₁ p.1 p.2)
            else tasepFlux (ρ₁ p.1 p.2) - tasepFlux (ρ₂ p.1 p.2) :=
        funext fun p ↦ kruzhkovEntropyFlux_def _ _
      rw [this]
      exact Measurable.ite (measurableSet_le h₁.2.2.1 h₂.2.2.1)
        ((h₂.2.2.1.mul (measurable_const.sub h₂.2.2.1)).sub
          (h₁.2.2.1.mul (measurable_const.sub h₁.2.2.1)))
        ((h₁.2.2.1.mul (measurable_const.sub h₁.2.2.1)).sub
          (h₂.2.2.1.mul (measurable_const.sub h₂.2.2.1)))
    refine (integrable_of_bounded_support (isCompact_Icc (a := 0) (b := T + h))
      (2 * (R₀ + 1) * max M₂ 0)
      (hqm.mul hΦu_c.measurable).stronglyMeasurable.integral_prod_right.aestronglyMeasurable
      ?_ ?_).integrableOn
    · intro t
      by_cases ht : t ∈ Icc (0 : ℝ) (T + h)
      · by_cases ht0 : 0 < t
        · have hout : ∀ u ∉ Icc (-(R₀ + 1)) (R₀ + 1),
              kruzhkovEntropyFlux (ρ₁ t u) (ρ₂ t u) * deriv (fun v ↦ Φ (t, v)) u = 0 :=
            fun u hu ↦ by rw [(hΦd_out t u ht0 (Or.inr (abs_gt_of_not_mem_Icc hu))).2, mul_zero]
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
          have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume)
            (s := Icc (-(R₀ + 1)) (R₀ + 1)) measure_Icc_lt_top
            (f := fun u ↦ kruzhkovEntropyFlux (ρ₁ t u) (ρ₂ t u) * deriv (fun v ↦ Φ (t, v)) u)
            (C := max M₂ 0) fun u hu ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              have hr1 := h₁.2.2.2.1 t u ht0.le
              have hr2 := h₂.2.2.2.1 t u ht0.le
              have hq : |kruzhkovEntropyFlux (ρ₁ t u) (ρ₂ t u)| ≤ 1 :=
                (abs_kruzhkovEntropyFlux_le hr1 hr2).trans
                  (abs_le.mpr ⟨by linarith [hr2.1, hr1.2], by linarith [hr2.2, hr1.1]⟩)
              have hbm := hM₂ (t, u) ⟨⟨ht.1, by linarith [ht.2]⟩,
                ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
              rw [Real.norm_eq_abs] at hbm
              have hb : |deriv (fun v ↦ Φ (t, v)) u| ≤ max M₂ 0 := hbm.trans (le_max_left _ _)
              nlinarith [abs_nonneg (deriv (fun v ↦ Φ (t, v)) u)]
          rw [Real.norm_eq_abs, Measure.real_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith)] at h1
          linarith
        · have hz : ∀ u : ℝ, deriv (fun v ↦ Φ (t, v)) u = 0 := fun u ↦ by
            have heq : (fun v ↦ Φ (t, v)) = fun _ ↦ 0 := funext fun v ↦
              hΦ_h t v (by linarith [not_lt.mp ht0])
            rw [heq, deriv_const]
          simp only [hz, mul_zero, integral_zero, abs_zero]
          positivity
      · rw [mem_Icc, not_and_or, not_le, not_le] at ht
        have hz : ∀ u : ℝ, deriv (fun v ↦ Φ (t, v)) u = 0 := fun u ↦ by
          rcases ht with hlt | hgt
          · have heq : (fun v ↦ Φ (t, v)) = fun _ ↦ 0 := funext fun v ↦
              hΦ_h t v (by linarith)
            rw [heq, deriv_const]
          · exact (hΦd_out t u (by linarith) (Or.inl hgt)).2
        simp only [hz, mul_zero, integral_zero, abs_zero]
        positivity
    · intro t ht
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      have hz : ∀ u : ℝ, deriv (fun v ↦ Φ (t, v)) u = 0 := fun u ↦ by
        rcases ht with hlt | hgt
        · have heq : (fun v ↦ Φ (t, v)) = fun _ ↦ 0 := funext fun v ↦
            hΦ_h t v (by linarith)
          rw [heq, deriv_const]
        · exact (hΦd_out t u (by linarith) (Or.inl hgt)).2
      simp [hz]
  have hwF_int : ∀ c : ℝ, 0 < c → IntegrableOn
      (fun t : ℝ ↦ (1 / h) * st' ((t - c) / h) * F t) (Ioi 0) volume := fun c hc ↦ by
    refine (integrable_of_bounded_support (isCompact_Icc (a := c) (b := c + h))
      ((1 / h) * Cs * (2 * (R₀ + 1))) ?_ ?_ ?_).integrableOn
    · exact ((measurable_const.mul
          (contDiff_st'.continuous.measurable.comp
            ((measurable_id.sub measurable_const).div_const h))).mul hF_m).aestronglyMeasurable
    · intro t
      by_cases ht : t ∈ Icc c (c + h)
      · rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / h),
          abs_of_nonneg (st'_nonneg _), abs_of_nonneg (hF_nn t)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hst'_le _) (by positivity))
          (hF_bd t (by linarith [ht.1])) (hF_nn t) (by positivity)
      · rw [mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with hlt | hgt
        · rw [st'_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le),
            mul_zero, zero_mul, abs_zero]; positivity
        · rw [st'_eq_zero_of_one_le ((le_div_iff₀ hh).mpr (by linarith)),
            mul_zero, zero_mul, abs_zero]; positivity
    · intro t ht
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with hlt | hgt
      · rw [st'_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le),
          mul_zero, zero_mul]
      · rw [st'_eq_zero_of_one_le ((le_div_iff₀ hh).mpr (by linarith)), mul_zero, zero_mul]
  have hrhs_int : IntegrableOn
      (fun t : ℝ ↦ ((1 / h) * st' ((t - h) / h) - (1 / h) * st' ((t - T) / h)) * F t)
      (Ioi 0) volume := by
    refine ((hwF_int h hh).sub (hwF_int T (by linarith))).congr (ae_of_all _ fun t ↦ ?_)
    dsimp only [Pi.sub_apply]; ring
  have hstep := setIntegral_mono_on (houter1.add houter2) hrhs_int measurableSet_Ioi hslice_le
  simp only [Pi.add_apply] at hstep
  rw [integral_add houter1 houter2] at hstep
  have hrhs_eq : (∫ t in Ioi (0 : ℝ),
      ((1 / h) * st' ((t - h) / h) - (1 / h) * st' ((t - T) / h)) * F t) =
      (∫ t in Ioi (0 : ℝ), (1 / h) * st' ((t - h) / h) * F t) -
        (∫ t in Ioi (0 : ℝ), (1 / h) * st' ((t - T) / h) * F t) := by
    rw [← integral_sub (hwF_int h hh) (hwF_int T (by linarith))]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_; ring
  have hFT_le_Fh : (∫ t in Ioi (0 : ℝ), (1 / h) * st' ((t - T) / h) * F t) ≤
      ∫ t in Ioi (0 : ℝ), (1 / h) * st' ((t - h) / h) * F t := by linarith
  have hF_tri : ∀ t ∈ Ioi (0 : ℝ),
      F t ≤ (∫ u in Icc (-(R₀ + 1)) (R₀ + 1), |ρ₁ t u - ρ₀ u|) +
        (∫ u in Icc (-(R₀ + 1)) (R₀ + 1), |ρ₂ t u - ρ₀ u|) := fun t ht ↦ by
    dsimp only [F]
    have hout : ∀ u ∉ Icc (-(R₀ + 1)) (R₀ + 1),
        |ρ₁ t u - ρ₂ t u| * katoConeCut R₀ t u = 0 := fun u hu ↦ by
      rw [katoConeCut_eq_zero R₀ ht.le (abs_gt_of_not_mem_Icc hu).le, mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
    have hi1 : IntegrableOn (fun u ↦ |ρ₁ t u - ρ₀ u|) (Icc (-(R₀ + 1)) (R₀ + 1)) volume :=
      (integrableOn_const (C := 1) (hs := measure_Icc_lt_top.ne)).mono'
        (continuous_abs.measurable.comp
          ((h₁.2.2.1.comp (measurable_const.prodMk measurable_id)).sub h₁.1)).aestronglyMeasurable
        (ae_of_all _ fun u ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          exact abs_le.mpr ⟨by linarith [(h₁.2.2.2.1 t u ht.le).1, (h₁.2.1 u).2],
            by linarith [(h₁.2.2.2.1 t u ht.le).2, (h₁.2.1 u).1]⟩)
    have hi2 : IntegrableOn (fun u ↦ |ρ₂ t u - ρ₀ u|) (Icc (-(R₀ + 1)) (R₀ + 1)) volume :=
      (integrableOn_const (C := 1) (hs := measure_Icc_lt_top.ne)).mono'
        (continuous_abs.measurable.comp
          ((h₂.2.2.1.comp (measurable_const.prodMk measurable_id)).sub h₂.1)).aestronglyMeasurable
        (ae_of_all _ fun u ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          exact abs_le.mpr ⟨by linarith [(h₂.2.2.2.1 t u ht.le).1, (h₂.2.1 u).2],
            by linarith [(h₂.2.2.2.1 t u ht.le).2, (h₂.2.1 u).1]⟩)
    rw [← integral_add hi1 hi2]
    refine setIntegral_mono_on (hinnerF t ht).integrableOn (hi1.add hi2) measurableSet_Icc
      fun u _ ↦ ?_
    have h1 : |ρ₁ t u - ρ₂ t u| * katoConeCut R₀ t u ≤ |ρ₁ t u - ρ₂ t u| := by
      nlinarith [abs_nonneg (ρ₁ t u - ρ₂ t u), katoConeCut_le_one R₀ t u]
    have h2 : |ρ₁ t u - ρ₂ t u| ≤ |ρ₁ t u - ρ₀ u| + |ρ₂ t u - ρ₀ u| := by
      simpa [abs_sub_comm (ρ₀ u) (ρ₂ t u)] using abs_sub_le (ρ₁ t u) (ρ₀ u) (ρ₂ t u)
    linarith
  have hE_int : ∀ {ρ : ℝ → ℝ → ℝ}, IsKruzhkovEntropySolution ρ₀ ρ →
      IntegrableOn (fun t : ℝ ↦ (1 / h) * st' ((t - h) / h) *
        ∫ u in Icc (-(R₀ + 1)) (R₀ + 1), |ρ t u - ρ₀ u|) (Ioi 0) volume := fun {ρ} hsol ↦ by
    refine (integrable_of_bounded_support (isCompact_Icc (a := h) (b := 2 * h))
      ((1 / h) * Cs * (2 * (R₀ + 1))) ?_ ?_ ?_).integrableOn
    · have hsm : StronglyMeasurable (Function.uncurry fun t u : ℝ ↦ |ρ t u - ρ₀ u|) :=
        (continuous_abs.measurable.comp
          (hsol.2.2.1.sub (hsol.1.comp measurable_snd))).stronglyMeasurable
      exact ((measurable_const.mul
          (contDiff_st'.continuous.measurable.comp
            ((measurable_id.sub measurable_const).div_const h))).mul
        hsm.integral_prod_right.measurable).aestronglyMeasurable
    · intro t
      by_cases ht : t ∈ Icc h (2 * h)
      · rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / h),
          abs_of_nonneg (st'_nonneg _), abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
        have hiu : (∫ u in Icc (-(R₀ + 1)) (R₀ + 1), |ρ t u - ρ₀ u|) ≤ 2 * (R₀ + 1) := by
          have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume)
            (s := Icc (-(R₀ + 1)) (R₀ + 1)) measure_Icc_lt_top
            (f := fun u ↦ |ρ t u - ρ₀ u|) (C := (1 : ℝ)) fun u _ ↦ by
              rw [Real.norm_eq_abs, abs_abs]
              exact abs_le.mpr ⟨by linarith [(hsol.2.2.2.1 t u (by linarith [ht.1])).1, (hsol.2.1
                u).2],
                by linarith [(hsol.2.2.2.1 t u (by linarith [ht.1])).2, (hsol.2.1 u).1]⟩
          rw [Real.norm_eq_abs, Measure.real_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith)] at h1
          linarith [le_abs_self (∫ u in Icc (-(R₀ + 1)) (R₀ + 1), |ρ t u - ρ₀ u|)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hst'_le _) (by positivity))
          hiu (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)
      · rw [mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with hlt | hgt
        · rw [st'_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le),
            mul_zero, zero_mul, abs_zero]; positivity
        · rw [st'_eq_zero_of_one_le ((le_div_iff₀ hh).mpr (by linarith)),
            mul_zero, zero_mul, abs_zero]; positivity
    · intro t ht
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with hlt | hgt
      · rw [st'_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le),
          mul_zero, zero_mul]
      · rw [st'_eq_zero_of_one_le ((le_div_iff₀ hh).mpr (by linarith)), mul_zero, zero_mul]
  have hFh_le_E : (∫ t in Ioi (0 : ℝ), (1 / h) * st' ((t - h) / h) * F t) ≤
      (∫ t in Ioi (0 : ℝ), (1 / h) * st' ((t - h) / h) *
        ∫ u in Icc (-(R₀ + 1)) (R₀ + 1), |ρ₁ t u - ρ₀ u|) +
      (∫ t in Ioi (0 : ℝ), (1 / h) * st' ((t - h) / h) *
        ∫ u in Icc (-(R₀ + 1)) (R₀ + 1), |ρ₂ t u - ρ₀ u|) := by
    rw [← integral_add (hE_int h₁) (hE_int h₂)]
    refine setIntegral_mono_on (hwF_int h hh) ((hE_int h₁).add (hE_int h₂)) measurableSet_Ioi
      fun t ht ↦ ?_
    have hw : 0 ≤ (1 / h) * st' ((t - h) / h) := mul_nonneg (by positivity) (st'_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left (hF_tri t ht) hw
    linarith
  have hcov : (∫ s in Icc (0 : ℝ) 1, st' s * F (T + h * s)) =
      ∫ t in Ioi (0 : ℝ), (1 / h) * st' ((t - T) / h) * F t := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs ↦ by
          rw [mem_Icc, not_and_or, not_le, not_le] at hs
          rcases hs with h1 | h1
          · rw [st'_eq_zero_of_nonpos h1.le, zero_mul]
          · rw [st'_eq_zero_of_one_le h1.le, zero_mul]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht ↦ by
          rw [mem_Ioi, not_lt] at ht
          rw [st'_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le),
            mul_zero, zero_mul])]
    have h1 : (fun s : ℝ ↦ st' s * F (T + h * s)) =
        fun s ↦ st' ((h * s) / h) * F (T + h * s) :=
      funext fun s ↦ by rw [mul_div_cancel_left₀ s hh.ne']
    rw [h1, Measure.integral_comp_mul_left (fun x : ℝ ↦ st' (x / h) * F (T + x)) h]
    have h2 := integral_add_left_eq_self (μ := volume) (fun x : ℝ ↦ st' ((x - T) / h) * F x) T
    have h2' : (∫ x : ℝ, st' (x / h) * F (T + x)) = ∫ t : ℝ, st' ((t - T) / h) * F t := by
      rw [← h2]; congr 1; ext x; rw [add_sub_cancel_left]
    rw [h2', smul_eq_mul, abs_of_pos (inv_pos.mpr hh), ← integral_const_mul]
    congr 1; ext t; field_simp [hh.ne']
  change (∫ s in Icc (0 : ℝ) 1, st' s * F (T + h * s)) ≤ _
  linarith

private lemma kato_cone_interval_zero {ρ₀ : ℝ → ℝ} {ρ₁ ρ₂ : ℝ → ℝ → ℝ}
    (h₁ : IsKruzhkovEntropySolution ρ₀ ρ₁) (h₂ : IsKruzhkovEntropySolution ρ₀ ρ₂)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (N : ℕ) :
    ∫ t in Ioc a b, ∫ u in Icc (-(N : ℝ)) (N : ℝ), |ρ₁ t u - ρ₂ t u| = 0 := by
  set R₀ : ℝ := b + (N : ℝ) + 2
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hβ_one : ∀ t ∈ Icc a b, ∀ u ∈ Icc (-(N : ℝ)) (N : ℝ), katoConeCut R₀ t u = 1 :=
    fun t ht u hu ↦ by
      dsimp only [katoConeCut]
      rw [Real.smoothTransition.zero_of_nonpos (by dsimp only [R₀]; linarith [ht.2, hu.2]),
        Real.smoothTransition.zero_of_nonpos (by dsimp only [R₀]; linarith [ht.2, hu.1])]
      ring
  let F : ℝ → ℝ := fun t ↦ ∫ u : ℝ, |ρ₁ t u - ρ₂ t u| * katoConeCut R₀ t u
  have hF_m : Measurable F :=
    (((continuous_abs.measurable.comp (h₁.2.2.1.sub h₂.2.2.1)).mul
      (katoConeCut_contDiff R₀).continuous.measurable).stronglyMeasurable
    ).integral_prod_right.measurable
  have hF_nn : ∀ t : ℝ, 0 ≤ F t := fun t ↦
    integral_nonneg fun u ↦ mul_nonneg (abs_nonneg _) (katoConeCut_nonneg R₀ t u)
  have hF_bd : ∀ t : ℝ, 0 ≤ t → F t ≤ 2 * (R₀ + 1) := fun t ht ↦ by
    dsimp only [F]
    have hout : ∀ u ∉ Icc (-(R₀ + 1)) (R₀ + 1),
        |ρ₁ t u - ρ₂ t u| * katoConeCut R₀ t u = 0 := fun u hu ↦ by
      rw [katoConeCut_eq_zero R₀ ht (abs_gt_of_not_mem_Icc hu).le, mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (-(R₀ + 1)) (R₀ + 1))
      measure_Icc_lt_top (f := fun u ↦ |ρ₁ t u - ρ₂ t u| * katoConeCut R₀ t u) (C := (1 : ℝ))
      fun u _ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (katoConeCut_nonneg R₀ t u))]
        have hr1 := h₁.2.2.2.1 t u ht
        have hr2 := h₂.2.2.2.1 t u ht
        have hd : |ρ₁ t u - ρ₂ t u| ≤ 1 :=
          abs_le.mpr ⟨by linarith [hr1.1, hr2.2], by linarith [hr1.2, hr2.1]⟩
        nlinarith [katoConeCut_le_one R₀ t u, katoConeCut_nonneg R₀ t u]
    rw [Real.norm_eq_abs, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      at h1
    linarith [le_abs_self (∫ u in Icc (-(R₀ + 1)) (R₀ + 1), |ρ₁ t u - ρ₂ t u| * katoConeCut R₀ t u)]
  let E₁ : ℝ → ℝ := fun h ↦
    ∫ t in Ioi (0 : ℝ), (1 / h) * st' ((t - h) / h) *
      ∫ u in Icc (-(R₀ + 1)) (R₀ + 1), |ρ₁ t u - ρ₀ u|
  let E₂ : ℝ → ℝ := fun h ↦
    ∫ t in Ioi (0 : ℝ), (1 / h) * st' ((t - h) / h) *
      ∫ u in Icc (-(R₀ + 1)) (R₀ + 1), |ρ₂ t u - ρ₀ u|
  have hE1_lim : Tendsto E₁ (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    initial_trace_st' h₁ (by positivity : 0 < R₀ + 1)
  have hE2_lim : Tendsto E₂ (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    initial_trace_st' h₂ (by positivity : 0 < R₀ + 1)
  obtain ⟨Cs, hCs0, hst'_le⟩ := exists_st'_bound
  -- Step 2: Integrate over T ∈ Ioc a b and send h ↓ 0 to prove ∫ t in Ioc a b, F t = 0
  have hF_int_Ioc : ∀ {c d : ℝ}, 0 ≤ c → IntegrableOn F (Ioc c d) volume := fun {c d} hc ↦
    (integrableOn_const (C := 2 * (R₀ + 1)) (hs := measure_Ioc_lt_top.ne)).mono'
      hF_m.aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Real.norm_of_nonneg (hF_nn t)]; exact hF_bd t (by linarith [ht.1]))
  have hF_Ioc_zero : ∫ t in Ioc a b, F t = 0 := by
    have hnn : 0 ≤ ∫ t in Ioc a b, F t := setIntegral_nonneg measurableSet_Ioc fun t _ ↦ hF_nn t
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) hnn
    have hlim : Tendsto (fun h ↦ 2 * (R₀ + 1) * h + (b - a) * (E₁ h + E₂ h))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have h0 : Tendsto (fun h : ℝ ↦ 2 * (R₀ + 1) * h) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
          (tendsto_id (x := nhds (0 : ℝ)))).const_mul (2 * (R₀ + 1))
      simpa using h0.add ((hE1_lim.add hE2_lim).const_mul (b - a))
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
    set h : ℝ := min (min (a / 3) (b - a)) δ₀ / 2
    have hh_pos : 0 < h := half_pos (lt_min (lt_min (by positivity) (sub_pos.mpr hab)) hδ₀_pos)
    have hh_lt : h < min (min (a / 3) (b - a)) δ₀ :=
      half_lt_self (lt_min (lt_min (by positivity) (sub_pos.mpr hab)) hδ₀_pos)
    have hh_a3 : h < a / 3 := hh_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hh_ba : h < b - a := hh_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hh_δ₀ : h < δ₀ := hh_lt.trans_le (min_le_right _ _)
    have hprod_int : Integrable (Function.uncurry fun T s : ℝ ↦ st' s * F (T + h * s))
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
      rw [Measure.prod_restrict]
      have hfin : ((volume : Measure ℝ).prod (volume : Measure ℝ))
          (Ioc a b ×ˢ Icc (0 : ℝ) 1) < ∞ := by
        rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Icc_lt_top
      refine (integrableOn_const (C := Cs * (2 * (R₀ + 1))) (hs := hfin.ne)).mono'
        (((contDiff_st'.continuous.measurable.comp measurable_snd).mul
          (hF_m.comp (measurable_fst.add (measurable_const.mul
            measurable_snd)))).aestronglyMeasurable)
        ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Icc)] with p hp
      dsimp only [Function.uncurry]
      rw [Real.norm_of_nonneg (mul_nonneg (st'_nonneg _) (hF_nn _))]
      exact mul_le_mul (hst'_le _) (hF_bd _ (by nlinarith [hp.1.1, hp.2.1])) (hF_nn _) hCs0
    have hshift_le : ∀ s ∈ Icc (0 : ℝ) 1,
        (∫ t in Ioc a b, F t) ≤ 2 * (R₀ + 1) * h + ∫ T in Ioc a b, F (T + h * s) := fun s hs ↦ by
      have hshift : (∫ T in Ioc a b, F (T + h * s)) =
          ∫ x in Ioc (a + h * s) (b + h * s), F x := by
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        have h1 := integral_add_right_eq_self (μ := volume)
          (fun x : ℝ ↦ (Ioc (a + h * s) (b + h * s)).indicator F x) (h * s)
        rw [← h1]; congr 1; ext T
        by_cases hT : T ∈ Ioc a b
        · have hTs : T + h * s ∈ Ioc (a + h * s) (b + h * s) :=
            ⟨by linarith [hT.1], by linarith [hT.2]⟩
          simp only [Set.indicator, hT, hTs, ↓reduceIte]
        · have hTs : T + h * s ∉ Ioc (a + h * s) (b + h * s) := fun hm ↦
            hT ⟨by linarith [hm.1], by linarith [hm.2]⟩
          simp only [Set.indicator, hT, hTs, ↓reduceIte]
      have hsplit : Ioc a b = Ioc a (a + h * s) ∪ Ioc (a + h * s) b :=
        (Ioc_union_Ioc_eq_Ioc (by nlinarith [hs.1]) (by nlinarith [hs.2])).symm
      rw [hshift, hsplit, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hF_int_Ioc ha.le) (hF_int_Ioc (by nlinarith [hs.1]))]
      have hpart1 : (∫ t in Ioc a (a + h * s), F t) ≤ 2 * (R₀ + 1) * h := by
        have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc a (a + h * s))
          measure_Ioc_lt_top (f := F) (C := 2 * (R₀ + 1)) fun t ht ↦ by
            rw [Real.norm_of_nonneg (hF_nn t)]; exact hF_bd t (by linarith [ht.1])
        rw [Real.norm_eq_abs, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by nlinarith [hs.1])] at h1
        have h2 : (a + h * s - a) * (2 * (R₀ + 1)) ≤ 2 * (R₀ + 1) * h := by
          have hhs : h * s ≤ h := by nlinarith [hs.2, hh_pos]
          nlinarith [hR₀_pos]
        linarith [le_abs_self (∫ t in Ioc a (a + h * s), F t)]
      have hpart2 : (∫ t in Ioc (a + h * s) b, F t) ≤ ∫ t in Ioc (a + h * s) (b + h * s), F t :=
        setIntegral_mono_set (hF_int_Ioc (by nlinarith [hs.1])) (ae_of_all _ hF_nn)
          (Eventually.of_forall fun x hx ↦ ⟨hx.1, by nlinarith [hx.2, hs.1]⟩)
      linarith
    have hst_one : ∫ s in Icc (0 : ℝ) 1, st' s = 1 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        integral_st'_Icc]
    have hst_int : IntegrableOn st' (Icc (0 : ℝ) 1) volume :=
      contDiff_st'.continuous.continuousOn.integrableOn_Icc
    have hstep1 : (∫ t in Ioc a b, F t) ≤
        2 * (R₀ + 1) * h + ∫ s in Icc (0 : ℝ) 1, ∫ T in Ioc a b, st' s * F (T + h * s) := by
      have hl := hst_int.const_mul (∫ t in Ioc a b, F t)
      have hprod_r : IntegrableOn (fun s : ℝ ↦ ∫ T in Ioc a b, st' s * F (T + h * s))
          (Icc (0 : ℝ) 1) volume := hprod_int.integral_prod_right
      have hr : IntegrableOn (fun s : ℝ ↦
          st' s * (2 * (R₀ + 1) * h) + ∫ T in Ioc a b, st' s * F (T + h * s))
          (Icc (0 : ℝ) 1) volume :=
        (hst_int.mul_const _).add hprod_r
      have hm := setIntegral_mono_on hl hr measurableSet_Icc fun s hs ↦ by
        have h1 := mul_le_mul_of_nonneg_left (hshift_le s hs) (st'_nonneg s)
        rw [mul_add, ← integral_const_mul (st' s) (fun T ↦ F (T + h * s))] at h1
        linarith
      rw [integral_const_mul, hst_one, mul_one,
        integral_add (hst_int.mul_const _) hprod_r,
        integral_mul_const, hst_one, one_mul] at hm
      exact hm
    have hstep2 : (∫ s in Icc (0 : ℝ) 1, ∫ T in Ioc a b, st' s * F (T + h * s)) ≤
        (b - a) * (E₁ h + E₂ h) := by
      rw [← MeasureTheory.integral_integral_swap hprod_int]
      have h1 := setIntegral_mono_on hprod_int.integral_prod_left
        (integrableOn_const (C := E₁ h + E₂ h) (hs := measure_Ioc_lt_top.ne))
        measurableSet_Ioc fun T hT ↦
          kato_cone_avg_le h₁ h₂ hR₀_pos hh_pos (by linarith [hT.1])
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith)] at h1
      exact h1
    have hlim_bd : 2 * (R₀ + 1) * h + (b - a) * (E₁ h + E₂ h) < ε := by
      have h1 := hδ₀ hh_pos (by
        simpa [dist_zero_right, Real.norm_eq_abs, abs_of_pos hh_pos] using hh_δ₀)
      rw [dist_zero_right, Real.norm_eq_abs] at h1
      exact (le_abs_self _).trans_lt h1
    linarith
  have hle_F : ∀ t ∈ Ioc a b, (∫ u in Icc (-(N : ℝ)) (N : ℝ), |ρ₁ t u - ρ₂ t u|) ≤ F t :=
    fun t ht ↦ by
      dsimp only [F]
      have hsub : (∫ u in Icc (-(N : ℝ)) (N : ℝ), |ρ₁ t u - ρ₂ t u|) =
          ∫ u in Icc (-(N : ℝ)) (N : ℝ), |ρ₁ t u - ρ₂ t u| * katoConeCut R₀ t u :=
        setIntegral_congr_fun measurableSet_Icc fun u hu ↦ by
          rw [hβ_one t ⟨ht.1.le, ht.2⟩ u hu, mul_one]
      rw [hsub]
      refine setIntegral_le_integral ?_
        (ae_of_all _ fun u ↦ mul_nonneg (abs_nonneg _) (katoConeCut_nonneg R₀ t u))
      exact integrable_of_bounded_support (isCompact_Icc (a := -(R₀ + 1)) (b := R₀ + 1)) 1
        (((continuous_abs.measurable.comp
            ((h₁.2.2.1.comp (measurable_const.prodMk measurable_id)).sub
              (h₂.2.2.1.comp (measurable_const.prodMk measurable_id)))).mul
          ((katoConeCut_contDiff R₀).continuous.measurable.comp
            (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
        (fun u ↦ by
          rw [abs_mul, abs_abs, abs_of_nonneg (katoConeCut_nonneg R₀ t u)]
          have hr1 := h₁.2.2.2.1 t u (by linarith [ht.1])
          have hr2 := h₂.2.2.2.1 t u (by linarith [ht.1])
          have hd : |ρ₁ t u - ρ₂ t u| ≤ 1 :=
            abs_le.mpr ⟨by linarith [hr1.1, hr2.2], by linarith [hr1.2, hr2.1]⟩
          nlinarith [katoConeCut_le_one R₀ t u, katoConeCut_nonneg R₀ t u])
        fun u hu ↦ by
          rw [katoConeCut_eq_zero R₀ (by linarith [ht.1]) (abs_gt_of_not_mem_Icc hu).le, mul_zero]
  have hL_int : IntegrableOn
      (fun t : ℝ ↦ ∫ u in Icc (-(N : ℝ)) (N : ℝ), |ρ₁ t u - ρ₂ t u|) (Ioc a b) volume := by
    refine (integrableOn_const (C := 2 * (N : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
    · have hsm : StronglyMeasurable (Function.uncurry fun t u : ℝ ↦ |ρ₁ t u - ρ₂ t u|) :=
        (continuous_abs.measurable.comp (h₁.2.2.1.sub h₂.2.2.1)).stronglyMeasurable
      exact hsm.integral_prod_right.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
      have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume)
        (s := Icc (-(N : ℝ)) (N : ℝ)) measure_Icc_lt_top
        (f := fun u ↦ |ρ₁ t u - ρ₂ t u|) (C := (1 : ℝ)) fun u _ ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          exact abs_le.mpr ⟨by linarith [(h₁.2.2.2.1 t u (by linarith [ht.1])).1,
              (h₂.2.2.2.1 t u (by linarith [ht.1])).2],
            by linarith [(h₁.2.2.2.1 t u (by linarith [ht.1])).2,
              (h₂.2.2.2.1 t u (by linarith [ht.1])).1]⟩
      rw [Real.norm_eq_abs, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith [Nat.cast_nonneg (α := ℝ) N])] at h1
      linarith [le_abs_self (∫ u in Icc (-(N : ℝ)) (N : ℝ), |ρ₁ t u - ρ₂ t u|)]
  have hle : (∫ t in Ioc a b, ∫ u in Icc (-(N : ℝ)) (N : ℝ), |ρ₁ t u - ρ₂ t u|) ≤ 0 := by
    rw [← hF_Ioc_zero]
    exact setIntegral_mono_on hL_int (hF_int_Ioc ha.le) measurableSet_Ioc hle_F
  exact le_antisymm hle (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
    integral_nonneg fun _ ↦ abs_nonneg _)

/-- Any two Kruzhkov entropy weak solutions of the 1D Burgers equation with the same measurable
initial density $\rho_0 : \mathbb{R} \to [0, 1]$ agree almost everywhere on
$(0, \infty) \times \mathbb{R}$. -/
theorem ae_eq_of_isKruzhkovEntropySolution {ρ₀ : ℝ → ℝ} {ρ₁ ρ₂ : ℝ → ℝ → ℝ}
    (h₁ : IsKruzhkovEntropySolution ρ₀ ρ₁) (h₂ : IsKruzhkovEntropySolution ρ₀ ρ₂) :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ))).prod volume, ρ₁ p.1 p.2 = ρ₂ p.1 p.2 := by
  have hmeas : ((volume.restrict (Ioi (0 : ℝ))).prod volume : Measure (ℝ × ℝ)) =
      (volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ univ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [hmeas, ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)]
  let S : ℕ → Set (ℝ × ℝ) := fun n ↦
    Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 2) ×ˢ Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)
  have hS_null : ∀ n : ℕ, volume {p : ℝ × ℝ | p ∈ S n ∧ ρ₁ p.1 p.2 ≠ ρ₂ p.1 p.2} = 0 := fun n ↦ by
    have ha : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hab : 1 / ((n : ℝ) + 1) < (n : ℝ) + 2 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
      linarith
    have hzero := kato_cone_interval_zero h₁ h₂ ha hab (n + 1)
    have hS_fin : (volume : Measure (ℝ × ℝ)) (S n) < ∞ := by
      dsimp only [S]; rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Icc_lt_top
    have hInt : Integrable (fun p : ℝ × ℝ ↦ |ρ₁ p.1 p.2 - ρ₂ p.1 p.2|)
        ((volume.restrict (Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 2))).prod
          (volume.restrict (Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      refine (integrableOn_const (C := 1) (hs := hS_fin.ne)).mono'
        (continuous_abs.measurable.comp (h₁.2.2.1.sub h₂.2.2.1)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Icc)] with p hp
      rw [Real.norm_eq_abs, abs_abs]
      have hr1 := h₁.2.2.2.1 p.1 p.2 (by linarith [hp.1.1])
      have hr2 := h₂.2.2.2.1 p.1 p.2 (by linarith [hp.1.1])
      exact abs_le.mpr ⟨by linarith [hr1.1, hr2.2], by linarith [hr1.2, hr2.1]⟩
    have hIntS : IntegrableOn (fun p : ℝ × ℝ ↦ |ρ₁ p.1 p.2 - ρ₂ p.1 p.2|) (S n) volume := by
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at hInt
    have hS_int0 : ∫ p in S n, |ρ₁ p.1 p.2 - ρ₂ p.1 p.2| = 0 := by
      rw [← MeasureTheory.integral_prod _ hInt, Measure.prod_restrict, ← Measure.volume_eq_prod]
        at hzero
      exact hzero
    have hae : ∀ᵐ p ∂volume.restrict (S n), |ρ₁ p.1 p.2 - ρ₂ p.1 p.2| = 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _) hIntS).mp hS_int0
    rw [ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Icc)] at hae
    rw [ae_iff] at hae
    convert hae using 2
    ext p; simp [S, sub_eq_zero, and_assoc]
  have hcover : {p : ℝ × ℝ | p ∈ Ioi (0 : ℝ) ×ˢ univ ∧ ρ₁ p.1 p.2 ≠ ρ₂ p.1 p.2} ⊆
      ⋃ n : ℕ, {p : ℝ × ℝ | p ∈ S n ∧ ρ₁ p.1 p.2 ≠ ρ₂ p.1 p.2} := fun p ⟨hp, hne⟩ ↦ by
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt (1 / p.1)
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt (max p.1 |p.2|)
    refine mem_iUnion.mpr ⟨max n₁ n₂, ⟨?_, ?_⟩, hne⟩
    · have hp1 : 0 < p.1 := hp.1
      have hge1 : (n₁ : ℝ) ≤ (max n₁ n₂ : ℕ) := Nat.cast_le.mpr (le_max_left _ _)
      have hge2 : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := Nat.cast_le.mpr (le_max_right _ _)
      refine ⟨?_, by linarith [le_max_left p.1 |p.2|]⟩
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < (n₁ : ℝ) * p.1 := (div_lt_iff₀ hp1).mp hn₁
      nlinarith
    · have habs : |p.2| ≤ ((max n₁ n₂ + 1 : ℕ) : ℝ) := by
        push_cast; linarith [le_max_right p.1 |p.2|, le_max_right (n₁ : ℝ) (n₂ : ℝ)]
      exact abs_le.mp habs
  rw [ae_iff]
  have hnull : volume {p : ℝ × ℝ | p ∈ Ioi (0 : ℝ) ×ˢ univ ∧ ρ₁ p.1 p.2 ≠ ρ₂ p.1 p.2} = 0 :=
    measure_mono_null hcover (measure_iUnion_null hS_null)
  convert hnull using 2
  ext p; simp

end KatoConeUniqueness

end ProbabilityTheory
