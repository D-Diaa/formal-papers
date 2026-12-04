/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.MarkusYamabeFdn.PlanarBasinEscape
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
public import TauCeti.Analysis.Complex.PlaneSeparation.Inside
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan

import PaperLib.Geometry.PlanarCurve.RayCrossing
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.TangentJump
import TauCeti.Analysis.Green.Jordan
import TauCeti.Topology.JordanCurve.Interval

/-!
# Jordan Exit-Arc Domains and Planar Contour-Flux Helpers

This module develops contour winding-number reparameterization, piecewise-$C^1$ Jordan side
orientation, Green's divergence flux sign on Jordan domains, local-inverse transversality, and
the exit-arc Jordan domain theorem for Hurwitz vector fields on $\mathbb{R}^2$ under standard Lean
axioms (`propext`, `Classical.choice`, and `Quot.sound`):

* `windingNumber_reparam_unit`, `windingNumber_reparam_rev_unit`, `windingNumber_if_le`
* `jordanSign_pm_one_and_side_of_hasDerivAt`, `flux_green_div_lt_zero`,
  `localInverse_side_of_hasDerivAt`
* `exists_exit_arc_jordanDomain_zero`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Manifold NNReal

namespace PaperLib.Analysis.ODE.MarkusYamabeFdn.JordanExitDomain

open PaperLib.Analysis.ODE.MarkusYamabeFdn.HurwitzInjectivityBendixson
open PaperLib.Analysis.ODE.MarkusYamabeFdn.HalfReebExclusion
open PaperLib.Analysis.ODE.MarkusYamabeFdn.RescaledFlow
open PaperLib.Analysis.ODE.MarkusYamabeFdn.TransversalMonotonicity
open PaperLib.Analysis.ODE.MarkusYamabeFdn.PlanarBasinEscape

/-! ### Section 1: Winding Number, Jordan Flux, and Local-Inverse Side Helpers -/

private lemma intervalIntegrable_logDeriv_of_isPiecewiseC1On {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ}
    (hab : a ≤ b) (hγ : TauCeti.IsPiecewiseC1On γ a b) (havoid : ∀ t ∈ Icc a b, γ t ≠ z) :
    IntervalIntegrable (fun t ↦ (γ t - z)⁻¹ * deriv γ t) volume a b := by
  have hcont : ContinuousOn (fun t ↦ (γ t - z)⁻¹) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (hγ.continuousOn.mono (by rw [uIcc_of_le hab]) |>.sub continuousOn_const).inv₀
      fun t ht ↦ sub_ne_zero.mpr (havoid t ht)
  exact (hγ.intervalIntegrable_deriv).continuousOn_mul hcont

/-- Unit-interval orientation-preserving affine reparameterization preserves winding numbers. -/
lemma windingNumber_reparam_unit {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ} (hab : a ≤ b)
    (hγ : ContDiff ℝ 1 γ) (havoid : ∀ t ∈ Icc a b, γ t ≠ z) :
    TauCeti.Contour.windingNumber (fun u ↦ γ (a + u * (b - a))) 0 1 z =
      TauCeti.Contour.windingNumber γ a b z := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  · let η : ℝ → ℂ := fun u ↦ γ (a + u * (b - a))
    have hη_c1 : ContDiff ℝ 1 η := hγ.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
    have hη_pc1 : TauCeti.IsPiecewiseC1On η 0 1 :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn hη_c1.contDiffOn
    have hγ_pc1 : TauCeti.IsPiecewiseC1On γ a b :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn hγ.contDiffOn
    have hav_η : ∀ u ∈ Icc (0 : ℝ) 1, η u ≠ z := fun u hu ↦
      havoid _ ⟨by nlinarith [hu.1, hab_lt], by nlinarith [hu.2, hab_lt]⟩
    have hint_η := intervalIntegrable_logDeriv_of_isPiecewiseC1On zero_le_one hη_pc1 hav_η
    have hint_γ := intervalIntegrable_logDeriv_of_isPiecewiseC1On hab hγ_pc1 havoid
    rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance hη_pc1.continuousOn
        (by rw [uIcc_of_le zero_le_one]; exact hav_η) hint_η,
      TauCeti.Contour.windingNumber_eq_integral_of_avoidance hγ_pc1.continuousOn
        (by rw [uIcc_of_le hab]; exact havoid) hint_γ]
    congr 1
    have hderiv : ∀ u : ℝ,
        (η u - z)⁻¹ * deriv η u =
          ((b - a : ℝ) : ℂ) * ((γ ((b - a) * u + a) - z)⁻¹ * deriv γ ((b - a) * u + a)) := by
      intro u
      have hd_aff : HasDerivAt (fun s : ℝ ↦ a + s * (b - a)) (b - a) u :=
        ((hasDerivAt_const u a).add ((hasDerivAt_id u).mul_const (b - a))).congr_deriv (by ring)
      have hd_η : HasDerivAt η (deriv γ (a + u * (b - a)) * ((b - a : ℝ) : ℂ)) u := by
        have h1 := (hγ.differentiable one_ne_zero (a + u * (b - a))).hasDerivAt.scomp u hd_aff
        simpa [η, Function.comp_def, Complex.real_smul, mul_comm] using h1
      dsimp only [η]
      rw [hd_η.deriv, show a + u * (b - a) = (b - a) * u + a by ring]; ring
    simp_rw [hderiv, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_add (fun t ↦ (γ t - z)⁻¹ * deriv γ t)
        (sub_ne_zero.mpr hab_lt.ne') a]
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel, Complex.real_smul]
    push_cast
    have hne_c : (b : ℂ) - a ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hab_lt.ne')
    rw [← mul_assoc, mul_inv_cancel₀ hne_c, one_mul]

private lemma windingNumber_reverse_unit {η : ℝ → ℂ} {z : ℂ} (hη : ContDiff ℝ 1 η)
    (havoid : ∀ u ∈ Icc (0 : ℝ) 1, η u ≠ z) :
    TauCeti.Contour.windingNumber (fun u ↦ η (1 - u)) 0 1 z =
      -TauCeti.Contour.windingNumber η 0 1 z := by
  let ξ : ℝ → ℂ := fun u ↦ η (1 - u)
  have hξ_pc1 : TauCeti.IsPiecewiseC1On ξ 0 1 := TauCeti.IsPiecewiseC1On.of_contDiffOn
    (hη.comp (contDiff_const.sub contDiff_id)).contDiffOn
  have hη_pc1 : TauCeti.IsPiecewiseC1On η 0 1 := TauCeti.IsPiecewiseC1On.of_contDiffOn hη.contDiffOn
  have hav_ξ : ∀ u ∈ Icc (0 : ℝ) 1, ξ u ≠ z := fun u hu ↦
    havoid _ ⟨sub_nonneg.mpr hu.2, sub_le_self 1 hu.1⟩
  rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance hξ_pc1.continuousOn
      (by rwa [uIcc_of_le zero_le_one])
      (intervalIntegrable_logDeriv_of_isPiecewiseC1On zero_le_one hξ_pc1 hav_ξ),
    TauCeti.Contour.windingNumber_eq_integral_of_avoidance hη_pc1.continuousOn
      (by rwa [uIcc_of_le zero_le_one])
      (intervalIntegrable_logDeriv_of_isPiecewiseC1On zero_le_one hη_pc1 havoid), ← mul_neg]
  congr 1
  have hderiv : ∀ u : ℝ, (ξ u - z)⁻¹ * deriv ξ u = -((η (1 - u) - z)⁻¹ * deriv η (1 - u)) := by
    intro u
    have h1 := ((hη.differentiable one_ne_zero (1 - u)).hasDerivAt.scomp u
      ((hasDerivAt_const u 1).sub (hasDerivAt_id u))).deriv
    simp only [Function.comp_def, Complex.real_smul] at h1
    dsimp only [ξ]; rw [h1]; push_cast; ring
  simp_rw [hderiv, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left (fun t ↦ (η t - z)⁻¹ * deriv η t) 1]
  simp

/-- Unit-interval orientation-reversing affine reparameterization negates winding numbers. -/
lemma windingNumber_reparam_rev_unit {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ} (hab : a ≤ b)
    (hγ : ContDiff ℝ 1 γ) (havoid : ∀ t ∈ Icc a b, γ t ≠ z) :
    TauCeti.Contour.windingNumber (fun u ↦ γ (b - u * (b - a))) 0 1 z =
      -TauCeti.Contour.windingNumber γ a b z := by
  let η : ℝ → ℂ := fun u ↦ γ (a + u * (b - a))
  have hη : ContDiff ℝ 1 η := hγ.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
  have hav_η : ∀ u ∈ Icc (0 : ℝ) 1, η u ≠ z := fun u hu ↦
    havoid _ ⟨by nlinarith [hu.1, hab], by nlinarith [hu.2, hab]⟩
  have heq : (fun u ↦ γ (b - u * (b - a))) = fun u ↦ η (1 - u) := by
    funext u; dsimp only [η]; ring_nf
  rw [heq, windingNumber_reverse_unit hη hav_η, windingNumber_reparam_unit hab hγ havoid]

/-- Concatenation of two piecewise-$C^1$ arcs at a breakpoint adds their winding numbers. -/
lemma windingNumber_if_le {γ₁ γ₂ : ℝ → ℂ} {a b c : ℝ} {z : ℂ}
    (hab : a ≤ b) (hbc : b ≤ c) (h₁ : TauCeti.IsPiecewiseC1On γ₁ a b)
    (h₂ : TauCeti.IsPiecewiseC1On γ₂ b c) (hb : γ₁ b = γ₂ b)
    (hz₁ : ∀ t ∈ Icc a b, γ₁ t ≠ z) (hz₂ : ∀ t ∈ Icc b c, γ₂ t ≠ z) :
    TauCeti.Contour.windingNumber (fun t ↦ if t ≤ b then γ₁ t else γ₂ t) a c z =
      TauCeti.Contour.windingNumber γ₁ a b z + TauCeti.Contour.windingNumber γ₂ b c z := by
  let γ := fun t ↦ if t ≤ b then γ₁ t else γ₂ t
  have hγ : TauCeti.IsPiecewiseC1On γ a c := h₁.if_le h₂ hab hbc hb
  have hac : a ≤ c := hab.trans hbc
  have havoid : ∀ t ∈ uIcc a c, γ t ≠ z := fun t ht ↦ by
    rw [uIcc_of_le hac] at ht
    dsimp only [γ]
    split_ifs with htb
    · exact hz₁ t ⟨ht.1, htb⟩
    · exact hz₂ t ⟨(not_le.mp htb).le, ht.2⟩
  have hint_c := intervalIntegrable_logDeriv_of_isPiecewiseC1On hac hγ
    (by rwa [← uIcc_of_le hac])
  have hint_1 := intervalIntegrable_logDeriv_of_isPiecewiseC1On hab h₁ hz₁
  have hint_2 := intervalIntegrable_logDeriv_of_isPiecewiseC1On hbc h₂ hz₂
  have hw_c := TauCeti.Contour.windingNumber_eq_integral_of_avoidance
    hγ.continuousOn havoid hint_c
  have hw_1 := TauCeti.Contour.windingNumber_eq_integral_of_avoidance
    h₁.continuousOn (by rw [uIcc_of_le hab]; exact hz₁) hint_1
  have hw_2 := TauCeti.Contour.windingNumber_eq_integral_of_avoidance
    h₂.continuousOn (by rw [uIcc_of_le hbc]; exact hz₂) hint_2
  have hint_ab : IntervalIntegrable (fun t ↦ (γ t - z)⁻¹ * deriv γ t) volume a b :=
    hint_c.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hac]; exact ⟨hab, hbc⟩))
  have hint_bc : IntervalIntegrable (fun t ↦ (γ t - z)⁻¹ * deriv γ t) volume b c :=
    hint_c.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hac]; exact ⟨hab, hbc⟩))
  have hI1 : ∫ t in a..b, (γ t - z)⁻¹ * deriv γ t =
      ∫ t in a..b, (γ₁ t - z)⁻¹ * deriv γ₁ t := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ({b} : Set ℝ)ᶜ ∈ ae volume := compl_mem_ae_iff.mpr (by simp)
    filter_upwards [hne] with t ht_ne ht_u
    rw [uIoc_of_le hab] at ht_u
    have ht_lt : t < b := lt_of_le_of_ne ht_u.2 ht_ne
    have hev : γ =ᶠ[𝓝 t] γ₁ := by
      filter_upwards [Iio_mem_nhds ht_lt] with s hs
      simp [γ, hs.le]
    rw [hev.eq_of_nhds, hev.deriv_eq]
  have hI2 : ∫ t in b..c, (γ t - z)⁻¹ * deriv γ t =
      ∫ t in b..c, (γ₂ t - z)⁻¹ * deriv γ₂ t := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ({b} : Set ℝ)ᶜ ∈ ae volume := compl_mem_ae_iff.mpr (by simp)
    filter_upwards [hne] with t _ ht_u
    rw [uIoc_of_le hbc] at ht_u
    have hev : γ =ᶠ[𝓝 t] γ₂ := by
      filter_upwards [Ioi_mem_nhds ht_u.1] with s hs
      simp [γ, not_le.mpr hs]
    rw [hev.eq_of_nhds, hev.deriv_eq]
  rw [hw_c, hw_1, hw_2, ← mul_add, ← intervalIntegral.integral_add_adjacent_intervals
    hint_ab hint_bc, hI1, hI2]

/-- At a regular interior point of a simple closed piecewise-$C^1$ curve, `jordanSign` is `±1`
and `jordanSign • (I * γ'(t₀))` points strictly into the Jordan interior. -/
lemma jordanSign_pm_one_and_side_of_hasDerivAt {γ : ℝ → ℂ} {a b t₀ : ℝ} {v : ℂ}
    (hab : a < b) (hγ : TauCeti.IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (ht₀ : t₀ ∈ Ioo a b) (hd : HasDerivAt γ v t₀) (hv : v ≠ 0) :
    (TauCeti.Contour.jordanSign γ a b = 1 ∨ TauCeti.Contour.jordanSign γ a b = -1) ∧
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      γ t₀ + h • ((TauCeti.Contour.jordanSign γ a b : ℝ) • (Complex.I * v)) ∈
        TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b) ∧
      γ t₀ - h • ((TauCeti.Contour.jordanSign γ a b : ℝ) • (Complex.I * v)) ∉
        TauCeti.filledHull (γ '' uIcc a b) := by
  classical
  have huniq : ∀ t ∈ Icc a b, γ t = γ t₀ → t = t₀ := by
    intro t ht heq
    rcases eq_or_lt_of_le ht.2 with rfl | htb
    · exfalso
      have := hinj (left_mem_Ico.mpr hab) ⟨ht₀.1.le, ht₀.2⟩ (hclosed.trans heq)
      linarith [ht₀.1]
    · exact hinj ⟨ht.1, htb⟩ ⟨ht₀.1.le, ht₀.2⟩ heq
  obtain ⟨hev_av, htend⟩ := hγ.absolutelyContinuousOnInterval.tendsto_windingNumber_add_I_mul_sub
    hab ht₀ hd hv huniq
  have hball : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ‖TauCeti.Contour.windingNumber γ a b (γ t₀ + h • (Complex.I * v)) -
        TauCeti.Contour.windingNumber γ a b (γ t₀ - h • (Complex.I * v)) - 1‖ < 1 / 2 :=
    (htend.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun h hh ↦ by
        simpa [Metric.mem_ball, Complex.dist_eq, sub_add_eq_sub_sub, sub_right_comm] using hh
  have hev_both := hev_av.and hball
  have hre : ∀ (z : ℂ), z ∉ γ '' uIcc a b →
      (TauCeti.Contour.windingNumber γ a b z).re =
        if z ∈ TauCeti.filledHull (γ '' uIcc a b) then
          (TauCeti.Contour.jordanSign γ a b : ℝ) else 0 := by
    intro z hz
    have hre1 := Geometry.realWindingNumber_eq_windingNumber_re hγ hclosed
      (fun t ht heq ↦ hz ⟨t, ht, heq⟩)
    rw [← hre1]
    split_ifs with hmem
    · exact Geometry.realWindingNumber_eq_jordanSign_of_mem_filledHull_sdiff hab hγ hclosed hinj
        ⟨hmem, hz⟩
    · exact Geometry.realWindingNumber_eq_zero_of_notMem_filledHull hγ hclosed hmem
  have hj_ne : TauCeti.Contour.jordanSign γ a b ≠ 0 := by
    intro hj0
    obtain ⟨h, ⟨hav, hnorm⟩⟩ := hev_both.exists
    have h1 := (Complex.abs_re_le_norm _).trans_lt hnorm
    have hre_p := hre _ hav.1
    have hre_m := hre _ hav.2
    simp only [hj0, Int.cast_zero, ite_self] at hre_p hre_m
    simp only [Complex.sub_re, Complex.one_re, hre_p, hre_m, sub_self, zero_sub, abs_neg,
      abs_one] at h1
    norm_num at h1
  have hj_pm : TauCeti.Contour.jordanSign γ a b = 1 ∨ TauCeti.Contour.jordanSign γ a b = -1 := by
    rcases TauCeti.Contour.jordanSign_eq_one_or_neg_one_or_zero γ a b with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hj_ne h)
  refine ⟨hj_pm, hev_both.mono fun h ⟨hav, hnorm⟩ ↦ ?_⟩
  have h1 := (Complex.abs_re_le_norm _).trans_lt hnorm
  simp only [Complex.sub_re, Complex.one_re, hre _ hav.1, hre _ hav.2] at h1
  rcases hj_pm with hj | hj
  · have hmem_p : γ t₀ + h • (Complex.I * v) ∈ TauCeti.filledHull (γ '' uIcc a b) := by
      by_contra hnot
      simp only [hj, Int.cast_one, hnot, ↓reduceIte, zero_sub] at h1
      split_ifs at h1 <;> linarith [abs_nonneg (-1 - (1 : ℝ)), abs_lt.mp h1]
    have hnot_m : γ t₀ - h • (Complex.I * v) ∉ TauCeti.filledHull (γ '' uIcc a b) := by
      intro hmem
      simp only [hj, Int.cast_one, hmem_p, hmem, ↓reduceIte, sub_self, zero_sub, abs_neg,
        abs_one] at h1
      norm_num at h1
    simp only [hj, Int.cast_one, one_smul]
    exact ⟨⟨hmem_p, hav.1⟩, hnot_m⟩
  · have hnot_p : γ t₀ + h • (Complex.I * v) ∉ TauCeti.filledHull (γ '' uIcc a b) := by
      intro hmem
      simp only [hj, Int.cast_neg, Int.cast_one, hmem, ↓reduceIte] at h1
      split_ifs at h1
      · norm_num at h1
      · norm_num at h1
    have hmem_m : γ t₀ - h • (Complex.I * v) ∈ TauCeti.filledHull (γ '' uIcc a b) := by
      by_contra hnot
      simp only [hnot_p, hnot, ↓reduceIte, sub_zero, zero_sub, abs_neg, abs_one] at h1
      norm_num at h1
    have hsmul : (-1 : ℝ) • (Complex.I * v) = -(Complex.I * v) := by simp
    simp only [hj, Int.cast_neg, Int.cast_one, hsmul, smul_neg, sub_eq_add_neg, neg_neg]
    exact ⟨⟨hmem_m, hav.2⟩, hnot_p⟩

/-- Green's divergence theorem gives a strictly negative signed flux integral for an
everywhere-Hurwitz planar vector field around any simple closed piecewise-$C^1$ curve. -/
lemma flux_green_div_lt_zero {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ 1 F)
    (hH : ∀ p, IsHurwitz2 (planarJac F p)) (p₀ : ℝ × ℝ) {γ : ℝ → ℂ} {a b : ℝ}
    (hab : a < b) (hγ : TauCeti.IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b))
    (hj_pm : TauCeti.Contour.jordanSign γ a b = 1 ∨ TauCeti.Contour.jordanSign γ a b = -1) :
    let e := _root_.ODE.prodComplexEquiv
    let X : ℂ → ℝ := fun z ↦ (F (p₀ + e.symm z)).1
    let Y : ℂ → ℝ := fun z ↦ (F (p₀ + e.symm z)).2
    (TauCeti.Contour.jordanSign γ a b : ℝ) *
      ∫ t in a..b, (X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re) < 0 := by
  intro e X Y
  have hX : ContDiffOn ℝ 1 X Set.univ :=
    (contDiff_fst.comp (hF.comp (contDiff_const.add e.symm.contDiff))).contDiffOn
  have hY : ContDiffOn ℝ 1 Y Set.univ :=
    (contDiff_snd.comp (hF.comp (contDiff_const.add e.symm.contDiff))).contDiffOn
  have hg := TauCeti.Green.green_ac_flux_jordan hab hγ.absolutelyContinuousOnInterval hclosed
    hinj isOpen_univ (subset_univ _) hX hY
  have hint_pos : ∀ z : ℂ, 0 < -((fderiv ℝ X z) 1 + (fderiv ℝ Y z) Complex.I) := by
    intro z
    have hF_at : HasFDerivAt F (fderiv ℝ F (p₀ + e.symm z)) (p₀ + e.symm z) :=
      (hF.differentiable one_ne_zero (p₀ + e.symm z)).hasFDerivAt
    have h_comp := hF_at.comp z (e.symm.hasFDerivAt.const_add p₀)
    have hX_f : fderiv ℝ X z =
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          ((fderiv ℝ F (p₀ + e.symm z)).comp (e.symm : ℂ →L[ℝ] ℝ × ℝ)) :=
      h_comp.fst.fderiv
    have hY_f : fderiv ℝ Y z =
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          ((fderiv ℝ F (p₀ + e.symm z)).comp (e.symm : ℂ →L[ℝ] ℝ × ℝ)) :=
      h_comp.snd.fderiv
    have hF1_f : fderiv ℝ (fun q : ℝ × ℝ ↦ (F q).1) (p₀ + e.symm z) =
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ F (p₀ + e.symm z)) :=
      hF_at.fst.fderiv
    have hF2_f : fderiv ℝ (fun q : ℝ × ℝ ↦ (F q).2) (p₀ + e.symm z) =
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ F (p₀ + e.symm z)) :=
      hF_at.snd.fderiv
    have he1 : e.symm 1 = (1, 0) := by ext <;> simp [e]
    have heI : e.symm Complex.I = (0, 1) := by ext <;> simp [e]
    rw [hX_f, hY_f, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, he1, heI,
      ← ContinuousLinearMap.comp_apply (ContinuousLinearMap.fst ℝ ℝ ℝ), ← hF1_f,
      ← ContinuousLinearMap.comp_apply (ContinuousLinearMap.snd ℝ ℝ ℝ), ← hF2_f]
    have hdiv : planarDiv F (p₀ + e.symm z) < 0 := (hH (p₀ + e.symm z)).1
    rw [planarDiv_eq_add] at hdiv
    linarith
  let Ω := TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)
  have hJC : TauCeti.IsJordanCurve (γ '' uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact TauCeti.isJordanCurve_image_Icc hab (hγ.continuousOn.mono (by rw [uIcc_of_le hab.le]))
      hclosed hinj
  have hΩ_ne : Ω.Nonempty := by
    simpa [Ω, TauCeti.jordanInside_def] using hJC.isConnected_jordanInside.nonempty
  have hΩ_open : IsOpen Ω := by
    simpa [Ω, TauCeti.jordanInside_def] using hJC.isOpen_jordanInside
  have hvol_pos : 0 < volume Ω := hΩ_open.measure_pos volume hΩ_ne
  have hneg_int : ∫ z in Ω, ((fderiv ℝ X z) 1 + (fderiv ℝ Y z) Complex.I) < 0 := by
    rw [← neg_pos, ← integral_neg]
    have hneg_ae : 0 ≤ᵐ[volume.restrict Ω]
        (fun z ↦ -((fderiv ℝ X z) 1 + (fderiv ℝ Y z) Complex.I)) :=
      Eventually.of_forall fun z ↦ (hint_pos z).le
    rw [setIntegral_pos_iff_support_of_nonneg_ae hneg_ae hg.2.1.neg]
    have hsupp : (Function.support fun z ↦ -((fderiv ℝ X z) 1 + (fderiv ℝ Y z) Complex.I)) =
        Set.univ := by
      ext z; simp only [Function.mem_support, ne_eq, mem_univ, iff_true]
      exact (hint_pos z).ne'
    simp only [hsupp, univ_inter]; exact hvol_pos
  have hj_sq :
      (TauCeti.Contour.jordanSign γ a b : ℝ) * (TauCeti.Contour.jordanSign γ a b : ℝ) = 1 := by
    rcases hj_pm with hj | hj <;> simp [hj]
  rw [hg.2.2, ← mul_assoc, hj_sq, one_mul]
  exact hneg_int

/-- Local-inverse transversality: a $C^1$ map `(u, s) ↦ Ψ (u, s)` agreeing with `C u` along
`s = 0` whose `s`-derivative at `(u₀, 0)` points positively along `jordanSign • (I * C'(u₀))`
maps small `s > 0` into `jordanInside C` and small `s < 0` into `jordanOutside C`. -/
lemma localInverse_side_of_hasDerivAt {Ψ : ℝ × ℝ → ℂ} (hΨ : ContDiff ℝ 1 Ψ)
    {C : ℝ → ℂ} {a b u₀ : ℝ} (hab : a < b) (hC : TauCeti.IsPiecewiseC1On C a b)
    (hclosed : C a = C b) (hinj : InjOn C (Ico a b)) (hu₀ : u₀ ∈ Ioo a b)
    (hC_loc : ∀ᶠ u in 𝓝 u₀, Ψ (u, 0) = C u) {v₀ : ℂ} (hdC : HasDerivAt C v₀ u₀) (hv₀ : v₀ ≠ 0)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hds : HasDerivAt (fun s ↦ Ψ (u₀, s))
      (lam₀ • ((TauCeti.Contour.jordanSign C a b : ℝ) • (Complex.I * v₀))) 0) :
    ∃ δ > 0,
      (∀ s ∈ Ioo 0 δ, Ψ (u₀, s) ∈ TauCeti.jordanInside (C '' uIcc a b)) ∧
      (∀ s ∈ Ioo (-δ) 0, Ψ (u₀, s) ∈ TauCeti.jordanOutside (C '' uIcc a b)) := by
  have hJC : TauCeti.IsJordanCurve (C '' uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact TauCeti.isJordanCurve_image_Icc hab (hC.continuousOn.mono (by rw [uIcc_of_le hab.le]))
      hclosed hinj
  obtain ⟨hj_pm, hside⟩ :=
    jordanSign_pm_one_and_side_of_hasDerivAt hab hC hclosed hinj hu₀ hdC hv₀
  let j : ℝ := (TauCeti.Contour.jordanSign C a b : ℝ)
  let n₀ : ℂ := j • (Complex.I * v₀)
  let w₀ : ℂ := lam₀ • n₀
  have hj_sq : j * j = 1 := by rcases hj_pm with h | h <;> simp [j, h]
  have hj_ne : j ≠ 0 := by rcases hj_pm with h | h <;> simp [j, h]
  have hn₀_ne : n₀ ≠ 0 := smul_ne_zero hj_ne (mul_ne_zero Complex.I_ne_zero hv₀)
  have hw₀_ne : w₀ ≠ 0 := smul_ne_zero hlam₀.ne' hn₀_ne
  have hv_re : (v₀ * star w₀).re = 0 := by
    simp only [w₀, n₀, j, Complex.real_smul, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I]
    simp [Complex.mul_re, Complex.mul_im]; ring
  have hw_re : (w₀ * star v₀).re = 0 := by
    simp only [w₀, n₀, j, Complex.real_smul, Complex.star_def]
    simp [Complex.mul_re, Complex.mul_im]; ring
  have hv_sq : ‖v₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_pos_iff.mpr hv₀).ne'
  have hw_sq : ‖w₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_pos_iff.mpr hw₀_ne).ne'
  let invL : ℂ →L[ℝ] ℝ × ℝ :=
    ((‖v₀‖ ^ 2)⁻¹ • (Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ).flip (star v₀)))).prod
      ((‖w₀‖ ^ 2)⁻¹ • (Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ).flip (star w₀))))
  let fwdL : (ℝ × ℝ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v₀ +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w₀
  have hlin_inv : ∀ q : ℝ × ℝ, invL (fwdL q) = q := fun ⟨x, y⟩ ↦ by
    have hre : ∀ u : ℂ, (u * star u).re = ‖u‖ ^ 2 := fun u ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    ext
    · change (‖v₀‖ ^ 2)⁻¹ * (((x : ℂ) * v₀ + (y : ℂ) * w₀) * star v₀).re = x
      rw [add_mul, Complex.add_re, mul_assoc, Complex.re_ofReal_mul, hre v₀, mul_assoc,
        Complex.re_ofReal_mul, hw_re, mul_zero, add_zero]; field_simp [hv_sq]
    · change (‖w₀‖ ^ 2)⁻¹ * (((x : ℂ) * v₀ + (y : ℂ) * w₀) * star w₀).re = y
      rw [add_mul, Complex.add_re, mul_assoc, Complex.re_ofReal_mul, hv_re, mul_zero,
        zero_add, mul_assoc, Complex.re_ofReal_mul, hre w₀]; field_simp [hw_sq]
  have hlin_fwd : ∀ z : ℂ, fwdL (invL z) = z := fun z ↦ by
    let q : ℂ := z / v₀
    have hq : z = q * v₀ := (div_mul_cancel₀ z hv₀).symm
    have hv_c : v₀ * star v₀ = ((‖v₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hfst : (invL z).1 = q.re := by
      simp only [invL, ContinuousLinearMap.prod_apply, FunLike.coe_smul,
        Pi.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.mul_apply', Complex.reCLM_apply, smul_eq_mul]
      have hmul : z * star v₀ = q * ((‖v₀‖ ^ 2 : ℝ) : ℂ) := by rw [hq, mul_assoc, hv_c]
      rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      field_simp [hv_sq]
    have hsnd : (invL z).2 = (lam₀ * j)⁻¹ * q.im := by
      simp only [invL, ContinuousLinearMap.prod_apply, FunLike.coe_smul,
        Pi.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.mul_apply', Complex.reCLM_apply, smul_eq_mul]
      have hw₀_eq : w₀ = ((lam₀ * j : ℝ) : ℂ) * (Complex.I * v₀) := by
        simp [w₀, n₀, Complex.real_smul]; ring
      have hw_norm_sq : ‖w₀‖ ^ 2 = (lam₀ * j) ^ 2 * ‖v₀‖ ^ 2 := by
        rw [hw₀_eq, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, one_mul,
          Real.norm_eq_abs, mul_pow, sq_abs]
      have hstar : star w₀ = ((lam₀ * j : ℝ) : ℂ) * (star v₀ * -Complex.I) := by
        simp only [hw₀_eq, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
        ring
      have hmul : z * star w₀ = (q * (-Complex.I)) * ((lam₀ * j * ‖v₀‖ ^ 2 : ℝ) : ℂ) := by
        rw [hq, hstar]
        calc (q * v₀) * (((lam₀ * j : ℝ) : ℂ) * (star v₀ * -Complex.I))
            = (q * (-Complex.I)) * (((lam₀ * j : ℝ) : ℂ) * (v₀ * star v₀)) := by ring
          _ = _ := by rw [hv_c]; push_cast; ring
      rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        show (q * -Complex.I).re = q.im by simp [Complex.mul_re], hw_norm_sq]
      have hlj : lam₀ * j ≠ 0 := mul_ne_zero hlam₀.ne' hj_ne
      field_simp [hv_sq, hlj]
    change (invL z).1 • v₀ + (invL z).2 • w₀ = z
    rw [hfst, hsnd, Complex.real_smul, Complex.real_smul]
    have hw₀_eq : w₀ = ((lam₀ * j : ℝ) : ℂ) * (Complex.I * v₀) := by
      simp [w₀, n₀, Complex.real_smul]; ring
    calc ((q.re : ℂ) * v₀ + (((lam₀ * j)⁻¹ * q.im : ℝ) : ℂ) * w₀)
        = (q.re + (q.im : ℂ) * Complex.I) * v₀ := by
            rw [hw₀_eq]; push_cast; field_simp [hlam₀.ne', hj_ne]
      _ = q * v₀ := by rw [Complex.re_add_im]
      _ = z := hq.symm
  let L_equiv : (ℝ × ℝ) ≃L[ℝ] ℂ :=
    ContinuousLinearEquiv.equivOfInverse fwdL invL hlin_inv hlin_fwd
  have hΨ_strict : HasStrictFDerivAt Ψ (L_equiv : (ℝ × ℝ) →L[ℝ] ℂ) (u₀, 0) := by
    have hst := hΨ.hasStrictFDerivAt (x := (u₀, 0)) one_ne_zero
    have hdu : HasDerivAt (fun u ↦ Ψ (u, 0)) v₀ u₀ :=
      hdC.congr_of_eventuallyEq hC_loc
    have hfd_u : fderiv ℝ Ψ (u₀, 0) (1, 0) = v₀ := by
      have hc : HasDerivAt (fun u ↦ Ψ (u, 0)) (fderiv ℝ Ψ (u₀, 0) (1, 0)) u₀ := by
        have h1 : HasDerivAt (fun u : ℝ ↦ (u, (0 : ℝ))) (1, 0) u₀ :=
          (hasDerivAt_id u₀).prodMk (hasDerivAt_const u₀ 0)
        exact hst.hasFDerivAt.comp_hasDerivAt u₀ h1
      exact hc.unique hdu
    have hfd_s : fderiv ℝ Ψ (u₀, 0) (0, 1) = w₀ := by
      have hc : HasDerivAt (fun s ↦ Ψ (u₀, s)) (fderiv ℝ Ψ (u₀, 0) (0, 1)) 0 := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (u₀, s)) (0, 1) 0 :=
          (hasDerivAt_const (0 : ℝ) u₀).prodMk (hasDerivAt_id 0)
        exact hst.hasFDerivAt.comp_hasDerivAt 0 h1
      exact hc.unique hds
    have hfeq : fderiv ℝ Ψ (u₀, 0) = (L_equiv : (ℝ × ℝ) →L[ℝ] ℂ) := by
      refine ContinuousLinearMap.ext fun q ↦ ?_
      have hq : q = q.1 • (1, 0) + q.2 • (0, 1) := by ext <;> simp
      rw [hq, map_add, map_smul, map_smul, hfd_u, hfd_s]
      simp [L_equiv, fwdL]
    rwa [← hfeq]
  let g := hΨ_strict.localInverse Ψ L_equiv (u₀, 0)
  have hg := hΨ_strict.to_localInverse
  have hΨu₀ : Ψ (u₀, 0) = C u₀ := hC_loc.self_of_nhds
  rw [hΨu₀] at hg
  have h1_ev : ∀ᶠ u in 𝓝 u₀, u ∈ Ioo a b ∧ Ψ (u, 0) = C u :=
    Filter.Eventually.and (Ioo_mem_nhds hu₀.1 hu₀.2) hC_loc
  obtain ⟨ε₀, hε₀, hε₀_ball⟩ := Metric.eventually_nhds_iff_ball.mp h1_ev
  have hε₀_sub : ∀ u ∈ Ioo (u₀ - ε₀ / 2) (u₀ + ε₀ / 2), u ∈ Ioo a b := fun u hu ↦
    (hε₀_ball u (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;>
      linarith [hu.1, hu.2]))).1
  have hε₀_loc : ∀ u ∈ Ioo (u₀ - ε₀ / 2) (u₀ + ε₀ / 2), Ψ (u, 0) = C u := fun u hu ↦
    (hε₀_ball u (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;>
      linarith [hu.1, hu.2]))).2
  obtain ⟨δ₀, hδ₀, hδ₀_left⟩ := Metric.eventually_nhds_iff.mp hΨ_strict.eventually_left_inverse
  let K_rest : Set ℂ :=
    C '' (Icc a b \ Ioo (u₀ - min (ε₀ / 2) (δ₀ / 2)) (u₀ + min (ε₀ / 2) (δ₀ / 2)))
  have hK_rest_comp : IsCompact K_rest := by
    refine (IsCompact.diff isCompact_Icc isOpen_Ioo).image_of_continuousOn ?_
    exact hC.continuousOn.mono (by rw [uIcc_of_le hab.le]; exact sdiff_subset)
  have hCu₀_not_K : C u₀ ∉ K_rest := by
    rintro ⟨u, ⟨hu_ab, hu_not⟩, heq⟩
    rcases eq_or_lt_of_le hu_ab.2 with rfl | hub
    · have := hinj (left_mem_Ico.mpr hab) ⟨hu₀.1.le, hu₀.2⟩ (hclosed.trans heq)
      linarith [hu₀.1]
    · have := hinj ⟨hu_ab.1, hub⟩ ⟨hu₀.1.le, hu₀.2⟩ heq
      apply hu_not; rw [this]
      exact ⟨by linarith [lt_min (half_pos hε₀) (half_pos hδ₀)],
        by linarith [lt_min (half_pos hε₀) (half_pos hδ₀)]⟩
  obtain ⟨r₁, hr₁, hr₁_disj⟩ := Metric.isOpen_iff.mp hK_rest_comp.isClosed.isOpen_compl
    (C u₀) hCu₀_not_K
  let r_eps := min (ε₀ / 2) (δ₀ / 2)
  have hr_eps : 0 < r_eps := lt_min (half_pos hε₀) (half_pos hδ₀)
  have hmem_nhds :
      Ioo (u₀ - r_eps) (u₀ + r_eps) ×ˢ Ioo (-δ₀ / 2) (δ₀ / 2) ∈ 𝓝 (g (C u₀)) := by
    rw [show g (C u₀) = (u₀, 0) from by
      dsimp only [g]; rw [← hΨu₀]; exact hΨ_strict.localInverse_apply_image]
    exact ((isOpen_Ioo (a := u₀ - r_eps) (b := u₀ + r_eps)).prod
      (isOpen_Ioo (a := -δ₀ / 2) (b := δ₀ / 2))).mem_nhds
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hg_right := Metric.eventually_nhds_iff.mp
    (Filter.Eventually.and (by simpa [hΨu₀] using hΨ_strict.eventually_right_inverse)
      (hg.continuousAt.tendsto.eventually hmem_nhds))
  obtain ⟨r₂, hr₂, hr₂_prop⟩ := hg_right
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousAt_iff.mp hΨ.continuous.continuousAt (r) hr
  set δ' := min (min δ r_eps) (δ₀ / 2)
  have hδ' : 0 < δ' := lt_min (lt_min hδ hr_eps) (half_pos hδ₀)
  have hbox_prop : ∀ u s, u ∈ Ioo (u₀ - δ') (u₀ + δ') → s ∈ Ioo (-δ') δ' → s ≠ 0 →
      Ψ (u, s) ∉ C '' uIcc a b := by
    intro u s hu hs hs0 hmem
    have hdist_p : dist (u, s) (u₀, 0) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [Real.dist_eq]; exact (abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩).trans_le
          ((min_le_left _ _).trans (min_le_left _ _))
      · rw [Real.dist_eq, sub_zero]
        exact (abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans_le
          ((min_le_left _ _).trans (min_le_left _ _))
    have hΨ_ball : Ψ (u, s) ∈ Metric.ball (C u₀) r := by
      rw [Metric.mem_ball, ← hΨu₀]; exact hδ_prop hdist_p
    have hnotK : Ψ (u, s) ∉ K_rest :=
      hr₁_disj (Metric.ball_subset_ball (min_le_left _ _) hΨ_ball)
    rw [uIcc_of_le hab.le] at hmem
    obtain ⟨u', hu'_ab, hu'_eq⟩ := hmem
    have hu'_in : u' ∈ Ioo (u₀ - r_eps) (u₀ + r_eps) := by
      by_contra hnot
      exact hnotK ⟨u', ⟨hu'_ab, hnot⟩, hu'_eq⟩
    have hr_le : r_eps ≤ δ₀ / 2 := min_le_right _ _
    have hδ'_le : δ' ≤ δ₀ / 2 := min_le_right _ _
    have hu'_dist : dist (u', (0 : ℝ)) (u₀, 0) < δ₀ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_zero]
      exact ⟨(abs_lt.mpr ⟨by linarith only [hu'_in.1], by linarith only [hu'_in.2]⟩).trans_le
        (hr_le.trans (half_le_self hδ₀.le)), hδ₀⟩
    have hus_dist : dist (u, s) (u₀, 0) < δ₀ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
      exact ⟨(abs_lt.mpr ⟨by linarith only [hu.1], by linarith only [hu.2]⟩).trans_le
        (hδ'_le.trans (half_le_self hδ₀.le)),
        (abs_lt.mpr ⟨by linarith only [hs.1], by linarith only [hs.2]⟩).trans_le
          (hδ'_le.trans (half_le_self hδ₀.le))⟩
    have hΨu' : Ψ (u', 0) = C u' := hε₀_loc u' ⟨by linarith [hu'_in.1, min_le_left (ε₀/2) (δ₀/2)],
      by linarith [hu'_in.2, min_le_left (ε₀/2) (δ₀/2)]⟩
    have hg1 : g (Ψ (u, s)) = (u, s) := hδ₀_left hus_dist
    have hg2 : g (C u') = (u', 0) := by rw [← hΨu']; exact hδ₀_left hu'_dist
    exact hs0 (congrArg Prod.snd (show (u, s) = (u', 0) from by rw [← hg1, ← hu'_eq, hg2]))
  have hd_g_sgn : ∀ ε_s : ℝ, (ε_s = 1 ∨ ε_s = -1) → ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (g (C u₀ + (ε_s * h) • n₀)).1 ∈ Ioo (u₀ - δ') (u₀ + δ') ∧
      0 < ε_s * (g (C u₀ + (ε_s * h) • n₀)).2 ∧
      |(g (C u₀ + (ε_s * h) • n₀)).2| < δ' ∧
      Ψ (g (C u₀ + (ε_s * h) • n₀)) = C u₀ + (ε_s * h) • n₀ := by
    intro ε_s hε_s
    have hε_sq : ε_s * ε_s = 1 := by rcases hε_s with rfl | rfl <;> norm_num
    have hd_g : HasDerivAt (fun h : ℝ ↦ (g (C u₀ + (ε_s * h) • n₀)).2) (ε_s * lam₀⁻¹) 0 := by
      have h1 : HasDerivAt (fun h : ℝ ↦ C u₀ + (ε_s * h) • n₀) (ε_s • n₀) 0 := by
        have hm : HasDerivAt (fun h : ℝ ↦ ε_s * h) ε_s 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul ε_s
        simpa [one_smul] using (hm.smul_const n₀).const_add (C u₀)
      have hg' : HasFDerivAt g (L_equiv.symm : ℂ →L[ℝ] ℝ × ℝ) (C u₀ + (ε_s * (0 : ℝ)) • n₀) := by
        simpa using hg.hasFDerivAt
      have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0
        (hg'.comp_hasDerivAt 0 h1)
      have hinv_n : (L_equiv.symm (ε_s • n₀)).2 = ε_s * lam₀⁻¹ := by
        have heq : ε_s • n₀ = (ε_s * lam₀⁻¹) • w₀ := by
          calc ε_s • n₀ = (ε_s * (lam₀⁻¹ * lam₀)) • n₀ := by rw [inv_mul_cancel₀ hlam₀.ne', mul_one]
            _ = (ε_s * lam₀⁻¹) • w₀ := by rw [← mul_assoc, ← smul_smul]
        have h01 : L_equiv.symm w₀ = (0, 1) := by simpa [L_equiv, fwdL] using hlin_inv (0, 1)
        rw [heq, map_smul, h01]; simp
      change HasDerivAt (fun h : ℝ ↦ (g (C u₀ + (ε_s * h) • n₀)).2)
        ((L_equiv.symm (ε_s • n₀)).2) 0 at h2
      rwa [hinv_n] at h2
    have hg0_val : g (C u₀) = (u₀, 0) := by
      rw [← hΨu₀]; exact hΨ_strict.localInverse_apply_image
    have hcont : ContinuousAt (fun h : ℝ ↦ g (C u₀ + (ε_s * h) • n₀)) 0 :=
      hg.continuousAt.comp_of_eq ((continuous_const.add
        ((continuous_const.mul continuous_id).smul continuous_const)).continuousAt) (by simp)
    have hlim_fst : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        (g (C u₀ + (ε_s * h) • n₀)).1 ∈ Ioo (u₀ - δ') (u₀ + δ') :=
      (hcont.fst.tendsto.mono_left nhdsWithin_le_nhds).eventually
        ((isOpen_Ioo (a := u₀ - δ') (b := u₀ + δ')).mem_nhds (by simp [hg0_val, hδ']))
    have hlim_abs : ∀ᶠ h in 𝓝[>] (0 : ℝ), |(g (C u₀ + (ε_s * h) • n₀)).2| < δ' :=
      ((continuous_abs.continuousAt.comp hcont.snd).tendsto.mono_left
        nhdsWithin_le_nhds).eventually (Iio_mem_nhds (by simp [hg0_val, hδ']))
    have hlim_pos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < ε_s * (g (C u₀ + (ε_s * h) • n₀)).2 := by
      have hd_mul : HasDerivAt (fun h : ℝ ↦ ε_s * (g (C u₀ + (ε_s * h) • n₀)).2) lam₀⁻¹ 0 :=
        (hd_g.const_mul ε_s).congr_deriv (by rw [← mul_assoc, hε_sq, one_mul])
      have hlim : Tendsto (fun h : ℝ ↦ (ε_s * (g (C u₀ + (ε_s * h) • n₀)).2 - 0) / h)
          (𝓝[>] 0) (𝓝 lam₀⁻¹) := by
        simpa [hg0_val, slope_def_field, div_eq_inv_mul] using hd_mul.tendsto_slope_zero_right
      refine (hlim.eventually (Ioi_mem_nhds (inv_pos.mpr hlam₀))).and
        self_mem_nhdsWithin |>.mono fun h ⟨hslope, hh⟩ ↦ ?_
      have := mul_pos hslope (mem_Ioi.mp hh)
      rwa [sub_zero, div_mul_cancel₀ _ (mem_Ioi.mp hh).ne'] at this
    have hright_h : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        Ψ (g (C u₀ + (ε_s * h) • n₀)) = C u₀ + (ε_s * h) • n₀ := by
      have h1 : ∀ᶠ z in 𝓝 (C u₀ + (ε_s * (0 : ℝ)) • n₀), Ψ (g z) = z := by
        simpa [hΨu₀] using hΨ_strict.eventually_right_inverse
      have hcont_lin : ContinuousAt (fun h : ℝ ↦ C u₀ + (ε_s * h) • n₀) 0 := by fun_prop
      exact (hcont_lin.tendsto.mono_left nhdsWithin_le_nhds).eventually h1
    exact (hlim_fst.and (hlim_pos.and hlim_abs)).and hright_h |>.mono
      fun h ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩
  have hbox_side : ∀ {a' b' : ℝ}, a' < b' → (-δ' ≤ a' ∧ b' ≤ δ') → (0 ∉ Ioo a' b') →
      Disjoint (Ψ '' (Ioo (u₀ - δ') (u₀ + δ') ×ˢ Ioo a' b')) (C '' uIcc a b) ∧
      IsPreconnected (Ψ '' (Ioo (u₀ - δ') (u₀ + δ') ×ˢ Ioo a' b')) := by
    intro a' b' _ hab_le h0_out
    refine ⟨Set.disjoint_left.mpr ?_, ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected.image
      Ψ hΨ.continuous.continuousOn⟩
    rintro _ ⟨⟨u, s'⟩, ⟨hu, hs'⟩, rfl⟩
    exact hbox_prop u s' hu ⟨by linarith only [hab_le.1, hs'.1],
      by linarith only [hab_le.2, hs'.2]⟩ (fun hs0 ↦ h0_out (hs0 ▸ hs'))
  refine ⟨δ', hδ', fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨h, ⟨h1, h2, h3, h_right⟩, hside_p, -⟩ :=
      ((hd_g_sgn 1 (Or.inl rfl)).and hside).exists
    simp only [one_mul] at h1 h2 h3 h_right
    obtain ⟨hB_disj, hB_conn⟩ :=
      hbox_side hδ' ⟨by linarith only [hδ'], le_rfl⟩ (fun h0 ↦ h0.1.false)
    rcases hJC.subset_jordanInside_or_jordanOutside hB_conn hB_disj with hin | hout
    · exact hin ⟨(u₀, s), ⟨⟨by linarith, by linarith⟩, hs⟩, rfl⟩
    · exact absurd (hout ⟨_, ⟨h1, h2, (abs_lt.mp h3).2⟩, h_right⟩)
        (Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside _)
          (TauCeti.jordanInside_def (C '' uIcc a b) ▸ hside_p))
  · obtain ⟨h, ⟨h1, h2, h3, h_right⟩, -, hside_m⟩ :=
      ((hd_g_sgn (-1) (Or.inr rfl)).and hside).exists
    simp only [neg_one_mul, neg_smul, ← sub_eq_add_neg] at h1 h2 h3 h_right
    obtain ⟨hB_disj, hB_conn⟩ :=
      hbox_side (neg_lt_zero.mpr hδ') ⟨le_rfl, by linarith only [hδ']⟩ (fun h0 ↦ h0.2.false)
    rcases hJC.subset_jordanInside_or_jordanOutside hB_conn hB_disj with hin | hout
    · exact absurd (TauCeti.jordanInside_subset_filledHull _
        (hin ⟨_, ⟨h1, (abs_lt.mp h3).1, by linarith⟩, h_right⟩)) hside_m
    · exact hout ⟨(u₀, s), ⟨⟨by linarith, by linarith⟩, hs⟩, rfl⟩

/-! ### Section 2: Exit-Arc Jordan Domain and Orthogonal Trajectory Flux Bound -/

private lemma injOn_exitCurve {R₀ t₁ t₂ θ₁ θ₂ θ_s : ℝ} (hR₀ : 0 < R₀) (ht₁₂ : t₁ < t₂)
    (hθ₂_mem : θ₁ < θ₂ ∧ θ₂ < θ₁ + 2 * Real.pi)
    (hθ_s : θ_s = θ₁ ∨ θ_s = θ₁ + 2 * Real.pi)
    {α : ℝ → ℝ × ℝ} (hα_inj : Function.Injective α)
    (hioo_gt : ∀ t ∈ Ioo t₁ t₂, R₀ < euclidNorm (α t))
    (hz₁_exp : _root_.ODE.prodComplexEquiv (α t₁) =
      (R₀ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I))
    (hz₂_exp : _root_.ODE.prodComplexEquiv (α t₂) =
      (R₀ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)) :
    let e := _root_.ODE.prodComplexEquiv
    let C : ℝ → ℂ := fun u ↦ if u ≤ 1 then e (α (t₁ + u * (t₂ - t₁))) else
      (R₀ : ℂ) * Complex.exp ((((2 - u) * θ₂ + (u - 1) * θ_s : ℝ) : ℂ) * Complex.I)
    InjOn C (Ico 0 2) := by
  intro e C u hu v hv heq
  let arc_A : ℝ → ℂ := fun w ↦
    (R₀ : ℂ) * Complex.exp ((((2 - w) * θ₂ + (w - 1) * θ_s : ℝ) : ℂ) * Complex.I)
  have hcircle_inj : ∀ θ₀ : ℝ, (θ₀ = θ₁ ∨ θ₀ = θ₂) → ∀ w ∈ Ioo (1 : ℝ) 2,
      arc_A w ≠ (R₀ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) := by
    intro θ₀ hθ₀ w hw hA
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR₀.ne') hA)
    have hre : (2 - w) * θ₂ + (w - 1) * θ_s = θ₀ + k * (2 * Real.pi) := by
      have := congrArg Complex.im hk
      rw [show (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
        ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring] at this
      simpa [Complex.add_im, Complex.mul_im] using this
    have hbd : θ₁ < (2 - w) * θ₂ + (w - 1) * θ_s ∧
        (2 - w) * θ₂ + (w - 1) * θ_s < θ₁ + 2 * Real.pi := by
      rcases hθ_s with hθs | hθs <;> rw [hθs]
      · exact ⟨by nlinarith [hw.1, hw.2, hθ₂_mem.1],
          by nlinarith [hw.1, hw.2, hθ₂_mem.1, hθ₂_mem.2]⟩
      · exact ⟨by nlinarith [hw.1, hw.2, hθ₂_mem.1, Real.pi_pos],
          by nlinarith [hw.1, hw.2, hθ₂_mem.2, Real.pi_pos]⟩
    have hθ₀_bd : θ₁ ≤ θ₀ ∧ θ₀ < θ₁ + 2 * Real.pi := by
      rcases hθ₀ with rfl | rfl
      · exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
      · exact ⟨hθ₂_mem.1.le, hθ₂_mem.2⟩
    rcases le_or_gt k (-1) with hk1 | hk1
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
      nlinarith [hbd.1, hθ₀_bd.2, Real.pi_pos]
    · rcases eq_or_lt_of_le (show (0 : ℤ) ≤ k by omega) with rfl | hk_pos
      · simp only [Int.cast_zero, zero_mul, add_zero] at hre
        rcases hθ₀ with hθ0 | hθ0 <;> rcases hθ_s with hθs | hθs <;>
          rw [hθ0, hθs] at hre
        · nlinarith [hw.1, hw.2, hθ₂_mem.1]
        · have hpos : 0 < (2 - w) * (θ₂ - θ₁) + (w - 1) * (2 * Real.pi) := by
            nlinarith [hw.1, hw.2, hθ₂_mem.1, Real.pi_pos]
          linarith
        · nlinarith [hw.1, hw.2, hθ₂_mem.1]
        · nlinarith [hw.1, hw.2, hθ₂_mem.2]
      · have : (1 : ℝ) ≤ k := Int.cast_one_le_of_pos hk_pos
        nlinarith [hbd.2, hθ₀_bd.1, Real.pi_pos]
  wlog huv : u ≤ v generalizing u v
  · exact (this hv hu heq.symm (le_of_not_ge huv)).symm
  rcases le_or_gt v 1 with hv1 | hv1
  · have hu1 : u ≤ 1 := huv.trans hv1
    simp only [C, hu1, hv1, ↓reduceIte] at heq
    have := hα_inj (e.injective heq)
    nlinarith [ht₁₂]
  · rcases le_or_gt u 1 with hu1 | hu1
    · exfalso
      simp only [C, hu1, not_le.mpr hv1, ↓reduceIte] at heq
      have h_eq : e (α (t₁ + u * (t₂ - t₁))) = arc_A v := heq
      have hnv : ‖arc_A v‖ = R₀ := by
        dsimp only [arc_A]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₀,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hnu : euclidNorm (α (t₁ + u * (t₂ - t₁))) = R₀ := by
        rw [← hnv, ← h_eq, euclidNorm_eq_complex]
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · have h_eq' : e (α t₁) = arc_A v := by simpa only [zero_mul, add_zero] using h_eq
        exact hcircle_inj θ₁ (Or.inl rfl) v ⟨hv1, hv.2⟩ (h_eq'.symm.trans hz₁_exp)
      · rcases eq_or_lt_of_le hu1 with rfl | hu_lt
        · have h_eq' : e (α t₂) = arc_A v := by simpa only [one_mul, add_sub_cancel] using h_eq
          exact hcircle_inj θ₂ (Or.inr rfl) v ⟨hv1, hv.2⟩ (h_eq'.symm.trans hz₂_exp)
        · have := hioo_gt (t₁ + u * (t₂ - t₁)) ⟨by nlinarith [ht₁₂], by nlinarith [ht₁₂]⟩
          linarith
    · simp only [C, not_le.mpr hu1, not_le.mpr hv1, ↓reduceIte] at heq
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
        (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR₀.ne') heq)
      have hre : (u - v) * (θ_s - θ₂) = k * (2 * Real.pi) := by
        have h1 : ((2 - u) * θ₂ + (u - 1) * θ_s) - ((2 - v) * θ₂ + (v - 1) * θ_s) =
            k * (2 * Real.pi) := by
          have := congrArg Complex.im hk
          rw [show (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
            ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring] at this
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero] at this
          linarith
        linarith
      have hθ_diff_ne : θ_s - θ₂ ≠ 0 := by
        rcases hθ_s with rfl | rfl <;> linarith [hθ₂_mem.1, hθ₂_mem.2]
      have habs_lt : |(u - v) * (θ_s - θ₂)| < 2 * Real.pi := by
        rw [abs_mul]
        have h1 : |u - v| < 1 := abs_lt.mpr ⟨by linarith [hu1, hv.2], by linarith [hu.2, hv1]⟩
        have h2 : |θ_s - θ₂| ≤ 2 * Real.pi := by
          rcases hθ_s with rfl | rfl
          · rw [abs_of_neg (by linarith [hθ₂_mem.1])]; linarith [hθ₂_mem.2]
          · rw [abs_of_pos (by linarith [hθ₂_mem.2])]; linarith [hθ₂_mem.1]
        nlinarith [abs_nonneg (u - v), abs_nonneg (θ_s - θ₂), Real.pi_pos]
      have hk0 : k = 0 := by
        by_contra hk_ne
        have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
        have h2 : 2 * Real.pi ≤ |((k : ℝ) * (2 * Real.pi))| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          nlinarith [Real.pi_pos]
        linarith [hre ▸ habs_lt]
      simp only [hk0, Int.cast_zero, zero_mul, mul_eq_zero, hθ_diff_ne, or_false] at hre
      linarith

private lemma frontier_notMem_exitDomain
    {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ 1 F) (h0 : F 0 = 0)
    (hH : ∀ p, IsHurwitz2 (planarJac F p))
    {R₀ t₁ t₂ θ₁ θ₂ θ_start : ℝ} (hR₀ : 0 < R₀)
    (hθ₂_mem : θ₁ < θ₂ ∧ θ₂ < θ₁ + 2 * Real.pi)
    (hθ_start : θ_start = θ₁ ∨ θ_start = θ₁ + 2 * Real.pi)
    (h_min_all : ∀ z ∈ frontier (_root_.ODE.prodComplexEquiv '' _root_.ODE.regionOfAttraction F 0),
      R₀ ≤ ‖z‖)
    {α : ℝ → ℝ × ℝ} (hα_A : ∀ t, α t ∈ _root_.ODE.regionOfAttraction F 0)
    {C : ℝ → ℂ} (hC_le : ∀ u ≤ 1, C u = _root_.ODE.prodComplexEquiv (α (t₁ + u * (t₂ - t₁))))
    (hC_gt : ∀ u, ¬ u ≤ 1 → C u = (R₀ : ℂ) *
      Complex.exp ((((2 - u) * θ₂ + (u - 1) * θ_start : ℝ) : ℂ) * Complex.I))
    (harc_z_c1 : ContDiff ℝ 1 (fun u ↦ _root_.ODE.prodComplexEquiv (α (t₁ + u * (t₂ - t₁)))))
    (hcl : C 0 = C 2) (hJC : TauCeti.IsJordanCurve (C '' Icc 0 2))
    (hdisj_cball : Disjoint (TauCeti.jordanInside (C '' Icc 0 2)) (Metric.closedBall 0 R₀))
    {p : ℝ × ℝ} (hp : p ∈ frontier (_root_.ODE.regionOfAttraction F 0)) :
    _root_.ODE.prodComplexEquiv p ∉ TauCeti.jordanInside (C '' Icc 0 2) := by
  intro hpin
  let e := _root_.ODE.prodComplexEquiv
  let A := _root_.ODE.regionOfAttraction F 0
  have hA_open : IsOpen A := isOpen_regionOfAttraction_of_hurwitz hF h0 (hH 0)
  have hfr_Ae : frontier (e '' A) = e '' frontier A := e.toHomeomorph.image_frontier A |>.symm
  obtain ⟨hfr_inv, hfr_fwd, -⟩ := escapesToInfinity_of_mem_frontier_regionOfAttraction hF h0 hH hp
  let β : ℝ → ℂ := fun t ↦ e (rescaledFlow F t p)
  have hβ_cont : Continuous β :=
    e.continuous.comp ((rescaledFlow_continuous hF).comp (continuous_id.prodMk continuous_const))
  obtain ⟨M_K, hM_K⟩ := hJC.isBounded_jordanInside.isCompact_closure.isBounded.subset_closedBall 0
  obtain ⟨T₀, hT₀⟩ := (tendsto_atTop_atTop.mp hfr_fwd) (M_K + 1)
  set T := max T₀ 1
  have hT_out : ∀ t ≥ T, β t ∉ closure (TauCeti.jordanInside (C '' Icc 0 2)) := fun t ht hcl ↦ by
    have h1 := mem_closedBall_zero_iff.mp (hM_K hcl)
    have h2 := prod_norm_le_euclidNorm (rescaledFlow F t p)
    rw [euclidNorm_eq_complex] at h2; linarith only [h1, h2, hT₀ t ((le_max_left T₀ 1).trans ht)]
  let B_t : Set ℝ := {t ∈ Icc 0 T | β t ∈ closure (TauCeti.jordanInside (C '' Icc 0 2))}
  have hB_ne : B_t.Nonempty := ⟨0, ⟨le_rfl, (by positivity : (0 : ℝ) < T).le⟩, subset_closure (by
    change e (rescaledFlow F 0 p) ∈ _
    rw [(rescaledFlow_isTwoSidedODESol hF p).apply_zero]; exact hpin)⟩
  have hB_bdd : BddAbove B_t := ⟨T, fun _ (h : _ ∈ Icc 0 T ∧ _) ↦ h.1.2⟩
  set t_last := sSup B_t
  have ht_last_mem' :=
    (isClosed_Icc.inter (isClosed_closure.preimage hβ_cont)).csSup_mem hB_ne hB_bdd
  have ht_last_lt : t_last < T :=
    lt_of_le_of_ne ht_last_mem'.1.2 fun h ↦ hT_out T le_rfl (h ▸ ht_last_mem'.2)
  have h_after : ∀ t ∈ Ioo t_last T, β t ∉ closure (TauCeti.jordanInside (C '' Icc 0 2)) :=
    fun t ht hcl ↦
      (not_lt_of_ge (le_csSup hB_bdd ⟨⟨ht_last_mem'.1.1.trans ht.1.le, ht.2.le⟩, hcl⟩)) ht.1
  have ht_last_not_in : β t_last ∉ TauCeti.jordanInside (C '' Icc 0 2) := fun hin ↦ by
    obtain ⟨δs, hδs, hδs_ball⟩ :=
      Metric.isOpen_iff.mp (hJC.isOpen_jordanInside.preimage hβ_cont) t_last hin
    set t' := min (t_last + δs / 2) ((t_last + T) / 2)
    have ht'_ioo : t' ∈ Ioo t_last T := ⟨lt_min (by linarith only [hδs])
      (by linarith only [ht_last_lt]), (min_le_right _ _).trans_lt (by linarith only [ht_last_lt])⟩
    exact h_after t' ht'_ioo (subset_closure (hδs_ball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_of_nonneg (by linarith only [ht'_ioo.1])]
      linarith only [hδs, min_le_left (t_last + δs / 2) ((t_last + T) / 2)]))))
  have h_fr_U : β t_last ∈ C '' Icc 0 2 :=
    hJC.frontier_jordanInside ▸ ⟨ht_last_mem'.2, by rwa [hJC.isOpen_jordanInside.interior_eq]⟩
  let arc_z : ℝ → ℂ := fun u ↦ e (α (t₁ + u * (t₂ - t₁)))
  have h_miss_z : β t_last ∉ arc_z '' Icc 0 1 := by
    rintro ⟨u, _, hueq⟩
    exact (hfr_inv t_last).2 (by
      rw [hA_open.interior_eq, ← e.injective hueq]; exact hα_A _)
  let w := β t_last
  obtain ⟨u_w, hu_w_ioo, hwu_eq⟩ : ∃ u_w ∈ Ioo (1 : ℝ) 2, C u_w = w := by
    obtain ⟨u, hu, hueq⟩ := h_fr_U
    rcases le_or_gt u 1 with hu1 | hu1
    · exact False.elim (h_miss_z ⟨u, ⟨hu.1, hu1⟩, (hC_le u hu1).symm.trans hueq⟩)
    · rcases eq_or_lt_of_le hu.2 with rfl | hu2
      · exact False.elim (h_miss_z ⟨0, ⟨le_rfl, zero_le_one⟩,
          (hC_le 0 zero_le_one).symm.trans (hcl.trans hueq)⟩)
      · exact ⟨u, ⟨hu1, hu2⟩, hueq⟩
  have hnorm_exp : ∀ x : ℝ, ‖(R₀ : ℂ) * Complex.exp ((x : ℂ) * Complex.I)‖ = R₀ := fun x ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₀,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hCw := hC_gt u_w (not_le.mpr hu_w_ioo.1)
  have hw_norm : ‖w‖ = R₀ := by rw [← hwu_eq, hCw]; exact hnorm_exp _
  have hw_ne : w ≠ 0 := by rw [← norm_pos_iff, hw_norm]; exact hR₀
  let θ_w : ℝ := (2 - u_w) * θ₂ + (u_w - 1) * θ_start
  have hθ_w_lt : min θ₂ θ_start < θ_w ∧ θ_w < max θ₂ θ_start := by
    rcases hθ_start with rfl | rfl
    · simp only [min_eq_right hθ₂_mem.1.le, max_eq_left hθ₂_mem.1.le]
      exact ⟨by nlinarith [hu_w_ioo.1, hu_w_ioo.2, hθ₂_mem.1],
        by nlinarith [hu_w_ioo.1, hu_w_ioo.2, hθ₂_mem.1]⟩
    · simp only [min_eq_left hθ₂_mem.2.le, max_eq_right hθ₂_mem.2.le]
      exact ⟨by nlinarith [hu_w_ioo.1, hu_w_ioo.2, hθ₂_mem.2],
        by nlinarith [hu_w_ioo.1, hu_w_ioo.2, hθ₂_mem.2]⟩
  set ε_ang : ℝ := min (Real.pi / 2) (min (θ_w - min θ₂ θ_start) (max θ₂ θ_start - θ_w))
  have hε_ang : 0 < ε_ang := lt_min (by positivity)
    (lt_min (by linarith only [hθ_w_lt.1]) (by linarith only [hθ_w_lt.2]))
  obtain ⟨r_a, hr_a, hr_a_prop⟩ := Metric.continuousAt_iff.mp
    ((Complex.continuousAt_arg (by
      change w / w ∈ Complex.slitPlane; rw [div_self hw_ne]; exact Or.inl one_pos)).comp
      ((continuous_id.div_const w).continuousAt (x := w))) ε_ang hε_ang
  obtain ⟨r_z, hr_z, hr_z_disj⟩ := Metric.isOpen_iff.mp
    (isCompact_Icc.image harc_z_c1.continuous).isClosed.isOpen_compl w h_miss_z
  set r := min (min r_z (R₀ / 2)) r_a
  have hr : 0 < r := lt_min (lt_min hr_z (half_pos hR₀)) hr_a
  have hC_out : ∀ z ∈ Metric.ball w r, R₀ < ‖z‖ → z ∉ C '' Icc 0 2 := by
    rintro z hz hgt ⟨u, hu, rfl⟩
    by_cases hu1 : u ≤ 1
    · rw [hC_le u hu1] at hz
      exact hr_z_disj (Metric.ball_subset_ball
        ((min_le_left _ _).trans (min_le_left _ _)) hz) ⟨u, ⟨hu.1, hu1⟩, rfl⟩
    · rw [hC_gt u hu1, hnorm_exp] at hgt; exact hgt.false
  obtain ⟨z_u, hz_u_in, hz_u_ball⟩ := Metric.mem_closure_iff.mp
    (hJC.frontier_jordanInside.symm ▸ h_fr_U).1 (r / 4) (by positivity)
  have hz_u_gt : R₀ < ‖z_u‖ := by
    by_contra hle
    exact Set.disjoint_left.mp hdisj_cball hz_u_in (mem_closedBall_zero_iff.mpr (not_lt.mp hle))
  have hp_out : (((R₀ + r / 4) / R₀ : ℝ) : ℂ) * w ∈ TauCeti.jordanInside (C '' Icc 0 2) :=
    (radial_crescent_same_side hJC hw_norm hR₀ hr
      ((min_le_left _ _).trans (min_le_right _ _) |>.trans_lt (half_lt_self hR₀))
      hC_out (by rwa [dist_comm]) hz_u_gt).mp hz_u_in
  obtain ⟨δ_t, hδ_t, hδ_t_ball⟩ :=
    Metric.continuousAt_iff.mp (hβ_cont.continuousAt (x := t_last)) (r / 4) (by positivity)
  set t_next := min (t_last + δ_t / 2) ((t_last + T) / 2)
  have ht_next_ioo : t_next ∈ Ioo t_last T :=
    ⟨lt_min (by linarith only [hδ_t]) (by linarith only [ht_last_lt]),
      (min_le_right _ _).trans_lt (by linarith only [ht_last_lt])⟩
  have hβ_next_not := h_after t_next ht_next_ioo
  have hβ_next_dist : dist (β t_next) w < r / 4 := hδ_t_ball (Metric.mem_ball.mpr (by
    rw [Real.dist_eq, abs_of_nonneg (by linarith only [ht_next_ioo.1])]
    linarith only [hδ_t, min_le_left (t_last + δ_t / 2) ((t_last + T) / 2)]))
  have hβ_next_ge : R₀ ≤ ‖β t_next‖ :=
    h_min_all (β t_next) (hfr_Ae ▸ ⟨rescaledFlow F t_next p, hfr_inv t_next, rfl⟩)
  have hβ_next_gt : R₀ < ‖β t_next‖ := lt_of_le_of_ne hβ_next_ge fun heq ↦ hβ_next_not <| by
    have harg_lt : |Complex.arg (β t_next / w)| < ε_ang := by
      simpa [Real.dist_eq, div_self hw_ne, Complex.arg_one] using hr_a_prop
        (Metric.ball_subset_ball ((div_le_self hr.le (by norm_num)).trans
          (min_le_right _ _)) hβ_next_dist)
    let ψ : ℝ := Complex.arg (β t_next / w)
    have hψ_exp : β t_next = (R₀ : ℂ) * Complex.exp (((θ_w + ψ : ℝ) : ℂ) * Complex.I) := by
      have h1 := Complex.norm_mul_exp_arg_mul_I (β t_next / w)
      rw [show ‖β t_next / w‖ = 1 by simp [← heq, hw_norm, hR₀.ne'], Complex.ofReal_one,
        one_mul] at h1
      have hψ_w : β t_next = w * Complex.exp ((ψ : ℂ) * Complex.I) := by
        rw [show Complex.exp ((ψ : ℂ) * Complex.I) = β t_next / w from h1, mul_div_cancel₀ _ hw_ne]
      rw [hψ_w, ← hwu_eq, hCw, mul_assoc, ← Complex.exp_add]
      congr 2; dsimp only [θ_w]; push_cast; ring
    have hε1 : ε_ang ≤ θ_w - min θ₂ θ_start := (min_le_right _ _).trans (min_le_left _ _)
    have hε2 : ε_ang ≤ max θ₂ θ_start - θ_w := (min_le_right _ _).trans (min_le_right _ _)
    have hθ_sum : min θ₂ θ_start < θ_w + ψ ∧ θ_w + ψ < max θ₂ θ_start :=
      ⟨by linarith only [(abs_lt.mp harg_lt).1, hε1],
       by linarith only [(abs_lt.mp harg_lt).2, hε2]⟩
    let u' : ℝ := 1 + (θ_w + ψ - θ₂) / (θ_start - θ₂)
    have hu'_ioo : u' ∈ Ioo (1 : ℝ) 2 := by
      have hlt2 : ∀ {a b : ℝ}, 0 < b → a < b → 1 + a / b < 2 := fun hb hab ↦ by
        have := (div_lt_one hb).mpr hab; linarith only [this]
      rcases hθ_start with hθs | hθs <;> rw [hθs] at hθ_sum
      · simp only [min_eq_right hθ₂_mem.1.le, max_eq_left hθ₂_mem.1.le] at hθ_sum
        have hpos : 0 < -(θ₁ - θ₂) := by linarith only [hθ₂_mem.1]
        dsimp only [u']; rw [hθs,
          show (θ_w + ψ - θ₂) / (θ₁ - θ₂) = -(θ_w + ψ - θ₂) / -(θ₁ - θ₂) from
            (neg_div_neg_eq _ _).symm, mem_Ioo, lt_add_iff_pos_right, div_pos_iff_of_pos_right hpos]
        exact ⟨by linarith only [hθ_sum.2], hlt2 hpos (by linarith only [hθ_sum.1])⟩
      · simp only [min_eq_left hθ₂_mem.2.le, max_eq_right hθ₂_mem.2.le] at hθ_sum
        have hpos : 0 < θ₁ + 2 * Real.pi - θ₂ := by linarith only [hθ₂_mem.2]
        dsimp only [u']; rw [hθs, mem_Ioo, lt_add_iff_pos_right, div_pos_iff_of_pos_right hpos]
        exact ⟨by linarith only [hθ_sum.1], hlt2 hpos (by linarith only [hθ_sum.2])⟩
    have hCu' : C u' = β t_next := by
      rw [hC_gt u' (not_le.mpr hu'_ioo.1), hψ_exp]; congr 2; congr 1
      have hne : θ_start - θ₂ ≠ 0 := by
        rcases hθ_start with rfl | rfl <;> linarith only [hθ₂_mem.1, hθ₂_mem.2]
      exact_mod_cast (by dsimp only [u']; field_simp [hne]; ring :
        (2 - u') * θ₂ + (u' - 1) * θ_start = θ_w + ψ)
    exact frontier_subset_closure (hJC.frontier_jordanInside.symm ▸
      ⟨u', ⟨zero_le_one.trans hu'_ioo.1.le, hu'_ioo.2.le⟩, hCu'⟩)
  exact hβ_next_not (subset_closure ((radial_crescent_same_side hJC hw_norm hR₀ hr
    ((min_le_left _ _).trans (min_le_right _ _) |>.trans_lt (half_lt_self hR₀))
    hC_out hβ_next_dist hβ_next_gt).mpr hp_out))

/-- Given a planar $C^1$ everywhere-Hurwitz vector field with `F 0 = 0` whose basin of
attraction `A` is not all of `ℝ²`, and any `R_max > R₀ := dist(0, ∂A)`, there exists an orbit
exit arc and a complementary circular arc on `‖z‖ = R₀` enclosing a Jordan domain `U ⊆ A`
disjoint from `closedBall 0 R₀` whose closure avoids `0` and equilibria of `F`. -/
theorem exists_exit_arc_jordanDomain_zero
    {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ 1 F)
    (h0 : F 0 = 0) (hH : ∀ p, IsHurwitz2 (planarJac F p))
    (hne : _root_.ODE.regionOfAttraction F 0 ≠ Set.univ) :
    let e := _root_.ODE.prodComplexEquiv
    let A := _root_.ODE.regionOfAttraction F 0
    ∃ (R₀ M₀ : ℝ), 0 < R₀ ∧ 0 ≤ M₀ ∧
      (∀ p, euclidNorm p < R₀ → p ∈ A) ∧
      (∀ p, euclidNorm p = R₀ → euclidNorm (F p) ≤ M₀) ∧
      ∀ R_max : ℝ, R₀ < R_max →
        ∃ (α : ℝ → ℝ × ℝ) (t₁ tStar t₂ θ₁ θ₂ θ_start θ_end : ℝ) (C : ℝ → ℂ),
          t₁ < tStar ∧ tStar < t₂ ∧
          R_max ≤ euclidNorm (α tStar) ∧
          (∀ t ∈ Icc t₁ t₂, α t ∈ A ∧ α t ≠ 0 ∧ R₀ ≤ euclidNorm (α t)) ∧
          (∀ t ∈ Ioo t₁ t₂, R₀ < euclidNorm (α t)) ∧
          euclidNorm (α t₁) = R₀ ∧ euclidNorm (α t₂) = R₀ ∧
          (∀ t, HasDerivAt α (rescaledField F (α t)) t) ∧
          Function.Injective α ∧
          (∀ u ∈ Icc (0 : ℝ) 1, C u = e (α (t₁ + u * (t₂ - t₁)))) ∧
          (∀ u ∈ Icc (1 : ℝ) 2, C u = (R₀ : ℂ) * Complex.exp
            ((((2 - u) * θ_end + (u - 1) * θ_start : ℝ) : ℂ) * Complex.I)) ∧
          θ_start ∈ Icc θ₁ (θ₁ + 2 * Real.pi) ∧
          θ_end = θ₂ ∧ θ₁ < θ₂ ∧ θ₂ < θ₁ + 2 * Real.pi ∧
          (θ_start = θ₁ ∨ θ_start = θ₁ + 2 * Real.pi) ∧
          TauCeti.IsPiecewiseC1On C 0 2 ∧ C 0 = C 2 ∧ InjOn C (Ico 0 2) ∧
          (TauCeti.Contour.jordanSign C 0 2 = 1 ∨ TauCeti.Contour.jordanSign C 0 2 = -1) ∧
          (0 : ℂ) ∉ TauCeti.filledHull (C '' Icc 0 2) ∧
          Disjoint (TauCeti.jordanInside (C '' Icc 0 2)) (Metric.closedBall 0 R₀) ∧
          (∀ p, e p ∈ TauCeti.jordanInside (C '' Icc 0 2) → p ∈ A) ∧
          (∀ p, e p ∈ closure (TauCeti.jordanInside (C '' Icc 0 2)) → p ≠ 0 ∧ F p ≠ 0) := by
  intro e A
  have hA_open : IsOpen A := isOpen_regionOfAttraction_of_hurwitz hF h0 (hH 0)
  have h0_mem : (0 : ℝ × ℝ) ∈ A := by
    dsimp only [A]
    rw [regionOfAttraction_eq_rescaled hF h0, mem_ofPred_eq]
    have hconst : (fun t : ℝ ↦ rescaledFlow F t 0) = fun _ ↦ 0 := by
      have hsol := rescaledFlow_isTwoSidedODESol hF 0
      have h0sol : PaperLib.ODE.IsTwoSidedODESol (rescaledField F) Set.univ 0 (fun _ ↦ 0) :=
        ⟨rfl, fun _ ↦ mem_univ _, fun t ↦ by
          simpa [rescaledField_def, h0] using hasDerivAt_const t (0 : ℝ × ℝ)⟩
      obtain ⟨_, _, huniq⟩ := existsUnique_isTwoSidedODESol_rescaledField hF 0
      exact (huniq _ hsol).trans (huniq _ h0sol).symm
    rw [hconst]; exact tendsto_const_nhds
  have hfr_ne : (frontier A).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, ← isClopen_iff_frontier_eq_empty] at hemp
    rcases isClopen_iff.mp hemp with hemp' | huniv'
    · exact absurd h0_mem (by simp [hemp'])
    · exact hne huniv'
  let Ae : Set ℂ := e '' A
  have hAe_open : IsOpen Ae := e.toHomeomorph.isOpen_image.mpr hA_open
  have hfr_Ae : frontier Ae = e '' frontier A := e.toHomeomorph.image_frontier A |>.symm
  obtain ⟨q₀, hq₀⟩ := hfr_ne
  let w₀ : ℂ := e q₀
  have hw₀ : w₀ ∈ frontier Ae := hfr_Ae ▸ ⟨q₀, hq₀, rfl⟩
  let K₀ : Set ℂ := frontier Ae ∩ Metric.closedBall 0 ‖w₀‖
  have hK₀ : IsCompact K₀ := (isCompact_closedBall 0 ‖w₀‖).inter_left isClosed_frontier
  have hK₀_ne : K₀.Nonempty := ⟨w₀, hw₀, mem_closedBall_zero_iff.mpr le_rfl⟩
  obtain ⟨w_min, hw_min_K, hw_min⟩ := hK₀.exists_isMinOn hK₀_ne continuous_norm.continuousOn
  have hw_min_fr : w_min ∈ frontier Ae := hw_min_K.1
  let qStar : ℝ × ℝ := e.symm w_min
  have hqStar : qStar ∈ frontier A := by
    obtain ⟨q, hq, hqe⟩ := hfr_Ae ▸ hw_min_fr
    simpa [qStar, ← hqe] using hq
  let R₀ : ℝ := ‖w_min‖
  have hR₀ : 0 < R₀ := by
    rw [norm_pos_iff]
    intro hw0
    have : (0 : ℝ × ℝ) ∈ frontier A := by simpa [qStar, hw0] using hqStar
    exact this.2 (by simpa [hA_open.interior_eq] using h0_mem)
  have h_min_all : ∀ z ∈ frontier Ae, R₀ ≤ ‖z‖ := fun z hz ↦ by
    by_cases hzb : z ∈ Metric.closedBall (0 : ℂ) ‖w₀‖
    · exact hw_min ⟨hz, hzb⟩
    · rw [mem_closedBall_zero_iff, not_le] at hzb
      exact (hw_min ⟨hw₀, mem_closedBall_zero_iff.mpr le_rfl⟩).trans hzb.le
  have h_ball_A : ∀ p, euclidNorm p < R₀ → p ∈ A := fun p hp ↦ by
    rw [euclidNorm_eq_complex] at hp
    have hsub : Metric.ball (0 : ℂ) R₀ ⊆ Ae := by
      have hdisj : Disjoint (Metric.ball (0 : ℂ) R₀) (frontier Ae) :=
        Set.disjoint_left.mpr fun z hz hfr ↦ by
          have := h_min_all z hfr
          rw [mem_ball_zero_iff] at hz; linarith
      have hcl : IsClopen {z : Metric.ball (0 : ℂ) R₀ | (z : ℂ) ∈ Ae} := by
        refine ⟨?_, hAe_open.preimage continuous_subtype_val⟩
        have heq : {z : Metric.ball (0 : ℂ) R₀ | (z : ℂ) ∈ Ae} =
            {z : Metric.ball (0 : ℂ) R₀ | (z : ℂ) ∈ closure Ae} := by
          ext ⟨z, hz⟩
          refine ⟨fun h ↦ subset_closure h, fun h ↦ ?_⟩
          by_contra hnot
          exact Set.disjoint_left.mp hdisj hz ⟨h, by rwa [hAe_open.interior_eq]⟩
        rw [heq]; exact isClosed_closure.preimage continuous_subtype_val
      have : PreconnectedSpace (Metric.ball (0 : ℂ) R₀) :=
        Subtype.preconnectedSpace (convex_ball (0 : ℂ) R₀).isPreconnected
      have h0b : (⟨0, Metric.mem_ball_self hR₀⟩ : Metric.ball (0 : ℂ) R₀) ∈
          {z : Metric.ball (0 : ℂ) R₀ | (z : ℂ) ∈ Ae} := ⟨0, h0_mem, map_zero e⟩
      have huniv : {z : Metric.ball (0 : ℂ) R₀ | (z : ℂ) ∈ Ae} = Set.univ :=
        (isClopen_iff.mp hcl).elim (fun hemp ↦ by simp [hemp] at h0b) id
      intro z hz
      have hmem : (⟨z, hz⟩ : Metric.ball (0 : ℂ) R₀) ∈
          {z : Metric.ball (0 : ℂ) R₀ | (z : ℂ) ∈ Ae} := by rw [huniv]; exact mem_univ _
      exact hmem
    obtain ⟨q, hq, hqe⟩ := hsub (mem_ball_zero_iff.mpr hp)
    exact (e.injective hqe) ▸ hq
  have hS_comp : IsCompact (Metric.sphere (0 : ℂ) R₀) := isCompact_sphere 0 R₀
  have hS_ne : (Metric.sphere (0 : ℂ) R₀).Nonempty :=
    ⟨(R₀ : ℂ), by simp [Complex.norm_real, abs_of_pos hR₀]⟩
  obtain ⟨z_m, -, hz_m⟩ := hS_comp.exists_isMaxOn hS_ne
    ((continuous_norm.comp (e.continuous.comp (hF.continuous.comp e.symm.continuous))).continuousOn)
  let M₀ : ℝ := ‖e (F (e.symm z_m))‖
  have hM₀_nn : 0 ≤ M₀ := norm_nonneg _
  have hM₀ : ∀ p, euclidNorm p = R₀ → euclidNorm (F p) ≤ M₀ := fun p hp ↦ by
    dsimp only [M₀] at ⊢
    rw [euclidNorm_eq_complex] at hp ⊢
    have hmax := hz_m (mem_sphere_zero_iff_norm.mpr hp)
    change ‖e (F (e.symm (e p)))‖ ≤ M₀ at hmax
    rwa [e.symm_apply_apply] at hmax
  refine ⟨R₀, M₀, hR₀, hM₀_nn, h_ball_A, hM₀, fun R_max hR_max ↦ ?_⟩
  obtain ⟨hfront_esc, hesc_fwd, -⟩ :=
    escapesToInfinity_of_mem_frontier_regionOfAttraction hF h0 hH hqStar
  have ht_far : ∃ t_far > (0 : ℝ), R_max + 1 < euclidNorm (rescaledFlow F t_far qStar) := by
    obtain ⟨T, hT⟩ := (tendsto_atTop_atTop.mp (hesc_fwd : Tendsto _ atTop atTop)) (R_max + 2)
    refine ⟨max T 1, by positivity, ?_⟩
    have h1 := prod_norm_le_euclidNorm (rescaledFlow F (max T 1) qStar)
    linarith [hT (max T 1) (le_max_left _ _)]
  obtain ⟨t_far, ht_far_pos, hfar_gt⟩ := ht_far
  have hflow_cont : Continuous (fun p : ℝ × ℝ ↦ rescaledFlow F t_far p) :=
    (rescaledFlow_continuous hF).comp (continuous_const.prodMk continuous_id)
  obtain ⟨δ_c, hδ_c, hball_far⟩ := Metric.continuousAt_iff.mp
    ((continuous_norm.comp (e.continuous.comp hflow_cont)).continuousAt (x := qStar))
    1 one_pos
  set ε_p : ℝ := min (1 / 2 : ℝ) (δ_c / (2 * (‖qStar‖ + 1)))
  have hε_p_pos : 0 < ε_p := lt_min (by norm_num) (by positivity)
  let p_n : ℝ × ℝ := (1 - ε_p) • qStar
  have hpn_norm : euclidNorm p_n < R₀ := by
    have heq : e p_n = ((1 - ε_p : ℝ) : ℂ) * w_min := by
      simp [p_n, qStar, map_smul, Complex.real_smul]
    rw [euclidNorm_eq_complex, heq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [min_le_left (1 / 2 : ℝ) (δ_c / (2 * (‖qStar‖ + 1)))] : 0 < 1 - ε_p)]
    have : ‖w_min‖ = R₀ := rfl
    nlinarith [hR₀, hε_p_pos]
  have hpn_A : p_n ∈ A := h_ball_A p_n hpn_norm
  have hpn_far : R_max < euclidNorm (rescaledFlow F t_far p_n) := by
    have hdist : dist p_n qStar < δ_c := by
      rw [dist_eq_norm, show p_n - qStar = (-ε_p) • qStar by dsimp only [p_n]; module,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hε_p_pos]
      calc ε_p * ‖qStar‖ ≤ (δ_c / (2 * (‖qStar‖ + 1))) * ‖qStar‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        _ < δ_c := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖qStar‖ + 1))]
            nlinarith [hδ_c, norm_nonneg qStar]
    have h1 := hball_far hdist
    dsimp only [Function.comp_apply] at h1
    rw [Real.dist_eq, abs_lt] at h1
    rw [euclidNorm_eq_complex] at hfar_gt ⊢
    change ‖e (rescaledFlow F t_far qStar)‖ > R_max + 1 at hfar_gt
    linarith [h1.1]
  let α : ℝ → ℝ × ℝ := fun t ↦ rescaledFlow F t p_n
  have hα_sol := rescaledFlow_isTwoSidedODESol hF p_n
  have hα_deriv : ∀ t, HasDerivAt α (rescaledField F (α t)) t := hα_sol.hasDerivAt
  have hα_cont : Continuous α := hα_sol.continuous
  have hα_lim : Tendsto α atTop (𝓝 0) := by
    dsimp only [A] at hpn_A
    rwa [regionOfAttraction_eq_rescaled hF h0, mem_ofPred_eq] at hpn_A
  have hlip : LocallyLipschitzOn Set.univ (rescaledField F) := fun x _ ↦
    let ⟨L, s, hs, hLs⟩ := ((rescaledField_contDiff hF).contDiffAt (x := x)).exists_lipschitzOnWith
    ⟨L, s, nhdsWithin_le_nhds hs, hLs⟩
  have hα_ne0 : ∀ t, α t ≠ 0 := fun t ht ↦ by
    have h0sol : PaperLib.ODE.IsTwoSidedODESol (rescaledField F) Set.univ (0 : ℝ × ℝ)
        (fun _ ↦ (0 : ℝ × ℝ)) :=
      ⟨rfl, fun _ ↦ mem_univ _, fun u ↦
        (hasDerivAt_const u (0 : ℝ × ℝ)).congr_deriv (by rw [rescaledField_def, h0, smul_zero])⟩
    have hconst : α = fun _ ↦ 0 := funext fun s ↦ by
      have hsh := hα_sol.shift t
      dsimp only [α] at ht
      rw [ht] at hsh
      have heq := PaperLib.ODE.eqOn_univ_of_isTwoSidedODESol hlip hsh h0sol (mem_univ (s - t))
      dsimp only [α] at heq ⊢; rwa [sub_add_cancel] at heq
    have : euclidNorm (α t_far) = 0 := by rw [hconst, euclidNorm_def]; simp
    linarith [hR₀, hR_max, hpn_far]
  have hα_inj : Function.Injective α := by
    rcases PaperLib.ODE.injective_or_periodic_of_isTwoSidedODESol hlip hα_sol with
      hinj | ⟨T, hT, hper⟩
    · exact hinj
    · exfalso
      have h0lim : Tendsto (fun k : ℕ ↦ α ((k : ℝ) * T)) atTop (𝓝 0) :=
        hα_lim.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hT)
      have hconst_k : (fun k : ℕ ↦ α ((k : ℝ) * T)) = fun _ ↦ α 0 := by
        funext k; induction k with
        | zero => simp
        | succ k ih =>
          have hstep := hper ((k : ℝ) * T); dsimp only at hstep
          dsimp only [α] at ih ⊢; rw [Nat.cast_succ, add_mul, one_mul, hstep, ih]
      rw [hconst_k] at h0lim
      exact hα_ne0 0 (tendsto_nhds_unique tendsto_const_nhds h0lim)
  obtain ⟨t_end, ht_end_gt, ht_end_lt⟩ : ∃ t_end > t_far, euclidNorm (α t_end) < R₀ := by
    have h0_en : euclidNorm (0 : ℝ × ℝ) = 0 := by rw [euclidNorm_eq_complex, map_zero, norm_zero]
    have hc : Continuous (fun p : ℝ × ℝ ↦ euclidNorm p) := by
      simp_rw [euclidNorm_eq_complex]; exact continuous_norm.comp e.continuous
    have he_lim : Tendsto (fun t ↦ euclidNorm (α t)) atTop (𝓝 0) := by
      simpa [Function.comp_def, h0_en] using hc.continuousAt.tendsto.comp hα_lim
    obtain ⟨T, hT⟩ := eventually_atTop.mp (he_lim (Iio_mem_nhds hR₀))
    exact ⟨max T (t_far + 1), by linarith [le_max_right T (t_far + 1)],
      hT (max T (t_far + 1)) (le_max_left _ _)⟩
  let r_fn : ℝ → ℝ := fun t ↦ euclidNorm (α t)
  have hr_cont : Continuous r_fn := by
    simp_rw [r_fn, euclidNorm_eq_complex]; exact continuous_norm.comp (e.continuous.comp hα_cont)
  let S₁ : Set ℝ := {t ∈ Icc 0 t_far | r_fn t ≤ R₀}
  have h0_S₁ : (0 : ℝ) ∈ S₁ :=
    ⟨⟨le_rfl, ht_far_pos.le⟩, by simpa [r_fn, α, hα_sol.apply_zero] using hpn_norm.le⟩
  have hS₁_ne : S₁.Nonempty := ⟨0, h0_S₁⟩
  have hS₁_bdd : BddAbove S₁ := ⟨t_far, fun _ (h : _ ∈ Icc 0 t_far ∧ _) ↦ h.1.2⟩
  set t₁ := sSup S₁
  have ht₁_mem : t₁ ∈ Icc 0 t_far := ⟨le_csSup hS₁_bdd h0_S₁, csSup_le hS₁_ne fun _ h ↦ h.1.2⟩
  have ht₁_in : t₁ ∈ S₁ :=
    (isClosed_Icc.inter (isClosed_le hr_cont continuous_const)).csSup_mem hS₁_ne hS₁_bdd
  have ht₁_lt : t₁ < t_far := lt_of_le_of_ne ht₁_mem.2 fun h ↦ by
    have : r_fn t_far ≤ R₀ := h ▸ ht₁_in.2; linarith [hpn_far, hR_max]
  have hr₁_gt : ∀ t ∈ Ioo t₁ t_far, R₀ < r_fn t := fun t ht ↦ by
    by_contra hle; exact (not_lt_of_ge (le_csSup hS₁_bdd
      ⟨⟨ht₁_mem.1.trans ht.1.le, ht.2.le⟩, not_lt.mp hle⟩)) ht.1
  have hr₁_eq : r_fn t₁ = R₀ := le_antisymm ht₁_in.2 (isClosed_Ici.mem_of_tendsto
    (hr_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (Eventually.mono (Ioo_mem_nhdsGT ht₁_lt) fun t ht ↦ (hr₁_gt t ht).le))
  let S₂ : Set ℝ := {t ∈ Icc t_far t_end | r_fn t ≤ R₀}
  have hend_S₂ : t_end ∈ S₂ := ⟨⟨ht_end_gt.le, le_rfl⟩, ht_end_lt.le⟩
  have hS₂_ne : S₂.Nonempty := ⟨t_end, hend_S₂⟩
  have hS₂_bdd : BddBelow S₂ := ⟨t_far, fun _ (h : _ ∈ Icc t_far t_end ∧ _) ↦ h.1.1⟩
  set t₂ := sInf S₂
  have ht₂_mem : t₂ ∈ Icc t_far t_end := ⟨le_csInf hS₂_ne fun _ h ↦ h.1.1, csInf_le hS₂_bdd hend_S₂⟩
  have ht₂_in : t₂ ∈ S₂ :=
    (isClosed_Icc.inter (isClosed_le hr_cont continuous_const)).csInf_mem hS₂_ne hS₂_bdd
  have ht₂_gt : t_far < t₂ := lt_of_le_of_ne ht₂_mem.1 fun h ↦ by
    have : r_fn t_far ≤ R₀ := h.symm ▸ ht₂_in.2; linarith [hpn_far, hR_max]
  have hr₂_gt : ∀ t ∈ Ioo t_far t₂, R₀ < r_fn t := fun t ht ↦ by
    by_contra hle; exact (not_lt_of_ge (csInf_le hS₂_bdd
      ⟨⟨ht.1.le, ht.2.le.trans ht₂_mem.2⟩, not_lt.mp hle⟩)) ht.2
  have hr₂_eq : r_fn t₂ = R₀ := le_antisymm ht₂_in.2 (isClosed_Ici.mem_of_tendsto
    (hr_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (Eventually.mono (Ioo_mem_nhdsLT ht₂_gt) fun t ht ↦ (hr₂_gt t ht).le))
  have ht₁₂ : t₁ < t₂ := ht₁_lt.trans ht₂_gt
  have hioo_gt : ∀ t ∈ Ioo t₁ t₂, R₀ < r_fn t := fun t ht ↦ by
    rcases lt_trichotomy t t_far with h | rfl | h
    · exact hr₁_gt t ⟨ht.1, h⟩
    · exact hR_max.trans hpn_far
    · exact hr₂_gt t ⟨h, ht.2⟩
  have hicc_ge : ∀ t ∈ Icc t₁ t₂, R₀ ≤ r_fn t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | h1
    · exact hr₁_eq.ge
    · rcases eq_or_lt_of_le ht.2 with rfl | h2
      · exact hr₂_eq.ge
      · exact (hioo_gt t ⟨h1, h2⟩).le
  obtain ⟨tStar, htStar_mem, htStar_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨t_far, ht₁_lt.le, ht₂_gt.le⟩ hr_cont.continuousOn
  have hr_far : R_max < r_fn t_far := hpn_far
  have htStar_ioo : tStar ∈ Ioo t₁ t₂ := by
    have hle : r_fn t_far ≤ r_fn tStar := htStar_max ⟨ht₁_lt.le, ht₂_gt.le⟩
    refine ⟨lt_of_le_of_ne htStar_mem.1 fun h ↦ ?_, lt_of_le_of_ne htStar_mem.2 fun h ↦ ?_⟩
    · have h1 : r_fn tStar = R₀ := h ▸ hr₁_eq
      linarith only [hle, h1, hr_far, hR_max]
    · have h2 : r_fn tStar = R₀ := h.symm ▸ hr₂_eq
      linarith only [hle, h2, hr_far, hR_max]
  have hr_max_le : R_max ≤ r_fn tStar := hr_far.le.trans (htStar_max ⟨ht₁_lt.le, ht₂_gt.le⟩)
  have hα_A : ∀ t, α t ∈ A := fun t ↦ by
    dsimp only [A]
    rw [regionOfAttraction_eq_rescaled hF h0, mem_ofPred_eq]
    have hsh : (fun s : ℝ ↦ rescaledFlow F s (α t)) = fun s ↦ α (s + t) := by
      funext s; exact (rescaledFlow_add hF s t p_n).symm
    rw [hsh]
    exact hα_lim.comp (tendsto_atTop_add_const_right atTop t tendsto_id)
  let z₁ : ℂ := e (α t₁)
  let z₂ : ℂ := e (α t₂)
  have hz₁_norm : ‖z₁‖ = R₀ := by
    dsimp only [z₁]; rw [← euclidNorm_eq_complex]; exact hr₁_eq
  have hz₂_norm : ‖z₂‖ = R₀ := by
    dsimp only [z₂]; rw [← euclidNorm_eq_complex]; exact hr₂_eq
  have hz₁₂_ne : z₁ ≠ z₂ := fun h ↦ ht₁₂.ne (hα_inj (e.injective h))
  let θ₁ : ℝ := Complex.arg z₁
  have hz₁_exp : z₁ = (R₀ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) := by
    simpa [θ₁, hz₁_norm] using (Complex.norm_mul_exp_arg_mul_I z₁).symm
  let φ : ℝ := Complex.arg (z₂ / z₁)
  have hφ_ne0 : φ ≠ 0 := by
    intro h0_φ
    have hz1_ne : z₁ ≠ 0 := by rw [← norm_pos_iff, hz₁_norm]; exact hR₀
    have hnorm : ‖z₂ / z₁‖ = 1 := by simp [hz₁_norm, hz₂_norm, hR₀.ne']
    have h1 := Complex.norm_mul_exp_arg_mul_I (z₂ / z₁)
    rw [hnorm, Complex.ofReal_one, one_mul, show Complex.arg (z₂ / z₁) = φ from rfl, h0_φ] at h1
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h1
    exact hz₁₂_ne ((div_eq_one_iff_eq hz1_ne).mp h1.symm).symm
  let θ₂ : ℝ := if 0 < φ then θ₁ + φ else θ₁ + φ + 2 * Real.pi
  have hθ₂_mem : θ₁ < θ₂ ∧ θ₂ < θ₁ + 2 * Real.pi := by
    have hφ_mem : φ ∈ Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc _
    dsimp only [θ₂]
    split_ifs with hφ
    · exact ⟨by linarith, by linarith [hφ_mem.2, Real.pi_pos]⟩
    · have hφ_lt : φ < 0 := lt_of_le_of_ne (not_lt.mp hφ) hφ_ne0
      exact ⟨by linarith [hφ_mem.1], by linarith⟩
  have hz₂_exp : z₂ = (R₀ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) := by
    have hz1_ne : z₁ ≠ 0 := by rw [← norm_pos_iff, hz₁_norm]; exact hR₀
    have hnorm : ‖z₂ / z₁‖ = 1 := by simp [hz₁_norm, hz₂_norm, hR₀.ne']
    have hφ_exp : Complex.exp ((φ : ℂ) * Complex.I) = z₂ / z₁ := by
      have h1 := Complex.norm_mul_exp_arg_mul_I (z₂ / z₁)
      rwa [hnorm, Complex.ofReal_one, one_mul] at h1
    have hθ₂_exp : Complex.exp ((θ₂ : ℂ) * Complex.I) =
        Complex.exp ((θ₁ : ℂ) * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I) := by
      dsimp only [θ₂]
      split_ifs
      · push_cast; rw [add_mul, Complex.exp_add]
      · push_cast
        rw [show ((θ₁ + φ + 2 * Real.pi : ℂ) * Complex.I) =
            (θ₁ * Complex.I + φ * Complex.I) + 2 * Real.pi * Complex.I by ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.exp_add]
    rw [hθ₂_exp, ← mul_assoc, ← hz₁_exp, hφ_exp, mul_div_cancel₀ z₂ hz1_ne]
  let arc_z : ℝ → ℂ := fun u ↦ e (α (t₁ + u * (t₂ - t₁)))
  have harc_z_c1 : ContDiff ℝ 1 arc_z := by
    have hα_c1 : ContDiff ℝ 1 α :=
      (rescaledFlow_contDiff hF).comp (contDiff_id.prodMk contDiff_const)
    exact e.contDiff.comp (hα_c1.comp (contDiff_const.add (contDiff_id.mul contDiff_const)))
  let mkCurve : ℝ → ℝ → ℂ := fun θ_s u ↦
    if u ≤ 1 then arc_z u else
      (R₀ : ℂ) * Complex.exp ((((2 - u) * θ₂ + (u - 1) * θ_s : ℝ) : ℂ) * Complex.I)
  have hmkCurve_props : ∀ θ_s : ℝ, (θ_s = θ₁ ∨ θ_s = θ₁ + 2 * Real.pi) →
      TauCeti.IsPiecewiseC1On (mkCurve θ_s) 0 2 ∧
      mkCurve θ_s 0 = mkCurve θ_s 2 ∧
      InjOn (mkCurve θ_s) (Ico 0 2) ∧
      (∀ t ∈ Icc (0 : ℝ) 2, mkCurve θ_s t ≠ 0) ∧
      (TauCeti.Contour.jordanSign (mkCurve θ_s) 0 2 = 1 ∨
        TauCeti.Contour.jordanSign (mkCurve θ_s) 0 2 = -1) := by
    intro θ_s hθ_s
    let arc_A : ℝ → ℂ := fun u ↦
      (R₀ : ℂ) * Complex.exp ((((2 - u) * θ₂ + (u - 1) * θ_s : ℝ) : ℂ) * Complex.I)
    have harc_A_c1 : ContDiff ℝ 1 arc_A := by
      have hlin : ContDiff ℝ 1 (fun u : ℝ ↦ (2 - u) * θ₂ + (u - 1) * θ_s) := by fun_prop
      exact contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp hlin).mul contDiff_const).cexp
    have hb1 : arc_z 1 = arc_A 1 := by
      dsimp only [arc_z, arc_A, z₂] at hz₂_exp ⊢
      rw [one_mul, add_sub_cancel, hz₂_exp]; congr 2; congr 1
      exact_mod_cast (by ring : θ₂ = (2 - (1 : ℝ)) * θ₂ + ((1 : ℝ) - 1) * θ_s)
    have hpc1 : TauCeti.IsPiecewiseC1On (mkCurve θ_s) 0 2 :=
      (TauCeti.IsPiecewiseC1On.of_contDiffOn harc_z_c1.contDiffOn).if_le
        (TauCeti.IsPiecewiseC1On.of_contDiffOn harc_A_c1.contDiffOn)
        zero_le_one one_le_two hb1
    have hcl : mkCurve θ_s 0 = mkCurve θ_s 2 := by
      dsimp only [mkCurve, arc_z]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num : (0 : ℝ) ≤ 1) h),
        ite_eq_right_iff.mpr (fun h ↦ by norm_num at h), zero_mul, add_zero,
        show (2 - (2 : ℝ)) * θ₂ + ((2 : ℝ) - 1) * θ_s = θ_s by ring]
      dsimp only [z₁] at hz₁_exp
      rcases hθ_s with rfl | rfl
      · exact hz₁_exp
      · rw [hz₁_exp]; congr 1
        rw [show ((θ₁ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
            (θ₁ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hinj_C : InjOn (mkCurve θ_s) (Ico 0 2) :=
      injOn_exitCurve hR₀ ht₁₂ hθ₂_mem hθ_s hα_inj hioo_gt hz₁_exp hz₂_exp
    have hav : ∀ t ∈ Icc (0 : ℝ) 2, mkCurve θ_s t ≠ 0 := fun t ht ↦ by
      rw [← norm_pos_iff]
      dsimp only [mkCurve]
      split_ifs with ht1
      · dsimp only [arc_z]
        rw [← euclidNorm_eq_complex]
        exact hR₀.trans_le (hicc_ge (t₁ + t * (t₂ - t₁))
          ⟨by nlinarith [ht.1, ht₁₂], by nlinarith [ht1, ht₁₂]⟩)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₀,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hR₀
    have hderiv_mid : HasDerivAt (mkCurve θ_s)
        ((R₀ : ℂ) * (((θ_s - θ₂ : ℝ) : ℂ) * Complex.I * Complex.exp
          ((((2 - (3 / 2 : ℝ)) * θ₂ + ((3 / 2 : ℝ) - 1) * θ_s : ℝ) : ℂ) * Complex.I)))
        (3 / 2 : ℝ) := by
      have hA_d : HasDerivAt arc_A
          ((R₀ : ℂ) * (((θ_s - θ₂ : ℝ) : ℂ) * Complex.I * Complex.exp
            ((((2 - (3 / 2 : ℝ)) * θ₂ + ((3 / 2 : ℝ) - 1) * θ_s : ℝ) : ℂ) * Complex.I)))
          (3 / 2 : ℝ) := by
        have hlin : HasDerivAt (fun u : ℝ ↦ (((2 - u) * θ₂ + (u - 1) * θ_s : ℝ) : ℂ) * Complex.I)
            (((θ_s - θ₂ : ℝ) : ℂ) * Complex.I) (3 / 2 : ℝ) := by
          have h1 : HasDerivAt (fun u : ℝ ↦ (2 - u) * θ₂ + (u - 1) * θ_s)
              (θ_s - θ₂) (3 / 2 : ℝ) :=
            ((((hasDerivAt_const (3 / 2 : ℝ) (2 : ℝ)).sub (hasDerivAt_id _)).mul_const
              θ₂).add (((hasDerivAt_id (3 / 2 : ℝ)).sub
              (hasDerivAt_const _ (1 : ℝ))).mul_const θ_s)).congr_deriv (by ring)
          exact (h1.ofReal_comp).mul_const Complex.I
        exact (((hlin.cexp).const_mul (R₀ : ℂ))).congr_deriv (by ring)
      refine hA_d.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2)] with u hu
      simp [mkCurve, not_le.mpr hu, arc_A]
    have hv_ne : (R₀ : ℂ) * (((θ_s - θ₂ : ℝ) : ℂ) * Complex.I * Complex.exp
        ((((2 - (3 / 2 : ℝ)) * θ₂ + ((3 / 2 : ℝ) - 1) * θ_s : ℝ) : ℂ) * Complex.I)) ≠ 0 := by
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hR₀.ne')
        (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) Complex.I_ne_zero)
          (Complex.exp_ne_zero _))
      rcases hθ_s with rfl | rfl <;> linarith [hθ₂_mem.1, hθ₂_mem.2]
    exact ⟨hpc1, hcl, hinj_C, hav,
      (jordanSign_pm_one_and_side_of_hasDerivAt (by norm_num) hpc1 hcl hinj_C
        (by norm_num : (3 / 2 : ℝ) ∈ Ioo 0 2) hderiv_mid hv_ne).1⟩
  obtain ⟨hpc1_1, hcl_1, hinj_1, hav_1, hj_1⟩ := hmkCurve_props θ₁ (Or.inl rfl)
  obtain ⟨hpc1_2, hcl_2, hinj_2, hav_2, hj_2⟩ := hmkCurve_props (θ₁ + 2 * Real.pi) (Or.inr rfl)
  have hw_diff :
      TauCeti.Contour.windingNumber (mkCurve (θ₁ + 2 * Real.pi)) 0 2 0 -
        TauCeti.Contour.windingNumber (mkCurve θ₁) 0 2 0 = 1 := by
    have harc_z_pc1 : TauCeti.IsPiecewiseC1On arc_z 0 1 :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn harc_z_c1.contDiffOn
    have harc_z_av : ∀ t ∈ Icc (0 : ℝ) 1, arc_z t ≠ 0 := fun t ht ↦ by
      simpa [mkCurve, ht.2] using hav_1 t ⟨ht.1, ht.2.trans (by norm_num)⟩
    let aA := fun θ_s u ↦
      (R₀ : ℂ) * Complex.exp ((((2 - u) * θ₂ + (u - 1) * θ_s : ℝ) : ℂ) * Complex.I)
    have haA_pc1 : ∀ θ_s, TauCeti.IsPiecewiseC1On (aA θ_s) 1 2 := fun θ_s ↦ by
      have hc : ContDiff ℝ 1 (aA θ_s) := by
        have hlin : ContDiff ℝ 1 (fun u : ℝ ↦ (2 - u) * θ₂ + (u - 1) * θ_s) := by fun_prop
        exact contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp hlin).mul contDiff_const).cexp
      exact TauCeti.IsPiecewiseC1On.of_contDiffOn hc.contDiffOn
    have haA_av : ∀ θ_s t, t ∈ Icc (1 : ℝ) 2 → aA θ_s t ≠ 0 := fun θ_s t _ ↦
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hR₀.ne') (Complex.exp_ne_zero _)
    have haA_w : ∀ θ_s, TauCeti.Contour.windingNumber (aA θ_s) 1 2 0 =
        (((θ_s - θ₂ : ℝ) / (2 * Real.pi) : ℝ) : ℂ) := fun θ_s ↦ by
      have hint : IntervalIntegrable (fun t ↦ (aA θ_s t - 0)⁻¹ * deriv (aA θ_s) t) volume 1 2 :=
        intervalIntegrable_logDeriv_of_isPiecewiseC1On one_le_two (haA_pc1 θ_s) (haA_av θ_s)
      rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance (haA_pc1 θ_s).continuousOn
        (by rw [uIcc_of_le one_le_two]; exact haA_av θ_s) hint]
      have hconst : ∀ t : ℝ,
          (aA θ_s t - 0)⁻¹ * deriv (aA θ_s) t = ((θ_s - θ₂ : ℝ) : ℂ) * Complex.I := by
        intro t
        have hlin : HasDerivAt (fun u : ℝ ↦ (((2 - u) * θ₂ + (u - 1) * θ_s : ℝ) : ℂ) * Complex.I)
            (((θ_s - θ₂ : ℝ) : ℂ) * Complex.I) t := by
          have h1 : HasDerivAt (fun u : ℝ ↦ (2 - u) * θ₂ + (u - 1) * θ_s) (θ_s - θ₂) t :=
            ((((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)).mul_const θ₂).add
              (((hasDerivAt_id t).sub (hasDerivAt_const t (1 : ℝ))).mul_const θ_s)).congr_deriv
              (by ring)
          exact (h1.ofReal_comp).mul_const Complex.I
        have hd := ((hlin.cexp).const_mul (R₀ : ℂ)).deriv
        have hne : aA θ_s t ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr hR₀.ne') (Complex.exp_ne_zero _)
        rw [sub_zero, show deriv (aA θ_s) t = aA θ_s t * (((θ_s - θ₂ : ℝ) : ℂ) * Complex.I) by
          dsimp only [aA]; rw [hd]; ring]
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      simp_rw [hconst]
      rw [intervalIntegral.integral_const, Complex.real_smul]
      push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]; ring
    have hw_bd : ∀ θ_s, arc_z 1 = aA θ_s 1 := fun θ_s ↦ by
      dsimp only [arc_z, aA, z₂] at hz₂_exp ⊢
      rw [one_mul, add_sub_cancel, hz₂_exp]; congr 2; congr 1
      exact_mod_cast (by ring : θ₂ = (2 - (1 : ℝ)) * θ₂ + ((1 : ℝ) - 1) * θ_s)
    have hw1 := windingNumber_if_le zero_le_one one_le_two harc_z_pc1 (haA_pc1 θ₁)
      (hw_bd θ₁) harc_z_av (haA_av θ₁)
    have hw2 := windingNumber_if_le zero_le_one one_le_two harc_z_pc1 (haA_pc1 (θ₁ + 2 * Real.pi))
      (hw_bd (θ₁ + 2 * Real.pi)) harc_z_av (haA_av (θ₁ + 2 * Real.pi))
    change TauCeti.Contour.windingNumber (fun t ↦ if t ≤ 1 then arc_z t else aA θ₁ t) 0 2 0 = _
      at hw1
    change TauCeti.Contour.windingNumber
      (fun t ↦ if t ≤ 1 then arc_z t else aA (θ₁ + 2 * Real.pi) t) 0 2 0 = _ at hw2
    rw [hw2, hw1, haA_w, haA_w]
    push_cast
    field_simp [Real.pi_ne_zero]
    ring
  have hnot_both : (0 : ℂ) ∉ TauCeti.filledHull (mkCurve θ₁ '' Icc 0 2) ∨
      (0 : ℂ) ∉ TauCeti.filledHull (mkCurve (θ₁ + 2 * Real.pi) '' Icc 0 2) := by
    by_contra hboth
    rw [not_or, not_not, not_not] at hboth
    have hu02 : uIcc (0 : ℝ) 2 = Icc 0 2 := uIcc_of_le (by norm_num)
    have hre_j : ∀ θ_s, TauCeti.IsPiecewiseC1On (mkCurve θ_s) 0 2 → mkCurve θ_s 0 = mkCurve θ_s 2 →
        InjOn (mkCurve θ_s) (Ico 0 2) → (∀ t ∈ Icc (0 : ℝ) 2, mkCurve θ_s t ≠ 0) →
        (0 : ℂ) ∈ TauCeti.filledHull (mkCurve θ_s '' Icc 0 2) →
        (TauCeti.Contour.windingNumber (mkCurve θ_s) 0 2 0).re =
          (TauCeti.Contour.jordanSign (mkCurve θ_s) 0 2 : ℝ) := fun θ_s hp hc hi ha hm ↦ by
      have hr := Geometry.realWindingNumber_eq_jordanSign_of_mem_filledHull_sdiff
        (by norm_num : (0 : ℝ) < 2) hp hc hi
        ⟨by rwa [hu02], by rintro ⟨t, ht, heq⟩; rw [hu02] at ht; exact ha t ht heq⟩
      rwa [Geometry.realWindingNumber_eq_windingNumber_re hp hc
        (fun t ht ↦ ha t (hu02 ▸ ht))] at hr
    have hr1 := hre_j θ₁ hpc1_1 hcl_1 hinj_1 hav_1 hboth.1
    have hr2 := hre_j (θ₁ + 2 * Real.pi) hpc1_2 hcl_2 hinj_2 hav_2 hboth.2
    have hre : (TauCeti.Contour.windingNumber (mkCurve (θ₁ + 2 * Real.pi)) 0 2 0).re -
        (TauCeti.Contour.windingNumber (mkCurve θ₁) 0 2 0).re = 1 := by
      simpa using congrArg Complex.re hw_diff
    rcases hj_1 with h1 | h1 <;> rcases hj_2 with h2 | h2 <;> simp [h1, h2] at hr1 hr2 <;> linarith
  obtain ⟨θ_start, hθ_start, h0_out⟩ : ∃ θ_start : ℝ,
      (θ_start = θ₁ ∨ θ_start = θ₁ + 2 * Real.pi) ∧
      (0 : ℂ) ∉ TauCeti.filledHull (mkCurve θ_start '' Icc 0 2) :=
    hnot_both.elim (fun h ↦ ⟨θ₁, Or.inl rfl, h⟩) (fun h ↦ ⟨θ₁ + 2 * Real.pi, Or.inr rfl, h⟩)
  obtain ⟨hpc1, hcl, hinj_C, hav, hj_pm⟩ := hmkCurve_props θ_start hθ_start
  let C := mkCurve θ_start
  have hJC : TauCeti.IsJordanCurve (C '' Icc 0 2) :=
    TauCeti.isJordanCurve_image_Icc (by norm_num)
      (hpc1.continuousOn.mono (by rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)])) hcl hinj_C
  have hdisj_ball : Disjoint (TauCeti.jordanInside (C '' Icc 0 2)) (Metric.ball 0 R₀) := by
    have hball_disj : Disjoint (Metric.ball (0 : ℂ) R₀) (C '' Icc 0 2) := by
      rw [Set.disjoint_left]
      rintro _ hb ⟨u, hu, rfl⟩
      rw [mem_ball_zero_iff] at hb
      dsimp only [C, mkCurve] at hb
      split_ifs at hb with hu1
      · have := hicc_ge (t₁ + u * (t₂ - t₁))
          ⟨by nlinarith [hu.1, ht₁₂], by nlinarith [hu1, ht₁₂]⟩
        dsimp only [r_fn] at this; rw [euclidNorm_eq_complex] at this; linarith [hb]
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₀,
          Complex.norm_exp_ofReal_mul_I, mul_one] at hb
        linarith
    rcases hJC.subset_jordanInside_or_jordanOutside (convex_ball (0 : ℂ) R₀).isPreconnected
        hball_disj with hin | hout
    · exfalso
      exact h0_out (TauCeti.jordanInside_subset_filledHull _ (hin (Metric.mem_ball_self hR₀)))
    · exact (TauCeti.disjoint_jordanInside_jordanOutside _).mono_right hout
  have hdisj_cball : Disjoint (TauCeti.jordanInside (C '' Icc 0 2)) (Metric.closedBall 0 R₀) := by
    rw [← closure_ball (0 : ℂ) hR₀.ne']
    exact Disjoint.closure_right hdisj_ball hJC.isOpen_jordanInside
  have h_no_fr : ∀ p ∈ frontier A, e p ∉ TauCeti.jordanInside (C '' Icc 0 2) := fun p hp ↦
    frontier_notMem_exitDomain hF h0 hH hR₀ hθ₂_mem hθ_start h_min_all hα_A
      (fun u hu ↦ by dsimp only [C, mkCurve]; exact ite_eq_left_iff.mpr (fun h ↦ absurd hu h))
      (fun u hu ↦ by dsimp only [C, mkCurve]; exact ite_eq_right_iff.mpr (fun h ↦ absurd h hu))
      harc_z_c1 hcl hJC hdisj_cball hp
  have h_in_A : ∀ p, e p ∈ TauCeti.jordanInside (C '' Icc 0 2) → p ∈ A := by
    let U := TauCeti.jordanInside (C '' Icc 0 2)
    have : PreconnectedSpace U :=
      Subtype.preconnectedSpace hJC.isConnected_jordanInside.isPreconnected
    have hcl : IsClopen {z : U | (z : ℂ) ∈ Ae} := by
      refine ⟨?_, hAe_open.preimage continuous_subtype_val⟩
      have heq : {z : U | (z : ℂ) ∈ Ae} = {z : U | (z : ℂ) ∈ closure Ae} := by
        ext ⟨z, hz⟩
        refine ⟨fun h ↦ subset_closure h, fun h ↦ ?_⟩
        by_contra hnot
        obtain ⟨p, hp, rfl⟩ := hfr_Ae.subset ⟨h, by rwa [hAe_open.interior_eq]⟩
        exact h_no_fr p hp hz
      rw [heq]; exact isClosed_closure.preimage continuous_subtype_val
    have hU_Ae_ne : ({z : U | (z : ℂ) ∈ Ae}).Nonempty := by
      have hmid_C : arc_z (1 / 2) ∈ frontier U := hJC.frontier_jordanInside.symm ▸
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
          by dsimp only [C, mkCurve]; split_ifs <;> [rfl; linarith]⟩
      obtain ⟨δm, hδm, hδm_sub⟩ := Metric.isOpen_iff.mp hAe_open (arc_z (1 / 2)) ⟨_, hα_A _, rfl⟩
      obtain ⟨z, hz_U, hz_ball⟩ := Metric.mem_closure_iff.mp hmid_C.1 δm hδm
      exact ⟨⟨z, hz_U⟩, hδm_sub (Metric.mem_ball.mpr (by simpa [dist_comm] using hz_ball))⟩
    have huniv : {z : U | (z : ℂ) ∈ Ae} = Set.univ :=
      (isClopen_iff.mp hcl).elim (fun hemp ↦ by obtain ⟨x, hx⟩ := hU_Ae_ne; simp [hemp] at hx) id
    intro p hp
    obtain ⟨q, hq, hqe⟩ := show (⟨e p, hp⟩ : U) ∈ {z : U | (z : ℂ) ∈ Ae} from huniv ▸ mem_univ _
    exact (e.injective hqe) ▸ hq
  have h_cl_ne0 : ∀ p, e p ∈ closure (TauCeti.jordanInside (C '' Icc 0 2)) → p ≠ 0 ∧ F p ≠ 0 := by
    intro p hp
    have hp_ne0 : p ≠ 0 :=
      fun hp0 ↦ h0_out (by rw [← hJC.closure_jordanInside, ← map_zero e, ← hp0]; exact hp)
    refine ⟨hp_ne0, fun hFp ↦ ?_⟩
    have hp_Ap : p ∈ _root_.ODE.regionOfAttraction F p := by
      rw [regionOfAttraction_eq_rescaled hF hFp, mem_ofPred_eq]
      obtain ⟨_, _, huniq⟩ := existsUnique_isTwoSidedODESol_rescaledField hF p
      rw [(huniq _ (rescaledFlow_isTwoSidedODESol hF p)).trans (huniq _ ⟨rfl, fun _ ↦ mem_univ _,
        fun t ↦ (hasDerivAt_const t p).congr_deriv (by simp [rescaledField_def, hFp])⟩).symm]
      exact tendsto_const_nhds
    obtain ⟨δp, hδp, hδp_sub⟩ := Metric.isOpen_iff.mp (e.toHomeomorph.isOpen_image.mpr
      (isOpen_regionOfAttraction_of_hurwitz hF hFp (hH p))) (e p) ⟨p, hp_Ap, rfl⟩
    obtain ⟨z, hz_U, hz_ball⟩ := Metric.mem_closure_iff.mp hp δp hδp
    obtain ⟨q, hq_Ap, hqe⟩ := hδp_sub (Metric.mem_ball.mpr (by simpa [dist_comm] using hz_ball))
    have hq_A := h_in_A q (by simpa [← hqe] using hz_U)
    dsimp only [A] at hq_A
    rw [regionOfAttraction_eq_rescaled hF h0, mem_ofPred_eq] at hq_A
    rw [regionOfAttraction_eq_rescaled hF hFp, mem_ofPred_eq] at hq_Ap
    exact hp_ne0 (tendsto_nhds_unique hq_Ap hq_A)
  refine ⟨α, t₁, tStar, t₂, θ₁, θ₂, θ_start, θ₂, C, htStar_ioo.1, htStar_ioo.2, hr_max_le,
    fun t ht ↦ ⟨hα_A t, hα_ne0 t, hicc_ge t ht⟩, hioo_gt, hr₁_eq, hr₂_eq, hα_deriv, hα_inj,
    fun u hu ↦ by dsimp only [C, mkCurve]; split_ifs <;> [rfl; exact absurd hu.2 ‹_›],
    fun u hu ↦ by
      rcases eq_or_lt_of_le hu.1 with rfl | hu1
      · dsimp only [C, mkCurve, arc_z]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), one_mul, add_sub_cancel]
        exact hz₂_exp.trans (by
          congr 2; congr 1;
          exact_mod_cast (by ring : θ₂ = (2 - (1 : ℝ)) * θ₂ + ((1 : ℝ) - 1) * θ_start))
      · dsimp only [C, mkCurve]; split_ifs <;> [linarith only [hu1, ‹u ≤ 1›]; rfl],
    by rcases hθ_start with rfl | rfl <;>
        exact ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩,
    rfl, hθ₂_mem.1, hθ₂_mem.2, hθ_start,
    hpc1, hcl, hinj_C, hj_pm, h0_out, hdisj_cball, h_in_A, h_cl_ne0⟩

end PaperLib.Analysis.ODE.MarkusYamabeFdn.JordanExitDomain
