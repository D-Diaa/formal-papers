/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickDomain
public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickReduce
public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickCutoff

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Group.AddCircle

/-!
# Complex Nonvanishing-to-Bézout Reduction, Polar Calculus, and Carleson Bridges

This module provides the analytic infrastructure shared by `WickSkeleton` and `WickKeyhole`:
1. **Complex (non-Schwarz) $C^1$ logarithm and Bézout reduction**
   (`exists_c1_log_ball`, `exists_unit_bezout_of_smooth_nonvanishing_complex`).
2. **Polar-coordinate $C^2$ and $\bar\partial$ calculus** (`fromPolar`, `contDiffAt_fromPolar`,
   `norm_conjWirtingerDeriv_fromPolar_le`).
3. **Polar Carleson tent criterion and dyadic cover helpers**
   (`isDiscCarlesonWith_mono`, `isDiscCarlesonWith_of_polar_tent_le`,
   `isDiscCarlesonWith_of_bounded_inner`, `exists_two_dyadic_cover`).
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter Function Metric Real
open scoped ComplexConjugate Topology ENNReal NNReal

namespace Complex.WickComplex

open Complex.WickDbar Complex.WickCarleson Complex.WickWolff Complex.WickInterior
open Complex.WickReduce Complex.WickCutoff Complex.WickDyadic PaperLib.Complex.WickTiles
open Complex.WickPacking Complex.WickDomain

/-! ### Section 1: Complex Non-Schwarz $C^1$ Logarithm and Bézout Reduction -/

/-- Helper: `Complex.log` is holomorphic on `Complex.slitPlane`. -/
private lemma differentiableOn_clog_slitPlane :
    DifferentiableOn ℂ Complex.log Complex.slitPlane :=
  fun _ hw ↦ (Complex.hasDerivAt_log hw).differentiableAt.differentiableWithinAt

/-- Radial-integral $C^1$ logarithm on `ball 0 R`: any nonvanishing `C¹` function `F₀` on
`ball 0 R` (`0 < R`) admits a `C¹` logarithm `ψ` on `ball 0 R` with `cexp (ψ z) = F₀ z` and
`∂̄ ψ z 1 = ∂̄ F₀ z 1 / F₀ z`. -/
theorem exists_c1_log_ball {R : ℝ} (hR : 0 < R) {F₀ : ℂ → ℂ}
    (hF₀ : ContDiffOn ℝ 1 F₀ (ball (0 : ℂ) R))
    (hF₀_ne : ∀ z ∈ ball (0 : ℂ) R, F₀ z ≠ 0) :
    ∃ ψ : ℂ → ℂ, ContDiffOn ℝ 1 ψ (ball (0 : ℂ) R) ∧
      (∀ z ∈ ball (0 : ℂ) R, cexp (ψ z) = F₀ z) ∧
      (∀ z ∈ ball (0 : ℂ) R,
        TauCeti.conjWirtingerDeriv ψ z 1 = TauCeti.conjWirtingerDeriv F₀ z 1 / F₀ z) := by
  let ψ : ℂ → ℂ := fun z ↦
    Complex.log (F₀ 0) + ∫ t in (0 : ℝ)..1, (fderiv ℝ F₀ ((t : ℂ) * z) z) / F₀ ((t : ℂ) * z)
  have hmem_seg : ∀ z ∈ ball (0 : ℂ) R, ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z ∈ ball (0 : ℂ) R := by
    intro z hz t ht
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz
  have hfd_cont : ContinuousOn (fderiv ℝ F₀) (ball (0 : ℂ) R) :=
    hF₀.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hexp_eq : ∀ z ∈ ball (0 : ℂ) R, cexp (ψ z) = F₀ z := by
    intro z hz
    have hnormz : ‖z‖ < R := mem_ball_zero_iff.mp hz
    set δt : ℝ := (R - ‖z‖) / (2 * (‖z‖ + 1))
    have hδt_pos : 0 < δt := div_pos (sub_pos.mpr hnormz) (by positivity)
    have hmem_ext : ∀ t ∈ Ioo (-δt) (1 + δt), (t : ℂ) * z ∈ ball (0 : ℂ) R := by
      intro t ht
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have habs : |t| < 1 + δt := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
      have h1 : δt * ‖z‖ ≤ (R - ‖z‖) / 2 := by
        dsimp only [δt]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [norm_nonneg z]
      calc |t| * ‖z‖ ≤ (1 + δt) * ‖z‖ := mul_le_mul_of_nonneg_right habs.le (norm_nonneg z)
        _ = ‖z‖ + δt * ‖z‖ := by ring
        _ ≤ ‖z‖ + (R - ‖z‖) / 2 := by linarith
        _ < R := by linarith
    let hfun : ℝ → ℂ := fun s ↦ (fderiv ℝ F₀ ((s : ℂ) * z) z) / F₀ ((s : ℂ) * z)
    have hh_cont : ContinuousOn hfun (Ioo (-δt) (1 + δt)) := by
      have hmul_c : ContinuousOn (fun s : ℝ ↦ (s : ℂ) * z) (Ioo (-δt) (1 + δt)) :=
        (Complex.continuous_ofReal.mul continuous_const).continuousOn
      have hnum : ContinuousOn (fun s : ℝ ↦ fderiv ℝ F₀ ((s : ℂ) * z) z) (Ioo (-δt) (1 + δt)) :=
        (ContinuousLinearMap.apply ℝ ℂ z).continuous.comp_continuousOn
          (hfd_cont.comp hmul_c hmem_ext)
      have hden : ContinuousOn (fun s : ℝ ↦ F₀ ((s : ℂ) * z)) (Ioo (-δt) (1 + δt)) :=
        hF₀.continuousOn.comp hmul_c hmem_ext
      exact hnum.div hden fun s hs ↦ hF₀_ne _ (hmem_ext s hs)
    let g : ℝ → ℂ := fun t ↦
      F₀ ((t : ℂ) * z) * cexp (-(Complex.log (F₀ 0) + ∫ s in (0 : ℝ)..t, hfun s))
    have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g 0 t := by
      intro t ht
      have ht_ext : t ∈ Ioo (-δt) (1 + δt) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have htz : (t : ℂ) * z ∈ ball (0 : ℂ) R := hmem_ext t ht_ext
      have hF_d : HasFDerivAt F₀ (fderiv ℝ F₀ ((t : ℂ) * z)) ((t : ℂ) * z) :=
        (((hF₀ _ htz).contDiffAt (isOpen_ball.mem_nhds htz)).differentiableAt
          one_ne_zero).hasFDerivAt
      have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
      have hF_t : HasDerivAt (fun s : ℝ ↦ F₀ ((s : ℂ) * z))
          (fderiv ℝ F₀ ((t : ℂ) * z) z) t := hF_d.comp_hasDerivAt t hlin
      have hI_t : HasDerivAt (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, hfun u) (hfun t) t := by
        have hint : IntervalIntegrable hfun volume 0 t :=
          (hh_cont.mono (by
            rw [uIcc_of_le ht.1]
            exact fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2, ht.2]⟩)).intervalIntegrable
        have hcont_at : ContinuousAt hfun t := hh_cont.continuousAt (isOpen_Ioo.mem_nhds ht_ext)
        exact intervalIntegral.integral_hasDerivAt_right hint
          ⟨Ioo (-δt) (1 + δt), isOpen_Ioo.mem_nhds ht_ext,
            hh_cont.aestronglyMeasurable measurableSet_Ioo⟩ hcont_at
      have hexp_t : HasDerivAt
          (fun s : ℝ ↦ cexp (-(Complex.log (F₀ 0) + ∫ u in (0 : ℝ)..s, hfun u)))
          (cexp (-(Complex.log (F₀ 0) + ∫ u in (0 : ℝ)..t, hfun u)) * (-hfun t)) t := by
        have hsum : HasDerivAt (fun s : ℝ ↦ -(Complex.log (F₀ 0) + ∫ u in (0 : ℝ)..s, hfun u))
            (-hfun t) t := by
          have h1 := ((hasDerivAt_const t (Complex.log (F₀ 0))).add hI_t).neg
          convert h1 using 1; ring
        exact hsum.cexp
      have hmul := hF_t.mul hexp_t
      have h0 : fderiv ℝ F₀ ((t : ℂ) * z) z *
            cexp (-(Complex.log (F₀ 0) + ∫ u in (0 : ℝ)..t, hfun u)) +
          F₀ ((t : ℂ) * z) *
            (cexp (-(Complex.log (F₀ 0) + ∫ u in (0 : ℝ)..t, hfun u)) * (-hfun t)) = 0 := by
        have hne := hF₀_ne _ htz
        dsimp only [hfun]
        field_simp [hne]; ring
      rwa [h0] at hmul
    have hconst : g 1 = g 0 := by
      have hdiff_on : DifferentiableOn ℝ g (Icc (0 : ℝ) 1) :=
        fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt
      have hderiv_zero : ∀ t ∈ Icc (0 : ℝ) 1, fderivWithin ℝ g (Icc (0 : ℝ) 1) t = 0 := by
        intro t ht
        rw [(hg_deriv t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_Icc zero_lt_one t ht)]
        ext; simp
      exact (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero hdiff_on hderiv_zero
        ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    have hg0 : g 0 = 1 := by
      simp only [g, Complex.ofReal_zero, zero_mul, intervalIntegral.integral_same, add_zero,
        Complex.exp_neg]
      have hne0 := hF₀_ne 0 (mem_ball_self hR)
      rw [Complex.exp_log hne0, mul_inv_cancel₀ hne0]
    have hg1 : F₀ z * (cexp (ψ z))⁻¹ = 1 := by
      have h1 : g 1 = F₀ z * (cexp (ψ z))⁻¹ := by
        simp only [g, ψ, hfun, Complex.ofReal_one, one_mul, Complex.exp_neg]
      rw [← h1, hconst, hg0]
    have hene : cexp (ψ z) ≠ 0 := Complex.exp_ne_zero _
    calc cexp (ψ z) = F₀ z * (cexp (ψ z))⁻¹ * cexp (ψ z) := by rw [hg1, one_mul]
      _ = F₀ z * ((cexp (ψ z))⁻¹ * cexp (ψ z)) := mul_assoc _ _ _
      _ = F₀ z := by rw [inv_mul_cancel₀ hene, mul_one]
  have hψ_cont : ContinuousOn ψ (ball (0 : ℂ) R) := by
    have hcont_int : ContinuousOn
        (fun z : ℂ ↦ ∫ t in (0 : ℝ)..1, (fderiv ℝ F₀ ((t : ℂ) * z) z) / F₀ ((t : ℂ) * z))
        (ball (0 : ℂ) R) := by
      intro z₀ hz₀
      have hr_pos : 0 < (R - ‖z₀‖) / 2 := by rw [mem_ball_zero_iff] at hz₀; linarith
      set r := (R - ‖z₀‖) / 2
      have hsub : closedBall z₀ r ⊆ ball (0 : ℂ) R := fun z hz ↦ by
        rw [mem_ball_zero_iff] at hz₀ ⊢
        rw [mem_closedBall, dist_eq_norm] at hz
        have htri : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (z - z₀) z₀
        dsimp only [r] at hz; linarith
      let K : Set (ℂ × ℝ) := closedBall z₀ r ×ˢ Icc (0 : ℝ) 1
      have hK_comp : IsCompact K := (isCompact_closedBall z₀ r).prod isCompact_Icc
      let G : ℂ × ℝ → ℂ := fun p ↦ (fderiv ℝ F₀ ((p.2 : ℂ) * p.1) p.1) / F₀ ((p.2 : ℂ) * p.1)
      have hG_cont : ContinuousOn G K := by
        have hmul : ContinuousOn (fun p : ℂ × ℝ ↦ (p.2 : ℂ) * p.1) K :=
          (Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst |>.continuousOn
        have hmaps : MapsTo (fun p : ℂ × ℝ ↦ (p.2 : ℂ) * p.1) K (ball (0 : ℂ) R) :=
          fun p hp ↦ hmem_seg p.1 (hsub hp.1) p.2 hp.2
        have hL : ContinuousOn (fun p : ℂ × ℝ ↦ fderiv ℝ F₀ ((p.2 : ℂ) * p.1)) K :=
          hfd_cont.comp hmul hmaps
        have hnum : ContinuousOn (fun p : ℂ × ℝ ↦ fderiv ℝ F₀ ((p.2 : ℂ) * p.1) p.1) K :=
          isBoundedBilinearMap_apply.continuous.comp_continuousOn
            (hL.prodMk continuous_fst.continuousOn)
        have hden : ContinuousOn (fun p : ℂ × ℝ ↦ F₀ ((p.2 : ℂ) * p.1)) K :=
          hF₀.continuousOn.comp hmul hmaps
        exact hnum.div hden fun p hp ↦ hF₀_ne _ (hmaps hp)
      obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hG_cont
      have hcont_at : ContinuousAt (fun z : ℂ ↦ ∫ t in (0 : ℝ)..1, G (z, t)) z₀ := by
        apply intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ M)
        · filter_upwards [closedBall_mem_nhds z₀ hr_pos] with z hz
          exact (hG_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht ↦ by
            rw [uIoc_of_le zero_le_one] at ht; exact ⟨hz, ht.1.le, ht.2⟩)).aestronglyMeasurable
              measurableSet_uIoc
        · filter_upwards [closedBall_mem_nhds z₀ hr_pos] with z hz
          filter_upwards with t ht
          rw [uIoc_of_le zero_le_one] at ht
          exact hM (z, t) ⟨hz, ht.1.le, ht.2⟩
        · exact intervalIntegrable_const
        · filter_upwards with t ht
          rw [uIoc_of_le zero_le_one] at ht
          have hpair : ContinuousWithinAt (fun z : ℂ ↦ (z, t)) (closedBall z₀ r) z₀ :=
            continuousWithinAt_id.prodMk continuousWithinAt_const
          have hcwa : ContinuousWithinAt (fun z : ℂ ↦ G (z, t)) (closedBall z₀ r) z₀ :=
            ContinuousWithinAt.comp (g := G) (f := fun z : ℂ ↦ (z, t))
              (hG_cont (z₀, t) ⟨mem_closedBall_self hr_pos.le, ht.1.le, ht.2⟩)
              hpair (fun z hz ↦ ⟨hz, ht.1.le, ht.2⟩)
          exact hcwa.continuousAt (closedBall_mem_nhds z₀ hr_pos)
      exact hcont_at.continuousWithinAt
    exact continuousOn_const.add hcont_int
  have hψ_loc : ∀ z₀ ∈ ball (0 : ℂ) R,
      ψ =ᶠ[𝓝 z₀] fun z ↦ ψ z₀ + Complex.log (F₀ z / F₀ z₀) := by
    intro z₀ hz₀
    have hcont_rat : ContinuousAt (fun z ↦ F₀ z / F₀ z₀) z₀ :=
      ((hF₀.continuousOn z₀ hz₀).continuousAt (isOpen_ball.mem_nhds hz₀)).div_const (F₀ z₀)
    have h1_ball : {z : ℂ | ‖F₀ z / F₀ z₀ - 1‖ < 1} ∈ 𝓝 z₀ := by
      have hval : F₀ z₀ / F₀ z₀ - 1 = 0 := by rw [div_self (hF₀_ne z₀ hz₀), sub_self]
      have h0 : ‖F₀ z₀ / F₀ z₀ - 1‖ < 1 := by rw [hval, norm_zero]; exact zero_lt_one
      exact (hcont_rat.sub continuousAt_const).norm.eventually (gt_mem_nhds h0)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (isOpen_ball.mem_nhds hz₀) h1_ball)
    have hslit : ∀ z ∈ ball z₀ r, F₀ z / F₀ z₀ ∈ Complex.slitPlane := fun z hz ↦ by
      have hlt : ‖F₀ z / F₀ z₀ - 1‖ < 1 := (hr_sub hz).2
      have h1 : 1 - (1 - F₀ z / F₀ z₀) ∈ Complex.slitPlane :=
        one_sub_mem_slitPlane (by rwa [norm_sub_rev])
      simpa using h1
    let d : ℂ → ℂ := fun z ↦ ψ z - (ψ z₀ + Complex.log (F₀ z / F₀ z₀))
    have hd_cont : ContinuousOn d (ball z₀ r) := by
      have h1 : ContinuousOn ψ (ball z₀ r) := hψ_cont.mono fun z hz ↦ (hr_sub hz).1
      have h2 : ContinuousOn (fun z ↦ Complex.log (F₀ z / F₀ z₀)) (ball z₀ r) :=
        differentiableOn_clog_slitPlane.continuousOn.comp
          ((hF₀.continuousOn.mono fun w hw ↦ (hr_sub hw).1).div_const (F₀ z₀)) hslit
      exact h1.sub (continuousOn_const.add h2)
    have hd_exp : ∀ z ∈ ball z₀ r, cexp (d z) = 1 := fun z hz ↦ by
      have hball : z ∈ ball (0 : ℂ) R := (hr_sub hz).1
      have hne_rat : F₀ z / F₀ z₀ ≠ 0 := div_ne_zero (hF₀_ne z hball) (hF₀_ne z₀ hz₀)
      change cexp (ψ z - (ψ z₀ + Complex.log (F₀ z / F₀ z₀))) = 1
      rw [Complex.exp_sub, hexp_eq z hball, Complex.exp_add, hexp_eq z₀ hz₀,
        Complex.exp_log hne_rat, mul_div_cancel₀ _ (hF₀_ne z₀ hz₀), div_self (hF₀_ne z hball)]
    have hd_im : ∀ z ∈ ball z₀ r, ∃ k : ℤ, d z = (2 * π * Complex.I) * (k : ℂ) := fun z hz ↦ by
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hd_exp z hz)
      exact ⟨k, by rw [hk]; ring⟩
    have hd_zero : ∀ z ∈ ball z₀ r, d z = 0 := by
      let q : ℂ → ℝ := fun z ↦ (d z / (2 * π * Complex.I)).re
      have hq_cont : ContinuousOn q (ball z₀ r) :=
        Complex.continuous_re.comp_continuousOn (hd_cont.div_const _)
      have h2piI : (2 * π * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hq_int : ∀ z ∈ ball z₀ r, ∃ k : ℤ, q z = (k : ℝ) := fun z hz ↦ by
        obtain ⟨k, hk⟩ := hd_im z hz
        exact ⟨k, by dsimp only [q]; rw [hk, mul_div_cancel_left₀ _ h2piI, Complex.intCast_re]⟩
      have hq_range : q '' ball z₀ r ⊆ Set.range ((↑) : ℤ → ℝ) := by
        rintro _ ⟨z, hz, rfl⟩; obtain ⟨k, hk⟩ := hq_int z hz; exact ⟨k, hk.symm⟩
      have hq_conn : IsPreconnected (q '' ball z₀ r) :=
        (convex_ball z₀ r).isPreconnected.image q hq_cont
      have hq0 : q z₀ = 0 := by
        dsimp only [q, d]
        rw [div_self (hF₀_ne z₀ hz₀), Complex.log_one, add_zero, sub_self, zero_div,
          Complex.zero_re]
      intro z hz
      have hqz : q z = 0 := by
        by_contra hne
        obtain ⟨k, hk⟩ := hq_int z hz
        have hk0 : k ≠ 0 := fun h0 ↦ hne (by rw [hk, h0, Int.cast_zero])
        have hmem0 : (0 : ℝ) ∈ q '' ball z₀ r := ⟨z₀, mem_ball_self hr_pos, hq0⟩
        have hmemk : (k : ℝ) ∈ q '' ball z₀ r := ⟨z, hz, hk⟩
        by_cases hpos : (0 : ℝ) < (k : ℝ)
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
            have hk_pos : (0 : ℤ) < k := by exact_mod_cast hpos
            have : (1 : ℤ) ≤ k := by omega
            exact_mod_cast this
          have hhalf : (1 / 2 : ℝ) ∈ q '' ball z₀ r :=
            hq_conn.Icc_subset hmem0 hmemk ⟨by norm_num, by linarith⟩
          obtain ⟨m, hm⟩ := hq_range hhalf
          have h2 : (2 * m : ℤ) = 1 := by
            have : ((2 * m : ℤ) : ℝ) = (1 : ℝ) := by push_cast; linarith
            exact_mod_cast this
          omega
        · have hk1 : (k : ℝ) ≤ -1 := by
            have hk_lt : (k : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp hpos) (by exact_mod_cast hk0)
            have hk_neg : k < 0 := by exact_mod_cast hk_lt
            have : k ≤ -1 := by omega
            exact_mod_cast this
          have hhalf : (-1 / 2 : ℝ) ∈ q '' ball z₀ r :=
            hq_conn.Icc_subset hmemk hmem0 ⟨by linarith, by norm_num⟩
          obtain ⟨m, hm⟩ := hq_range hhalf
          have h2 : (2 * m : ℤ) = -1 := by
            have : ((2 * m : ℤ) : ℝ) = (-1 : ℝ) := by push_cast; linarith
            exact_mod_cast this
          omega
      obtain ⟨k, hk⟩ := hd_im z hz
      have hk_eq : (k : ℝ) = 0 := by
        dsimp only [q] at hqz
        rw [hk, mul_div_cancel_left₀ _ h2piI, Complex.intCast_re] at hqz; exact hqz
      have hk0 : k = 0 := by exact_mod_cast hk_eq
      rw [hk, hk0, Int.cast_zero, mul_zero]
    filter_upwards [ball_mem_nhds z₀ hr_pos] with z hz
    exact sub_eq_zero.mp (hd_zero z hz)
  have hψ_c1 : ContDiffOn ℝ 1 ψ (ball (0 : ℂ) R) := by
    intro z₀ hz₀
    have hslit : F₀ z₀ / F₀ z₀ ∈ Complex.slitPlane := by
      rw [div_self (hF₀_ne z₀ hz₀)]; exact Complex.one_mem_slitPlane
    have hlog_c1 : ContDiffAt ℝ 1 Complex.log (F₀ z₀ / F₀ z₀) :=
      (((differentiableOn_clog_slitPlane.contDiffOn Complex.isOpen_slitPlane)
        (F₀ z₀ / F₀ z₀) hslit).contDiffAt
        (Complex.isOpen_slitPlane.mem_nhds hslit)).restrict_scalars ℝ
    have hrat_c1 : ContDiffAt ℝ 1 (fun z ↦ F₀ z / F₀ z₀) z₀ := by
      have hF_at : ContDiffAt ℝ 1 F₀ z₀ := (hF₀ z₀ hz₀).contDiffAt (isOpen_ball.mem_nhds hz₀)
      simpa only [div_eq_mul_inv] using hF_at.mul contDiffAt_const
    have hcomp_c1 : ContDiffAt ℝ 1 (fun z ↦ Complex.log (F₀ z / F₀ z₀)) z₀ :=
      ContDiffAt.comp (g := Complex.log) (f := fun z ↦ F₀ z / F₀ z₀) z₀ hlog_c1 hrat_c1
    exact ((contDiffAt_const.add hcomp_c1).congr_of_eventuallyEq (hψ_loc z₀ hz₀)).contDiffWithinAt
  have hψ_dbar : ∀ z ∈ ball (0 : ℂ) R,
      TauCeti.conjWirtingerDeriv ψ z 1 = TauCeti.conjWirtingerDeriv F₀ z 1 / F₀ z := by
    intro z hz
    have hψ_d : DifferentiableAt ℝ ψ z :=
      ((hψ_c1 z hz).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
    have hev : (fun w ↦ cexp (ψ w)) =ᶠ[𝓝 z] F₀ := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw; exact hexp_eq w hw
    have h1 : TauCeti.conjWirtingerDeriv (fun w ↦ cexp (ψ w)) z 1 =
        TauCeti.conjWirtingerDeriv F₀ z 1 := by
      simp only [TauCeti.conjWirtingerDeriv_apply, hev.fderiv_eq]
    have hchain : TauCeti.conjWirtingerDeriv (fun w ↦ cexp (ψ w)) z 1 =
        cexp (ψ z) * TauCeti.conjWirtingerDeriv ψ z 1 := by
      have hexp_d : HasFDerivAt Complex.exp
          (ContinuousLinearMap.toSpanSingleton ℂ (cexp (ψ z))) (ψ z) :=
        (Complex.hasDerivAt_exp (ψ z)).hasFDerivAt
      have hcomp : HasFDerivAt (fun w ↦ cexp (ψ w))
          (((ContinuousLinearMap.toSpanSingleton ℂ (cexp (ψ z))).restrictScalars ℝ).comp
            (fderiv ℝ ψ z)) z :=
        (hexp_d.restrictScalars ℝ).comp z hψ_d.hasFDerivAt
      have hfd_apply : ∀ v : ℂ, fderiv ℝ (fun w ↦ cexp (ψ w)) z v =
          cexp (ψ z) * fderiv ℝ ψ z v := fun v ↦ by
        rw [hcomp.fderiv]
        change (fderiv ℝ ψ z v) • cexp (ψ z) = cexp (ψ z) * fderiv ℝ ψ z v
        rw [smul_eq_mul, mul_comm]
      simp only [TauCeti.conjWirtingerDeriv_apply, smul_eq_mul, mul_one,
        hfd_apply 1, hfd_apply Complex.I]; ring
    rw [hchain, hexp_eq z hz] at h1
    exact eq_div_of_mul_eq (hF₀_ne z hz) (by rw [mul_comm, h1])
  exact ⟨ψ, hψ_c1, hexp_eq, hψ_dbar⟩

/-- Explicit Bézout bound (`≥ 1`) produced by
`exists_unit_bezout_of_smooth_nonvanishing_complex`. -/
def complexLogBezoutBound (c₀ C₀ η B₁ : ℝ) (B₂ : ℝ≥0) : ℝ :=
  let M₀ : ℝ := max (Real.log C₀) (Real.log c₀⁻¹)
  let B₁' : ℝ := max B₁ 0 / c₀
  let B₂' : ℝ := c₀⁻¹ * (B₂ : ℝ)
  let M : ℝ := 3 * (max B₁' 0 / η) + (10 / π) * (η⁻¹ * B₂') * carlesonConstReal
  let E₁ : ℝ := Real.exp (max M₀ 0 + M)
  max 1 (max E₁ (max (M * Real.exp M) ((1 + E₁) / η)))

lemma one_le_complexLogBezoutBound (c₀ C₀ η B₁ : ℝ) (B₂ : ℝ≥0) :
    1 ≤ complexLogBezoutBound c₀ C₀ η B₁ B₂ := le_max_left _ _

/-- **Complex Nonvanishing $C^2$ Function to Unit-Bézout Reduction**: given holomorphic `g₁, g₂`
on `ball 0 R₀` (`1 < R₀`, `‖g₁‖, ‖g₂‖ ≤ 1` on `closedBall 0 1`) and a nonvanishing `C²` function
`F₀` on `ball 0 R'` (`1 < R'`) satisfying `c₀ ≤ ‖F₀‖` on `ball 0 R'`, `‖F₀‖ ≤ C₀` on `ball 0 1`,
`F₀ = g₁` on `{‖g₂‖ < η}`, pointwise `(1 - ‖z‖) ‖∂̄ F₀‖ ≤ B₁`, and Carleson `‖∂̄ F₀‖ ≤ B₂`,
there exist holomorphic `u, h_sol` on `ball 0 1` with `g₁ + h_sol * g₂ = u`, `C⁻¹ ≤ ‖u‖ ≤ C`,
and `‖h_sol‖ ≤ C` where `C = complexLogBezoutBound c₀ C₀ η B₁ B₂`. -/
theorem exists_unit_bezout_of_smooth_nonvanishing_complex
    {R₀ R' η c₀ C₀ B₁ : ℝ} {B₂ : ℝ≥0} {g₁ g₂ F₀ : ℂ → ℂ}
    (hR₀ : 1 < R₀) (hR' : 1 < R') (hη : 0 < η) (hc₀ : 0 < c₀)
    (hg₁ : DifferentiableOn ℂ g₁ (ball (0 : ℂ) R₀))
    (hg₂ : DifferentiableOn ℂ g₂ (ball (0 : ℂ) R₀))
    (hg₁_bd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖g₁ z‖ ≤ 1)
    (hg₂_bd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖g₂ z‖ ≤ 1)
    (hF₀_c2 : ContDiffOn ℝ 2 F₀ (ball (0 : ℂ) R'))
    (hF₀_low : ∀ z ∈ ball (0 : ℂ) R', c₀ ≤ ‖F₀ z‖)
    (hF₀_up : ∀ z ∈ ball (0 : ℂ) 1, ‖F₀ z‖ ≤ C₀)
    (hF₀_match : ∀ z ∈ ball (0 : ℂ) R', ‖g₂ z‖ < η → F₀ z = g₁ z)
    (hF₀_pt : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖) * ‖TauCeti.conjWirtingerDeriv F₀ z 1‖ ≤ B₁)
    (hF₀_carl : IsDiscCarlesonWith B₂
      ((ball (0 : ℂ) 1).indicator
        (fun z ↦ ENNReal.ofReal ‖TauCeti.conjWirtingerDeriv F₀ z 1‖))) :
    let C := complexLogBezoutBound c₀ C₀ η B₁ B₂
    ∃ u h_sol : ℂ → ℂ,
      DifferentiableOn ℂ u (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ h_sol (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, C⁻¹ ≤ ‖u z‖ ∧ ‖u z‖ ≤ C) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖h_sol z‖ ≤ C) ∧
      (∀ z ∈ ball (0 : ℂ) 1, g₁ z + h_sol z * g₂ z = u z) := by
  have hF₀_ne : ∀ z ∈ ball (0 : ℂ) R', F₀ z ≠ 0 :=
    fun z hz ↦ norm_pos_iff.mp (hc₀.trans_le (hF₀_low z hz))
  have hF₀_c1 : ContDiffOn ℝ 1 F₀ (ball (0 : ℂ) R') := hF₀_c2.of_le (by norm_num)
  obtain ⟨ψ, hψ_c1, hψ_exp, hψ_dbar⟩ := exists_c1_log_ball (zero_lt_one.trans hR') hF₀_c1 hF₀_ne
  let φ : ℂ → ℂ := fun z ↦ -ψ z
  have hφ_c1 : ContDiffOn ℝ 1 φ (ball (0 : ℂ) R') := hψ_c1.neg
  have hφ_dbar_eq : ∀ z ∈ ball (0 : ℂ) R',
      TauCeti.conjWirtingerDeriv φ z 1 = -(TauCeti.conjWirtingerDeriv F₀ z 1 / F₀ z) := by
    intro z hz
    have hψ_d : DifferentiableAt ℝ ψ z :=
      ((hψ_c1 z hz).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
    have hneg : TauCeti.conjWirtingerDeriv φ z 1 = -TauCeti.conjWirtingerDeriv ψ z 1 := by
      have hfd : fderiv ℝ φ z = -fderiv ℝ ψ z := (hψ_d.hasFDerivAt.neg).fderiv
      simp only [TauCeti.conjWirtingerDeriv_apply, hfd, neg_apply]; ring
    rw [hneg, hψ_dbar z hz]
  have hF₀_dbar_c1 : ContDiffOn ℝ 1 (fun z ↦ TauCeti.conjWirtingerDeriv F₀ z 1)
      (ball (0 : ℂ) R') := by
    have hfd_c1 : ContDiffOn ℝ 1 (fderiv ℝ F₀) (ball (0 : ℂ) R') :=
      (hF₀_c2.fderivWithin isOpen_ball.uniqueDiffOn (by norm_num)).congr
        fun z hz ↦ (fderivWithin_of_isOpen isOpen_ball hz).symm
    have h1 : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ F₀ z 1) (ball (0 : ℂ) R') :=
      (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.contDiffOn.comp hfd_c1 (mapsTo_univ _ _)
    have hI : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ F₀ z Complex.I) (ball (0 : ℂ) R') :=
      (ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.contDiffOn.comp hfd_c1 (mapsTo_univ _ _)
    have heq : EqOn (fun z ↦ TauCeti.conjWirtingerDeriv F₀ z 1)
        (fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ F₀ z 1 + Complex.I * fderiv ℝ F₀ z Complex.I))
        (ball (0 : ℂ) R') := fun z _ ↦ by
      dsimp only; rw [TauCeti.conjWirtingerDeriv_apply]; simp only [smul_eq_mul, mul_one]
    exact (contDiffOn_const.mul (h1.add (contDiffOn_const.mul hI))).congr heq
  have hφ_dbar_c1 : ContDiffOn ℝ 1 (fun z ↦ TauCeti.conjWirtingerDeriv φ z 1) (ball (0 : ℂ) R') :=
    ((hF₀_dbar_c1.mul (hF₀_c1.inv hF₀_ne)).neg).congr fun z hz ↦ by
      rw [hφ_dbar_eq z hz, div_eq_mul_inv]; rfl
  set R₁ : ℝ := min R₀ R'
  have hR₁ : 1 < R₁ := lt_min hR₀ hR'
  have hsubR₀ : ball (0 : ℂ) R₁ ⊆ ball (0 : ℂ) R₀ := ball_subset_ball (min_le_left _ _)
  have hsubR' : ball (0 : ℂ) R₁ ⊆ ball (0 : ℂ) R' := ball_subset_ball (min_le_right _ _)
  have hsub1 : ball (0 : ℂ) 1 ⊆ ball (0 : ℂ) R₁ := ball_subset_ball hR₁.le
  let U : Set ℂ := {z ∈ ball (0 : ℂ) R₁ | ‖g₂ z‖ < η}
  have hU_open : IsOpen U :=
    (hg₂.mono hsubR₀).continuousOn.norm.isOpen_inter_preimage isOpen_ball isOpen_Iio
  have hφ_dbar_U : ∀ z ∈ U, TauCeti.conjWirtingerDeriv φ z 1 = 0 := by
    intro z hz
    have hF_eq : F₀ =ᶠ[𝓝 z] g₁ := by
      filter_upwards [hU_open.mem_nhds hz] with w hw; exact hF₀_match w (hsubR' hw.1) hw.2
    have hdF : TauCeti.conjWirtingerDeriv F₀ z 1 = 0 := by
      have hg₁_d : DifferentiableAt ℂ g₁ z :=
        (hg₁.mono hsubR₀).differentiableAt (isOpen_ball.mem_nhds hz.1)
      have h0 : TauCeti.conjWirtingerDeriv g₁ z 1 = 0 :=
        congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) hg₁_d.conjWirtingerDeriv_eq_zero
      rw [← h0]; simp only [TauCeti.conjWirtingerDeriv_apply, hF_eq.fderiv_eq]
    rw [hφ_dbar_eq z (hsubR' hz.1), hdF, zero_div, neg_zero]
  let μ : ℂ → ℂ := fun z ↦ if g₂ z = 0 then 0 else TauCeti.conjWirtingerDeriv φ z 1 / g₂ z
  have hμ_zero_U : ∀ z ∈ U, μ z = 0 := fun z hz ↦ by
    dsimp only [μ]; split_ifs with h0
    · rfl
    · rw [hφ_dbar_U z hz, zero_div]
  have hg₂_mul_μ : ∀ z ∈ ball (0 : ℂ) R₁, g₂ z * μ z = TauCeti.conjWirtingerDeriv φ z 1 := by
    intro z hz; dsimp only [μ]; split_ifs with h0
    · have hzU : z ∈ U := ⟨hz, by rw [h0, norm_zero]; exact hη⟩
      rw [h0, zero_mul, hφ_dbar_U z hzU]
    · exact mul_div_cancel₀ _ h0
  have hμ_c1 : ContDiffOn ℝ 1 μ (ball (0 : ℂ) R₁) := by
    intro z hz
    by_cases h0 : g₂ z = 0
    · have hzU : z ∈ U := ⟨hz, by rw [h0, norm_zero]; exact hη⟩
      have hev : μ =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
        filter_upwards [hU_open.mem_nhds hzU] with w hw; exact hμ_zero_U w hw
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
    · have hV_open : IsOpen {w ∈ ball (0 : ℂ) R₁ | g₂ w ≠ 0} :=
        (hg₂.mono hsubR₀).continuousOn.isOpen_inter_preimage isOpen_ball isOpen_ne
      have hev : μ =ᶠ[𝓝 z] fun w ↦ TauCeti.conjWirtingerDeriv φ w 1 * (g₂ w)⁻¹ := by
        filter_upwards [hV_open.mem_nhds ⟨hz, h0⟩] with w hw
        simp [μ, hw.2, div_eq_mul_inv]
      have hnum : ContDiffAt ℝ 1 (fun w ↦ TauCeti.conjWirtingerDeriv φ w 1) z :=
        (hφ_dbar_c1 z (hsubR' hz)).contDiffAt (isOpen_ball.mem_nhds (hsubR' hz))
      have hden : ContDiffAt ℝ 1 g₂ z :=
        (((hg₂.mono hsubR₀).contDiffOn isOpen_ball z hz).contDiffAt
          (isOpen_ball.mem_nhds hz)).restrict_scalars ℝ
      exact ((hnum.mul (hden.inv h0)).congr_of_eventuallyEq hev).contDiffWithinAt
  set B₁' : ℝ := max B₁ 0 / c₀
  have hφ_pt : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖) * ‖TauCeti.conjWirtingerDeriv φ z 1‖ ≤ B₁' := by
    intro z hz
    have hz' : z ∈ ball (0 : ℂ) R' := ball_subset_ball hR'.le hz
    rw [hφ_dbar_eq z hz', norm_neg, norm_div]
    calc (1 - ‖z‖) * (‖TauCeti.conjWirtingerDeriv F₀ z 1‖ / ‖F₀ z‖)
        = ((1 - ‖z‖) * ‖TauCeti.conjWirtingerDeriv F₀ z 1‖) / ‖F₀ z‖ := by ring
      _ ≤ max B₁ 0 / c₀ :=
          div_le_div₀ (le_max_right _ _) ((hF₀_pt z hz).trans (le_max_left _ _)) hc₀ (hF₀_low z hz')
  have hμ_le_div : ∀ z ∈ ball (0 : ℂ) 1,
      ‖μ z‖ ≤ η⁻¹ * ‖TauCeti.conjWirtingerDeriv φ z 1‖ := fun z hz ↦ by
    by_cases hlt : ‖g₂ z‖ < η
    · rw [hμ_zero_U z ⟨hsub1 hz, hlt⟩, norm_zero]
      exact mul_nonneg (inv_nonneg.mpr hη.le) (norm_nonneg _)
    · push Not at hlt
      have hne : g₂ z ≠ 0 := norm_pos_iff.mp (hη.trans_le hlt)
      have hμ_eq : μ z = TauCeti.conjWirtingerDeriv φ z 1 / g₂ z := by simp [μ, hne]
      rw [hμ_eq, norm_div, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hη hlt) (norm_nonneg _)
  have hμ_pt : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖) * ‖μ z‖ ≤ max B₁' 0 / η := fun z hz ↦ by
    have h1z : 0 ≤ 1 - ‖z‖ := sub_nonneg.mpr (mem_ball_zero_iff.mp hz).le
    calc (1 - ‖z‖) * ‖μ z‖
        ≤ (1 - ‖z‖) * (η⁻¹ * ‖TauCeti.conjWirtingerDeriv φ z 1‖) :=
          mul_le_mul_of_nonneg_left (hμ_le_div z hz) h1z
      _ = η⁻¹ * ((1 - ‖z‖) * ‖TauCeti.conjWirtingerDeriv φ z 1‖) := by ring
      _ ≤ η⁻¹ * max B₁' 0 :=
          mul_le_mul_of_nonneg_left ((hφ_pt z hz).trans (le_max_left _ _)) (inv_nonneg.mpr hη.le)
      _ = max B₁' 0 / η := by rw [div_eq_inv_mul]
  let c₀Inv : ℝ≥0 := ⟨c₀⁻¹, inv_nonneg.mpr hc₀.le⟩
  let cη : ℝ≥0 := ⟨η⁻¹, inv_nonneg.mpr hη.le⟩
  have hφ_carl : IsDiscCarlesonWith (c₀Inv * B₂)
      ((ball (0 : ℂ) 1).indicator
        (fun z ↦ ENNReal.ofReal ‖TauCeti.conjWirtingerDeriv φ z 1‖)) := by
    refine isDiscCarlesonWith_of_le_mul hF₀_carl fun z ↦ ?_
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · have hz' : z ∈ ball (0 : ℂ) R' := ball_subset_ball hR'.le hz
      simp only [indicator_of_mem hz]
      have hc : (c₀Inv : ℝ≥0∞) = ENNReal.ofReal c₀⁻¹ := by
        rw [ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr hc₀.le)]; rfl
      rw [hc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc₀.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hφ_dbar_eq z hz', norm_neg, norm_div, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hc₀ (hF₀_low z hz')) (norm_nonneg _)
    · simp [indicator_of_notMem hz]
  have hμ_carl : IsDiscCarlesonWith (cη * (c₀Inv * B₂))
      ((ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal ‖μ z‖)) := by
    refine isDiscCarlesonWith_of_le_mul hφ_carl fun z ↦ ?_
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp only [indicator_of_mem hz]
      have hc : (cη : ℝ≥0∞) = ENNReal.ofReal η⁻¹ := by
        rw [ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr hη.le)]; rfl
      rw [hc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hη.le)]
      exact ENNReal.ofReal_le_ofReal (hμ_le_div z hz)
    · simp [indicator_of_notMem hz]
  obtain ⟨b, hb_c1, hb_dbar, hb_bd⟩ :=
    exists_bdd_dbar_solution_of_carleson hR₁ hμ_c1 hμ_pt hμ_carl
  set M₀ : ℝ := max (Real.log C₀) (Real.log c₀⁻¹)
  set M : ℝ := 3 * (max B₁' 0 / η) + (10 / π) * (η⁻¹ * (c₀⁻¹ * (B₂ : ℝ))) * carlesonConstReal
  have hb_bd' : ∀ z ∈ ball (0 : ℂ) 1, ‖b z‖ ≤ M := fun z hz ↦ by
    have h1 := hb_bd z hz
    have hcoe : ((cη * (c₀Inv * B₂) : ℝ≥0) : ℝ) = η⁻¹ * (c₀⁻¹ * (B₂ : ℝ)) := by
      rw [NNReal.coe_mul, NNReal.coe_mul]; rfl
    rwa [hcoe] at h1
  let Φ : ℂ → ℂ := fun z ↦ φ z - g₂ z * b z
  have hΦ_diff : DifferentiableOn ℂ Φ (ball (0 : ℂ) 1) := by
    intro z hz
    have hzR₁ : z ∈ ball (0 : ℂ) R₁ := hsub1 hz
    have hzR' : z ∈ ball (0 : ℂ) R' := hsubR' hzR₁
    have hφ_d : DifferentiableAt ℝ φ z :=
      ((hφ_c1 z hzR').contDiffAt (isOpen_ball.mem_nhds hzR')).differentiableAt one_ne_zero
    have hb_d : DifferentiableAt ℝ b z :=
      ((hb_c1 z hz).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
    have hg₂_dc : DifferentiableAt ℂ g₂ z :=
      (hg₂.mono (ball_subset_ball hR₀.le)).differentiableAt (isOpen_ball.mem_nhds hz)
    have hΦ_dr : DifferentiableAt ℝ Φ z := hφ_d.sub ((hg₂_dc.restrictScalars ℝ).mul hb_d)
    have hdbar0 : TauCeti.conjWirtingerDeriv Φ z 1 = 0 := by
      have hmul_fd : fderiv ℝ (fun w ↦ g₂ w * b w) z =
          g₂ z • fderiv ℝ b z + b z • fderiv ℝ g₂ z :=
        ((hg₂_dc.restrictScalars ℝ).hasFDerivAt.mul hb_d.hasFDerivAt).fderiv
      have hfd_sub : fderiv ℝ Φ z = fderiv ℝ φ z - fderiv ℝ (fun w ↦ g₂ w * b w) z :=
        (hφ_d.hasFDerivAt.sub ((hg₂_dc.restrictScalars ℝ).mul hb_d).hasFDerivAt).fderiv
      have hg₂_dbar : TauCeti.conjWirtingerDeriv g₂ z 1 = 0 :=
        congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) hg₂_dc.conjWirtingerDeriv_eq_zero
      have hmul_dbar : TauCeti.conjWirtingerDeriv (fun w ↦ g₂ w * b w) z 1 =
          g₂ z * TauCeti.conjWirtingerDeriv b z 1 + b z * TauCeti.conjWirtingerDeriv g₂ z 1 := by
        simp only [TauCeti.conjWirtingerDeriv_apply, hmul_fd, add_apply,
          smul_apply, smul_eq_mul]; ring
      have hsub_dbar : TauCeti.conjWirtingerDeriv Φ z 1 =
          TauCeti.conjWirtingerDeriv φ z 1 -
            TauCeti.conjWirtingerDeriv (fun w ↦ g₂ w * b w) z 1 := by
        simp only [TauCeti.conjWirtingerDeriv_apply, hfd_sub, sub_apply]; ring
      rw [hsub_dbar, hmul_dbar, hg₂_dbar, mul_zero, add_zero, hb_dbar z hz, hg₂_mul_μ z hzR₁,
        sub_self]
    exact ((TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hΦ_dr).mpr
      hdbar0).differentiableWithinAt
  let u : ℂ → ℂ := fun z ↦ cexp (-Φ z)
  let h_sol : ℂ → ℂ := fun z ↦ if g₂ z = 0 then g₁ z * b z else (u z - g₁ z) / g₂ z
  have hu_diff : DifferentiableOn ℂ u (ball (0 : ℂ) 1) := hΦ_diff.neg.cexp
  have hφ_re : ∀ z ∈ ball (0 : ℂ) 1, |(φ z).re| ≤ M₀ := fun z hz ↦ by
    have hz' : z ∈ ball (0 : ℂ) R' := ball_subset_ball hR'.le hz
    have hnorm : Real.exp (ψ z).re = ‖F₀ z‖ := by rw [← Complex.norm_exp, hψ_exp z hz']
    have hlog_eq : (ψ z).re = Real.log ‖F₀ z‖ := by rw [← hnorm, Real.log_exp]
    have hup : (ψ z).re ≤ Real.log C₀ := by
      rw [hlog_eq]; exact Real.log_le_log (hc₀.trans_le (hF₀_low z hz')) (hF₀_up z hz)
    have hlow' : -Real.log c₀⁻¹ ≤ (ψ z).re := by
      rw [hlog_eq, Real.log_inv, neg_neg]; exact Real.log_le_log hc₀ (hF₀_low z hz')
    dsimp only [φ]
    rw [Complex.neg_re, abs_neg, abs_le]
    exact ⟨by linarith [le_max_right (Real.log C₀) (Real.log c₀⁻¹)], hup.trans (le_max_left _ _)⟩
  have hΦ_re : ∀ z ∈ ball (0 : ℂ) 1, |(Φ z).re| ≤ max M₀ 0 + M := fun z hz ↦ by
    have h1 : |(φ z).re| ≤ max M₀ 0 := (hφ_re z hz).trans (le_max_left _ _)
    have h2 : |(g₂ z * b z).re| ≤ M := by
      calc |(g₂ z * b z).re| ≤ ‖g₂ z * b z‖ := Complex.abs_re_le_norm _
        _ = ‖g₂ z‖ * ‖b z‖ := norm_mul _ _
        _ ≤ 1 * M :=
            mul_le_mul (hg₂_bd z (ball_subset_closedBall hz)) (hb_bd' z hz)
              (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    dsimp only [Φ]; rw [Complex.sub_re]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  set E₁ : ℝ := Real.exp (max M₀ 0 + M)
  set C : ℝ := complexLogBezoutBound c₀ C₀ η B₁ B₂
  have hE₁_le_C : E₁ ≤ C := (le_max_left _ _).trans (le_max_right 1 _)
  have hu_bd : ∀ z ∈ ball (0 : ℂ) 1, C⁻¹ ≤ ‖u z‖ ∧ ‖u z‖ ≤ C := fun z hz ↦ by
    have hre := abs_le.mp (hΦ_re z hz)
    have hnorm : ‖u z‖ = Real.exp (-(Φ z).re) := by dsimp only [u]; rw [Complex.norm_exp, neg_re]
    rw [hnorm]
    constructor
    · calc C⁻¹ ≤ E₁⁻¹ := inv_anti₀ (Real.exp_pos _) hE₁_le_C
        _ = Real.exp (-(max M₀ 0 + M)) := (Real.exp_neg _).symm
        _ ≤ Real.exp (-(Φ z).re) := Real.exp_le_exp.mpr (by linarith [hre.2])
    · exact (Real.exp_le_exp.mpr (by linarith [hre.1])).trans hE₁_le_C
  let U₁ : Set ℂ := ball (0 : ℂ) 1 ∩ U
  have hU₁_open : IsOpen U₁ := isOpen_ball.inter hU_open
  have hb_holo_U₁ : DifferentiableOn ℂ b U₁ := by
    intro z hz
    have hb_dr : DifferentiableAt ℝ b z :=
      ((hb_c1 z hz.1).contDiffAt (isOpen_ball.mem_nhds hz.1)).differentiableAt one_ne_zero
    have h0 : TauCeti.conjWirtingerDeriv b z 1 = 0 := by
      rw [hb_dbar z hz.1, hμ_zero_U z hz.2]
    exact ((TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hb_dr).mpr
      h0).differentiableWithinAt
  have hh_eq_U₁ : ∀ w ∈ U₁, h_sol w = g₁ w * b w * expRem (-(g₂ w * b w)) := fun w hw ↦ by
    have hmatch : cexp (-φ w) = g₁ w := by
      dsimp only [φ]; rw [neg_neg, hψ_exp w (hsubR' hw.2.1), hF₀_match w (hsubR' hw.2.1) hw.2.2]
    dsimp only [h_sol]
    split_ifs with h0
    · have hexp0 : expRem 0 = 1 := ite_eq_left rfl
      rw [h0, zero_mul, neg_zero, hexp0, mul_one]
    · have hu_eq : u w - g₁ w = g₁ w * (cexp (g₂ w * b w) - 1) := by
        dsimp only [u, Φ]
        rw [show -(φ w - g₂ w * b w) = -φ w + g₂ w * b w by ring, Complex.exp_add, hmatch]
        ring
      have hrem := expRem_mul (-(g₂ w * b w))
      rw [neg_neg] at hrem
      have hmul : g₂ w * (g₁ w * b w * expRem (-(g₂ w * b w))) = u w - g₁ w := by
        rw [hu_eq]
        calc g₂ w * (g₁ w * b w * expRem (-(g₂ w * b w)))
            = -g₁ w * (-(g₂ w * b w) * expRem (-(g₂ w * b w))) := by ring
          _ = -g₁ w * (1 - cexp (g₂ w * b w)) := by rw [hrem]
          _ = g₁ w * (cexp (g₂ w * b w) - 1) := by ring
      exact (div_eq_iff h0).mpr (by rw [mul_comm, hmul])
  have hh_diff : DifferentiableOn ℂ h_sol (ball (0 : ℂ) 1) := by
    intro z hz
    by_cases h0 : g₂ z = 0
    · have hzU₁ : z ∈ U₁ := ⟨hz, hsub1 hz, by rw [h0, norm_zero]; exact hη⟩
      have hev : h_sol =ᶠ[𝓝 z] fun w ↦ g₁ w * b w * expRem (-(g₂ w * b w)) := by
        filter_upwards [hU₁_open.mem_nhds hzU₁] with w hw; exact hh_eq_U₁ w hw
      have hd₁ : DifferentiableAt ℂ g₁ z :=
        (hg₁.mono (ball_subset_ball hR₀.le)).differentiableAt (isOpen_ball.mem_nhds hz)
      have hd₂ : DifferentiableAt ℂ g₂ z :=
        (hg₂.mono (ball_subset_ball hR₀.le)).differentiableAt (isOpen_ball.mem_nhds hz)
      have hdb : DifferentiableAt ℂ b z := hb_holo_U₁.differentiableAt (hU₁_open.mem_nhds hzU₁)
      have hd_rem : DifferentiableAt ℂ (fun w ↦ expRem (-(g₂ w * b w))) z :=
        differentiable_expRem.differentiableAt.comp z (hd₂.mul hdb).neg
      exact (((hd₁.mul hdb).mul hd_rem).congr_of_eventuallyEq hev).differentiableWithinAt
    · have hV_open : IsOpen {w ∈ ball (0 : ℂ) 1 | g₂ w ≠ 0} :=
        (hg₂.mono (ball_subset_ball hR₀.le)).continuousOn.isOpen_inter_preimage
          isOpen_ball isOpen_ne
      have hev : h_sol =ᶠ[𝓝 z] fun w ↦ (u w - g₁ w) / g₂ w := by
        filter_upwards [hV_open.mem_nhds ⟨hz, h0⟩] with w hw; simp [h_sol, hw.2]
      have hdu : DifferentiableAt ℂ u z := hu_diff.differentiableAt (isOpen_ball.mem_nhds hz)
      have hd₁ : DifferentiableAt ℂ g₁ z :=
        (hg₁.mono (ball_subset_ball hR₀.le)).differentiableAt (isOpen_ball.mem_nhds hz)
      have hd₂ : DifferentiableAt ℂ g₂ z :=
        (hg₂.mono (ball_subset_ball hR₀.le)).differentiableAt (isOpen_ball.mem_nhds hz)
      exact (((hdu.sub hd₁).div hd₂ h0).congr_of_eventuallyEq hev).differentiableWithinAt
  have hh_bd : ∀ z ∈ ball (0 : ℂ) 1, ‖h_sol z‖ ≤ C := fun z hz ↦ by
    by_cases hlt : ‖g₂ z‖ < η
    · have hzU₁ : z ∈ U₁ := ⟨hz, hsub1 hz, hlt⟩
      rw [hh_eq_U₁ z hzU₁, norm_mul, norm_mul]
      have hg₁_le : ‖g₁ z‖ ≤ 1 := hg₁_bd z (ball_subset_closedBall hz)
      have hg₂_le : ‖g₂ z‖ ≤ 1 := hg₂_bd z (ball_subset_closedBall hz)
      have hb_le : ‖b z‖ ≤ M := hb_bd' z hz
      have hM_nn : 0 ≤ M := (norm_nonneg (b z)).trans hb_le
      have hrem_le : ‖expRem (-(g₂ z * b z))‖ ≤ Real.exp M := by
        refine (norm_expRem_le _).trans (Real.exp_le_exp.mpr ?_)
        rw [norm_neg, norm_mul]
        calc ‖g₂ z‖ * ‖b z‖ ≤ 1 * M := mul_le_mul hg₂_le hb_le (norm_nonneg _) zero_le_one
          _ = M := one_mul M
      have hprod : ‖g₁ z‖ * ‖b z‖ * ‖expRem (-(g₂ z * b z))‖ ≤ M * Real.exp M := by
        calc ‖g₁ z‖ * ‖b z‖ * ‖expRem (-(g₂ z * b z))‖
            ≤ (1 * M) * Real.exp M :=
              mul_le_mul (mul_le_mul hg₁_le hb_le (norm_nonneg _) zero_le_one) hrem_le
                (norm_nonneg _) (by positivity)
          _ = M * Real.exp M := by ring
      exact hprod.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right 1 _)))
    · push Not at hlt
      have hne : g₂ z ≠ 0 := norm_pos_iff.mp (hη.trans_le hlt)
      have hh_eq : h_sol z = (u z - g₁ z) / g₂ z := by simp [h_sol, hne]
      rw [hh_eq, norm_div]
      have hnum : ‖u z - g₁ z‖ ≤ 1 + E₁ := by
        have huE₁ : ‖u z‖ ≤ E₁ := by
          have hre := abs_le.mp (hΦ_re z hz)
          dsimp only [u]; rw [Complex.norm_exp, neg_re]
          exact Real.exp_le_exp.mpr (by linarith [hre.1])
        calc ‖u z - g₁ z‖ ≤ ‖u z‖ + ‖g₁ z‖ := norm_sub_le _ _
          _ ≤ E₁ + 1 := add_le_add huE₁ (hg₁_bd z (ball_subset_closedBall hz))
          _ = 1 + E₁ := add_comm _ _
      have hdiv : ‖u z - g₁ z‖ / ‖g₂ z‖ ≤ (1 + E₁) / η :=
        div_le_div₀ (by positivity) hnum hη hlt
      exact hdiv.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right 1 _)))
  have hbez : ∀ z ∈ ball (0 : ℂ) 1, g₁ z + h_sol z * g₂ z = u z := fun z hz ↦ by
    by_cases h0 : g₂ z = 0
    · have hzU₁ : z ∈ U₁ := ⟨hz, hsub1 hz, by rw [h0, norm_zero]; exact hη⟩
      have hmatch : cexp (-φ z) = g₁ z := by
        dsimp only [φ]
        rw [neg_neg, hψ_exp z (hsubR' hzU₁.2.1), hF₀_match z (hsubR' hzU₁.2.1) hzU₁.2.2]
      simp only [u, Φ, h0, mul_zero, zero_mul, sub_zero, add_zero, hmatch]
    · simp only [h_sol, h0, ↓reduceIte, div_mul_cancel₀ _ h0, add_sub_cancel]
  exact ⟨u, h_sol, hu_diff, hh_diff, hu_bd, hh_bd, hbez⟩

/-! ### Section 2: Polar-Coordinate $C^2$ and $\bar\partial$ Calculus -/

/-- Definitional formula for `polar r θ` for downstream rewriting. -/
lemma polar_def (r θ : ℝ) : polar r θ = (r : ℂ) * cexp ((θ : ℂ) * I) := rfl

/-- Pull a polar function `H : ℝ × ℝ → ℂ` back to `ℂ` via `(‖z‖, arg z)`. -/
def fromPolar (H : ℝ × ℝ → ℂ) (z : ℂ) : ℂ := H (‖z‖, Complex.arg z)

/-- A polar function `H : ℝ × ℝ → ℂ` is `2π`-periodic in its angular coordinate. -/
def IsPolarPeriodic (H : ℝ × ℝ → ℂ) : Prop :=
  ∀ r θ : ℝ, H (r, θ + 2 * π) = H (r, θ)

lemma isPolarPeriodic_add_int {H : ℝ × ℝ → ℂ} (hH : IsPolarPeriodic H) (r θ : ℝ) (k : ℤ) :
    H (r, θ + (k : ℝ) * (2 * π)) = H (r, θ) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [show θ + ((n : ℝ) + 1) * (2 * π) = (θ + (n : ℝ) * (2 * π)) + 2 * π by ring, hH, ih]
  | pred n ih =>
    push_cast at ih ⊢
    have h1 := hH r (θ + (-(n : ℝ) - 1) * (2 * π))
    rw [show θ + (-(n : ℝ) - 1) * (2 * π) + 2 * π = θ + (-(n : ℝ)) * (2 * π) by ring] at h1
    rw [← h1, ih]

@[simp]
lemma fromPolar_polar {H : ℝ × ℝ → ℂ} (hH : IsPolarPeriodic H) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    fromPolar H (polar r θ) = H (r, θ) := by
  unfold fromPolar
  rw [norm_polar hr.le]
  have harg : ∃ k : ℤ, Complex.arg (polar r θ) = θ + (k : ℝ) * (2 * π) := by
    have h1 : cexp ((Complex.arg (polar r θ) : ℂ) * I) = cexp ((θ : ℂ) * I) := by
      have hsc := Complex.norm_mul_exp_arg_mul_I (polar r θ)
      rw [norm_polar hr.le] at hsc
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      exact mul_left_cancel₀ hrC (by simpa [polar_def] using hsc)
    have hdiv : cexp (((Complex.arg (polar r θ) - θ : ℝ) : ℂ) * I) = 1 := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, h1, div_self (Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hdiv
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    simp only [Complex.ofReal_re, mul_re, Complex.intCast_re, Complex.ofReal_im,
      mul_im, Complex.intCast_im, zero_mul, sub_zero, add_zero, I_im, mul_one, I_re,
      show (2 : ℂ) * π = ((2 * π : ℝ) : ℂ) by push_cast; rfl] at him
    linarith
  obtain ⟨k, hk⟩ := harg
  rw [hk]
  exact isPolarPeriodic_add_int hH r θ k

/-- Local smooth polar inverse around `z₀ = polar r₀ θ₀` (`r₀ > 0`). -/
private def localPolarInv (θ₀ : ℝ) (z : ℂ) : ℝ × ℝ :=
  (‖z‖, θ₀ + (Complex.log (z * cexp (-(θ₀ : ℂ) * I))).im)

private lemma localPolarInv_eventually_eq_fromPolar {H : ℝ × ℝ → ℂ} (hH : IsPolarPeriodic H)
    {r₀ θ₀ : ℝ} (hr₀ : 0 < r₀) :
    fromPolar H =ᶠ[𝓝 (polar r₀ θ₀)] fun z ↦ H (localPolarInv θ₀ z) := by
  have hrot0 : polar r₀ θ₀ * cexp (-(θ₀ : ℂ) * I) = (r₀ : ℂ) := by
    simp only [polar_def, mul_assoc, ← Complex.exp_add]
    rw [show (θ₀ : ℂ) * I + -(θ₀ : ℂ) * I = 0 by ring, Complex.exp_zero, mul_one]
  have hslit0 : polar r₀ θ₀ * cexp (-(θ₀ : ℂ) * I) ∈ Complex.slitPlane := by
    rw [hrot0]; exact Or.inl (by simpa using hr₀)
  have hcont_rot : Continuous (fun z : ℂ ↦ z * cexp (-(θ₀ : ℂ) * I)) :=
    continuous_id.mul continuous_const
  have hopen : IsOpen {z : ℂ | z ≠ 0 ∧ z * cexp (-(θ₀ : ℂ) * I) ∈ Complex.slitPlane} :=
    isOpen_ne.inter (Complex.isOpen_slitPlane.preimage hcont_rot)
  have hne0 : polar r₀ θ₀ ≠ 0 := by
    rw [ne_eq, ← norm_eq_zero, norm_polar hr₀.le]; exact hr₀.ne'
  filter_upwards [hopen.mem_nhds ⟨hne0, hslit0⟩] with z ⟨hzne, _⟩
  have hrpos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
  have hrot_ne : z * cexp (-(θ₀ : ℂ) * I) ≠ 0 := mul_ne_zero hzne (Complex.exp_ne_zero _)
  have hre_log : (Complex.log (z * cexp (-(θ₀ : ℂ) * I))).re = Real.log ‖z‖ := by
    rw [Complex.log_re, norm_mul, show -(θ₀ : ℂ) * I = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz_eq : z = polar ‖z‖ (θ₀ + (Complex.log (z * cexp (-(θ₀ : ℂ) * I))).im) := by
    have hexp := Complex.exp_log hrot_ne
    have h1 : cexp (Complex.log (z * cexp (-(θ₀ : ℂ) * I))) =
        (‖z‖ : ℂ) * cexp (((Complex.log (z * cexp (-(θ₀ : ℂ) * I))).im : ℂ) * I) := by
      have hdecomp : Complex.log (z * cexp (-(θ₀ : ℂ) * I)) =
          ((Complex.log (z * cexp (-(θ₀ : ℂ) * I))).re : ℂ) +
            ((Complex.log (z * cexp (-(θ₀ : ℂ) * I))).im : ℂ) * I :=
        (Complex.re_add_im _).symm
      conv_lhs => rw [hdecomp]
      rw [Complex.exp_add, hre_log, ← Complex.ofReal_exp, Real.exp_log hrpos]
    rw [h1] at hexp
    have h2 : z = (z * cexp (-(θ₀ : ℂ) * I)) * cexp ((θ₀ : ℂ) * I) := by
      rw [mul_assoc, ← Complex.exp_add, show -(θ₀ : ℂ) * I + (θ₀ : ℂ) * I = 0 by ring,
        Complex.exp_zero, mul_one]
    conv_lhs => rw [h2, ← hexp]
    simp only [polar_def, Complex.ofReal_add, add_mul, Complex.exp_add]; ring
  conv_lhs => rw [hz_eq]
  rw [fromPolar_polar hH hrpos]
  rfl

private lemma localPolarInv_contDiffAt {r₀ θ₀ : ℝ} (hr₀ : 0 < r₀) :
    ContDiffAt ℝ 2 (localPolarInv θ₀) (polar r₀ θ₀) := by
  have hrot0 : polar r₀ θ₀ * cexp (-(θ₀ : ℂ) * I) = (r₀ : ℂ) := by
    simp only [polar_def, mul_assoc, ← Complex.exp_add]
    rw [show (θ₀ : ℂ) * I + -(θ₀ : ℂ) * I = 0 by ring, Complex.exp_zero, mul_one]
  have hslit0 : polar r₀ θ₀ * cexp (-(θ₀ : ℂ) * I) ∈ Complex.slitPlane := by
    rw [hrot0]; exact Or.inl (by simpa using hr₀)
  have hne0 : polar r₀ θ₀ ≠ 0 := by
    rw [ne_eq, ← norm_eq_zero, norm_polar hr₀.le]; exact hr₀.ne'
  have hrot_cd : ContDiffAt ℝ 2 (fun z : ℂ ↦ z * cexp (-(θ₀ : ℂ) * I)) (polar r₀ θ₀) :=
    contDiffAt_id.mul contDiffAt_const
  have hlog_cd : ContDiffAt ℝ 2 Complex.log (polar r₀ θ₀ * cexp (-(θ₀ : ℂ) * I)) :=
    (((differentiableOn_clog_slitPlane.contDiffOn Complex.isOpen_slitPlane)
      _ hslit0).contDiffAt (Complex.isOpen_slitPlane.mem_nhds hslit0)).restrict_scalars ℝ
  have hlog_rot : ContDiffAt ℝ 2
      (fun z : ℂ ↦ Complex.log (z * cexp (-(θ₀ : ℂ) * I))) (polar r₀ θ₀) :=
    ContDiffAt.comp (g := Complex.log) (f := fun z ↦ z * cexp (-(θ₀ : ℂ) * I))
      (polar r₀ θ₀) hlog_cd hrot_cd
  have hnorm_ev : (fun z : ℂ ↦ ‖z‖) =ᶠ[𝓝 (polar r₀ θ₀)]
      fun z ↦ Real.exp (Complex.log (z * cexp (-(θ₀ : ℂ) * I))).re := by
    filter_upwards [isOpen_ne.mem_nhds hne0] with z hz
    rw [Complex.log_re, norm_mul,
      show -(θ₀ : ℂ) * I = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Real.exp_log (norm_pos_iff.mpr hz)]
  have hnorm_cd : ContDiffAt ℝ 2 (fun z : ℂ ↦ ‖z‖) (polar r₀ θ₀) :=
    (ContDiffAt.comp (g := Real.exp) (polar r₀ θ₀) Real.contDiff_exp.contDiffAt
      (ContDiffAt.comp (g := Complex.reCLM) (polar r₀ θ₀)
        Complex.reCLM.contDiff.contDiffAt hlog_rot)).congr_of_eventuallyEq hnorm_ev
  have him_cd : ContDiffAt ℝ 2
      (fun z : ℂ ↦ θ₀ + (Complex.log (z * cexp (-(θ₀ : ℂ) * I))).im) (polar r₀ θ₀) :=
    contDiffAt_const.add
      (ContDiffAt.comp (g := Complex.imCLM) (polar r₀ θ₀)
        Complex.imCLM.contDiff.contDiffAt hlog_rot)
  exact hnorm_cd.prodMk him_cd

private lemma localPolarInv_apply_self {r₀ θ₀ : ℝ} (hr₀ : 0 < r₀) :
    localPolarInv θ₀ (polar r₀ θ₀) = (r₀, θ₀) := by
  have hrot0 : polar r₀ θ₀ * cexp (-(θ₀ : ℂ) * I) = (r₀ : ℂ) := by
    simp only [polar_def, mul_assoc, ← Complex.exp_add]
    rw [show (θ₀ : ℂ) * I + -(θ₀ : ℂ) * I = 0 by ring, Complex.exp_zero, mul_one]
  simp only [localPolarInv, norm_polar hr₀.le, hrot0, Complex.log_im,
    Complex.arg_ofReal_of_nonneg hr₀.le, add_zero]

/-- A `2π`-periodic polar function `H` that is `C²` at `(r₀, θ₀)` (`r₀ > 0`) pulls back to a
`C²` function at `polar r₀ θ₀`. -/
theorem contDiffAt_fromPolar {H : ℝ × ℝ → ℂ} (hH : IsPolarPeriodic H) {r₀ θ₀ : ℝ} (hr₀ : 0 < r₀)
    (hcd : ContDiffAt ℝ 2 H (r₀, θ₀)) :
    ContDiffAt ℝ 2 (fromPolar H) (polar r₀ θ₀) := by
  have hcomp : ContDiffAt ℝ 2 (fun z ↦ H (localPolarInv θ₀ z)) (polar r₀ θ₀) := by
    have hcd' : ContDiffAt ℝ 2 H (localPolarInv θ₀ (polar r₀ θ₀)) := by
      rwa [localPolarInv_apply_self hr₀]
    exact hcd'.comp (polar r₀ θ₀) (localPolarInv_contDiffAt hr₀)
  exact hcomp.congr_of_eventuallyEq (localPolarInv_eventually_eq_fromPolar hH hr₀)

/-- Exact $\bar\partial$-bound for `fromPolar H` in polar partial derivatives:
`‖∂̄ (fromPolar H) (polar r₀ θ₀) 1‖ ≤ (1/2) * (‖∂_r H‖ + (1/r₀) * ‖∂_θ H‖)`. -/
theorem norm_conjWirtingerDeriv_fromPolar_le {H : ℝ × ℝ → ℂ} (hH : IsPolarPeriodic H)
    {r₀ θ₀ : ℝ} (hr₀ : 0 < r₀) (hdiff : DifferentiableAt ℝ H (r₀, θ₀)) :
    ‖TauCeti.conjWirtingerDeriv (fromPolar H) (polar r₀ θ₀) 1‖ ≤
      (1 / 2) * (‖fderiv ℝ H (r₀, θ₀) (1, 0)‖ + (1 / r₀) * ‖fderiv ℝ H (r₀, θ₀) (0, 1)‖) := by
  set z₀ := polar r₀ θ₀
  have hrot0 : z₀ * cexp (-(θ₀ : ℂ) * I) = (r₀ : ℂ) := by
    simp only [z₀, polar_def, mul_assoc, ← Complex.exp_add]
    rw [show (θ₀ : ℂ) * I + -(θ₀ : ℂ) * I = 0 by ring, Complex.exp_zero, mul_one]
  have hslit0 : z₀ * cexp (-(θ₀ : ℂ) * I) ∈ Complex.slitPlane := by
    rw [hrot0]; exact Or.inl (by simpa using hr₀)
  have hne0 : z₀ ≠ 0 := by
    rw [ne_eq, ← norm_eq_zero, norm_polar hr₀.le]; exact hr₀.ne'
  let w : ℂ → ℂ := fun z ↦ Complex.log (z * cexp (-(θ₀ : ℂ) * I))
  have hw_deriv : HasDerivAt w z₀⁻¹ z₀ := by
    have h1 : HasDerivAt (fun z : ℂ ↦ z * cexp (-(θ₀ : ℂ) * I)) (cexp (-(θ₀ : ℂ) * I)) z₀ := by
      simpa using (hasDerivAt_id z₀).mul_const (cexp (-(θ₀ : ℂ) * I))
    have h2 := (Complex.hasDerivAt_log hslit0).comp z₀ h1
    have hval : (z₀ * cexp (-(θ₀ : ℂ) * I))⁻¹ * cexp (-(θ₀ : ℂ) * I) = z₀⁻¹ := by
      rw [mul_inv, mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), mul_one]
    rwa [hval] at h2
  have hw_fderiv : HasFDerivAt w ((z₀⁻¹ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) z₀ := by
    have h1 := hw_deriv.hasFDerivAt.restrictScalars ℝ
    convert h1 using 1; ext v; simp [smul_eq_mul, mul_comm]
  have hnorm_ev : (fun z : ℂ ↦ ‖z‖) =ᶠ[𝓝 z₀] fun z ↦ Real.exp (w z).re := by
    filter_upwards [isOpen_ne.mem_nhds hne0] with z hz
    dsimp only [w]
    rw [Complex.log_re, norm_mul, show -(θ₀ : ℂ) * I = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Real.exp_log (norm_pos_iff.mpr hz)]
  have hwre_fd : HasFDerivAt (fun z : ℂ ↦ (w z).re)
      (Complex.reCLM.comp ((z₀⁻¹ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)) z₀ :=
    Complex.reCLM.hasFDerivAt.comp z₀ hw_fderiv
  have hwim_fd : HasFDerivAt (fun z : ℂ ↦ θ₀ + (w z).im)
      (Complex.imCLM.comp ((z₀⁻¹ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)) z₀ := by
    have h1 := (hasFDerivAt_const θ₀ z₀).add (Complex.imCLM.hasFDerivAt.comp z₀ hw_fderiv)
    rw [zero_add] at h1
    exact h1
  have hnorm_fd : HasFDerivAt (fun z : ℂ ↦ ‖z‖)
      (r₀ • (Complex.reCLM.comp ((z₀⁻¹ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ))) z₀ := by
    have hexp_re : Real.exp (w z₀).re = r₀ := by
      dsimp only [w]; rw [hrot0, Complex.log_re, Complex.norm_real,
        Real.norm_of_nonneg hr₀.le, Real.exp_log hr₀]
    have h1 := (Real.hasDerivAt_exp (w z₀).re).hasFDerivAt.comp z₀ hwre_fd
    have h2 : HasFDerivAt (fun z : ℂ ↦ Real.exp (w z).re)
        (r₀ • (Complex.reCLM.comp ((z₀⁻¹ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ))) z₀ := by
      have heqL : (ContinuousLinearMap.toSpanSingleton ℝ (Real.exp (w z₀).re)).comp
          (Complex.reCLM.comp ((z₀⁻¹ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)) =
          r₀ • (Complex.reCLM.comp ((z₀⁻¹ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)) := by
        ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
          smul_apply, smul_eq_mul, hexp_re, mul_comm]
      rw [heqL] at h1
      exact h1
    exact h2.congr_of_eventuallyEq hnorm_ev
  have hp_fd : HasFDerivAt (localPolarInv θ₀)
      ((r₀ • (Complex.reCLM.comp ((z₀⁻¹ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ))).prod
        (Complex.imCLM.comp ((z₀⁻¹ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ))) z₀ :=
    hnorm_fd.prodMk hwim_fd
  have hH_fd : HasFDerivAt H (fderiv ℝ H (r₀, θ₀)) (localPolarInv θ₀ z₀) := by
    rw [localPolarInv_apply_self hr₀]; exact hdiff.hasFDerivAt
  have hcomp_fd := (hH_fd.comp z₀ hp_fd).congr_of_eventuallyEq
    (localPolarInv_eventually_eq_fromPolar hH hr₀)
  have hz₀_inv : z₀⁻¹ = ((r₀⁻¹ : ℝ) : ℂ) * cexp (-(θ₀ : ℂ) * I) := by
    apply inv_eq_of_mul_eq_one_right
    calc z₀ * (((r₀⁻¹ : ℝ) : ℂ) * cexp (-(θ₀ : ℂ) * I))
        = ((r₀⁻¹ : ℝ) : ℂ) * (z₀ * cexp (-(θ₀ : ℂ) * I)) := by ring
      _ = ((r₀⁻¹ : ℝ) : ℂ) * (r₀ : ℂ) := by rw [hrot0]
      _ = 1 := by rw [← Complex.ofReal_mul, inv_mul_cancel₀ hr₀.ne', Complex.ofReal_one]
  have heneg : cexp (-(θ₀ : ℂ) * I) = (Real.cos θ₀ : ℂ) - (Real.sin θ₀ : ℂ) * I := by
    rw [show -(θ₀ : ℂ) * I = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hinv1_re : (z₀⁻¹ * 1).re = r₀⁻¹ * Real.cos θ₀ := by
    rw [mul_one, hz₀_inv, heneg]
    simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have hinv1_im : (z₀⁻¹ * 1).im = -(r₀⁻¹ * Real.sin θ₀) := by
    rw [mul_one, hz₀_inv, heneg]
    simp only [Complex.mul_im, Complex.sub_im, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_re]; ring
  have hinvI_re : (z₀⁻¹ * I).re = r₀⁻¹ * Real.sin θ₀ := by
    rw [hz₀_inv, heneg]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hinvI_im : (z₀⁻¹ * I).im = r₀⁻¹ * Real.cos θ₀ := by
    rw [hz₀_inv, heneg]
    simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hrestr : ∀ v : ℂ,
      ((z₀⁻¹ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) v = z₀⁻¹ * v := fun _ ↦ rfl
  set a : ℂ := fderiv ℝ H (r₀, θ₀) (1, 0)
  set b : ℂ := fderiv ℝ H (r₀, θ₀) (0, 1)
  have hlin_pair : ∀ x y : ℝ, fderiv ℝ H (r₀, θ₀) (x, y) = (x : ℂ) * a + (y : ℂ) * b := by
    intro x y
    have hdecomp : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hdecomp, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have hd1 : fderiv ℝ (fromPolar H) z₀ 1 =
      (Real.cos θ₀ : ℂ) * a + ((-(r₀⁻¹ * Real.sin θ₀) : ℝ) : ℂ) * b := by
    rw [hcomp_fd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, hrestr, smul_eq_mul]
    rw [hinv1_re, hinv1_im,
      show r₀ * (r₀⁻¹ * Real.cos θ₀) = Real.cos θ₀ by field_simp [hr₀.ne']]
    exact hlin_pair _ _
  have hdI : fderiv ℝ (fromPolar H) z₀ I =
      (Real.sin θ₀ : ℂ) * a + ((r₀⁻¹ * Real.cos θ₀ : ℝ) : ℂ) * b := by
    rw [hcomp_fd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, hrestr, smul_eq_mul]
    rw [hinvI_re, hinvI_im,
      show r₀ * (r₀⁻¹ * Real.sin θ₀) = Real.sin θ₀ by field_simp [hr₀.ne']]
    exact hlin_pair _ _
  have hcomb : TauCeti.conjWirtingerDeriv (fromPolar H) z₀ 1 =
      (2 : ℂ)⁻¹ * cexp ((θ₀ : ℂ) * I) * (a + ((r₀⁻¹ : ℝ) : ℂ) * I * b) := by
    rw [TauCeti.conjWirtingerDeriv_apply]
    simp only [smul_eq_mul, mul_one, hd1, hdI, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    push_cast; ring_nf; simp [Complex.I_sq]; ring
  rw [hcomb, norm_mul, norm_mul, norm_inv, Complex.norm_ofNat, Complex.norm_exp_ofReal_mul_I,
    mul_one]
  have htri : ‖a + ((r₀⁻¹ : ℝ) : ℂ) * I * b‖ ≤ ‖a‖ + (1 / r₀) * ‖b‖ := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le),
      Complex.norm_I, mul_one, one_div]
  calc (2 : ℝ)⁻¹ * ‖a + ((r₀⁻¹ : ℝ) : ℂ) * I * b‖
      ≤ (2 : ℝ)⁻¹ * (‖a‖ + (1 / r₀) * ‖b‖) := mul_le_mul_of_nonneg_left htri (by positivity)
    _ = (1 / 2) * (‖a‖ + (1 / r₀) * ‖b‖) := by ring

/-! ### Section 3: Polar Tent Carleson Criterion and Dyadic Cover Helpers -/

/-- Monotonicity of `IsDiscCarlesonWith` in the weight on `ball 0 1 \ {0}` (without requiring
measurability of `w₁` or `w₂`). -/
lemma isDiscCarlesonWith_mono {A : ℝ≥0} {w₁ w₂ : ℂ → ℝ≥0∞}
    (hle : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → w₁ z ≤ w₂ z) (hw₂ : IsDiscCarlesonWith A w₂) :
    IsDiscCarlesonWith A w₁ := by
  have hle_set : ∀ S : Set (UnitAddCircle × ℝ), MeasurableSet S →
      discWeightMeasure w₁ S ≤ discWeightMeasure w₂ S := fun S hS ↦ by
    have hprod_eq : μT.prod (volume.restrict (Ioo (0 : ℝ) 1)) =
        (μT.prod volume).restrict (univ ×ˢ Ioo (0 : ℝ) 1) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    calc discWeightMeasure w₁ S
        = ∫⁻ p in S, ENNReal.ofReal (2 * π * (1 - p.2)) * w₁ (upperToDisc p)
            ∂(μT.prod (volume.restrict (Ioo (0 : ℝ) 1))) := MeasureTheory.withDensity_apply _ hS
      _ = ∫⁻ p in S ∩ (univ ×ˢ Ioo (0 : ℝ) 1),
            ENNReal.ofReal (2 * π * (1 - p.2)) * w₁ (upperToDisc p) ∂(μT.prod volume) := by
          rw [hprod_eq, Measure.restrict_restrict hS]
      _ ≤ ∫⁻ p in S ∩ (univ ×ˢ Ioo (0 : ℝ) 1),
            ENNReal.ofReal (2 * π * (1 - p.2)) * w₂ (upperToDisc p) ∂(μT.prod volume) := by
          refine setLIntegral_mono' (hS.inter (MeasurableSet.univ.prod measurableSet_Ioo)) ?_
          intro p hp
          have hmem : upperToDisc p ∈ ball (0 : ℂ) 1 := upperToDisc_mem_ball hp.2.2.1 hp.2.2.2
          have hne : upperToDisc p ≠ 0 := by
            rw [ne_eq, ← norm_eq_zero, norm_upperToDisc hp.2.2.2.le]; linarith [hp.2.2.2]
          exact mul_le_mul_of_nonneg_left (hle _ hmem hne) zero_le
      _ = ∫⁻ p in S, ENNReal.ofReal (2 * π * (1 - p.2)) * w₂ (upperToDisc p)
            ∂(μT.prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
          rw [hprod_eq, Measure.restrict_restrict hS]
      _ = discWeightMeasure w₂ S := (MeasureTheory.withDensity_apply _ hS).symm
  refine ⟨?_, fun c r hr ↦ ?_⟩
  · have h0 := hle_set (univ ×ˢ Iic (0 : ℝ)) (MeasurableSet.univ.prod measurableSet_Iic)
    exact le_antisymm (h0.trans hw₂.1.le) zero_le
  · exact (hle_set (carlesonTent c r) (measurableSet_carlesonTent c r)).trans (hw₂.2 c hr)

private lemma volume_eq_μT_loc : (volume : Measure UnitAddCircle) = μT := by
  change (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle (T := 1)
  simp [AddCircle.volume_eq_smul_haarAddCircle]

private lemma μT_ball_eq_loc (x : UnitAddCircle) (r : ℝ) :
    μT (ball x r) = ENNReal.ofReal (min 1 (2 * r)) := by
  rw [← volume_eq_μT_loc, ← measure_congr AddCircle.closedBall_ae_eq_ball,
    AddCircle.volume_closedBall]

private lemma abs_le_dist_unitAddCircle {x x₀ : ℝ} (hx : x ∈ Ioc (x₀ - 1 / 2) (x₀ + 1 / 2)) :
    |x - x₀| ≤ dist (x : UnitAddCircle) (x₀ : UnitAddCircle) := by
  have hy : |x - x₀| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [dist_eq_norm]
  have hsub : ((x : UnitAddCircle) - (x₀ : UnitAddCircle)) = ((x - x₀ : ℝ) : UnitAddCircle) := by
    rw [QuotientAddGroup.mk_sub]
  rw [hsub]
  exact ((AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using hy)).ge

private lemma upperToDisc_eq_polar (x h : ℝ) :
    upperToDisc ((x : UnitAddCircle), h) = polar (1 - h) (2 * π * x) := by
  simp only [upperToDisc_apply, polar_def, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]

/-- Polar tent Carleson criterion: reduces `IsDiscCarlesonWith ⟨A, hA⟩ w` (for measurable `w`)
to ordinary 2D Lebesgue integrals over
`(h, θ) ∈ Ioo 0 (min r 1) × Ioo (θ₀ - 2π r') (θ₀ + 2π r')` (`r' = min (1/2) r`). -/
theorem isDiscCarlesonWith_of_polar_tent_le {A : ℝ} (hA : 0 ≤ A) {w : ℂ → ℝ≥0∞}
    (hw : Measurable w)
    (htent : ∀ θ₀ : ℝ, ∀ r : ℝ, 0 < r →
      let r' : ℝ := min (1 / 2) r
      ∫⁻ h in Ioo (0 : ℝ) (min r 1),
        ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'), w (polar (1 - h) θ) ≤
          ENNReal.ofReal (A * min 1 (2 * r))) :
    IsDiscCarlesonWith ⟨A, hA⟩ w := by
  refine isDiscCarlesonWith_of_tent_le fun c r hr ↦ ?_
  rw [μT_ball_eq_loc c r]
  let Ann : ℝ≥0 := ⟨A, hA⟩
  have hcoe : (Ann : ℝ≥0∞) * ENNReal.ofReal (min 1 (2 * r)) =
      ENNReal.ofReal (A * min 1 (2 * r)) := by
    rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_eq_coe_nnreal hA]; rfl
  change _ ≤ (Ann : ℝ≥0∞) * ENNReal.ofReal (min 1 (2 * r))
  rw [hcoe]
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective c
  set r' : ℝ := min (1 / 2) r
  have hr'_pos : 0 < r' := lt_min (by norm_num) hr
  have hr'_le : r' ≤ 1 / 2 := min_le_left _ _
  have hmeas_prod : Measurable (fun p : UnitAddCircle × ℝ ↦
      ENNReal.ofReal (2 * π * (1 - p.2)) * w (upperToDisc p)) :=
    (ENNReal.continuous_ofReal.measurable.comp
      (continuous_const.mul (continuous_const.sub continuous_snd)).measurable).mul
      (hw.comp continuous_upperToDisc.measurable)
  have hton :
      ∫⁻ p in ball (x₀ : UnitAddCircle) r ×ˢ Ioo (0 : ℝ) (min r 1),
        ENNReal.ofReal (2 * π * (1 - p.2)) * w (upperToDisc p) ∂(μT.prod volume) ≤
      ∫⁻ h in Ioo (0 : ℝ) (min r 1),
        ∫⁻ t in ball (x₀ : UnitAddCircle) r,
          ENNReal.ofReal (2 * π) * w (upperToDisc (t, h)) ∂μT := by
    rw [← Measure.prod_restrict, lintegral_prod_symm _ hmeas_prod.aemeasurable]
    refine setLIntegral_mono' measurableSet_Ioo fun h hh ↦ ?_
    refine setLIntegral_mono' isOpen_ball.measurableSet fun t _ ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (by dsimp only; nlinarith [hh.1, Real.pi_pos])) zero_le
  refine hton.trans ((?_ : _ ≤ _).trans (htent (2 * π * x₀) r hr))
  refine setLIntegral_mono' measurableSet_Ioo fun h _ ↦ ?_
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  rw [← lintegral_indicator isOpen_ball.measurableSet, ← volume_eq_μT_loc,
    ← UnitAddCircle.lintegral_preimage (x₀ - 1 / 2),
    show x₀ - 1 / 2 + 1 = x₀ + 1 / 2 by ring]
  have hsub_ind : ∀ x ∈ Ioc (x₀ - 1 / 2) (x₀ + 1 / 2),
      (ball (x₀ : UnitAddCircle) r).indicator
        (fun t ↦ ENNReal.ofReal (2 * π) * w (upperToDisc (t, h))) (x : UnitAddCircle) ≤
      (Ioc (x₀ - r') (x₀ + r')).indicator
        (fun y ↦ ENNReal.ofReal (2 * π) * w (polar (1 - h) (2 * π * y))) x := by
    intro x hx
    by_cases hmem : (x : UnitAddCircle) ∈ ball (x₀ : UnitAddCircle) r
    · have hx_r' : x ∈ Ioc (x₀ - r') (x₀ + r') := by
        rcases le_total (1 / 2 : ℝ) r with hge | hlt
        · have : r' = 1 / 2 := min_eq_left hge
          rwa [this]
        · have : r' = r := min_eq_right hlt
          have hd : |x - x₀| < r := (abs_le_dist_unitAddCircle hx).trans_lt (mem_ball.mp hmem)
          rw [this]
          exact ⟨by linarith [(abs_lt.mp hd).1], by linarith [(abs_lt.mp hd).2]⟩
      simp only [indicator_of_mem hmem, indicator_of_mem hx_r', upperToDisc_eq_polar]
      exact le_rfl
    · simp [indicator_of_notMem hmem]
  have hle1 : ∫⁻ x in Ioc (x₀ - 1 / 2) (x₀ + 1 / 2),
        (ball (x₀ : UnitAddCircle) r).indicator
          (fun t ↦ ENNReal.ofReal (2 * π) * w (upperToDisc (t, h))) (x : UnitAddCircle) ≤
      ∫⁻ x in Ioc (x₀ - r') (x₀ + r'),
        ENNReal.ofReal (2 * π) * w (polar (1 - h) (2 * π * x)) := by
    calc ∫⁻ x in Ioc (x₀ - 1 / 2) (x₀ + 1 / 2),
          (ball (x₀ : UnitAddCircle) r).indicator
            (fun t ↦ ENNReal.ofReal (2 * π) * w (upperToDisc (t, h))) (x : UnitAddCircle)
        ≤ ∫⁻ x in Ioc (x₀ - 1 / 2) (x₀ + 1 / 2),
            (Ioc (x₀ - r') (x₀ + r')).indicator
              (fun y ↦ ENNReal.ofReal (2 * π) * w (polar (1 - h) (2 * π * y))) x :=
          setLIntegral_mono' measurableSet_Ioc hsub_ind
      _ ≤ ∫⁻ x, (Ioc (x₀ - r') (x₀ + r')).indicator
            (fun y ↦ ENNReal.ofReal (2 * π) * w (polar (1 - h) (2 * π * y))) x :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ x in Ioc (x₀ - r') (x₀ + r'),
            ENNReal.ofReal (2 * π) * w (polar (1 - h) (2 * π * x)) :=
          lintegral_indicator measurableSet_Ioc _
  refine hle1.trans_eq ?_
  rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  let φ : ℝ → ℝ≥0∞ :=
    (Ioo (2 * π * x₀ - 2 * π * r') (2 * π * x₀ + 2 * π * r')).indicator
      (fun θ ↦ w (polar (1 - h) θ))
  have himg : ∀ x : ℝ, φ (2 * π * x) =
      (Ioo (x₀ - r') (x₀ + r')).indicator (fun y ↦ w (polar (1 - h) (2 * π * y))) x := by
    intro x
    have hiff : 2 * π * x ∈ Ioo (2 * π * x₀ - 2 * π * r') (2 * π * x₀ + 2 * π * r') ↔
        x ∈ Ioo (x₀ - r') (x₀ + r') := by
      simp only [mem_Ioo]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> nlinarith [Real.pi_pos]
    by_cases hx : x ∈ Ioo (x₀ - r') (x₀ + r')
    · simp [φ, hx, hiff.mpr hx]
    · simp [φ, hx, mt hiff.mp hx]
  have hmul := MeasureTheory.lintegral_map_equiv φ
    (MeasurableEquiv.mulLeft₀ (2 * π) h2pi.ne') (μ := volume)
  have hmap : Measure.map (MeasurableEquiv.mulLeft₀ (2 * π) h2pi.ne') volume =
      ENNReal.ofReal |(2 * π)⁻¹| • volume := by
    simpa [MeasurableEquiv.coe_mulLeft₀] using Real.map_volume_mul_left h2pi.ne'
  rw [hmap, lintegral_smul_measure, smul_eq_mul, abs_of_pos (inv_pos.mpr h2pi),
    ENNReal.ofReal_inv_of_pos h2pi] at hmul
  simp only [MeasurableEquiv.coe_mulLeft₀] at hmul
  simp_rw [himg] at hmul
  have hrhs : ∫⁻ x, (Ioo (x₀ - r') (x₀ + r')).indicator
      (fun y ↦ w (polar (1 - h) (2 * π * y))) x =
      ∫⁻ x in Ioo (x₀ - r') (x₀ + r'), w (polar (1 - h) (2 * π * x)) :=
    lintegral_indicator measurableSet_Ioo _
  rw [hrhs] at hmul
  have hφ : ∫⁻ θ in Ioo (2 * π * x₀ - 2 * π * r') (2 * π * x₀ + 2 * π * r'),
      w (polar (1 - h) θ) = ∫⁻ θ, φ θ := (lintegral_indicator measurableSet_Ioo _).symm
  rw [hφ, ← hmul, ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr h2pi).ne'
    ENNReal.ofReal_ne_top, one_mul]

/-- Any bounded weight supported inside `closedBall 0 (1/2)` is disc Carleson with constant
`2 * π * M`. -/
theorem isDiscCarlesonWith_of_bounded_inner {M : ℝ} (hM : 0 ≤ M) {w : ℂ → ℝ≥0∞}
    (hinner : ∀ z ∈ ball (0 : ℂ) 1, ‖z‖ ≤ 1 / 2 → w z ≤ ENNReal.ofReal M)
    (houter : ∀ z ∈ ball (0 : ℂ) 1, 1 / 2 < ‖z‖ → w z = 0) :
    IsDiscCarlesonWith ⟨2 * π * M, by positivity⟩ ((ball (0 : ℂ) 1).indicator w) := by
  let wDom : ℂ → ℝ≥0∞ := (closedBall (0 : ℂ) (1 / 2)).indicator (fun _ ↦ ENNReal.ofReal M)
  have hwDom_meas : Measurable wDom := measurable_const.indicator measurableSet_closedBall
  have hle : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 →
      (ball (0 : ℂ) 1).indicator w z ≤ wDom z := fun z hz _ ↦ by
    rw [indicator_of_mem hz]
    by_cases h12 : ‖z‖ ≤ 1 / 2
    · dsimp only [wDom]
      rw [indicator_of_mem (mem_closedBall_zero_iff.mpr h12)]; exact hinner z hz h12
    · push Not at h12; rw [houter z hz h12]; exact zero_le
  refine isDiscCarlesonWith_mono hle ?_
  refine isDiscCarlesonWith_of_polar_tent_le (by positivity) hwDom_meas fun θ₀ r hr ↦ ?_
  dsimp only
  set r' : ℝ := min (1 / 2) r
  by_cases hr12 : r ≤ 1 / 2
  · have hzero : ∀ h ∈ Ioo (0 : ℝ) (min r 1),
        ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'), wDom (polar (1 - h) θ) = 0 := by
      intro h hh
      have h12 : 1 / 2 < 1 - h := by linarith [hh.2, min_le_left r 1]
      have hsub : ∀ θ, wDom (polar (1 - h) θ) = 0 := fun θ ↦ by
        refine indicator_of_notMem (fun hm ↦ ?_) _
        rw [mem_closedBall_zero_iff, norm_polar (by linarith)] at hm; linarith
      simp [hsub]
    rw [setLIntegral_congr_fun measurableSet_Ioo hzero, lintegral_zero]
    exact zero_le
  · push Not at hr12
    have hmin1 : min (1 : ℝ) (2 * r) = 1 := min_eq_left (by linarith)
    have hr'_eq : r' = 1 / 2 := min_eq_left hr12.le
    rw [hmin1, mul_one]
    have h1 : ∀ h ∈ Ioo (0 : ℝ) (min r 1),
        ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'), wDom (polar (1 - h) θ) ≤
          ENNReal.ofReal (2 * π * M) := fun h _ ↦ by
      calc ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'), wDom (polar (1 - h) θ)
          ≤ ∫⁻ _ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'), ENNReal.ofReal M :=
            setLIntegral_mono' measurableSet_Ioo fun _ _ ↦ indicator_le_self _ _ _
        _ = ENNReal.ofReal M * volume (Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r')) :=
            setLIntegral_const _ _
        _ = ENNReal.ofReal M * ENNReal.ofReal (2 * π) := by
            rw [Real.volume_Ioo, hr'_eq]; congr 2; ring
        _ = ENNReal.ofReal (2 * π * M) := by
            rw [← ENNReal.ofReal_mul hM, mul_comm]
    calc ∫⁻ h in Ioo (0 : ℝ) (min r 1),
            ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'), wDom (polar (1 - h) θ)
        ≤ ∫⁻ _ in Ioo (0 : ℝ) (min r 1), ENNReal.ofReal (2 * π * M) :=
          setLIntegral_mono' measurableSet_Ioo h1
      _ = ENNReal.ofReal (2 * π * M) * volume (Ioo (0 : ℝ) (min r 1)) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (2 * π * M) * ENNReal.ofReal 1 := by
          rw [Real.volume_Ioo, sub_zero]
          gcongr
          exact min_le_right r 1
      _ = ENNReal.ofReal (2 * π * M) := by simp

/-- Cover any interval `Icc a b` of length `0 < b - a ≤ 2π` by at most 2 dyadic intervals of the
same level `k` whose length satisfies `b - a ≤ L.len < 2 * (b - a)`. -/
lemma exists_two_dyadic_cover {a b : ℝ} (hpos : 0 < b - a) (hle : b - a ≤ 2 * π) :
    ∃ k : ℕ, ∃ m : ℤ,
      b - a ≤ (DyadicInt.mk k m).len ∧ (DyadicInt.mk k m).len < 2 * (b - a) ∧
      Icc a b ⊆ (DyadicInt.mk k m).toSet ∪ (DyadicInt.mk k (m + 1)).toSet := by
  set u : ℝ := 2 * π / (b - a)
  have hu1 : 1 ≤ u := (one_le_div hpos).mpr hle
  set k : ℕ := Nat.log 2 (Nat.floor u)
  have hfl_pos : 1 ≤ Nat.floor u := Nat.le_floor (by norm_cast : ((1 : ℕ) : ℝ) ≤ u)
  have h2k_le : (2 : ℝ) ^ k ≤ u := by
    have h1 : 2 ^ k ≤ Nat.floor u := Nat.pow_log_le_self 2 (by omega)
    exact (by exact_mod_cast h1 : (2 : ℝ) ^ k ≤ (Nat.floor u : ℝ)).trans
      (Nat.floor_le (by linarith))
  have hu_lt : u < (2 : ℝ) ^ (k + 1) := by
    have h1 : Nat.floor u + 1 ≤ 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    exact (Nat.lt_floor_add_one u).trans_le (by exact_mod_cast h1)
  set lenK : ℝ := 2 * π / (2 : ℝ) ^ k
  have hlenK_pos : 0 < lenK := by positivity
  have hlen_ge : b - a ≤ lenK := by
    have h1 : (2 : ℝ) ^ k ≤ 2 * π / (b - a) := h2k_le
    rw [le_div_iff₀ hpos] at h1
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hlen_lt : lenK < 2 * (b - a) := by
    have h1 : 2 * π / (b - a) < (2 : ℝ) ^ (k + 1) := hu_lt
    rw [div_lt_iff₀ hpos, pow_succ] at h1
    rw [div_lt_iff₀ (by positivity)]
    linarith
  set m : ℤ := Int.floor (a / lenK)
  have hm_le : (m : ℝ) * lenK ≤ a := (le_div_iff₀ hlenK_pos).mp (Int.floor_le (a / lenK))
  have ha_lt : a < ((m : ℝ) + 1) * lenK := (div_lt_iff₀ hlenK_pos).mp (Int.lt_floor_add_one _)
  refine ⟨k, m, hlen_ge, hlen_lt, fun x hx ↦ ?_⟩
  by_cases hmid : x < ((m : ℝ) + 1) * lenK
  · refine Or.inl ⟨hm_le.trans hx.1, ?_⟩
    change x < (((m + 1 : ℤ) : ℝ)) * lenK
    push_cast; exact hmid
  · push Not at hmid
    refine Or.inr ⟨?_, ?_⟩
    · change (((m + 1 : ℤ) : ℝ)) * lenK ≤ x
      push_cast; exact hmid
    · have hxb : x < ((m : ℝ) + 2) * lenK := by
        have : x ≤ a + (b - a) := by linarith [hx.2]
        linarith
      have hcast : (((m + 1 + 1 : ℤ) : ℝ)) * lenK = ((m : ℝ) + 2) * lenK := by push_cast; ring
      change x < (((m + 1 + 1 : ℤ) : ℝ)) * lenK
      linarith

/-- Any dyadic interval `I` intersecting `L.toSet` with `L.level ≤ I.level` satisfies
`I.toSet ⊆ L.toSet`. -/
lemma dyadic_subset_of_nonempty_inter {I L : DyadicInt} (hlev : L.level ≤ I.level)
    (hne : (I.toSet ∩ L.toSet).Nonempty) : I.toSet ⊆ L.toSet := by
  rcases DyadicInt.dyadic_subset_or_disjoint hlev with hsub | hdisj
  · exact hsub
  · exfalso; obtain ⟨x, hxI, hxL⟩ := hne
    exact Set.disjoint_left.mp hdisj hxL hxI

/-- Wrap an interval `Ioo (θ₀ - d) (θ₀ + d)` (`0 < d ≤ π`) into `[0, 2π]` via at most 3 integer
shifts `m ∈ {-1, 0, 1}`. -/
lemma exists_shift_mem_Icc_zero_two_pi {θ₀ d θ_s : ℝ}
    (hθs : θ_s ∈ Icc (0 : ℝ) (2 * π)) (hd : 0 < d) (hd_le : d ≤ π)
    (hclose : ∃ k : ℤ, ∃ θ ∈ Ioo (θ₀ - d) (θ₀ + d), θ + (k : ℝ) * (2 * π) = θ_s) :
    let θm := θ₀ - (Int.floor (θ₀ / (2 * π)) : ℝ) * (2 * π)
    ∃ m ∈ ({-1, 0, 1} : Finset ℤ), θ_s ∈ Icc (θm - d + (m : ℝ) * (2 * π))
      (θm + d + (m : ℝ) * (2 * π)) := by
  intro θm
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hθm_lo : 0 ≤ θm := by
    have := (le_div_iff₀ h2pi).mp (Int.floor_le (θ₀ / (2 * π)))
    dsimp only [θm]; linarith
  have hθm_hi : θm < 2 * π := by
    have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ₀ / (2 * π)))
    dsimp only [θm]; linarith
  rcases hclose with ⟨k, θ, hθ, heq⟩
  set q : ℤ := Int.floor (θ₀ / (2 * π))
  set m : ℤ := k + q
  have hdiff : |θ_s - (θm + (m : ℝ) * (2 * π))| < d := by
    have h1 : θ_s - (θm + (m : ℝ) * (2 * π)) = θ - θ₀ := by
      dsimp only [θm, m]; push_cast; linarith
    rw [h1, abs_lt]
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hm_ge : -1 ≤ m := by
    by_contra hlt
    have hm2 : (m : ℝ) ≤ -2 := by exact_mod_cast (by omega : m ≤ -2)
    have h1 := (abs_lt.mp hdiff).2
    nlinarith [Real.pi_pos, hθs.1, hθs.2]
  have hm_le : m ≤ 1 := by
    by_contra hgt
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
    have h1 := (abs_lt.mp hdiff).1
    nlinarith [Real.pi_pos, hθs.1, hθs.2]
  refine ⟨m, ?_, (by linarith [(abs_lt.mp hdiff).1]), (by linarith [(abs_lt.mp hdiff).2])⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Lebesgue measure of `{θ ∈ Ioo a b | ∃ k : ℤ, θ + k * 2π ∈ Icc c d}` is at most
`3 * (d - c)` whenever `b - a ≤ 2π` and `0 ≤ d - c ≤ 2π`. -/
lemma volume_inter_periodic_Icc_le {a b c d : ℝ} (hba : b - a ≤ 2 * π)
    (hcd : c ≤ d) (hcd_le : d - c ≤ 2 * π) :
    volume {θ ∈ Ioo a b | ∃ k : ℤ, θ + (k : ℝ) * (2 * π) ∈ Icc c d} ≤
      ENNReal.ofReal (3 * (d - c)) := by
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  set k₀ : ℤ := Int.floor ((c - a) / (2 * π))
  have hk₀_le : (k₀ : ℝ) * (2 * π) ≤ c - a :=
    (le_div_iff₀ h2pi).mp (Int.floor_le ((c - a) / (2 * π)))
  have hk₀_gt : c - a < ((k₀ : ℝ) + 1) * (2 * π) :=
    (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
  have hsub : {θ ∈ Ioo a b | ∃ k : ℤ, θ + (k : ℝ) * (2 * π) ∈ Icc c d} ⊆
      Icc (c - ((k₀ - 1 : ℤ) : ℝ) * (2 * π)) (d - ((k₀ - 1 : ℤ) : ℝ) * (2 * π)) ∪
      (Icc (c - (k₀ : ℝ) * (2 * π)) (d - (k₀ : ℝ) * (2 * π)) ∪
       Icc (c - ((k₀ + 1 : ℤ) : ℝ) * (2 * π)) (d - ((k₀ + 1 : ℤ) : ℝ) * (2 * π))) := by
    rintro θ ⟨⟨ha, hb⟩, k, hkc, hkd⟩
    have hk_ge : k₀ - 1 ≤ k := by
      by_contra hlt
      have hk2 : (k : ℝ) ≤ (k₀ : ℝ) - 2 := by exact_mod_cast (by omega : k ≤ k₀ - 2)
      nlinarith
    have hk_le : k ≤ k₀ + 1 := by
      by_contra hgt
      have hk2 : (k₀ : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (by omega : k₀ + 2 ≤ k)
      nlinarith
    have hcases : k = k₀ - 1 ∨ k = k₀ ∨ k = k₀ + 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  calc volume {θ ∈ Ioo a b | ∃ k : ℤ, θ + (k : ℝ) * (2 * π) ∈ Icc c d}
      ≤ volume (Icc (c - ((k₀ - 1 : ℤ) : ℝ) * (2 * π)) (d - ((k₀ - 1 : ℤ) : ℝ) * (2 * π))) +
          (volume (Icc (c - (k₀ : ℝ) * (2 * π)) (d - (k₀ : ℝ) * (2 * π))) +
           volume (Icc (c - ((k₀ + 1 : ℤ) : ℝ) * (2 * π)) (d - ((k₀ + 1 : ℤ) : ℝ) * (2 * π)))) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_union_le _ _)))
    _ = ENNReal.ofReal (d - c) + (ENNReal.ofReal (d - c) + ENNReal.ofReal (d - c)) := by
        simp [Real.volume_Icc]
    _ = ENNReal.ofReal (3 * (d - c)) := by
        have hnn : 0 ≤ d - c := sub_nonneg.mpr hcd
        rw [← ENNReal.ofReal_add hnn hnn, ← ENNReal.ofReal_add hnn (by linarith)]
        congr 1; ring

end Complex.WickComplex
