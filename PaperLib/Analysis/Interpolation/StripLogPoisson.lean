module

public import PaperLib.Analysis.Interpolation.StripPoisson

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Strip Log-Poisson and `L^r`-Poisson Inequalities on the Unit Vertical Strip

This module proves the strip log-Poisson subharmonicity inequality (`Complex.strip_log_poisson_le`)
and the vector-valued `L^r`-Poisson inequality (`Complex.norm_le_strip_poisson_rpow_mul_rpow`,
`Complex.enorm_rpow_le_strip_poisson_lintegral`) on the unit vertical strip `0 ≤ Re z ≤ 1` for
arbitrary positive exponents `r > 0` and complex normed spaces `B`.

Unlike classical Banach-valued complex interpolation arguments that rely on duality of the target
space, constructing an explicit Herglotz–Poisson analytic majorant on interior substrips
`η ≤ Re z ≤ 1 - η`, applying Hahn–Banach at the single interior evaluation point `z = θ`, and
combining with Jensen's inequality on the normalized boundary Poisson measures yields a
duality-free `L^r`-Poisson estimate that applies directly to quasi-Banach `L^p` bounds (`0 < p < 1`)
in multilinear interpolation.

## Main declarations

- `Complex.strip_log_poisson_le`: scalar strip log-Poisson inequality for bounded `DiffContOnCl`
  functions on `0 ≤ Re z ≤ 1` with bounded continuous log-majorants on the boundary lines.
- `Complex.norm_le_strip_poisson_rpow_mul_rpow`: vector-valued `L^r`-Poisson inequality (`r > 0`)
  bounding `‖G θ‖` by the geometric mean of normalized boundary `L^r` Poisson integrals.
- `Complex.enorm_rpow_le_strip_poisson_lintegral`: `ℝ≥0∞`-valued `L^r`-Poisson inequality raised to
  an arbitrary positive power `P > 0`.
-/

public noncomputable section

open Complex Complex.HadamardThreeLines Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Complex

/-! ### 1. Strip Log-Poisson and `L^r`-Poisson Inequalities -/

section StripLogPoisson

private def stripHerglotzKernel₀ (z : ℂ) (t : ℝ) : ℂ :=
  (-I) * exp (I * Real.pi * (z - (t : ℂ) * I)) /
    (1 - exp (I * Real.pi * (z - (t : ℂ) * I)))

private def stripHerglotzKernel₁ (z : ℂ) (t : ℝ) : ℂ :=
  stripHerglotzKernel₀ (1 - z) (-t)

private lemma closure_verticalStrip₀₁ : closure (verticalStrip 0 1) = verticalClosedStrip 0 1 := by
  rw [verticalStrip, closure_preimage_re, closure_Ioo zero_ne_one]; rfl

private lemma exp_I_pi_ne_one {z : ℂ} (hz : z.re ∈ Ioo 0 1) : exp (I * Real.pi * z) ≠ 1 :=
  fun h ↦ by
    obtain ⟨k, hk⟩ := exp_eq_one_iff.1 h
    have him : Real.pi * z.re = (k : ℝ) * (2 * Real.pi) := by
      simpa [mul_assoc, Complex.mul_re, Complex.mul_im] using congrArg Complex.im hk
    have h1 : 0 < k := Int.cast_pos.1 (by nlinarith [Real.pi_pos, hz.1] : (0 : ℝ) < k)
    have h2 : k < 1 := by exact_mod_cast (by nlinarith [Real.pi_pos, hz.2] : (k : ℝ) < 1)
    omega

private lemma one_sub_exp_I_pi_ne_zero {z : ℂ} (hz : z.re ∈ Ioo 0 1) (t : ℝ) :
    1 - exp (I * Real.pi * (z - (t : ℂ) * I)) ≠ 0 :=
  sub_ne_zero.2 (Ne.symm (exp_I_pi_ne_one (by simpa using hz)))

private lemma re_stripHerglotzKernel₀ (x y t : ℝ) :
    (stripHerglotzKernel₀ ((x : ℂ) + (y : ℂ) * I) t).re = stripPoissonKernel₀ x (y - t) := by
  set τ : ℝ := y - t
  set w : ℂ := exp (I * Real.pi * ((x : ℂ) + (y : ℂ) * I - (t : ℂ) * I))
  have hw : w = (Real.exp (-(Real.pi * τ)) : ℂ) *
      ((Real.cos (Real.pi * x) : ℂ) + (Real.sin (Real.pi * x) : ℂ) * I) := by
    have harg : I * (Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * I - (t : ℂ) * I) =
        ((-(Real.pi * τ) : ℝ) : ℂ) + ((Real.pi * x : ℝ) : ℂ) * I := by
      simp only [τ, ofReal_neg, ofReal_mul, ofReal_sub]
      linear_combination (Real.pi : ℂ) * ((y : ℂ) - (t : ℂ)) * I_sq
    rw [show w = exp _ from rfl, harg, exp_add, ofReal_exp, exp_mul_I, ofReal_cos, ofReal_sin]
  have hw_re : w.re = Real.exp (-(Real.pi * τ)) * Real.cos (Real.pi * x) := by
    rw [hw]; simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
      ofReal_re, ofReal_im, I_re, I_im]; ring
  have hw_im : w.im = Real.exp (-(Real.pi * τ)) * Real.sin (Real.pi * x) := by
    rw [hw]; simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
      ofReal_re, ofReal_im, I_re, I_im]; ring
  have hnsq : Complex.normSq (1 - w) =
      Real.exp (-(Real.pi * τ)) * (2 * (Real.cosh (Real.pi * τ) - Real.cos (Real.pi * x))) := by
    rw [Complex.normSq_apply, sub_re, sub_im, one_re, one_im, zero_sub, hw_re, hw_im, Real.cosh_eq]
    have hprod : Real.exp (-(Real.pi * τ)) * Real.exp (Real.pi * τ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [sq (Real.exp (-(Real.pi * τ))), hprod, Real.sin_sq_add_cos_sq (Real.pi * x)]
  have hnum : ((-I * w) * starRingEnd ℂ (1 - w)).re = w.im := by
    simp only [Complex.mul_re, Complex.mul_im, neg_re, neg_im, I_re, I_im,
      conj_re, conj_im, sub_re, sub_im, one_re, one_im]; ring
  rw [stripHerglotzKernel₀, div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_re,
    ofReal_re, ofReal_im, mul_zero, sub_zero, hnum, hw_im, hnsq, stripPoissonKernel₀_def]
  have := (Real.exp_pos (-(Real.pi * τ))).ne'; field_simp

private lemma stripPoissonKernel₀_le_of_le_abs {x δ τ : ℝ} (hx : x ∈ Ioo 0 1) (hδ : 0 < δ)
    (hτ : δ ≤ |τ|) :
    stripPoissonKernel₀ x τ ≤
      (Real.sin (Real.pi * x) / (1 - Real.exp (-(Real.pi * δ))) ^ 2) *
        Real.exp (-(Real.pi * |τ|)) := by
  have hsin : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])
  have h1e_pos : 0 < 1 - Real.exp (-(Real.pi * δ)) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos Real.pi_pos hδ)))
  have h1e_le : 1 - Real.exp (-(Real.pi * δ)) ≤ 1 - Real.exp (-(Real.pi * |τ|)) :=
    sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hτ Real.pi_pos.le))) 1
  have hsq : (1 - Real.exp (-(Real.pi * δ))) ^ 2 * Real.exp (Real.pi * |τ|) ≤
      2 * (Real.cosh (Real.pi * τ) - Real.cos (Real.pi * x)) := by
    have hprod : Real.exp (Real.pi * |τ|) * Real.exp (-(Real.pi * |τ|)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hcosh : 2 * Real.cosh (Real.pi * τ) =
        Real.exp (Real.pi * |τ|) + Real.exp (-(Real.pi * |τ|)) := by
      rcases le_total 0 τ with h | h
      · rw [abs_of_nonneg h, Real.cosh_eq]; ring
      · rw [abs_of_nonpos h, mul_neg, neg_neg, Real.cosh_eq]; ring
    have h2 : (1 - Real.exp (-(Real.pi * |τ|))) ^ 2 * Real.exp (Real.pi * |τ|) =
        Real.exp (Real.pi * |τ|) - 2 + Real.exp (-(Real.pi * |τ|)) := by
      have hsq' : (1 - Real.exp (-(Real.pi * |τ|))) ^ 2 =
          1 - 2 * Real.exp (-(Real.pi * |τ|)) + Real.exp (-(Real.pi * |τ|)) ^ 2 := by ring
      rw [hsq']; nlinarith [hprod, sq (Real.exp (-(Real.pi * |τ|)))]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1e_pos.le h1e_le 2)
      (Real.exp_pos (Real.pi * |τ|)).le, h2, hcosh, Real.cos_le_one (Real.pi * x)]
  rw [stripPoissonKernel₀_def]
  exact (div_le_div_of_nonneg_left hsin.le (by positivity) hsq).trans_eq
    (by rw [div_mul_eq_div_div, div_eq_mul_inv, ← Real.exp_neg (Real.pi * |τ|)])

private lemma integrable_exp_neg_pi_abs_local :
    Integrable (fun τ : ℝ ↦ Real.exp (-(Real.pi * |τ|))) := by
  have hi : IntegrableOn (fun τ : ℝ ↦ Real.exp (-(Real.pi * |τ|))) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos Real.pi_pos) 0).congr_fun
      (fun τ hτ ↦ by dsimp only; rw [abs_of_pos hτ, neg_mul]) measurableSet_Ioi
  have hd : IntegrableOn (fun τ : ℝ ↦ Real.exp (-(Real.pi * |τ|))) (Iic 0) :=
    (integrableOn_exp_mul_Iic Real.pi_pos 0).congr_fun
      (fun τ hτ ↦ by dsimp only; rw [abs_of_nonpos hτ, mul_neg, neg_neg]) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ici]; exact hd.union hi

private lemma integrable_mul_stripPoisson₀ {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ}
    (hB : ∀ t, |f t| ≤ B) {x : ℝ} (hx : x ∈ Ioo 0 1) (y : ℝ) :
    Integrable (fun t : ℝ ↦ f t * stripPoissonKernel₀ x (y - t)) := by
  refine (((integrable_stripPoissonKernel₀ hx).comp_sub_left y).const_mul B).mono'
    ((hf.mul ((continuous_stripPoissonKernel₀ hx).comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stripPoissonKernel₀_pos hx _)]
  exact mul_le_mul_of_nonneg_right (hB t) (stripPoissonKernel₀_pos hx _).le

private lemma integrable_mul_stripPoisson₁ {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ}
    (hB : ∀ t, |f t| ≤ B) {x : ℝ} (hx : x ∈ Ioo 0 1) (y : ℝ) :
    Integrable (fun t : ℝ ↦ f t * stripPoissonKernel₁ x (y - t)) := by
  simpa only [stripPoissonKernel₁_eq_stripPoissonKernel₀_one_sub] using
    integrable_mul_stripPoisson₀ hf hB ⟨sub_pos.2 hx.2, sub_lt_self 1 hx.1⟩ y

private lemma not_mem_Icc_neg_imp_lt_abs {R t : ℝ} (hR : 0 ≤ R) (ht : t ∉ Icc (-R) R) :
    R < |t| := by
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with h1 | h2
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

private lemma differentiableOn_herglotzIntegral₀ {h : ℝ → ℝ} (hh_cont : Continuous h)
    {R : ℝ} (hR : 0 ≤ R) (hh_supp : ∀ t, R < |t| → h t = 0) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ ∫ t : ℝ, (h t : ℂ) * stripHerglotzKernel₀ z t) (verticalStrip 0 1) := by
  intro z₀ hz₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.preimage continuous_re) z₀ hz₀
  let r₂ := r / 2
  have hcb_sub : Metric.closedBall z₀ r₂ ⊆ verticalStrip 0 1 :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  let derivK : ℂ × ℝ → ℂ := fun p ↦
    let e := exp (I * Real.pi * (p.1 - (p.2 : ℂ) * I))
    (h p.2 : ℂ) * (Real.pi * e / (1 - e) ^ 2)
  have hderivK_cont : ContinuousOn derivK (Metric.closedBall z₀ r₂ ×ˢ Icc (-R) R) := by
    have he : ContinuousOn (fun p : ℂ × ℝ ↦ exp (I * Real.pi * (p.1 - (p.2 : ℂ) * I)))
        (Metric.closedBall z₀ r₂ ×ˢ Icc (-R) R) := by fun_prop
    exact (((Complex.continuous_ofReal.comp hh_cont).comp continuous_snd).continuousOn).mul
      ((continuousOn_const.mul he).div ((continuousOn_const.sub he).pow 2) fun p hp ↦
        pow_ne_zero 2 (one_sub_exp_I_pi_ne_zero (hcb_sub hp.1) p.2))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z₀ r₂).prod
    (isCompact_Icc (a := -R) (b := R))).exists_bound_of_continuousOn hderivK_cont
  have hdiff_pt (t : ℝ) (z : ℂ) (hz : z ∈ Metric.ball z₀ r₂) :
      HasDerivAt (fun w : ℂ ↦ (h t : ℂ) * stripHerglotzKernel₀ w t) (derivK (z, t)) z := by
    have hne := one_sub_exp_I_pi_ne_zero (hcb_sub (Metric.ball_subset_closedBall hz)) t
    have he_d : HasDerivAt (fun w : ℂ ↦ exp (I * Real.pi * (w - (t : ℂ) * I)))
        (exp (I * Real.pi * (z - (t : ℂ) * I)) * (I * Real.pi)) z := by
      have h1 : HasDerivAt (fun w : ℂ ↦ I * Real.pi * (w - (t : ℂ) * I)) (I * Real.pi) z := by
        simpa using ((hasDerivAt_id z).sub_const ((t : ℂ) * I)).const_mul (I * (Real.pi : ℂ))
      exact (Complex.hasDerivAt_exp _).comp z h1
    refine (((he_d.const_mul (-I)).div (he_d.const_sub 1) hne).const_mul (h t : ℂ)).congr_deriv ?_
    dsimp only [derivK]
    set e := exp (I * Real.pi * (z - (t : ℂ) * I))
    have : (-I * (e * (I * ↑π)) * (1 - e) - -I * e * -(e * (I * ↑π))) = ↑π * e := by
      linear_combination (-(↑π * e)) * I_sq
    rw [this]
  have hcont_z (z : ℂ) (hz : z ∈ verticalStrip 0 1) :
      Continuous fun t : ℝ ↦ (h t : ℂ) * stripHerglotzKernel₀ z t := by
    have he : Continuous fun t : ℝ ↦ exp (I * Real.pi * (z - (t : ℂ) * I)) := by fun_prop
    exact (Complex.continuous_ofReal.comp hh_cont).mul
      ((continuous_const.mul he).div (continuous_const.sub he) (one_sub_exp_I_pi_ne_zero hz))
  have hint_z₀ : Integrable (fun t : ℝ ↦ (h t : ℂ) * stripHerglotzKernel₀ z₀ t) volume :=
    (hcont_z z₀ hz₀).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun t ht ↦
        by_contra fun hnot ↦ ht (by simp [hh_supp t (not_mem_Icc_neg_imp_lt_abs hR hnot)]))
  have hF'_meas : AEStronglyMeasurable (fun t : ℝ ↦ derivK (z₀, t)) volume := by
    have he : Continuous fun t : ℝ ↦ exp (I * Real.pi * (z₀ - (t : ℂ) * I)) := by fun_prop
    exact ((Complex.continuous_ofReal.comp hh_cont).mul ((continuous_const.mul he).div
      ((continuous_const.sub he).pow 2) fun t ↦
        pow_ne_zero 2 (one_sub_exp_I_pi_ne_zero hz₀ t))).aestronglyMeasurable
  have hbd_int : Integrable (fun t : ℝ ↦ (Icc (-R) R).indicator (fun _ ↦ max C 0) t) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := (Icc (-R) R).indicator (fun _ ↦ max C 0)) (Metric.ball_mem_nhds z₀ (half_pos hr_pos))
    (Eventually.mono (Metric.ball_mem_nhds z₀ (half_pos hr_pos)) fun z hz ↦
      (hcont_z z (hcb_sub (Metric.ball_subset_closedBall hz))).aestronglyMeasurable)
    hint_z₀ hF'_meas (Eventually.of_forall fun t z hz ↦ by
      by_cases ht : t ∈ Icc (-R) R
      · rw [indicator_of_mem ht]
        exact (hC (z, t) ⟨Metric.ball_subset_closedBall hz, ht⟩).trans (le_max_left _ _)
      · rw [indicator_of_notMem ht]
        simp [derivK, hh_supp t (not_mem_Icc_neg_imp_lt_abs hR ht)])
    hbd_int (Eventually.of_forall fun t z hz ↦ hdiff_pt t z hz)).2
  exact hd.differentiableAt.differentiableWithinAt

private lemma differentiableOn_herglotzIntegral₁ {h : ℝ → ℝ} (hh_cont : Continuous h)
    {R : ℝ} (hR : 0 ≤ R) (hh_supp : ∀ t, R < |t| → h t = 0) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ ∫ t : ℝ, (h t : ℂ) * stripHerglotzKernel₁ z t) (verticalStrip 0 1) := by
  have h1m : MapsTo (fun z : ℂ ↦ 1 - z) (verticalStrip 0 1) (verticalStrip 0 1) := fun z hz ↦
    ⟨by simp; linarith [hz.2], by simp; linarith [hz.1]⟩
  refine ((differentiableOn_herglotzIntegral₀ (h := fun t ↦ h (-t))
    (hh_cont.comp continuous_neg) hR (fun t ht ↦ hh_supp (-t) (by simpa using ht))).comp
    ((differentiableOn_const 1).sub differentiableOn_id) h1m).congr fun z _ ↦ ?_
  dsimp only [Function.comp_apply, stripHerglotzKernel₁]
  simpa using (MeasureTheory.integral_neg_eq_self (fun t : ℝ ↦ (h t : ℂ) *
    stripHerglotzKernel₀ (1 - z) (-t)) volume).symm

private lemma re_herglotzIntegral₀ {h : ℝ → ℝ} (hh_cont : Continuous h)
    {R : ℝ} (hR : 0 ≤ R) (hh_supp : ∀ t, R < |t| → h t = 0) {x : ℝ} (hx : x ∈ Ioo 0 1) (y : ℝ) :
    (∫ t : ℝ, (h t : ℂ) * stripHerglotzKernel₀ ((x : ℂ) + (y : ℂ) * I) t).re =
      ∫ t : ℝ, h t * stripPoissonKernel₀ x (y - t) := by
  have hint : Integrable (fun t : ℝ ↦ (h t : ℂ) * stripHerglotzKernel₀ ((x : ℂ) + (y : ℂ) * I) t)
      volume := by
    have hz : ((x : ℂ) + (y : ℂ) * I) ∈ verticalStrip 0 1 := by simpa using hx
    have he : Continuous fun t : ℝ ↦ exp (I * Real.pi * ((x : ℂ) + (y : ℂ) * I - (t : ℂ) * I)) := by
      fun_prop
    exact ((Complex.continuous_ofReal.comp hh_cont).mul ((continuous_const.mul he).div
      (continuous_const.sub he) (one_sub_exp_I_pi_ne_zero hz))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun t ht ↦
        by_contra fun hnot ↦ ht (by simp [hh_supp t (not_mem_Icc_neg_imp_lt_abs hR hnot)]))
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [Complex.reCLM_apply, Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    re_stripHerglotzKernel₀ x y t]

private lemma re_herglotzIntegral₁ {h : ℝ → ℝ} (hh_cont : Continuous h)
    {R : ℝ} (hR : 0 ≤ R) (hh_supp : ∀ t, R < |t| → h t = 0) {x : ℝ} (hx : x ∈ Ioo 0 1) (y : ℝ) :
    (∫ t : ℝ, (h t : ℂ) * stripHerglotzKernel₁ ((x : ℂ) + (y : ℂ) * I) t).re =
      ∫ t : ℝ, h t * stripPoissonKernel₁ x (y - t) := by
  have h1m : (1 : ℂ) - ((x : ℂ) + (y : ℂ) * I) = ((1 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I := by
    push_cast; ring
  have hrew : (∫ t : ℝ, (h t : ℂ) * stripHerglotzKernel₁ ((x : ℂ) + (y : ℂ) * I) t) =
      ∫ t : ℝ, (h (-t) : ℂ) * stripHerglotzKernel₀ (((1 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) t := by
    simp_rw [stripHerglotzKernel₁, h1m]
    simpa using (MeasureTheory.integral_neg_eq_self (fun t : ℝ ↦ (h t : ℂ) *
      stripHerglotzKernel₀ (((1 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) (-t)) volume).symm
  rw [hrew, re_herglotzIntegral₀ (h := fun t ↦ h (-t)) (hh_cont.comp continuous_neg) hR
    (fun t ht ↦ hh_supp (-t) (by simpa using ht)) ⟨sub_pos.2 hx.2, sub_lt_self 1 hx.1⟩ (-y),
    ← MeasureTheory.integral_neg_eq_self (fun t : ℝ ↦ h t * stripPoissonKernel₁ x (y - t)) volume]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [stripPoissonKernel₁_eq_stripPoissonKernel₀_one_sub, ← stripPoissonKernel₀_neg]; congr 2; ring

private lemma strip_poisson_uniform_left_limit {h₀ h₁ : ℝ → ℝ}
    (hh₀_cont : Continuous h₀) (hh₁_cont : Continuous h₁)
    {B : ℝ} (hB : 0 ≤ B) (hh₀_bd : ∀ t, |h₀ t| ≤ B) (hh₁_bd : ∀ t, |h₁ t| ≤ B)
    {M R : ℝ} (hh₀_const : ∀ t, R < |t| → h₀ t = M) :
    ∀ ε > 0, ∃ η₀ ∈ Ioo (0 : ℝ) (1 / 2), ∀ η ∈ Ioo 0 η₀, ∀ y : ℝ,
      |((∫ t : ℝ, h₀ t * stripPoissonKernel₀ η (y - t)) +
        (∫ t : ℝ, h₁ t * stripPoissonKernel₁ η (y - t))) - h₀ y| ≤ ε := by
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := (Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := -(R + 3)) (b := R + 3)).uniformContinuousOn_of_continuous
      hh₀_cont.continuousOn)) (ε / 3) (by positivity)
  let δ : ℝ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀_pos one_pos
  have h1e_pos : 0 < 1 - Real.exp (-(Real.pi * δ)) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos Real.pi_pos hδ_pos)))
  let Ctail : ℝ := (2 * B + 1) * ((∫ τ : ℝ, Real.exp (-(Real.pi * |τ|))) /
    (1 - Real.exp (-(Real.pi * δ))) ^ 2)
  have hI_nn : 0 ≤ ∫ τ : ℝ, Real.exp (-(Real.pi * |τ|)) :=
    integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hCtail_nn : 0 ≤ Ctail := by positivity
  let η₀ : ℝ := min (1 / 4) (min (ε / (3 * (2 * B + 1))) (ε / (3 * Real.pi * (Ctail + 1))))
  refine ⟨η₀, ⟨by positivity, (min_le_left _ _).trans_lt (by norm_num)⟩, fun η hη y ↦ ?_⟩
  have hη01 : η ∈ Ioo 0 1 := ⟨hη.1, hη.2.trans ((min_le_left _ _).trans_lt (by norm_num))⟩
  have hmass₀ : ∫ t : ℝ, stripPoissonKernel₀ η (y - t) = 1 - η := by
    simpa [MeasureTheory.integral_sub_left_eq_self] using integral_stripPoissonKernel₀ hη01
  have hmass₁ : ∫ t : ℝ, stripPoissonKernel₁ η (y - t) = η := by
    simpa [MeasureTheory.integral_sub_left_eq_self] using integral_stripPoissonKernel₁ hη01
  have hsplit : ((∫ t : ℝ, h₀ t * stripPoissonKernel₀ η (y - t)) +
      (∫ t : ℝ, h₁ t * stripPoissonKernel₁ η (y - t))) - h₀ y =
      (∫ t : ℝ, (h₀ t - h₀ y) * stripPoissonKernel₀ η (y - t)) +
      (∫ t : ℝ, (h₁ t - h₀ y) * stripPoissonKernel₁ η (y - t)) := by
    have h1 : ∫ t : ℝ, (h₀ t - h₀ y) * stripPoissonKernel₀ η (y - t) =
        (∫ t : ℝ, h₀ t * stripPoissonKernel₀ η (y - t)) - h₀ y * (1 - η) := by
      simp_rw [sub_mul]
      rw [integral_sub (integrable_mul_stripPoisson₀ hh₀_cont hh₀_bd hη01 y)
        (((integrable_stripPoissonKernel₀ hη01).comp_sub_left y).const_mul _),
        integral_const_mul, hmass₀]
    have h2 : ∫ t : ℝ, (h₁ t - h₀ y) * stripPoissonKernel₁ η (y - t) =
        (∫ t : ℝ, h₁ t * stripPoissonKernel₁ η (y - t)) - h₀ y * η := by
      simp_rw [sub_mul]
      rw [integral_sub (integrable_mul_stripPoisson₁ hh₁_cont hh₁_bd hη01 y)
        (((integrable_stripPoissonKernel₁ hη01).comp_sub_left y).const_mul _),
        integral_const_mul, hmass₁]
    rw [h1, h2]; ring
  rw [hsplit]
  have hterm₁ : |∫ t : ℝ, (h₁ t - h₀ y) * stripPoissonKernel₁ η (y - t)| ≤ ε / 3 := by
    have h1 : |∫ t : ℝ, (h₁ t - h₀ y) * stripPoissonKernel₁ η (y - t)| ≤
        ∫ t : ℝ, |(h₁ t - h₀ y) * stripPoissonKernel₁ η (y - t)| := by
      simpa only [Real.norm_eq_abs] using
        MeasureTheory.norm_integral_le_integral_norm
          (fun t : ℝ ↦ (h₁ t - h₀ y) * stripPoissonKernel₁ η (y - t))
    have h2 : (∫ t : ℝ, |(h₁ t - h₀ y) * stripPoissonKernel₁ η (y - t)|) ≤ (2 * B + 1) * η := by
      conv_rhs => rw [← hmass₁, ← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (((integrable_stripPoissonKernel₁ hη01).comp_sub_left y).const_mul _)
        (Eventually.of_forall fun t ↦ ?_)
      dsimp only; rw [abs_mul, abs_of_pos (stripPoissonKernel₁_pos hη01 _)]
      exact mul_le_mul_of_nonneg_right (by linarith [abs_sub (h₁ t) (h₀ y), hh₁_bd t, hh₀_bd y])
        (stripPoissonKernel₁_pos hη01 _).le
    have h3 : (2 * B + 1) * η ≤ ε / 3 := by
      have hpos : 0 < 2 * B + 1 := by positivity
      calc (2 * B + 1) * η ≤ (2 * B + 1) * (ε / (3 * (2 * B + 1))) :=
            mul_le_mul_of_nonneg_left (hη.2.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
              hpos.le
        _ = ε / 3 := by field_simp
    exact h1.trans (h2.trans h3)
  have hterm₀ : |∫ t : ℝ, (h₀ t - h₀ y) * stripPoissonKernel₀ η (y - t)| ≤ 2 * ε / 3 := by
    have h1 : |∫ t : ℝ, (h₀ t - h₀ y) * stripPoissonKernel₀ η (y - t)| ≤
        ∫ t : ℝ, |(h₀ t - h₀ y) * stripPoissonKernel₀ η (y - t)| := by
      simpa only [Real.norm_eq_abs] using
        MeasureTheory.norm_integral_le_integral_norm
          (fun t : ℝ ↦ (h₀ t - h₀ y) * stripPoissonKernel₀ η (y - t))
    let gdom : ℝ → ℝ := fun t ↦ (ε / 3) * stripPoissonKernel₀ η (y - t) +
      ((2 * B + 1) * (Real.sin (Real.pi * η) / (1 - Real.exp (-(Real.pi * δ))) ^ 2)) *
        Real.exp (-(Real.pi * |y - t|))
    have hle : (∫ t : ℝ, |(h₀ t - h₀ y) * stripPoissonKernel₀ η (y - t)|) ≤ ∫ t : ℝ, gdom t := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
        ((((integrable_stripPoissonKernel₀ hη01).comp_sub_left y).const_mul _).add
          ((integrable_exp_neg_pi_abs_local.comp_sub_left y).const_mul _))
        (Eventually.of_forall fun t ↦ ?_)
      dsimp only [gdom]; rw [abs_mul, abs_of_pos (stripPoissonKernel₀_pos hη01 _)]
      by_cases hlt : |y - t| < δ
      · have hdiff : |h₀ t - h₀ y| ≤ ε / 3 := by
          by_cases hyR : |y| ≤ R + 2
          · have h1' := abs_le.1 (hlt.le.trans (min_le_right δ₀ 1))
            have h2' := abs_le.1 hyR
            have ht_mem : t ∈ Icc (-(R + 3)) (R + 3) := ⟨by linarith, by linarith⟩
            have hy_mem : y ∈ Icc (-(R + 3)) (R + 3) := ⟨by linarith, by linarith⟩
            have hdist : dist t y < δ₀ := by
              rw [Real.dist_eq, abs_sub_comm]; exact hlt.trans_le (min_le_left _ _)
            exact (by simpa [Real.dist_eq] using hδ₀ t ht_mem y hy_mem hdist :
              |h₀ t - h₀ y| < ε / 3).le
          · push Not at hyR
            rw [hh₀_const t (by linarith [abs_sub_abs_le_abs_sub y t, hlt, min_le_right δ₀ 1]),
              hh₀_const y (by linarith), sub_self, abs_zero]; positivity
        have hsin := (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hη01.1)
          (by nlinarith [Real.pi_pos, hη01.2])).le
        exact (mul_le_mul_of_nonneg_right hdiff (stripPoissonKernel₀_pos hη01 _).le).trans
          (le_add_of_nonneg_right (by positivity))
      · push Not at hlt
        have hdiff : |h₀ t - h₀ y| ≤ 2 * B + 1 := by
          linarith [abs_sub (h₀ t) (h₀ y), hh₀_bd t, hh₀_bd y]
        exact ((mul_le_mul hdiff (stripPoissonKernel₀_le_of_le_abs hη01 hδ_pos hlt)
          (stripPoissonKernel₀_pos hη01 _).le (by positivity)).trans_eq (by ring)).trans
          (le_add_of_nonneg_left (mul_nonneg (by positivity) (stripPoissonKernel₀_pos hη01 _).le))
    have hint_gdom : ∫ t : ℝ, gdom t = (ε / 3) * (1 - η) + Real.sin (Real.pi * η) * Ctail := by
      dsimp only [gdom]
      rw [integral_add (((integrable_stripPoissonKernel₀ hη01).comp_sub_left y).const_mul _)
            ((integrable_exp_neg_pi_abs_local.comp_sub_left y).const_mul _),
        integral_const_mul, integral_const_mul, hmass₀,
        MeasureTheory.integral_sub_left_eq_self (fun τ : ℝ ↦ Real.exp (-(Real.pi * |τ|))) volume y]
      dsimp only [Ctail]; ring
    have htail_le : Real.sin (Real.pi * η) * Ctail ≤ ε / 3 := by
      have hC1 : 0 < Ctail + 1 := by positivity
      calc Real.sin (Real.pi * η) * Ctail ≤ (Real.pi * η) * (Ctail + 1) :=
            mul_le_mul (Real.sin_le (mul_pos Real.pi_pos hη01.1).le) (by linarith) hCtail_nn
              (mul_pos Real.pi_pos hη01.1).le
        _ ≤ (Real.pi * (ε / (3 * Real.pi * (Ctail + 1)))) * (Ctail + 1) := by
            have := hη.2.le.trans ((min_le_right _ _).trans (min_le_right _ _)); gcongr
        _ = ε / 3 := by have := Real.pi_ne_zero; field_simp
    exact h1.trans (hle.trans (by rw [hint_gdom]; nlinarith [hη01.1]))
  exact (abs_add_le _ _).trans (by linarith)

private lemma strip_bdy_majorant_step {g : ℂ → ℂ} {h : ℝ → ℝ} {M R B δ γ η₃ η a y : ℝ}
    (ha : a = 0 ∨ a = 1) (hM : ∀ z ∈ verticalClosedStrip 0 1, ‖g z‖ ≤ Real.exp M)
    (hh_const : ∀ t, R < |t| → h t = M) (hh_bd : ∀ t, |h t| ≤ B) (hδ : 0 < δ)
    (hγ : γ = Real.exp (-B) * (Real.exp (δ / 2) - 1)) (hη : 0 < η ∧ η < 1 / 2 ∧ η < η₃)
    (huc : ∀ z₁ ∈ verticalClosedStrip 0 1 ∩ Complex.im ⁻¹' Icc (-(R + 1)) (R + 1),
      ∀ z₂ ∈ verticalClosedStrip 0 1 ∩ Complex.im ⁻¹' Icc (-(R + 1)) (R + 1),
        dist z₁ z₂ < η₃ → dist (g z₁) (g z₂) < γ)
    (hb : ‖g ((a : ℂ) + (y : ℂ) * I)‖ ≤ Real.exp (h y)) :
    ‖g (((if a = 0 then η else 1 - η : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ Real.exp (h y + δ / 2) := by
  set x : ℝ := if a = 0 then η else 1 - η
  have hx01 : x ∈ Icc 0 1 := by rcases ha with rfl | rfl <;> simp [x] <;> constructor <;> linarith
  by_cases hy : |y| ≤ R + 1
  · have hm1 : ((x : ℂ) + (y : ℂ) * I) ∈
        verticalClosedStrip 0 1 ∩ Complex.im ⁻¹' Icc (-(R + 1)) (R + 1) :=
      ⟨⟨by simpa using hx01.1, by simpa using hx01.2⟩, by simpa using abs_le.1 hy⟩
    have hm2 : ((a : ℂ) + (y : ℂ) * I) ∈
        verticalClosedStrip 0 1 ∩ Complex.im ⁻¹' Icc (-(R + 1)) (R + 1) :=
      ⟨by rcases ha with rfl | rfl <;>
          simp [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff],
        by simpa using abs_le.1 hy⟩
    have hdist : dist ((x : ℂ) + (y : ℂ) * I) ((a : ℂ) + (y : ℂ) * I) < η₃ := by
      rw [dist_eq_norm]
      rcases ha with rfl | rfl
      · simpa [x, Complex.norm_real, Real.norm_of_nonneg hη.1.le] using hη.2.2
      · rw [show ((x : ℂ) + (y : ℂ) * I) - (((1 : ℝ) : ℂ) + (y : ℂ) * I) = ((-η : ℝ) : ℂ) by
          simp only [x, one_ne_zero, ↓reduceIte]; push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hη.1]
        exact hη.2.2
    have hgn := huc _ hm1 _ hm2 hdist
    rw [dist_eq_norm] at hgn
    have hle1 : ‖g ((x : ℂ) + (y : ℂ) * I)‖ ≤ ‖g ((a : ℂ) + (y : ℂ) * I)‖ + γ := by
      linarith [norm_sub_norm_le (g ((x : ℂ) + (y : ℂ) * I)) (g ((a : ℂ) + (y : ℂ) * I))]
    have h1 : Real.exp (h y) + γ ≤ Real.exp (h y) * Real.exp (δ / 2) := by
      rw [hγ]; nlinarith [Real.exp_le_exp.2 (neg_le_of_abs_le (hh_bd y)),
        sub_pos.2 (Real.one_lt_exp_iff.2 (half_pos hδ))]
    exact hle1.trans ((by gcongr : ‖g ((a : ℂ) + (y : ℂ) * I)‖ + γ ≤ Real.exp (h y) + γ).trans
      (h1.trans_eq (Real.exp_add _ _).symm))
  · push Not at hy
    rw [hh_const y (by linarith)]
    exact (hM _ ⟨by simpa using hx01.1, by simpa using hx01.2⟩).trans
      (Real.exp_le_exp.2 (by linarith))

private lemma strip_log_poisson_le_of_substrip {g U : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (verticalStrip 0 1)) (hU_diff : DifferentiableOn ℂ U (verticalStrip 0 1))
    {h₀ h₁ : ℝ → ℝ} (hh₀_cont : Continuous h₀) (hh₁_cont : Continuous h₁)
    {M R B : ℝ} (hB_nn : 0 ≤ B) (hM : ∀ z ∈ verticalClosedStrip 0 1, ‖g z‖ ≤ Real.exp M)
    (hh₀_const : ∀ t, R < |t| → h₀ t = M) (hh₁_const : ∀ t, R < |t| → h₁ t = M)
    (hh₀_bd : ∀ t, |h₀ t| ≤ B) (hh₁_bd : ∀ t, |h₁ t| ≤ B)
    (hb₀ : ∀ t : ℝ, ‖g ((t : ℂ) * I)‖ ≤ Real.exp (h₀ t))
    (hb₁ : ∀ t : ℝ, ‖g (1 + (t : ℂ) * I)‖ ≤ Real.exp (h₁ t))
    (hU_re : ∀ {x : ℝ}, x ∈ Ioo 0 1 → ∀ y : ℝ, (U ((x : ℂ) + (y : ℂ) * I)).re =
      (∫ t : ℝ, h₀ t * stripPoissonKernel₀ x (y - t)) +
      (∫ t : ℝ, h₁ t * stripPoissonKernel₁ x (y - t)))
    (hU_re_ge : ∀ {z : ℂ}, z ∈ verticalStrip 0 1 → -B ≤ (U z).re)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    ‖g (θ : ℂ) * exp (-U (θ : ℂ))‖ ≤ 1 := by
  let Φ : ℂ → ℂ := fun z ↦ g z * exp (-U z)
  have hΦ_diff : DifferentiableOn ℂ Φ (verticalStrip 0 1) :=
    hg.differentiableOn.mul (differentiable_exp.comp_differentiableOn hU_diff.neg)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := Real.log (1 + ε / 2)
  have hδ_pos : 0 < δ := Real.log_pos (by linarith)
  obtain ⟨η₁, hη₁_mem, hη₁⟩ := strip_poisson_uniform_left_limit hh₀_cont hh₁_cont hB_nn
    hh₀_bd hh₁_bd hh₀_const (δ / 2) (half_pos hδ_pos)
  obtain ⟨η₂, hη₂_mem, hη₂⟩ := strip_poisson_uniform_left_limit (hh₁_cont.comp continuous_neg)
    (hh₀_cont.comp continuous_neg) hB_nn (fun t ↦ hh₁_bd (-t)) (fun t ↦ hh₀_bd (-t))
    (fun t ht ↦ hh₁_const (-t) (by simpa using ht)) (δ / 2) (half_pos hδ_pos)
  let Kbox : Set ℂ := verticalClosedStrip 0 1 ∩ Complex.im ⁻¹' Icc (-(R + 1)) (R + 1)
  have hKbox_cpt : IsCompact Kbox := by
    have heq : Kbox = Complex.equivRealProdCLM.symm '' (Icc 0 1 ×ˢ Icc (-(R + 1)) (R + 1)) := by
      ext z; constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        exact ⟨(z.re, z.im), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, Complex.ext (by simp) (by simp)⟩
      · rintro ⟨⟨a, b⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
        exact ⟨⟨by simpa using h1, by simpa using h2⟩, ⟨by simpa using h3, by simpa using h4⟩⟩
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  let γ : ℝ := Real.exp (-B) * (Real.exp (δ / 2) - 1)
  obtain ⟨η₃, hη₃_pos, hη₃⟩ := (Metric.uniformContinuousOn_iff.1
    (hKbox_cpt.uniformContinuousOn_of_continuous ((closure_verticalStrip₀₁ ▸ hg.continuousOn).mono
      inter_subset_left))) γ (mul_pos (Real.exp_pos _)
        (sub_pos.2 (Real.one_lt_exp_iff.2 (half_pos hδ_pos))))
  let η : ℝ := min (min η₁ η₂) (min (min η₃ (min θ (1 - θ))) (1 / 4)) / 2
  have hη_pos : 0 < η := by
    have := sub_pos.2 hθ.2; have := hθ.1; have := hη₁_mem.1; have := hη₂_mem.1; positivity
  have h2η_pos : 0 < min (min η₁ η₂) (min (min η₃ (min θ (1 - θ))) (1 / 4)) := by
    have := sub_pos.2 hθ.2; have := hθ.1; have := hη₁_mem.1; have := hη₂_mem.1; positivity
  have hη_lt1 : η < η₁ :=
    (half_lt_self h2η_pos).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hη_lt2 : η < η₂ :=
    (half_lt_self h2η_pos).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hη_lt3 : η < η₃ := (half_lt_self h2η_pos).trans_le
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hη_ltθ : η < θ := (half_lt_self h2η_pos).trans_le ((min_le_right _ _).trans
    ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hη_lt1θ : η < 1 - θ := (half_lt_self h2η_pos).trans_le ((min_le_right _ _).trans
    ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hη_lt_half : η < 1 / 2 := (half_lt_self h2η_pos).trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num)))
  have hscale_pos : 0 < 1 - 2 * η := by linarith
  let Ψ : ℂ → ℂ := fun z ↦ Φ ((η : ℂ) + ((1 - 2 * η : ℝ) : ℂ) * z)
  have hmap_cl : MapsTo (fun z : ℂ ↦ (η : ℂ) + ((1 - 2 * η : ℝ) : ℂ) * z)
      (verticalClosedStrip 0 1) (verticalStrip 0 1) := fun z hz ↦ by
    simp only [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff, add_re, ofReal_re,
      mul_re, ofReal_im, zero_mul, sub_zero]
    exact ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
  have hΨ_dc : DiffContOnCl ℂ Ψ (verticalStrip 0 1) := by
    have hd := hΦ_diff.comp ((differentiableOn_const _).add
      ((differentiableOn_const _).mul differentiableOn_id)) hmap_cl
    exact ⟨hd.mono fun z hz ↦ ⟨hz.1.le, hz.2.le⟩, closure_verticalStrip₀₁.symm ▸ hd.continuousOn⟩
  have hΨ_bdd : BddAbove ((norm ∘ Ψ) '' verticalClosedStrip 0 1) :=
    ⟨Real.exp M * Real.exp B, by
      rintro _ ⟨z, hz, rfl⟩; have hw := hmap_cl hz
      dsimp only [Function.comp_apply, Ψ, Φ]; rw [norm_mul, Complex.norm_exp, neg_re]
      exact mul_le_mul (hM _ ⟨hw.1.le, hw.2.le⟩) (Real.exp_le_exp.2 (by linarith [hU_re_ge hw]))
        (Real.exp_pos _).le (Real.exp_pos _).le⟩
  have hbd_left (z : ℂ) (hz : z ∈ Complex.re ⁻¹' {0}) : ‖Ψ z‖ ≤ 1 + ε / 2 := by
    set y : ℝ := (1 - 2 * η) * z.im
    have hw : (η : ℂ) + ((1 - 2 * η : ℝ) : ℂ) * z = (η : ℂ) + (y : ℂ) * I :=
      Complex.ext (by simp [show z.re = 0 from hz]) (by simp [y])
    dsimp only [Ψ, Φ]; rw [hw, norm_mul, Complex.norm_exp, neg_re, hU_re ⟨hη_pos, by linarith⟩ y]
    have hU_lb : h₀ y - δ / 2 ≤ (∫ t : ℝ, h₀ t * stripPoissonKernel₀ η (y - t)) +
        ∫ t : ℝ, h₁ t * stripPoissonKernel₁ η (y - t) := by
      linarith [(abs_le.1 (hη₁ η ⟨hη_pos, hη_lt1⟩ y)).1]
    have hg_bd := strip_bdy_majorant_step (Or.inl rfl) hM hh₀_const hh₀_bd hδ_pos rfl
      ⟨hη_pos, hη_lt_half, hη_lt3⟩ hη₃ (by simpa using hb₀ y)
    simp only [↓reduceIte] at hg_bd
    calc _ ≤ Real.exp (h₀ y + δ / 2) * Real.exp (-(h₀ y - δ / 2)) :=
          mul_le_mul hg_bd (Real.exp_le_exp.2 (neg_le_neg hU_lb))
            (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp δ := by rw [← Real.exp_add]; congr 1; ring
      _ = 1 + ε / 2 := Real.exp_log (by linarith)
  have hbd_right (z : ℂ) (hz : z ∈ Complex.re ⁻¹' {1}) : ‖Ψ z‖ ≤ 1 + ε / 2 := by
    set y : ℝ := (1 - 2 * η) * z.im
    have hw : (η : ℂ) + ((1 - 2 * η : ℝ) : ℂ) * z = ((1 - η : ℝ) : ℂ) + (y : ℂ) * I :=
      Complex.ext (by simp [show z.re = 1 from hz]; ring) (by simp [y])
    dsimp only [Ψ, Φ]; rw [hw, norm_mul, Complex.norm_exp, neg_re,
      hU_re ⟨by linarith, by linarith⟩ y]
    have hsym : (∫ t : ℝ, h₁ (-t) * stripPoissonKernel₀ η (-y - t)) +
        (∫ t : ℝ, h₀ (-t) * stripPoissonKernel₁ η (-y - t)) =
        (∫ t : ℝ, h₀ t * stripPoissonKernel₀ (1 - η) (y - t)) +
        (∫ t : ℝ, h₁ t * stripPoissonKernel₁ (1 - η) (y - t)) := by
      rw [add_comm]; congr 1
      · rw [← MeasureTheory.integral_neg_eq_self
          (fun t : ℝ ↦ h₀ t * stripPoissonKernel₀ (1 - η) (y - t))]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [stripPoissonKernel₁_eq_stripPoissonKernel₀_one_sub, ← stripPoissonKernel₀_neg]
        congr 2; ring
      · rw [← MeasureTheory.integral_neg_eq_self
          (fun t : ℝ ↦ h₁ t * stripPoissonKernel₁ (1 - η) (y - t))]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [stripPoissonKernel₁_eq_stripPoissonKernel₀_one_sub, sub_sub_cancel,
          ← stripPoissonKernel₀_neg]
        congr 2; ring
    have hU_close := hη₂ η ⟨hη_pos, hη_lt2⟩ (-y)
    dsimp only [Function.comp_apply] at hU_close
    rw [hsym, neg_neg] at hU_close
    have hU_lb : h₁ y - δ / 2 ≤ (∫ t : ℝ, h₀ t * stripPoissonKernel₀ (1 - η) (y - t)) +
        ∫ t : ℝ, h₁ t * stripPoissonKernel₁ (1 - η) (y - t) := by linarith [(abs_le.1 hU_close).1]
    have hg_bd := strip_bdy_majorant_step (Or.inr rfl) hM hh₁_const hh₁_bd hδ_pos rfl
      ⟨hη_pos, hη_lt_half, hη_lt3⟩ hη₃ (by simpa using hb₁ y)
    simp only [one_ne_zero, ↓reduceIte] at hg_bd
    calc _ ≤ Real.exp (h₁ y + δ / 2) * Real.exp (-(h₁ y - δ / 2)) :=
          mul_le_mul hg_bd (Real.exp_le_exp.2 (neg_le_neg hU_lb))
            (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp δ := by rw [← Real.exp_add]; congr 1; ring
      _ = 1 + ε / 2 := Real.exp_log (by linarith)
  let s : ℝ := (θ - η) / (1 - 2 * η)
  have hs_eq : η + (1 - 2 * η) * s = θ := by
    dsimp only [s]; rw [mul_div_cancel₀ _ hscale_pos.ne', add_sub_cancel]
  have hΨ_s : Ψ (s : ℂ) = Φ (θ : ℂ) := by
    dsimp only [Ψ]; congr 1; exact_mod_cast hs_eq
  have hs_mem : (s : ℂ) ∈ verticalClosedStrip 0 1 := by
    rw [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff, ofReal_re]
    exact ⟨div_nonneg (by linarith) hscale_pos.le, (div_le_one hscale_pos).2 (by linarith)⟩
  have hhad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' Ψ
    hs_mem hΨ_dc hΨ_bdd hbd_left hbd_right
  rw [hΨ_s, ofReal_re, ← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one] at hhad
  linarith

private lemma strip_log_poisson_le_compact {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (verticalStrip 0 1))
    {h₀ h₁ : ℝ → ℝ} (hh₀_cont : Continuous h₀) (hh₁_cont : Continuous h₁)
    {M : ℝ} (hM : ∀ z ∈ verticalClosedStrip 0 1, ‖g z‖ ≤ Real.exp M)
    {R : ℝ} (hR : 0 ≤ R)
    (hh₀_const : ∀ t, R < |t| → h₀ t = M) (hh₁_const : ∀ t, R < |t| → h₁ t = M)
    (hb₀ : ∀ t : ℝ, ‖g ((t : ℂ) * I)‖ ≤ Real.exp (h₀ t))
    (hb₁ : ∀ t : ℝ, ‖g (1 + (t : ℂ) * I)‖ ≤ Real.exp (h₁ t))
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    ‖g (θ : ℂ)‖ ≤ Real.exp ((∫ t : ℝ, h₀ t * stripPoissonKernel₀ θ t) +
      ∫ t : ℝ, h₁ t * stripPoissonKernel₁ θ t) := by
  let th₀ : ℝ → ℝ := fun t ↦ h₀ t - M
  let th₁ : ℝ → ℝ := fun t ↦ h₁ t - M
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hh₀_cont.continuousOn
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hh₁_cont.continuousOn
  let B : ℝ := max (max B₀ B₁) (max |M| 0)
  have hB_nn : 0 ≤ B := (le_max_right |M| 0).trans (le_max_right _ _)
  have hh₀_bd (t : ℝ) : |h₀ t| ≤ B := by
    by_cases ht : R < |t|
    · rw [hh₀_const t ht]; exact (le_max_left |M| 0).trans (le_max_right _ _)
    · have h1 : |h₀ t| ≤ B₀ := by simpa [Real.norm_eq_abs] using hB₀ t (abs_le.1 (not_lt.1 ht))
      exact h1.trans ((le_max_left B₀ B₁).trans (le_max_left _ _))
  have hh₁_bd (t : ℝ) : |h₁ t| ≤ B := by
    by_cases ht : R < |t|
    · rw [hh₁_const t ht]; exact (le_max_left |M| 0).trans (le_max_right _ _)
    · have h1 : |h₁ t| ≤ B₁ := by simpa [Real.norm_eq_abs] using hB₁ t (abs_le.1 (not_lt.1 ht))
      exact h1.trans ((le_max_right B₀ B₁).trans (le_max_left _ _))
  let U : ℂ → ℂ := fun z ↦ (M : ℂ) +
    (∫ t : ℝ, (th₀ t : ℂ) * stripHerglotzKernel₀ z t) +
    (∫ t : ℝ, (th₁ t : ℂ) * stripHerglotzKernel₁ z t)
  have hU_diff : DifferentiableOn ℂ U (verticalStrip 0 1) :=
    ((differentiableOn_const (M : ℂ)).add (differentiableOn_herglotzIntegral₀ (h := th₀)
      (hh₀_cont.sub continuous_const) hR (fun t ht ↦ sub_eq_zero.2 (hh₀_const t ht)))).add
      (differentiableOn_herglotzIntegral₁ (h := th₁) (hh₁_cont.sub continuous_const) hR
        (fun t ht ↦ sub_eq_zero.2 (hh₁_const t ht)))
  have hU_re {x : ℝ} (hx : x ∈ Ioo 0 1) (y : ℝ) :
      (U ((x : ℂ) + (y : ℂ) * I)).re =
        (∫ t : ℝ, h₀ t * stripPoissonKernel₀ x (y - t)) +
        (∫ t : ℝ, h₁ t * stripPoissonKernel₁ x (y - t)) := by
    dsimp only [U]
    rw [add_re, add_re, ofReal_re,
      re_herglotzIntegral₀ (h := th₀) (hh₀_cont.sub continuous_const) hR
        (fun t ht ↦ sub_eq_zero.2 (hh₀_const t ht)) hx y,
      re_herglotzIntegral₁ (h := th₁) (hh₁_cont.sub continuous_const) hR
        (fun t ht ↦ sub_eq_zero.2 (hh₁_const t ht)) hx y]
    have hm₀ : ∫ t : ℝ, stripPoissonKernel₀ x (y - t) = 1 - x := by
      simpa [MeasureTheory.integral_sub_left_eq_self] using integral_stripPoissonKernel₀ hx
    have hm₁ : ∫ t : ℝ, stripPoissonKernel₁ x (y - t) = x := by
      simpa [MeasureTheory.integral_sub_left_eq_self] using integral_stripPoissonKernel₁ hx
    have hs₀ : ∫ t : ℝ, th₀ t * stripPoissonKernel₀ x (y - t) =
        (∫ t : ℝ, h₀ t * stripPoissonKernel₀ x (y - t)) - M * (1 - x) := by
      simp_rw [th₀, sub_mul]
      rw [integral_sub (integrable_mul_stripPoisson₀ hh₀_cont hh₀_bd hx y)
          (((integrable_stripPoissonKernel₀ hx).comp_sub_left y).const_mul M),
        integral_const_mul, hm₀]
    have hs₁ : ∫ t : ℝ, th₁ t * stripPoissonKernel₁ x (y - t) =
        (∫ t : ℝ, h₁ t * stripPoissonKernel₁ x (y - t)) - M * x := by
      simp_rw [th₁, sub_mul]
      rw [integral_sub (integrable_mul_stripPoisson₁ hh₁_cont hh₁_bd hx y)
          (((integrable_stripPoissonKernel₁ hx).comp_sub_left y).const_mul M),
        integral_const_mul, hm₁]
    rw [hs₀, hs₁]; ring
  have hU_re_ge {z : ℂ} (hz : z ∈ verticalStrip 0 1) : -B ≤ (U z).re := by
    rw [← re_add_im z, hU_re hz]
    have h1 : -B * (1 - z.re) ≤ ∫ t : ℝ, h₀ t * stripPoissonKernel₀ z.re (z.im - t) := by
      have hm : ∫ t : ℝ, (-B) * stripPoissonKernel₀ z.re (z.im - t) = -B * (1 - z.re) := by
        rw [integral_const_mul]; simpa [MeasureTheory.integral_sub_left_eq_self] using
          congrArg (-B * ·) (integral_stripPoissonKernel₀ hz)
      rw [← hm]
      exact integral_mono (((integrable_stripPoissonKernel₀ hz).comp_sub_left z.im).const_mul _)
        (integrable_mul_stripPoisson₀ hh₀_cont hh₀_bd hz z.im) fun t ↦
        mul_le_mul_of_nonneg_right (neg_le_of_abs_le (hh₀_bd t)) (stripPoissonKernel₀_pos hz _).le
    have h2 : -B * z.re ≤ ∫ t : ℝ, h₁ t * stripPoissonKernel₁ z.re (z.im - t) := by
      have hm : ∫ t : ℝ, (-B) * stripPoissonKernel₁ z.re (z.im - t) = -B * z.re := by
        rw [integral_const_mul]; simpa [MeasureTheory.integral_sub_left_eq_self] using
          congrArg (-B * ·) (integral_stripPoissonKernel₁ hz)
      rw [← hm]
      exact integral_mono (((integrable_stripPoissonKernel₁ hz).comp_sub_left z.im).const_mul _)
        (integrable_mul_stripPoisson₁ hh₁_cont hh₁_bd hz z.im) fun t ↦
        mul_le_mul_of_nonneg_right (neg_le_of_abs_le (hh₁_bd t)) (stripPoissonKernel₁_pos hz _).le
    linarith
  have hΦ_le_one := strip_log_poisson_le_of_substrip hg hU_diff hh₀_cont hh₁_cont hB_nn hM
    hh₀_const hh₁_const hh₀_bd hh₁_bd hb₀ hb₁ hU_re hU_re_ge hθ
  have hΦ_eq : ‖g (θ : ℂ) * exp (-U (θ : ℂ))‖ = ‖g (θ : ℂ)‖ *
      Real.exp (-((∫ t : ℝ, h₀ t * stripPoissonKernel₀ θ t) +
        ∫ t : ℝ, h₁ t * stripPoissonKernel₁ θ t)) := by
    rw [norm_mul, Complex.norm_exp, neg_re,
      show (θ : ℂ) = (θ : ℂ) + ((0 : ℝ) : ℂ) * I by simp, hU_re hθ 0]
    simp_rw [zero_sub, stripPoissonKernel₀_neg, stripPoissonKernel₁_neg]
  rwa [hΦ_eq, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at hΦ_le_one

private lemma tendsto_cutoff_strip_integral {h K : ℝ → ℝ} (hh : Continuous h) (hK : Continuous K)
    (hK_pos : ∀ t, 0 < K t) (hK_int : Integrable K) {C M : ℝ} (hh_bd : ∀ t, |h t| ≤ C) :
    Tendsto (fun n : ℕ ↦ ∫ t : ℝ, (max 0 (min 1 ((n + 1 : ℝ) - |t|)) * h t +
        (1 - max 0 (min 1 ((n + 1 : ℝ) - |t|))) * M) * K t)
      atTop (𝓝 (∫ t : ℝ, h t * K t)) := by
  let χ (n : ℕ) (t : ℝ) : ℝ := max 0 (min 1 ((n + 1 : ℝ) - |t|))
  have hχ_cont (n : ℕ) : Continuous (χ n) :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))
  have hχ_01 (n : ℕ) (t : ℝ) : 0 ≤ χ n t ∧ χ n t ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine tendsto_integral_of_dominated_convergence (fun t ↦ (max C 0 + |M|) * K t)
    (fun n ↦ ((((hχ_cont n).mul hh).add
      ((continuous_const.sub (hχ_cont n)).mul continuous_const)).mul hK).aestronglyMeasurable)
    (hK_int.const_mul _) (fun n ↦ Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hK_pos t)]
      refine mul_le_mul_of_nonneg_right ?_ (hK_pos t).le
      have h1 : |χ n t * h t + (1 - χ n t) * M| ≤ χ n t * |h t| + (1 - χ n t) * |M| :=
        (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_of_nonneg (hχ_01 n t).1])
          (by rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hχ_01 n t).2)]))
      nlinarith [h1, (hh_bd t).trans (le_max_left C 0), (hχ_01 n t).1, (hχ_01 n t).2,
        abs_nonneg M, le_max_right C 0])
    (Eventually.of_forall fun t ↦ tendsto_const_nhds.congr' <|
      (eventually_ge_atTop (Nat.ceil |t|)).mono fun n hn ↦ by
        have hle : |t| ≤ (n : ℝ) := (Nat.le_ceil |t|).trans (by exact_mod_cast hn)
        have h1 : χ n t = 1 := by simp [χ, min_eq_left (by linarith : (1 : ℝ) ≤ (n + 1 : ℝ) - |t|)]
        simp [χ, h1])

/-- **Strip log-Poisson inequality.** If `g : ℂ → ℂ` is holomorphic on `0 < Re z < 1`, continuous
and bounded on `0 ≤ Re z ≤ 1`, and satisfies `‖g (i t)‖ ≤ exp (h₀ t)` and
`‖g (1 + i t)‖ ≤ exp (h₁ t)` for bounded continuous real-valued functions `h₀, h₁`, then for every
`θ ∈ (0, 1)`, `‖g θ‖ ≤ exp (∫ h₀(t) P₀(θ, t) dt + ∫ h₁(t) P₁(θ, t) dt)`. -/
theorem strip_log_poisson_le {g : ℂ → ℂ} (hg : DiffContOnCl ℂ g (verticalStrip 0 1))
    (hB : Bornology.IsBounded (g '' verticalClosedStrip 0 1))
    {h₀ h₁ : ℝ → ℝ} (hh₀_cont : Continuous h₀) (hh₁_cont : Continuous h₁)
    {C : ℝ} (hh₀_bd : ∀ t, |h₀ t| ≤ C) (hh₁_bd : ∀ t, |h₁ t| ≤ C)
    (hb₀ : ∀ t : ℝ, ‖g ((t : ℂ) * I)‖ ≤ Real.exp (h₀ t))
    (hb₁ : ∀ t : ℝ, ‖g (1 + (t : ℂ) * I)‖ ≤ Real.exp (h₁ t))
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    ‖g (θ : ℂ)‖ ≤ Real.exp ((∫ t : ℝ, h₀ t * stripPoissonKernel₀ θ t) +
      ∫ t : ℝ, h₁ t * stripPoissonKernel₁ θ t) := by
  obtain ⟨Mg, hMg⟩ := isBounded_iff_forall_norm_le.1 hB
  let M : ℝ := max (Real.log (max Mg 1)) (max C 0)
  have hM_ge : ∀ z ∈ verticalClosedStrip 0 1, ‖g z‖ ≤ Real.exp M := fun z hz ↦
    ((hMg _ ⟨z, hz, rfl⟩).trans (le_max_left _ _)).trans <| by
      rw [← Real.exp_log (lt_of_lt_of_le one_pos (le_max_right Mg 1))]
      exact Real.exp_le_exp.2 (le_max_left _ _)
  have hC_le_M : C ≤ M := (le_max_left C 0).trans (le_max_right _ _)
  let χ (n : ℕ) (t : ℝ) : ℝ := max 0 (min 1 ((n + 1 : ℝ) - |t|))
  have hχ_cont (n : ℕ) : Continuous (χ n) :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))
  have hstep (n : ℕ) : ‖g (θ : ℂ)‖ ≤
      Real.exp ((∫ t : ℝ, (χ n t * h₀ t + (1 - χ n t) * M) * stripPoissonKernel₀ θ t) +
        ∫ t : ℝ, (χ n t * h₁ t + (1 - χ n t) * M) * stripPoissonKernel₁ θ t) :=
    strip_log_poisson_le_compact hg
      (h₀ := fun t ↦ χ n t * h₀ t + (1 - χ n t) * M)
      (h₁ := fun t ↦ χ n t * h₁ t + (1 - χ n t) * M)
      (((hχ_cont n).mul hh₀_cont).add ((continuous_const.sub (hχ_cont n)).mul continuous_const))
      (((hχ_cont n).mul hh₁_cont).add ((continuous_const.sub (hχ_cont n)).mul continuous_const))
      hM_ge (R := (n + 1 : ℝ)) (by positivity)
      (fun t ht ↦ by
        have h0 : χ n t = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
        rw [h0]; ring)
      (fun t ht ↦ by
        have h0 : χ n t = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
        rw [h0]; ring)
      (fun t ↦ (hb₀ t).trans (Real.exp_le_exp.2 (by
        have hle : h₀ t ≤ M := (le_abs_self _).trans ((hh₀_bd t).trans hC_le_M)
        have h0 : 0 ≤ χ n t := le_max_left _ _
        have h1 : χ n t ≤ 1 := max_le zero_le_one (min_le_left _ _)
        nlinarith)))
      (fun t ↦ (hb₁ t).trans (Real.exp_le_exp.2 (by
        have hle : h₁ t ≤ M := (le_abs_self _).trans ((hh₁_bd t).trans hC_le_M)
        have h0 : 0 ≤ χ n t := le_max_left _ _
        have h1 : χ n t ≤ 1 := max_le zero_le_one (min_le_left _ _)
        nlinarith))) hθ
  exact ge_of_tendsto ((Real.continuous_exp.tendsto _).comp
    ((tendsto_cutoff_strip_integral hh₀_cont (continuous_stripPoissonKernel₀ hθ)
        (stripPoissonKernel₀_pos hθ) (integrable_stripPoissonKernel₀ hθ) hh₀_bd).add
      (tendsto_cutoff_strip_integral hh₁_cont (continuous_stripPoissonKernel₁ hθ)
        (stripPoissonKernel₁_pos hθ) (integrable_stripPoissonKernel₁ hθ) hh₁_bd)))
    (Eventually.of_forall hstep)

private lemma exp_integral_log_mul_le {f p : ℝ → ℝ}
    (hf_pos : ∀ t, 0 < f t) (hp_nn : ∀ t, 0 ≤ p t) (hp_int : Integrable p)
    (hp_mass : ∫ t : ℝ, p t = 1) (hfp_int : Integrable (fun t ↦ f t * p t))
    (hlog_int : Integrable (fun t ↦ Real.log (f t) * p t)) :
    Real.exp (∫ t : ℝ, Real.log (f t) * p t) ≤ ∫ t : ℝ, f t * p t := by
  set A : ℝ := ∫ t : ℝ, f t * p t
  have hA_pos : 0 < A := by
    rcases eq_or_lt_of_le (integral_nonneg fun t ↦ mul_nonneg (hf_pos t).le (hp_nn t) : 0 ≤ A) with
      hA0 | hAp
    · exfalso
      have hp0 : p =ᵐ[volume] 0 := ((integral_eq_zero_iff_of_nonneg
        (fun t ↦ mul_nonneg (hf_pos t).le (hp_nn t)) hfp_int).1 hA0.symm).mono fun t ht ↦
        (mul_eq_zero.1 ht).resolve_left (hf_pos t).ne'
      have h0 : ∫ t : ℝ, p t = 0 := by rw [integral_congr_ae hp0, Pi.zero_def, integral_zero]
      linarith
    · exact hAp
  have hle : ∫ t : ℝ, (Real.log (f t) - Real.log A) * p t ≤ ∫ t : ℝ, (f t / A - 1) * p t :=
    integral_mono ((hlog_int.sub (hp_int.const_mul (Real.log A))).congr
        (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring))
      (((hfp_int.div_const A).sub hp_int).congr
        (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)) fun t ↦
      mul_le_mul_of_nonneg_right (by
        rw [← Real.log_div (hf_pos t).ne' hA_pos.ne']
        exact Real.log_le_sub_one_of_pos (div_pos (hf_pos t) hA_pos)) (hp_nn t)
  have hlhs : ∫ t : ℝ, (Real.log (f t) - Real.log A) * p t =
      (∫ t : ℝ, Real.log (f t) * p t) - Real.log A := by
    simp_rw [sub_mul]
    rw [integral_sub hlog_int (hp_int.const_mul _), integral_const_mul, hp_mass, mul_one]
  have hrhs : ∫ t : ℝ, (f t / A - 1) * p t = 0 := by
    simp_rw [sub_mul, div_mul_eq_mul_div, one_mul]
    rw [integral_sub (hfp_int.div_const A) hp_int, integral_div, hp_mass, div_self hA_pos.ne',
      sub_self]
  rw [hlhs, hrhs] at hle
  exact (Real.exp_le_exp.2 (by linarith)).trans_eq (Real.exp_log hA_pos)

private lemma integrable_boundary_rpow₀ {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {G : ℂ → B} (hG : DiffContOnCl ℂ G (verticalStrip 0 1))
    (hB : Bornology.IsBounded (G '' verticalClosedStrip 0 1))
    {θ r : ℝ} (hθ : θ ∈ Ioo 0 1) (hr : 0 < r) :
    Integrable (fun t : ℝ ↦ ‖G ((t : ℂ) * I)‖ ^ r * (stripPoissonKernel₀ θ t / (1 - θ))) := by
  obtain ⟨MG, hMG⟩ := isBounded_iff_forall_norm_le.1 hB
  have hcont : Continuous fun t : ℝ ↦ ‖G ((t : ℂ) * I)‖ :=
    ((closure_verticalStrip₀₁ ▸ hG.continuousOn).comp_continuous (by fun_prop) fun _ ↦
      ⟨by simp, by simp⟩).norm
  have := integrable_mul_stripPoisson₀ (hcont.rpow_const fun _ ↦ Or.inr hr.le) (fun t ↦ by
    rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _)
      ((hMG _ ⟨_, ⟨by simp, by simp⟩, rfl⟩).trans (le_max_left MG 0)) hr.le) hθ 0
  simpa only [zero_sub, stripPoissonKernel₀_neg, mul_div_assoc] using this.div_const (1 - θ)

private lemma integrable_boundary_rpow₁ {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {G : ℂ → B} (hG : DiffContOnCl ℂ G (verticalStrip 0 1))
    (hB : Bornology.IsBounded (G '' verticalClosedStrip 0 1))
    {θ r : ℝ} (hθ : θ ∈ Ioo 0 1) (hr : 0 < r) :
    Integrable (fun t : ℝ ↦ ‖G (1 + (t : ℂ) * I)‖ ^ r * (stripPoissonKernel₁ θ t / θ)) := by
  obtain ⟨MG, hMG⟩ := isBounded_iff_forall_norm_le.1 hB
  have hcont : Continuous fun t : ℝ ↦ ‖G (1 + (t : ℂ) * I)‖ :=
    ((closure_verticalStrip₀₁ ▸ hG.continuousOn).comp_continuous (by fun_prop) fun _ ↦
      ⟨by simp, by simp⟩).norm
  have := integrable_mul_stripPoisson₁ (hcont.rpow_const fun _ ↦ Or.inr hr.le) (fun t ↦ by
    rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _)
      ((hMG _ ⟨_, ⟨by simp, by simp⟩, rfl⟩).trans (le_max_left MG 0)) hr.le) hθ 0
  simpa only [zero_sub, stripPoissonKernel₁_neg, mul_div_assoc] using this.div_const θ

/-- **Pointwise `L^r`-Poisson inequality on the unit vertical strip.** For any complex normed
space `B`, any bounded `DiffContOnCl` function `G : ℂ → B` on `0 ≤ Re z ≤ 1`, any `θ ∈ (0, 1)`,
and any exponent `r > 0`, `‖G θ‖` is bounded by the geometric mean of the `L^r` boundary norms
against the normalized strip Poisson kernels `P₀(θ, ·) / (1 - θ)` and `P₁(θ, ·) / θ`. -/
theorem norm_le_strip_poisson_rpow_mul_rpow {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {G : ℂ → B} (hG : DiffContOnCl ℂ G (verticalStrip 0 1))
    (hB : Bornology.IsBounded (G '' verticalClosedStrip 0 1))
    {θ r : ℝ} (hθ : θ ∈ Ioo 0 1) (hr : 0 < r) :
    ‖G (θ : ℂ)‖ ≤
      (∫ t : ℝ, ‖G ((t : ℂ) * I)‖ ^ r * (stripPoissonKernel₀ θ t / (1 - θ))) ^ ((1 - θ) / r) *
      (∫ t : ℝ, ‖G (1 + (t : ℂ) * I)‖ ^ r * (stripPoissonKernel₁ θ t / θ)) ^ (θ / r) := by
  obtain ⟨ℓ, hℓ_norm, hℓ_eq⟩ := exists_dual_vector'' (𝕜 := ℂ) (G (θ : ℂ))
  let g : ℂ → ℂ := fun z ↦ ℓ (G z)
  obtain ⟨MG, hMG⟩ := isBounded_iff_forall_norm_le.1 hB
  let M : ℝ := max MG 0
  have hG_bd {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) : ‖G z‖ ≤ M :=
    (hMG _ ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  have hG_cont0 : Continuous fun t : ℝ ↦ ‖G ((t : ℂ) * I)‖ :=
    ((closure_verticalStrip₀₁ ▸ hG.continuousOn).comp_continuous (by fun_prop) fun _ ↦
      ⟨by simp, by simp⟩).norm
  have hG_cont1 : Continuous fun t : ℝ ↦ ‖G (1 + (t : ℂ) * I)‖ :=
    ((closure_verticalStrip₀₁ ▸ hG.continuousOn).comp_continuous (by fun_prop) fun _ ↦
      ⟨by simp, by simp⟩).norm
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  let p₀ : ℝ → ℝ := fun t ↦ stripPoissonKernel₀ θ t / (1 - θ)
  let p₁ : ℝ → ℝ := fun t ↦ stripPoissonKernel₁ θ t / θ
  have hp₀_int : Integrable p₀ := (integrable_stripPoissonKernel₀ hθ).div_const (1 - θ)
  have hp₁_int : Integrable p₁ := (integrable_stripPoissonKernel₁ hθ).div_const θ
  have hp₀_mass : ∫ t : ℝ, p₀ t = 1 := by
    dsimp only [p₀]; rw [integral_div, integral_stripPoissonKernel₀ hθ, div_self h1θ.ne']
  have hp₁_mass : ∫ t : ℝ, p₁ t = 1 := by
    dsimp only [p₁]; rw [integral_div, integral_stripPoissonKernel₁ hθ, div_self hθ.1.ne']
  have hInt₀ : Integrable (fun t : ℝ ↦ ‖G ((t : ℂ) * I)‖ ^ r * p₀ t) :=
    integrable_boundary_rpow₀ hG hB hθ hr
  have hInt₁ : Integrable (fun t : ℝ ↦ ‖G (1 + (t : ℂ) * I)‖ ^ r * p₁ t) :=
    integrable_boundary_rpow₁ hG hB hθ hr
  have hstep (ε : ℝ) (hε : 0 < ε) : ‖G (θ : ℂ)‖ ≤
      ((∫ t : ℝ, ‖G ((t : ℂ) * I)‖ ^ r * p₀ t) + ε) ^ ((1 - θ) / r) *
      ((∫ t : ℝ, ‖G (1 + (t : ℂ) * I)‖ ^ r * p₁ t) + ε) ^ (θ / r) := by
    let f₀ : ℝ → ℝ := fun t ↦ ‖G ((t : ℂ) * I)‖ ^ r + ε
    let f₁ : ℝ → ℝ := fun t ↦ ‖G (1 + (t : ℂ) * I)‖ ^ r + ε
    have hf₀_pos (t : ℝ) : 0 < f₀ t :=
      add_pos_of_nonneg_of_pos (Real.rpow_nonneg (norm_nonneg _) _) hε
    have hf₁_pos (t : ℝ) : 0 < f₁ t :=
      add_pos_of_nonneg_of_pos (Real.rpow_nonneg (norm_nonneg _) _) hε
    have hf₀_le (t : ℝ) : f₀ t ≤ M ^ r + ε := by
      have := Real.rpow_le_rpow (norm_nonneg _) (hG_bd (z := (t : ℂ) * I) ⟨by simp, by simp⟩) hr.le
      dsimp only [f₀]; linarith
    have hf₁_le (t : ℝ) : f₁ t ≤ M ^ r + ε := by
      have := Real.rpow_le_rpow (norm_nonneg _)
        (hG_bd (z := 1 + (t : ℂ) * I) ⟨by simp, by simp⟩) hr.le
      dsimp only [f₁]; linarith
    let h₀ : ℝ → ℝ := fun t ↦ r⁻¹ * Real.log (f₀ t)
    let h₁ : ℝ → ℝ := fun t ↦ r⁻¹ * Real.log (f₁ t)
    have hh₀_cont : Continuous h₀ :=
      continuous_const.mul (((hG_cont0.rpow_const fun _ ↦ Or.inr hr.le).add continuous_const).log
        fun t ↦ (hf₀_pos t).ne')
    have hh₁_cont : Continuous h₁ :=
      continuous_const.mul (((hG_cont1.rpow_const fun _ ↦ Or.inr hr.le).add continuous_const).log
        fun t ↦ (hf₁_pos t).ne')
    let Cl : ℝ := max |Real.log ε| |Real.log (M ^ r + ε)|
    have hlog_bd {v : ℝ} (hv1 : ε ≤ v) (hv2 : v ≤ M ^ r + ε) : |Real.log v| ≤ Cl :=
      abs_le.2 ⟨(neg_le_neg (le_max_left _ _)).trans
        ((neg_abs_le _).trans (Real.log_le_log hε hv1)),
        (Real.log_le_log (hε.trans_le hv1) hv2).trans ((le_abs_self _).trans (le_max_right _ _))⟩
    have hlog := strip_log_poisson_le (g := g) (h₀ := h₀) (h₁ := h₁) (C := r⁻¹ * Cl)
      (ℓ.differentiable.comp_diffContOnCl hG)
      (isBounded_iff_forall_norm_le.2 ⟨M, by
        rintro _ ⟨z, hz, rfl⟩
        exact (ℓ.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hℓ_norm (norm_nonneg _)).trans
          (by simpa using hG_bd hz))⟩)
      hh₀_cont hh₁_cont
      (fun t ↦ by
        dsimp only [h₀]; rw [abs_mul, abs_of_pos (inv_pos.2 hr)]
        exact mul_le_mul_of_nonneg_left
          (hlog_bd (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)) (hf₀_le t))
          (inv_nonneg.2 hr.le))
      (fun t ↦ by
        dsimp only [h₁]; rw [abs_mul, abs_of_pos (inv_pos.2 hr)]
        exact mul_le_mul_of_nonneg_left
          (hlog_bd (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)) (hf₁_le t))
          (inv_nonneg.2 hr.le))
      (fun t ↦ by
        have h1 : ‖g ((t : ℂ) * I)‖ ≤ ‖G ((t : ℂ) * I)‖ :=
          (ℓ.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hℓ_norm (norm_nonneg _))
        have h2 : ‖G ((t : ℂ) * I)‖ ≤ (f₀ t) ^ r⁻¹ := by
          have hinv : (‖G ((t : ℂ) * I)‖ ^ r) ^ r⁻¹ = ‖G ((t : ℂ) * I)‖ := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hr.ne', Real.rpow_one]
          exact hinv.symm.trans_le (Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _)
            (le_add_of_nonneg_right hε.le) (inv_nonneg.2 hr.le))
        exact h1.trans (h2.trans_eq (by
          dsimp only [h₀]; rw [Real.rpow_def_of_pos (hf₀_pos t), mul_comm])))
      (fun t ↦ by
        have h1 : ‖g (1 + (t : ℂ) * I)‖ ≤ ‖G (1 + (t : ℂ) * I)‖ :=
          (ℓ.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hℓ_norm (norm_nonneg _))
        have h2 : ‖G (1 + (t : ℂ) * I)‖ ≤ (f₁ t) ^ r⁻¹ := by
          have hinv : (‖G (1 + (t : ℂ) * I)‖ ^ r) ^ r⁻¹ = ‖G (1 + (t : ℂ) * I)‖ := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hr.ne', Real.rpow_one]
          exact hinv.symm.trans_le (Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _)
            (le_add_of_nonneg_right hε.le) (inv_nonneg.2 hr.le))
        exact h1.trans (h2.trans_eq (by
          dsimp only [h₁]; rw [Real.rpow_def_of_pos (hf₁_pos t), mul_comm]))) hθ
    rw [show ‖g (θ : ℂ)‖ = ‖G (θ : ℂ)‖ by dsimp only [g]; rw [hℓ_eq]; simp, Real.exp_add] at hlog
    have hj₀ := exp_integral_log_mul_le hf₀_pos
      (fun t ↦ div_nonneg (stripPoissonKernel₀_pos hθ t).le h1θ.le) hp₀_int hp₀_mass
      ((hInt₀.add (hp₀_int.const_mul ε)).congr (Eventually.of_forall fun _ ↦ by
        dsimp only [Pi.add_apply, f₀]; ring))
      (by
        have hcont : Continuous fun t : ℝ ↦ Real.log (f₀ t) :=
          ((hG_cont0.rpow_const fun _ ↦ Or.inr hr.le).add continuous_const).log
            fun t ↦ (hf₀_pos t).ne'
        have := integrable_mul_stripPoisson₀ hcont
          (fun t ↦ hlog_bd (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)) (hf₀_le t))
          hθ 0
        simpa only [zero_sub, stripPoissonKernel₀_neg, mul_div_assoc, p₀] using
          this.div_const (1 - θ))
    have hj₁ := exp_integral_log_mul_le hf₁_pos
      (fun t ↦ div_nonneg (stripPoissonKernel₁_pos hθ t).le hθ.1.le) hp₁_int hp₁_mass
      ((hInt₁.add (hp₁_int.const_mul ε)).congr (Eventually.of_forall fun _ ↦ by
        dsimp only [Pi.add_apply, f₁]; ring))
      (by
        have hcont : Continuous fun t : ℝ ↦ Real.log (f₁ t) :=
          ((hG_cont1.rpow_const fun _ ↦ Or.inr hr.le).add continuous_const).log
            fun t ↦ (hf₁_pos t).ne'
        have := integrable_mul_stripPoisson₁ hcont
          (fun t ↦ hlog_bd (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)) (hf₁_le t))
          hθ 0
        simpa only [zero_sub, stripPoissonKernel₁_neg, mul_div_assoc, p₁] using this.div_const θ)
    have hrew₀ : ∫ t : ℝ, h₀ t * stripPoissonKernel₀ θ t =
        ((1 - θ) / r) * ∫ t : ℝ, Real.log (f₀ t) * p₀ t := by
      rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only [h₀, p₀]; have := h1θ.ne'; have := hr.ne'; field_simp
    have hrew₁ : ∫ t : ℝ, h₁ t * stripPoissonKernel₁ θ t =
        (θ / r) * ∫ t : ℝ, Real.log (f₁ t) * p₁ t := by
      rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only [h₁, p₁]; have := hθ.1.ne'; have := hr.ne'; field_simp
    rw [hrew₀, hrew₁, mul_comm ((1 - θ) / r), mul_comm (θ / r), Real.exp_mul, Real.exp_mul] at hlog
    rw [show ∫ t : ℝ, f₀ t * p₀ t = (∫ t : ℝ, ‖G ((t : ℂ) * I)‖ ^ r * p₀ t) + ε by
      simp_rw [f₀, add_mul]
      rw [integral_add hInt₀ (hp₀_int.const_mul ε), integral_const_mul, hp₀_mass, mul_one]] at hj₀
    rw [show ∫ t : ℝ, f₁ t * p₁ t = (∫ t : ℝ, ‖G (1 + (t : ℂ) * I)‖ ^ r * p₁ t) + ε by
      simp_rw [f₁, add_mul]
      rw [integral_add hInt₁ (hp₁_int.const_mul ε), integral_const_mul, hp₁_mass, mul_one]] at hj₁
    exact hlog.trans (mul_le_mul
      (Real.rpow_le_rpow (Real.exp_pos _).le hj₀ (div_nonneg h1θ.le hr.le))
      (Real.rpow_le_rpow (Real.exp_pos _).le hj₁ (div_nonneg hθ.1.le hr.le))
      (Real.rpow_nonneg (Real.exp_pos _).le _)
      (Real.rpow_nonneg (add_nonneg (integral_nonneg fun t ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (div_nonneg (stripPoissonKernel₀_pos hθ t).le h1θ.le)) hε.le) _))
  have htend : Tendsto (fun ε : ℝ ↦
      ((∫ t : ℝ, ‖G ((t : ℂ) * I)‖ ^ r * p₀ t) + ε) ^ ((1 - θ) / r) *
      ((∫ t : ℝ, ‖G (1 + (t : ℂ) * I)‖ ^ r * p₁ t) + ε) ^ (θ / r)) (𝓝[>] 0)
      (𝓝 ((∫ t : ℝ, ‖G ((t : ℂ) * I)‖ ^ r * p₀ t) ^ ((1 - θ) / r) *
        (∫ t : ℝ, ‖G (1 + (t : ℂ) * I)‖ ^ r * p₁ t) ^ (θ / r))) := by
    have hcont : Continuous fun ε : ℝ ↦
        ((∫ t : ℝ, ‖G ((t : ℂ) * I)‖ ^ r * p₀ t) + ε) ^ ((1 - θ) / r) *
        ((∫ t : ℝ, ‖G (1 + (t : ℂ) * I)‖ ^ r * p₁ t) + ε) ^ (θ / r) :=
      ((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (div_nonneg h1θ.le hr.le)).mul
        ((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (div_nonneg hθ.1.le hr.le))
    simpa only [add_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall hstep)

/-- `ℝ≥0∞`-valued form of `Complex.norm_le_strip_poisson_rpow_mul_rpow`, raised to any positive
exponent `P > 0`. -/
theorem enorm_rpow_le_strip_poisson_lintegral {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {G : ℂ → B} (hG : DiffContOnCl ℂ G (verticalStrip 0 1))
    (hB : Bornology.IsBounded (G '' verticalClosedStrip 0 1))
    {θ r P : ℝ} (hθ : θ ∈ Ioo 0 1) (hr : 0 < r) (hP : 0 < P) :
    ‖G (θ : ℂ)‖ₑ ^ P ≤
      (∫⁻ t : ℝ, ‖G ((t : ℂ) * I)‖ₑ ^ r * ENNReal.ofReal (stripPoissonKernel₀ θ t / (1 - θ))) ^
        ((1 - θ) * P / r) *
      (∫⁻ t : ℝ, ‖G (1 + (t : ℂ) * I)‖ₑ ^ r * ENNReal.ofReal (stripPoissonKernel₁ θ t / θ)) ^
        (θ * P / r) := by
  have hreal := norm_le_strip_poisson_rpow_mul_rpow hG hB hθ hr
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  have hnn₀ (t : ℝ) : 0 ≤ ‖G ((t : ℂ) * I)‖ ^ r * (stripPoissonKernel₀ θ t / (1 - θ)) :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (div_nonneg (stripPoissonKernel₀_pos hθ t).le h1θ.le)
  have hnn₁ (t : ℝ) : 0 ≤ ‖G (1 + (t : ℂ) * I)‖ ^ r * (stripPoissonKernel₁ θ t / θ) :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (div_nonneg (stripPoissonKernel₁_pos hθ t).le hθ.1.le)
  have heq₀ : ENNReal.ofReal
      (∫ t : ℝ, ‖G ((t : ℂ) * I)‖ ^ r * (stripPoissonKernel₀ θ t / (1 - θ))) =
      ∫⁻ t : ℝ, ‖G ((t : ℂ) * I)‖ₑ ^ r * ENNReal.ofReal (stripPoissonKernel₀ θ t / (1 - θ)) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_boundary_rpow₀ hG hB hθ hr)
      (Eventually.of_forall hnn₀)).trans <| lintegral_congr fun t ↦ by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le, ofReal_norm]
  have heq₁ : ENNReal.ofReal
      (∫ t : ℝ, ‖G (1 + (t : ℂ) * I)‖ ^ r * (stripPoissonKernel₁ θ t / θ)) =
      ∫⁻ t : ℝ, ‖G (1 + (t : ℂ) * I)‖ₑ ^ r * ENNReal.ofReal (stripPoissonKernel₁ θ t / θ) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_boundary_rpow₁ hG hB hθ hr)
      (Eventually.of_forall hnn₁)).trans <| lintegral_congr fun t ↦ by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le, ofReal_norm]
  have ha : 0 ≤ ∫ t : ℝ, ‖G ((t : ℂ) * I)‖ ^ r * (stripPoissonKernel₀ θ t / (1 - θ)) :=
    integral_nonneg hnn₀
  have hb : 0 ≤ ∫ t : ℝ, ‖G (1 + (t : ℂ) * I)‖ ^ r * (stripPoissonKernel₁ θ t / θ) :=
    integral_nonneg hnn₁
  have hexp₀ : 0 ≤ (1 - θ) * P / r := div_nonneg (mul_nonneg h1θ.le hP.le) hr.le
  have hexp₁ : 0 ≤ θ * P / r := div_nonneg (mul_nonneg hθ.1.le hP.le) hr.le
  calc ‖G (θ : ℂ)‖ₑ ^ P = ENNReal.ofReal (‖G (θ : ℂ)‖ ^ P) := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hP.le]
    _ ≤ ENNReal.ofReal (((∫ t : ℝ, ‖G ((t : ℂ) * I)‖ ^ r * (stripPoissonKernel₀ θ t / (1 - θ))) ^
          ((1 - θ) / r) * (∫ t : ℝ, ‖G (1 + (t : ℂ) * I)‖ ^ r *
          (stripPoissonKernel₁ θ t / θ)) ^ (θ / r)) ^ P) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hreal hP.le)
    _ = (ENNReal.ofReal (∫ t : ℝ, ‖G ((t : ℂ) * I)‖ ^ r * (stripPoissonKernel₀ θ t / (1 - θ)))) ^
          ((1 - θ) * P / r) *
        (ENNReal.ofReal (∫ t : ℝ, ‖G (1 + (t : ℂ) * I)‖ ^ r * (stripPoissonKernel₁ θ t / θ))) ^
          (θ * P / r) := by
        rw [Real.mul_rpow (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _),
          ← Real.rpow_mul ha, ← Real.rpow_mul hb,
          div_mul_eq_mul_div (1 - θ), div_mul_eq_mul_div θ,
          ENNReal.ofReal_mul (Real.rpow_nonneg ha _),
          ← ENNReal.ofReal_rpow_of_nonneg ha hexp₀,
          ← ENNReal.ofReal_rpow_of_nonneg hb hexp₁]
    _ = _ := by rw [heq₀, heq₁]

end StripLogPoisson
end Complex
