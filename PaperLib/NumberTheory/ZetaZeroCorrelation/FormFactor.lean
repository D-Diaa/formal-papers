/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ZetaZeroCorrelation.MontgomeryExplicit

import PaperLib.NumberTheory.ZetaZeroCorrelation.DirichletMeanSquare
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Montgomery's Form Factor and Pair Correlation Theorem

Defines Montgomery's form factor `montgomeryFormFactor` (`F(α, T)`), proves its cosine formula,
symmetries, and global `L^2(ℝ)` Lorentzian convolution identity with `montgomeryZeroSum`,
establishes Montgomery's conditional uniform asymptotic on `[0, 1 - δ]` under `RiemannHypothesis`,
and deduces the band-limited inverse-Fourier pair-correlation formula on `[-1 + δ, 1 - δ]`.

## Main declarations

* `RiemannZeta.PairCorrelation.montgomeryFormFactor`,
  `RiemannZeta.PairCorrelation.montgomeryFormFactor_def`,
  `RiemannZeta.PairCorrelation.ofReal_montgomeryFormFactor`,
  `RiemannZeta.PairCorrelation.montgomeryFormFactor_eq_sum_cos`,
  `RiemannZeta.PairCorrelation.montgomeryFormFactor_neg`,
  `RiemannZeta.PairCorrelation.montgomeryFormFactor_of_nonpos`,
  `RiemannZeta.PairCorrelation.montgomeryFormFactor_one`,
  `RiemannZeta.PairCorrelation.continuous_montgomeryFormFactor_left`
* `RiemannZeta.PairCorrelation.integral_lorentzian_mul`,
  `RiemannZeta.PairCorrelation.integral_norm_montgomeryZeroSum_sq_eq`,
  `RiemannZeta.PairCorrelation.montgomeryFormFactor_nonneg`
* `RiemannZeta.PairCorrelation.exists_montgomery_form_factor_asymptotic`,
  `RiemannZeta.PairCorrelation.tendsto_montgomeryFormFactor_of_mem_Ioo`
* `RiemannZeta.PairCorrelation.tendsto_montgomery_fourier_pair_sum_real`,
  `RiemannZeta.PairCorrelation.tendsto_montgomery_fourier_pair_sum`
-/

public section

open Complex Real Filter Finset MeasureTheory
open scoped Topology

namespace RiemannZeta.PairCorrelation

/-! ## Section 1: Montgomery's Form Factor and Basic Symmetries -/

/-- Montgomery's pair-correlation form factor `F(α, T)`. -/
noncomputable def montgomeryFormFactor (α T : ℝ) : ℝ :=
  (T * logScale T)⁻¹ * (∑ ρ ∈ zetaZerosIoc T, ∑ ρ' ∈ zetaZerosIoc T,
    (zeroMultiplicity ρ : ℂ) * (zeroMultiplicity ρ' : ℂ) *
      (T : ℂ) ^ (((α * (ρ.im - ρ'.im) : ℝ) : ℂ) * Complex.I) *
      (4 / (4 + ((ρ.im - ρ'.im : ℝ) : ℂ) ^ 2))).re

/-- Definitional unfolding of `montgomeryFormFactor`. -/
theorem montgomeryFormFactor_def (α T : ℝ) :
    montgomeryFormFactor α T =
      (T * logScale T)⁻¹ *
        (∑ ρ ∈ zetaZerosIoc T, ∑ ρ' ∈ zetaZerosIoc T,
          (zeroMultiplicity ρ : ℂ) * (zeroMultiplicity ρ' : ℂ) *
            (T : ℂ) ^ (((α * (ρ.im - ρ'.im) : ℝ) : ℂ) * Complex.I) *
            (4 / (4 + ((ρ.im - ρ'.im : ℝ) : ℂ) ^ 2))).re := by rfl

private lemma cpow_ofReal_mul_I_of_pos {x : ℝ} (hx : 0 < x) (θ : ℝ) :
    (x : ℂ) ^ ((θ : ℂ) * Complex.I) = Complex.exp (((θ * Real.log x : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), ← Complex.ofReal_log hx.le]
  congr 1; push_cast; ring

private lemma formFactorSummand_eq_of_pos {T : ℝ} (hT : 0 < T) (α : ℝ) (ρ ρ' : ℂ) :
    (zeroMultiplicity ρ : ℂ) * (zeroMultiplicity ρ' : ℂ) *
        (T : ℂ) ^ (((α * (ρ.im - ρ'.im) : ℝ) : ℂ) * Complex.I) *
        (4 / (4 + ((ρ.im - ρ'.im : ℝ) : ℂ) ^ 2)) =
      (((zeroMultiplicity ρ : ℝ) * (zeroMultiplicity ρ' : ℝ) *
        (4 / (4 + (ρ.im - ρ'.im) ^ 2)) : ℝ) : ℂ) *
        Complex.exp (((α * (ρ.im - ρ'.im) * Real.log T : ℝ) : ℂ) * Complex.I) := by
  rw [cpow_ofReal_mul_I_of_pos hT]; push_cast; ring

/-- The complex double sum defining `montgomeryFormFactor α T` is purely real for all `α, T : ℝ`. -/
theorem ofReal_montgomeryFormFactor (α T : ℝ) :
    (montgomeryFormFactor α T : ℂ) =
      ((T * logScale T : ℂ))⁻¹ *
        ∑ ρ ∈ zetaZerosIoc T, ∑ ρ' ∈ zetaZerosIoc T,
          (zeroMultiplicity ρ : ℂ) * (zeroMultiplicity ρ' : ℂ) *
            (T : ℂ) ^ (((α * (ρ.im - ρ'.im) : ℝ) : ℂ) * Complex.I) *
            (4 / (4 + ((ρ.im - ρ'.im : ℝ) : ℂ) ^ 2)) := by
  rcases le_or_gt T 0 with hT | hT
  · rw [montgomeryFormFactor_def, zetaZerosIoc_eq_empty_of_nonpos hT]; simp
  · rw [montgomeryFormFactor_def, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_mul]
    congr 1; set S : ℂ := ∑ ρ ∈ zetaZerosIoc T, ∑ ρ' ∈ zetaZerosIoc T,
      (zeroMultiplicity ρ : ℂ) * (zeroMultiplicity ρ' : ℂ) *
        (T : ℂ) ^ (((α * (ρ.im - ρ'.im) : ℝ) : ℂ) * Complex.I) *
        (4 / (4 + ((ρ.im - ρ'.im : ℝ) : ℂ) ^ 2))
    suffices him : S.im = 0 from Complex.ext (by simp) ((Complex.ofReal_im S.re).trans him.symm)
    have him_eq : S.im = ∑ ρ ∈ zetaZerosIoc T, ∑ ρ' ∈ zetaZerosIoc T,
        (zeroMultiplicity ρ : ℝ) * (zeroMultiplicity ρ' : ℝ) *
          (4 / (4 + (ρ.im - ρ'.im) ^ 2)) * Real.sin (α * (ρ.im - ρ'.im) * Real.log T) := by
      dsimp only [S]; rw [Complex.im_sum]; refine sum_congr rfl fun ρ _ ↦ ?_
      rw [Complex.im_sum]; refine sum_congr rfl fun ρ' _ ↦ ?_
      rw [formFactorSummand_eq_of_pos hT, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
    have hswap : S.im = -S.im := by
      rw [him_eq]; conv_lhs => rw [Finset.sum_comm]
      rw [← sum_neg_distrib]; refine sum_congr rfl fun ρ _ ↦ ?_
      rw [← sum_neg_distrib]; refine sum_congr rfl fun ρ' _ ↦ ?_
      rw [show α * (ρ'.im - ρ.im) * Real.log T = -(α * (ρ.im - ρ'.im) * Real.log T) by ring,
        Real.sin_neg, show (ρ'.im - ρ.im) ^ 2 = (ρ.im - ρ'.im) ^ 2 by ring]; ring
    linarith

/-- Cosine-series representation of `montgomeryFormFactor α T`. -/
theorem montgomeryFormFactor_eq_sum_cos (α T : ℝ) :
    montgomeryFormFactor α T =
      (T * logScale T)⁻¹ *
        ∑ ρ ∈ zetaZerosIoc T, ∑ ρ' ∈ zetaZerosIoc T,
          (zeroMultiplicity ρ : ℝ) * (zeroMultiplicity ρ' : ℝ) *
            Real.cos (α * (ρ.im - ρ'.im) * Real.log T) *
            (4 / (4 + (ρ.im - ρ'.im) ^ 2)) := by
  rcases le_or_gt T 0 with hT | hT
  · rw [montgomeryFormFactor_def, zetaZerosIoc_eq_empty_of_nonpos hT]; simp
  · rw [montgomeryFormFactor_def]; congr 1
    rw [Complex.re_sum]; refine sum_congr rfl fun ρ _ ↦ ?_
    rw [Complex.re_sum]; refine sum_congr rfl fun ρ' _ ↦ ?_
    rw [formFactorSummand_eq_of_pos hT, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]; ring

/-- `montgomeryFormFactor` is an even function of `α`. -/
@[simp, grind =]
theorem montgomeryFormFactor_neg (α T : ℝ) :
    montgomeryFormFactor (-α) T = montgomeryFormFactor α T := by
  rw [montgomeryFormFactor_eq_sum_cos, montgomeryFormFactor_eq_sum_cos]
  congr 1; refine sum_congr rfl fun ρ _ ↦ sum_congr rfl fun ρ' _ ↦ ?_
  rw [show -α * (ρ.im - ρ'.im) * Real.log T = -(α * (ρ.im - ρ'.im) * Real.log T) by ring,
    Real.cos_neg]

/-- `montgomeryFormFactor α T` vanishes when `T ≤ 0`. -/
@[simp, grind =]
theorem montgomeryFormFactor_of_nonpos {T : ℝ} (hT : T ≤ 0) (α : ℝ) :
    montgomeryFormFactor α T = 0 := by
  rw [montgomeryFormFactor_def, zetaZerosIoc_eq_empty_of_nonpos hT]; simp

/-- `montgomeryFormFactor α 1` vanishes at `T = 1` since `logScale 1 = 0`. -/
@[simp, grind =]
theorem montgomeryFormFactor_one (α : ℝ) : montgomeryFormFactor α 1 = 0 := by
  simp [montgomeryFormFactor_def, logScale_def]

/-- Continuity of `α ↦ montgomeryFormFactor α T` for every `T : ℝ`. -/
theorem continuous_montgomeryFormFactor_left (T : ℝ) :
    Continuous (fun α : ℝ ↦ montgomeryFormFactor α T) := by
  simp_rw [montgomeryFormFactor_eq_sum_cos]
  exact continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
    continuous_finsetSum _ fun _ _ ↦ by fun_prop)

/-! ## Section 2: Lorentzian Convolution and Global `L^2(ℝ)` Identity -/

private lemma integrable_lorentzian_mul (a b : ℝ) :
    Integrable (fun t : ℝ ↦ (2 / (1 + (t - a) ^ 2)) * (2 / (1 + (t - b) ^ 2))) volume := by
  refine ((integrable_inv_one_add_sq.comp_sub_right b).const_mul 4).mono'
    (by fun_prop) (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hle : 2 / (1 + (t - a) ^ 2) ≤ 2 := div_le_self zero_le_two (by linarith [sq_nonneg (t - a)])
  exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq (by ring)

private lemma tendsto_div_one_add_sq_atTop :
    Tendsto (fun u : ℝ ↦ u / (1 + u ^ 2)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity), inv_mul_eq_div,
    le_div_iff₀ hu]; nlinarith

private lemma tendsto_div_one_add_sq_atBot :
    Tendsto (fun u : ℝ ↦ u / (1 + u ^ 2)) atBot (𝓝 0) := by
  have h := (tendsto_div_one_add_sq_atTop.comp tendsto_neg_atBot_atTop).neg
  rw [neg_zero] at h; exact h.congr fun u ↦ by dsimp only [Function.comp_apply]; ring

private lemma tendsto_log_ratio_lorentzian (d : ℝ) {l : Filter ℝ}
    (hl : Tendsto (fun u : ℝ ↦ u / (1 + u ^ 2)) l (𝓝 0))
    (hsq : Tendsto (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) l (𝓝 0)) :
    Tendsto (fun u : ℝ ↦ Real.log (1 + u ^ 2) - Real.log (1 + (u - d) ^ 2)) l (𝓝 0) := by
  have hrat : Tendsto (fun u : ℝ ↦ (1 + (u - d) ^ 2) / (1 + u ^ 2)) l (𝓝 1) := by
    have hsub := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hl.const_mul (2 * d))).add
      (hsq.const_mul (d ^ 2))
    rw [show (1 : ℝ) - 2 * d * 0 + d ^ 2 * 0 = 1 by ring] at hsub
    exact hsub.congr fun u ↦ by
      have hp : (1 : ℝ) + u ^ 2 ≠ 0 := by positivity
      field_simp [hp]; ring
  have h1 := ((Real.continuousAt_log one_ne_zero).tendsto.comp hrat).neg
  rw [Real.log_one, neg_zero] at h1
  exact h1.congr fun u ↦ by
    dsimp only [Function.comp_apply]; rw [Real.log_div (by positivity) (by positivity)]; ring

/-- Exact Lorentzian convolution formula on `ℝ`. -/
theorem integral_lorentzian_mul (a b : ℝ) :
    ∫ t : ℝ, (2 / (1 + (t - a) ^ 2)) * (2 / (1 + (t - b) ^ 2)) =
      2 * Real.pi * (4 / (4 + (a - b) ^ 2)) := by
  set d : ℝ := a - b
  have htrans : (∫ t : ℝ, (2 / (1 + (t - a) ^ 2)) * (2 / (1 + (t - b) ^ 2))) =
      ∫ u : ℝ, (2 / (1 + (u - d) ^ 2)) * (2 / (1 + u ^ 2)) :=
    (integral_congr_ae (Eventually.of_forall fun t ↦ by
      rw [show t - a = t - b - d by dsimp [d]; ring])).trans
      (integral_sub_right_eq_self (μ := volume) _ b)
  have hint_d : Integrable (fun u : ℝ ↦ (2 / (1 + (u - d) ^ 2)) * (2 / (1 + u ^ 2))) volume := by
    simpa only [sub_zero] using integrable_lorentzian_mul d 0
  rw [htrans]
  have hat_top := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hat_bot := Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
  rcases eq_or_ne d 0 with hd0 | hd_ne
  · rw [hd0] at hint_d ⊢; simp only [sub_zero] at hint_d ⊢
    rw [show 2 * Real.pi * (4 / (4 + (0 : ℝ) ^ 2)) = 2 * Real.pi by ring]
    let F₀ : ℝ → ℝ := fun u ↦ 2 * Real.arctan u + 2 * (u / (1 + u ^ 2))
    have hderiv : ∀ u : ℝ, HasDerivAt F₀ ((2 / (1 + u ^ 2)) * (2 / (1 + u ^ 2))) u := fun u ↦ by
      have hd_sq : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u).const_add 1
      refine (((Real.hasDerivAt_arctan u).const_mul 2).add
        (((hasDerivAt_id u).div hd_sq (by positivity)).const_mul 2)).congr_deriv ?_
      have hpos : (1 : ℝ) + u ^ 2 ≠ 0 := by positivity
      dsimp only [id_eq]; field_simp [hpos]; ring
    have htop : Tendsto F₀ atTop (𝓝 Real.pi) := by
      have h := (hat_top.const_mul 2).add (tendsto_div_one_add_sq_atTop.const_mul 2)
      rwa [show 2 * (Real.pi / 2) + 2 * (0 : ℝ) = Real.pi by ring] at h
    have hbot : Tendsto F₀ atBot (𝓝 (-Real.pi)) := by
      have h := (hat_bot.const_mul 2).add (tendsto_div_one_add_sq_atBot.const_mul 2)
      rwa [show 2 * -(Real.pi / 2) + 2 * (0 : ℝ) = -Real.pi by ring] at h
    rw [integral_of_hasDerivAt_of_tendsto hderiv hint_d hbot htop]; ring
  · let F : ℝ → ℝ := fun u ↦ (4 / (4 + d ^ 2)) * (Real.arctan (u - d) + Real.arctan u +
      d⁻¹ * (Real.log (1 + u ^ 2) - Real.log (1 + (u - d) ^ 2)))
    have hderiv : ∀ u : ℝ, HasDerivAt F ((2 / (1 + (u - d) ^ 2)) * (2 / (1 + u ^ 2))) u :=
      fun u ↦ by
        have hd_sub : HasDerivAt (fun x : ℝ ↦ x - d) 1 u := (hasDerivAt_id u).sub_const d
        have hd_at1 : HasDerivAt (fun x : ℝ ↦ Real.arctan (x - d)) (1 / (1 + (u - d) ^ 2)) u := by
          have h := (Real.hasDerivAt_arctan (u - d)).comp u hd_sub; rwa [mul_one] at h
        have hd_l1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x ^ 2)) (2 * u / (1 + u ^ 2)) u := by
          have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * u) u := by
            simpa using (hasDerivAt_pow 2 u).const_add 1
          exact (h1.log (by positivity)).congr_deriv (by ring)
        have hd_l2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + (x - d) ^ 2))
            (2 * (u - d) / (1 + (u - d) ^ 2)) u := by
          have h1 : HasDerivAt (fun x : ℝ ↦ 1 + (x - d) ^ 2) (2 * (u - d)) u := by
            simpa using (hd_sub.pow 2).const_add 1
          exact (h1.log (by positivity)).congr_deriv (by ring)
        refine (((hd_at1.add (Real.hasDerivAt_arctan u)).add
          ((hd_l1.sub hd_l2).const_mul d⁻¹)).const_mul (4 / (4 + d ^ 2))).congr_deriv ?_
        have hp1 : (1 : ℝ) + (u - d) ^ 2 ≠ 0 := by positivity
        have hp2 : (1 : ℝ) + u ^ 2 ≠ 0 := by positivity
        have hp3 : (4 : ℝ) + d ^ 2 ≠ 0 := by positivity
        field_simp [hp1, hp2, hp3, hd_ne]; ring
    have hsq_top : Tendsto (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    have hsq_bot : Tendsto (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) atBot (𝓝 0) :=
      (hsq_top.comp tendsto_neg_atBot_atTop).congr fun u ↦ by dsimp; rw [neg_sq]
    have hsub_top : Tendsto (fun u : ℝ ↦ u - d) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-d) tendsto_id).congr fun _ ↦ (sub_eq_add_neg _ _).symm
    have hsub_bot : Tendsto (fun u : ℝ ↦ u - d) atBot atBot :=
      (tendsto_atBot_add_const_right atBot (-d) tendsto_id).congr fun _ ↦ (sub_eq_add_neg _ _).symm
    have htop : Tendsto F atTop (𝓝 ((4 / (4 + d ^ 2)) * Real.pi)) := by
      have h1 := (((hat_top.comp hsub_top).add hat_top).add
        ((tendsto_log_ratio_lorentzian d tendsto_div_one_add_sq_atTop hsq_top).const_mul
          d⁻¹)).const_mul (4 / (4 + d ^ 2))
      rwa [show Real.pi / 2 + Real.pi / 2 + d⁻¹ * (0 : ℝ) = Real.pi by ring] at h1
    have hbot : Tendsto F atBot (𝓝 ((4 / (4 + d ^ 2)) * (-Real.pi))) := by
      have h1 := (((hat_bot.comp hsub_bot).add hat_bot).add
        ((tendsto_log_ratio_lorentzian d tendsto_div_one_add_sq_atBot hsq_bot).const_mul
          d⁻¹)).const_mul (4 / (4 + d ^ 2))
      rwa [show -(Real.pi / 2) + -(Real.pi / 2) + d⁻¹ * (0 : ℝ) = -Real.pi by ring] at h1
    rw [integral_of_hasDerivAt_of_tendsto hderiv hint_d hbot htop]; ring

/-- Global `L^2(ℝ)` Plancherel/convolution identity relating `montgomeryZeroSum` and
`montgomeryFormFactor` for `1 < T`. -/
theorem integral_norm_montgomeryZeroSum_sq_eq {T : ℝ} (hT : 1 < T) (α : ℝ) :
    ∫ t : ℝ, ‖montgomeryZeroSum T (T ^ α) t‖ ^ 2 =
      2 * Real.pi * (T * logScale T) * montgomeryFormFactor α T := by
  have hT_pos : 0 < T := by linarith
  have hx_pos : 0 < T ^ α := Real.rpow_pos_of_pos hT_pos α
  have hTL_ne : T * logScale T ≠ 0 := (mul_pos hT_pos (logScale_pos hT)).ne'
  have hnorm_eq : ∀ t : ℝ, ‖montgomeryZeroSum T (T ^ α) t‖ ^ 2 =
      ∑ ρ ∈ zetaZerosIoc T, ∑ ρ' ∈ zetaZerosIoc T,
        ((zeroMultiplicity ρ : ℝ) * (zeroMultiplicity ρ' : ℝ) *
          Real.cos (α * (ρ.im - ρ'.im) * Real.log T)) *
          ((2 / (1 + (t - ρ.im) ^ 2)) * (2 / (1 + (t - ρ'.im) ^ 2))) := fun t ↦ by
    have hZ : montgomeryZeroSum T (T ^ α) t = ∑ ρ ∈ zetaZerosIoc T,
        (((zeroMultiplicity ρ : ℝ) * (2 / (1 + (t - ρ.im) ^ 2)) : ℝ) : ℂ) *
          Complex.exp (((α * (ρ.im - t) * Real.log T : ℝ) : ℂ) * Complex.I) := by
      rw [montgomeryZeroSum_def]; refine sum_congr rfl fun ρ _ ↦ ?_
      rw [cpow_ofReal_mul_I_of_pos hx_pos, Real.log_rpow hT_pos,
        show α * (ρ.im - t) * Real.log T = (ρ.im - t) * (α * Real.log T) by ring]
      push_cast; ring
    have hre := congrArg Complex.re (show (((‖montgomeryZeroSum T (T ^ α) t‖ ^ 2 : ℝ)) : ℂ) =
        montgomeryZeroSum T (T ^ α) t * star (montgomeryZeroSum T (T ^ α) t) by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq])
    rw [Complex.ofReal_re] at hre
    rw [hre, hZ, Complex.star_def, map_sum, sum_mul, Complex.re_sum]
    refine sum_congr rfl fun ρ _ ↦ ?_
    rw [mul_sum, Complex.re_sum]; refine sum_congr rfl fun ρ' _ ↦ ?_
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, mul_neg]
    have hexp : Complex.exp (((α * (ρ.im - t) * Real.log T : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((α * (ρ'.im - t) * Real.log T : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (((α * (ρ.im - ρ'.im) * Real.log T : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [show ∀ a b c d : ℂ, (a * b) * (c * d) = (a * c) * (b * d) by intros; ring, hexp,
      ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]; ring
  simp_rw [hnorm_eq]
  rw [integral_finsetSum _ fun ρ _ ↦ integrable_finsetSum _ fun ρ' _ ↦
    (integrable_lorentzian_mul ρ.im ρ'.im).const_mul _]
  have hinner : ∀ ρ ∈ zetaZerosIoc T,
      (∫ t : ℝ, ∑ ρ' ∈ zetaZerosIoc T,
        ((zeroMultiplicity ρ : ℝ) * (zeroMultiplicity ρ' : ℝ) *
          Real.cos (α * (ρ.im - ρ'.im) * Real.log T)) *
          ((2 / (1 + (t - ρ.im) ^ 2)) * (2 / (1 + (t - ρ'.im) ^ 2)))) =
      2 * Real.pi * ∑ ρ' ∈ zetaZerosIoc T,
        (zeroMultiplicity ρ : ℝ) * (zeroMultiplicity ρ' : ℝ) *
          Real.cos (α * (ρ.im - ρ'.im) * Real.log T) * (4 / (4 + (ρ.im - ρ'.im) ^ 2)) :=
    fun ρ _ ↦ by
      rw [integral_finsetSum _ fun ρ' _ ↦ (integrable_lorentzian_mul ρ.im ρ'.im).const_mul _,
        mul_sum]
      exact sum_congr rfl fun ρ' _ ↦ by rw [integral_const_mul, integral_lorentzian_mul]; ring
  rw [sum_congr rfl hinner, ← mul_sum, montgomeryFormFactor_eq_sum_cos,
    mul_assoc (2 * Real.pi), mul_inv_cancel_left₀ hTL_ne]

/-- Nonnegativity of `montgomeryFormFactor α T` for `1 < T` and all `α : ℝ`. -/
theorem montgomeryFormFactor_nonneg {T : ℝ} (hT : 1 < T) (α : ℝ) :
    0 ≤ montgomeryFormFactor α T := by
  have hpos : 0 < 2 * Real.pi * (T * logScale T) :=
    mul_pos (by positivity) (mul_pos (by linarith) (logScale_pos hT))
  have hnn : 0 ≤ ∫ t : ℝ, ‖montgomeryZeroSum T (T ^ α) t‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  rw [integral_norm_montgomeryZeroSum_sq_eq hT α] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

/-! ## Section 3: Montgomery's Form-Factor Asymptotic Theorem -/

private lemma log_le_inv_rpow {y p : ℝ} (hy : 0 < y) (hp : 0 < p) : Real.log y ≤ p⁻¹ * y ^ p := by
  have hle : p * Real.log y ≤ y ^ p := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy p), Real.log_rpow hy p]
  rwa [← le_inv_mul_iff₀ hp] at hle

private lemma tendsto_neg_rpow_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun y : ℝ ↦ y ^ (-p)) atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hp)).congr'
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy; exact (Real.rpow_neg hy p).symm)

private lemma abs_norm_sq_sub_le (z m : ℂ) {ε : ℝ} (hε : 0 < ε) :
    |‖z‖ ^ 2 - ‖m‖ ^ 2| ≤ ε * ‖m‖ ^ 2 + (1 + ε⁻¹) * ‖z - m‖ ^ 2 := by
  set u := ‖z‖; set v := ‖m‖; set e := ‖z - m‖
  have hu : u ≤ v + e := by simpa [u, v, e] using norm_add_le m (z - m)
  have hv : v ≤ u + e := by simpa [u, v, e] using norm_sub_le z (z - m)
  have hamgm : 2 * v * e ≤ ε * v ^ 2 + ε⁻¹ * e ^ 2 := by
    have hsq : 0 ≤ (ε * v - e) ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
    have heq : (ε * v - e) ^ 2 / ε = ε * v ^ 2 - 2 * v * e + ε⁻¹ * e ^ 2 := by
      field_simp [hε.ne']; ring
    linarith
  rw [abs_le]; constructor
  · rcases le_or_gt v u with hvu | huv
    · linarith [pow_le_pow_left₀ (norm_nonneg m) hvu 2,
        (by positivity : 0 ≤ ε * v ^ 2 + (1 + ε⁻¹) * e ^ 2)]
    · have : v ^ 2 - u ^ 2 ≤ e * (2 * v) := by nlinarith [norm_nonneg z, norm_nonneg m]
      nlinarith [sq_nonneg e]
  · nlinarith [pow_le_pow_left₀ (norm_nonneg _) hu 2]

private lemma exists_abs_montgomeryFormFactor_sub_main_le (hRH : RiemannHypothesis) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ r₁ r₂ : ℝ → ℝ,
      Tendsto r₁ atTop (𝓝 0) ∧ Tendsto r₂ atTop (𝓝 0) ∧
      (∀ T : ℝ, 10 ≤ T → 0 < r₁ T ∧ 0 < r₂ T) ∧
      ∀ T : ℝ, 10 ≤ T → ∀ α ∈ Set.Icc (0 : ℝ) (1 - δ),
        |montgomeryFormFactor α T - (T ^ (-2 * α) * Real.log T + α)| ≤
          r₁ T * (T ^ (-2 * α) * Real.log T) + r₂ T := by
  obtain ⟨C_tail, hC_tail, htail⟩ :=
    exists_abs_integral_norm_montgomeryZeroSum_sq_sub_intervalIntegral_le
  obtain ⟨C_E, hC_E, hE_div⟩ := exists_montgomery_explicit_l2_div_bound hRH hδ0 hδ1
  obtain ⟨e_M, he_M_lim, he_M_nn, hIM_main⟩ :=
    exists_integral_norm_montgomeryExplicitMain_sq_sub_le hRH hδ0 hδ1
  let r₁ : ℝ → ℝ := fun T ↦ 4 * (Real.log T) ^ (-(1 : ℝ)) +
    5 * (Real.log T) ^ (-(1 / 3 : ℝ)) + 2 * C_E * (Real.log T) ^ (-(5 / 3 : ℝ)) + T ^ (-(1 : ℝ))
  let r₂ : ℝ → ℝ := fun T ↦ e_M T + (Real.log T) ^ (-(1 / 3 : ℝ)) * (1 + e_M T) +
    2 * C_E * T ^ (-min δ (1 / 2)) + 2 * C_tail * T ^ (-(1 / 2 : ℝ)) + T ^ (-(1 : ℝ))
  have hlog_neg : ∀ p : ℝ, 0 < p → Tendsto (fun T : ℝ ↦ (Real.log T) ^ (-p)) atTop (𝓝 0) :=
    fun p hp ↦ (tendsto_neg_rpow_zero hp).comp Real.tendsto_log_atTop
  have hr₁_lim : Tendsto r₁ atTop (𝓝 0) := by
    simpa [r₁] using ((((hlog_neg 1 one_pos).const_mul 4).add
      ((hlog_neg (1 / 3) (by norm_num)).const_mul 5)).add
      ((hlog_neg (5 / 3) (by norm_num)).const_mul (2 * C_E))).add (tendsto_neg_rpow_zero one_pos)
  have hr₂_lim : Tendsto r₂ atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦ (Real.log T) ^ (-(1 / 3 : ℝ)) * (1 + e_M T)) atTop (𝓝 0) := by
      simpa using (hlog_neg (1 / 3) (by norm_num)).mul (tendsto_const_nhds.add he_M_lim)
    simpa [r₂] using (((he_M_lim.add h1).add
      ((tendsto_neg_rpow_zero (lt_min hδ0 (by norm_num : (0 : ℝ) < 1 / 2))).const_mul
        (2 * C_E))).add ((tendsto_neg_rpow_zero (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
        (2 * C_tail))).add (tendsto_neg_rpow_zero one_pos)
  have hr_pos : ∀ T : ℝ, 10 ≤ T → 0 < r₁ T ∧ 0 < r₂ T := fun T hT ↦ by
    have := Real.log_pos (by linarith : (1 : ℝ) < T)
    have := he_M_nn T hT
    dsimp only [r₁, r₂]; exact ⟨by positivity, by positivity⟩
  refine ⟨r₁, r₂, hr₁_lim, hr₂_lim, hr_pos, fun T hT α hα ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hlog_ge1 : 1 ≤ Real.log T :=
    (Real.le_log_iff_exp_le hT_pos).mpr (by linarith [Real.exp_one_lt_d9])
  have hlog_pos : 0 < Real.log T := by linarith
  have hTL_eq : 2 * Real.pi * (T * logScale T) = T * Real.log T := by
    rw [logScale_def]; field_simp [Real.pi_pos.ne']
  set x : ℝ := T ^ α
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hT_pos α
  set I_Z : ℝ := (T * Real.log T)⁻¹ * ∫ t in (0 : ℝ)..T, ‖montgomeryZeroSum T x t‖ ^ 2
  set I_M : ℝ := (T * Real.log T)⁻¹ * ∫ t in (0 : ℝ)..T, ‖montgomeryExplicitMain x t‖ ^ 2
  set I_E : ℝ := (T * Real.log T)⁻¹ *
    ∫ t in (0 : ℝ)..T, ‖montgomeryZeroSum T x t - montgomeryExplicitMain x t‖ ^ 2
  have hF_sub_IZ : |montgomeryFormFactor α T - I_Z| ≤ 2 * C_tail * T ^ (-(1 / 2 : ℝ)) := by
    have hF_eq : montgomeryFormFactor α T =
        (T * Real.log T)⁻¹ * ∫ t : ℝ, ‖montgomeryZeroSum T x t‖ ^ 2 := by
      have h := integral_norm_montgomeryZeroSum_sq_eq hT1 α
      rw [hTL_eq] at h; field_simp [hT_pos.ne', hlog_pos.ne']; linarith
    rw [hF_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
    have hlog_sqrt : Real.log T ≤ 2 * T ^ (1 / 2 : ℝ) :=
      (log_le_inv_rpow hT_pos (p := 1 / 2) (by norm_num)).trans_eq (by ring)
    refine ((mul_le_mul_of_nonneg_left (htail T (by linarith) x hx_pos)
      (by positivity)).trans_eq (show (T * Real.log T)⁻¹ * (C_tail * (Real.log T) ^ 2) =
        C_tail * (Real.log T * T⁻¹) by field_simp [hT_pos.ne', hlog_pos.ne'])).trans ?_
    rw [← Real.rpow_neg_one T]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog_sqrt (by positivity))
      hC_tail.le).trans_eq (by
        rw [show C_tail * (2 * T ^ (1 / 2 : ℝ) * T ^ (-(1 : ℝ))) =
          2 * C_tail * (T ^ (1 / 2 : ℝ) * T ^ (-(1 : ℝ))) by ring, ← Real.rpow_add hT_pos]
        congr 2; norm_num)
  have hIM_err : |I_M - (T ^ (-2 * α) * Real.log T + α)| ≤
      4 * (Real.log T) ^ (-(1 : ℝ)) * (T ^ (-2 * α) * Real.log T) + e_M T :=
    hIM_main T hT α hα
  set ε : ℝ := (Real.log T) ^ (-(1 / 3 : ℝ))
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hlog_pos _
  have hIZ_sub_IM : |I_Z - I_M| ≤ ε * I_M + (1 + ε⁻¹) * I_E := by
    have hiZ : IntervalIntegrable (fun t : ℝ ↦ ‖montgomeryZeroSum T x t‖ ^ 2) volume 0 T :=
      ((continuous_montgomeryZeroSum T hx_pos).norm.pow 2).intervalIntegrable 0 T
    have hiM := intervalIntegrable_norm_montgomeryExplicitMain_sq hT_pos.le hx_pos
    have hiE := intervalIntegrable_montgomeryExplicitError_sq hT_pos.le hx_pos
    dsimp only [I_Z, I_M, I_E]
    rw [← mul_sub, ← intervalIntegral.integral_sub hiZ hiM, abs_mul, abs_of_pos (by positivity)]
    have hint := (intervalIntegral.abs_integral_le_integral_abs hT_pos.le).trans
      (intervalIntegral.integral_mono_on hT_pos.le (hiZ.sub hiM).abs
        ((hiM.const_mul ε).add (hiE.const_mul (1 + ε⁻¹)))
        fun t _ ↦ abs_norm_sq_sub_le _ _ hε_pos)
    rw [intervalIntegral.integral_add (hiM.const_mul ε) (hiE.const_mul (1 + ε⁻¹)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
    exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq (by ring)
  have hIM_ub : I_M ≤ 5 * (T ^ (-2 * α) * Real.log T) + (1 + e_M T) := by
    have h4_le : 4 * (Real.log T) ^ (-(1 : ℝ)) ≤ 4 := by
      rw [Real.rpow_neg_one]
      exact mul_le_of_le_one_right (by norm_num) (inv_le_one_of_one_le₀ hlog_ge1)
    linarith [(le_abs_self _).trans hIM_err, mul_le_mul_of_nonneg_right h4_le
      (mul_nonneg (Real.rpow_nonneg hT_pos.le (-2 * α)) hlog_pos.le), hα.2]
  have hIE_bd : (1 + ε⁻¹) * I_E ≤
      2 * C_E * (Real.log T) ^ (-(5 / 3 : ℝ)) * (T ^ (-2 * α) * Real.log T) +
        2 * C_E * T ^ (-min δ (1 / 2)) := by
    have hε_inv : 1 + ε⁻¹ ≤ 2 * (Real.log T) ^ (1 / 3 : ℝ) := by
      dsimp only [ε]; rw [← Real.rpow_neg hlog_pos.le, neg_neg]
      linarith [Real.one_le_rpow hlog_ge1 (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    have hIE_le : I_E ≤ C_E * ((T ^ (-2 * α) + T ^ (-min δ (1 / 2))) / Real.log T) :=
      (mul_le_mul_of_nonneg_right (by
        rw [← hTL_eq, one_div]; exact inv_anti₀ (mul_pos hT_pos (logScale_pos hT1))
          (le_mul_of_one_le_left (mul_nonneg hT_pos.le (logScale_pos hT1).le)
            (by linarith [Real.two_le_pi])))
        (intervalIntegral.integral_nonneg hT_pos.le fun _ _ ↦ sq_nonneg _)).trans
        (hE_div T hT α hα)
    have hprod := mul_le_mul hε_inv hIE_le (mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hT_pos.le fun _ _ ↦ sq_nonneg _)) (by positivity)
    have hp1 : (Real.log T) ^ (1 / 3 : ℝ) * (T ^ (-2 * α) / Real.log T) =
        (Real.log T) ^ (-(5 / 3 : ℝ)) * (T ^ (-2 * α) * Real.log T) := by
      have hlog_eq : (Real.log T) ^ (1 / 3 : ℝ) * (Real.log T)⁻¹ =
          (Real.log T) ^ (-(5 / 3 : ℝ)) * Real.log T := by
        rw [← Real.rpow_neg_one (Real.log T), ← Real.rpow_add hlog_pos,
          show (1 / 3 : ℝ) + -1 = -(5 / 3 : ℝ) + 1 by norm_num, Real.rpow_add hlog_pos,
          Real.rpow_one]
      rw [show (Real.log T) ^ (1 / 3 : ℝ) * (T ^ (-2 * α) / Real.log T) =
        ((Real.log T) ^ (1 / 3 : ℝ) * (Real.log T)⁻¹) * T ^ (-2 * α) by ring, hlog_eq]; ring
    have hp2 : (Real.log T) ^ (1 / 3 : ℝ) * (T ^ (-min δ (1 / 2)) / Real.log T) ≤
        T ^ (-min δ (1 / 2)) := by
      rw [mul_div_left_comm]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hlog_pos).mpr
        ((Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans_eq
          (Real.rpow_one _)))
    refine (hprod.trans_eq (show 2 * (Real.log T) ^ (1 / 3 : ℝ) *
        (C_E * ((T ^ (-2 * α) + T ^ (-min δ (1 / 2))) / Real.log T)) =
      2 * C_E * ((Real.log T) ^ (1 / 3 : ℝ) * (T ^ (-2 * α) / Real.log T) +
        (Real.log T) ^ (1 / 3 : ℝ) * (T ^ (-min δ (1 / 2)) / Real.log T)) by ring)).trans ?_
    rw [hp1]; nlinarith [hp2]
  have htri_all : |montgomeryFormFactor α T - (T ^ (-2 * α) * Real.log T + α)| ≤
      |montgomeryFormFactor α T - I_Z| + |I_Z - I_M| + |I_M - (T ^ (-2 * α) * Real.log T + α)| := by
    rw [show montgomeryFormFactor α T - (T ^ (-2 * α) * Real.log T + α) =
      (montgomeryFormFactor α T - I_Z) + (I_Z - I_M) + (I_M - (T ^ (-2 * α) * Real.log T + α))
      by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hε_IM := mul_le_mul_of_nonneg_left hIM_ub hε_pos.le
  have hpos1 : 0 ≤ T ^ (-(1 : ℝ)) * (T ^ (-2 * α) * Real.log T) := by positivity
  have hpos2 : 0 ≤ T ^ (-(1 : ℝ)) := by positivity
  dsimp only [r₁, r₂, ε] at hε_IM ⊢; linarith

private lemma exists_montgomery_form_factor_uniform_error (hRH : RiemannHypothesis) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ η₁ η₂ : ℝ → ℝ → ℝ, ∃ r₁ r₂ : ℝ → ℝ,
      Tendsto r₁ atTop (𝓝 0) ∧ Tendsto r₂ atTop (𝓝 0) ∧
      (∀ T : ℝ, 1 < T → Continuous (fun α : ℝ ↦ η₁ α T) ∧ Continuous (fun α : ℝ ↦ η₂ α T)) ∧
      (∀ T : ℝ, 10 ≤ T → ∀ α ∈ Set.Icc (0 : ℝ) (1 - δ), |η₁ α T| ≤ r₁ T ∧ |η₂ α T| ≤ r₂ T) ∧
      (∀ T : ℝ, 1 < T → ∀ α ∈ Set.Icc (0 : ℝ) (1 - δ),
        montgomeryFormFactor α T = (1 + η₁ α T) * T ^ (-2 * α) * Real.log T + α + η₂ α T) := by
  obtain ⟨r₁, r₂, hr₁_lim, hr₂_lim, hr_pos, hΔ_bd⟩ :=
    exists_abs_montgomeryFormFactor_sub_main_le hRH hδ0 hδ1
  let Δ : ℝ → ℝ → ℝ := fun α T ↦ montgomeryFormFactor α T - (T ^ (-2 * α) * Real.log T + α)
  let D : ℝ → ℝ → ℝ := fun α T ↦ r₁ T * (T ^ (-2 * α) * Real.log T) + r₂ T
  let η₁ : ℝ → ℝ → ℝ := fun α T ↦ if 10 ≤ T then Δ α T * r₁ T / D α T else 0
  let η₂ : ℝ → ℝ → ℝ := fun α T ↦ if 10 ≤ T then Δ α T * r₂ T / D α T else Δ α T
  have hD_pos : ∀ T : ℝ, 10 ≤ T → ∀ α : ℝ, 0 < D α T := fun T hT α ↦ by
    have hlog := Real.log_pos (by linarith : (1 : ℝ) < T)
    have : 0 ≤ T ^ (-2 * α) * Real.log T := mul_nonneg (Real.rpow_nonneg (by linarith) _) hlog.le
    dsimp only [D]; nlinarith [(hr_pos T hT).1, (hr_pos T hT).2]
  refine ⟨η₁, η₂, r₁, r₂, hr₁_lim, hr₂_lim, ?_, ?_, ?_⟩
  · intro T hT1
    have hcont_rpow : Continuous fun α : ℝ ↦ T ^ (-2 * α) :=
      (Real.continuous_const_rpow (by linarith : T ≠ 0)).comp (continuous_const.mul continuous_id)
    have hcont_Δ : Continuous fun α : ℝ ↦ Δ α T :=
      (continuous_montgomeryFormFactor_left T).sub
        ((hcont_rpow.mul continuous_const).add continuous_id)
    by_cases h10 : 10 ≤ T
    · have hcont_D : Continuous fun α : ℝ ↦ D α T :=
        (continuous_const.mul (hcont_rpow.mul continuous_const)).add continuous_const
      simp only [η₁, η₂, h10, ↓reduceIte]
      exact ⟨(hcont_Δ.mul continuous_const).div hcont_D fun α ↦ (hD_pos T h10 α).ne',
        (hcont_Δ.mul continuous_const).div hcont_D fun α ↦ (hD_pos T h10 α).ne'⟩
    · simp only [η₁, η₂, h10, ↓reduceIte]; exact ⟨continuous_const, hcont_Δ⟩
  · intro T hT10 α hα
    have hD := hD_pos T hT10 α
    have hrat : |Δ α T| / D α T ≤ 1 := (div_le_one hD).mpr (hΔ_bd T hT10 α hα)
    simp only [η₁, η₂, hT10, ↓reduceIte]; constructor
    · rw [abs_div, abs_mul, abs_of_pos (hr_pos T hT10).1, abs_of_pos hD, mul_div_right_comm]
      exact mul_le_of_le_one_left (hr_pos T hT10).1.le hrat
    · rw [abs_div, abs_mul, abs_of_pos (hr_pos T hT10).2, abs_of_pos hD, mul_div_right_comm]
      exact mul_le_of_le_one_left (hr_pos T hT10).2.le hrat
  · intro T _ α _
    by_cases h10 : 10 ≤ T
    · simp only [η₁, η₂, h10, ↓reduceIte]
      have hcomb : (Δ α T * r₁ T / D α T) * (T ^ (-2 * α) * Real.log T) +
          Δ α T * r₂ T / D α T = Δ α T :=
        (by ring : _ = Δ α T * D α T / D α T).trans
          (mul_div_cancel_right₀ _ (hD_pos T h10 α).ne')
      dsimp only [Δ] at hcomb ⊢; linarith
    · simp only [η₁, η₂, h10, ↓reduceIte]; dsimp only [Δ]; ring

/-- **Montgomery's Form-Factor Theorem** (H. L. Montgomery, Proc. Sympos. Pure Math., Vol. XXIV,
AMS, 1973, pp. 181–193): assuming `RiemannHypothesis`, for every `δ ∈ (0, 1)` there exist
`η₁, η₂ : ℝ → ℝ → ℝ`, bounded on `[0, 1 - δ]` for each `T > 1` and uniformly `o(1)` on `[0, 1 - δ]`,
such that `F(α, T) = (1 + η₁(α, T)) T^{-2α} log T + α + η₂(α, T)` for all `T > 1` and
`α ∈ [0, 1 - δ]`. -/
theorem exists_montgomery_form_factor_asymptotic (hRH : RiemannHypothesis) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ η₁ η₂ : ℝ → ℝ → ℝ,
      (∀ T : ℝ, 1 < T →
        BddAbove ((fun α : ℝ ↦ |η₁ α T|) '' Set.Icc 0 (1 - δ)) ∧
        BddAbove ((fun α : ℝ ↦ |η₂ α T|) '' Set.Icc 0 (1 - δ))) ∧
      Filter.Tendsto (fun T : ℝ ↦ sSup ((fun α : ℝ ↦ |η₁ α T|) '' Set.Icc 0 (1 - δ)))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun T : ℝ ↦ sSup ((fun α : ℝ ↦ |η₂ α T|) '' Set.Icc 0 (1 - δ)))
        Filter.atTop (nhds 0) ∧
      ∀ T : ℝ, 1 < T → ∀ α ∈ Set.Icc (0 : ℝ) (1 - δ),
        montgomeryFormFactor α T = (1 + η₁ α T) * T ^ (-2 * α) * Real.log T + α + η₂ α T := by
  obtain ⟨η₁, η₂, r₁, r₂, hr₁, hr₂, hcont, hbd, heq⟩ :=
    exists_montgomery_form_factor_uniform_error hRH hδ0 hδ1
  have hsup : ∀ (η : ℝ → ℝ → ℝ) (r : ℝ → ℝ), Tendsto r atTop (𝓝 0) →
      (∀ T : ℝ, 10 ≤ T → ∀ α ∈ Set.Icc (0 : ℝ) (1 - δ), |η α T| ≤ r T) →
      Tendsto (fun T : ℝ ↦ sSup ((fun α : ℝ ↦ |η α T|) '' Set.Icc 0 (1 - δ))) atTop (𝓝 0) := by
    intro η r hr hle
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 - δ) := ⟨le_rfl, by linarith⟩
    have hub : ∀ T : ℝ, 10 ≤ T → ∀ y ∈ (fun α : ℝ ↦ |η α T|) '' Set.Icc 0 (1 - δ), y ≤ r T := by
      rintro T hT _ ⟨α, hα, rfl⟩; exact hle T hT α hα
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr ?_ ?_
    · filter_upwards [eventually_ge_atTop (10 : ℝ)] with T hT
      exact (abs_nonneg (η 0 T)).trans (le_csSup ⟨r T, hub T hT⟩ (Set.mem_image_of_mem _ h0_mem))
    · filter_upwards [eventually_ge_atTop (10 : ℝ)] with T hT
      exact csSup_le ⟨_, Set.mem_image_of_mem _ h0_mem⟩ (hub T hT)
  refine ⟨η₁, η₂, fun T hT ↦ ⟨(isCompact_Icc.image (hcont T hT).1.abs).bddAbove,
      (isCompact_Icc.image (hcont T hT).2.abs).bddAbove⟩,
    hsup η₁ r₁ hr₁ fun T hT α hα ↦ (hbd T hT α hα).1,
    hsup η₂ r₂ hr₂ fun T hT α hα ↦ (hbd T hT α hα).2, heq⟩

private lemma tendsto_montgomeryFormFactor_of_mem_Ioo_pos (hRH : RiemannHypothesis) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun T : ℝ ↦ montgomeryFormFactor α T) atTop (𝓝 α) := by
  set δ : ℝ := (1 - α) / 2
  have hα_mem : α ∈ Set.Icc (0 : ℝ) (1 - δ) := ⟨hα0.le, by dsimp [δ]; linarith⟩
  obtain ⟨η₁, η₂, r₁, r₂, hr₁, hr₂, _, hbd, heq⟩ :=
    exists_montgomery_form_factor_uniform_error hRH (δ := δ) (by dsimp [δ]; linarith)
      (by dsimp [δ]; linarith)
  have hη₁_lim : Tendsto (fun T : ℝ ↦ η₁ α T) atTop (𝓝 0) :=
    squeeze_zero_norm' (by filter_upwards [eventually_ge_atTop (10 : ℝ)] with T hT
                           simpa using (hbd T hT α hα_mem).1) hr₁
  have hη₂_lim : Tendsto (fun T : ℝ ↦ η₂ α T) atTop (𝓝 0) :=
    squeeze_zero_norm' (by filter_upwards [eventually_ge_atTop (10 : ℝ)] with T hT
                           simpa using (hbd T hT α hα_mem).2) hr₂
  have hpow_log : Tendsto (fun T : ℝ ↦ T ^ (-2 * α) * Real.log T) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (tendsto_neg_rpow_zero hα0).const_mul α⁻¹)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hT_pos : 0 < T := by linarith
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hT_pos.le _) (Real.log_nonneg hT))]
    refine (mul_le_mul_of_nonneg_left (log_le_inv_rpow hT_pos hα0) (by positivity)).trans_eq ?_
    rw [show T ^ (-2 * α) * (α⁻¹ * T ^ α) = α⁻¹ * (T ^ (-2 * α) * T ^ α) by ring,
      ← Real.rpow_add hT_pos]; congr 2; ring
  refine (show Tendsto (fun T : ℝ ↦ (1 + η₁ α T) * (T ^ (-2 * α) * Real.log T) + α + η₂ α T)
      atTop (𝓝 α) by
    simpa using ((((tendsto_const_nhds (x := (1 : ℝ))).add hη₁_lim).mul hpow_log).add
      (tendsto_const_nhds (x := α))).add hη₂_lim).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT; rw [heq T hT α hα_mem]; ring

/-- Pointwise convergence `F(α, T) → |α|` as `T → ∞` for every fixed `α ∈ (-1, 1) \ {0}` under
`RiemannHypothesis`. -/
theorem tendsto_montgomeryFormFactor_of_mem_Ioo (hRH : RiemannHypothesis) {α : ℝ}
    (hα : α ∈ Set.Ioo (-1 : ℝ) 1) (hne : α ≠ 0) :
    Filter.Tendsto (fun T : ℝ ↦ montgomeryFormFactor α T) Filter.atTop (nhds |α|) := by
  rcases lt_trichotomy α 0 with hneg | rfl | hpos
  · have h := tendsto_montgomeryFormFactor_of_mem_Ioo_pos hRH (α := -α)
      (by linarith) (by linarith [hα.1])
    simp_rw [montgomeryFormFactor_neg] at h; rwa [abs_of_neg hneg]
  · exact (hne rfl).elim
  · rw [abs_of_pos hpos]; exact tendsto_montgomeryFormFactor_of_mem_Ioo_pos hRH hpos hα.2

/-! ## Section 4: Band-Limited Test-Function Pair-Correlation Sum -/

private lemma integral_eq_intervalIntegral_of_support_subset {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hsupp : Function.support g ⊆ Set.Icc a b) : (∫ α : ℝ, g α) = ∫ α in a..b, g α := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun α hα ↦
    Function.notMem_support.mp fun hs ↦ hα (hsupp hs)).symm

private lemma integral_even_of_support_subset {g : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hg : Continuous g) (heven : ∀ α : ℝ, g (-α) = g α)
    (hsupp : Function.support g ⊆ Set.Icc (-b) b) :
    (∫ α : ℝ, g α) = 2 * ∫ α in (0 : ℝ)..b, g α := by
  rw [integral_eq_intervalIntegral_of_support_subset (by linarith) hsupp,
    ← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  have h := intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := b)
  simp only [neg_zero] at h
  rw [show (∫ α in (-b)..(0 : ℝ), g α) = ∫ α in (0 : ℝ)..b, g α from
    h.symm.trans (intervalIntegral.integral_congr fun α _ ↦ heven α)]; ring

private lemma integral_rpow_neg_two_mul_log {T : ℝ} (hT : 1 < T) (u v : ℝ) :
    (∫ α in u..v, T ^ (-2 * α) * Real.log T) = (1 / 2) * (T ^ (-2 * u) - T ^ (-2 * v)) := by
  have hT_pos : 0 < T := by linarith
  let P : ℝ → ℝ := fun α ↦ -(1 / 2 : ℝ) * Real.exp (-2 * Real.log T * α)
  have hfun : ∀ α : ℝ, T ^ (-2 * α) * Real.log T = Real.exp (-2 * Real.log T * α) * Real.log T :=
    fun α ↦ by rw [Real.rpow_def_of_pos hT_pos]; congr 2; ring
  have hd : ∀ α ∈ Set.uIcc u v, HasDerivAt P (T ^ (-2 * α) * Real.log T) α := fun α _ ↦ by
    rw [hfun α]; exact (((((hasDerivAt_id α).const_mul (-2 * Real.log T)).exp).const_mul
      (-(1 / 2 : ℝ))).congr_deriv (by dsimp only [id_eq]; ring))
  have hcont : Continuous fun α : ℝ ↦ T ^ (-2 * α) * Real.log T := by simp_rw [hfun]; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable u v)]
  dsimp only [P]
  rw [show -2 * Real.log T * v = Real.log T * (-2 * v) by ring,
    show -2 * Real.log T * u = Real.log T * (-2 * u) by ring,
    ← Real.rpow_def_of_pos hT_pos (-2 * v), ← Real.rpow_def_of_pos hT_pos (-2 * u)]; ring

private lemma montgomery_fourier_pair_sum_eq_integral {b : ℝ} (hb : 0 ≤ b)
    {φHat : ℝ → ℝ} (hcont : Continuous φHat) (heven : ∀ α : ℝ, φHat (-α) = φHat α)
    (hsupp_b : Function.support φHat ⊆ Set.Icc (-b) b) (T : ℝ) :
    (T * logScale T)⁻¹ *
      (∑ ρ ∈ zetaZerosIoc T, ∑ ρ' ∈ zetaZerosIoc T,
        (zeroMultiplicity ρ : ℝ) * (zeroMultiplicity ρ' : ℝ) *
          (∫ α : ℝ, φHat α * Real.cos (2 * Real.pi * α * ((ρ.im - ρ'.im) * logScale T))) *
          (4 / (4 + (ρ.im - ρ'.im) ^ 2))) =
    2 * ∫ α in (0 : ℝ)..b, φHat α * montgomeryFormFactor α T := by
  have hcs := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp_b
  have hcos_arg : ∀ α d : ℝ, 2 * Real.pi * α * (d * logScale T) = α * d * Real.log T :=
    fun α d ↦ by rw [logScale_def]; field_simp [Real.pi_pos.ne']
  let term : ℂ → ℂ → ℝ → ℝ := fun ρ ρ' α ↦
    φHat α * ((zeroMultiplicity ρ : ℝ) * (zeroMultiplicity ρ' : ℝ) *
      Real.cos (α * (ρ.im - ρ'.im) * Real.log T) * (4 / (4 + (ρ.im - ρ'.im) ^ 2)))
  have hint_term : ∀ ρ ρ' : ℂ, Integrable (term ρ ρ') volume := fun _ _ ↦
    Continuous.integrable_of_hasCompactSupport (hcont.mul (by fun_prop)) hcs.mul_right
  have hpull : (∑ ρ ∈ zetaZerosIoc T, ∑ ρ' ∈ zetaZerosIoc T,
      (zeroMultiplicity ρ : ℝ) * (zeroMultiplicity ρ' : ℝ) *
        (∫ α : ℝ, φHat α * Real.cos (2 * Real.pi * α * ((ρ.im - ρ'.im) * logScale T))) *
        (4 / (4 + (ρ.im - ρ'.im) ^ 2))) =
      ∫ α : ℝ, ∑ ρ ∈ zetaZerosIoc T, ∑ ρ' ∈ zetaZerosIoc T, term ρ ρ' α := by
    rw [integral_finsetSum _ fun ρ _ ↦ integrable_finsetSum _ fun ρ' _ ↦ hint_term ρ ρ']
    refine sum_congr rfl fun ρ _ ↦ ?_
    rw [integral_finsetSum _ fun ρ' _ ↦ hint_term ρ ρ']
    refine sum_congr rfl fun ρ' _ ↦ ?_
    simp_rw [hcos_arg]; rw [show ∀ c₁ i c₂ : ℝ, c₁ * i * c₂ = (c₁ * c₂) * i by intros; ring,
      ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun α ↦ by dsimp [term]; ring)
  rw [hpull, ← integral_const_mul, show (fun α : ℝ ↦ (T * logScale T)⁻¹ *
      ∑ ρ ∈ zetaZerosIoc T, ∑ ρ' ∈ zetaZerosIoc T, term ρ ρ' α) =
      fun α : ℝ ↦ φHat α * montgomeryFormFactor α T from funext fun α ↦ by
    rw [montgomeryFormFactor_eq_sum_cos]; dsimp only [term]; simp only [← mul_sum]; ring]
  exact integral_even_of_support_subset hb
    (hcont.mul (continuous_montgomeryFormFactor_left T))
    (fun α ↦ by rw [heven α, montgomeryFormFactor_neg])
    ((Function.support_mul_subset_left _ _).trans hsupp_b)

private lemma tendsto_two_mul_integral_rpow_neg_two_mul_log {b : ℝ} (hb_pos : 0 < b)
    {φHat : ℝ → ℝ} (hcont : Continuous φHat) :
    Tendsto (fun T : ℝ ↦ 2 * ∫ α in (0 : ℝ)..b, φHat α * (T ^ (-2 * α) * Real.log T))
      atTop (𝓝 (φHat 0)) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := φHat) (s := Set.Icc 0 b) hcont.continuousOn
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφ_le : ∀ α ∈ Set.Icc (0 : ℝ) b, |φHat α| ≤ M := fun α hα ↦
    (Real.norm_eq_abs _ ▸ hM₀ α hα).trans (le_max_left _ _)
  let K : ℝ → ℝ → ℝ := fun T α ↦ T ^ (-2 * α) * Real.log T
  have hc_K : ∀ {T : ℝ}, 0 < T → Continuous (K T) := fun {T} hT ↦
    ((Real.continuous_const_rpow hT.ne').comp (continuous_const.mul continuous_id)).mul
      continuous_const
  have hK_nn : ∀ {T : ℝ}, 1 < T → ∀ α : ℝ, 0 ≤ K T α := fun {T} hT α ↦
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_pos hT).le
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨η₀, hη₀_pos, hη₀⟩ :=
    Metric.continuousAt_iff.mp hcont.continuousAt (ε / 3) (by positivity)
  set η : ℝ := min (η₀ / 2) b
  have hη_pos : 0 < η := lt_min (by positivity) hb_pos
  have hη_le_b : η ≤ b := min_le_right _ _
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp (show Tendsto (fun T : ℝ ↦ 3 * M * T ^ (-2 * η))
      atTop (𝓝 0) by simpa using (tendsto_neg_rpow_zero (by positivity)).const_mul (3 * M))
    (ε / 3) (by positivity)
  refine ⟨max T₀ 2, fun T hT ↦ ?_⟩
  have hT1 : 1 < T := by linarith [le_max_right T₀ 2]
  have hT_pos : 0 < T := by linarith
  have hc_ker := hc_K hT_pos
  have hcont_sub : Continuous fun α : ℝ ↦ (φHat α - φHat 0) * K T α :=
    (hcont.sub continuous_const).mul hc_ker
  have hconst_id : φHat 0 = φHat 0 * T ^ (-2 * b) + 2 * ∫ α in (0 : ℝ)..b, φHat 0 * K T α := by
    rw [intervalIntegral.integral_const_mul, integral_rpow_neg_two_mul_log hT1 0 b]
    simp only [mul_zero, Real.rpow_zero]; ring
  have hdiff_eq : 2 * (∫ α in (0 : ℝ)..b, φHat α * K T α) - φHat 0 =
      2 * (∫ α in (0 : ℝ)..b, (φHat α - φHat 0) * K T α) - φHat 0 * T ^ (-2 * b) := by
    have hi_a : IntervalIntegrable (fun α ↦ φHat α * K T α) volume 0 b :=
      (hcont.mul hc_ker).intervalIntegrable _ _
    have hi_b : IntervalIntegrable (fun α ↦ φHat 0 * K T α) volume 0 b :=
      (continuous_const.mul hc_ker).intervalIntegrable _ _
    linarith [hconst_id, intervalIntegral.integral_sub hi_a hi_b,
      (intervalIntegral.integral_congr fun _ _ ↦ by ring :
        (∫ α in (0 : ℝ)..b, (φHat α * K T α - φHat 0 * K T α)) =
          ∫ α in (0 : ℝ)..b, (φHat α - φHat 0) * K T α)]
  have hint_split := (intervalIntegral.integral_add_adjacent_intervals
    (hcont_sub.intervalIntegrable (μ := volume) 0 η)
    (hcont_sub.intervalIntegrable (μ := volume) η b)).symm
  have hI1 : |∫ α in (0 : ℝ)..η, (φHat α - φHat 0) * K T α| ≤ ε / 6 := by
    refine (intervalIntegral.abs_integral_le_integral_abs hη_pos.le).trans
      ((intervalIntegral.integral_mono_on hη_pos.le (hcont_sub.abs.intervalIntegrable _ _)
        ((hc_ker.const_mul (ε / 3)).intervalIntegrable _ _)
        fun α (hα : α ∈ Set.Icc 0 η) ↦ ?_).trans ?_)
    · rw [abs_mul, abs_of_nonneg (hK_nn hT1 α)]
      have hd0 := hη₀ (show dist α 0 < η₀ by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hα.1]
        linarith [hα.2, (min_le_left (η₀ / 2) b : η ≤ η₀ / 2)])
      rw [Real.dist_eq] at hd0; exact mul_le_mul_of_nonneg_right hd0.le (hK_nn hT1 α)
    · rw [intervalIntegral.integral_const_mul, integral_rpow_neg_two_mul_log hT1 0 η]
      simp only [mul_zero, Real.rpow_zero]
      have hnn : 0 ≤ T ^ (-2 * η) := by positivity
      nlinarith
  have hI2 : |∫ α in η..b, (φHat α - φHat 0) * K T α| ≤ M * T ^ (-2 * η) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hη_le_b).trans
      ((intervalIntegral.integral_mono_on hη_le_b (hcont_sub.abs.intervalIntegrable _ _)
        ((hc_ker.const_mul (2 * M)).intervalIntegrable _ _)
        fun α (hα : α ∈ Set.Icc η b) ↦ ?_).trans ?_)
    · rw [abs_mul, abs_of_nonneg (hK_nn hT1 α)]
      exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
        (by linarith [hφ_le α ⟨hη_pos.le.trans hα.1, hα.2⟩, hφ_le 0 ⟨le_rfl, hb_pos.le⟩]))
        (hK_nn hT1 α)
    · rw [intervalIntegral.integral_const_mul, integral_rpow_neg_two_mul_log hT1 η b]
      have hnn : 0 ≤ T ^ (-2 * b) := by positivity
      nlinarith
  have hrem : |φHat 0 * T ^ (-2 * b)| ≤ M * T ^ (-2 * η) := by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hT_pos _)]
    exact mul_le_mul (hφ_le 0 ⟨le_rfl, hb_pos.le⟩)
      (Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith)) (by positivity) hM_pos.le
  have hT_tail := hT₀ T (le_trans (le_max_left _ _) hT)
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hT_tail
  rw [Real.dist_eq, hdiff_eq, hint_split, mul_add]
  have htri1 := abs_sub ((2 * ∫ α in (0 : ℝ)..η, (φHat α - φHat 0) * K T α) +
    2 * ∫ α in η..b, (φHat α - φHat 0) * K T α) (φHat 0 * T ^ (-2 * b))
  have htri2 := abs_add_le (2 * ∫ α in (0 : ℝ)..η, (φHat α - φHat 0) * K T α)
    (2 * ∫ α in η..b, (φHat α - φHat 0) * K T α)
  have h2a : |2 * ∫ α in (0 : ℝ)..η, (φHat α - φHat 0) * K T α| =
      2 * |∫ α in (0 : ℝ)..η, (φHat α - φHat 0) * K T α| := by
    rw [abs_mul, abs_of_pos zero_lt_two]
  have h2b : |2 * ∫ α in η..b, (φHat α - φHat 0) * K T α| =
      2 * |∫ α in η..b, (φHat α - φHat 0) * K T α| := by
    rw [abs_mul, abs_of_pos zero_lt_two]
  linarith

/-- Conditional band-limited real test-function pair-correlation limit under `RiemannHypothesis`. -/
theorem tendsto_montgomery_fourier_pair_sum_real (hRH : RiemannHypothesis) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {φHat : ℝ → ℝ} (hcont : Continuous φHat)
    (heven : ∀ α : ℝ, φHat (-α) = φHat α)
    (hsupp : Function.support φHat ⊆ Set.Icc (-1 + δ) (1 - δ)) :
    Filter.Tendsto (fun T : ℝ ↦ (T * logScale T)⁻¹ *
      ∑ ρ ∈ zetaZerosIoc T, ∑ ρ' ∈ zetaZerosIoc T,
        (zeroMultiplicity ρ : ℝ) * (zeroMultiplicity ρ' : ℝ) *
          (∫ α : ℝ, φHat α * Real.cos (2 * Real.pi * α * ((ρ.im - ρ'.im) * logScale T))) *
          (4 / (4 + (ρ.im - ρ'.im) ^ 2)))
      Filter.atTop (nhds (φHat 0 + ∫ α in (-1 : ℝ)..1, φHat α * |α|)) := by
  set b : ℝ := 1 - δ
  have hb_pos : 0 < b := by dsimp [b]; linarith
  have hsupp_b : Function.support φHat ⊆ Set.Icc (-b) b :=
    hsupp.trans fun α hα ↦ ⟨by dsimp [b]; linarith [hα.1], hα.2⟩
  obtain ⟨η₁, η₂, r₁, r₂, hr₁, hr₂, hη_cont, hbd, heq⟩ :=
    exists_montgomery_form_factor_uniform_error hRH hδ0 hδ1
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := φHat) (s := Set.Icc 0 b) hcont.continuousOn
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφ_le : ∀ α ∈ Set.Icc (0 : ℝ) b, |φHat α| ≤ M := fun α hα ↦
    (Real.norm_eq_abs _ ▸ hM₀ α hα).trans (le_max_left _ _)
  let K : ℝ → ℝ → ℝ := fun T α ↦ T ^ (-2 * α) * Real.log T
  have hc_K : ∀ {T : ℝ}, 0 < T → Continuous (K T) := fun {T} hT ↦
    ((Real.continuous_const_rpow hT.ne').comp (continuous_const.mul continuous_id)).mul
      continuous_const
  have hK_nn : ∀ {T : ℝ}, 1 < T → ∀ α : ℝ, 0 ≤ K T α := fun {T} hT α ↦
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_pos hT).le
  have habs_eq : (∫ α in (-1 : ℝ)..1, φHat α * |α|) = 2 * ∫ α in (0 : ℝ)..b, φHat α * α := by
    have hsupp1 : Function.support (fun α : ℝ ↦ φHat α * |α|) ⊆ Set.Icc (-1) 1 :=
      (Function.support_mul_subset_left _ _).trans
        (hsupp_b.trans (Set.Icc_subset_Icc (by dsimp [b]; linarith) (by dsimp [b]; linarith)))
    rw [← integral_eq_intervalIntegral_of_support_subset (by norm_num) hsupp1,
      integral_even_of_support_subset (g := fun α ↦ φHat α * |α|) hb_pos.le
        (hcont.mul continuous_abs) (fun α ↦ by rw [heven α, abs_neg])
        ((Function.support_mul_subset_left _ _).trans hsupp_b)]
    congr 1; refine intervalIntegral.integral_congr fun α hα ↦ ?_
    rw [Set.uIcc_of_le hb_pos.le] at hα; rw [abs_of_nonneg hα.1]
  have hmain_lim : Tendsto (fun T : ℝ ↦ 2 * ∫ α in (0 : ℝ)..b, φHat α * K T α)
      atTop (𝓝 (φHat 0)) := tendsto_two_mul_integral_rpow_neg_two_mul_log hb_pos hcont
  have herr1_lim : Tendsto (fun T : ℝ ↦ 2 * ∫ α in (0 : ℝ)..b, φHat α * η₁ α T * K T α)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hr₁.const_mul M)
    filter_upwards [eventually_ge_atTop (10 : ℝ)] with T hT
    have hT1 : 1 < T := by linarith
    have hc_ker := hc_K (by linarith : 0 < T)
    have hcont_i : Continuous fun α : ℝ ↦ φHat α * η₁ α T * K T α :=
      (hcont.mul (hη_cont T hT1).1).mul hc_ker
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
    have hr₁_nn : 0 ≤ r₁ T := (abs_nonneg _).trans (hbd T hT 0 ⟨le_rfl, hb_pos.le⟩).1
    have hint := (intervalIntegral.abs_integral_le_integral_abs hb_pos.le).trans
      (intervalIntegral.integral_mono_on hb_pos.le
        (hcont_i.abs.intervalIntegrable (μ := volume) _ _)
        ((hc_ker.const_mul (M * r₁ T)).intervalIntegrable (μ := volume) _ _)
        fun α (hα : α ∈ Set.Icc 0 b) ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg (hK_nn hT1 α)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hφ_le α hα) (hbd T hT α hα).1 (abs_nonneg _) hM_pos.le) (hK_nn hT1 α))
    rw [intervalIntegral.integral_const_mul, integral_rpow_neg_two_mul_log hT1 0 b] at hint
    simp only [mul_zero, Real.rpow_zero] at hint
    have hnn : 0 ≤ (M * r₁ T) * T ^ (-2 * b) := by positivity
    linarith
  have herr2_lim : Tendsto (fun T : ℝ ↦ 2 * ∫ α in (0 : ℝ)..b, φHat α * η₂ α T) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hr₂.const_mul (2 * b * M))
    filter_upwards [eventually_ge_atTop (10 : ℝ)] with T hT
    have hcont_i : Continuous fun α : ℝ ↦ φHat α * η₂ α T := hcont.mul (hη_cont T (by linarith)).2
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
    have hint := (intervalIntegral.abs_integral_le_integral_abs hb_pos.le).trans
      (intervalIntegral.integral_mono_on hb_pos.le
        (hcont_i.abs.intervalIntegrable (μ := volume) _ _)
        (intervalIntegrable_const (μ := volume)) (g := fun _ ↦ M * r₂ T)
        fun α (hα : α ∈ Set.Icc 0 b) ↦ by
          rw [abs_mul]; exact mul_le_mul (hφ_le α hα) (hbd T hT α hα).2 (abs_nonneg _) hM_pos.le)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint; nlinarith
  have hsum_lim : Tendsto
      (fun T : ℝ ↦ (2 * ∫ α in (0 : ℝ)..b, φHat α * K T α) +
        (2 * ∫ α in (0 : ℝ)..b, φHat α * η₁ α T * K T α) +
        (2 * ∫ α in (0 : ℝ)..b, φHat α * α) + (2 * ∫ α in (0 : ℝ)..b, φHat α * η₂ α T))
      atTop (𝓝 (φHat 0 + ∫ α in (-1 : ℝ)..1, φHat α * |α|)) := by
    rw [habs_eq]; simpa using ((hmain_lim.add herr1_lim).add tendsto_const_nhds).add herr2_lim
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT1
  rw [montgomery_fourier_pair_sum_eq_integral hb_pos.le hcont heven hsupp_b T]
  have hc_ker := hc_K (by linarith : 0 < T)
  have hi1 : IntervalIntegrable (fun α ↦ φHat α * K T α) volume 0 b :=
    (hcont.mul hc_ker).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun α ↦ φHat α * η₁ α T * K T α) volume 0 b :=
    ((hcont.mul (hη_cont T hT1).1).mul hc_ker).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun α ↦ φHat α * α) volume 0 b :=
    (hcont.mul continuous_id).intervalIntegrable _ _
  have hi4 : IntervalIntegrable (fun α ↦ φHat α * η₂ α T) volume 0 b :=
    (hcont.mul (hη_cont T hT1).2).intervalIntegrable _ _
  have hi12 : IntervalIntegrable (fun α ↦ φHat α * K T α + φHat α * η₁ α T * K T α) volume 0 b :=
    hi1.add hi2
  have hi123 : IntervalIntegrable
      (fun α ↦ (φHat α * K T α + φHat α * η₁ α T * K T α) + φHat α * α) volume 0 b := hi12.add hi3
  rw [show (∫ α in (0 : ℝ)..b, φHat α * montgomeryFormFactor α T) =
      ∫ α in (0 : ℝ)..b, ((φHat α * K T α + φHat α * η₁ α T * K T α) + φHat α * α +
        φHat α * η₂ α T) from intervalIntegral.integral_congr fun α hα ↦ by
      rw [Set.uIcc_of_le hb_pos.le] at hα; rw [heq T hT1 α hα]; dsimp [K]; ring,
    intervalIntegral.integral_add hi123 hi4, intervalIntegral.integral_add hi12 hi3,
    intervalIntegral.integral_add hi1 hi2]; ring

/-- Conditional band-limited complex test-function pair-correlation limit under
`RiemannHypothesis`. -/
theorem tendsto_montgomery_fourier_pair_sum (hRH : RiemannHypothesis) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {φHat : ℝ → ℂ} (hcont : Continuous φHat)
    (heven : ∀ α : ℝ, φHat (-α) = φHat α)
    (hsupp : Function.support φHat ⊆ Set.Icc (-1 + δ) (1 - δ)) :
    Filter.Tendsto (fun T : ℝ ↦ ((T * logScale T : ℂ))⁻¹ *
      ∑ ρ ∈ zetaZerosIoc T, ∑ ρ' ∈ zetaZerosIoc T,
        (zeroMultiplicity ρ : ℂ) * (zeroMultiplicity ρ' : ℂ) *
          (∫ α : ℝ, φHat α *
            Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) *
              (((ρ.im - ρ'.im) * logScale T : ℝ) : ℂ))) *
          (4 / (4 + ((ρ.im - ρ'.im : ℝ) : ℂ) ^ 2)))
      Filter.atTop (nhds (φHat 0 + ∫ α in (-1 : ℝ)..1, φHat α * ((|α| : ℝ) : ℂ))) := by
  let u : ℝ → ℝ := fun α ↦ (φHat α).re
  let v : ℝ → ℝ := fun α ↦ (φHat α).im
  have hu_cont : Continuous u := Complex.continuous_re.comp hcont
  have hv_cont : Continuous v := Complex.continuous_im.comp hcont
  have hu_supp : Function.support u ⊆ Set.Icc (-1 + δ) (1 - δ) :=
    (Function.support_comp_subset Complex.zero_re φHat).trans hsupp
  have hv_supp : Function.support v ⊆ Set.Icc (-1 + δ) (1 - δ) :=
    (Function.support_comp_subset Complex.zero_im φHat).trans hsupp
  have hcs := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  have hcs_u := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hu_supp
  have hcs_v := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hv_supp
  have hu_lim := tendsto_montgomery_fourier_pair_sum_real hRH hδ0 hδ1 hu_cont
    (fun α ↦ congrArg Complex.re (heven α)) hu_supp
  have hv_lim := tendsto_montgomery_fourier_pair_sum_real hRH hδ0 hδ1 hv_cont
    (fun α ↦ congrArg Complex.im (heven α)) hv_supp
  have hfour_eq : ∀ y : ℝ,
      (∫ α : ℝ, φHat α * Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (y : ℂ))) =
        ((∫ α : ℝ, u α * Real.cos (2 * Real.pi * α * y) : ℝ) : ℂ) +
          ((∫ α : ℝ, v α * Real.cos (2 * Real.pi * α * y) : ℝ) : ℂ) * Complex.I := fun y ↦ by
    have hexp : ∀ α : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (y : ℂ)) =
        (Real.cos (2 * Real.pi * α * y) : ℂ) -
          (Real.sin (2 * Real.pi * α * y) : ℂ) * Complex.I := fun α ↦ by
      rw [show -2 * Real.pi * Complex.I * (α : ℂ) * (y : ℂ) =
        ((-(2 * Real.pi * α * y) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
    have hint_c : Integrable (fun α : ℝ ↦ φHat α * (Real.cos (2 * Real.pi * α * y) : ℂ)) volume :=
      Continuous.integrable_of_hasCompactSupport (hcont.mul (by fun_prop)) hcs.mul_right
    have hint_s : Integrable
        (fun α : ℝ ↦ φHat α * ((Real.sin (2 * Real.pi * α * y) : ℂ) * Complex.I)) volume :=
      Continuous.integrable_of_hasCompactSupport (hcont.mul (by fun_prop)) hcs.mul_right
    have hsin0 : (∫ α : ℝ, φHat α * ((Real.sin (2 * Real.pi * α * y) : ℂ) * Complex.I)) = 0 := by
      set g : ℝ → ℂ := fun α ↦ φHat α * ((Real.sin (2 * Real.pi * α * y) : ℂ) * Complex.I)
      have hneg := integral_neg_eq_self g volume
      simp_rw [show ∀ α : ℝ, g (-α) = -g α from fun α ↦ by
        dsimp only [g]; rw [heven α, show 2 * Real.pi * (-α) * y = -(2 * Real.pi * α * y) by ring,
          Real.sin_neg, Complex.ofReal_neg]; ring] at hneg
      rw [integral_neg] at hneg; exact CharZero.eq_neg_self_iff.mp hneg.symm
    have hiu_c : Integrable (fun α : ℝ ↦ ((u α * Real.cos (2 * Real.pi * α * y) : ℝ) : ℂ)) volume :=
      (Continuous.integrable_of_hasCompactSupport
        (hu_cont.mul (by fun_prop)) hcs_u.mul_right).ofReal
    have hiv_c : Integrable
        (fun α : ℝ ↦ ((v α * Real.cos (2 * Real.pi * α * y) : ℝ) : ℂ) * Complex.I) volume :=
      ((Continuous.integrable_of_hasCompactSupport (hv_cont.mul (by fun_prop))
        hcs_v.mul_right).ofReal).mul_const Complex.I
    simp_rw [hexp, mul_sub]; rw [integral_sub hint_c hint_s, hsin0, sub_zero]
    simp_rw [show ∀ α : ℝ, φHat α * (Real.cos (2 * Real.pi * α * y) : ℂ) =
        ((u α * Real.cos (2 * Real.pi * α * y) : ℝ) : ℂ) +
          ((v α * Real.cos (2 * Real.pi * α * y) : ℝ) : ℂ) * Complex.I from fun α ↦ by
      dsimp only [u, v]; rw [Complex.ofReal_mul, Complex.ofReal_mul]
      linear_combination (Real.cos (2 * Real.pi * α * y) : ℂ) * (Complex.re_add_im (φHat α)).symm]
    rw [integral_add hiu_c hiv_c, integral_mul_const]
    exact congrArg₂ (· + ·) integral_ofReal (congrArg (· * Complex.I) integral_ofReal)
  have hcomb_lim := (Complex.continuous_ofReal.continuousAt.tendsto.comp hu_lim).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hv_lim).mul_const Complex.I)
  have hlim_eq : ((((u 0 + ∫ α in (-1 : ℝ)..1, u α * |α| : ℝ) : ℂ)) +
      (((v 0 + ∫ α in (-1 : ℝ)..1, v α * |α| : ℝ) : ℂ)) * Complex.I) =
      φHat 0 + ∫ α in (-1 : ℝ)..1, φHat α * ((|α| : ℝ) : ℂ) := by
    have hiu : IntervalIntegrable (fun α ↦ ((u α * |α| : ℝ) : ℂ)) volume (-1) 1 :=
      (Complex.continuous_ofReal.comp (hu_cont.mul continuous_abs)).intervalIntegrable (-1 : ℝ) 1
    have hiv : IntervalIntegrable (fun α ↦ ((v α * |α| : ℝ) : ℂ) * Complex.I) volume (-1) 1 :=
      ((Complex.continuous_ofReal.comp (hv_cont.mul continuous_abs)).intervalIntegrable
        (-1 : ℝ) 1).mul_const Complex.I
    have hint : (((∫ α in (-1 : ℝ)..1, u α * |α| : ℝ) : ℂ) +
        ((∫ α in (-1 : ℝ)..1, v α * |α| : ℝ) : ℂ) * Complex.I) =
        ∫ α in (-1 : ℝ)..1, φHat α * ((|α| : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal,
        ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add hiu hiv]
      refine intervalIntegral.integral_congr fun α _ ↦ ?_
      dsimp only [u, v]; rw [Complex.ofReal_mul, Complex.ofReal_mul]
      linear_combination ((|α| : ℝ) : ℂ) * Complex.re_add_im (φHat α)
    rw [Complex.ofReal_add, Complex.ofReal_add]
    linear_combination Complex.re_add_im (φHat 0) + hint
  rw [← hlim_eq]; refine hcomb_lim.congr fun T ↦ ?_
  dsimp only [Function.comp_apply]; simp_rw [hfour_eq]
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum, Complex.ofReal_natCast,
    Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat, Complex.ofReal_pow,
    Complex.ofReal_sub]
  rw [mul_assoc ((T : ℂ) * (logScale T : ℂ))⁻¹, ← mul_add, sum_mul, ← sum_add_distrib]
  congr 1; refine sum_congr rfl fun ρ _ ↦ ?_
  rw [sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring

end RiemannZeta.PairCorrelation

end
