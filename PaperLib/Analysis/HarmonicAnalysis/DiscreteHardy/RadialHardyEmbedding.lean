/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import PaperLib.Analysis.HarmonicAnalysis.DiscreteHardy.BozaCarroExtension
public import PaperLib.Analysis.HarmonicAnalysis.RadialHardy

import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# One-Dimensional Radial Maximal Hardy Embeddings

This module proves that real-valued `(1, ∞)`-atomic Hardy functions on `ℝ` belong to the
Fefferman–Stein radial maximal Hardy space `MemRadialHardy η` for every Schwartz test function
`η : 𝓢(ℝ, ℂ)` with nonzero integral, and deduces the corresponding embedding for the
one-dimensional Boza–Carro piecewise-constant extension of a discrete `(1, ∞, 0)`-atomic Hardy
function on `ℤ`.

## Main results

* `PaperLib.DiscreteHardy.eRadialHardyNorm_ballHardyAtom_top_le`: uniform `L¹` bound on the
  radial maximal function of a `(1, ∞)`-atom on `ℝ` in terms of `‖η‖₁` and `‖x² η'(x)‖_∞`.
* `PaperLib.DiscreteHardy.memRadialHardy_of_memAtomicHardy_top`: `H¹_{at,∞}(ℝ) ⊆ H¹_η(ℝ)` for
  any Schwartz test function `η : 𝓢(ℝ, ℂ)` with `∫ x, η x ≠ 0`.
* `PaperLib.DiscreteHardy.memRadialHardy_extension1D`: for `f : (Fin 1 → ℤ) → ℝ`,
  `MemDiscreteAtomicHardy 1 ⊤ 0 f` implies `MemRadialHardy η` for its one-dimensional
  Boza–Carro piecewise-constant extension.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  University Press, 1970.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993.
* L. Grafakos, *Modern Fourier Analysis*, Graduate Texts in Mathematics, vol. 250, Springer,
  2014.
-/

open MeasureTheory Metric
open scoped Convolution ENNReal NNReal SchwartzMap Topology

namespace PaperLib.DiscreteHardy

public section

private lemma norm_dilateL1_sub_le (η : 𝓢(ℝ, ℂ)) {R x y t : ℝ}
    (hR : 0 < R) (hx : 2 * R < |x|) (hy : y ∈ Set.Icc (-R) R) (ht : 0 < t) :
    ‖η.dilateL1 t (x - y) - η.dilateL1 t x‖ ≤
      (4 * SchwartzMap.seminorm ℝ 2 0 (SchwartzMap.derivCLM ℝ ℂ η) * R) / x ^ 2 := by
  set Cη : ℝ := SchwartzMap.seminorm ℝ 2 0 (SchwartzMap.derivCLM ℝ ℂ η)
  have hCη_nonneg : 0 ≤ Cη := apply_nonneg _ _
  have hderiv_decay : ∀ ξ : ℝ, ξ ^ 2 * ‖deriv η ξ‖ ≤ Cη := fun ξ => by
    have h1 := SchwartzMap.le_seminorm ℝ 2 0 (SchwartzMap.derivCLM ℝ ℂ η) ξ
    rw [Real.norm_eq_abs, sq_abs, norm_iteratedFDeriv_zero, SchwartzMap.derivCLM_apply] at h1
    exact h1
  have hy_abs : |y| ≤ R := abs_le.2 hy
  have hx0 : x ≠ 0 := fun h => by
    rw [h, abs_zero] at hx; linarith
  let s : Set ℝ := Set.uIcc ((x - y) / t) (x / t)
  have hξ_lb : ∀ ξ ∈ s, |x| / (2 * t) ≤ |ξ| := by
    intro ξ hξ
    rcases lt_trichotomy x 0 with hxn | rfl | hxp
    · have hx_lt : x < -(2 * R) := by rw [abs_of_neg hxn] at hx; linarith
      have h1 : (x - y) / t ≤ x / (2 * t) := by
        rw [div_le_div_iff₀ ht (by positivity)]; nlinarith [hy.1]
      have h2 : x / t ≤ x / (2 * t) := by
        rw [div_le_div_iff₀ ht (by positivity)]; nlinarith [hxn, ht]
      have hξ_le : ξ ≤ x / (2 * t) := hξ.2.trans (max_le h1 h2)
      have hξ_neg : ξ < 0 := hξ_le.trans_lt (div_neg_of_neg_of_pos hxn (by positivity))
      rw [abs_of_neg hxn, abs_of_neg hξ_neg]
      calc (-x) / (2 * t) = -(x / (2 * t)) := by ring
        _ ≤ -ξ := neg_le_neg hξ_le
    · exact absurd rfl hx0
    · have hx_gt : 2 * R < x := by rwa [abs_of_pos hxp] at hx
      have h1 : x / (2 * t) ≤ (x - y) / t := by
        rw [div_le_div_iff₀ (by positivity) ht]; nlinarith [hy.2]
      have h2 : x / (2 * t) ≤ x / t := by
        rw [div_le_div_iff₀ (by positivity) ht]; nlinarith [hxp, ht]
      have hξ_ge : x / (2 * t) ≤ ξ := (le_min h1 h2).trans hξ.1
      have hξ_pos : 0 < ξ := (div_pos hxp (by positivity)).trans_le hξ_ge
      rwa [abs_of_pos hxp, abs_of_pos hξ_pos]
  have hd_bound : ∀ ξ ∈ s, ‖deriv η ξ‖ ≤ (4 * Cη * t ^ 2) / x ^ 2 := by
    intro ξ hξ
    have hlb := hξ_lb ξ hξ
    have hpos_lb : 0 < |x| / (2 * t) := div_pos (abs_pos.2 hx0) (by positivity)
    have hsq : (|x| / (2 * t)) ^ 2 ≤ ξ ^ 2 := by
      rw [← sq_abs ξ]
      exact sq_le_sq' (by linarith) hlb
    have hξ_sq_pos : 0 < ξ ^ 2 := (sq_pos_of_pos hpos_lb).trans_le hsq
    calc ‖deriv η ξ‖
        ≤ Cη / ξ ^ 2 := (le_div_iff₀' hξ_sq_pos).2 (hderiv_decay ξ)
      _ ≤ Cη / (|x| / (2 * t)) ^ 2 :=
          div_le_div_of_nonneg_left hCη_nonneg (sq_pos_of_pos hpos_lb) hsq
      _ = (4 * Cη * t ^ 2) / x ^ 2 := by
          rw [div_pow, sq_abs]
          field_simp [hx0, ht.ne']
          ring
  have hsub_eta : ‖η ((x - y) / t) - η (x / t)‖ ≤ ((4 * Cη * t ^ 2) / x ^ 2) * (R / t) := by
    have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun ξ _ => η.differentiableAt) hd_bound (convex_uIcc _ _) Set.right_mem_uIcc
      Set.left_mem_uIcc
    refine hlip.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hdiff_eq : (x - y) / t - x / t = -y / t := by ring
    rw [hdiff_eq, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos ht]
    exact div_le_div_of_nonneg_right hy_abs ht.le
  rw [SchwartzMap.dilateL1_real_of_pos η ht, SchwartzMap.dilateL1_real_of_pos η ht, ← mul_sub,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, one_div, abs_of_pos (inv_pos.2 ht)]
  calc t⁻¹ * ‖η ((x - y) / t) - η (x / t)‖
      ≤ t⁻¹ * (((4 * Cη * t ^ 2) / x ^ 2) * (R / t)) :=
        mul_le_mul_of_nonneg_left hsub_eta (inv_nonneg.2 ht.le)
    _ = (4 * Cη * R) / x ^ 2 := by field_simp [ht.ne', hx0]

/-- Uniform radial Hardy bound on a real-valued `(1, ∞)`-atom on `ℝ` in terms of the `L¹` norm of
`η` and the Schwartz seminorm `sup_ξ |ξ² η'(ξ)|`. -/
lemma eRadialHardyNorm_ballHardyAtom_top_le (η : 𝓢(ℝ, ℂ))
    {a : ℝ → ℝ} (ha : IsBallHardyAtom volume ∞ a) :
    eRadialHardyNorm η (fun x : ℝ => (a x : ℂ)) ≤
      2 * eLpNorm η 1 volume +
        4 * ENNReal.ofReal (SchwartzMap.seminorm ℝ 2 0 (SchwartzMap.derivCLM ℝ ℂ η)) := by
  obtain ⟨ha_int, c, r, hr_pos, _, _, hsupp, hmean, hnorm⟩ := ha
  let a₁ : ℝ → ℝ := fun x => a (x + c)
  have ha₁_int : Integrable a₁ volume := ha_int.comp_add_right c
  have hshift_norm : eRadialHardyNorm η (fun x => (a x : ℂ)) =
      eRadialHardyNorm η (fun x => (a₁ x : ℂ)) :=
    (eRadialHardyNorm_comp_add_right η (fun x => (a x : ℂ)) c).symm
  rw [hshift_norm]
  have ha₁_ae_le : ∀ᵐ x ∂volume, |a₁ x| ≤ (2 * r)⁻¹ := by
    rw [show (1 / (∞ : ℝ≥0∞)).toReal - 1 = -1 by simp, ENNReal.rpow_neg_one] at hnorm
    rw [eLpNorm_exponent_top] at hnorm
    · have hae : ∀ᵐ x ∂volume, ‖a x‖ₑ ≤ (volume (Metric.ball c r))⁻¹ :=
        (ae_le_eLpNormEssSup (f := a) (μ := volume)).mono fun x hx => hx.trans hnorm
      have hae₁ : ∀ᵐ x ∂volume, ‖a₁ x‖ₑ ≤ (volume (Metric.ball c r))⁻¹ :=
        (measurePreserving_add_right (volume : Measure ℝ) c).quasiMeasurePreserving.ae hae
      filter_upwards [hae₁] with x hx
      rw [Real.volume_ball, ← ENNReal.ofReal_inv_of_pos (by positivity),
        Real.eNorm_eq_ofReal_abs] at hx
      exact (ENNReal.ofReal_le_ofReal_iff (inv_nonneg.2 (by positivity))).1 hx
    · exact ha_int.aestronglyMeasurable
  let b : ℝ → ℂ := fun x => if |a₁ x| ≤ (2 * r)⁻¹ then (a₁ x : ℂ) else 0
  have hb_eq : (fun x => (a₁ x : ℂ)) =ᵐ[volume] b := by
    filter_upwards [ha₁_ae_le] with x hx
    dsimp [b]
    rw [ite_eq_left_iff.2 fun h => absurd hx h]
  rw [eRadialHardyNorm_congr_ae η hb_eq]
  have hb_bdd : ∀ x : ℝ, ‖b x‖ ≤ (2 * r)⁻¹ := fun x => by
    dsimp [b]; split_ifs with hx
    · simpa [Complex.norm_real] using hx
    · rw [norm_zero]; positivity
  have hb_supp : ∀ x ∉ Set.Icc (-r) r, b x = 0 := fun x hx => by
    have hxc : x + c ∉ Metric.ball c r := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_right]
      intro hlt; exact hx (abs_le.1 hlt.le)
    have ha₁0 : a₁ x = 0 := hsupp _ hxc
    simp [b, ha₁0]
  have hb_int : Integrable b volume := ha₁_int.ofReal.congr hb_eq
  have hb_mean : ∫ x : ℝ, b x = 0 := by
    rw [← integral_congr_ae hb_eq]
    change ∫ x : ℝ, Complex.ofRealCLM (a₁ x) = 0
    rw [Complex.ofRealCLM.integral_comp_comm ha₁_int]
    simp [a₁, integral_add_right_eq_self, hmean]
  have hnear : ∀ x : ℝ, radialMaximal η b x ≤ ENNReal.ofReal (2 * r)⁻¹ * eLpNorm η 1 volume := by
    intro x
    rw [radialMaximal_le_iff]
    intro t ht
    have hconv : (b ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 t) x =
        ∫ u : ℝ, b (x - u) * η.dilateL1 t u := by
      rw [convolution_def]
      simpa using (integral_sub_left_eq_self (fun y => b y * η.dilateL1 t (x - y)) volume x).symm
    rw [hconv]
    calc ‖∫ u : ℝ, b (x - u) * η.dilateL1 t u‖ₑ
        ≤ ∫⁻ u : ℝ, ‖b (x - u) * η.dilateL1 t u‖ₑ ∂volume := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ u : ℝ, ENNReal.ofReal (2 * r)⁻¹ * ‖η.dilateL1 t u‖ₑ ∂volume :=
          lintegral_mono fun u => by
            rw [eNorm_mul]
            exact mul_le_mul_of_nonneg_right
              ((ofReal_norm _).symm.le.trans (ENNReal.ofReal_le_ofReal (hb_bdd _))) bot_le
      _ = ENNReal.ofReal (2 * r)⁻¹ * eLpNorm (η.dilateL1 t) 1 volume := by
          rw [lintegral_const_mul _ (η.continuous_dilateL1 t).measurable.eNorm,
            eLpNorm_one_eq_lintegral_eNorm (η.integrable_dilateL1 t).aestronglyMeasurable]
      _ = ENNReal.ofReal (2 * r)⁻¹ * eLpNorm η 1 volume := by rw [η.eLpNorm_dilateL1_one ht.ne']
  set Cη : ℝ := SchwartzMap.seminorm ℝ 2 0 (SchwartzMap.derivCLM ℝ ℂ η)
  have hfar : ∀ x : ℝ, 2 * r < |x| →
      radialMaximal η b x ≤ ENNReal.ofReal ((4 * Cη * r) * |x| ^ (-2 : ℝ)) := by
    intro x hx
    rw [radialMaximal_le_iff]
    intro t ht
    have hcancel : (b ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 t) x =
        ∫ y in Set.Icc (-r) r, b y * (η.dilateL1 t (x - y) - η.dilateL1 t x) := by
      have h1 : ∫ y : ℝ, b y * η.dilateL1 t x = 0 := by
        rw [integral_mul_const, hb_mean, zero_mul]
      have hconv := (convolutionExists_dilateL1 η hb_int t x).integrable
      simp only [ContinuousLinearMap.mul_apply'] at hconv
      have hsub : (b ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 t) x =
          ∫ y : ℝ, b y * (η.dilateL1 t (x - y) - η.dilateL1 t x) := by
        rw [convolution_def]
        simp only [ContinuousLinearMap.mul_apply']
        rw [← sub_zero (∫ y : ℝ, b y * η.dilateL1 t (x - y)), ← h1,
          ← integral_sub hconv (hb_int.mul_const _)]
        simp_rw [mul_sub]
      rw [hsub, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      by_cases hy : y ∈ Set.Icc (-r) r <;> simp [hy, hb_supp]
    have hnorm_conv : ‖(b ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 t) x‖ ≤
        (4 * Cη * r) * |x| ^ (-2 : ℝ) := by
      rw [hcancel]
      have h1 : ‖∫ y in Set.Icc (-r) r, b y * (η.dilateL1 t (x - y) - η.dilateL1 t x)‖ ≤
          ∫ y in Set.Icc (-r) r, (2 * r)⁻¹ * ((4 * Cη * r) / x ^ 2) := by
        refine norm_integral_le_of_norm_le
          (integrableOn_const measure_Icc_lt_top.ne eNorm_ne_top) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        rw [norm_mul]
        exact mul_le_mul (hb_bdd y) (norm_dilateL1_sub_le η hr_pos hx hy ht)
          (norm_nonneg _) (by positivity)
      refine h1.trans_eq ?_
      have hpow : |x| ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
          abs_mul_abs_self, ← sq]
      rw [setIntegral_const, Real.volume_real_Icc, sub_neg_eq_add, ← two_mul,
        max_eq_left (by positivity : 0 ≤ 2 * r), smul_eq_mul, hpow]
      field_simp [hr_pos.ne']
    exact (ofReal_norm _).symm.le.trans (ENNReal.ofReal_le_ofReal hnorm_conv)
  have hcover : (Set.univ : Set ℝ) =
      Set.Icc (-(2 * r)) (2 * r) ∪ (Set.Ioi (2 * r) ∪ Set.Iio (-(2 * r))) := by
    ext x
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Icc, Set.mem_Ioi, Set.mem_Iio, true_iff]
    rcases lt_or_ge x (-(2 * r)) with h1 | h1
    · exact Or.inr (Or.inr h1)
    · rcases le_or_gt x (2 * r) with h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl h2)
  have hIcc_le : ∫⁻ x in Set.Icc (-(2 * r)) (2 * r), radialMaximal η b x ∂volume ≤
      2 * eLpNorm η 1 volume := by
    calc ∫⁻ x in Set.Icc (-(2 * r)) (2 * r), radialMaximal η b x ∂volume
        ≤ ∫⁻ _ in Set.Icc (-(2 * r)) (2 * r),
            (ENNReal.ofReal (2 * r)⁻¹ * eLpNorm η 1 volume) ∂volume :=
          setLIntegral_mono' measurableSet_Icc fun x _ => hnear x
      _ = (ENNReal.ofReal (2 * r)⁻¹ * eLpNorm η 1 volume) *
            volume (Set.Icc (-(2 * r)) (2 * r)) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ = (ENNReal.ofReal (2 * r)⁻¹ * ENNReal.ofReal (4 * r)) * eLpNorm η 1 volume := by
          rw [Real.volume_Icc, show 2 * r - -(2 * r) = 4 * r by ring]; ring
      _ = 2 * eLpNorm η 1 volume := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [hr_pos.ne']; norm_num
  have htail_int : IntegrableOn (fun x : ℝ => (4 * Cη * r) * x ^ (-2 : ℝ))
      (Set.Ioi (2 * r)) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
      (by positivity : 0 < 2 * r)).const_mul _
  have htail_val :
      ∫⁻ x in Set.Ioi (2 * r), ENNReal.ofReal ((4 * Cη * r) * x ^ (-2 : ℝ)) ∂volume =
        2 * ENNReal.ofReal Cη := by
    have hnn : ∀ x ∈ Set.Ioi (2 * r), 0 ≤ (4 * Cη * r) * x ^ (-2 : ℝ) := fun x hx =>
      mul_nonneg (by positivity) (Real.rpow_nonneg ((by positivity : 0 < 2 * r).trans hx).le _)
    have heq : ∫⁻ x in Set.Ioi (2 * r), ENNReal.ofReal ((4 * Cη * r) * x ^ (-2 : ℝ)) ∂volume =
        ENNReal.ofReal (∫ x in Set.Ioi (2 * r), (4 * Cη * r) * x ^ (-2 : ℝ)) :=
      (ofReal_integral_eq_lintegral_ofReal htail_int
        (ae_restrict_of_forall_mem measurableSet_Ioi hnn)).symm
    rw [heq, integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
      (by positivity : 0 < 2 * r)]
    have h2 : -(2 * r) ^ ((-2 : ℝ) + 1) / ((-2 : ℝ) + 1) = (2 * r)⁻¹ := by
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; ring
    rw [h2, show (4 * Cη * r) * (2 * r)⁻¹ = 2 * Cη by field_simp [hr_pos.ne']; ring,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hIoi_le : ∫⁻ x in Set.Ioi (2 * r), radialMaximal η b x ∂volume ≤ 2 * ENNReal.ofReal Cη := by
    calc ∫⁻ x in Set.Ioi (2 * r), radialMaximal η b x ∂volume
        ≤ ∫⁻ x in Set.Ioi (2 * r),
            ENNReal.ofReal ((4 * Cη * r) * x ^ (-2 : ℝ)) ∂volume :=
          setLIntegral_mono' measurableSet_Ioi fun x hx => by
            have hx_pos : 0 < x := (by positivity : 0 < 2 * r).trans hx
            simpa [abs_of_pos hx_pos] using hfar x (by rwa [abs_of_pos hx_pos])
      _ = 2 * ENNReal.ofReal Cη := htail_val
  have hIio_le :
      ∫⁻ x in Set.Iio (-(2 * r)), radialMaximal η b x ∂volume ≤ 2 * ENNReal.ofReal Cη := by
    calc ∫⁻ x in Set.Iio (-(2 * r)), radialMaximal η b x ∂volume
        ≤ ∫⁻ x in Set.Iio (-(2 * r)),
            ENNReal.ofReal ((4 * Cη * r) * (-x) ^ (-2 : ℝ)) ∂volume :=
          setLIntegral_mono' measurableSet_Iio fun x hx => by
            rw [Set.mem_Iio] at hx
            have hx_neg : x < 0 := hx.trans (by linarith)
            simpa [abs_of_neg hx_neg] using hfar x (by rw [abs_of_neg hx_neg]; linarith)
      _ = ∫⁻ u in Set.Ioi (2 * r),
            ENNReal.ofReal ((4 * Cη * r) * u ^ (-2 : ℝ)) ∂volume := by
          have hpre : Set.Iio (-(2 * r)) = Neg.neg ⁻¹' Set.Ioi (2 * r) := by ext x; simp
          rw [hpre]
          exact (Measure.measurePreserving_neg
            (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
              (MeasurableEquiv.neg ℝ).measurableEmbedding
              (fun u : ℝ => ENNReal.ofReal ((4 * Cη * r) * u ^ (-2 : ℝ))) (Set.Ioi (2 * r))
      _ = 2 * ENNReal.ofReal Cη := htail_val
  rw [eRadialHardyNorm_def, ← setLIntegral_univ, hcover]
  calc ∫⁻ x in Set.Icc (-(2 * r)) (2 * r) ∪ (Set.Ioi (2 * r) ∪ Set.Iio (-(2 * r))),
          radialMaximal η b x ∂volume
      ≤ ∫⁻ x in Set.Icc (-(2 * r)) (2 * r), radialMaximal η b x ∂volume +
          ∫⁻ x in Set.Ioi (2 * r) ∪ Set.Iio (-(2 * r)), radialMaximal η b x ∂volume :=
        lintegral_union_le _ _ _
    _ ≤ ∫⁻ x in Set.Icc (-(2 * r)) (2 * r), radialMaximal η b x ∂volume +
          (∫⁻ x in Set.Ioi (2 * r), radialMaximal η b x ∂volume +
            ∫⁻ x in Set.Iio (-(2 * r)), radialMaximal η b x ∂volume) := by
        gcongr; exact lintegral_union_le _ _ _
    _ ≤ 2 * eLpNorm η 1 volume + (2 * ENNReal.ofReal Cη + 2 * ENNReal.ofReal Cη) :=
        add_le_add hIcc_le (add_le_add hIoi_le hIio_le)
    _ = 2 * eLpNorm η 1 volume + 4 * ENNReal.ofReal Cη := by ring

/-- Every real-valued `(1, ∞)`-atomic Hardy function on `ℝ` belongs to the radial Hardy space
`MemRadialHardy η` for any Schwartz test function `η : 𝓢(ℝ, ℂ)` with `∫ x, η x ≠ 0`. -/
theorem memRadialHardy_of_memAtomicHardy_top {η : 𝓢(ℝ, ℂ)} (hη : ∫ x : ℝ, η x ≠ 0)
    {F : ℝ → ℝ} (hF : MemAtomicHardy volume ∞ F) :
    MemRadialHardy η (fun x : ℝ => (F x : ℂ)) := by
  obtain ⟨lam, A, hdec⟩ := hF
  have hC_lt : 2 * eLpNorm η 1 volume +
      4 * ENNReal.ofReal (SchwartzMap.seminorm ℝ 2 0 (SchwartzMap.derivCLM ℝ ℂ η)) < ∞ :=
    ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top (η.eLpNorm_lt_top 1 volume),
      ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top⟩
  let C : ℝ := (2 * eLpNorm η 1 volume +
    4 * ENNReal.ofReal (SchwartzMap.seminorm ℝ 2 0 (SchwartzMap.derivCLM ℝ ℂ η))).toReal
  have hmem_atom : ∀ j, MemRadialHardy η (fun x : ℝ => (A j x : ℂ)) := fun j =>
    ⟨(hdec.2.1 j).integrable.ofReal,
      (eRadialHardyNorm_ballHardyAtom_top_le η (hdec.2.1 j)).trans_lt hC_lt⟩
  let B : ℕ → RadialHardySpace η hη := fun j => (hmem_atom j).toRadialHardySpace hη
  have hB_norm : ∀ j, ‖B j‖ ≤ C := fun j => by
    rw [RadialHardySpace.norm_toRadialHardySpace]
    exact ENNReal.toReal_mono hC_lt.ne (eRadialHardyNorm_ballHardyAtom_top_le η (hdec.2.1 j))
  have hsumm_B : Summable (fun j => lam j • B j) := by
    refine Summable.of_norm_bounded (g := fun j => |lam j| * C) (hdec.1.mul_right C) fun j => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hB_norm j) (abs_nonneg _)
  let G : RadialHardySpace η hη := ∑' j, lam j • B j
  have hG_hasSum : HasSum (fun j => lam j • (B j : Lp ℂ 1 (volume : Measure ℝ)))
      (G : Lp ℂ 1 (volume : Measure ℝ)) := by
    have h1 := hsumm_B.hasSum.map (RadialHardySpace.toLpOneCLM (η := η) (hη := hη))
      (RadialHardySpace.toLpOneCLM (η := η) (hη := hη)).continuous
    simpa [Function.comp_def, RadialHardySpace.toLpOneCLM_apply,
      ContinuousLinearMap.map_smul] using h1
  have hF_int : Integrable F volume := hdec.integrable le_top
  have hF_hasSum : HasSum (fun j => lam j • (B j : Lp ℂ 1 (volume : Measure ℝ)))
      (hF_int.ofReal.toL1 (fun x : ℝ => (F x : ℂ))) := by
    rw [HasSum]
    change Filter.Tendsto (fun s : Finset ℕ => ∑ j ∈ s, lam j • (B j : Lp ℂ 1 (volume : Measure ℝ)))
      Filter.atTop (𝓝 (hF_int.ofReal.toL1 (fun x : ℝ => (F x : ℂ))))
    rw [Metric.tendsto_atTop]
    intro ε hε
    have ht1 : Filter.Tendsto (fun s : Finset ℕ =>
        (eLpNorm (fun x => F x - ∑ j ∈ s, lam j • A j x) 1 volume).toReal)
        Filter.atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hdec.tendsto_eLpNorm_one_sub_sum le_top)
    obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.1 ht1 ε hε
    refine ⟨s₀, fun s hs => ?_⟩
    have hsum_int : ∀ s : Finset ℕ,
        Integrable (fun x : ℝ => ((∑ j ∈ s, lam j • A j x : ℝ) : ℂ)) volume := fun s =>
      (integrable_finsetSum s fun j _ => (hdec.2.1 j).integrable.smul (lam j)).ofReal
    have hsum_eq : ∀ s : Finset ℕ, ∑ j ∈ s, lam j • (B j : Lp ℂ 1 (volume : Measure ℝ)) =
        (hsum_int s).toL1 (fun x : ℝ => ((∑ j ∈ s, lam j • A j x : ℝ) : ℂ)) := by
      intro s
      induction s using Finset.induction with
      | empty =>
          refine Lp.ext ?_
          filter_upwards [Lp.coeFn_zero ℂ 1 (volume : Measure ℝ),
            (hsum_int ∅).coeFn_toL1] with x hx0 hx_int
          simp only [Finset.sum_empty, Pi.zero_apply] at hx0 hx_int ⊢
          rw [hx0, hx_int]
          simp
      | @insert j s hj ih =>
          rw [Finset.sum_insert hj, ih]
          have hBj : (B j : Lp ℂ 1 (volume : Measure ℝ)) =
              (hdec.2.1 j).integrable.ofReal.toL1 (fun x => (A j x : ℂ)) :=
            RadialHardySpace.toLp_toRadialHardySpace (hmem_atom j)
          have hBj_ae : ((B j : Lp ℂ 1 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
              fun x => (A j x : ℂ) := by
            rw [hBj]; exact (hdec.2.1 j).integrable.ofReal.coeFn_toL1
          refine Lp.ext ?_
          filter_upwards [Lp.coeFn_add (lam j • (B j : Lp ℂ 1 (volume : Measure ℝ)))
              ((hsum_int s).toL1 (fun x : ℝ => ((∑ i ∈ s, lam i • A i x : ℝ) : ℂ))),
            Lp.coeFn_smul (lam j) (B j : Lp ℂ 1 (volume : Measure ℝ)),
            hBj_ae, (hsum_int s).coeFn_toL1, (hsum_int (insert j s)).coeFn_toL1]
            with x hx_add hx_smul hx_Bj hx_s hx_ins
          simp only [Pi.add_apply, Pi.smul_apply] at hx_add hx_smul
          rw [hx_add, hx_smul, hx_Bj, hx_s, hx_ins, Finset.sum_insert hj]
          simp [smul_eq_mul]
    rw [hsum_eq s, dist_comm, dist_eq_norm, Lp.norm_def]
    have hF_ae : ((hF_int.ofReal.toL1 (fun x : ℝ => (F x : ℂ)) :
        Lp ℂ 1 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] fun x : ℝ => (F x : ℂ) :=
      hF_int.ofReal.coeFn_toL1
    have hsub_ae : ((hF_int.ofReal.toL1 (fun x : ℝ => (F x : ℂ)) -
        (hsum_int s).toL1 (fun x : ℝ => ((∑ j ∈ s, lam j • A j x : ℝ) : ℂ)) :
          Lp ℂ 1 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
        fun x : ℝ => (F x : ℂ) - ((∑ j ∈ s, lam j • A j x : ℝ) : ℂ) := by
      filter_upwards [Lp.coeFn_sub (hF_int.ofReal.toL1 (fun x : ℝ => (F x : ℂ)))
          ((hsum_int s).toL1 (fun x : ℝ => ((∑ j ∈ s, lam j • A j x : ℝ) : ℂ))),
        hF_ae, (hsum_int s).coeFn_toL1] with x hx_sub hx_F hx_s
      simp only [Pi.sub_apply] at hx_sub
      rw [hx_sub, hx_F, hx_s]
    rw [eLpNorm_congr_ae hsub_ae]
    have h_int_diff : Integrable (fun x : ℝ => F x - ∑ j ∈ s, lam j • A j x) volume :=
      hF_int.sub (integrable_finsetSum s fun j _ => (hdec.2.1 j).integrable.smul (lam j))
    have heLp : eLpNorm (fun x => ((F x : ℂ) - ((∑ j ∈ s, lam j • A j x : ℝ) : ℂ))) 1 volume =
        eLpNorm (fun x => F x - ∑ j ∈ s, lam j • A j x) 1 volume := by
      refine eLpNorm_congr_norm_ae
        (hF_int.ofReal.sub (hsum_int s)).aestronglyMeasurable
        h_int_diff.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [← Complex.ofReal_sub, Complex.norm_real]
    rw [heLp]
    simpa [Real.dist_eq] using hs₀ s hs
  have hG_eq : (G : Lp ℂ 1 (volume : Measure ℝ)) =
      hF_int.ofReal.toL1 (fun x : ℝ => (F x : ℂ)) :=
    hG_hasSum.unique hF_hasSum
  have hae : (G : ℝ → ℂ) =ᵐ[volume] fun x : ℝ => (F x : ℂ) := by
    have h1 : (G : ℝ → ℂ) =ᵐ[volume] (G : Lp ℂ 1 (volume : Measure ℝ)) :=
      Filter.EventuallyEq.rfl
    exact h1.trans (hG_eq ▸ hF_int.ofReal.coeFn_toL1)
  exact G.memRadialHardy.congr_ae hae

/-- For a one-dimensional discrete `(1, ∞, 0)`-atomic Hardy function `f : (Fin 1 → ℤ) → ℝ`,
its piecewise-constant Boza–Carro extension onto `ℝ` belongs to `MemRadialHardy η` for any
Schwartz test function `η : 𝓢(ℝ, ℂ)` with `∫ x, η x ≠ 0`. -/
theorem memRadialHardy_extension1D {η : 𝓢(ℝ, ℂ)} (hη : ∫ x : ℝ, η x ≠ 0)
    {f : (Fin 1 → ℤ) → ℝ} (hf : MemDiscreteAtomicHardy 1 ⊤ 0 f) :
    MemRadialHardy η (fun x : ℝ => (bozaCarroExtend f (WithLp.toLp 2 (fun _ => x)) : ℂ)) := by
  have hcont := memDiscreteAtomicHardy_extension hf
  obtain ⟨lam, A, hdec⟩ := hcont
  let e : ℝ → EuclideanSpace ℝ (Fin 1) := fun x => WithLp.toLp 2 (fun _ => x)
  let eInv : EuclideanSpace ℝ (Fin 1) → ℝ := fun y => y 0
  have he_mp : MeasurePreserving e volume volume := by
    have h1 : MeasurePreserving (WithLp.toLp 2 : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1))
        volume volume := PiLp.volume_preserving_toLp (Fin 1)
    have h2 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm volume volume :=
      (volume_preserving_funUnique (Fin 1) ℝ).symm
    exact h1.comp h2
  have heInv_mp : MeasurePreserving eInv volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  let me : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    { toFun := e
      invFun := eInv
      left_inv := fun _ => rfl
      right_inv := fun y => by ext i; fin_cases i; rfl
      measurable_toFun := he_mp.measurable
      measurable_invFun := heInv_mp.measurable }
  have he_dist : ∀ x y : ℝ, dist (e x) (e y) = dist x y := fun x y => by
    rw [dist_eq_norm, dist_eq_norm, PiLp.norm_eq_of_L2]
    simp [e, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have hF_atom : ∀ j, IsBallHardyAtom volume ∞ (fun x : ℝ => A j (e x)) := by
    intro j
    obtain ⟨hA_int, c, r, hr_pos, hB0, hBtop, hsupp, hmean, hnorm⟩ := hdec.2.1 j
    have he_eq : e (eInv c) = c := me.right_inv c
    have hpre_ball : e ⁻¹' Metric.ball c r = Metric.ball (eInv c) r := by
      ext x
      rw [Set.mem_preimage, Metric.mem_ball, Metric.mem_ball, ← he_eq, he_dist]
    have hvol_ball : volume (Metric.ball (eInv c) r) = volume (Metric.ball c r) := by
      rw [← hpre_ball, he_mp.measure_preimage measurableSet_ball.nullMeasurableSet]
    refine ⟨he_mp.integrable_comp_of_integrable hA_int, eInv c, r, hr_pos,
      hvol_ball ▸ hB0, hvol_ball ▸ hBtop, ?_, ?_, ?_⟩
    · intro x hx
      refine hsupp (e x) ?_
      rwa [← Set.mem_preimage, hpre_ball]
    · calc ∫ x : ℝ, A j (e x)
          = ∫ y : EuclideanSpace ℝ (Fin 1), A j y :=
            he_mp.integral_comp me.measurableEmbedding (A j)
        _ = 0 := hmean
    · rw [eLpNorm_exponent_top] at hnorm ⊢
      · refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
        have hae := he_mp.quasiMeasurePreserving.ae (ae_le_eLpNormEssSup (f := A j) (μ := volume))
        filter_upwards [hae] with x hx
        exact hx.trans (hvol_ball ▸ hnorm)
      · exact (he_mp.integrable_comp_of_integrable hA_int).aestronglyMeasurable
      · exact hA_int.aestronglyMeasurable
  have hF_mem : MemAtomicHardy volume ∞ (fun x : ℝ => bozaCarroExtend f (e x)) := by
    refine ⟨lam, fun j x => A j (e x), hdec.1, hF_atom, ?_⟩
    exact he_mp.quasiMeasurePreserving.ae hdec.2.2
  exact memRadialHardy_of_memAtomicHardy_top hη hF_mem

end

end PaperLib.DiscreteHardy
