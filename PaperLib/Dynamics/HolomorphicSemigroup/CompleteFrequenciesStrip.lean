module

public import PaperLib.Dynamics.HolomorphicSemigroup.CompleteFrequenciesBase

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Classification

/-!
# Unconditional Complete Frequencies on Horizontal Strips

This module proves, in Lean with standard axioms, that every open horizontal strip
`Ω = {w : ℂ | a < w.im ∧ w.im < b}` (`a < b`) satisfies `Complex.HasWeakStarCompleteFrequencies Ω`
and hence `Complex.IsHorizontalStrip.dense_span_exp_diskHardySpace` (`1 ≤ p < ∞`).

The proof proceeds via:
1. Affine rescaling `h₀(z) = (π / (b - a)) * (h z - ((a + b) / 2) * I)` onto the canonical strip
   `S₀ = {w : ℂ | |w.im| < π / 2}`.
2. Laplace-transform annihilation of resolvents `(ζ - h₀ z)⁻¹` (`|ζ.im| > π / 2`).
3. Horizontal-strip Cauchy integral representation of damped conformal powers
   `F_{ε,n}(w) = (2 / (exp (ε w) + exp (-ε w))) * tanhHalf(w) ^ n` along lines `Im ζ = ± 7π / 12`.
4. Passing `ε → 0⁺` via dominated convergence and the Möbius-automorphism classification of
   `Γ = tanhHalf ∘ h₀` to obtain annihilation of all powers `z ^ k` and hence every bounded
   holomorphic function on `Metric.ball (0 : ℂ) 1` via Taylor series.

## Main declarations

- `Complex.tanhHalf`, `Complex.artanhLog`, `Complex.differentiableOn_tanhHalf_wide`,
  `Complex.bijOn_tanhHalf_canonStrip`, `Complex.norm_sechEps_bounds`
- `Complex.boundaryPairing_sechMulTanhHalfPow_eq_zero`,
  `Complex.boundaryPairing_eq_zero_of_ann_mobius_powers`
- `Complex.IsHorizontalStrip.hasWeakStarCompleteFrequencies`,
  `Complex.IsHorizontalStrip.dense_span_exp_diskHardySpace`
-/

public section

noncomputable section

open AddCircle Bornology Filter MeasureTheory Metric PolydiscHardyCore Set Topology
open scoped ComplexConjugate ENNReal Interval NNReal Real

namespace Complex

section HorizontalStripCompleteFrequencies

private instance instFactZeroLtOneStrip : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private lemma radialSeq_mem_Ico' (n : ℕ) : (1 - ((n : ℝ) + 2)⁻¹) ∈ Ico (0 : ℝ) 1 :=
  ⟨by linarith [inv_lt_one_of_one_lt₀ (show (1 : ℝ) < (n : ℝ) + 2 by linarith)],
    by linarith [inv_pos.mpr (show (0 : ℝ) < (n : ℝ) + 2 by positivity)]⟩

private lemma tendsto_radialSeq_nhdsLT_one' :
    Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹) atTop (𝓝[<] (1 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ (radialSeq_mem_Ico' n).2⟩
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using tendsto_const_nhds.sub hinv

private lemma mul_circleChar_mem_ball'' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_circleChar,
    mul_one]; exact hr1

private lemma one_sub_mem_slitPlane' {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - z ∈ Complex.slitPlane := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  rw [sub_re, one_re]; linarith [Complex.re_le_norm z]

private lemma integrable_mul_of_ae_norm_le' {a u : AddCircle (1 : ℝ) → ℂ} {B : ℝ}
    (ha : Integrable a unitCircleMeasure) (hu_m : AEStronglyMeasurable u unitCircleMeasure)
    (hu_bd : ∀ᵐ θ ∂unitCircleMeasure, ‖u θ‖ ≤ B) :
    Integrable (fun θ ↦ a θ * u θ) unitCircleMeasure :=
  Integrable.mono' (ha.norm.const_mul (max B 0)) (ha.aestronglyMeasurable.mul hu_m)
    (hu_bd.mono fun θ hθ ↦ by
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hθ.trans (le_max_left B 0)) (norm_nonneg _))

/-- Cayley–hyperbolic tangent biholomorphism
`w ↦ (exp w - 1) / (exp w + 1)` mapping `{w : ℂ | |w.im| < π / 2}` onto `ball 0 1`. -/
@[expose] def tanhHalf (w : ℂ) : ℂ := (Complex.exp w - 1) / (Complex.exp w + 1)

/-- Definitional formula for `Complex.tanhHalf`. -/
theorem tanhHalf_def (w : ℂ) : tanhHalf w = (Complex.exp w - 1) / (Complex.exp w + 1) := rfl

/-- Principal inverse `z ↦ log ((1 + z) / (1 - z))` of `Complex.tanhHalf` on `ball 0 1`. -/
@[expose] def artanhLog (z : ℂ) : ℂ := Complex.log ((1 + z) / (1 - z))

/-- Definitional formula for `Complex.artanhLog`. -/
theorem artanhLog_def (z : ℂ) : artanhLog z = Complex.log ((1 + z) / (1 - z)) := rfl

private lemma norm_exp_add_one_ge_half {w : ℂ} (hw : |w.im| ≤ 2 * Real.pi / 3) :
    (1 / 2 : ℝ) ≤ ‖Complex.exp w + 1‖ := by
  have hcos_val : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hcos_ge : -(1 / 2 : ℝ) ≤ Real.cos w.im := by
    rw [← Real.cos_abs w.im, ← hcos_val]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, hw.trans (by linarith [Real.pi_pos])⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hw
  have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖Complex.exp w + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, exp_re, one_re, add_im, exp_im, one_im, add_zero]
    nlinarith [Real.sin_sq_add_cos_sq w.im, Real.exp_pos w.re, sq_nonneg (Real.exp w.re - 1 / 2)]
  nlinarith [norm_nonneg (Complex.exp w + 1)]

private lemma exp_add_one_ne_zero_of_im_le {w : ℂ} (hw : |w.im| ≤ 2 * Real.pi / 3) :
    Complex.exp w + 1 ≠ 0 := fun h0 ↦ by
  have := norm_exp_add_one_ge_half hw; rw [h0, norm_zero] at this; linarith

private lemma norm_tanhHalf_le_five {w : ℂ} (hw : |w.im| ≤ 2 * Real.pi / 3) :
    ‖tanhHalf w‖ ≤ 5 := by
  have hne := exp_add_one_ne_zero_of_im_le hw
  have hge := norm_exp_add_one_ge_half hw
  rw [show tanhHalf w = 1 - 2 / (Complex.exp w + 1) by dsimp [tanhHalf]; field_simp [hne]; ring]
  calc ‖(1 : ℂ) - 2 / (Complex.exp w + 1)‖
      ≤ ‖(1 : ℂ)‖ + ‖(2 : ℂ) / (Complex.exp w + 1)‖ := norm_sub_le _ _
    _ = 1 + 2 / ‖Complex.exp w + 1‖ := by rw [norm_one, norm_div, Complex.norm_ofNat]
    _ ≤ 1 + 2 / (1 / 2 : ℝ) := by gcongr
    _ = 5 := by norm_num

/-- Holomorphicity of `Complex.tanhHalf` on the wider strip `{w : ℂ | |w.im| < 2 * π / 3}`. -/
theorem differentiableOn_tanhHalf_wide :
    DifferentiableOn ℂ tanhHalf {w : ℂ | |w.im| < 2 * Real.pi / 3} := fun _ hw ↦
  ((Complex.differentiableAt_exp.sub (differentiableAt_const 1)).div
    (Complex.differentiableAt_exp.add (differentiableAt_const 1))
    (exp_add_one_ne_zero_of_im_le hw.le)).differentiableWithinAt

private lemma cayley_re_eq (z : ℂ) :
    ((1 + z) / (1 - z)).re = (1 - ‖z‖ ^ 2) / Complex.normSq (1 - z) := by
  rw [Complex.div_re, Complex.add_re, Complex.one_re, Complex.sub_re, Complex.one_re,
    Complex.add_im, Complex.one_im, zero_add, Complex.sub_im, Complex.one_im, zero_sub,
    ← add_div, Complex.sq_norm, Complex.normSq_apply z]
  congr 1; ring

/-- Biholomorphism properties of `Complex.tanhHalf` and `Complex.artanhLog` between the canonical
strip `{w : ℂ | |w.im| < π / 2}` and `Metric.ball (0 : ℂ) 1`. -/
theorem bijOn_tanhHalf_canonStrip :
    BijOn tanhHalf {w : ℂ | |w.im| < Real.pi / 2} (ball (0 : ℂ) 1) ∧
      MapsTo artanhLog (ball (0 : ℂ) 1) {w : ℂ | |w.im| < Real.pi / 2} ∧
      DifferentiableOn ℂ artanhLog (ball (0 : ℂ) 1) ∧
      LeftInvOn artanhLog tanhHalf {w : ℂ | |w.im| < Real.pi / 2} ∧
      RightInvOn artanhLog tanhHalf (ball (0 : ℂ) 1) := by
  have hmaps_t : MapsTo tanhHalf {w : ℂ | |w.im| < Real.pi / 2} (ball (0 : ℂ) 1) := fun w hw ↦ by
    have hw' : |w.im| < Real.pi / 2 := hw
    have hne := exp_add_one_ne_zero_of_im_le (hw'.le.trans (by linarith [Real.pi_pos]))
    have hre_pos : 0 < (Complex.exp w).re := by
      rw [Complex.exp_re]
      exact mul_pos (Real.exp_pos w.re)
        (Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hw').1, (abs_lt.mp hw').2⟩)
    rw [mem_ball_zero_iff, tanhHalf, norm_div, div_lt_one (norm_pos_iff.mpr hne)]
    have hdiff_sq : ‖Complex.exp w + 1‖ ^ 2 - ‖Complex.exp w - 1‖ ^ 2 = 4 * (Complex.exp w).re := by
      simp only [Complex.sq_norm, Complex.normSq_apply, add_re, sub_re, one_re, add_im, sub_im,
        one_im, add_zero, sub_zero]; ring
    nlinarith [norm_nonneg (Complex.exp w + 1), norm_nonneg (Complex.exp w - 1)]
  have hcayley_re : ∀ z ∈ ball (0 : ℂ) 1, 0 < ((1 + z) / (1 - z)).re := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1mz : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane' hz)
    rw [cayley_re_eq z]
    exact div_pos (by nlinarith [norm_nonneg z]) (Complex.normSq_pos.mpr h1mz)
  have hmaps_a : MapsTo artanhLog (ball (0 : ℂ) 1) {w : ℂ | |w.im| < Real.pi / 2} := fun z hz ↦ by
    simp only [Set.mem_ofPred_eq, artanhLog, Complex.log_im]
    exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hcayley_re z hz))
  have hdiff_a : DifferentiableOn ℂ artanhLog (ball (0 : ℂ) 1) := fun z hz ↦
    ((Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl (hcayley_re z hz)))
      ).differentiableAt.comp z (((differentiableAt_const 1).add differentiableAt_id).div
        ((differentiableAt_const 1).sub differentiableAt_id)
        (Complex.slitPlane_ne_zero (one_sub_mem_slitPlane' hz)))).differentiableWithinAt
  have hleft : LeftInvOn artanhLog tanhHalf {w : ℂ | |w.im| < Real.pi / 2} := fun w hw ↦ by
    have hw' : |w.im| < Real.pi / 2 := hw
    have hne := exp_add_one_ne_zero_of_im_le (hw'.le.trans (by linarith [Real.pi_pos]))
    have h1mt : 1 - tanhHalf w ≠ 0 := by
      rw [show 1 - tanhHalf w = 2 / (Complex.exp w + 1) by dsimp [tanhHalf]; field_simp [hne]; ring]
      exact div_ne_zero two_ne_zero hne
    dsimp [artanhLog]
    rw [show (1 + tanhHalf w) / (1 - tanhHalf w) = Complex.exp w by
      dsimp [tanhHalf]; field_simp [hne, h1mt]; ring]
    exact Complex.log_exp (by linarith [(abs_lt.mp hw').1, Real.pi_pos])
      (by linarith [(abs_lt.mp hw').2, Real.pi_pos])
  have hright : RightInvOn artanhLog tanhHalf (ball (0 : ℂ) 1) := fun z hz ↦ by
    have h1mz : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane' hz)
    have hq_ne : (1 + z) / (1 - z) ≠ 0 :=
      Complex.slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr (Or.inl (hcayley_re z hz)))
    dsimp [tanhHalf, artanhLog]; rw [Complex.exp_log hq_ne]
    rw [show (1 + z) / (1 - z) - 1 = 2 * z / (1 - z) by field_simp [h1mz]; ring,
      show (1 + z) / (1 - z) + 1 = 2 / (1 - z) by field_simp [h1mz]; ring]
    field_simp [h1mz]
  exact ⟨⟨hmaps_t, hleft.injOn, fun z hz ↦ ⟨artanhLog z, hmaps_a hz, hright hz⟩⟩,
    hmaps_a, hdiff_a, hleft, hright⟩

/-- Lower and upper bounds on `2 / (exp (ε w) + exp (-ε w))` on `{w : ℂ | |w.im| ≤ 2 * π / 3}`
for `0 < ε ≤ 1 / 3`. -/
theorem norm_sechEps_bounds {ε : ℝ} (hε0 : 0 < ε) (hε3 : ε ≤ 1 / 3) {w : ℂ}
    (hw : |w.im| ≤ 2 * Real.pi / 3) :
    Complex.exp ((ε : ℂ) * w) + Complex.exp (-((ε : ℂ) * w)) ≠ 0 ∧
      ‖(2 : ℂ) / (Complex.exp ((ε : ℂ) * w) + Complex.exp (-((ε : ℂ) * w)))‖ ≤ 2 ∧
      ‖(2 : ℂ) / (Complex.exp ((ε : ℂ) * w) + Complex.exp (-((ε : ℂ) * w)))‖ ≤
        2 * Real.exp (-ε * |w.re|) := by
  set u : ℝ := ε * w.re; set v : ℝ := ε * w.im
  have hv_bd : |2 * v| < Real.pi / 2 := by
    rw [abs_mul, abs_of_pos two_pos, show v = ε * w.im from rfl, abs_mul, abs_of_pos hε0]
    nlinarith [Real.pi_pos, abs_nonneg w.im]
  have hcos2v : 0 < Real.cos (2 * v) :=
    Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hv_bd).1, (abs_lt.mp hv_bd).2⟩
  set D : ℂ := Complex.exp ((ε : ℂ) * w) + Complex.exp (-((ε : ℂ) * w))
  have he_inv : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he2 : Real.exp (2 * u) = Real.exp u ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have he2n : Real.exp (-(2 * u)) = Real.exp (-u) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have hD_sq : ‖D‖ ^ 2 = Real.exp (2 * u) + Real.exp (-(2 * u)) + 2 * Real.cos (2 * v) := by
    have hew : (ε : ℂ) * w = (u : ℂ) + (v : ℂ) * I := by apply Complex.ext <;> simp [u, v]
    have hnew : -((u : ℂ) + (v : ℂ) * I) = ((-u : ℝ) : ℂ) + ((-v : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [Complex.sq_norm, Complex.normSq_apply]; dsimp only [D]; rw [hew, hnew]
    simp only [add_re, exp_add_mul_I, exp_ofReal_re, exp_ofReal_im, mul_re, cos_ofReal_re,
      cos_ofReal_im, mul_im, sin_ofReal_re, sin_ofReal_im, I_re, I_im, mul_zero, sub_zero,
      mul_one, add_zero, zero_mul, add_im, Real.cos_neg, Real.sin_neg]
    rw [he2, he2n]; nlinarith [Real.sin_sq_add_cos_sq v, Real.cos_two_mul v]
  have hD_ge_one : 1 ≤ ‖D‖ := by
    have : 2 ≤ ‖D‖ ^ 2 := by
      rw [hD_sq, he2, he2n]; nlinarith [sq_nonneg (Real.exp u - Real.exp (-u))]
    nlinarith [norm_nonneg D]
  have hD_ne : D ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hD_ge_one; linarith
  have hD_ge_exp : Real.exp (ε * |w.re|) ≤ ‖D‖ := by
    have hsq_exp : Real.exp (ε * |w.re|) ^ 2 ≤ ‖D‖ ^ 2 := by
      rw [← Real.exp_nat_mul]
      rcases le_or_gt 0 w.re with hre | hre
      · rw [abs_of_nonneg hre, show (2 : ℕ) * (ε * w.re) = 2 * u by push_cast; ring]
        nlinarith [Real.exp_pos (-(2 * u))]
      · rw [abs_of_neg hre, show (2 : ℕ) * (ε * -w.re) = -(2 * u) by push_cast; ring]
        nlinarith [Real.exp_pos (2 * u)]
    nlinarith [norm_nonneg D, Real.exp_pos (ε * |w.re|)]
  exact ⟨hD_ne, (by rw [norm_div, Complex.norm_ofNat]; exact
      (div_le_div_of_nonneg_left zero_le_two zero_lt_one hD_ge_one).trans_eq (div_one 2)),
    by rw [norm_div, Complex.norm_ofNat, neg_mul, Real.exp_neg, ← div_eq_mul_inv]
       exact div_le_div_of_nonneg_left zero_le_two (Real.exp_pos _) hD_ge_exp⟩

private lemma tendsto_lower_cauchy_kernel {z₀ : ℂ} (hz₀ : z₀.im < 0) :
    Tendsto (fun R : ℝ ↦ ∫ x : ℝ in (-R)..R, (((x : ℂ) + z₀)⁻¹))
      atTop (𝓝 ((Real.pi : ℂ) * I)) := by
  have hre : ∀ x : ℝ, 0 < (I * ((x : ℂ) + z₀)).re := fun x ↦ by simp; linarith
  have hint_eq : ∀ R : ℝ, 0 < R →
      ∫ x : ℝ in (-R)..R, (((x : ℂ) + z₀)⁻¹) =
        Complex.log (I + I * z₀ / (R : ℂ)) - Complex.log (-I + I * z₀ / (R : ℂ)) := fun R hR ↦ by
    have hd : ∀ x ∈ uIcc (-R) R,
        HasDerivAt (fun t : ℝ ↦ Complex.log (I * ((t : ℂ) + z₀))) (((x : ℂ) + z₀)⁻¹) x :=
      fun x _ ↦ by
        have hslit : I * ((x : ℂ) + z₀) ∈ Complex.slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inl (hre x))
        have hne : (x : ℂ) + z₀ ≠ 0 := fun h0 ↦ by
          have := hre x; rw [h0, mul_zero, zero_re] at this; exact lt_irrefl 0 this
        have hlin : HasDerivAt (fun t : ℝ ↦ I * ((t : ℂ) + z₀)) I x := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const z₀).const_mul I
        have hcomp : HasDerivAt (fun t : ℝ ↦ Complex.log (I * ((t : ℂ) + z₀)))
            ((I * ((x : ℂ) + z₀))⁻¹ * I) x :=
          HasDerivAt.comp x (Complex.hasDerivAt_log hslit) hlin
        exact hcomp.congr_deriv (by field_simp [hne, I_ne_zero])
    have hint : IntervalIntegrable (fun x : ℝ ↦ (((x : ℂ) + z₀)⁻¹)) volume (-R) R :=
      (ContinuousOn.inv₀ (by fun_prop) fun x _ h0 ↦ by
        have := hre x; rw [h0, mul_zero, zero_re] at this; exact lt_irrefl 0 this
      ).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hm1 : I * ((R : ℂ) + z₀) = (R : ℂ) * (I + I * z₀ / (R : ℂ)) := by field_simp [hR_ne]
    have hm2 : I * (((-R : ℝ) : ℂ) + z₀) = (R : ℂ) * (-I + I * z₀ / (R : ℂ)) := by
      push_cast; field_simp [hR_ne]
    have h1_ne : I + I * z₀ / (R : ℂ) ≠ 0 := fun h0 ↦ by
      have := hre R; rw [hm1, h0, mul_zero, zero_re] at this; exact lt_irrefl 0 this
    have h2_ne : -I + I * z₀ / (R : ℂ) ≠ 0 := fun h0 ↦ by
      have := hre (-R); rw [hm2, h0, mul_zero, zero_re] at this; exact lt_irrefl 0 this
    rw [hm1, hm2, Complex.log_ofReal_mul hR h1_ne, Complex.log_ofReal_mul hR h2_ne]; ring
  have hdiv : Tendsto (fun R : ℝ ↦ I * z₀ / (R : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hc : Tendsto (fun R : ℝ ↦ ‖I * z₀‖ / R) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := ‖I * z₀‖)).div_atTop tendsto_id
    refine hc.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hI_slit : I ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr one_ne_zero)
  have hnI_slit : -I ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (neg_ne_zero.mpr one_ne_zero))
  have hlim := (((continuousAt_clog hI_slit).tendsto.comp
      (by simpa using tendsto_const_nhds.add hdiv)).sub
      ((continuousAt_clog hnI_slit).tendsto.comp
        (by simpa using tendsto_const_nhds.add hdiv)))
  rw [Complex.log_I, Complex.log_neg_I,
    show (Real.pi : ℂ) / 2 * I - -((Real.pi : ℂ) / 2) * I = (Real.pi : ℂ) * I by ring] at hlim
  exact hlim.congr' (Filter.mem_of_superset (Ioi_mem_atTop (0 : ℝ)) fun R hR ↦ (hint_eq R hR).symm)

private lemma tendsto_horizontal_cauchy_kernel {c : ℝ} {w : ℂ} (hw : |w.im| < c) :
    Tendsto (fun R : ℝ ↦
      (∫ x : ℝ in (-R)..R, (((x : ℂ) - (c : ℂ) * I - w)⁻¹)) -
        (∫ x : ℝ in (-R)..R, (((x : ℂ) + (c : ℂ) * I - w)⁻¹)))
      atTop (𝓝 (2 * (Real.pi : ℂ) * I)) := by
  have hb := tendsto_lower_cauchy_kernel (z₀ := -(c : ℂ) * I - w)
    (by simp; linarith [(abs_lt.mp hw).1])
  have ht := (tendsto_lower_cauchy_kernel (z₀ := -(c : ℂ) * I + w)
    (by simp; linarith [(abs_lt.mp hw).2])).neg
  have ht' : Tendsto (fun R : ℝ ↦ ∫ x : ℝ in (-R)..R, (((x : ℂ) + (c : ℂ) * I - w)⁻¹))
      atTop (𝓝 (-((Real.pi : ℂ) * I))) := ht.congr fun R ↦ by
    have hcomp : ∫ x : ℝ in (-R)..R, ((((-x : ℝ) : ℂ) + (c : ℂ) * I - w)⁻¹) =
        ∫ x : ℝ in (-R)..R, (((x : ℂ) + (c : ℂ) * I - w)⁻¹) := by
      simpa only [neg_neg] using intervalIntegral.integral_comp_neg
        (f := fun x : ℝ ↦ (((x : ℂ) + (c : ℂ) * I - w)⁻¹)) (a := -R) (b := R)
    rw [← intervalIntegral.integral_neg, ← hcomp]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      simp only [ofReal_neg, ← inv_neg]; congr 1; ring
  have hsub := hb.sub ht'
  rw [show (Real.pi : ℂ) * I - -((Real.pi : ℂ) * I) = 2 * (Real.pi : ℂ) * I by ring] at hsub
  refine hsub.congr fun R ↦ ?_
  congr 1; exact intervalIntegral.integral_congr fun x _ ↦ by congr 1; ring

private lemma integrable_exp_neg_mul_abs {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x : ℝ ↦ Real.exp (-ε * |x|)) volume := by
  rw [← integrableOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 from (Iic_union_Ioi).symm]
  refine IntegrableOn.union
    ((integrableOn_exp_mul_Iic hε 0).congr_fun
      (fun x hx ↦ by rw [abs_of_nonpos hx, mul_neg, neg_mul, neg_neg]) measurableSet_Iic)
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0).congr_fun
      (fun x (hx : 0 < x) ↦ by rw [abs_of_pos hx]) measurableSet_Ioi)

private lemma cauchy_horizontal_strip_formula {ε : ℝ} (hε0 : 0 < ε) (hε3 : ε ≤ 1 / 3) (n : ℕ)
    {w : ℂ} (hw : |w.im| < Real.pi / 2) :
    let F : ℂ → ℂ := fun ζ ↦
      ((2 : ℂ) / (Complex.exp ((ε : ℂ) * ζ) + Complex.exp (-((ε : ℂ) * ζ)))) * tanhHalf ζ ^ n
    let c : ℝ := 7 * Real.pi / 12
    F w = (2 * (Real.pi : ℂ) * I)⁻¹ *
      ∫ x : ℝ, (F ((x : ℂ) - (c : ℂ) * I) / ((x : ℂ) - (c : ℂ) * I - w) -
        F ((x : ℂ) + (c : ℂ) * I) / ((x : ℂ) + (c : ℂ) * I - w)) := by
  intro F c
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc_gt : |w.im| < c := hw.trans (by dsimp [c]; linarith)
  have hc_lt : c < 2 * Real.pi / 3 := by dsimp [c]; linarith
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hF_diff : DifferentiableOn ℂ F {ζ : ℂ | |ζ.im| < 2 * Real.pi / 3} := fun ζ hζ ↦ by
    have hD_ne := (norm_sechEps_bounds hε0 hε3 (show |ζ.im| < 2 * Real.pi / 3 from hζ).le).1
    have hsech : DifferentiableAt ℂ
        (fun u : ℂ ↦ (2 : ℂ) / (Complex.exp ((ε : ℂ) * u) + Complex.exp (-((ε : ℂ) * u)))) ζ :=
      (differentiableAt_const 2).div
        ((Complex.differentiableAt_exp.comp ζ
            ((differentiableAt_const _).mul differentiableAt_id)).add
          (Complex.differentiableAt_exp.comp ζ
            (((differentiableAt_const _).mul differentiableAt_id).neg))) hD_ne
    exact (hsech.mul (((differentiableOn_tanhHalf_wide.differentiableAt
      ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds hζ)).pow
        n))).differentiableWithinAt
  have hF_bd : ∀ ζ : ℂ, |ζ.im| ≤ 2 * Real.pi / 3 →
      ‖F ζ‖ ≤ (2 * (5 : ℝ) ^ n) * Real.exp (-ε * |ζ.re|) := fun ζ hζ ↦ by
    dsimp [F]; rw [norm_mul, norm_pow]
    calc ‖(2 : ℂ) / (Complex.exp ((ε : ℂ) * ζ) + Complex.exp (-((ε : ℂ) * ζ)))‖ * ‖tanhHalf ζ‖ ^ n
        ≤ (2 * Real.exp (-ε * |ζ.re|)) * (5 : ℝ) ^ n :=
          mul_le_mul (norm_sechEps_bounds hε0 hε3 hζ).2.2
            (pow_le_pow_left₀ (norm_nonneg _) (norm_tanhHalf_le_five hζ) n) (by positivity)
            (by positivity)
      _ = (2 * (5 : ℝ) ^ n) * Real.exp (-ε * |ζ.re|) := by ring
  set Gx : ℝ → ℂ := fun x ↦
    F ((x : ℂ) - (c : ℂ) * I) / ((x : ℂ) - (c : ℂ) * I - w) -
      F ((x : ℂ) + (c : ℂ) * I) / ((x : ℂ) + (c : ℂ) * I - w)
  have hden_ge : ∀ x : ℝ, Real.pi / 12 ≤ ‖(x : ℂ) - (c : ℂ) * I - w‖ ∧
      Real.pi / 12 ≤ ‖(x : ℂ) + (c : ℂ) * I - w‖ := fun x ↦ by
    have hwa := abs_lt.mp hw
    refine ⟨le_trans ?_ (Complex.abs_im_le_norm _), le_trans ?_ (Complex.abs_im_le_norm _)⟩
    · simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_sub]
      exact (by dsimp [c]; linarith : Real.pi / 12 ≤ -(-c - w.im)).trans (neg_le_abs _)
    · simp only [add_im, sub_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]
      exact (by dsimp [c]; linarith : Real.pi / 12 ≤ c - w.im).trans (le_abs_self _)
  have hGx_int : Integrable Gx volume := by
    have hGx_cont : Continuous Gx := by
      refine Continuous.sub ?_ ?_
      · refine Continuous.div ?_ (by fun_prop) fun x h0 ↦ by
          have := (hden_ge x).1; rw [h0, norm_zero] at this; linarith
        exact hF_diff.continuousOn.comp_continuous (by fun_prop) fun x ↦ by
          simp only [Set.mem_ofPred_eq, sub_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
            mul_zero, add_zero, zero_sub, abs_neg, abs_of_pos hc_pos]; exact hc_lt
      · refine Continuous.div ?_ (by fun_prop) fun x h0 ↦ by
          have := (hden_ge x).2; rw [h0, norm_zero] at this; linarith
        exact hF_diff.continuousOn.comp_continuous (by fun_prop) fun x ↦ by
          simp only [Set.mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
            mul_zero, add_zero, zero_add, abs_of_pos hc_pos]; exact hc_lt
    set K0 : ℝ := 2 * (2 * (5 : ℝ) ^ n) / (Real.pi / 12)
    refine Integrable.mono' ((integrable_exp_neg_mul_abs hε0).const_mul K0)
      hGx_cont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    dsimp [Gx]
    have hb_m : ‖F ((x : ℂ) - (c : ℂ) * I)‖ ≤ (2 * (5 : ℝ) ^ n) * Real.exp (-ε * |x|) := by
      simpa using hF_bd ((x : ℂ) - (c : ℂ) * I) (by simp [abs_of_pos hc_pos, hc_lt.le])
    have hb_p : ‖F ((x : ℂ) + (c : ℂ) * I)‖ ≤ (2 * (5 : ℝ) ^ n) * Real.exp (-ε * |x|) := by
      simpa using hF_bd ((x : ℂ) + (c : ℂ) * I) (by simp [abs_of_pos hc_pos, hc_lt.le])
    calc ‖F ((x : ℂ) - (c : ℂ) * I) / ((x : ℂ) - (c : ℂ) * I - w) -
            F ((x : ℂ) + (c : ℂ) * I) / ((x : ℂ) + (c : ℂ) * I - w)‖
        ≤ ‖F ((x : ℂ) - (c : ℂ) * I)‖ / ‖(x : ℂ) - (c : ℂ) * I - w‖ +
            ‖F ((x : ℂ) + (c : ℂ) * I)‖ / ‖(x : ℂ) + (c : ℂ) * I - w‖ := by
          simpa [norm_div] using norm_sub_le
            (F ((x : ℂ) - (c : ℂ) * I) / ((x : ℂ) - (c : ℂ) * I - w))
            (F ((x : ℂ) + (c : ℂ) * I) / ((x : ℂ) + (c : ℂ) * I - w))
      _ ≤ ((2 * (5 : ℝ) ^ n) * Real.exp (-ε * |x|)) / (Real.pi / 12) +
            ((2 * (5 : ℝ) ^ n) * Real.exp (-ε * |x|)) / (Real.pi / 12) :=
          add_le_add (div_le_div₀ (by positivity) hb_m (by positivity) (hden_ge x).1)
            (div_le_div₀ (by positivity) hb_p (by positivity) (hden_ge x).2)
      _ = K0 * Real.exp (-ε * |x|) := by dsimp [K0]; ring
  set U : Set ℂ := {ζ : ℂ | |ζ.im| < 2 * Real.pi / 3}
  have hUo : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hwU : w ∈ U := hw.trans (by linarith)
  have hdslope : DifferentiableOn ℂ (dslope F w) U :=
    (Complex.differentiableOn_dslope (hUo.mem_nhds hwU)).mpr hF_diff
  have hrect_zero : ∀ R : ℝ, |w.re| + 1 ≤ R →
      (∫ x : ℝ in (-R)..R, dslope F w ((x : ℂ) + ((-c : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in (-R)..R, dslope F w ((x : ℂ) + (c : ℂ) * I)) +
        I • (∫ y : ℝ in (-c)..c, dslope F w ((R : ℂ) + (y : ℂ) * I)) -
        I • (∫ y : ℝ in (-c)..c, dslope F w (((-R : ℝ) : ℂ) + (y : ℂ) * I)) = 0 := fun R _ ↦ by
    set z₁ : ℂ := ((-R : ℝ) : ℂ) + ((-c : ℝ) : ℂ) * I
    set z₂ : ℂ := (R : ℂ) + (c : ℂ) * I
    have hz₁_re : z₁.re = -R := by simp [z₁]
    have hz₁_im : z₁.im = -c := by simp [z₁]
    have hz₂_re : z₂.re = R := by simp [z₂]
    have hz₂_im : z₂.im = c := by simp [z₂]
    have hsub_U : ([[z₁.re, z₂.re]] ×ℂ [[z₁.im, z₂.im]]) ⊆ U := fun ζ hζ ↦ by
      rw [hz₁_im, hz₂_im, uIcc_of_le (by linarith : -c ≤ c)] at hζ
      exact (abs_le.mpr hζ.2).trans_lt hc_lt
    simpa only [hz₁_re, hz₁_im, hz₂_re, hz₂_im, ofReal_neg] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn (dslope F w) z₁ z₂
        (hdslope.mono hsub_U)
  have hvert_tendsto : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ ↦ ∫ y : ℝ in (-c)..c, dslope F w (((sgn * R : ℝ) : ℂ) + (y : ℂ) * I))
        atTop (𝓝 0) := fun sgn hsgn ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set Mv : ℝ := 2 * c * ((2 * (5 : ℝ) ^ n) + ‖F w‖)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds) :
        Tendsto (fun R : ℝ ↦ Mv / (R - ‖w‖)) atTop (𝓝 0))
    filter_upwards [Ioi_mem_atTop (‖w‖ + 1)] with R (hR : ‖w‖ + 1 < R)
    have hR_sub : 0 < R - ‖w‖ := by linarith
    have hpt : ∀ y ∈ uIoc (-c) c,
        ‖dslope F w (((sgn * R : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
          ((2 * (5 : ℝ) ^ n) + ‖F w‖) / (R - ‖w‖) := fun y hy ↦ by
      rw [uIoc_of_le (by linarith : -c ≤ c)] at hy
      set ζ : ℂ := ((sgn * R : ℝ) : ℂ) + (y : ℂ) * I
      have hζ_re : |ζ.re| = R := by
        simp only [ζ, add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
          add_zero, abs_mul, hsgn, one_mul, abs_of_pos (by linarith [norm_nonneg w] : 0 < R)]
      have hζ_norm : R ≤ ‖ζ‖ := hζ_re ▸ Complex.abs_re_le_norm ζ
      have hdist_ge : R - ‖w‖ ≤ ‖ζ - w‖ := by linarith [norm_sub_norm_le ζ w]
      have hζ_ne : ζ ≠ w := fun h0 ↦ by rw [h0, sub_self, norm_zero] at hdist_ge; linarith
      have hζ_im : |ζ.im| ≤ 2 * Real.pi / 3 := by
        simp only [ζ, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add]
        exact (abs_le.mpr ⟨hy.1.le, hy.2⟩).trans hc_lt.le
      rw [dslope_of_ne F hζ_ne, slope_def_field, norm_div]
      refine div_le_div₀ (by positivity) ?_ hR_sub hdist_ge
      calc ‖F ζ - F w‖ ≤ ‖F ζ‖ + ‖F w‖ := norm_sub_le _ _
        _ ≤ (2 * (5 : ℝ) ^ n) * Real.exp (-ε * |ζ.re|) + ‖F w‖ := by gcongr; exact hF_bd ζ hζ_im
        _ ≤ (2 * (5 : ℝ) ^ n) * 1 + ‖F w‖ := by
            gcongr; exact Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg ζ.re])
        _ = (2 * (5 : ℝ) ^ n) + ‖F w‖ := by ring
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rwa [show |c - -c| = 2 * c from by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring,
      show ((2 * (5 : ℝ) ^ n + ‖F w‖) / (R - ‖w‖)) * (2 * c) = Mv / (R - ‖w‖) by
        dsimp [Mv]; ring] at hnorm_le
  have hhoriz_lim : Tendsto (fun R : ℝ ↦ ∫ x : ℝ in (-R)..R, Gx x) atTop (𝓝 (∫ x : ℝ, Gx x)) :=
    intervalIntegral_tendsto_integral hGx_int tendsto_neg_atTop_atBot tendsto_id
  have hker_lim := (tendsto_horizontal_cauchy_kernel hc_gt).const_mul (F w)
  have hdiff_lim : Tendsto (fun R : ℝ ↦
      (∫ x : ℝ in (-R)..R, Gx x) -
        F w * ((∫ x : ℝ in (-R)..R, (((x : ℂ) - (c : ℂ) * I - w)⁻¹)) -
          (∫ x : ℝ in (-R)..R, (((x : ℂ) + (c : ℂ) * I - w)⁻¹))))
      atTop (𝓝 0) := by
    have hv_sum : Tendsto (fun R : ℝ ↦
        (-I) • (∫ y : ℝ in (-c)..c, dslope F w (((1 * R : ℝ) : ℂ) + (y : ℂ) * I)) +
          I • (∫ y : ℝ in (-c)..c, dslope F w (((-1 * R : ℝ) : ℂ) + (y : ℂ) * I)))
        atTop (𝓝 0) := by
      simpa using ((hvert_tendsto 1 (by norm_num)).const_smul (-I)).add
        ((hvert_tendsto (-1) (by norm_num)).const_smul I)
    refine hv_sum.congr' ?_
    filter_upwards [Ioi_mem_atTop (|w.re| + 1)] with R (hR : |w.re| + 1 < R)
    have hrect := hrect_zero R hR.le
    have hne_m : ∀ x : ℝ, (x : ℂ) - (c : ℂ) * I ≠ w := fun x h0 ↦ by
      have := (hden_ge x).1; rw [sub_eq_zero.mpr h0, norm_zero] at this; linarith
    have hne_p : ∀ x : ℝ, (x : ℂ) + (c : ℂ) * I ≠ w := fun x h0 ↦ by
      have := (hden_ge x).2; rw [sub_eq_zero.mpr h0, norm_zero] at this; linarith
    have hd_m : ∀ x : ℝ, dslope F w ((x : ℂ) + ((-c : ℝ) : ℂ) * I) =
        F ((x : ℂ) - (c : ℂ) * I) / ((x : ℂ) - (c : ℂ) * I - w) -
          F w * (((x : ℂ) - (c : ℂ) * I - w)⁻¹) := fun x ↦ by
      rw [ofReal_neg, neg_mul, ← sub_eq_add_neg, dslope_of_ne F (hne_m x), slope_def_field,
        sub_div, div_eq_mul_inv (F w)]
    have hd_p : ∀ x : ℝ, dslope F w ((x : ℂ) + (c : ℂ) * I) =
        F ((x : ℂ) + (c : ℂ) * I) / ((x : ℂ) + (c : ℂ) * I - w) -
          F w * (((x : ℂ) + (c : ℂ) * I - w)⁻¹) := fun x ↦ by
      rw [dslope_of_ne F (hne_p x), slope_def_field, sub_div, div_eq_mul_inv (F w)]
    simp_rw [hd_m, hd_p] at hrect
    have hi_Fm : IntervalIntegrable (fun x : ℝ ↦
        F ((x : ℂ) - (c : ℂ) * I) / ((x : ℂ) - (c : ℂ) * I - w)) volume (-R) R :=
      ((hF_diff.continuousOn.comp_continuous (by fun_prop) fun x ↦ by
        change |((x : ℂ) - (c : ℂ) * I).im| < 2 * Real.pi / 3
        simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_sub, abs_neg, abs_of_pos hc_pos]; exact hc_lt).div
        (by fun_prop) fun x ↦ sub_ne_zero.mpr (hne_m x)).intervalIntegrable _ _
    have hi_Fp : IntervalIntegrable (fun x : ℝ ↦
        F ((x : ℂ) + (c : ℂ) * I) / ((x : ℂ) + (c : ℂ) * I - w)) volume (-R) R :=
      ((hF_diff.continuousOn.comp_continuous (by fun_prop) fun x ↦ by
        change |((x : ℂ) + (c : ℂ) * I).im| < 2 * Real.pi / 3
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add, abs_of_pos hc_pos]; exact hc_lt).div
        (by fun_prop) fun x ↦ sub_ne_zero.mpr (hne_p x)).intervalIntegrable _ _
    have hi_km : IntervalIntegrable (fun x : ℝ ↦ (((x : ℂ) - (c : ℂ) * I - w)⁻¹)) volume (-R) R :=
      (Continuous.inv₀ (by fun_prop) fun x ↦ sub_ne_zero.mpr (hne_m x)).intervalIntegrable _ _
    have hi_kp : IntervalIntegrable (fun x : ℝ ↦ (((x : ℂ) + (c : ℂ) * I - w)⁻¹)) volume (-R) R :=
      (Continuous.inv₀ (by fun_prop) fun x ↦ sub_ne_zero.mpr (hne_p x)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi_Fm (hi_km.const_mul _),
      intervalIntegral.integral_sub hi_Fp (hi_kp.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hrect
    rw [intervalIntegral.integral_sub hi_Fm hi_Fp]
    simp only [one_mul, smul_eq_mul, neg_mul] at hrect ⊢
    linear_combination -hrect
  have heq_lim : ∫ x : ℝ, Gx x = F w * (2 * (Real.pi : ℂ) * I) := by
    have h0 := tendsto_nhds_unique hdiff_lim (hhoriz_lim.sub hker_lim)
    linear_combination -h0
  have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [heq_lim]; field_simp [h2piI]

private lemma circleChar_injective : Function.Injective circleChar := fun θ₁ θ₂ h ↦ by
  obtain ⟨t₁, rfl⟩ := QuotientAddGroup.mk_surjective θ₁
  obtain ⟨t₂, rfl⟩ := QuotientAddGroup.mk_surjective θ₂
  rw [circleChar_coe_real, circleChar_coe_real, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨k, hk⟩ := h
  have h2pi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hsub := mul_left_cancel₀ h2pi
    (by linear_combination hk :
      (2 * (Real.pi : ℂ) * I) * ((t₁ : ℂ) - (t₂ : ℂ)) = (2 * (Real.pi : ℂ) * I) * (k : ℂ))
  have hdiff : t₁ - t₂ = (k : ℝ) := by exact_mod_cast hsub
  have hmk : ((t₁ - t₂ : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [hdiff, show (k : ℝ) = k • (1 : ℝ) by simp, QuotientAddGroup.mk_zsmul,
      AddCircle.coe_period, smul_zero]
  rwa [QuotientAddGroup.mk_sub, sub_eq_zero] at hmk

private lemma unitCircleMeasure_singleton_eq_zero (θ : AddCircle (1 : ℝ)) :
    unitCircleMeasure {θ} = 0 := by
  have hvol : (volume : Measure (AddCircle (1 : ℝ))) {θ} = 0 := by
    have hlt : (volume : Measure (AddCircle (1 : ℝ))) univ ≠ ∞ := measure_ne_top _ _
    by_contra hne
    have h_inf : (Set.univ : Set (AddCircle (1 : ℝ))).Infinite := by
      have hinj : Function.Injective (fun n : ℕ ↦ ((((n : ℝ) + 2)⁻¹ : ℝ) : AddCircle (1 : ℝ))) :=
        fun m n hmn ↦ by
          have hc := congrArg circleChar hmn
          rw [circleChar_coe_real, circleChar_coe_real, Complex.exp_eq_exp_iff_exists_int] at hc
          obtain ⟨k, hk⟩ := hc
          have h2pi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
          have hsub := mul_left_cancel₀ h2pi (by linear_combination hk :
            (2 * (Real.pi : ℂ) * I) * (((((m : ℝ) + 2)⁻¹ : ℝ) : ℂ) - ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ)) =
              (2 * (Real.pi : ℂ) * I) * (k : ℂ))
          have hd : ((m : ℝ) + 2)⁻¹ - ((n : ℝ) + 2)⁻¹ = (k : ℝ) := by exact_mod_cast hsub
          have hm1 : 0 < ((m : ℝ) + 2)⁻¹ ∧ ((m : ℝ) + 2)⁻¹ < 1 :=
            ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩
          have hn1 : 0 < ((n : ℝ) + 2)⁻¹ ∧ ((n : ℝ) + 2)⁻¹ < 1 :=
            ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩
          have hk0 : k = 0 := by
            have hk_lt : |(k : ℝ)| < 1 := by rw [← hd, abs_lt]; constructor <;> linarith
            exact_mod_cast (show (k : ℝ) = 0 by
              by_contra hkn
              have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
                exact_mod_cast Int.one_le_abs (by exact_mod_cast hkn)
              linarith)
          rw [hk0, Int.cast_zero, sub_eq_zero] at hd
          have heq_r : (m : ℝ) + 2 = (n : ℝ) + 2 := inv_injective hd
          exact_mod_cast (by linarith : (m : ℝ) = n)
      exact Set.infinite_of_injective_forall_mem hinj fun _ ↦ mem_univ _
    have h_const : ∀ x : AddCircle (1 : ℝ), (volume : Measure (AddCircle (1 : ℝ))) {x} =
        (volume : Measure (AddCircle (1 : ℝ))) {θ} := fun x ↦ by
      have hset : ({x} : Set (AddCircle (1 : ℝ))) = (fun y ↦ y + (θ - x)) ⁻¹' {θ} := by
        ext y; simp only [mem_singleton_iff, mem_preimage]
        exact ⟨fun h ↦ by rw [h, add_sub_cancel], fun h ↦ by
          have := congrArg (· - (θ - x)) h; simpa [add_sub_cancel_right] using this⟩
      rw [hset]
      exact measure_preimage_add_right volume (θ - x) {θ}
    exact hlt (h_inf.meas_eq_top ⟨_, hne, fun x _ ↦ (h_const x).ge⟩)
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, ENNReal.ofReal_one,
    smul_eq_mul, one_mul] at hvol
  rwa [unitCircleMeasure_def]

private lemma unitCircleMeasure_finite_eq_zero {E : Set (AddCircle (1 : ℝ))} (hE : E.Finite) :
    unitCircleMeasure E = 0 := by
  have : NullSingletonClass unitCircleMeasure := ⟨unitCircleMeasure_singleton_eq_zero⟩
  exact hE.measure_zero _

/-- Annihilation of all non-negative powers of a boundary Möbius automorphism
`z ↦ uc * (z - ac) / (1 - conj ac * z)` implies weak-star annihilation of every bounded
holomorphic function on `Metric.ball (0 : ℂ) 1`. -/
theorem boundaryPairing_eq_zero_of_ann_mobius_powers {ψ : AddCircle (1 : ℝ) → ℂ}
    (hψ : Integrable ψ unitCircleMeasure) {uc ac : ℂ} (huc_norm : ‖uc‖ = 1) (hac_lt : ‖ac‖ < 1)
    (h_ann_w : ∀ n : ℕ, ∫ θ, ψ θ *
      (uc * ((circleChar θ - ac) / (1 - starRingEnd ℂ ac * circleChar θ))) ^ n
        ∂unitCircleMeasure = 0)
    {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_bd : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M) :
    ∫ θ, ψ θ * (DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2 hg_diff hg_bd) :
      AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure = 0 := by
  have huc_ne : uc ≠ 0 := by intro h0; rw [h0, norm_zero] at huc_norm; norm_num at huc_norm
  let w : AddCircle (1 : ℝ) → ℂ := fun θ ↦
    uc * ((circleChar θ - ac) / (1 - starRingEnd ℂ ac * circleChar θ))
  have hden_ne : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 - starRingEnd ℂ ac * z ≠ 0 := fun z hz h0 ↦ by
    have h1 : ‖starRingEnd ℂ ac * z‖ < 1 := by
      rw [norm_mul, RingHomIsometric.norm_map]; nlinarith [norm_nonneg z, norm_nonneg ac]
    have h2 : starRingEnd ℂ ac * z = 1 := by linear_combination -h0
    rw [h2, norm_one] at h1; exact lt_irrefl 1 h1
  have hw_cont : Continuous w := continuous_const.mul
    ((continuous_circleChar.sub continuous_const).div
      (continuous_const.sub (continuous_const.mul continuous_circleChar))
      fun θ ↦ hden_ne _ (norm_circleChar θ).le)
  have hw_norm : ∀ θ, ‖w θ‖ = 1 := fun θ ↦ by
    have hξ : ‖circleChar θ‖ = 1 := norm_circleChar θ
    have hξ_ne : circleChar θ - ac ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [h] at hξ; linarith
    have hden_eq : 1 - starRingEnd ℂ ac * circleChar θ =
        circleChar θ * starRingEnd ℂ (circleChar θ - ac) := by
      rw [map_sub, mul_sub]
      have : circleChar θ * starRingEnd ℂ (circleChar θ) = 1 := by
        rw [mul_comm, Complex.conj_mul', hξ]; norm_num
      rw [this]; ring
    dsimp [w]
    rw [norm_mul, huc_norm, one_mul, norm_div, hden_eq, norm_mul, hξ, one_mul,
      RingHomIsometric.norm_map, div_self (norm_ne_zero_iff.mpr hξ_ne)]
  set SpanW : Submodule ℂ (AddCircle (1 : ℝ) → ℂ) :=
    Submodule.span ℂ (Set.range fun n : ℕ ↦ fun θ : AddCircle (1 : ℝ) ↦ w θ ^ n)
  have hSpanW_one : (fun _ : AddCircle (1 : ℝ) ↦ (1 : ℂ)) ∈ SpanW :=
    Submodule.subset_span ⟨0, by ext θ; simp⟩
  have hSpanW_w : w ∈ SpanW := Submodule.subset_span ⟨1, by ext θ; simp⟩
  have hSpanW_mul_w : ∀ f ∈ SpanW, (fun θ ↦ w θ * f θ) ∈ SpanW := fun f hf ↦
    Submodule.span_induction (p := fun x _ ↦ (fun θ ↦ w θ * x θ) ∈ SpanW)
      (by rintro _ ⟨n, rfl⟩; exact Submodule.subset_span ⟨n + 1, by ext θ; dsimp; ring⟩)
      (by convert SpanW.zero_mem using 1; ext θ; simp)
      (fun x y _ _ hx hy ↦ by convert SpanW.add_mem hx hy using 1; ext θ; simp [mul_add])
      (fun c x _ hx ↦ by convert SpanW.smul_mem c hx using 1; ext θ; simp [mul_left_comm]) hf
  have hSpanW_mul_wpow : ∀ (m : ℕ) {f : AddCircle (1 : ℝ) → ℂ}, f ∈ SpanW →
      (fun θ ↦ w θ ^ m * f θ) ∈ SpanW := fun m ↦ by
    induction m with
    | zero => intro f hf; simpa using hf
    | succ m ih => intro f hf; convert hSpanW_mul_w _ (ih hf) using 1; ext θ; ring
  have hSpanW_mul : ∀ {f₁ f₂ : AddCircle (1 : ℝ) → ℂ}, f₁ ∈ SpanW → f₂ ∈ SpanW →
      (fun θ ↦ f₁ θ * f₂ θ) ∈ SpanW := fun {f₁ f₂} hf₁ hf₂ ↦
    Submodule.span_induction (p := fun x _ ↦ (fun θ ↦ x θ * f₂ θ) ∈ SpanW)
      (by rintro _ ⟨m, rfl⟩; exact hSpanW_mul_wpow m hf₂)
      (by convert SpanW.zero_mem using 1; ext θ; simp)
      (fun x y _ _ hx hy ↦ by convert SpanW.add_mem hx hy using 1; ext θ; simp [add_mul])
      (fun c x _ hx ↦ by convert SpanW.smul_mem c hx using 1; ext θ; simp [mul_assoc]) hf₁
  have hSpanW_pow : ∀ (k : ℕ) {f : AddCircle (1 : ℝ) → ℂ}, f ∈ SpanW →
      (fun θ ↦ f θ ^ k) ∈ SpanW := fun k ↦ by
    induction k with
    | zero => intro _ _; exact hSpanW_one
    | succ k ih => intro f hf; convert hSpanW_mul (ih hf) hf using 1; ext θ; ring
  have hSpanW_ann : ∀ f ∈ SpanW, Continuous f ∧ ∫ θ, ψ θ * f θ ∂unitCircleMeasure = 0 :=
    fun f hf ↦ Submodule.span_induction
      (p := fun x _ ↦ Continuous x ∧ ∫ θ, ψ θ * x θ ∂unitCircleMeasure = 0)
      (by rintro _ ⟨n, rfl⟩; exact ⟨hw_cont.pow n, h_ann_w n⟩)
      ⟨continuous_const, by simp⟩
      (fun x y _ _ ⟨hcx, hix⟩ ⟨hcy, hiy⟩ ↦ ⟨hcx.add hcy, by
        obtain ⟨Mx, hMx⟩ := isCompact_univ.exists_bound_of_continuousOn hcx.continuousOn
        obtain ⟨My, hMy⟩ := isCompact_univ.exists_bound_of_continuousOn hcy.continuousOn
        have hx_i := integrable_mul_of_ae_norm_le' hψ hcx.aestronglyMeasurable
          (Eventually.of_forall fun θ ↦ hMx θ (mem_univ θ))
        have hy_i := integrable_mul_of_ae_norm_le' hψ hcy.aestronglyMeasurable
          (Eventually.of_forall fun θ ↦ hMy θ (mem_univ θ))
        have hadd : (fun θ ↦ ψ θ * (x + y) θ) = fun θ ↦ ψ θ * x θ + ψ θ * y θ := by
          ext θ; simp [mul_add]
        rw [hadd, integral_add hx_i hy_i, hix, hiy, add_zero]⟩)
      (fun c x _ ⟨hcx, hix⟩ ↦ ⟨continuous_const.mul hcx, by
        have heq : (fun θ ↦ ψ θ * (c • x) θ) = fun θ ↦ c * (ψ θ * x θ) := by
          ext θ; simp [Pi.smul_apply, mul_left_comm]
        rw [heq, integral_const_mul, hix, mul_zero]⟩) hf
  have h_ann_cc_pow : ∀ k : ℕ, ∫ θ, ψ θ * circleChar θ ^ k ∂unitCircleMeasure = 0 := fun k ↦ by
    let q : AddCircle (1 : ℝ) → ℂ := fun θ ↦ -(starRingEnd ℂ ac * uc⁻¹ * w θ)
    have hq_mem : q ∈ SpanW := by
      have : q = (-(starRingEnd ℂ ac * uc⁻¹)) • w := by ext θ; simp [q]
      rw [this]; exact SpanW.smul_mem _ hSpanW_w
    have hq_norm : ∀ θ, ‖q θ‖ = ‖ac‖ := fun θ ↦ by simp [q, norm_inv, huc_norm, hw_norm θ]
    have h1mq_ne : ∀ θ, 1 - q θ ≠ 0 := fun θ h0 ↦ by
      have : q θ = 1 := by linear_combination -h0
      have hn := hq_norm θ; rw [this, norm_one] at hn; linarith
    have hcc_eq : ∀ θ, circleChar θ = (ac + uc⁻¹ * w θ) * (1 - q θ)⁻¹ := fun θ ↦ by
      have hd := hden_ne (circleChar θ) (norm_circleChar θ).le
      have hlin : (1 - q θ) * circleChar θ = ac + uc⁻¹ * w θ := by
        dsimp [q, w]; field_simp [hd, huc_ne]; ring
      exact eq_mul_inv_iff_mul_eq₀ (h1mq_ne θ) |>.mpr (by rw [mul_comm]; exact hlin)
    let uN : ℕ → AddCircle (1 : ℝ) → ℂ := fun N θ ↦
      ((ac + uc⁻¹ * w θ) * ∑ m ∈ Finset.range N, q θ ^ m) ^ k
    have huN_mem : ∀ N : ℕ, uN N ∈ SpanW := fun N ↦ by
      refine hSpanW_pow k (hSpanW_mul ?_ ?_)
      · convert SpanW.add_mem (SpanW.smul_mem ac hSpanW_one) (SpanW.smul_mem uc⁻¹ hSpanW_w) using 1
        ext θ; simp
      · have hsum : (fun θ ↦ ∑ m ∈ Finset.range N, q θ ^ m) =
            ∑ m ∈ Finset.range N, fun θ ↦ q θ ^ m := by ext θ; simp
        rw [hsum]; exact SpanW.sum_mem fun m _ ↦ hSpanW_pow m hq_mem
    have hdom : Tendsto (fun N : ℕ ↦ ∫ θ, ψ θ * uN N θ ∂unitCircleMeasure) atTop
        (𝓝 (∫ θ, ψ θ * circleChar θ ^ k ∂unitCircleMeasure)) := by
      set Bq : ℝ := ((1 + 1) * (1 - ‖ac‖)⁻¹) ^ k
      refine tendsto_integral_of_dominated_convergence (fun θ ↦ Bq * ‖ψ θ‖)
        (fun N ↦ hψ.aestronglyMeasurable.mul (hSpanW_ann _ (huN_mem N)).1.aestronglyMeasurable)
        (hψ.norm.const_mul Bq) (fun N ↦ Eventually.of_forall fun θ ↦ ?_)
        (Eventually.of_forall fun θ ↦ ?_)
      · rw [norm_mul, mul_comm]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        dsimp [uN]; rw [norm_pow]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ k
        rw [norm_mul]; refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
        · calc ‖ac + uc⁻¹ * w θ‖ ≤ ‖ac‖ + ‖uc⁻¹ * w θ‖ := norm_add_le _ _
            _ ≤ 1 + 1 := by simp [norm_inv, huc_norm, hw_norm θ, hac_lt.le]
        · calc ‖∑ m ∈ Finset.range N, q θ ^ m‖
              ≤ ∑ m ∈ Finset.range N, ‖q θ ^ m‖ := norm_sum_le _ _
            _ = ∑ m ∈ Finset.range N, ‖ac‖ ^ m := by simp [norm_pow, hq_norm θ]
            _ ≤ ∑' m : ℕ, ‖ac‖ ^ m := (summable_geometric_of_lt_one (norm_nonneg ac)
                hac_lt).sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
            _ = (1 - ‖ac‖)⁻¹ := tsum_geometric_of_lt_one (norm_nonneg ac) hac_lt
      · have hgeom : HasSum (fun m : ℕ ↦ q θ ^ m) ((1 - q θ)⁻¹) :=
          hasSum_geometric_of_norm_lt_one (by rw [hq_norm θ]; exact hac_lt)
        have hlim := ((hgeom.tendsto_sum_nat.const_mul (ac + uc⁻¹ * w θ)).pow k).const_mul (ψ θ)
        rwa [← hcc_eq θ] at hlim
    exact tendsto_nhds_unique hdom
      (tendsto_const_nhds.congr fun N ↦ (hSpanW_ann _ (huN_mem N)).2.symm)
  have h_radial_zero : ∀ r ∈ Ico (0 : ℝ) 1,
      ∫ θ, ψ θ * g ((r : ℂ) * circleChar θ) ∂unitCircleMeasure = 0 := fun r ⟨hr0, hr1⟩ ↦ by
    let c_k : ℕ → ℂ := fun k ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k g 0
    set ρ : ℝ := (1 + r) / 2
    have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
    have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
    have hsum_ρ : HasSum (fun k : ℕ ↦ c_k k * (ρ : ℂ) ^ k) (g ρ) :=
      (Complex.hasSum_taylorSeries_on_ball hg_diff
        (mem_ball_zero_iff.mpr
          (by rw [Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]; exact hρ_lt))
        ).congr_fun fun k ↦ by simp only [c_k, sub_zero, smul_eq_mul]; ring
    have hterm_zero : Tendsto (fun k : ℕ ↦ ‖c_k k * (ρ : ℂ) ^ k‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hsum_ρ.summable.tendsto_atTop_zero
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hterm_zero 1 zero_lt_one
    have hsum_r : Summable (fun k : ℕ ↦ ‖c_k k‖ * r ^ k) := by
      rw [← summable_nat_add_iff K₀]
      have hgeom : Summable (fun m : ℕ ↦ (r / ρ) ^ K₀ * (r / ρ) ^ m) :=
        (summable_geometric_of_lt_one (div_nonneg hr0 hρ_pos.le)
          ((div_lt_one hρ_pos).mpr (by dsimp [ρ]; linarith))).mul_left ((r / ρ) ^ K₀)
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hgeom
      have hlt := (hK₀ (m + K₀) (Nat.le_add_left K₀ m)).le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hρ_pos.le] at hlt
      have hpow_eq : ρ ^ (m + K₀) * ((r / ρ) ^ K₀ * (r / ρ) ^ m) = r ^ (m + K₀) := by
        rw [← pow_add, add_comm K₀ m, ← mul_pow, mul_div_cancel₀ _ hρ_pos.ne']
      calc ‖c_k (m + K₀)‖ * r ^ (m + K₀)
          = (‖c_k (m + K₀)‖ * ρ ^ (m + K₀)) * ((r / ρ) ^ K₀ * (r / ρ) ^ m) := by
            rw [mul_assoc, hpow_eq]
        _ ≤ 1 * ((r / ρ) ^ K₀ * (r / ρ) ^ m) := mul_le_mul_of_nonneg_right hlt (by positivity)
        _ = (r / ρ) ^ K₀ * (r / ρ) ^ m := one_mul _
    set Cr : ℝ := ∑' k : ℕ, ‖c_k k‖ * r ^ k
    let sN : ℕ → AddCircle (1 : ℝ) → ℂ := fun N θ ↦
      ∑ k ∈ Finset.range N, c_k k * ((r : ℂ) * circleChar θ) ^ k
    have hsN_zero : ∀ N : ℕ, ∫ θ, ψ θ * sN N θ ∂unitCircleMeasure = 0 := fun N ↦ by
      have heq : (fun θ ↦ ψ θ * sN N θ) = fun θ ↦
          ∑ k ∈ Finset.range N, (c_k k * (r : ℂ) ^ k) * (ψ θ * circleChar θ ^ k) := by
        ext θ; simp only [sN, Finset.mul_sum, mul_pow]; congr 1; ext k; ring
      have hint_term : ∀ k ∈ Finset.range N,
          Integrable (fun θ ↦ (c_k k * (r : ℂ) ^ k) * (ψ θ * circleChar θ ^ k))
            unitCircleMeasure := fun k _ ↦
        (integrable_mul_of_ae_norm_le' (B := 1) hψ
          (continuous_circleChar.pow k).aestronglyMeasurable
          (Eventually.of_forall fun θ ↦ by simp [norm_circleChar])).const_mul _
      rw [heq, integral_finsetSum (Finset.range N) hint_term]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [integral_const_mul, h_ann_cc_pow k, mul_zero]
    have hdom_r : Tendsto (fun N : ℕ ↦ ∫ θ, ψ θ * sN N θ ∂unitCircleMeasure) atTop
        (𝓝 (∫ θ, ψ θ * g ((r : ℂ) * circleChar θ) ∂unitCircleMeasure)) := by
      refine tendsto_integral_of_dominated_convergence (fun θ ↦ Cr * ‖ψ θ‖)
        (fun N ↦ hψ.aestronglyMeasurable.mul
          (continuous_finsetSum (Finset.range N) fun k _ ↦ continuous_const.mul
            ((continuous_const.mul continuous_circleChar).pow k)).aestronglyMeasurable)
        (hψ.norm.const_mul Cr) (fun N ↦ Eventually.of_forall fun θ ↦ ?_)
        (Eventually.of_forall fun θ ↦ ?_)
      · rw [norm_mul, mul_comm]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc ‖sN N θ‖ ≤ ∑ k ∈ Finset.range N, ‖c_k k * ((r : ℂ) * circleChar θ) ^ k‖ :=
              norm_sum_le _ _
          _ = ∑ k ∈ Finset.range N, ‖c_k k‖ * r ^ k := Finset.sum_congr rfl fun k _ ↦ by
              have hrc : ‖(r : ℂ) * circleChar θ‖ = r := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_circleChar, mul_one]
              rw [norm_mul, norm_pow, hrc]
          _ ≤ Cr := hsum_r.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
      · exact ((Complex.hasSum_taylorSeries_on_ball hg_diff (mul_circleChar_mem_ball'' hr0 hr1 θ)
          ).congr_fun fun k ↦ by simp only [c_k, sub_zero, smul_eq_mul]; ring
          ).tendsto_sum_nat.const_mul (ψ θ)
    exact tendsto_nhds_unique hdom_r (tendsto_const_nhds.congr fun N ↦ (hsN_zero N).symm)
  exact tendsto_nhds_unique (tendsto_integral_mul_radial_ofBoundedHolomorphic hψ hg_diff hg_bd)
    (tendsto_const_nhds.congr'
      (Filter.mem_of_superset (Ico_mem_nhdsLT zero_lt_one) fun r hr ↦ (h_radial_zero r hr).symm))

/-- Annihilation of all imaginary-frequency exponentials `z ↦ exp (i t h₀ z)` (`t : ℝ`) for a
holomorphic map `h₀ : ball 0 1 → {w : ℂ | |w.im| < π / 2}` yields annihilation of the
Cauchy-damped conformal powers `z ↦ (2 / (exp (ε h₀ z) + exp (-ε h₀ z))) * tanhHalf (h₀ z) ^ n`
for every `n : ℕ` and `0 < ε ≤ 1 / 3`. -/
theorem boundaryPairing_sechMulTanhHalfPow_eq_zero
    {h₀ : ℂ → ℂ} (hh₀_diff : DifferentiableOn ℂ h₀ (ball (0 : ℂ) 1))
    (hh₀_im : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → |(h₀ z).im| < Real.pi / 2)
    {ψ : AddCircle (1 : ℝ) → ℂ} (hψ : Integrable ψ unitCircleMeasure)
    (h_ann_h₀ : ∀ t : ℝ, ∀ hbd : (∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
        ‖Complex.exp ((t : ℂ) * I * h₀ z)‖ ≤ M),
      ∫ θ, ψ θ * (DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2
        (Complex.differentiable_exp.comp_differentiableOn
          ((differentiableOn_const ((t : ℂ) * I)).mul hh₀_diff)) hbd) :
          AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure = 0)
    (n : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε3 : ε ≤ 1 / 3)
    (hd : DifferentiableOn ℂ
        ((fun ζ : ℂ ↦ ((2 : ℂ) / (Complex.exp ((ε : ℂ) * ζ) + Complex.exp (-((ε : ℂ) * ζ)))) *
          tanhHalf ζ ^ n) ∘ h₀) (ball 0 1))
    (hbd : ∃ M : ℝ, ∀ z ∈ ball 0 1,
        ‖(((fun ζ : ℂ ↦ ((2 : ℂ) / (Complex.exp ((ε : ℂ) * ζ) + Complex.exp (-((ε : ℂ) * ζ)))) *
          tanhHalf ζ ^ n) ∘ h₀) z)‖ ≤ M) :
    ∫ θ, ψ θ * (DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2 hd hbd) :
      AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure = 0 := by
  have h_ann_res : ∀ ζ : ℂ, Real.pi / 2 < |ζ.im| →
      ∀ (hd_r : DifferentiableOn ℂ (fun z ↦ (ζ - h₀ z)⁻¹) (ball (0 : ℂ) 1))
        (hbd_r : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖(ζ - h₀ z)⁻¹‖ ≤ M),
        ∫ θ, ψ θ * (DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2 hd_r hbd_r) :
          AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure = 0 := fun ζ hζ hd_r hbd_r ↦ by
    set δ : ℝ := |ζ.im| - Real.pi / 2
    have hδ_pos : 0 < δ := sub_pos.mpr hζ
    set s : ℝ := if 0 < ζ.im then 1 else -1
    have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
    have hs_im : s * ζ.im = |ζ.im| := by
      dsimp [s]; split_ifs with hpos
      · rw [one_mul, abs_of_pos hpos]
      · rw [neg_one_mul, abs_of_nonpos (not_lt.mp hpos)]
    let G : ℝ → ℂ → ℂ := fun t z ↦
      (-(s : ℂ) * I) * Complex.exp ((s : ℂ) * I * (ζ - h₀ z) * (t : ℂ))
    have hre_neg : ∀ z ∈ ball (0 : ℂ) 1, ((s : ℂ) * I * (ζ - h₀ z)).re ≤ -δ := fun z hz ↦ by
      rw [show ((s : ℂ) * I * (ζ - h₀ z)).re = -(s * ζ.im - s * (h₀ z).im) by simp; ring, hs_im]
      have h1 : -(Real.pi / 2) < s * (h₀ z).im ∧ s * (h₀ z).im < Real.pi / 2 := by
        rw [← abs_lt, abs_mul, hs_abs, one_mul]; exact hh₀_im hz
      dsimp [δ]; linarith [h1.2]
    have hG_bd : ∀ t ∈ Ioi (0 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, ‖G t z‖ ≤ Real.exp (-δ * t) :=
      fun t (ht : 0 < t) z hz ↦ by
        dsimp [G]
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, hs_abs, one_mul,
          norm_I, one_mul, Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hre_neg z hz) ht.le)
    have hG_diff : ∀ t ∈ Ioi (0 : ℝ), DifferentiableOn ℂ (G t) (ball (0 : ℂ) 1) := fun t _ ↦
      ((Complex.differentiable_exp.comp_differentiableOn
        (((differentiableOn_const _).mul ((differentiableOn_const ζ).sub hh₀_diff)).mul_const
          (t : ℂ))).const_mul _)
    have hG_ann : ∀ t (ht : t ∈ Ioi (0 : ℝ)), ∀ hbd' : (∃ M : ℝ, ∀ z ∈ ball 0 1, ‖G t z‖ ≤ M),
        ∫ θ, ψ θ * (DiskHardySpace.boundaryLp 2
          (DiskHardySpace.ofBoundedHolomorphic 2 (hG_diff t ht) hbd') :
            AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure = 0 := fun t ht hbd' ↦ by
      set cf : ℂ := (-(s : ℂ) * I) * Complex.exp ((s : ℂ) * I * ζ * (t : ℂ))
      have hsplit : ∀ z : ℂ, G t z = cf * Complex.exp (((-s * t : ℝ) : ℂ) * I * h₀ z) := fun z ↦ by
        dsimp [G, cf]; rw [mul_assoc (-(s : ℂ) * I), ← Complex.exp_add]; congr 2; push_cast; ring
      have hbd_e : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
          ‖Complex.exp (((-s * t : ℝ) : ℂ) * I * h₀ z)‖ ≤ M := by
        refine ⟨Real.exp (|s * t| * (Real.pi / 2)), fun z hz ↦ ?_⟩
        rw [Complex.norm_exp,
          show ((((-s * t : ℝ) : ℂ) * I * h₀ z)).re = (s * t) * (h₀ z).im by push_cast; simp]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hh₀_im hz).le (abs_nonneg _)))
      have hd_e := Complex.differentiable_exp.comp_differentiableOn
        ((differentiableOn_const (((-s * t : ℝ) : ℂ) * I)).mul hh₀_diff)
      have hf_eq : DiskHardySpace.ofBoundedHolomorphic 2 (hG_diff t ht) hbd' =
          cf • DiskHardySpace.ofBoundedHolomorphic 2 hd_e hbd_e :=
        DiskHardySpace.ext fun z hz ↦ by
          rw [DiskHardySpace.ofBoundedHolomorphic_apply_of_mem _ _ _ hz, DiskHardySpace.smul_apply,
            DiskHardySpace.ofBoundedHolomorphic_apply_of_mem _ _ _ hz]
          exact hsplit z
      rw [hf_eq, map_smul]
      have hae := Lp.coeFn_smul cf
        (DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2 hd_e hbd_e))
      have hmul_eq : ∫ θ, ψ θ * ((cf • DiskHardySpace.boundaryLp 2
            (DiskHardySpace.ofBoundedHolomorphic 2 hd_e hbd_e) : Lp ℂ _ _) :
            AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure =
          ∫ θ, cf * (ψ θ * (DiskHardySpace.boundaryLp 2
            (DiskHardySpace.ofBoundedHolomorphic 2 hd_e hbd_e) : AddCircle (1 : ℝ) → ℂ) θ)
            ∂unitCircleMeasure :=
        integral_congr_ae (hae.mono fun θ hθ ↦ by
          change ψ θ * _ = _; rw [hθ, Pi.smul_apply, smul_eq_mul]; ring)
      rw [hmul_eq, integral_const_mul, h_ann_h₀ (-s * t) hbd_e, mul_zero]
    have hg_eq : ∀ z ∈ ball (0 : ℂ) 1, (ζ - h₀ z)⁻¹ = ∫ t in Ioi (0 : ℝ), G t z := fun z hz ↦ by
      dsimp only [G]
      rw [integral_const_mul, integral_exp_mul_complex_Ioi (by linarith [hre_neg z hz]) 0,
        ofReal_zero, mul_zero, Complex.exp_zero]
      have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (by intro h0; rw [h0, abs_zero] at hs_abs; norm_num at hs_abs)
      have hdiff_ne : ζ - h₀ z ≠ 0 := fun h0 ↦ by
        have := hre_neg z hz; rw [h0, mul_zero, zero_re] at this; linarith
      field_simp [hs_ne, I_ne_zero, hdiff_ne]
    have hG_cont : ContinuousOn (fun p : ℝ × ℂ ↦ G p.1 p.2) (Ioi (0 : ℝ) ×ˢ ball (0 : ℂ) 1) := by
      have hc_h₀ : ContinuousOn (fun p : ℝ × ℂ ↦ h₀ p.2) (Ioi (0 : ℝ) ×ˢ ball (0 : ℂ) 1) :=
        hh₀_diff.continuousOn.comp continuousOn_snd fun _ hp ↦ hp.2
      exact (Complex.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul (continuousOn_const.sub hc_h₀)).mul
          (Complex.continuous_ofReal.comp continuous_fst).continuousOn)).const_mul _
    exact boundaryPairing_eq_zero_of_setIntegral_eq hψ measurableSet_Ioi
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ_pos) 0)
      hG_cont hG_diff hG_bd hG_ann hd_r hbd_r hg_eq
  let F : ℂ → ℂ := fun ζ ↦
    ((2 : ℂ) / (Complex.exp ((ε : ℂ) * ζ) + Complex.exp (-((ε : ℂ) * ζ)))) * tanhHalf ζ ^ n
  set c : ℝ := 7 * Real.pi / 12
  have hc_gt_half : Real.pi / 2 < c := by dsimp [c]; linarith [Real.pi_pos]
  have hc_lt : c < 2 * Real.pi / 3 := by dsimp [c]; linarith [Real.pi_pos]
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let G : ℝ → ℂ → ℂ := fun x z ↦ (2 * (Real.pi : ℂ) * I)⁻¹ *
    (F ((x : ℂ) - (c : ℂ) * I) * (((x : ℂ) - (c : ℂ) * I - h₀ z)⁻¹) -
      F ((x : ℂ) + (c : ℂ) * I) * (((x : ℂ) + (c : ℂ) * I - h₀ z)⁻¹))
  have hden_ge : ∀ (x : ℝ) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      Real.pi / 12 ≤ ‖(x : ℂ) - (c : ℂ) * I - h₀ z‖ ∧
        Real.pi / 12 ≤ ‖(x : ℂ) + (c : ℂ) * I - h₀ z‖ := fun x {z} hz ↦ by
    have hw := abs_lt.mp (hh₀_im hz)
    refine ⟨le_trans ?_ (Complex.abs_im_le_norm _), le_trans ?_ (Complex.abs_im_le_norm _)⟩
    · simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_sub]
      exact (by dsimp [c]; linarith : Real.pi / 12 ≤ -(-c - (h₀ z).im)).trans (neg_le_abs _)
    · simp only [add_im, sub_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]
      exact (by dsimp [c]; linarith : Real.pi / 12 ≤ c - (h₀ z).im).trans (le_abs_self _)
  have hF_diff : DifferentiableOn ℂ F {ζ : ℂ | |ζ.im| < 2 * Real.pi / 3} := fun ζ hζ ↦
    (((differentiableAt_const 2).div
      ((Complex.differentiableAt_exp.comp ζ
          ((differentiableAt_const _).mul differentiableAt_id)).add
        (Complex.differentiableAt_exp.comp ζ
          (((differentiableAt_const _).mul differentiableAt_id).neg)))
      (norm_sechEps_bounds hε0 hε3 (show |ζ.im| < 2 * Real.pi / 3 from hζ).le).1).mul
      ((differentiableOn_tanhHalf_wide.differentiableAt
        ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds
          hζ)).pow n)).differentiableWithinAt
  have hF_line_bd : ∀ (x : ℝ) (sgn : ℂ), sgn = -1 ∨ sgn = 1 →
      ‖F ((x : ℂ) + sgn * (c : ℂ) * I)‖ ≤ (2 * (5 : ℝ) ^ n) * Real.exp (-ε * |x|) :=
    fun x sgn hsgn ↦ by
      have him : |((x : ℂ) + sgn * (c : ℂ) * I).im| ≤ 2 * Real.pi / 3 := by
        rcases hsgn with rfl | rfl <;> simp [abs_of_pos hc_pos, hc_lt.le]
      have hre : ((x : ℂ) + sgn * (c : ℂ) * I).re = x := by rcases hsgn with rfl | rfl <;> simp
      dsimp [F]; rw [norm_mul, norm_pow]
      calc ‖(2 : ℂ) / _‖ * ‖tanhHalf _‖ ^ n
          ≤ (2 * Real.exp (-ε * |((x : ℂ) + sgn * (c : ℂ) * I).re|)) * (5 : ℝ) ^ n :=
            mul_le_mul (norm_sechEps_bounds hε0 hε3 him).2.2
              (pow_le_pow_left₀ (norm_nonneg _) (norm_tanhHalf_le_five him) n)
              (by positivity) (by positivity)
        _ = (2 * (5 : ℝ) ^ n) * Real.exp (-ε * |x|) := by rw [hre]; ring
  set K0 : ℝ := (2 * Real.pi)⁻¹ * (2 * (2 * (5 : ℝ) ^ n) / (Real.pi / 12))
  have hG_bd : ∀ x ∈ (univ : Set ℝ), ∀ z ∈ ball (0 : ℂ) 1,
      ‖G x z‖ ≤ K0 * Real.exp (-ε * |x|) := fun x _ z hz ↦ by
    dsimp only [G, K0]
    rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one, mul_assoc (2 * Real.pi)⁻¹]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (mul_nonneg zero_le_two Real.pi_pos.le))
    have hb_m : ‖F ((x : ℂ) - (c : ℂ) * I)‖ ≤ (2 * (5 : ℝ) ^ n) * Real.exp (-ε * |x|) := by
      simpa [sub_eq_add_neg] using hF_line_bd x (-1) (Or.inl rfl)
    have hb_p : ‖F ((x : ℂ) + (c : ℂ) * I)‖ ≤ (2 * (5 : ℝ) ^ n) * Real.exp (-ε * |x|) := by
      simpa using hF_line_bd x 1 (Or.inr rfl)
    calc ‖F ((x : ℂ) - (c : ℂ) * I) * (((x : ℂ) - (c : ℂ) * I - h₀ z)⁻¹) -
            F ((x : ℂ) + (c : ℂ) * I) * (((x : ℂ) + (c : ℂ) * I - h₀ z)⁻¹)‖
        ≤ ‖F ((x : ℂ) - (c : ℂ) * I)‖ / ‖(x : ℂ) - (c : ℂ) * I - h₀ z‖ +
            ‖F ((x : ℂ) + (c : ℂ) * I)‖ / ‖(x : ℂ) + (c : ℂ) * I - h₀ z‖ := by
          simpa [div_eq_mul_inv, norm_mul, norm_inv] using norm_sub_le
            (F ((x : ℂ) - (c : ℂ) * I) * (((x : ℂ) - (c : ℂ) * I - h₀ z)⁻¹))
            (F ((x : ℂ) + (c : ℂ) * I) * (((x : ℂ) + (c : ℂ) * I - h₀ z)⁻¹))
      _ ≤ ((2 * (5 : ℝ) ^ n) * Real.exp (-ε * |x|)) / (Real.pi / 12) +
            ((2 * (5 : ℝ) ^ n) * Real.exp (-ε * |x|)) / (Real.pi / 12) :=
          add_le_add (div_le_div₀ (by positivity) hb_m (by positivity) (hden_ge x hz).1)
            (div_le_div₀ (by positivity) hb_p (by positivity) (hden_ge x hz).2)
      _ = 2 * (2 * (5 : ℝ) ^ n) / (Real.pi / 12) * Real.exp (-ε * |x|) := by ring
  have hd_km : ∀ x : ℝ, DifferentiableOn ℂ (fun z ↦ (((x : ℂ) - (c : ℂ) * I - h₀ z)⁻¹))
      (ball (0 : ℂ) 1) := fun x ↦
    ((differentiableOn_const _).sub hh₀_diff).inv fun z hz h0 ↦ by
      have h0' : (x : ℂ) - (c : ℂ) * I - h₀ z = 0 := h0
      have := (hden_ge x hz).1; rw [h0', norm_zero] at this; linarith [Real.pi_pos]
  have hd_kp : ∀ x : ℝ, DifferentiableOn ℂ (fun z ↦ (((x : ℂ) + (c : ℂ) * I - h₀ z)⁻¹))
      (ball (0 : ℂ) 1) := fun x ↦
    ((differentiableOn_const _).sub hh₀_diff).inv fun z hz h0 ↦ by
      have h0' : (x : ℂ) + (c : ℂ) * I - h₀ z = 0 := h0
      have := (hden_ge x hz).2; rw [h0', norm_zero] at this; linarith [Real.pi_pos]
  have hG_diff : ∀ x ∈ (univ : Set ℝ), DifferentiableOn ℂ (G x) (ball (0 : ℂ) 1) := fun x _ ↦
    (((hd_km x).const_mul _).sub ((hd_kp x).const_mul _)).const_mul _
  have hG_ann : ∀ x (hx : x ∈ (univ : Set ℝ)), ∀ hbd' : (∃ M : ℝ, ∀ z ∈ ball 0 1, ‖G x z‖ ≤ M),
      ∫ θ, ψ θ * (DiskHardySpace.boundaryLp 2
        (DiskHardySpace.ofBoundedHolomorphic 2 (hG_diff x hx) hbd') :
          AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure = 0 := fun x hx hbd' ↦ by
    have hbd_km : ∃ M : ℝ, ∀ z ∈ ball 0 1, ‖((x : ℂ) - (c : ℂ) * I - h₀ z)⁻¹‖ ≤ M :=
      ⟨(Real.pi / 12)⁻¹, fun z hz ↦ by
        rw [norm_inv]; exact inv_anti₀ (by positivity) (hden_ge x hz).1⟩
    have hbd_kp : ∃ M : ℝ, ∀ z ∈ ball 0 1, ‖((x : ℂ) + (c : ℂ) * I - h₀ z)⁻¹‖ ≤ M :=
      ⟨(Real.pi / 12)⁻¹, fun z hz ↦ by
        rw [norm_inv]; exact inv_anti₀ (by positivity) (hden_ge x hz).2⟩
    set fm := DiskHardySpace.ofBoundedHolomorphic 2 (hd_km x) hbd_km
    set fp := DiskHardySpace.ofBoundedHolomorphic 2 (hd_kp x) hbd_kp
    set c₁ : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹ * F ((x : ℂ) - (c : ℂ) * I)
    set c₂ : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹ * F ((x : ℂ) + (c : ℂ) * I)
    have hf_eq : DiskHardySpace.ofBoundedHolomorphic 2 (hG_diff x hx) hbd' =
        c₁ • fm - c₂ • fp := DiskHardySpace.ext fun z hz ↦ by
      rw [DiskHardySpace.ofBoundedHolomorphic_apply_of_mem _ _ _ hz, DiskHardySpace.sub_apply,
        DiskHardySpace.smul_apply, DiskHardySpace.smul_apply,
        DiskHardySpace.ofBoundedHolomorphic_apply_of_mem _ _ _ hz,
        DiskHardySpace.ofBoundedHolomorphic_apply_of_mem _ _ _ hz]
      dsimp [G, c₁, c₂]; ring
    rw [hf_eq, map_sub, map_smul, map_smul]
    have hae_sub := Lp.coeFn_sub (c₁ • DiskHardySpace.boundaryLp 2 fm)
      (c₂ • DiskHardySpace.boundaryLp 2 fp)
    have hae_1 := Lp.coeFn_smul c₁ (DiskHardySpace.boundaryLp 2 fm)
    have hae_2 := Lp.coeFn_smul c₂ (DiskHardySpace.boundaryLp 2 fp)
    have hint_1 := (integrable_mul_of_ae_norm_le' hψ (Lp.aestronglyMeasurable _)
      (ae_norm_boundaryLp_ofBoundedHolomorphic_le (hd_km x) hbd_km hbd_km.choose_spec)).const_mul
      c₁
    have hint_2 := (integrable_mul_of_ae_norm_le' hψ (Lp.aestronglyMeasurable _)
      (ae_norm_boundaryLp_ofBoundedHolomorphic_le (hd_kp x) hbd_kp hbd_kp.choose_spec)).const_mul
      c₂
    have hae_tot : (fun θ ↦ ψ θ * ((c₁ • DiskHardySpace.boundaryLp 2 fm -
          c₂ • DiskHardySpace.boundaryLp 2 fp : Lp ℂ _ _) : AddCircle (1 : ℝ) → ℂ) θ)
        =ᵐ[unitCircleMeasure]
        fun θ ↦ c₁ * (ψ θ * (DiskHardySpace.boundaryLp 2 fm : AddCircle (1 : ℝ) → ℂ) θ) -
          c₂ * (ψ θ * (DiskHardySpace.boundaryLp 2 fp : AddCircle (1 : ℝ) → ℂ) θ) := by
      filter_upwards [hae_sub, hae_1, hae_2] with θ hs h1 h2
      rw [hs, Pi.sub_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
    have h_int_eq := integral_congr_ae hae_tot
    rw [h_int_eq, integral_sub hint_1 hint_2, integral_const_mul, integral_const_mul,
      h_ann_res ((x : ℂ) - (c : ℂ) * I) (by simp [abs_of_pos hc_pos, hc_gt_half]) (hd_km x)
        hbd_km,
      h_ann_res ((x : ℂ) + (c : ℂ) * I) (by simp [abs_of_pos hc_pos, hc_gt_half]) (hd_kp x)
        hbd_kp]
    simp
  have hG_cont : ContinuousOn (fun p : ℝ × ℂ ↦ G p.1 p.2) (univ ×ˢ ball (0 : ℂ) 1) := by
    have hc_Fm : Continuous (fun p : ℝ × ℂ ↦ F ((p.1 : ℂ) - (c : ℂ) * I)) :=
      hF_diff.continuousOn.comp_continuous (by fun_prop) fun p ↦ by
        change |((p.1 : ℂ) - (c : ℂ) * I).im| < 2 * Real.pi / 3
        simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_sub, abs_neg, abs_of_pos hc_pos]; exact hc_lt
    have hc_Fp : Continuous (fun p : ℝ × ℂ ↦ F ((p.1 : ℂ) + (c : ℂ) * I)) :=
      hF_diff.continuousOn.comp_continuous (by fun_prop) fun p ↦ by
        change |((p.1 : ℂ) + (c : ℂ) * I).im| < 2 * Real.pi / 3
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add, abs_of_pos hc_pos]; exact hc_lt
    have hc_h₀ : ContinuousOn (fun p : ℝ × ℂ ↦ h₀ p.2) (univ ×ˢ ball (0 : ℂ) 1) :=
      hh₀_diff.continuousOn.comp continuousOn_snd fun _ hp ↦ hp.2
    exact ((((hc_Fm.continuousOn.mul
      ((((Complex.continuous_ofReal.comp continuous_fst).continuousOn.sub continuousOn_const).sub
        hc_h₀).inv₀ fun p hp h0 ↦ by
          have h0' : (p.1 : ℂ) - (c : ℂ) * I - h₀ p.2 = 0 := h0
          have := (hden_ge p.1 hp.2).1; rw [h0', norm_zero] at this; linarith [Real.pi_pos])).sub
      (hc_Fp.continuousOn.mul
        ((((Complex.continuous_ofReal.comp continuous_fst).continuousOn.add
          continuousOn_const).sub hc_h₀).inv₀ fun p hp h0 ↦ by
            have h0' : (p.1 : ℂ) + (c : ℂ) * I - h₀ p.2 = 0 := h0
            have := (hden_ge p.1 hp.2).2; rw [h0', norm_zero] at this; linarith [Real.pi_pos]))
      ).const_mul _))
  have hg_eq : ∀ z ∈ ball (0 : ℂ) 1, (F ∘ h₀) z = ∫ x in (univ : Set ℝ), G x z := fun z hz ↦ by
    rw [Measure.restrict_univ]
    have hcau : F (h₀ z) = (2 * (Real.pi : ℂ) * I)⁻¹ *
        ∫ x : ℝ, (F ((x : ℂ) - (c : ℂ) * I) / ((x : ℂ) - (c : ℂ) * I - h₀ z) -
          F ((x : ℂ) + (c : ℂ) * I) / ((x : ℂ) + (c : ℂ) * I - h₀ z)) :=
      cauchy_horizontal_strip_formula hε0 hε3 n (hh₀_im hz)
    change F (h₀ z) = _
    rw [hcau, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp [G]; simp only [div_eq_mul_inv])
  exact boundaryPairing_eq_zero_of_setIntegral_eq hψ MeasurableSet.univ
    (integrableOn_univ.mpr ((integrable_exp_neg_mul_abs hε0).const_mul K0))
    hG_cont hG_diff hG_bd hG_ann hd hbd hg_eq

private lemma hasWeakStarCompleteFrequencies_canonStrip :
    HasWeakStarCompleteFrequencies {w : ℂ | |w.im| < Real.pi / 2} := by
  intro h₀ hh₀_diff hh₀_bij ψ hψ h_ann g hg_diff hg_bd
  have hbdd_S₀ : BddBelow (koenigsImRange {w : ℂ | |w.im| < Real.pi / 2}) ∧
      BddAbove (koenigsImRange {w : ℂ | |w.im| < Real.pi / 2}) :=
    ⟨⟨-(Real.pi / 2), by rintro _ ⟨w, hw, rfl⟩; exact (abs_lt.mp hw).1.le⟩,
      ⟨Real.pi / 2, by rintro _ ⟨w, hw, rfl⟩; exact (abs_lt.mp hw).2.le⟩⟩
  have hh₀_im : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → |(h₀ z).im| < Real.pi / 2 := fun hz ↦
    hh₀_bij.mapsTo hz
  have h_ann_h₀ : ∀ t : ℝ, ∀ hbd : (∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
      ‖Complex.exp ((t : ℂ) * I * h₀ z)‖ ≤ M),
      ∫ θ, ψ θ * (DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2
        (Complex.differentiable_exp.comp_differentiableOn
          ((differentiableOn_const ((t : ℂ) * I)).mul hh₀_diff)) hbd) :
          AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure = 0 := fun t hbd ↦
    h_ann ((t : ℂ) * I) (imag_mem_koenigsBoundedExpSet_of_bdd_im hbdd_S₀ t) hbd
  let Γ : ℂ → ℂ := tanhHalf ∘ h₀
  let Γinv : ℂ → ℂ := Function.invFunOn h₀ (ball 0 1) ∘ artanhLog
  obtain ⟨hbij_t, hmaps_art, hdiff_art, hleft_t, hright_t⟩ := bijOn_tanhHalf_canonStrip
  have hΓ_bij : BijOn Γ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := hbij_t.comp hh₀_bij
  have hS0_sub : {w : ℂ | |w.im| < Real.pi / 2} ⊆ {w : ℂ | |w.im| < 2 * Real.pi / 3} :=
    fun u (hu : |u.im| < Real.pi / 2) ↦ hu.trans (by linarith [Real.pi_pos])
  have hΓ_diff : DifferentiableOn ℂ Γ (ball (0 : ℂ) 1) :=
    (differentiableOn_tanhHalf_wide.mono hS0_sub).comp hh₀_diff hh₀_bij.mapsTo
  have hh₀_inv_diff : DifferentiableOn ℂ (Function.invFunOn h₀ (ball 0 1))
      {w : ℂ | |w.im| < Real.pi / 2} := by
    have hinv := DifferentiableOn.invFunOn hh₀_diff isOpen_ball hh₀_bij.injOn
    rwa [hh₀_bij.image_eq] at hinv
  have hΓinv_diff : DifferentiableOn ℂ Γinv (ball (0 : ℂ) 1) :=
    hh₀_inv_diff.comp hdiff_art hmaps_art
  have hΓinv_maps : MapsTo Γinv (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun _ hz ↦
    Function.invFunOn_mem (hh₀_bij.surjOn (hmaps_art hz))
  have hΓ_left : LeftInvOn Γinv Γ (ball (0 : ℂ) 1) := fun _ hz ↦ by
    dsimp [Γ, Γinv]; rw [hleft_t (hh₀_bij.mapsTo hz)]; exact hh₀_bij.injOn.leftInvOn_invFunOn hz
  have hΓ_right : RightInvOn Γinv Γ (ball (0 : ℂ) 1) := fun _ hz ↦ by
    dsimp [Γ, Γinv]; rw [Function.invFunOn_eq (hh₀_bij.surjOn (hmaps_art hz)), hright_t hz]
  obtain ⟨u, a_d, _, hΓ_form⟩ := TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
    hΓ_diff hΓinv_diff hΓ_bij.mapsTo hΓinv_maps hΓ_left hΓ_right
  set uc : ℂ := (u : ℂ); set ac : ℂ := (a_d : ℂ)
  have huc_norm : ‖uc‖ = 1 := Circle.norm_coe u
  have huc_ne : uc ≠ 0 := Circle.coe_ne_zero u
  have hac_lt : ‖ac‖ < 1 := a_d.norm_lt_one
  let Γext : ℂ → ℂ := fun z ↦ uc * ((z - ac) / (1 - starRingEnd ℂ ac * z))
  have hΓ_eq_ext : ∀ z ∈ ball (0 : ℂ) 1, Γ z = Γext z := fun z hz ↦ by
    have hd := hΓ_form (Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz))
    rwa [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] at hd
  have hden_ne : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 - starRingEnd ℂ ac * z ≠ 0 := fun z hz h0 ↦ by
    have h1 : ‖starRingEnd ℂ ac * z‖ < 1 := by
      rw [norm_mul, RingHomIsometric.norm_map]; nlinarith [norm_nonneg z, norm_nonneg ac]
    have h2 : starRingEnd ℂ ac * z = 1 := by linear_combination -h0
    rw [h2, norm_one] at h1; exact lt_irrefl 1 h1
  have hΓext_cont : ContinuousOn Γext (closedBall (0 : ℂ) 1) :=
    continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun z hz ↦ hden_ne z (mem_closedBall_zero_iff.mp hz))
  have hΓext_sphere_norm : ∀ ξ : ℂ, ‖ξ‖ = 1 → ‖Γext ξ‖ = 1 := fun ξ hξ ↦ by
    have hξ_ne : ξ - ac ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [h] at hξ; linarith
    have hden_eq : 1 - starRingEnd ℂ ac * ξ = ξ * starRingEnd ℂ (ξ - ac) := by
      rw [map_sub, mul_sub]
      have : ξ * starRingEnd ℂ ξ = 1 := by
        rw [mul_comm, Complex.conj_mul', hξ]; norm_num
      rw [this]; ring
    dsimp [Γext]
    rw [norm_mul, huc_norm, one_mul, norm_div, hden_eq, norm_mul, hξ, one_mul,
      RingHomIsometric.norm_map, div_self (norm_ne_zero_iff.mpr hξ_ne)]
  have hΓext_inj : InjOn Γext (closedBall (0 : ℂ) 1) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have hcross := (div_eq_div_iff (hden_ne z₁ (mem_closedBall_zero_iff.mp hz₁))
      (hden_ne z₂ (mem_closedBall_zero_iff.mp hz₂))).mp (mul_left_cancel₀ huc_ne heq)
    have hfac : (z₁ - z₂) * (1 - starRingEnd ℂ ac * ac) = 0 := by linear_combination hcross
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (hden_ne ac hac_lt.le))
  set Ebad : Set (AddCircle (1 : ℝ)) :=
    {θ | Γext (circleChar θ) = 1 ∨ Γext (circleChar θ) = -1}
  have hEbad_zero : unitCircleMeasure Ebad = 0 := by
    have hinj_w : Function.Injective (fun θ ↦ Γext (circleChar θ)) := fun _ _ heq ↦
      circleChar_injective (hΓext_inj (by simp [norm_circleChar]) (by simp [norm_circleChar]) heq)
    have hfin1 : ({θ : AddCircle (1 : ℝ) | Γext (circleChar θ) = 1}).Finite :=
      Set.Subsingleton.finite fun _ h1 _ h2 ↦ hinj_w (Eq.trans h1 (Eq.symm h2))
    have hfin2 : ({θ : AddCircle (1 : ℝ) | Γext (circleChar θ) = -1}).Finite :=
      Set.Subsingleton.finite fun _ h1 _ h2 ↦ hinj_w (Eq.trans h1 (Eq.symm h2))
    exact unitCircleMeasure_finite_eq_zero (hfin1.union hfin2)
  have hbv_ae_of_lim : ∀ {g₀ : ℂ → ℂ} (hg₀ : DifferentiableOn ℂ g₀ (ball 0 1))
      (hbd₀ : ∃ M : ℝ, ∀ z ∈ ball 0 1, ‖g₀ z‖ ≤ M) {gb : AddCircle (1 : ℝ) → ℂ},
      (∀ θ ∉ Ebad, Tendsto (fun r : ℝ ↦ g₀ ((r : ℂ) * circleChar θ)) (𝓝[<] 1) (𝓝 (gb θ))) →
      (DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2 hg₀ hbd₀) :
        AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] gb := fun {g₀} hg₀ hbd₀ {gb} hlim ↦ by
    obtain ⟨ns, hns, hae⟩ :=
      (tendstoInMeasure_radialSlice_ofBoundedHolomorphic 2 hg₀ hbd₀).exists_seq_tendsto_ae
    have hae_not_bad : ∀ᵐ θ ∂unitCircleMeasure, θ ∉ Ebad := by
      change (Ebadᶜ : Set (AddCircle (1 : ℝ))) ∈ ae unitCircleMeasure
      rwa [compl_mem_ae_iff]
    filter_upwards [hae, hae_not_bad] with θ hθ hnb
    exact tendsto_nhds_unique hθ
      ((hlim θ hnb).comp (tendsto_radialSeq_nhdsLT_one'.comp hns.tendsto_atTop))
  have hart_cont : ∀ θ ∉ Ebad,
      Tendsto (fun r : ℝ ↦ h₀ ((r : ℂ) * circleChar θ)) (𝓝[<] 1)
        (𝓝 (artanhLog (Γext (circleChar θ)))) := fun θ hθ ↦ by
    have hξ_norm : ‖Γext (circleChar θ)‖ = 1 := hΓext_sphere_norm _ (norm_circleChar θ)
    have hξ_ne1 : Γext (circleChar θ) ≠ 1 := fun h1 ↦ hθ (Or.inl h1)
    have hξ_nen1 : Γext (circleChar θ) ≠ -1 := fun h1 ↦ hθ (Or.inr h1)
    set ζ := Γext (circleChar θ)
    have h1mζ : 1 - ζ ≠ 0 := sub_ne_zero.mpr hξ_ne1.symm
    have h1pζ : 1 + ζ ≠ 0 := fun h0 ↦ hξ_nen1 (by linear_combination h0)
    have hq_ne : (1 + ζ) / (1 - ζ) ≠ 0 := div_ne_zero h1pζ h1mζ
    have hq_re : ((1 + ζ) / (1 - ζ)).re = 0 := by
      rw [cayley_re_eq ζ, hξ_norm, one_pow, sub_self, zero_div]
    have hq_slit : (1 + ζ) / (1 - ζ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr fun him ↦ hq_ne (Complex.ext hq_re him))
    have hΓ_lim : Tendsto (fun r : ℝ ↦ Γext ((r : ℂ) * circleChar θ)) (𝓝[<] 1)
        (𝓝 (Γext (circleChar θ))) := by
      have hc : Tendsto (fun r : ℝ ↦ (r : ℂ) * circleChar θ) (𝓝[<] 1)
          (𝓝 ((1 : ℂ) * circleChar θ)) :=
        ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul_const _
      rw [one_mul] at hc
      refine (hΓext_cont.continuousWithinAt (by simp [norm_circleChar])).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hc, ?_⟩)
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      exact ball_subset_closedBall (mul_circleChar_mem_ball'' hr.1 hr.2 θ)
    have hlog_lim : Tendsto (fun r : ℝ ↦ artanhLog (Γext ((r : ℂ) * circleChar θ))) (𝓝[<] 1)
        (𝓝 (artanhLog ζ)) :=
      (continuousAt_clog hq_slit).tendsto.comp
        (((tendsto_const_nhds.add hΓ_lim)).div (tendsto_const_nhds.sub hΓ_lim) h1mζ)
    refine hlog_lim.congr' ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    have hm := mul_circleChar_mem_ball'' hr.1 hr.2 θ
    rw [← hΓ_eq_ext _ hm]; dsimp [Γ]; exact hleft_t (hh₀_bij.mapsTo hm)
  have h_ann_Γpow : ∀ n : ℕ,
      ∫ θ, ψ θ * Γext (circleChar θ) ^ n ∂unitCircleMeasure = 0 := fun n ↦ by
    let εk : ℕ → ℝ := fun k ↦ ((k : ℝ) + 4)⁻¹
    have hεk_pos : ∀ k : ℕ, 0 < εk k := fun k ↦ by dsimp [εk]; positivity
    have hεk_le : ∀ k : ℕ, εk k ≤ 1 / 3 := fun k ↦ by
      dsimp [εk]; rw [inv_le_comm₀ (by positivity) (by positivity)]; linarith
    let gk : ℕ → AddCircle (1 : ℝ) → ℂ := fun k θ ↦
      ((2 : ℂ) / (Complex.exp ((εk k : ℂ) * artanhLog (Γext (circleChar θ))) +
        Complex.exp (-((εk k : ℂ) * artanhLog (Γext (circleChar θ)))))) *
        Γext (circleChar θ) ^ n
    have him_art : ∀ θ : AddCircle (1 : ℝ),
        |(artanhLog (Γext (circleChar θ))).im| ≤ 2 * Real.pi / 3 := fun θ ↦ by
      rw [artanhLog, Complex.log_im]
      have hξ_norm : ‖Γext (circleChar θ)‖ = 1 := hΓext_sphere_norm _ (norm_circleChar θ)
      set ζ := Γext (circleChar θ)
      have hq_re : ((1 + ζ) / (1 - ζ)).re = 0 := by
        rw [cayley_re_eq ζ, hξ_norm, one_pow, sub_self, zero_div]
      have habs_arg : |((1 + ζ) / (1 - ζ)).arg| ≤ Real.pi / 2 :=
        Complex.abs_arg_le_pi_div_two_iff.mpr (le_of_eq hq_re.symm)
      linarith [Real.pi_pos]
    have hk_pair : ∀ k : ℕ,
        AEStronglyMeasurable (fun θ ↦ ψ θ * gk k θ) unitCircleMeasure ∧
          ∫ θ, ψ θ * gk k θ ∂unitCircleMeasure = 0 := fun k ↦ by
      let Fk : ℂ → ℂ := fun ζ ↦
        ((2 : ℂ) / (Complex.exp ((εk k : ℂ) * ζ) + Complex.exp (-((εk k : ℂ) * ζ)))) *
          tanhHalf ζ ^ n
      have hFk_diff : DifferentiableOn ℂ (Fk ∘ h₀) (ball (0 : ℂ) 1) := by
        refine DifferentiableOn.mul ?_ (hΓ_diff.pow n)
        intro z hz
        exact ((differentiableOn_const 2).div
          ((Complex.differentiable_exp.comp_differentiableOn
            ((differentiableOn_const _).mul hh₀_diff)).add
            (Complex.differentiable_exp.comp_differentiableOn
              (((differentiableOn_const _).mul hh₀_diff).neg)))
          (fun _ hu ↦ (norm_sechEps_bounds (hεk_pos k) (hεk_le k)
            ((hh₀_im hu).le.trans (by linarith [Real.pi_pos]))).1)) z hz
      have hFk_bd : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖(Fk ∘ h₀) z‖ ≤ M := by
        refine ⟨2, fun z hz ↦ ?_⟩
        dsimp [Fk]; rw [norm_mul, norm_pow]
        have hw : |(h₀ z).im| ≤ 2 * Real.pi / 3 := (hh₀_im hz).le.trans (by linarith [Real.pi_pos])
        calc ‖(2 : ℂ) / _‖ * ‖tanhHalf (h₀ z)‖ ^ n
            ≤ 2 * 1 ^ n := mul_le_mul (norm_sechEps_bounds (hεk_pos k) (hεk_le k) hw).2.1
              (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp (hΓ_bij.mapsTo hz)).le n)
              (by positivity) zero_le_two
          _ = 2 := by simp
      have h0 := boundaryPairing_sechMulTanhHalfPow_eq_zero hh₀_diff hh₀_im hψ h_ann_h₀ n
        (hεk_pos k) (hεk_le k) hFk_diff hFk_bd
      have hae_k := hbv_ae_of_lim hFk_diff hFk_bd (gb := gk k) fun θ hθ ↦ by
        have hl_h₀ := hart_cont θ hθ
        have hD_ne := (norm_sechEps_bounds (hεk_pos k) (hεk_le k) (him_art θ)).1
        have hsech_lim : Tendsto (fun r : ℝ ↦
            (2 : ℂ) / (Complex.exp ((εk k : ℂ) * h₀ ((r : ℂ) * circleChar θ)) +
              Complex.exp (-((εk k : ℂ) * h₀ ((r : ℂ) * circleChar θ))))) (𝓝[<] 1)
            (𝓝 ((2 : ℂ) / (Complex.exp ((εk k : ℂ) * artanhLog (Γext (circleChar θ))) +
              Complex.exp (-((εk k : ℂ) * artanhLog (Γext (circleChar θ))))))) :=
          tendsto_const_nhds.div
            ((Complex.continuous_exp.tendsto _ |>.comp (tendsto_const_nhds.mul hl_h₀)).add
              (Complex.continuous_exp.tendsto _ |>.comp ((tendsto_const_nhds.mul hl_h₀).neg)))
            hD_ne
        have hΓ_lim : Tendsto (fun r : ℝ ↦ tanhHalf (h₀ ((r : ℂ) * circleChar θ)) ^ n) (𝓝[<] 1)
            (𝓝 (Γext (circleChar θ) ^ n)) := by
          have hc : Tendsto (fun r : ℝ ↦ (r : ℂ) * circleChar θ) (𝓝[<] 1)
              (𝓝 ((1 : ℂ) * circleChar θ)) :=
            ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul_const _
          rw [one_mul] at hc
          refine (((hΓext_cont.continuousWithinAt (by simp [norm_circleChar])).tendsto.comp
            (tendsto_nhdsWithin_iff.mpr ⟨hc, ?_⟩)).pow n).congr' ?_
          · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
            exact ball_subset_closedBall (mul_circleChar_mem_ball'' hr.1 hr.2 θ)
          · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
            exact congrArg (· ^ n) (hΓ_eq_ext _ (mul_circleChar_mem_ball'' hr.1 hr.2 θ)).symm
        exact hsech_lim.mul hΓ_lim
      have hae_mul : (fun θ ↦ ψ θ * (DiskHardySpace.boundaryLp 2
            (DiskHardySpace.ofBoundedHolomorphic 2 hFk_diff hFk_bd) :
              AddCircle (1 : ℝ) → ℂ) θ) =ᵐ[unitCircleMeasure] fun θ ↦ ψ θ * gk k θ :=
        hae_k.mono fun θ hθ ↦ by dsimp only at hθ ⊢; rw [hθ]
      exact ⟨(hψ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)).congr hae_mul,
        (integral_congr_ae hae_mul.symm).trans h0⟩
    have hdom_lim : Tendsto (fun k : ℕ ↦ ∫ θ, ψ θ * gk k θ ∂unitCircleMeasure)
        atTop (𝓝 (∫ θ, ψ θ * Γext (circleChar θ) ^ n ∂unitCircleMeasure)) := by
      refine tendsto_integral_of_dominated_convergence (fun θ ↦ 2 * ‖ψ θ‖)
        (fun k ↦ (hk_pair k).1) (hψ.norm.const_mul 2)
        (fun k ↦ Eventually.of_forall fun θ ↦ ?_) (Eventually.of_forall fun θ ↦ ?_)
      · dsimp [gk]
        rw [norm_mul, norm_mul, norm_pow, hΓext_sphere_norm _ (norm_circleChar θ), one_pow,
          mul_one, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (norm_sechEps_bounds (hεk_pos k) (hεk_le k) (him_art θ)).2.1 (norm_nonneg _)
      · have hε_zero : Tendsto (fun k : ℕ ↦ (εk k : ℂ) * artanhLog (Γext (circleChar θ)))
            atTop (𝓝 0) := by
          have hinv : Tendsto εk atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using ((Complex.continuous_ofReal.tendsto 0).comp hinv).mul_const _
        have hsech0 : Tendsto (fun k : ℕ ↦
            (2 : ℂ) / (Complex.exp ((εk k : ℂ) * artanhLog (Γext (circleChar θ))) +
              Complex.exp (-((εk k : ℂ) * artanhLog (Γext (circleChar θ))))))
            atTop (𝓝 ((2 : ℂ) / (Complex.exp 0 + Complex.exp (-0)))) :=
          tendsto_const_nhds.div
            ((Complex.continuous_exp.tendsto 0).comp hε_zero |>.add
              ((Complex.continuous_exp.tendsto (-0)).comp hε_zero.neg))
            (by norm_num [Complex.exp_zero])
        rw [neg_zero, Complex.exp_zero, show (2 : ℂ) / (1 + 1) = 1 by norm_num] at hsech0
        simpa [gk] using (hsech0.mul_const (Γext (circleChar θ) ^ n)).const_mul (ψ θ)
    exact tendsto_nhds_unique hdom_lim
      (tendsto_const_nhds.congr fun k ↦ (hk_pair k).2.symm)
  exact boundaryPairing_eq_zero_of_ann_mobius_powers hψ huc_norm hac_lt h_ann_Γpow hg_diff hg_bd

/-- **Unconditional weak-star completeness of imaginary frequencies on horizontal strips**: every
open horizontal strip `Ω = {w : ℂ | a < w.im ∧ w.im < b}` (`a < b`) satisfies
`HasWeakStarCompleteFrequencies Ω` in Lean with standard axioms. -/
theorem IsHorizontalStrip.hasWeakStarCompleteFrequencies {Ω : Set ℂ} (hΩ : IsHorizontalStrip Ω) :
    HasWeakStarCompleteFrequencies Ω := by
  have hbdd_Ω := hΩ.bdd_koenigsImRange
  rcases hΩ with ⟨a, b, hab, rfl⟩
  intro h hh_diff hh_bij ψ hψ h_ann g hg_diff hg_bd
  set scale : ℝ := Real.pi / (b - a)
  have hscale_pos : 0 < scale := div_pos Real.pi_pos (sub_pos.mpr hab)
  set mid : ℝ := (a + b) / 2
  let h₀ : ℂ → ℂ := fun z ↦ (scale : ℂ) * (h z - (mid : ℂ) * I)
  have hh₀_diff : DifferentiableOn ℂ h₀ (ball (0 : ℂ) 1) :=
    (hh_diff.sub (differentiableOn_const _)).const_mul _
  have hba : 0 < b - a := sub_pos.mpr hab
  have hscale_half : scale * ((b - a) / 2) = Real.pi / 2 := by
    dsimp [scale]; field_simp [hba.ne']
  have hscale_nhalf : scale * (-((b - a) / 2)) = -(Real.pi / 2) := by linarith
  have hh₀_maps : MapsTo h₀ (ball (0 : ℂ) 1) {w : ℂ | |w.im| < Real.pi / 2} := fun z hz ↦ by
    have hw : a < (h z).im ∧ (h z).im < b := hh_bij.mapsTo hz
    change |(h₀ z).im| < Real.pi / 2
    have him : (h₀ z).im = scale * ((h z).im - mid) := by simp [h₀]
    rw [him, abs_lt, ← hscale_nhalf, ← hscale_half]
    exact ⟨mul_lt_mul_of_pos_left (by dsimp [mid]; linarith [hw.1]) hscale_pos,
      mul_lt_mul_of_pos_left (by dsimp [mid]; linarith [hw.2]) hscale_pos⟩
  have hh₀_bij : BijOn h₀ (ball (0 : ℂ) 1) {w : ℂ | |w.im| < Real.pi / 2} := by
    refine ⟨hh₀_maps, fun z₁ hz₁ z₂ hz₂ heq ↦ hh_bij.injOn hz₁ hz₂ ?_, fun w hw ↦ ?_⟩
    · have h1 := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hscale_pos.ne') heq
      linear_combination h1
    · set w_orig : ℂ := ((w / (scale : ℂ)) + (mid : ℂ) * I)
      have hw_orig : w_orig ∈ {u : ℂ | a < u.im ∧ u.im < b} := by
        have him : w_orig.im = w.im / scale + mid := by
          simp [w_orig, div_eq_mul_inv, ← Complex.ofReal_inv]
        change a < w_orig.im ∧ w_orig.im < b; rw [him]
        have hw' := abs_lt.mp (show |w.im| < Real.pi / 2 from hw)
        have h1 : -((b - a) / 2) < w.im / scale := by
          rw [lt_div_iff₀ hscale_pos, mul_comm, hscale_nhalf]; exact hw'.1
        have h2 : w.im / scale < (b - a) / 2 := by
          rw [div_lt_iff₀ hscale_pos, mul_comm, hscale_half]; exact hw'.2
        exact ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
      obtain ⟨z, hz, hhz⟩ := hh_bij.surjOn hw_orig
      refine ⟨z, hz, ?_⟩
      dsimp [h₀]; rw [hhz]; dsimp [w_orig]
      field_simp [Complex.ofReal_ne_zero.mpr hscale_pos.ne']; ring
  refine hasWeakStarCompleteFrequencies_canonStrip h₀ hh₀_diff hh₀_bij ψ hψ ?_ g hg_diff hg_bd
  intro lam hlam hbd
  have hlam_re : lam.re = 0 := by
    obtain ⟨B, hB⟩ := hlam
    by_contra hre_ne
    have hgt : B < lam.re * ((max B 0 + 1) / lam.re) := by
      rw [mul_div_cancel₀ _ hre_ne]; linarith [le_max_left B 0]
    set x : ℝ := (max B 0 + 1) / lam.re
    have hmem : (x : ℂ) ∈ {w : ℂ | |w.im| < Real.pi / 2} := by
      change |(x : ℂ).im| < Real.pi / 2; simp [Real.pi_pos]
    have hle := hB ⟨(x : ℂ), hmem, rfl⟩
    simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] at hle
    linarith
  set t : ℝ := lam.im
  have hlam_eq : lam = (t : ℂ) * I := by apply Complex.ext <;> simp [t, hlam_re]
  set lam' : ℂ := ((t * scale : ℝ) : ℂ) * I
  have hlam' : lam' ∈ koenigsBoundedExpSet {w : ℂ | a < w.im ∧ w.im < b} :=
    imag_mem_koenigsBoundedExpSet_of_bdd_im hbdd_Ω (t * scale)
  set c_f : ℂ := Complex.exp (-(t : ℂ) * I * (scale : ℂ) * (mid : ℂ) * I)
  have hsplit : ∀ z : ℂ, Complex.exp (lam * h₀ z) = c_f * Complex.exp (lam' * h z) := fun z ↦ by
    rw [hlam_eq]; dsimp [h₀, lam', c_f]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  obtain ⟨Mlam, hMlam⟩ := mem_koenigsBoundedExpSet_iff_exists_norm_exp_le.mp hlam'
  have hbd_lam : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖Complex.exp (lam' * h z)‖ ≤ M :=
    ⟨Mlam, fun z hz ↦ hMlam _ (hh_bij.mapsTo hz)⟩
  have hd1 := Complex.differentiable_exp.comp_differentiableOn
    ((differentiableOn_const lam).mul hh₀_diff)
  have hd2 := Complex.differentiable_exp.comp_differentiableOn
    ((differentiableOn_const lam').mul hh_diff)
  have hf_eq : DiskHardySpace.ofBoundedHolomorphic 2 hd1 hbd =
      c_f • DiskHardySpace.ofBoundedHolomorphic 2 hd2 hbd_lam :=
    DiskHardySpace.ext fun z hz ↦ by
      rw [DiskHardySpace.ofBoundedHolomorphic_apply_of_mem _ _ _ hz, DiskHardySpace.smul_apply,
        DiskHardySpace.ofBoundedHolomorphic_apply_of_mem _ _ _ hz]
      exact hsplit z
  rw [hf_eq, map_smul]
  have hae := Lp.coeFn_smul c_f
    (DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2 hd2 hbd_lam))
  have hmul_eq : ∫ θ, ψ θ * ((c_f • DiskHardySpace.boundaryLp 2
        (DiskHardySpace.ofBoundedHolomorphic 2 hd2 hbd_lam) : Lp ℂ _ _) :
        AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure =
      ∫ θ, c_f * (ψ θ * (DiskHardySpace.boundaryLp 2
        (DiskHardySpace.ofBoundedHolomorphic 2 hd2 hbd_lam) : AddCircle (1 : ℝ) → ℂ) θ)
        ∂unitCircleMeasure :=
    integral_congr_ae (hae.mono fun θ hθ ↦ by
      change ψ θ * _ = _; rw [hθ, Pi.smul_apply, smul_eq_mul]; ring)
  rw [hmul_eq, integral_const_mul, h_ann lam' hlam' hbd_lam, mul_zero]

/-- **Unconditional `H^p` exponential density on horizontal strips**: for every open horizontal
strip `Ω = {w : ℂ | a < w.im ∧ w.im < b}`, every `1 ≤ p < ∞`, and every conformal bijection
`h : ball 0 1 → Ω`, the bounded exponentials `exp (lam * h z)` (`lam ∈ koenigsBoundedExpSet Ω`)
span a norm-dense subspace of `DiskHardySpace p`. -/
theorem IsHorizontalStrip.dense_span_exp_diskHardySpace {Ω : Set ℂ} (hΩ : IsHorizontalStrip Ω)
    (p : ℝ) [Fact (1 ≤ p)] {h : ℂ → ℂ} (hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hh_bij : BijOn h (ball (0 : ℂ) 1) Ω) :
    Dense (Submodule.span ℂ
      {f : DiskHardySpace p | ∃ lam ∈ koenigsBoundedExpSet Ω,
        ∀ z ∈ ball (0 : ℂ) 1, f z = Complex.exp (lam * h z)} :
      Set (DiskHardySpace p)) :=
  hΩ.hasWeakStarCompleteFrequencies.dense_span_exp_diskHardySpace p hh_diff hh_bij

end HorizontalStripCompleteFrequencies

end Complex
