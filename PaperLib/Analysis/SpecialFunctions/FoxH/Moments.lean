module

public import PaperLib.Analysis.SpecialFunctions.FoxH.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Power-Weighted Lower Incomplete Gamma Moments and Small-Argument Asymptotics

This module evaluates the power-weighted lower incomplete Gamma moment
$$\int_0^D \gamma(a, A x^\alpha) x^{b - 1}\,dx$$
in terms of Mellin--Barnes integrals, Fox's $H_{2,3}^{1,2}$ function, and convergent power
series, and establishes explicit small-argument remainder bounds and little-$o$ asymptotics as
$A D^\alpha \to 0^+$.

## Main declarations

* `Real.integrableOn_lowerIncompleteGamma_mul_rpow_Ioc`: integrability of
  $x \mapsto \gamma(a, A x^\alpha) x^{b - 1}$ on $(0, D]$.
* `Real.integral_lowerIncompleteGamma_mul_rpow_eq_mellinBarnes`,
  `Real.integral_lowerIncompleteGamma_mul_rpow_eq_foxH`,
  `Real.integral_lowerIncompleteGamma_mul_rpow_eq_foxH_half`,
  `Real.integral_Ioc_zero_one_lowerIncompleteGamma_mul_rpow_eq_foxH`: Mellin--Barnes and Fox
  $H_{2,3}^{1,2}$ representations of power-weighted lower incomplete Gamma moments.
* `Real.summable_lowerIncompleteGamma_series`, `Real.lowerIncompleteGamma_eq_tsum`,
  `Real.summable_lowerIncompleteGamma_mul_rpow_series`,
  `Real.integral_lowerIncompleteGamma_mul_rpow_eq_tsum`: convergent power series expansions for
  $\gamma(a, u)$ and its power-weighted moments.
* `Real.abs_integral_lowerIncompleteGamma_mul_rpow_sub_le`,
  `Real.isLittleO_integral_lowerIncompleteGamma_mul_rpow_nhdsWithin_zero`,
  `Real.tendsto_integral_lowerIncompleteGamma_mul_rpow_div_nhdsWithin_zero`,
  `Real.isLittleO_integral_lowerIncompleteGamma_mul_rpow_small_A`,
  `Real.isLittleO_integral_lowerIncompleteGamma_mul_rpow_small_D`: small-argument asymptotics.
-/

@[expose] public section

noncomputable section

open Real Filter MeasureTheory Set Asymptotics
open scoped Topology Interval

namespace Real

/-! ### Mellin--Barnes and Fox $H_{2,3}^{1,2}$ moment representations -/

/-- Integrability of the power-weighted lower incomplete Gamma integrand
$x \mapsto \gamma(a, A x^\alpha) x^{b - 1}$ on $(0, D]$ for `0 < a` and `0 < b`. -/
theorem integrableOn_lowerIncompleteGamma_mul_rpow_Ioc {a b : ℝ} (α D A : ℝ)
    (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ TauCeti.lowerIncompleteGamma a (A * x ^ α) * x ^ (b - 1))
      (Ioc 0 D) := by
  have hdom : IntegrableOn (fun x : ℝ ↦ Gamma a * x ^ (b - 1)) (Ioc 0 D) :=
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < b - 1)).1).const_mul
      (Gamma a)
  refine hdom.mono' ?_ ?_
  · have hcont : ContinuousOn (fun x : ℝ ↦ TauCeti.lowerIncompleteGamma a (A * x ^ α) * x ^ (b - 1))
        (Ioi 0) := fun x (hx : 0 < x) ↦
      (((TauCeti.continuous_lowerIncompleteGamma a).continuousAt.comp
        ((continuousAt_rpow_const x α (Or.inl hx.ne')).const_mul A)).mul
        (continuousAt_rpow_const x (b - 1) (Or.inl hx.ne'))).continuousWithinAt
    exact (hcont.aestronglyMeasurable measurableSet_Ioi).mono_measure
      (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x (hx : x ∈ Ioc 0 D)
    rw [Real.norm_of_nonneg (mul_nonneg (TauCeti.lowerIncompleteGamma_nonneg _ _)
      (rpow_nonneg hx.1.le _))]
    exact mul_le_mul_of_nonneg_right (TauCeti.lowerIncompleteGamma_le_Gamma ha _)
      (rpow_nonneg hx.1.le _)

private lemma moment_fubini_integrable {a b α D A c : ℝ}
    (hb : 0 < b) (hα : 0 < α) (hA : 0 < A) (hc : 0 < c) (hca : c < a) :
    Integrable
      (Function.uncurry
        fun x t : ℝ ↦
          (Complex.Gamma ((a : ℂ) - ((c : ℂ) + t * Complex.I)) *
            Complex.Gamma ((c : ℂ) + t * Complex.I) /
            Complex.Gamma (1 + ((c : ℂ) + t * Complex.I))) *
            ((A * x ^ α : ℝ) : ℂ) ^ ((c : ℂ) + t * Complex.I) * ((x ^ (b - 1) : ℝ) : ℂ))
      ((volume.restrict (Ioc 0 D)).prod volume) := by
  obtain ⟨C, hC⟩ := Complex.exists_norm_Gamma_le_mul_inv_one_add_sq_pow (σ := a - c)
    (fun n h ↦ by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]) 1
  have hint_x : IntegrableOn (fun x : ℝ ↦ A ^ c * x ^ (α * c + b - 1)) (Ioc 0 D) :=
    ((intervalIntegral.intervalIntegrable_rpow'
      (by nlinarith : (-1 : ℝ) < α * c + b - 1)).1).const_mul (A ^ c)
  refine (hint_x.mul_prod (integrable_inv_one_add_sq.const_mul (c⁻¹ * C))).mono' ?_ ?_
  · refine Complex.aestronglyMeasurable_prod_Ioi Ioc_subset_Ioi_self fun p hp ↦ ?_
    have hp1 : 0 < p.1 := hp.1
    have hEq1 : (fun q : ℝ × ℝ ↦ Complex.Gamma ((a : ℂ) - ((c : ℂ) + q.2 * Complex.I))) =
        (fun t : ℝ ↦ Complex.Gamma (((a - c : ℝ) : ℂ) + (-t : ℝ) * Complex.I)) ∘ Prod.snd := by
      ext q; simp only [Function.comp_apply]; congr 1; push_cast; ring
    have hEq3 : (fun q : ℝ × ℝ ↦ Complex.Gamma (1 + ((c : ℂ) + q.2 * Complex.I))) =
        (fun t : ℝ ↦ Complex.Gamma (((1 + c : ℝ) : ℂ) + t * Complex.I)) ∘ Prod.snd := by
      ext q; simp only [Function.comp_apply]; congr 1; push_cast; ring
    have hG1 : ContinuousAt (fun q : ℝ × ℝ ↦
        Complex.Gamma ((a : ℂ) - ((c : ℂ) + q.2 * Complex.I))) p := by
      rw [hEq1]
      exact (Complex.continuous_Gamma_add_vertical (by linarith : 0 < a - c)).continuousAt.comp
        continuousAt_snd.neg
    have hG2 : ContinuousAt (fun q : ℝ × ℝ ↦ Complex.Gamma ((c : ℂ) + q.2 * Complex.I)) p :=
      (Complex.continuous_Gamma_add_vertical hc).continuousAt.comp continuousAt_snd
    have hG3 : ContinuousAt (fun q : ℝ × ℝ ↦
        Complex.Gamma (1 + ((c : ℂ) + q.2 * Complex.I))) p := by
      rw [hEq3]
      exact (Complex.continuous_Gamma_add_vertical (by linarith : 0 < 1 + c)).continuousAt.comp
        continuousAt_snd
    have hG3_ne : Complex.Gamma (1 + ((c : ℂ) + p.2 * Complex.I)) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hpow1 : ContinuousAt (fun q : ℝ × ℝ ↦
        ((A * q.1 ^ α : ℝ) : ℂ) ^ ((c : ℂ) + q.2 * Complex.I)) p :=
      (Complex.continuous_ofReal.continuousAt.comp (((continuousAt_rpow_const p.1 α
        (Or.inl hp1.ne')).const_mul A).comp continuousAt_fst)).cpow (by fun_prop)
        (Or.inl (by simpa using mul_pos hA (rpow_pos_of_pos hp1 α)))
    have hpow2 : ContinuousAt (fun q : ℝ × ℝ ↦ ((q.1 ^ (b - 1) : ℝ) : ℂ)) p :=
      Complex.continuous_ofReal.continuousAt.comp
        ((continuousAt_rpow_const p.1 (b - 1) (Or.inl hp1.ne')).comp continuousAt_fst)
    exact (((hG1.mul hG2).div hG3 hG3_ne).mul hpow1 |>.mul hpow2).continuousWithinAt
  · filter_upwards [Complex.ae_mem_prod_fst measurableSet_Ioc] with p (hx : p.1 ∈ Ioc 0 D)
    have hx0 : 0 < p.1 := hx.1; dsimp only [Function.uncurry]
    have hs0 : (c : ℂ) + p.2 * Complex.I ≠ 0 := by
      intro h; have hre := congrArg Complex.re h; simp [hc.ne'] at hre
    have hG1 : Complex.Gamma (1 + ((c : ℂ) + p.2 * Complex.I)) =
        ((c : ℂ) + p.2 * Complex.I) * Complex.Gamma ((c : ℂ) + p.2 * Complex.I) := by
      rw [add_comm]; exact Complex.Gamma_add_one ((c : ℂ) + p.2 * Complex.I) hs0
    have hG0 : Complex.Gamma ((c : ℂ) + p.2 * Complex.I) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp [hc])
    have hsub : (a : ℂ) - ((c : ℂ) + p.2 * Complex.I) =
        ((a - c : ℝ) : ℂ) + (-p.2 : ℝ) * Complex.I := by push_cast; ring
    have hrat : Complex.Gamma ((a : ℂ) - ((c : ℂ) + p.2 * Complex.I)) *
          Complex.Gamma ((c : ℂ) + p.2 * Complex.I) /
          Complex.Gamma (1 + ((c : ℂ) + p.2 * Complex.I)) =
        ((c : ℂ) + p.2 * Complex.I)⁻¹ *
          Complex.Gamma (((a - c : ℝ) : ℂ) + (-p.2 : ℝ) * Complex.I) := by
      rw [hG1, hsub, mul_div_mul_right _ _ hG0, div_eq_mul_inv, mul_comm]
    have hinv_le : ‖(c : ℂ) + p.2 * Complex.I‖⁻¹ ≤ c⁻¹ :=
      inv_anti₀ hc (by simpa using Complex.re_le_norm ((c : ℂ) + p.2 * Complex.I))
    have hG_le : ‖Complex.Gamma (((a - c : ℝ) : ℂ) + (-p.2 : ℝ) * Complex.I)‖ ≤
        C * (1 + p.2 ^ 2)⁻¹ := by
      simpa only [pow_one, neg_sq] using hC (-p.2)
    have hpow1 :
        ‖((A * p.1 ^ α : ℝ) : ℂ) ^ ((c : ℂ) + p.2 * Complex.I)‖ = A ^ c * p.1 ^ (α * c) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos hA (rpow_pos_of_pos hx0 α))]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      rw [mul_rpow hA.le (rpow_nonneg hx0.le α), ← rpow_mul hx0.le]
    have hpow2 : ‖((p.1 ^ (b - 1) : ℝ) : ℂ)‖ = p.1 ^ (b - 1) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (rpow_nonneg hx0.le _)]
    have hxp : (A ^ c * p.1 ^ (α * c)) * p.1 ^ (b - 1) = A ^ c * p.1 ^ (α * c + b - 1) := by
      rw [mul_assoc, ← rpow_add hx0]; congr 2; ring
    simp only [hrat, norm_mul, norm_inv]
    rw [hpow1, hpow2, mul_assoc _ (A ^ c * p.1 ^ (α * c)), hxp,
      mul_comm (A ^ c * p.1 ^ (α * c + b - 1))]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (rpow_nonneg hA.le _) (rpow_nonneg hx0.le _))
    calc ‖(c : ℂ) + p.2 * Complex.I‖⁻¹ *
          ‖Complex.Gamma (((a - c : ℝ) : ℂ) + (-p.2 : ℝ) * Complex.I)‖
        ≤ c⁻¹ * (C * (1 + p.2 ^ 2)⁻¹) :=
          mul_le_mul hinv_le hG_le (norm_nonneg _) (inv_nonneg.2 hc.le)
      _ = c⁻¹ * C * (1 + p.2 ^ 2)⁻¹ := by ring

/-- Mellin--Barnes vertical contour representation of the power-weighted lower incomplete Gamma
moment: for `0 < b`, `0 < α`, `0 < D`, `0 < A`, and `0 < c < a`,
$$\int_0^D \gamma(a, A x^\alpha) x^{b - 1}\,dx =
\frac{D^b}{2\pi} \int_{-\infty}^{\infty}
\frac{\Gamma(a - (c + i t))\,\Gamma(c + i t)\,\Gamma(\alpha(c + i t) + b)}
{\Gamma(1 + \alpha(c + i t) + b)\,\Gamma(1 + c + i t)} (A D^\alpha)^{c + i t}\,dt.$$ -/
theorem integral_lowerIncompleteGamma_mul_rpow_eq_mellinBarnes {a b α D A c : ℝ}
    (hb : 0 < b) (hα : 0 < α) (hD : 0 < D) (hA : 0 < A) (hc : 0 < c) (hca : c < a) :
    ((∫ x in Ioc 0 D, TauCeti.lowerIncompleteGamma a (A * x ^ α) * x ^ (b - 1) : ℝ) : ℂ) =
      (D : ℂ) ^ (b : ℂ) * (2 * (π : ℂ))⁻¹ *
        ∫ t : ℝ,
          (Complex.Gamma ((a : ℂ) - ((c : ℂ) + t * Complex.I)) *
            Complex.Gamma ((c : ℂ) + t * Complex.I) *
            Complex.Gamma ((α : ℂ) * ((c : ℂ) + t * Complex.I) + (b : ℂ)) /
            (Complex.Gamma (1 + (α : ℂ) * ((c : ℂ) + t * Complex.I) + (b : ℂ)) *
              Complex.Gamma (1 + ((c : ℂ) + t * Complex.I)))) *
            ((A * D ^ α : ℝ) : ℂ) ^ ((c : ℂ) + t * Complex.I) := by
  let G : ℝ → ℝ → ℂ := fun x t ↦
    (Complex.Gamma ((a : ℂ) - ((c : ℂ) + t * Complex.I)) *
      Complex.Gamma ((c : ℂ) + t * Complex.I) /
      Complex.Gamma (1 + ((c : ℂ) + t * Complex.I))) *
      ((A * x ^ α : ℝ) : ℂ) ^ ((c : ℂ) + t * Complex.I) * ((x ^ (b - 1) : ℝ) : ℂ)
  have hint := moment_fubini_integrable (D := D) hb hα hA hc hca
  have hswap := integral_integral_swap hint
  have hpi : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  have hlhs :
      (∫ x in Ioc 0 D, ∫ t : ℝ, G x t) = 2 * (π : ℂ) *
        ((∫ x in Ioc 0 D, TauCeti.lowerIncompleteGamma a (A * x ^ α) * x ^ (b - 1) : ℝ) : ℂ) := by
    have hcongr : (∫ x in Ioc 0 D, ∫ t : ℝ, G x t) = ∫ x in Ioc 0 D,
        (2 * (π : ℂ)) * ((TauCeti.lowerIncompleteGamma a (A * x ^ α) * x ^ (b - 1) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x (hx : x ∈ Ioc 0 D) ↦ ?_
      have hmb :=
        Complex.lowerIncompleteGamma_eq_mellinBarnes (mul_pos hA (rpow_pos_of_pos hx.1 α)) hc hca
      have hinner_eq :
          (∫ t : ℝ, (Complex.Gamma ((a : ℂ) - ((c : ℂ) + t * Complex.I)) *
              Complex.Gamma ((c : ℂ) + t * Complex.I) /
              Complex.Gamma (1 + ((c : ℂ) + t * Complex.I))) *
              ((A * x ^ α : ℝ) : ℂ) ^ ((c : ℂ) + t * Complex.I)) =
            2 * (π : ℂ) * (TauCeti.lowerIncompleteGamma a (A * x ^ α) : ℂ) := by
        rw [hmb, ← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
      have hint_eq : (∫ t : ℝ, G x t) = (∫ t : ℝ,
          (Complex.Gamma ((a : ℂ) - ((c : ℂ) + t * Complex.I)) *
            Complex.Gamma ((c : ℂ) + t * Complex.I) /
            Complex.Gamma (1 + ((c : ℂ) + t * Complex.I))) *
            ((A * x ^ α : ℝ) : ℂ) ^ ((c : ℂ) + t * Complex.I)) * ((x ^ (b - 1) : ℝ) : ℂ) := by
        simpa only [G] using integral_mul_const ((x ^ (b - 1) : ℝ) : ℂ) _
      rw [hint_eq, hinner_eq, Complex.ofReal_mul]; ring
    rw [hcongr, integral_const_mul, Complex.integral_ofReal_set]
  have hrhs :
      (∫ t : ℝ, ∫ x in Ioc 0 D, G x t) = (D : ℂ) ^ (b : ℂ) * ∫ t : ℝ,
        (Complex.Gamma ((a : ℂ) - ((c : ℂ) + t * Complex.I)) *
          Complex.Gamma ((c : ℂ) + t * Complex.I) *
          Complex.Gamma ((α : ℂ) * ((c : ℂ) + t * Complex.I) + (b : ℂ)) /
          (Complex.Gamma (1 + (α : ℂ) * ((c : ℂ) + t * Complex.I) + (b : ℂ)) *
            Complex.Gamma (1 + ((c : ℂ) + t * Complex.I)))) *
          ((A * D ^ α : ℝ) : ℂ) ^ ((c : ℂ) + t * Complex.I) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
    set s : ℂ := (c : ℂ) + t * Complex.I
    have hx_congr : ∫ x in Ioc 0 D, G x t = ∫ x in Ioc 0 D,
        ((Complex.Gamma ((a : ℂ) - s) * Complex.Gamma s / Complex.Gamma (1 + s)) *
          (A : ℂ) ^ s) * (x : ℂ) ^ ((α : ℂ) * s + (b : ℂ) - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x (hx : x ∈ Ioc 0 D) ↦ ?_
      have hx0 : 0 < x := hx.1; dsimp only [G]
      have hxb : ((x ^ (b - 1) : ℝ) : ℂ) = (x : ℂ) ^ ((b : ℂ) - 1) := by
        rw [Complex.ofReal_cpow hx0.le]; push_cast; rfl
      have hxp : (x : ℂ) ^ ((α : ℂ) * s) * (x : ℂ) ^ ((b : ℂ) - 1) =
          (x : ℂ) ^ ((α : ℂ) * s + (b : ℂ) - 1) := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hx0.ne')]; congr 1; ring
      rw [Complex.ofReal_mul_rpow_cpow hA hx0 α s, hxb]
      calc Complex.Gamma ((a : ℂ) - s) * Complex.Gamma s / Complex.Gamma (1 + s) *
            ((A : ℂ) ^ s * (x : ℂ) ^ ((α : ℂ) * s)) * (x : ℂ) ^ ((b : ℂ) - 1)
          = ((Complex.Gamma ((a : ℂ) - s) * Complex.Gamma s / Complex.Gamma (1 + s)) *
              (A : ℂ) ^ s) * ((x : ℂ) ^ ((α : ℂ) * s) * (x : ℂ) ^ ((b : ℂ) - 1)) := by ring
        _ = _ := by rw [hxp]
    rw [hx_congr, integral_const_mul, ← intervalIntegral.integral_of_le hD.le]
    have hw0 : (α : ℂ) * s + (b : ℂ) ≠ 0 := by
      intro h; have hre0 := congrArg Complex.re h; simp [s] at hre0; nlinarith
    have hint_x := _root_.integral_cpow (a := (0 : ℝ)) (b := D)
      (r := (α : ℂ) * s + (b : ℂ) - 1) (Or.inl (by simp [s]; nlinarith))
    rw [show ((α : ℂ) * s + (b : ℂ) - 1) + 1 = (α : ℂ) * s + (b : ℂ) by ring,
      Complex.ofReal_zero, Complex.zero_cpow hw0, sub_zero] at hint_x
    have hG1 : Complex.Gamma (1 + ((α : ℂ) * s + (b : ℂ))) =
        ((α : ℂ) * s + (b : ℂ)) * Complex.Gamma ((α : ℂ) * s + (b : ℂ)) := by
      rw [add_comm]; exact Complex.Gamma_add_one ((α : ℂ) * s + (b : ℂ)) hw0
    have hG0 : Complex.Gamma ((α : ℂ) * s + (b : ℂ)) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp [s]; nlinarith)
    have hG1s : Complex.Gamma (1 + s) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp [s]; linarith)
    have hD_pow : (D : ℂ) ^ ((α : ℂ) * s + (b : ℂ)) =
        (D : ℂ) ^ (b : ℂ) * ((D ^ α : ℝ) : ℂ) ^ s := by
      rw [add_comm ((α : ℂ) * s) (b : ℂ), Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hD.ne'),
        Complex.ofReal_rpow_cpow hD α s]
    have hAD : (A : ℂ) ^ s * ((D ^ α : ℝ) : ℂ) ^ s = ((A * D ^ α : ℝ) : ℂ) ^ s := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hA.le (rpow_nonneg hD.le α)]
    rw [hint_x, add_assoc (1 : ℂ) ((α : ℂ) * s) (b : ℂ), hG1, hD_pow, ← hAD]
    have hcancel :
        Complex.Gamma ((a : ℂ) - s) * Complex.Gamma s * Complex.Gamma ((α : ℂ) * s + (b : ℂ)) /
          (((α : ℂ) * s + (b : ℂ)) * Complex.Gamma ((α : ℂ) * s + (b : ℂ)) *
            Complex.Gamma (1 + s)) =
        Complex.Gamma ((a : ℂ) - s) * Complex.Gamma s /
          (((α : ℂ) * s + (b : ℂ)) * Complex.Gamma (1 + s)) := by
      rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hw0 hG0) hG1s) (mul_ne_zero hw0 hG1s)]; ring
    rw [hcancel]; field_simp [hw0, hG1s]
  rw [mul_assoc ((D : ℂ) ^ (b : ℂ)), mul_comm (2 * (π : ℂ))⁻¹, ← mul_assoc, ← hrhs, ← hswap, hlhs]
  field_simp [hpi]

/-- Fox $H_{2,3}^{1,2}$ representation of the power-weighted lower incomplete Gamma moment:
for `0 < b`, `0 < α`, `0 < D`, `0 < A`, and `0 < c < a`,
$$\int_0^D \gamma(a, A x^\alpha) x^{b - 1}\,dx =
D^b H_{2,3}^{1,2}\left[ A D^\alpha \,\middle|\,
\begin{matrix} (1, 1), (1 - b, \alpha) \\ (a, 1), (-b, \alpha), (0, 1) \end{matrix} \right].$$ -/
theorem integral_lowerIncompleteGamma_mul_rpow_eq_foxH {a b α D A c : ℝ}
    (hb : 0 < b) (hα : 0 < α) (hD : 0 < D) (hA : 0 < A) (hc : 0 < c) (hca : c < a) :
    ((∫ x in Ioc 0 D, TauCeti.lowerIncompleteGamma a (A * x ^ α) * x ^ (b - 1) : ℝ) : ℂ) =
      (D : ℂ) ^ (b : ℂ) *
        Complex.foxH 2 3 1 2 ![(1, 1), (1 - (b : ℂ), α)]
          ![((a : ℂ), 1), (-(b : ℂ), α), (0, 1)] c ((A * D ^ α : ℝ) : ℂ) := by
  rw [integral_lowerIncompleteGamma_mul_rpow_eq_mellinBarnes hb hα hD hA hc hca,
    Complex.foxH_def, mul_assoc]
  congr 2; refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [Complex.mellinBarnesKernel_two_three_one_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have h1 : Complex.Gamma (1 + (α : ℂ) * ((c : ℂ) + t * Complex.I) + (b : ℂ)) =
      Complex.Gamma (1 - -(b : ℂ) + (α : ℂ) * ((c : ℂ) + t * Complex.I)) := by congr 1; ring
  have h2 : Complex.Gamma (1 + ((c : ℂ) + t * Complex.I)) =
      Complex.Gamma (1 - 0 + ((1 : ℝ) : ℂ) * ((c : ℂ) + t * Complex.I)) := by
    congr 1; push_cast; ring
  have h3 : Complex.Gamma (1 - (1 - (b : ℂ)) + (α : ℂ) * ((c : ℂ) + t * Complex.I)) =
      Complex.Gamma ((α : ℂ) * ((c : ℂ) + t * Complex.I) + (b : ℂ)) := by congr 1; ring
  rw [h1, h2, h3]; simp only [Complex.ofReal_one, one_mul, sub_self, zero_add]; ring

/-- Half-line specialization ($c = 1/2$) of `Real.integral_lowerIncompleteGamma_mul_rpow_eq_foxH`
for `1 ≤ a`. -/
theorem integral_lowerIncompleteGamma_mul_rpow_eq_foxH_half {a b α D A : ℝ}
    (ha : 1 ≤ a) (hb : 0 < b) (hα : 0 < α) (hD : 0 < D) (hA : 0 < A) :
    ((∫ x in Ioc 0 D, TauCeti.lowerIncompleteGamma a (A * x ^ α) * x ^ (b - 1) : ℝ) : ℂ) =
      (D : ℂ) ^ (b : ℂ) *
        Complex.foxH 2 3 1 2 ![(1, 1), (1 - (b : ℂ), α)]
          ![((a : ℂ), 1), (-(b : ℂ), α), (0, 1)] (1 / 2) ((A * D ^ α : ℝ) : ℂ) :=
  integral_lowerIncompleteGamma_mul_rpow_eq_foxH hb hα hD hA (by norm_num) (by linarith)

/-- Unit-interval specialization ($D = 1$) of
`Real.integral_lowerIncompleteGamma_mul_rpow_eq_foxH`. -/
theorem integral_Ioc_zero_one_lowerIncompleteGamma_mul_rpow_eq_foxH {a b α A c : ℝ}
    (hb : 0 < b) (hα : 0 < α) (hA : 0 < A) (hc : 0 < c) (hca : c < a) :
    ((∫ x in Ioc 0 1, TauCeti.lowerIncompleteGamma a (A * x ^ α) * x ^ (b - 1) : ℝ) : ℂ) =
      Complex.foxH 2 3 1 2 ![(1, 1), (1 - (b : ℂ), α)]
        ![((a : ℂ), 1), (-(b : ℂ), α), (0, 1)] c (A : ℂ) := by
  simpa using integral_lowerIncompleteGamma_mul_rpow_eq_foxH hb hα zero_lt_one hA hc hca

/-! ### Convergent power series for $\gamma(a, u)$ and power-weighted moments -/

/-- Summability of the normalized power series for `TauCeti.lowerIncompleteGamma a u`. -/
theorem summable_lowerIncompleteGamma_series {a : ℝ} (ha : 0 < a) (u : ℝ) :
    Summable fun τ : ℕ ↦ (-u) ^ τ / ((τ.factorial : ℝ) * (a + τ)) := by
  refine ((Real.summable_pow_div_factorial |u|).mul_left a⁻¹).of_norm_bounded fun τ ↦ ?_
  have haτ : a ≤ a + (τ : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg τ)
  have hfac : (0 : ℝ) < (τ.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos τ)
  rw [norm_div, norm_pow, norm_neg, Real.norm_of_nonneg (mul_nonneg hfac.le (by positivity)),
    Real.norm_eq_abs]
  calc |u| ^ τ / ((τ.factorial : ℝ) * (a + τ)) ≤ |u| ^ τ / ((τ.factorial : ℝ) * a) :=
      div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg u) τ) (by positivity)
        (mul_le_mul_of_nonneg_left haτ hfac.le)
    _ = a⁻¹ * (|u| ^ τ / (τ.factorial : ℝ)) := by ring

private lemma integral_tsum_of_summable_norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → α → ℝ} (hF_meas : ∀ τ : ℕ, AEStronglyMeasurable (F τ) μ)
    (hF_int : ∀ τ : ℕ, Integrable (F τ) μ)
    (hF_sum : Summable fun τ : ℕ ↦ ∫ x, ‖F τ x‖ ∂μ) :
    ∫ x, ∑' τ : ℕ, F τ x ∂μ = ∑' τ : ℕ, ∫ x, F τ x ∂μ := by
  refine MeasureTheory.integral_tsum hF_meas ?_
  have heq : (fun τ : ℕ ↦ ∫⁻ x, ‖F τ x‖ₑ ∂μ) =
      fun τ : ℕ ↦ ENNReal.ofReal (∫ x, ‖F τ x‖ ∂μ) := by
    ext τ
    rw [ofReal_integral_eq_lintegral_ofReal (hF_int τ).norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    simp_rw [← ofReal_norm]
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun τ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_sum]
  exact ENNReal.ofReal_ne_top

private lemma integrable_Ioc_rpow_const_mul {c p D : ℝ} (hp : 0 < p) :
    Integrable (fun x : ℝ ↦ c * x ^ (p - 1)) (volume.restrict (Ioc 0 D)) :=
  ((intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < p - 1)).1).const_mul c

/-- Closed-form evaluation $\int_{(0, D]} c x^{p - 1}\,dx = c D^p / p$ for `0 < p` and `0 < D`. -/
theorem integral_Ioc_rpow_const_mul {c p D : ℝ} (hp : 0 < p) (hD : 0 < D) :
    ∫ x in Ioc 0 D, c * x ^ (p - 1) = c * D ^ p / p := by
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hD.le,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < p - 1)),
    sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]; ring

private lemma integral_Ioc_norm_mul_rpow {c p D : ℝ} (hp : 0 < p) (hD : 0 < D) :
    ∫ x in Ioc 0 D, ‖c * x ^ (p - 1)‖ = |c| * D ^ p / p := by
  have hcongr : ∫ x in Ioc 0 D, ‖c * x ^ (p - 1)‖ = ∫ x in Ioc 0 D, |c| * x ^ (p - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x (hx : x ∈ Ioc 0 D) ↦ ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (rpow_nonneg hx.1.le _)]
  rw [hcongr, integral_Ioc_rpow_const_mul hp hD]

/-- Exact convergent power series of the lower incomplete Gamma function for `0 < a` and `0 ≤ u`:
$$\gamma(a, u) = u^a \sum_{\tau = 0}^{\infty} \frac{(-u)^\tau}{\tau!\,(a + \tau)}.$$ -/
theorem lowerIncompleteGamma_eq_tsum {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    TauCeti.lowerIncompleteGamma a u =
      u ^ a * ∑' τ : ℕ, (-u) ^ τ / ((τ.factorial : ℝ) * (a + τ)) := by
  rcases hu.eq_or_lt with rfl | hu0
  · simp [Real.zero_rpow ha.ne']
  rw [TauCeti.lowerIncompleteGamma_eq_integral hu0.le, intervalIntegral.integral_of_le hu0.le]
  let f : ℕ → ℝ → ℝ := fun τ t ↦ ((-1 : ℝ) ^ τ / (τ.factorial : ℝ)) * t ^ (a + τ - 1)
  have hpt : ∀ t ∈ Ioc 0 u, t ^ (a - 1) * Real.exp (-t) = ∑' τ : ℕ, f τ t := fun t ht ↦ by
    have hexp : Real.exp (-t) = ∑' τ : ℕ, (-t) ^ τ / (τ.factorial : ℝ) := by
      rw [Real.exp_eq_exp_ℝ]; exact congrFun NormedSpace.exp_eq_tsum_div (-t)
    rw [hexp, ← tsum_mul_left]; refine tsum_congr fun τ ↦ ?_; dsimp only [f]
    have hpow : t ^ (a + (τ : ℝ) - 1) = t ^ (a - 1) * t ^ τ := by
      rw [show a + (τ : ℝ) - 1 = (a - 1) + (τ : ℝ) by ring, rpow_add ht.1, rpow_natCast]
    rw [hpow, neg_eq_neg_one_mul t, mul_pow]; ring
  have hf_int : ∀ τ : ℕ, Integrable (f τ) (volume.restrict (Ioc 0 u)) := fun τ ↦
    integrable_Ioc_rpow_const_mul (by positivity : 0 < a + (τ : ℝ))
  have hnorm_val : ∀ τ : ℕ,
      ∫ t in Ioc 0 u, ‖f τ t‖ = u ^ (a + τ) / ((τ.factorial : ℝ) * (a + τ)) := fun τ ↦ by
    have haτ_pos : 0 < a + (τ : ℝ) := by positivity
    have hfac_pos : (0 : ℝ) < (τ.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos τ)
    dsimp only [f]
    rw [integral_Ioc_norm_mul_rpow haτ_pos hu0, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_nonneg (Nat.cast_nonneg _)]
    field_simp [haτ_pos.ne', hfac_pos.ne']
  have hnorm_sum : Summable fun τ : ℕ ↦ ∫ t in Ioc 0 u, ‖f τ t‖ := by
    simp_rw [hnorm_val]
    refine ((Real.summable_pow_div_factorial u).mul_left (u ^ a / a)).of_nonneg_of_le
      (fun τ ↦ by positivity) fun τ ↦ ?_
    have hfac_pos : (0 : ℝ) < (τ.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos τ)
    have hupow : u ^ (a + (τ : ℝ)) = u ^ a * u ^ τ := by rw [rpow_add hu0, rpow_natCast]
    rw [hupow]
    calc
      u ^ a * u ^ τ / ((τ.factorial : ℝ) * (a + τ)) ≤
          u ^ a * u ^ τ / ((τ.factorial : ℝ) * a) :=
        div_le_div_of_nonneg_left (mul_nonneg (rpow_nonneg hu0.le a) (pow_nonneg hu0.le τ))
          (by positivity) (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg τ))
            hfac_pos.le)
      _ = u ^ a / a * (u ^ τ / (τ.factorial : ℝ)) := by ring
  rw [setIntegral_congr_fun measurableSet_Ioc hpt,
    integral_tsum_of_summable_norm (fun τ ↦ (hf_int τ).aestronglyMeasurable) hf_int hnorm_sum,
    ← tsum_mul_left]
  refine tsum_congr fun τ ↦ ?_; dsimp only [f]
  have haτ_pos : 0 < a + (τ : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < (τ.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos τ)
  have hupow : u ^ (a + (τ : ℝ)) = u ^ a * u ^ τ := by rw [rpow_add hu0, rpow_natCast]
  rw [integral_Ioc_rpow_const_mul haτ_pos hu0, hupow, neg_eq_neg_one_mul u, mul_pow]
  field_simp [haτ_pos.ne', hfac_pos.ne']

/-- Summability of the power-weighted incomplete Gamma moment series for `0 < a`, `0 < b`,
`0 < α`, `0 < D`, and `0 < A`. -/
theorem summable_lowerIncompleteGamma_mul_rpow_series {a b α D A : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hD : 0 < D) (hA : 0 < A) :
    Summable fun τ : ℕ ↦
      (-(A * D ^ α)) ^ τ / ((τ.factorial : ℝ) * (a + τ) * (α * (a + τ) + b)) := by
  let y : ℝ := A * D ^ α
  have hy : 0 < y := mul_pos hA (rpow_pos_of_pos hD α)
  refine ((Real.summable_pow_div_factorial y).mul_left (a * (α * a + b))⁻¹).of_norm_bounded
    fun τ ↦ ?_
  have haτ : a ≤ a + (τ : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg τ)
  have habτ : α * a + b ≤ α * (a + (τ : ℝ)) + b := by nlinarith
  have haτ_pos : 0 < a + (τ : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < (τ.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos τ)
  rw [norm_div, norm_pow, norm_neg, Real.norm_of_nonneg hy.le, Real.norm_of_nonneg (by positivity)]
  calc
    y ^ τ / ((τ.factorial : ℝ) * (a + τ) * (α * (a + τ) + b)) ≤
        y ^ τ / ((τ.factorial : ℝ) * a * (α * a + b)) := by
      refine div_le_div_of_nonneg_left (pow_nonneg hy.le τ) (by positivity) ?_
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul haτ habτ (by positivity) haτ_pos.le) hfac_pos.le
    _ = (a * (α * a + b))⁻¹ * (y ^ τ / (τ.factorial : ℝ)) := by
      simp only [div_eq_mul_inv, mul_inv]; ring

/-- Exact convergent power series of the power-weighted lower incomplete Gamma moment:
for `0 < a`, `0 < b`, `0 < α`, `0 < D`, and `0 < A`,
$$\int_0^D \gamma(a, A x^\alpha) x^{b - 1}\,dx =
D^b (A D^\alpha)^a \sum_{\tau = 0}^{\infty}
\frac{(-A D^\alpha)^\tau}{\tau!\,(a + \tau)(\alpha(a + \tau) + b)}.$$ -/
theorem integral_lowerIncompleteGamma_mul_rpow_eq_tsum {a b α D A : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hD : 0 < D) (hA : 0 < A) :
    ∫ x in Ioc 0 D, TauCeti.lowerIncompleteGamma a (A * x ^ α) * x ^ (b - 1) =
      D ^ b * (A * D ^ α) ^ a *
        ∑' τ : ℕ, (-(A * D ^ α)) ^ τ / ((τ.factorial : ℝ) * (a + τ) * (α * (a + τ) + b)) := by
  let g : ℕ → ℝ → ℝ :=
    fun τ x ↦ (A ^ a * (-A) ^ τ / ((τ.factorial : ℝ) * (a + τ))) * x ^ (α * (a + τ) + b - 1)
  have hpt : ∀ x ∈ Ioc 0 D,
      TauCeti.lowerIncompleteGamma a (A * x ^ α) * x ^ (b - 1) = ∑' τ : ℕ, g τ x := fun x hx ↦ by
    have hx0 : 0 < x := hx.1
    rw [lowerIncompleteGamma_eq_tsum ha (mul_pos hA (rpow_pos_of_pos hx0 α)).le,
      ← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun τ ↦ ?_; dsimp only [g]
    have hAx : (A * x ^ α) ^ a * (-(A * x ^ α)) ^ τ = A ^ a * (-A) ^ τ * x ^ (α * (a + τ)) := by
      rw [mul_rpow hA.le (rpow_nonneg hx0.le α), neg_mul_eq_neg_mul, mul_pow,
        ← rpow_mul hx0.le, ← rpow_natCast (x ^ α) τ, ← rpow_mul hx0.le,
        show A ^ a * x ^ (α * a) * ((-A) ^ τ * x ^ (α * (τ : ℝ))) =
          A ^ a * (-A) ^ τ * (x ^ (α * a) * x ^ (α * (τ : ℝ))) by ring, ← rpow_add hx0]
      ring_nf
    have hxp : x ^ (α * (a + τ)) * x ^ (b - 1) = x ^ (α * (a + τ) + b - 1) := by
      rw [← rpow_add hx0]; congr 1; ring
    calc (A * x ^ α) ^ a * ((-(A * x ^ α)) ^ τ / ((τ.factorial : ℝ) * (a + τ))) * x ^ (b - 1)
        = ((A * x ^ α) ^ a * (-(A * x ^ α)) ^ τ) * x ^ (b - 1) /
            ((τ.factorial : ℝ) * (a + τ)) := by ring
      _ = A ^ a * (-A) ^ τ * (x ^ (α * (a + τ)) * x ^ (b - 1)) /
            ((τ.factorial : ℝ) * (a + τ)) := by rw [hAx]; ring
      _ = _ := by rw [hxp]; ring
  have hg_int : ∀ τ : ℕ, Integrable (g τ) (volume.restrict (Ioc 0 D)) := fun τ ↦
    integrable_Ioc_rpow_const_mul (by nlinarith : 0 < α * (a + (τ : ℝ)) + b)
  have hDpow : ∀ τ : ℕ,
      D ^ (α * (a + (τ : ℝ)) + b) = D ^ b * (D ^ α) ^ a * (D ^ α) ^ τ := fun τ ↦ by
    rw [show α * (a + (τ : ℝ)) + b = b + (α * a + α * τ) by ring, rpow_add hD,
      rpow_add hD, rpow_mul hD.le, rpow_mul hD.le, rpow_natCast]; ring
  have hnorm_val : ∀ τ : ℕ, ∫ x in Ioc 0 D, ‖g τ x‖ = D ^ b * (A * D ^ α) ^ a *
      ((A * D ^ α) ^ τ / ((τ.factorial : ℝ) * (a + τ) * (α * (a + τ) + b))) := fun τ ↦ by
    have haτ_pos : 0 < a + (τ : ℝ) := by positivity
    have habτ_pos : 0 < α * (a + (τ : ℝ)) + b := by positivity
    have hfac_pos : (0 : ℝ) < (τ.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos τ)
    dsimp only [g]
    rw [integral_Ioc_norm_mul_rpow habτ_pos hD, abs_div, abs_mul,
      abs_of_nonneg (rpow_nonneg hA.le a), abs_pow, abs_neg, abs_of_nonneg hA.le,
      abs_of_nonneg (by positivity), hDpow τ, mul_rpow hA.le (rpow_nonneg hD.le α), mul_pow]
    field_simp [haτ_pos.ne', habτ_pos.ne', hfac_pos.ne']
  have hnorm_sum : Summable fun τ : ℕ ↦ ∫ x in Ioc 0 D, ‖g τ x‖ := by
    simp_rw [hnorm_val]
    refine ((summable_lowerIncompleteGamma_mul_rpow_series ha hb hα hD hA).norm.mul_left
      (D ^ b * (A * D ^ α) ^ a)).of_nonneg_of_le (fun τ ↦ by positivity) fun τ ↦ ?_
    rw [norm_div, norm_pow, norm_neg, Real.norm_of_nonneg (mul_pos hA (rpow_pos_of_pos hD α)).le,
      Real.norm_of_nonneg (by positivity)]
  rw [setIntegral_congr_fun measurableSet_Ioc hpt,
    integral_tsum_of_summable_norm (fun τ ↦ (hg_int τ).aestronglyMeasurable) hg_int hnorm_sum,
    ← tsum_mul_left]
  refine tsum_congr fun τ ↦ ?_; dsimp only [g]
  have haτ_pos : 0 < a + (τ : ℝ) := by positivity
  have habτ_pos : 0 < α * (a + (τ : ℝ)) + b := by positivity
  have hfac_pos : (0 : ℝ) < (τ.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos τ)
  rw [integral_Ioc_rpow_const_mul habτ_pos hD, hDpow τ, mul_rpow hA.le (rpow_nonneg hD.le α),
    neg_mul_eq_neg_mul, mul_pow]
  field_simp [haτ_pos.ne', habτ_pos.ne', hfac_pos.ne']

/-! ### Small-argument asymptotics ($y = A D^\alpha \to 0^+$) -/

/-- Explicit remainder bound for the power-weighted incomplete Gamma moment as $y \to 0^+$:
for all `0 < a`, `0 < b`, `0 < α`, and `0 < y`,
$$\left| \int_0^1 \gamma(a, y x^\alpha) x^{b - 1}\,dx - \frac{y^a}{a(\alpha a + b)} \right|
\le \frac{e^y - 1}{a(\alpha a + b)} y^a.$$ -/
theorem abs_integral_lowerIncompleteGamma_mul_rpow_sub_le {a b α y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hy : 0 < y) :
    |(∫ x in Ioc 0 1, TauCeti.lowerIncompleteGamma a (y * x ^ α) * x ^ (b - 1)) -
        y ^ a / (a * (α * a + b))| ≤
      (Real.exp y - 1) / (a * (α * a + b)) * y ^ a := by
  have hint := integral_lowerIncompleteGamma_mul_rpow_eq_tsum ha hb hα zero_lt_one hy
  simp only [one_rpow, one_mul, mul_one] at hint; rw [hint]
  let S : ℕ → ℝ := fun τ ↦ (-y) ^ τ / ((τ.factorial : ℝ) * (a + τ) * (α * (a + τ) + b))
  have hsumS : Summable S := by
    simpa only [S, one_rpow, mul_one] using
      summable_lowerIncompleteGamma_mul_rpow_series ha hb hα zero_lt_one hy
  have hS0 : S 0 = (a * (α * a + b))⁻¹ := by simp [S]
  have hsub : y ^ a * ∑' τ : ℕ, S τ - y ^ a / (a * (α * a + b)) = y ^ a * ∑' k : ℕ, S (k + 1) := by
    rw [hsumS.tsum_eq_zero_add, hS0]; ring
  rw [hsub, abs_mul, abs_of_pos (rpow_pos_of_pos hy a)]
  have htail_le : |∑' k : ℕ, S (k + 1)| ≤ (Real.exp y - 1) / (a * (α * a + b)) := by
    have hsum_exp : Summable (fun k : ℕ ↦ y ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
      (summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial y)
    have hexp_eq : ∑' k : ℕ, y ^ (k + 1) / ((k + 1).factorial : ℝ) = Real.exp y - 1 := by
      have hexp : Real.exp y = ∑' τ : ℕ, y ^ τ / (τ.factorial : ℝ) := by
        rw [Real.exp_eq_exp_ℝ]; exact congrFun NormedSpace.exp_eq_tsum_div y
      rw [hexp, (Real.summable_pow_div_factorial y).tsum_eq_zero_add]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]; ring
    have hbound_k : ∀ k : ℕ, ‖S (k + 1)‖ ≤
        (a * (α * a + b))⁻¹ * (y ^ (k + 1) / ((k + 1).factorial : ℝ)) := fun k ↦ by
      dsimp only [S]
      have ha1 : a ≤ a + ((k + 1 : ℕ) : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
      have hab1 : α * a + b ≤ α * (a + ((k + 1 : ℕ) : ℝ)) + b := by nlinarith
      have ha1_pos : 0 < a + ((k + 1 : ℕ) : ℝ) := by positivity
      have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
      rw [norm_div, norm_pow, norm_neg, Real.norm_of_nonneg hy.le,
        Real.norm_of_nonneg (by positivity)]
      calc
        y ^ (k + 1) / (((k + 1).factorial : ℝ) * (a + (k + 1 : ℕ)) *
            (α * (a + (k + 1 : ℕ)) + b)) ≤
          y ^ (k + 1) / (((k + 1).factorial : ℝ) * a * (α * a + b)) := by
          refine div_le_div_of_nonneg_left (pow_nonneg hy.le (k + 1)) (by positivity) ?_
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul ha1 hab1 (by positivity) ha1_pos.le) hfac_pos.le
        _ = (a * (α * a + b))⁻¹ * (y ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
    have hsum_succ : Summable (fun k : ℕ ↦ ‖S (k + 1)‖) := (summable_nat_add_iff 1).2 hsumS.norm
    calc |∑' k : ℕ, S (k + 1)| ≤ ∑' k : ℕ, ‖S (k + 1)‖ := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_succ
      _ ≤ ∑' k : ℕ, (a * (α * a + b))⁻¹ * (y ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
          Summable.tsum_le_tsum hbound_k hsum_succ (hsum_exp.mul_left _)
      _ = (a * (α * a + b))⁻¹ * ∑' k : ℕ, y ^ (k + 1) / ((k + 1).factorial : ℝ) := tsum_mul_left
      _ = (Real.exp y - 1) / (a * (α * a + b)) := by rw [hexp_eq]; ring
  rw [mul_comm (y ^ a)]; exact mul_le_mul_of_nonneg_right htail_le (rpow_pos_of_pos hy a).le

/-- Small-argument little-$o$ asymptotic as $y \to 0^+$:
$$\int_0^1 \gamma(a, y x^\alpha) x^{b - 1}\,dx - \frac{y^a}{a(\alpha a + b)} = o(y^a)
\qquad (y \to 0^+).$$ -/
theorem isLittleO_integral_lowerIncompleteGamma_mul_rpow_nhdsWithin_zero {a b α : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) :
    (fun y : ℝ ↦
        (∫ x in Ioc 0 1, TauCeti.lowerIncompleteGamma a (y * x ^ α) * x ^ (b - 1)) -
          y ^ a / (a * (α * a + b))) =o[𝓝[>] 0] (fun y : ℝ ↦ y ^ a) := by
  have htend : Tendsto (fun y : ℝ ↦ (Real.exp y - 1) / (a * (α * a + b))) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun y : ℝ ↦ (Real.exp y - 1) / (a * (α * a + b))) := by fun_prop
    simpa only [show (Real.exp 0 - 1) / (a * (α * a + b)) = 0 by simp] using
      (hcont.continuousAt (x := 0)).mono_left nhdsWithin_le_nhds
  refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
  filter_upwards [htend.eventually (Metric.ball_mem_nhds 0 hc), self_mem_nhdsWithin] with y hyc hy0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (div_nonneg (sub_nonneg.2 (one_le_exp hy0.le)) (by positivity))] at hyc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hy0 a)]
  exact (abs_integral_lowerIncompleteGamma_mul_rpow_sub_le ha hb hα hy0).trans
    (mul_le_mul_of_nonneg_right hyc.le (rpow_pos_of_pos hy0 a).le)

/-- Small-argument ratio limit as $y \to 0^+$:
$$\lim_{y \to 0^+} y^{-a} \int_0^1 \gamma(a, y x^\alpha) x^{b - 1}\,dx
= \frac{1}{a(\alpha a + b)}.$$ -/
theorem tendsto_integral_lowerIncompleteGamma_mul_rpow_div_nhdsWithin_zero {a b α : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) :
    Tendsto
      (fun y : ℝ ↦
        (∫ x in Ioc 0 1, TauCeti.lowerIncompleteGamma a (y * x ^ α) * x ^ (b - 1)) / y ^ a)
      (𝓝[>] 0) (𝓝 (1 / (a * (α * a + b)))) := by
  have ho := (isLittleO_integral_lowerIncompleteGamma_mul_rpow_nhdsWithin_zero
    ha hb hα).tendsto_div_nhds_zero
  have hcongr :
      (fun y : ℝ ↦ ((∫ x in Ioc 0 1, TauCeti.lowerIncompleteGamma a (y * x ^ α) * x ^ (b - 1)) -
          y ^ a / (a * (α * a + b))) / y ^ a) =ᶠ[𝓝[>] 0]
      (fun y : ℝ ↦ (∫ x in Ioc 0 1, TauCeti.lowerIncompleteGamma a (y * x ^ α) * x ^ (b - 1)) /
          y ^ a - 1 / (a * (α * a + b))) := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    have hyp : y ^ a ≠ 0 := (rpow_pos_of_pos hy a).ne'; field_simp [hyp]
  simpa only [sub_add_cancel, zero_add] using (ho.congr' hcongr).add_const (1 / (a * (α * a + b)))

/-- Rescaling identity reducing the moment on `(0, D]` to `(0, 1]`. -/
theorem integral_Ioc_rescale {a b α D A : ℝ} (hD : 0 < D) :
    ∫ x in Ioc 0 D, TauCeti.lowerIncompleteGamma a (A * x ^ α) * x ^ (b - 1) =
      D ^ b *
        ∫ u in Ioc 0 1, TauCeti.lowerIncompleteGamma a ((A * D ^ α) * u ^ α) * u ^ (b - 1) := by
  have h1 : ∫ u in Ioc 0 1, TauCeti.lowerIncompleteGamma a ((A * D ^ α) * u ^ α) * u ^ (b - 1) =
      D ^ (1 - b) *
        ∫ u in Ioc 0 1, TauCeti.lowerIncompleteGamma a (A * (D * u) ^ α) * (D * u) ^ (b - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun u (hu : u ∈ Ioc 0 1) ↦ ?_
    have hu0 : 0 < u := hu.1
    rw [mul_rpow hD.le hu0.le, mul_rpow hD.le hu0.le]
    have hDpow : D ^ (1 - b) * D ^ (b - 1) = 1 := by
      rw [← rpow_add hD, show (1 - b) + (b - 1) = 0 by ring, rpow_zero]
    calc TauCeti.lowerIncompleteGamma a ((A * D ^ α) * u ^ α) * u ^ (b - 1)
        = TauCeti.lowerIncompleteGamma a (A * (D ^ α * u ^ α)) *
            ((D ^ (1 - b) * D ^ (b - 1)) * u ^ (b - 1)) := by
          rw [hDpow, one_mul, mul_assoc A (D ^ α) (u ^ α)]
      _ = D ^ (1 - b) * (TauCeti.lowerIncompleteGamma a (A * (D ^ α * u ^ α)) *
            (D ^ (b - 1) * u ^ (b - 1))) := by ring
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun x : ℝ ↦ TauCeti.lowerIncompleteGamma a (A * x ^ α) * x ^ (b - 1)) hD.ne'
    (a := (0 : ℝ)) (b := 1)
  rw [mul_zero, mul_one, smul_eq_mul, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le hD.le] at hcomp
  have hDpow2 : D ^ b * (D ^ (1 - b) * D⁻¹) = 1 := by
    rw [← rpow_neg_one D, ← rpow_add hD, ← rpow_add hD,
      show b + (1 - b + -1) = 0 by ring, rpow_zero]
  rw [h1, hcomp]; symm
  calc D ^ b * (D ^ (1 - b) * (D⁻¹ *
        ∫ x in Ioc 0 D, TauCeti.lowerIncompleteGamma a (A * x ^ α) * x ^ (b - 1)))
      = (D ^ b * (D ^ (1 - b) * D⁻¹)) *
          ∫ x in Ioc 0 D, TauCeti.lowerIncompleteGamma a (A * x ^ α) * x ^ (b - 1) := by ring
    _ = _ := by rw [hDpow2, one_mul]

/-- General small-argument asymptotic as $A \to 0^+$ for fixed $D > 0$. -/
theorem isLittleO_integral_lowerIncompleteGamma_mul_rpow_small_A {a b α D : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hD : 0 < D) :
    (fun A : ℝ ↦
        (∫ x in Ioc 0 D, TauCeti.lowerIncompleteGamma a (A * x ^ α) * x ^ (b - 1)) -
          D ^ b * (A * D ^ α) ^ a / (a * (α * a + b))) =o[𝓝[>] 0] (fun A : ℝ ↦ A ^ a) := by
  have ho := isLittleO_integral_lowerIncompleteGamma_mul_rpow_nhdsWithin_zero ha hb hα
  have htend : Tendsto (fun A : ℝ ↦ A * D ^ α) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hcont : Continuous (fun A : ℝ ↦ A * D ^ α) := by fun_prop
      simpa using (hcont.continuousAt (x := 0)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with A (hA : 0 < A)
      exact mul_pos hA (rpow_pos_of_pos hD α)
  refine ((ho.comp_tendsto htend).const_mul_left (D ^ b)).congr'
    (Eventually.of_forall fun A ↦ ?_) EventuallyEq.rfl |>.trans_isBigO
    (Asymptotics.isBigO_iff.2 ⟨(D ^ α) ^ a, ?_⟩)
  · simp only [Function.comp_apply]; rw [integral_Ioc_rescale hD]; ring
  · filter_upwards [self_mem_nhdsWithin] with A (hA : 0 < A)
    simp only [Function.comp_apply]
    rw [Real.norm_of_nonneg (rpow_nonneg (mul_pos hA (rpow_pos_of_pos hD α)).le a),
      Real.norm_of_nonneg (rpow_nonneg hA.le a), mul_rpow hA.le (rpow_nonneg hD.le α), mul_comm]

/-- General small-radius asymptotic as $D \to 0^+$ for fixed $A > 0$:
$$\int_0^D \gamma(a, A x^\alpha) x^{b - 1}\,dx -
\frac{A^a D^{\alpha a + b}}{a(\alpha a + b)}
= o\bigl(D^{\alpha a + b}\bigr) \qquad (D \to 0^+).$$ -/
theorem isLittleO_integral_lowerIncompleteGamma_mul_rpow_small_D {a b α A : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hA : 0 < A) :
    (fun D : ℝ ↦
        (∫ x in Ioc 0 D, TauCeti.lowerIncompleteGamma a (A * x ^ α) * x ^ (b - 1)) -
          A ^ a * D ^ (α * a + b) / (a * (α * a + b))) =o[𝓝[>] 0]
      (fun D : ℝ ↦ D ^ (α * a + b)) := by
  have ho := isLittleO_integral_lowerIncompleteGamma_mul_rpow_nhdsWithin_zero ha hb hα
  have htend : Tendsto (fun D : ℝ ↦ A * D ^ α) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hcont : ContinuousOn (fun D : ℝ ↦ A * D ^ α) (Ici (0 : ℝ)) :=
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα.le).const_mul A
      have hwa : ContinuousWithinAt (fun D : ℝ ↦ A * D ^ α) (Ici (0 : ℝ)) 0 :=
        hcont 0 (mem_Ici.2 le_rfl)
      have h0 : A * (0 : ℝ) ^ α = 0 := by simp [Real.zero_rpow hα.ne']
      simpa only [h0] using hwa.tendsto.mono_left (nhdsWithin_mono (0 : ℝ) Ioi_subset_Ici_self)
    · filter_upwards [self_mem_nhdsWithin] with D (hD : 0 < D)
      exact mul_pos hA (rpow_pos_of_pos hD α)
  have h1 :
      (fun D : ℝ ↦
        ((∫ x in Ioc 0 1, TauCeti.lowerIncompleteGamma a ((A * D ^ α) * x ^ α) * x ^ (b - 1)) -
          (A * D ^ α) ^ a / (a * (α * a + b))) * D ^ b) =o[𝓝[>] 0]
        (fun D : ℝ ↦ (A * D ^ α) ^ a * D ^ b) :=
    (ho.comp_tendsto htend).mul_isBigO (Asymptotics.isBigO_refl (fun D : ℝ ↦ D ^ b) _)
  have h2 : (fun D : ℝ ↦ (A * D ^ α) ^ a * D ^ b) =O[𝓝[>] 0] (fun D : ℝ ↦ D ^ (α * a + b)) := by
    refine Asymptotics.isBigO_iff.2 ⟨A ^ a, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with D (hD : 0 < D)
    rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg (mul_pos hA (rpow_pos_of_pos hD α)).le a)
        (rpow_nonneg hD.le b)), Real.norm_of_nonneg (rpow_nonneg hD.le (α * a + b)),
      mul_rpow hA.le (rpow_nonneg hD.le α), ← rpow_mul hD.le,
      show α * a + b = b + α * a by ring, rpow_add hD]
    exact le_of_eq (by ring)
  refine (h1.congr' ?_ EventuallyEq.rfl).trans_isBigO h2
  filter_upwards [self_mem_nhdsWithin] with D (hD : 0 < D)
  rw [integral_Ioc_rescale hD, mul_rpow hA.le (rpow_nonneg hD.le α), ← rpow_mul hD.le,
    show α * a + b = b + α * a by ring, rpow_add hD]; ring

end Real

end
