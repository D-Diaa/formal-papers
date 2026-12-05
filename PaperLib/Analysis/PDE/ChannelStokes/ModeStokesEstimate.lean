module

public import PaperLib.Analysis.PDE.ChannelStokes.ModeStokesCore

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform-in-Frequency A Priori Estimate and Uniqueness for 1D Mode Channel Stokes

This module builds on `PaperLib.Analysis.PDE.ChannelStokes.ModeStokesCore` to establish the
uniform-in-frequency `ξ : ℝ` a priori estimate (`modeStokes_apriori_estimate`) and solution
uniqueness (`modeStokesSol_unique_ne_zero`, `modeStokesSol_unique_zero`) for the 1D Fourier-mode
channel Stokes system on `(-1, 1)`.

## Main declarations

* Uniform-in-`ξ` estimate: `modeStokes_apriori_estimate`.
* Uniqueness: `modeStokesSol_unique_ne_zero`, `modeStokesSol_unique_zero`.
-/

@[expose] public section

namespace TauCeti.PDE.ChannelStokes

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal Interval Topology InnerProductSpace

/-! ### Private analytic and hyperbolic integral helpers -/

private abbrev I1 : Set ℝ := Set.Icc (-1 : ℝ) 1

private abbrev O1 : Set ℝ := Set.Ioo (-1 : ℝ) 1

private abbrev L2O1 : Type := MeasureTheory.Lp ℂ 2 (volume.restrict O1)

private lemma neg_one_le_one : (-1 : ℝ) ≤ 1 := by norm_num

private lemma neg_one_ne_one : (-1 : ℝ) ≠ 1 := by norm_num

private lemma derivWithin_I1_eq_deriv_of_mem {u : ℝ → ℂ} {y : ℝ} (hy : y ∈ O1) :
    derivWithin u I1 y = deriv u y :=
  derivWithin_of_mem_nhds (Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Ioo_subset_Icc_self)

private lemma deriv_derivWithin_I1_eq_deriv2_of_mem {u : ℝ → ℂ} {y : ℝ} (hy : y ∈ O1) :
    deriv (derivWithin u I1) y = deriv (deriv u) y :=
  Filter.EventuallyEq.deriv_eq <|
    Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun _ ht ↦ derivWithin_I1_eq_deriv_of_mem ht

private lemma intervalIntegral_congr_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (h : ∀ y ∈ O1, f y = g y) :
    ∫ y in (-1 : ℝ)..1, f y = ∫ y in (-1 : ℝ)..1, g y := by
  rw [intervalIntegral.integral_of_le neg_one_le_one,
    intervalIntegral.integral_of_le neg_one_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

private lemma intervalIntegral_congr_ae_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (h : f =ᵐ[volume.restrict O1] g) :
    ∫ y in (-1 : ℝ)..1, f y = ∫ y in (-1 : ℝ)..1, g y := by
  rw [intervalIntegral.integral_of_le neg_one_le_one,
    intervalIntegral.integral_of_le neg_one_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae h

private lemma integrable_norm_sq_of_isInL2 {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    IntervalIntegrable (fun y ↦ ‖f y‖ ^ 2) volume (-1) 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one).2
    (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1 hf).2

private lemma intervalIntegrable_mul_of_isInL2 {f g : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval (-1) 1 f) (hg : TauCeti.IsInL2Interval (-1) 1 g) :
    IntervalIntegrable (fun y ↦ f y * g y) volume (-1) 1 := by
  simpa only [star_star] using
    TauCeti.intervalIntegrable_mul_star_of_isInL2Interval neg_one_le_one hf hg.star

private lemma eqOn_I1_of_continuousOn_ae_Ioo {f g : ℝ → ℂ}
    (hf : ContinuousOn f I1) (hg : ContinuousOn g I1) (hae : f =ᵐ[volume.restrict O1] g) :
    EqOn f g I1 := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hae
  exact Measure.eqOn_Icc_of_ae_eq volume neg_one_ne_one hae hf hg

private noncomputable def toL2O1 {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) : L2O1 :=
  (TauCeti.isInL2Interval_iff.1 hf).toLp f

private lemma toL2O1_coeFn {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    (toL2O1 hf : ℝ → ℂ) =ᵐ[volume.restrict O1] f :=
  (TauCeti.isInL2Interval_iff.1 hf).coeFn_toLp

private lemma toL2O1_inner {f g : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f)
    (hg : TauCeti.IsInL2Interval (-1) 1 g) :
    ⟪toL2O1 hf, toL2O1 hg⟫_ℂ = ∫ y in (-1 : ℝ)..1, star (f y) * g y := by
  rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le neg_one_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [toL2O1_coeFn hf, toL2O1_coeFn hg] with y hfy hgy
  rw [hfy, hgy, RCLike.inner_apply', Complex.star_def]

private lemma toL2O1_norm_sq {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    ‖toL2O1 hf‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) (toL2O1 hf), toL2O1_inner]
  have heq : (fun y ↦ star (f y) * f y) = fun y ↦ ((‖f y‖ ^ 2 : ℝ) : ℂ) := funext fun y ↦ by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [heq, intervalIntegral.integral_ofReal, RCLike.re_to_complex, Complex.ofReal_re]

private lemma norm_integral_mul_le_l2 {f g : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval (-1) 1 f) (hg : TauCeti.IsInL2Interval (-1) 1 g) :
    ‖∫ y in (-1 : ℝ)..1, f y * g y‖ ≤
      Real.sqrt (∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2) *
        Real.sqrt (∫ y in (-1 : ℝ)..1, ‖g y‖ ^ 2) := by
  have hinner : ∫ y in (-1 : ℝ)..1, f y * g y = ⟪toL2O1 hf.star, toL2O1 hg⟫_ℂ := by
    rw [toL2O1_inner]; exact intervalIntegral_congr_Ioo fun y _ ↦ by rw [star_star]
  have hnf : ∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2 = ‖toL2O1 hf.star‖ ^ 2 := by
    rw [toL2O1_norm_sq]; exact intervalIntegral_congr_Ioo fun y _ ↦ by rw [norm_star]
  rw [hinner, hnf, ← toL2O1_norm_sq hg, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  exact norm_inner_le_norm (toL2O1 hf.star) (toL2O1 hg)

private lemma deriv_star_ae_of_isInH1 {u : ℝ → ℂ} (hu : TauCeti.IsInH1Interval (-1) 1 u) :
    deriv (fun y ↦ star (u y)) =ᵐ[volume.restrict O1] fun y ↦ star (deriv u y) := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hu.ae_hasDerivAt neg_one_le_one] with y hu' hy
  have hI : y ∈ uIoc (-1 : ℝ) 1 := by rw [uIoc_of_le neg_one_le_one]; exact Ioo_subset_Ioc_self hy
  exact (by simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    Complex.star_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt y (hu' hI) :
    HasDerivAt (fun t ↦ star (u t)) (star (deriv u y)) y).deriv

private noncomputable def coshMode (ξ y : ℝ) : ℂ := ((Real.cosh (ξ * y) : ℝ) : ℂ)

private noncomputable def sinhMode (ξ y : ℝ) : ℂ := ((Real.sinh (ξ * y) : ℝ) : ℂ)

private lemma contDiff_coshMode (ξ : ℝ) : ContDiff ℝ ⊤ (coshMode ξ) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id))

private lemma contDiff_sinhMode (ξ : ℝ) : ContDiff ℝ ⊤ (sinhMode ξ) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id))

private lemma deriv_coshMode (ξ y : ℝ) :
    deriv (coshMode ξ) y = (ξ : ℂ) * sinhMode ξ y := by
  have hd : HasDerivAt (fun t ↦ Real.cosh (ξ * t)) (Real.sinh (ξ * y) * ξ) y :=
    (Real.hasDerivAt_cosh (ξ * y)).comp y (by simpa using (hasDerivAt_id y).const_mul ξ)
  have hdc : HasDerivAt (coshMode ξ) ((Real.sinh (ξ * y) * ξ : ℝ) : ℂ) y :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd
  simpa only [coshMode, sinhMode, Complex.ofReal_mul, mul_comm] using hdc.deriv

private lemma deriv_sinhMode (ξ y : ℝ) :
    deriv (sinhMode ξ) y = (ξ : ℂ) * coshMode ξ y := by
  have hd : HasDerivAt (fun t ↦ Real.sinh (ξ * t)) (Real.cosh (ξ * y) * ξ) y :=
    (Real.hasDerivAt_sinh (ξ * y)).comp y (by simpa using (hasDerivAt_id y).const_mul ξ)
  have hdc : HasDerivAt (sinhMode ξ) ((Real.cosh (ξ * y) * ξ : ℝ) : ℂ) y :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd
  simpa only [coshMode, sinhMode, Complex.ofReal_mul, mul_comm] using hdc.deriv

private lemma deriv2_coshMode (ξ y : ℝ) :
    deriv (deriv (coshMode ξ)) y = (ξ : ℂ) ^ 2 * coshMode ξ y := by
  rw [show deriv (coshMode ξ) = fun t ↦ (ξ : ℂ) * sinhMode ξ t from funext (deriv_coshMode ξ),
    deriv_const_mul _ ((contDiff_sinhMode ξ).differentiable (by simp) y), deriv_sinhMode]
  ring

private lemma deriv2_sinhMode (ξ y : ℝ) :
    deriv (deriv (sinhMode ξ)) y = (ξ : ℂ) ^ 2 * sinhMode ξ y := by
  rw [show deriv (sinhMode ξ) = fun t ↦ (ξ : ℂ) * coshMode ξ t from funext (deriv_sinhMode ξ),
    deriv_const_mul _ ((contDiff_coshMode ξ).differentiable (by simp) y), deriv_coshMode]
  ring

private lemma integral_cosh_mul_sinh (ξ : ℝ) :
    ∫ y in (-1 : ℝ)..1, Real.cosh (ξ * y) * Real.sinh (ξ * y) = 0 := by
  have hcomp := intervalIntegral.integral_comp_neg
    (fun y ↦ Real.cosh (ξ * y) * Real.sinh (ξ * y)) (a := -1) (b := 1)
  simp only [neg_neg, mul_neg, Real.cosh_neg, Real.sinh_neg] at hcomp
  rw [intervalIntegral.integral_neg] at hcomp
  linarith

private lemma integral_cosh_sq (ξ : ℝ) (hξ : ξ ≠ 0) :
    ∫ y in (-1 : ℝ)..1, Real.cosh (ξ * y) ^ 2 = (Real.sinh (2 * ξ) / ξ + 2) / 2 := by
  have hid : ∀ y : ℝ, Real.cosh (ξ * y) ^ 2 = (Real.cosh (2 * ξ * y) + 1) / 2 := fun y ↦ by
    have h2 := Real.cosh_two_mul (ξ * y)
    have h1 := Real.cosh_sq_sub_sinh_sq (ξ * y)
    rw [show 2 * (ξ * y) = 2 * ξ * y from by ring] at h2
    linarith
  simp_rw [hid, div_eq_mul_inv]
  have hi : IntervalIntegrable (fun y ↦ Real.cosh (2 * ξ * y)) volume (-1) 1 :=
    (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_add hi intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]
  have hderiv : ∀ y : ℝ, HasDerivAt (fun t ↦ Real.sinh (2 * ξ * t) * (2 * ξ)⁻¹)
      (Real.cosh (2 * ξ * y)) y := fun y ↦ by
    have h1 : HasDerivAt (fun t ↦ Real.sinh (2 * ξ * t)) (Real.cosh (2 * ξ * y) * (2 * ξ)) y :=
      (Real.hasDerivAt_sinh (2 * ξ * y)).comp y (by simpa using (hasDerivAt_id y).const_mul (2 * ξ))
    have h2ne : 2 * ξ ≠ 0 := mul_ne_zero two_ne_zero hξ
    simpa only [mul_assoc, mul_inv_cancel₀ h2ne, mul_one] using h1.mul_const (2 * ξ)⁻¹
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hderiv y) hi,
    mul_one, show 2 * ξ * -1 = -(2 * ξ) from by ring, Real.sinh_neg]
  field_simp
  ring

private lemma integral_sinh_sq (ξ : ℝ) (hξ : ξ ≠ 0) :
    ∫ y in (-1 : ℝ)..1, Real.sinh (ξ * y) ^ 2 = (Real.sinh (2 * ξ) / ξ - 2) / 2 := by
  have hid : ∀ y : ℝ, Real.sinh (ξ * y) ^ 2 = Real.cosh (ξ * y) ^ 2 - 1 := fun y ↦ by
    linarith [Real.cosh_sq_sub_sinh_sq (ξ * y)]
  simp_rw [hid]
  have hi : IntervalIntegrable (fun y ↦ Real.cosh (ξ * y) ^ 2) volume (-1) 1 :=
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
    integral_cosh_sq ξ hξ, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma integral_coshMode_mul_test (ξ : ℝ) (hξ : ξ ≠ 0) :
    ∫ y in (-1 : ℝ)..1, coshMode ξ y * (coshMode ξ y - ((Real.cosh ξ : ℝ) : ℂ)) =
      ((1 - Real.sinh (2 * ξ) / (2 * ξ) : ℝ) : ℂ) := by
  have hexp : (fun y ↦ coshMode ξ y * (coshMode ξ y - ((Real.cosh ξ : ℝ) : ℂ))) =
      fun y ↦ ((Real.cosh (ξ * y) ^ 2 - Real.cosh ξ * Real.cosh (ξ * y) : ℝ) : ℂ) :=
    funext fun y ↦ by
      simp only [coshMode, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]; ring
  have hi1 : IntervalIntegrable (fun y ↦ Real.cosh (ξ * y) ^ 2) volume (-1) 1 :=
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun y ↦ Real.cosh (ξ * y)) volume (-1) 1 :=
    (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hcosh_int : ∫ y in (-1 : ℝ)..1, Real.cosh (ξ * y) = 2 * Real.sinh ξ / ξ := by
    have hderiv : ∀ y : ℝ, HasDerivAt (fun t ↦ Real.sinh (ξ * t) * ξ⁻¹) (Real.cosh (ξ * y)) y :=
      fun y ↦ by
        have h1 : HasDerivAt (fun t ↦ Real.sinh (ξ * t)) (Real.cosh (ξ * y) * ξ) y :=
          (Real.hasDerivAt_sinh (ξ * y)).comp y (by simpa using (hasDerivAt_id y).const_mul ξ)
        simpa only [mul_assoc, mul_inv_cancel₀ hξ, mul_one] using h1.mul_const ξ⁻¹
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hderiv y) hi2,
      mul_one, show ξ * -1 = -ξ from by ring, Real.sinh_neg]
    ring
  rw [hexp, intervalIntegral.integral_ofReal, intervalIntegral.integral_sub hi1 (hi2.const_mul _),
    intervalIntegral.integral_const_mul, integral_cosh_sq ξ hξ, hcosh_int]
  congr 1
  have hs2 : Real.sinh (2 * ξ) = 2 * Real.sinh ξ * Real.cosh ξ := Real.sinh_two_mul ξ
  field_simp
  linarith

private lemma real_sinh_ge_cubic {x : ℝ} (hx : 0 ≤ x) : x + x ^ 3 / 6 ≤ Real.sinh x := by
  have h0 : ∀ s : ℝ, 0 ≤ s → s ≤ Real.sinh s := fun s hs ↦ by
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Real.continuous_sinh.sub continuous_id).continuousOn
      (fun r _ ↦
        ((Real.hasDerivAt_sinh r).differentiableAt.sub differentiableAt_id).differentiableWithinAt)
      (fun r _ ↦ by
        have hd : HasDerivAt (fun u : ℝ ↦ Real.sinh u - u) (Real.cosh r - 1) r :=
          (Real.hasDerivAt_sinh r).sub (hasDerivAt_id r)
        rw [show (Real.sinh - id : ℝ → ℝ) = fun u ↦ Real.sinh u - u from rfl, hd.deriv]
        exact sub_nonneg.2 (Real.one_le_cosh r))
    simpa using hm (by simp) (by simp [hs]) hs
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 + t ^ 2 / 2 ≤ Real.cosh t := fun t ht ↦ by
    have hdiff : Differentiable ℝ (fun r : ℝ ↦ Real.cosh r - (1 + r ^ 2 / 2)) :=
      Real.differentiable_cosh.sub
        ((differentiable_const _).add ((differentiable_pow 2).div_const 2))
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      (fun r _ ↦ hdiff.differentiableAt.differentiableWithinAt) (fun r hr ↦ by
        have hd : HasDerivAt (fun u : ℝ ↦ Real.cosh u - (1 + u ^ 2 / 2)) (Real.sinh r - r) r := by
          have hp : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2 / 2) r r := by
            have := (hasDerivAt_const r 1).add ((hasDerivAt_pow 2 r).div_const 2)
            convert this using 1; ring
          exact (Real.hasDerivAt_cosh r).sub hp
        rw [hd.deriv]
        exact sub_nonneg.2 (h0 r (by rw [interior_Ici] at hr; exact hr.le)))
    simpa using hm (by simp) (by simp [ht]) ht
  have hdiff2 : Differentiable ℝ (fun r : ℝ ↦ Real.sinh r - (r + r ^ 3 / 6)) :=
    Real.differentiable_sinh.sub (differentiable_id.add ((differentiable_pow 3).div_const 6))
  have hm2 := monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff2.continuous.continuousOn
    (fun r _ ↦ hdiff2.differentiableAt.differentiableWithinAt) (fun r hr ↦ by
      have hd : HasDerivAt (fun u : ℝ ↦ Real.sinh u - (u + u ^ 3 / 6))
          (Real.cosh r - (1 + r ^ 2 / 2)) r := by
        have h3 : HasDerivAt (fun u : ℝ ↦ u + u ^ 3 / 6) (1 + ↑3 * r ^ (3 - 1) / 6) r :=
          (hasDerivAt_id r).add ((hasDerivAt_pow 3 r).div_const 6)
        have heq_d : 1 + ↑3 * r ^ (3 - 1) / 6 = 1 + r ^ 2 / 2 := by ring
        rw [heq_d] at h3
        exact (Real.hasDerivAt_sinh r).sub h3
      change 0 ≤ deriv (fun u : ℝ ↦ Real.sinh u - (u + u ^ 3 / 6)) r
      rw [hd.deriv]
      exact sub_nonneg.2 (h1 r (by rw [interior_Ici] at hr; exact hr.le)))
  simpa using hm2 (by simp) (by simp [hx]) hx

private lemma real_cosh_sub_le_two_sq {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |Real.cosh x - Real.cosh y| ≤ 2 * (|x - y| * max |x| |y|) := by
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hcosh1 : Real.cosh 1 ≤ 2 := by
    rw [Real.cosh_eq]
    have hinv : Real.exp (-1) ≤ 1 := by
      rw [Real.exp_neg]; exact inv_le_one_of_one_le₀ (Real.one_le_exp (by norm_num))
    linarith
  have hsinh_bound : ∀ t : ℝ, |t| ≤ 1 → |Real.sinh t| ≤ 2 * |t| := by
    intro t ht
    have hpos : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → Real.sinh s ≤ 2 * s := fun s hs0 hs1 ↦ by
      have hdiff : Differentiable ℝ (fun u : ℝ ↦ 2 * u - Real.sinh u) :=
        (differentiable_const 2 |>.mul differentiable_id).sub Real.differentiable_sinh
      have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 s) hdiff.continuous.continuousOn
        (fun r _ ↦ hdiff.differentiableAt.differentiableWithinAt) fun r hr ↦ by
          have hr' : r ∈ Set.Ioo 0 s := by rwa [interior_Icc] at hr
          have hd : HasDerivAt (fun u : ℝ ↦ 2 * u - Real.sinh u) (2 - Real.cosh r) r := by
            have h2 : HasDerivAt (fun u : ℝ ↦ 2 * u - Real.sinh u) (2 * 1 - Real.cosh r) r :=
              ((hasDerivAt_id r).const_mul 2).sub (Real.hasDerivAt_sinh r)
            rwa [mul_one] at h2
          change 0 ≤ deriv (fun u : ℝ ↦ 2 * u - Real.sinh u) r
          rw [hd.deriv, sub_nonneg]
          have hr1 : |r| ≤ 1 := by rw [abs_of_nonneg hr'.1.le]; exact hr'.2.le.trans hs1
          rw [← Real.cosh_abs]
          exact (Real.cosh_le_cosh.2 (by rw [abs_one, abs_abs]; exact hr1)).trans hcosh1
      simpa using hm ⟨le_rfl, hs0⟩ ⟨hs0, le_rfl⟩ hs0
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg (Real.sinh_nonneg_iff.2 ht0), abs_of_nonneg ht0]
      exact hpos t ht0 (abs_le.1 ht).2
    · rw [abs_of_nonpos (Real.sinh_nonpos_iff.2 ht0), abs_of_nonpos ht0, ← Real.sinh_neg]
      exact hpos (-t) (neg_nonneg.2 ht0) (abs_le.1 (by rwa [abs_neg])).2
  have hmvt : ‖Real.cosh x - Real.cosh y‖ ≤ (2 * max |x| |y|) * ‖x - y‖ := by
    refine (convex_Icc (-(max |x| |y|)) (max |x| |y|)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ (Real.hasDerivAt_cosh t).differentiableAt) ?_
      ⟨by linarith [neg_le_abs y, le_max_right |x| |y|],
        (le_abs_self y).trans (le_max_right |x| |y|)⟩
      ⟨by linarith [neg_le_abs x, le_max_left |x| |y|],
        (le_abs_self x).trans (le_max_left |x| |y|)⟩
    intro t ht
    rw [Real.deriv_cosh, Real.norm_eq_abs]
    have htm : |t| ≤ max |x| |y| := abs_le.2 ht
    exact (hsinh_bound t (htm.trans (max_le hx hy))).trans (by gcongr)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  linarith

private lemma ibp2_h2_h2 {u w : ℝ → ℂ} (hu : IsInH2Interval u) (hw : IsInH2Interval w)
    (hu0 : u (-1) = 0) (hu1 : u 1 = 0) (hw0 : w (-1) = 0) (hw1 : w 1 = 0) :
    ∫ y in (-1 : ℝ)..1, deriv (deriv u) y * w y = ∫ y in (-1 : ℝ)..1, u y * deriv (deriv w) y := by
  have h1 := integral_deriv2_mul_of_h1Zero hu (TauCeti.isInH1ZeroInterval_iff.2 ⟨hw.1, hw0, hw1⟩)
  have h2 := integral_deriv2_mul_of_h1Zero hw (TauCeti.isInH1ZeroInterval_iff.2 ⟨hu.1, hu0, hu1⟩)
  have hc1 : ∫ y in (-1 : ℝ)..1, deriv w y * deriv u y =
      ∫ y in (-1 : ℝ)..1, deriv u y * deriv w y :=
    intervalIntegral_congr_Ioo fun _ _ ↦ mul_comm _ _
  have hc2 : ∫ y in (-1 : ℝ)..1, deriv (deriv w) y * u y =
      ∫ y in (-1 : ℝ)..1, u y * deriv (deriv w) y :=
    intervalIntegral_congr_Ioo fun _ _ ↦ mul_comm _ _
  rw [hc1, hc2] at h2; linear_combination h1 - h2

private lemma mode_ibp_vanish {ξ : ℝ} {u m : ℝ → ℂ} (hu : IsInH2ZeroInterval u)
    (hm_cd : ContDiff ℝ 2 m) (hm_d2 : ∀ y, deriv (deriv m) y = (ξ : ℂ) ^ 2 * m y) :
    ∫ y in (-1 : ℝ)..1, (-deriv (deriv u) y + (ξ : ℂ) ^ 2 * u y) * m y = 0 := by
  have hm_h2 : IsInH2Interval m := isInH2Interval_of_contDiff hm_cd
  have hibp1 : ∫ y in (-1 : ℝ)..1, deriv (deriv u) y * m y =
      -∫ y in (-1 : ℝ)..1, deriv u y * deriv m y := by
    have h := TauCeti.integral_deriv_mul_star_add_mul_deriv_star neg_one_le_one
      hu.isInH2Interval.2 hm_h2.1.star
    rw [hu.isInH1ZeroInterval_derivWithin.right_eq_zero,
      hu.isInH1ZeroInterval_derivWithin.left_eq_zero, zero_mul, zero_mul, sub_self] at h
    have hL : ∫ y in (-1 : ℝ)..1, deriv (derivWithin u I1) y * star (star (m y)) =
        ∫ y in (-1 : ℝ)..1, deriv (deriv u) y * m y :=
      intervalIntegral_congr_Ioo fun y hy ↦ by
        rw [deriv_derivWithin_I1_eq_deriv2_of_mem hy, star_star]
    have hR : ∫ y in (-1 : ℝ)..1, derivWithin u I1 y * star (deriv (fun t ↦ star (m t)) y) =
        ∫ y in (-1 : ℝ)..1, deriv u y * deriv m y := by
      refine intervalIntegral_congr_ae_Ioo ?_
      filter_upwards [deriv_star_ae_of_isInH1 hm_h2.1,
        (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun y (hy : y ∈ O1) ↦ hy)]
        with y hy1 hyO
      rw [derivWithin_I1_eq_deriv_of_mem hyO, hy1, star_star]
    rw [hL, hR] at h; linear_combination h
  have hibp2 : ∫ y in (-1 : ℝ)..1, deriv u y * deriv m y =
      -∫ y in (-1 : ℝ)..1, u y * deriv (deriv m) y := by
    have h := integral_deriv2_mul_of_h1Zero hm_h2 hu.isInH1ZeroInterval
    have hc1 : ∫ y in (-1 : ℝ)..1, deriv (deriv m) y * u y =
        ∫ y in (-1 : ℝ)..1, u y * deriv (deriv m) y :=
      intervalIntegral_congr_Ioo fun _ _ ↦ mul_comm _ _
    have hc2 : ∫ y in (-1 : ℝ)..1, deriv m y * deriv u y =
        ∫ y in (-1 : ℝ)..1, deriv u y * deriv m y :=
      intervalIntegral_congr_Ioo fun _ _ ↦ mul_comm _ _
    rw [hc1, hc2] at h; linear_combination h
  have hi1 : IntervalIntegrable (fun y ↦ -(deriv (deriv u) y * m y)) volume (-1) 1 :=
    (intervalIntegrable_mul_of_isInL2 hu.isInH2Interval.isInL2Interval_deriv2
      hm_h2.1.isInL2Interval).neg
  have hi2 : IntervalIntegrable (fun y ↦ (ξ : ℂ) ^ 2 * u y * m y) volume (-1) 1 := by
    simpa only [mul_assoc] using (intervalIntegrable_mul_of_isInL2
      hu.isInH2Interval.1.isInL2Interval hm_h2.1.isInL2Interval).const_mul ((ξ : ℂ) ^ 2)
  rw [show (fun y ↦ (-deriv (deriv u) y + (ξ : ℂ) ^ 2 * u y) * m y) =
      fun y ↦ -(deriv (deriv u) y * m y) + (ξ : ℂ) ^ 2 * u y * m y from funext fun _ ↦ by ring,
    intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_neg, hibp1, hibp2,
    show ∫ y in (-1 : ℝ)..1, u y * deriv (deriv m) y =
      ∫ y in (-1 : ℝ)..1, (ξ : ℂ) ^ 2 * u y * m y from
      intervalIntegral_congr_Ioo fun y _ ↦ by rw [hm_d2 y]; ring]
  ring

private lemma integral_norm_lincomb_real (a b : ℂ) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (horth : ∫ y in (-1 : ℝ)..1, f y * g y = 0) :
    ∫ y in (-1 : ℝ)..1, ‖a * (f y : ℂ) + b * (g y : ℂ)‖ ^ 2 =
      ‖a‖ ^ 2 * (∫ y in (-1 : ℝ)..1, f y ^ 2) + ‖b‖ ^ 2 * ∫ y in (-1 : ℝ)..1, g y ^ 2 := by
  have hpt : ∀ y, ‖a * (f y : ℂ) + b * (g y : ℂ)‖ ^ 2 =
      ‖a‖ ^ 2 * f y ^ 2 + ‖b‖ ^ 2 * g y ^ 2 + 2 * (a * star b).re * (f y * g y) := fun y ↦ by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.inner_apply']
    have heq_mul : (starRingEnd ℂ (a * ↑(f y) + b * ↑(g y))) * (a * ↑(f y) + b * ↑(g y)) =
        (a * ↑(f y) + b * ↑(g y)) * (star a * ↑(f y) + star b * ↑(g y)) := by
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.star_def]; ring
    have ha : a * star a = (‖a‖ : ℂ) ^ 2 := by rw [Complex.star_def, Complex.mul_conj']
    have hb : b * star b = (‖b‖ : ℂ) ^ 2 := by rw [Complex.star_def, Complex.mul_conj']
    have hc : (a * ↑(f y) + b * ↑(g y)) * (star a * ↑(f y) + star b * ↑(g y)) =
        ((‖a‖ ^ 2 * f y ^ 2 + ‖b‖ ^ 2 * g y ^ 2 : ℝ) : ℂ) +
          (a * star b + b * star a) * ↑(f y * g y) := by
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
      linear_combination (f y : ℂ) ^ 2 * ha + (g y : ℂ) ^ 2 * hb
    have hs : star (a * star b) = b * star a := by rw [star_mul', star_star, mul_comm]
    rw [RCLike.re_to_complex, heq_mul, hc, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.add_re, ← hs, Complex.star_def, Complex.conj_re]; ring
  simp_rw [hpt]
  have i1 : IntervalIntegrable (fun y ↦ ‖a‖ ^ 2 * f y ^ 2) volume (-1) 1 :=
    ((hf.pow 2).intervalIntegrable (-1) 1).const_mul _
  have i2 : IntervalIntegrable (fun y ↦ ‖b‖ ^ 2 * g y ^ 2) volume (-1) 1 :=
    ((hg.pow 2).intervalIntegrable (-1) 1).const_mul _
  have i3 : IntervalIntegrable (fun y ↦ 2 * (a * star b).re * (f y * g y)) volume (-1) 1 :=
    ((hf.mul hg).intervalIntegrable (-1) 1).const_mul _
  rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, horth, mul_zero, add_zero]

private lemma norm_add_sq_le_two (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h := norm_add_le a b
  nlinarith [norm_nonneg (a + b), sq_nonneg (‖a‖ - ‖b‖)]

private lemma norm_add3_sq_le_three (a b c : ℂ) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h1 := norm_add_le (a + b) c
  have h2 := norm_add_le a b
  have hsum : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := h1.trans (add_le_add_left h2 _)
  nlinarith [norm_nonneg (a + b + c), sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖),
    sq_nonneg (‖b‖ - ‖c‖)]

private lemma integral_norm_sub_le_two {f g : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f)
    (hg : TauCeti.IsInL2Interval (-1) 1 g) :
    ∫ y in (-1 : ℝ)..1, ‖f y - g y‖ ^ 2 ≤
      2 * ((∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2) + ∫ y in (-1 : ℝ)..1, ‖g y‖ ^ 2) := by
  have hif := integrable_norm_sq_of_isInL2 hf
  have hig := integrable_norm_sq_of_isInL2 hg
  have hle := intervalIntegral.integral_mono_on neg_one_le_one
    (integrable_norm_sq_of_isInL2 (hf.sub hg)) ((hif.add hig).const_mul 2) fun y _ ↦ by
      change ‖f y - g y‖ ^ 2 ≤ 2 * (‖f y‖ ^ 2 + ‖g y‖ ^ 2)
      simpa only [sub_eq_add_neg, norm_neg] using norm_add_sq_le_two (f y) (-g y)
  rwa [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hif hig] at hle

private lemma integral_norm_add3_le_three {f g k : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f)
    (hg : TauCeti.IsInL2Interval (-1) 1 g) (hk : TauCeti.IsInL2Interval (-1) 1 k) :
    ∫ y in (-1 : ℝ)..1, ‖f y + g y + k y‖ ^ 2 ≤
      3 * ((∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2) + (∫ y in (-1 : ℝ)..1, ‖g y‖ ^ 2) +
        ∫ y in (-1 : ℝ)..1, ‖k y‖ ^ 2) := by
  have hif := integrable_norm_sq_of_isInL2 hf
  have hig := integrable_norm_sq_of_isInL2 hg
  have hik := integrable_norm_sq_of_isInL2 hk
  have hle := intervalIntegral.integral_mono_on neg_one_le_one
    (integrable_norm_sq_of_isInL2 ((hf.add hg).add hk))
    (((hif.add hig).add hik).const_mul 3) fun y _ ↦ by
      change ‖f y + g y + k y‖ ^ 2 ≤ 3 * (‖f y‖ ^ 2 + ‖g y‖ ^ 2 + ‖k y‖ ^ 2)
      exact norm_add3_sq_le_three (f y) (g y) (k y)
  rwa [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hif.add hig) hik,
    intervalIntegral.integral_add hif hig] at hle

private lemma small_freq_cosh_sq_le_eight {ξ : ℝ} (hξ_lt : |ξ| < 1) :
    ∫ y in (-1 : ℝ)..1, Real.cosh (ξ * y) ^ 2 ≤ 8 := by
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hcosh1 : Real.cosh 1 ≤ 2 := by
    rw [Real.cosh_eq]
    have hinv : Real.exp (-1) ≤ 1 := by
      rw [Real.exp_neg]; exact inv_le_one_of_one_le₀ (Real.one_le_exp (by norm_num))
    linarith
  have hcc : Continuous (fun y ↦ Real.cosh (ξ * y)) :=
    Real.continuous_cosh.comp (continuous_const.mul continuous_id)
  have hpt_c : ∀ y ∈ I1, Real.cosh (ξ * y) ^ 2 ≤ (4 : ℝ) := fun y hy ↦ by
    have hxy : |ξ * y| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg ξ) (abs_le.2 hy)).trans hξ_lt.le
    have hc : Real.cosh (ξ * y) ≤ 2 := by
      rw [← Real.cosh_abs]
      exact (Real.cosh_le_cosh.2 (by rw [abs_one, abs_abs]; exact hxy)).trans hcosh1
    nlinarith [Real.one_le_cosh (ξ * y)]
  have hle := intervalIntegral.integral_mono_on neg_one_le_one
    ((hcc.pow 2).intervalIntegrable (-1) 1)
    (intervalIntegrable_const (μ := volume) (c := (4 : ℝ)) (a := -1) (b := 1)) hpt_c
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  exact hle.trans (by norm_num)

private lemma small_freq_alpha_bound {ξ : ℝ} (hξ : ξ ≠ 0) (hξ_lt : |ξ| < 1)
    {F₁ h v₁ q p₁ : ℝ → ℂ} {α β : ℂ}
    (hF₁ : TauCeti.IsInL2Interval (-1) 1 F₁)
    (hh_l2 : TauCeti.IsInL2Interval (-1) 1 h)
    (hv₁ : IsInH2Interval v₁) (hv₁0 : v₁ (-1) = 0) (hv₁1 : v₁ 1 = 0)
    (hv₁_int : ∫ y in (-1 : ℝ)..1, v₁ y = 0)
    (hp₁_l2 : TauCeti.IsInL2Interval (-1) 1 p₁)
    (heq1 : ∀ᵐ y ∂(volume.restrict O1),
      -deriv (deriv v₁) y + (ξ : ℂ) ^ 2 * v₁ y + Complex.I * (ξ : ℂ) * q y = F₁ y)
    (hr_eq : EqOn (fun y ↦ q y - h y - p₁ y)
      (fun y ↦ α * coshMode ξ y + β * sinhMode ξ y) I1) :
    ‖α‖ ^ 2 * ξ ^ 2 * (∫ y in (-1 : ℝ)..1, Real.cosh (ξ * y) ^ 2) ≤
      1944 * ((∫ y in (-1 : ℝ)..1, ‖F₁ y‖ ^ 2) + ξ ^ 2 * (∫ y in (-1 : ℝ)..1, ‖p₁ y‖ ^ 2) +
        ξ ^ 2 * ∫ y in (-1 : ℝ)..1, ‖h y‖ ^ 2) := by
  let cξ : ℂ := ((Real.cosh ξ : ℝ) : ℂ)
  let w : ℝ → ℂ := fun y ↦ coshMode ξ y - cξ
  have hw_cd : ContDiff ℝ 2 w := ((contDiff_coshMode ξ).sub contDiff_const).of_le le_top
  have hw_h2 : IsInH2Interval w := isInH2Interval_of_contDiff hw_cd
  have hcc : Continuous (fun y ↦ Real.cosh (ξ * y)) :=
    Real.continuous_cosh.comp (continuous_const.mul continuous_id)
  have hcs_cont : Continuous (fun y ↦ Real.sinh (ξ * y)) :=
    Real.continuous_sinh.comp (continuous_const.mul continuous_id)
  have hv₁_w : ∫ y in (-1 : ℝ)..1, (-deriv (deriv v₁) y + (ξ : ℂ) ^ 2 * v₁ y) * w y = 0 := by
    have hibp := ibp2_h2_h2 hv₁ hw_h2 hv₁0 hv₁1 (by simp [w, cξ, coshMode])
      (by simp [w, cξ, coshMode])
    have hdw2 : ∀ y, deriv (deriv w) y = (ξ : ℂ) ^ 2 * coshMode ξ y := fun y ↦ by
      rw [show deriv w = deriv (coshMode ξ) from funext fun _ ↦ deriv_sub_const (c := cξ),
        deriv2_coshMode]
    have hi1 : IntervalIntegrable (fun y ↦ -(deriv (deriv v₁) y * w y)) volume (-1) 1 :=
      (intervalIntegrable_mul_of_isInL2 hv₁.isInL2Interval_deriv2 hw_h2.1.isInL2Interval).neg
    have hi2 : IntervalIntegrable (fun y ↦ (ξ : ℂ) ^ 2 * v₁ y * w y) volume (-1) 1 := by
      simpa only [mul_assoc] using (intervalIntegrable_mul_of_isInL2
        hv₁.1.isInL2Interval hw_h2.1.isInL2Interval).const_mul ((ξ : ℂ) ^ 2)
    rw [show (fun y ↦ (-deriv (deriv v₁) y + (ξ : ℂ) ^ 2 * v₁ y) * w y) =
        fun y ↦ -(deriv (deriv v₁) y * w y) + (ξ : ℂ) ^ 2 * v₁ y * w y from
        funext fun _ ↦ by ring,
      intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_neg, hibp]
    have hi_vdw : IntervalIntegrable (fun y ↦ -(v₁ y * deriv (deriv w) y)) volume (-1) 1 :=
      (intervalIntegrable_mul_of_isInL2 hv₁.1.isInL2Interval hw_h2.isInL2Interval_deriv2).neg
    have hrem : -(∫ y in (-1 : ℝ)..1, v₁ y * deriv (deriv w) y) +
        (∫ y in (-1 : ℝ)..1, (ξ : ℂ) ^ 2 * v₁ y * w y) =
        -((ξ : ℂ) ^ 2 * cξ * ∫ y in (-1 : ℝ)..1, v₁ y) := by
      rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_add hi_vdw hi2,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      exact intervalIntegral_congr_Ioo fun y _ ↦ by rw [hdw2 y]; simp only [w]; ring
    linear_combination hrem - (ξ : ℂ) ^ 2 * cξ * hv₁_int
  have hsinh_w : ∫ y in (-1 : ℝ)..1, sinhMode ξ y * w y = 0 := by
    have hexp : (fun y ↦ sinhMode ξ y * w y) = fun y ↦
        ((Real.cosh (ξ * y) * Real.sinh (ξ * y) - Real.cosh ξ * Real.sinh (ξ * y) : ℝ) : ℂ) :=
      funext fun y ↦ by
        simp only [w, cξ, coshMode, sinhMode, Complex.ofReal_sub, Complex.ofReal_mul]; ring
    have hs_odd : ∫ y in (-1 : ℝ)..1, Real.sinh (ξ * y) = 0 := by
      have hc := intervalIntegral.integral_comp_neg (fun y ↦ Real.sinh (ξ * y)) (a := -1) (b := 1)
      simp only [neg_neg, mul_neg, Real.sinh_neg, intervalIntegral.integral_neg] at hc; linarith
    have hi_cs1 :
        IntervalIntegrable (fun y ↦ Real.cosh (ξ * y) * Real.sinh (ξ * y)) volume (-1) 1 :=
      (hcc.mul hcs_cont).intervalIntegrable (-1) 1
    have hi_cs2 : IntervalIntegrable (fun y ↦ Real.cosh ξ * Real.sinh (ξ * y)) volume (-1) 1 :=
      (hcs_cont.intervalIntegrable (-1) 1).const_mul _
    rw [hexp, intervalIntegral.integral_ofReal, intervalIntegral.integral_sub hi_cs1 hi_cs2,
      integral_cosh_mul_sinh, intervalIntegral.integral_const_mul, hs_odd,
      mul_zero, sub_self, Complex.ofReal_zero]
  let G₁ : ℝ → ℂ := fun y ↦ F₁ y + (-(Complex.I * (ξ : ℂ) * p₁ y)) +
    (-(Complex.I * (ξ : ℂ) * h y))
  have hG₁_l2 : TauCeti.IsInL2Interval (-1) 1 G₁ :=
    (hF₁.add (hp₁_l2.const_smul _).neg).add (hh_l2.const_smul _).neg
  have hα_id : Complex.I * (ξ : ℂ) * α * ((1 - Real.sinh (2 * ξ) / (2 * ξ) : ℝ) : ℂ) =
      ∫ y in (-1 : ℝ)..1, G₁ y * w y := by
    have hae : (fun y ↦ G₁ y * w y) =ᵐ[volume.restrict O1] fun y ↦
        (-deriv (deriv v₁) y + (ξ : ℂ) ^ 2 * v₁ y) * w y +
        Complex.I * (ξ : ℂ) * α * (coshMode ξ y * w y) +
        Complex.I * (ξ : ℂ) * β * (sinhMode ξ y * w y) := by
      filter_upwards [heq1, (ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall fun y (hy : y ∈ O1) ↦ hy)] with y hy1 hyO
      have hqy : q y = p₁ y + (α * coshMode ξ y + β * sinhMode ξ y) + h y := by
        linear_combination hr_eq (Ioo_subset_Icc_self hyO)
      simp only [G₁]; rw [← hy1, hqy]; ring
    have hi_v1w : IntervalIntegrable
        (fun y ↦ (-deriv (deriv v₁) y + (ξ : ℂ) ^ 2 * v₁ y) * w y) volume (-1) 1 :=
      intervalIntegrable_mul_of_isInL2
        (hv₁.isInL2Interval_deriv2.neg.add (hv₁.1.isInL2Interval.const_smul ((ξ : ℂ) ^ 2)))
        hw_h2.1.isInL2Interval
    have hi_cw := (intervalIntegrable_mul_of_isInL2
      (isInH2Interval_of_contDiff ((contDiff_coshMode ξ).of_le le_top)).1.isInL2Interval
      hw_h2.1.isInL2Interval).const_mul (Complex.I * (ξ : ℂ) * α)
    have hi_sw := (intervalIntegrable_mul_of_isInL2
      (isInH2Interval_of_contDiff ((contDiff_sinhMode ξ).of_le le_top)).1.isInL2Interval
      hw_h2.1.isInL2Interval).const_mul (Complex.I * (ξ : ℂ) * β)
    rw [intervalIntegral_congr_ae_Ioo hae, intervalIntegral.integral_add (hi_v1w.add hi_cw) hi_sw,
      intervalIntegral.integral_add hi_v1w hi_cw, hv₁_w, zero_add,
      intervalIntegral.integral_const_mul, integral_coshMode_mul_test ξ hξ,
      intervalIntegral.integral_const_mul, hsinh_w, mul_zero, add_zero]
  have hden_ge : (2 / 3 : ℝ) * ξ ^ 2 ≤ ‖((1 - Real.sinh (2 * ξ) / (2 * ξ) : ℝ) : ℂ)‖ := by
    have hcub := real_sinh_ge_cubic (show (0 : ℝ) ≤ 2 * |ξ| from by positivity)
    have hratio : Real.sinh (2 * ξ) / (2 * ξ) = Real.sinh (2 * |ξ|) / (2 * |ξ|) := by
      rcases le_or_gt 0 ξ with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_neg h0, show 2 * -ξ = -(2 * ξ) from by ring, Real.sinh_neg]; ring
    have h1 : 1 + (2 / 3 : ℝ) * ξ ^ 2 ≤ Real.sinh (2 * |ξ|) / (2 * |ξ|) := by
      rw [le_div_iff₀ (mul_pos two_pos (abs_pos.2 hξ))]; nlinarith [hcub, sq_abs ξ]
    have hnonpos : 1 - Real.sinh (2 * |ξ|) / (2 * |ξ|) ≤ 0 :=
      sub_nonpos.2 ((le_add_of_nonneg_right (by positivity)).trans h1)
    rw [hratio, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hnonpos]; linarith
  have hw_pt : ∀ y ∈ I1, ‖w y‖ ^ 2 ≤ 16 * ξ ^ 4 := fun y hy ↦ by
    have hyabs : |y| ≤ 1 := abs_le.2 hy
    have hxy : |ξ * y| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg ξ) hyabs).trans hξ_lt.le
    have hcs := real_cosh_sub_le_two_sq hxy hξ_lt.le
    have hmax : max |ξ * y| |ξ| ≤ |ξ| :=
      max_le (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg ξ) hyabs) le_rfl
    have hdiff : |ξ * y - ξ| ≤ 2 * |ξ| := by
      have h1 : |ξ * y - ξ| = |ξ| * |y - 1| := by rw [← abs_mul]; congr 1; ring
      have h2 : |y - 1| ≤ 2 := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [h1, mul_comm (2 : ℝ)]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg ξ)
    have hle4 : ‖w y‖ ≤ 4 * ξ ^ 2 := by
      have hnw : ‖w y‖ = |Real.cosh (ξ * y) - Real.cosh ξ| := by
        simp only [w, cξ, coshMode, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hprod := mul_le_mul hdiff hmax (le_max_of_le_right (abs_nonneg ξ)) (by positivity)
      have hprod' : 2 * (|ξ * y - ξ| * max |ξ * y| |ξ|) ≤ 4 * ξ ^ 2 := by
        rw [← sq_abs ξ]; linear_combination 2 * hprod
      exact hnw.le.trans (hcs.trans hprod')
    exact (pow_le_pow_left₀ (norm_nonneg (w y)) hle4 2).trans_eq (by ring)
  have hw_norm_sq : ∫ y in (-1 : ℝ)..1, ‖w y‖ ^ 2 ≤ 32 * ξ ^ 4 := by
    have hle := intervalIntegral.integral_mono_on neg_one_le_one
      (integrable_norm_sq_of_isInL2 hw_h2.1.isInL2Interval)
      (intervalIntegrable_const (μ := volume) (c := 16 * ξ ^ 4) (a := -1) (b := 1)) hw_pt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
  have hcs := norm_integral_mul_le_l2 hG₁_l2 hw_h2.1.isInL2Interval
  rw [← hα_id, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs] at hcs
  have hG1_nn : 0 ≤ ∫ y in (-1 : ℝ)..1, ‖G₁ y‖ ^ 2 :=
    intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _
  have hsqrt_w : Real.sqrt (∫ y in (-1 : ℝ)..1, ‖w y‖ ^ 2) ≤ 6 * ξ ^ 2 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 6 * ξ ^ 2)]
    exact Real.sqrt_le_sqrt (hw_norm_sq.trans (by
      have hnn : 0 ≤ ξ ^ 4 := by positivity
      linear_combination 4 * hnn))
  have hα_sqrt : |ξ| * ‖α‖ ≤ 9 * Real.sqrt (∫ y in (-1 : ℝ)..1, ‖G₁ y‖ ^ 2) := by
    have hlhs_ge := mul_le_mul_of_nonneg_left hden_ge (mul_nonneg (abs_nonneg ξ) (norm_nonneg α))
    have hrhs_le := mul_le_mul_of_nonneg_left hsqrt_w
      (Real.sqrt_nonneg (∫ y in (-1 : ℝ)..1, ‖G₁ y‖ ^ 2))
    have hchain : (|ξ| * ‖α‖ * (2 / 3)) * ξ ^ 2 ≤
        (9 * Real.sqrt (∫ y in (-1 : ℝ)..1, ‖G₁ y‖ ^ 2) * (2 / 3)) * ξ ^ 2 := by
      have hmid : |ξ| * ‖α‖ * ((2 / 3) * ξ ^ 2) ≤
          Real.sqrt (∫ y in (-1 : ℝ)..1, ‖G₁ y‖ ^ 2) * (6 * ξ ^ 2) :=
        hlhs_ge.trans (hcs.trans hrhs_le)
      linear_combination hmid
    have hcancel := le_of_mul_le_mul_right hchain (sq_pos_of_ne_zero hξ)
    linear_combination (3 / 2) * hcancel
  have hα_sq : ‖α‖ ^ 2 * ξ ^ 2 ≤ 81 * ∫ y in (-1 : ℝ)..1, ‖G₁ y‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg (abs_nonneg ξ) (norm_nonneg α)) hα_sqrt 2
    rw [mul_pow, sq_abs, mul_pow, Real.sq_sqrt hG1_nn] at hsq; linear_combination hsq
  have hG₁_bound : ∫ y in (-1 : ℝ)..1, ‖G₁ y‖ ^ 2 ≤
      3 * ((∫ y in (-1 : ℝ)..1, ‖F₁ y‖ ^ 2) + ξ ^ 2 * (∫ y in (-1 : ℝ)..1, ‖p₁ y‖ ^ 2) +
        ξ ^ 2 * ∫ y in (-1 : ℝ)..1, ‖h y‖ ^ 2) := by
    have hb := integral_norm_add3_le_three hF₁
      (hp₁_l2.const_smul (Complex.I * (ξ : ℂ))).neg (hh_l2.const_smul (Complex.I * (ξ : ℂ))).neg
    have hn1 : ∫ y in (-1 : ℝ)..1, ‖(-((Complex.I * (ξ : ℂ)) • p₁)) y‖ ^ 2 =
        ξ ^ 2 * ∫ y in (-1 : ℝ)..1, ‖p₁ y‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral_congr_Ioo fun y _ ↦ by
        simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, norm_neg, norm_mul,
          Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hn2 : ∫ y in (-1 : ℝ)..1, ‖(-((Complex.I * (ξ : ℂ)) • h)) y‖ ^ 2 =
        ξ ^ 2 * ∫ y in (-1 : ℝ)..1, ‖h y‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral_congr_Ioo fun y _ ↦ by
        simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, norm_neg, norm_mul,
          Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    exact hb.trans_eq (by rw [hn1, hn2])
  have hm1 := mul_le_mul_of_nonneg_left (small_freq_cosh_sq_le_eight hξ_lt)
    (mul_nonneg (sq_nonneg ‖α‖) (sq_nonneg ξ))
  linear_combination hm1 + 8 * hα_sq + 648 * hG₁_bound

private lemma large_freq_alpha_bound {ξ : ℝ} (hξ : ξ ≠ 0) (hξ_ge : 1 ≤ |ξ|)
    {r G₂ : ℝ → ℂ} {α β : ℂ}
    (hG₂_l2 : TauCeti.IsInL2Interval (-1) 1 G₂)
    (hdr_ae : deriv r =ᵐ[volume.restrict O1]
      fun y ↦ (ξ : ℂ) * (α * sinhMode ξ y + β * coshMode ξ y))
    (htest : ∫ y in (-1 : ℝ)..1, deriv r y * sinhMode ξ y =
      ∫ y in (-1 : ℝ)..1, G₂ y * sinhMode ξ y) :
    ‖α‖ ^ 2 * ξ ^ 2 * (∫ y in (-1 : ℝ)..1, Real.cosh (ξ * y) ^ 2) ≤
      4 * ∫ y in (-1 : ℝ)..1, ‖G₂ y‖ ^ 2 := by
  set Icosh : ℝ := ∫ y in (-1 : ℝ)..1, Real.cosh (ξ * y) ^ 2
  set Isinh : ℝ := ∫ y in (-1 : ℝ)..1, Real.sinh (ξ * y) ^ 2
  have hcc : Continuous (fun y ↦ Real.cosh (ξ * y)) :=
    Real.continuous_cosh.comp (continuous_const.mul continuous_id)
  have hcs_cont : Continuous (fun y ↦ Real.sinh (ξ * y)) :=
    Real.continuous_sinh.comp (continuous_const.mul continuous_id)
  have hIsinh_ge : (2 / 3 : ℝ) ≤ Isinh := by
    have hcub := real_sinh_ge_cubic (show (0 : ℝ) ≤ 2 * |ξ| from by positivity)
    have hsinh_eq : Real.sinh (2 * ξ) / ξ = Real.sinh (2 * |ξ|) / |ξ| := by
      rcases le_or_gt 0 ξ with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_neg h0, show 2 * -ξ = -(2 * ξ) from by ring, Real.sinh_neg]; ring
    rw [show Isinh = _ from integral_sinh_sq ξ hξ, hsinh_eq]
    have hdiv' : 2 + 4 * |ξ| ^ 2 / 3 ≤ Real.sinh (2 * |ξ|) / |ξ| := by
      rw [le_div_iff₀ (abs_pos.2 hξ)]; nlinarith [hcub]
    have h1 : 1 ≤ |ξ| ^ 2 := by nlinarith [hξ_ge]
    linarith
  have hIc_le_4Is : Icosh ≤ 4 * Isinh := by
    have hdiff : Icosh - Isinh = 2 := by
      rw [show Icosh = _ from integral_cosh_sq ξ hξ,
        show Isinh = _ from integral_sinh_sq ξ hξ]; ring
    linarith
  have hIsinh_pos : 0 < Isinh := by linarith
  have hid_s : ∫ y in (-1 : ℝ)..1, deriv r y * sinhMode ξ y =
      (ξ : ℂ) * α * ((Isinh : ℝ) : ℂ) := by
    have hae : (fun y ↦ deriv r y * sinhMode ξ y) =ᵐ[volume.restrict O1]
        fun y ↦ (ξ : ℂ) * α * ((Real.sinh (ξ * y) ^ 2 : ℝ) : ℂ) +
          (ξ : ℂ) * β * ((Real.cosh (ξ * y) * Real.sinh (ξ * y) : ℝ) : ℂ) := by
      filter_upwards [hdr_ae] with y hy
      rw [hy]; simp only [coshMode, sinhMode, Complex.ofReal_mul, Complex.ofReal_pow]; ring
    have hi_cs :
        IntervalIntegrable (fun y ↦ Real.cosh (ξ * y) * Real.sinh (ξ * y)) volume (-1) 1 :=
      (hcc.mul hcs_cont).intervalIntegrable (-1) 1
    have hi_s2 : IntervalIntegrable (fun y ↦ Real.sinh (ξ * y) ^ 2) volume (-1) 1 :=
      (hcs_cont.pow 2).intervalIntegrable (-1) 1
    rw [intervalIntegral_congr_ae_Ioo hae,
      intervalIntegral.integral_add
        (IntervalIntegrable.const_mul ⟨hi_s2.1.ofReal, hi_s2.2.ofReal⟩ _)
        (IntervalIntegrable.const_mul ⟨hi_cs.1.ofReal, hi_cs.2.ofReal⟩ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
      integral_cosh_mul_sinh, Complex.ofReal_zero, mul_zero, add_zero]
  rw [hid_s] at htest
  have hcs := norm_integral_mul_le_l2 hG₂_l2
    (isInH2Interval_of_contDiff ((contDiff_sinhMode ξ).of_le le_top)).1.isInL2Interval
  have hsm_norm : ∫ y in (-1 : ℝ)..1, ‖sinhMode ξ y‖ ^ 2 = Isinh :=
    intervalIntegral_congr_Ioo fun y _ ↦ by
      simp only [sinhMode, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← htest, hsm_norm] at hcs
  have nG2 : 0 ≤ ∫ y in (-1 : ℝ)..1, ‖G₂ y‖ ^ 2 :=
    intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hcs 2
  rw [mul_pow, Real.sq_sqrt nG2, Real.sq_sqrt hIsinh_pos.le, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
    Real.norm_of_nonneg hIsinh_pos.le, mul_pow, mul_pow, sq_abs] at hsq
  have hsq' : (‖α‖ ^ 2 * ξ ^ 2 * Isinh) * Isinh ≤ (∫ y in (-1 : ℝ)..1, ‖G₂ y‖ ^ 2) * Isinh := by
    linear_combination hsq
  have hα_s := le_of_mul_le_mul_right hsq' hIsinh_pos
  have hα_c : ‖α‖ ^ 2 * ξ ^ 2 * Icosh ≤ 4 * (‖α‖ ^ 2 * ξ ^ 2 * Isinh) := by
    have hm := mul_le_mul_of_nonneg_left hIc_le_4Is (by positivity : 0 ≤ ‖α‖ ^ 2 * ξ ^ 2)
    linear_combination hm
  linarith

private lemma modeStokes_beta_bound {ξ : ℝ}
    {r G₂ : ℝ → ℂ} {α β : ℂ}
    (hG₂_l2 : TauCeti.IsInL2Interval (-1) 1 G₂)
    (hdr_ae : deriv r =ᵐ[volume.restrict O1]
      fun y ↦ (ξ : ℂ) * (α * sinhMode ξ y + β * coshMode ξ y))
    (htest : ∫ y in (-1 : ℝ)..1, deriv r y * coshMode ξ y =
      ∫ y in (-1 : ℝ)..1, G₂ y * coshMode ξ y) :
    ‖β‖ ^ 2 * ξ ^ 2 * (∫ y in (-1 : ℝ)..1, Real.cosh (ξ * y) ^ 2) ≤
      ∫ y in (-1 : ℝ)..1, ‖G₂ y‖ ^ 2 := by
  set Icosh : ℝ := ∫ y in (-1 : ℝ)..1, Real.cosh (ξ * y) ^ 2
  have hcc : Continuous (fun y ↦ Real.cosh (ξ * y)) :=
    Real.continuous_cosh.comp (continuous_const.mul continuous_id)
  have hcs_cont : Continuous (fun y ↦ Real.sinh (ξ * y)) :=
    Real.continuous_sinh.comp (continuous_const.mul continuous_id)
  have hi_c2 : IntervalIntegrable (fun y ↦ Real.cosh (ξ * y) ^ 2) volume (-1) 1 :=
    (hcc.pow 2).intervalIntegrable (-1) 1
  have hIcosh_pos : 0 < Icosh := by
    have hle : ∫ y in (-1 : ℝ)..1, (1 : ℝ) ≤ ∫ y in (-1 : ℝ)..1, Real.cosh (ξ * y) ^ 2 :=
      intervalIntegral.integral_mono_on neg_one_le_one
        (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)) (a := -1) (b := 1))
        hi_c2 fun y _ ↦ by nlinarith [Real.one_le_cosh (ξ * y)]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
  have hid_c : ∫ y in (-1 : ℝ)..1, deriv r y * coshMode ξ y =
      (ξ : ℂ) * β * ((Icosh : ℝ) : ℂ) := by
    have hae : (fun y ↦ deriv r y * coshMode ξ y) =ᵐ[volume.restrict O1]
        fun y ↦ (ξ : ℂ) * α * ((Real.cosh (ξ * y) * Real.sinh (ξ * y) : ℝ) : ℂ) +
          (ξ : ℂ) * β * ((Real.cosh (ξ * y) ^ 2 : ℝ) : ℂ) := by
      filter_upwards [hdr_ae] with y hy
      rw [hy]; simp only [coshMode, sinhMode, Complex.ofReal_mul, Complex.ofReal_pow]; ring
    have hi_cs :
        IntervalIntegrable (fun y ↦ Real.cosh (ξ * y) * Real.sinh (ξ * y)) volume (-1) 1 :=
      (hcc.mul hcs_cont).intervalIntegrable (-1) 1
    rw [intervalIntegral_congr_ae_Ioo hae,
      intervalIntegral.integral_add
        (IntervalIntegrable.const_mul ⟨hi_cs.1.ofReal, hi_cs.2.ofReal⟩ _)
        (IntervalIntegrable.const_mul ⟨hi_c2.1.ofReal, hi_c2.2.ofReal⟩ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, integral_cosh_mul_sinh, Complex.ofReal_zero,
      mul_zero, zero_add, intervalIntegral.integral_ofReal]
  rw [hid_c] at htest
  have hcs := norm_integral_mul_le_l2 hG₂_l2
    (isInH2Interval_of_contDiff ((contDiff_coshMode ξ).of_le le_top)).1.isInL2Interval
  have hcm_norm : ∫ y in (-1 : ℝ)..1, ‖coshMode ξ y‖ ^ 2 = Icosh :=
    intervalIntegral_congr_Ioo fun y _ ↦ by
      simp only [coshMode, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← htest, hcm_norm] at hcs
  have nG2 : 0 ≤ ∫ y in (-1 : ℝ)..1, ‖G₂ y‖ ^ 2 :=
    intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hcs 2
  rw [mul_pow, Real.sq_sqrt nG2, Real.sq_sqrt hIcosh_pos.le, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
    Real.norm_of_nonneg hIcosh_pos.le, mul_pow, mul_pow, sq_abs] at hsq
  have hsq' : (‖β‖ ^ 2 * ξ ^ 2 * Icosh) * Icosh ≤ (∫ y in (-1 : ℝ)..1, ‖G₂ y‖ ^ 2) * Icosh := by
    linear_combination hsq
  exact le_of_mul_le_mul_right hsq' hIcosh_pos

private lemma modeStokes_lhs_split (ξ : ℝ) {v₁ v₂ q : ℝ → ℂ}
    (hv₁ : IsInH2Interval v₁) (hv₂ : IsInH2Interval v₂) (hq : TauCeti.IsInH1Interval (-1) 1 q) :
    ∫ y in (-1 : ℝ)..1,
        (‖deriv (deriv v₁) y‖ ^ 2 + ξ ^ 2 * ‖deriv v₁ y‖ ^ 2 + ξ ^ 4 * ‖v₁ y‖ ^ 2 +
          ‖deriv (deriv v₂) y‖ ^ 2 + ξ ^ 2 * ‖deriv v₂ y‖ ^ 2 + ξ ^ 4 * ‖v₂ y‖ ^ 2 +
          ξ ^ 2 * ‖q y‖ ^ 2 + ‖deriv q y‖ ^ 2) =
      (∫ y in (-1 : ℝ)..1, ‖deriv (deriv v₁) y‖ ^ 2) +
        ξ ^ 2 * (∫ y in (-1 : ℝ)..1, ‖deriv v₁ y‖ ^ 2) +
        ξ ^ 4 * (∫ y in (-1 : ℝ)..1, ‖v₁ y‖ ^ 2) +
        (∫ y in (-1 : ℝ)..1, ‖deriv (deriv v₂) y‖ ^ 2) +
        ξ ^ 2 * (∫ y in (-1 : ℝ)..1, ‖deriv v₂ y‖ ^ 2) +
        ξ ^ 4 * (∫ y in (-1 : ℝ)..1, ‖v₂ y‖ ^ 2) +
        ξ ^ 2 * (∫ y in (-1 : ℝ)..1, ‖q y‖ ^ 2) +
        ∫ y in (-1 : ℝ)..1, ‖deriv q y‖ ^ 2 := by
  have hiv₁2 := integrable_norm_sq_of_isInL2 hv₁.isInL2Interval_deriv2
  have hiv₁1 := integrable_norm_sq_of_isInL2 (TauCeti.isInL2Interval_iff.2 hv₁.1.memLp_deriv)
  have hiv₁0 := integrable_norm_sq_of_isInL2 hv₁.1.isInL2Interval
  have hiv₂2 := integrable_norm_sq_of_isInL2 hv₂.isInL2Interval_deriv2
  have hiv₂1 := integrable_norm_sq_of_isInL2 (TauCeti.isInL2Interval_iff.2 hv₂.1.memLp_deriv)
  have hiv₂0 := integrable_norm_sq_of_isInL2 hv₂.1.isInL2Interval
  have hiq1 := integrable_norm_sq_of_isInL2 (TauCeti.isInL2Interval_iff.2 hq.memLp_deriv)
  have hiq0 := integrable_norm_sq_of_isInL2 hq.isInL2Interval
  have s1 := hiv₁2.add (hiv₁1.const_mul (ξ ^ 2))
  have s2 := s1.add (hiv₁0.const_mul (ξ ^ 4))
  have s3 := s2.add hiv₂2
  have s4 := s3.add (hiv₂1.const_mul (ξ ^ 2))
  have s5 := s4.add (hiv₂0.const_mul (ξ ^ 4))
  have s6 := s5.add (hiq0.const_mul (ξ ^ 2))
  rw [intervalIntegral.integral_add s6 hiq1,
    intervalIntegral.integral_add s5 (hiq0.const_mul (ξ ^ 2)),
    intervalIntegral.integral_add s4 (hiv₂0.const_mul (ξ ^ 4)),
    intervalIntegral.integral_add s3 (hiv₂1.const_mul (ξ ^ 2)),
    intervalIntegral.integral_add s2 hiv₂2,
    intervalIntegral.integral_add s1 (hiv₁0.const_mul (ξ ^ 4)),
    intervalIntegral.integral_add hiv₁2 (hiv₁1.const_mul (ξ ^ 2))]
  simp only [intervalIntegral.integral_const_mul]

private lemma modeStokes_rhs_split (ξ : ℝ) {F₁ F₂ h : ℝ → ℂ}
    (hF₁ : TauCeti.IsInL2Interval (-1) 1 F₁) (hF₂ : TauCeti.IsInL2Interval (-1) 1 F₂)
    (hh : TauCeti.IsInH1Interval (-1) 1 h) :
    ∫ y in (-1 : ℝ)..1,
        (‖F₁ y‖ ^ 2 + ‖F₂ y‖ ^ 2 + ‖deriv h y‖ ^ 2 + ξ ^ 2 * ‖h y‖ ^ 2) =
      (∫ y in (-1 : ℝ)..1, ‖F₁ y‖ ^ 2) + (∫ y in (-1 : ℝ)..1, ‖F₂ y‖ ^ 2) +
        (∫ y in (-1 : ℝ)..1, ‖deriv h y‖ ^ 2) + ξ ^ 2 * ∫ y in (-1 : ℝ)..1, ‖h y‖ ^ 2 := by
  have hiF₁ := integrable_norm_sq_of_isInL2 hF₁
  have hiF₂ := integrable_norm_sq_of_isInL2 hF₂
  have hidh := integrable_norm_sq_of_isInL2 (TauCeti.isInL2Interval_iff.2 hh.memLp_deriv)
  have hih := integrable_norm_sq_of_isInL2 hh.isInL2Interval
  rw [intervalIntegral.integral_add ((hiF₁.add hiF₂).add hidh) (hih.const_mul (ξ ^ 2)),
    intervalIntegral.integral_add (hiF₁.add hiF₂) hidh, intervalIntegral.integral_add hiF₁ hiF₂,
    intervalIntegral.integral_const_mul]

private lemma modeStokes_v2_h2Zero {ξ : ℝ} {h v₁ v₂ : ℝ → ℂ}
    (hh : TauCeti.IsInH1ZeroInterval (-1) 1 h)
    (hv₁ : IsInH2Interval v₁) (hv₁0 : v₁ (-1) = 0) (hv₁1 : v₁ 1 = 0)
    (hv₂ : IsInH2Interval v₂) (hv₂0 : v₂ (-1) = 0) (hv₂1 : v₂ 1 = 0)
    (hdiv : ∀ᵐ y ∂(volume.restrict O1), Complex.I * (ξ : ℂ) * v₁ y + deriv v₂ y = h y) :
    IsInH2ZeroInterval v₂ ∧
      deriv (deriv v₂) =ᵐ[volume.restrict O1]
        fun y ↦ deriv h y - Complex.I * (ξ : ℂ) * deriv v₁ y := by
  have hdv₂_eq : EqOn (derivWithin v₂ I1) (fun y ↦ h y - Complex.I * (ξ : ℂ) * v₁ y) I1 := by
    refine eqOn_I1_of_continuousOn_ae_Ioo hv₂.2.continuousOn
      (hh.isInH1Interval.continuousOn.sub (continuousOn_const.mul hv₁.1.continuousOn)) ?_
    filter_upwards [hdiv,
      (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun y (hy : y ∈ O1) ↦ hy)]
      with y hy hyO
    rw [derivWithin_I1_eq_deriv_of_mem hyO]; linear_combination hy
  have hv₂_h2z : IsInH2ZeroInterval v₂ :=
    ⟨hv₂, hv₂0, hv₂1,
      (hdv₂_eq ⟨le_rfl, neg_one_le_one⟩).trans (by simp [hh.left_eq_zero, hv₁0]),
      (hdv₂_eq ⟨neg_one_le_one, le_rfl⟩).trans (by simp [hh.right_eq_zero, hv₁1])⟩
  have hddv₂_ae : deriv (deriv v₂) =ᵐ[volume.restrict O1]
      fun y ↦ deriv h y - Complex.I * (ξ : ℂ) * deriv v₁ y := by
    have hloc : deriv (deriv v₂) =ᵐ[volume.restrict O1]
        deriv (fun y ↦ h y - Complex.I * (ξ : ℂ) * v₁ y) := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun y hy ↦ by
        rw [← deriv_derivWithin_I1_eq_deriv2_of_mem hy]
        exact Filter.EventuallyEq.deriv_eq <|
          Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
            hdv₂_eq (Ioo_subset_Icc_self ht)
    have hrhs : deriv (fun y ↦ h y - Complex.I * (ξ : ℂ) * v₁ y) =ᵐ[volume.restrict O1]
        fun y ↦ deriv h y - Complex.I * (ξ : ℂ) * deriv v₁ y := by
      filter_upwards [deriv_sub_ae_on_Ioo hh.isInH1Interval
        (hv₁.1.const_smul (Complex.I * (ξ : ℂ))),
        deriv_smul_ae_on_Ioo (Complex.I * (ξ : ℂ)) hv₁.1] with y hy1 hy2
      change deriv (h - (Complex.I * (ξ : ℂ)) • v₁) y = _
      rw [hy1, Pi.sub_apply, hy2, Pi.smul_apply, smul_eq_mul]
    exact hloc.trans hrhs
  exact ⟨hv₂_h2z, hddv₂_ae⟩

private lemma modeStokes_pressure_weak_eq {ξ : ℝ} {F₁ F₂ h v₁ v₂ q : ℝ → ℂ}
    (hh : TauCeti.IsInH1ZeroInterval (-1) 1 h)
    (hv₁ : IsInH2Interval v₁) (hv₂ : IsInH2Interval v₂) (hq : TauCeti.IsInH1Interval (-1) 1 q)
    (hF₁ : TauCeti.IsInL2Interval (-1) 1 F₁) (hF₂ : TauCeti.IsInL2Interval (-1) 1 F₂)
    (heq1 : ∀ᵐ y ∂(volume.restrict O1),
      -deriv (deriv v₁) y + (ξ : ℂ) ^ 2 * v₁ y + Complex.I * (ξ : ℂ) * q y = F₁ y)
    (heq2 : ∀ᵐ y ∂(volume.restrict O1),
      -deriv (deriv v₂) y + (ξ : ℂ) ^ 2 * v₂ y + deriv q y = F₂ y)
    (hdiv : ∀ᵐ y ∂(volume.restrict O1), Complex.I * (ξ : ℂ) * v₁ y + deriv v₂ y = h y)
    (hddv₂_ae : deriv (deriv v₂) =ᵐ[volume.restrict O1]
      fun y ↦ deriv h y - Complex.I * (ξ : ℂ) * deriv v₁ y) :
    ∀ v : ℝ → ℂ, TauCeti.IsInH1ZeroInterval (-1) 1 v →
      ∫ y in (-1 : ℝ)..1, (deriv (q - h) y * deriv v y + (ξ : ℂ) ^ 2 * ((q - h) y * v y)) =
        ∫ y in (-1 : ℝ)..1, (F₂ y * deriv v y - Complex.I * (ξ : ℂ) * F₁ y * v y) := by
  intro v hv
  have hi_dv := TauCeti.isInL2Interval_iff.2 hv.isInH1Interval.memLp_deriv
  have hi_v := hv.isInH1Interval.isInL2Interval
  have eq1_v : ∫ y in (-1 : ℝ)..1, (-Complex.I * (ξ : ℂ)) *
      (-deriv (deriv v₁) y + (ξ : ℂ) ^ 2 * v₁ y + Complex.I * (ξ : ℂ) * q y) * v y =
      ∫ y in (-1 : ℝ)..1, (-Complex.I * (ξ : ℂ) * F₁ y) * v y :=
    intervalIntegral_congr_ae_Ioo (by filter_upwards [heq1] with y hy; rw [hy])
  have eq2_v : ∫ y in (-1 : ℝ)..1,
      (-deriv (deriv v₂) y + (ξ : ℂ) ^ 2 * v₂ y + deriv q y) * deriv v y =
      ∫ y in (-1 : ℝ)..1, F₂ y * deriv v y :=
    intervalIntegral_congr_ae_Ioo (by filter_upwards [heq2] with y hy; rw [hy])
  have hcomb_ae : (fun y ↦ deriv (q - h) y * deriv v y + (ξ : ℂ) ^ 2 * ((q - h) y * v y))
      =ᵐ[volume.restrict O1] fun y ↦
        (-Complex.I * (ξ : ℂ)) *
          (-deriv (deriv v₁) y + (ξ : ℂ) ^ 2 * v₁ y + Complex.I * (ξ : ℂ) * q y) * v y +
        (-deriv (deriv v₂) y + (ξ : ℂ) ^ 2 * v₂ y + deriv q y) * deriv v y +
        ((-Complex.I * (ξ : ℂ)) * (deriv (deriv v₁) y * v y + deriv v₁ y * deriv v y) -
          (ξ : ℂ) ^ 2 * (deriv v₂ y * v y + v₂ y * deriv v y)) := by
    filter_upwards [deriv_sub_ae_on_Ioo hq hh.isInH1Interval, hddv₂_ae, hdiv] with y hdp hdd hd
    rw [hdp, Pi.sub_apply, Pi.sub_apply, hdd]
    linear_combination (ξ : ℂ) ^ 2 * q y * v y * Complex.I_mul_I + (ξ : ℂ) ^ 2 * v y * hd
  have hvan1 : ∫ y in (-1 : ℝ)..1, (deriv (deriv v₁) y * v y + deriv v₁ y * deriv v y) = 0 := by
    rw [intervalIntegral.integral_add
      (intervalIntegrable_mul_of_isInL2 hv₁.isInL2Interval_deriv2 hi_v)
      (intervalIntegrable_mul_of_isInL2 (TauCeti.isInL2Interval_iff.2 hv₁.1.memLp_deriv) hi_dv),
      integral_deriv2_mul_of_h1Zero hv₁ hv, neg_add_cancel]
  have hvan2 : ∫ y in (-1 : ℝ)..1, (deriv v₂ y * v y + v₂ y * deriv v y) = 0 := by
    rw [intervalIntegral.integral_add
      (intervalIntegrable_mul_of_isInL2 (TauCeti.isInL2Interval_iff.2 hv₂.1.memLp_deriv) hi_v)
      (intervalIntegrable_mul_of_isInL2 hv₂.1.isInL2Interval hi_dv),
      integral_deriv_mul_of_h1Zero hv₂.1 hv, neg_add_cancel]
  let L₁ : ℝ → ℂ := fun y ↦ (-Complex.I * (ξ : ℂ)) *
    (-deriv (deriv v₁) y + (ξ : ℂ) ^ 2 * v₁ y + Complex.I * (ξ : ℂ) * q y)
  let L₂ : ℝ → ℂ := fun y ↦ -deriv (deriv v₂) y + (ξ : ℂ) ^ 2 * v₂ y + deriv q y
  have hL₁_l2 : TauCeti.IsInL2Interval (-1) 1 L₁ :=
    ((hv₁.isInL2Interval_deriv2.neg.add
      (hv₁.1.isInL2Interval.const_smul ((ξ : ℂ) ^ 2))).add
        (hq.isInL2Interval.const_smul (Complex.I * (ξ : ℂ)))).const_smul (-Complex.I * (ξ : ℂ))
  have hL₂_l2 : TauCeti.IsInL2Interval (-1) 1 L₂ :=
    (hv₂.isInL2Interval_deriv2.neg.add (hv₂.1.isInL2Interval.const_smul ((ξ : ℂ) ^ 2))).add
      (TauCeti.isInL2Interval_iff.2 hq.memLp_deriv)
  have hi_t1 := intervalIntegrable_mul_of_isInL2 hL₁_l2 hi_v
  have hi_t2 := intervalIntegrable_mul_of_isInL2 hL₂_l2 hi_dv
  have hi_t3a := ((intervalIntegrable_mul_of_isInL2 hv₁.isInL2Interval_deriv2 hi_v).add
    (intervalIntegrable_mul_of_isInL2 (TauCeti.isInL2Interval_iff.2 hv₁.1.memLp_deriv)
      hi_dv)).const_mul (-Complex.I * (ξ : ℂ))
  have hi_t3b := ((intervalIntegrable_mul_of_isInL2
    (TauCeti.isInL2Interval_iff.2 hv₂.1.memLp_deriv) hi_v).add
    (intervalIntegrable_mul_of_isInL2 hv₂.1.isInL2Interval hi_dv)).const_mul ((ξ : ℂ) ^ 2)
  have hi_f1 : IntervalIntegrable (fun y ↦ (-Complex.I * (ξ : ℂ) * F₁ y) * v y) volume (-1) 1 :=
    intervalIntegrable_mul_of_isInL2 (hF₁.const_smul (-Complex.I * (ξ : ℂ))) hi_v
  rw [intervalIntegral_congr_ae_Ioo hcomb_ae,
    intervalIntegral.integral_add (hi_t1.add hi_t2) (hi_t3a.sub hi_t3b),
    intervalIntegral.integral_add hi_t1 hi_t2, intervalIntegral.integral_sub hi_t3a hi_t3b,
    intervalIntegral.integral_const_mul, hvan1, mul_zero,
    intervalIntegral.integral_const_mul, hvan2, mul_zero, sub_self, add_zero, eq1_v, eq2_v,
    ← intervalIntegral.integral_add hi_f1 (intervalIntegrable_mul_of_isInL2 hF₂ hi_dv)]
  exact intervalIntegral_congr_Ioo fun _ _ ↦ by ring

/-! ### Uniform-in-frequency a priori estimate and uniqueness -/

section EstimateAndUniqueness

/-- Uniform-in-frequency `ξ : ℝ` a priori estimate for the 1D Fourier-mode channel Stokes system
on `(-1, 1)` with no-slip boundary conditions `v₁(±1) = v₂(±1) = 0`: there exists a universal
constant `C > 0` independent of `ξ, F₁, F₂, h, v₁, v₂, q` bounding the weighted `H² × H² × H¹`
norm of `(v₁, v₂, q)` by `‖F₁‖_{L²}² + ‖F₂‖_{L²}² + ‖h'‖_{L²}² + ξ² ‖h‖_{L²}²`. -/
theorem modeStokes_apriori_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ (ξ : ℝ) {F₁ F₂ h v₁ v₂ q : ℝ → ℂ},
      TauCeti.IsInL2Interval (-1) 1 F₁ →
      TauCeti.IsInL2Interval (-1) 1 F₂ →
      TauCeti.IsInH1ZeroInterval (-1) 1 h →
      ∫ y in (-1 : ℝ)..1, h y = 0 →
      IsModeStokesSol ξ F₁ F₂ h v₁ v₂ q →
      ∫ y in (-1 : ℝ)..1,
          (‖deriv (deriv v₁) y‖ ^ 2 + ξ ^ 2 * ‖deriv v₁ y‖ ^ 2 + ξ ^ 4 * ‖v₁ y‖ ^ 2 +
            ‖deriv (deriv v₂) y‖ ^ 2 + ξ ^ 2 * ‖deriv v₂ y‖ ^ 2 + ξ ^ 4 * ‖v₂ y‖ ^ 2 +
            ξ ^ 2 * ‖q y‖ ^ 2 + ‖deriv q y‖ ^ 2) ≤
        C * ∫ y in (-1 : ℝ)..1,
          (‖F₁ y‖ ^ 2 + ‖F₂ y‖ ^ 2 + ‖deriv h y‖ ^ 2 + ξ ^ 2 * ‖h y‖ ^ 2) := by
  refine ⟨105000, by norm_num, ?_⟩
  intro ξ F₁ F₂ h v₁ v₂ q hF₁ hF₂ hh hh_int hsol
  obtain ⟨hv₁, hv₁0, hv₁1, hv₂, hv₂0, hv₂1, hq, heq1, heq2, hdiv⟩ := hsol
  have hh_l2 : TauCeti.IsInL2Interval (-1) 1 h := hh.isInH1Interval.isInL2Interval
  have hdh_l2 : TauCeti.IsInL2Interval (-1) 1 (deriv h) :=
    TauCeti.isInL2Interval_iff.2 hh.isInH1Interval.memLp_deriv
  have hdq_l2 : TauCeti.IsInL2Interval (-1) 1 (deriv q) :=
    TauCeti.isInL2Interval_iff.2 hq.memLp_deriv
  have hiF₁ := integrable_norm_sq_of_isInL2 hF₁
  have hiF₂ := integrable_norm_sq_of_isInL2 hF₂
  have hiv₁2 := integrable_norm_sq_of_isInL2 hv₁.isInL2Interval_deriv2
  have hiv₁1 := integrable_norm_sq_of_isInL2 (TauCeti.isInL2Interval_iff.2 hv₁.1.memLp_deriv)
  have hiv₁0 := integrable_norm_sq_of_isInL2 hv₁.1.isInL2Interval
  have hiv₂2 := integrable_norm_sq_of_isInL2 hv₂.isInL2Interval_deriv2
  have hiv₂1 := integrable_norm_sq_of_isInL2 (TauCeti.isInL2Interval_iff.2 hv₂.1.memLp_deriv)
  have hiv₂0 := integrable_norm_sq_of_isInL2 hv₂.1.isInL2Interval
  have ⟨hv₂_h2z, hddv₂_ae⟩ := modeStokes_v2_h2Zero hh hv₁ hv₁0 hv₁1 hv₂ hv₂0 hv₂1 hdiv
  have nF1 : 0 ≤ ∫ y in (-1 : ℝ)..1, ‖F₁ y‖ ^ 2 :=
    intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _
  have nF2 : 0 ≤ ∫ y in (-1 : ℝ)..1, ‖F₂ y‖ ^ 2 :=
    intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _
  have ndh : 0 ≤ ∫ y in (-1 : ℝ)..1, ‖deriv h y‖ ^ 2 :=
    intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _
  rw [modeStokes_lhs_split ξ hv₁ hv₂ hq, modeStokes_rhs_split ξ hF₁ hF₂ hh.isInH1Interval]
  by_cases hξ : ξ = 0
  · subst hξ
    have hv₁_eq : ∫ y in (-1 : ℝ)..1, ‖deriv (deriv v₁) y‖ ^ 2 =
        ∫ y in (-1 : ℝ)..1, ‖F₁ y‖ ^ 2 := by
      refine intervalIntegral_congr_ae_Ioo ?_
      filter_upwards [heq1] with y hy
      have hy' : deriv (deriv v₁) y = -F₁ y := by simp at hy; linear_combination -hy
      rw [hy', norm_neg]
    have hv₂_eq : ∫ y in (-1 : ℝ)..1, ‖deriv (deriv v₂) y‖ ^ 2 =
        ∫ y in (-1 : ℝ)..1, ‖deriv h y‖ ^ 2 := by
      refine intervalIntegral_congr_ae_Ioo ?_
      filter_upwards [hddv₂_ae] with y hy; simp [hy]
    have hq_eq : ∫ y in (-1 : ℝ)..1, ‖deriv q y‖ ^ 2 =
        ∫ y in (-1 : ℝ)..1, ‖F₂ y - (-deriv h y)‖ ^ 2 := by
      refine intervalIntegral_congr_ae_Ioo ?_
      filter_upwards [heq2, hddv₂_ae] with y hy2 hydd
      have hq' : deriv q y = F₂ y - (-deriv h y) := by
        simp at hy2 hydd; linear_combination hy2 + hydd
      rw [hq']
    have hneg_dh : ∫ y in (-1 : ℝ)..1, ‖(-deriv h) y‖ ^ 2 =
        ∫ y in (-1 : ℝ)..1, ‖deriv h y‖ ^ 2 :=
      intervalIntegral_congr_Ioo fun _ _ ↦ by simp only [Pi.neg_apply, norm_neg]
    have hq_le' : ∫ y in (-1 : ℝ)..1, ‖deriv q y‖ ^ 2 ≤
        2 * ((∫ y in (-1 : ℝ)..1, ‖F₂ y‖ ^ 2) + ∫ y in (-1 : ℝ)..1, ‖deriv h y‖ ^ 2) :=
      hq_eq.trans_le ((integral_norm_sub_le_two hF₂ hdh_l2.neg).trans_eq (by rw [hneg_dh]))
    rw [hv₁_eq, hv₂_eq]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero]
    linarith
  · have hv₁_int : ∫ y in (-1 : ℝ)..1, v₁ y = 0 := by
      have hint_div : ∫ y in (-1 : ℝ)..1, (Complex.I * (ξ : ℂ) * v₁ y + deriv v₂ y) =
          ∫ y in (-1 : ℝ)..1, h y := intervalIntegral_congr_ae_Ioo hdiv
      have hv₂_sub : ∫ y in (-1 : ℝ)..1, deriv v₂ y = 0 := by
        rw [hv₂.1.integral_deriv_eq_sub ⟨le_rfl, neg_one_le_one⟩ ⟨neg_one_le_one, le_rfl⟩,
          hv₂1, hv₂0, sub_self]
      rw [intervalIntegral.integral_add
        ((hv₁.1.isInL2Interval.intervalIntegrable neg_one_le_one).const_mul _)
        ((TauCeti.isInL2Interval_iff.2 hv₂.1.memLp_deriv).intervalIntegrable neg_one_le_one),
        intervalIntegral.integral_const_mul, hv₂_sub, add_zero, hh_int] at hint_div
      exact (mul_eq_zero.1 hint_div).resolve_left
        (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hξ))
    obtain ⟨p₁, hp₁_h1, hp₁_weak, hp₁_est⟩ := exists_helmholtz_particular_pressure hξ hF₁ hF₂
    let p : ℝ → ℂ := q - h
    have hp_h1 : TauCeti.IsInH1Interval (-1) 1 p := hq.sub hh.isInH1Interval
    have hp_weak := modeStokes_pressure_weak_eq hh hv₁ hv₂ hq hF₁ hF₂ heq1 heq2 hdiv hddv₂_ae
    let r : ℝ → ℂ := p - p₁
    have hr_h1 : TauCeti.IsInH1Interval (-1) 1 r := hp_h1.sub hp₁_h1
    have hr_orth : ∀ v : ℝ → ℂ, TauCeti.IsInH1ZeroInterval (-1) 1 v →
        ∫ y in (-1 : ℝ)..1, (deriv r y * deriv v y + (ξ : ℂ) ^ 2 * (r y * v y)) = 0 := by
      intro v hv
      have hi_dv := TauCeti.isInL2Interval_iff.2 hv.isInH1Interval.memLp_deriv
      have hi_v := hv.isInH1Interval.isInL2Interval
      have hae : (fun y ↦ deriv r y * deriv v y + (ξ : ℂ) ^ 2 * (r y * v y))
          =ᵐ[volume.restrict O1] fun y ↦
            (deriv p y * deriv v y + (ξ : ℂ) ^ 2 * (p y * v y)) -
            (deriv p₁ y * deriv v y + (ξ : ℂ) ^ 2 * (p₁ y * v y)) := by
        filter_upwards [deriv_sub_ae_on_Ioo hp_h1 hp₁_h1] with y hy
        change deriv (p - p₁) y * deriv v y + (ξ : ℂ) ^ 2 * ((p y - p₁ y) * v y) = _
        rw [hy, Pi.sub_apply]; ring
      rw [intervalIntegral_congr_ae_Ioo hae, intervalIntegral.integral_sub
        ((intervalIntegrable_mul_of_isInL2 (TauCeti.isInL2Interval_iff.2 hp_h1.memLp_deriv)
          hi_dv).add ((intervalIntegrable_mul_of_isInL2 hp_h1.isInL2Interval hi_v).const_mul _))
        ((intervalIntegrable_mul_of_isInL2 (TauCeti.isInL2Interval_iff.2 hp₁_h1.memLp_deriv)
          hi_dv).add ((intervalIntegrable_mul_of_isInL2 hp₁_h1.isInL2Interval hi_v).const_mul _)),
        hp_weak v hv, hp₁_weak v hv, sub_self]
    obtain ⟨α, β, hr_eq, hdr_ae⟩ := mode_remainder_representation hξ hr_h1 hr_orth
    set Icosh : ℝ := ∫ y in (-1 : ℝ)..1, Real.cosh (ξ * y) ^ 2
    set Isinh : ℝ := ∫ y in (-1 : ℝ)..1, Real.sinh (ξ * y) ^ 2
    have hcc : Continuous (fun y ↦ Real.cosh (ξ * y)) :=
      Real.continuous_cosh.comp (continuous_const.mul continuous_id)
    have hcs_cont : Continuous (fun y ↦ Real.sinh (ξ * y)) :=
      Real.continuous_sinh.comp (continuous_const.mul continuous_id)
    have hIsinh_le_Icosh : Isinh ≤ Icosh := by
      rw [show Icosh = _ from integral_cosh_sq ξ hξ, show Isinh = _ from integral_sinh_sq ξ hξ]
      linarith
    have hr_norm : ∫ y in (-1 : ℝ)..1, ‖r y‖ ^ 2 = ‖α‖ ^ 2 * Icosh + ‖β‖ ^ 2 * Isinh := by
      have hcongr : ∫ y in (-1 : ℝ)..1, ‖r y‖ ^ 2 =
          ∫ y in (-1 : ℝ)..1, ‖α * coshMode ξ y + β * sinhMode ξ y‖ ^ 2 :=
        intervalIntegral_congr_Ioo fun y hy ↦ by rw [hr_eq (Ioo_subset_Icc_self hy)]; rfl
      rw [hcongr]
      exact integral_norm_lincomb_real α β hcc hcs_cont (integral_cosh_mul_sinh ξ)
    have hdr_norm : ∫ y in (-1 : ℝ)..1, ‖deriv r y‖ ^ 2 =
        ξ ^ 2 * (‖α‖ ^ 2 * Isinh + ‖β‖ ^ 2 * Icosh) := by
      have hae : (fun y ↦ ‖deriv r y‖ ^ 2) =ᵐ[volume.restrict O1]
          fun y ↦ ξ ^ 2 * ‖α * sinhMode ξ y + β * coshMode ξ y‖ ^ 2 := by
        filter_upwards [hdr_ae] with y hy
        rw [hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; rfl
      have horth' : ∫ y in (-1 : ℝ)..1, Real.sinh (ξ * y) * Real.cosh (ξ * y) = 0 := by
        simpa only [mul_comm] using integral_cosh_mul_sinh ξ
      rw [intervalIntegral_congr_ae_Ioo hae, intervalIntegral.integral_const_mul]
      congr 1
      exact integral_norm_lincomb_real α β hcs_cont hcc horth'
    let G₂ : ℝ → ℂ := fun y ↦ F₂ y + (-deriv p₁ y) + (-deriv h y)
    have hdp₁_l2 : TauCeti.IsInL2Interval (-1) 1 (deriv p₁) :=
      TauCeti.isInL2Interval_iff.2 hp₁_h1.memLp_deriv
    have hG₂_l2 : TauCeti.IsInL2Interval (-1) 1 G₂ := (hF₂.add hdp₁_l2.neg).add hdh_l2.neg
    have hG₂_norm : ∫ y in (-1 : ℝ)..1, ‖G₂ y‖ ^ 2 ≤
        3 * ((∫ y in (-1 : ℝ)..1, ‖F₂ y‖ ^ 2) + (∫ y in (-1 : ℝ)..1, ‖deriv p₁ y‖ ^ 2) +
          ∫ y in (-1 : ℝ)..1, ‖deriv h y‖ ^ 2) := by
      have hb := integral_norm_add3_le_three hF₂ hdp₁_l2.neg hdh_l2.neg
      have h1 : ∫ y in (-1 : ℝ)..1, ‖(-deriv p₁) y‖ ^ 2 =
          ∫ y in (-1 : ℝ)..1, ‖deriv p₁ y‖ ^ 2 :=
        intervalIntegral_congr_Ioo fun _ _ ↦ by simp only [Pi.neg_apply, norm_neg]
      have h2 : ∫ y in (-1 : ℝ)..1, ‖(-deriv h) y‖ ^ 2 =
          ∫ y in (-1 : ℝ)..1, ‖deriv h y‖ ^ 2 :=
        intervalIntegral_congr_Ioo fun _ _ ↦ by simp only [Pi.neg_apply, norm_neg]
      exact hb.trans_eq (by rw [h1, h2])
    have hr'_ae : deriv r =ᵐ[volume.restrict O1]
        fun y ↦ G₂ y + (deriv (deriv v₂) y - (ξ : ℂ) ^ 2 * v₂ y) := by
      filter_upwards [deriv_sub_ae_on_Ioo hp_h1 hp₁_h1, deriv_sub_ae_on_Ioo hq hh.isInH1Interval,
        heq2] with y hyr hyp hy2
      change deriv (p - p₁) y = _
      rw [hyr, Pi.sub_apply, show p = q - h from rfl, hyp, Pi.sub_apply]
      simp only [G₂]; linear_combination hy2
    have htest_mode : ∀ m : ℝ → ℂ, ContDiff ℝ 2 m →
        (∀ y, deriv (deriv m) y = (ξ : ℂ) ^ 2 * m y) →
        ∫ y in (-1 : ℝ)..1, deriv r y * m y = ∫ y in (-1 : ℝ)..1, G₂ y * m y := by
      intro m hm_cd hm_d2
      have hm_l2 : TauCeti.IsInL2Interval (-1) 1 m :=
        (isInH2Interval_of_contDiff hm_cd).1.isInL2Interval
      have hae : (fun y ↦ deriv r y * m y) =ᵐ[volume.restrict O1]
          fun y ↦ G₂ y * m y - (-deriv (deriv v₂) y + (ξ : ℂ) ^ 2 * v₂ y) * m y := by
        filter_upwards [hr'_ae] with y hy; rw [hy]; ring
      have hi_m2 : IntervalIntegrable
          (fun y ↦ (-deriv (deriv v₂) y + (ξ : ℂ) ^ 2 * v₂ y) * m y) volume (-1) 1 :=
        intervalIntegrable_mul_of_isInL2
          (hv₂.isInL2Interval_deriv2.neg.add (hv₂.1.isInL2Interval.const_smul ((ξ : ℂ) ^ 2))) hm_l2
      rw [intervalIntegral_congr_ae_Ioo hae, intervalIntegral.integral_sub
        (intervalIntegrable_mul_of_isInL2 hG₂_l2 hm_l2) hi_m2,
        mode_ibp_vanish hv₂_h2z hm_cd hm_d2, sub_zero]
    have nG2 : 0 ≤ ∫ y in (-1 : ℝ)..1, ‖G₂ y‖ ^ 2 :=
      intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _
    have hβ_bound := modeStokes_beta_bound hG₂_l2 hdr_ae
      (htest_mode (coshMode ξ) ((contDiff_coshMode ξ).of_le le_top) (deriv2_coshMode ξ))
    have np1_0 : 0 ≤ ξ ^ 2 * ∫ y in (-1 : ℝ)..1, ‖p₁ y‖ ^ 2 :=
      mul_nonneg (sq_nonneg ξ)
        (intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _)
    have nh0 : 0 ≤ ξ ^ 2 * ∫ y in (-1 : ℝ)..1, ‖h y‖ ^ 2 :=
      mul_nonneg (sq_nonneg ξ)
        (intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _)
    have hα_bound : ‖α‖ ^ 2 * ξ ^ 2 * Icosh ≤
        4 * (∫ y in (-1 : ℝ)..1, ‖G₂ y‖ ^ 2) +
          1944 * ((∫ y in (-1 : ℝ)..1, ‖F₁ y‖ ^ 2) + ξ ^ 2 * (∫ y in (-1 : ℝ)..1, ‖p₁ y‖ ^ 2) +
            ξ ^ 2 * ∫ y in (-1 : ℝ)..1, ‖h y‖ ^ 2) := by
      rcases le_or_gt 1 |ξ| with hξ_ge | hξ_lt
      · have hla := large_freq_alpha_bound hξ hξ_ge hG₂_l2 hdr_ae
          (htest_mode (sinhMode ξ) ((contDiff_sinhMode ξ).of_le le_top) (deriv2_sinhMode ξ))
        linear_combination hla + 1944 * (nF1 + np1_0 + nh0)
      · have hsm := small_freq_alpha_bound hξ hξ_lt hF₁ hh_l2 hv₁ hv₁0 hv₁1 hv₁_int
          hp₁_h1.isInL2Interval heq1 hr_eq
        linear_combination hsm + 4 * nG2
    have hip₁0 := integrable_norm_sq_of_isInL2 hp₁_h1.isInL2Interval
    have hip₁1 := integrable_norm_sq_of_isInL2 hdp₁_l2
    have hr_total : ξ ^ 2 * (∫ y in (-1 : ℝ)..1, ‖r y‖ ^ 2) +
        ∫ y in (-1 : ℝ)..1, ‖deriv r y‖ ^ 2 ≤
        2 * (‖α‖ ^ 2 * ξ ^ 2 * Icosh + ‖β‖ ^ 2 * ξ ^ 2 * Icosh) := by
      rw [hr_norm, hdr_norm]
      have hm1 := mul_le_mul_of_nonneg_left hIsinh_le_Icosh (by positivity : 0 ≤ ‖α‖ ^ 2 * ξ ^ 2)
      have hm2 := mul_le_mul_of_nonneg_left hIsinh_le_Icosh (by positivity : 0 ≤ ‖β‖ ^ 2 * ξ ^ 2)
      linarith
    rw [intervalIntegral.integral_add hip₁1 (hip₁0.const_mul (ξ ^ 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add hiF₁ hiF₂] at hp₁_est
    have hq_val : ∫ y in (-1 : ℝ)..1, ‖q y‖ ^ 2 ≤
        3 * ((∫ y in (-1 : ℝ)..1, ‖p₁ y‖ ^ 2) + (∫ y in (-1 : ℝ)..1, ‖r y‖ ^ 2) +
          ∫ y in (-1 : ℝ)..1, ‖h y‖ ^ 2) := by
      have hb := integral_norm_add3_le_three hp₁_h1.isInL2Interval hr_h1.isInL2Interval hh_l2
      rwa [show ∫ y in (-1 : ℝ)..1, ‖p₁ y + r y + h y‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖q y‖ ^ 2 from
        intervalIntegral_congr_Ioo fun y _ ↦ by
          congr 2; change p₁ y + (q y - h y - p₁ y) + h y = q y; ring] at hb
    have hdq_val : ∫ y in (-1 : ℝ)..1, ‖deriv q y‖ ^ 2 ≤
        3 * ((∫ y in (-1 : ℝ)..1, ‖deriv p₁ y‖ ^ 2) + (∫ y in (-1 : ℝ)..1, ‖deriv r y‖ ^ 2) +
          ∫ y in (-1 : ℝ)..1, ‖deriv h y‖ ^ 2) := by
      have hb := integral_norm_add3_le_three hdp₁_l2
        (TauCeti.isInL2Interval_iff.2 hr_h1.memLp_deriv) hdh_l2
      have hae : (fun y ↦ ‖deriv p₁ y + deriv r y + deriv h y‖ ^ 2) =ᵐ[volume.restrict O1]
          fun y ↦ ‖deriv q y‖ ^ 2 := by
        filter_upwards [deriv_sub_ae_on_Ioo hp_h1 hp₁_h1,
          deriv_sub_ae_on_Ioo hq hh.isInH1Interval] with y hyr hyp
        congr 2
        change deriv (p - p₁) y = _ at hyr; change deriv (q - h) y = _ at hyp
        rw [Pi.sub_apply] at hyr hyp; linear_combination hyr + hyp
      rwa [intervalIntegral_congr_ae_Ioo hae] at hb
    have hen_v₁ : (∫ y in (-1 : ℝ)..1, ‖deriv (deriv v₁) y‖ ^ 2) +
        2 * ξ ^ 2 * (∫ y in (-1 : ℝ)..1, ‖deriv v₁ y‖ ^ 2) +
        ξ ^ 4 * (∫ y in (-1 : ℝ)..1, ‖v₁ y‖ ^ 2) ≤
        2 * ((∫ y in (-1 : ℝ)..1, ‖F₁ y‖ ^ 2) + ξ ^ 2 * ∫ y in (-1 : ℝ)..1, ‖q y‖ ^ 2) := by
      have hid1 := helmholtz_energy_identity hv₁ hv₁0 hv₁1
        (f := fun y ↦ F₁ y - Complex.I * (ξ : ℂ) * q y)
        (by filter_upwards [heq1] with y hy; linear_combination hy)
      rw [intervalIntegral.integral_add (hiv₁2.add (hiv₁1.const_mul (2 * ξ ^ 2)))
        (hiv₁0.const_mul (ξ ^ 4)),
        intervalIntegral.integral_add hiv₁2 (hiv₁1.const_mul (2 * ξ ^ 2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hid1
      have hrhs1 := integral_norm_sub_le_two hF₁
        (hq.isInL2Interval.const_smul (Complex.I * (ξ : ℂ)))
      have hnq : ∫ y in (-1 : ℝ)..1, ‖((Complex.I * (ξ : ℂ)) • q) y‖ ^ 2 =
          ξ ^ 2 * ∫ y in (-1 : ℝ)..1, ‖q y‖ ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral_congr_Ioo fun y _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hrhs1' : ∫ y in (-1 : ℝ)..1, ‖F₁ y - Complex.I * (ξ : ℂ) * q y‖ ^ 2 ≤
          2 * ((∫ y in (-1 : ℝ)..1, ‖F₁ y‖ ^ 2) + ξ ^ 2 * ∫ y in (-1 : ℝ)..1, ‖q y‖ ^ 2) :=
        hrhs1.trans_eq (by rw [hnq])
      linear_combination hid1 + hrhs1'
    have hen_v₂ : (∫ y in (-1 : ℝ)..1, ‖deriv (deriv v₂) y‖ ^ 2) +
        2 * ξ ^ 2 * (∫ y in (-1 : ℝ)..1, ‖deriv v₂ y‖ ^ 2) +
        ξ ^ 4 * (∫ y in (-1 : ℝ)..1, ‖v₂ y‖ ^ 2) ≤
        2 * ((∫ y in (-1 : ℝ)..1, ‖F₂ y‖ ^ 2) + ∫ y in (-1 : ℝ)..1, ‖deriv q y‖ ^ 2) := by
      have hid2 := helmholtz_energy_identity hv₂ hv₂0 hv₂1 (f := fun y ↦ F₂ y - deriv q y)
        (by filter_upwards [heq2] with y hy; linear_combination hy)
      rw [intervalIntegral.integral_add (hiv₂2.add (hiv₂1.const_mul (2 * ξ ^ 2)))
        (hiv₂0.const_mul (ξ ^ 4)),
        intervalIntegral.integral_add hiv₂2 (hiv₂1.const_mul (2 * ξ ^ 2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hid2
      linarith [integral_norm_sub_le_two hF₂ hdq_l2]
    have ndv1 : 0 ≤ ξ ^ 2 * ∫ y in (-1 : ℝ)..1, ‖deriv v₁ y‖ ^ 2 :=
      mul_nonneg (sq_nonneg ξ)
        (intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _)
    have ndv2 : 0 ≤ ξ ^ 2 * ∫ y in (-1 : ℝ)..1, ‖deriv v₂ y‖ ^ 2 :=
      mul_nonneg (sq_nonneg ξ)
        (intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _)
    have np1_1 : 0 ≤ ∫ y in (-1 : ℝ)..1, ‖deriv p₁ y‖ ^ 2 :=
      intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _
    have hξq_val : ξ ^ 2 * (∫ y in (-1 : ℝ)..1, ‖q y‖ ^ 2) ≤
        3 * (ξ ^ 2 * (∫ y in (-1 : ℝ)..1, ‖p₁ y‖ ^ 2) +
          ξ ^ 2 * (∫ y in (-1 : ℝ)..1, ‖r y‖ ^ 2) +
          ξ ^ 2 * ∫ y in (-1 : ℝ)..1, ‖h y‖ ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hq_val (sq_nonneg ξ)
      linear_combination hm
    linear_combination hen_v₁ + hen_v₂ + 3 * hξq_val + 3 * hdq_val + 9 * hr_total +
      18 * hα_bound + 18 * hβ_bound + 90 * hG₂_norm + 35001 * hp₁_est +
      ndv1 + ndv2 + 34722 * np1_1 +
      4 * nF1 + 34726 * nF2 + 104721 * ndh + 69999 * nh0

private lemma isModeStokesSol_sub {ξ : ℝ} {F₁ F₂ h v₁ v₂ q v₁' v₂' q' : ℝ → ℂ}
    (hs : IsModeStokesSol ξ F₁ F₂ h v₁ v₂ q)
    (hs' : IsModeStokesSol ξ F₁ F₂ h v₁' v₂' q') :
    IsModeStokesSol ξ 0 0 0 (v₁ - v₁') (v₂ - v₂') (q - q') := by
  obtain ⟨hv₁, hv₁0, hv₁1, hv₂, hv₂0, hv₂1, hq, heq1, heq2, hdiv⟩ := hs
  obtain ⟨hv₁', hv₁0', hv₁1', hv₂', hv₂0', hv₂1', hq', heq1', heq2', hdiv'⟩ := hs'
  have hd2_1 : deriv (deriv (v₁ - v₁')) =ᵐ[volume.restrict O1]
      deriv (deriv v₁) - deriv (deriv v₁') := by
    have h1 := deriv_sub_ae_on_Ioo hv₁.2 hv₁'.2
    have hcongr : EqOn (derivWithin (v₁ - v₁') I1) (derivWithin v₁ I1 - derivWithin v₁' I1) I1 :=
      fun t ht ↦ ((hv₁.hasDerivWithinAt ht).sub (hv₁'.hasDerivWithinAt ht)).derivWithin
        (uniqueDiffOn_Icc (by norm_num) t ht)
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at h1 ⊢
    filter_upwards [h1] with y hy hyO
    have hloc : derivWithin (v₁ - v₁') I1 =ᶠ[𝓝 y] derivWithin v₁ I1 - derivWithin v₁' I1 :=
      Filter.eventually_of_mem (Ioo_mem_nhds hyO.1 hyO.2) fun t ht ↦
        hcongr (Ioo_subset_Icc_self ht)
    rw [← deriv_derivWithin_I1_eq_deriv2_of_mem hyO, Filter.EventuallyEq.deriv_eq hloc, hy hyO,
      Pi.sub_apply, deriv_derivWithin_I1_eq_deriv2_of_mem hyO,
      deriv_derivWithin_I1_eq_deriv2_of_mem hyO, Pi.sub_apply]
  have hd2_2 : deriv (deriv (v₂ - v₂')) =ᵐ[volume.restrict O1]
      deriv (deriv v₂) - deriv (deriv v₂') := by
    have h1 := deriv_sub_ae_on_Ioo hv₂.2 hv₂'.2
    have hcongr : EqOn (derivWithin (v₂ - v₂') I1) (derivWithin v₂ I1 - derivWithin v₂' I1) I1 :=
      fun t ht ↦ ((hv₂.hasDerivWithinAt ht).sub (hv₂'.hasDerivWithinAt ht)).derivWithin
        (uniqueDiffOn_Icc (by norm_num) t ht)
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at h1 ⊢
    filter_upwards [h1] with y hy hyO
    have hloc : derivWithin (v₂ - v₂') I1 =ᶠ[𝓝 y] derivWithin v₂ I1 - derivWithin v₂' I1 :=
      Filter.eventually_of_mem (Ioo_mem_nhds hyO.1 hyO.2) fun t ht ↦
        hcongr (Ioo_subset_Icc_self ht)
    rw [← deriv_derivWithin_I1_eq_deriv2_of_mem hyO, Filter.EventuallyEq.deriv_eq hloc, hy hyO,
      Pi.sub_apply, deriv_derivWithin_I1_eq_deriv2_of_mem hyO,
      deriv_derivWithin_I1_eq_deriv2_of_mem hyO, Pi.sub_apply]
  refine ⟨hv₁.sub hv₁', by simp [hv₁0, hv₁0'], by simp [hv₁1, hv₁1'],
    hv₂.sub hv₂', by simp [hv₂0, hv₂0'], by simp [hv₂1, hv₂1'], hq.sub hq', ?_, ?_, ?_⟩
  · filter_upwards [hd2_1, heq1, heq1'] with y hy h1 h2
    rw [hy, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.zero_apply]
    linear_combination h1 - h2
  · filter_upwards [hd2_2, deriv_sub_ae_on_Ioo hq hq', heq2, heq2'] with y hy1 hy2 h1 h2
    rw [hy1, hy2, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.zero_apply]
    linear_combination h1 - h2
  · filter_upwards [deriv_sub_ae_on_Ioo hv₂.1 hv₂'.1, hdiv, hdiv'] with y hy h1 h2
    rw [hy, Pi.sub_apply, Pi.sub_apply, Pi.zero_apply]
    linear_combination h1 - h2

private lemma eq_zero_on_I1_of_deriv_norm_sq_zero {u : ℝ → ℂ}
    (hu : TauCeti.IsInH1Interval (-1) 1 u) (hu_base : u (-1) = 0)
    (hd0 : ∫ y in (-1 : ℝ)..1, ‖deriv u y‖ ^ 2 = 0) : EqOn u 0 I1 := by
  have hdu_l2 : TauCeti.IsInL2Interval (-1) 1 (deriv u) :=
    TauCeti.isInL2Interval_iff.2 hu.memLp_deriv
  have hto0 : toL2O1 hdu_l2 = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, toL2O1_norm_sq, hd0]
  have hdu_ae : deriv u =ᵐ[volume.restrict O1] 0 := by
    filter_upwards [toL2O1_coeFn hdu_l2, MeasureTheory.Lp.coeFn_zero ℂ 2 (volume.restrict O1)]
      with y h1 h2
    rw [← h1, hto0, h2]
  intro y hy
  have hint := hu.integral_deriv_eq_sub ⟨le_rfl, neg_one_le_one⟩ hy
  have hi0 : ∫ s in (-1 : ℝ)..y, deriv u s = 0 := by
    rw [intervalIntegral.integral_of_le hy.1, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_right hy.2) hdu_ae)).trans (MeasureTheory.integral_zero _ _)
  rw [hi0, hu_base, eq_comm, sub_eq_zero] at hint
  exact hint

private lemma eq_zero_on_I1_of_norm_sq_zero {u : ℝ → ℂ} (hcu : ContinuousOn u I1)
    (hu0 : ∫ y in (-1 : ℝ)..1, ‖u y‖ ^ 2 = 0) : EqOn u 0 I1 := by
  have hul2 := TauCeti.isInL2Interval_of_continuousOn hcu
  have hto0 : toL2O1 hul2 = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, toL2O1_norm_sq, hu0]
  have hae : u =ᵐ[volume.restrict O1] 0 := by
    filter_upwards [toL2O1_coeFn hul2, MeasureTheory.Lp.coeFn_zero ℂ 2 (volume.restrict O1)]
      with y h1 h2
    rw [← h1, hto0, h2]
  exact eqOn_I1_of_continuousOn_ae_Ioo hcu continuousOn_const hae

/-- Uniqueness on `[-1, 1]` of 1D Fourier-mode channel Stokes solutions for `ξ ≠ 0`. -/
theorem modeStokesSol_unique_ne_zero {ξ : ℝ} (hξ : ξ ≠ 0) {F₁ F₂ h v₁ v₂ q v₁' v₂' q' : ℝ → ℂ}
    (hsol : IsModeStokesSol ξ F₁ F₂ h v₁ v₂ q)
    (hsol' : IsModeStokesSol ξ F₁ F₂ h v₁' v₂' q') :
    EqOn v₁ v₁' (Set.Icc (-1 : ℝ) 1) ∧ EqOn v₂ v₂' (Set.Icc (-1 : ℝ) 1) ∧
      EqOn q q' (Set.Icc (-1 : ℝ) 1) := by
  obtain ⟨C, _, hC⟩ := modeStokes_apriori_estimate
  have hsub := isModeStokesSol_sub hsol hsol'
  have hest := hC ξ (TauCeti.isInL2Interval_zero (-1) 1) (TauCeti.isInL2Interval_zero (-1) 1)
    (TauCeti.isInH1ZeroInterval_zero (-1) 1) intervalIntegral.integral_zero hsub
  have hrhs0 : ∫ y in (-1 : ℝ)..1, (‖(0 : ℝ → ℂ) y‖ ^ 2 + ‖(0 : ℝ → ℂ) y‖ ^ 2 +
      ‖deriv (0 : ℝ → ℂ) y‖ ^ 2 + ξ ^ 2 * ‖(0 : ℝ → ℂ) y‖ ^ 2) = 0 := by simp
  rw [hrhs0, mul_zero, modeStokes_lhs_split ξ hsub.1 hsub.2.2.2.1 hsub.2.2.2.2.2.2.1] at hest
  have h00 : 0 ≤ ∫ y in (-1 : ℝ)..1, ‖deriv (deriv (v₁ - v₁')) y‖ ^ 2 :=
    intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _
  have h01 : 0 ≤ ξ ^ 2 * ∫ y in (-1 : ℝ)..1, ‖deriv (v₁ - v₁') y‖ ^ 2 :=
    mul_nonneg (sq_nonneg ξ) (intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _)
  have h02 : 0 ≤ ξ ^ 4 * ∫ y in (-1 : ℝ)..1, ‖(v₁ - v₁') y‖ ^ 2 :=
    mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _)
  have h03 : 0 ≤ ∫ y in (-1 : ℝ)..1, ‖deriv (deriv (v₂ - v₂')) y‖ ^ 2 :=
    intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _
  have h04 : 0 ≤ ξ ^ 2 * ∫ y in (-1 : ℝ)..1, ‖deriv (v₂ - v₂') y‖ ^ 2 :=
    mul_nonneg (sq_nonneg ξ) (intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _)
  have h05 : 0 ≤ ξ ^ 4 * ∫ y in (-1 : ℝ)..1, ‖(v₂ - v₂') y‖ ^ 2 :=
    mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _)
  have h06 : 0 ≤ ξ ^ 2 * ∫ y in (-1 : ℝ)..1, ‖(q - q') y‖ ^ 2 :=
    mul_nonneg (sq_nonneg ξ) (intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _)
  have h07 : 0 ≤ ∫ y in (-1 : ℝ)..1, ‖deriv (q - q') y‖ ^ 2 :=
    intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _
  have hξ2 : 0 < ξ ^ 2 := sq_pos_of_ne_zero hξ
  have hξ4 : 0 < ξ ^ 4 := by positivity
  have hv1_0 : ∫ y in (-1 : ℝ)..1, ‖(v₁ - v₁') y‖ ^ 2 = 0 := by nlinarith
  have hv2_0 : ∫ y in (-1 : ℝ)..1, ‖(v₂ - v₂') y‖ ^ 2 = 0 := by nlinarith
  have hq_0 : ∫ y in (-1 : ℝ)..1, ‖(q - q') y‖ ^ 2 = 0 := by nlinarith
  exact ⟨fun y hy ↦ sub_eq_zero.1 (eq_zero_on_I1_of_norm_sq_zero hsub.1.1.continuousOn hv1_0 hy),
    fun y hy ↦ sub_eq_zero.1
      (eq_zero_on_I1_of_norm_sq_zero hsub.2.2.2.1.1.continuousOn hv2_0 hy),
    fun y hy ↦ sub_eq_zero.1
      (eq_zero_on_I1_of_norm_sq_zero hsub.2.2.2.2.2.2.1.continuousOn hq_0 hy)⟩

/-- Uniqueness on `[-1, 1]` of 1D Fourier-mode channel Stokes solutions at `ξ = 0` under zero-mean
pressure normalization `∫_{-1}^1 q = ∫_{-1}^1 q' = 0`. -/
theorem modeStokesSol_unique_zero {F₁ F₂ h v₁ v₂ q v₁' v₂' q' : ℝ → ℂ}
    (hsol : IsModeStokesSol 0 F₁ F₂ h v₁ v₂ q)
    (hsol' : IsModeStokesSol 0 F₁ F₂ h v₁' v₂' q')
    (hq_mean : ∫ y in (-1 : ℝ)..1, q y = 0)
    (hq'_mean : ∫ y in (-1 : ℝ)..1, q' y = 0) :
    EqOn v₁ v₁' (Set.Icc (-1 : ℝ) 1) ∧ EqOn v₂ v₂' (Set.Icc (-1 : ℝ) 1) ∧
      EqOn q q' (Set.Icc (-1 : ℝ) 1) := by
  have hsub := isModeStokesSol_sub hsol hsol'
  obtain ⟨hv₁, hv₁0, hv₁1, hv₂, hv₂0, hv₂1, hq, heq1, heq2, hdiv⟩ := hsub
  have hd0 : deriv (0 : ℝ → ℂ) = 0 := funext fun x ↦ deriv_const x (0 : ℂ)
  have hv1_eq : EqOn (v₁ - v₁') 0 I1 :=
    helmholtz_unique_on_Icc 0 hv₁ hv₁0 hv₁1 isInH2Interval_zero rfl rfl
      (by
        filter_upwards [heq1] with y hy
        simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_mul, mul_zero, add_zero, Pi.zero_apply] at hy ⊢
        exact hy)
      (Eventually.of_forall fun _ ↦ by simp [hd0])
  have hv2_d0 : ∫ y in (-1 : ℝ)..1, ‖deriv (v₂ - v₂') y‖ ^ 2 = 0 := by
    have hae : (fun y ↦ ‖deriv (v₂ - v₂') y‖ ^ 2) =ᵐ[volume.restrict O1] 0 := by
      filter_upwards [hdiv] with y hy
      have hd : deriv (v₂ - v₂') y = 0 := by simpa using hy
      simp [hd]
    rw [intervalIntegral_congr_ae_Ioo hae]; exact intervalIntegral.integral_zero
  have hv2_eq : EqOn (v₂ - v₂') 0 I1 :=
    eq_zero_on_I1_of_deriv_norm_sq_zero hv₂.1 hv₂0 hv2_d0
  have hddv2_ae : deriv (deriv (v₂ - v₂')) =ᵐ[volume.restrict O1] 0 := by
    have hloc : derivWithin (v₂ - v₂') I1 =ᵐ[volume.restrict O1] 0 := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun y hy ↦ by
        have heq_nhds : v₂ - v₂' =ᶠ[𝓝 y] 0 :=
          Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
            hv2_eq (Ioo_subset_Icc_self ht)
        rw [derivWithin_I1_eq_deriv_of_mem hy, heq_nhds.deriv_eq]
        change deriv (fun _ : ℝ ↦ (0 : ℂ)) y = 0; rw [deriv_const]
    have hdd : deriv (derivWithin (v₂ - v₂') I1) =ᵐ[volume.restrict O1] 0 := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun y hy ↦ by
        have hloc' : derivWithin (v₂ - v₂') I1 =ᶠ[𝓝 y] 0 :=
          Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦ by
            have heq_nhds : v₂ - v₂' =ᶠ[𝓝 t] 0 :=
              Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
                hv2_eq (Ioo_subset_Icc_self hs)
            rw [derivWithin_I1_eq_deriv_of_mem ht, heq_nhds.deriv_eq]
            change deriv (fun _ : ℝ ↦ (0 : ℂ)) t = 0; rw [deriv_const]
        rw [hloc'.deriv_eq]
        change deriv (fun _ : ℝ ↦ (0 : ℂ)) y = 0; rw [deriv_const]
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hdd ⊢
    filter_upwards [hdd] with y hy hyO
    rw [← deriv_derivWithin_I1_eq_deriv2_of_mem hyO]; exact hy hyO
  have hdq0 : ∫ y in (-1 : ℝ)..1, ‖deriv (q - q') y‖ ^ 2 = 0 := by
    have hae : (fun y ↦ ‖deriv (q - q') y‖ ^ 2) =ᵐ[volume.restrict O1] 0 := by
      filter_upwards [heq2, hddv2_ae] with y hy2 hdd
      have hq0 : deriv (q - q') y = 0 := by
        simp only [Pi.zero_apply] at hdd
        simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_mul, hdd, neg_zero, zero_add, Pi.zero_apply] at hy2
        exact hy2
      simp [hq0]
    rw [intervalIntegral_congr_ae_Ioo hae]; exact intervalIntegral.integral_zero
  have hdq_ae : deriv (q - q') =ᵐ[volume.restrict O1] 0 := by
    have hdql2 := TauCeti.isInL2Interval_iff.2 hq.memLp_deriv
    have hto0 : toL2O1 hdql2 = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff, toL2O1_norm_sq, hdq0]
    filter_upwards [toL2O1_coeFn hdql2, MeasureTheory.Lp.coeFn_zero ℂ 2 (volume.restrict O1)]
      with y h1 h2
    rw [← h1, hto0, h2]
  have hq_const : ∀ y ∈ I1, (q - q') y = (q - q') (-1) := fun y hy ↦ by
    have hint := hq.integral_deriv_eq_sub ⟨le_rfl, neg_one_le_one⟩ hy
    have hi0 : ∫ s in (-1 : ℝ)..y, deriv (q - q') s = 0 := by
      rw [intervalIntegral.integral_of_le hy.1, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo_right hy.2) hdq_ae)).trans (MeasureTheory.integral_zero _ _)
    rw [hi0, eq_comm, sub_eq_zero] at hint
    exact hint
  have hq_base0 : (q - q') (-1) = 0 := by
    have hmean0 : ∫ y in (-1 : ℝ)..1, (q - q') y = 0 := by
      rw [show (fun y ↦ (q - q') y) = fun y ↦ q y - q' y from rfl,
        intervalIntegral.integral_sub (hsol.2.2.2.2.2.2.1.isInL2Interval.intervalIntegrable
          neg_one_le_one)
          (hsol'.2.2.2.2.2.2.1.isInL2Interval.intervalIntegrable neg_one_le_one),
        hq_mean, hq'_mean, sub_zero]
    rw [intervalIntegral_congr_Ioo fun y hy ↦ hq_const y (Ioo_subset_Icc_self hy),
      intervalIntegral.integral_const,
      show (1 - (-1 : ℝ)) • (q - q') (-1) = (2 : ℂ) * (q - q') (-1) from by
        rw [Complex.real_smul]; norm_num] at hmean0
    exact (mul_eq_zero.1 hmean0).resolve_left (by norm_num)
  exact ⟨fun y hy ↦ sub_eq_zero.1 (hv1_eq hy), fun y hy ↦ sub_eq_zero.1 (hv2_eq hy),
    fun y hy ↦ sub_eq_zero.1 ((hq_const y hy).trans hq_base0)⟩

end EstimateAndUniqueness

end TauCeti.PDE.ChannelStokes
