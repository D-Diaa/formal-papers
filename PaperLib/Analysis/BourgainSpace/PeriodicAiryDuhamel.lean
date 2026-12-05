/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PaperLib.Analysis.BourgainSpace.PeriodicAiryLinear

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Periodic Airy Duhamel Estimate in Bourgain Spaces

This module develops the Duhamel Airy integral operator and its universal Bourgain-space estimate
$Z^s_{\alpha, L} \to Y^s_{\alpha, L}$ via the Colliander--Keel--Staffilani--Takaoka--Tao
low/high-modulation decomposition, using the canonical smooth compactly supported temporal cutoff
`MeasureTheory.etaCutoff` from `PeriodicAiryLinear`:

* `MeasureTheory.duhamelKernel`: the oscillatory Duhamel kernel
  $K(\sigma, t) = \int_0^t e^{i t' \sigma}\,dt' = (e^{i t \sigma} - 1)/(i \sigma)$ for
  $\sigma \ne 0$ and $K(0, t) = t$.
* `MeasureTheory.cutoffDuhamelCLM`: the bounded linear operator
  $g \mapsto \eta(t) \int_0^t S_{\alpha, L}(t - t') g(t')\,dt' \in Y^s_{\alpha, L}$.
* `MeasureTheory.exists_duhamel_airy_bound`: universal operator norm bound
  $\|\eta(t) \int_0^t S_{\alpha, L}(t - t') g(t')\,dt'\|_{Y^s_{\alpha, L}} \le
  C \|g\|_{Z^s_{\alpha, L}}$ independent of $\alpha, L, s$.
* Exact time-slice Fourier coefficient, vanishing at $t = 0$, time-domain integral representation,
  zero-mean preservation, and real-valuedness preservation.

## Main declarations

* `MeasureTheory.duhamelKernel`, `MeasureTheory.duhamelKernel_def`,
  `MeasureTheory.duhamelKernel_apply`, `MeasureTheory.duhamelKernel_zero_right`,
  `MeasureTheory.duhamelKernel_eq_intervalIntegral`, `MeasureTheory.duhamelKernel_eq_tsum`.
* `MeasureTheory.cutoffDuhamelCLM`, `MeasureTheory.exists_duhamel_airy_bound`,
  `MeasureTheory.evalTimeAt_cutoffDuhamelCLM_coeff`,
  `MeasureTheory.evalTimeAt_cutoffDuhamelCLM_zero`,
  `MeasureTheory.evalTimeAt_cutoffDuhamelCLM_eq_integral`,
  `MeasureTheory.hasZeroMean_cutoffDuhamelCLM`,
  `MeasureTheory.isRealValued_cutoffDuhamelCLM`.
-/

public section

noncomputable section

namespace MeasureTheory

open Complex Filter Real Set Topology
open scoped ENNReal FourierTransform

/-! ### Private Helpers -/

private def sobWeight (L s : ℝ) (k : ℤ) : ℝ :=
  (2 * Real.pi * posScale L) ^ (-(1 / 2 : ℝ)) * scaledFreqWeight L s k

private theorem sobWeight_pos (L s : ℝ) (k : ℤ) : 0 < sobWeight L s k :=
  mul_pos (Real.rpow_pos_of_pos (by positivity [posScale_pos L]) _) (scaledFreqWeight_pos L s k)

private theorem sobWeight_nonneg (L s : ℝ) (k : ℤ) : 0 ≤ sobWeight L s k :=
  (sobWeight_pos L s k).le

private theorem norm_cexp_I_ofReal (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x

private theorem norm_cexp_I_mul (t τ : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ))‖ = 1 := by
  rw [show Complex.I * (t : ℂ) * (τ : ℂ) = Complex.I * ((t * τ : ℝ) : ℂ) by push_cast; ring]
  exact norm_cexp_I_ofReal _

private theorem enorm_ofReal_complex {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]

private theorem ofReal_two_pi_rpow_sq (L : ℝ) :
    ENNReal.ofReal ((2 * Real.pi * posScale L) ^ (-(1 / 2 : ℝ))) ^ (2 : ℝ) =
      ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ := by
  have h2pi : 0 < 2 * Real.pi * posScale L := by positivity [posScale_pos L]
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h2pi.le _) (by norm_num),
    ← Real.rpow_mul h2pi.le, show -(1 / 2 : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one]

private abbrev etaC : ℝ → ℂ := fun t ↦ (etaCutoff t : ℂ)

private def etaDecayConst : ℝ := (∫ t : ℝ, ‖etaC t‖) + (∫ t : ℝ, ‖deriv (deriv etaC) t‖) + 1

private theorem etaDecayConst_pos : 0 < etaDecayConst := by
  have h1 : 0 ≤ ∫ t : ℝ, ‖etaC t‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have h2 : 0 ≤ ∫ t : ℝ, ‖deriv (deriv etaC) t‖ := integral_nonneg fun _ ↦ norm_nonneg _
  unfold etaDecayConst; linarith

private theorem norm_fourierTime_etaC_le (τ : ℝ) :
    ‖fourierTime etaC τ‖ ≤ etaDecayConst * japBracket τ ^ (-2 : ℝ) :=
  (norm_fourierTime_le_of_contDiff_two contDiff_ofReal_etaCutoff
    hasCompactSupport_ofReal_etaCutoff τ).trans
    (mul_le_mul_of_nonneg_right (by unfold etaDecayConst; linarith) (japBracket_rpow_nonneg τ (-2)))

private theorem norm_fourierTime_etaC_le_const (τ : ℝ) : ‖fourierTime etaC τ‖ ≤ etaDecayConst :=
  (norm_fourierTime_etaC_le τ).trans (mul_le_of_le_one_right etaDecayConst_pos.le (by
    rw [Real.rpow_neg (japBracket_nonneg _), Real.rpow_two]
    exact inv_le_one_of_one_le₀ (by nlinarith [one_le_japBracket τ])))

/-! ### Duhamel Airy estimate `cutoffDuhamelCLM` -/

section DuhamelAiryEstimate

/-- Duhamel oscillatory kernel
$K(\sigma, t) = \int_0^t e^{i t' \sigma}\,dt' = (e^{i t \sigma} - 1)/(i \sigma)$ for
$\sigma \ne 0$ and $K(0, t) = t$. -/
def duhamelKernel (σ t : ℝ) : ℂ :=
  if σ = 0 then (t : ℂ) else (Complex.exp (Complex.I * ((t * σ : ℝ) : ℂ)) - 1) / (Complex.I * σ)

theorem duhamelKernel_def :
    duhamelKernel = fun σ t : ℝ ↦
      if σ = 0 then (t : ℂ)
      else (Complex.exp (Complex.I * ((t * σ : ℝ) : ℂ)) - 1) / (Complex.I * σ) := by rfl

@[grind =]
theorem duhamelKernel_apply (σ t : ℝ) :
    duhamelKernel σ t = if σ = 0 then (t : ℂ)
      else (Complex.exp (Complex.I * ((t * σ : ℝ) : ℂ)) - 1) / (Complex.I * σ) := by rfl

@[simp]
theorem duhamelKernel_zero_right (σ : ℝ) : duhamelKernel σ 0 = 0 := by simp [duhamelKernel_apply]

/-- Integral representation of the Duhamel oscillatory kernel:
$K(\sigma, t) = \int_0^t e^{i s \sigma}\,ds$. -/
theorem duhamelKernel_eq_intervalIntegral (σ t : ℝ) :
    duhamelKernel σ t = ∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * ((s * σ : ℝ) : ℂ)) := by
  by_cases hσ : σ = 0
  · subst hσ; simp [duhamelKernel_apply]
  · simp only [duhamelKernel_apply, hσ, ↓reduceIte]
    set z : ℂ := Complex.I * (σ : ℂ)
    have hz : z ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hσ)
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun x : ℝ ↦ Complex.exp (z * (x : ℂ)) / z) (Complex.exp (z * (s : ℂ))) s :=
      fun s _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ z * (x : ℂ)) z s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul z
        simpa [mul_div_cancel_right₀ _ hz] using h1.cexp.div_const z
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (z * (s : ℂ))).intervalIntegrable 0 t)
    have heq : (∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * ((s * σ : ℝ) : ℂ))) =
        ∫ s in (0 : ℝ)..t, Complex.exp (z * (s : ℂ)) :=
      intervalIntegral.integral_congr fun s _ ↦ by congr 1; dsimp only [z]; push_cast; ring
    rw [heq, hint, Complex.ofReal_zero, mul_zero, Complex.exp_zero, ← sub_div]
    congr 1; congr 1; congr 1; dsimp only [z]; push_cast; ring

/-- Power-series expansion of the Duhamel oscillatory kernel:
$K(\sigma, t) = \sum_{m=0}^\infty \frac{i^m}{(m+1)!} t^{m+1} \sigma^m$. -/
theorem duhamelKernel_eq_tsum (σ t : ℝ) :
    duhamelKernel σ t =
      ∑' m : ℕ, (Complex.I ^ m / ((m + 1).factorial : ℂ)) * (t : ℂ) ^ (m + 1) * (σ : ℂ) ^ m := by
  by_cases hσ : σ = 0
  · subst hσ; simp only [duhamelKernel_apply, ↓reduceIte]
    rw [tsum_eq_single 0 fun m hm ↦ by simp [zero_pow hm]]; simp
  · simp only [duhamelKernel_apply, hσ, ↓reduceIte]
    set z : ℂ := Complex.I * (σ : ℂ)
    have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hσ
    have hz : z ≠ 0 := mul_ne_zero Complex.I_ne_zero hσC
    have hexp : Complex.exp (z * (t : ℂ)) = ∑' n : ℕ, (z * (t : ℂ)) ^ n / (n.factorial : ℂ) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    rw [show Complex.I * ((t * σ : ℝ) : ℂ) = z * (t : ℂ) by dsimp only [z]; push_cast; ring, hexp,
      (NormedSpace.expSeries_div_summable (z * (t : ℂ))).tsum_eq_zero_add]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_sub_cancel_left]
    rw [← tsum_div_const]; refine tsum_congr fun m ↦ ?_
    rw [mul_pow, pow_succ z m]; dsimp only [z]; rw [mul_pow]
    have hfac : ((m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    field_simp [hz, hσC, Complex.I_ne_zero, hfac]

private def lowMod (α L : ℝ) (k : ℤ) : Set ℝ := {τ : ℝ | |airyMod α L k τ| ≤ 1}

private def highMod (α L : ℝ) (k : ℤ) : Set ℝ := {τ : ℝ | 1 < |airyMod α L k τ|}

private theorem measurableSet_lowMod (α L : ℝ) (k : ℤ) : MeasurableSet (lowMod α L k) :=
  (isClosed_le (continuous_airyMod α L k).abs continuous_const).measurableSet

private theorem measurableSet_highMod (α L : ℝ) (k : ℤ) : MeasurableSet (highMod α L k) :=
  (isOpen_lt continuous_const (continuous_airyMod α L k).abs).measurableSet

private theorem highMod_eq_compl_lowMod (α L : ℝ) (k : ℤ) : highMod α L k = (lowMod α L k)ᶜ := by
  ext τ; simp [highMod, lowMod]

private theorem integrable_inv_japBracket_norm {α L s : ℝ} (g : PeriodicZ α L s) (k : ℤ) :
    Integrable (fun τ : ℝ ↦ (japBracket (airyMod α L k τ))⁻¹ * ‖g.fourier k τ‖) volume := by
  have h1 : Integrable (fun τ : ℝ ↦
      (sobWeight L s k * (japBracket (airyMod α L k τ))⁻¹ : ℝ) • g.fourier k τ) volume :=
    (L1.integrable_coeFn (g.toL2L1 k)).congr
      ((g.compat k).mono fun τ hτ ↦ by simpa only [sobWeight] using hτ)
  have h2 : Integrable (fun τ : ℝ ↦ (japBracket (airyMod α L k τ))⁻¹ • g.fourier k τ) volume :=
    (h1.smul (sobWeight L s k)⁻¹).congr (.of_forall fun τ ↦ by
      simp only [Pi.smul_apply, smul_smul, ← mul_assoc,
        inv_mul_cancel₀ (sobWeight_pos L s k).ne', one_mul])
  exact h2.norm.congr (.of_forall fun τ ↦ by
    dsimp only; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (japBracket_nonneg _))])

private theorem integral_inv_japBracket_norm_eq {α L s : ℝ} (g : PeriodicZ α L s) (k : ℤ) :
    sobWeight L s k * ∫ τ : ℝ, (japBracket (airyMod α L k τ))⁻¹ * ‖g.fourier k τ‖ =
      ‖g.toL2L1 k‖ := by
  have h1 := Lp.norm_def (g.toL2L1 k)
  rw [eLpNorm_congr_ae (g.compat k),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal one_ne_zero ENNReal.one_ne_top
      ((Lp.aestronglyMeasurable (g.toL2L1 k)).congr (g.compat k)),
    ENNReal.toReal_one, show (1 / 1 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at h1
  simp_rw [ENNReal.rpow_one] at h1
  rw [h1, ← integral_const_mul, integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun _ ↦ mul_nonneg (sobWeight_nonneg L s k)
      (mul_nonneg (inv_nonneg.2 (japBracket_nonneg _)) (norm_nonneg _)))
    ((integrable_inv_japBracket_norm g k).const_mul _).aestronglyMeasurable]
  congr 1; refine lintegral_congr fun τ ↦ ?_
  rw [ENNReal.ofReal_mul (sobWeight_nonneg L s k),
    ENNReal.ofReal_mul (inv_nonneg.2 (japBracket_nonneg _)), ofReal_norm, ← mul_assoc,
    ← ENNReal.ofReal_mul (sobWeight_nonneg L s k), eNorm_smul]
  unfold sobWeight
  rw [Real.eNorm_of_nonneg (mul_nonneg (mul_nonneg
    (Real.rpow_nonneg (by positivity [posScale_pos L]) _) (scaledFreqWeight_nonneg L s k))
    (inv_nonneg.2 (japBracket_nonneg _)))]

private theorem one_le_sqrt_two_inv_japBracket {σ : ℝ} (hσ : |σ| ≤ 1) :
    (1 : ℝ) ≤ Real.sqrt 2 * (japBracket σ)⁻¹ := by
  rw [← div_eq_mul_inv, one_le_div (japBracket_pos σ), japBracket_apply]
  refine Real.sqrt_le_sqrt ?_; rw [← sq_abs]; nlinarith [abs_nonneg σ]

private theorem inv_abs_le_sqrt_two_inv_japBracket {σ : ℝ} (hσ : 1 < |σ|) :
    |σ|⁻¹ ≤ Real.sqrt 2 * (japBracket σ)⁻¹ := by
  have hsq : japBracket σ ≤ Real.sqrt 2 * |σ| := by
    rw [japBracket_apply, ← Real.sqrt_sq (abs_nonneg σ), ← Real.sqrt_mul zero_le_two, sq_abs]
    refine Real.sqrt_le_sqrt ?_; rw [← sq_abs]; nlinarith
  rw [← div_eq_mul_inv, le_div_iff₀ (japBracket_pos σ), inv_mul_le_iff₀ (zero_lt_one.trans hσ),
    mul_comm]; exact hsq

private theorem integrableOn_fourier_lowMod {α L s : ℝ} (g : PeriodicZ α L s) (k : ℤ) :
    IntegrableOn (g.fourier k) (lowMod α L k) volume := by
  refine ((integrable_inv_japBracket_norm g k).const_mul (Real.sqrt 2)).integrableOn.mono'
    (g.toXsb.aestronglyMeasurable_fourier k).restrict ?_
  filter_upwards [ae_restrict_mem (measurableSet_lowMod α L k)] with τ hτ
  calc ‖g.fourier k τ‖ = 1 * ‖g.fourier k τ‖ := (one_mul _).symm
    _ ≤ (Real.sqrt 2 * (japBracket (airyMod α L k τ))⁻¹) * ‖g.fourier k τ‖ :=
      mul_le_mul_of_nonneg_right (one_le_sqrt_two_inv_japBracket hτ) (norm_nonneg _)
    _ = _ := mul_assoc ..

private abbrev etaPow (n : ℕ) (t : ℝ) : ℂ := (t : ℂ) ^ n * etaC t

private theorem etaPow_zero : etaPow 0 = etaC := funext fun _ ↦ by simp [etaPow]

private def etaPowBaseConst : ℝ :=
  Classical.choose exists_norm_fourierTime_pow_mul_etaCutoff_le

private theorem etaPowBaseConst_pos : 0 < etaPowBaseConst :=
  (Classical.choose_spec exists_norm_fourierTime_pow_mul_etaCutoff_le).1

private theorem norm_fourierTime_etaPow_le (n : ℕ) (σ : ℝ) :
    ‖fourierTime (etaPow n) σ‖ ≤
      etaPowBaseConst * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ n * japBracket σ ^ (-2 : ℝ) :=
  (Classical.choose_spec exists_norm_fourierTime_pow_mul_etaCutoff_le).2 n σ

private def duhamelLowCoeff {α L s : ℝ} (g : PeriodicZ α L s) (k : ℤ) (m : ℕ) : ℂ :=
  (Complex.I ^ m / ((m + 1).factorial : ℂ)) *
    (((2 * Real.pi)⁻¹ : ℝ) * ∫ τ in lowMod α L k, (airyMod α L k τ : ℂ) ^ m * g.fourier k τ)

private theorem integrableOn_airyMod_pow_fourier {α L s : ℝ} (g : PeriodicZ α L s) (k : ℤ)
    (m : ℕ) : IntegrableOn (fun τ : ℝ ↦ (airyMod α L k τ : ℂ) ^ m * g.fourier k τ)
      (lowMod α L k) volume := by
  refine (integrableOn_fourier_lowMod g k).norm.mono'
    (((Complex.continuous_ofReal.comp (continuous_airyMod α L k)).pow m).aestronglyMeasurable.mul
      (g.toXsb.aestronglyMeasurable_fourier k)).restrict ?_
  filter_upwards [ae_restrict_mem (measurableSet_lowMod α L k)] with τ hτ
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hτ)

private theorem norm_duhamelLowCoeff_le {α L s : ℝ} (g : PeriodicZ α L s) (k : ℤ) (m : ℕ) :
    ‖duhamelLowCoeff g k m‖ ≤
      ((2 * Real.pi)⁻¹ * Real.sqrt 2 / ((m + 1).factorial : ℝ)) *
        ∫ τ : ℝ, (japBracket (airyMod α L k τ))⁻¹ * ‖g.fourier k τ‖ := by
  unfold duhamelLowCoeff
  rw [norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)]
  have hint_g := integrable_inv_japBracket_norm g k
  have hint_bd : ‖∫ τ in lowMod α L k, (airyMod α L k τ : ℂ) ^ m * g.fourier k τ‖ ≤
      Real.sqrt 2 * ∫ τ : ℝ, (japBracket (airyMod α L k τ))⁻¹ * ‖g.fourier k τ‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ τ in lowMod α L k, ‖(airyMod α L k τ : ℂ) ^ m * g.fourier k τ‖
        ≤ ∫ τ in lowMod α L k,
            Real.sqrt 2 * ((japBracket (airyMod α L k τ))⁻¹ * ‖g.fourier k τ‖) := by
          refine setIntegral_mono_on (integrableOn_airyMod_pow_fourier g k m).norm
            (hint_g.const_mul _).integrableOn (measurableSet_lowMod α L k) fun τ hτ ↦ ?_
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          have h1 := one_le_sqrt_two_inv_japBracket hτ
          have h2 : |airyMod α L k τ| ^ m * ‖g.fourier k τ‖ ≤ 1 * ‖g.fourier k τ‖ := by
            rw [one_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hτ)
          exact h2.trans ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (mul_assoc ..))
      _ ≤ ∫ τ : ℝ, Real.sqrt 2 * ((japBracket (airyMod α L k τ))⁻¹ * ‖g.fourier k τ‖) :=
          setIntegral_le_integral (hint_g.const_mul _)
            (.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg 2)
              (mul_nonneg (inv_nonneg.2 (japBracket_nonneg _)) (norm_nonneg _)))
      _ = Real.sqrt 2 * ∫ τ : ℝ, (japBracket (airyMod α L k τ))⁻¹ * ‖g.fourier k τ‖ :=
          integral_const_mul _ _
  calc 1 / ((m + 1).factorial : ℝ) * ((2 * Real.pi)⁻¹ * ‖∫ τ in lowMod α L k, _‖)
      ≤ 1 / ((m + 1).factorial : ℝ) * ((2 * Real.pi)⁻¹ * (Real.sqrt 2 *
          ∫ τ : ℝ, (japBracket (airyMod α L k τ))⁻¹ * ‖g.fourier k τ‖)) := by gcongr
    _ = _ := by ring

private theorem nat_add_two_sq_mul_pow_div_factorial_le (m : ℕ) :
    (((m + 1 : ℕ) : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) ≤
      8 * ((4 : ℝ) ^ m / (m.factorial : ℝ)) := by
  have h2m : (m : ℝ) + 2 ≤ 2 * (2 : ℝ) ^ m := by
    induction m with
    | zero => norm_num
    | succ n ih =>
      have hone : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
      push_cast at ih ⊢; rw [pow_succ]; linarith
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos m)
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    div_le_iff₀ (mul_pos (by positivity) hfac)]
  have hratio : ((m : ℝ) + 2) ^ 2 ≤ 2 * ((m : ℝ) + 1) * ((m : ℝ) + 2) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have h4 : (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ m = 2 * (4 : ℝ) ^ m := by
    rw [pow_succ, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
  calc (((m : ℝ) + 1) + 1) ^ 2 * (2 : ℝ) ^ (m + 1)
      = ((m : ℝ) + 2) ^ 2 * (2 : ℝ) ^ (m + 1) := by ring
    _ ≤ (2 * ((m : ℝ) + 1) * ((m : ℝ) + 2)) * (2 : ℝ) ^ (m + 1) := by gcongr
    _ ≤ (2 * ((m : ℝ) + 1) * (2 * (2 : ℝ) ^ m)) * (2 : ℝ) ^ (m + 1) := by gcongr
    _ = 4 * ((m : ℝ) + 1) * ((2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ m) := by ring
    _ = 8 * (4 : ℝ) ^ m * ((m : ℝ) + 1) := by rw [h4]; ring
    _ = 8 * ((4 : ℝ) ^ m / (m.factorial : ℝ)) * (((m : ℝ) + 1) * (m.factorial : ℝ)) := by
        field_simp [hfac.ne']

private def duhamelLowRaw {α L s : ℝ} (g : PeriodicZ α L s) (k : ℤ) (τ : ℝ) : ℂ :=
  ∑' m : ℕ, duhamelLowCoeff g k m * fourierTime (etaPow (m + 1)) (airyMod α L k τ)

private theorem norm_duhamelLowTerm_le {α L s : ℝ} (g : PeriodicZ α L s) (k : ℤ) (τ : ℝ) (m : ℕ) :
    ‖duhamelLowCoeff g k m * fourierTime (etaPow (m + 1)) (airyMod α L k τ)‖ ≤
      (8 * ((4 : ℝ) ^ m / (m.factorial : ℝ))) *
        ((2 * Real.pi)⁻¹ * Real.sqrt 2 * etaPowBaseConst *
          (∫ ξ : ℝ, (japBracket (airyMod α L k ξ))⁻¹ * ‖g.fourier k ξ‖) *
          japBracket (airyMod α L k τ) ^ (-2 : ℝ)) := by
  have hIg : 0 ≤ ∫ ξ : ℝ, (japBracket (airyMod α L k ξ))⁻¹ * ‖g.fourier k ξ‖ :=
    integral_nonneg fun _ ↦ mul_nonneg (inv_nonneg.2 (japBracket_nonneg _)) (norm_nonneg _)
  have hB : 0 ≤ (2 * Real.pi)⁻¹ * Real.sqrt 2 * etaPowBaseConst *
      (∫ ξ : ℝ, (japBracket (airyMod α L k ξ))⁻¹ * ‖g.fourier k ξ‖) *
      japBracket (airyMod α L k τ) ^ (-2 : ℝ) := by
    have hbase := etaPowBaseConst_pos
    have hbr := japBracket_rpow_nonneg (airyMod α L k τ) (-2); positivity
  rw [norm_mul]
  refine (mul_le_mul (norm_duhamelLowCoeff_le g k m)
    (norm_fourierTime_etaPow_le (m + 1) (airyMod α L k τ)) (norm_nonneg _) (by positivity)).trans ?_
  calc _ = ((((m + 1 : ℕ) : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        ((2 * Real.pi)⁻¹ * Real.sqrt 2 * etaPowBaseConst *
          (∫ ξ : ℝ, (japBracket (airyMod α L k ξ))⁻¹ * ‖g.fourier k ξ‖) *
          japBracket (airyMod α L k τ) ^ (-2 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (nat_add_two_sq_mul_pow_div_factorial_le m) hB

private theorem summable_duhamelLowTerm {α L s : ℝ} (g : PeriodicZ α L s) (k : ℤ) (τ : ℝ) :
    Summable (fun m : ℕ ↦
      duhamelLowCoeff g k m * fourierTime (etaPow (m + 1)) (airyMod α L k τ)) :=
  Summable.of_norm ((((Real.summable_pow_div_factorial 4).mul_left 8).mul_right _).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (norm_duhamelLowTerm_le g k τ))

private theorem norm_duhamelLowRaw_le {α L s : ℝ} (g : PeriodicZ α L s) (k : ℤ) (τ : ℝ) :
    ‖duhamelLowRaw g k τ‖ ≤
      ((2 * Real.pi)⁻¹ * Real.sqrt 2 * etaPowBaseConst * (8 * Real.exp 4)) *
        (∫ ξ : ℝ, (japBracket (airyMod α L k ξ))⁻¹ * ‖g.fourier k ξ‖) *
        japBracket (airyMod α L k τ) ^ (-2 : ℝ) := by
  have hdom : Summable (fun m : ℕ ↦ (8 * ((4 : ℝ) ^ m / (m.factorial : ℝ))) *
      ((2 * Real.pi)⁻¹ * Real.sqrt 2 * etaPowBaseConst *
        (∫ ξ : ℝ, (japBracket (airyMod α L k ξ))⁻¹ * ‖g.fourier k ξ‖) *
        japBracket (airyMod α L k τ) ^ (-2 : ℝ))) :=
    ((Real.summable_pow_div_factorial 4).mul_left 8).mul_right _
  have hsum := hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_duhamelLowTerm_le g k τ)
  refine (norm_tsum_le_tsum_norm hsum).trans
    ((hsum.tsum_le_tsum (norm_duhamelLowTerm_le g k τ) hdom).trans_eq ?_)
  rw [tsum_mul_right, tsum_mul_left,
    show (∑' m : ℕ, (4 : ℝ) ^ m / (m.factorial : ℝ)) = Real.exp 4 by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]]; ring

private def duhamelLowConst : ℝ :=
  ((2 * Real.pi)⁻¹ * Real.sqrt 2 * etaPowBaseConst * (8 * Real.exp 4)) *
    (Real.sqrt (∫ σ : ℝ, japBracket σ ^ (-3 : ℝ)) + ∫ σ : ℝ, japBracket σ ^ (-2 : ℝ))

private theorem duhamelLowConst_nonneg : 0 ≤ duhamelLowConst := by
  have hJ2 : 0 ≤ ∫ σ : ℝ, japBracket σ ^ (-2 : ℝ) :=
    integral_nonneg fun _ ↦ japBracket_rpow_nonneg _ _
  have hbase := etaPowBaseConst_pos; unfold duhamelLowConst; positivity

private theorem periodicYENorm_duhamelLowRaw_le {α L s : ℝ} (g : PeriodicZ α L s) :
    periodicYENorm α L s (duhamelLowRaw g) ≤ ENNReal.ofReal (duhamelLowConst * ‖g‖) := by
  set A : ℝ := (2 * Real.pi)⁻¹ * Real.sqrt 2 * etaPowBaseConst * (8 * Real.exp 4)
  have hA : 0 ≤ A := by have hbase := etaPowBaseConst_pos; positivity
  set J₃ : ℝ := ∫ σ : ℝ, japBracket σ ^ (-3 : ℝ)
  set J₂ : ℝ := ∫ σ : ℝ, japBracket σ ^ (-2 : ℝ)
  have hJ₃_nn : 0 ≤ J₃ := integral_nonneg fun _ ↦ japBracket_rpow_nonneg _ _
  have hJ₂_nn : 0 ≤ J₂ := integral_nonneg fun _ ↦ japBracket_rpow_nonneg _ _
  have h2pi : 0 < 2 * Real.pi * posScale L := by positivity [posScale_pos L]
  let Ig : ℤ → ℝ := fun k ↦ ∫ ξ : ℝ, (japBracket (airyMod α L k ξ))⁻¹ * ‖g.fourier k ξ‖
  have hIg (k : ℤ) : 0 ≤ Ig k := integral_nonneg fun _ ↦
    mul_nonneg (inv_nonneg.2 (japBracket_nonneg _)) (norm_nonneg _)
  have hsum_g : ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ *
      ∑' k : ℤ, (ENNReal.ofReal (scaledFreqWeight L s k) * ENNReal.ofReal (Ig k)) ^ (2 : ℝ) =
      ENNReal.ofReal (‖g.toL2L1‖ ^ 2) := by
    have hhas : HasSum (fun k : ℤ ↦ ‖g.toL2L1 k‖ ^ 2) (‖g.toL2L1‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.hasSum_norm (p := 2) (by norm_num)
        g.toL2L1
    rw [← hhas.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hhas.summable,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [← integral_inv_japBracket_norm_eq g k,
      ENNReal.ofReal_pow (mul_nonneg (sobWeight_nonneg L s k) (hIg k)), ← ENNReal.rpow_natCast,
      Nat.cast_ofNat]
    unfold sobWeight
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2pi.le _)
          (scaledFreqWeight_nonneg L s k)),
      ENNReal.ofReal_mul (Real.rpow_nonneg h2pi.le _), mul_assoc (ENNReal.ofReal _),
      ← ofReal_two_pi_rpow_sq L, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  have hxsb : periodicXsbENorm α L s (1 / 2) (duhamelLowRaw g) ≤
      ENNReal.ofReal (A * Real.sqrt J₃ * ‖g.toL2L1‖) := by
    refine periodicXsbENorm_le_of_sobSlice (mul_nonneg hA (Real.sqrt_nonneg J₃)) (norm_nonneg _) _
      Ig hsum_g fun k ↦ ?_
    have hpt (τ : ℝ) : (ENNReal.ofReal (periodicXsbWeight α L s (1 / 2) k τ) *
          ‖duhamelLowRaw g k τ‖ₑ) ^ (2 : ℝ) ≤
        ENNReal.ofReal (japBracket (airyMod α L k τ) ^ (-3 : ℝ)) *
          (ENNReal.ofReal (A ^ 2) *
            (ENNReal.ofReal (scaledFreqWeight L s k) * ENNReal.ofReal (Ig k)) ^ (2 : ℝ)) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (periodicXsbWeight_nonneg ..),
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (periodicXsbWeight_nonneg ..) (norm_nonneg _))
          (by norm_num), ← ENNReal.ofReal_mul (scaledFreqWeight_nonneg L s k),
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (scaledFreqWeight_nonneg L s k) (hIg k))
          (by norm_num), ← ENNReal.ofReal_mul (sq_nonneg A),
        ← ENNReal.ofReal_mul (japBracket_rpow_nonneg _ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : periodicXsbWeight α L s (1 / 2) k τ * ‖duhamelLowRaw g k τ‖ ≤
          japBracket (airyMod α L k τ) ^ (-(3 / 2 : ℝ)) *
            (A * (scaledFreqWeight L s k * Ig k)) := by
        rw [periodicXsbWeight_apply]
        refine (mul_le_mul_of_nonneg_left (norm_duhamelLowRaw_le g k τ)
          (mul_nonneg (scaledFreqWeight_nonneg L s k) (japBracket_rpow_nonneg _ _))).trans_eq ?_
        have hr : japBracket (airyMod α L k τ) ^ (1 / 2 : ℝ) *
            japBracket (airyMod α L k τ) ^ (-2 : ℝ) =
            japBracket (airyMod α L k τ) ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_add (japBracket_pos _)]; norm_num
        linear_combination A * scaledFreqWeight L s k * Ig k * hr
      refine (Real.rpow_le_rpow (mul_nonneg (periodicXsbWeight_nonneg ..) (norm_nonneg _)) h1
        (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
      rw [Real.mul_rpow (japBracket_rpow_nonneg _ _) (mul_nonneg hA
          (mul_nonneg (scaledFreqWeight_nonneg L s k) (hIg k))),
        Real.mul_rpow hA (mul_nonneg (scaledFreqWeight_nonneg L s k) (hIg k)),
        ← Real.rpow_mul (japBracket_nonneg _), Real.rpow_two]; norm_num
    have hm : Measurable (fun τ : ℝ ↦ ENNReal.ofReal (japBracket (airyMod α L k τ) ^ (-3 : ℝ))) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_japBracket.comp (continuous_airyMod α L k)).rpow_const
          fun _ ↦ Or.inl (japBracket_pos _).ne').measurable
    refine (lintegral_mono hpt).trans_eq ?_
    rw [lintegral_mul_const _ hm]; simp_rw [airyMod_apply]
    rw [lintegral_sub_right_eq_self (fun σ ↦ ENNReal.ofReal (japBracket σ ^ (-3 : ℝ))) _,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_japBracket_rpow_neg (p := 3) (by norm_num))
        (.of_forall fun _ ↦ japBracket_rpow_nonneg _ _), ← mul_assoc,
      mul_comm (ENNReal.ofReal J₃), ← ENNReal.ofReal_mul (sq_nonneg A),
      show A ^ 2 * J₃ = (A * Real.sqrt J₃) ^ 2 by
        conv_rhs => rw [mul_pow, Real.sq_sqrt hJ₃_nn]]
  have hl2l1 : periodicL2L1ENorm L s (fun _ _ ↦ 1) (duhamelLowRaw g) ≤
      ENNReal.ofReal (A * J₂ * ‖g.toL2L1‖) := by
    refine periodicL2L1ENorm_le_of_sobSlice (mul_nonneg hA hJ₂_nn) (norm_nonneg _) _ _ Ig hsum_g
      fun k ↦ ?_
    have hm : Measurable (fun τ : ℝ ↦ ENNReal.ofReal (japBracket (airyMod α L k τ) ^ (-2 : ℝ))) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_japBracket.comp (continuous_airyMod α L k)).rpow_const
          fun _ ↦ Or.inl (japBracket_pos _).ne').measurable
    refine (lintegral_mono (g := fun τ ↦
        ENNReal.ofReal (japBracket (airyMod α L k τ) ^ (-2 : ℝ)) *
          (ENNReal.ofReal A * (ENNReal.ofReal (scaledFreqWeight L s k) * ENNReal.ofReal (Ig k))))
        fun τ ↦ ?_).trans ?_
    · dsimp only
      rw [mul_one, ← ofReal_norm, ← ENNReal.ofReal_mul (scaledFreqWeight_nonneg L s k),
        ← ENNReal.ofReal_mul (scaledFreqWeight_nonneg L s k), ← ENNReal.ofReal_mul hA,
        ← ENNReal.ofReal_mul (japBracket_rpow_nonneg _ _)]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (norm_duhamelLowRaw_le g k τ)
        (scaledFreqWeight_nonneg L s k)).trans_eq (by ring))
    · rw [lintegral_mul_const _ hm]; simp_rw [airyMod_apply]
      rw [lintegral_sub_right_eq_self (fun σ ↦ ENNReal.ofReal (japBracket σ ^ (-2 : ℝ))) _,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_japBracket_rpow_neg one_lt_two)
          (.of_forall fun _ ↦ japBracket_rpow_nonneg _ _), ← mul_assoc,
        mul_comm (ENNReal.ofReal J₂), ← ENNReal.ofReal_mul hA]
  rw [periodicYENorm_def]
  refine (add_le_add hxsb hl2l1).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show A * Real.sqrt J₃ * ‖g.toL2L1‖ + A * J₂ * ‖g.toL2L1‖ = duhamelLowConst * ‖g.toL2L1‖ by
    unfold duhamelLowConst; ring]
  exact mul_le_mul_of_nonneg_left g.norm_toL2L1_le duhamelLowConst_nonneg

private def duhamelLowCLM (α L s : ℝ) : PeriodicZ α L s →L[ℂ] PeriodicY α L s :=
  mkPeriodicYCLM α L s duhamelLowConst duhamelLowConst_nonneg duhamelLowRaw
    (fun g k ↦ AEStronglyMeasurable.tsum fun m ↦
      (continuous_const.mul ((continuous_fourierTime_pow_mul_etaCutoff (m + 1)).comp
        (continuous_airyMod α L k))).aestronglyMeasurable)
    periodicYENorm_duhamelLowRaw_le
    (fun g₁ g₂ k ↦ .of_forall fun τ ↦ by
      have hc (m : ℕ) : duhamelLowCoeff (g₁ + g₂) k m =
          duhamelLowCoeff g₁ k m + duhamelLowCoeff g₂ k m := by
        unfold duhamelLowCoeff
        have hcongr : ∀ᵐ ξ ∂volume.restrict (lowMod α L k),
            (airyMod α L k ξ : ℂ) ^ m * (g₁ + g₂).toXsb.fourier k ξ =
              (airyMod α L k ξ : ℂ) ^ m * g₁.toXsb.fourier k ξ +
                (airyMod α L k ξ : ℂ) ^ m * g₂.toXsb.fourier k ξ :=
          ae_restrict_of_ae ((PeriodicXsb.fourier_add g₁.toXsb g₂.toXsb k).mono fun ξ hξ ↦ by
            rw [PeriodicBourgainL1.toXsb_add, hξ, mul_add])
        rw [integral_congr_ae hcongr, integral_add (integrableOn_airyMod_pow_fourier g₁ k m)
          (integrableOn_airyMod_pow_fourier g₂ k m)]; ring
      unfold duhamelLowRaw; simp_rw [hc, add_mul]
      exact (summable_duhamelLowTerm g₁ k τ).tsum_add (summable_duhamelLowTerm g₂ k τ))
    (fun c g k ↦ .of_forall fun τ ↦ by
      have hc (m : ℕ) : duhamelLowCoeff (c • g) k m = c * duhamelLowCoeff g k m := by
        unfold duhamelLowCoeff
        have hcongr : ∀ᵐ ξ ∂volume.restrict (lowMod α L k),
            (airyMod α L k ξ : ℂ) ^ m * (c • g).toXsb.fourier k ξ =
              c * ((airyMod α L k ξ : ℂ) ^ m * g.toXsb.fourier k ξ) :=
          ae_restrict_of_ae ((PeriodicXsb.fourier_smul c g.toXsb k).mono fun ξ hξ ↦ by
            rw [PeriodicBourgainL1.toXsb_smul, hξ]; ring)
        rw [integral_congr_ae hcongr, integral_const_mul]; ring
      unfold duhamelLowRaw; simp_rw [hc, mul_assoc]; exact tsum_mul_left)

private theorem fourier_duhamelLowCLM {α L s : ℝ} (g : PeriodicZ α L s) (k : ℤ) :
    (duhamelLowCLM α L s g).fourier k =ᵐ[volume] duhamelLowRaw g k :=
  fourier_mkPeriodicYCLM ..

private def highQuot {α L s : ℝ} (g : PeriodicZ α L s) (k : ℤ) : ℝ → ℂ :=
  (highMod α L k).indicator fun τ ↦ g.fourier k τ / (Complex.I * (airyMod α L k τ : ℂ))

private theorem aestronglyMeasurable_highQuot {α L s : ℝ} (g : PeriodicZ α L s) (k : ℤ) :
    AEStronglyMeasurable (highQuot g k) volume :=
  (((g.toXsb.aestronglyMeasurable_fourier k).mul
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_airyMod α L k))).measurable.inv.aestronglyMeasurable).congr
    (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)).indicator (measurableSet_highMod α L k)

private theorem norm_highQuot_le {α L s : ℝ} (g : PeriodicZ α L s) (k : ℤ) (τ : ℝ) :
    ‖highQuot g k τ‖ ≤ Real.sqrt 2 * ((japBracket (airyMod α L k τ))⁻¹ * ‖g.fourier k τ‖) := by
  by_cases hτ : τ ∈ highMod α L k
  · rw [highQuot, Set.indicator_of_mem hτ, norm_div, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul]
    exact (mul_le_mul_of_nonneg_right (inv_abs_le_sqrt_two_inv_japBracket hτ)
      (norm_nonneg _)).trans_eq (mul_assoc ..)
  · rw [highQuot, Set.indicator_of_notMem hτ, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg 2)
      (mul_nonneg (inv_nonneg.2 (japBracket_nonneg _)) (norm_nonneg _))

private theorem integrable_highQuot {α L s : ℝ} (g : PeriodicZ α L s) (k : ℤ) :
    Integrable (highQuot g k) volume :=
  ((integrable_inv_japBracket_norm g k).const_mul (Real.sqrt 2)).mono'
    (aestronglyMeasurable_highQuot g k) (.of_forall (norm_highQuot_le g k))

private def duhamelHighConvRaw {α L s : ℝ} (g : PeriodicZ α L s) (k : ℤ) (τ : ℝ) : ℂ :=
  ((2 * Real.pi)⁻¹ : ℝ) * ∫ ξ : ℝ, fourierTime etaC (τ - ξ) * highQuot g k ξ

private theorem integrable_etaC_highQuot {α L s : ℝ} (g : PeriodicZ α L s) (k : ℤ) (τ : ℝ) :
    Integrable (fun ξ : ℝ ↦ fourierTime etaC (τ - ξ) * highQuot g k ξ) volume :=
  ((integrable_highQuot g k).norm.const_mul etaDecayConst).mono'
    ((continuous_fourierTime_etaCutoff.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      (aestronglyMeasurable_highQuot g k))
    (.of_forall fun ξ ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_fourierTime_etaC_le_const _) (norm_nonneg _))

private theorem continuous_duhamelHighConvRaw {α L s : ℝ} (g : PeriodicZ α L s) (k : ℤ) :
    Continuous (duhamelHighConvRaw g k) :=
  continuous_const.mul (continuous_of_dominated
    (bound := fun ξ ↦ etaDecayConst * ‖highQuot g k ξ‖)
    (fun τ ↦ (integrable_etaC_highQuot g k τ).aestronglyMeasurable)
    (fun _ ↦ .of_forall fun ξ ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_fourierTime_etaC_le_const _) (norm_nonneg _))
    ((integrable_highQuot g k).norm.const_mul etaDecayConst)
    (.of_forall fun _ ↦ (continuous_fourierTime_etaCutoff.comp
      (continuous_id.sub continuous_const)).mul continuous_const))

private def duhamelHighConvConst : ℝ :=
  (2 * Real.pi)⁻¹ * (Real.sqrt 2) ^ (3 / 2 : ℝ) *
      (∫ ζ : ℝ, japBracket ζ ^ (1 / 2 : ℝ) * ‖fourierTime etaC ζ‖) +
    (2 * Real.pi)⁻¹ * Real.sqrt 2 * (∫ ζ : ℝ, ‖fourierTime etaC ζ‖)

private theorem duhamelHighConvConst_nonneg : 0 ≤ duhamelHighConvConst := by
  have h1 : 0 ≤ ∫ ζ : ℝ, japBracket ζ ^ (1 / 2 : ℝ) * ‖fourierTime etaC ζ‖ :=
    integral_nonneg fun _ ↦ mul_nonneg (japBracket_rpow_nonneg _ _) (norm_nonneg _)
  have h2 : 0 ≤ ∫ ζ : ℝ, ‖fourierTime etaC ζ‖ := integral_nonneg fun _ ↦ norm_nonneg _
  unfold duhamelHighConvConst; positivity

private theorem integrable_japBracket_half_fourierTime_etaC :
    Integrable (fun ζ : ℝ ↦ japBracket ζ ^ (1 / 2 : ℝ) * ‖fourierTime etaC ζ‖) volume := by
  refine ((integrable_japBracket_rpow_neg (p := 3 / 2) (by norm_num)).const_mul
    etaDecayConst).mono'
    ((continuous_japBracket.rpow_const fun _ ↦ Or.inl (japBracket_pos _).ne').mul
      continuous_fourierTime_etaCutoff.norm).aestronglyMeasurable (.of_forall fun ζ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (japBracket_rpow_nonneg _ _) (norm_nonneg _))]
  exact (mul_le_mul_of_nonneg_left (norm_fourierTime_etaC_le ζ)
    (japBracket_rpow_nonneg ζ (1 / 2))).trans_eq
    (by rw [mul_left_comm, ← Real.rpow_add (japBracket_pos ζ)]; norm_num)

private theorem periodicYENorm_duhamelHighConvRaw_le {α L s : ℝ} (g : PeriodicZ α L s) :
    periodicYENorm α L s (duhamelHighConvRaw g) ≤
      ENNReal.ofReal (duhamelHighConvConst * ‖g‖) := by
  set K₁ : ℝ := ∫ ζ : ℝ, japBracket ζ ^ (1 / 2 : ℝ) * ‖fourierTime etaC ζ‖
  set K₀ : ℝ := ∫ ζ : ℝ, ‖fourierTime etaC ζ‖
  have hK₁_nn : 0 ≤ K₁ :=
    integral_nonneg fun _ ↦ mul_nonneg (japBracket_rpow_nonneg _ _) (norm_nonneg _)
  have hK₀_nn : 0 ≤ K₀ := integral_nonneg fun _ ↦ norm_nonneg _
  have hxsb : periodicXsbENorm α L s (1 / 2) (duhamelHighConvRaw g) ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * (Real.sqrt 2) ^ (3 / 2 : ℝ) * K₁ * ‖g.toXsb‖) := by
    set Ck : ℝ := (2 * Real.pi)⁻¹ * (Real.sqrt 2) ^ (3 / 2 : ℝ)
    have hCk : 0 ≤ Ck := by positivity
    refine periodicXsbENorm_le_of_slice (mul_nonneg hCk hK₁_nn) _ g.toXsb fun k ↦ ?_
    let ker : ℝ → ℝ≥0∞ := fun ζ ↦
      ENNReal.ofReal (Ck * (japBracket ζ ^ (1 / 2 : ℝ) * ‖fourierTime etaC ζ‖))
    let F : ℝ → ℝ≥0∞ := fun ξ ↦
      ENNReal.ofReal (periodicXsbWeight α L s (-(1 / 2)) k ξ) * ‖g.fourier k ξ‖ₑ
    have hker_m : Measurable ker := ENNReal.measurable_ofReal.comp (measurable_const.mul
      ((continuous_japBracket.rpow_const fun _ ↦ Or.inl (japBracket_pos _).ne').mul
        continuous_fourierTime_etaCutoff.norm).measurable)
    have hF_m : AEMeasurable F volume :=
      (ENNReal.measurable_ofReal.comp
        (continuous_periodicXsbWeight α L s (-(1 / 2)) k).measurable).aemeasurable.mul
        (g.toXsb.aestronglyMeasurable_fourier k).eNorm
    have hker_int : ∫⁻ ζ : ℝ, ker ζ = ENNReal.ofReal (Ck * K₁) := by
      rw [← ofReal_integral_eq_lintegral_ofReal
          (integrable_japBracket_half_fourierTime_etaC.const_mul Ck)
          (.of_forall fun _ ↦ mul_nonneg hCk
            (mul_nonneg (japBracket_rpow_nonneg _ _) (norm_nonneg _))), integral_const_mul]
    have hpt (τ : ℝ) :
        ENNReal.ofReal (periodicXsbWeight α L s (1 / 2) k τ) * ‖duhamelHighConvRaw g k τ‖ₑ ≤
          ∫⁻ ξ : ℝ, ker (τ - ξ) * F ξ := by
      unfold duhamelHighConvRaw
      rw [eNorm_mul, enorm_ofReal_complex (by positivity), ← mul_assoc]
      refine (mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _).trans ?_
      rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top)]
      refine lintegral_mono fun ξ ↦ ?_
      dsimp only [ker, F]
      rw [eNorm_mul, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_mul (norm_nonneg _),
        ← ENNReal.ofReal_mul (periodicXsbWeight_nonneg ..),
        ← ENNReal.ofReal_mul (mul_nonneg (periodicXsbWeight_nonneg ..) (by positivity)),
        ← ENNReal.ofReal_mul (periodicXsbWeight_nonneg ..),
        ← ENNReal.ofReal_mul (mul_nonneg hCk (mul_nonneg (japBracket_rpow_nonneg _ _)
          (norm_nonneg _)))]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hξ : ξ ∈ highMod α L k
      · have hpeetre := japBracket_add_rpow_le (1 / 2) (τ - ξ) (airyMod α L k ξ)
        rw [show (τ - ξ) + airyMod α L k ξ = airyMod α L k τ by simp [airyMod_apply],
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          Real.mul_rpow (Real.sqrt_nonneg 2) (japBracket_nonneg _)] at hpeetre
        have hhq : japBracket (airyMod α L k ξ) ^ (1 / 2 : ℝ) * ‖highQuot g k ξ‖ ≤
            Real.sqrt 2 * (japBracket (airyMod α L k ξ) ^ (-(1 / 2 : ℝ)) * ‖g.fourier k ξ‖) := by
          have hnorm : ‖highQuot g k ξ‖ = |airyMod α L k ξ|⁻¹ * ‖g.fourier k ξ‖ := by
            rw [highQuot, Set.indicator_of_mem hξ, norm_div, norm_mul, Complex.norm_I, one_mul,
              Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul]
          rw [hnorm, ← mul_assoc]
          have h2 : japBracket (airyMod α L k ξ) ^ (1 / 2 : ℝ) * |airyMod α L k ξ|⁻¹ ≤
              Real.sqrt 2 * japBracket (airyMod α L k ξ) ^ (-(1 / 2 : ℝ)) :=
            (mul_le_mul_of_nonneg_left (inv_abs_le_sqrt_two_inv_japBracket hξ)
              (japBracket_rpow_nonneg _ _)).trans_eq (by
                rw [mul_left_comm, ← Real.rpow_neg_one (japBracket _),
                  ← Real.rpow_add (japBracket_pos _)]; norm_num)
          exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans_eq (mul_assoc ..)
        have hsqrt : (Real.sqrt 2) ^ (1 / 2 : ℝ) * Real.sqrt 2 = (Real.sqrt 2) ^ (3 / 2 : ℝ) := by
          have h1 : (Real.sqrt 2) ^ (1 / 2 : ℝ) * (Real.sqrt 2) ^ (1 : ℝ) =
              (Real.sqrt 2) ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_add (Real.sqrt_pos.2 zero_lt_two)]; norm_num
          simpa only [Real.rpow_one] using h1
        rw [periodicXsbWeight_apply, periodicXsbWeight_apply]
        have hsfw := scaledFreqWeight_nonneg L s k
        have hbr := japBracket_rpow_nonneg (τ - ξ) (1 / 2)
        calc scaledFreqWeight L s k * japBracket (airyMod α L k τ) ^ (1 / 2 : ℝ) *
              (2 * Real.pi)⁻¹ * (‖fourierTime etaC (τ - ξ)‖ * ‖highQuot g k ξ‖)
            ≤ scaledFreqWeight L s k * ((Real.sqrt 2) ^ (1 / 2 : ℝ) *
                japBracket (τ - ξ) ^ (1 / 2 : ℝ) * japBracket (airyMod α L k ξ) ^ (1 / 2 : ℝ)) *
                (2 * Real.pi)⁻¹ * (‖fourierTime etaC (τ - ξ)‖ * ‖highQuot g k ξ‖) := by gcongr
          _ = (2 * Real.pi)⁻¹ * (Real.sqrt 2) ^ (1 / 2 : ℝ) *
                (japBracket (τ - ξ) ^ (1 / 2 : ℝ) * ‖fourierTime etaC (τ - ξ)‖) *
                scaledFreqWeight L s k *
                (japBracket (airyMod α L k ξ) ^ (1 / 2 : ℝ) * ‖highQuot g k ξ‖) := by ring
          _ ≤ (2 * Real.pi)⁻¹ * (Real.sqrt 2) ^ (1 / 2 : ℝ) *
                (japBracket (τ - ξ) ^ (1 / 2 : ℝ) * ‖fourierTime etaC (τ - ξ)‖) *
                scaledFreqWeight L s k *
                (Real.sqrt 2 * (japBracket (airyMod α L k ξ) ^ (-(1 / 2 : ℝ)) *
                  ‖g.fourier k ξ‖)) := by gcongr
          _ = _ := by
              dsimp only [Ck]
              linear_combination (2 * Real.pi)⁻¹ *
                (japBracket (τ - ξ) ^ (1 / 2 : ℝ) * ‖fourierTime etaC (τ - ξ)‖) *
                scaledFreqWeight L s k * japBracket (airyMod α L k ξ) ^ (-(1 / 2 : ℝ)) *
                ‖g.fourier k ξ‖ * hsqrt
      · rw [highQuot, Set.indicator_of_notMem hξ, norm_zero, mul_zero, mul_zero]
        have hw := periodicXsbWeight_nonneg α L s (-(1 / 2)) k ξ
        have hbr := japBracket_rpow_nonneg (τ - ξ) (1 / 2); positivity
    have hschur := TauCeti.lintegral_rpow_lintegral_mul_le (μ := volume) (ν := volume)
      (k := fun τ ξ ↦ ker (τ - ξ)) (hker_m.comp (measurable_fst.sub measurable_snd)).aemeasurable
      hF_m one_le_two (A := ENNReal.ofReal (Ck * K₁)) (B := ENNReal.ofReal (Ck * K₁))
      (.of_forall fun τ ↦ (lintegral_sub_left_eq_self ker τ).trans_le hker_int.le)
      (.of_forall fun ξ ↦ (lintegral_sub_right_eq_self ker ξ).trans_le hker_int.le)
    refine (lintegral_mono fun τ ↦ ENNReal.rpow_le_rpow (hpt τ) (by norm_num)).trans
      (hschur.trans_eq ?_)
    change _ = ENNReal.ofReal ((Ck * K₁) ^ 2) * ∫⁻ ξ : ℝ, F ξ ^ (2 : ℝ)
    rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one,
      ← ENNReal.ofReal_mul (mul_nonneg hCk hK₁_nn), ← sq]
  have hl2l1 : periodicL2L1ENorm L s (fun _ _ ↦ 1) (duhamelHighConvRaw g) ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.sqrt 2 * K₀ * ‖g.toL2L1‖) := by
    set C₀ : ℝ := (2 * Real.pi)⁻¹ * Real.sqrt 2 * K₀
    have hC₀ : 0 ≤ C₀ := by positivity
    refine periodicL2L1ENorm_le_of_slice hC₀ (fun _ _ ↦ inv_nonneg.2 (japBracket_nonneg _)) _ g
      fun k ↦ ?_
    have hstep1 : ∫⁻ τ : ℝ, ‖duhamelHighConvRaw g k τ‖ₑ ≤
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * K₀) * ∫⁻ ξ : ℝ, ‖highQuot g k ξ‖ₑ := by
      have hpt (τ : ℝ) : ‖duhamelHighConvRaw g k τ‖ₑ ≤
          ENNReal.ofReal (2 * Real.pi)⁻¹ *
            ∫⁻ ξ : ℝ, ‖fourierTime etaC (τ - ξ)‖ₑ * ‖highQuot g k ξ‖ₑ := by
        unfold duhamelHighConvRaw; rw [eNorm_mul, enorm_ofReal_complex (by positivity)]
        exact mul_le_mul_right ((eNorm_integral_le_lintegral_eNorm _).trans_eq
          (lintegral_congr fun _ ↦ eNorm_mul _ _)) _
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap
        (((continuous_fourierTime_etaCutoff.comp
          (continuous_fst.sub continuous_snd)).eNorm.aemeasurable).mul
          (aestronglyMeasurable_highQuot g k).eNorm.comp_snd)]
      have hinner (ξ : ℝ) : ∫⁻ τ : ℝ, ‖fourierTime etaC (τ - ξ)‖ₑ * ‖highQuot g k ξ‖ₑ =
          ENNReal.ofReal K₀ * ‖highQuot g k ξ‖ₑ := by
        have hm : Measurable (fun τ : ℝ ↦ ‖fourierTime etaC (τ - ξ)‖ₑ) :=
          (continuous_fourierTime_etaCutoff.comp
            (continuous_id.sub continuous_const)).eNorm.measurable
        rw [lintegral_mul_const _ hm, lintegral_sub_right_eq_self (fun ζ ↦ ‖fourierTime etaC ζ‖ₑ) ξ]
        congr 1; rw [ofReal_integral_eq_lintegral_ofReal integrable_fourierTime_etaCutoff.norm
          (.of_forall fun _ ↦ norm_nonneg _)]
        exact lintegral_congr fun _ ↦ (ofReal_norm _).symm
      simp_rw [hinner]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
    have hstep2 : ∫⁻ ξ : ℝ, ‖highQuot g k ξ‖ₑ ≤ ENNReal.ofReal (Real.sqrt 2) *
        ∫⁻ ξ : ℝ, ENNReal.ofReal (japBracket (airyMod α L k ξ))⁻¹ * ‖g.fourier k ξ‖ₑ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun ξ ↦ ?_
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (inv_nonneg.2 (japBracket_nonneg _)),
        ← ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
      exact ENNReal.ofReal_le_ofReal (norm_highQuot_le g k ξ)
    rw [mul_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (hstep1.trans (mul_le_mul_right hstep2 _)) _).trans_eq ?_
    rw [← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (scaledFreqWeight_nonneg L s k),
      ← ENNReal.ofReal_mul (mul_nonneg (scaledFreqWeight_nonneg L s k) (by positivity)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ξ ↦ ?_
    rw [← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (by have hsfw := scaledFreqWeight_nonneg L s k; positivity)]
    conv_rhs => rw [← mul_assoc, ← ENNReal.ofReal_mul hC₀]
    congr 2; dsimp only [C₀]; ring
  rw [periodicYENorm_def]
  refine (add_le_add hxsb hl2l1).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hle1 := mul_le_mul_of_nonneg_left g.norm_toXsb_le
    (show 0 ≤ (2 * Real.pi)⁻¹ * (Real.sqrt 2) ^ (3 / 2 : ℝ) * K₁ by positivity)
  have hle2 := mul_le_mul_of_nonneg_left g.norm_toL2L1_le
    (show 0 ≤ (2 * Real.pi)⁻¹ * Real.sqrt 2 * K₀ by positivity)
  unfold duhamelHighConvConst; linarith

private def duhamelHighConvCLM (α L s : ℝ) : PeriodicZ α L s →L[ℂ] PeriodicY α L s :=
  mkPeriodicYCLM α L s duhamelHighConvConst duhamelHighConvConst_nonneg duhamelHighConvRaw
    (fun g k ↦ (continuous_duhamelHighConvRaw g k).aestronglyMeasurable)
    periodicYENorm_duhamelHighConvRaw_le
    (fun g₁ g₂ k ↦ .of_forall fun τ ↦ by
      unfold duhamelHighConvRaw
      have hcongr : (fun ξ : ℝ ↦ fourierTime etaC (τ - ξ) * highQuot (g₁ + g₂) k ξ) =ᵐ[volume]
          fun ξ : ℝ ↦ fourierTime etaC (τ - ξ) * highQuot g₁ k ξ +
            fourierTime etaC (τ - ξ) * highQuot g₂ k ξ :=
        (PeriodicXsb.fourier_add g₁.toXsb g₂.toXsb k).mono fun ξ hξ ↦ by
          by_cases hmem : ξ ∈ highMod α L k
          · simp only [highQuot, Set.indicator_of_mem hmem]
            change fourierTime etaC (τ - ξ) * ((g₁ + g₂).toXsb.fourier k ξ / _) = _
            rw [PeriodicBourgainL1.toXsb_add, hξ, add_div, mul_add]
          · simp [highQuot, hmem]
      rw [integral_congr_ae hcongr,
        integral_add (integrable_etaC_highQuot g₁ k τ) (integrable_etaC_highQuot g₂ k τ), mul_add])
    (fun c g k ↦ .of_forall fun τ ↦ by
      unfold duhamelHighConvRaw
      have hcongr : (fun ξ : ℝ ↦ fourierTime etaC (τ - ξ) * highQuot (c • g) k ξ) =ᵐ[volume]
          fun ξ : ℝ ↦ c * (fourierTime etaC (τ - ξ) * highQuot g k ξ) :=
        (PeriodicXsb.fourier_smul c g.toXsb k).mono fun ξ hξ ↦ by
          by_cases hmem : ξ ∈ highMod α L k
          · simp only [highQuot, Set.indicator_of_mem hmem]
            change fourierTime etaC (τ - ξ) * ((c • g).toXsb.fourier k ξ / _) = _
            rw [PeriodicBourgainL1.toXsb_smul, hξ]; ring
          · simp [highQuot, hmem]
      rw [integral_congr_ae hcongr, integral_const_mul]; ring)

private theorem fourier_duhamelHighConvCLM {α L s : ℝ} (g : PeriodicZ α L s) (k : ℤ) :
    (duhamelHighConvCLM α L s g).fourier k =ᵐ[volume] duhamelHighConvRaw g k :=
  fourier_mkPeriodicYCLM ..

private theorem norm_highBdryCoeff_le {α L s : ℝ} (g : PeriodicZ α L s) (k : ℤ) :
    sobWeight L s k * ‖((2 * Real.pi)⁻¹ : ℝ) * ∫ ξ : ℝ, highQuot g k ξ‖ ≤
      ((2 * Real.pi)⁻¹ * Real.sqrt 2) * ‖g.toL2L1 k‖ := by
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹),
    ← integral_inv_japBracket_norm_eq g k]
  have h1 : ‖∫ ξ : ℝ, highQuot g k ξ‖ ≤
      Real.sqrt 2 * ∫ ξ : ℝ, (japBracket (airyMod α L k ξ))⁻¹ * ‖g.fourier k ξ‖ :=
    (norm_integral_le_integral_norm _).trans ((integral_mono (integrable_highQuot g k).norm
      ((integrable_inv_japBracket_norm g k).const_mul _) (norm_highQuot_le g k)).trans_eq
      (integral_const_mul _ _))
  have hsw := sobWeight_nonneg L s k
  calc sobWeight L s k * ((2 * Real.pi)⁻¹ * ‖∫ ξ : ℝ, highQuot g k ξ‖)
      ≤ sobWeight L s k * ((2 * Real.pi)⁻¹ * (Real.sqrt 2 *
          ∫ ξ : ℝ, (japBracket (airyMod α L k ξ))⁻¹ * ‖g.fourier k ξ‖)) := by gcongr
    _ = _ := by ring

private theorem memℓ2_highBdryCoeff {α L s : ℝ} (g : PeriodicZ α L s) :
    Memℓp (fun k : ℤ ↦ ((2 * Real.pi * posScale L) ^ (-(1 / 2 : ℝ)) * scaledFreqWeight L s k : ℝ) •
      (((2 * Real.pi)⁻¹ : ℝ) * ∫ ξ : ℝ, highQuot g k ξ)) 2 :=
  ((lp.memℓp g.toL2L1).const_smul ((2 * Real.pi)⁻¹ * Real.sqrt 2)).mono' fun k ↦ by
    change ‖sobWeight L s k • _‖ ≤ ‖((2 * Real.pi)⁻¹ * Real.sqrt 2) • g.toL2L1 k‖
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sobWeight_nonneg L s k),
      Real.norm_of_nonneg (by positivity)]
    exact norm_highBdryCoeff_le g k

private def highBdryCoeffCLM (α L s : ℝ) : PeriodicZ α L s →L[ℂ] PeriodicSobolev L s :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ⟨fun k ↦ ((2 * Real.pi)⁻¹ : ℝ) * ∫ ξ : ℝ, highQuot g k ξ,
        memℓ2_highBdryCoeff g⟩
      map_add' := fun g₁ g₂ ↦ PeriodicSobolev.ext (funext fun k ↦ by
        simp only [PeriodicSobolev.coeff_add, Pi.add_apply]
        have hcongr : highQuot (g₁ + g₂) k =ᵐ[volume] fun ξ ↦ highQuot g₁ k ξ + highQuot g₂ k ξ :=
          (PeriodicXsb.fourier_add g₁.toXsb g₂.toXsb k).mono fun ξ hξ ↦ by
            by_cases hmem : ξ ∈ highMod α L k
            · simp only [highQuot, Set.indicator_of_mem hmem]
              change (g₁ + g₂).toXsb.fourier k ξ / _ = _
              rw [PeriodicBourgainL1.toXsb_add, hξ, add_div]
            · simp [highQuot, hmem]
        rw [integral_congr_ae hcongr,
          integral_add (integrable_highQuot g₁ k) (integrable_highQuot g₂ k), mul_add])
      map_smul' := fun c g ↦ PeriodicSobolev.ext (funext fun k ↦ by
        simp only [PeriodicSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hcongr : highQuot (c • g) k =ᵐ[volume] fun ξ ↦ c * highQuot g k ξ :=
          (PeriodicXsb.fourier_smul c g.toXsb k).mono fun ξ hξ ↦ by
            by_cases hmem : ξ ∈ highMod α L k
            · simp only [highQuot, Set.indicator_of_mem hmem]
              change (c • g).toXsb.fourier k ξ / _ = _
              rw [PeriodicBourgainL1.toXsb_smul, hξ]; ring
            · simp [highQuot, hmem]
        rw [integral_congr_ae hcongr, integral_const_mul]; ring) }
    ((2 * Real.pi)⁻¹ * Real.sqrt 2) fun g ↦ by
      let u : PeriodicSobolev L s :=
        ⟨fun k ↦ ((2 * Real.pi)⁻¹ : ℝ) * ∫ ξ : ℝ, highQuot g k ξ, memℓ2_highBdryCoeff g⟩
      have h1 : ‖u‖ ≤ ((2 * Real.pi)⁻¹ * Real.sqrt 2) * ‖g.toL2L1‖ := by
        refine (pow_le_pow_iff_left₀ (norm_nonneg u) (by positivity) two_ne_zero).1 ?_
        rw [mul_pow]
        have hsu : HasSum (fun k : ℤ ↦ (sobWeight L s k * ‖u.coeff k‖) ^ 2) (‖u‖ ^ 2) := by
          have h := lp.hasSum_norm (p := 2) (by norm_num) (PeriodicSobolev.toℓ2 u)
          simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
          convert h using 2 with k
          simp only [PeriodicSobolev.toℓ2_apply, norm_smul]
          change (sobWeight L s k * _) ^ 2 = (‖sobWeight L s k‖ * _) ^ 2
          rw [Real.norm_of_nonneg (sobWeight_nonneg L s k)]
        have hsy : HasSum (fun k : ℤ ↦ ‖g.toL2L1 k‖ ^ 2) (‖g.toL2L1‖ ^ 2) := by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
            lp.hasSum_norm (p := 2) (by norm_num) g.toL2L1
        refine hasSum_le (fun k ↦ ?_) hsu (hsy.mul_left (((2 * Real.pi)⁻¹ * Real.sqrt 2) ^ 2))
        rw [← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg (sobWeight_nonneg L s k) (norm_nonneg _))
          (norm_highBdryCoeff_le g k) 2
      exact h1.trans (mul_le_mul_of_nonneg_left g.norm_toL2L1_le (by positivity))

/-- Duhamel Airy operator with the canonical smooth compactly supported cutoff `etaCutoff`:
$g \mapsto \eta(t) \int_0^t S_{\alpha, L}(t - t') g(t')\,dt' \in Y^s_{\alpha, L}$, constructed via
the Colliander--Keel--Staffilani--Takaoka--Tao low/high modulation decomposition. -/
def cutoffDuhamelCLM (α L s : ℝ) : PeriodicZ α L s →L[ℂ] PeriodicY α L s :=
  duhamelLowCLM α L s + duhamelHighConvCLM α L s -
    (cutoffAiryCLM α L s).comp (highBdryCoeffCLM α L s)

/-- Universal Duhamel Airy estimate: there exists $C > 0$, independent of $\alpha, L, s$, such
that $\|\eta(t) \int_0^t S_{\alpha, L}(t - t') g(t')\,dt'\|_{Y^s_{\alpha, L}} \le
C \|g\|_{Z^s_{\alpha, L}}$. -/
theorem exists_duhamel_airy_bound :
    ∃ C > 0, ∀ (α L s : ℝ) (g : PeriodicZ α L s),
      ‖cutoffDuhamelCLM α L s g‖ ≤ C * ‖g‖ := by
  obtain ⟨C₁, hC₁, hlin⟩ := exists_linear_airy_bound
  let C : ℝ := duhamelLowConst + duhamelHighConvConst +
    C₁ * ((2 * Real.pi)⁻¹ * Real.sqrt 2) + 1
  have hC : 0 < C := by
    have h1 := duhamelLowConst_nonneg
    have h2 := duhamelHighConvConst_nonneg
    dsimp only [C]; positivity
  refine ⟨C, hC, fun α L s g ↦ ?_⟩
  have h1 : ‖duhamelLowCLM α L s g‖ ≤ duhamelLowConst * ‖g‖ := norm_mkPeriodicYCLM_le ..
  have h2 : ‖duhamelHighConvCLM α L s g‖ ≤ duhamelHighConvConst * ‖g‖ := norm_mkPeriodicYCLM_le ..
  have h3a : ‖highBdryCoeffCLM α L s g‖ ≤ ((2 * Real.pi)⁻¹ * Real.sqrt 2) * ‖g‖ :=
    ((highBdryCoeffCLM α L s).le_opNorm g).trans
      (mul_le_mul_of_nonneg_right
        (LinearMap.mkContinuous_norm_le _ (by positivity) _) (norm_nonneg g))
  have h3 : ‖cutoffAiryCLM α L s (highBdryCoeffCLM α L s g)‖ ≤
      C₁ * (((2 * Real.pi)⁻¹ * Real.sqrt 2) * ‖g‖) :=
    (hlin α L s (highBdryCoeffCLM α L s g)).trans (mul_le_mul_of_nonneg_left h3a hC₁.le)
  have htri : ‖cutoffDuhamelCLM α L s g‖ ≤ ‖duhamelLowCLM α L s g‖ + ‖duhamelHighConvCLM α L s g‖ +
      ‖cutoffAiryCLM α L s (highBdryCoeffCLM α L s g)‖ := by
    change ‖duhamelLowCLM α L s g + duhamelHighConvCLM α L s g -
      cutoffAiryCLM α L s (highBdryCoeffCLM α L s g)‖ ≤ _
    linarith [norm_sub_le (duhamelLowCLM α L s g + duhamelHighConvCLM α L s g)
      (cutoffAiryCLM α L s (highBdryCoeffCLM α L s g)),
      norm_add_le (duhamelLowCLM α L s g) (duhamelHighConvCLM α L s g)]
  dsimp only [C]; linarith [norm_nonneg g]

private theorem evalTimeAt_duhamelLowCLM_coeff (α L s : ℝ) (g : PeriodicZ α L s) (t : ℝ)
    (k : ℤ) :
    ((duhamelLowCLM α L s g).evalTimeAt t).coeff k =
      (etaCutoff t : ℂ) * (((2 * Real.pi : ℂ)⁻¹) *
        ∫ τ in lowMod α L k, duhamelKernel (airyMod α L k τ) t *
          Complex.exp (Complex.I * ((α * scaledFreq L k ^ 3 * t : ℝ) : ℂ)) * g.fourier k τ) := by
  set ω : ℝ := α * scaledFreq L k ^ 3
  rw [PeriodicY.coeff_evalTimeAt]
  have hcongr : (fun τ : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) *
        (duhamelLowCLM α L s g).fourier k τ) =ᵐ[volume]
      fun τ : ℝ ↦ ∑' m : ℕ, Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) *
        (duhamelLowCoeff g k m * fourierTime (etaPow (m + 1)) (airyMod α L k τ)) :=
    (fourier_duhamelLowCLM g k).mono fun τ hτ ↦ by
      dsimp only; rw [hτ, duhamelLowRaw, ← tsum_mul_left]
  rw [integral_congr_ae hcongr]
  set Ig : ℝ := ∫ ξ : ℝ, (japBracket (airyMod α L k ξ))⁻¹ * ‖g.fourier k ξ‖
  have hIg : 0 ≤ Ig := integral_nonneg fun _ ↦
    mul_nonneg (inv_nonneg.2 (japBracket_nonneg _)) (norm_nonneg _)
  set J₂ : ℝ := ∫ σ : ℝ, japBracket σ ^ (-2 : ℝ)
  have hne_top : (∑' m : ℕ, ∫⁻ τ : ℝ, ‖Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) *
      (duhamelLowCoeff g k m * fourierTime (etaPow (m + 1)) (airyMod α L k τ))‖ₑ) ≠ ⊤ := by
    set B : ℝ := (2 * Real.pi)⁻¹ * Real.sqrt 2 * etaPowBaseConst * Ig * J₂
    have hB : 0 ≤ B := by
      have hJ2 : 0 ≤ J₂ := integral_nonneg fun _ ↦ japBracket_rpow_nonneg _ _
      have hbase := etaPowBaseConst_pos; positivity
    have hterm (m : ℕ) : ∫⁻ τ : ℝ, ‖Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) *
          (duhamelLowCoeff g k m * fourierTime (etaPow (m + 1)) (airyMod α L k τ))‖ₑ ≤
        ENNReal.ofReal ((8 * ((4 : ℝ) ^ m / (m.factorial : ℝ))) * B) := by
      refine (lintegral_mono (g := fun τ ↦
          ENNReal.ofReal ((8 * ((4 : ℝ) ^ m / (m.factorial : ℝ))) *
            ((2 * Real.pi)⁻¹ * Real.sqrt 2 * etaPowBaseConst * Ig)) *
          ENNReal.ofReal (japBracket (airyMod α L k τ) ^ (-2 : ℝ))) fun τ ↦ ?_).trans ?_
      · dsimp only
        rw [← ofReal_norm, norm_mul, norm_cexp_I_mul, one_mul,
          ← ENNReal.ofReal_mul (by have hbase := etaPowBaseConst_pos; positivity)]
        exact ENNReal.ofReal_le_ofReal ((norm_duhamelLowTerm_le g k τ m).trans_eq (by ring))
      · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; simp_rw [airyMod_apply]
        rw [lintegral_sub_right_eq_self (fun σ ↦ ENNReal.ofReal (japBracket σ ^ (-2 : ℝ))) _,
          ← ofReal_integral_eq_lintegral_ofReal (integrable_japBracket_rpow_neg one_lt_two)
            (.of_forall fun _ ↦ japBracket_rpow_nonneg _ _),
          ← ENNReal.ofReal_mul (by have hbase := etaPowBaseConst_pos; positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        change _ * J₂ ≤ _; dsimp only [B]; linarith [show (8 * ((4 : ℝ) ^ m / (m.factorial : ℝ))) *
          ((2 * Real.pi)⁻¹ * Real.sqrt 2 * etaPowBaseConst * Ig) * J₂ =
          (8 * ((4 : ℝ) ^ m / (m.factorial : ℝ))) *
            ((2 * Real.pi)⁻¹ * Real.sqrt 2 * etaPowBaseConst * Ig * J₂) by ring]
    exact ((tsum_le_tsum hterm).trans_lt (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (((Real.summable_pow_div_factorial 4).mul_left 8).mul_right B)]
      exact ENNReal.ofReal_lt_top)).ne
  have htsum_eq : (∫ τ : ℝ, ∑' m : ℕ, Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) *
        (duhamelLowCoeff g k m * fourierTime (etaPow (m + 1)) (airyMod α L k τ))) =
      ∑' m : ℕ, ∫ τ : ℝ, Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) *
        (duhamelLowCoeff g k m * fourierTime (etaPow (m + 1)) (airyMod α L k τ)) :=
    MeasureTheory.integral_tsum (fun m ↦ ((by fun_prop : Continuous fun τ : ℝ ↦
      Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ))).mul (continuous_const.mul
      ((continuous_fourierTime_pow_mul_etaCutoff (m + 1)).comp
        (continuous_airyMod α L k)))).aestronglyMeasurable)
      hne_top
  rw [htsum_eq, ← tsum_mul_left]
  have hterm_eq (m : ℕ) : ((2 * Real.pi)⁻¹ : ℝ) *
        ∫ τ : ℝ, Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) *
          (duhamelLowCoeff g k m * fourierTime (etaPow (m + 1)) (airyMod α L k τ)) =
      (etaCutoff t : ℂ) * ((2 * Real.pi : ℂ)⁻¹ *
        ∫ ξ in lowMod α L k, ((Complex.I ^ m / ((m + 1).factorial : ℂ)) * (t : ℂ) ^ (m + 1) *
          (airyMod α L k ξ : ℂ) ^ m) *
          Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * g.fourier k ξ) := by
    have hpull : ∫ τ : ℝ, Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) *
          (duhamelLowCoeff g k m * fourierTime (etaPow (m + 1)) (airyMod α L k τ)) =
        duhamelLowCoeff g k m * ∫ τ : ℝ, Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) *
          fourierTime (etaPow (m + 1)) (τ - ω) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; rw [airyMod_apply]; ring)
    rw [hpull, ← mul_assoc, mul_comm (((2 * Real.pi)⁻¹ : ℝ) : ℂ), mul_assoc,
      fourierTime_inv_shift_eq (contDiff_pow_mul_etaCutoff (m + 1)).continuous
        (integrable_pow_mul_etaCutoff (m + 1))
        (integrable_fourierTime_pow_mul_etaCutoff (m + 1)) ω t, duhamelLowCoeff]
    have hrhs : ∫ ξ in lowMod α L k,
          ((Complex.I ^ m / ((m + 1).factorial : ℂ)) * (t : ℂ) ^ (m + 1) *
            (airyMod α L k ξ : ℂ) ^ m) * Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) *
            g.fourier k ξ =
        ((Complex.I ^ m / ((m + 1).factorial : ℂ)) * (t : ℂ) ^ (m + 1) *
            Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))) *
          ∫ ξ in lowMod α L k, (airyMod α L k ξ : ℂ) ^ m * g.fourier k ξ := by
      rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
    rw [hrhs]; simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  simp_rw [hterm_eq, tsum_mul_left]; congr 2
  have hne_top2 : (∑' m : ℕ, ∫⁻ ξ in lowMod α L k,
      ‖((Complex.I ^ m / ((m + 1).factorial : ℂ)) * (t : ℂ) ^ (m + 1) *
          (airyMod α L k ξ : ℂ) ^ m) *
        Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * g.fourier k ξ‖ₑ) ≠ ⊤ := by
    have hterm2 (m : ℕ) : ∫⁻ ξ in lowMod α L k,
          ‖((Complex.I ^ m / ((m + 1).factorial : ℂ)) * (t : ℂ) ^ (m + 1) *
              (airyMod α L k ξ : ℂ) ^ m) *
            Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * g.fourier k ξ‖ₑ ≤
        ENNReal.ofReal (|t| * (|t| ^ m / (m.factorial : ℝ))) *
          ∫⁻ ξ in lowMod α L k, ‖g.fourier k ξ‖ₑ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_lowMod α L k)] with ξ hξ
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_mul, norm_mul, norm_cexp_I_ofReal, mul_one, norm_mul, norm_mul, norm_div,
        norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have hfac : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) :=
        Nat.cast_le.2 (Nat.factorial_le (Nat.le_succ m))
      have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos m)
      have h1 : 1 / ((m + 1).factorial : ℝ) * |t| ^ (m + 1) * |airyMod α L k ξ| ^ m ≤
          |t| * (|t| ^ m / (m.factorial : ℝ)) := by
        have hp : |airyMod α L k ξ| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg _) hξ
        calc 1 / ((m + 1).factorial : ℝ) * |t| ^ (m + 1) * |airyMod α L k ξ| ^ m
            ≤ 1 / ((m + 1).factorial : ℝ) * |t| ^ (m + 1) * 1 := by gcongr
          _ ≤ 1 / (m.factorial : ℝ) * |t| ^ (m + 1) := by rw [mul_one]; gcongr
          _ = |t| * (|t| ^ m / (m.factorial : ℝ)) := by rw [pow_succ']; ring
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have htsum_fin : (∑' m : ℕ, ENNReal.ofReal (|t| * (|t| ^ m / (m.factorial : ℝ)))) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        ((Real.summable_pow_div_factorial |t|).mul_left |t|)]
      exact ENNReal.ofReal_lt_top
    exact ((tsum_le_tsum hterm2).trans_lt (by
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_lt_top htsum_fin (integrableOn_fourier_lowMod g k).2)).ne
  have hmeas_term (m : ℕ) : AEStronglyMeasurable
      (fun ξ : ℝ ↦ ((Complex.I ^ m / ((m + 1).factorial : ℂ)) * (t : ℂ) ^ (m + 1) *
          (airyMod α L k ξ : ℂ) ^ m) *
        Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * g.fourier k ξ)
      (volume.restrict (lowMod α L k)) :=
    ((((continuous_const.mul ((Complex.continuous_ofReal.comp
      (continuous_airyMod α L k)).pow m)).mul continuous_const).aestronglyMeasurable.mul
      (g.toXsb.aestronglyMeasurable_fourier k)).restrict).congr
      (.of_forall fun _ ↦ rfl)
  rw [← MeasureTheory.integral_tsum hmeas_term hne_top2]
  refine setIntegral_congr_fun (measurableSet_lowMod α L k) fun ξ _ ↦ ?_
  rw [tsum_mul_right, tsum_mul_right, ← duhamelKernel_eq_tsum]

private theorem evalTimeAt_duhamelHighConvCLM_coeff (α L s : ℝ) (g : PeriodicZ α L s) (t : ℝ)
    (k : ℤ) :
    ((duhamelHighConvCLM α L s g).evalTimeAt t).coeff k =
      (etaCutoff t : ℂ) * (((2 * Real.pi : ℂ)⁻¹) *
        ∫ ξ : ℝ, Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ)) * highQuot g k ξ) := by
  rw [PeriodicY.coeff_evalTimeAt]
  have hcongr : (fun τ : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) *
        (duhamelHighConvCLM α L s g).fourier k τ) =ᵐ[volume]
      fun τ : ℝ ↦ ((2 * Real.pi)⁻¹ : ℝ) *
        ∫ ξ : ℝ, Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) *
          (fourierTime etaC (τ - ξ) * highQuot g k ξ) :=
    (fourier_duhamelHighConvCLM g k).mono fun τ hτ ↦ by
      dsimp only; rw [hτ, duhamelHighConvRaw, mul_left_comm, integral_const_mul]
  rw [integral_congr_ae hcongr, integral_const_mul]
  have hfub : Integrable (Function.uncurry fun τ ξ : ℝ ↦
      Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) *
        (fourierTime etaC (τ - ξ) * highQuot g k ξ)) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun τ ξ : ℝ ↦
        Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) *
          (fourierTime etaC (τ - ξ) * highQuot g k ξ)) (volume.prod volume) :=
      (((by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * (t : ℂ) * (p.1 : ℂ))).mul
        (continuous_fourierTime_etaCutoff.comp
          (continuous_fst.sub continuous_snd))).aestronglyMeasurable.mul
        (aestronglyMeasurable_highQuot g k).comp_snd).congr (.of_forall fun p ↦ by
          simp only [Function.uncurry, Pi.mul_apply, Function.comp_apply, Pi.sub_apply,
            mul_assoc])
    rw [← memLp_one_iff_integrable, memLp_iff,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal one_ne_zero ENNReal.one_ne_top hmeas]
    simp only [ENNReal.toReal_one, ENNReal.rpow_one, one_div, inv_one]
    rw [lintegral_prod_symm _ hmeas.eNorm]
    have hinner (ξ : ℝ) : ∫⁻ τ : ℝ, ‖(Function.uncurry fun τ ξ : ℝ ↦
          Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) *
            (fourierTime etaC (τ - ξ) * highQuot g k ξ)) (τ, ξ)‖ₑ =
        (∫⁻ ζ : ℝ, ‖fourierTime etaC ζ‖ₑ) * ‖highQuot g k ξ‖ₑ := by
      have hpt (τ : ℝ) : ‖(Function.uncurry fun τ ξ : ℝ ↦
            Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) *
              (fourierTime etaC (τ - ξ) * highQuot g k ξ)) (τ, ξ)‖ₑ =
          ‖fourierTime etaC (τ - ξ)‖ₑ * ‖highQuot g k ξ‖ₑ := by
        dsimp only [Function.uncurry]
        rw [eNorm_mul, eNorm_mul, ← ofReal_norm, norm_cexp_I_mul, ENNReal.ofReal_one, one_mul]
      have hm : Measurable (fun τ : ℝ ↦ ‖fourierTime etaC (τ - ξ)‖ₑ) :=
        (continuous_fourierTime_etaCutoff.comp
          (continuous_id.sub continuous_const)).eNorm.measurable
      simp_rw [hpt]; rw [lintegral_mul_const _ hm,
        lintegral_sub_right_eq_self (fun ζ ↦ ‖fourierTime etaC ζ‖ₑ) ξ]
    simp_rw [hinner]
    rw [lintegral_const_mul' _ _ (show ∫⁻ ζ : ℝ, ‖fourierTime etaC ζ‖ₑ ≠ ⊤ from
      integrable_fourierTime_etaCutoff.2.ne)]
    exact ENNReal.mul_lt_top integrable_fourierTime_etaCutoff.2 (integrable_highQuot g k).2
  rw [integral_integral_swap hfub, mul_left_comm, ← integral_const_mul]
  have hinner (ξ : ℝ) : ((2 * Real.pi)⁻¹ : ℝ) *
        ∫ τ : ℝ, Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) *
          (fourierTime etaC (τ - ξ) * highQuot g k ξ) =
      (etaCutoff t : ℂ) * (Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ)) * highQuot g k ξ) := by
    have hpull : ∫ τ : ℝ, Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) *
          (fourierTime etaC (τ - ξ) * highQuot g k ξ) =
        (∫ τ : ℝ, Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) * fourierTime etaC (τ - ξ)) *
          highQuot g k ξ := by
      rw [← integral_mul_const]
      exact integral_congr_ae (.of_forall fun _ ↦ (mul_assoc _ _ _).symm)
    rw [hpull, ← mul_assoc, fourierTime_inv_shift_eq contDiff_ofReal_etaCutoff.continuous
      integrable_ofReal_etaCutoff integrable_fourierTime_etaCutoff ξ t,
      show Complex.I * ((ξ * t : ℝ) : ℂ) = Complex.I * (t : ℂ) * (ξ : ℂ) by push_cast; ring]
    ring
  simp_rw [hinner]; rw [integral_const_mul]
  simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring

/-- Exact time-slice Fourier coefficient formula for the Duhamel Airy operator. -/
theorem evalTimeAt_cutoffDuhamelCLM_coeff (α L s : ℝ) (g : PeriodicZ α L s) (t : ℝ) (k : ℤ) :
    ((cutoffDuhamelCLM α L s g).evalTimeAt t).coeff k =
      (etaCutoff t : ℂ) * (((2 * Real.pi : ℂ)⁻¹) *
        ∫ τ : ℝ, duhamelKernel (airyMod α L k τ) t *
          Complex.exp (Complex.I * ((α * scaledFreq L k ^ 3 * t : ℝ) : ℂ)) * g.fourier k τ) := by
  set ω : ℝ := α * scaledFreq L k ^ 3
  have hsplit_eval : ((cutoffDuhamelCLM α L s g).evalTimeAt t).coeff k =
      ((duhamelLowCLM α L s g).evalTimeAt t).coeff k +
        ((duhamelHighConvCLM α L s g).evalTimeAt t).coeff k -
        ((cutoffAiryCLM α L s (highBdryCoeffCLM α L s g)).evalTimeAt t).coeff k := by
    have heq : (cutoffDuhamelCLM α L s g).evalTimeAt t =
        (duhamelLowCLM α L s g).evalTimeAt t + (duhamelHighConvCLM α L s g).evalTimeAt t -
          (cutoffAiryCLM α L s (highBdryCoeffCLM α L s g)).evalTimeAt t := by
      rw [← PeriodicY.evalTimeAtCLM_apply t (cutoffDuhamelCLM α L s g), cutoffDuhamelCLM]
      change PeriodicY.evalTimeAtCLM t (duhamelLowCLM α L s g + duhamelHighConvCLM α L s g -
        cutoffAiryCLM α L s (highBdryCoeffCLM α L s g)) = _
      simp only [map_sub, map_add, PeriodicY.evalTimeAtCLM_apply]
    simpa [PeriodicSobolev.coeff_sub, PeriodicSobolev.coeff_add] using
      congrArg (fun f : PeriodicSobolev L s ↦ f.coeff k) heq
  have hhigh_bdry : ((cutoffAiryCLM α L s (highBdryCoeffCLM α L s g)).evalTimeAt t).coeff k =
      (etaCutoff t : ℂ) * (((2 * Real.pi : ℂ)⁻¹) *
        ∫ ξ : ℝ, Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * highQuot g k ξ) := by
    rw [evalTimeAt_cutoffAiryCLM, PeriodicSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul,
      airyGroup_coeff, integral_const_mul]
    change _ * (Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) *
      (((2 * Real.pi)⁻¹ : ℝ) * ∫ ξ : ℝ, highQuot g k ξ)) = _
    simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  have hhigh : ((duhamelHighConvCLM α L s g).evalTimeAt t).coeff k -
        ((cutoffAiryCLM α L s (highBdryCoeffCLM α L s g)).evalTimeAt t).coeff k =
      (etaCutoff t : ℂ) * (((2 * Real.pi : ℂ)⁻¹) *
        ∫ τ in highMod α L k, duhamelKernel (airyMod α L k τ) t *
          Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * g.fourier k τ) := by
    rw [evalTimeAt_duhamelHighConvCLM_coeff, hhigh_bdry, ← mul_sub, ← mul_sub]
    have hi1 : Integrable (fun ξ : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ)) *
        highQuot g k ξ) volume :=
      (integrable_highQuot g k).norm.mono'
        ((by fun_prop : Continuous fun ξ : ℝ ↦
          Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ))).aestronglyMeasurable.mul
          (aestronglyMeasurable_highQuot g k))
        (.of_forall fun ξ ↦ by rw [norm_mul, norm_cexp_I_mul, one_mul])
    rw [← integral_sub hi1 ((integrable_highQuot g k).const_mul _)]
    congr 2; rw [← integral_indicator (measurableSet_highMod α L k)]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_); dsimp only
    by_cases hξ : ξ ∈ highMod α L k
    · rw [Set.indicator_of_mem hξ, highQuot, Set.indicator_of_mem hξ]
      have hne : airyMod α L k ξ ≠ 0 := fun h0 ↦ by
        simp only [highMod, Set.mem_ofPred_eq, h0, abs_zero] at hξ; linarith
      simp only [duhamelKernel_apply, hne, ↓reduceIte]
      rw [show Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ)) =
        Complex.exp (Complex.I * ((t * airyMod α L k ξ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) by
        rw [← Complex.exp_add]; congr 1; simp only [airyMod_apply, ω]; push_cast; ring]; ring
    · simp [highQuot, hξ]
  rw [hsplit_eval, add_sub_assoc, evalTimeAt_duhamelLowCLM_coeff, hhigh, ← mul_add, ← mul_add]
  congr 2
  have hint_full : Integrable (fun τ : ℝ ↦ duhamelKernel (airyMod α L k τ) t *
      Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * g.fourier k τ) volume := by
    have hdk_le (σ : ℝ) : ‖duhamelKernel σ t‖ ≤ max |t| 2 * Real.sqrt 2 * (japBracket σ)⁻¹ := by
      by_cases hσ : |σ| ≤ 1
      · have h1 : ‖duhamelKernel σ t‖ ≤ |t| := by
          rw [duhamelKernel_eq_intervalIntegral]
          exact (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun _ _ ↦ by
            rw [norm_cexp_I_ofReal]).trans (by rw [one_mul, sub_zero])
        calc ‖duhamelKernel σ t‖ ≤ |t| * 1 := by rw [mul_one]; exact h1
          _ ≤ max |t| 2 * (Real.sqrt 2 * (japBracket σ)⁻¹) :=
            mul_le_mul (le_max_left _ _) (one_le_sqrt_two_inv_japBracket hσ) zero_le_one
              (by positivity)
          _ = _ := by ring
      · push Not at hσ
        have hne : σ ≠ 0 := fun h0 ↦ by subst h0; simp at hσ; linarith
        rw [duhamelKernel_apply, ite_eq_right_iff.2 fun h ↦ absurd h hne, norm_div, norm_mul,
          Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv]
        have hnum : ‖Complex.exp (Complex.I * ((t * σ : ℝ) : ℂ)) - 1‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by rw [norm_cexp_I_ofReal, norm_one]; norm_num)
        have hnn : 0 ≤ Real.sqrt 2 * (japBracket σ)⁻¹ :=
          mul_nonneg (Real.sqrt_nonneg 2) (inv_nonneg.2 (japBracket_nonneg σ))
        calc ‖Complex.exp (Complex.I * ((t * σ : ℝ) : ℂ)) - 1‖ * |σ|⁻¹
            ≤ 2 * (Real.sqrt 2 * (japBracket σ)⁻¹) :=
              mul_le_mul hnum (inv_abs_le_sqrt_two_inv_japBracket hσ) (inv_nonneg.2 (abs_nonneg _))
                zero_le_two
          _ ≤ max |t| 2 * (Real.sqrt 2 * (japBracket σ)⁻¹) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hnn
          _ = _ := by ring
    have hmeas_dk : Measurable (fun τ : ℝ ↦ duhamelKernel (airyMod α L k τ) t) :=
      Measurable.ite (isClosed_eq (continuous_airyMod α L k) continuous_const).measurableSet
        measurable_const (((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.mul
            (continuous_airyMod α L k))))).sub continuous_const).measurable.div
          (measurable_const.mul (Complex.continuous_ofReal.comp
            (continuous_airyMod α L k)).measurable))
    refine ((integrable_inv_japBracket_norm g k).const_mul (max |t| 2 * Real.sqrt 2)).mono'
      ((hmeas_dk.aestronglyMeasurable.mul aestronglyMeasurable_const).mul
        (g.toXsb.aestronglyMeasurable_fourier k)) (.of_forall fun τ ↦ ?_)
    rw [norm_mul, norm_mul, norm_cexp_I_ofReal, mul_one]
    exact (mul_le_mul_of_nonneg_right (hdk_le (airyMod α L k τ)) (norm_nonneg _)).trans_eq
      (mul_assoc ..)
  rw [highMod_eq_compl_lowMod, integral_add_compl (measurableSet_lowMod α L k) hint_full]

/-- The Duhamel solution vanishes at $t = 0$. -/
@[simp]
theorem evalTimeAt_cutoffDuhamelCLM_zero (α L s : ℝ) (g : PeriodicZ α L s) :
    (cutoffDuhamelCLM α L s g).evalTimeAt 0 = 0 := by
  ext k; rw [evalTimeAt_cutoffDuhamelCLM_coeff, PeriodicSobolev.coeff_zero, Pi.zero_apply]; simp

/-- Time-domain Duhamel integral formula: when `g.fourier k` is integrable and `G` represents
its inverse temporal Fourier transform on mode $k$, the Duhamel operator agrees with
$\eta(t) \int_0^t S_{\alpha, L}(t - t') G(t')\,dt'$. -/
theorem evalTimeAt_cutoffDuhamelCLM_eq_integral (α L s : ℝ) (g : PeriodicZ α L s)
    (G : ℝ → PeriodicSobolev L s) (k : ℤ) (hg : Integrable (g.fourier k) volume)
    (hG : ∀ t' : ℝ, (G t').coeff k =
      ((2 * Real.pi)⁻¹ : ℝ) *
        ∫ τ : ℝ, Complex.exp (Complex.I * (t' : ℂ) * (τ : ℂ)) * g.fourier k τ)
    (t : ℝ) :
    ((cutoffDuhamelCLM α L s g).evalTimeAt t).coeff k =
      (etaCutoff t : ℂ) *
        ∫ t' in (0 : ℝ)..t, (airyGroup α L s (t - t') (G t')).coeff k := by
  rw [evalTimeAt_cutoffDuhamelCLM_coeff]; congr 1
  set ω : ℝ := α * scaledFreq L k ^ 3
  have hinner (t' : ℝ) : (airyGroup α L s (t - t') (G t')).coeff k =
      ((2 * Real.pi : ℂ)⁻¹) * ∫ τ : ℝ,
        Complex.exp (Complex.I * ((ω * (t - t') : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (t' : ℂ) * (τ : ℂ)) * g.fourier k τ := by
    rw [airyGroup_coeff, hG t', ← mul_assoc, mul_comm (Complex.exp _), mul_assoc,
      ← integral_const_mul]
    simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1; exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only [ω]; push_cast; ring)
  simp_rw [hinner, intervalIntegral.integral_const_mul]; congr 1
  have hfub : Integrable (Function.uncurry fun t' τ : ℝ ↦
      Complex.exp (Complex.I * ((ω * (t - t') : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (t' : ℂ) * (τ : ℂ)) * g.fourier k τ)
      ((volume.restrict (Set.uIoc 0 t)).prod volume) :=
    ((integrableOn_const (by simp) : Integrable (fun _ : ℝ ↦ (1 : ℝ)) _).mul_prod hg.norm).mono'
      ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * ((ω * (t - p.1) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (p.1 : ℂ) * (p.2 : ℂ))).aestronglyMeasurable.mul
        (g.toXsb.aestronglyMeasurable_fourier k).comp_snd)
      (.of_forall fun p ↦ by
        simp only [Function.uncurry, norm_mul, norm_cexp_I_ofReal, norm_cexp_I_mul,
          one_mul, le_rfl])
  rw [intervalIntegral_integral_swap hfub]
  refine integral_congr_ae (.of_forall fun τ ↦ ?_); dsimp only
  rw [intervalIntegral.integral_mul_const, duhamelKernel_eq_intervalIntegral,
    ← intervalIntegral.integral_mul_const]
  congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
  simp only [airyMod_apply, ω]; push_cast; ring

/-- `cutoffDuhamelCLM` preserves the zero-mean property. -/
theorem hasZeroMean_cutoffDuhamelCLM (α L s : ℝ) {g : PeriodicZ α L s} (hg : g.HasZeroMean) :
    (cutoffDuhamelCLM α L s g).HasZeroMean := by
  have hg0 : g.fourier 0 =ᵐ[volume] 0 := (PeriodicBourgainL1.hasZeroMean_iff g).1 hg
  have hlow0 : (duhamelLowCLM α L s g).toXsb.fourier 0 =ᵐ[volume] 0 :=
    (fourier_duhamelLowCLM g 0).trans (.of_forall fun τ ↦ by
      have hc (m : ℕ) : duhamelLowCoeff g 0 m = 0 := by
        unfold duhamelLowCoeff
        have hz : (fun ξ : ℝ ↦ (airyMod α L 0 ξ : ℂ) ^ m * g.fourier 0 ξ) =ᵐ[volume.restrict
            (lowMod α L 0)] fun _ ↦ (0 : ℂ) :=
          ae_restrict_of_ae (hg0.mono fun ξ hξ ↦ by dsimp only; rw [hξ, Pi.zero_apply, mul_zero])
        rw [integral_congr_ae hz, integral_zero, mul_zero, mul_zero]
      simp [duhamelLowRaw, hc])
  have hhq0 : highQuot g 0 =ᵐ[volume] fun _ ↦ (0 : ℂ) :=
    hg0.mono fun ξ hξ ↦ by by_cases hm : ξ ∈ highMod α L 0 <;> simp [highQuot, hm, hξ]
  have hconv0 : (duhamelHighConvCLM α L s g).toXsb.fourier 0 =ᵐ[volume] 0 :=
    (fourier_duhamelHighConvCLM g 0).trans (.of_forall fun τ ↦ by
      unfold duhamelHighConvRaw
      have hz : (fun ξ : ℝ ↦ fourierTime etaC (τ - ξ) * highQuot g 0 ξ) =ᵐ[volume]
          fun _ ↦ (0 : ℂ) := hhq0.mono fun ξ hξ ↦ by dsimp only at hξ ⊢; rw [hξ, mul_zero]
      rw [integral_congr_ae hz, integral_zero, mul_zero]; rfl)
  have hbdry0 : (cutoffAiryCLM α L s (highBdryCoeffCLM α L s g)).toXsb.fourier 0 =ᵐ[volume] 0 :=
    (PeriodicBourgainL1.hasZeroMean_iff _).1 (hasZeroMean_cutoffAiryCLM α L s (by
      rw [PeriodicSobolev.hasZeroMean_iff]
      change ((2 * Real.pi)⁻¹ : ℝ) * ∫ ξ : ℝ, highQuot g 0 ξ = 0
      rw [integral_congr_ae hhq0, integral_zero, mul_zero]))
  rw [PeriodicBourgainL1.hasZeroMean_iff]
  change ((duhamelLowCLM α L s g + duhamelHighConvCLM α L s g) -
    cutoffAiryCLM α L s (highBdryCoeffCLM α L s g)).toXsb.fourier 0 =ᵐ[volume] 0
  rw [PeriodicBourgainL1.toXsb_sub, PeriodicBourgainL1.toXsb_add]
  filter_upwards [PeriodicXsb.fourier_sub
      ((duhamelLowCLM α L s g).toXsb + (duhamelHighConvCLM α L s g).toXsb)
      (cutoffAiryCLM α L s (highBdryCoeffCLM α L s g)).toXsb 0,
    PeriodicXsb.fourier_add (duhamelLowCLM α L s g).toXsb (duhamelHighConvCLM α L s g).toXsb 0,
    hlow0, hconv0, hbdry0] with τ h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5]; simp

/-- `cutoffDuhamelCLM` preserves real-valuedness. -/
theorem isRealValued_cutoffDuhamelCLM (α L s : ℝ) {g : PeriodicZ α L s} (hg : g.IsRealValued) :
    (cutoffDuhamelCLM α L s g).IsRealValued := by
  have hg_real := (PeriodicBourgainL1.isRealValued_iff g).1 hg
  have hhq_real (k : ℤ) : (fun ξ : ℝ ↦ highQuot g (-k) (-ξ)) =ᵐ[volume]
      fun ξ : ℝ ↦ star (highQuot g k ξ) := (hg_real k).mono fun ξ hξ ↦ by
    dsimp only
    change g.fourier (-k) (-ξ) = star (g.fourier k ξ) at hξ
    have hmem : (-ξ ∈ highMod α L (-k)) ↔ (ξ ∈ highMod α L k) := by
      simp only [highMod, Set.mem_ofPred_eq, airyMod_neg, abs_neg]
    by_cases hm : ξ ∈ highMod α L k
    · rw [highQuot, Set.indicator_of_mem (hmem.2 hm), highQuot, Set.indicator_of_mem hm, hξ,
        airyMod_neg, Complex.ofReal_neg, star_div₀, star_mul', Complex.star_def,
        Complex.conj_I, Complex.conj_ofReal]; ring
    · rw [highQuot, Set.indicator_of_notMem (mt hmem.1 hm), highQuot, Set.indicator_of_notMem hm,
        star_zero]
  have hlow_real (k : ℤ) : (fun τ : ℝ ↦ (duhamelLowCLM α L s g).toXsb.fourier (-k) (-τ)) =ᵐ[volume]
      fun τ : ℝ ↦ star ((duhamelLowCLM α L s g).toXsb.fourier k τ) := by
    have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
      (fourier_duhamelLowCLM g (-k))
    filter_upwards [hneg, fourier_duhamelLowCLM g k] with τ h1 h2
    change (duhamelLowCLM α L s g).toXsb.fourier (-k) (-τ) = _ at h1
    change (duhamelLowCLM α L s g).toXsb.fourier k τ = _ at h2
    rw [h1, h2]
    have hc (m : ℕ) : duhamelLowCoeff g (-k) m = star (duhamelLowCoeff g k m) := by
      unfold duhamelLowCoeff
      have hneg_int : ∫ ξ in lowMod α L (-k), (airyMod α L (-k) ξ : ℂ) ^ m * g.fourier (-k) ξ =
          ∫ ξ in lowMod α L k, (airyMod α L (-k) (-ξ) : ℂ) ^ m * g.fourier (-k) (-ξ) := by
        rw [← integral_indicator (measurableSet_lowMod α L (-k)), ← integral_neg_eq_self,
          ← integral_indicator (measurableSet_lowMod α L k)]
        refine integral_congr_ae (.of_forall fun ξ ↦ ?_); dsimp only
        have hm : (-ξ ∈ lowMod α L (-k)) ↔ (ξ ∈ lowMod α L k) := by
          simp only [lowMod, Set.mem_ofPred_eq, airyMod_neg, abs_neg]
        by_cases h : ξ ∈ lowMod α L k
        · rw [Set.indicator_of_mem (hm.2 h), Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem (mt hm.1 h), Set.indicator_of_notMem h]
      have hcongr_low : (fun ξ : ℝ ↦ (airyMod α L (-k) (-ξ) : ℂ) ^ m * g.fourier (-k) (-ξ)) =ᵐ[
            volume.restrict (lowMod α L k)]
          fun ξ : ℝ ↦ (-1 : ℂ) ^ m *
            (starRingEnd ℂ) ((airyMod α L k ξ : ℂ) ^ m * g.fourier k ξ) :=
        ae_restrict_of_ae ((hg_real k).mono fun ξ hξ ↦ by
          dsimp only
          change g.fourier (-k) (-ξ) = star (g.fourier k ξ) at hξ
          rw [airyMod_neg, Complex.ofReal_neg, neg_eq_neg_one_mul, mul_pow, hξ, map_mul, map_pow,
            Complex.conj_ofReal, Complex.star_def]; ring)
      rw [hneg_int, integral_congr_ae hcongr_low, integral_const_mul, integral_conj,
        star_mul', star_mul', star_div₀, star_pow, Complex.star_def, Complex.conj_I,
        Complex.conj_natCast, Complex.conj_ofReal,
        show (-Complex.I) ^ m = (-1 : ℂ) ^ m * Complex.I ^ m by rw [neg_eq_neg_one_mul, mul_pow]]
      ring
    unfold duhamelLowRaw
    have hconj_tsum :
        (starRingEnd ℂ)
          (∑' m : ℕ, duhamelLowCoeff g k m * fourierTime (etaPow (m + 1)) (airyMod α L k τ)) =
        ∑' m : ℕ, (starRingEnd ℂ)
          (duhamelLowCoeff g k m * fourierTime (etaPow (m + 1)) (airyMod α L k τ)) :=
      Complex.conjCLE.toContinuousLinearMap.map_tsum (summable_duhamelLowTerm g k τ)
    rw [Complex.star_def, hconj_tsum]
    refine tsum_congr fun m ↦ ?_
    simp only [map_mul, airyMod_neg, hc m, fourierTime_pow_mul_etaCutoff_neg, Complex.star_def]
  have hconv_real (k : ℤ) :
      (fun τ : ℝ ↦ (duhamelHighConvCLM α L s g).toXsb.fourier (-k) (-τ)) =ᵐ[volume]
        fun τ : ℝ ↦ star ((duhamelHighConvCLM α L s g).toXsb.fourier k τ) := by
    have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
      (fourier_duhamelHighConvCLM g (-k))
    filter_upwards [hneg, fourier_duhamelHighConvCLM g k] with τ h1 h2
    change (duhamelHighConvCLM α L s g).toXsb.fourier (-k) (-τ) = _ at h1
    change (duhamelHighConvCLM α L s g).toXsb.fourier k τ = _ at h2
    rw [h1, h2, duhamelHighConvRaw, duhamelHighConvRaw, star_mul', Complex.star_def,
      Complex.conj_ofReal, ← integral_neg_eq_self, ← integral_conj]
    congr 1; refine integral_congr_ae ((hhq_real k).mono fun ξ hξ ↦ ?_)
    dsimp only at hξ ⊢; rw [hξ, show -τ - -ξ = -(τ - ξ) by ring, map_mul]
    congr 1; rw [← etaPow_zero]; exact fourierTime_pow_mul_etaCutoff_neg 0 (τ - ξ)
  have hbdry_real (k : ℤ) :
      (fun τ : ℝ ↦
        (cutoffAiryCLM α L s (highBdryCoeffCLM α L s g)).toXsb.fourier (-k) (-τ)) =ᵐ[volume]
        fun τ : ℝ ↦ star ((cutoffAiryCLM α L s (highBdryCoeffCLM α L s g)).toXsb.fourier k τ) :=
    (PeriodicBourgainL1.isRealValued_iff _).1 (isRealValued_cutoffAiryCLM α L s (by
      rw [PeriodicSobolev.isRealValued_iff]; intro k
      change ((2 * Real.pi)⁻¹ : ℝ) * ∫ ξ : ℝ, highQuot g (-k) ξ =
        star (((2 * Real.pi)⁻¹ : ℝ) * ∫ ξ : ℝ, highQuot g k ξ)
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← integral_neg_eq_self,
        ← integral_conj]
      congr 1; exact integral_congr_ae (hhq_real k))) k
  rw [PeriodicBourgainL1.isRealValued_iff]; intro k
  have hsub_neg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    (PeriodicXsb.fourier_sub
      ((duhamelLowCLM α L s g).toXsb + (duhamelHighConvCLM α L s g).toXsb)
      (cutoffAiryCLM α L s (highBdryCoeffCLM α L s g)).toXsb (-k))
  have hadd_neg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    (PeriodicXsb.fourier_add (duhamelLowCLM α L s g).toXsb (duhamelHighConvCLM α L s g).toXsb (-k))
  filter_upwards [hsub_neg, hadd_neg,
    PeriodicXsb.fourier_sub
      ((duhamelLowCLM α L s g).toXsb + (duhamelHighConvCLM α L s g).toXsb)
      (cutoffAiryCLM α L s (highBdryCoeffCLM α L s g)).toXsb k,
    PeriodicXsb.fourier_add (duhamelLowCLM α L s g).toXsb (duhamelHighConvCLM α L s g).toXsb k,
    hlow_real k, hconv_real k, hbdry_real k] with τ h1 h2 h3 h4 h5 h6 h7
  change ((duhamelLowCLM α L s g + duhamelHighConvCLM α L s g) -
    cutoffAiryCLM α L s (highBdryCoeffCLM α L s g)).toXsb.fourier (-k) (-τ) =
    star (((duhamelLowCLM α L s g + duhamelHighConvCLM α L s g) -
      cutoffAiryCLM α L s (highBdryCoeffCLM α L s g)).toXsb.fourier k τ)
  rw [PeriodicBourgainL1.toXsb_sub, PeriodicBourgainL1.toXsb_add, h1, h2, h3, h4, h5, h6, h7]
  simp

end DuhamelAiryEstimate

end MeasureTheory
