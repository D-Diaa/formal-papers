/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BourgainSpace.PeriodicSobolev
public import PaperLib.Analysis.FractionalCalculus.WeylFourier
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Modulated Discrete Bourgain Spaces and Mode Duhamel Operators

This module develops phase-twisted temporal Fourier--Lebesgue norms, discrete modulated Bourgain
spaces $X^s_{q,r,\gamma}(\Lambda)$ over an arbitrary real dispersion sequence
$\Lambda \colon \mathbb{N} \to \mathbb{R}$, dyadic Littlewood--Paley envelope norms, and
inhomogeneous / time-localized mode Duhamel operators:

1. **Angular and phase-twisted temporal Fourier transforms**: `MeasureTheory.angularFourier` and
   `MeasureTheory.twistedFourier`, with exact frequency-shift and phase-cancellation identities.
2. **Weighted Fourier--Lebesgue norms and H\"older $L^1$ embedding**: extended (`ℝ≥0∞`) and real
   norms `MeasureTheory.fourierLebesgueENorm`, `MeasureTheory.twistedFourierLebesgueENorm`, and
   `MeasureTheory.twistedFLInterENorm`, weight monotonicity, and the quantitative H\"older $L^1$
   bound for $1 < q < \infty$ and $\gamma > 1 - 1 / q$.
3. **Discrete modulated Bourgain spaces, dyadic envelopes, and Duhamel operators**:
   `MeasureTheory.discreteBourgainENorm` (defined purely in `ℝ≥0∞` without inner `.toReal`
   truncation), Hilbertian specialization `MeasureTheory.discreteXsbENorm`, spatial regularity
   monotonicity, mode projectors, dyadic $H^\sigma$ envelope norm `MeasureTheory.dyadicHsENorm`,
   and local agreement of `MeasureTheory.modeCutoffDuhamel` with `MeasureTheory.modeDuhamel` on
   $[-R T, R T]$ (in particular $[-T / 2, T / 2]$).

## Main declarations

* `MeasureTheory.twistedFourier`, `MeasureTheory.twistedFourier_def`,
  `MeasureTheory.twistedFourier_eq_angularFourier_sub`,
  `MeasureTheory.twistedFourier_mul_neg_phase`
* `MeasureTheory.fourierLebesgueENorm`, `MeasureTheory.fourierLebesgueNorm`,
  `MeasureTheory.twistedFourierLebesgueENorm`, `MeasureTheory.twistedFourierLebesgueNorm`,
  `MeasureTheory.twistedFLInterENorm`, `MeasureTheory.twistedFLInterNorm`,
  `MeasureTheory.twistedFourierLebesgueENorm_mono_weight`,
  `MeasureTheory.lintegral_enorm_twistedFourier_le`,
  `MeasureTheory.integrable_twistedFourier_of_lt_top`
* `MeasureTheory.discreteBourgainENorm`, `MeasureTheory.discreteBourgainNorm`,
  `MeasureTheory.discreteXsbENorm`, `MeasureTheory.discreteXsbNorm`,
  `MeasureTheory.discreteBourgainENorm_mono_reg`
* `MeasureTheory.modeSpectralProj`, `MeasureTheory.modeDyadicProj`, `MeasureTheory.modeDiagMul`,
  `MeasureTheory.IsDyadicNat`, `MeasureTheory.dyadicHsENorm`, `MeasureTheory.dyadicHsNorm`,
  `MeasureTheory.modeDuhamel`, `MeasureTheory.modeCutoffDuhamel`,
  `MeasureTheory.modeCutoffDuhamel_eq_modeDuhamel_of_le`,
  `MeasureTheory.modeCutoffDuhamel_eq_modeDuhamel`
-/

public section

noncomputable section

namespace MeasureTheory

open Complex Filter Real Set Topology
open scoped ENNReal

/-! ### 1. Angular and Phase-Twisted Temporal Fourier--Lebesgue Norms -/

section FourierLebesgue

/-- Phase-twisted temporal Fourier transform
$(\mathcal{F}_{t,\omega} F)(\kappa) = (\mathcal{F}_t(e^{i t \omega} F))(\kappa)$ built on top of
`MeasureTheory.angularFourier`. -/
@[expose] def twistedFourier (ω : ℝ) (F : ℝ → ℂ) (κ : ℝ) : ℂ :=
  angularFourier (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) * F t) κ

/-- Unfolding formula for `MeasureTheory.twistedFourier`. -/
theorem twistedFourier_def (ω : ℝ) (F : ℝ → ℂ) (κ : ℝ) :
    twistedFourier ω F κ =
      angularFourier (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) * F t) κ := rfl

@[simp, grind =]
theorem twistedFourier_zero_right (ω κ : ℝ) : twistedFourier ω 0 κ = 0 := by
  simp [twistedFourier_def, angularFourier_def]

/-- Frequency-shift identity $(\mathcal{F}_{t,\omega} F)(\kappa) =
(\mathcal{F}_t F)(\kappa - \omega)$. -/
theorem twistedFourier_eq_angularFourier_sub (ω : ℝ) (F : ℝ → ℂ) (κ : ℝ) :
    twistedFourier ω F κ = angularFourier F (κ - ω) := by
  simp only [twistedFourier_def, angularFourier_def]
  congr 1; ext t
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Phase-cancellation identity $\mathcal{F}_{t,\omega}(e^{-i t \omega} G)(\kappa) =
(\mathcal{F}_t G)(\kappa)$. -/
theorem twistedFourier_mul_neg_phase (ω : ℝ) (G : ℝ → ℂ) (κ : ℝ) :
    twistedFourier ω (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) * (ω : ℂ)) * G t) κ =
      angularFourier G κ := by
  simp only [twistedFourier_def, angularFourier_def]
  congr 1; ext t
  have hexp : Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) *
      (Complex.exp (-Complex.I * (t : ℂ) * (ω : ℂ)) * G t) = G t := by
    rw [← mul_assoc, ← Complex.exp_add, show Complex.I * (t : ℂ) * (ω : ℂ) +
      (-Complex.I * (t : ℂ) * (ω : ℂ)) = 0 by ring, Complex.exp_zero, one_mul]
  rw [hexp]

/-- Extended weighted Fourier--Lebesgue norm
$\|\langle \kappa \rangle^\gamma (\mathcal{F}_t F)(\kappa)\|_{L^q(\mathbb{R})}$ in `ℝ≥0∞`. -/
@[expose] def fourierLebesgueENorm (q : ℝ≥0∞) (γ : ℝ) (F : ℝ → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun κ : ℝ ↦ (japBracket κ ^ γ : ℝ) • angularFourier F κ) q volume

/-- Real-valued weighted Fourier--Lebesgue norm. -/
@[expose] def fourierLebesgueNorm (q : ℝ≥0∞) (γ : ℝ) (F : ℝ → ℂ) : ℝ :=
  (fourierLebesgueENorm q γ F).toReal

/-- Extended phase-twisted Fourier--Lebesgue norm
$\|\langle \kappa \rangle^\gamma (\mathcal{F}_{t,\omega} F)(\kappa)\|_{L^q(\mathbb{R})}$ in `ℝ≥0∞`.
-/
@[expose] def twistedFourierLebesgueENorm (ω : ℝ) (q : ℝ≥0∞) (γ : ℝ) (F : ℝ → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun κ : ℝ ↦ (japBracket κ ^ γ : ℝ) • twistedFourier ω F κ) q volume

@[simp]
theorem twistedFourierLebesgueENorm_zero (ω : ℝ) (q : ℝ≥0∞) (γ : ℝ) :
    twistedFourierLebesgueENorm ω q γ 0 = 0 := by
  simp [twistedFourierLebesgueENorm]

/-- Real-valued phase-twisted Fourier--Lebesgue norm. -/
@[expose] def twistedFourierLebesgueNorm (ω : ℝ) (q : ℝ≥0∞) (γ : ℝ) (F : ℝ → ℂ) : ℝ :=
  (twistedFourierLebesgueENorm ω q γ F).toReal

/-- Extended intersection norm $\|F\|_{FL_\omega^{q,\gamma} \cap FL_\omega^{2,b}}$ in `ℝ≥0∞`. -/
@[expose] def twistedFLInterENorm (ω : ℝ) (q : ℝ≥0∞) (γ b : ℝ) (F : ℝ → ℂ) : ℝ≥0∞ :=
  twistedFourierLebesgueENorm ω q γ F + twistedFourierLebesgueENorm ω 2 b F

/-- Real-valued intersection norm $\|F\|_{FL_\omega^{q,\gamma} \cap FL_\omega^{2,b}}$. -/
@[expose] def twistedFLInterNorm (ω : ℝ) (q : ℝ≥0∞) (γ b : ℝ) (F : ℝ → ℂ) : ℝ :=
  (twistedFLInterENorm ω q γ b F).toReal

/-- Monotonicity of `twistedFourierLebesgueENorm` in the modulation weight $\gamma$. -/
theorem twistedFourierLebesgueENorm_mono_weight {ω : ℝ} {q : ℝ≥0∞} {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂)
    {F : ℝ → ℂ} (hF : AEStronglyMeasurable (twistedFourier ω F) volume) :
    twistedFourierLebesgueENorm ω q γ₁ F ≤ twistedFourierLebesgueENorm ω q γ₂ F := by
  have hm : AEStronglyMeasurable (fun κ : ℝ ↦ (japBracket κ ^ γ₁ : ℝ) • twistedFourier ω F κ)
      volume :=
    ((continuous_japBracket.rpow_const fun _ ↦ Or.inl (japBracket_pos _).ne').aestronglyMeasurable
      ).smul hF
  refine eLpNorm_mono hm fun κ ↦ ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (japBracket_rpow_nonneg _ _),
    Real.norm_of_nonneg (japBracket_rpow_nonneg _ _)]
  exact mul_le_mul_of_nonneg_right (japBracket_rpow_mono κ hγ) (norm_nonneg _)

/-- Quantitative H\"older $L^1_\kappa$ bound for `twistedFourier ω F` in terms of
`twistedFourierLebesgueENorm` whenever $1 < q < \infty$ and $1 - 1 / q < \gamma$. -/
theorem lintegral_enorm_twistedFourier_le {ω q γ : ℝ} (hq : 1 < q) (hγ : 1 - 1 / q < γ)
    {F : ℝ → ℂ} (hF : AEStronglyMeasurable (twistedFourier ω F) volume) :
    ∫⁻ κ : ℝ, ‖twistedFourier ω F κ‖ₑ ≤
      ENNReal.ofReal ((Real.sqrt 2) ^ γ * (2 / (γ * q.conjExponent - 1)) ^ (1 / q.conjExponent)) *
        twistedFourierLebesgueENorm ω (ENNReal.ofReal q) γ F := by
  set q' : ℝ := q.conjExponent
  have hpq : q.HolderConjugate q' := Real.HolderConjugate.conjExponent hq
  have hq_pos : 0 < q := hpq.pos
  have hq'_pos : 0 < q' := hpq.symm.pos
  have hinv_lt : q'⁻¹ < γ := by
    rw [← hpq.one_sub_inv, ← one_div]
    exact hγ
  have h1_lt : 1 < γ * q' := (inv_lt_iff_one_lt_mul₀ hq'_pos).1 hinv_lt
  have hγ_pos : 0 < γ := (inv_pos.2 hq'_pos).trans hinv_lt
  let g₁ : ℝ → ℝ≥0∞ := fun κ ↦ ENNReal.ofReal (japBracket κ ^ (-γ))
  let g₂ : ℝ → ℝ≥0∞ := fun κ ↦ ‖(japBracket κ ^ γ : ℝ) • twistedFourier ω F κ‖ₑ
  have hprod : ∀ κ : ℝ, ‖twistedFourier ω F κ‖ₑ = (g₁ * g₂) κ := fun κ ↦ by
    dsimp only [Pi.mul_apply, g₁, g₂]
    rw [eNorm_smul, Real.eNorm_eq_ofReal (japBracket_rpow_nonneg κ γ), ← mul_assoc,
      ← ENNReal.ofReal_mul (japBracket_rpow_nonneg κ (-γ)), ← Real.rpow_add (japBracket_pos κ),
      neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  simp_rw [hprod]
  have hg₁_meas : AEMeasurable g₁ volume :=
    ((continuous_japBracket.rpow_const fun _ ↦
      Or.inl (japBracket_pos _).ne').measurable.ennreal_ofReal).aemeasurable
  have hg₂_sm : AEStronglyMeasurable
      (fun κ : ℝ ↦ (japBracket κ ^ γ : ℝ) • twistedFourier ω F κ) volume :=
    ((continuous_japBracket.rpow_const fun _ ↦
      Or.inl (japBracket_pos _).ne').aestronglyMeasurable).smul hF
  have hg₂_meas : AEMeasurable g₂ volume := hg₂_sm.eNorm
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq.symm hg₁_meas hg₂_meas
  have hg₂_eq : (∫⁻ κ : ℝ, g₂ κ ^ q) ^ (1 / q) =
      twistedFourierLebesgueENorm ω (ENNReal.ofReal q) γ F := by
    have hq_ne0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hq_pos
    have hq_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [twistedFourierLebesgueENorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_top hg₂_sm,
      ENNReal.toReal_ofReal hq_pos.le]
  have hg₁_le : (∫⁻ κ : ℝ, g₁ κ ^ q') ^ (1 / q') ≤
      ENNReal.ofReal ((Real.sqrt 2) ^ γ * (2 / (γ * q' - 1)) ^ (1 / q')) := by
    have hpt : ∀ κ : ℝ, g₁ κ ^ q' ≤
        ENNReal.ofReal ((Real.sqrt 2) ^ (γ * q')) *
          ENNReal.ofReal (absBracket (κ - 0) ^ (-(γ * q'))) := fun κ ↦ by
      dsimp only [g₁]
      rw [ENNReal.ofReal_rpow_of_nonneg (japBracket_rpow_nonneg κ (-γ)) hq'_pos.le,
        ← Real.rpow_mul (japBracket_nonneg κ), neg_mul, sub_zero,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcomp := absBracket_le_sqrt_two_mul_japBracket κ
      have hrpow := Real.rpow_le_rpow_of_nonpos (absBracket_pos κ) hcomp
        (by linarith : -(γ * q') ≤ 0)
      rw [Real.mul_rpow (Real.sqrt_nonneg 2) (japBracket_nonneg κ),
        Real.rpow_neg (Real.sqrt_nonneg 2)] at hrpow
      have hs_pos : 0 < (Real.sqrt 2) ^ (γ * q') :=
        Real.rpow_pos_of_pos (Real.sqrt_pos.2 zero_lt_two) _
      have hmul := mul_le_mul_of_nonneg_left hrpow hs_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul] at hmul
    have hint : ∫⁻ κ : ℝ, g₁ κ ^ q' ≤
        ENNReal.ofReal ((Real.sqrt 2) ^ (γ * q') * (2 / (γ * q' - 1))) := by
      refine (lintegral_mono hpt).trans ?_
      have hm_abs : Measurable (fun a : ℝ ↦
          ENNReal.ofReal (absBracket (a - 0) ^ (-(γ * q')))) :=
        ((continuous_absBracket.comp (continuous_id.sub continuous_const)).rpow_const fun _ ↦
          Or.inl (absBracket_ne_zero _)).measurable.ennreal_ofReal
      rw [lintegral_const_mul _ hm_abs, lintegral_absBracket_rpow_neg h1_lt 0,
        ← ENNReal.ofReal_mul (by positivity)]
    refine (ENNReal.rpow_le_rpow hint (by positivity)).trans_eq ?_
    have hc1 : 0 ≤ (Real.sqrt 2) ^ (γ * q') := by positivity
    have hc2 : 0 ≤ 2 / (γ * q' - 1) := (div_pos zero_lt_two (by linarith)).le
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hc1 hc2) (by positivity),
      Real.mul_rpow hc1 hc2, ← Real.rpow_mul (Real.sqrt_nonneg 2),
      show γ * q' * (1 / q') = γ by field_simp [hq'_pos.ne']]
  exact hhold.trans (by rw [hg₂_eq]; gcongr)

/-- Whenever $1 < q < \infty$, $1 - 1 / q < \gamma$, and `twistedFourierLebesgueENorm` is finite,
the phase-twisted temporal Fourier transform `twistedFourier ω F` is Lebesgue integrable on
$\mathbb{R}$. -/
theorem integrable_twistedFourier_of_lt_top {ω q γ : ℝ} (hq : 1 < q) (hγ : 1 - 1 / q < γ)
    {F : ℝ → ℂ} (hF : AEStronglyMeasurable (twistedFourier ω F) volume)
    (hfin : twistedFourierLebesgueENorm ω (ENNReal.ofReal q) γ F < ⊤) :
    Integrable (twistedFourier ω F) volume := by
  refine ⟨hF, (lintegral_enorm_twistedFourier_le hq hγ hF).trans_lt ?_⟩
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

end FourierLebesgue

/-! ### 2. Discrete Modulated Bourgain Spaces, Dyadic Envelopes, and Duhamel Operators -/

section DiscreteBourgain

/-- Extended discrete modulated Bourgain norm $\|f\|_{X^s_{q,r,\gamma}(\Lambda)}$ in `ℝ≥0∞`
summed over positive modes $n = k + 1 \ge 1$ (omitting mode $n = 0$), defined directly in
`ℝ≥0∞` without inner `.toReal` truncation. -/
@[expose] def discreteBourgainENorm (Λ : ℕ → ℝ) (q r : ℝ≥0∞) (s γ : ℝ)
    (f : ℕ → ℝ → ℂ) : ℝ≥0∞ :=
  eLpNorm
    (fun k : ℕ ↦ ENNReal.ofReal (japBracket ((k + 1 : ℕ) : ℝ) ^ s) *
      twistedFourierLebesgueENorm (Λ (k + 1)) q γ (f (k + 1)))
    r Measure.count

theorem discreteBourgainENorm_def (Λ : ℕ → ℝ) (q r : ℝ≥0∞) (s γ : ℝ) (f : ℕ → ℝ → ℂ) :
    discreteBourgainENorm Λ q r s γ f =
      eLpNorm
        (fun k : ℕ ↦ ENNReal.ofReal (japBracket ((k + 1 : ℕ) : ℝ) ^ s) *
          twistedFourierLebesgueENorm (Λ (k + 1)) q γ (f (k + 1)))
        r Measure.count := rfl

@[simp]
theorem discreteBourgainENorm_zero (Λ : ℕ → ℝ) (q r : ℝ≥0∞) (s γ : ℝ) :
    discreteBourgainENorm Λ q r s γ 0 = 0 := by
  simp [discreteBourgainENorm]

/-- Real-valued discrete modulated Bourgain norm $\|f\|_{X^s_{q,r,\gamma}(\Lambda)}$. -/
@[expose] def discreteBourgainNorm (Λ : ℕ → ℝ) (q r : ℝ≥0∞) (s γ : ℝ) (f : ℕ → ℝ → ℂ) : ℝ :=
  (discreteBourgainENorm Λ q r s γ f).toReal

/-- Extended Hilbertian discrete Bourgain norm $X^{s,b}(\Lambda) = X^s_{2,2,b}(\Lambda)$ in `ℝ≥0∞`.
-/
@[expose] def discreteXsbENorm (Λ : ℕ → ℝ) (s b : ℝ) (f : ℕ → ℝ → ℂ) : ℝ≥0∞ :=
  discreteBourgainENorm Λ 2 2 s b f

theorem discreteXsbENorm_def (Λ : ℕ → ℝ) (s b : ℝ) (f : ℕ → ℝ → ℂ) :
    discreteXsbENorm Λ s b f = discreteBourgainENorm Λ 2 2 s b f := rfl

@[simp]
theorem discreteXsbENorm_zero (Λ : ℕ → ℝ) (s b : ℝ) :
    discreteXsbENorm Λ s b 0 = 0 := by
  simp [discreteXsbENorm]

/-- Real-valued Hilbertian discrete Bourgain norm $X^{s,b}(\Lambda)$. -/
@[expose] def discreteXsbNorm (Λ : ℕ → ℝ) (s b : ℝ) (f : ℕ → ℝ → ℂ) : ℝ :=
  (discreteXsbENorm Λ s b f).toReal

/-- Unconditional monotonicity of `discreteBourgainENorm` in the spatial regularity exponent $s$.
-/
theorem discreteBourgainENorm_mono_reg (Λ : ℕ → ℝ) (q r : ℝ≥0∞) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (γ : ℝ) (f : ℕ → ℝ → ℂ) :
    discreteBourgainENorm Λ q r s₁ γ f ≤ discreteBourgainENorm Λ q r s₂ γ f := by
  refine eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable fun k ↦ ?_
  simp only [eNorm_eq_self]
  have hle : ENNReal.ofReal (japBracket ((k + 1 : ℕ) : ℝ) ^ s₁) ≤
      ENNReal.ofReal (japBracket ((k + 1 : ℕ) : ℝ) ^ s₂) :=
    ENNReal.ofReal_le_ofReal (japBracket_rpow_mono _ hs)
  gcongr

/-- Mode-sequence Dirichlet spectral projector
$(\Pi_N f)_n(t) = \mathbf{1}_{1 \le n \le N} f_n(t)$, restricting to positive modes
$1 \le n \le N$. -/
@[expose] def modeSpectralProj (N : ℕ) (f : ℕ → ℝ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  if 1 ≤ n ∧ n ≤ N then f n t else 0

theorem modeSpectralProj_apply (N : ℕ) (f : ℕ → ℝ → ℂ) (n : ℕ) (t : ℝ) :
    modeSpectralProj N f n t = if 1 ≤ n ∧ n ≤ N then f n t else 0 := rfl

@[simp]
theorem modeSpectralProj_zero (N : ℕ) : modeSpectralProj N 0 = 0 := by
  ext n t; simp [modeSpectralProj]

/-- Mode-sequence dyadic Littlewood--Paley projector
$(\mathbf{P}_N f)_n(t) = \mathbf{1}_{N / 2 < n \le N} f_n(t)$. -/
@[expose] def modeDyadicProj (N : ℕ) (f : ℕ → ℝ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  if N / 2 < n ∧ n ≤ N then f n t else 0

theorem modeDyadicProj_apply (N : ℕ) (f : ℕ → ℝ → ℂ) (n : ℕ) (t : ℝ) :
    modeDyadicProj N f n t = if N / 2 < n ∧ n ≤ N then f n t else 0 := rfl

@[simp]
theorem modeDyadicProj_zero (N : ℕ) : modeDyadicProj N 0 = 0 := by
  ext n t; simp [modeDyadicProj]

/-- Mode-wise pointwise product $(u \odot v)_n(t) = u_n(t) v_n(t)$. -/
@[expose] def modeDiagMul (u v : ℕ → ℝ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  u n t * v n t

@[simp]
theorem modeDiagMul_apply (u v : ℕ → ℝ → ℂ) (n : ℕ) (t : ℝ) :
    modeDiagMul u v n t = u n t * v n t := rfl

/-- Predicate characterizing dyadic natural numbers $N \in \{2^k : k \in \mathbb{N}\}$. -/
@[expose] def IsDyadicNat (N : ℕ) : Prop :=
  ∃ k : ℕ, N = 2 ^ k

@[simp]
theorem isDyadicNat_one : IsDyadicNat 1 := ⟨0, rfl⟩

theorem isDyadicNat_pow_two (k : ℕ) : IsDyadicNat (2 ^ k) := ⟨k, rfl⟩

/-- Extended dyadic $H^\sigma$ sequence norm
$\|a\|_{\ell^2_{\mathrm{dyad}}(\langle N \rangle^\sigma)}$ in `ℝ≥0∞` over $N = 2^j$ ($j \in
\mathbb{N}$). -/
@[expose] def dyadicHsENorm (σ : ℝ) (a : ℕ → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun j : ℕ ↦ (japBracket ((2 ^ j : ℕ) : ℝ) ^ σ) * a (2 ^ j)) 2 Measure.count

theorem dyadicHsENorm_def (σ : ℝ) (a : ℕ → ℝ) :
    dyadicHsENorm σ a =
      eLpNorm (fun j : ℕ ↦ (japBracket ((2 ^ j : ℕ) : ℝ) ^ σ) * a (2 ^ j)) 2 Measure.count := rfl

@[simp]
theorem dyadicHsENorm_zero (σ : ℝ) : dyadicHsENorm σ 0 = 0 := by
  simp [dyadicHsENorm]

/-- Real-valued dyadic $H^\sigma$ sequence norm. -/
@[expose] def dyadicHsNorm (σ : ℝ) (a : ℕ → ℝ) : ℝ :=
  (dyadicHsENorm σ a).toReal

/-- Inhomogeneous Duhamel operator associated to dispersion sequence $\Lambda$:
$(\mathcal{I}_\Lambda F)_n(t) = -i \int_0^t e^{-i \Lambda_n (t - t')} F_n(t')\,\mathrm{d}t'$. -/
@[expose] def modeDuhamel (Λ : ℕ → ℝ) (F : ℕ → ℝ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  -Complex.I * ∫ t' in (0 : ℝ)..t,
    Complex.exp (-Complex.I * (Λ n : ℂ) * ((t - t' : ℝ) : ℂ)) * F n t'

/-- Time-localized inhomogeneous Duhamel operator:
$(\mathcal{I}_{\Lambda,\chi,T} F)_n(t) = -i\,\chi(t / T) \int_0^t e^{-i \Lambda_n (t - t')}
\chi(t' / T) F_n(t')\,\mathrm{d}t'$. -/
@[expose] def modeCutoffDuhamel (Λ : ℕ → ℝ) (χ : ℝ → ℝ) (T : ℝ) (F : ℕ → ℝ → ℂ)
    (n : ℕ) (t : ℝ) : ℂ :=
  -Complex.I * (χ (t / T) : ℂ) * ∫ t' in (0 : ℝ)..t,
    Complex.exp (-Complex.I * (Λ n : ℂ) * ((t - t' : ℝ) : ℂ)) * (χ (t' / T) : ℂ) * F n t'

/-- Whenever $T > 0$ and $\chi(\tau) = 1$ for all $|\tau| \le R$, `modeCutoffDuhamel` coincides
with `modeDuhamel` on the interval $[-R T, R T]$. -/
theorem modeCutoffDuhamel_eq_modeDuhamel_of_le (Λ : ℕ → ℝ) {χ : ℝ → ℝ} {T R : ℝ} (hT : 0 < T)
    (hχ : ∀ τ : ℝ, |τ| ≤ R → χ τ = 1) (F : ℕ → ℝ → ℂ) (n : ℕ) {t : ℝ}
    (ht : |t| ≤ R * T) :
    modeCutoffDuhamel Λ χ T F n t = modeDuhamel Λ F n t := by
  have htT : |t / T| ≤ R := by
    rw [abs_div, abs_of_pos hT, div_le_iff₀ hT]
    exact ht
  rw [modeCutoffDuhamel, modeDuhamel, hχ (t / T) htT, Complex.ofReal_one, mul_one]
  congr 1
  refine intervalIntegral.integral_congr fun t' ht' ↦ ?_
  have habs_le : |t'| ≤ R * T := by
    rcases le_total 0 t with h0t | ht0
    · rw [uIcc_of_le h0t] at ht'
      rw [abs_of_nonneg ht'.1]
      exact ht'.2.trans ((le_abs_self t).trans ht)
    · rw [uIcc_of_ge ht0] at ht'
      rw [abs_of_nonpos ht'.2]
      have hneg : -t ≤ |t| := neg_le_abs t
      linarith [ht'.1]
  have ht'T : |t' / T| ≤ R := by
    rw [abs_div, abs_of_pos hT, div_le_iff₀ hT]
    exact habs_le
  rw [hχ (t' / T) ht'T, Complex.ofReal_one, mul_one]

/-- Whenever $T > 0$ and $\chi(\tau) = 1$ for all $|\tau| \le 1 / 2$, `modeCutoffDuhamel` coincides
with `modeDuhamel` on the interval $[-T / 2, T / 2]$. -/
theorem modeCutoffDuhamel_eq_modeDuhamel (Λ : ℕ → ℝ) {χ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hχ : ∀ τ : ℝ, |τ| ≤ 1 / 2 → χ τ = 1) (F : ℕ → ℝ → ℂ) (n : ℕ) {t : ℝ}
    (ht : |t| ≤ T / 2) :
    modeCutoffDuhamel Λ χ T F n t = modeDuhamel Λ F n t :=
  modeCutoffDuhamel_eq_modeDuhamel_of_le Λ hT hχ F n (ht.trans_eq (by ring))

end DiscreteBourgain

end MeasureTheory
