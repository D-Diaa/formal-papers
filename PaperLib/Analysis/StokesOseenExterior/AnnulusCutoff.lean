/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.FastCauchyLp
public import PaperLib.Analysis.StokesOseenExterior.TorusTrigPoly

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Frequency-Annulus Approximation of Schwartz Functions in $L^q(\mathbb{R}^3)$

This module proves `exists_annulus_cutoff_approx`: for every $1 < q < \infty$, every
$\psi \in \mathcal{S}(\mathbb{R}^3, \mathbb{C})$, and every $\varepsilon > 0$, there exist
$0 < r < R$ and $\chi \in \mathcal{S}(\mathbb{R}^3, \mathbb{C})$ whose Fourier transform
$\widehat{\chi}$ vanishes outside the annulus $r \le \|\xi\| \le R$ and satisfies
$\|\psi - \chi\|_{L^q(\mathbb{R}^3)} < \varepsilon$.

The proof uses a smooth radial bump $\eta_s(\xi) = b(\xi / s)$ and a single `ℝ≥0∞`
Hölder–Tonelli integral inequality to obtain explicit $O(r^{3(1 - 1/q)})$ low-frequency and
$O(R^{-1})$ high-frequency error bounds.
-/

public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Filter Topology Real
open PaperLib.Analysis.StokesOseenExterior
open scoped ENNReal FourierTransform ContDiff BigOperators SchwartzMap

section AnnulusCutoff

private lemma lintegral_integral_mul_rpow_le {q : ℝ} (hq : 1 < q)
    {a : Euclid3 → ℂ} (ha : Integrable a volume)
    {F : Euclid3 × Euclid3 → ℂ} (hF_meas : AEStronglyMeasurable F (volume.prod volume)) :
    ∫⁻ x : Euclid3, ‖∫ y : Euclid3, a y * F (x, y)‖ₑ ^ q ≤
      (∫⁻ y : Euclid3, ‖a y‖ₑ) ^ (q - 1) *
        ∫⁻ y : Euclid3, ‖a y‖ₑ * (∫⁻ x : Euclid3, ‖F (x, y)‖ₑ ^ q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq_conj : q.HolderConjugate (q / (q - 1)) := Real.holderConjugate_iff.2
    ⟨hq, by
      have hq1 : q - 1 ≠ 0 := by linarith
      field_simp [hq0.ne', hq1]; ring⟩
  set q' : ℝ := q / (q - 1)
  have hq'0 : 0 < q' := by
    have : 0 < q - 1 := by linarith
    positivity
  have hq_div_q' : q / q' = q - 1 := by
    have hq1 : q - 1 ≠ 0 := by linarith
    dsimp only [q']
    field_simp [hq0.ne', hq1]
  have hA_meas : AEMeasurable (fun y : Euclid3 ↦ ‖a y‖ₑ) volume :=
    ha.aestronglyMeasurable.eNorm
  have hpt : ∀ᵐ x : Euclid3 ∂volume,
      ‖∫ y : Euclid3, a y * F (x, y)‖ₑ ^ q ≤
        (∫⁻ y : Euclid3, ‖a y‖ₑ) ^ (q - 1) *
          ∫⁻ y : Euclid3, ‖a y‖ₑ * ‖F (x, y)‖ₑ ^ q := by
    filter_upwards [hF_meas.prodMk_left] with x hx_meas
    have h1 : ‖∫ y : Euclid3, a y * F (x, y)‖ₑ ≤
        ∫⁻ y : Euclid3,
          (‖a y‖ₑ ^ (1 / q')) * (‖a y‖ₑ ^ (1 / q) * ‖F (x, y)‖ₑ) := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      refine lintegral_mono fun y ↦ ?_
      rw [eNorm_mul, ← mul_assoc,
        ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
      have hexp : 1 / q' + 1 / q = 1 := by
        rw [add_comm, one_div, one_div]
        exact hq_conj.inv_add_inv_eq_one
      rw [hexp, ENNReal.rpow_one]
    have h2 : ∫⁻ y : Euclid3,
          (‖a y‖ₑ ^ (1 / q')) * (‖a y‖ₑ ^ (1 / q) * ‖F (x, y)‖ₑ) ≤
        (∫⁻ y : Euclid3, (‖a y‖ₑ ^ (1 / q')) ^ q') ^ (1 / q') *
          (∫⁻ y : Euclid3, (‖a y‖ₑ ^ (1 / q) * ‖F (x, y)‖ₑ) ^ q) ^ (1 / q) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq volume hq_conj.symm
        (hA_meas.pow_const _) ((hA_meas.pow_const _).mul hx_meas.eNorm)
    have hsimp1 : (∫⁻ y : Euclid3, (‖a y‖ₑ ^ (1 / q')) ^ q') =
        ∫⁻ y : Euclid3, ‖a y‖ₑ :=
      lintegral_congr fun y ↦ by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq'0.ne', ENNReal.rpow_one]
    have hsimp2 : (∫⁻ y : Euclid3, (‖a y‖ₑ ^ (1 / q) * ‖F (x, y)‖ₑ) ^ q) =
        ∫⁻ y : Euclid3, ‖a y‖ₑ * ‖F (x, y)‖ₑ ^ q :=
      lintegral_congr fun y ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    rw [hsimp1, hsimp2] at h2
    have hpow := ENNReal.rpow_le_rpow (h1.trans h2) hq0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq0.ne', ENNReal.rpow_one, one_div_mul_eq_div, hq_div_q'] at hpow
    exact hpow
  have hprod_meas : AEMeasurable (fun p : Euclid3 × Euclid3 ↦ ‖a p.2‖ₑ * ‖F p‖ₑ ^ q)
      (volume.prod volume) :=
    (hA_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      (hF_meas.eNorm.pow_const q)
  calc ∫⁻ x : Euclid3, ‖∫ y : Euclid3, a y * F (x, y)‖ₑ ^ q
      ≤ ∫⁻ x : Euclid3, (∫⁻ y : Euclid3, ‖a y‖ₑ) ^ (q - 1) *
          (∫⁻ y : Euclid3, ‖a y‖ₑ * ‖F (x, y)‖ₑ ^ q) :=
        lintegral_mono_ae hpt
    _ = (∫⁻ y : Euclid3, ‖a y‖ₑ) ^ (q - 1) *
          ∫⁻ x : Euclid3, ∫⁻ y : Euclid3, ‖a y‖ₑ * ‖F (x, y)‖ₑ ^ q :=
        lintegral_const_mul'' _ hprod_meas.lintegral_prod_right'
    _ = (∫⁻ y : Euclid3, ‖a y‖ₑ) ^ (q - 1) *
          ∫⁻ y : Euclid3, ∫⁻ x : Euclid3, ‖a y‖ₑ * ‖F (x, y)‖ₑ ^ q := by
        rw [lintegral_lintegral_swap hprod_meas]
    _ = (∫⁻ y : Euclid3, ‖a y‖ₑ) ^ (q - 1) *
          ∫⁻ y : Euclid3, ‖a y‖ₑ * (∫⁻ x : Euclid3, ‖F (x, y)‖ₑ ^ q) := by
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [hF_meas.prodMk_right] with y hy
        exact lintegral_const_mul'' _ (hy.eNorm.pow_const q)

private def freqBump : ContDiffBump (0 : Euclid3) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private def freqCutoff (s : ℝ) (hs : 0 < s) : 𝓢(Euclid3, ℂ) :=
  let f : Euclid3 → ℂ := fun ξ ↦ (freqBump (s⁻¹ • ξ) : ℂ)
  have hsupp : HasCompactSupport f := by
    have hcomp : HasCompactSupport (fun ξ : Euclid3 ↦ freqBump (s⁻¹ • ξ)) :=
      freqBump.hasCompactSupport.comp_homeomorph
        (Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs.ne'))
    exact hcomp.comp_left Complex.ofReal_zero
  have hcd : ContDiff ℝ ∞ f :=
    Complex.ofRealCLM.contDiff.comp (freqBump.contDiff.comp (contDiff_id.const_smul s⁻¹))
  hsupp.toSchwartzMap hcd

private lemma freqCutoff_apply (s : ℝ) (hs : 0 < s) (ξ : Euclid3) :
    freqCutoff s hs ξ = (freqBump (s⁻¹ • ξ) : ℂ) := rfl

private def freqProj (s : ℝ) (hs : 0 < s) (ψ : 𝓢(Euclid3, ℂ)) : 𝓢(Euclid3, ℂ) :=
  let ψhat : 𝓢(Euclid3, ℂ) := 𝓕 ψ
  let g : Euclid3 → ℂ := fun ξ ↦ freqCutoff s hs ξ * ψhat ξ
  have hsupp : HasCompactSupport g := by
    have h1 : HasCompactSupport (fun ξ : Euclid3 ↦ freqBump (s⁻¹ • ξ)) :=
      freqBump.hasCompactSupport.comp_homeomorph
        (Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs.ne'))
    exact (h1.comp_left Complex.ofReal_zero).mul_right
  have hcd : ContDiff ℝ ∞ g :=
    ((freqCutoff s hs).smooth ⊤).mul (ψhat.smooth ⊤)
  𝓕⁻ (hsupp.toSchwartzMap hcd)

private lemma fourier_freqProj (s : ℝ) (hs : 0 < s) (ψ : 𝓢(Euclid3, ℂ)) (ξ : Euclid3) :
    𝓕 ((freqProj s hs ψ : 𝓢(Euclid3, ℂ)) : Euclid3 → ℂ) ξ =
      freqCutoff s hs ξ * 𝓕 (ψ : Euclid3 → ℂ) ξ := by
  unfold freqProj
  rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  rfl

private def freqKernel : 𝓢(Euclid3, ℂ) :=
  𝓕⁻ (freqCutoff 1 zero_lt_one)

private lemma integral_freqKernel : ∫ y : Euclid3, (freqKernel y : ℂ) = 1 := by
  have h0 : 𝓕 (freqKernel : Euclid3 → ℂ) 0 = ∫ y : Euclid3, (freqKernel y : ℂ) := by
    simp [Real.fourier_eq]
  rw [← h0, freqKernel, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq,
    freqCutoff_apply]
  have hmem : (0 : Euclid3) ∈ Metric.closedBall (0 : Euclid3) freqBump.rIn := by
    simp [freqBump]
  simpa using congrArg Complex.ofReal (freqBump.one_of_mem_closedBall hmem)

private lemma freqProj_eq_conv_scaled (s : ℝ) (hs : 0 < s) (ψ : 𝓢(Euclid3, ℂ))
    (x : Euclid3) :
    freqProj s hs ψ x = ∫ z : Euclid3, freqKernel z * ψ (x - s⁻¹ • z) := by
  have hK_fourier : ∀ ξ : Euclid3,
      ∫ z : Euclid3,
        Complex.exp (-(2 * Real.pi * inner ℝ (s⁻¹ • z) ξ : ℝ) * Complex.I) *
          freqKernel z =
        freqCutoff s hs ξ := fun ξ ↦ by
    have h1 : 𝓕 (freqKernel : Euclid3 → ℂ) (s⁻¹ • ξ) =
        freqCutoff 1 zero_lt_one (s⁻¹ • ξ) := by
      rw [freqKernel, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
    have h2 : freqCutoff 1 zero_lt_one (s⁻¹ • ξ) = freqCutoff s hs ξ := by
      simp [freqCutoff_apply]
    rw [← h2, ← h1, Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [smul_eq_mul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    congr 1
    push_cast
    ring_nf
  have hinv_ψ : ∀ y : Euclid3,
      ψ y = ∫ ξ : Euclid3,
        Complex.exp ((2 * Real.pi * inner ℝ y ξ : ℝ) * Complex.I) *
          𝓕 (ψ : Euclid3 → ℂ) ξ := fun y ↦ by
    have h := congrArg (fun f : 𝓢(Euclid3, ℂ) ↦ f y)
      (SchwartzMap.instFourierPair.fourierInv_fourier_eq ψ)
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h
    refine h.symm.trans (integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_))
    dsimp only
    rw [smul_eq_mul, SchwartzMap.fourier_coe, real_inner_comm]
  have hprod_int : Integrable (fun p : Euclid3 × Euclid3 ↦
      freqKernel p.1 * (Complex.exp ((2 * Real.pi * inner ℝ (x - s⁻¹ • p.1) p.2 : ℝ) *
        Complex.I) * 𝓕 (ψ : Euclid3 → ℂ) p.2)) (volume.prod volume) := by
    have hchar_cont : Continuous (fun p : Euclid3 × Euclid3 ↦
        Complex.exp ((2 * Real.pi * inner ℝ (x - s⁻¹ • p.1) p.2 : ℝ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul ((continuous_const.sub
            (continuous_fst.const_smul s⁻¹)).inner continuous_snd))).mul continuous_const)
    have hcont : Continuous (fun p : Euclid3 × Euclid3 ↦
        freqKernel p.1 * (Complex.exp ((2 * Real.pi * inner ℝ (x - s⁻¹ • p.1) p.2 : ℝ) *
          Complex.I) * 𝓕 (ψ : Euclid3 → ℂ) p.2)) :=
      (freqKernel.continuous.comp continuous_fst).mul
        (hchar_cont.mul ((𝓕 ψ : 𝓢(Euclid3, ℂ)).continuous.comp continuous_snd))
    refine (freqKernel.integrable.norm.mul_prod
      (𝓕 ψ : 𝓢(Euclid3, ℂ)).integrable.norm).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rfl
  calc freqProj s hs ψ x
      = ∫ ξ : Euclid3,
          Complex.exp ((2 * Real.pi * inner ℝ x ξ : ℝ) * Complex.I) *
            (freqCutoff s hs ξ * 𝓕 (ψ : Euclid3 → ℂ) ξ) := by
        have h := congrArg (fun f : 𝓢(Euclid3, ℂ) ↦ f x)
          (SchwartzMap.instFourierPair.fourierInv_fourier_eq (freqProj s hs ψ))
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h
        rw [← h]
        refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [smul_eq_mul, SchwartzMap.fourier_coe, fourier_freqProj, real_inner_comm]
    _ = ∫ ξ : Euclid3, ∫ z : Euclid3,
          freqKernel z * (Complex.exp ((2 * Real.pi * inner ℝ (x - s⁻¹ • z) ξ : ℝ) *
            Complex.I) * 𝓕 (ψ : Euclid3 → ℂ) ξ) := by
        refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [← hK_fourier ξ, ← integral_mul_const, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only
        have hchar :
            Complex.exp ((2 * Real.pi * inner ℝ (x - s⁻¹ • z) ξ : ℝ) * Complex.I) =
            Complex.exp ((2 * Real.pi * inner ℝ x ξ : ℝ) * Complex.I) *
              Complex.exp (-(2 * Real.pi * inner ℝ (s⁻¹ • z) ξ : ℝ) * Complex.I) := by
          rw [← Complex.exp_add, inner_sub_left]
          congr 1
          push_cast
          ring
        rw [hchar]
        ring
    _ = ∫ z : Euclid3, ∫ ξ : Euclid3,
          freqKernel z * (Complex.exp ((2 * Real.pi * inner ℝ (x - s⁻¹ • z) ξ : ℝ) *
            Complex.I) * 𝓕 (ψ : Euclid3 → ℂ) ξ) :=
        (integral_integral_swap hprod_int).symm
    _ = ∫ z : Euclid3, freqKernel z * ψ (x - s⁻¹ • z) := by
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only
        rw [integral_const_mul, ← hinv_ψ]

private lemma freqProj_eq_conv_unscaled (s : ℝ) (hs : 0 < s) (ψ : 𝓢(Euclid3, ℂ))
    (x : Euclid3) :
    freqProj s hs ψ x = ∫ y : Euclid3, ψ y * ((s ^ 3 : ℂ) * freqKernel (s • (x - y))) := by
  rw [freqProj_eq_conv_scaled s hs ψ x]
  have h1 : ∫ z : Euclid3, freqKernel z * ψ (x - s⁻¹ • z) =
      (s ^ 3 : ℂ) * ∫ w : Euclid3, freqKernel (s • w) * ψ (x - w) := by
    have hsmul := Measure.integral_comp_smul_of_nonneg (μ := volume)
      (fun z : Euclid3 ↦ freqKernel z * ψ (x - s⁻¹ • z)) s (hR := hs.le)
    have hfin : Module.finrank ℝ Euclid3 = 3 := finrank_euclideanSpace_fin
    rw [hfin] at hsmul
    have hsimp : (fun w : Euclid3 ↦ freqKernel (s • w) * ψ (x - s⁻¹ • (s • w))) =
        fun w : Euclid3 ↦ freqKernel (s • w) * ψ (x - w) := by
      ext w
      rw [inv_smul_smul₀ hs.ne']
    rw [hsimp] at hsmul
    have hs3 : (s ^ 3 : ℝ) ≠ 0 := by positivity
    have hmul := congrArg (fun v : ℂ ↦ (s ^ 3 : ℂ) * v) hsmul
    simp only [Complex.real_smul] at hmul
    rw [← mul_assoc] at hmul
    have hcancel : (s ^ 3 : ℂ) * (((s ^ 3)⁻¹ : ℝ) : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ hs3
    rw [hcancel, one_mul] at hmul
    exact hmul.symm
  rw [h1, ← integral_const_mul]
  have hsub := integral_sub_left_eq_self
    (fun w : Euclid3 ↦ (s ^ 3 : ℂ) * (freqKernel (s • w) * ψ (x - w))) volume x
  rw [← hsub]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [sub_sub_cancel]
  ring

private lemma schwartz_translate_lpNorm_le {q : ℝ} (hq : 1 < q) (ψ : 𝓢(Euclid3, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : Euclid3,
      ∫⁻ x : Euclid3, ‖ψ (x - h) - ψ x‖ₑ ^ q ≤
        ENNReal.ofReal ((C * ‖h‖) ^ q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨B₀, hB₀⟩ := (SchwartzMap.fderivCLM ℝ Euclid3 ℂ ψ).decay' 0 0
  obtain ⟨B4, hB4⟩ := (SchwartzMap.fderivCLM ℝ Euclid3 ℂ ψ).decay' 4 0
  set B : ℝ := max 1 (max B₀ B4)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hfd_clean : ∀ y : Euclid3,
      (1 + ‖y‖) ^ 4 * ‖fderiv ℝ (ψ : Euclid3 → ℂ) y‖ ≤ 16 * B := by
    intro y
    have h0 : ‖fderiv ℝ (ψ : Euclid3 → ℂ) y‖ ≤ B := by
      have := hB₀ y
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
      exact this.trans ((le_max_left _ _).trans (le_max_right _ _))
    have h4 : ‖y‖ ^ 4 * ‖fderiv ℝ (ψ : Euclid3 → ℂ) y‖ ≤ B := by
      have := hB4 y
      simp only [norm_iteratedFDeriv_zero] at this
      exact this.trans ((le_max_right _ _).trans (le_max_right _ _))
    have hpoly : (1 + ‖y‖) ^ 4 ≤ 8 * (1 + ‖y‖ ^ 4) := by
      have hy : 0 ≤ ‖y‖ := norm_nonneg y
      nlinarith [sq_nonneg (‖y‖ - 1), sq_nonneg (‖y‖ ^ 2 - 1),
        sq_nonneg (‖y‖ ^ 2 - ‖y‖)]
    have h1 := mul_le_mul_of_nonneg_right hpoly (norm_nonneg (fderiv ℝ (ψ : Euclid3 → ℂ) y))
    nlinarith
  have hdecay_int : Integrable (fun x : Euclid3 ↦ (1 + ‖x‖) ^ (-(4 : ℝ))) volume := by
    have hfin : Module.finrank ℝ Euclid3 = 3 := finrank_euclideanSpace_fin
    simpa [hfin] using integrable_one_add_norm (E := Euclid3) (r := 4) (by norm_num)
  have hdecay_q_int :
      Integrable (fun x : Euclid3 ↦ ((1 + ‖x‖) ^ (-(4 : ℝ))) ^ q) volume := by
    refine hdecay_int.mono'
      (((continuous_const.add continuous_norm).rpow_const fun x ↦
        Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖x‖))).rpow_const fun x ↦
          Or.inl (ne_of_gt (by positivity : (0 : ℝ) < (1 + ‖x‖) ^ (-(4 : ℝ))))
      ).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    have h1 : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
    have hpos : 0 < (1 + ‖x‖) ^ (-(4 : ℝ)) := by positivity
    have hle1 : (1 + ‖x‖) ^ (-(4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
    exact Real.rpow_le_self_of_le_one hpos.le hle1 hq.le
  set I0 : ℝ := ∫ x : Euclid3, ((1 + ‖x‖) ^ (-(4 : ℝ))) ^ q
  have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ ↦ by positivity
  set Nψ : ℝ := lpNorm (ψ : Euclid3 → ℂ) (ENNReal.ofReal q) volume
  have hNψ_nn : 0 ≤ Nψ := lpNorm_nonneg
  set C : ℝ := max 1 (max (256 * B * I0 ^ (1 / q)) (2 * Nψ))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun h ↦ ?_⟩
  by_cases hh : ‖h‖ ≤ 1
  · have hpw : ∀ x : Euclid3,
        ‖ψ (x - h) - ψ x‖ ≤
          (256 * B * ‖h‖) * (1 + ‖x‖) ^ (-(4 : ℝ)) := fun x ↦ by
      have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖fderiv ℝ (ψ : Euclid3 → ℂ) (x - t • h)‖ ≤
            256 * B * (1 + ‖x‖) ^ (-(4 : ℝ)) := by
        intro t ht
        have htri : 1 + ‖x‖ ≤ 2 * (1 + ‖x - t • h‖) := by
          have hth : ‖t • h‖ ≤ 1 := by
            rw [norm_smul, Real.norm_of_nonneg ht.1]
            nlinarith [ht.2, norm_nonneg h]
          have hxn : ‖x‖ ≤ ‖x - t • h‖ + ‖t • h‖ := by
            simpa [sub_add_cancel] using norm_add_le (x - t • h) (t • h)
          linarith [norm_nonneg (x - t • h)]
        have hpow : (1 + ‖x‖) ^ 4 ≤ 16 * (1 + ‖x - t • h‖) ^ 4 := by
          nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖x‖) htri 4]
        have hbd := hfd_clean (x - t • h)
        have hpos4 : (0 : ℝ) < (1 + ‖x‖) ^ 4 := by positivity
        have hprod : (1 + ‖x‖) ^ 4 *
            ‖fderiv ℝ (ψ : Euclid3 → ℂ) (x - t • h)‖ ≤ 256 * B := by
          nlinarith [norm_nonneg (fderiv ℝ (ψ : Euclid3 → ℂ) (x - t • h))]
        rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ hpos4]
        linarith
      let γ : ℝ → ℂ := fun t ↦ ψ (x - t • h)
      have hγ_diff : ∀ t : ℝ,
          HasDerivAt γ (fderiv ℝ (ψ : Euclid3 → ℂ) (x - t • h) (-h)) t := by
        intro t
        have hlin : HasDerivAt (fun s : ℝ ↦ x - s • h) (0 - (1 : ℝ) • h) t :=
          (hasDerivAt_const t x).sub ((hasDerivAt_id t).smul_const h)
        rw [zero_sub, one_smul] at hlin
        exact (ψ.differentiableAt.hasFDerivAt).comp_hasDerivAt t hlin
      have hbound_γ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖fderiv ℝ (ψ : Euclid3 → ℂ) (x - t • h) (-h)‖ ≤
            (256 * B * ‖h‖) * (1 + ‖x‖) ^ (-(4 : ℝ)) := fun t ht ↦ by
        calc ‖fderiv ℝ (ψ : Euclid3 → ℂ) (x - t • h) (-h)‖
            ≤ ‖fderiv ℝ (ψ : Euclid3 → ℂ) (x - t • h)‖ * ‖-h‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ (ψ : Euclid3 → ℂ) (x - t • h)‖ * ‖h‖ := by rw [norm_neg]
          _ ≤ (256 * B * (1 + ‖x‖) ^ (-(4 : ℝ))) * ‖h‖ :=
              mul_le_mul_of_nonneg_right (hseg t ht) (norm_nonneg h)
          _ = (256 * B * ‖h‖) * (1 + ‖x‖) ^ (-(4 : ℝ)) := by ring
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := γ) (f' := fun t ↦ fderiv ℝ (ψ : Euclid3 → ℂ) (x - t • h) (-h))
        (s := Set.Icc 0 1) (fun t _ ↦ (hγ_diff t).hasDerivWithinAt) hbound_γ
        (convex_Icc 0 1) (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
      simpa [γ] using hmvt
    have hpow_le : ∀ x : Euclid3,
        ‖ψ (x - h) - ψ x‖ₑ ^ q ≤
          ENNReal.ofReal ((256 * B * ‖h‖) ^ q) *
            ENNReal.ofReal (((1 + ‖x‖) ^ (-(4 : ℝ))) ^ q) := fun x ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le,
        ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (hpw x) hq0.le)
    calc ∫⁻ x : Euclid3, ‖ψ (x - h) - ψ x‖ₑ ^ q
        ≤ ∫⁻ x : Euclid3, ENNReal.ofReal ((256 * B * ‖h‖) ^ q) *
            ENNReal.ofReal (((1 + ‖x‖) ^ (-(4 : ℝ))) ^ q) := lintegral_mono hpow_le
      _ = ENNReal.ofReal ((256 * B * ‖h‖) ^ q) * ENNReal.ofReal I0 := by
          rw [lintegral_const_mul'' _ (by fun_prop),
            ← ofReal_integral_eq_lintegral_ofReal hdecay_q_int
              (Eventually.of_forall fun _ ↦ by positivity)]
      _ = ENNReal.ofReal (((256 * B * I0 ^ (1 / q)) * ‖h‖) ^ q) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          conv_rhs =>
            rw [Real.mul_rpow (by positivity) (norm_nonneg h),
              Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul hI0_nn, one_div_mul_cancel hq0.ne', Real.rpow_one]
          rw [Real.mul_rpow (by positivity) (norm_nonneg h)]
          ring
      _ ≤ ENNReal.ofReal ((C * ‖h‖) ^ q) := by
          refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hq0.le)
          have hC1 : 256 * B * I0 ^ (1 / q) ≤ C :=
            (le_max_left _ _).trans (le_max_right _ _)
          exact mul_le_mul_of_nonneg_right hC1 (norm_nonneg h)
  · push Not at hh
    have hψ_mem : MemLp (ψ : Euclid3 → ℂ) (ENNReal.ofReal q) volume :=
      ψ.memLp (ENNReal.ofReal q) volume
    have htrans_mem : MemLp (fun x : Euclid3 ↦ ψ (x - h)) (ENNReal.ofReal q) volume := by
      have hcont : Continuous (fun x : Euclid3 ↦ ψ (x - h)) :=
        ψ.continuous.comp (continuous_id.sub continuous_const)
      rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
          ENNReal.ofReal_ne_top hcont.aestronglyMeasurable,
        ENNReal.toReal_ofReal hq0.le,
        lintegral_sub_right_eq_self (fun x : Euclid3 ↦ ‖ψ x‖ₑ ^ q) h]
      have hlt := hψ_mem.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
          ENNReal.ofReal_ne_top ψ.continuous.aestronglyMeasurable,
        ENNReal.toReal_ofReal hq0.le] at hlt
      exact hlt
    have htrans_norm : lpNorm (fun x : Euclid3 ↦ ψ (x - h)) (ENNReal.ofReal q) volume = Nψ := by
      have hcont : Continuous (fun x : Euclid3 ↦ ψ (x - h)) :=
        ψ.continuous.comp (continuous_id.sub continuous_const)
      dsimp only [Nψ, lpNorm]
      congr 1
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
          ENNReal.ofReal_ne_top hcont.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
          ENNReal.ofReal_ne_top ψ.continuous.aestronglyMeasurable,
        ENNReal.toReal_ofReal hq0.le,
        lintegral_sub_right_eq_self (fun x : Euclid3 ↦ ‖ψ x‖ₑ ^ q) h]
    have hsub_lp : lpNorm (fun x : Euclid3 ↦ ψ (x - h) - ψ x) (ENNReal.ofReal q) volume ≤
        2 * Nψ := by
      calc lpNorm (fun x : Euclid3 ↦ ψ (x - h) - ψ x) (ENNReal.ofReal q) volume
          ≤ lpNorm (fun x : Euclid3 ↦ ψ (x - h)) (ENNReal.ofReal q) volume + Nψ :=
            lpNorm_sub_le_of_one_le hq.le htrans_mem hψ_mem
        _ = 2 * Nψ := by rw [htrans_norm]; ring
    have hsub_mem : MemLp (fun x : Euclid3 ↦ ψ (x - h) - ψ x) (ENNReal.ofReal q) volume :=
      htrans_mem.sub hψ_mem
    have hlint_eq : ∫⁻ x : Euclid3, ‖ψ (x - h) - ψ x‖ₑ ^ q =
        ENNReal.ofReal (lpNorm (fun x : Euclid3 ↦ ψ (x - h) - ψ x)
          (ENNReal.ofReal q) volume ^ q) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg lpNorm_nonneg hq0.le, ← toReal_eLpNorm,
        ENNReal.ofReal_toReal hsub_mem.eLpNorm_lt_top.ne,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
          ENNReal.ofReal_ne_top hsub_mem.aestronglyMeasurable,
        ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
        ENNReal.rpow_one]
    rw [hlint_eq]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow lpNorm_nonneg ?_ hq0.le)
    have hC2 : 2 * Nψ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    calc lpNorm (fun x : Euclid3 ↦ ψ (x - h) - ψ x) (ENNReal.ofReal q) volume
        ≤ 2 * Nψ := hsub_lp
      _ ≤ C := hC2
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * ‖h‖ := mul_le_mul_of_nonneg_left hh.le hC_pos.le

private lemma lintegral_comp_smul_euclid3 (f : Euclid3 → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x : Euclid3, f (r • x) ∂volume =
      ENNReal.ofReal ((r ^ 3)⁻¹) * ∫⁻ x : Euclid3, f x ∂volume := by
  let e : Euclid3 ≃ᵐ Euclid3 := (Homeomorph.smulOfNeZero r hr.ne').toMeasurableEquiv
  have hmap : Measure.map e (volume : Measure Euclid3) =
      ENNReal.ofReal ((r ^ 3)⁻¹) • (volume : Measure Euclid3) := by
    have hm := Measure.map_addHaar_smul (volume : Measure Euclid3) hr.ne'
    have hfin : Module.finrank ℝ Euclid3 = 3 := finrank_euclideanSpace_fin
    rw [hfin, abs_of_pos (inv_pos.2 (pow_pos hr 3))] at hm
    exact hm
  calc ∫⁻ x : Euclid3, f (r • x) ∂volume
      = ∫⁻ x : Euclid3, f (e x) ∂volume := rfl
    _ = ∫⁻ y : Euclid3, f y ∂Measure.map e volume := (lintegral_map_equiv f e).symm
    _ = ENNReal.ofReal ((r ^ 3)⁻¹) * ∫⁻ x : Euclid3, f x ∂volume := by
        rw [hmap, lintegral_smul_measure, smul_eq_mul]

private lemma freqProj_lpNorm_le_low {q : ℝ} (hq : 1 < q) (ψ : 𝓢(Euclid3, ℂ))
    {r : ℝ} (hr : 0 < r) :
    lpNorm (freqProj r hr ψ : Euclid3 → ℂ) (ENNReal.ofReal q) volume ≤
      r ^ (3 * (1 - 1 / q)) *
        ((∫ y : Euclid3, ‖ψ y‖) *
          lpNorm (freqKernel : Euclid3 → ℂ) (ENNReal.ofReal q) volume) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hK_mem : MemLp (freqKernel : Euclid3 → ℂ) (ENNReal.ofReal q) volume :=
    freqKernel.memLp (ENNReal.ofReal q) volume
  set NK : ℝ := lpNorm (freqKernel : Euclid3 → ℂ) (ENNReal.ofReal q) volume
  set L1ψ : ℝ := ∫ y : Euclid3, ‖ψ y‖
  have hL1ψ_nn : 0 ≤ L1ψ := integral_nonneg fun _ ↦ norm_nonneg _
  have hNK_nn : 0 ≤ NK := lpNorm_nonneg
  have hF_cont : Continuous (fun p : Euclid3 × Euclid3 ↦
      (r ^ 3 : ℂ) * freqKernel (r • (p.1 - p.2))) :=
    continuous_const.mul (freqKernel.continuous.comp
      ((continuous_fst.sub continuous_snd).const_smul r))
  have hlint := lintegral_integral_mul_rpow_le hq ψ.integrable hF_cont.aestronglyMeasurable
  have hinner : ∀ y : Euclid3,
      ∫⁻ x : Euclid3, ‖(r ^ 3 : ℂ) * freqKernel (r • (x - y))‖ₑ ^ q =
        ENNReal.ofReal (r ^ (3 * q - 3)) * ENNReal.ofReal (NK ^ q) := fun y ↦ by
    have h1 : (fun x : Euclid3 ↦ ‖(r ^ 3 : ℂ) * freqKernel (r • (x - y))‖ₑ ^ q) =
        fun x : Euclid3 ↦
          ENNReal.ofReal (r ^ (3 * q)) * ‖freqKernel (r • (x - y))‖ₑ ^ q := by
      ext x
      rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ofReal_norm,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hr.le]
      norm_num
    have hmeas_y :
        AEMeasurable (fun x : Euclid3 ↦ ‖freqKernel (r • (x - y))‖ₑ ^ q) volume :=
      (freqKernel.continuous.comp
        ((continuous_id.sub continuous_const).const_smul r)).aestronglyMeasurable.eNorm.pow_const q
    rw [h1, lintegral_const_mul'' _ hmeas_y,
      lintegral_sub_right_eq_self (fun z : Euclid3 ↦ ‖freqKernel (r • z)‖ₑ ^ q) y,
      lintegral_comp_smul_euclid3 (fun z : Euclid3 ↦ ‖freqKernel z‖ₑ ^ q) hr, ← mul_assoc]
    have hK_pow : ∫⁻ z : Euclid3, ‖freqKernel z‖ₑ ^ q = ENNReal.ofReal (NK ^ q) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg hNK_nn hq0.le]
      dsimp only [NK]
      rw [← toReal_eLpNorm, ENNReal.ofReal_toReal hK_mem.eLpNorm_lt_top.ne,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
          ENNReal.ofReal_ne_top freqKernel.continuous.aestronglyMeasurable,
        ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
        ENNReal.rpow_one]
    rw [hK_pow]
    congr 1
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
    norm_num [sub_eq_add_neg]
  simp_rw [hinner, lintegral_mul_const'' _ ψ.continuous.aestronglyMeasurable.eNorm] at hlint
  have hL1_eq : ∫⁻ y : Euclid3, ‖ψ y‖ₑ = ENNReal.ofReal L1ψ := by
    calc ∫⁻ y : Euclid3, ‖ψ y‖ₑ
        = ∫⁻ y : Euclid3, ENNReal.ofReal ‖ψ y‖ :=
          lintegral_congr fun y ↦ (ofReal_norm (ψ y)).symm
      _ = ENNReal.ofReal L1ψ :=
          (ofReal_integral_eq_lintegral_ofReal ψ.integrable.norm
            (Eventually.of_forall fun _ ↦ norm_nonneg _)).symm
  rw [hL1_eq] at hlint
  have hpow := ENNReal.rpow_le_rpow hlint (by positivity : 0 ≤ 1 / q)
  have hlhs : (∫⁻ x : Euclid3, ‖∫ y : Euclid3,
      ψ y * ((r ^ 3 : ℂ) * freqKernel (r • (x - y)))‖ₑ ^ q) ^ (1 / q) =
      eLpNorm (freqProj r hr ψ : Euclid3 → ℂ) (ENNReal.ofReal q) volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
        ENNReal.ofReal_ne_top (freqProj r hr ψ).continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le]
    congr 1
    exact lintegral_congr fun x ↦ by rw [freqProj_eq_conv_unscaled r hr ψ x]
  rw [hlhs] at hpow
  have hrhs : (ENNReal.ofReal L1ψ ^ (q - 1) *
      (ENNReal.ofReal L1ψ * (ENNReal.ofReal (r ^ (3 * q - 3)) * ENNReal.ofReal (NK ^ q)))) ^
      (1 / q) = ENNReal.ofReal (r ^ (3 * (1 - 1 / q)) * (L1ψ * NK)) := by
    rw [← mul_assoc (ENNReal.ofReal L1ψ ^ (q - 1))]
    have hL1_pow : ENNReal.ofReal L1ψ ^ (q - 1) * ENNReal.ofReal L1ψ =
        ENNReal.ofReal (L1ψ ^ q) := by
      conv_lhs => rhs; rw [← ENNReal.rpow_one (ENNReal.ofReal L1ψ)]
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith : 0 ≤ q - 1) zero_le_one,
        sub_add_cancel, ENNReal.ofReal_rpow_of_nonneg hL1ψ_nn hq0.le]
    rw [hL1_pow, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    congr 1
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hL1ψ_nn, ← Real.rpow_mul hr.le, ← Real.rpow_mul hNK_nn,
      mul_one_div_cancel hq0.ne', Real.rpow_one, Real.rpow_one]
    have hexp : (3 * q - 3) * (1 / q) = 3 * (1 - 1 / q) := by
      field_simp [hq0.ne']
    rw [hexp]
    ring
  rw [hrhs] at hpow
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpow
  rwa [ENNReal.toReal_ofReal (by positivity)] at htr

private lemma integrable_freqKernel_mul_norm_rpow {q : ℝ} (hq0 : 0 < q) :
    Integrable (fun z : Euclid3 ↦ ‖freqKernel z‖ * ‖z‖ ^ q) volume := by
  obtain ⟨n, hn⟩ := exists_nat_gt q
  have hpow_int : Integrable (fun z : Euclid3 ↦ ‖z‖ ^ n * ‖freqKernel z‖) volume :=
    freqKernel.integrable_pow_mul volume n
  refine (freqKernel.integrable.norm.add hpow_int).mono'
    (freqKernel.continuous.norm.mul
      (continuous_norm.rpow_const fun _ ↦ Or.inr hq0.le)).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
  by_cases hz : ‖z‖ ≤ 1
  · have h1 : ‖z‖ ^ q ≤ 1 := Real.rpow_le_one (norm_nonneg z) hz hq0.le
    nlinarith [norm_nonneg (freqKernel z), pow_nonneg (norm_nonneg z) n]
  · push Not at hz
    have h1 : ‖z‖ ^ q ≤ ‖z‖ ^ n := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hz.le hn.le
    nlinarith [norm_nonneg (freqKernel z)]

private lemma freqProj_sub_lpNorm_le_high {q : ℝ} (hq : 1 < q) (ψ : 𝓢(Euclid3, ℂ))
    {Cψ : ℝ} (hCψ_pos : 0 < Cψ)
    (htrans : ∀ h : Euclid3,
      ∫⁻ x : Euclid3, ‖ψ (x - h) - ψ x‖ₑ ^ q ≤ ENNReal.ofReal ((Cψ * ‖h‖) ^ q))
    {R : ℝ} (hR : 0 < R) :
    lpNorm (fun x : Euclid3 ↦ freqProj R hR ψ x - ψ x) (ENNReal.ofReal q) volume ≤
      R⁻¹ * (Cψ * (∫ z : Euclid3, ‖freqKernel z‖) ^ (1 - 1 / q) *
        (∫ z : Euclid3, ‖freqKernel z‖ * ‖z‖ ^ q) ^ (1 / q)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  set L1K : ℝ := ∫ z : Euclid3, ‖freqKernel z‖
  have hL1K_nn : 0 ≤ L1K := integral_nonneg fun _ ↦ norm_nonneg _
  have hKz_int : Integrable (fun z : Euclid3 ↦ ‖freqKernel z‖ * ‖z‖ ^ q) volume :=
    integrable_freqKernel_mul_norm_rpow hq0
  set MK : ℝ := ∫ z : Euclid3, ‖freqKernel z‖ * ‖z‖ ^ q
  have hMK_nn : 0 ≤ MK := integral_nonneg fun _ ↦ by positivity
  have hdiff : ∀ x : Euclid3,
      freqProj R hR ψ x - ψ x =
        ∫ z : Euclid3, freqKernel z * (ψ (x - R⁻¹ • z) - ψ x) := fun x ↦ by
    have h1 : ψ x = ∫ z : Euclid3, freqKernel z * ψ x := by
      rw [integral_mul_const, integral_freqKernel, one_mul]
    have hi_tr :
        Integrable (fun z : Euclid3 ↦ freqKernel z * ψ (x - R⁻¹ • z)) volume := by
      obtain ⟨B, hB⟩ := ψ.decay' 0 0
      have hcont : Continuous (fun z : Euclid3 ↦ freqKernel z * ψ (x - R⁻¹ • z)) :=
        freqKernel.continuous.mul
          (ψ.continuous.comp (continuous_const.sub (continuous_id.const_smul R⁻¹)))
      refine (freqKernel.integrable.norm.mul_const B).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      rw [norm_mul]
      have hBz := hB (x - R⁻¹ • z)
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hBz
      exact mul_le_mul_of_nonneg_left hBz (norm_nonneg _)
    calc freqProj R hR ψ x - ψ x
        = (∫ z : Euclid3, freqKernel z * ψ (x - R⁻¹ • z)) -
            ∫ z : Euclid3, freqKernel z * ψ x := by
          rw [freqProj_eq_conv_scaled R hR ψ x, ← h1]
      _ = ∫ z : Euclid3, (freqKernel z * ψ (x - R⁻¹ • z) - freqKernel z * ψ x) :=
          (integral_sub hi_tr (freqKernel.integrable.mul_const (ψ x))).symm
      _ = ∫ z : Euclid3, freqKernel z * (ψ (x - R⁻¹ • z) - ψ x) := by
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          dsimp only
          ring
  have hF_cont : Continuous (fun p : Euclid3 × Euclid3 ↦ ψ (p.1 - R⁻¹ • p.2) - ψ p.1) :=
    (ψ.continuous.comp (continuous_fst.sub (continuous_snd.const_smul R⁻¹))).sub
      (ψ.continuous.comp continuous_fst)
  have hlint :=
    lintegral_integral_mul_rpow_le hq freqKernel.integrable hF_cont.aestronglyMeasurable
  have hL1K_eq : ∫⁻ z : Euclid3, ‖freqKernel z‖ₑ = ENNReal.ofReal L1K := by
    calc ∫⁻ z : Euclid3, ‖freqKernel z‖ₑ
        = ∫⁻ z : Euclid3, ENNReal.ofReal ‖freqKernel z‖ :=
          lintegral_congr fun z ↦ (ofReal_norm (freqKernel z)).symm
      _ = ENNReal.ofReal L1K :=
          (ofReal_integral_eq_lintegral_ofReal freqKernel.integrable.norm
            (Eventually.of_forall fun _ ↦ norm_nonneg _)).symm
  have hinner : ∀ z : Euclid3,
      ‖freqKernel z‖ₑ * (∫⁻ x : Euclid3, ‖ψ (x - R⁻¹ • z) - ψ x‖ₑ ^ q) ≤
        ENNReal.ofReal ((Cψ * R⁻¹) ^ q) *
          ENNReal.ofReal (‖freqKernel z‖ * ‖z‖ ^ q) := fun z ↦ by
    have h1 := htrans (R⁻¹ • z)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), ← mul_assoc,
      Real.mul_rpow (by positivity) (norm_nonneg z)] at h1
    calc ‖freqKernel z‖ₑ * (∫⁻ x : Euclid3, ‖ψ (x - R⁻¹ • z) - ψ x‖ₑ ^ q)
        ≤ ‖freqKernel z‖ₑ * ENNReal.ofReal ((Cψ * R⁻¹) ^ q * ‖z‖ ^ q) :=
          mul_le_mul_right h1 _
      _ = ENNReal.ofReal ((Cψ * R⁻¹) ^ q) *
            ENNReal.ofReal (‖freqKernel z‖ * ‖z‖ ^ q) := by
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  have hKz_meas : AEMeasurable
      (fun z : Euclid3 ↦ ENNReal.ofReal (‖freqKernel z‖ * ‖z‖ ^ q)) volume :=
    (ENNReal.continuous_ofReal.comp
      (freqKernel.continuous.norm.mul
        (continuous_norm.rpow_const fun _ ↦ Or.inr hq0.le))).measurable.aemeasurable
  have hlint2 : ∫⁻ x : Euclid3, ‖freqProj R hR ψ x - ψ x‖ₑ ^ q ≤
      ENNReal.ofReal L1K ^ (q - 1) *
        (ENNReal.ofReal ((Cψ * R⁻¹) ^ q) * ENNReal.ofReal MK) := by
    simp_rw [hdiff]
    refine hlint.trans ?_
    rw [hL1K_eq]
    refine mul_le_mul_right ((lintegral_mono hinner).trans ?_) _
    rw [lintegral_const_mul'' _ hKz_meas,
      ← ofReal_integral_eq_lintegral_ofReal hKz_int
        (Eventually.of_forall fun _ ↦ by positivity)]
  have hpow := ENNReal.rpow_le_rpow hlint2 (by positivity : 0 ≤ 1 / q)
  have hsub_meas : AEStronglyMeasurable
      (fun x : Euclid3 ↦ freqProj R hR ψ x - ψ x) volume :=
    ((freqProj R hR ψ).continuous.sub ψ.continuous).aestronglyMeasurable
  have hlhs : (∫⁻ x : Euclid3, ‖freqProj R hR ψ x - ψ x‖ₑ ^ q) ^ (1 / q) =
      eLpNorm (fun x : Euclid3 ↦ freqProj R hR ψ x - ψ x) (ENNReal.ofReal q) volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
        ENNReal.ofReal_ne_top hsub_meas,
      ENNReal.toReal_ofReal hq0.le]
  rw [hlhs] at hpow
  have hrhs : (ENNReal.ofReal L1K ^ (q - 1) *
      (ENNReal.ofReal ((Cψ * R⁻¹) ^ q) * ENNReal.ofReal MK)) ^ (1 / q) =
      ENNReal.ofReal (R⁻¹ * (Cψ * L1K ^ (1 - 1 / q) * MK ^ (1 / q))) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hL1K_nn (by linarith),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    congr 1
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hMK_nn,
      ← Real.rpow_mul hL1K_nn, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hq0.ne', Real.rpow_one]
    have hexp : (q - 1) * (1 / q) = 1 - 1 / q := by
      field_simp [hq0.ne']
    rw [hexp]
    ring
  rw [hrhs] at hpow
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpow
  rwa [ENNReal.toReal_ofReal (by positivity)] at htr

/-- **Frequency-annulus approximation of Schwartz functions in $L^q(\mathbb{R}^3)$**:
for every $1 < q$, $\psi \in \mathcal{S}(\mathbb{R}^3, \mathbb{C})$, and $\varepsilon > 0$,
there exist $0 < r < R$ and $\chi \in \mathcal{S}(\mathbb{R}^3, \mathbb{C})$ whose Fourier
transform vanishes outside $r \le \|\xi\| \le R$ with $\|\psi - \chi\|_{L^q} < \varepsilon$. -/
theorem exists_annulus_cutoff_approx {q : ℝ} (hq : 1 < q) (ψ : 𝓢(Euclid3, ℂ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r R : ℝ) (χ : 𝓢(Euclid3, ℂ)), 0 < r ∧ r < R ∧
      (∀ ξ : Euclid3, 𝓕 (χ : Euclid3 → ℂ) ξ ≠ 0 →
        r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R) ∧
      lpNorm (fun x : Euclid3 ↦ ψ x - χ x) (ENNReal.ofReal q) volume < ε := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  set NK : ℝ := lpNorm (freqKernel : Euclid3 → ℂ) (ENNReal.ofReal q) volume
  set L1ψ : ℝ := ∫ y : Euclid3, ‖ψ y‖
  have hL1ψ_nn : 0 ≤ L1ψ := integral_nonneg fun _ ↦ norm_nonneg _
  have hNK_nn : 0 ≤ NK := lpNorm_nonneg
  have hlow_bound : ∀ (r : ℝ) (hr : 0 < r),
      lpNorm (freqProj r hr ψ : Euclid3 → ℂ) (ENNReal.ofReal q) volume ≤
        r ^ (3 * (1 - 1 / q)) * (L1ψ * NK) := fun r hr ↦
    freqProj_lpNorm_le_low hq ψ hr
  obtain ⟨Cψ, hCψ_pos, htrans⟩ := schwartz_translate_lpNorm_le hq ψ
  set L1K : ℝ := ∫ z : Euclid3, ‖freqKernel z‖
  have hL1K_nn : 0 ≤ L1K := integral_nonneg fun _ ↦ norm_nonneg _
  set MK : ℝ := ∫ z : Euclid3, ‖freqKernel z‖ * ‖z‖ ^ q
  have hMK_nn : 0 ≤ MK := integral_nonneg fun _ ↦ by positivity
  have hhigh_bound : ∀ (R : ℝ) (hR : 0 < R),
      lpNorm (fun x : Euclid3 ↦ freqProj R hR ψ x - ψ x) (ENNReal.ofReal q) volume ≤
        R⁻¹ * (Cψ * L1K ^ (1 - 1 / q) * MK ^ (1 / q)) := fun R hR ↦
    freqProj_sub_lpNorm_le_high hq ψ hCψ_pos htrans hR
  have hexp_pos : 0 < 3 * (1 - 1 / q) := by
    have : 1 / q < 1 := (div_lt_one hq0).2 hq
    linarith
  set A_low : ℝ := L1ψ * NK + 1
  have hA_low_pos : 0 < A_low := by positivity
  set r : ℝ := min (1 / 2) ((ε / (2 * A_low)) ^ (1 / (3 * (1 - 1 / q))))
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  have hr_lt_half : r ≤ 1 / 2 := min_le_left _ _
  have hr_err :
      lpNorm (freqProj r hr_pos ψ : Euclid3 → ℂ) (ENNReal.ofReal q) volume < ε / 2 := by
    have hr_le : r ^ (3 * (1 - 1 / q)) ≤ ε / (2 * A_low) := by
      calc r ^ (3 * (1 - 1 / q))
          ≤ ((ε / (2 * A_low)) ^ (1 / (3 * (1 - 1 / q)))) ^ (3 * (1 - 1 / q)) :=
            Real.rpow_le_rpow hr_pos.le (min_le_right _ _) hexp_pos.le
        _ = ε / (2 * A_low) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp_pos.ne', Real.rpow_one]
    calc lpNorm (freqProj r hr_pos ψ : Euclid3 → ℂ) (ENNReal.ofReal q) volume
        ≤ r ^ (3 * (1 - 1 / q)) * (L1ψ * NK) := hlow_bound r hr_pos
      _ < r ^ (3 * (1 - 1 / q)) * A_low := by
          have : 0 < r ^ (3 * (1 - 1 / q)) := by positivity
          dsimp only [A_low]
          nlinarith
      _ ≤ (ε / (2 * A_low)) * A_low := mul_le_mul_of_nonneg_right hr_le hA_low_pos.le
      _ = ε / 2 := by field_simp [hA_low_pos.ne']
  set A_high : ℝ := Cψ * L1K ^ (1 - 1 / q) * MK ^ (1 / q) + 1
  have hA_high_pos : 0 < A_high := by positivity
  set R : ℝ := max 2 (2 * A_high / ε)
  have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hR_ge2 : 2 ≤ R := le_max_left _ _
  have hR_err : lpNorm (fun x : Euclid3 ↦ freqProj R hR_pos ψ x - ψ x)
      (ENNReal.ofReal q) volume < ε / 2 := by
    have hRinv : R⁻¹ ≤ ε / (2 * A_high) := by
      rw [inv_le_comm₀ hR_pos (by positivity), inv_div]
      exact le_max_right _ _
    calc lpNorm (fun x : Euclid3 ↦ freqProj R hR_pos ψ x - ψ x) (ENNReal.ofReal q) volume
        ≤ R⁻¹ * (Cψ * L1K ^ (1 - 1 / q) * MK ^ (1 / q)) := hhigh_bound R hR_pos
      _ < R⁻¹ * A_high := by
          have : 0 < R⁻¹ := inv_pos.2 hR_pos
          dsimp only [A_high]
          nlinarith
      _ ≤ (ε / (2 * A_high)) * A_high := mul_le_mul_of_nonneg_right hRinv hA_high_pos.le
      _ = ε / 2 := by field_simp [hA_high_pos.ne']
  let χ : 𝓢(Euclid3, ℂ) := freqProj R hR_pos ψ - freqProj r hr_pos ψ
  refine ⟨r, 2 * R, χ, hr_pos, by linarith, fun ξ hne ↦ ?_, ?_⟩
  · have hFχ : 𝓕 (χ : Euclid3 → ℂ) ξ =
        (freqCutoff R hR_pos ξ - freqCutoff r hr_pos ξ) * 𝓕 (ψ : Euclid3 → ℂ) ξ := by
      have hchar_cont : Continuous (fun x : Euclid3 ↦
          Complex.exp (((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
      have hi1 : Integrable (fun x : Euclid3 ↦
          Complex.exp (((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) •
            freqProj R hR_pos ψ x) volume :=
        (freqProj R hR_pos ψ).integrable.norm.mono'
          (hchar_cont.smul (freqProj R hR_pos ψ).continuous).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
      have hi2 : Integrable (fun x : Euclid3 ↦
          Complex.exp (((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) •
            freqProj r hr_pos ψ x) volume :=
        (freqProj r hr_pos ψ).integrable.norm.mono'
          (hchar_cont.smul (freqProj r hr_pos ψ).continuous).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
      have hsub : 𝓕 (χ : Euclid3 → ℂ) ξ =
          𝓕 (freqProj R hR_pos ψ : Euclid3 → ℂ) ξ -
            𝓕 (freqProj r hr_pos ψ : Euclid3 → ℂ) ξ := by
        rw [Real.fourier_eq', Real.fourier_eq', Real.fourier_eq', ← integral_sub hi1 hi2]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only [χ]
        rw [sub_apply, smul_sub]
      rw [hsub, fourier_freqProj, fourier_freqProj]
      ring
    rw [hFχ] at hne
    have hdiff_ne : freqCutoff R hR_pos ξ - freqCutoff r hr_pos ξ ≠ 0 :=
      left_ne_zero_of_mul hne
    constructor
    · by_contra hlt
      push Not at hlt
      have hmem_r : r⁻¹ • ξ ∈ Metric.closedBall (0 : Euclid3) freqBump.rIn := by
        simp only [freqBump, Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le)]
        exact (inv_mul_le_iff₀ hr_pos).2 (by linarith)
      have hmem_R : R⁻¹ • ξ ∈ Metric.closedBall (0 : Euclid3) freqBump.rIn := by
        simp only [freqBump, Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hR_pos.le)]
        exact (inv_mul_le_iff₀ hR_pos).2 (by linarith)
      apply hdiff_ne
      rw [freqCutoff_apply, freqCutoff_apply, freqBump.one_of_mem_closedBall hmem_R,
        freqBump.one_of_mem_closedBall hmem_r, sub_self]
    · by_contra hgt
      push Not at hgt
      have hout_R : R⁻¹ • ξ ∉ Metric.ball (0 : Euclid3) freqBump.rOut := by
        simp only [freqBump, Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hR_pos.le), not_lt]
        exact (le_inv_mul_iff₀ hR_pos).2 (by linarith)
      have hout_r : r⁻¹ • ξ ∉ Metric.ball (0 : Euclid3) freqBump.rOut := by
        simp only [freqBump, Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le), not_lt]
        exact (le_inv_mul_iff₀ hr_pos).2 (by linarith)
      apply hdiff_ne
      rw [freqCutoff_apply, freqCutoff_apply, freqBump.zero_of_le_dist (by
          simpa [Metric.mem_ball, not_lt] using hout_R),
        freqBump.zero_of_le_dist (by
          simpa [Metric.mem_ball, not_lt] using hout_r), sub_self]
  · have hrewrite : (fun x : Euclid3 ↦ ψ x - χ x) =
        (fun x : Euclid3 ↦ -(freqProj R hR_pos ψ x - ψ x)) +
          (freqProj r hr_pos ψ : Euclid3 → ℂ) := by
      ext x
      simp only [Pi.add_apply, χ, sub_apply]
      ring
    rw [hrewrite]
    have hm1 : MemLp (fun x : Euclid3 ↦ -(freqProj R hR_pos ψ x - ψ x))
        (ENNReal.ofReal q) volume :=
      ((freqProj R hR_pos ψ).memLp _ _ |>.sub (ψ.memLp _ _)).neg
    have hm2 : MemLp (freqProj r hr_pos ψ : Euclid3 → ℂ) (ENNReal.ofReal q) volume :=
      (freqProj r hr_pos ψ).memLp _ _
    have hneg_eq : lpNorm (fun x : Euclid3 ↦ -(freqProj R hR_pos ψ x - ψ x))
        (ENNReal.ofReal q) volume =
        lpNorm (fun x : Euclid3 ↦ freqProj R hR_pos ψ x - ψ x) (ENNReal.ofReal q) volume := by
      change (eLpNorm (-(fun x : Euclid3 ↦ freqProj R hR_pos ψ x - ψ x))
        (ENNReal.ofReal q) volume).toReal = _
      rw [eLpNorm_neg]
      rfl
    calc lpNorm ((fun x : Euclid3 ↦ -(freqProj R hR_pos ψ x - ψ x)) +
            (freqProj r hr_pos ψ : Euclid3 → ℂ)) (ENNReal.ofReal q) volume
        ≤ lpNorm (fun x : Euclid3 ↦ -(freqProj R hR_pos ψ x - ψ x))
              (ENNReal.ofReal q) volume +
            lpNorm (freqProj r hr_pos ψ : Euclid3 → ℂ) (ENNReal.ofReal q) volume :=
          lpNorm_add_le_of_one_le hq.le hm1 hm2
      _ = lpNorm (fun x : Euclid3 ↦ freqProj R hR_pos ψ x - ψ x) (ENNReal.ofReal q) volume +
            lpNorm (freqProj r hr_pos ψ : Euclid3 → ℂ) (ENNReal.ofReal q) volume := by
          rw [hneg_eq]
      _ < ε / 2 + ε / 2 := add_lt_add hR_err hr_err
      _ = ε := add_halves ε

end AnnulusCutoff

end TauCeti.PDE
