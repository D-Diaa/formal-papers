/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.RotatingHeat

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Biot–Savart Kernel and Heat-Convolution Calculus

This module builds the heat-convolution calculus and Biot–Savart kernel primitives for far-field
$O(\|x\|^{-1})$ velocity decay of exterior $\lambda = 0$ rotating Stokes/Oseen solutions:

1. **Heat-convolution calculus (`section HeatConvCalculus`)**:
   smoothness `contDiff_heatConv`, spatial derivatives `partialDerivReal_heatConv`,
   integration-by-parts form `heatConv_partialDerivReal_eq_gradHeatKernel3`, moving-frame heat
   equation `hasDerivAt_heatConv_rot_time`, pure heat equation `hasDerivAt_heatConv_time`,
   uniform $O((1 + \|z\|^2)^{-4})$ spatial decay on $(0, T]$, and $L^1$/$L^\infty$ bounds.
2. **Biot–Savart kernel (`biotSavartKernel`)**:
   $N(z) = -\int_0^\infty \nabla K_t(z)\,dt = z / (4\pi \|z\|^3)$, oddness, $O(\|z\|^{-2})$ bound,
   measurability, and the identity $\int N_k(x - y) \Delta \psi(x)\,dx = -\partial_k \psi(y)$.
-/

@[expose] public section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Convolution ENNReal

private lemma heatConv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (f : Euclid3 → E) (z : Euclid3) :
    heatConv t f z = ∫ y : Euclid3, heatKernel3 t (z - y) • f y := rfl

private lemma heatKernel3_apply (t : ℝ) (z : Euclid3) :
    heatKernel3 t z =
      ((4 * Real.pi * t) * Real.sqrt (4 * Real.pi * t))⁻¹ *
        Real.exp (-‖z‖ ^ 2 / (4 * t)) := rfl

private lemma gradHeatKernel3_apply (t : ℝ) (z : Euclid3) :
    gradHeatKernel3 t z = (-(1 / (2 * t)) * heatKernel3 t z) • z := rfl

/-- Clairaut symmetry of smooth partial derivatives on $\mathbb{R}^3$. -/
theorem partialDerivReal_comm (i j : Fin 3) {f : Euclid3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : Euclid3) :
    partialDerivReal i (partialDerivReal j f) x =
      partialDerivReal j (partialDerivReal i f) x := by
  have h2 : ContDiffAt ℝ 2 f x := (hf.of_le (by simp)).contDiffAt
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  change fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1) =
    fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single j 1)
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact (h2.isSymmSndFDerivAt (by norm_num)).eq _ _

/-- `multiIndexPartialDeriv (unitMultiIndex m + unitMultiIndex m)` equals iterated
`partialDerivReal m` for smooth functions. -/
theorem multiIndexPartialDeriv_twice_eq (m : Fin 3) {f : Euclid3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : Euclid3) :
    multiIndexPartialDeriv (unitMultiIndex m + unitMultiIndex m) f x =
      partialDerivReal m (partialDerivReal m f) x := by
  rw [multiIndexPartialDeriv_add (unitMultiIndex m) (unitMultiIndex m) hf,
    multiIndexPartialDeriv_unitMultiIndex, multiIndexPartialDeriv_unitMultiIndex]

/-! ### Section 1: Heat Convolution Calculus and Decay Bounds -/

section HeatConvCalculus

private lemma heatConv_eq_convolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (f : Euclid3 → E) :
    heatConv t f = (heatKernel3 t ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) := by
  funext z
  rw [heatConv_eq_sub]
  rfl

/-- Smoothness of `heatConv t f` for smooth compactly supported `f`. -/
theorem contDiff_heatConv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) {f : Euclid3 → E} (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) :
    ContDiff ℝ ∞ (heatConv t f) := by
  rw [heatConv_eq_convolution]
  exact hcs.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    ((contDiff_heatKernel3 t).continuous.locallyIntegrable (μ := volume)) hf

/-- Component projection commutes with `heatConv` on `Euclid3`-valued functions. -/
theorem heatConv_euclid3_apply (t : ℝ) {f : Euclid3 → Euclid3}
    (hf : Continuous f) (hcs : HasCompactSupport f) (z : Euclid3) (j : Fin 3) :
    heatConv t f z j = heatConv t (fun y ↦ f y j) z := by
  rw [heatConv_apply, heatConv_apply]
  have hint : Integrable (fun y : Euclid3 ↦ heatKernel3 t (z - y) • f y) := by
    refine (((contDiff_heatKernel3 t).continuous.comp (continuous_const.sub continuous_id)).smul
      hf).integrable_of_hasCompactSupport ?_
    exact hcs.smul_left
  have hcomm := (EuclideanSpace.proj j).integral_comp_comm hint
  change (EuclideanSpace.proj j) (∫ y : Euclid3, heatKernel3 t (z - y) • f y) = _
  rw [← hcomm]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp [smul_eq_mul]

/-- Spatial derivative commutes with `heatConv` for smooth compactly supported scalar functions. -/
theorem partialDerivReal_heatConv (t : ℝ) {f : Euclid3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hcs : HasCompactSupport f) (k : Fin 3) (z : Euclid3) :
    partialDerivReal k (heatConv t f) z = heatConv t (partialDerivReal k f) z := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hfd := hcs.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    ((contDiff_heatKernel3 t).continuous.locallyIntegrable (μ := volume)) hf1 z
  rw [← heatConv_eq_convolution] at hfd
  have hfd_eq := hfd.fderiv
  rw [partialDerivReal_apply, hfd_eq]
  change (∫ w : Euclid3, (ContinuousLinearMap.lsmul ℝ ℝ).precompR Euclid3
    (heatKernel3 t w) (fderiv ℝ f (z - w))) (EuclideanSpace.single k 1) = _
  have hcont_sub : Continuous (fun w : Euclid3 ↦ z - w) := continuous_const.sub continuous_id
  have hcs_sub : HasCompactSupport (fun w : Euclid3 ↦ fderiv ℝ f (z - w)) := by
    have hcs_fd : HasCompactSupport (fderiv ℝ f) := hcs.fderiv ℝ
    exact hcs_fd.comp_homeomorph (Homeomorph.subLeft z)
  have hpre : (fun w : Euclid3 ↦ (ContinuousLinearMap.lsmul ℝ ℝ).precompR Euclid3
      (heatKernel3 t w) (fderiv ℝ f (z - w))) =
      fun w : Euclid3 ↦ heatKernel3 t w • fderiv ℝ f (z - w) := by
    funext w; ext v; simp [ContinuousLinearMap.precompR_apply]
  rw [hpre]
  have hint : Integrable (fun w : Euclid3 ↦ heatKernel3 t w • fderiv ℝ f (z - w)) :=
    ((contDiff_heatKernel3 t).continuous.smul
      ((hf1.continuous_fderiv one_ne_zero).comp hcont_sub)).integrable_of_hasCompactSupport
      hcs_sub.smul_left
  have hcomm := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).integral_comp_comm hint
  change (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1))
    (∫ w : Euclid3, heatKernel3 t w • fderiv ℝ f (z - w)) = _
  rw [← hcomm, heatConv_eq_sub]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  simp [partialDerivReal_apply]

/-- Integration-by-parts form of `heatConv t (partialDerivReal k f)`. -/
theorem heatConv_partialDerivReal_eq_gradHeatKernel3 {t : ℝ} (ht : 0 < t)
    {f : Euclid3 → ℝ} (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f)
    (k : Fin 3) (z : Euclid3) :
    heatConv t (partialDerivReal k f) z = ∫ y : Euclid3, gradHeatKernel3 t (z - y) k * f y := by
  have hg : ContDiff ℝ 1 (fun y : Euclid3 ↦ heatKernel3 t (z - y)) :=
    ((contDiff_heatKernel3 t).comp (contDiff_const.sub contDiff_id)).of_le (by simp)
  have hcs_u : IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) f :=
    ⟨hcs, hf, subset_univ _⟩
  have hibp := setIntegral_partialDerivReal_mul_add_mul_partialDerivReal_eq_zero k hg hcs_u
  simp only [Measure.restrict_univ] at hibp
  have hpd : ∀ y : Euclid3, partialDerivReal k (fun w ↦ heatKernel3 t (z - w)) y =
      -gradHeatKernel3 t (z - y) k := by
    intro y
    have h1 : HasFDerivAt (fun w : Euclid3 ↦ z - w) (-(ContinuousLinearMap.id ℝ Euclid3)) y := by
      simpa using (hasFDerivAt_const z y).fun_sub (hasFDerivAt_id y)
    have h2 : HasFDerivAt (heatKernel3 t) (fderiv ℝ (heatKernel3 t) (z - y)) (z - y) :=
      ((contDiff_heatKernel3 t).differentiable (by simp) (z - y)).hasFDerivAt
    have hcomp : HasFDerivAt (fun w : Euclid3 ↦ heatKernel3 t (z - w))
        ((fderiv ℝ (heatKernel3 t) (z - y)).comp (-(ContinuousLinearMap.id ℝ Euclid3))) y :=
      h2.comp y h1
    rw [partialDerivReal_apply, hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg, ← partialDerivReal_apply,
      partialDerivReal_heatKernel3 ht]
  have h1 : ∫ y : Euclid3, heatKernel3 t (z - y) * partialDerivReal k f y =
      -(∫ y : Euclid3, partialDerivReal k (fun w ↦ heatKernel3 t (z - w)) y * f y) := by
    linarith
  rw [heatConv_apply]
  simp only [smul_eq_mul]
  rw [h1, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [hpd y]; ring

/-- Compactly supported continuous functions vanish outside some ball and are globally bounded. -/
lemma exists_support_radius_and_bound {E : Type*} [NormedAddCommGroup E]
    {f : Euclid3 → E} (hf : Continuous f) (hcs : HasCompactSupport f) :
    ∃ R M : ℝ, 1 ≤ R ∧ 0 ≤ M ∧ (∀ y : Euclid3, R < ‖y‖ → f y = 0) ∧
      (∀ y : Euclid3, ‖f y‖ ≤ M) := by
  have hcomp : IsCompact (tsupport f) := hcs
  obtain ⟨R₀, hR₀⟩ := hcomp.isBounded.subset_closedBall (0 : Euclid3)
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max R₀ 1, max M₀ 0, le_max_right _ _, le_max_right _ _, fun y hy ↦ ?_, fun y ↦ ?_⟩
  · by_contra hne
    have hmem : y ∈ tsupport f := subset_tsupport f hne
    have hle : ‖y‖ ≤ R₀ := by simpa [mem_closedBall_zero_iff] using hR₀ hmem
    linarith [le_max_left R₀ 1]
  · by_cases hmem : y ∈ tsupport f
    · exact (hM₀ y hmem).trans (le_max_left _ _)
    · have h0 : f y = 0 := image_eq_zero_of_notMem_tsupport hmem
      simp [h0]

/-- Time derivative of a moving-frame heat convolution
$\tau \mapsto (K_\tau * f)(R(-\omega \tau) x)$. -/
theorem hasDerivAt_heatConv_rot_time {t : ℝ} (ht : 0 < t) (om : ℝ)
    {f : Euclid3 → ℝ} (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) (x : Euclid3) :
    HasDerivAt (fun τ : ℝ ↦ heatConv τ f (rotE1 (-om * τ) x))
      ((∑ m : Fin 3, partialDerivReal m (partialDerivReal m (heatConv t f))
          (rotE1 (-om * t) x)) -
        om * ∑ k : Fin 3, crossE1Euclid3 (rotE1 (-om * t) x) k *
          partialDerivReal k (heatConv t f) (rotE1 (-om * t) x)) t := by
  let r : ℝ → Euclid3 := fun τ ↦ rotE1 (-om * τ) x
  have hr_deriv : ∀ τ : ℝ, HasDerivAt r ((-om) • crossE1Euclid3 (r τ)) τ := by
    intro τ
    have hlin : HasDerivAt (fun s : ℝ ↦ -om * s) (-om) τ := by
      simpa using (hasDerivAt_id τ).const_mul (-om)
    exact (hasDerivAt_rotE1 x (-om * τ)).scomp τ hlin
  let F : ℝ → Euclid3 → ℝ := fun τ y ↦ heatKernel3 τ (r τ - y) * f y
  let F' : ℝ → Euclid3 → ℝ := fun τ y ↦
    (((‖r τ - y‖ ^ 2 / (4 * τ ^ 2) - 3 / (2 * τ)) * heatKernel3 τ (r τ - y)) -
      om * ∑ k : Fin 3, gradHeatKernel3 τ (r τ - y) k * crossE1Euclid3 (r τ) k) * f y
  have hdiff : ∀ y : Euclid3, ∀ τ ∈ Ioo (t / 2) (2 * t), HasDerivAt (F · y) (F' τ y) τ := by
    intro y τ hτ
    have hτpos : 0 < τ := by linarith [hτ.1]
    have h4τ : 0 < 4 * Real.pi * τ := by positivity
    have h4τ_ne : (4 * Real.pi * τ) ≠ 0 := ne_of_gt h4τ
    have hτ_ne : τ ≠ 0 := ne_of_gt hτpos
    have hdiff_sub : HasDerivAt (fun s ↦ r s - y) ((-om) • crossE1Euclid3 (r τ)) τ :=
      (hr_deriv τ).sub_const y
    have hdiff_nsq : HasDerivAt (fun s ↦ ‖r s - y‖ ^ 2)
        (2 * (-om) * ∑ k : Fin 3, (r τ - y) k * crossE1Euclid3 (r τ) k) τ := by
      have hcoord : ∀ k : Fin 3, HasDerivAt (fun s ↦ (r s - y) k ^ 2)
          (2 * (r τ - y) k * ((-om) * crossE1Euclid3 (r τ) k)) τ := by
        intro k
        have hck : HasDerivAt (fun s ↦ (r s - y) k) ((-om) * crossE1Euclid3 (r τ) k) τ := by
          have h1 := (EuclideanSpace.proj k).hasFDerivAt.comp_hasDerivAt τ hdiff_sub
          exact h1.congr_deriv (by simp [PiLp.smul_apply, smul_eq_mul])
        have hsq := hck.fun_mul hck
        have hpow : (fun s ↦ (r s - y) k ^ 2) = fun s ↦ (r s - y) k * (r s - y) k := by
          funext s; rw [sq]
        rw [hpow]
        exact hsq.congr_deriv (by ring)
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ ↦ hcoord k)
      have heq : (fun s ↦ ∑ k : Fin 3, (r s - y) k ^ 2) = (fun s ↦ ‖r s - y‖ ^ 2) := by
        funext s; rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [Real.norm_eq_abs, sq_abs]
      rw [heq] at hsum
      convert hsum using 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    have hpref : HasDerivAt (fun s ↦ ((4 * Real.pi * s) * Real.sqrt (4 * Real.pi * s))⁻¹)
        (-(3 / (2 * τ)) * ((4 * Real.pi * τ) * Real.sqrt (4 * Real.pi * τ))⁻¹) τ := by
      have h1 : HasDerivAt (fun s ↦ (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)))
          ((-(3 / 2 : ℝ)) * (4 * Real.pi * τ) ^ (-(3 / 2 : ℝ) - 1) * (4 * Real.pi)) τ := by
        have hl : HasDerivAt (fun s ↦ 4 * Real.pi * s) (4 * Real.pi) τ := by
          simpa using (hasDerivAt_id τ).const_mul (4 * Real.pi)
        exact (hl.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl h4τ_ne)).congr_deriv (by ring)
      have heq_p : (fun s ↦ ((4 * Real.pi * s) * Real.sqrt (4 * Real.pi * s))⁻¹) =ᶠ[𝓝 τ]
          (fun s ↦ (4 * Real.pi * s) ^ (-(3 / 2 : ℝ))) := by
        filter_upwards [Ioi_mem_nhds hτpos] with s hs
        have hs0 : 0 < s := hs
        have h4s : 0 < 4 * Real.pi * s := by positivity
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (le_of_lt h4s) (by norm_num),
          ← Real.rpow_neg (le_of_lt h4s)]
        norm_num
      refine (h1.congr_of_eventuallyEq heq_p).congr_deriv ?_
      have hsq : (4 * Real.pi * τ) ^ (-(3 / 2 : ℝ)) =
          ((4 * Real.pi * τ) * Real.sqrt (4 * Real.pi * τ))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (le_of_lt h4τ) (by norm_num),
          ← Real.rpow_neg (le_of_lt h4τ)]
        norm_num
      rw [show (-(3 / 2 : ℝ) - 1) = (-(3 / 2 : ℝ)) + (-1 : ℝ) by norm_num,
        Real.rpow_add h4τ, Real.rpow_neg_one, hsq]
      field_simp [h4τ_ne, hτ_ne]
    have hexp_arg : HasDerivAt (fun s ↦ -‖r s - y‖ ^ 2 / (4 * s))
        ((-(2 * (-om) * ∑ k : Fin 3, (r τ - y) k * crossE1Euclid3 (r τ) k) * (4 * τ) -
          (-‖r τ - y‖ ^ 2) * 4) / (4 * τ) ^ 2) τ := by
      have hnum : HasDerivAt (fun s ↦ -‖r s - y‖ ^ 2)
          (-(2 * (-om) * ∑ k : Fin 3, (r τ - y) k * crossE1Euclid3 (r τ) k)) τ := hdiff_nsq.neg
      have hden : HasDerivAt (fun s ↦ 4 * s) 4 τ := by
        simpa using (hasDerivAt_id τ).const_mul 4
      exact hnum.div hden (by positivity)
    have hK : HasDerivAt (fun s ↦ heatKernel3 s (r s - y))
        (((‖r τ - y‖ ^ 2 / (4 * τ ^ 2) - 3 / (2 * τ)) * heatKernel3 τ (r τ - y)) -
          om * ∑ k : Fin 3, gradHeatKernel3 τ (r τ - y) k * crossE1Euclid3 (r τ) k) τ := by
      have hmul := hpref.fun_mul hexp_arg.exp
      have hK_eq : (fun s ↦ heatKernel3 s (r s - y)) =
          fun s ↦ ((4 * Real.pi * s) * Real.sqrt (4 * Real.pi * s))⁻¹ *
            Real.exp (-‖r s - y‖ ^ 2 / (4 * s)) := rfl
      rw [hK_eq]
      refine hmul.congr_deriv ?_
      have hgrad_sum :
          ∑ k : Fin 3, gradHeatKernel3 τ (r τ - y) k * crossE1Euclid3 (r τ) k =
            -(1 / (2 * τ)) * heatKernel3 τ (r τ - y) *
              ∑ k : Fin 3, (r τ - y) k * crossE1Euclid3 (r τ) k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [gradHeatKernel3_apply]; simp [PiLp.smul_apply]; ring
      rw [hgrad_sum, heatKernel3_apply]
      field_simp [hτ_ne]
      ring
    exact hK.mul_const (f y)
  obtain ⟨R, M, hR1, hM0, hsupp, hM⟩ := exists_support_radius_and_bound hf.continuous hcs
  let B : ℝ := ‖x‖ + R
  have hB0 : 0 ≤ B := by positivity
  let C0 : ℝ := ((B ^ 2 / (4 * (t / 2) ^ 2) + 3 / (2 * (t / 2))) +
    |om| * 3 * (1 / (2 * (t / 2))) * B * ‖x‖) *
    ((4 * Real.pi * (t / 2)) * Real.sqrt (4 * Real.pi * (t / 2)))⁻¹
  let bound : Euclid3 → ℝ := fun y ↦ C0 * |f y|
  have hbound_int : Integrable bound :=
    (hf.continuous.abs.integrable_of_hasCompactSupport hcs.abs).const_mul C0
  have hbound : ∀ᵐ y ∂volume, ∀ τ ∈ Ioo (t / 2) (2 * t), ‖F' τ y‖ ≤ bound y := by
    refine Eventually.of_forall fun y τ hτ ↦ ?_
    by_cases hy : R < ‖y‖
    · have hf0 : f y = 0 := hsupp y hy
      simp [F', bound, hf0]
    · push Not at hy
      have hτlo : t / 2 < τ := hτ.1
      have hτpos : 0 < τ := by linarith
      have hr_norm : ‖r τ‖ = ‖x‖ := (rotE1 (-om * τ)).norm_map x
      have hsub_le : ‖r τ - y‖ ≤ B := by
        calc ‖r τ - y‖ ≤ ‖r τ‖ + ‖y‖ := norm_sub_le _ _
          _ ≤ ‖x‖ + R := by rw [hr_norm]; linarith
      have hcross_le : ∀ k : Fin 3, |crossE1Euclid3 (r τ) k| ≤ ‖x‖ := by
        intro k
        calc |crossE1Euclid3 (r τ) k| = ‖crossE1Euclid3 (r τ) k‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖crossE1Euclid3 (r τ)‖ := PiLp.norm_apply_le _ k
          _ ≤ ‖r τ‖ := norm_crossE1Euclid3_le (r τ)
          _ = ‖x‖ := hr_norm
      have hK_le : heatKernel3 τ (r τ - y) ≤
          ((4 * Real.pi * (t / 2)) * Real.sqrt (4 * Real.pi * (t / 2)))⁻¹ := by
        refine (heatKernel3_le hτpos _).trans ?_
        have h1 : 0 < (4 * Real.pi * (t / 2)) * Real.sqrt (4 * Real.pi * (t / 2)) := by positivity
        refine inv_anti₀ h1 ?_
        gcongr
      have hK_nonneg : 0 ≤ heatKernel3 τ (r τ - y) := heatKernel3_nonneg hτpos _
      have hsum_le : |∑ k : Fin 3, gradHeatKernel3 τ (r τ - y) k * crossE1Euclid3 (r τ) k| ≤
          3 * (1 / (2 * (t / 2))) * B * ‖x‖ * heatKernel3 τ (r τ - y) := by
        calc |∑ k : Fin 3, gradHeatKernel3 τ (r τ - y) k * crossE1Euclid3 (r τ) k|
            ≤ ∑ k : Fin 3, |gradHeatKernel3 τ (r τ - y) k * crossE1Euclid3 (r τ) k| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : Fin 3, (1 / (2 * (t / 2))) * B * ‖x‖ * heatKernel3 τ (r τ - y) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [abs_mul]
              have hg1 : |gradHeatKernel3 τ (r τ - y) k| ≤
                  (1 / (2 * (t / 2))) * B * heatKernel3 τ (r τ - y) := by
                have hgk : |gradHeatKernel3 τ (r τ - y) k| ≤ ‖gradHeatKernel3 τ (r τ - y)‖ := by
                  rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ k
                rw [norm_gradHeatKernel3 hτpos] at hgk
                calc |gradHeatKernel3 τ (r τ - y) k|
                    ≤ (1 / (2 * τ)) * heatKernel3 τ (r τ - y) * ‖r τ - y‖ := hgk
                  _ ≤ (1 / (2 * (t / 2))) * heatKernel3 τ (r τ - y) * B := by
                      have hinv : 1 / (2 * τ) ≤ 1 / (2 * (t / 2)) :=
                        one_div_le_one_div_of_le (by positivity) (by linarith)
                      have h1 : (1 / (2 * τ)) * heatKernel3 τ (r τ - y) ≤
                          (1 / (2 * (t / 2))) * heatKernel3 τ (r τ - y) :=
                        mul_le_mul_of_nonneg_right hinv hK_nonneg
                      exact mul_le_mul h1 hsub_le (norm_nonneg _) (by positivity)
                  _ = (1 / (2 * (t / 2))) * B * heatKernel3 τ (r τ - y) := by ring
              calc |gradHeatKernel3 τ (r τ - y) k| * |crossE1Euclid3 (r τ) k|
                  ≤ ((1 / (2 * (t / 2))) * B * heatKernel3 τ (r τ - y)) * ‖x‖ :=
                    mul_le_mul hg1 (hcross_le k) (abs_nonneg _) (by positivity)
                _ = (1 / (2 * (t / 2))) * B * ‖x‖ * heatKernel3 τ (r τ - y) := by ring
          _ = 3 * (1 / (2 * (t / 2))) * B * ‖x‖ * heatKernel3 τ (r τ - y) := by
              simp [Finset.sum_const]; ring
      have hterm1 : |‖r τ - y‖ ^ 2 / (4 * τ ^ 2) - 3 / (2 * τ)| ≤
          B ^ 2 / (4 * (t / 2) ^ 2) + 3 / (2 * (t / 2)) := by
        calc |‖r τ - y‖ ^ 2 / (4 * τ ^ 2) - 3 / (2 * τ)|
            ≤ |‖r τ - y‖ ^ 2 / (4 * τ ^ 2)| + |3 / (2 * τ)| := abs_sub _ _
          _ = ‖r τ - y‖ ^ 2 / (4 * τ ^ 2) + 3 / (2 * τ) := by
              rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          _ ≤ B ^ 2 / (4 * (t / 2) ^ 2) + 3 / (2 * (t / 2)) := by
              gcongr
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc |((‖r τ - y‖ ^ 2 / (4 * τ ^ 2) - 3 / (2 * τ)) * heatKernel3 τ (r τ - y)) -
              om * ∑ k : Fin 3, gradHeatKernel3 τ (r τ - y) k * crossE1Euclid3 (r τ) k|
          ≤ |(‖r τ - y‖ ^ 2 / (4 * τ ^ 2) - 3 / (2 * τ)) * heatKernel3 τ (r τ - y)| +
            |om * ∑ k : Fin 3, gradHeatKernel3 τ (r τ - y) k * crossE1Euclid3 (r τ) k| :=
            abs_sub _ _
        _ = |‖r τ - y‖ ^ 2 / (4 * τ ^ 2) - 3 / (2 * τ)| * heatKernel3 τ (r τ - y) +
            |om| * |∑ k : Fin 3, gradHeatKernel3 τ (r τ - y) k * crossE1Euclid3 (r τ) k| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hK_nonneg]
        _ ≤ (B ^ 2 / (4 * (t / 2) ^ 2) + 3 / (2 * (t / 2))) * heatKernel3 τ (r τ - y) +
            |om| * (3 * (1 / (2 * (t / 2))) * B * ‖x‖ * heatKernel3 τ (r τ - y)) := by
            gcongr
        _ = ((B ^ 2 / (4 * (t / 2) ^ 2) + 3 / (2 * (t / 2))) +
              |om| * 3 * (1 / (2 * (t / 2))) * B * ‖x‖) * heatKernel3 τ (r τ - y) := by ring
        _ ≤ C0 := mul_le_mul_of_nonneg_left hK_le (by positivity)
  have hF_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (F τ) volume :=
    Eventually.of_forall fun τ ↦
      (((contDiff_heatKernel3 τ).continuous.comp (continuous_const.sub continuous_id)).mul
        hf.continuous).aestronglyMeasurable
  have hF_int : Integrable (F t) volume :=
    (((contDiff_heatKernel3 t).continuous.comp (continuous_const.sub continuous_id)).mul
      hf.continuous).integrable_of_hasCompactSupport hcs.mul_left
  have hF'_meas : AEStronglyMeasurable (F' t) volume := by
    have hcontK : Continuous (fun y : Euclid3 ↦ heatKernel3 t (r t - y)) :=
      (contDiff_heatKernel3 t).continuous.comp (continuous_const.sub continuous_id)
    have hcontG : ∀ k : Fin 3, Continuous (fun y : Euclid3 ↦ gradHeatKernel3 t (r t - y) k) := by
      intro k
      have h1 : Continuous (fun y : Euclid3 ↦
          (-(1 / (2 * t)) * heatKernel3 t (r t - y)) * (r t - y) k) :=
        (continuous_const.mul hcontK).mul
          ((EuclideanSpace.proj k).continuous.comp (continuous_const.sub continuous_id))
      simpa only [gradHeatKernel3_apply, PiLp.smul_apply, smul_eq_mul] using h1
    have hcontF' : Continuous (F' t) :=
      ((((((continuous_const.sub continuous_id).norm.pow 2).div_const _).sub continuous_const).mul
        hcontK).sub (continuous_const.mul (continuous_finsetSum _ fun k _ ↦
          (hcontG k).mul continuous_const))).mul hf.continuous
    exact hcontF'.aestronglyMeasurable
  have hIoo : Ioo (t / 2) (2 * t) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hIoo hF_meas hF_int hF'_meas
    hbound hbound_int (Eventually.of_forall hdiff)).2
  have hEqFun : (fun τ ↦ ∫ y, F τ y) = (fun τ ↦ heatConv τ f (r τ)) := by
    funext τ; rw [heatConv_apply]; simp only [F, smul_eq_mul]
  rw [hEqFun] at hmain
  refine hmain.congr_deriv ?_
  -- Identify `∫ y, F' t y` with `Δ (K_t * f)(r t) - om * (e_1 × r t) · ∇(K_t * f)(r t)`.
  have h1_int : Integrable (fun y : Euclid3 ↦
      ((‖r t - y‖ ^ 2 / (4 * t ^ 2) - 3 / (2 * t)) * heatKernel3 t (r t - y)) * f y) := by
    have hcont : Continuous (fun y : Euclid3 ↦
        ((‖r t - y‖ ^ 2 / (4 * t ^ 2) - 3 / (2 * t)) * heatKernel3 t (r t - y)) * f y) :=
      (((((continuous_const.sub continuous_id).norm.pow 2).div_const _).sub continuous_const).mul
        ((contDiff_heatKernel3 t).continuous.comp (continuous_const.sub continuous_id))).mul
        hf.continuous
    exact hcont.integrable_of_hasCompactSupport hcs.mul_left
  have h2_int : ∀ k : Fin 3, Integrable (fun y : Euclid3 ↦
      gradHeatKernel3 t (r t - y) k * crossE1Euclid3 (r t) k * f y) := by
    intro k
    have hcont : Continuous (fun y : Euclid3 ↦
        gradHeatKernel3 t (r t - y) k * crossE1Euclid3 (r t) k * f y) := by
      have hcontK : Continuous (fun y : Euclid3 ↦ heatKernel3 t (r t - y)) :=
        (contDiff_heatKernel3 t).continuous.comp (continuous_const.sub continuous_id)
      have hcontG : Continuous (fun y : Euclid3 ↦ gradHeatKernel3 t (r t - y) k) := by
        have h1 : Continuous (fun y : Euclid3 ↦
            (-(1 / (2 * t)) * heatKernel3 t (r t - y)) * (r t - y) k) :=
          (continuous_const.mul hcontK).mul
            ((EuclideanSpace.proj k).continuous.comp (continuous_const.sub continuous_id))
        simpa only [gradHeatKernel3_apply, PiLp.smul_apply, smul_eq_mul] using h1
      exact (hcontG.mul continuous_const).mul hf.continuous
    exact hcont.integrable_of_hasCompactSupport hcs.mul_left
  have hF'_split : F' t = fun y ↦
      (((‖r t - y‖ ^ 2 / (4 * t ^ 2) - 3 / (2 * t)) * heatKernel3 t (r t - y)) * f y) -
      om * ∑ k : Fin 3, gradHeatKernel3 t (r t - y) k * crossE1Euclid3 (r t) k * f y := by
    funext y; simp only [F', sub_mul, Finset.sum_mul, mul_assoc]
  rw [hF'_split, integral_sub h1_int ((integrable_finsetSum _ fun k _ ↦ h2_int k).const_mul om),
    integral_const_mul, integral_finsetSum _ fun k _ ↦ h2_int k]
  congr 1
  · -- First term: `Δ (K_t * f) (r t)` via `sum_partialDerivReal_gradHeatKernel3` and IBP.
    have hsum_eq : (fun y ↦ ((‖r t - y‖ ^ 2 / (4 * t ^ 2) - 3 / (2 * t)) *
        heatKernel3 t (r t - y)) * f y) =
        fun y ↦
          ∑ m : Fin 3, partialDerivReal m (fun w ↦ gradHeatKernel3 t w m) (r t - y) * f y := by
      funext y; rw [← sum_partialDerivReal_gradHeatKernel3 ht (r t - y), Finset.sum_mul]
    have hm_int : ∀ m : Fin 3, Integrable (fun y : Euclid3 ↦
        partialDerivReal m (fun w ↦ gradHeatKernel3 t w m) (r t - y) * f y) := by
      intro m
      have hcd : ContDiff ℝ ∞ (fun w : Euclid3 ↦ gradHeatKernel3 t w m) := by
        have h1 : (fun w : Euclid3 ↦ gradHeatKernel3 t w m) =
            fun w ↦ (-(1 / (2 * t)) * heatKernel3 t w) * w m := by
          funext w; rw [gradHeatKernel3_apply]; simp [PiLp.smul_apply]
        rw [h1]
        have hproj : ContDiff ℝ ∞ (fun w : Euclid3 ↦ w m) :=
          (EuclideanSpace.proj (𝕜 := ℝ) m).contDiff
        exact (contDiff_const.mul (contDiff_heatKernel3 t)).mul hproj
      have hcont : Continuous (fun y : Euclid3 ↦
          partialDerivReal m (fun w ↦ gradHeatKernel3 t w m) (r t - y) * f y) :=
        ((contDiff_partialDerivReal m hcd).continuous.comp (continuous_const.sub continuous_id)).mul
          hf.continuous
      exact hcont.integrable_of_hasCompactSupport hcs.mul_left
    rw [hsum_eq, integral_finsetSum _ fun m _ ↦ hm_int m]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcd_w : ContDiff ℝ ∞ (fun w : Euclid3 ↦ gradHeatKernel3 t w m) := by
      have h1' : (fun w : Euclid3 ↦ gradHeatKernel3 t w m) =
          fun w ↦ (-(1 / (2 * t)) * heatKernel3 t w) * w m := by
        funext w; rw [gradHeatKernel3_apply]; simp [PiLp.smul_apply]
      rw [h1']
      have hproj : ContDiff ℝ ∞ (fun w : Euclid3 ↦ w m) :=
        (EuclideanSpace.proj (𝕜 := ℝ) m).contDiff
      exact (contDiff_const.mul (contDiff_heatKernel3 t)).mul hproj
    have hcd_g : ContDiff ℝ 1 (fun y : Euclid3 ↦ gradHeatKernel3 t (r t - y) m) :=
      (hcd_w.comp (contDiff_const.sub contDiff_id)).of_le (by simp)
    have hcs_u : IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) f :=
      ⟨hcs, hf, subset_univ _⟩
    have hibp := setIntegral_partialDerivReal_mul_add_mul_partialDerivReal_eq_zero m hcd_g hcs_u
    simp only [Measure.restrict_univ] at hibp
    have hpd_g : ∀ y : Euclid3, partialDerivReal m (fun w ↦ gradHeatKernel3 t (r t - w) m) y =
        -partialDerivReal m (fun w ↦ gradHeatKernel3 t w m) (r t - y) := by
      intro y
      have h1 : HasFDerivAt (fun w : Euclid3 ↦ r t - w)
          (-(ContinuousLinearMap.id ℝ Euclid3)) y := by
        simpa using (hasFDerivAt_const (r t) y).fun_sub (hasFDerivAt_id y)
      have h2 : HasFDerivAt (fun w : Euclid3 ↦ gradHeatKernel3 t w m)
          (fderiv ℝ (fun w ↦ gradHeatKernel3 t w m) (r t - y)) (r t - y) :=
        (hcd_w.differentiable (by simp) (r t - y)).hasFDerivAt
      have hcomp : HasFDerivAt (fun w : Euclid3 ↦ gradHeatKernel3 t (r t - w) m)
          ((fderiv ℝ (fun w ↦ gradHeatKernel3 t w m) (r t - y)).comp
            (-(ContinuousLinearMap.id ℝ Euclid3))) y := h2.comp y h1
      rw [partialDerivReal_apply, hcomp.fderiv]
      simp only [ContinuousLinearMap.comp_apply, neg_apply,
        ContinuousLinearMap.id_apply, map_neg, ← partialDerivReal_apply]
    have hneg_eq :
        ∫ y : Euclid3, partialDerivReal m (fun w ↦ gradHeatKernel3 t w m) (r t - y) * f y =
        ∫ y : Euclid3, gradHeatKernel3 t (r t - y) m * partialDerivReal m f y := by
      have hrew : (fun y : Euclid3 ↦
          partialDerivReal m (fun w ↦ gradHeatKernel3 t (r t - w) m) y * f y) =
          fun y ↦ -(partialDerivReal m (fun w ↦ gradHeatKernel3 t w m) (r t - y) * f y) := by
        funext y; rw [hpd_g y]; ring
      rw [hrew, integral_neg] at hibp
      linarith
    have hcs_m : HasCompactSupport (partialDerivReal m f) := (hcs_u.partialDerivReal m).1
    have hf_m : ContDiff ℝ ∞ (partialDerivReal m f) := contDiff_partialDerivReal m hf
    rw [hneg_eq, ← heatConv_partialDerivReal_eq_gradHeatKernel3 ht hf_m hcs_m m (r t),
      ← partialDerivReal_heatConv t hf_m hcs_m m (r t)]
    have hfun_eq : heatConv t (partialDerivReal m f) = partialDerivReal m (heatConv t f) := by
      funext z; exact (partialDerivReal_heatConv t hf hcs m z).symm
    rw [hfun_eq]
  · -- Second term: `om * ∑ k, (e_1 × r t)_k * ∂_k (K_t * f)(r t)`.
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrew : (fun y : Euclid3 ↦ gradHeatKernel3 t (r t - y) k * crossE1Euclid3 (r t) k * f y) =
        fun y ↦ crossE1Euclid3 (r t) k * (gradHeatKernel3 t (r t - y) k * f y) := by
      funext y; ring
    rw [hrew, integral_const_mul, ← heatConv_partialDerivReal_eq_gradHeatKernel3 ht hf hcs k (r t),
      ← partialDerivReal_heatConv t hf hcs k (r t)]

/-- Pure heat equation $\partial_t (K_t * f)(z) = \Delta (K_t * f)(z)$ for smooth compactly
supported $f$. -/
theorem hasDerivAt_heatConv_time {t : ℝ} (ht : 0 < t)
    {f : Euclid3 → ℝ} (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) (z : Euclid3) :
    HasDerivAt (fun τ : ℝ ↦ heatConv τ f z)
      (∑ m : Fin 3, partialDerivReal m (partialDerivReal m (heatConv t f)) z) t := by
  simpa using hasDerivAt_heatConv_rot_time ht 0 hf hcs z

/-- Uniform spatial decay $|(K_t * f)(z)| \le C (1 + \|z\|^2)^{-4}$ for all $t \in (0, T]$
and all $z \in \mathbb{R}^3$. -/
theorem exists_bound_heatConv_Ioc_pow4 {f : Euclid3 → ℝ} (hf : Continuous f)
    (hcs : HasCompactSupport f) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) T, ∀ z : Euclid3,
      |heatConv t f z| ≤ C * ((1 + ‖z‖ ^ 2) ^ 4)⁻¹ := by
  obtain ⟨R, M, hR1, hM0, hsupp, hM⟩ := exists_support_radius_and_bound hf hcs
  have hI_int : Integrable (fun y : Euclid3 ↦ |f y|) :=
    hf.abs.integrable_of_hasCompactSupport hcs.abs
  let If : ℝ := ∫ y : Euclid3, |f y|
  have hIf0 : 0 ≤ If := integral_nonneg fun _ ↦ abs_nonneg _
  let C1 : ℝ := M * (1 + (2 * R) ^ 2) ^ 4
  let C2 : ℝ := 16 * (24 * 16 ^ 4) * T ^ 2 * Real.sqrt T /
    ((4 * Real.pi) * Real.sqrt (4 * Real.pi)) * If
  refine ⟨max C1 C2, le_trans (by positivity : 0 ≤ C1) (le_max_left _ _), fun t ht z ↦ ?_⟩
  have htpos : 0 < t := ht.1
  have htT : t ≤ T := ht.2
  have hden_pos : 0 < (1 + ‖z‖ ^ 2) ^ 4 := by positivity
  by_cases hz : ‖z‖ ≤ 2 * R
  · have hbound_M : |heatConv t f z| ≤ M := by
      rw [heatConv_apply]
      calc |∫ y : Euclid3, heatKernel3 t (z - y) • f y|
          = ‖∫ y : Euclid3, heatKernel3 t (z - y) * f y‖ := by
            simp [Real.norm_eq_abs, smul_eq_mul]
        _ ≤ ∫ y : Euclid3, ‖heatKernel3 t (z - y) * f y‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y : Euclid3, heatKernel3 t (z - y) * M := by
            have hint1 : Integrable (fun y : Euclid3 ↦ ‖heatKernel3 t (z - y) * f y‖) :=
              ((((contDiff_heatKernel3 t).continuous.comp
                (continuous_const.sub continuous_id)).mul hf).norm).integrable_of_hasCompactSupport
                hcs.mul_left.norm
            have hint2 : Integrable (fun y : Euclid3 ↦ heatKernel3 t (z - y) * M) :=
              ((integrable_heatKernel3 htpos).comp_sub_left z).mul_const M
            refine integral_mono hint1 hint2 fun y ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel3_nonneg htpos _)]
            exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hM y)
              (heatKernel3_nonneg htpos _)
        _ = M := by
            rw [integral_mul_const, integral_sub_left_eq_self (heatKernel3 t) volume z,
              integral_heatKernel3 htpos, one_mul]
    have hpow_le : (1 + ‖z‖ ^ 2) ^ 4 ≤ (1 + (2 * R) ^ 2) ^ 4 := by gcongr
    calc |heatConv t f z| ≤ M := hbound_M
      _ = M * (1 + ‖z‖ ^ 2) ^ 4 * ((1 + ‖z‖ ^ 2) ^ 4)⁻¹ := by
          field_simp [ne_of_gt hden_pos]
      _ ≤ C1 * ((1 + ‖z‖ ^ 2) ^ 4)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hpow_le hM0
      _ ≤ max C1 C2 * ((1 + ‖z‖ ^ 2) ^ 4)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hz
    have hz_pos : 0 < ‖z‖ := by linarith
    have hz_ge2 : 2 ≤ ‖z‖ := by linarith
    have hK_far : ∀ y : Euclid3, ‖y‖ ≤ R →
        heatKernel3 t (z - y) ≤
          (24 * 16 ^ 4) * T ^ 2 * Real.sqrt T /
            ((4 * Real.pi) * Real.sqrt (4 * Real.pi)) / ‖z‖ ^ 8 := by
      intro y hy
      have hzy : ‖z‖ / 2 ≤ ‖z - y‖ := by
        have htri := norm_sub_norm_le z y
        linarith
      have hsq : ‖z‖ ^ 2 / 4 ≤ ‖z - y‖ ^ 2 := by nlinarith
      have ha_pos : 0 < ‖z‖ ^ 2 / (16 * t) := by positivity
      have hexp1 : Real.exp (-‖z - y‖ ^ 2 / (4 * t)) ≤ Real.exp (-(‖z‖ ^ 2 / (16 * t))) := by
        refine Real.exp_le_exp.mpr ?_
        have hcmp : ‖z‖ ^ 2 / (16 * t) ≤ ‖z - y‖ ^ 2 / (4 * t) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        rw [neg_div]; linarith
      have hexp2 : Real.exp (-(‖z‖ ^ 2 / (16 * t))) ≤ 24 / (‖z‖ ^ 2 / (16 * t)) ^ 4 :=
        exp_neg_le_24_div_pow4 ha_pos
      have hexp_simp : 24 / (‖z‖ ^ 2 / (16 * t)) ^ 4 = 24 * 16 ^ 4 * t ^ 4 / ‖z‖ ^ 8 := by
        field_simp [ne_of_gt hz_pos, ne_of_gt htpos]
      have hsqrt_mul : Real.sqrt (4 * Real.pi * t) = Real.sqrt (4 * Real.pi) * Real.sqrt t :=
        Real.sqrt_mul (by positivity) t
      have ht_pow : t ^ 4 / (t * Real.sqrt t) = t ^ 2 * Real.sqrt t := by
        have hst : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr htpos)
        have hsqt : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (le_of_lt htpos)
        field_simp [ne_of_gt htpos, hst]
        nlinarith
      have ht_le : t ^ 2 * Real.sqrt t ≤ T ^ 2 * Real.sqrt T := by
        gcongr
      rw [heatKernel3_apply]
      calc ((4 * Real.pi * t) * Real.sqrt (4 * Real.pi * t))⁻¹ *
              Real.exp (-‖z - y‖ ^ 2 / (4 * t))
          ≤ ((4 * Real.pi * t) * Real.sqrt (4 * Real.pi * t))⁻¹ *
              (24 * 16 ^ 4 * t ^ 4 / ‖z‖ ^ 8) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact hexp1.trans (hexp2.trans_eq hexp_simp)
        _ = (24 * 16 ^ 4) * (t ^ 4 / (t * Real.sqrt t)) /
              ((4 * Real.pi) * Real.sqrt (4 * Real.pi)) / ‖z‖ ^ 8 := by
            rw [hsqrt_mul]
            field_simp [ne_of_gt Real.pi_pos, ne_of_gt htpos,
              ne_of_gt (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 4 * Real.pi)),
              ne_of_gt (Real.sqrt_pos.mpr htpos), ne_of_gt hz_pos]
        _ = (24 * 16 ^ 4) * (t ^ 2 * Real.sqrt t) /
              ((4 * Real.pi) * Real.sqrt (4 * Real.pi)) / ‖z‖ ^ 8 := by rw [ht_pow]
        _ ≤ (24 * 16 ^ 4) * T ^ 2 * Real.sqrt T /
              ((4 * Real.pi) * Real.sqrt (4 * Real.pi)) / ‖z‖ ^ 8 := by
            have h1 : (24 * 16 ^ 4) * (t ^ 2 * Real.sqrt t) ≤
                (24 * 16 ^ 4) * (T ^ 2 * Real.sqrt T) := by gcongr
            have h2 := div_le_div_of_nonneg_right h1
              (by positivity : 0 ≤ (4 * Real.pi) * Real.sqrt (4 * Real.pi))
            have h3 := div_le_div_of_nonneg_right h2 (by positivity : 0 ≤ ‖z‖ ^ 8)
            simpa [mul_assoc] using h3
    let A : ℝ := (24 * 16 ^ 4) * T ^ 2 * Real.sqrt T /
      ((4 * Real.pi) * Real.sqrt (4 * Real.pi)) / ‖z‖ ^ 8
    have hA_bound : |heatConv t f z| ≤ A * If := by
      rw [heatConv_apply]
      calc |∫ y : Euclid3, heatKernel3 t (z - y) • f y|
          = ‖∫ y : Euclid3, heatKernel3 t (z - y) * f y‖ := by
            simp [Real.norm_eq_abs, smul_eq_mul]
        _ ≤ ∫ y : Euclid3, ‖heatKernel3 t (z - y) * f y‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y : Euclid3, A * |f y| := by
            have hint1 : Integrable (fun y : Euclid3 ↦ ‖heatKernel3 t (z - y) * f y‖) :=
              ((((contDiff_heatKernel3 t).continuous.comp
                (continuous_const.sub continuous_id)).mul hf).norm).integrable_of_hasCompactSupport
                hcs.mul_left.norm
            refine integral_mono hint1 (hI_int.const_mul A) fun y ↦ ?_
            by_cases hy : R < ‖y‖
            · simp [hsupp y hy]
            · push Not at hy
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel3_nonneg htpos _)]
              exact mul_le_mul_of_nonneg_right (hK_far y hy) (abs_nonneg _)
        _ = A * If := integral_const_mul A _
    have h16 : (1 + ‖z‖ ^ 2) ^ 4 ≤ 16 * ‖z‖ ^ 8 := by
      have h1 : 1 + ‖z‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 := by nlinarith
      calc (1 + ‖z‖ ^ 2) ^ 4 ≤ (2 * ‖z‖ ^ 2) ^ 4 := by gcongr
        _ = 16 * ‖z‖ ^ 8 := by ring
    have hinv_z : (‖z‖ ^ 8)⁻¹ ≤ 16 * ((1 + ‖z‖ ^ 2) ^ 4)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      calc (1 : ℝ) = (1 + ‖z‖ ^ 2) ^ 4 * ((1 + ‖z‖ ^ 2) ^ 4)⁻¹ := by
            field_simp [ne_of_gt hden_pos]
        _ ≤ (16 * ‖z‖ ^ 8) * ((1 + ‖z‖ ^ 2) ^ 4)⁻¹ :=
            mul_le_mul_of_nonneg_right h16 (by positivity)
        _ = (16 * ((1 + ‖z‖ ^ 2) ^ 4)⁻¹) * ‖z‖ ^ 8 := by ring
    calc |heatConv t f z| ≤ A * If := hA_bound
      _ = ((24 * 16 ^ 4) * T ^ 2 * Real.sqrt T /
            ((4 * Real.pi) * Real.sqrt (4 * Real.pi)) * If) * (‖z‖ ^ 8)⁻¹ := by
          simp only [A]; ring
      _ ≤ ((24 * 16 ^ 4) * T ^ 2 * Real.sqrt T /
            ((4 * Real.pi) * Real.sqrt (4 * Real.pi)) * If) * (16 * ((1 + ‖z‖ ^ 2) ^ 4)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv_z (by positivity)
      _ = C2 * ((1 + ‖z‖ ^ 2) ^ 4)⁻¹ := by simp only [C2]; ring
      _ ≤ max C1 C2 * ((1 + ‖z‖ ^ 2) ^ 4)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Pointwise $O(t^{-3/2})$ $L^\infty$ decay of `heatConv t f` for integrable $f$. -/
theorem norm_heatConv_le_inv_rpow {t : ℝ} (ht : 0 < t) {f : Euclid3 → ℝ}
    (hf : Integrable f) (z : Euclid3) :
    |heatConv t f z| ≤
      ((4 * Real.pi * t) * Real.sqrt (4 * Real.pi * t))⁻¹ * ∫ y : Euclid3, |f y| := by
  rw [heatConv_apply, ← integral_const_mul]
  calc |∫ y : Euclid3, heatKernel3 t (z - y) • f y|
      = ‖∫ y : Euclid3, heatKernel3 t (z - y) * f y‖ := by simp [Real.norm_eq_abs, smul_eq_mul]
    _ ≤ ∫ y : Euclid3, ‖heatKernel3 t (z - y) * f y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : Euclid3, ((4 * Real.pi * t) * Real.sqrt (4 * Real.pi * t))⁻¹ * |f y| := by
        have hdom : Integrable (fun y : Euclid3 ↦
            ((4 * Real.pi * t) * Real.sqrt (4 * Real.pi * t))⁻¹ * |f y|) :=
          hf.abs.const_mul _
        have hint1 : Integrable (fun y : Euclid3 ↦ ‖heatKernel3 t (z - y) * f y‖) := by
          refine hdom.mono' ((((contDiff_heatKernel3 t).continuous.comp
            (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
            hf.aestronglyMeasurable).norm) (Eventually.of_forall fun y ↦ ?_)
          rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel3_nonneg ht _)]
          exact mul_le_mul_of_nonneg_right (heatKernel3_le ht _) (abs_nonneg _)
        refine integral_mono hint1 hdom fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel3_nonneg ht _)]
        exact mul_le_mul_of_nonneg_right (heatKernel3_le ht _) (abs_nonneg _)

/-- $L^1$ contractivity of `heatConv t` for integrable $f$. -/
theorem integrable_and_integral_norm_heatConv_le {t : ℝ} (ht : 0 < t) {f : Euclid3 → ℝ}
    (hf : Integrable f) :
    Integrable (heatConv t f) ∧ ∫ z : Euclid3, |heatConv t f z| ≤ ∫ y : Euclid3, |f y| := by
  let g : Euclid3 × Euclid3 → ℝ := fun p ↦ heatKernel3 t (p.1 - p.2) * |f p.2|
  have hK_aem : AEStronglyMeasurable (fun p : Euclid3 × Euclid3 ↦ heatKernel3 t (p.1 - p.2))
      (volume.prod volume) :=
    ((contDiff_heatKernel3 t).continuous.comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  have hprod_int : Integrable g (volume.prod volume) := by
    have hg_aem : AEStronglyMeasurable g (volume.prod volume) :=
      hK_aem.mul (hf.abs.aestronglyMeasurable.comp_snd (μ := volume))
    rw [integrable_prod_iff' hg_aem]
    refine ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
    · exact ((integrable_heatKernel3 ht).comp_sub_right y).mul_const |f y|
    · have hEq : (fun y : Euclid3 ↦ ∫ z : Euclid3, ‖g (z, y)‖) = fun y ↦ |f y| := by
        funext y
        have hnn : ∀ z : Euclid3, ‖g (z, y)‖ = heatKernel3 t (z - y) * |f y| := fun z ↦ by
          simp only [g, Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel3_nonneg ht _),
            abs_abs]
        simp_rw [hnn, integral_mul_const, integral_sub_right_eq_self (heatKernel3 t) y,
          integral_heatKernel3 ht, one_mul]
      rw [hEq]; exact hf.abs
  have hjoint_int : Integrable (fun p : Euclid3 × Euclid3 ↦ heatKernel3 t (p.1 - p.2) * f p.2)
      (volume.prod volume) := by
    refine hprod_int.mono' (hK_aem.mul (hf.aestronglyMeasurable.comp_snd (μ := volume)))
      (Eventually.of_forall fun p ↦ ?_)
    simp only [g, Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel3_nonneg ht _)]
    exact le_rfl
  have hint : Integrable (heatConv t f) := by
    have h1 := hjoint_int.integral_prod_left
    exact h1.congr (Eventually.of_forall fun z ↦ by rw [heatConv_apply]; simp [smul_eq_mul])
  have hdom : Integrable (fun z : Euclid3 ↦ ∫ y : Euclid3, g (z, y)) := hprod_int.integral_prod_left
  have hpt : ∀ z : Euclid3, |heatConv t f z| ≤ ∫ y : Euclid3, g (z, y) := by
    intro z
    rw [heatConv_apply]
    calc |∫ y : Euclid3, heatKernel3 t (z - y) • f y|
        = ‖∫ y : Euclid3, heatKernel3 t (z - y) * f y‖ := by simp [Real.norm_eq_abs, smul_eq_mul]
      _ ≤ ∫ y : Euclid3, ‖heatKernel3 t (z - y) * f y‖ := norm_integral_le_integral_norm _
      _ = ∫ y : Euclid3, g (z, y) := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          simp only [g, Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel3_nonneg ht _)]
  refine ⟨hint, ?_⟩
  calc ∫ z : Euclid3, |heatConv t f z|
      ≤ ∫ z : Euclid3, ∫ y : Euclid3, g (z, y) := integral_mono hint.abs hdom hpt
    _ = ∫ y : Euclid3, ∫ z : Euclid3, g (z, y) := integral_integral_swap hprod_int
    _ = ∫ y : Euclid3, |f y| := by
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        simp only [g, integral_mul_const, integral_sub_right_eq_self (heatKernel3 t) y,
          integral_heatKernel3 ht, one_mul]

end HeatConvCalculus

/-! ### Section 2: The Biot–Savart / Newton-Gradient Kernel -/

section BiotSavartKernel

/-- The 3D Biot–Savart / Newton-gradient kernel
$N(z) = -\int_0^\infty \nabla K_t(z)\,dt = z / (4\pi \|z\|^3)$ for $z \neq 0$, and $N(0) = 0$. -/
noncomputable def biotSavartKernel (z : Euclid3) : Euclid3 :=
  if z = 0 then 0 else -∫ t in Ioi (0 : ℝ), gradHeatKernel3 t z

/-- Value of `biotSavartKernel` at the origin. -/
@[simp] lemma biotSavartKernel_zero : biotSavartKernel 0 = 0 := by simp [biotSavartKernel]

/-- Oddness $N(-z) = -N(z)$ of the Biot–Savart kernel. -/
theorem biotSavartKernel_neg (z : Euclid3) : biotSavartKernel (-z) = -biotSavartKernel z := by
  by_cases hz : z = 0
  · simp [hz]
  · have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
    simp only [biotSavartKernel, hz, hnz, ↓reduceIte, gradHeatKernel3_neg, integral_neg, neg_neg]

/-- Component evaluation of `biotSavartKernel z` for $z \neq 0$. -/
lemma biotSavartKernel_apply_of_ne_zero {z : Euclid3} (hz : z ≠ 0) (k : Fin 3) :
    biotSavartKernel z k = -∫ t in Ioi (0 : ℝ), gradHeatKernel3 t z k := by
  simp only [biotSavartKernel, hz, ↓reduceIte, PiLp.neg_apply]
  have hint := (integrableOn_and_integral_norm_gradHeatKernel3 hz).1
  have hcomm := (EuclideanSpace.proj k).integral_comp_comm hint
  change -((EuclideanSpace.proj k) (∫ t in Ioi (0 : ℝ), gradHeatKernel3 t z)) = _
  rw [← hcomm]
  rfl

/-- Pointwise inverse-square decay $\|N(z)\| \le C_N \|z\|^{-2}$. -/
theorem norm_biotSavartKernel_le (z : Euclid3) :
    ‖biotSavartKernel z‖ ≤ biotSavartConst * ‖z‖ ^ (-2 : ℤ) := by
  by_cases hz : z = 0
  · simp [hz]
  · simp only [biotSavartKernel, hz, ↓reduceIte, norm_neg]
    exact (norm_integral_le_integral_norm _).trans
      (integrableOn_and_integral_norm_gradHeatKernel3 hz).2

/-- Strong measurability of `biotSavartKernel` on $\mathbb{R}^3$. -/
theorem stronglyMeasurable_biotSavartKernel : StronglyMeasurable biotSavartKernel := by
  have hcont : ContinuousOn (fun p : Euclid3 × ℝ ↦ gradHeatKernel3 p.2 p.1)
      (Set.univ ×ˢ Ioi (0 : ℝ)) := by
    have hne : ∀ p ∈ (Set.univ : Set Euclid3) ×ˢ Ioi (0 : ℝ),
        (4 * Real.pi * p.2) * Real.sqrt (4 * Real.pi * p.2) ≠ 0 := by
      rintro ⟨_, t⟩ ⟨_, ht⟩; have ht0 : 0 < t := ht; positivity
    have hne4 : ∀ p ∈ (Set.univ : Set Euclid3) ×ˢ Ioi (0 : ℝ), 4 * p.2 ≠ 0 := by
      rintro ⟨_, t⟩ ⟨_, ht⟩; have ht0 : 0 < t := ht; positivity
    have hpref : ContinuousOn (fun p : Euclid3 × ℝ ↦
        ((4 * Real.pi * p.2) * Real.sqrt (4 * Real.pi * p.2))⁻¹)
        (Set.univ ×ˢ Ioi (0 : ℝ)) :=
      (((continuous_const.mul continuous_snd).mul
        ((continuous_const.mul continuous_snd).sqrt)).continuousOn).inv₀ hne
    have hexp : ContinuousOn (fun p : Euclid3 × ℝ ↦
        Real.exp (-‖p.1‖ ^ 2 / (4 * p.2))) (Set.univ ×ˢ Ioi (0 : ℝ)) :=
      Real.continuous_exp.comp_continuousOn
        ((continuous_fst.norm.pow 2).neg.continuousOn.div
          (continuous_const.mul continuous_snd).continuousOn hne4)
    have hK : ContinuousOn (fun p : Euclid3 × ℝ ↦ heatKernel3 p.2 p.1)
        (Set.univ ×ˢ Ioi (0 : ℝ)) := by
      have h1 := hpref.mul hexp
      exact h1
    have hinv : ContinuousOn (fun p : Euclid3 × ℝ ↦ -(1 / (2 * p.2)))
        (Set.univ ×ˢ Ioi (0 : ℝ)) := by
      refine (continuousOn_const.div (continuous_const.mul continuous_snd).continuousOn ?_).neg
      rintro ⟨_, t⟩ ⟨_, ht⟩; have ht0 : 0 < t := ht
      exact mul_ne_zero two_ne_zero (ne_of_gt ht0)
    have hG := (hinv.mul hK).smul continuous_fst.continuousOn
    exact hG
  have hsm_int :
      StronglyMeasurable (fun z : Euclid3 ↦ ∫ t in Ioi (0 : ℝ), gradHeatKernel3 t z) := by
    let S : Set (Euclid3 × ℝ) := Set.univ ×ˢ Ioi (0 : ℝ)
    have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ioi
    have hmeas_pw : Measurable (S.piecewise (fun p : Euclid3 × ℝ ↦ gradHeatKernel3 p.2 p.1) 0) :=
      hcont.measurable_piecewise continuous_zero.continuousOn hS
    have hsm :=
      hmeas_pw.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
    have hEq : (fun z : Euclid3 ↦ ∫ t in Ioi (0 : ℝ), gradHeatKernel3 t z) =
        fun z : Euclid3 ↦ ∫ t in Ioi (0 : ℝ),
          S.piecewise (fun p : Euclid3 × ℝ ↦ gradHeatKernel3 p.2 p.1) 0 (z, t) := by
      funext z
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have hmem : (z, t) ∈ S := ⟨trivial, ht⟩
      simp [Set.piecewise_eq_of_mem _ _ _ hmem]
    rw [hEq]
    exact hsm
  have hdef : biotSavartKernel = fun z : Euclid3 ↦
      if z = 0 then 0 else -(∫ t in Ioi (0 : ℝ), gradHeatKernel3 t z) := rfl
  rw [hdef]
  exact StronglyMeasurable.ite (measurableSet_singleton 0) stronglyMeasurable_const hsm_int.neg

/-- Fundamental identity of the Biot–Savart kernel against the Laplacian:
$\int_{\mathbb{R}^3} N_k(x - y) \Delta \psi(x)\,dx = -\partial_k \psi(y)$ for all
$\psi \in C_c^\infty(\mathbb{R}^3)$. -/
theorem integral_biotSavartKernel_mul_laplacian {ψ : Euclid3 → ℝ}
    (hψ : IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) ψ) (k : Fin 3) (y : Euclid3) :
    Integrable (fun x : Euclid3 ↦
      biotSavartKernel (x - y) k *
        ∑ m : Fin 3, partialDerivReal m (partialDerivReal m ψ) x) ∧
    ∫ x : Euclid3, biotSavartKernel (x - y) k *
        (∑ m : Fin 3, partialDerivReal m (partialDerivReal m ψ) x) =
      -partialDerivReal k ψ y := by
  let g : Euclid3 → ℝ := fun x ↦ ∑ m : Fin 3, partialDerivReal m (partialDerivReal m ψ) x
  have hg_scs : IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) g := by
    have hm : ∀ m : Fin 3, IsSmoothCompactSupportedOn (Set.univ : Set Euclid3)
        (partialDerivReal m (partialDerivReal m ψ)) :=
      fun m ↦ (hψ.partialDerivReal m).partialDerivReal m
    refine ⟨?_, ContDiff.sum fun m _ ↦ (hm m).2.1, subset_univ _⟩
    have hsum_eq : g = ∑ m : Fin 3, partialDerivReal m (partialDerivReal m ψ) := by
      funext x; simp [g]
    rw [hsum_eq]
    exact HasCompactSupport.finset_sum fun m _ ↦ (hm m).1
  obtain ⟨R, M, hR1, hM0, hsupp, hM⟩ :=
    exists_support_radius_and_bound hg_scs.2.1.continuous hg_scs.1
  have hg_int : Integrable g := hg_scs.2.1.continuous.integrable_of_hasCompactSupport hg_scs.1
  let H : ℝ × Euclid3 → ℝ := fun p ↦ -gradHeatKernel3 p.1 (p.2 - y) k * g p.2
  have hcont_grad_x : ∀ t : ℝ, Continuous (fun x : Euclid3 ↦ gradHeatKernel3 t (x - y) k) := by
    intro t
    have hK : Continuous (fun x : Euclid3 ↦ heatKernel3 t (x - y)) :=
      (contDiff_heatKernel3 t).continuous.comp (continuous_id.sub continuous_const)
    have h1 : Continuous (fun x : Euclid3 ↦
        (-(1 / (2 * t)) * heatKernel3 t (x - y)) * (x - y) k) :=
      (continuous_const.mul hK).mul
        ((EuclideanSpace.proj k).continuous.comp (continuous_id.sub continuous_const))
    exact h1
  have hH_int : Integrable H ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hH_meas : AEStronglyMeasurable H ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      have hprod_eq : (volume.restrict (Ioi (0 : ℝ))).prod volume =
          (volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ (Set.univ : Set Euclid3)) := by
        rw [Measure.restrict_prod_eq_prod_univ]
      rw [hprod_eq]
      have hcont : ContinuousOn H (Ioi (0 : ℝ) ×ˢ (Set.univ : Set Euclid3)) := by
        have hne : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (Set.univ : Set Euclid3),
            (4 * Real.pi * p.1) * Real.sqrt (4 * Real.pi * p.1) ≠ 0 := by
          rintro ⟨t, _⟩ ⟨ht, _⟩; have ht0 : 0 < t := ht; positivity
        have hne4 : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (Set.univ : Set Euclid3), 4 * p.1 ≠ 0 := by
          rintro ⟨t, _⟩ ⟨ht, _⟩; have ht0 : 0 < t := ht; positivity
        have hpref : ContinuousOn (fun p : ℝ × Euclid3 ↦
            ((4 * Real.pi * p.1) * Real.sqrt (4 * Real.pi * p.1))⁻¹)
            (Ioi (0 : ℝ) ×ˢ (Set.univ : Set Euclid3)) :=
          (((continuous_const.mul continuous_fst).mul
            ((continuous_const.mul continuous_fst).sqrt)).continuousOn).inv₀ hne
        have hexp : ContinuousOn (fun p : ℝ × Euclid3 ↦
            Real.exp (-‖p.2 - y‖ ^ 2 / (4 * p.1)))
            (Ioi (0 : ℝ) ×ˢ (Set.univ : Set Euclid3)) :=
          Real.continuous_exp.comp_continuousOn
            (((continuous_snd.sub continuous_const).norm.pow 2).neg.continuousOn.div
              (continuous_const.mul continuous_fst).continuousOn hne4)
        have hK : ContinuousOn (fun p : ℝ × Euclid3 ↦ heatKernel3 p.1 (p.2 - y))
            (Ioi (0 : ℝ) ×ˢ (Set.univ : Set Euclid3)) := hpref.mul hexp
        have hinv : ContinuousOn (fun p : ℝ × Euclid3 ↦ -(1 / (2 * p.1)))
            (Ioi (0 : ℝ) ×ˢ (Set.univ : Set Euclid3)) := by
          refine (continuousOn_const.div (continuous_const.mul continuous_fst).continuousOn ?_).neg
          rintro ⟨t, _⟩ ⟨ht, _⟩; have ht0 : 0 < t := ht
          exact mul_ne_zero two_ne_zero (ne_of_gt ht0)
        have hproj_c : ContinuousOn (fun p : ℝ × Euclid3 ↦ (p.2 - y) k)
            (Ioi (0 : ℝ) ×ˢ (Set.univ : Set Euclid3)) :=
          ((EuclideanSpace.proj k).continuous.comp
            (continuous_snd.sub continuous_const)).continuousOn
        have hgrad : ContinuousOn (fun p : ℝ × Euclid3 ↦ gradHeatKernel3 p.1 (p.2 - y) k)
            (Ioi (0 : ℝ) ×ˢ (Set.univ : Set Euclid3)) := (hinv.mul hK).mul hproj_c
        exact (hgrad.neg).mul (hg_scs.2.1.continuous.comp continuous_snd).continuousOn
      exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
    rw [integrable_prod_iff hH_meas]
    refine ⟨?_, ?_⟩
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ ?_
      exact ((hcont_grad_x t).neg.mul hg_scs.2.1.continuous).integrable_of_hasCompactSupport
        hg_scs.1.mul_left
    · -- Bound `t ↦ ∫ x, ‖H (t, x)‖` on `Ioc 0 1` by `O(t^(-1/2))` and on `Ioi 1` by `O(t^(-2))`.
      have hmeas_t : AEStronglyMeasurable (fun t : ℝ ↦ ∫ x : Euclid3, ‖H (t, x)‖)
          (volume.restrict (Ioi (0 : ℝ))) := hH_meas.norm.integral_prod_right'
      have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) :=
        (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      rw [← IntegrableOn, hsplit, integrableOn_union]
      constructor
      · -- On `Ioc 0 1`: `≤ (3 * M / √π) * t ^ (-1/2)`.
        have hrpow : IntegrableOn (fun t : ℝ ↦ (3 * M / Real.sqrt Real.pi) * t ^ (-(1 / 2 : ℝ)))
            (Ioc 0 1) := by
          have h1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) volume 0 1 :=
            intervalIntegral.intervalIntegrable_rpow' (by norm_num)
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h1
          exact h1.const_mul _
        refine hrpow.mono' (hmeas_t.mono_set Ioc_subset_Ioi_self) ?_
        refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
        have ht0 : 0 < t := ht.1
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have hdom_x : Integrable (fun x : Euclid3 ↦ M * ‖gradHeatKernel3 t (x - y)‖) :=
          ((integrable_gradHeatKernel3 ht0).1.norm.comp_sub_right y).const_mul M
        have hint_x : Integrable (fun x : Euclid3 ↦ ‖H (t, x)‖) :=
          ((hcont_grad_x t).neg.mul hg_scs.2.1.continuous).norm.integrable_of_hasCompactSupport
            hg_scs.1.mul_left.norm
        calc ∫ x : Euclid3, ‖H (t, x)‖
            ≤ ∫ x : Euclid3, M * ‖gradHeatKernel3 t (x - y)‖ := by
              refine integral_mono hint_x hdom_x fun x ↦ ?_
              simp only [H, Real.norm_eq_abs, abs_mul, abs_neg]
              have hk_le : |gradHeatKernel3 t (x - y) k| ≤ ‖gradHeatKernel3 t (x - y)‖ := by
                rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ k
              calc |gradHeatKernel3 t (x - y) k| * |g x|
                  ≤ ‖gradHeatKernel3 t (x - y)‖ * M :=
                    mul_le_mul hk_le (by simpa [Real.norm_eq_abs] using hM x) (abs_nonneg _)
                      (norm_nonneg _)
                _ = M * ‖gradHeatKernel3 t (x - y)‖ := mul_comm _ _
          _ = M * ∫ z : Euclid3, ‖gradHeatKernel3 t z‖ := by
              rw [integral_const_mul, integral_sub_right_eq_self
                (fun z ↦ ‖gradHeatKernel3 t z‖) y]
          _ ≤ M * (3 / Real.sqrt (Real.pi * t)) :=
              mul_le_mul_of_nonneg_left (integrable_gradHeatKernel3 ht0).2 hM0
          _ = (3 * M / Real.sqrt Real.pi) * t ^ (-(1 / 2 : ℝ)) := by
              rw [Real.sqrt_mul (le_of_lt Real.pi_pos), Real.rpow_neg (le_of_lt ht0),
                ← Real.sqrt_eq_rpow]
              field_simp [ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos),
                ne_of_gt (Real.sqrt_pos.mpr ht0)]
      · -- On `Ioi 1`: `≤ (∫ |g|) * t ^ (-2)`.
        have hrpow : IntegrableOn (fun t : ℝ ↦ (∫ x : Euclid3, |g x|) * t ^ (-2 : ℝ)) (Ioi 1) :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _
        refine hrpow.mono' (hmeas_t.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
        refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
        have ht0 : 0 < t := lt_trans zero_lt_one ht
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have hdom_x : Integrable (fun x : Euclid3 ↦ t⁻¹ ^ 2 * |g x|) := hg_int.abs.const_mul _
        have hint_x : Integrable (fun x : Euclid3 ↦ ‖H (t, x)‖) :=
          ((hcont_grad_x t).neg.mul hg_scs.2.1.continuous).norm.integrable_of_hasCompactSupport
            hg_scs.1.mul_left.norm
        calc ∫ x : Euclid3, ‖H (t, x)‖
            ≤ ∫ x : Euclid3, t⁻¹ ^ 2 * |g x| := by
              refine integral_mono hint_x hdom_x fun x ↦ ?_
              simp only [H, Real.norm_eq_abs, abs_mul, abs_neg]
              have hk_le : |gradHeatKernel3 t (x - y) k| ≤ t⁻¹ ^ 2 := by
                have h1 : |gradHeatKernel3 t (x - y) k| ≤ ‖gradHeatKernel3 t (x - y)‖ := by
                  rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ k
                exact h1.trans (norm_gradHeatKernel3_le_inv_sq ht0 _)
              exact mul_le_mul_of_nonneg_right hk_le (abs_nonneg _)
          _ = t⁻¹ ^ 2 * ∫ x : Euclid3, |g x| := integral_const_mul _ _
          _ = (∫ x : Euclid3, |g x|) * t ^ (-2 : ℝ) := by
              rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
                zpow_neg, zpow_two, inv_pow]; ring
  -- Step 2: Identify `∫ t in Ioi 0, H (t, x)` with `biotSavartKernel (x - y) k * g x`.
  have hae_x : (fun x : Euclid3 ↦ ∫ t in Ioi (0 : ℝ), H (t, x)) =ᵐ[volume]
      fun x : Euclid3 ↦ biotSavartKernel (x - y) k * g x := by
    have hne_ae : ∀ᵐ x : Euclid3 ∂volume, x ≠ y := by
      rw [ae_iff]; simp
    refine hne_ae.mono fun x hxy ↦ ?_
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
    simp only [H, integral_mul_const, integral_neg, biotSavartKernel_apply_of_ne_zero hsub k]
  have hint_res : Integrable (fun x : Euclid3 ↦ biotSavartKernel (x - y) k * g x) :=
    hH_int.integral_prod_right.congr hae_x
  refine ⟨hint_res, ?_⟩
  have hfubini : ∫ x : Euclid3, biotSavartKernel (x - y) k * g x =
      ∫ t in Ioi (0 : ℝ), ∫ x : Euclid3, H (t, x) := by
    rw [← integral_congr_ae hae_x, ← integral_integral_swap hH_int]
  rw [hfubini]
  -- Step 3: Evaluate `∫ t in Ioi 0, ∫ x, H (t, x)` by FTC on `h₀ t := heatConv t (∂_k ψ) y`.
  let h₀ : ℝ → ℝ := fun t ↦
    if t ≤ 0 then partialDerivReal k ψ y else heatConv t (partialDerivReal k ψ) y
  have hψk : IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) (partialDerivReal k ψ) :=
    hψ.partialDerivReal k
  obtain ⟨_, Mk, _, _, _, hMk⟩ := exists_support_radius_and_bound hψk.2.1.continuous hψk.1
  have hcont0 : ContinuousWithinAt h₀ (Ici (0 : ℝ)) 0 := by
    rw [ContinuousWithinAt, show h₀ 0 = partialDerivReal k ψ y by simp [h₀]]
    have htend := tendsto_heatConv_zero hψk.2.1.continuous hMk y
    rw [Metric.tendsto_nhdsWithin_nhds] at htend ⊢
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := htend ε hε
    refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
    rcases (show (0 : ℝ) ≤ t from ht).eq_or_lt with rfl | htpos
    · simpa [h₀] using hε
    · simpa [h₀, not_le.mpr htpos] using hδ' htpos hdist
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt h₀ (∫ x : Euclid3, H (t, x)) t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hEq_nhds : h₀ =ᶠ[𝓝 t] fun τ ↦ heatConv τ (partialDerivReal k ψ) y := by
      filter_upwards [Ioi_mem_nhds ht0] with τ hτ
      simp [h₀, not_le.mpr hτ]
    have hd := (hasDerivAt_heatConv_time ht0 hψk.2.1 hψk.1 y).congr_of_eventuallyEq hEq_nhds
    refine hd.congr_deriv ?_
    have hsum_eq : ∑ m : Fin 3,
        partialDerivReal m (partialDerivReal m (heatConv t (partialDerivReal k ψ))) y =
        heatConv t (partialDerivReal k g) y := by
      have hterm : ∀ m : Fin 3,
          partialDerivReal m (partialDerivReal m (heatConv t (partialDerivReal k ψ))) y =
            heatConv t (partialDerivReal k (partialDerivReal m (partialDerivReal m ψ))) y := by
        intro m
        have hfun1 : partialDerivReal m (heatConv t (partialDerivReal k ψ)) =
            heatConv t (partialDerivReal m (partialDerivReal k ψ)) := by
          funext z; exact partialDerivReal_heatConv t hψk.2.1 hψk.1 m z
        rw [hfun1, partialDerivReal_heatConv t (contDiff_partialDerivReal m hψk.2.1)
          (hψk.partialDerivReal m).1 m y]
        have hcomm : partialDerivReal m (partialDerivReal m (partialDerivReal k ψ)) =
            partialDerivReal k (partialDerivReal m (partialDerivReal m ψ)) := by
          funext z
          rw [show partialDerivReal m (partialDerivReal k ψ) =
              partialDerivReal k (partialDerivReal m ψ) from
              funext fun w ↦ partialDerivReal_comm m k hψ.2.1 w]
          exact partialDerivReal_comm m k (contDiff_partialDerivReal m hψ.2.1) z
        rw [hcomm]
      simp_rw [hterm]
      have hpd_g : partialDerivReal k g = fun z ↦
          ∑ m : Fin 3, partialDerivReal k (partialDerivReal m (partialDerivReal m ψ)) z := by
        funext z
        have hsum_fd :
            HasFDerivAt (fun w ↦ ∑ m : Fin 3, partialDerivReal m (partialDerivReal m ψ) w)
            (∑ m : Fin 3, fderiv ℝ (partialDerivReal m (partialDerivReal m ψ)) z) z :=
          HasFDerivAt.fun_sum fun m _ ↦
            ((contDiff_partialDerivReal m (contDiff_partialDerivReal m hψ.2.1)).differentiable
              (by simp) z).hasFDerivAt
        rw [partialDerivReal_apply, hsum_fd.fderiv, sum_apply]
        rfl
      rw [hpd_g, heatConv_apply]
      simp_rw [smul_eq_mul, Finset.mul_sum]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [heatConv_apply]; simp [smul_eq_mul]
      · intro m _
        have hscsm := ((hψ.partialDerivReal m).partialDerivReal m).partialDerivReal k
        exact (((contDiff_heatKernel3 t).continuous.comp (continuous_const.sub continuous_id)).mul
          hscsm.2.1.continuous).integrable_of_hasCompactSupport hscsm.1.mul_left
    rw [hsum_eq, heatConv_partialDerivReal_eq_gradHeatKernel3 ht0 hg_scs.2.1 hg_scs.1 k y]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hneg : gradHeatKernel3 t (y - x) = -gradHeatKernel3 t (x - y) := by
      rw [← neg_sub x y, gradHeatKernel3_neg]
    simp [H, hneg]
  have htend_inf : Tendsto h₀ atTop (𝓝 0) := by
    have hψk_int : Integrable (partialDerivReal k ψ) :=
      hψk.2.1.continuous.integrable_of_hasCompactSupport hψk.1
    let Ck : ℝ := ∫ x : Euclid3, |partialDerivReal k ψ x|
    have hbound_top : Tendsto (fun t : ℝ ↦
        ((4 * Real.pi * t) * Real.sqrt (4 * Real.pi * t))⁻¹ * Ck) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ (4 * Real.pi * t) * Real.sqrt (4 * Real.pi * t))
          atTop atTop := by
        have ha : Tendsto (fun t : ℝ ↦ 4 * Real.pi * t) atTop atTop :=
          Tendsto.const_mul_atTop (by positivity) tendsto_id
        have hb : Tendsto (fun t : ℝ ↦ Real.sqrt (4 * Real.pi * t)) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp ha
        exact ha.atTop_mul_atTop₀ hb
      simpa using (tendsto_inv_atTop_zero.comp h1).mul_const Ck
    refine squeeze_zero_norm' ?_ hbound_top
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
    have ht0 : 0 < t := ht
    simp only [h₀, not_le.mpr ht0, ↓reduceIte, Real.norm_eq_abs]
    exact norm_heatConv_le_inv_rpow ht0 hψk_int y
  have hftc :=
    integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv hH_int.integral_prod_left htend_inf
  simpa [h₀] using hftc

end BiotSavartKernel

end TauCeti.PDE
