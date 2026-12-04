/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.BochnerPlancherel

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# One-Dimensional Angular-Frequency Fourier Transform

This module develops the one-dimensional angular-frequency forward and inverse Fourier integrals
`MeasureTheory.fourierIntegral1D` and `MeasureTheory.fourierInvIntegral1D`, their exact algebraic
relationship to `MeasureTheory.bochnerFourier` and `MeasureTheory.bochnerFourierInv` on `ℝ`, the
`2π`-scaled Plancherel isomorphism `MeasureTheory.fourierPlancherel1D` on `L²(ℝ; ℂ)` with `L¹ ∩ L²`
agreement, basic reflection, translation, one-sided Laplace–Fourier, and zero-mean primitive
derivative identities, and an explicit Gaussian witness.

## Main declarations

* `MeasureTheory.fourierIntegral1D`, `MeasureTheory.fourierIntegral1D_def`,
  `MeasureTheory.fourierInvIntegral1D`, `MeasureTheory.fourierInvIntegral1D_def`,
  `MeasureTheory.fourierPlancherel1D`: one-dimensional angular-frequency forward and inverse
  Fourier transforms and the `√(2π)`-scaled `L²(ℝ; ℂ)` Plancherel isomorphism.
* `MeasureTheory.fourierIntegral1D_eq_sqrt_two_pi_mul_bochnerFourier`,
  `MeasureTheory.fourierInvIntegral1D_eq_inv_sqrt_two_pi_mul_bochnerFourierInv`,
  `MeasureTheory.integral_norm_sq_fourierPlancherel1D`,
  `MeasureTheory.Integrable.coeFn_fourierPlancherel1D_toLp`,
  `MeasureTheory.Integrable.coeFn_fourierPlancherel1D_symm_toLp`: exact scaling bridges to
  `BochnerPlancherel`, the `2π`-scaled `L²` Plancherel identity, and `L¹ ∩ L²` agreement.
* `MeasureTheory.norm_fourierIntegral1D_le`, `MeasureTheory.fourierIntegral1D_neg_arg`,
  `MeasureTheory.fourierIntegral1D_sub_const`,
  `MeasureTheory.intervalIntegral_exp_sq_eq_fourierIntegral1D_neg_sq`,
  `MeasureTheory.fourierIntegral1D_eq_I_mul_fourierIntegral1D_primitive`: pointwise bound,
  reflection, translation, one-sided Laplace–Fourier, and Fubini primitive identities.
* `MeasureTheory.fourierIntegral1D_gaussian`,
  `MeasureTheory.exists_nonzero_fourierPlancherel1D_witness`: Gaussian witness on `ℝ`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Real Topology

namespace MeasureTheory

/-! ### 1. Pointwise angular-frequency Fourier transforms and Bochner bridges -/

section Pointwise

/-- The one-dimensional angular-frequency Fourier integral
`\hat{f}(k) = \int_{-\infty}^\infty e^{-i k x} f(x) \, dx`. -/
def fourierIntegral1D (f : ℝ → ℂ) (k : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-(k * x : ℝ) * Complex.I) * f x

/-- Definitional unfolding of `MeasureTheory.fourierIntegral1D`. -/
theorem fourierIntegral1D_def (f : ℝ → ℂ) (k : ℝ) :
    fourierIntegral1D f k = ∫ x : ℝ, Complex.exp (-(k * x : ℝ) * Complex.I) * f x :=
  rfl

/-- The one-dimensional angular-frequency inverse Fourier integral
`\check{g}(x) = (2\pi)^{-1} \int_{-\infty}^\infty e^{i k x} g(k) \, dk`. -/
def fourierInvIntegral1D (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((2 * Real.pi)⁻¹ : ℝ) • ∫ k : ℝ, Complex.exp ((k * x : ℝ) * Complex.I) * g k

/-- Definitional unfolding of `MeasureTheory.fourierInvIntegral1D`. -/
theorem fourierInvIntegral1D_def (g : ℝ → ℂ) (x : ℝ) :
    fourierInvIntegral1D g x =
      ((2 * Real.pi)⁻¹ : ℝ) • ∫ k : ℝ, Complex.exp ((k * x : ℝ) * Complex.I) * g k :=
  rfl

/-- Exact relation between `fourierIntegral1D` and `MeasureTheory.bochnerFourier` on `ℝ`. -/
theorem fourierIntegral1D_eq_sqrt_two_pi_mul_bochnerFourier (f : ℝ → ℂ) (k : ℝ) :
    fourierIntegral1D f k = (Real.sqrt (2 * Real.pi) : ℂ) * bochnerFourier f k := by
  rw [fourierIntegral1D_def, bochnerFourier_def, Module.finrank_self, Nat.cast_one]
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hpow : ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) = (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [neg_div, Real.rpow_neg hpi.le, Real.sqrt_eq_rpow]
  rw [hpow, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hpi)), one_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]

/-- Exact relation between `fourierInvIntegral1D` and `MeasureTheory.bochnerFourierInv` on `ℝ`. -/
theorem fourierInvIntegral1D_eq_inv_sqrt_two_pi_mul_bochnerFourierInv (g : ℝ → ℂ) (x : ℝ) :
    fourierInvIntegral1D g x = (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * bochnerFourierInv g x := by
  rw [fourierInvIntegral1D_def, bochnerFourierInv_def, Module.finrank_self, Nat.cast_one]
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hpow : ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) = (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [neg_div, Real.rpow_neg hpi.le, Real.sqrt_eq_rpow]
  rw [hpow, Complex.real_smul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_inv,
    ← mul_assoc]
  congr 1
  · norm_cast
    rw [← mul_inv, Real.mul_self_sqrt hpi.le]
  · refine integral_congr_ae (.of_forall fun k ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm k x]

/-- Pointwise bound `‖fourierIntegral1D f k‖ ≤ ∫ x, ‖f x‖`. -/
theorem norm_fourierIntegral1D_le (f : ℝ → ℂ) (k : ℝ) :
    ‖fourierIntegral1D f k‖ ≤ ∫ x : ℝ, ‖f x‖ := by
  calc ‖fourierIntegral1D f k‖
      ≤ ∫ x : ℝ, ‖Complex.exp (-(k * x : ℝ) * Complex.I) * f x‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x : ℝ, ‖f x‖ := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        have hexp : ‖Complex.exp (-(k * x : ℝ) * Complex.I)‖ = 1 := by
          rw [show -(k * x : ℝ) * Complex.I = (((-(k * x) : ℝ) : ℂ) * Complex.I) by
            push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [norm_mul, hexp, one_mul]

/-- Reflection identity `fourierIntegral1D (fun t ↦ f (-t)) k = fourierIntegral1D f (-k)`. -/
theorem fourierIntegral1D_neg_arg (f : ℝ → ℂ) (k : ℝ) :
    fourierIntegral1D (fun t ↦ f (-t)) k = fourierIntegral1D f (-k) := by
  rw [fourierIntegral1D_def, fourierIntegral1D_def, ← integral_neg_eq_self _ volume]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [neg_neg, ofReal_neg, neg_mul, mul_neg]

/-- Translation identity
`fourierIntegral1D (fun t ↦ f (t - t₀)) k = e^{-i k t₀} fourierIntegral1D f k`. -/
theorem fourierIntegral1D_sub_const (f : ℝ → ℂ) (t₀ k : ℝ) :
    fourierIntegral1D (fun t ↦ f (t - t₀)) k =
      Complex.exp (-(k * t₀ : ℝ) * Complex.I) * fourierIntegral1D f k := by
  rw [fourierIntegral1D_def, fourierIntegral1D_def, ← integral_const_mul]
  conv_lhs =>
    rw [← integral_sub_right_eq_self (fun x : ℝ ↦ Complex.exp (-(k * x : ℝ) * Complex.I) *
      f (x - t₀)) (-t₀)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [sub_neg_eq_add, add_sub_cancel_right]
  have hexp : Complex.exp (-(k * (x + t₀) : ℝ) * Complex.I) =
      Complex.exp (-(k * t₀ : ℝ) * Complex.I) * Complex.exp (-(k * x : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp, mul_assoc]

/-- For `h` supported on `[0, T']`, the one-sided Laplace–Fourier transform
`∫ s in 0..T', e^{i k^2 s} h(s) ds` equals `fourierIntegral1D h (-k^2)`. -/
theorem intervalIntegral_exp_sq_eq_fourierIntegral1D_neg_sq {T' : ℝ} (hT' : 0 ≤ T')
    {h : ℝ → ℂ} (hsupp : ∀ s, s ∉ Icc (0 : ℝ) T' → h s = 0) (k : ℝ) :
    (∫ s in (0 : ℝ)..T', Complex.exp (((k ^ 2 * s : ℝ) : ℂ) * Complex.I) * h s) =
      fourierIntegral1D h (-k ^ 2) := by
  rw [intervalIntegral.integral_of_le hT', ← integral_indicator measurableSet_Ioc,
    fourierIntegral1D_def]
  refine integral_congr_ae ?_
  have hne0 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 0 :=
    ae_iff.2 (by simp)
  filter_upwards [hne0] with s hs0
  by_cases hs : s ∈ Ioc (0 : ℝ) T'
  · rw [indicator_of_mem hs]
    congr 2
    push_cast
    ring
  · have hnot_icc : s ∉ Icc (0 : ℝ) T' := by
      intro hmem
      exact hs ⟨lt_of_le_of_ne hmem.1 (Ne.symm hs0), hmem.2⟩
    simp [indicator_of_notMem hs, hsupp s hnot_icc]

/-- Fubini integration-by-parts identity for the primitive `H(t) = ∫ s in 0..t, h_e(s)`:
when `h_e` is integrable on `ℝ`, supported in `[0, R]` (`0 ≤ R`), and has zero mean
`∫ s in 0..R, h_e s = 0`, we have `fourierIntegral1D h_e τ = (I * τ) * fourierIntegral1D H τ`. -/
theorem fourierIntegral1D_eq_I_mul_fourierIntegral1D_primitive {R : ℝ} (hR : 0 ≤ R)
    {h_e : ℝ → ℂ} (hint : Integrable h_e volume)
    (hsupp : ∀ s, s ∉ Icc (0 : ℝ) R → h_e s = 0)
    (hmean : (∫ s in (0 : ℝ)..R, h_e s) = 0) (τ : ℝ) :
    fourierIntegral1D h_e τ =
      (Complex.I * (τ : ℂ)) *
        fourierIntegral1D (fun t ↦ (Icc (0 : ℝ) R).indicator
          (fun u ↦ ∫ s in (0 : ℝ)..u, h_e s) t) τ := by
  let H : ℝ → ℂ := fun t ↦ (Icc (0 : ℝ) R).indicator (fun u ↦ ∫ s in (0 : ℝ)..u, h_e s) t
  have hne0 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 0 := ae_iff.2 (by simp)
  have h_eq_Ioc : fourierIntegral1D h_e τ =
      ∫ s in Ioc (0 : ℝ) R, Complex.exp (-(τ * s : ℝ) * Complex.I) * h_e s := by
    rw [fourierIntegral1D_def, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [hne0] with s hs0
    by_cases hs : s ∈ Ioc (0 : ℝ) R
    · rw [indicator_of_mem hs]
    · have hnot : s ∉ Icc (0 : ℝ) R := fun hm ↦
        hs ⟨lt_of_le_of_ne hm.1 (Ne.symm hs0), hm.2⟩
      simp [indicator_of_notMem hs, hsupp s hnot]
  have hH_eq_Ioc : fourierIntegral1D H τ =
      ∫ t in Ioc (0 : ℝ) R, Complex.exp (-(τ * t : ℝ) * Complex.I) *
        (∫ s in Ioc (0 : ℝ) t, h_e s) := by
    rw [fourierIntegral1D_def, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [hne0] with t ht0
    by_cases ht : t ∈ Ioc (0 : ℝ) R
    · rw [indicator_of_mem ht]
      simp only [H, indicator_of_mem (Ioc_subset_Icc_self ht),
        intervalIntegral.integral_of_le (mem_Ioc.1 ht).1.le]
    · have hnot : t ∉ Icc (0 : ℝ) R := fun hm ↦
        ht ⟨lt_of_le_of_ne hm.1 (Ne.symm ht0), hm.2⟩
      simp [H, indicator_of_notMem ht, indicator_of_notMem hnot]
  rcases eq_or_ne τ 0 with rfl | hτ
  · have h_zero : fourierIntegral1D h_e 0 = ∫ s in (0 : ℝ)..R, h_e s := by
      rw [h_eq_Ioc, ← intervalIntegral.integral_of_le hR]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp
    simp [h_zero, hmean]
  · rw [h_eq_Ioc, hH_eq_Ioc]
    let μI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) R)
    let S : Set (ℝ × ℝ) := { p : ℝ × ℝ | p.2 ≤ p.1 }
    have hS : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
    have h_fub : Integrable (fun p : ℝ × ℝ ↦
        S.indicator (fun q : ℝ × ℝ ↦
          Complex.exp (-(τ * q.1 : ℝ) * Complex.I) * h_e q.2) p) (μI.prod μI) := by
      refine Integrable.indicator ?_ hS
      have h1 : Integrable (fun t : ℝ ↦ Complex.exp (-(τ * t : ℝ) * Complex.I)) μI := by
        have hconst : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μI :=
          integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) eNorm_ne_top
        refine hconst.mono' (by fun_prop) (ae_of_all _ fun t ↦ ?_)
        rw [show -(τ * t : ℝ) * Complex.I = (((-(τ * t) : ℝ) : ℂ) * Complex.I) by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      exact h1.mul_prod hint.restrict
    have h_lhs : (∫ t in Ioc (0 : ℝ) R, Complex.exp (-(τ * t : ℝ) * Complex.I) *
        (∫ s in Ioc (0 : ℝ) t, h_e s)) =
        ∫ p : ℝ × ℝ, S.indicator (fun q : ℝ × ℝ ↦
          Complex.exp (-(τ * q.1 : ℝ) * Complex.I) * h_e q.2) p ∂(μI.prod μI) := by
      rw [integral_prod _ h_fub]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have hslice : (fun s : ℝ ↦ S.indicator (fun q : ℝ × ℝ ↦
          Complex.exp (-(τ * q.1 : ℝ) * Complex.I) * h_e q.2) (t, s)) =
          (Iic t).indicator (fun s ↦ Complex.exp (-(τ * t : ℝ) * Complex.I) * h_e s) := by
        ext s; by_cases hst : s ≤ t <;> simp [S, hst]
      rw [hslice, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
      have hinter : Iic t ∩ Ioc (0 : ℝ) R = Ioc (0 : ℝ) t := by
        ext s; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans (mem_Ioc.1 ht).2⟩⟩
      rw [hinter, integral_const_mul]
    have h_rhs : (∫ p : ℝ × ℝ, S.indicator (fun q : ℝ × ℝ ↦
        Complex.exp (-(τ * q.1 : ℝ) * Complex.I) * h_e q.2) p ∂(μI.prod μI)) =
        ∫ s in Ioc (0 : ℝ) R, h_e s *
          (∫ t in Ioc s R, Complex.exp (-(τ * t : ℝ) * Complex.I)) := by
      rw [integral_prod_symm _ h_fub]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hslice : (fun t : ℝ ↦ S.indicator (fun q : ℝ × ℝ ↦
          Complex.exp (-(τ * q.1 : ℝ) * Complex.I) * h_e q.2) (t, s)) =
          (Ici s).indicator (fun t ↦ h_e s * Complex.exp (-(τ * t : ℝ) * Complex.I)) := by
        ext t; by_cases hst : s ≤ t <;> simp [S, hst, mul_comm]
      rw [hslice, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
      have hinter : Ici s ∩ Ioc (0 : ℝ) R = Icc s R := by
        ext t; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, (mem_Ioc.1 hs).1.trans_le h1, h2⟩⟩
      rw [hinter, integral_Icc_eq_integral_Ioc, integral_const_mul]
    have hinner (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) R) : (Complex.I * (τ : ℂ)) *
        (∫ t in Ioc s R, Complex.exp (-(τ * t : ℝ) * Complex.I)) =
        Complex.exp (-(τ * s : ℝ) * Complex.I) - Complex.exp (-(τ * R : ℝ) * Complex.I) := by
      rw [← intervalIntegral.integral_of_le (mem_Ioc.1 hs).2]
      have hderiv : ∀ t ∈ uIcc s R,
          HasDerivAt (fun x : ℝ ↦ Complex.exp (-(τ * x : ℝ) * Complex.I))
            (-(Complex.I * (τ : ℂ)) * Complex.exp (-(τ * t : ℝ) * Complex.I)) t := by
        intro t _
        have hd : HasDerivAt (fun x : ℝ ↦ -(τ * x)) (-τ) t := by
          simpa using ((hasDerivAt_id t).const_mul τ).fun_neg
        simpa [mul_comm] using ((hd.ofReal_comp).mul_const Complex.I).cexp
      have hint_d : IntervalIntegrable
          (fun t : ℝ ↦ -(Complex.I * (τ : ℂ)) * Complex.exp (-(τ * t : ℝ) * Complex.I))
          volume s R :=
        (by fun_prop : Continuous fun t : ℝ ↦
          -(Complex.I * (τ : ℂ)) * Complex.exp (-(τ * t : ℝ) * Complex.I)).intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_d
      rw [intervalIntegral.integral_const_mul] at hftc
      linear_combination -hftc
    rw [h_lhs, h_rhs, ← integral_const_mul]
    have hstep : (∫ s in Ioc (0 : ℝ) R, (Complex.I * (τ : ℂ)) * (h_e s *
        ∫ t in Ioc s R, Complex.exp (-(τ * t : ℝ) * Complex.I))) =
        ∫ s in Ioc (0 : ℝ) R, (Complex.exp (-(τ * s : ℝ) * Complex.I) * h_e s -
          Complex.exp (-(τ * R : ℝ) * Complex.I) * h_e s) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [← mul_left_comm, hinner s hs]
      ring
    have hmeas1 : AEStronglyMeasurable
        (fun s : ℝ ↦ Complex.exp (-(τ * s : ℝ) * Complex.I) * h_e s)
        (volume.restrict (Ioc 0 R)) :=
      ((by fun_prop : Continuous fun s : ℝ ↦
        Complex.exp (-(τ * s : ℝ) * Complex.I)).aestronglyMeasurable.mul
        hint.aestronglyMeasurable.restrict)
    have hint1 : IntegrableOn (fun s : ℝ ↦ Complex.exp (-(τ * s : ℝ) * Complex.I) * h_e s)
        (Ioc (0 : ℝ) R) volume := by
      refine hint.norm.integrableOn.mono' hmeas1 (ae_of_all _ fun s ↦ ?_)
      rw [show -(τ * s : ℝ) * Complex.I = (((-(τ * s) : ℝ) : ℂ) * Complex.I) by
        push_cast; ring, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hint2 : IntegrableOn (fun s : ℝ ↦ Complex.exp (-(τ * R : ℝ) * Complex.I) * h_e s)
        (Ioc (0 : ℝ) R) volume :=
      hint.integrableOn.const_mul _
    have h_int_zero : (∫ s in Ioc (0 : ℝ) R, h_e s) = 0 := by
      rw [← intervalIntegral.integral_of_le hR]
      exact hmean
    rw [hstep, integral_sub hint1 hint2, integral_const_mul, h_int_zero, mul_zero, sub_zero]

end Pointwise

/-! ### 2. `L²(ℝ; ℂ)` Plancherel isomorphism and `L¹ ∩ L²` agreement -/

section Plancherel

/-- The `√(2π)`-scaled angular-frequency Plancherel isomorphism on `L²(ℝ; ℂ)`:
`fourierPlancherel1D f = √(2π) • Lp.bochnerPlancherelEquiv ℝ ℂ f`. -/
def fourierPlancherel1D :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun f := (Real.sqrt (2 * Real.pi) : ℂ) • Lp.bochnerPlancherelEquiv ℝ ℂ f
  map_add' f g := by simp
  map_smul' c f := by simp [smul_comm c]
  invFun g :=
    (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ • (Lp.bochnerPlancherelEquiv ℝ ℂ).symm g
  left_inv f := by
    dsimp only
    have hne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.two_pi_pos)
    rw [LinearIsometryEquiv.map_smul, smul_smul, inv_mul_cancel₀ hne, one_smul,
      LinearIsometryEquiv.symm_apply_apply]
  right_inv g := by
    dsimp only
    have hne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.two_pi_pos)
    rw [LinearIsometryEquiv.map_smul, smul_smul, mul_inv_cancel₀ hne, one_smul,
      LinearIsometryEquiv.apply_symm_apply]

@[simp]
theorem fourierPlancherel1D_apply (f : Lp ℂ 2 (volume : Measure ℝ)) :
    fourierPlancherel1D f = (Real.sqrt (2 * Real.pi) : ℂ) • Lp.bochnerPlancherelEquiv ℝ ℂ f :=
  rfl

@[simp]
theorem fourierPlancherel1D_symm_apply (g : Lp ℂ 2 (volume : Measure ℝ)) :
    fourierPlancherel1D.symm g =
      (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ • (Lp.bochnerPlancherelEquiv ℝ ℂ).symm g :=
  rfl

/-- Exact `2π`-scaled Plancherel identity on `L²(ℝ; ℂ)`:
`∫ k, ‖fourierPlancherel1D f k‖ ^ 2 = 2 * Real.pi * ∫ x, ‖f x‖ ^ 2`. -/
theorem integral_norm_sq_fourierPlancherel1D (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ k : ℝ, ‖fourierPlancherel1D f k‖ ^ 2 = 2 * Real.pi * ∫ x : ℝ, ‖f x‖ ^ 2 := by
  have hpi : 0 ≤ 2 * Real.pi := Real.two_pi_pos.le
  have hcoe : (fourierPlancherel1D f : ℝ → ℂ) =ᵐ[volume]
      fun k ↦ (Real.sqrt (2 * Real.pi) : ℂ) * (Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ) k := by
    filter_upwards [Lp.coeFn_smul (Real.sqrt (2 * Real.pi) : ℂ)
      (Lp.bochnerPlancherelEquiv ℝ ℂ f)] with k hk
    exact hk
  calc ∫ k : ℝ, ‖fourierPlancherel1D f k‖ ^ 2
      = ∫ k : ℝ, ‖(Real.sqrt (2 * Real.pi) : ℂ) *
          (Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ) k‖ ^ 2 :=
        integral_congr_ae (hcoe.mono fun k hk ↦ by dsimp only; rw [hk])
    _ = ∫ k : ℝ, 2 * Real.pi * ‖(Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ) k‖ ^ 2 := by
        refine integral_congr_ae (.of_forall fun k ↦ ?_)
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt hpi]
    _ = 2 * Real.pi * ∫ k : ℝ, ‖(Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ) k‖ ^ 2 :=
        integral_const_mul _ _
    _ = 2 * Real.pi * ‖Lp.bochnerPlancherelEquiv ℝ ℂ f‖ ^ 2 := by
        rw [Lp.integral_norm_sq_eq_norm_sq]
    _ = 2 * Real.pi * ‖f‖ ^ 2 := by
        rw [(Lp.bochnerPlancherelEquiv ℝ ℂ).norm_map]
    _ = 2 * Real.pi * ∫ x : ℝ, ‖f x‖ ^ 2 := by
        rw [Lp.integral_norm_sq_eq_norm_sq]

/-- On `L¹(ℝ; ℂ) ∩ L²(ℝ; ℂ)`, `fourierPlancherel1D` agrees a.e. with `fourierIntegral1D`. -/
theorem Integrable.coeFn_fourierPlancherel1D_toLp {f : ℝ → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    (fourierPlancherel1D (hf2.toLp f) : ℝ → ℂ) =ᵐ[volume] fourierIntegral1D f := by
  filter_upwards [Lp.coeFn_smul (Real.sqrt (2 * Real.pi) : ℂ)
      (Lp.bochnerPlancherelEquiv ℝ ℂ (hf2.toLp f)),
    hf1.coeFn_bochnerPlancherelEquiv_toLp hf2] with k hk1 hk2
  have hk1' : (fourierPlancherel1D (hf2.toLp f) : ℝ → ℂ) k =
      (Real.sqrt (2 * Real.pi) : ℂ) * (Lp.bochnerPlancherelEquiv ℝ ℂ (hf2.toLp f) : ℝ → ℂ) k := hk1
  rw [hk1', hk2, ← fourierIntegral1D_eq_sqrt_two_pi_mul_bochnerFourier]

/-- On `L¹(ℝ; ℂ) ∩ L²(ℝ; ℂ)`, `fourierPlancherel1D.symm` agrees a.e. with
`fourierInvIntegral1D`. -/
theorem Integrable.coeFn_fourierPlancherel1D_symm_toLp {g : ℝ → ℂ}
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    (fourierPlancherel1D.symm (hg2.toLp g) : ℝ → ℂ) =ᵐ[volume] fourierInvIntegral1D g := by
  filter_upwards [Lp.coeFn_smul ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹)
      ((Lp.bochnerPlancherelEquiv ℝ ℂ).symm (hg2.toLp g)),
    hg1.coeFn_bochnerPlancherelEquiv_symm_toLp hg2] with x hx1 hx2
  have hx1' : (fourierPlancherel1D.symm (hg2.toLp g) : ℝ → ℂ) x =
      (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
        ((Lp.bochnerPlancherelEquiv ℝ ℂ).symm (hg2.toLp g) : ℝ → ℂ) x := hx1
  rw [hx1', hx2, ← fourierInvIntegral1D_eq_inv_sqrt_two_pi_mul_bochnerFourierInv]

end Plancherel

/-! ### 3. Gaussian witness -/

section Witness

/-- Exact angular-frequency Fourier transform of the standard Gaussian `x ↦ exp (-x^2 / 2)`:
`fourierIntegral1D (fun x ↦ (Real.exp (-(x ^ 2) / 2) : ℂ)) k = √(2π) * exp (-k^2 / 2)`. -/
theorem fourierIntegral1D_gaussian (k : ℝ) :
    fourierIntegral1D (fun x : ℝ ↦ (Real.exp (-(x ^ 2) / 2) : ℂ)) k =
      (Real.sqrt (2 * Real.pi) : ℂ) * (Real.exp (-(k ^ 2) / 2) : ℂ) := by
  rw [fourierIntegral1D_eq_sqrt_two_pi_mul_bochnerFourier]
  have h := bochnerFourier_gaussian_real (1 : ℂ) k
  simpa using congrArg ((Real.sqrt (2 * Real.pi) : ℂ) * ·) h

/-- Non-vacuity witness: there exists a nonzero `g ∈ L²(ℝ; ℂ)` such that
`fourierPlancherel1D g = √(2π) • g`. -/
theorem exists_nonzero_fourierPlancherel1D_witness :
    ∃ g : Lp ℂ 2 (volume : Measure ℝ),
      g ≠ 0 ∧ fourierPlancherel1D g = (Real.sqrt (2 * Real.pi) : ℂ) • g := by
  obtain ⟨g, hg0, hfix⟩ := Lp.exists_nonzero_fixed_point_bochnerPlancherelEquiv_real (H := ℂ)
  refine ⟨g, hg0, ?_⟩
  change (Real.sqrt (2 * Real.pi) : ℂ) • Lp.bochnerPlancherelEquiv ℝ ℂ g =
    (Real.sqrt (2 * Real.pi) : ℂ) • g
  rw [hfix]

end Witness

end MeasureTheory
