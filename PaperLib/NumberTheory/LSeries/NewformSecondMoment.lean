/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.NumberTheory.ModularForms.LFunction.Basic
public import TauCeti.NumberTheory.ModularForms.Newforms.Newform

import PaperLib.NumberTheory.LSeries.NewformApproxEq

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Data.Nat.Log
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSquareApprox
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip

/-!
# Vertical-Strip Second-Moment Upper Bound for Holomorphic `GL(2)` Newform `L`-Functions

This module proves the classical vertical-strip second-moment upper bound for analytically
normalized $L$-functions of holomorphic $\mathrm{GL}_2$ cuspidal newforms
`f : HeckeRing.GL2.Newform N (k : ℤ)` (`1 ≤ k`), strictly under standard Lean axioms, using the
Gaussian-damped approximate functional equation and contour-shift machinery from
`PaperLib.NumberTheory.LSeries.NewformApproxEq`.

## Main results

* `PaperLib.LSeries.exists_integral_norm_newform_L_shift_half_sq_le`: critical-line second-moment
  upper bound `∫ t in (-T)..T, ‖L(1/2 + it + (k - 1)/2, f)‖ ^ 2 ≤ C * T * (1 + Real.log T)` for
  all `1 ≤ T`.
* `PaperLib.LSeries.exists_integral_norm_newform_L_shift_sq_le`: vertical-strip second-moment upper
  bound `∫ t in (-T)..T, ‖L(σ + it + (k - 1)/2, f)‖ ^ 2 ≤ C * T ^ (1 + ε)` uniformly for all
  `1 / 2 ≤ σ` and `1 ≤ T`.

## References

* H. S. A. Potter, *The mean values of certain Dirichlet series, I*,
  Proc. London Math. Soc. (2) **46** (1940), 467–482,
  DOI `10.1112/plms/s2-46.1.467`.
* A. Good, *The square mean of Dirichlet series associated with cusp forms*,
  Mathematika **29** (1982), 278–295,
  DOI `10.1112/s0025579300012377`.
* H. Iwaniec, *Topics in Classical Automorphic Forms*,
  Graduate Studies in Mathematics **17**, Amer. Math. Soc. (1997),
  DOI `10.1090/gsm/017`.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*,
  Amer. Math. Soc. Colloq. Publ. **53** (2004), §5.2 & §14,
  DOI `10.1090/coll/053`.
-/

public section

open Complex Real MeasureTheory Filter Topology Set
open UpperHalfPlane hiding I
open scoped MatrixGroups

namespace PaperLib.LSeries

private lemma norm_sum_six_sq_le (z₁ z₂ z₃ z₄ z₅ z₆ : ℂ) :
    ‖z₁ + z₂ + z₃ + z₄ - z₅ - z₆‖ ^ 2 ≤
      6 * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2 + ‖z₄‖ ^ 2 + ‖z₅‖ ^ 2 + ‖z₆‖ ^ 2) := by
  have h1 : ‖z₁ + z₂ + z₃ + z₄ - z₅ - z₆‖ ≤ ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ + ‖z₅‖ + ‖z₆‖ := by
    have := norm_sub_le (z₁ + z₂ + z₃ + z₄ - z₅) z₆; have := norm_sub_le (z₁ + z₂ + z₃ + z₄) z₅
    have := norm_add_le (z₁ + z₂ + z₃) z₄; have := norm_add_le (z₁ + z₂) z₃; have :=
      norm_add_le z₁ z₂
    linarith
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  nlinarith [sq_nonneg (‖z₁‖ - ‖z₂‖), sq_nonneg (‖z₁‖ - ‖z₃‖), sq_nonneg (‖z₁‖ - ‖z₄‖),
    sq_nonneg (‖z₁‖ - ‖z₅‖), sq_nonneg (‖z₁‖ - ‖z₆‖), sq_nonneg (‖z₂‖ - ‖z₃‖),
    sq_nonneg (‖z₂‖ - ‖z₄‖), sq_nonneg (‖z₂‖ - ‖z₅‖), sq_nonneg (‖z₂‖ - ‖z₆‖),
    sq_nonneg (‖z₃‖ - ‖z₄‖), sq_nonneg (‖z₃‖ - ‖z₅‖), sq_nonneg (‖z₃‖ - ‖z₆‖),
    sq_nonneg (‖z₄‖ - ‖z₅‖), sq_nonneg (‖z₄‖ - ‖z₆‖), sq_nonneg (‖z₅‖ - ‖z₆‖)]

private lemma setIntegral_Ioc_le_symm {u v T₂ : ℝ} (hT₂ : 0 ≤ T₂)
    (hsub : Set.Ioc u v ⊆ Set.Icc (-T₂) T₂) {g : ℝ → ℝ} (hgc : Continuous g) (hgnn : ∀ t, 0 ≤ g t) :
    ∫ t in Set.Ioc u v, g t ≤ ∫ t in (-T₂)..T₂, g t := by
  rw [intervalIntegral.integral_of_le (by linarith),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc (x := -T₂) (y := T₂)]
  exact setIntegral_mono_set hgc.continuousOn.integrableOn_Icc (Eventually.of_forall hgnn)
    (Eventually.of_forall fun _ ht ↦ hsub ht)

private lemma l2_kern_le {u v T₁ A B m C_G : ℝ} (hT₁ : 0 ≤ T₁) (hA : 0 ≤ A)
    (hsub : Set.Ioc u v ⊆ Set.Icc (-(2 * T₁)) (2 * T₁)) {K G : ℝ → ℝ → ℂ}
    (hKc : Continuous (Function.uncurry K)) (hGc : Continuous (Function.uncurry G))
    (hK : ∀ t ∈ Set.Ioc u v, ∀ y : ℝ, ‖K t y‖ ≤ A * (1 + |y|) ^ m * Real.exp (-(y ^ 2)))
    (hG : ∀ t ∈ Set.Ioc u v, ∀ y : ℝ, ‖G t y‖ ≤ C_G)
    (hL2 : ∀ y : ℝ, ∫ t in (-(2 * T₁))..(2 * T₁), ‖G t y‖ ^ 2 ≤ B) :
    IntegrableOn (fun t : ℝ ↦ ‖∫ y : ℝ, K t y * G t y‖ ^ 2) (Set.Ioc u v) ∧
    ∫ t in Set.Ioc u v, ‖∫ y : ℝ, K t y * G t y‖ ^ 2 ≤
      Real.sqrt π * A ^ 2 * (∫ y : ℝ, (1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2))) * B :=
  RiemannZeta.integral_norm_integral_sq_le hA hKc.aestronglyMeasurable hGc.aestronglyMeasurable
    (fun t _ ↦ (hKc.comp ((continuous_const (y := t)).prodMk continuous_id)).aestronglyMeasurable)
    (fun t _ ↦ (hGc.comp ((continuous_const (y := t)).prodMk continuous_id)).aestronglyMeasurable)
    hK hG fun y ↦ (setIntegral_Ioc_le_symm (by linarith) hsub
      ((hGc.comp (continuous_id.prodMk continuous_const)).norm.pow 2) fun _ ↦ sq_nonneg _).trans
      (hL2 y)

private lemma dyadic_half_B5_le {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) {C_rs' C_fe T₁ u v : ℝ} {M : ℕ}
    (hC_rs' : 0 < C_rs') (hC_fe : 0 < C_fe)
    (hsum1' : ∀ M : ℕ, 1 ≤ M → ∑ n ∈ Finset.Icc 1 M, ‖normCoeff f.conj n‖ ≤ C_rs' * (M : ℝ))
    (hsum_sq' : ∑ n ∈ Finset.Icc 1 M, ‖normCoeff f.conj n‖ ^ 2 / Real.sqrt n ≤
      C_rs' * Real.sqrt M)
    (hfe_bd : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖feFactor f z‖ ≤ C_fe * (1 + |z.im|) ^ (1 - 2 * z.re))
    (hT₁ : 2 ≤ T₁) (hM1 : 1 ≤ M) (hM_le : (M : ℝ) ≤ 3 * T₁)
    (hshell : ∀ t ∈ Set.Ioc u v, T₁ ≤ |t| ∧ |t| ≤ 2 * T₁) :
    let K5 : ℝ → ℝ → ℂ := fun t y ↦ gaussKer M (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
      feFactor f ((1 / 2 : ℂ) + (t : ℂ) * I + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)
    let G5 : ℝ → ℝ → ℂ := fun t y ↦
      headL f.conj M (1 - ((1 / 2 : ℂ) + (t : ℂ) * I) - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
    IntegrableOn (fun t ↦ ‖∫ y : ℝ, K5 t y * G5 t y‖ ^ 2) (Set.Ioc u v) ∧
    ∫ t in Set.Ioc u v, ‖∫ y : ℝ, K5 t y * G5 t y‖ ^ 2 ≤
      Real.sqrt π * (64 * Real.exp 1 ^ 2 * C_fe ^ 2) *
        (∫ y : ℝ, (1 + |y|) ^ (2 : ℝ) * Real.exp (-(y ^ 2))) * (150 * C_rs') *
        T₁ * (1 + Real.log T₁) := by
  intro K5 G5
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hKc : Continuous (Function.uncurry K5) := (cont_gaussKer_snd hM1 (by norm_num)).mul (by
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      cont_feFactor_shift hk f (σ := 1 / 2) (x := 1 / 4) (by norm_num))
  have hp := l2_kern_le (K := K5) (G := G5) (by linarith) (by positivity)
    (fun t ht ↦ abs_le.mp (hshell t ht).2) hKc
    ((differentiable_headL f.conj M).continuous.comp (by fun_prop))
    (A := 8 * Real.exp 1 * C_fe * (M : ℝ) ^ (1 / 4 : ℝ) * T₁ ^ (-(1 / 2 : ℝ)))
    (B := 50 * C_rs' * T₁ * Real.sqrt M) (m := 1) (C_G := C_rs' * (M : ℝ))
    (fun t ht y ↦ by
      dsimp only [K5]; rw [norm_mul, Real.rpow_one]
      have hgK := norm_gaussKer_le hM1 (x := 1 / 4) (by norm_num) (by norm_num) y
      rw [show |(1 / 4 : ℝ)|⁻¹ = 4 by norm_num] at hgK
      have hfe1 := hfe_bd ((1 / 2 : ℂ) + (t : ℂ) * I + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)
        (by simp; norm_num) (by simp; norm_num)
      rw [show 1 - 2 * ((1 / 2 : ℂ) + (t : ℂ) * I + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I).re =
          -(1 / 2 : ℝ) by simp; norm_num,
        show |((1 / 2 : ℂ) + (t : ℂ) * I + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I).im| = |t + y| by simp]
        at hfe1
      have hpow_ty : (1 + |t + y|) ^ (-(1 / 2 : ℝ)) ≤ 2 * T₁ ^ (-(1 / 2 : ℝ)) * (1 + |y|) := by
        by_cases hy : |y| ≤ T₁ / 2
        · have hge : T₁ / 2 ≤ 1 + |t + y| := by
            have := abs_sub_abs_le_abs_sub t (-y); rw [sub_neg_eq_add, abs_neg] at this
            linarith [(hshell t ht).1]
          have h1 := Real.rpow_le_rpow_of_nonpos (by linarith) hge
            (by norm_num : -(1 / 2 : ℝ) ≤ 0)
          rw [Real.div_rpow (by linarith) zero_le_two, Real.rpow_neg zero_le_two,
            div_inv_eq_mul] at h1
          have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 :=
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq
              (Real.rpow_one 2)
          have h3 : (1 + |t + y|) ^ (-(1 / 2 : ℝ)) ≤ 2 * T₁ ^ (-(1 / 2 : ℝ)) :=
            h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
          nlinarith [abs_nonneg y, Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ T₁) (-(1 / 2 : ℝ))]
        · push Not at hy
          have h1 : (1 + |t + y|) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg (t + y)]) (by norm_num)
          have hT_half : T₁ ^ (1 / 2 : ℝ) ≤ 2 * (1 + |y|) :=
            ((Real.rpow_le_rpow_of_exponent_le (by linarith)
              (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one T₁)).trans (by linarith)
          have h3 := mul_le_mul_of_nonneg_left hT_half
            (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ T₁) (-(1 / 2 : ℝ)))
          rw [← Real.rpow_add (by linarith), neg_add_cancel, Real.rpow_zero] at h3
          exact h1.trans (by linarith)
      exact (mul_le_mul hgK (hfe1.trans (mul_le_mul_of_nonneg_left hpow_ty hC_fe.le))
        (norm_nonneg _) (by positivity)).trans_eq (by ring))
    (fun _ _ _ ↦ norm_headL_le_of_re_nonneg f.conj hsum1' hM1 (by simp; norm_num))
    (fun y ↦ by
      have h2 := integral_norm_headL_shift_sq_le f.conj M (1 / 4) (-1) y (2 * T₁)
        (by norm_num) (by linarith)
      simp_rw [← show ∀ t : ℝ, G5 t y =
          headL f.conj M (((1 / 4 : ℝ) : ℂ) + (((-1 : ℝ) * (t + y) : ℝ) : ℂ) * I) from
        fun t ↦ by dsimp only [G5]; congr 1; push_cast; ring,
        show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h2
      exact h2.trans ((mul_le_mul
        (mul_le_mul_of_nonneg_left (by linarith : 2 * T₁ + (M : ℝ) ≤ 5 * T₁) (by norm_num))
        hsum_sq' (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).trans_eq (by ring)))
  refine ⟨hp.1, hp.2.trans ?_⟩
  rw [show (2 : ℝ) * 1 = 2 by norm_num]
  have hMsq : ((M : ℝ) ^ (1 / 4 : ℝ)) ^ 2 * Real.sqrt M = (M : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul hM_pos.le,
      ← Real.rpow_add hM_pos]; norm_num
  have hTsq : (T₁ ^ (-(1 / 2 : ℝ))) ^ 2 * T₁ = 1 := by
    rw [← Real.rpow_natCast (T₁ ^ _), ← Real.rpow_mul (by linarith),
      ← Real.rpow_add_one (by linarith)]; norm_num
  have hstep : Real.sqrt π * (8 * Real.exp 1 * C_fe * (M : ℝ) ^ (1 / 4 : ℝ) *
        T₁ ^ (-(1 / 2 : ℝ))) ^ 2 * (∫ y : ℝ, (1 + |y|) ^ (2 : ℝ) * Real.exp (-(y ^ 2))) *
        (50 * C_rs' * T₁ * Real.sqrt M) ≤
      Real.sqrt π * (64 * Real.exp 1 ^ 2 * C_fe ^ 2) *
        (∫ y : ℝ, (1 + |y|) ^ (2 : ℝ) * Real.exp (-(y ^ 2))) * (150 * C_rs') * T₁ := by
    rw [show Real.sqrt π * (8 * Real.exp 1 * C_fe * (M : ℝ) ^ (1 / 4 : ℝ) *
          T₁ ^ (-(1 / 2 : ℝ))) ^ 2 *
        (∫ y : ℝ, (1 + |y|) ^ (2 : ℝ) * Real.exp (-(y ^ 2))) * (50 * C_rs' * T₁ * Real.sqrt M) =
      Real.sqrt π * (64 * Real.exp 1 ^ 2 * C_fe ^ 2) *
        (∫ y : ℝ, (1 + |y|) ^ (2 : ℝ) * Real.exp (-(y ^ 2))) * (50 * C_rs') *
        (((M : ℝ) ^ (1 / 4 : ℝ)) ^ 2 * Real.sqrt M) * ((T₁ ^ (-(1 / 2 : ℝ))) ^ 2 * T₁) by ring,
      hMsq, hTsq, mul_one]
    exact (mul_le_mul_of_nonneg_left hM_le (by positivity)).trans_eq (by ring)
  exact hstep.trans (le_mul_of_one_le_right (by positivity)
    (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ T₁)]))

private lemma dyadic_half_B6_le {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) {C_tl' C_fe T₁ u v : ℝ} {M : ℕ}
    (hC_tl' : 0 < C_tl') (hC_fe : 0 < C_fe)
    (htl' : ∀ (M : ℕ) (ε v T : ℝ), 1 ≤ M → |ε| = 1 → 1 ≤ T → T ≤ M →
      ∫ t in (-T)..T, ‖tailL f.conj M ((3 / 2 : ℂ) + ((ε * (t + v) : ℝ) : ℂ) * I)‖ ^ 2 ≤
        C_tl' / (M : ℝ))
    (hfe_bd : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖feFactor f z‖ ≤ C_fe * (1 + |z.im|) ^ (1 - 2 * z.re))
    (hT₁ : 2 ≤ T₁) (hM1 : 1 ≤ M) (h2T1_le_M : 2 * T₁ ≤ (M : ℝ))
    (hshell : ∀ t ∈ Set.Ioc u v, T₁ ≤ |t| ∧ |t| ≤ 2 * T₁) :
    let K6 : ℝ → ℝ → ℂ := fun t y ↦ gaussKer M (((-1 : ℝ) : ℂ) + (y : ℂ) * I) *
      feFactor f ((1 / 2 : ℂ) + (t : ℂ) * I + ((-1 : ℝ) : ℂ) + (y : ℂ) * I)
    let G6 : ℝ → ℝ → ℂ := fun t y ↦
      tailL f.conj M (1 - ((1 / 2 : ℂ) + (t : ℂ) * I) - (((-1 : ℝ) : ℂ) + (y : ℂ) * I))
    IntegrableOn (fun t ↦ ‖∫ y : ℝ, K6 t y * G6 t y‖ ^ 2) (Set.Ioc u v) ∧
    ∫ t in Set.Ioc u v, ‖∫ y : ℝ, K6 t y * G6 t y‖ ^ 2 ≤
      Real.sqrt π * (81 * Real.exp 1 ^ 2 * C_fe ^ 2) *
        (∫ y : ℝ, (1 + |y|) ^ (4 : ℝ) * Real.exp (-(y ^ 2))) * C_tl' * T₁ * (1 + Real.log T₁) := by
  intro K6 G6
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hKc : Continuous (Function.uncurry K6) := (cont_gaussKer_snd hM1 (by norm_num)).mul (by
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      cont_feFactor_shift hk f (σ := 1 / 2) (x := -1) (by norm_num))
  have hGc : Continuous (Function.uncurry G6) :=
    cont_tailL_shift hk f.conj M (by fun_prop) fun _ ↦ by simp; norm_num
  have hp := l2_kern_le (K := K6) (G := G6) (by linarith) (by positivity)
    (fun t ht ↦ abs_le.mp (hshell t ht).2) hKc hGc (A := 9 * Real.exp 1 * C_fe * T₁)
    (B := C_tl' / (M : ℝ)) (m := 2)
    (C_G := ∑' n : ℕ, ‖normCoeff f.conj n * (n : ℂ) ^ (-(3 / 2 : ℂ))‖)
    (fun t ht y ↦ by
      dsimp only [K6]; rw [norm_mul]
      have hgK := norm_gaussKer_le hM1 (x := -1) (by norm_num) (by norm_num) y
      rw [show |(-1 : ℝ)|⁻¹ = 1 by norm_num, Real.rpow_neg_one] at hgK
      have hMa : (M : ℝ)⁻¹ ≤ T₁⁻¹ := inv_anti₀ (by linarith) (by linarith)
      have hfe1 := hfe_bd ((1 / 2 : ℂ) + (t : ℂ) * I + ((-1 : ℝ) : ℂ) + (y : ℂ) * I)
        (by simp; norm_num) (by simp; norm_num)
      rw [show 1 - 2 * ((1 / 2 : ℂ) + (t : ℂ) * I + ((-1 : ℝ) : ℂ) + (y : ℂ) * I).re = 2 by
          simp; norm_num,
        show |((1 / 2 : ℂ) + (t : ℂ) * I + ((-1 : ℝ) : ℂ) + (y : ℂ) * I).im| = |t + y| by simp,
        Real.rpow_two] at hfe1
      have h1ty0 : 1 + |t + y| ≤ 3 * T₁ * (1 + |y|) := by
        nlinarith [abs_add_le t y, (hshell t ht).2, abs_nonneg y]
      have h1ty : (1 + |t + y|) ^ 2 ≤ 9 * T₁ ^ 2 * (1 + |y|) ^ 2 :=
        (pow_le_pow_left₀ (by positivity) h1ty0 2).trans_eq (by ring)
      have hkg : ‖gaussKer M (((-1 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
          Real.exp 1 * T₁⁻¹ * Real.exp (-(y ^ 2)) := by
        calc _ ≤ Real.exp 1 * 1 * (M : ℝ)⁻¹ * Real.exp (-(y ^ 2)) := hgK
          _ = Real.exp 1 * (M : ℝ)⁻¹ * Real.exp (-(y ^ 2)) := by ring
          _ ≤ _ := by gcongr
      exact (mul_le_mul hkg
        (hfe1.trans (mul_le_mul_of_nonneg_left h1ty hC_fe.le)) (norm_nonneg _)
        (by positivity)).trans_eq (by rw [Real.rpow_two]; field_simp [show T₁ ≠ 0 by linarith]))
    (fun _ _ _ ↦ norm_tailL_three_half_le f.conj M _ (by simp; norm_num))
    (fun y ↦ by
      have h2 := htl' M (-1) y (2 * T₁) hM1 (by norm_num) (by linarith) h2T1_le_M
      simp_rw [← show ∀ t : ℝ, G6 t y =
          tailL f.conj M ((3 / 2 : ℂ) + (((-1 : ℝ) * (t + y) : ℝ) : ℂ) * I) from
        fun t ↦ by dsimp only [G6]; congr 1; push_cast; ring] at h2
      exact h2)
  refine ⟨hp.1, hp.2.trans ?_⟩
  rw [show (2 : ℝ) * 2 = 4 by norm_num]
  have hstep : Real.sqrt π * (9 * Real.exp 1 * C_fe * T₁) ^ 2 *
        (∫ y : ℝ, (1 + |y|) ^ (4 : ℝ) * Real.exp (-(y ^ 2))) * (C_tl' / (M : ℝ)) ≤
      Real.sqrt π * (81 * Real.exp 1 ^ 2 * C_fe ^ 2) *
        (∫ y : ℝ, (1 + |y|) ^ (4 : ℝ) * Real.exp (-(y ^ 2))) * C_tl' * T₁ := by
    rw [show Real.sqrt π * (9 * Real.exp 1 * C_fe * T₁) ^ 2 *
        (∫ y : ℝ, (1 + |y|) ^ (4 : ℝ) * Real.exp (-(y ^ 2))) * (C_tl' / (M : ℝ)) =
      Real.sqrt π * (81 * Real.exp 1 ^ 2 * C_fe ^ 2) *
        (∫ y : ℝ, (1 + |y|) ^ (4 : ℝ) * Real.exp (-(y ^ 2))) * C_tl' * (T₁ ^ 2 / (M : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hM_pos).mpr (by nlinarith)) (by positivity)
  exact hstep.trans (le_mul_of_one_le_right (by positivity)
    (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ T₁)]))

private lemma integral_norm_sum_six_le {s : Set ℝ} {F g₁ g₂ g₃ g₄ g₅ g₆ : ℝ → ℂ}
    {B₁ B₂ B₃ B₄ B₅ B₆ : ℝ} (hF : IntegrableOn (fun t ↦ ‖F t‖ ^ 2) s)
    (h1 : IntegrableOn (fun t ↦ ‖g₁ t‖ ^ 2) s ∧ ∫ t in s, ‖g₁ t‖ ^ 2 ≤ B₁)
    (h2 : IntegrableOn (fun t ↦ ‖g₂ t‖ ^ 2) s ∧ ∫ t in s, ‖g₂ t‖ ^ 2 ≤ B₂)
    (h3 : IntegrableOn (fun t ↦ ‖g₃ t‖ ^ 2) s ∧ ∫ t in s, ‖g₃ t‖ ^ 2 ≤ B₃)
    (h4 : IntegrableOn (fun t ↦ ‖g₄ t‖ ^ 2) s ∧ ∫ t in s, ‖g₄ t‖ ^ 2 ≤ B₄)
    (h5 : IntegrableOn (fun t ↦ ‖g₅ t‖ ^ 2) s ∧ ∫ t in s, ‖g₅ t‖ ^ 2 ≤ B₅)
    (h6 : IntegrableOn (fun t ↦ ‖g₆ t‖ ^ 2) s ∧ ∫ t in s, ‖g₆ t‖ ^ 2 ≤ B₆)
    (heq : ∀ t, F t = g₁ t + g₂ t + g₃ t + g₄ t - g₅ t - g₆ t) :
    ∫ t in s, ‖F t‖ ^ 2 ≤ 6 * (B₁ + B₂ + B₃ + B₄ + B₅ + B₆) := by
  have hi2 : IntegrableOn (fun t ↦ ‖g₁ t‖ ^ 2 + ‖g₂ t‖ ^ 2) s := h1.1.add h2.1
  have hi3 : IntegrableOn (fun t ↦ ‖g₁ t‖ ^ 2 + ‖g₂ t‖ ^ 2 + ‖g₃ t‖ ^ 2) s := hi2.add h3.1
  have hi4 : IntegrableOn (fun t ↦ ‖g₁ t‖ ^ 2 + ‖g₂ t‖ ^ 2 + ‖g₃ t‖ ^ 2 + ‖g₄ t‖ ^ 2) s :=
    hi3.add h4.1
  have hi5 : IntegrableOn
      (fun t ↦ ‖g₁ t‖ ^ 2 + ‖g₂ t‖ ^ 2 + ‖g₃ t‖ ^ 2 + ‖g₄ t‖ ^ 2 + ‖g₅ t‖ ^ 2) s := hi4.add h5.1
  have hi6 : IntegrableOn
      (fun t ↦ ‖g₁ t‖ ^ 2 + ‖g₂ t‖ ^ 2 + ‖g₃ t‖ ^ 2 + ‖g₄ t‖ ^ 2 + ‖g₅ t‖ ^ 2 + ‖g₆ t‖ ^ 2) s :=
    hi5.add h6.1
  calc _ ≤ ∫ t in s, 6 * (‖g₁ t‖ ^ 2 + ‖g₂ t‖ ^ 2 + ‖g₃ t‖ ^ 2 + ‖g₄ t‖ ^ 2 +
          ‖g₅ t‖ ^ 2 + ‖g₆ t‖ ^ 2) :=
        integral_mono_ae hF (hi6.const_mul 6) (Eventually.of_forall fun t ↦ by
          dsimp only; rw [heq t]; exact norm_sum_six_sq_le _ _ _ _ _ _)
    _ = 6 * ((∫ t in s, ‖g₁ t‖ ^ 2) + (∫ t in s, ‖g₂ t‖ ^ 2) + (∫ t in s, ‖g₃ t‖ ^ 2) +
          (∫ t in s, ‖g₄ t‖ ^ 2) + (∫ t in s, ‖g₅ t‖ ^ 2) + (∫ t in s, ‖g₆ t‖ ^ 2)) := by
        rw [integral_const_mul, integral_add hi5 h6.1, integral_add hi4 h5.1,
          integral_add hi3 h4.1, integral_add hi2 h3.1, integral_add h1.1 h2.1]
    _ ≤ 6 * (B₁ + B₂ + B₃ + B₄ + B₅ + B₆) := by linarith [h1.2, h2.2, h3.2, h4.2, h5.2, h6.2]

private lemma exists_dyadic_half_second_moment_le {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ T₁ u v : ℝ, 2 ≤ T₁ → u ≤ v →
      (∀ t ∈ Set.Ioc u v, T₁ ≤ |t| ∧ |t| ≤ 2 * T₁) →
      ∫ t in u..v, ‖newformAnalyticL hk f ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
        C * T₁ * (1 + Real.log T₁) := by
  obtain ⟨C_rs, hC_rs, hrs⟩ := exists_rankin_selberg_sums f
  obtain ⟨C_rs', hC_rs', hrs'⟩ := exists_rankin_selberg_sums f.conj
  obtain ⟨C_tl, hC_tl, htl⟩ := exists_integral_norm_tailL_shift_sq_le hk f
  obtain ⟨C_tl', hC_tl', htl'⟩ := exists_integral_norm_tailL_shift_sq_le hk f.conj
  obtain ⟨C_fe, hC_fe, hfe_bd⟩ := exists_norm_feFactor_le hk f
  obtain ⟨C_ord, hC_ord, hord⟩ := exists_norm_L_an_exp_three_half_le hk f
  set I0 : ℝ := ∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))
  set I2 : ℝ := ∫ y : ℝ, (1 + |y|) ^ (2 : ℝ) * Real.exp (-(y ^ 2))
  set I4 : ℝ := ∫ y : ℝ, (1 + |y|) ^ (4 : ℝ) * Real.exp (-(y ^ 2))
  set C1 : ℝ := 150 * C_rs; set C2 : ℝ := 150 * C_rs'
  set C3 : ℝ := Real.sqrt π * (4 * Real.exp 1 ^ 2) * I0 * (50 * C_rs)
  set C4 : ℝ := Real.sqrt π * Real.exp 1 ^ 2 * I0 * (3 * C_tl)
  set C5 : ℝ := Real.sqrt π * (64 * Real.exp 1 ^ 2 * C_fe ^ 2) * I2 * (150 * C_rs')
  set C6 : ℝ := Real.sqrt π * (81 * Real.exp 1 ^ 2 * C_fe ^ 2) * I4 * C_tl'
  refine ⟨6 * (C1 + C2 + C3 + C4 + C5 + C6) + 1, by positivity, fun T₁ u v hT₁ huv hshell ↦ ?_⟩
  set M : ℕ := ⌈2 * T₁⌉₊
  have h2T1_le_M : 2 * T₁ ≤ (M : ℝ) := Nat.le_ceil _
  have hM_le_3T1 : (M : ℝ) ≤ 3 * T₁ := (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  have hM1 : 1 ≤ M := by exact_mod_cast (by linarith : (1 : ℝ) ≤ M)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hlogT1_nn : 0 ≤ Real.log T₁ := Real.log_nonneg (by linarith)
  have hlogM : 1 + Real.log M ≤ 3 * (1 + Real.log T₁) := by
    have h := Real.log_le_log hM_pos (by nlinarith [sq_nonneg (T₁ - 2)] : (M : ℝ) ≤ T₁ ^ 3)
    rw [Real.log_pow] at h; push_cast at h; linarith
  have hsub : Set.Ioc u v ⊆ Set.Icc (-(2 * T₁)) (2 * T₁) := fun t ht ↦ abs_le.mp (hshell t ht).2
  have hhead_half : ∀ (g : HeckeRing.GL2.Newform N (k : ℤ)) {Cg : ℝ}, 0 < Cg →
      (∑ n ∈ Finset.Icc 1 M, ‖normCoeff g n‖ ^ 2 / (n : ℝ) ≤ Cg * (1 + Real.log M)) →
      ∀ ε : ℝ, |ε| = 1 →
      IntegrableOn (fun t : ℝ ↦ ‖headL g M ((1 / 2 : ℂ) + ((ε * t : ℝ) : ℂ) * I)‖ ^ 2)
        (Set.Ioc u v) ∧
      ∫ t in Set.Ioc u v, ‖headL g M ((1 / 2 : ℂ) + ((ε * t : ℝ) : ℂ) * I)‖ ^ 2 ≤
        150 * Cg * T₁ * (1 + Real.log T₁) := fun g Cg hCg hg ε hε ↦ by
    have hc : Continuous (fun t : ℝ ↦ ‖headL g M ((1 / 2 : ℂ) + ((ε * t : ℝ) : ℂ) * I)‖ ^ 2) :=
      ((differentiable_headL g M).continuous.comp (by fun_prop)).norm.pow 2
    refine ⟨hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self, ?_⟩
    have h2 := integral_norm_headL_shift_sq_le g M (1 / 2) ε 0 (2 * T₁) hε (by linarith)
    simp only [add_zero, show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at h2
    have h3 := (setIntegral_Ioc_le_symm (by linarith) hsub hc fun _ ↦ sq_nonneg _).trans
      (h2.trans (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : 2 * T₁ + (M : ℝ) ≤ 5 * T₁)
        (by norm_num)) hg (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)))
    have := mul_le_mul_of_nonneg_left hlogM (by positivity : 0 ≤ 50 * Cg * T₁); linarith
  have hB1 : IntegrableOn (fun t : ℝ ↦ ‖headL f M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2)
        (Set.Ioc u v) ∧
      ∫ t in Set.Ioc u v, ‖headL f M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
        C1 * T₁ * (1 + Real.log T₁) := by
    simpa only [one_mul] using hhead_half f hC_rs (hrs M hM1).2.2.1 1 (by norm_num)
  have hB2 : IntegrableOn (fun t : ℝ ↦ ‖feFactor f ((1 / 2 : ℂ) + (t : ℂ) * I) *
        headL f.conj M (1 - ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2) (Set.Ioc u v) ∧
      ∫ t in Set.Ioc u v, ‖feFactor f ((1 / 2 : ℂ) + (t : ℂ) * I) *
        headL f.conj M (1 - ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2 ≤
        C2 * T₁ * (1 + Real.log T₁) := by
    have heq : ∀ t : ℝ, ‖feFactor f ((1 / 2 : ℂ) + (t : ℂ) * I) *
          headL f.conj M (1 - ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2 =
        ‖headL f.conj M ((1 / 2 : ℂ) + (((-1 : ℝ) * t : ℝ) : ℂ) * I)‖ ^ 2 := fun t ↦ by
      rw [norm_mul, norm_feFactor_half_eq_one hk f t, one_mul]; congr 3; push_cast; ring
    simp_rw [heq]; exact hhead_half f.conj hC_rs' (hrs' M hM1).2.2.1 (-1) (by norm_num)
  set K3 : ℝ → ℝ → ℂ := fun _ y ↦ gaussKer M (((-(1 / 2 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I)
  set G3 : ℝ → ℝ → ℂ := fun t y ↦
    headL f M ((1 / 2 : ℂ) + (t : ℂ) * I + ((-(1 / 2 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I)
  set K4 : ℝ → ℝ → ℂ := fun _ y ↦ gaussKer M (((1 : ℝ) : ℂ) + (y : ℂ) * I)
  set G4 : ℝ → ℝ → ℂ := fun t y ↦
    tailL f M ((1 / 2 : ℂ) + (t : ℂ) * I + ((1 : ℝ) : ℂ) + (y : ℂ) * I)
  have hB3 : IntegrableOn (fun t ↦ ‖∫ y : ℝ, K3 t y * G3 t y‖ ^ 2) (Set.Ioc u v) ∧
      ∫ t in Set.Ioc u v, ‖∫ y : ℝ, K3 t y * G3 t y‖ ^ 2 ≤ C3 * T₁ * (1 + Real.log T₁) := by
    have hp := l2_kern_le (K := K3) (G := G3) (by linarith) (by positivity) hsub
      (cont_gaussKer_snd hM1 (x := -(1 / 2 : ℝ)) (by norm_num))
      ((differentiable_headL f M).continuous.comp (by fun_prop))
      (A := 2 * Real.exp 1 * (M : ℝ) ^ (-(1 / 2 : ℝ))) (B := 50 * C_rs * T₁ * (M : ℝ)) (m := 0)
      (C_G := C_rs * (M : ℝ))
      (fun _ _ y ↦ by
        rw [Real.rpow_zero, mul_one]
        have h := norm_gaussKer_le hM1 (x := -(1 / 2 : ℝ)) (by norm_num) (by norm_num) y
        rw [show |-(1 / 2 : ℝ)|⁻¹ = 2 by norm_num] at h; exact h.trans_eq (by ring))
      (fun _ _ _ ↦ norm_headL_le_of_re_nonneg f (fun M hM ↦ (hrs M hM).2.1) hM1 (by simp))
      (fun y ↦ by
        have h2 := integral_norm_headL_shift_sq_le f M 0 1 y (2 * T₁) (by norm_num) (by linarith)
        simp_rw [← show ∀ t : ℝ, G3 t y =
            headL f M (((0 : ℝ) : ℂ) + (((1 : ℝ) * (t + y) : ℝ) : ℂ) * I) from
          fun t ↦ by dsimp only [G3]; congr 1; push_cast; ring] at h2
        simp only [mul_zero, Real.rpow_zero, div_one] at h2
        exact h2.trans ((mul_le_mul
          (mul_le_mul_of_nonneg_left (by linarith : 2 * T₁ + (M : ℝ) ≤ 5 * T₁) (by norm_num))
          (hrs M hM1).1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)).trans_eq
          (by ring)))
    refine ⟨hp.1, hp.2.trans ?_⟩
    rw [show (2 : ℝ) * 0 = 0 by norm_num]
    have hMpow : ((M : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 * (M : ℝ) = 1 := by
      rw [← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul hM_pos.le,
        ← Real.rpow_add_one hM_pos.ne']; norm_num
    rw [show Real.sqrt π * (2 * Real.exp 1 * (M : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 * I0 *
        (50 * C_rs * T₁ * (M : ℝ)) = C3 * T₁ by
      calc _ = C3 * T₁ * (((M : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 * (M : ℝ)) := by dsimp only [C3]; ring
        _ = C3 * T₁ := by rw [hMpow, mul_one]]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have hB4 : IntegrableOn (fun t ↦ ‖∫ y : ℝ, K4 t y * G4 t y‖ ^ 2) (Set.Ioc u v) ∧
      ∫ t in Set.Ioc u v, ‖∫ y : ℝ, K4 t y * G4 t y‖ ^ 2 ≤ C4 * T₁ * (1 + Real.log T₁) := by
    have hp := l2_kern_le (K := K4) (G := G4) (by linarith) (by positivity) hsub
      (cont_gaussKer_snd hM1 (x := 1) (by norm_num))
      (cont_tailL_shift hk f M (by fun_prop) fun _ ↦ by simp)
      (A := Real.exp 1 * (M : ℝ)) (B := C_tl / (M : ℝ)) (m := 0)
      (C_G := ∑' n : ℕ, ‖normCoeff f n * (n : ℂ) ^ (-(3 / 2 : ℂ))‖)
      (fun _ _ y ↦ by
        rw [Real.rpow_zero, mul_one]
        have h := norm_gaussKer_le hM1 (x := 1) (by norm_num) (by norm_num) y
        rw [abs_one, inv_one, mul_one, Real.rpow_one] at h; exact h)
      (fun _ _ _ ↦ norm_tailL_three_half_le f M _ (by simp; norm_num))
      (fun y ↦ by
        have h2 := htl M 1 y (2 * T₁) hM1 (by norm_num) (by linarith) h2T1_le_M
        simp_rw [← show ∀ t : ℝ, G4 t y =
            tailL f M ((3 / 2 : ℂ) + (((1 : ℝ) * (t + y) : ℝ) : ℂ) * I) from
          fun t ↦ by dsimp only [G4]; congr 1; push_cast; ring] at h2
        exact h2)
    refine ⟨hp.1, hp.2.trans ?_⟩
    rw [show (2 : ℝ) * 0 = 0 by norm_num]
    have hstep : Real.sqrt π * (Real.exp 1 * (M : ℝ)) ^ 2 * I0 * (C_tl / (M : ℝ)) ≤ C4 * T₁ := by
      calc _ = Real.sqrt π * Real.exp 1 ^ 2 * I0 * C_tl * (M : ℝ) := by field_simp [hM_pos.ne']
        _ ≤ Real.sqrt π * Real.exp 1 ^ 2 * I0 * C_tl * (3 * T₁) := by gcongr
        _ = C4 * T₁ := by dsimp only [C4]; ring
    exact hstep.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have hB5 := dyadic_half_B5_le hk f hC_rs' hC_fe (fun M hM ↦ (hrs' M hM).2.1) (hrs' M hM1).2.2.2
    hfe_bd hT₁ hM1 hM_le_3T1 hshell
  have hB6 := dyadic_half_B6_le hk f hC_tl' hC_fe htl' hfe_bd hT₁ hM1 h2T1_le_M hshell
  have hL_int :
      IntegrableOn (fun t : ℝ ↦ ‖newformAnalyticL hk f ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2)
        (Set.Ioc u v) :=
    (((differentiable_L_an hk f).continuous.comp (by fun_prop)).norm.pow
      2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le huv]
  refine (integral_norm_sum_six_le hL_int hB1 hB2 hB3 hB4 hB5 hB6 fun t ↦
    L_an_decomp_half hk f hC_rs hC_rs' hC_fe hC_ord (fun M hM ↦ (hrs M hM).2.1)
      (fun M hM ↦ (hrs' M hM).2.1) hfe_bd hord hM1 t).trans ?_
  nlinarith [show 0 ≤ T₁ * (1 + Real.log T₁) by positivity]

/-- **Critical-line second-moment upper bound** for the analytically normalized `L`-function of
a holomorphic `GL(2)` cuspidal newform `f`: there exists `C > 0` depending only on `f` such that
`∫ t in (-T)..T, ‖L(1/2 + it + (k - 1)/2, f)‖ ^ 2 ≤ C * T * (1 + Real.log T)` for all `1 ≤ T`. -/
theorem exists_integral_norm_newform_L_shift_half_sq_le {N : ℕ} [NeZero N] {k : ℕ}
    (hk : 1 ≤ k) (f : HeckeRing.GL2.Newform N (k : ℤ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      ∫ t in (-T)..T,
        ‖ModularForm.L (by exact_mod_cast hk : (0 : ℤ) < (k : ℤ)) f.toCuspForm
          ((1 / 2 : ℂ) + (t : ℂ) * I + ((k : ℂ) - 1) / 2)‖ ^ 2 ≤
        C * T * (1 + Real.log T) := by
  obtain ⟨Cd, hCd, hdy⟩ := exists_dyadic_half_second_moment_le hk f
  set g : ℝ → ℝ := fun t ↦ ‖newformAnalyticL hk f ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2
  have hg_cont : Continuous g :=
    ((differentiable_L_an hk f).continuous.comp (by fun_prop)).norm.pow 2
  set M0 : ℝ := ∫ t in (-2 : ℝ)..2, g t
  have hM0_nn : 0 ≤ M0 := intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  refine ⟨M0 + 4 * Cd + 1, by positivity, fun T hT ↦ ?_⟩
  change ∫ t in (-T)..T, g t ≤ _
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg hT
  have hTlog1 : 1 ≤ T * (1 + Real.log T) := by nlinarith
  have hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∫ t in (-a)..a, g t ≤ ∫ t in (-b)..b, g t :=
    fun a b ha hab ↦ by
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set
        (hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  by_cases hT2 : T ≤ 2
  · have := hmono T 2 (by linarith) hT2; nlinarith
  · push Not at hT2
    set K : ℕ := Nat.log 2 ⌊T⌋₊
    have hfloor : 2 ≤ ⌊T⌋₊ := Nat.le_floor (by exact_mod_cast hT2.le)
    have h2K_le : (2 : ℝ) ^ K ≤ T := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        (Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))).trans (Nat.floor_le (by linarith))
    have hT_lt : T < (2 : ℝ) ^ (K + 1) := by
      have h1 : (⌊T⌋₊ : ℝ) + 1 ≤ ((2 ^ (K + 1) : ℕ) : ℝ) := by
        exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) ⌊T⌋₊)
      have := Nat.lt_floor_add_one T; push_cast at h1; linarith
    have hsplit : ∫ t in (-T)..T, g t ≤ M0 + (∫ t in (2 : ℝ)..((2 : ℝ) ^ (K + 1)), g t) +
        (∫ t in (-((2 : ℝ) ^ (K + 1)))..(-2 : ℝ), g t) := by
      have := hmono T ((2 : ℝ) ^ (K + 1)) (by linarith) hT_lt.le
      have := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) (-((2 : ℝ) ^ (K + 1))) (-2))
        (hg_cont.intervalIntegrable (μ := volume) (-2) 2)
      have := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) (-((2 : ℝ) ^ (K + 1))) 2)
        (hg_cont.intervalIntegrable (μ := volume) 2 ((2 : ℝ) ^ (K + 1)))
      linarith
    have hsum_adj : ∀ (b : Bool) (n : ℕ), 1 ≤ n →
        (if b then ∫ t in (2 : ℝ)..((2 : ℝ) ^ n), g t
         else ∫ t in (-((2 : ℝ) ^ n))..(-2 : ℝ), g t) =
        ∑ j ∈ Finset.Ico 1 n, (if b then ∫ t in ((2 : ℝ) ^ j)..((2 : ℝ) ^ (j + 1)), g t
          else ∫ t in (-((2 : ℝ) ^ (j + 1)))..(-((2 : ℝ) ^ j)), g t) := fun b n hn ↦ by
      induction n, hn using Nat.le_induction with
      | base => cases b <;> simp
      | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top hm, ← ih]; cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [add_comm (∫ t in (-((2 : ℝ) ^ m))..(-2 : ℝ), g t)]
          exact (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
        · simp only [↓reduceIte]
          exact (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
    have hgeom : ∑ j ∈ Finset.Ico 1 (K + 1), (2 : ℝ) ^ j ≤ 2 * T := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Ico 1 (K + 1))
        (t := Finset.range (K + 1)) (f := fun j ↦ (2 : ℝ) ^ j)
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) fun _ _ _ ↦ by positivity
      have h2 := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (K + 1); norm_num at h2
      rw [h2, pow_succ] at h1; linarith
    have hshell : ∀ b : Bool,
        (if b then ∫ t in (2 : ℝ)..((2 : ℝ) ^ (K + 1)), g t
         else ∫ t in (-((2 : ℝ) ^ (K + 1)))..(-2 : ℝ), g t) ≤
        2 * Cd * T * (1 + Real.log T) := fun b ↦ by
      rw [hsum_adj b (K + 1) (by omega)]
      calc _ ≤ ∑ j ∈ Finset.Ico 1 (K + 1), Cd * (2 : ℝ) ^ j * (1 + Real.log T) :=
            Finset.sum_le_sum fun j hj ↦ by
              have h2j : (2 : ℝ) ≤ (2 : ℝ) ^ j := by
                simpa using
                  pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.mem_Ico.mp hj).1
              have hlog : 1 + Real.log ((2 : ℝ) ^ j) ≤ 1 + Real.log T := by
                have hjK : j ≤ K := by have := (Finset.mem_Ico.mp hj).2; omega
                linarith [Real.log_le_log (by positivity)
                  ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjK).trans h2K_le)]
              cases b
              · simpa only [Bool.false_eq_true, ↓reduceIte] using
                  (hdy ((2 : ℝ) ^ j) (-((2 : ℝ) ^ (j + 1))) (-((2 : ℝ) ^ j)) h2j
                    (by rw [pow_succ]; linarith) fun t ht ↦ by
                      rw [abs_of_nonpos (by linarith [ht.2])]
                      exact ⟨by linarith [ht.2], by rw [pow_succ] at ht; linarith [ht.1]⟩).trans
                    (mul_le_mul_of_nonneg_left hlog (by positivity))
              · simpa only [↓reduceIte] using
                  (hdy ((2 : ℝ) ^ j) ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)) h2j
                    (by rw [pow_succ]; linarith) fun t ht ↦ by
                      rw [abs_of_nonneg (by linarith [ht.1])]
                      exact ⟨ht.1.le, by rw [pow_succ] at ht; linarith [ht.2]⟩).trans
                    (mul_le_mul_of_nonneg_left hlog (by positivity))
        _ = Cd * (1 + Real.log T) * ∑ j ∈ Finset.Ico 1 (K + 1), (2 : ℝ) ^ j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ 2 * Cd * T * (1 + Real.log T) :=
            (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by ring)
    have hpos_bd : ∫ t in (2 : ℝ)..((2 : ℝ) ^ (K + 1)), g t ≤ 2 * Cd * T * (1 + Real.log T) :=
      hshell true
    have hneg_bd : ∫ t in (-((2 : ℝ) ^ (K + 1)))..(-2 : ℝ), g t ≤
        2 * Cd * T * (1 + Real.log T) := hshell false
    nlinarith

private lemma intervalIntegral_cauchy_schwarz {a b : ℝ} (hab : a ≤ b) {F G : ℝ → ℂ}
    (hF : Continuous F) (hG : Continuous G) :
    ‖∫ t in a..b, F t * G t‖ ≤
      Real.sqrt (∫ t in a..b, ‖F t‖ ^ 2) * Real.sqrt (∫ t in a..b, ‖G t‖ ^ 2) := by
  have hmem : ∀ H : ℝ → ℂ, Continuous H →
      MemLp (fun t ↦ ‖H t‖) (ENNReal.ofReal 2) (volume.restrict (Set.Ioc a b)) := fun H hH ↦ by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq hH.norm.aestronglyMeasurable).mpr
      ((hH.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hmem F hF) (hmem G hG)
  simp_rw [← Real.sqrt_eq_rpow, Real.rpow_two, ← intervalIntegral.integral_of_le hab] at hcs
  exact ((intervalIntegral.norm_integral_le_integral_norm hab).trans_eq
    (intervalIntegral.integral_congr fun _ _ ↦ norm_mul _ _)).trans hcs

/-- **Vertical-strip second-moment upper bound** for the analytically normalized `L`-function of
a holomorphic `GL(2)` cuspidal newform `f`: for every `ε > 0`, there exists `C > 0` depending only
on `f` and `ε` such that
`∫ t in (-T)..T, ‖L(σ + it + (k - 1)/2, f)‖ ^ 2 ≤ C * T ^ (1 + ε)` uniformly for all `1 / 2 ≤ σ`
and `1 ≤ T`. -/
theorem exists_integral_norm_newform_L_shift_sq_le {N : ℕ} [NeZero N] {k : ℕ}
    (hk : 1 ≤ k) (f : HeckeRing.GL2.Newform N (k : ℤ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → 1 ≤ T →
      ∫ t in (-T)..T,
        ‖ModularForm.L (by exact_mod_cast hk : (0 : ℤ) < (k : ℤ)) f.toCuspForm
          ((σ : ℂ) + (t : ℂ) * I + ((k : ℂ) - 1) / 2)‖ ^ 2 ≤
        C * T ^ (1 + ε) := by
  obtain ⟨C₁, hC₁, hhalf⟩ := exists_integral_norm_newform_L_shift_half_sq_le hk f
  obtain ⟨C_ord, hC_ord, hord⟩ := exists_norm_L_an_exp_three_half_le hk f
  set MR : ℝ := ∑' n : ℕ, ‖normCoeff f n * (n : ℂ) ^ (-(3 / 2 : ℂ))‖
  set C₀ : ℝ := 4 * Real.exp 1 ^ 2 * max C₁ (2 * MR ^ 2 + 1)
  have hL_cont : ∀ z : ℂ, Continuous (fun t : ℝ ↦ newformAnalyticL hk f (z + (t : ℂ) * I)) :=
    fun z ↦
    (differentiable_L_an hk f).continuous.comp (by fun_prop)
  have hR_bd : ∀ (T : ℝ) (z : ℂ), 1 ≤ T → 3 / 2 ≤ z.re →
      ∫ t in (-T)..T, ‖newformAnalyticL hk f (z + (t : ℂ) * I)‖ ^ 2 ≤ 2 * MR ^ 2 * T :=
    fun T z hT hz ↦ by
    have h1 := intervalIntegral.integral_mono_on (by linarith : -T ≤ T)
      (f := fun t : ℝ ↦ ‖newformAnalyticL hk f (z + (t : ℂ) * I)‖ ^ 2)
      (((hL_cont z).norm.pow 2).intervalIntegrable (-T) T) (intervalIntegrable_const (μ := volume))
      fun t _ ↦ pow_le_pow_left₀ (norm_nonneg _)
        (norm_L_an_le_of_three_half_le hk f (by simp; linarith)) 2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    change _ ≤ (T - -T) * MR ^ 2 at h1; linarith
  have hunif : ∀ σ T : ℝ, 1 / 2 ≤ σ → 1 ≤ T →
      ∫ t in (-T)..T, ‖newformAnalyticL hk f ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
        C₀ * T * (1 + Real.log T) := by
    intro σ T hσ hT
    have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg hT
    by_cases hσ_hi : 3 / 2 ≤ σ
    · have h1 := hR_bd T (σ : ℂ) hT (by simpa using hσ_hi)
      have hC0_ge : 2 * MR ^ 2 ≤ C₀ := by
        have : 1 ≤ Real.exp 1 ^ 2 := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
        have : 2 * MR ^ 2 + 1 ≤ max C₁ (2 * MR ^ 2 + 1) := le_max_right _ _
        dsimp only [C₀]; nlinarith
      have := mul_le_mul_of_nonneg_right hC0_ge (by linarith : 0 ≤ T)
      have := mul_le_mul_of_nonneg_left (by linarith : 1 ≤ 1 + Real.log T)
        (by positivity : 0 ≤ C₀ * T)
      linarith
    · push Not at hσ_hi
      set Iσ : ℝ := ∫ t in (-T)..T, ‖newformAnalyticL hk f ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2
      have hIσ_nn : 0 ≤ Iσ := intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
      by_cases hI0 : Iσ = 0
      · rw [hI0]; positivity
      have hIσ_pos : 0 < Iσ := lt_of_le_of_ne hIσ_nn (Ne.symm hI0)
      set φ : ℝ → ℂ := fun t ↦ starRingEnd ℂ (newformAnalyticL hk f ((σ : ℂ) + (t : ℂ) * I))
      have hφ_cont : Continuous φ := Complex.continuous_conj.comp (hL_cont (σ : ℂ))
      have hφ_L2 : ∫ t in (-T)..T, ‖φ t‖ ^ 2 = Iσ :=
        intervalIntegral.integral_congr fun t _ ↦ by simp [φ]
      set Φ : ℂ → ℂ := fun z ↦ ∫ t in (-T)..T, newformAnalyticL hk f (z + (t : ℂ) * I) * φ t
      set Ψ : ℂ → ℂ := fun z ↦ Φ z * Complex.exp ((z - (σ : ℂ)) ^ 2)
      have hΦ_diff : Differentiable ℂ Φ := fun z₀ ↦ by
        have hdc : Continuous (deriv (newformAnalyticL hk f)) :=
          ((differentiable_L_an hk f).differentiableOn.deriv
            isOpen_univ).continuousOn.comp_continuous continuous_id fun _ ↦ Set.mem_univ _
        obtain ⟨Mb, hMb⟩ := ((isCompact_closedBall z₀ 1).prod
          (isCompact_Icc (a := -T) (b := T))).exists_bound_of_continuousOn
            ((hdc.comp (continuous_fst.add
              ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))).mul
              (hφ_cont.comp continuous_snd)).continuousOn
        exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (F := fun z t ↦ newformAnalyticL hk f (z + (t : ℂ) * I) * φ t)
          (F' := fun z t ↦ deriv (newformAnalyticL hk f) (z + (t : ℂ) * I) * φ t)
          (bound := fun _ ↦ Mb) (Metric.ball_mem_nhds z₀ zero_lt_one)
          (Eventually.of_forall fun z ↦ ((hL_cont z).mul hφ_cont).aestronglyMeasurable)
          (((hL_cont z₀).mul hφ_cont).intervalIntegrable (-T) T)
          (((hdc.comp (by fun_prop)).mul hφ_cont).aestronglyMeasurable)
          (Eventually.of_forall fun t ht z hz ↦ by
            rw [Set.uIoc_of_le (by linarith : -T ≤ T)] at ht
            exact hMb (z, t) ⟨Metric.ball_subset_closedBall hz, Set.Ioc_subset_Icc_self ht⟩)
          intervalIntegrable_const
          (Eventually.of_forall fun t _ z _ ↦
            (show HasDerivAt (fun x : ℂ ↦ newformAnalyticL hk f (x + (t : ℂ) * I))
                (deriv (newformAnalyticL hk f) (z + (t : ℂ) * I)) z by
              simpa only [Function.comp_def, id_eq, mul_one] using
                (differentiable_L_an hk f _).hasDerivAt.comp z
                  ((hasDerivAt_id z).add_const ((t : ℂ) * I))).mul_const (φ t))).2.differentiableAt
      have hΨ_diff : Differentiable ℂ Ψ :=
        hΦ_diff.mul (Complex.differentiable_exp.comp ((differentiable_id.sub_const _).pow 2))
      have hexp_z : ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 3 / 2 →
          ‖Complex.exp ((z - (σ : ℂ)) ^ 2)‖ ≤ Real.exp 1 * Real.exp (-(z.im ^ 2)) :=
        fun z hlo hhi ↦ by
          rw [show z - (σ : ℂ) = ((z.re - σ : ℝ) : ℂ) + (z.im : ℂ) * I by
            apply Complex.ext <;> simp]
          exact norm_exp_sq_le (abs_le.mpr ⟨by linarith, by linarith⟩) z.im
      have hΨ_exp : ∃ A B : ℝ, Ψ =O[Bornology.cobounded ℂ ⊓
          Filter.principal (Complex.re ⁻¹' Set.Ioo (1 / 2 : ℝ) (3 / 2))]
          fun w ↦ Real.exp (B * ‖w‖ ^ A) := by
        obtain ⟨Mφ, hMφ⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
          hφ_cont.continuousOn
        refine ⟨3 / 2, 4, Asymptotics.IsBigO.of_bound
          (2 * T * (C_ord * Real.exp (4 * T ^ (3 / 2 : ℝ)) * max Mφ 0) * Real.exp 1) ?_⟩
        rw [Filter.eventually_inf_principal]; refine Eventually.of_forall fun z hz ↦ ?_
        have hΦbd : ‖Φ z‖ ≤ 2 * T * (C_ord * Real.exp (4 * T ^ (3 / 2 : ℝ)) *
            Real.exp (4 * ‖z‖ ^ (3 / 2 : ℝ)) * max Mφ 0) := by
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := T)
            (f := fun t : ℝ ↦ newformAnalyticL hk f (z + (t : ℂ) * I) * φ t)
            (C := C_ord * Real.exp (4 * T ^ (3 / 2 : ℝ)) *
              Real.exp (4 * ‖z‖ ^ (3 / 2 : ℝ)) * max Mφ 0) fun t ht ↦ by
              rw [Set.uIoc_of_le (by linarith : -T ≤ T)] at ht
              have hzt : ‖z + (t : ℂ) * I‖ ≤ ‖z‖ + T := (norm_add_le z _).trans (by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
                linarith [abs_le.mpr ⟨ht.1.le, ht.2⟩])
              rw [norm_mul]
              exact mul_le_mul ((hord _).trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                ((Real.rpow_le_rpow (norm_nonneg _) hzt (by norm_num)).trans
                  ((rpow_three_half_add_le (norm_nonneg z) (by linarith)).trans_eq
                    (add_comm _ _)))) hC_ord.le).trans_eq (by rw [Real.exp_add, mul_assoc])))
                ((hMφ t (Set.Ioc_subset_Icc_self ht)).trans (le_max_left _ _))
                (norm_nonneg _) (by positivity)
          rw [show |T - -T| = 2 * T by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring] at h1
          exact h1.trans_eq (by ring)
        have hexp : ‖Complex.exp ((z - (σ : ℂ)) ^ 2)‖ ≤ Real.exp 1 :=
          (hexp_z z hz.1.le hz.2.le).trans
            (mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith)))
        dsimp only [Ψ]; rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (mul_le_mul hΦbd hexp (norm_nonneg _) (by positivity)).trans_eq (by ring)
      set B : ℝ := Real.sqrt (C₀ * T * (1 + Real.log T)) * Real.sqrt Iσ
      have hB_pos : 0 < B := by positivity
      have hsqrtC0 : Real.sqrt (C₀ * T * (1 + Real.log T)) =
          2 * Real.exp 1 * Real.sqrt (max C₁ (2 * MR ^ 2 + 1) * T * (1 + Real.log T)) := by
        rw [show C₀ * T * (1 + Real.log T) =
          (2 * Real.exp 1) ^ 2 * (max C₁ (2 * MR ^ 2 + 1) * T * (1 + Real.log T)) by
            dsimp only [C₀]; ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have hleft : ∀ z : ℂ, z.re = 1 / 2 → ‖Ψ z‖ ≤ B := fun z hz ↦ by
        have hcs := intervalIntegral_cauchy_schwarz
          (F := fun t : ℝ ↦ newformAnalyticL hk f (z + (t : ℂ) * I))
          (by linarith : -T ≤ T) (hL_cont z) hφ_cont
        rw [hφ_L2] at hcs
        have hshift : ∫ t in (-T)..T, ‖newformAnalyticL hk f (z + (t : ℂ) * I)‖ ^ 2 ≤
            C₁ * T * (1 + Real.log T) * (1 + |z.im|) ^ 2 := by
          have h1 : ∫ t in (-T)..T, ‖newformAnalyticL hk f (z + (t : ℂ) * I)‖ ^ 2 =
              ∫ u in (-T + z.im)..(T + z.im),
                ‖newformAnalyticL hk f ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 2 := by
            rw [← intervalIntegral.integral_comp_add_right]
            exact intervalIntegral.integral_congr fun t _ ↦ by
              congr 3; apply Complex.ext <;> simp [hz, add_comm]
          have h2 : ∫ u in (-T + z.im)..(T + z.im),
              ‖newformAnalyticL hk f ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 2 ≤
              ∫ u in (-(T + |z.im|))..(T + |z.im|),
                ‖newformAnalyticL hk f ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 2 := by
            rw [intervalIntegral.integral_of_le (by linarith),
              intervalIntegral.integral_of_le (by linarith [abs_nonneg z.im])]
            exact setIntegral_mono_set
              (((hL_cont (1 / 2 : ℂ)).norm.pow 2).continuousOn.integrableOn_Icc.mono_set
                Set.Ioc_subset_Icc_self) (Eventually.of_forall fun _ ↦ sq_nonneg _)
              (Eventually.of_forall fun u hu ↦
                ⟨by linarith [hu.1, neg_abs_le z.im], by linarith [hu.2, le_abs_self z.im]⟩)
          have h4 : T + |z.im| ≤ T * (1 + |z.im|) := by nlinarith [abs_nonneg z.im]
          have hlog_nn : 0 ≤ 1 + Real.log (T + |z.im|) := by
            linarith [Real.log_nonneg (by linarith [abs_nonneg z.im] : 1 ≤ T + |z.im|)]
          have h5 : 1 + Real.log (T + |z.im|) ≤ (1 + Real.log T) * (1 + |z.im|) := by
            have hlog := Real.log_le_log (by linarith [abs_nonneg z.im]) h4
            rw [Real.log_mul (by linarith) (by positivity)] at hlog
            have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + |z.im|)
            nlinarith [abs_nonneg z.im]
          calc _ ≤ C₁ * (T + |z.im|) * (1 + Real.log (T + |z.im|)) := by
                rw [h1]; exact h2.trans (hhalf (T + |z.im|) (by linarith [abs_nonneg z.im]))
            _ ≤ C₁ * (T * (1 + |z.im|)) * ((1 + Real.log T) * (1 + |z.im|)) := by gcongr
            _ = C₁ * T * (1 + Real.log T) * (1 + |z.im|) ^ 2 := by ring
        have hsq : Real.sqrt (∫ t in (-T)..T, ‖newformAnalyticL hk f (z + (t : ℂ) * I)‖ ^ 2) ≤
            Real.sqrt (C₁ * T * (1 + Real.log T)) * (1 + |z.im|) :=
          (Real.sqrt_le_sqrt hshift).trans_eq (by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)])
        have hpoly1 : (1 + |z.im|) * Real.exp (-(z.im ^ 2)) ≤ 2 := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
          nlinarith [Real.add_one_le_exp (z.im ^ 2), sq_nonneg (1 - |z.im|), sq_abs z.im]
        dsimp only [Ψ]; rw [norm_mul]
        calc _ ≤ Real.exp 1 * Real.sqrt (C₁ * T * (1 + Real.log T)) *
                ((1 + |z.im|) * Real.exp (-(z.im ^ 2))) * Real.sqrt Iσ :=
              (mul_le_mul (hcs.trans (mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)))
                (hexp_z z (by linarith) (by linarith)) (norm_nonneg _) (by positivity)).trans_eq
                (by ring)
          _ ≤ Real.exp 1 * Real.sqrt (C₁ * T * (1 + Real.log T)) * 2 * Real.sqrt Iσ := by gcongr
          _ = (2 * Real.exp 1 * Real.sqrt (C₁ * T * (1 + Real.log T))) * Real.sqrt Iσ := by ring
          _ ≤ B := by dsimp only [B]; rw [hsqrtC0]; gcongr; exact le_max_left _ _
      have hright : ∀ z : ℂ, z.re = 3 / 2 → ‖Ψ z‖ ≤ B := fun z hz ↦ by
        have hcs := intervalIntegral_cauchy_schwarz
          (F := fun t : ℝ ↦ newformAnalyticL hk f (z + (t : ℂ) * I))
          (by linarith : -T ≤ T) (hL_cont z) hφ_cont
        rw [hφ_L2] at hcs
        have hR : ∫ t in (-T)..T, ‖newformAnalyticL hk f (z + (t : ℂ) * I)‖ ^ 2 ≤
            (2 * MR ^ 2 + 1) * T * (1 + Real.log T) := by
          have h1 := hR_bd T z hT (by linarith)
          have := mul_le_mul_of_nonneg_left (by linarith : 1 ≤ 1 + Real.log T)
            (by positivity : 0 ≤ (2 * MR ^ 2 + 1) * T)
          linarith
        have hexp : ‖Complex.exp ((z - (σ : ℂ)) ^ 2)‖ ≤ Real.exp 1 :=
          (hexp_z z (by linarith) (by linarith)).trans
            (mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith)))
        dsimp only [Ψ]; rw [norm_mul]
        calc _ ≤ Real.exp 1 * Real.sqrt ((2 * MR ^ 2 + 1) * T * (1 + Real.log T)) *
                Real.sqrt Iσ :=
              (mul_le_mul (hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hR)
                (Real.sqrt_nonneg _))) hexp (norm_nonneg _) (by positivity)).trans_eq (by ring)
          _ ≤ B := by
              dsimp only [B]; rw [hsqrtC0]
              have hle := Real.sqrt_le_sqrt (show (2 * MR ^ 2 + 1) * T * (1 + Real.log T) ≤
                max C₁ (2 * MR ^ 2 + 1) * T * (1 + Real.log T) by gcongr; exact le_max_right _ _)
              exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith [Real.exp_pos (1 : ℝ)]) hle
                (by positivity) (by positivity)) (Real.sqrt_nonneg _)
      have hinterp := TauCeti.PhragmenLindelof.norm_le_interp_of_isBigO_exp_rpow (z := (σ : ℂ))
        (by norm_num : (1 / 2 : ℝ) < 3 / 2) hΨ_diff.diffContOnCl hΨ_exp hleft hright
        ⟨by simp; linarith, by simp; linarith⟩
      rw [← Real.rpow_add hB_pos, sub_add_cancel, Real.rpow_one] at hinterp
      have hΨσ : ‖Ψ (σ : ℂ)‖ = Iσ := by
        dsimp only [Ψ, Φ]; rw [sub_self, zero_pow two_ne_zero, Complex.exp_zero, mul_one]
        rw [show (∫ t in (-T)..T, newformAnalyticL hk f ((σ : ℂ) + (t : ℂ) * I) * φ t) = (Iσ : ℂ) by
          rw [← intervalIntegral.integral_ofReal]
          exact intervalIntegral.integral_congr fun t _ ↦ by
            dsimp only [φ]; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow],
          Complex.norm_real, Real.norm_of_nonneg hIσ_nn]
      rw [hΨσ] at hinterp
      have hsq := pow_le_pow_left₀ hIσ_nn hinterp 2
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hIσ_nn] at hsq; nlinarith
  refine ⟨C₀ * (1 + 1 / ε), by positivity, fun σ T hσ hT ↦ (hunif σ T hσ hT).trans ?_⟩
  have hTpos : 0 < T := by linarith
  have hlog_le : Real.log T ≤ T ^ ε / ε := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < T ^ ε)
    rw [Real.log_rpow hTpos] at h1; rw [le_div_iff₀ hε]; linarith
  have h1log : 1 + Real.log T ≤ (1 + 1 / ε) * T ^ ε := by
    have h1 := Real.one_le_rpow hT hε.le
    rw [show (1 + 1 / ε) * T ^ ε = T ^ ε + T ^ ε / ε by ring]; linarith
  calc C₀ * T * (1 + Real.log T) ≤ C₀ * T * ((1 + 1 / ε) * T ^ ε) :=
        mul_le_mul_of_nonneg_left h1log (by positivity)
    _ = C₀ * (1 + 1 / ε) * T ^ (1 + ε) := by rw [Real.rpow_add hTpos, Real.rpow_one]; ring

end PaperLib.LSeries
