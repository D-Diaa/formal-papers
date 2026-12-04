/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.PlanarAxisSquare
public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback

import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Gehring Reverse Hölder Inequality and Wirtinger $L^{2p}$ Bounds

This module defines Gehring's reverse Hölder Jacobian inequality `SatisfiesGehringReverseHolder`
on closed axis-parallel planar squares `PaperLib.Complex.axisSquare` in `ℂ`, establishes explicit
positive witnesses (`satisfiesGehringReverseHolder_affineBeltramiMap` and
`satisfiesGehringReverseHolder_id`) and a negative orientation-reversal witness
(`not_satisfiesGehringReverseHolder_conj_univ`), and proves local $L^{2p}$ integrability and a
quantitative $L^{2p}$ bound for the holomorphic Wirtinger derivative `planarWirtingerDeriv` of a
compactly supported planar Beltrami homeomorphism satisfying Gehring's reverse Hölder condition.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Complex.SatisfiesGehringReverseHolder`: Gehring's reverse Hölder Jacobian condition on
  `Ω ⊆ ℂ` with exponent `p > 1` and constant `C_G > 0` across concentric squares
  `axisSquare z₀ (2 * ℓ) ⊆ Ω`.

## Main results

* `PaperLib.Complex.satisfiesGehringReverseHolder_iff`: definitional characterization of
  `SatisfiesGehringReverseHolder`.
* `PaperLib.Complex.satisfiesGehringReverseHolder_affineBeltramiMap`,
  `PaperLib.Complex.satisfiesGehringReverseHolder_id`: positive witnesses for normalized affine
  Beltrami maps `affineBeltramiMap c` (`‖c‖ < 1`) and the identity map with constant `C_G = 1`.
* `PaperLib.Complex.not_satisfiesGehringReverseHolder_conj_univ`: negative witness showing complex
  conjugation `conj` fails Gehring's reverse Hölder condition on `Set.univ` for all `(p, C_G)`.
* `PaperLib.Complex.integrableOn_rpow_planarWirtingerDeriv_of_satisfiesGehringReverseHolder`:
  local $L^{2p}$ integrability of `‖planarWirtingerDeriv ρ z‖ ^ (2 * p)` on every axis-parallel
  square `axisSquare z₀ ℓ`.
* `PaperLib.Complex.rpow_integral_planarWirtingerDeriv_le_of_satisfiesGehringReverseHolder`:
  quantitative $L^{2p}$ Wirtinger derivative bound on squares with `ℓ > 0` from an area bound
  `∫_{Q(z₀, ℓ)} J_ρ ≤ volume.real (ρ '' Q(z₀, ℓ))`.

## References

* Frederick W. Gehring, *The $L^p$-integrability of the partial derivatives of a quasiconformal
  mapping*, Acta Mathematica 130 (1973), 265–277, `doi:10.1007/bf02392268`.
-/

public section

namespace PaperLib.Complex

open MeasureTheory Set
open scoped ComplexConjugate

open _root_.Complex

/-- Gehring's reverse Hölder Jacobian inequality on `Ω ⊆ ℂ` with exponent `p > 1` and constant
`C_G > 0`: for every center `z₀ : ℂ` and side length `ℓ > 0` whose concentric double
`axisSquare z₀ (2 * ℓ)` lies in `Ω`, `z ↦ |complexJacobian f z| ^ p` is integrable on
`axisSquare z₀ ℓ` and
`((ℓ ^ 2)⁻¹ * ∫ z in axisSquare z₀ ℓ, |complexJacobian f z| ^ p) ^ (1 / p) ≤
  C_G * ((ℓ ^ 2)⁻¹ * ∫ z in axisSquare z₀ ℓ, complexJacobian f z)`. -/
@[expose] def SatisfiesGehringReverseHolder (p C_G : ℝ) (f : ℂ → ℂ) (Ω : Set ℂ) : Prop :=
  1 < p ∧ 0 < C_G ∧ ∀ z₀ : ℂ, ∀ ℓ : ℝ, 0 < ℓ → axisSquare z₀ (2 * ℓ) ⊆ Ω →
    IntegrableOn (fun z : ℂ ↦ |complexJacobian f z| ^ p) (axisSquare z₀ ℓ) volume ∧
      ((ℓ ^ 2)⁻¹ * ∫ z in axisSquare z₀ ℓ, |complexJacobian f z| ^ p) ^ (1 / p) ≤
        C_G * ((ℓ ^ 2)⁻¹ * ∫ z in axisSquare z₀ ℓ, complexJacobian f z)

/-- Definitional characterization of `PaperLib.Complex.SatisfiesGehringReverseHolder`. -/
@[grind =]
lemma satisfiesGehringReverseHolder_iff {p C_G : ℝ} {f : ℂ → ℂ} {Ω : Set ℂ} :
    SatisfiesGehringReverseHolder p C_G f Ω ↔ 1 < p ∧ 0 < C_G ∧
      ∀ z₀ : ℂ, ∀ ℓ : ℝ, 0 < ℓ → axisSquare z₀ (2 * ℓ) ⊆ Ω →
        IntegrableOn (fun z : ℂ ↦ |complexJacobian f z| ^ p) (axisSquare z₀ ℓ) volume ∧
          ((ℓ ^ 2)⁻¹ * ∫ z in axisSquare z₀ ℓ, |complexJacobian f z| ^ p) ^ (1 / p) ≤
            C_G * ((ℓ ^ 2)⁻¹ * ∫ z in axisSquare z₀ ℓ, complexJacobian f z) :=
  Iff.rfl

/-- Positive non-holomorphic witness: for every `c : ℂ` with `‖c‖ < 1`, every `p > 1`, and every
`Ω : Set ℂ`, the normalized affine Beltrami map `affineBeltramiMap c` satisfies Gehring's reverse
Hölder Jacobian inequality on `Ω` with exponent `p` and constant `C_G = 1`. -/
theorem satisfiesGehringReverseHolder_affineBeltramiMap {c : ℂ} (hc : ‖c‖ < 1) {p : ℝ}
    (hp : 1 < p) (Ω : Set ℂ) :
    SatisfiesGehringReverseHolder p 1 (affineBeltramiMap c) Ω := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  set J : ℝ := (1 - ‖c‖ ^ 2) / ‖1 + c‖ ^ 2
  have hJ_pos : 0 < J := by
    simpa [J, complexJacobian_affineBeltramiMap] using complexJacobian_affineBeltramiMap_pos hc 0
  refine ⟨hp, zero_lt_one, fun z₀ ℓ hℓ _ ↦ ?_⟩
  have hfin : volume (axisSquare z₀ ℓ) ≠ ⊤ :=
    ((volume_axisSquare z₀ ℓ).trans_lt ENNReal.ofReal_lt_top).ne
  have hfun1 : (fun z : ℂ ↦ |complexJacobian (affineBeltramiMap c) z| ^ p) =
      fun _ ↦ J ^ p := by
    ext z
    rw [complexJacobian_affineBeltramiMap, abs_of_pos hJ_pos]
  have hfun2 : (fun z : ℂ ↦ complexJacobian (affineBeltramiMap c) z) = fun _ ↦ J :=
    funext (complexJacobian_affineBeltramiMap c)
  rw [hfun1, hfun2]
  refine ⟨integrableOn_const (hs := hfin), ?_⟩
  rw [setIntegral_const, setIntegral_const, volume_real_axisSquare, max_eq_left hℓ.le,
    smul_eq_mul, smul_eq_mul, one_mul, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 2 hℓ.ne'), one_mul, one_mul,
    ← Real.rpow_mul hJ_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Positive witness: for every `p > 1` and every `Ω : Set ℂ`, the identity map `z ↦ z` satisfies
Gehring's reverse Hölder Jacobian inequality on `Ω` with exponent `p` and constant `C_G = 1`. -/
theorem satisfiesGehringReverseHolder_id {p : ℝ} (hp : 1 < p) (Ω : Set ℂ) :
    SatisfiesGehringReverseHolder p 1 (fun z : ℂ ↦ z) Ω := by
  have hid : (fun z : ℂ ↦ z) = affineBeltramiMap 0 :=
    funext fun z ↦ (affineBeltramiMap_zero_left z).symm
  rw [hid]
  exact satisfiesGehringReverseHolder_affineBeltramiMap (by simp) hp Ω

/-- Negative non-tautology witness: complex conjugation `conj` fails Gehring's reverse Hölder
Jacobian inequality on `Set.univ` for all `(p, C_G)` because `complexJacobian conj z = -1`. -/
theorem not_satisfiesGehringReverseHolder_conj_univ (p C_G : ℝ) :
    ¬ SatisfiesGehringReverseHolder p C_G conj Set.univ := by
  rintro ⟨_, hCG_pos, hG⟩
  obtain ⟨_, hbound⟩ := hG 0 1 zero_lt_one (Set.subset_univ _)
  have hfun1 : (fun z : ℂ ↦ |complexJacobian conj z| ^ p) = fun _ ↦ (1 : ℝ) := by
    ext z
    rw [complexJacobian_conj, abs_neg, abs_one, Real.one_rpow]
  have hfun2 : (fun z : ℂ ↦ complexJacobian conj z) = fun _ ↦ (-1 : ℝ) :=
    funext complexJacobian_conj
  rw [hfun1, hfun2, setIntegral_const, setIntegral_const, volume_real_axisSquare] at hbound
  norm_num at hbound
  linarith

private lemma ae_rpow_planarWirtingerDeriv_le_of_isCompactBeltramiSolution
    {k p : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ} (hρ : IsCompactBeltramiSolution k μ ρ) (hp_pos : 0 < p) :
    ∀ᵐ z : ℂ ∂volume,
      ‖planarWirtingerDeriv ρ z‖ ^ (2 * p) ≤
        ((1 - k ^ 2) ^ p)⁻¹ * |complexJacobian ρ z| ^ p := by
  have hk : IsBeltramiCoeff k := hρ.isCompactBeltramiCoeff.isBeltramiCoeff
  have h1mk2_pos : 0 < 1 - k ^ 2 := by nlinarith [hk.nonneg, hk.lt_one]
  have hJpos : ∀ᵐ z : ℂ ∂volume, 0 < complexJacobian ρ z := by
    simpa only [Measure.restrict_univ] using hρ.isQuasiconformalHomeomorphOn.ae_complexJacobian_pos
  filter_upwards [hρ.ae_planarWirtingerDerivBar_eq, hρ.isCompactBeltramiCoeff.ae_norm_le, hJpos]
    with z hbel hμ hJp
  have hbar_le : ‖planarWirtingerDerivBar ρ z‖ ≤ k * ‖planarWirtingerDeriv ρ z‖ := by
    rw [hbel, norm_mul]
    exact mul_le_mul_of_nonneg_right hμ (norm_nonneg _)
  have hbar_sq : ‖planarWirtingerDerivBar ρ z‖ ^ 2 ≤ k ^ 2 * ‖planarWirtingerDeriv ρ z‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hbar_le 2).trans_eq (mul_pow _ _ 2)
  have hJ_ge : (1 - k ^ 2) * ‖planarWirtingerDeriv ρ z‖ ^ 2 ≤ |complexJacobian ρ z| := by
    rw [abs_of_pos hJp, complexJacobian_apply]
    linarith
  have hrpow := Real.rpow_le_rpow (by positivity) hJ_ge hp_pos.le
  rw [Real.mul_rpow h1mk2_pos.le (sq_nonneg _), ← Real.rpow_natCast ‖planarWirtingerDeriv ρ z‖ 2,
    ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat] at hrpow
  exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos h1mk2_pos p)).mpr hrpow

/-- Local $L^{2p}$ integrability of `‖planarWirtingerDeriv ρ z‖ ^ (2 * p)` on every
axis-parallel planar square `axisSquare z₀ ℓ` for any compactly supported `k`-Beltrami solution
`ρ` satisfying `SatisfiesGehringReverseHolder p C_G ρ Set.univ`. -/
theorem integrableOn_rpow_planarWirtingerDeriv_of_satisfiesGehringReverseHolder
    {k p C_G : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ} (hρ : IsCompactBeltramiSolution k μ ρ)
    (hG : SatisfiesGehringReverseHolder p C_G ρ Set.univ) (z₀ : ℂ) (ℓ : ℝ) :
    IntegrableOn (fun z : ℂ ↦ ‖planarWirtingerDeriv ρ z‖ ^ (2 * p))
      (axisSquare z₀ ℓ) volume := by
  by_cases hℓ : 0 < ℓ
  · have hae_p :=
      ae_rpow_planarWirtingerDeriv_le_of_isCompactBeltramiSolution hρ (zero_lt_one.trans hG.1)
    have hJ_int := (hG.2.2 z₀ ℓ hℓ (Set.subset_univ _)).1
    have hmeas : Measurable (fun z : ℂ ↦ ‖planarWirtingerDeriv ρ z‖ ^ (2 * p)) :=
      (continuous_norm.measurable.comp (measurable_planarWirtingerDeriv ρ)).pow_const (2 * p)
    refine (hJ_int.const_mul (((1 - k ^ 2) ^ p)⁻¹)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae hae_p] with z hz
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  · push Not at hℓ
    have hnull : volume (axisSquare z₀ ℓ) = 0 := by
      rw [volume_axisSquare, max_eq_right hℓ]
      simp
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr hnull]
    exact integrable_zero_measure

/-- Quantitative reverse Hölder $L^{2p}$ Wirtinger derivative estimate on squares: if `ρ` is a
compactly supported `k`-Beltrami solution satisfying `SatisfiesGehringReverseHolder p C_G ρ univ`,
`0 < ℓ`, and `∫ z in axisSquare z₀ ℓ, complexJacobian ρ z ≤ volume.real (ρ '' axisSquare z₀ ℓ)`,
then
`(∫ z in axisSquare z₀ ℓ, ‖planarWirtingerDeriv ρ z‖ ^ (2 * p)) ^ (1 / (2 * p)) ≤
  (1 - k ^ 2) ^ (-(1 / 2 : ℝ)) * C_G ^ (1 / 2 : ℝ) * ℓ ^ (1 / p - 1) *
    (volume.real (ρ '' axisSquare z₀ ℓ)) ^ (1 / 2 : ℝ)`. -/
theorem rpow_integral_planarWirtingerDeriv_le_of_satisfiesGehringReverseHolder
    {k p C_G : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ} (hρ : IsCompactBeltramiSolution k μ ρ)
    (hG : SatisfiesGehringReverseHolder p C_G ρ Set.univ) {z₀ : ℂ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (harea : ∫ z in axisSquare z₀ ℓ, complexJacobian ρ z ≤ volume.real (ρ '' axisSquare z₀ ℓ)) :
    (∫ z in axisSquare z₀ ℓ, ‖planarWirtingerDeriv ρ z‖ ^ (2 * p)) ^ (1 / (2 * p)) ≤
      (1 - k ^ 2) ^ (-(1 / 2 : ℝ)) * C_G ^ (1 / 2 : ℝ) * ℓ ^ (1 / p - 1) *
        (volume.real (ρ '' axisSquare z₀ ℓ)) ^ (1 / 2 : ℝ) := by
  have hk : IsBeltramiCoeff k := hρ.isCompactBeltramiCoeff.isBeltramiCoeff
  have h1mk2_pos : 0 < 1 - k ^ 2 := by nlinarith [hk.nonneg, hk.lt_one]
  have hp_pos : 0 < p := zero_lt_one.trans hG.1
  have hCG_pos : 0 < C_G := hG.2.1
  have hae_p := ae_rpow_planarWirtingerDeriv_le_of_isCompactBeltramiSolution hρ hp_pos
  obtain ⟨hJ_int, hG_bound⟩ := hG.2.2 z₀ ℓ hℓ (Set.subset_univ _)
  have hint_w :=
    integrableOn_rpow_planarWirtingerDeriv_of_satisfiesGehringReverseHolder hρ hG z₀ ℓ
  have hint_le : ∫ z in axisSquare z₀ ℓ, ‖planarWirtingerDeriv ρ z‖ ^ (2 * p) ≤
      ((1 - k ^ 2) ^ p)⁻¹ * ∫ z in axisSquare z₀ ℓ, |complexJacobian ρ z| ^ p := by
    rw [← integral_const_mul]
    exact integral_mono_ae hint_w (hJ_int.const_mul _) (ae_restrict_of_ae hae_p)
  have hI_w_nn : 0 ≤ ∫ z in axisSquare z₀ ℓ, ‖planarWirtingerDeriv ρ z‖ ^ (2 * p) :=
    setIntegral_nonneg (isClosed_axisSquare z₀ ℓ).measurableSet
      fun z _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hI_Jp_nn : 0 ≤ ∫ z in axisSquare z₀ ℓ, |complexJacobian ρ z| ^ p :=
    setIntegral_nonneg (isClosed_axisSquare z₀ ℓ).measurableSet
      fun z _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hℓ2_pos : 0 < ℓ ^ 2 := sq_pos_of_pos hℓ
  have hvol_nn : 0 ≤ volume.real (ρ '' axisSquare z₀ ℓ) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_nonneg
  have hJp_avg : (∫ z in axisSquare z₀ ℓ, |complexJacobian ρ z| ^ p) ^ (1 / p) ≤
      C_G * ℓ ^ (2 / p - 2) * volume.real (ρ '' axisSquare z₀ ℓ) := by
    have h1 : ((ℓ ^ 2)⁻¹ * ∫ z in axisSquare z₀ ℓ, |complexJacobian ρ z| ^ p) ^ (1 / p) =
        ℓ ^ (-(2 / p)) * (∫ z in axisSquare z₀ ℓ, |complexJacobian ρ z| ^ p) ^ (1 / p) := by
      rw [Real.mul_rpow (inv_nonneg.mpr hℓ2_pos.le) hI_Jp_nn, Real.inv_rpow hℓ2_pos.le,
        ← Real.rpow_natCast ℓ 2, ← Real.rpow_mul hℓ.le, ← Real.rpow_neg hℓ.le, Nat.cast_ofNat]
      congr 1
      exact congrArg (ℓ ^ ·) (by ring)
    have h2 : C_G * ((ℓ ^ 2)⁻¹ * ∫ z in axisSquare z₀ ℓ, complexJacobian ρ z) ≤
        C_G * ((ℓ ^ 2)⁻¹ * volume.real (ρ '' axisSquare z₀ ℓ)) := by gcongr
    have h3 : ℓ ^ (-(2 / p)) * (∫ z in axisSquare z₀ ℓ, |complexJacobian ρ z| ^ p) ^ (1 / p) ≤
        C_G * ((ℓ ^ 2)⁻¹ * volume.real (ρ '' axisSquare z₀ ℓ)) := by linarith [hG_bound]
    have hmul := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hℓ.le (2 / p))
    have hlhs : ℓ ^ (2 / p) * (ℓ ^ (-(2 / p)) *
        (∫ z in axisSquare z₀ ℓ, |complexJacobian ρ z| ^ p) ^ (1 / p)) =
        (∫ z in axisSquare z₀ ℓ, |complexJacobian ρ z| ^ p) ^ (1 / p) := by
      rw [← mul_assoc, ← Real.rpow_add hℓ, add_neg_cancel, Real.rpow_zero, one_mul]
    have hrhs : ℓ ^ (2 / p) * (C_G * ((ℓ ^ 2)⁻¹ * volume.real (ρ '' axisSquare z₀ ℓ))) =
        C_G * ℓ ^ (2 / p - 2) * volume.real (ρ '' axisSquare z₀ ℓ) := by
      have hℓ_pow : ℓ ^ (2 / p) * (ℓ ^ 2)⁻¹ = ℓ ^ (2 / p - 2) := by
        rw [← Real.rpow_natCast ℓ 2, ← Real.rpow_neg hℓ.le, ← Real.rpow_add hℓ]
        rfl
      calc ℓ ^ (2 / p) * (C_G * ((ℓ ^ 2)⁻¹ * volume.real (ρ '' axisSquare z₀ ℓ)))
          = C_G * (ℓ ^ (2 / p) * (ℓ ^ 2)⁻¹) * volume.real (ρ '' axisSquare z₀ ℓ) := by ring
        _ = C_G * ℓ ^ (2 / p - 2) * volume.real (ρ '' axisSquare z₀ ℓ) := by rw [hℓ_pow]
    linarith
  have hstep1 := Real.rpow_le_rpow hI_w_nn hint_le (show 0 ≤ 1 / (2 * p) by positivity)
  have hstep2 : (((1 - k ^ 2) ^ p)⁻¹ * ∫ z in axisSquare z₀ ℓ, |complexJacobian ρ z| ^ p) ^
      (1 / (2 * p)) = (1 - k ^ 2) ^ (-(1 / 2 : ℝ)) *
        ((∫ z in axisSquare z₀ ℓ, |complexJacobian ρ z| ^ p) ^ (1 / p)) ^ (1 / 2 : ℝ) := by
    have hpow_nn : 0 ≤ (1 - k ^ 2) ^ p := Real.rpow_nonneg h1mk2_pos.le p
    have hinv_eq : ((1 - k ^ 2) ^ p)⁻¹ ^ (1 / (2 * p)) = (1 - k ^ 2) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.inv_rpow hpow_nn, ← Real.rpow_mul h1mk2_pos.le, ← Real.rpow_neg h1mk2_pos.le]
      congr 1
      field_simp [hp_pos.ne']
    have hint_eq : (∫ z in axisSquare z₀ ℓ, |complexJacobian ρ z| ^ p) ^ (1 / (2 * p)) =
        ((∫ z in axisSquare z₀ ℓ, |complexJacobian ρ z| ^ p) ^ (1 / p)) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul hI_Jp_nn]
      congr 1
      field_simp [hp_pos.ne']
    rw [Real.mul_rpow (inv_nonneg.mpr hpow_nn) hI_Jp_nn, hinv_eq, hint_eq]
  have hstep3 :=
    Real.rpow_le_rpow (Real.rpow_nonneg hI_Jp_nn _) hJp_avg (show 0 ≤ (1 / 2 : ℝ) by positivity)
  have hstep4 : (C_G * ℓ ^ (2 / p - 2) * volume.real (ρ '' axisSquare z₀ ℓ)) ^ (1 / 2 : ℝ) =
      C_G ^ (1 / 2 : ℝ) * ℓ ^ (1 / p - 1) *
        (volume.real (ρ '' axisSquare z₀ ℓ)) ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (mul_nonneg hCG_pos.le (Real.rpow_nonneg hℓ.le _)) hvol_nn,
      Real.mul_rpow hCG_pos.le (Real.rpow_nonneg hℓ.le _), ← Real.rpow_mul hℓ.le]
    congr 1
    congr 1
    exact congrArg (ℓ ^ ·) (by ring)
  calc (∫ z in axisSquare z₀ ℓ, ‖planarWirtingerDeriv ρ z‖ ^ (2 * p)) ^ (1 / (2 * p))
      ≤ (((1 - k ^ 2) ^ p)⁻¹ * ∫ z in axisSquare z₀ ℓ, |complexJacobian ρ z| ^ p) ^
          (1 / (2 * p)) := hstep1
    _ = (1 - k ^ 2) ^ (-(1 / 2 : ℝ)) *
          ((∫ z in axisSquare z₀ ℓ, |complexJacobian ρ z| ^ p) ^ (1 / p)) ^ (1 / 2 : ℝ) := hstep2
    _ ≤ (1 - k ^ 2) ^ (-(1 / 2 : ℝ)) *
          (C_G * ℓ ^ (2 / p - 2) * volume.real (ρ '' axisSquare z₀ ℓ)) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hstep3 (Real.rpow_nonneg h1mk2_pos.le _)
    _ = (1 - k ^ 2) ^ (-(1 / 2 : ℝ)) * C_G ^ (1 / 2 : ℝ) * ℓ ^ (1 / p - 1) *
          (volume.real (ρ '' axisSquare z₀ ℓ)) ^ (1 / 2 : ℝ) := by
        rw [hstep4, ← mul_assoc, ← mul_assoc]

end PaperLib.Complex
