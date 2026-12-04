/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.EdgeTraceExpansion

/-!
# Uniform Polynomial-in-`y⁻¹` Error Collapse for the Edge Expansion

This file collapses each finite-sample error bound from `SilversteinApprox`,
`ResolventQuadMoments`, `TwoResolventTrace`, `EdgeKurtosis`, and `EdgeTraceExpansion` into a
uniform dimension-independent bound of the form `C * n ^ (-α) * (Zmax / z.im) ^ M` depending only
on macroscopic constants `(cMax, u, M₄, CK, cJ, Zmax)`.

## Main results

* `ProbabilityTheory.betaErrSq_collapse`: uniform `O(n⁻¹ (Zmax / y)¹⁴)` bound on `betaErrSq`.
* `ProbabilityTheory.delta1_collapse`: uniform `O(n⁻¹/² (Zmax / y)⁹)` bound on `‖Δ₁‖`.
* `ProbabilityTheory.edgeTraceErr_collapse`: uniform `O(n⁻¹/³ (Zmax / y)²⁴)` bound on
  `edgeTraceErr`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace ProbabilityTheory

private lemma nat_rpow_le_of_le {n : ℕ} (hn : 0 < n) {a b : ℝ} (hab : a ≤ b) :
    (n : ℝ) ^ a ≤ (n : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) hab

private lemma one_le_s_of_norm_le {Zmax : ℝ} {z : ℂ} (hz : 0 < z.im) (hZ : ‖z‖ ≤ Zmax) :
    1 ≤ Zmax / z.im := by
  have him : z.im ≤ Zmax := (le_abs_self z.im).trans ((Complex.abs_im_le_norm z).trans hZ)
  exact (one_le_div hz).mpr him

private lemma sqrt_inv_nat {n : ℕ} (hn : 0 < n) :
    √((n : ℝ)⁻¹) = (n : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.sqrt_eq_rpow, Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le]
  norm_num

private lemma inv_nat_le_rpow_neg_half {n : ℕ} (hn : 0 < n) :
    (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(1 : ℝ) / 2) := by
  rw [← Real.rpow_neg_one]
  exact nat_rpow_le_of_le hn (by norm_num)

private lemma rpow_neg_half_le_neg_third {n : ℕ} (hn : 0 < n) :
    (n : ℝ) ^ (-(1 : ℝ) / 2) ≤ (n : ℝ) ^ (-(1 : ℝ) / 3) :=
  nat_rpow_le_of_le hn (by norm_num)

private lemma p_sqrt_collapse {p n : ℕ} (hn : 0 < n) {cMax M₄ X : ℝ}
    (hc : 0 ≤ cMax) (hM4 : 0 ≤ M₄) (hpn : (p : ℝ) / (n : ℝ) ≤ cMax) (hX : 0 ≤ X) :
    √(2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) * X ^ 2) / (n : ℝ) ≤
      √(2 * (2 * M₄ * cMax + cMax ^ 2)) * X := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hX, mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ hX
  rw [div_le_iff₀ hn_pos, ← Real.sqrt_sq hn_pos.le, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  have hp_le : (p : ℝ) ≤ cMax * (n : ℝ) := (div_le_iff₀ hn_pos).mp hpn
  have hp_sq : (p : ℝ) ^ 2 ≤ cMax ^ 2 * (n : ℝ) ^ 2 := by
    calc (p : ℝ) ^ 2 ≤ (cMax * (n : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hp_le 2
      _ = cMax ^ 2 * (n : ℝ) ^ 2 := by ring
  have hp_n2 : (p : ℝ) ≤ cMax * (n : ℝ) ^ 2 := by nlinarith
  nlinarith

private lemma bracket_collapse {p n : ℕ} {cMax u Zmax aNorm : ℝ}
    (_hc : 0 ≤ cMax) (_hu : 0 ≤ u) (hZ : 0 < Zmax) (ha0 : 0 ≤ aNorm) (hau : aNorm ≤ u)
    (hpn : (p : ℝ) / (n : ℝ) ≤ cMax) {z : ℂ} (hz : 0 < z.im) (hz_bd : ‖z‖ ≤ Zmax) :
    1 + ((p : ℝ) / (n : ℝ)) ^ 2 * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2 ≤
      (1 + cMax ^ 2 * u ^ 2 * Zmax⁻¹ ^ 2) * (Zmax / z.im) ^ 4 := by
  set s : ℝ := Zmax / z.im
  have hs : 1 ≤ s := one_le_s_of_norm_le hz hz_bd
  have hBb : ‖z‖ / z.im ≤ s := div_le_div_of_nonneg_right hz_bd hz.le
  have hyinv : z.im⁻¹ = Zmax⁻¹ * s := by dsimp only [s]; field_simp [hZ.ne', hz.ne']
  have h1s4 : (1 : ℝ) ≤ s ^ 4 := one_le_pow₀ hs
  rw [div_eq_mul_inv _ (z.im ^ 2), ← inv_pow z.im 2, hyinv, mul_pow Zmax⁻¹ s 2]
  calc 1 + ((p : ℝ) / (n : ℝ)) ^ 2 * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 * (Zmax⁻¹ ^ 2 * s ^ 2)
      ≤ s ^ 4 + cMax ^ 2 * u ^ 2 * s ^ 2 * (Zmax⁻¹ ^ 2 * s ^ 2) := by gcongr
    _ = (1 + cMax ^ 2 * u ^ 2 * Zmax⁻¹ ^ 2) * s ^ 4 := by ring

/-- Uniform polynomial-in-`(Zmax / y)` collapse of `betaErrSq`. -/
theorem betaErrSq_collapse {cMax u M₄ Zmax : ℝ}
    (hc : 0 ≤ cMax) (hu : 0 ≤ u) (hM4 : 0 ≤ M₄) (hZ : 0 < Zmax) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p n : ℕ}, 0 < n → ∀ {aNorm : ℝ}, 0 ≤ aNorm → aNorm ≤ u →
      (p : ℝ) / (n : ℝ) ≤ cMax → ∀ {z : ℂ}, 0 < z.im → ‖z‖ ≤ Zmax →
      betaErrSq p n M₄ aNorm z ≤ C * (n : ℝ)⁻¹ * (Zmax / z.im) ^ 14 := by
  let Z1 := Zmax⁻¹
  let C : ℝ := 3 * (2 * M₄ * cMax * u ^ 2 * Z1 ^ 2 + u ^ 2 * Z1 ^ 2 +
    4 * M₄ * cMax * u ^ 4 * (1 + cMax ^ 2 * u ^ 2 * Z1 ^ 2) * Z1 ^ 4)
  refine ⟨C, by positivity, fun {p n} hn {aNorm} ha0 hau hpn {z} hz hz_bd ↦ ?_⟩
  set s : ℝ := Zmax / z.im
  have hs : 1 ≤ s := one_le_s_of_norm_le hz hz_bd
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hBb : ‖z‖ / z.im ≤ s := div_le_div_of_nonneg_right hz_bd hz.le
  have hyinv : z.im⁻¹ = Z1 * s := by dsimp only [Z1, s]; field_simp [hZ.ne', hz.ne']
  have hn2_le : ((n : ℝ) ^ 2)⁻¹ ≤ (n : ℝ)⁻¹ := by
    rw [inv_le_inv₀ (sq_pos_of_pos hn_pos) hn_pos]; nlinarith
  have ht1 : 2 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 / ((n : ℝ) * z.im ^ 2) ≤
      (2 * M₄ * cMax * u ^ 2 * Z1 ^ 2) * (n : ℝ)⁻¹ * s ^ 10 := by
    rw [div_eq_mul_inv _ ((n : ℝ) * z.im ^ 2), mul_inv, ← inv_pow z.im 2, hyinv, mul_pow Z1 s 2]
    have hs2 : s ^ 2 ≤ s ^ 10 := pow_le_pow_right₀ hs (by norm_num)
    calc 2 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 * ((n : ℝ)⁻¹ * (Z1 ^ 2 * s ^ 2))
        ≤ 2 * M₄ * cMax * u ^ 2 * ((n : ℝ)⁻¹ * (Z1 ^ 2 * s ^ 10)) := by gcongr
      _ = (2 * M₄ * cMax * u ^ 2 * Z1 ^ 2) * (n : ℝ)⁻¹ * s ^ 10 := by ring
  have ht2 : aNorm ^ 2 / ((n : ℝ) ^ 2 * z.im ^ 2) ≤ (u ^ 2 * Z1 ^ 2) * (n : ℝ)⁻¹ * s ^ 10 := by
    rw [div_eq_mul_inv _ ((n : ℝ) ^ 2 * z.im ^ 2), mul_inv, ← inv_pow z.im 2, hyinv, mul_pow Z1 s 2]
    have hs2 : s ^ 2 ≤ s ^ 10 := pow_le_pow_right₀ hs (by norm_num)
    calc aNorm ^ 2 * (((n : ℝ) ^ 2)⁻¹ * (Z1 ^ 2 * s ^ 2))
        ≤ u ^ 2 * ((n : ℝ)⁻¹ * (Z1 ^ 2 * s ^ 10)) := by gcongr
      _ = (u ^ 2 * Z1 ^ 2) * (n : ℝ)⁻¹ * s ^ 10 := by ring
  have ht3 : 4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 4 * (‖z‖ / z.im) ^ 2 *
      (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
      ((n : ℝ) ^ 2 * z.im ^ 4) ≤
      (4 * M₄ * cMax * u ^ 4 * (1 + cMax ^ 2 * u ^ 2 * Z1 ^ 2) * Z1 ^ 4) *
        (n : ℝ)⁻¹ * s ^ 10 := by
    have hbr := bracket_collapse hc hu hZ ha0 hau hpn hz hz_bd
    rw [div_eq_mul_inv _ ((n : ℝ) ^ 2 * z.im ^ 4), mul_inv, ← inv_pow z.im 4, hyinv, mul_pow Z1 s 4]
    calc 4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 4 * (‖z‖ / z.im) ^ 2 *
          (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) *
          (((n : ℝ) ^ 2)⁻¹ * (Z1 ^ 4 * s ^ 4))
        ≤ 4 * M₄ * cMax * u ^ 4 * s ^ 2 * ((1 + cMax ^ 2 * u ^ 2 * Z1 ^ 2) * s ^ 4) *
            ((n : ℝ)⁻¹ * (Z1 ^ 4 * s ^ 4)) := by gcongr
      _ = (4 * M₄ * cMax * u ^ 4 * (1 + cMax ^ 2 * u ^ 2 * Z1 ^ 2) * Z1 ^ 4) *
            (n : ℝ)⁻¹ * s ^ 10 := by ring
  rw [betaErrSq_def]
  calc 3 * (‖z‖ / z.im) ^ 4 * _
      ≤ 3 * s ^ 4 *
          ((2 * M₄ * cMax * u ^ 2 * Z1 ^ 2) * (n : ℝ)⁻¹ * s ^ 10 +
           (u ^ 2 * Z1 ^ 2) * (n : ℝ)⁻¹ * s ^ 10 +
           (4 * M₄ * cMax * u ^ 4 * (1 + cMax ^ 2 * u ^ 2 * Z1 ^ 2) * Z1 ^ 4) *
             (n : ℝ)⁻¹ * s ^ 10) := by gcongr
    _ = C * (n : ℝ)⁻¹ * s ^ 14 := by dsimp only [C]; ring

private lemma sqrt_betaErrSq_le {Cb : ℝ} (hCb_nn : 0 ≤ Cb) {p n : ℕ} (hn : 0 < n)
    {M₄ aNorm Zmax : ℝ} {z : ℂ} (hz : 0 < z.im) (hz_bd : ‖z‖ ≤ Zmax)
    (h : betaErrSq p n M₄ aNorm z ≤ Cb * (n : ℝ)⁻¹ * (Zmax / z.im) ^ 14) :
    √(betaErrSq p n M₄ aNorm z) ≤ √Cb * (n : ℝ) ^ (-(1 : ℝ) / 2) * (Zmax / z.im) ^ 7 := by
  set s : ℝ := Zmax / z.im
  have hs : 1 ≤ s := one_le_s_of_norm_le hz hz_bd
  calc √(betaErrSq p n M₄ aNorm z)
      ≤ √(Cb * (n : ℝ)⁻¹ * s ^ 14) := Real.sqrt_le_sqrt h
    _ = √Cb * √((n : ℝ)⁻¹) * √((s ^ 7) ^ 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hCb_nn, show s ^ 14 = (s ^ 7) ^ 2 by ring]
    _ = √Cb * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 7 := by
        rw [sqrt_inv_nat hn, Real.sqrt_sq (by positivity)]

/-- Uniform polynomial-in-`(Zmax / y)` collapse of the trace-bias term `‖Δ₁‖`. -/
theorem delta1_collapse {cMax u M₄ Zmax : ℝ}
    (hc : 0 ≤ cMax) (hu : 0 ≤ u) (hM4 : 0 ≤ M₄) (hZ : 0 < Zmax) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {p n : ℕ}, 0 < n → ∀ {K : ℝ} {A : Matrix (Fin p) (Fin p) ℝ}, A.PosSemidef →
      ‖A‖ ≤ u → (p : ℝ) / (n : ℝ) ≤ cMax →
      ∀ {W : Ω → Matrix (Fin p) (Fin n) ℝ}, IsBoundedStandardizedArray W P K M₄ →
      ∀ {z : ℂ}, 0 < z.im → ‖z‖ ≤ Zmax →
      ‖((n : ℂ)⁻¹) * ∫ ω,
        (ofRealMat A * (anisotropicResolvent A (W ω) z - detResolvent P A W z)).trace ∂P‖ ≤
        C * (n : ℝ) ^ (-(1 : ℝ) / 2) * (Zmax / z.im) ^ 9 := by
  obtain ⟨Cb, hCb_nn, hCb⟩ := betaErrSq_collapse hc hu hM4 hZ
  let Z1 := Zmax⁻¹
  let C : ℝ := u ^ 2 * Z1 ^ 2 +
    √Cb * √(4 * M₄ * cMax * u ^ 4 * Z1 ^ 4 + 2 * (cMax * u ^ 2 * Z1 ^ 2) ^ 2)
  refine ⟨C, by positivity, fun {Ω} _ {P} _ {p n} hn {K} {A} hA hAu hpn {W} hW {z} hz hz_bd ↦ ?_⟩
  set s : ℝ := Zmax / z.im
  have hs : 1 ≤ s := one_le_s_of_norm_le hz hz_bd
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hBb : ‖z‖ / z.im ≤ s := div_le_div_of_nonneg_right hz_bd hz.le
  have hyinv : z.im⁻¹ = Z1 * s := by dsimp only [Z1, s]; field_simp [hZ.ne', hz.ne']
  have hA_op : ‖ofRealMat A‖ ≤ u := (l2_opNorm_ofRealMat_le A).trans hAu
  have h1 := norm_integral_trace_mul_sub_detResolvent_le hn hA hW (ofRealMat A) hz
  have hnr_inv := inv_nat_le_rpow_neg_half hn
  have hbeta := sqrt_betaErrSq_le hCb_nn hn hz hz_bd (hCb hn (norm_nonneg A) hAu hpn hz hz_bd)
  have hfac1 : (‖z‖ / z.im) * ‖A‖ * ‖ofRealMat A‖ / ((n : ℝ) * z.im ^ 2) ≤
      (u ^ 2 * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 9 := by
    rw [div_eq_mul_inv _ ((n : ℝ) * z.im ^ 2), mul_inv, ← inv_pow z.im 2, hyinv, mul_pow Z1 s 2]
    have hs3 : s ^ 3 ≤ s ^ 9 := pow_le_pow_right₀ hs (by norm_num)
    calc (‖z‖ / z.im) * ‖A‖ * ‖ofRealMat A‖ * ((n : ℝ)⁻¹ * (Z1 ^ 2 * s ^ 2))
        ≤ s * u * u * ((n : ℝ) ^ (-(1 : ℝ) / 2) * (Z1 ^ 2 * s ^ 2)) := by gcongr
      _ = (u ^ 2 * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 3 := by ring
      _ ≤ (u ^ 2 * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 9 := by gcongr
  have hfac2 : √(4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * ‖ofRealMat A‖ ^ 2 /
        ((n : ℝ) * z.im ^ 4) +
      2 * (((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖ofRealMat A‖ / z.im ^ 2) ^ 2) ≤
      √(4 * M₄ * cMax * u ^ 4 * Z1 ^ 4 + 2 * (cMax * u ^ 2 * Z1 ^ 2) ^ 2) * s ^ 2 := by
    have hin : 4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * ‖ofRealMat A‖ ^ 2 /
          ((n : ℝ) * z.im ^ 4) +
        2 * (((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖ofRealMat A‖ / z.im ^ 2) ^ 2 ≤
        (4 * M₄ * cMax * u ^ 4 * Z1 ^ 4 + 2 * (cMax * u ^ 2 * Z1 ^ 2) ^ 2) * (s ^ 2) ^ 2 := by
      have hninv1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
      rw [div_eq_mul_inv _ ((n : ℝ) * z.im ^ 4), mul_inv, ← inv_pow z.im 4,
        div_eq_mul_inv _ (z.im ^ 2), ← inv_pow z.im 2, hyinv, mul_pow Z1 s 4, mul_pow Z1 s 2]
      calc 4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * ‖ofRealMat A‖ ^ 2 *
              ((n : ℝ)⁻¹ * (Z1 ^ 4 * s ^ 4)) +
            2 * (((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖ofRealMat A‖ * (Z1 ^ 2 * s ^ 2)) ^ 2
          ≤ 4 * M₄ * cMax * u ^ 2 * u ^ 2 * (1 * (Z1 ^ 4 * s ^ 4)) +
            2 * (cMax * u * u * (Z1 ^ 2 * s ^ 2)) ^ 2 := by gcongr
        _ = (4 * M₄ * cMax * u ^ 4 * Z1 ^ 4 + 2 * (cMax * u ^ 2 * Z1 ^ 2) ^ 2) * (s ^ 2) ^ 2 := by
            ring
    calc _ ≤ √((4 * M₄ * cMax * u ^ 4 * Z1 ^ 4 + 2 * (cMax * u ^ 2 * Z1 ^ 2) ^ 2) *
              (s ^ 2) ^ 2) := Real.sqrt_le_sqrt hin
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  calc _ ≤ (‖z‖ / z.im) * ‖A‖ * ‖ofRealMat A‖ / ((n : ℝ) * z.im ^ 2) +
          √(betaErrSq p n M₄ ‖A‖ z) * _ := h1
    _ ≤ (u ^ 2 * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 9 +
        (√Cb * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 7) *
          (√(4 * M₄ * cMax * u ^ 4 * Z1 ^ 4 + 2 * (cMax * u ^ 2 * Z1 ^ 2) ^ 2) * s ^ 2) :=
        add_le_add hfac1 (mul_le_mul hbeta hfac2 (Real.sqrt_nonneg _) (by positivity))
    _ = C * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 9 := by dsimp only [C]; ring

/-- Uniform polynomial-in-`(Zmax / y)` collapse of `quadTraceErrSq`. -/
theorem quadTraceErrSq_collapse {cMax u M₄ Zmax Cc : ℝ}
    (hc : 0 ≤ cMax) (hu : 0 ≤ u) (hM4 : 0 ≤ M₄) (hZ : 0 < Zmax) (hCc : 0 ≤ Cc) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p n : ℕ}, 0 < n → ∀ {aNorm cNorm : ℝ},
      0 ≤ aNorm → aNorm ≤ u → (p : ℝ) / (n : ℝ) ≤ cMax →
      ∀ {z : ℂ}, 0 < z.im → ‖z‖ ≤ Zmax →
      0 ≤ cNorm → cNorm ≤ Cc * (Zmax / z.im) →
      quadTraceErrSq p n M₄ aNorm cNorm z ≤ C * (n : ℝ)⁻¹ * (Zmax / z.im) ^ 20 := by
  obtain ⟨Cb, hCb_nn, hCb⟩ := betaErrSq_collapse hc hu hM4 hZ
  let Z1 := Zmax⁻¹
  let A4 := Cc * u ^ 2 * Z1 ^ 2 +
    √Cb * √(4 * M₄ * cMax * u ^ 4 * Cc ^ 2 * Z1 ^ 4 + 2 * (cMax * u ^ 2 * Cc * Z1 ^ 2) ^ 2)
  let C : ℝ := 4 * (2 * M₄ * cMax * u ^ 2 * Cc ^ 2 * Z1 ^ 2 + Cc ^ 2 * u ^ 2 * Z1 ^ 2 +
    4 * M₄ * cMax * u ^ 4 * Cc ^ 2 * (1 + cMax ^ 2 * u ^ 2 * Z1 ^ 2) * Z1 ^ 4 + A4 ^ 2)
  refine ⟨C, by positivity, fun {p n} hn {aNorm cNorm} ha0 hau hpn {z} hz hz_bd hc0 hcc ↦ ?_⟩
  set s : ℝ := Zmax / z.im
  have hs : 1 ≤ s := one_le_s_of_norm_le hz hz_bd
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hBb : ‖z‖ / z.im ≤ s := div_le_div_of_nonneg_right hz_bd hz.le
  have hyinv : z.im⁻¹ = Z1 * s := by dsimp only [Z1, s]; field_simp [hZ.ne', hz.ne']
  have hn2_le : ((n : ℝ) ^ 2)⁻¹ ≤ (n : ℝ)⁻¹ := by
    rw [inv_le_inv₀ (sq_pos_of_pos hn_pos) hn_pos]; nlinarith
  have hnr_inv := inv_nat_le_rpow_neg_half hn
  have hsqrt_n := sqrt_inv_nat hn
  have hbeta := sqrt_betaErrSq_le hCb_nn hn hz hz_bd (hCb hn ha0 hau hpn hz hz_bd)
  have ht1 : 2 * M₄ * (p : ℝ) * (aNorm * (cNorm / z.im)) ^ 2 / (n : ℝ) ^ 2 ≤
      (2 * M₄ * cMax * u ^ 2 * Cc ^ 2 * Z1 ^ 2) * (n : ℝ)⁻¹ * s ^ 20 := by
    have hrew : 2 * M₄ * (p : ℝ) * (aNorm * (cNorm / z.im)) ^ 2 / (n : ℝ) ^ 2 =
        2 * M₄ * ((p : ℝ) / (n : ℝ)) * (n : ℝ)⁻¹ * (aNorm * (cNorm * (Z1 * s))) ^ 2 := by
      rw [div_eq_mul_inv cNorm, hyinv]; field_simp [hn_pos.ne']
    have hs4 : s ^ 4 ≤ s ^ 20 := pow_le_pow_right₀ hs (by norm_num)
    rw [hrew]
    calc 2 * M₄ * ((p : ℝ) / (n : ℝ)) * (n : ℝ)⁻¹ * (aNorm * (cNorm * (Z1 * s))) ^ 2
        ≤ 2 * M₄ * cMax * (n : ℝ)⁻¹ * (u * (Cc * s * (Z1 * s))) ^ 2 := by gcongr
      _ = (2 * M₄ * cMax * u ^ 2 * Cc ^ 2 * Z1 ^ 2) * (n : ℝ)⁻¹ * s ^ 4 := by ring
      _ ≤ (2 * M₄ * cMax * u ^ 2 * Cc ^ 2 * Z1 ^ 2) * (n : ℝ)⁻¹ * s ^ 20 := by gcongr
  have ht2 : (cNorm * aNorm / ((n : ℝ) * z.im)) ^ 2 ≤
      (Cc ^ 2 * u ^ 2 * Z1 ^ 2) * (n : ℝ)⁻¹ * s ^ 20 := by
    have hrew : (cNorm * aNorm / ((n : ℝ) * z.im)) ^ 2 =
        (cNorm * aNorm * (Z1 * s)) ^ 2 * ((n : ℝ) ^ 2)⁻¹ := by
      rw [div_eq_mul_inv, mul_inv, hyinv]; ring
    have hs4 : s ^ 4 ≤ s ^ 20 := pow_le_pow_right₀ hs (by norm_num)
    rw [hrew]
    calc (cNorm * aNorm * (Z1 * s)) ^ 2 * ((n : ℝ) ^ 2)⁻¹
        ≤ (Cc * s * u * (Z1 * s)) ^ 2 * (n : ℝ)⁻¹ := by gcongr
      _ = (Cc ^ 2 * u ^ 2 * Z1 ^ 2) * (n : ℝ)⁻¹ * s ^ 4 := by ring
      _ ≤ (Cc ^ 2 * u ^ 2 * Z1 ^ 2) * (n : ℝ)⁻¹ * s ^ 20 := by gcongr
  have ht3 : 4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 * (cNorm * aNorm) ^ 2 *
      (‖z‖ / z.im) ^ 2 * (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * aNorm ^ 2 *
        (‖z‖ / z.im) ^ 2 / z.im ^ 2) / ((n : ℝ) ^ 2 * z.im ^ 4) ≤
      (4 * M₄ * cMax * u ^ 4 * Cc ^ 2 * (1 + cMax ^ 2 * u ^ 2 * Z1 ^ 2) * Z1 ^ 4) *
        (n : ℝ)⁻¹ * s ^ 20 := by
    have hbr := bracket_collapse hc hu hZ ha0 hau hpn hz hz_bd
    have hs12 : s ^ 12 ≤ s ^ 20 := pow_le_pow_right₀ hs (by norm_num)
    rw [div_eq_mul_inv _ ((n : ℝ) ^ 2 * z.im ^ 4), mul_inv, ← inv_pow z.im 4, hyinv, mul_pow Z1 s 4]
    calc 4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 * (cNorm * aNorm) ^ 2 * (‖z‖ / z.im) ^ 2 *
          (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) *
          (((n : ℝ) ^ 2)⁻¹ * (Z1 ^ 4 * s ^ 4))
        ≤ 4 * M₄ * cMax * u ^ 2 * (Cc * s * u) ^ 2 * s ^ 2 *
            ((1 + cMax ^ 2 * u ^ 2 * Z1 ^ 2) * s ^ 4) * ((n : ℝ)⁻¹ * (Z1 ^ 4 * s ^ 4)) := by
          gcongr
      _ = (4 * M₄ * cMax * u ^ 4 * Cc ^ 2 * (1 + cMax ^ 2 * u ^ 2 * Z1 ^ 2) * Z1 ^ 4) *
            (n : ℝ)⁻¹ * s ^ 12 := by ring
      _ ≤ (4 * M₄ * cMax * u ^ 4 * Cc ^ 2 * (1 + cMax ^ 2 * u ^ 2 * Z1 ^ 2) * Z1 ^ 4) *
            (n : ℝ)⁻¹ * s ^ 20 := by gcongr
  have ht4_in : (‖z‖ / z.im) * aNorm * (cNorm * aNorm) / ((n : ℝ) * z.im ^ 2) +
      √(betaErrSq p n M₄ aNorm z) *
        √(4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 * (cNorm * aNorm) ^ 2 / ((n : ℝ) * z.im ^ 4) +
          2 * (((p : ℝ) / (n : ℝ)) * aNorm * (cNorm * aNorm) / z.im ^ 2) ^ 2) ≤
      A4 * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 10 := by
    have h4a : (‖z‖ / z.im) * aNorm * (cNorm * aNorm) / ((n : ℝ) * z.im ^ 2) ≤
        (Cc * u ^ 2 * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 10 := by
      have hs4 : s ^ 4 ≤ s ^ 10 := pow_le_pow_right₀ hs (by norm_num)
      rw [div_eq_mul_inv _ ((n : ℝ) * z.im ^ 2), mul_inv, ← inv_pow z.im 2, hyinv, mul_pow Z1 s 2]
      calc (‖z‖ / z.im) * aNorm * (cNorm * aNorm) * ((n : ℝ)⁻¹ * (Z1 ^ 2 * s ^ 2))
          ≤ s * u * (Cc * s * u) * ((n : ℝ) ^ (-(1 : ℝ) / 2) * (Z1 ^ 2 * s ^ 2)) := by gcongr
        _ = (Cc * u ^ 2 * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 4 := by ring
        _ ≤ (Cc * u ^ 2 * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 10 := by gcongr
    have h4b : √(4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 * (cNorm * aNorm) ^ 2 /
          ((n : ℝ) * z.im ^ 4) +
        2 * (((p : ℝ) / (n : ℝ)) * aNorm * (cNorm * aNorm) / z.im ^ 2) ^ 2) ≤
        √(4 * M₄ * cMax * u ^ 4 * Cc ^ 2 * Z1 ^ 4 + 2 * (cMax * u ^ 2 * Cc * Z1 ^ 2) ^ 2) *
          s ^ 3 := by
      have hninv1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
      have hin : 4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 * (cNorm * aNorm) ^ 2 /
            ((n : ℝ) * z.im ^ 4) +
          2 * (((p : ℝ) / (n : ℝ)) * aNorm * (cNorm * aNorm) / z.im ^ 2) ^ 2 ≤
          (4 * M₄ * cMax * u ^ 4 * Cc ^ 2 * Z1 ^ 4 + 2 * (cMax * u ^ 2 * Cc * Z1 ^ 2) ^ 2) *
            (s ^ 3) ^ 2 := by
        rw [div_eq_mul_inv _ ((n : ℝ) * z.im ^ 4), mul_inv, ← inv_pow z.im 4,
          div_eq_mul_inv _ (z.im ^ 2), ← inv_pow z.im 2, hyinv, mul_pow Z1 s 4, mul_pow Z1 s 2]
        calc 4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 * (cNorm * aNorm) ^ 2 *
                ((n : ℝ)⁻¹ * (Z1 ^ 4 * s ^ 4)) +
              2 * (((p : ℝ) / (n : ℝ)) * aNorm * (cNorm * aNorm) * (Z1 ^ 2 * s ^ 2)) ^ 2
            ≤ 4 * M₄ * cMax * u ^ 2 * (Cc * s * u) ^ 2 * (1 * (Z1 ^ 4 * s ^ 4)) +
              2 * (cMax * u * (Cc * s * u) * (Z1 ^ 2 * s ^ 2)) ^ 2 := by gcongr
          _ = (4 * M₄ * cMax * u ^ 4 * Cc ^ 2 * Z1 ^ 4 + 2 * (cMax * u ^ 2 * Cc * Z1 ^ 2) ^ 2) *
                (s ^ 3) ^ 2 := by ring
      calc _ ≤ √((4 * M₄ * cMax * u ^ 4 * Cc ^ 2 * Z1 ^ 4 +
                2 * (cMax * u ^ 2 * Cc * Z1 ^ 2) ^ 2) * (s ^ 3) ^ 2) := Real.sqrt_le_sqrt hin
        _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    calc _ ≤ (Cc * u ^ 2 * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 10 +
            (√Cb * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 7) *
              (√(4 * M₄ * cMax * u ^ 4 * Cc ^ 2 * Z1 ^ 4 +
                2 * (cMax * u ^ 2 * Cc * Z1 ^ 2) ^ 2) * s ^ 3) :=
          add_le_add h4a (mul_le_mul hbeta h4b (Real.sqrt_nonneg _) (by positivity))
      _ = A4 * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 10 := by dsimp only [A4]; ring
  have ht4 : ((‖z‖ / z.im) * aNorm * (cNorm * aNorm) / ((n : ℝ) * z.im ^ 2) +
      √(betaErrSq p n M₄ aNorm z) *
        √(4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 * (cNorm * aNorm) ^ 2 / ((n : ℝ) * z.im ^ 4) +
          2 * (((p : ℝ) / (n : ℝ)) * aNorm * (cNorm * aNorm) / z.im ^ 2) ^ 2)) ^ 2 ≤
      A4 ^ 2 * (n : ℝ)⁻¹ * s ^ 20 := by
    have hsq_n : ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 = (n : ℝ)⁻¹ := by
      rw [← hsqrt_n, Real.sq_sqrt (by positivity)]
    calc _ ≤ (A4 * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 10) ^ 2 :=
          pow_le_pow_left₀ (by positivity) ht4_in 2
      _ = A4 ^ 2 * ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 * s ^ 20 := by ring
      _ = A4 ^ 2 * (n : ℝ)⁻¹ * s ^ 20 := by rw [hsq_n]
  rw [quadTraceErrSq_def]
  calc 4 * _ ≤ 4 * ((2 * M₄ * cMax * u ^ 2 * Cc ^ 2 * Z1 ^ 2) * (n : ℝ)⁻¹ * s ^ 20 +
            (Cc ^ 2 * u ^ 2 * Z1 ^ 2) * (n : ℝ)⁻¹ * s ^ 20 +
            (4 * M₄ * cMax * u ^ 4 * Cc ^ 2 * (1 + cMax ^ 2 * u ^ 2 * Z1 ^ 2) * Z1 ^ 4) *
              (n : ℝ)⁻¹ * s ^ 20 +
            A4 ^ 2 * (n : ℝ)⁻¹ * s ^ 20) := by linarith
    _ = C * (n : ℝ)⁻¹ * s ^ 20 := by dsimp only [C]; ring

/-- Uniform polynomial-in-`(Zmax / y)` collapse of `twoResErr`. -/
theorem twoResErr_collapse {cMax u M₄ Zmax Cm : ℝ}
    (hc : 0 ≤ cMax) (hu : 0 ≤ u) (hM4 : 0 ≤ M₄) (hZ : 0 < Zmax) (hCm : 0 ≤ Cm) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p n : ℕ}, 0 < n → ∀ {aNorm m2Norm : ℝ},
      0 ≤ aNorm → aNorm ≤ u → (p : ℝ) / (n : ℝ) ≤ cMax →
      ∀ {z : ℂ}, 0 < z.im → ‖z‖ ≤ Zmax →
      0 ≤ m2Norm → m2Norm ≤ Cm * (Zmax / z.im) →
      twoResErr p n M₄ aNorm m2Norm z ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 2) * (Zmax / z.im) ^ 13 := by
  obtain ⟨Cb, hCb_nn, hCb⟩ := betaErrSq_collapse hc hu hM4 hZ
  let Z1 := Zmax⁻¹
  obtain ⟨Cq, hCq_nn, hCq⟩ := quadTraceErrSq_collapse hc hu hM4 hZ (show 0 ≤ u * Z1 by positivity)
  let Pfac := √(2 * (2 * M₄ * cMax + cMax ^ 2))
  let C : ℝ := u ^ 2 * Cm * Z1 ^ 3 +
    √Cb * √(4 * M₄ * cMax * u ^ 4 * Cm ^ 2 * Z1 ^ 6 + 2 * (cMax * u ^ 2 * Cm * Z1 ^ 3) ^ 2) +
    2 * u ^ 2 * Cm * Z1 ^ 3 +
    √Cb * Pfac * u ^ 2 * Cm * Z1 ^ 3 +
    Cm * Z1 * √Cq +
    Cm * cMax * u ^ 2 * Z1 ^ 3 * √Cb +
    cMax * u ^ 2 * Z1 ^ 2 * √Cb * Pfac * u * Cm * Z1 ^ 2 +
    2 * cMax * u ^ 3 * Cm * Z1 ^ 4
  refine ⟨C, by positivity, fun {p n} hn {aNorm m2Norm} ha0 hau hpn {z} hz hz_bd hm0 hmm ↦ ?_⟩
  set s : ℝ := Zmax / z.im
  have hs : 1 ≤ s := one_le_s_of_norm_le hz hz_bd
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hninv1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
  have hBb : ‖z‖ / z.im ≤ s := div_le_div_of_nonneg_right hz_bd hz.le
  have hyinv : z.im⁻¹ = Z1 * s := by dsimp only [Z1, s]; field_simp [hZ.ne', hz.ne']
  have hnr_inv := inv_nat_le_rpow_neg_half hn
  have hsqrt_n := sqrt_inv_nat hn
  have hbeta := sqrt_betaErrSq_le hCb_nn hn hz hz_bd (hCb hn ha0 hau hpn hz hz_bd)
  have hE1a : (‖z‖ / z.im) * aNorm * (aNorm * m2Norm / z.im) / ((n : ℝ) * z.im ^ 2) ≤
      (u ^ 2 * Cm * Z1 ^ 3) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 13 := by
    have hs5 : s ^ 5 ≤ s ^ 13 := pow_le_pow_right₀ hs (by norm_num)
    rw [div_eq_mul_inv (aNorm * m2Norm), div_eq_mul_inv _ ((n : ℝ) * z.im ^ 2), mul_inv,
      ← inv_pow z.im 2, hyinv, mul_pow Z1 s 2]
    calc (‖z‖ / z.im) * aNorm * (aNorm * m2Norm * (Z1 * s)) * ((n : ℝ)⁻¹ * (Z1 ^ 2 * s ^ 2))
        ≤ s * u * (u * (Cm * s) * (Z1 * s)) * ((n : ℝ) ^ (-(1 : ℝ) / 2) * (Z1 ^ 2 * s ^ 2)) := by
          gcongr
      _ = (u ^ 2 * Cm * Z1 ^ 3) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 5 := by ring
      _ ≤ (u ^ 2 * Cm * Z1 ^ 3) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 13 := by gcongr
  have hE1b : √(betaErrSq p n M₄ aNorm z) *
      √(4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 * (aNorm * m2Norm / z.im) ^ 2 /
          ((n : ℝ) * z.im ^ 4) +
        2 * (((p : ℝ) / (n : ℝ)) * aNorm * (aNorm * m2Norm / z.im) / z.im ^ 2) ^ 2) ≤
      (√Cb * √(4 * M₄ * cMax * u ^ 4 * Cm ^ 2 * Z1 ^ 6 + 2 * (cMax * u ^ 2 * Cm * Z1 ^ 3) ^ 2)) *
        (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 13 := by
    have hsq : √(4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 * (aNorm * m2Norm / z.im) ^ 2 /
          ((n : ℝ) * z.im ^ 4) +
        2 * (((p : ℝ) / (n : ℝ)) * aNorm * (aNorm * m2Norm / z.im) / z.im ^ 2) ^ 2) ≤
        √(4 * M₄ * cMax * u ^ 4 * Cm ^ 2 * Z1 ^ 6 + 2 * (cMax * u ^ 2 * Cm * Z1 ^ 3) ^ 2) *
          s ^ 4 := by
      have hin : 4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 * (aNorm * m2Norm / z.im) ^ 2 /
            ((n : ℝ) * z.im ^ 4) +
          2 * (((p : ℝ) / (n : ℝ)) * aNorm * (aNorm * m2Norm / z.im) / z.im ^ 2) ^ 2 ≤
          (4 * M₄ * cMax * u ^ 4 * Cm ^ 2 * Z1 ^ 6 + 2 * (cMax * u ^ 2 * Cm * Z1 ^ 3) ^ 2) *
            (s ^ 4) ^ 2 := by
        rw [div_eq_mul_inv (aNorm * m2Norm), div_eq_mul_inv _ ((n : ℝ) * z.im ^ 4), mul_inv,
          ← inv_pow z.im 4, div_eq_mul_inv _ (z.im ^ 2), ← inv_pow z.im 2, hyinv,
          mul_pow Z1 s 4, mul_pow Z1 s 2]
        calc 4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 * (aNorm * m2Norm * (Z1 * s)) ^ 2 *
                ((n : ℝ)⁻¹ * (Z1 ^ 4 * s ^ 4)) +
              2 * (((p : ℝ) / (n : ℝ)) * aNorm * (aNorm * m2Norm * (Z1 * s)) *
                (Z1 ^ 2 * s ^ 2)) ^ 2
            ≤ 4 * M₄ * cMax * u ^ 2 * (u * (Cm * s) * (Z1 * s)) ^ 2 * (1 * (Z1 ^ 4 * s ^ 4)) +
              2 * (cMax * u * (u * (Cm * s) * (Z1 * s)) * (Z1 ^ 2 * s ^ 2)) ^ 2 := by gcongr
          _ = (4 * M₄ * cMax * u ^ 4 * Cm ^ 2 * Z1 ^ 6 + 2 * (cMax * u ^ 2 * Cm * Z1 ^ 3) ^ 2) *
                (s ^ 4) ^ 2 := by ring
      calc _ ≤ √((4 * M₄ * cMax * u ^ 4 * Cm ^ 2 * Z1 ^ 6 +
                2 * (cMax * u ^ 2 * Cm * Z1 ^ 3) ^ 2) * (s ^ 4) ^ 2) := Real.sqrt_le_sqrt hin
        _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hs11 : s ^ 11 ≤ s ^ 13 := pow_le_pow_right₀ hs (by norm_num)
    calc _ ≤ (√Cb * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 7) *
            (√(4 * M₄ * cMax * u ^ 4 * Cm ^ 2 * Z1 ^ 6 + 2 * (cMax * u ^ 2 * Cm * Z1 ^ 3) ^ 2) *
              s ^ 4) := mul_le_mul hbeta hsq (Real.sqrt_nonneg _) (by positivity)
      _ = (√Cb * √(4 * M₄ * cMax * u ^ 4 * Cm ^ 2 * Z1 ^ 6 +
            2 * (cMax * u ^ 2 * Cm * Z1 ^ 3) ^ 2)) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 11 := by ring
      _ ≤ _ := by gcongr
  have hE2 : 2 * (‖z‖ / z.im) * aNorm ^ 2 * m2Norm / ((n : ℝ) * z.im ^ 3) ≤
      (2 * u ^ 2 * Cm * Z1 ^ 3) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 13 := by
    have hs5 : s ^ 5 ≤ s ^ 13 := pow_le_pow_right₀ hs (by norm_num)
    rw [div_eq_mul_inv _ ((n : ℝ) * z.im ^ 3), mul_inv, ← inv_pow z.im 3, hyinv, mul_pow Z1 s 3]
    calc 2 * (‖z‖ / z.im) * aNorm ^ 2 * m2Norm * ((n : ℝ)⁻¹ * (Z1 ^ 3 * s ^ 3))
        ≤ 2 * s * u ^ 2 * (Cm * s) * ((n : ℝ) ^ (-(1 : ℝ) / 2) * (Z1 ^ 3 * s ^ 3)) := by gcongr
      _ = (2 * u ^ 2 * Cm * Z1 ^ 3) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 5 := by ring
      _ ≤ _ := by gcongr
  have hE3 : √(betaErrSq p n M₄ aNorm z) *
      √(2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) * (aNorm * (m2Norm * aNorm / z.im ^ 3)) ^ 2) /
      (n : ℝ) ≤ (√Cb * Pfac * u ^ 2 * Cm * Z1 ^ 3) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 13 := by
    have hs11 : s ^ 11 ≤ s ^ 13 := pow_le_pow_right₀ hs (by norm_num)
    rw [mul_div_assoc]
    have hp3 := p_sqrt_collapse hn hc hM4 hpn
      (show 0 ≤ aNorm * (m2Norm * aNorm / z.im ^ 3) by positivity)
    have hX : aNorm * (m2Norm * aNorm / z.im ^ 3) ≤ u ^ 2 * Cm * Z1 ^ 3 * s ^ 4 := by
      rw [div_eq_mul_inv _ (z.im ^ 3), ← inv_pow z.im 3, hyinv, mul_pow Z1 s 3]
      calc aNorm * (m2Norm * aNorm * (Z1 ^ 3 * s ^ 3))
          ≤ u * (Cm * s * u * (Z1 ^ 3 * s ^ 3)) := by gcongr
        _ = u ^ 2 * Cm * Z1 ^ 3 * s ^ 4 := by ring
    calc _ ≤ (√Cb * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 7) * (Pfac * (u ^ 2 * Cm * Z1 ^ 3 * s ^ 4)) :=
          mul_le_mul hbeta (hp3.trans (by gcongr)) (by positivity) (by positivity)
      _ = (√Cb * Pfac * u ^ 2 * Cm * Z1 ^ 3) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 11 := by ring
      _ ≤ _ := by gcongr
  have hE4 : (m2Norm / z.im) * (‖z‖ / z.im) * √(quadTraceErrSq p n M₄ aNorm (aNorm / z.im) z) ≤
      (Cm * Z1 * √Cq) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 13 := by
    have hc_bd : aNorm / z.im ≤ (u * Z1) * s := by
      rw [div_eq_mul_inv, hyinv]
      calc aNorm * (Z1 * s) ≤ u * (Z1 * s) := by gcongr
        _ = (u * Z1) * s := by ring
    have hq : √(quadTraceErrSq p n M₄ aNorm (aNorm / z.im) z) ≤
        √Cq * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 10 := by
      calc _ ≤ √(Cq * (n : ℝ)⁻¹ * s ^ 20) :=
            Real.sqrt_le_sqrt (hCq hn ha0 hau hpn hz hz_bd (by positivity) hc_bd)
        _ = √Cq * √((n : ℝ)⁻¹) * √((s ^ 10) ^ 2) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hCq_nn,
              show s ^ 20 = (s ^ 10) ^ 2 by ring]
        _ = √Cq * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 10 := by
            rw [hsqrt_n, Real.sqrt_sq (by positivity)]
    rw [div_eq_mul_inv m2Norm, hyinv]
    calc m2Norm * (Z1 * s) * (‖z‖ / z.im) * √(quadTraceErrSq p n M₄ aNorm (aNorm / z.im) z)
        ≤ (Cm * s) * (Z1 * s) * s * (√Cq * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 10) := by gcongr
      _ = (Cm * Z1 * √Cq) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 13 := by ring
  have hE5 : (m2Norm / z.im) * (((p : ℝ) / (n : ℝ)) * aNorm ^ 2 / z.im ^ 2) *
      √(betaErrSq p n M₄ aNorm z) ≤
      (Cm * cMax * u ^ 2 * Z1 ^ 3 * √Cb) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 13 := by
    have hs11 : s ^ 11 ≤ s ^ 13 := pow_le_pow_right₀ hs (by norm_num)
    rw [div_eq_mul_inv m2Norm, div_eq_mul_inv _ (z.im ^ 2), ← inv_pow z.im 2, hyinv, mul_pow Z1 s 2]
    calc m2Norm * (Z1 * s) * (((p : ℝ) / (n : ℝ)) * aNorm ^ 2 * (Z1 ^ 2 * s ^ 2)) *
          √(betaErrSq p n M₄ aNorm z)
        ≤ (Cm * s) * (Z1 * s) * (cMax * u ^ 2 * (Z1 ^ 2 * s ^ 2)) *
            (√Cb * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 7) := by gcongr
      _ = (Cm * cMax * u ^ 2 * Z1 ^ 3 * √Cb) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 11 := by ring
      _ ≤ _ := by gcongr
  have hE6 : (‖z‖ / z.im) * (((p : ℝ) / (n : ℝ)) * aNorm ^ 2 / z.im ^ 2) *
      √(betaErrSq p n M₄ aNorm z) *
      √(2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) * (aNorm * (m2Norm / z.im ^ 2)) ^ 2) / (n : ℝ) ≤
      (cMax * u ^ 2 * Z1 ^ 2 * √Cb * Pfac * u * Cm * Z1 ^ 2) *
        (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 13 := by
    rw [mul_div_assoc]
    have hp6 := p_sqrt_collapse hn hc hM4 hpn
      (show 0 ≤ aNorm * (m2Norm / z.im ^ 2) by positivity)
    have hX : aNorm * (m2Norm / z.im ^ 2) ≤ u * Cm * Z1 ^ 2 * s ^ 3 := by
      rw [div_eq_mul_inv _ (z.im ^ 2), ← inv_pow z.im 2, hyinv, mul_pow Z1 s 2]
      calc aNorm * (m2Norm * (Z1 ^ 2 * s ^ 2))
          ≤ u * (Cm * s * (Z1 ^ 2 * s ^ 2)) := by gcongr
        _ = u * Cm * Z1 ^ 2 * s ^ 3 := by ring
    have hfront : (‖z‖ / z.im) * (((p : ℝ) / (n : ℝ)) * aNorm ^ 2 / z.im ^ 2) *
        √(betaErrSq p n M₄ aNorm z) ≤
        (cMax * u ^ 2 * Z1 ^ 2 * √Cb) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 10 := by
      rw [div_eq_mul_inv _ (z.im ^ 2), ← inv_pow z.im 2, hyinv, mul_pow Z1 s 2]
      calc (‖z‖ / z.im) * (((p : ℝ) / (n : ℝ)) * aNorm ^ 2 * (Z1 ^ 2 * s ^ 2)) *
            √(betaErrSq p n M₄ aNorm z)
          ≤ s * (cMax * u ^ 2 * (Z1 ^ 2 * s ^ 2)) *
              (√Cb * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 7) := by gcongr
        _ = (cMax * u ^ 2 * Z1 ^ 2 * √Cb) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 10 := by ring
    calc _ ≤ ((cMax * u ^ 2 * Z1 ^ 2 * √Cb) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 10) *
            (Pfac * (u * Cm * Z1 ^ 2 * s ^ 3)) :=
          mul_le_mul hfront (hp6.trans (by gcongr)) (by positivity) (by positivity)
      _ = (cMax * u ^ 2 * Z1 ^ 2 * √Cb * Pfac * u * Cm * Z1 ^ 2) *
            (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 13 := by ring
  have hE7 : 2 * (‖z‖ / z.im) ^ 2 * ((p : ℝ) / (n : ℝ)) * aNorm ^ 3 * m2Norm /
      ((n : ℝ) * z.im ^ 4) ≤ (2 * cMax * u ^ 3 * Cm * Z1 ^ 4) * (n : ℝ) ^ (-(1 : ℝ) / 2) *
        s ^ 13 := by
    have hs7 : s ^ 7 ≤ s ^ 13 := pow_le_pow_right₀ hs (by norm_num)
    rw [div_eq_mul_inv _ ((n : ℝ) * z.im ^ 4), mul_inv, ← inv_pow z.im 4, hyinv, mul_pow Z1 s 4]
    calc 2 * (‖z‖ / z.im) ^ 2 * ((p : ℝ) / (n : ℝ)) * aNorm ^ 3 * m2Norm *
          ((n : ℝ)⁻¹ * (Z1 ^ 4 * s ^ 4))
        ≤ 2 * s ^ 2 * cMax * u ^ 3 * (Cm * s) *
            ((n : ℝ) ^ (-(1 : ℝ) / 2) * (Z1 ^ 4 * s ^ 4)) := by gcongr
      _ = (2 * cMax * u ^ 3 * Cm * Z1 ^ 4) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 7 := by ring
      _ ≤ _ := by gcongr
  rw [twoResErr_def]
  calc _ ≤ (u ^ 2 * Cm * Z1 ^ 3) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 13 +
            (√Cb * √(4 * M₄ * cMax * u ^ 4 * Cm ^ 2 * Z1 ^ 6 +
              2 * (cMax * u ^ 2 * Cm * Z1 ^ 3) ^ 2)) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 13 +
            (2 * u ^ 2 * Cm * Z1 ^ 3) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 13 +
            (√Cb * Pfac * u ^ 2 * Cm * Z1 ^ 3) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 13 +
            (Cm * Z1 * √Cq) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 13 +
            (Cm * cMax * u ^ 2 * Z1 ^ 3 * √Cb) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 13 +
            (cMax * u ^ 2 * Z1 ^ 2 * √Cb * Pfac * u * Cm * Z1 ^ 2) *
              (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 13 +
            (2 * cMax * u ^ 3 * Cm * Z1 ^ 4) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 13 := by
          linarith [hE1a, hE1b, hE2, hE3, hE4, hE5, hE6, hE7]
    _ = C * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 13 := by dsimp only [C]; ring

/-- Uniform polynomial-in-`(Zmax / y)` collapse of `kurtosisErr`. -/
theorem kurtosisErr_collapse {cMax u M₄ Zmax Cm : ℝ}
    (hc : 0 ≤ cMax) (hu : 0 ≤ u) (hM4 : 0 ≤ M₄) (hZ : 0 < Zmax) (hCm : 0 ≤ Cm) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p n : ℕ}, 0 < n → ∀ {aNorm mNorm : ℝ},
      0 ≤ aNorm → aNorm ≤ u → (p : ℝ) / (n : ℝ) ≤ cMax →
      ∀ {z : ℂ}, 0 < z.im → ‖z‖ ≤ Zmax →
      0 ≤ mNorm → mNorm ≤ Cm * (Zmax / z.im) →
      kurtosisErr p n M₄ aNorm mNorm z ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 2) * (Zmax / z.im) ^ 19 := by
  obtain ⟨Cb, hCb_nn, hCb⟩ := betaErrSq_collapse hc hu hM4 hZ
  let Z1 := Zmax⁻¹
  let Cbias := u ^ 2 * Z1 ^ 3 + √Cb * √(M₄ + 3) * u * Z1 ^ 2
  let C : ℝ := (M₄ + 3) * (2 * u ^ 2 * Cm * Z1 ^ 2 +
    cMax * ((2 * (M₄ + 3) * u ^ 2 * Z1 ^ 4 + 2 * Cbias ^ 2) * u ^ 2 * Cm +
      2 * (u * Cm * Z1) * Cbias * u))
  refine ⟨C, by positivity, fun {p n} hn {aNorm mNorm} ha0 hau hpn {z} hz hz_bd hm0 hmm ↦ ?_⟩
  set s : ℝ := Zmax / z.im
  have hs : 1 ≤ s := one_le_s_of_norm_le hz hz_bd
  have hBb : ‖z‖ / z.im ≤ s := div_le_div_of_nonneg_right hz_bd hz.le
  have hyinv : z.im⁻¹ = Z1 * s := by dsimp only [Z1, s]; field_simp [hZ.ne', hz.ne']
  have hnr_inv := inv_nat_le_rpow_neg_half hn
  have hsqrt_n := sqrt_inv_nat hn
  have hbeta := sqrt_betaErrSq_le hCb_nn hn hz hz_bd (hCb hn ha0 hau hpn hz hz_bd)
  have hbias : (‖z‖ / z.im) ^ 2 * aNorm ^ 2 / ((n : ℝ) * z.im ^ 3) +
      √(betaErrSq p n M₄ aNorm z) * √(M₄ + 3) * aNorm / z.im ^ 2 ≤
      Cbias * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 9 := by
    have h1 : (‖z‖ / z.im) ^ 2 * aNorm ^ 2 / ((n : ℝ) * z.im ^ 3) ≤
        (u ^ 2 * Z1 ^ 3) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 9 := by
      have hs5 : s ^ 5 ≤ s ^ 9 := pow_le_pow_right₀ hs (by norm_num)
      rw [div_eq_mul_inv _ ((n : ℝ) * z.im ^ 3), mul_inv, ← inv_pow z.im 3, hyinv, mul_pow Z1 s 3]
      calc (‖z‖ / z.im) ^ 2 * aNorm ^ 2 * ((n : ℝ)⁻¹ * (Z1 ^ 3 * s ^ 3))
          ≤ s ^ 2 * u ^ 2 * ((n : ℝ) ^ (-(1 : ℝ) / 2) * (Z1 ^ 3 * s ^ 3)) := by gcongr
        _ = (u ^ 2 * Z1 ^ 3) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 5 := by ring
        _ ≤ _ := by gcongr
    have h2 : √(betaErrSq p n M₄ aNorm z) * √(M₄ + 3) * aNorm / z.im ^ 2 ≤
        (√Cb * √(M₄ + 3) * u * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 9 := by
      rw [div_eq_mul_inv _ (z.im ^ 2), ← inv_pow z.im 2, hyinv, mul_pow Z1 s 2]
      calc √(betaErrSq p n M₄ aNorm z) * √(M₄ + 3) * aNorm * (Z1 ^ 2 * s ^ 2)
          ≤ (√Cb * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 7) * √(M₄ + 3) * u * (Z1 ^ 2 * s ^ 2) := by
            gcongr
        _ = (√Cb * √(M₄ + 3) * u * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 9 := by ring
    calc _ ≤ (u ^ 2 * Z1 ^ 3) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 9 +
            (√Cb * √(M₄ + 3) * u * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 9 := add_le_add h1 h2
      _ = Cbias * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 9 := by dsimp only [Cbias]; ring
  have hbias_sq : ((‖z‖ / z.im) ^ 2 * aNorm ^ 2 / ((n : ℝ) * z.im ^ 3) +
      √(betaErrSq p n M₄ aNorm z) * √(M₄ + 3) * aNorm / z.im ^ 2) ^ 2 ≤
      Cbias ^ 2 * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 18 := by
    have hsq_n : ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 = (n : ℝ)⁻¹ := by
      rw [← hsqrt_n, Real.sq_sqrt (by positivity)]
    calc _ ≤ (Cbias * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 9) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hbias 2
      _ = Cbias ^ 2 * ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 * s ^ 18 := by ring
      _ = Cbias ^ 2 * (n : ℝ)⁻¹ * s ^ 18 := by rw [hsq_n]
      _ ≤ Cbias ^ 2 * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 18 := by gcongr
  have ht1 : 2 * aNorm ^ 2 * mNorm / ((n : ℝ) * z.im ^ 2) ≤
      (2 * u ^ 2 * Cm * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 19 := by
    have hs3 : s ^ 3 ≤ s ^ 19 := pow_le_pow_right₀ hs (by norm_num)
    rw [div_eq_mul_inv _ ((n : ℝ) * z.im ^ 2), mul_inv, ← inv_pow z.im 2, hyinv, mul_pow Z1 s 2]
    calc 2 * aNorm ^ 2 * mNorm * ((n : ℝ)⁻¹ * (Z1 ^ 2 * s ^ 2))
        ≤ 2 * u ^ 2 * (Cm * s) * ((n : ℝ) ^ (-(1 : ℝ) / 2) * (Z1 ^ 2 * s ^ 2)) := by gcongr
      _ = (2 * u ^ 2 * Cm * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 3 := by ring
      _ ≤ _ := by gcongr
  have ht2a : 2 * (M₄ + 3) * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / ((n : ℝ) * z.im ^ 4) ≤
      (2 * (M₄ + 3) * u ^ 2 * Z1 ^ 4) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 18 := by
    have hs6 : s ^ 6 ≤ s ^ 18 := pow_le_pow_right₀ hs (by norm_num)
    rw [div_eq_mul_inv _ ((n : ℝ) * z.im ^ 4), mul_inv, ← inv_pow z.im 4, hyinv, mul_pow Z1 s 4]
    calc 2 * (M₄ + 3) * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 * ((n : ℝ)⁻¹ * (Z1 ^ 4 * s ^ 4))
        ≤ 2 * (M₄ + 3) * u ^ 2 * s ^ 2 * ((n : ℝ) ^ (-(1 : ℝ) / 2) * (Z1 ^ 4 * s ^ 4)) := by
          gcongr
      _ = (2 * (M₄ + 3) * u ^ 2 * Z1 ^ 4) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 6 := by ring
      _ ≤ _ := by gcongr
  have ht2 : (2 * (M₄ + 3) * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / ((n : ℝ) * z.im ^ 4) +
      2 * ((‖z‖ / z.im) ^ 2 * aNorm ^ 2 / ((n : ℝ) * z.im ^ 3) +
        √(betaErrSq p n M₄ aNorm z) * √(M₄ + 3) * aNorm / z.im ^ 2) ^ 2) *
      aNorm ^ 2 * mNorm ≤
      ((2 * (M₄ + 3) * u ^ 2 * Z1 ^ 4 + 2 * Cbias ^ 2) * u ^ 2 * Cm) *
        (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 19 := by
    calc _ ≤ ((2 * (M₄ + 3) * u ^ 2 * Z1 ^ 4) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 18 +
            2 * (Cbias ^ 2 * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 18)) * u ^ 2 * (Cm * s) := by gcongr
      _ = ((2 * (M₄ + 3) * u ^ 2 * Z1 ^ 4 + 2 * Cbias ^ 2) * u ^ 2 * Cm) *
            (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 19 := by ring
  have ht3 : 2 * (aNorm * mNorm / z.im) *
      ((‖z‖ / z.im) ^ 2 * aNorm ^ 2 / ((n : ℝ) * z.im ^ 3) +
        √(betaErrSq p n M₄ aNorm z) * √(M₄ + 3) * aNorm / z.im ^ 2) * aNorm ≤
      (2 * (u * Cm * Z1) * Cbias * u) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 19 := by
    have hs11 : s ^ 11 ≤ s ^ 19 := pow_le_pow_right₀ hs (by norm_num)
    rw [div_eq_mul_inv (aNorm * mNorm), hyinv]
    calc 2 * (aNorm * mNorm * (Z1 * s)) *
          ((‖z‖ / z.im) ^ 2 * aNorm ^ 2 / ((n : ℝ) * z.im ^ 3) +
            √(betaErrSq p n M₄ aNorm z) * √(M₄ + 3) * aNorm / z.im ^ 2) * aNorm
        ≤ 2 * (u * (Cm * s) * (Z1 * s)) * (Cbias * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 9) * u := by
          gcongr
      _ = (2 * (u * Cm * Z1) * Cbias * u) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 11 := by ring
      _ ≤ _ := by gcongr
  rw [kurtosisErr_def]
  calc _ ≤ (M₄ + 3) * ((2 * u ^ 2 * Cm * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 19 +
          cMax * (((2 * (M₄ + 3) * u ^ 2 * Z1 ^ 4 + 2 * Cbias ^ 2) * u ^ 2 * Cm) *
              (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 19 +
            (2 * (u * Cm * Z1) * Cbias * u) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 19)) := by
        gcongr
    _ = C * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 19 := by dsimp only [C]; ring

/-- Uniform polynomial-in-`(Zmax / y)` collapse of `deltaSqErr`. -/
theorem deltaSqErr_collapse {cMax u M₄ Zmax : ℝ}
    (hc : 0 ≤ cMax) (hu : 0 ≤ u) (hM4 : 0 ≤ M₄) (hZ : 0 < Zmax) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p n : ℕ}, 0 < n → ∀ {aNorm : ℝ},
      0 ≤ aNorm → aNorm ≤ u → (p : ℝ) / (n : ℝ) ≤ cMax →
      ∀ {z : ℂ}, 0 < z.im → ‖z‖ ≤ Zmax →
      deltaSqErr p n M₄ aNorm z ≤ C * (n : ℝ)⁻¹ * (Zmax / z.im) ^ 10 := by
  let Z1 := Zmax⁻¹
  let C : ℝ := 3 * (2 * M₄ * cMax * u ^ 2 * Z1 ^ 2 + u ^ 2 * Z1 ^ 2 +
    4 * M₄ * cMax * u ^ 4 * (1 + cMax ^ 2 * u ^ 2 * Z1 ^ 2) * Z1 ^ 4)
  refine ⟨C, by positivity, fun {p n} hn {aNorm} ha0 hau hpn {z} hz hz_bd ↦ ?_⟩
  set s : ℝ := Zmax / z.im
  have hs : 1 ≤ s := one_le_s_of_norm_le hz hz_bd
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hBb : ‖z‖ / z.im ≤ s := div_le_div_of_nonneg_right hz_bd hz.le
  have hyinv : z.im⁻¹ = Z1 * s := by dsimp only [Z1, s]; field_simp [hZ.ne', hz.ne']
  have hn2_le : ((n : ℝ) ^ 2)⁻¹ ≤ (n : ℝ)⁻¹ := by
    rw [inv_le_inv₀ (sq_pos_of_pos hn_pos) hn_pos]; nlinarith
  have hs2 : s ^ 2 ≤ s ^ 10 := pow_le_pow_right₀ hs (by norm_num)
  have ht1 : 2 * M₄ * (p : ℝ) * (aNorm / z.im) ^ 2 / (n : ℝ) ^ 2 ≤
      (2 * M₄ * cMax * u ^ 2 * Z1 ^ 2) * (n : ℝ)⁻¹ * s ^ 10 := by
    have hrew : 2 * M₄ * (p : ℝ) * (aNorm / z.im) ^ 2 / (n : ℝ) ^ 2 =
        2 * M₄ * ((p : ℝ) / (n : ℝ)) * (n : ℝ)⁻¹ * (aNorm * (Z1 * s)) ^ 2 := by
      rw [div_eq_mul_inv aNorm, hyinv]; field_simp [hn_pos.ne']
    rw [hrew]
    calc 2 * M₄ * ((p : ℝ) / (n : ℝ)) * (n : ℝ)⁻¹ * (aNorm * (Z1 * s)) ^ 2
        ≤ 2 * M₄ * cMax * (n : ℝ)⁻¹ * (u * (Z1 * s)) ^ 2 := by gcongr
      _ = (2 * M₄ * cMax * u ^ 2 * Z1 ^ 2) * (n : ℝ)⁻¹ * s ^ 2 := by ring
      _ ≤ _ := by gcongr
  have ht2 : (aNorm / ((n : ℝ) * z.im)) ^ 2 ≤ (u ^ 2 * Z1 ^ 2) * (n : ℝ)⁻¹ * s ^ 10 := by
    have hrew : (aNorm / ((n : ℝ) * z.im)) ^ 2 = (aNorm * (Z1 * s)) ^ 2 * ((n : ℝ) ^ 2)⁻¹ := by
      rw [div_eq_mul_inv, mul_inv, hyinv]; ring
    rw [hrew]
    calc (aNorm * (Z1 * s)) ^ 2 * ((n : ℝ) ^ 2)⁻¹
        ≤ (u * (Z1 * s)) ^ 2 * (n : ℝ)⁻¹ := by gcongr
      _ = (u ^ 2 * Z1 ^ 2) * (n : ℝ)⁻¹ * s ^ 2 := by ring
      _ ≤ _ := by gcongr
  have ht3 : 4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 4 * (‖z‖ / z.im) ^ 2 *
      (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
      ((n : ℝ) ^ 2 * z.im ^ 4) ≤
      (4 * M₄ * cMax * u ^ 4 * (1 + cMax ^ 2 * u ^ 2 * Z1 ^ 2) * Z1 ^ 4) *
        (n : ℝ)⁻¹ * s ^ 10 := by
    have hbr := bracket_collapse hc hu hZ ha0 hau hpn hz hz_bd
    rw [div_eq_mul_inv _ ((n : ℝ) ^ 2 * z.im ^ 4), mul_inv, ← inv_pow z.im 4, hyinv, mul_pow Z1 s 4]
    calc 4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 4 * (‖z‖ / z.im) ^ 2 *
          (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) *
          (((n : ℝ) ^ 2)⁻¹ * (Z1 ^ 4 * s ^ 4))
        ≤ 4 * M₄ * cMax * u ^ 4 * s ^ 2 * ((1 + cMax ^ 2 * u ^ 2 * Z1 ^ 2) * s ^ 4) *
            ((n : ℝ)⁻¹ * (Z1 ^ 4 * s ^ 4)) := by gcongr
      _ = (4 * M₄ * cMax * u ^ 4 * (1 + cMax ^ 2 * u ^ 2 * Z1 ^ 2) * Z1 ^ 4) *
            (n : ℝ)⁻¹ * s ^ 10 := by ring
  rw [deltaSqErr_def]
  calc 3 * _ ≤ 3 * ((2 * M₄ * cMax * u ^ 2 * Z1 ^ 2) * (n : ℝ)⁻¹ * s ^ 10 +
            (u ^ 2 * Z1 ^ 2) * (n : ℝ)⁻¹ * s ^ 10 +
            (4 * M₄ * cMax * u ^ 4 * (1 + cMax ^ 2 * u ^ 2 * Z1 ^ 2) * Z1 ^ 4) *
              (n : ℝ)⁻¹ * s ^ 10) := by linarith
    _ = C * (n : ℝ)⁻¹ * s ^ 10 := by dsimp only [C]; ring

/-- Uniform polynomial-in-`(Zmax / y)` collapse of `deltaFourthErr`. -/
theorem deltaFourthErr_collapse {cMax u M₄ CK Zmax : ℝ}
    (hc : 0 ≤ cMax) (hu : 0 ≤ u) (hM4 : 0 ≤ M₄) (_hCK : 0 ≤ CK) (hZ : 0 < Zmax) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p n : ℕ}, 0 < n → ∀ {K aNorm : ℝ},
      0 ≤ K → K ≤ CK * (n : ℝ) ^ ((1 : ℝ) / 3) →
      0 ≤ aNorm → aNorm ≤ u → (p : ℝ) / (n : ℝ) ≤ cMax →
      ∀ {z : ℂ}, 0 < z.im → ‖z‖ ≤ Zmax →
      deltaFourthErr p n K M₄ aNorm z ≤ C * (n : ℝ) ^ (-(5 : ℝ) / 3) * (Zmax / z.im) ^ 12 := by
  let Z1 := Zmax⁻¹
  let A_m4 := 3 * M₄ ^ 2 + 4 * ((7 + M₄) ^ 2 * (M₄ + 3) + 2 * (1 + 2 * M₄) * (M₄ + 3))
  let C : ℝ := 27 * (8 * ((CK ^ 2 + 1) ^ 2 * M₄ * cMax + A_m4 * cMax ^ 2) * u ^ 4 * Z1 ^ 4 +
    u ^ 4 * Z1 ^ 4 +
    (2 * cMax * u * Z1) ^ 2 * (4 * M₄ * cMax * u ^ 4 *
      (1 + cMax ^ 2 * u ^ 2 * Z1 ^ 2) * Z1 ^ 4))
  refine ⟨C, by positivity, fun {p n} hn {K aNorm} hK0 hK ha0 hau hpn {z} hz hz_bd ↦ ?_⟩
  set s : ℝ := Zmax / z.im
  have hs : 1 ≤ s := one_le_s_of_norm_le hz hz_bd
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hBb : ‖z‖ / z.im ≤ s := div_le_div_of_nonneg_right hz_bd hz.le
  have hyinv : z.im⁻¹ = Z1 * s := by dsimp only [Z1, s]; field_simp [hZ.ne', hz.ne']
  have hn2_le : ((n : ℝ) ^ 2)⁻¹ ≤ (n : ℝ) ^ (-(5 : ℝ) / 3) := by
    rw [show ((n : ℝ) ^ 2)⁻¹ = (n : ℝ) ^ (-(2 : ℝ)) by
      rw [Real.rpow_neg hn_pos.le, Real.rpow_two]]
    exact nat_rpow_le_of_le hn (by norm_num)
  have hn4_le : ((n : ℝ) ^ 4)⁻¹ ≤ (n : ℝ) ^ (-(5 : ℝ) / 3) := by
    rw [show ((n : ℝ) ^ 4)⁻¹ = (n : ℝ) ^ (-(4 : ℝ)) by
      rw [Real.rpow_neg hn_pos.le]; norm_cast]
    exact nat_rpow_le_of_le hn (by norm_num)
  have hs4 : s ^ 4 ≤ s ^ 12 := pow_le_pow_right₀ hs (by norm_num)
  have hK4_div : (K ^ 2 + 1) ^ 2 / (n : ℝ) ^ 3 ≤ (CK ^ 2 + 1) ^ 2 * (n : ℝ) ^ (-(5 : ℝ) / 3) := by
    have h1n : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hn1 (by norm_num)
    have hK2 : K ^ 2 + 1 ≤ (CK ^ 2 + 1) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
      have hsq : K ^ 2 ≤ CK ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
        calc K ^ 2 ≤ (CK * (n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := pow_le_pow_left₀ hK0 hK 2
          _ = CK ^ 2 * ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by ring
          _ = CK ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]; norm_num
      nlinarith
    have hK4 : (K ^ 2 + 1) ^ 2 ≤ (CK ^ 2 + 1) ^ 2 * (n : ℝ) ^ ((4 : ℝ) / 3) := by
      calc (K ^ 2 + 1) ^ 2 ≤ ((CK ^ 2 + 1) * (n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hK2 2
        _ = (CK ^ 2 + 1) ^ 2 * ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 := by ring
        _ = (CK ^ 2 + 1) ^ 2 * (n : ℝ) ^ ((4 : ℝ) / 3) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]; norm_num
    have hexp : (n : ℝ) ^ ((4 : ℝ) / 3) / (n : ℝ) ^ 3 = (n : ℝ) ^ (-(5 : ℝ) / 3) := by
      rw [show (n : ℝ) ^ 3 = (n : ℝ) ^ (3 : ℝ) by norm_cast, ← Real.rpow_sub hn_pos]
      norm_num
    calc (K ^ 2 + 1) ^ 2 / (n : ℝ) ^ 3
        ≤ ((CK ^ 2 + 1) ^ 2 * (n : ℝ) ^ ((4 : ℝ) / 3)) / (n : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right hK4 (by positivity)
      _ = (CK ^ 2 + 1) ^ 2 * ((n : ℝ) ^ ((4 : ℝ) / 3) / (n : ℝ) ^ 3) := by ring
      _ = (CK ^ 2 + 1) ^ 2 * (n : ℝ) ^ (-(5 : ℝ) / 3) := by rw [hexp]
  have ht1 : 8 * ((K ^ 2 + 1) ^ 2 * M₄ * (p : ℝ) + A_m4 * (p : ℝ) ^ 2) *
      (aNorm / z.im) ^ 4 / (n : ℝ) ^ 4 ≤
      (8 * ((CK ^ 2 + 1) ^ 2 * M₄ * cMax + A_m4 * cMax ^ 2) * u ^ 4 * Z1 ^ 4) *
        (n : ℝ) ^ (-(5 : ℝ) / 3) * s ^ 12 := by
    have hrew : 8 * ((K ^ 2 + 1) ^ 2 * M₄ * (p : ℝ) + A_m4 * (p : ℝ) ^ 2) *
        (aNorm / z.im) ^ 4 / (n : ℝ) ^ 4 =
        8 * (((K ^ 2 + 1) ^ 2 / (n : ℝ) ^ 3) * M₄ * ((p : ℝ) / (n : ℝ)) +
          A_m4 * ((p : ℝ) / (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2)⁻¹) * (aNorm * (Z1 * s)) ^ 4 := by
      rw [div_eq_mul_inv aNorm, hyinv]; field_simp [hn_pos.ne']
    rw [hrew]
    calc 8 * (((K ^ 2 + 1) ^ 2 / (n : ℝ) ^ 3) * M₄ * ((p : ℝ) / (n : ℝ)) +
            A_m4 * ((p : ℝ) / (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2)⁻¹) * (aNorm * (Z1 * s)) ^ 4
        ≤ 8 * (((CK ^ 2 + 1) ^ 2 * (n : ℝ) ^ (-(5 : ℝ) / 3)) * M₄ * cMax +
            A_m4 * cMax ^ 2 * (n : ℝ) ^ (-(5 : ℝ) / 3)) * (u * (Z1 * s)) ^ 4 := by gcongr
      _ = (8 * ((CK ^ 2 + 1) ^ 2 * M₄ * cMax + A_m4 * cMax ^ 2) * u ^ 4 * Z1 ^ 4) *
            (n : ℝ) ^ (-(5 : ℝ) / 3) * s ^ 4 := by ring
      _ ≤ _ := by gcongr
  have ht2 : (aNorm / ((n : ℝ) * z.im)) ^ 4 ≤ (u ^ 4 * Z1 ^ 4) * (n : ℝ) ^ (-(5 : ℝ) / 3) *
      s ^ 12 := by
    have hrew : (aNorm / ((n : ℝ) * z.im)) ^ 4 = (aNorm * (Z1 * s)) ^ 4 * ((n : ℝ) ^ 4)⁻¹ := by
      rw [div_eq_mul_inv, mul_inv, hyinv]; ring
    rw [hrew]
    calc (aNorm * (Z1 * s)) ^ 4 * ((n : ℝ) ^ 4)⁻¹
        ≤ (u * (Z1 * s)) ^ 4 * (n : ℝ) ^ (-(5 : ℝ) / 3) := by gcongr
      _ = (u ^ 4 * Z1 ^ 4) * (n : ℝ) ^ (-(5 : ℝ) / 3) * s ^ 4 := by ring
      _ ≤ _ := by gcongr
  have ht3 : (2 * ((p : ℝ) / (n : ℝ)) * aNorm / z.im) ^ 2 *
      (4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 4 * (‖z‖ / z.im) ^ 2 *
        (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
        ((n : ℝ) ^ 2 * z.im ^ 4)) ≤
      ((2 * cMax * u * Z1) ^ 2 * (4 * M₄ * cMax * u ^ 4 *
        (1 + cMax ^ 2 * u ^ 2 * Z1 ^ 2) * Z1 ^ 4)) * (n : ℝ) ^ (-(5 : ℝ) / 3) * s ^ 12 := by
    have hbr := bracket_collapse hc hu hZ ha0 hau hpn hz hz_bd
    rw [div_eq_mul_inv _ z.im, div_eq_mul_inv _ ((n : ℝ) ^ 2 * z.im ^ 4), mul_inv,
      ← inv_pow z.im 4, hyinv, mul_pow Z1 s 4]
    calc (2 * ((p : ℝ) / (n : ℝ)) * aNorm * (Z1 * s)) ^ 2 *
          (4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 4 * (‖z‖ / z.im) ^ 2 *
            (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) *
            (((n : ℝ) ^ 2)⁻¹ * (Z1 ^ 4 * s ^ 4)))
        ≤ (2 * cMax * u * (Z1 * s)) ^ 2 *
            (4 * M₄ * cMax * u ^ 4 * s ^ 2 * ((1 + cMax ^ 2 * u ^ 2 * Z1 ^ 2) * s ^ 4) *
              ((n : ℝ) ^ (-(5 : ℝ) / 3) * (Z1 ^ 4 * s ^ 4))) := by gcongr
      _ = ((2 * cMax * u * Z1) ^ 2 * (4 * M₄ * cMax * u ^ 4 *
            (1 + cMax ^ 2 * u ^ 2 * Z1 ^ 2) * Z1 ^ 4)) * (n : ℝ) ^ (-(5 : ℝ) / 3) * s ^ 12 := by
          ring
  rw [deltaFourthErr_def]
  change 27 * (8 * ((K ^ 2 + 1) ^ 2 * M₄ * (p : ℝ) + A_m4 * (p : ℝ) ^ 2) *
      (aNorm / z.im) ^ 4 / (n : ℝ) ^ 4 + _ + _) ≤ _
  calc 27 * _ ≤ 27 * ((8 * ((CK ^ 2 + 1) ^ 2 * M₄ * cMax + A_m4 * cMax ^ 2) * u ^ 4 * Z1 ^ 4) *
              (n : ℝ) ^ (-(5 : ℝ) / 3) * s ^ 12 +
            (u ^ 4 * Z1 ^ 4) * (n : ℝ) ^ (-(5 : ℝ) / 3) * s ^ 12 +
            ((2 * cMax * u * Z1) ^ 2 * (4 * M₄ * cMax * u ^ 4 *
              (1 + cMax ^ 2 * u ^ 2 * Z1 ^ 2) * Z1 ^ 4)) * (n : ℝ) ^ (-(5 : ℝ) / 3) * s ^ 12) := by
        linarith
    _ = C * (n : ℝ) ^ (-(5 : ℝ) / 3) * s ^ 12 := by dsimp only [C]; ring

private lemma remBound_r3_rad {n : ℕ} (hn : 0 < n) {bNorm zIm varB biasB Bmax Z1 CvB CbiasB s : ℝ}
    (_hz : 0 < zIm) (hs : 1 ≤ s) (_hBmax : 0 ≤ Bmax) (hZ1 : 0 ≤ Z1)
    (hCvB : 0 ≤ CvB) (_hCbiasB : 0 ≤ CbiasB)
    (hb0 : 0 ≤ bNorm) (hb : bNorm ≤ Bmax * s) (hyinv : zIm⁻¹ = Z1 * s)
    (hvarB : varB ≤ CvB * s ^ 12) (hbiasB0 : 0 ≤ biasB)
    (hbiasB : biasB ≤ CbiasB * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 10) :
    √(2 * (2 * ((bNorm / zIm) ^ 2 + varB) / (n : ℝ) ^ 2 + biasB ^ 2)) ≤
      √(2 * (2 * ((Bmax * Z1) ^ 2 + CvB) + CbiasB ^ 2)) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 10 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn2_le : ((n : ℝ) ^ 2)⁻¹ ≤ (n : ℝ)⁻¹ := by
    rw [inv_le_inv₀ (sq_pos_of_pos hn_pos) hn_pos]; nlinarith
  have hsqrt_n := sqrt_inv_nat hn
  have hb2 : (bNorm / zIm) ^ 2 ≤ (Bmax * Z1) ^ 2 * s ^ 20 := by
    have hs4 : s ^ 4 ≤ s ^ 20 := pow_le_pow_right₀ hs (by norm_num)
    rw [div_eq_mul_inv, hyinv]
    calc (bNorm * (Z1 * s)) ^ 2 ≤ (Bmax * s * (Z1 * s)) ^ 2 := by gcongr
      _ = (Bmax * Z1) ^ 2 * s ^ 4 := by ring
      _ ≤ (Bmax * Z1) ^ 2 * s ^ 20 := by gcongr
  have hvarB20 : varB ≤ CvB * s ^ 20 := by
    have hs12 : s ^ 12 ≤ s ^ 20 := pow_le_pow_right₀ hs (by norm_num)
    exact hvarB.trans (by gcongr)
  have hbiasB_sq : biasB ^ 2 ≤ CbiasB ^ 2 * (n : ℝ)⁻¹ * s ^ 20 := by
    have hsq_n : ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 = (n : ℝ)⁻¹ := by
      rw [← hsqrt_n, Real.sq_sqrt (by positivity)]
    calc biasB ^ 2 ≤ (CbiasB * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 10) ^ 2 :=
          pow_le_pow_left₀ hbiasB0 hbiasB 2
      _ = CbiasB ^ 2 * ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 * s ^ 20 := by ring
      _ = CbiasB ^ 2 * (n : ℝ)⁻¹ * s ^ 20 := by rw [hsq_n]
  have hdiv : 2 * ((bNorm / zIm) ^ 2 + varB) / (n : ℝ) ^ 2 ≤
      2 * ((Bmax * Z1) ^ 2 + CvB) * (n : ℝ)⁻¹ * s ^ 20 := by
    rw [div_eq_mul_inv]
    calc 2 * ((bNorm / zIm) ^ 2 + varB) * ((n : ℝ) ^ 2)⁻¹
        ≤ 2 * ((Bmax * Z1) ^ 2 * s ^ 20 + CvB * s ^ 20) * (n : ℝ)⁻¹ :=
          mul_le_mul (by linarith [hb2, hvarB20]) hn2_le (by positivity) (by positivity)
      _ = 2 * ((Bmax * Z1) ^ 2 + CvB) * (n : ℝ)⁻¹ * s ^ 20 := by ring
  calc _ ≤ √(2 * (2 * ((Bmax * Z1) ^ 2 + CvB) * (n : ℝ)⁻¹ * s ^ 20 +
          CbiasB ^ 2 * (n : ℝ)⁻¹ * s ^ 20)) := Real.sqrt_le_sqrt (by linarith [hdiv, hbiasB_sq])
    _ = √((2 * (2 * ((Bmax * Z1) ^ 2 + CvB) + CbiasB ^ 2)) * (n : ℝ)⁻¹ * (s ^ 10) ^ 2) := by
        congr 1; ring
    _ = √(2 * (2 * ((Bmax * Z1) ^ 2 + CvB) + CbiasB ^ 2)) * √((n : ℝ)⁻¹) * √((s ^ 10) ^ 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    _ = _ := by rw [hsqrt_n, Real.sqrt_sq (by positivity)]

private lemma sum7_mul (a1 a2 a3 a4 a5 a6 a7 x y : ℝ) :
    a1 * x * y + a2 * x * y + a3 * x * y + a4 * x * y + a5 * x * y + a6 * x * y + a7 * x * y =
      (a1 + a2 + a3 + a4 + a5 + a6 + a7) * x * y := by ring

private lemma sum5_mul (a1 a2 a3 a4 a5 x y : ℝ) :
    a1 * x * y + a2 * x * y + a3 * x * y + a4 * x * y + a5 * x * y =
      (a1 + a2 + a3 + a4 + a5) * x * y := by ring

/-- Uniform polynomial-in-`(Zmax / y)` collapse of `edgeTraceRemBound`. -/
theorem edgeTraceRemBound_collapse {cMax u M₄ CK Zmax : ℝ}
    (hc : 0 ≤ cMax) (hu : 0 ≤ u) (hM4 : 0 ≤ M₄) (hCK : 0 ≤ CK) (hZ : 0 < Zmax) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p n : ℕ}, 0 < n → ∀ {K aNorm : ℝ},
      0 ≤ K → K ≤ CK * (n : ℝ) ^ ((1 : ℝ) / 3) →
      0 ≤ aNorm → aNorm ≤ u → (p : ℝ) / (n : ℝ) ≤ cMax →
      ∀ {powC : ℕ}, powC ≤ 1 → ∀ {z : ℂ}, 0 < z.im → ‖z‖ ≤ Zmax →
      edgeTraceRemBound p n K M₄ aNorm powC z ≤
        C * (n : ℝ) ^ (-(1 : ℝ) / 3) * (Zmax / z.im) ^ 19 := by
  let Z1 := Zmax⁻¹
  let u1 := max 1 u
  have hu1_ge1 : 1 ≤ u1 := le_max_left 1 u
  have hu1_geu : u ≤ u1 := le_max_right 1 u
  obtain ⟨Cb, hCb_nn, hCb⟩ := betaErrSq_collapse hc hu hM4 hZ
  obtain ⟨Cq, hCq_nn, hCq⟩ := quadTraceErrSq_collapse hc hu hM4 hZ (show 0 ≤ u1 * Z1 by positivity)
  obtain ⟨Cd2, hCd2_nn, hCd2⟩ := deltaSqErr_collapse hc hu hM4 hZ
  obtain ⟨Cd4, hCd4_nn, hCd4⟩ := deltaFourthErr_collapse hc hu hM4 hCK hZ
  let Pfac := √(2 * (2 * M₄ * cMax + cMax ^ 2))
  let Bmax := u1 ^ 2 * Z1
  let Qmax := cMax * u1 ^ 2 * Z1 ^ 2
  let CvA := 4 * M₄ * cMax * u ^ 4 * (1 + cMax ^ 2 * u ^ 2 * Z1 ^ 2) * Z1 ^ 4
  let CvB := 4 * M₄ * cMax * u ^ 2 * Bmax ^ 2 * (1 + cMax ^ 2 * u ^ 2 * Z1 ^ 2) * Z1 ^ 4
  let CbiasB := u * Bmax * Z1 ^ 2 +
    √Cb * √(4 * M₄ * cMax * u ^ 2 * Bmax ^ 2 * Z1 ^ 4 + 2 * (cMax * u * Bmax * Z1 ^ 2) ^ 2)
  let C : ℝ := √Cb * Pfac * u * Bmax * Z1 ^ 2 +
    √CvA * √(2 * ((Bmax * Z1) ^ 2 + CvB)) +
    u * Z1 * √(2 * (2 * ((Bmax * Z1) ^ 2 + CvB) + CbiasB ^ 2)) +
    Qmax * √Cb * Pfac * u ^ 2 * Z1 ^ 2 +
    √Cd4 * √Cq +
    Qmax * √Cd4 * √Cd2 +
    Qmax * (2 * ((u * Z1) ^ 2 + CvA))
  refine ⟨C, by positivity, fun {p n} hn {K aNorm} hK0 hK ha0 hau hpn {powC} hpow {z} hz hz_bd ↦
    ?_⟩
  set s : ℝ := Zmax / z.im
  have hs : 1 ≤ s := one_le_s_of_norm_le hz hz_bd
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hninv1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
  have hBb : ‖z‖ / z.im ≤ s := div_le_div_of_nonneg_right hz_bd hz.le
  have hyinv : z.im⁻¹ = Z1 * s := by dsimp only [Z1, s]; field_simp [hZ.ne', hz.ne']
  have hnr_half := rpow_neg_half_le_neg_third hn
  have hnr_inv := inv_nat_le_rpow_neg_half hn
  have hnr_inv3 : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(1 : ℝ) / 3) := hnr_inv.trans hnr_half
  have hsqrt_n := sqrt_inv_nat hn
  have hpow0 : aNorm ^ powC ≤ u1 := by
    calc aNorm ^ powC ≤ u1 ^ powC := pow_le_pow_left₀ ha0 (hau.trans hu1_geu) powC
      _ ≤ u1 ^ 1 := pow_le_pow_right₀ hu1_ge1 hpow
      _ = u1 := pow_one u1
  have hpow1 : aNorm ^ (powC + 1) ≤ u1 ^ 2 := by
    rw [pow_succ, sq]
    exact mul_le_mul hpow0 (hau.trans hu1_geu) ha0 (by positivity)
  have hbNorm_le : aNorm ^ (powC + 1) / z.im ≤ Bmax * s := by
    rw [div_eq_mul_inv, hyinv]
    calc aNorm ^ (powC + 1) * (Z1 * s) ≤ u1 ^ 2 * (Z1 * s) := by gcongr
      _ = Bmax * s := by dsimp only [Bmax]; ring
  have hqDet_le : ((p : ℝ) / (n : ℝ)) * aNorm ^ (powC + 1) / z.im ^ 2 ≤ Qmax * s ^ 2 := by
    rw [div_eq_mul_inv _ (z.im ^ 2), ← inv_pow z.im 2, hyinv, mul_pow Z1 s 2]
    calc ((p : ℝ) / (n : ℝ)) * aNorm ^ (powC + 1) * (Z1 ^ 2 * s ^ 2)
        ≤ cMax * u1 ^ 2 * (Z1 ^ 2 * s ^ 2) := by gcongr
      _ = Qmax * s ^ 2 := by dsimp only [Qmax]; ring
  have hbr := bracket_collapse hc hu hZ ha0 hau hpn hz hz_bd
  have hvarA : 4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 4 * (‖z‖ / z.im) ^ 2 *
      (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) / z.im ^ 4 ≤
      CvA * s ^ 10 := by
    rw [div_eq_mul_inv _ (z.im ^ 4), ← inv_pow z.im 4, hyinv, mul_pow Z1 s 4]
    calc 4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 4 * (‖z‖ / z.im) ^ 2 *
          (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) *
          (Z1 ^ 4 * s ^ 4)
        ≤ 4 * M₄ * cMax * u ^ 4 * s ^ 2 * ((1 + cMax ^ 2 * u ^ 2 * Z1 ^ 2) * s ^ 4) *
            (Z1 ^ 4 * s ^ 4) := by gcongr
      _ = CvA * s ^ 10 := by dsimp only [CvA]; ring
  have hvarB : 4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 * (aNorm ^ (powC + 1) / z.im) ^ 2 *
      (‖z‖ / z.im) ^ 2 *
      (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) / z.im ^ 4 ≤
      CvB * s ^ 12 := by
    rw [div_eq_mul_inv _ (z.im ^ 4), ← inv_pow z.im 4, hyinv, mul_pow Z1 s 4]
    calc 4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 * (aNorm ^ (powC + 1) / z.im) ^ 2 *
          (‖z‖ / z.im) ^ 2 *
          (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) *
          (Z1 ^ 4 * s ^ 4)
        ≤ 4 * M₄ * cMax * u ^ 2 * (Bmax * s) ^ 2 * s ^ 2 *
            ((1 + cMax ^ 2 * u ^ 2 * Z1 ^ 2) * s ^ 4) * (Z1 ^ 4 * s ^ 4) := by gcongr
      _ = CvB * s ^ 12 := by dsimp only [CvB]; ring
  have hbeta := sqrt_betaErrSq_le hCb_nn hn hz hz_bd (hCb hn ha0 hau hpn hz hz_bd)
  have hbiasB : (‖z‖ / z.im) * aNorm * (aNorm ^ (powC + 1) / z.im) / ((n : ℝ) * z.im ^ 2) +
      √(betaErrSq p n M₄ aNorm z) *
        √(4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 * (aNorm ^ (powC + 1) / z.im) ^ 2 /
            ((n : ℝ) * z.im ^ 4) +
          2 * (((p : ℝ) / (n : ℝ)) * aNorm * (aNorm ^ (powC + 1) / z.im) / z.im ^ 2) ^ 2) ≤
      CbiasB * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 10 := by
    have h1 : (‖z‖ / z.im) * aNorm * (aNorm ^ (powC + 1) / z.im) / ((n : ℝ) * z.im ^ 2) ≤
        (u * Bmax * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 10 := by
      have hs4 : s ^ 4 ≤ s ^ 10 := pow_le_pow_right₀ hs (by norm_num)
      rw [div_eq_mul_inv _ ((n : ℝ) * z.im ^ 2), mul_inv, ← inv_pow z.im 2, hyinv, mul_pow Z1 s 2]
      calc (‖z‖ / z.im) * aNorm * (aNorm ^ (powC + 1) / z.im) * ((n : ℝ)⁻¹ * (Z1 ^ 2 * s ^ 2))
          ≤ s * u * (Bmax * s) * ((n : ℝ) ^ (-(1 : ℝ) / 2) * (Z1 ^ 2 * s ^ 2)) := by gcongr
        _ = (u * Bmax * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 4 := by ring
        _ ≤ _ := by gcongr
    have h2 : √(4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 * (aNorm ^ (powC + 1) / z.im) ^ 2 /
          ((n : ℝ) * z.im ^ 4) +
        2 * (((p : ℝ) / (n : ℝ)) * aNorm * (aNorm ^ (powC + 1) / z.im) / z.im ^ 2) ^ 2) ≤
        √(4 * M₄ * cMax * u ^ 2 * Bmax ^ 2 * Z1 ^ 4 + 2 * (cMax * u * Bmax * Z1 ^ 2) ^ 2) *
          s ^ 3 := by
      have hin : 4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 * (aNorm ^ (powC + 1) / z.im) ^ 2 /
            ((n : ℝ) * z.im ^ 4) +
          2 * (((p : ℝ) / (n : ℝ)) * aNorm * (aNorm ^ (powC + 1) / z.im) / z.im ^ 2) ^ 2 ≤
          (4 * M₄ * cMax * u ^ 2 * Bmax ^ 2 * Z1 ^ 4 + 2 * (cMax * u * Bmax * Z1 ^ 2) ^ 2) *
            (s ^ 3) ^ 2 := by
        rw [div_eq_mul_inv _ ((n : ℝ) * z.im ^ 4), mul_inv, ← inv_pow z.im 4,
          div_eq_mul_inv _ (z.im ^ 2), ← inv_pow z.im 2, hyinv, mul_pow Z1 s 4, mul_pow Z1 s 2]
        calc 4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 * (aNorm ^ (powC + 1) / z.im) ^ 2 *
                ((n : ℝ)⁻¹ * (Z1 ^ 4 * s ^ 4)) +
              2 * (((p : ℝ) / (n : ℝ)) * aNorm * (aNorm ^ (powC + 1) / z.im) *
                (Z1 ^ 2 * s ^ 2)) ^ 2
            ≤ 4 * M₄ * cMax * u ^ 2 * (Bmax * s) ^ 2 * (1 * (Z1 ^ 4 * s ^ 4)) +
              2 * (cMax * u * (Bmax * s) * (Z1 ^ 2 * s ^ 2)) ^ 2 := by gcongr
          _ = (4 * M₄ * cMax * u ^ 2 * Bmax ^ 2 * Z1 ^ 4 + 2 * (cMax * u * Bmax * Z1 ^ 2) ^ 2) *
                (s ^ 3) ^ 2 := by ring
      calc _ ≤ √((4 * M₄ * cMax * u ^ 2 * Bmax ^ 2 * Z1 ^ 4 +
                2 * (cMax * u * Bmax * Z1 ^ 2) ^ 2) * (s ^ 3) ^ 2) := Real.sqrt_le_sqrt hin
        _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    calc _ ≤ (u * Bmax * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 10 +
            (√Cb * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 7) *
              (√(4 * M₄ * cMax * u ^ 2 * Bmax ^ 2 * Z1 ^ 4 +
                2 * (cMax * u * Bmax * Z1 ^ 2) ^ 2) * s ^ 3) :=
          add_le_add h1 (mul_le_mul hbeta h2 (Real.sqrt_nonneg _) (by positivity))
      _ = CbiasB * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 10 := by dsimp only [CbiasB]; ring
  have hd4 : √(deltaFourthErr p n K M₄ aNorm z) ≤ √Cd4 * (n : ℝ) ^ (-(5 : ℝ) / 6) * s ^ 6 := by
    have hsqrt_53 : √((n : ℝ) ^ (-(5 : ℝ) / 3)) = (n : ℝ) ^ (-(5 : ℝ) / 6) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; norm_num
    calc √(deltaFourthErr p n K M₄ aNorm z)
        ≤ √(Cd4 * (n : ℝ) ^ (-(5 : ℝ) / 3) * s ^ 12) :=
          Real.sqrt_le_sqrt (hCd4 hn hK0 hK ha0 hau hpn hz hz_bd)
      _ = √Cd4 * √((n : ℝ) ^ (-(5 : ℝ) / 3)) * √((s ^ 6) ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hCd4_nn,
            show s ^ 12 = (s ^ 6) ^ 2 by ring]
      _ = √Cd4 * (n : ℝ) ^ (-(5 : ℝ) / 6) * s ^ 6 := by
          rw [hsqrt_53, Real.sqrt_sq (by positivity)]
  have hprod_n : (n : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 6) * (n : ℝ) ^ (-(1 : ℝ) / 2) =
      (n : ℝ) ^ (-(1 : ℝ) / 3) := by
    calc (n : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 6) * (n : ℝ) ^ (-(1 : ℝ) / 2)
        = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 6) * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
            rw [Real.rpow_one]
      _ = (n : ℝ) ^ ((1 : ℝ) + (-(5 : ℝ) / 6) + (-(1 : ℝ) / 2)) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      _ = (n : ℝ) ^ (-(1 : ℝ) / 3) := by congr 1; norm_num
  rw [edgeTraceRemBound_def]
  dsimp only
  have hR1 : (‖z‖ / z.im) * √(betaErrSq p n M₄ aNorm z) *
      √(2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) *
        (aNorm * (aNorm ^ (powC + 1) / z.im / z.im ^ 2)) ^ 2) / (n : ℝ) ≤
      (√Cb * Pfac * u * Bmax * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 19 := by
    have hs11 : s ^ 11 ≤ s ^ 19 := pow_le_pow_right₀ hs (by norm_num)
    rw [mul_div_assoc]
    have hp1 := p_sqrt_collapse hn hc hM4 hpn
      (show 0 ≤ aNorm * (aNorm ^ (powC + 1) / z.im / z.im ^ 2) by positivity)
    have hX : aNorm * (aNorm ^ (powC + 1) / z.im / z.im ^ 2) ≤ u * Bmax * Z1 ^ 2 * s ^ 3 := by
      rw [div_eq_mul_inv _ (z.im ^ 2), ← inv_pow z.im 2, hyinv, mul_pow Z1 s 2]
      calc aNorm * ((aNorm ^ (powC + 1) / z.im) * (Z1 ^ 2 * s ^ 2))
          ≤ u * ((Bmax * s) * (Z1 ^ 2 * s ^ 2)) := by gcongr
        _ = u * Bmax * Z1 ^ 2 * s ^ 3 := by ring
    calc _ ≤ (s * (√Cb * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 7)) *
            (Pfac * (u * Bmax * Z1 ^ 2 * s ^ 3)) :=
          mul_le_mul (mul_le_mul hBb hbeta (Real.sqrt_nonneg _) (by positivity))
            (hp1.trans (by gcongr)) (by positivity) (by positivity)
      _ = (√Cb * Pfac * u * Bmax * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 11 := by ring
      _ ≤ (√Cb * Pfac * u * Bmax * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 19 := by gcongr
  have hR2 : (‖z‖ / z.im) ^ 2 *
      √(4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 4 * (‖z‖ / z.im) ^ 2 *
        (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) / z.im ^ 4 /
        (n : ℝ) ^ 2) *
      √(2 * ((aNorm ^ (powC + 1) / z.im / z.im) ^ 2 +
        4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 * (aNorm ^ (powC + 1) / z.im) ^ 2 *
          (‖z‖ / z.im) ^ 2 *
          (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) / z.im ^ 4)) ≤
      (√CvA * √(2 * ((Bmax * Z1) ^ 2 + CvB))) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 19 := by
    have hs13 : s ^ 13 ≤ s ^ 19 := pow_le_pow_right₀ hs (by norm_num)
    have hA_sq : √(4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 4 * (‖z‖ / z.im) ^ 2 *
        (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) / z.im ^ 4 /
        (n : ℝ) ^ 2) ≤ √CvA * (n : ℝ)⁻¹ * s ^ 5 := by
      calc _ ≤ √(CvA * s ^ 10 / (n : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hvarA (by positivity))
        _ = √(CvA * ((n : ℝ)⁻¹ * s ^ 5) ^ 2) := by congr 1; ring
        _ = √CvA * ((n : ℝ)⁻¹ * s ^ 5) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        _ = √CvA * (n : ℝ)⁻¹ * s ^ 5 := by ring
    have hB_sq : √(2 * ((aNorm ^ (powC + 1) / z.im / z.im) ^ 2 +
        4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 * (aNorm ^ (powC + 1) / z.im) ^ 2 *
          (‖z‖ / z.im) ^ 2 *
          (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) / z.im ^ 4)) ≤
        √(2 * ((Bmax * Z1) ^ 2 + CvB)) * s ^ 6 := by
      have hb2 : (aNorm ^ (powC + 1) / z.im / z.im) ^ 2 ≤ (Bmax * Z1) ^ 2 * s ^ 12 := by
        have hs4 : s ^ 4 ≤ s ^ 12 := pow_le_pow_right₀ hs (by norm_num)
        rw [div_eq_mul_inv (aNorm ^ _ / _), hyinv]
        calc ((aNorm ^ (powC + 1) / z.im) * (Z1 * s)) ^ 2
            ≤ (Bmax * s * (Z1 * s)) ^ 2 := by gcongr
          _ = (Bmax * Z1) ^ 2 * s ^ 4 := by ring
          _ ≤ _ := by gcongr
      calc _ ≤ √(2 * ((Bmax * Z1) ^ 2 * s ^ 12 + CvB * s ^ 12)) :=
            Real.sqrt_le_sqrt (by linarith [hb2, hvarB])
        _ = √((2 * ((Bmax * Z1) ^ 2 + CvB)) * (s ^ 6) ^ 2) := by congr 1; ring
        _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    calc _ ≤ s ^ 2 * (√CvA * (n : ℝ)⁻¹ * s ^ 5) * (√(2 * ((Bmax * Z1) ^ 2 + CvB)) * s ^ 6) :=
          mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hBb 2) hA_sq (Real.sqrt_nonneg _)
            (by positivity)) hB_sq (Real.sqrt_nonneg _) (by positivity)
      _ = (√CvA * √(2 * ((Bmax * Z1) ^ 2 + CvB))) * (n : ℝ)⁻¹ * s ^ 13 := by ring
      _ ≤ (√CvA * √(2 * ((Bmax * Z1) ^ 2 + CvB))) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 19 := by gcongr
  have hR3 : (‖z‖ / z.im) ^ 2 * (aNorm / z.im) *
      √(2 * (2 * ((aNorm ^ (powC + 1) / z.im / z.im) ^ 2 +
        4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 * (aNorm ^ (powC + 1) / z.im) ^ 2 *
          (‖z‖ / z.im) ^ 2 *
          (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) / z.im ^ 4) /
        (n : ℝ) ^ 2 +
        ((‖z‖ / z.im) * aNorm * (aNorm ^ (powC + 1) / z.im) / ((n : ℝ) * z.im ^ 2) +
          √(betaErrSq p n M₄ aNorm z) *
            √(4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 * (aNorm ^ (powC + 1) / z.im) ^ 2 /
                ((n : ℝ) * z.im ^ 4) +
              2 * (((p : ℝ) / (n : ℝ)) * aNorm * (aNorm ^ (powC + 1) / z.im) / z.im ^ 2) ^ 2)) ^
          2)) ≤
      (u * Z1 * √(2 * (2 * ((Bmax * Z1) ^ 2 + CvB) + CbiasB ^ 2))) *
        (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 19 := by
    have hs13 : s ^ 13 ≤ s ^ 19 := pow_le_pow_right₀ hs (by norm_num)
    have hrad := remBound_r3_rad hn hz hs (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) hbNorm_le hyinv hvarB (by positivity) hbiasB
    have ha_y : aNorm / z.im ≤ u * Z1 * s := by
      rw [div_eq_mul_inv, hyinv]
      calc aNorm * (Z1 * s) ≤ u * (Z1 * s) := by gcongr
        _ = u * Z1 * s := by ring
    calc _ ≤ s ^ 2 * (u * Z1 * s) *
            (√(2 * (2 * ((Bmax * Z1) ^ 2 + CvB) + CbiasB ^ 2)) *
              (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 10) :=
          mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hBb 2) ha_y (by positivity)
            (by positivity)) hrad (Real.sqrt_nonneg _) (by positivity)
      _ = (u * Z1 * √(2 * (2 * ((Bmax * Z1) ^ 2 + CvB) + CbiasB ^ 2))) *
            (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 13 := by ring
      _ ≤ (u * Z1 * √(2 * (2 * ((Bmax * Z1) ^ 2 + CvB) + CbiasB ^ 2))) *
            (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 19 := by gcongr
  have hR4 : (‖z‖ / z.im) ^ 2 * (((p : ℝ) / (n : ℝ)) * aNorm ^ (powC + 1) / z.im ^ 2) *
      √(betaErrSq p n M₄ aNorm z) *
      √(2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) * (aNorm * (aNorm / z.im ^ 2)) ^ 2) / (n : ℝ) ≤
      (Qmax * √Cb * Pfac * u ^ 2 * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 19 := by
    have hs13 : s ^ 13 ≤ s ^ 19 := pow_le_pow_right₀ hs (by norm_num)
    rw [mul_div_assoc]
    have hp4 := p_sqrt_collapse hn hc hM4 hpn
      (show 0 ≤ aNorm * (aNorm / z.im ^ 2) by positivity)
    have hX : aNorm * (aNorm / z.im ^ 2) ≤ u ^ 2 * Z1 ^ 2 * s ^ 2 := by
      rw [div_eq_mul_inv _ (z.im ^ 2), ← inv_pow z.im 2, hyinv, mul_pow Z1 s 2]
      calc aNorm * (aNorm * (Z1 ^ 2 * s ^ 2)) ≤ u * (u * (Z1 ^ 2 * s ^ 2)) := by gcongr
        _ = u ^ 2 * Z1 ^ 2 * s ^ 2 := by ring
    calc _ ≤ (s ^ 2 * (Qmax * s ^ 2) * (√Cb * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 7)) *
            (Pfac * (u ^ 2 * Z1 ^ 2 * s ^ 2)) :=
          mul_le_mul (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hBb 2) hqDet_le
            (by positivity) (by positivity)) hbeta (Real.sqrt_nonneg _) (by positivity))
            (hp4.trans (by gcongr)) (by positivity) (by positivity)
      _ = (Qmax * √Cb * Pfac * u ^ 2 * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 13 := by ring
      _ ≤ (Qmax * √Cb * Pfac * u ^ 2 * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 19 := by gcongr
  have hR5 : (‖z‖ / z.im) ^ 3 * (n : ℝ) * √(deltaFourthErr p n K M₄ aNorm z) *
      √(quadTraceErrSq p n M₄ aNorm (aNorm ^ powC / z.im) z) ≤
      (√Cd4 * √Cq) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 19 := by
    have hc_bd : aNorm ^ powC / z.im ≤ (u1 * Z1) * s := by
      rw [div_eq_mul_inv, hyinv]
      calc aNorm ^ powC * (Z1 * s) ≤ u1 * (Z1 * s) := by gcongr
        _ = (u1 * Z1) * s := by ring
    have hq : √(quadTraceErrSq p n M₄ aNorm (aNorm ^ powC / z.im) z) ≤
        √Cq * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 10 := by
      calc _ ≤ √(Cq * (n : ℝ)⁻¹ * s ^ 20) :=
            Real.sqrt_le_sqrt (hCq hn ha0 hau hpn hz hz_bd (by positivity) hc_bd)
        _ = √Cq * √((n : ℝ)⁻¹) * √((s ^ 10) ^ 2) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hCq_nn,
              show s ^ 20 = (s ^ 10) ^ 2 by ring]
        _ = √Cq * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 10 := by
            rw [hsqrt_n, Real.sqrt_sq (by positivity)]
    calc _ ≤ s ^ 3 * (n : ℝ) * (√Cd4 * (n : ℝ) ^ (-(5 : ℝ) / 6) * s ^ 6) *
            (√Cq * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 10) := by gcongr
      _ = (√Cd4 * √Cq) * ((n : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 6) * (n : ℝ) ^ (-(1 : ℝ) / 2)) *
            s ^ 19 := by ring
      _ = (√Cd4 * √Cq) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 19 := by rw [hprod_n]
  have hR6 : (‖z‖ / z.im) ^ 4 * (n : ℝ) * (((p : ℝ) / (n : ℝ)) * aNorm ^ (powC + 1) / z.im ^ 2) *
      √(deltaFourthErr p n K M₄ aNorm z) * √(deltaSqErr p n M₄ aNorm z) ≤
      (Qmax * √Cd4 * √Cd2) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 19 := by
    have hs17 : s ^ 17 ≤ s ^ 19 := pow_le_pow_right₀ hs (by norm_num)
    have hd2 : √(deltaSqErr p n M₄ aNorm z) ≤ √Cd2 * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 5 := by
      calc _ ≤ √(Cd2 * (n : ℝ)⁻¹ * s ^ 10) := Real.sqrt_le_sqrt (hCd2 hn ha0 hau hpn hz hz_bd)
        _ = √Cd2 * √((n : ℝ)⁻¹) * √((s ^ 5) ^ 2) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hCd2_nn,
              show s ^ 10 = (s ^ 5) ^ 2 by ring]
        _ = √Cd2 * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 5 := by
            rw [hsqrt_n, Real.sqrt_sq (by positivity)]
    calc _ ≤ s ^ 4 * (n : ℝ) * (Qmax * s ^ 2) * (√Cd4 * (n : ℝ) ^ (-(5 : ℝ) / 6) * s ^ 6) *
            (√Cd2 * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 5) := by gcongr
      _ = (Qmax * √Cd4 * √Cd2) * ((n : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 6) * (n : ℝ) ^ (-(1 : ℝ) / 2)) *
            s ^ 17 := by ring
      _ = (Qmax * √Cd4 * √Cd2) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 17 := by rw [hprod_n]
      _ ≤ (Qmax * √Cd4 * √Cd2) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 19 := by gcongr
  have hR7 : (‖z‖ / z.im) ^ 3 * (((p : ℝ) / (n : ℝ)) * aNorm ^ (powC + 1) / z.im ^ 2) *
      (2 * ((aNorm / z.im) ^ 2 +
        4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 4 * (‖z‖ / z.im) ^ 2 *
          (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) / z.im ^ 4) /
        (n : ℝ)) ≤
      (Qmax * (2 * ((u * Z1) ^ 2 + CvA))) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 19 := by
    have hs15 : s ^ 15 ≤ s ^ 19 := pow_le_pow_right₀ hs (by norm_num)
    have ha2 : (aNorm / z.im) ^ 2 ≤ (u * Z1) ^ 2 * s ^ 10 := by
      have hs2 : s ^ 2 ≤ s ^ 10 := pow_le_pow_right₀ hs (by norm_num)
      rw [div_eq_mul_inv, hyinv]
      calc (aNorm * (Z1 * s)) ^ 2 ≤ (u * (Z1 * s)) ^ 2 := by gcongr
        _ = (u * Z1) ^ 2 * s ^ 2 := by ring
        _ ≤ _ := by gcongr
    have hfac : 2 * ((aNorm / z.im) ^ 2 +
          4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 4 * (‖z‖ / z.im) ^ 2 *
            (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) / z.im ^ 4) /
          (n : ℝ) ≤ (2 * ((u * Z1) ^ 2 + CvA)) * (n : ℝ)⁻¹ * s ^ 10 := by
      rw [div_eq_mul_inv (2 * _)]
      calc _ ≤ 2 * ((u * Z1) ^ 2 * s ^ 10 + CvA * s ^ 10) * (n : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith [ha2, hvarA]) (by positivity)
        _ = (2 * ((u * Z1) ^ 2 + CvA)) * (n : ℝ)⁻¹ * s ^ 10 := by ring
    calc _ ≤ s ^ 3 * (Qmax * s ^ 2) * ((2 * ((u * Z1) ^ 2 + CvA)) * (n : ℝ)⁻¹ * s ^ 10) :=
          mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hBb 3) hqDet_le
            (by positivity) (by positivity)) hfac (by positivity) (by positivity)
      _ = (Qmax * (2 * ((u * Z1) ^ 2 + CvA))) * (n : ℝ)⁻¹ * s ^ 15 := by ring
      _ ≤ (Qmax * (2 * ((u * Z1) ^ 2 + CvA))) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 19 := by gcongr
  calc _ ≤ (√Cb * Pfac * u * Bmax * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 19 +
            (√CvA * √(2 * ((Bmax * Z1) ^ 2 + CvB))) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 19 +
            (u * Z1 * √(2 * (2 * ((Bmax * Z1) ^ 2 + CvB) + CbiasB ^ 2))) *
              (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 19 +
            (Qmax * √Cb * Pfac * u ^ 2 * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 19 +
            (√Cd4 * √Cq) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 19 +
            (Qmax * √Cd4 * √Cd2) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 19 +
            (Qmax * (2 * ((u * Z1) ^ 2 + CvA))) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 19 :=
          add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hR1 hR2) hR3) hR4)
            hR5) hR6) hR7
    _ = C * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 19 := sum7_mul _ _ _ _ _ _ _ _ _

/-- Uniform polynomial-in-`(Zmax / y)` collapse of `edgeTraceErr`. -/
theorem edgeTraceErr_collapse {cMax u M₄ CK cJ Zmax : ℝ}
    (hc : 0 ≤ cMax) (hu : 0 ≤ u) (hM4 : 0 ≤ M₄) (hCK : 0 ≤ CK) (hcJ : 0 < cJ) (hZ : 0 < Zmax) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p n : ℕ}, 0 < n → ∀ {K aNorm : ℝ},
      0 ≤ K → K ≤ CK * (n : ℝ) ^ ((1 : ℝ) / 3) →
      0 ≤ aNorm → aNorm ≤ u → (p : ℝ) / (n : ℝ) ≤ cMax →
      ∀ {powC : ℕ}, powC ≤ 1 → ∀ {z : ℂ}, 0 < z.im → ‖z‖ ≤ Zmax →
      edgeTraceErr p n K M₄ aNorm cJ powC z ≤
        C * (n : ℝ) ^ (-(1 : ℝ) / 3) * (Zmax / z.im) ^ 24 := by
  let Z1 := Zmax⁻¹
  let u1 := max 1 u
  have hu1_ge1 : 1 ≤ u1 := le_max_left 1 u
  have hu1_geu : u ≤ u1 := le_max_right 1 u
  let Bmax := u1 ^ 2 * Z1
  let Qmax := cMax * u1 ^ 2 * Z1 ^ 2
  obtain ⟨Ct1, hCt1_nn, hCt1⟩ := twoResErr_collapse hc hu hM4 hZ (show 0 ≤ Bmax by positivity)
  obtain ⟨Ct2, hCt2_nn, hCt2⟩ := twoResErr_collapse hc hu hM4 hZ hu
  obtain ⟨Ck1, hCk1_nn, hCk1⟩ := kurtosisErr_collapse hc hu hM4 hZ (show 0 ≤ u1 * Z1 by positivity)
  obtain ⟨Ck2, hCk2_nn, hCk2⟩ := kurtosisErr_collapse hc hu hM4 hZ zero_le_one
  obtain ⟨Crem, hCrem_nn, hCrem⟩ := edgeTraceRemBound_collapse hc hu hM4 hCK hZ
  let C : ℝ := (2 * u * Bmax * Z1 ^ 2 + cJ⁻¹ * Ct1) + Ck1 +
    Qmax * (2 * u ^ 2 * Z1 ^ 2 + cJ⁻¹ * Ct2) + Qmax * Ck2 + Crem
  refine ⟨C, by positivity, fun {p n} hn {K aNorm} hK0 hK ha0 hau hpn {powC} hpow {z} hz hz_bd ↦
    ?_⟩
  set s : ℝ := Zmax / z.im
  have hs : 1 ≤ s := one_le_s_of_norm_le hz hz_bd
  have hyinv : z.im⁻¹ = Z1 * s := by dsimp only [Z1, s]; field_simp [hZ.ne', hz.ne']
  have hBb : ‖z‖ / z.im ≤ s := div_le_div_of_nonneg_right hz_bd hz.le
  have hnr_half := rpow_neg_half_le_neg_third hn
  have hnr_inv3 : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(1 : ℝ) / 3) :=
    (inv_nat_le_rpow_neg_half hn).trans hnr_half
  have hpow0 : aNorm ^ powC ≤ u1 := by
    calc aNorm ^ powC ≤ u1 ^ powC := pow_le_pow_left₀ ha0 (hau.trans hu1_geu) powC
      _ ≤ u1 ^ 1 := pow_le_pow_right₀ hu1_ge1 hpow
      _ = u1 := pow_one u1
  have hpow1 : aNorm ^ (powC + 1) ≤ u1 ^ 2 := by
    rw [pow_succ, sq]
    exact mul_le_mul hpow0 (hau.trans hu1_geu) ha0 (by positivity)
  have hbNorm_le : aNorm ^ (powC + 1) / z.im ≤ Bmax * s := by
    rw [div_eq_mul_inv, hyinv]
    calc aNorm ^ (powC + 1) * (Z1 * s) ≤ u1 ^ 2 * (Z1 * s) := by gcongr
      _ = Bmax * s := by dsimp only [Bmax]; ring
  have hqDet_le : ((p : ℝ) / (n : ℝ)) * aNorm ^ (powC + 1) / z.im ^ 2 ≤ Qmax * s ^ 2 := by
    rw [div_eq_mul_inv _ (z.im ^ 2), ← inv_pow z.im 2, hyinv, mul_pow Z1 s 2]
    calc ((p : ℝ) / (n : ℝ)) * aNorm ^ (powC + 1) * (Z1 ^ 2 * s ^ 2)
        ≤ cMax * u1 ^ 2 * (Z1 ^ 2 * s ^ 2) := by gcongr
      _ = Qmax * s ^ 2 := by dsimp only [Qmax]; ring
  have hpow0_y : aNorm ^ powC / z.im ≤ (u1 * Z1) * s := by
    rw [div_eq_mul_inv, hyinv]
    calc aNorm ^ powC * (Z1 * s) ≤ u1 * (Z1 * s) := by gcongr
      _ = (u1 * Z1) * s := by ring
  rw [edgeTraceErr_def]
  dsimp only
  have hM1 : (‖z‖ / z.im) ^ 2 *
      (2 * aNorm * (aNorm ^ (powC + 1) / z.im) / ((n : ℝ) * z.im ^ 2) +
        cJ⁻¹ * twoResErr p n M₄ aNorm (aNorm ^ (powC + 1) / z.im) z) ≤
      (2 * u * Bmax * Z1 ^ 2 + cJ⁻¹ * Ct1) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 24 := by
    have h1 : 2 * aNorm * (aNorm ^ (powC + 1) / z.im) / ((n : ℝ) * z.im ^ 2) ≤
        (2 * u * Bmax * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 13 := by
      have hs3 : s ^ 3 ≤ s ^ 13 := pow_le_pow_right₀ hs (by norm_num)
      rw [div_eq_mul_inv _ ((n : ℝ) * z.im ^ 2), mul_inv, ← inv_pow z.im 2, hyinv, mul_pow Z1 s 2]
      calc 2 * aNorm * (aNorm ^ (powC + 1) / z.im) * ((n : ℝ)⁻¹ * (Z1 ^ 2 * s ^ 2))
          ≤ 2 * u * (Bmax * s) * ((n : ℝ) ^ (-(1 : ℝ) / 3) * (Z1 ^ 2 * s ^ 2)) := by gcongr
        _ = (2 * u * Bmax * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 3 := by ring
        _ ≤ _ := by gcongr
    have h2 : cJ⁻¹ * twoResErr p n M₄ aNorm (aNorm ^ (powC + 1) / z.im) z ≤
        (cJ⁻¹ * Ct1) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 13 := by
      calc _ ≤ cJ⁻¹ * (Ct1 * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 13) :=
            mul_le_mul_of_nonneg_left
              (hCt1 hn ha0 hau hpn hz hz_bd (by positivity) hbNorm_le) (by positivity)
        _ = (cJ⁻¹ * Ct1) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 13 := by ring
        _ ≤ _ := by gcongr
    have hs15 : s ^ 15 ≤ s ^ 24 := pow_le_pow_right₀ hs (by norm_num)
    calc _ ≤ s ^ 2 * ((2 * u * Bmax * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 13 +
            (cJ⁻¹ * Ct1) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 13) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hBb 2) (add_le_add h1 h2)
            (by
              have : 0 ≤ twoResErr p n M₄ aNorm (aNorm ^ (powC + 1) / z.im) z := by
                rw [twoResErr_def]; positivity
              positivity) (by positivity)
      _ = (2 * u * Bmax * Z1 ^ 2 + cJ⁻¹ * Ct1) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 15 := by ring
      _ ≤ _ := by gcongr
  have hM2 : (‖z‖ / z.im) ^ 2 * kurtosisErr p n M₄ aNorm (aNorm ^ powC / z.im) z ≤
      Ck1 * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 24 := by
    have hs21 : s ^ 21 ≤ s ^ 24 := pow_le_pow_right₀ hs (by norm_num)
    calc _ ≤ s ^ 2 * (Ck1 * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 19) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hBb 2)
            (hCk1 hn ha0 hau hpn hz hz_bd (by positivity) hpow0_y)
            (kurtosisErr_nonneg hM4 ha0 (by positivity) hz) (by positivity)
      _ = Ck1 * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 21 := by ring
      _ ≤ Ck1 * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 24 := by gcongr
  have hM3 : (‖z‖ / z.im) ^ 3 * (((p : ℝ) / (n : ℝ)) * aNorm ^ (powC + 1) / z.im ^ 2) *
      (2 * aNorm * aNorm / ((n : ℝ) * z.im ^ 2) + cJ⁻¹ * twoResErr p n M₄ aNorm aNorm z) ≤
      (Qmax * (2 * u ^ 2 * Z1 ^ 2 + cJ⁻¹ * Ct2)) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 24 := by
    have h1 : 2 * aNorm * aNorm / ((n : ℝ) * z.im ^ 2) ≤
        (2 * u ^ 2 * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 13 := by
      have hs2 : s ^ 2 ≤ s ^ 13 := pow_le_pow_right₀ hs (by norm_num)
      rw [div_eq_mul_inv _ ((n : ℝ) * z.im ^ 2), mul_inv, ← inv_pow z.im 2, hyinv, mul_pow Z1 s 2]
      calc 2 * aNorm * aNorm * ((n : ℝ)⁻¹ * (Z1 ^ 2 * s ^ 2))
          ≤ 2 * u * u * ((n : ℝ) ^ (-(1 : ℝ) / 3) * (Z1 ^ 2 * s ^ 2)) := by gcongr
        _ = (2 * u ^ 2 * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 2 := by ring
        _ ≤ _ := by gcongr
    have h2 : cJ⁻¹ * twoResErr p n M₄ aNorm aNorm z ≤
        (cJ⁻¹ * Ct2) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 13 := by
      have ha_s : aNorm ≤ u * s := by nlinarith
      calc _ ≤ cJ⁻¹ * (Ct2 * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 13) :=
            mul_le_mul_of_nonneg_left (hCt2 hn ha0 hau hpn hz hz_bd ha0 ha_s) (by positivity)
        _ = (cJ⁻¹ * Ct2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 13 := by ring
        _ ≤ _ := by gcongr
    have hs18 : s ^ 18 ≤ s ^ 24 := pow_le_pow_right₀ hs (by norm_num)
    calc _ ≤ s ^ 3 * (Qmax * s ^ 2) *
            ((2 * u ^ 2 * Z1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 13 +
              (cJ⁻¹ * Ct2) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 13) :=
          mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hBb 3) hqDet_le
            (by positivity) (by positivity)) (add_le_add h1 h2)
            (by
              have : 0 ≤ twoResErr p n M₄ aNorm aNorm z := by rw [twoResErr_def]; positivity
              positivity) (by positivity)
      _ = (Qmax * (2 * u ^ 2 * Z1 ^ 2 + cJ⁻¹ * Ct2)) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 18 := by
          ring
      _ ≤ _ := by gcongr
  have hM4 : (‖z‖ / z.im) ^ 3 * (((p : ℝ) / (n : ℝ)) * aNorm ^ (powC + 1) / z.im ^ 2) *
      kurtosisErr p n M₄ aNorm 1 z ≤
      (Qmax * Ck2) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 24 := by
    have h1s : (1 : ℝ) ≤ 1 * s := by linarith
    calc _ ≤ s ^ 3 * (Qmax * s ^ 2) * (Ck2 * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 19) :=
          mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hBb 3) hqDet_le
            (by positivity) (by positivity))
            (hCk2 hn ha0 hau hpn hz hz_bd zero_le_one h1s)
            (kurtosisErr_nonneg hM4 ha0 zero_le_one hz) (by positivity)
      _ = (Qmax * Ck2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 24 := by ring
      _ ≤ (Qmax * Ck2) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 24 := by gcongr
  have hRem : edgeTraceRemBound p n K M₄ aNorm powC z ≤
      Crem * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 24 := by
    have hs19 : s ^ 19 ≤ s ^ 24 := pow_le_pow_right₀ hs (by norm_num)
    exact (hCrem hn hK0 hK ha0 hau hpn hpow hz hz_bd).trans (by gcongr)
  calc _ ≤ (2 * u * Bmax * Z1 ^ 2 + cJ⁻¹ * Ct1) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 24 +
            Ck1 * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 24 +
            (Qmax * (2 * u ^ 2 * Z1 ^ 2 + cJ⁻¹ * Ct2)) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 24 +
            (Qmax * Ck2) * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 24 +
            Crem * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 24 :=
          add_le_add (add_le_add (add_le_add (add_le_add hM1 hM2) hM3) hM4) hRem
    _ = C * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 24 := sum5_mul _ _ _ _ _ _ _

end ProbabilityTheory
