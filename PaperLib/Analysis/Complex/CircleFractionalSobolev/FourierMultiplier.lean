/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.CircleFractionalSobolev.Basic
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Hilbertian Fourier Multiplier and Exact `s = 1/2` Law on $W^{s,2}(\mathbb{T})$

Fourier-analytic characterization of the complex fractional Gagliardo--Sobolev space
$W^{s,2}(\mathbb{T}; \mathbb{C})$ on `AddCircle (2 * Real.pi)` for $0 < s < 1$, including the
Parseval identity for the Gagliardo seminorm, explicit two-sided multiplier bounds, the Hilbertian
inner product and isomorphism onto $\ell^2(\mathbb{Z}; \mathbb{C})$, the exact linear law at
$s = 1/2$, and strict non-proportionality to $|k|^{2s}$ for $s \neq 1/2$.

## Main declarations
* `Complex.circleGagliardoFourierEMultiplier`, `Complex.circleGagliardoFourierMultiplier`:
  extended and real-valued Gagliardo Fourier multipliers `ω_s(k)` and their sine interval-integral
  formula `circleGagliardoFourierMultiplier_eq_intervalIntegral`.
* `Complex.gagliardoCircleESeminorm_eq_tsum_fourierCoeff`,
  `Complex.CircleFracSobolev.seminorm_sq_eq_tsum_fourierCoeff`,
  `Complex.CircleFracSobolev.norm_lp_sq_add_seminorm_sq_eq_tsum`: Parseval representation of the
  $W^{s,2}$ seminorm and squared norm.
* `Complex.circleGagliardoFourierMultiplier_lower_bound`,
  `Complex.circleGagliardoFourierMultiplier_upper_bound`,
  `Complex.mem_circleFracSobolev_two_iff_summable_fourierCoeff`,
  `Complex.CircleFracSobolev.h2Inner`, `Complex.CircleFracSobolev.fourierHilbertEquiv`:
  two-sided $|k|^{2s}$ multiplier bounds, Fourier membership criterion, and Hilbert space
  equivalence.
* `Complex.circleGagliardoFourierMultiplier_half_eq`: exact identity
  `ω_{1/2}(k) = 4 * Real.pi ^ 2 * |(k : ℝ)|`.
* `Complex.circleGagliardoFourierMultiplier_two_div_one`,
  `Complex.circleGagliardoFourierMultiplier_ratio_gt_four_rpow`,
  `Complex.circleGagliardoFourierMultiplier_ratio_lt_four_rpow`,
  `Complex.not_exists_const_mul_eq_circleGagliardoFourierMultiplier`: exact ratio
  `ω_s(2) / ω_s(1) = 4 / (3 - 2 * s)` and non-proportionality away from $s = 1/2$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate ComplexInnerProductSpace Interval

namespace Complex

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

local instance : Fact (1 ≤ (2 : ℝ)) := ⟨one_le_two⟩

/-! ### Gagliardo Fourier multiplier `ω_s(k)` -/

section Multiplier

/-- Extended `ℝ≥0∞`-valued Gagliardo Fourier multiplier on `AddCircle (2 * Real.pi)`. -/
def circleGagliardoFourierEMultiplier (s : ℝ) (k : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * Real.pi) * ∫⁻ t : AddCircle (2 * Real.pi),
    ‖(AddCircle.toCircle (k • t) : ℂ) - 1‖ₑ ^ 2 /
      ‖(AddCircle.toCircle t : ℂ) - 1‖ₑ ^ (1 + 2 * s)

theorem circleGagliardoFourierEMultiplier_def (s : ℝ) (k : ℤ) :
    circleGagliardoFourierEMultiplier s k =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ t : AddCircle (2 * Real.pi),
        ‖(AddCircle.toCircle (k • t) : ℂ) - 1‖ₑ ^ 2 /
          ‖(AddCircle.toCircle t : ℂ) - 1‖ₑ ^ (1 + 2 * s) := rfl

/-- Real-valued Gagliardo Fourier multiplier `ω_s(k)` on `AddCircle (2 * Real.pi)`. -/
def circleGagliardoFourierMultiplier (s : ℝ) (k : ℤ) : ℝ :=
  2 * Real.pi * (∫⁻ t : AddCircle (2 * Real.pi),
    ‖(AddCircle.toCircle (k • t) : ℂ) - 1‖ₑ ^ 2 /
      ‖(AddCircle.toCircle t : ℂ) - 1‖ₑ ^ (1 + 2 * s)).toReal

theorem circleGagliardoFourierMultiplier_def (s : ℝ) (k : ℤ) :
    circleGagliardoFourierMultiplier s k =
      2 * Real.pi * (∫⁻ t : AddCircle (2 * Real.pi),
        ‖(AddCircle.toCircle (k • t) : ℂ) - 1‖ₑ ^ 2 /
          ‖(AddCircle.toCircle t : ℂ) - 1‖ₑ ^ (1 + 2 * s)).toReal := rfl

theorem toReal_circleGagliardoFourierEMultiplier (s : ℝ) (k : ℤ) :
    (circleGagliardoFourierEMultiplier s k).toReal = circleGagliardoFourierMultiplier s k := by
  rw [circleGagliardoFourierEMultiplier_def, circleGagliardoFourierMultiplier_def,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal Real.two_pi_pos.le]

theorem circleGagliardoFourierMultiplier_nonneg (s : ℝ) (k : ℤ) :
    0 ≤ circleGagliardoFourierMultiplier s k :=
  mul_nonneg Real.two_pi_pos.le ENNReal.toReal_nonneg

@[simp]
theorem circleGagliardoFourierEMultiplier_zero (s : ℝ) :
    circleGagliardoFourierEMultiplier s 0 = 0 := by
  simp [circleGagliardoFourierEMultiplier_def]

@[simp]
theorem circleGagliardoFourierMultiplier_zero (s : ℝ) :
    circleGagliardoFourierMultiplier s 0 = 0 := by
  rw [← toReal_circleGagliardoFourierEMultiplier, circleGagliardoFourierEMultiplier_zero,
    ENNReal.toReal_zero]

@[simp]
theorem circleGagliardoFourierEMultiplier_neg (s : ℝ) (k : ℤ) :
    circleGagliardoFourierEMultiplier s (-k) = circleGagliardoFourierEMultiplier s k := by
  rw [circleGagliardoFourierEMultiplier_def, circleGagliardoFourierEMultiplier_def]
  congr 1; refine lintegral_congr fun t ↦ ?_
  have h1 : (AddCircle.toCircle ((-k) • t) : ℂ) - 1 =
      conj ((AddCircle.toCircle (k • t) : ℂ) - 1) := by
    rw [neg_smul, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, map_sub, map_one]
  rw [show ‖(AddCircle.toCircle ((-k) • t) : ℂ) - 1‖ₑ =
    ‖(AddCircle.toCircle (k • t) : ℂ) - 1‖ₑ by
    rw [← ofReal_norm, ← ofReal_norm, h1, Complex.norm_conj] ]

@[simp]
theorem circleGagliardoFourierMultiplier_neg (s : ℝ) (k : ℤ) :
    circleGagliardoFourierMultiplier s (-k) = circleGagliardoFourierMultiplier s k := by
  rw [← toReal_circleGagliardoFourierEMultiplier, circleGagliardoFourierEMultiplier_neg,
    toReal_circleGagliardoFourierEMultiplier]

private lemma circleGagliardoFourierMultiplier_natAbs (s : ℝ) (k : ℤ) :
    circleGagliardoFourierMultiplier s k = circleGagliardoFourierMultiplier s k.natAbs := by
  rcases Int.natAbs_eq k with h | h
  · exact congrArg (circleGagliardoFourierMultiplier s) h
  · conv_lhs => rw [h, circleGagliardoFourierMultiplier_neg]

private lemma abs_intCast_eq_natAbs (k : ℤ) : |(k : ℝ)| = k.natAbs := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma sin_pos_of_mem_Ioc_half_pi {x : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2)) :
    0 < Real.sin x :=
  Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans_lt (half_lt_self Real.pi_pos))

/-- Interval integrability of `x ↦ Real.sin (n * x) ^ 2 / Real.sin x ^ (1 + 2 * s)` on
`(0, π / 2)` for `s < 1`. -/
theorem intervalIntegrable_sin_sq_div_sin_rpow {s : ℝ} (hs1 : s < 1) (n : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ Real.sin (n * x) ^ 2 / Real.sin x ^ (1 + 2 * s))
      volume 0 (Real.pi / 2) := by
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := Real.pi_div_two_pos.le
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi2]
  have hm : AEStronglyMeasurable
      (fun x : ℝ ↦ Real.sin (n * x) ^ 2 / Real.sin x ^ (1 + 2 * s))
      (volume.restrict (Ioc 0 (Real.pi / 2))) :=
    (ContinuousOn.div ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2
      |>.continuousOn) (ContinuousOn.rpow_const Real.continuous_sin.continuousOn fun x hx ↦
        Or.inl (sin_pos_of_mem_Ioc_half_pi hx).ne') fun x hx ↦
        (Real.rpow_pos_of_pos (sin_pos_of_mem_Ioc_half_pi hx) _).ne').aestronglyMeasurable
      measurableSet_Ioc
  by_cases hs_half : 0 ≤ 1 + 2 * s
  · set C : ℝ := (n : ℝ) ^ 2 * (Real.pi / 2) ^ (1 + 2 * s)
    have hdom := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := Real.pi / 2)
      (r := 1 - 2 * s) (by linarith)).const_mul C
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi2] at hdom
    refine hdom.mono' hm (ae_restrict_mem measurableSet_Ioc |>.mono fun x hx ↦ ?_)
    have hsin_pos : 0 < Real.sin x := sin_pos_of_mem_Ioc_half_pi hx
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Real.rpow_nonneg hsin_pos.le _))]
    have hnum : Real.sin (n * x) ^ 2 ≤ (n : ℝ) ^ 2 * x ^ 2 := by
      simpa [mul_pow, sq_abs] using sq_le_sq.mpr (Real.abs_sin_le_abs (x := (n : ℝ) * x))
    have hden := Real.rpow_le_rpow
      (mul_nonneg (div_pos zero_lt_two Real.pi_pos).le hx.1.le)
      (Real.mul_le_sin hx.1.le hx.2) hs_half
    have hden_pos : 0 < (2 / Real.pi * x) ^ (1 + 2 * s) :=
      Real.rpow_pos_of_pos (mul_pos (div_pos zero_lt_two Real.pi_pos) hx.1) _
    refine (div_le_div₀ (by positivity) hnum hden_pos hden).trans_eq ?_
    have h2pi : ((2 / Real.pi) ^ (1 + 2 * s))⁻¹ = (Real.pi / 2) ^ (1 + 2 * s) := by
      rw [← Real.inv_rpow (by positivity), inv_div]
    have hxpow : x ^ (2 : ℝ) * (x ^ (1 + 2 * s))⁻¹ = x ^ (1 - 2 * s) := by
      rw [← Real.rpow_neg hx.1.le, ← Real.rpow_add hx.1]; ring_nf
    rw [Real.mul_rpow (by positivity) hx.1.le, div_eq_mul_inv, mul_inv, h2pi, ← Real.rpow_two x]
    dsimp [C]; rw [← hxpow]; ring
  · push Not at hs_half
    have hdom := intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := Real.pi / 2)
      (c := (1 : ℝ))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi2] at hdom
    refine hdom.mono' hm (ae_restrict_mem measurableSet_Ioc |>.mono fun x hx ↦ ?_)
    have hsin_pos : 0 < Real.sin x := sin_pos_of_mem_Ioc_half_pi hx
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Real.rpow_nonneg hsin_pos.le _)),
      div_eq_mul_inv, ← Real.rpow_neg hsin_pos.le]
    simpa only [mul_one] using mul_le_mul (Real.sin_sq_le_one _)
      (Real.rpow_le_one hsin_pos.le (Real.sin_le_one x) (by linarith))
      (Real.rpow_nonneg hsin_pos.le _) zero_le_one

private lemma circleGagliardoFourierEMultiplier_eq_ofReal_intervalIntegral
    {s : ℝ} (hs1 : s < 1) (n : ℕ) :
    circleGagliardoFourierEMultiplier s (n : ℤ) =
      ENNReal.ofReal (2 * Real.pi * 2 ^ (3 - 2 * s) *
        ∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin (n * x) ^ 2 / Real.sin x ^ (1 + 2 * s)) := by
  let f₀ : ℝ → ℝ := fun x ↦ Real.sin (n * x) ^ 2 / Real.sin x ^ (1 + 2 * s)
  let g : ℝ → ℝ := fun t ↦
    2 ^ (1 - 2 * s) * (Real.sin (n * (t / 2)) ^ 2 / |Real.sin (t / 2)| ^ (1 + 2 * s))
  have hf₀_int := intervalIntegrable_sin_sq_div_sin_rpow hs1 n
  have hdiv_int : IntervalIntegrable (fun t : ℝ ↦ f₀ (t / 2)) volume 0 Real.pi := by
    have h := IntervalIntegrable.comp_mul_right hf₀_int (c := (2 : ℝ)⁻¹)
    rw [show (0 : ℝ) / (2 : ℝ)⁻¹ = 0 by simp,
      show Real.pi / 2 / (2 : ℝ)⁻¹ = Real.pi by ring] at h
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mpr
      (h.1.congr_fun (fun t _ ↦ by simp only [f₀, div_eq_mul_inv]) measurableSet_Ioc)
  have hg_pos_eq : EqOn g (fun t ↦ 2 ^ (1 - 2 * s) * f₀ (t / 2)) (Ioc 0 Real.pi) := fun t ht ↦ by
    have hsp := sin_pos_of_mem_Ioc_half_pi
      ⟨half_pos ht.1, div_le_div_of_nonneg_right ht.2 zero_le_two⟩
    simp only [g, f₀, abs_of_pos hsp]
  have hg_int_pos : IntervalIntegrable g volume 0 Real.pi :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mpr
      ((IntervalIntegrable.const_mul hdiv_int (2 ^ (1 - 2 * s))).1.congr_fun
        (fun t ht ↦ (hg_pos_eq ht).symm) measurableSet_Ioc)
  have hg_even : ∀ t : ℝ, g (-t) = g t := fun t ↦ by
    simp only [g, neg_div, Real.sin_neg, mul_neg, neg_sq, abs_neg]
  have hg_int_neg : IntervalIntegrable g volume (-Real.pi) 0 := by
    rw [IntervalIntegrable.iff_comp_neg, neg_zero, neg_neg]
    simpa only [hg_even] using hg_int_pos.symm
  have hg_int := hg_int_neg.trans hg_int_pos
  have hg_eval : ∫ t in (-Real.pi)..Real.pi, g t =
      2 ^ (3 - 2 * s) * ∫ x in (0 : ℝ)..(Real.pi / 2), f₀ x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hg_int_neg hg_int_pos]
    have hleft : ∫ t in (-Real.pi)..0, g t = ∫ t in (0 : ℝ)..Real.pi, g t := by
      simpa only [neg_zero, hg_even] using
        (intervalIntegral.integral_comp_neg g (a := 0) (b := Real.pi)).symm
    have hright : ∫ t in (0 : ℝ)..Real.pi, g t =
        2 ^ (1 - 2 * s) * (2 * ∫ x in (0 : ℝ)..(Real.pi / 2), f₀ x) := by
      have heq : ∫ t in (0 : ℝ)..Real.pi, g t =
          ∫ t in (0 : ℝ)..Real.pi, 2 ^ (1 - 2 * s) * f₀ (t / 2) := by
        rw [intervalIntegral.integral_of_le Real.pi_pos.le,
          intervalIntegral.integral_of_le Real.pi_pos.le]
        exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ hg_pos_eq ht
      rw [heq, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_div f₀ two_ne_zero, zero_div, smul_eq_mul]
    rw [hleft, hright, ← two_mul, ← mul_assoc, ← mul_assoc]
    congr 1
    calc (2 : ℝ) * 2 ^ (1 - 2 * s) * 2
        = (2 : ℝ) ^ (1 : ℝ) * 2 ^ (1 - 2 * s) * 2 ^ (1 : ℝ) := by norm_num
      _ = 2 ^ (3 - 2 * s) := by
          rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]; ring_nf
  have hl_eq : (∫⁻ t : AddCircle (2 * Real.pi),
      ‖(AddCircle.toCircle ((n : ℤ) • t) : ℂ) - 1‖ₑ ^ 2 /
        ‖(AddCircle.toCircle t : ℂ) - 1‖ₑ ^ (1 + 2 * s)) =
      ENNReal.ofReal (∫ t in (-Real.pi)..Real.pi, g t) := by
    rw [← AddCircle.lintegral_preimage (2 * Real.pi) (-Real.pi),
      show -Real.pi + 2 * Real.pi = Real.pi by ring]
    have hae : (fun t : ℝ ↦
        ‖(AddCircle.toCircle ((n : ℤ) • (t : AddCircle (2 * Real.pi))) : ℂ) - 1‖ₑ ^ 2 /
          ‖(AddCircle.toCircle (t : AddCircle (2 * Real.pi)) : ℂ) - 1‖ₑ ^ (1 + 2 * s)) =ᵐ[
        volume.restrict (Ioc (-Real.pi) Real.pi)] fun t : ℝ ↦ ENNReal.ofReal (g t) := by
      have h0 : ({0} : Set ℝ)ᶜ ∈ ae (volume.restrict (Ioc (-Real.pi) Real.pi)) :=
        compl_mem_ae_iff.mpr
          (le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton 0)) bot_le)
      filter_upwards [ae_restrict_mem measurableSet_Ioc, h0] with t ht ht0
      have hsin_ne : Real.sin (t / 2) ≠ 0 := by
        intro hs0; obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hs0
        have hm0 : m = 0 := by
          have h1 : (-1 : ℤ) < m := by
            exact_mod_cast (by nlinarith [Real.pi_pos, ht.1] : (-1 : ℝ) < m)
          have h2 : m < (1 : ℤ) := by
            exact_mod_cast (by nlinarith [Real.pi_pos, ht.2] : (m : ℝ) < 1)
          omega
        rw [hm0, Int.cast_zero, zero_mul] at hm
        exact ht0 (Set.mem_singleton_iff.mpr (by linarith))
      have hden_pos : 0 < 2 * |Real.sin (t / 2)| := mul_pos zero_lt_two (abs_pos.mpr hsin_ne)
      have hn_eq : ‖(AddCircle.toCircle ((n : ℤ) • (t : AddCircle (2 * Real.pi))) : ℂ) - 1‖ =
          2 * |Real.sin (n * (t / 2))| := by
        rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, Int.cast_natCast]
        simpa [circleChordDist_def, QuotientAddGroup.mk_zero, AddCircle.toCircle_zero,
          Circle.coe_one, mul_div_assoc] using circleChordDist_eq_two_mul_abs_sin ((n : ℝ) * t) 0
      have ht_eq : ‖(AddCircle.toCircle (t : AddCircle (2 * Real.pi)) : ℂ) - 1‖ =
          2 * |Real.sin (t / 2)| := by
        simpa [circleChordDist_def, QuotientAddGroup.mk_zero, AddCircle.toCircle_zero,
          Circle.coe_one] using circleChordDist_eq_two_mul_abs_sin t 0
      have hreal : (2 * |Real.sin (n * (t / 2))|) ^ 2 / (2 * |Real.sin (t / 2)|) ^ (1 + 2 * s) =
          g t := by
        dsimp [g]
        rw [mul_pow, sq_abs, Real.mul_rpow zero_le_two (abs_nonneg _), div_eq_mul_inv, mul_inv,
          show (2 : ℝ) ^ (2 : ℕ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_neg zero_le_two]
        have h2p : (2 : ℝ) ^ (2 : ℝ) * 2 ^ (-(1 + 2 * s)) = 2 ^ (1 - 2 * s) := by
          rw [← Real.rpow_add zero_lt_two]; ring_nf
        rw [← h2p]; ring
      rw [← ofReal_norm, ← ofReal_norm, hn_eq, ht_eq,
        ← ENNReal.ofReal_pow (mul_nonneg zero_le_two (abs_nonneg _)),
        ENNReal.ofReal_rpow_of_pos hden_pos,
        ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hden_pos _), hreal]
    rw [lintegral_congr_ae hae, intervalIntegral.integral_of_le
        (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
      ofReal_integral_eq_lintegral_ofReal hg_int.1 (ae_of_all _ fun t ↦ by
        dsimp [g]; positivity)]
  rw [circleGagliardoFourierEMultiplier_def, hl_eq, hg_eval,
    ← ENNReal.ofReal_mul Real.two_pi_pos.le]
  congr 1; ring

theorem circleGagliardoFourierEMultiplier_ne_top {s : ℝ} (hs1 : s < 1) (k : ℤ) :
    circleGagliardoFourierEMultiplier s k ≠ ⊤ := by
  have hk : circleGagliardoFourierEMultiplier s k =
      circleGagliardoFourierEMultiplier s (k.natAbs : ℤ) := by
    rcases Int.natAbs_eq k with h | h
    · exact congrArg (circleGagliardoFourierEMultiplier s) h
    · conv_lhs => rw [h, circleGagliardoFourierEMultiplier_neg]
  rw [hk, circleGagliardoFourierEMultiplier_eq_ofReal_intervalIntegral hs1 k.natAbs]
  exact ENNReal.ofReal_ne_top

theorem ofReal_circleGagliardoFourierMultiplier {s : ℝ} (hs1 : s < 1) (k : ℤ) :
    ENNReal.ofReal (circleGagliardoFourierMultiplier s k) =
      circleGagliardoFourierEMultiplier s k := by
  rw [← toReal_circleGagliardoFourierEMultiplier,
    ENNReal.ofReal_toReal (circleGagliardoFourierEMultiplier_ne_top hs1 k)]

/-- Exact half-angle sine interval-integral formula for `circleGagliardoFourierMultiplier`. -/
theorem circleGagliardoFourierMultiplier_eq_intervalIntegral {s : ℝ} (hs1 : s < 1) (n : ℕ) :
    circleGagliardoFourierMultiplier s n =
      2 * Real.pi * 2 ^ (3 - 2 * s) *
        ∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin (n * x) ^ 2 / Real.sin x ^ (1 + 2 * s) := by
  rw [← toReal_circleGagliardoFourierEMultiplier,
    circleGagliardoFourierEMultiplier_eq_ofReal_intervalIntegral hs1 n, ENNReal.toReal_ofReal]
  refine mul_nonneg (mul_nonneg Real.two_pi_pos.le (Real.rpow_nonneg zero_le_two _)) ?_
  exact intervalIntegral.integral_nonneg Real.pi_div_two_pos.le fun x hx ↦
    div_nonneg (sq_nonneg _) (Real.rpow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      hx.1 (hx.2.trans (half_le_self Real.pi_pos.le))) _)

end Multiplier

/-! ### Part (i): Parseval identity on $W^{s,2}(\mathbb{T})$ -/

section Parseval

private lemma summable_of_tsum_ofReal_ne_top {α : Type*} {f : α → ℝ}
    (hf_nn : ∀ a, 0 ≤ f a) (hf_fin : (∑' a, ENNReal.ofReal (f a)) ≠ ⊤) :
    Summable f := by
  have hcoe : (∑' a, ((f a).toNNReal : ℝ≥0∞)) ≠ ⊤ := by simpa only [ENNReal.ofReal] using hf_fin
  exact (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hcoe)).congr
    fun a ↦ Real.coe_toNNReal _ (hf_nn a)

private lemma ae_haarAddCircle_of_volume {α : Type*} {p q : AddCircle (2 * Real.pi) → α}
    (h : p =ᵐ[volume] q) : p =ᵐ[AddCircle.haarAddCircle] q := by
  rw [Filter.EventuallyEq, ae_iff, AddCircle.volume_eq_smul_haarAddCircle (T := 2 * Real.pi),
    smul_apply, smul_eq_mul, mul_eq_zero] at h
  exact ae_iff.mpr (h.resolve_left (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne')

private lemma integral_norm_sq_eq_tsum_fourierCoeff {u : AddCircle (2 * Real.pi) → ℂ}
    (hu : MemLp u 2 volume) :
    ∫ θ : AddCircle (2 * Real.pi), ‖u θ‖ ^ 2 =
      2 * Real.pi * ∑' k : ℤ, ‖fourierCoeff u k‖ ^ 2 := by
  have hu_haar := hu.haarAddCircle
  have hparseval := tsum_sq_fourierCoeff (hu_haar.toLp u)
  have hcoeff : ∀ k : ℤ, fourierCoeff (hu_haar.toLp u) k = fourierCoeff u k := fun k ↦
    congrFun (fourierCoeff_congr_ae hu_haar.coeFn_toLp) k
  simp_rw [hcoeff] at hparseval
  have hint_haar : ∫ θ : AddCircle (2 * Real.pi),
        ‖(hu_haar.toLp u) θ‖ ^ 2 ∂AddCircle.haarAddCircle =
      ∫ θ : AddCircle (2 * Real.pi), ‖u θ‖ ^ 2 ∂AddCircle.haarAddCircle :=
    integral_congr_ae (hu_haar.coeFn_toLp.mono fun θ hθ ↦ by dsimp only; rw [hθ])
  rw [hint_haar, AddCircle.integral_haarAddCircle, smul_eq_mul] at hparseval
  rw [hparseval, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]

private lemma lintegral_enorm_sq_eq_tsum_fourierCoeff {u : AddCircle (2 * Real.pi) → ℂ}
    (hu : MemLp u 2 volume) :
    ∫⁻ θ : AddCircle (2 * Real.pi), ‖u θ‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (2 * Real.pi) * ∑' k : ℤ, ENNReal.ofReal (‖fourierCoeff u k‖ ^ 2) := by
  have hu_haar := hu.haarAddCircle
  have hvol_int := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hsum_sq : Summable fun k : ℤ ↦ ‖fourierCoeff u k‖ ^ 2 :=
    (hasSum_sq_fourierCoeff (hu_haar.toLp u)).summable.congr fun k ↦ by
      rw [congrFun (fourierCoeff_congr_ae hu_haar.coeFn_toLp) k]
  have hl_eq : ∫⁻ θ : AddCircle (2 * Real.pi), ‖u θ‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (∫ θ : AddCircle (2 * Real.pi), ‖u θ‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hvol_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun θ ↦ by
      rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hl_eq, integral_norm_sq_eq_tsum_fourierCoeff hu, ENNReal.ofReal_mul Real.two_pi_pos.le,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_sq]

private lemma fourierCoeff_translate_sub {u : AddCircle (2 * Real.pi) → ℂ}
    (hu : MemLp u 2 volume) (t : AddCircle (2 * Real.pi)) (k : ℤ) :
    fourierCoeff (fun θ ↦ u (θ + t) - u θ) k =
      ((AddCircle.toCircle (k • t) : ℂ) - 1) * fourierCoeff u k := by
  have hu_haar : Integrable u AddCircle.haarAddCircle :=
    memLp_one_iff_integrable.mp (hu.haarAddCircle.mono_exponent one_le_two)
  have hut_haar : Integrable (fun θ ↦ u (θ + t)) AddCircle.haarAddCircle :=
    memLp_one_iff_integrable.mp
      ((hu.comp_measurePreserving
        (measurePreserving_add_right volume t)).haarAddCircle.mono_exponent one_le_two)
  rw [_root_.fourierCoeff]; simp_rw [smul_eq_mul, mul_sub]
  rw [integral_sub (by simpa only [smul_eq_mul] using hut_haar.fourier_smul (-k))
    (by simpa only [smul_eq_mul] using hu_haar.fourier_smul (-k))]
  have hshift : ∫ θ : AddCircle (2 * Real.pi),
      _root_.fourier (-k) θ * u (θ + t) ∂AddCircle.haarAddCircle =
      (AddCircle.toCircle (k • t) : ℂ) * fourierCoeff u k := by
    have hinv := integral_add_right_eq_self (μ := (AddCircle.haarAddCircle :
        Measure (AddCircle (2 * Real.pi))))
      (fun θ ↦ _root_.fourier (-k) (θ - t) * u θ) t
    have hsub_eq : ∫ θ : AddCircle (2 * Real.pi),
        _root_.fourier (-k) (θ + t - t) * u (θ + t) ∂AddCircle.haarAddCircle =
        ∫ θ : AddCircle (2 * Real.pi),
          _root_.fourier (-k) θ * u (θ + t) ∂AddCircle.haarAddCircle :=
      integral_congr_ae (ae_of_all _ fun θ ↦ by dsimp only; rw [add_sub_cancel_right])
    rw [← hsub_eq, hinv]
    have hchar : ∀ θ : AddCircle (2 * Real.pi),
        _root_.fourier (-k) (θ - t) * u θ =
          (AddCircle.toCircle (k • t) : ℂ) * (_root_.fourier (-k) θ * u θ) := fun θ ↦ by
      rw [_root_.fourier_apply, sub_eq_add_neg, smul_add, AddCircle.toCircle_add,
        Circle.coe_mul, neg_smul_neg, ← _root_.fourier_apply]; ring
    simp_rw [hchar, integral_const_mul, _root_.fourierCoeff, smul_eq_mul]
  rw [hshift, _root_.fourierCoeff]; simp_rw [smul_eq_mul]; ring

/-- Extended Parseval identity for `gagliardoCircleESeminorm s 2 u` (`MemLp u 2 volume`). -/
theorem gagliardoCircleESeminorm_eq_tsum_fourierEMultiplier (s : ℝ)
    {u : AddCircle (2 * Real.pi) → ℂ} (hu : MemLp u 2 volume) :
    gagliardoCircleESeminorm s 2 u =
      ∑' k : ℤ, circleGagliardoFourierEMultiplier s k *
        ENNReal.ofReal (‖fourierCoeff u k‖ ^ 2) := by
  rw [gagliardoCircleESeminorm_eq_lintegral_diff s 2 hu.aestronglyMeasurable]
  have hinner : ∀ t : AddCircle (2 * Real.pi),
      (∫⁻ θ : AddCircle (2 * Real.pi), ‖u (θ + t) - u θ‖ₑ ^ (2 : ℝ)) /
        ‖(AddCircle.toCircle t : ℂ) - 1‖ₑ ^ (1 + s * 2) =
      ∑' k : ℤ, (ENNReal.ofReal (2 * Real.pi) *
        (‖(AddCircle.toCircle (k • t) : ℂ) - 1‖ₑ ^ 2 /
          ‖(AddCircle.toCircle t : ℂ) - 1‖ₑ ^ (1 + 2 * s))) *
        ENNReal.ofReal (‖fourierCoeff u k‖ ^ 2) := fun t ↦ by
    have hdiff_lp : MemLp (fun θ ↦ u (θ + t) - u θ) 2 volume :=
      (hu.comp_measurePreserving (measurePreserving_add_right volume t)).sub hu
    have hterm : ∀ k : ℤ,
        ENNReal.ofReal (‖fourierCoeff (fun θ ↦ u (θ + t) - u θ) k‖ ^ 2) =
          ‖(AddCircle.toCircle (k • t) : ℂ) - 1‖ₑ ^ 2 *
            ENNReal.ofReal (‖fourierCoeff u k‖ ^ 2) := fun k ↦ by
      rw [fourierCoeff_translate_sub hu t k, norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hnum : ENNReal.ofReal (2 * Real.pi) *
        ∑' k : ℤ, ENNReal.ofReal (‖fourierCoeff (fun θ ↦ u (θ + t) - u θ) k‖ ^ 2) =
        ∑' k : ℤ, ENNReal.ofReal (2 * Real.pi) *
          (‖(AddCircle.toCircle (k • t) : ℂ) - 1‖ₑ ^ 2 *
            ENNReal.ofReal (‖fourierCoeff u k‖ ^ 2)) :=
      (congrArg (ENNReal.ofReal (2 * Real.pi) * ·) (tsum_congr hterm)).trans
        ENNReal.tsum_mul_left.symm
    calc (∫⁻ θ : AddCircle (2 * Real.pi), ‖u (θ + t) - u θ‖ₑ ^ (2 : ℝ)) /
            ‖(AddCircle.toCircle t : ℂ) - 1‖ₑ ^ (1 + s * 2)
        = (∑' k : ℤ, ENNReal.ofReal (2 * Real.pi) *
              (‖(AddCircle.toCircle (k • t) : ℂ) - 1‖ₑ ^ 2 *
                ENNReal.ofReal (‖fourierCoeff u k‖ ^ 2))) *
            (‖(AddCircle.toCircle t : ℂ) - 1‖ₑ ^ (1 + s * 2))⁻¹ := by
          rw [lintegral_enorm_sq_eq_tsum_fourierCoeff hdiff_lp, hnum, div_eq_mul_inv]
      _ = ∑' k : ℤ, (ENNReal.ofReal (2 * Real.pi) *
            (‖(AddCircle.toCircle (k • t) : ℂ) - 1‖ₑ ^ 2 /
              ‖(AddCircle.toCircle t : ℂ) - 1‖ₑ ^ (1 + 2 * s))) *
            ENNReal.ofReal (‖fourierCoeff u k‖ ^ 2) :=
          ENNReal.tsum_mul_right.symm.trans (tsum_congr fun k ↦ by
            rw [mul_comm (2 : ℝ) s, div_eq_mul_inv]; ring)
  simp_rw [hinner]
  have hmeas_q : ∀ k : ℤ, Measurable fun t : AddCircle (2 * Real.pi) ↦
      ‖(AddCircle.toCircle (k • t) : ℂ) - 1‖ₑ ^ 2 /
        ‖(AddCircle.toCircle t : ℂ) - 1‖ₑ ^ (1 + 2 * s) := fun k ↦
    ((((continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
      (continuous_zsmul k))).sub continuous_const).measurable.eNorm).pow_const 2).div
      ((((continuous_subtype_val.comp AddCircle.continuous_toCircle).sub
        continuous_const).measurable.eNorm).pow_const _)
  rw [lintegral_tsum fun k ↦ (((hmeas_q k).const_mul _).mul_const _).aemeasurable]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_mul_const _ ((hmeas_q k).const_mul _), lintegral_const_mul _ (hmeas_q k),
    circleGagliardoFourierEMultiplier_def]

/-- Parseval identity for `gagliardoCircleESeminorm s 2 u` (`0 < s < 1`, `MemLp u 2 volume`). -/
theorem gagliardoCircleESeminorm_eq_tsum_fourierCoeff {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {u : AddCircle (2 * Real.pi) → ℂ} (hu : MemLp u 2 volume) :
    gagliardoCircleESeminorm s 2 u =
      ∑' k : ℤ, ENNReal.ofReal (circleGagliardoFourierMultiplier s k) *
        ENNReal.ofReal (‖fourierCoeff u k‖ ^ 2) := by
  have _ := hs0
  rw [gagliardoCircleESeminorm_eq_tsum_fourierEMultiplier s hu]
  exact tsum_congr fun k ↦ by rw [ofReal_circleGagliardoFourierMultiplier hs1 k]

private lemma memLp_two_of_toLp {s : ℝ} (f : CircleFracSobolev s 2 ℂ) :
    MemLp (f.toLp : AddCircle (2 * Real.pi) → ℂ) 2 volume := by
  simpa only [ENNReal.ofReal_ofNat] using Lp.memLp f.toLp

/-- Squared `L²` norm in terms of Fourier coefficients on `CircleFracSobolev s 2 ℂ`. -/
theorem CircleFracSobolev.norm_lp_sq_eq_tsum_fourierCoeff {s : ℝ} (f : CircleFracSobolev s 2 ℂ) :
    ‖f.toLp‖ ^ 2 =
      2 * Real.pi * ∑' k : ℤ,
        ‖fourierCoeff (f.toLp : AddCircle (2 * Real.pi) → ℂ) k‖ ^ 2 := by
  have hmem := memLp_two_of_toLp f
  have hvol_int := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have heq : (∫⁻ θ : AddCircle (2 * Real.pi), ‖f.toLp θ‖ₑ ^ (2 : ℝ)) =
      ENNReal.ofReal (‖f.toLp‖ ^ 2) := by
    rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) ENNReal.ofReal_ne_top
        (Lp.aestronglyMeasurable f.toLp),
      ENNReal.toReal_ofReal zero_le_two, ← ENNReal.toReal_rpow, ← Real.rpow_natCast _ 2,
      Nat.cast_ofNat, ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel two_ne_zero,
      Real.rpow_one, ENNReal.ofReal_toReal (by
        have hl := Lp.eLpNorm_ne_top f.toLp
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) ENNReal.ofReal_ne_top
          (Lp.aestronglyMeasurable f.toLp), ENNReal.toReal_ofReal zero_le_two] at hl
        intro htop; apply hl; rw [htop, ENNReal.top_rpow_of_pos (by norm_num)])]
  have hl2 : ∫⁻ θ : AddCircle (2 * Real.pi), ‖f.toLp θ‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (∫ θ : AddCircle (2 * Real.pi), ‖f.toLp θ‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hvol_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun θ ↦ by
      rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [heq] at hl2
  rw [(ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)).mp hl2, integral_norm_sq_eq_tsum_fourierCoeff hmem]

/-- Square-summability of Fourier coefficients of `f : CircleFracSobolev s 2 ℂ`. -/
theorem CircleFracSobolev.summable_fourierCoeff_sq {s : ℝ} (f : CircleFracSobolev s 2 ℂ) :
    Summable fun k : ℤ ↦ ‖fourierCoeff (f.toLp : AddCircle (2 * Real.pi) → ℂ) k‖ ^ 2 := by
  have hhaar := (memLp_two_of_toLp f).haarAddCircle
  exact (hasSum_sq_fourierCoeff (hhaar.toLp f.toLp)).summable.congr fun k ↦ by
    rw [congrFun (fourierCoeff_congr_ae hhaar.coeFn_toLp) k]

/-- Summability of `ω_s(k) * ‖fourierCoeff f k‖ ^ 2` for `f : CircleFracSobolev s 2 ℂ`. -/
theorem CircleFracSobolev.summable_multiplier_mul_fourierCoeff_sq {s : ℝ} (hs1 : s < 1)
    (f : CircleFracSobolev s 2 ℂ) :
    Summable fun k : ℤ ↦ circleGagliardoFourierMultiplier s k *
      ‖fourierCoeff (f.toLp : AddCircle (2 * Real.pi) → ℂ) k‖ ^ 2 := by
  have hfin : (∑' k : ℤ, ENNReal.ofReal (circleGagliardoFourierMultiplier s k *
      ‖fourierCoeff (f.toLp : AddCircle (2 * Real.pi) → ℂ) k‖ ^ 2)) ≠ ⊤ := by
    rw [show (∑' k : ℤ, ENNReal.ofReal (circleGagliardoFourierMultiplier s k *
        ‖fourierCoeff (f.toLp : AddCircle (2 * Real.pi) → ℂ) k‖ ^ 2)) =
        gagliardoCircleESeminorm s 2 f.toLp from by
      rw [gagliardoCircleESeminorm_eq_tsum_fourierEMultiplier s (memLp_two_of_toLp f)]
      exact tsum_congr fun k ↦ by
        rw [ENNReal.ofReal_mul (circleGagliardoFourierMultiplier_nonneg s k),
          ofReal_circleGagliardoFourierMultiplier hs1 k] ]
    exact f.finite_energy
  exact summable_of_tsum_ofReal_ne_top
    (fun k ↦ mul_nonneg (circleGagliardoFourierMultiplier_nonneg s k) (sq_nonneg _)) hfin

/-- Parseval identity for `f.seminorm ^ 2` on `CircleFracSobolev s 2 ℂ`. -/
theorem CircleFracSobolev.seminorm_sq_eq_tsum_fourierCoeff {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (f : CircleFracSobolev s 2 ℂ) :
    f.seminorm ^ 2 = ∑' k : ℤ, circleGagliardoFourierMultiplier s k *
      ‖fourierCoeff (f.toLp : AddCircle (2 * Real.pi) → ℂ) k‖ ^ 2 := by
  have hE := gagliardoCircleESeminorm_eq_tsum_fourierCoeff hs0 hs1 (memLp_two_of_toLp f)
  have hsem : ENNReal.ofReal (f.seminorm ^ 2) =
      ∑' k : ℤ, ENNReal.ofReal (circleGagliardoFourierMultiplier s k *
        ‖fourierCoeff (f.toLp : AddCircle (2 * Real.pi) → ℂ) k‖ ^ 2) := by
    rw [← f.ofReal_seminorm_rpow zero_lt_two, Real.rpow_two] at hE
    rw [hE]
    exact tsum_congr fun k ↦ by
      rw [ENNReal.ofReal_mul (circleGagliardoFourierMultiplier_nonneg s k)]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun k ↦ mul_nonneg (circleGagliardoFourierMultiplier_nonneg s k) (sq_nonneg _))
    (f.summable_multiplier_mul_fourierCoeff_sq hs1)] at hsem
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
    (tsum_nonneg fun k ↦ mul_nonneg (circleGagliardoFourierMultiplier_nonneg s k)
      (sq_nonneg _))).mp hsem

/-- Parseval identity for `‖f.toLp‖ ^ 2 + f.seminorm ^ 2` on `CircleFracSobolev s 2 ℂ`. -/
theorem CircleFracSobolev.norm_lp_sq_add_seminorm_sq_eq_tsum {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (f : CircleFracSobolev s 2 ℂ) :
    ‖f.toLp‖ ^ 2 + f.seminorm ^ 2 =
      ∑' k : ℤ, (2 * Real.pi + circleGagliardoFourierMultiplier s k) *
        ‖fourierCoeff (f.toLp : AddCircle (2 * Real.pi) → ℂ) k‖ ^ 2 := by
  rw [f.norm_lp_sq_eq_tsum_fourierCoeff, f.seminorm_sq_eq_tsum_fourierCoeff hs0 hs1,
    ← tsum_mul_left, ← (f.summable_fourierCoeff_sq.mul_left (2 * Real.pi)).tsum_add
      (f.summable_multiplier_mul_fourierCoeff_sq hs1)]
  exact tsum_congr fun k ↦ by ring

end Parseval

/-! ### Part (ii): Two-sided $|k|^{2s}$ multiplier bounds and Hilbert structure -/

section BoundsAndHilbert

/-- Lower multiplier bound `4 * π ^ (1 - 2 * s) * |k| ^ (2 * s) ≤ ω_s(k)` (`0 < s < 1`). -/
theorem circleGagliardoFourierMultiplier_lower_bound {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (k : ℤ) :
    4 * Real.pi ^ (1 - 2 * s) * |(k : ℝ)| ^ (2 * s) ≤ circleGagliardoFourierMultiplier s k := by
  by_cases hk0 : k = 0
  · subst hk0; simp [Real.zero_rpow (by linarith : 2 * s ≠ 0)]
  rw [circleGagliardoFourierMultiplier_natAbs, abs_intCast_eq_natAbs]
  set n : ℕ := k.natAbs
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hk0)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Int.natAbs_pos.mpr hk0)
  rw [circleGagliardoFourierMultiplier_eq_intervalIntegral hs1 n]
  let f₀ : ℝ → ℝ := fun x ↦ Real.sin (n * x) ^ 2 / Real.sin x ^ (1 + 2 * s)
  let a : ℝ := Real.pi / (4 * n); let b : ℝ := Real.pi / (2 * n)
  have ha0 : 0 < a := by positivity
  have hab : a ≤ b := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  have hb_pi : b ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  have hf₀_int := intervalIntegrable_sin_sq_div_sin_rpow hs1 n
  have hsub_le : ∫ x in a..b, f₀ x ≤ ∫ x in (0 : ℝ)..(Real.pi / 2), f₀ x := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le Real.pi_div_two_pos.le]
    exact setIntegral_mono_set hf₀_int.1 (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
      div_nonneg (sq_nonneg _) (Real.rpow_nonneg (sin_pos_of_mem_Ioc_half_pi hx).le _))
      (Eventually.of_forall (Ioc_subset_Ioc ha0.le hb_pi))
  have hpt : ∀ x ∈ Icc a b, (1 / 2 : ℝ) * (2 * n / Real.pi) ^ (1 + 2 * s) ≤ f₀ x := by
    intro x hx
    have hx_pos : 0 < x := ha0.trans_le hx.1
    have hnx_lo : Real.pi / 4 ≤ n * x := by
      calc Real.pi / 4 = n * a := by dsimp [a]; field_simp [hn_pos.ne']
        _ ≤ n * x := mul_le_mul_of_nonneg_left hx.1 hn_pos.le
    have hnx_hi : n * x ≤ Real.pi / 2 := by
      calc n * x ≤ n * b := mul_le_mul_of_nonneg_left hx.2 hn_pos.le
        _ = Real.pi / 2 := by dsimp [b]; field_simp [hn_pos.ne']
    have hsin_nx := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hnx_hi hnx_lo
    have hsin_nx_sq : 1 / 2 ≤ Real.sin (n * x) ^ 2 := by
      have h1 : (Real.sin (Real.pi / 4)) ^ 2 = 1 / 2 := by
        rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]; norm_num
      exact h1 ▸ pow_le_pow_left₀ (by rw [Real.sin_pi_div_four]; positivity) hsin_nx 2
    have hsin_x_pos := sin_pos_of_mem_Ioc_half_pi ⟨hx_pos, hx.2.trans hb_pi⟩
    have hsin_pow := Real.rpow_le_rpow hsin_x_pos.le ((Real.sin_le hx_pos.le).trans hx.2)
      (by linarith : 0 ≤ 1 + 2 * s)
    have hb_inv : (2 * (n : ℝ) / Real.pi) ^ (1 + 2 * s) = (b ^ (1 + 2 * s))⁻¹ := by
      dsimp [b]; rw [← Real.inv_rpow (by positivity), inv_div]
    rw [hb_inv, ← div_eq_mul_inv]
    exact div_le_div₀ (by positivity) hsin_nx_sq (Real.rpow_pos_of_pos hsin_x_pos _) hsin_pow
  have hconst_le : (b - a) * ((1 / 2 : ℝ) * (2 * n / Real.pi) ^ (1 + 2 * s)) ≤
      ∫ x in a..b, f₀ x := by
    have hf₀_ab := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (hf₀_int.1.mono_set (Ioc_subset_Ioc ha0.le hb_pi))
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hab intervalIntegrable_const hf₀_ab hpt
  have hconst_eq : 4 * Real.pi ^ (1 - 2 * s) * (n : ℝ) ^ (2 * s) =
      2 * Real.pi * 2 ^ (3 - 2 * s) *
        ((b - a) * ((1 / 2 : ℝ) * (2 * n / Real.pi) ^ (1 + 2 * s))) := by
    have h2 : (2 : ℝ) ^ (3 - 2 * s) * 2 ^ (1 + 2 * s) = 16 := by
      rw [← Real.rpow_add zero_lt_two, show (3 - 2 * s) + (1 + 2 * s) = 4 by ring]; norm_num
    have hpi : Real.pi ^ 2 * (Real.pi ^ (1 + 2 * s))⁻¹ = Real.pi ^ (1 - 2 * s) := by
      rw [← Real.rpow_neg Real.pi_pos.le, ← Real.rpow_natCast Real.pi 2,
        ← Real.rpow_add Real.pi_pos]; ring_nf
    have hn : (n : ℝ)⁻¹ * (n : ℝ) ^ (1 + 2 * s) = (n : ℝ) ^ (2 * s) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; ring_nf
    rw [show b - a = Real.pi / (4 * n) by dsimp [a, b]; ring,
      Real.div_rpow (by positivity) Real.pi_pos.le, Real.mul_rpow zero_le_two hn_pos.le,
      ← hpi, ← hn]
    calc 4 * (Real.pi ^ 2 * (Real.pi ^ (1 + 2 * s))⁻¹) * ((n : ℝ)⁻¹ * (n : ℝ) ^ (1 + 2 * s))
        = (16 / 4) * (Real.pi ^ 2 * (Real.pi ^ (1 + 2 * s))⁻¹) *
            ((n : ℝ)⁻¹ * (n : ℝ) ^ (1 + 2 * s)) := by norm_num
      _ = ((2 : ℝ) ^ (3 - 2 * s) * 2 ^ (1 + 2 * s) / 4) *
            (Real.pi ^ 2 * (Real.pi ^ (1 + 2 * s))⁻¹) *
            ((n : ℝ)⁻¹ * (n : ℝ) ^ (1 + 2 * s)) := by rw [h2]
      _ = _ := by ring
  exact hconst_eq.le.trans (mul_le_mul_of_nonneg_left (hconst_le.trans hsub_le) (by positivity))

/-- Strict positivity of `circleGagliardoFourierMultiplier s k` for `0 < s < 1` and `k ≠ 0`. -/
theorem circleGagliardoFourierMultiplier_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℤ} (hk : k ≠ 0) : 0 < circleGagliardoFourierMultiplier s k :=
  (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos Real.pi_pos _))
    (Real.rpow_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hk)) _)).trans_le
    (circleGagliardoFourierMultiplier_lower_bound hs0 hs1 k)

/-- Upper multiplier bound `ω_s(k) ≤ 4 * π ^ (2 + 2 * s) / (s * (1 - s)) * |k| ^ (2 * s)`
(`0 < s < 1`). -/
theorem circleGagliardoFourierMultiplier_upper_bound {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (k : ℤ) :
    circleGagliardoFourierMultiplier s k ≤
      4 * Real.pi ^ (2 + 2 * s) / (s * (1 - s)) * |(k : ℝ)| ^ (2 * s) := by
  by_cases hk0 : k = 0
  · subst hk0; simp [Real.zero_rpow (by linarith : 2 * s ≠ 0)]
  rw [circleGagliardoFourierMultiplier_natAbs, abs_intCast_eq_natAbs]
  set n : ℕ := k.natAbs
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hk0)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Int.natAbs_pos.mpr hk0)
  rw [circleGagliardoFourierMultiplier_eq_intervalIntegral hs1 n]
  let f₀ : ℝ → ℝ := fun x ↦ Real.sin (n * x) ^ 2 / Real.sin x ^ (1 + 2 * s)
  let m : ℝ := 1 / (n : ℝ)
  have hm_pos : 0 < m := by positivity
  have hm_le : m ≤ Real.pi / 2 :=
    (div_le_one_of_le₀ hn1 hn_pos.le).trans (by linarith [Real.two_le_pi])
  have hf₀_int := intervalIntegrable_sin_sq_div_sin_rpow hs1 n
  have hm_mem : m ∈ [[(0 : ℝ), Real.pi / 2]] := by
    rw [uIcc_of_le Real.pi_div_two_pos.le]; exact ⟨hm_pos.le, hm_le⟩
  have hf₀_left := hf₀_int.mono_set (uIcc_subset_uIcc left_mem_uIcc hm_mem)
  have hf₀_right := hf₀_int.mono_set (uIcc_subset_uIcc hm_mem right_mem_uIcc)
  set C₁ : ℝ := (n : ℝ) ^ 2 * (Real.pi / 2) ^ (1 + 2 * s)
  set C₂ : ℝ := (Real.pi / 2) ^ (1 + 2 * s)
  have h2pi_inv : ((2 / Real.pi) ^ (1 + 2 * s))⁻¹ = C₂ := by
    dsimp [C₂]; rw [← Real.inv_rpow (by positivity), inv_div]
  have hleft_le : ∫ x in (0 : ℝ)..m, f₀ x ≤ C₂ * (1 / (2 * (1 - s))) * (n : ℝ) ^ (2 * s) := by
    have hdom := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := m)
      (by linarith : -1 < 1 - 2 * s)).const_mul C₁
    have hmono : ∫ x in (0 : ℝ)..m, f₀ x ≤ ∫ x in (0 : ℝ)..m, C₁ * x ^ (1 - 2 * s) := by
      rw [intervalIntegral.integral_of_le hm_pos.le, intervalIntegral.integral_of_le hm_pos.le]
      refine setIntegral_mono_on hf₀_left.1 hdom.1 measurableSet_Ioc fun x hx ↦ ?_
      have hnum : Real.sin (n * x) ^ 2 ≤ (n : ℝ) ^ 2 * x ^ 2 := by
        simpa [mul_pow, sq_abs] using sq_le_sq.mpr (Real.abs_sin_le_abs (x := (n : ℝ) * x))
      have hden := Real.rpow_le_rpow
        (mul_nonneg (div_pos zero_lt_two Real.pi_pos).le hx.1.le)
        (Real.mul_le_sin hx.1.le (hx.2.trans hm_le)) (by linarith : 0 ≤ 1 + 2 * s)
      have hden_pos : 0 < (2 / Real.pi * x) ^ (1 + 2 * s) :=
        Real.rpow_pos_of_pos (mul_pos (div_pos zero_lt_two Real.pi_pos) hx.1) _
      refine (div_le_div₀ (by positivity) hnum hden_pos hden).trans_eq ?_
      have hxpow : x ^ (2 : ℝ) * (x ^ (1 + 2 * s))⁻¹ = x ^ (1 - 2 * s) := by
        rw [← Real.rpow_neg hx.1.le, ← Real.rpow_add hx.1]; ring_nf
      rw [Real.mul_rpow (by positivity) hx.1.le, div_eq_mul_inv, mul_inv, h2pi_inv,
        ← Real.rpow_two x]
      dsimp [C₁]; rw [← hxpow]; ring
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), sub_zero, show 1 - 2 * s + 1 = 2 * (1 - s) by ring]
    dsimp [m, C₁, C₂]; rw [one_div, Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le]
    have hn2 : (n : ℝ) ^ 2 * (n : ℝ) ^ (-(2 * (1 - s))) = (n : ℝ) ^ (2 * s) := by
      rw [← Real.rpow_two (n : ℝ), ← Real.rpow_add hn_pos]; ring_nf
    rw [← hn2]; ring
  have hright_le : ∫ x in m..(Real.pi / 2), f₀ x ≤ C₂ * (1 / (2 * s)) * (n : ℝ) ^ (2 * s) := by
    have h0_notin : (0 : ℝ) ∉ [[m, Real.pi / 2]] := notMem_uIcc_of_lt hm_pos Real.pi_div_two_pos
    have hdom := (intervalIntegral.intervalIntegrable_rpow (μ := volume) (a := m)
      (b := Real.pi / 2) (Or.inr h0_notin) (r := -(1 + 2 * s))).const_mul C₂
    have hmono : ∫ x in m..(Real.pi / 2), f₀ x ≤
        ∫ x in m..(Real.pi / 2), C₂ * x ^ (-(1 + 2 * s)) := by
      rw [intervalIntegral.integral_of_le hm_le, intervalIntegral.integral_of_le hm_le]
      refine setIntegral_mono_on hf₀_right.1 hdom.1 measurableSet_Ioc fun x hx ↦ ?_
      have hx_pos : 0 < x := hm_pos.trans hx.1
      have hden := Real.rpow_le_rpow (by positivity) (Real.mul_le_sin hx_pos.le hx.2)
        (by linarith : 0 ≤ 1 + 2 * s)
      have hden_pos : 0 < (2 / Real.pi * x) ^ (1 + 2 * s) :=
        Real.rpow_pos_of_pos (mul_pos (div_pos zero_lt_two Real.pi_pos) hx_pos) _
      refine (div_le_div₀ zero_le_one (Real.sin_sq_le_one _) hden_pos hden).trans_eq ?_
      rw [Real.mul_rpow (by positivity) hx_pos.le, one_div, mul_inv, h2pi_inv,
        ← Real.rpow_neg hx_pos.le]
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, h0_notin⟩),
      show -(1 + 2 * s) + 1 = -(2 * s) by ring]
    have hm_pow : m ^ (-(2 * s)) = (n : ℝ) ^ (2 * s) := by
      dsimp [m]; rw [one_div, Real.inv_rpow hn_pos.le, Real.rpow_neg hn_pos.le, inv_inv]
    rw [hm_pow]
    have hsub_le : ((Real.pi / 2) ^ (-(2 * s)) - (n : ℝ) ^ (2 * s)) / (-(2 * s)) ≤
        (n : ℝ) ^ (2 * s) / (2 * s) := by
      rw [div_neg, ← neg_div, neg_sub, div_le_div_iff_of_pos_right (by positivity)]
      linarith [Real.rpow_pos_of_pos Real.pi_div_two_pos (-(2 * s))]
    exact (mul_le_mul_of_nonneg_left hsub_le (by dsimp [C₂]; positivity)).trans_eq (by ring)
  have hsum_le : ∫ x in (0 : ℝ)..(Real.pi / 2), f₀ x ≤
      C₂ * (1 / (2 * s * (1 - s))) * (n : ℝ) ^ (2 * s) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hf₀_left hf₀_right]
    refine (add_le_add hleft_le hright_le).trans_eq ?_
    have hs_ne : s ≠ 0 := hs0.ne'; have hs1_ne : 1 - s ≠ 0 := (sub_pos.mpr hs1).ne'
    field_simp [hs_ne, hs1_ne]; ring
  have h2_le : (2 : ℝ) ^ (2 - 4 * s) ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (y := 2 - 4 * s) (z := 2)
      one_le_two (by linarith)).trans_eq (by norm_num)
  have h2_alg : (2 : ℝ) * 2 ^ (3 - 2 * s) * (2 ^ (1 + 2 * s))⁻¹ * (2 : ℝ)⁻¹ =
      2 ^ (2 - 4 * s) := by
    calc (2 : ℝ) * 2 ^ (3 - 2 * s) * (2 ^ (1 + 2 * s))⁻¹ * (2 : ℝ)⁻¹
        = 2 ^ (3 - 2 * s) * 2 ^ (-(1 + 2 * s)) := by rw [← Real.rpow_neg zero_le_two]; ring
      _ = 2 ^ (2 - 4 * s) := by rw [← Real.rpow_add zero_lt_two]; ring_nf
  have hpi_alg : Real.pi * Real.pi ^ (1 + 2 * s) = Real.pi ^ (2 + 2 * s) := by
    nth_rw 1 [← Real.rpow_one Real.pi]; rw [← Real.rpow_add Real.pi_pos]; ring_nf
  calc 2 * Real.pi * 2 ^ (3 - 2 * s) * ∫ x in (0 : ℝ)..(Real.pi / 2), f₀ x
      ≤ 2 * Real.pi * 2 ^ (3 - 2 * s) * (C₂ * (1 / (2 * s * (1 - s))) * (n : ℝ) ^ (2 * s)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (2 : ℝ) ^ (2 - 4 * s) * Real.pi ^ (2 + 2 * s) / (s * (1 - s)) * (n : ℝ) ^ (2 * s) := by
        dsimp [C₂]; rw [Real.div_rpow Real.pi_pos.le zero_le_two, ← h2_alg, ← hpi_alg]
        have hs_ne : s ≠ 0 := hs0.ne'; have hs1_ne : 1 - s ≠ 0 := (sub_pos.mpr hs1).ne'
        field_simp [hs_ne, hs1_ne]
    _ ≤ 4 * Real.pi ^ (2 + 2 * s) / (s * (1 - s)) * (n : ℝ) ^ (2 * s) := by gcongr

/-- Fourier characterization of `W^{s,2}(𝕋; ℂ)` membership among `L²` functions (`0 < s < 1`). -/
theorem mem_circleFracSobolev_two_iff_summable_fourierCoeff {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {u : AddCircle (2 * Real.pi) → ℂ} (hu : MemLp u 2 volume) :
    gagliardoCircleESeminorm s 2 u ≠ ⊤ ↔
      Summable fun k : ℤ ↦ |(k : ℝ)| ^ (2 * s) * ‖fourierCoeff u k‖ ^ 2 := by
  have hc_pos : 0 < 4 * Real.pi ^ (1 - 2 * s) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos Real.pi_pos _)
  have hE := gagliardoCircleESeminorm_eq_tsum_fourierCoeff hs0 hs1 hu
  have hcongr : (∑' k : ℤ, ENNReal.ofReal (circleGagliardoFourierMultiplier s k) *
      ENNReal.ofReal (‖fourierCoeff u k‖ ^ 2)) =
      ∑' k : ℤ, ENNReal.ofReal (circleGagliardoFourierMultiplier s k * ‖fourierCoeff u k‖ ^ 2) :=
    tsum_congr fun k ↦ (ENNReal.ofReal_mul (circleGagliardoFourierMultiplier_nonneg s k)).symm
  rw [hE, hcongr]
  refine ⟨fun hne ↦ ?_, fun hsum ↦ ?_⟩
  · have hsum_w := summable_of_tsum_ofReal_ne_top
      (fun k ↦ mul_nonneg (circleGagliardoFourierMultiplier_nonneg s k) (sq_nonneg _)) hne
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (hsum_w.mul_left (4 * Real.pi ^ (1 - 2 * s))⁻¹)
    have hlo := mul_le_mul_of_nonneg_right (circleGagliardoFourierMultiplier_lower_bound hs0 hs1 k)
      (sq_nonneg ‖fourierCoeff u k‖)
    calc |(k : ℝ)| ^ (2 * s) * ‖fourierCoeff u k‖ ^ 2
        = (4 * Real.pi ^ (1 - 2 * s))⁻¹ *
            (4 * Real.pi ^ (1 - 2 * s) * |(k : ℝ)| ^ (2 * s) * ‖fourierCoeff u k‖ ^ 2) := by
          field_simp [hc_pos.ne']
      _ ≤ (4 * Real.pi ^ (1 - 2 * s))⁻¹ *
            (circleGagliardoFourierMultiplier s k * ‖fourierCoeff u k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hc_pos.le)
  · refine (Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (circleGagliardoFourierMultiplier_nonneg s k) (sq_nonneg _))
      (fun k ↦ ?_) (hsum.mul_left (4 * Real.pi ^ (2 + 2 * s) / (s * (1 - s))))).tsum_ofReal_ne_top
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
      (circleGagliardoFourierMultiplier_upper_bound hs0 hs1 k) (sq_nonneg ‖fourierCoeff u k‖)

/-- Summability of `|k| ^ (2 * s) * ‖fourierCoeff f k‖ ^ 2` for `f : CircleFracSobolev s 2 ℂ`. -/
theorem CircleFracSobolev.summable_abs_rpow_mul_fourierCoeff_sq {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (f : CircleFracSobolev s 2 ℂ) :
    Summable fun k : ℤ ↦ |(k : ℝ)| ^ (2 * s) *
      ‖fourierCoeff (f.toLp : AddCircle (2 * Real.pi) → ℂ) k‖ ^ 2 :=
  (mem_circleFracSobolev_two_iff_summable_fourierCoeff hs0 hs1 (memLp_two_of_toLp f)).mp
    f.finite_energy

/-! #### Hilbert inner product and isomorphism onto `ℓ²(ℤ; ℂ)` -/

private lemma fourierCoeff_toLp_add {s : ℝ} (f g : CircleFracSobolev s 2 ℂ) (k : ℤ) :
    fourierCoeff ((f + g).toLp : AddCircle (2 * Real.pi) → ℂ) k =
      fourierCoeff (f.toLp : AddCircle (2 * Real.pi) → ℂ) k +
        fourierCoeff (g.toLp : AddCircle (2 * Real.pi) → ℂ) k := by
  have hae_vol : ((f + g).toLp : AddCircle (2 * Real.pi) → ℂ) =ᵐ[volume]
      (f.toLp : AddCircle (2 * Real.pi) → ℂ) + (g.toLp : AddCircle (2 * Real.pi) → ℂ) := by
    rw [CircleFracSobolev.toLp_add]; exact Lp.coeFn_add f.toLp g.toLp
  have hae := ae_haarAddCircle_of_volume hae_vol
  have hf_int : Integrable (f.toLp : AddCircle (2 * Real.pi) → ℂ) AddCircle.haarAddCircle :=
    memLp_one_iff_integrable.mp ((memLp_two_of_toLp f).haarAddCircle.mono_exponent one_le_two)
  have hg_int : Integrable (g.toLp : AddCircle (2 * Real.pi) → ℂ) AddCircle.haarAddCircle :=
    memLp_one_iff_integrable.mp ((memLp_two_of_toLp g).haarAddCircle.mono_exponent one_le_two)
  rw [congrFun (fourierCoeff_congr_ae hae) k, congrFun (fourierCoeff.add hf_int hg_int) k,
    Pi.add_apply]

private lemma fourierCoeff_toLp_smul {s : ℝ} (c : ℂ) (f : CircleFracSobolev s 2 ℂ) (k : ℤ) :
    fourierCoeff ((c • f).toLp : AddCircle (2 * Real.pi) → ℂ) k =
      c * fourierCoeff (f.toLp : AddCircle (2 * Real.pi) → ℂ) k := by
  have hae_vol : ((c • f).toLp : AddCircle (2 * Real.pi) → ℂ) =ᵐ[volume]
      c • (f.toLp : AddCircle (2 * Real.pi) → ℂ) := by
    rw [CircleFracSobolev.toLp_smul]; exact Lp.coeFn_smul c f.toLp
  rw [congrFun (fourierCoeff_congr_ae (ae_haarAddCircle_of_volume hae_vol)) k,
    fourierCoeff.const_smul, smul_eq_mul]

/-- Hilbertian inner product on `CircleFracSobolev s 2 ℂ`, conjugate-linear in the first
argument and linear in the second, inducing the norm `(‖f.toLp‖ ^ 2 + f.seminorm ^ 2) ^ (1 / 2)`.
-/
def CircleFracSobolev.h2Inner (s : ℝ) (f g : CircleFracSobolev s 2 ℂ) : ℂ :=
  ∑' k : ℤ, ((2 * Real.pi + circleGagliardoFourierMultiplier s k : ℝ) : ℂ) *
    conj (fourierCoeff (f.toLp : AddCircle (2 * Real.pi) → ℂ) k) *
    fourierCoeff (g.toLp : AddCircle (2 * Real.pi) → ℂ) k

theorem CircleFracSobolev.h2Inner_def (s : ℝ) (f g : CircleFracSobolev s 2 ℂ) :
    CircleFracSobolev.h2Inner s f g =
      ∑' k : ℤ, ((2 * Real.pi + circleGagliardoFourierMultiplier s k : ℝ) : ℂ) *
        conj (fourierCoeff (f.toLp : AddCircle (2 * Real.pi) → ℂ) k) *
        fourierCoeff (g.toLp : AddCircle (2 * Real.pi) → ℂ) k := rfl

/-- Self inner product identity `h2Inner s f f = (‖f.toLp‖ ^ 2 + f.seminorm ^ 2 : ℝ)`. -/
theorem CircleFracSobolev.h2Inner_self {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (f : CircleFracSobolev s 2 ℂ) :
    CircleFracSobolev.h2Inner s f f = ((‖f.toLp‖ ^ 2 + f.seminorm ^ 2 : ℝ) : ℂ) := by
  rw [CircleFracSobolev.h2Inner_def, f.norm_lp_sq_add_seminorm_sq_eq_tsum hs0 hs1,
    Complex.ofReal_tsum]
  exact tsum_congr fun k ↦ by
    rw [Complex.ofReal_mul, mul_assoc, Complex.conj_mul', Complex.ofReal_pow]

/-- Real part of `h2Inner s f f` equals `‖f.toLp‖ ^ 2 + f.seminorm ^ 2`. -/
theorem CircleFracSobolev.h2Inner_re_self {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (f : CircleFracSobolev s 2 ℂ) :
    (CircleFracSobolev.h2Inner s f f).re = ‖f.toLp‖ ^ 2 + f.seminorm ^ 2 := by
  rw [f.h2Inner_self hs0 hs1, Complex.ofReal_re]

/-- Nonnegativity of `(h2Inner s f f).re`. -/
theorem CircleFracSobolev.h2Inner_re_self_nonneg {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (f : CircleFracSobolev s 2 ℂ) : 0 ≤ (CircleFracSobolev.h2Inner s f f).re := by
  rw [f.h2Inner_re_self hs0 hs1]; positivity

/-- Positive definiteness of `h2Inner`. -/
theorem CircleFracSobolev.h2Inner_self_eq_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (f : CircleFracSobolev s 2 ℂ) : CircleFracSobolev.h2Inner s f f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hre := congrArg Complex.re h
    rw [f.h2Inner_re_self hs0 hs1, Complex.zero_re] at hre
    exact CircleFracSobolev.toLp_injective (norm_eq_zero.mp
      (by nlinarith [norm_nonneg f.toLp, f.seminorm_nonneg]))
  · subst h; rw [CircleFracSobolev.h2Inner_self hs0 hs1, CircleFracSobolev.toLp_zero, norm_zero,
      CircleFracSobolev.seminorm_zero]; norm_num

/-- Upper comparison `(h2Inner s f f).re ≤ ‖f‖ ^ 2` with the `CircleFracSobolev` norm. -/
theorem CircleFracSobolev.h2Inner_re_self_le_norm_sq {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (f : CircleFracSobolev s 2 ℂ) : (CircleFracSobolev.h2Inner s f f).re ≤ ‖f‖ ^ 2 := by
  rw [f.h2Inner_re_self hs0 hs1, CircleFracSobolev.norm_def]
  nlinarith [norm_nonneg f.toLp, f.seminorm_nonneg]

/-- Lower comparison `‖f‖ ^ 2 ≤ 2 * (h2Inner s f f).re` with the `CircleFracSobolev` norm. -/
theorem CircleFracSobolev.norm_sq_le_two_mul_h2Inner_re_self {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (f : CircleFracSobolev s 2 ℂ) : ‖f‖ ^ 2 ≤ 2 * (CircleFracSobolev.h2Inner s f f).re := by
  rw [f.h2Inner_re_self hs0 hs1, CircleFracSobolev.norm_def]
  nlinarith [sq_nonneg (‖f.toLp‖ - f.seminorm)]

/-- Continuous `ℂ`-linear Hilbert equivalence `CircleFracSobolev s 2 ℂ ≃L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2`
sending `f` to `(k ↦ √(2π + ω_s(k)) * fourierCoeff f.toLp k)` (`0 < s < 1`). -/
def CircleFracSobolev.fourierHilbertEquiv {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    CircleFracSobolev s 2 ℂ ≃L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  let w : ℤ → ℝ := fun k ↦ Real.sqrt (2 * Real.pi + circleGagliardoFourierMultiplier s k)
  let hw_pos : ∀ k, 0 < w k := fun k ↦
    Real.sqrt_pos.mpr (by linarith [Real.two_pi_pos, circleGagliardoFourierMultiplier_nonneg s k])
  let hw_sq : ∀ k, w k ^ 2 = 2 * Real.pi + circleGagliardoFourierMultiplier s k := fun k ↦
    Real.sq_sqrt (by linarith [Real.two_pi_pos, circleGagliardoFourierMultiplier_nonneg s k])
  let toL2 : CircleFracSobolev s 2 ℂ → lp (fun _ : ℤ ↦ ℂ) 2 := fun f ↦
    ⟨fun k ↦ (w k : ℂ) * fourierCoeff (f.toLp : AddCircle (2 * Real.pi) → ℂ) k, by
      refine memℓp_gen ?_
      have hsum : Summable fun k : ℤ ↦ (2 * Real.pi + circleGagliardoFourierMultiplier s k) *
          ‖fourierCoeff (f.toLp : AddCircle (2 * Real.pi) → ℂ) k‖ ^ 2 := by
        simpa only [add_mul] using (f.summable_fourierCoeff_sq.mul_left (2 * Real.pi)).add
          (f.summable_multiplier_mul_fourierCoeff_sq hs1)
      refine hsum.congr fun k ↦ ?_
      simp [Complex.norm_real, Real.norm_of_nonneg (hw_pos k).le, mul_pow, hw_sq k]⟩
  let φ : CircleFracSobolev s 2 ℂ →ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
    { toFun := toL2
      map_add' := fun f g ↦ by
        ext k; change (w k : ℂ) * fourierCoeff ((f + g).toLp : _) k =
          (w k : ℂ) * fourierCoeff (f.toLp : _) k + (w k : ℂ) * fourierCoeff (g.toLp : _) k
        rw [fourierCoeff_toLp_add, mul_add]
      map_smul' := fun c f ↦ by
        ext k; change (w k : ℂ) * fourierCoeff ((c • f).toLp : _) k =
          c * ((w k : ℂ) * fourierCoeff (f.toLp : _) k)
        rw [fourierCoeff_toLp_smul]; ring }
  have hnorm_sq : ∀ f : CircleFracSobolev s 2 ℂ,
      ‖φ f‖ ^ 2 = (CircleFracSobolev.h2Inner s f f).re := fun f ↦ by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), lp.inner_eq_tsum, RCLike.re_eq_complex_re,
      CircleFracSobolev.h2Inner_def]
    refine congrArg Complex.re (tsum_congr fun k ↦ ?_)
    rw [RCLike.inner_apply']
    change conj ((w k : ℂ) * fourierCoeff (f.toLp : _) k) *
        ((w k : ℂ) * fourierCoeff (f.toLp : _) k) = _
    rw [map_mul, Complex.conj_ofReal]
    have hmul : (w k : ℂ) * (w k : ℂ) =
        ((2 * Real.pi + circleGagliardoFourierMultiplier s k : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, hw_sq k]
    rw [← hmul]; ring
  have hinj : Function.Injective φ := fun f g h ↦ by
    have h0 : φ (f - g) = 0 := by rw [map_sub, h, sub_self]
    have hre : (CircleFracSobolev.h2Inner s (f - g) (f - g)).re = 0 := by
      rw [← hnorm_sq (f - g), h0, norm_zero, zero_pow two_ne_zero]
    exact sub_eq_zero.mp (((f - g).h2Inner_self_eq_zero hs0 hs1).mp (by
      rw [(f - g).h2Inner_self hs0 hs1]
      exact_mod_cast (by rwa [← (f - g).h2Inner_re_self hs0 hs1] :
        ‖(f - g).toLp‖ ^ 2 + (f - g).seminorm ^ 2 = 0)))
  have hsurj : Function.Surjective φ := fun a ↦ by
    let c : ℤ → ℂ := fun k ↦ ((w k)⁻¹ : ℝ) * a k
    have hc_le : ∀ k : ℤ, ‖c k‖ ^ 2 ≤ (2 * Real.pi)⁻¹ * ‖a k‖ ^ 2 := fun k ↦ by
      have hw2 : 2 * Real.pi ≤ w k ^ 2 := by
        rw [hw_sq]; linarith [circleGagliardoFourierMultiplier_nonneg s k]
      dsimp [c]; rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (hw_pos k).le), mul_pow, inv_pow]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ Real.two_pi_pos hw2) (sq_nonneg _)
    have hc_sum : Summable fun k : ℤ ↦ ‖c k‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hc_le
        (((lp.memℓp a).summable (by simp)).congr (fun k ↦ by simp) |>.mul_left (2 * Real.pi)⁻¹)
    let g_haar : Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))) :=
      (fourierBasis (T := 2 * Real.pi)).repr.symm ⟨c, memℓp_gen (by simpa using hc_sum)⟩
    have hg_mem : MemLp (g_haar : AddCircle (2 * Real.pi) → ℂ) (ENNReal.ofReal 2) volume := by
      simpa only [ENNReal.ofReal_ofNat] using (Lp.memLp g_haar).of_haarAddCircle
    let g : Lp ℂ (ENNReal.ofReal 2) volume := hg_mem.toLp (g_haar : AddCircle (2 * Real.pi) → ℂ)
    have hcoeff : ∀ k : ℤ, fourierCoeff (g : AddCircle (2 * Real.pi) → ℂ) k = c k := fun k ↦ by
      rw [congrFun (fourierCoeff_congr_ae (ae_haarAddCircle_of_volume hg_mem.coeFn_toLp)) k,
        ← fourierBasis_repr g_haar k]
      change (((fourierBasis (T := 2 * Real.pi)).repr
        ((fourierBasis (T := 2 * Real.pi)).repr.symm
          ⟨c, memℓp_gen (by simpa using hc_sum)⟩) : lp (fun _ : ℤ ↦ ℂ) 2) k) = c k
      rw [LinearIsometryEquiv.apply_symm_apply]
    have hg_fin : gagliardoCircleESeminorm s 2 g ≠ ⊤ := by
      refine (mem_circleFracSobolev_two_iff_summable_fourierCoeff hs0 hs1
        (by simpa only [ENNReal.ofReal_ofNat] using Lp.memLp g)).mpr ?_
      have ha_sum : Summable fun k : ℤ ↦ ‖a k‖ ^ 2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp a).summable (by simp)
      have hw_sum : Summable fun k : ℤ ↦
          circleGagliardoFourierMultiplier s k * ‖fourierCoeff (g : _) k‖ ^ 2 := by
        refine Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (circleGagliardoFourierMultiplier_nonneg s k) (sq_nonneg _))
          (fun k ↦ ?_) ha_sum
        rw [hcoeff k]; dsimp [c]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hw_pos k).le),
          mul_pow, inv_pow, hw_sq k]
        have hratio : circleGagliardoFourierMultiplier s k *
            (2 * Real.pi + circleGagliardoFourierMultiplier s k)⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv]
          exact div_le_one_of_le₀ (by linarith [Real.two_pi_pos])
            (by linarith [Real.two_pi_pos, circleGagliardoFourierMultiplier_nonneg s k])
        simpa only [mul_assoc] using (mul_le_mul_of_nonneg_right hratio (sq_nonneg ‖a k‖)).trans_eq
          (one_mul _)
      have hc_pos : 0 < 4 * Real.pi ^ (1 - 2 * s) :=
        mul_pos (by norm_num) (Real.rpow_pos_of_pos Real.pi_pos _)
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        (hw_sum.mul_left (4 * Real.pi ^ (1 - 2 * s))⁻¹)
      have hlo := mul_le_mul_of_nonneg_right
        (circleGagliardoFourierMultiplier_lower_bound hs0 hs1 k)
        (sq_nonneg ‖fourierCoeff (g : AddCircle (2 * Real.pi) → ℂ) k‖)
      calc |(k : ℝ)| ^ (2 * s) * ‖fourierCoeff (g : _) k‖ ^ 2
          = (4 * Real.pi ^ (1 - 2 * s))⁻¹ *
              (4 * Real.pi ^ (1 - 2 * s) * |(k : ℝ)| ^ (2 * s) * ‖fourierCoeff (g : _) k‖ ^ 2) := by
            field_simp [hc_pos.ne']
        _ ≤ (4 * Real.pi ^ (1 - 2 * s))⁻¹ *
              (circleGagliardoFourierMultiplier s k * ‖fourierCoeff (g : _) k‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hc_pos.le)
    refine ⟨⟨g, hg_fin⟩, ?_⟩
    ext k; change (w k : ℂ) * fourierCoeff (g : AddCircle (2 * Real.pi) → ℂ) k = a k
    rw [hcoeff k]; dsimp [c]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (hw_pos k).ne',
      Complex.ofReal_one, one_mul]
  let e : CircleFracSobolev s 2 ℂ ≃ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
    LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩
  e.toContinuousLinearEquivOfBounds 1 (Real.sqrt 2)
    (fun f ↦ by
      rw [one_mul]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        ((hnorm_sq f).symm ▸ f.h2Inner_re_self_le_norm_sq hs0 hs1))
    (fun y ↦ by
      obtain ⟨f, rfl⟩ := e.surjective y
      rw [e.symm_apply_apply]
      have hle : ‖f‖ ^ 2 ≤ (Real.sqrt 2 * ‖e f‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two]
        change ‖f‖ ^ 2 ≤ 2 * ‖φ f‖ ^ 2
        rw [hnorm_sq f]; exact f.norm_sq_le_two_mul_h2Inner_re_self hs0 hs1
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hle)

theorem CircleFracSobolev.fourierHilbertEquiv_apply {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (f : CircleFracSobolev s 2 ℂ) (k : ℤ) :
    CircleFracSobolev.fourierHilbertEquiv hs0 hs1 f k =
      ((Real.sqrt (2 * Real.pi + circleGagliardoFourierMultiplier s k) : ℝ) : ℂ) *
        fourierCoeff (f.toLp : AddCircle (2 * Real.pi) → ℂ) k := rfl

theorem CircleFracSobolev.h2Inner_eq_inner_fourierHilbertEquiv {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (f g : CircleFracSobolev s 2 ℂ) :
    CircleFracSobolev.h2Inner s f g =
      ⟪CircleFracSobolev.fourierHilbertEquiv hs0 hs1 f,
        CircleFracSobolev.fourierHilbertEquiv hs0 hs1 g⟫ := by
  rw [CircleFracSobolev.h2Inner_def, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [CircleFracSobolev.fourierHilbertEquiv_apply, CircleFracSobolev.fourierHilbertEquiv_apply,
    RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  have hsq : ((Real.sqrt (2 * Real.pi + circleGagliardoFourierMultiplier s k) : ℝ) : ℂ) *
      ((Real.sqrt (2 * Real.pi + circleGagliardoFourierMultiplier s k) : ℝ) : ℂ) =
      ((2 * Real.pi + circleGagliardoFourierMultiplier s k : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt
      (by linarith [Real.two_pi_pos, circleGagliardoFourierMultiplier_nonneg s k])]
  rw [← hsq]; ring

/-- Hermitian symmetry `conj (h2Inner s f g) = h2Inner s g f`. -/
theorem CircleFracSobolev.conj_h2Inner {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (f g : CircleFracSobolev s 2 ℂ) :
    conj (CircleFracSobolev.h2Inner s f g) = CircleFracSobolev.h2Inner s g f := by
  simp only [CircleFracSobolev.h2Inner_eq_inner_fourierHilbertEquiv hs0 hs1, inner_conj_symm]

/-- Additivity of `h2Inner` in the first argument. -/
theorem CircleFracSobolev.h2Inner_add_left {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (f₁ f₂ g : CircleFracSobolev s 2 ℂ) :
    CircleFracSobolev.h2Inner s (f₁ + f₂) g =
      CircleFracSobolev.h2Inner s f₁ g + CircleFracSobolev.h2Inner s f₂ g := by
  simp only [CircleFracSobolev.h2Inner_eq_inner_fourierHilbertEquiv hs0 hs1, map_add,
    inner_add_left]

/-- Additivity of `h2Inner` in the second argument. -/
theorem CircleFracSobolev.h2Inner_add_right {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (f g₁ g₂ : CircleFracSobolev s 2 ℂ) :
    CircleFracSobolev.h2Inner s f (g₁ + g₂) =
      CircleFracSobolev.h2Inner s f g₁ + CircleFracSobolev.h2Inner s f g₂ := by
  simp only [CircleFracSobolev.h2Inner_eq_inner_fourierHilbertEquiv hs0 hs1, map_add,
    inner_add_right]

/-- Conjugate-homogeneity of `h2Inner` in the first argument. -/
theorem CircleFracSobolev.h2Inner_smul_left {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (c : ℂ) (f g : CircleFracSobolev s 2 ℂ) :
    CircleFracSobolev.h2Inner s (c • f) g = conj c * CircleFracSobolev.h2Inner s f g := by
  simp only [CircleFracSobolev.h2Inner_eq_inner_fourierHilbertEquiv hs0 hs1, map_smul,
    inner_smul_left]

/-- Homogeneity of `h2Inner` in the second argument. -/
theorem CircleFracSobolev.h2Inner_smul_right {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (c : ℂ) (f g : CircleFracSobolev s 2 ℂ) :
    CircleFracSobolev.h2Inner s f (c • g) = c * CircleFracSobolev.h2Inner s f g := by
  simp only [CircleFracSobolev.h2Inner_eq_inner_fourierHilbertEquiv hs0 hs1, map_smul,
    inner_smul_right]

@[simp]
theorem CircleFracSobolev.h2Inner_zero_left {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (g : CircleFracSobolev s 2 ℂ) : CircleFracSobolev.h2Inner s 0 g = 0 := by
  simp only [CircleFracSobolev.h2Inner_eq_inner_fourierHilbertEquiv hs0 hs1, map_zero,
    inner_zero_left]

@[simp]
theorem CircleFracSobolev.h2Inner_zero_right {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (f : CircleFracSobolev s 2 ℂ) : CircleFracSobolev.h2Inner s f 0 = 0 := by
  simp only [CircleFracSobolev.h2Inner_eq_inner_fourierHilbertEquiv hs0 hs1, map_zero,
    inner_zero_right]

/-- Cauchy--Schwarz inequality for `h2Inner`. -/
theorem CircleFracSobolev.norm_h2Inner_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (f g : CircleFracSobolev s 2 ℂ) :
    ‖CircleFracSobolev.h2Inner s f g‖ ≤
      Real.sqrt (CircleFracSobolev.h2Inner s f f).re *
        Real.sqrt (CircleFracSobolev.h2Inner s g g).re := by
  rw [CircleFracSobolev.h2Inner_eq_inner_fourierHilbertEquiv hs0 hs1,
    CircleFracSobolev.h2Inner_eq_inner_fourierHilbertEquiv hs0 hs1 f f,
    CircleFracSobolev.h2Inner_eq_inner_fourierHilbertEquiv hs0 hs1 g g]
  simp_rw [← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner (𝕜 := ℂ),
    Real.sqrt_sq (norm_nonneg _)]
  exact norm_inner_le_norm _ _

/-- Complex polarization identity for `h2Inner`. -/
theorem CircleFracSobolev.h2Inner_eq_polarization {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (f g : CircleFracSobolev s 2 ℂ) :
    4 * CircleFracSobolev.h2Inner s f g =
      ((((‖(f + g).toLp‖ ^ 2 + (f + g).seminorm ^ 2) -
          (‖(f - g).toLp‖ ^ 2 + (f - g).seminorm ^ 2) : ℝ) : ℂ) -
        I * (((‖(f + I • g).toLp‖ ^ 2 + (f + I • g).seminorm ^ 2) -
          (‖(f - I • g).toLp‖ ^ 2 + (f - I • g).seminorm ^ 2) : ℝ) : ℂ)) := by
  rw [Complex.ofReal_sub, Complex.ofReal_sub]
  simp_rw [← CircleFracSobolev.h2Inner_self hs0 hs1]
  rw [show CircleFracSobolev.h2Inner s (f - g) (f - g) =
      CircleFracSobolev.h2Inner s (f + (-1 : ℂ) • g) (f + (-1 : ℂ) • g) by
      rw [sub_eq_add_neg, neg_one_smul],
    show CircleFracSobolev.h2Inner s (f - I • g) (f - I • g) =
      CircleFracSobolev.h2Inner s (f + (-I) • g) (f + (-I) • g) by
      rw [sub_eq_add_neg, neg_smul] ]
  simp only [CircleFracSobolev.h2Inner_add_left hs0 hs1,
    CircleFracSobolev.h2Inner_add_right hs0 hs1, CircleFracSobolev.h2Inner_smul_left hs0 hs1,
    CircleFracSobolev.h2Inner_smul_right hs0 hs1, map_neg, map_one, Complex.conj_I]
  rw [show (4 : ℂ) * CircleFracSobolev.h2Inner s f g =
      2 * (1 - I ^ 2) * CircleFracSobolev.h2Inner s f g +
        2 * (1 + I ^ 2) * CircleFracSobolev.h2Inner s g f from by rw [Complex.I_sq]; ring]
  ring

end BoundsAndHilbert

/-! ### Part (iii): Exact `s = 1/2` law -/

section ExactHalf

private lemma toCircle_nsmul_coe (n : ℕ) (t : AddCircle (2 * Real.pi)) :
    (AddCircle.toCircle ((n : ℤ) • t) : ℂ) = (AddCircle.toCircle t : ℂ) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Nat.cast_succ, add_smul, one_smul, AddCircle.toCircle_add, Circle.coe_mul, ih, pow_succ]

/-- Exact linear multiplier law `ω_{1/2}(k) = 4 * π ^ 2 * |k|` (`k : ℤ`). -/
theorem circleGagliardoFourierMultiplier_half_eq (k : ℤ) :
    circleGagliardoFourierMultiplier (1 / 2) k = 4 * Real.pi ^ 2 * |(k : ℝ)| := by
  rw [circleGagliardoFourierMultiplier_natAbs, abs_intCast_eq_natAbs]
  set n : ℕ := k.natAbs
  let g : AddCircle (2 * Real.pi) → ℂ := fun t ↦ ∑ j ∈ Finset.range n, _root_.fourier (j : ℤ) t
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg_mem : MemLp g 2 AddCircle.haarAddCircle :=
    MemLp.of_bound hg_cont.aestronglyMeasurable n (ae_of_all _ fun t ↦
      (norm_sum_le _ _).trans (by simp [fourier_apply, Circle.norm_coe]))
  have hG_eq : hg_mem.toLp g =
      ∑ j ∈ Finset.range n, fourierLp (T := 2 * Real.pi) 2 (j : ℤ) := by
    apply Lp.ext
    have h0 : ∀ s : Finset ℕ,
        (⇑(∑ j ∈ s, fourierLp (T := 2 * Real.pi) 2 (j : ℤ)) :
          AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle]
        fun t ↦ ∑ j ∈ s, _root_.fourier (j : ℤ) t := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty =>
          simpa [Pi.zero_def] using (Lp.coeFn_zero ℂ 2 (AddCircle.haarAddCircle :
            Measure (AddCircle (2 * Real.pi))))
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add (fourierLp (T := 2 * Real.pi) 2 (a : ℤ))
            (∑ j ∈ s, fourierLp (T := 2 * Real.pi) 2 (j : ℤ)),
            coeFn_fourierLp (T := 2 * Real.pi) 2 (a : ℤ), ih] with t hadd hfa hsum
          simp only [Pi.add_apply] at hadd; rw [hadd, hfa, hsum, Finset.sum_insert ha]
    exact hg_mem.coeFn_toLp.trans (h0 (Finset.range n)).symm
  have hnorm_G : ‖hg_mem.toLp g‖ ^ 2 = (n : ℝ) := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hG_eq, sum_inner]
    simp_rw [inner_sum]
    have hsum : ∀ j ∈ Finset.range n,
        (∑ i ∈ Finset.range n,
          ⟪fourierLp (T := 2 * Real.pi) 2 (j : ℤ),
            fourierLp (T := 2 * Real.pi) 2 (i : ℤ)⟫) = (1 : ℂ) := fun j hj ↦ by
      have hor : ∀ i : ℕ, ⟪fourierLp (T := 2 * Real.pi) 2 (j : ℤ),
            fourierLp (T := 2 * Real.pi) 2 (i : ℤ)⟫ = if j = i then (1 : ℂ) else 0 := fun i ↦ by
        rw [orthonormal_iff_ite.mp (orthonormal_fourier (T := 2 * Real.pi)) (j : ℤ) (i : ℤ)]
        simp
      simp_rw [hor, Finset.sum_ite_eq, hj, ite_true]
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      RCLike.natCast_re]
  have hint_g : ∫⁻ t : AddCircle (2 * Real.pi), ‖g t‖ₑ ^ 2 =
      ENNReal.ofReal (2 * Real.pi * (n : ℝ)) := by
    have hhaar_int :
        ∫ t : AddCircle (2 * Real.pi), ‖g t‖ ^ 2 ∂AddCircle.haarAddCircle = (n : ℝ) := by
      have h1 : ∫ t : AddCircle (2 * Real.pi), ‖g t‖ ^ 2 ∂AddCircle.haarAddCircle =
          ∫ t : AddCircle (2 * Real.pi), ‖(hg_mem.toLp g) t‖ ^ 2 ∂AddCircle.haarAddCircle :=
        integral_congr_ae (hg_mem.coeFn_toLp.symm.mono fun t ht ↦ by dsimp only; rw [ht])
      have h2 : ∫ t : AddCircle (2 * Real.pi), ‖(hg_mem.toLp g) t‖ ^ 2 ∂AddCircle.haarAddCircle =
          ‖hg_mem.toLp g‖ ^ 2 := by
        have hre := congrArg RCLike.re
          (L2.inner_def (𝕜 := ℂ) (hg_mem.toLp g) (hg_mem.toLp g))
        rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) (hg_mem.toLp g) (hg_mem.toLp g))] at hre
        simp only [inner_self_eq_norm_sq_to_K] at hre
        norm_cast at hre
        exact hre.symm
      rw [h1, h2, hnorm_G]
    rw [AddCircle.integral_haarAddCircle, smul_eq_mul] at hhaar_int
    have hvol_int : ∫ t : AddCircle (2 * Real.pi), ‖g t‖ ^ 2 = 2 * Real.pi * (n : ℝ) := by
      rw [← hhaar_int, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
    have hg_int : Integrable (fun t : AddCircle (2 * Real.pi) ↦ ‖g t‖ ^ 2) volume :=
      (hg_cont.norm.pow 2 : Continuous fun t ↦ ‖g t‖ ^ 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← hvol_int, ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun t ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hl_eq : ∫⁻ t : AddCircle (2 * Real.pi),
      ‖(AddCircle.toCircle ((n : ℤ) • t) : ℂ) - 1‖ₑ ^ 2 /
        ‖(AddCircle.toCircle t : ℂ) - 1‖ₑ ^ (1 + 2 * (1 / 2 : ℝ)) =
      ∫⁻ t : AddCircle (2 * Real.pi), ‖g t‖ₑ ^ 2 := by
    have h0 : ∀ᵐ t : AddCircle (2 * Real.pi) ∂volume, t ∈ ({0} : Set (AddCircle (2 * Real.pi)))ᶜ :=
      compl_mem_ae_iff.mpr (by simp)
    refine lintegral_congr_ae ?_
    filter_upwards [h0] with t ht
    have hz_ne : (AddCircle.toCircle t : ℂ) ≠ 1 := fun h1 ↦ ht (by
      rw [Set.mem_singleton_iff]
      exact AddCircle.injective_toCircle Real.two_pi_pos.ne'
        (Circle.coe_inj.mp (by simpa using h1)))
    have hgeom : (AddCircle.toCircle ((n : ℤ) • t) : ℂ) - 1 =
        g t * ((AddCircle.toCircle t : ℂ) - 1) := by
      rw [toCircle_nsmul_coe, show g t = ∑ j ∈ Finset.range n, (AddCircle.toCircle t : ℂ) ^ j from
        Finset.sum_congr rfl fun j _ ↦ by rw [_root_.fourier_apply, toCircle_nsmul_coe],
        geom_sum_mul]
    rw [show (1 + 2 * (1 / 2 : ℝ)) = (2 : ℝ) by norm_num, ENNReal.rpow_two, hgeom, eNorm_mul,
      mul_pow, ENNReal.mul_div_cancel_right
        (pow_ne_zero 2 (eNorm_ne_zero.mpr (sub_ne_zero.mpr hz_ne)))
        (ENNReal.pow_ne_top eNorm_lt_top.ne)]
  rw [circleGagliardoFourierMultiplier_def, hl_eq, hint_g,
    ENNReal.toReal_ofReal (mul_nonneg Real.two_pi_pos.le (Nat.cast_nonneg _))]
  ring

/-- Exact `s = 1/2` Parseval identity for `gagliardoCircleESeminorm (1 / 2) 2 u`. -/
theorem gagliardoCircleESeminorm_half_eq_tsum_fourierCoeff
    {u : AddCircle (2 * Real.pi) → ℂ} (hu : MemLp u 2 volume) :
    gagliardoCircleESeminorm (1 / 2) 2 u =
      ∑' k : ℤ, ENNReal.ofReal (4 * Real.pi ^ 2 * |(k : ℝ)|) *
        ENNReal.ofReal (‖fourierCoeff u k‖ ^ 2) := by
  rw [gagliardoCircleESeminorm_eq_tsum_fourierCoeff (by norm_num) (by norm_num) hu]
  exact tsum_congr fun k ↦ by rw [circleGagliardoFourierMultiplier_half_eq]

/-- Exact `s = 1/2` Parseval identity on `CircleFracSobolev (1 / 2) 2 ℂ`. -/
theorem CircleFracSobolev.seminorm_sq_half_eq_tsum (f : CircleFracSobolev (1 / 2) 2 ℂ) :
    f.seminorm ^ 2 =
      4 * Real.pi ^ 2 *
        ∑' k : ℤ, |(k : ℝ)| * ‖fourierCoeff (f.toLp : AddCircle (2 * Real.pi) → ℂ) k‖ ^ 2 := by
  rw [f.seminorm_sq_eq_tsum_fourierCoeff (by norm_num) (by norm_num)]
  simp_rw [circleGagliardoFourierMultiplier_half_eq, mul_assoc]
  rw [tsum_mul_left, tsum_mul_left, ← mul_assoc]

end ExactHalf

/-! ### Part (iv): Exact ratio `ω_s(2) / ω_s(1)` and non-proportionality -/

section RatioAndNonProportionality

/-- Exact ratio `ω_s(2) / ω_s(1) = 4 / (3 - 2 * s)` for `0 < s < 1`. -/
theorem circleGagliardoFourierMultiplier_two_div_one {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    circleGagliardoFourierMultiplier s 2 / circleGagliardoFourierMultiplier s 1 =
      4 / (3 - 2 * s) := by
  let A : ℝ := ∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ (1 - 2 * s)
  let B : ℝ := ∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ (1 - 2 * s) * Real.cos x ^ 2
  have hf1_int := intervalIntegrable_sin_sq_div_sin_rpow hs1 1
  have hf2_int := intervalIntegrable_sin_sq_div_sin_rpow hs1 2
  have h1_ae : (fun x : ℝ ↦ Real.sin ((1 : ℕ) * x) ^ 2 / Real.sin x ^ (1 + 2 * s)) =ᵐ[
      volume.restrict (Ioc 0 (Real.pi / 2))] fun x : ℝ ↦ Real.sin x ^ (1 - 2 * s) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ by
      dsimp only; rw [Nat.cast_one, one_mul, ← Real.rpow_two,
        ← Real.rpow_sub (sin_pos_of_mem_Ioc_half_pi hx)]; ring_nf
  have h2_ae : (fun x : ℝ ↦ Real.sin ((2 : ℕ) * x) ^ 2 / Real.sin x ^ (1 + 2 * s)) =ᵐ[
      volume.restrict (Ioc 0 (Real.pi / 2))]
      fun x : ℝ ↦ 4 * (Real.sin x ^ (1 - 2 * s) * Real.cos x ^ 2) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ by
      have hsp := sin_pos_of_mem_Ioc_half_pi hx
      dsimp only
      rw [Nat.cast_ofNat, Real.sin_two_mul, mul_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
        ← Real.rpow_two (Real.sin x), div_eq_mul_inv, ← Real.rpow_neg hsp.le]
      calc 4 * Real.sin x ^ (2 : ℝ) * Real.cos x ^ 2 * Real.sin x ^ (-(1 + 2 * s))
          = 4 * (Real.sin x ^ (2 : ℝ) * Real.sin x ^ (-(1 + 2 * s)) * Real.cos x ^ 2) := by ring
        _ = 4 * (Real.sin x ^ (1 - 2 * s) * Real.cos x ^ 2) := by
            rw [← Real.rpow_add hsp]; ring_nf
  have hA_int : IntervalIntegrable (fun x : ℝ ↦ Real.sin x ^ (1 - 2 * s)) volume 0 (Real.pi / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_div_two_pos.le).mpr
      (hf1_int.1.congr h1_ae)
  have hB_int : IntervalIntegrable (fun x : ℝ ↦ Real.sin x ^ (1 - 2 * s) * Real.cos x ^ 2)
      volume 0 (Real.pi / 2) := by
    have h4B := (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_div_two_pos.le).mpr
      (hf2_int.1.congr h2_ae)
    simpa only [inv_mul_cancel_left₀ (by norm_num : (4 : ℝ) ≠ 0)] using h4B.const_mul (4 : ℝ)⁻¹
  have hw1 : circleGagliardoFourierMultiplier s 1 = 2 * Real.pi * 2 ^ (3 - 2 * s) * A := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl,
      circleGagliardoFourierMultiplier_eq_intervalIntegral hs1 1]
    dsimp [A]; congr 1
    rw [intervalIntegral.integral_of_le Real.pi_div_two_pos.le,
      intervalIntegral.integral_of_le Real.pi_div_two_pos.le]
    exact integral_congr_ae h1_ae
  have hw2 : circleGagliardoFourierMultiplier s 2 = 2 * Real.pi * 2 ^ (3 - 2 * s) * (4 * B) := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,
      circleGagliardoFourierMultiplier_eq_intervalIntegral hs1 2]
    dsimp [B]; congr 1
    rw [intervalIntegral.integral_of_le Real.pi_div_two_pos.le,
      intervalIntegral.integral_of_le Real.pi_div_two_pos.le, ← integral_const_mul]
    exact integral_congr_ae h2_ae
  have hIBP : ∀ ε ∈ Ioo (0 : ℝ) (Real.pi / 2),
      (∫ x in ε..(Real.pi / 2), Real.sin x ^ (1 - 2 * s) * Real.cos x ^ 2) =
        -(Real.cos ε * (Real.sin ε ^ (2 - 2 * s) / (2 - 2 * s))) +
          (1 / (2 - 2 * s)) * ((∫ x in ε..(Real.pi / 2), Real.sin x ^ (1 - 2 * s)) -
            ∫ x in ε..(Real.pi / 2), Real.sin x ^ (1 - 2 * s) * Real.cos x ^ 2) := by
    intro ε hε
    let v : ℝ → ℝ := fun x ↦ Real.sin x ^ (2 - 2 * s) / (2 - 2 * s)
    let v' : ℝ → ℝ := fun x ↦ Real.sin x ^ (1 - 2 * s) * Real.cos x
    have hsin_pos_on : ∀ x ∈ [[ε, Real.pi / 2]], 0 < Real.sin x := fun x hx ↦ by
      rw [uIcc_of_le hε.2.le] at hx
      exact sin_pos_of_mem_Ioc_half_pi ⟨hε.1.trans_le hx.1, hx.2⟩
    have hv_deriv : ∀ x ∈ [[ε, Real.pi / 2]], HasDerivAt v (v' x) x := fun x hx ↦ by
      refine (((Real.hasDerivAt_rpow_const (p := 2 - 2 * s)
        (Or.inl (hsin_pos_on x hx).ne')).comp x (Real.hasDerivAt_sin x)).div_const
          (2 - 2 * s)).congr_deriv ?_
      have h2s : 2 - 2 * s ≠ 0 := by linarith
      dsimp [v']; field_simp [h2s]; ring_nf
    have hv'_int : IntervalIntegrable v' volume ε (Real.pi / 2) := ContinuousOn.intervalIntegrable
      ((ContinuousOn.rpow_const Real.continuous_sin.continuousOn
        fun x hx ↦ Or.inl (hsin_pos_on x hx).ne').mul Real.continuous_cos.continuousOn)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ ↦ Real.hasDerivAt_cos x)
      hv_deriv (Real.continuous_sin.neg.intervalIntegrable _ _) hv'_int
    have hlhs : ∫ x in ε..(Real.pi / 2), Real.cos x * v' x =
        ∫ x in ε..(Real.pi / 2), Real.sin x ^ (1 - 2 * s) * Real.cos x ^ 2 :=
      intervalIntegral.integral_congr fun x _ ↦ by dsimp [v']; ring
    have hrhs_int : ∫ x in ε..(Real.pi / 2), -Real.sin x * v x =
        -(1 / (2 - 2 * s)) * ((∫ x in ε..(Real.pi / 2), Real.sin x ^ (1 - 2 * s)) -
          ∫ x in ε..(Real.pi / 2), Real.sin x ^ (1 - 2 * s) * Real.cos x ^ 2) := by
      have heq : ∫ x in ε..(Real.pi / 2), -Real.sin x * v x =
          ∫ x in ε..(Real.pi / 2), -(1 / (2 - 2 * s)) *
            (Real.sin x ^ (1 - 2 * s) - Real.sin x ^ (1 - 2 * s) * Real.cos x ^ 2) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        have hsp := hsin_pos_on x hx
        have hsin3 : Real.sin x * Real.sin x ^ (2 - 2 * s) =
            Real.sin x ^ (1 - 2 * s) * (1 - Real.cos x ^ 2) := by
          rw [← Real.sin_sq, ← Real.rpow_two (Real.sin x)]
          nth_rw 1 [← Real.rpow_one (Real.sin x)]
          rw [← Real.rpow_add hsp, ← Real.rpow_add hsp]; ring_nf
        dsimp [v]
        calc -Real.sin x * (Real.sin x ^ (2 - 2 * s) / (2 - 2 * s))
            = -(1 / (2 - 2 * s)) * (Real.sin x * Real.sin x ^ (2 - 2 * s)) := by ring
          _ = -(1 / (2 - 2 * s)) * (Real.sin x ^ (1 - 2 * s) -
                Real.sin x ^ (1 - 2 * s) * Real.cos x ^ 2) := by rw [hsin3]; ring
      have hε_mem : ε ∈ [[(0 : ℝ), Real.pi / 2]] := by
        rw [uIcc_of_le Real.pi_div_two_pos.le]; exact ⟨hε.1.le, hε.2.le⟩
      rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        (hA_int.mono_set (uIcc_subset_uIcc hε_mem right_mem_uIcc))
        (hB_int.mono_set (uIcc_subset_uIcc hε_mem right_mem_uIcc))]
    conv_lhs => rw [← hlhs, hibp, hrhs_int, Real.cos_pi_div_two, zero_mul, zero_sub]
    dsimp [v]; ring
  have hA_uIcc : IntegrableOn (fun x : ℝ ↦ Real.sin x ^ (1 - 2 * s))
      [[(0 : ℝ), Real.pi / 2]] volume := by
    rw [uIcc_of_le Real.pi_div_two_pos.le]; exact hA_int.1.congr_set_ae Ioc_ae_eq_Icc.symm
  have hB_uIcc : IntegrableOn (fun x : ℝ ↦ Real.sin x ^ (1 - 2 * s) * Real.cos x ^ 2)
      [[(0 : ℝ), Real.pi / 2]] volume := by
    rw [uIcc_of_le Real.pi_div_two_pos.le]; exact hB_int.1.congr_set_ae Ioc_ae_eq_Icc.symm
  have hmem_Icc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (Real.pi / 2) :=
    Ioo_mem_nhdsGT Real.pi_div_two_pos
  have hmem_uIcc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ [[(0 : ℝ), Real.pi / 2]] :=
    hmem_Icc.mono fun _ h ↦ by rw [uIcc_of_le Real.pi_div_two_pos.le]; exact ⟨h.1.le, h.2.le⟩
  have ht_A := (intervalIntegral.continuousOn_primitive_interval_left
    hA_uIcc 0 left_mem_uIcc).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_id.mono_left nhdsWithin_le_nhds) hmem_uIcc)
  have ht_B := (intervalIntegral.continuousOn_primitive_interval_left
    hB_uIcc 0 left_mem_uIcc).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_id.mono_left nhdsWithin_le_nhds) hmem_uIcc)
  have ht_bd : Tendsto
      (fun ε : ℝ ↦ -(Real.cos ε * (Real.sin ε ^ (2 - 2 * s) / (2 - 2 * s))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous fun ε : ℝ ↦ -(Real.cos ε * (Real.sin ε ^ (2 - 2 * s) / (2 - 2 * s))) :=
      (Real.continuous_cos.mul ((Real.continuous_sin.rpow_const
        fun _ ↦ Or.inr (by linarith)).div_const _)).neg
    simpa [Real.sin_zero, Real.zero_rpow (by linarith : 2 - 2 * s ≠ 0)] using
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hAB : B = 0 + (1 / (2 - 2 * s)) * (A - B) :=
    tendsto_nhds_unique (ht_B.congr' (hmem_Icc.mono hIBP))
      (ht_bd.add ((tendsto_const_nhds (x := 1 / (2 - 2 * s))).mul (ht_A.sub ht_B)))
  have hw1_pos := circleGagliardoFourierMultiplier_pos hs0 hs1 one_ne_zero
  have hA_ne : A ≠ 0 := fun hA0 ↦ by rw [hA0, mul_zero] at hw1; linarith
  rw [hw2, hw1, mul_div_mul_left _ _ (by positivity : 2 * Real.pi * 2 ^ (3 - 2 * s) ≠ 0)]
  have h3B : (3 - 2 * s) * B = A := by
    have h2s : 2 - 2 * s ≠ 0 := by linarith
    field_simp [h2s] at hAB; linarith
  have h3_ne : 3 - 2 * s ≠ 0 := by linarith
  have hB_ne : B ≠ 0 := fun hB0 ↦ hA_ne (by rw [← h3B, hB0, mul_zero])
  rw [← h3B]; field_simp [hB_ne, h3_ne]

/-- Ratio inequality `4 ^ s < ω_s(2) / ω_s(1)` for `s ∈ (0, 1 / 2)`. -/
theorem circleGagliardoFourierMultiplier_ratio_gt_four_rpow {s : ℝ} (hs0 : 0 < s)
    (hs_half : s < 1 / 2) :
    (4 : ℝ) ^ s < circleGagliardoFourierMultiplier s 2 / circleGagliardoFourierMultiplier s 1 := by
  have hs1 : s < 1 := hs_half.trans (by norm_num)
  rw [circleGagliardoFourierMultiplier_two_div_one hs0 hs1]
  let l : ℝ := (2 * (1 - s))⁻¹
  have hl_pos : 0 < l := by dsimp [l]; positivity
  have hl_lt : l < 1 := by dsimp [l]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have hcomb : l * (3 - 2 * s) + (1 - l) * 1 = 2 := by
    dsimp [l]; have : 2 * (1 - s) ≠ 0 := by linarith
    field_simp [this]; ring
  have hconc := strictConcaveOn_log_Ioi.2 (mem_Ioi.mpr (by linarith : 0 < 3 - 2 * s))
    (mem_Ioi.mpr zero_lt_one) (by linarith : (3 - 2 * s) ≠ 1) hl_pos (sub_pos.mpr hl_lt)
    (add_sub_cancel l 1)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcomb, Real.log_one, mul_zero,
    add_zero] at hconc
  have hlog : Real.log (3 - 2 * s) < (1 - s) * Real.log 4 := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hmul : Real.log (3 - 2 * s) < 2 * (1 - s) * Real.log 2 := by
      calc Real.log (3 - 2 * s) = 2 * (1 - s) * (l * Real.log (3 - 2 * s)) := by
            dsimp [l]; rw [← mul_assoc, mul_inv_cancel₀ (by linarith : 2 * (1 - s) ≠ 0), one_mul]
        _ < 2 * (1 - s) * Real.log 2 := mul_lt_mul_of_pos_left hconc (by linarith)
    rw [h4, show (1 - s) * (2 * Real.log 2) = 2 * (1 - s) * Real.log 2 by ring]; exact hmul
  have hexp : 3 - 2 * s < (4 : ℝ) ^ (1 - s) := by
    have h := Real.exp_lt_exp.mpr hlog
    rwa [Real.exp_log (by linarith), mul_comm (1 - s) _,
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)] at h
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 4), Real.rpow_one] at hexp
  exact (lt_div_iff₀ (by linarith)).mpr
    (by simpa [mul_comm] using (lt_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) s)).mp hexp)

/-- Ratio inequality `ω_s(2) / ω_s(1) < 4 ^ s` for `s ∈ (1 / 2, 1)`. -/
theorem circleGagliardoFourierMultiplier_ratio_lt_four_rpow {s : ℝ} (hs_half : 1 / 2 < s)
    (hs1 : s < 1) :
    circleGagliardoFourierMultiplier s 2 / circleGagliardoFourierMultiplier s 1 < (4 : ℝ) ^ s := by
  have hs0 : 0 < s := lt_trans (by norm_num) hs_half
  rw [circleGagliardoFourierMultiplier_two_div_one hs0 hs1]
  have hconc := strictConcaveOn_log_Ioi.2 (mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2))
    (mem_Ioi.mpr zero_lt_one) (by norm_num : (2 : ℝ) ≠ 1)
    (by linarith : 0 < 2 - 2 * s) (by linarith : 0 < 2 * s - 1) (by ring)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    show (2 - 2 * s) * 2 + (2 * s - 1) * 1 = 3 - 2 * s by ring,
    Real.log_one, mul_zero, add_zero] at hconc
  have hlog : (1 - s) * Real.log 4 < Real.log (3 - 2 * s) := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [h4, show (1 - s) * (2 * Real.log 2) = (2 - 2 * s) * Real.log 2 by ring]; exact hconc
  have hexp : (4 : ℝ) ^ (1 - s) < 3 - 2 * s := by
    have h := Real.exp_lt_exp.mpr hlog
    rwa [Real.exp_log (by linarith), mul_comm (1 - s) _,
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)] at h
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 4), Real.rpow_one] at hexp
  exact (div_lt_iff₀ (by linarith)).mpr
    (by simpa [mul_comm] using (div_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num) s)).mp hexp)

/-- Strict non-proportionality: for `s ∈ (0, 1) \ {1 / 2}`, `ω_s(k)` is never a constant
multiple of `|k| ^ (2 * s)`. -/
theorem not_exists_const_mul_eq_circleGagliardoFourierMultiplier {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) (hs_ne : s ≠ 1 / 2) :
    ¬ ∃ η : ℝ, ∀ k : ℤ, circleGagliardoFourierMultiplier s k = η * |(k : ℝ)| ^ (2 * s) := by
  rintro ⟨η, hη⟩
  have h1 : circleGagliardoFourierMultiplier s 1 = η := by simpa using hη 1
  have h2 : circleGagliardoFourierMultiplier s 2 = η * (4 : ℝ) ^ s := by
    have hpow : |(2 : ℝ)| ^ (2 * s) = (4 : ℝ) ^ s := by
      rw [abs_of_pos zero_lt_two, Real.rpow_mul zero_le_two]; norm_num
    have h := hη 2
    rwa [Int.cast_ofNat, hpow] at h
  have hw1_ne := (circleGagliardoFourierMultiplier_pos hs0 hs1 one_ne_zero).ne'
  have hratio : circleGagliardoFourierMultiplier s 2 / circleGagliardoFourierMultiplier s 1 =
      (4 : ℝ) ^ s := by
    rw [h2, h1, mul_div_cancel_left₀ _ (by rwa [← h1])]
  rcases lt_or_gt_of_ne hs_ne with hs_lt | hs_gt
  · linarith [circleGagliardoFourierMultiplier_ratio_gt_four_rpow hs0 hs_lt]
  · linarith [circleGagliardoFourierMultiplier_ratio_lt_four_rpow hs_gt hs1]

end RatioAndNonProportionality

end Complex
