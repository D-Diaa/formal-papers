/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.CircleFractionalSobolev.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Complex.Poisson.Integral

import Mathlib.Analysis.Convolution
import TauCeti.Analysis.Complex.Poisson.Series
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Poisson Semigroup on Circle Fractional Sobolev Spaces $W^{s,p}(\mathbb{T})$

Circle Poisson kernel $P_r(t)$, Poisson convolution $(P_r * f)(\theta)$, semigroup composition,
$L^p$ and $W^{s,p}$ contraction, and strong continuity as $r \to 1^-$ on
`Complex.CircleFracSobolev s p F` for $1 \le p < \infty$.

## Main declarations
* `Complex.circlePoissonKernel`: circle Poisson kernel `(1 - r^2) / ‖1 - r * e^{it}‖^2`, Fourier
  series (`Complex.hasSum_circlePoissonKernel`), normalization
  (`Complex.integral_circlePoissonKernel`), tail estimate (`Complex.circlePoissonKernel_tail_le`),
  and semigroup convolution identity (`Complex.circlePoissonKernel_conv_semigroup`).
* `Complex.circlePoissonConv`: Poisson convolution `(2π)⁻¹ • ∫ t, P_r(t) • f(θ - t)`, link to
  `TauCeti.planarPoissonIntegral`, continuity, Fourier multiplier law, and semigroup law
  (`Complex.circlePoissonConv_comp`).
* `Complex.eLpNorm_circlePoissonConv_le`, `Complex.poissonConvLpCLM`,
  `Complex.gagliardoCircleESeminorm_circlePoissonConv_le`,
  `Complex.CircleFracSobolev.poissonConvCLM`, `Complex.CircleFracSobolev.poissonConvCLMComplex`:
  $L^p$ and $W^{s,p}$ contractions (`1 ≤ p < ∞`).
* `Complex.tendsto_eLpNorm_circlePoissonConv_sub`, `Complex.tendsto_lp_circlePoissonConv`,
  `Complex.tendsto_gagliardoCircleSeminorm_circlePoissonConv_sub`,
  `Complex.tendsto_circleFracSobolev_poissonConv`: approximate-identity convergence in $L^p$ and
  strong continuity in $W^{s,p}(\mathbb{T}; F)$ as $r \to 1^-$.
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Complex

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Circle Poisson kernel `circlePoissonKernel` -/

section Kernel

/-- Circle Poisson kernel `P_r(t) = (1 - r^2) / ‖1 - r * e^{it}‖^2` on `AddCircle (2π)`. -/
def circlePoissonKernel (r : ℝ) (t : AddCircle (2 * Real.pi)) : ℝ :=
  (1 - r ^ 2) / ‖1 - (r : ℂ) * (AddCircle.toCircle t : ℂ)‖ ^ 2

/-- Definitional formula for `Complex.circlePoissonKernel`. -/
theorem circlePoissonKernel_def (r : ℝ) (t : AddCircle (2 * Real.pi)) :
    circlePoissonKernel r t =
      (1 - r ^ 2) / ‖1 - (r : ℂ) * (AddCircle.toCircle t : ℂ)‖ ^ 2 := rfl

@[simp, grind =] theorem circlePoissonKernel_zero (t : AddCircle (2 * Real.pi)) :
    circlePoissonKernel 0 t = 1 := by simp [circlePoissonKernel_def]

@[simp, grind =] theorem circlePoissonKernel_neg (r : ℝ) (t : AddCircle (2 * Real.pi)) :
    circlePoissonKernel r (-t) = circlePoissonKernel r t := by
  rw [circlePoissonKernel_def, circlePoissonKernel_def, AddCircle.toCircle_neg,
    Circle.coe_inv_eq_conj]
  have hconj : 1 - (r : ℂ) * (starRingEnd ℂ) (AddCircle.toCircle t : ℂ) =
      (starRingEnd ℂ) (1 - (r : ℂ) * (AddCircle.toCircle t : ℂ)) := by simp
  rw [hconj, Complex.norm_conj]

/-- Nonnegativity of `Complex.circlePoissonKernel` for `0 ≤ r ≤ 1`. -/
theorem circlePoissonKernel_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (t : AddCircle (2 * Real.pi)) : 0 ≤ circlePoissonKernel r t := by
  rw [circlePoissonKernel_def]; exact div_nonneg (by nlinarith) (sq_nonneg _)

private lemma one_sub_le_norm_one_sub_mul_toCircle {r : ℝ} (hr0 : 0 ≤ r)
    (t : AddCircle (2 * Real.pi)) :
    1 - r ≤ ‖1 - (r : ℂ) * (AddCircle.toCircle t : ℂ)‖ := by
  have hle : ‖(r : ℂ) * (AddCircle.toCircle t : ℂ)‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, Circle.norm_coe, mul_one]
  calc 1 - r = ‖(1 : ℂ)‖ - ‖(r : ℂ) * (AddCircle.toCircle t : ℂ)‖ := by rw [norm_one, hle]
    _ ≤ ‖1 - (r : ℂ) * (AddCircle.toCircle t : ℂ)‖ := norm_sub_norm_le _ _

/-- Strict positivity of `Complex.circlePoissonKernel` for `0 ≤ r < 1`. -/
theorem circlePoissonKernel_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (t : AddCircle (2 * Real.pi)) : 0 < circlePoissonKernel r t := by
  rw [circlePoissonKernel_def]
  exact div_pos (by nlinarith) (sq_pos_of_pos
    (lt_of_lt_of_le (sub_pos.mpr hr1) (one_sub_le_norm_one_sub_mul_toCircle hr0 t)))

/-- Uniform upper bound `circlePoissonKernel r t ≤ (1 + r) / (1 - r)` for `0 ≤ r < 1`. -/
theorem circlePoissonKernel_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (t : AddCircle (2 * Real.pi)) :
    circlePoissonKernel r t ≤ (1 + r) / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hden := one_sub_le_norm_one_sub_mul_toCircle hr0 t
  have hsq : (1 - r) ^ 2 ≤ ‖1 - (r : ℂ) * (AddCircle.toCircle t : ℂ)‖ ^ 2 := by nlinarith
  rw [circlePoissonKernel_def]
  calc (1 - r ^ 2) / ‖1 - (r : ℂ) * (AddCircle.toCircle t : ℂ)‖ ^ 2
      ≤ (1 - r ^ 2) / (1 - r) ^ 2 :=
        div_le_div_of_nonneg_left (by nlinarith) (sq_pos_of_pos h1r) hsq
    _ = (1 + r) / (1 - r) := by
        rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring, sq, mul_div_mul_left _ _ h1r.ne']

/-- Continuity of `Complex.circlePoissonKernel r` for `0 ≤ r < 1`. -/
theorem continuous_circlePoissonKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (circlePoissonKernel r) := by
  rw [show circlePoissonKernel r = fun t ↦
      (1 - r ^ 2) / ‖1 - (r : ℂ) * (AddCircle.toCircle t : ℂ)‖ ^ 2 from
    funext (circlePoissonKernel_def r)]
  refine Continuous.div continuous_const
    (((continuous_const.sub (continuous_const.mul
      (continuous_subtype_val.comp AddCircle.continuous_toCircle))).norm).pow 2) fun t ↦ ?_
  exact (sq_pos_of_pos (lt_of_lt_of_le (sub_pos.mpr hr1)
    (one_sub_le_norm_one_sub_mul_toCircle hr0 t))).ne'

/-- Integrability of `Complex.circlePoissonKernel r` on `AddCircle (2 * Real.pi)` (`0 ≤ r < 1`). -/
theorem integrable_circlePoissonKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Integrable (circlePoissonKernel r) volume :=
  (continuous_circlePoissonKernel hr0 hr1).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Identification of `Complex.circlePoissonKernel` with `poissonKernel` on the unit circle. -/
theorem circlePoissonKernel_eq_poissonKernel (r : ℝ) (θ φ : AddCircle (2 * Real.pi)) :
    circlePoissonKernel r (θ - φ) =
      poissonKernel 0 ((r : ℂ) * (AddCircle.toCircle θ : ℂ)) (AddCircle.toCircle φ) := by
  rw [circlePoissonKernel_def, poissonKernel_def, sub_zero, sub_zero,
    Circle.norm_coe, one_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe,
    mul_one, sq_abs]
  congr 1
  have hfac : (AddCircle.toCircle φ : ℂ) - (r : ℂ) * (AddCircle.toCircle θ : ℂ) =
      (AddCircle.toCircle φ : ℂ) * (1 - (r : ℂ) * (AddCircle.toCircle (θ - φ) : ℂ)) := by
    have hmul : (AddCircle.toCircle φ : ℂ) * (starRingEnd ℂ) (AddCircle.toCircle φ : ℂ) = 1 := by
      rw [Complex.mul_conj', Circle.norm_coe]; norm_num
    rw [show θ - φ = θ + (-φ) from sub_eq_add_neg θ φ, AddCircle.toCircle_add,
      AddCircle.toCircle_neg, Circle.coe_mul, Circle.coe_inv_eq_conj]
    linear_combination ((r : ℂ) * (AddCircle.toCircle θ : ℂ)) * hmul
  rw [hfac, norm_mul, Circle.norm_coe, one_mul]

/-- Trigonometric cosine formula for `Complex.circlePoissonKernel`. -/
theorem circlePoissonKernel_eq_div_cos (r t : ℝ) :
    circlePoissonKernel r (t : AddCircle (2 * Real.pi)) =
      (1 - r ^ 2) / (1 - 2 * r * Real.cos t + r ^ 2) := by
  rw [circlePoissonKernel_def, AddCircle.toCircle_apply_mk,
    div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero,
    Complex.sub_im, Complex.one_im, Complex.mul_im, add_zero, zero_sub, neg_mul]
  congr 1; nlinarith [Real.cos_sq_add_sin_sq t]

private lemma hasSum_int_of_nat_neg {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℤ → E} (hf_pos : Summable fun n : ℕ ↦ f (n + 1))
    (hf_neg : Summable fun n : ℕ ↦ f (-(n + 1 : ℕ)))
    {s : E} (hsum : HasSum (fun n : ℕ ↦ f (n + 1) + f (-(n + 1 : ℕ))) s) :
    HasSum f (f 0 + s) := by
  have hf_nat : Summable fun n : ℕ ↦ f n :=
    (summable_nat_add_iff 1).mp (by simpa only [Nat.cast_add, Nat.cast_one] using hf_pos)
  have hf_nneg : Summable fun n : ℕ ↦ f (-n) :=
    (summable_nat_add_iff 1).mp (by
      simpa only [Nat.cast_add, Nat.cast_one, neg_add_rev] using (hf_neg.congr fun n ↦ by simp))
  have hf := summable_int_iff_summable_nat_and_neg.mpr ⟨hf_nat, hf_nneg⟩
  have htsum : ∑' k : ℤ, f k = f 0 + s := by
    rw [tsum_int_eq_zero_add_tsum_pnat hf, tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ f n),
      tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ f (-n)), add_assoc]
    congr 1
    simpa [Nat.cast_add, Nat.cast_one] using (hf_pos.hasSum.add hf_neg.hasSum).unique hsum
  exact htsum ▸ hf.hasSum

/-- **Fourier series of the circle Poisson kernel**: for `0 ≤ r < 1`,
`∑' k : ℤ, (r : ℂ) ^ k.natAbs * AddCircle.toCircle (k • t) = circlePoissonKernel r t`. -/
theorem hasSum_circlePoissonKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (t : AddCircle (2 * Real.pi)) :
    HasSum (fun k : ℤ ↦ (r : ℂ) ^ k.natAbs * (AddCircle.toCircle (k • t) : ℂ))
      (circlePoissonKernel r t : ℂ) := by
  let f : ℤ → ℂ := fun k ↦ (r : ℂ) ^ k.natAbs * (AddCircle.toCircle (k • t) : ℂ)
  have hnorm_lt : ‖((r : ℂ) * (AddCircle.toCircle t : ℂ) - 0)‖ < ‖(1 : ℂ) - 0‖ := by
    simp [Complex.norm_real, Real.norm_of_nonneg hr0, Circle.norm_coe, hr1]
  have htau := TauCeti.hasSum_poissonKernel (c := 0)
    (w := (r : ℂ) * (AddCircle.toCircle t : ℂ)) (z := 1) hnorm_lt
  have hker : poissonKernel 0 ((r : ℂ) * (AddCircle.toCircle t : ℂ)) 1 =
      circlePoissonKernel r t := by
    simpa [AddCircle.toCircle_zero, Circle.coe_one, sub_zero] using
      (circlePoissonKernel_eq_poissonKernel r t 0).symm
  rw [hker] at htau
  have htauC := Complex.ofRealCLM.hasSum htau
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_sub, Complex.ofReal_one] at htauC
  have hsum_pair : HasSum (fun n : ℕ ↦ f (n + 1) + f (-(n + 1 : ℕ)))
      ((circlePoissonKernel r t : ℂ) - 1) := by
    refine htauC.congr_fun fun n ↦ ?_
    have hz : ((r : ℂ) * (AddCircle.toCircle t : ℂ)) ^ (n + 1) = f (n + 1) := by
      dsimp [f]; rw [mul_pow, ← Circle.coe_pow, ← AddCircle.toCircle_nsmul, ← natCast_zsmul,
        show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega]
      congr 2
    have hconj : (starRingEnd ℂ) (f (n + 1)) = f (-(n + 1 : ℕ)) := by
      dsimp [f]
      rw [map_mul, map_pow, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj,
        ← AddCircle.toCircle_neg, ← neg_smul, ← Int.natAbs_neg ((n : ℤ) + 1),
        show -((n : ℤ) + 1) = -(↑(n + 1) : ℤ) by omega]
    simp only [div_one, sub_zero, hz, ← hconj, Complex.add_conj, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
  have hf_pos : Summable fun n : ℕ ↦ f (n + 1) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).comp_injective
      Nat.succ_injective) fun n ↦ by
      dsimp [f]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0, Circle.norm_coe, mul_one,
        show ((n : ℤ) + 1).natAbs = n + 1 by omega]
  have hf_neg : Summable fun n : ℕ ↦ f (-(n + 1 : ℕ)) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).comp_injective
      Nat.succ_injective) fun n ↦ by
      dsimp [f]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0, Circle.norm_coe, mul_one,
        Int.natAbs_neg, show ((n : ℤ) + 1).natAbs = n + 1 by omega]
  have hres := hasSum_int_of_nat_neg hf_pos hf_neg hsum_pair
  rwa [show f 0 = 1 by simp [f], add_sub_cancel] at hres

/-- Fourier coefficients of `Complex.circlePoissonKernel r` (`0 ≤ r < 1`). -/
theorem fourierCoeff_circlePoissonKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℤ) :
    fourierCoeff (fun t : AddCircle (2 * Real.pi) ↦ (circlePoissonKernel r t : ℂ)) k =
      (r : ℂ) ^ k.natAbs := by
  have hsum : ∀ t : AddCircle (2 * Real.pi),
      HasSum (fun i : ℤ ↦ fourier i t • (r : ℂ) ^ i.natAbs) (circlePoissonKernel r t : ℂ) :=
    fun t ↦ (hasSum_circlePoissonKernel hr0 hr1 t).congr_fun fun i ↦ by
      rw [fourier_apply, smul_eq_mul, mul_comm]
  have hnorm : Summable fun i : ℤ ↦ ‖(r : ℂ) ^ i.natAbs‖ := by
    rw [show (fun i : ℤ ↦ ‖(r : ℂ) ^ i.natAbs‖) = fun i : ℤ ↦ r ^ i.natAbs from funext fun i ↦
      by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0],
      summable_int_iff_summable_nat_and_neg]
    exact ⟨summable_geometric_of_lt_one hr0 hr1,
      (summable_geometric_of_lt_one hr0 hr1).congr fun n ↦ by simp [Int.natAbs_neg]⟩
  exact congrFun (fourierCoeff_eq_of_hasSum_of_summable_norm hsum hnorm) k

/-- Normalization of `Complex.circlePoissonKernel` with respect to normalized circle measure. -/
theorem integral_circlePoissonKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (2 * Real.pi)⁻¹ * ∫ t : AddCircle (2 * Real.pi), circlePoissonKernel r t = 1 := by
  have hw : (r : ℂ) ∈ Metric.ball (0 : ℂ) |(1 : ℝ)| := by
    simpa [abs_one, Complex.norm_real, Real.norm_of_nonneg hr0] using hr1
  have hhaar := AddCircle.integral_haarAddCircle_comp_toCircle (T := 2 * Real.pi)
    (poissonKernel 0 (r : ℂ)) 0 1
  rw [AddCircle.integral_haarAddCircle] at hhaar
  simp only [Complex.ofReal_one, one_mul, add_zero, smul_eq_mul] at hhaar
  have hfun : (fun t : AddCircle (2 * Real.pi) ↦
      poissonKernel 0 (r : ℂ) (AddCircle.toCircle t : ℂ)) = circlePoissonKernel r := by
    ext t
    have h := circlePoissonKernel_eq_poissonKernel r 0 t
    simp only [zero_sub, circlePoissonKernel_neg, AddCircle.toCircle_zero, Circle.coe_one,
      mul_one] at h
    exact h.symm
  rw [hfun] at hhaar
  exact hhaar.trans (TauCeti.circleAverage_poissonKernel hw)

/-- Extended-valued `lintegral` mass of `Complex.circlePoissonKernel r` is `ENNReal.ofReal (2π)`.
-/
theorem lintegral_circlePoissonKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫⁻ t : AddCircle (2 * Real.pi), ENNReal.ofReal (circlePoissonKernel r t) =
      ENNReal.ofReal (2 * Real.pi) := by
  have h2pi : ∫ t : AddCircle (2 * Real.pi), circlePoissonKernel r t = 2 * Real.pi := by
    calc ∫ t, circlePoissonKernel r t
        = 2 * Real.pi * ((2 * Real.pi)⁻¹ * ∫ t, circlePoissonKernel r t) := by field_simp
      _ = 2 * Real.pi := by rw [integral_circlePoissonKernel hr0 hr1, mul_one]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_circlePoissonKernel hr0 hr1)
    (ae_of_all _ fun t ↦ circlePoissonKernel_nonneg hr0 hr1.le t)).symm.trans (congrArg _ h2pi)

/-- Far-field tail bound for `Complex.circlePoissonKernel`: for `1 / 2 ≤ r < 1`, `0 < δ`, and
`δ ≤ ‖t‖`, `circlePoissonKernel r t ≤ π^2 * (1 - r^2) / (2 * δ^2)`. -/
theorem circlePoissonKernel_tail_le {r δ : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r < 1)
    (hδ : 0 < δ) {t : AddCircle (2 * Real.pi)} (ht : δ ≤ ‖t‖) :
    circlePoissonKernel r t ≤ Real.pi ^ 2 * (1 - r ^ 2) / (2 * δ ^ 2) := by
  let z : ℂ := (AddCircle.toCircle t : ℂ)
  have hz : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply, Circle.norm_coe, one_pow] at h
    simpa [sq] using h
  have hid : ‖1 - (r : ℂ) * z‖ ^ 2 = (1 - r) ^ 2 + r * circleChordDist t 0 ^ 2 := by
    rw [circleChordDist_def, AddCircle.toCircle_zero, Circle.coe_one,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im,
      Complex.mul_im, add_zero, zero_sub]
    linear_combination (r ^ 2 - r) * hz
  have hchord : 2 / Real.pi * δ ≤ circleChordDist t 0 := by
    have h := two_div_pi_mul_norm_sub_le_circleChordDist t 0
    rw [sub_zero] at h
    exact le_trans (mul_le_mul_of_nonneg_left ht (by positivity)) h
  have hden_lb : 2 * δ ^ 2 / Real.pi ^ 2 ≤ ‖1 - (r : ℂ) * z‖ ^ 2 := by
    rw [hid]
    have h1 : (2 / Real.pi * δ) ^ 2 ≤ circleChordDist t 0 ^ 2 :=
      pow_le_pow_left₀ (by positivity) hchord 2
    have h2 : (1 / 2 : ℝ) * (2 / Real.pi * δ) ^ 2 ≤ r * circleChordDist t 0 ^ 2 := by
      nlinarith [sq_nonneg (circleChordDist t 0)]
    have h3 : (1 / 2 : ℝ) * (2 / Real.pi * δ) ^ 2 = 2 * δ ^ 2 / Real.pi ^ 2 := by ring
    linarith [sq_nonneg (1 - r)]
  rw [circlePoissonKernel_def]
  calc (1 - r ^ 2) / ‖1 - (r : ℂ) * z‖ ^ 2
      ≤ (1 - r ^ 2) / (2 * δ ^ 2 / Real.pi ^ 2) :=
        div_le_div_of_nonneg_left (by nlinarith) (by positivity) hden_lb
    _ = Real.pi ^ 2 * (1 - r ^ 2) / (2 * δ ^ 2) := by field_simp

/-- **Poisson kernel semigroup convolution identity**:
`(2π)⁻¹ * ∫ τ, P_{r₁}(t - τ) * P_{r₂}(τ) = P_{r₁ * r₂}(t)` for `r₁, r₂ ∈ [0, 1)`. -/
theorem circlePoissonKernel_conv_semigroup {r₁ r₂ : ℝ} (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ < 1)
    (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ < 1) (t : AddCircle (2 * Real.pi)) :
    (2 * Real.pi)⁻¹ *
        ∫ τ : AddCircle (2 * Real.pi), circlePoissonKernel r₁ (t - τ) * circlePoissonKernel r₂ τ =
      circlePoissonKernel (r₁ * r₂) t := by
  let F : ℤ → AddCircle (2 * Real.pi) → ℂ := fun k τ ↦
    ((r₁ : ℂ) ^ k.natAbs * (AddCircle.toCircle (k • t) : ℂ)) *
      ((AddCircle.toCircle ((-k) • τ) : ℂ) * (circlePoissonKernel r₂ τ : ℂ))
  have hF_sum : ∀ τ : AddCircle (2 * Real.pi), HasSum (fun k ↦ F k τ)
      ((circlePoissonKernel r₁ (t - τ) : ℂ) * (circlePoissonKernel r₂ τ : ℂ)) := fun τ ↦ by
    refine ((hasSum_circlePoissonKernel hr₁0 hr₁1 (t - τ)).mul_right _).congr_fun fun k ↦ ?_
    dsimp [F]
    rw [mul_assoc ((r₁ : ℂ) ^ k.natAbs), ← mul_assoc (AddCircle.toCircle (k • t) : ℂ),
      ← Circle.coe_mul, ← AddCircle.toCircle_add, neg_smul, ← sub_eq_add_neg, ← smul_sub,
      mul_assoc]
  have hF_int : ∀ k : ℤ, Integrable (F k) AddCircle.haarAddCircle := fun k ↦
    (continuous_const.mul ((map_continuous (fourier (-k))).mul (Complex.continuous_ofReal.comp
      (continuous_circlePoissonKernel hr₂0 hr₂1)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let M₂ : ℝ := (1 + r₂) / (1 - r₂)
  have hF_norm_sum : Summable fun k : ℤ ↦ ∫ τ, ‖F k τ‖ ∂AddCircle.haarAddCircle := by
    have hbd : ∀ k : ℤ, ∫ τ, ‖F k τ‖ ∂AddCircle.haarAddCircle ≤ r₁ ^ k.natAbs * M₂ := fun k ↦ by
      have hpt : ∀ τ, ‖F k τ‖ ≤ r₁ ^ k.natAbs * M₂ := fun τ ↦ by
        dsimp [F, M₂]
        simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₁0,
          Circle.norm_coe, mul_one, one_mul,
          Real.norm_of_nonneg (circlePoissonKernel_nonneg hr₂0 hr₂1.le τ)]
        exact mul_le_mul_of_nonneg_left (circlePoissonKernel_le hr₂0 hr₂1 τ) (pow_nonneg hr₁0 _)
      exact (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (integrable_const _) (ae_of_all _ hpt)).trans_eq (by simp)
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hbd ?_
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨(summable_geometric_of_lt_one hr₁0 hr₁1).mul_right M₂,
      ((summable_geometric_of_lt_one hr₁0 hr₁1).mul_right M₂).congr fun n ↦ by
        simp [Int.natAbs_neg]⟩
  have htsum_int :
      (∫ τ : AddCircle (2 * Real.pi),
          (circlePoissonKernel r₁ (t - τ) : ℂ) * (circlePoissonKernel r₂ τ : ℂ)
          ∂AddCircle.haarAddCircle) =
        ∑' k : ℤ, ∫ τ, F k τ ∂AddCircle.haarAddCircle := by
    rw [show (fun τ ↦ (circlePoissonKernel r₁ (t - τ) : ℂ) * (circlePoissonKernel r₂ τ : ℂ)) =
        fun τ ↦ ∑' k : ℤ, F k τ from funext fun τ ↦ (hF_sum τ).tsum_eq.symm]
    exact (integral_tsum_of_summable_integral_norm hF_int hF_norm_sum).symm
  have hterm : ∀ k : ℤ, ∫ τ, F k τ ∂AddCircle.haarAddCircle =
      ((r₁ * r₂ : ℝ) : ℂ) ^ k.natAbs * (AddCircle.toCircle (k • t) : ℂ) := fun k ↦ by
    have hfc : (∫ τ : AddCircle (2 * Real.pi),
        (AddCircle.toCircle ((-k) • τ) : ℂ) * (circlePoissonKernel r₂ τ : ℂ)
        ∂AddCircle.haarAddCircle) = (r₂ : ℂ) ^ k.natAbs := by
      simpa only [fourierCoeff, fourier_apply, smul_eq_mul] using
        fourierCoeff_circlePoissonKernel hr₂0 hr₂1 k
    dsimp [F]; rw [integral_const_mul, hfc, Complex.ofReal_mul, mul_pow]; ring
  have hint_prod : Integrable (fun τ : AddCircle (2 * Real.pi) ↦
      circlePoissonKernel r₁ (t - τ) * circlePoissonKernel r₂ τ) volume :=
    (((continuous_circlePoissonKernel hr₁0 hr₁1).comp (continuous_const.sub continuous_id)).mul
      (continuous_circlePoissonKernel hr₂0 hr₂1)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hC : (((2 * Real.pi)⁻¹ * ∫ τ : AddCircle (2 * Real.pi),
      circlePoissonKernel r₁ (t - τ) * circlePoissonKernel r₂ τ : ℝ) : ℂ) =
      (circlePoissonKernel (r₁ * r₂) t : ℂ) := by
    calc (((2 * Real.pi)⁻¹ * ∫ τ, circlePoissonKernel r₁ (t - τ) * circlePoissonKernel r₂ τ :
          ℝ) : ℂ)
        = (2 * Real.pi : ℝ)⁻¹ • (Complex.ofRealCLM (∫ τ,
            circlePoissonKernel r₁ (t - τ) * circlePoissonKernel r₂ τ)) := by
          simp [Complex.real_smul]
      _ = (2 * Real.pi : ℝ)⁻¹ •
            ∫ τ, ((circlePoissonKernel r₁ (t - τ) : ℂ) * (circlePoissonKernel r₂ τ : ℂ)) := by
          rw [← Complex.ofRealCLM.integral_comp_comm hint_prod]; simp
      _ = ∫ τ, ((circlePoissonKernel r₁ (t - τ) : ℂ) * (circlePoissonKernel r₂ τ : ℂ))
            ∂AddCircle.haarAddCircle := (AddCircle.integral_haarAddCircle).symm
      _ = ∑' k : ℤ, ((r₁ * r₂ : ℝ) : ℂ) ^ k.natAbs * (AddCircle.toCircle (k • t) : ℂ) := by
          rw [htsum_int]; exact tsum_congr hterm
      _ = (circlePoissonKernel (r₁ * r₂) t : ℂ) :=
          (hasSum_circlePoissonKernel (mul_nonneg hr₁0 hr₂0)
            ((mul_le_of_le_one_right hr₁0 hr₂1.le).trans_lt hr₁1) t).tsum_eq
  exact Complex.ofReal_inj.mp hC

end Kernel

/-! ### Poisson convolution `circlePoissonConv` and semigroup law -/

section Convolution

/-- Circle Poisson convolution `(P_r * f)(θ) = (2π)⁻¹ • ∫ t, P_r(t) • f(θ - t)`. -/
def circlePoissonConv (r : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : AddCircle (2 * Real.pi) → F) (θ : AddCircle (2 * Real.pi)) : F :=
  (2 * Real.pi)⁻¹ • ∫ t : AddCircle (2 * Real.pi), circlePoissonKernel r t • f (θ - t)

/-- Definitional formula for `Complex.circlePoissonConv`. -/
theorem circlePoissonConv_def (r : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : AddCircle (2 * Real.pi) → F) (θ : AddCircle (2 * Real.pi)) :
    circlePoissonConv r f θ =
      (2 * Real.pi)⁻¹ • ∫ t : AddCircle (2 * Real.pi), circlePoissonKernel r t • f (θ - t) := rfl

private lemma circlePoissonConv_eq_smul_convolution (r : ℝ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : AddCircle (2 * Real.pi) → F) (θ : AddCircle (2 * Real.pi)) :
    circlePoissonConv r f θ =
      (2 * Real.pi)⁻¹ •
        MeasureTheory.convolution (circlePoissonKernel r) f (ContinuousLinearMap.lsmul ℝ ℝ)
          volume θ := rfl

/-- Almost-everywhere equality of integrands preserves `Complex.circlePoissonConv` everywhere. -/
theorem circlePoissonConv_congr_ae (r : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : AddCircle (2 * Real.pi) → F} (h : f =ᵐ[volume] g) :
    circlePoissonConv r f = circlePoissonConv r g := by
  ext θ
  rw [circlePoissonConv_def, circlePoissonConv_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(Measure.measurePreserving_sub_left volume θ).quasiMeasurePreserving.ae_eq_comp h]
    with t ht
  exact congrArg (circlePoissonKernel r t • ·) ht

@[simp, grind =] theorem circlePoissonConv_zero_fun (r : ℝ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (θ : AddCircle (2 * Real.pi)) :
    circlePoissonConv r (0 : AddCircle (2 * Real.pi) → F) θ = 0 := by simp [circlePoissonConv_def]

/-- `Complex.circlePoissonConv` preserves constant functions for `0 ≤ r < 1`. -/
theorem circlePoissonConv_const {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (c : F)
    (θ : AddCircle (2 * Real.pi)) :
    circlePoissonConv r (fun _ ↦ c) θ = c := by
  rw [circlePoissonConv_def, integral_smul_const, smul_smul, integral_circlePoissonKernel hr0 hr1,
    one_smul]

private lemma integrable_circlePoissonKernel_smul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : AddCircle (2 * Real.pi) → F}
    (hf : Integrable f volume) (θ : AddCircle (2 * Real.pi)) :
    Integrable (fun t ↦ circlePoissonKernel r t • f (θ - t)) volume := by
  refine (hf.comp_sub_left θ).bdd_smul ((1 + r) / (1 - r))
    (continuous_circlePoissonKernel hr0 hr1).aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (circlePoissonKernel_nonneg hr0 hr1.le t)]
  exact circlePoissonKernel_le hr0 hr1 t

/-- Additivity of `Complex.circlePoissonConv` on integrable functions (`0 ≤ r < 1`). -/
theorem circlePoissonConv_add {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : AddCircle (2 * Real.pi) → F}
    (hf : Integrable f volume) (hg : Integrable g volume) (θ : AddCircle (2 * Real.pi)) :
    circlePoissonConv r (f + g) θ = circlePoissonConv r f θ + circlePoissonConv r g θ := by
  rw [circlePoissonConv_def, circlePoissonConv_def, circlePoissonConv_def, ← smul_add]
  congr 1; simp_rw [Pi.add_apply, smul_add]
  exact integral_add (integrable_circlePoissonKernel_smul hr0 hr1 hf θ)
    (integrable_circlePoissonKernel_smul hr0 hr1 hg θ)

/-- Subtraction compatibility of `Complex.circlePoissonConv` (`0 ≤ r < 1`). -/
theorem circlePoissonConv_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : AddCircle (2 * Real.pi) → F}
    (hf : Integrable f volume) (hg : Integrable g volume) (θ : AddCircle (2 * Real.pi)) :
    circlePoissonConv r (f - g) θ = circlePoissonConv r f θ - circlePoissonConv r g θ := by
  rw [circlePoissonConv_def, circlePoissonConv_def, circlePoissonConv_def, ← smul_sub]
  congr 1; simp_rw [Pi.sub_apply, smul_sub]
  exact integral_sub (integrable_circlePoissonKernel_smul hr0 hr1 hf θ)
    (integrable_circlePoissonKernel_smul hr0 hr1 hg θ)

/-- Scalar homogeneity of `Complex.circlePoissonConv`. -/
theorem circlePoissonConv_smul {𝕜 : Type*} [NormedField 𝕜] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (r : ℝ) (c : 𝕜) (f : AddCircle (2 * Real.pi) → F) (θ : AddCircle (2 * Real.pi)) :
    circlePoissonConv r (c • f) θ = c • circlePoissonConv r f θ := by
  rw [circlePoissonConv_def, circlePoissonConv_def, ← smul_comm (2 * Real.pi)⁻¹ c]
  congr 1; rw [← integral_smul]
  exact integral_congr_ae (ae_of_all _ fun t ↦ smul_comm (circlePoissonKernel r t) c (f (θ - t)))

/-- At radius `r = 0`, Poisson convolution equals the constant `Complex.circleMean`. -/
@[simp] theorem circlePoissonConv_zero_radius {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : AddCircle (2 * Real.pi) → F) (θ : AddCircle (2 * Real.pi)) :
    circlePoissonConv 0 f θ = circleMean f := by
  rw [circlePoissonConv_def, circleMean_def]
  simp only [circlePoissonKernel_zero, one_smul]
  rw [integral_sub_left_eq_self f volume θ]

/-- Symmetric difference-argument integral formula for `Complex.circlePoissonConv`. -/
theorem circlePoissonConv_eq_sub (r : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : AddCircle (2 * Real.pi) → F) (θ : AddCircle (2 * Real.pi)) :
    circlePoissonConv r f θ =
      (2 * Real.pi)⁻¹ •
        ∫ φ : AddCircle (2 * Real.pi), circlePoissonKernel r (θ - φ) • f φ := by
  rw [circlePoissonConv_def]
  congr 1
  rw [← integral_sub_left_eq_self (fun t ↦ circlePoissonKernel r t • f (θ - t)) volume θ]
  exact integral_congr_ae (ae_of_all _ fun φ ↦ by dsimp only; rw [sub_sub_cancel])

/-- Link between `Complex.circlePoissonConv` and `TauCeti.planarPoissonIntegral` for matching
boundary data on the unit circle. -/
theorem circlePoissonConv_eq_planarPoissonIntegral_of_eq (r : ℝ)
    {f : AddCircle (2 * Real.pi) → ℝ} {g : ℂ → ℝ}
    (hg : ∀ φ : AddCircle (2 * Real.pi), g (AddCircle.toCircle φ) = f φ)
    (θ : AddCircle (2 * Real.pi)) :
    circlePoissonConv r f θ =
      TauCeti.planarPoissonIntegral g 0 1 ((r : ℂ) * (AddCircle.toCircle θ : ℂ)) := by
  rw [circlePoissonConv_eq_sub, TauCeti.planarPoissonIntegral_def,
    ← AddCircle.integral_haarAddCircle_comp_toCircle (T := 2 * Real.pi)
      (poissonKernel 0 ((r : ℂ) * (AddCircle.toCircle θ : ℂ)) • g) 0 1,
    AddCircle.integral_haarAddCircle]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun φ ↦ ?_)
  simp only [Complex.ofReal_one, one_mul, add_zero, smul_eq_mul]
  rw [Pi.mul_apply, ← circlePoissonKernel_eq_poissonKernel r θ φ, hg φ]

/-- Link between `Complex.circlePoissonConv` and `TauCeti.planarPoissonIntegral` via
`Complex.arg`. -/
theorem circlePoissonConv_eq_planarPoissonIntegral (r : ℝ) (f : AddCircle (2 * Real.pi) → ℝ)
    (θ : AddCircle (2 * Real.pi)) :
    circlePoissonConv r f θ =
      TauCeti.planarPoissonIntegral (fun z : ℂ ↦ f (Complex.arg z : AddCircle (2 * Real.pi)))
        0 1 ((r : ℂ) * (AddCircle.toCircle θ : ℂ)) := by
  refine circlePoissonConv_eq_planarPoissonIntegral_of_eq r (fun φ ↦ ?_) θ
  congr 1
  exact AddCircle.injective_toCircle Real.two_pi_pos.ne'
    (Circle.coe_inj.mp (AddCircle.toCircle_arg_of_mem_sphere (by simp [Circle.norm_coe])))

/-- Translation commutation of `Complex.circlePoissonConv`. -/
theorem circlePoissonConv_translate (r : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : AddCircle (2 * Real.pi) → F) (θ τ : AddCircle (2 * Real.pi)) :
    circlePoissonConv r (fun σ ↦ f (σ + τ)) θ = circlePoissonConv r f (θ + τ) := by
  rw [circlePoissonConv_def, circlePoissonConv_def]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun t ↦ by dsimp only; rw [sub_add_eq_add_sub])

/-- Continuity of `Complex.circlePoissonConv r f` for `0 ≤ r < 1` and `Integrable f volume`. -/
theorem continuous_circlePoissonConv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : AddCircle (2 * Real.pi) → F}
    (hf : Integrable f volume) :
    Continuous (circlePoissonConv r f) := by
  rw [show circlePoissonConv r f = fun θ ↦ (2 * Real.pi)⁻¹ •
      MeasureTheory.convolution (circlePoissonKernel r) f (ContinuousLinearMap.lsmul ℝ ℝ)
        volume θ from funext (circlePoissonConv_eq_smul_convolution r f)]
  refine Continuous.const_smul ?_ _
  have hbd : BddAbove (Set.range fun t : AddCircle (2 * Real.pi) ↦ ‖circlePoissonKernel r t‖) := by
    refine ⟨(1 + r) / (1 - r), ?_⟩
    rintro _ ⟨t, rfl⟩; dsimp only
    rw [Real.norm_of_nonneg (circlePoissonKernel_nonneg hr0 hr1.le t)]
    exact circlePoissonKernel_le hr0 hr1 t
  exact hbd.continuous_convolution_left_of_integrable (ContinuousLinearMap.lsmul ℝ ℝ)
    (continuous_circlePoissonKernel hr0 hr1) hf

/-- **Poisson Fourier multiplier identity**:
`fourierCoeff (circlePoissonConv r u) k = (r : ℂ) ^ k.natAbs * fourierCoeff u k` (`0 ≤ r < 1`). -/
theorem fourierCoeff_circlePoissonConv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {u : AddCircle (2 * Real.pi) → ℂ} (hu : Integrable u volume) (k : ℤ) :
    fourierCoeff (circlePoissonConv r u) k = (r : ℂ) ^ k.natAbs * fourierCoeff u k := by
  have hjoint : Integrable (Function.uncurry fun θ t : AddCircle (2 * Real.pi) ↦
      fourier (-k) θ * ((circlePoissonKernel r t : ℂ) * u (θ - t))) (volume.prod volume) :=
    (((integrable_circlePoissonKernel hr0 hr1).convolution_integrand
      (ContinuousLinearMap.lsmul ℝ ℝ) hu).bdd_smul (1 : ℝ)
        ((map_continuous (fourier (-k))).comp continuous_fst).aestronglyMeasurable
        (ae_of_all _ fun p ↦ by simp [fourier_apply, Circle.norm_coe])).congr
      (ae_of_all _ fun p ↦ by simp [Function.uncurry, Complex.real_smul])
  have houter : (∫ θ : AddCircle (2 * Real.pi), fourier (-k) θ * ((2 * Real.pi)⁻¹ •
      ∫ t : AddCircle (2 * Real.pi), circlePoissonKernel r t • u (θ - t))) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ : AddCircle (2 * Real.pi), ∫ t : AddCircle (2 * Real.pi),
        fourier (-k) θ * ((circlePoissonKernel r t : ℂ) * u (θ - t)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only; rw [Complex.real_smul, Complex.ofReal_inv, mul_left_comm, ← integral_const_mul]
    simp [Complex.real_smul]
  have hinner : ∀ t : AddCircle (2 * Real.pi), (∫ θ : AddCircle (2 * Real.pi),
      fourier (-k) θ * ((circlePoissonKernel r t : ℂ) * u (θ - t))) =
      (fourier (-k) t * (circlePoissonKernel r t : ℂ)) *
        ∫ φ : AddCircle (2 * Real.pi), fourier (-k) φ * u φ := fun t ↦ by
    rw [← integral_add_right_eq_self _ t]
    have heq : (fun φ : AddCircle (2 * Real.pi) ↦
        fourier (-k) (φ + t) * ((circlePoissonKernel r t : ℂ) * u ((φ + t) - t))) =
        fun φ ↦ (fourier (-k) t * (circlePoissonKernel r t : ℂ)) * (fourier (-k) φ * u φ) := by
      ext φ; rw [add_sub_cancel_right, fourier_apply, zsmul_add, AddCircle.toCircle_add,
        Circle.coe_mul, ← fourier_apply, ← fourier_apply]; ring
    rw [heq, integral_const_mul]
  rw [fourierCoeff, AddCircle.integral_haarAddCircle, Complex.real_smul, Complex.ofReal_inv]
  simp_rw [smul_eq_mul, circlePoissonConv_def]
  rw [houter, integral_integral_swap hjoint]
  simp_rw [hinner, integral_mul_const]
  have h1 : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t, fourier (-k) t * (circlePoissonKernel r t : ℂ) =
      (r : ℂ) ^ k.natAbs := by
    simpa only [fourierCoeff, AddCircle.integral_haarAddCircle, Complex.real_smul,
      Complex.ofReal_inv, smul_eq_mul] using fourierCoeff_circlePoissonKernel hr0 hr1 k
  have h2 : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ φ, fourier (-k) φ * u φ = fourierCoeff u k := by
    simp [fourierCoeff, AddCircle.integral_haarAddCircle, Complex.real_smul]
  calc ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((∫ t, fourier (-k) t * (circlePoissonKernel r t : ℂ)) *
          ∫ φ, fourier (-k) φ * u φ))
      = (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t, fourier (-k) t * (circlePoissonKernel r t : ℂ)) *
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ φ, fourier (-k) φ * u φ) := by ring
    _ = (r : ℂ) ^ k.natAbs * fourierCoeff u k := by rw [h1, h2]

/-- **Semigroup property of Poisson convolution** (`Part (i)`): for `r₁, r₂ ∈ [0, 1)` and
`Integrable f volume`, `P_{r₁} * (P_{r₂} * f) = P_{r₁ * r₂} * f`. -/
theorem circlePoissonConv_comp {r₁ r₂ : ℝ} (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ < 1)
    (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ < 1) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : AddCircle (2 * Real.pi) → F} (hf : Integrable f volume)
    (θ : AddCircle (2 * Real.pi)) :
    circlePoissonConv r₁ (circlePoissonConv r₂ f) θ = circlePoissonConv (r₁ * r₂) f θ := by
  let M₁ : ℝ := (1 + r₁) / (1 - r₁)
  let M₂ : ℝ := (1 + r₂) / (1 - r₂)
  have hM₁ : 0 ≤ M₁ := by dsimp [M₁]; positivity
  have hjoint : Integrable (Function.uncurry fun τ φ : AddCircle (2 * Real.pi) ↦
      (circlePoissonKernel r₁ τ * circlePoissonKernel r₂ ((θ - φ) - τ)) • f φ)
      (volume.prod volume) := by
    have hker_cont : Continuous (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
        circlePoissonKernel r₁ p.1 * circlePoissonKernel r₂ ((θ - p.2) - p.1)) :=
      ((continuous_circlePoissonKernel hr₁0 hr₁1).comp continuous_fst).mul
        ((continuous_circlePoissonKernel hr₂0 hr₂1).comp
          ((continuous_const.sub continuous_snd).sub continuous_fst))
    refine ((hf.norm.const_mul (M₁ * M₂)).comp_snd (μ := volume)).mono'
      (hker_cont.aestronglyMeasurable.smul hf.aestronglyMeasurable.comp_snd)
      (ae_of_all _ fun p ↦ ?_)
    dsimp [Function.uncurry]
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg
      (circlePoissonKernel_nonneg hr₁0 hr₁1.le _) (circlePoissonKernel_nonneg hr₂0 hr₂1.le _))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (circlePoissonKernel_le hr₁0 hr₁1 _)
      (circlePoissonKernel_le hr₂0 hr₂1 _) (circlePoissonKernel_nonneg hr₂0 hr₂1.le _) hM₁)
      (norm_nonneg _)
  have hint_inner : ∀ τ : AddCircle (2 * Real.pi),
      circlePoissonKernel r₁ τ • circlePoissonConv r₂ f (θ - τ) =
        (2 * Real.pi)⁻¹ • ∫ φ : AddCircle (2 * Real.pi),
          (circlePoissonKernel r₁ τ * circlePoissonKernel r₂ ((θ - φ) - τ)) • f φ := fun τ ↦ by
    rw [circlePoissonConv_eq_sub, smul_comm, ← integral_smul]
    congr 1; exact integral_congr_ae (ae_of_all _ fun φ ↦ by
      dsimp only; rw [smul_smul, sub_right_comm])
  rw [circlePoissonConv_def]; simp_rw [hint_inner]
  rw [integral_smul, smul_smul, mul_comm (2 * Real.pi)⁻¹ (2 * Real.pi)⁻¹,
    integral_integral_swap hjoint]
  have houter : (∫ φ : AddCircle (2 * Real.pi), ∫ τ : AddCircle (2 * Real.pi),
      (circlePoissonKernel r₁ τ * circlePoissonKernel r₂ ((θ - φ) - τ)) • f φ) =
      (2 * Real.pi) • ∫ φ : AddCircle (2 * Real.pi),
        circlePoissonKernel (r₁ * r₂) (θ - φ) • f φ := by
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun φ ↦ ?_)
    dsimp only; rw [integral_smul_const, smul_smul]
    refine congrArg (fun c : ℝ ↦ c • f φ) ?_
    have hcomm : (fun τ : AddCircle (2 * Real.pi) ↦
        circlePoissonKernel r₁ τ * circlePoissonKernel r₂ ((θ - φ) - τ)) =
        fun τ ↦ circlePoissonKernel r₂ ((θ - φ) - τ) * circlePoissonKernel r₁ τ :=
      funext fun τ ↦ mul_comm _ _
    have hs := circlePoissonKernel_conv_semigroup hr₂0 hr₂1 hr₁0 hr₁1 (θ - φ)
    rw [mul_comm r₂ r₁] at hs
    calc ∫ τ, circlePoissonKernel r₁ τ * circlePoissonKernel r₂ ((θ - φ) - τ)
        = (2 * Real.pi) * ((2 * Real.pi)⁻¹ *
            ∫ τ, circlePoissonKernel r₂ ((θ - φ) - τ) * circlePoissonKernel r₁ τ) := by
          rw [hcomm]; field_simp
      _ = 2 * Real.pi * circlePoissonKernel (r₁ * r₂) (θ - φ) := by rw [hs]
  rw [houter, smul_smul, mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', mul_one,
    ← circlePoissonConv_eq_sub]

end Convolution

/-! ### Part (ii): $L^p$ and $W^{s,p}$ contraction (`1 ≤ p < ∞`) -/

section Contraction

private lemma enorm_integral_circlePoissonKernel_smul_rpow_le {r p : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hp : 1 ≤ p) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {v : AddCircle (2 * Real.pi) → F} (hv : Measurable fun t ↦ ‖v t‖ₑ) :
    ‖(2 * Real.pi)⁻¹ • ∫ t : AddCircle (2 * Real.pi), circlePoissonKernel r t • v t‖ₑ ^ p ≤
      (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        ∫⁻ t : AddCircle (2 * Real.pi), ENNReal.ofReal (circlePoissonKernel r t) * ‖v t‖ₑ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h2pi0 : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  let K : AddCircle (2 * Real.pi) → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (circlePoissonKernel r t)
  have hK_meas : Measurable K :=
    ENNReal.measurable_ofReal.comp (continuous_circlePoissonKernel hr0 hr1).measurable
  let μ' : Measure (AddCircle (2 * Real.pi)) :=
    (volume : Measure (AddCircle (2 * Real.pi))).withDensity K
  have hμ'_univ : μ' Set.univ = ENNReal.ofReal (2 * Real.pi) := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact lintegral_circlePoissonKernel hr0 hr1
  have hen : ‖(2 * Real.pi)⁻¹ • ∫ t, circlePoissonKernel r t • v t‖ₑ ≤
      (ENNReal.ofReal (2 * Real.pi))⁻¹ * ∫⁻ t, K t * ‖v t‖ₑ := by
    rw [eNorm_smul, ← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.mpr h2pi0.le),
      ENNReal.ofReal_inv_of_pos h2pi0]
    refine mul_le_mul_of_nonneg_left ((eNorm_integral_le_lintegral_eNorm _).trans_eq ?_) zero_le
    exact lintegral_congr fun t ↦ by
      rw [eNorm_smul, ← ofReal_norm, Real.norm_of_nonneg (circlePoissonKernel_nonneg hr0 hr1.le t)]
  have hjensen : (∫⁻ t, K t * ‖v t‖ₑ) ^ p ≤
      ENNReal.ofReal (2 * Real.pi) ^ (p - 1) * ∫⁻ t, K t * ‖v t‖ₑ ^ p := by
    rw [show (fun t ↦ K t * ‖v t‖ₑ) = K * (fun t ↦ ‖v t‖ₑ) from rfl,
      show (fun t ↦ K t * ‖v t‖ₑ ^ p) = K * (fun t ↦ ‖v t‖ₑ ^ p) from rfl,
      ← lintegral_withDensity_eq_lintegral_mul _ hK_meas hv,
      ← lintegral_withDensity_eq_lintegral_mul _ hK_meas (hv.pow_const p)]
    exact (TauCeti.rpow_lintegral_le_measure_univ_rpow_mul (μ := μ') (u := fun t ↦ ‖v t‖ₑ)
      hp).trans_eq (by rw [hμ'_univ])
  calc ‖(2 * Real.pi)⁻¹ • ∫ t, circlePoissonKernel r t • v t‖ₑ ^ p
      ≤ ((ENNReal.ofReal (2 * Real.pi))⁻¹ * ∫⁻ t, K t * ‖v t‖ₑ) ^ p :=
        ENNReal.rpow_le_rpow hen hp0.le
    _ = (ENNReal.ofReal (2 * Real.pi))⁻¹ ^ p * (∫⁻ t, K t * ‖v t‖ₑ) ^ p :=
        ENNReal.mul_rpow_of_nonneg _ _ hp0.le
    _ ≤ (ENNReal.ofReal (2 * Real.pi))⁻¹ ^ p *
          (ENNReal.ofReal (2 * Real.pi) ^ (p - 1) * ∫⁻ t, K t * ‖v t‖ₑ ^ p) :=
        mul_le_mul_of_nonneg_left hjensen zero_le
    _ = (ENNReal.ofReal (2 * Real.pi))⁻¹ * ∫⁻ t, K t * ‖v t‖ₑ ^ p := by
        rw [← mul_assoc, ← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr h2pi0).ne' ENNReal.ofReal_ne_top,
          show (-1 : ℝ) * p + (p - 1) = -1 by ring, ENNReal.rpow_neg_one]

private lemma eLpNorm_rpow_eq_lintegral {p : ℝ} (hp : 0 < p) {F : Type*} [NormedAddCommGroup F]
    {u : AddCircle (2 * Real.pi) → F} (hu : AEStronglyMeasurable u volume) :
    eLpNorm u (ENNReal.ofReal p) volume ^ p =
      ∫⁻ θ : AddCircle (2 * Real.pi), ‖u θ‖ₑ ^ p := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hu, ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-- **$L^p$ contraction** for `Complex.circlePoissonConv` (`1 ≤ p < ∞`, `0 ≤ r < 1`). -/
theorem eLpNorm_circlePoissonConv_le {p r : ℝ} (hp : 1 ≤ p) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : AddCircle (2 * Real.pi) → F}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm (circlePoissonConv r f) (ENNReal.ofReal p) volume ≤
      eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq1 : 1 ≤ ENNReal.ofReal p := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hf_eq : f =ᵐ[volume] hf.aestronglyMeasurable.mk f := hf.aestronglyMeasurable.ae_eq_mk
  have hu'_lp : MemLp (hf.aestronglyMeasurable.mk f) (ENNReal.ofReal p) volume := hf.ae_eq hf_eq
  rw [circlePoissonConv_congr_ae r hf_eq, eLpNorm_congr_ae hf_eq]
  generalize hu' : hf.aestronglyMeasurable.mk f = u' at hu'_lp
  have hu'_m : StronglyMeasurable u' := hu' ▸ hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hconv_meas : AEStronglyMeasurable (circlePoissonConv r u') volume :=
    (continuous_circlePoissonConv hr0 hr1 (hu'_lp.integrable hq1)).aestronglyMeasurable
  have hK_meas : Measurable (fun t : AddCircle (2 * Real.pi) ↦
      ENNReal.ofReal (circlePoissonKernel r t)) :=
    ENNReal.measurable_ofReal.comp (continuous_circlePoissonKernel hr0 hr1).measurable
  have hpt : ∀ θ : AddCircle (2 * Real.pi), ‖circlePoissonConv r u' θ‖ₑ ^ p ≤
      (ENNReal.ofReal (2 * Real.pi))⁻¹ * ∫⁻ t : AddCircle (2 * Real.pi),
        ENNReal.ofReal (circlePoissonKernel r t) * ‖u' (θ - t)‖ₑ ^ p := fun θ ↦ by
    rw [circlePoissonConv_def]
    exact enorm_integral_circlePoissonKernel_smul_rpow_le hr0 hr1 hp
      (hu'_m.comp_measurable (measurable_const.sub measurable_id)).eNorm
  have hjoint : Measurable fun z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
      ENNReal.ofReal (circlePoissonKernel r z.2) * ‖u' (z.1 - z.2)‖ₑ ^ p :=
    (hK_meas.comp measurable_snd).mul
      (((hu'_m.comp_measurable (measurable_fst.sub measurable_snd)).eNorm).pow_const p)
  have hint_bd : ∫⁻ θ : AddCircle (2 * Real.pi), ‖circlePoissonConv r u' θ‖ₑ ^ p ≤
      ∫⁻ θ : AddCircle (2 * Real.pi), ‖u' θ‖ₑ ^ p :=
    calc ∫⁻ θ, ‖circlePoissonConv r u' θ‖ₑ ^ p
        ≤ ∫⁻ θ, (ENNReal.ofReal (2 * Real.pi))⁻¹ *
            ∫⁻ t, ENNReal.ofReal (circlePoissonKernel r t) * ‖u' (θ - t)‖ₑ ^ p := lintegral_mono hpt
      _ = (ENNReal.ofReal (2 * Real.pi))⁻¹ *
            ∫⁻ θ, ∫⁻ t, ENNReal.ofReal (circlePoissonKernel r t) * ‖u' (θ - t)‖ₑ ^ p :=
          lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr
            Real.two_pi_pos).ne')
      _ = (ENNReal.ofReal (2 * Real.pi))⁻¹ *
            ∫⁻ t, ∫⁻ θ, ENNReal.ofReal (circlePoissonKernel r t) * ‖u' (θ - t)‖ₑ ^ p := by
          rw [lintegral_lintegral_swap hjoint.aemeasurable]
      _ = (ENNReal.ofReal (2 * Real.pi))⁻¹ *
            ∫⁻ t, ENNReal.ofReal (circlePoissonKernel r t) * ∫⁻ θ, ‖u' θ‖ₑ ^ p := by
          congr 1; refine lintegral_congr fun t ↦ ?_
          exact (lintegral_const_mul _ (((hu'_m.comp_measurable
            (measurable_id.sub measurable_const)).eNorm).pow_const p)).trans
            (congrArg _ (lintegral_sub_right_eq_self (fun θ ↦ ‖u' θ‖ₑ ^ p) t))
      _ = ((ENNReal.ofReal (2 * Real.pi))⁻¹ * ∫⁻ t, ENNReal.ofReal (circlePoissonKernel r t)) *
            ∫⁻ θ, ‖u' θ‖ₑ ^ p := by rw [lintegral_mul_const _ hK_meas, mul_assoc]
      _ = ∫⁻ θ, ‖u' θ‖ₑ ^ p := by
          rw [lintegral_circlePoissonKernel hr0 hr1, ENNReal.inv_mul_cancel
            (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top, one_mul]
  rw [← ENNReal.rpow_le_rpow_iff hp0, eLpNorm_rpow_eq_lintegral hp0 hconv_meas,
    eLpNorm_rpow_eq_lintegral hp0 hu'_m.aestronglyMeasurable]
  exact hint_bd

/-- Membership in `MemLp (ENNReal.ofReal p)` is preserved by `Complex.circlePoissonConv`. -/
theorem memLp_circlePoissonConv {p r : ℝ} (hp : 1 ≤ p) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : AddCircle (2 * Real.pi) → F}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    MemLp (circlePoissonConv r f) (ENNReal.ofReal p) volume :=
  (eLpNorm_circlePoissonConv_le hp hr0 hr1 hf).trans_lt hf.eLpNorm_lt_top

open scoped CircleFracSobolev in
/-- Bundled `ℝ`-linear Poisson convolution operator on `Lp F (ENNReal.ofReal p) volume`
(`1 ≤ p < ∞`, `0 ≤ r < 1`). -/
def poissonConvLpCLM (p : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fact (1 ≤ p)] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Lp F (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi))) →L[ℝ]
      Lp F (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi))) :=
  let hp1 : 1 ≤ p := Fact.out
  let hq1 : 1 ≤ ENNReal.ofReal p := Fact.out
  let L : Lp F (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi))) →ₗ[ℝ]
      Lp F (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi))) :=
    { toFun := fun f ↦ (memLp_circlePoissonConv hp1 hr0 hr1 (Lp.memLp f)).toLp
        (circlePoissonConv r f)
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(memLp_circlePoissonConv hp1 hr0 hr1 (Lp.memLp (f + g))).coeFn_toLp,
          Lp.coeFn_add ((memLp_circlePoissonConv hp1 hr0 hr1 (Lp.memLp f)).toLp
            (circlePoissonConv r f)) ((memLp_circlePoissonConv hp1 hr0 hr1 (Lp.memLp g)).toLp
            (circlePoissonConv r g)),
          (memLp_circlePoissonConv hp1 hr0 hr1 (Lp.memLp f)).coeFn_toLp,
          (memLp_circlePoissonConv hp1 hr0 hr1 (Lp.memLp g)).coeFn_toLp] with θ hfg hadd hf hg
        rw [hfg, hadd, Pi.add_apply, hf, hg,
          congrFun (circlePoissonConv_congr_ae r (Lp.coeFn_add f g)) θ,
          circlePoissonConv_add hr0 hr1 ((Lp.memLp f).integrable hq1)
            ((Lp.memLp g).integrable hq1) θ]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [(memLp_circlePoissonConv hp1 hr0 hr1 (Lp.memLp (c • f))).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_circlePoissonConv hp1 hr0 hr1 (Lp.memLp f)).toLp
            (circlePoissonConv r f)),
          (memLp_circlePoissonConv hp1 hr0 hr1 (Lp.memLp f)).coeFn_toLp] with θ hcf hsm hf
        rw [RingHom.id_apply, hcf, hsm, Pi.smul_apply, hf,
          congrFun (circlePoissonConv_congr_ae r (Lp.coeFn_smul c f)) θ,
          circlePoissonConv_smul r c f θ] }
  L.mkContinuous 1 fun f ↦ by
    have hreal := ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
      (eLpNorm_circlePoissonConv_le hp1 hr0 hr1 (Lp.memLp f))
    change ‖(memLp_circlePoissonConv hp1 hr0 hr1 (Lp.memLp f)).toLp
        (circlePoissonConv r f)‖ ≤ 1 * ‖f‖
    rw [one_mul, Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (memLp_circlePoissonConv hp1 hr0 hr1 (Lp.memLp f)).coeFn_toLp]
    exact hreal

open scoped CircleFracSobolev in
/-- Definitional formula for `Complex.poissonConvLpCLM`. -/
theorem poissonConvLpCLM_def {p : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fact (1 ≤ p)] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : Lp F (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi)))) :
    poissonConvLpCLM p F r hr0 hr1 f =
      (memLp_circlePoissonConv Fact.out hr0 hr1 (Lp.memLp f)).toLp (circlePoissonConv r f) := rfl

open scoped CircleFracSobolev in
/-- Almost-everywhere representative of `Complex.poissonConvLpCLM`. -/
theorem coeFn_poissonConvLpCLM {p : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fact (1 ≤ p)] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : Lp F (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi)))) :
    (poissonConvLpCLM p F r hr0 hr1 f : AddCircle (2 * Real.pi) → F) =ᵐ[volume]
      circlePoissonConv r f := by
  rw [poissonConvLpCLM_def]
  exact (memLp_circlePoissonConv Fact.out hr0 hr1 (Lp.memLp f)).coeFn_toLp

open scoped CircleFracSobolev in
/-- Contraction bound `‖poissonConvLpCLM p F r hr0 hr1 f‖ ≤ ‖f‖`. -/
theorem norm_poissonConvLpCLM_apply_le {p : ℝ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Fact (1 ≤ p)] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : Lp F (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi)))) :
    ‖poissonConvLpCLM p F r hr0 hr1 f‖ ≤ ‖f‖ := by
  have hreal := ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
    (eLpNorm_circlePoissonConv_le Fact.out hr0 hr1 (Lp.memLp f))
  rwa [← eLpNorm_congr_ae (coeFn_poissonConvLpCLM hr0 hr1 f), ← Lp.norm_def, ← Lp.norm_def]
    at hreal

open scoped CircleFracSobolev in
/-- Operator norm bound `‖poissonConvLpCLM p F r hr0 hr1‖ ≤ 1`. -/
theorem norm_poissonConvLpCLM_le_one {p : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fact (1 ≤ p)] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖poissonConvLpCLM p F r hr0 hr1‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul] using norm_poissonConvLpCLM_apply_le hr0 hr1 f

open scoped CircleFracSobolev in
/-- Semigroup composition on `Lp`. -/
theorem poissonConvLpCLM_comp {p : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [Fact (1 ≤ p)] {r₁ r₂ : ℝ} (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ < 1)
    (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ < 1)
    (f : Lp F (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi)))) :
    poissonConvLpCLM p F r₁ hr₁0 hr₁1 (poissonConvLpCLM p F r₂ hr₂0 hr₂1 f) =
      poissonConvLpCLM p F (r₁ * r₂) (mul_nonneg hr₁0 hr₂0)
        ((mul_le_of_le_one_right hr₁0 hr₂1.le).trans_lt hr₁1) f := by
  have hq1 : 1 ≤ ENNReal.ofReal p := Fact.out
  refine Lp.ext ?_
  filter_upwards [coeFn_poissonConvLpCLM hr₁0 hr₁1 (poissonConvLpCLM p F r₂ hr₂0 hr₂1 f),
    coeFn_poissonConvLpCLM (mul_nonneg hr₁0 hr₂0)
      ((mul_le_of_le_one_right hr₁0 hr₂1.le).trans_lt hr₁1) f] with θ h1 h2
  rw [h1, h2, congrFun (circlePoissonConv_congr_ae r₁ (coeFn_poissonConvLpCLM hr₂0 hr₂1 f)) θ,
    circlePoissonConv_comp hr₁0 hr₁1 hr₂0 hr₂1 ((Lp.memLp f).integrable hq1) θ]

open scoped CircleFracSobolev in
/-- At `r = 0`, `Complex.poissonConvLpCLM` returns the constant `circleMean` element of `Lp`. -/
@[simp] theorem poissonConvLpCLM_zero {p : ℝ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Fact (1 ≤ p)] (hr0 : 0 ≤ (0 : ℝ)) (hr1 : (0 : ℝ) < 1)
    (f : Lp F (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi)))) :
    poissonConvLpCLM p F 0 hr0 hr1 f =
      Lp.const (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi)))
        (circleMean f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_poissonConvLpCLM hr0 hr1 f,
    Lp.coeFn_const (p := ENNReal.ofReal p) (μ := (volume : Measure (AddCircle (2 * Real.pi))))
      (circleMean f)] with θ h1 h2
  rw [h1, h2, Function.const_apply, circlePoissonConv_zero_radius]

/-- **Gagliardo energy contraction** for `Complex.circlePoissonConv` (`1 ≤ p < ∞`, `0 ≤ r < 1`).
-/
theorem gagliardoCircleESeminorm_circlePoissonConv_le {s p r : ℝ} (hp : 1 ≤ p)
    (hr0 : 0 ≤ r) (hr1 : r < 1) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : AddCircle (2 * Real.pi) → F} (hf : MemLp f (ENNReal.ofReal p) volume) :
    gagliardoCircleESeminorm s p (circlePoissonConv r f) ≤ gagliardoCircleESeminorm s p f := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq1 : 1 ≤ ENNReal.ofReal p := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hf_int : Integrable f volume := hf.integrable hq1
  rw [gagliardoCircleESeminorm_eq_lintegral_diff s p
      (continuous_circlePoissonConv hr0 hr1 hf_int).aestronglyMeasurable,
    gagliardoCircleESeminorm_eq_lintegral_diff s p hf.aestronglyMeasurable]
  refine lintegral_mono fun t ↦ ENNReal.div_le_div_right ?_ _
  let Δt : AddCircle (2 * Real.pi) → F := fun θ ↦ f (θ + t) - f θ
  have hΔt_lp : MemLp Δt (ENNReal.ofReal p) volume :=
    (hf.comp_measurePreserving (measurePreserving_add_right volume t)).sub hf
  have hconv_eq : ∀ θ, circlePoissonConv r f (θ + t) - circlePoissonConv r f θ =
      circlePoissonConv r Δt θ := fun θ ↦ by
    dsimp [Δt]
    rw [← circlePoissonConv_translate, ← circlePoissonConv_sub hr0 hr1 (hf_int.comp_add_right t)
      hf_int θ]
    rfl
  have hconv_m : AEStronglyMeasurable (circlePoissonConv r Δt) volume :=
    (continuous_circlePoissonConv hr0 hr1 (hΔt_lp.integrable hq1)).aestronglyMeasurable
  calc ∫⁻ θ, ‖circlePoissonConv r f (θ + t) - circlePoissonConv r f θ‖ₑ ^ p
      = ∫⁻ θ, ‖circlePoissonConv r Δt θ‖ₑ ^ p := lintegral_congr fun θ ↦ by rw [hconv_eq θ]
    _ = eLpNorm (circlePoissonConv r Δt) (ENNReal.ofReal p) volume ^ p :=
        (eLpNorm_rpow_eq_lintegral hp0 hconv_m).symm
    _ ≤ eLpNorm Δt (ENNReal.ofReal p) volume ^ p :=
        ENNReal.rpow_le_rpow (eLpNorm_circlePoissonConv_le hp hr0 hr1 hΔt_lp) hp0.le
    _ = ∫⁻ θ, ‖f (θ + t) - f θ‖ₑ ^ p :=
        eLpNorm_rpow_eq_lintegral hp0 hΔt_lp.aestronglyMeasurable

/-- Real Gagliardo seminorm contraction for `Complex.circlePoissonConv` (`1 ≤ p < ∞`,
`0 ≤ r < 1`). -/
theorem gagliardoCircleSeminorm_circlePoissonConv_le {s p r : ℝ} (hp : 1 ≤ p)
    (hr0 : 0 ≤ r) (hr1 : r < 1) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : AddCircle (2 * Real.pi) → F} (hf : MemLp f (ENNReal.ofReal p) volume)
    (hf_fin : gagliardoCircleESeminorm s p f ≠ ⊤) :
    gagliardoCircleSeminorm s p (circlePoissonConv r f) ≤ gagliardoCircleSeminorm s p f := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [gagliardoCircleSeminorm_def, gagliardoCircleSeminorm_def]
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg
    (ENNReal.toReal_mono hf_fin (gagliardoCircleESeminorm_circlePoissonConv_le hp hr0 hr1 hf))
    (one_div_pos.mpr hp0).le

namespace CircleFracSobolev

/-- Continuous `ℝ`-linear Poisson semigroup operator `P_r * ·` on `CircleFracSobolev s p F`
(`1 ≤ p < ∞`, `0 ≤ r < 1`). -/
def poissonConvCLM (s p : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fact (1 ≤ p)] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    CircleFracSobolev s p F →L[ℝ] CircleFracSobolev s p F :=
  let hp1 : 1 ≤ p := Fact.out
  let L : CircleFracSobolev s p F →ₗ[ℝ] CircleFracSobolev s p F :=
    { toFun := fun f ↦ ⟨poissonConvLpCLM p F r hr0 hr1 f.toLp, by
        rw [gagliardoCircleESeminorm_congr_ae s p (coeFn_poissonConvLpCLM hr0 hr1 f.toLp)]
        exact ne_top_of_le_ne_top f.finite_energy
          (gagliardoCircleESeminorm_circlePoissonConv_le hp1 hr0 hr1 (Lp.memLp f.toLp))⟩
      map_add' := fun f g ↦ toLp_injective
        ((poissonConvLpCLM p F r hr0 hr1).map_add f.toLp g.toLp)
      map_smul' := fun c f ↦ toLp_injective
        ((poissonConvLpCLM p F r hr0 hr1).map_smul c f.toLp) }
  L.mkContinuous 1 fun f ↦ by
    have h1 := norm_poissonConvLpCLM_apply_le hr0 hr1 f.toLp
    have h2 : gagliardoCircleSeminorm s p (poissonConvLpCLM p F r hr0 hr1 f.toLp) ≤
        f.seminorm := by
      rw [gagliardoCircleSeminorm_congr_ae s p (coeFn_poissonConvLpCLM hr0 hr1 f.toLp),
        seminorm_def]
      exact gagliardoCircleSeminorm_circlePoissonConv_le hp1 hr0 hr1 (Lp.memLp f.toLp)
        f.finite_energy
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [norm_def, norm_def, one_mul, seminorm_def]; exact add_le_add h1 h2

/-- Definitional formula for `Complex.CircleFracSobolev.poissonConvCLM`. -/
theorem poissonConvCLM_def {s p : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fact (1 ≤ p)] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : CircleFracSobolev s p F) :
    (poissonConvCLM s p F r hr0 hr1 f).toLp = poissonConvLpCLM p F r hr0 hr1 f.toLp := rfl

@[simp, grind =] theorem toLp_poissonConvCLM {s p : ℝ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Fact (1 ≤ p)] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : CircleFracSobolev s p F) :
    (poissonConvCLM s p F r hr0 hr1 f).toLp = poissonConvLpCLM p F r hr0 hr1 f.toLp := rfl

/-- Almost-everywhere representative of `Complex.CircleFracSobolev.poissonConvCLM`. -/
theorem coeFn_poissonConvCLM {s p : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fact (1 ≤ p)] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : CircleFracSobolev s p F) :
    ((poissonConvCLM s p F r hr0 hr1 f).toLp : AddCircle (2 * Real.pi) → F) =ᵐ[volume]
      circlePoissonConv r f.toLp := by
  rw [toLp_poissonConvCLM]; exact coeFn_poissonConvLpCLM hr0 hr1 f.toLp

/-- Gagliardo seminorm contraction on `CircleFracSobolev s p F`. -/
theorem seminorm_poissonConvCLM_le {s p : ℝ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Fact (1 ≤ p)] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : CircleFracSobolev s p F) :
    (poissonConvCLM s p F r hr0 hr1 f).seminorm ≤ f.seminorm := by
  rw [seminorm_def, gagliardoCircleSeminorm_congr_ae s p (coeFn_poissonConvCLM hr0 hr1 f),
    seminorm_def]
  exact gagliardoCircleSeminorm_circlePoissonConv_le Fact.out hr0 hr1 (Lp.memLp f.toLp)
    f.finite_energy

/-- Full Sobolev norm contraction `‖poissonConvCLM s p F r hr0 hr1 f‖ ≤ ‖f‖`. -/
theorem norm_poissonConvCLM_apply_le {s p : ℝ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Fact (1 ≤ p)] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : CircleFracSobolev s p F) :
    ‖poissonConvCLM s p F r hr0 hr1 f‖ ≤ ‖f‖ := by
  have h1 : ‖(poissonConvCLM s p F r hr0 hr1 f).toLp‖ ≤ ‖f.toLp‖ := by
    rw [toLp_poissonConvCLM]; exact norm_poissonConvLpCLM_apply_le hr0 hr1 f.toLp
  rw [norm_def, norm_def]; exact add_le_add h1 (seminorm_poissonConvCLM_le hr0 hr1 f)

/-- Operator norm bound `‖poissonConvCLM s p F r hr0 hr1‖ ≤ 1`. -/
theorem norm_poissonConvCLM_le_one {s p : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fact (1 ≤ p)] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖poissonConvCLM s p F r hr0 hr1‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul] using norm_poissonConvCLM_apply_le hr0 hr1 f

/-- Semigroup composition on `CircleFracSobolev s p F`. -/
theorem poissonConvCLM_comp {s p : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [Fact (1 ≤ p)] {r₁ r₂ : ℝ} (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ < 1)
    (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ < 1) (f : CircleFracSobolev s p F) :
    poissonConvCLM s p F r₁ hr₁0 hr₁1 (poissonConvCLM s p F r₂ hr₂0 hr₂1 f) =
      poissonConvCLM s p F (r₁ * r₂) (mul_nonneg hr₁0 hr₂0)
        ((mul_le_of_le_one_right hr₁0 hr₂1.le).trans_lt hr₁1) f :=
  toLp_injective (by
    simp only [toLp_poissonConvCLM]
    exact poissonConvLpCLM_comp hr₁0 hr₁1 hr₂0 hr₂1 f.toLp)

/-- At `r = 0`, `poissonConvCLM` equals `const s p (circleMean f.toLp)`. -/
@[simp] theorem poissonConvCLM_zero {s p : ℝ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Fact (1 ≤ p)] (hr0 : 0 ≤ (0 : ℝ)) (hr1 : (0 : ℝ) < 1)
    (f : CircleFracSobolev s p F) :
    poissonConvCLM s p F 0 hr0 hr1 f = const s p (circleMean f.toLp) :=
  toLp_injective (by simp [toLp_poissonConvCLM, toLp_const])

/-- Continuous `ℂ`-linear Poisson semigroup operator on `CircleFracSobolev s p F` when
`[NormedSpace ℂ F]` (`1 ≤ p < ∞`, `0 ≤ r < 1`). -/
def poissonConvCLMComplex (s p : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [Fact (1 ≤ p)] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    CircleFracSobolev s p F →L[ℂ] CircleFracSobolev s p F :=
  let L : CircleFracSobolev s p F →ₗ[ℂ] CircleFracSobolev s p F :=
    { toFun := fun f ↦ poissonConvCLM s p F r hr0 hr1 f
      map_add' := fun f g ↦ (poissonConvCLM s p F r hr0 hr1).map_add f g
      map_smul' := fun c f ↦ toLp_injective <| by
        simp only [RingHom.id_apply, toLp_poissonConvCLM, toLp_smul]
        refine Lp.ext ?_
        filter_upwards [coeFn_poissonConvLpCLM hr0 hr1 (c • f.toLp),
          Lp.coeFn_smul c (poissonConvLpCLM p F r hr0 hr1 f.toLp),
          coeFn_poissonConvLpCLM hr0 hr1 f.toLp] with θ hcf hsm hf
        rw [hcf, hsm, Pi.smul_apply, hf,
          congrFun (circlePoissonConv_congr_ae r (Lp.coeFn_smul c f.toLp)) θ,
          circlePoissonConv_smul r c f.toLp θ] }
  L.mkContinuous 1 fun f ↦ by
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    simpa only [one_mul] using norm_poissonConvCLM_apply_le hr0 hr1 f

/-- Definitional formula for `Complex.CircleFracSobolev.poissonConvCLMComplex`. -/
theorem poissonConvCLMComplex_def {s p : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [Fact (1 ≤ p)] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : CircleFracSobolev s p F) :
    (poissonConvCLMComplex s p F r hr0 hr1 f).toLp = poissonConvLpCLM p F r hr0 hr1 f.toLp := rfl

@[simp, grind =] theorem toLp_poissonConvCLMComplex {s p : ℝ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [Fact (1 ≤ p)] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : CircleFracSobolev s p F) :
    (poissonConvCLMComplex s p F r hr0 hr1 f).toLp = poissonConvLpCLM p F r hr0 hr1 f.toLp := rfl

/-- Underlying equality of `poissonConvCLMComplex` and `poissonConvCLM`. -/
theorem poissonConvCLMComplex_eq {s p : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [Fact (1 ≤ p)] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : CircleFracSobolev s p F) :
    poissonConvCLMComplex s p F r hr0 hr1 f = poissonConvCLM s p F r hr0 hr1 f :=
  toLp_injective rfl

/-- Operator norm bound `‖poissonConvCLMComplex s p F r hr0 hr1‖ ≤ 1`. -/
theorem norm_poissonConvCLMComplex_le_one {s p : ℝ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [Fact (1 ≤ p)] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖poissonConvCLMComplex s p F r hr0 hr1‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [poissonConvCLMComplex_eq, one_mul]; exact norm_poissonConvCLM_apply_le hr0 hr1 f

/-- Gagliardo seminorm contraction for `poissonConvCLMComplex`. -/
theorem seminorm_poissonConvCLMComplex_le {s p : ℝ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [Fact (1 ≤ p)] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : CircleFracSobolev s p F) :
    (poissonConvCLMComplex s p F r hr0 hr1 f).seminorm ≤ f.seminorm := by
  rw [poissonConvCLMComplex_eq]; exact seminorm_poissonConvCLM_le hr0 hr1 f

/-- Semigroup composition for `poissonConvCLMComplex`. -/
theorem poissonConvCLMComplex_comp {s p : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] [Fact (1 ≤ p)] {r₁ r₂ : ℝ} (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ < 1)
    (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ < 1) (f : CircleFracSobolev s p F) :
    poissonConvCLMComplex s p F r₁ hr₁0 hr₁1 (poissonConvCLMComplex s p F r₂ hr₂0 hr₂1 f) =
      poissonConvCLMComplex s p F (r₁ * r₂) (mul_nonneg hr₁0 hr₂0)
        ((mul_le_of_le_one_right hr₁0 hr₂1.le).trans_lt hr₁1) f := by
  simp only [poissonConvCLMComplex_eq]; exact poissonConvCLM_comp hr₁0 hr₁1 hr₂0 hr₂1 f

/-- At `r = 0`, `poissonConvCLMComplex` equals `const s p (circleMean f.toLp)`. -/
@[simp] theorem poissonConvCLMComplex_zero {s p : ℝ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [Fact (1 ≤ p)] (hr0 : 0 ≤ (0 : ℝ)) (hr1 : (0 : ℝ) < 1)
    (f : CircleFracSobolev s p F) :
    poissonConvCLMComplex s p F 0 hr0 hr1 f = const s p (circleMean f.toLp) := by
  rw [poissonConvCLMComplex_eq, poissonConvCLM_zero]

end CircleFracSobolev

end Contraction

/-! ### Part (iii): Approximate-identity convergence and strong continuity -/

section Continuity

/-- Uniform convergence of `Complex.circlePoissonConv r h` to `h` as `r → 1⁻` for continuous
functions `h : C(AddCircle (2 * Real.pi), F)`. -/
theorem tendsto_uniform_circlePoissonConv_of_continuous {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (h : C(AddCircle (2 * Real.pi), F)) :
    ∀ ε > 0, ∃ r₀ ∈ Set.Ico (0 : ℝ) 1, ∀ (r : ℝ) (_ : 0 ≤ r) (_ : r < 1), r₀ ≤ r →
      ∀ θ : AddCircle (2 * Real.pi), ‖circlePoissonConv r h θ - h θ‖ < ε := by
  intro ε hε
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Set.mem_univ 0))
  obtain ⟨δ, hδ, hδ_unif⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous h.continuous)
      (ε / 2) (half_pos hε)
  let C : ℝ := Real.pi ^ 2 / (2 * δ ^ 2) * (2 * M)
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  let η : ℝ := min (1 / 2) (ε / (4 * (C + 1)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  refine ⟨1 - η, ⟨by linarith, by linarith⟩, fun r hr0 hr1 hr₀r θ ↦ ?_⟩
  have hr_half : 1 / 2 ≤ r := by linarith
  have hh_int : Integrable h volume :=
    h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h_sub_eq : circlePoissonConv r h θ - h θ =
      (2 * Real.pi)⁻¹ • ∫ t : AddCircle (2 * Real.pi),
        circlePoissonKernel r t • (h (θ - t) - h θ) := by
    have hdiff := circlePoissonConv_sub hr0 hr1 hh_int (integrable_const (h θ)) θ
    rw [circlePoissonConv_const hr0 hr1 (h θ) θ] at hdiff
    rw [← hdiff, circlePoissonConv_def]; rfl
  have hh_diff_int : Integrable (fun t : AddCircle (2 * Real.pi) ↦
      circlePoissonKernel r t • (h (θ - t) - h θ)) volume :=
    ((continuous_circlePoissonKernel hr0 hr1).smul
      ((h.continuous.comp (continuous_const.sub continuous_id)).sub
        continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ t : AddCircle (2 * Real.pi),
      ‖circlePoissonKernel r t • (h (θ - t) - h θ)‖ ≤
        (ε / 2) * circlePoissonKernel r t + C * (1 - r ^ 2) := fun t ↦ by
    have hK_nn := circlePoissonKernel_nonneg hr0 hr1.le t
    have hC1r : 0 ≤ C * (1 - r ^ 2) := mul_nonneg hC0 (by nlinarith)
    rw [norm_smul, Real.norm_of_nonneg hK_nn]
    by_cases ht : ‖t‖ < δ
    · have hdist : dist (θ - t) θ < δ := by
        simpa only [dist_eq_norm, sub_sub_cancel_left, norm_neg] using ht
      have hhe : ‖h (θ - t) - h θ‖ < ε / 2 := by simpa only [dist_eq_norm] using hδ_unif hdist
      calc circlePoissonKernel r t * ‖h (θ - t) - h θ‖
          ≤ (ε / 2) * circlePoissonKernel r t := by rw [mul_comm]; gcongr
        _ ≤ (ε / 2) * circlePoissonKernel r t + C * (1 - r ^ 2) := le_add_of_nonneg_right hC1r
    · push Not at ht
      have h1 := circlePoissonKernel_tail_le hr_half hr1 hδ ht
      have h2 : ‖h (θ - t) - h θ‖ ≤ 2 * M :=
        (norm_sub_le _ _).trans (by linarith [hM (θ - t) (Set.mem_univ _), hM θ (Set.mem_univ _)])
      have hK_tail : circlePoissonKernel r t * ‖h (θ - t) - h θ‖ ≤ C * (1 - r ^ 2) :=
        (mul_le_mul h1 h2 (norm_nonneg _)
          (div_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith)) (by positivity))).trans_eq
            (by dsimp [C]; ring)
      exact hK_tail.trans (le_add_of_nonneg_left (mul_nonneg (half_pos hε).le hK_nn))
  have hmaj_int : Integrable (fun t : AddCircle (2 * Real.pi) ↦
      (ε / 2) * circlePoissonKernel r t + C * (1 - r ^ 2)) volume :=
    ((integrable_circlePoissonKernel hr0 hr1).const_mul (ε / 2)).add (integrable_const _)
  have hint_le : ‖circlePoissonConv r h θ - h θ‖ ≤ ε / 2 + C * (1 - r ^ 2) := by
    rw [h_sub_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
    calc (2 * Real.pi)⁻¹ * ‖∫ t, circlePoissonKernel r t • (h (θ - t) - h θ)‖
        ≤ (2 * Real.pi)⁻¹ * ∫ t, ‖circlePoissonKernel r t • (h (θ - t) - h θ)‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
            (inv_nonneg.mpr Real.two_pi_pos.le)
      _ ≤ (2 * Real.pi)⁻¹ * ∫ t, ((ε / 2) * circlePoissonKernel r t + C * (1 - r ^ 2)) :=
          mul_le_mul_of_nonneg_left (integral_mono hh_diff_int.norm hmaj_int hpt)
            (inv_nonneg.mpr Real.two_pi_pos.le)
      _ = ε / 2 + C * (1 - r ^ 2) := by
          rw [integral_add ((integrable_circlePoissonKernel hr0 hr1).const_mul _)
            (integrable_const _), integral_const_mul, integral_const, smul_eq_mul,
            measureReal_def, AddCircle.measure_univ, ENNReal.toReal_ofReal Real.two_pi_pos.le,
            mul_add, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹ (ε / 2), mul_assoc (ε / 2),
            integral_circlePoissonKernel hr0 hr1, mul_one]
          field_simp [Real.two_pi_pos.ne']
  have htail_lt : C * (1 - r ^ 2) < ε / 2 := by
    have h1 : C * (1 - r ^ 2) ≤ C * (2 * (1 - r)) := mul_le_mul_of_nonneg_left (by nlinarith) hC0
    have h2 : C * (2 * (1 - r)) ≤ C * (2 * η) := by gcongr; linarith
    have h3 : C * (2 * η) ≤ C * (2 * (ε / (4 * (C + 1)))) := by
      gcongr; exact min_le_right _ _
    have h4 : C * (2 * (ε / (4 * (C + 1)))) = (C / (C + 1)) * (ε / 2) := by field_simp; ring
    have h5 : C / (C + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    nlinarith
  linarith

private lemma exists_Ico_of_tendsto_comap_nhdsLT {E : Type*} [PseudoMetricSpace E]
    {u : Set.Ico (0 : ℝ) 1 → E} {l : E}
    (hu : Tendsto u (Filter.comap Subtype.val (𝓝[<] 1)) (𝓝 l)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ ∈ Set.Ico (0 : ℝ) 1, ∀ (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1), r₀ ≤ r →
      dist (u ⟨r, hr0, hr1⟩) l < ε := by
  have hev := (nhdsLT_basis (1 : ℝ)).eventually_iff.mp
    (Filter.eventually_comap.mp (Metric.tendsto_nhds.mp hu ε hε))
  rcases hev with ⟨a, ha1, has⟩
  let r₀ : ℝ := max 0 ((a + 1) / 2)
  refine ⟨r₀, ⟨le_max_left _ _, max_lt zero_lt_one (by linarith)⟩, fun r hr0 hr1 hr₀r ↦
    has ⟨lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hr₀r), hr1⟩
      ⟨r, hr0, hr1⟩ rfl⟩

open scoped CircleFracSobolev in
/-- Strong $L^p$ convergence `P_r * g → g` as `r → 1⁻` for `g : Lp F (ENNReal.ofReal p) volume`
(`1 ≤ p < ∞`). -/
theorem tendsto_lp_circlePoissonConv {p : ℝ} [Fact (1 ≤ p)] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (g : Lp F (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi)))) :
    Tendsto (fun r : Set.Ico (0 : ℝ) 1 ↦ poissonConvLpCLM p F r.1 r.2.1 r.2.2 g)
      (Filter.comap Subtype.val (𝓝[<] 1)) (𝓝 g) := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hdense := ContinuousMap.toLp_denseRange (α := AddCircle (2 * Real.pi)) (E := F)
    (p := ENNReal.ofReal p) (μ := volume) ℝ ENNReal.ofReal_ne_top
  obtain ⟨hC, hh_dist⟩ := hdense.exists_dist_lt g (by positivity : 0 < ε / 3)
  let hLp := ContinuousMap.toLp (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi)))
    ℝ hC
  have hh_norm : ‖hLp - g‖ < ε / 3 := by simpa [dist_eq_norm, norm_sub_rev] using hh_dist
  let Kvol : ℝ := (2 * Real.pi) ^ (1 / p)
  have hKvol : 0 < Kvol := Real.rpow_pos_of_pos Real.two_pi_pos _
  let ε' : ℝ := ε / (3 * Kvol + 1)
  obtain ⟨r₀, hr₀_mem, hr₀⟩ := tendsto_uniform_circlePoissonConv_of_continuous hC ε' (by positivity)
  rw [Filter.eventually_comap]
  filter_upwards [Ico_mem_nhdsLT (max_lt zero_lt_one hr₀_mem.2)]
    with r hr_mem ⟨r', hr'0, hr'1⟩ hr_eq
  simp only at hr_eq; subst hr_eq
  have hr₀_le : r₀ ≤ r' := (le_max_right 0 r₀).trans hr_mem.1
  have hcont_diff : ‖poissonConvLpCLM p F r' hr'0 hr'1 hLp - hLp‖ < ε / 3 := by
    have hcoe := ContinuousMap.coeFn_toLp (p := ENNReal.ofReal p) (𝕜 := ℝ) volume hC
    have hae : (⇑(poissonConvLpCLM p F r' hr'0 hr'1 hLp - hLp) :
        AddCircle (2 * Real.pi) → F) =ᵐ[volume] fun θ ↦ circlePoissonConv r' hC θ - hC θ := by
      filter_upwards [Lp.coeFn_sub (poissonConvLpCLM p F r' hr'0 hr'1 hLp) hLp,
        coeFn_poissonConvLpCLM hr'0 hr'1 hLp, hcoe] with θ hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2, congrFun (circlePoissonConv_congr_ae r' hcoe) θ]
    have hm : AEStronglyMeasurable (fun θ ↦ circlePoissonConv r' hC θ - hC θ) volume :=
      ((continuous_circlePoissonConv hr'0 hr'1 (hC.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).sub hC.continuous).aestronglyMeasurable
    have hlin : ∫⁻ θ : AddCircle (2 * Real.pi), ‖circlePoissonConv r' hC θ - hC θ‖ₑ ^ p ≤
        ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal ε' ^ p := by
      refine (lintegral_mono fun θ ↦ ENNReal.rpow_le_rpow ?_ hp0.le).trans_eq
        (by rw [lintegral_const, AddCircle.measure_univ, mul_comm])
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hr₀ r' hr'0 hr'1 hr₀_le θ).le
    have heLp : eLpNorm (fun θ : AddCircle (2 * Real.pi) ↦ circlePoissonConv r' hC θ - hC θ)
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (ε' * Kvol) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hp0.le]
      refine (ENNReal.rpow_le_rpow hlin (one_div_pos.mpr hp0).le).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le, ← ENNReal.rpow_mul,
        mul_one_div_cancel hp0.ne', ENNReal.rpow_one, ENNReal.ofReal_rpow_of_pos Real.two_pi_pos,
        mul_comm, ← ENNReal.ofReal_mul (by positivity)]
    have hnorm_le : ‖poissonConvLpCLM p F r' hr'0 hr'1 hLp - hLp‖ ≤ ε' * Kvol := by
      rw [Lp.norm_def, eLpNorm_congr_ae hae]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hmul_lt : ε' * Kvol < ε / 3 := by
      dsimp [ε']; rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact hnorm_le.trans_lt hmul_lt
  have htri : ‖poissonConvLpCLM p F r' hr'0 hr'1 g - g‖ ≤
      ‖poissonConvLpCLM p F r' hr'0 hr'1 (g - hLp)‖ +
        ‖poissonConvLpCLM p F r' hr'0 hr'1 hLp - hLp‖ + ‖hLp - g‖ := by
    have hsplit : poissonConvLpCLM p F r' hr'0 hr'1 g - g =
        poissonConvLpCLM p F r' hr'0 hr'1 (g - hLp) +
          (poissonConvLpCLM p F r' hr'0 hr'1 hLp - hLp) + (hLp - g) := by
      rw [map_sub]; abel
    calc ‖poissonConvLpCLM p F r' hr'0 hr'1 g - g‖
        = ‖poissonConvLpCLM p F r' hr'0 hr'1 (g - hLp) +
            (poissonConvLpCLM p F r' hr'0 hr'1 hLp - hLp) + (hLp - g)‖ := by rw [hsplit]
      _ ≤ ‖poissonConvLpCLM p F r' hr'0 hr'1 (g - hLp) +
            (poissonConvLpCLM p F r' hr'0 hr'1 hLp - hLp)‖ + ‖hLp - g‖ := norm_add_le _ _
      _ ≤ _ := by gcongr; exact norm_add_le _ _
  have hcontr : ‖poissonConvLpCLM p F r' hr'0 hr'1 (g - hLp)‖ ≤ ‖hLp - g‖ :=
    (norm_poissonConvLpCLM_apply_le hr'0 hr'1 (g - hLp)).trans_eq (norm_sub_rev g hLp)
  rw [dist_eq_norm]; linarith only [htri, hcontr, hcont_diff, hh_norm]

open scoped CircleFracSobolev in
/-- Explicit `ε`-`r₀` form of strong $L^p$ convergence `P_r * g → g` as `r → 1⁻`. -/
theorem exists_norm_poissonConvLpCLM_sub_lt {p : ℝ} [Fact (1 ≤ p)] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (g : Lp F (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ ∈ Set.Ico (0 : ℝ) 1, ∀ (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1), r₀ ≤ r →
      ‖poissonConvLpCLM p F r hr0 hr1 g - g‖ < ε := by
  simpa only [dist_eq_norm] using
    exists_Ico_of_tendsto_comap_nhdsLT (tendsto_lp_circlePoissonConv g) hε

open scoped CircleFracSobolev in
/-- **Approximate-identity $L^p$ convergence** (`Part (iii)`): for `1 ≤ p < ∞` and
`MemLp g (ENNReal.ofReal p) volume`,
`eLpNorm (circlePoissonConv r g - g) (ENNReal.ofReal p) volume → 0` as `r → 1⁻`. -/
theorem tendsto_eLpNorm_circlePoissonConv_sub {p : ℝ} (hp : 1 ≤ p) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : AddCircle (2 * Real.pi) → F} (hg : MemLp g (ENNReal.ofReal p) volume) :
    Tendsto (fun r ↦ eLpNorm (circlePoissonConv r g - g) (ENNReal.ofReal p) volume)
      (𝓝[<] 1) (𝓝 0) := by
  have hp_fact : Fact (1 ≤ p) := ⟨hp⟩
  let gLp := hg.toLp g
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact Eventually.of_forall fun _ ↦ le_top
  obtain ⟨r₀, hr₀_mem, hr₀⟩ :=
    exists_norm_poissonConvLpCLM_sub_lt gLp (ENNReal.toReal_pos hε.ne' hε_top)
  filter_upwards [Ico_mem_nhdsLT hr₀_mem.2] with r hr_mem
  have hr0 : 0 ≤ r := hr₀_mem.1.trans hr_mem.1
  have hr1 : r < 1 := hr_mem.2
  have hae : (⇑(poissonConvLpCLM p F r hr0 hr1 gLp - gLp) :
      AddCircle (2 * Real.pi) → F) =ᵐ[volume] circlePoissonConv r g - g := by
    filter_upwards [Lp.coeFn_sub (poissonConvLpCLM p F r hr0 hr1 gLp) gLp,
      coeFn_poissonConvLpCLM hr0 hr1 gLp, hg.coeFn_toLp] with θ hsub h1 h2
    rw [hsub, Pi.sub_apply, Pi.sub_apply, h1, h2,
      congrFun (circlePoissonConv_congr_ae r hg.coeFn_toLp) θ]
  have hle_e := ENNReal.ofReal_le_ofReal (hr₀ r hr0 hr1 hr_mem.1).le
  rwa [ENNReal.ofReal_toReal hε_top, Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top, eLpNorm_congr_ae hae] at hle_e

/-- **Gagliardo energy convergence** `gagliardoCircleESeminorm s p (circlePoissonConv r g - g) → 0`
as `r → 1⁻` for `1 ≤ p < ∞` and `g ∈ W^{s,p}`. -/
theorem tendsto_gagliardoCircleESeminorm_circlePoissonConv_sub {s p : ℝ} (hp : 1 ≤ p)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : AddCircle (2 * Real.pi) → F} (hg : MemLp g (ENNReal.ofReal p) volume)
    (hg_fin : gagliardoCircleESeminorm s p g ≠ ⊤) :
    Tendsto (fun r ↦ gagliardoCircleESeminorm s p (circlePoissonConv r g - g))
      (𝓝[<] 1) (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq1 : 1 ≤ ENNReal.ofReal p := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hg_eq : g =ᵐ[volume] hg.aestronglyMeasurable.mk g := hg.aestronglyMeasurable.ae_eq_mk
  have hcongr : ∀ r : ℝ, gagliardoCircleESeminorm s p (circlePoissonConv r g - g) =
      gagliardoCircleESeminorm s p (circlePoissonConv r (hg.aestronglyMeasurable.mk g) -
        hg.aestronglyMeasurable.mk g) := fun r ↦ by
    refine gagliardoCircleESeminorm_congr_ae s p ?_
    filter_upwards [hg_eq] with θ hθ
    simp only [Pi.sub_apply]; rw [congrFun (circlePoissonConv_congr_ae r hg_eq) θ, hθ]
  simp_rw [hcongr]
  rw [gagliardoCircleESeminorm_congr_ae s p hg_eq] at hg_fin
  have hg'_lp : MemLp (hg.aestronglyMeasurable.mk g) (ENNReal.ofReal p) volume := hg.ae_eq hg_eq
  generalize hu : hg.aestronglyMeasurable.mk g = u at hg_fin hg'_lp
  have hu_m : StronglyMeasurable u := hu ▸ hg.aestronglyMeasurable.stronglyMeasurable_mk
  have hu_int : Integrable u volume := hg'_lp.integrable hq1
  let Δ : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → F := fun t θ ↦ u (θ + t) - u θ
  have hΔ_lp : ∀ t, MemLp (Δ t) (ENNReal.ofReal p) volume := fun t ↦
    (hg'_lp.comp_measurePreserving (measurePreserving_add_right volume t)).sub hg'_lp
  have hΔ_m : ∀ t, StronglyMeasurable (Δ t) := fun t ↦
    (hu_m.comp_measurable (measurable_id.add measurable_const)).sub hu_m
  let G : ℝ → AddCircle (2 * Real.pi) → ℝ≥0∞ := fun r t ↦ (∫⁻ θ : AddCircle (2 * Real.pi),
      ‖(circlePoissonConv r u (θ + t) - u (θ + t)) - (circlePoissonConv r u θ - u θ)‖ₑ ^ p) /
    ‖(AddCircle.toCircle t : ℂ) - 1‖ₑ ^ (1 + s * p)
  let bound : AddCircle (2 * Real.pi) → ℝ≥0∞ := fun t ↦ (2 : ℝ≥0∞) ^ p *
    ((∫⁻ θ : AddCircle (2 * Real.pi), ‖Δ t θ‖ₑ ^ p) /
      ‖(AddCircle.toCircle t : ℂ) - 1‖ₑ ^ (1 + s * p))
  have hW_m : Measurable fun t : AddCircle (2 * Real.pi) ↦
      ‖(AddCircle.toCircle t : ℂ) - 1‖ₑ ^ (1 + s * p) :=
    (((continuous_subtype_val.comp AddCircle.continuous_toCircle).sub
      continuous_const).measurable.eNorm).pow_const _
  have hG_meas : ∀ᶠ r in 𝓝[<] 1, AEMeasurable (G r) volume := by
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    have hsub_m : StronglyMeasurable (circlePoissonConv r u - u) :=
      (continuous_circlePoissonConv hr.1 hr.2 hu_int).stronglyMeasurable.sub hu_m
    have hjoint : Measurable fun z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
        ‖(circlePoissonConv r u (z.2 + z.1) - u (z.2 + z.1)) -
          (circlePoissonConv r u z.2 - u z.2)‖ₑ ^ p :=
      (((hsub_m.comp_measurable (measurable_snd.add measurable_fst)).sub
        (hsub_m.comp_measurable measurable_snd)).eNorm).pow_const p
    exact (hjoint.lintegral_prod_right'.div hW_m).aemeasurable
  have hΔ_conv : ∀ {r : ℝ} (_ : 0 ≤ r) (_ : r < 1) (t θ : AddCircle (2 * Real.pi)),
      (circlePoissonConv r u (θ + t) - u (θ + t)) - (circlePoissonConv r u θ - u θ) =
        circlePoissonConv r (Δ t) θ - Δ t θ := fun {r} hr0 hr1 t θ ↦ by
    have h1 := circlePoissonConv_translate r u θ t
    have h2 := circlePoissonConv_sub hr0 hr1 (hu_int.comp_add_right t) hu_int θ
    change _ = circlePoissonConv r ((fun σ ↦ u (σ + t)) - u) θ - (u (θ + t) - u θ)
    rw [h2, h1]; abel
  have hG_num_eq : ∀ {r : ℝ} (_ : 0 ≤ r) (_ : r < 1) (t : AddCircle (2 * Real.pi)),
      (∫⁻ θ, ‖(circlePoissonConv r u (θ + t) - u (θ + t)) -
        (circlePoissonConv r u θ - u θ)‖ₑ ^ p) =
        eLpNorm (circlePoissonConv r (Δ t) - Δ t) (ENNReal.ofReal p) volume ^ p :=
    fun {r} hr0 hr1 t ↦ by
      rw [eLpNorm_rpow_eq_lintegral hp0 ((continuous_circlePoissonConv hr0 hr1
        ((hΔ_lp t).integrable hq1)).aestronglyMeasurable.sub (hΔ_m t).aestronglyMeasurable)]
      exact lintegral_congr fun θ ↦ by rw [hΔ_conv hr0 hr1 t θ, Pi.sub_apply]
  have hG_bound : ∀ᶠ r in 𝓝[<] 1, ∀ᵐ t ∂volume, G r t ≤ bound t := by
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr; filter_upwards with t
    have heLp_le : eLpNorm (circlePoissonConv r (Δ t) - Δ t) (ENNReal.ofReal p) volume ≤
        2 * eLpNorm (Δ t) (ENNReal.ofReal p) volume :=
      calc eLpNorm (circlePoissonConv r (Δ t) - Δ t) (ENNReal.ofReal p) volume
          ≤ eLpNorm (circlePoissonConv r (Δ t)) (ENNReal.ofReal p) volume +
              eLpNorm (Δ t) (ENNReal.ofReal p) volume := eLpNorm_sub_le hq1
        _ ≤ eLpNorm (Δ t) (ENNReal.ofReal p) volume +
              eLpNorm (Δ t) (ENNReal.ofReal p) volume := by
            gcongr; exact eLpNorm_circlePoissonConv_le hp hr.1 hr.2 (hΔ_lp t)
        _ = 2 * eLpNorm (Δ t) (ENNReal.ofReal p) volume := (two_mul _).symm
    have hpow_le : (∫⁻ θ, ‖(circlePoissonConv r u (θ + t) - u (θ + t)) -
        (circlePoissonConv r u θ - u θ)‖ₑ ^ p) ≤ (2 : ℝ≥0∞) ^ p * ∫⁻ θ, ‖Δ t θ‖ₑ ^ p := by
      rw [hG_num_eq hr.1 hr.2 t, ← eLpNorm_rpow_eq_lintegral hp0 (hΔ_m t).aestronglyMeasurable]
      exact (ENNReal.rpow_le_rpow heLp_le hp0.le).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hp0.le)
    dsimp [G, bound]; exact (ENNReal.div_le_div_right hpow_le _).trans_eq (mul_div_assoc _ _ _)
  have hbound_fin : ∫⁻ t, bound t ≠ ⊤ := by
    have hc : (2 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le (by norm_num)
    dsimp [bound, Δ]
    rw [lintegral_const_mul' _ _ hc, ← gagliardoCircleESeminorm_eq_lintegral_diff s p
      hu_m.aestronglyMeasurable]
    exact ENNReal.mul_ne_top hc hg_fin
  have hG_lim : ∀ᵐ t ∂volume, Tendsto (fun r ↦ G r t) (𝓝[<] 1) (𝓝 0) := by
    have hzero_null : (volume : Measure (AddCircle (2 * Real.pi))) {0} = 0 := by simp
    filter_upwards [compl_mem_ae_iff.mpr hzero_null] with t ht
    have hd_pos : 0 < circleChordDist t 0 := lt_of_le_of_ne (circleChordDist_nonneg t 0)
      (Ne.symm (mt (circleChordDist_eq_zero_iff t 0).mp ht))
    have hd0 : ‖(AddCircle.toCircle t : ℂ) - 1‖ₑ ^ (1 + s * p) ≠ 0 := by
      rw [← ofReal_norm, show ‖(AddCircle.toCircle t : ℂ) - 1‖ = circleChordDist t 0 by
        rw [circleChordDist_def, AddCircle.toCircle_zero, Circle.coe_one]]
      exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hd_pos) ENNReal.ofReal_ne_top).ne'
    have hnum_lim : Tendsto (fun r ↦ ∫⁻ θ,
        ‖(circlePoissonConv r u (θ + t) - u (θ + t)) - (circlePoissonConv r u θ - u θ)‖ₑ ^ p)
        (𝓝[<] 1) (𝓝 0) := by
      have hlp := ((ENNReal.continuous_rpow_const (y := p)).tendsto 0).comp
        (tendsto_eLpNorm_circlePoissonConv_sub hp (hΔ_lp t))
      rw [Function.comp_def, ENNReal.zero_rpow_of_pos hp0] at hlp
      refine hlp.congr' ?_
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr using (hG_num_eq hr.1 hr.2 t).symm
    dsimp only [G]
    simpa only [div_eq_mul_inv, zero_mul] using
      ENNReal.Tendsto.mul_const hnum_lim (Or.inr (ENNReal.inv_ne_top.mpr hd0))
  have hdct := tendsto_lintegral_filter_of_dominated_convergence' bound hG_meas hG_bound hbound_fin
    hG_lim
  rw [lintegral_zero] at hdct; refine hdct.congr' ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  exact (gagliardoCircleESeminorm_eq_lintegral_diff s p
    ((continuous_circlePoissonConv hr.1 hr.2 hu_int).aestronglyMeasurable.sub
      hu_m.aestronglyMeasurable)).symm

/-- **Gagliardo seminorm convergence** `gagliardoCircleSeminorm s p (circlePoissonConv r g - g) → 0`
as `r → 1⁻` for `1 ≤ p < ∞` and `g ∈ W^{s,p}`. -/
theorem tendsto_gagliardoCircleSeminorm_circlePoissonConv_sub {s p : ℝ} (hp : 1 ≤ p)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : AddCircle (2 * Real.pi) → F} (hg : MemLp g (ENNReal.ofReal p) volume)
    (hg_fin : gagliardoCircleESeminorm s p g ≠ ⊤) :
    Tendsto (fun r ↦ gagliardoCircleSeminorm s p (circlePoissonConv r g - g))
      (𝓝[<] 1) (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have htoReal : Tendsto (fun r ↦ (gagliardoCircleESeminorm s p (circlePoissonConv r g - g)).toReal)
      (𝓝[<] 1) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (tendsto_gagliardoCircleESeminorm_circlePoissonConv_sub hp hg hg_fin)
  have hrpow := ((Real.continuous_rpow_const (q := 1 / p)).tendsto 0).comp htoReal
  rw [Real.zero_rpow (one_div_pos.mpr hp0).ne'] at hrpow
  exact hrpow.congr fun r ↦ by dsimp [Function.comp_def]; rw [gagliardoCircleSeminorm_def]

open scoped CircleFracSobolev in
/-- **Strong continuity of the Poisson semigroup on $W^{s,p}(\mathbb{T}; F)$** (`Part (iii)`):
`poissonConvCLM s p F r _ _ f → f` in `CircleFracSobolev s p F` as `r → 1⁻`. -/
theorem tendsto_circleFracSobolev_poissonConv {s p : ℝ} [Fact (1 ≤ p)] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : CircleFracSobolev s p F) :
    Tendsto (fun r : Set.Ico (0 : ℝ) 1 ↦ CircleFracSobolev.poissonConvCLM s p F r.1 r.2.1 r.2.2 f)
      (Filter.comap Subtype.val (𝓝[<] 1)) (𝓝 f) := by
  have hp1 : 1 ≤ p := Fact.out; rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlp : Tendsto (fun r : Set.Ico (0 : ℝ) 1 ↦
      ‖(CircleFracSobolev.poissonConvCLM s p F r.1 r.2.1 r.2.2 f - f).toLp‖)
      (Filter.comap Subtype.val (𝓝[<] 1)) (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_lp_circlePoissonConv f.toLp)).congr fun r ↦ by
      rw [CircleFracSobolev.toLp_sub, CircleFracSobolev.toLp_poissonConvCLM]
  have hsem : Tendsto (fun r : Set.Ico (0 : ℝ) 1 ↦
      (CircleFracSobolev.poissonConvCLM s p F r.1 r.2.1 r.2.2 f - f).seminorm)
      (Filter.comap Subtype.val (𝓝[<] 1)) (𝓝 0) := by
    have h0 := (tendsto_gagliardoCircleSeminorm_circlePoissonConv_sub (s := s) hp1
      (Lp.memLp f.toLp) f.finite_energy).comp
      (Filter.tendsto_comap : Tendsto (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ)
        (Filter.comap Subtype.val (𝓝[<] 1)) (𝓝[<] 1))
    refine h0.congr fun r ↦ ?_
    rw [Function.comp_apply, CircleFracSobolev.seminorm_def, CircleFracSobolev.toLp_sub]
    have hae : (⇑((CircleFracSobolev.poissonConvCLM s p F r.1 r.2.1 r.2.2 f).toLp - f.toLp) :
        AddCircle (2 * Real.pi) → F) =ᵐ[volume] circlePoissonConv r.1 f.toLp - f.toLp := by
      filter_upwards [Lp.coeFn_sub
          (CircleFracSobolev.poissonConvCLM s p F r.1 r.2.1 r.2.2 f).toLp f.toLp,
        CircleFracSobolev.coeFn_poissonConvCLM r.2.1 r.2.2 f] with θ hsub h1
      rw [hsub, Pi.sub_apply, Pi.sub_apply, h1]
    exact (gagliardoCircleSeminorm_congr_ae s p hae).symm
  have hsum := hlp.add hsem
  rw [add_zero] at hsum; exact hsum.congr fun r ↦ (CircleFracSobolev.norm_def _).symm

/-- Explicit `ε`-`r₀` form of strong continuity of `CircleFracSobolev.poissonConvCLM` (`r → 1⁻`).
-/
theorem exists_norm_poissonConvCLM_sub_lt {s p : ℝ} [Fact (1 ≤ p)] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : CircleFracSobolev s p F) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ ∈ Set.Ico (0 : ℝ) 1, ∀ (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1), r₀ ≤ r →
      ‖CircleFracSobolev.poissonConvCLM s p F r hr0 hr1 f - f‖ < ε := by
  simpa only [dist_eq_norm] using
    exists_Ico_of_tendsto_comap_nhdsLT (tendsto_circleFracSobolev_poissonConv f) hε

end Continuity

end Complex

