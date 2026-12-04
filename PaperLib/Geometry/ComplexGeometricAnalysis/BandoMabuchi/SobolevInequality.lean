/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.BishopGromov
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Uniform `L² → L^{2β}` Sobolev Inequality from Bishop–Gromov

Proves a uniform `L² → L^{2β}` Sobolev inequality (`β = d / (d - 1)`) on compact boundaryless
smooth Riemannian manifolds of dimension `d ≥ 2` with `Ric ≥ (d - 1) K g` (`K > 0`), via:
1. Model-sine Riesz kernel comparison and polar Riesz representation (`abs_sub_avg_le_riesz`),
2. Uniform kernel `L^q` bound (`q = 2d / (2d - 1)`) from Bishop–Gromov (`lintegral_dist_rpow_le`),
3. Generalized Young / Schur inequality on any σ-finite measure space (`lintegral_riesz_le_young`),
4. The explicit uniform Sobolev inequality (`sobolev_inequality_of_ricci_ge`) whose constant
   `sobolevConst d K V` depends only on `d`, `K`, and `Vol(M)`.
-/

@[expose] public section
noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

namespace TauCeti.Manifold

/-! ### 1. Model-sine Riesz kernel and generalized Young/Schur inequality -/

section RieszAndYoung

/-- Explicit constant `C₁(d, K) = (π / 2)^(d - 1) * (π / √K)^d` in the model-sine Riesz bound
`∫_s^D (s_K(t) / s_K(s))^(d - 1) dt ≤ C₁(d, K) * s^(1 - d)` for `0 < s < D = π / √K`. -/
def rieszKernelConst (d : ℕ) (K : ℝ) : ℝ :=
  (Real.pi / 2) ^ (d - 1) * (Real.pi / Real.sqrt K) ^ d

/-- Explicit uniform `L^q` bound (`q = 2d / (2d - 1)`) for the Riesz kernel `dist(p, ·)^(1 - d)`
on a manifold of dimension `d ≥ 2` with `Ric ≥ (d - 1) K g` (`K > 0`). -/
def rieszLqBound (d : ℕ) (K : ℝ) : ℝ :=
  (unitSphereVolume d * ((Real.pi / Real.sqrt K) ^ ((d : ℝ) / (2 * (d : ℝ) - 1)) /
    ((d : ℝ) / (2 * (d : ℝ) - 1)))) ^ ((2 * (d : ℝ) - 1) / (2 * (d : ℝ)))

/-- Explicit uniform Sobolev constant for `(∫ |f|^(2d/(d-1)))^((d-1)/d) ≤ C_S (∫ ‖∇f‖² + ∫ f²)`
depending only on `d ≥ 2`, `K > 0`, and `V = Vol(M) > 0`. -/
def sobolevConst (d : ℕ) (K V : ℝ) : ℝ :=
  8 * max ((rieszKernelConst d K / V * rieszLqBound d K) ^ 2) (V ^ (-(1 : ℝ) / (d : ℝ)))

@[simp] theorem rieszKernelConst_zero_dim (K : ℝ) : rieszKernelConst 0 K = 1 := by
  simp [rieszKernelConst]

@[simp] theorem rieszKernelConst_one_dim (K : ℝ) :
    rieszKernelConst 1 K = Real.pi / Real.sqrt K := by
  simp [rieszKernelConst]

theorem rieszKernelConst_pos (d : ℕ) {K : ℝ} (hK : 0 < K) : 0 < rieszKernelConst d K :=
  mul_pos (pow_pos (half_pos Real.pi_pos) _)
    (pow_pos (div_pos Real.pi_pos (Real.sqrt_pos.mpr hK)) _)

theorem rieszLqBound_pos {d : ℕ} (hd : 2 ≤ d) {K : ℝ} (hK : 0 < K) : 0 < rieszLqBound d K := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h2d : (0 : ℝ) < 2 * (d : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  exact Real.rpow_pos_of_pos (mul_pos (unitSphereVolume_pos (by omega))
    (div_pos (Real.rpow_pos_of_pos (div_pos Real.pi_pos (Real.sqrt_pos.mpr hK)) _)
      (div_pos hd_pos h2d))) _

theorem sobolevConst_pos (d : ℕ) (K : ℝ) {V : ℝ} (hV : 0 < V) : 0 < sobolevConst d K V :=
  mul_pos (by norm_num) (lt_max_of_lt_right (Real.rpow_pos_of_pos hV _))

private theorem unitSphereVolume_eq (d : ℕ) :
    unitSphereVolume d =
      (d : ℝ) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := rfl

private theorem modelSine_le_self {K s : ℝ} (hK : 0 < K) (hs : 0 ≤ s) : modelSine K s ≤ s := by
  have hsq : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  rw [modelSine_of_pos hK, div_le_iff₀ hsq]
  exact (Real.sin_le (mul_nonneg hsq.le hs)).trans_eq (mul_comm _ _)

private theorem modelSine_nonneg_of_Icc {K s t : ℝ} (hK : 0 < K) (hs0 : 0 < s) (hst : s ≤ t)
    (htD : t ≤ Real.pi / Real.sqrt K) : 0 ≤ modelSine K t := by
  have hsq : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  rcases htD.eq_or_lt with rfl | hlt
  · rw [modelSine_of_pos hK, mul_div_cancel₀ _ hsq.ne', Real.sin_pi, zero_div]
  · exact (modelSine_pos (hs0.trans_le hst) fun _ ↦ hlt).le

private theorem modelSine_div_pow_integral_le {d : ℕ} (hd : 2 ≤ d) {K s : ℝ} (hK : 0 < K)
    (hs0 : 0 < s) (hsD : s < Real.pi / Real.sqrt K) :
    ∫ t in s..(Real.pi / Real.sqrt K), (modelSine K t / modelSine K s) ^ (d - 1) ≤
      rieszKernelConst d K * s ^ (1 - (d : ℝ)) := by
  set D := Real.pi / Real.sqrt K
  have hsq : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  have hD : 0 < D := div_pos Real.pi_pos hsq
  have hms_s : 0 < modelSine K s := modelSine_pos hs0 (fun _ ↦ hsD)
  have hpow_eq : s ^ (1 - (d : ℝ)) = (s ^ (d - 1))⁻¹ := by
    rw [show (1 - (d : ℝ)) = -((d - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring,
      Real.rpow_neg hs0.le, Real.rpow_natCast]
  rw [hpow_eq]
  have hcont : ContinuousOn (fun t ↦ (modelSine K t / modelSine K s) ^ (d - 1)) (uIcc s D) :=
    (((continuous_modelSine K).div_const _).pow _).continuousOn
  have hD2 : D / 2 = Real.pi / 2 / Real.sqrt K := by dsimp only [D]; ring
  by_cases hs_half : D / 2 ≤ s
  · have hle1 : ∀ t ∈ Icc s D, (modelSine K t / modelSine K s) ^ (d - 1) ≤ 1 := fun t ht ↦ by
      have hmt_le : modelSine K t ≤ modelSine K s := by
        rw [modelSine_of_pos hK, modelSine_of_pos hK]
        refine div_le_div_of_nonneg_right ?_ hsq.le
        rw [← Real.sin_pi_sub (Real.sqrt K * t), ← Real.sin_pi_sub (Real.sqrt K * s)]
        have hst_sq : Real.sqrt K * s ≤ Real.sqrt K * t := mul_le_mul_of_nonneg_left ht.1 hsq.le
        have ht_pi : Real.sqrt K * t ≤ Real.pi := (le_div_iff₀' hsq).mp ht.2
        have hs_pi2 : Real.pi / 2 ≤ Real.sqrt K * s :=
          (div_le_iff₀' hsq).mp (by linarith [hs_half, hD2])
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      exact pow_le_one₀ (div_nonneg (modelSine_nonneg_of_Icc hK hs0 ht.1 ht.2) hms_s.le)
        ((div_le_one hms_s).mpr hmt_le)
    have hint : ∫ t in s..D, (modelSine K t / modelSine K s) ^ (d - 1) ≤ D := by
      calc ∫ t in s..D, (modelSine K t / modelSine K s) ^ (d - 1)
          ≤ ∫ _ in s..D, (1 : ℝ) := intervalIntegral.integral_mono_on hsD.le
            (hcont.intervalIntegrable) intervalIntegrable_const hle1
        _ = D - s := by simp
        _ ≤ D := by linarith
    have hD_pow : D ≤ D ^ d * (s ^ (d - 1))⁻¹ := by
      have h1 : (1 : ℝ) ≤ (D / s) ^ (d - 1) := one_le_pow₀ ((one_le_div hs0).mpr hsD.le)
      have h2 : D ^ d * (s ^ (d - 1))⁻¹ = D * (D / s) ^ (d - 1) := by
        rw [show (D / s) ^ (d - 1) = D ^ (d - 1) * (s ^ (d - 1))⁻¹ by
          rw [div_pow, div_eq_mul_inv], ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [h2]; nlinarith
    have hpi1 : (1 : ℝ) ≤ (Real.pi / 2) ^ (d - 1) := one_le_pow₀ (by linarith [Real.two_le_pi])
    exact hint.trans (hD_pow.trans (by
      rw [rieszKernelConst, mul_assoc]
      exact le_mul_of_one_le_left
        (mul_nonneg (pow_nonneg hD.le _) (inv_nonneg.mpr (pow_nonneg hs0.le _))) hpi1))
  · push Not at hs_half
    have hjordan : 2 / Real.pi * s ≤ modelSine K s := by
      rw [modelSine_of_pos hK, le_div_iff₀ hsq]
      have hmul := Real.mul_le_sin (mul_nonneg hsq.le hs0.le)
        (by rw [← le_div_iff₀' hsq]; linarith [hs_half, hD2])
      linarith
    have hle_D : ∀ t ∈ Icc s D, (modelSine K t / modelSine K s) ^ (d - 1) ≤
        (D / (2 / Real.pi * s)) ^ (d - 1) := fun t ht ↦ by
      have hmt_le : modelSine K t ≤ D := (modelSine_le_self hK (hs0.le.trans ht.1)).trans ht.2
      exact pow_le_pow_left₀ (div_nonneg (modelSine_nonneg_of_Icc hK hs0 ht.1 ht.2) hms_s.le)
        (div_le_div₀ hD.le hmt_le (mul_pos (div_pos two_pos Real.pi_pos) hs0) hjordan) _
    calc ∫ t in s..D, (modelSine K t / modelSine K s) ^ (d - 1)
        ≤ ∫ _ in s..D, (D / (2 / Real.pi * s)) ^ (d - 1) := intervalIntegral.integral_mono_on
          hsD.le (hcont.intervalIntegrable) intervalIntegrable_const hle_D
      _ = (D - s) * (D / (2 / Real.pi * s)) ^ (d - 1) := by simp
      _ ≤ D * (D / (2 / Real.pi * s)) ^ (d - 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (div_nonneg hD.le
            (mul_nonneg (div_nonneg two_pos.le Real.pi_pos.le) hs0.le)) _)
      _ = rieszKernelConst d K * (s ^ (d - 1))⁻¹ := by
          rw [rieszKernelConst, show D / (2 / Real.pi * s) = (Real.pi / 2) * D * s⁻¹ by
            field_simp [Real.pi_pos.ne', hs0.ne'], mul_pow, mul_pow, inv_pow]
          have hd1 : D ^ d = D * D ^ (d - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          rw [hd1]; ring

/-- Three-factor Hölder inequality in `ℝ≥0∞`: if `a, b, c > 0` and `a + b + c = 1`, then
`∫⁻ f₁^a * f₂^b * f₃^c ≤ (∫⁻ f₁)^a * (∫⁻ f₂)^b * (∫⁻ f₃)^c`. -/
private theorem lintegral_mul_mul_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ : α → ℝ≥0∞} (h₁ : AEMeasurable f₁ μ) (h₂ : AEMeasurable f₂ μ)
    (h₃ : AEMeasurable f₃ μ) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a + b + c = 1) :
    ∫⁻ x, f₁ x ^ a * f₂ x ^ b * f₃ x ^ c ∂μ ≤
      (∫⁻ x, f₁ x ∂μ) ^ a * (∫⁻ x, f₂ x ∂μ) ^ b * (∫⁻ x, f₃ x ∂μ) ^ c := by
  set s := a + b
  have hs : 0 < s := add_pos ha hb
  have h1 : ∀ x, f₁ x ^ a * f₂ x ^ b * f₃ x ^ c =
      (f₁ x ^ (a / s) * f₂ x ^ (b / s)) ^ s * f₃ x ^ c := fun x ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hs.ne']
  simp_rw [h1]
  have hstep1 := ENNReal.lintegral_mul_norm_pow_le (f := fun x ↦ f₁ x ^ (a / s) * f₂ x ^ (b / s))
    ((h₁.pow_const (a / s)).mul (h₂.pow_const (b / s))) h₃ hs.le hc.le habc
  have hstep2 := ENNReal.lintegral_mul_norm_pow_le h₁ h₂ (div_pos ha hs).le (div_pos hb hs).le
    (by rw [← add_div, div_self hs.ne'])
  calc ∫⁻ x, (f₁ x ^ (a / s) * f₂ x ^ (b / s)) ^ s * f₃ x ^ c ∂μ
      ≤ (∫⁻ x, f₁ x ^ (a / s) * f₂ x ^ (b / s) ∂μ) ^ s * (∫⁻ x, f₃ x ∂μ) ^ c := hstep1
    _ ≤ ((∫⁻ x, f₁ x ∂μ) ^ (a / s) * (∫⁻ x, f₂ x ∂μ) ^ (b / s)) ^ s * (∫⁻ x, f₃ x ∂μ) ^ c := by
        gcongr
    _ = (∫⁻ x, f₁ x ∂μ) ^ a * (∫⁻ x, f₂ x ∂μ) ^ b * (∫⁻ x, f₃ x ∂μ) ^ c := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hs.ne']

/-- **Generalized Young / Schur inequality** in `ℝ≥0∞`: if `1 < q < 2`, `1/q + 1/2 = 1 + 1/r`
(with `r > 2`), `ker ≥ 0` has uniform `L^q` row and column bounds `≤ A^q`, and `g ≥ 0` is
measurable, then `(∫⁻ p, (∫⁻ x, ker p x * g x)^r)^(1/r) ≤ A * (∫⁻ x, g x^2)^(1/2)`. -/
theorem lintegral_riesz_le_young {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {q r : ℝ} (hq : 1 < q) (hq2 : q < 2) (hr : 2 < r) (hqr : 1 / q + 1 / 2 = 1 + 1 / r)
    {ker : α → α → ℝ≥0∞} (hker : Measurable (Function.uncurry ker))
    {A : ℝ≥0∞} (hrow : ∀ p, ∫⁻ x, ker p x ^ q ∂μ ≤ A ^ q)
    (hcol : ∀ x, ∫⁻ p, ker p x ^ q ∂μ ≤ A ^ q)
    {g : α → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p, (∫⁻ x, ker p x * g x ∂μ) ^ r ∂μ) ^ (1 / r) ≤
      A * (∫⁻ x, g x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  set a := 1 / r; set b := 1 / q - 1 / r; set c := 1 / 2 - 1 / r
  have ha : 0 < a := one_div_pos.mpr hr0
  have hc : 0 < c := by
    have : 1 / r < 1 / 2 := one_div_lt_one_div_of_lt two_pos hr
    dsimp only [c]; linarith
  have hb : 0 < b := by
    have : 1 / 2 < 1 / q := one_div_lt_one_div_of_lt hq0 hq2
    dsimp only [b]; linarith
  have habc : a + b + c = 1 := by dsimp only [a, b, c]; linarith
  have hfac : ∀ p x, ker p x * g x =
      (ker p x ^ q * g x ^ (2 : ℝ)) ^ a * (ker p x ^ q) ^ b * (g x ^ (2 : ℝ)) ^ c := fun p x ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show ker p x ^ (q * a) * g x ^ (2 * a) * ker p x ^ (q * b) * g x ^ (2 * c) =
        (ker p x ^ (q * a) * ker p x ^ (q * b)) * (g x ^ (2 * a) * g x ^ (2 * c)) by ring,
      ← ENNReal.rpow_add_of_nonneg (x := ker p x) (q * a) (q * b) (mul_nonneg hq0.le ha.le)
        (mul_nonneg hq0.le hb.le),
      ← ENNReal.rpow_add_of_nonneg (x := g x) (2 * a) (2 * c) (mul_nonneg zero_le_two ha.le)
        (mul_nonneg zero_le_two hc.le)]
    have h1 : q * a + q * b = 1 := by dsimp only [a, b]; field_simp [hq0.ne', hr0.ne']; ring
    have h2 : 2 * a + 2 * c = 1 := by dsimp only [a, c]; field_simp [hr0.ne']; ring
    rw [h1, h2, ENNReal.rpow_one, ENNReal.rpow_one]
  set G := ∫⁻ x, g x ^ (2 : ℝ) ∂μ
  have hpt : ∀ p, (∫⁻ x, ker p x * g x ∂μ) ^ r ≤
      (∫⁻ x, ker p x ^ q * g x ^ (2 : ℝ) ∂μ) * (A ^ q) ^ (b * r) * G ^ (c * r) := fun p ↦ by
    have hkp : Measurable (ker p) := hker.comp (measurable_const.prodMk measurable_id)
    have h3 : ∫⁻ x, ker p x * g x ∂μ ≤
        (∫⁻ x, ker p x ^ q * g x ^ (2 : ℝ) ∂μ) ^ a * (A ^ q) ^ b * G ^ c := by
      simp_rw [hfac p]
      refine (lintegral_mul_mul_rpow_le (f₁ := fun x ↦ ker p x ^ q * g x ^ (2 : ℝ))
        ((hkp.pow_const q).mul (hg.pow_const 2)).aemeasurable
        (hkp.pow_const q).aemeasurable (hg.pow_const 2).aemeasurable ha hb hc habc).trans ?_
      have := hrow p; gcongr
    calc (∫⁻ x, ker p x * g x ∂μ) ^ r
        ≤ ((∫⁻ x, ker p x ^ q * g x ^ (2 : ℝ) ∂μ) ^ a * (A ^ q) ^ b * G ^ c) ^ r :=
          ENNReal.rpow_le_rpow h3 hr0.le
      _ = (∫⁻ x, ker p x ^ q * g x ^ (2 : ℝ) ∂μ) * (A ^ q) ^ (b * r) * G ^ (c * r) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            show a * r = 1 by dsimp only [a]; field_simp [hr0.ne'], ENNReal.rpow_one,
            ENNReal.rpow_mul]
  have hton : ∫⁻ p, (∫⁻ x, ker p x ^ q * g x ^ (2 : ℝ) ∂μ) ∂μ ≤ A ^ q * G := by
    rw [lintegral_lintegral_swap ((hker.pow_const q).mul
      ((hg.pow_const 2).comp measurable_snd)).aemeasurable]
    calc ∫⁻ x, ∫⁻ p, ker p x ^ q * g x ^ (2 : ℝ) ∂μ ∂μ
        = ∫⁻ x, (∫⁻ p, ker p x ^ q ∂μ) * g x ^ (2 : ℝ) ∂μ :=
          lintegral_congr fun x ↦ lintegral_mul_const _
            ((hker.comp (measurable_id.prodMk measurable_const)).pow_const q)
      _ ≤ ∫⁻ x, A ^ q * g x ^ (2 : ℝ) ∂μ :=
          lintegral_mono fun x ↦ by have := hcol x; gcongr
      _ = A ^ q * G := lintegral_const_mul _ (hg.pow_const 2)
  have htot : ∫⁻ p, (∫⁻ x, ker p x * g x ∂μ) ^ r ∂μ ≤ A ^ r * G ^ (r / 2) := by
    calc ∫⁻ p, (∫⁻ x, ker p x * g x ∂μ) ^ r ∂μ
        ≤ ∫⁻ p, (∫⁻ x, ker p x ^ q * g x ^ (2 : ℝ) ∂μ) * ((A ^ q) ^ (b * r) * G ^ (c * r)) ∂μ :=
          lintegral_mono fun p ↦ by rw [← mul_assoc]; exact hpt p
      _ = (∫⁻ p, ∫⁻ x, ker p x ^ q * g x ^ (2 : ℝ) ∂μ ∂μ) *
            ((A ^ q) ^ (b * r) * G ^ (c * r)) :=
          lintegral_mul_const _ ((hker.pow_const q).mul
            ((hg.pow_const 2).comp measurable_snd)).lintegral_prod_right'
      _ ≤ (A ^ q * G) * ((A ^ q) ^ (b * r) * G ^ (c * r)) := by gcongr
      _ = ((A ^ q) ^ (1 : ℝ) * (A ^ q) ^ (b * r)) * (G ^ (1 : ℝ) * G ^ (c * r)) := by
          rw [ENNReal.rpow_one, ENNReal.rpow_one]; ring
      _ = A ^ r * G ^ (r / 2) := by
          rw [← ENNReal.rpow_add_of_nonneg (x := A ^ q) 1 (b * r) zero_le_one
              (mul_nonneg hb.le hr0.le),
            ← ENNReal.rpow_add_of_nonneg (x := G) 1 (c * r) zero_le_one (mul_nonneg hc.le hr0.le),
            ← ENNReal.rpow_mul,
            show q * (1 + b * r) = r by dsimp only [b]; field_simp [hq0.ne', hr0.ne']; ring,
            show (1 : ℝ) + c * r = r / 2 by dsimp only [c]; field_simp [hr0.ne']; ring]
  calc (∫⁻ p, (∫⁻ x, ker p x * g x ∂μ) ^ r ∂μ) ^ (1 / r)
      ≤ (A ^ r * G ^ (r / 2)) ^ (1 / r) := ENNReal.rpow_le_rpow htot (one_div_nonneg.mpr hr0.le)
    _ = A * G ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one,
          show r / 2 * (1 / r) = 1 / 2 by field_simp [hr0.ne']]

end RieszAndYoung

/-! ### 2. Polar Riesz representation, kernel `L^q` bound, and uniform Sobolev inequality -/

section UniformSobolev

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
/-- A nonempty compact smooth Riemannian manifold has strictly positive finite volume. -/
theorem riemannianVolume_univ_pos [Nonempty M] :
    0 < (TauCeti.riemannianVolume I M).real univ :=
  ENNReal.toReal_pos (Measure.IsOpenPosMeasure.open_pos univ isOpen_univ univ_nonempty)
    (measure_ne_top _ univ)

omit [MeasurableSpace M] [BorelSpace M] in
private theorem abs_sub_le_lintegral_mgradient_along_ray {p : M} {v : TangentSpace I p}
    (hv : ‖v‖ = 1) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal |f p - f (riemannianExp I M p (t • v))| ≤
      ∫⁻ s in Ioi (0 : ℝ), (if s < t then
        ENNReal.ofReal ‖mgradient I f (riemannianExp I M p (s • v))‖ else 0) ∂volume := by
  have hexp_univ : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace p
  have hgeo_univ : geodesicInterval I M p v = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, hexp_univ, preimage_univ]
  let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  have hγ_eq : γ = maximalGeodesic I M p v := funext fun s ↦ riemannianExp_smul p v s
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := by
    have hexp_sm : ContMDiff 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) := by
      rw [← contMDiffOn_univ, ← hexp_univ]; exact contMDiffOn_riemannianExp p
    exact hexp_sm.comp (contMDiff_id.smul contMDiff_const)
  have hderiv : ∀ s : ℝ, HasDerivAt (f ∘ γ)
      (⟪mgradient I f (γ s), curveVelocity I γ s⟫_ℝ) s := fun s ↦ by
    rw [inner_mgradient]
    exact hasDerivAt_comp_curve (hf.mdifferentiable (by simp) (γ s))
      (hasMFDerivAt_curveVelocity (hγ_smooth.mdifferentiable (by simp) s))
  have hspeed : ∀ s : ℝ, ‖curveVelocity I γ s‖ = 1 := fun s ↦ by
    have h1 := norm_curveVelocityWithin_maximalGeodesic (I := I) (p := p) (v := v)
      (hgeo_univ ▸ mem_univ s)
    rw [hgeo_univ, curveVelocityWithin_univ, ← hγ_eq] at h1
    exact h1.trans hv
  have hbound : ∀ s : ℝ, |⟪mgradient I f (γ s), curveVelocity I γ s⟫_ℝ| ≤
      ‖mgradient I f (γ s)‖ := fun s ↦ by
    calc |⟪mgradient I f (γ s), curveVelocity I γ s⟫_ℝ|
        ≤ ‖mgradient I f (γ s)‖ * ‖curveVelocity I γ s‖ := abs_real_inner_le_norm _ _
      _ = ‖mgradient I f (γ s)‖ := by rw [hspeed s, mul_one]
  have hcont_g : Continuous fun s ↦ ‖mgradient I f (γ s)‖ :=
    (continuous_norm_mgradient hf).comp hγ_smooth.continuous
  have hcont_d : Continuous fun s ↦ ⟪mgradient I f (γ s), curveVelocity I γ s⟫_ℝ := by
    have h2 : Continuous fun s ↦ deriv (f ∘ γ) s := by
      have hcomp : ContDiff ℝ 1 (f ∘ γ) := by
        rw [← contMDiff_iff_contDiff]; exact hf.comp (hγ_smooth.of_le (by simp))
      exact hcomp.continuous_deriv le_rfl
    exact h2.congr fun s ↦ (hderiv s).deriv
  have hftc : |f p - f (γ t)| ≤ ∫ s in (0 : ℝ)..t, ‖mgradient I f (γ s)‖ := by
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      (hcont_d.intervalIntegrable 0 t)
    rw [Function.comp_apply, Function.comp_apply, show γ 0 = p by simp [γ]] at hsub
    calc |f p - f (γ t)| = |∫ s in (0 : ℝ)..t, ⟪mgradient I f (γ s), curveVelocity I γ s⟫_ℝ| := by
          rw [abs_sub_comm, hsub]
      _ ≤ ∫ s in (0 : ℝ)..t, |⟪mgradient I f (γ s), curveVelocity I γ s⟫_ℝ| :=
          intervalIntegral.abs_integral_le_integral_abs ht
      _ ≤ ∫ s in (0 : ℝ)..t, ‖mgradient I f (γ s)‖ :=
          intervalIntegral.integral_mono_on ht (hcont_d.abs.intervalIntegrable 0 t)
            (hcont_g.intervalIntegrable 0 t) fun s _ ↦ hbound s
  calc ENNReal.ofReal |f p - f (γ t)|
      ≤ ENNReal.ofReal (∫ s in (0 : ℝ)..t, ‖mgradient I f (γ s)‖) := ENNReal.ofReal_le_ofReal hftc
    _ = ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal ‖mgradient I f (γ s)‖ ∂volume := by
        rw [intervalIntegral.integral_of_le ht,
          ofReal_integral_eq_lintegral_ofReal (hcont_g.continuousOn.intervalIntegrable_of_Icc ht).1
            (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ norm_nonneg _)]
    _ = ∫⁻ s in Ioi (0 : ℝ), (if s < t then ENNReal.ofReal ‖mgradient I f (γ s)‖ else 0)
          ∂volume := by
        rw [← restrict_Ioo_eq_restrict_Ioc, ← lintegral_indicator measurableSet_Ioo,
          ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun s ↦ ?_
        by_cases hs0 : 0 < s
        · by_cases hst : s < t
          · simp [indicator_of_mem (show s ∈ Ioo 0 t from ⟨hs0, hst⟩),
              indicator_of_mem (show s ∈ Ioi 0 from hs0), hst]
          · simp [indicator_of_mem (show s ∈ Ioi 0 from hs0), hst]
        · simp [indicator_of_notMem (fun h : s ∈ Ioo 0 t ↦ hs0 h.1),
            indicator_of_notMem (fun h : s ∈ Ioi 0 ↦ hs0 h)]

omit [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem dist_riemannianExp_smul_eq_of_lt_cutTime {p : M} {w : TangentSpace I p}
    (hw : ‖w‖ = 1) {s : ℝ} (hs : 0 < s) (hcut : ENNReal.ofReal s < cutTime I M p w) :
    dist p (riemannianExp I M p (s • w)) = s := by
  have hmem : s • w ∈ cutDomain I M p := Or.inr (by
    rw [norm_smul, Real.norm_of_nonneg hs.le, hw, mul_one,
      show s⁻¹ • (s • w) = w by rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]]
    exact hcut)
  rw [dist_riemannianExp_eq_norm_of_mem_cutDomain hmem, norm_smul, Real.norm_of_nonneg hs.le, hw,
    mul_one]

/-- **Polar Riesz representation** from Bishop–Gromov: for any `C¹` function `f` on a compact
smooth Riemannian manifold of dimension `d ≥ 2` with `Ric ≥ (d - 1) K g` (`K > 0`),
`V |f(p) - f̄| ≤ C₁(d, K) ∫⁻ dist(p, q)^(1 - d) ‖∇f(q)‖ dV(q)`. -/
theorem abs_sub_avg_le_riesz (hdim : 2 ≤ Module.finrank ℝ E) {K : ℝ} (hK : 0 < K)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) (p : M) :
    let μ := TauCeti.riemannianVolume I M
    let V := μ.real univ
    ENNReal.ofReal (V * |f p - V⁻¹ * ∫ q, f q ∂μ|) ≤
      ENNReal.ofReal (rieszKernelConst (Module.finrank ℝ E) K) *
        ∫⁻ q, ENNReal.ofReal (dist p q ^ (1 - (Module.finrank ℝ E : ℝ))) *
          ENNReal.ofReal ‖mgradient I f q‖ ∂μ := by
  intro μ V
  have : Nonempty M := ⟨p⟩
  have hV : 0 < V := riemannianVolume_univ_pos (I := I)
  have hstep1 : ENNReal.ofReal (V * |f p - V⁻¹ * ∫ q, f q ∂μ|) ≤
      ∫⁻ q, ENNReal.ofReal |f p - f q| ∂μ := by
    have hint_f : Integrable f μ := hf.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace f)
    have hV_eq : V * (f p - V⁻¹ * ∫ q, f q ∂μ) = ∫ q, (f p - f q) ∂μ := by
      rw [integral_sub (integrable_const _) hint_f, integral_const, smul_eq_mul, mul_sub,
        ← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]
    have hle : V * |f p - V⁻¹ * ∫ q, f q ∂μ| ≤ ∫ q, |f p - f q| ∂μ := by
      calc V * |f p - V⁻¹ * ∫ q, f q ∂μ|
          = |V * (f p - V⁻¹ * ∫ q, f q ∂μ)| := by rw [abs_mul, abs_of_pos hV]
        _ = |∫ q, (f p - f q) ∂μ| := by rw [hV_eq]
        _ ≤ ∫ q, |f p - f q| ∂μ := abs_integral_le_integral_abs
    refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
    exact ofReal_integral_eq_lintegral_ofReal
      ((continuous_const.sub hf.continuous).abs.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
  set e := tangentEquivEuclidean (I := I) p
  let d := Module.finrank ℝ E
  set D := Real.pi / Real.sqrt K
  have hD : 0 < D := div_pos Real.pi_pos (Real.sqrt_pos.mpr hK)
  have hmeas_lhs : Measurable fun q : M ↦ ENNReal.ofReal |f p - f q| :=
    ENNReal.continuous_ofReal.measurable.comp (continuous_const.sub hf.continuous).abs.measurable
  have hmeas_rhs : Measurable fun q : M ↦
      ENNReal.ofReal (dist p q ^ (1 - (d : ℝ))) * ENNReal.ofReal ‖mgradient I f q‖ :=
    (ENNReal.continuous_ofReal.measurable.comp
      ((continuous_const.dist continuous_id).measurable.pow_const _)).mul
      (ENNReal.continuous_ofReal.measurable.comp (continuous_norm_mgradient hf).measurable)
  have hmeas_rhs' : Measurable fun q : M ↦
      ENNReal.ofReal (rieszKernelConst d K) *
        (ENNReal.ofReal (dist p q ^ (1 - (d : ℝ))) * ENNReal.ofReal ‖mgradient I f q‖) :=
    measurable_const.mul hmeas_rhs
  refine hstep1.trans ?_
  rw [← lintegral_const_mul _ hmeas_rhs,
    lintegral_riemannianVolume_eq_polar (I := I) (by omega) p hmeas_lhs,
    lintegral_riemannianVolume_eq_polar (I := I) (by omega) p hmeas_rhs']
  refine lintegral_mono fun v ↦ ?_
  set w := e v.1
  have hw : ‖w‖ = 1 := by
    rw [show w = e v.1 from rfl, e.norm_map, mem_sphere_zero_iff_norm.mp v.2]
  have hexp_u : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace p
  have hγ_cont : Continuous fun s : ℝ ↦ riemannianExp I M p (s • w) :=
    ((by rw [← contMDiffOn_univ, ← hexp_u]; exact contMDiffOn_riemannianExp p :
      ContMDiff 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p)).continuous).comp
      (continuous_id.smul continuous_const)
  have hA_cont : Continuous fun s : ℝ ↦ radialAreaDensity I M p w s := by
    have heq : (fun s : ℝ ↦ radialAreaDensity I M p w s) = fun s ↦
        s ^ (d - 1) * LinearMap.normDet (mfderiv 𝓘(ℝ, TangentSpace I p) I
          (riemannianExp I M p) (e (s • v.1))).toLinearMap :=
      funext fun s ↦ by rw [radialAreaDensity_def, map_smul]
    rw [heq]
    exact (continuous_pow _).mul ((continuous_normDet_mfderiv_riemannianExp (I := I) p).comp
      (continuous_id.smul continuous_const))
  let K2 : ℝ → ℝ → ℝ≥0∞ := fun t s ↦
    if ENNReal.ofReal s < cutTime I M p w ∧ s < t ∧ t < D then
      ENNReal.ofReal ((modelSine K t / modelSine K s) ^ (d - 1)) *
        ENNReal.ofReal (radialAreaDensity I M p w s) *
        ENNReal.ofReal ‖mgradient I f (riemannianExp I M p (s • w))‖
    else 0
  have hK2_meas : Measurable (Function.uncurry K2) := by
    have hset : MeasurableSet {ts : ℝ × ℝ |
        ENNReal.ofReal ts.2 < cutTime I M p w ∧ ts.2 < ts.1 ∧ ts.1 < D} :=
      ((isOpen_lt (ENNReal.continuous_ofReal.comp continuous_snd) continuous_const).inter
        ((isOpen_lt continuous_snd continuous_fst).inter
          (isOpen_lt continuous_fst continuous_const))).measurableSet
    refine Measurable.ite hset ?_ measurable_const
    exact ((ENNReal.continuous_ofReal.measurable.comp
      ((((continuous_modelSine K).comp continuous_fst).measurable.div
        ((continuous_modelSine K).comp continuous_snd).measurable).pow_const _)).mul
      (ENNReal.continuous_ofReal.measurable.comp (hA_cont.comp continuous_snd).measurable)).mul
      (ENNReal.continuous_ofReal.measurable.comp
        (((continuous_norm_mgradient hf).comp hγ_cont).comp continuous_snd).measurable)
  have hanti := antitoneOn_radialAreaDensity_div_modelSine_pow hdim hRic p hw
  have hstep_t : ∀ t ∈ Ioi (0 : ℝ),
      (if ENNReal.ofReal t < cutTime I M p w then
        ENNReal.ofReal (radialAreaDensity I M p w t) *
          ENNReal.ofReal |f p - f (riemannianExp I M p (t • w))| else 0) ≤
      ∫⁻ s in Ioi (0 : ℝ), K2 t s ∂volume := fun t ht0 ↦ by
    split_ifs with hcut_t
    · have htD : t < D := (ENNReal.ofReal_lt_ofReal_iff hD).mp
        (hcut_t.trans_le (cutTime_le_pi_div_sqrt hdim hK hRic p))
      calc ENNReal.ofReal (radialAreaDensity I M p w t) *
            ENNReal.ofReal |f p - f (riemannianExp I M p (t • w))|
          ≤ ENNReal.ofReal (radialAreaDensity I M p w t) *
              ∫⁻ s in Ioi (0 : ℝ), (if s < t then
                ENNReal.ofReal ‖mgradient I f (riemannianExp I M p (s • w))‖ else 0) ∂volume := by
            have := abs_sub_le_lintegral_mgradient_along_ray hw hf ht0.le; gcongr
        _ = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (radialAreaDensity I M p w t) *
              (if s < t then
                ENNReal.ofReal ‖mgradient I f (riemannianExp I M p (s • w))‖ else 0) ∂volume :=
            (lintegral_const_mul _ (Measurable.ite
              (isOpen_lt continuous_id continuous_const).measurableSet
              (ENNReal.continuous_ofReal.measurable.comp
                ((continuous_norm_mgradient hf).comp hγ_cont).measurable) measurable_const)).symm
        _ ≤ ∫⁻ s in Ioi (0 : ℝ), K2 t s ∂volume := by
            refine setLIntegral_mono' measurableSet_Ioi fun s (hs0 : 0 < s) ↦ ?_
            by_cases hst : s < t
            · have hcut_s : ENNReal.ofReal s < cutTime I M p w :=
                ((ENNReal.ofReal_lt_ofReal_iff ht0).mpr hst).trans hcut_t
              have hms_s : 0 < modelSine K s := modelSine_pos hs0 fun _ ↦ hst.trans htD
              have hms_t : 0 < modelSine K t := modelSine_pos ht0 fun _ ↦ htD
              have hbg := hanti ⟨hs0, hcut_s⟩ ⟨ht0, hcut_t⟩ hst.le
              dsimp only at hbg
              have hAt : radialAreaDensity I M p w t ≤
                  (modelSine K t / modelSine K s) ^ (d - 1) * radialAreaDensity I M p w s := by
                rw [div_le_div_iff₀ (pow_pos hms_t _) (pow_pos hms_s _)] at hbg
                rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hms_s _)]; linarith
              simp only [K2, hst, hcut_s, htD, and_self, ↓reduceIte]
              rw [← ENNReal.ofReal_mul (pow_nonneg (div_nonneg hms_t.le hms_s.le) _)]
              have := ENNReal.ofReal_le_ofReal hAt; gcongr
            · simp only [hst, ↓reduceIte, mul_zero]; exact bot_le
    · exact bot_le
  calc ∫⁻ t in Ioi (0 : ℝ), (if ENNReal.ofReal t < cutTime I M p w then
          ENNReal.ofReal (radialAreaDensity I M p w t) *
            ENNReal.ofReal |f p - f (riemannianExp I M p (t • w))| else 0) ∂volume
      ≤ ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), K2 t s ∂volume ∂volume :=
        setLIntegral_mono' measurableSet_Ioi hstep_t
    _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), K2 t s ∂volume ∂volume :=
        lintegral_lintegral_swap hK2_meas.aemeasurable
    _ ≤ ∫⁻ s in Ioi (0 : ℝ), (if ENNReal.ofReal s < cutTime I M p w then
          ENNReal.ofReal (radialAreaDensity I M p w s) *
            (ENNReal.ofReal (rieszKernelConst d K) *
              (ENNReal.ofReal (dist p (riemannianExp I M p (s • w)) ^ (1 - (d : ℝ))) *
                ENNReal.ofReal ‖mgradient I f (riemannianExp I M p (s • w))‖)) else 0) ∂volume := by
        refine setLIntegral_mono' measurableSet_Ioi fun s (hs0 : 0 < s) ↦ ?_
        by_cases hcut_s : ENNReal.ofReal s < cutTime I M p w
        · have hsD : s < D := (ENNReal.ofReal_lt_ofReal_iff hD).mp
            (hcut_s.trans_le (cutTime_le_pi_div_sqrt hdim hK hRic p))
          have hK2_s : ∀ t, K2 t s =
              (if s < t ∧ t < D then
                ENNReal.ofReal ((modelSine K t / modelSine K s) ^ (d - 1)) else 0) *
              (ENNReal.ofReal (radialAreaDensity I M p w s) *
                ENNReal.ofReal ‖mgradient I f (riemannianExp I M p (s • w))‖) := fun t ↦ by
            simp only [K2, hcut_s, true_and]; split_ifs <;> simp [mul_assoc]
          simp_rw [hK2_s]
          rw [lintegral_mul_const' _ _
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
          have hint_t : ∫⁻ t in Ioi (0 : ℝ), (if s < t ∧ t < D then
                ENNReal.ofReal ((modelSine K t / modelSine K s) ^ (d - 1)) else 0) ∂volume =
              ENNReal.ofReal (∫ t in s..D, (modelSine K t / modelSine K s) ^ (d - 1)) := by
            have hms_s : 0 < modelSine K s := modelSine_pos hs0 fun _ ↦ hsD
            have hcont_m : Continuous fun t : ℝ ↦ (modelSine K t / modelSine K s) ^ (d - 1) :=
              ((continuous_modelSine K).div_const _).pow _
            rw [intervalIntegral.integral_of_le hsD.le, ofReal_integral_eq_lintegral_ofReal
              (hcont_m.continuousOn.intervalIntegrable_of_Icc hsD.le).1
              (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
                pow_nonneg (div_nonneg (modelSine_nonneg_of_Icc hK hs0 ht.1.le ht.2) hms_s.le) _),
              ← restrict_Ioo_eq_restrict_Ioc, ← lintegral_indicator measurableSet_Ioo,
              ← lintegral_indicator measurableSet_Ioi]
            refine lintegral_congr fun t ↦ ?_
            by_cases hst : s < t
            · by_cases htD : t < D
              · simp [indicator_of_mem (show t ∈ Ioi 0 from hs0.trans hst), hst, htD]
              · simp [indicator_of_mem (show t ∈ Ioi 0 from hs0.trans hst), hst, htD]
            · by_cases ht0 : 0 < t
              · simp [indicator_of_mem (show t ∈ Ioi 0 from ht0), hst]
              · simp [indicator_of_notMem (fun h : t ∈ Ioo s D ↦ hst h.1),
                  indicator_of_notMem (fun h : t ∈ Ioi 0 ↦ ht0 h)]
          simp only [hcut_s, ↓reduceIte]
          rw [hint_t, dist_riemannianExp_smul_eq_of_lt_cutTime hw hs0 hcut_s]
          have hbound_s := ENNReal.ofReal_le_ofReal (modelSine_div_pow_integral_le hdim hK hs0 hsD)
          rw [ENNReal.ofReal_mul (rieszKernelConst_pos d hK).le] at hbound_s
          calc ENNReal.ofReal (∫ t in s..D, (modelSine K t / modelSine K s) ^ (d - 1)) *
                (ENNReal.ofReal (radialAreaDensity I M p w s) *
                  ENNReal.ofReal ‖mgradient I f (riemannianExp I M p (s • w))‖)
              ≤ (ENNReal.ofReal (rieszKernelConst d K) * ENNReal.ofReal (s ^ (1 - (d : ℝ)))) *
                  (ENNReal.ofReal (radialAreaDensity I M p w s) *
                    ENNReal.ofReal ‖mgradient I f (riemannianExp I M p (s • w))‖) := by gcongr
            _ = ENNReal.ofReal (radialAreaDensity I M p w s) *
                  (ENNReal.ofReal (rieszKernelConst d K) *
                    (ENNReal.ofReal (s ^ (1 - (d : ℝ))) *
                      ENNReal.ofReal ‖mgradient I f (riemannianExp I M p (s • w))‖)) := by ring
        · simp only [K2, hcut_s, false_and, ↓reduceIte, lintegral_zero, le_rfl]

/-- Uniform `L^q` bound (`q = 2d / (2d - 1)`) for the Riesz kernel `dist(p, ·)^(1 - d)` from
Bishop–Gromov area comparison (`𝒜_p(v, s) ≤ s_K(s)^(d-1) ≤ s^(d-1)`). -/
theorem lintegral_dist_rpow_le (hdim : 2 ≤ Module.finrank ℝ E) {K : ℝ} (hK : 0 < K)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w) (p : M) :
    let d := Module.finrank ℝ E
    let q := 2 * (d : ℝ) / (2 * (d : ℝ) - 1)
    ∫⁻ x, (ENNReal.ofReal (dist p x ^ (1 - (d : ℝ)))) ^ q ∂TauCeti.riemannianVolume I M ≤
      (ENNReal.ofReal (rieszLqBound d K)) ^ q := by
  intro d q
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdim
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have h2d : (0 : ℝ) < 2 * (d : ℝ) - 1 := by linarith
  have hq0 : 0 < q := div_pos (by linarith) h2d
  set D := Real.pi / Real.sqrt K
  have hD : 0 < D := div_pos Real.pi_pos (Real.sqrt_pos.mpr hK)
  set α := -((d : ℝ) - 1) / (2 * (d : ℝ) - 1)
  have hα1 : α + 1 = (d : ℝ) / (2 * (d : ℝ) - 1) := by
    dsimp only [α]; rw [div_add_one h2d.ne']; congr 1; ring
  have hα_gt : -1 < α := by
    have : 0 < α + 1 := by rw [hα1]; exact div_pos hd_pos h2d
    linarith
  have hrhs_eq : (ENNReal.ofReal (rieszLqBound d K)) ^ q =
      ENNReal.ofReal (unitSphereVolume d * (D ^ (α + 1) / (α + 1))) := by
    rw [ENNReal.ofReal_rpow_of_pos (rieszLqBound_pos hdim hK), rieszLqBound,
      ← Real.rpow_mul (mul_nonneg (unitSphereVolume_pos (by omega)).le
        (div_nonneg (Real.rpow_nonneg hD.le _) (div_pos hd_pos h2d).le)),
      show (2 * (d : ℝ) - 1) / (2 * (d : ℝ)) * q = 1 by
        dsimp only [q]; field_simp [h2d.ne', hd_pos.ne'], Real.rpow_one, hα1]
  rw [hrhs_eq]
  have hpow_pt : ∀ x : M, (ENNReal.ofReal (dist p x ^ (1 - (d : ℝ)))) ^ q =
      ENNReal.ofReal (dist p x ^ ((1 - (d : ℝ)) * q)) := fun x ↦ by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg dist_nonneg _) hq0.le,
      ← Real.rpow_mul dist_nonneg]
  simp_rw [hpow_pt]
  have hmeas : Measurable fun x : M ↦ ENNReal.ofReal (dist p x ^ ((1 - (d : ℝ)) * q)) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((continuous_const.dist continuous_id).measurable.pow_const _)
  rw [lintegral_riemannianVolume_eq_polar (I := I) (by omega) p hmeas]
  have hsph : (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ =
      ENNReal.ofReal (unitSphereVolume d) := by
    rw [Measure.toSphere_apply_univ, unitSphereVolume_eq, finrank_euclideanSpace_fin,
      ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal (measure_ball_lt_top.ne)]
  calc ∫⁻ v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∫⁻ s in Ioi (0 : ℝ), (if ENNReal.ofReal s <
            cutTime I M p (tangentEquivEuclidean (I := I) p v.1) then
          ENNReal.ofReal (radialAreaDensity I M p (tangentEquivEuclidean (I := I) p v.1) s) *
            ENNReal.ofReal (dist p (riemannianExp I M p
              (s • tangentEquivEuclidean (I := I) p v.1)) ^ ((1 - (d : ℝ)) * q)) else 0)
          ∂volume ∂volume.toSphere
      ≤ ∫⁻ _ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ENNReal.ofReal (D ^ (α + 1) / (α + 1)) ∂volume.toSphere := by
        refine lintegral_mono fun v ↦ ?_
        set w := tangentEquivEuclidean (I := I) p v.1
        have hw : ‖w‖ = 1 := by
          rw [show w = tangentEquivEuclidean (I := I) p v.1 from rfl,
            (tangentEquivEuclidean (I := I) p).norm_map, mem_sphere_zero_iff_norm.mp v.2]
        have hint_α : ∫⁻ s in Ioo (0 : ℝ) D, ENNReal.ofReal (s ^ α) ∂volume =
            ENNReal.ofReal (D ^ (α + 1) / (α + 1)) := by
          have hint1 : IntervalIntegrable (fun s : ℝ ↦ s ^ α) volume 0 D :=
            intervalIntegral.intervalIntegrable_rpow' hα_gt
          have hval : ∫ s in (0 : ℝ)..D, s ^ α = D ^ (α + 1) / (α + 1) := by
            rw [integral_rpow (Or.inl hα_gt), Real.zero_rpow (by linarith), sub_zero]
          rw [← hval, intervalIntegral.integral_of_le hD.le,
            ofReal_integral_eq_lintegral_ofReal hint1.1
              (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ Real.rpow_nonneg hs.1.le _),
            ← restrict_Ioo_eq_restrict_Ioc]
        rw [← hint_α, ← lintegral_indicator measurableSet_Ioo,
          ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_mono fun s ↦ ?_
        by_cases hs0 : 0 < s
        · simp only [indicator_of_mem (show s ∈ Ioi 0 from hs0)]
          split_ifs with hcut
          · have hsD : s < D := (ENNReal.ofReal_lt_ofReal_iff hD).mp
              (hcut.trans_le (cutTime_le_pi_div_sqrt hdim hK hRic p))
            rw [indicator_of_mem (show s ∈ Ioo 0 D from ⟨hs0, hsD⟩),
              dist_riemannianExp_smul_eq_of_lt_cutTime hw hs0 hcut,
              ← ENNReal.ofReal_mul (radialAreaDensity_nonneg p w hs0.le)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hA_le : radialAreaDensity I M p w s ≤ s ^ ((d : ℝ) - 1) := by
              have h1 := (radialAreaDensity_le_modelSine_pow hdim hRic p hw hs0 hcut).trans
                (pow_le_pow_left₀ (modelSine_pos hs0 fun _ ↦ hsD).le
                  (modelSine_le_self hK hs0.le) _)
              dsimp only [d]
              rwa [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ Module.finrank ℝ E),
                Nat.cast_one] at h1
            calc radialAreaDensity I M p w s * s ^ ((1 - (d : ℝ)) * q)
                ≤ s ^ ((d : ℝ) - 1) * s ^ ((1 - (d : ℝ)) * q) :=
                  mul_le_mul_of_nonneg_right hA_le (Real.rpow_nonneg hs0.le _)
              _ = s ^ α := by
                  rw [← Real.rpow_add hs0]
                  congr 1; dsimp only [α, q]
                  rw [mul_div_assoc', eq_div_iff h2d.ne', add_mul, div_mul_cancel₀ _ h2d.ne']; ring
          · exact bot_le
        · simp only [indicator_of_notMem (fun h : s ∈ Ioi 0 ↦ hs0 h)]; exact bot_le
    _ = ENNReal.ofReal (unitSphereVolume d * (D ^ (α + 1) / (α + 1))) := by
        rw [lintegral_const, hsph, mul_comm,
          ENNReal.ofReal_mul (unitSphereVolume_pos (by omega)).le]

/-- **Uniform `L² → L^{2β}` Sobolev inequality** (`β = d / (d - 1)`) on a compact boundaryless
smooth Riemannian manifold of dimension `d ≥ 2` with `Ric ≥ (d - 1) K g` (`K > 0`).
The constant `sobolevConst d K V` depends only on `d`, `K`, and `V = Vol(M)`. -/
theorem sobolev_inequality_of_ricci_ge (hdim : 2 ≤ Module.finrank ℝ E) {K : ℝ} (hK : 0 < K)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    [Nonempty M] {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) :
    let d := Module.finrank ℝ E
    let μ := TauCeti.riemannianVolume I M
    (∫ x, |f x| ^ (2 * ((d : ℝ) / ((d : ℝ) - 1))) ∂μ) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤
      sobolevConst d K (μ.real univ) *
        (∫ x, ‖mgradient I f x‖ ^ 2 ∂μ + ∫ x, (f x) ^ 2 ∂μ) := by
  intro d μ
  set V := μ.real univ
  have hV : 0 < V := riemannianVolume_univ_pos (I := I)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdim
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h2d : (0 : ℝ) < 2 * (d : ℝ) - 1 := by linarith
  set β := (d : ℝ) / ((d : ℝ) - 1)
  set r := 2 * β
  set q := 2 * (d : ℝ) / (2 * (d : ℝ) - 1)
  have hβ : 1 < β := (one_lt_div hd1).mpr (by linarith)
  have hr : 2 < r := by dsimp only [r]; linarith
  have hr0 : 0 < r := by linarith
  have hq : 1 < q := (one_lt_div h2d).mpr (by linarith)
  have hq2 : q < 2 := (div_lt_iff₀ h2d).mpr (by linarith)
  have hqr : 1 / q + 1 / 2 = 1 + 1 / r := by
    dsimp only [q, r, β]; field_simp [hd_pos.ne', hd1.ne', h2d.ne']; ring
  have h2r : 2 / r = ((d : ℝ) - 1) / (d : ℝ) := by
    dsimp only [r, β]; field_simp [hd_pos.ne', hd1.ne']
  set fbar := V⁻¹ * ∫ x, f x ∂μ
  let ker : M → M → ℝ≥0∞ := fun p x ↦ ENNReal.ofReal (dist p x ^ (1 - (d : ℝ)))
  have hker_m : Measurable (Function.uncurry ker) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((continuous_dist.measurable).pow_const _)
  have hrow : ∀ p, ∫⁻ x, ker p x ^ q ∂μ ≤ (ENNReal.ofReal (rieszLqBound d K)) ^ q :=
    fun p ↦ lintegral_dist_rpow_le hdim hK hRic p
  have hcol : ∀ x, ∫⁻ p, ker p x ^ q ∂μ ≤ (ENNReal.ofReal (rieszLqBound d K)) ^ q := fun x ↦ by
    simpa only [ker, dist_comm] using hrow x
  have hg_m : Measurable fun x : M ↦ ENNReal.ofReal ‖mgradient I f x‖ :=
    ENNReal.continuous_ofReal.measurable.comp (continuous_norm_mgradient hf).measurable
  have hyoung := lintegral_riesz_le_young hq hq2 hr hqr hker_m hrow hcol hg_m
  set C_g := rieszKernelConst d K / V * rieszLqBound d K
  have hC_g_nn : 0 ≤ C_g := mul_nonneg (div_nonneg (rieszKernelConst_pos d hK).le hV.le)
    (rieszLqBound_pos hdim hK).le
  have hsub_pt : ∀ p : M, ENNReal.ofReal |f p - fbar| ≤
      ENNReal.ofReal (rieszKernelConst d K / V) *
        ∫⁻ x, ker p x * ENNReal.ofReal ‖mgradient I f x‖ ∂μ := fun p ↦ by
    have hr_p := abs_sub_avg_le_riesz hdim hK hRic hf p
    dsimp only at hr_p
    rw [ENNReal.ofReal_mul hV.le] at hr_p
    calc ENNReal.ofReal |f p - fbar|
        = (ENNReal.ofReal V)⁻¹ * (ENNReal.ofReal V * ENNReal.ofReal |f p - fbar|) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hV).ne'
            ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal V)⁻¹ * (ENNReal.ofReal (rieszKernelConst d K) *
            ∫⁻ x, ker p x * ENNReal.ofReal ‖mgradient I f x‖ ∂μ) := by gcongr
      _ = ENNReal.ofReal (rieszKernelConst d K / V) *
            ∫⁻ x, ker p x * ENNReal.ofReal ‖mgradient I f x‖ ∂μ := by
          rw [← mul_assoc, ← ENNReal.ofReal_inv_of_pos hV,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hV.le), inv_mul_eq_div]
  have hint_sub : (∫⁻ p, ENNReal.ofReal |f p - fbar| ^ r ∂μ) ^ (1 / r) ≤
      ENNReal.ofReal C_g * (∫⁻ x, ENNReal.ofReal ‖mgradient I f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    have h1 : ∫⁻ p, ENNReal.ofReal |f p - fbar| ^ r ∂μ ≤
        ENNReal.ofReal (rieszKernelConst d K / V) ^ r *
          ∫⁻ p, (∫⁻ x, ker p x * ENNReal.ofReal ‖mgradient I f x‖ ∂μ) ^ r ∂μ := by
      rw [← lintegral_const_mul' _ _
        (ENNReal.rpow_lt_top_of_nonneg hr0.le ENNReal.ofReal_ne_top).ne]
      refine lintegral_mono fun p ↦ ?_
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
      exact ENNReal.rpow_le_rpow (hsub_pt p) hr0.le
    calc (∫⁻ p, ENNReal.ofReal |f p - fbar| ^ r ∂μ) ^ (1 / r)
        ≤ (ENNReal.ofReal (rieszKernelConst d K / V) ^ r *
            ∫⁻ p, (∫⁻ x, ker p x * ENNReal.ofReal ‖mgradient I f x‖ ∂μ) ^ r ∂μ) ^ (1 / r) :=
          ENNReal.rpow_le_rpow h1 (one_div_nonneg.mpr hr0.le)
      _ = ENNReal.ofReal (rieszKernelConst d K / V) *
            (∫⁻ p, (∫⁻ x, ker p x * ENNReal.ofReal ‖mgradient I f x‖ ∂μ) ^ r ∂μ) ^ (1 / r) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le), ← ENNReal.rpow_mul,
            mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
      _ ≤ ENNReal.ofReal (rieszKernelConst d K / V) *
            (ENNReal.ofReal (rieszLqBound d K) *
              (∫⁻ x, ENNReal.ofReal ‖mgradient I f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) := by gcongr
      _ = ENNReal.ofReal C_g *
            (∫⁻ x, ENNReal.ofReal ‖mgradient I f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (rieszKernelConst_pos d hK).le hV.le)]
  have hint_g_eq : ∫⁻ x, ENNReal.ofReal ‖mgradient I f x‖ ^ (2 : ℝ) ∂μ =
      ENNReal.ofReal (∫ x, ‖mgradient I f x‖ ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      ((continuous_norm_sq_mgradient hf).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
  have hint_sub_real : (∫ p, |f p - fbar| ^ r ∂μ) ^ (2 / r) ≤
      C_g ^ 2 * ∫ x, ‖mgradient I f x‖ ^ 2 ∂μ := by
    have hnn_g : 0 ≤ ∫ x, ‖mgradient I f x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hnn_s : 0 ≤ ∫ p, |f p - fbar| ^ r ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hsub_eq : ∫⁻ p, ENNReal.ofReal |f p - fbar| ^ r ∂μ =
        ENNReal.ofReal (∫ p, |f p - fbar| ^ r ∂μ) := by
      have hcont_sub : Continuous fun p : M ↦ |f p - fbar| ^ r :=
        ((hf.continuous.sub continuous_const).abs.rpow_const fun _ ↦ Or.inr hr0.le)
      rw [ofReal_integral_eq_lintegral_ofReal
        (hcont_sub.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      exact lintegral_congr fun p ↦ ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le
    rw [hsub_eq, hint_g_eq, ENNReal.ofReal_rpow_of_nonneg hnn_s (one_div_nonneg.mpr hr0.le),
      ENNReal.ofReal_rpow_of_nonneg hnn_g (by norm_num),
      ← ENNReal.ofReal_mul hC_g_nn] at hint_sub
    have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_g_nn (Real.rpow_nonneg hnn_g _))).mp
      hint_sub
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hnn_s _) hreal 2
    rw [mul_pow, ← Real.rpow_natCast (_ ^ (1 / r)), ← Real.rpow_mul hnn_s,
      ← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)), ← Real.rpow_mul hnn_g] at hsq
    simpa only [Nat.cast_ofNat, one_div_mul_eq_div, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      Real.rpow_one] using hsq
  have hfbar_sq : fbar ^ 2 ≤ V⁻¹ * ∫ x, (f x) ^ 2 ∂μ := by
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
      (Eventually.of_forall fun x ↦ abs_nonneg (f x)) (Eventually.of_forall fun _ ↦ zero_le_one)
      (hf.continuous.abs.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((continuous_const : Continuous fun _ : M ↦ (1 : ℝ)).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    have h1 : |∫ x, f x ∂μ| ≤ (∫ x, (f x) ^ 2 ∂μ) ^ (1 / 2 : ℝ) * V ^ (1 / 2 : ℝ) := by
      refine abs_integral_le_integral_abs.trans ?_
      simpa only [mul_one, Real.rpow_two, sq_abs, one_pow, integral_const, smul_eq_mul] using hcs
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow, ← Real.rpow_natCast ((∫ x, (f x) ^ 2 ∂μ) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _),
      ← Real.rpow_natCast (V ^ (1 / 2 : ℝ)), ← Real.rpow_mul hV.le] at hsq
    simp only [Nat.cast_ofNat, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one] at hsq
    calc fbar ^ 2 = V⁻¹ ^ 2 * (∫ x, f x ∂μ) ^ 2 := by dsimp only [fbar]; ring
      _ ≤ V⁻¹ ^ 2 * ((∫ x, (f x) ^ 2 ∂μ) * V) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = V⁻¹ * ∫ x, (f x) ^ 2 ∂μ := by field_simp [hV.ne']
  have hint_fbar : (∫ _ : M, |fbar| ^ r ∂μ) ^ (2 / r) ≤
      V ^ (-(1 : ℝ) / (d : ℝ)) * ∫ x, (f x) ^ 2 ∂μ := by
    rw [integral_const, smul_eq_mul, Real.mul_rpow hV.le (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), show r * (2 / r) = 2 by field_simp [hr0.ne'],
      Real.rpow_two, sq_abs]
    calc V ^ (2 / r) * fbar ^ 2 ≤ V ^ (2 / r) * (V⁻¹ * ∫ x, (f x) ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_left hfbar_sq (Real.rpow_nonneg hV.le _)
      _ = V ^ (-(1 : ℝ) / (d : ℝ)) * ∫ x, (f x) ^ 2 ∂μ := by
          rw [← mul_assoc, ← Real.rpow_neg_one V, ← Real.rpow_add hV,
            show 2 / r + -1 = -(1 : ℝ) / (d : ℝ) by rw [h2r]; field_simp [hd_pos.ne']; ring]
  have hpt_f : ∀ x : M, |f x| ^ r ≤ 2 ^ r * (|f x - fbar| ^ r + |fbar| ^ r) := fun x ↦ by
    have htri : |f x| ≤ 2 * max |f x - fbar| |fbar| := by
      have := abs_add_le (f x - fbar) fbar; rw [sub_add_cancel] at this
      linarith [le_max_left |f x - fbar| |fbar|, le_max_right |f x - fbar| |fbar|]
    calc |f x| ^ r ≤ (2 * max |f x - fbar| |fbar|) ^ r :=
          Real.rpow_le_rpow (abs_nonneg _) htri hr0.le
      _ = 2 ^ r * (max |f x - fbar| |fbar|) ^ r :=
          Real.mul_rpow zero_le_two (le_max_of_le_right (abs_nonneg _))
      _ ≤ 2 ^ r * (|f x - fbar| ^ r + |fbar| ^ r) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _)
          rcases le_total |f x - fbar| |fbar| with hle | hle
          · rw [max_eq_right hle]; linarith [Real.rpow_nonneg (abs_nonneg (f x - fbar)) r]
          · rw [max_eq_left hle]; linarith [Real.rpow_nonneg (abs_nonneg fbar) r]
  have hint_tot : ∫ x, |f x| ^ r ∂μ ≤
      2 ^ r * (∫ x, |f x - fbar| ^ r ∂μ + ∫ _ : M, |fbar| ^ r ∂μ) := by
    have hi1 : Integrable (fun x ↦ |f x| ^ r) μ :=
      (hf.continuous.abs.rpow_const (fun _ ↦ Or.inr hr0.le)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun x ↦ |f x - fbar| ^ r) μ :=
      ((hf.continuous.sub continuous_const).abs.rpow_const
        (fun _ ↦ Or.inr hr0.le)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi3 : Integrable (fun _ : M ↦ |fbar| ^ r) μ := integrable_const _
    calc ∫ x, |f x| ^ r ∂μ
        ≤ ∫ x, 2 ^ r * (|f x - fbar| ^ r + |fbar| ^ r) ∂μ :=
          integral_mono hi1 ((hi2.add hi3).const_mul _) hpt_f
      _ = 2 ^ r * (∫ x, |f x - fbar| ^ r ∂μ + ∫ _ : M, |fbar| ^ r ∂μ) := by
          rw [integral_const_mul, integral_add hi2 hi3]
  have h2r_pos : 0 < 2 / r := div_pos two_pos hr0
  have h2r_le1 : 2 / r ≤ 1 := (div_le_one hr0).mpr hr.le
  set I₁ := ∫ x, |f x - fbar| ^ r ∂μ
  set I₂ := ∫ _ : M, |fbar| ^ r ∂μ
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hI₂ : 0 ≤ I₂ := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hadd_rpow : (I₁ + I₂) ^ (2 / r) ≤ 2 * (I₁ ^ (2 / r) + I₂ ^ (2 / r)) := by
    have h2le : (2 : ℝ) ^ (2 / r) ≤ 2 := by
      calc (2 : ℝ) ^ (2 / r) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two h2r_le1
        _ = 2 := Real.rpow_one 2
    calc (I₁ + I₂) ^ (2 / r) ≤ (2 * max I₁ I₂) ^ (2 / r) :=
          Real.rpow_le_rpow (add_nonneg hI₁ hI₂)
            (by linarith [le_max_left I₁ I₂, le_max_right I₁ I₂]) h2r_pos.le
      _ = 2 ^ (2 / r) * (max I₁ I₂) ^ (2 / r) :=
          Real.mul_rpow zero_le_two (le_max_of_le_left hI₁)
      _ ≤ 2 * (I₁ ^ (2 / r) + I₂ ^ (2 / r)) := by
          refine mul_le_mul h2le ?_ (Real.rpow_nonneg (le_max_of_le_left hI₁) _) zero_le_two
          rcases le_total I₁ I₂ with hle | hle
          · rw [max_eq_right hle]; linarith [Real.rpow_nonneg hI₁ (2 / r)]
          · rw [max_eq_left hle]; linarith [Real.rpow_nonneg hI₂ (2 / r)]
  rw [← h2r]
  calc (∫ x, |f x| ^ r ∂μ) ^ (2 / r)
      ≤ (2 ^ r * (I₁ + I₂)) ^ (2 / r) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          hint_tot h2r_pos.le
    _ = 4 * (I₁ + I₂) ^ (2 / r) := by
        rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (add_nonneg hI₁ hI₂),
          ← Real.rpow_mul zero_le_two, show r * (2 / r) = 2 by field_simp [hr0.ne'],
          Real.rpow_two]; norm_num
    _ ≤ 8 * (I₁ ^ (2 / r) + I₂ ^ (2 / r)) := by linarith
    _ ≤ 8 * (C_g ^ 2 * ∫ x, ‖mgradient I f x‖ ^ 2 ∂μ +
          V ^ (-(1 : ℝ) / (d : ℝ)) * ∫ x, (f x) ^ 2 ∂μ) := by
        linarith [hint_sub_real, hint_fbar]
    _ ≤ sobolevConst d K V * (∫ x, ‖mgradient I f x‖ ^ 2 ∂μ + ∫ x, (f x) ^ 2 ∂μ) := by
        rw [sobolevConst, mul_assoc, mul_add]
        have hg_nn : 0 ≤ ∫ x, ‖mgradient I f x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
        have hf_nn : 0 ≤ ∫ x, (f x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
        have h1 := mul_le_mul_of_nonneg_right
          (le_max_left (C_g ^ 2) (V ^ (-(1 : ℝ) / (d : ℝ)))) hg_nn
        have h2 := mul_le_mul_of_nonneg_right
          (le_max_right (C_g ^ 2) (V ^ (-(1 : ℝ) / (d : ℝ)))) hf_nn
        linarith

/-- Existential wrapper around `sobolev_inequality_of_ricci_ge`. -/
theorem exists_sobolev_const_of_ricci_ge (hdim : 2 ≤ Module.finrank ℝ E) {K : ℝ} (hK : 0 < K)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w) [Nonempty M] :
    ∃ C_S > 0, ∀ {f : M → ℝ}, ContMDiff I 𝓘(ℝ) 1 f →
      let d := Module.finrank ℝ E
      let μ := TauCeti.riemannianVolume I M
      (∫ x, |f x| ^ (2 * ((d : ℝ) / ((d : ℝ) - 1))) ∂μ) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤
        C_S * (∫ x, ‖mgradient I f x‖ ^ 2 ∂μ + ∫ x, (f x) ^ 2 ∂μ) :=
  ⟨sobolevConst (Module.finrank ℝ E) K ((TauCeti.riemannianVolume I M).real univ),
    sobolevConst_pos _ _ (riemannianVolume_univ_pos (I := I)),
    fun hf ↦ sobolev_inequality_of_ricci_ge hdim hK hRic hf⟩

end UniformSobolev

end TauCeti.Manifold
