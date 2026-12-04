/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Vertical-Strip Stirling Bounds for Gamma Factors

This file establishes uniform vertical-strip asymptotics for `Complex.Gamma`, Deligne's real
archimedean factor `Complex.Gammaℝ`, the complex archimedean factor `(2 * π) ^ (-s) * Γ(s)`,
and finite products of their functional-equation ratios. These bounds supply the Stirling estimate
for the archimedean factor ratio `W(s, χ)` appearing in the functional equation of Hecke
L-functions on vertical strips.

## Main declarations

* `IdelicZeta.abs_log_norm_Gamma_sub_vertical_le`: uniform vertical-strip estimate
  for `log ‖Γ(z)‖ - ((re z - 1 / 2) * log |im z| - (π / 2) * |im z|)`.
* `IdelicZeta.norm_Gamma_vertical_bounds`: upper and lower norm bounds for `Γ(z)`
  on vertical strips `A ≤ re z ≤ B`, `|im z| ≥ T₀`.
* `IdelicZeta.norm_Gamma_ratio_vertical_le`: vertical-strip bound for
  `‖Γ(1 - s - I * τ + c) / Γ(s + I * τ + c)‖`.
* `IdelicZeta.norm_Gammaℝ_ratio_vertical_le`: vertical-strip bound for
  `‖Γ_ℝ(1 - s - I * τ + c) / Γ_ℝ(s + I * τ + c)‖`.
* `IdelicZeta.norm_complexArchFactor_ratio_vertical_le`: vertical-strip bound for
  the ratio of `(2 * π) ^ (-z) * Γ(z)` at `1 - s - I * τ + c` and `s + I * τ + c`.
* `IdelicZeta.norm_archGammaProd_ratio_vertical_le`: vertical-strip bound for finite
  products of real and complex archimedean Gamma-factor ratios.

## Source correspondence

Stirling vertical-strip asymptotics for archimedean Gamma factors of Hecke `L`-functions.
-/

public noncomputable section

open Complex Real

namespace IdelicZeta

private lemma abs_im_le_norm_le_two_mul_abs_im {z : ℂ} (hre : |z.re| ≤ |z.im|) :
    |z.im| ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * |z.im| := by
  refine ⟨Complex.abs_im_le_norm z, ?_⟩
  calc
    ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ |z.im| + |z.im| := by linarith
    _ = 2 * |z.im| := by ring

private lemma abs_arg_le_three_pi_div_four {z : ℂ} (him : 0 < |z.im|)
    (hre : |z.re| ≤ |z.im| / 2) : |z.arg| ≤ 3 * Real.pi / 4 := by
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at him
  have hnorm_ge : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  have hnorm_pos : 0 < ‖z‖ := lt_of_lt_of_le him hnorm_ge
  have hcos_ge : -1 / 2 ≤ Real.cos |z.arg| := by
    rw [Real.cos_abs, Complex.cos_arg hz0]
    have h1 : -(|z.im| / 2) ≤ z.re := by linarith [(abs_le.mp hre).1]
    have h2 : -(‖z‖ / 2) ≤ z.re := by linarith
    rw [le_div_iff₀ hnorm_pos]
    linarith
  have hcos_gt : Real.cos (3 * Real.pi / 4) < -1 / 2 := by
    have hval : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      have h1 : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
      rw [h1, Real.cos_pi_sub, Real.cos_pi_div_four]
    rw [hval]
    have hsq : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  by_contra hlt
  push Not at hlt
  have hle : Real.cos |z.arg| < Real.cos (3 * Real.pi / 4) :=
    Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨abs_nonneg _, Complex.abs_arg_le_pi z⟩ hlt
  linarith

private lemma im_mul_arg_eq_abs_im_mul_abs_arg (z : ℂ) :
    z.im * z.arg = |z.im| * |z.arg| := by
  rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
  · have harg : z.arg < 0 := Complex.arg_neg_iff.mpr hneg
    rw [abs_of_neg hneg, abs_of_neg harg, neg_mul_neg]
  · simp [hzero]
  · have harg : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr hpos.le
    rw [abs_of_pos hpos, abs_of_nonneg harg]

private lemma abs_im_mul_arg_sub_pi_div_two_mul_abs_im_le {z : ℂ} (him : 0 < |z.im|) :
    |z.im * z.arg - Real.pi / 2 * (|z.im|)| ≤ Real.pi / 2 * |z.re| := by
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at him
  have hnorm_ge : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  have hnorm_pos : 0 < ‖z‖ := lt_of_lt_of_le him hnorm_ge
  have harg_le : |z.arg| ≤ Real.pi := Complex.abs_arg_le_pi z
  have hdiff_le : |Real.pi / 2 - (|z.arg|)| ≤ Real.pi / 2 := by
    rw [abs_le]
    constructor <;> linarith [abs_nonneg z.arg]
  have hsin_eq : |Real.sin (Real.pi / 2 - |z.arg|)| = |z.re| / ‖z‖ := by
    rw [Real.sin_pi_div_two_sub, Real.cos_abs, Complex.cos_arg hz0, abs_div,
      abs_of_pos hnorm_pos]
  have hjordan : 2 / Real.pi * |Real.pi / 2 - (|z.arg|)| ≤ |z.re| / ‖z‖ := by
    rw [← hsin_eq]
    exact Real.mul_abs_le_abs_sin hdiff_le
  have hangle : |Real.pi / 2 - (|z.arg|)| ≤ Real.pi / 2 * (|z.re| / ‖z‖) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hmul := mul_le_mul_of_nonneg_left hjordan (by positivity : 0 ≤ Real.pi / 2)
    have hsimp : Real.pi / 2 * (2 / Real.pi * |Real.pi / 2 - (|z.arg|)|) =
        |Real.pi / 2 - (|z.arg|)| := by
      field_simp [hpi.ne']
    rwa [hsimp] at hmul
  rw [im_mul_arg_eq_abs_im_mul_abs_arg]
  calc
    |(|z.im|) * |z.arg| - Real.pi / 2 * (|z.im|)|
        = |z.im| * |Real.pi / 2 - (|z.arg|)| := by
          rw [show |z.im| * |z.arg| - Real.pi / 2 * |z.im| =
            -(|z.im| * (Real.pi / 2 - |z.arg|)) by ring, abs_neg, abs_mul,
            abs_of_pos him]
    _ ≤ |z.im| * (Real.pi / 2 * (|z.re| / ‖z‖)) := by gcongr
    _ = Real.pi / 2 * |z.re| * (|z.im| / ‖z‖) := by ring
    _ ≤ Real.pi / 2 * |z.re| * 1 := by
          gcongr
          exact (div_le_one hnorm_pos).mpr hnorm_ge
    _ = Real.pi / 2 * |z.re| := mul_one _

/-- Uniform vertical-strip Stirling estimate for `log ‖Γ(z)‖`: on any strip `A ≤ re z ≤ B` with
`|im z| ≥ T₀`, `log ‖Γ(z)‖` agrees with `(re z - 1 / 2) * log |im z| - (π / 2) * |im z|` up to
a uniformly bounded constant. -/
theorem abs_log_norm_Gamma_sub_vertical_le {A B : ℝ} (hAB : A ≤ B) :
    ∃ C > (0 : ℝ), ∃ T₀ ≥ (2 : ℝ), ∀ z : ℂ, A ≤ z.re → z.re ≤ B → T₀ ≤ |z.im| →
      |Real.log ‖Complex.Gamma z‖ -
        ((z.re - 1 / 2) * Real.log |z.im| - (Real.pi / 2) * |z.im|)| ≤ C := by
  have hBA : 0 ≤ B - A := sub_nonneg.mpr hAB
  let M : ℝ := |A| + (B - A) + 1
  have hM_pos : 0 < M := by dsimp [M]; linarith [abs_nonneg A]
  let K : ℝ := 2 / (1 - Real.cos (Real.pi / 4)) ^ 3
  have hcos_lt : Real.cos (Real.pi / 4) < 1 := by
    rw [Real.cos_pi_div_four]
    have hsq : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hK_pos : 0 < K := by
    dsimp [K]
    exact div_pos two_pos (pow_pos (sub_pos.mpr hcos_lt) 3)
  let C : ℝ := K + (M + 1 / 2) * Real.log 2 + Real.pi / 2 * M + M + |Real.log (2 * Real.pi) / 2|
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : 0 < C := by
    dsimp [C]
    have h1 : 0 ≤ (M + 1 / 2) * Real.log 2 := by positivity
    have h2 : 0 ≤ Real.pi / 2 * M := by positivity
    have h3 : 0 ≤ |Real.log (2 * Real.pi) / 2| := abs_nonneg _
    linarith
  refine ⟨C, hC_pos, max 2 (2 * M), le_max_left _ _, fun z hAz hzB hTz ↦ ?_⟩
  have hzre : |z.re| ≤ M := by
    rw [abs_le]
    dsimp [M]
    constructor <;> linarith [neg_abs_le A, le_abs_self A]
  have him_ge_two : 2 ≤ |z.im| := (le_max_left 2 (2 * M)).trans hTz
  have him_ge_2M : 2 * M ≤ |z.im| := (le_max_right 2 (2 * M)).trans hTz
  have him_pos : 0 < |z.im| := by linarith
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at him_pos
  have hre_half : |z.re| ≤ |z.im| / 2 := by linarith
  have hnorm_bounds := abs_im_le_norm_le_two_mul_abs_im (by linarith : |z.re| ≤ |z.im|)
  have hnorm_ge_one : 1 ≤ ‖z‖ := by linarith [hnorm_bounds.1]
  have hnorm_pos : 0 < ‖z‖ := by linarith
  have harg : |z.arg| ≤ Real.pi - Real.pi / 4 := by
    have h := abs_arg_le_three_pi_div_four him_pos hre_half
    linarith
  have hstirling := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := z) (δ := Real.pi / 4)
    (by positivity) (by linarith [Real.pi_pos]) harg hz0
  have hstirling_le : 2 / ((1 - Real.cos (Real.pi / 4)) ^ 3 * ‖z‖) ≤ K := by
    rw [← div_div]
    exact div_le_self hK_pos.le hnorm_ge_one
  have hE1 : |Real.log ‖Complex.Gamma z‖ -
      ((z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re + Real.log (2 * Real.pi) / 2)| ≤ K :=
    hstirling.trans hstirling_le
  have hlog_diff_nonneg : 0 ≤ Real.log ‖z‖ - Real.log |z.im| :=
    sub_nonneg.mpr (Real.log_le_log him_pos hnorm_bounds.1)
  have hlog_diff_le : Real.log ‖z‖ - Real.log |z.im| ≤ Real.log 2 := by
    rw [← Real.log_div hnorm_pos.ne' him_pos.ne']
    exact Real.log_le_log (div_pos hnorm_pos him_pos) ((div_le_iff₀ him_pos).mpr hnorm_bounds.2)
  have hE2 : |(z.re - 1 / 2) * (Real.log ‖z‖ - Real.log |z.im|)| ≤
      (M + 1 / 2) * Real.log 2 := by
    rw [abs_mul, abs_of_nonneg hlog_diff_nonneg]
    have habs_re : |z.re - 1 / 2| ≤ M + 1 / 2 := by
      calc
        |z.re - 1 / 2| ≤ |z.re| + |1 / 2| := abs_sub _ _
        _ = |z.re| + 1 / 2 := by norm_num
        _ ≤ M + 1 / 2 := by linarith
    exact mul_le_mul habs_re hlog_diff_le hlog_diff_nonneg (by positivity)
  have hE3 : |z.im * z.arg - Real.pi / 2 * (|z.im|)| ≤ Real.pi / 2 * M :=
    (abs_im_mul_arg_sub_pi_div_two_mul_abs_im_le him_pos).trans
      (mul_le_mul_of_nonneg_left hzre (by positivity))
  have hdecomp : Real.log ‖Complex.Gamma z‖ -
      ((z.re - 1 / 2) * Real.log |z.im| - Real.pi / 2 * |z.im|) =
      (Real.log ‖Complex.Gamma z‖ -
        ((z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re + Real.log (2 * Real.pi) / 2)) +
      (z.re - 1 / 2) * (Real.log ‖z‖ - Real.log |z.im|) -
      (z.im * z.arg - Real.pi / 2 * |z.im|) - z.re + Real.log (2 * Real.pi) / 2 := by
    ring
  rw [hdecomp]
  have htri : ∀ a b c d e : ℝ, |a + b - c - d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
    intro a b c d e
    have h1 := abs_add_le (a + b - c - d) e
    have h2 := abs_sub (a + b - c) d
    have h3 := abs_sub (a + b) c
    have h4 := abs_add_le a b
    linarith
  refine (htri _ _ _ _ _).trans ?_
  dsimp [C]
  linarith

/-- Upper and lower vertical-strip Stirling norm bounds for `Complex.Gamma z`: on any vertical
strip `A ≤ re z ≤ B` with `|im z| ≥ T₀`, `‖Γ(z)‖` is comparable to
`|im z| ^ (re z - 1 / 2) * exp (-(π / 2) * |im z|)` up to positive strip-dependent constants. -/
theorem norm_Gamma_vertical_bounds {A B : ℝ} (hAB : A ≤ B) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ T₀ ≥ (2 : ℝ),
      ∀ z : ℂ, A ≤ z.re → z.re ≤ B → T₀ ≤ |z.im| →
        C₁ * |z.im| ^ (z.re - 1 / 2) * Real.exp (-(Real.pi / 2) * |z.im|) ≤ ‖Complex.Gamma z‖ ∧
        ‖Complex.Gamma z‖ ≤
          C₂ * |z.im| ^ (z.re - 1 / 2) * Real.exp (-(Real.pi / 2) * |z.im|) := by
  obtain ⟨C, hC_pos, T₀, hT₀, hlog⟩ := abs_log_norm_Gamma_sub_vertical_le hAB
  refine ⟨Real.exp (-C), Real.exp_pos _, Real.exp C, Real.exp_pos _, T₀, hT₀,
    fun z hAz hzB hTz ↦ ?_⟩
  have him_pos : 0 < |z.im| := by linarith
  have hGamma_ne : Complex.Gamma z ≠ 0 := by
    intro hzero
    obtain ⟨n, hn⟩ := (Complex.Gamma_eq_zero_iff z).mp hzero
    have him0 : z.im = 0 := by
      rw [hn]
      simp
    simp [him0] at him_pos
  have hnorm_pos : 0 < ‖Complex.Gamma z‖ := norm_pos_iff.mpr hGamma_ne
  have hmain : Real.exp ((z.re - 1 / 2) * Real.log |z.im| - (Real.pi / 2) * |z.im|) =
      |z.im| ^ (z.re - 1 / 2) * Real.exp (-(Real.pi / 2) * |z.im|) := by
    rw [sub_eq_add_neg, Real.exp_add, mul_comm (z.re - 1 / 2),
      ← Real.rpow_def_of_pos him_pos, neg_mul]
  have habs := abs_le.mp (hlog z hAz hzB hTz)
  constructor
  · have h1 : -C + ((z.re - 1 / 2) * Real.log |z.im| - (Real.pi / 2) * |z.im|) ≤
        Real.log ‖Complex.Gamma z‖ := by linarith [habs.1]
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log hnorm_pos, Real.exp_add, hmain, ← mul_assoc] at h2
    exact h2
  · have h1 : Real.log ‖Complex.Gamma z‖ ≤
        C + ((z.re - 1 / 2) * Real.log |z.im| - (Real.pi / 2) * |z.im|) := by linarith [habs.2]
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log hnorm_pos, Real.exp_add, hmain, ← mul_assoc] at h2
    exact h2

private lemma rpow_abs_add_le_const_mul {α β τ : ℝ} (hαβ : α ≤ β) :
    ∃ K > (0 : ℝ), ∀ t a : ℝ, α ≤ a → a ≤ β → 2 * |τ| + 2 ≤ |t| →
      |t + τ| ^ a ≤ K * |t| ^ a := by
  have hβα : 0 ≤ β - α := sub_nonneg.mpr hαβ
  let M : ℝ := |α| + (β - α)
  have hM_nonneg : 0 ≤ M := by dsimp [M]; linarith [abs_nonneg α]
  refine ⟨(2 : ℝ) ^ M, by positivity, fun t a hαa haβ ht ↦ ?_⟩
  have ht_pos : 0 < |t| := by linarith [abs_nonneg τ]
  have hhalf : |t| / 2 ≤ |t + τ| := by
    have h1 : |t| - |τ| ≤ |t + τ| := by
      have := abs_sub_abs_le_abs_sub t (-τ)
      simpa [sub_neg_eq_add] using this
    linarith
  have hupper : |t + τ| ≤ 2 * |t| := by
    calc
      |t + τ| ≤ |t| + |τ| := abs_add_le t τ
      _ ≤ 2 * |t| := by linarith [abs_nonneg τ]
  have hpos : 0 < |t + τ| := by linarith
  have hratio_ge : (2 : ℝ)⁻¹ ≤ |t + τ| / |t| := by
    rw [le_div_iff₀ ht_pos]
    linarith
  have hratio_le : |t + τ| / |t| ≤ 2 := (div_le_iff₀ ht_pos).mpr hupper
  have hratio_pos : 0 < |t + τ| / |t| := div_pos hpos ht_pos
  have ha_abs : |a| ≤ M := by
    rw [abs_le]
    dsimp [M]
    constructor <;> linarith [neg_abs_le α, le_abs_self α]
  have hrpow : (|t + τ| / |t|) ^ a ≤ (2 : ℝ) ^ M := by
    rcases le_total 0 a with ha0 | ha0
    · calc
        (|t + τ| / |t|) ^ a ≤ (2 : ℝ) ^ a :=
          Real.rpow_le_rpow hratio_pos.le hratio_le ha0
        _ ≤ (2 : ℝ) ^ M :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [(abs_le.mp ha_abs).2])
    · have hinv : (|t + τ| / |t|) ^ a = ((|t + τ| / |t|)⁻¹) ^ (-a) := by
        rw [Real.inv_rpow hratio_pos.le, ← Real.rpow_neg hratio_pos.le, neg_neg]
      rw [hinv]
      have hinv_le : (|t + τ| / |t|)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hratio_pos two_pos]
        exact hratio_ge
      calc
        ((|t + τ| / |t|)⁻¹) ^ (-a) ≤ (2 : ℝ) ^ (-a) :=
          Real.rpow_le_rpow (inv_nonneg.mpr hratio_pos.le) hinv_le (neg_nonneg.mpr ha0)
        _ ≤ (2 : ℝ) ^ M :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [(abs_le.mp ha_abs).1])
  calc
    |t + τ| ^ a = (|t + τ| / |t|) ^ a * |t| ^ a := by
      rw [← Real.mul_rpow hratio_pos.le ht_pos.le, div_mul_cancel₀ _ ht_pos.ne']
    _ ≤ (2 : ℝ) ^ M * |t| ^ a :=
      mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg ht_pos.le a)

private lemma norm_Gamma_scaled_ratio_vertical_le {r α β τ c : ℝ} (hr : 0 < r) (hαβ : α ≤ β) :
    ∃ C > (0 : ℝ), ∃ T₀ ≥ (2 : ℝ), ∀ s : ℂ, α ≤ s.re → s.re ≤ β → T₀ ≤ |s.im| →
      ‖Complex.Gamma ((r : ℂ) * (1 - s - Complex.I * τ + c)) /
        Complex.Gamma ((r : ℂ) * (s + Complex.I * τ + c))‖ ≤
        C * |s.im| ^ (r * (1 - 2 * s.re)) := by
  have hA1 : r * (1 - β + c) ≤ r * (1 - α + c) := by nlinarith
  have hA2 : r * (α + c) ≤ r * (β + c) := by nlinarith
  obtain ⟨_, _, C₂, hC₂_pos, T₁, hT₁, hupper⟩ := norm_Gamma_vertical_bounds hA1
  obtain ⟨C₁, hC₁_pos, _, _, T₂, hT₂, hlower⟩ := norm_Gamma_vertical_bounds hA2
  have hexp_le : r * (1 - 2 * β) ≤ r * (1 - 2 * α) := by nlinarith
  obtain ⟨K, hK_pos, hshift⟩ := rpow_abs_add_le_const_mul (τ := τ) hexp_le
  let Kr : ℝ := max (r ^ (r * (1 - 2 * β))) (r ^ (r * (1 - 2 * α)))
  have hKr_pos : 0 < Kr :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hr _) (le_max_left _ _)
  let T₀ : ℝ := max (max T₁ T₂ / r + |τ|) (2 * |τ| + 2)
  have hT₀_ge : 2 ≤ T₀ := le_trans (by linarith [abs_nonneg τ]) (le_max_right _ _)
  refine ⟨C₂ / C₁ * Kr * K, by positivity, T₀, hT₀_ge, fun s hαs hsβ hTs ↦ ?_⟩
  let z₁ : ℂ := (r : ℂ) * (1 - s - Complex.I * τ + c)
  let z₂ : ℂ := (r : ℂ) * (s + Complex.I * τ + c)
  have hz₁_re : z₁.re = r * (1 - s.re + c) := by simp [z₁]
  have hz₂_re : z₂.re = r * (s.re + c) := by simp [z₂]
  have hz₁_im : z₁.im = -(r * (s.im + τ)) := by
    simp [z₁]
    ring
  have hz₂_im : z₂.im = r * (s.im + τ) := by simp [z₂]
  have h_abs_im : |z₁.im| = r * |s.im + τ| := by
    rw [hz₁_im, abs_neg, abs_mul, abs_of_pos hr]
  have h_abs_im₂ : |z₂.im| = r * |s.im + τ| := by
    rw [hz₂_im, abs_mul, abs_of_pos hr]
  have hT_add : max T₁ T₂ / r + |τ| ≤ |s.im| := (le_max_left _ _).trans hTs
  have hT_shift : 2 * |τ| + 2 ≤ |s.im| := (le_max_right _ _).trans hTs
  have h_ge_max : max T₁ T₂ ≤ r * |s.im + τ| := by
    have htri : |s.im| - |τ| ≤ |s.im + τ| := by
      have := abs_sub_abs_le_abs_sub s.im (-τ)
      simpa [sub_neg_eq_add] using this
    have hdiv : max T₁ T₂ / r ≤ |s.im + τ| := by linarith
    have hmul := mul_le_mul_of_nonneg_left hdiv hr.le
    rwa [mul_div_cancel₀ _ hr.ne'] at hmul
  have hz₁_T : T₁ ≤ |z₁.im| := by rw [h_abs_im]; exact (le_max_left _ _).trans h_ge_max
  have hz₂_T : T₂ ≤ |z₂.im| := by rw [h_abs_im₂]; exact (le_max_right _ _).trans h_ge_max
  have hz₁_lo : r * (1 - β + c) ≤ z₁.re := by
    rw [hz₁_re]
    exact mul_le_mul_of_nonneg_left (by linarith) hr.le
  have hz₁_hi : z₁.re ≤ r * (1 - α + c) := by
    rw [hz₁_re]
    exact mul_le_mul_of_nonneg_left (by linarith) hr.le
  have hz₂_lo : r * (α + c) ≤ z₂.re := by
    rw [hz₂_re]
    exact mul_le_mul_of_nonneg_left (by linarith) hr.le
  have hz₂_hi : z₂.re ≤ r * (β + c) := by
    rw [hz₂_re]
    exact mul_le_mul_of_nonneg_left (by linarith) hr.le
  have hub := (hupper z₁ hz₁_lo hz₁_hi hz₁_T).2
  have hlb := (hlower z₂ hz₂_lo hz₂_hi hz₂_T).1
  rw [hz₁_re, h_abs_im] at hub
  rw [hz₂_re, h_abs_im₂] at hlb
  have him_pos : 0 < r * |s.im + τ| := by linarith [le_max_left T₁ T₂, hT₁]
  have hden_pos : 0 < C₁ * (r * |s.im + τ|) ^ (r * (s.re + c) - 1 / 2) *
      Real.exp (-(Real.pi / 2) * (r * |s.im + τ|)) := by positivity
  have hdiv : ‖Complex.Gamma z₁ / Complex.Gamma z₂‖ ≤
      (C₂ * (r * |s.im + τ|) ^ (r * (1 - s.re + c) - 1 / 2) *
        Real.exp (-(Real.pi / 2) * (r * |s.im + τ|))) /
      (C₁ * (r * |s.im + τ|) ^ (r * (s.re + c) - 1 / 2) *
        Real.exp (-(Real.pi / 2) * (r * |s.im + τ|))) := by
    rw [norm_div]
    exact div_le_div₀ (by positivity) hub hden_pos hlb
  have hexp_ne : Real.exp (-(Real.pi / 2) * (r * |s.im + τ|)) ≠ 0 := (Real.exp_pos _).ne'
  have hcancel :
      (C₂ * (r * |s.im + τ|) ^ (r * (1 - s.re + c) - 1 / 2) *
        Real.exp (-(Real.pi / 2) * (r * |s.im + τ|))) /
      (C₁ * (r * |s.im + τ|) ^ (r * (s.re + c) - 1 / 2) *
        Real.exp (-(Real.pi / 2) * (r * |s.im + τ|))) =
      C₂ / C₁ * (r * |s.im + τ|) ^ (r * (1 - 2 * s.re)) := by
    rw [mul_div_mul_right _ _ hexp_ne, mul_div_mul_comm, ← Real.rpow_sub him_pos]
    congr 2
    ring
  rw [hcancel] at hdiv
  have hexp_lo : r * (1 - 2 * β) ≤ r * (1 - 2 * s.re) :=
    mul_le_mul_of_nonneg_left (by linarith) hr.le
  have hexp_hi : r * (1 - 2 * s.re) ≤ r * (1 - 2 * α) :=
    mul_le_mul_of_nonneg_left (by linarith) hr.le
  have hr_pow_le : r ^ (r * (1 - 2 * s.re)) ≤ Kr := by
    rcases le_total 1 r with hr1 | hr1
    · exact (Real.rpow_le_rpow_of_exponent_le hr1 hexp_hi).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hr hr1 hexp_lo).trans (le_max_left _ _)
  have hsplit : (r * |s.im + τ|) ^ (r * (1 - 2 * s.re)) =
      r ^ (r * (1 - 2 * s.re)) * |s.im + τ| ^ (r * (1 - 2 * s.re)) :=
    Real.mul_rpow hr.le (abs_nonneg _)
  have hshift_s : |s.im + τ| ^ (r * (1 - 2 * s.re)) ≤ K * |s.im| ^ (r * (1 - 2 * s.re)) :=
    hshift s.im (r * (1 - 2 * s.re)) hexp_lo hexp_hi hT_shift
  calc
    ‖Complex.Gamma z₁ / Complex.Gamma z₂‖
        ≤ C₂ / C₁ * (r ^ (r * (1 - 2 * s.re)) * |s.im + τ| ^ (r * (1 - 2 * s.re))) := by
          rwa [hsplit] at hdiv
    _ ≤ C₂ / C₁ * (Kr * (K * |s.im| ^ (r * (1 - 2 * s.re)))) := by
          gcongr
    _ = C₂ / C₁ * Kr * K * |s.im| ^ (r * (1 - 2 * s.re)) := by ring

/-- Vertical-strip Stirling bound for the shifted Gamma ratio
`‖Γ(1 - s - I * τ + c) / Γ(s + I * τ + c)‖ ≤ C * |im s| ^ (1 - 2 * re s)`. -/
theorem norm_Gamma_ratio_vertical_le {α β τ c : ℝ} (hαβ : α ≤ β) :
    ∃ C > (0 : ℝ), ∃ T₀ ≥ (2 : ℝ), ∀ s : ℂ, α ≤ s.re → s.re ≤ β → T₀ ≤ |s.im| →
      ‖Complex.Gamma (1 - s - Complex.I * τ + c) / Complex.Gamma (s + Complex.I * τ + c)‖ ≤
        C * |s.im| ^ (1 - 2 * s.re) := by
  obtain ⟨C, hC_pos, T₀, hT₀, h⟩ :=
    norm_Gamma_scaled_ratio_vertical_le (r := 1) (τ := τ) (c := c) one_pos hαβ
  refine ⟨C, hC_pos, T₀, hT₀, fun s hαs hsβ hTs ↦ ?_⟩
  simpa only [ofReal_one, one_mul] using h s hαs hsβ hTs

/-- Vertical-strip Stirling bound for the shifted real archimedean Gamma-factor ratio
`‖Γ_ℝ(1 - s - I * τ + c) / Γ_ℝ(s + I * τ + c)‖ ≤ C * |im s| ^ (1 / 2 - re s)`. -/
theorem norm_Gammaℝ_ratio_vertical_le {α β τ c : ℝ} (hαβ : α ≤ β) :
    ∃ C > (0 : ℝ), ∃ T₀ ≥ (2 : ℝ), ∀ s : ℂ, α ≤ s.re → s.re ≤ β → T₀ ≤ |s.im| →
      ‖Complex.Gammaℝ (1 - s - Complex.I * τ + c) / Complex.Gammaℝ (s + Complex.I * τ + c)‖ ≤
        C * |s.im| ^ (1 / 2 - s.re) := by
  obtain ⟨C, hC_pos, T₀, hT₀, hG⟩ :=
    norm_Gamma_scaled_ratio_vertical_le (r := 1 / 2) (τ := τ) (c := c) (by norm_num) hαβ
  let Kπ : ℝ := Real.pi ^ (β - 1 / 2)
  have hKπ_pos : 0 < Kπ := Real.rpow_pos_of_pos Real.pi_pos _
  refine ⟨Kπ * C, by positivity, T₀, hT₀, fun s hαs hsβ hTs ↦ ?_⟩
  let w₁ : ℂ := 1 - s - Complex.I * τ + c
  let w₂ : ℂ := s + Complex.I * τ + c
  have hG_s : ‖Complex.Gamma (w₁ / 2) / Complex.Gamma (w₂ / 2)‖ ≤
      C * |s.im| ^ (1 / 2 - s.re) := by
    have h := hG s hαs hsβ hTs
    have h1 : ((1 / 2 : ℝ) : ℂ) * w₁ = w₁ / 2 := by push_cast; ring
    have h2 : ((1 / 2 : ℝ) : ℂ) * w₂ = w₂ / 2 := by push_cast; ring
    have h3 : (1 / 2 : ℝ) * (1 - 2 * s.re) = 1 / 2 - s.re := by ring
    rwa [h1, h2, h3] at h
  have hπ_norm :
      ‖((Real.pi : ℂ) ^ (-w₁ / 2)) / ((Real.pi : ℂ) ^ (-w₂ / 2))‖ =
      Real.pi ^ (s.re - 1 / 2) := by
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, ← Real.rpow_sub Real.pi_pos]
    congr 1
    simp [w₁, w₂]
    ring
  have hπ_le : Real.pi ^ (s.re - 1 / 2) ≤ Kπ :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) (by linarith)
  have hrewrite :
      Complex.Gammaℝ w₁ / Complex.Gammaℝ w₂ =
      ((Real.pi : ℂ) ^ (-w₁ / 2) / (Real.pi : ℂ) ^ (-w₂ / 2)) *
      (Complex.Gamma (w₁ / 2) / Complex.Gamma (w₂ / 2)) := by
    rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, mul_div_mul_comm]
  rw [hrewrite, norm_mul, hπ_norm]
  calc
    Real.pi ^ (s.re - 1 / 2) * ‖Complex.Gamma (w₁ / 2) / Complex.Gamma (w₂ / 2)‖
        ≤ Kπ * (C * |s.im| ^ (1 / 2 - s.re)) := by
          gcongr
    _ = Kπ * C * |s.im| ^ (1 / 2 - s.re) := by ring

/-- Vertical-strip Stirling bound for the shifted complex archimedean factor ratio:
`‖((2π) ^ (-(1 - s - I * τ + c)) * Γ(1 - s - I * τ + c)) /
  ((2π) ^ (-(s + I * τ + c)) * Γ(s + I * τ + c))‖ ≤ C * |im s| ^ (2 * (1 / 2 - re s))`. -/
theorem norm_complexArchFactor_ratio_vertical_le {α β τ c : ℝ} (hαβ : α ≤ β) :
    ∃ C > (0 : ℝ), ∃ T₀ ≥ (2 : ℝ), ∀ s : ℂ, α ≤ s.re → s.re ≤ β → T₀ ≤ |s.im| →
      ‖((2 * Real.pi : ℂ) ^ (-(1 - s - Complex.I * τ + c)) *
          Complex.Gamma (1 - s - Complex.I * τ + c)) /
        ((2 * Real.pi : ℂ) ^ (-(s + Complex.I * τ + c)) *
          Complex.Gamma (s + Complex.I * τ + c))‖ ≤
        C * |s.im| ^ (2 * (1 / 2 - s.re)) := by
  obtain ⟨C, hC_pos, T₀, hT₀, hG⟩ := norm_Gamma_ratio_vertical_le (τ := τ) (c := c) hαβ
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let K : ℝ := (2 * Real.pi) ^ (2 * β - 1)
  have hK_pos : 0 < K := Real.rpow_pos_of_pos h2pi_pos _
  refine ⟨K * C, by positivity, T₀, hT₀, fun s hαs hsβ hTs ↦ ?_⟩
  let w₁ : ℂ := 1 - s - Complex.I * τ + c
  let w₂ : ℂ := s + Complex.I * τ + c
  have hG_s : ‖Complex.Gamma w₁ / Complex.Gamma w₂‖ ≤ C * |s.im| ^ (2 * (1 / 2 - s.re)) := by
    have h := hG s hαs hsβ hTs
    rwa [show (1 : ℝ) - 2 * s.re = 2 * (1 / 2 - s.re) by ring] at h
  have h2pi_cast : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  have hpow_norm :
      ‖(2 * Real.pi : ℂ) ^ (-w₁) / (2 * Real.pi : ℂ) ^ (-w₂)‖ =
      (2 * Real.pi) ^ (2 * s.re - 1) := by
    rw [h2pi_cast, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos, ← Real.rpow_sub h2pi_pos]
    congr 1
    simp [w₁, w₂]
    ring
  have hpow_le : (2 * Real.pi) ^ (2 * s.re - 1) ≤ K :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) (by linarith)
  rw [mul_div_mul_comm, norm_mul, hpow_norm]
  calc
    (2 * Real.pi) ^ (2 * s.re - 1) * ‖Complex.Gamma w₁ / Complex.Gamma w₂‖
        ≤ K * (C * |s.im| ^ (2 * (1 / 2 - s.re))) := by
          gcongr
    _ = K * C * |s.im| ^ (2 * (1 / 2 - s.re)) := by ring

/-- Vertical-strip Stirling bound for a finite product of real and complex archimedean Gamma-factor
ratios, ready for application to the archimedean places of any number field. -/
theorem norm_archGammaProd_ratio_vertical_le {ιR ιC : Type*} [Fintype ιR] [Fintype ιC]
    (τR cR : ιR → ℝ) (τC cC : ιC → ℝ) {α β : ℝ} (hαβ : α ≤ β) :
    ∃ C > (0 : ℝ), ∃ T₀ ≥ (2 : ℝ), ∀ s : ℂ, α ≤ s.re → s.re ≤ β → T₀ ≤ |s.im| →
      ‖((∏ i : ιR, Complex.Gammaℝ (1 - s - Complex.I * τR i + cR i)) *
          (∏ j : ιC, (2 * Real.pi : ℂ) ^ (-(1 - s - Complex.I * τC j + cC j)) *
            Complex.Gamma (1 - s - Complex.I * τC j + cC j))) /
        ((∏ i : ιR, Complex.Gammaℝ (s + Complex.I * τR i + cR i)) *
          (∏ j : ιC, (2 * Real.pi : ℂ) ^ (-(s + Complex.I * τC j + cC j)) *
            Complex.Gamma (s + Complex.I * τC j + cC j)))‖ ≤
        C * |s.im| ^ (((Fintype.card ιR + 2 * Fintype.card ιC : ℕ) : ℝ) * (1 / 2 - s.re)) := by
  classical
  choose CR hCR_pos TR _hTR hR using
    fun i : ιR ↦ norm_Gammaℝ_ratio_vertical_le (τ := τR i) (c := cR i) hαβ
  choose CC hCC_pos TC _hTC hC using
    fun j : ιC ↦ norm_complexArchFactor_ratio_vertical_le (τ := τC j) (c := cC j) hαβ
  let SR : Finset ℝ := insert 2 (Finset.univ.image TR)
  let SC : Finset ℝ := insert 2 (Finset.univ.image TC)
  let T₀ : ℝ := max (SR.max' (Finset.insert_nonempty _ _)) (SC.max' (Finset.insert_nonempty _ _))
  have hT₀_ge : 2 ≤ T₀ :=
    le_trans (Finset.le_max' SR 2 (Finset.mem_insert_self _ _)) (le_max_left _ _)
  let C : ℝ := (∏ i : ιR, CR i) * (∏ j : ιC, CC j)
  have hCR_prod_pos : 0 < ∏ i : ιR, CR i := Finset.prod_pos fun i _ ↦ hCR_pos i
  have hCC_prod_pos : 0 < ∏ j : ιC, CC j := Finset.prod_pos fun j _ ↦ hCC_pos j
  refine ⟨C, mul_pos hCR_prod_pos hCC_prod_pos, T₀, hT₀_ge, fun s hαs hsβ hTs ↦ ?_⟩
  have him_pos : 0 < |s.im| := by linarith
  have hR_prod :
      ∏ i : ιR, ‖Complex.Gammaℝ (1 - s - Complex.I * τR i + cR i) /
        Complex.Gammaℝ (s + Complex.I * τR i + cR i)‖ ≤
      (∏ i : ιR, CR i) * |s.im| ^ ((Fintype.card ιR : ℝ) * (1 / 2 - s.re)) := by
    calc
      ∏ i : ιR, ‖Complex.Gammaℝ (1 - s - Complex.I * τR i + cR i) /
          Complex.Gammaℝ (s + Complex.I * τR i + cR i)‖
          ≤ ∏ i : ιR, (CR i * |s.im| ^ (1 / 2 - s.re)) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
            have hTi : TR i ≤ T₀ :=
              le_trans (Finset.le_max' SR (TR i)
                (Finset.mem_insert_of_mem (Finset.mem_image_of_mem TR (Finset.mem_univ i))))
                (le_max_left _ _)
            exact hR i s hαs hsβ (hTi.trans hTs)
      _ = (∏ i : ιR, CR i) * ∏ _i : ιR, |s.im| ^ (1 / 2 - s.re) := Finset.prod_mul_distrib
      _ = (∏ i : ιR, CR i) * (|s.im| ^ (1 / 2 - s.re)) ^ Fintype.card ιR := by
            rw [Finset.prod_const, Finset.card_univ]
      _ = (∏ i : ιR, CR i) * |s.im| ^ ((Fintype.card ιR : ℝ) * (1 / 2 - s.re)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul him_pos.le]
            congr 2
            ring
  have hC_prod :
      ∏ j : ιC, ‖((2 * Real.pi : ℂ) ^ (-(1 - s - Complex.I * τC j + cC j)) *
          Complex.Gamma (1 - s - Complex.I * τC j + cC j)) /
        ((2 * Real.pi : ℂ) ^ (-(s + Complex.I * τC j + cC j)) *
          Complex.Gamma (s + Complex.I * τC j + cC j))‖ ≤
      (∏ j : ιC, CC j) * |s.im| ^ ((2 * Fintype.card ιC : ℝ) * (1 / 2 - s.re)) := by
    calc
      ∏ j : ιC, ‖((2 * Real.pi : ℂ) ^ (-(1 - s - Complex.I * τC j + cC j)) *
            Complex.Gamma (1 - s - Complex.I * τC j + cC j)) /
          ((2 * Real.pi : ℂ) ^ (-(s + Complex.I * τC j + cC j)) *
            Complex.Gamma (s + Complex.I * τC j + cC j))‖
          ≤ ∏ j : ιC, (CC j * |s.im| ^ (2 * (1 / 2 - s.re))) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
            have hTj : TC j ≤ T₀ :=
              le_trans (Finset.le_max' SC (TC j)
                (Finset.mem_insert_of_mem (Finset.mem_image_of_mem TC (Finset.mem_univ j))))
                (le_max_right _ _)
            exact hC j s hαs hsβ (hTj.trans hTs)
      _ = (∏ j : ιC, CC j) * ∏ _j : ιC, |s.im| ^ (2 * (1 / 2 - s.re)) := Finset.prod_mul_distrib
      _ = (∏ j : ιC, CC j) * (|s.im| ^ (2 * (1 / 2 - s.re))) ^ Fintype.card ιC := by
            rw [Finset.prod_const, Finset.card_univ]
      _ = (∏ j : ιC, CC j) * |s.im| ^ ((2 * Fintype.card ιC : ℝ) * (1 / 2 - s.re)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul him_pos.le]
            congr 2
            ring
  rw [mul_div_mul_comm, ← Finset.prod_div_distrib, ← Finset.prod_div_distrib,
    norm_mul, norm_prod, norm_prod]
  calc
    (∏ i : ιR, ‖Complex.Gammaℝ (1 - s - Complex.I * τR i + cR i) /
        Complex.Gammaℝ (s + Complex.I * τR i + cR i)‖) *
      (∏ j : ιC, ‖((2 * Real.pi : ℂ) ^ (-(1 - s - Complex.I * τC j + cC j)) *
          Complex.Gamma (1 - s - Complex.I * τC j + cC j)) /
        ((2 * Real.pi : ℂ) ^ (-(s + Complex.I * τC j + cC j)) *
          Complex.Gamma (s + Complex.I * τC j + cC j))‖)
        ≤ ((∏ i : ιR, CR i) * |s.im| ^ ((Fintype.card ιR : ℝ) * (1 / 2 - s.re))) *
          ((∏ j : ιC, CC j) * |s.im| ^ ((2 * Fintype.card ιC : ℝ) * (1 / 2 - s.re))) :=
          mul_le_mul hR_prod hC_prod
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
    _ = C * (|s.im| ^ ((Fintype.card ιR : ℝ) * (1 / 2 - s.re)) *
          |s.im| ^ ((2 * Fintype.card ιC : ℝ) * (1 / 2 - s.re))) := by
          dsimp [C]
          ring
    _ = C * |s.im| ^ (((Fintype.card ιR + 2 * Fintype.card ιC : ℕ) : ℝ) * (1 / 2 - s.re)) := by
          rw [← Real.rpow_add him_pos]
          congr 2
          push_cast
          ring

end IdelicZeta
