module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Constructive Gaussian–Taylor Real Polynomial Kernels with Complex-Disc Decay

This module proves the constructive Gaussian–Taylor polynomial kernel lemma underlying Carleman's
global entire approximation theorem: given real radii `0 < R ≤ B ≤ M` and a continuous function
`h : ℝ → ℝ` vanishing on the inner interval `{t | |t| ≤ R}` and outside `(-B, B)`, convolving `h`
against a high-concentration Gaussian kernel `√(λ / π) exp(-λ (z - t) ^ 2)` and truncating the
exponential power series produces an explicit real polynomial `P : ℝ[X]` that simultaneously:

1. approximates `h` strictly within `δ₁` across `Set.Icc (-M) M ⊆ ℝ`, and
2. remains strictly bounded in norm by `δ₂` on the closed complex disc `{z : ℂ | ‖z‖ ≤ R / 3}`,
   exploiting the geometric sector estimate `((z - t) ^ 2).re ≥ R ^ 2 / 3` for `‖z‖ ≤ R / 3` and
   `R ≤ |t|`.

## Main declarations

- `PaperLib.Complex.exists_polynomial_abs_eval_sub_lt_and_norm_aeval_lt`: constructive
  Gaussian–Taylor real polynomial kernel with simultaneous compact real-interval accuracy and
  complex-disc decay.
-/

public section

open _root_.Complex
open scoped Polynomial Topology

namespace PaperLib.Complex

private noncomputable def gaussianConvReal (B lam : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (lam / Real.pi) * ∫ t in (-B)..B, h t * Real.exp (-lam * (x - t) ^ 2)

private lemma gaussianConvReal_def (B lam : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    gaussianConvReal B lam h x =
      Real.sqrt (lam / Real.pi) * ∫ t in (-B)..B, h t * Real.exp (-lam * (x - t) ^ 2) :=
  rfl

private noncomputable def gaussianConvComplex (B lam : ℝ) (h : ℝ → ℝ) (z : ℂ) : ℂ :=
  (Real.sqrt (lam / Real.pi) : ℂ) *
    ∫ t in (-B)..B, (h t : ℂ) * exp (-(lam : ℂ) * (z - (t : ℂ)) ^ 2)

private lemma gaussianConvComplex_def (B lam : ℝ) (h : ℝ → ℝ) (z : ℂ) :
    gaussianConvComplex B lam h z =
      (Real.sqrt (lam / Real.pi) : ℂ) *
        ∫ t in (-B)..B, (h t : ℂ) * exp (-(lam : ℂ) * (z - (t : ℂ)) ^ 2) :=
  rfl

private noncomputable def taylorGaussianPoly (B lam : ℝ) (h : ℝ → ℝ) (K : ℕ) : ℝ[X] :=
  Polynomial.C (Real.sqrt (lam / Real.pi)) *
    ∑ m ∈ Finset.range K,
      Polynomial.C ((-lam) ^ m / (m.factorial : ℝ)) *
        ∑ j ∈ Finset.range (2 * m + 1),
          Polynomial.C ((Nat.choose (2 * m) j : ℝ) *
            ∫ t in (-B)..B, h t * (-t) ^ (2 * m - j)) * Polynomial.X ^ j

private lemma taylorGaussianPoly_def (B lam : ℝ) (h : ℝ → ℝ) (K : ℕ) :
    taylorGaussianPoly B lam h K =
      Polynomial.C (Real.sqrt (lam / Real.pi)) *
        ∑ m ∈ Finset.range K,
          Polynomial.C ((-lam) ^ m / (m.factorial : ℝ)) *
            ∑ j ∈ Finset.range (2 * m + 1),
              Polynomial.C ((Nat.choose (2 * m) j : ℝ) *
                ∫ t in (-B)..B, h t * (-t) ^ (2 * m - j)) * Polynomial.X ^ j :=
  rfl

private lemma hasCompactSupport_and_bound_of_outer {B : ℝ} {h : ℝ → ℝ}
    (hh_cont : Continuous h) (hh_outer : ∀ t : ℝ, B ≤ |t| → h t = 0) :
    UniformContinuous h ∧ ∃ H : ℝ, 0 ≤ H ∧ ∀ t : ℝ, |h t| ≤ H := by
  have hsupp : Function.support h ⊆ Set.Icc (-B) B := by
    intro t ht
    have hlt : |t| < B := by
      by_contra hge
      exact ht (hh_outer t (not_lt.mp hge))
    exact ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩
  have hcs : HasCompactSupport h :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-B) B)
    hh_cont.continuousOn
  refine ⟨hcs.uniformContinuous_of_continuous hh_cont, max C 0, le_max_right C 0, fun t ↦ ?_⟩
  by_cases ht : t ∈ Set.Icc (-B) B
  · exact (Real.norm_eq_abs (h t) ▸ hC t ht).trans (le_max_left C 0)
  · have hzero : h t = 0 := by
      by_contra hne
      exact ht (hsupp hne)
    simp [hzero, le_max_right C 0]

private lemma ofReal_gaussianConvReal (B lam : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    (gaussianConvReal B lam h x : ℂ) = gaussianConvComplex B lam h (x : ℂ) := by
  rw [gaussianConvReal_def, gaussianConvComplex_def, ofReal_mul, ← intervalIntegral.integral_ofReal]
  congr 2
  ext t
  rw [ofReal_mul, ofReal_exp]
  push_cast
  rfl

private lemma sqrt_div_pi_mul_integral_gaussian {lam : ℝ} (hlam : 0 < lam) :
    Real.sqrt (lam / Real.pi) * ∫ u : ℝ, Real.exp (-lam * u ^ 2) = 1 := by
  rw [integral_gaussian lam, ← Real.sqrt_mul (by positivity)]
  have hcancel : lam / Real.pi * (Real.pi / lam) = 1 := by
    field_simp [hlam.ne', Real.pi_ne_zero]
  rw [hcancel, Real.sqrt_one]

private lemma gaussianConvReal_sub_eq {B lam : ℝ} (hlam : 0 < lam) {h : ℝ → ℝ}
    (hh_cont : Continuous h) (hh_outer : ∀ t : ℝ, B ≤ |t| → h t = 0)
    {H : ℝ} (hH : ∀ t : ℝ, |h t| ≤ H) (x : ℝ) :
    gaussianConvReal B lam h x - h x =
      Real.sqrt (lam / Real.pi) * ∫ u : ℝ, (h (x - u) - h x) * Real.exp (-lam * u ^ 2) := by
  have hsupp : Function.support (fun t : ℝ ↦ h t * Real.exp (-lam * (x - t) ^ 2)) ⊆
      Set.Ioc (-B) B := by
    intro t ht
    have hht : h t ≠ 0 := fun h0 ↦ ht (by simp [h0])
    have hlt : |t| < B := by
      by_contra hge
      exact hht (hh_outer t (not_lt.mp hge))
    exact ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩
  have hint_eq : ∫ t in (-B)..B, h t * Real.exp (-lam * (x - t) ^ 2) =
      ∫ u : ℝ, h (x - u) * Real.exp (-lam * u ^ 2) := by
    rw [intervalIntegral.integral_eq_integral_of_support_subset hsupp,
      ← MeasureTheory.integral_sub_left_eq_self
        (fun t : ℝ ↦ h t * Real.exp (-lam * (x - t) ^ 2)) MeasureTheory.volume x]
    congr 1
    ext u
    exact congrArg (h (x - u) * Real.exp ·) (by ring)
  have hint_shift : MeasureTheory.Integrable (fun u : ℝ ↦ h (x - u) * Real.exp (-lam * u ^ 2)) := by
    refine (integrable_exp_neg_mul_sq hlam |>.const_mul H).mono' (by fun_prop) ?_
    refine Filter.Eventually.of_forall fun u ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hH (x - u)) (Real.exp_pos _).le
  have hint_const : MeasureTheory.Integrable (fun u : ℝ ↦ h x * Real.exp (-lam * u ^ 2)) :=
    (integrable_exp_neg_mul_sq hlam).const_mul (h x)
  have hx_eq : h x = Real.sqrt (lam / Real.pi) * ∫ u : ℝ, h x * Real.exp (-lam * u ^ 2) := by
    rw [MeasureTheory.integral_const_mul, ← mul_assoc, mul_comm (Real.sqrt _), mul_assoc,
      sqrt_div_pi_mul_integral_gaussian hlam, mul_one]
  rw [gaussianConvReal_def, hint_eq]
  conv_lhs => rhs; rw [hx_eq]
  rw [← mul_sub, ← MeasureTheory.integral_sub hint_shift hint_const]
  congr 2
  ext u
  ring

private lemma abs_gaussianConvReal_sub_le {B lam η δ₁ H : ℝ} (hlam : 0 < lam)
    (hη_pos : 0 < η) (hδ₁ : 0 < δ₁) (hH_nonneg : 0 ≤ H) {h : ℝ → ℝ} (hh_cont : Continuous h)
    (hh_outer : ∀ t : ℝ, B ≤ |t| → h t = 0) (hH : ∀ t : ℝ, |h t| ≤ H)
    (hη : ∀ u v : ℝ, |u - v| < η → |h u - h v| < δ₁ / 3) (x : ℝ) :
    |gaussianConvReal B lam h x - h x| ≤
      δ₁ / 3 + 2 * Real.sqrt 2 * H * Real.exp (-(lam / 2) * η ^ 2) := by
  rw [gaussianConvReal_sub_eq hlam hh_cont hh_outer hH x, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  let C₂ : ℝ := 2 * H * Real.exp (-(lam / 2) * η ^ 2)
  have hdom : ∀ u : ℝ, |(h (x - u) - h x) * Real.exp (-lam * u ^ 2)| ≤
      (δ₁ / 3) * Real.exp (-lam * u ^ 2) + C₂ * Real.exp (-(lam / 2) * u ^ 2) := by
    intro u
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    by_cases hu : |u| < η
    · have hclose : |h (x - u) - h x| ≤ δ₁ / 3 := by
        have hsub : |(x - u) - x| < η := by simpa [abs_neg] using hu
        exact (hη (x - u) x hsub).le
      have hmul : |h (x - u) - h x| * Real.exp (-lam * u ^ 2) ≤
          (δ₁ / 3) * Real.exp (-lam * u ^ 2) :=
        mul_le_mul_of_nonneg_right hclose (Real.exp_pos (-lam * u ^ 2)).le
      have hnonneg : 0 ≤ C₂ * Real.exp (-(lam / 2) * u ^ 2) := by positivity
      linarith
    · have hge : η ≤ |u| := not_lt.mp hu
      have hsq : η ^ 2 ≤ u ^ 2 := by
        have h1 : η ^ 2 ≤ |u| ^ 2 := pow_le_pow_left₀ hη_pos.le hge 2
        simpa only [sq_abs] using h1
      have hexp_le : Real.exp (-lam * u ^ 2) ≤
          Real.exp (-(lam / 2) * η ^ 2) * Real.exp (-(lam / 2) * u ^ 2) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hdiff : |h (x - u) - h x| ≤ 2 * H := by
        linarith [abs_sub (h (x - u)) (h x), hH (x - u), hH x]
      have hprod : |h (x - u) - h x| * Real.exp (-lam * u ^ 2) ≤
          C₂ * Real.exp (-(lam / 2) * u ^ 2) := by
        calc
          |h (x - u) - h x| * Real.exp (-lam * u ^ 2)
            ≤ (2 * H) * Real.exp (-lam * u ^ 2) :=
              mul_le_mul_of_nonneg_right hdiff (Real.exp_pos _).le
          _ ≤ (2 * H) * (Real.exp (-(lam / 2) * η ^ 2) * Real.exp (-(lam / 2) * u ^ 2)) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = C₂ * Real.exp (-(lam / 2) * u ^ 2) := by ring
      have hnonneg : 0 ≤ (δ₁ / 3) * Real.exp (-lam * u ^ 2) := by positivity
      linarith
  have hint_rhs1 : MeasureTheory.Integrable (fun u : ℝ ↦ (δ₁ / 3) * Real.exp (-lam * u ^ 2)) :=
    (integrable_exp_neg_mul_sq hlam).const_mul (δ₁ / 3)
  have hint_rhs2 :
      MeasureTheory.Integrable (fun u : ℝ ↦ C₂ * Real.exp (-(lam / 2) * u ^ 2)) :=
    (integrable_exp_neg_mul_sq (half_pos hlam)).const_mul C₂
  have hint_lhs :
      MeasureTheory.Integrable (fun u : ℝ ↦ |(h (x - u) - h x) * Real.exp (-lam * u ^ 2)|) := by
    refine (hint_rhs1.add hint_rhs2).mono' (by fun_prop) ?_
    refine Filter.Eventually.of_forall fun u ↦ ?_
    rw [Real.norm_eq_abs, abs_abs]
    exact hdom u
  have hint_le : |∫ u : ℝ, (h (x - u) - h x) * Real.exp (-lam * u ^ 2)| ≤
      ∫ u : ℝ, ((δ₁ / 3) * Real.exp (-lam * u ^ 2) + C₂ * Real.exp (-(lam / 2) * u ^ 2)) :=
    (Real.norm_eq_abs _ ▸ MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.integral_mono hint_lhs (hint_rhs1.add hint_rhs2) hdom)
  calc
    Real.sqrt (lam / Real.pi) * |∫ u : ℝ, (h (x - u) - h x) * Real.exp (-lam * u ^ 2)|
      ≤ Real.sqrt (lam / Real.pi) *
          ∫ u : ℝ, ((δ₁ / 3) * Real.exp (-lam * u ^ 2) + C₂ * Real.exp (-(lam / 2) * u ^ 2)) :=
        mul_le_mul_of_nonneg_left hint_le (Real.sqrt_nonneg _)
    _ = (δ₁ / 3) * (Real.sqrt (lam / Real.pi) * ∫ u : ℝ, Real.exp (-lam * u ^ 2)) +
          C₂ * (Real.sqrt (lam / Real.pi) * ∫ u : ℝ, Real.exp (-(lam / 2) * u ^ 2)) := by
        rw [MeasureTheory.integral_add hint_rhs1 hint_rhs2, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul]
        ring
    _ = δ₁ / 3 + 2 * Real.sqrt 2 * H * Real.exp (-(lam / 2) * η ^ 2) := by
        rw [sqrt_div_pi_mul_integral_gaussian hlam, mul_one, integral_gaussian (lam / 2),
          ← Real.sqrt_mul (by positivity)]
        have htwo : lam / Real.pi * (Real.pi / (lam / 2)) = 2 := by
          field_simp [hlam.ne', Real.pi_ne_zero]
        rw [htwo]
        dsimp [C₂]
        ring

private lemma norm_gaussianConvComplex_le_on_inner_disc {R B lam H : ℝ} (hR : 0 < R)
    (hRB : R ≤ B) (hlam : 0 < lam) (hH_nonneg : 0 ≤ H) {h : ℝ → ℝ}
    (hh_inner : ∀ t : ℝ, |t| ≤ R → h t = 0) (hH : ∀ t : ℝ, |h t| ≤ H) {z : ℂ}
    (hz : ‖z‖ ≤ R / 3) :
    ‖gaussianConvComplex B lam h z‖ ≤
      Real.sqrt (lam / Real.pi) * (2 * B) * H * Real.exp (-lam * (R ^ 2 / 3)) := by
  have hB_pos : 0 < B := hR.trans_le hRB
  have hpt : ∀ t ∈ Set.uIoc (-B) B,
      ‖(h t : ℂ) * exp (-(lam : ℂ) * (z - (t : ℂ)) ^ 2)‖ ≤
        H * Real.exp (-lam * (R ^ 2 / 3)) := by
    intro t _
    by_cases ht : |t| ≤ R
    · rw [hh_inner t ht]
      simp only [ofReal_zero, zero_mul, norm_zero]
      positivity
    · have hre_z : |z.re| ≤ R / 3 := (abs_re_le_norm z).trans hz
      have him_z : |z.im| ≤ R / 3 := (abs_im_le_norm z).trans hz
      have hre_bounds := abs_le.mp hre_z
      have him_bounds := abs_le.mp him_z
      have hsq_re : R ^ 2 / 3 ≤ ((z - (t : ℂ)) ^ 2).re := by
        have hre_eq : ((z - (t : ℂ)) ^ 2).re = (z.re - t) ^ 2 - z.im ^ 2 := by
          simp [sq, mul_re]
        rw [hre_eq]
        rcases lt_abs.mp (not_le.mp ht) with ht_pos | ht_neg
        · nlinarith
        · nlinarith
      have hexp_norm :
          ‖exp (-(lam : ℂ) * (z - (t : ℂ)) ^ 2)‖ ≤ Real.exp (-lam * (R ^ 2 / 3)) := by
        rw [norm_exp]
        have hre_mul : (-(lam : ℂ) * (z - (t : ℂ)) ^ 2).re = -lam * ((z - (t : ℂ)) ^ 2).re := by
          simp [mul_re]
        rw [hre_mul]
        exact Real.exp_le_exp.mpr (by nlinarith)
      rw [norm_mul, norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hH t) hexp_norm (by positivity) hH_nonneg
  rw [gaussianConvComplex_def, norm_mul, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have habsB : |B - -B| = 2 * B := by
    rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  rw [habsB] at hint
  calc
    Real.sqrt (lam / Real.pi) * ‖∫ t in (-B)..B, (h t : ℂ) *
        exp (-(lam : ℂ) * (z - (t : ℂ)) ^ 2)‖
      ≤ Real.sqrt (lam / Real.pi) * (H * Real.exp (-lam * (R ^ 2 / 3)) * (2 * B)) :=
        mul_le_mul_of_nonneg_left hint (Real.sqrt_nonneg _)
    _ = Real.sqrt (lam / Real.pi) * (2 * B) * H * Real.exp (-lam * (R ^ 2 / 3)) := by ring

private lemma exists_large_gaussian_param {R B η H δ₁ δ₂ : ℝ} (hR : 0 < R) (hB : 0 < B)
    (hη : 0 < η) (hH : 0 ≤ H) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    ∃ lam : ℝ, 0 < lam ∧
      2 * Real.sqrt 2 * H * Real.exp (-(lam / 2) * η ^ 2) < δ₁ / 3 ∧
      Real.sqrt (lam / Real.pi) * (2 * B) * H * Real.exp (-lam * (R ^ 2 / 3)) < δ₂ / 2 := by
  have hc₁ : -(η ^ 2 / 2) < 0 := neg_neg_of_pos (by positivity)
  have hlim₁ : Filter.Tendsto
      (fun lam : ℝ ↦ 2 * Real.sqrt 2 * H * Real.exp (-(lam / 2) * η ^ 2))
      Filter.atTop (𝓝 0) := by
    have hexp : Filter.Tendsto (fun lam : ℝ ↦ Real.exp (-(η ^ 2 / 2) * lam))
        Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg hc₁)
    have hmul := hexp.const_mul (2 * Real.sqrt 2 * H)
    rw [mul_zero] at hmul
    refine hmul.congr fun lam ↦ ?_
    exact congrArg (2 * Real.sqrt 2 * H * Real.exp ·) (by ring)
  have hc₂ : 0 < R ^ 2 / 3 := by positivity
  have hlim₂_upper : Filter.Tendsto
      (fun lam : ℝ ↦ (2 * B * H / Real.sqrt Real.pi) *
        ((R ^ 2 / 3)⁻¹ * (((R ^ 2 / 3) * lam) * Real.exp (-((R ^ 2 / 3) * lam)))))
      Filter.atTop (𝓝 0) := by
    have hcore : Filter.Tendsto
        (fun lam : ℝ ↦ ((R ^ 2 / 3) * lam) * Real.exp (-((R ^ 2 / 3) * lam)))
        Filter.atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, pow_one] using
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (Filter.tendsto_id.const_mul_atTop hc₂)
    have hmul := (hcore.const_mul (R ^ 2 / 3)⁻¹).const_mul (2 * B * H / Real.sqrt Real.pi)
    simpa only [mul_zero] using hmul
  have hev₁ : ∀ᶠ lam in Filter.atTop,
      2 * Real.sqrt 2 * H * Real.exp (-(lam / 2) * η ^ 2) < δ₁ / 3 :=
    (tendsto_order.mp hlim₁).2 (δ₁ / 3) (by positivity)
  have hev₂ : ∀ᶠ lam in Filter.atTop,
      (2 * B * H / Real.sqrt Real.pi) *
        ((R ^ 2 / 3)⁻¹ * (((R ^ 2 / 3) * lam) * Real.exp (-((R ^ 2 / 3) * lam)))) < δ₂ / 2 :=
    (tendsto_order.mp hlim₂_upper).2 (δ₂ / 2) (by positivity)
  have hev_ge : ∀ᶠ lam : ℝ in Filter.atTop, 1 ≤ lam := Filter.eventually_ge_atTop 1
  obtain ⟨lam, hlam_one, h₁, h₂⟩ := (hev_ge.and (hev₁.and hev₂)).exists
  refine ⟨lam, zero_lt_one.trans_le hlam_one, h₁, ?_⟩
  have hsqrt_le : Real.sqrt lam ≤ lam := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  have hle : Real.sqrt (lam / Real.pi) * (2 * B) * H * Real.exp (-lam * (R ^ 2 / 3)) ≤
      (2 * B * H / Real.sqrt Real.pi) *
        ((R ^ 2 / 3)⁻¹ * (((R ^ 2 / 3) * lam) * Real.exp (-((R ^ 2 / 3) * lam)))) := by
    have hrhs : (R ^ 2 / 3)⁻¹ * (((R ^ 2 / 3) * lam) * Real.exp (-((R ^ 2 / 3) * lam))) =
        lam * Real.exp (-((R ^ 2 / 3) * lam)) := by
      field_simp [hc₂.ne']
    rw [Real.sqrt_div (by linarith), hrhs]
    have hnonneg : 0 ≤ (2 * B * H / Real.sqrt Real.pi) * Real.exp (-lam * (R ^ 2 / 3)) := by
      positivity
    calc
      Real.sqrt lam / Real.sqrt Real.pi * (2 * B) * H * Real.exp (-lam * (R ^ 2 / 3))
        = Real.sqrt lam * ((2 * B * H / Real.sqrt Real.pi) * Real.exp (-lam * (R ^ 2 / 3))) := by
            ring
      _ ≤ lam * ((2 * B * H / Real.sqrt Real.pi) * Real.exp (-lam * (R ^ 2 / 3))) :=
            mul_le_mul_of_nonneg_right hsqrt_le hnonneg
      _ = (2 * B * H / Real.sqrt Real.pi) * (lam * Real.exp (-((R ^ 2 / 3) * lam))) := by
            rw [show -lam * (R ^ 2 / 3) = -((R ^ 2 / 3) * lam) by ring]
            ring
  exact hle.trans_lt h₂

private lemma aeval_taylorGaussianPoly {B lam : ℝ} {h : ℝ → ℝ} (hh_cont : Continuous h)
    (K : ℕ) (z : ℂ) :
    Polynomial.aeval z (taylorGaussianPoly B lam h K) =
      (Real.sqrt (lam / Real.pi) : ℂ) *
        ∫ t in (-B)..B, (h t : ℂ) *
          ∑ m ∈ Finset.range K, (-(lam : ℂ) * (z - (t : ℂ)) ^ 2) ^ m / (m.factorial : ℂ) := by
  rw [taylorGaussianPoly_def]
  simp only [map_mul, map_sum, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
    Algebra.algebraMap_eq_smul_one, real_smul, mul_one, ofReal_natCast]
  congr 1
  have hinner : ∀ m : ℕ,
      (∑ j ∈ Finset.range (2 * m + 1),
        (Nat.choose (2 * m) j : ℂ) * ((∫ t in (-B)..B, h t * (-t) ^ (2 * m - j) : ℝ) : ℂ) *
          z ^ j) =
      ∫ t in (-B)..B, (h t : ℂ) * ((z - (t : ℂ)) ^ 2) ^ m := by
    intro m
    have hint_j : ∀ j ∈ Finset.range (2 * m + 1),
        IntervalIntegrable
          (fun t : ℝ ↦ (Nat.choose (2 * m) j : ℂ) *
            ((h t : ℂ) * (-(t : ℂ)) ^ (2 * m - j)) * z ^ j)
          MeasureTheory.volume (-B) B := by
      intro j _
      exact (by fun_prop : Continuous _).intervalIntegrable (-B) B
    trans ∫ t in (-B)..B, ∑ j ∈ Finset.range (2 * m + 1),
        (Nat.choose (2 * m) j : ℂ) * ((h t : ℂ) * (-(t : ℂ)) ^ (2 * m - j)) * z ^ j
    · rw [intervalIntegral.integral_finsetSum hint_j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_mul_const]
      congr 1
      ext t
      push_cast
      ring
    · refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hbinom := (Commute.all z (-(t : ℂ))).add_pow (2 * m)
      calc
        (∑ j ∈ Finset.range (2 * m + 1),
            (Nat.choose (2 * m) j : ℂ) * ((h t : ℂ) * (-(t : ℂ)) ^ (2 * m - j)) * z ^ j)
          = (h t : ℂ) * ∑ j ∈ Finset.range (2 * m + 1),
              z ^ j * (-(t : ℂ)) ^ (2 * m - j) * (Nat.choose (2 * m) j : ℂ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (h t : ℂ) * (z + -(t : ℂ)) ^ (2 * m) := by rw [← hbinom]
        _ = (h t : ℂ) * ((z - (t : ℂ)) ^ 2) ^ m := by rw [← sub_eq_add_neg, pow_mul]
  have hint_m : ∀ m ∈ Finset.range K,
      IntervalIntegrable
        (fun t : ℝ ↦ (h t : ℂ) * ((-(lam : ℂ) * (z - (t : ℂ)) ^ 2) ^ m / (m.factorial : ℂ)))
        MeasureTheory.volume (-B) B := by
    intro m _
    exact (by fun_prop : Continuous _).intervalIntegrable (-B) B
  trans ∫ t in (-B)..B, ∑ m ∈ Finset.range K,
      (h t : ℂ) * ((-(lam : ℂ) * (z - (t : ℂ)) ^ 2) ^ m / (m.factorial : ℂ))
  · rw [intervalIntegral.integral_finsetSum hint_m]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hinner m, ← intervalIntegral.integral_const_mul]
    congr 1
    ext t
    push_cast
    rw [mul_pow]
    ring
  · refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Finset.mul_sum]

private lemma exists_taylor_order_norm_aeval_sub_lt {B M lam H δ : ℝ} (hB : 0 < B)
    (hBM : B ≤ M) (hlam : 0 < lam) (hH_nonneg : 0 ≤ H) (hδ : 0 < δ) {h : ℝ → ℝ}
    (hh_cont : Continuous h) (hH : ∀ t : ℝ, |h t| ≤ H) :
    ∃ K : ℕ, ∀ z : ℂ, ‖z‖ ≤ M →
      ‖Polynomial.aeval z (taylorGaussianPoly B lam h K) - gaussianConvComplex B lam h z‖ < δ := by
  let W : ℝ := 4 * lam * M ^ 2
  have hM_pos : 0 < M := hB.trans_le hBM
  have hW_nonneg : 0 ≤ W := by positivity
  have hunif : TendstoUniformlyOn
      (fun K (w : ℂ) ↦ ∑ m ∈ Finset.range K, w ^ m / (m.factorial : ℂ))
      exp Filter.atTop (Metric.closedBall 0 W) := by
    have htsum := tendstoUniformlyOn_tsum_nat
      (f := fun (m : ℕ) (w : ℂ) ↦ w ^ m / (m.factorial : ℂ))
      (s := Metric.closedBall (0 : ℂ) W)
      (NormedSpace.norm_expSeries_div_summable (W : ℂ)) fun m w hw ↦ by
        rw [Metric.mem_closedBall, dist_zero_right] at hw
        simp only [norm_div, norm_pow, norm_natCast, norm_real, Real.norm_eq_abs,
          abs_of_nonneg hW_nonneg]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw m)
          (Nat.cast_nonneg _)
    refine htsum.congr_right fun w _ ↦ ?_
    rw [exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp w).tsum_eq
  let scale : ℝ := Real.sqrt (lam / Real.pi) * (2 * B) * H + 1
  have hscale_pos : 0 < scale := by positivity
  have hη_pos : 0 < δ / scale := div_pos hδ hscale_pos
  obtain ⟨K, hK⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif (δ / scale) hη_pos).exists
  refine ⟨K, fun z hz ↦ ?_⟩
  have hsub_eq : Polynomial.aeval z (taylorGaussianPoly B lam h K) - gaussianConvComplex B lam h z =
      (Real.sqrt (lam / Real.pi) : ℂ) * ∫ t in (-B)..B, (h t : ℂ) *
        ((∑ m ∈ Finset.range K, (-(lam : ℂ) * (z - (t : ℂ)) ^ 2) ^ m / (m.factorial : ℂ)) -
          exp (-(lam : ℂ) * (z - (t : ℂ)) ^ 2)) := by
    rw [aeval_taylorGaussianPoly hh_cont K z, gaussianConvComplex_def, ← mul_sub]
    congr 1
    have hint₁ : IntervalIntegrable
        (fun t : ℝ ↦ (h t : ℂ) * ∑ m ∈ Finset.range K,
          (-(lam : ℂ) * (z - (t : ℂ)) ^ 2) ^ m / (m.factorial : ℂ))
        MeasureTheory.volume (-B) B :=
      (by fun_prop : Continuous _).intervalIntegrable (-B) B
    have hint₂ : IntervalIntegrable
        (fun t : ℝ ↦ (h t : ℂ) * exp (-(lam : ℂ) * (z - (t : ℂ)) ^ 2))
        MeasureTheory.volume (-B) B :=
      (by fun_prop : Continuous _).intervalIntegrable (-B) B
    rw [← intervalIntegral.integral_sub hint₁ hint₂]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [mul_sub]
  have hpt : ∀ t ∈ Set.uIoc (-B) B,
      ‖(h t : ℂ) *
        ((∑ m ∈ Finset.range K, (-(lam : ℂ) * (z - (t : ℂ)) ^ 2) ^ m / (m.factorial : ℂ)) -
          exp (-(lam : ℂ) * (z - (t : ℂ)) ^ 2))‖ ≤ H * (δ / scale) := by
    intro t ht
    rw [Set.uIoc_of_le (by linarith : -B ≤ B)] at ht
    have ht_abs : |t| ≤ M := (abs_le.mpr ⟨ht.1.le, ht.2⟩).trans hBM
    have hw_mem : -(lam : ℂ) * (z - (t : ℂ)) ^ 2 ∈ Metric.closedBall (0 : ℂ) W := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_neg, norm_real, Real.norm_eq_abs,
        abs_of_pos hlam, norm_pow]
      have hzt : ‖z - (t : ℂ)‖ ≤ 2 * M := by
        calc
          ‖z - (t : ℂ)‖ ≤ ‖z‖ + ‖(t : ℂ)‖ := norm_sub_le z (t : ℂ)
          _ = ‖z‖ + |t| := by rw [norm_real, Real.norm_eq_abs]
          _ ≤ M + M := add_le_add hz ht_abs
          _ = 2 * M := by ring
      have hsq : ‖z - (t : ℂ)‖ ^ 2 ≤ (2 * M) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hzt 2
      calc
        lam * ‖z - (t : ℂ)‖ ^ 2 ≤ lam * (2 * M) ^ 2 := mul_le_mul_of_nonneg_left hsq hlam.le
        _ = W := by dsimp [W]; ring
    have hw_err : ‖(∑ m ∈ Finset.range K,
          (-(lam : ℂ) * (z - (t : ℂ)) ^ 2) ^ m / (m.factorial : ℂ)) -
          exp (-(lam : ℂ) * (z - (t : ℂ)) ^ 2)‖ ≤ δ / scale := by
      have hk_dist := hK _ hw_mem
      rw [dist_eq_norm, norm_sub_rev] at hk_dist
      exact hk_dist.le
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hH t) hw_err (norm_nonneg _) hH_nonneg
  rw [hsub_eq, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have habsB : |B - -B| = 2 * B := by
    rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  rw [habsB] at hint
  calc
    Real.sqrt (lam / Real.pi) * ‖∫ t in (-B)..B, (h t : ℂ) *
        ((∑ m ∈ Finset.range K, (-(lam : ℂ) * (z - (t : ℂ)) ^ 2) ^ m / (m.factorial : ℂ)) -
          exp (-(lam : ℂ) * (z - (t : ℂ)) ^ 2))‖
      ≤ Real.sqrt (lam / Real.pi) * (H * (δ / scale) * (2 * B)) :=
        mul_le_mul_of_nonneg_left hint (Real.sqrt_nonneg _)
    _ = (Real.sqrt (lam / Real.pi) * (2 * B) * H) * (δ / scale) := by ring
    _ < scale * (δ / scale) :=
        mul_lt_mul_of_pos_right (by dsimp [scale]; linarith) hη_pos
    _ = δ := mul_div_cancel₀ δ hscale_pos.ne'

/-- **Constructive Gaussian–Taylor Polynomial Kernel Lemma**: given `0 < R ≤ B ≤ M`, a continuous
function `h : ℝ → ℝ` vanishing for `|t| ≤ R` and for `B ≤ |t|`, and `0 < δ₁`, `0 < δ₂`, there
exists a real polynomial `P : ℝ[X]` satisfying `|P.eval x - h x| < δ₁` on `Set.Icc (-M) M` and
`‖Polynomial.aeval z P‖ < δ₂` on `{z : ℂ | ‖z‖ ≤ R / 3}`. -/
theorem exists_polynomial_abs_eval_sub_lt_and_norm_aeval_lt {R B M δ₁ δ₂ : ℝ}
    (hR : 0 < R) (hRB : R ≤ B) (hBM : B ≤ M) {h : ℝ → ℝ} (hh_cont : Continuous h)
    (hh_inner : ∀ t : ℝ, |t| ≤ R → h t = 0) (hh_outer : ∀ t : ℝ, B ≤ |t| → h t = 0)
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    ∃ P : ℝ[X],
      (∀ x ∈ Set.Icc (-M) M, |P.eval x - h x| < δ₁) ∧
      (∀ z : ℂ, ‖z‖ ≤ R / 3 → ‖Polynomial.aeval z P‖ < δ₂) := by
  have hB : 0 < B := hR.trans_le hRB
  obtain ⟨hh_uc, H, hH_nonneg, hH⟩ := hasCompactSupport_and_bound_of_outer hh_cont hh_outer
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuous_iff.mp hh_uc (δ₁ / 3) (by positivity)
  have hη' : ∀ u v : ℝ, |u - v| < η → |h u - h v| < δ₁ / 3 := by
    intro u v huv
    simpa [Real.dist_eq] using hη huv
  obtain ⟨lam, hlam, hlam_real, hlam_disc⟩ :=
    exists_large_gaussian_param hR hB hη_pos hH_nonneg hδ₁ hδ₂
  obtain ⟨K, hK⟩ := exists_taylor_order_norm_aeval_sub_lt hB hBM hlam hH_nonneg
    (lt_min (by positivity : 0 < δ₁ / 3) (by positivity : 0 < δ₂ / 2)) hh_cont hH
  refine ⟨taylorGaussianPoly B lam h K, ?_, ?_⟩
  · intro x hx
    have hx_norm : ‖(x : ℂ)‖ ≤ M := by
      rw [norm_real, Real.norm_eq_abs]
      exact abs_le.mpr hx
    have htrunc : |(taylorGaussianPoly B lam h K).eval x - gaussianConvReal B lam h x| <
        δ₁ / 3 := by
      have hc := (hK (x : ℂ) hx_norm).trans_le (min_le_left _ _)
      have heq : Polynomial.aeval (x : ℂ) (taylorGaussianPoly B lam h K) -
          gaussianConvComplex B lam h (x : ℂ) =
          (((taylorGaussianPoly B lam h K).eval x - gaussianConvReal B lam h x : ℝ) : ℂ) := by
        rw [ofReal_sub, ofReal_gaussianConvReal]
        exact congrArg (· - gaussianConvComplex B lam h (x : ℂ))
          (Polynomial.aeval_ofReal (K := ℂ) (taylorGaussianPoly B lam h K) x)
      rwa [heq, norm_real, Real.norm_eq_abs] at hc
    have hconv : |gaussianConvReal B lam h x - h x| < 2 * δ₁ / 3 := by
      have hle := abs_gaussianConvReal_sub_le hlam hη_pos hδ₁ hH_nonneg hh_cont hh_outer hH hη' x
      linarith
    calc
      |(taylorGaussianPoly B lam h K).eval x - h x|
        ≤ |(taylorGaussianPoly B lam h K).eval x - gaussianConvReal B lam h x| +
            |gaussianConvReal B lam h x - h x| :=
          abs_sub_le _ (gaussianConvReal B lam h x) _
      _ < δ₁ / 3 + 2 * δ₁ / 3 := add_lt_add htrunc hconv
      _ = δ₁ := by ring
  · intro z hz
    have hzM : ‖z‖ ≤ M := hz.trans (by linarith)
    have htrunc : ‖Polynomial.aeval z (taylorGaussianPoly B lam h K) -
        gaussianConvComplex B lam h z‖ < δ₂ / 2 :=
      (hK z hzM).trans_le (min_le_right _ _)
    have hdisc : ‖gaussianConvComplex B lam h z‖ < δ₂ / 2 :=
      (norm_gaussianConvComplex_le_on_inner_disc hR hRB hlam hH_nonneg hh_inner hH hz).trans_lt
        hlam_disc
    calc
      ‖Polynomial.aeval z (taylorGaussianPoly B lam h K)‖
        = ‖(Polynomial.aeval z (taylorGaussianPoly B lam h K) - gaussianConvComplex B lam h z) +
            gaussianConvComplex B lam h z‖ := by rw [sub_add_cancel]
      _ ≤ ‖Polynomial.aeval z (taylorGaussianPoly B lam h K) - gaussianConvComplex B lam h z‖ +
            ‖gaussianConvComplex B lam h z‖ := norm_add_le _ _
      _ < δ₂ / 2 + δ₂ / 2 := add_lt_add htrunc hdisc
      _ = δ₂ := by ring


end PaperLib.Complex
