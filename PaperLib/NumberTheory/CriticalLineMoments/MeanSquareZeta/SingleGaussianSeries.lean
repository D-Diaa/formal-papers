module

public import PaperLib.NumberTheory.CriticalLineMoments.MeanSquareZeta.CutoffProfile
public import PaperLib.NumberTheory.CriticalLineMoments.MeanSquareZeta.GaussianWindowSums
public import PaperLib.NumberTheory.CriticalLineMoments.MeanSquareZeta.LogRatioPhase

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Single-Gaussian Off-Diagonal Series and Region Decomposition

This module evaluates and bounds the off-diagonal oscillatory integral weighted against a single
Gaussian transition kernel centered at `t₀ ∈ [3 * T₁ / 4, 9 * T₁ / 4]`:

1. **Shifted Gaussian Fourier transform and tail moments**:
   evaluates `∫ t : ℝ, (n / m) ^ (i * t) * (√π * G)⁻¹ * exp (-((t - t₀) ^ 2 / G ^ 2))` via
   `fourierIntegral_gaussian` and bounds both the first absolute moment `|t - t₀|` and the
   exterior complement integral on `(Ioc a b)ᶜ`.
2. **Cutoff freezing and three-region series bound**:
   freezes `cutoffTimeWeight K t` at `t = t₀` via the mean value theorem, extends `[T₁ / 2, 3 * T₁]`
   to `ℝ` to obtain `nearDiagExactTerm t₀ G p`, and splits `p : ℕ × ℕ` into
   `nearDiagFinset ⌊t₀ ^ (13 / 24)⌋₊ (L₁ / G)` (bounded by van der Corput), the high-frequency
   region `ω > L₁ / G`, and the large-index cutoff tail `p.1 ≥ ⌊t₀ ^ (13 / 24)⌋₊`.

## Main declarations

- `RiemannZeta.singleGaussianTerm`: off-diagonal integral on `[T₁ / 2, 3 * T₁]` against a single
  Gaussian transition kernel centered at `t₀`.
- `RiemannZeta.min_inv_sq_cutoff_le`: monotone upper bound comparing `(2 * π * m * n / s) ^ (-2)`
  with `(X / (m * n)) ^ 2` on `0 < s ≤ X`.
- `RiemannZeta.exists_norm_tsum_singleGaussianTerm_le`: absolute summability and subconvex bound
  for `∑' p, singleGaussianTerm T₁ t₀ G p`.
-/

@[expose] public section

open Complex Filter MeasureTheory Real Set Topology
open PaperLib.NumberTheory.CriticalLineMoments.MeanSquareZeta
open PaperLib.RiemannZeta (gaussianCutoff re_gaussianCutoff_nonneg
  exists_re_gaussianCutoff_le)

namespace RiemannZeta

/-! ### 1. Shifted Gaussian Fourier Transform and Tail Integrals -/

/-- Single-Gaussian off-diagonal oscillatory integral on `[T₁ / 2, 3 * T₁]` centered at `t₀`
with width `G`. -/
noncomputable def singleGaussianTerm (T₁ t₀ G : ℝ) (p : ℕ × ℕ) : ℂ :=
  if p.1 < p.2 then
    (((((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (Complex.I * (Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1)) : ℂ))⁻¹ *
      ∫ t in (T₁ / 2)..(3 * T₁),
        ((((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) *
          ((cutoffTimeWeight
            (2 * Real.pi * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) t : ℝ) : ℂ) *
          (((√Real.pi * G)⁻¹ * Real.exp (-((t - t₀) ^ 2 / G ^ 2)) : ℝ) : ℂ)
  else 0

/-- Definitional expansion of `RiemannZeta.singleGaussianTerm`. -/
theorem singleGaussianTerm_def (T₁ t₀ G : ℝ) (p : ℕ × ℕ) :
    singleGaussianTerm T₁ t₀ G p =
      if p.1 < p.2 then
        (((((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (Complex.I * (Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1)) : ℂ))⁻¹ *
          ∫ t in (T₁ / 2)..(3 * T₁),
            ((((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) *
              ((cutoffTimeWeight
                (2 * Real.pi * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) t : ℝ) : ℂ) *
              (((√Real.pi * G)⁻¹ * Real.exp (-((t - t₀) ^ 2 / G ^ 2)) : ℝ) : ℂ)
      else 0 :=
  rfl

private lemma integrable_osc_singleGaussian {q : ℝ} (hq : 0 < q) (t₀ : ℝ) {G : ℝ} (hG : 0 < G) :
    Integrable (fun t : ℝ ↦
      (q : ℂ) ^ ((t : ℂ) * Complex.I) *
        (((√Real.pi * G)⁻¹ * Real.exp (-((t - t₀) ^ 2 / G ^ 2)) : ℝ) : ℂ)) volume := by
  have hcont : Continuous (fun t : ℝ ↦
      (q : ℂ) ^ ((t : ℂ) * Complex.I) *
        (((√Real.pi * G)⁻¹ * Real.exp (-((t - t₀) ^ 2 / G ^ 2)) : ℝ) : ℂ)) := by
    have hc_osc : Continuous (fun t : ℝ ↦ (q : ℂ) ^ ((t : ℂ) * Complex.I)) := by
      have heq : (fun t : ℝ ↦ (q : ℂ) ^ ((t : ℂ) * Complex.I)) =
          fun t : ℝ ↦ Complex.exp ((Real.log q : ℂ) * ((t : ℂ) * Complex.I)) := by
        ext t
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne'),
          ← Complex.ofReal_log hq.le]
      rw [heq]
      fun_prop
    exact hc_osc.mul (by fun_prop)
  have hdom : Integrable
      (fun t : ℝ ↦ (√Real.pi * G)⁻¹ * Real.exp (-((t - t₀) ^ 2 / G ^ 2))) volume := by
    have hbase := integrable_exp_neg_mul_sq (b := (G ^ 2)⁻¹) (by positivity)
    have hshift := hbase.comp_sub_right t₀
    exact (hshift.const_mul (√Real.pi * G)⁻¹).congr (Eventually.of_forall fun t ↦ by
      dsimp only [Function.comp_apply]
      congr 2
      ring)
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  have hosc : ‖(q : ℂ) ^ ((t : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq,
      show ((t : ℂ) * Complex.I).re = 0 by simp, Real.rpow_zero]
  rw [norm_mul, hosc, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma integral_gaussian_fourier_shifted {q : ℝ} (hq : 0 < q) (t₀ : ℝ) {G : ℝ}
    (hG : 0 < G) :
    (∫ t : ℝ,
        (q : ℂ) ^ ((t : ℂ) * Complex.I) *
          (((√Real.pi * G)⁻¹ * Real.exp (-((t - t₀) ^ 2 / G ^ 2)) : ℝ) : ℂ)) =
      (q : ℂ) ^ ((t₀ : ℂ) * Complex.I) *
        ((Real.exp (-(G ^ 2 * Real.log q ^ 2 / 4)) : ℝ) : ℂ) := by
  set ω : ℝ := Real.log q
  set b : ℂ := (((G ^ 2)⁻¹ : ℝ) : ℂ)
  have hb_re : 0 < b.re := by
    simp only [b, ofReal_re]
    positivity
  have hcongr : (fun t : ℝ ↦
      (q : ℂ) ^ ((t : ℂ) * Complex.I) *
        (((√Real.pi * G)⁻¹ * Real.exp (-((t - t₀) ^ 2 / G ^ 2)) : ℝ) : ℂ)) =
      fun t : ℝ ↦
        (((√Real.pi * G)⁻¹ : ℝ) : ℂ) * (q : ℂ) ^ ((t₀ : ℂ) * Complex.I) *
          (Complex.exp (Complex.I * (ω : ℂ) * (((t - t₀ : ℝ)) : ℂ)) *
            Complex.exp (-b * (((t - t₀ : ℝ)) : ℂ) ^ 2)) := by
    ext t
    have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
    have hcp_t : (q : ℂ) ^ ((t : ℂ) * Complex.I) =
        (q : ℂ) ^ ((t₀ : ℂ) * Complex.I) *
          Complex.exp (Complex.I * (ω : ℂ) * (((t - t₀ : ℝ)) : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero hq_ne, Complex.cpow_def_of_ne_zero hq_ne,
        ← Complex.ofReal_log hq.le, ← Complex.exp_add]
      exact congrArg Complex.exp (by
        dsimp only [ω]
        push_cast
        ring)
    have hexp_g : ((Real.exp (-((t - t₀) ^ 2 / G ^ 2)) : ℝ) : ℂ) =
        Complex.exp (-b * (((t - t₀ : ℝ)) : ℂ) ^ 2) := by
      rw [Complex.ofReal_exp]
      congr 1
      dsimp only [b]
      push_cast
      ring
    rw [hcp_t, Complex.ofReal_mul, hexp_g]
    ring
  rw [integral_congr_ae (Eventually.of_forall (congrFun hcongr)), integral_const_mul]
  have htr := integral_sub_right_eq_self (μ := volume)
    (fun s : ℝ ↦
      Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) * Complex.exp (-b * (s : ℂ) ^ 2))
    t₀
  rw [htr, fourierIntegral_gaussian hb_re (ω : ℂ)]
  have hpi_b : (Real.pi : ℂ) / b = ((Real.pi * G ^ 2 : ℝ) : ℂ) := by
    dsimp only [b]
    rw [← Complex.ofReal_div, div_inv_eq_mul]
  have hhalf_c : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  have hsqrt_c : ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) = ((√Real.pi * G : ℝ) : ℂ) := by
    rw [hpi_b, hhalf_c, ← Complex.ofReal_cpow (by positivity : 0 ≤ Real.pi * G ^ 2),
      ← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hG.le]
  have hexp_c : Complex.exp (-(ω : ℂ) ^ 2 / (4 * b)) =
      ((Real.exp (-(G ^ 2 * ω ^ 2 / 4)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    dsimp only [b]
    push_cast
    field_simp [hG.ne']
  rw [hsqrt_c, hexp_c]
  have hmul_inv : (((√Real.pi * G)⁻¹ : ℝ) : ℂ) * ((√Real.pi * G : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
  calc (((√Real.pi * G)⁻¹ : ℝ) : ℂ) * (q : ℂ) ^ ((t₀ : ℂ) * Complex.I) *
        (((√Real.pi * G : ℝ) : ℂ) * ((Real.exp (-(G ^ 2 * ω ^ 2 / 4)) : ℝ) : ℂ))
      = ((((√Real.pi * G)⁻¹ : ℝ) : ℂ) * ((√Real.pi * G : ℝ) : ℂ)) *
          ((q : ℂ) ^ ((t₀ : ℂ) * Complex.I) *
            ((Real.exp (-(G ^ 2 * ω ^ 2 / 4)) : ℝ) : ℂ)) := by ring
    _ = (q : ℂ) ^ ((t₀ : ℂ) * Complex.I) *
          ((Real.exp (-(G ^ 2 * ω ^ 2 / 4)) : ℝ) : ℂ) := by
        rw [hmul_inv, one_mul]

private lemma integral_abs_sub_mul_gaussian_le (t₀ : ℝ) {G a b : ℝ} (hG : 0 < G) (hab : a ≤ b) :
    (∫ t in a..b,
      |t - t₀| * ((√Real.pi * G)⁻¹ * Real.exp (-((t - t₀) ^ 2 / G ^ 2)))) ≤ 2 * G := by
  have hcont_lhs : Continuous (fun t : ℝ ↦
      |t - t₀| * ((√Real.pi * G)⁻¹ * Real.exp (-((t - t₀) ^ 2 / G ^ 2)))) := by fun_prop
  have hdom : Integrable
      (fun t : ℝ ↦ (√Real.pi)⁻¹ * Real.exp (-((t - t₀) ^ 2 / (2 * G ^ 2)))) volume := by
    have hbase := integrable_exp_neg_mul_sq (b := (2 * G ^ 2)⁻¹) (by positivity)
    have hshift := hbase.comp_sub_right t₀
    exact (hshift.const_mul (√Real.pi)⁻¹).congr (Eventually.of_forall fun t ↦ by
      dsimp only [Function.comp_apply]
      congr 2
      ring)
  have hpt : ∀ t : ℝ,
      |t - t₀| * ((√Real.pi * G)⁻¹ * Real.exp (-((t - t₀) ^ 2 / G ^ 2))) ≤
        (√Real.pi)⁻¹ * Real.exp (-((t - t₀) ^ 2 / (2 * G ^ 2))) := by
    intro t
    set u : ℝ := (t - t₀) / G
    have habs_t : |t - t₀| = G * |u| := by
      dsimp only [u]
      rw [abs_div, abs_of_pos hG]
      field_simp [hG.ne']
    have hu_sq : (t - t₀) ^ 2 / G ^ 2 = u ^ 2 := by
      dsimp only [u]
      rw [div_pow]
    have hu_half : (t - t₀) ^ 2 / (2 * G ^ 2) = u ^ 2 / 2 := by
      dsimp only [u]
      rw [div_pow]
      ring
    have hu_le_exp : |u| * Real.exp (-(u ^ 2)) ≤ Real.exp (-(u ^ 2 / 2)) := by
      have hquad : |u| ≤ u ^ 2 / 2 + 1 := by
        have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
        nlinarith [sq_nonneg (|u| - 1), abs_nonneg u]
      have hexp_u : |u| ≤ Real.exp (u ^ 2 / 2) := hquad.trans (Real.add_one_le_exp (u ^ 2 / 2))
      calc |u| * Real.exp (-(u ^ 2))
          ≤ Real.exp (u ^ 2 / 2) * Real.exp (-(u ^ 2)) :=
            mul_le_mul_of_nonneg_right hexp_u (Real.exp_pos _).le
        _ = Real.exp (-(u ^ 2 / 2)) := by
            rw [← Real.exp_add]
            congr 1
            ring
    rw [habs_t, hu_sq, hu_half]
    have hcancel : G * (√Real.pi * G)⁻¹ = (√Real.pi)⁻¹ := by
      rw [mul_inv]
      field_simp [hG.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
    calc (G * |u|) * ((√Real.pi * G)⁻¹ * Real.exp (-(u ^ 2)))
        = (G * (√Real.pi * G)⁻¹) * (|u| * Real.exp (-(u ^ 2))) := by ring
      _ = (√Real.pi)⁻¹ * (|u| * Real.exp (-(u ^ 2))) := by rw [hcancel]
      _ ≤ (√Real.pi)⁻¹ * Real.exp (-(u ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hu_le_exp (by positivity)
  rw [intervalIntegral.integral_of_le hab]
  have h1 : (∫ t in Set.Ioc a b,
      |t - t₀| * ((√Real.pi * G)⁻¹ * Real.exp (-((t - t₀) ^ 2 / G ^ 2)))) ≤
      ∫ t in Set.Ioc a b, (√Real.pi)⁻¹ * Real.exp (-((t - t₀) ^ 2 / (2 * G ^ 2))) :=
    setIntegral_mono_on hcont_lhs.integrableOn_Ioc hdom.integrableOn
      measurableSet_Ioc fun t _ ↦ hpt t
  have h2 := setIntegral_le_integral (s := Set.Ioc a b) hdom
    (Eventually.of_forall fun _ ↦ by positivity)
  have hval : (∫ t : ℝ, (√Real.pi)⁻¹ * Real.exp (-((t - t₀) ^ 2 / (2 * G ^ 2)))) = √2 * G := by
    rw [integral_const_mul]
    have htr := integral_sub_right_eq_self (μ := volume)
      (fun s : ℝ ↦ Real.exp (-(s ^ 2 / (2 * G ^ 2)))) t₀
    rw [htr]
    have hc : (∫ s : ℝ, Real.exp (-(s ^ 2 / (2 * G ^ 2)))) =
        ∫ s : ℝ, Real.exp (-(2 * G ^ 2)⁻¹ * s ^ 2) :=
      integral_congr_ae (Eventually.of_forall fun s ↦ congrArg Real.exp (by ring))
    rw [hc, integral_gaussian (2 * G ^ 2)⁻¹, div_inv_eq_mul,
      show Real.pi * (2 * G ^ 2) = 2 * Real.pi * G ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_sq hG.le]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hsqrt2_le : √2 ≤ (2 : ℝ) := by
    rw [← Real.sqrt_sq zero_le_two]
    exact Real.sqrt_le_sqrt (by norm_num)
  calc (∫ t in Set.Ioc a b,
        |t - t₀| * ((√Real.pi * G)⁻¹ * Real.exp (-((t - t₀) ^ 2 / G ^ 2))))
      ≤ √2 * G := h1.trans (h2.trans_eq hval)
    _ ≤ 2 * G := mul_le_mul_of_nonneg_right hsqrt2_le hG.le

private lemma integral_compl_Ioc_gaussian_le {a b t₀ G L₁ : ℝ} (hG : 0 < G) (hL₁ : 0 ≤ L₁)
    (ha : a ≤ t₀ - G * L₁) (hb : t₀ + G * L₁ ≤ b) :
    (∫ t in (Set.Ioc a b)ᶜ, (√Real.pi * G)⁻¹ * Real.exp (-((t - t₀) ^ 2 / G ^ 2))) ≤
      2 * Real.exp (-(L₁ ^ 2 / 2)) := by
  have hint_src : Integrable
      (fun t : ℝ ↦ (√Real.pi * G)⁻¹ * Real.exp (-((t - t₀) ^ 2 / G ^ 2))) volume := by
    have hbase := integrable_exp_neg_mul_sq (b := (G ^ 2)⁻¹) (by positivity)
    exact ((hbase.comp_sub_right t₀).const_mul (√Real.pi * G)⁻¹).congr
      (Eventually.of_forall fun t ↦ by
        dsimp only [Function.comp_apply]
        congr 2
        ring)
  have hint_dom : Integrable
      (fun t : ℝ ↦ Real.exp (-(L₁ ^ 2 / 2)) *
        ((√Real.pi)⁻¹ * (1 / G) * Real.exp (-((t - t₀) ^ 2 / (2 * G ^ 2))))) volume := by
    have hbase := integrable_exp_neg_mul_sq (b := (2 * G ^ 2)⁻¹) (by positivity)
    exact ((hbase.comp_sub_right t₀).const_mul
      (Real.exp (-(L₁ ^ 2 / 2)) * ((√Real.pi)⁻¹ * (1 / G)))).congr
      (Eventually.of_forall fun t ↦ by
        have hexp_eq : -(2 * G ^ 2)⁻¹ * (t - t₀) ^ 2 = -((t - t₀) ^ 2 / (2 * G ^ 2)) := by
          rw [div_eq_mul_inv]
          ring
        dsimp only [Function.comp_apply]
        rw [hexp_eq, mul_assoc])
  have hpt : ∀ t ∈ (Set.Ioc a b)ᶜ,
      (√Real.pi * G)⁻¹ * Real.exp (-((t - t₀) ^ 2 / G ^ 2)) ≤
        Real.exp (-(L₁ ^ 2 / 2)) *
          ((√Real.pi)⁻¹ * (1 / G) * Real.exp (-((t - t₀) ^ 2 / (2 * G ^ 2)))) := by
    intro t ht
    rw [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    have hdist : G * L₁ ≤ |t - t₀| := by
      rcases ht with h1 | h2
      · have hle : t - t₀ ≤ -(G * L₁) := by linarith
        linarith [neg_le_abs (t - t₀)]
      · have hge : G * L₁ ≤ t - t₀ := by linarith
        exact hge.trans (le_abs_self _)
    have hsq : L₁ ^ 2 ≤ (t - t₀) ^ 2 / G ^ 2 := by
      have hp := pow_le_pow_left₀ (by positivity) hdist 2
      rw [mul_pow, sq_abs] at hp
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hexp : Real.exp (-((t - t₀) ^ 2 / G ^ 2)) ≤
        Real.exp (-(L₁ ^ 2 / 2)) * Real.exp (-((t - t₀) ^ 2 / (2 * G ^ 2))) := by
      rw [← Real.exp_add]
      have hdiv2 : (t - t₀) ^ 2 / (2 * G ^ 2) = ((t - t₀) ^ 2 / G ^ 2) / 2 :=
        div_mul_eq_div_div_swap _ _ _
      rw [hdiv2]
      exact Real.exp_le_exp.mpr (by linarith)
    calc (√Real.pi * G)⁻¹ * Real.exp (-((t - t₀) ^ 2 / G ^ 2))
        ≤ (√Real.pi * G)⁻¹ *
            (Real.exp (-(L₁ ^ 2 / 2)) * Real.exp (-((t - t₀) ^ 2 / (2 * G ^ 2)))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = Real.exp (-(L₁ ^ 2 / 2)) *
            ((√Real.pi)⁻¹ * (1 / G) * Real.exp (-((t - t₀) ^ 2 / (2 * G ^ 2)))) := by
          rw [mul_inv, one_div]
          ring
  have h1 := setIntegral_mono_on hint_src.integrableOn hint_dom.integrableOn
    measurableSet_Ioc.compl hpt
  have h2 := setIntegral_le_integral (s := (Set.Ioc a b)ᶜ) hint_dom
    (Eventually.of_forall fun _ ↦ by positivity)
  have hval : (∫ t : ℝ, Real.exp (-(L₁ ^ 2 / 2)) *
      ((√Real.pi)⁻¹ * (1 / G) * Real.exp (-((t - t₀) ^ 2 / (2 * G ^ 2))))) =
      √2 * Real.exp (-(L₁ ^ 2 / 2)) := by
    rw [integral_const_mul, integral_const_mul]
    have htr := integral_sub_right_eq_self (μ := volume)
      (fun s : ℝ ↦ Real.exp (-(s ^ 2 / (2 * G ^ 2)))) t₀
    rw [htr]
    have hc : (∫ s : ℝ, Real.exp (-(s ^ 2 / (2 * G ^ 2)))) =
        ∫ s : ℝ, Real.exp (-(2 * G ^ 2)⁻¹ * s ^ 2) :=
      integral_congr_ae (Eventually.of_forall fun s ↦ congrArg Real.exp (by ring))
    rw [hc, integral_gaussian (2 * G ^ 2)⁻¹, div_inv_eq_mul,
      show Real.pi * (2 * G ^ 2) = 2 * Real.pi * G ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_sq hG.le]
    field_simp [hG.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hsqrt2_le : √2 ≤ (2 : ℝ) := by
    rw [← Real.sqrt_sq zero_le_two]
    exact Real.sqrt_le_sqrt (by norm_num)
  calc (∫ t in (Set.Ioc a b)ᶜ, (√Real.pi * G)⁻¹ * Real.exp (-((t - t₀) ^ 2 / G ^ 2)))
      ≤ √2 * Real.exp (-(L₁ ^ 2 / 2)) := h1.trans (h2.trans_eq hval)
    _ ≤ 2 * Real.exp (-(L₁ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right hsqrt2_le (Real.exp_pos _).le

/-! ### 2. Single-Gaussian Sum Approximation and Region Decomposition -/

/-- Monotone upper bound comparing `min(1, (2 * π * m1 * n1 / s) ^ (-2))` with
`min(1, (X / (m1 * n1)) ^ 2)` for `0 < s ≤ X` and `m1, n1 > 0`. -/
theorem min_inv_sq_cutoff_le {X s m1 n1 : ℝ} (hs_pos : 0 < s) (hsX : s ≤ X)
    (hm1 : 0 < m1) (hn1 : 0 < n1) :
    min 1 ((2 * Real.pi * (m1 * n1) / s) ^ (-2 : ℝ)) ≤
      min 1 ((X / (m1 * n1)) ^ 2) := by
  refine min_le_min_left 1 ?_
  have hpi1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hprod_pos : 0 < m1 * n1 := mul_pos hm1 hn1
  have hu_pos : 0 < 2 * Real.pi * (m1 * n1) / s := by positivity
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_pos.le, Real.rpow_natCast,
    ← inv_pow, inv_div]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  have h1 : s / (2 * Real.pi * (m1 * n1)) ≤ X / (2 * Real.pi * (m1 * n1)) :=
    div_le_div_of_nonneg_right hsX (by positivity)
  have h2 : X / (2 * Real.pi * (m1 * n1)) ≤ X / (m1 * n1) :=
    div_le_div_of_nonneg_left (hs_pos.le.trans hsX) hprod_pos
      (le_mul_of_one_le_left hprod_pos.le hpi1)
  exact h1.trans h2

private lemma norm_singleGaussianTerm_sub_nearDiagExactTerm_le
    {C_Φ C_d : ℝ} (hC_Φ : 0 < C_Φ) (hC_d : 0 < C_d)
    (hΦ_bd : ∀ u : ℝ, 0 < u → (gaussianCutoff u).re ≤ C_Φ * min 1 (u ^ (-2 : ℝ)))
    (hd1_bd : ∀ K t : ℝ, 0 < K → 0 < t →
      |cutoffTimeDeriv1 K t| ≤ (C_d / t) * min 1 ((K / t) ^ (-2 : ℝ)))
    {T₁ t₀ G L₁ : ℝ} (hT₁ : 400 ≤ T₁) (ht₀_lo : 3 * T₁ / 4 ≤ t₀) (ht₀_hi : t₀ ≤ 9 * T₁ / 4)
    (hG : 1 ≤ G) (hL₁ : 0 ≤ L₁) (hGL : G * L₁ ≤ T₁ / 8) (p : ℕ × ℕ) :
    ‖singleGaussianTerm T₁ t₀ G p - nearDiagExactTerm t₀ G (p.1 + 1, p.2 + 1)‖ ≤
      (4 * C_d * G / T₁ + 2 * C_Φ * Real.exp (-(L₁ ^ 2 / 2))) *
        if p.1 < p.2 then
          (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
            min 1 ((3 * T₁ / (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) ^ 2) /
            Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1))
        else 0 := by
  have hG_pos : 0 < G := by linarith
  have hab : T₁ / 2 ≤ 3 * T₁ := by linarith
  by_cases hp : p.1 < p.2
  · simp only [hp, ↓reduceIte]
    set m1 : ℝ := (p.1 : ℝ) + 1
    set n1 : ℝ := (p.2 : ℝ) + 1
    have hm1 : 0 < m1 := by positivity
    have hn1 : 0 < n1 := by positivity
    have hq_gt1 : 1 < n1 / m1 := (one_lt_div hm1).mpr (by
      dsimp only [m1, n1]
      exact_mod_cast Nat.succ_lt_succ hp)
    have hq_pos : 0 < n1 / m1 := zero_lt_one.trans hq_gt1
    set ω : ℝ := Real.log (n1 / m1)
    have hω_pos : 0 < ω := Real.log_pos hq_gt1
    set K : ℝ := 2 * Real.pi * (m1 * n1)
    have hK_pos : 0 < K := by positivity
    let ψ : ℝ → ℝ := fun t ↦ (√Real.pi * G)⁻¹ * Real.exp (-((t - t₀) ^ 2 / G ^ 2))
    let osc : ℝ → ℂ := fun t ↦ ((n1 / m1 : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)
    have hosc_norm : ∀ t : ℝ, ‖osc t‖ = 1 := fun t ↦ by
      dsimp only [osc]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hq_pos,
        show ((t : ℂ) * Complex.I).re = 0 by simp, Real.rpow_zero]
    have hosc_cont : Continuous osc := by
      have heq : osc = fun t : ℝ ↦ Complex.exp ((ω : ℂ) * ((t : ℂ) * Complex.I)) := by
        ext t
        dsimp only [osc, ω]
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq_pos.ne'),
          ← Complex.ofReal_log hq_pos.le]
      rw [heq]
      fun_prop
    -- Express `nearDiagExactTerm` via the whole-line Gaussian Fourier integral
    have hexact_eq : nearDiagExactTerm t₀ G (p.1 + 1, p.2 + 1) =
        (((m1 * n1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (Complex.I * (ω : ℂ))⁻¹ *
          ((cutoffTimeWeight K t₀ : ℝ) : ℂ) * ∫ t : ℝ, osc t * ((ψ t : ℝ) : ℂ) := by
      rw [nearDiagExactTerm_def]
      have hp1 : 1 ≤ p.1 + 1 ∧ p.1 + 1 < p.2 + 1 := ⟨Nat.succ_pos _, Nat.succ_lt_succ hp⟩
      rw [ite_eq_left hp1]
      dsimp only [osc, ψ]
      have hwt : cutoffTimeWeight K t₀ = (gaussianCutoff (K / t₀)).re := rfl
      rw [integral_gaussian_fourier_shifted hq_pos t₀ hG_pos, hwt]
      dsimp only [m1, n1, ω, K]
      push_cast
      field_simp [Complex.I_ne_zero, (Complex.ofReal_ne_zero.mpr hω_pos.ne')]
    have hint_full : Integrable (fun t : ℝ ↦ osc t * ((ψ t : ℝ) : ℂ)) volume :=
      integrable_osc_singleGaussian hq_pos t₀ hG_pos
    have hpart_int := (integral_add_compl (s := Set.Ioc (T₁ / 2) (3 * T₁))
      measurableSet_Ioc hint_full).symm
    rw [← intervalIntegral.integral_of_le hab] at hpart_int
    have hsg_eq : singleGaussianTerm T₁ t₀ G p =
        (((m1 * n1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (Complex.I * (ω : ℂ))⁻¹ *
          ∫ t in (T₁ / 2)..(3 * T₁),
            osc t * ((cutoffTimeWeight K t : ℝ) : ℂ) * ((ψ t : ℝ) : ℂ) := by
      rw [singleGaussianTerm_def]
      simp only [hp, ↓reduceIte]
      rfl
    have hc_wt : ContinuousOn (cutoffTimeWeight K) (Set.uIcc (T₁ / 2) (3 * T₁)) := by
      rw [Set.uIcc_of_le hab]
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      exact (hasDerivAt_cutoffTimeWeight hK_pos ht_pos).continuousAt.continuousWithinAt
    have hint1 : IntervalIntegrable
        (fun t : ℝ ↦ osc t * ((cutoffTimeWeight K t : ℝ) : ℂ) * ((ψ t : ℝ) : ℂ))
        volume (T₁ / 2) (3 * T₁) := by
      refine ContinuousOn.intervalIntegrable ?_
      exact (hosc_cont.continuousOn.mul
        (Complex.continuous_ofReal.comp_continuousOn hc_wt)).mul (by fun_prop)
    have hint2 : IntervalIntegrable
        (fun t : ℝ ↦ ((cutoffTimeWeight K t₀ : ℝ) : ℂ) * (osc t * ((ψ t : ℝ) : ℂ)))
        volume (T₁ / 2) (3 * T₁) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hdiff_id : singleGaussianTerm T₁ t₀ G p - nearDiagExactTerm t₀ G (p.1 + 1, p.2 + 1) =
        (((m1 * n1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (Complex.I * (ω : ℂ))⁻¹ *
          ((∫ t in (T₁ / 2)..(3 * T₁),
              osc t * (((cutoffTimeWeight K t - cutoffTimeWeight K t₀ : ℝ)) : ℂ) *
                ((ψ t : ℝ) : ℂ)) -
            ((cutoffTimeWeight K t₀ : ℝ) : ℂ) *
              ∫ t in (Set.Ioc (T₁ / 2) (3 * T₁))ᶜ, osc t * ((ψ t : ℝ) : ℂ)) := by
      have hint_sub : (∫ t in (T₁ / 2)..(3 * T₁),
            osc t * ((cutoffTimeWeight K t : ℝ) : ℂ) * ((ψ t : ℝ) : ℂ)) -
          ((cutoffTimeWeight K t₀ : ℝ) : ℂ) *
            ∫ t in (T₁ / 2)..(3 * T₁), osc t * ((ψ t : ℝ) : ℂ) =
          ∫ t in (T₁ / 2)..(3 * T₁),
            osc t * (((cutoffTimeWeight K t - cutoffTimeWeight K t₀ : ℝ)) : ℂ) *
              ((ψ t : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hint1 hint2]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        push_cast
        ring
      rw [hsg_eq, hexact_eq, hpart_int, ← hint_sub]
      ring
    rw [hdiff_id, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hω_pos.le]
    -- Bound the cutoff-freeze error on `[T₁ / 2, 3 * T₁]` via MVT
    let M_d : ℝ := (2 * C_d / T₁) * min 1 ((3 * T₁ / (m1 * n1)) ^ 2)
    have hM_d_nn : 0 ≤ M_d := by
      dsimp only [M_d]
      positivity
    have hmvt : ∀ t ∈ Set.Icc (T₁ / 2) (3 * T₁),
        |cutoffTimeWeight K t - cutoffTimeWeight K t₀| ≤ M_d * |t - t₀| := by
      have ht₀_mem : t₀ ∈ Set.Icc (T₁ / 2) (3 * T₁) := ⟨by linarith, by linarith⟩
      have hd_on : ∀ s ∈ Set.Icc (T₁ / 2) (3 * T₁),
          HasDerivWithinAt (cutoffTimeWeight K) (cutoffTimeDeriv1 K s)
            (Set.Icc (T₁ / 2) (3 * T₁)) s :=
        fun s hs ↦ (hasDerivAt_cutoffTimeWeight hK_pos (by linarith [hs.1])).hasDerivWithinAt
      have hbd_on : ∀ s ∈ Set.Icc (T₁ / 2) (3 * T₁), ‖cutoffTimeDeriv1 K s‖ ≤ M_d := by
        intro s hs
        have hs_pos : 0 < s := by linarith [hs.1]
        rw [Real.norm_eq_abs]
        have h1 := hd1_bd K s hK_pos hs_pos
        have h2 : C_d / s ≤ 2 * C_d / T₁ := by
          rw [div_le_div_iff₀ hs_pos (by linarith)]
          nlinarith [hs.1, hC_d]
        have h3 := min_inv_sq_cutoff_le hs_pos hs.2 hm1 hn1
        exact h1.trans (mul_le_mul h2 h3 (by positivity) (by positivity))
      intro t ht
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := cutoffTimeWeight K) (f' := cutoffTimeDeriv1 K) (s := Set.Icc (T₁ / 2) (3 * T₁))
        hd_on hbd_on (convex_Icc _ _) ht₀_mem ht
      simpa only [Real.norm_eq_abs, abs_sub_comm] using h
    have hfreeze_le : ‖∫ t in (T₁ / 2)..(3 * T₁),
        osc t * (((cutoffTimeWeight K t - cutoffTimeWeight K t₀ : ℝ)) : ℂ) * ((ψ t : ℝ) : ℂ)‖ ≤
        (4 * C_d * G / T₁) * min 1 ((3 * T₁ / (m1 * n1)) ^ 2) := by
      have hdom_int : IntervalIntegrable (fun t : ℝ ↦ M_d * (|t - t₀| * ψ t))
          volume (T₁ / 2) (3 * T₁) :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have hle1 : ‖∫ t in (T₁ / 2)..(3 * T₁),
          osc t * (((cutoffTimeWeight K t - cutoffTimeWeight K t₀ : ℝ)) : ℂ) *
            ((ψ t : ℝ) : ℂ)‖ ≤
          ∫ t in (T₁ / 2)..(3 * T₁), M_d * (|t - t₀| * ψ t) :=
        intervalIntegral.norm_integral_le_of_norm_le hab
          (Eventually.of_forall fun t ht ↦ by
            have ht_Icc := Set.Ioc_subset_Icc_self ht
            have hψ_nn : 0 ≤ ψ t := by
              dsimp only [ψ]
              positivity
            rw [norm_mul, norm_mul, hosc_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_real, Real.norm_of_nonneg hψ_nn]
            exact (mul_le_mul_of_nonneg_right (hmvt t ht_Icc) hψ_nn).trans_eq (mul_assoc _ _ _))
          hdom_int
      rw [intervalIntegral.integral_const_mul] at hle1
      have hmom := integral_abs_sub_mul_gaussian_le t₀ hG_pos hab
      calc ‖∫ t in (T₁ / 2)..(3 * T₁),
              osc t * (((cutoffTimeWeight K t - cutoffTimeWeight K t₀ : ℝ)) : ℂ) *
                ((ψ t : ℝ) : ℂ)‖
          ≤ M_d * (2 * G) := hle1.trans (mul_le_mul_of_nonneg_left hmom hM_d_nn)
        _ = (4 * C_d * G / T₁) * min 1 ((3 * T₁ / (m1 * n1)) ^ 2) := by
            dsimp only [M_d]
            ring
    -- Bound the Gaussian exterior complement integral
    have hwt_t₀_le : |cutoffTimeWeight K t₀| ≤ C_Φ * min 1 ((3 * T₁ / (m1 * n1)) ^ 2) := by
      have hwt : cutoffTimeWeight K t₀ = (gaussianCutoff (K / t₀)).re := rfl
      rw [hwt]
      have ht₀_pos : 0 < t₀ := by linarith
      have hu_pos : 0 < K / t₀ := div_pos hK_pos ht₀_pos
      rw [abs_of_nonneg (re_gaussianCutoff_nonneg hu_pos)]
      exact (hΦ_bd _ hu_pos).trans (mul_le_mul_of_nonneg_left
        (min_inv_sq_cutoff_le ht₀_pos (by linarith) hm1 hn1) hC_Φ.le)
    have hcompl_le : ‖((cutoffTimeWeight K t₀ : ℝ) : ℂ) *
        ∫ t in (Set.Ioc (T₁ / 2) (3 * T₁))ᶜ, osc t * ((ψ t : ℝ) : ℂ)‖ ≤
        (2 * C_Φ * Real.exp (-(L₁ ^ 2 / 2))) * min 1 ((3 * T₁ / (m1 * n1)) ^ 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hint_norm : ‖∫ t in (Set.Ioc (T₁ / 2) (3 * T₁))ᶜ, osc t * ((ψ t : ℝ) : ℂ)‖ ≤
          2 * Real.exp (-(L₁ ^ 2 / 2)) := by
        refine (norm_integral_le_integral_norm _).trans ?_
        have hcongr : (∫ t in (Set.Ioc (T₁ / 2) (3 * T₁))ᶜ, ‖osc t * ((ψ t : ℝ) : ℂ)‖) =
            ∫ t in (Set.Ioc (T₁ / 2) (3 * T₁))ᶜ, ψ t := by
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          dsimp only
          have hψ_nn : 0 ≤ ψ t := by
            dsimp only [ψ]
            positivity
          rw [norm_mul, hosc_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg hψ_nn]
        rw [hcongr]
        exact integral_compl_Ioc_gaussian_le hG_pos hL₁ (by linarith) (by linarith)
      calc |cutoffTimeWeight K t₀| *
            ‖∫ t in (Set.Ioc (T₁ / 2) (3 * T₁))ᶜ, osc t * ((ψ t : ℝ) : ℂ)‖
          ≤ (C_Φ * min 1 ((3 * T₁ / (m1 * n1)) ^ 2)) * (2 * Real.exp (-(L₁ ^ 2 / 2))) :=
            mul_le_mul hwt_t₀_le hint_norm (norm_nonneg _) (by positivity)
        _ = (2 * C_Φ * Real.exp (-(L₁ ^ 2 / 2))) * min 1 ((3 * T₁ / (m1 * n1)) ^ 2) := by ring
    have htri := (norm_sub_le _ _).trans (add_le_add hfreeze_le hcompl_le)
    calc (m1 * n1) ^ (-(1 / 2 : ℝ)) * ω⁻¹ *
          ‖(∫ t in (T₁ / 2)..(3 * T₁),
              osc t * (((cutoffTimeWeight K t - cutoffTimeWeight K t₀ : ℝ)) : ℂ) *
                ((ψ t : ℝ) : ℂ)) -
            ((cutoffTimeWeight K t₀ : ℝ) : ℂ) *
              ∫ t in (Set.Ioc (T₁ / 2) (3 * T₁))ᶜ, osc t * ((ψ t : ℝ) : ℂ)‖
        ≤ (m1 * n1) ^ (-(1 / 2 : ℝ)) * ω⁻¹ *
            ((4 * C_d * G / T₁) * min 1 ((3 * T₁ / (m1 * n1)) ^ 2) +
              (2 * C_Φ * Real.exp (-(L₁ ^ 2 / 2))) * min 1 ((3 * T₁ / (m1 * n1)) ^ 2)) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = (4 * C_d * G / T₁ + 2 * C_Φ * Real.exp (-(L₁ ^ 2 / 2))) *
            ((m1 * n1) ^ (-(1 / 2 : ℝ)) * min 1 ((3 * T₁ / (m1 * n1)) ^ 2) / ω) := by
          rw [div_eq_mul_inv]
          ring
  · simp [singleGaussianTerm_def, nearDiagExactTerm_def, hp]

private lemma sum_tail_rpow_twenty_seven_le {K : ℕ} (hK : 1 ≤ K) (B : ℕ) :
    (∑ m ∈ Finset.range B, if K ≤ m then ((m : ℝ) + 1) ^ (-27 : ℝ) else 0) ≤
      (K : ℝ) ^ (-26 : ℝ) := by
  have hterm : ∀ j < B,
      ((K + 1 + j : ℕ) : ℝ) ^ (-27 : ℝ) ≤
        ∫ x in ((K + j : ℕ) : ℝ)..((K + (j + 1) : ℕ) : ℝ), x ^ (-27 : ℝ) := by
    intro j _
    have hab : ((K + j : ℕ) : ℝ) ≤ ((K + (j + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    have hconst : ((K + 1 + j : ℕ) : ℝ) ^ (-27 : ℝ) =
        ∫ _ in ((K + j : ℕ) : ℝ)..((K + (j + 1) : ℕ) : ℝ),
          ((K + 1 + j : ℕ) : ℝ) ^ (-27 : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have h1 : ((K + (j + 1) : ℕ) : ℝ) - ((K + j : ℕ) : ℝ) = 1 := by
        push_cast
        ring
      rw [h1, one_mul]
    rw [hconst]
    refine intervalIntegral.integral_mono_on hab intervalIntegrable_const ?_ fun x hx ↦ ?_
    · refine (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl ?_).intervalIntegrable
      rw [Set.uIcc_of_le hab] at hx
      have hKj_pos : (0 : ℝ) < ((K + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K + j)
      simp only [id_eq]
      exact ne_of_gt (by linarith [hx.1])
    · have hKj_pos : (0 : ℝ) < ((K + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K + j)
      have hx_le : x ≤ ((K + 1 + j : ℕ) : ℝ) := by
        have heq : K + 1 + j = K + (j + 1) := by omega
        rw [heq]
        exact hx.2
      exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hx_le (by norm_num)
  have hsum_int : (∑ j ∈ Finset.range B,
      ∫ x in ((K + j : ℕ) : ℝ)..((K + (j + 1) : ℕ) : ℝ), x ^ (-27 : ℝ)) =
      ∫ x in (K : ℝ)..((K + B : ℕ) : ℝ), x ^ (-27 : ℝ) := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j : ℕ ↦ ((K + j : ℕ) : ℝ)) (n := B) (f := fun x : ℝ ↦ x ^ (-27 : ℝ))
      (μ := volume) fun j _ ↦ by
        refine (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl ?_).intervalIntegrable
        rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ _)] at hx
        have hKj_pos : (0 : ℝ) < ((K + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K + j)
        simp only [id_eq]
        exact ne_of_gt (by linarith [hx.1])
    simpa using hadj
  have heval : (∫ x in (K : ℝ)..((K + B : ℕ) : ℝ), x ^ (-27 : ℝ)) ≤ (K : ℝ) ^ (-26 : ℝ) := by
    rw [integral_rpow (Or.inr ⟨by norm_num, fun h0 ↦ by
      rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_add_right K B)] at h0
      have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
      linarith [h0.1]⟩), show (-27 : ℝ) + 1 = -26 by norm_num]
    have hKB_nn : 0 ≤ (((K + B : ℕ) : ℝ)) ^ (-26 : ℝ) := by positivity
    have hK_nn : 0 ≤ (K : ℝ) ^ (-26 : ℝ) := by positivity
    linarith
  rw [← Finset.sum_filter]
  have hsub : (Finset.range B).filter (K ≤ ·) ⊆ (Finset.range B).image (K + ·) := by
    intro m hm
    obtain ⟨hmB, hKm⟩ := Finset.mem_filter.mp hm
    rw [Finset.mem_range] at hmB
    exact Finset.mem_image.mpr ⟨m - K, Finset.mem_range.mpr (by omega), by omega⟩
  have himg : (∑ m ∈ (Finset.range B).image (K + ·), ((m : ℝ) + 1) ^ (-27 : ℝ)) =
      ∑ j ∈ Finset.range B, ((K + 1 + j : ℕ) : ℝ) ^ (-27 : ℝ) := by
    rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : ((K + j : ℕ) : ℝ) + 1 = ((K + 1 + j : ℕ) : ℝ) := by
      push_cast
      ring
    rw [heq]
  have h1 : (∑ m ∈ (Finset.range B).filter (K ≤ ·), ((m : ℝ) + 1) ^ (-27 : ℝ)) ≤
      ∑ m ∈ (Finset.range B).image (K + ·), ((m : ℝ) + 1) ^ (-27 : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  exact h1.trans (himg.trans_le
    ((Finset.sum_le_sum fun j hj ↦ hterm j (Finset.mem_range.mp hj)).trans
      (hsum_int.trans_le heval)))

private lemma exists_norm_sum_nearDiag_zeroIndexed_le :
    ∃ C_reg3 : ℝ, 0 < C_reg3 ∧ ∀ (t₀ G L₁ : ℝ),
      100 ≤ t₀ → 1 ≤ G → 1 ≤ L₁ → L₁ / G ≤ 1 / 4 →
        ‖∑ p ∈ (Finset.range ⌊t₀ ^ (13 / 24 : ℝ)⌋₊ ×ˢ
              Finset.range (2 * ⌊t₀ ^ (13 / 24 : ℝ)⌋₊)).filter
              (fun p ↦ p.1 < p.2 ∧ Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1)) ≤ L₁ / G),
            nearDiagExactTerm t₀ G (p.1 + 1, p.2 + 1)‖ ≤
          C_reg3 * (√(t₀ * L₁ / G) * Real.log t₀ + t₀ ^ (1 / 12 : ℝ) * Real.log t₀) := by
  obtain ⟨C_base, hC_base, hbd⟩ := exists_norm_sum_nearDiagFinset_le
  refine ⟨2 * C_base, by positivity, fun t₀ G L₁ ht₀ hG hL₁ hrat_q ↦ ?_⟩
  have ht₀_pos : 0 < t₀ := by linarith
  set N₀ : ℕ := ⌊t₀ ^ (13 / 24 : ℝ)⌋₊
  have hN₀_ge1 : 1 ≤ N₀ := Nat.floor_pos.mpr (Real.one_le_rpow (by linarith) (by norm_num))
  have hreindex :
      (∑ p ∈ (Finset.range N₀ ×ˢ Finset.range (2 * N₀)).filter
          (fun p ↦ p.1 < p.2 ∧ Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1)) ≤ L₁ / G),
        nearDiagExactTerm t₀ G (p.1 + 1, p.2 + 1)) =
      ∑ q ∈ nearDiagFinset N₀ (L₁ / G), nearDiagExactTerm t₀ G q := by
    refine Finset.sum_nbij' (fun p ↦ (p.1 + 1, p.2 + 1)) (fun q ↦ (q.1 - 1, q.2 - 1))
      (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
    · obtain ⟨hp_prod, hp_lt, hp_log⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_prod
      rw [Finset.mem_range] at hp1 hp2
      rw [nearDiagFinset_def]
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.succ_pos _, hp1⟩, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, hp2⟩⟩,
        ⟨Nat.succ_lt_succ hp_lt, ?_⟩⟩
      simpa [Nat.cast_add, Nat.cast_one] using hp_log
    · rw [nearDiagFinset_def] at hq
      obtain ⟨hq_prod, hq_lt, hq_log⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq_prod
      rw [Finset.mem_Icc] at hq1 hq2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
        ⟨by omega, ?_⟩⟩
      have heq1 : (((q.1 - 1 : ℕ) : ℝ) + 1) = (q.1 : ℝ) := by
        exact_mod_cast (show q.1 - 1 + 1 = q.1 by omega)
      have heq2 : (((q.2 - 1 : ℕ) : ℝ) + 1) = (q.2 : ℝ) := by
        exact_mod_cast (show q.2 - 1 + 1 = q.2 by omega)
      rwa [heq1, heq2]
    · ext <;> dsimp only <;> omega
    · rw [nearDiagFinset_def] at hq
      obtain ⟨hq_prod, _⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq_prod
      rw [Finset.mem_Icc] at hq1 hq2
      ext <;> dsimp only <;> omega
  rw [hreindex]
  have hr := hbd t₀ G N₀ (L₁ / G) ht₀_pos hN₀_ge1 (div_pos (by linarith) (by linarith)) hrat_q
  have hlog_t₀_ge1 : 1 ≤ Real.log t₀ := by
    have he : Real.exp 1 ≤ t₀ := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log t₀ := Real.log_le_log (Real.exp_pos 1) he
  have hN₀_le_rpow : (N₀ : ℝ) ≤ t₀ ^ (13 / 24 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg ht₀_pos.le _)
  have hN₀_le_t₀ : (N₀ : ℝ) ≤ t₀ := by
    refine hN₀_le_rpow.trans ?_
    calc t₀ ^ (13 / 24 : ℝ) ≤ t₀ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = t₀ := Real.rpow_one t₀
  have hone_add_log_N₀ : 1 + Real.log (N₀ : ℝ) ≤ 2 * Real.log t₀ := by
    have h1 : Real.log (N₀ : ℝ) ≤ Real.log t₀ :=
      Real.log_le_log (Nat.cast_pos.mpr hN₀_ge1) hN₀_le_t₀
    linarith
  have hN₀_sq_div : (N₀ : ℝ) ^ 2 / t₀ ≤ t₀ ^ (1 / 12 : ℝ) := by
    have hsq : (N₀ : ℝ) ^ 2 ≤ t₀ ^ (13 / 12 : ℝ) := by
      calc (N₀ : ℝ) ^ 2 ≤ (t₀ ^ (13 / 24 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hN₀_le_rpow 2
        _ = t₀ ^ (13 / 12 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul ht₀_pos.le]
            norm_num
    rw [div_le_iff₀ ht₀_pos]
    calc (N₀ : ℝ) ^ 2 ≤ t₀ ^ (13 / 12 : ℝ) := hsq
      _ = t₀ ^ (1 / 12 : ℝ) * t₀ ^ (1 : ℝ) := by
          rw [← Real.rpow_add ht₀_pos]
          norm_num
      _ = t₀ ^ (1 / 12 : ℝ) * t₀ := by rw [Real.rpow_one]
  calc ‖∑ q ∈ nearDiagFinset N₀ (L₁ / G), nearDiagExactTerm t₀ G q‖
      ≤ C_base * (1 + Real.log (N₀ : ℝ)) * (√(t₀ * (L₁ / G)) + (N₀ : ℝ) ^ 2 / t₀) := hr
    _ ≤ C_base * (2 * Real.log t₀) * (√(t₀ * L₁ / G) + t₀ ^ (1 / 12 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hone_add_log_N₀ hC_base.le)
          (add_le_add (by rw [mul_div_assoc]) hN₀_sq_div) (by positivity) (by positivity)
    _ = 2 * C_base * (√(t₀ * L₁ / G) * Real.log t₀ + t₀ ^ (1 / 12 : ℝ) * Real.log t₀) := by ring

/-- Summability and subconvex bound for the single-Gaussian off-diagonal series
`∑' p : ℕ × ℕ, singleGaussianTerm T₁ t₀ G p` when `t₀ ∈ [3 * T₁ / 4, 9 * T₁ / 4]`. -/
theorem exists_norm_tsum_singleGaussianTerm_le :
    ∃ C_sg : ℝ, 0 < C_sg ∧ ∀ (T₁ t₀ G L₁ : ℝ),
      400 ≤ T₁ → 3 * T₁ / 4 ≤ t₀ → t₀ ≤ 9 * T₁ / 4 →
      1 ≤ G → 1 ≤ L₁ → L₁ / G ≤ 1 / 4 → G * L₁ ≤ T₁ / 8 → 16 * Real.log T₁ ≤ L₁ ^ 2 →
        Summable (fun p : ℕ × ℕ ↦ ‖singleGaussianTerm T₁ t₀ G p‖) ∧
        ‖∑' p : ℕ × ℕ, singleGaussianTerm T₁ t₀ G p‖ ≤
          C_sg * (√(T₁ * L₁ / G) * Real.log T₁ +
            T₁ ^ (1 / 12 : ℝ) * Real.log T₁ +
            G * T₁ ^ (-(1 / 2 : ℝ)) * Real.log T₁) := by
  obtain ⟨C_Φ, hC_Φ, hΦ_bd⟩ := exists_re_gaussianCutoff_le (by norm_num : (0 : ℝ) ≤ 2)
  obtain ⟨C_d, hC_d, hd_bd⟩ := exists_cutoffTimeDeriv_bounds 2 (by norm_num)
  obtain ⟨C₁₄, hC₁₄, hΦ₁₄⟩ := exists_re_gaussianCutoff_rpow_le 14 (by norm_num)
  obtain ⟨C_coarse, hC_coarse, hcoarse⟩ := exists_coarse_offDiag_sum_bounds
  obtain ⟨C_reg3, hC_reg3, hreg3⟩ := exists_norm_sum_nearDiag_zeroIndexed_le
  let C_sg : ℝ := 16 * C_d * C_coarse + 12 * C_Φ * C_coarse + 2 * C₁₄ * (2 : ℝ) ^ (26 : ℝ) +
    6 * C_reg3 + 1
  refine ⟨C_sg, by positivity,
    fun T₁ t₀ G L₁ hT₁ ht₀_lo ht₀_hi hG hL₁ hrat_q hGL hL₁_sq ↦ ?_⟩
  have hT₁_pos : 0 < T₁ := by linarith
  have ht₀_ge100 : 100 ≤ t₀ := by linarith
  have ht₀_pos : 0 < t₀ := by linarith
  have hlog_T₁_ge1 : 1 ≤ Real.log T₁ := by
    have he : Real.exp 1 ≤ T₁ := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log T₁ := Real.log_le_log (Real.exp_pos 1) he
  have h3T₁_log : (3 * T₁) ^ (1 / 2 : ℝ) * Real.log (3 * T₁) ≤
      4 * (T₁ ^ (1 / 2 : ℝ) * Real.log T₁) := by
    have hsq3 : (3 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq zero_le_two]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hlog3 : Real.log (3 * T₁) ≤ 2 * Real.log T₁ := by
      have h3_le : 3 * T₁ ≤ T₁ ^ 2 := by nlinarith
      calc Real.log (3 * T₁) ≤ Real.log (T₁ ^ 2) := Real.log_le_log (by positivity) h3_le
        _ = 2 * Real.log T₁ := by
            rw [Real.log_pow]
            ring
    rw [Real.mul_rpow (by norm_num) hT₁_pos.le]
    calc (3 : ℝ) ^ (1 / 2 : ℝ) * T₁ ^ (1 / 2 : ℝ) * Real.log (3 * T₁)
        ≤ 2 * T₁ ^ (1 / 2 : ℝ) * (2 * Real.log T₁) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right hsq3 (by positivity))
            hlog3 (Real.log_nonneg (by linarith)) (by positivity)
      _ = 4 * (T₁ ^ (1 / 2 : ℝ) * Real.log T₁) := by ring
  have hexp_L4 : Real.exp (-(L₁ ^ 2 / 4)) * (T₁ ^ (1 / 2 : ℝ) * Real.log T₁) ≤ 1 := by
    have hexp_le : Real.exp (-(L₁ ^ 2 / 4)) ≤ T₁ ^ (-2 : ℝ) := by
      rw [Real.rpow_def_of_pos hT₁_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    have hprod_le : T₁ ^ (1 / 2 : ℝ) * Real.log T₁ ≤ T₁ ^ (2 : ℝ) := by
      have h1 : T₁ ^ (1 / 2 : ℝ) ≤ T₁ := by
        calc T₁ ^ (1 / 2 : ℝ) ≤ T₁ ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = T₁ := Real.rpow_one T₁
      have h2 : Real.log T₁ ≤ T₁ := (Real.log_le_sub_one_of_pos hT₁_pos).trans (by linarith)
      rw [Real.rpow_two]
      nlinarith [Real.rpow_nonneg hT₁_pos.le (1 / 2 : ℝ)]
    calc Real.exp (-(L₁ ^ 2 / 4)) * (T₁ ^ (1 / 2 : ℝ) * Real.log T₁)
        ≤ T₁ ^ (-2 : ℝ) * T₁ ^ (2 : ℝ) :=
          mul_le_mul hexp_le hprod_le (by positivity) (by positivity)
      _ = 1 := by
          rw [← Real.rpow_add hT₁_pos]
          norm_num
  have hexp_L2 : Real.exp (-(L₁ ^ 2 / 2)) * (T₁ ^ (1 / 2 : ℝ) * Real.log T₁) ≤ 1 := by
    have hle : Real.exp (-(L₁ ^ 2 / 2)) ≤ Real.exp (-(L₁ ^ 2 / 4)) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg L₁])
    exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans hexp_L4
  -- 1. Summability of `nearDiagExactTerm t₀ G` and `singleGaussianTerm T₁ t₀ G`
  have hnear_pt : ∀ p : ℕ × ℕ,
      ‖nearDiagExactTerm t₀ G (p.1 + 1, p.2 + 1)‖ ≤
        C_Φ * if p.1 < p.2 then
          (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
            min 1 ((3 * T₁ / (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) ^ 2) /
            Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1))
        else 0 := by
    intro p
    rw [nearDiagExactTerm_def]
    by_cases hp : p.1 < p.2
    · have hp1 : 1 ≤ p.1 + 1 ∧ p.1 + 1 < p.2 + 1 := ⟨Nat.succ_pos _, Nat.succ_lt_succ hp⟩
      rw [ite_eq_left hp1, ite_eq_left hp]
      set m1 : ℝ := (p.1 : ℝ) + 1
      set n1 : ℝ := (p.2 : ℝ) + 1
      have hm_eq : ((p.1 + 1 : ℕ) : ℝ) = m1 := by
        push_cast
        rfl
      have hn_eq : ((p.2 + 1 : ℕ) : ℝ) = n1 := by
        push_cast
        rfl
      simp only [hm_eq, hn_eq]
      have hm1 : 0 < m1 := by positivity
      have hn1 : 0 < n1 := by positivity
      have hq_gt1 : 1 < n1 / m1 := (one_lt_div hm1).mpr (by
        dsimp only [m1, n1]
        exact_mod_cast Nat.succ_lt_succ hp)
      have hω_pos : 0 < Real.log (n1 / m1) := Real.log_pos hq_gt1
      have hu_pos : 0 < 2 * Real.pi * (m1 * n1) / t₀ := by positivity
      have hosc : ‖((n1 / m1 : ℝ) : ℂ) ^ ((t₀ : ℂ) * Complex.I)‖ = 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hq_gt1),
          show ((t₀ : ℂ) * Complex.I).re = 0 by simp, Real.rpow_zero]
      have hexp1 : Real.exp (-(G ^ 2 * Real.log (n1 / m1) ^ 2 / 4)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hgc_le : (gaussianCutoff (2 * Real.pi * (m1 * n1) / t₀)).re ≤
          C_Φ * min 1 ((3 * T₁ / (m1 * n1)) ^ 2) :=
        (hΦ_bd _ hu_pos).trans (mul_le_mul_of_nonneg_left
          (min_inv_sq_cutoff_le ht₀_pos (by linarith) hm1 hn1) hC_Φ.le)
      rw [norm_mul, hosc, mul_one, norm_div, Complex.norm_I, div_one, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg
          (mul_nonneg (div_nonneg (by positivity) hω_pos.le) (re_gaussianCutoff_nonneg hu_pos))
          (Real.exp_pos _).le)]
      calc (m1 * n1) ^ (-(1 / 2 : ℝ)) / Real.log (n1 / m1) *
            (gaussianCutoff (2 * Real.pi * (m1 * n1) / t₀)).re *
            Real.exp (-(G ^ 2 * Real.log (n1 / m1) ^ 2 / 4))
          ≤ (m1 * n1) ^ (-(1 / 2 : ℝ)) / Real.log (n1 / m1) *
              (C_Φ * min 1 ((3 * T₁ / (m1 * n1)) ^ 2)) * 1 :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hgc_le (div_nonneg (by positivity) hω_pos.le))
              hexp1 (Real.exp_pos _).le (by positivity)
        _ = C_Φ * ((m1 * n1) ^ (-(1 / 2 : ℝ)) *
              min 1 ((3 * T₁ / (m1 * n1)) ^ 2) / Real.log (n1 / m1)) := by ring
    · simp [hp]
  have hdiff_pt := fun p ↦ norm_singleGaussianTerm_sub_nearDiagExactTerm_le
    hC_Φ hC_d hΦ_bd (fun K t hK ht ↦ (hd_bd K t hK ht).1)
    hT₁ ht₀_lo ht₀_hi hG (by linarith) hGL p
  have hdiff_fin : ∀ u : Finset (ℕ × ℕ),
      (∑ p ∈ u, ‖singleGaussianTerm T₁ t₀ G p - nearDiagExactTerm t₀ G (p.1 + 1, p.2 + 1)‖) ≤
        16 * C_d * C_coarse * (G * T₁ ^ (-(1 / 2 : ℝ)) * Real.log T₁) +
          8 * C_Φ * C_coarse := by
    intro u
    have hc1 := (hcoarse (3 * T₁) (by linarith) u).1
    have hsum_le : (∑ p ∈ u,
          ‖singleGaussianTerm T₁ t₀ G p - nearDiagExactTerm t₀ G (p.1 + 1, p.2 + 1)‖) ≤
        (4 * C_d * G / T₁ + 2 * C_Φ * Real.exp (-(L₁ ^ 2 / 2))) *
          (C_coarse * (4 * (T₁ ^ (1 / 2 : ℝ) * Real.log T₁))) := by
      refine (Finset.sum_le_sum fun p _ ↦ hdiff_pt p).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (hc1.trans (mul_le_mul_of_nonneg_left h3T₁_log hC_coarse.le)) (by positivity)
    have hT_rpow : T₁⁻¹ * T₁ ^ (1 / 2 : ℝ) = T₁ ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one T₁, ← Real.rpow_add hT₁_pos]
      norm_num
    calc (∑ p ∈ u, ‖singleGaussianTerm T₁ t₀ G p - nearDiagExactTerm t₀ G (p.1 + 1, p.2 + 1)‖)
        ≤ (4 * C_d * G / T₁ + 2 * C_Φ * Real.exp (-(L₁ ^ 2 / 2))) *
            (C_coarse * (4 * (T₁ ^ (1 / 2 : ℝ) * Real.log T₁))) := hsum_le
      _ = 16 * C_d * C_coarse * (G * (T₁⁻¹ * T₁ ^ (1 / 2 : ℝ)) * Real.log T₁) +
            8 * C_Φ * C_coarse *
              (Real.exp (-(L₁ ^ 2 / 2)) * (T₁ ^ (1 / 2 : ℝ) * Real.log T₁)) := by
          rw [div_eq_mul_inv]
          ring
      _ ≤ 16 * C_d * C_coarse * (G * T₁ ^ (-(1 / 2 : ℝ)) * Real.log T₁) +
            8 * C_Φ * C_coarse * 1 := by
          rw [hT_rpow]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp_L2 (by positivity))
      _ = 16 * C_d * C_coarse * (G * T₁ ^ (-(1 / 2 : ℝ)) * Real.log T₁) +
            8 * C_Φ * C_coarse := by ring
  have hnear_fin : ∀ u : Finset (ℕ × ℕ),
      (∑ p ∈ u, ‖nearDiagExactTerm t₀ G (p.1 + 1, p.2 + 1)‖) ≤
        C_Φ * C_coarse * ((3 * T₁) ^ (1 / 2 : ℝ) * Real.log (3 * T₁)) := fun u ↦ by
    refine (Finset.sum_le_sum fun p _ ↦ hnear_pt p).trans ?_
    rw [← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hcoarse (3 * T₁) (by linarith) u).1 hC_Φ.le
  have hsum_diff_norm :
      Summable (fun p : ℕ × ℕ ↦
        ‖singleGaussianTerm T₁ t₀ G p - nearDiagExactTerm t₀ G (p.1 + 1, p.2 + 1)‖) :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) hdiff_fin
  have hsum_near_norm :
      Summable (fun p : ℕ × ℕ ↦ ‖nearDiagExactTerm t₀ G (p.1 + 1, p.2 + 1)‖) :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) hnear_fin
  have hsum_sg_norm : Summable (fun p : ℕ × ℕ ↦ ‖singleGaussianTerm T₁ t₀ G p‖) := by
    refine (hsum_diff_norm.add hsum_near_norm).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    have h := norm_add_le (singleGaussianTerm T₁ t₀ G p - nearDiagExactTerm t₀ G (p.1 + 1, p.2 + 1))
      (nearDiagExactTerm t₀ G (p.1 + 1, p.2 + 1))
    rwa [sub_add_cancel] at h
  refine ⟨hsum_sg_norm, ?_⟩
  -- 2. Split `∑' p, nearDiagExactTerm t₀ G (p.1 + 1, p.2 + 1)` into `S₃` and `S₃ᶜ`
  set N₀ : ℕ := ⌊t₀ ^ (13 / 24 : ℝ)⌋₊
  set S₃ : Finset (ℕ × ℕ) :=
    (Finset.range N₀ ×ˢ Finset.range (2 * N₀)).filter fun p ↦
      p.1 < p.2 ∧ Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1)) ≤ L₁ / G
  have hsum_near : Summable (fun p : ℕ × ℕ ↦ nearDiagExactTerm t₀ G (p.1 + 1, p.2 + 1)) :=
    hsum_near_norm.of_norm
  have hsum_diff :
      Summable (fun p ↦ singleGaussianTerm T₁ t₀ G p - nearDiagExactTerm t₀ G (p.1 + 1, p.2 + 1)) :=
    hsum_diff_norm.of_norm
  have hsg_split : (∑' p : ℕ × ℕ, singleGaussianTerm T₁ t₀ G p) =
      (∑' p : ℕ × ℕ, (singleGaussianTerm T₁ t₀ G p - nearDiagExactTerm t₀ G (p.1 + 1, p.2 + 1))) +
        ∑' p : ℕ × ℕ, nearDiagExactTerm t₀ G (p.1 + 1, p.2 + 1) := by
    rw [← hsum_diff.tsum_add hsum_near]
    exact tsum_congr fun p ↦ (sub_add_cancel _ _).symm
  let remNear : ℕ × ℕ → ℂ := fun p ↦ if p ∉ S₃ then nearDiagExactTerm t₀ G (p.1 + 1, p.2 + 1) else 0
  have hsum_rem_norm : Summable (fun p ↦ ‖remNear p‖) := by
    refine hsum_near_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    dsimp only [remNear]
    by_cases hp : p ∉ S₃
    · simp [hp]
    · simp [hp]
  have hnear_split : (∑' p : ℕ × ℕ, nearDiagExactTerm t₀ G (p.1 + 1, p.2 + 1)) =
      (∑ p ∈ S₃, nearDiagExactTerm t₀ G (p.1 + 1, p.2 + 1)) + ∑' p : ℕ × ℕ, remNear p := by
    let inNear : ℕ × ℕ → ℂ :=
      fun p ↦ if p ∈ S₃ then nearDiagExactTerm t₀ G (p.1 + 1, p.2 + 1) else 0
    have hin_sum : Summable inNear :=
      summable_of_ne_finset_zero (s := S₃) fun p hp ↦ by simp [inNear, hp]
    have hpt_eq : (fun p : ℕ × ℕ ↦ nearDiagExactTerm t₀ G (p.1 + 1, p.2 + 1)) =
        fun p ↦ inNear p + remNear p := by
      ext p
      dsimp only [inNear, remNear]
      by_cases hp : p ∈ S₃
      · simp [hp]
      · simp [hp]
    rw [hpt_eq, hin_sum.tsum_add hsum_rem_norm.of_norm,
      tsum_eq_sum (s := S₃) fun p hp ↦ by simp [inNear, hp]]
    congr 1
    exact Finset.sum_congr rfl fun p hp ↦ by simp [inNear, remNear, hp]
  -- 3. Bound `∑' p, ‖remNear p‖` over Region 1 (`ω > L₁ / G`) + Region 2 (`N₀ ≤ p.1`)
  have hrem_fin : ∀ u : Finset (ℕ × ℕ),
      (∑ p ∈ u, ‖remNear p‖) ≤ 4 * C_Φ * C_coarse + 2 * C₁₄ * (2 : ℝ) ^ (26 : ℝ) := by
    intro u
    let B : ℕ := u.sup (fun p ↦ max p.1 p.2) + 1
    have hu_sub : u ⊆ Finset.range B ×ˢ Finset.range B := by
      intro p hp
      have hle : max p.1 p.2 ≤ u.sup (fun q ↦ max q.1 q.2) :=
        Finset.le_sup (f := fun q : ℕ × ℕ ↦ max q.1 q.2) hp
      dsimp only [B]
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩
    have hlog2_gt : (1 / 4 : ℝ) < Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos two_pos
      linarith
    have hpt_rem : ∀ p : ℕ × ℕ,
        ‖remNear p‖ ≤
          (C_Φ * Real.exp (-(L₁ ^ 2 / 4))) *
            (if p.1 < p.2 then
              (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
                min 1 ((3 * T₁ / (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) ^ 2) /
                Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1))
            else 0) +
          (if N₀ ≤ p.1 ∧ p.1 < p.2 ∧ p.2 + 1 < 2 * (p.1 + 1) then
            2 * C₁₄ * t₀ ^ (14 : ℝ) * ((p.1 : ℝ) + 1) ^ (-28 : ℝ)
          else 0) := by
      intro p
      dsimp only [remNear]
      by_cases hnotS : p ∉ S₃
      · simp only [hnotS, not_false_eq_true, ↓reduceIte]
        rw [nearDiagExactTerm_def]
        by_cases hp : p.1 < p.2
        · have hp1 : 1 ≤ p.1 + 1 ∧ p.1 + 1 < p.2 + 1 := ⟨Nat.succ_pos _, Nat.succ_lt_succ hp⟩
          rw [ite_eq_left hp1]
          simp only [hp, ↓reduceIte]
          set m1 : ℝ := (p.1 : ℝ) + 1
          set n1 : ℝ := (p.2 : ℝ) + 1
          have hm_eq : ((p.1 + 1 : ℕ) : ℝ) = m1 := by
            push_cast
            rfl
          have hn_eq : ((p.2 + 1 : ℕ) : ℝ) = n1 := by
            push_cast
            rfl
          simp only [hm_eq, hn_eq]
          have hm1 : 0 < m1 := by positivity
          have hn1 : 0 < n1 := by positivity
          have hq_gt1 : 1 < n1 / m1 := (one_lt_div hm1).mpr (by
            dsimp only [m1, n1]
            exact_mod_cast Nat.succ_lt_succ hp)
          set ω : ℝ := Real.log (n1 / m1)
          have hω_pos : 0 < ω := Real.log_pos hq_gt1
          have hu_pos : 0 < 2 * Real.pi * (m1 * n1) / t₀ := by positivity
          have hosc : ‖((n1 / m1 : ℝ) : ℂ) ^ ((t₀ : ℂ) * Complex.I)‖ = 1 := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hq_gt1),
              show ((t₀ : ℂ) * Complex.I).re = 0 by simp, Real.rpow_zero]
          rw [norm_mul, hosc, mul_one, norm_div, Complex.norm_I, div_one, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg
              (mul_nonneg (div_nonneg (by positivity) hω_pos.le) (re_gaussianCutoff_nonneg hu_pos))
              (Real.exp_pos _).le)]
          by_cases hω_hi : L₁ / G < ω
          · -- Region 1: `L₁ / G < ω`, damped by `exp (-(L₁ ^ 2 / 4))`
            have hG_pos : 0 < G := by linarith
            have hL₁_lt : L₁ < ω * G := (div_lt_iff₀ hG_pos).mp hω_hi
            have hexp_d : Real.exp (-(G ^ 2 * ω ^ 2 / 4)) ≤ Real.exp (-(L₁ ^ 2 / 4)) := by
              apply Real.exp_le_exp.mpr
              have hsq := pow_le_pow_left₀ (by linarith) hL₁_lt.le 2
              rw [mul_pow, mul_comm (ω ^ 2)] at hsq
              linarith
            have hgc_le : (gaussianCutoff (2 * Real.pi * (m1 * n1) / t₀)).re ≤
                C_Φ * min 1 ((3 * T₁ / (m1 * n1)) ^ 2) :=
              (hΦ_bd _ hu_pos).trans (mul_le_mul_of_nonneg_left
                (min_inv_sq_cutoff_le ht₀_pos (by linarith) hm1 hn1) hC_Φ.le)
            have hr1 : (m1 * n1) ^ (-(1 / 2 : ℝ)) / ω *
                (gaussianCutoff (2 * Real.pi * (m1 * n1) / t₀)).re *
                Real.exp (-(G ^ 2 * ω ^ 2 / 4)) ≤
                (C_Φ * Real.exp (-(L₁ ^ 2 / 4))) *
                  ((m1 * n1) ^ (-(1 / 2 : ℝ)) * min 1 ((3 * T₁ / (m1 * n1)) ^ 2) / ω) := by
              calc (m1 * n1) ^ (-(1 / 2 : ℝ)) / ω *
                    (gaussianCutoff (2 * Real.pi * (m1 * n1) / t₀)).re *
                    Real.exp (-(G ^ 2 * ω ^ 2 / 4))
                  ≤ (m1 * n1) ^ (-(1 / 2 : ℝ)) / ω *
                      (C_Φ * min 1 ((3 * T₁ / (m1 * n1)) ^ 2)) * Real.exp (-(L₁ ^ 2 / 4)) :=
                    mul_le_mul
                      (mul_le_mul_of_nonneg_left hgc_le (div_nonneg (by positivity) hω_pos.le))
                      hexp_d (Real.exp_pos _).le (by positivity)
                _ = (C_Φ * Real.exp (-(L₁ ^ 2 / 4))) *
                      ((m1 * n1) ^ (-(1 / 2 : ℝ)) * min 1 ((3 * T₁ / (m1 * n1)) ^ 2) / ω) := by
                    ring
            have hr2_nn : 0 ≤ (if N₀ ≤ p.1 ∧ True ∧ p.2 + 1 < 2 * (p.1 + 1) then
                2 * C₁₄ * t₀ ^ (14 : ℝ) * m1 ^ (-28 : ℝ) else 0) := by
              split_ifs
              · positivity
              · norm_num
            exact hr1.trans (le_add_of_nonneg_right hr2_nn)
          · -- Region 2: `ω ≤ L₁ / G ≤ 1 / 4`, hence `p.2 + 1 < 2 * (p.1 + 1)` and `N₀ ≤ p.1`
            have hω_le : ω ≤ L₁ / G := not_lt.mp hω_hi
            have hdiv_lt2 : n1 / m1 < 2 :=
              (Real.log_lt_log_iff (by positivity) two_pos).mp
                (hω_le.trans_lt (hrat_q.trans_lt hlog2_gt))
            have hp2_lt : p.2 + 1 < 2 * (p.1 + 1) := by
              have h1 : n1 < 2 * m1 := (div_lt_iff₀ hm1).mp hdiv_lt2
              dsimp only [m1, n1] at h1
              exact_mod_cast h1
            have hp1_ge : N₀ ≤ p.1 := by
              by_contra hlt_N₀
              have hp1_lt : p.1 < N₀ := not_le.mp hlt_N₀
              have hp2_lt_2N₀ : p.2 < 2 * N₀ := by omega
              exact hnotS (Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp1_lt,
                  Finset.mem_range.mpr hp2_lt_2N₀⟩, hp, hω_le⟩)
            simp only [hp1_ge, hp2_lt, and_self, ↓reduceIte]
            have hm_le_n : m1 ≤ n1 := by
              dsimp only [m1, n1]
              linarith [show (p.1 : ℝ) ≤ p.2 from Nat.cast_le.mpr hp.le]
            have hω_lb : (2 * m1)⁻¹ ≤ ω := by
              have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn1 hm1)
              rw [inv_div] at h1
              have hdiff_ge1 : 1 ≤ n1 - m1 := by
                dsimp only [m1, n1]
                have hle : p.1 + 1 ≤ p.2 := hp
                have hcast : (p.1 : ℝ) + 1 ≤ (p.2 : ℝ) := by exact_mod_cast hle
                linarith
              have hn_le_2m : n1 ≤ 2 * m1 := by
                dsimp only [m1, n1]
                exact_mod_cast hp2_lt.le
              calc (2 * m1)⁻¹ = 1 / (2 * m1) := (one_div (2 * m1)).symm
                _ ≤ (n1 - m1) / (2 * m1) :=
                    div_le_div_of_nonneg_right hdiff_ge1 (by positivity)
                _ ≤ (n1 - m1) / n1 :=
                    div_le_div_of_nonneg_left (by linarith) hn1 hn_le_2m
                _ = 1 - m1 / n1 := by
                    field_simp [hn1.ne']
                _ ≤ ω := h1
            have hamp_le2 : (m1 * n1) ^ (-(1 / 2 : ℝ)) / ω ≤ 2 := by
              have hrpow_m : (m1 * n1) ^ (-(1 / 2 : ℝ)) ≤ m1⁻¹ := by
                have hsq : m1 ^ 2 ≤ m1 * n1 := by
                  rw [sq]
                  exact mul_le_mul_of_nonneg_left hm_le_n hm1.le
                refine (Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by norm_num)).trans_eq ?_
                rw [← Real.rpow_two, ← Real.rpow_mul hm1.le,
                  show (2 : ℝ) * -(1 / 2) = -1 by norm_num, Real.rpow_neg_one]
              have hω_inv : ω⁻¹ ≤ 2 * m1 := by
                have h := inv_anti₀ (by positivity) hω_lb
                rwa [inv_inv] at h
              rw [div_eq_mul_inv]
              calc (m1 * n1) ^ (-(1 / 2 : ℝ)) * ω⁻¹
                  ≤ m1⁻¹ * (2 * m1) := mul_le_mul hrpow_m hω_inv (by positivity) (by positivity)
                _ = 2 := by field_simp [hm1.ne']
            have hgc14 : (gaussianCutoff (2 * Real.pi * (m1 * n1) / t₀)).re ≤
                C₁₄ * t₀ ^ (14 : ℝ) * m1 ^ (-28 : ℝ) := by
              have h1 := (hΦ₁₄ _ hu_pos).trans
                (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₁₄.le)
              have hu_lb : m1 ^ 2 / t₀ ≤ 2 * Real.pi * (m1 * n1) / t₀ := by
                refine div_le_div_of_nonneg_right ?_ ht₀_pos.le
                have hpi1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
                calc m1 ^ 2 = 1 * (m1 * m1) := by ring
                  _ ≤ (2 * Real.pi) * (m1 * n1) :=
                      mul_le_mul hpi1 (mul_le_mul_of_nonneg_left hm_le_n hm1.le)
                        (by positivity) (by positivity)
              have hrp : (2 * Real.pi * (m1 * n1) / t₀) ^ (-14 : ℝ) ≤
                  t₀ ^ (14 : ℝ) * m1 ^ (-28 : ℝ) := by
                refine (Real.rpow_le_rpow_of_nonpos (by positivity) hu_lb
                  (by norm_num)).trans_eq ?_
                rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
                  Real.inv_rpow ht₀_pos.le, ← Real.rpow_neg ht₀_pos.le, neg_neg,
                  ← Real.rpow_two, ← Real.rpow_mul hm1.le]
                norm_num
                ring
              calc (gaussianCutoff (2 * Real.pi * (m1 * n1) / t₀)).re
                  ≤ C₁₄ * (t₀ ^ (14 : ℝ) * m1 ^ (-28 : ℝ)) :=
                    h1.trans (mul_le_mul_of_nonneg_left hrp hC₁₄.le)
                _ = C₁₄ * t₀ ^ (14 : ℝ) * m1 ^ (-28 : ℝ) := by ring
            have hexp1 : Real.exp (-(G ^ 2 * ω ^ 2 / 4)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
            have hr2 : (m1 * n1) ^ (-(1 / 2 : ℝ)) / ω *
                (gaussianCutoff (2 * Real.pi * (m1 * n1) / t₀)).re *
                Real.exp (-(G ^ 2 * ω ^ 2 / 4)) ≤
                2 * C₁₄ * t₀ ^ (14 : ℝ) * m1 ^ (-28 : ℝ) := by
              calc (m1 * n1) ^ (-(1 / 2 : ℝ)) / ω *
                    (gaussianCutoff (2 * Real.pi * (m1 * n1) / t₀)).re *
                    Real.exp (-(G ^ 2 * ω ^ 2 / 4))
                  ≤ 2 * (C₁₄ * t₀ ^ (14 : ℝ) * m1 ^ (-28 : ℝ)) * 1 :=
                    mul_le_mul
                      (mul_le_mul hamp_le2 hgc14 (re_gaussianCutoff_nonneg hu_pos) zero_le_two)
                      hexp1 (Real.exp_pos _).le (by positivity)
                _ = 2 * C₁₄ * t₀ ^ (14 : ℝ) * m1 ^ (-28 : ℝ) := by ring
            exact le_add_of_nonneg_of_le (by positivity) hr2
        · simp [hp]
      · have hpS : p ∈ S₃ := Decidable.not_not.mp hnotS
        simp only [hpS, not_true_eq_false, ↓reduceIte, norm_zero]
        exact add_nonneg
          (mul_nonneg (by positivity) (by
            split_ifs with hp
            · have hm1 : (0 : ℝ) < (p.1 : ℝ) + 1 := by positivity
              have hq : 1 < ((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1) :=
                (one_lt_div hm1).mpr (by exact_mod_cast Nat.succ_lt_succ hp)
              exact div_nonneg (by positivity) (Real.log_pos hq).le
            · norm_num))
          (by
            split_ifs
            · positivity
            · norm_num)
    -- Sum `hpt_rem` over `u`
    have hsum_u : (∑ p ∈ u, ‖remNear p‖) ≤
        (∑ p ∈ u, (C_Φ * Real.exp (-(L₁ ^ 2 / 4))) *
          (if p.1 < p.2 then
            (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
              min 1 ((3 * T₁ / (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) ^ 2) /
              Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1))
          else 0)) +
        ∑ p ∈ u,
          if N₀ ≤ p.1 ∧ p.1 < p.2 ∧ p.2 + 1 < 2 * (p.1 + 1) then
            2 * C₁₄ * t₀ ^ (14 : ℝ) * ((p.1 : ℝ) + 1) ^ (-28 : ℝ)
          else 0 :=
      (Finset.sum_le_sum fun p _ ↦ hpt_rem p).trans (le_of_eq Finset.sum_add_distrib)
    have hpart_r1 : (∑ p ∈ u, (C_Φ * Real.exp (-(L₁ ^ 2 / 4))) *
        (if p.1 < p.2 then
          (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
            min 1 ((3 * T₁ / (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) ^ 2) /
            Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1))
        else 0)) ≤ 4 * C_Φ * C_coarse := by
      rw [← Finset.mul_sum]
      have hc1 := ((hcoarse (3 * T₁) (by linarith) u).1).trans
        (mul_le_mul_of_nonneg_left h3T₁_log hC_coarse.le)
      calc (C_Φ * Real.exp (-(L₁ ^ 2 / 4))) * _
          ≤ (C_Φ * Real.exp (-(L₁ ^ 2 / 4))) *
              (C_coarse * (4 * (T₁ ^ (1 / 2 : ℝ) * Real.log T₁))) :=
            mul_le_mul_of_nonneg_left hc1 (by positivity)
        _ = (4 * C_Φ * C_coarse) *
              (Real.exp (-(L₁ ^ 2 / 4)) * (T₁ ^ (1 / 2 : ℝ) * Real.log T₁)) := by ring
        _ ≤ (4 * C_Φ * C_coarse) * 1 :=
            mul_le_mul_of_nonneg_left hexp_L4 (by positivity)
        _ = 4 * C_Φ * C_coarse := mul_one _
    have hpart_r2 : (∑ p ∈ u,
        if N₀ ≤ p.1 ∧ p.1 < p.2 ∧ p.2 + 1 < 2 * (p.1 + 1) then
          2 * C₁₄ * t₀ ^ (14 : ℝ) * ((p.1 : ℝ) + 1) ^ (-28 : ℝ)
        else 0) ≤ 2 * C₁₄ * (2 : ℝ) ^ (26 : ℝ) := by
      have hbox : (∑ p ∈ u,
          if N₀ ≤ p.1 ∧ p.1 < p.2 ∧ p.2 + 1 < 2 * (p.1 + 1) then
            2 * C₁₄ * t₀ ^ (14 : ℝ) * ((p.1 : ℝ) + 1) ^ (-28 : ℝ)
          else 0) ≤
          ∑ p ∈ Finset.range B ×ˢ Finset.range B,
            if N₀ ≤ p.1 ∧ p.1 < p.2 ∧ p.2 + 1 < 2 * (p.1 + 1) then
              2 * C₁₄ * t₀ ^ (14 : ℝ) * ((p.1 : ℝ) + 1) ^ (-28 : ℝ)
            else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg hu_sub fun _ _ _ ↦ by
          split_ifs
          · positivity
          · norm_num
      rw [Finset.sum_product] at hbox
      have hinner_n : ∀ m : ℕ,
          (∑ n ∈ Finset.range B,
            if N₀ ≤ m ∧ m < n ∧ n + 1 < 2 * (m + 1) then
              2 * C₁₄ * t₀ ^ (14 : ℝ) * ((m : ℝ) + 1) ^ (-28 : ℝ)
            else 0) ≤
          if N₀ ≤ m then 2 * C₁₄ * t₀ ^ (14 : ℝ) * ((m : ℝ) + 1) ^ (-27 : ℝ) else 0 := by
        intro m
        by_cases hmN : N₀ ≤ m
        · simp only [hmN, true_and, ↓reduceIte, ← Finset.sum_filter]
          have hsub_n : (Finset.range B).filter (fun n ↦ m < n ∧ n + 1 < 2 * (m + 1)) ⊆
              (Finset.range (m + 1)).image ((m + 1) + ·) := by
            intro n hn
            obtain ⟨_, hmn, hlt2⟩ := Finset.mem_filter.mp hn
            exact Finset.mem_image.mpr ⟨n - (m + 1), Finset.mem_range.mpr (by omega), by omega⟩
          have hc_le :
              (((Finset.range B).filter (fun n ↦ m < n ∧ n + 1 < 2 * (m + 1))).card : ℝ) ≤
                (m : ℝ) + 1 := by
            have h1 := Finset.card_le_card hsub_n
            have h2 := Finset.card_image_le (f := ((m + 1) + ·)) (s := Finset.range (m + 1))
            rw [Finset.card_range] at h2
            have h3 : (((Finset.range B).filter
                (fun n ↦ m < n ∧ n + 1 < 2 * (m + 1))).card : ℝ) ≤ ((m + 1 : ℕ) : ℝ) :=
              Nat.cast_le.mpr (h1.trans h2)
            rwa [Nat.cast_add, Nat.cast_one] at h3
          rw [Finset.sum_const, nsmul_eq_mul]
          calc (((Finset.range B).filter (fun n ↦ m < n ∧ n + 1 < 2 * (m + 1))).card : ℝ) *
                (2 * C₁₄ * t₀ ^ (14 : ℝ) * ((m : ℝ) + 1) ^ (-28 : ℝ))
              ≤ ((m : ℝ) + 1) * (2 * C₁₄ * t₀ ^ (14 : ℝ) * ((m : ℝ) + 1) ^ (-28 : ℝ)) :=
                mul_le_mul_of_nonneg_right hc_le (by positivity)
            _ = 2 * C₁₄ * t₀ ^ (14 : ℝ) *
                  (((m : ℝ) + 1) ^ (1 : ℝ) * ((m : ℝ) + 1) ^ (-28 : ℝ)) := by
                rw [Real.rpow_one]
                ring
            _ = 2 * C₁₄ * t₀ ^ (14 : ℝ) * ((m : ℝ) + 1) ^ (-27 : ℝ) := by
                rw [← Real.rpow_add (by positivity)]
                norm_num
        · simp [hmN]
      have hN₀_ge1 : 1 ≤ N₀ := by
        dsimp only [N₀]
        exact Nat.floor_pos.mpr (Real.one_le_rpow (by linarith) (by norm_num))
      have hN₀_lb : (1 / 2 : ℝ) * t₀ ^ (13 / 24 : ℝ) ≤ (N₀ : ℝ) := by
        have hlt : t₀ ^ (13 / 24 : ℝ) < (N₀ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h1 : (1 : ℝ) ≤ N₀ := Nat.one_le_cast.mpr hN₀_ge1
        linarith
      have hN₀_26 : (N₀ : ℝ) ^ (-26 : ℝ) ≤ (2 : ℝ) ^ (26 : ℝ) * t₀ ^ (-(169 / 12 : ℝ)) := by
        refine (Real.rpow_le_rpow_of_nonpos (by positivity) hN₀_lb (by norm_num)).trans_eq ?_
        rw [Real.mul_rpow (by norm_num) (by positivity),
          show (1 / 2 : ℝ) ^ (-26 : ℝ) = (2 : ℝ) ^ (26 : ℝ) by
            rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg],
          ← Real.rpow_mul ht₀_pos.le]
        norm_num
      have ht₀_14 : t₀ ^ (14 : ℝ) * t₀ ^ (-(169 / 12 : ℝ)) ≤ 1 := by
        rw [← Real.rpow_add ht₀_pos, show (14 : ℝ) + -(169 / 12) = -(1 / 12) by norm_num]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      have hsum_m : (∑ m ∈ Finset.range B,
          if N₀ ≤ m then 2 * C₁₄ * t₀ ^ (14 : ℝ) * ((m : ℝ) + 1) ^ (-27 : ℝ) else 0) =
          (2 * C₁₄ * t₀ ^ (14 : ℝ)) *
            ∑ m ∈ Finset.range B, if N₀ ≤ m then ((m : ℝ) + 1) ^ (-27 : ℝ) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        split_ifs
        · ring
        · ring
      refine hbox.trans ((Finset.sum_le_sum fun m _ ↦ hinner_n m).trans ?_)
      rw [hsum_m]
      calc (2 * C₁₄ * t₀ ^ (14 : ℝ)) *
            (∑ m ∈ Finset.range B, if N₀ ≤ m then ((m : ℝ) + 1) ^ (-27 : ℝ) else 0)
          ≤ (2 * C₁₄ * t₀ ^ (14 : ℝ)) * ((2 : ℝ) ^ (26 : ℝ) * t₀ ^ (-(169 / 12 : ℝ))) :=
            mul_le_mul_of_nonneg_left
              ((sum_tail_rpow_twenty_seven_le hN₀_ge1 B).trans hN₀_26) (by positivity)
        _ = (2 * C₁₄ * (2 : ℝ) ^ (26 : ℝ)) * (t₀ ^ (14 : ℝ) * t₀ ^ (-(169 / 12 : ℝ))) := by ring
        _ ≤ (2 * C₁₄ * (2 : ℝ) ^ (26 : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left ht₀_14 (by positivity)
        _ = 2 * C₁₄ * (2 : ℝ) ^ (26 : ℝ) := mul_one _
    exact hsum_u.trans (add_le_add hpart_r1 hpart_r2)
  -- 4. Assemble the total bound on `‖∑' p, singleGaussianTerm T₁ t₀ G p‖`
  have hdiff_tot :
      ‖∑' p : ℕ × ℕ, (singleGaussianTerm T₁ t₀ G p - nearDiagExactTerm t₀ G (p.1 + 1, p.2 + 1))‖ ≤
        16 * C_d * C_coarse * (G * T₁ ^ (-(1 / 2 : ℝ)) * Real.log T₁) + 8 * C_Φ * C_coarse :=
    (norm_tsum_le_tsum_norm hsum_diff_norm).trans
      (Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) hdiff_fin)
  have hrem_tot : ‖∑' p : ℕ × ℕ, remNear p‖ ≤ 4 * C_Φ * C_coarse + 2 * C₁₄ * (2 : ℝ) ^ (26 : ℝ) :=
    (norm_tsum_le_tsum_norm hsum_rem_norm).trans
      (Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) hrem_fin)
  have hS₃_tot : ‖∑ p ∈ S₃, nearDiagExactTerm t₀ G (p.1 + 1, p.2 + 1)‖ ≤
      6 * C_reg3 * (√(T₁ * L₁ / G) * Real.log T₁ + T₁ ^ (1 / 12 : ℝ) * Real.log T₁) := by
    have hr3 := hreg3 t₀ G L₁ ht₀_ge100 hG hL₁ hrat_q
    have hlog_t₀ : Real.log t₀ ≤ 2 * Real.log T₁ := by
      have h3_le : t₀ ≤ T₁ ^ 2 := by
        calc t₀ ≤ 9 * T₁ / 4 := ht₀_hi
          _ ≤ 400 * T₁ := by linarith only [hT₁]
          _ ≤ T₁ * T₁ := mul_le_mul_of_nonneg_right hT₁ hT₁_pos.le
          _ = T₁ ^ 2 := (sq T₁).symm
      calc Real.log t₀ ≤ Real.log (T₁ ^ 2) := Real.log_le_log ht₀_pos h3_le
        _ = 2 * Real.log T₁ := by
            rw [Real.log_pow]
            ring
    have hsq_t₀ : √(t₀ * L₁ / G) ≤ 2 * √(T₁ * L₁ / G) := by
      have h1 : t₀ * L₁ / G ≤ 4 * (T₁ * L₁ / G) := by
        have hLG_nn : 0 ≤ L₁ / G := by positivity
        calc t₀ * L₁ / G = t₀ * (L₁ / G) := mul_div_assoc _ _ _
          _ ≤ (4 * T₁) * (L₁ / G) := mul_le_mul_of_nonneg_right (by linarith) hLG_nn
          _ = 4 * (T₁ * L₁ / G) := by ring
      have hsq4 : √(4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      calc √(t₀ * L₁ / G) ≤ √(4 * (T₁ * L₁ / G)) := Real.sqrt_le_sqrt h1
        _ = 2 * √(T₁ * L₁ / G) := by rw [Real.sqrt_mul (by norm_num), hsq4]
    have hrpow_t₀ : t₀ ^ (1 / 12 : ℝ) ≤ 2 * T₁ ^ (1 / 12 : ℝ) := by
      have h4_12 : (4 : ℝ) ^ (1 / 12 : ℝ) ≤ 2 := by
        calc (4 : ℝ) ^ (1 / 12 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := by
              rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      calc t₀ ^ (1 / 12 : ℝ) ≤ (4 * T₁) ^ (1 / 12 : ℝ) :=
            Real.rpow_le_rpow ht₀_pos.le (by linarith) (by norm_num)
        _ = (4 : ℝ) ^ (1 / 12 : ℝ) * T₁ ^ (1 / 12 : ℝ) :=
            Real.mul_rpow (by norm_num) hT₁_pos.le
        _ ≤ 2 * T₁ ^ (1 / 12 : ℝ) := mul_le_mul_of_nonneg_right h4_12 (by positivity)
    have hlog_t₀_nn : 0 ≤ Real.log t₀ := Real.log_nonneg (by linarith)
    have hp_a : √(t₀ * L₁ / G) * Real.log t₀ ≤ 4 * (√(T₁ * L₁ / G) * Real.log T₁) := by
      calc √(t₀ * L₁ / G) * Real.log t₀
          ≤ (2 * √(T₁ * L₁ / G)) * (2 * Real.log T₁) :=
            mul_le_mul hsq_t₀ hlog_t₀ hlog_t₀_nn (by positivity)
        _ = 4 * (√(T₁ * L₁ / G) * Real.log T₁) := by ring
    have hp_b : t₀ ^ (1 / 12 : ℝ) * Real.log t₀ ≤ 4 * (T₁ ^ (1 / 12 : ℝ) * Real.log T₁) := by
      calc t₀ ^ (1 / 12 : ℝ) * Real.log t₀
          ≤ (2 * T₁ ^ (1 / 12 : ℝ)) * (2 * Real.log T₁) :=
            mul_le_mul hrpow_t₀ hlog_t₀ hlog_t₀_nn (by positivity)
        _ = 4 * (T₁ ^ (1 / 12 : ℝ) * Real.log T₁) := by ring
    refine hr3.trans ?_
    calc C_reg3 * (√(t₀ * L₁ / G) * Real.log t₀ + t₀ ^ (1 / 12 : ℝ) * Real.log t₀)
        ≤ C_reg3 * (4 * (√(T₁ * L₁ / G) * Real.log T₁) + 4 * (T₁ ^ (1 / 12 : ℝ) * Real.log T₁)) :=
          mul_le_mul_of_nonneg_left (add_le_add hp_a hp_b) hC_reg3.le
      _ = C_reg3 * (4 * (√(T₁ * L₁ / G) * Real.log T₁ + T₁ ^ (1 / 12 : ℝ) * Real.log T₁)) := by
          ring
      _ ≤ C_reg3 * (6 * (√(T₁ * L₁ / G) * Real.log T₁ + T₁ ^ (1 / 12 : ℝ) * Real.log T₁)) := by
          refine mul_le_mul_of_nonneg_left ?_ hC_reg3.le
          have ha_nn : 0 ≤ √(T₁ * L₁ / G) * Real.log T₁ := by positivity
          have hb_nn : 0 ≤ T₁ ^ (1 / 12 : ℝ) * Real.log T₁ := by positivity
          linarith only [ha_nn, hb_nn]
      _ = 6 * C_reg3 * (√(T₁ * L₁ / G) * Real.log T₁ + T₁ ^ (1 / 12 : ℝ) * Real.log T₁) := by
          ring
  rw [hsg_split, hnear_split]
  have htri_all := (norm_add_le _ _).trans (add_le_add hdiff_tot
    ((norm_add_le _ _).trans (add_le_add hS₃_tot hrem_tot)))
  have h1_le_t12 : 1 ≤ T₁ ^ (1 / 12 : ℝ) * Real.log T₁ :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (by linarith only [hT₁]) (by norm_num)) hlog_T₁_ge1
  refine htri_all.trans ?_
  set A₁ : ℝ := √(T₁ * L₁ / G) * Real.log T₁
  set A₂ : ℝ := T₁ ^ (1 / 12 : ℝ) * Real.log T₁
  set A₃ : ℝ := G * T₁ ^ (-(1 / 2 : ℝ)) * Real.log T₁
  set S : ℝ := A₁ + A₂ + A₃
  have hA₁ : 0 ≤ A₁ := by positivity
  have hA₂ : 1 ≤ A₂ := h1_le_t12
  have hA₃ : 0 ≤ A₃ := by positivity
  have h1_le_S : 1 ≤ S := by
    dsimp only [S]
    linarith only [hA₁, hA₂, hA₃]
  have hp1 : 16 * C_d * C_coarse * A₃ ≤ 16 * C_d * C_coarse * S :=
    mul_le_mul_of_nonneg_left (by
      dsimp only [S]
      linarith only [hA₁, hA₂]) (by positivity)
  have hp2 : 6 * C_reg3 * (A₁ + A₂) ≤ 6 * C_reg3 * S :=
    mul_le_mul_of_nonneg_left (by
      dsimp only [S]
      linarith only [hA₃]) (by positivity)
  have hp3 : 12 * C_Φ * C_coarse + 2 * C₁₄ * (2 : ℝ) ^ (26 : ℝ) ≤
      (12 * C_Φ * C_coarse + 2 * C₁₄ * (2 : ℝ) ^ (26 : ℝ)) * S :=
    le_mul_of_one_le_right (by positivity) h1_le_S
  have hexp_C : C_sg * S =
      16 * C_d * C_coarse * S +
        (12 * C_Φ * C_coarse + 2 * C₁₄ * (2 : ℝ) ^ (26 : ℝ)) * S +
        6 * C_reg3 * S + S := by
    dsimp only [C_sg]
    ring
  change _ ≤ C_sg * S
  rw [hexp_C]
  linarith only [hp1, hp2, hp3, h1_le_S]

end RiemannZeta
