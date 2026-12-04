module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Analysis.Fourier.Continuous

/-!
# Integrability of real nonnegative Fourier transforms

This module establishes an unconditional `L¹` integrability criterion for the Fourier transform of
a continuous, integrable, uniformly bounded complex-valued function on a finite-dimensional real
inner-product space whose Fourier transform is real and nonnegative everywhere.

Testing the Fourier transform against shrinking Gaussians `ξ ↦ Complex.exp (-(t * ‖ξ‖ ^ 2 : ℝ))`
(`t > 0`) and applying the `L¹` Parseval--Fubini identity bounds the damped `L¹` integral by the
uniform bound on `F` times the `L¹` norm of the Fourier transform of a Gaussian, which equals `1` by
Fourier inversion at `0`. Passing `t_n = 1 / (n + 1) → 0⁺` via Fatou's lemma yields
`Integrable (𝓕 F)` under standard Lean axioms.

## Main results

* `PaperLib.MeasureTheory.integrable_fourier_of_nonneg`: if `F : V → ℂ` is continuous,
  integrable, and uniformly bounded (`∀ x, ‖F x‖ ≤ C`), and `𝓕 F` is real and nonnegative
  everywhere, then `Integrable (𝓕 F)`.

## References

* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press, 2016, §4.2,
  Lemma 4.8.
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  University Press, 1971, Ch. I, §1.
-/

public section

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory Filter Complex
open scoped FourierTransform Topology ENNReal

section Helpers

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Explicit real-valued formula for the Fourier transform of `ξ ↦ exp (-t‖ξ‖²)` when `t > 0`. -/
private theorem fourier_gaussian_eq_ofReal {t : ℝ} (ht : 0 < t) (w : V) :
    𝓕 (fun ξ : V ↦ Complex.exp (-(t * ‖ξ‖ ^ 2 : ℝ))) w =
      (((Real.pi / t) ^ ((Module.finrank ℝ V : ℝ) / 2) *
        Real.exp (-Real.pi ^ 2 * ‖w‖ ^ 2 / t) : ℝ) : ℂ) := by
  have htre : 0 < ((t : ℂ)).re := by simpa only [Complex.ofReal_re] using ht
  have heq : (fun ξ : V ↦ Complex.exp (-(t * ‖ξ‖ ^ 2 : ℝ))) =
      fun v : V ↦ Complex.exp (-(t : ℂ) * (‖v‖ : ℂ) ^ 2) := by
    funext v
    push_cast
    ring_nf
  rw [heq, fourier_gaussian_innerProductSpace htre w]
  have hpow : ((Real.pi : ℂ) / (t : ℂ)) ^ (Module.finrank ℝ V / 2 : ℂ) =
      (((Real.pi / t) ^ ((Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, ← Complex.ofReal_natCast,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) from by norm_num,
      ← Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]
  have hexp : Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖w‖ : ℂ) ^ 2 / (t : ℂ)) =
      ((Real.exp (-Real.pi ^ 2 * ‖w‖ ^ 2 / t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hpow, hexp, Complex.ofReal_mul]

/-- The Fourier transform of a Gaussian is integrable. -/
private theorem integrable_fourier_gaussian {t : ℝ} (ht : 0 < t) :
    Integrable (𝓕 fun ξ : V ↦ Complex.exp (-(t * ‖ξ‖ ^ 2 : ℝ))) := by
  have heq : (𝓕 fun ξ : V ↦ Complex.exp (-(t * ‖ξ‖ ^ 2 : ℝ))) = fun w : V ↦
      (((Real.pi / t) ^ ((Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-((Real.pi ^ 2 / t) * ‖w‖ ^ 2 : ℝ)) := by
    funext w
    rw [fourier_gaussian_eq_ofReal ht w]
    push_cast
    congr 1
    ring
  rw [heq]
  exact (TauCeti.integrable_cexp_neg_mul_sq_norm (V := V) (by positivity)).const_mul _

/-- The norm of the Fourier transform of a Gaussian equals its real part. -/
private theorem norm_fourier_gaussian_eq_re {t : ℝ} (ht : 0 < t) (w : V) :
    ‖𝓕 (fun ξ : V ↦ Complex.exp (-(t * ‖ξ‖ ^ 2 : ℝ))) w‖ =
      (𝓕 (fun ξ : V ↦ Complex.exp (-(t * ‖ξ‖ ^ 2 : ℝ))) w).re := by
  rw [fourier_gaussian_eq_ofReal ht w, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg]
  positivity

/-- The Fourier transform of a Gaussian integrates to `1`, by Fourier inversion at `0`. -/
private theorem integral_fourier_gaussian_eq_one {t : ℝ} (ht : 0 < t) :
    ∫ ξ : V, 𝓕 (fun x : V ↦ Complex.exp (-(t * ‖x‖ ^ 2 : ℝ))) ξ = 1 := by
  have hg_int : Integrable fun x : V ↦ Complex.exp (-(t * ‖x‖ ^ 2 : ℝ)) :=
    TauCeti.integrable_cexp_neg_mul_sq_norm ht
  have hg_cont : Continuous fun x : V ↦ Complex.exp (-(t * ‖x‖ ^ 2 : ℝ)) :=
    TauCeti.continuous_cexp_neg_mul_sq_norm t
  have hft_int : Integrable (𝓕 fun x : V ↦ Complex.exp (-(t * ‖x‖ ^ 2 : ℝ))) :=
    integrable_fourier_gaussian ht
  have h0 := congrFun (hg_cont.fourierInv_fourier_eq hg_int hft_int) 0
  rw [Real.fourierInv_eq] at h0
  simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero, Complex.ofReal_zero,
    Complex.exp_zero] at h0
  exact h0

/-- The `L¹` norm of the Fourier transform of a Gaussian is `1`. -/
private theorem integral_norm_fourier_gaussian_eq_one {t : ℝ} (ht : 0 < t) :
    ∫ ξ : V, ‖𝓕 (fun x : V ↦ Complex.exp (-(t * ‖x‖ ^ 2 : ℝ))) ξ‖ = 1 := by
  have hft_int : Integrable (𝓕 fun x : V ↦ Complex.exp (-(t * ‖x‖ ^ 2 : ℝ))) :=
    integrable_fourier_gaussian ht
  calc ∫ ξ : V, ‖𝓕 (fun x : V ↦ Complex.exp (-(t * ‖x‖ ^ 2 : ℝ))) ξ‖
      = ∫ ξ : V, (𝓕 (fun x : V ↦ Complex.exp (-(t * ‖x‖ ^ 2 : ℝ))) ξ).re :=
        integral_congr_ae (ae_of_all _ (norm_fourier_gaussian_eq_re ht))
    _ = (∫ ξ : V, 𝓕 (fun x : V ↦ Complex.exp (-(t * ‖x‖ ^ 2 : ℝ))) ξ).re := by
        simpa only [RCLike.re_to_complex] using integral_re hft_int
    _ = 1 := by rw [integral_fourier_gaussian_eq_one ht, Complex.one_re]

/-- For continuous integrable `F` bounded in norm by `C`, the Gaussian-tested integral of `𝓕 F`
has real part at most `C`. -/
private theorem re_integral_fourier_mul_gaussian_le {F : V → ℂ} (hint : Integrable F)
    (hcont : Continuous F) {C : ℝ} (hC : ∀ x : V, ‖F x‖ ≤ C) {t : ℝ} (ht : 0 < t) :
    (∫ ξ : V, 𝓕 F ξ * Complex.exp (-(t * ‖ξ‖ ^ 2 : ℝ))).re ≤ C := by
  have hgt_int : Integrable fun ξ : V ↦ Complex.exp (-(t * ‖ξ‖ ^ 2 : ℝ)) :=
    TauCeti.integrable_cexp_neg_mul_sq_norm ht
  have hft_gt_int : Integrable (𝓕 fun ξ : V ↦ Complex.exp (-(t * ‖ξ‖ ^ 2 : ℝ))) :=
    integrable_fourier_gaussian ht
  have hprod_int : Integrable fun x : V ↦
      F x * 𝓕 (fun ξ : V ↦ Complex.exp (-(t * ‖ξ‖ ^ 2 : ℝ))) x :=
    hft_gt_int.bdd_mul hcont.aestronglyMeasurable (ae_of_all _ hC)
  have hbridge : ∀ (f : V → ℂ) (ξ : V),
      VectorFourier.fourierIntegral 𝐞 volume (innerₗ V) f ξ = 𝓕 f ξ := fun f ξ ↦ by
    rw [Real.fourier_eq]
    simp only [VectorFourier.fourierIntegral, innerₗ_apply_apply]
  have hpars : (∫ ξ : V, 𝓕 F ξ * Complex.exp (-(t * ‖ξ‖ ^ 2 : ℝ))) =
      ∫ x : V, F x * 𝓕 (fun ξ : V ↦ Complex.exp (-(t * ‖ξ‖ ^ 2 : ℝ))) x := by
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
      Real.continuous_fourierChar
      (by simpa only [innerₗ_apply_apply] using continuous_inner :
        Continuous fun p : V × V ↦ (innerₗ V) p.1 p.2) hint hgt_int
    simpa only [flip_innerₗ, smul_eq_mul, hbridge] using h
  rw [hpars]
  calc (∫ x : V, F x * 𝓕 (fun ξ : V ↦ Complex.exp (-(t * ‖ξ‖ ^ 2 : ℝ))) x).re
      ≤ ‖∫ x : V, F x * 𝓕 (fun ξ : V ↦ Complex.exp (-(t * ‖ξ‖ ^ 2 : ℝ))) x‖ :=
        Complex.re_le_norm _
    _ ≤ ∫ x : V, ‖F x * 𝓕 (fun ξ : V ↦ Complex.exp (-(t * ‖ξ‖ ^ 2 : ℝ))) x‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : V, C * ‖𝓕 (fun ξ : V ↦ Complex.exp (-(t * ‖ξ‖ ^ 2 : ℝ))) x‖ := by
        refine integral_mono hprod_int.norm (hft_gt_int.norm.const_mul C) fun x ↦ ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
    _ = C * ∫ x : V, ‖𝓕 (fun ξ : V ↦ Complex.exp (-(t * ‖ξ‖ ^ 2 : ℝ))) x‖ :=
        integral_const_mul _ _
    _ = C := by rw [integral_norm_fourier_gaussian_eq_one ht, mul_one]

/-- The Gaussian-damped lower integral of `‖𝓕 F‖ₑ` is bounded uniformly by `ENNReal.ofReal C`. -/
private theorem lintegral_eNorm_fourier_mul_gaussian_le {F : V → ℂ} (hint : Integrable F)
    (hcont : Continuous F) {C : ℝ} (hC : ∀ x : V, ‖F x‖ ≤ C)
    (hft_real : ∀ ξ : V, (𝓕 F ξ).im = 0) (hft_nonneg : ∀ ξ : V, 0 ≤ (𝓕 F ξ).re)
    {t : ℝ} (ht : 0 < t) :
    ∫⁻ ξ : V, ‖𝓕 F ξ * Complex.exp (-(t * ‖ξ‖ ^ 2 : ℝ))‖ₑ ≤ ENNReal.ofReal C := by
  have hbound : ∀ ξ : V, ‖𝓕 F ξ‖ ≤ ∫ x : V, ‖F x‖ := fun ξ ↦
    VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞 volume (innerₗ V) F ξ
  have hft_cont : Continuous (𝓕 F) := hint.continuous_fourier
  have hprod_int : Integrable fun ξ : V ↦ 𝓕 F ξ * Complex.exp (-(t * ‖ξ‖ ^ 2 : ℝ)) :=
    (TauCeti.integrable_cexp_neg_mul_sq_norm ht).bdd_mul hft_cont.aestronglyMeasurable
      (ae_of_all _ hbound)
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hprod_int]
  refine ENNReal.ofReal_le_ofReal ?_
  have hnorm_eq : ∀ ξ : V, ‖𝓕 F ξ * Complex.exp (-(t * ‖ξ‖ ^ 2 : ℝ))‖ =
      (𝓕 F ξ * Complex.exp (-(t * ‖ξ‖ ^ 2 : ℝ))).re := by
    intro ξ
    have hft_eq : 𝓕 F ξ = ((𝓕 F ξ).re : ℂ) :=
      Complex.ext rfl (by simp only [Complex.ofReal_im, hft_real ξ])
    rw [hft_eq, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
      Complex.norm_real, Complex.ofReal_re,
      Real.norm_of_nonneg (mul_nonneg (hft_nonneg ξ) (Real.exp_nonneg _))]
  calc ∫ ξ : V, ‖𝓕 F ξ * Complex.exp (-(t * ‖ξ‖ ^ 2 : ℝ))‖
      = ∫ ξ : V, (𝓕 F ξ * Complex.exp (-(t * ‖ξ‖ ^ 2 : ℝ))).re :=
        integral_congr_ae (ae_of_all _ hnorm_eq)
    _ = (∫ ξ : V, 𝓕 F ξ * Complex.exp (-(t * ‖ξ‖ ^ 2 : ℝ))).re := by
        simpa only [RCLike.re_to_complex] using integral_re hprod_int
    _ ≤ C := re_integral_fourier_mul_gaussian_le hint hcont hC ht

end Helpers

/-- If `F : V → ℂ` on a finite-dimensional real inner-product space is continuous, integrable,
and uniformly bounded (`∀ x, ‖F x‖ ≤ C`), and its Fourier transform `𝓕 F` is real and
nonnegative everywhere, then `𝓕 F` is integrable.

The proof tests `𝓕 F` against shrinking Gaussians `ξ ↦ exp (-(t * ‖ξ‖ ^ 2))`, applies the
`L¹` Parseval--Fubini identity to bound the damped `L¹` norm uniformly by `C`, and passes
`t = 1 / (n + 1) → 0` via Fatou's lemma. -/
theorem integrable_fourier_of_nonneg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {F : V → ℂ}
    (hint : Integrable F) (hcont : Continuous F) {C : ℝ} (hC : ∀ x : V, ‖F x‖ ≤ C)
    (hft_real : ∀ ξ : V, (𝓕 F ξ).im = 0) (hft_nonneg : ∀ ξ : V, 0 ≤ (𝓕 F ξ).re) :
    Integrable (𝓕 F) := by
  have hft_cont : Continuous (𝓕 F) := hint.continuous_fourier
  let tn : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have htn_pos : ∀ n : ℕ, 0 < tn n := fun n ↦ by positivity
  have htn_lim : Tendsto tn atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hf_meas : ∀ n : ℕ, Measurable fun ξ : V ↦
      ‖𝓕 F ξ * Complex.exp (-(tn n * ‖ξ‖ ^ 2 : ℝ))‖ₑ := fun n ↦
    ((hft_cont.mul (TauCeti.continuous_cexp_neg_mul_sq_norm (tn n))).measurable).eNorm
  have hf_tendsto : ∀ ξ : V, Tendsto
      (fun n : ℕ ↦ ‖𝓕 F ξ * Complex.exp (-(tn n * ‖ξ‖ ^ 2 : ℝ))‖ₑ)
      atTop (𝓝 ‖𝓕 F ξ‖ₑ) := by
    intro ξ
    have h2 : Tendsto (fun n : ℕ ↦ Complex.exp (-(tn n * ‖ξ‖ ^ 2 : ℝ))) atTop (𝓝 1) :=
      (TauCeti.tendsto_cexp_neg_mul_sq_norm ξ).comp htn_lim
    have h3 : Tendsto (fun n : ℕ ↦ 𝓕 F ξ * Complex.exp (-(tn n * ‖ξ‖ ^ 2 : ℝ)))
        atTop (𝓝 (𝓕 F ξ)) := by
      simpa only [mul_one] using tendsto_const_nhds.mul h2
    exact h3.eNorm
  have hbound : ∫⁻ ξ : V, ‖𝓕 F ξ‖ₑ ≤ ENNReal.ofReal C := by
    calc ∫⁻ ξ : V, ‖𝓕 F ξ‖ₑ
        = ∫⁻ ξ : V, liminf
            (fun n : ℕ ↦ ‖𝓕 F ξ * Complex.exp (-(tn n * ‖ξ‖ ^ 2 : ℝ))‖ₑ) atTop :=
          lintegral_congr fun ξ ↦ ((hf_tendsto ξ).liminf_eq).symm
      _ ≤ liminf
            (fun n : ℕ ↦ ∫⁻ ξ : V, ‖𝓕 F ξ * Complex.exp (-(tn n * ‖ξ‖ ^ 2 : ℝ))‖ₑ) atTop :=
          lintegral_liminf_le hf_meas
      _ ≤ ENNReal.ofReal C := by
          apply liminf_le_of_le (h := fun b hb ↦ ?_)
          obtain ⟨n, hn⟩ := hb.exists
          exact hn.trans
            (lintegral_eNorm_fourier_mul_gaussian_le hint hcont hC hft_real hft_nonneg
              (htn_pos n))
  exact ⟨hft_cont.aestronglyMeasurable, hbound.trans_lt ENNReal.ofReal_lt_top⟩

end PaperLib.MeasureTheory
