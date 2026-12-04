module

public import PaperLib.NumberTheory.WhittakerShimuraKummerEisenstein.HermitianConeGamma
public import PaperLib.NumberTheory.WhittakerShimuraKummerEisenstein.ShimuraConfluentHypergeometric
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.MeasureTheory.Measure.HermitianMatrix.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.HermitianMatrix.Lebesgue

/-!
# Contour-Shifting Fourier Vanishing for Shimura's Integral at $s = 0$

This module provides an independent, direct Cauchy contour-shifting proof of the holomorphic
limit Fourier vanishing theorem at $s = 0$ for Shimura's confluent hypergeometric integral
$\Xi(Y, \beta; k, 0)$ whenever $\beta \in \mathrm{Herm}_n(\mathbb{C})$ has a strictly negative
eigenvalue and $k \ge 2n$, under standard Lean axioms.

## Main declarations

* `SiegelEisenstein.integral_linear_inv_pow_cexp_eq_zero`: one-dimensional Cauchy contour
  vanishing of $\int_{\mathbb{R}} (x + a)^{-k} e^{-2\pi i t x}\,dx$ for $k \ge 2$,
  $\mathrm{Im}(a) > 0$, and $t < 0$.
* `SiegelEisenstein.integral_linear_inv_pow_cexp_neg_one_witness`: concrete non-degenerate witness
  at $k = 2$, $a = i$, and $t = -1$.
* `SiegelEisenstein.shimuraXi_zero_eq_zero_of_hasNegEigenvalue_cauchy`: direct proof that
  $\Xi(Y, \beta; k, 0) = 0$ for $k \ge 2n$, $Y \in \mathrm{Herm}_n^+(\mathbb{C})$, and $\beta$
  having a negative eigenvalue.

## Source correspondence

* G. Shimura, *Confluent hypergeometric functions on tube domains*, Math. Ann. 260 (1982),
  269–302; G. Shimura, *Euler Products and Eisenstein Series*, CBMS 93, AMS, 1997.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Matrix Set Topology
open scoped ComplexConjugate ComplexOrder Interval RealInnerProductSpace

namespace SiegelEisenstein

section OneDimCauchy

private lemma integrable_linear_inv_pow_cexp {k : ℕ} (hk : 2 ≤ k) {a : ℂ} (ha : 0 < a.im)
    (t : ℝ) :
    Integrable (fun x : ℝ ↦
      (((x : ℂ) + a) ^ k)⁻¹ * cexp (-2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ))) := by
  let f : ℝ → ℂ := fun x ↦
    (((x : ℂ) + a) ^ k)⁻¹ * cexp (-2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ))
  have hcont : Continuous f := by
    have hlin : Continuous fun x : ℝ ↦ (x : ℂ) + a := Complex.continuous_ofReal.add continuous_const
    have hne : ∀ x : ℝ, ((x : ℂ) + a) ^ k ≠ 0 := by
      intro x h0
      have hz : (x : ℂ) + a = 0 := eq_zero_of_pow_eq_zero h0
      have him := congrArg Complex.im hz
      simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.zero_im] at him
      linarith
    have h1 : Continuous fun x : ℝ ↦ (((x : ℂ) + a) ^ k)⁻¹ := (hlin.pow k).inv₀ hne
    have h2 : Continuous fun x : ℝ ↦ cexp (-2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    exact h1.mul h2
  have him_ne : a.im⁻¹ ≠ 0 := inv_ne_zero ha.ne'
  have hbase : Integrable fun x : ℝ ↦ (1 + (a.im⁻¹ * x + a.re * a.im⁻¹) ^ 2)⁻¹ := by
    have h1 : Integrable fun u : ℝ ↦ (1 + (u + a.re * a.im⁻¹) ^ 2)⁻¹ := by
      have hmp := measurePreserving_add_right (volume : Measure ℝ) (a.re * a.im⁻¹)
      exact (hmp.integrable_comp_emb (Homeomorph.addRight (a.re * a.im⁻¹)).measurableEmbedding
        (g := fun u : ℝ ↦ (1 + u ^ 2)⁻¹)).mpr integrable_inv_one_add_sq
    exact h1.comp_mul_left' him_ne
  refine (hbase.const_mul (a.im ^ k)⁻¹).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with x
  have hnorm_ge : a.im ≤ ‖(x : ℂ) + a‖ := by
    calc a.im = |((x : ℂ) + a).im| := by simp [abs_of_pos ha]
      _ ≤ ‖(x : ℂ) + a‖ := Complex.abs_im_le_norm _
  have hexp_norm : ‖cexp (-2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (-2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ)).re = 0 := by
      have hcast : (-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (x : ℂ)) =
          Complex.I * ((-2 * Real.pi * t * x : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.I_mul_re, Complex.ofReal_im, neg_zero]
    rw [hre, Real.exp_zero]
  have hpow_ge : a.im ^ k * (1 + (a.im⁻¹ * x + a.re * a.im⁻¹) ^ 2) ≤ ‖(x : ℂ) + a‖ ^ k := by
    have hsq : ‖(x : ℂ) + a‖ ^ 2 = a.im ^ 2 * (1 + (a.im⁻¹ * x + a.re * a.im⁻¹) ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add]
      field_simp [ha.ne']
      ring
    have hpow_sub : a.im ^ (k - 2) ≤ ‖(x : ℂ) + a‖ ^ (k - 2) :=
      pow_le_pow_left₀ ha.le hnorm_ge (k - 2)
    have hsplit : k = 2 + (k - 2) := by omega
    calc a.im ^ k * (1 + (a.im⁻¹ * x + a.re * a.im⁻¹) ^ 2)
        = (a.im ^ 2 * (1 + (a.im⁻¹ * x + a.re * a.im⁻¹) ^ 2)) * a.im ^ (k - 2) := by
          conv_lhs => rw [hsplit, pow_add]
          ring
      _ = ‖(x : ℂ) + a‖ ^ 2 * a.im ^ (k - 2) := by rw [hsq]
      _ ≤ ‖(x : ℂ) + a‖ ^ 2 * ‖(x : ℂ) + a‖ ^ (k - 2) :=
          mul_le_mul_of_nonneg_left hpow_sub (sq_nonneg _)
      _ = ‖(x : ℂ) + a‖ ^ k := by
          conv_rhs => rw [hsplit, pow_add]
  have hpos_lhs : 0 < a.im ^ k * (1 + (a.im⁻¹ * x + a.re * a.im⁻¹) ^ 2) := by positivity
  have hnorm_f : ‖f x‖ = (‖(x : ℂ) + a‖ ^ k)⁻¹ := by
    dsimp only [f]
    rw [norm_mul, norm_inv, norm_pow, hexp_norm, mul_one]
  rw [hnorm_f]
  calc (‖(x : ℂ) + a‖ ^ k)⁻¹
      ≤ (a.im ^ k * (1 + (a.im⁻¹ * x + a.re * a.im⁻¹) ^ 2))⁻¹ :=
        inv_anti₀ hpos_lhs hpow_ge
    _ = (a.im ^ k)⁻¹ * (1 + (a.im⁻¹ * x + a.re * a.im⁻¹) ^ 2)⁻¹ := by rw [mul_inv]

private lemma differentiableOn_linear_inv_pow_cexp (k : ℕ) {a : ℂ} (ha : 0 < a.im)
    (t : ℝ) (R : ℝ) (hR : 0 ≤ R) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ ((z + a) ^ k)⁻¹ * cexp (-2 * Real.pi * Complex.I * (t : ℂ) * z))
      ([[(-R), R]] ×ℂ [[(0 : ℝ), R]]) := by
  have hrect : ∀ z ∈ ([[(-R), R]] ×ℂ [[(0 : ℝ), R]]), (z + a) ^ k ≠ 0 := by
    intro z hz h0
    have him_mem : z.im ∈ [[(0 : ℝ), R]] := (Complex.mem_reProdIm.mp hz).2
    rw [Set.uIcc_of_le hR] at him_mem
    have hz_im : 0 ≤ z.im := him_mem.1
    have hza : z + a = 0 := eq_zero_of_pow_eq_zero h0
    have him := congrArg Complex.im hza
    simp only [Complex.add_im, Complex.zero_im] at him
    linarith
  have h1 : DifferentiableOn ℂ (fun z : ℂ ↦ ((z + a) ^ k)⁻¹)
      ([[(-R), R]] ×ℂ [[(0 : ℝ), R]]) :=
    ((differentiable_id.add (differentiable_const a)).pow k).differentiableOn.inv hrect
  have h2 : DifferentiableOn ℂ
      (fun z : ℂ ↦ cexp (-2 * Real.pi * Complex.I * (t : ℂ) * z))
      ([[(-R), R]] ×ℂ [[(0 : ℝ), R]]) :=
    ((differentiable_const _).mul differentiable_id).cexp.differentiableOn
  exact h1.mul h2

/-- Cauchy contour vanishing for the 1D upper-half-plane Fourier integral
$\int_{\mathbb{R}} (x + a)^{-k} e^{-2\pi i t x}\,dx = 0$ when $k \ge 2$, $\mathrm{Im}(a) > 0$,
and $t < 0$. -/
theorem integral_linear_inv_pow_cexp_eq_zero {k : ℕ} (hk : 2 ≤ k) {a : ℂ} (ha : 0 < a.im)
    {t : ℝ} (ht : t < 0) :
    ∫ x : ℝ, (((x : ℂ) + a) ^ k)⁻¹ * cexp (-2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ)) = 0 := by
  let f : ℂ → ℂ := fun z ↦ ((z + a) ^ k)⁻¹ * cexp (-2 * Real.pi * Complex.I * (t : ℂ) * z)
  have hint : Integrable (fun x : ℝ ↦ f (x : ℂ)) := integrable_linear_inv_pow_cexp hk ha t
  have hlim : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, f (x : ℂ)) atTop
      (𝓝 (∫ x : ℝ, f (x : ℂ))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have hbound : ∀ᶠ R : ℝ in atTop, ‖∫ x in (-R)..R, f (x : ℂ)‖ ≤ 10 / R := by
    filter_upwards [eventually_ge_atTop (max 2 (2 * |a.re| + 2))] with R hR
    have hR2 : 2 ≤ R := (le_max_left _ _).trans hR
    have hRa : 2 * |a.re| + 2 ≤ R := (le_max_right _ _).trans hR
    have hRpos : 0 < R := by linarith
    have hdiff := differentiableOn_linear_inv_pow_cexp k ha t R hRpos.le
    let z₀ : ℂ := (-R : ℂ)
    let w₀ : ℂ := (R : ℂ) + Complex.I * (R : ℂ)
    have hzre : z₀.re = -R := by simp [z₀]
    have hzim : z₀.im = 0 := by simp [z₀]
    have hwre : w₀.re = R := by simp [w₀]
    have hwim : w₀.im = R := by simp [w₀]
    have hdiff_rect : DifferentiableOn ℂ f ([[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]]) := by
      rw [hzre, hzim, hwre, hwim]
      exact hdiff
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z₀ w₀ hdiff_rect
    simp only [hzre, hzim, hwre, hwim, Complex.ofReal_zero, zero_mul, add_zero,
      Complex.ofReal_neg] at hrect
    have hbot : ∫ x in (-R)..R, f (x : ℂ) =
        (∫ x in (-R)..R, f ((x : ℂ) + (R : ℂ) * Complex.I)) -
          Complex.I • (∫ y in (0 : ℝ)..R, f ((R : ℂ) + (y : ℂ) * Complex.I)) +
          Complex.I • (∫ y in (0 : ℝ)..R, f ((-R : ℂ) + (y : ℂ) * Complex.I)) := by
      linear_combination hrect
    have hexp_le : ∀ (u y : ℝ), 0 ≤ y →
        ‖cexp (-2 * Real.pi * Complex.I * (t : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I))‖ ≤ 1 := by
      intro u y hy
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have hre : (-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) *
          ((u : ℂ) + (y : ℂ) * Complex.I)).re = 2 * Real.pi * t * y := by
        have h1 : -2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I) =
            ((2 * Real.pi * t * y : ℝ) : ℂ) +
              Complex.I * ((-2 * Real.pi * t * u : ℝ) : ℂ) := by
          push_cast
          ring_nf
          simp [Complex.I_sq]
        rw [h1, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im]
        simp
      rw [hre]
      have hpi : 0 ≤ Real.pi := Real.pi_pos.le
      have h2pit : 2 * Real.pi * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) ht.le
      exact mul_nonpos_of_nonpos_of_nonneg h2pit hy
    have htop : ‖∫ x in (-R)..R, f ((x : ℂ) + (R : ℂ) * Complex.I)‖ ≤ 2 / R := by
      have hle : ∀ x ∈ Set.uIoc (-R) R,
          ‖f ((x : ℂ) + (R : ℂ) * Complex.I)‖ ≤ (R ^ 2)⁻¹ := by
        intro x _
        dsimp only [f]
        rw [norm_mul, norm_inv, norm_pow]
        have hnorm_ge : R ≤ ‖(x : ℂ) + (R : ℂ) * Complex.I + a‖ := by
          calc R ≤ R + a.im := le_add_of_nonneg_right ha.le
            _ = |((x : ℂ) + (R : ℂ) * Complex.I + a).im| := by
                simp [abs_of_pos (by linarith : 0 < R + a.im)]
            _ ≤ ‖(x : ℂ) + (R : ℂ) * Complex.I + a‖ := Complex.abs_im_le_norm _
        have hpow_ge : R ^ 2 ≤ ‖(x : ℂ) + (R : ℂ) * Complex.I + a‖ ^ k := by
          calc R ^ 2 ≤ R ^ k := pow_le_pow_right₀ (by linarith) hk
            _ ≤ ‖(x : ℂ) + (R : ℂ) * Complex.I + a‖ ^ k := pow_le_pow_left₀ hRpos.le hnorm_ge k
        have h1 : (‖(x : ℂ) + (R : ℂ) * Complex.I + a‖ ^ k)⁻¹ ≤ (R ^ 2)⁻¹ :=
          inv_anti₀ (sq_pos_of_pos hRpos) hpow_ge
        calc (‖(x : ℂ) + (R : ℂ) * Complex.I + a‖ ^ k)⁻¹ *
              ‖cexp (-2 * Real.pi * Complex.I * (t : ℂ) * ((x : ℂ) + (R : ℂ) * Complex.I))‖
            ≤ (‖(x : ℂ) + (R : ℂ) * Complex.I + a‖ ^ k)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left (hexp_le x R hRpos.le) (by positivity)
          _ ≤ (R ^ 2)⁻¹ := by simpa using h1
      calc ‖∫ x in (-R)..R, f ((x : ℂ) + (R : ℂ) * Complex.I)‖
          ≤ (R ^ 2)⁻¹ * |R - -R| := intervalIntegral.norm_integral_le_of_norm_le_const hle
        _ = 2 / R := by
            rw [show R - -R = 2 * R by ring, abs_of_pos (by linarith)]
            field_simp [hRpos.ne']
    have hvert : ∀ s : ℝ, s = R ∨ s = -R →
        ‖Complex.I • ∫ y in (0 : ℝ)..R, f ((s : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 4 / R := by
      intro s hs
      rw [norm_smul, Complex.norm_I, one_mul]
      have hle : ∀ y ∈ Set.uIoc (0 : ℝ) R,
          ‖f ((s : ℂ) + (y : ℂ) * Complex.I)‖ ≤ ((R / 2) ^ 2)⁻¹ := by
        intro y hy
        rw [Set.uIoc_of_le hRpos.le] at hy
        dsimp only [f]
        rw [norm_mul, norm_inv, norm_pow]
        have hre_ge : R / 2 ≤ |((s : ℂ) + (y : ℂ) * Complex.I + a).re| := by
          have hre_eq : ((s : ℂ) + (y : ℂ) * Complex.I + a).re = s + a.re := by simp
          rw [hre_eq]
          rcases hs with hsR | hsR
          · rw [hsR]
            have : R / 2 ≤ R + a.re := by
              have := neg_abs_le a.re
              linarith
            exact this.trans (le_abs_self _)
          · rw [hsR]
            have : R / 2 ≤ -((-R) + a.re) := by
              have := le_abs_self a.re
              linarith
            exact this.trans (neg_le_abs _)
        have hnorm_ge : R / 2 ≤ ‖(s : ℂ) + (y : ℂ) * Complex.I + a‖ :=
          hre_ge.trans (Complex.abs_re_le_norm _)
        have hRhalf : 1 ≤ R / 2 := by linarith
        have hpow_ge : (R / 2) ^ 2 ≤ ‖(s : ℂ) + (y : ℂ) * Complex.I + a‖ ^ k := by
          calc (R / 2) ^ 2 ≤ (R / 2) ^ k := pow_le_pow_right₀ hRhalf hk
            _ ≤ ‖(s : ℂ) + (y : ℂ) * Complex.I + a‖ ^ k :=
              pow_le_pow_left₀ (by linarith) hnorm_ge k
        have h1 : (‖(s : ℂ) + (y : ℂ) * Complex.I + a‖ ^ k)⁻¹ ≤ ((R / 2) ^ 2)⁻¹ :=
          inv_anti₀ (sq_pos_of_pos (by linarith)) hpow_ge
        calc (‖(s : ℂ) + (y : ℂ) * Complex.I + a‖ ^ k)⁻¹ *
              ‖cexp (-2 * Real.pi * Complex.I * (t : ℂ) * ((s : ℂ) + (y : ℂ) * Complex.I))‖
            ≤ (‖(s : ℂ) + (y : ℂ) * Complex.I + a‖ ^ k)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left (hexp_le s y hy.1.le) (by positivity)
          _ ≤ ((R / 2) ^ 2)⁻¹ := by simpa using h1
      calc ‖∫ y in (0 : ℝ)..R, f ((s : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ ((R / 2) ^ 2)⁻¹ * |R - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hle
        _ = 4 / R := by
            rw [sub_zero, abs_of_pos hRpos]
            field_simp [hRpos.ne']
            ring
    have hright := hvert R (Or.inl rfl)
    have hleft := hvert (-R) (Or.inr rfl)
    simp only [Complex.ofReal_neg] at hleft
    rw [hbot]
    have htri1 := norm_add_le
      ((∫ x in (-R)..R, f ((x : ℂ) + (R : ℂ) * Complex.I)) -
        Complex.I • ∫ y in (0 : ℝ)..R, f ((R : ℂ) + (y : ℂ) * Complex.I))
      (Complex.I • ∫ y in (0 : ℝ)..R, f ((-R : ℂ) + (y : ℂ) * Complex.I))
    have htri2 := norm_sub_le
      (∫ x in (-R)..R, f ((x : ℂ) + (R : ℂ) * Complex.I))
      (Complex.I • ∫ y in (0 : ℝ)..R, f ((R : ℂ) + (y : ℂ) * Complex.I))
    calc ‖((∫ x in (-R)..R, f ((x : ℂ) + (R : ℂ) * Complex.I)) -
            Complex.I • ∫ y in (0 : ℝ)..R, f ((R : ℂ) + (y : ℂ) * Complex.I)) +
            Complex.I • ∫ y in (0 : ℝ)..R, f ((-R : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ 2 / R + 4 / R + 4 / R := by linarith
      _ = 10 / R := by ring
  have htend0 : Tendsto (fun R : ℝ ↦ 10 / R) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (10 : ℝ))).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hnorm0 : Tendsto (fun R : ℝ ↦ ‖∫ x in (-R)..R, f (x : ℂ)‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound htend0
  exact tendsto_nhds_unique hlim (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0)

/-- Non-degenerate one-dimensional Cauchy contour-vanishing witness at $k = 2$, $a = i$, and
$t = -1$: $\int_{\mathbb{R}} (x + i)^{-2} e^{2\pi i x}\,dx = 0$. -/
theorem integral_linear_inv_pow_cexp_neg_one_witness :
    ∫ x : ℝ, (((x : ℂ) + Complex.I) ^ 2)⁻¹ * cexp (2 * Real.pi * Complex.I * (x : ℂ)) = 0 := by
  have h := integral_linear_inv_pow_cexp_eq_zero (k := 2) le_rfl (a := Complex.I)
    (by simp) (t := -1) (by norm_num)
  simpa using h

end OneDimCauchy

section CauchyFourierVanishing

private def permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if σ j = i then (1 : ℂ) else 0

private lemma permMatrix_mem_unitaryGroup {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permMatrix σ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i k
  simp only [Matrix.mul_apply, Matrix.star_apply, permMatrix, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · by_cases hik : i = k
    · subst hik; simp
    · have hne : σ (σ.symm i) ≠ k := by simpa using hik
      simp [hik]
  · intro j _ hj
    have hne : σ j ≠ i := fun h ↦ hj (σ.injective (by simpa using h))
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma unitary_hermitianConj_symm_posDef {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ)
    {Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)} (hY : Y ∈ hermPosDefSet n) :
    (Matrix.UnitaryGroup.hermitianConj U).symm Y ∈ hermPosDefSet n := by
  rw [mem_hermPosDefSet_iff, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_coe _, fun x hx ↦ ?_⟩
  have hYpos := Matrix.posDef_iff_dotProduct_mulVec.mp (mem_hermPosDefSet_iff.mp hY)
  have hUU : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  let z : Fin n → ℂ := (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ x
  have hz : z ≠ 0 := by
    intro h0
    apply hx
    calc x = ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ)) *ᵥ x := by
          rw [hUU, Matrix.one_mulVec]
      _ = (U : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ z := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hquad : star x ⬝ᵥ ((Matrix.UnitaryGroup.hermitianConj U).symm Y :
      Matrix (Fin n) (Fin n) ℂ) *ᵥ x =
      star z ⬝ᵥ (Y : Matrix (Fin n) (Fin n) ℂ) *ᵥ z := by
    rw [Matrix.UnitaryGroup.coe_hermitianConj_symm_apply]
    have hstar : star z = star x ᵥ* (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
      simp [z, Matrix.star_mulVec]
    calc star x ⬝ᵥ ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (Y : Matrix (Fin n) (Fin n) ℂ) *
          (U : Matrix (Fin n) (Fin n) ℂ)) *ᵥ x
        = star x ⬝ᵥ (U : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ
            ((Y : Matrix (Fin n) (Fin n) ℂ) *ᵥ z) := by
          simp only [z, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (star x ᵥ* (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) ⬝ᵥ
            ((Y : Matrix (Fin n) (Fin n) ℂ) *ᵥ z) :=
          Matrix.dotProduct_mulVec _ _ _
      _ = star z ⬝ᵥ (Y : Matrix (Fin n) (Fin n) ℂ) *ᵥ z := by rw [hstar]
  rw [hquad]
  exact hYpos.2 hz

private lemma conj_diagonal_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : Fin n → ℂ) :
    (permMatrix σ)ᴴ * Matrix.diagonal d * permMatrix σ = Matrix.diagonal (fun i ↦ d (σ i)) := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMatrix, Matrix.of_apply,
    apply_ite star]
  rw [Finset.sum_eq_single (σ i)]
  · simp only [Matrix.diagonal_apply]
    by_cases hik : i = k
    · subst hik; simp
    · have hne : σ k ≠ σ i := fun h ↦ hik (σ.injective h).symm
      simp [hne, hik]
  · intro l _ hl
    have hne : σ i ≠ l := fun h ↦ hl h.symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma block_add_I_det_factor {m : ℕ}
    (W₀ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ)) (w : Fin m → ℂ)
    (Y' : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ))
    (hY' : Y' ∈ hermPosDefSet (m + 1)) :
    let Y₀ := (hermBlockEquiv m Y').1
    let u := (hermBlockEquiv m Y').2.1
    let r := (hermBlockEquiv m Y').2.2
    let M₀ : Matrix (Fin m) (Fin m) ℂ :=
      (W₀ : Matrix (Fin m) (Fin m) ℂ) + Complex.I • (Y₀ : Matrix (Fin m) (Fin m) ℂ)
    let b : Fin m → ℂ := fun i ↦ w i + Complex.I * u i
    let c : Fin m → ℂ := fun j ↦ star (w j) + Complex.I * star (u j)
    let a : ℂ := Complex.I * (r : ℂ) - c ⬝ᵥ (M₀⁻¹ *ᵥ b)
    0 < a.im ∧
      ∀ y : ℝ,
        (((hermBlockEquiv m).symm (W₀, w, y) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) +
          Complex.I • (Y' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)).det =
          M₀.det * ((y : ℂ) + a) := by
  intro Y₀ u r M₀ b c a
  have hY'_eq : Y' = (hermBlockEquiv m).symm (Y₀, u, r) :=
    ((hermBlockEquiv m).symm_apply_apply Y').symm
  have hY'pos : ((hermBlockEquiv m).symm (Y₀, u, r) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).PosDef := by
    rw [← hY'_eq]
    exact mem_hermPosDefSet_iff.mp hY'
  have hY₀ : Y₀ ∈ hermPosDefSet m :=
    mem_hermPosDefSet_iff.mpr ((hermBlock_posDef_iff Y₀ u r).mp hY'pos).1
  have hM₀_det : M₀.det ≠ 0 := det_add_I_posDef_ne_zero hY₀ W₀
  have hM₀_unit : IsUnit M₀ := (Matrix.isUnit_iff_isUnit_det M₀).mpr hM₀_det.isUnit
  have hMM : M₀ * M₀⁻¹ = 1 := Matrix.mul_nonsing_inv M₀ hM₀_det.isUnit
  have him : 0 < a.im := by
    let W₀₀ := (hermBlockEquiv m).symm (W₀, w, 0)
    let v : Fin m → ℂ := -(M₀⁻¹ *ᵥ b)
    let ξ : Fin (m + 1) → ℂ := Fin.snoc v 1
    have hξ : ξ ≠ 0 := by
      intro h0
      have h1 : ξ (Fin.last m) = 0 := congrFun h0 (Fin.last m)
      simp [ξ] at h1
    have hmulVec_cast : ∀ i : Fin m,
        (((W₀₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) +
          Complex.I • (Y' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) *ᵥ ξ) i.castSucc = 0 := by
      intro i
      dsimp only [W₀₀, ξ]
      simp only [Matrix.mulVec, _root_.dotProduct, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, mul_one,
        hermBlockEquiv_symm_castSucc_castSucc, hermBlockEquiv_symm_castSucc_last]
      have hYcc : ∀ j : Fin m, (Y' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) i.castSucc j.castSucc =
          (Y₀ : Matrix (Fin m) (Fin m) ℂ) i j := fun j ↦ by
        rw [hY'_eq, hermBlockEquiv_symm_castSucc_castSucc]
      have hYcl : (Y' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) i.castSucc (Fin.last m) = u i := by
        rw [hY'_eq, hermBlockEquiv_symm_castSucc_last]
      simp_rw [hYcc, hYcl]
      have hsum : ∑ j : Fin m, ((W₀ : Matrix (Fin m) (Fin m) ℂ) i j +
            Complex.I * (Y₀ : Matrix (Fin m) (Fin m) ℂ) i j) * v j = (M₀ *ᵥ v) i := rfl
      rw [hsum]
      have hMv : M₀ *ᵥ v = -b := by
        simp only [v, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
      have hMvi : (M₀ *ᵥ v) i = -b i := congrFun hMv i
      rw [hMvi]
      simp [b]
    have hmulVec_last :
        (((W₀₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) +
          Complex.I • (Y' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) *ᵥ ξ) (Fin.last m) = a := by
      dsimp only [W₀₀, ξ]
      simp only [Matrix.mulVec, _root_.dotProduct, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, mul_one,
        hermBlockEquiv_symm_last_castSucc, hermBlockEquiv_symm_last_last, Complex.ofReal_zero,
        zero_add]
      have hYlc : ∀ j : Fin m, (Y' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (Fin.last m) j.castSucc =
          star (u j) := fun j ↦ by
        rw [hY'_eq, hermBlockEquiv_symm_last_castSucc]
      have hYll : (Y' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (Fin.last m) (Fin.last m) =
          (r : ℂ) := by
        rw [hY'_eq, hermBlockEquiv_symm_last_last]
      simp_rw [hYlc, hYll]
      have hsum : ∑ j : Fin m, (star (w j) + Complex.I * star (u j)) * v j = c ⬝ᵥ v := rfl
      rw [hsum]
      simp only [a, v, dotProduct_neg]
      ring
    have hquad_eq :
        star ξ ⬝ᵥ ((W₀₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) +
          Complex.I • (Y' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) *ᵥ ξ = a := by
      simp only [_root_.dotProduct, Fin.sum_univ_castSucc, Pi.star_apply]
      simp_rw [hmulVec_cast, hmulVec_last]
      simp [ξ]
    have hquad_split :
        star ξ ⬝ᵥ ((W₀₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) +
          Complex.I • (Y' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) *ᵥ ξ =
          star ξ ⬝ᵥ (W₀₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *ᵥ ξ +
            Complex.I * (star ξ ⬝ᵥ (Y' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *ᵥ ξ) := by
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, _root_.dotProduct_add,
        _root_.dotProduct_smul, smul_eq_mul]
    have himW : (star ξ ⬝ᵥ (W₀₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *ᵥ ξ).im = 0 :=
      (isHermitian_coe W₀₀).im_star_dotProduct_mulVec_self ξ
    have hreY : 0 < (star ξ ⬝ᵥ (Y' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *ᵥ ξ).re :=
      (mem_hermPosDefSet_iff.mp hY').re_dotProduct_pos hξ
    rw [← hquad_eq, hquad_split, Complex.add_im, himW, zero_add, Complex.I_mul_im]
    exact hreY
  refine ⟨him, fun y ↦ ?_⟩
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    ((hermBlockEquiv m).symm (W₀, w, y) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) +
      Complex.I • (Y' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
  let : Invertible M₀ := hM₀_unit.invertible
  have hblocks : A.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks M₀
        (Matrix.of fun i (_ : Fin 1) ↦ b i)
        (Matrix.of fun (_ : Fin 1) j ↦ c j)
        (Matrix.of fun (_ _ : Fin 1) ↦ (y : ℂ) + Complex.I * (r : ℂ)) := by
    ext p q
    have hlast : Fin.natAdd m (0 : Fin 1) = Fin.last m := by ext; simp
    have hcast : ∀ i : Fin m, Fin.castAdd 1 i = i.castSucc := fun _ ↦ rfl
    rcases p with i₀ | i₁ <;> rcases q with j₀ | j₁
    · simp only [A, Matrix.submatrix_apply, finSumFinEquiv_apply_left, hcast,
        Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        hermBlockEquiv_symm_castSucc_castSucc, M₀]
      rw [hY'_eq, hermBlockEquiv_symm_castSucc_castSucc]
    · simp only [A, Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        hcast, Fin.eq_zero j₁, hlast, Matrix.fromBlocks_apply₁₂, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, hermBlockEquiv_symm_castSucc_last, b]
      rw [hY'_eq, hermBlockEquiv_symm_castSucc_last]
    · simp only [A, Matrix.submatrix_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
        hcast, Fin.eq_zero i₁, hlast, Matrix.fromBlocks_apply₂₁, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, hermBlockEquiv_symm_last_castSucc, c]
      rw [hY'_eq, hermBlockEquiv_symm_last_castSucc]
    · simp only [A, Matrix.submatrix_apply, finSumFinEquiv_apply_right, Fin.eq_zero i₁,
        Fin.eq_zero j₁, hlast, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply, hermBlockEquiv_symm_last_last]
      rw [hY'_eq, hermBlockEquiv_symm_last_last]
  have hdet_sub : A.det = (A.submatrix finSumFinEquiv finSumFinEquiv).det :=
    (Matrix.det_submatrix_equiv_self finSumFinEquiv A).symm
  rw [hdet_sub, hblocks, Matrix.det_fromBlocks₁₁, Matrix.det_fin_one]
  congr 1
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, invOf_eq_nonsing_inv,
    _root_.dotProduct, Matrix.mulVec, a]
  have hsum_eq : ∑ j : Fin m, (∑ k : Fin m, c k * M₀⁻¹ k j) * b j =
      ∑ k : Fin m, c k * ∑ j : Fin m, M₀⁻¹ k j * b j := by
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum]
  rw [hsum_eq]
  ring

/-- Direct Cauchy contour-shifting proof of the holomorphic limit Fourier vanishing theorem:
for $k \ge 2n$, $Y \in \mathrm{Herm}_n^+(\mathbb{C})$, and $\beta \in \mathrm{Herm}_n(\mathbb{C})$
with a strictly negative eigenvalue, $\Xi(Y, \beta; k, 0) = 0$. -/
theorem shimuraXi_zero_eq_zero_of_hasNegEigenvalue_cauchy {n k : ℕ} (hk : 2 * n ≤ k)
    {Y β : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)}
    (hY : Y ∈ hermPosDefSet n) (hβ : hasNegEigenvalue n β) :
    shimuraXi n k 0 Y β = 0 := by
  obtain ⟨i₀, hi₀⟩ := (hasNegEigenvalue_iff_exists_eigenvalue_neg β).mp hβ
  cases n with
  | zero => exact Fin.elim0 i₀
  | succ m =>
    have hk2 : 2 ≤ k := by omega
    have hconv : (2 * ((m + 1 : ℕ) : ℝ) - 1) < (k : ℝ) + 2 * (0 : ℂ).re := by
      have hk_real : (2 * ((m + 1 : ℕ) : ℝ)) ≤ (k : ℝ) := by exact_mod_cast hk
      simp only [Complex.zero_re, mul_zero, add_zero]
      linarith
    have hint_orig : Integrable (shimuraXiIntegrand (m + 1) k 0 Y β)
        (TauCeti.hermitianLebesgue (m + 1)) :=
      integrable_shimuraXiIntegrand hconv hY β
    let hβH := isHermitian_coe β
    let U₀ : Matrix.unitaryGroup (Fin (m + 1)) ℂ := hβH.eigenvectorUnitary
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i₀ (Fin.last m)
    let P : Matrix.unitaryGroup (Fin (m + 1)) ℂ := ⟨permMatrix σ, permMatrix_mem_unitaryGroup σ⟩
    let U₁ : Matrix.unitaryGroup (Fin (m + 1)) ℂ := U₀ * P
    let Y' : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :=
      (Matrix.UnitaryGroup.hermitianConj U₁).symm Y
    have hY' : Y' ∈ hermPosDefSet (m + 1) := unitary_hermitianConj_symm_posDef U₁ hY
    let β' : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :=
      (Matrix.UnitaryGroup.hermitianConj U₁).symm β
    have hβ'_diag : (β' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) =
        Matrix.diagonal (fun i ↦ (hβH.eigenvalues (σ i) : ℂ)) := by
      rw [Matrix.UnitaryGroup.coe_hermitianConj_symm_apply]
      have hspec : (β : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) =
          (U₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
            Matrix.diagonal (fun i ↦ (hβH.eigenvalues i : ℂ)) *
            (U₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ := by
        have hs := hβH.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hs
        exact hs
      have hU₀ : (U₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ *
          (U₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U₀.2
      have hU₁_coe : (U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) =
          (U₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) * permMatrix σ := rfl
      have hU₁_adj : (U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ =
          (permMatrix σ)ᴴ * (U₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ := by
        rw [hU₁_coe, Matrix.conjTranspose_mul]
      rw [hU₁_adj, hU₁_coe]
      conv_lhs => rw [hspec]
      calc ((permMatrix σ)ᴴ * (U₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ) *
            ((U₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
              Matrix.diagonal (fun i ↦ (hβH.eigenvalues i : ℂ)) *
              (U₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ) *
            ((U₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) * permMatrix σ)
          = (permMatrix σ)ᴴ *
              (((U₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ *
                (U₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) *
                Matrix.diagonal (fun i ↦ (hβH.eigenvalues i : ℂ)) *
                ((U₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ *
                  (U₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ))) * permMatrix σ := by
            simp only [Matrix.mul_assoc]
        _ = (permMatrix σ)ᴴ * Matrix.diagonal (fun i ↦ (hβH.eigenvalues i : ℂ)) * permMatrix σ := by
            rw [hU₀, Matrix.one_mul, Matrix.mul_one]
        _ = Matrix.diagonal (fun i ↦ (hβH.eigenvalues (σ i) : ℂ)) :=
            conj_diagonal_permMatrix σ _
    let eU :=
      (Matrix.UnitaryGroup.hermitianConj U₁).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
    let eB := (hermBlockEquiv m).toHomeomorph.toMeasurableEquiv
    have hmpU : MeasurePreserving eU
        (TauCeti.hermitianLebesgue (m + 1)) (TauCeti.hermitianLebesgue (m + 1)) :=
      Matrix.UnitaryGroup.measurePreserving_hermitianConj_hermitianLebesgue U₁
    have hmpB : MeasurePreserving eB.symm
        ((TauCeti.hermitianLebesgue m).prod (volume.prod volume))
        (TauCeti.hermitianLebesgue (m + 1)) :=
      (measurePreserving_hermBlockEquiv m).symm eB
    let F : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ) × (Fin m → ℂ) × ℝ → ℂ :=
      fun p ↦ shimuraXiIntegrand (m + 1) k 0 Y β (eU (eB.symm p))
    have hF_int : Integrable F ((TauCeti.hermitianLebesgue m).prod (volume.prod volume)) := by
      have h1 : Integrable (fun W ↦ shimuraXiIntegrand (m + 1) k 0 Y β (eU W))
          (TauCeti.hermitianLebesgue (m + 1)) :=
        (hmpU.integrable_comp_emb eU.measurableEmbedding).mpr hint_orig
      exact (hmpB.integrable_comp_emb eB.symm.measurableEmbedding).mpr h1
    have hxi_eq : shimuraXi (m + 1) k 0 Y β =
        ∫ p, F p ∂((TauCeti.hermitianLebesgue m).prod (volume.prod volume)) := by
      rw [shimuraXi_def, ← hmpU.integral_comp' (shimuraXiIntegrand (m + 1) k 0 Y β),
        ← hmpB.integral_comp' (fun W ↦ shimuraXiIntegrand (m + 1) k 0 Y β (eU W))]
    rw [hxi_eq, MeasureTheory.integral_prod F hF_int]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hF_int.prod_right_ae] with W₀ hW₀_int
    rw [MeasureTheory.integral_prod (fun p : (Fin m → ℂ) × ℝ ↦ F (W₀, p)) hW₀_int]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    have hfac := block_add_I_det_factor W₀ w Y' hY'
    dsimp only at hfac
    rcases hfac with ⟨ha_im, hdet_eq⟩
    let Y₀ := (hermBlockEquiv m Y').1
    let u := (hermBlockEquiv m Y').2.1
    let r := (hermBlockEquiv m Y').2.2
    let M₀ : Matrix (Fin m) (Fin m) ℂ :=
      (W₀ : Matrix (Fin m) (Fin m) ℂ) + Complex.I • (Y₀ : Matrix (Fin m) (Fin m) ℂ)
    let b : Fin m → ℂ := fun i ↦ w i + Complex.I * u i
    let c : Fin m → ℂ := fun j ↦ star (w j) + Complex.I * star (u j)
    let a : ℂ := Complex.I * (r : ℂ) - c ⬝ᵥ (M₀⁻¹ *ᵥ b)
    let c_rest : ℂ :=
      ∑ j : Fin m, (hβH.eigenvalues (σ j.castSucc) : ℂ) * (W₀ : Matrix (Fin m) (Fin m) ℂ) j j
    let K : ℂ := (M₀.det ^ k)⁻¹ * cexp (-2 * Real.pi * Complex.I * c_rest)
    let t : ℝ := hβH.eigenvalues i₀
    have ht : t < 0 := hi₀
    have hU₁_UU : (U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det *
        (U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ.det = 1 := by
      have hU₁_mul : (U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
          (U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U₁.2
      rw [← Matrix.det_mul, hU₁_mul, Matrix.det_one]
    have hF_fun : (fun y : ℝ ↦ F (W₀, (w, y))) = fun y : ℝ ↦
        K * ((((y : ℂ) + a) ^ k)⁻¹ * cexp (-2 * Real.pi * Complex.I * (t : ℂ) * (y : ℂ))) := by
      funext y
      let W := (hermBlockEquiv m).symm (W₀, w, y)
      have heB_symm : eB.symm (W₀, (w, y)) = W := rfl
      dsimp only [F]
      rw [heB_symm, shimuraXiIntegrand_zero]
      have hconj_X : (eU W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) =
          (U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
            (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
            (U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ :=
        Matrix.UnitaryGroup.coe_hermitianConj_apply U₁ W
      have hY_eq : (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) =
          (U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
            (Y' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
            (U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ := by
        have hy1 : (Matrix.UnitaryGroup.hermitianConj U₁) Y' = Y :=
          (Matrix.UnitaryGroup.hermitianConj U₁).apply_symm_apply Y
        rw [← hy1]
        exact Matrix.UnitaryGroup.coe_hermitianConj_apply U₁ Y'
      have hdet_conj : ((eU W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) +
          Complex.I • (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)).det =
          ((W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) +
            Complex.I • (Y' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)).det := by
        have hmat : (eU W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) +
            Complex.I • (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) =
            (U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
              ((W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) +
                Complex.I • (Y' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) *
              (U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ := by
          rw [hconj_X, hY_eq]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        rw [hmat, Matrix.det_mul, Matrix.det_mul]
        calc (U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det *
              ((W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) +
                Complex.I • (Y' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)).det *
              (U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ.det
            = ((U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det *
                (U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ.det) *
                ((W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) +
                  Complex.I • (Y' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)).det := by ring
          _ = ((W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) +
                Complex.I • (Y' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)).det := by
              rw [hU₁_UU, one_mul]
      have htr_conj : ((β : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
          (eU W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)).trace =
          c_rest + (t : ℂ) * (y : ℂ) := by
        rw [hconj_X]
        have hβW : ((β : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
            ((U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
              (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
              (U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ)).trace =
            ((β' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
              (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)).trace := by
          calc ((β : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
                ((U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
                  (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
                  (U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ)).trace
              = (((β : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
                  (U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) *
                  ((W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
                  (U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ)).trace := by
                simp only [Matrix.mul_assoc]
            _ = (((W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
                  (U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ) *
                  ((β : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
                  (U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ))).trace :=
                Matrix.trace_mul_comm _ _
            _ = ((W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
                  ((U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ *
                  (β : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
                  (U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ))).trace := by
                simp only [Matrix.mul_assoc]
            _ = (((U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ *
                  (β : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
                  (U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) *
                  (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)).trace :=
                Matrix.trace_mul_comm _ _
            _ = ((β' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
                  (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)).trace := by
                rw [← Matrix.UnitaryGroup.coe_hermitianConj_symm_apply U₁ β]
        rw [hβW, hβ'_diag]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Fin.sum_univ_castSucc]
        have hlast_σ : σ (Fin.last m) = i₀ := Equiv.swap_apply_right i₀ (Fin.last m)
        have hW_cc : ∀ j : Fin m, (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) j.castSucc j.castSucc =
            (W₀ : Matrix (Fin m) (Fin m) ℂ) j j := fun j ↦
          hermBlockEquiv_symm_castSucc_castSucc W₀ w y j j
        have hW_ll : (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (Fin.last m) (Fin.last m) =
            (y : ℂ) :=
          hermBlockEquiv_symm_last_last W₀ w y
        simp_rw [hW_cc, hW_ll, hlast_σ]
        rfl
      rw [hdet_conj, hdet_eq y, htr_conj, mul_pow, mul_inv]
      have hexp : cexp (-2 * Real.pi * Complex.I * (c_rest + (t : ℂ) * (y : ℂ))) =
          cexp (-2 * Real.pi * Complex.I * c_rest) *
            cexp (-2 * Real.pi * Complex.I * (t : ℂ) * (y : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1; ring
      rw [hexp]
      dsimp only [K]
      ring
    change (∫ y : ℝ, F (W₀, (w, y))) = 0
    rw [hF_fun, MeasureTheory.integral_const_mul,
      integral_linear_inv_pow_cexp_eq_zero hk2 ha_im ht, mul_zero]

end CauchyFourierVanishing

end SiegelEisenstein
