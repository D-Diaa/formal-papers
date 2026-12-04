/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Distributions.ShadowedRician
public import PaperLib.Probability.Distributions.RayleighFading.Erlang

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerSpecial
import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import PaperLib.Probability.Distributions.ShadowedRicianMoments
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Integer-Shape Shadowed-Rician Reduction, Erlang Mixture CDF, and Moments

When the Nakagami severity parameter $M \in \mathbb{N}$ ($M \ge 1$) is a positive integer,
Kummer's first transformation collapses ${}_1F_1(M; 1; \delta x) = e^{\delta x} {}_1F_1(1 - M; 1;
-\delta x)$ into a polynomial of degree $M - 1$. Consequently `shadowedRicianMeasure (M : ℝ) c Ω`
is a finite convex combination of `erlangMeasure (n + 1) (β - δ)` laws for $0 \le n < M$.

## Main declarations

* `PaperLib.ProbabilityTheory.shadowedRicianSeriesCoeff`,
  `PaperLib.ProbabilityTheory.shadowedRicianCDFWeight`: polynomial coefficients and Erlang-mixture
  weights, with `_def` lemmas and nonnegativity.
* `PaperLib.ProbabilityTheory.re_kummerM_nat_one_eq_exp_mul_sum`,
  `PaperLib.ProbabilityTheory.shadowedRicianPDFReal_nat`: finite-sum Kummer and density
  reductions.
* `PaperLib.ProbabilityTheory.measureReal_Iic_shadowedRicianMeasure_nat`,
  `PaperLib.ProbabilityTheory.measureReal_Iio_shadowedRicianMeasure_nat`,
  `PaperLib.ProbabilityTheory.cdf_shadowedRicianMeasure_nat`,
  `PaperLib.ProbabilityTheory.sum_shadowedRicianCDFWeight`,
  `PaperLib.ProbabilityTheory.measureReal_Iio_shadowedRicianMeasure_nat_eq_one_sub`: closed-form
  Erlang mixture CDF and convex-weight normalization $\sum_{n < M} Z_n = 1$.
* `PaperLib.ProbabilityTheory.integral_pow_mul_exp_neg_shadowedRicianMeasure_nat`: closed-form
  shifted power-Laplace moments $\int x^k e^{-s x}\,\mathrm{d}\mu(x)$ for $1 \le M$ and $s \ge 0$.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped ENNReal Nat NNReal ProbabilityTheory Real Topology

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-- Polynomial series coefficient `((M - 1)! * δ^n) / ((M - 1 - n)! * n! * (1)_n)` in the
integer-shape Kummer expansion of `shadowedRicianPDFReal (M : ℝ) c Ω`. -/
@[expose] def shadowedRicianSeriesCoeff (M : ℕ) (c Ω : ℝ) (n : ℕ) : ℝ :=
  ((M - 1).factorial : ℝ) * (shadowedRicianDelta (M : ℝ) c Ω) ^ n /
    (((M - 1 - n).factorial : ℝ) * (n.factorial : ℝ) * (ascPochhammer ℝ n).eval 1)

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.shadowedRicianSeriesCoeff`. -/
theorem shadowedRicianSeriesCoeff_def (M : ℕ) (c Ω : ℝ) (n : ℕ) :
    shadowedRicianSeriesCoeff M c Ω n =
      ((M - 1).factorial : ℝ) * (shadowedRicianDelta (M : ℝ) c Ω) ^ n /
        (((M - 1 - n).factorial : ℝ) * (n.factorial : ℝ) * (ascPochhammer ℝ n).eval 1) := rfl

/-- Erlang-mixture weight `Z_n` in the integer-shape Shadowed-Rician CDF expansion. -/
@[expose] def shadowedRicianCDFWeight (M : ℕ) (c Ω : ℝ) (n : ℕ) : ℝ :=
  shadowedRicianAlpha (M : ℝ) c Ω * ((M - 1).factorial : ℝ) *
      (shadowedRicianDelta (M : ℝ) c Ω) ^ n /
    (((M - 1 - n).factorial : ℝ) * (ascPochhammer ℝ n).eval 1 *
      (shadowedRicianBeta c - shadowedRicianDelta (M : ℝ) c Ω) ^ (n + 1))

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.shadowedRicianCDFWeight`. -/
theorem shadowedRicianCDFWeight_def (M : ℕ) (c Ω : ℝ) (n : ℕ) :
    shadowedRicianCDFWeight M c Ω n =
      shadowedRicianAlpha (M : ℝ) c Ω * ((M - 1).factorial : ℝ) *
          (shadowedRicianDelta (M : ℝ) c Ω) ^ n /
        (((M - 1 - n).factorial : ℝ) * (ascPochhammer ℝ n).eval 1 *
          (shadowedRicianBeta c - shadowedRicianDelta (M : ℝ) c Ω) ^ (n + 1)) := rfl

private lemma ascPochhammer_cast_real_eq_complex' (n : ℕ) (m : ℝ) :
    (((ascPochhammer ℝ n).eval m : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (m : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

private lemma one_add_nat_ne_zero_complex' (n : ℕ) : (1 : ℂ) + n ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma ascPochhammer_neg_natCast_real_eq {N k : ℕ} (hk : k ≤ N) :
    (ascPochhammer ℝ k).eval (-(N : ℝ)) =
      (-1 : ℝ) ^ k * ((N.factorial : ℝ) / ((N - k).factorial : ℝ)) := by
  induction k with
  | zero => simp [Nat.cast_ne_zero.mpr N.factorial_ne_zero]
  | succ j ih =>
    have hjn : j ≤ N := Nat.le_of_succ_le hk
    have hsub : N - j = (N - (j + 1)) + 1 := by omega
    have hfac_ne : ((N - (j + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (N - (j + 1)).factorial_ne_zero
    have hnj_ne : ((N - j : ℕ) : ℝ) ≠ 0 := by
      have : 0 < N - j := by omega
      exact_mod_cast this.ne'
    rw [ascPochhammer_succ_eval, ih hjn, pow_succ]
    have hfac : ((N - j).factorial : ℝ) = ((N - j : ℕ) : ℝ) * ((N - (j + 1)).factorial : ℝ) := by
      rw [hsub, Nat.factorial_succ]; push_cast; ring
    have hcast : -((N : ℝ)) + (j : ℝ) = -((N - j : ℕ) : ℝ) := by
      rw [Nat.cast_sub hjn]; ring
    rw [hfac, hcast]
    field_simp [hfac_ne, hnj_ne]

/-- Kummer finite-sum reduction for integer first parameter `M ≥ 1`:
`(Complex.kummerM (M : ℂ) 1 (t : ℂ)).re = exp t * ∑ n < M, ...`. -/
theorem re_kummerM_nat_one_eq_exp_mul_sum {M : ℕ} (hM : 1 ≤ M) (t : ℝ) :
    (Complex.kummerM ((M : ℕ) : ℂ) 1 (t : ℂ)).re =
      Real.exp t * ∑ n ∈ Finset.range M,
        ((M - 1).factorial : ℝ) * t ^ n /
          (((M - 1 - n).factorial : ℝ) * (n.factorial : ℝ) * (ascPochhammer ℝ n).eval 1) := by
  have hk := Complex.kummerM_kummer_transform ((M : ℕ) : ℂ) one_add_nat_ne_zero_complex' (t : ℂ)
  have h1M : (1 : ℂ) - ((M : ℕ) : ℂ) = -(((M - 1 : ℕ) : ℂ)) := by
    rw [Nat.cast_sub hM]; ring
  rw [h1M, Polynomial.kummerM_neg_natCast_eq_sum] at hk
  have hk_re := congrArg Complex.re hk
  have hexpC : Complex.exp (t : ℂ) = ((Real.exp t : ℝ) : ℂ) := by rw [Complex.ofReal_exp]
  rw [hexpC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hk_re
  rw [hk_re, Nat.sub_add_cancel hM]
  congr 1
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_le : n ≤ M - 1 := by rw [Finset.mem_range] at hn; omega
  have heqC :
      (ascPochhammer ℂ n).eval (-(((M - 1 : ℕ) : ℂ))) /
          ((ascPochhammer ℂ n).eval 1 * (n.factorial : ℂ)) * (-(t : ℂ)) ^ n =
        ((((M - 1).factorial : ℝ) * t ^ n /
          (((M - 1 - n).factorial : ℝ) * (n.factorial : ℝ) * (ascPochhammer ℝ n).eval 1) : ℝ) :
            ℂ) := by
    have hpochC : (ascPochhammer ℂ n).eval (-(((M - 1 : ℕ) : ℂ))) =
        (((ascPochhammer ℝ n).eval (-((M - 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
      have h := ascPochhammer_cast_real_eq_complex' n (-((M - 1 : ℕ) : ℝ))
      simpa using h.symm
    rw [hpochC, ascPochhammer_neg_natCast_real_eq hn_le, ascPochhammer_eval_one,
      ascPochhammer_eval_one]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_natCast]
    have hev : (-1 : ℂ) ^ n * (-(t : ℂ)) ^ n = (t : ℂ) ^ n := by
      rw [← mul_pow]; simp
    have hfac1 : (((M - 1 - n).factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (M - 1 - n).factorial_ne_zero
    have hfac2 : ((n.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    field_simp [hfac1, hfac2]
    linear_combination ((M - 1).factorial : ℂ) * hev
  rw [heqC, Complex.ofReal_re]

/-- Finite-sum form of `shadowedRicianPDFReal (M : ℝ) c Ω x` for integer shape `1 ≤ M`. -/
theorem shadowedRicianPDFReal_nat {M : ℕ} (hM : 1 ≤ M) {c Ω x : ℝ}
    (hc : 0 < c) (hΩ : 0 ≤ Ω) (hx : 0 < x) :
    shadowedRicianPDFReal (M : ℝ) c Ω x =
      shadowedRicianAlpha (M : ℝ) c Ω *
        Real.exp (-(shadowedRicianBeta c - shadowedRicianDelta (M : ℝ) c Ω) * x) *
        ∑ n ∈ Finset.range M, shadowedRicianSeriesCoeff M c Ω n * x ^ n := by
  have hm : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [shadowedRicianPDFReal_of_pos hm hc hΩ hx, Complex.ofReal_natCast,
    re_kummerM_nat_one_eq_exp_mul_sum hM,
    mul_assoc (shadowedRicianAlpha (M : ℝ) c Ω), ← mul_assoc (Real.exp _), ← Real.exp_add,
    show -shadowedRicianBeta c * x + shadowedRicianDelta (M : ℝ) c Ω * x =
      -(shadowedRicianBeta c - shadowedRicianDelta (M : ℝ) c Ω) * x by ring,
    ← mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [shadowedRicianSeriesCoeff_def, mul_pow]
  ring

/-- Nonnegativity of `shadowedRicianCDFWeight M c Ω n` for `1 ≤ M`, `0 < c`, `0 ≤ Ω`. -/
theorem shadowedRicianCDFWeight_nonneg {M : ℕ} (hM : 1 ≤ M) {c Ω : ℝ}
    (hc : 0 < c) (hΩ : 0 ≤ Ω) (n : ℕ) :
    0 ≤ shadowedRicianCDFWeight M c Ω n := by
  have hm : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hα := shadowedRicianAlpha_pos hm hc hΩ
  have hδ := shadowedRicianDelta_nonneg hm hc hΩ
  have hβδ := shadowedRicianBeta_sub_shadowedRicianDelta_pos hm hc hΩ
  rw [shadowedRicianCDFWeight_def, ascPochhammer_eval_one]
  positivity

private lemma shadowedRicianPDFReal_nat_eq_weighted_gamma {M : ℕ} (hM : 1 ≤ M) {c Ω x : ℝ}
    (hc : 0 < c) (hΩ : 0 ≤ Ω) (hx : 0 < x) :
    shadowedRicianPDFReal (M : ℝ) c Ω x =
      ∑ n ∈ Finset.range M,
        shadowedRicianCDFWeight M c Ω n *
          gammaPDFReal (n + 1 : ℕ) (shadowedRicianBeta c - shadowedRicianDelta (M : ℝ) c Ω) x := by
  have hm : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hβδ := shadowedRicianBeta_sub_shadowedRicianDelta_pos hm hc hΩ
  rw [shadowedRicianPDFReal_nat hM hc hΩ hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [gammaPDFReal, ite_eq_left hx.le, Real.rpow_natCast, Nat.cast_succ, add_sub_cancel_right,
    Real.rpow_natCast, Real.Gamma_nat_eq_factorial, shadowedRicianCDFWeight_def,
    shadowedRicianSeriesCoeff_def, ascPochhammer_eval_one, neg_mul]
  have hfac1 : ((M - 1 - n).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (M - 1 - n).factorial_ne_zero
  have hfac2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hβδ0 : (shadowedRicianBeta c - shadowedRicianDelta (M : ℝ) c Ω) ^ (n + 1) ≠ 0 :=
    (pow_pos hβδ (n + 1)).ne'
  field_simp [hfac1, hfac2, hβδ0]

private lemma measureReal_Iic_gammaPDFReal_nat_succ (n : ℕ) {ψ u : ℝ} (hψ : 0 < ψ) :
    ∫ x in Set.Iic u, gammaPDFReal (n + 1 : ℕ) ψ x = erlangCDF (n + 1) ψ u := by
  have ha : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  rw [← cdf_gammaMeasure_eq_integral ha hψ u, Nat.cast_succ,
    cdf_gammaMeasure_nat_succ n hψ u]

/-- Closed-form `Set.Iic` probability of `shadowedRicianMeasure (M : ℝ) c Ω` as an Erlang
mixture for integer shape `1 ≤ M`. -/
theorem measureReal_Iic_shadowedRicianMeasure_nat {M : ℕ} (hM : 1 ≤ M) {c Ω : ℝ}
    (hc : 0 < c) (hΩ : 0 ≤ Ω) (u : ℝ) :
    (shadowedRicianMeasure (M : ℝ) c Ω).real (Set.Iic u) =
      ∑ n ∈ Finset.range M,
        shadowedRicianCDFWeight M c Ω n *
          erlangCDF (n + 1) (shadowedRicianBeta c - shadowedRicianDelta (M : ℝ) c Ω) u := by
  have hm : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hβδ := shadowedRicianBeta_sub_shadowedRicianDelta_pos hm hc hΩ
  have hint_full := integrable_shadowedRicianPDFReal (M : ℝ) c Ω
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Iic u)] shadowedRicianPDFReal (M : ℝ) c Ω :=
    ae_of_all _ (shadowedRicianPDFReal_nonneg (M : ℝ) c Ω)
  have hpdf : shadowedRicianPDF (M : ℝ) c Ω =
      fun x ↦ ENNReal.ofReal (shadowedRicianPDFReal (M : ℝ) c Ω x) := rfl
  rw [shadowedRicianMeasure_def, hpdf,
    TauCeti.Probability.measureReal_withDensity_ofReal hnn measurableSet_Iic
      hint_full.aemeasurable.restrict]
  let g : ℕ → ℝ → ℝ := fun n x ↦
    shadowedRicianCDFWeight M c Ω n *
      gammaPDFReal (n + 1 : ℕ) (shadowedRicianBeta c - shadowedRicianDelta (M : ℝ) c Ω) x
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]
    simp
  have hae : ∀ᵐ x ∂(volume : Measure ℝ),
      x ∈ Set.Iic u → shadowedRicianPDFReal (M : ℝ) c Ω x = ∑ n ∈ Finset.range M, g n x := by
    filter_upwards [hne] with x hx _
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · rw [shadowedRicianPDFReal_of_nonpos hneg.le]
      symm
      exact Finset.sum_eq_zero fun n _ ↦ by
        dsimp only [g]
        rw [gammaPDFReal, ite_eq_right (not_le.mpr hneg), mul_zero]
    · exact shadowedRicianPDFReal_nat_eq_weighted_gamma hM hc hΩ hpos
  have hint_g : ∀ n ∈ Finset.range M, IntegrableOn (g n) (Set.Iic u) volume := fun n _ ↦ by
    have hint_gam : Integrable (gammaPDFReal (n + 1 : ℕ)
        (shadowedRicianBeta c - shadowedRicianDelta (M : ℝ) c Ω)) volume :=
      TauCeti.Probability.integrable_gammaPDFReal (by positivity) hβδ
    exact hint_gam.integrableOn.const_mul _
  rw [setIntegral_congr_ae measurableSet_Iic hae, integral_finsetSum _ hint_g]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp only [g]
  rw [integral_const_mul, measureReal_Iic_gammaPDFReal_nat_succ n hβδ]

/-- Closed-form `Set.Iio` probability of `shadowedRicianMeasure (M : ℝ) c Ω` for integer shape
`1 ≤ M`. -/
theorem measureReal_Iio_shadowedRicianMeasure_nat {M : ℕ} (hM : 1 ≤ M) {c Ω : ℝ}
    (hc : 0 < c) (hΩ : 0 ≤ Ω) (u : ℝ) :
    (shadowedRicianMeasure (M : ℝ) c Ω).real (Set.Iio u) =
      ∑ n ∈ Finset.range M,
        shadowedRicianCDFWeight M c Ω n *
          erlangCDF (n + 1) (shadowedRicianBeta c - shadowedRicianDelta (M : ℝ) c Ω) u := by
  rw [measureReal_congr (Iio_ae_eq_Iic' (measure_singleton u)),
    measureReal_Iic_shadowedRicianMeasure_nat hM hc hΩ u]

/-- Closed-form CDF of `shadowedRicianMeasure (M : ℝ) c Ω` for integer shape `1 ≤ M`. -/
theorem cdf_shadowedRicianMeasure_nat {M : ℕ} (hM : 1 ≤ M) {c Ω : ℝ}
    (hc : 0 < c) (hΩ : 0 ≤ Ω) (u : ℝ) :
    cdf (shadowedRicianMeasure (M : ℝ) c Ω) u =
      ∑ n ∈ Finset.range M,
        shadowedRicianCDFWeight M c Ω n *
          erlangCDF (n + 1) (shadowedRicianBeta c - shadowedRicianDelta (M : ℝ) c Ω) u := by
  have _ : IsProbabilityMeasure (shadowedRicianMeasure (M : ℝ) c Ω) :=
    isProbabilityMeasure_shadowedRicianMeasure (Nat.cast_pos.mpr hM) hc hΩ
  rw [cdf_eq_real, measureReal_Iic_shadowedRicianMeasure_nat hM hc hΩ u]

private lemma tendsto_finset_sum_atTop {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun u : ℝ ↦ ∑ i ∈ s, f i u) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For integer shape `1 ≤ M`, the Erlang-mixture weights `shadowedRicianCDFWeight M c Ω n` sum
to `1`. -/
theorem sum_shadowedRicianCDFWeight {M : ℕ} (hM : 1 ≤ M) {c Ω : ℝ}
    (hc : 0 < c) (hΩ : 0 ≤ Ω) :
    ∑ n ∈ Finset.range M, shadowedRicianCDFWeight M c Ω n = 1 := by
  have hm : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hβδ := shadowedRicianBeta_sub_shadowedRicianDelta_pos hm hc hΩ
  have _ : IsProbabilityMeasure (shadowedRicianMeasure (M : ℝ) c Ω) :=
    isProbabilityMeasure_shadowedRicianMeasure hm hc hΩ
  have hlim_lhs : Tendsto (fun u : ℝ ↦ (shadowedRicianMeasure (M : ℝ) c Ω).real (Set.Iic u))
      atTop (𝓝 1) := by
    have ht : Tendsto (fun u : ℝ ↦ cdf (shadowedRicianMeasure (M : ℝ) c Ω) u) atTop (𝓝 1) :=
      tendsto_cdf_atTop (shadowedRicianMeasure (M : ℝ) c Ω)
    simp_rw [cdf_eq_real] at ht
    exact ht
  have hlim_rhs : Tendsto (fun u : ℝ ↦ ∑ n ∈ Finset.range M,
      shadowedRicianCDFWeight M c Ω n *
        erlangCDF (n + 1) (shadowedRicianBeta c - shadowedRicianDelta (M : ℝ) c Ω) u)
      atTop (𝓝 (∑ n ∈ Finset.range M, shadowedRicianCDFWeight M c Ω n * 1)) := by
    refine tendsto_finset_sum_atTop _ _ _ fun n _ ↦ Tendsto.const_mul _ ?_
    have hcdf :
        erlangCDF (n + 1) (shadowedRicianBeta c - shadowedRicianDelta (M : ℝ) c Ω) =
          fun u ↦ cdf
            (erlangMeasure (n + 1) (shadowedRicianBeta c - shadowedRicianDelta (M : ℝ) c Ω))
            u := by
      ext u; exact (cdf_erlangMeasure (n + 1) hβδ u).symm
    rw [hcdf]
    exact tendsto_cdf_atTop _
  have heq : (fun u : ℝ ↦ (shadowedRicianMeasure (M : ℝ) c Ω).real (Set.Iic u)) =
      fun u ↦ ∑ n ∈ Finset.range M,
        shadowedRicianCDFWeight M c Ω n *
          erlangCDF (n + 1) (shadowedRicianBeta c - shadowedRicianDelta (M : ℝ) c Ω) u :=
    funext (measureReal_Iic_shadowedRicianMeasure_nat hM hc hΩ)
  rw [heq] at hlim_lhs
  simpa using (tendsto_nhds_unique hlim_lhs hlim_rhs).symm

/-- Explicit `1 - exp(-...) * sum` expansion of `(shadowedRicianMeasure (M : ℝ) c Ω).real (Iio u)`
for `0 ≤ u`. -/
theorem measureReal_Iio_shadowedRicianMeasure_nat_eq_one_sub {M : ℕ} (hM : 1 ≤ M) {c Ω u : ℝ}
    (hc : 0 < c) (hΩ : 0 ≤ Ω) (hu : 0 ≤ u) :
    (shadowedRicianMeasure (M : ℝ) c Ω).real (Set.Iio u) =
      ∑ n ∈ Finset.range M,
        shadowedRicianCDFWeight M c Ω n *
          (1 - Real.exp (-(shadowedRicianBeta c - shadowedRicianDelta (M : ℝ) c Ω) * u) *
            ∑ k ∈ Finset.range (n + 1),
              ((shadowedRicianBeta c - shadowedRicianDelta (M : ℝ) c Ω) * u) ^ k /
                (k.factorial : ℝ)) := by
  rw [measureReal_Iio_shadowedRicianMeasure_nat hM hc hΩ u]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [erlangCDF_of_nonneg (n + 1) _ hu]

/-- Closed-form shifted power-Laplace moment of `shadowedRicianMeasure (M : ℝ) c Ω` for integer
shape `1 ≤ M` and `0 ≤ s`:
`∫ x, x ^ k * exp (-s * x) ∂μ = α * ∑ n < M, coeff(n) * (k + n)! * (s + β - δ) ^ (-(k+n+1))`.
-/
theorem integral_pow_mul_exp_neg_shadowedRicianMeasure_nat {M : ℕ} (hM : 1 ≤ M) {c Ω s : ℝ}
    (hc : 0 < c) (hΩ : 0 ≤ Ω) (hs : 0 ≤ s) (k : ℕ) :
    ∫ x : ℝ, x ^ k * Real.exp (-s * x) ∂shadowedRicianMeasure (M : ℝ) c Ω =
      shadowedRicianAlpha (M : ℝ) c Ω *
        ∑ n ∈ Finset.range M,
          shadowedRicianSeriesCoeff M c Ω n * ((k + n).factorial : ℝ) *
            (s + (shadowedRicianBeta c - shadowedRicianDelta (M : ℝ) c Ω)) ^
              (-((k + n + 1 : ℕ) : ℤ)) := by
  have hm : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hβδ := shadowedRicianBeta_sub_shadowedRicianDelta_pos hm hc hΩ
  have ha : 0 < s + (shadowedRicianBeta c - shadowedRicianDelta (M : ℝ) c Ω) := by linarith
  rw [integral_shadowedRicianMeasure_eq]
  simp only [smul_eq_mul]
  let G : ℕ → ℝ → ℝ := fun n x ↦
    shadowedRicianAlpha (M : ℝ) c Ω * shadowedRicianSeriesCoeff M c Ω n *
      (x ^ (k + n) *
        Real.exp (-(s + (shadowedRicianBeta c - shadowedRicianDelta (M : ℝ) c Ω)) * x))
  have hcongr : Set.EqOn
      (fun x : ℝ ↦ shadowedRicianPDFReal (M : ℝ) c Ω x * (x ^ k * Real.exp (-s * x)))
      (fun x : ℝ ↦ ∑ n ∈ Finset.range M, G n x)
      (Set.Ioi 0) := by
    intro x (hx : 0 < x)
    dsimp only
    rw [shadowedRicianPDFReal_nat hM hc hΩ hx, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [G]
    calc shadowedRicianAlpha (M : ℝ) c Ω *
            Real.exp (-(shadowedRicianBeta c - shadowedRicianDelta (M : ℝ) c Ω) * x) *
            (shadowedRicianSeriesCoeff M c Ω n * x ^ n) * (x ^ k * Real.exp (-s * x))
        = shadowedRicianAlpha (M : ℝ) c Ω * shadowedRicianSeriesCoeff M c Ω n *
            ((x ^ k * x ^ n) *
              (Real.exp (-(shadowedRicianBeta c - shadowedRicianDelta (M : ℝ) c Ω) * x) *
                Real.exp (-s * x))) := by ring
      _ = shadowedRicianAlpha (M : ℝ) c Ω * shadowedRicianSeriesCoeff M c Ω n *
            (x ^ (k + n) *
              Real.exp (-(s + (shadowedRicianBeta c - shadowedRicianDelta (M : ℝ) c Ω)) * x)) := by
          rw [← pow_add, ← Real.exp_add,
            show -(shadowedRicianBeta c - shadowedRicianDelta (M : ℝ) c Ω) * x + -s * x =
              -(s + (shadowedRicianBeta c - shadowedRicianDelta (M : ℝ) c Ω)) * x by ring]
  have hcompl : ∫ x in (Set.Ioi (0 : ℝ))ᶜ,
      shadowedRicianPDFReal (M : ℝ) c Ω x * (x ^ k * Real.exp (-s * x)) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [Set.mem_compl_iff, Set.mem_Ioi, not_lt] at hx
    simp [shadowedRicianPDFReal_of_nonpos hx]
  have hint_full : Integrable
      (fun x : ℝ ↦ shadowedRicianPDFReal (M : ℝ) c Ω x * (x ^ k * Real.exp (-s * x))) volume := by
    simpa [smul_eq_mul] using integrable_shadowedRicianMeasure_iff.mp
      (integrable_pow_mul_exp_neg_mul_shadowedRicianMeasure hm hc hΩ hs k)
  have hsplit := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hint_full
  rw [hcompl, add_zero] at hsplit
  rw [← hsplit, setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hint_G : ∀ n ∈ Finset.range M, IntegrableOn (G n) (Set.Ioi 0) volume := fun n _ ↦ by
    have hr : IntegrableOn (fun x : ℝ ↦ x ^ (((k + n : ℕ) : ℝ) + 1 - 1) *
        Real.exp (-((s + (shadowedRicianBeta c - shadowedRicianDelta (M : ℝ) c Ω)) * x)))
        (Set.Ioi 0) :=
      Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
        (by positivity : (0 : ℝ) < ((k + n : ℕ) : ℝ) + 1) ha le_rfl
    refine (hr.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi).const_mul _
    rw [add_sub_cancel_right, Real.rpow_natCast, neg_mul]
  rw [integral_finsetSum _ hint_G, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp only [G]
  rw [integral_const_mul, mul_assoc]
  congr 1
  have heq : Set.EqOn
      (fun x : ℝ ↦ x ^ (k + n) *
        Real.exp (-(s + (shadowedRicianBeta c - shadowedRicianDelta (M : ℝ) c Ω)) * x))
      (fun x : ℝ ↦ x ^ (((k + n : ℕ) : ℝ) + 1 - 1) *
        Real.exp (-((s + (shadowedRicianBeta c - shadowedRicianDelta (M : ℝ) c Ω)) * x)))
      (Set.Ioi 0) := by
    intro x _; dsimp only; rw [add_sub_cancel_right, Real.rpow_natCast, neg_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    Real.integral_Ioi_zero_rpow_mul_exp_neg_mul
      (by positivity : (0 : ℝ) < ((k + n : ℕ) : ℝ) + 1) ha,
    Real.Gamma_nat_eq_factorial, Real.rpow_neg ha.le,
    show (((k + n : ℕ) : ℝ) + 1) = ((k + n + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, zpow_neg, zpow_natCast]
  ring

end PaperLib.ProbabilityTheory

end
