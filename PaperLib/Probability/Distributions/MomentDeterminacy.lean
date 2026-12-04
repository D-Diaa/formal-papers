/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Moment, Stieltjes, and Laplace Transform Determinacy on $\mathbb{R}$

This module proves three classical uniqueness theorems for Borel probability measures on
$\mathbb{R}$ under standard Lean axioms:

1. `PaperLib.ProbabilityTheory.eq_of_forall_integral_pow_eq_of_tendsto`: a Cramér-type moment
   determinacy criterion — if two Borel probability measures on $\mathbb{R}$ have equal moments of
   all orders and the Taylor remainder $(|t|^N / N!) \int |x|^N\,d\mu(x)$ vanishes as
   $N \to \infty$ for every $t \in \mathbb{R}$, then the measures coincide.
2. `PaperLib.ProbabilityTheory.eq_of_forall_stieltjes_eq_Icc`: Stieltjes transform determinacy on
   $[0, 1]$ — if two probability measures supported on $[0, 1]$ have equal Stieltjes transforms
   $\int (1 + \ell x)^{-1}\,d\mu(x)$ for all $\ell \ge 0$, then they coincide.
3. `PaperLib.ProbabilityTheory.eq_of_forall_laplace_eq_Ici`: Laplace transform determinacy on
   $[0, \infty)$ — if two probability measures supported on $[0, \infty)$ have equal Laplace
   transforms $\int e^{-\lambda x}\,d\mu(x)$ for all $\lambda \ge 0$, then they coincide.

## Main declarations

- `PaperLib.ProbabilityTheory.eq_of_forall_integral_pow_eq_of_tendsto`
- `PaperLib.ProbabilityTheory.eq_of_forall_stieltjes_eq_Icc`
- `PaperLib.ProbabilityTheory.eq_of_forall_laplace_eq_Ici`

- `\label{sec:dist-moment-det}`: module overview.
- `\label{thm:dist-moment-det}`: `eq_of_forall_integral_pow_eq_of_tendsto`.
- `\label{thm:dist-stieltjes-det}`: `eq_of_forall_stieltjes_eq_Icc`.
- `\label{thm:dist-laplace-det}`: `eq_of_forall_laplace_eq_Ici`.

## References

- P. Billingsley, *Probability and Measure*, 3rd ed., Wiley Series in Probability and Mathematical
  Statistics, John Wiley & Sons, New York, 1995, Section 30, Theorem 30.1. ISBN `0-471-00710-2`,
  MR1324786, zbMATH `0944.60003`.
- W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed., John
  Wiley & Sons, New York, 1971, Chapter XIII, Section XIII.1, Theorem 1. ISBN `0-471-25709-5`,
  MR0270403, zbMATH `0219.60003`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace PaperLib.ProbabilityTheory

private lemma norm_cexp_I_mul_sub_sum_le (s : ℝ) (N : ℕ) :
    ‖Complex.exp ((s : ℂ) * I) -
        ∑ k ∈ Finset.range N, ((s : ℂ) * I) ^ k / (k.factorial : ℂ)‖ ≤
      |s| ^ N / (N.factorial : ℝ) := by
  induction N generalizing s with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, Complex.norm_exp_ofReal_mul_I, le_refl]
  | succ N ih =>
    let f : ℝ → ℂ := fun u ↦ Complex.exp ((u : ℂ) * I) -
      ∑ k ∈ Finset.range (N + 1), ((u : ℂ) * I) ^ k / (k.factorial : ℂ)
    let f' : ℝ → ℂ := fun u ↦ I * (Complex.exp ((u : ℂ) * I) -
      ∑ k ∈ Finset.range N, ((u : ℂ) * I) ^ k / (k.factorial : ℂ))
    have hderiv : ∀ u : ℝ, HasDerivAt f (f' u) u := fun u ↦ by
      have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp ((x : ℂ) * I))
          (Complex.exp ((u : ℂ) * I) * I) u := by
        have hlin : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * I) I u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const I
        simpa [mul_comm] using hlin.cexp
      have hsum : HasDerivAt
          (fun x : ℝ ↦ ∑ k ∈ Finset.range (N + 1), ((x : ℂ) * I) ^ k / (k.factorial : ℂ))
          (∑ k ∈ Finset.range N, I * (((u : ℂ) * I) ^ k / (k.factorial : ℂ))) u := by
        simp_rw [Finset.sum_range_succ']
        have htail : HasDerivAt
            (fun x : ℝ ↦ ∑ k ∈ Finset.range N,
              ((x : ℂ) * I) ^ (k + 1) / ((k + 1).factorial : ℂ))
            (∑ k ∈ Finset.range N, I * (((u : ℂ) * I) ^ k / (k.factorial : ℂ))) u := by
          refine HasDerivAt.fun_sum fun k _ ↦ ?_
          have hlin : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * I) I u := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const I
          have hpow := (hlin.pow (k + 1)).div_const (((k + 1).factorial : ℂ))
          refine hpow.congr_deriv ?_
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
          have hm : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          field_simp [hm]
        simpa using htail.add_const (1 : ℂ)
      refine (hexp.sub hsum).congr_deriv ?_
      dsimp only [f']
      rw [mul_sub, Finset.mul_sum, mul_comm (Complex.exp _) I]
    have hcont : Continuous f' := by
      refine continuous_const.mul ((Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).sub ?_)
      exact continuous_finsetSum _ fun k _ ↦
        ((Complex.continuous_ofReal.mul continuous_const).pow k).div_const _
    have hftc : f s = ∫ u in (0 : ℝ)..s, f' u := by
      have h0 : f 0 = 0 := by
        dsimp only [f]
        rw [Finset.sum_range_succ']
        simp
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
        (hcont.intervalIntegrable 0 s)
      rw [h0, sub_zero] at hint
      exact hint.symm
    have hbound : ∀ u : ℝ, ‖f' u‖ ≤ |u| ^ N / (N.factorial : ℝ) := fun u ↦ by
      dsimp only [f']
      rw [norm_mul, Complex.norm_I, one_mul]
      exact ih u
    rw [show Complex.exp ((s : ℂ) * I) -
        ∑ k ∈ Finset.range (N + 1), ((s : ℂ) * I) ^ k / (k.factorial : ℂ) = f s from rfl, hftc]
    rcases le_total 0 s with hs | hs
    · have hnorm : ‖∫ u in (0 : ℝ)..s, f' u‖ ≤ ∫ u in (0 : ℝ)..s, |u| ^ N / (N.factorial : ℝ) :=
        intervalIntegral.norm_integral_le_of_norm_le hs
          (Filter.Eventually.of_forall fun u _ ↦ hbound u)
          (((continuous_abs.pow N).div_const _).intervalIntegrable 0 s)
      have hcongr : EqOn (fun u : ℝ ↦ |u| ^ N / (N.factorial : ℝ))
          (fun u : ℝ ↦ u ^ N / (N.factorial : ℝ)) (Set.uIcc 0 s) := fun u hu ↦ by
        rw [Set.uIcc_of_le hs] at hu
        dsimp only
        rw [abs_of_nonneg hu.1]
      have hint_val : ∫ u in (0 : ℝ)..s, |u| ^ N / (N.factorial : ℝ) =
          |s| ^ (N + 1) / ((N + 1).factorial : ℝ) := by
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div, integral_pow,
          zero_pow (Nat.succ_ne_zero N), sub_zero, div_div, abs_of_nonneg hs,
          Nat.factorial_succ, Nat.cast_mul]
        push_cast; ring
      exact hnorm.trans_eq hint_val
    · rw [intervalIntegral.integral_symm s 0, norm_neg]
      have hnorm : ‖∫ u in s..(0 : ℝ), f' u‖ ≤ ∫ u in s..(0 : ℝ), |u| ^ N / (N.factorial : ℝ) :=
        intervalIntegral.norm_integral_le_of_norm_le hs
          (Filter.Eventually.of_forall fun u _ ↦ hbound u)
          (((continuous_abs.pow N).div_const _).intervalIntegrable s 0)
      have hcongr : EqOn (fun u : ℝ ↦ |u| ^ N / (N.factorial : ℝ))
          (fun u : ℝ ↦ (-u) ^ N / (N.factorial : ℝ)) (Set.uIcc s 0) := fun u hu ↦ by
        rw [Set.uIcc_of_le hs] at hu
        dsimp only
        rw [abs_of_nonpos hu.2]
      have hint_val : ∫ u in s..(0 : ℝ), |u| ^ N / (N.factorial : ℝ) =
          |s| ^ (N + 1) / ((N + 1).factorial : ℝ) := by
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div]
        have hcomp : ∫ u in s..(0 : ℝ), (-u) ^ N = ∫ u in (0 : ℝ)..(-s), u ^ N := by
          have := intervalIntegral.integral_comp_neg (a := s) (b := (0 : ℝ)) (fun u ↦ u ^ N)
          rw [neg_zero] at this
          exact this
        rw [hcomp, integral_pow, zero_pow (Nat.succ_ne_zero N), sub_zero, div_div,
          abs_of_nonpos hs, Nat.factorial_succ, Nat.cast_mul]
        push_cast; ring
      exact hnorm.trans_eq hint_val

/-- **Cramér-type moment determinacy on $\mathbb{R}$**: if two Borel probability measures
$\mu, \nu$ on $\mathbb{R}$ have finite equal moments of all orders and the Taylor remainder
$(|t|^N / N!) \int |x|^N\,d\mu(x)$ (resp. $d\nu(x)$) tends to $0$ as $N \to \infty$ for every
$t \in \mathbb{R}$, then $\mu = \nu$. -/
theorem eq_of_forall_integral_pow_eq_of_tendsto {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    (hν_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ν)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = ∫ x, x ^ k ∂ν)
    (hμ_rem : ∀ t : ℝ,
      Tendsto (fun N : ℕ ↦ (|t| ^ N / (N.factorial : ℝ)) * ∫ x, |x| ^ N ∂μ) atTop (𝓝 0))
    (hν_rem : ∀ t : ℝ,
      Tendsto (fun N : ℕ ↦ (|t| ^ N / (N.factorial : ℝ)) * ∫ x, |x| ^ N ∂ν) atTop (𝓝 0)) :
    μ = ν := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hchar : ∀ (σ : Measure ℝ) [IsProbabilityMeasure σ],
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) σ) →
      Tendsto (fun N : ℕ ↦ (|t| ^ N / (N.factorial : ℝ)) * ∫ x, |x| ^ N ∂σ) atTop (𝓝 0) →
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
          ((t : ℂ) * I) ^ k / (k.factorial : ℂ) * ((∫ x, x ^ k ∂σ : ℝ) : ℂ))
        atTop (𝓝 (charFun σ t)) := by
    intro σ _ hσ_int hσ_rem
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hσ_rem
    rw [norm_sub_rev, charFun_apply_real]
    have hsum_eq : ∑ k ∈ Finset.range N,
        ((t : ℂ) * I) ^ k / (k.factorial : ℂ) * ((∫ x, x ^ k ∂σ : ℝ) : ℂ) =
        ∫ x, (∑ k ∈ Finset.range N, (((t * x : ℝ) : ℂ) * I) ^ k / (k.factorial : ℂ)) ∂σ := by
      have hint_term : ∀ k ∈ Finset.range N,
          Integrable (fun x : ℝ ↦ (((t * x : ℝ) : ℂ) * I) ^ k / (k.factorial : ℂ)) σ := by
        intro k _
        have h1 : Integrable (fun x : ℝ ↦ ((x ^ k : ℝ) : ℂ)) σ :=
          (hσ_int k).ofReal
        have heq : (fun x : ℝ ↦ (((t * x : ℝ) : ℂ) * I) ^ k / (k.factorial : ℂ)) =
            fun x : ℝ ↦ (((t : ℂ) * I) ^ k / (k.factorial : ℂ)) * ((x ^ k : ℝ) : ℂ) := by
          ext x; push_cast; ring
        rw [heq]
        exact h1.const_mul _
      rw [integral_finsetSum _ hint_term]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have heq : (fun x : ℝ ↦ (((t * x : ℝ) : ℂ) * I) ^ k / (k.factorial : ℂ)) =
          fun x : ℝ ↦ (((t : ℂ) * I) ^ k / (k.factorial : ℂ)) * ((x ^ k : ℝ) : ℂ) := by
        ext x; push_cast; ring
      rw [heq, integral_const_mul]
      exact (congrArg (((t : ℂ) * I) ^ k / (k.factorial : ℂ) * ·) integral_ofReal).symm
    rw [hsum_eq]
    have hint_exp : Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * I)) σ := by
      refine Integrable.of_bound
        ((Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul
            continuous_const)).aestronglyMeasurable) 1 (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    have hint_poly : Integrable (fun x : ℝ ↦
        ∑ k ∈ Finset.range N, (((t * x : ℝ) : ℂ) * I) ^ k / (k.factorial : ℂ)) σ := by
      refine integrable_finsetSum _ fun k _ ↦ ?_
      have heq : (fun x : ℝ ↦ (((t * x : ℝ) : ℂ) * I) ^ k / (k.factorial : ℂ)) =
          fun x : ℝ ↦ (((t : ℂ) * I) ^ k / (k.factorial : ℂ)) * ((x ^ k : ℝ) : ℂ) := by
        ext x; push_cast; ring
      rw [heq]
      exact (hσ_int k).ofReal.const_mul _
    rw [← integral_sub hint_exp hint_poly]
    have hint_abs : Integrable (fun x : ℝ ↦ |t| ^ N / (N.factorial : ℝ) * |x| ^ N) σ := by
      have h1 : Integrable (fun x : ℝ ↦ |x| ^ N) σ := by
        simpa [Real.norm_eq_abs] using (hσ_int N).norm
      exact h1.const_mul _
    calc ‖∫ x, (Complex.exp ((t : ℂ) * (x : ℂ) * I) -
            ∑ k ∈ Finset.range N, (((t * x : ℝ) : ℂ) * I) ^ k / (k.factorial : ℂ)) ∂σ‖
        ≤ ∫ x, ‖Complex.exp ((t : ℂ) * (x : ℂ) * I) -
            ∑ k ∈ Finset.range N, (((t * x : ℝ) : ℂ) * I) ^ k / (k.factorial : ℂ)‖ ∂σ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, |t| ^ N / (N.factorial : ℝ) * |x| ^ N ∂σ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            hint_abs (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [← Complex.ofReal_mul]
          have h := norm_cexp_I_mul_sub_sum_le (t * x) N
          rw [abs_mul, mul_pow, mul_div_right_comm] at h
          exact h
      _ = |t| ^ N / (N.factorial : ℝ) * ∫ x, |x| ^ N ∂σ := integral_const_mul _ _
  have h1 := hchar μ hμ_int (hμ_rem t)
  have h2 := hchar ν hν_int (hν_rem t)
  have heq_seq : (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      ((t : ℂ) * I) ^ k / (k.factorial : ℂ) * ((∫ x, x ^ k ∂μ : ℝ) : ℂ)) =
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        ((t : ℂ) * I) ^ k / (k.factorial : ℂ) * ((∫ x, x ^ k ∂ν : ℝ) : ℂ)) := by
    ext N; exact Finset.sum_congr rfl fun k _ ↦ by rw [hmom k]
  rw [heq_seq] at h1
  exact tendsto_nhds_unique h1 h2

private lemma eq_of_forall_integral_pow_eq_Icc {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1) (hν : ∀ᵐ x ∂ν, x ∈ Icc (0 : ℝ) 1)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = ∫ x, x ^ k ∂ν) : μ = ν := by
  have hint : ∀ (σ : Measure ℝ) [IsProbabilityMeasure σ],
      (∀ᵐ x ∂σ, x ∈ Icc (0 : ℝ) 1) → ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) σ :=
    fun σ _ hσ k ↦ Integrable.of_bound (continuous_pow k).aestronglyMeasurable 1
      (hσ.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hx.1]
        exact pow_le_one₀ hx.1 hx.2)
  have hrem : ∀ (σ : Measure ℝ) [IsProbabilityMeasure σ],
      (∀ᵐ x ∂σ, x ∈ Icc (0 : ℝ) 1) → ∀ t : ℝ,
      Tendsto (fun N : ℕ ↦ (|t| ^ N / (N.factorial : ℝ)) * ∫ x, |x| ^ N ∂σ) atTop (𝓝 0) :=
    fun σ _ hσ t ↦ by
      refine squeeze_zero (fun N ↦ mul_nonneg (by positivity)
        (integral_nonneg fun _ ↦ by positivity)) (fun N ↦ ?_)
        (Real.summable_pow_div_factorial |t|).tendsto_atTop_zero
      have hle : ∫ x, |x| ^ N ∂σ ≤ 1 := by
        calc ∫ x, |x| ^ N ∂σ ≤ ∫ _ : ℝ, (1 : ℝ) ∂σ := by
              refine integral_mono_ae
                (Integrable.of_bound (continuous_abs.pow N).aestronglyMeasurable 1
                  (hσ.mono fun x hx ↦ by
                    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg x) N),
                      abs_of_nonneg hx.1]
                    exact pow_le_one₀ hx.1 hx.2))
                (integrable_const (1 : ℝ)) (hσ.mono fun x hx ↦ by
                  dsimp only; rw [abs_of_nonneg hx.1]; exact pow_le_one₀ hx.1 hx.2)
          _ = 1 := by simp
      exact mul_le_of_le_one_right (by positivity) hle
  exact eq_of_forall_integral_pow_eq_of_tendsto (hint μ hμ) (hint ν hν) hmom
    (hrem μ hμ) (hrem ν hν)

/-- **Stieltjes transform determinacy on $[0, 1]$**: if two Borel probability measures $\mu, \nu$
supported on $[0, 1]$ have identical Stieltjes transforms $\int (1 + \ell x)^{-1}\,d\mu(x) =
\int (1 + \ell x)^{-1}\,d\nu(x)$ for all $\ell \ge 0$, then $\mu = \nu$. -/
theorem eq_of_forall_stieltjes_eq_Icc {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1) (hν : ∀ᵐ x ∂ν, x ∈ Icc (0 : ℝ) 1)
    (hst : ∀ l : ℝ, 0 ≤ l → ∫ x, (1 + l * x)⁻¹ ∂μ = ∫ x, (1 + l * x)⁻¹ ∂ν) : μ = ν := by
  refine eq_of_forall_integral_pow_eq_Icc hμ hν ?_
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hlim : ∀ (σ : Measure ℝ) [IsProbabilityMeasure σ],
        (∀ᵐ x ∂σ, x ∈ Icc (0 : ℝ) 1) →
        Tendsto (fun l : ℝ ↦ ((-l) ^ k)⁻¹ *
            ((∫ x, (1 + l * x)⁻¹ ∂σ) -
              ∑ j ∈ Finset.range k, (-l) ^ j * ∫ x, x ^ j ∂σ))
          (𝓝[>] 0) (𝓝 (∫ x, x ^ k ∂σ)) := by
      intro σ _ hσ
      have hint_pow : ∀ j : ℕ, Integrable (fun x : ℝ ↦ x ^ j) σ := fun j ↦
        Integrable.of_bound (continuous_pow j).aestronglyMeasurable 1 (hσ.mono fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hx.1]; exact pow_le_one₀ hx.1 hx.2)
      have hint_st : ∀ l : ℝ, 0 < l → Integrable (fun x : ℝ ↦ (1 + l * x)⁻¹) σ := fun l hl ↦
        Integrable.of_bound
          (measurable_const.add (measurable_const.mul measurable_id)).inv.aestronglyMeasurable 1
          (hσ.mono fun x hx ↦ by
            have h1 : 1 ≤ 1 + l * x := by nlinarith [hx.1]
            rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
            exact inv_le_one_of_one_le₀ h1)
      have hrewrite : ∀ᶠ l : ℝ in 𝓝[>] 0,
          ((-l) ^ k)⁻¹ * ((∫ x, (1 + l * x)⁻¹ ∂σ) -
            ∑ j ∈ Finset.range k, (-l) ^ j * ∫ x, x ^ j ∂σ) =
          ∫ x, x ^ k / (1 + l * x) ∂σ := by
        filter_upwards [self_mem_nhdsWithin] with l (hl : 0 < l)
        have hint_neg : ∀ j : ℕ, Integrable (fun x ↦ (-l * x) ^ j) σ := fun j ↦ by
          simp_rw [mul_pow]
          exact (hint_pow j).const_mul ((-l) ^ j)
        have hsum_int : ∑ j ∈ Finset.range k, (-l) ^ j * ∫ x, x ^ j ∂σ =
            ∫ x, (∑ j ∈ Finset.range k, (-l * x) ^ j) ∂σ := by
          rw [integral_finsetSum _ fun j _ ↦ hint_neg j]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← integral_const_mul]
          congr 1; ext x; rw [mul_pow]
        rw [hsum_int, ← integral_sub (hint_st l hl)
          (integrable_finsetSum _ fun j _ ↦ hint_neg j),
          ← integral_const_mul]
        refine integral_congr_ae (hσ.mono fun x hx ↦ ?_)
        have h1 : 1 + l * x ≠ 0 := by nlinarith [hx.1]
        have hgeom : (1 + l * x) * ∑ j ∈ Finset.range k, (-l * x) ^ j = 1 - (-l * x) ^ k := by
          have := geom_sum_mul (-l * x) k
          linarith
        have hpow_ne : (-l) ^ k ≠ 0 := pow_ne_zero k (neg_ne_zero.mpr hl.ne')
        have halg : (1 + l * x)⁻¹ - ∑ j ∈ Finset.range k, (-l * x) ^ j =
            (-l * x) ^ k / (1 + l * x) := by
          rw [eq_div_iff h1, sub_mul, inv_mul_cancel₀ h1, mul_comm _ (1 + l * x), hgeom]
          ring
        dsimp only
        rw [halg, mul_pow]
        field_simp [h1, hpow_ne]
      refine Tendsto.congr' (hrewrite.mono fun _ h ↦ h.symm) ?_
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
        (integrable_const (1 : ℝ)) ?_
      · filter_upwards [self_mem_nhdsWithin] with l _
        exact ((continuous_pow k).measurable.div
          (measurable_const.add (measurable_const.mul measurable_id))).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with l (hl : 0 < l)
        filter_upwards [hσ] with x hx
        have h1 : 1 ≤ 1 + l * x := by nlinarith [hx.1]
        have hnn : 0 ≤ x ^ k / (1 + l * x) := div_nonneg (pow_nonneg hx.1 k) (by linarith)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        calc x ^ k / (1 + l * x) ≤ x ^ k / 1 := div_le_div_of_nonneg_left (pow_nonneg hx.1 k)
              zero_lt_one h1
          _ = x ^ k := div_one _
          _ ≤ 1 := pow_le_one₀ hx.1 hx.2
      · filter_upwards [hσ] with x _
        have hden : Tendsto (fun l : ℝ ↦ 1 + l * x) (𝓝[>] 0) (𝓝 1) := by
          have h0 : Tendsto (fun l : ℝ ↦ l * x) (𝓝[>] 0) (𝓝 0) := by
            simpa using ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).mul_const x
          simpa using tendsto_const_nhds.add h0
        have hdiv := (tendsto_const_nhds (x := x ^ k)).div hden one_ne_zero
        rwa [div_one] at hdiv
    have h1 := hlim μ hμ
    have h2 := hlim ν hν
    have heq : ∀ᶠ l : ℝ in 𝓝[>] 0,
        ((-l) ^ k)⁻¹ * ((∫ x, (1 + l * x)⁻¹ ∂μ) -
          ∑ j ∈ Finset.range k, (-l) ^ j * ∫ x, x ^ j ∂μ) =
        ((-l) ^ k)⁻¹ * ((∫ x, (1 + l * x)⁻¹ ∂ν) -
          ∑ j ∈ Finset.range k, (-l) ^ j * ∫ x, x ^ j ∂ν) := by
      filter_upwards [self_mem_nhdsWithin] with l (hl : 0 < l)
      rw [hst l hl.le]
      congr 2
      exact Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_range.mp hj)]
    exact tendsto_nhds_unique h1 (h2.congr' (heq.mono fun _ h ↦ h.symm))

/-- **Laplace transform determinacy on $[0, \infty)$**: if two Borel probability measures $\mu, \nu$
supported on $[0, \infty)$ have identical Laplace transforms
$\int e^{-\lambda x}\,d\mu(x) = \int e^{-\lambda x}\,d\nu(x)$ for all $\lambda \ge 0$, then
$\mu = \nu$. -/
theorem eq_of_forall_laplace_eq_Ici {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (hlap : ∀ lam : ℝ, 0 ≤ lam →
      ∫ x, Real.exp (-lam * x) ∂μ = ∫ x, Real.exp (-lam * x) ∂ν) : μ = ν := by
  let u : ℝ → ℝ := fun x ↦ Real.exp (-x)
  have hu_meas : Measurable u := Real.continuous_exp.measurable.comp measurable_neg
  have hprob_u : ∀ (σ : Measure ℝ) [IsProbabilityMeasure σ], IsProbabilityMeasure (σ.map u) :=
    fun σ _ ↦ ⟨by
      rw [Measure.map_apply hu_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hsupp_u : ∀ (σ : Measure ℝ), (∀ᵐ x ∂σ, 0 ≤ x) →
      ∀ᵐ y ∂(σ.map u), y ∈ Icc (0 : ℝ) 1 := fun σ hσ ↦
    (ae_map_iff hu_meas.aemeasurable measurableSet_Icc).mpr
      (hσ.mono fun x hx ↦ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)⟩)
  have hmap_eq : μ.map u = ν.map u := by
    refine @eq_of_forall_integral_pow_eq_Icc (μ.map u) (ν.map u) (hprob_u μ) (hprob_u ν)
      (hsupp_u μ hμ) (hsupp_u ν hν) fun k ↦ ?_
    rw [integral_map hu_meas.aemeasurable (continuous_pow k).aestronglyMeasurable,
      integral_map hu_meas.aemeasurable (continuous_pow k).aestronglyMeasurable]
    have hpow : ∀ x : ℝ, (u x) ^ k = Real.exp (-(k : ℝ) * x) := fun x ↦ by
      dsimp only [u]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    simp_rw [hpow]
    exact hlap (k : ℝ) (Nat.cast_nonneg k)
  refine Measure.ext fun s hs ↦ ?_
  have hmeas_img : MeasurableSet (u '' (s ∩ Ici (0 : ℝ))) := by
    have hinv : u '' (s ∩ Ici (0 : ℝ)) =
        Ioc (0 : ℝ) 1 ∩ (fun y : ℝ ↦ -Real.log y) ⁻¹' (s ∩ Ici (0 : ℝ)) := by
      ext y
      constructor
      · rintro ⟨x, ⟨hxs, hx0⟩, rfl⟩
        refine ⟨⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx0)⟩, ?_⟩
        simpa [u, Real.log_exp] using And.intro hxs hx0
      · rintro ⟨⟨hy0, _⟩, hy⟩
        refine ⟨-Real.log y, hy, ?_⟩
        simp [u, Real.exp_log hy0]
    rw [hinv]
    exact measurableSet_Ioc.inter
      ((Real.measurable_log.neg) (hs.inter measurableSet_Ici))
  have hpre : ∀ (σ : Measure ℝ), (∀ᵐ x ∂σ, 0 ≤ x) →
      σ s = (σ.map u) (u '' (s ∩ Ici (0 : ℝ))) := fun σ hσ ↦ by
    rw [Measure.map_apply hu_meas hmeas_img]
    have hpre_eq : u ⁻¹' (u '' (s ∩ Ici (0 : ℝ))) = s ∩ Ici (0 : ℝ) := by
      ext x
      constructor
      · rintro ⟨x', hx', hEq⟩
        have : x' = x := neg_inj.mp (Real.exp_injective hEq)
        rwa [← this]
      · exact fun hx ↦ ⟨x, hx, rfl⟩
    rw [hpre_eq]
    have hdiff : σ (s \ (s ∩ Ici (0 : ℝ))) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hσ)
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Ici, not_and] at hx
      exact hx.2 hx.1
    have hunion : s = (s ∩ Ici (0 : ℝ)) ∪ (s \ (s ∩ Ici (0 : ℝ))) := by
      ext x; by_cases h : 0 ≤ x <;> simp
    conv_lhs => rw [hunion]
    rw [measure_union disjoint_sdiff_self_right
      (hs.diff (hs.inter measurableSet_Ici)), hdiff, add_zero]
  rw [hpre μ hμ, hpre ν hν, hmap_eq]

end PaperLib.ProbabilityTheory
