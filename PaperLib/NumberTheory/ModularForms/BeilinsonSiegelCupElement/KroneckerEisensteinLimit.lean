/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.KroneckerEisensteinSeries
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Basic

import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Calculus.LogDerivUniformlyOn
import TauCeti.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Poisson.CauchyLattice
import TauCeti.Analysis.SpecialFunctions.Exp.LatticeSum
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Kronecker's Second Limit Formula at `s = 0`

This module proves Kronecker's second limit formula evaluating the `s = 0` weight-0 partial sums
`kroneckerEisenstein0Partial` as `-log ‖g_r(τ)‖` (and `smoothedKroneckerEisenstein0Partial` as
`-log ‖{}_c g_r(τ)‖`), evaluates the weight-2 `s = 0` limit `kroneckerEisenstein2Partial` at
`r = (0, r₁)` as `-2π i (g_r'(τ) / g_r(τ))` via the `q`-expansion of `g_r' / g_r`, and
establishes the holomorphic-Cauchy relation linking `∂_τ (-log ‖{}_c g_r(τ)‖)` to
`-(1 / 2) * ({}_c g_r'(τ) / {}_c g_r(τ))`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.NumberTheory.ModularForms.tendsto_kroneckerEisenstein0Partial_siegel`,
  `PaperLib.NumberTheory.ModularForms.tendsto_smoothedKroneckerEisenstein0Partial`: Kronecker's
  second limit formula evaluating the `s = 0` weight-0 limit as `-log ‖g_r(τ)‖` and
  `-log ‖{}_c g_r(τ)‖`.
* `PaperLib.NumberTheory.ModularForms.logDeriv_siegelFunction_zero_eq`,
  `PaperLib.NumberTheory.ModularForms.tendsto_kroneckerEisenstein2Partial_logDeriv`,
  `PaperLib.NumberTheory.ModularForms.tendsto_smoothedKroneckerEisenstein2Partial_logDeriv`:
  `q`-expansion of `g' / g` at `(0, r₁)` and weight-2 limit evaluation at `s = 0`.
* `PaperLib.NumberTheory.ModularForms.hasDerivAt_neg_log_norm_re_smoothedSiegelFunction`,
  `PaperLib.NumberTheory.ModularForms.hasDerivAt_neg_log_norm_im_smoothedSiegelFunction`,
  `PaperLib.NumberTheory.ModularForms.wirtinger_neg_log_norm_smoothedSiegelFunction`,
  `PaperLib.NumberTheory.ModularForms.tendsto_smoothedKroneckerEisenstein2Partial_wirtinger`:
  holomorphic-Cauchy relation between `-log ‖{}_c g_r(τ)‖` and `{}_c g_r'(τ) / {}_c g_r(τ)`.

## References

* [A. Weil, *Elliptic Functions according to Eisenstein and Kronecker*][weil1976] (1976),
  Ergeb. Math. Grenzgeb. 88, Springer-Verlag.
* [K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*][kato2004]
  (2004), Astérisque 295, Ch. I, Sec. 1.
* [D. S. Kubert and S. Lang, *Modular Units*][kubert-lang1981] (1981), Grundlehren math. Wiss.
  244, Springer-Verlag.
-/

public section

noncomputable section

open Complex Filter
open UpperHalfPlane hiding I
open scoped NNReal Real Topology

namespace PaperLib.NumberTheory.ModularForms

/-! ### Kronecker's Second Limit Formula at `s = 0` -/

private lemma sum_Icc_neg_eq (f : ℤ → ℂ) (M : ℕ) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) M, f m =
      f 0 + ∑ m ∈ Finset.Icc 1 M, (f m + f (-m)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h1 : Finset.Icc (-((M + 1 : ℕ) : ℤ)) (M + 1 : ℕ) =
        insert (-((M + 1 : ℕ) : ℤ)) (insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) M)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by rw [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by rw [Finset.mem_Icc]; omega), ih,
      h2, Finset.sum_insert (by rw [Finset.mem_Icc]; omega)]
    ring

private def intSplitEquiv : ℤ ≃ Unit ⊕ (ℕ ⊕ ℕ) where
  toFun
    | 0 => Sum.inl ()
    | Int.ofNat (n + 1) => Sum.inr (Sum.inl n)
    | Int.negSucc n => Sum.inr (Sum.inr n)
  invFun
    | Sum.inl () => 0
    | Sum.inr (Sum.inl n) => ((n + 1 : ℕ) : ℤ)
    | Sum.inr (Sum.inr n) => -((n + 1 : ℕ) : ℤ)
  left_inv k := by cases k with | ofNat n => cases n <;> rfl | negSucc n => rfl
  right_inv x := by rcases x with ⟨⟩ | (n | n) <;> rfl

private lemma tsum_int_split {f : ℤ → ℂ} (hf : Summable f) :
    ∑' k : ℤ, f k =
      f 0 + (∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) + ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ)) := by
  let g : Unit ⊕ (ℕ ⊕ ℕ) → ℂ := fun x ↦ f (intSplitEquiv.symm x)
  have hg : Summable g := (Equiv.summable_iff intSplitEquiv.symm).mpr hf
  have hgr : Summable (g ∘ Sum.inr) := hg.comp_injective Sum.inr_injective
  rw [← intSplitEquiv.symm.tsum_eq,
    Summable.tsum_sum (hg.comp_injective Sum.inl_injective) hgr,
    show (∑' i : ℕ ⊕ ℕ, g (Sum.inr i)) = ∑' i : ℕ ⊕ ℕ, (g ∘ Sum.inr) i from rfl,
    Summable.tsum_sum (hgr.comp_injective Sum.inl_injective)
      (hgr.comp_injective Sum.inr_injective),
    tsum_fintype, Fintype.sum_unique]
  simp only [g, Function.comp_def, intSplitEquiv, Equiv.coe_fn_symm_mk]
  ring

private lemma kroneckerEisenstein0_m_zero (r : Fin 2 → ℝ) (hr0 : r 0 ∈ Set.Icc (0 : ℝ) 1)
    (τ : ℍ) :
    ((τ.im : ℂ) / (2 * π)) * ∑' n : ℤ, (if (0 : ℤ) = 0 ∧ n = 0 then (0 : ℂ) else
      cexp (2 * π * I * (((0 : ℤ) : ℂ) * r 1 - (n : ℂ) * r 0)) /
        ((‖((0 : ℤ) : ℂ) * (τ : ℂ) + (n : ℂ)‖ : ℝ) : ℂ) ^ 2) =
      ((π * τ.im * bernoulliFun 2 (r 0) : ℝ) : ℂ) := by
  have hterm (n : ℤ) : (if (0 : ℤ) = 0 ∧ n = 0 then (0 : ℂ) else
      cexp (2 * π * I * (((0 : ℤ) : ℂ) * r 1 - (n : ℂ) * r 0)) /
        ((‖((0 : ℤ) : ℂ) * (τ : ℂ) + (n : ℂ)‖ : ℝ) : ℂ) ^ 2) =
      (1 / (n : ℂ) ^ 2) * (fourier (-n) (r 0 : UnitAddCircle)) := by
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, and_false, ↓reduceIte, Int.cast_zero, zero_mul, zero_add, zero_sub,
        fourier_coe_apply, Complex.ofReal_one, div_one, Complex.norm_intCast]
      have hsq : ((|(n : ℝ)| : ℝ) : ℂ) ^ 2 = (n : ℂ) ^ 2 := by
        rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow, Complex.ofReal_intCast]
      rw [hsq, one_div, div_eq_inv_mul]
      congr 2; push_cast; ring
  rw [tsum_congr hterm, ← (Equiv.neg ℤ).tsum_eq]
  simp only [Equiv.neg_apply]
  have hsymm : (∑' x : ℤ, 1 / ((-x : ℤ) : ℂ) ^ 2 * fourier (-(-x)) (r 0 : UnitAddCircle)) =
      ∑' x : ℤ, 1 / (x : ℂ) ^ 2 * fourier x (r 0 : UnitAddCircle) :=
    tsum_congr fun x ↦ by simp [neg_neg, Int.cast_neg]
  rw [hsymm, (hasSum_one_div_pow_mul_fourier_mul_bernoulliFun (k := 2) (by norm_num) hr0).tsum_eq]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  rw [show ((2 : ℕ).factorial : ℂ) = 2 by norm_num, pow_two]
  calc (τ.im : ℂ) / (2 * π) *
        (-(2 * π * I * (2 * π * I)) / 2 * (bernoulliFun 2 (r 0) : ℂ))
      = (τ.im : ℂ) / (2 * π) *
          (-(4 * π ^ 2 * Complex.I ^ 2) / 2 * (bernoulliFun 2 (r 0) : ℂ)) := by ring
    _ = (τ.im : ℂ) / (2 * π) * (2 * π ^ 2 * (bernoulliFun 2 (r 0) : ℂ)) := by
          rw [Complex.I_sq]; ring
    _ = π * τ.im * (bernoulliFun 2 (r 0) : ℂ) := by field_simp [hpi]

private lemma tsum_exp_neg_div_sq_add_sq (u : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) (α : ℝ) :
    ∑' n : ℤ, cexp (-(2 * π * I * (n : ℂ) * α)) /
        ((((u + n) ^ 2 + (γ : ℝ) ^ 2 : ℝ) : ℂ)) =
      ((π / (γ : ℝ) : ℝ) : ℂ) * ∑' k : ℤ,
        ((Real.exp (-(2 * π * (γ : ℝ) * |k + α|)) : ℝ) : ℂ) *
          cexp (2 * π * I * (((k + α) * u : ℝ) : ℂ)) := by
  have hγpos : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hγ)
  let f : ℝ → ℂ := fun t ↦ Real.fourierChar (t * u) •
    ((Real.exp (-(2 * π * (γ : ℝ) * |t|)) : ℝ) : ℂ)
  have hf_eq (t : ℝ) : f t =
      ((Real.exp (-(2 * π * (γ : ℝ) * |t|)) : ℝ) : ℂ) * cexp (2 * π * I * (t * u : ℝ)) := by
    simp only [f, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm]
    congr 2; push_cast; ring
  have hc : Continuous f := by
    rw [show f = fun t ↦ ((Real.exp (-(2 * π * (γ : ℝ) * |t|)) : ℝ) : ℂ) *
        cexp (2 * π * I * (t * u : ℝ)) from funext hf_eq]
    fun_prop
  have hfDecay : f =O[cocompact ℝ] fun x : ℝ ↦ |x| ^ (-2 : ℝ) := by
    refine Asymptotics.IsBigO.of_norm_left ?_
    have hnorm (t : ℝ) : ‖f t‖ = Real.exp (-(2 * π * (γ : ℝ) * |t|)) := by
      rw [hf_eq, norm_mul, show 2 * π * I * ((t * u : ℝ) : ℂ) = (((2 * π * (t * u) : ℝ) : ℂ) * I)
        by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa only [hnorm] using (TauCeti.exp_neg_mul_abs_isLittleO_abs_rpow_cocompact
      (by positivity : 0 < 2 * π * (γ : ℝ)) (-2)).isBigO
  have hFourier (ξ : ℝ) : FourierTransform.fourier f ξ =
      (ProbabilityTheory.cauchyPDFReal 0 γ (ξ - u) : ℂ) := by
    simpa only [f, RCLike.inner_apply, conj_trivial, mul_comm u] using
      (TauCeti.fourier_fourierChar_smul
        (fun x : ℝ ↦ (Real.exp (-(2 * π * (γ : ℝ) * |x|)) : ℂ)) u ξ).trans
        (TauCeti.Probability.fourier_exp_neg_mul_abs_eq_cauchyPDFReal_zero_loc hγ (ξ - u))
  have hFf_sum : Summable fun n : ℤ ↦ FourierTransform.fourier f (n : ℝ) := by
    simp_rw [hFourier]
    have hs_real : Summable fun n : ℤ ↦ ProbabilityTheory.cauchyPDFReal 0 γ ((n : ℝ) - u) := by
      refine summable_of_isBigO (g := fun n : ℤ ↦ (|(n : ℝ)| ^ (-2 : ℝ)))
        (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2)) ?_
      refine Asymptotics.IsBigO.of_bound (4 * (Real.pi⁻¹ * (γ : ℝ))) ?_
      have hev : ∀ᶠ n : ℤ in cofinite, max (2 * |u|) 1 ≤ |(n : ℝ)| := by
        simpa [Real.norm_eq_abs] using
          (tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding
            Int.isClosedEmbedding_coe_real).eventually_ge_atTop (max (2 * |u|) 1)
      filter_upwards [hev] with n hn
      have h1 : 1 ≤ |(n : ℝ)| := (le_max_right _ _).trans hn
      have h2 : 2 * |u| ≤ |(n : ℝ)| := (le_max_left _ _).trans hn
      have hsub : |(n : ℝ)| / 2 ≤ |(n : ℝ) - u| := by linarith [abs_sub_abs_le_abs_sub (n : ℝ) u]
      have hsq : |(n : ℝ)| ^ 2 / 4 ≤ ((n : ℝ) - u) ^ 2 + (γ : ℝ) ^ 2 := by
        have hsq1 : (|(n : ℝ)| / 2) ^ 2 ≤ |(n : ℝ) - u| ^ 2 := sq_le_sq' (by linarith) hsub
        rw [sq_abs] at hsq1; nlinarith [sq_nonneg (γ : ℝ)]
      have hinv : (((n : ℝ) - u) ^ 2 + (γ : ℝ) ^ 2)⁻¹ ≤ 4 * |(n : ℝ)| ^ (-2 : ℝ) := by
        have hle := inv_anti₀ (by positivity : 0 < |(n : ℝ)| ^ 2 / 4) hsq
        rw [Real.rpow_neg (by positivity), Real.rpow_two]
        linarith [show (|(n : ℝ)| ^ 2 / 4)⁻¹ = 4 * (|(n : ℝ)| ^ 2)⁻¹ by ring]
      rw [Real.norm_eq_abs, ProbabilityTheory.cauchyPDFReal_def, sub_zero,
        Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        abs_of_nonneg (by positivity : 0 ≤ π⁻¹ * (γ : ℝ) * (((n : ℝ) - u) ^ 2 + (γ : ℝ) ^ 2)⁻¹)]
      calc π⁻¹ * (γ : ℝ) * (((n : ℝ) - u) ^ 2 + (γ : ℝ) ^ 2)⁻¹
          ≤ π⁻¹ * (γ : ℝ) * (4 * |(n : ℝ)| ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = 4 * (Real.pi⁻¹ * (γ : ℝ)) * |(n : ℝ)| ^ (-2 : ℝ) := by ring
    exact (hs_real.hasSum.map Complex.ofRealHom Complex.continuous_ofReal).summable
  have hPoisson := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    hc (by norm_num : (1 : ℝ) < 2) hfDecay hFf_sum α
  simp_rw [hFourier] at hPoisson
  have hLHS : (∑' k : ℤ, f (α + k)) = ∑' k : ℤ,
      ((Real.exp (-(2 * π * (γ : ℝ) * |k + α|)) : ℝ) : ℂ) *
        cexp (2 * π * I * (((k + α) * u : ℝ) : ℂ)) :=
    tsum_congr fun k ↦ by rw [hf_eq, add_comm α (k : ℝ)]
  have hRHS : (∑' n : ℤ, (ProbabilityTheory.cauchyPDFReal 0 γ ((n : ℝ) - u) : ℂ) *
        fourier n (α : UnitAddCircle)) =
      (((γ : ℝ) / π : ℝ) : ℂ) * ∑' n : ℤ, cexp (-(2 * π * I * (n : ℂ) * α)) /
        (((u + (n : ℝ)) ^ 2 + (γ : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [← (Equiv.neg ℤ).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.neg_apply, Int.cast_neg, ProbabilityTheory.cauchyPDFReal_def, sub_zero,
      fourier_coe_apply, Complex.ofReal_one, div_one]
    rw [show (-((n : ℝ)) - u) ^ 2 = (u + n) ^ 2 by ring,
      show cexp (2 * π * I * (-n : ℂ) * α) = cexp (-(2 * π * I * (n : ℂ) * α)) by congr 1; ring]
    push_cast; ring
  rw [hLHS, hRHS] at hPoisson
  have hmul := congrArg (((π / (γ : ℝ) : ℝ) : ℂ) * ·) hPoisson
  rw [← mul_assoc, ← Complex.ofReal_mul, show (π / (γ : ℝ)) * ((γ : ℝ) / π) = 1 by
    field_simp [Real.pi_ne_zero, hγpos.ne'], Complex.ofReal_one, one_mul] at hmul
  exact hmul.symm

private lemma kroneckerEisenstein0_m_ne_zero (r : Fin 2 → ℝ) (τ : ℍ) {m : ℤ} (hm : m ≠ 0) :
    ((τ.im : ℂ) / (2 * π)) * ∑' n : ℤ,
        (if m = 0 ∧ n = 0 then (0 : ℂ) else
          cexp (2 * π * I * ((m : ℂ) * r 1 - (n : ℂ) * r 0)) /
            ((‖(m : ℂ) * (τ : ℂ) + (n : ℂ)‖ : ℝ) : ℂ) ^ 2) =
      (1 / (2 * ((|(m : ℝ)| : ℝ) : ℂ))) * ∑' k : ℤ,
        ((Real.exp (-(2 * π * (|(m : ℝ)| * τ.im) * |k + r 0|)) : ℝ) : ℂ) *
          cexp (2 * π * I * (((m : ℝ) * ((k + r 0) * τ.re + r 1) : ℝ) : ℂ)) := by
  have hmabs_pos : 0 < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
  let γ : ℝ≥0 := ⟨|(m : ℝ)| * τ.im, by positivity⟩
  have hγ_coe : (γ : ℝ) = |(m : ℝ)| * τ.im := rfl
  have hγ_ne : γ ≠ 0 := fun h ↦
    (mul_pos hmabs_pos τ.im_pos).ne' (congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h)
  have hsplit (n : ℤ) : (if m = 0 ∧ n = 0 then (0 : ℂ) else
      cexp (2 * π * I * ((m : ℂ) * r 1 - (n : ℂ) * r 0)) /
        ((‖(m : ℂ) * (τ : ℂ) + (n : ℂ)‖ : ℝ) : ℂ) ^ 2) =
      cexp (2 * π * I * (m : ℂ) * r 1) *
        (cexp (-(2 * π * I * (n : ℂ) * r 0)) /
          ((((m : ℝ) * τ.re + (n : ℝ)) ^ 2 + (γ : ℝ) ^ 2 : ℝ) : ℂ)) := by
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hm]
    have hnormSq : ((‖(m : ℂ) * (τ : ℂ) + (n : ℂ)‖ : ℝ) : ℂ) ^ 2 =
        ((((m : ℝ) * τ.re + (n : ℝ)) ^ 2 + (γ : ℝ) ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hγ_coe]
      simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
        UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul, sub_zero, Complex.add_im,
        Complex.mul_im, add_zero, ← pow_two]
      rw [show ((m : ℝ) * τ.im) ^ 2 = (|(m : ℝ)| * τ.im) ^ 2 by rw [mul_pow, mul_pow, sq_abs]]
    have hexp : cexp (2 * π * I * ((m : ℂ) * r 1 - (n : ℂ) * r 0)) =
        cexp (2 * π * I * (m : ℂ) * r 1) * cexp (-(2 * π * I * (n : ℂ) * r 0)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hnormSq, hexp, mul_div_assoc]
  simp_rw [hsplit, tsum_mul_left]
  have hpref : (τ.im : ℂ) / (2 * π) * (cexp (2 * π * I * (m : ℂ) * r 1) *
      ((π / (γ : ℝ) : ℝ) : ℂ)) =
      (1 / (2 * ((|(m : ℝ)| : ℝ) : ℂ))) * cexp (2 * π * I * (m : ℂ) * r 1) := by
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hm' : ((|(m : ℝ)| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmabs_pos.ne'
    have hy' : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_pos.ne'
    rw [hγ_coe]; push_cast; field_simp [hpi, hm', hy']
  rw [tsum_exp_neg_div_sq_add_sq ((m : ℝ) * τ.re) hγ_ne (r 0),
    ← mul_assoc (cexp (2 * π * I * (m : ℂ) * r 1)), ← mul_assoc ((τ.im : ℂ) / (2 * π)),
    hpref, mul_assoc, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [← mul_assoc, mul_comm (cexp (2 * π * I * (m : ℂ) * r 1)), mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

private lemma summable_poisson_rhs (u : ℝ) {a : ℝ} (ha : 0 < a) (α : ℝ) :
    Summable fun k : ℤ ↦ ((Real.exp (-(a * |k + α|)) : ℝ) : ℂ) *
      cexp (2 * π * I * (((k + α) * u : ℝ) : ℂ)) := by
  refine Summable.of_norm_bounded (TauCeti.summable_exp_neg_mul_abs_int ha |>.mul_left
      (Real.exp (a * |α|))) fun k ↦ ?_
  have hnorm : ‖((Real.exp (-(a * |k + α|)) : ℝ) : ℂ) *
      cexp (2 * π * I * (((k + α) * u : ℝ) : ℂ))‖ = Real.exp (-(a * |k + α|)) := by
    rw [norm_mul, show 2 * π * I * (((k + α) * u : ℝ) : ℂ) =
      (((2 * π * ((k + α) * u) : ℝ) : ℂ) * I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [hnorm, ← Real.exp_add]
  have htri : |(k : ℝ)| - |α| ≤ |(k : ℝ) + α| := by
    simpa [sub_neg_eq_add] using abs_sub_abs_le_abs_sub (k : ℝ) (-α)
  exact Real.exp_le_exp.mpr (by nlinarith [ha])

private lemma pair_exp_add_conj_div (z : ℂ) (l : ℕ) (hl : 1 ≤ l) :
    (1 / (2 * (l : ℂ))) * (z ^ l + starRingEnd ℂ (z ^ l)) =
      (((z ^ l / (l : ℂ)).re : ℝ) : ℂ) := by
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.add_conj]
  have hdiv : (z ^ l / (l : ℂ)).re = (z ^ l).re / (l : ℝ) := by
    rw [div_eq_mul_inv, show ((l : ℂ)⁻¹) = (((l : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
  rw [hdiv]; push_cast; field_simp [hl0]

private lemma pair_exp_term_eq {l : ℕ} (hl : 1 ≤ l) {α : ℝ} (hα : 0 ≤ α) (β : ℝ) (τ : ℍ) :
    (1 / (2 * (l : ℂ))) *
        (((Real.exp (-(2 * π * ((l : ℝ) * τ.im) * |α|)) : ℝ) : ℂ) *
            cexp (2 * π * I * (((l : ℝ) * (α * τ.re + β) : ℝ) : ℂ)) +
          ((Real.exp (-(2 * π * ((l : ℝ) * τ.im) * |α|)) : ℝ) : ℂ) *
            cexp (2 * π * I * ((-(l : ℝ) * (α * τ.re + β) : ℝ) : ℂ))) =
      (((cexp (2 * π * I * (α * (τ : ℂ) + β)) ^ l / (l : ℂ)).re : ℝ) : ℂ) := by
  have hz : ((Real.exp (-(2 * π * ((l : ℝ) * τ.im) * |α|)) : ℝ) : ℂ) *
        cexp (2 * π * I * (((l : ℝ) * (α * τ.re + β) : ℝ) : ℂ)) =
      cexp (2 * π * I * (α * (τ : ℂ) + β)) ^ l := by
    rw [← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add, abs_of_nonneg hα]
    congr 1; rw [← UpperHalfPlane.re_add_im τ]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hzconj : ((Real.exp (-(2 * π * ((l : ℝ) * τ.im) * |α|)) : ℝ) : ℂ) *
        cexp (2 * π * I * ((-(l : ℝ) * (α * τ.re + β) : ℝ) : ℂ)) =
      starRingEnd ℂ (cexp (2 * π * I * (α * (τ : ℂ) + β)) ^ l) := by
    rw [← hz, map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
    congr 2
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  rw [hz, hzconj]
  exact pair_exp_add_conj_div _ l hl

private lemma kroneckerEisenstein0_pair_pos_neg {r : Fin 2 → ℝ} (hr0 : 0 ≤ r 0) (hr1 : r 0 < 1)
    (τ : ℍ) {l : ℕ} (hl : 1 ≤ l) :
    ((τ.im : ℂ) / (2 * π)) * (∑' n : ℤ, if (l : ℤ) = 0 ∧ n = 0 then (0 : ℂ) else
        cexp (2 * π * I * (((l : ℤ) : ℂ) * r 1 - (n : ℂ) * r 0)) /
          ((‖((l : ℤ) : ℂ) * (τ : ℂ) + (n : ℂ)‖ : ℝ) : ℂ) ^ 2) +
      ((τ.im : ℂ) / (2 * π)) * (∑' n : ℤ, if (-(l : ℤ)) = 0 ∧ n = 0 then (0 : ℂ) else
        cexp (2 * π * I * (((-(l : ℤ) : ℤ) : ℂ) * r 1 - (n : ℂ) * r 0)) /
          ((‖((-(l : ℤ) : ℤ) : ℂ) * (τ : ℂ) + (n : ℂ)‖ : ℝ) : ℂ) ^ 2) =
      (((cexp (2 * π * I * (r 0 * (τ : ℂ) + r 1)) ^ l / (l : ℂ)).re : ℝ) : ℂ) +
        (∑' n : ℕ, ((((cexp (2 * π * I * (τ : ℂ)) ^ (n + 1) *
          cexp (2 * π * I * (r 0 * (τ : ℂ) + r 1))) ^ l / (l : ℂ)).re : ℝ) : ℂ)) +
        ∑' n : ℕ, ((((cexp (2 * π * I * (τ : ℂ)) ^ (n + 1) *
          (cexp (2 * π * I * (r 0 * (τ : ℂ) + r 1)))⁻¹) ^ l / (l : ℂ)).re : ℝ) : ℂ) := by
  have hlne : (l : ℤ) ≠ 0 := by omega
  have hnlne : -(l : ℤ) ≠ 0 := by omega
  rw [kroneckerEisenstein0_m_ne_zero r τ hlne, kroneckerEisenstein0_m_ne_zero r τ hnlne]
  have habs : |((l : ℤ) : ℝ)| = l ∧ |((-(l : ℤ) : ℤ) : ℝ)| = l := by simp
  rw [habs.1, habs.2, ← mul_add]
  have ha : 0 < 2 * π * ((l : ℝ) * τ.im) := by
    have : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega); positivity
  have hs (c : ℝ) : Summable fun k : ℤ ↦
      ((Real.exp (-(2 * π * ((l : ℝ) * τ.im) * |k + r 0|)) : ℝ) : ℂ) *
        cexp (2 * π * I * ((c * (l : ℝ) * ((k + r 0) * τ.re + r 1) : ℝ) : ℂ)) :=
    ((summable_poisson_rhs (c * (l : ℝ) * τ.re) ha (r 0)).mul_right
      (cexp (2 * π * I * ((c * (l : ℝ) * r 1 : ℝ) : ℂ)))).congr fun k ↦ by
      rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hsum_pos : Summable fun k : ℤ ↦
      ((Real.exp (-(2 * π * ((l : ℝ) * τ.im) * |k + r 0|)) : ℝ) : ℂ) *
        cexp (2 * π * I * ((((l : ℤ) : ℝ) * ((k + r 0) * τ.re + r 1) : ℝ) : ℂ)) :=
    (hs 1).congr fun k ↦ by simp only [one_mul, Int.cast_natCast]
  have hsum_neg : Summable fun k : ℤ ↦
      ((Real.exp (-(2 * π * ((l : ℝ) * τ.im) * |k + r 0|)) : ℝ) : ℂ) *
        cexp (2 * π * I * ((((-(l : ℤ) : ℤ) : ℝ) * ((k + r 0) * τ.re + r 1) : ℝ) : ℂ)) :=
    (hs (-1)).congr fun k ↦ by simp only [neg_mul, one_mul, Int.cast_neg, Int.cast_natCast]
  rw [← hsum_pos.tsum_add hsum_neg,
    tsum_int_split (hsum_pos.add hsum_neg), mul_add, mul_add, ← tsum_mul_left, ← tsum_mul_left]
  simp only [Int.cast_zero, Int.cast_neg, Int.cast_natCast, zero_add]
  congr 1
  · congr 1
    · simpa [abs_of_nonneg hr0] using pair_exp_term_eq hl hr0 (r 1) τ
    · refine tsum_congr fun n ↦ ?_
      have hnn : (0 : ℝ) ≤ (n : ℝ) + 1 + r 0 := by positivity
      have heq := pair_exp_term_eq hl hnn (r 1) τ
      have harg : cexp (2 * π * I * (((n : ℝ) + 1 + r 0 : ℝ) * (τ : ℂ) + r 1)) =
          cexp (2 * π * I * (τ : ℂ)) ^ (n + 1) *
            cexp (2 * π * I * (r 0 * (τ : ℂ) + r 1)) := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
      simp only [Nat.cast_add, Nat.cast_one]
      rw [harg] at heq
      exact heq
  · refine tsum_congr fun n ↦ ?_
    have hnn : (0 : ℝ) ≤ (n : ℝ) + 1 - r 0 := by linarith
    have heq := pair_exp_term_eq hl hnn (-r 1) τ
    have hneg_l :
        ((Real.exp (-(2 * π * ((l : ℝ) * τ.im) * |-((n : ℝ) + 1) + r 0|)) : ℝ) : ℂ) *
            cexp (2 * π * I * (((l : ℝ) * ((-((n : ℝ) + 1) + r 0) * τ.re + r 1) : ℝ) : ℂ)) +
          ((Real.exp (-(2 * π * ((l : ℝ) * τ.im) * |-((n : ℝ) + 1) + r 0|)) : ℝ) : ℂ) *
            cexp (2 * π * I * ((-(l : ℝ) * ((-((n : ℝ) + 1) + r 0) * τ.re + r 1) : ℝ) : ℂ)) =
          ((Real.exp (-(2 * π * ((l : ℝ) * τ.im) * |((n : ℝ) + 1 - r 0)|)) : ℝ) : ℂ) *
            cexp (2 * π * I * (((l : ℝ) * (((n : ℝ) + 1 - r 0) * τ.re + (-r 1)) : ℝ) : ℂ)) +
          ((Real.exp (-(2 * π * ((l : ℝ) * τ.im) * |((n : ℝ) + 1 - r 0)|)) : ℝ) : ℂ) *
            cexp (2 * π * I * ((-(l : ℝ) * (((n : ℝ) + 1 - r 0) * τ.re + (-r 1)) : ℝ) : ℂ)) := by
      rw [abs_sub_comm, show -((n : ℝ) + 1) + r 0 = r 0 - ((n : ℝ) + 1) by ring, add_comm]
      congr 2 <;> (congr 2; push_cast; ring)
    have harg : cexp (2 * π * I * (((n : ℝ) + 1 - r 0 : ℝ) * (τ : ℂ) + ((-r 1 : ℝ) : ℂ))) =
        cexp (2 * π * I * (τ : ℂ)) ^ (n + 1) *
          (cexp (2 * π * I * (r 0 * (τ : ℂ) + r 1)))⁻¹ := by
      rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    simp only [Nat.cast_add, Nat.cast_one, Complex.ofReal_natCast]
    rw [hneg_l, heq, harg]

private lemma tendsto_sum_taylorSeries_neg_log_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun M : ℕ ↦ ∑ l ∈ Finset.Icc 1 M, z ^ l / (l : ℂ)) atTop
      (𝓝 (-Complex.log (1 - z))) := by
  refine ((Complex.hasSum_taylorSeries_neg_log hz).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)).congr fun M ↦ ?_
  have hset : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
    ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [Function.comp_apply, hset, Finset.sum_insert (by simp)]; simp

private lemma tel_inv_sub (M d : ℕ) :
    ∑ k ∈ Finset.Ico M (M + d), (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
      1 / (M : ℝ) - 1 / ((M + d : ℕ) : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hI : Finset.Ico M (M + (d + 1)) = insert (M + d) (Finset.Ico M (M + d)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp), ih]; push_cast; ring

private lemma partialSum_by_parts (w : ℂ) (M d : ℕ) :
    let S : ℕ → ℂ := fun n ↦ ∑ k ∈ Finset.range n, w ^ k
    ∑ k ∈ Finset.Ico M (M + d + 1), w ^ k / (k : ℂ) =
      S (M + d + 1) / ((M + d : ℕ) : ℂ) - S M / (M : ℂ) +
        ∑ k ∈ Finset.Ico M (M + d),
          S (k + 1) * (1 / (k : ℂ) - 1 / ((k + 1 : ℕ) : ℂ)) := by
  intro S
  induction d with
  | zero =>
    simp only [add_zero, Finset.Ico_self, Finset.sum_empty, Nat.Ico_succ_singleton,
      Finset.sum_singleton]
    rw [show w ^ M = S (M + 1) - S M by simp [S, Finset.sum_range_succ], sub_div]
  | succ d ih =>
    have h1 : Finset.Ico M (M + (d + 1) + 1) = insert (M + d + 1) (Finset.Ico M (M + d + 1)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have h2 : Finset.Ico M (M + (d + 1)) = insert (M + d) (Finset.Ico M (M + d)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), ih, h2, Finset.sum_insert (by simp),
      show w ^ (M + d + 1) = S (M + d + 2) - S (M + d + 1) by simp [S, Finset.sum_range_succ]]
    push_cast; ring

private lemma tendsto_sum_taylorSeries_neg_log_of_norm_eq_one {w : ℂ} (hnorm : ‖w‖ = 1)
    (hne : w ≠ 1) :
    Tendsto (fun M : ℕ ↦ ∑ l ∈ Finset.Icc 1 M, w ^ l / (l : ℂ)) atTop
      (𝓝 (-Complex.log (1 - w))) := by
  let S : ℕ → ℂ := fun n ↦ ∑ k ∈ Finset.range n, w ^ k
  let C : ℝ := 2 / ‖1 - w‖
  have hw1_ne : 1 - w ≠ 0 := sub_ne_zero.mpr hne.symm
  have hC_nonneg : 0 ≤ C := by positivity
  have hS_bound (n : ℕ) : ‖S n‖ ≤ C := by
    have hgeom : (1 - w) * S n = 1 - w ^ n := by simpa [S] using mul_neg_geom_sum w n
    have hSn : S n = (1 - w ^ n) / (1 - w) :=
      eq_div_of_mul_eq hw1_ne (by rw [mul_comm]; exact hgeom)
    rw [hSn, norm_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖1 - w ^ n‖ ≤ ‖(1 : ℂ)‖ + ‖w ^ n‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, norm_pow, hnorm, one_pow]; norm_num
  have hIco_bound {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
      ‖∑ k ∈ Finset.Ico M N, w ^ k / (k : ℂ)‖ ≤ 3 * C / M := by
    rcases eq_or_lt_of_le hMN with rfl | hlt
    · simp only [Finset.Ico_self, Finset.sum_empty, norm_zero]; positivity
    · obtain ⟨d, hd⟩ : ∃ d, N = M + d + 1 := ⟨N - M - 1, by omega⟩
      subst hd
      rw [partialSum_by_parts w M d]
      have hsum_norm : ‖∑ k ∈ Finset.Ico M (M + d),
          S (k + 1) * (1 / (k : ℂ) - 1 / ((k + 1 : ℕ) : ℂ))‖ ≤ C / M := by
        calc ‖∑ k ∈ Finset.Ico M (M + d),
              S (k + 1) * (1 / (k : ℂ) - 1 / ((k + 1 : ℕ) : ℂ))‖
            ≤ ∑ k ∈ Finset.Ico M (M + d),
                ‖S (k + 1) * (1 / (k : ℂ) - 1 / ((k + 1 : ℕ) : ℂ))‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.Ico M (M + d), C * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hkpos : 1 ≤ k := hM.trans (Finset.mem_Ico.mp hk).1
              have hdiff : 0 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := sub_nonneg.mpr
                (one_div_le_one_div_of_le (Nat.cast_pos.mpr hkpos) (by push_cast; linarith))
              rw [norm_mul, show (1 / (k : ℂ) - 1 / ((k + 1 : ℕ) : ℂ)) =
                ((1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; rfl,
                Complex.norm_real, Real.norm_of_nonneg hdiff]
              exact mul_le_mul_of_nonneg_right (hS_bound (k + 1)) hdiff
          _ = C * (1 / (M : ℝ) - 1 / ((M + d : ℕ) : ℝ)) := by
              rw [← Finset.mul_sum, tel_inv_sub]
          _ ≤ C / M := by
              have hle : 1 / (M : ℝ) - 1 / ((M + d : ℕ) : ℝ) ≤ 1 / (M : ℝ) := by
                linarith [show (0 : ℝ) ≤ 1 / ((M + d : ℕ) : ℝ) by positivity]
              simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hle hC_nonneg
      have hb1 : ‖S (M + d + 1) / ((M + d : ℕ) : ℂ)‖ ≤ C / M := by
        rw [norm_div, Complex.norm_natCast]
        exact (div_le_div_of_nonneg_right (hS_bound _) (by positivity)).trans
          (div_le_div_of_nonneg_left hC_nonneg (Nat.cast_pos.mpr hM)
            (by exact_mod_cast Nat.le_add_right M d))
      have hb2 : ‖S M / (M : ℂ)‖ ≤ C / M := by
        rw [norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right (hS_bound M) (by positivity)
      rw [show 3 * C / M = C / M + C / M + C / M by ring]
      exact (norm_add_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans (add_le_add hb1 hb2)) hsum_norm)
  have hCauchy : CauchySeq (fun n ↦ ∑ k ∈ Finset.range n, w ^ k / (k : ℂ)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (3 * C / ε)
    refine ⟨max M 1, fun m hm n hn ↦ ?_⟩
    have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hMpos : (0 : ℝ) < max M 1 := by positivity
    have hM_le : (M : ℝ) ≤ ((max M 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left M 1
    have hbound : 3 * C / ((max M 1 : ℕ) : ℝ) < ε := (div_lt_iff₀ hMpos).mpr
      (by rw [mul_comm ε]; exact (div_lt_iff₀ hε).mp (lt_of_lt_of_le hM hM_le))
    rcases le_total m n with hmn | hnm
    · rw [dist_comm, Complex.dist_eq, ← Finset.sum_Ico_eq_sub _ hmn]
      exact (hIco_bound hm1 hmn).trans_lt ((div_le_div_of_nonneg_left (by positivity) hMpos
        (by exact_mod_cast hm)).trans_lt hbound)
    · rw [Complex.dist_eq, ← Finset.sum_Ico_eq_sub _ hnm]
      exact (hIco_bound hn1 hnm).trans_lt ((div_le_div_of_nonneg_left (by positivity) hMpos
        (by exact_mod_cast hn)).trans_lt hbound)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hAbel_real := (Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hL).comp Filter.tendsto_map
  have hlog_eq : ∀ᶠ t : ℝ in 𝓝[<] 1,
      (∑' n : ℕ, (w ^ n / (n : ℂ)) * (t : ℂ) ^ n) = -Complex.log (1 - (t : ℂ) * w) := by
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    have htw : ‖(t : ℂ) * w‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, hnorm, mul_one]; exact ht.2
    rw [← (Complex.hasSum_taylorSeries_neg_log htw).tsum_eq]
    exact tsum_congr fun n ↦ by rw [mul_pow, mul_comm ((t : ℂ) ^ n) (w ^ n), div_mul_eq_mul_div]
  have hw_slit : 1 - w ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left
    have hre_lt : w.re < 1 := by
      by_contra! hle
      have hsq : w.re * w.re + w.im * w.im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm, one_pow]
      have him0 : w.im = 0 := by nlinarith [mul_self_nonneg w.im]
      exact hne (Complex.ext (by simp only [Complex.one_re]; nlinarith) him0)
    simpa [sub_re, Complex.one_re] using sub_pos.mpr hre_lt
  have hcont_log : Tendsto (fun t : ℝ ↦ -Complex.log (1 - (t : ℂ) * w)) (𝓝[<] 1)
      (𝓝 (-Complex.log (1 - w))) := by
    have hcoe : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[<] 1) (𝓝 (1 : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    exact ((Complex.hasDerivAt_log hw_slit).continuousAt.tendsto.comp
      (by simpa using tendsto_const_nhds.sub (hcoe.mul_const w))).neg
  rw [← tendsto_nhds_unique (hAbel_real.congr' hlog_eq) hcont_log]
  refine (hL.comp (tendsto_add_atTop_nat 1)).congr fun M ↦ ?_
  have hset : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
    ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [Function.comp_apply, hset, Finset.sum_insert (by simp)]; simp

private lemma real_log_norm_tprod {f : ℕ → ℂ} (hm : Multipliable f) (hf : ∀ n, f n ≠ 0)
    (hprod : ∏' n, f n ≠ 0) :
    HasSum (fun n ↦ Real.log ‖f n‖) (Real.log ‖∏' n, f n‖) := by
  let normHom : ℂ →* ℝ := { toFun := norm, map_one' := norm_one, map_mul' := norm_mul }
  have hnorm : HasProd (fun n ↦ ‖f n‖) ‖∏' n, f n‖ := hm.hasProd.map normHom continuous_norm
  have htend := (Real.continuousAt_log (norm_ne_zero_iff.mpr hprod)).tendsto.comp hnorm
  exact htend.congr fun s ↦ by
    rw [Function.comp_apply, Real.log_prod fun n _ ↦ norm_ne_zero_iff.mpr (hf n)]

private lemma tendsto_sum_re_taylor_tsum {a : ℕ → ℂ} {b : ℕ → ℝ} {ρ : ℝ}
    (hρ_nonneg : 0 ≤ ρ) (hρ1 : ρ < 1) (ha_le : ∀ n, ‖a n‖ ≤ ρ)
    (hb_sum : Summable b) (ha_b : ∀ n, ‖a n‖ ≤ b n) :
    Tendsto (fun M : ℕ ↦ ∑' n : ℕ, (((∑ l ∈ Finset.Icc 1 M, a n ^ l / (l : ℂ)).re : ℝ) : ℂ))
      atTop (𝓝 (∑' n : ℕ, ((-Real.log ‖1 - a n‖ : ℝ) : ℂ))) := by
  refine tendsto_tsum_of_dominated_convergence (hb_sum.div_const (1 - ρ))
    (fun n ↦ ?_) (.of_forall fun M n ↦ ?_)
  · have hlt : ‖a n‖ < 1 := (ha_le n).trans_lt hρ1
    have ht := ((Complex.continuous_ofReal.comp Complex.continuous_re).continuousAt.tendsto.comp
      (tendsto_sum_taylorSeries_neg_log_of_norm_lt_one hlt))
    simpa only [Function.comp_def, Complex.log_re, Complex.neg_re] using ht
  · have hsum : ‖∑ l ∈ Finset.Icc 1 M, a n ^ l / (l : ℂ)‖ ≤ b n / (1 - ρ) := by
      calc ‖∑ l ∈ Finset.Icc 1 M, a n ^ l / (l : ℂ)‖
          ≤ ∑ l ∈ Finset.Icc 1 M, ‖a n ^ l / (l : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ l ∈ Finset.Icc 1 M, b n * ρ ^ (l - 1) := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
            rw [norm_div, norm_pow, Complex.norm_natCast]
            calc ‖a n‖ ^ l / (l : ℝ)
                ≤ ‖a n‖ ^ l := div_le_self (pow_nonneg (norm_nonneg _) _) (by exact_mod_cast hl1)
              _ = ‖a n‖ * ‖a n‖ ^ (l - 1) := by rw [← pow_succ', Nat.sub_add_cancel hl1]
              _ ≤ b n * ρ ^ (l - 1) := mul_le_mul (ha_b n)
                  (pow_le_pow_left₀ (norm_nonneg _) (ha_le n) _) (pow_nonneg (norm_nonneg _) _)
                  ((norm_nonneg _).trans (ha_b n))
        _ = b n * ∑ l ∈ Finset.Icc 1 M, ρ ^ (l - 1) := (Finset.mul_sum _ _ _).symm
        _ = b n * ∑ k ∈ Finset.range M, ρ ^ k := by
            congr 1
            exact Finset.sum_bij (fun l _ ↦ l - 1)
              (fun l hl ↦ by simp only [Finset.mem_Icc] at hl; simp only [Finset.mem_range]; omega)
              (fun l₁ hl₁ l₂ hl₂ h ↦ by simp only [Finset.mem_Icc] at hl₁ hl₂; omega)
              (fun k hk ↦ ⟨k +
                1, by simp only [Finset.mem_range] at hk; simp [Finset.mem_Icc]; omega,
                by simp⟩)
              (fun _ _ ↦ rfl)
        _ ≤ b n * (1 - ρ)⁻¹ := mul_le_mul_of_nonneg_left
            ((hasSum_geometric_of_lt_one hρ_nonneg hρ1).tsum_eq ▸
              Summable.sum_le_tsum (Finset.range M) (fun _ _ ↦ pow_nonneg hρ_nonneg _)
                (hasSum_geometric_of_lt_one hρ_nonneg hρ1).summable)
            ((norm_nonneg _).trans (ha_b n))
        _ = b n / (1 - ρ) := (div_eq_mul_inv _ _).symm
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans hsum

private lemma tendsto_kroneckerEisenstein0Partial_siegel_unit {r : Fin 2 → ℝ}
    (hr : ∀ s : Fin 2 → ℤ, r ≠ fun i ↦ (s i : ℝ)) (hr0 : 0 ≤ r 0) (hr1 : r 0 < 1) (τ : ℍ) :
    Tendsto (kroneckerEisenstein0Partial r τ) atTop
      (𝓝 ((-Real.log ‖TauCeti.ModularForm.siegelFunction r τ‖ : ℝ) : ℂ)) := by
  let q := cexp (2 * π * I * (τ : ℂ))
  let w := cexp (2 * π * I * (r 0 * (τ : ℂ) + r 1))
  have hq_norm : ‖q‖ = Real.exp (-(2 * π * τ.im)) := by
    simpa [q] using TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul (τ : ℂ)
  have hq_lt : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hw_norm : ‖w‖ = Real.exp (-(2 * π * r 0 * τ.im)) := by
    have hre : (2 * π * I * (r 0 * (τ : ℂ) + r 1)).re = -(2 * π * r 0 * τ.im) := by simp; ring
    rw [Complex.norm_exp, hre]
  have hw_le : ‖w‖ ≤ 1 := by
    rw [hw_norm, Real.exp_le_one_iff]
    have hnn : 0 ≤ 2 * π * r 0 * τ.im := by positivity
    linarith
  have hw_inv_norm : ‖w⁻¹‖ = Real.exp (2 * π * r 0 * τ.im) := by
    rw [norm_inv, hw_norm, Real.exp_neg, inv_inv]
  have hgeom_sum (z : ℂ) (hz_le : ∀ n : ℕ, ‖q ^ (n + 1) * z‖ ≤ ‖q‖ ^ (n + 1) * ‖z‖)
      (l : ℕ) (hl : 1 ≤ l) :
      Summable fun n : ℕ ↦ ((((q ^ (n + 1) * z) ^ l / (l : ℂ)).re : ℝ) : ℂ) := by
    have hql : ‖q‖ ^ l < 1 := pow_lt_one₀ (norm_nonneg _) hq_lt (by omega)
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (pow_nonneg (norm_nonneg _) l) hql).mul_left
        (‖q‖ ^ l * ‖z‖ ^ l)) fun n ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_div, Complex.norm_natCast, norm_pow]
    calc ‖q ^ (n + 1) * z‖ ^ l / (l : ℝ)
        ≤ ‖q ^ (n + 1) * z‖ ^ l := div_le_self (pow_nonneg (norm_nonneg _) _) (by exact_mod_cast hl)
      _ ≤ (‖q‖ ^ (n + 1) * ‖z‖) ^ l := pow_le_pow_left₀ (norm_nonneg _) (hz_le n) l
      _ = (‖q‖ ^ l * ‖z‖ ^ l) * (‖q‖ ^ l) ^ n := by ring
  have hsum_pos (l : ℕ) (hl : 1 ≤ l) :
      Summable fun n : ℕ ↦ ((((q ^ (n + 1) * w) ^ l / (l : ℂ)).re : ℝ) : ℂ) :=
    hgeom_sum w (fun n ↦ by rw [norm_mul, norm_pow]) l hl
  have hsum_neg (l : ℕ) (hl : 1 ≤ l) :
      Summable fun n : ℕ ↦ ((((q ^ (n + 1) * w⁻¹) ^ l / (l : ℂ)).re : ℝ) : ℂ) :=
    hgeom_sum w⁻¹ (fun n ↦ by rw [norm_mul, norm_pow]) l hl
  have hM_eq (M : ℕ) : kroneckerEisenstein0Partial r τ M =
      ((π * τ.im * bernoulliFun 2 (r 0) : ℝ) : ℂ) +
        (((∑ l ∈ Finset.Icc 1 M, w ^ l / (l : ℂ)).re : ℝ) : ℂ) +
        (∑' n : ℕ, (((∑ l ∈ Finset.Icc 1 M, (q ^ (n + 1) * w) ^ l / (l : ℂ)).re : ℝ) : ℂ)) +
        ∑' n : ℕ, (((∑ l ∈ Finset.Icc 1 M, (q ^ (n + 1) * w⁻¹) ^ l / (l : ℂ)).re : ℝ) : ℂ) := by
    rw [kroneckerEisenstein0Partial_def, sum_Icc_neg_eq, mul_add,
      kroneckerEisenstein0_m_zero r ⟨hr0, hr1.le⟩ τ, Finset.mul_sum]
    have hpair : ∑ l ∈ Finset.Icc 1 M, ((τ.im : ℂ) / (2 * π)) *
          ((∑' n : ℤ, if (l : ℤ) = 0 ∧ n = 0 then (0 : ℂ) else
              cexp (2 * π * I * (((l : ℤ) : ℂ) * r 1 - (n : ℂ) * r 0)) /
                ((‖((l : ℤ) : ℂ) * (τ : ℂ) + (n : ℂ)‖ : ℝ) : ℂ) ^ 2) +
            ∑' n : ℤ, if (-(l : ℤ)) = 0 ∧ n = 0 then (0 : ℂ) else
              cexp (2 * π * I * (((-(l : ℤ) : ℤ) : ℂ) * r 1 - (n : ℂ) * r 0)) /
                ((‖((-(l : ℤ) : ℤ) : ℂ) * (τ : ℂ) + (n : ℂ)‖ : ℝ) : ℂ) ^ 2) =
        ∑ l ∈ Finset.Icc 1 M, ((((w ^ l / (l : ℂ)).re : ℝ) : ℂ) +
          (∑' n : ℕ, ((((q ^ (n + 1) * w) ^ l / (l : ℂ)).re : ℝ) : ℂ)) +
          ∑' n : ℕ, ((((q ^ (n + 1) * w⁻¹) ^ l / (l : ℂ)).re : ℝ) : ℂ)) :=
      Finset.sum_congr rfl fun l hl ↦ by
        rw [mul_add]
        exact kroneckerEisenstein0_pair_pos_neg hr0 hr1 τ (Finset.mem_Icc.mp hl).1
    rw [hpair, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Summable.tsum_finsetSum (fun l hl ↦ hsum_pos l (Finset.mem_Icc.mp hl).1),
      ← Summable.tsum_finsetSum (fun l hl ↦ hsum_neg l (Finset.mem_Icc.mp hl).1)]
    have hre_sum (g : ℕ → ℂ) : ∑ l ∈ Finset.Icc 1 M, (((g l).re : ℝ) : ℂ) =
        (((∑ l ∈ Finset.Icc 1 M, g l).re : ℝ) : ℂ) := by rw [Complex.re_sum, Complex.ofReal_sum]
    simp_rw [hre_sum]; ring
  have h1_tend : Tendsto (fun M : ℕ ↦ (((∑ l ∈ Finset.Icc 1 M, w ^ l / (l : ℂ)).re : ℝ) : ℂ))
      atTop (𝓝 ((-Real.log ‖1 - w‖ : ℝ) : ℂ)) := by
    have ht_eq : ((-Real.log ‖1 - w‖ : ℝ) : ℂ) = ((((-Complex.log (1 - w)).re : ℝ) : ℂ)) := by
      simp [Complex.log_re]
    rw [ht_eq]
    refine (Complex.continuous_ofReal.comp Complex.continuous_re).continuousAt.tendsto.comp ?_
    rcases eq_or_lt_of_le hr0 with hr0z | hr0p
    · have hw1 : ‖w‖ = 1 := by rw [hw_norm, ← hr0z]; simp
      have hwne : w ≠ 1 := by
        intro heq
        rw [show w = cexp (2 * π * I * r 1) by simp [w, ← hr0z], Complex.exp_eq_one_iff] at heq
        obtain ⟨k, hk⟩ := heq
        have hpiI : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hr1k : (r 1 : ℂ) = (k : ℂ) := mul_left_cancel₀ hpiI (by rw [hk]; ring)
        apply hr ![0, k]
        ext i; fin_cases i
        · simp [hr0z]
        · exact_mod_cast hr1k
      exact tendsto_sum_taylorSeries_neg_log_of_norm_eq_one hw1 hwne
    · have hw_lt : ‖w‖ < 1 := by
        rw [hw_norm, Real.exp_lt_one_iff]
        have hpos : 0 < 2 * π * r 0 * τ.im := by positivity
        linarith
      exact tendsto_sum_taylorSeries_neg_log_of_norm_lt_one hw_lt
  have hb_geom : Summable fun n : ℕ ↦ ‖q‖ ^ (n + 1) :=
    ((summable_geometric_of_lt_one (norm_nonneg _) hq_lt).mul_left ‖q‖).congr fun n ↦ by ring
  have h2_tend : Tendsto
      (fun M : ℕ ↦ ∑' n : ℕ, (((∑ l ∈ Finset.Icc 1 M, (q ^ (n + 1) * w) ^ l / (l : ℂ)).re : ℝ) : ℂ))
      atTop (𝓝 (∑' n : ℕ, ((-Real.log ‖1 - q ^ (n + 1) * w‖ : ℝ) : ℂ))) :=
    tendsto_sum_re_taylor_tsum (norm_nonneg _) hq_lt
      (fun n ↦ by
        rw [norm_mul, norm_pow]
        exact (mul_le_mul_of_nonneg_left hw_le (pow_nonneg (norm_nonneg _) _)).trans
          (by simpa using pow_le_pow_of_le_one (norm_nonneg _) hq_lt.le (Nat.succ_pos n)))
      (hb_geom.mul_right ‖w‖) (fun n ↦ by rw [norm_mul, norm_pow])
  let ρ₂ := Real.exp (-(2 * π * (1 - r 0) * τ.im))
  have hρ₂_lt : ρ₂ < 1 := by
    simp only [ρ₂, Real.exp_lt_one_iff]
    have hpos : 0 < 2 * π * (1 - r 0) * τ.im := by positivity
    linarith
  have h3_tend : Tendsto
      (fun M : ℕ ↦ ∑' n : ℕ, (((∑ l ∈ Finset.Icc 1 M, (q ^ (n +
        1) * w⁻¹) ^ l / (l : ℂ)).re : ℝ) : ℂ))
      atTop (𝓝 (∑' n : ℕ, ((-Real.log ‖1 - q ^ (n + 1) * w⁻¹‖ : ℝ) : ℂ))) :=
    tendsto_sum_re_taylor_tsum (a := fun n ↦ q ^ (n + 1) * w⁻¹) (Real.exp_pos _).le hρ₂_lt
      (fun n ↦ by
        rw [norm_mul, norm_pow, hq_norm, hw_inv_norm, ← Real.exp_nat_mul, ← Real.exp_add]
        have hpt : 0 < 2 * π * τ.im := by positivity
        refine Real.exp_le_exp.mpr ?_
        push_cast
        nlinarith [hpt, show (0 : ℝ) ≤ (n : ℝ) by positivity])
      (hb_geom.mul_right ‖w⁻¹‖) (fun n ↦ by rw [norm_mul, norm_pow])
  have h_tot := ((tendsto_const_nhds (x := ((π * τ.im * bernoulliFun 2 (r 0) : ℝ) : ℂ)).add
    h1_tend).add h2_tend).add h3_tend
  have hg_ne : TauCeti.ModularForm.siegelFunction r τ ≠ 0 :=
    TauCeti.ModularForm.siegelFunction_ne_zero hr τ.im_pos
  have hg_eq := TauCeti.ModularForm.siegelFunction_eq_mul_tprod_mul_tprod r τ.im_pos
  rw [hg_eq] at hg_ne
  have hP1_ne : (∏' n : ℕ, (1 - q ^ (n + 1) * w)) ≠ 0 := by
    intro h0; apply hg_ne; simp only [q, w] at h0; simp [h0]
  have hP2_ne : (∏' n : ℕ, (1 - q ^ (n + 1) * w⁻¹)) ≠ 0 := by
    intro h0; apply hg_ne; simp only [q, w, ← Complex.exp_neg] at h0; simp [h0]
  have h1w_ne : 1 - w ≠ 0 := by intro h0; apply hg_ne; simp only [w] at h0; simp [h0]
  have hfac (z : ℂ) (hz : ∀ n : ℕ, ‖q ^ (n + 1) * z‖ < 1) (n : ℕ) :
      1 - q ^ (n + 1) * z ≠ 0 := fun h0 ↦ by
    have heq : ‖q ^ (n + 1) * z‖ = 1 := by
      rw [show q ^ (n + 1) * z = 1 from (sub_eq_zero.mp h0).symm, norm_one]
    linarith [hz n]
  have hfac1 := hfac w fun n ↦ by
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_left hw_le (pow_nonneg (norm_nonneg _) _)).trans_lt
      (by simpa using pow_lt_one₀ (norm_nonneg _) hq_lt (Nat.succ_ne_zero n))
  have hfac2 := hfac w⁻¹ fun n ↦ by
    rw [norm_mul, norm_pow, hq_norm, hw_inv_norm, ← Real.exp_nat_mul, ← Real.exp_add,
      Real.exp_lt_one_iff]
    have hpt : 0 < 2 * π * τ.im := by positivity
    push_cast
    nlinarith [hpt, hr1, show (0 : ℝ) ≤ (n : ℝ) by positivity]
  have hs1 :=
    (real_log_norm_tprod (TauCeti.multipliable_one_sub_pow_mul hq_lt w) hfac1 hP1_ne).neg
  have hs2 :=
    (real_log_norm_tprod (TauCeti.multipliable_one_sub_pow_mul hq_lt w⁻¹) hfac2 hP2_ne).neg
  have hsum1 : (∑' n : ℕ, ((-Real.log ‖1 - q ^ (n + 1) * w‖ : ℝ) : ℂ)) =
      ((-Real.log ‖∏' n : ℕ, (1 - q ^ (n + 1) * w)‖ : ℝ) : ℂ) :=
    (hs1.map Complex.ofRealHom Complex.continuous_ofReal).tsum_eq
  have hsum2 : (∑' n : ℕ, ((-Real.log ‖1 - q ^ (n + 1) * w⁻¹‖ : ℝ) : ℂ)) =
      ((-Real.log ‖∏' n : ℕ, (1 - q ^ (n + 1) * w⁻¹)‖ : ℝ) : ℂ) :=
    (hs2.map Complex.ofRealHom Complex.continuous_ofReal).tsum_eq
  have hpref_norm : ‖-cexp (π * I * bernoulliFun 2 (r 0) * (τ : ℂ)) *
      cexp (π * I * r 1 * (r 0 - 1))‖ = Real.exp (-(π * bernoulliFun 2 (r 0) * τ.im)) := by
    rw [norm_mul, norm_neg, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (π * I * bernoulliFun 2 (r 0) * (τ : ℂ)).re =
        -(π * bernoulliFun 2 (r 0) * τ.im) := by
      rw [show (π : ℂ) * I * (bernoulliFun 2 (r 0) : ℂ) * (τ : ℂ) =
          (((π * bernoulliFun 2 (r 0) : ℝ) : ℂ) * (I * (τ : ℂ))) by push_cast; ring,
        Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]
      ring
    have hre2 : (π * I * (r 1 : ℂ) * ((r 0 : ℂ) - 1)).re = 0 := by simp
    rw [hre1, hre2, Real.exp_zero, mul_one]
  have hnorm_g : ‖TauCeti.ModularForm.siegelFunction r τ‖ =
      Real.exp (-(π * bernoulliFun 2 (r 0) * τ.im)) * ‖1 - w‖ *
        (‖∏' n : ℕ, (1 - q ^ (n + 1) * w)‖ * ‖∏' n : ℕ, (1 - q ^ (n + 1) * w⁻¹)‖) := by
    rw [hg_eq, norm_mul, norm_mul, hpref_norm, norm_mul]
    simp only [q, w, ← Complex.exp_neg]
  have hlim_eq :
      ((π * τ.im * bernoulliFun 2 (r 0) : ℝ) : ℂ) + ((-Real.log ‖1 - w‖ : ℝ) : ℂ) +
          (∑' n : ℕ, ((-Real.log ‖1 - q ^ (n + 1) * w‖ : ℝ) : ℂ)) +
          (∑' n : ℕ, ((-Real.log ‖1 - q ^ (n + 1) * w⁻¹‖ : ℝ) : ℂ)) =
        ((-Real.log ‖TauCeti.ModularForm.siegelFunction r τ‖ : ℝ) : ℂ) := by
    rw [hsum1, hsum2, hnorm_g,
      Real.log_mul (mul_ne_zero (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr h1w_ne))
        (mul_ne_zero (norm_ne_zero_iff.mpr hP1_ne) (norm_ne_zero_iff.mpr hP2_ne)),
      Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr h1w_ne),
      Real.log_mul (norm_ne_zero_iff.mpr hP1_ne) (norm_ne_zero_iff.mpr hP2_ne),
      Real.log_exp]
    push_cast; ring
  rw [hlim_eq] at h_tot
  exact h_tot.congr fun M ↦ (hM_eq M).symm

/-- **Kronecker's second limit formula at `s = 0`** for the weight-0 Kronecker-Eisenstein partial
sums `kroneckerEisenstein0Partial r τ M` for arbitrary `r ∈ ℝ² \ ℤ²`. -/
theorem tendsto_kroneckerEisenstein0Partial_siegel {r : Fin 2 → ℝ}
    (hr : ∀ s : Fin 2 → ℤ, r ≠ fun i ↦ (s i : ℝ)) (τ : ℍ) :
    Tendsto (kroneckerEisenstein0Partial r τ) atTop
      (𝓝 ((-Real.log ‖TauCeti.ModularForm.siegelFunction r τ‖ : ℝ) : ℂ)) := by
  let t : Fin 2 → ℤ := fun i ↦ -⌊r i⌋
  let r' : Fin 2 → ℝ := r + fun i ↦ (t i : ℝ)
  have hr' : ∀ s : Fin 2 → ℤ, r' ≠ fun i ↦ (s i : ℝ) := fun s hs ↦ by
    apply hr (fun i ↦ s i - t i)
    ext i
    have hi := congrFun hs i
    simp only [r', Pi.add_apply] at hi
    push_cast; linarith
  have hr'0 : r' 0 = Int.fract (r 0) := by
    simp only [r', t, Pi.add_apply, Int.cast_neg, ← Int.self_sub_floor, sub_eq_add_neg]
  have hr0 : 0 ≤ r' 0 := hr'0 ▸ Int.fract_nonneg (r 0)
  have hr1 : r' 0 < 1 := hr'0 ▸ Int.fract_lt_one (r 0)
  have hnorm_eq : ‖TauCeti.ModularForm.siegelFunction r' τ‖ =
      ‖TauCeti.ModularForm.siegelFunction r τ‖ := by
    rw [show r' = r + fun i ↦ (t i : ℝ) from rfl,
      TauCeti.ModularForm.siegelFunction_add_intCast r t τ.im_pos,
      norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, _root_.one_zpow, one_mul]
    have hexp1 : ‖cexp (-(π * I * ((t 0 : ℂ) * r 1 - t 1 * r 0)))‖ = 1 := by
      rw [show -(π * I * ((t 0 : ℂ) * r 1 - t 1 * r 0)) =
        (((-(π * (t 0 * r 1 - t 1 * r 0)) : ℝ) : ℂ) * I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hexp1, one_mul]
  have hpart : kroneckerEisenstein0Partial r τ = kroneckerEisenstein0Partial r' τ := by
    ext M; exact (kroneckerEisenstein0Partial_add_intCast r t τ M).symm
  rw [hpart, ← hnorm_eq]
  exact tendsto_kroneckerEisenstein0Partial_siegel_unit hr' hr0 hr1 τ

/-- **Kronecker's second limit formula at `s = 0` for the smoothed series**
`smoothedKroneckerEisenstein0Partial c r τ M`, evaluating the limit as `-log ‖{}_c g_r(τ)‖`. -/
theorem tendsto_smoothedKroneckerEisenstein0Partial {c : ℤ} {r : Fin 2 → ℝ}
    (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ)) (τ : ℍ) :
    Tendsto (smoothedKroneckerEisenstein0Partial c r τ) atTop
      (𝓝 ((-Real.log ‖smoothedSiegelFunction c r τ‖ : ℝ) : ℂ)) := by
  have hr : ∀ s : Fin 2 → ℤ, r ≠ fun i ↦ (s i : ℝ) := fun s hs ↦ by
    apply hcr (fun i ↦ c * s i)
    ext i; simp [hs, Pi.smul_apply, zsmul_eq_mul]
  have ht1 := (tendsto_kroneckerEisenstein0Partial_siegel hr τ).const_mul (c.natAbs ^ 2 : ℂ)
  have ht2 := tendsto_kroneckerEisenstein0Partial_siegel hcr τ
  have hsub := (ht1.sub ht2).congr fun M ↦ (smoothedKroneckerEisenstein0Partial_def c r τ M).symm
  have hg1 : TauCeti.ModularForm.siegelFunction r τ ≠ 0 :=
    TauCeti.ModularForm.siegelFunction_ne_zero hr τ.im_pos
  have hg2 : TauCeti.ModularForm.siegelFunction (c • r) τ ≠ 0 :=
    TauCeti.ModularForm.siegelFunction_ne_zero hcr τ.im_pos
  have hlog : ((-Real.log ‖smoothedSiegelFunction c r τ‖ : ℝ) : ℂ) =
      (c.natAbs ^ 2 : ℂ) * ((-Real.log ‖TauCeti.ModularForm.siegelFunction r τ‖ : ℝ) : ℂ) -
        ((-Real.log ‖TauCeti.ModularForm.siegelFunction (c • r) τ‖ : ℝ) : ℂ) := by
    rw [smoothedSiegelFunction_def, norm_div, norm_pow,
      Real.log_div (pow_ne_zero _ (norm_ne_zero_iff.mpr hg1)) (norm_ne_zero_iff.mpr hg2),
      Real.log_pow]
    push_cast; ring
  rw [← hlog] at hsub
  exact hsub

/-! ### Weight-2 Limit at `s = 0` and Logarithmic Derivative of Siegel Functions -/

private lemma kroneckerEisenstein2_m_zero (r₁ : ℝ) (τ : ℍ) :
    (∑' n : ℤ, if (0 : ℤ) = 0 ∧ n = 0 then (0 : ℂ) else
      cexp (2 * π * I * (((0 : ℤ) : ℂ) * r₁ - (n : ℂ) * 0)) /
        (((0 : ℤ) : ℂ) * (τ : ℂ) + (n : ℂ)) ^ 2) = (π : ℂ) ^ 2 / 3 := by
  have hs_nat : HasSum (fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ 2) (((π : ℂ) ^ 2 / 6)) := by
    have hmap := hasSum_zeta_two.map Complex.ofRealHom Complex.continuous_ofReal
    simpa only [Function.comp_def, Complex.ofRealHom_eq_coe, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_ofNat] using
      hmap
  have hsucc : (∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ 2) = (π : ℂ) ^ 2 / 6 := by
    have h0 := hs_nat.summable.tsum_eq_zero_add
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      div_zero, zero_add] at h0
    rw [← h0, hs_nat.tsum_eq]
  have hterm (n : ℤ) : (if (0 : ℤ) = 0 ∧ n = 0 then (0 : ℂ) else
      cexp (2 * π * I * (((0 : ℤ) : ℂ) * r₁ - (n : ℂ) * 0)) /
        (((0 : ℤ) : ℂ) * (τ : ℂ) + (n : ℂ)) ^ 2) = (1 : ℂ) / (n : ℂ) ^ 2 := by
    by_cases hn : n = 0 <;> simp [hn]
  rw [tsum_congr hterm]
  have hsum_int : Summable fun n : ℤ ↦ (1 : ℂ) / (n : ℂ) ^ 2 := by
    rw [← (Equiv.summable_iff intSplitEquiv.symm)]
    have hs1 : Summable fun n : ℕ ↦ (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ 2 :=
      hs_nat.summable.comp_injective Nat.succ_injective
    have hs2 : Summable fun n : ℕ ↦ (1 : ℂ) / (-((n + 1 : ℕ) : ℤ) : ℂ) ^ 2 :=
      hs1.congr fun n ↦ by push_cast; ring
    have hsum_inr : Summable
        (fun x : ℕ ⊕ ℕ ↦ (1 : ℂ) / (intSplitEquiv.symm (Sum.inr x) : ℂ) ^ 2) :=
      Summable.sum (fun x : ℕ ⊕ ℕ ↦ (1 : ℂ) / (intSplitEquiv.symm (Sum.inr x) : ℂ) ^ 2)
        (hs1.congr fun n ↦ by simp [intSplitEquiv])
        (hs2.congr fun n ↦ by simp [intSplitEquiv])
    exact Summable.sum (fun x : Unit ⊕ (ℕ ⊕ ℕ) ↦ (1 : ℂ) / (intSplitEquiv.symm x : ℂ) ^ 2)
      ((summable_zero : Summable fun _ : Unit ↦ (0 : ℂ)).congr fun _ ↦ by
        simp [intSplitEquiv])
      hsum_inr
  rw [tsum_int_split hsum_int]
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
    Int.cast_neg, Int.cast_natCast, zero_add]
  rw [show (∑' n : ℕ, (1 : ℂ) / (-((n + 1 : ℕ) : ℂ)) ^ 2) =
      ∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ 2 from tsum_congr fun n ↦ by rw [neg_sq],
    hsucc]
  ring

private lemma summable_double_pow_mul_cexp (τ : ℍ) (z : ℂ) (hz : ‖z‖ = 1) :
    Summable fun p : ℕ × ℕ ↦
      ((p.2 + 1 : ℕ) : ℂ) * (cexp (2 * π * I * (τ : ℂ)) ^ (p.2 + 1) * z) ^ (p.1 + 1) := by
  let q := cexp (2 * π * I * (τ : ℂ))
  have hq_lt : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have h1 : Summable fun l : ℕ ↦ ‖q‖ ^ l := summable_geometric_of_lt_one (norm_nonneg _) hq_lt
  have h2 : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖q‖ ^ (n + 1) := by
    have ha := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := ‖q‖)
      (by simpa [Real.norm_of_nonneg (norm_nonneg q)] using hq_lt)).add
      (summable_geometric_of_lt_one (norm_nonneg _) hq_lt)
    refine (ha.mul_left ‖q‖).congr fun n ↦ ?_
    simp only [pow_one, Nat.cast_add, Nat.cast_one]; ring
  refine Summable.of_norm_bounded (h1.mul_of_nonneg h2 (fun _ ↦ by positivity)
    (fun _ ↦ by positivity)) fun p ↦ ?_
  simp only [norm_mul, norm_pow, Complex.norm_natCast, hz, mul_one]
  rw [← pow_mul]
  have hle : (p.2 + 1) + p.1 ≤ (p.2 + 1) * (p.1 + 1) := by nlinarith
  have hpow : ‖q‖ ^ ((p.2 + 1) * (p.1 + 1)) ≤ ‖q‖ ^ ((p.2 + 1) + p.1) :=
    pow_le_pow_of_le_one (norm_nonneg _) hq_lt.le hle
  rw [pow_add] at hpow
  nlinarith [show (0 : ℝ) ≤ (p.2 + 1 : ℕ) by positivity]

private lemma summable_lambert_row (τ : ℍ) {z : ℂ} (hz : ‖z‖ = 1) :
    Summable fun l : ℕ ↦ z ^ (l + 1) *
      ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * cexp (2 * π * I * (τ : ℂ)) ^ ((n + 1) * (l + 1)) := by
  refine (summable_double_pow_mul_cexp τ z hz).prod.congr fun l ↦ ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun n ↦ by rw [mul_pow, ← pow_mul]; ring

private lemma tprod_one_sub_pow_mul_unit_ne_zero (τ : ℍ) {z : ℂ} (hz : ‖z‖ = 1) :
    (∀ n : ℕ, 1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1) * z ≠ 0) ∧
      (∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1) * z)) ≠ 0 := by
  let q := cexp (2 * π * I * (τ : ℂ))
  have hq_lt : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hfac : ∀ n : ℕ, 1 - q ^ (n + 1) * z ≠ 0 := fun n h0 ↦ by
    have hn : ‖q ^ (n + 1) * z‖ = 1 := by
      rw [show q ^ (n + 1) * z = 1 from (sub_eq_zero.mp h0).symm, norm_one]
    have hlt : ‖q ^ (n + 1) * z‖ < 1 := by
      rw [norm_mul, norm_pow, hz, mul_one]
      exact pow_lt_one₀ (norm_nonneg _) hq_lt (Nat.succ_ne_zero n)
    linarith
  exact ⟨hfac, TauCeti.tprod_one_sub_pow_mul_ne_zero hq_lt hfac⟩

private lemma differentiableAt_tprod_one_sub_pow_mul_const (τ : ℍ) (z : ℂ) :
    DifferentiableAt ℂ
      (fun τ' : ℂ ↦ ∏' n : ℕ, (1 - cexp (2 * π * I * τ') ^ (n + 1) * z)) (τ : ℂ) :=
  (TauCeti.differentiableOn_tprod_one_sub_pow_mul isOpen_upperHalfPlaneSet
    (by fun_prop : DifferentiableOn ℂ (fun τ' : ℂ ↦ cexp (2 * π * I * τ')) upperHalfPlaneSet)
    (fun z' hz' ↦ UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨z', hz'⟩)
    (differentiableOn_const z)).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)

private lemma logDeriv_tprod_one_sub_pow_mul_const (τ : ℍ) (z : ℂ) (hz : ‖z‖ = 1) :
    logDeriv (fun τ' : ℂ ↦ ∏' n : ℕ, (1 - cexp (2 * π * I * τ') ^ (n + 1) * z)) (τ : ℂ) =
      -2 * π * I * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) *
        (cexp (2 * π * I * (τ : ℂ)) ^ (n + 1) * z /
          (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1) * z)) := by
  let q := cexp (2 * π * I * (τ : ℂ))
  have hP := TauCeti.hasProdLocallyUniformlyOn_one_sub_pow_mul isOpen_upperHalfPlaneSet
    (by fun_prop : ContinuousOn (fun τ' : ℂ ↦ cexp (2 * π * I * τ')) upperHalfPlaneSet)
    (fun z' hz' ↦ UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨z', hz'⟩)
    (continuousOn_const (c := z))
  obtain ⟨hfac_ne, hP_ne⟩ := tprod_one_sub_pow_mul_unit_ne_zero τ hz
  rw [hP.logDeriv_eq_tsum isOpen_upperHalfPlaneSet (fun _ ↦ by fun_prop) τ.im_pos hfac_ne hP_ne]
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hd : HasDerivAt (fun τ' : ℂ ↦ 1 - cexp (2 * π * I * τ') ^ (n + 1) * z)
      (-(2 * π * I * ((n + 1 : ℕ) : ℂ) * (q ^ (n + 1) * z))) (τ : ℂ) := by
    have heq : (fun τ' : ℂ ↦ 1 - cexp (2 * π * I * τ') ^ (n + 1) * z) =
        fun τ' : ℂ ↦ 1 - cexp (2 * π * I * ((n + 1 : ℕ) : ℂ) * τ') * z := by
      ext τ'; rw [← Complex.exp_nat_mul]; congr 2; ring
    rw [heq]
    have hexp := (Complex.hasDerivAt_exp (2 * π * I * ((n + 1 : ℕ) : ℂ) * (τ : ℂ))).comp
      (τ : ℂ) (by simpa using (hasDerivAt_id (τ : ℂ)).const_mul (2 * π * I * ((n + 1 : ℕ) : ℂ)))
    refine ((hexp.mul_const z).const_sub (1 : ℂ)).congr_deriv ?_
    rw [← Complex.exp_nat_mul]; push_cast; ring
  rw [logDeriv_apply, hd.deriv]; ring

private lemma neg_two_pi_I_mul_logDeriv_tprod (τ : ℍ) (z : ℂ) (hz : ‖z‖ = 1) :
    -2 * π * I *
        logDeriv (fun τ' : ℂ ↦ ∏' n : ℕ, (1 - cexp (2 * π * I * τ') ^ (n + 1) * z)) (τ : ℂ) =
      -4 * π ^ 2 * ∑' l : ℕ, z ^ (l + 1) *
        ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * cexp (2 * π * I * (τ : ℂ)) ^ ((n + 1) * (l + 1)) := by
  let q := cexp (2 * π * I * (τ : ℂ))
  have hq_lt : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  rw [logDeriv_tprod_one_sub_pow_mul_const τ z hz]
  have hcoef : (-2 * π * I) * (-2 * π * I) = -4 * π ^ 2 := by
    calc (-2 * π * I) * (-2 * π * I) = 4 * π ^ 2 * Complex.I ^ 2 := by ring
      _ = -4 * π ^ 2 := by rw [Complex.I_sq]; ring
  rw [← mul_assoc, hcoef]
  congr 1
  have hcomm := Summable.tsum_comm
    (f := fun n l : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (q ^ (n + 1) * z) ^ (l + 1))
    (by
      dsimp only [q]
      exact (Equiv.summable_iff (Equiv.prodComm ℕ ℕ)).mpr (summable_double_pow_mul_cexp τ z hz))
  have hinner (n : ℕ) :
      ((n + 1 : ℕ) : ℂ) * (q ^ (n + 1) * z / (1 - q ^ (n + 1) * z)) =
        ∑' l : ℕ, ((n + 1 : ℕ) : ℂ) * (q ^ (n + 1) * z) ^ (l + 1) := by
    have hnorm : ‖q ^ (n + 1) * z‖ < 1 := by
      rw [norm_mul, norm_pow, hz, mul_one]
      exact pow_lt_one₀ (norm_nonneg _) hq_lt (Nat.succ_ne_zero n)
    have hgeom : (q ^ (n + 1) * z) / (1 - q ^ (n + 1) * z) =
        ∑' l : ℕ, (q ^ (n + 1) * z) ^ (l + 1) := by
      rw [div_eq_mul_inv, ← tsum_geometric_of_norm_lt_one hnorm, ← tsum_mul_left]
      exact tsum_congr fun l ↦ by ring
    rw [hgeom, tsum_mul_left]
  rw [tsum_congr fun n ↦ hinner n, ← hcomm]
  refine tsum_congr fun l ↦ ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun n ↦ by rw [mul_pow, ← pow_mul]; ring

/-- The `q`-series expansion of the logarithmic derivative `g_{(0, r₁)}'(τ) / g_{(0, r₁)}(τ)`
when `r₁ ∉ ℤ`. -/
theorem logDeriv_siegelFunction_zero_eq {r₁ : ℝ} (hr₁ : ∀ k : ℤ, r₁ ≠ (k : ℝ)) (τ : ℍ) :
    deriv (TauCeti.ModularForm.siegelFunction ![0, r₁]) (τ : ℂ) /
        TauCeti.ModularForm.siegelFunction ![0, r₁] (τ : ℂ) =
      π * I / 6 - 2 * π * I * ∑' l : ℕ,
        (cexp (2 * π * I * r₁) ^ (l + 1) + (cexp (2 * π * I * r₁))⁻¹ ^ (l + 1)) *
          ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * cexp (2 * π * I * (τ : ℂ)) ^ ((n + 1) * (l + 1)) := by
  let w := cexp (2 * π * I * r₁)
  let q := cexp (2 * π * I * (τ : ℂ))
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w]
    rw [show 2 * π * I * (r₁ : ℂ) = (((2 * π * r₁ : ℝ) : ℂ) * I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hwinv_norm : ‖w⁻¹‖ = 1 := by rw [norm_inv, hw_norm, inv_one]
  have hw_ne1 : w ≠ 1 := fun h1 ↦ by
    dsimp only [w] at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hpiI : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hrk : (r₁ : ℂ) = (k : ℂ) := mul_left_cancel₀ hpiI (by rw [hk]; ring)
    exact hr₁ k (by exact_mod_cast hrk)
  let c₀ : ℂ := -cexp (π * I * r₁ * (0 - 1)) * (1 - w)
  have hc₀_ne : c₀ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _))
    (sub_ne_zero.mpr hw_ne1.symm)
  let f₀ : ℂ → ℂ := fun τ' ↦ cexp (π * I * bernoulliFun 2 0 * τ')
  let P₁ : ℂ → ℂ := fun τ' ↦ ∏' n : ℕ, (1 - cexp (2 * π * I * τ') ^ (n + 1) * w)
  let P₂ : ℂ → ℂ := fun τ' ↦ ∏' n : ℕ, (1 - cexp (2 * π * I * τ') ^ (n + 1) * w⁻¹)
  have hEq : TauCeti.ModularForm.siegelFunction ![0, r₁] =ᶠ[𝓝 (τ : ℂ)]
      fun τ' ↦ c₀ * (f₀ τ' * (P₁ τ' * P₂ τ')) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with τ' hτ'
    rw [TauCeti.ModularForm.siegelFunction_eq_mul_tprod_mul_tprod ![0, r₁] hτ']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, zero_mul, zero_add,
      c₀, f₀, P₁, P₂, w, ← Complex.exp_neg]
    ring
  have hf₀_diff : DifferentiableAt ℂ f₀ (τ : ℂ) := by dsimp [f₀]; fun_prop
  have hP₁_diff : DifferentiableAt ℂ P₁ (τ : ℂ) := differentiableAt_tprod_one_sub_pow_mul_const τ w
  have hP₂_diff : DifferentiableAt ℂ P₂ (τ : ℂ) :=
    differentiableAt_tprod_one_sub_pow_mul_const τ w⁻¹
  have hP₁_ne : P₁ (τ : ℂ) ≠ 0 := (tprod_one_sub_pow_mul_unit_ne_zero τ hw_norm).2
  have hP₂_ne : P₂ (τ : ℂ) ≠ 0 := (tprod_one_sub_pow_mul_unit_ne_zero τ hwinv_norm).2
  have hlog_eq : logDeriv (TauCeti.ModularForm.siegelFunction ![0, r₁]) (τ : ℂ) =
      logDeriv f₀ (τ : ℂ) + (logDeriv P₁ (τ : ℂ) + logDeriv P₂ (τ : ℂ)) := by
    have hm1 := logDeriv_mul (f := fun _ ↦ c₀) (g := f₀ * (P₁ * P₂)) (τ : ℂ) hc₀_ne
      (mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero hP₁_ne hP₂_ne))
      (differentiableAt_const _) (hf₀_diff.mul (hP₁_diff.mul hP₂_diff))
    have hm2 := logDeriv_mul (f := f₀) (g := P₁ * P₂) (τ : ℂ) (Complex.exp_ne_zero _)
      (mul_ne_zero hP₁_ne hP₂_ne) hf₀_diff (hP₁_diff.mul hP₂_diff)
    have hm3 := logDeriv_mul (f := P₁) (g := P₂) (τ : ℂ) hP₁_ne hP₂_ne hP₁_diff hP₂_diff
    rw [logDeriv_apply, hEq.deriv_eq, hEq.eq_of_nhds, ← logDeriv_apply,
      show (fun τ' ↦ c₀ * (f₀ τ' * (P₁ τ' * P₂ τ'))) = ((fun _ ↦ c₀) * (f₀ * (P₁ * P₂))) from rfl,
      hm1, logDeriv_const, Pi.zero_apply, zero_add, hm2, hm3]
  have hf₀_ld : logDeriv f₀ (τ : ℂ) = π * I / 6 := by
    have hd : HasDerivAt f₀ (π * I / 6 * f₀ (τ : ℂ)) (τ : ℂ) := by
      have hb : (bernoulliFun 2 0 : ℂ) = 1 / 6 := by simp [bernoulliFun_two]
      have hd1 := (Complex.hasDerivAt_exp (π * I * bernoulliFun 2 0 * (τ : ℂ))).comp (τ : ℂ)
        (by simpa using (hasDerivAt_id (τ : ℂ)).const_mul (π * I * bernoulliFun 2 0))
      refine hd1.congr_deriv ?_
      dsimp only [f₀]; rw [hb]; ring
    rw [logDeriv_apply, hd.deriv, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  rw [← logDeriv_apply, hlog_eq, hf₀_ld]
  have hpiI : (-2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine mul_left_cancel₀ hpiI ?_
  have hsum_add : -2 * π * I * (logDeriv P₁ (τ : ℂ) + logDeriv P₂ (τ : ℂ)) =
      -4 * π ^ 2 * ∑' l : ℕ, (w ^ (l + 1) + w⁻¹ ^ (l + 1)) *
        ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * q ^ ((n + 1) * (l + 1)) := by
    rw [mul_add, neg_two_pi_I_mul_logDeriv_tprod τ w hw_norm,
      neg_two_pi_I_mul_logDeriv_tprod τ w⁻¹ hwinv_norm, ← mul_add]
    congr 1
    rw [← (summable_lambert_row τ hw_norm).tsum_add (summable_lambert_row τ hwinv_norm)]
    exact tsum_congr fun l ↦ by ring
  have hc1 : (-2 * π * I) * (π * I / 6) = π ^ 2 / 3 := by
    calc (-2 * π * I) * (π * I / 6) = -(π ^ 2 * Complex.I ^ 2) / 3 := by ring
      _ = π ^ 2 / 3 := by rw [Complex.I_sq]; ring
  rw [mul_add, hc1, hsum_add]
  rw [mul_sub, hc1, ← mul_assoc,
    show (-2 * π * I) * (2 * π * I) = 4 * π ^ 2 by
      calc (-2 * π * I) * (2 * π * I) = -(4 * π ^ 2 * Complex.I ^ 2) := by ring
        _ = 4 * π ^ 2 := by rw [Complex.I_sq]; ring]
  dsimp only [w, q]; ring

private lemma kroneckerEisenstein2_pair_pos_neg (r₁ : ℝ) (τ : ℍ) {l : ℕ} (hl : 1 ≤ l) :
    (∑' n : ℤ, if (l : ℤ) = 0 ∧ n = 0 then (0 : ℂ) else
        cexp (2 * π * I * (((l : ℤ) : ℂ) * r₁ - (n : ℂ) * 0)) /
          (((l : ℤ) : ℂ) * (τ : ℂ) + (n : ℂ)) ^ 2) +
      (∑' n : ℤ, if (-(l : ℤ)) = 0 ∧ n = 0 then (0 : ℂ) else
        cexp (2 * π * I * (((-(l : ℤ) : ℤ) : ℂ) * r₁ - (n : ℂ) * 0)) /
          (((-(l : ℤ) : ℤ) : ℂ) * (τ : ℂ) + (n : ℂ)) ^ 2) =
      -4 * π ^ 2 * ((cexp (2 * π * I * r₁) ^ l + (cexp (2 * π * I * r₁))⁻¹ ^ l) *
        ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * cexp (2 * π * I * (τ : ℂ)) ^ ((n + 1) * l)) := by
  let w := cexp (2 * π * I * r₁)
  let q := cexp (2 * π * I * (τ : ℂ))
  let zl : ℍ := ⟨(l : ℂ) * (τ : ℂ), by
    simpa using mul_pos (Nat.cast_pos.mpr (by omega)) τ.im_pos⟩
  have hqExp := EisensteinSeries.qExpansion_identity (k := 1) le_rfl zl
  have hcoeff : ((-2 * π * I) ^ (1 + 1) / ((1 : ℕ).factorial : ℂ)) = -4 * (π : ℂ) ^ 2 := by
    rw [Nat.factorial_one, Nat.cast_one, div_one, show (1 + 1 : ℕ) = 2 by rfl, pow_two]
    calc (-2 * π * I) * (-2 * π * I) = 4 * (π : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = -4 * (π : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  have htsum_shift : (∑' k : ℕ, (k : ℂ) ^ 1 * cexp (2 * π * I * (zl : ℂ)) ^ k) =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * q ^ ((n + 1) * l) := by
    have hql : ‖cexp (2 * π * I * (zl : ℂ))‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one zl
    have h0 := (summable_pow_mul_geometric_of_norm_lt_one 1 hql).tsum_eq_zero_add
    simp only [Nat.cast_zero, pow_one, zero_mul, zero_add] at h0 ⊢
    rw [h0]
    refine tsum_congr fun n ↦ ?_
    rw [show (zl : ℂ) = (l : ℂ) * (τ : ℂ) from rfl,
      show cexp (2 * π * I * ((l : ℂ) * (τ : ℂ))) = q ^ l by
        rw [← Complex.exp_nat_mul]; congr 1; ring,
      ← pow_mul, mul_comm l (n + 1)]
  have hpos : (∑' n : ℤ, if (l : ℤ) = 0 ∧ n = 0 then (0 : ℂ) else
      cexp (2 * π * I * (((l : ℤ) : ℂ) * r₁ - (n : ℂ) * 0)) /
        (((l : ℤ) : ℂ) * (τ : ℂ) + (n : ℂ)) ^ 2) =
      w ^ l * (-4 * π ^ 2 * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * q ^ ((n + 1) * l)) := by
    have hlne : (l : ℤ) ≠ 0 := by omega
    simp only [hlne, false_and, ↓reduceIte, mul_zero, sub_zero, Int.cast_natCast]
    have hwl : cexp (2 * π * I * ((l : ℂ) * r₁)) = w ^ l := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    simp_rw [hwl, div_eq_mul_inv, tsum_mul_left, ← one_div]
    rw [show (∑' n : ℤ, (1 : ℂ) / ((l : ℂ) * (τ : ℂ) + (n : ℂ)) ^ 2) =
        ∑' n : ℤ, 1 / ((zl : ℂ) + n) ^ (1 + 1) from rfl, hqExp, hcoeff, htsum_shift]
  have hneg : (∑' n : ℤ, if (-(l : ℤ)) = 0 ∧ n = 0 then (0 : ℂ) else
      cexp (2 * π * I * (((-(l : ℤ) : ℤ) : ℂ) * r₁ - (n : ℂ) * 0)) /
        (((-(l : ℤ) : ℤ) : ℂ) * (τ : ℂ) + (n : ℂ)) ^ 2) =
      w⁻¹ ^ l * (-4 * π ^ 2 * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * q ^ ((n + 1) * l)) := by
    have hnlne : -(l : ℤ) ≠ 0 := by omega
    simp only [hnlne, false_and, ↓reduceIte, mul_zero, sub_zero, Int.cast_neg, Int.cast_natCast]
    rw [← (Equiv.neg ℤ).tsum_eq]
    have hterm (n : ℤ) :
        cexp (2 * π * I * (-(l : ℂ) * r₁)) /
            (-(l : ℂ) * (τ : ℂ) + (((Equiv.neg ℤ) n : ℤ) : ℂ)) ^ 2 =
          w⁻¹ ^ l * (1 / ((zl : ℂ) + n) ^ (1 + 1)) := by
      rw [show cexp (2 * π * I * (-(l : ℂ) * r₁)) = w⁻¹ ^ l by
        rw [← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; ring,
        show (-(l : ℂ) * (τ : ℂ) + (((Equiv.neg ℤ) n : ℤ) : ℂ)) ^ 2 =
            ((zl : ℂ) + n) ^ (1 + 1) by
          simp only [Equiv.neg_apply, Int.cast_neg, zl]; ring,
        mul_one_div]
    simp_rw [hterm, tsum_mul_left, hqExp, hcoeff, htsum_shift]
  rw [hpos, hneg]; dsimp only [w, q]; ring

private lemma kroneckerEisenstein2Partial_eq (r₁ : ℝ) (τ : ℍ) (M : ℕ) :
    kroneckerEisenstein2Partial ![0, r₁] τ M =
      π ^ 2 / 3 - 4 * π ^ 2 * ∑ l ∈ Finset.range M,
        (cexp (2 * π * I * r₁) ^ (l + 1) + (cexp (2 * π * I * r₁))⁻¹ ^ (l + 1)) *
          ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * cexp (2 * π * I * (τ : ℂ)) ^ ((n + 1) * (l + 1)) := by
  rw [kroneckerEisenstein2Partial_def, sum_Icc_neg_eq]
  have h0_eq : (∑' n : ℤ, if (0 : ℤ) = 0 ∧ n = 0 then (0 : ℂ) else
      cexp (2 * π * I * (((0 : ℤ) : ℂ) * ![0, r₁] 1 - (n : ℂ) * ![0, r₁] 0)) /
        (((0 : ℤ) : ℂ) * (τ : ℂ) + (n : ℂ)) ^ 2) = π ^ 2 / 3 := by
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero] using
      kroneckerEisenstein2_m_zero r₁ τ
  rw [h0_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero]
  have hsum_icc : ∑ l ∈ Finset.Icc 1 M,
      ((∑' n : ℤ, if (l : ℤ) = 0 ∧ n = 0 then (0 : ℂ) else
          cexp (2 * π * I * (((l : ℤ) : ℂ) * r₁ - (n : ℂ) * 0)) /
            (((l : ℤ) : ℂ) * (τ : ℂ) + (n : ℂ)) ^ 2) +
        ∑' n : ℤ, if (-(l : ℤ)) = 0 ∧ n = 0 then (0 : ℂ) else
          cexp (2 * π * I * (((-(l : ℤ) : ℤ) : ℂ) * r₁ - (n : ℂ) * 0)) /
            (((-(l : ℤ) : ℤ) : ℂ) * (τ : ℂ) + (n : ℂ)) ^ 2) =
      ∑ l ∈ Finset.range M, (-4 * π ^ 2) *
        ((cexp (2 * π * I * r₁) ^ (l + 1) + (cexp (2 * π * I * r₁))⁻¹ ^ (l + 1)) *
          ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) *
            cexp (2 * π * I * (τ : ℂ)) ^ ((n + 1) * (l + 1))) := by
    refine Finset.sum_bij (fun l _ ↦ l - 1)
      (fun l hl ↦ by simp only [Finset.mem_Icc] at hl; simp only [Finset.mem_range]; omega)
      (fun l₁ hl₁ l₂ hl₂ h ↦ by simp only [Finset.mem_Icc] at hl₁ hl₂; omega)
      (fun k hk ↦ ⟨k + 1, by simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega,
        by simp only [Nat.add_sub_cancel]⟩)
      (fun l hl ↦ by
        have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
        rw [Nat.sub_add_cancel hl1]
        exact kroneckerEisenstein2_pair_pos_neg r₁ τ hl1)
  rw [hsum_icc, ← Finset.mul_sum]; ring

/-- Weight-2 Kronecker-Eisenstein limit formula at `s = 0` for `r = ![0, r₁]` with `r₁ ∉ ℤ`. -/
theorem tendsto_kroneckerEisenstein2Partial_logDeriv {r₁ : ℝ} (hr₁ : ∀ k : ℤ, r₁ ≠ (k : ℝ))
    (τ : ℍ) :
    Tendsto (kroneckerEisenstein2Partial ![0, r₁] τ) atTop
      (𝓝 (-2 * π * I *
        (deriv (TauCeti.ModularForm.siegelFunction ![0, r₁]) (τ : ℂ) /
          TauCeti.ModularForm.siegelFunction ![0, r₁] (τ : ℂ)))) := by
  have hw_norm : ‖cexp (2 * π * I * r₁)‖ = 1 := by
    rw [show 2 * π * I * (r₁ : ℂ) = (((2 * π * r₁ : ℝ) : ℂ) * I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hwinv_norm : ‖(cexp (2 * π * I * r₁))⁻¹‖ = 1 := by rw [norm_inv, hw_norm, inv_one]
  have hsum_row : Summable fun l : ℕ ↦
      (cexp (2 * π * I * r₁) ^ (l + 1) + (cexp (2 * π * I * r₁))⁻¹ ^ (l + 1)) *
        ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * cexp (2 * π * I * (τ : ℂ)) ^ ((n + 1) * (l + 1)) :=
    ((summable_lambert_row τ hw_norm).add (summable_lambert_row τ hwinv_norm)).congr
      fun l ↦ (add_mul _ _ _).symm
  have ht0 : Tendsto (fun M : ℕ ↦ (π : ℂ) ^ 2 / 3 - 4 * π ^ 2 * ∑ l ∈ Finset.range M,
        (cexp (2 * π * I * r₁) ^ (l + 1) + (cexp (2 * π * I * r₁))⁻¹ ^ (l + 1)) *
          ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * cexp (2 * π * I * (τ : ℂ)) ^ ((n + 1) * (l + 1)))
      atTop (𝓝 ((π : ℂ) ^ 2 / 3 - 4 * π ^ 2 * ∑' l : ℕ,
        (cexp (2 * π * I * r₁) ^ (l + 1) + (cexp (2 * π * I * r₁))⁻¹ ^ (l + 1)) *
          ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * cexp (2 * π * I * (τ : ℂ)) ^ ((n + 1) * (l + 1)))) :=
    (tendsto_const_nhds (x := (π : ℂ) ^ 2 / 3)).sub
      (hsum_row.hasSum.tendsto_sum_nat.const_mul ((4 : ℂ) * (π : ℂ) ^ 2))
  have htend := ht0.congr fun M ↦ (kroneckerEisenstein2Partial_eq r₁ τ M).symm
  have hlim : (π : ℂ) ^ 2 / 3 - 4 * π ^ 2 * ∑' l : ℕ,
        (cexp (2 * π * I * r₁) ^ (l + 1) + (cexp (2 * π * I * r₁))⁻¹ ^ (l + 1)) *
          ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * cexp (2 * π * I * (τ : ℂ)) ^ ((n + 1) * (l + 1)) =
      -2 * π * I *
        (deriv (TauCeti.ModularForm.siegelFunction ![0, r₁]) (τ : ℂ) /
          TauCeti.ModularForm.siegelFunction ![0, r₁] (τ : ℂ)) := by
    rw [logDeriv_siegelFunction_zero_eq hr₁ τ, mul_sub,
      show (-2 * π * I) * (π * I / 6) = π ^ 2 / 3 by
        calc (-2 * π * I) * (π * I / 6) = -(π ^ 2 * Complex.I ^ 2) / 3 := by ring
          _ = π ^ 2 / 3 := by rw [Complex.I_sq]; ring,
      ← mul_assoc, show (-2 * π * I) * (2 * π * I) = 4 * π ^ 2 by
        calc (-2 * π * I) * (2 * π * I) = -(4 * π ^ 2 * Complex.I ^ 2) := by ring
          _ = 4 * π ^ 2 := by rw [Complex.I_sq]; ring]
  rw [hlim] at htend
  exact htend

/-- Weight-2 Kronecker-Eisenstein limit formula at `s = 0` for `r = ![0, a₁ / N]` with
`¬ (N : ℤ) ∣ a₁`. -/
theorem tendsto_kroneckerEisenstein2Partial_logDeriv_div {N : ℕ} [NeZero N] {a₁ : ℤ}
    (hdiv : ¬ (N : ℤ) ∣ a₁) (τ : ℍ) :
    Tendsto (kroneckerEisenstein2Partial ![0, (a₁ : ℝ) / N] τ) atTop
      (𝓝 (-2 * π * I *
        (deriv (TauCeti.ModularForm.siegelFunction ![0, (a₁ : ℝ) / N]) (τ : ℂ) /
          TauCeti.ModularForm.siegelFunction ![0, (a₁ : ℝ) / N] (τ : ℂ)))) := by
  refine tendsto_kroneckerEisenstein2Partial_logDeriv (fun k hk ↦ ?_) τ
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have heq : (a₁ : ℤ) = (N : ℤ) * k := by
    exact_mod_cast (div_eq_iff hN).mp hk |>.trans (mul_comm (k : ℝ) (N : ℝ))
  exact hdiv ⟨k, heq⟩

/-- Weight-2 smoothed Kronecker-Eisenstein limit formula at `s = 0` for `r = ![0, r₁]` with
`c * r₁ ∉ ℤ`. -/
theorem tendsto_smoothedKroneckerEisenstein2Partial_logDeriv {c : ℤ} {r₁ : ℝ}
    (hcr₁ : ∀ k : ℤ, (c : ℝ) * r₁ ≠ (k : ℝ)) (τ : ℍ) :
    Tendsto (smoothedKroneckerEisenstein2Partial c ![0, r₁] τ) atTop
      (𝓝 (-2 * π * I *
        (deriv (smoothedSiegelFunction c ![0, r₁]) (τ : ℂ) /
          smoothedSiegelFunction c ![0, r₁] (τ : ℂ)))) := by
  have hr₁ : ∀ k : ℤ, r₁ ≠ (k : ℝ) := fun k hk ↦ by
    apply hcr₁ (c * k); push_cast; rw [hk]
  have hr : ∀ s : Fin 2 → ℤ, ![0, r₁] ≠ fun i ↦ (s i : ℝ) := fun s hs ↦
    hr₁ (s 1) (by simpa using congrFun hs 1)
  have hcr_vec : c • ![0, r₁] = ![0, (c : ℝ) * r₁] := by
    ext i; fin_cases i <;> simp [zsmul_eq_mul]
  have hcr : ∀ s : Fin 2 → ℤ, c • ![0, r₁] ≠ fun i ↦ (s i : ℝ) := fun s hs ↦
    hcr₁ (s 1) (by have := congrFun hs 1; simpa [hcr_vec] using this)
  have ht1 := (tendsto_kroneckerEisenstein2Partial_logDeriv hr₁ τ).const_mul (c.natAbs ^ 2 : ℂ)
  have ht2 := tendsto_kroneckerEisenstein2Partial_logDeriv hcr₁ τ
  have hsub : Tendsto (smoothedKroneckerEisenstein2Partial c ![0, r₁] τ) atTop
      (𝓝 ((c.natAbs ^ 2 : ℂ) * (-2 * π * I *
          (deriv (TauCeti.ModularForm.siegelFunction ![0, r₁]) (τ : ℂ) /
            TauCeti.ModularForm.siegelFunction ![0, r₁] (τ : ℂ))) -
        (-2 * π * I * (deriv (TauCeti.ModularForm.siegelFunction ![0, (c : ℝ) * r₁]) (τ : ℂ) /
          TauCeti.ModularForm.siegelFunction ![0, (c : ℝ) * r₁] (τ : ℂ))))) :=
    (ht1.sub ht2).congr fun M ↦ by rw [smoothedKroneckerEisenstein2Partial_def, hcr_vec]
  have hd1 : DifferentiableAt ℂ (TauCeti.ModularForm.siegelFunction ![0, r₁]) (τ : ℂ) :=
    (TauCeti.ModularForm.differentiableOn_siegelFunction ![0, r₁]).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
  have hd2 : DifferentiableAt ℂ (TauCeti.ModularForm.siegelFunction ![0, (c : ℝ) * r₁]) (τ : ℂ) :=
    (TauCeti.ModularForm.differentiableOn_siegelFunction ![0, (c : ℝ) * r₁]).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
  have hne1 : TauCeti.ModularForm.siegelFunction ![0, r₁] (τ : ℂ) ≠ 0 :=
    TauCeti.ModularForm.siegelFunction_ne_zero hr τ.im_pos
  have hne2 : TauCeti.ModularForm.siegelFunction ![0, (c : ℝ) * r₁] (τ : ℂ) ≠ 0 :=
    TauCeti.ModularForm.siegelFunction_ne_zero (fun s hs ↦ hcr s (hcr_vec ▸ hs)) τ.im_pos
  have hld : deriv (smoothedSiegelFunction c ![0, r₁]) (τ : ℂ) /
        smoothedSiegelFunction c ![0, r₁] (τ : ℂ) =
      (c.natAbs ^ 2 : ℂ) * (deriv (TauCeti.ModularForm.siegelFunction ![0, r₁]) (τ : ℂ) /
          TauCeti.ModularForm.siegelFunction ![0, r₁] (τ : ℂ)) -
        deriv (TauCeti.ModularForm.siegelFunction ![0, (c : ℝ) * r₁]) (τ : ℂ) /
          TauCeti.ModularForm.siegelFunction ![0, (c : ℝ) * r₁] (τ : ℂ) := by
    have hfun : smoothedSiegelFunction c ![0, r₁] =
        (TauCeti.ModularForm.siegelFunction ![0, r₁] ^ (c.natAbs ^ 2)) /
          TauCeti.ModularForm.siegelFunction ![0, (c : ℝ) * r₁] := by
      ext z; simp [smoothedSiegelFunction_def, hcr_vec]
    have hmdiv := logDeriv_div
      (f := TauCeti.ModularForm.siegelFunction ![0, r₁] ^ (c.natAbs ^ 2))
      (g := TauCeti.ModularForm.siegelFunction ![0, (c : ℝ) * r₁])
      (τ : ℂ) (pow_ne_zero _ hne1) hne2 (hd1.pow _) hd2
    rw [← logDeriv_apply, hfun, hmdiv,
      logDeriv_apply (TauCeti.ModularForm.siegelFunction ![0, (c : ℝ) * r₁]),
      logDeriv_apply (TauCeti.ModularForm.siegelFunction ![0, r₁] ^ (c.natAbs ^ 2)),
      (hd1.hasDerivAt.pow (c.natAbs ^ 2)).deriv]
    have hc0 : c ≠ 0 := fun h ↦ by simpa [h] using hcr₁ 0
    have hc_pos : 1 ≤ c.natAbs ^ 2 := Nat.one_le_pow 2 _ (Int.natAbs_pos.mpr hc0)
    have hk : c.natAbs ^ 2 = (c.natAbs ^ 2 - 1) + 1 := (Nat.sub_add_cancel hc_pos).symm
    set k := c.natAbs ^ 2 - 1
    rw [hk]
    simp only [Pi.pow_apply, pow_succ]
    field_simp [pow_ne_zero _ hne1, hne1]
    rw [← hk]; push_cast; ring
  have hgoal : (c.natAbs ^ 2 : ℂ) * (-2 * π * I *
        (deriv (TauCeti.ModularForm.siegelFunction ![0, r₁]) (τ : ℂ) /
          TauCeti.ModularForm.siegelFunction ![0, r₁] (τ : ℂ))) -
      (-2 * π * I * (deriv (TauCeti.ModularForm.siegelFunction ![0, (c : ℝ) * r₁]) (τ : ℂ) /
          TauCeti.ModularForm.siegelFunction ![0, (c : ℝ) * r₁] (τ : ℂ))) =
      -2 * π * I * (deriv (smoothedSiegelFunction c ![0, r₁]) (τ : ℂ) /
        smoothedSiegelFunction c ![0, r₁] (τ : ℂ)) := by
    rw [hld]; ring
  rwa [hgoal] at hsub

/-! ### Holomorphic-Cauchy and Wirtinger Relation for `-log ‖{}_c g_r(τ)‖` -/

private lemma hasDerivAt_neg_log_norm_comp {γ : ℝ → ℂ} {γ' : ℂ} {t₀ : ℝ}
    (hγ : HasDerivAt γ γ' t₀) (hγ0 : γ t₀ ≠ 0) :
    HasDerivAt (fun t ↦ -Real.log ‖γ t‖) (-(γ' / γ t₀).re) t₀ := by
  have hre : HasDerivAt (fun t ↦ (γ t).re) γ'.re t₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hγ
  have him : HasDerivAt (fun t ↦ (γ t).im) γ'.im t₀ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ hγ
  have hnSq : HasDerivAt (fun t ↦ (γ t).re ^ 2 + (γ t).im ^ 2)
      (2 * (γ t₀).re ^ 1 * γ'.re + 2 * (γ t₀).im ^ 1 * γ'.im) t₀ :=
    (hre.pow 2).add (him.pow 2)
  have hsq_pos : 0 < (γ t₀).re ^ 2 + (γ t₀).im ^ 2 := by
    rw [pow_two, pow_two, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hγ0)
  have hlog_sq := ((Real.hasDerivAt_log hsq_pos.ne').comp t₀ hnSq).const_mul (-(1 / 2 : ℝ))
  dsimp only [Function.comp_def] at hlog_sq
  have hfun : (fun t ↦ -(1 / 2 : ℝ) * Real.log ((γ t).re ^ 2 + (γ t).im ^ 2)) =
      fun t ↦ -Real.log ‖γ t‖ := by
    ext t
    have hsq : (γ t).re ^ 2 + (γ t).im ^ 2 = ‖γ t‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, pow_two, pow_two]
    rw [hsq, Real.log_pow]; norm_num; ring
  have hderiv_eq : -(1 / 2 : ℝ) *
      (((γ t₀).re ^ 2 + (γ t₀).im ^ 2)⁻¹ *
        (2 * (γ t₀).re ^ 1 * γ'.re + 2 * (γ t₀).im ^ 1 * γ'.im)) = -(γ' / γ t₀).re := by
    rw [Complex.div_re, Complex.normSq_apply, ← pow_two, ← pow_two]
    field_simp [hsq_pos.ne']
  rw [hfun, hderiv_eq] at hlog_sq
  exact hlog_sq

/-- Partial `x = Re τ`-derivative of `-log ‖{}_c g_r(τ)‖`. -/
theorem hasDerivAt_neg_log_norm_re_smoothedSiegelFunction {c : ℤ} {r : Fin 2 → ℝ}
    (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ)) (τ : ℍ) :
    HasDerivAt (fun x : ℝ ↦ -Real.log ‖smoothedSiegelFunction c r (x + (τ.im : ℂ) * I)‖)
      (-(deriv (smoothedSiegelFunction c r) (τ : ℂ) / smoothedSiegelFunction c r (τ : ℂ)).re)
      τ.re := by
  have hr : ∀ s : Fin 2 → ℤ, r ≠ fun i ↦ (s i : ℝ) := fun s hs ↦ by
    apply hcr (fun i ↦ c * s i); ext i; simp [hs, Pi.smul_apply, zsmul_eq_mul]
  have hτ_eq : (τ.re : ℂ) + (τ.im : ℂ) * I = (τ : ℂ) := UpperHalfPlane.re_add_im τ
  have hdiff : DifferentiableAt ℂ (smoothedSiegelFunction c r) ((τ.re : ℂ) + (τ.im : ℂ) * I) :=
    hτ_eq.symm ▸ (differentiableOn_smoothedSiegelFunction c hcr).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
  have hne : smoothedSiegelFunction c r ((τ.re : ℂ) + (τ.im : ℂ) * I) ≠ 0 :=
    hτ_eq.symm ▸ smoothedSiegelFunction_ne_zero hr hcr τ.im_pos
  have hφ : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (τ.im : ℂ) * I) 1 τ.re := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := τ.re)).add_const ((τ.im : ℂ) * I)
  have hcomp : HasDerivAt (fun x : ℝ ↦ smoothedSiegelFunction c r (x + (τ.im : ℂ) * I))
      (deriv (smoothedSiegelFunction c r) (τ : ℂ)) τ.re := by
    simpa [Function.comp_def, hτ_eq] using hdiff.hasDerivAt.scomp τ.re hφ
  have h := hasDerivAt_neg_log_norm_comp hcomp hne
  simpa [hτ_eq] using h

/-- Partial `y = Im τ`-derivative of `-log ‖{}_c g_r(τ)‖`. -/
theorem hasDerivAt_neg_log_norm_im_smoothedSiegelFunction {c : ℤ} {r : Fin 2 → ℝ}
    (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ)) (τ : ℍ) :
    HasDerivAt (fun y : ℝ ↦ -Real.log ‖smoothedSiegelFunction c r ((τ.re : ℂ) + y * I)‖)
      ((deriv (smoothedSiegelFunction c r) (τ : ℂ) / smoothedSiegelFunction c r (τ : ℂ)).im)
      τ.im := by
  have hr : ∀ s : Fin 2 → ℤ, r ≠ fun i ↦ (s i : ℝ) := fun s hs ↦ by
    apply hcr (fun i ↦ c * s i); ext i; simp [hs, Pi.smul_apply, zsmul_eq_mul]
  have hτ_eq : (τ.re : ℂ) + (τ.im : ℂ) * I = (τ : ℂ) := UpperHalfPlane.re_add_im τ
  have hdiff : DifferentiableAt ℂ (smoothedSiegelFunction c r) ((τ.re : ℂ) + (τ.im : ℂ) * I) :=
    hτ_eq.symm ▸ (differentiableOn_smoothedSiegelFunction c hcr).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
  have hne : smoothedSiegelFunction c r ((τ.re : ℂ) + (τ.im : ℂ) * I) ≠ 0 :=
    hτ_eq.symm ▸ smoothedSiegelFunction_ne_zero hr hcr τ.im_pos
  have hφ : HasDerivAt (fun y : ℝ ↦ (τ.re : ℂ) + (y : ℂ) * I) I τ.im := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := τ.im)).mul_const I).const_add (τ.re : ℂ)
  have hcomp : HasDerivAt (fun y : ℝ ↦ smoothedSiegelFunction c r ((τ.re : ℂ) + y * I))
      (I * deriv (smoothedSiegelFunction c r) (τ : ℂ)) τ.im := by
    simpa [Function.comp_def, hτ_eq] using hdiff.hasDerivAt.scomp τ.im hφ
  have h := hasDerivAt_neg_log_norm_comp hcomp hne
  have hre : -((I * deriv (smoothedSiegelFunction c r) (τ : ℂ)) /
      smoothedSiegelFunction c r (τ : ℂ)).re =
      (deriv (smoothedSiegelFunction c r) (τ : ℂ) / smoothedSiegelFunction c r (τ : ℂ)).im := by
    rw [mul_div_assoc, Complex.I_mul_re, neg_neg]
  rwa [hτ_eq, hre] at h

/-- Holomorphic-Cauchy Wirtinger relation
`∂_τ (-log ‖{}_c g_r(τ)‖) = -(1 / 2) * ({}_c g_r' / {}_c g_r)`. -/
theorem wirtinger_neg_log_norm_smoothedSiegelFunction {c : ℤ} {r : Fin 2 → ℝ}
    (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ)) (τ : ℍ) :
    (1 / 2 : ℂ) *
        (((deriv (fun x : ℝ ↦ -Real.log ‖smoothedSiegelFunction c r (x + (τ.im : ℂ) * I)‖)
            τ.re : ℝ) : ℂ) -
          I * ((deriv (fun y : ℝ ↦ -Real.log ‖smoothedSiegelFunction c r ((τ.re : ℂ) + y * I)‖)
            τ.im : ℝ) : ℂ)) =
      -(1 / 2 : ℂ) *
        (deriv (smoothedSiegelFunction c r) (τ : ℂ) / smoothedSiegelFunction c r (τ : ℂ)) := by
  rw [(hasDerivAt_neg_log_norm_re_smoothedSiegelFunction hcr τ).deriv,
    (hasDerivAt_neg_log_norm_im_smoothedSiegelFunction hcr τ).deriv]
  set z := deriv (smoothedSiegelFunction c r) (τ : ℂ) / smoothedSiegelFunction c r (τ : ℂ)
  rw [show ((-z.re : ℝ) : ℂ) - I * (z.im : ℂ) = -(z.re + z.im * I) by push_cast; ring,
    Complex.re_add_im]
  ring

/-- Weight-2 smoothed Kronecker-Eisenstein limit at `s = 0` expressed via the Wirtinger derivative
`∂_τ (-log ‖{}_c g_{(0, r₁)}(τ)‖)`. -/
theorem tendsto_smoothedKroneckerEisenstein2Partial_wirtinger {c : ℤ} {r₁ : ℝ}
    (hcr₁ : ∀ k : ℤ, (c : ℝ) * r₁ ≠ (k : ℝ)) (τ : ℍ) :
    Tendsto (smoothedKroneckerEisenstein2Partial c ![0, r₁] τ) atTop
      (𝓝 (4 * π * I * ((1 / 2 : ℂ) *
        (((deriv (fun x : ℝ ↦ -Real.log ‖smoothedSiegelFunction c ![0, r₁] (x + (τ.im : ℂ) * I)‖)
            τ.re : ℝ) : ℂ) -
          I * ((deriv (fun y : ℝ ↦ -Real.log ‖smoothedSiegelFunction c ![0, r₁] ((τ.re : ℂ) +
            y * I)‖)
            τ.im : ℝ) : ℂ))))) := by
  have hcr : ∀ s : Fin 2 → ℤ, c • ![0, r₁] ≠ fun i ↦ (s i : ℝ) := fun s hs ↦
    hcr₁ (s 1) (by simpa [Pi.smul_apply, zsmul_eq_mul] using congrFun hs 1)
  rw [wirtinger_neg_log_norm_smoothedSiegelFunction hcr τ, ← mul_assoc,
    show 4 * π * I * -(1 / 2 : ℂ) = -2 * π * I by ring]
  exact tendsto_smoothedKroneckerEisenstein2Partial_logDeriv hcr₁ τ

/-! ### Non-Vacuity Example -/

example :
    Summable (fun v : Fin 2 → ℤ ↦ if v = 0 then (0 : ℂ) else
      cexp (2 * π * I * ((v 0 : ℂ) * ![0, (1 : ℝ) / 5] 1 - (v 1 : ℂ) * ![0, (1 : ℝ) / 5] 0)) /
        ((‖(v 0 : ℂ) * (UpperHalfPlane.I : ℂ) + (v 1 : ℂ)‖ : ℝ) : ℂ) ^ (2 * (1 + (1 : ℂ)))) ∧
    Summable (fun v : Fin 2 → ℤ ↦ if v = 0 then (0 : ℂ) else
      ((UpperHalfPlane.I.im : ℂ) ^ (1 : ℂ)) *
        cexp (2 * π * I * ((v 0 : ℂ) * ![0, (1 : ℝ) / 5] 1 - (v 1 : ℂ) * ![0, (1 : ℝ) / 5] 0)) /
        (((v 0 : ℂ) * (UpperHalfPlane.I : ℂ) + (v 1 : ℂ)) ^ 2 *
          ((‖(v 0 : ℂ) * (UpperHalfPlane.I : ℂ) + (v 1 : ℂ)‖ : ℝ) : ℂ) ^ (2 * (1 : ℂ)))) ∧
    Tendsto (smoothedKroneckerEisenstein0Partial 7 ![0, (1 : ℝ) / 5] UpperHalfPlane.I) atTop
      (𝓝 ((-Real.log ‖smoothedSiegelFunction 7 ![0,
        (1 : ℝ) / 5] (UpperHalfPlane.I : ℂ)‖ : ℝ) : ℂ)) ∧
    Tendsto (smoothedKroneckerEisenstein2Partial 7 ![0, (1 : ℝ) / 5] UpperHalfPlane.I) atTop
      (𝓝 (-2 * π * I *
        (deriv (smoothedSiegelFunction 7 ![0, (1 : ℝ) / 5]) (UpperHalfPlane.I : ℂ) /
          smoothedSiegelFunction 7 ![0, (1 : ℝ) / 5] (UpperHalfPlane.I : ℂ)))) := by
  have hcr₁ : ∀ k : ℤ, ((7 : ℤ) : ℝ) * ((1 : ℝ) / 5) ≠ (k : ℝ) := fun k hk ↦ by
    have heq : (7 : ℤ) = 5 * k := by exact_mod_cast (by linarith : (7 : ℝ) = 5 * (k : ℝ))
    omega
  have hcr : ∀ s : Fin 2 → ℤ, (7 : ℤ) • ![0, (1 : ℝ) / 5] ≠ fun i ↦ (s i : ℝ) := fun s hs ↦
    hcr₁ (s 1) (by simpa [Pi.smul_apply, zsmul_eq_mul] using congrFun hs 1)
  exact ⟨summable_kroneckerEisenstein0 ![0, (1 : ℝ) / 5] UpperHalfPlane.I (by simp),
    summable_kroneckerEisenstein2 ![0, (1 : ℝ) / 5] UpperHalfPlane.I (by simp),
    tendsto_smoothedKroneckerEisenstein0Partial hcr UpperHalfPlane.I,
    tendsto_smoothedKroneckerEisenstein2Partial_logDeriv hcr₁ UpperHalfPlane.I⟩

end PaperLib.NumberTheory.ModularForms
