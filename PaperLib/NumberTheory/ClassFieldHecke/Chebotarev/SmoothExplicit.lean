/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.HeckeResidues
public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.MellinKernel
public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.SiegelLowerBound
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Smoothed explicit formula and dyadic zero-sum bound

This module combines the Mellin inversion kernels (`MellinKernel`), meromorphic residues
(`HeckeResidues`), and zero-density bounds (`HeckeZeroDensity`) to prove:

* `smoothedExplicitFormula`: the smoothed explicit formula relating
  `∑' A, heckeVonMangoldt ψ A * pairWeight ω₁ ω₂ m₁ m₂ (log (N A))` to
  `1_{ψ = 1} - ∑' ρ, m_ψ(ρ) * pairKernel ω₁ ω₂ m₁ m₂ ρ` via contour shifting across
  `[-1/2, 2] × [t', t]`.
* `tsum_heckeZeroMult_mul_norm_pairKernel_le`: dyadic shell + far-zero upper bound on the zero sum
  `∑'_{ρ ∉ S_exc} m_1(ρ) * ‖pairKernel ω₁ 4 4 m₂ ρ‖`.
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory Metric NumberField NumberField.InfinitePlace
open Set Topology
open scoped ComplexConjugate nonZeroDivisors NumberField

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-! ### 3. Smoothed explicit formula via rectangle contour shift -/

/-- `logConductorHeight ψ t ≤ (1 + |t|) * logConductorHeight ψ 0` for all `t : ℝ`. -/
private theorem logConductorHeight_le_one_add_abs_mul_zero (ψ : PrimitiveRayClassCharacter K)
    (t : ℝ) :
    logConductorHeight ψ t ≤ (1 + |t|) * logConductorHeight ψ 0 := by
  have hlog4_gt : (1 : ℝ) < Real.log 4 := one_lt_log_four
  have hlog_le : Real.log (|t| + 4) ≤ (1 + |t|) * Real.log 4 := by
    have h1 : Real.log (|t| + 4) = Real.log 4 + Real.log (1 + |t| / 4) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      congr 1; ring
    have h2 : Real.log (1 + |t| / 4) ≤ |t| / 4 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + |t| / 4 by positivity)
      linarith
    rw [h1]
    nlinarith [abs_nonneg t]
  have hD_nn : 0 ≤ Real.log (analyticConductor ψ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (analyticConductor_pos ψ))
  have hn_nn : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  rw [logConductorHeight_def, logConductorHeight_def, abs_zero, zero_add]
  nlinarith [abs_nonneg t]

/-- Absolute summability of the zero sum `ρ ↦ m_ψ(ρ) * pairKernel ω₁ ω₂ m₁ m₂ ρ` for `m₁ ≥ 4`. -/
theorem summable_norm_heckeZeroMult_mul_pairKernel (ψ : PrimitiveRayClassCharacter K)
    {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) {m₁ : ℕ} (hm₁ : 4 ≤ m₁) (m₂ : ℕ) :
    Summable (fun ρ : ℂ ↦ ‖(heckeZeroMult ψ ρ : ℂ) * pairKernel ω₁ ω₂ m₁ m₂ ρ‖) := by
  have hdom := (summable_heckeZeroMult_div_one_add_sq ψ 0).mul_left (2 * (2 / ω₁) ^ m₁)
  refine Summable.of_norm_bounded_eventually hdom ?_
  rw [Filter.eventually_cofinite]
  refine (finite_heckeZeroMult_ne_zero_im_le ψ 0 1).subset fun ρ hρ ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le, norm_norm] at hρ ⊢
  by_cases hzm : heckeZeroMult ψ ρ = 0
  · rw [hzm] at hρ; simp at hρ
  · refine ⟨hzm, ?_⟩
    by_contra hgt; push Not at hgt
    rw [sub_zero] at hgt
    have hre := re_mem_Ioo_of_heckeZeroMult_ne_zero ψ hzm
    have hne1 : ρ ≠ 1 := fun h ↦ by simp [h] at hre
    have him_le : |ρ.im| ≤ ‖(1 : ℂ) - ρ‖ := by
      have := Complex.abs_im_le_norm ((1 : ℂ) - ρ); simpa using this
    have hpk := norm_pairKernel_le_near hω₁ hω₂ m₁ m₂ hre.2.le hne1
    have hexp : Real.exp (-((m₁ : ℝ) * ω₁ * (1 - ρ.re))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) ≤ (m₁ : ℝ) * ω₁ by positivity])
    have hdiv : 2 / (ω₁ * ‖(1 : ℂ) - ρ‖) ≤ (2 / ω₁) * |ρ.im|⁻¹ := by
      calc 2 / (ω₁ * ‖(1 : ℂ) - ρ‖) ≤ 2 / (ω₁ * |ρ.im|) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_left him_le hω₁.le)
        _ = (2 / ω₁) * |ρ.im|⁻¹ := by ring
    have him_pow : |ρ.im| ^ 2 ≤ |ρ.im| ^ m₁ := pow_le_pow_right₀ hgt.le (by omega)
    have hinv : (|ρ.im| ^ m₁)⁻¹ ≤ 2 / (1 + (0 - ρ.im) ^ 2) := by
      have h1 : (|ρ.im| ^ m₁)⁻¹ ≤ (|ρ.im| ^ 2)⁻¹ := inv_anti₀ (by positivity) him_pow
      have h2 : (|ρ.im| ^ 2)⁻¹ ≤ 2 / (1 + (0 - ρ.im) ^ 2) := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_abs ρ.im, abs_nonneg ρ.im]
      exact h1.trans h2
    have hbd : ‖(heckeZeroMult ψ ρ : ℂ) * pairKernel ω₁ ω₂ m₁ m₂ ρ‖ ≤
        (2 * (2 / ω₁) ^ m₁) * ((heckeZeroMult ψ ρ : ℝ) / (1 + (0 - ρ.im) ^ 2)) := by
      rw [norm_mul, Complex.norm_natCast]
      have hkern : ‖pairKernel ω₁ ω₂ m₁ m₂ ρ‖ ≤ 2 * (2 / ω₁) ^ m₁ / (1 + (0 - ρ.im) ^ 2) := by
        calc ‖pairKernel ω₁ ω₂ m₁ m₂ ρ‖
            ≤ 1 * ((2 / ω₁) * |ρ.im|⁻¹) ^ m₁ :=
              hpk.trans (mul_le_mul hexp (pow_le_pow_left₀ (by positivity) hdiv m₁)
                (by positivity) zero_le_one)
          _ = (2 / ω₁) ^ m₁ * (|ρ.im| ^ m₁)⁻¹ := by rw [one_mul, mul_pow, inv_pow]
          _ ≤ (2 / ω₁) ^ m₁ * (2 / (1 + (0 - ρ.im) ^ 2)) := by gcongr
          _ = 2 * (2 / ω₁) ^ m₁ / (1 + (0 - ρ.im) ^ 2) := by ring
      calc (heckeZeroMult ψ ρ : ℝ) * ‖pairKernel ω₁ ω₂ m₁ m₂ ρ‖
          ≤ (heckeZeroMult ψ ρ : ℝ) * (2 * (2 / ω₁) ^ m₁ / (1 + (0 - ρ.im) ^ 2)) := by gcongr
        _ = (2 * (2 / ω₁) ^ m₁) * ((heckeZeroMult ψ ρ : ℝ) / (1 + (0 - ρ.im) ^ 2)) := by ring
    exact not_lt_of_ge hbd hρ

/-- Fubini swap on `Re s = 2`: the vertical Mellin integral of `-L'/L(2 + i t, ψ) * pairKernel`
equals the von Mangoldt sum `∑' A, heckeVonMangoldt ψ A * pairWeight (log N A)`. -/
private theorem tsum_heckeVonMangoldt_mul_pairWeight_eq_integral (ψ : PrimitiveRayClassCharacter K)
    {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    (∑' A : (Ideal (𝓞 K))⁰,
      heckeVonMangoldt ψ A *
        (pairWeight ω₁ ω₂ m₁ m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 K)))) : ℂ)) =
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, (-logDeriv (heckeL ψ) ((2 : ℂ) + (t : ℂ) * I)) *
        pairKernel ω₁ ω₂ m₁ m₂ ((2 : ℂ) + (t : ℂ) * I) := by
  set f := ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction
  have habs : idealAbscissaOfAbsConv K f < ((2 : ℝ) : EReal) :=
    idealAbscissaOfAbsConv_lt_re_of_bounded (f := f) (s := (2 : ℂ))
      (fun A ↦ by
        dsimp only [f]
        rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply]
        exact ψ.character.toUnitaryIdealWeight.norm_le_one A) (by simp)
  have hsum_vM := IdealArithmeticFunction.summable_idealTerm_vonMangoldtTransform (f := f)
    (s := (2 : ℂ)) (by simpa using habs)
  have hCount : Countable (Ideal (𝓞 K))⁰ := by
    refine Function.Injective.countable (β := Σ n : ℕ, ↥(normFiber K n))
      (f := fun A ↦ ⟨Ideal.absNorm (A : Ideal (𝓞 K)), ⟨A, (mem_normFiber K).mpr rfl⟩⟩) ?_
    intro A B hAB
    exact congrArg (fun p : Σ n : ℕ, ↥(normFiber K n) ↦ (p.2 : (Ideal (𝓞 K))⁰)) hAB
  let F : (Ideal (𝓞 K))⁰ → ℝ → ℂ := fun A t ↦
    idealTerm K f.vonMangoldtTransform ((2 : ℂ) + (t : ℂ) * I) A *
      pairKernel ω₁ ω₂ m₁ m₂ ((2 : ℂ) + (t : ℂ) * I)
  have hpk_int := integrable_pairKernel_vertical hω₁ hω₂ (m₂ := m₂) hm₁ 2
  have hF_norm : ∀ A t, ‖F A t‖ =
      ‖idealTerm K f.vonMangoldtTransform (2 : ℂ) A‖ *
        ‖pairKernel ω₁ ω₂ m₁ m₂ ((2 : ℂ) + (t : ℂ) * I)‖ := fun A t ↦ by
    dsimp only [F]
    rw [norm_mul, idealTerm_def, idealTerm_def, norm_div, norm_div]
    congr 1
    have hpos : (0 : ℝ) < (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) :=
      Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A)
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp
  have hF_int : ∀ A, Integrable (F A) := fun A ↦ by
    have hcont : Continuous (F A) := by
      dsimp only [F]
      have hne : ((Ideal.absNorm (A : Ideal (𝓞 K)) : ℂ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A).ne'
      have hc1 : Continuous (fun t : ℝ ↦
          idealTerm K f.vonMangoldtTransform ((2 : ℂ) + (t : ℂ) * I) A) := by
        simp only [idealTerm_def]
        refine continuous_const.div ?_ (fun t ↦ by
          rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h ↦ hne h.1)
        exact Continuous.const_cpow
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) (Or.inl hne)
      exact hc1.mul ((differentiable_pairKernel hω₁ hω₂ m₁ m₂).continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
    refine (hpk_int.norm.const_mul ‖idealTerm K f.vonMangoldtTransform (2 : ℂ) A‖).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ (hF_norm A t).le)
  have hF_sum : Summable (fun A : (Ideal (𝓞 K))⁰ ↦ ∫ t : ℝ, ‖F A t‖) := by
    have heq : (fun A : (Ideal (𝓞 K))⁰ ↦ ∫ t : ℝ, ‖F A t‖) =
        fun A ↦ ‖idealTerm K f.vonMangoldtTransform (2 : ℂ) A‖ *
          ∫ t : ℝ, ‖pairKernel ω₁ ω₂ m₁ m₂ ((2 : ℂ) + (t : ℂ) * I)‖ := by
      funext A; simp_rw [hF_norm]; rw [integral_const_mul]
    rw [heq]
    exact hsum_vM.norm.mul_right _
  have hswap : ∫ t : ℝ, ∑' A : (Ideal (𝓞 K))⁰, F A t =
      ∑' A : (Ideal (𝓞 K))⁰, ∫ t : ℝ, F A t := by
    have : Countable (Ideal (𝓞 K))⁰ := hCount
    exact (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
  have hinner_eq : ∀ t : ℝ, ∑' A : (Ideal (𝓞 K))⁰, F A t =
      (-logDeriv (heckeL ψ) ((2 : ℂ) + (t : ℂ) * I)) *
        pairKernel ω₁ ω₂ m₁ m₂ ((2 : ℂ) + (t : ℂ) * I) := fun t ↦ by
    dsimp only [F]
    rw [tsum_mul_right, logDeriv_heckeL_eq_neg_tsum_vonMangoldt ψ (by simp), neg_neg]
  simp_rw [hinner_eq] at hswap
  rw [hswap, ← tsum_mul_left]
  refine tsum_congr fun A ↦ ?_
  have hNA : 1 ≤ Ideal.absNorm (A : Ideal (𝓞 K)) := Ideal.absNorm_pos_of_nonZeroDivisors A
  rw [pairWeight_log_eq_mellin_integral hω₁ hω₂ hm₁ hm₂ 2 hNA]
  have hFA : (fun t : ℝ ↦ F A t) = fun t : ℝ ↦
      heckeVonMangoldt ψ A * (pairKernel ω₁ ω₂ m₁ m₂ (((2 : ℝ) : ℂ) + (t : ℂ) * I) *
        (((Ideal.absNorm (A : Ideal (𝓞 K)) : ℂ) ^ (((2 : ℝ) : ℂ) + (t : ℂ) * I))⁻¹)) := by
    funext t; dsimp only [F, f]; rw [heckeVonMangoldt_def]
    rw [idealTerm_def, div_eq_mul_inv]; push_cast; ring
  rw [hFA, integral_const_mul]; ring

/-- **Smoothed explicit formula for Hecke L-functions**: for any primitive ray class character `ψ`,
`0 < ω₁`, `0 < ω₂`, `4 ≤ m₁`, and `1 ≤ m₂`,
`‖∑' A, Λ_ψ(A) pairWeight(log N A) - (1_{ψ = 1} - ∑' ρ, m_ψ(ρ) pairKernel(ρ))‖ ≤
  4402 * logConductorHeight ψ 0 * (1 + (2 / ω₁)^m₁) * exp (-(m₁ ω₁ + m₂ ω₂))`. -/
theorem smoothedExplicitFormula (ψ : PrimitiveRayClassCharacter K) {ω₁ ω₂ : ℝ}
    (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) {m₁ m₂ : ℕ} (hm₁ : 4 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    ‖(∑' A : (Ideal (𝓞 K))⁰,
        heckeVonMangoldt ψ A *
          (pairWeight ω₁ ω₂ m₁ m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 K)))) : ℂ)) -
      ((@ite ℂ (ψ = 1) (Classical.propDecidable _) 1 0) -
        ∑' ρ : ℂ, (heckeZeroMult ψ ρ : ℂ) * pairKernel ω₁ ω₂ m₁ m₂ ρ)‖ ≤
      4402 * logConductorHeight ψ 0 * (1 + (2 / ω₁) ^ m₁) *
        Real.exp (-((m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₂)) := by
  classical
  set g : ℂ → ℂ := pairKernel ω₁ ω₂ m₁ m₂
  have hg : Differentiable ℂ g := differentiable_pairKernel hω₁ hω₂ m₁ m₂
  set f : ℂ → ℂ := fun s ↦ -logDeriv (heckeL ψ) s * g s
  -- Step 1: Integrability on `Re s = 2` and `Re s = -1/2`.
  have hf2_int : Integrable (fun t : ℝ ↦ f ((2 : ℂ) + (t : ℂ) * I)) := by
    set fn := ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction
    have habs : idealAbscissaOfAbsConv K fn < ((2 : ℝ) : EReal) :=
      idealAbscissaOfAbsConv_lt_re_of_bounded (f := fn) (s := (2 : ℂ))
        (fun A ↦ by
          dsimp only [fn]
          rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply]
          exact ψ.character.toUnitaryIdealWeight.norm_le_one A) (by simp)
    have hsum_vM := IdealArithmeticFunction.summable_idealTerm_vonMangoldtTransform (f := fn)
      (s := (2 : ℂ)) (by simpa using habs)
    set C₂ : ℝ := ∑' A : (Ideal (𝓞 K))⁰, ‖idealTerm K fn.vonMangoldtTransform (2 : ℂ) A‖
    have hcont : Continuous (fun t : ℝ ↦ f ((2 : ℂ) + (t : ℂ) * I)) := by
      refine Continuous.mul ?_ (hg.continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
      refine continuous_iff_continuousAt.mpr fun t ↦ ?_
      have hld := differentiableAt_logDeriv_heckeL ψ (s := (2 : ℂ) + (t : ℂ) * I)
        (by simp; norm_num)
        (fun h ↦ by have := congrArg Complex.re h; simp at this)
        (fun h ↦ by have := congrArg Complex.re h; simp at this)
        (entireHeckeL_ne_zero_of_one_le_re ψ (by simp))
      exact ContinuousAt.comp (f := fun y : ℝ ↦ (2 : ℂ) + (y : ℂ) * I)
        hld.neg.continuousAt
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
    refine ((integrable_pairKernel_vertical hω₁ hω₂ (m₁ := m₁) (m₂ := m₂)
      (by omega : 2 ≤ m₁) 2).norm.const_mul C₂).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [f]
    rw [norm_mul, norm_neg, logDeriv_heckeL_eq_neg_tsum_vonMangoldt ψ (by simp), norm_neg]
    have hle : ‖∑' A : (Ideal (𝓞 K))⁰,
          idealTerm K fn.vonMangoldtTransform ((2 : ℂ) + (t : ℂ) * I) A‖ ≤ C₂ := by
      have hsame : ∀ A : (Ideal (𝓞 K))⁰,
          ‖idealTerm K fn.vonMangoldtTransform ((2 : ℂ) + (t : ℂ) * I) A‖ =
            ‖idealTerm K fn.vonMangoldtTransform (2 : ℂ) A‖ := fun A ↦ by
        rw [idealTerm_def, idealTerm_def, norm_div, norm_div]
        congr 1
        have hpos : (0 : ℝ) < (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) :=
          Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos,
          Complex.norm_cpow_eq_rpow_re_of_pos hpos]
        simp
      have hsum_t : Summable (fun A : (Ideal (𝓞 K))⁰ ↦
          ‖idealTerm K fn.vonMangoldtTransform ((2 : ℂ) + (t : ℂ) * I) A‖) :=
        hsum_vM.norm.congr fun A ↦ (hsame A).symm
      exact (norm_tsum_le_tsum_norm hsum_t).trans_eq (tsum_congr hsame)
    have h2eq : ((2 : ℝ) : ℂ) + (t : ℂ) * I = (2 : ℂ) + (t : ℂ) * I := by norm_cast
    rw [h2eq]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  set E_left : ℝ := 2200 * logConductorHeight ψ 0 *
      Real.exp (-(3 / 2 : ℝ) * ((m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₂)) * (4 + 4 * (2 / ω₁) ^ m₁)
  have hf_neg_bound : ∀ t : ℝ,
      ‖f ((-(1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ E_left * (1 + t ^ 2)⁻¹ := fun t ↦ by
    dsimp only [f, g]
    rw [norm_mul, norm_neg]
    have h1 := (norm_logDeriv_heckeL_neg_half ψ t).trans
      (mul_le_mul_of_nonneg_left (logConductorHeight_le_one_add_abs_mul_zero ψ t) (by norm_num))
    have h2 : ‖pairKernel ω₁ ω₂ m₁ m₂ ((-(1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
        Real.exp (-(3 / 2 : ℝ) * ((m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₂)) *
          (4 + 4 * (2 / ω₁) ^ m₁) * ((1 + t ^ 2) * (1 + |t|))⁻¹ := by
      have hrew : (-(1 / 2 : ℝ) : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hrew]
      exact norm_pairKernel_neg_half_le hω₁ hω₂ (by omega) m₂ t
    have hcancel : (1 + |t|) * ((1 + t ^ 2) * (1 + |t|))⁻¹ = (1 + t ^ 2)⁻¹ := by
      have hpos : (0 : ℝ) < 1 + |t| := by positivity
      rw [mul_inv]; field_simp [hpos.ne']
    calc ‖logDeriv (heckeL ψ) ((-(1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ *
          ‖pairKernel ω₁ ω₂ m₁ m₂ ((-(1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖
        ≤ (2200 * ((1 + |t|) * logConductorHeight ψ 0)) *
            (Real.exp (-(3 / 2 : ℝ) * ((m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₂)) *
              (4 + 4 * (2 / ω₁) ^ m₁) * ((1 + t ^ 2) * (1 + |t|))⁻¹) := by
          have hL0_pos : 0 < logConductorHeight ψ 0 := by linarith [one_lt_logConductorHeight ψ 0]
          exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = E_left * ((1 + |t|) * ((1 + t ^ 2) * (1 + |t|))⁻¹) := by dsimp only [E_left]; ring
      _ = E_left * (1 + t ^ 2)⁻¹ := by rw [hcancel]
  have hf_neg_int : Integrable (fun t : ℝ ↦ f ((-(1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) := by
    have hcont : Continuous (fun t : ℝ ↦ f ((-(1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) := by
      refine Continuous.mul ?_ (hg.continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
      refine continuous_iff_continuousAt.mpr fun t ↦ ?_
      have hld := differentiableAt_logDeriv_heckeL ψ (s := (-(1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)
        (by simp; norm_num)
        (fun h ↦ by have := congrArg Complex.re h; simp at this)
        (fun h ↦ by have := congrArg Complex.re h; simp at this; norm_num at this)
        (entireHeckeL_ne_zero_of_re_nonpos ψ (by simp))
      exact ContinuousAt.comp (f := fun y : ℝ ↦ (-(1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
        hld.neg.continuousAt
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
    exact (integrable_inv_one_add_sq.const_mul E_left).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall hf_neg_bound)
  -- Step 2: Choose zero-avoiding heights `t_hi n ∈ [n+1, n+2]` and `t_lo n ∈ [-(n+2), -(n+1)]`.
  have hhi_ex : ∀ n : ℕ, ∃ t : ℝ, ((n : ℝ) + 1) ≤ t ∧ t ≤ ((n : ℝ) + 1) + 1 ∧
      ∀ σ : ℝ, -(1 / 2 : ℝ) ≤ σ → σ ≤ 3 →
        entireHeckeL ψ ((σ : ℂ) + (t : ℂ) * I) ≠ 0 ∧
        ‖logDeriv (heckeL ψ) ((σ : ℂ) + (t : ℂ) * I)‖ ≤
          2000000 * (logConductorHeight ψ ((n : ℝ) + 1)) ^ 2 := fun n ↦
    exists_im_mem_Icc_norm_logDeriv_heckeL_le ψ (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hlo_ex : ∀ n : ℕ, ∃ t : ℝ, -((n : ℝ) + 2) ≤ t ∧ t ≤ -((n : ℝ) + 2) + 1 ∧
      ∀ σ : ℝ, -(1 / 2 : ℝ) ≤ σ → σ ≤ 3 →
        entireHeckeL ψ ((σ : ℂ) + (t : ℂ) * I) ≠ 0 ∧
        ‖logDeriv (heckeL ψ) ((σ : ℂ) + (t : ℂ) * I)‖ ≤
          2000000 * (logConductorHeight ψ (-((n : ℝ) + 2))) ^ 2 := fun n ↦
    exists_im_mem_Icc_norm_logDeriv_heckeL_le ψ (Or.inr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  choose t_hi hhi_lo hhi_hi hhi_bd using hhi_ex
  choose t_lo hlo_lo hlo_hi hlo_bd using hlo_ex
  -- Step 3: For each `n : ℕ`, apply `classicalResidueTheorem_nullHomologous` on the rectangle.
  let S_in : ℕ → Finset ℂ := fun n ↦
    (heckeZeroFinset ψ 0 ((n : ℝ) + 3)).filter (fun ρ ↦ t_lo n < ρ.im ∧ ρ.im < t_hi n)
  have hrect_id : ∀ n : ℕ,
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ y in (t_lo n)..(t_hi n), f ((2 : ℂ) + (y : ℂ) * I)) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ y in (t_lo n)..(t_hi n),
          f ((-(1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) +
      (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ x in (-(1 / 2 : ℝ))..2, f ((x : ℂ) + (t_lo n : ℂ) * I)) -
      (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ x in (-(1 / 2 : ℝ))..2, f ((x : ℂ) + (t_hi n : ℂ) * I)) =
      (@ite ℂ (ψ = 1) (Classical.propDecidable _) 1 0) + heckeZeroOrderAtZero ψ * g 0 -
        ∑ ρ ∈ S_in n, (heckeZeroMult ψ ρ : ℂ) * g ρ := by
    intro n
    set z : ℂ := (-(1 / 2 : ℝ) : ℂ) + (t_lo n : ℂ) * I
    set w : ℂ := (2 : ℂ) + (t_hi n : ℂ) * I
    have hz_re : z.re = -(1 / 2 : ℝ) := by simp [z]
    have hz_im : z.im = t_lo n := by simp [z]
    have hw_re : w.re = 2 := by simp [w]
    have hw_im : w.im = t_hi n := by simp [w]
    have ht_lo_neg : t_lo n ≤ -1 := by linarith [hlo_hi n, Nat.cast_nonneg (α := ℝ) n]
    have ht_hi_pos : 1 ≤ t_hi n := by linarith [hhi_lo n, Nat.cast_nonneg (α := ℝ) n]
    set U : Set ℂ := Ioo (-1 : ℝ) 3 ×ℂ Ioo (t_lo n - 1 / 2) (t_hi n + 1 / 2)
    have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
    have hrect_sub : Complex.Rectangle z w ⊆ U := by
      intro s hs
      rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
        uIcc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 2), uIcc_of_le (by linarith)] at hs
      exact ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩,
        ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩⟩
    set Z_all : Finset ℂ := heckeZeroFinset ψ 0 ((n : ℝ) + 3)
    set S : Finset ℂ := insert (0 : ℂ) (insert (1 : ℂ) Z_all)
    have h0_not_Z : (0 : ℂ) ∉ Z_all := fun h ↦ by
      have hm := ((mem_heckeZeroFinset ψ 0 _).mp h).1
      exact heckeZeroMult_ne_zero_imp_ne_zero ψ hm rfl
    have h1_not_Z : (1 : ℂ) ∉ Z_all := fun h ↦ by
      have hm := ((mem_heckeZeroFinset ψ 0 _).mp h).1
      have hre := re_mem_Ioo_of_heckeZeroMult_ne_zero ψ hm
      simp at hre
    have hU_diff : DifferentiableOn ℂ f (U \ (↑S : Set ℂ)) := by
      intro s ⟨hsU, hsS⟩
      have hs0 : s ≠ 0 := fun h ↦ hsS (by simp [S, h])
      have hs1 : s ≠ 1 := fun h ↦ hsS (by simp [S, h])
      have hξ : entireHeckeL ψ s ≠ 0 := by
        intro h0
        have hm := (heckeZeroMult_ne_zero_iff ψ s).mpr h0
        have him : |s.im - 0| ≤ (n : ℝ) + 3 := by
          rw [sub_zero, abs_le]
          exact ⟨by linarith [hsU.2.1, hlo_lo n], by linarith [hsU.2.2, hhi_hi n]⟩
        exact hsS (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem ((mem_heckeZeroFinset ψ 0 _).mpr ⟨hm, him⟩))))
      exact ((differentiableAt_logDeriv_heckeL ψ hsU.1.1 hs0 hs1 hξ).neg.mul
        (hg s)).differentiableWithinAt
    have hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s := by
      intro s hs _
      simp only [S, Finset.mem_insert] at hs
      rcases hs with rfl | rfl | hsZ
      · exact (meromorphicAt_and_residue_at_zero ψ hg).1
      · exact (meromorphicAt_and_residue_at_one ψ hg).1
      · exact (meromorphicAt_and_residue_at_nontrivial_zero ψ hg
          ((mem_heckeZeroFinset ψ 0 _).mp hsZ).1).1
    have hfr_avoid : ∀ s ∈ frontier (Complex.Rectangle z w), s ∉ (↑S : Set ℂ) := by
      intro s hs hsS
      have hrect : s ∈ Complex.Rectangle z w := (Complex.isClosed_rectangle z w).frontier_subset hs
      rw [Complex.frontier_rectangle, hz_re, hw_re, hz_im, hw_im,
        uIcc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 2), uIcc_of_le (by linarith)] at hs
      rw [Complex.Rectangle, hz_re, hw_re, hz_im, hw_im,
        uIcc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 2), uIcc_of_le (by linarith)] at hrect
      simp only [Finset.mem_coe, S, Finset.mem_insert] at hsS
      rcases hsS with rfl | rfl | hsZ
      · rcases hs with ⟨_, him⟩ | ⟨hre, _⟩
        · rcases him with him | him <;> simp at him <;> linarith
        · rcases hre with hre | hre <;> simp at hre
      · rcases hs with ⟨_, him⟩ | ⟨hre, _⟩
        · rcases him with him | him <;> simp at him <;> linarith
        · rcases hre with hre | hre <;>
            (simp only [Complex.one_re, Set.mem_singleton_iff] at hre; norm_num at hre)
      · have hm := ((mem_heckeZeroFinset ψ 0 _).mp hsZ).1
        have hre_s := re_mem_Ioo_of_heckeZeroMult_ne_zero ψ hm
        have hξ0 : entireHeckeL ψ s = 0 := (heckeZeroMult_ne_zero_iff ψ s).mp hm
        rcases hs with ⟨hre, him⟩ | ⟨hre, _⟩
        · rcases him with him | him
          · have hseq : s = (s.re : ℂ) + (t_lo n : ℂ) * I := by
              apply Complex.ext <;> simp [him]
            rw [hseq] at hξ0
            exact (hlo_bd n s.re hre.1 (by linarith [hre.2])).1 hξ0
          · rw [Set.mem_singleton_iff] at him
            have hseq : s = (s.re : ℂ) + (t_hi n : ℂ) * I := by
              apply Complex.ext <;> simp [him]
            rw [hseq] at hξ0
            exact (hhi_bd n s.re hre.1 (by linarith [hre.2])).1 hξ0
        · rcases hre with hre | hre
          · linarith
          · rw [Set.mem_singleton_iff] at hre; linarith
    have hoff : ∀ t ∈ uIcc (0 : ℝ) 4, Complex.rectBoundary z w t ∉ (↑S : Set ℂ) :=
      fun t _ ↦ hfr_avoid _ (Complex.rectBoundary_mem_frontier t)
    have hcont_fr : ContinuousOn f (frontier (Complex.Rectangle z w)) :=
      (hU_diff.mono fun s hs ↦
        ⟨hrect_sub ((Complex.isClosed_rectangle z w).frontier_subset hs),
          hfr_avoid s hs⟩).continuousOn
    have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hU_diff hmero
      (Complex.isPiecewiseC1On_rectBoundary z w)
      (fun t _ ↦ hrect_sub (Complex.rectBoundary_mem_rectangle t))
      (by simp) hoff (TauCeti.Contour.isNullHomologous_rectBoundary hrect_sub)
    rw [Complex.integral_rectBoundary hcont_fr, hz_re, hw_re, hz_im, hw_im] at hres
    -- Evaluate the residue sum over `S`.
    have hwin0 : TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 0 = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one
        ⟨⟨by simp [hz_re], by simp [hw_re]⟩, ⟨by simp [hz_im]; linarith, by simp [hw_im]; linarith⟩⟩
    have hwin1 : TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 1 = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one
        ⟨⟨by simp [hz_re]; norm_num, by simp [hw_re]⟩,
         ⟨by simp [hz_im]; linarith, by simp [hw_im]; linarith⟩⟩
    have hsum_Z : ∑ ρ ∈ Z_all,
          TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 ρ *
            TauCeti.Contour.residue f ρ =
        -∑ ρ ∈ S_in n, (heckeZeroMult ψ ρ : ℂ) * g ρ := by
      rw [← Finset.sum_neg_distrib]
      have hfilt : ∑ ρ ∈ Z_all,
            TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 ρ *
              TauCeti.Contour.residue f ρ =
          ∑ ρ ∈ S_in n,
            TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 ρ *
              TauCeti.Contour.residue f ρ := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun ρ hρZ hρnot ↦ ?_
        have hnot_rect : ρ ∉ Complex.Rectangle z w := by
          intro hmem
          have hnot_fr : ρ ∉ frontier (Complex.Rectangle z w) := fun hfr ↦
            hfr_avoid ρ hfr (by simp [S, hρZ])
          have hint : ρ ∈ interior (Complex.Rectangle z w) := by
            have := closure_sdiff_frontier (s := Complex.Rectangle z w)
            rw [(Complex.isClosed_rectangle z w).closure_eq] at this
            rw [← this]; exact ⟨hmem, hnot_fr⟩
          rw [Complex.interior_rectangle (by linarith [hz_re, hw_re]) (by linarith [hz_im, hw_im]),
            hz_im, hw_im] at hint
          exact hρnot (Finset.mem_filter.mpr ⟨hρZ, hint.2⟩)
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hnot_rect, zero_mul]
      rw [hfilt]
      refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
      obtain ⟨hρZ, hlo_ρ, hhi_ρ⟩ := Finset.mem_filter.mp hρ
      have hm := ((mem_heckeZeroFinset ψ 0 _).mp hρZ).1
      have hre_ρ := re_mem_Ioo_of_heckeZeroMult_ne_zero ψ hm
      have hwin_ρ : TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 ρ = 1 :=
        TauCeti.Contour.windingNumber_rectBoundary_eq_one
          ⟨⟨by linarith [hz_re], by linarith [hw_re]⟩, ⟨by linarith [hz_im], by linarith [hw_im]⟩⟩
      rw [hwin_ρ, one_mul, (meromorphicAt_and_residue_at_nontrivial_zero ψ hg hm).2, neg_mul]
    have hsum_S : ∑ s ∈ S,
          TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 s *
            TauCeti.Contour.residue f s =
        (@ite ℂ (ψ = 1) (Classical.propDecidable _) 1 0) + heckeZeroOrderAtZero ψ * g 0 -
          ∑ ρ ∈ S_in n, (heckeZeroMult ψ ρ : ℂ) * g ρ := by
      have h0not : (0 : ℂ) ∉ insert (1 : ℂ) Z_all := by
        simp [zero_ne_one, h0_not_Z]
      rw [show S = insert (0 : ℂ) (insert (1 : ℂ) Z_all) from rfl,
        Finset.sum_insert h0not, Finset.sum_insert h1_not_Z,
        hwin0, hwin1, one_mul, one_mul,
        (meromorphicAt_and_residue_at_zero ψ hg).2,
        (meromorphicAt_and_residue_at_one ψ hg).2, hsum_Z]
      have hg1 : g 1 = 1 := pairKernel_one ω₁ ω₂ m₁ m₂
      rw [hg1]; ring
    rw [hsum_S] at hres
    have h2piI_ne : 2 * (Real.pi : ℂ) * I ≠ 0 := by
      exact mul_ne_zero
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have hdiv := congrArg ((2 * (Real.pi : ℂ) * I)⁻¹ * ·) hres
    rw [← mul_assoc, inv_mul_cancel₀ h2piI_ne, one_mul] at hdiv
    rw [← hdiv]
    have hcast2 : ((2 : ℝ) : ℂ) = 2 := by norm_cast
    have hcastm : ((-(1 / 2 : ℝ) : ℝ) : ℂ) = (-(1 / 2 : ℝ) : ℂ) := by norm_cast
    have hsmulI : ∀ c : ℂ, I • c = I * c := fun _ ↦ rfl
    simp only [hcast2, hcastm, hsmulI]
    have hIcancel : (2 * (Real.pi : ℂ) * I)⁻¹ * I = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, I_ne_zero]
    calc ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ y in t_lo n..t_hi n, f (2 + (y : ℂ) * I)) -
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            (∫ y in t_lo n..t_hi n, f ((-(1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) +
          (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ x in (-(1 / 2 : ℝ))..2, f ((x : ℂ) + (t_lo n : ℂ) * I)) -
          (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ x in (-(1 / 2 : ℝ))..2, f ((x : ℂ) + (t_hi n : ℂ) * I))
        = (2 * (Real.pi : ℂ) * I)⁻¹ *
            ((∫ x in (-(1 / 2 : ℝ))..2, f ((x : ℂ) + (t_lo n : ℂ) * I)) -
              (∫ x in (-(1 / 2 : ℝ))..2, f ((x : ℂ) + (t_hi n : ℂ) * I)) +
              I * (∫ y in t_lo n..t_hi n, f (2 + (y : ℂ) * I)) -
              I * (∫ y in t_lo n..t_hi n, f ((-(1 / 2 : ℝ) : ℂ) + (y : ℂ) * I))) := by
          rw [← hIcancel]; ring
      _ = _ := rfl
  -- Step 4: Send `n → ∞`.
  have hlo_bot : Tendsto t_lo atTop atBot :=
    tendsto_atBot_mono hlo_hi
      ((tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).atBot_add tendsto_const_nhds)
  have hhi_top : Tendsto t_hi atTop atTop :=
    tendsto_atTop_mono hhi_lo (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim_right : Tendsto (fun n ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ y in t_lo n..t_hi n, f ((2 : ℂ) + (y : ℂ) * I)) atTop
      (𝓝 (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ y : ℝ, f ((2 : ℂ) + (y : ℂ) * I))) :=
    (intervalIntegral_tendsto_integral hf2_int hlo_bot hhi_top).const_mul _
  have hlim_left : Tendsto (fun n ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ y in t_lo n..t_hi n, f ((-(1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) atTop
      (𝓝 (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ y : ℝ, f ((-(1 / 2 : ℝ) : ℂ) + (y : ℂ) * I))) :=
    (intervalIntegral_tendsto_integral hf_neg_int hlo_bot hhi_top).const_mul _
  set C_K : ℝ := (2 * Real.exp (2 * ω₁) / ω₁) ^ m₁ * Real.exp (2 * (m₂ : ℝ) * ω₂)
  have hlim_horiz_hi : Tendsto (fun n ↦ (2 * (Real.pi : ℂ) * I)⁻¹ *
      ∫ x in (-(1 / 2 : ℝ))..2, f ((x : ℂ) + (t_hi n : ℂ) * I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ n : ℕ, ‖(2 * (Real.pi : ℂ) * I)⁻¹ *
          ∫ x in (-(1 / 2 : ℝ))..2, f ((x : ℂ) + (t_hi n : ℂ) * I)‖ ≤
        (5000000 * (logConductorHeight ψ 0) ^ 2 * C_K * 4) * (((n : ℝ) + 1) ^ 2)⁻¹ := fun n ↦ by
      have ht_pos : (n : ℝ) + 1 ≤ |t_hi n| := by
        rw [abs_of_pos (by linarith [hhi_lo n, Nat.cast_nonneg (α := ℝ) n])]; exact hhi_lo n
      have hL_le : logConductorHeight ψ ((n : ℝ) + 1) ≤
          2 * ((n : ℝ) + 1) * logConductorHeight ψ 0 := by
        have h := logConductorHeight_le_one_add_abs_mul_zero ψ ((n : ℝ) + 1)
        rw [abs_of_pos (by positivity)] at h
        have hL0 := one_lt_logConductorHeight ψ 0
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hseg : ‖∫ x in (-(1 / 2 : ℝ))..2, f ((x : ℂ) + (t_hi n : ℂ) * I)‖ ≤
          (2000000 * (2 * ((n : ℝ) + 1) * logConductorHeight ψ 0) ^ 2 *
            (C_K / ((n : ℝ) + 1) ^ 4)) * |2 - (-(1 / 2 : ℝ))| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
        rw [uIoc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 2)] at hx
        dsimp only [f, g]
        rw [norm_mul, norm_neg]
        have h1 : ‖logDeriv (heckeL ψ) ((x : ℂ) + (t_hi n : ℂ) * I)‖ ≤
            2000000 * (2 * ((n : ℝ) + 1) * logConductorHeight ψ 0) ^ 2 := by
          have h0 := (hhi_bd n x hx.1.le (by linarith [hx.2])).2
          have hL_nn : 0 ≤ logConductorHeight ψ ((n : ℝ) + 1) :=
            by linarith [one_lt_logConductorHeight ψ ((n : ℝ) + 1)]
          exact h0.trans (by gcongr)
        have h2 : ‖pairKernel ω₁ ω₂ m₁ m₂ ((x : ℂ) + (t_hi n : ℂ) * I)‖ ≤
            C_K / ((n : ℝ) + 1) ^ 4 := by
          have htne : ((x : ℂ) + (t_hi n : ℂ) * I).im ≠ 0 := by
            simp; linarith [hhi_lo n, Nat.cast_nonneg (α := ℝ) n]
          have h0 := norm_pairKernel_le_horiz hω₁ hω₂ m₁ m₂ (s := (x : ℂ) + (t_hi n : ℂ) * I)
            (by simpa using hx.2) htne
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
            Complex.I_im, mul_zero, mul_one, add_zero, zero_add] at h0
          have hpow : ((n : ℝ) + 1) ^ 4 ≤ |t_hi n| ^ m₁ := by
            calc ((n : ℝ) + 1) ^ 4 ≤ ((n : ℝ) + 1) ^ m₁ :=
                  pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hm₁
              _ ≤ |t_hi n| ^ m₁ := pow_le_pow_left₀ (by positivity) ht_pos m₁
          exact h0.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow)
        exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
      have h2pi_inv : (2 * Real.pi)⁻¹ ≤ 1 := by
        have := inv_anti₀ zero_lt_one (show (1 : ℝ) ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
        simpa using this
      calc (2 * Real.pi)⁻¹ * ‖∫ x in (-(1 / 2 : ℝ))..2, f ((x : ℂ) + (t_hi n : ℂ) * I)‖
          ≤ 1 * ((2000000 * (2 * ((n : ℝ) + 1) * logConductorHeight ψ 0) ^ 2 *
              (C_K / ((n : ℝ) + 1) ^ 4)) * |2 - (-(1 / 2 : ℝ))|) :=
            mul_le_mul h2pi_inv hseg (norm_nonneg _) zero_le_one
        _ = (5000000 * (logConductorHeight ψ 0) ^ 2 * C_K * 4) * (((n : ℝ) + 1) ^ 2)⁻¹ := by
            rw [show |2 - (-(1 / 2 : ℝ))| = (5 / 2 : ℝ) by norm_num]
            field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
            ring
    have h0 : Tendsto (fun n : ℕ ↦ (5000000 * (logConductorHeight ψ 0) ^ 2 * C_K * 4) *
        (((n : ℝ) + 1) ^ 2)⁻¹) atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 (0 ^ 2)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.pow 2
      simpa [one_div, inv_pow] using ht.const_mul (5000000 * (logConductorHeight ψ 0) ^ 2 * C_K * 4)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd h0
  have hlim_horiz_lo : Tendsto (fun n ↦ (2 * (Real.pi : ℂ) * I)⁻¹ *
      ∫ x in (-(1 / 2 : ℝ))..2, f ((x : ℂ) + (t_lo n : ℂ) * I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ n : ℕ, ‖(2 * (Real.pi : ℂ) * I)⁻¹ *
          ∫ x in (-(1 / 2 : ℝ))..2, f ((x : ℂ) + (t_lo n : ℂ) * I)‖ ≤
        (5000000 * (logConductorHeight ψ 0) ^ 2 * C_K * 9) * (((n : ℝ) + 1) ^ 2)⁻¹ := fun n ↦ by
      have ht_pos : (n : ℝ) + 1 ≤ |t_lo n| := by
        rw [abs_of_neg (by linarith [hlo_hi n, Nat.cast_nonneg (α := ℝ) n])]; linarith [hlo_hi n]
      have hL_le : logConductorHeight ψ (-((n : ℝ) + 2)) ≤
          3 * ((n : ℝ) + 1) * logConductorHeight ψ 0 := by
        rw [logConductorHeight_neg]
        have h := logConductorHeight_le_one_add_abs_mul_zero ψ ((n : ℝ) + 2)
        rw [abs_of_pos (by positivity)] at h
        have hL0 := one_lt_logConductorHeight ψ 0
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hseg : ‖∫ x in (-(1 / 2 : ℝ))..2, f ((x : ℂ) + (t_lo n : ℂ) * I)‖ ≤
          (2000000 * (3 * ((n : ℝ) + 1) * logConductorHeight ψ 0) ^ 2 *
            (C_K / ((n : ℝ) + 1) ^ 4)) * |2 - (-(1 / 2 : ℝ))| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
        rw [uIoc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 2)] at hx
        dsimp only [f, g]
        rw [norm_mul, norm_neg]
        have h1 : ‖logDeriv (heckeL ψ) ((x : ℂ) + (t_lo n : ℂ) * I)‖ ≤
            2000000 * (3 * ((n : ℝ) + 1) * logConductorHeight ψ 0) ^ 2 := by
          have h0 := (hlo_bd n x hx.1.le (by linarith [hx.2])).2
          have hL_nn : 0 ≤ logConductorHeight ψ (-((n : ℝ) + 2)) :=
            by linarith [one_lt_logConductorHeight ψ (-((n : ℝ) + 2))]
          exact h0.trans (by gcongr)
        have h2 : ‖pairKernel ω₁ ω₂ m₁ m₂ ((x : ℂ) + (t_lo n : ℂ) * I)‖ ≤
            C_K / ((n : ℝ) + 1) ^ 4 := by
          have htne : ((x : ℂ) + (t_lo n : ℂ) * I).im ≠ 0 := by
            simp; linarith [hlo_hi n, Nat.cast_nonneg (α := ℝ) n]
          have h0 := norm_pairKernel_le_horiz hω₁ hω₂ m₁ m₂ (s := (x : ℂ) + (t_lo n : ℂ) * I)
            (by simpa using hx.2) htne
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
            Complex.I_im, mul_zero, mul_one, add_zero, zero_add] at h0
          have hpow : ((n : ℝ) + 1) ^ 4 ≤ |t_lo n| ^ m₁ := by
            calc ((n : ℝ) + 1) ^ 4 ≤ ((n : ℝ) + 1) ^ m₁ :=
                  pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hm₁
              _ ≤ |t_lo n| ^ m₁ := pow_le_pow_left₀ (by positivity) ht_pos m₁
          exact h0.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow)
        exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
      have h2pi_inv : (2 * Real.pi)⁻¹ ≤ 1 := by
        have := inv_anti₀ zero_lt_one (show (1 : ℝ) ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
        simpa using this
      calc (2 * Real.pi)⁻¹ * ‖∫ x in (-(1 / 2 : ℝ))..2, f ((x : ℂ) + (t_lo n : ℂ) * I)‖
          ≤ 1 * ((2000000 * (3 * ((n : ℝ) + 1) * logConductorHeight ψ 0) ^ 2 *
              (C_K / ((n : ℝ) + 1) ^ 4)) * |2 - (-(1 / 2 : ℝ))|) :=
            mul_le_mul h2pi_inv hseg (norm_nonneg _) zero_le_one
        _ = (5000000 * (logConductorHeight ψ 0) ^ 2 * C_K * 9) * (((n : ℝ) + 1) ^ 2)⁻¹ := by
            rw [show |2 - (-(1 / 2 : ℝ))| = (5 / 2 : ℝ) by norm_num]
            field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
            ring
    have h0 : Tendsto (fun n : ℕ ↦ (5000000 * (logConductorHeight ψ 0) ^ 2 * C_K * 9) *
        (((n : ℝ) + 1) ^ 2)⁻¹) atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 (0 ^ 2)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.pow 2
      simpa [one_div, inv_pow] using ht.const_mul (5000000 * (logConductorHeight ψ 0) ^ 2 * C_K * 9)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd h0
  have hsum_zero := summable_norm_heckeZeroMult_mul_pairKernel ψ hω₁ hω₂ hm₁ m₂
  have hlim_zeros : Tendsto (fun n ↦ ∑ ρ ∈ S_in n, (heckeZeroMult ψ ρ : ℂ) * g ρ) atTop
      (𝓝 (∑' ρ : ℂ, (heckeZeroMult ψ ρ : ℂ) * g ρ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨F, hF⟩ := (Metric.tendsto_atTop.mp hsum_zero.of_norm.hasSum) ε hε
    let F_nz : Finset ℂ := F.filter (fun ρ ↦ heckeZeroMult ψ ρ ≠ 0)
    have hM_ex : ∃ N : ℕ, ∀ ρ ∈ F_nz, |ρ.im| < (N : ℝ) + 1 := by
      rcases F_nz.eq_empty_or_nonempty with hempty | hne
      · exact ⟨0, by simp [hempty]⟩
      · obtain ⟨ρm, hρm, hmax⟩ := Finset.exists_max_image F_nz (fun ρ ↦ |ρ.im|) hne
        refine ⟨Nat.ceil |ρm.im|, fun ρ hρ ↦ ?_⟩
        have h1 := hmax ρ hρ
        have h2 := Nat.le_ceil |ρm.im|
        linarith
    obtain ⟨N, hN⟩ := hM_ex
    refine ⟨N, fun n hn ↦ ?_⟩
    have hsub : F_nz ⊆ S_in n := fun ρ hρ ↦ by
      obtain ⟨_, hm⟩ := Finset.mem_filter.mp hρ
      have him := hN ρ hρ
      have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      refine Finset.mem_filter.mpr ⟨(mem_heckeZeroFinset ψ 0 _).mpr ⟨hm, by
        rw [sub_zero]; linarith⟩, ?_, ?_⟩
      · have := hlo_hi n; have := abs_lt.mp him; linarith
      · have := hhi_lo n; have := abs_lt.mp him; linarith
    have heq_sub : ∑ ρ ∈ S_in n, (heckeZeroMult ψ ρ : ℂ) * g ρ =
        ∑ ρ ∈ S_in n ∪ F, (heckeZeroMult ψ ρ : ℂ) * g ρ := by
      refine Finset.sum_subset Finset.subset_union_left fun ρ hρU hρnot ↦ ?_
      have hρF : ρ ∈ F := (Finset.mem_union.mp hρU).resolve_left hρnot
      have hm0 : heckeZeroMult ψ ρ = 0 := by
        by_contra hne; exact hρnot (hsub (Finset.mem_filter.mpr ⟨hρF, hne⟩))
      rw [hm0]; simp
    rw [heq_sub]
    exact hF (S_in n ∪ F) Finset.subset_union_right
  have hlim_lhs := ((hlim_right.sub hlim_left).add hlim_horiz_lo).sub hlim_horiz_hi
  have hlim_rhs := (tendsto_const_nhds (x :=
    (@ite ℂ (ψ = 1) (Classical.propDecidable _) 1 0) + heckeZeroOrderAtZero ψ * g 0)).sub hlim_zeros
  have hlim_eq : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ y : ℝ, f ((2 : ℂ) + (y : ℂ) * I)) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ y : ℝ, f ((-(1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) =
      (@ite ℂ (ψ = 1) (Classical.propDecidable _) 1 0) + heckeZeroOrderAtZero ψ * g 0 -
        ∑' ρ : ℂ, (heckeZeroMult ψ ρ : ℂ) * g ρ := by
    have heq := tendsto_nhds_unique (hlim_lhs.congr hrect_id) hlim_rhs
    simpa using heq
  -- Step 5: Combine Fubini swap on `Re s = 2` with the bounds on `s = 0` and `Re s = -1/2`.
  have hdiff_eq : (∑' A : (Ideal (𝓞 K))⁰,
        heckeVonMangoldt ψ A *
          (pairWeight ω₁ ω₂ m₁ m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 K)))) : ℂ)) -
      ((@ite ℂ (ψ = 1) (Classical.propDecidable _) 1 0) -
        ∑' ρ : ℂ, (heckeZeroMult ψ ρ : ℂ) * g ρ) =
      heckeZeroOrderAtZero ψ * g 0 +
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ y : ℝ, f ((-(1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    rw [tsum_heckeVonMangoldt_mul_pairWeight_eq_integral ψ hω₁ hω₂ (by omega) hm₂]
    linear_combination hlim_eq
  rw [hdiff_eq]
  have h0_bd : ‖heckeZeroOrderAtZero ψ * g 0‖ ≤
      2 * logConductorHeight ψ 0 * Real.exp (-((m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₂)) := by
    rw [norm_mul]
    have h1 := norm_heckeZeroOrderAtZero_le ψ
    have h2 : (Module.finrank ℚ K : ℝ) + 1 ≤ 2 * logConductorHeight ψ 0 := by
      have hL0 := one_lt_logConductorHeight ψ 0
      have hD : 0 ≤ Real.log (analyticConductor ψ) :=
        Real.log_nonneg (Nat.one_le_cast.mpr (analyticConductor_pos ψ))
      have hlog4 : 1 < Real.log 4 := one_lt_log_four
      have hn : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
      have hn_le : (Module.finrank ℚ K : ℝ) ≤ logConductorHeight ψ 0 := by
        rw [logConductorHeight_def, abs_zero, zero_add]; nlinarith
      linarith
    have hg0 : ‖g 0‖ ≤ Real.exp (-((m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₂)) := by
      have h := norm_pairKernel_le_exp hω₁ hω₂ m₁ m₂ (s := 0) (by simp)
      simpa [g] using h
    exact mul_le_mul (h1.trans h2) hg0 (norm_nonneg _) (by linarith [one_lt_logConductorHeight ψ 0])
  have hleft_bd : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ y : ℝ, f ((-(1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      4400 * logConductorHeight ψ 0 * (1 + (2 / ω₁) ^ m₁) *
        Real.exp (-((m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₂)) := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hint_le : ‖∫ y : ℝ, f ((-(1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ E_left * Real.pi := by
      calc ‖∫ y : ℝ, f ((-(1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖
          ≤ ∫ y : ℝ, ‖f ((-(1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y : ℝ, E_left * (1 + y ^ 2)⁻¹ :=
            integral_mono hf_neg_int.norm (integrable_inv_one_add_sq.const_mul E_left) hf_neg_bound
        _ = E_left * ∫ y : ℝ, (1 + y ^ 2)⁻¹ := integral_const_mul _ _
        _ = E_left * Real.pi := by rw [integral_univ_inv_one_add_sq]
    have hexp_le : Real.exp (-(3 / 2 : ℝ) * ((m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₂)) ≤
        Real.exp (-((m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₂)) :=
      Real.exp_le_exp.mpr (by
        have hpos : (0 : ℝ) ≤ (m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₂ := by positivity
        nlinarith)
    calc (2 * Real.pi)⁻¹ * ‖∫ y : ℝ, f ((-(1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖
        ≤ (2 * Real.pi)⁻¹ * (E_left * Real.pi) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = E_left / 2 := by field_simp [Real.pi_ne_zero]
      _ = 4400 * logConductorHeight ψ 0 * (1 + (2 / ω₁) ^ m₁) *
            Real.exp (-(3 / 2 : ℝ) * ((m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₂)) := by
          dsimp only [E_left]; ring
      _ ≤ 4400 * logConductorHeight ψ 0 * (1 + (2 / ω₁) ^ m₁) *
            Real.exp (-((m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₂)) :=
          mul_le_mul_of_nonneg_left hexp_le
            (by have := one_lt_logConductorHeight ψ 0; positivity)
  have h1pow : 1 ≤ 1 + (2 / ω₁) ^ m₁ := by linarith [show (0 : ℝ) ≤ (2 / ω₁) ^ m₁ by positivity]
  have h0_bd' : ‖heckeZeroOrderAtZero ψ * g 0‖ ≤
      2 * logConductorHeight ψ 0 * (1 + (2 / ω₁) ^ m₁) *
        Real.exp (-((m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₂)) := by
    refine h0_bd.trans ?_
    have : 0 ≤ 2 * logConductorHeight ψ 0 * Real.exp (-((m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₂)) := by
      have := one_lt_logConductorHeight ψ 0; positivity
    nlinarith
  exact (norm_add_le _ _).trans (by linarith)

/-! ### 4. Dyadic shell and far-zero bound for the zero sum of `ζ_K` -/

/-- **Near + far zero-sum bound for `ζ_K`**: if `1116 * L₀ ≤ ω₁` and every zero `ρ ∉ S_exc` in
`‖1 - ρ‖ ≤ 2` satisfies `δ ≤ 1 - ρ.re`, then
`∑'_{ρ ∉ S_exc} m_1(ρ) * ‖pairKernel ω₁ 4 4 m₂ ρ‖ ≤
  12 * exp (-4 * ω₁ * δ) + (1200 * L₀ / ω₁^4) * (1 / 4)^m₂`. -/
theorem tsum_heckeZeroMult_mul_norm_pairKernel_le {ω₁ : ℝ} (m₂ : ℕ) {δ : ℝ}
    (hω₁ : 1116 * logConductorHeight (1 : PrimitiveRayClassCharacter K) 0 ≤ ω₁)
    (S_exc : Finset ℂ)
    (hgap : ∀ ρ : ℂ, heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ ≠ 0 →
      ρ ∉ S_exc → ‖(1 : ℂ) - ρ‖ ≤ 2 → δ ≤ 1 - ρ.re) :
    ∑' ρ : ((S_exc : Set ℂ)ᶜ : Set ℂ),
        (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℝ) *
          ‖pairKernel ω₁ 4 4 m₂ ρ.1‖ ≤
      12 * Real.exp (-4 * ω₁ * δ) +
        (1200 * logConductorHeight (1 : PrimitiveRayClassCharacter K) 0 / ω₁ ^ 4) *
          (1 / 4 : ℝ) ^ m₂ := by
  classical
  set L₀ : ℝ := logConductorHeight (1 : PrimitiveRayClassCharacter K) 0
  have hL₀_gt : 1 < L₀ := one_lt_logConductorHeight _ 0
  have hω₁_pos : 0 < ω₁ := by linarith
  have hω₁_ge2 : 2 ≤ ω₁ := by linarith
  let term : ℂ → ℝ := fun ρ ↦
    (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) * ‖pairKernel ω₁ 4 4 m₂ ρ‖
  have hterm_sum : Summable term := by
    have h := summable_norm_heckeZeroMult_mul_pairKernel (1 : PrimitiveRayClassCharacter K)
      hω₁_pos (by norm_num : (0 : ℝ) < 4) le_rfl m₂
    exact h.congr fun ρ ↦ by rw [norm_mul, Complex.norm_natCast]
  set B₂ : Finset ℂ := heckeZeroBall (1 : PrimitiveRayClassCharacter K) 0 2
  have hmem_B₂ : ∀ ρ : ℂ, ρ ∈ B₂ ↔
      heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ ≠ 0 ∧ ‖(1 : ℂ) - ρ‖ ≤ 2 := fun ρ ↦ by
    simp [B₂, mem_heckeZeroBall]
  -- Split `S_excᶜ` into `(B₂ \ S_exc)` and `(B₂ ∪ S_exc)ᶜ`.
  have hsplit_all : ∑' ρ : ((S_exc : Set ℂ)ᶜ : Set ℂ), term ρ.1 =
      (∑ ρ ∈ B₂ \ S_exc, term ρ) +
        ∑' ρ : (((B₂ ∪ S_exc : Finset ℂ) : Set ℂ)ᶜ : Set ℂ), term ρ.1 := by
    have hsp1 := hterm_sum.sum_add_tsum_compl (s := S_exc)
    have hsp2 := hterm_sum.sum_add_tsum_compl (s := B₂ ∪ S_exc)
    have hunion : ∑ ρ ∈ B₂ ∪ S_exc, term ρ = (∑ ρ ∈ S_exc, term ρ) + ∑ ρ ∈ B₂ \ S_exc, term ρ := by
      have hdisj : Disjoint S_exc (B₂ \ S_exc) := Finset.disjoint_sdiff
      rw [← Finset.sum_union hdisj, Finset.union_sdiff_self_eq_union, Finset.union_comm]
    linarith
  -- Part 1: Far zeros `(B₂ ∪ S_exc)ᶜ`.
  have hfar : ∑' ρ : (((B₂ ∪ S_exc : Finset ℂ) : Set ℂ)ᶜ : Set ℂ), term ρ.1 ≤
      (1200 * L₀ / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂ := by
    have hdom : Summable (fun ρ : (((B₂ ∪ S_exc : Finset ℂ) : Set ℂ)ᶜ : Set ℂ) ↦
        ((8 / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂) *
          ((heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℝ) /
            (1 + (0 - ρ.1.im) ^ 2))) :=
      ((summable_heckeZeroMult_div_one_add_sq _ 0).comp_injective Subtype.val_injective).mul_left _
    have hpt : ∀ ρ : (((B₂ ∪ S_exc : Finset ℂ) : Set ℂ)ᶜ : Set ℂ),
        term ρ.1 ≤ ((8 / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂) *
          ((heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℝ) /
            (1 + (0 - ρ.1.im) ^ 2)) := by
      intro ρ
      dsimp only [term]
      by_cases hzm : heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 = 0
      · rw [hzm]; simp
      · have hgt2 : 2 < ‖(1 : ℂ) - ρ.1‖ := by
          by_contra hle; push Not at hle
          exact ρ.2 (Finset.mem_coe.mpr
            (Finset.mem_union_left S_exc ((hmem_B₂ ρ.1).mpr ⟨hzm, hle⟩)))
        have hre := re_mem_Ioo_of_heckeZeroMult_ne_zero _ hzm
        have hpk := norm_pairKernel_le_far hω₁_pos m₂ hre.2.le hgt2
        have hsq : (0 - ρ.1.im) ^ 2 = ρ.1.im ^ 2 := by ring
        rw [hsq]
        calc (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℝ) *
              ‖pairKernel ω₁ 4 4 m₂ ρ.1‖
            ≤ (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℝ) *
                ((8 / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂ * (1 + ρ.1.im ^ 2)⁻¹) := by gcongr
          _ = ((8 / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂) *
                ((heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℝ) /
                  (1 + ρ.1.im ^ 2)) := by rw [div_eq_mul_inv]; ring
    have hsum_c : Summable (fun ρ : (((B₂ ∪ S_exc : Finset ℂ) : Set ℂ)ᶜ : Set ℂ) ↦ term ρ.1) :=
      hterm_sum.comp_injective Subtype.val_injective
    calc ∑' ρ : (((B₂ ∪ S_exc : Finset ℂ) : Set ℂ)ᶜ : Set ℂ), term ρ.1
        ≤ ∑' ρ : (((B₂ ∪ S_exc : Finset ℂ) : Set ℂ)ᶜ : Set ℂ),
            ((8 / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂) *
              ((heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℝ) /
                (1 + (0 - ρ.1.im) ^ 2)) := hsum_c.tsum_le_tsum hpt hdom
      _ = ((8 / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂) *
            ∑' ρ : (((B₂ ∪ S_exc : Finset ℂ) : Set ℂ)ᶜ : Set ℂ),
              (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℝ) /
                (1 + (0 - ρ.1.im) ^ 2) := tsum_mul_left
      _ ≤ ((8 / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂) *
            ∑' ρ : ℂ, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) /
              (1 + (0 - ρ.im) ^ 2) := by
          gcongr
          have hsp := (summable_heckeZeroMult_div_one_add_sq
            (1 : PrimitiveRayClassCharacter K) 0).sum_add_tsum_compl
            (s := B₂ ∪ S_exc)
          have hnn : 0 ≤ ∑ ρ ∈ B₂ ∪ S_exc,
              (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) /
                (1 + (0 - ρ.im) ^ 2) := Finset.sum_nonneg fun _ _ ↦ by positivity
          linarith
      _ ≤ ((8 / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂) * (150 * L₀) := by
          gcongr; exact tsum_heckeZeroMult_div_one_add_sq_le _ 0
      _ = (1200 * L₀ / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂ := by ring
  -- Part 2: Near zeros `B₂ \ S_exc`, partitioned into `‖1 - ρ‖ ≤ r₀` and dyadic shells.
  set r₀ : ℝ := 2 / ω₁
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_le2 : r₀ ≤ 2 := by
    dsimp only [r₀]; rw [div_le_iff₀ hω₁_pos]; linarith
  set N_shell : ℕ := Nat.ceil (2 / r₀)
  have h2pow_ge : 2 ≤ (2 : ℝ) ^ N_shell * r₀ := by
    have hpow : (N_shell : ℝ) ≤ (2 : ℝ) ^ N_shell := by
      have : N_shell ≤ 2 ^ N_shell := Nat.le_of_lt Nat.lt_two_pow_self
      exact_mod_cast this
    have hceil : 2 / r₀ ≤ (N_shell : ℝ) := Nat.le_ceil _
    have h1 : 2 / r₀ ≤ (2 : ℝ) ^ N_shell := hceil.trans hpow
    exact (div_le_iff₀ hr₀_pos).mp h1
  let B₀ : Finset ℂ := (B₂ \ S_exc).filter (fun ρ ↦ ‖(1 : ℂ) - ρ‖ ≤ r₀)
  let shell : ℕ → Finset ℂ := fun k ↦
    (B₂ \ S_exc).filter (fun ρ ↦ (2 : ℝ) ^ k * r₀ < ‖(1 : ℂ) - ρ‖ ∧
      ‖(1 : ℂ) - ρ‖ ≤ (2 : ℝ) ^ (k + 1) * r₀)
  have hcover : B₂ \ S_exc ⊆ B₀ ∪ (Finset.range N_shell).biUnion shell := by
    intro ρ hρ
    rw [Finset.mem_union, Finset.mem_biUnion]
    by_cases hle : ‖(1 : ℂ) - ρ‖ ≤ r₀
    · exact Or.inl (Finset.mem_filter.mpr ⟨hρ, hle⟩)
    · push Not at hle
      right
      have hρ2 : ‖(1 : ℂ) - ρ‖ ≤ 2 := ((hmem_B₂ ρ).mp (Finset.mem_sdiff.mp hρ).1).2
      have hex : ∃ k : ℕ, ‖(1 : ℂ) - ρ‖ ≤ (2 : ℝ) ^ (k + 1) * r₀ := by
        refine ⟨N_shell, hρ2.trans (h2pow_ge.trans ?_)⟩
        have : (2 : ℝ) ^ N_shell ≤ (2 : ℝ) ^ (N_shell + 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
        gcongr
      let k := Nat.find hex
      have hk_le : ‖(1 : ℂ) - ρ‖ ≤ (2 : ℝ) ^ (k + 1) * r₀ := Nat.find_spec hex
      have hk_gt : (2 : ℝ) ^ k * r₀ < ‖(1 : ℂ) - ρ‖ := by
        cases hk0 : k with
        | zero => simpa using hle
        | succ m =>
          have hlt : m < k := by omega
          have hnot := Nat.find_min hex hlt
          push Not at hnot
          exact hnot
      have hk_lt_N : k < N_shell := by
        by_contra hge; push Not at hge
        have hge' : (2 : ℝ) ^ N_shell ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hge
        have : 2 ≤ (2 : ℝ) ^ k * r₀ := h2pow_ge.trans (mul_le_mul_of_nonneg_right hge' hr₀_pos.le)
        linarith
      exact ⟨k, Finset.mem_range.mpr hk_lt_N, Finset.mem_filter.mpr ⟨hρ, hk_gt, hk_le⟩⟩
  have hB₀_bd : ∑ ρ ∈ B₀, term ρ ≤ 5 * Real.exp (-4 * ω₁ * δ) := by
    have hpt : ∀ ρ ∈ B₀, term ρ ≤
        (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) * Real.exp (-4 * ω₁ * δ) := by
      intro ρ hρ
      obtain ⟨hρs, _⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hρB, hnotS⟩ := Finset.mem_sdiff.mp hρs
      obtain ⟨hzm, hd2⟩ := (hmem_B₂ ρ).mp hρB
      have hre := re_mem_Ioo_of_heckeZeroMult_ne_zero _ hzm
      have hδ_le := hgap ρ hzm hnotS hd2
      have hpk := norm_pairKernel_le_exp hω₁_pos (by norm_num : (0 : ℝ) < 4) 4 m₂ hre.2.le
      have hpk' : ‖pairKernel ω₁ 4 4 m₂ ρ‖ ≤ Real.exp (-4 * ω₁ * δ) := by
        refine hpk.trans (Real.exp_le_exp.mpr ?_)
        have hm2_nn : (0 : ℝ) ≤ (m₂ : ℝ) * 4 := by positivity
        push_cast; nlinarith
      dsimp only [term]; gcongr
    have hsub : B₀ ⊆ heckeZeroBall (1 : PrimitiveRayClassCharacter K) 0 r₀ := fun ρ hρ ↦ by
      obtain ⟨hρs, hr⟩ := Finset.mem_filter.mp hρ
      have hzm := ((hmem_B₂ ρ).mp (Finset.mem_sdiff.mp hρs).1).1
      simpa [mem_heckeZeroBall] using And.intro hzm hr
    have hcnt := sum_heckeZeroMult_ball_le (K := K) 0 hr₀_pos hr₀_le2
    have hcnt5 : ∑ ρ ∈ heckeZeroBall (1 : PrimitiveRayClassCharacter K) 0 r₀,
        (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) ≤ 5 := by
      have h1 : (108 + 150 * (1 + 2 : ℝ)) * r₀ * L₀ ≤ 1 := by
        dsimp only [r₀]
        have : (108 + 150 * (1 + 2 : ℝ)) * (2 / ω₁) * L₀ = (1116 * L₀) / ω₁ := by ring
        rw [this, div_le_one hω₁_pos]; exact hω₁
      linarith
    calc ∑ ρ ∈ B₀, term ρ
        ≤ ∑ ρ ∈ B₀, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) *
            Real.exp (-4 * ω₁ * δ) := Finset.sum_le_sum hpt
      _ = (∑ ρ ∈ B₀, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ)) *
            Real.exp (-4 * ω₁ * δ) := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ ρ ∈ heckeZeroBall (1 : PrimitiveRayClassCharacter K) 0 r₀,
            (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ)) *
            Real.exp (-4 * ω₁ * δ) := by gcongr
      _ ≤ 5 * Real.exp (-4 * ω₁ * δ) := by gcongr
  have hshell_bd : ∀ k : ℕ, ∑ ρ ∈ shell k, term ρ ≤
      6 * (1 / 8 : ℝ) ^ k * Real.exp (-4 * ω₁ * δ) := fun k ↦ by
    have hpt : ∀ ρ ∈ shell k, term ρ ≤
        (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) *
          (Real.exp (-4 * ω₁ * δ) * (1 / 16 : ℝ) ^ k) := by
      intro ρ hρ
      obtain ⟨hρs, hgt, _⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hρB, hnotS⟩ := Finset.mem_sdiff.mp hρs
      obtain ⟨hzm, hd2⟩ := (hmem_B₂ ρ).mp hρB
      have hre := re_mem_Ioo_of_heckeZeroMult_ne_zero _ hzm
      have hne1 : ρ ≠ 1 := fun h ↦ by simp [h] at hre
      have hδ_le := hgap ρ hzm hnotS hd2
      have hpk := norm_pairKernel_le_near hω₁_pos (by norm_num : (0 : ℝ) < 4) 4 m₂ hre.2.le hne1
      have hexp : Real.exp (-(((4 : ℕ) : ℝ) * ω₁ * (1 - ρ.re))) ≤ Real.exp (-4 * ω₁ * δ) :=
        Real.exp_le_exp.mpr (by push_cast; nlinarith)
      have hdiv : 2 / (ω₁ * ‖(1 : ℂ) - ρ‖) ≤ (1 / 2 : ℝ) ^ k := by
        have hpos : 0 < ω₁ * ‖(1 : ℂ) - ρ‖ :=
          mul_pos hω₁_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne1.symm))
        have hmul : (2 : ℝ) ^ k * 2 ≤ ω₁ * ‖(1 : ℂ) - ρ‖ := by
          have := mul_le_mul_of_nonneg_left hgt.le hω₁_pos.le
          have hr : ω₁ * ((2 : ℝ) ^ k * r₀) = (2 : ℝ) ^ k * 2 := by
            dsimp only [r₀]; field_simp [hω₁_pos.ne']
          linarith
        rw [one_div, inv_pow, div_le_iff₀ hpos]
        calc (2 : ℝ) = ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k * 2) := by
              rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
          _ ≤ ((2 : ℝ) ^ k)⁻¹ * (ω₁ * ‖(1 : ℂ) - ρ‖) := by gcongr
      have hpow4 : (2 / (ω₁ * ‖(1 : ℂ) - ρ‖)) ^ 4 ≤ (1 / 16 : ℝ) ^ k := by
        have h1 := pow_le_pow_left₀ (by positivity) hdiv 4
        rw [← pow_mul, mul_comm k 4, pow_mul] at h1
        have h16 : (1 / 2 : ℝ) ^ 4 = 1 / 16 := by norm_num
        rwa [h16] at h1
      have hpk' : ‖pairKernel ω₁ 4 4 m₂ ρ‖ ≤ Real.exp (-4 * ω₁ * δ) * (1 / 16 : ℝ) ^ k :=
        hpk.trans (mul_le_mul hexp hpow4 (by positivity) (Real.exp_pos _).le)
      dsimp only [term]; gcongr
    set Rk : ℝ := min ((2 : ℝ) ^ (k + 1) * r₀) 2
    have hRk_pos : 0 < Rk := lt_min (by positivity) (by norm_num)
    have hRk_le2 : Rk ≤ 2 := min_le_right _ _
    have hsub : shell k ⊆ heckeZeroBall (1 : PrimitiveRayClassCharacter K) 0 Rk := fun ρ hρ ↦ by
      obtain ⟨hρs, _, hle⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hzm, hd2⟩ := (hmem_B₂ ρ).mp (Finset.mem_sdiff.mp hρs).1
      rw [mem_heckeZeroBall]
      simp only [Complex.ofReal_zero, zero_mul, add_zero]
      exact ⟨hzm, le_min hle hd2⟩
    have hcnt := sum_heckeZeroMult_ball_le (K := K) 0 hRk_pos hRk_le2
    have hcnt_k : ∑ ρ ∈ heckeZeroBall (1 : PrimitiveRayClassCharacter K) 0 Rk,
        (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) ≤ 6 * (2 : ℝ) ^ k := by
      have hRk_le : Rk ≤ (2 : ℝ) ^ (k + 1) * r₀ := min_le_left _ _
      have h1 : (108 + 150 * (1 + 2 : ℝ)) * Rk * L₀ ≤ 2 * (2 : ℝ) ^ k := by
        have h2 : (108 + 150 * (1 + 2 : ℝ)) * ((2 : ℝ) ^ (k + 1) * r₀) * L₀ =
            2 * (2 : ℝ) ^ k * ((1116 * L₀) / ω₁) := by
          dsimp only [r₀]; rw [pow_succ]; ring
        have hrat : (1116 * L₀) / ω₁ ≤ 1 := (div_le_one hω₁_pos).mpr hω₁
        calc (108 + 150 * (1 + 2 : ℝ)) * Rk * L₀
            ≤ (108 + 150 * (1 + 2 : ℝ)) * ((2 : ℝ) ^ (k + 1) * r₀) * L₀ := by gcongr
          _ = 2 * (2 : ℝ) ^ k * ((1116 * L₀) / ω₁) := h2
          _ ≤ 2 * (2 : ℝ) ^ k * 1 := by gcongr
          _ = 2 * (2 : ℝ) ^ k := mul_one _
      have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      linarith
    calc ∑ ρ ∈ shell k, term ρ
        ≤ ∑ ρ ∈ shell k, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) *
            (Real.exp (-4 * ω₁ * δ) * (1 / 16 : ℝ) ^ k) := Finset.sum_le_sum hpt
      _ = (∑ ρ ∈ shell k, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ)) *
            (Real.exp (-4 * ω₁ * δ) * (1 / 16 : ℝ) ^ k) := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ ρ ∈ heckeZeroBall (1 : PrimitiveRayClassCharacter K) 0 Rk,
            (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ)) *
            (Real.exp (-4 * ω₁ * δ) * (1 / 16 : ℝ) ^ k) := by gcongr
      _ ≤ (6 * (2 : ℝ) ^ k) * (Real.exp (-4 * ω₁ * δ) * (1 / 16 : ℝ) ^ k) := by gcongr
      _ = 6 * ((2 : ℝ) * (1 / 16 : ℝ)) ^ k * Real.exp (-4 * ω₁ * δ) := by rw [mul_pow]; ring
      _ = 6 * (1 / 8 : ℝ) ^ k * Real.exp (-4 * ω₁ * δ) := by norm_num
  have hgeom : ∑ k ∈ Finset.range N_shell, (1 / 8 : ℝ) ^ k ≤ 8 / 7 := by
    have hsum := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)
    have hts := tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)
    have hle := hsum.sum_le_tsum (Finset.range N_shell) (fun _ _ ↦ by positivity)
    rw [hts] at hle
    linarith
  have hnear : ∑ ρ ∈ B₂ \ S_exc, term ρ ≤ 12 * Real.exp (-4 * ω₁ * δ) := by
    have hnn : ∀ ρ, 0 ≤ term ρ := fun _ ↦ by dsimp only [term]; positivity
    have hsum_union : ∀ A B : Finset ℂ,
        ∑ ρ ∈ A ∪ B, term ρ ≤ (∑ ρ ∈ A, term ρ) + ∑ ρ ∈ B, term ρ := fun A B ↦ by
      have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := term)
      have hi : 0 ≤ ∑ ρ ∈ A ∩ B, term ρ := Finset.sum_nonneg fun ρ _ ↦ hnn ρ
      linarith
    have hsum_biUnion : ∀ (s : Finset ℕ),
        ∑ ρ ∈ s.biUnion shell, term ρ ≤ ∑ k ∈ s, ∑ ρ ∈ shell k, term ρ := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        exact (hsum_union (shell a) (s.biUnion shell)).trans (add_le_add le_rfl ih)
    calc ∑ ρ ∈ B₂ \ S_exc, term ρ
        ≤ ∑ ρ ∈ B₀ ∪ (Finset.range N_shell).biUnion shell, term ρ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun ρ _ _ ↦ hnn ρ
      _ ≤ (∑ ρ ∈ B₀, term ρ) + ∑ ρ ∈ (Finset.range N_shell).biUnion shell, term ρ :=
          hsum_union _ _
      _ ≤ (∑ ρ ∈ B₀, term ρ) + ∑ k ∈ Finset.range N_shell, ∑ ρ ∈ shell k, term ρ := by
          gcongr; exact hsum_biUnion _
      _ ≤ 5 * Real.exp (-4 * ω₁ * δ) +
            ∑ k ∈ Finset.range N_shell, 6 * (1 / 8 : ℝ) ^ k * Real.exp (-4 * ω₁ * δ) :=
          add_le_add hB₀_bd (Finset.sum_le_sum fun k _ ↦ hshell_bd k)
      _ = 5 * Real.exp (-4 * ω₁ * δ) +
            6 * (∑ k ∈ Finset.range N_shell, (1 / 8 : ℝ) ^ k) * Real.exp (-4 * ω₁ * δ) := by
          congr 1; rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ 5 * Real.exp (-4 * ω₁ * δ) + 6 * (8 / 7 : ℝ) * Real.exp (-4 * ω₁ * δ) := by gcongr
      _ ≤ 12 * Real.exp (-4 * ω₁ * δ) := by
          have : 0 ≤ Real.exp (-4 * ω₁ * δ) := (Real.exp_pos _).le; linarith
  linarith


end TauCeti.LFunctions

end
