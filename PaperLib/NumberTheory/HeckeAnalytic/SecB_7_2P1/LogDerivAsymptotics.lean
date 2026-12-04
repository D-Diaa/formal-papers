/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckeWeight
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_2P1.NormOneCharacters
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_2P1.PartialSummation
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_2P1.UniformNewman

import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckePNT
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Analysis.Complex.LaplaceTransform
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem

import all PaperLib.NumberTheory.HeckeAnalytic.SecB_7_2P1.PartialSummation

/-!
# Uniform Logarithmic-Derivative Asymptotics on the Line `Re(s) = 1`

This module establishes uniform asymptotics on compact segments of the vertical line
`Re(s) = 1` for the logarithmic-derivative partial sums
`weightLogDerivPartialSum (unitaryHeckeWeight χ hχ).1 x s` of a unitary Hecke character `χ` of a
number field `F`, using the uniform Newman Tauberian theorem (`UniformNewman`).

Two regimes arise according to whether `χ` is trivial on the norm-one idele class group `C_F¹`:

1. **Norm-character case (`χ = ‖·‖ ^ (-I * t₀)`)**: subtracting the shifted regularized Dedekind
   logarithmic derivative `dedekindZetaRegLogDeriv F (s - I * t₀)` and the pole oscillation
   `-(1 - x ^ (1 + I * t₀ - s)) / (1 + I * t₀ - s)` yields a remainder converging uniformly to `0`
   on every compact vertical segment `verticalLineSegment K` with `t₀ ∉ K`.
2. **Nontrivial-on-`C_F¹` case**: `-L'(s, χ) / L(s, χ)` continues analytically across `Re(s) ≥ 1`,
   and the partial sums converge uniformly to this analytic continuation on every compact vertical
   segment `verticalLineSegment K`.

## Main declarations

* `NumberField.HeckeAnalytic.continuous_weightLogDerivPartialSum`: continuity of
  `s ↦ weightLogDerivPartialSum w x s`.
* `NumberField.HeckeAnalytic.intervalIntegral_exp_neg_mul_idealSummatory`: exact truncated Laplace
  transform identity for an ideal summatory function.
* `NumberField.HeckeAnalytic.weightLogDerivPartialSum_normPow_neg_I_mul`: shifting identity
  expressing the partial sum for `χ = ‖·‖ ^ (-I * t₀)` as the trivial-weight partial sum evaluated
  at `s - I * t₀`.
* `NumberField.HeckeAnalytic.dedekindZetaRegLogDeriv`,
  `NumberField.HeckeAnalytic.analyticAt_dedekindZetaRegLogDeriv`,
  `NumberField.HeckeAnalytic.dedekindZetaRegLogDeriv_eq_of_one_lt_re`: canonical analytic extension
  of `-ζ_F'(s) / ζ_F(s) - 1 / (s - 1)` to `Re(s) ≥ 1`.
* `NumberField.HeckeAnalytic.tendstoUniformlyOn_weightLogDerivPartialSum_real_sub_poleOscillation`,
  `NumberField.HeckeAnalytic.tendstoUniformlyOn_weightLogDerivPartialSum_sub_heckePoleOscillation`,
  `NumberField.HeckeAnalytic.continuousOn_weightLogDerivPartialSum_sub_heckePoleOscillation`:
  uniform boundary asymptotics and continuity in the norm-character case.
* `exists_analyticOnNhd_tendstoUniformlyOn_weightLogDerivPartialSum_nontrivial`:
  existence of the analytic continuation `L₀` and uniform boundary convergence in the
  nontrivial-on-`C_F¹` case.

## Source correspondence

* Uniform boundary asymptotics of logarithmic-derivative partial sums of unitary Hecke characters
  on compact segments of `Re(s) = 1`.
-/

public section

noncomputable section

namespace NumberField.HeckeAnalytic

open Complex Filter MeasureTheory NumberField Set Topology
open scoped nonZeroDivisors NumberField Real

section GeneralPartialSum

variable {F : Type*} [Field F] [NumberField F]

/-- When `x < 0`, `weightLogDerivPartialSum w x s` vanishes identically. -/
private theorem weightLogDerivPartialSum_eq_zero_of_neg
    (w : TauCeti.MultiplicativeIdealWeight F) {x : ℝ} (hx : x < 0) (s : ℂ) :
    weightLogDerivPartialSum w x s = 0 := by
  have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (hx.trans zero_lt_one)
  have heq : weightLogDerivPartialSum w x s = weightLogDerivPartialSum w 0 s := by
    change ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, weightLogDerivCoeff w k s =
      ∑ k ∈ Finset.Icc 0 ⌊(0 : ℝ)⌋₊, weightLogDerivCoeff w k s
    rw [hfl, Nat.floor_zero]
  rw [heq, weightLogDerivPartialSum_eq_idealSummatory w le_rfl, TauCeti.idealSummatory_apply,
    TauCeti.idealsLE_eq_empty_of_lt_one zero_lt_one, Finset.sum_empty]

/-- The logarithmic-derivative partial sum `s ↦ weightLogDerivPartialSum w x s` is continuous on
`ℂ` for every multiplicative ideal weight `w` and real cutoff `x`. -/
theorem continuous_weightLogDerivPartialSum (w : TauCeti.MultiplicativeIdealWeight F) (x : ℝ) :
    Continuous fun s : ℂ ↦ weightLogDerivPartialSum w x s := by
  by_cases hx : 0 ≤ x
  · have heq : (fun s : ℂ ↦ weightLogDerivPartialSum w x s) =
        fun s : ℂ ↦ ∑ I ∈ TauCeti.idealsLE F x,
          w.toIdealArithmeticFunction.vonMangoldtTransform I *
            (Ideal.absNorm (I : Ideal (𝓞 F)) : ℂ) ^ (-s) := by
      funext s
      rw [weightLogDerivPartialSum_eq_idealSummatory w hx, TauCeti.idealSummatory_apply]
    rw [heq]
    refine continuous_finsetSum _ fun I _ ↦ continuous_const.mul ?_
    have hI_ne : (Ideal.absNorm (I : Ideal (𝓞 F)) : ℂ) ≠ 0 := by
      exact_mod_cast Ideal.absNorm_ne_zero_of_nonZeroDivisors I
    exact (differentiable_id.neg.const_cpow (Or.inl hI_ne)).continuous
  · push Not at hx
    have heq : (fun s : ℂ ↦ weightLogDerivPartialSum w x s) = fun _ ↦ 0 :=
      funext (weightLogDerivPartialSum_eq_zero_of_neg w hx)
    rw [heq]
    exact continuous_const

/-- Exact truncated Laplace transform identity for an ideal summatory function: for `x ≥ 1` and
`z + 1 ≠ 0`, integrating `e^{-t} A(e^t) e^{-zt}` over `[0, log x]` yields
`(z + 1)⁻¹ (∑_{N(I) ≤ x} g(I) N(I)^{-(z+1)} - x^{-(z+1)} ∑_{N(I) ≤ x} g(I))`. -/
theorem intervalIntegral_exp_neg_mul_idealSummatory (g : TauCeti.IdealArithmeticFunction F)
    {x : ℝ} (hx : 1 ≤ x) {z : ℂ} (hz : z + 1 ≠ 0) :
    ∫ t in (0 : ℝ)..Real.log x,
        ((Real.exp (-t) : ℂ) * TauCeti.idealSummatory F g (Real.exp t)) *
          Complex.exp (-z * t) =
      (z + 1)⁻¹ *
        (TauCeti.idealSummatory F
            (fun I ↦ g I * (Ideal.absNorm (I : Ideal (𝓞 F)) : ℂ) ^ (-(z + 1))) x -
          (x : ℂ) ^ (-(z + 1)) * TauCeti.idealSummatory F g x) := by
  classical
  have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hrew : ∀ t ∈ Set.uIcc (0 : ℝ) (Real.log x),
      ((Real.exp (-t) : ℂ) * TauCeti.idealSummatory F g (Real.exp t)) * Complex.exp (-z * t) =
        ∑ I ∈ TauCeti.idealsLE F x,
          (if (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ≤ Real.exp t then
            g I * Complex.exp (-(z + 1) * (t : ℂ))
          else 0) := by
    intro t ht
    rw [Set.uIcc_of_le hlogx] at ht
    have hexp_le : Real.exp t ≤ x := by
      simpa [Real.exp_log hx_pos] using Real.exp_le_exp.mpr ht.2
    have hsum_eq : TauCeti.idealSummatory F g (Real.exp t) =
        ∑ I ∈ TauCeti.idealsLE F x,
          if (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ≤ Real.exp t then g I else 0 := by
      rw [TauCeti.idealSummatory_apply, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext I
      simp only [Finset.mem_filter, TauCeti.mem_normLE]
      exact ⟨fun h ↦ ⟨h.trans hexp_le, h⟩, fun h ↦ h.2⟩
    rw [hsum_eq, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    split_ifs with hI
    · have hexp_mul : (Real.exp (-t) : ℂ) * Complex.exp (-z * (t : ℂ)) =
          Complex.exp (-(z + 1) * (t : ℂ)) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; push_cast; ring
      calc ((Real.exp (-t) : ℂ) * g I) * Complex.exp (-z * (t : ℂ))
          = g I * ((Real.exp (-t) : ℂ) * Complex.exp (-z * (t : ℂ))) := by ring
        _ = g I * Complex.exp (-(z + 1) * (t : ℂ)) := by rw [hexp_mul]
    · simp
  have hterm : ∀ I ∈ TauCeti.idealsLE F x,
      IntervalIntegrable (fun t : ℝ ↦ if (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ≤ Real.exp t then
        g I * Complex.exp (-(z + 1) * (t : ℂ)) else 0) volume 0 (Real.log x) ∧
      ∫ t in (0 : ℝ)..Real.log x, (if (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ≤ Real.exp t then
        g I * Complex.exp (-(z + 1) * (t : ℂ)) else 0) = (z + 1)⁻¹ *
          (g I * (Ideal.absNorm (I : Ideal (𝓞 F)) : ℂ) ^ (-(z + 1)) -
            (x : ℂ) ^ (-(z + 1)) * g I) := by
    intro I hI
    set N : ℝ := (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ)
    have hN1 : 1 ≤ N := TauCeti.one_le_absNorm_real_of_nonZeroDivisors I
    have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN1
    have hNx : N ≤ x :=
      (TauCeti.mem_normLE (fun J : (Ideal (𝓞 F))⁰ ↦ Ideal.absNorm (J : Ideal (𝓞 F)))).mp hI
    have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg hN1
    have hlogNx : Real.log N ≤ Real.log x := Real.log_le_log hNpos hNx
    have hcond : ∀ t : ℝ, (N ≤ Real.exp t) ↔ Real.log N ≤ t := fun t ↦ by
      rw [← Real.exp_le_exp (x := Real.log N) (y := t), Real.exp_log hNpos]
    set F_I : ℝ → ℂ := fun t ↦
      if N ≤ Real.exp t then g I * Complex.exp (-(z + 1) * (t : ℂ)) else 0
    have hcont : Continuous fun t : ℝ ↦ g I * Complex.exp (-(z + 1) * (t : ℂ)) := by fun_prop
    have hae1 : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) (Real.log N) → (0 : ℂ) = F_I t := by
      filter_upwards [Measure.ae_ne volume (Real.log N)] with t htne ht
      rw [Set.uIoc_of_le hlogN0] at ht
      have hnot : ¬ N ≤ Real.exp t := by rw [hcond]; exact not_le.mpr (lt_of_le_of_ne ht.2 htne)
      simp [F_I, hnot]
    have hint1 : IntervalIntegrable F_I volume 0 (Real.log N) :=
      (intervalIntegrable_const (c := (0 : ℂ))).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr hae1)
    have hval1 : ∫ t in (0 : ℝ)..Real.log N, F_I t = 0 := by
      rw [← intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_zero]
    have hcongr2 : Set.EqOn (fun t : ℝ ↦ g I * Complex.exp (-(z + 1) * (t : ℂ))) F_I
        (Set.uIcc (Real.log N) (Real.log x)) := fun t ht ↦ by
      rw [Set.uIcc_of_le hlogNx] at ht; simp [F_I, (hcond t).mpr ht.1]
    have hint2 : IntervalIntegrable F_I volume (Real.log N) (Real.log x) :=
      (hcont.intervalIntegrable _ _).congr fun t ht ↦ hcongr2 (Set.uIoc_subset_uIcc ht)
    have hval2 : ∫ t in Real.log N..Real.log x, F_I t =
        (z + 1)⁻¹ * (g I * (Ideal.absNorm (I : Ideal (𝓞 F)) : ℂ) ^ (-(z + 1)) -
          (x : ℂ) ^ (-(z + 1)) * g I) := by
      rw [← intervalIntegral.integral_congr hcongr2]
      set prim : ℝ → ℂ := fun t ↦ -(g I * (z + 1)⁻¹) * Complex.exp (-(z + 1) * (t : ℂ))
      have hderiv : ∀ t ∈ Set.uIcc (Real.log N) (Real.log x),
          HasDerivAt prim (g I * Complex.exp (-(z + 1) * (t : ℂ))) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ -(z + 1) * (u : ℂ)) (-(z + 1)) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-(z + 1))
        convert h1.cexp.const_mul (-(g I * (z + 1)⁻¹)) using 1; field_simp [hz]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
      have hcpow_log : ∀ {u : ℝ}, 0 < u →
          Complex.exp (-(z + 1) * (Real.log u : ℂ)) = (u : ℂ) ^ (-(z + 1)) := fun {u} hu ↦ by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
          ← Complex.ofReal_log hu.le, mul_comm]
      have hN_cast : (N : ℂ) = (Ideal.absNorm (I : Ideal (𝓞 F)) : ℂ) := by simp [N]
      simp only [prim, hcpow_log hx_pos, hcpow_log hNpos, hN_cast]; ring
    refine ⟨hint1.trans hint2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hval1, zero_add, hval2]
  rw [intervalIntegral.integral_congr hrew, intervalIntegral.integral_finsetSum fun I hI ↦
    (hterm I hI).1, Finset.sum_congr rfl fun I hI ↦ (hterm I hI).2, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, TauCeti.idealSummatory_apply,
    TauCeti.idealSummatory_apply]

/-- For a purely imaginary norm character `χ = ‖·‖ ^ (-I * t₀)`, the logarithmic-derivative partial
sum of `unitaryHeckeWeight χ hχ` at `s` equals the trivial-weight partial sum at `s - I * t₀`. -/
theorem weightLogDerivPartialSum_normPow_neg_I_mul
    {χ : TauCeti.GlobalNumberFields.HeckeCharacter F} (hχ : χ.shift = 0)
    {t₀ : ℝ} (ht₀ : χ = TauCeti.GlobalNumberFields.HeckeCharacter.normPow F
      (-Complex.I * (t₀ : ℂ))) (x : ℝ) (s : ℂ) :
    weightLogDerivPartialSum (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1 x s =
      weightLogDerivPartialSum (1 : TauCeti.MultiplicativeIdealWeight F) x
        (s - Complex.I * (t₀ : ℂ)) := by
  have hχ_eq : χ = (1 : TauCeti.GlobalNumberFields.HeckeCharacter F) *
      TauCeti.GlobalNumberFields.HeckeCharacter.normPow F (Complex.I * ((-t₀ : ℝ) : ℂ)) := by
    rw [ht₀, one_mul (M := TauCeti.GlobalNumberFields.HeckeCharacter F)]
    congr 1; push_cast; ring
  have hw_eq : (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1 =
      TauCeti.MultiplicativeIdealWeight.normTwist (Complex.I * ((-t₀ : ℝ) : ℂ)) 1 := by
    have hsub : TauCeti.LFunctions.unitaryHeckeWeight χ hχ =
        TauCeti.LFunctions.unitaryHeckeWeight
          ((1 : TauCeti.GlobalNumberFields.HeckeCharacter F) *
            TauCeti.GlobalNumberFields.HeckeCharacter.normPow F (Complex.I * ((-t₀ : ℝ) : ℂ)))
          (TauCeti.LFunctions.shift_mul_normPow_I_mul
            TauCeti.GlobalNumberFields.HeckeCharacter.shift_one (-t₀)) := by congr 1
    rw [hsub, TauCeti.LFunctions.unitaryHeckeWeight_mul_normPow
      (1 : TauCeti.GlobalNumberFields.HeckeCharacter F)
      TauCeti.GlobalNumberFields.HeckeCharacter.shift_one (-t₀),
      TauCeti.LFunctions.unitaryHeckeWeight_one, TauCeti.UnitaryIdealWeight.val_normTwist]
    rfl
  by_cases hx : 0 ≤ x
  · rw [weightLogDerivPartialSum_eq_idealSummatory _ hx,
      weightLogDerivPartialSum_eq_idealSummatory _ hx,
      TauCeti.idealSummatory_apply, TauCeti.idealSummatory_apply]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hI_ne : (Ideal.absNorm (I : Ideal (𝓞 F)) : ℂ) ≠ 0 := by
      exact_mod_cast Ideal.absNorm_ne_zero_of_nonZeroDivisors I
    rw [TauCeti.IdealArithmeticFunction.vonMangoldtTransform_apply,
      TauCeti.IdealArithmeticFunction.vonMangoldtTransform_apply,
      TauCeti.MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
      TauCeti.MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
      hw_eq, TauCeti.MultiplicativeIdealWeight.normTwist_apply]
    have hexp : -(Complex.I * ((-t₀ : ℝ) : ℂ)) + -s = -(s - Complex.I * (t₀ : ℂ)) := by
      push_cast; ring
    calc ((1 : TauCeti.MultiplicativeIdealWeight F) (I : Ideal (𝓞 F)) *
            (Ideal.absNorm (I : Ideal (𝓞 F)) : ℂ) ^ (-(Complex.I * ((-t₀ : ℝ) : ℂ)))) *
          TauCeti.IdealArithmeticFunction.vonMangoldt I *
          (Ideal.absNorm (I : Ideal (𝓞 F)) : ℂ) ^ (-s)
        = (1 : TauCeti.MultiplicativeIdealWeight F) (I : Ideal (𝓞 F)) *
          TauCeti.IdealArithmeticFunction.vonMangoldt I *
          ((Ideal.absNorm (I : Ideal (𝓞 F)) : ℂ) ^ (-(Complex.I * ((-t₀ : ℝ) : ℂ))) *
            (Ideal.absNorm (I : Ideal (𝓞 F)) : ℂ) ^ (-s)) := by ring
      _ = (1 : TauCeti.MultiplicativeIdealWeight F) (I : Ideal (𝓞 F)) *
          TauCeti.IdealArithmeticFunction.vonMangoldt I *
          (Ideal.absNorm (I : Ideal (𝓞 F)) : ℂ) ^ (-(s - Complex.I * (t₀ : ℂ))) := by
          rw [← Complex.cpow_add _ _ hI_ne, hexp]
  · push Not at hx
    rw [weightLogDerivPartialSum_eq_zero_of_neg _ hx, weightLogDerivPartialSum_eq_zero_of_neg _ hx]

end GeneralPartialSum

section DedekindZetaRegLogDeriv

/-- The canonical analytic continuation of `-ζ_F'(s) / ζ_F(s) - 1 / (s - 1)` from `Re(s) > 1` to
the closed half-plane `Re(s) ≥ 1`. -/
def dedekindZetaRegLogDeriv (F : Type*) [Field F] [NumberField F] : ℂ → ℂ :=
  (exists_analyticOnNhd_neg_deriv_dedekindZeta_div_sub F).choose

variable {F : Type*} [Field F] [NumberField F]

/-- `dedekindZetaRegLogDeriv F` is analytic at every `s : ℂ` with `1 ≤ s.re`. -/
theorem analyticAt_dedekindZetaRegLogDeriv {s : ℂ} (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (dedekindZetaRegLogDeriv F) s :=
  (exists_analyticOnNhd_neg_deriv_dedekindZeta_div_sub F).choose_spec.1 s hs

/-- On `Re(s) > 1`, `dedekindZetaRegLogDeriv F s` agrees with `-ζ_F'(s) / ζ_F(s) - 1 / (s - 1)`. -/
theorem dedekindZetaRegLogDeriv_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    dedekindZetaRegLogDeriv F s =
      -deriv (NumberField.dedekindZeta F) s / NumberField.dedekindZeta F s - 1 / (s - 1) :=
  (exists_analyticOnNhd_neg_deriv_dedekindZeta_div_sub F).choose_spec.2 s hs

end DedekindZetaRegLogDeriv

section CaseOneNormPow

variable {F : Type*} [Field F] [NumberField F]

/-- For the trivial weight, the ideal summatory function of the von Mangoldt transform equals
Chebyshev's `primePsi F Set.univ` coerced to `ℂ`. -/
private theorem idealSummatory_vonMangoldt_eq_primePsi (x : ℝ) :
    TauCeti.idealSummatory F
        (1 : TauCeti.MultiplicativeIdealWeight F).toIdealArithmeticFunction.vonMangoldtTransform x =
      (TauCeti.primePsi F Set.univ x : ℂ) := by
  have h1 : (1 : TauCeti.MultiplicativeIdealWeight F).toIdealArithmeticFunction.vonMangoldtTransform
      = TauCeti.IdealArithmeticFunction.vonMangoldt := by
    rw [TauCeti.MultiplicativeIdealWeight.toIdealArithmeticFunction_one,
      TauCeti.IdealArithmeticFunction.vonMangoldtTransform_one]
  rw [h1, TauCeti.primePsi_eq_sum_range, Complex.ofReal_sum]
  by_cases hx : 0 ≤ x
  · rw [TauCeti.idealSummatory_eq_sum_Icc_normCoeff (K := F) _ x]
    have hrange : Finset.range (⌊x⌋₊ + 1) = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, Complex.ofReal_zero,
      zero_add]
    exact Finset.sum_congr rfl fun n _ ↦ TauCeti.normCoeff_vonMangoldt n
  · push Not at hx
    have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (hx.trans zero_lt_one)
    rw [hfl, zero_add, Finset.range_one, Finset.sum_singleton, ArithmeticFunction.map_zero,
      Complex.ofReal_zero, TauCeti.idealSummatory_apply,
      TauCeti.idealsLE_eq_empty_of_lt_one (hx.trans zero_lt_one), Finset.sum_empty]

/-- Truncated Laplace transform identity for `f₀(t) = e^{-t} ψ_F(e^t) - 1`. -/
private theorem intervalIntegral_primePsi_sub_one {x : ℝ} (hx : 1 ≤ x) {z : ℂ}
    (hz : z ≠ 0) (hz1 : z + 1 ≠ 0) :
    ∫ t in (0 : ℝ)..Real.log x,
        (((Real.exp (-t) * TauCeti.primePsi F Set.univ (Real.exp t) - 1 : ℝ) : ℂ) *
          Complex.exp (-z * t)) =
      (z + 1)⁻¹ *
        (weightLogDerivPartialSum (1 : TauCeti.MultiplicativeIdealWeight F) x (z + 1) -
          (x : ℂ) ^ (-(z + 1)) * (TauCeti.primePsi F Set.univ x : ℂ)) -
      (1 - (x : ℂ) ^ (-z)) / z := by
  have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
  set g := (1 : TauCeti.MultiplicativeIdealWeight F).toIdealArithmeticFunction.vonMangoldtTransform
  have h1 := intervalIntegral_exp_neg_mul_idealSummatory g hx hz1
  have hint_const : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ))) volume 0
      (Real.log x) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-z * (t : ℂ))).intervalIntegrable _ _
  have hint_psi : IntervalIntegrable
      (fun t : ℝ ↦ ((Real.exp (-t) : ℂ) * TauCeti.idealSummatory F g (Real.exp t)) *
        Complex.exp (-z * (t : ℂ))) volume 0 (Real.log x) := by
    have hint_real : IntervalIntegrable (fun t : ℝ ↦ TauCeti.primePsi F Set.univ (Real.exp t))
        volume 0 (Real.log x) :=
      ((TauCeti.primePsi_mono Set.univ).comp Real.exp_monotone).intervalIntegrable
    have hint_c : IntervalIntegrable
        (fun t : ℝ ↦ (TauCeti.primePsi F Set.univ (Real.exp t) : ℂ)) volume 0 (Real.log x) :=
      ⟨Complex.ofRealCLM.integrable_comp hint_real.1,
        Complex.ofRealCLM.integrable_comp hint_real.2⟩
    refine (hint_c.mul_continuousOn (by fun_prop : Continuous fun t : ℝ ↦
      (Real.exp (-t) : ℂ) * Complex.exp (-z * (t : ℂ))).continuousOn).congr fun t _ ↦ ?_
    rw [idealSummatory_vonMangoldt_eq_primePsi]; ring
  have hrew_sub :
      (fun t : ℝ ↦ (((Real.exp (-t) * TauCeti.primePsi F Set.univ (Real.exp t) - 1 : ℝ) : ℂ) *
        Complex.exp (-z * (t : ℂ)))) =
      fun t : ℝ ↦
        ((Real.exp (-t) : ℂ) * TauCeti.idealSummatory F g (Real.exp t)) *
          Complex.exp (-z * (t : ℂ)) - Complex.exp (-z * (t : ℂ)) := by
    funext t; rw [idealSummatory_vonMangoldt_eq_primePsi]; push_cast; ring
  have hconst_val : ∫ t in (0 : ℝ)..Real.log x, Complex.exp (-z * (t : ℂ)) =
      (1 - (x : ℂ) ^ (-z)) / z := by
    set prim : ℝ → ℂ := fun t ↦ -(z⁻¹) * Complex.exp (-z * (t : ℂ))
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (Real.log x),
        HasDerivAt prim (Complex.exp (-z * (t : ℂ))) t := fun t _ ↦ by
      have h1' : HasDerivAt (fun u : ℝ ↦ -z * (u : ℂ)) (-z) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z)
      convert h1'.cexp.const_mul (-(z⁻¹)) using 1; field_simp [hz]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_const]
    have hexp_log : Complex.exp (-z * (Real.log x : ℂ)) = (x : ℂ) ^ (-z) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
        ← Complex.ofReal_log hx_pos.le, mul_comm]
    simp only [prim, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hexp_log]
    field_simp [hz]; ring
  rw [hrew_sub, intervalIntegral.integral_sub hint_psi hint_const, h1, hconst_val,
    weightLogDerivPartialSum_eq_idealSummatory _ hx_pos.le, idealSummatory_vonMangoldt_eq_primePsi]

/-- From the Prime Ideal Theorem, `ψ_F(x) / x → 1` as `x → ∞`. -/
private theorem tendsto_primePsi_div_nhds_one :
    Tendsto (fun x : ℝ ↦ TauCeti.primePsi F Set.univ x / x) atTop (𝓝 1) :=
  (Asymptotics.isEquivalent_iff_tendsto_one
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦ hx.ne')).mp (TauCeti.primeIdealTheorem F).1

/-- Boundedness and strong measurability of `t ↦ e^{-t} ψ_F(e^t) - 1` on `[0, ∞)`. -/
private theorem exists_bound_primePsi_exp_sub_one :
    AEStronglyMeasurable
        (fun t : ℝ ↦ ((Real.exp (-t) * TauCeti.primePsi F Set.univ (Real.exp t) - 1 : ℝ) : ℂ))
        (volume.restrict (Ici 0)) ∧
      ∃ M : ℝ, ∀ t ∈ Ici (0 : ℝ),
        ‖((Real.exp (-t) * TauCeti.primePsi F Set.univ (Real.exp t) - 1 : ℝ) : ℂ)‖ ≤ M := by
  have hmeas_psi : Measurable fun t : ℝ ↦ TauCeti.primePsi F Set.univ (Real.exp t) :=
    ((TauCeti.primePsi_mono Set.univ).comp Real.exp_monotone).measurable
  have hmeas : Measurable
      fun t : ℝ ↦ ((Real.exp (-t) * TauCeti.primePsi F Set.univ (Real.exp t) - 1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp
      (((Real.continuous_exp.comp continuous_neg).measurable.mul hmeas_psi).sub measurable_const)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hcomp : Tendsto (fun t : ℝ ↦ Real.exp (-t) * TauCeti.primePsi F Set.univ (Real.exp t) - 1)
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ ↦ TauCeti.primePsi F Set.univ (Real.exp t) / Real.exp t - 1)
        atTop (𝓝 (1 - 1)) :=
      ((tendsto_primePsi_div_nhds_one (F := F)).comp Real.tendsto_exp_atTop).sub tendsto_const_nhds
    rw [sub_self] at h2
    exact h2.congr fun t ↦ by rw [Real.exp_neg, inv_mul_eq_div]
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hcomp.eventually (Metric.ball_mem_nhds 0 one_pos))
  set T₀ : ℝ := max T 0
  set B : ℝ := TauCeti.primePsi F Set.univ (Real.exp T₀) + 1
  refine ⟨max B 1, fun t ht ↦ ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs]
  rcases le_or_gt T₀ t with hTt | htT
  · exact (by simpa [Real.dist_eq] using hT t ((le_max_left T 0).trans hTt) :
      |Real.exp (-t) * TauCeti.primePsi F Set.univ (Real.exp t) - 1| < 1).le.trans
      (le_max_right B 1)
  · have hle_exp : Real.exp (-t) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith [mem_Ici.mp ht]
    have hpsi_nonneg : 0 ≤ TauCeti.primePsi F Set.univ (Real.exp t) :=
      TauCeti.primePsi_nonneg Set.univ _
    have hprod_le : Real.exp (-t) * TauCeti.primePsi F Set.univ (Real.exp t) ≤
        TauCeti.primePsi F Set.univ (Real.exp T₀) :=
      (mul_le_mul_of_nonneg_right hle_exp hpsi_nonneg).trans
        ((one_mul _).trans_le (TauCeti.primePsi_mono Set.univ (Real.exp_le_exp.mpr htT.le)))
    have habs : |Real.exp (-t) * TauCeti.primePsi F Set.univ (Real.exp t) - 1| ≤ B := by
      rw [abs_le]
      have hnonneg : 0 ≤ Real.exp (-t) * TauCeti.primePsi F Set.univ (Real.exp t) :=
        mul_nonneg (Real.exp_pos _).le hpsi_nonneg
      constructor <;> linarith [TauCeti.primePsi_nonneg (K := F) Set.univ (Real.exp T₀)]
    exact habs.trans (le_max_left B 1)

/-- For `Re(s) > 1`, `weightLogDerivPartialSum w x s` converges as `x → ∞` to the sum of the
`LSeries` of the von Mangoldt transform of `w`. -/
private theorem tendsto_weightLogDerivPartialSum_of_LSeriesHasSum
    (w : TauCeti.MultiplicativeIdealWeight F) {s L : ℂ}
    (hhas : LSeriesHasSum
      (TauCeti.normCoeff F w.toIdealArithmeticFunction.vonMangoldtTransform) s L) :
    Tendsto (fun x : ℝ ↦ weightLogDerivPartialSum w x s) atTop (𝓝 L) := by
  have hrange : Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1),
        LSeries.term (TauCeti.normCoeff F w.toIdealArithmeticFunction.vonMangoldtTransform) s k)
      atTop (𝓝 L) :=
    hhas.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hnat : Tendsto (fun N : ℕ ↦ weightLogDerivPartialSum w (N : ℝ) s) atTop (𝓝 L) := by
    refine hrange.congr fun N ↦ ?_
    have hfin : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [weightLogDerivPartialSum_eq_idealSummatory w (Nat.cast_nonneg N),
      TauCeti.idealSummatory_eq_sum_Icc_normCoeff, Nat.floor_natCast,
      hfin, Finset.sum_insert (by simp), LSeries.term_zero, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [LSeries.term_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1),
      TauCeti.normCoeff_mul_absNorm_cpow, Complex.cpow_neg, div_eq_mul_inv]
  refine (hnat.comp (tendsto_nat_floor_atTop (α := ℝ))).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply]
  rw [weightLogDerivPartialSum_eq_idealSummatory w (Nat.cast_nonneg _),
    weightLogDerivPartialSum_eq_idealSummatory w hx,
    TauCeti.idealSummatory_apply, TauCeti.idealSummatory_apply]
  exact Finset.sum_congr (TauCeti.normLE_eq_normLE_natFloor
    (fun I : (Ideal (𝓞 F))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 F))) hx).symm fun _ _ ↦ rfl

/-- Laplace integral convergence: `∫ t in 0..log x, f t * exp (-z t)` converges to
`∫ t in Ici 0, f t * exp (-z t)`. -/
private theorem tendsto_intervalIntegral_log_laplace {f : ℝ → ℂ} {M : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ici 0)))
    (hM : ∀ t ∈ Ici (0 : ℝ), ‖f t‖ ≤ M) {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun x : ℝ ↦ ∫ t in (0 : ℝ)..Real.log x, f t * Complex.exp (-z * t))
      atTop (𝓝 (∫ t in Ici (0 : ℝ), f t * Complex.exp (-z * t))) := by
  have hT : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, f t * Complex.exp (-z * t))
      atTop (𝓝 (∫ t in Ici (0 : ℝ), f t * Complex.exp (-z * t))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hdecay : Tendsto (fun T : ℝ ↦ M * Real.exp (-z.re * T) / z.re) atTop (𝓝 0) := by
      have h1 := ((Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hz))).const_mul M).div_const z.re
      simpa using h1
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
      ((hdecay.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop (0 : ℝ)))
    refine ⟨T₀, fun T hT ↦ ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact (TauCeti.norm_integral_sub_intervalIntegral_mul_cexp_neg_mul_le
      hf hM hz (hT₀ T hT).2).trans_lt (hT₀ T hT).1
  exact hT.comp Real.tendsto_log_atTop

/-- Uniform bound `‖1 + I * t‖ ≤ B` on a compact real set `K`, with `B > 0`. -/
private theorem exists_pos_bound_one_add_I_mul {K : Set ℝ} (hK : IsCompact K) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ K, ‖(1 : ℂ) + Complex.I * (t : ℂ)‖ ≤ B := by
  obtain ⟨B₀, hB₀⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max (1 + B₀) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht ↦ ?_⟩
  have ht' : |t| ≤ B₀ := by
    simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hB₀ ht)
  calc ‖(1 : ℂ) + Complex.I * (t : ℂ)‖
      ≤ ‖(1 : ℂ)‖ + ‖Complex.I * (t : ℂ)‖ := norm_add_le _ _
    _ = 1 + |t| := by simp
    _ ≤ 1 + B₀ := by linarith
    _ ≤ max (1 + B₀) 1 := le_max_left _ _

/-- Two-term norm bound `‖a * d + r‖ < ε` from `‖a‖ ≤ B`, `‖d‖ < ε / (2 * B)`, and `‖r‖ < ε / 2`. -/
private theorem norm_mul_add_lt_of_bounds {a d r : ℂ} {B ε : ℝ} (hB : 0 < B)
    (ha : ‖a‖ ≤ B) (hd : ‖d‖ < ε / (2 * B)) (hr : ‖r‖ < ε / 2) :
    ‖a * d + r‖ < ε := by
  have h1 : ‖a * d‖ < ε / 2 := by
    rw [norm_mul]
    calc ‖a‖ * ‖d‖ ≤ B * ‖d‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
      _ < B * (ε / (2 * B)) := mul_lt_mul_of_pos_left hd hB
      _ = ε / 2 := by field_simp [hB.ne']
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- `z + 1 ≠ 0` whenever `0 ≤ z.re`. -/
private lemma add_one_ne_zero_of_re_nonneg {z : ℂ} (hz : 0 ≤ z.re) : z + 1 ≠ 0 := fun h ↦ by
  have hre : (z + 1).re = 0 := by rw [h]; simp
  simp only [add_re, one_re] at hre
  linarith

/-- Analyticity of `z ↦ H (z + 1) / (z + 1)` on `Re(z) = 0` when `H` is analytic on `Re(s) ≥ 1`. -/
private theorem analyticAt_div_add_one {H : ℂ → ℂ} (hH : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ H s)
    {z : ℂ} (hz : z.re = 0) : AnalyticAt ℂ (fun w : ℂ ↦ H (w + 1) / (w + 1)) z := by
  have hz1 : 1 ≤ (z + 1).re := by simp [hz]
  exact (AnalyticAt.comp (g := H) (f := fun w : ℂ ↦ w + 1) (hH (z + 1) hz1)
    (analyticAt_id.add analyticAt_const)).div (analyticAt_id.add analyticAt_const)
    (add_one_ne_zero_of_re_nonneg hz.ge)

/-- Decay `x ^ (-(z + 1)) * h x → 0` when `Re(z) > 0` and `‖h x‖ / x` converges. -/
private theorem tendsto_cpow_neg_add_one_mul_zero {h : ℝ → ℂ} {L : ℝ} {z : ℂ} (hz : 0 < z.re)
    (hh : Tendsto (fun x : ℝ ↦ ‖h x‖ / x) atTop (𝓝 L)) :
    Tendsto (fun x : ℝ ↦ (x : ℂ) ^ (-(z + 1)) * h x) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hmul : Tendsto (fun x : ℝ ↦ x ^ (-z.re) * (‖h x‖ / x)) atTop (𝓝 (0 * L)) :=
    (tendsto_rpow_neg_atTop hz).mul hh
  rw [zero_mul] at hmul
  refine hmul.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  dsimp only
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have hre : (-(z + 1)).re = -z.re - 1 := by simp; ring
  rw [hre, Real.rpow_sub hx, Real.rpow_one]; ring

/-- Laplace transform evaluation on `Re(z) > 0` for `f₀(t) = e^{-t} ψ_F(e^t) - 1`:
`∫ t in Ici 0, f₀(t) e^{-zt} = (dedekindZetaRegLogDeriv F (z + 1) - 1) / (z + 1)`. -/
private theorem laplace_primePsi_sub_one {z : ℂ} (hz : 0 < z.re) :
    (dedekindZetaRegLogDeriv F (z + 1) - 1) / (z + 1) =
      ∫ t in Ici (0 : ℝ),
        (((Real.exp (-t) * TauCeti.primePsi F Set.univ (Real.exp t) - 1 : ℝ) : ℂ) *
          Complex.exp (-z * t)) := by
  obtain ⟨hf_meas, M, hM⟩ := exists_bound_primePsi_exp_sub_one (F := F)
  set f₀ : ℝ → ℂ := fun t ↦
    ((Real.exp (-t) * TauCeti.primePsi F Set.univ (Real.exp t) - 1 : ℝ) : ℂ)
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hz1_re : 1 < (z + 1).re := by simp [hz]
  have hz1_ne : z + 1 ≠ 0 := add_one_ne_zero_of_re_nonneg hz.le
  have htrunc_lim := tendsto_intervalIntegral_log_laplace hf_meas hM hz
  have hhas : LSeriesHasSum
      (TauCeti.normCoeff F
        ((1 : TauCeti.MultiplicativeIdealWeight F).toIdealArithmeticFunction).vonMangoldtTransform)
      (z + 1)
      (-deriv (NumberField.dedekindZeta F) (z + 1) / NumberField.dedekindZeta F (z + 1)) := by
    have h1 := TauCeti.LSeriesHasSum_primeVonMangoldtCoeff_univ (K := F) hz1_re
    have hfun : (fun n ↦ (TauCeti.primeVonMangoldtCoeff F Set.univ n : ℂ)) =
        TauCeti.normCoeff F
          ((1 : TauCeti.MultiplicativeIdealWeight F).toIdealArithmeticFunction
            |>.vonMangoldtTransform) := by
      funext n
      rw [TauCeti.MultiplicativeIdealWeight.toIdealArithmeticFunction_one,
        TauCeti.IdealArithmeticFunction.vonMangoldtTransform_one, TauCeti.normCoeff_vonMangoldt]
    rwa [hfun] at h1
  have hseries_lim := tendsto_weightLogDerivPartialSum_of_LSeriesHasSum 1 hhas
  have hpsi_decay : Tendsto
      (fun x : ℝ ↦ (x : ℂ) ^ (-(z + 1)) * (TauCeti.primePsi F Set.univ x : ℂ))
      atTop (𝓝 0) := by
    refine tendsto_cpow_neg_add_one_mul_zero (L := 1) hz ?_
    refine (tendsto_primePsi_div_nhds_one (F := F)).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
    dsimp only
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (TauCeti.primePsi_nonneg Set.univ x)]
  have hxpow_decay : Tendsto (fun x : ℝ ↦ (x : ℂ) ^ (-z)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine (tendsto_rpow_neg_atTop hz).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only; rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.neg_re]
  have hrhs_lim : Tendsto
      (fun x : ℝ ↦ (z + 1)⁻¹ *
        (weightLogDerivPartialSum (1 : TauCeti.MultiplicativeIdealWeight F) x (z + 1) -
          (x : ℂ) ^ (-(z + 1)) * (TauCeti.primePsi F Set.univ x : ℂ)) -
        (1 - (x : ℂ) ^ (-z)) / z)
      atTop
      (𝓝 ((z + 1)⁻¹ * (-deriv (NumberField.dedekindZeta F) (z + 1) /
        NumberField.dedekindZeta F (z + 1) - 0) - (1 - 0) / z)) :=
    (((hseries_lim.sub hpsi_decay).const_mul (z + 1)⁻¹).sub
      ((tendsto_const_nhds.sub hxpow_decay).div_const z))
  have hEq : (fun x : ℝ ↦ ∫ t in (0 : ℝ)..Real.log x, f₀ t * Complex.exp (-z * t)) =ᶠ[atTop]
      fun x : ℝ ↦ (z + 1)⁻¹ *
        (weightLogDerivPartialSum (1 : TauCeti.MultiplicativeIdealWeight F) x (z + 1) -
          (x : ℂ) ^ (-(z + 1)) * (TauCeti.primePsi F Set.univ x : ℂ)) -
        (1 - (x : ℂ) ^ (-z)) / z :=
    (eventually_ge_atTop (1 : ℝ)).mono fun _ hx ↦ intervalIntegral_primePsi_sub_one hx hz_ne hz1_ne
  have huniq := tendsto_nhds_unique (htrunc_lim.congr' hEq) hrhs_lim
  change (dedekindZetaRegLogDeriv F (z + 1) - 1) / (z + 1) =
    ∫ t in Ici (0 : ℝ), f₀ t * Complex.exp (-z * t)
  rw [huniq, dedekindZetaRegLogDeriv_eq_of_one_lt_re hz1_re, add_sub_cancel_right]
  field_simp [hz_ne, hz1_ne]; ring

/-- Uniform convergence on compact subsets `K ⊂ ℝ` avoiding `t₀` for the real-cutoff partial sums
of the logarithmic derivative of a purely imaginary norm character `χ = ‖·‖ ^ (-I * t₀)`, after
subtracting the shifted regularized Dedekind logarithmic derivative and the pole oscillation. -/
theorem tendstoUniformlyOn_weightLogDerivPartialSum_real_sub_poleOscillation
    {χ : TauCeti.GlobalNumberFields.HeckeCharacter F} (hχ : χ.shift = 0)
    {t₀ : ℝ} (ht₀ : χ = TauCeti.GlobalNumberFields.HeckeCharacter.normPow F
      (-Complex.I * (t₀ : ℂ)))
    {K : Set ℝ} (hK : IsCompact K) (ht₀K : t₀ ∉ K) :
    TendstoUniformlyOn
      (fun (x : ℝ) (s : ℂ) ↦
        weightLogDerivPartialSum (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1 x s -
          dedekindZetaRegLogDeriv F (s - Complex.I * (t₀ : ℂ)) -
          (-(1 - (x : ℂ) ^ (1 + Complex.I * (t₀ : ℂ) - s)) / (1 + Complex.I * (t₀ : ℂ) - s)))
      (fun _ ↦ 0) Filter.atTop (verticalLineSegment K) := by
  obtain ⟨hf_meas, M, hM⟩ := exists_bound_primePsi_exp_sub_one (F := F)
  set f₀ : ℝ → ℂ := fun t ↦
    ((Real.exp (-t) * TauCeti.primePsi F Set.univ (Real.exp t) - 1 : ℝ) : ℂ)
  set G₀ : ℂ → ℂ := fun z ↦ (dedekindZetaRegLogDeriv F (z + 1) - 1) / (z + 1)
  have hG₀_an : ∀ z : ℂ, z.re = 0 → AnalyticAt ℂ G₀ z := fun z hz ↦
    analyticAt_div_add_one (H := fun s ↦ dedekindZetaRegLogDeriv F s - 1)
      (fun s hs ↦ (analyticAt_dedekindZetaRegLogDeriv hs).sub analyticAt_const) hz
  set K_shift : Set ℝ := (fun t : ℝ ↦ t - t₀) '' K
  have hK_shift : IsCompact K_shift := hK.image (continuous_id.sub continuous_const)
  have hnewman := tendstoUniformlyOn_newmanLaplace_of_analyticAt hf_meas hM hG₀_an
    (fun z hz ↦ laplace_primePsi_sub_one hz) hK_shift
  obtain ⟨B, hB_pos, hB_bound⟩ := exists_pos_bound_one_add_I_mul hK_shift
  have hpsi_lim : Tendsto (fun x : ℝ ↦ TauCeti.primePsi F Set.univ x / x - 1) atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_primePsi_div_nhds_one (F := F)).sub (tendsto_const_nhds (x := (1 : ℝ)))
  rw [Metric.tendstoUniformlyOn_iff] at hnewman ⊢
  intro ε hε
  have hnewman_log : ∀ᶠ x : ℝ in atTop, ∀ τ ∈ K_shift,
      dist (G₀ (Complex.I * (τ : ℂ)))
        (∫ t in (0 : ℝ)..Real.log x, f₀ t * Complex.exp (-(Complex.I * (τ : ℂ)) * t)) <
        ε / (2 * B) :=
    Real.tendsto_log_atTop.eventually (hnewman (ε / (2 * B)) (by positivity))
  have hpsi_ev : ∀ᶠ x : ℝ in atTop, |TauCeti.primePsi F Set.univ x / x - 1| < ε / 2 :=
    (hpsi_lim.eventually (Metric.ball_mem_nhds 0 (half_pos hε))).mono fun _ hx ↦ by
      simpa [Real.dist_eq] using hx
  filter_upwards [eventually_ge_atTop (1 : ℝ), hnewman_log, hpsi_ev] with x hx hnew hpsi s hs
  obtain ⟨t, htK, rfl⟩ := mem_verticalLineSegment.mp hs
  set τ : ℝ := t - t₀
  have hτK : τ ∈ K_shift := ⟨t, htK, rfl⟩
  have hτ_ne : τ ≠ 0 := sub_ne_zero.mpr fun h ↦ ht₀K (h ▸ htK)
  have hz_ne : Complex.I * (τ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hτ_ne)
  have hz1_ne : Complex.I * (τ : ℂ) + 1 ≠ 0 := add_one_ne_zero_of_re_nonneg (by simp)
  have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
  have hs_shift : (1 : ℂ) + Complex.I * (t : ℂ) - Complex.I * (t₀ : ℂ) =
      Complex.I * (τ : ℂ) + 1 := by simp only [τ, Complex.ofReal_sub]; ring
  have hpole_exp : 1 + Complex.I * (t₀ : ℂ) - ((1 : ℂ) + Complex.I * (t : ℂ)) =
      -(Complex.I * (τ : ℂ)) := by simp only [τ, Complex.ofReal_sub]; ring
  have hsplit :
      weightLogDerivPartialSum (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1 x
          ((1 : ℂ) + Complex.I * (t : ℂ)) -
        dedekindZetaRegLogDeriv F ((1 : ℂ) + Complex.I * (t : ℂ) - Complex.I * (t₀ : ℂ)) -
        (-(1 - (x : ℂ) ^ (1 + Complex.I * (t₀ : ℂ) - ((1 : ℂ) + Complex.I * (t : ℂ)))) /
          (1 + Complex.I * (t₀ : ℂ) - ((1 : ℂ) + Complex.I * (t : ℂ)))) =
      (Complex.I * (τ : ℂ) + 1) *
          ((∫ u in (0 : ℝ)..Real.log x, f₀ u * Complex.exp (-(Complex.I * (τ : ℂ)) * u)) -
            G₀ (Complex.I * (τ : ℂ))) +
        (x : ℂ) ^ (-(Complex.I * (τ : ℂ))) *
          ((TauCeti.primePsi F Set.univ x / x - 1 : ℝ) : ℂ) := by
    rw [weightLogDerivPartialSum_normPow_neg_I_mul hχ ht₀, hs_shift, hpole_exp]
    have hpow_split : (x : ℂ) ^ (-(Complex.I * (τ : ℂ) + 1)) =
        (x : ℂ) ^ (-(Complex.I * (τ : ℂ))) * (x : ℂ)⁻¹ := by
      rw [neg_add, Complex.cpow_add _ _ hx_ne, Complex.cpow_neg_one]
    have hmul_int :
        (Complex.I * (τ : ℂ) + 1) *
          (∫ u in (0 : ℝ)..Real.log x, f₀ u * Complex.exp (-(Complex.I * (τ : ℂ)) * u)) =
        weightLogDerivPartialSum (1 : TauCeti.MultiplicativeIdealWeight F) x
            (Complex.I * (τ : ℂ) + 1) -
          (x : ℂ) ^ (-(Complex.I * (τ : ℂ) + 1)) * (TauCeti.primePsi F Set.univ x : ℂ) -
          (Complex.I * (τ : ℂ) + 1) * ((1 - (x : ℂ) ^ (-(Complex.I * (τ : ℂ)))) /
            (Complex.I * (τ : ℂ))) := by
      rw [intervalIntegral_primePsi_sub_one (F := F) hx hz_ne hz1_ne,
        mul_sub, mul_inv_cancel_left₀ hz1_ne]
    have hmul_G₀ : (Complex.I * (τ : ℂ) + 1) * G₀ (Complex.I * (τ : ℂ)) =
        dedekindZetaRegLogDeriv F (Complex.I * (τ : ℂ) + 1) - 1 := by
      simp only [G₀]; exact mul_div_cancel₀ _ hz1_ne
    rw [mul_sub, hmul_int, hmul_G₀, hpow_split]
    have hneg_pow :
        (x : ℂ) ^ (-(Complex.I * (τ : ℂ))) * (x : ℂ)⁻¹ * (TauCeti.primePsi F Set.univ x : ℂ) =
          (x : ℂ) ^ (-(Complex.I * (τ : ℂ))) * ((TauCeti.primePsi F Set.univ x / x : ℝ) : ℂ) := by
      push_cast; ring
    have hneg_div :
        -(1 - (x : ℂ) ^ (-(Complex.I * (τ : ℂ)))) / -(Complex.I * (τ : ℂ)) =
          (1 - (x : ℂ) ^ (-(Complex.I * (τ : ℂ)))) / (Complex.I * (τ : ℂ)) :=
      neg_div_neg_eq _ _
    have hcancel :
        (Complex.I * (τ : ℂ) + 1) *
            ((1 - (x : ℂ) ^ (-(Complex.I * (τ : ℂ)))) / (Complex.I * (τ : ℂ))) -
          (1 - (x : ℂ) ^ (-(Complex.I * (τ : ℂ)))) / (Complex.I * (τ : ℂ)) =
          1 - (x : ℂ) ^ (-(Complex.I * (τ : ℂ))) := by
      have htau_c : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ_ne
      field_simp [Complex.I_ne_zero, htau_c]; ring
    have hsub1 : ((TauCeti.primePsi F Set.univ x / x - 1 : ℝ) : ℂ) =
        ((TauCeti.primePsi F Set.univ x / x : ℝ) : ℂ) - 1 := by
      rw [Complex.ofReal_sub, Complex.ofReal_one]
    rw [hneg_pow, hneg_div, hsub1]
    linear_combination hcancel
  rw [dist_eq_norm, zero_sub, norm_neg, hsplit]
  refine norm_mul_add_lt_of_bounds hB_pos (by rw [add_comm]; exact hB_bound τ hτK) ?_ ?_
  · have h := hnew τ hτK; rwa [dist_comm, dist_eq_norm] at h
  · have hnorm_xpow : ‖(x : ℂ) ^ (-(Complex.I * (τ : ℂ)))‖ = 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]; simp
    rwa [norm_mul, hnorm_xpow, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Natural-number cutoff form of
`tendstoUniformlyOn_weightLogDerivPartialSum_real_sub_poleOscillation`, expressed with
`heckePoleOscillation t₀ n s`. -/
theorem tendstoUniformlyOn_weightLogDerivPartialSum_sub_heckePoleOscillation
    {χ : TauCeti.GlobalNumberFields.HeckeCharacter F} (hχ : χ.shift = 0)
    {t₀ : ℝ} (ht₀ : χ = TauCeti.GlobalNumberFields.HeckeCharacter.normPow F
      (-Complex.I * (t₀ : ℂ)))
    {K : Set ℝ} (hK : IsCompact K) (ht₀K : t₀ ∉ K) :
    TendstoUniformlyOn
      (fun (n : ℕ) (s : ℂ) ↦
        weightLogDerivPartialSum (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1 (n : ℝ) s -
          dedekindZetaRegLogDeriv F (s - Complex.I * (t₀ : ℂ)) -
          heckePoleOscillation t₀ n s)
      (fun _ ↦ 0) Filter.atTop (verticalLineSegment K) := by
  have hreal := tendstoUniformlyOn_weightLogDerivPartialSum_real_sub_poleOscillation
    hχ ht₀ hK ht₀K
  have hnat : TendstoUniformlyOn
      (fun (n : ℕ) (s : ℂ) ↦
        weightLogDerivPartialSum (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1 (n : ℝ) s -
          dedekindZetaRegLogDeriv F (s - Complex.I * (t₀ : ℂ)) -
          (-(1 - ((n : ℝ) : ℂ) ^ (1 + Complex.I * (t₀ : ℂ) - s)) /
            (1 + Complex.I * (t₀ : ℂ) - s)))
      (fun _ ↦ 0) Filter.atTop (verticalLineSegment K) := fun u hu ↦
    tendsto_natCast_atTop_atTop.eventually (hreal u hu)
  refine hnat.congr (.of_forall fun n s _ ↦ ?_)
  dsimp only
  have hosc : -(1 - ((n : ℝ) : ℂ) ^ (1 + Complex.I * (t₀ : ℂ) - s)) /
        (1 + Complex.I * (t₀ : ℂ) - s) = heckePoleOscillation t₀ n s := by
    rw [heckePoleOscillation_eq_sub_one_div, neg_sub, Complex.ofReal_natCast]
  rw [hosc]

/-- Continuity on `verticalLineSegment K` (`t₀ ∉ K`) of the remainder
`weightLogDerivPartialSum _ n s - dedekindZetaRegLogDeriv F (s - I * t₀) -
heckePoleOscillation t₀ n s` for every `n ≥ 1`. -/
theorem continuousOn_weightLogDerivPartialSum_sub_heckePoleOscillation
    {χ : TauCeti.GlobalNumberFields.HeckeCharacter F} (hχ : χ.shift = 0)
    {t₀ : ℝ} {K : Set ℝ} (ht₀K : t₀ ∉ K) :
    ∀ n : ℕ, 1 ≤ n →
      ContinuousOn
        (fun s : ℂ ↦
          weightLogDerivPartialSum (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1 (n : ℝ) s -
            dedekindZetaRegLogDeriv F (s - Complex.I * (t₀ : ℂ)) -
            heckePoleOscillation t₀ n s)
        (verticalLineSegment K) := fun n hn ↦ by
  have h1 : ContinuousOn (fun s : ℂ ↦
      weightLogDerivPartialSum (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1 (n : ℝ) s)
      (verticalLineSegment K) := (continuous_weightLogDerivPartialSum _ _).continuousOn
  have h2 : ContinuousOn (fun s : ℂ ↦ dedekindZetaRegLogDeriv F (s - Complex.I * (t₀ : ℂ)))
      (verticalLineSegment K) := fun s hs ↦
    (AnalyticAt.comp (g := dedekindZetaRegLogDeriv F) (f := fun w : ℂ ↦ w - Complex.I * (t₀ : ℂ))
      (analyticAt_dedekindZetaRegLogDeriv (by simp [re_eq_one_of_mem_verticalLineSegment hs]))
      (analyticAt_id.sub analyticAt_const)).continuousAt.continuousWithinAt
  exact (h1.sub h2).sub (continuousOn_heckePoleOscillation ht₀K hn)

end CaseOneNormPow

section CaseTwoNontrivial

variable {F : Type*} [Field F] [NumberField F]

/-- Boundedness and strong measurability of `t ↦ e^{-t} ∑_{N(I) ≤ e^t} χ(I) Λ_F(I)` on `[0, ∞)`
for a unitary Hecke character `χ` nontrivial on `C_F¹`. -/
private theorem exists_bound_exp_neg_mul_idealSummatory_nontrivial
    {χ : TauCeti.GlobalNumberFields.HeckeCharacter F} (hχ : χ.shift = 0) :
    AEStronglyMeasurable
        (fun t : ℝ ↦ (Real.exp (-t) : ℂ) *
          TauCeti.idealSummatory F
            (TauCeti.LFunctions.unitaryHeckeWeight
              χ hχ).1.toIdealArithmeticFunction.vonMangoldtTransform
            (Real.exp t))
        (volume.restrict (Ici 0)) ∧
      ∃ M : ℝ, ∀ t ∈ Ici (0 : ℝ),
        ‖(Real.exp (-t) : ℂ) *
          TauCeti.idealSummatory F
            (TauCeti.LFunctions.unitaryHeckeWeight
              χ hχ).1.toIdealArithmeticFunction.vonMangoldtTransform
            (Real.exp t)‖ ≤ M := by
  set w := TauCeti.LFunctions.unitaryHeckeWeight χ hχ
  set g := w.1.toIdealArithmeticFunction.vonMangoldtTransform
  have hmeas_sum : Measurable fun t : ℝ ↦ TauCeti.idealSummatory F g (Real.exp t) := by
    have hfun : (fun t : ℝ ↦ TauCeti.idealSummatory F g (Real.exp t)) =
        (fun n : ℕ ↦ TauCeti.idealSummatory F g (n : ℝ)) ∘ (fun t : ℝ ↦ ⌊Real.exp t⌋₊) := by
      funext t; exact TauCeti.summatory_eq_summatory_natFloor _ _ (Real.exp_pos t).le
    rw [hfun]
    exact (measurable_of_countable _).comp
      (Nat.measurable_floor.comp Real.continuous_exp.measurable)
  have hmeas : Measurable fun t : ℝ ↦
      (Real.exp (-t) : ℂ) * TauCeti.idealSummatory F g (Real.exp t) :=
    (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_exp.comp continuous_neg).measurable).mul hmeas_sum
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hnorm_le : ∀ x : ℝ, ‖TauCeti.idealSummatory F g x‖ ≤ TauCeti.primePsi F Set.univ x := by
    intro x
    calc ‖TauCeti.idealSummatory F g x‖
        ≤ ∑ I ∈ TauCeti.idealsLE F x, ‖g I‖ := by
          rw [TauCeti.idealSummatory_apply]; exact norm_sum_le _ _
      _ ≤ ∑ I ∈ TauCeti.idealsLE F x, (TauCeti.IdealArithmeticFunction.vonMangoldt I).re := by
          refine Finset.sum_le_sum fun I _ ↦ ?_
          simp only [g, TauCeti.IdealArithmeticFunction.vonMangoldtTransform_apply,
            TauCeti.MultiplicativeIdealWeight.toIdealArithmeticFunction_apply, norm_mul]
          have hnonneg : 0 ≤ (TauCeti.IdealArithmeticFunction.vonMangoldt I).re := by
            by_cases hpp : IsPrimePow (I : Ideal (𝓞 F))
            · rw [← TauCeti.primePowerWeight_eq_vonMangoldt_re ⟨I, hpp⟩]
              exact TauCeti.primePowerWeight_nonneg ⟨I, hpp⟩
            · rw [TauCeti.IdealArithmeticFunction.vonMangoldt_eq_zero_of_not_isPrimePow hpp,
                Complex.zero_re]
          have hreal : TauCeti.IdealArithmeticFunction.vonMangoldt I =
              ((TauCeti.IdealArithmeticFunction.vonMangoldt I).re : ℂ) :=
            Complex.ext (by simp) (by simp [TauCeti.IdealArithmeticFunction.vonMangoldt_im])
          conv_lhs => rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
          exact mul_le_of_le_one_left hnonneg (w.norm_le_one I)
      _ = TauCeti.primePsi F Set.univ x := by
          rw [← Complex.ofReal_re (TauCeti.primePsi F Set.univ x),
            ← idealSummatory_vonMangoldt_eq_primePsi, TauCeti.idealSummatory_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          rw [TauCeti.MultiplicativeIdealWeight.toIdealArithmeticFunction_one,
            TauCeti.IdealArithmeticFunction.vonMangoldtTransform_one]
  obtain ⟨_, M₀, hM₀⟩ := exists_bound_primePsi_exp_sub_one (F := F)
  refine ⟨M₀ + 1, fun t ht ↦ ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hle1 := mul_le_mul_of_nonneg_left (hnorm_le (Real.exp t)) (Real.exp_pos (-t)).le
  have hle2 : |Real.exp (-t) * TauCeti.primePsi F Set.univ (Real.exp t) - 1| ≤ M₀ := by
    have h := hM₀ t ht; rw [Complex.norm_real, Real.norm_eq_abs] at h; exact h
  linarith [(abs_le.mp hle2).2]

/-- **Nontrivial-on-`C_F¹` uniform boundary asymptotics.** If `χ` is a unitary Hecke character of
`F` that is nontrivial on the norm-one idele class group `C_F¹`, then `-logDeriv L(·, χ)` extends
to a function `L₀ : ℂ → ℂ` analytic at every point of `{s : ℂ | 1 ≤ s.re}` such that for every
compact `K ⊆ ℝ`, `weightLogDerivPartialSum (unitaryHeckeWeight χ hχ).1 x s` converges uniformly
to `L₀ s` on `verticalLineSegment K` (both along real cutoffs `x → ∞` and natural cutoffs
`n → ∞`), and `s ↦ weightLogDerivPartialSum _ n s - L₀ s` is continuous on `verticalLineSegment K`
for every `n : ℕ`. -/
theorem exists_analyticOnNhd_tendstoUniformlyOn_weightLogDerivPartialSum_nontrivial
    {χ : TauCeti.GlobalNumberFields.HeckeCharacter F} (hχ : χ.shift = 0)
    (hntriv : ¬ ∀ c ∈ TauCeti.GlobalNumberFields.IdeleClassGroup.normOne F, χ c = 1) :
    ∃ L₀ : ℂ → ℂ,
      (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ L₀ s) ∧
      (∀ s : ℂ, 1 < s.re →
        L₀ s = -logDeriv (LSeries (TauCeti.normCoeff F
          (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1.toIdealArithmeticFunction)) s) ∧
      ∀ {K : Set ℝ}, IsCompact K →
        TendstoUniformlyOn
          (fun (x : ℝ) (s : ℂ) ↦
            weightLogDerivPartialSum (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1 x s - L₀ s)
          (fun _ ↦ 0) Filter.atTop (verticalLineSegment K) ∧
        TendstoUniformlyOn
          (fun (n : ℕ) (s : ℂ) ↦
            weightLogDerivPartialSum (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1 (n : ℝ) s -
              L₀ s)
          (fun _ ↦ 0) Filter.atTop (verticalLineSegment K) ∧
        ∀ n : ℕ, ContinuousOn
          (fun s : ℂ ↦
            weightLogDerivPartialSum (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1 (n : ℝ) s -
              L₀ s)
          (verticalLineSegment K) := by
  have hnt : ∀ t : ℝ,
      χ ≠ TauCeti.GlobalNumberFields.HeckeCharacter.normPow F (Complex.I * (t : ℂ)) :=
    (not_trivialOnNormOne_iff hχ).mp hntriv
  set w := TauCeti.LFunctions.unitaryHeckeWeight χ hχ
  set g := w.1.toIdealArithmeticFunction.vonMangoldtTransform
  obtain ⟨f, hf_an, hf_eq⟩ :=
    TauCeti.LFunctions.exists_analyticOnNhd_eqOn_LSeries_unitaryHeckeCharacter hχ hnt
  have hf_ne : ∀ s : ℂ, 1 ≤ s.re → f s ≠ 0 := fun s hs ↦
    TauCeti.LFunctions.unitaryHeckeLFunction_ne_zero_of_one_le_re hχ hnt hf_an hf_eq hs
  set L₀ : ℂ → ℂ := fun s ↦ -logDeriv f s
  have hL₀_an : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ L₀ s := fun s hs ↦ by
    have hf_s : AnalyticAt ℂ f s := hf_an s (lt_of_lt_of_le zero_lt_one hs)
    exact ((hf_s.deriv.div hf_s (hf_ne s hs)).neg).congr
      (.of_forall fun z ↦ by simp [L₀, logDeriv_apply])
  have hL₀_eq : ∀ s : ℂ, 1 < s.re →
      L₀ s = -logDeriv (LSeries (TauCeti.normCoeff F w.1.toIdealArithmeticFunction)) s :=
    fun s hs ↦ by
      have hev : f =ᶠ[𝓝 s] LSeries (TauCeti.normCoeff F w.1.toIdealArithmeticFunction) := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
        rw [hf_eq hz, TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
      simp only [L₀, (logDeriv_congr_nhds hev).eq_of_nhds]
  obtain ⟨hf_meas, M, hM⟩ := exists_bound_exp_neg_mul_idealSummatory_nontrivial hχ
  set f₁ : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ) * TauCeti.idealSummatory F g (Real.exp t)
  set G₁ : ℂ → ℂ := fun z ↦ L₀ (z + 1) / (z + 1)
  have hG₁_an : ∀ z : ℂ, z.re = 0 → AnalyticAt ℂ G₁ z := fun z hz ↦
    analyticAt_div_add_one hL₀_an hz
  have hlittle : (fun x : ℝ ↦ TauCeti.idealSummatory F g x) =o[atTop] fun x : ℝ ↦ x := by
    have h := TauCeti.LFunctions.isLittleO_idealSummatory_vonMangoldtTransform_unitaryHeckeWeight
      hχ hnt
    simpa only [g, w, TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] using h
  have hsum_div_lim : Tendsto (fun x : ℝ ↦ ‖TauCeti.idealSummatory F g x‖ / x) atTop (𝓝 0) :=
    hlittle.norm_left.tendsto_div_nhds_zero
  have hG₁_lap : ∀ z : ℂ, 0 < z.re →
      G₁ z = ∫ t in Ici (0 : ℝ), f₁ t * Complex.exp (-z * t) := by
    intro z hz
    have hz1_re : 1 < (z + 1).re := by simp [hz]
    have hz1_ne : z + 1 ≠ 0 := add_one_ne_zero_of_re_nonneg hz.le
    have htrunc_lim := tendsto_intervalIntegral_log_laplace hf_meas hM hz
    have habs : TauCeti.idealAbscissaOfAbsConv F w.1.toIdealArithmeticFunction < (z + 1).re :=
      TauCeti.idealAbscissaOfAbsConv_lt_re_of_bounded (C := 1) (fun I ↦ by
        simpa [TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] using w.norm_le_one I)
        hz1_re
    have hhas : LSeriesHasSum (TauCeti.normCoeff F g) (z + 1) (L₀ (z + 1)) := by
      have htsum : HasSum (TauCeti.idealTerm F g (z + 1)) (L₀ (z + 1)) := by
        rw [hL₀_eq (z + 1) hz1_re,
          TauCeti.MultiplicativeIdealWeight.logDeriv_LSeries_eq_neg_tsum_vonMangoldtTransform
            w.1 habs, neg_neg]
        exact (TauCeti.IdealArithmeticFunction.summable_idealTerm_vonMangoldtTransform habs).hasSum
      exact TauCeti.regroupByNorm F htsum
    have hseries_lim := tendsto_weightLogDerivPartialSum_of_LSeriesHasSum w.1 hhas
    have hdecay_term := tendsto_cpow_neg_add_one_mul_zero hz hsum_div_lim
    have hrhs_lim : Tendsto
        (fun x : ℝ ↦ (z + 1)⁻¹ * (weightLogDerivPartialSum w.1 x (z + 1) -
          (x : ℂ) ^ (-(z + 1)) * TauCeti.idealSummatory F g x))
        atTop (𝓝 ((z + 1)⁻¹ * (L₀ (z + 1) - 0))) :=
      (hseries_lim.sub hdecay_term).const_mul (z + 1)⁻¹
    have hEq : (fun x : ℝ ↦ ∫ t in (0 : ℝ)..Real.log x, f₁ t * Complex.exp (-z * t)) =ᶠ[atTop]
        fun x : ℝ ↦ (z + 1)⁻¹ * (weightLogDerivPartialSum w.1 x (z + 1) -
          (x : ℂ) ^ (-(z + 1)) * TauCeti.idealSummatory F g x) :=
      (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by
        dsimp only
        rw [intervalIntegral_exp_neg_mul_idealSummatory g hx hz1_ne,
          weightLogDerivPartialSum_eq_idealSummatory w.1 (zero_le_one.trans hx)]
    have huniq := tendsto_nhds_unique (htrunc_lim.congr' hEq) hrhs_lim
    change L₀ (z + 1) / (z + 1) = ∫ t in Ici (0 : ℝ), f₁ t * Complex.exp (-z * t)
    rw [huniq, sub_zero, div_eq_inv_mul]
  refine ⟨L₀, hL₀_an, hL₀_eq, ?_⟩
  intro K hK
  have hreal : TendstoUniformlyOn
      (fun (x : ℝ) (s : ℂ) ↦ weightLogDerivPartialSum w.1 x s - L₀ s)
      (fun _ ↦ 0) Filter.atTop (verticalLineSegment K) := by
    have hnewman := tendstoUniformlyOn_newmanLaplace_of_analyticAt hf_meas hM hG₁_an hG₁_lap hK
    obtain ⟨B, hB_pos, hB_bound⟩ := exists_pos_bound_one_add_I_mul hK
    rw [Metric.tendstoUniformlyOn_iff] at hnewman ⊢
    intro ε hε
    have hnewman_log : ∀ᶠ x : ℝ in atTop, ∀ t ∈ K,
        dist (G₁ (Complex.I * (t : ℂ)))
          (∫ u in (0 : ℝ)..Real.log x, f₁ u * Complex.exp (-(Complex.I * (t : ℂ)) * u)) <
          ε / (2 * B) :=
      Real.tendsto_log_atTop.eventually (hnewman (ε / (2 * B)) (by positivity))
    have hdiv_ev : ∀ᶠ x : ℝ in atTop, ‖TauCeti.idealSummatory F g x‖ / x < ε / 2 :=
      hsum_div_lim.eventually (gt_mem_nhds (half_pos hε))
    filter_upwards [eventually_ge_atTop (1 : ℝ), hnewman_log, hdiv_ev] with x hx hnew hdiv s hs
    obtain ⟨t, htK, rfl⟩ := mem_verticalLineSegment.mp hs
    have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
    have hs_ne : Complex.I * (t : ℂ) + 1 ≠ 0 := add_one_ne_zero_of_re_nonneg (by simp)
    have hsplit :
        weightLogDerivPartialSum w.1 x ((1 : ℂ) + Complex.I * (t : ℂ)) -
          L₀ ((1 : ℂ) + Complex.I * (t : ℂ)) =
        (Complex.I * (t : ℂ) + 1) *
            ((∫ u in (0 : ℝ)..Real.log x, f₁ u * Complex.exp (-(Complex.I * (t : ℂ)) * u)) -
              G₁ (Complex.I * (t : ℂ))) +
          (x : ℂ) ^ (-(Complex.I * (t : ℂ) + 1)) * TauCeti.idealSummatory F g x := by
      have hcomm : (1 : ℂ) + Complex.I * (t : ℂ) = Complex.I * (t : ℂ) + 1 := add_comm _ _
      rw [hcomm, mul_sub, intervalIntegral_exp_neg_mul_idealSummatory g hx hs_ne,
        mul_inv_cancel_left₀ hs_ne, ← weightLogDerivPartialSum_eq_idealSummatory w.1 hx_pos.le]
      have hG₁_mul : (Complex.I * (t : ℂ) + 1) * G₁ (Complex.I * (t : ℂ)) =
          L₀ (Complex.I * (t : ℂ) + 1) := by
        simp only [G₁]; exact mul_div_cancel₀ _ hs_ne
      rw [hG₁_mul]; ring
    rw [dist_eq_norm, zero_sub, norm_neg, hsplit]
    refine norm_mul_add_lt_of_bounds hB_pos (by rw [add_comm]; exact hB_bound t htK) ?_ ?_
    · have h := hnew t htK; rwa [dist_comm, dist_eq_norm] at h
    · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      have hre : (-(Complex.I * (t : ℂ) + 1)).re = -1 := by simp
      rw [hre, Real.rpow_neg_one, inv_mul_eq_div]; exact hdiv
  refine ⟨hreal, fun u hu ↦ tendsto_natCast_atTop_atTop.eventually (hreal u hu), fun n ↦ ?_⟩
  have h1 : ContinuousOn (fun s : ℂ ↦ weightLogDerivPartialSum w.1 (n : ℝ) s)
      (verticalLineSegment K) := (continuous_weightLogDerivPartialSum _ _).continuousOn
  have h2 : ContinuousOn L₀ (verticalLineSegment K) := fun s hs ↦
    (hL₀_an s (re_eq_one_of_mem_verticalLineSegment hs).ge).continuousAt.continuousWithinAt
  exact h1.sub h2

end CaseTwoNontrivial

end NumberField.HeckeAnalytic
