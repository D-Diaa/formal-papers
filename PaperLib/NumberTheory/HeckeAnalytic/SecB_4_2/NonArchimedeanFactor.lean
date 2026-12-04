/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.HeckeCompletion
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_2.ExpDecaySchwartz
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.VonMangoldt

import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.HeckeLogDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.VonMangoldtCoeff

/-!
# Non-Archimedean Local Factors in the Weil–Barner Explicit Formula

This module formalizes Section B.4.2.2: on any vertical line `Re s = a > 1`, the logarithmic
derivative of the finite Hecke `L`-function `heckeL ψ` expands into its prime-ideal-power series
and, after interchanging summation and integration via dominated convergence and applying vertical
Mellin inversion (`IsExpDecaySchwartzOnIoi.integral_mellin_mul_cpow_neg`), evaluates the
finite-place vertical integrals against `Φ(s) = mellin φ s` and `Φ(1 - s)` as explicit prime-power
Dirac sums.

## Main declarations

* `TauCeti.LFunctions.heckeFinitePlaceValue`: value of a primitive ray-class character `ψ` at a
  prime ideal `P : HeightOneSpectrum (𝓞 K)` (equal to `0` at ramified primes).
* `TauCeti.LFunctions.summable_heckePrimePowerTerm`: absolute summability of the prime-power
  von Mangoldt series on `Re s = a > 1`.
* `TauCeti.LFunctions.logDeriv_heckeL_eq_neg_tsum_prime_pow`: prime-ideal-power expansion
  `L'/L(s, ψ) = -∑'_P ∑'_{k : ℕ} log N(P) * ψ(P)^(k+1) * N(P)^(-(k+1)s)` on `Re s > 1`.
* `TauCeti.LFunctions.integral_mellin_mul_logDeriv_heckeL_eq_neg_tsum` and
  `TauCeti.LFunctions.integral_mellin_one_sub_mul_logDeriv_heckeL_eq_neg_tsum`:
  exact evaluation of the vertical integrals on `Re s = a > 1` as prime-power sums.
* `TauCeti.LFunctions.nonArchimedeanExplicitTerm_shifted`: critical-line shifted finite-place sum
  `-∑'_P ∑'_k (log N(P) / N(P)^((k+1)/2)) *`
  `(ψ(P)^(k+1) φ(N(P)^(k+1)) + conj(ψ(P)^(k+1)) φ(N(P)^(-(k+1))))`.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped ComplexConjugate nonZeroDivisors NumberField Real

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Character value at a finite place and prime-power expansion of `L'/L(s, ψ)` -/

/-- Value of a primitive ray-class character `ψ` at a finite prime `P : HeightOneSpectrum (𝓞 K)`,
defined via `ψ.character.toUnitaryIdealWeight` (vanishing at ramified primes). -/
def heckeFinitePlaceValue (ψ : PrimitiveRayClassCharacter K) (P : HeightOneSpectrum (𝓞 K)) : ℂ :=
  ψ.character.toUnitaryIdealWeight.1 P.asIdeal

theorem heckeFinitePlaceValue_def (ψ : PrimitiveRayClassCharacter K)
    (P : HeightOneSpectrum (𝓞 K)) :
    heckeFinitePlaceValue ψ P = ψ.character.toUnitaryIdealWeight.1 P.asIdeal :=
  rfl

theorem norm_heckeFinitePlaceValue_le_one (ψ : PrimitiveRayClassCharacter K)
    (P : HeightOneSpectrum (𝓞 K)) :
    ‖heckeFinitePlaceValue ψ P‖ ≤ 1 :=
  ψ.character.toUnitaryIdealWeight.norm_le_one P.asIdeal

/-- Conjugation symmetry: `heckeFinitePlaceValue ψ⁻¹ P = conj (heckeFinitePlaceValue ψ P)`. -/
theorem heckeFinitePlaceValue_inv (ψ : PrimitiveRayClassCharacter K)
    (P : HeightOneSpectrum (𝓞 K)) :
    heckeFinitePlaceValue ψ⁻¹ P = conj (heckeFinitePlaceValue ψ P) := by
  rw [heckeFinitePlaceValue_def, heckeFinitePlaceValue_def]
  have hprod : heckeFinitePlaceValue ψ P * heckeFinitePlaceValue ψ⁻¹ P =
      (ψ.character * ψ.character⁻¹).toUnitaryIdealWeight.1 P.asIdeal := by
    rw [TauCeti.GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_mul,
      TauCeti.UnitaryIdealWeight.val_mul, TauCeti.MultiplicativeIdealWeight.mul_apply]
    rfl
  rw [heckeFinitePlaceValue_def, heckeFinitePlaceValue_def] at hprod
  by_cases hp : Ideal.IsPrimeTo P.asIdeal ψ.conductor.support
  · have hgood : ψ.character.toUnitaryIdealWeight.1.IsGood P.asIdeal := by
      simp only [TauCeti.MultiplicativeIdealWeight.IsGood,
        TauCeti.GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
        TauCeti.GlobalNumberFields.RayClassCharacter.badPrimes_toMultiplicativeIdealWeight]
      exact hp
    have hnorm : ‖ψ.character.toUnitaryIdealWeight.1 P.asIdeal‖ = 1 :=
      ψ.character.toUnitaryIdealWeight.norm_eq_one hgood
    have hne : ψ.character.toUnitaryIdealWeight.1 P.asIdeal ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
    have hmul_one : ψ.character.toUnitaryIdealWeight.1 P.asIdeal *
        ψ⁻¹.character.toUnitaryIdealWeight.1 P.asIdeal = 1 := by
      rw [hprod, mul_inv_cancel,
        TauCeti.GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
        TauCeti.GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo
          _ hp]
      simp [TauCeti.GlobalNumberFields.RayClassCharacter.onIdeals_apply]
    have hmul_conj : ψ.character.toUnitaryIdealWeight.1 P.asIdeal *
        conj (ψ.character.toUnitaryIdealWeight.1 P.asIdeal) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
    exact mul_left_cancel₀ hne (hmul_one.trans hmul_conj.symm)
  · have hp' : ¬ Ideal.IsPrimeTo P.asIdeal ψ⁻¹.conductor.support := hp
    open TauCeti.GlobalNumberFields.RayClassCharacter in
    rw [val_toUnitaryIdealWeight, val_toUnitaryIdealWeight,
      toMultiplicativeIdealWeight_apply_of_not_isPrimeTo _ hp',
      toMultiplicativeIdealWeight_apply_of_not_isPrimeTo _ hp, map_zero]

/-- Countability of the monoid of nonzero integral ideals of `𝓞 K`. -/
private theorem countable_nonZeroDivisors_ideal : Countable (Ideal (𝓞 K))⁰ := by
  let f : (Ideal (𝓞 K))⁰ → ℕ := fun I ↦ Ideal.absNorm (I : Ideal (𝓞 K))
  have hfib : ∀ n : ℕ, Countable {I : (Ideal (𝓞 K))⁰ // f I = n} := fun n ↦ by
    have hfin : ({I : (Ideal (𝓞 K))⁰ | f I = n}).Finite :=
      (Ring.HasFiniteQuotients.finite_absNorm_eq n).preimage Subtype.val_injective.injOn
    have : Finite {I : (Ideal (𝓞 K))⁰ // f I = n} := hfin.to_subtype
    infer_instance
  exact (Equiv.sigmaFiberEquiv f).countable_iff.mp inferInstance

/-- Identification of the von Mangoldt ideal term at `P.idealPrimePowerOf k` with the explicit
prime-power term `log N(P) * ψ(P)^(k+1) * N(P)^(-(k+1)s)`. -/
private theorem idealTerm_vonMangoldt_idealPrimePowerOf (ψ : PrimitiveRayClassCharacter K)
    (s : ℂ) (P : HeightOneSpectrum (𝓞 K)) (k : ℕ) :
    TauCeti.idealTerm K
        (TauCeti.IdealArithmeticFunction.vonMangoldtTransform
          ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction) s
        (P.idealPrimePowerOf k : (Ideal (𝓞 K))⁰) =
      (Real.log (Ideal.absNorm P.asIdeal) : ℂ) *
        heckeFinitePlaceValue ψ P ^ (k + 1) *
        ((Ideal.absNorm P.asIdeal : ℝ) ^ (k + 1) : ℂ) ^ (-s) := by
  have hP_prime : Prime P.asIdeal := Ideal.prime_of_isPrime P.ne_bot P.isPrime
  set P0 : (Ideal (𝓞 K))⁰ := ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩
  have hpow_eq : (P.idealPrimePowerOf k : (Ideal (𝓞 K))⁰) = P0 ^ (k + 1) :=
    Subtype.ext (by simp [P0])
  rw [TauCeti.idealTerm_def, hpow_eq,
    TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
    TauCeti.MultiplicativeIdealWeight.vonMangoldtTransform_apply_prime_pow _ hP_prime k.succ_pos]
  have hval : ψ.character.toUnitaryIdealWeight.1 P0 = heckeFinitePlaceValue ψ P := rfl
  have hP0_coe : (P0 : Ideal (𝓞 K)) = P.asIdeal := rfl
  have habs_pow : Ideal.absNorm ((P0 ^ (k + 1) : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) =
      Ideal.absNorm P.asIdeal ^ (k + 1) := by
    rw [SubmonoidClass.coe_pow, map_pow]
  rw [hval, hP0_coe, habs_pow, Nat.cast_pow, div_eq_mul_inv, ← Complex.cpow_neg,
    Nat.succ_eq_add_one]
  push_cast
  ring

/-- Absolute summability of the von Mangoldt series for `ψ` on `Re s = a > 1`. -/
theorem summable_heckeVonMangoldtTerm (ψ : PrimitiveRayClassCharacter K) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun A : (Ideal (𝓞 K))⁰ ↦
      TauCeti.idealTerm K
        (TauCeti.IdealArithmeticFunction.vonMangoldtTransform
          ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction) s A) := by
  set f := ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction
  have habs : TauCeti.idealAbscissaOfAbsConv K f < (s.re : EReal) :=
    TauCeti.idealAbscissaOfAbsConv_lt_re_of_bounded
      (fun A ↦ by
        dsimp only [f]
        rw [TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_apply]
        exact ψ.character.toUnitaryIdealWeight.norm_le_one A) hs
  exact TauCeti.IdealArithmeticFunction.summable_idealTerm_vonMangoldtTransform (f := f) habs

/-- Prime-ideal-power expansion of `logDeriv (heckeL ψ) s` for `Re s > 1` (Equations B.4.2.5–7):
`L'/L(s, ψ) = -∑'_P ∑'_{k : ℕ} log N(P) * ψ(P)^(k+1) * N(P)^(-(k+1)s)`. -/
theorem logDeriv_heckeL_eq_neg_tsum_prime_pow (ψ : PrimitiveRayClassCharacter K) {s : ℂ}
    (hs : 1 < s.re) :
    logDeriv (heckeL ψ) s =
      -∑' P : HeightOneSpectrum (𝓞 K), ∑' k : ℕ,
        (Real.log (Ideal.absNorm P.asIdeal) : ℂ) *
          heckeFinitePlaceValue ψ P ^ (k + 1) *
          ((Ideal.absNorm P.asIdeal : ℝ) ^ (k + 1) : ℂ) ^ (-s) := by
  rw [logDeriv_heckeL_eq_neg_tsum_vonMangoldt ψ hs]
  congr 1
  set f := ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction
  have hsum := summable_heckeVonMangoldtTerm ψ hs
  have hsupp : Function.support (fun A : (Ideal (𝓞 K))⁰ ↦
        TauCeti.idealTerm K (TauCeti.IdealArithmeticFunction.vonMangoldtTransform f) s A) ⊆
      {A : (Ideal (𝓞 K))⁰ | IsPrimePow (A : Ideal (𝓞 K))} := by
    intro A hA
    rw [Function.mem_support, TauCeti.idealTerm_def, div_ne_zero_iff] at hA
    exact ((TauCeti.IdealArithmeticFunction.vonMangoldtTransform_ne_zero_iff _).mp hA.1).1
  rw [TauCeti.tsum_eq_tsum_idealPrimePower_of_support_subset hsum hsupp]
  refine tsum_congr fun P ↦ tsum_congr fun k ↦ ?_
  exact idealTerm_vonMangoldt_idealPrimePowerOf ψ s P k

/-! ### 2. Dominated convergence and vertical Mellin inversion on `Re s = a > 1` -/

/-- Exact evaluation of the finite-place vertical integral against `mellin φ s` on `Re s = a > 1`
(Equations B.4.2.8–B.4.2.10), expressed as a sum over nonzero integral ideals. -/
theorem integral_mellin_mul_logDeriv_heckeL_eq_neg_tsum_ideals (ψ : PrimitiveRayClassCharacter K)
    {φ : ℝ → ℂ} (hφ : IsExpDecaySchwartzOnIoi φ) {a : ℝ} (ha : 1 < a) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, mellin φ ((a : ℂ) + (t : ℂ) * I) *
          logDeriv (heckeL ψ) ((a : ℂ) + (t : ℂ) * I)) =
      -∑' A : (Ideal (𝓞 K))⁰,
        TauCeti.IdealArithmeticFunction.vonMangoldtTransform
          ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction A *
          φ (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) := by
  set f := ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction
  have hsum_a : Summable (fun A : (Ideal (𝓞 K))⁰ ↦
      TauCeti.idealTerm K (TauCeti.IdealArithmeticFunction.vonMangoldtTransform f) (a : ℂ) A) :=
    summable_heckeVonMangoldtTerm ψ (s := (a : ℂ)) (by simpa using ha)
  have hΦ_int : Integrable (fun t : ℝ ↦ mellin φ ((a : ℂ) + (t : ℂ) * I)) :=
    hφ.verticalIntegrable_mellin a
  let F : (Ideal (𝓞 K))⁰ → ℝ → ℂ := fun A t ↦
    mellin φ ((a : ℂ) + (t : ℂ) * I) *
      TauCeti.idealTerm K (TauCeti.IdealArithmeticFunction.vonMangoldtTransform f)
        ((a : ℂ) + (t : ℂ) * I) A
  have hnorm_term : ∀ (A : (Ideal (𝓞 K))⁰) (t : ℝ),
      ‖TauCeti.idealTerm K (TauCeti.IdealArithmeticFunction.vonMangoldtTransform f)
          ((a : ℂ) + (t : ℂ) * I) A‖ =
        ‖TauCeti.idealTerm K (TauCeti.IdealArithmeticFunction.vonMangoldtTransform f) (a : ℂ) A‖ :=
    fun A t ↦ by
      rw [TauCeti.idealTerm_def, TauCeti.idealTerm_def, norm_div, norm_div]
      have hpos : (0 : ℝ) < (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) :=
        Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      simp
  have hF_meas : ∀ A : (Ideal (𝓞 K))⁰, AEStronglyMeasurable (F A) volume := fun A ↦ by
    have hcont : Continuous (F A) := by
      refine (hφ.differentiable_mellin.continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).mul ?_
      simp only [TauCeti.idealTerm_def]
      refine continuous_const.div ?_ (fun t ↦
        Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr
          (Ideal.absNorm_pos_of_nonZeroDivisors A).ne')))
      exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).const_cpow
        (Or.inl (Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A).ne'))
    exact hcont.aestronglyMeasurable
  have hnorm_fin : (∑' A : (Ideal (𝓞 K))⁰, ∫⁻ t : ℝ, ‖F A t‖ₑ) ≠ ⊤ := by
    have hlint : ∀ A : (Ideal (𝓞 K))⁰,
        ∫⁻ t : ℝ, ‖F A t‖ₑ =
          ENNReal.ofReal
              ‖TauCeti.idealTerm K (TauCeti.IdealArithmeticFunction.vonMangoldtTransform f)
                (a : ℂ) A‖ *
            ∫⁻ t : ℝ, ‖mellin φ ((a : ℂ) + (t : ℂ) * I)‖ₑ := fun A ↦ by
      have hpt : ∀ t : ℝ, ‖F A t‖ₑ =
          ENNReal.ofReal
              ‖TauCeti.idealTerm K (TauCeti.IdealArithmeticFunction.vonMangoldtTransform f)
                (a : ℂ) A‖ *
            ‖mellin φ ((a : ℂ) + (t : ℂ) * I)‖ₑ := fun t ↦ by
        dsimp [F]
        rw [eNorm_mul, mul_comm, ← ofReal_norm, hnorm_term A t]
      simp_rw [hpt]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    simp_rw [hlint]
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ hΦ_int.2.ne
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum_a.norm]
    exact ENNReal.ofReal_ne_top
  have hpt_sum : ∀ t : ℝ,
      mellin φ ((a : ℂ) + (t : ℂ) * I) * logDeriv (heckeL ψ) ((a : ℂ) + (t : ℂ) * I) =
        -(∑' A : (Ideal (𝓞 K))⁰, F A t) := fun t ↦ by
    rw [logDeriv_heckeL_eq_neg_tsum_vonMangoldt ψ (by simp [ha]), mul_neg, ← tsum_mul_left]
  simp_rw [hpt_sum]
  have : Countable (Ideal (𝓞 K))⁰ := countable_nonZeroDivisors_ideal
  rw [integral_neg, integral_tsum hF_meas hnorm_fin, mul_neg, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun A ↦ ?_
  have hpos : (0 : ℝ) < (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) :=
    Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A)
  have hrew : (fun t : ℝ ↦ F A t) = fun t : ℝ ↦
      TauCeti.IdealArithmeticFunction.vonMangoldtTransform f A *
        (mellin φ ((a : ℂ) + (t : ℂ) * I) *
          ((Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) : ℂ) ^ (-((a : ℂ) + (t : ℂ) * I))) := by
    funext t
    dsimp [F]
    rw [TauCeti.idealTerm_def, div_eq_mul_inv, ← Complex.cpow_neg]
    ring
  rw [hrew, integral_const_mul, mul_left_comm, hφ.integral_mellin_mul_cpow_neg a hpos]

/-- Exact evaluation of the reflected finite-place vertical integral against `mellin φ (1 - s)` on
`Re s = a > 1` (Equation B.4.2.11), expressed as a sum over nonzero integral ideals. -/
theorem integral_mellin_one_sub_mul_logDeriv_heckeL_eq_neg_tsum_ideals
    (ψ : PrimitiveRayClassCharacter K) {φ : ℝ → ℂ} (hφ : IsExpDecaySchwartzOnIoi φ)
    {a : ℝ} (ha : 1 < a) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, mellin φ (1 - ((a : ℂ) + (t : ℂ) * I)) *
          logDeriv (heckeL ψ) ((a : ℂ) + (t : ℂ) * I)) =
      -∑' A : (Ideal (𝓞 K))⁰,
        TauCeti.IdealArithmeticFunction.vonMangoldtTransform
          ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction A *
          (((Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) : ℂ)⁻¹ *
            φ ((Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ)⁻¹)) := by
  set f := ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction
  have hsum_a : Summable (fun A : (Ideal (𝓞 K))⁰ ↦
      TauCeti.idealTerm K (TauCeti.IdealArithmeticFunction.vonMangoldtTransform f) (a : ℂ) A) :=
    summable_heckeVonMangoldtTerm ψ (s := (a : ℂ)) (by simpa using ha)
  have hΦ1_int : Integrable (fun t : ℝ ↦ mellin φ (1 - ((a : ℂ) + (t : ℂ) * I))) := by
    have h := (hφ.verticalIntegrable_mellin (1 - a)).comp_neg
    refine h.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp [Function.comp_def]
    congr 1; push_cast; ring
  let F : (Ideal (𝓞 K))⁰ → ℝ → ℂ := fun A t ↦
    mellin φ (1 - ((a : ℂ) + (t : ℂ) * I)) *
      TauCeti.idealTerm K (TauCeti.IdealArithmeticFunction.vonMangoldtTransform f)
        ((a : ℂ) + (t : ℂ) * I) A
  have hnorm_term : ∀ (A : (Ideal (𝓞 K))⁰) (t : ℝ),
      ‖TauCeti.idealTerm K (TauCeti.IdealArithmeticFunction.vonMangoldtTransform f)
          ((a : ℂ) + (t : ℂ) * I) A‖ =
        ‖TauCeti.idealTerm K (TauCeti.IdealArithmeticFunction.vonMangoldtTransform f) (a : ℂ) A‖ :=
    fun A t ↦ by
      rw [TauCeti.idealTerm_def, TauCeti.idealTerm_def, norm_div, norm_div]
      have hpos : (0 : ℝ) < (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) :=
        Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      simp
  have hF_meas : ∀ A : (Ideal (𝓞 K))⁰, AEStronglyMeasurable (F A) volume := fun A ↦ by
    have hcont : Continuous (F A) := by
      refine (hφ.differentiable_mellin.continuous.comp
        (continuous_const.sub (continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const)))).mul ?_
      simp only [TauCeti.idealTerm_def]
      refine continuous_const.div ?_ (fun t ↦
        Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr
          (Ideal.absNorm_pos_of_nonZeroDivisors A).ne')))
      exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).const_cpow
        (Or.inl (Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A).ne'))
    exact hcont.aestronglyMeasurable
  have hnorm_fin : (∑' A : (Ideal (𝓞 K))⁰, ∫⁻ t : ℝ, ‖F A t‖ₑ) ≠ ⊤ := by
    have hlint : ∀ A : (Ideal (𝓞 K))⁰,
        ∫⁻ t : ℝ, ‖F A t‖ₑ =
          ENNReal.ofReal
              ‖TauCeti.idealTerm K (TauCeti.IdealArithmeticFunction.vonMangoldtTransform f)
                (a : ℂ) A‖ *
            ∫⁻ t : ℝ, ‖mellin φ (1 - ((a : ℂ) + (t : ℂ) * I))‖ₑ := fun A ↦ by
      have hpt : ∀ t : ℝ, ‖F A t‖ₑ =
          ENNReal.ofReal
              ‖TauCeti.idealTerm K (TauCeti.IdealArithmeticFunction.vonMangoldtTransform f)
                (a : ℂ) A‖ *
            ‖mellin φ (1 - ((a : ℂ) + (t : ℂ) * I))‖ₑ := fun t ↦ by
        dsimp [F]
        rw [eNorm_mul, mul_comm, ← ofReal_norm, hnorm_term A t]
      simp_rw [hpt]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    simp_rw [hlint]
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ hΦ1_int.2.ne
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum_a.norm]
    exact ENNReal.ofReal_ne_top
  have hpt_sum : ∀ t : ℝ,
      mellin φ (1 - ((a : ℂ) + (t : ℂ) * I)) * logDeriv (heckeL ψ) ((a : ℂ) + (t : ℂ) * I) =
        -(∑' A : (Ideal (𝓞 K))⁰, F A t) := fun t ↦ by
    rw [logDeriv_heckeL_eq_neg_tsum_vonMangoldt ψ (by simp [ha]), mul_neg, ← tsum_mul_left]
  simp_rw [hpt_sum]
  have : Countable (Ideal (𝓞 K))⁰ := countable_nonZeroDivisors_ideal
  rw [integral_neg, integral_tsum hF_meas hnorm_fin, mul_neg, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun A ↦ ?_
  have hpos : (0 : ℝ) < (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) :=
    Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A)
  have hrew : (fun t : ℝ ↦ F A t) = fun t : ℝ ↦
      TauCeti.IdealArithmeticFunction.vonMangoldtTransform f A *
        (mellin φ (1 - ((a : ℂ) + (t : ℂ) * I)) *
          ((Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) : ℂ) ^ (-((a : ℂ) + (t : ℂ) * I))) := by
    funext t
    dsimp [F]
    rw [TauCeti.idealTerm_def, div_eq_mul_inv, ← Complex.cpow_neg]
    ring
  rw [hrew, integral_const_mul, mul_left_comm, hφ.integral_mellin_one_sub_mul_cpow_neg a hpos]

/-- Summability of `A ↦ Λ_ψ(A) * φ(N(A))` for any exponentially decaying Schwartz function `φ`. -/
theorem summable_heckeVonMangoldt_mul_eval (ψ : PrimitiveRayClassCharacter K)
    {φ : ℝ → ℂ} (hφ : IsExpDecaySchwartzOnIoi φ) :
    Summable (fun A : (Ideal (𝓞 K))⁰ ↦
      TauCeti.IdealArithmeticFunction.vonMangoldtTransform
        ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction A *
        φ (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ)) := by
  set f := ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction
  obtain ⟨C, hC0, hC⟩ := hφ.exists_norm_iteratedDeriv_le 2 0
  have hsum2 := (summable_heckeVonMangoldtTerm ψ (s := (2 : ℂ)) (by norm_num)).norm.mul_left C
  refine Summable.of_norm_bounded hsum2 fun A ↦ ?_
  have hpos : (0 : ℝ) < (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) :=
    Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A)
  have hge1 : (1 : ℝ) ≤ (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) :=
    Nat.one_le_cast.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A)
  have hφ_bd : ‖φ (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ)‖ ≤
      C * ((Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) ^ (2 : ℝ))⁻¹ := by
    have h0 := hC (Real.log (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ))
    simp only [iteratedDeriv_zero, Real.exp_log hpos] at h0
    rw [abs_of_nonneg (Real.log_nonneg hge1)] at h0
    refine h0.trans_eq ?_
    rw [Real.rpow_def_of_pos hpos, ← Real.exp_neg]
    congr 2; ring
  rw [norm_mul, TauCeti.idealTerm_def, norm_div]
  have hden : ‖((Ideal.absNorm (A : Ideal (𝓞 K)) : ℂ)) ^ (2 : ℂ)‖ =
      (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) ^ (2 : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]; simp
  rw [hden]
  calc ‖TauCeti.IdealArithmeticFunction.vonMangoldtTransform f A‖ *
          ‖φ (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ)‖
      ≤ ‖TauCeti.IdealArithmeticFunction.vonMangoldtTransform f A‖ *
          (C * ((Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) ^ (2 : ℝ))⁻¹) := by
        gcongr
    _ = C * (‖TauCeti.IdealArithmeticFunction.vonMangoldtTransform f A‖ /
          (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) ^ (2 : ℝ)) := by
        rw [div_eq_mul_inv]; ring

/-- Summability of `A ↦ Λ_ψ(A) * N(A)⁻¹ * φ(N(A)⁻¹)` for any exponentially decaying Schwartz `φ`. -/
theorem summable_heckeVonMangoldt_mul_inv_eval (ψ : PrimitiveRayClassCharacter K)
    {φ : ℝ → ℂ} (hφ : IsExpDecaySchwartzOnIoi φ) :
    Summable (fun A : (Ideal (𝓞 K))⁰ ↦
      TauCeti.IdealArithmeticFunction.vonMangoldtTransform
        ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction A *
        (((Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) : ℂ)⁻¹ *
          φ ((Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ)⁻¹))) := by
  have h := summable_heckeVonMangoldt_mul_eval ψ (hφ.comp_inv.smul_rpow (-1))
  refine h.congr fun A ↦ ?_
  rw [Real.rpow_neg_one, Complex.ofReal_inv]

/-- Helper: evaluate the Hecke von Mangoldt transform and `Ideal.absNorm` on a prime power
`P.idealPrimePowerOf k`. -/
private theorem heckeVonMangoldt_idealPrimePowerOf (ψ : PrimitiveRayClassCharacter K)
    (P : HeightOneSpectrum (𝓞 K)) (k : ℕ) :
    TauCeti.IdealArithmeticFunction.vonMangoldtTransform
        ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction (P.idealPrimePowerOf k) =
      (Real.log (Ideal.absNorm P.asIdeal) : ℂ) * heckeFinitePlaceValue ψ P ^ (k + 1) ∧
    Ideal.absNorm ((P.idealPrimePowerOf k : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) =
      Ideal.absNorm P.asIdeal ^ (k + 1) := by
  have hP_prime : Prime P.asIdeal := Ideal.prime_of_isPrime P.ne_bot P.isPrime
  set P0 : (Ideal (𝓞 K))⁰ := ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩
  have hpow_eq : (P.idealPrimePowerOf k : (Ideal (𝓞 K))⁰) = P0 ^ (k + 1) :=
    Subtype.ext (by simp [P0])
  have habs_pow : Ideal.absNorm ((P0 ^ (k + 1) : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) =
      Ideal.absNorm P.asIdeal ^ (k + 1) := by
    rw [SubmonoidClass.coe_pow, map_pow]
  refine ⟨?_, by rw [hpow_eq, habs_pow]⟩
  rw [hpow_eq, TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
    TauCeti.MultiplicativeIdealWeight.vonMangoldtTransform_apply_prime_pow _ hP_prime k.succ_pos]
  have hval : ψ.character.toUnitaryIdealWeight.1 P0 = heckeFinitePlaceValue ψ P := rfl
  have hP0_coe : (P0 : Ideal (𝓞 K)) = P.asIdeal := rfl
  rw [hval, hP0_coe, Nat.succ_eq_add_one]
  ring

/-- Prime-ideal-power form of the direct finite-place vertical integral on `Re s = a > 1`
(Equation B.4.2.10). -/
theorem integral_mellin_mul_logDeriv_heckeL_eq_neg_tsum (ψ : PrimitiveRayClassCharacter K)
    {φ : ℝ → ℂ} (hφ : IsExpDecaySchwartzOnIoi φ) {a : ℝ} (ha : 1 < a) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, mellin φ ((a : ℂ) + (t : ℂ) * I) *
          logDeriv (heckeL ψ) ((a : ℂ) + (t : ℂ) * I)) =
      -∑' P : HeightOneSpectrum (𝓞 K), ∑' k : ℕ,
        (Real.log (Ideal.absNorm P.asIdeal) : ℂ) *
          heckeFinitePlaceValue ψ P ^ (k + 1) *
          φ ((Ideal.absNorm P.asIdeal : ℝ) ^ (k + 1)) := by
  rw [integral_mellin_mul_logDeriv_heckeL_eq_neg_tsum_ideals ψ hφ ha]
  congr 1
  set f := ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction
  have hsum := summable_heckeVonMangoldt_mul_eval ψ hφ
  have hsupp : Function.support (fun A : (Ideal (𝓞 K))⁰ ↦
        TauCeti.IdealArithmeticFunction.vonMangoldtTransform f A *
          φ (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ)) ⊆
      {A : (Ideal (𝓞 K))⁰ | IsPrimePow (A : Ideal (𝓞 K))} := by
    intro A hA
    rw [Function.mem_support, mul_ne_zero_iff] at hA
    exact ((TauCeti.IdealArithmeticFunction.vonMangoldtTransform_ne_zero_iff _).mp hA.1).1
  rw [TauCeti.tsum_eq_tsum_idealPrimePower_of_support_subset hsum hsupp]
  refine tsum_congr fun P ↦ tsum_congr fun k ↦ ?_
  have ⟨hvm, hnorm⟩ := heckeVonMangoldt_idealPrimePowerOf ψ P k
  rw [hvm, hnorm, Nat.cast_pow]

/-- Prime-ideal-power form of the reflected finite-place vertical integral on `Re s = a > 1`
(Equation B.4.2.11). -/
theorem integral_mellin_one_sub_mul_logDeriv_heckeL_eq_neg_tsum (ψ : PrimitiveRayClassCharacter K)
    {φ : ℝ → ℂ} (hφ : IsExpDecaySchwartzOnIoi φ) {a : ℝ} (ha : 1 < a) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, mellin φ (1 - ((a : ℂ) + (t : ℂ) * I)) *
          logDeriv (heckeL ψ) ((a : ℂ) + (t : ℂ) * I)) =
      -∑' P : HeightOneSpectrum (𝓞 K), ∑' k : ℕ,
        (Real.log (Ideal.absNorm P.asIdeal) : ℂ) *
          heckeFinitePlaceValue ψ P ^ (k + 1) *
          (((Ideal.absNorm P.asIdeal : ℝ) ^ (k + 1) : ℂ)⁻¹ *
            φ (((Ideal.absNorm P.asIdeal : ℝ) ^ (k + 1))⁻¹)) := by
  rw [integral_mellin_one_sub_mul_logDeriv_heckeL_eq_neg_tsum_ideals ψ hφ ha]
  congr 1
  set f := ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction
  have hsum := summable_heckeVonMangoldt_mul_inv_eval ψ hφ
  have hsupp : Function.support (fun A : (Ideal (𝓞 K))⁰ ↦
        TauCeti.IdealArithmeticFunction.vonMangoldtTransform f A *
          (((Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) : ℂ)⁻¹ *
            φ ((Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ)⁻¹))) ⊆
      {A : (Ideal (𝓞 K))⁰ | IsPrimePow (A : Ideal (𝓞 K))} := by
    intro A hA
    rw [Function.mem_support, mul_ne_zero_iff] at hA
    exact ((TauCeti.IdealArithmeticFunction.vonMangoldtTransform_ne_zero_iff _).mp hA.1).1
  rw [TauCeti.tsum_eq_tsum_idealPrimePower_of_support_subset hsum hsupp]
  refine tsum_congr fun P ↦ tsum_congr fun k ↦ ?_
  have ⟨hvm, hnorm⟩ := heckeVonMangoldt_idealPrimePowerOf ψ P k
  rw [hvm, hnorm, Nat.cast_pow]
  push_cast
  ring

/-- Critical-line shifted combination of the two finite-place vertical integrals (giving the
exact non-archimedean sum in Theorem B.4.2.2):
using `mellinHalfShift φ` (whose Mellin transform is `s ↦ mellin φ (s - 1/2)`), the combined
finite-place contribution equals
`-∑'_P ∑'_k (log N(P) / N(P)^((k+1)/2)) *`
`  (ψ(P)^(k+1) φ(N(P)^(k+1)) + conj(ψ(P)^(k+1)) φ(N(P)^(-(k+1))))`. -/
theorem nonArchimedeanExplicitTerm_shifted (ψ : PrimitiveRayClassCharacter K)
    {φ : ℝ → ℂ} (hφ : IsExpDecaySchwartzOnIoi φ) {a : ℝ} (ha : 1 < a) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, mellin φ (((a : ℂ) + (t : ℂ) * I) - 1 / 2) *
          logDeriv (heckeL ψ) ((a : ℂ) + (t : ℂ) * I)) +
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, mellin φ ((1 - ((a : ℂ) + (t : ℂ) * I)) - 1 / 2) *
          logDeriv (heckeL ψ⁻¹) ((a : ℂ) + (t : ℂ) * I)) =
      -∑' P : HeightOneSpectrum (𝓞 K), ∑' k : ℕ,
        (((Real.log (Ideal.absNorm P.asIdeal) : ℝ) /
          ((Ideal.absNorm P.asIdeal : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) *
          (heckeFinitePlaceValue ψ P ^ (k + 1) * φ ((Ideal.absNorm P.asIdeal : ℝ) ^ (k + 1)) +
            conj (heckeFinitePlaceValue ψ P ^ (k + 1)) *
              φ (((Ideal.absNorm P.asIdeal : ℝ) ^ (k + 1))⁻¹)) := by
  have h1 := integral_mellin_mul_logDeriv_heckeL_eq_neg_tsum ψ hφ.mellinHalfShift ha
  have h2 := integral_mellin_one_sub_mul_logDeriv_heckeL_eq_neg_tsum ψ⁻¹ hφ.mellinHalfShift ha
  simp_rw [mellin_mellinHalfShift] at h1 h2
  rw [h1, h2]
  -- Combine the two prime-power sums into a single prime-power sum.
  have hsum1_id := summable_heckeVonMangoldt_mul_eval ψ hφ.mellinHalfShift
  have hsum2_id := summable_heckeVonMangoldt_mul_inv_eval ψ⁻¹ hφ.mellinHalfShift
  -- Helper: pull out `N(P)^(-(k+1)/2)` from `mellinHalfShift φ`.
  have hshift_pos (P : HeightOneSpectrum (𝓞 K)) (k : ℕ) :
      mellinHalfShift φ ((Ideal.absNorm P.asIdeal : ℝ) ^ (k + 1)) =
        (((Ideal.absNorm P.asIdeal : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
          φ ((Ideal.absNorm P.asIdeal : ℝ) ^ (k + 1)) := by
    have hq : (0 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) := by
      have := TauCeti.two_le_absNorm_asIdeal_real P; linarith
    rw [mellinHalfShift_def, ← Real.rpow_natCast, ← Real.rpow_mul hq.le,
      show (((k + 1 : ℕ) : ℝ) * -(1 / 2 : ℝ)) = -(((k + 1 : ℕ) : ℝ) / 2) by ring,
      Real.rpow_neg hq.le, Complex.ofReal_inv]
  have hshift_inv (P : HeightOneSpectrum (𝓞 K)) (k : ℕ) :
      (((Ideal.absNorm P.asIdeal : ℝ) ^ (k + 1) : ℂ)⁻¹ *
          mellinHalfShift φ (((Ideal.absNorm P.asIdeal : ℝ) ^ (k + 1))⁻¹)) =
        (((Ideal.absNorm P.asIdeal : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
          φ (((Ideal.absNorm P.asIdeal : ℝ) ^ (k + 1))⁻¹) := by
    have hq : (0 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) := by
      have := TauCeti.two_le_absNorm_asIdeal_real P; linarith
    have hqpow : (0 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) ^ (k + 1) := pow_pos hq _
    rw [mellinHalfShift_def, ← mul_assoc]
    congr 1
    rw [Real.inv_rpow hqpow.le, Real.rpow_neg hqpow.le, inv_inv,
      ← Real.rpow_natCast, ← Real.rpow_mul hq.le,
      show (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ)) = (((k + 1 : ℕ) : ℝ) / 2) by ring]
    have hhalf_sq :
        ((Ideal.absNorm P.asIdeal : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) *
          ((Ideal.absNorm P.asIdeal : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) =
        (Ideal.absNorm P.asIdeal : ℝ) ^ (k + 1) := by
      rw [← Real.rpow_add hq, add_halves, Real.rpow_natCast]
    have hne : (((Ideal.absNorm P.asIdeal : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hq _).ne'
    have hcast : ((Ideal.absNorm P.asIdeal : ℝ) ^ (k + 1) : ℂ) =
        (((Ideal.absNorm P.asIdeal : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
          (((Ideal.absNorm P.asIdeal : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hhalf_sq]; push_cast; rfl
    rw [hcast]
    field_simp [hne]
  -- Summability of the prime-power double sums for combining via `tsum_add`.
  let e : HeightOneSpectrum (𝓞 K) × ℕ → (Ideal (𝓞 K))⁰ :=
    fun p ↦ (TauCeti.idealPrimePowerEquiv p : (Ideal (𝓞 K))⁰)
  have hinj : Function.Injective e :=
    Subtype.val_injective.comp TauCeti.idealPrimePowerEquiv.injective
  have hsum_pair1 : Summable (fun p : HeightOneSpectrum (𝓞 K) × ℕ ↦
      (Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) *
        heckeFinitePlaceValue ψ p.1 ^ (p.2 + 1) *
        mellinHalfShift φ ((Ideal.absNorm p.1.asIdeal : ℝ) ^ (p.2 + 1))) := by
    refine (hsum1_id.comp_injective hinj).congr fun ⟨P, k⟩ ↦ ?_
    dsimp [e]
    rw [HeightOneSpectrum.idealPrimePowerEquiv_apply]
    have ⟨hvm, hnorm⟩ := heckeVonMangoldt_idealPrimePowerOf ψ P k
    rw [hvm, hnorm, Nat.cast_pow]
  have hsum_pair2 : Summable (fun p : HeightOneSpectrum (𝓞 K) × ℕ ↦
      (Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) *
        heckeFinitePlaceValue ψ⁻¹ p.1 ^ (p.2 + 1) *
        (((Ideal.absNorm p.1.asIdeal : ℝ) ^ (p.2 + 1) : ℂ)⁻¹ *
          mellinHalfShift φ (((Ideal.absNorm p.1.asIdeal : ℝ) ^ (p.2 + 1))⁻¹))) := by
    refine (hsum2_id.comp_injective hinj).congr fun ⟨P, k⟩ ↦ ?_
    dsimp [e]
    rw [HeightOneSpectrum.idealPrimePowerEquiv_apply]
    have ⟨hvm, hnorm⟩ := heckeVonMangoldt_idealPrimePowerOf ψ⁻¹ P k
    rw [hvm, hnorm, Nat.cast_pow]; push_cast; ring
  have hsum1_P : Summable (fun P : HeightOneSpectrum (𝓞 K) ↦ ∑' k : ℕ,
      (Real.log (Ideal.absNorm P.asIdeal) : ℂ) *
        heckeFinitePlaceValue ψ P ^ (k + 1) *
        mellinHalfShift φ ((Ideal.absNorm P.asIdeal : ℝ) ^ (k + 1))) :=
    hsum_pair1.prod
  have hsum2_P : Summable (fun P : HeightOneSpectrum (𝓞 K) ↦ ∑' k : ℕ,
      (Real.log (Ideal.absNorm P.asIdeal) : ℂ) *
        heckeFinitePlaceValue ψ⁻¹ P ^ (k + 1) *
        (((Ideal.absNorm P.asIdeal : ℝ) ^ (k + 1) : ℂ)⁻¹ *
          mellinHalfShift φ (((Ideal.absNorm P.asIdeal : ℝ) ^ (k + 1))⁻¹))) :=
    hsum_pair2.prod
  rw [← neg_add, ← hsum1_P.tsum_add hsum2_P]
  congr 1
  refine tsum_congr fun P ↦ ?_
  have hsum1_k : Summable (fun k : ℕ ↦
      (Real.log (Ideal.absNorm P.asIdeal) : ℂ) *
        heckeFinitePlaceValue ψ P ^ (k + 1) *
        mellinHalfShift φ ((Ideal.absNorm P.asIdeal : ℝ) ^ (k + 1))) :=
    hsum_pair1.prod_factor P
  have hsum2_k : Summable (fun k : ℕ ↦
      (Real.log (Ideal.absNorm P.asIdeal) : ℂ) *
        heckeFinitePlaceValue ψ⁻¹ P ^ (k + 1) *
        (((Ideal.absNorm P.asIdeal : ℝ) ^ (k + 1) : ℂ)⁻¹ *
          mellinHalfShift φ (((Ideal.absNorm P.asIdeal : ℝ) ^ (k + 1))⁻¹))) :=
    hsum_pair2.prod_factor P
  rw [← hsum1_k.tsum_add hsum2_k]
  refine tsum_congr fun k ↦ ?_
  rw [hshift_pos P k, hshift_inv P k, heckeFinitePlaceValue_inv, map_pow,
    Complex.ofReal_div, div_eq_mul_inv]
  ring

end TauCeti.LFunctions

end

end
