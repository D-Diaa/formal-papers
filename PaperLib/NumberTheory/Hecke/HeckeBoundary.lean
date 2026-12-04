/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckeWeight
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeIntegral
public import TauCeti.Analysis.Meromorphic.Continuation
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Psi
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.VonMangoldt
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Shift
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.NumberTheory.LSeries.Deriv
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeCharacterL
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Geometry.Lie.Exponential.Units.Complex
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.VonMangoldtCoeff
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.DedekindZeta
import TauCeti.NumberTheory.LFunctions.DedekindZeta.UnitQuotient
import TauCeti.NumberTheory.LFunctions.Mertens
import TauCeti.NumberTheory.LSeries.AbstractFuncEq
import TauCeti.NumberTheory.NumberField.DedekindZeta
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting
import TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
import TauCeti.NumberTheory.NumberField.ResidueDegree

/-!
# Hecke Character Dichotomy, Boundary of `-L_f'/L_f`, and Mertens' Estimate

For any number field `K` (universe-polymorphic) and any Hecke character `χ : HeckeCharacter K`,
this module establishes the norm-one classification, von Mangoldt Dirichlet polynomial bounds,
canonical meromorphic continuation of `L_f(s, χ)`, analyticity of `-L_f'/L_f` along
`Re s ≥ 1`, and Mertens' estimate for norm characters. All results are proved unconditionally
under standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.Hecke.heckeCharVonMangoldt`:
  ideal von Mangoldt transform `Λ_K · χ` twisted by a Hecke character `χ`.
* `PaperLib.NumberTheory.Hecke.heckeCharVonMangoldtPoly`:
  partial Dirichlet polynomial `∑_{N(I) ≤ x} Λ_K(I) χ(I) / N(I)^s`.
* `PaperLib.NumberTheory.Hecke.unitaryHeckeLFunctionMeromorphic`:
  canonical whole-plane meromorphic normal-form continuation of `L_f(s, χ)` from `Re s > 1`.

## Main results

1. **Classification on the norm-one idele class group `C_K¹`** (`IdeleClassGroup.normOne K`):
   * `PaperLib.NumberTheory.Hecke.heckeCharacter_normPow_injective`:
     `z ↦ HeckeCharacter.normPow K z` is injective.
   * `PaperLib.NumberTheory.Hecke.heckeCharacter_trivial_on_normOne_iff`:
     `χ` is trivial on `C_K¹` iff `χ = HeckeCharacter.normPow K z` for some `z : ℂ`.
   * `PaperLib.NumberTheory.Hecke.unitaryHeckeCharacter_trivial_on_normOne_iff` and
     `PaperLib.NumberTheory.Hecke.unitaryHeckeCharacter_nontrivial_on_normOne_iff`: the unitary
     dichotomy (`χ = normPow K (-(I * t₀))` vs `∀ t : ℝ, χ ≠ normPow K (I * t)`).
2. **Coefficient and absolute-convergence majorants**:
   * `PaperLib.NumberTheory.Hecke.norm_normCoeff_heckeCharVonMangoldt_le_primeVonMangoldtCoeff`,
     `PaperLib.NumberTheory.Hecke.primeVonMangoldtCoeff_le_finrank_mul_log`,
     `PaperLib.NumberTheory.Hecke.norm_normCoeff_heckeCharVonMangoldt_le`, and
     `PaperLib.NumberTheory.Hecke.exists_tsum_norm_LSeries_term_heckeCharVonMangoldt_le`.
3. **Analytic boundary of `-L_f'/L_f` (nontrivial and norm-power branches)**:
* `PaperLib.NumberTheory.Hecke.unitaryHeckeLFunction_eq_LSeries`,
  `PaperLib.NumberTheory.Hecke.analyticOnNhd_unitaryHeckeLFunction_of_nontrivial_on_normOne`,
  `PaperLib.NumberTheory.Hecke.unitaryHeckeLFunction_ne_zero_of_one_le_re_of_nontrivial_on_normOne`,
  `PaperLib.NumberTheory.Hecke.analyticAt_neg_logDeriv_unitaryHeckeLFunction`,
  `PaperLib.NumberTheory.Hecke.hasSum_idealTerm_heckeCharVonMangoldt`, and
  `PaperLib.NumberTheory.Hecke.LSeriesHasSum_heckeCharVonMangoldt`.
  * `PaperLib.NumberTheory.Hecke.unitaryHeckeLFunction_normPow_neg_I_eq_dedekindZetaC`,
    `PaperLib.NumberTheory.Hecke.dedekindZetaMulSubOne_ne_zero_of_one_le_re`,
    `PaperLib.NumberTheory.Hecke.analyticAt_neg_logDeriv_dedekindZetaMulSubOne`,
    `PaperLib.NumberTheory.Hecke.neg_logDeriv_dedekindZetaC_eq_add_pole`,
    `PaperLib.NumberTheory.Hecke.LSeriesHasSum_vonMangoldt_eq_neg_logDeriv_dedekindZetaC`, and
    `PaperLib.NumberTheory.Hecke.LSeriesHasSum_heckeCharVonMangoldt_normPow_neg_I`.
4. **Mertens' estimate**:
   * `PaperLib.NumberTheory.Hecke.isBigO_heckeCharVonMangoldtPoly_normPow_sub_log`:
     `∑_{N(I) ≤ x} Λ_K(I) χ_{t₀}(I) / N(I)^(1 + i t₀) - log x = O(1)` as `x → ∞`.

## References

* E. Hecke, *Eine neue Art von Zetafunktionen und ihre Beziehungen zur Verteilung der Primzahlen*,
  Math. Z. **6** (1920), 11--51, doi:10.1007/bf01202991.
* J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften **322**,
  Springer-Verlag, Berlin (1999), doi:10.1007/978-3-662-03983-0.
* H. Davenport, *Multiplicative Number Theory*, 2nd ed., Graduate Texts in Mathematics **74**,
  Springer-Verlag, New York (1980), doi:10.1007/978-1-4757-5927-3.
-/

public noncomputable section

open Asymptotics Complex Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone NumberField.Units Set
  Submodule TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  TauCeti.LFunctions TauCeti.NumberField.mixedEmbedding Topology
open scoped BigOperators NNReal NumberField nonZeroDivisors Pointwise

namespace PaperLib.NumberTheory.Hecke

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Classification of Hecke characters trivial on `IdeleClassGroup.normOne K` -/

/-- The exponential homomorphism `Multiplicative ℝ →ₜ* ℝ≥0ˣ`, `t ↦ exp t`. -/
private def expNNRealUnitsHom : Multiplicative ℝ →ₜ* ℝ≥0ˣ where
  toFun t := Units.mk0 ⟨Real.exp (Multiplicative.toAdd t), (Real.exp_pos _).le⟩
    (NNReal.coe_ne_zero.mp (Real.exp_pos _).ne')
  map_one' := Units.ext (NNReal.eq (by change Real.exp 0 = 1; exact Real.exp_zero))
  map_mul' x y := Units.ext (NNReal.eq (by
    change Real.exp (Multiplicative.toAdd (x * y)) =
      Real.exp (Multiplicative.toAdd x) * Real.exp (Multiplicative.toAdd y)
    rw [toAdd_mul, Real.exp_add]))
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr <|
    (continuous_induced_rng.mpr (Real.continuous_exp.comp continuous_toAdd))

/-- The map `z ↦ HeckeCharacter.normPow K z` from `ℂ` into `HeckeCharacter K` is injective. -/
theorem heckeCharacter_normPow_injective :
    Function.Injective (HeckeCharacter.normPow K) := by
  intro z₁ z₂ h
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hcomp (z : ℂ) :
      (HeckeCharacter.normPow K z).comp ((ideleClassNormSection K w).comp expNNRealUnitsHom) =
        expUnitHom z := by
    refine ContinuousMonoidHom.ext fun t ↦ Units.ext ?_
    obtain ⟨r, rfl⟩ := Multiplicative.ofAdd.surjective t
    rw [ContinuousMonoidHom.comp_toFun, ContinuousMonoidHom.comp_toFun,
      HeckeCharacter.normPow_apply, ideleClassNorm_ideleClassNormSection,
      coe_expUnitHom_complex]
    change (((Real.exp r : ℝ) : ℂ) ^ z) = Complex.exp ((r : ℂ) * z)
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos r).ne'),
      ← Complex.ofReal_log (Real.exp_pos r).le, Real.log_exp]
  exact expUnitHom_injective (by rw [← hcomp z₁, ← hcomp z₂, h])

/-- A Hecke character is trivial on the norm-one idele class group `C_K¹` if and only if it is a
complex power `HeckeCharacter.normPow K z` of the idele class norm. -/
theorem heckeCharacter_trivial_on_normOne_iff (χ : HeckeCharacter K) :
    (∀ c ∈ IdeleClassGroup.normOne K, χ c = 1) ↔
      ∃ z : ℂ, χ = HeckeCharacter.normPow K z := by
  constructor
  · intro htriv
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    obtain ⟨z, hz, -⟩ :=
      existsUnique_eq_expUnitHom_complex
        (χ.comp ((ideleClassNormSection K w).comp expNNRealUnitsHom))
    refine ⟨z, ContinuousMonoidHom.ext fun c ↦ ?_⟩
    set r : ℝ := Real.log ((ideleClassNorm c : ℝ≥0) : ℝ)
    have hsec : expNNRealUnitsHom (.ofAdd r) = ideleClassNorm c :=
      Units.ext (NNReal.eq (Real.exp_log (coe_ideleClassNorm_pos c)))
    have hmem : c * (ideleClassNormSection K w (ideleClassNorm c))⁻¹ ∈
        IdeleClassGroup.normOne K := by
      rw [IdeleClassGroup.mem_normOne_iff, map_mul, map_inv,
        ideleClassNorm_ideleClassNormSection, mul_inv_cancel]
    have hc_eq : χ c = χ (ideleClassNormSection K w (ideleClassNorm c)) := by
      have h1 := htriv _ hmem
      rw [map_mul, map_inv, mul_inv_eq_one] at h1
      exact h1
    apply Units.ext
    rw [hc_eq, ← hsec]
    have hval := congrArg (fun f : Multiplicative ℝ →ₜ* ℂˣ ↦ (f (.ofAdd r) : ℂ)) hz
    rw [ContinuousMonoidHom.comp_toFun, ContinuousMonoidHom.comp_toFun,
      coe_expUnitHom_complex] at hval
    rw [hval, HeckeCharacter.normPow_apply,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (coe_ideleClassNorm_pos c).ne'),
      ← Complex.ofReal_log (coe_ideleClassNorm_pos c).le]
  · rintro ⟨z, rfl⟩ c hc
    apply Units.ext
    rw [HeckeCharacter.normPow_apply, IdeleClassGroup.mem_normOne_iff.mp hc]
    simp

/-- A unitary Hecke character (`χ.shift = 0`) is trivial on `C_K¹` if and only if it equals
`HeckeCharacter.normPow K (-(I * t₀))` for some `t₀ : ℝ`. -/
theorem unitaryHeckeCharacter_trivial_on_normOne_iff {χ : HeckeCharacter K} (hχ : χ.shift = 0) :
    (∀ c ∈ IdeleClassGroup.normOne K, χ c = 1) ↔
      ∃ t₀ : ℝ, χ = HeckeCharacter.normPow K (-(Complex.I * t₀)) := by
  rw [heckeCharacter_trivial_on_normOne_iff]
  constructor
  · rintro ⟨z, rfl⟩
    have hre : z.re = 0 := by simpa [HeckeCharacter.shift_normPow] using hχ
    refine ⟨-z.im, ?_⟩
    congr 1
    apply Complex.ext <;> simp [hre]
  · rintro ⟨t₀, rfl⟩
    exact ⟨-(Complex.I * t₀), rfl⟩

/-- A unitary Hecke character (`χ.shift = 0`) is nontrivial on `C_K¹` if and only if it is not a
purely imaginary power of the idele class norm. -/
theorem unitaryHeckeCharacter_nontrivial_on_normOne_iff {χ : HeckeCharacter K}
    (hχ : χ.shift = 0) :
    (∃ c ∈ IdeleClassGroup.normOne K, χ c ≠ 1) ↔
      ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * t) := by
  have hnot := (unitaryHeckeCharacter_trivial_on_normOne_iff hχ).not
  push Not at hnot
  rw [hnot]
  constructor
  · intro h t
    have hneg := h (-t)
    rwa [show -(Complex.I * ((-t : ℝ) : ℂ)) = Complex.I * (t : ℂ) by push_cast; ring] at hneg
  · intro h t₀
    have hneg := h (-t₀)
    rwa [show Complex.I * ((-t₀ : ℝ) : ℂ) = -(Complex.I * (t₀ : ℂ)) by push_cast; ring] at hneg

/-! ### 2. Hecke von Mangoldt function, Dirichlet polynomial, and coefficient bounds -/

/-- The Hecke von Mangoldt function `I ↦ χ(I) Λ_K(I)` attached to a Hecke character `χ`. -/
def heckeCharVonMangoldt (χ : HeckeCharacter K) : IdealArithmeticFunction K :=
  (heckeMultiplicativeWeight χ).toIdealArithmeticFunction.vonMangoldtTransform

/-- Defining equation of `PaperLib.NumberTheory.Hecke.heckeCharVonMangoldt`. -/
theorem heckeCharVonMangoldt_def (χ : HeckeCharacter K) :
    heckeCharVonMangoldt χ =
      (heckeMultiplicativeWeight χ).toIdealArithmeticFunction.vonMangoldtTransform :=
  (rfl)

/-- `heckeCharVonMangoldt χ` vanishes on ideals that are not prime powers. -/
@[simp]
theorem heckeCharVonMangoldt_eq_zero_of_not_isPrimePow (χ : HeckeCharacter K) {I : (Ideal (𝓞 K))⁰}
    (hI : ¬ IsPrimePow (I : Ideal (𝓞 K))) : heckeCharVonMangoldt χ I = 0 := by
  rw [heckeCharVonMangoldt_def, IdealArithmeticFunction.vonMangoldtTransform_apply,
    IdealArithmeticFunction.vonMangoldt_eq_zero_of_not_isPrimePow hI, mul_zero]

/-- `heckeCharVonMangoldt χ` vanishes on ideals not coprime to `χ.finiteConductor`. -/
theorem heckeCharVonMangoldt_eq_zero_of_not_isCoprimeTo (χ : HeckeCharacter K) {I : (Ideal (𝓞 K))⁰}
    (hI : ¬ (finiteConductorModulus χ).IsCoprimeTo (I : Ideal (𝓞 K))) :
    heckeCharVonMangoldt χ I = 0 := by
  rw [heckeCharVonMangoldt_def, IdealArithmeticFunction.vonMangoldtTransform_apply,
    MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
    heckeMultiplicativeWeight_apply_of_not_isCoprimeTo χ hI, zero_mul]

/-- The partial Hecke von Mangoldt Dirichlet polynomial
`∑_{N(I) ≤ x} heckeCharVonMangoldt χ I / N(I)^s`. -/
def heckeCharVonMangoldtPoly (χ : HeckeCharacter K) (s : ℂ) (x : ℝ) : ℂ :=
  ∑ I ∈ idealsLE K x, heckeCharVonMangoldt χ I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s

/-- Defining equation of `PaperLib.NumberTheory.Hecke.heckeCharVonMangoldtPoly`. -/
theorem heckeCharVonMangoldtPoly_def (χ : HeckeCharacter K) (s : ℂ) (x : ℝ) :
    heckeCharVonMangoldtPoly χ s x =
      ∑ I ∈ idealsLE K x, heckeCharVonMangoldt χ I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s :=
  (rfl)

/-- For cutoffs `x < 1`, the partial Hecke von Mangoldt Dirichlet polynomial vanishes. -/
@[simp]
theorem heckeCharVonMangoldtPoly_eq_zero_of_lt_one (χ : HeckeCharacter K) (s : ℂ) {x : ℝ}
    (hx : x < 1) : heckeCharVonMangoldtPoly χ s x = 0 := by
  rw [heckeCharVonMangoldtPoly_def, idealsLE_eq_empty_of_lt_one hx, Finset.sum_empty]

/-- Regrouping `heckeCharVonMangoldtPoly χ s x` by absolute norm into a partial Dirichlet polynomial
over `n ∈ Finset.Icc 1 ⌊x⌋₊`. -/
theorem heckeCharVonMangoldtPoly_eq_sum_Icc_normCoeff (χ : HeckeCharacter K) (s : ℂ) (x : ℝ) :
    heckeCharVonMangoldtPoly χ s x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, normCoeff K (heckeCharVonMangoldt χ) n / (n : ℂ) ^ s := by
  let f : IdealArithmeticFunction K :=
    fun I ↦ heckeCharVonMangoldt χ I * ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s)⁻¹
  have hpoly : heckeCharVonMangoldtPoly χ s x = idealSummatory K f x := by
    rw [heckeCharVonMangoldtPoly_def, idealSummatory_apply]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    simp [f, div_eq_mul_inv]
  rw [hpoly, idealSummatory_eq_sum_Icc_normCoeff]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hn := normCoeff_fun_mul_comp_absNorm K (heckeCharVonMangoldt χ) (fun m ↦ ((m : ℂ) ^ s)⁻¹) n
  simpa [f, div_eq_mul_inv] using hn

/-- Evaluation of `heckeMultiplicativeWeight` on `HeckeCharacter.normPow K (-(I * t₀))`. -/
private theorem heckeMultiplicativeWeight_normPow_neg_I (t₀ : ℝ) (I : (Ideal (𝓞 K))⁰) :
    heckeMultiplicativeWeight (HeckeCharacter.normPow K (-(Complex.I * t₀)))
        (I : Ideal (𝓞 K)) =
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (Complex.I * t₀) := by
  have hshift1 : (1 : HeckeCharacter K).shift = 0 := HeckeCharacter.shift_one
  have hcast : -(Complex.I * (t₀ : ℂ)) = Complex.I * ((-t₀ : ℝ) : ℂ) := by push_cast; ring
  have hw := unitaryHeckeWeight_mul_normPow (1 : HeckeCharacter K) hshift1 (-t₀)
  rw [unitaryHeckeWeight_one] at hw
  have hval := congrArg (fun w : UnitaryIdealWeight K ↦ w.1 (I : Ideal (𝓞 K))) hw
  have hne : (I : Ideal (𝓞 K)) ≠ ⊥ := by
    simpa [Ideal.zero_eq_bot] using nonZeroDivisors.coe_ne_zero I
  rw [val_unitaryHeckeWeight, UnitaryIdealWeight.val_normTwist,
    MultiplicativeIdealWeight.normTwist_apply, UnitaryIdealWeight.val_one,
    MultiplicativeIdealWeight.one_apply, ite_eq_right hne, one_mul, one_mul] at hval
  have hneg : -(Complex.I * ((-t₀ : ℝ) : ℂ)) = Complex.I * (t₀ : ℂ) := by push_cast; ring
  rw [hcast, hval, hneg]

/-- For the purely imaginary norm character `normPow K (-(I * t₀))`, the Hecke von Mangoldt
Dirichlet polynomial at `s` equals the untwisted ideal von Mangoldt Dirichlet polynomial at
`s - I * t₀`. -/
theorem heckeCharVonMangoldtPoly_normPow_neg_I (t₀ : ℝ) (s : ℂ) (x : ℝ) :
    heckeCharVonMangoldtPoly (HeckeCharacter.normPow K (-(Complex.I * t₀))) s x =
      ∑ I ∈ idealsLE K x,
        IdealArithmeticFunction.vonMangoldt I /
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (s - Complex.I * t₀) := by
  rw [heckeCharVonMangoldtPoly_def]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hN0 : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors I)
  rw [heckeCharVonMangoldt_def, IdealArithmeticFunction.vonMangoldtTransform_apply,
    MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
    heckeMultiplicativeWeight_normPow_neg_I t₀ I,
    sub_eq_add_neg, Complex.cpow_add _ _ hN0, Complex.cpow_neg]
  have hcpow0 : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (Complex.I * t₀) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hN0)
  field_simp [hcpow0]

/-- For any unitary Hecke character `χ`, the norm of `normCoeff K (heckeCharVonMangoldt χ) n` is
bounded by `primeVonMangoldtCoeff K Set.univ n`. -/
theorem norm_normCoeff_heckeCharVonMangoldt_le_primeVonMangoldtCoeff {χ : HeckeCharacter K}
    (hχ : χ.shift = 0) (n : ℕ) :
    ‖normCoeff K (heckeCharVonMangoldt χ) n‖ ≤ primeVonMangoldtCoeff K Set.univ n := by
  rw [normCoeff_eq_sum_normFiber, primeVonMangoldtCoeff_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ ↦ ?_)
  rw [heckeCharVonMangoldt_def, IdealArithmeticFunction.vonMangoldtTransform_apply,
    MultiplicativeIdealWeight.toIdealArithmeticFunction_apply, norm_mul,
    primeVonMangoldtWeight_univ]
  have hw : ‖heckeMultiplicativeWeight χ (I : Ideal (𝓞 K))‖ ≤ 1 := by
    simpa only [val_unitaryHeckeWeight] using
      (unitaryHeckeWeight χ hχ).norm_le_one (I : Ideal (𝓞 K))
  have hΛ : ‖(IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) I‖ =
      ((IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) I).re := by
    have hre := IdealArithmeticFunction.vonMangoldt_re_nonneg (K := K) (A := I)
    have him := IdealArithmeticFunction.vonMangoldt_im (K := K) (A := I)
    have hcoe : (IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) I =
        (((IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) I).re : ℂ) :=
      Complex.ext rfl (by simp [him])
    conv_lhs => rw [hcoe]
    rw [Complex.norm_real, Real.norm_of_nonneg hre]
  rw [hΛ]
  exact mul_le_of_le_one_left (IdealArithmeticFunction.vonMangoldt_re_nonneg (K := K)) hw

/-- Every von Mangoldt coefficient `primeVonMangoldtCoeff K Set.univ n` for `1 ≤ n` is bounded by
`[K : ℚ] * log n`. -/
theorem primeVonMangoldtCoeff_le_finrank_mul_log {n : ℕ} (hn : 1 ≤ n) :
    primeVonMangoldtCoeff K Set.univ n ≤ (Module.finrank ℚ K : ℝ) * Real.log n := by
  classical
  by_cases hpp : IsPrimePow n
  · obtain ⟨p, m, hp_nat, hm_pos, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp_nat.one_le)
    let F : Finset ((Ideal (𝓞 K))⁰) :=
      (normFiber K (p ^ m)).filter fun I ↦ IsPrimePow (I : Ideal (𝓞 K))
    have hsum_eq : primeVonMangoldtCoeff K Set.univ (p ^ m) =
        ∑ I ∈ F, primeVonMangoldtWeight K Set.univ I := by
      rw [primeVonMangoldtCoeff_apply]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun I hI hnot ↦ ?_).symm
      exact primeVonMangoldtWeight_eq_zero_of_not_isPrimePow fun hpp ↦
        hnot (Finset.mem_filter.mpr ⟨hI, hpp⟩)
    rcases F.eq_empty_or_nonempty with hFempty | ⟨I₀, hI₀⟩
    · rw [hsum_eq, hFempty, Finset.sum_empty]
      rw [Nat.cast_pow, Real.log_pow]
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hlogp)
    · have hI₀pp : IsPrimePow (I₀ : Ideal (𝓞 K)) := (Finset.mem_filter.mp hI₀).2
      let P₀ : HeightOneSpectrum (𝓞 K) := primePowerBase ⟨I₀, hI₀pp⟩
      let baseOf : ((Ideal (𝓞 K))⁰) → HeightOneSpectrum (𝓞 K) := fun I ↦
        if h : IsPrimePow (I : Ideal (𝓞 K)) then primePowerBase ⟨I, h⟩ else P₀
      have hbase_inj : Set.InjOn baseOf (F : Set ((Ideal (𝓞 K))⁰)) := by
        intro I hI J hJ hEq
        obtain ⟨hIN, hIpp⟩ := Finset.mem_filter.mp hI
        obtain ⟨hJN, hJpp⟩ := Finset.mem_filter.mp hJ
        have hNI : Ideal.absNorm (I : Ideal (𝓞 K)) = p ^ m := (mem_normFiber K).mp hIN
        have hNJ : Ideal.absNorm (J : Ideal (𝓞 K)) = p ^ m := (mem_normFiber K).mp hJN
        have hbase_eq : primePowerBase ⟨I, hIpp⟩ = primePowerBase ⟨J, hJpp⟩ := by
          simpa [baseOf, hIpp, hJpp] using hEq
        have hpow_eq : Ideal.absNorm (primePowerBase ⟨I, hIpp⟩).asIdeal ^
              primePowerExponent ⟨I, hIpp⟩ =
            Ideal.absNorm (primePowerBase ⟨I, hIpp⟩).asIdeal ^
              primePowerExponent ⟨J, hJpp⟩ := by
          rw [← absNorm_eq_absNorm_primePowerBase_pow ⟨I, hIpp⟩, hbase_eq,
            ← absNorm_eq_absNorm_primePowerBase_pow ⟨J, hJpp⟩, hNI, hNJ]
        have hexp_eq : primePowerExponent ⟨I, hIpp⟩ = primePowerExponent ⟨J, hJpp⟩ :=
          Nat.pow_right_injective (by exact_mod_cast two_le_absNorm_asIdeal_real _) hpow_eq
        exact congrArg Subtype.val
          (idealPrimePower_eq_of_base_eq_of_exponent_eq hbase_eq hexp_eq)
      have hbase_below (I : (Ideal (𝓞 K))⁰) (hI : I ∈ F) :
          rationalPrimeBelow (baseOf I) = p := by
        obtain ⟨hIN, hIpp⟩ := Finset.mem_filter.mp hI
        have hNI : Ideal.absNorm (I : Ideal (𝓞 K)) = p ^ m := (mem_normFiber K).mp hIN
        set P : HeightOneSpectrum (𝓞 K) := primePowerBase ⟨I, hIpp⟩
        have hbase_val : baseOf I = P := dite_eq_left hIpp
        rw [hbase_val]
        have hpow : rationalPrimeBelow P ^
            (Ideal.inertiaDeg P.asIdeal ℤ * primePowerExponent ⟨I, hIpp⟩) = p ^ m := by
          rw [pow_mul, ← absNorm_eq_rationalPrimeBelow_pow,
            ← absNorm_eq_absNorm_primePowerBase_pow ⟨I, hIpp⟩, hNI]
        have hdvd : rationalPrimeBelow P ∣ p := by
          have hpos : 0 < Ideal.inertiaDeg P.asIdeal ℤ * primePowerExponent ⟨I, hIpp⟩ :=
            Nat.mul_pos (Ideal.inertiaDeg_pos P.asIdeal ℤ) (primePowerExponent_pos ⟨I, hIpp⟩)
          have h1 : rationalPrimeBelow P ∣ p ^ m := by
            rw [← hpow]; exact dvd_pow_self _ hpos.ne'
          exact (prime_rationalPrimeBelow P).dvd_of_dvd_pow h1
        exact ((Nat.dvd_prime hp_nat).mp hdvd).resolve_left (prime_rationalPrimeBelow P).ne_one
      have hterm_le (I : (Ideal (𝓞 K))⁰) (hI : I ∈ F) :
          primeVonMangoldtWeight K Set.univ I ≤ Real.log ((p ^ m : ℕ) : ℝ) := by
        obtain ⟨hIN, _⟩ := Finset.mem_filter.mp hI
        have hNI : Ideal.absNorm (I : Ideal (𝓞 K)) = p ^ m := (mem_normFiber K).mp hIN
        rw [primeVonMangoldtWeight_univ]
        have h1 := IdealArithmeticFunction.norm_vonMangoldt_le_log I
        rw [hNI] at h1
        exact (Complex.re_le_norm _).trans h1
      have hcard_le : F.card ≤ Module.finrank ℚ K := by
        have himg : (F.image baseOf).card = F.card := Finset.card_image_of_injOn hbase_inj
        rw [← himg]
        have hfilt : (F.image baseOf).filter (fun 𝔮 ↦ rationalPrimeBelow 𝔮 = p) =
            F.image baseOf := by
          rw [Finset.filter_eq_self]
          intro 𝔮 h𝔮
          obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp h𝔮
          exact hbase_below I hI
        rw [← hfilt]
        exact card_filter_rationalPrimeBelow_le_finrank (F.image baseOf) p
      rw [hsum_eq]
      calc ∑ I ∈ F, primeVonMangoldtWeight K Set.univ I
          ≤ ∑ _I ∈ F, Real.log ((p ^ m : ℕ) : ℝ) := Finset.sum_le_sum hterm_le
        _ = (F.card : ℝ) * Real.log ((p ^ m : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Module.finrank ℚ K : ℝ) * Real.log ((p ^ m : ℕ) : ℝ) := by
            refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) ?_
            rw [Nat.cast_pow, Real.log_pow]
            exact mul_nonneg (Nat.cast_nonneg _) hlogp
  · rw [primeVonMangoldtCoeff_eq_zero_of_not_isPrimePow Set.univ hpp]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn))

/-- For any unitary Hecke character `χ` and `1 ≤ n`,
`‖normCoeff K (heckeCharVonMangoldt χ) n‖ ≤ [K : ℚ] * log n`. -/
theorem norm_normCoeff_heckeCharVonMangoldt_le {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖normCoeff K (heckeCharVonMangoldt χ) n‖ ≤ (Module.finrank ℚ K : ℝ) * Real.log n :=
  (norm_normCoeff_heckeCharVonMangoldt_le_primeVonMangoldtCoeff hχ n).trans
    (primeVonMangoldtCoeff_le_finrank_mul_log hn)

/-- Absolute-convergence pole bound on `(1, 2]` for the Dirichlet series of
`heckeCharVonMangoldt χ`: there exists `C > 0` such that for all `σ ∈ (1, 2]`, the series is
`LSeriesSummable` at `σ` and
`∑' n, ‖LSeries.term (normCoeff K (heckeCharVonMangoldt χ)) σ n‖ ≤ C / (σ - 1)`. -/
theorem exists_tsum_norm_LSeries_term_heckeCharVonMangoldt_le {χ : HeckeCharacter K}
    (hχ : χ.shift = 0) :
    ∃ C > 0, ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      LSeriesSummable (normCoeff K (heckeCharVonMangoldt χ)) (σ : ℂ) ∧
        ∑' n : ℕ, ‖LSeries.term (normCoeff K (heckeCharVonMangoldt χ)) (σ : ℂ) n‖ ≤
          C / (σ - 1) := by
  obtain ⟨G, hG_cont, hG_eq⟩ := exists_continuousOn_eq_neg_deriv_dedekindZeta_div_sub K
  have hcomp : IsCompact (Set.Icc (1 : ℝ) 2) := isCompact_Icc
  have hcont_real : ContinuousOn (fun σ : ℝ ↦ ‖G (σ : ℂ)‖) (Set.Icc 1 2) := by
    refine ContinuousOn.norm (hG_cont.comp Complex.continuous_ofReal.continuousOn fun σ hσ ↦ ?_)
    simpa using hσ.1
  obtain ⟨M, hM⟩ := (hcomp.image_of_continuousOn hcont_real).bddAbove
  set M₀ : ℝ := max M 0
  refine ⟨1 + M₀, by positivity, fun σ hσ1 hσ2 ↦ ?_⟩
  have hσ_re : 1 < (σ : ℂ).re := by simpa using hσ1
  have hsum_univ := LSeriesHasSum_primeVonMangoldtCoeff_univ (K := K) hσ_re
  have hterm_le (n : ℕ) :
      ‖LSeries.term (normCoeff K (heckeCharVonMangoldt χ)) (σ : ℂ) n‖ ≤
        (primeVonMangoldtCoeff K Set.univ n : ℝ) / (n : ℝ) ^ σ := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.ofReal_re]
      exact div_le_div_of_nonneg_right
        (norm_normCoeff_heckeCharVonMangoldt_le_primeVonMangoldtCoeff hχ n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) σ)
  have hsum_real :
      HasSum (fun n : ℕ ↦ (primeVonMangoldtCoeff K Set.univ n : ℝ) / (n : ℝ) ^ σ)
        ((-deriv (dedekindZeta K) (σ : ℂ) / dedekindZeta K (σ : ℂ)).re) := by
    have hre := Complex.reCLM.hasSum hsum_univ
    refine hre.congr_fun fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, ← Complex.ofReal_natCast,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_div]
      simp
  have hsum_norm : Summable (fun n : ℕ ↦
      ‖LSeries.term (normCoeff K (heckeCharVonMangoldt χ)) (σ : ℂ) n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hsum_real.summable
  refine ⟨hsum_norm.of_norm, ?_⟩
  have hG_le : ‖G (σ : ℂ)‖ ≤ M₀ := (hM ⟨σ, ⟨hσ1.le, hσ2⟩, rfl⟩).trans (le_max_left M 0)
  have hre_eq : (-deriv (dedekindZeta K) (σ : ℂ) / dedekindZeta K (σ : ℂ)).re =
      1 / (σ - 1) + (G (σ : ℂ)).re := by
    have h1 := hG_eq (σ : ℂ) hσ_re
    have h2 : -deriv (dedekindZeta K) (σ : ℂ) / dedekindZeta K (σ : ℂ) =
        1 / ((σ : ℂ) - 1) + G (σ : ℂ) := by linear_combination -h1
    rw [h2, Complex.add_re]
    congr 1
    rw [show (1 : ℂ) / ((σ : ℂ) - 1) = ((1 / (σ - 1) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  have htsum_le :
      ∑' n : ℕ, ‖LSeries.term (normCoeff K (heckeCharVonMangoldt χ)) (σ : ℂ) n‖ ≤
        ∑' n : ℕ, (primeVonMangoldtCoeff K Set.univ n : ℝ) / (n : ℝ) ^ σ :=
    hsum_norm.tsum_le_tsum hterm_le hsum_real.summable
  rw [hsum_real.tsum_eq, hre_eq] at htsum_le
  have hσ_sub_pos : 0 < σ - 1 := sub_pos.mpr hσ1
  have hσ_sub_le : σ - 1 ≤ 1 := by linarith
  have hM_le : M₀ ≤ M₀ / (σ - 1) := by
    rw [le_div_iff₀ hσ_sub_pos]
    exact mul_le_of_le_one_right (le_max_right M 0) hσ_sub_le
  calc ∑' n : ℕ, ‖LSeries.term (normCoeff K (heckeCharVonMangoldt χ)) (σ : ℂ) n‖
      ≤ 1 / (σ - 1) + (G (σ : ℂ)).re := htsum_le
    _ ≤ 1 / (σ - 1) + ‖G (σ : ℂ)‖ := add_le_add_right (Complex.re_le_norm _) _
    _ ≤ 1 / (σ - 1) + M₀ := add_le_add_right hG_le _
    _ ≤ 1 / (σ - 1) + M₀ / (σ - 1) := add_le_add_right hM_le _
    _ = (1 + M₀) / (σ - 1) := by ring

/-! ### 3. Canonical finite Hecke L-function and analytic boundary of `-L_f'/L_f` -/

/-- The canonical finite Hecke L-function of a unitary Hecke character `χ`, defined as the
canonical whole-plane meromorphic continuation (`meromorphicContinuation 1`) of its L-series
from `Re s > 1`. -/
def unitaryHeckeLFunctionMeromorphic (χ : HeckeCharacter K) (hχ : χ.shift = 0) : ℂ → ℂ :=
  meromorphicContinuation 1
    (LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction))

/-- Defining equation of `PaperLib.NumberTheory.Hecke.unitaryHeckeLFunctionMeromorphic`. -/
theorem unitaryHeckeLFunction_def (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    unitaryHeckeLFunctionMeromorphic χ hχ =
      meromorphicContinuation 1
        (LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction)) :=
  (rfl)

/-- Every ideal class in `ClassGroup (𝓞 K)` has an integral ideal representative coprime to
`χ.finiteConductor`. -/
private theorem exists_rep_coprime_aux (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) :
    ∃ J : (Ideal (𝓞 K))⁰, (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K)) ∧
      ClassGroup.mk0 J = c := by
  obtain ⟨r, rfl⟩ := rayClassToClassGroup_surjective (finiteConductorModulus χ) c
  obtain ⟨J, rfl⟩ := idealClass_surjective (finiteConductorModulus χ) r
  have hcop : (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K)) :=
    Modulus.mem_integralIdealsPrimeTo.mp J.2
  refine ⟨⟨J.1, mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp hcop).1⟩, hcop, ?_⟩
  rw [idealClass_apply, rayClassToClassGroup_rayClassMk, ← ClassGroup.mk_mk0 (K := K)]
  congr 1
  apply Units.ext
  exact (NumberFieldArithmetic.coe_integralIdealsAwayHom
    (finiteConductorModulus χ).support J).symm

/-- `heckeGammaFactor p m v` is meromorphic on the whole complex plane. -/
private theorem meromorphic_heckeGammaFactor
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) :
    Meromorphic (heckeGammaFactor p m v) := by
  intro s
  have hfun : heckeGammaFactor p m v = fun z : ℂ ↦ ∏ w : InfinitePlace K,
      Gammaℝ ((mult w : ℂ) * (z - Complex.I * (v w : ℂ)) + (harmonicPlaceDeg p m w : ℂ)) :=
    funext (heckeGammaFactor_def p m v)
  rw [hfun]
  refine MeromorphicAt.fun_prod fun w _ ↦ ?_
  have hlin : AnalyticAt ℂ
      (fun z : ℂ ↦ (mult w : ℂ) * (z - Complex.I * (v w : ℂ)) + (harmonicPlaceDeg p m w : ℂ))
      s := by
    fun_prop
  exact (TauCeti.meromorphic_Gammaℝ _).comp_analyticAt hlin

private def boundaryCosetDualWeight (L M : Submodule ℤ (mixedSpace K))
    [Fintype (M ⧸ L.comap M.subtype)] (c : M → ℂ) (ξ : mixedSpace K) : ℂ :=
  ∑ q : M ⧸ L.comap M.subtype,
    c q.out * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (mixedInner K (q.out : mixedSpace K) ξ : ℂ))

private theorem norm_boundaryCosetDualWeight_le (L M : Submodule ℤ (mixedSpace K))
    [Fintype (M ⧸ L.comap M.subtype)] (c : M → ℂ) (ξ : mixedSpace K) :
    ‖boundaryCosetDualWeight L M c ξ‖ ≤ ∑ q : M ⧸ L.comap M.subtype, ‖c q.out‖ := by
  unfold boundaryCosetDualWeight
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
  rw [norm_mul, Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I *
      (mixedInner K (q.out : mixedSpace K) ξ : ℂ)).re = 0 := by
    simp [Complex.mul_re]
  rw [hre, Real.exp_zero, mul_one]

/-- For a normalized unitary Hecke character (`χ.shift = 0`, `heckeAvgImShift χ = 0`), its
L-series admits a whole-plane meromorphic continuation that is analytic on `{s | 1 < s.re}`. -/
private theorem exists_meromorphic_LSeries_normalized
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0) :
    ∃ g : ℂ → ℂ, Meromorphic g ∧ AnalyticOnNhd ℂ g {s : ℂ | 1 < s.re} ∧
      Set.EqOn g
        (LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction))
        {s : ℂ | 1 < s.re} := by
  classical
  have boundaryCoset_pois :
      ∀ (p : {w : InfinitePlace K // w.IsReal} → Bool)
        (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
        {L : Submodule ℤ (mixedSpace K)} [DiscreteTopology L] [IsZLattice ℝ L]
        {y : realSpace K}, (∀ w, 0 < y w) → ∀ a : mixedSpace K,
        (∑' ℓ : L, archGaussianHarmonic p m y (a + (ℓ : mixedSpace K))) =
          (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
            (∏ w : InfinitePlace K, ((y w : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
            (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) *
            ∑' ξ : mixedDual K L,
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                (mixedInner K a (ξ : mixedSpace K) : ℂ)) *
                archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K) := by
    intro p m L _ _ y hy a
    have h1 := tsum_eq_tsum_mixedDual_mixedFourier K L (archGaussianHarmonicSchwartz p m y hy) a
    simp only [archGaussianHarmonicSchwartz_apply] at h1
    rw [h1]
    have h2 : (fun ξ : mixedDual K L ↦
        mixedFourier K (archGaussianHarmonic p m y) (ξ : mixedSpace K) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (mixedInner K a (ξ : mixedSpace K) : ℂ))) =
        fun ξ : mixedDual K L ↦
          ((-Complex.I) ^ harmonicDeg p m *
            (∏ w : InfinitePlace K, ((y w : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
            (archNorm y : ℂ) ^ (-(1 / 2 : ℂ))) *
            (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              (mixedInner K a (ξ : mixedSpace K) : ℂ)) *
              archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K)) := by
      funext ξ; rw [mixedFourier_archGaussianHarmonic p m y hy]; ring
    have hf_eq : ⇑(archGaussianHarmonicSchwartz p m y hy) = archGaussianHarmonic p m y :=
      funext fun x ↦ archGaussianHarmonicSchwartz_apply p m y hy x
    rw [hf_eq, h2, tsum_mul_left]; ring
  have boundaryWeightedLatticeTheta_inv :
      ∀ (p : {w : InfinitePlace K // w.IsReal} → Bool)
        (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
        (v : InfinitePlace K → ℝ) {L M : Submodule ℤ (mixedSpace K)}
        [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
        (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
        {c : M → ℂ}, (∀ (x : M) (ℓ : L), c (x + ⟨ℓ.1, hLM ℓ.2⟩) = c x) →
        ∀ {y : realSpace K}, (∀ w, 0 < y w) →
        weightedLatticeTheta p m v M c y =
          (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) *
            ((ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
              weightedLatticeTheta p m (-v) (mixedDual K L)
                (fun ξ ↦ boundaryCosetDualWeight L M c (ξ : mixedSpace K)) y⁻¹) := by
    intro p m v L M _ _ _ hLM _ c hc_per y hy
    let Q := M ⧸ L.comap M.subtype
    have hc_bdd : ∃ B ≥ 0, ∀ x : M, ‖c x‖ ≤ B := by
      refine ⟨∑ q : Q, ‖c q.out‖, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun x ↦ ?_⟩
      set q : Q := Submodule.Quotient.mk x
      have hdiff : x - q.out ∈ L.comap M.subtype := by
        rw [← Submodule.Quotient.eq]; exact (Submodule.Quotient.mk_out q).symm
      have heq : c x = c q.out := by
        have hx : x = q.out + ⟨(x - q.out : M).1, hLM hdiff⟩ := Subtype.ext (by simp)
        conv_lhs => rw [hx]
        exact hc_per q.out ⟨(x - q.out : M).1, hdiff⟩
      rw [heq]
      exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (c i.out)) (Finset.mem_univ q)
    obtain ⟨B, -, hB⟩ := hc_bdd
    let e : Q × L ≃ M :=
      { toFun := fun z ↦ z.1.out + ⟨z.2.1, hLM z.2.2⟩
        invFun := fun x ↦
          (Submodule.Quotient.mk x,
            ⟨(x - (Submodule.Quotient.mk (p := L.comap M.subtype) x).out : M).1, by
              have hmem : x - (Submodule.Quotient.mk (p := L.comap M.subtype) x).out ∈
                  L.comap M.subtype := by
                rw [← Submodule.Quotient.eq]; exact (Submodule.Quotient.mk_out _).symm
              exact hmem⟩)
        left_inv := fun ⟨q, ℓ⟩ ↦ by
          have hmk : Submodule.Quotient.mk (p := L.comap M.subtype)
              (q.out + ⟨ℓ.1, hLM ℓ.2⟩) = q := by
            have hℓ0 : Submodule.Quotient.mk (p := L.comap M.subtype) ⟨ℓ.1, hLM ℓ.2⟩ = 0 :=
              (Submodule.Quotient.mk_eq_zero _).mpr ℓ.2
            rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_out, hℓ0, add_zero]
          exact Prod.ext hmk (Subtype.ext (by simp [hmk]))
        right_inv := fun x ↦ Subtype.ext (by simp) }
    have hsum_M : Summable fun x : M ↦ c x * archGaussianHarmonic p m y (x : mixedSpace K) := by
      have hW : archWeight p m v y ≠ 0 := by
        rw [archWeight_def, Finset.prod_ne_zero_iff]
        intro w _
        exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (hy w).ne'))
      exact ((summable_weighted_archGaussianHarmonic p m v M hB hy).mul_left
        (archWeight p m v y)⁻¹).congr fun x ↦ by field_simp [hW]
    have hsum_QL : Summable fun z : Q × L ↦
        c (e z) * archGaussianHarmonic p m y ((e z : M) : mixedSpace K) :=
      (e.summable_iff).mpr hsum_M
    have htsum_split :
        (∑' x : M, c x * archGaussianHarmonic p m y (x : mixedSpace K)) =
          ∑ q : Q, c q.out *
            ∑' ℓ : L, archGaussianHarmonic p m y ((q.out : mixedSpace K) + (ℓ : mixedSpace K)) := by
      rw [← e.tsum_eq, Summable.tsum_prod' hsum_QL (fun q ↦ hsum_QL.comp_injective
        (fun _ _ h ↦ by simpa using h)), tsum_fintype]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← tsum_mul_left]
      exact tsum_congr fun ℓ ↦ by simp only [e, Equiv.coe_fn_mk, hc_per, Submodule.coe_add]
    have hy' : ∀ w, 0 < y⁻¹ w := fun w ↦ inv_pos.mpr (hy w)
    have hsum_dual (q : Q) :
        Summable fun ξ : mixedDual K L ↦
          c q.out * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)) *
            archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K)) := by
      refine Summable.of_norm_bounded
        ((summable_archGaussianHarmonic p m (mixedDual K L) hy').norm.mul_left ‖c q.out‖)
        fun ξ ↦ ?_
      rw [norm_mul, norm_mul, Complex.norm_exp,
        show (2 * (Real.pi : ℂ) * Complex.I *
          (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)).re = 0 by
          simp [Complex.mul_re],
        Real.exp_zero, one_mul]
    rw [weightedLatticeTheta_def, weightedLatticeTheta_def, htsum_split]
    simp_rw [boundaryCoset_pois p m hy]
    have hswap : (∑ q : Q, c q.out * ∑' ξ : mixedDual K L,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)) *
          archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K)) =
        ∑' ξ : mixedDual K L, boundaryCosetDualWeight L M c (ξ : mixedSpace K) *
          archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K) := by
      simp_rw [← tsum_mul_left]
      rw [← Summable.tsum_finsetSum (fun q _ ↦ hsum_dual q)]
      refine tsum_congr fun ξ ↦ ?_
      rw [boundaryCosetDualWeight, Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    set C₀ : ℂ := (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
      (∏ w : InfinitePlace K, ((y w : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
      (archNorm y : ℂ) ^ (-(1 / 2 : ℂ))
    have hpull : (∑ q : Q, c q.out * (C₀ * ∑' ξ : mixedDual K L,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)) *
          archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K))) =
        C₀ * ∑' ξ : mixedDual K L, boundaryCosetDualWeight L M c (ξ : mixedSpace K) *
          archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K) := by
      rw [← hswap, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hpull]
    have hW := archWeight_mul_inv_pow p m v hy
    set S_dual : ℂ := ∑' ξ : mixedDual K L,
      boundaryCosetDualWeight L M c (ξ : mixedSpace K) *
        archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K)
    change archWeight p m v y * (C₀ * S_dual) =
      (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) * ((ZLattice.covolume L : ℂ)⁻¹ *
        (-Complex.I) ^ harmonicDeg p m * (archWeight p m (-v) y⁻¹ * S_dual))
    rw [← hW]
    dsimp only [C₀]
    ring
  let boundaryWeightedFEPair
      (p : {w : InfinitePlace K // w.IsReal} → Bool)
      (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
      (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
      {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
      {L M : Submodule ℤ (mixedSpace K)}
      [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
      (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
      {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.1, hLM ℓ.2⟩) = c x) :
      WeakFEPair ℂ :=
    have hc_bdd : ∃ B ≥ 0, ∀ x : M, ‖c x‖ ≤ B := by
      refine ⟨∑ q : M ⧸ L.comap M.subtype, ‖c q.out‖,
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun x ↦ ?_⟩
      set q : M ⧸ L.comap M.subtype := Submodule.Quotient.mk x
      have hdiff : x - q.out ∈ L.comap M.subtype := by
        rw [← Submodule.Quotient.eq]; exact (Submodule.Quotient.mk_out q).symm
      have heq : c x = c q.out := by
        have hx : x = q.out + ⟨(x - q.out : M).1, hLM hdiff⟩ := Subtype.ext (by simp)
        conv_lhs => rw [hx]
        exact hc_per q.out ⟨(x - q.out : M).1, hdiff⟩
      rw [heq]
      exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (c i.out)) (Finset.mem_univ q)
    have hnegv : ∑ w : InfinitePlace K, (mult w : ℝ) * (-v) w = 0 := by
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hv, neg_zero]
    have hDinv := hD.inv
    { f := weightedMellinKernel p m v D M c
      g := fun u ↦ (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
        weightedMellinKernel p m (-v) D⁻¹ (mixedDual K L)
          (fun ξ ↦ boundaryCosetDualWeight L M c (ξ : mixedSpace K)) u
      f₀ := weightedMellinConst p m v D M c
      g₀ := weightedDualMellinConst p m v D L M c
      k := 1 / 2
      hk := by norm_num
      ε := 1
      hε := one_ne_zero
      hf_int := (continuousOn_weightedMellinKernel p m v hD.measurableSet hD.isBounded M
        hc_bdd.choose_spec.1 hc_bdd.choose_spec.2).locallyIntegrableOn measurableSet_Ioi
      hg_int := (continuousOn_const.mul (continuousOn_weightedMellinKernel p m (-v)
        hDinv.measurableSet hDinv.isBounded (mixedDual K L)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (fun ξ ↦ norm_boundaryCosetDualWeight_le L M c ξ.1))).locallyIntegrableOn measurableSet_Ioi
      hf_top := fun r ↦ isBigO_weightedMellinKernel_sub_const p m v hv hD.measurableSet
        hD.isBounded hD.subset M hc_bdd.choose_spec.1 hc_bdd.choose_spec.2 r
      hg_top := fun r ↦ by
        have hg₀_eq : weightedDualMellinConst p m v D L M c =
            (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
              weightedMellinConst p m (-v) D⁻¹ (mixedDual K L)
                (fun ξ ↦ boundaryCosetDualWeight L M c (ξ : mixedSpace K)) := by
          rw [weightedDualMellinConst_def, weightedMellinConst_def]
          by_cases hdeg : harmonicDeg p m = 0
          · have hinner0 (x : mixedSpace K) : mixedInner K x 0 = 0 := by
              rw [← mixedInnerBilin_apply, map_zero]
            simp only [hdeg, ↓reduceIte, pow_zero, mul_one, boundaryCosetDualWeight,
              ZeroMemClass.coe_zero, hinner0, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
            ring
          · simp [hdeg]
        have hfun : (fun u ↦ (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
              weightedMellinKernel p m (-v) D⁻¹ (mixedDual K L)
                (fun ξ ↦ boundaryCosetDualWeight L M c (ξ : mixedSpace K)) u -
              weightedDualMellinConst p m v D L M c) =
            fun u ↦ ((ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m) *
              (weightedMellinKernel p m (-v) D⁻¹ (mixedDual K L)
                (fun ξ ↦ boundaryCosetDualWeight L M c (ξ : mixedSpace K)) u -
              weightedMellinConst p m (-v) D⁻¹ (mixedDual K L)
                (fun ξ ↦ boundaryCosetDualWeight L M c (ξ : mixedSpace K))) :=
          funext fun u ↦ by rw [hg₀_eq, ← mul_sub]
        rw [hfun]
        exact (isBigO_weightedMellinKernel_sub_const p m (-v) hnegv hDinv.measurableSet
          hDinv.isBounded hDinv.subset (mixedDual K L)
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (fun ξ ↦ norm_boundaryCosetDualWeight_le L M c ξ.1) r).const_mul_left _
      h_feq := fun u hu ↦ by
        rw [one_mul, smul_eq_mul, ← one_div]
        have hpre : surfaceInv K ⁻¹' (Subtype.val ⁻¹' D⁻¹) = Subtype.val ⁻¹' D := by
          ext x; simp
        have hpt (x : normOneSurface K) :
            weightedLatticeTheta p m v M c (surfaceScale (x : realSpace K) (1 / u)) =
              ((u ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
                ((ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
                  weightedLatticeTheta p m (-v) (mixedDual K L)
                    (fun ξ ↦ boundaryCosetDualWeight L M c (ξ : mixedSpace K))
                    (surfaceScale (surfaceInv K x : realSpace K) u)) := by
          have hpos := surfaceScale_pos (mem_normOneSurface.mp x.2).1 (one_div_pos.mpr hu)
          rw [boundaryWeightedLatticeTheta_inv p m v hLM hc_per hpos,
            archNorm_surfaceScale_of_mem_normOneSurface x.2 (one_div_pos.mpr hu).le,
            surfaceScale_inv _ (one_div_pos.mpr hu).le, one_div, inv_inv, surfaceInv_apply,
            Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hu.le, ← Complex.cpow_neg,
            neg_neg, Complex.ofReal_cpow hu.le]
          norm_num
        rw [weightedMellinKernel_def, weightedMellinKernel_def,
          integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
          integral_const_mul, ← hpre,
          measurePreserving_surfaceInv.setIntegral_preimage_emb (surfaceInv K).measurableEmbedding
            (fun x : normOneSurface K ↦ weightedLatticeTheta p m (-v) (mixedDual K L)
              (fun ξ ↦ boundaryCosetDualWeight L M c (ξ : mixedSpace K)) (surfaceScale x.1 u))]
        ring }
  set p := heckeRealParity χ
  set m := heckeComplexFreq χ
  set v := heckeImagExp χ
  have hv_sum : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0 :=
    sum_mult_heckeImagExp_eq_zero χ
  set D := unitFundamentalDomain K
  have hD : IsUnitFundamentalDomain K D := isUnitFundamentalDomain_unitFundamentalDomain
  choose J hJ_cop hJ_cls using fun c : ClassGroup (𝓞 K) ↦ exists_rep_coprime_aux χ c⁻¹
  set 𝔣0 : (Ideal (𝓞 K))⁰ := ⟨χ.finiteConductor,
    mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩
  let M (c : ClassGroup (𝓞 K)) : Submodule ℤ (mixedSpace K) :=
    idealLattice K (FractionalIdeal.mk0 K (J c))
  let L (c : ClassGroup (𝓞 K)) : Submodule ℤ (mixedSpace K) :=
    idealLattice K (FractionalIdeal.mk0 K (J c * 𝔣0))
  have hLM (c : ClassGroup (𝓞 K)) : L c ≤ M c := idealLattice_mul_le (J c) 𝔣0
  have hfinQ (c : ClassGroup (𝓞 K)) : Finite (M c ⧸ (L c).comap (M c).subtype) := by
    have hfin_q : Finite (𝓞 K ⧸ χ.finiteConductor) :=
      Ring.HasFiniteQuotients.finiteQuotient χ.finiteConductor_ne_bot
    exact Finite.of_equiv (𝓞 K ⧸ χ.finiteConductor)
      (latticeQuotientEquivQuotient χ (J c) (hJ_cop c)).symm.toEquiv
  let fePair (c : ClassGroup (𝓞 K)) : WeakFEPair ℂ :=
    let _ : Fintype (M c ⧸ (L c).comap (M c).subtype) := Fintype.ofFinite _
    boundaryWeightedFEPair p m v hv_sum hD (hLM c) (finiteCondLatticeWeight_add_mem χ (J c))
  let classCoeff (c : ClassGroup (𝓞 K)) : ℂ :=
    ((χ.idealCharacter ⟨FractionalIdeal.mk0 K (J c), coe_mk0_mem_idealsPrimeTo (hJ_cop c)⟩)⁻¹ : ℂˣ)
  let num (s : ℂ) : ℂ :=
    ∑ c : ClassGroup (𝓞 K),
      classCoeff c * ((Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s) * (fePair c).Λ (s / 2)
  let den (s : ℂ) : ℂ := (torsionOrder K : ℂ) * heckeGammaFactor p m v s
  have ht0 : (torsionOrder K : ℂ) ≠ 0 := by
    have hpos : 0 < torsionOrder K := torsionOrder_pos K
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have hmer : Meromorphic (fun s ↦ num s / den s) := by
    intro s
    have hnum_m : MeromorphicAt num s := by
      dsimp only [num]
      refine MeromorphicAt.fun_sum fun c _ ↦ ?_
      have hNpos : 0 < (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℝ) :=
        Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors (J c))
      have hcpow : AnalyticAt ℂ (fun z : ℂ ↦ (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ z) s :=
        (Differentiable.analyticAt (fun z ↦ differentiableAt_id.const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr hNpos.ne'))) s)
      have hΛm : MeromorphicAt (fun z : ℂ ↦ (fePair c).Λ (z / 2)) s :=
        MeromorphicAt.comp_analyticAt (f := (fePair c).Λ) (g := fun z : ℂ ↦ z / 2)
          ((fePair c).meromorphic_Λ (s / 2)) (analyticAt_id.div analyticAt_const two_ne_zero)
      exact (analyticAt_const.mul hcpow).meromorphicAt.mul hΛm
    have hden_m : MeromorphicAt den s :=
      analyticAt_const.meromorphicAt.mul (meromorphic_heckeGammaFactor p m v s)
    exact hnum_m.div hden_m
  have heq : Set.EqOn (fun s ↦ num s / den s)
      (LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction))
      {s : ℂ | 1 < s.re} := by
    intro s hs
    have hs_gt : 1 < s.re := hs
    have hs0 : 0 < s.re := zero_lt_one.trans hs_gt
    have hden0 : den s ≠ 0 := mul_ne_zero ht0 (heckeGammaFactor_ne_zero_of_re_pos p m v hs0)
    rw [div_eq_iff hden0]
    have hΛ_eq (c : ClassGroup (𝓞 K)) :
        (fePair c).Λ (s / 2) =
          mellin (fun u : ℝ ↦ (fePair c).f u - (fePair c).f₀) (s / 2) := by
      have hhalf : (fePair c).k < (s / 2).re := by
        change (1 / 2 : ℝ) < (s / 2).re
        rw [Complex.div_ofNat_re]; linarith
      exact ((fePair c).hasMellin hhalf).2.symm
    have hunfold (c : ClassGroup (𝓞 K)) :
        classCoeff c * ((Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s) *
          mellin (fun u : ℝ ↦ (fePair c).f u - (fePair c).f₀) (s / 2) =
        den s * ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
          (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
            (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
      have hm_eq := mellin_weightedMellinKernel_sub_const p m v hv_sum hD (J c)
        zero_le_one (norm_finiteCondLatticeWeight_le_one hχ (J c))
        (finiteCondLatticeWeight_unit_compat hχ havg (J c)) hs
      have hfe_f : (fun u : ℝ ↦ (fePair c).f u - (fePair c).f₀) =
          fun u : ℝ ↦ weightedMellinKernel p m v D (M c) (finiteCondLatticeWeight χ (J c)) u -
            weightedMellinConst p m v D (M c) (finiteCondLatticeWeight χ (J c)) := rfl
      rw [hfe_f, hm_eq]
      have ha_val (a : idealSet K (J c)) :
          finiteCondLatticeWeight χ (J c) ⟨a.1, a.2.2⟩ * archChar p m v a.1 =
            (unitaryHeckeWeight χ hχ).1 ((idealSetEquivPrincipal K (J c) a).1 : Ideal (𝓞 K)) := by
        set x0 : 𝓞 K := idealLatticePreimage (J c) ⟨a.1, a.2.2⟩
        have hx0 := idealLatticePreimage_spec (J c) ⟨a.1, a.2.2⟩
        have hI_eq : ((idealSetEquivPrincipal K (J c) a).1 : Ideal (𝓞 K)) = Ideal.span {x0} :=
          idealSetEquivPrincipal_apply_fst a hx0.2
        have hx0_ne : x0 ≠ 0 := by
          intro h0
          have hbot : ((idealSetEquivPrincipal K (J c) a).1 : Ideal (𝓞 K)) = ⊥ := by
            rw [hI_eq, h0, Ideal.span_singleton_eq_bot]
          exact nonZeroDivisors.ne_zero (idealSetEquivPrincipal K (J c) a).1.1.2 hbot
        rw [finiteCondLatticeWeight_eq χ (J c) ⟨a.1, a.2.2⟩ hx0.2, hI_eq]
        have hcop_iff : (finiteConductorModulus χ).IsCoprimeTo (Ideal.span ({x0} : Set (𝓞 K))) ↔
            ∀ v ∈ (finiteConductorModulus χ).support, x0 ∉ v.asIdeal := by
          rw [Modulus.isCoprimeTo_iff]
          constructor
          · intro h v hv hmem
            exact h.2 v hv
              (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hmem))
          · intro h
            refine ⟨by simpa [Ideal.span_singleton_eq_bot] using hx0_ne, fun v hv hdvd ↦ ?_⟩
            exact h v hv ((Ideal.span_singleton_le_iff_mem v.asIdeal).mp (Ideal.le_of_dvd hdvd))
        by_cases hcop : (finiteConductorModulus χ).IsCoprimeTo (Ideal.span ({x0} : Set (𝓞 K)))
        · have hx0K : (x0 : K) ≠ 0 := by exact_mod_cast hx0_ne
          set xK : Kˣ := Units.mk0 (x0 : K) hx0K
          have hprin : toPrincipalIdeal (𝓞 K) K xK =
              FractionalIdeal.mk0 K ⟨Ideal.span {x0},
                mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp hcop).1⟩ := by
            apply Units.ext
            rw [coe_toPrincipalIdeal]
            simp [xK]
          have hxK_mem :
              toPrincipalIdeal (𝓞 K) K xK ∈ idealsPrimeTo (finiteConductorModulus χ) := by
            rw [hprin]; exact coe_mk0_mem_idealsPrimeTo hcop
          rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_isCoprimeTo χ hcop,
            finiteCondWeightRing_apply_of_ne_zero χ hx0_ne (hcop_iff.mp hcop), ← hx0.2]
          change _ * archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
              (mixedEmbedding K (xK : K)) = _
          rw [← prod_infiniteComponent_inv_eq_archChar hχ havg xK, ← Units.val_mul,
            ← idealCharacter_apply_toPrincipalIdeal_general χ xK hxK_mem]
          congr 2
          exact Subtype.ext hprin
        · have hnot : ¬ ∀ v ∈ (finiteConductorModulus χ).support, x0 ∉ v.asIdeal :=
            fun h ↦ hcop (hcop_iff.mpr h)
          rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_not_isCoprimeTo χ hcop,
            finiteCondWeightRing_apply_of_not_coprime χ hnot, zero_mul]
      set F_I : {I : (Ideal (𝓞 K))⁰ // (J c : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K))} →
          ℂ := fun I ↦ (unitaryHeckeWeight χ hχ).1 (I : Ideal (𝓞 K)) *
            (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)
      have hFn : Summable fun I ↦ ‖F_I I‖ := by
        have hbase :=
          ((summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ hχ) hs).norm).subtype
            (fun I : (Ideal (𝓞 K))⁰ ↦ (J c : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)))
        refine hbase.congr fun I ↦ ?_
        simp only [Function.comp_apply, F_I, idealTerm_def,
          UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
          MultiplicativeIdealWeight.toIdealArithmeticFunction_apply, Complex.cpow_neg,
          div_eq_mul_inv]
      have h1_sum : Summable fun _ : torsion K ↦ ‖(1 : ℂ)‖ := Summable.of_finite
      have htsum_idealSet :
          (∑' a : idealSet K (J c),
            finiteCondLatticeWeight χ (J c) ⟨a.1, a.2.2⟩ * archChar p m v a.1 *
              ((mixedEmbedding.norm a.1 : ℝ) : ℂ) ^ (-s)) =
            (torsionOrder K : ℂ) * ∑' I, F_I I := by
        have hcongr : (∑' a : idealSet K (J c),
            finiteCondLatticeWeight χ (J c) ⟨a.1, a.2.2⟩ * archChar p m v a.1 *
              ((mixedEmbedding.norm a.1 : ℝ) : ℂ) ^ (-s)) =
            ∑' a : idealSet K (J c), F_I (idealSetEquivPrincipal K (J c) a).1 * 1 := by
          refine tsum_congr fun a ↦ ?_
          rw [ha_val a, ← absNorm_idealSetEquivPrincipal_fst a, Complex.ofReal_natCast, mul_one]
        rw [hcongr, (idealSetEquivPrincipal K (J c)).tsum_eq
          (fun q ↦ F_I q.1 * (1 : ℂ)), ← tsum_mul_tsum_of_summable_norm hFn h1_sum]
        rw [tsum_const, torsionOrder, nsmul_eq_mul, mul_one, mul_comm]
      have hclass_iff (𝔟 : (Ideal (𝓞 K))⁰) :
          ClassGroup.mk0 𝔟 = c ↔ IsPrincipal ((𝔟 : Ideal (𝓞 K)) * (J c : Ideal (𝓞 K))) := by
        have h1 : ClassGroup.mk0 𝔟 = c ↔ ClassGroup.mk0 (𝔟 * J c) = 1 := by
          rw [map_mul, hJ_cls c, mul_inv_eq_one]
        rw [h1, ClassGroup.mk0_eq_one_iff]
        rfl
      let e_dvd : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c} ≃
          {I : (Ideal (𝓞 K))⁰ // (J c : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K))} :=
        (Equiv.subtypeEquivRight hclass_iff).trans <|
          ((Equiv.dvd (J c)).subtypeEquiv (q := fun I ↦ IsPrincipal (I.1 : Ideal (𝓞 K)))
            fun 𝔟 ↦ by rw [Equiv.dvd_apply, Submonoid.coe_mul, mul_comm]).trans <|
          (Equiv.subtypeSubtypeEquivSubtypeInter (fun I ↦ J c ∣ I)
            fun I : (Ideal (𝓞 K))⁰ ↦ IsPrincipal (I : Ideal (𝓞 K))).trans <|
          Equiv.subtypeEquivRight fun _ ↦ by rw [nonZeroDivisors_dvd_iff_dvd_coe]
      have htsum_dvd : (∑' I, F_I I) =
          (unitaryHeckeWeight χ hχ).1 (J c : Ideal (𝓞 K)) *
            ((Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
            ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
              (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
                (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
        rw [← e_dvd.tsum_eq, ← tsum_mul_left]
        refine tsum_congr fun 𝔟 ↦ ?_
        have he_val : ((e_dvd 𝔟).1 : Ideal (𝓞 K)) = (J c : Ideal (𝓞 K)) * (𝔟 : Ideal (𝓞 K)) := rfl
        simp only [F_I, he_val, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
        ring
      rw [htsum_idealSet, htsum_dvd]
      have hcoeff_mul : classCoeff c * (unitaryHeckeWeight χ hχ).1 (J c : Ideal (𝓞 K)) = 1 := by
        rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_isCoprimeTo χ (hJ_cop c)]
        dsimp only [classCoeff]
        rw [← Units.val_mul]
        have hinv : (χ.idealCharacter ⟨FractionalIdeal.mk0 K (J c),
            coe_mk0_mem_idealsPrimeTo (hJ_cop c)⟩)⁻¹ *
            χ.idealCharacter ⟨FractionalIdeal.mk0 K ⟨(J c : Ideal (𝓞 K)),
              mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp (hJ_cop c)).1⟩,
              coe_mk0_mem_idealsPrimeTo (hJ_cop c)⟩ = 1 := inv_mul_cancel _
        rw [hinv, Units.val_one]
      have hN_mul : (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s *
          (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ (-s) = 1 := by
        have hN0 : (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors (J c)).ne'
        rw [← Complex.cpow_add _ _ hN0, add_neg_cancel, Complex.cpow_zero]
      dsimp only [den]
      calc classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s *
            (heckeGammaFactor p m v s * ((torsionOrder K : ℂ) *
              ((unitaryHeckeWeight χ hχ).1 (J c : Ideal (𝓞 K)) *
                (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ (-s) *
                ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
                  (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
                    (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s))))
          = (classCoeff c * (unitaryHeckeWeight χ hχ).1 (J c : Ideal (𝓞 K))) *
            ((Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s *
              (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
            ((torsionOrder K : ℂ) * heckeGammaFactor p m v s *
              ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
                (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
                  (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s)) := by ring
        _ = (torsionOrder K : ℂ) * heckeGammaFactor p m v s *
              ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
                (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
                  (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
            rw [hcoeff_mul, hN_mul, one_mul, one_mul]
    have hnum_eq : num s = den s *
        ∑ c : ClassGroup (𝓞 K),
          ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
            (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
              (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hΛ_eq c, hunfold c]
    have hL_eq : LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s =
        ∑ c : ClassGroup (𝓞 K),
          ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
            (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
              (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
      have hsum_all := summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ hχ) hs
      rw [LSeries_normCoeff K hsum_all]
      let e_fib : (Σ c : ClassGroup (𝓞 K), {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c}) ≃
          (Ideal (𝓞 K))⁰ := Equiv.sigmaFiberEquiv ClassGroup.mk0
      rw [← e_fib.tsum_eq]
      have hsum_sig := e_fib.summable_iff.mpr hsum_all
      change (∑' p : (Σ c : ClassGroup (𝓞 K), {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c}),
          (idealTerm K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction s ∘ e_fib) p) = _
      rw [Summable.tsum_sigma' (fun c ↦ hsum_sig.comp_injective sigma_mk_injective) hsum_sig,
        tsum_fintype]
      refine Finset.sum_congr rfl fun c _ ↦ tsum_congr fun 𝔟 ↦ ?_
      simp [e_fib, idealTerm_def, Complex.cpow_neg, div_eq_mul_inv]
    rw [hnum_eq, hL_eq, mul_comm]
  have han : AnalyticOnNhd ℂ (fun s ↦ num s / den s) {s : ℂ | 1 < s.re} := by
    intro s hs
    have hopen : {z : ℂ | 1 < z.re} ∈ 𝓝 s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    exact (analyticOnNhd_LSeries_of_unitary (unitaryHeckeWeight χ hχ) s hs).congr
      (Filter.eventually_of_mem hopen fun z hz ↦ (heq hz).symm)
  exact ⟨fun s ↦ num s / den s, hmer, han, heq⟩

/-- Shift identity for the L-series of `unitaryHeckeWeight (χ * normPow K (I * t))`. -/
private theorem LSeries_unitaryHeckeWeight_mul_normPow_aux (χ : HeckeCharacter K)
    (hχ : χ.shift = 0) (t : ℝ) (s : ℂ) :
    LSeries (normCoeff K (unitaryHeckeWeight (χ * HeckeCharacter.normPow K (Complex.I * t))
        (shift_mul_normPow_I_mul hχ t)).toIdealArithmeticFunction) s =
      LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction)
        (s + Complex.I * t) := by
  rw [unitaryHeckeWeight_mul_normPow χ hχ t,
    funext (UnitaryIdealWeight.normCoeff_normTwist (Complex.I * t) (by simp)
      (unitaryHeckeWeight χ hχ))]
  exact LSeries.LSeries_mul_natCast_cpow_neg _ (Complex.I * t) s

/-- Every unitary Hecke character L-series admits a whole-plane meromorphic normal form agreeing
with it on `{s | 1 < s.re}`. -/
private theorem exists_meromorphicNFOn_unitaryHeckeLFunction
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) :
    ∃ g : ℂ → ℂ, MeromorphicNFOn g Set.univ ∧
      Set.EqOn g
        (LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction))
        {s : ℂ | 1 < s.re} := by
  set t₀ : ℝ := heckeAvgImShift χ
  set χ₀ : HeckeCharacter K := χ * HeckeCharacter.normPow K (Complex.I * (-t₀ : ℝ))
  have hcast : Complex.I * ((-t₀ : ℝ) : ℂ) = -(Complex.I * (t₀ : ℂ)) := by push_cast; ring
  have hχ₀_shift : χ₀.shift = 0 := shift_mul_normPow_I_mul hχ (-t₀)
  have hχ₀_avg : heckeAvgImShift χ₀ = 0 := by
    simpa only [χ₀, hcast] using heckeAvgImShift_mul_normPow_neg χ
  obtain ⟨g₀, hg₀_mer, hg₀_an, hg₀_eq⟩ :=
    exists_meromorphic_LSeries_normalized hχ₀_shift hχ₀_avg
  let g : ℂ → ℂ := fun z ↦ g₀ (z + Complex.I * t₀)
  have hg_mer : Meromorphic g := fun z ↦
    MeromorphicAt.comp_analyticAt (f := g₀) (g := fun w : ℂ ↦ w + Complex.I * t₀)
      (hg₀_mer (z + Complex.I * t₀)) (analyticAt_id.add analyticAt_const)
  have hg_an : AnalyticOnNhd ℂ g {s : ℂ | 1 < s.re} := fun s hs ↦
    AnalyticAt.comp (g := g₀) (f := fun z : ℂ ↦ z + Complex.I * t₀)
      (hg₀_an (s + Complex.I * t₀) (by simpa using hs)) (by fun_prop)
  have hg_eq : Set.EqOn g
      (LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction))
      {s : ℂ | 1 < s.re} := fun s hs ↦ by
    dsimp only [g]
    rw [hg₀_eq (by simpa using hs)]
    have hχ_eq : χ = χ₀ * HeckeCharacter.normPow K (Complex.I * t₀) := by
      simp only [χ₀, hcast, mul_assoc, ← HeckeCharacter.normPow_add, neg_add_cancel,
        HeckeCharacter.normPow_zero, mul_one]
    have hw_eq : unitaryHeckeWeight χ hχ =
        unitaryHeckeWeight (χ₀ * HeckeCharacter.normPow K (Complex.I * t₀))
          (shift_mul_normPow_I_mul hχ₀_shift t₀) := by
      congr 1
    rw [hw_eq, LSeries_unitaryHeckeWeight_mul_normPow_aux χ₀ hχ₀_shift t₀ s]
  refine ⟨toMeromorphicNFOn g Set.univ, meromorphicNFOn_toMeromorphicNFOn g Set.univ, fun s hs ↦ ?_⟩
  rw [toMeromorphicNFOn_apply_of_analyticAt hg_mer (hg_an s hs), hg_eq hs]

/-- For any unitary Hecke character `χ`, `unitaryHeckeLFunctionMeromorphic χ hχ` agrees with its
L-series on `{s | 1 < s.re}`. -/
theorem unitaryHeckeLFunction_eq_LSeries
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) {s : ℂ} (hs : 1 < s.re) :
    unitaryHeckeLFunctionMeromorphic χ hχ s =
      LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s :=
  meromorphicContinuation_eqOn (exists_meromorphicNFOn_unitaryHeckeLFunction hχ) hs

/-- For a unitary Hecke character `χ` nontrivial on `C_K¹`, `unitaryHeckeLFunctionMeromorphic χ hχ`
is analytic on `{s : ℂ | 0 < s.re}`. -/
theorem analyticOnNhd_unitaryHeckeLFunction_of_nontrivial_on_normOne
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∃ c ∈ IdeleClassGroup.normOne K, χ c ≠ 1) :
    AnalyticOnNhd ℂ (unitaryHeckeLFunctionMeromorphic χ hχ) {s : ℂ | 0 < s.re} := by
  have hnt' := (unitaryHeckeCharacter_nontrivial_on_normOne_iff hχ).mp hnt
  obtain ⟨f, hf_an, hf_eq⟩ := exists_analyticOnNhd_eqOn_LSeries_unitaryHeckeCharacter hχ hnt'
  have hnf : MeromorphicNFOn (unitaryHeckeLFunctionMeromorphic χ hχ) {s : ℂ | 0 < s.re} :=
    fun z _ ↦ meromorphicNFOn_meromorphicContinuation 1 _ (Set.mem_univ z)
  have hL_eq : Set.EqOn (unitaryHeckeLFunctionMeromorphic χ hχ) f {s : ℂ | 1 < s.re} :=
    fun s hs ↦ (unitaryHeckeLFunction_eq_LSeries hχ hs).trans (hf_eq hs).symm
  have hopen0 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconn0 : IsPreconnected {s : ℂ | 0 < s.re} :=
    (convex_halfSpace_re_gt 0).isPreconnected
  have h2_mem : (2 : ℂ) ∈ {s : ℂ | 0 < s.re} := by norm_num
  have hev2 : unitaryHeckeLFunctionMeromorphic χ hχ =ᶠ[𝓝[≠] (2 : ℂ)] f := by
    have hmem : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    exact (Filter.eventually_of_mem hmem hL_eq).filter_mono nhdsWithin_le_nhds
  have heq_all : Set.EqOn (unitaryHeckeLFunctionMeromorphic χ hχ) f {s : ℂ | 0 < s.re} :=
    hnf.eqOn_of_isPreconnected hf_an.meromorphicNFOn hconn0 h2_mem hev2
  intro s hs
  exact (hf_an s hs).congr
    (Filter.eventually_of_mem (hopen0.mem_nhds hs) fun z hz ↦ (heq_all hz).symm)

/-- For a unitary Hecke character `χ` nontrivial on `C_K¹`, `unitaryHeckeLFunctionMeromorphic χ hχ`
does not vanish on `{s : ℂ | 1 ≤ s.re}`. -/
theorem unitaryHeckeLFunction_ne_zero_of_one_le_re_of_nontrivial_on_normOne
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∃ c ∈ IdeleClassGroup.normOne K, χ c ≠ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    unitaryHeckeLFunctionMeromorphic χ hχ s ≠ 0 :=
  unitaryHeckeLFunction_ne_zero_of_one_le_re hχ
    ((unitaryHeckeCharacter_nontrivial_on_normOne_iff hχ).mp hnt)
    (analyticOnNhd_unitaryHeckeLFunction_of_nontrivial_on_normOne hχ hnt)
    (fun _ hz ↦ unitaryHeckeLFunction_eq_LSeries hχ hz) hs

/-- For a unitary Hecke character `χ` nontrivial on `C_K¹`,
`-logDeriv (unitaryHeckeLFunctionMeromorphic χ hχ)` is analytic at every point `s` with
`1 ≤ s.re`. -/
theorem analyticAt_neg_logDeriv_unitaryHeckeLFunction
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∃ c ∈ IdeleClassGroup.normOne K, χ c ≠ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (fun z ↦ -logDeriv (unitaryHeckeLFunctionMeromorphic χ hχ) z) s := by
  have han : AnalyticAt ℂ (unitaryHeckeLFunctionMeromorphic χ hχ) s :=
    analyticOnNhd_unitaryHeckeLFunction_of_nontrivial_on_normOne hχ hnt s
      (zero_lt_one.trans_le hs)
  have hne : unitaryHeckeLFunctionMeromorphic χ hχ s ≠ 0 :=
    unitaryHeckeLFunction_ne_zero_of_one_le_re_of_nontrivial_on_normOne hχ hnt hs
  change AnalyticAt ℂ (fun z ↦ -(deriv (unitaryHeckeLFunctionMeromorphic χ hχ) z /
    unitaryHeckeLFunctionMeromorphic χ hχ z)) s
  exact (han.deriv.div han hne).neg

/-- On `Re s > 1`, the ideal-indexed von Mangoldt series of a unitary Hecke character sums to
`-logDeriv (unitaryHeckeLFunctionMeromorphic χ hχ) s`. -/
theorem hasSum_idealTerm_heckeCharVonMangoldt
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) {s : ℂ} (hs : 1 < s.re) :
    HasSum (idealTerm K (heckeCharVonMangoldt χ) s)
      (-logDeriv (unitaryHeckeLFunctionMeromorphic χ hχ) s) := by
  set w := unitaryHeckeWeight χ hχ
  have habs : idealAbscissaOfAbsConv K w.1.toIdealArithmeticFunction < s.re :=
    idealAbscissaOfAbsConv_lt_re_of_bounded (C := 1) (fun I ↦ by
      simpa [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] using w.norm_le_one I) hs
  have hsum := IdealArithmeticFunction.summable_idealTerm_vonMangoldtTransform habs
  have hlog := MultiplicativeIdealWeight.logDeriv_LSeries_eq_neg_tsum_vonMangoldtTransform w.1 habs
  have hopen : {z : ℂ | 1 < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have hderiv_eq : deriv (unitaryHeckeLFunctionMeromorphic χ hχ) s =
      deriv (LSeries (normCoeff K w.1.toIdealArithmeticFunction)) s := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hopen] with z hz
    rw [unitaryHeckeLFunction_eq_LSeries hχ hz, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
  have hf_val : unitaryHeckeLFunctionMeromorphic χ hχ s =
      LSeries (normCoeff K w.1.toIdealArithmeticFunction) s := by
    rw [unitaryHeckeLFunction_eq_LSeries hχ hs, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
  have hw_eq : w.1.toIdealArithmeticFunction.vonMangoldtTransform = heckeCharVonMangoldt χ := by
    rw [heckeCharVonMangoldt_def,
      show w.1 = heckeMultiplicativeWeight χ from val_unitaryHeckeWeight χ hχ]
  have hval : -logDeriv (unitaryHeckeLFunctionMeromorphic χ hχ) s =
      ∑' I, idealTerm K w.1.toIdealArithmeticFunction.vonMangoldtTransform s I := by
    rw [logDeriv_apply, hderiv_eq, hf_val, ← logDeriv_apply, hlog, neg_neg]
  rw [hval, ← hw_eq]
  exact hsum.hasSum

/-- On `Re s > 1`, the norm-regrouped von Mangoldt L-series of a unitary Hecke character has sum
`-logDeriv (unitaryHeckeLFunctionMeromorphic χ hχ) s`. -/
theorem LSeriesHasSum_heckeCharVonMangoldt
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (normCoeff K (heckeCharVonMangoldt χ)) s
      (-logDeriv (unitaryHeckeLFunctionMeromorphic χ hχ) s) :=
  regroupByNorm K (hasSum_idealTerm_heckeCharVonMangoldt hχ hs)

/-! ### 4. Case 1 (`χ = normPow K (-(I * t₀))`): Dedekind zeta identification and pole -/

/-- For the purely imaginary norm character `normPow K (-(I * t₀))`,
`unitaryHeckeLFunctionMeromorphic` equals `dedekindZetaC K (s - I * t₀)` on `{s | 0 < s.re}` away
from `1 + I * t₀`. -/
theorem unitaryHeckeLFunction_normPow_neg_I_eq_dedekindZetaC (t₀ : ℝ)
    (hχ : (HeckeCharacter.normPow K (-(Complex.I * t₀))).shift = 0)
    {s : ℂ} (hs : 0 < s.re) (hne : s ≠ 1 + Complex.I * t₀) :
    unitaryHeckeLFunctionMeromorphic (HeckeCharacter.normPow K (-(Complex.I * t₀))) hχ s =
      dedekindZetaC K (s - Complex.I * t₀) := by
  have hshift : ∀ z : ℂ,
      LSeries (normCoeff K (unitaryHeckeWeight (HeckeCharacter.normPow K (-(Complex.I * t₀)))
          hχ).toIdealArithmeticFunction) z =
        NumberField.dedekindZeta K (z - Complex.I * t₀) := by
    intro z
    have hcast : -(Complex.I * (t₀ : ℂ)) = Complex.I * ((-t₀ : ℝ) : ℂ) := by push_cast; ring
    have h1 : HeckeCharacter.normPow K (-(Complex.I * t₀)) =
        (1 : HeckeCharacter K) * HeckeCharacter.normPow K (Complex.I * (-t₀ : ℝ)) := by
      rw [one_mul, hcast]
    have hw : unitaryHeckeWeight (HeckeCharacter.normPow K (-(Complex.I * t₀))) hχ =
        unitaryHeckeWeight
          ((1 : HeckeCharacter K) * HeckeCharacter.normPow K (Complex.I * (-t₀ : ℝ)))
          (shift_mul_normPow_I_mul HeckeCharacter.shift_one (-t₀)) := by
      congr 1
    rw [hw, LSeries_unitaryHeckeWeight_mul_normPow_aux (1 : HeckeCharacter K)
      HeckeCharacter.shift_one (-t₀) z, unitaryHeckeWeight_one,
      UnitaryIdealWeight.toIdealArithmeticFunction_one, ← dedekindZeta_eq_LSeries_normCoeff_one,
      show z + Complex.I * ((-t₀ : ℝ) : ℂ) = z - Complex.I * t₀ by push_cast; ring]
  let g : ℂ → ℂ := fun z ↦ NumberField.Hecke.dedekindZetaCont K (z - Complex.I * t₀)
  have hg_mer : Meromorphic g := fun z ↦
    MeromorphicAt.comp_analyticAt (f := NumberField.Hecke.dedekindZetaCont K)
      (g := fun w : ℂ ↦ w - Complex.I * t₀)
      (NumberField.Hecke.meromorphic_dedekindZetaCont (z - Complex.I * t₀))
      (analyticAt_id.sub analyticAt_const)
  have hg_an_s : AnalyticAt ℂ g s := by
    have hs' : 0 < (s - Complex.I * t₀).re := by simpa using hs
    have hne' : s - Complex.I * t₀ ≠ 1 := fun h ↦ hne (by linear_combination h)
    exact AnalyticAt.comp (g := NumberField.Hecke.dedekindZetaCont K)
      (f := fun z : ℂ ↦ z - Complex.I * t₀)
      (NumberField.Hecke.analyticOnNhd_dedekindZetaCont_re_pos_ne_one _ ⟨hs', hne'⟩)
      (by fun_prop)
  have hg_an1 : AnalyticOnNhd ℂ g {z : ℂ | 1 < z.re} := fun z hz ↦ by
    have hz_gt : 1 < z.re := hz
    have hz' : 0 < (z - Complex.I * t₀).re := by
      have : (z - Complex.I * t₀).re = z.re := by simp
      linarith
    have hne' : z - Complex.I * t₀ ≠ 1 := fun h ↦ by
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    exact AnalyticAt.comp (g := NumberField.Hecke.dedekindZetaCont K)
      (f := fun w : ℂ ↦ w - Complex.I * t₀)
      (NumberField.Hecke.analyticOnNhd_dedekindZetaCont_re_pos_ne_one _ ⟨hz', hne'⟩)
      (by fun_prop)
  have hg_eq1 : Set.EqOn g
      (LSeries (normCoeff K (unitaryHeckeWeight (HeckeCharacter.normPow K (-(Complex.I * t₀)))
        hχ).toIdealArithmeticFunction)) {z : ℂ | 1 < z.re} := fun z hz ↦ by
    dsimp only [g]
    rw [hshift z]
    exact NumberField.Hecke.dedekindZetaCont_eq_dedekindZeta_of_one_lt_re (by simpa using hz)
  rw [unitaryHeckeLFunction_def, meromorphicContinuation_apply hg_mer hg_an1 hg_eq1 hg_an_s]
  dsimp only [g]
  have hs' : 0 < (s - Complex.I * t₀).re := by simpa using hs
  have hne' : s - Complex.I * t₀ ≠ 1 := fun h ↦ hne (by linear_combination h)
  exact (NumberField.Hecke.dedekindZetaC_eq_dedekindZetaCont hs' hne').symm

/-- `NumberField.Hecke.dedekindZetaMulSubOne K` does not vanish on `{z : ℂ | 1 ≤ z.re}`. -/
theorem dedekindZetaMulSubOne_ne_zero_of_one_le_re {z : ℂ} (hz : 1 ≤ z.re) :
    NumberField.Hecke.dedekindZetaMulSubOne K z ≠ 0 := by
  rcases hz.lt_or_eq with hlt | heq
  · have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hlt; linarith
    have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hlt
    rw [NumberField.Hecke.dedekindZetaMulSubOne_eq_mul hz0 hz1,
      NumberField.Hecke.dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hlt]
    exact mul_ne_zero (sub_ne_zero.mpr hz1) (dedekindZeta_ne_zero_of_one_lt_re hlt)
  · rcases eq_or_ne z 1 with rfl | hz1
    · rw [NumberField.Hecke.dedekindZetaMulSubOne_one]
      exact Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K)
    · have hz_pos : 0 < z.re := by linarith
      have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz_pos
      have hcont_ne : NumberField.Hecke.dedekindZetaCont K z ≠ 0 :=
        ne_zero_of_eqOn_dedekindZeta (K := K) heq.symm hz1
          (NumberField.Hecke.analyticOnNhd_dedekindZetaCont_re_pos_ne_one z
            ⟨hz_pos, hz1⟩).differentiableAt
          (fun _ hw ↦ NumberField.Hecke.dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hw)
      rw [NumberField.Hecke.dedekindZetaMulSubOne_eq_mul hz0 hz1]
      exact mul_ne_zero (sub_ne_zero.mpr hz1) hcont_ne

/-- `-logDeriv (NumberField.Hecke.dedekindZetaMulSubOne K)` is analytic at every point `z` with
`1 ≤ z.re`. -/
theorem analyticAt_neg_logDeriv_dedekindZetaMulSubOne {z : ℂ} (hz : 1 ≤ z.re) :
    AnalyticAt ℂ (fun w ↦ -logDeriv (NumberField.Hecke.dedekindZetaMulSubOne K) w) z := by
  have han : AnalyticAt ℂ (NumberField.Hecke.dedekindZetaMulSubOne K) z :=
    NumberField.Hecke.analyticOnNhd_dedekindZetaMulSubOne z (zero_lt_one.trans_le hz)
  have hne : NumberField.Hecke.dedekindZetaMulSubOne K z ≠ 0 :=
    dedekindZetaMulSubOne_ne_zero_of_one_le_re hz
  change AnalyticAt ℂ (fun w ↦ -(deriv (NumberField.Hecke.dedekindZetaMulSubOne K) w /
    NumberField.Hecke.dedekindZetaMulSubOne K w)) z
  exact (han.deriv.div han hne).neg

/-- Pole decomposition of `-logDeriv (dedekindZetaC K)` on `{z | 1 ≤ z.re}` away from `z = 1`:
`-logDeriv (dedekindZetaC K) z = -logDeriv (dedekindZetaMulSubOne K) z + 1 / (z - 1)`. -/
theorem neg_logDeriv_dedekindZetaC_eq_add_pole {z : ℂ} (hz : 1 ≤ z.re) (hz1 : z ≠ 1) :
    -logDeriv (dedekindZetaC K) z =
      -logDeriv (NumberField.Hecke.dedekindZetaMulSubOne K) z + 1 / (z - 1) := by
  have hz_pos : 0 < z.re := zero_lt_one.trans_le hz
  have hopen : IsOpen {w : ℂ | 0 < w.re ∧ w ≠ 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hev : dedekindZetaC K =ᶠ[𝓝 z]
      (NumberField.Hecke.dedekindZetaMulSubOne K / fun w : ℂ ↦ w - 1) := by
    filter_upwards [hopen.mem_nhds ⟨hz_pos, hz1⟩] with w hw
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
    rw [Pi.div_apply, NumberField.Hecke.dedekindZetaC_eq_dedekindZetaCont hw.1 hw.2,
      NumberField.Hecke.dedekindZetaMulSubOne_eq_mul hw0 hw.2,
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr hw.2)]
  have hL : logDeriv (dedekindZetaC K) z =
      logDeriv (NumberField.Hecke.dedekindZetaMulSubOne K / fun w : ℂ ↦ w - 1) z :=
    (logDeriv_congr_nhds hev).eq_of_nhds
  rw [hL, logDeriv_div (g := fun w : ℂ ↦ w - 1) z
    (dedekindZetaMulSubOne_ne_zero_of_one_le_re hz) (sub_ne_zero.mpr hz1)
    (NumberField.Hecke.analyticOnNhd_dedekindZetaMulSubOne z hz_pos).differentiableAt
    (differentiableAt_id.sub_const 1),
    logDeriv_apply (· - 1), deriv_sub_const, deriv_id'']
  ring

/-- On `Re z > 1`, the norm-regrouped ideal von Mangoldt series sums to
`-logDeriv (dedekindZetaC K) z`. -/
theorem LSeriesHasSum_vonMangoldt_eq_neg_logDeriv_dedekindZetaC {z : ℂ} (hz : 1 < z.re) :
    LSeriesHasSum (normCoeff K IdealArithmeticFunction.vonMangoldt) z
      (-logDeriv (dedekindZetaC K) z) := by
  have hopen : {w : ℂ | 1 < w.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz
  have hev : dedekindZetaC K =ᶠ[𝓝 z] NumberField.dedekindZeta K := by
    filter_upwards [hopen] with w hw
    have hw0 : 0 < w.re := zero_lt_one.trans hw
    have hw1 : w ≠ 1 := fun h ↦ by simp [h] at hw
    rw [NumberField.Hecke.dedekindZetaC_eq_dedekindZetaCont hw0 hw1,
      NumberField.Hecke.dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hw]
  have hL : -logDeriv (dedekindZetaC K) z =
      -deriv (NumberField.dedekindZeta K) z / NumberField.dedekindZeta K z := by
    rw [(logDeriv_congr_nhds hev).eq_of_nhds, logDeriv_apply, neg_div]
  rw [hL]
  simpa only [← funext (normCoeff_vonMangoldt (K := K))] using
    LSeriesHasSum_primeVonMangoldtCoeff_univ (K := K) hz

/-- On `Re s > 1`, the norm-regrouped von Mangoldt series of `normPow K (-(I * t₀))` sums to
`-logDeriv (dedekindZetaC K) (s - I * t₀)`. -/
theorem LSeriesHasSum_heckeCharVonMangoldt_normPow_neg_I (t₀ : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum
      (normCoeff K (heckeCharVonMangoldt (HeckeCharacter.normPow K (-(Complex.I * t₀))))) s
      (-logDeriv (dedekindZetaC K) (s - Complex.I * t₀)) := by
  have hs' : 1 < (s - Complex.I * t₀).re := by simpa using hs
  have hbase := LSeriesHasSum_vonMangoldt_eq_neg_logDeriv_dedekindZetaC (K := K) hs'
  have hcoeff (n : ℕ) :
      normCoeff K (heckeCharVonMangoldt (HeckeCharacter.normPow K (-(Complex.I * t₀)))) n =
        normCoeff K IdealArithmeticFunction.vonMangoldt n * (n : ℂ) ^ (Complex.I * t₀) := by
    have hfun : heckeCharVonMangoldt (HeckeCharacter.normPow K (-(Complex.I * t₀))) =
        fun I ↦ IdealArithmeticFunction.vonMangoldt I *
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (Complex.I * t₀) := by
      funext I
      rw [heckeCharVonMangoldt_def, IdealArithmeticFunction.vonMangoldtTransform_apply,
        MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
        heckeMultiplicativeWeight_normPow_neg_I t₀ I, mul_comm]
    rw [hfun]
    exact normCoeff_fun_mul_comp_absNorm K IdealArithmeticFunction.vonMangoldt
      (fun m ↦ (m : ℂ) ^ (Complex.I * t₀)) n
  refine hbase.congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, hcoeff n,
      sub_eq_add_neg, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), Complex.cpow_neg]
    have hcpow0 : (n : ℂ) ^ (Complex.I * t₀) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn))
    field_simp [hcpow0]

/-! ### 5. Mertens' estimate -/

/-- **Mertens' estimate for `normPow K (-(I * t₀))`**:
`heckeCharVonMangoldtPoly (normPow K (-(I * t₀))) (1 + I * t₀) x - log x = O(1)` as `x → ∞`. -/
theorem isBigO_heckeCharVonMangoldtPoly_normPow_sub_log (t₀ : ℝ) :
    (fun x : ℝ ↦
        heckeCharVonMangoldtPoly (HeckeCharacter.normPow K (-(Complex.I * t₀)))
          (1 + Complex.I * t₀) x - (Real.log x : ℂ)) =O[atTop]
      fun _ ↦ (1 : ℝ) := by
  have heq (x : ℝ) :
      heckeCharVonMangoldtPoly (HeckeCharacter.normPow K (-(Complex.I * t₀)))
          (1 + Complex.I * t₀) x - (Real.log x : ℂ) =
        ((primePowerSummatory K
          (fun A ↦ primePowerWeight A / Ideal.absNorm (A : Ideal (𝓞 K))) x -
          Real.log x : ℝ) : ℂ) := by
    rw [heckeCharVonMangoldtPoly_normPow_neg_I, add_sub_cancel_right, Complex.ofReal_sub]
    congr 1
    have hsum : (∑ I ∈ idealsLE K x,
          IdealArithmeticFunction.vonMangoldt I /
            (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (1 : ℂ)) =
        idealSummatory K (fun I ↦ IdealArithmeticFunction.vonMangoldt I /
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ)) x := by
      rw [idealSummatory_apply]
      refine Finset.sum_congr rfl fun I _ ↦ by rw [Complex.cpow_one]
    rw [hsum, idealSummatory_eq_primePowerSummatory K _
      (fun A ↦ ((primePowerWeight A / Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) : ℂ))
      (fun A ↦ by rw [vonMangoldt_eq_primePowerWeight, Complex.ofReal_div, Complex.ofReal_natCast])
      (fun I hI ↦ by rw [IdealArithmeticFunction.vonMangoldt_eq_zero_of_not_isPrimePow hI,
        zero_div]),
      primePowerSummatory_apply, primePowerSummatory_apply, Complex.ofReal_sum]
  simp_rw [heq]
  exact Complex.isBigO_ofReal_left.mpr (isBigO_primePowerSummatory_div_sub_log K)

end PaperLib.NumberTheory.Hecke
