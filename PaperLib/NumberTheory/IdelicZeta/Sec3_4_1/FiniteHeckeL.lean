/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckeWeight
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.Analysis.Meromorphic.Continuation
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
public import TauCeti.NumberTheory.LFunctions.Hecke.Basic

import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeCharacterL
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic
import PaperLib.NumberTheory.HeckeAnalytic.SecB_6_1P3.NormalizedGrowth
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Analytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Moebius
import TauCeti.NumberTheory.LSeries.Twist
import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.InfinityType

/-!
# Global Finite and Partial Hecke L-Functions

For any number field `K`, any continuous Hecke character `χ : HeckeCharacter K`, and any finite
set `S : Finset (HeightOneSpectrum (𝓞 K))`, this module defines the finite Hecke L-function
`PaperLib.LFunctions.finiteHeckeL χ` and the `S`-imprimitive partial Hecke L-function
`PaperLib.LFunctions.partialHeckeL χ S` and establishes their analytic continuation, Euler
product, vertical-strip growth, and compatibility bridges.

## Main definitions

* `PaperLib.LFunctions.finiteHeckeL`: the global meromorphic continuation of the finite Hecke
  L-function `L_f(s, χ)` of a continuous Hecke character `χ`.
* `PaperLib.LFunctions.localEulerInv`: the inverse local Euler factor
  `1 - w_χ(v) * N(v)^(-(s + χ.shift))` at a finite place `v`.
* `PaperLib.LFunctions.partialHeckeL`: the `S`-imprimitive partial Hecke L-function obtained by
  deleting the Euler factors at all finite places `v ∈ S`.

## Main results

* `PaperLib.LFunctions.normPow_I_injective`: injectivity of
  `t ↦ HeckeCharacter.normPow K (Complex.I * t)`.
* `PaperLib.LFunctions.meromorphicNFOn_finiteHeckeL`,
  `PaperLib.LFunctions.meromorphicNFOn_partialHeckeL`: global meromorphic continuation in normal
  form on `ℂ`.
* `PaperLib.LFunctions.finiteHeckeL_eq_LSeries`,
  `PaperLib.LFunctions.finiteHeckeL_eq_LSeries_of_shift_eq_zero`,
  `PaperLib.LFunctions.partialHeckeL_eq_LSeries`: Dirichlet series identities on the half-plane
  of absolute convergence `1 < s.re + χ.shift`.
* `PaperLib.LFunctions.hasProd_finiteHeckeL`, `PaperLib.LFunctions.hasProd_partialHeckeL`:
  unconditional Euler products on `1 < s.re` for unitary Hecke characters.
* `PaperLib.LFunctions.analyticAt_finiteHeckeL_of_ne_pole`,
  `PaperLib.LFunctions.analyticOnNhd_finiteHeckeL_of_im_ne_neg_avgImShift`,
  `PaperLib.LFunctions.analyticOnNhd_finiteHeckeL_of_ne_normPow`,
  `PaperLib.LFunctions.analyticAt_finiteHeckeL_of_ne_normPow_pole`,
  `PaperLib.LFunctions.analyticOnNhd_partialHeckeL_of_im_ne_neg_avgImShift`,
  `PaperLib.LFunctions.analyticOnNhd_partialHeckeL_of_ne_normPow`,
  `PaperLib.LFunctions.analyticAt_partialHeckeL_of_ne_normPow_pole`: holomorphy away from the
  potential pole.
* `PaperLib.LFunctions.exists_norm_finiteHeckeL_le_on_strip`,
  `PaperLib.LFunctions.exists_norm_partialHeckeL_le_on_strip`: polynomial vertical-strip growth
  `‖L(s)‖ ≤ A * |s.im| ^ N` on every vertical strip `a ≤ s.re ≤ b`.
* `PaperLib.LFunctions.inv_norm_partialHeckeL_le_dedekindZeta`: reciprocal upper bound on
  `1 < s.re + χ.shift`.
* `PaperLib.LFunctions.finiteHeckeL_one`, `PaperLib.LFunctions.finiteHeckeL_normPow_I`,
  `PaperLib.LFunctions.finiteHeckeL_ofRayClassCharacter`,
  `PaperLib.LFunctions.finiteHeckeL_ofRayClassCharacter_eq_heckeLFunctionC`,
  `PaperLib.LFunctions.finiteHeckeL_one_rat_eq_riemannZeta`: compatibility bridges with
  `dedekindZetaC`, `heckeLFunctionC`, and `riemannZeta`.

## References

* E. Hecke, *Eine neue Art von Zetafunktionen und ihre Beziehungen zur Verteilung der
  Primzahlen*, Math. Z. **6** (1920), 11–51. DOI: `10.1007/bf01202991`.
* J. T. Tate, *Fourier analysis in number fields, and Hecke's zeta-functions*, in *Algebraic
  Number Theory* (J. W. S. Cassels and A. Fröhlich, eds.), Academic Press, 1967, 305–347.
* J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften,
  vol. 322, Springer, 1999. DOI: `10.1007/978-3-662-03983-0`.
* H. Davenport, *Multiplicative Number Theory*, 2nd ed., Graduate Texts in Mathematics, vol. 74,
  Springer, 1980. DOI: `10.1007/978-1-4757-5927-3`.
-/

public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField Set TauCeti TauCeti.GlobalNumberFields
  TauCeti.GlobalNumberFields.HeckeCharacter TauCeti.LFunctions Topology
open scoped BigOperators NumberField nonZeroDivisors

namespace PaperLib.LFunctions

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Injectivity of imaginary norm-power characters -/

/-- Purely imaginary norm-power Hecke characters `t ↦ ‖·‖ ^ (I * t)` are pairwise distinct. -/
theorem normPow_I_injective :
    Function.Injective (fun t : ℝ ↦ HeckeCharacter.normPow K (Complex.I * t)) := by
  intro t₁ t₂ h
  have ht := congrArg HeckeCharacter.infinityType h
  rw [HeckeCharacter.infinityType_normPow, HeckeCharacter.infinityType_normPow] at ht
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  rcases w.isReal_or_isComplex with hw | hw
  · have hre := congrArg (fun τ : ContinuousInfinityType K ↦ τ.realExponent ⟨w, hw⟩) ht
    have hmul : Complex.I * (t₁ : ℂ) = Complex.I * (t₂ : ℂ) := hre
    exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hmul)
  · have hcx := congrArg (fun τ : ContinuousInfinityType K ↦ τ.complexExponent ⟨w, hw⟩) ht
    have hmul : 2 * (Complex.I * (t₁ : ℂ)) = 2 * (Complex.I * (t₂ : ℂ)) := hcx
    exact Complex.ofReal_injective
      (mul_left_cancel₀ Complex.I_ne_zero (mul_left_cancel₀ two_ne_zero hmul))

/-! ### 2. Canonical definitions and local Euler factors -/

/-- The canonical finite Hecke L-function `L_f(s, χ)` of a continuous Hecke character `χ` of `K`,
defined via the canonical meromorphic continuation of the L-series of `χ.unitaryPart` shifted by
`χ.shift`. -/
def finiteHeckeL (χ : HeckeCharacter K) (s : ℂ) : ℂ :=
  TauCeti.meromorphicContinuation 1
    (LSeries (TauCeti.normCoeff K
      (unitaryHeckeWeight χ.unitaryPart
        (HeckeCharacter.shift_unitaryPart χ)).toIdealArithmeticFunction))
    (s + (χ.shift : ℂ))

/-- Definitional unfolding of `finiteHeckeL`. -/
theorem finiteHeckeL_def (χ : HeckeCharacter K) (s : ℂ) :
    finiteHeckeL χ s =
      TauCeti.meromorphicContinuation 1
        (LSeries (TauCeti.normCoeff K
          (unitaryHeckeWeight χ.unitaryPart
            (HeckeCharacter.shift_unitaryPart χ)).toIdealArithmeticFunction))
        (s + (χ.shift : ℂ)) := (rfl)

/-- The inverse local Euler factor `1 - w_χ(v) * N(v)^(-(s + χ.shift))` at a finite place `v`.
When `v.asIdeal ∣ χ.finiteConductor`, `w_χ(v) = 0` so this factor is identically `1`. -/
def localEulerInv (χ : HeckeCharacter K)
    (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) : ℂ :=
  1 - (unitaryHeckeWeight χ.unitaryPart (HeckeCharacter.shift_unitaryPart χ)).1 v.asIdeal *
    (Ideal.absNorm v.asIdeal : ℂ) ^ (-(s + (χ.shift : ℂ)))

/-- Definitional unfolding of `localEulerInv`. -/
theorem localEulerInv_def (χ : HeckeCharacter K)
    (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    localEulerInv χ v s =
      1 - (unitaryHeckeWeight χ.unitaryPart (HeckeCharacter.shift_unitaryPart χ)).1 v.asIdeal *
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-(s + (χ.shift : ℂ))) := (rfl)

private theorem heckeMultiplicativeWeight_prime_eq_primeIdealHeckeCharVal
    (χ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) :
    TauCeti.LFunctions.heckeMultiplicativeWeight χ v.asIdeal = primeIdealHeckeCharVal χ v := by
  by_cases hv : v.asIdeal ∣ χ.finiteConductor
  · rw [primeIdealHeckeCharVal_of_dvd hv]
    refine TauCeti.LFunctions.heckeMultiplicativeWeight_apply_of_not_isCoprimeTo χ fun hcop ↦ ?_
    exact (Modulus.isCoprimeTo_iff.mp hcop).2 v
      ((TauCeti.LFunctions.mem_support_finiteConductorModulus_iff χ v).mpr hv) dvd_rfl
  · obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
    have hπ' := v.isUniformizer_iff_valued_eq_exp_neg_one.mp hπ
    rw [TauCeti.LFunctions.heckeMultiplicativeWeight_apply_prime χ hv π hπ',
      primeIdealHeckeCharVal_eq_of_isUniformizer hv hπ]

/-- For a unitary Hecke character (`χ.shift = 0`), `localEulerInv χ v s` coincides with
`1 - primeIdealHeckeCharVal χ v * N(v)^(-s)`. -/
theorem localEulerInv_eq_one_sub_primeIdealHeckeCharVal {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    localEulerInv χ v s =
      1 - primeIdealHeckeCharVal χ v * (v.asIdeal.absNorm : ℂ) ^ (-s) := by
  have hunit : χ.unitaryPart = χ := (HeckeCharacter.unitaryPart_eq_self_iff χ).mpr hχ
  rw [localEulerInv_def, val_unitaryHeckeWeight, hunit,
    heckeMultiplicativeWeight_prime_eq_primeIdealHeckeCharVal, hχ, Complex.ofReal_zero, add_zero]

/-- The `S`-imprimitive Hecke L-function `L_{Σ_K - S}(χ, s)` obtained by deleting the Euler
factors at all finite places `v ∈ S`. -/
def partialHeckeL (χ : HeckeCharacter K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (s : ℂ) : ℂ :=
  (∏ v ∈ S, localEulerInv χ v s) * finiteHeckeL χ s

/-- Definitional unfolding of `partialHeckeL`. -/
theorem partialHeckeL_def (χ : HeckeCharacter K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (s : ℂ) :
    partialHeckeL χ S s = (∏ v ∈ S, localEulerInv χ v s) * finiteHeckeL χ s := (rfl)

/-- For a unitary Hecke character (`χ.shift = 0`), `partialHeckeL χ S s` factors through
`primeIdealHeckeCharVal χ v`. -/
theorem partialHeckeL_eq_prod_primeIdealHeckeCharVal {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (s : ℂ) :
    partialHeckeL χ S s =
      (∏ v ∈ S, (1 - primeIdealHeckeCharVal χ v * (v.asIdeal.absNorm : ℂ) ^ (-s))) *
        finiteHeckeL χ s := by
  rw [partialHeckeL_def]
  congr 1
  exact Finset.prod_congr rfl fun v _ ↦ localEulerInv_eq_one_sub_primeIdealHeckeCharVal hχ v s

/-- Deleting no Euler factors leaves `finiteHeckeL` unchanged. -/
@[simp]
theorem partialHeckeL_empty (χ : HeckeCharacter K) (s : ℂ) :
    partialHeckeL χ ∅ s = finiteHeckeL χ s := by
  simp [partialHeckeL_def]

/-- At any prime dividing `χ.finiteConductor`, the inverse local Euler factor equals `1`. -/
@[simp]
theorem localEulerInv_of_dvd (χ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K))
    (hv : v.asIdeal ∣ χ.finiteConductor) (s : ℂ) :
    localEulerInv χ v s = 1 := by
  rw [localEulerInv_def, val_unitaryHeckeWeight]
  have hdvd : v.asIdeal ∣ χ.unitaryPart.finiteConductor := by
    rwa [HeckeCharacter.unitaryPart_def, finiteConductor_mul_normPow]
  have hnot_cop : ¬ (finiteConductorModulus χ.unitaryPart).IsCoprimeTo v.asIdeal := fun hc ↦
    (Modulus.isCoprimeTo_iff.mp hc).2 v
      ((mem_support_finiteConductorModulus_iff _ v).mpr hdvd) dvd_rfl
  rw [heckeMultiplicativeWeight_apply_of_not_isCoprimeTo _ hnot_cop, zero_mul, sub_zero]

/-- Deleting the Euler factors at the ramified places leaves `finiteHeckeL` unchanged. -/
theorem partialHeckeL_ramifiedPlaces (χ : HeckeCharacter K) (s : ℂ) :
    partialHeckeL χ (finiteConductorModulus χ).support s = finiteHeckeL χ s := by
  rw [partialHeckeL_def]
  have hprod : ∏ v ∈ (finiteConductorModulus χ).support, localEulerInv χ v s = 1 := by
    refine Finset.prod_eq_one fun v hv ↦ ?_
    exact localEulerInv_of_dvd χ v ((mem_support_finiteConductorModulus_iff χ v).mp hv) s
  rw [hprod, one_mul]

/-- The inverse local Euler factor `s ↦ localEulerInv χ v s` is entire. -/
theorem differentiable_localEulerInv (χ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) :
    Differentiable ℂ (localEulerInv χ v) := by
  intro s
  unfold localEulerInv
  have hN0 : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := v.natCast_absNorm_ne_zero
  have hexp : DifferentiableAt ℂ (fun z : ℂ ↦ -(z + (χ.shift : ℂ))) s :=
    (differentiableAt_id.add (differentiableAt_const _)).neg
  exact (differentiableAt_const 1).sub
    ((differentiableAt_const _).mul (hexp.const_cpow (Or.inl hN0)))

private theorem differentiable_prod_localEulerInv (χ : HeckeCharacter K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Differentiable ℂ (fun z : ℂ ↦ ∏ v ∈ S, localEulerInv χ v z) := by
  induction S using Finset.induction with
  | empty => simp [differentiable_const]
  | @insert v T hv ih =>
    have hfun : (fun z : ℂ ↦ ∏ u ∈ insert v T, localEulerInv χ u z) =
        fun z ↦ localEulerInv χ v z * ∏ u ∈ T, localEulerInv χ u z :=
      funext fun z ↦ Finset.prod_insert hv
    rw [hfun]
    exact (differentiable_localEulerInv χ v).mul ih

/-- Upper bound `‖localEulerInv χ v s‖ ≤ 1 + N(v)^(-(a + χ.shift))` for `a ≤ s.re`. -/
theorem norm_localEulerInv_le_of_re_ge (χ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K))
    {a : ℝ} {s : ℂ} (hs : a ≤ s.re) :
    ‖localEulerInv χ v s‖ ≤
      1 + (Ideal.absNorm v.asIdeal : ℝ) ^ (-(a + χ.shift)) := by
  rw [localEulerInv_def]
  have hN_ge1 : (1 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
    have hpos : 0 < Ideal.absNorm v.asIdeal :=
      Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff (I := v.asIdeal)).not.mpr v.ne_bot)
    exact_mod_cast hpos
  have hw : ‖(unitaryHeckeWeight χ.unitaryPart (HeckeCharacter.shift_unitaryPart χ)).1
      v.asIdeal‖ ≤ 1 :=
    (unitaryHeckeWeight χ.unitaryPart (HeckeCharacter.shift_unitaryPart χ)).norm_le_one v.asIdeal
  have hcpow : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-(s + (χ.shift : ℂ)))‖ ≤
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-(a + χ.shift)) := by
    rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero
        ((Ideal.absNorm_eq_zero_iff (I := v.asIdeal)).not.mpr v.ne_bot))]
    have hre : (-(s + (χ.shift : ℂ))).re ≤ -(a + χ.shift) := by simp; linarith
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 hre
  calc ‖1 - (unitaryHeckeWeight χ.unitaryPart (HeckeCharacter.shift_unitaryPart χ)).1 v.asIdeal *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-(s + (χ.shift : ℂ)))‖
      ≤ ‖(1 : ℂ)‖ +
          ‖(unitaryHeckeWeight χ.unitaryPart (HeckeCharacter.shift_unitaryPart χ)).1 v.asIdeal *
            (Ideal.absNorm v.asIdeal : ℂ) ^ (-(s + (χ.shift : ℂ)))‖ := norm_sub_le _ _
    _ = 1 + ‖(unitaryHeckeWeight χ.unitaryPart (HeckeCharacter.shift_unitaryPart χ)).1 v.asIdeal‖ *
          ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-(s + (χ.shift : ℂ)))‖ := by rw [norm_one, norm_mul]
    _ ≤ 1 + 1 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-(a + χ.shift)) := by gcongr
    _ = 1 + (Ideal.absNorm v.asIdeal : ℝ) ^ (-(a + χ.shift)) := by ring

private theorem localEulerInv_ne_zero_of_re_pos (χ : HeckeCharacter K)
    (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 0 < s.re + χ.shift) :
    localEulerInv χ v s ≠ 0 := by
  rw [localEulerInv_def, sub_ne_zero]
  intro h
  have hN_gt1 : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    have hpos : 0 < Ideal.absNorm v.asIdeal :=
      Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff (I := v.asIdeal)).not.mpr v.ne_bot)
    have hne1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h1 ↦
      v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
    exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)
  have hnorm_lt : ‖(unitaryHeckeWeight χ.unitaryPart (HeckeCharacter.shift_unitaryPart χ)).1
      v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(s + (χ.shift : ℂ)))‖ < 1 := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero
        ((Ideal.absNorm_eq_zero_iff (I := v.asIdeal)).not.mpr v.ne_bot))]
    have hw :=
      (unitaryHeckeWeight χ.unitaryPart (HeckeCharacter.shift_unitaryPart χ)).norm_le_one v.asIdeal
    have hre : (-(s + (χ.shift : ℂ))).re < 0 := by simp; linarith
    have hrpow : (Ideal.absNorm v.asIdeal : ℝ) ^ (-(s + (χ.shift : ℂ))).re < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hN_gt1 hre
    calc ‖(unitaryHeckeWeight χ.unitaryPart (HeckeCharacter.shift_unitaryPart χ)).1 v.asIdeal‖ *
            (Ideal.absNorm v.asIdeal : ℝ) ^ (-(s + (χ.shift : ℂ))).re
        ≤ 1 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-(s + (χ.shift : ℂ))).re :=
          mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ < 1 := by linarith
  have h1 := congrArg norm h
  rw [norm_one] at h1
  linarith

/-- `finiteHeckeL χ` is in meromorphic normal form everywhere on `ℂ`. -/
theorem meromorphicNFOn_finiteHeckeL (χ : HeckeCharacter K) :
    MeromorphicNFOn (finiteHeckeL χ) univ := by
  have h := meromorphicNFOn_meromorphicContinuation 1
    (LSeries (TauCeti.normCoeff K
      (unitaryHeckeWeight χ.unitaryPart
        (HeckeCharacter.shift_unitaryPart χ)).toIdealArithmeticFunction))
  exact (meromorphicNFOn_comp_add_const_iff_meromorphicNFOn (c := (χ.shift : ℂ))
    (U := univ) (f := TauCeti.meromorphicContinuation 1
      (LSeries (TauCeti.normCoeff K
        (unitaryHeckeWeight χ.unitaryPart
          (HeckeCharacter.shift_unitaryPart χ)).toIdealArithmeticFunction)))).mpr
    (fun z _ ↦ h (mem_univ z))

/-! ### 3. General Hecke characters: continuation, holomorphy, Euler products, and strip growth -/

private def normalizedUnitary (χ : HeckeCharacter K) : HeckeCharacter K :=
  χ.unitaryPart * HeckeCharacter.normPow K (-(Complex.I * heckeAvgImShift χ.unitaryPart))

private theorem shift_normalizedUnitary (χ : HeckeCharacter K) :
    (normalizedUnitary χ).shift = 0 := by
  have hcast : -(Complex.I * (heckeAvgImShift χ.unitaryPart : ℂ)) =
      Complex.I * ((-heckeAvgImShift χ.unitaryPart : ℝ) : ℂ) := by
    push_cast; ring
  unfold normalizedUnitary
  rw [hcast]
  exact shift_mul_normPow_I_mul (HeckeCharacter.shift_unitaryPart χ) _

private theorem avgImShift_normalizedUnitary (χ : HeckeCharacter K) :
    heckeAvgImShift (normalizedUnitary χ) = 0 :=
  heckeAvgImShift_mul_normPow_neg χ.unitaryPart

private theorem LSeries_unitaryPart_eq_normalized (χ : HeckeCharacter K) (s : ℂ) :
    LSeries (normCoeff K
        (unitaryHeckeWeight χ.unitaryPart
          (HeckeCharacter.shift_unitaryPart χ)).toIdealArithmeticFunction) s =
      LSeries (normCoeff K
        (unitaryHeckeWeight (normalizedUnitary χ)
          (shift_normalizedUnitary χ)).toIdealArithmeticFunction)
        (s + Complex.I * (heckeAvgImShift χ.unitaryPart : ℂ)) := by
  set t₀ : ℝ := heckeAvgImShift χ.unitaryPart
  have hcast : -(Complex.I * (t₀ : ℂ)) = Complex.I * ((-t₀ : ℝ) : ℂ) := by push_cast; ring
  have hwt : unitaryHeckeWeight (normalizedUnitary χ) (shift_normalizedUnitary χ) =
      UnitaryIdealWeight.normTwist (Complex.I * ((-t₀ : ℝ) : ℂ)) (by simp)
        (unitaryHeckeWeight χ.unitaryPart (HeckeCharacter.shift_unitaryPart χ)) := by
    have h1 := unitaryHeckeWeight_mul_normPow χ.unitaryPart (HeckeCharacter.shift_unitaryPart χ)
      (-t₀)
    have hchar : normalizedUnitary χ = χ.unitaryPart * HeckeCharacter.normPow K
        (Complex.I * ((-t₀ : ℝ) : ℂ)) := by
      unfold normalizedUnitary; rw [hcast]
    convert h1 using 1
    exact Subtype.ext (by simp [hchar])
  have hcoeff : normCoeff K
        (unitaryHeckeWeight (normalizedUnitary χ)
          (shift_normalizedUnitary χ)).toIdealArithmeticFunction =
      fun n ↦ normCoeff K
        (unitaryHeckeWeight χ.unitaryPart
          (HeckeCharacter.shift_unitaryPart χ)).toIdealArithmeticFunction n *
        (n : ℂ) ^ (-(Complex.I * ((-t₀ : ℝ) : ℂ))) := by
    funext n
    rw [hwt]
    exact UnitaryIdealWeight.normCoeff_normTwist (Complex.I * ((-t₀ : ℝ) : ℂ)) (by simp)
      (unitaryHeckeWeight χ.unitaryPart (HeckeCharacter.shift_unitaryPart χ)) n
  rw [hcoeff]
  have htw := TauCeti.LSeries.LSeries_mul_natCast_cpow_neg
    (fun n ↦ normCoeff K (unitaryHeckeWeight χ.unitaryPart
      (HeckeCharacter.shift_unitaryPart χ)).toIdealArithmeticFunction n)
    (Complex.I * ((-t₀ : ℝ) : ℂ)) (s + Complex.I * (t₀ : ℂ))
  rw [htw]
  congr 1
  push_cast
  ring

private theorem exists_global_L_model (χ : HeckeCharacter K) :
    ∃ L₀ : ℂ → ℂ,
      Meromorphic L₀ ∧
      AnalyticOnNhd ℂ L₀ {s : ℂ | s ≠ 1} ∧
      (∀ s : ℂ, 1 < (s + (χ.shift : ℂ)).re →
        finiteHeckeL χ s =
          LSeries (normCoeff K (unitaryHeckeWeight χ.unitaryPart
            (HeckeCharacter.shift_unitaryPart χ)).toIdealArithmeticFunction)
            (s + (χ.shift : ℂ))) ∧
      (∀ s : ℂ, s + (χ.shift : ℂ) + Complex.I * (heckeAvgImShift χ.unitaryPart : ℂ) ≠ 1 →
        finiteHeckeL χ s =
          L₀ (s + (χ.shift : ℂ) + Complex.I * (heckeAvgImShift χ.unitaryPart : ℂ))) ∧
      (∀ {a b : ℝ}, a ≤ b →
        ∃ (N : ℕ) (A₀ T₀ : ℝ), 0 < A₀ ∧ 1 < T₀ ∧
          ∀ s : ℂ, a ≤ s.re → s.re ≤ b → T₀ < |s.im| → ‖L₀ s‖ ≤ A₀ * |s.im| ^ N) := by
  obtain ⟨L₀, hL₀_m, hL₀_an, hL₀_eq, hL₀_gr⟩ :=
    exists_global_continuation_and_growth_normalized
      (shift_normalizedUnitary χ) (avgImShift_normalizedUnitary χ)
  set t₀ : ℝ := heckeAvgImShift χ.unitaryPart
  let G : ℂ → ℂ := fun z ↦ L₀ (z + Complex.I * (t₀ : ℂ))
  have hshift_an (c z : ℂ) : AnalyticAt ℂ (fun w : ℂ ↦ w + c) z :=
    analyticAt_id.add analyticAt_const
  have hG_m : Meromorphic G := fun z ↦
    MeromorphicAt.comp_analyticAt (f := L₀) (g := fun w : ℂ ↦ w + Complex.I * (t₀ : ℂ))
      (hL₀_m (z + Complex.I * (t₀ : ℂ))) (hshift_an (Complex.I * (t₀ : ℂ)) z)
  have hG_an_hp : AnalyticOnNhd ℂ G {z : ℂ | 1 < z.re} := fun z hz ↦ by
    have hz1 : 1 < z.re := hz
    exact AnalyticAt.comp (g := L₀) (f := fun w : ℂ ↦ w + Complex.I * (t₀ : ℂ))
      (hL₀_an (z + Complex.I * (t₀ : ℂ)) fun h1 ↦ by
        have := congrArg Complex.re h1; simp at this; linarith)
      (hshift_an (Complex.I * (t₀ : ℂ)) z)
  have hG_eq : EqOn G (LSeries (normCoeff K (unitaryHeckeWeight χ.unitaryPart
      (HeckeCharacter.shift_unitaryPart χ)).toIdealArithmeticFunction)) {z : ℂ | 1 < z.re} := by
    intro z hz
    dsimp only [G]
    rw [LSeries_unitaryPart_eq_normalized χ z]
    exact hL₀_eq (by simpa using hz)
  refine ⟨L₀, hL₀_m, hL₀_an, ?_, ?_, hL₀_gr⟩
  · intro s hs
    rw [finiteHeckeL_def, meromorphicContinuation_apply hG_m hG_an_hp hG_eq (hG_an_hp _ hs)]
    exact hG_eq hs
  · intro s hs1
    rw [finiteHeckeL_def]
    have hGs : AnalyticAt ℂ G (s + (χ.shift : ℂ)) :=
      AnalyticAt.comp (g := L₀) (f := fun w : ℂ ↦ w + Complex.I * (t₀ : ℂ))
        (hL₀_an _ hs1) (hshift_an (Complex.I * (t₀ : ℂ)) (s + (χ.shift : ℂ)))
    exact meromorphicContinuation_apply hG_m hG_an_hp hG_eq hGs

/-- On the half-plane of absolute convergence `1 < s.re + χ.shift`, `finiteHeckeL χ s` agrees
with the Dirichlet series of `χ.unitaryPart` evaluated at `s + χ.shift`. -/
theorem finiteHeckeL_eq_LSeries (χ : HeckeCharacter K) {s : ℂ} (hs : 1 < s.re + χ.shift) :
    finiteHeckeL χ s =
      LSeries (normCoeff K
        (unitaryHeckeWeight χ.unitaryPart
          (HeckeCharacter.shift_unitaryPart χ)).toIdealArithmeticFunction)
        (s + (χ.shift : ℂ)) := by
  obtain ⟨_, _, _, heq, _, _⟩ := exists_global_L_model χ
  exact heq s (by simpa using hs)

/-- On `1 < s.re`, for a unitary Hecke character (`χ.shift = 0`), `finiteHeckeL χ s` agrees with
the Dirichlet series of `unitaryHeckeWeight χ hχ`. -/
theorem finiteHeckeL_eq_LSeries_of_shift_eq_zero (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {s : ℂ} (hs : 1 < s.re) :
    finiteHeckeL χ s =
      LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s := by
  have hunit : χ.unitaryPart = χ := (HeckeCharacter.unitaryPart_eq_self_iff χ).mpr hχ
  have h := finiteHeckeL_eq_LSeries χ (s := s) (by simpa [hχ] using hs)
  rw [h, hχ, Complex.ofReal_zero, add_zero]
  have hwt : unitaryHeckeWeight χ.unitaryPart (HeckeCharacter.shift_unitaryPart χ) =
      unitaryHeckeWeight χ hχ :=
    Subtype.ext (by simp only [val_unitaryHeckeWeight, hunit])
  rw [hwt]

/-- **Euler product for `finiteHeckeL`**: on `1 < s.re` for a unitary Hecke character,
`finiteHeckeL χ s` is the unrestricted infinite product over all height-one primes `v` of
`(1 - primeIdealHeckeCharVal χ v * N(v) ^ (-s))⁻¹`. -/
theorem hasProd_finiteHeckeL (χ : HeckeCharacter K) (hχ : χ.shift = 0) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦
        (1 - primeIdealHeckeCharVal χ v * (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹)
      (finiteHeckeL χ s) := by
  rw [finiteHeckeL_eq_LSeries_of_shift_eq_zero χ hχ hs]
  have hsum := TauCeti.summable_idealTerm_of_unitary_of_one_lt_re
    (unitaryHeckeWeight χ hχ) hs
  rw [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] at hsum ⊢
  have hprod := (unitaryHeckeWeight χ hχ).1.hasProd_eulerFactor hsum
  refine hprod.congr_fun fun v ↦ ?_
  rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_prime_eq_primeIdealHeckeCharVal,
    Complex.cpow_neg, div_eq_mul_inv]

/-- `finiteHeckeL χ` is analytic away from the single potential pole
`1 - (χ.shift : ℂ) - I * heckeAvgImShift χ.unitaryPart`. -/
theorem analyticAt_finiteHeckeL_of_ne_pole (χ : HeckeCharacter K) {s : ℂ}
    (hs : s + (χ.shift : ℂ) + Complex.I * (heckeAvgImShift χ.unitaryPart : ℂ) ≠ 1) :
    AnalyticAt ℂ (finiteHeckeL χ) s := by
  obtain ⟨L₀, _, hL₀_an, _, hval, _⟩ := exists_global_L_model χ
  set t₀ : ℝ := heckeAvgImShift χ.unitaryPart
  have hopen : IsOpen {z : ℂ | z + (χ.shift : ℂ) + Complex.I * (t₀ : ℂ) ≠ 1} :=
    isOpen_ne.preimage ((continuous_id.add continuous_const).add continuous_const)
  have hshift : AnalyticAt ℂ (fun z : ℂ ↦ z + (χ.shift : ℂ) + Complex.I * (t₀ : ℂ)) s :=
    ((differentiable_id.add (differentiable_const _)).add (differentiable_const _)).analyticAt s
  have hcomp : AnalyticAt ℂ (fun z : ℂ ↦ L₀ (z + (χ.shift : ℂ) + Complex.I * (t₀ : ℂ))) s :=
    AnalyticAt.comp (g := L₀) (f := fun z : ℂ ↦ z + (χ.shift : ℂ) + Complex.I * (t₀ : ℂ))
      (hL₀_an _ hs) hshift
  refine hcomp.congr ?_
  filter_upwards [hopen.mem_nhds hs] with z hz
  exact (hval z hz).symm

/-- `finiteHeckeL χ` is analytic away from the horizontal line
`Im s = -heckeAvgImShift χ.unitaryPart`. -/
theorem analyticOnNhd_finiteHeckeL_of_im_ne_neg_avgImShift (χ : HeckeCharacter K) :
    AnalyticOnNhd ℂ (finiteHeckeL χ) {s : ℂ | s.im ≠ -heckeAvgImShift χ.unitaryPart} := by
  intro s hs
  refine analyticAt_finiteHeckeL_of_ne_pole χ fun h1 ↦ ?_
  have him := congrArg Complex.im h1
  simp at him
  exact hs (by linarith)

private theorem isPreconnected_re_pos : IsPreconnected {s : ℂ | 0 < s.re} := by
  refine Convex.isPreconnected fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_
  change 0 < (a • z₁ + b • z₂).re
  have hre : (a • z₁ + b • z₂).re = a * z₁.re + b * z₂.re := by simp [Complex.real_smul]
  rw [hre]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb' : b = 1 := by linarith
    rw [hb', zero_mul, zero_add, one_mul]; exact hz₂
  · nlinarith [mul_pos ha' hz₁, mul_nonneg hb (le_of_lt hz₂)]

/-- For a unitary Hecke character `χ` that is not a purely imaginary norm power, `finiteHeckeL χ`
is analytic on the entire right half-plane `{s : ℂ | 0 < s.re}`. -/
theorem analyticOnNhd_finiteHeckeL_of_ne_normPow {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * t)) :
    AnalyticOnNhd ℂ (finiteHeckeL χ) {s : ℂ | 0 < s.re} := by
  obtain ⟨f, hf_an, hf_eq⟩ :=
    exists_analyticOnNhd_eqOn_LSeries_unitaryHeckeCharacter hχ hnt
  have hsub_mero : MeromorphicOn (finiteHeckeL χ - f) {s : ℂ | 0 < s.re} :=
    MeromorphicOn.sub (fun s _ ↦ (meromorphicNFOn_finiteHeckeL χ).meromorphicOn s (mem_univ s))
      hf_an.meromorphicOn
  have h2_mem : (2 : ℂ) ∈ {s : ℂ | 0 < s.re} := by norm_num
  have hzero_near_2 : (finiteHeckeL χ - f) =ᶠ[𝓝[≠] (2 : ℂ)] 0 := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by norm_num : 1 < (2 : ℂ).re))] with z hz
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    rw [finiteHeckeL_eq_LSeries_of_shift_eq_zero χ hχ hz, hf_eq hz]
  have hord2 : meromorphicOrderAt (finiteHeckeL χ - f) (2 : ℂ) = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr hzero_near_2
  intro s hs
  have hev : finiteHeckeL χ =ᶠ[𝓝[≠] s] f := by
    have hords : meromorphicOrderAt (finiteHeckeL χ - f) s = ⊤ :=
      hsub_mero.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_re_pos h2_mem hs hord2
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp hords] with z hz
    exact sub_eq_zero.mp hz
  have hs_an : AnalyticAt ℂ (finiteHeckeL χ) s := by
    by_contra hnot
    have hneg := ((meromorphicNFAt_iff_analyticAt_or.mp
      (meromorphicNFOn_finiteHeckeL χ (mem_univ s))).resolve_left hnot).2.1
    have hord_eq : meromorphicOrderAt (finiteHeckeL χ) s = meromorphicOrderAt f s :=
      meromorphicOrderAt_congr hev
    have hf_s : AnalyticAt ℂ f s := hf_an s hs
    have hnonneg : (0 : WithTop ℤ) ≤ meromorphicOrderAt f s :=
      hf_s.meromorphicOrderAt_nonneg
    rw [← hord_eq] at hnonneg
    exact (not_le_of_gt hneg) hnonneg
  exact hs_an

private theorem LSeries_unitaryHeckeWeight_normPow_I (t : ℝ) (s : ℂ) :
    LSeries (normCoeff K
        (unitaryHeckeWeight
          (HeckeCharacter.normPow K (Complex.I * t)) (by simp)).toIdealArithmeticFunction) s =
      NumberField.dedekindZeta K (s + Complex.I * t) := by
  have hw : unitaryHeckeWeight
      (HeckeCharacter.normPow K (Complex.I * t)) (by simp) =
      UnitaryIdealWeight.normTwist (Complex.I * t) (by simp) 1 := by
    have hmul := unitaryHeckeWeight_mul_normPow (1 : HeckeCharacter K)
      HeckeCharacter.shift_one t
    rw [unitaryHeckeWeight_one] at hmul
    have harg : (1 : HeckeCharacter K) * HeckeCharacter.normPow K (Complex.I * t) =
        HeckeCharacter.normPow K (Complex.I * t) :=
      ContinuousMonoidHom.ext fun _ ↦ one_mul _
    refine Eq.trans ?_ hmul
    congr 1
    exact harg.symm
  rw [hw, funext (UnitaryIdealWeight.normCoeff_normTwist (Complex.I * t) (by simp) 1),
    TauCeti.LSeries.LSeries_mul_natCast_cpow_neg,
    UnitaryIdealWeight.toIdealArithmeticFunction_one,
    ← dedekindZeta_eq_LSeries_normCoeff_one]

/-- For a purely imaginary norm-power character `normPow K (I * t)`, `finiteHeckeL` equals the
shifted Dedekind zeta function `s ↦ dedekindZetaC K (s + I * t)`. -/
theorem finiteHeckeL_normPow_I (t : ℝ) (s : ℂ) :
    finiteHeckeL (HeckeCharacter.normPow K (Complex.I * t)) s =
      dedekindZetaC K (s + Complex.I * t) := by
  have hshift : (HeckeCharacter.normPow K (Complex.I * t)).shift = 0 := by simp
  have hunit : (HeckeCharacter.normPow K (Complex.I * t)).unitaryPart =
      HeckeCharacter.normPow K (Complex.I * t) :=
    (HeckeCharacter.unitaryPart_eq_self_iff _).mpr hshift
  have hL : LSeries (normCoeff K
      (unitaryHeckeWeight (HeckeCharacter.normPow K (Complex.I * t)).unitaryPart
        (HeckeCharacter.shift_unitaryPart _)).toIdealArithmeticFunction) =
      fun z ↦ NumberField.dedekindZeta K (z + Complex.I * t) := by
    funext z
    have hwt : unitaryHeckeWeight (HeckeCharacter.normPow K (Complex.I * t)).unitaryPart
        (HeckeCharacter.shift_unitaryPart _) =
        unitaryHeckeWeight (HeckeCharacter.normPow K (Complex.I * t)) (by simp) := by
      congr 1
    rw [hwt]
    exact LSeries_unitaryHeckeWeight_normPow_I t z
  rw [finiteHeckeL_def, hshift, Complex.ofReal_zero, add_zero, hL]
  have hnf : MeromorphicNFOn (fun z : ℂ ↦ dedekindZetaC K (z + Complex.I * t)) univ :=
    (meromorphicNFOn_comp_add_const_iff_meromorphicNFOn (c := Complex.I * t) (U := univ)
      (f := dedekindZetaC K)).mpr (fun z _ ↦ meromorphicNFOn_dedekindZetaC K (mem_univ z))
  have heqOn : EqOn (fun z : ℂ ↦ dedekindZetaC K (z + Complex.I * t))
      (fun z : ℂ ↦ NumberField.dedekindZeta K (z + Complex.I * t)) {z : ℂ | 1 < z.re} := by
    intro z hz
    have hz' : 1 < (z + Complex.I * t).re := by simpa using hz
    exact dedekindZetaC_eq_dedekindZeta hz'
  exact congrFun (meromorphicContinuation_eq hnf heqOn) s

/-- For any unitary Hecke character `χ`, `finiteHeckeL χ` is analytic at every point `s` with
`0 < s.re` away from the unique potential pole `s = 1 - I * t` when `χ = normPow K (I * t)`. -/
theorem analyticAt_finiteHeckeL_of_ne_normPow_pole (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {s : ℂ} (hs : 0 < s.re)
    (hpole : ∀ t : ℝ, χ = HeckeCharacter.normPow K (Complex.I * t) → s ≠ 1 - Complex.I * t) :
    AnalyticAt ℂ (finiteHeckeL χ) s := by
  by_cases h : ∃ t : ℝ, χ = HeckeCharacter.normPow K (Complex.I * t)
  · obtain ⟨t, rfl⟩ := h
    have hfun : finiteHeckeL (HeckeCharacter.normPow K (Complex.I * t)) =
        fun z ↦ dedekindZetaC K (z + Complex.I * t) :=
      funext (finiteHeckeL_normPow_I t)
    rw [hfun]
    have hne1 : s + Complex.I * t ≠ 1 := fun h1 ↦
      hpole t rfl (eq_sub_of_add_eq h1)
    exact AnalyticAt.comp (g := dedekindZetaC K)
      (f := fun z : ℂ ↦ z + Complex.I * t)
      (analyticOnNhd_dedekindZetaC_compl_one (s + Complex.I * t) hne1)
      (analyticAt_id.add analyticAt_const)
  · exact analyticOnNhd_finiteHeckeL_of_ne_normPow hχ (by simpa [not_exists] using h) s hs

/-- `partialHeckeL χ S` is analytic away from `Im s = -heckeAvgImShift χ.unitaryPart`. -/
theorem analyticOnNhd_partialHeckeL_of_im_ne_neg_avgImShift (χ : HeckeCharacter K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    AnalyticOnNhd ℂ (partialHeckeL χ S) {s : ℂ | s.im ≠ -heckeAvgImShift χ.unitaryPart} := by
  intro s hs
  have heq : partialHeckeL χ S = (fun z : ℂ ↦ ∏ v ∈ S, localEulerInv χ v z) * finiteHeckeL χ :=
    funext fun z ↦ partialHeckeL_def χ S z
  rw [heq]
  exact ((differentiable_prod_localEulerInv χ S).analyticAt s).mul
    (analyticOnNhd_finiteHeckeL_of_im_ne_neg_avgImShift χ s hs)

/-- For a unitary Hecke character `χ` that is not a purely imaginary norm power,
`partialHeckeL χ S` is analytic on `{s : ℂ | 0 < s.re}`. -/
theorem analyticOnNhd_partialHeckeL_of_ne_normPow (S : Finset (HeightOneSpectrum (𝓞 K)))
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * t)) :
    AnalyticOnNhd ℂ (partialHeckeL χ S) {s : ℂ | 0 < s.re} := by
  intro s hs
  have heq : partialHeckeL χ S = (fun z : ℂ ↦ ∏ v ∈ S, localEulerInv χ v z) * finiteHeckeL χ :=
    funext fun z ↦ partialHeckeL_def χ S z
  rw [heq]
  exact ((differentiable_prod_localEulerInv χ S).analyticAt s).mul
    (analyticOnNhd_finiteHeckeL_of_ne_normPow hχ hnt s hs)

/-- For any unitary Hecke character `χ`, `partialHeckeL χ S` is analytic at every point `s` with
`0 < s.re` away from `s = 1 - I * t` when `χ = normPow K (I * t)`. -/
theorem analyticAt_partialHeckeL_of_ne_normPow_pole (S : Finset (HeightOneSpectrum (𝓞 K)))
    (χ : HeckeCharacter K) (hχ : χ.shift = 0) {s : ℂ} (hs : 0 < s.re)
    (hpole : ∀ t : ℝ, χ = HeckeCharacter.normPow K (Complex.I * t) → s ≠ 1 - Complex.I * t) :
    AnalyticAt ℂ (partialHeckeL χ S) s := by
  have heq : partialHeckeL χ S = (fun z : ℂ ↦ ∏ v ∈ S, localEulerInv χ v z) * finiteHeckeL χ :=
    funext fun z ↦ partialHeckeL_def χ S z
  rw [heq]
  exact ((differentiable_prod_localEulerInv χ S).analyticAt s).mul
    (analyticAt_finiteHeckeL_of_ne_normPow_pole χ hχ hs hpole)

/-- `partialHeckeL χ S` is in meromorphic normal form everywhere on `ℂ`. -/
theorem meromorphicNFOn_partialHeckeL (χ : HeckeCharacter K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    MeromorphicNFOn (partialHeckeL χ S) univ := by
  have heq : partialHeckeL χ S = (fun z : ℂ ↦ ∏ v ∈ S, localEulerInv χ v z) * finiteHeckeL χ :=
    funext fun z ↦ partialHeckeL_def χ S z
  rw [heq]
  intro s _
  have hprod_an : AnalyticAt ℂ (fun z : ℂ ↦ ∏ v ∈ S, localEulerInv χ v z) s :=
    (differentiable_prod_localEulerInv χ S).analyticAt s
  by_cases hpole : s + (χ.shift : ℂ) + Complex.I * (heckeAvgImShift χ.unitaryPart : ℂ) = 1
  · have hre1 : s.re + χ.shift = 1 := by
      have := congrArg Complex.re hpole; simp at this; linarith
    have hprod_ne : (∏ v ∈ S, localEulerInv χ v s) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun v _ ↦
        localEulerInv_ne_zero_of_re_pos χ v (by linarith)
    exact (meromorphicNFAt_mul_iff_right (f := finiteHeckeL χ) hprod_an hprod_ne).mpr
      (meromorphicNFOn_finiteHeckeL χ (mem_univ s))
  · exact (hprod_an.mul (analyticAt_finiteHeckeL_of_ne_pole χ hpole)).meromorphicNFAt

/-- On `1 < s.re + χ.shift`, `partialHeckeL χ S s` equals the Dirichlet series of the unitary
Hecke weight restricted away from `S`. -/
theorem partialHeckeL_eq_LSeries (χ : HeckeCharacter K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) {s : ℂ} (hs : 1 < s.re + χ.shift) :
    partialHeckeL χ S s =
      LSeries (normCoeff K
        ((unitaryHeckeWeight χ.unitaryPart
          (HeckeCharacter.shift_unitaryPart χ)).restrictAway
            (S : Set (HeightOneSpectrum (𝓞 K))) S.finite_toSet).toIdealArithmeticFunction)
        (s + (χ.shift : ℂ)) := by
  set w := unitaryHeckeWeight χ.unitaryPart (HeckeCharacter.shift_unitaryPart χ)
  have hs' : 1 < (s + (χ.shift : ℂ)).re := by simpa using hs
  have hsum : Summable (idealTerm K w.1.toIdealArithmeticFunction (s + (χ.shift : ℂ))) := by
    rw [← UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
    exact summable_idealTerm_of_unitary_of_one_lt_re w hs'
  have hrest := w.1.LSeries_restrictAway S hsum
  have hprod : (∏ v ∈ S, localEulerInv χ v s) =
      ∏ v ∈ S, (1 - w.1 v.asIdeal / (Ideal.absNorm v.asIdeal : ℂ) ^ (s + (χ.shift : ℂ))) :=
    Finset.prod_congr rfl fun v _ ↦ by
      rw [localEulerInv_def, Complex.cpow_neg, div_eq_mul_inv]
  rw [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val, UnitaryIdealWeight.val_restrictAway,
    hrest, partialHeckeL_def, finiteHeckeL_eq_LSeries χ hs,
    UnitaryIdealWeight.toIdealArithmeticFunction_eq_val, hprod, mul_comm]

/-- **Euler product for `partialHeckeL`**: on `1 < s.re` for a unitary Hecke character,
`partialHeckeL χ S s` is the unrestricted infinite product over all height-one primes `v ∉ S` of
`(1 - primeIdealHeckeCharVal χ v * N(v) ^ (-s))⁻¹`. -/
theorem hasProd_partialHeckeL (S : Finset (HeightOneSpectrum (𝓞 K))) (χ : HeckeCharacter K)
    (hχ : χ.shift = 0) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦
        if v ∈ S then 1 else (1 - primeIdealHeckeCharVal χ v * (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹)
      (partialHeckeL χ S s) := by
  have hfull := hasProd_finiteHeckeL χ hχ hs
  have hsum := TauCeti.summable_idealTerm_of_unitary_of_one_lt_re
    (unitaryHeckeWeight χ hχ) hs
  rw [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] at hsum
  have hS : HasProd
      (fun v : HeightOneSpectrum (𝓞 K) ↦
        if v ∈ S then 1 - primeIdealHeckeCharVal χ v * (v.asIdeal.absNorm : ℂ) ^ (-s) else 1)
      (∏ v ∈ S, (1 - primeIdealHeckeCharVal χ v * (v.asIdeal.absNorm : ℂ) ^ (-s))) := by
    have h := hasProd_prod_of_ne_finset_one (s := S) (L := SummationFilter.unconditional _)
      (f := fun v : HeightOneSpectrum (𝓞 K) ↦
        if v ∈ S then 1 - primeIdealHeckeCharVal χ v * (v.asIdeal.absNorm : ℂ) ^ (-s) else 1)
      (fun v hv ↦ by simp [hv])
    rwa [Finset.prod_ite_mem, Finset.inter_self] at h
  have hmul : HasProd
      (fun v : HeightOneSpectrum (𝓞 K) ↦
        (if v ∈ S then 1 - primeIdealHeckeCharVal χ v * (v.asIdeal.absNorm : ℂ) ^ (-s) else 1) *
          (1 - primeIdealHeckeCharVal χ v * (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹)
      (partialHeckeL χ S s) := by
    rw [partialHeckeL_eq_prod_primeIdealHeckeCharVal hχ]
    exact hS.mul hfull
  refine hmul.congr_fun fun v ↦ ?_
  by_cases hv : v ∈ S
  · simp only [hv, ↓reduceIte]
    have hne : 1 - primeIdealHeckeCharVal χ v * (v.asIdeal.absNorm : ℂ) ^ (-s) ≠ 0 := by
      have h0 :=
        (unitaryHeckeWeight χ hχ).1.one_sub_div_ne_zero_of_summable_idealTerm hsum v
      rwa [val_unitaryHeckeWeight, heckeMultiplicativeWeight_prime_eq_primeIdealHeckeCharVal,
        div_eq_mul_inv, ← Complex.cpow_neg] at h0
    exact (mul_inv_cancel₀ hne).symm
  · simp [hv]

/-- **Polynomial vertical-strip growth of `finiteHeckeL χ`**: on every vertical strip
`a ≤ s.re ≤ b`, `‖finiteHeckeL χ s‖ ≤ A₀ * |s.im| ^ N` for `|s.im| > T₀`. -/
theorem exists_norm_finiteHeckeL_le_on_strip
    (χ : HeckeCharacter K) {a b : ℝ} (hab : a ≤ b) :
    ∃ (N : ℕ) (A₀ T₀ : ℝ), 0 < A₀ ∧ 1 < T₀ ∧
      ∀ s : ℂ, a ≤ s.re → s.re ≤ b → T₀ < |s.im| →
        ‖finiteHeckeL χ s‖ ≤ A₀ * |s.im| ^ N := by
  obtain ⟨L₀, _, _, _, hval, hgr⟩ := exists_global_L_model χ
  set t₀ : ℝ := heckeAvgImShift χ.unitaryPart
  have hab_s : a + χ.shift ≤ b + χ.shift := by linarith
  obtain ⟨N, A_L, T_L, hA_L, hT_L, hL_bd⟩ :=
    hgr (a := a + χ.shift) (b := b + χ.shift) hab_s
  set T₀ : ℝ := max (T_L + |t₀| + 1) (2 * |t₀| + 2)
  have hT₀ : 1 < T₀ := lt_of_lt_of_le (by linarith [abs_nonneg t₀]) (le_max_right _ _)
  refine ⟨N, A_L * (2 : ℝ) ^ N, T₀, by positivity, hT₀, fun s hsa hsb hsim ↦ ?_⟩
  set w : ℂ := s + (χ.shift : ℂ) + Complex.I * (t₀ : ℂ)
  have hw_re : w.re = s.re + χ.shift := by simp [w]
  have hw_im : w.im = s.im + t₀ := by simp [w]
  have hw_im_gt : T_L < |w.im| := by
    rw [hw_im]
    have h1 : |s.im| - |t₀| ≤ |s.im + t₀| := by
      simpa [sub_neg_eq_add] using abs_sub_abs_le_abs_sub s.im (-t₀)
    have h2 : T_L + |t₀| + 1 < |s.im| := lt_of_le_of_lt (le_max_left _ _) hsim
    linarith
  have hw_im_le : |w.im| ≤ 2 * |s.im| := by
    rw [hw_im]
    have h1 := abs_add_le s.im t₀
    have h2 : 2 * |t₀| + 2 < |s.im| := lt_of_le_of_lt (le_max_right _ _) hsim
    linarith
  have hw_im_pos : 0 < |w.im| := lt_trans (lt_trans zero_lt_one hT_L) hw_im_gt
  have hw1 : w ≠ 1 := fun h ↦ by
    rw [h, Complex.one_im, abs_zero] at hw_im_pos; exact lt_irrefl 0 hw_im_pos
  rw [hval s hw1]
  calc ‖L₀ w‖
      ≤ A_L * |w.im| ^ N := hL_bd w (by linarith) (by linarith) hw_im_gt
    _ ≤ A_L * (2 * |s.im|) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hw_im_le N) hA_L.le
    _ = A_L * (2 : ℝ) ^ N * |s.im| ^ N := by rw [mul_pow]; ring

/-- **Polynomial vertical-strip growth of `partialHeckeL χ S`**: on every vertical strip
`a ≤ s.re ≤ b`, `‖partialHeckeL χ S s‖ ≤ A₁ * |s.im| ^ N` for `|s.im| > T₀`. -/
theorem exists_norm_partialHeckeL_le_on_strip
    (χ : HeckeCharacter K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) {a b : ℝ} (hab : a ≤ b) :
    ∃ (N : ℕ) (A₁ T₀ : ℝ), 0 < A₁ ∧ 1 < T₀ ∧
      ∀ s : ℂ, a ≤ s.re → s.re ≤ b → T₀ < |s.im| →
        ‖partialHeckeL χ S s‖ ≤ A₁ * |s.im| ^ N := by
  obtain ⟨N, A₀, T₀, hA₀, hT₀, hL_bd⟩ := exists_norm_finiteHeckeL_le_on_strip χ hab
  set C_S : ℝ := ∏ v ∈ S, (1 + (Ideal.absNorm v.asIdeal : ℝ) ^ (-(a + χ.shift)))
  have hC_S : 0 < C_S := Finset.prod_pos fun v _ ↦ by
    have hpos : (0 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-(a + χ.shift)) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    linarith
  refine ⟨N, C_S * A₀, T₀, mul_pos hC_S hA₀, hT₀, fun s hsa hsb hsim ↦ ?_⟩
  rw [partialHeckeL_def, norm_mul, norm_prod]
  have hprod_le : (∏ v ∈ S, ‖localEulerInv χ v s‖) ≤ C_S :=
    Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun v _ ↦
      norm_localEulerInv_le_of_re_ge χ v hsa
  calc (∏ v ∈ S, ‖localEulerInv χ v s‖) * ‖finiteHeckeL χ s‖
      ≤ C_S * (A₀ * |s.im| ^ N) :=
        mul_le_mul hprod_le (hL_bd s hsa hsb hsim) (norm_nonneg _) hC_S.le
    _ = C_S * A₀ * |s.im| ^ N := by ring

/-! ### 4. Nonvanishing and lower bound on `1 < s.re + χ.shift` -/

/-- **Dirichlet-inverse lower bound on `1 < s.re + χ.shift`**: `partialHeckeL χ S s` is nonzero
and `‖partialHeckeL χ S s‖⁻¹ ≤ (dedekindZeta K (s.re + χ.shift)).re`. -/
theorem inv_norm_partialHeckeL_le_dedekindZeta
    (χ : HeckeCharacter K)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    {s : ℂ} (hs : 1 < s.re + χ.shift) :
    partialHeckeL χ S s ≠ 0 ∧
      0 < (NumberField.dedekindZeta K ((s.re + χ.shift : ℝ) : ℂ)).re ∧
      ‖partialHeckeL χ S s‖⁻¹ ≤
        (NumberField.dedekindZeta K ((s.re + χ.shift : ℝ) : ℂ)).re := by
  set w_S : UnitaryIdealWeight K :=
    (unitaryHeckeWeight χ.unitaryPart (HeckeCharacter.shift_unitaryPart χ)).restrictAway
      (S : Set (HeightOneSpectrum (𝓞 K))) S.finite_toSet
  set z : ℂ := s + (χ.shift : ℂ)
  have hz : 1 < z.re := by simpa [z] using hs
  have hz_re : z.re = s.re + χ.shift := by simp [z]
  let g_S : IdealArithmeticFunction K := fun I ↦
    IdealArithmeticFunction.moebius I * w_S.1 (I : Ideal (𝓞 K))
  have hg_bdd : ∀ I : (Ideal (𝓞 K))⁰, ‖g_S I‖ ≤ 1 := fun I ↦ by
    dsimp only [g_S]
    rw [norm_mul]
    have hμ : ‖(IdealArithmeticFunction.moebius : IdealArithmeticFunction K) I‖ ≤ 1 := by
      by_cases hsq : Squarefree (I : Ideal (𝓞 K))
      · rw [IdealArithmeticFunction.moebius_apply_of_squarefree hsq, norm_pow, norm_neg, norm_one,
          one_pow]
      · rw [IdealArithmeticFunction.moebius_of_not_squarefree hsq, norm_zero]; exact zero_le_one
    have hw := w_S.norm_le_one (I : Ideal (𝓞 K))
    calc ‖(IdealArithmeticFunction.moebius : IdealArithmeticFunction K) I‖ *
            ‖w_S.1 (I : Ideal (𝓞 K))‖
        ≤ 1 * 1 := mul_le_mul hμ hw (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hconv : w_S.toIdealArithmeticFunction.convolution g_S = IdealArithmeticFunction.delta := by
    ext A
    rw [IdealArithmeticFunction.convolution_apply]
    have hpull : (∑ p ∈ TauCeti.Ideal.divisorsAntidiagonal A,
        w_S.toIdealArithmeticFunction p.1 * g_S p.2) =
        w_S.1 (A : Ideal (𝓞 K)) * ∑ p ∈ TauCeti.Ideal.divisorsAntidiagonal A,
          (1 : IdealArithmeticFunction K) p.1 * IdealArithmeticFunction.moebius p.2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hmul : (p.1 : Ideal (𝓞 K)) * (p.2 : Ideal (𝓞 K)) = (A : Ideal (𝓞 K)) := by
        have h := TauCeti.Ideal.mem_divisorsAntidiagonal.mp hp
        simpa [Submonoid.coe_mul] using congrArg Subtype.val h
      dsimp only [g_S]
      rw [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
        MultiplicativeIdealWeight.toIdealArithmeticFunction_apply, ← hmul, map_mul, Pi.one_apply,
        one_mul]
      ring
    rw [hpull, ← IdealArithmeticFunction.convolution_apply,
      IdealArithmeticFunction.convolution_one_moebius]
    rcases eq_or_ne A 1 with rfl | hA
    · simp
    · rw [IdealArithmeticFunction.delta_of_ne_one hA, mul_zero]
  have hsum_w : Summable (idealTerm K w_S.toIdealArithmeticFunction z) :=
    summable_idealTerm_of_unitary_of_one_lt_re w_S hz
  have hsum_g : Summable (idealTerm K g_S z) :=
    summable_idealTerm_of_bounded_of_one_lt_re hg_bdd hz
  have hprod_one : partialHeckeL χ S s * LSeries (normCoeff K g_S) z = 1 := by
    rw [partialHeckeL_eq_LSeries χ S hs, LSeries_normCoeff K hsum_w, LSeries_normCoeff K hsum_g,
      ← tsum_idealTerm_convolution hsum_w hsum_g, hconv]
    have hdelta : (∑' I : (Ideal (𝓞 K))⁰, idealTerm K IdealArithmeticFunction.delta z I) = 1 := by
      rw [tsum_eq_single (1 : (Ideal (𝓞 K))⁰) fun I hI ↦ by
        rw [idealTerm_def, IdealArithmeticFunction.delta_of_ne_one hI, zero_div]]
      simp [idealTerm_def]
    exact hdelta
  have hne : partialHeckeL χ S s ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hprod_one; exact zero_ne_one hprod_one
  have hinv_eq : (partialHeckeL χ S s)⁻¹ = LSeries (normCoeff K g_S) z := by
    apply mul_left_cancel₀ hne
    rw [mul_inv_cancel₀ hne, hprod_one]
  have hζ_pos : 0 < (NumberField.dedekindZeta K ((s.re + χ.shift : ℝ) : ℂ)).re :=
    dedekindZeta_re_pos hs
  have hinv_le : ‖LSeries (normCoeff K g_S) z‖ ≤
      (NumberField.dedekindZeta K ((s.re + χ.shift : ℝ) : ℂ)).re := by
    rw [LSeries_normCoeff K hsum_g]
    have hsum1 : Summable (idealTerm K (1 : IdealArithmeticFunction K)
        ((s.re + χ.shift : ℝ) : ℂ)) :=
      summable_idealTerm_one_iff.mpr (by simpa using hs)
    have hsum_re : Summable fun I : (Ideal (𝓞 K))⁰ ↦
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(s.re + χ.shift)) := by
      refine hsum1.norm.congr fun I ↦ ?_
      rw [norm_idealTerm, Pi.one_apply, norm_one, one_div,
        Complex.ofReal_re, Real.rpow_neg (Nat.cast_nonneg _)]
    have hζ_re : (NumberField.dedekindZeta K ((s.re + χ.shift : ℝ) : ℂ)).re =
        ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(s.re + χ.shift)) := by
      rw [dedekindZeta_eq_LSeries_normCoeff_one, LSeries_normCoeff K hsum1]
      have hterm_eq (I : (Ideal (𝓞 K))⁰) :
          idealTerm K (1 : IdealArithmeticFunction K) ((s.re + χ.shift : ℝ) : ℂ) I =
            (((Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(s.re + χ.shift)) : ℝ) : ℂ) := by
        rw [idealTerm_def, Pi.one_apply, one_div, ← Complex.cpow_neg, ← Complex.ofReal_natCast,
          ← Complex.ofReal_neg, Complex.ofReal_cpow (Nat.cast_nonneg _)]
      rw [tsum_congr hterm_eq, ← Complex.ofReal_tsum, Complex.ofReal_re]
    rw [hζ_re]
    refine tsum_of_norm_bounded hsum_re.hasSum fun I ↦ ?_
    rw [norm_idealTerm, hz_re, div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg _)]
    calc ‖g_S I‖ * ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (s.re + χ.shift))⁻¹
        ≤ 1 * ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (s.re + χ.shift))⁻¹ :=
          mul_le_mul_of_nonneg_right (hg_bdd I) (by positivity)
      _ = ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (s.re + χ.shift))⁻¹ := one_mul _
  refine ⟨hne, hζ_pos, ?_⟩
  rw [← norm_inv, hinv_eq]
  exact hinv_le

/-! ### 5. Compatibility bridges: Dedekind zeta, ray class characters, and `ℚ` -/

/-- For the trivial Hecke character `χ = 1`, `finiteHeckeL (1 : HeckeCharacter K)` equals the
canonical continued Dedekind zeta function `dedekindZetaC K`. -/
theorem finiteHeckeL_one : finiteHeckeL (1 : HeckeCharacter K) = dedekindZetaC K := by
  ext s
  rw [finiteHeckeL_def, dedekindZetaC_def, HeckeCharacter.shift_one, Complex.ofReal_zero, add_zero]
  have hwt : unitaryHeckeWeight (1 : HeckeCharacter K).unitaryPart
      (HeckeCharacter.shift_unitaryPart (1 : HeckeCharacter K)) = 1 := by
    convert unitaryHeckeWeight_one (K := K) using 1
    exact Subtype.ext (by simp [HeckeCharacter.unitaryPart_one])
  rw [hwt]
  exact congrFun (meromorphicContinuation_congr fun z _ ↦ by
    rw [UnitaryIdealWeight.toIdealArithmeticFunction_one,
      ← dedekindZeta_eq_LSeries_normCoeff_one]) s

/-- For a primitive ray class character `ψ`, the finite Hecke L-function of the associated Hecke
character equals `heckeLFunctionC ψ.character`. -/
theorem finiteHeckeL_ofRayClassCharacter (ψ : PrimitiveRayClassCharacter K) :
    finiteHeckeL (HeckeCharacter.ofRayClassCharacter ψ.conductor ψ.character) =
      heckeLFunctionC ψ.character := by
  set χ := HeckeCharacter.ofRayClassCharacter ψ.conductor ψ.character
  have hfin : χ.IsFiniteOrder := HeckeCharacter.isFiniteOrder_ofRayClassCharacter ψ.character
  have hshift : χ.shift = 0 := HeckeCharacter.shift_ofRayClassCharacter ψ.character
  have hunit : χ.unitaryPart = χ := (HeckeCharacter.unitaryPart_eq_self_iff χ).mpr hshift
  have hcond_eq : χ.conductor hfin = ψ.conductor :=
    (HeckeCharacter.conductor_ofRayClassCharacter ψ.character hfin).trans ψ.conductor_character
  have hfin_cond : χ.finiteConductor = ψ.conductor.finitePart := by
    rw [← HeckeCharacter.finitePart_conductor hfin, hcond_eq]
  have hwt : unitaryHeckeWeight χ.unitaryPart (HeckeCharacter.shift_unitaryPart χ) =
      ψ.character.toUnitaryIdealWeight := by
    refine Subtype.ext (MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_)
    rw [val_unitaryHeckeWeight, RayClassCharacter.val_toUnitaryIdealWeight]
    have hunit_cond : χ.unitaryPart.finiteConductor = ψ.conductor.finitePart := by
      rw [hunit, hfin_cond]
    by_cases hv : v ∈ ψ.conductor.support
    · have hdvd : v.asIdeal ∣ χ.unitaryPart.finiteConductor := by
        rw [hunit_cond]; exact (Modulus.mem_support_iff _ v).mp hv
      have hnot_cop : ¬ (finiteConductorModulus χ.unitaryPart).IsCoprimeTo v.asIdeal := fun hc ↦
        (Modulus.isCoprimeTo_iff.mp hc).2 v
          ((mem_support_finiteConductorModulus_iff _ v).mpr hdvd) dvd_rfl
      have hnot_prime : ¬ Ideal.IsPrimeTo v.asIdeal ψ.conductor.support := fun hp ↦
        (Ideal.isPrimeTo_asIdeal_iff.mp hp) (Finset.mem_coe.mpr hv)
      rw [heckeMultiplicativeWeight_apply_of_not_isCoprimeTo _ hnot_cop,
        RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo _ hnot_prime]
    · have hndvd : ¬ v.asIdeal ∣ χ.unitaryPart.finiteConductor := by
        rw [hunit_cond]; exact fun hdvd ↦ hv ((Modulus.mem_support_iff _ v).mpr hdvd)
      obtain ⟨u, hu⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
      have hu' := v.isUniformizer_iff_valued_eq_exp_neg_one.mp hu
      have hprime : Ideal.IsPrimeTo v.asIdeal ψ.conductor.support :=
        Ideal.isPrimeTo_asIdeal_iff.mpr (by simpa using hv)
      rw [heckeMultiplicativeWeight_apply_prime _ hndvd u hu',
        RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _ hprime, hunit]
      exact congrArg Units.val
        (HeckeCharacter.finiteComponent_ofRayClassCharacter_of_isUniformizer ψ.character hv hu)
  ext s
  rw [finiteHeckeL_def, heckeLFunctionC_def, hshift, Complex.ofReal_zero, add_zero, hwt]

/-- When a ray class character `η` of modulus `𝔪` is ramified at every finite place in `𝔪.support`,
the finite Hecke L-function of `HeckeCharacter.ofRayClassCharacter 𝔪 η` agrees with
`TauCeti.LFunctions.heckeLFunctionC η` on `{s : ℂ | 0 < s.re}` (away from `s = 1` if `η = 1`). -/
theorem finiteHeckeL_ofRayClassCharacter_eq_heckeLFunctionC {𝔪 : Modulus K}
    (η : RayClassCharacter 𝔪)
    (hη : ∀ v ∈ 𝔪.support, (HeckeCharacter.ofRayClassCharacter 𝔪 η).conductorExponent v ≠ 0)
    {s : ℂ} (hs : 0 < s.re) (_hpole : η ≠ 1 ∨ s ≠ 1) :
    finiteHeckeL (HeckeCharacter.ofRayClassCharacter 𝔪 η) s =
      heckeLFunctionC η s := by
  set χ := HeckeCharacter.ofRayClassCharacter 𝔪 η
  have hχ : χ.shift = 0 := HeckeCharacter.shift_ofRayClassCharacter η
  have hweight : unitaryHeckeWeight χ hχ = η.toUnitaryIdealWeight := by
    refine Subtype.ext (TauCeti.MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_)
    rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_prime_eq_primeIdealHeckeCharVal,
      RayClassCharacter.val_toUnitaryIdealWeight]
    by_cases hv : v ∈ 𝔪.support
    · have hdvd : v.asIdeal ∣ χ.finiteConductor :=
        (χ.dvd_finiteConductor_iff v).mpr (hη v hv)
      have hnot : ¬ Ideal.IsPrimeTo v.asIdeal 𝔪.support :=
        fun h ↦ (Ideal.isPrimeTo_asIdeal_iff.mp h) hv
      rw [primeIdealHeckeCharVal_of_dvd hdvd,
        RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo η hnot]
    · have hndvd : ¬ v.asIdeal ∣ χ.finiteConductor := by
        intro hdvd
        have hne : χ.conductorExponent v ≠ 0 := (χ.dvd_finiteConductor_iff v).mp hdvd
        have hle : χ.conductorExponent v ≤ 𝔪.exponent v :=
          HeckeCharacter.conductorExponent_le_exponent_of_mem_range ⟨η, rfl⟩ v
        have h0 : 𝔪.exponent v = 0 := by
          by_contra hpos
          exact hv ((Modulus.mem_support_iff_exponent_ne_zero 𝔪 v).mpr hpos)
        omega
      obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
      have hgood : Ideal.IsPrimeTo v.asIdeal 𝔪.support := Ideal.isPrimeTo_asIdeal_iff.mpr hv
      rw [primeIdealHeckeCharVal_eq_of_isUniformizer hndvd hπ,
        HeckeCharacter.finiteComponent_ofRayClassCharacter_of_isUniformizer η hv hπ,
        RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo η hgood]
  by_cases h1 : η = 1
  · subst h1
    have hχ1 : χ = 1 := map_one _
    have hcorr : (1 : RayClassCharacter 𝔪).toUnitaryIdealWeight = 1 := by
      rw [← hweight]
      have h1_eq : unitaryHeckeWeight χ hχ =
          unitaryHeckeWeight (1 : HeckeCharacter K) HeckeCharacter.shift_one := by
        congr 1
      rw [h1_eq, unitaryHeckeWeight_one]
    have hhecke_eq : heckeLFunctionC (1 : RayClassCharacter 𝔪) = dedekindZetaC K := by
      rw [heckeLFunctionC_def, dedekindZetaC_def, hcorr,
        UnitaryIdealWeight.toIdealArithmeticFunction_one]
      congr 1
      funext z
      exact (TauCeti.dedekindZeta_eq_LSeries_normCoeff_one K z).symm
    have hL_eq : finiteHeckeL χ s = dedekindZetaC K s := by
      rw [hχ1, finiteHeckeL_one]
    rw [hL_eq, hhecke_eq]
  · have hgt1 : ∀ z : ℂ, 1 < z.re → finiteHeckeL χ z = heckeLFunctionC η z := by
      intro z hz
      rw [finiteHeckeL_eq_LSeries_of_shift_eq_zero χ hχ hz, heckeLFunctionC_eq_LSeries η hz,
        hweight]
    have hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * t) := by
      intro t ht
      have hfin : (HeckeCharacter.normPow K (Complex.I * t)).IsFiniteOrder :=
        ht ▸ HeckeCharacter.isFiniteOrder_ofRayClassCharacter η
      have hIt0 : Complex.I * (t : ℂ) = 0 :=
        HeckeCharacter.isFiniteOrder_normPow_iff.mp hfin
      rw [hIt0, HeckeCharacter.normPow_zero] at ht
      exact h1 (HeckeCharacter.ofRayClassCharacter_eq_one_iff.mp ht)
    have hL_an : AnalyticOnNhd ℂ (finiteHeckeL χ) {z : ℂ | 0 < z.re} :=
      analyticOnNhd_finiteHeckeL_of_ne_normPow hχ hnt
    have hR_an : AnalyticOnNhd ℂ (heckeLFunctionC η) {z : ℂ | 0 < z.re} :=
      fun z _ ↦ (differentiable_heckeLFunctionC h1).analyticAt z
    have h2 : (2 : ℂ) ∈ {z : ℂ | 0 < z.re} := by norm_num
    have hev : finiteHeckeL χ =ᶠ[𝓝 (2 : ℂ)] heckeLFunctionC η :=
      Filter.eventually_of_mem
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : 1 < (2 : ℂ).re))
        hgt1
    exact hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an isPreconnected_re_pos h2 hev hs

/-- Over `ℚ`, `finiteHeckeL (1 : HeckeCharacter ℚ)` agrees with `riemannZeta` on
`{s | 1 < s.re}`. -/
theorem finiteHeckeL_one_rat_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    finiteHeckeL (1 : HeckeCharacter ℚ) s = riemannZeta s := by
  rw [finiteHeckeL_eq_LSeries (1 : HeckeCharacter ℚ) (by simpa using hs),
    HeckeCharacter.shift_one, Complex.ofReal_zero, add_zero]
  have hwt : unitaryHeckeWeight (1 : HeckeCharacter ℚ).unitaryPart
      (HeckeCharacter.shift_unitaryPart (1 : HeckeCharacter ℚ)) = 1 := by
    convert unitaryHeckeWeight_one (K := ℚ) using 1
    exact Subtype.ext (by simp [HeckeCharacter.unitaryPart_one])
  rw [hwt, UnitaryIdealWeight.toIdealArithmeticFunction_one,
    ← dedekindZeta_eq_LSeries_normCoeff_one, dedekindZeta_eq_LSeries_dedekindZetaCoeff]
  have hcongr : LSeries (fun n ↦ (dedekindZetaCoeff ℚ n : ℂ)) s = LSeries 1 s := by
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [LSeries.term_of_ne_zero hn, dedekindZetaCoeff_rat]
  rw [hcongr, LSeries_one_eq_riemannZeta hs]

end PaperLib.LFunctions
