/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_2_1.HeckeTheta
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeCharacterL
import PaperLib.NumberTheory.IdelicZeta.Sec3_2_1.StirlingBounds
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.NumberTheory.LSeries.AbstractFuncEq
import TauCeti.NumberTheory.LSeries.CompletedRiemannZeta
import TauCeti.NumberTheory.NumberField.DedekindZeta
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Dirichlet
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic

/-!
# Global Hecke L-Functions, Functional Equations, and Stirling Bounds

This module assembles the global analytic theory of Hecke `L`-functions for an arbitrary number
field `F` and an arbitrary Hecke character `χ : HeckeCharacter F`:

1. **Normalized unitary part and completed `L`-function** (`normalizedUnitaryPart`,
   `heckeAnalyticConductorNorm`, `completedHeckeL`): canonical projection to unitary characters
   with vanishing average imaginary shift, global analytic conductor `|d_F| · N(𝔣_{χ₀})`, global
   meromorphic completion `Λ(s, χ)` agreeing with `Γ_F(s, χ) L(s, χ)` on `Re s > 1 - χ.shift`,
   satisfying `Λ(s, χ · ‖·‖^w) = Λ(s + w, χ)` for all `w : ℂ`, and local uniform convergence of
   the completed Euler product on compact subsets of `Re s > 1 - χ.shift`.
2. **Global epsilon factor** (`heckeEpsilonFactor`): entire, nowhere vanishing exponential-root
   factor `W(χ₀⁻¹) (|d_F| N(𝔣_{χ₀})) ^ (s + χ.shift + i t₀ - 1 / 2)` of explicit modulus
   `(|d_F| N(𝔣_{χ₀})) ^ (Re s + χ.shift - 1 / 2)`.
3. **Analytic properties of `completedHeckeL`**: entireness when `χ` is nontrivial on `C_F¹`,
   exact simple poles and residues at `-z₀` and `1 - z₀` when `χ = ‖·‖ ^ z₀` is trivial on `C_F¹`,
   the global functional equation `Λ(1 - s, χ⁻¹) = ε(s, χ) Λ(s, χ)`, nonvanishing on
   `Re s ≥ 1 - χ.shift` away from a pole, and restriction of zeros in `Re s > -χ.shift` to the
   shifted critical strip `-χ.shift < Re s < 1 - χ.shift`.
4. **Finite Hecke `L`-function and Stirling vertical-strip estimate** (`finiteHeckeL`,
   `heckeFuncEqFactor`): Euler product, functional equation `L(s, χ) = W(s, χ) L(1 - s, χ⁻¹)`, and
   uniform vertical-strip bound `‖W(s, χ)‖ ≤ C |Im s| ^ ([F : ℚ] (1 / 2 - (Re s + χ.shift)))`.
5. **Concrete specializations over `ℚ`**: evaluation `ideleClassNormOneVol ℚ = 1`, comparison of
   the trivial character's `L`-functions with `riemannZeta` and `completedRiemannZeta`, an
   explicit nontrivial entire witness from the primitive odd quadratic character modulo `4`, and
   non-unitary complex twist checks.

## Main declarations

* `PaperLib.IdelicZeta.normalizedUnitaryPart`, `PaperLib.IdelicZeta.heckeAnalyticConductorNorm`
* `PaperLib.IdelicZeta.completedHeckeL`, `PaperLib.IdelicZeta.completedHeckeL_eq_on_re_gt_one`,
  `PaperLib.IdelicZeta.meromorphic_completedHeckeL`,
  `PaperLib.IdelicZeta.tendstoUniformlyOn_completedHeckeL_eulerProduct`
* `PaperLib.IdelicZeta.heckeEpsilonFactor`, `PaperLib.IdelicZeta.norm_heckeEpsilonFactor`
* `PaperLib.IdelicZeta.differentiable_completedHeckeL_of_not_trivialOn_normOne`,
  `PaperLib.IdelicZeta.completedHeckeL_poles_and_residues_of_trivialOn_normOne`,
  `PaperLib.IdelicZeta.completedHeckeL_functional_equation`,
  `PaperLib.IdelicZeta.completedHeckeL_ne_zero_of_one_le_re`,
  `PaperLib.IdelicZeta.completedHeckeL_zero_in_critical_strip`,
  `PaperLib.IdelicZeta.meromorphicOrderAt_completedHeckeL_pos_in_critical_strip`
* `PaperLib.IdelicZeta.finiteHeckeL`, `PaperLib.IdelicZeta.hasProd_finiteHeckeL`,
  `PaperLib.IdelicZeta.tendstoUniformlyOn_finiteHeckeL_eulerProduct`,
  `PaperLib.IdelicZeta.heckeFuncEqFactor`, `PaperLib.IdelicZeta.finiteHeckeL_functional_equation`,
  `PaperLib.IdelicZeta.norm_heckeFuncEqFactor_vertical_le`
* `PaperLib.IdelicZeta.ideleClassNormOneVol_rat`,
  `PaperLib.IdelicZeta.completedHeckeL_rat_one_eq_completedRiemannZeta`,
  `PaperLib.IdelicZeta.exists_nontrivialOn_normOne_entire_completedHeckeL`
-/

public noncomputable section

open Complex Filter IsDedekindDomain NumberField NumberField.InfinitePlace
  TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions IdelicZeta
open scoped BigOperators NumberField Topology

namespace PaperLib.IdelicZeta

attribute [local instance] Classical.propDecidable

variable {F : Type*} [Field F] [NumberField F]

/-! ### Private compatibility bridges -/

private theorem heckeFEPair_Λ_eq_of_eq {χ₁ χ₂ : HeckeCharacter F} (heq : χ₁ = χ₂)
    (h₁ : χ₁.shift = 0) (ha₁ : heckeAvgImShift χ₁ = 0)
    (h₂ : χ₂.shift = 0) (ha₂ : heckeAvgImShift χ₂ = 0) (z : ℂ) :
    (heckeFEPair χ₁ h₁ ha₁).Λ z = (heckeFEPair χ₂ h₂ ha₂).Λ z := by
  subst heq
  rfl

private theorem heckeAvgImShift_mul_normPow_I_mul (ψ : HeckeCharacter F) (t : ℝ) :
    heckeAvgImShift (ψ * HeckeCharacter.normPow F (Complex.I * t)) = heckeAvgImShift ψ + t := by
  rw [heckeAvgImShift_def, heckeAvgImShift_def]
  simp_rw [heckeRawIm_mul_normPow_I_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_mult_eq_finrank]
  have hdeg : (Module.finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  field_simp [hdeg]

private theorem unitaryPart_mul_normPow (χ : HeckeCharacter F) (w : ℂ) :
    (χ * HeckeCharacter.normPow F w).unitaryPart =
      χ.unitaryPart * HeckeCharacter.normPow F (Complex.I * w.im) := by
  have hnp : (HeckeCharacter.normPow F w).unitaryPart =
      HeckeCharacter.normPow F (Complex.I * w.im) := by
    rw [HeckeCharacter.unitaryPart_def, HeckeCharacter.shift_normPow,
      ← HeckeCharacter.normPow_add]
    congr 1
    apply Complex.ext <;> simp
  rw [HeckeCharacter.unitaryPart_mul, hnp]

private theorem gammaFactorF_mul_normPow (χ : HeckeCharacter F) (w s : ℂ) :
    gammaFactorF (χ * HeckeCharacter.normPow F w) s =
      gammaFactorF χ (s + Complex.I * w.im) := by
  have himR (v : {v : InfinitePlace F // v.IsReal}) :
      ((χ * HeckeCharacter.normPow F w).infinityType.realExponent v).im =
        (χ.infinityType.realExponent v).im + w.im := by
    rw [HeckeCharacter.infinityType_mul, HeckeCharacter.infinityType_normPow]
    simp
  have hparR (v : {v : InfinitePlace F // v.IsReal}) :
      (χ * HeckeCharacter.normPow F w).infinityType.realParity v =
        χ.infinityType.realParity v := by
    rw [HeckeCharacter.infinityType_mul, HeckeCharacter.infinityType_normPow]
    simp
  have himC (v : {v : InfinitePlace F // v.IsComplex}) :
      ((χ * HeckeCharacter.normPow F w).infinityType.complexExponent v).im =
        (χ.infinityType.complexExponent v).im + 2 * w.im := by
    rw [HeckeCharacter.infinityType_mul, HeckeCharacter.infinityType_normPow]
    simp
  have hfreqC (v : {v : InfinitePlace F // v.IsComplex}) :
      (χ * HeckeCharacter.normPow F w).infinityType.complexAngularFrequency v =
        χ.infinityType.complexAngularFrequency v := by
    rw [HeckeCharacter.infinityType_mul, HeckeCharacter.infinityType_normPow]
    simp
  rw [gammaFactorF_def, gammaFactorF_def]
  congr 1
  · refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [localArchLFactorReal_def, localArchLFactorReal_def, himR, hparR]
    congr 1
    push_cast
    ring
  · refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [localArchLFactorComplex_def, localArchLFactorComplex_def, himC, hfreqC]
    congr 2 <;>
      (simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring)

private theorem gammaFactorF_unitaryPart (χ : HeckeCharacter F) (s : ℂ) :
    gammaFactorF χ.unitaryPart s = gammaFactorF χ s := by
  rw [HeckeCharacter.unitaryPart_def, gammaFactorF_mul_normPow]
  simp

private theorem ramifiedFinitePlaces_unitaryPart (χ : HeckeCharacter F) :
    ramifiedFinitePlaces χ.unitaryPart = ramifiedFinitePlaces χ := by
  have hfc := finiteConductor_mul_normPow χ (-(χ.shift : ℂ))
  rw [← HeckeCharacter.unitaryPart_def] at hfc
  ext v
  simp only [ramifiedFinitePlaces_def, mem_support_finiteConductorModulus_iff, hfc]

private theorem unramifiedPrimeVal_eq_unitaryPart (χ : HeckeCharacter F)
    (v : HeightOneSpectrum (𝓞 F)) :
    unramifiedPrimeVal χ v =
      unramifiedPrimeVal χ.unitaryPart v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(χ.shift : ℂ)) := by
  by_cases hv : v ∈ ramifiedFinitePlaces χ
  · have hvu : v ∈ ramifiedFinitePlaces χ.unitaryPart := by rwa [ramifiedFinitePlaces_unitaryPart]
    simp [unramifiedPrimeVal_of_mem hv, unramifiedPrimeVal_of_mem hvu]
  · have hvu : v ∉ ramifiedFinitePlaces χ.unitaryPart := by rwa [ramifiedFinitePlaces_unitaryPart]
    obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion F)
    have hmul := one_sub_unramifiedPrimeVal_mul_norm_cpow_neg hvu hπ (χ.shift : ℂ)
    have hχ : χ.unitaryPart * HeckeCharacter.normPow F (χ.shift : ℂ) = χ := by
      rw [HeckeCharacter.unitaryPart_def, mul_assoc, ← HeckeCharacter.normPow_add,
        neg_add_cancel, HeckeCharacter.normPow_zero, mul_one]
    rw [hχ, ← unramifiedPrimeVal_eq_finiteComponent hv hπ] at hmul
    simpa [sub_sub_cancel] using (congrArg (fun z : ℂ ↦ 1 - z) hmul).symm

private theorem tendstoUniformlyOn_shifted_eulerProduct (χ : HeckeCharacter F)
    (g : ℂ → ℂ) (f : ℂ → ℂ) {K : Set ℂ}
    (hbase : TendstoUniformlyOn
      (fun (S : Finset {v : HeightOneSpectrum (𝓞 F) // v ∉ ramifiedFinitePlaces χ.unitaryPart})
          (z : ℂ) ↦
        g z * ∏ v ∈ S,
          (1 - unramifiedPrimeVal χ.unitaryPart v.1 *
            (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-z))⁻¹)
      f Filter.atTop ((fun s : ℂ ↦ s + (χ.shift : ℂ)) '' K)) :
    TendstoUniformlyOn
      (fun (S : Finset {v : HeightOneSpectrum (𝓞 F) // v ∉ ramifiedFinitePlaces χ}) (s : ℂ) ↦
        g (s + (χ.shift : ℂ)) *
          ∏ v ∈ S, (1 - unramifiedPrimeVal χ v.1 * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-s))⁻¹)
      (fun s ↦ f (s + (χ.shift : ℂ))) Filter.atTop K := by
  let e : {v : HeightOneSpectrum (𝓞 F) // v ∉ ramifiedFinitePlaces χ} ≃
      {v : HeightOneSpectrum (𝓞 F) // v ∉ ramifiedFinitePlaces χ.unitaryPart} :=
    Equiv.subtypeEquivRight fun v ↦ by rw [ramifiedFinitePlaces_unitaryPart]
  have he_coe (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ ramifiedFinitePlaces χ}) :
      (e v : HeightOneSpectrum (𝓞 F)) = v.1 := rfl
  have hcomp := hbase.comp (fun s : ℂ ↦ s + (χ.shift : ℂ))
  have hbase' : TendstoUniformlyOn
      (fun (S : Finset {v : HeightOneSpectrum (𝓞 F) // v ∉ ramifiedFinitePlaces χ}) (s : ℂ) ↦
        g (s + (χ.shift : ℂ)) *
          ∏ v ∈ S,
            (1 - unramifiedPrimeVal χ.unitaryPart v.1 *
              (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-(s + (χ.shift : ℂ))))⁻¹)
      (fun s ↦ f (s + (χ.shift : ℂ))) Filter.atTop K := by
    rw [Metric.tendstoUniformlyOn_iff] at hcomp ⊢
    intro ε hε
    obtain ⟨S₀, hS₀⟩ := Filter.eventually_atTop.mp (hcomp ε hε)
    refine Filter.eventually_atTop.mpr ⟨S₀.map e.symm.toEmbedding, fun S hS s hs ↦ ?_⟩
    have hmap : S₀ ⊆ S.map e.toEmbedding := fun x hx ↦
      Finset.mem_map.mpr ⟨e.symm x, hS (Finset.mem_map.mpr ⟨x, hx, rfl⟩), e.apply_symm_apply x⟩
    have hpt := hS₀ (S.map e.toEmbedding) hmap s (Set.mem_image_of_mem _ hs)
    simpa only [Finset.prod_map, Function.comp_def, Equiv.coe_toEmbedding, he_coe] using hpt
  refine hbase'.congr (Filter.Eventually.of_forall fun S s _ ↦ ?_)
  dsimp only
  congr 1
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [unramifiedPrimeVal_eq_unitaryPart χ v.1, mul_assoc,
    ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr
      (Ideal.absNorm_eq_zero_iff.not.mpr v.1.ne_bot)),
    show -(χ.shift : ℂ) + -s = -(s + (χ.shift : ℂ)) by ring]

/-! ### 1. Normalized unitary part and completed Hecke L-function -/

/-- The canonical normalized unitary character `χ₀ = χ.unitaryPart * ‖·‖ ^ (-i t₀)` attached to
a Hecke character `χ`, having shift `0` and vanishing average imaginary shift. -/
def normalizedUnitaryPart (χ : HeckeCharacter F) : HeckeCharacter F :=
  χ.unitaryPart *
    HeckeCharacter.normPow F (-(Complex.I * heckeAvgImShift χ.unitaryPart))

/-- Definitional expansion of `normalizedUnitaryPart`. -/
theorem normalizedUnitaryPart_def (χ : HeckeCharacter F) :
    normalizedUnitaryPart χ =
      χ.unitaryPart *
        HeckeCharacter.normPow F (-(Complex.I * heckeAvgImShift χ.unitaryPart)) := by
  rfl

/-- The normalized unitary part of any Hecke character has shift `0`. -/
@[simp]
theorem shift_normalizedUnitaryPart (χ : HeckeCharacter F) :
    (normalizedUnitaryPart χ).shift = 0 := by
  rw [normalizedUnitaryPart, HeckeCharacter.shift_mul, HeckeCharacter.shift_unitaryPart,
    zero_add, HeckeCharacter.shift_normPow]
  simp

/-- The normalized unitary part of any Hecke character has zero average imaginary shift. -/
@[simp]
theorem heckeAvgImShift_normalizedUnitaryPart (χ : HeckeCharacter F) :
    heckeAvgImShift (normalizedUnitaryPart χ) = 0 :=
  heckeAvgImShift_mul_normPow_neg χ.unitaryPart

/-- Taking the normalized unitary part commutes with character inversion. -/
@[simp]
theorem normalizedUnitaryPart_inv (χ : HeckeCharacter F) :
    normalizedUnitaryPart χ⁻¹ = (normalizedUnitaryPart χ)⁻¹ := by
  rw [normalizedUnitaryPart, normalizedUnitaryPart, HeckeCharacter.unitaryPart_inv,
    heckeAvgImShift_inv, mul_inv, ← HeckeCharacter.normPow_neg]
  congr 2
  push_cast
  ring

/-- The normalized unitary part of the trivial Hecke character is the trivial character. -/
@[simp]
theorem normalizedUnitaryPart_one :
    normalizedUnitaryPart (1 : HeckeCharacter F) = 1 := by
  simp [normalizedUnitaryPart]

/-- Twisting a Hecke character by any complex norm power `‖·‖ ^ w` preserves its
normalized unitary part. -/
@[simp]
theorem normalizedUnitaryPart_mul_normPow (χ : HeckeCharacter F) (w : ℂ) :
    normalizedUnitaryPart (χ * HeckeCharacter.normPow F w) =
      normalizedUnitaryPart χ := by
  rw [normalizedUnitaryPart, normalizedUnitaryPart, unitaryPart_mul_normPow,
    heckeAvgImShift_mul_normPow_I_mul, mul_assoc, ← HeckeCharacter.normPow_add]
  congr 2
  push_cast
  ring

/-- A Hecke character has trivial normalized unitary part if and only if it is trivial on
the norm-one idele class group `C_F¹`. -/
theorem normalizedUnitaryPart_eq_one_iff (χ : HeckeCharacter F) :
    normalizedUnitaryPart χ = 1 ↔ ∀ c ∈ IdeleClassGroup.normOne F, χ c = 1 := by
  have heq_on : (∀ c ∈ IdeleClassGroup.normOne F, χ c = 1) ↔
      ∀ c ∈ IdeleClassGroup.normOne F, χ.unitaryPart c = 1 := by
    refine forall₂_congr fun c hc ↦ ?_
    rw [unitaryPart_eqOn_normOne χ c hc]
  rw [heq_on, trivialOn_normOne_iff_exists_real (HeckeCharacter.shift_unitaryPart χ)]
  constructor
  · intro h1
    refine ⟨-heckeAvgImShift χ.unitaryPart, ?_⟩
    have hmul := congrArg (· * HeckeCharacter.normPow F (Complex.I * heckeAvgImShift χ.unitaryPart))
      h1
    rw [normalizedUnitaryPart, mul_assoc, ← HeckeCharacter.normPow_add, neg_add_cancel,
      HeckeCharacter.normPow_zero, mul_one, one_mul] at hmul
    conv_lhs => rw [hmul]
    congr 1
    push_cast
    ring
  · rintro ⟨t₀, ht₀⟩
    have heq : χ.unitaryPart =
        (1 : HeckeCharacter F) * HeckeCharacter.normPow F (Complex.I * (-t₀ : ℝ)) := by
      rw [ht₀, one_mul]
      congr 1
      push_cast
      ring
    calc normalizedUnitaryPart χ
        = normalizedUnitaryPart χ.unitaryPart := by simp [normalizedUnitaryPart]
      _ = normalizedUnitaryPart
            ((1 : HeckeCharacter F) * HeckeCharacter.normPow F (Complex.I * (-t₀ : ℝ))) := by
          rw [heq]
      _ = 1 := by rw [normalizedUnitaryPart_mul_normPow, normalizedUnitaryPart_one]

/-- The global analytic conductor norm `|d_F| · N(𝔣_{χ.unitaryPart})` of a Hecke character `χ`. -/
def heckeAnalyticConductorNorm (χ : HeckeCharacter F) : ℕ :=
  (NumberField.discr F).natAbs * Ideal.absNorm χ.unitaryPart.finiteConductor

/-- Definitional expansion of `heckeAnalyticConductorNorm`. -/
theorem heckeAnalyticConductorNorm_def (χ : HeckeCharacter F) :
    heckeAnalyticConductorNorm χ =
      (NumberField.discr F).natAbs * Ideal.absNorm χ.unitaryPart.finiteConductor := by
  rfl

/-- The global analytic conductor norm is strictly positive. -/
theorem heckeAnalyticConductorNorm_pos (χ : HeckeCharacter F) :
    0 < heckeAnalyticConductorNorm χ :=
  mul_pos (Int.natAbs_pos.mpr (NumberField.discr_ne_zero F))
    (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr χ.unitaryPart.finiteConductor_ne_bot))

/-- Character inversion preserves the global analytic conductor norm. -/
@[simp]
theorem heckeAnalyticConductorNorm_inv (χ : HeckeCharacter F) :
    heckeAnalyticConductorNorm χ⁻¹ = heckeAnalyticConductorNorm χ := by
  simp [heckeAnalyticConductorNorm, HeckeCharacter.unitaryPart_inv,
    HeckeCharacter.finiteConductor_inv]

/-- Twisting by any complex norm power preserves the global analytic conductor norm. -/
@[simp]
theorem heckeAnalyticConductorNorm_mul_normPow (χ : HeckeCharacter F) (w : ℂ) :
    heckeAnalyticConductorNorm (χ * HeckeCharacter.normPow F w) =
      heckeAnalyticConductorNorm χ := by
  rw [heckeAnalyticConductorNorm, heckeAnalyticConductorNorm, unitaryPart_mul_normPow,
    finiteConductor_mul_normPow]

/-- The global analytic conductor norm of the trivial character is `|d_F|`. -/
@[simp]
theorem heckeAnalyticConductorNorm_one :
    heckeAnalyticConductorNorm (1 : HeckeCharacter F) = (NumberField.discr F).natAbs := by
  simp [heckeAnalyticConductorNorm, HeckeCharacter.finiteConductor_one]

private theorem heckeAnalyticConductorNorm_normalizedUnitaryPart (χ : HeckeCharacter F) :
    (NumberField.discr F).natAbs * Ideal.absNorm (normalizedUnitaryPart χ).finiteConductor =
      heckeAnalyticConductorNorm χ := by
  rw [normalizedUnitaryPart, finiteConductor_mul_normPow, heckeAnalyticConductorNorm]

/-- The global completed Hecke `L`-function `Λ(s, χ)` of a Hecke character `χ`, defined via the
shifted variable `z = s + χ.shift + i * heckeAvgImShift χ.unitaryPart` and the normalized unitary
part `normalizedUnitaryPart χ` so that `Λ(s, χ · ‖·‖^w) = Λ(s + w, χ)` for all `w : ℂ` and
`Λ(s, χ) = Γ_F(s, χ) L(s, χ)` on `Re s > 1 - χ.shift`. -/
def completedHeckeL (χ : HeckeCharacter F) (s : ℂ) : ℂ :=
  let χ₀ := normalizedUnitaryPart χ
  let z : ℂ := s + (χ.shift : ℂ) + Complex.I * heckeAvgImShift χ.unitaryPart
  (heckeAnalyticConductorNorm χ : ℂ) ^ (-(z / 2)) * heckeTwoShiftFactor χ₀ *
    (heckeFEPair χ₀ (shift_normalizedUnitaryPart χ)
      (heckeAvgImShift_normalizedUnitaryPart χ)).Λ (z / 2)

/-- Definitional expansion of `completedHeckeL`. -/
theorem completedHeckeL_def (χ : HeckeCharacter F) (s : ℂ) :
    completedHeckeL χ s =
      (heckeAnalyticConductorNorm χ : ℂ) ^
          (-((s + (χ.shift : ℂ) + Complex.I * heckeAvgImShift χ.unitaryPart) / 2)) *
        heckeTwoShiftFactor (normalizedUnitaryPart χ) *
        (heckeFEPair (normalizedUnitaryPart χ) (shift_normalizedUnitaryPart χ)
          (heckeAvgImShift_normalizedUnitaryPart χ)).Λ
            ((s + (χ.shift : ℂ) + Complex.I * heckeAvgImShift χ.unitaryPart) / 2) := by
  rfl

/-- Reduction of `completedHeckeL χ s` to the unitary part `χ.unitaryPart` evaluated at
`s + χ.shift`. -/
theorem completedHeckeL_unitaryPart (χ : HeckeCharacter F) (s : ℂ) :
    completedHeckeL χ s = completedHeckeL χ.unitaryPart (s + (χ.shift : ℂ)) := by
  rw [completedHeckeL, completedHeckeL]
  have hnorm : heckeAnalyticConductorNorm χ.unitaryPart = heckeAnalyticConductorNorm χ := by
    simp [heckeAnalyticConductorNorm]
  have hnu : normalizedUnitaryPart χ.unitaryPart = normalizedUnitaryPart χ := by
    simp [normalizedUnitaryPart]
  rw [hnorm, HeckeCharacter.shift_unitaryPart, Complex.ofReal_zero, add_zero,
    HeckeCharacter.unitaryPart_unitaryPart]
  rw [heckeFEPair_Λ_eq_of_eq hnu (shift_normalizedUnitaryPart χ.unitaryPart)
    (heckeAvgImShift_normalizedUnitaryPart χ.unitaryPart) (shift_normalizedUnitaryPart χ)
    (heckeAvgImShift_normalizedUnitaryPart χ), hnu]

/-- On the half-plane `Re s > 1`, `completedHeckeL χ s` agrees with `Γ_F(s, χ) L(s, χ)` for any
unitary Hecke character `χ`. -/
theorem completedHeckeL_eq_on_re_gt_one {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    {s : ℂ} (hs : 1 < s.re) :
    completedHeckeL χ s = gammaFactorF χ s * finiteHeckeLSeries χ hχ s := by
  set t₀ : ℝ := heckeAvgImShift χ
  have hunit : χ.unitaryPart = χ := (HeckeCharacter.unitaryPart_eq_self_iff χ).mpr hχ
  set χ₀ : HeckeCharacter F := normalizedUnitaryPart χ
  set z : ℂ := s + Complex.I * t₀
  have hz_re : 1 < z.re := by simpa [z] using hs
  have hχ_eq : χ = χ₀ * HeckeCharacter.normPow F (Complex.I * t₀) := by
    rw [show χ₀ = χ * HeckeCharacter.normPow F (-(Complex.I * (t₀ : ℂ))) by
        simp [χ₀, normalizedUnitaryPart, hunit, t₀],
      mul_assoc, ← HeckeCharacter.normPow_add, neg_add_cancel, HeckeCharacter.normPow_zero,
      mul_one]
  have hΛ := heckeFEPair_Λ_eq_on_re_gt_one (shift_normalizedUnitaryPart χ)
    (heckeAvgImShift_normalizedUnitaryPart χ) hz_re
  have hN_ne : (heckeAnalyticConductorNorm χ : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (heckeAnalyticConductorNorm_pos χ).ne'
  have hN_pow :
      (heckeAnalyticConductorNorm χ : ℂ) ^ (-(z / 2)) *
        (heckeAnalyticConductorNorm χ : ℂ) ^ (z / 2) = 1 := by
    rw [← Complex.cpow_add _ _ hN_ne, neg_add_cancel, Complex.cpow_zero]
  have hgam : gammaFactorF χ₀ z = gammaFactorF χ s := by
    conv_rhs => rw [hχ_eq, gammaFactorF_mul_normPow_I_mul]
  have hL :
      finiteHeckeLSeries χ₀ (shift_normalizedUnitaryPart χ) z = finiteHeckeLSeries χ hχ s := by
    have hL' := finiteHeckeLSeries_mul_normPow_I_mul χ₀ (shift_normalizedUnitaryPart χ) t₀ s
    have hcongr :
        finiteHeckeLSeries (χ₀ * HeckeCharacter.normPow F (Complex.I * t₀))
            (shift_mul_normPow_I_mul (shift_normalizedUnitaryPart χ) t₀) s =
          finiteHeckeLSeries χ hχ s := by
      congr 1
      exact hχ_eq.symm
    exact hL'.symm.trans hcongr
  rw [completedHeckeL, hχ, Complex.ofReal_zero, add_zero, hunit]
  change (heckeAnalyticConductorNorm χ : ℂ) ^ (-(z / 2)) * heckeTwoShiftFactor χ₀ *
      (heckeFEPair χ₀ (shift_normalizedUnitaryPart χ)
        (heckeAvgImShift_normalizedUnitaryPart χ)).Λ (z / 2) = _
  rw [hΛ, heckeAnalyticConductorNorm_normalizedUnitaryPart, hgam, hL]
  calc (heckeAnalyticConductorNorm χ : ℂ) ^ (-(z / 2)) * heckeTwoShiftFactor χ₀ *
        ((heckeAnalyticConductorNorm χ : ℂ) ^ (z / 2) * (heckeTwoShiftFactor χ₀)⁻¹ *
          gammaFactorF χ s * finiteHeckeLSeries χ hχ s)
      = ((heckeAnalyticConductorNorm χ : ℂ) ^ (-(z / 2)) *
            (heckeAnalyticConductorNorm χ : ℂ) ^ (z / 2)) *
          (heckeTwoShiftFactor χ₀ * (heckeTwoShiftFactor χ₀)⁻¹) *
          (gammaFactorF χ s * finiteHeckeLSeries χ hχ s) := by ring
    _ = gammaFactorF χ s * finiteHeckeLSeries χ hχ s := by
        rw [hN_pow, mul_inv_cancel₀ (heckeTwoShiftFactor_ne_zero χ₀), one_mul, one_mul]

/-- Twisting any Hecke character `χ` by an arbitrary complex norm power `‖·‖ ^ w` shifts the
argument of `completedHeckeL` by `w`. -/
theorem completedHeckeL_mul_normPow (χ : HeckeCharacter F) (w s : ℂ) :
    completedHeckeL (χ * HeckeCharacter.normPow F w) s = completedHeckeL χ (s + w) := by
  rw [completedHeckeL, completedHeckeL, heckeAnalyticConductorNorm_mul_normPow,
    HeckeCharacter.shift_mul, HeckeCharacter.shift_normPow, unitaryPart_mul_normPow,
    heckeAvgImShift_mul_normPow_I_mul]
  have hz : s + ((χ.shift + w.re : ℝ) : ℂ) +
        Complex.I * ((heckeAvgImShift χ.unitaryPart + w.im : ℝ) : ℂ) =
      s + w + (χ.shift : ℂ) + Complex.I * (heckeAvgImShift χ.unitaryPart : ℂ) := by
    apply Complex.ext <;> (simp; ring)
  rw [hz, heckeFEPair_Λ_eq_of_eq (normalizedUnitaryPart_mul_normPow χ w),
    normalizedUnitaryPart_mul_normPow]

/-- The global completed Hecke `L`-function `completedHeckeL χ` is meromorphic on `ℂ`. -/
theorem meromorphic_completedHeckeL (χ : HeckeCharacter F) :
    Meromorphic (completedHeckeL χ) := by
  intro s
  let χ₀ := normalizedUnitaryPart χ
  set c : ℂ := (χ.shift : ℂ) + Complex.I * heckeAvgImShift χ.unitaryPart
  have hN_ne : (heckeAnalyticConductorNorm χ : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (heckeAnalyticConductorNorm_pos χ).ne'
  have hpre : Differentiable ℂ (fun w : ℂ ↦
      (heckeAnalyticConductorNorm χ : ℂ) ^ (-((w + c) / 2)) * heckeTwoShiftFactor χ₀) :=
    (((differentiable_id.fun_add (differentiable_const c)).div_const 2).neg.const_cpow
      (Or.inl hN_ne)).mul (differentiable_const _)
  have haff : AnalyticAt ℂ (fun w : ℂ ↦ (w + c) / 2) s :=
    ((differentiable_id.fun_add (differentiable_const c)).div_const 2).analyticAt s
  have hΛ : MeromorphicAt (fun w : ℂ ↦
      (heckeFEPair χ₀ (shift_normalizedUnitaryPart χ)
        (heckeAvgImShift_normalizedUnitaryPart χ)).Λ ((w + c) / 2)) s := by
    let P := heckeFEPair χ₀ (shift_normalizedUnitaryPart χ)
      (heckeAvgImShift_normalizedUnitaryPart χ)
    exact (P.meromorphic_Λ ((s + c) / 2)).comp_analyticAt (f := P.Λ) (g := fun w : ℂ ↦ (w + c) / 2)
      haff
  have hcongr : completedHeckeL χ = fun w : ℂ ↦
      ((heckeAnalyticConductorNorm χ : ℂ) ^ (-((w + c) / 2)) * heckeTwoShiftFactor χ₀) *
        (heckeFEPair χ₀ (shift_normalizedUnitaryPart χ)
          (heckeAvgImShift_normalizedUnitaryPart χ)).Λ ((w + c) / 2) := by
    funext w
    simp [completedHeckeL, c, χ₀, add_assoc]
  rw [hcongr]
  exact (hpre.analyticAt s).meromorphicAt.mul hΛ

/-- The completed Euler product converges uniformly on every compact subset of `Re s > 1 - χ.shift`
to `completedHeckeL χ`. -/
theorem tendstoUniformlyOn_completedHeckeL_eulerProduct (χ : HeckeCharacter F)
    {K : Set ℂ} (hK : IsCompact K) (hK_sub : K ⊆ {s : ℂ | 1 - χ.shift < s.re}) :
    TendstoUniformlyOn
      (fun (S : Finset {v : HeightOneSpectrum (𝓞 F) // v ∉ ramifiedFinitePlaces χ}) (s : ℂ) ↦
        gammaFactorF χ (s + (χ.shift : ℂ)) *
          ∏ v ∈ S, (1 - unramifiedPrimeVal χ v.1 * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-s))⁻¹)
      (completedHeckeL χ) Filter.atTop K := by
  let K' : Set ℂ := (fun s : ℂ ↦ s + (χ.shift : ℂ)) '' K
  have hK' : IsCompact K' := hK.image (continuous_id.add continuous_const)
  have hK'_sub : K' ⊆ {z : ℂ | 1 < z.re} := by
    rintro z ⟨s, hs, rfl⟩
    have hs' : 1 - χ.shift < s.re := hK_sub hs
    simpa [Complex.add_re] using show 1 < s.re + χ.shift by linarith
  have hbase := tendstoUniformlyOn_shifted_eulerProduct χ (gammaFactorF χ.unitaryPart)
    (fun z ↦ gammaFactorF χ.unitaryPart z *
      finiteHeckeLSeries χ.unitaryPart (HeckeCharacter.shift_unitaryPart χ) z)
    (tendstoUniformlyOn_completedHeckeEulerProduct (HeckeCharacter.shift_unitaryPart χ) hK' hK'_sub)
  refine (hbase.congr (Filter.Eventually.of_forall fun S s _ ↦ ?_)).congr_right fun s hs ↦ ?_
  · dsimp only; rw [gammaFactorF_unitaryPart]
  · rw [completedHeckeL_unitaryPart, completedHeckeL_eq_on_re_gt_one
      (HeckeCharacter.shift_unitaryPart χ) (hK'_sub (Set.mem_image_of_mem _ hs))]

/-! ### 2. Global epsilon factor -/

/-- The global epsilon factor
`ε(s, χ) = W(χ₀⁻¹) (|d_F| N(𝔣_{χ₀})) ^ (s + χ.shift + i t₀ - 1 / 2)` entering the functional
equation `Λ(1 - s, χ⁻¹) = ε(s, χ) Λ(s, χ)`. -/
def heckeEpsilonFactor (χ : HeckeCharacter F) (s : ℂ) : ℂ :=
  heckeRootNumber (normalizedUnitaryPart χ)⁻¹ *
    (heckeAnalyticConductorNorm χ : ℂ) ^
      (s + (χ.shift : ℂ) + Complex.I * heckeAvgImShift χ.unitaryPart - 1 / 2)

/-- Definitional expansion of `heckeEpsilonFactor`. -/
theorem heckeEpsilonFactor_def (χ : HeckeCharacter F) (s : ℂ) :
    heckeEpsilonFactor χ s =
      heckeRootNumber (normalizedUnitaryPart χ)⁻¹ *
        (heckeAnalyticConductorNorm χ : ℂ) ^
          (s + (χ.shift : ℂ) + Complex.I * heckeAvgImShift χ.unitaryPart - 1 / 2) := by
  rfl

/-- Reduction of `heckeEpsilonFactor χ s` to the unitary part `χ.unitaryPart` evaluated at
`s + χ.shift`. -/
theorem heckeEpsilonFactor_unitaryPart (χ : HeckeCharacter F) (s : ℂ) :
    heckeEpsilonFactor χ s = heckeEpsilonFactor χ.unitaryPart (s + (χ.shift : ℂ)) := by
  simp [heckeEpsilonFactor, normalizedUnitaryPart, heckeAnalyticConductorNorm]

/-- Twisting any Hecke character `χ` by an arbitrary complex norm power `‖·‖ ^ w` shifts the
argument of `heckeEpsilonFactor` by `w`. -/
theorem heckeEpsilonFactor_mul_normPow (χ : HeckeCharacter F) (w s : ℂ) :
    heckeEpsilonFactor (χ * HeckeCharacter.normPow F w) s =
      heckeEpsilonFactor χ (s + w) := by
  rw [heckeEpsilonFactor, heckeEpsilonFactor, normalizedUnitaryPart_mul_normPow,
    heckeAnalyticConductorNorm_mul_normPow, HeckeCharacter.shift_mul,
    HeckeCharacter.shift_normPow, unitaryPart_mul_normPow, heckeAvgImShift_mul_normPow_I_mul]
  congr 2
  apply Complex.ext <;> (simp; ring)

/-- The global epsilon factor `heckeEpsilonFactor χ` is an entire function of `s`. -/
theorem differentiable_heckeEpsilonFactor (χ : HeckeCharacter F) :
    Differentiable ℂ (heckeEpsilonFactor χ) := by
  have hN_ne : (heckeAnalyticConductorNorm χ : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (heckeAnalyticConductorNorm_pos χ).ne'
  refine (differentiable_const _).fun_mul ?_
  exact (((((differentiable_id.fun_add (differentiable_const _)).fun_add
    (differentiable_const _)).fun_sub (differentiable_const _))).const_cpow (Or.inl hN_ne))

/-- The global epsilon factor `heckeEpsilonFactor χ s` never vanishes. -/
theorem heckeEpsilonFactor_ne_zero (χ : HeckeCharacter F) (s : ℂ) :
    heckeEpsilonFactor χ s ≠ 0 := by
  have hN_ne : (heckeAnalyticConductorNorm χ : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (heckeAnalyticConductorNorm_pos χ).ne'
  refine mul_ne_zero (heckeRootNumber_ne_zero ?_ ?_)
    (Complex.cpow_ne_zero_iff.mpr (Or.inl hN_ne))
  · simp [shift_normalizedUnitaryPart]
  · simp [heckeAvgImShift_normalizedUnitaryPart]

/-- Exact modulus of the global epsilon factor:
`‖heckeEpsilonFactor χ s‖ = (heckeAnalyticConductorNorm χ : ℝ) ^ (Re s + χ.shift - 1 / 2)`. -/
theorem norm_heckeEpsilonFactor (χ : HeckeCharacter F) (s : ℂ) :
    ‖heckeEpsilonFactor χ s‖ = (heckeAnalyticConductorNorm χ : ℝ) ^ (s.re + χ.shift - 1 / 2) := by
  rw [heckeEpsilonFactor, norm_mul, norm_heckeRootNumber (by simp) (by simp), one_mul,
    Complex.norm_natCast_cpow_of_pos (heckeAnalyticConductorNorm_pos χ)]
  congr 1
  simp [Complex.sub_re, Complex.add_re, Complex.mul_re]

/-- For the trivial Hecke character, `heckeEpsilonFactor 1 s = |d_F| ^ (s - 1 / 2)`. -/
@[simp]
theorem heckeEpsilonFactor_one (s : ℂ) :
    heckeEpsilonFactor (1 : HeckeCharacter F) s =
      ((NumberField.discr F).natAbs : ℂ) ^ (s - 1 / 2) := by
  simp [heckeEpsilonFactor]

/-! ### 3. Regularity, poles and residues, functional equation, and zero-free strip -/

private theorem differentiable_completedHeckeL_unitary {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (hnt : ¬ ∀ c ∈ IdeleClassGroup.normOne F, χ c = 1) :
    Differentiable ℂ (completedHeckeL χ) := by
  let χ₀ := normalizedUnitaryPart χ
  have hne : χ₀ ≠ 1 := (normalizedUnitaryPart_eq_one_iff χ).not.mpr hnt
  have hstrong : IsStrongFEPair (heckeFEPair χ₀ (shift_normalizedUnitaryPart χ)
      (heckeAvgImShift_normalizedUnitaryPart χ)) :=
    isStrongFEPair_heckeFEPair_of_ne_one (shift_normalizedUnitaryPart χ)
      (heckeAvgImShift_normalizedUnitaryPart χ) hne
  have hN_ne : (heckeAnalyticConductorNorm χ : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (heckeAnalyticConductorNorm_pos χ).ne'
  set c : ℂ := Complex.I * heckeAvgImShift χ.unitaryPart
  have hcongr : completedHeckeL χ = fun w : ℂ ↦
      ((heckeAnalyticConductorNorm χ : ℂ) ^ (-((w + c) / 2)) * heckeTwoShiftFactor χ₀) *
        (heckeFEPair χ₀ (shift_normalizedUnitaryPart χ)
          (heckeAvgImShift_normalizedUnitaryPart χ)).Λ ((w + c) / 2) := by
    funext w
    simp [completedHeckeL, hχ, c, χ₀]
  rw [hcongr]
  refine Differentiable.mul ?_ ?_
  · exact (((differentiable_id.fun_add (differentiable_const c)).div_const 2).neg.const_cpow
      (Or.inl hN_ne)).mul (differentiable_const _)
  · exact hstrong.differentiable_Λ.comp
      ((differentiable_id.fun_add (differentiable_const c)).div_const 2)

/-- If a Hecke character `χ` is nontrivial on the norm-one idele class group `C_F¹`, then its
completed `L`-function `completedHeckeL χ` is entire. -/
theorem differentiable_completedHeckeL_of_not_trivialOn_normOne {χ : HeckeCharacter F}
    (hnt : ¬ ∀ c ∈ IdeleClassGroup.normOne F, χ c = 1) :
    Differentiable ℂ (completedHeckeL χ) := by
  have hnt_u : ¬ ∀ c ∈ IdeleClassGroup.normOne F, χ.unitaryPart c = 1 := fun h ↦
    hnt fun c hc ↦ (unitaryPart_eqOn_normOne χ c hc).symm.trans (h c hc)
  have hcongr : completedHeckeL χ = fun s : ℂ ↦
      completedHeckeL χ.unitaryPart (s + (χ.shift : ℂ)) :=
    funext (completedHeckeL_unitaryPart χ)
  rw [hcongr]
  exact (differentiable_completedHeckeL_unitary (HeckeCharacter.shift_unitaryPart χ) hnt_u).comp
    (differentiable_id.add (differentiable_const _))

/-- For the trivial Hecke character `1`, `completedHeckeL 1` is analytic away from `0` and `1`. -/
theorem analyticAt_completedHeckeL_one {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    AnalyticAt ℂ (completedHeckeL (1 : HeckeCharacter F)) s := by
  have hN_ne : (heckeAnalyticConductorNorm (1 : HeckeCharacter F) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (heckeAnalyticConductorNorm_pos _).ne'
  set P := heckeFEPair (1 : HeckeCharacter F) HeckeCharacter.shift_one heckeAvgImShift_one
  have hhalf0 : s / 2 ≠ 0 := div_ne_zero hs0 two_ne_zero
  have hhalfk : s / 2 ≠ (P.k : ℂ) := by
    rw [heckeFEPair_k]
    intro h
    apply hs1
    push_cast at h
    linear_combination 2 * h
  have hΛ : AnalyticAt ℂ P.Λ (s / 2) :=
    (P.analyticAt_Λ_iff (s / 2)).2 ⟨Or.inl hhalf0, Or.inl hhalfk⟩
  have hhalf_an : AnalyticAt ℂ (fun w : ℂ ↦ w / 2) s :=
    (differentiable_id.div_const 2).analyticAt s
  have hΛ_comp : AnalyticAt ℂ (fun w : ℂ ↦ P.Λ (w / 2)) s :=
    hΛ.comp (g := P.Λ) (f := fun w : ℂ ↦ w / 2) hhalf_an
  have hpre : AnalyticAt ℂ (fun w : ℂ ↦
      (heckeAnalyticConductorNorm (1 : HeckeCharacter F) : ℂ) ^ (-(w / 2)) *
        heckeTwoShiftFactor (1 : HeckeCharacter F)) s :=
    ((Differentiable.const_cpow (differentiable_id.div_const 2).neg
      (Or.inl hN_ne)).analyticAt s).mul analyticAt_const
  have hcongr : completedHeckeL (1 : HeckeCharacter F) =
      fun w : ℂ ↦ (heckeAnalyticConductorNorm (1 : HeckeCharacter F) : ℂ) ^ (-(w / 2)) *
        heckeTwoShiftFactor (1 : HeckeCharacter F) * P.Λ (w / 2) := by
    funext w
    rw [completedHeckeL]
    simp only [HeckeCharacter.shift_one, HeckeCharacter.unitaryPart_one, heckeAvgImShift_one,
      Complex.ofReal_zero, mul_zero, add_zero]
    rw [heckeFEPair_Λ_eq_of_eq normalizedUnitaryPart_one _ _ HeckeCharacter.shift_one
      heckeAvgImShift_one, normalizedUnitaryPart_one]
  rw [hcongr]
  exact hpre.mul hΛ_comp

/-- Exact residue of `completedHeckeL 1` at the simple pole `s = 0`: `-(ideleClassNormOneVol F)`. -/
theorem tendsto_completedHeckeL_one_zero :
    Tendsto (fun s : ℂ ↦ s * completedHeckeL (1 : HeckeCharacter F) s) (𝓝[≠] 0)
      (𝓝 (-(ideleClassNormOneVol F : ℂ))) := by
  set P := heckeFEPair (1 : HeckeCharacter F) HeckeCharacter.shift_one heckeAvgImShift_one
  have hN_ne : ((NumberField.discr F).natAbs : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)).ne'
  have hhalf : Tendsto (fun s : ℂ ↦ s / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun s : ℂ ↦ s / 2) 0 := continuousAt_id.div_const 2
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({(0 : ℂ)} : Set ℂ)ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
      exact div_ne_zero hs two_ne_zero
  have hres := P.Λ_residue_zero.comp hhalf
  simp only [P, Function.comp_def, smul_eq_mul, heckeFEPair_f₀, heckeKernelConst_one] at hres
  have hpow : Tendsto (fun s : ℂ ↦ ((NumberField.discr F).natAbs : ℂ) ^ (-(s / 2)))
      (𝓝[≠] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun s : ℂ ↦ ((NumberField.discr F).natAbs : ℂ) ^ (-(s / 2))) 0 :=
      ((continuousAt_id.div_const (2 : ℂ)).neg).const_cpow (Or.inl hN_ne)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hmul := (hpow.mul hres).const_mul (2 : ℂ)
  have hval : (2 : ℂ) * (1 * -((ideleClassNormOneVol F / 2 : ℝ) : ℂ)) =
      -(ideleClassNormOneVol F : ℂ) := by
    push_cast
    ring
  rw [hval] at hmul
  refine hmul.congr fun s ↦ ?_
  rw [completedHeckeL]
  simp only [HeckeCharacter.shift_one, HeckeCharacter.unitaryPart_one, heckeAvgImShift_one,
    Complex.ofReal_zero, mul_zero, add_zero, heckeAnalyticConductorNorm_one]
  rw [heckeFEPair_Λ_eq_of_eq normalizedUnitaryPart_one _ _ HeckeCharacter.shift_one
      heckeAvgImShift_one, normalizedUnitaryPart_one, heckeTwoShiftFactor_one, mul_one]
  change 2 * (((NumberField.discr F).natAbs : ℂ) ^ (-(s / 2)) * (s / 2 * P.Λ (s / 2))) = _
  ring

/-- Exact residue of `completedHeckeL 1` at the simple pole `s = 1`:
`|d_F| ^ (-1 / 2) * ideleClassNormOneVol F`. -/
theorem tendsto_completedHeckeL_one_one :
    Tendsto (fun s : ℂ ↦ (s - 1) * completedHeckeL (1 : HeckeCharacter F) s) (𝓝[≠] 1)
      (𝓝 ((((NumberField.discr F).natAbs : ℝ) ^ (-(1 / 2 : ℝ)) *
        ideleClassNormOneVol F : ℝ) : ℂ)) := by
  set P := heckeFEPair (1 : HeckeCharacter F) HeckeCharacter.shift_one heckeAvgImShift_one
  have hN_pos : (0 : ℝ) < (NumberField.discr F).natAbs :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero F))
  have hN_ne : ((NumberField.discr F).natAbs : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hN_pos.ne'
  have hhalf : Tendsto (fun s : ℂ ↦ s / 2) (𝓝[≠] 1) (𝓝[≠] (P.k : ℂ)) := by
    rw [heckeFEPair_k, tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun s : ℂ ↦ s / 2) 1 := continuousAt_id.div_const 2
      have hval : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [← hval]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 1) h
      apply hs
      rw [Set.mem_singleton_iff] at h
      push_cast at h
      linear_combination 2 * h
  have hres := P.Λ_residue_k.comp hhalf
  simp only [P, Function.comp_def, smul_eq_mul, heckeFEPair_ε, heckeFEPair_g₀, heckeRootNumber_one,
    heckeArchPhase_one, mul_one, one_mul, inv_one, heckeKernelConst_one] at hres
  have hpow : Tendsto (fun s : ℂ ↦ ((NumberField.discr F).natAbs : ℂ) ^ (-(s / 2)))
      (𝓝[≠] 1) (𝓝 (((NumberField.discr F).natAbs : ℂ) ^ (-(1 / 2 : ℂ)))) := by
    have hcont : ContinuousAt (fun s : ℂ ↦ ((NumberField.discr F).natAbs : ℂ) ^ (-(s / 2))) 1 :=
      ((continuousAt_id.div_const (2 : ℂ)).neg).const_cpow (Or.inl hN_ne)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hmul := (hpow.mul hres).const_mul (2 : ℂ)
  have hcast : ((NumberField.discr F).natAbs : ℂ) ^ (-(1 / 2 : ℂ)) =
      ((((NumberField.discr F).natAbs : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hN_pos.le]
    congr 1
    push_cast
    rfl
  have hval : (2 : ℂ) * (((NumberField.discr F).natAbs : ℂ) ^ (-(1 / 2 : ℂ)) *
      ((ideleClassNormOneVol F / 2 : ℝ) : ℂ)) =
      ((((NumberField.discr F).natAbs : ℝ) ^ (-(1 / 2 : ℝ)) *
        ideleClassNormOneVol F : ℝ) : ℂ) := by
    rw [hcast]
    push_cast
    ring
  rw [hval] at hmul
  refine hmul.congr fun s ↦ ?_
  rw [completedHeckeL]
  simp only [HeckeCharacter.shift_one, HeckeCharacter.unitaryPart_one, heckeAvgImShift_one,
    Complex.ofReal_zero, mul_zero, add_zero, heckeAnalyticConductorNorm_one]
  rw [heckeFEPair_Λ_eq_of_eq normalizedUnitaryPart_one _ _ HeckeCharacter.shift_one
      heckeAvgImShift_one, normalizedUnitaryPart_one, heckeTwoShiftFactor_one, mul_one]
  change 2 * (((NumberField.discr F).natAbs : ℂ) ^ (-(s / 2)) *
    ((s / 2 - ((P.k : ℝ) : ℂ)) * P.Λ (s / 2))) = _
  rw [heckeFEPair_k]
  push_cast
  ring

/-- The completed `L`-function `completedHeckeL 1` has a simple pole of order `-1` at `s = 0`. -/
theorem meromorphicOrderAt_completedHeckeL_one_zero :
    meromorphicOrderAt (completedHeckeL (1 : HeckeCharacter F)) 0 = (-1 : ℤ) := by
  exact (meromorphic_completedHeckeL (1 : HeckeCharacter F) 0)
    |>.meromorphicOrderAt_eq_neg_one_of_tendsto_sub_smul
      (a := -(ideleClassNormOneVol F : ℂ))
      (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (ideleClassNormOneVol_ne_zero F)))
      (by simpa only [sub_zero, smul_eq_mul] using tendsto_completedHeckeL_one_zero)

/-- The completed `L`-function `completedHeckeL 1` has a simple pole of order `-1` at `s = 1`. -/
theorem meromorphicOrderAt_completedHeckeL_one_one :
    meromorphicOrderAt (completedHeckeL (1 : HeckeCharacter F)) 1 = (-1 : ℤ) := by
  have hres_ne : ((((NumberField.discr F).natAbs : ℝ) ^ (-(1 / 2 : ℝ)) *
      ideleClassNormOneVol F : ℝ) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr (mul_ne_zero ?_ (ideleClassNormOneVol_ne_zero F))
    exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr
      (Int.natAbs_pos.mpr (NumberField.discr_ne_zero F))) _).ne'
  exact (meromorphic_completedHeckeL (1 : HeckeCharacter F) 1)
    |>.meromorphicOrderAt_eq_neg_one_of_tendsto_sub_smul
      (a := ((((NumberField.discr F).natAbs : ℝ) ^ (-(1 / 2 : ℝ)) *
        ideleClassNormOneVol F : ℝ) : ℂ))
      hres_ne (by simpa only [smul_eq_mul] using tendsto_completedHeckeL_one_one)

private theorem existsUnique_complex_of_trivialOn_normOne {χ : HeckeCharacter F}
    (htriv : ∀ c ∈ IdeleClassGroup.normOne F, χ c = 1) :
    ∃! z₀ : ℂ, χ = HeckeCharacter.normPow F (-z₀) := by
  have heq_one : ∀ c ∈ IdeleClassGroup.normOne F, (1 : HeckeCharacter F) c = χ c := fun c hc ↦
    (htriv c hc).symm
  obtain ⟨w, hw, hw_uniq⟩ := exists_unique_normPow_of_eqOn_normOne heq_one
  refine ⟨-w, by simpa using hw, fun z₁ hz₁ ↦ ?_⟩
  have h1 := hw_uniq (-z₁) (by simpa using hz₁)
  linear_combination -h1

/-- For any Hecke character `χ` trivial on `C_F¹`, there is a unique complex number `z₀` such that
`χ = ‖·‖ ^ (-z₀)`, `completedHeckeL χ` is analytic away from `z₀` and `1 + z₀`, and it has simple
poles at `z₀` and `1 + z₀` with exact residues `-vol(C_F¹)` and `|d_F| ^ (-1 / 2) vol(C_F¹)`. -/
theorem completedHeckeL_poles_and_residues_of_trivialOn_normOne {χ : HeckeCharacter F}
    (htriv : ∀ c ∈ IdeleClassGroup.normOne F, χ c = 1) :
    ∃! z₀ : ℂ,
      χ = HeckeCharacter.normPow F (-z₀) ∧
      (∀ s : ℂ, s ≠ z₀ → s ≠ 1 + z₀ → AnalyticAt ℂ (completedHeckeL χ) s) ∧
      meromorphicOrderAt (completedHeckeL χ) z₀ = (-1 : ℤ) ∧
      meromorphicOrderAt (completedHeckeL χ) (1 + z₀) = (-1 : ℤ) ∧
      Tendsto (fun s : ℂ ↦ (s - z₀) * completedHeckeL χ s)
        (𝓝[≠] z₀) (𝓝 (-(ideleClassNormOneVol F : ℂ))) ∧
      Tendsto (fun s : ℂ ↦ (s - (1 + z₀)) * completedHeckeL χ s)
        (𝓝[≠] (1 + z₀))
        (𝓝 ((((NumberField.discr F).natAbs : ℝ) ^ (-(1 / 2 : ℝ)) *
          ideleClassNormOneVol F : ℝ) : ℂ)) := by
  obtain ⟨z₀, hz₀, huniq⟩ := existsUnique_complex_of_trivialOn_normOne htriv
  have hχ_eq : χ = (1 : HeckeCharacter F) * HeckeCharacter.normPow F (-z₀) := by
    rw [hz₀, one_mul]
  have hcomp_eq : completedHeckeL χ = fun s : ℂ ↦
      completedHeckeL (1 : HeckeCharacter F) (s - z₀) := by
    funext s
    rw [hχ_eq, completedHeckeL_mul_normPow (1 : HeckeCharacter F) (-z₀) s, sub_eq_add_neg]
  have ht_lim₀ : Tendsto (fun s : ℂ ↦ (s - z₀) * completedHeckeL χ s)
      (𝓝[≠] z₀) (𝓝 (-(ideleClassNormOneVol F : ℂ))) := by
    have hshift : Tendsto (fun s : ℂ ↦ s - z₀) (𝓝[≠] z₀) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun s : ℂ ↦ s - z₀) z₀ :=
          continuousAt_id.sub continuousAt_const
        simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({z₀} : Set ℂ)ᶜ))
      · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ z₀)
        exact sub_ne_zero.mpr hs
    have h := (tendsto_completedHeckeL_one_zero (F := F)).comp hshift
    refine h.congr fun s ↦ ?_
    simp only [Function.comp_def, hcomp_eq]
  have ht_lim₁ : Tendsto (fun s : ℂ ↦ (s - (1 + z₀)) * completedHeckeL χ s)
      (𝓝[≠] (1 + z₀))
      (𝓝 ((((NumberField.discr F).natAbs : ℝ) ^ (-(1 / 2 : ℝ)) *
        ideleClassNormOneVol F : ℝ) : ℂ)) := by
    have hshift : Tendsto (fun s : ℂ ↦ s - z₀) (𝓝[≠] (1 + z₀)) (𝓝[≠] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun s : ℂ ↦ s - z₀) (1 + z₀) :=
          continuousAt_id.sub continuousAt_const
        simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({1 + z₀} : Set ℂ)ᶜ))
      · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 1 + z₀) h
        apply hs
        rw [Set.mem_singleton_iff] at h
        linear_combination h
    have h := (tendsto_completedHeckeL_one_one (F := F)).comp hshift
    refine h.congr fun s ↦ ?_
    simp only [Function.comp_def, hcomp_eq]
    congr 1
    ring
  have hord₀ : meromorphicOrderAt (completedHeckeL χ) z₀ = (-1 : ℤ) := by
    exact (meromorphic_completedHeckeL χ z₀)
      |>.meromorphicOrderAt_eq_neg_one_of_tendsto_sub_smul
        (a := -(ideleClassNormOneVol F : ℂ))
        (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (ideleClassNormOneVol_ne_zero F)))
        (by simpa only [smul_eq_mul] using ht_lim₀)
  have hord₁ : meromorphicOrderAt (completedHeckeL χ) (1 + z₀) = (-1 : ℤ) := by
    have hres_ne : ((((NumberField.discr F).natAbs : ℝ) ^ (-(1 / 2 : ℝ)) *
        ideleClassNormOneVol F : ℝ) : ℂ) ≠ 0 := by
      refine Complex.ofReal_ne_zero.mpr (mul_ne_zero ?_ (ideleClassNormOneVol_ne_zero F))
      exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr
        (Int.natAbs_pos.mpr (NumberField.discr_ne_zero F))) _).ne'
    exact (meromorphic_completedHeckeL χ (1 + z₀))
      |>.meromorphicOrderAt_eq_neg_one_of_tendsto_sub_smul
        (a := ((((NumberField.discr F).natAbs : ℝ) ^ (-(1 / 2 : ℝ)) *
          ideleClassNormOneVol F : ℝ) : ℂ))
        hres_ne (by simpa only [smul_eq_mul] using ht_lim₁)
  refine ⟨z₀, ⟨hz₀, fun s hs0 hs1 ↦ ?_, hord₀, hord₁, ht_lim₀, ht_lim₁⟩,
    fun z₁ hz₁ ↦ huniq z₁ hz₁.1⟩
  rw [hcomp_eq]
  have hshift_an : AnalyticAt ℂ (fun w : ℂ ↦ w - z₀) s :=
    (differentiable_id.sub (differentiable_const z₀)).analyticAt s
  exact (analyticAt_completedHeckeL_one (F := F) (sub_ne_zero.mpr hs0)
    (fun h ↦ hs1 (by linear_combination h))).comp
    (g := completedHeckeL (1 : HeckeCharacter F))
    (f := fun w : ℂ ↦ w - z₀) hshift_an

private theorem completedHeckeL_functional_equation_unitary {χ : HeckeCharacter F}
    (hχ : χ.shift = 0) (s : ℂ) :
    completedHeckeL χ⁻¹ (1 - s) = heckeEpsilonFactor χ s * completedHeckeL χ s := by
  have hχ' : χ⁻¹.shift = 0 := by simp [hχ]
  have hunit : χ.unitaryPart = χ := (HeckeCharacter.unitaryPart_eq_self_iff χ).mpr hχ
  have hunit' : χ⁻¹.unitaryPart = χ⁻¹ := (HeckeCharacter.unitaryPart_eq_self_iff χ⁻¹).mpr hχ'
  set χ₀ := normalizedUnitaryPart χ
  set z : ℂ := s + Complex.I * heckeAvgImShift χ
  have hz' : 1 - s + Complex.I * heckeAvgImShift χ⁻¹ = 1 - z := by
    rw [heckeAvgImShift_inv]
    push_cast [z]
    ring
  have hfe := heckeFEPair_functional_equation (shift_normalizedUnitaryPart χ)
    (heckeAvgImShift_normalizedUnitaryPart χ) z
  have htwo : heckeTwoShiftFactor χ₀⁻¹ * heckeArchPhase χ₀⁻¹ = heckeTwoShiftFactor χ₀ := by
    have h := heckeTwoShiftFactor_mul_heckeArchPhase (χ := χ₀⁻¹)
      (by simp [χ₀, heckeAvgImShift_normalizedUnitaryPart])
    simpa [inv_inv] using h
  have hN_ne : (heckeAnalyticConductorNorm χ : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (heckeAnalyticConductorNorm_pos χ).ne'
  have hN_pow : (heckeAnalyticConductorNorm χ : ℂ) ^ (-((1 - z) / 2)) =
      (heckeAnalyticConductorNorm χ : ℂ) ^ (z - 1 / 2) *
        (heckeAnalyticConductorNorm χ : ℂ) ^ (-(z / 2)) := by
    rw [← Complex.cpow_add _ _ hN_ne]
    congr 1
    ring
  rw [completedHeckeL, completedHeckeL, heckeEpsilonFactor, hχ, hχ', hunit', hunit,
    heckeAnalyticConductorNorm_inv]
  simp only [Complex.ofReal_zero, add_zero]
  rw [hz', heckeFEPair_Λ_eq_of_eq (normalizedUnitaryPart_inv χ) _ _
      (by simp [shift_normalizedUnitaryPart]) (by simp [heckeAvgImShift_normalizedUnitaryPart]),
    hfe, hN_pow]
  have htwo_eq : heckeTwoShiftFactor (normalizedUnitaryPart χ⁻¹) = heckeTwoShiftFactor χ₀⁻¹ := by
    rw [normalizedUnitaryPart_inv]
  rw [htwo_eq]
  change _ = heckeRootNumber χ₀⁻¹ * (heckeAnalyticConductorNorm χ : ℂ) ^ (z - 1 / 2) *
      ((heckeAnalyticConductorNorm χ : ℂ) ^ (-(z / 2)) * heckeTwoShiftFactor χ₀ *
        (heckeFEPair χ₀ (shift_normalizedUnitaryPart χ)
          (heckeAvgImShift_normalizedUnitaryPart χ)).Λ (z / 2))
  calc (heckeAnalyticConductorNorm χ : ℂ) ^ (z - 1 / 2) *
        (heckeAnalyticConductorNorm χ : ℂ) ^ (-(z / 2)) *
        heckeTwoShiftFactor χ₀⁻¹ *
        (heckeRootNumber χ₀⁻¹ * heckeArchPhase χ₀⁻¹ *
          (heckeFEPair χ₀ (shift_normalizedUnitaryPart χ)
            (heckeAvgImShift_normalizedUnitaryPart χ)).Λ (z / 2))
      = heckeRootNumber χ₀⁻¹ * (heckeAnalyticConductorNorm χ : ℂ) ^ (z - 1 / 2) *
          ((heckeAnalyticConductorNorm χ : ℂ) ^ (-(z / 2)) *
            (heckeTwoShiftFactor χ₀⁻¹ * heckeArchPhase χ₀⁻¹) *
            (heckeFEPair χ₀ (shift_normalizedUnitaryPart χ)
              (heckeAvgImShift_normalizedUnitaryPart χ)).Λ (z / 2)) := by ring
    _ = _ := by rw [htwo]

/-- **Global functional equation** for the completed Hecke `L`-function of any Hecke character:
`completedHeckeL χ⁻¹ (1 - s) = heckeEpsilonFactor χ s * completedHeckeL χ s`. -/
theorem completedHeckeL_functional_equation (χ : HeckeCharacter F) (s : ℂ) :
    completedHeckeL χ⁻¹ (1 - s) = heckeEpsilonFactor χ s * completedHeckeL χ s := by
  rw [completedHeckeL_unitaryPart χ⁻¹ (1 - s), completedHeckeL_unitaryPart χ s,
    heckeEpsilonFactor_unitaryPart, HeckeCharacter.unitaryPart_inv, HeckeCharacter.shift_inv]
  have h1 : 1 - s + ((-χ.shift : ℝ) : ℂ) = 1 - (s + (χ.shift : ℂ)) := by
    push_cast
    ring
  rw [h1]
  exact completedHeckeL_functional_equation_unitary (HeckeCharacter.shift_unitaryPart χ)
    (s + (χ.shift : ℂ))

private theorem finiteHeckeLSeries_one_eq_dedekindZeta (s : ℂ) :
    finiteHeckeLSeries (1 : HeckeCharacter F) HeckeCharacter.shift_one s =
      NumberField.dedekindZeta F s := by
  rw [finiteHeckeLSeries_def, unitaryHeckeWeight_one,
    UnitaryIdealWeight.toIdealArithmeticFunction_one,
    ← dedekindZeta_eq_LSeries_normCoeff_one F s]

private theorem completedHeckeL_one_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) :
    completedHeckeL (1 : HeckeCharacter F) s ≠ 0 := by
  have hs0 : s ≠ 0 := fun h ↦ by norm_num [h] at hs
  have hs_pos : 0 < s.re := lt_of_lt_of_le zero_lt_one hs
  have hgam_ne : gammaFactorF (1 : HeckeCharacter F) s ≠ 0 :=
    gammaFactorF_ne_zero_of_re_pos (1 : HeckeCharacter F) hs_pos
  rcases lt_or_eq_of_le hs with hlt | heq
  · rw [completedHeckeL_eq_on_re_gt_one HeckeCharacter.shift_one hlt,
      finiteHeckeLSeries_one_eq_dedekindZeta s]
    exact mul_ne_zero hgam_ne (TauCeti.dedekindZeta_ne_zero_of_one_lt_re hlt)
  · set f : ℂ → ℂ := fun z ↦
      completedHeckeL (1 : HeckeCharacter F) z / gammaFactorF (1 : HeckeCharacter F) z
    have hf_diff : DifferentiableAt ℂ f s :=
      (analyticAt_completedHeckeL_one hs0 hs1).differentiableAt.div
        ((analyticOnNhd_gammaFactorF_re_pos _ s hs_pos).differentiableAt) hgam_ne
    have hf_eq : Set.EqOn f (NumberField.dedekindZeta F) {z : ℂ | 1 < z.re} := by
      intro z hz
      have hz_pos : 0 < z.re := zero_lt_one.trans hz
      dsimp only [f]
      rw [completedHeckeL_eq_on_re_gt_one HeckeCharacter.shift_one hz,
        mul_div_cancel_left₀ _ (gammaFactorF_ne_zero_of_re_pos _ hz_pos),
        finiteHeckeLSeries_one_eq_dedekindZeta z]
    have hf_ne := TauCeti.ne_zero_of_eqOn_dedekindZeta heq.symm hs1 hf_diff hf_eq
    intro h0
    apply hf_ne
    simp [f, h0]

private theorem completedHeckeL_ne_zero_of_one_le_re_unitary {χ : HeckeCharacter F}
    (hχ : χ.shift = 0) {s : ℂ} (hs : 1 ≤ s.re)
    (hnpole : ∀ t₀ : ℝ, χ = HeckeCharacter.normPow F (-(Complex.I * t₀)) →
      s ≠ 1 + Complex.I * t₀) :
    completedHeckeL χ s ≠ 0 := by
  by_cases htriv : ∀ c ∈ IdeleClassGroup.normOne F, χ c = 1
  · obtain ⟨t₀, ht₀, -⟩ := existsUnique_real_of_trivialOn_normOne hχ htriv
    have hs1 : s ≠ 1 + Complex.I * t₀ := hnpole t₀ ht₀
    have hχ_eq : χ = (1 : HeckeCharacter F) * HeckeCharacter.normPow F (Complex.I * (-t₀ : ℝ)) := by
      rw [ht₀, one_mul]
      congr 1
      push_cast
      ring
    rw [hχ_eq, completedHeckeL_mul_normPow (1 : HeckeCharacter F) (Complex.I * (-t₀ : ℝ)) s]
    have hre : 1 ≤ (s + Complex.I * ((-t₀ : ℝ) : ℂ)).re := by simpa using hs
    have hne1 : s + Complex.I * ((-t₀ : ℝ) : ℂ) ≠ 1 := by
      intro h
      apply hs1
      push_cast at h
      linear_combination h
    exact completedHeckeL_one_ne_zero_of_one_le_re hre hne1
  · have hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow F (Complex.I * t) :=
      (not_trivialOn_normOne_iff hχ).mp htriv
    obtain ⟨f, hf_an, hf_eq⟩ := exists_analyticOnNhd_eqOn_LSeries_unitaryHeckeCharacter hχ hnt
    have hf_ne := unitaryHeckeLFunction_ne_zero_of_one_le_re hχ hnt hf_an hf_eq hs
    have hs_pos : 0 < s.re := lt_of_lt_of_le zero_lt_one hs
    have hgam_ne : gammaFactorF χ s ≠ 0 := gammaFactorF_ne_zero_of_re_pos χ hs_pos
    set U : Set ℂ := {z : ℂ | 0 < z.re}
    have hU_conn : IsPreconnected U :=
      (convex_halfSpace_re_gt 0).isPreconnected
    have hL_an : AnalyticOnNhd ℂ (completedHeckeL χ) U := fun z _ ↦
      (differentiable_completedHeckeL_of_not_trivialOn_normOne htriv).analyticAt z
    have hR_an : AnalyticOnNhd ℂ (fun z ↦ gammaFactorF χ z * f z) U := fun z hz ↦
      (analyticOnNhd_gammaFactorF_re_pos χ z hz).mul (hf_an z hz)
    have h2_mem : (2 : ℂ) ∈ U := by simp [U]
    have hev : completedHeckeL χ =ᶠ[𝓝 (2 : ℂ)] fun z ↦ gammaFactorF χ z * f z := by
      have hopen : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
      filter_upwards [hopen] with z hz
      rw [completedHeckeL_eq_on_re_gt_one hχ hz, finiteHeckeLSeries_def, hf_eq hz]
    have heq_s := hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an hU_conn h2_mem hev hs_pos
    rw [heq_s]
    exact mul_ne_zero hgam_ne hf_ne

/-- Nonvanishing of `completedHeckeL χ` on the closed half-plane `Re s ≥ 1 - χ.shift` (away from
the possible pole at `1 + z₀` when `χ = ‖·‖ ^ (-z₀)`). -/
theorem completedHeckeL_ne_zero_of_one_le_re {χ : HeckeCharacter F}
    {s : ℂ} (hs : 1 - χ.shift ≤ s.re)
    (hnpole : ∀ z₀ : ℂ, χ = HeckeCharacter.normPow F (-z₀) → s ≠ 1 + z₀) :
    completedHeckeL χ s ≠ 0 := by
  rw [completedHeckeL_unitaryPart]
  refine completedHeckeL_ne_zero_of_one_le_re_unitary (HeckeCharacter.shift_unitaryPart χ)
    (by simpa [Complex.add_re] using show 1 ≤ s.re + χ.shift by linarith) ?_
  intro t₀ ht₀ h_eq
  have hχ : χ = HeckeCharacter.normPow F (-(Complex.I * t₀ - (χ.shift : ℂ))) := by
    rw [HeckeCharacter.unitaryPart_def] at ht₀
    have hmul := congrArg (· * HeckeCharacter.normPow F (χ.shift : ℂ)) ht₀
    rw [mul_assoc, ← HeckeCharacter.normPow_add, neg_add_cancel, HeckeCharacter.normPow_zero,
      mul_one, ← HeckeCharacter.normPow_add] at hmul
    convert hmul using 2
    ring
  apply hnpole (Complex.I * t₀ - (χ.shift : ℂ)) hχ
  rw [← add_sub_cancel_right s (χ.shift : ℂ), h_eq]
  ring

/-- Any zero of `completedHeckeL χ` in the open half-plane `Re s > -χ.shift` lies in the shifted
critical strip `-χ.shift < Re s < 1 - χ.shift`. -/
theorem completedHeckeL_zero_in_critical_strip {χ : HeckeCharacter F}
    {s : ℂ} (hpos : -χ.shift < s.re)
    (hnpole : ∀ z₀ : ℂ, χ = HeckeCharacter.normPow F (-z₀) → s ≠ 1 + z₀)
    (hz : completedHeckeL χ s = 0) :
    -χ.shift < s.re ∧ s.re < 1 - χ.shift := by
  refine ⟨hpos, ?_⟩
  by_contra hge
  push Not at hge
  exact completedHeckeL_ne_zero_of_one_le_re hge hnpole hz

/-- Any point `s` with `Re s > -χ.shift` at which `completedHeckeL χ` has positive meromorphic
order lies in the shifted critical strip `-χ.shift < Re s < 1 - χ.shift`. -/
theorem meromorphicOrderAt_completedHeckeL_pos_in_critical_strip {χ : HeckeCharacter F}
    {s : ℂ} (hpos : -χ.shift < s.re)
    (hzero : 0 < meromorphicOrderAt (completedHeckeL χ) s) :
    -χ.shift < s.re ∧ s.re < 1 - χ.shift := by
  have hnpole : ∀ z₀ : ℂ, χ = HeckeCharacter.normPow F (-z₀) → s ≠ 1 + z₀ := by
    intro z₀ hz₀ hs_eq
    subst hs_eq
    have htriv : ∀ c ∈ IdeleClassGroup.normOne F, χ c = 1 :=
      (normalizedUnitaryPart_eq_one_iff χ).mp
        (by rw [hz₀]; simpa using normalizedUnitaryPart_mul_normPow (1 : HeckeCharacter F) (-z₀))
    obtain ⟨z₁, ⟨hz₁, -, -, hord₁, -, -⟩, -⟩ :=
      completedHeckeL_poles_and_residues_of_trivialOn_normOne htriv
    have hz_eq : z₁ = z₀ :=
      (existsUnique_complex_of_trivialOn_normOne htriv).unique hz₁ hz₀
    rw [← hz_eq, hord₁] at hzero
    have hlt : ((-1 : ℤ) : WithTop ℤ) < 0 := WithTop.coe_lt_coe.mpr (by omega)
    exact absurd (lt_trans hzero hlt) (lt_irrefl _)
  have han : AnalyticAt ℂ (completedHeckeL χ) s := by
    by_cases htriv : ∀ c ∈ IdeleClassGroup.normOne F, χ c = 1
    · obtain ⟨z₀, ⟨hz₀, han_s, -, -, -, -⟩, -⟩ :=
        completedHeckeL_poles_and_residues_of_trivialOn_normOne htriv
      have hre_z₀ : z₀.re = -χ.shift := by
        have hsh := congrArg HeckeCharacter.shift hz₀
        simp only [HeckeCharacter.shift_normPow, Complex.neg_re] at hsh
        linarith
      have hs0 : s ≠ z₀ := fun h ↦ by have hre := congrArg Complex.re h; linarith
      exact han_s s hs0 (hnpole z₀ hz₀)
    · exact (differentiable_completedHeckeL_of_not_trivialOn_normOne htriv).analyticAt s
  have hval : completedHeckeL χ s = 0 := by
    by_contra hne
    have hord0 : meromorphicOrderAt (completedHeckeL χ) s = 0 := by
      rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hne]
      rfl
    rw [hord0] at hzero
    exact lt_irrefl _ hzero
  exact completedHeckeL_zero_in_critical_strip hpos hnpole hval

/-! ### 4. Finite Hecke L-function, functional equation factor, and Stirling bound -/

/-- The finite Hecke `L`-function `L(s, χ) = Λ(s, χ) Γ_F(s, χ)⁻¹` for any Hecke character `χ`,
evaluated using the shifted archimedean Gamma factor `gammaFactorF χ (s + χ.shift)`. -/
def finiteHeckeL (χ : HeckeCharacter F) (s : ℂ) : ℂ :=
  completedHeckeL χ s * (gammaFactorF χ (s + (χ.shift : ℂ)))⁻¹

/-- Definitional expansion of `finiteHeckeL`. -/
theorem finiteHeckeL_def (χ : HeckeCharacter F) (s : ℂ) :
    finiteHeckeL χ s = completedHeckeL χ s * (gammaFactorF χ (s + (χ.shift : ℂ)))⁻¹ := by
  rfl

/-- Reduction of `finiteHeckeL χ s` to the unitary part `χ.unitaryPart` evaluated at
`s + χ.shift`. -/
theorem finiteHeckeL_unitaryPart (χ : HeckeCharacter F) (s : ℂ) :
    finiteHeckeL χ s = finiteHeckeL χ.unitaryPart (s + (χ.shift : ℂ)) := by
  rw [finiteHeckeL, finiteHeckeL, completedHeckeL_unitaryPart,
    HeckeCharacter.shift_unitaryPart, Complex.ofReal_zero, add_zero, gammaFactorF_unitaryPart]

/-- Twisting any Hecke character `χ` by an arbitrary complex norm power `‖·‖ ^ w` shifts the
argument of `finiteHeckeL` by `w`. -/
theorem finiteHeckeL_mul_normPow (χ : HeckeCharacter F) (w s : ℂ) :
    finiteHeckeL (χ * HeckeCharacter.normPow F w) s = finiteHeckeL χ (s + w) := by
  rw [finiteHeckeL, finiteHeckeL, completedHeckeL_mul_normPow, HeckeCharacter.shift_mul,
    HeckeCharacter.shift_normPow, gammaFactorF_mul_normPow]
  have harg : s + ((χ.shift + w.re : ℝ) : ℂ) + Complex.I * (w.im : ℂ) =
      s + w + (χ.shift : ℂ) := by
    apply Complex.ext <;> simp; ring
  rw [harg]

/-- On `Re s > 1`, `finiteHeckeL χ s` agrees with the Dirichlet series `finiteHeckeLSeries χ hχ s`
for any unitary Hecke character `χ`. -/
theorem finiteHeckeL_eq_on_re_gt_one {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    {s : ℂ} (hs : 1 < s.re) :
    finiteHeckeL χ s = finiteHeckeLSeries χ hχ s := by
  rw [finiteHeckeL, hχ, Complex.ofReal_zero, add_zero, completedHeckeL_eq_on_re_gt_one hχ hs,
    mul_comm (gammaFactorF χ s), mul_assoc,
    mul_inv_cancel₀ (gammaFactorF_ne_zero_of_re_pos χ (zero_lt_one.trans hs)), mul_one]

/-- Unconditional Euler product representation of `finiteHeckeL χ s` on `Re s > 1 - χ.shift`. -/
theorem hasProd_finiteHeckeL (χ : HeckeCharacter F) {s : ℂ} (hs : 1 - χ.shift < s.re) :
    HasProd
      (fun v : {v : HeightOneSpectrum (𝓞 F) // v ∉ ramifiedFinitePlaces χ} ↦
        (1 - unramifiedPrimeVal χ v.1 * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-s))⁻¹)
      (finiteHeckeL χ s) := by
  let e : {v : HeightOneSpectrum (𝓞 F) // v ∉ ramifiedFinitePlaces χ} ≃
      {v : HeightOneSpectrum (𝓞 F) // v ∉ ramifiedFinitePlaces χ.unitaryPart} :=
    Equiv.subtypeEquivRight fun v ↦ by rw [ramifiedFinitePlaces_unitaryPart]
  have he_coe (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ ramifiedFinitePlaces χ}) :
      (e v : HeightOneSpectrum (𝓞 F)) = v.1 := rfl
  have hs' : 1 < (s + (χ.shift : ℂ)).re := by
    simpa [Complex.add_re] using show 1 < s.re + χ.shift by linarith
  have hbase := hasProd_finiteHeckeEulerFactor (HeckeCharacter.shift_unitaryPart χ) hs'
  rw [← finiteHeckeL_eq_on_re_gt_one (HeckeCharacter.shift_unitaryPart χ) hs',
    ← finiteHeckeL_unitaryPart] at hbase
  have hcomp := (Equiv.hasProd_iff e).mpr hbase
  refine hcomp.congr_fun fun v ↦ ?_
  simp only [Function.comp_def, he_coe]
  rw [unramifiedPrimeVal_eq_unitaryPart χ v.1, mul_assoc,
    ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr
      (Ideal.absNorm_eq_zero_iff.not.mpr v.1.ne_bot)),
    show -(χ.shift : ℂ) + -s = -(s + (χ.shift : ℂ)) by ring]

/-- Uniform convergence of the Euler product for `finiteHeckeL χ` on compact subsets of
`Re s > 1 - χ.shift`. -/
theorem tendstoUniformlyOn_finiteHeckeL_eulerProduct (χ : HeckeCharacter F)
    {K : Set ℂ} (hK : IsCompact K) (hK_sub : K ⊆ {s : ℂ | 1 - χ.shift < s.re}) :
    TendstoUniformlyOn
      (fun (S : Finset {v : HeightOneSpectrum (𝓞 F) // v ∉ ramifiedFinitePlaces χ}) (s : ℂ) ↦
        ∏ v ∈ S, (1 - unramifiedPrimeVal χ v.1 * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-s))⁻¹)
      (finiteHeckeL χ) Filter.atTop K := by
  let K' : Set ℂ := (fun s : ℂ ↦ s + (χ.shift : ℂ)) '' K
  have hK' : IsCompact K' := hK.image (continuous_id.add continuous_const)
  have hK'_sub : K' ⊆ {z : ℂ | 1 < z.re} := by
    rintro z ⟨s, hs, rfl⟩
    have hs' : 1 - χ.shift < s.re := hK_sub hs
    simpa [Complex.add_re] using show 1 < s.re + χ.shift by linarith
  have h0 := tendstoUniformlyOn_finiteHeckeEulerProduct
    (HeckeCharacter.shift_unitaryPart χ) hK' hK'_sub
  have hbase := tendstoUniformlyOn_shifted_eulerProduct χ (fun _ ↦ (1 : ℂ))
    (finiteHeckeLSeries χ.unitaryPart (HeckeCharacter.shift_unitaryPart χ))
    (by simpa only [one_mul] using h0)
  refine (hbase.congr (Filter.Eventually.of_forall fun S s _ ↦ one_mul _)).congr_right
    fun s hs ↦ ?_
  rw [finiteHeckeL_unitaryPart, finiteHeckeL_eq_on_re_gt_one
    (HeckeCharacter.shift_unitaryPart χ) (hK'_sub (Set.mem_image_of_mem _ hs))]

/-- The finite Hecke `L`-function `finiteHeckeL χ` is meromorphic on `ℂ`. -/
theorem meromorphic_finiteHeckeL (χ : HeckeCharacter F) : Meromorphic (finiteHeckeL χ) :=
  fun s ↦ (meromorphic_completedHeckeL χ s).mul
    (((differentiable_inv_gammaFactorF χ).comp
      (differentiable_id.add (differentiable_const _))).analyticAt s).meromorphicAt

/-- If a Hecke character `χ` is nontrivial on `C_F¹`, then `finiteHeckeL χ` is entire. -/
theorem differentiable_finiteHeckeL_of_not_trivialOn_normOne {χ : HeckeCharacter F}
    (hnt : ¬ ∀ c ∈ IdeleClassGroup.normOne F, χ c = 1) :
    Differentiable ℂ (finiteHeckeL χ) :=
  fun s ↦ (differentiable_completedHeckeL_of_not_trivialOn_normOne hnt s).mul
    ((differentiable_inv_gammaFactorF χ).comp
      (differentiable_id.add (differentiable_const _)) s)

/-- Nonvanishing of `finiteHeckeL χ` on `Re s ≥ 1 - χ.shift` away from a pole at `1 + z₀`. -/
theorem finiteHeckeL_ne_zero_of_one_le_re {χ : HeckeCharacter F}
    {s : ℂ} (hs : 1 - χ.shift ≤ s.re)
    (hnpole : ∀ z₀ : ℂ, χ = HeckeCharacter.normPow F (-z₀) → s ≠ 1 + z₀) :
    finiteHeckeL χ s ≠ 0 := by
  rw [finiteHeckeL]
  have hs_pos : 0 < (s + (χ.shift : ℂ)).re := by
    simpa [Complex.add_re] using show 0 < s.re + χ.shift by linarith
  exact mul_ne_zero (completedHeckeL_ne_zero_of_one_le_re hs hnpole)
    (inv_ne_zero (gammaFactorF_ne_zero_of_re_pos χ hs_pos))

/-- Any zero of `finiteHeckeL χ` in the open half-plane `Re s > -χ.shift` lies in the shifted
critical strip `-χ.shift < Re s < 1 - χ.shift`. -/
theorem finiteHeckeL_zero_in_critical_strip {χ : HeckeCharacter F}
    {s : ℂ} (hpos : -χ.shift < s.re)
    (hnpole : ∀ z₀ : ℂ, χ = HeckeCharacter.normPow F (-z₀) → s ≠ 1 + z₀)
    (hz : finiteHeckeL χ s = 0) :
    -χ.shift < s.re ∧ s.re < 1 - χ.shift := by
  rw [finiteHeckeL, mul_eq_zero, inv_eq_zero] at hz
  have hpos' : 0 < (s + (χ.shift : ℂ)).re := by
    simpa [Complex.add_re] using show 0 < s.re + χ.shift by linarith
  exact completedHeckeL_zero_in_critical_strip hpos hnpole
    (hz.resolve_right (gammaFactorF_ne_zero_of_re_pos χ hpos'))

/-- The asymmetric functional-equation factor
`W(s, χ) = ε(s, χ)⁻¹ · Γ_F(1 - s, χ⁻¹) / Γ_F(s, χ)` relating `L(s, χ)` to `L(1 - s, χ⁻¹)`. -/
def heckeFuncEqFactor (χ : HeckeCharacter F) (s : ℂ) : ℂ :=
  (heckeEpsilonFactor χ s)⁻¹ *
    (gammaFactorF χ⁻¹ (1 - s - (χ.shift : ℂ)) / gammaFactorF χ (s + (χ.shift : ℂ)))

/-- Definitional expansion of `heckeFuncEqFactor`. -/
theorem heckeFuncEqFactor_def (χ : HeckeCharacter F) (s : ℂ) :
    heckeFuncEqFactor χ s =
      (heckeEpsilonFactor χ s)⁻¹ *
        (gammaFactorF χ⁻¹ (1 - s - (χ.shift : ℂ)) / gammaFactorF χ (s + (χ.shift : ℂ))) := by
  rfl

/-- Reduction of `heckeFuncEqFactor χ s` to the unitary part `χ.unitaryPart` evaluated at
`s + χ.shift`. -/
theorem heckeFuncEqFactor_unitaryPart (χ : HeckeCharacter F) (s : ℂ) :
    heckeFuncEqFactor χ s = heckeFuncEqFactor χ.unitaryPart (s + (χ.shift : ℂ)) := by
  rw [heckeFuncEqFactor, heckeFuncEqFactor, heckeEpsilonFactor_unitaryPart,
    HeckeCharacter.shift_unitaryPart, Complex.ofReal_zero, sub_zero, add_zero,
    ← gammaFactorF_unitaryPart χ⁻¹, HeckeCharacter.unitaryPart_inv, ← gammaFactorF_unitaryPart χ]
  congr 2
  ring

/-- Twisting any Hecke character `χ` by an arbitrary complex norm power `‖·‖ ^ w` shifts the
argument of `heckeFuncEqFactor` by `w`. -/
theorem heckeFuncEqFactor_mul_normPow (χ : HeckeCharacter F) (w s : ℂ) :
    heckeFuncEqFactor (χ * HeckeCharacter.normPow F w) s = heckeFuncEqFactor χ (s + w) := by
  rw [heckeFuncEqFactor, heckeFuncEqFactor, heckeEpsilonFactor_mul_normPow,
    HeckeCharacter.shift_mul, HeckeCharacter.shift_normPow, mul_inv,
    ← HeckeCharacter.normPow_neg, gammaFactorF_mul_normPow, gammaFactorF_mul_normPow]
  have h1 : 1 - s - ((χ.shift + w.re : ℝ) : ℂ) + Complex.I * (-w).im =
      1 - (s + w) - (χ.shift : ℂ) := by
    apply Complex.ext <;> simp <;> ring
  have h2 : s + ((χ.shift + w.re : ℝ) : ℂ) + Complex.I * w.im =
      s + w + (χ.shift : ℂ) := by
    apply Complex.ext <;> simp; ring
  rw [h1, h2]

/-- The asymmetric functional-equation factor `heckeFuncEqFactor χ` is meromorphic on `ℂ`. -/
theorem meromorphic_heckeFuncEqFactor (χ : HeckeCharacter F) :
    Meromorphic (heckeFuncEqFactor χ) := by
  intro s
  have heps : MeromorphicAt (fun z : ℂ ↦ (heckeEpsilonFactor χ z)⁻¹) s :=
    ((differentiable_heckeEpsilonFactor χ).analyticAt s).meromorphicAt.inv
  have hnum : MeromorphicAt (fun z : ℂ ↦ gammaFactorF χ⁻¹ (1 - z - (χ.shift : ℂ))) s :=
    (meromorphic_gammaFactorF χ⁻¹ (1 - s - (χ.shift : ℂ))).comp_analyticAt
      (f := fun z : ℂ ↦ gammaFactorF χ⁻¹ z) (g := fun z : ℂ ↦ 1 - z - (χ.shift : ℂ))
      ((analyticAt_const.sub analyticAt_id).sub analyticAt_const)
  have hden : MeromorphicAt (fun z : ℂ ↦ (gammaFactorF χ (z + (χ.shift : ℂ)))⁻¹) s :=
    (((differentiable_inv_gammaFactorF χ).comp
      (differentiable_id.add (differentiable_const _))).analyticAt s).meromorphicAt
  change MeromorphicAt (fun z : ℂ ↦
      (heckeEpsilonFactor χ z)⁻¹ *
        (gammaFactorF χ⁻¹ (1 - z - (χ.shift : ℂ)) * (gammaFactorF χ (z + (χ.shift : ℂ)))⁻¹)) s
  exact heps.mul (hnum.mul hden)

/-- Pointwise functional equation for the finite Hecke `L`-function away from poles of
`Γ_F(1 - s, χ⁻¹)`: `L(s, χ) = W(s, χ) L(1 - s, χ⁻¹)`. -/
theorem finiteHeckeL_functional_equation (χ : HeckeCharacter F)
    {s : ℂ} (hγ : gammaFactorF χ⁻¹ (1 - s - (χ.shift : ℂ)) ≠ 0) :
    finiteHeckeL χ s = heckeFuncEqFactor χ s * finiteHeckeL χ⁻¹ (1 - s) := by
  rw [finiteHeckeL, finiteHeckeL, heckeFuncEqFactor, completedHeckeL_functional_equation χ s,
    HeckeCharacter.shift_inv]
  have heps_ne : heckeEpsilonFactor χ s ≠ 0 := heckeEpsilonFactor_ne_zero χ s
  have h1 : 1 - s + ((-χ.shift : ℝ) : ℂ) = 1 - s - (χ.shift : ℂ) := by push_cast; ring
  rw [h1]
  calc completedHeckeL χ s * (gammaFactorF χ (s + (χ.shift : ℂ)))⁻¹
      = ((heckeEpsilonFactor χ s)⁻¹ * (heckeEpsilonFactor χ s * completedHeckeL χ s)) *
          (gammaFactorF χ⁻¹ (1 - s - (χ.shift : ℂ)) *
            (gammaFactorF χ⁻¹ (1 - s - (χ.shift : ℂ)))⁻¹) *
          (gammaFactorF χ (s + (χ.shift : ℂ)))⁻¹ := by
          rw [← mul_assoc (heckeEpsilonFactor χ s)⁻¹, inv_mul_cancel₀ heps_ne, one_mul,
            mul_inv_cancel₀ hγ, mul_one]
    _ = (heckeEpsilonFactor χ s)⁻¹ *
          (gammaFactorF χ⁻¹ (1 - s - (χ.shift : ℂ)) / gammaFactorF χ (s + (χ.shift : ℂ))) *
          (heckeEpsilonFactor χ s * completedHeckeL χ s *
            (gammaFactorF χ⁻¹ (1 - s - (χ.shift : ℂ)))⁻¹) := by
          rw [div_eq_mul_inv]; ring

/-- Functional equation of `finiteHeckeL χ` on a punctured neighborhood of every point `s : ℂ`. -/
theorem finiteHeckeL_functional_equation_eventuallyEq (χ : HeckeCharacter F) (s : ℂ) :
    finiteHeckeL χ =ᶠ[𝓝[≠] s] fun z ↦ heckeFuncEqFactor χ z * finiteHeckeL χ⁻¹ (1 - z) := by
  set g : ℂ → ℂ := fun z ↦ (gammaFactorF χ⁻¹ (1 - z - (χ.shift : ℂ)))⁻¹
  have hg_diff : Differentiable ℂ g := (differentiable_inv_gammaFactorF χ⁻¹).comp
    (((differentiable_const (1 : ℂ)).sub differentiable_id).sub (differentiable_const _))
  have hg_an : AnalyticOnNhd ℂ g Set.univ := fun z _ ↦ hg_diff.analyticAt z
  have hg_ne0 : g (-(χ.shift : ℂ)) ≠ 0 := by
    dsimp only [g]
    exact inv_ne_zero (gammaFactorF_ne_zero_of_re_pos χ⁻¹ (by simp))
  have hev_ne : ∀ᶠ z in 𝓝[≠] s, g z ≠ 0 := by
    rcases (hg_an s (Set.mem_univ s)).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · have hall := hg_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        isConnected_univ.isPreconnected (Set.mem_univ s) hzero (Set.mem_univ (-(χ.shift : ℂ)))
      exact absurd hall hg_ne0
    · exact hne
  filter_upwards [hev_ne] with z hz
  exact finiteHeckeL_functional_equation χ fun h0 ↦ by apply hz; simp [g, h0]

private theorem norm_heckeFuncEqFactor_vertical_le_unitary {χ : HeckeCharacter F}
    (hχ : χ.shift = 0) {α β : ℝ} (hαβ : α ≤ β) :
    ∃ C > (0 : ℝ), ∃ T₀ ≥ (2 : ℝ), ∀ s : ℂ, α ≤ s.re → s.re ≤ β → T₀ ≤ |s.im| →
      ‖heckeFuncEqFactor χ s‖ ≤ C * |s.im| ^ ((Module.finrank ℚ F : ℝ) * (1 / 2 - s.re)) := by
  let τR : {w : InfinitePlace F // w.IsReal} → ℝ := fun w ↦ (χ.infinityType.realExponent w).im
  let cR : {w : InfinitePlace F // w.IsReal} → ℝ :=
    fun w ↦ ((χ.infinityType.realParity w).val : ℝ)
  let τC : {w : InfinitePlace F // w.IsComplex} → ℝ :=
    fun w ↦ (χ.infinityType.complexExponent w).im / 2
  let cC : {w : InfinitePlace F // w.IsComplex} → ℝ :=
    fun w ↦ ((χ.infinityType.complexAngularFrequency w).natAbs : ℝ) / 2
  obtain ⟨Cγ, hCγ_pos, T₀, hT₀, hγ⟩ := norm_archGammaProd_ratio_vertical_le τR cR τC cC hαβ
  have hN_pos : (0 : ℝ) < (heckeAnalyticConductorNorm χ : ℝ) :=
    Nat.cast_pos.mpr (heckeAnalyticConductorNorm_pos χ)
  have hN_ge1 : (1 : ℝ) ≤ (heckeAnalyticConductorNorm χ : ℝ) := by
    exact_mod_cast heckeAnalyticConductorNorm_pos χ
  let Kε : ℝ := (heckeAnalyticConductorNorm χ : ℝ) ^ (1 / 2 - α)
  have hKε_pos : 0 < Kε := Real.rpow_pos_of_pos hN_pos _
  refine ⟨Kε * Cγ, mul_pos hKε_pos hCγ_pos, T₀, hT₀, fun s hαs hsβ hTs ↦ ?_⟩
  have hreal_eq (w : {w : InfinitePlace F // w.IsReal}) :
      localArchLFactorReal χ w s = Complex.Gammaℝ (s + Complex.I * τR w + cR w) := by
    rw [localArchLFactorReal_def]; rfl
  have hreal_inv_eq (w : {w : InfinitePlace F // w.IsReal}) :
      localArchLFactorReal χ⁻¹ w (1 - s) =
        Complex.Gammaℝ (1 - s - Complex.I * τR w + cR w) := by
    rw [localArchLFactorReal_def]
    have him : (χ⁻¹.infinityType.realExponent w).im = -τR w := by
      simp [τR, HeckeCharacter.infinityType_inv]
    have hpar : χ⁻¹.infinityType.realParity w = χ.infinityType.realParity w := by
      rw [HeckeCharacter.infinityType_inv]
      exact CharTwo.neg_eq _
    rw [him, hpar]; dsimp only [cR]; congr 1; push_cast; ring
  have hcomplex_eq (w : {w : InfinitePlace F // w.IsComplex}) :
      localArchLFactorComplex χ w s =
        (2 * Real.pi : ℂ) ^ (-(s + Complex.I * τC w + cC w)) *
          Complex.Gamma (s + Complex.I * τC w + cC w) := by
    rw [localArchLFactorComplex_def]; dsimp only [τC, cC]; push_cast; rfl
  have hcomplex_inv_eq (w : {w : InfinitePlace F // w.IsComplex}) :
      localArchLFactorComplex χ⁻¹ w (1 - s) =
        (2 * Real.pi : ℂ) ^ (-(1 - s - Complex.I * τC w + cC w)) *
          Complex.Gamma (1 - s - Complex.I * τC w + cC w) := by
    rw [localArchLFactorComplex_def]
    have him : (χ⁻¹.infinityType.complexExponent w).im = -(2 * τC w) := by
      dsimp only [τC]; simp [HeckeCharacter.infinityType_inv]; ring
    have hfreq : (χ⁻¹.infinityType.complexAngularFrequency w).natAbs =
        (χ.infinityType.complexAngularFrequency w).natAbs := by
      simp [HeckeCharacter.infinityType_inv]
    rw [him, hfreq]; dsimp only [cC]; congr 3 <;> (push_cast; ring)
  have hratio_eq : gammaFactorF χ⁻¹ (1 - s) / gammaFactorF χ s =
      ((∏ w : {w : InfinitePlace F // w.IsReal},
          Complex.Gammaℝ (1 - s - Complex.I * τR w + cR w)) *
        (∏ w : {w : InfinitePlace F // w.IsComplex},
          (2 * Real.pi : ℂ) ^ (-(1 - s - Complex.I * τC w + cC w)) *
            Complex.Gamma (1 - s - Complex.I * τC w + cC w))) /
      ((∏ w : {w : InfinitePlace F // w.IsReal},
          Complex.Gammaℝ (s + Complex.I * τR w + cR w)) *
        (∏ w : {w : InfinitePlace F // w.IsComplex},
          (2 * Real.pi : ℂ) ^ (-(s + Complex.I * τC w + cC w)) *
            Complex.Gamma (s + Complex.I * τC w + cC w))) := by
    rw [gammaFactorF_def, gammaFactorF_def]
    simp_rw [hreal_eq, hreal_inv_eq, hcomplex_eq, hcomplex_inv_eq]
  have hε_bound : ‖(heckeEpsilonFactor χ s)⁻¹‖ ≤ Kε := by
    rw [norm_inv, norm_heckeEpsilonFactor, hχ, add_zero, ← Real.rpow_neg hN_pos.le, neg_sub]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  have hγ_s := hγ s hαs hsβ hTs
  rw [← hratio_eq, card_add_two_mul_card_eq_rank F] at hγ_s
  rw [heckeFuncEqFactor, hχ, Complex.ofReal_zero, sub_zero, add_zero, norm_mul]
  calc ‖(heckeEpsilonFactor χ s)⁻¹‖ * ‖gammaFactorF χ⁻¹ (1 - s) / gammaFactorF χ s‖
      ≤ Kε * (Cγ * |s.im| ^ ((Module.finrank ℚ F : ℝ) * (1 / 2 - s.re))) :=
        mul_le_mul hε_bound hγ_s (norm_nonneg _) hKε_pos.le
    _ = Kε * Cγ * |s.im| ^ ((Module.finrank ℚ F : ℝ) * (1 / 2 - s.re)) := by ring

/-- **Stirling vertical-strip estimate** for the asymmetric functional-equation factor `W(s, χ)`:
on any vertical strip `α ≤ Re s ≤ β` with `|Im s| ≥ T₀`,
`‖heckeFuncEqFactor χ s‖ ≤ C * |Im s| ^ ([F : ℚ] * (1 / 2 - (Re s + χ.shift)))`. -/
theorem norm_heckeFuncEqFactor_vertical_le (χ : HeckeCharacter F) {α β : ℝ} (hαβ : α ≤ β) :
    ∃ C > (0 : ℝ), ∃ T₀ ≥ (2 : ℝ), ∀ s : ℂ, α ≤ s.re → s.re ≤ β → T₀ ≤ |s.im| →
      ‖heckeFuncEqFactor χ s‖ ≤
        C * |s.im| ^ ((Module.finrank ℚ F : ℝ) * (1 / 2 - (s.re + χ.shift))) := by
  obtain ⟨C, hC, T₀, hT₀, hbound⟩ := norm_heckeFuncEqFactor_vertical_le_unitary
    (HeckeCharacter.shift_unitaryPart χ) (show α + χ.shift ≤ β + χ.shift by linarith)
  refine ⟨C, hC, T₀, hT₀, fun s hαs hsβ hTs ↦ ?_⟩
  rw [heckeFuncEqFactor_unitaryPart]
  have h := hbound (s + (χ.shift : ℂ)) (by simpa [Complex.add_re] using by linarith)
    (by simpa [Complex.add_re] using by linarith) (by simpa [Complex.add_im] using hTs)
  simpa [Complex.add_re, Complex.add_im] using h

/-! ### 5. Concrete non-vacuity witnesses over `ℚ` -/

/-- Exact evaluation of the norm-one idele class group volume of `ℚ`:
`ideleClassNormOneVol ℚ = 1`. -/
theorem ideleClassNormOneVol_rat : ideleClassNormOneVol ℚ = 1 := by
  have hr1 : nrRealPlaces ℚ = 1 := by
    rw [← IsTotallyReal.finrank ℚ, Module.finrank_self]
  have hw2 : Units.torsionOrder ℚ = 2 :=
    Units.torsionOrder_eq_two_of_odd_finrank (by rw [Module.finrank_self]; exact odd_one)
  rw [ideleClassNormOneVol_def, hr1, Units.regulator_rat_eq_one, Rat.classNumber_eq, hw2]
  norm_num

/-- For the trivial Hecke character of `ℚ`, the global epsilon factor is identically `1`. -/
theorem heckeEpsilonFactor_rat_one (s : ℂ) :
    heckeEpsilonFactor (1 : HeckeCharacter ℚ) s = 1 := by
  rw [heckeEpsilonFactor_one, NumberField.discr_rat]
  simp

/-- For `Re s > 1`, `finiteHeckeL (1 : HeckeCharacter ℚ) s` equals `riemannZeta s`. -/
theorem finiteHeckeL_rat_one_eq_riemannZeta_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    finiteHeckeL (1 : HeckeCharacter ℚ) s = riemannZeta s := by
  rw [finiteHeckeL_eq_on_re_gt_one HeckeCharacter.shift_one hs,
    finiteHeckeLSeries_one_eq_dedekindZeta s, dedekindZeta_eq_LSeries_dedekindZetaCoeff,
    ← LSeries_one_eq_riemannZeta hs]
  exact LSeries_congr (fun {n} _ ↦ by simp) s

/-- For `Re s > 1`, `completedHeckeL (1 : HeckeCharacter ℚ) s` equals `completedRiemannZeta s`. -/
theorem completedHeckeL_rat_one_eq_completedRiemannZeta_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    completedHeckeL (1 : HeckeCharacter ℚ) s = completedRiemannZeta s := by
  have hs0 : s ≠ 0 := fun h ↦ by norm_num [h] at hs
  have hgam : gammaFactorF (1 : HeckeCharacter ℚ) s = Complex.Gammaℝ s := by
    have hr1 : nrRealPlaces ℚ = 1 := by
      rw [← IsTotallyReal.finrank ℚ, Module.finrank_self]
    rw [gammaFactorF_one, hr1, IsTotallyReal.nrComplexPlaces_eq_zero ℚ, pow_one, pow_zero, mul_one]
  have hcongr : LSeries (fun n : ℕ ↦ (dedekindZetaCoeff ℚ n : ℂ)) s = LSeries 1 s :=
    LSeries_congr (fun {n} _ ↦ by simp) s
  rw [completedHeckeL_eq_on_re_gt_one HeckeCharacter.shift_one hs, hgam,
    finiteHeckeLSeries_one_eq_dedekindZeta s, dedekindZeta_eq_LSeries_dedekindZetaCoeff,
    hcongr, LSeries_one_eq_riemannZeta hs, riemannZeta_def_of_ne_zero hs0,
    mul_div_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos (zero_lt_one.trans hs))]

/-- Away from the poles `0` and `1`, `completedHeckeL (1 : HeckeCharacter ℚ)` agrees globally with
Mathlib's `completedRiemannZeta`. -/
theorem completedHeckeL_rat_one_eq_completedRiemannZeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    completedHeckeL (1 : HeckeCharacter ℚ) s = completedRiemannZeta s := by
  have hfin : ({0, 1} : Set ℂ).Finite := (Set.finite_singleton _).insert _
  set U : Set ℂ := ({0, 1} : Set ℂ)ᶜ
  have hUc : IsPreconnected U := (Set.Countable.isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num) hfin.countable).isPreconnected
  have hL : AnalyticOnNhd ℂ (completedHeckeL (1 : HeckeCharacter ℚ)) U := fun z hz ↦ by
    simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    exact analyticAt_completedHeckeL_one hz.1 hz.2
  have hR : AnalyticOnNhd ℂ completedRiemannZeta U := fun z hz ↦ by
    simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    exact TauCeti.analyticAt_completedRiemannZeta hz.1 hz.2
  have h2_mem : (2 : ℂ) ∈ U := by
    simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor <;> norm_num
  have hev : completedHeckeL (1 : HeckeCharacter ℚ) =ᶠ[𝓝 (2 : ℂ)] completedRiemannZeta := by
    filter_upwards [(isOpen_lt (continuous_const : Continuous fun _ : ℂ ↦ (1 : ℝ))
      Complex.continuous_re).mem_nhds (by norm_num)] with z hz
    exact completedHeckeL_rat_one_eq_completedRiemannZeta_of_one_lt_re hz
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR hUc h2_mem hev (by
    simpa [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using
      ⟨hs0, hs1⟩)

/-- Concrete non-trivial witness over `ℚ`: the odd primitive quadratic Dirichlet character
modulo `4` induces a unitary Hecke character nontrivial on `C_ℚ¹` whose completed `L`-function is
entire. -/
theorem exists_nontrivialOn_normOne_entire_completedHeckeL :
    ∃ χ : HeckeCharacter ℚ,
      χ.shift = 0 ∧ (¬ ∀ c ∈ IdeleClassGroup.normOne ℚ, χ c = 1) ∧
        Differentiable ℂ (completedHeckeL χ) := by
  let ψ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  let χ : HeckeCharacter ℚ := HeckeCharacter.ofDirichletCharacter 4 four_ne_zero ψ
  have hχ : χ.shift = 0 :=
    HeckeCharacter.shift_eq_zero_of_isOfFinOrder
      (HeckeCharacter.isFiniteOrder_ofDirichletCharacter ψ)
  have hodd : ψ.Odd := by
    have hneg : ZMod.χ₄ ((-1 : ℤ) : ZMod 4) = -1 := ZMod.χ₄_int_three_mod_four (by decide)
    rw [Int.cast_neg, Int.cast_one] at hneg
    simp [DirichletCharacter.Odd, ψ, hneg]
  have hnt : ¬ ∀ c ∈ IdeleClassGroup.normOne ℚ, χ c = 1 := by
    intro htriv
    obtain ⟨t₀, ht₀, -⟩ := existsUnique_real_of_trivialOn_normOne hχ htriv
    let w₀ : {w : InfinitePlace ℚ // w.IsReal} := ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
    have hp := congrArg (fun φ : HeckeCharacter ℚ ↦ φ.infinityType.realParity w₀) ht₀
    simp only [HeckeCharacter.infinityType_normPow, Pi.zero_apply] at hp
    have hev := (HeckeCharacter.realParity_infinityType_ofDirichletCharacter_eq_zero_iff
      (hn := four_ne_zero) ψ w₀).mp hp
    exact DirichletCharacter.Odd.not_even ψ hodd hev
  exact ⟨χ, hχ, hnt, differentiable_completedHeckeL_of_not_trivialOn_normOne hnt⟩

-- Non-unitary complex twist check over `ℚ`.
example (s : ℂ) (hs0 : s + 2 ≠ 0) (hs1 : s + 2 ≠ 1) :
    completedHeckeL (HeckeCharacter.normPow ℚ (2 : ℂ)) s = completedRiemannZeta (s + 2) ∧
      ‖heckeEpsilonFactor (HeckeCharacter.normPow ℚ (2 : ℂ)) s‖ =
        (heckeAnalyticConductorNorm (HeckeCharacter.normPow ℚ (2 : ℂ)) : ℝ) ^
          (s.re + 2 - 1 / 2) := by
  refine ⟨?_, ?_⟩
  · have h1 : HeckeCharacter.normPow ℚ (2 : ℂ) =
        (1 : HeckeCharacter ℚ) * HeckeCharacter.normPow ℚ (2 : ℂ) := (one_mul _).symm
    rw [h1, completedHeckeL_mul_normPow,
      completedHeckeL_rat_one_eq_completedRiemannZeta hs0 hs1]
  · simpa [HeckeCharacter.shift_normPow] using
      norm_heckeEpsilonFactor (HeckeCharacter.normPow ℚ (2 : ℂ)) s

end PaperLib.IdelicZeta
