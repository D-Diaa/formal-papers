/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckeWeight
public import PaperLib.NumberTheory.LocalField.TateIntegral
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Shift
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.Topology.Algebra.IsOpenUnits
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Unramified Local Zeta Integrals and Hecke Local Euler Factors

For a number field $K$, a finite place $v$ of $K$, and a Hecke character $\chi$ of $K$, this module
identifies the local component of the idele class norm with the normalized local absolute value on
$K_v^\times$, evaluates unramified finite components on valuation shells, constructs the space of
locally constant compactly supported functions (`LocalSchwartzBruhat`), computes the unramified
local zeta integral of the spherical function as the Hecke local Euler factor
`(1 - \chi_{\mathrm{unit}}(v) N(v)^{-\sigma})^{-1}`, and links these factors to the convergent
Euler product of the Hecke $L$-series for $\sigma > 1$.

## Main declarations

* `coe_ideleClassNorm_ofAdicCompletion_eq_normalizedAbsoluteValue`,
  `finiteComponent_normPow_apply`,
  `finiteComponent_eq_zpow_toAdd_of_conductorExponent_eq_zero`,
  `norm_finiteComponent_apply_eq_rpow_shift`,
  `norm_finiteComponent_uniformizer`,
  `finiteComponent_uniformizer_eq_heckeWeight_div`: local norm and shell evaluation of Hecke
  character finite components.
* `heckeLocalEulerFactor`, `heckeLocalEulerFactor_def`,
  `heckeLocalEulerFactor_eq_inv_one_sub_uniformizer`,
  `heckeLocalEulerFactor_normPow`, `heckeLocalEulerFactor_mul_normPow`,
  `heckeLocalEulerFactor_ne_zero_of_shift_pos`: Hecke local Euler factors.
* `integrableOn_finiteComponent_integralUnitsLocus_iff`,
  `setIntegral_finiteComponent_integralUnitsLocus`: convergence criterion and closed-form
  evaluation of the unramified local zeta integral over the integral multiplicative locus.
* `LocalSchwartzBruhat`, `LocalSchwartzBruhat.spherical`, `localZetaIntegral`,
  `localZetaIntegral_spherical`, `integrable_spherical_mul_finiteComponent_iff`,
  `localZetaIntegral_add`, `localZetaIntegral_smul`: local Schwartz--Bruhat functions and local
  zeta integrals.
* `hasProd_heckeLocalEulerFactor_of_one_lt_shift`,
  `hasProd_heckeLocalEulerFactor_away_of_one_lt_shift`: convergent Euler products for $\sigma > 1$.
* `localZetaIntegral_spherical_rat_normPow_one`,
  `not_integrable_spherical_mul_finiteComponent_rat_normPow_zero`: concrete witnesses on
  $\mathbb{Q}$.
-/

public noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory NumberField
  Set TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter Topology
  ValuativeRel
open scoped ENNReal NNRat NNReal NumberField WithZero

namespace IdelicZeta

section LocalNormAndCharacters

variable {K : Type*} [Field K] [NumberField K]

/-- On an idele class concentrated at a finite place $v$, the idele class norm equals the
normalized local absolute value of the local unit in $K_v^\times$. -/
theorem coe_ideleClassNorm_ofAdicCompletion_eq_normalizedAbsoluteValue
    (v : HeightOneSpectrum (𝓞 K)) (u : (v.adicCompletion K)ˣ) :
    ((TauCeti.GlobalNumberFields.ideleClassNorm
        (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u) : ℝ≥0) : ℝ) =
      (TauCeti.normalizedAbsoluteValue (v.adicCompletion K) u : ℝ) := by
  have hval : (TauCeti.normalizedValuation (v.adicCompletion K) u).toAdd =
      -WithZero.log (Valued.v (u : v.adicCompletion K)) := by
    have hcoe : (TauCeti.normalizedValuation (v.adicCompletion K) u : ℤᵐ⁰) =
        (Valued.v (u : v.adicCompletion K))⁻¹ := by
      rw [← TauCeti.normalizedValuationWithZero_coe,
        HeightOneSpectrum.normalizedValuationWithZero_adicCompletion]
    have hlog := congrArg WithZero.log hcoe
    rw [WithZero.log_inv] at hlog
    exact hlog
  rw [IdeleClassGroup.ofAdicCompletion_apply, ideleClassNorm_mk,
    coe_ideleNorm_ofAdicCompletion, FinitePlace.norm_adicCompletion_eq_absNorm_zpow v u.ne_zero,
    TauCeti.normalizedAbsoluteValue_coe, NNRat.cast_zpow, NNRat.cast_natCast,
    HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm, hval, neg_neg]

/-- The finite component at $v$ of the norm character $\lVert\cdot\rVert^s$ evaluates on
$u \in K_v^\times$ as $\lvert u \rvert_v^s$. -/
theorem finiteComponent_normPow_apply (s : ℂ) (v : HeightOneSpectrum (𝓞 K))
    (u : (v.adicCompletion K)ˣ) :
    ((HeckeCharacter.normPow K s).finiteComponent v u : ℂ) =
      ((TauCeti.normalizedAbsoluteValue (v.adicCompletion K) u : ℝ) : ℂ) ^ s := by
  rw [HeckeCharacter.finiteComponent_apply, HeckeCharacter.normPow_apply,
    coe_ideleClassNorm_ofAdicCompletion_eq_normalizedAbsoluteValue]

/-- An unramified finite component $\chi_v$ depends only on the normalized valuation: for any
uniformizer $\varpi \in K_v^\times$ and $u \in K_v^\times$,
$\chi_v(u) = \chi_v(\varpi)^{v_K(u)}$. -/
theorem finiteComponent_eq_zpow_toAdd_of_conductorExponent_eq_zero {χ : HeckeCharacter K}
    {v : HeightOneSpectrum (𝓞 K)} (hχv : χ.conductorExponent v = 0)
    {ϖ : (v.adicCompletion K)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion K) ϖ)
    (u : (v.adicCompletion K)ˣ) :
    (χ.finiteComponent v u : ℂ) =
      (χ.finiteComponent v ϖ : ℂ) ^ (TauCeti.normalizedValuation (v.adicCompletion K) u).toAdd := by
  have hϖ' : TauCeti.normalizedValuation (v.adicCompletion K) ϖ = Multiplicative.ofAdd 1 :=
    (TauCeti.isUniformizer_def ϖ).mp hϖ
  let n : ℤ := (TauCeti.normalizedValuation (v.adicCompletion K) u).toAdd
  have hunit : u * ϖ ^ (-n) ∈ TauCeti.unitFiltration (v.adicCompletion K) 0 :=
    TauCeti.mul_zpow_neg_mem_unitFiltration_zero hϖ' u
  have htriv : χ.finiteComponent v (u * ϖ ^ (-n)) = 1 :=
    (χ.conductorExponent_eq_zero_iff v).mp hχv _ hunit
  have hu : u = (u * ϖ ^ (-n)) * ϖ ^ n := by group
  calc
    (χ.finiteComponent v u : ℂ)
        = (χ.finiteComponent v ((u * ϖ ^ (-n)) * ϖ ^ n) : ℂ) := by rw [← hu]
    _ = ((χ.finiteComponent v (u * ϖ ^ (-n)) * χ.finiteComponent v (ϖ ^ n) : ℂˣ) : ℂ) := by
          rw [map_mul]
    _ = ((χ.finiteComponent v (ϖ ^ n) : ℂˣ) : ℂ) := by rw [htriv, one_mul]
    _ = (χ.finiteComponent v ϖ : ℂ) ^ n := by rw [map_zpow, Units.val_zpow_eq_zpow_val]

/-- The modulus of the finite component $\chi_v(u)$ equals $\lvert u \rvert_v^{\sigma}$, where
$\sigma = \chi.\mathrm{shift}$. -/
theorem norm_finiteComponent_apply_eq_rpow_shift (χ : HeckeCharacter K)
    (v : HeightOneSpectrum (𝓞 K)) (u : (v.adicCompletion K)ˣ) :
    ‖(χ.finiteComponent v u : ℂ)‖ =
      (TauCeti.normalizedAbsoluteValue (v.adicCompletion K) u : ℝ) ^ χ.shift := by
  rw [HeckeCharacter.finiteComponent_apply, HeckeCharacter.norm_apply_eq_rpow_shift,
    coe_ideleClassNorm_ofAdicCompletion_eq_normalizedAbsoluteValue]

private lemma normalizedAbsoluteValue_uniformizer (v : HeightOneSpectrum (𝓞 K))
    {ϖ : (v.adicCompletion K)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion K) ϖ) :
    (TauCeti.normalizedAbsoluteValue (v.adicCompletion K) ϖ : ℝ) =
      (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
  have hϖ' : TauCeti.normalizedValuation (v.adicCompletion K) ϖ = Multiplicative.ofAdd 1 :=
    (TauCeti.isUniformizer_def ϖ).mp hϖ
  rw [TauCeti.normalizedAbsoluteValue_coe, hϖ', toAdd_ofAdd, zpow_neg_one, NNRat.cast_inv,
    NNRat.cast_natCast, HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm]

/-- The modulus of the finite component $\chi_v$ at a uniformizer $\varpi \in K_v^\times$ equals
$N(v)^{-\chi.\mathrm{shift}}$. -/
theorem norm_finiteComponent_uniformizer (χ : HeckeCharacter K)
    (v : HeightOneSpectrum (𝓞 K)) {ϖ : (v.adicCompletion K)ˣ}
    (hϖ : TauCeti.IsUniformizer (v.adicCompletion K) ϖ) :
    ‖(χ.finiteComponent v ϖ : ℂ)‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-χ.shift) := by
  rw [norm_finiteComponent_apply_eq_rpow_shift, normalizedAbsoluteValue_uniformizer v hϖ,
    Real.inv_rpow (Nat.cast_nonneg _), ← Real.rpow_neg (Nat.cast_nonneg _)]

/-- At an unramified finite place $v$ and uniformizer $\varpi \in K_v^\times$, the value
$\chi_v(\varpi)$ equals $\chi_{\mathrm{unit}}(v) / N(v)^{\chi.\mathrm{shift}}$. -/
theorem finiteComponent_uniformizer_eq_heckeWeight_div (χ : HeckeCharacter K)
    {v : HeightOneSpectrum (𝓞 K)} (hχv : χ.conductorExponent v = 0)
    {ϖ : (v.adicCompletion K)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion K) ϖ) :
    (χ.finiteComponent v ϖ : ℂ) =
      TauCeti.LFunctions.heckeMultiplicativeWeight χ.unitaryPart v.asIdeal /
        (Ideal.absNorm v.asIdeal : ℂ) ^ (χ.shift : ℂ) := by
  have hndvd : ¬ v.asIdeal ∣ χ.unitaryPart.finiteConductor := by
    rw [HeckeCharacter.unitaryPart_def, TauCeti.LFunctions.finiteConductor_mul_normPow,
      HeckeCharacter.dvd_finiteConductor_iff, not_not]
    exact hχv
  have hϖval : Valued.v (ϖ : v.adicCompletion K) = WithZero.exp (-1) :=
    v.isUniformizer_iff_valued_eq_exp_neg_one.mp hϖ
  have hwt : TauCeti.LFunctions.heckeMultiplicativeWeight χ.unitaryPart v.asIdeal =
      (χ.unitaryPart.finiteComponent v ϖ : ℂ) :=
    TauCeti.LFunctions.heckeMultiplicativeWeight_apply_prime χ.unitaryPart hndvd ϖ hϖval
  have hdecomp : χ = χ.unitaryPart * HeckeCharacter.normPow K (χ.shift : ℂ) :=
    (HeckeCharacter.unitaryPart_mul_normPow_shift χ).symm
  calc
    (χ.finiteComponent v ϖ : ℂ)
        = ((χ.unitaryPart * HeckeCharacter.normPow K (χ.shift : ℂ)).finiteComponent v ϖ : ℂ) := by
            rw [← hdecomp]
    _ = (χ.unitaryPart.finiteComponent v ϖ : ℂ) *
          ((HeckeCharacter.normPow K (χ.shift : ℂ)).finiteComponent v ϖ : ℂ) := by
            rw [HeckeCharacter.finiteComponent_mul, ContinuousMonoidHom.mul_apply, Units.val_mul]
    _ = TauCeti.LFunctions.heckeMultiplicativeWeight χ.unitaryPart v.asIdeal *
          (((Ideal.absNorm v.asIdeal : ℝ)⁻¹ : ℝ) : ℂ) ^ (χ.shift : ℂ) := by
            rw [hwt, finiteComponent_normPow_apply, normalizedAbsoluteValue_uniformizer v hϖ]
    _ = TauCeti.LFunctions.heckeMultiplicativeWeight χ.unitaryPart v.asIdeal /
          (Ideal.absNorm v.asIdeal : ℂ) ^ (χ.shift : ℂ) := by
            rw [Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg (Nat.cast_nonneg _),
              Complex.ofReal_natCast, div_eq_mul_inv]

end LocalNormAndCharacters

/-! ### Hecke Local Euler Factors and Unramified Local Zeta Integrals -/

section LocalEulerFactors

variable {K : Type*} [Field K] [NumberField K]

/-- The local Euler factor of a Hecke character $\chi$ at a finite place $v$, given by
$(1 - \chi_{\mathrm{unit}}(v) / N(v)^{\chi.\mathrm{shift}})^{-1}$. -/
def heckeLocalEulerFactor (χ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) : ℂ :=
  (1 - TauCeti.LFunctions.heckeMultiplicativeWeight χ.unitaryPart v.asIdeal /
    (Ideal.absNorm v.asIdeal : ℂ) ^ (χ.shift : ℂ))⁻¹

/-- Defining formula for `heckeLocalEulerFactor`. -/
theorem heckeLocalEulerFactor_def (χ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) :
    heckeLocalEulerFactor χ v =
      (1 - TauCeti.LFunctions.heckeMultiplicativeWeight χ.unitaryPart v.asIdeal /
        (Ideal.absNorm v.asIdeal : ℂ) ^ (χ.shift : ℂ))⁻¹ := by
  rfl

/-- At an unramified finite place $v$ with uniformizer $\varpi \in K_v^\times$, the Hecke local
Euler factor is $(1 - \chi_v(\varpi))^{-1}$. -/
theorem heckeLocalEulerFactor_eq_inv_one_sub_uniformizer {χ : HeckeCharacter K}
    {v : HeightOneSpectrum (𝓞 K)} (hχv : χ.conductorExponent v = 0)
    {ϖ : (v.adicCompletion K)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion K) ϖ) :
    heckeLocalEulerFactor χ v = (1 - (χ.finiteComponent v ϖ : ℂ))⁻¹ := by
  rw [heckeLocalEulerFactor_def, finiteComponent_uniformizer_eq_heckeWeight_div χ hχv hϖ]

/-- The local Euler factor of the norm character $\lVert\cdot\rVert^s$ at $v$ is
$(1 - N(v)^{-s})^{-1}$. -/
@[simp]
theorem heckeLocalEulerFactor_normPow (s : ℂ) (v : HeightOneSpectrum (𝓞 K)) :
    heckeLocalEulerFactor (HeckeCharacter.normPow K s) v =
      (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
  have hcond : (HeckeCharacter.normPow K s).conductorExponent v = 0 :=
    (HeckeCharacter.finiteConductor_eq_top_iff _).mp
      (TauCeti.LFunctions.finiteConductor_normPow s) v
  rw [heckeLocalEulerFactor_eq_inv_one_sub_uniformizer hcond hϖ,
    finiteComponent_normPow_apply, normalizedAbsoluteValue_uniformizer v hϖ, Complex.ofReal_inv,
    Complex.inv_cpow_ofReal_nonneg (Nat.cast_nonneg _), Complex.ofReal_natCast,
    ← Complex.cpow_neg]

/-- Twisting a unitary Hecke character $\chi$ by $\lVert\cdot\rVert^s$ yields local Euler factor
$(1 - \chi(v) / N(v)^s)^{-1}$. -/
@[simp]
theorem heckeLocalEulerFactor_mul_normPow {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    heckeLocalEulerFactor (χ * HeckeCharacter.normPow K s) v =
      (1 - TauCeti.LFunctions.heckeMultiplicativeWeight χ v.asIdeal /
        (Ideal.absNorm v.asIdeal : ℂ) ^ s)⁻¹ := by
  have hs_split : s = Complex.I * (s.im : ℂ) + (s.re : ℂ) := by
    apply Complex.ext <;> simp
  have hchar_eq : χ * HeckeCharacter.normPow K s =
      (χ * HeckeCharacter.normPow K (Complex.I * (s.im : ℂ))) *
        HeckeCharacter.normPow K (s.re : ℂ) := by
    rw [mul_assoc χ, ← HeckeCharacter.normPow_add, ← hs_split]
  have hunit_shift : (χ * HeckeCharacter.normPow K (Complex.I * (s.im : ℂ))).shift = 0 :=
    TauCeti.LFunctions.shift_mul_normPow_I_mul hχ s.im
  have hunit_part : (χ * HeckeCharacter.normPow K s).unitaryPart =
      χ * HeckeCharacter.normPow K (Complex.I * (s.im : ℂ)) := by
    rw [hchar_eq]
    exact HeckeCharacter.unitaryPart_mul_normPow hunit_shift s.re
  have hshift : (χ * HeckeCharacter.normPow K s).shift = s.re := by
    rw [HeckeCharacter.shift_mul, hχ, zero_add, HeckeCharacter.shift_normPow]
  have hwt_eq :
      TauCeti.LFunctions.heckeMultiplicativeWeight
          (χ * HeckeCharacter.normPow K (Complex.I * (s.im : ℂ))) v.asIdeal =
        TauCeti.LFunctions.heckeMultiplicativeWeight χ v.asIdeal *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-(Complex.I * (s.im : ℂ))) := by
    have h := congrArg (fun w : UnitaryIdealWeight K ↦ w.1 v.asIdeal)
      (TauCeti.LFunctions.unitaryHeckeWeight_mul_normPow χ hχ s.im)
    simpa only [TauCeti.LFunctions.val_unitaryHeckeWeight, UnitaryIdealWeight.val_normTwist,
      MultiplicativeIdealWeight.normTwist_apply] using h
  rw [heckeLocalEulerFactor_def, hunit_part, hshift, hwt_eq]
  congr 2
  have hN : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := v.natCast_absNorm_ne_zero
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← Complex.cpow_neg, ← Complex.cpow_neg,
    ← Complex.cpow_add _ _ hN]
  congr 2
  rw [← neg_add, ← hs_split]

/-- Whenever $\chi.\mathrm{shift} > 0$, every Hecke local Euler factor is nonzero. -/
theorem heckeLocalEulerFactor_ne_zero_of_shift_pos {χ : HeckeCharacter K} (hσ : 0 < χ.shift)
    (v : HeightOneSpectrum (𝓞 K)) :
    heckeLocalEulerFactor χ v ≠ 0 := by
  rw [heckeLocalEulerFactor_def]
  refine inv_ne_zero (sub_ne_zero.mpr fun h ↦ ?_)
  have hle : ‖TauCeti.LFunctions.heckeMultiplicativeWeight χ.unitaryPart v.asIdeal‖ ≤ 1 := by
    have h1 := (TauCeti.LFunctions.unitaryHeckeWeight χ.unitaryPart
      (HeckeCharacter.shift_unitaryPart χ)).norm_le_one v.asIdeal
    simpa only [TauCeti.LFunctions.val_unitaryHeckeWeight] using h1
  have hgt : 1 < ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (χ.shift : ℂ)‖ :=
    v.one_lt_norm_absNorm_cpow (by simpa using hσ)
  have hlt : ‖TauCeti.LFunctions.heckeMultiplicativeWeight χ.unitaryPart v.asIdeal /
      (Ideal.absNorm v.asIdeal : ℂ) ^ (χ.shift : ℂ)‖ < 1 := by
    rw [norm_div]
    exact (div_lt_one (zero_lt_one.trans hgt)).mpr (hle.trans_lt hgt)
  rw [← h, norm_one] at hlt
  exact lt_irrefl _ hlt

private lemma isOpen_shell (v : HeightOneSpectrum (𝓞 K)) (n : ℤ) :
    IsOpen {u : (v.adicCompletion K)ˣ |
      (TauCeti.normalizedValuation (v.adicCompletion K) u).toAdd = n} := by
  have hpre : {u : (v.adicCompletion K)ˣ |
      (TauCeti.normalizedValuation (v.adicCompletion K) u).toAdd = n} =
      TauCeti.normalizedValuation (v.adicCompletion K) ⁻¹' {Multiplicative.ofAdd n} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ Multiplicative.toAdd.injective (h.trans (toAdd_ofAdd _).symm),
      fun h ↦ by rw [h, toAdd_ofAdd]⟩
  exact hpre ▸ (isOpen_discrete _).preimage
    (TauCeti.continuous_normalizedValuation (v.adicCompletion K))

private lemma integralUnitsLocus_eq_iUnion_shells (v : HeightOneSpectrum (𝓞 K)) :
    TauCeti.integralUnitsLocus (v.adicCompletion K) =
      ⋃ n : ℕ, {u : (v.adicCompletion K)ˣ |
        (TauCeti.normalizedValuation (v.adicCompletion K) u).toAdd = (n : ℤ)} := by
  ext u
  simp only [TauCeti.mem_integralUnitsLocus_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨(TauCeti.normalizedValuation (v.adicCompletion K) u).toAdd.toNat,
    (Int.toNat_of_nonneg h).symm⟩, fun ⟨n, hn⟩ ↦ hn ▸ Int.natCast_nonneg n⟩

private lemma pairwiseDisjoint_shells_nat (v : HeightOneSpectrum (𝓞 K)) :
    Pairwise (Function.onFun Disjoint fun n : ℕ ↦
      {u : (v.adicCompletion K)ˣ |
        (TauCeti.normalizedValuation (v.adicCompletion K) u).toAdd = (n : ℤ)}) :=
  fun _ _ hmn ↦ disjoint_left.mpr fun _ hm hn ↦ hmn (Int.ofNat.inj (hm.symm.trans hn))

/-- **Convergence criterion for the unramified local zeta integral:** at an unramified finite place
$v$, the local component $\chi_v$ is integrable on the integral multiplicative locus
$\mathcal{O}_{K_v}^\bullet$ with respect to the normalized multiplicative Haar measure if and only
if $\chi.\mathrm{shift} > 0$. -/
theorem integrableOn_finiteComponent_integralUnitsLocus_iff
    {v : HeightOneSpectrum (𝓞 K)}
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ]
    {χ : HeckeCharacter K} (hχv : χ.conductorExponent v = 0) :
    MeasureTheory.IntegrableOn (fun u : (v.adicCompletion K)ˣ ↦ (χ.finiteComponent v u : ℂ))
      (TauCeti.integralUnitsLocus (v.adicCompletion K))
      (TauCeti.localMulHaar (v.adicCompletion K)) ↔ 0 < χ.shift := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
  let V : ℕ → Set (v.adicCompletion K)ˣ := fun n ↦
    {u : (v.adicCompletion K)ˣ |
      (TauCeti.normalizedValuation (v.adicCompletion K) u).toAdd = (n : ℤ)}
  have hV_meas (n : ℕ) : MeasurableSet (V n) := (isOpen_shell v (n : ℤ)).measurableSet
  let g : (v.adicCompletion K)ˣ → ℂ := fun u ↦ (χ.finiteComponent v u : ℂ)
  have hg_cont : Continuous g := Units.continuous_val.comp (χ.finiteComponent v).continuous
  have hnorm_shell (n : ℕ) {u : (v.adicCompletion K)ˣ} (hu : u ∈ V n) :
      ‖g u‖ = ((Ideal.absNorm v.asIdeal : ℝ) ^ (-χ.shift)) ^ n := by
    change ‖(χ.finiteComponent v u : ℂ)‖ = _
    rw [finiteComponent_eq_zpow_toAdd_of_conductorExponent_eq_zero hχv hϖ u, hu, zpow_natCast,
      norm_pow, norm_finiteComponent_uniformizer χ v hϖ]
  have hlintegral_shell (n : ℕ) :
      ∫⁻ u in V n, ‖g u‖ₑ ∂(TauCeti.localMulHaar (v.adicCompletion K)) =
        ENNReal.ofReal (((Ideal.absNorm v.asIdeal : ℝ) ^ (-χ.shift)) ^ n) := by
    rw [setLIntegral_congr_fun (hV_meas n) fun u hu ↦ by rw [← ofReal_norm, hnorm_shell n hu],
      setLIntegral_const, TauCeti.localMulHaar_setOf_toAdd_eq, mul_one]
  have hq1 : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  constructor
  · intro hint
    have hlt : ∫⁻ u in ⋃ n : ℕ, V n, ‖g u‖ₑ ∂(TauCeti.localMulHaar (v.adicCompletion K)) < ∞ :=
      integralUnitsLocus_eq_iUnion_shells v ▸ hint.2
    rw [lintegral_iUnion hV_meas (pairwiseDisjoint_shells_nat v)] at hlt
    simp_rw [hlintegral_shell] at hlt
    by_contra! hσ
    have hge1 : 1 ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-χ.shift) :=
      Real.one_le_rpow hq1.le (neg_nonneg.mpr hσ)
    have htop : (∑' _ : ℕ, (1 : ℝ≥0∞)) ≤
        ∑' n : ℕ, ENNReal.ofReal (((Ideal.absNorm v.asIdeal : ℝ) ^ (-χ.shift)) ^ n) :=
      tsum_le_tsum fun n ↦ ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (one_le_pow₀ hge1)
    rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero, top_le_iff] at htop
    exact hlt.ne htop
  · intro hσ
    change MeasureTheory.IntegrableOn g (TauCeti.integralUnitsLocus (v.adicCompletion K))
      (TauCeti.localMulHaar (v.adicCompletion K))
    rw [integralUnitsLocus_eq_iUnion_shells v]
    refine integrableOn_iUnion_of_summable_integral_norm
      (fun n ↦ ⟨hg_cont.aestronglyMeasurable, ?_⟩) ?_
    · rw [HasFiniteIntegral, hlintegral_shell]; exact ENNReal.ofReal_lt_top
    · have hint_n :
          (fun n : ℕ ↦ ∫ u in V n, ‖g u‖ ∂(TauCeti.localMulHaar (v.adicCompletion K))) =
            fun n : ℕ ↦ ((Ideal.absNorm v.asIdeal : ℝ) ^ (-χ.shift)) ^ n := by
        ext n
        rw [setIntegral_congr_fun (hV_meas n) (fun u hu ↦ hnorm_shell n hu),
          setIntegral_const, Measure.real, TauCeti.localMulHaar_setOf_toAdd_eq,
          ENNReal.toReal_one, one_smul]
      rw [hint_n]
      exact summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg hq1 (neg_lt_zero.mpr hσ))

/-- **Evaluation of the unramified local zeta integral:** at an unramified finite place $v$ with
$\chi.\mathrm{shift} > 0$, integrating $\chi_v$ over $\mathcal{O}_{K_v}^\bullet$ against the
normalized multiplicative Haar measure yields `heckeLocalEulerFactor χ v`. -/
theorem setIntegral_finiteComponent_integralUnitsLocus
    {v : HeightOneSpectrum (𝓞 K)}
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ]
    {χ : HeckeCharacter K} (hχv : χ.conductorExponent v = 0) (hσ : 0 < χ.shift) :
    ∫ u in TauCeti.integralUnitsLocus (v.adicCompletion K),
        (χ.finiteComponent v u : ℂ) ∂(TauCeti.localMulHaar (v.adicCompletion K)) =
      heckeLocalEulerFactor χ v := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
  have hint := (integrableOn_finiteComponent_integralUnitsLocus_iff hχv).mpr hσ
  let V : ℕ → Set (v.adicCompletion K)ˣ := fun n ↦
    {u : (v.adicCompletion K)ˣ |
      (TauCeti.normalizedValuation (v.adicCompletion K) u).toAdd = (n : ℤ)}
  have hV_meas (n : ℕ) : MeasurableSet (V n) := (isOpen_shell v (n : ℤ)).measurableSet
  rw [integralUnitsLocus_eq_iUnion_shells v,
    integral_iUnion hV_meas (pairwiseDisjoint_shells_nat v)
      (integralUnitsLocus_eq_iUnion_shells v ▸ hint)]
  have hterm (n : ℕ) :
      ∫ u in V n, (χ.finiteComponent v u : ℂ) ∂(TauCeti.localMulHaar (v.adicCompletion K)) =
        (χ.finiteComponent v ϖ : ℂ) ^ n := by
    have hcongr : EqOn (fun u : (v.adicCompletion K)ˣ ↦ (χ.finiteComponent v u : ℂ))
        (fun _ ↦ (χ.finiteComponent v ϖ : ℂ) ^ n) (V n) := by
      intro u hu
      dsimp only
      rw [finiteComponent_eq_zpow_toAdd_of_conductorExponent_eq_zero hχv hϖ u, hu, zpow_natCast]
    rw [setIntegral_congr_fun (hV_meas n) hcongr, setIntegral_const, Measure.real,
      TauCeti.localMulHaar_setOf_toAdd_eq, ENNReal.toReal_one, one_smul]
  simp_rw [hterm]
  have hnorm_lt : ‖(χ.finiteComponent v ϖ : ℂ)‖ < 1 := by
    rw [norm_finiteComponent_uniformizer χ v hϖ]
    exact Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v) (neg_lt_zero.mpr hσ)
  rw [tsum_geometric_of_norm_lt_one hnorm_lt,
    heckeLocalEulerFactor_eq_inv_one_sub_uniformizer hχv hϖ]

end LocalEulerFactors

/-! ### Local Schwartz--Bruhat Functions and Local Zeta Integrals -/

section LocalSchwartzBruhatSpace

/-- A locally constant, compactly supported complex-valued function on the $v$-adic completion
$K_v$ of a number field $K$. -/
structure LocalSchwartzBruhat (K : Type*) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) where
  /-- The underlying function on $K_v$. -/
  toFun : v.adicCompletion K → ℂ
  /-- The function is locally constant. -/
  isLocallyConstant : IsLocallyConstant toFun
  /-- The function has compact support. -/
  hasCompactSupport : HasCompactSupport toFun

namespace LocalSchwartzBruhat

variable {K : Type*} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}

/-- Coercion from `LocalSchwartzBruhat K v` to functions $K_v \to \mathbb{C}$. -/
instance instCoeFun : CoeFun (LocalSchwartzBruhat K v) (fun _ ↦ v.adicCompletion K → ℂ) where
  coe f := f.toFun

@[ext]
theorem ext {f g : LocalSchwartzBruhat K v} (h : ∀ x, f x = g x) : f = g := by
  cases f with
  | mk f hf1 hf2 =>
    cases g with
    | mk g hg1 hg2 =>
      congr
      exact funext h

@[simp]
theorem coe_mk (f : v.adicCompletion K → ℂ) (h1 : IsLocallyConstant f) (h2 : HasCompactSupport f) :
    ⇑(⟨f, h1, h2⟩ : LocalSchwartzBruhat K v) = f :=
  rfl

/-- Zero local Schwartz--Bruhat function. -/
instance instZero : Zero (LocalSchwartzBruhat K v) where
  zero := ⟨0, IsLocallyConstant.zero, HasCompactSupport.zero⟩

@[simp]
theorem zero_apply (x : v.adicCompletion K) : (0 : LocalSchwartzBruhat K v) x = 0 :=
  rfl

/-- Pointwise negation of local Schwartz--Bruhat functions. -/
instance instNeg : Neg (LocalSchwartzBruhat K v) where
  neg f := ⟨-f.toFun, f.isLocallyConstant.neg, f.hasCompactSupport.neg⟩

@[simp]
theorem neg_apply (f : LocalSchwartzBruhat K v) (x : v.adicCompletion K) : (-f) x = -f x :=
  rfl

/-- Pointwise addition of local Schwartz--Bruhat functions. -/
instance instAdd : Add (LocalSchwartzBruhat K v) where
  add f g := ⟨f.toFun + g.toFun, f.isLocallyConstant.add g.isLocallyConstant,
    f.hasCompactSupport.add g.hasCompactSupport⟩

@[simp]
theorem add_apply (f g : LocalSchwartzBruhat K v) (x : v.adicCompletion K) :
    (f + g) x = f x + g x :=
  rfl

/-- Pointwise subtraction of local Schwartz--Bruhat functions. -/
instance instSub : Sub (LocalSchwartzBruhat K v) where
  sub f g := ⟨f.toFun - g.toFun, f.isLocallyConstant.sub g.isLocallyConstant,
    f.hasCompactSupport.sub g.hasCompactSupport⟩

@[simp]
theorem sub_apply (f g : LocalSchwartzBruhat K v) (x : v.adicCompletion K) :
    (f - g) x = f x - g x :=
  rfl

/-- Scalar multiplication by $\mathbb{C}$ on local Schwartz--Bruhat functions. -/
instance instSMulComplex : SMul ℂ (LocalSchwartzBruhat K v) where
  smul c f := ⟨c • f.toFun, f.isLocallyConstant.comp (c • ·),
    f.hasCompactSupport.comp_left (smul_zero c)⟩

@[simp]
theorem smul_apply (c : ℂ) (f : LocalSchwartzBruhat K v) (x : v.adicCompletion K) :
    (c • f) x = c * f x :=
  rfl

/-- Additive commutative group structure on `LocalSchwartzBruhat K v`. -/
instance instAddCommGroup : AddCommGroup (LocalSchwartzBruhat K v) where
  add_assoc f g h := by ext x; simp [add_assoc]
  zero_add f := by ext x; simp
  add_zero f := by ext x; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := by ext x; simp
  add_comm f g := by ext x; simp [add_comm]
  sub_eq_add_neg f g := by ext x; simp [sub_eq_add_neg]

/-- Complex vector space structure on `LocalSchwartzBruhat K v`. -/
instance instModuleComplex : Module ℂ (LocalSchwartzBruhat K v) where
  one_smul f := by ext x; simp
  mul_smul a b f := by ext x; simp [mul_assoc]
  smul_zero a := by ext x; simp
  smul_add a f g := by ext x; simp [mul_add]
  add_smul a b f := by ext x; simp [add_mul]
  zero_smul f := by ext x; simp

variable (v) in
/-- The standard spherical test function $\mathbf{1}_{\mathcal{O}_{K_v}}$ at a finite place $v$. -/
def spherical : LocalSchwartzBruhat K v where
  toFun := Set.indicator (v.adicCompletionIntegers K : Set (v.adicCompletion K)) (fun _ ↦ (1 : ℂ))
  isLocallyConstant := by
    have hset : (v.adicCompletionIntegers K : Set (v.adicCompletion K)) =
        (𝒪[v.adicCompletion K] : Set (v.adicCompletion K)) := by
      ext x
      rw [SetLike.mem_coe, SetLike.mem_coe,
        HeightOneSpectrum.integer_eq_adicCompletionIntegers v, ValuationSubring.mem_toSubring]
    have hopen : IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
      rw [hset]
      exact Valuation.isOpen_integer
    have hcomp : IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
      rw [hset]
      exact IsNonarchimedeanLocalField.isCompact_closedBall (v.adicCompletion K) 1
    have hclopen : IsClopen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
      ⟨hcomp.isClosed, hopen⟩
    exact (LocallyConstant.indicator (LocallyConstant.const (v.adicCompletion K) (1 : ℂ))
      hclopen).isLocallyConstant
  hasCompactSupport := by
    have hset : (v.adicCompletionIntegers K : Set (v.adicCompletion K)) =
        (𝒪[v.adicCompletion K] : Set (v.adicCompletion K)) := by
      ext x
      rw [SetLike.mem_coe, SetLike.mem_coe,
        HeightOneSpectrum.integer_eq_adicCompletionIntegers v, ValuationSubring.mem_toSubring]
    have hcomp : IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
      rw [hset]
      exact IsNonarchimedeanLocalField.isCompact_closedBall (v.adicCompletion K) 1
    exact HasCompactSupport.intro hcomp fun x hx ↦ Set.indicator_of_notMem hx _

/-- Defining formula for `LocalSchwartzBruhat.spherical`. -/
theorem spherical_def (v : HeightOneSpectrum (𝓞 K)) :
    ⇑(spherical (K := K) v) =
      Set.indicator (v.adicCompletionIntegers K : Set (v.adicCompletion K)) (fun _ ↦ (1 : ℂ)) := by
  rfl

@[simp]
theorem spherical_apply (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) :
    spherical (K := K) v x =
      Set.indicator (v.adicCompletionIntegers K : Set (v.adicCompletion K))
        (fun _ ↦ (1 : ℂ)) x := by
  rfl

end LocalSchwartzBruhat

variable {K : Type*} [Field K] [NumberField K]

/-- The local Tate zeta integral of a local Schwartz--Bruhat function $f$ against a Hecke character
$\chi$ at a finite place $v$, integrated over $K_v^\times$ with respect to the normalized
multiplicative Haar measure. -/
def localZetaIntegral {v : HeightOneSpectrum (𝓞 K)}
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ]
    (f : LocalSchwartzBruhat K v) (χ : HeckeCharacter K) : ℂ :=
  ∫ u : (v.adicCompletion K)ˣ,
    f (u : v.adicCompletion K) * (χ.finiteComponent v u : ℂ)
      ∂(TauCeti.localMulHaar (v.adicCompletion K))

/-- Defining formula for `localZetaIntegral`. -/
theorem localZetaIntegral_def {v : HeightOneSpectrum (𝓞 K)}
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ]
    (f : LocalSchwartzBruhat K v) (χ : HeckeCharacter K) :
    localZetaIntegral f χ =
      ∫ u : (v.adicCompletion K)ˣ,
        f (u : v.adicCompletion K) * (χ.finiteComponent v u : ℂ)
          ∂(TauCeti.localMulHaar (v.adicCompletion K)) := by
  rfl

private lemma spherical_mul_eq_indicator {v : HeightOneSpectrum (𝓞 K)}
    (χ : HeckeCharacter K) :
    (fun u : (v.adicCompletion K)ˣ ↦
      LocalSchwartzBruhat.spherical v (u : v.adicCompletion K) * (χ.finiteComponent v u : ℂ)) =
      Set.indicator (TauCeti.integralUnitsLocus (v.adicCompletion K))
        (fun u : (v.adicCompletion K)ˣ ↦ (χ.finiteComponent v u : ℂ)) := by
  funext u
  have hmem : (u : v.adicCompletion K) ∈ (v.adicCompletionIntegers K : Set (v.adicCompletion K)) ↔
      u ∈ TauCeti.integralUnitsLocus (v.adicCompletion K) := by
    rw [TauCeti.mem_integralUnitsLocus_iff_coe_mem_integer, SetLike.mem_coe,
      HeightOneSpectrum.integer_eq_adicCompletionIntegers v, ValuationSubring.mem_toSubring]
  by_cases hu : u ∈ TauCeti.integralUnitsLocus (v.adicCompletion K)
  · rw [Set.indicator_of_mem hu, LocalSchwartzBruhat.spherical_apply,
      Set.indicator_of_mem (hmem.mpr hu), one_mul]
  · rw [Set.indicator_of_notMem hu, LocalSchwartzBruhat.spherical_apply,
      Set.indicator_of_notMem (mt hmem.mp hu), zero_mul]

private lemma measurableSet_integralUnitsLocus (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ] :
    MeasurableSet (TauCeti.integralUnitsLocus (v.adicCompletion K)) := by
  rw [integralUnitsLocus_eq_iUnion_shells v]
  exact MeasurableSet.iUnion fun n ↦ (isOpen_shell v (n : ℤ)).measurableSet

/-- At an unramified finite place $v$, the spherical integrand
$u \mapsto \mathbf{1}_{\mathcal{O}_{K_v}}(u)\,\chi_v(u)$ is integrable on $K_v^\times$ if and only
if $\chi.\mathrm{shift} > 0$. -/
theorem integrable_spherical_mul_finiteComponent_iff {v : HeightOneSpectrum (𝓞 K)}
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ]
    {χ : HeckeCharacter K} (hχv : χ.conductorExponent v = 0) :
    MeasureTheory.Integrable
        (fun u : (v.adicCompletion K)ˣ ↦
          LocalSchwartzBruhat.spherical v (u : v.adicCompletion K) * (χ.finiteComponent v u : ℂ))
        (TauCeti.localMulHaar (v.adicCompletion K)) ↔ 0 < χ.shift := by
  rw [spherical_mul_eq_indicator,
    integrable_indicator_iff (measurableSet_integralUnitsLocus v),
    integrableOn_finiteComponent_integralUnitsLocus_iff hχv]

/-- **Unramified spherical local zeta integral:** at an unramified finite place $v$ with
$\chi.\mathrm{shift} > 0$, the local zeta integral of the spherical function equals
`heckeLocalEulerFactor χ v`. -/
theorem localZetaIntegral_spherical {v : HeightOneSpectrum (𝓞 K)}
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ]
    {χ : HeckeCharacter K} (hχv : χ.conductorExponent v = 0) (hσ : 0 < χ.shift) :
    localZetaIntegral (LocalSchwartzBruhat.spherical v) χ = heckeLocalEulerFactor χ v := by
  rw [localZetaIntegral_def, spherical_mul_eq_indicator,
    integral_indicator (measurableSet_integralUnitsLocus v),
    setIntegral_finiteComponent_integralUnitsLocus hχv hσ]

/-- Additivity of the local zeta integral on integrable Schwartz--Bruhat test functions. -/
theorem localZetaIntegral_add {v : HeightOneSpectrum (𝓞 K)}
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ]
    {f g : LocalSchwartzBruhat K v} {χ : HeckeCharacter K}
    (hf : MeasureTheory.Integrable
      (fun u : (v.adicCompletion K)ˣ ↦ f (u : v.adicCompletion K) * (χ.finiteComponent v u : ℂ))
      (TauCeti.localMulHaar (v.adicCompletion K)))
    (hg : MeasureTheory.Integrable
      (fun u : (v.adicCompletion K)ˣ ↦ g (u : v.adicCompletion K) * (χ.finiteComponent v u : ℂ))
      (TauCeti.localMulHaar (v.adicCompletion K))) :
    localZetaIntegral (f + g) χ = localZetaIntegral f χ + localZetaIntegral g χ := by
  simp only [localZetaIntegral_def, LocalSchwartzBruhat.add_apply, add_mul]
  exact integral_add hf hg

/-- Complex linearity of the local zeta integral under scalar multiplication. -/
theorem localZetaIntegral_smul {v : HeightOneSpectrum (𝓞 K)}
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ]
    (c : ℂ) (f : LocalSchwartzBruhat K v) (χ : HeckeCharacter K) :
    localZetaIntegral (c • f) χ = c * localZetaIntegral f χ := by
  simp only [localZetaIntegral_def, LocalSchwartzBruhat.smul_apply, mul_assoc]
  exact integral_const_mul c _

end LocalSchwartzBruhatSpace

/-! ### Convergent Euler Products for `σ > 1` -/

section EulerProduct

variable {K : Type*} [Field K] [NumberField K]

/-- **Convergent Euler product of Hecke local Euler factors:** for $\chi.\mathrm{shift} > 1$, the
product of `heckeLocalEulerFactor χ v` over all finite places $v$ converges unconditionally to the
Hecke $L$-series of $\chi.\mathrm{unitaryPart}$ evaluated at $\chi.\mathrm{shift}$. -/
theorem hasProd_heckeLocalEulerFactor_of_one_lt_shift {χ : HeckeCharacter K} (hσ : 1 < χ.shift) :
    HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦ heckeLocalEulerFactor χ v)
      (LSeries (TauCeti.normCoeff K
        (TauCeti.LFunctions.unitaryHeckeWeight χ.unitaryPart
          (HeckeCharacter.shift_unitaryPart χ)).toIdealArithmeticFunction)
        (χ.shift : ℂ)) := by
  let w : UnitaryIdealWeight K :=
    TauCeti.LFunctions.unitaryHeckeWeight χ.unitaryPart (HeckeCharacter.shift_unitaryPart χ)
  have hsum : Summable (idealTerm K w.1.toIdealArithmeticFunction (χ.shift : ℂ)) := by
    have h := summable_idealTerm_of_unitary_of_one_lt_re w (s := (χ.shift : ℂ)) (by simpa using hσ)
    rwa [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] at h
  have hprod := MultiplicativeIdealWeight.hasProd_eulerFactor w.1 hsum
  simpa only [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val, w,
    TauCeti.LFunctions.val_unitaryHeckeWeight, heckeLocalEulerFactor_def] using hprod

/-- **Partial Euler product away from a finite set $S$:** for $\chi.\mathrm{shift} > 1$ and any
finite set $S$ of finite places, replacing the local Euler factors at $S$ by $1$ yields a
convergent product equal to the full $L$-series divided by the Euler factors at $S$. -/
theorem hasProd_heckeLocalEulerFactor_away_of_one_lt_shift {χ : HeckeCharacter K}
    (hσ : 1 < χ.shift) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦
        @ite ℂ (v ∈ S) (Classical.propDecidable _) (1 : ℂ) (heckeLocalEulerFactor χ v))
      (LSeries (TauCeti.normCoeff K
          (TauCeti.LFunctions.unitaryHeckeWeight χ.unitaryPart
            (HeckeCharacter.shift_unitaryPart χ)).toIdealArithmeticFunction)
          (χ.shift : ℂ) *
        ∏ v ∈ S, (heckeLocalEulerFactor χ v)⁻¹) := by
  classical
  have hfull := hasProd_heckeLocalEulerFactor_of_one_lt_shift hσ
  have hS : HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦
      if v ∈ S then (heckeLocalEulerFactor χ v)⁻¹ else 1)
      (∏ v ∈ S, (heckeLocalEulerFactor χ v)⁻¹) := by
    have h := hasProd_prod_of_ne_finset_one (s := S) (L := SummationFilter.unconditional _)
      (f := fun v ↦ if v ∈ S then (heckeLocalEulerFactor χ v)⁻¹ else 1)
      fun v hv ↦ by simp [hv]
    rwa [Finset.prod_ite_mem, Finset.inter_self] at h
  have hσ0 : 0 < χ.shift := zero_lt_one.trans hσ
  have hfun : ∀ v : HeightOneSpectrum (𝓞 K),
      heckeLocalEulerFactor χ v * (if v ∈ S then (heckeLocalEulerFactor χ v)⁻¹ else 1) =
        @ite ℂ (v ∈ S) (Classical.propDecidable _) (1 : ℂ) (heckeLocalEulerFactor χ v) := by
    intro v
    by_cases hv : v ∈ S
    · simp [hv, mul_inv_cancel₀ (heckeLocalEulerFactor_ne_zero_of_shift_pos hσ0 v)]
    · simp [hv]
  exact (hfull.mul hS).congr_fun fun v ↦ (hfun v).symm

end EulerProduct

/-! ### Concrete Non-Vacuity Witnesses on `ℚ` -/

section ConcreteWitnesses

/-- The ring of integers of $\mathbb{Q}$ has at least one height-one prime ideal. -/
theorem nonempty_heightOneSpectrum_rat : Nonempty (HeightOneSpectrum (𝓞 ℚ)) :=
  inferInstance

/-- At every finite place $v$ of $\mathbb{Q}$, the local zeta integral of the spherical function
against the norm character $\lVert\cdot\rVert^1$ evaluates to $(1 - N(v)^{-1})^{-1}$. -/
theorem localZetaIntegral_spherical_rat_normPow_one (v : HeightOneSpectrum (𝓞 ℚ))
    [MeasurableSpace (v.adicCompletion ℚ)ˣ] [BorelSpace (v.adicCompletion ℚ)ˣ] :
    localZetaIntegral (LocalSchwartzBruhat.spherical v) (HeckeCharacter.normPow ℚ 1) =
      (1 - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)⁻¹ := by
  have hcond : (HeckeCharacter.normPow ℚ 1).conductorExponent v = 0 :=
    (HeckeCharacter.finiteConductor_eq_top_iff _).mp
      (TauCeti.LFunctions.finiteConductor_normPow (1 : ℂ)) v
  have hσ : 0 < (HeckeCharacter.normPow ℚ 1).shift := by
    rw [HeckeCharacter.shift_normPow, Complex.one_re]
    exact zero_lt_one
  rw [localZetaIntegral_spherical hcond hσ, heckeLocalEulerFactor_normPow, Complex.cpow_neg_one]

/-- At every finite place $v$ of $\mathbb{Q}$, the spherical integrand against the trivial
character $\lVert\cdot\rVert^0$ (of shift $0$) is not integrable on $\mathbb{Q}_v^\times$. -/
theorem not_integrable_spherical_mul_finiteComponent_rat_normPow_zero
    (v : HeightOneSpectrum (𝓞 ℚ))
    [MeasurableSpace (v.adicCompletion ℚ)ˣ] [BorelSpace (v.adicCompletion ℚ)ˣ] :
    ¬ MeasureTheory.Integrable
        (fun u : (v.adicCompletion ℚ)ˣ ↦
          LocalSchwartzBruhat.spherical v (u : v.adicCompletion ℚ) *
            ((HeckeCharacter.normPow ℚ 0).finiteComponent v u : ℂ))
        (TauCeti.localMulHaar (v.adicCompletion ℚ)) := by
  have hcond : (HeckeCharacter.normPow ℚ 0).conductorExponent v = 0 :=
    (HeckeCharacter.finiteConductor_eq_top_iff _).mp
      (TauCeti.LFunctions.finiteConductor_normPow (0 : ℂ)) v
  rw [integrable_spherical_mul_finiteComponent_iff hcond, HeckeCharacter.shift_normPow,
    Complex.zero_re]
  exact lt_irrefl 0

end ConcreteWitnesses

end IdelicZeta
