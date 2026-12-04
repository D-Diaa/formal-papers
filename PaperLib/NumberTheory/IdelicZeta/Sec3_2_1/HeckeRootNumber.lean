/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GaussSum
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GrossencharacterGamma
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeLatticeWeight
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckeWeight

import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RootNumber
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Primitive Gauss Sums and Canonical Root Numbers for General Hecke Characters

Generalizes the finite-conductor character, primitive Gauss sum, canonical unit-modulus root
number, and ideal-class dual Gauss-sum identity to arbitrary Hecke characters `χ : HeckeCharacter F`
of a number field `F`.

## Main definitions

* `IdelicZeta.heckeFiniteUnitChar`, `IdelicZeta.heckeFiniteMulChar`: finite-conductor unit and
  multiplicative characters extracted from `χ`.
* `IdelicZeta.heckeGaussSum`: primitive Hecke Gauss sum `τ(χ, y)` on `dual ℤ ℚ χ.finiteConductor`.
* `IdelicZeta.heckeRootNumber`: canonical root number `W(χ)`, independent of the trace-dual
  representative when `χ.shift = 0` and `heckeAvgImShift χ = 0`.

## Main results

* `IdelicZeta.exists_ker_factor_heckeFiniteUnitChar_ne_one`: primitivity of
  `heckeFiniteUnitChar χ` modulo every proper divisor of `χ.finiteConductor`.
* `IdelicZeta.heckeGaussSum_eq_zero_of_not_isPrimitive`, `IdelicZeta.heckeGaussSum_mul`,
  `IdelicZeta.norm_heckeGaussSum`: imprimitive vanishing, full separability, and norm `√(N(𝔣))`.
* `IdelicZeta.heckeRootNumber_eq`, `IdelicZeta.norm_heckeRootNumber`,
  `IdelicZeta.conj_heckeRootNumber`, `IdelicZeta.heckeRootNumber_one`,
  `IdelicZeta.dual_heckeGaussSum_identity`: well-definedness, unit modulus, conjugation symmetry,
  trivial value, and ideal-class dual Gauss-sum identity.

## Source correspondence

Gauss sums and canonical root numbers for Hecke `L`-functions.
-/

public noncomputable section

open Complex IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter TauCeti.LFunctions
open scoped BigOperators ComplexConjugate NumberField nonZeroDivisors

namespace IdelicZeta

variable {F : Type*} [Field F] [NumberField F]

/-! ### 1. Finite-conductor unit and multiplicative characters -/

private theorem valued_algebraMap_ringOfIntegers (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) :
    Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) a) = v.intValuation a := by
  rw [IsScalarTower.algebraMap_apply (𝓞 F) F (v.adicCompletion F) a,
    HeightOneSpectrum.algebraMap_adicCompletion]
  simp only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [v.valuedAdicCompletion_eq_valuation', HeightOneSpectrum.valuation_of_algebraMap]

private theorem exists_mem_support_of_ne_top (χ : HeckeCharacter F)
    (hne : χ.finiteConductor ≠ ⊤) :
    ∃ v : HeightOneSpectrum (𝓞 F), v ∈ (finiteConductorModulus χ).support := by
  obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal χ.finiteConductor hne
  have h𝔪_bot : 𝔪 ≠ ⊥ := fun hb ↦ χ.finiteConductor_ne_bot (le_bot_iff.mp (hb ▸ hle))
  exact ⟨⟨𝔪, h𝔪_max.isPrime, h𝔪_bot⟩,
    (mem_support_finiteConductorModulus_iff χ _).mpr (Ideal.dvd_iff_le.mpr hle)⟩

private theorem finiteConductor_eq_top_of_zero_coprime (χ : HeckeCharacter F)
    (h0 : ∀ v ∈ (finiteConductorModulus χ).support, (0 : 𝓞 F) ∉ v.asIdeal) :
    χ.finiteConductor = ⊤ := by
  by_contra hne
  obtain ⟨v, hv⟩ := exists_mem_support_of_ne_top χ hne
  exact h0 v hv v.asIdeal.zero_mem

private theorem finiteComponent_algebraMap_eq_one_of_sub_one_mem (χ : HeckeCharacter F)
    {v : HeightOneSpectrum (𝓞 F)} {x : 𝓞 F} (hx0 : x ≠ 0) (hx_not : x ∉ v.asIdeal)
    (hx_sub : x - 1 ∈ v.asIdeal ^ χ.conductorExponent v) :
    χ.finiteComponent v (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom
      (Units.mk0 (x : F) (by exact_mod_cast hx0))) = 1 := by
  refine χ.finiteComponent_eq_one_of_mem_unitFiltration ?_
  rw [HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff]
  have hv_eq : ((Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom
      (Units.mk0 (x : F) (by exact_mod_cast hx0)) : (v.adicCompletion F)ˣ) :
      v.adicCompletion F) = algebraMap (𝓞 F) (v.adicCompletion F) x := by
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Units.val_mk0]
    exact (IsScalarTower.algebraMap_apply (𝓞 F) F (v.adicCompletion F) x).symm
  rw [hv_eq]
  refine ⟨?_, ?_⟩
  · rw [valued_algebraMap_ringOfIntegers]
    exact le_antisymm (v.intValuation_le_one x)
      (not_lt.mp ((v.intValuation_lt_one_iff_mem x).not.mpr hx_not))
  · rw [← map_one (algebraMap (𝓞 F) (v.adicCompletion F)), ← map_sub,
      valued_algebraMap_ringOfIntegers]
    exact (v.intValuation_le_pow_iff_mem _ _).mpr hx_sub

private theorem isUnit_mk_finiteConductor_iff (χ : HeckeCharacter F) (r : 𝓞 F) :
    IsUnit (Ideal.Quotient.mk χ.finiteConductor r) ↔
      ∀ v ∈ (finiteConductorModulus χ).support, r ∉ v.asIdeal := by
  constructor
  · intro hu v hv hr
    obtain ⟨s, hs⟩ := isUnit_iff_exists_inv.mp hu
    obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective s
    have h1 : Ideal.Quotient.mk χ.finiteConductor (r * s' - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hs, sub_self]
    have hmem : r * s' - 1 ∈ v.asIdeal := Ideal.le_of_dvd
      ((mem_support_finiteConductorModulus_iff χ v).mp hv) (Ideal.Quotient.eq_zero_iff_mem.mp h1)
    have h1v : (1 : 𝓞 F) ∈ v.asIdeal := by
      rw [show (1 : 𝓞 F) = r * s' - (r * s' - 1) by ring]
      exact v.asIdeal.sub_mem (v.asIdeal.mul_mem_right s' hr) hmem
    exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1v isUnit_one)
  · intro hcop
    have hsup : Ideal.span ({r} : Set (𝓞 F)) ⊔ χ.finiteConductor = ⊤ := by
      by_contra hne
      obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal _ hne
      have h𝔪_bot : 𝔪 ≠ ⊥ := fun hb ↦
        χ.finiteConductor_ne_bot (le_bot_iff.mp (le_sup_right.trans (hb ▸ hle)))
      let v : HeightOneSpectrum (𝓞 F) := ⟨𝔪, h𝔪_max.isPrime, h𝔪_bot⟩
      exact hcop v ((mem_support_finiteConductorModulus_iff χ v).mpr
        (Ideal.dvd_iff_le.mpr (le_sup_right.trans hle)))
        ((le_sup_left.trans hle) (Ideal.subset_span rfl))
    obtain ⟨a, ha, f, hf, haf⟩ :=
      Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : (1 : 𝓞 F) ∈ _)
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp ha
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk χ.finiteConductor s, ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk χ.finiteConductor), Ideal.Quotient.eq,
      show r * s - 1 = -f by linear_combination haf]
    exact χ.finiteConductor.neg_mem hf

private theorem finiteCondWeightRing_ne_zero_of_coprime (χ : HeckeCharacter F) {r : 𝓞 F}
    (hr : ∀ v ∈ (finiteConductorModulus χ).support, r ∉ v.asIdeal) :
    finiteCondWeightRing χ r ≠ 0 := by
  by_cases hr0 : r = 0
  · subst hr0
    rw [finiteCondWeightRing_eq_one_of_finiteConductor_eq_top
      (finiteConductor_eq_top_of_zero_coprime χ hr)]
    exact one_ne_zero
  · rw [finiteCondWeightRing_apply_of_ne_zero χ hr0 hr]; exact Units.ne_zero _

private def finiteCondWeightQuot (χ : HeckeCharacter F) : 𝓞 F ⧸ χ.finiteConductor → ℂ :=
  Quotient.lift (finiteCondWeightRing χ) fun _ _ h ↦
    finiteCondWeightRing_eq_of_sub_mem χ (Ideal.Quotient.eq.mp (Quotient.sound h))

private theorem finiteCondWeightQuot_ne_zero_of_isUnit (χ : HeckeCharacter F)
    (u : (𝓞 F ⧸ χ.finiteConductor)ˣ) :
    finiteCondWeightQuot χ (u : 𝓞 F ⧸ χ.finiteConductor) ≠ 0 := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (u : 𝓞 F ⧸ χ.finiteConductor)
  rw [← hr]
  exact finiteCondWeightRing_ne_zero_of_coprime χ
    ((isUnit_mk_finiteConductor_iff χ r).mp (hr.symm ▸ u.isUnit))

/-- The finite-conductor unit character `(𝓞 F ⧸ χ.finiteConductor)ˣ →* ℂˣ` attached to a Hecke
character `χ`, sending `a mod 𝔣` to `∏_{v ∣ 𝔣} χ_v(a)⁻¹`. -/
def heckeFiniteUnitChar (χ : HeckeCharacter F) : (𝓞 F ⧸ χ.finiteConductor)ˣ →* ℂˣ where
  toFun u := Units.mk0 (finiteCondWeightQuot χ (u : 𝓞 F ⧸ χ.finiteConductor))
    (finiteCondWeightQuot_ne_zero_of_isUnit χ u)
  map_one' := by
    apply Units.ext; change finiteCondWeightRing χ 1 = 1
    have h1cop : ∀ v ∈ (finiteConductorModulus χ).support, (1 : 𝓞 F) ∉ v.asIdeal :=
      fun v _ h1 ↦ v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    rw [finiteCondWeightRing_apply_of_ne_zero χ one_ne_zero h1cop]
    have hprod : (∏ v ∈ (finiteConductorModulus χ).support,
        χ.finiteComponent v (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom
          (Units.mk0 ((1 : 𝓞 F) : F) (by simp)))) = 1 :=
      Finset.prod_eq_one fun v _ ↦ by
        rw [show Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom
          (Units.mk0 ((1 : 𝓞 F) : F) (by simp)) = 1 from Units.ext (by simp), map_one]
    rw [hprod, inv_one, Units.val_one]
  map_mul' u₁ u₂ := by
    apply Units.ext
    obtain ⟨r₁, hr₁⟩ := Ideal.Quotient.mk_surjective (u₁ : 𝓞 F ⧸ χ.finiteConductor)
    obtain ⟨r₂, hr₂⟩ := Ideal.Quotient.mk_surjective (u₂ : 𝓞 F ⧸ χ.finiteConductor)
    change finiteCondWeightQuot χ ((u₁ : 𝓞 F ⧸ χ.finiteConductor) * u₂) =
      finiteCondWeightQuot χ u₁ * finiteCondWeightQuot χ u₂
    rw [← hr₁, ← hr₂, ← map_mul]
    exact finiteCondWeightRing_mul_of_coprime χ
      ((isUnit_mk_finiteConductor_iff χ r₁).mp (hr₁.symm ▸ u₁.isUnit))
      ((isUnit_mk_finiteConductor_iff χ r₂).mp (hr₂.symm ▸ u₂.isUnit))

/-- Evaluation of `heckeFiniteUnitChar χ` on a unit class represented by `a : 𝓞 F`. -/
theorem heckeFiniteUnitChar_apply_mk (χ : HeckeCharacter F) {a : 𝓞 F}
    {u : (𝓞 F ⧸ χ.finiteConductor)ˣ}
    (hu : (u : 𝓞 F ⧸ χ.finiteConductor) = Ideal.Quotient.mk χ.finiteConductor a) :
    (heckeFiniteUnitChar χ u : ℂ) = finiteCondWeightRing χ a := by
  change finiteCondWeightQuot χ (u : 𝓞 F ⧸ χ.finiteConductor) = finiteCondWeightRing χ a
  rw [hu]; rfl

/-- Definitional expansion of `heckeFiniteUnitChar` applied to a unit. -/
theorem heckeFiniteUnitChar_def (χ : HeckeCharacter F) (u : (𝓞 F ⧸ χ.finiteConductor)ˣ) :
    (heckeFiniteUnitChar χ u : ℂ) =
      finiteCondWeightRing χ (Quotient.out (u : 𝓞 F ⧸ χ.finiteConductor)) :=
  heckeFiniteUnitChar_apply_mk χ (Ideal.Quotient.mk_out (u : 𝓞 F ⧸ χ.finiteConductor)).symm

/-- The finite-conductor multiplicative character `MulChar (𝓞 F ⧸ χ.finiteConductor) ℂ` obtained by
extending `heckeFiniteUnitChar χ` by zero on non-units. -/
def heckeFiniteMulChar (χ : HeckeCharacter F) : MulChar (𝓞 F ⧸ χ.finiteConductor) ℂ :=
  MulChar.ofUnitHom (heckeFiniteUnitChar χ)

/-- Definitional expansion of `heckeFiniteMulChar`. -/
theorem heckeFiniteMulChar_def (χ : HeckeCharacter F) :
    heckeFiniteMulChar χ = MulChar.ofUnitHom (heckeFiniteUnitChar χ) := (rfl)

@[simp]
theorem heckeFiniteMulChar_coe_unit (χ : HeckeCharacter F) (u : (𝓞 F ⧸ χ.finiteConductor)ˣ) :
    heckeFiniteMulChar χ (u : 𝓞 F ⧸ χ.finiteConductor) = (heckeFiniteUnitChar χ u : ℂ) := by
  rw [heckeFiniteMulChar, MulChar.ofUnitHom_coe]

/-- On residue classes `a mod 𝔣`, `heckeFiniteMulChar χ` coincides with `finiteCondWeightRing χ`. -/
theorem heckeFiniteMulChar_mk (χ : HeckeCharacter F) (a : 𝓞 F) :
    heckeFiniteMulChar χ (Ideal.Quotient.mk χ.finiteConductor a) = finiteCondWeightRing χ a := by
  by_cases hu : IsUnit (Ideal.Quotient.mk χ.finiteConductor a)
  · rw [← hu.unit_spec, heckeFiniteMulChar_coe_unit, heckeFiniteUnitChar_apply_mk χ hu.unit_spec]
  · rw [MulChar.map_nonunit _ hu, finiteCondWeightRing_apply_of_not_coprime χ
      (mt (isUnit_mk_finiteConductor_iff χ a).mpr hu)]

/-- Every value of `heckeFiniteUnitChar χ` has complex modulus `1` when `χ.shift = 0`. -/
theorem norm_heckeFiniteUnitChar {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (u : (𝓞 F ⧸ χ.finiteConductor)ˣ) :
    ‖(heckeFiniteUnitChar χ u : ℂ)‖ = 1 := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (u : 𝓞 F ⧸ χ.finiteConductor)
  have hcop : ∀ v ∈ (finiteConductorModulus χ).support, r ∉ v.asIdeal :=
    (isUnit_mk_finiteConductor_iff χ r).mp (hr.symm ▸ u.isUnit)
  rw [heckeFiniteUnitChar_apply_mk χ hr.symm]
  by_cases hr0 : r = 0
  · subst hr0
    rw [finiteCondWeightRing_eq_one_of_finiteConductor_eq_top
      (finiteConductor_eq_top_of_zero_coprime χ hcop), norm_one]
  · rw [finiteCondWeightRing_apply_of_ne_zero χ hr0 hcop, Units.val_inv_eq_inv_val, norm_inv,
      Units.coe_prod, norm_prod, Finset.prod_eq_one fun v _ ↦ by
        rw [HeckeCharacter.finiteComponent_apply, HeckeCharacter.norm_apply_eq_rpow_shift, hχ,
          Real.rpow_zero], inv_one]

/-- Complex conjugation sends `heckeFiniteMulChar χ` to `(heckeFiniteMulChar χ)⁻¹` when
`χ.shift = 0`. -/
theorem heckeFiniteMulChar_star {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (a : 𝓞 F ⧸ χ.finiteConductor) :
    star (heckeFiniteMulChar χ a) = (heckeFiniteMulChar χ)⁻¹ a := by
  by_cases ha : IsUnit a
  · rw [← ha.unit_spec, heckeFiniteMulChar_coe_unit, MulChar.inv_apply, Ring.inverse_unit,
      heckeFiniteMulChar_coe_unit, map_inv, Units.val_inv_eq_inv_val, Complex.star_def,
      (Complex.inv_eq_conj (norm_heckeFiniteUnitChar hχ ha.unit)).symm]
  · rw [MulChar.map_nonunit _ ha, MulChar.map_nonunit _ ha, star_zero]

/-- Evaluating `finiteCondWeightRing` of `χ⁻¹` agrees with `(heckeFiniteMulChar χ)⁻¹`. -/
theorem finiteCondWeightRing_inv (χ : HeckeCharacter F) (a : 𝓞 F) :
    finiteCondWeightRing χ⁻¹ a =
      (heckeFiniteMulChar χ)⁻¹ (Ideal.Quotient.mk χ.finiteConductor a) := by
  have hsupp : (finiteConductorModulus χ⁻¹).support = (finiteConductorModulus χ).support := by
    ext v; simp only [mem_support_finiteConductorModulus_iff, HeckeCharacter.finiteConductor_inv]
  by_cases hcop : ∀ v ∈ (finiteConductorModulus χ).support, a ∉ v.asIdeal
  · have hcop' : ∀ v ∈ (finiteConductorModulus χ⁻¹).support, a ∉ v.asIdeal := by rwa [hsupp]
    have hu : IsUnit (Ideal.Quotient.mk χ.finiteConductor a) :=
      (isUnit_mk_finiteConductor_iff χ a).mpr hcop
    rw [← hu.unit_spec, MulChar.inv_apply, Ring.inverse_unit, heckeFiniteMulChar_coe_unit,
      map_inv, Units.val_inv_eq_inv_val, heckeFiniteUnitChar_apply_mk χ hu.unit_spec]
    by_cases ha0 : a = 0
    · subst ha0
      have htop : χ.finiteConductor = ⊤ := finiteConductor_eq_top_of_zero_coprime χ hcop
      have htop' : χ⁻¹.finiteConductor = ⊤ := by rw [HeckeCharacter.finiteConductor_inv, htop]
      rw [finiteCondWeightRing_eq_one_of_finiteConductor_eq_top htop,
        finiteCondWeightRing_eq_one_of_finiteConductor_eq_top htop', inv_one]
    · rw [finiteCondWeightRing_apply_of_ne_zero χ⁻¹ ha0 hcop',
        finiteCondWeightRing_apply_of_ne_zero χ ha0 hcop,
        ← Units.val_inv_eq_inv_val, inv_inv, hsupp]
      congr 1; rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [HeckeCharacter.finiteComponent_inv]; rfl
  · have hcop' : ¬ ∀ v ∈ (finiteConductorModulus χ⁻¹).support, a ∉ v.asIdeal := by rwa [hsupp]
    rw [finiteCondWeightRing_apply_of_not_coprime χ⁻¹ hcop',
      MulChar.map_nonunit _ (mt (isUnit_mk_finiteConductor_iff χ a).mp hcop)]

private theorem exists_crt_approx_at_place [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (χ : HeckeCharacter F) {v₀ : HeightOneSpectrum (𝓞 F)} {e' : ℕ}
    (hlt : e' < χ.conductorExponent v₀) {u₀ : (v₀.adicCompletion F)ˣ}
    (hu₀_mem : u₀ ∈ TauCeti.unitFiltration (v₀.adicCompletion F) e') :
    ∃ x : 𝓞 F,
      (∀ v ∈ (finiteConductorModulus χ).support, x ∉ v.asIdeal) ∧
      x - 1 ∈ v₀.asIdeal ^ e' ∧
      x - 1 ∈ ∏ v ∈ (finiteConductorModulus χ).support.erase v₀,
        v.asIdeal ^ χ.conductorExponent v ∧
      Valued.v (algebraMap (𝓞 F) (v₀.adicCompletion F) x - (u₀ : v₀.adicCompletion F)) ≤
        WithZero.exp (-(χ.conductorExponent v₀ : ℤ)) := by
  set e : ℕ := χ.conductorExponent v₀
  have he_pos : 0 < e := lt_of_le_of_lt (Nat.zero_le e') hlt
  have hu₀_val : Valued.v (u₀ : v₀.adicCompletion F) = 1 ∧
      Valued.v ((u₀ : v₀.adicCompletion F) - 1) ≤ WithZero.exp (-(e' : ℤ)) :=
    (HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff v₀).mp hu₀_mem
  let u₀_int : v₀.adicCompletionIntegers F :=
    ⟨(u₀ : v₀.adicCompletion F), (v₀.mem_adicCompletionIntegers (K := F)).mpr hu₀_val.1.le⟩
  obtain ⟨a₀, ha₀_approx'⟩ := v₀.exists_valued_sub_le (K := F) u₀_int e
  have ha₀_approx : Valued.v (algebraMap (𝓞 F) (v₀.adicCompletion F) a₀ -
      (u₀ : v₀.adicCompletion F)) ≤ WithZero.exp (-(e : ℤ)) := by
    rw [Valuation.map_sub_swap]; exact ha₀_approx'
  have hexp_lt : WithZero.exp (-(e : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
  have ha₀_not : a₀ ∉ v₀.asIdeal := fun hmem ↦ by
    have hlt_u : Valued.v (algebraMap (𝓞 F) (v₀.adicCompletion F) a₀) <
        Valued.v (u₀ : v₀.adicCompletion F) := by
      rw [hu₀_val.1, valued_algebraMap_ringOfIntegers]
      exact (v₀.intValuation_lt_one_iff_mem a₀).mpr hmem
    have hval_eq : Valued.v (algebraMap (𝓞 F) (v₀.adicCompletion F) a₀ -
        (u₀ : v₀.adicCompletion F)) = 1 := by
      rw [sub_eq_add_neg, Valuation.map_add_of_distinct_val Valued.v
        (by rw [Valuation.map_neg]; exact hlt_u.ne), Valuation.map_neg, max_eq_right hlt_u.le,
        hu₀_val.1]
    exact not_lt_of_ge (hval_eq ▸ ha₀_approx) hexp_lt
  have ha₀_sub_mem : a₀ - 1 ∈ v₀.asIdeal ^ e' := by
    refine (v₀.intValuation_le_pow_iff_mem (a₀ - 1) e').mp ?_
    rw [← valued_algebraMap_ringOfIntegers, map_sub, map_one,
      show algebraMap (𝓞 F) (v₀.adicCompletion F) a₀ - 1 =
        (algebraMap (𝓞 F) (v₀.adicCompletion F) a₀ - (u₀ : v₀.adicCompletion F)) +
          ((u₀ : v₀.adicCompletion F) - 1) by ring]
    exact (Valuation.map_add Valued.v _ _).trans
      (max_le (ha₀_approx.trans (WithZero.exp_le_exp.mpr (by omega))) hu₀_val.2)
  set 𝔤 : Ideal (𝓞 F) :=
    ∏ v ∈ (finiteConductorModulus χ).support.erase v₀, v.asIdeal ^ χ.conductorExponent v
  have hcop_v₀ : v₀.asIdeal ^ e ⊔ 𝔤 = ⊤ := by
    refine Ideal.isCoprime_iff_sup_eq.mp (IsCoprime.prod_right fun w hw ↦
      IsCoprime.pow_left (IsCoprime.pow_right (Ideal.isCoprime_iff_sup_eq.mpr ?_)))
    by_contra hlt'
    have h1 : v₀.asIdeal ⊔ w.asIdeal = w.asIdeal := (w.isMaximal.eq_of_le hlt' le_sup_right).symm
    exact (Finset.mem_erase.mp hw).1 (HeightOneSpectrum.ext
      (v₀.isMaximal.eq_of_le w.isPrime.ne_top (le_sup_left.trans h1.le)).symm)
  obtain ⟨c₁, hc₁, c₂, hc₂, hc₁₂⟩ :=
    Submodule.mem_sup.mp (hcop_v₀ ▸ Submodule.mem_top : (1 : 𝓞 F) ∈ _)
  set x : 𝓞 F := a₀ * c₂ + c₁
  have hx_v₀ : x - a₀ ∈ v₀.asIdeal ^ e := by
    rw [show x - a₀ = (1 - a₀) * c₁ by linear_combination a₀ * hc₁₂]
    exact (v₀.asIdeal ^ e).mul_mem_left _ hc₁
  have hx_other : x - 1 ∈ 𝔤 := by
    rw [show x - 1 = (a₀ - 1) * c₂ by linear_combination hc₁₂]
    exact 𝔤.mul_mem_left _ hc₂
  refine ⟨x, ?_, ?_, hx_other, ?_⟩
  · intro v hv
    rcases eq_or_ne v₀ v with rfl | hne_v
    · intro hxv; apply ha₀_not
      rw [show a₀ = x - (x - a₀) by ring]
      exact v₀.asIdeal.sub_mem hxv (Ideal.pow_le_self he_pos.ne' hx_v₀)
    · intro hxv
      have hdvd_v : v.asIdeal ^ χ.conductorExponent v ∣ 𝔤 :=
        Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hne_v.symm, hv⟩)
      have hev_pos : 0 < χ.conductorExponent v := Nat.pos_of_ne_zero
        ((HeckeCharacter.dvd_finiteConductor_iff χ v).mp
          ((mem_support_finiteConductorModulus_iff χ v).mp hv))
      have h1v : (1 : 𝓞 F) ∈ v.asIdeal := by
        rw [show (1 : 𝓞 F) = x - (x - 1) by ring]
        exact v.asIdeal.sub_mem hxv
          ((Ideal.pow_le_self hev_pos.ne') (Ideal.le_of_dvd hdvd_v hx_other))
      exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1v isUnit_one)
  · rw [show x - 1 = (x - a₀) + (a₀ - 1) by ring]
    exact (v₀.asIdeal ^ e').add_mem (Ideal.pow_le_pow_right hlt.le hx_v₀) ha₀_sub_mem
  · rw [show algebraMap (𝓞 F) (v₀.adicCompletion F) x - (u₀ : v₀.adicCompletion F) =
        algebraMap (𝓞 F) (v₀.adicCompletion F) (x - a₀) +
          (algebraMap (𝓞 F) (v₀.adicCompletion F) a₀ - (u₀ : v₀.adicCompletion F)) by
      rw [map_sub]; ring]
    have hvxa : Valued.v (algebraMap (𝓞 F) (v₀.adicCompletion F) (x - a₀)) ≤
        WithZero.exp (-(e : ℤ)) := by
      rw [valued_algebraMap_ringOfIntegers]
      exact (v₀.intValuation_le_pow_iff_mem _ _).mpr hx_v₀
    exact (Valuation.map_add Valued.v _ _).trans (max_le hvxa ha₀_approx)

/-- **Primitivity of `heckeFiniteUnitChar χ`**: for every proper ideal divisor
`𝔣' ∣ χ.finiteConductor` (`𝔣' ≠ χ.finiteConductor`), there is a unit
`u ∈ (𝓞 F ⧸ χ.finiteConductor)ˣ` reducing to `1` modulo `𝔣'` with
`heckeFiniteUnitChar χ u ≠ 1`. -/
theorem exists_ker_factor_heckeFiniteUnitChar_ne_one (χ : HeckeCharacter F)
    {𝔣' : Ideal (𝓞 F)} (hdvd : 𝔣' ∣ χ.finiteConductor) (hne : 𝔣' ≠ χ.finiteConductor) :
    ∃ u : (𝓞 F ⧸ χ.finiteConductor)ˣ,
      Units.map (Ideal.Quotient.factor (Ideal.le_of_dvd hdvd)).toMonoidHom u = 1 ∧
        heckeFiniteUnitChar χ u ≠ 1 := by
  classical
  have h𝔣'_ne : 𝔣' ≠ ⊥ := fun hbot ↦
    χ.finiteConductor_ne_bot (le_bot_iff.mp (hbot ▸ Ideal.le_of_dvd hdvd))
  let 𝔫 : Modulus F := ⟨𝔣', h𝔣'_ne, ∅⟩
  have h𝔫_dvd : 𝔫 ∣ finiteConductorModulus χ := Modulus.dvd_iff.mpr ⟨hdvd, Finset.Subset.refl _⟩
  have hexp_le (v : HeightOneSpectrum (𝓞 F)) : 𝔫.exponent v ≤ χ.conductorExponent v := by
    rw [← exponent_finiteConductorModulus χ v]; exact Modulus.exponent_mono h𝔫_dvd v
  have hex_lt : ∃ v₀ : HeightOneSpectrum (𝓞 F), 𝔫.exponent v₀ < χ.conductorExponent v₀ := by
    by_contra hall; push Not at hall
    have hle : 𝔣' ≤ χ.finiteConductor := fun y hy ↦
      Modulus.mem_finitePart_of_forall_mem_pow_exponent (finiteConductorModulus χ) fun v _ ↦ by
        rw [exponent_finiteConductorModulus χ v, ← le_antisymm (hexp_le v) (hall v)]
        exact Ideal.le_of_dvd (𝔫.pow_exponent_dvd_finitePart v) hy
    exact hne (le_antisymm hle (Ideal.le_of_dvd hdvd))
  obtain ⟨v₀, hv₀_lt⟩ := hex_lt
  set e' : ℕ := 𝔫.exponent v₀
  set e : ℕ := χ.conductorExponent v₀
  have hv₀_sup : v₀ ∈ (finiteConductorModulus χ).support :=
    (mem_support_finiteConductorModulus_iff χ v₀).mpr
      ((HeckeCharacter.dvd_finiteConductor_iff χ v₀).mpr
        (lt_of_le_of_lt (Nat.zero_le e') hv₀_lt).ne')
  have hnot_triv : ¬ ∀ u ∈ TauCeti.unitFiltration (v₀.adicCompletion F) e',
      χ.finiteComponent v₀ u = 1 := fun hall ↦
    not_le_of_gt hv₀_lt ((HeckeCharacter.conductorExponent_le_iff χ v₀ e').mpr hall)
  push Not at hnot_triv
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := hnot_triv
  obtain ⟨x, hx_cop, hx_e', hx_other, hx_approx⟩ :=
    exists_crt_approx_at_place χ hv₀_lt hu₀_mem
  set 𝔤 : Ideal (𝓞 F) :=
    ∏ v ∈ (finiteConductorModulus χ).support.erase v₀, v.asIdeal ^ χ.conductorExponent v
  have hx_𝔣' : x - 1 ∈ 𝔣' := by
    refine Modulus.mem_finitePart_of_forall_mem_pow_exponent 𝔫 fun v hv_dvd ↦ ?_
    rcases eq_or_ne v₀ v with rfl | hne_v
    · exact hx_e'
    · have hv_sup : v ∈ (finiteConductorModulus χ).support :=
        (mem_support_finiteConductorModulus_iff χ v).mpr (hv_dvd.trans hdvd)
      exact Ideal.pow_le_pow_right (hexp_le v) (Ideal.le_of_dvd
        (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hne_v.symm, hv_sup⟩)) hx_other)
  obtain ⟨ux, hux⟩ := (isUnit_mk_finiteConductor_iff χ x).mpr hx_cop
  refine ⟨ux, Units.ext ?_, fun h1 ↦ ?_⟩
  · rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, hux,
      Ideal.Quotient.factor_mk, Units.val_one, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk 𝔣'),
      ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hx_𝔣'
  · have hx0 : x ≠ 0 := fun h0 ↦ hx_cop v₀ hv₀_sup (h0 ▸ v₀.asIdeal.zero_mem)
    have hFx : finiteCondWeightRing χ x = 1 := by
      have hval := congrArg Units.val h1
      rwa [heckeFiniteUnitChar_apply_mk χ hux, Units.val_one] at hval
    rw [finiteCondWeightRing_apply_of_ne_zero χ hx0 hx_cop] at hFx
    have hprod_eq : (∏ v ∈ (finiteConductorModulus χ).support,
        χ.finiteComponent v (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom
          (Units.mk0 (x : F) (by exact_mod_cast hx0)))) = χ.finiteComponent v₀ u₀ := by
      rw [Finset.prod_eq_single v₀]
      · set ux0 : (v₀.adicCompletion F)ˣ :=
          Units.map (algebraMap F (v₀.adicCompletion F)).toMonoidHom
            (Units.mk0 (x : F) (by exact_mod_cast hx0))
        have hux0_val : (ux0 : v₀.adicCompletion F) =
            algebraMap (𝓞 F) (v₀.adicCompletion F) x := by
          simp only [ux0, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
            Units.val_mk0]
          exact (IsScalarTower.algebraMap_apply (𝓞 F) F (v₀.adicCompletion F) x).symm
        have hu₀_val : Valued.v (u₀ : v₀.adicCompletion F) = 1 :=
          ((HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff v₀).mp hu₀_mem).1
        have hquot : ux0 * u₀⁻¹ ∈ TauCeti.unitFiltration (v₀.adicCompletion F) e := by
          rw [HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff]
          have hxv1 : Valued.v (ux0 : v₀.adicCompletion F) = 1 := by
            rw [hux0_val, valued_algebraMap_ringOfIntegers]
            exact le_antisymm (v₀.intValuation_le_one x)
              (not_lt.mp ((v₀.intValuation_lt_one_iff_mem x).not.mpr (hx_cop v₀ hv₀_sup)))
          refine ⟨by simp [hxv1, hu₀_val], ?_⟩
          have hsub : ((ux0 * u₀⁻¹ : (v₀.adicCompletion F)ˣ) : v₀.adicCompletion F) - 1 =
              (algebraMap (𝓞 F) (v₀.adicCompletion F) x - (u₀ : v₀.adicCompletion F)) /
                (u₀ : v₀.adicCompletion F) := by
            simp only [Units.val_mul, Units.val_inv_eq_inv_val, hux0_val]
            field_simp [u₀.ne_zero]
          rw [hsub, map_div₀, hu₀_val, div_one]; exact hx_approx
        have h1' := χ.finiteComponent_eq_one_of_mem_unitFiltration hquot
        rw [map_mul, map_inv] at h1'; exact eq_of_mul_inv_eq_one h1'
      · intro v hv hne_v
        exact finiteComponent_algebraMap_eq_one_of_sub_one_mem χ hx0 (hx_cop v hv)
          (Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hne_v, hv⟩)) hx_other)
      · intro h; exact absurd hv₀_sup h
    rw [hprod_eq] at hFx; exact hu₀_ne (inv_eq_one.mp (Units.ext hFx))

/-! ### 2. General Hecke Gauss sums -/

@[instance_reducible]
private def quotFintype (𝔣 : Ideal (𝓞 F)) (h𝔣 : 𝔣 ≠ ⊥) : Fintype (𝓞 F ⧸ 𝔣) :=
  let _ : Finite (𝓞 F ⧸ 𝔣) := Ring.HasFiniteQuotients.finiteQuotient h𝔣
  Fintype.ofFinite (𝓞 F ⧸ 𝔣)

/-- The **Hecke Gauss sum** `τ(χ, y)` attached to a Hecke character `χ : HeckeCharacter F` and
`y ∈ FractionalIdeal.dual ℤ ℚ χ.finiteConductor`:
`∑ x ∈ (𝓞 F ⧸ 𝔣)ˣ, χ_f(x) * exp(2πi Tr_{F/ℚ}(x y))`. -/
def heckeGaussSum (χ : HeckeCharacter F) (y : F)
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (χ.finiteConductor : FractionalIdeal (𝓞 F)⁰ F)) : ℂ :=
  ∑ᶠ x : (𝓞 F ⧸ χ.finiteConductor)ˣ,
    (heckeFiniteUnitChar χ x : ℂ) * traceAddChar χ.finiteConductor y hy x

/-- Definitional expansion of `heckeGaussSum`. -/
theorem heckeGaussSum_def (χ : HeckeCharacter F) (y : F)
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (χ.finiteConductor : FractionalIdeal (𝓞 F)⁰ F)) :
    heckeGaussSum χ y hy = ∑ᶠ x : (𝓞 F ⧸ χ.finiteConductor)ˣ,
      (heckeFiniteUnitChar χ x : ℂ) * traceAddChar χ.finiteConductor y hy x :=
  (rfl)

/-- Expressing `heckeGaussSum` as a `Finset` sum over `(𝓞 F ⧸ χ.finiteConductor)ˣ`. -/
theorem heckeGaussSum_eq_sum (χ : HeckeCharacter F)
    [Fintype (𝓞 F ⧸ χ.finiteConductor)ˣ] (y : F)
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (χ.finiteConductor : FractionalIdeal (𝓞 F)⁰ F)) :
    heckeGaussSum χ y hy =
      ∑ x : (𝓞 F ⧸ χ.finiteConductor)ˣ,
        (heckeFiniteUnitChar χ x : ℂ) * traceAddChar χ.finiteConductor y hy x := by
  rw [heckeGaussSum, finsum_eq_sum_of_fintype]

/-- `heckeGaussSum` agrees with Mathlib's finite-ring `gaussSum` of `heckeFiniteMulChar` and
`traceAddChar`. -/
theorem heckeGaussSum_eq_gaussSum (χ : HeckeCharacter F)
    [Fintype (𝓞 F ⧸ χ.finiteConductor)] (y : F)
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (χ.finiteConductor : FractionalIdeal (𝓞 F)⁰ F)) :
    heckeGaussSum χ y hy =
      gaussSum (heckeFiniteMulChar χ) (traceAddChar χ.finiteConductor y hy) := by
  classical
  rw [heckeGaussSum_eq_sum, gaussSum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun a : 𝓞 F ⧸ χ.finiteConductor ↦ IsUnit a)]
  have hzero :
      ∑ a ∈ Finset.univ.filter (fun a : 𝓞 F ⧸ χ.finiteConductor ↦ ¬ IsUnit a),
        heckeFiniteMulChar χ a * traceAddChar χ.finiteConductor y hy a = 0 :=
    Finset.sum_eq_zero fun a ha ↦ by
      rw [MulChar.map_nonunit _ (Finset.mem_filter.mp ha).2, zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun (u : (𝓞 F ⧸ χ.finiteConductor)ˣ) _ ↦ (u : 𝓞 F ⧸ _))
    (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩)
    (fun _ _ _ _ h ↦ Units.ext h)
    (fun a ha ↦ ⟨(Finset.mem_filter.mp ha).2.unit, Finset.mem_univ _,
      (Finset.mem_filter.mp ha).2.unit_spec⟩)
    (fun u _ ↦ by rw [heckeFiniteMulChar_coe_unit])

/-- Well-definedness of `heckeGaussSum`: shifting `y` by an element of `𝔇⁻¹` does not change the
Gauss sum. -/
theorem heckeGaussSum_eq_of_sub_mem_dual_one (χ : HeckeCharacter F) {y₁ y₂ : F}
    (hy₁ : y₁ ∈ FractionalIdeal.dual ℤ ℚ (χ.finiteConductor : FractionalIdeal (𝓞 F)⁰ F))
    (hy₂ : y₂ ∈ FractionalIdeal.dual ℤ ℚ (χ.finiteConductor : FractionalIdeal (𝓞 F)⁰ F))
    (hdiff : y₁ - y₂ ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    heckeGaussSum χ y₁ hy₁ = heckeGaussSum χ y₂ hy₂ := by
  simp only [heckeGaussSum, (traceAddChar_eq_iff hy₁ hy₂).mpr hdiff]

/-- When `χ.finiteConductor = ⊤`, the Gauss sum `heckeGaussSum χ y hy` is identically `1`. -/
theorem heckeGaussSum_eq_one_of_finiteConductor_eq_top {χ : HeckeCharacter F}
    (h𝔣 : χ.finiteConductor = ⊤) (y : F)
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (χ.finiteConductor : FractionalIdeal (𝓞 F)⁰ F)) :
    heckeGaussSum χ y hy = 1 := by
  have hsub : Subsingleton (𝓞 F ⧸ χ.finiteConductor) := by rw [h𝔣]; infer_instance
  let _ : Fintype (𝓞 F ⧸ χ.finiteConductor)ˣ := Fintype.ofSubsingleton 1
  rw [heckeGaussSum_eq_sum]
  have huniv : Finset.univ = ({1} : Finset (𝓞 F ⧸ χ.finiteConductor)ˣ) :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun x _ ↦ Subsingleton.elim x 1⟩
  rw [huniv, Finset.sum_singleton]
  have h10 : (1 : (𝓞 F ⧸ χ.finiteConductor)ˣ).1 = 0 := Subsingleton.elim _ _
  rw [map_one, Units.val_one, one_mul, h10, AddChar.map_zero_eq_one]

private theorem gaussSum_heckeFiniteMulChar_eq_zero_of_not_isPrimitive (χ : HeckeCharacter F)
    [Fintype (𝓞 F ⧸ χ.finiteConductor)]
    {ψ : AddChar (𝓞 F ⧸ χ.finiteConductor) ℂ} (hψ : ¬ ψ.IsPrimitive) :
    gaussSum (heckeFiniteMulChar χ) ψ = 0 := by
  classical
  let 𝔣 := χ.finiteConductor
  simp only [AddChar.IsPrimitive, not_forall, not_ne_iff] at hψ
  obtain ⟨a, ha_ne, hshift⟩ := hψ
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hr_not : r ∉ 𝔣 := fun hr ↦ ha_ne (Ideal.Quotient.eq_zero_iff_mem.mpr hr)
  let 𝔣' : Ideal (𝓞 F) := 𝔣 ⊔ Ideal.span {r}
  have hdvd : 𝔣' ∣ 𝔣 := Ideal.dvd_iff_le.mpr le_sup_left
  have hne : 𝔣' ≠ 𝔣 := fun heq ↦
    hr_not (heq ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self r))
  have hψ_triv : ∀ z ∈ 𝔣', ψ (Ideal.Quotient.mk 𝔣 z) = 1 := by
    intro z hz
    obtain ⟨f, hf, c, hc, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hc
    rw [map_add, AddChar.map_add_eq_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hf,
      AddChar.map_zero_eq_one, one_mul, map_mul]
    exact DFunLike.congr_fun hshift (Ideal.Quotient.mk 𝔣 s)
  obtain ⟨u, hu1, hu_ne⟩ := exists_ker_factor_heckeFiniteUnitChar_ne_one χ hdvd hne
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (u : 𝓞 F ⧸ 𝔣)
  have hs_sub : s - 1 ∈ 𝔣' := by
    have hfac : Ideal.Quotient.factor (Ideal.le_of_dvd hdvd) (Ideal.Quotient.mk 𝔣 s) = 1 := by
      have hval := congrArg Units.val hu1
      simpa only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, ← hs,
        Units.val_one] using hval
    rw [Ideal.Quotient.factor_mk] at hfac
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_one, hfac, sub_self])
  have hψ_fix : ψ.mulShift (u : 𝓞 F ⧸ 𝔣) = ψ := by
    ext x
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [AddChar.mulShift_apply, ← hs, ← map_mul, show s * t = (s - 1) * t + t by ring,
      map_add, AddChar.map_add_eq_mul, hψ_triv _ (𝔣'.mul_mem_right t hs_sub), one_mul]
  have hmul : heckeFiniteMulChar χ (u : 𝓞 F ⧸ 𝔣) * gaussSum (heckeFiniteMulChar χ) ψ =
      gaussSum (heckeFiniteMulChar χ) ψ := by
    conv_lhs => rw [← hψ_fix]
    exact gaussSum_mulShift (heckeFiniteMulChar χ) ψ u
  exact eq_zero_of_mul_eq_self_left
    (by rw [heckeFiniteMulChar_coe_unit]; exact fun h ↦ hu_ne (Units.ext h)) hmul

private theorem gaussSum_heckeFiniteMulChar_mulShift (χ : HeckeCharacter F)
    [Fintype (𝓞 F ⧸ χ.finiteConductor)]
    (ψ : AddChar (𝓞 F ⧸ χ.finiteConductor) ℂ) (a : 𝓞 F ⧸ χ.finiteConductor) :
    gaussSum (heckeFiniteMulChar χ) (ψ.mulShift a) =
      (heckeFiniteMulChar χ)⁻¹ a * gaussSum (heckeFiniteMulChar χ) ψ := by
  by_cases ha : IsUnit a
  · rw [← ha.unit_spec]
    exact gaussSum_mulShift_eq (heckeFiniteMulChar χ) ψ ha.unit
  · rw [MulChar.map_nonunit _ ha, zero_mul]
    exact gaussSum_heckeFiniteMulChar_eq_zero_of_not_isPrimitive χ
      (AddChar.not_isPrimitive_mulShift ψ ha)

private theorem star_gaussSum_heckeFiniteMulChar {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    [Fintype (𝓞 F ⧸ χ.finiteConductor)] (ψ : AddChar (𝓞 F ⧸ χ.finiteConductor) ℂ) :
    star (gaussSum (heckeFiniteMulChar χ) ψ) = gaussSum (heckeFiniteMulChar χ)⁻¹ ψ⁻¹ := by
  rw [gaussSum, gaussSum, star_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [star_mul', heckeFiniteMulChar_star hχ x]
  have hψ : star (ψ x) = ψ⁻¹ x := by
    rw [AddChar.inv_apply, Complex.star_def, AddChar.map_neg_eq_inv]
    have hpow : (ψ x) ^ Fintype.card (𝓞 F ⧸ χ.finiteConductor) = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
    have hnorm : ‖ψ x‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp
        (by rw [← norm_pow, hpow, norm_one])
    exact (Complex.inv_eq_conj hnorm).symm
  rw [hψ, mul_comm]

private theorem gaussSum_heckeFiniteMulChar_mul_inv {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    [Fintype (𝓞 F ⧸ χ.finiteConductor)]
    {ψ : AddChar (𝓞 F ⧸ χ.finiteConductor) ℂ} (hψ : ψ.IsPrimitive) :
    gaussSum (heckeFiniteMulChar χ) ψ * gaussSum (heckeFiniteMulChar χ)⁻¹ ψ⁻¹ =
      (Ideal.absNorm χ.finiteConductor : ℂ) := by
  classical
  let R := 𝓞 F ⧸ χ.finiteConductor
  let χf := heckeFiniteMulChar χ
  have hstar (a : R) : star (gaussSum χf (ψ.mulShift a)) = gaussSum χf⁻¹ (ψ⁻¹.mulShift a) := by
    rw [star_gaussSum_heckeFiniteMulChar hχ]
    congr 1; ext x; simp [AddChar.inv_apply, AddChar.mulShift_apply]
  have hLHS : ∑ a : R, gaussSum χf (ψ.mulShift a) * star (gaussSum χf (ψ.mulShift a)) =
      (Fintype.card Rˣ : ℂ) * (gaussSum χf ψ * gaussSum χf⁻¹ ψ⁻¹) := by
    calc _ = (∑ a : R, χf⁻¹ a * star (χf⁻¹ a)) * (gaussSum χf ψ * star (gaussSum χf ψ)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [gaussSum_heckeFiniteMulChar_mulShift χ ψ a, star_mul]; ring
      _ = (∑ a : R, (1 : MulChar R ℂ) a) * (gaussSum χf ψ * gaussSum χf⁻¹ ψ⁻¹) := by
            rw [star_gaussSum_heckeFiniteMulChar hχ]; congr 1
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            have hst : star (χf⁻¹ a) = χf a := by rw [← heckeFiniteMulChar_star hχ a, star_star]
            rw [hst, ← MulChar.mul_apply, inv_mul_cancel]
      _ = (Fintype.card Rˣ : ℂ) * (gaussSum χf ψ * gaussSum χf⁻¹ ψ⁻¹) := by
            rw [MulChar.sum_one_eq_card_units]
  have hRHS : ∑ a : R, gaussSum χf (ψ.mulShift a) * star (gaussSum χf (ψ.mulShift a)) =
      (Fintype.card Rˣ : ℂ) * (Fintype.card R : ℂ) := by
    calc _ = ∑ a : R, (∑ x : R, χf x * ψ (a * x)) * (∑ y : R, χf⁻¹ y * ψ⁻¹ (a * y)) :=
            Finset.sum_congr rfl fun a _ ↦ by
              rw [hstar a, gaussSum, gaussSum]; simp only [AddChar.mulShift_apply]; rfl
      _ = ∑ x : R, ∑ y : R, χf x * χf⁻¹ y * ∑ a : R, ψ (a * (x - y)) := by
            simp_rw [Finset.sum_mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [AddChar.inv_apply, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]; ring
      _ = ∑ x : R, χf x * χf⁻¹ x * (Fintype.card R : ℂ) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hinner (y : R) : χf x * χf⁻¹ y * ∑ a : R, ψ (a * (x - y)) =
                if x = y then χf x * χf⁻¹ x * (Fintype.card R : ℂ) else 0 := by
              rw [AddChar.sum_mulShift (x - y) hψ, sub_eq_zero]
              by_cases hxy : x = y
              · subst hxy; simp
              · simp [hxy]
            simp_rw [hinner]; rw [Finset.sum_ite_eq Finset.univ x]; simp
      _ = (∑ x : R, (1 : MulChar R ℂ) x) * (Fintype.card R : ℂ) := by
            rw [← Finset.sum_mul]; congr 1
            refine Finset.sum_congr rfl fun x _ ↦ by rw [← MulChar.mul_apply, mul_inv_cancel]
      _ = (Fintype.card Rˣ : ℂ) * (Fintype.card R : ℂ) := by rw [MulChar.sum_one_eq_card_units]
  have heq : gaussSum χf ψ * gaussSum χf⁻¹ ψ⁻¹ = (Fintype.card R : ℂ) :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') (hLHS.symm.trans hRHS)
  rw [heq, Fintype.card_eq_nat_card, Ideal.absNorm_eq_natCard]

/-- **Primitivity vanishing for `heckeGaussSum`**: if `traceAddChar χ.finiteConductor y hy` is not
primitive, then `heckeGaussSum χ y hy = 0`. -/
theorem heckeGaussSum_eq_zero_of_not_isPrimitive (χ : HeckeCharacter F) {y : F}
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (χ.finiteConductor : FractionalIdeal (𝓞 F)⁰ F))
    (hnot : ¬ (traceAddChar χ.finiteConductor y hy).IsPrimitive) :
    heckeGaussSum χ y hy = 0 := by
  let _ : Fintype (𝓞 F ⧸ χ.finiteConductor) :=
    quotFintype χ.finiteConductor χ.finiteConductor_ne_bot
  rw [heckeGaussSum_eq_gaussSum]
  exact gaussSum_heckeFiniteMulChar_eq_zero_of_not_isPrimitive χ hnot

/-- **Full separability of `heckeGaussSum`**: for every `b : 𝓞 F` and every
`y ∈ FractionalIdeal.dual ℤ ℚ χ.finiteConductor`,
`heckeGaussSum χ (b * y) = (heckeFiniteMulChar χ)⁻¹ (b mod 𝔣) * heckeGaussSum χ y`. -/
theorem heckeGaussSum_mul (χ : HeckeCharacter F) {y : F}
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (χ.finiteConductor : FractionalIdeal (𝓞 F)⁰ F))
    (b : 𝓞 F) :
    heckeGaussSum χ (algebraMap (𝓞 F) F b * y) (algebraMap_mul_mem_dual hy b) =
      (heckeFiniteMulChar χ)⁻¹ (Ideal.Quotient.mk χ.finiteConductor b) *
        heckeGaussSum χ y hy := by
  let _ : Fintype (𝓞 F ⧸ χ.finiteConductor) :=
    quotFintype χ.finiteConductor χ.finiteConductor_ne_bot
  rw [heckeGaussSum_eq_gaussSum, heckeGaussSum_eq_gaussSum, ← traceAddChar_mulShift hy b]
  exact gaussSum_heckeFiniteMulChar_mulShift χ (traceAddChar χ.finiteConductor y hy)
    (Ideal.Quotient.mk χ.finiteConductor b)

/-- **Unit equivariance of `heckeGaussSum`**: scaling `y` by an algebraic integer `a` with unit
residue `u = a mod 𝔣` multiplies `heckeGaussSum χ y` by `(heckeFiniteUnitChar χ u)⁻¹`. -/
theorem heckeGaussSum_mul_of_isUnit (χ : HeckeCharacter F) {y : F}
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (χ.finiteConductor : FractionalIdeal (𝓞 F)⁰ F))
    {a : 𝓞 F} {u : (𝓞 F ⧸ χ.finiteConductor)ˣ}
    (hu : (u : 𝓞 F ⧸ χ.finiteConductor) = Ideal.Quotient.mk χ.finiteConductor a) :
    heckeGaussSum χ (algebraMap (𝓞 F) F a * y) (algebraMap_mul_mem_dual hy a) =
      ((heckeFiniteUnitChar χ u)⁻¹ : ℂˣ) * heckeGaussSum χ y hy := by
  rw [heckeGaussSum_mul χ hy a, ← hu, MulChar.inv_apply, Ring.inverse_unit,
    heckeFiniteMulChar_coe_unit, map_inv]

/-- **Exact squared norm of `heckeGaussSum`**: for any unitary `χ` (`χ.shift = 0`) and any
primitive `y ∈ dual 𝔣`, `‖heckeGaussSum χ y hy‖ ^ 2 = Ideal.absNorm χ.finiteConductor`. -/
theorem norm_heckeGaussSum_sq {χ : HeckeCharacter F} (hχ : χ.shift = 0) {y : F}
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (χ.finiteConductor : FractionalIdeal (𝓞 F)⁰ F))
    (hprim : (traceAddChar χ.finiteConductor y hy).IsPrimitive) :
    ‖heckeGaussSum χ y hy‖ ^ 2 = (Ideal.absNorm χ.finiteConductor : ℝ) := by
  let _ : Fintype (𝓞 F ⧸ χ.finiteConductor) :=
    quotFintype χ.finiteConductor χ.finiteConductor_ne_bot
  rw [heckeGaussSum_eq_gaussSum]
  have hprod := gaussSum_heckeFiniteMulChar_mul_inv hχ hprim
  rw [← star_gaussSum_heckeFiniteMulChar hχ, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq] at hprod
  exact_mod_cast hprod

/-- **Exact norm of `heckeGaussSum`**: for any unitary `χ` (`χ.shift = 0`) and any primitive
`y ∈ dual 𝔣`, `‖heckeGaussSum χ y hy‖ = √(Ideal.absNorm χ.finiteConductor)`. -/
theorem norm_heckeGaussSum {χ : HeckeCharacter F} (hχ : χ.shift = 0) {y : F}
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (χ.finiteConductor : FractionalIdeal (𝓞 F)⁰ F))
    (hprim : (traceAddChar χ.finiteConductor y hy).IsPrimitive) :
    ‖heckeGaussSum χ y hy‖ = Real.sqrt (Ideal.absNorm χ.finiteConductor : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_heckeGaussSum_sq hχ hy hprim]

/-- Nonvanishing of `heckeGaussSum` at any primitive `y ∈ dual 𝔣` for unitary `χ`. -/
theorem heckeGaussSum_ne_zero {χ : HeckeCharacter F} (hχ : χ.shift = 0) {y : F}
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (χ.finiteConductor : FractionalIdeal (𝓞 F)⁰ F))
    (hprim : (traceAddChar χ.finiteConductor y hy).IsPrimitive) :
    heckeGaussSum χ y hy ≠ 0 := by
  intro h0
  have hsq := norm_heckeGaussSum_sq hχ hy hprim
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  have hpos : (0 : ℝ) < (Ideal.absNorm χ.finiteConductor : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero
      (Ideal.absNorm_eq_zero_iff.not.mpr χ.finiteConductor_ne_bot))
  linarith

/-! ### 3. Inversion of archimedean parameters, root number, and dual Gauss-sum identity -/

/-- Inversion preserves the real parity tuple `heckeRealParity`. -/
@[simp] theorem heckeRealParity_inv (χ : HeckeCharacter F) :
    heckeRealParity χ⁻¹ = heckeRealParity χ :=
  funext fun _ ↦ by simp [heckeRealParity_def, HeckeCharacter.infinityType_inv]
/-- Inversion negates the complex angular frequency tuple `heckeComplexFreq`. -/
@[simp] theorem heckeComplexFreq_inv (χ : HeckeCharacter F) :
    heckeComplexFreq χ⁻¹ = -heckeComplexFreq χ :=
  funext fun _ ↦ by simp [heckeComplexFreq_def, HeckeCharacter.infinityType_inv]
/-- Inversion negates the raw imaginary exponent `heckeRawIm`. -/
@[simp] theorem heckeRawIm_inv (χ : HeckeCharacter F) (w : InfinitePlace F) :
    heckeRawIm χ⁻¹ w = -heckeRawIm χ w := by
  rw [heckeRawIm_def, heckeRawIm_def]
  split_ifs with hw <;> simp [HeckeCharacter.infinityType_inv, neg_div]
/-- Inversion negates the average imaginary shift `heckeAvgImShift`. -/
@[simp] theorem heckeAvgImShift_inv (χ : HeckeCharacter F) :
    heckeAvgImShift χ⁻¹ = -heckeAvgImShift χ := by
  rw [heckeAvgImShift_def, heckeAvgImShift_def]
  simp_rw [heckeRawIm_inv, mul_neg, Finset.sum_neg_distrib, neg_div]
/-- Inversion negates the normalized imaginary exponent tuple `heckeImagExp`. -/
@[simp] theorem heckeImagExp_inv (χ : HeckeCharacter F) :
    heckeImagExp χ⁻¹ = -heckeImagExp χ :=
  funext fun _ ↦ by
    simp only [Pi.neg_apply, heckeImagExp_def, heckeAvgImShift_inv, heckeRawIm_inv]; ring
/-- Inversion preserves the total harmonic degree `harmonicDeg`. -/
theorem harmonicDeg_hecke_inv (χ : HeckeCharacter F) :
    harmonicDeg (heckeRealParity χ⁻¹) (heckeComplexFreq χ⁻¹) =
      harmonicDeg (heckeRealParity χ) (heckeComplexFreq χ) := by
  rw [harmonicDeg_eq_sum_add_sum, harmonicDeg_eq_sum_add_sum, heckeRealParity_inv,
    heckeComplexFreq_inv]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp
/-- The trivial Hecke character has trivial real parity tuple. -/
@[simp] theorem heckeRealParity_one : heckeRealParity (1 : HeckeCharacter F) = fun _ ↦ false :=
  funext fun _ ↦ by simp [heckeRealParity_def, HeckeCharacter.infinityType_one]
/-- The trivial Hecke character has zero complex angular frequencies. -/
@[simp] theorem heckeComplexFreq_one : heckeComplexFreq (1 : HeckeCharacter F) = fun _ ↦ 0 :=
  funext fun _ ↦ by simp [heckeComplexFreq_def, HeckeCharacter.infinityType_one]
/-- The trivial Hecke character has zero normalized imaginary exponents. -/
@[simp] theorem heckeImagExp_one : heckeImagExp (1 : HeckeCharacter F) = fun _ ↦ 0 :=
  funext fun _ ↦ by
    simp [heckeImagExp_def, heckeAvgImShift_one, heckeRawIm_def, HeckeCharacter.infinityType_one]
/-- The trivial Hecke character has harmonic degree `0`. -/
theorem harmonicDeg_hecke_one :
    harmonicDeg (heckeRealParity (1 : HeckeCharacter F))
      (heckeComplexFreq (1 : HeckeCharacter F)) = 0 := by
  rw [harmonicDeg_eq_sum_add_sum, heckeRealParity_one, heckeComplexFreq_one]; simp

private theorem mixedEmbedding_norm_ne_zero (x : Fˣ) :
    mixedEmbedding.norm (mixedEmbedding F (x : F)) ≠ 0 := by
  rw [mixedEmbedding.norm_ne_zero_iff]
  intro w; rw [normAtPlace_apply]; exact (map_ne_zero w).mpr x.ne_zero
private theorem archChar_mixedEmbedding_ne_zero (p : {w : InfinitePlace F // w.IsReal} → Bool)
    (m : {w : InfinitePlace F // w.IsComplex} → ℤ) (v : InfinitePlace F → ℝ) (x : Fˣ) :
    archChar p m v (mixedEmbedding F (x : F)) ≠ 0 :=
  norm_ne_zero_iff.mp <| by
    rw [norm_archChar p m v (mixedEmbedding_norm_ne_zero x)]; exact one_ne_zero

private theorem archChar_hecke_inv {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) (x : Fˣ) :
    archChar (heckeRealParity χ⁻¹) (heckeComplexFreq χ⁻¹) (heckeImagExp χ⁻¹)
        (mixedEmbedding F (x : F)) =
      (archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
        (mixedEmbedding F (x : F)))⁻¹ := by
  have hχ' : χ⁻¹.shift = 0 := by simp [hχ]
  have havg' : heckeAvgImShift χ⁻¹ = 0 := by simp [havg]
  rw [← prod_infiniteComponent_inv_eq_archChar hχ' havg' x,
    ← prod_infiniteComponent_inv_eq_archChar hχ havg x, ← Units.val_inv_eq_inv_val, inv_inv]
  congr 1; rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [HeckeCharacter.infiniteComponent_inv]; rfl

private theorem archChar_neg_one (p : {w : InfinitePlace F // w.IsReal} → Bool)
    (m : {w : InfinitePlace F // w.IsComplex} → ℤ) (v : InfinitePlace F → ℝ) :
    archChar p m v (mixedEmbedding F (-1 : F)) = (-1 : ℂ) ^ harmonicDeg p m := by
  have hnorm (w : InfinitePlace F) : normAtPlace w (mixedEmbedding F (-1 : F)) = 1 := by
    rw [normAtPlace_apply]
    change w.1 (-1) = 1
    rw [w.1.map_neg, map_one]
  rw [archChar_def, harmonicPoly_def, harmonicDeg_eq_sum_add_sum, pow_add]
  have hprod1 : (∏ w : InfinitePlace F,
      (normAtPlace w (mixedEmbedding F (-1 : F)) : ℂ) ^
        (-(harmonicPlaceDeg p m w : ℂ) + Complex.I * (mult w : ℂ) * (v w : ℂ))) = 1 :=
    Finset.prod_eq_one fun w _ ↦ by rw [hnorm w, Complex.ofReal_one, Complex.one_cpow]
  rw [hprod1, mul_one]
  congr 1
  · rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    have hre : (mixedEmbedding F (-1 : F)).1 w = -1 := by simp [mixedEmbedding]
    rw [hre]; cases p w <;> simp
  · rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    have hco : (mixedEmbedding F (-1 : F)).2 w = -1 := by simp [mixedEmbedding]
    rw [hco]; split_ifs <;> simp

private theorem heckeFiniteUnitChar_neg_one {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) :
    (heckeFiniteUnitChar χ (-1) : ℂ) =
      (-1 : ℂ) ^ harmonicDeg (heckeRealParity χ) (heckeComplexFreq χ) := by
  have hneg_cop : ∀ v ∈ (finiteConductorModulus χ).support, (-1 : 𝓞 F) ∉ v.asIdeal :=
    fun v _ hmem ↦ v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one.neg)
  have hneg_prin : toPrincipalIdeal (𝓞 F) F (-1 : Fˣ) = 1 := by
    rw [toPrincipalIdeal_eq_iff, Units.val_one]
    change FractionalIdeal.spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F (-1 : 𝓞 F)) = 1
    rw [← FractionalIdeal.coeIdeal_span_singleton,
      Ideal.span_singleton_eq_top.mpr isUnit_one.neg, FractionalIdeal.coeIdeal_top]
  have hneg_mem : toPrincipalIdeal (𝓞 F) F (-1 : Fˣ) ∈ idealsPrimeTo (finiteConductorModulus χ) :=
    by rw [hneg_prin]; exact Subgroup.one_mem _
  have hid := idealCharacter_apply_toPrincipalIdeal_general χ (-1 : Fˣ) hneg_mem
  have h1 : (χ.idealCharacter ⟨toPrincipalIdeal (𝓞 F) F (-1 : Fˣ), hneg_mem⟩ : ℂ) = 1 := by
    have heq : (⟨toPrincipalIdeal (𝓞 F) F (-1 : Fˣ), hneg_mem⟩ :
        idealsPrimeTo (finiteConductorModulus χ)) = 1 := Subtype.ext hneg_prin
    rw [heq, map_one, Units.val_one]
  have hfin : (heckeFiniteUnitChar χ (-1) : ℂ) =
      ((∏ v ∈ (finiteConductorModulus χ).support,
        χ.finiteComponent v (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom
          (-1 : Fˣ)))⁻¹ : ℂˣ) := by
    have hmk : ((-1 : (𝓞 F ⧸ χ.finiteConductor)ˣ) : 𝓞 F ⧸ χ.finiteConductor) =
        Ideal.Quotient.mk χ.finiteConductor (-1 : 𝓞 F) := by simp
    rw [heckeFiniteUnitChar_apply_mk χ hmk,
      finiteCondWeightRing_apply_of_ne_zero χ (neg_ne_zero.mpr one_ne_zero) hneg_cop]
    congr 2; refine Finset.prod_congr rfl fun v _ ↦ ?_; congr 1; apply Units.ext; simp
  have hmul : (heckeFiniteUnitChar χ (-1) : ℂ) *
      (-1 : ℂ) ^ harmonicDeg (heckeRealParity χ) (heckeComplexFreq χ) = 1 := by
    rw [hfin, ← archChar_neg_one (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)]
    change _ * archChar _ _ _ (mixedEmbedding F ((-1 : Fˣ) : F)) = 1
    rw [← prod_infiniteComponent_inv_eq_archChar hχ havg (-1 : Fˣ), ← Units.val_mul, ← hid, h1]
  have hsq : ((-1 : ℂ) ^ harmonicDeg (heckeRealParity χ) (heckeComplexFreq χ)) *
      ((-1 : ℂ) ^ harmonicDeg (heckeRealParity χ) (heckeComplexFreq χ)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  exact mul_right_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (hmul.trans hsq.symm)

private theorem heckeGaussSum_inv_eq_gaussSum_inv (χ : HeckeCharacter F)
    [Fintype (𝓞 F ⧸ χ.finiteConductor)] {y : F}
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (χ.finiteConductor : FractionalIdeal (𝓞 F)⁰ F))
    (hy' : y ∈ FractionalIdeal.dual ℤ ℚ (χ⁻¹.finiteConductor : FractionalIdeal (𝓞 F)⁰ F) := by
      rwa [HeckeCharacter.finiteConductor_inv]) :
    heckeGaussSum χ⁻¹ y hy' =
      gaussSum (heckeFiniteMulChar χ)⁻¹ (traceAddChar χ.finiteConductor y hy) := by
  let e : 𝓞 F ⧸ χ⁻¹.finiteConductor ≃+* 𝓞 F ⧸ χ.finiteConductor :=
    Ideal.quotEquivOfEq (HeckeCharacter.finiteConductor_inv χ)
  let _ : Fintype (𝓞 F ⧸ χ⁻¹.finiteConductor) := Fintype.ofEquiv _ e.symm.toEquiv
  rw [heckeGaussSum_eq_gaussSum, gaussSum, gaussSum]
  refine Fintype.sum_equiv e.toEquiv _ _ fun x ↦ ?_
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  have he : e.toEquiv (Ideal.Quotient.mk χ⁻¹.finiteConductor r) =
      Ideal.Quotient.mk χ.finiteConductor r := rfl
  rw [he, heckeFiniteMulChar_mk, finiteCondWeightRing_inv, traceAddChar_mk, traceAddChar_mk]

private theorem conj_heckeGaussSum {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) {y : F}
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (χ.finiteConductor : FractionalIdeal (𝓞 F)⁰ F))
    (hy' : y ∈ FractionalIdeal.dual ℤ ℚ (χ⁻¹.finiteConductor : FractionalIdeal (𝓞 F)⁰ F) := by
      rwa [HeckeCharacter.finiteConductor_inv]) :
    starRingEnd ℂ (heckeGaussSum χ y hy) =
      (-1 : ℂ) ^ harmonicDeg (heckeRealParity χ) (heckeComplexFreq χ) *
        heckeGaussSum χ⁻¹ y hy' := by
  let _ : Fintype (𝓞 F ⧸ χ.finiteConductor) :=
    quotFintype χ.finiteConductor χ.finiteConductor_ne_bot
  have hneg_mem : -y ∈ FractionalIdeal.dual ℤ ℚ
      (χ.finiteConductor : FractionalIdeal (𝓞 F)⁰ F) := neg_mem_dual hy
  have hneg_mem' : -y ∈ FractionalIdeal.dual ℤ ℚ
      (χ⁻¹.finiteConductor : FractionalIdeal (𝓞 F)⁰ F) := by
    rwa [HeckeCharacter.finiteConductor_inv]
  have h1 : starRingEnd ℂ (heckeGaussSum χ y hy) = heckeGaussSum χ⁻¹ (-y) hneg_mem' := by
    rw [heckeGaussSum_eq_gaussSum, ← Complex.star_def, star_gaussSum_heckeFiniteMulChar hχ,
      ← traceAddChar_neg hy, heckeGaussSum_inv_eq_gaussSum_inv χ hneg_mem hneg_mem']
  have h2 : heckeGaussSum χ⁻¹ (-y) hneg_mem' =
      (heckeFiniteUnitChar χ (-1) : ℂ) * heckeGaussSum χ⁻¹ y hy' := by
    have heq : heckeGaussSum χ⁻¹ (-y) hneg_mem' =
        heckeGaussSum χ⁻¹ (algebraMap (𝓞 F) F (-1) * y) (algebraMap_mul_mem_dual hy' (-1)) := by
      congr 1; simp
    rw [heq, heckeGaussSum_mul χ⁻¹ hy' (-1)]; congr 1
    have hmk : Ideal.Quotient.mk χ.finiteConductor (-1 : 𝓞 F) =
        ((-1 : (𝓞 F ⧸ χ.finiteConductor)ˣ) : 𝓞 F ⧸ χ.finiteConductor) := by simp
    have hmk' : Ideal.Quotient.mk χ⁻¹.finiteConductor (-1 : 𝓞 F) =
        ((-1 : (𝓞 F ⧸ χ⁻¹.finiteConductor)ˣ) : 𝓞 F ⧸ χ⁻¹.finiteConductor) := by simp
    rw [hmk', MulChar.inv_apply, Ring.inverse_unit, heckeFiniteMulChar_coe_unit,
      map_inv, Units.val_inv_eq_inv_val, ← heckeFiniteMulChar_coe_unit, ← hmk',
      heckeFiniteMulChar_mk, finiteCondWeightRing_inv, hmk, MulChar.inv_apply, Ring.inverse_unit,
      heckeFiniteMulChar_coe_unit, map_inv, Units.val_inv_eq_inv_val, inv_inv]
  rw [h1, h2, heckeFiniteUnitChar_neg_one hχ havg]

private theorem heckeMultiplicativeWeight_inv_eq_inv {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    {𝔟 : Ideal (𝓞 F)} (hcop : (finiteConductorModulus χ).IsCoprimeTo 𝔟) :
    heckeMultiplicativeWeight χ⁻¹ 𝔟 = (heckeMultiplicativeWeight χ 𝔟)⁻¹ := by
  have h1 := congrArg (fun w : UnitaryIdealWeight F ↦ w.1 𝔟) (unitaryHeckeWeight_inv χ hχ)
  simp only [val_unitaryHeckeWeight, UnitaryIdealWeight.val_conj,
    MultiplicativeIdealWeight.conj_apply] at h1
  rw [h1]
  have hnorm : ‖heckeMultiplicativeWeight χ 𝔟‖ = 1 := by
    rw [heckeMultiplicativeWeight_apply_of_isCoprimeTo χ hcop]
    exact norm_idealCharacter_apply hχ _
  exact (Complex.inv_eq_conj hnorm).symm

private theorem heckeGaussSum_mul_ratio_of_primeTo (χ : HeckeCharacter F)
    (htop : χ.finiteConductor ≠ ⊤) {q y₁ y₂ : Fˣ}
    (hq_y₂ : (q : F) * (y₂ : F) = (y₁ : F))
    (hq_prime : q ∈ primeToSubgroup (finiteConductorModulus χ))
    (hy₁ : (y₁ : F) ∈ FractionalIdeal.dual ℤ ℚ (χ.finiteConductor : FractionalIdeal (𝓞 F)⁰ F))
    (hy₂ : (y₂ : F) ∈ FractionalIdeal.dual ℤ ℚ (χ.finiteConductor : FractionalIdeal (𝓞 F)⁰ F)) :
    heckeGaussSum χ (y₁ : F) hy₁ *
        (((∏ w ∈ (finiteConductorModulus χ).support,
          χ.finiteComponent w (Units.map (algebraMap F (w.adicCompletion F)).toMonoidHom q))⁻¹ :
            ℂˣ) : ℂ) =
      heckeGaussSum χ (y₂ : F) hy₂ := by
  let 𝔪 := finiteConductorModulus χ; let 𝔣 := χ.finiteConductor
  obtain ⟨r, s, hs_sub, hq_rs⟩ :=
    Ideal.exists_algebraMap_eq_mul_and_sub_one_mem_of_valuation_le_one (K := F) 𝔣 (x := (q : F))
      (fun w hw ↦ (mem_primeToSubgroup.mp hq_prime w (by simpa [𝔣, 𝔪] using hw)).le)
  have hs_mk : Ideal.Quotient.mk 𝔣 s = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk 𝔣), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hs_sub
  have hs_cop : ∀ w ∈ 𝔪.support, s ∉ w.asIdeal :=
    (isUnit_mk_finiteConductor_iff χ s).mp (by rw [hs_mk]; exact isUnit_one)
  have hr_cop : ∀ w ∈ 𝔪.support, r ∉ w.asIdeal := fun w hw hrmem ↦ by
    have hqw1 : w.valuation F (q : F) = 1 :=
      mem_primeToSubgroup.mp hq_prime w ((mem_support_finiteConductorModulus_iff χ w).mp hw)
    have hsw1 : w.intValuation s = 1 := le_antisymm (w.intValuation_le_one s)
      (not_lt.mp ((w.intValuation_lt_one_iff_mem s).not.mpr (hs_cop w hw)))
    have hrw_lt : w.intValuation r < 1 := (w.intValuation_lt_one_iff_mem r).mpr hrmem
    have hval := congrArg (w.valuation F) hq_rs
    rw [map_mul, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.valuation_of_algebraMap, hsw1, hqw1, mul_one] at hval
    exact hrw_lt.ne hval
  obtain ⟨ur, hur⟩ := (isUnit_mk_finiteConductor_iff χ r).mpr hr_cop
  obtain ⟨w₀, hw₀⟩ := exists_mem_support_of_ne_top χ htop
  have hr0 : r ≠ 0 := fun h0 ↦ hr_cop w₀ hw₀ (h0 ▸ w₀.asIdeal.zero_mem)
  have hs0 : s ≠ 0 := fun h0 ↦ hs_cop w₀ hw₀ (h0 ▸ w₀.asIdeal.zero_mem)
  have hfin_eq :
      (((∏ w ∈ 𝔪.support,
        χ.finiteComponent w (Units.map (algebraMap F (w.adicCompletion F)).toMonoidHom q))⁻¹ :
          ℂˣ) : ℂ) = (heckeFiniteUnitChar χ ur : ℂ) := by
    rw [heckeFiniteUnitChar_apply_mk χ hur, finiteCondWeightRing_apply_of_ne_zero χ hr0 hr_cop]
    congr 2
    refine Finset.prod_congr rfl fun w hw ↦ ?_
    set us : (w.adicCompletion F)ˣ := Units.map (algebraMap F (w.adicCompletion F)).toMonoidHom
      (Units.mk0 (s : F) (by exact_mod_cast hs0))
    set uq : (w.adicCompletion F)ˣ := Units.map (algebraMap F (w.adicCompletion F)).toMonoidHom q
    set ur' : (w.adicCompletion F)ˣ := Units.map (algebraMap F (w.adicCompletion F)).toMonoidHom
      (Units.mk0 (r : F) (by exact_mod_cast hr0))
    have hmul_u : us * uq = ur' := Units.ext <| by
      simp only [us, uq, ur', Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe,
        MonoidHom.coe_ofClass, Units.val_mk0, ← map_mul]
      exact congrArg (algebraMap F (w.adicCompletion F)) hq_rs.symm
    have hpow : w.asIdeal ^ χ.conductorExponent w ∣ 𝔣 :=
      (HeckeCharacter.pow_dvd_finiteConductor_iff χ w _).mpr le_rfl
    have hus1 : χ.finiteComponent w us = 1 :=
      finiteComponent_algebraMap_eq_one_of_sub_one_mem χ hs0 (hs_cop w hw)
        (Ideal.le_of_dvd hpow hs_sub)
    rw [← hmul_u, map_mul, hus1, one_mul]
  have hsy₁ : algebraMap (𝓞 F) F s * (y₁ : F) = algebraMap (𝓞 F) F r * (y₂ : F) := by
    rw [← hq_y₂, ← mul_assoc, ← hq_rs]
  have hgs : heckeGaussSum χ (y₁ : F) hy₁ =
      (((heckeFiniteUnitChar χ ur)⁻¹ : ℂˣ) : ℂ) * heckeGaussSum χ (y₂ : F) hy₂ := by
    have h1 := heckeGaussSum_mul χ hy₁ s
    have h2 := heckeGaussSum_mul_of_isUnit χ hy₂ hur
    have heq_gs :
        heckeGaussSum χ (algebraMap (𝓞 F) F s * (y₁ : F)) (algebraMap_mul_mem_dual hy₁ s) =
          heckeGaussSum χ (algebraMap (𝓞 F) F r * (y₂ : F)) (algebraMap_mul_mem_dual hy₂ r) := by
      congr 1
    rw [h1, h2, hs_mk, map_one, one_mul] at heq_gs; exact heq_gs
  have hu_cancel : (((heckeFiniteUnitChar χ ur)⁻¹ : ℂˣ) : ℂ) *
      (heckeFiniteUnitChar χ ur : ℂ) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [hfin_eq, hgs]
  calc _ = ((((heckeFiniteUnitChar χ ur)⁻¹ : ℂˣ) : ℂ) * (heckeFiniteUnitChar χ ur : ℂ)) *
            heckeGaussSum χ (y₂ : F) hy₂ := by ring
    _ = _ := by rw [hu_cancel, one_mul]

private theorem heckeRootNumber_aux_eq {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0)
    {y₁ y₂ : Fˣ} {𝔟₁ 𝔟₂ : Ideal (𝓞 F)}
    (h𝔟₁ : 𝔟₁ ≠ ⊥) (hcop₁ : 𝔟₁ ⊔ χ.finiteConductor = ⊤)
    (hy₁ : (y₁ : F) ∈ FractionalIdeal.dual ℤ ℚ
      (χ.finiteConductor : FractionalIdeal (𝓞 F)⁰ F))
    (heq₁ : FractionalIdeal.spanSingleton (𝓞 F)⁰ (y₁ : F) *
        (χ.finiteConductor : FractionalIdeal (𝓞 F)⁰ F) *
        (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) =
      (𝔟₁ : FractionalIdeal (𝓞 F)⁰ F))
    (h𝔟₂ : 𝔟₂ ≠ ⊥) (hcop₂ : 𝔟₂ ⊔ χ.finiteConductor = ⊤)
    (hy₂ : (y₂ : F) ∈ FractionalIdeal.dual ℤ ℚ
      (χ.finiteConductor : FractionalIdeal (𝓞 F)⁰ F))
    (heq₂ : FractionalIdeal.spanSingleton (𝓞 F)⁰ (y₂ : F) *
        (χ.finiteConductor : FractionalIdeal (𝓞 F)⁰ F) *
        (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) =
      (𝔟₂ : FractionalIdeal (𝓞 F)⁰ F)) :
    heckeGaussSum χ (y₁ : F) hy₁ * heckeMultiplicativeWeight χ 𝔟₁ *
        (archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (mixedEmbedding F (y₁ : F)))⁻¹ =
      heckeGaussSum χ (y₂ : F) hy₂ * heckeMultiplicativeWeight χ 𝔟₂ *
        (archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (mixedEmbedding F (y₂ : F)))⁻¹ := by
  let 𝔪 := finiteConductorModulus χ
  let p := heckeRealParity χ
  let m := heckeComplexFreq χ
  let v := heckeImagExp χ
  have hcop₁' : 𝔪.IsCoprimeTo 𝔟₁ := Modulus.isCoprimeTo_iff_sup_eq_top.mpr ⟨h𝔟₁, hcop₁⟩
  have hcop₂' : 𝔪.IsCoprimeTo 𝔟₂ := Modulus.isCoprimeTo_iff_sup_eq_top.mpr ⟨h𝔟₂, hcop₂⟩
  let I₁ : idealsPrimeTo 𝔪 := ⟨FractionalIdeal.mk0 F ⟨𝔟₁, mem_nonZeroDivisors_of_ne_zero h𝔟₁⟩,
    coe_mk0_mem_idealsPrimeTo hcop₁'⟩
  let I₂ : idealsPrimeTo 𝔪 := ⟨FractionalIdeal.mk0 F ⟨𝔟₂, mem_nonZeroDivisors_of_ne_zero h𝔟₂⟩,
    coe_mk0_mem_idealsPrimeTo hcop₂'⟩
  let q : Fˣ := y₁ * y₂⁻¹
  have hq_y₂ : (q : F) * (y₂ : F) = (y₁ : F) := by simp [q]
  have hspan_q : FractionalIdeal.spanSingleton (𝓞 F)⁰ (q : F) =
      (𝔟₁ : FractionalIdeal (𝓞 F)⁰ F) * (𝔟₂ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
    have h𝔟₂_ne : (𝔟₂ : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr h𝔟₂
    refine mul_right_cancel₀ h𝔟₂_ne ?_
    rw [mul_assoc, inv_mul_cancel₀ h𝔟₂_ne, mul_one, ← heq₂, ← heq₁]
    have hmul : FractionalIdeal.spanSingleton (𝓞 F)⁰ (q : F) *
        FractionalIdeal.spanSingleton (𝓞 F)⁰ (y₂ : F) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ (y₁ : F) := by
      rw [← map_mul (FractionalIdeal.spanSingleton (𝓞 F)⁰), hq_y₂]
    calc _ = (FractionalIdeal.spanSingleton (𝓞 F)⁰ (q : F) *
              FractionalIdeal.spanSingleton (𝓞 F)⁰ (y₂ : F)) *
              (χ.finiteConductor : FractionalIdeal (𝓞 F)⁰ F) *
              (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) := by ring
      _ = _ := by rw [hmul]
  have hprin_eq : toPrincipalIdeal (𝓞 F) F q = (I₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) *
      (I₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ)⁻¹ := Units.ext <| by
    simpa [coe_toPrincipalIdeal, I₁, I₂] using hspan_q
  have hq_mem : toPrincipalIdeal (𝓞 F) F q ∈ idealsPrimeTo 𝔪 := by
    rw [hprin_eq]; exact Subgroup.mul_mem _ I₁.2 (Subgroup.inv_mem _ I₂.2)
  have hI_eq : (⟨toPrincipalIdeal (𝓞 F) F q, hq_mem⟩ : idealsPrimeTo 𝔪) = I₁ * I₂⁻¹ :=
    Subtype.ext hprin_eq
  have hchar_q : (χ.idealCharacter I₁ : ℂ) =
      (((∏ w ∈ 𝔪.support,
        χ.finiteComponent w (Units.map (algebraMap F (w.adicCompletion F)).toMonoidHom q))⁻¹ :
          ℂˣ) : ℂ) *
        archChar p m v (mixedEmbedding F (q : F)) * (χ.idealCharacter I₂ : ℂ) := by
    have hid := congrArg Units.val (idealCharacter_apply_toPrincipalIdeal_general χ q hq_mem)
    rw [hI_eq, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mul,
      prod_infiniteComponent_inv_eq_archChar hχ havg q] at hid
    have hI₂_ne : (χ.idealCharacter I₂ : ℂ) ≠ 0 := Units.ne_zero _
    simpa [mul_assoc, inv_mul_cancel₀ hI₂_ne] using congrArg (· * (χ.idealCharacter I₂ : ℂ)) hid
  have harch_cancel : archChar p m v (mixedEmbedding F (q : F)) *
      (archChar p m v (mixedEmbedding F (y₁ : F)))⁻¹ =
      (archChar p m v (mixedEmbedding F (y₂ : F)))⁻¹ := by
    have hmy : mixedEmbedding F (y₁ : F) =
        mixedEmbedding F (q : F) * mixedEmbedding F (y₂ : F) := by
      rw [← map_mul, hq_y₂]
    rw [hmy, archChar_mul, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (archChar_mixedEmbedding_ne_zero p m v q), one_mul]
  rw [heckeMultiplicativeWeight_apply_of_isCoprimeTo χ hcop₁',
    heckeMultiplicativeWeight_apply_of_isCoprimeTo χ hcop₂']
  change heckeGaussSum χ (y₁ : F) hy₁ * (χ.idealCharacter I₁ : ℂ) *
      (archChar p m v (mixedEmbedding F (y₁ : F)))⁻¹ =
    heckeGaussSum χ (y₂ : F) hy₂ * (χ.idealCharacter I₂ : ℂ) *
      (archChar p m v (mixedEmbedding F (y₂ : F)))⁻¹
  have hfin_gs : heckeGaussSum χ (y₁ : F) hy₁ *
      (((∏ w ∈ 𝔪.support,
        χ.finiteComponent w (Units.map (algebraMap F (w.adicCompletion F)).toMonoidHom q))⁻¹ :
          ℂˣ) : ℂ) = heckeGaussSum χ (y₂ : F) hy₂ := by
    by_cases htop : χ.finiteConductor = ⊤
    · have hsupp : 𝔪.support = ∅ := by
        ext w
        simp only [𝔪, mem_support_finiteConductorModulus_iff, htop, Finset.notMem_empty, iff_false]
        exact fun hdvd ↦ w.isPrime.ne_top (top_unique (Ideal.le_of_dvd hdvd))
      rw [hsupp, Finset.prod_empty, inv_one, Units.val_one, mul_one,
        heckeGaussSum_eq_one_of_finiteConductor_eq_top htop,
        heckeGaussSum_eq_one_of_finiteConductor_eq_top htop]
    · exact heckeGaussSum_mul_ratio_of_primeTo χ htop hq_y₂
        (NumberFieldArithmetic.toPrincipalIdeal_mem_idealsAway_iff.mp hq_mem) hy₁ hy₂
  rw [hchar_q]
  calc _ = (heckeGaussSum χ (y₁ : F) hy₁ *
            (((∏ w ∈ 𝔪.support,
              χ.finiteComponent w (Units.map (algebraMap F (w.adicCompletion F)).toMonoidHom q))⁻¹ :
                ℂˣ) : ℂ)) * (χ.idealCharacter I₂ : ℂ) *
            (archChar p m v (mixedEmbedding F (q : F)) *
              (archChar p m v (mixedEmbedding F (y₁ : F)))⁻¹) := by ring
    _ = _ := by rw [hfin_gs, harch_cancel]

/-- **Canonical root number `W(χ)`** of a Hecke character `χ : HeckeCharacter F`:
`(-I)^{harmonicDeg p m} * (τ(χ, y₀) / √N(𝔣)) * χ(𝔟₀) * (archChar p m v (σ(y₀)))⁻¹`
for any primitive trace-dual element `y₀ ∈ 𝔣⁻¹ 𝔇⁻¹` with `(y₀) 𝔣 𝔇 = 𝔟₀` coprime to `𝔣`. -/
def heckeRootNumber (χ : HeckeCharacter F) : ℂ :=
  let h := exists_dual_mul_coprime χ.finiteConductor χ.finiteConductor_ne_bot
  (-Complex.I) ^ harmonicDeg (heckeRealParity χ) (heckeComplexFreq χ) *
    (heckeGaussSum χ (h.choose : F) h.choose_spec.choose_spec.2.2.1 /
      (Real.sqrt (Ideal.absNorm χ.finiteConductor : ℝ) : ℂ)) *
    heckeMultiplicativeWeight χ h.choose_spec.choose *
    (archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
      (mixedEmbedding F (h.choose : F)))⁻¹

/-- Definitional expansion of `heckeRootNumber`. -/
theorem heckeRootNumber_def (χ : HeckeCharacter F) :
    heckeRootNumber χ =
      let h := exists_dual_mul_coprime χ.finiteConductor χ.finiteConductor_ne_bot
      (-Complex.I) ^ harmonicDeg (heckeRealParity χ) (heckeComplexFreq χ) *
        (heckeGaussSum χ (h.choose : F) h.choose_spec.choose_spec.2.2.1 /
          (Real.sqrt (Ideal.absNorm χ.finiteConductor : ℝ) : ℂ)) *
        heckeMultiplicativeWeight χ h.choose_spec.choose *
        (archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (mixedEmbedding F (h.choose : F)))⁻¹ := (rfl)

/-- Formula for `heckeRootNumber χ` using any `(y₀, 𝔟₀)` with `(y₀) 𝔣 𝔇 = 𝔟₀` coprime to `𝔣`,
valid whenever `χ` is unitary (`χ.shift = 0`) and normalized (`heckeAvgImShift χ = 0`). -/
theorem heckeRootNumber_eq {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) {y₀ : Fˣ} {𝔟₀ : Ideal (𝓞 F)}
    (h𝔟₀ : 𝔟₀ ≠ ⊥) (hcop : 𝔟₀ ⊔ χ.finiteConductor = ⊤)
    (hy₀ : (y₀ : F) ∈ FractionalIdeal.dual ℤ ℚ
      (χ.finiteConductor : FractionalIdeal (𝓞 F)⁰ F))
    (heq : FractionalIdeal.spanSingleton (𝓞 F)⁰ (y₀ : F) *
        (χ.finiteConductor : FractionalIdeal (𝓞 F)⁰ F) *
        (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) =
      (𝔟₀ : FractionalIdeal (𝓞 F)⁰ F)) :
    heckeRootNumber χ =
      (-Complex.I) ^ harmonicDeg (heckeRealParity χ) (heckeComplexFreq χ) *
        (heckeGaussSum χ (y₀ : F) hy₀ /
          (Real.sqrt (Ideal.absNorm χ.finiteConductor : ℝ) : ℂ)) *
        heckeMultiplicativeWeight χ 𝔟₀ *
        (archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (mixedEmbedding F (y₀ : F)))⁻¹ := by
  have h := exists_dual_mul_coprime χ.finiteConductor χ.finiteConductor_ne_bot
  have hs := h.choose_spec.choose_spec
  have haux := heckeRootNumber_aux_eq hχ havg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 h𝔟₀ hcop hy₀ heq
  change (-Complex.I) ^ harmonicDeg (heckeRealParity χ) (heckeComplexFreq χ) *
      (heckeGaussSum χ (h.choose : F) hs.2.2.1 /
        (Real.sqrt (Ideal.absNorm χ.finiteConductor : ℝ) : ℂ)) *
      heckeMultiplicativeWeight χ h.choose_spec.choose *
      (archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
        (mixedEmbedding F (h.choose : F)))⁻¹ = _
  linear_combination
    ((-Complex.I) ^ harmonicDeg (heckeRealParity χ) (heckeComplexFreq χ) /
      (Real.sqrt (Ideal.absNorm χ.finiteConductor : ℝ) : ℂ)) * haux

/-- The canonical root number of any normalized unitary Hecke character has absolute value `1`. -/
@[simp]
theorem norm_heckeRootNumber {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) :
    ‖heckeRootNumber χ‖ = 1 := by
  obtain ⟨y₀, 𝔟₀, h𝔟₀, hcop, hy₀, heq⟩ :=
    exists_dual_mul_coprime χ.finiteConductor χ.finiteConductor_ne_bot
  have hprim := isPrimitive_traceAddChar_of_coprime hy₀ hcop heq
  have hsqrt : 0 < Real.sqrt (Ideal.absNorm χ.finiteConductor : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero
      (Ideal.absNorm_eq_zero_iff.not.mpr χ.finiteConductor_ne_bot)))
  have hcop' : (finiteConductorModulus χ).IsCoprimeTo 𝔟₀ :=
    Modulus.isCoprimeTo_iff_sup_eq_top.mpr ⟨h𝔟₀, hcop⟩
  rw [heckeRootNumber_eq hχ havg h𝔟₀ hcop hy₀ heq, norm_mul, norm_mul, norm_mul, norm_pow,
    norm_neg, Complex.norm_I, one_pow, one_mul, norm_div, norm_heckeGaussSum hχ hy₀ hprim,
    Complex.norm_real, Real.norm_of_nonneg hsqrt.le, div_self hsqrt.ne', one_mul,
    heckeMultiplicativeWeight_apply_of_isCoprimeTo χ hcop', norm_idealCharacter_apply hχ _,
    one_mul, norm_inv, norm_archChar _ _ _ (mixedEmbedding_norm_ne_zero y₀), inv_one]

/-- The canonical root number of a normalized unitary Hecke character is nonzero. -/
theorem heckeRootNumber_ne_zero {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) :
    heckeRootNumber χ ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_heckeRootNumber hχ havg]; exact one_ne_zero)

/-- Complex conjugation sends `heckeRootNumber χ` to `heckeRootNumber χ⁻¹` for normalized unitary
`χ`. -/
@[simp]
theorem conj_heckeRootNumber {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) :
    starRingEnd ℂ (heckeRootNumber χ) = heckeRootNumber χ⁻¹ := by
  obtain ⟨y₀, 𝔟₀, h𝔟₀, hcop, hy₀, heq⟩ :=
    exists_dual_mul_coprime χ.finiteConductor χ.finiteConductor_ne_bot
  have hχ' : χ⁻¹.shift = 0 := by simp [hχ]
  have havg' : heckeAvgImShift χ⁻¹ = 0 := by simp [havg]
  have hcop' : 𝔟₀ ⊔ χ⁻¹.finiteConductor = ⊤ := by rwa [HeckeCharacter.finiteConductor_inv]
  have hy₀' : (y₀ : F) ∈ FractionalIdeal.dual ℤ ℚ
      (χ⁻¹.finiteConductor : FractionalIdeal (𝓞 F)⁰ F) := by
    rwa [HeckeCharacter.finiteConductor_inv]
  have heq' : FractionalIdeal.spanSingleton (𝓞 F)⁰ (y₀ : F) *
      (χ⁻¹.finiteConductor : FractionalIdeal (𝓞 F)⁰ F) *
      (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) =
      (𝔟₀ : FractionalIdeal (𝓞 F)⁰ F) := by
    rwa [HeckeCharacter.finiteConductor_inv]
  rw [heckeRootNumber_eq hχ havg h𝔟₀ hcop hy₀ heq,
    heckeRootNumber_eq hχ' havg' h𝔟₀ hcop' hy₀' heq']
  simp only [map_mul, map_pow, map_neg, Complex.conj_I, neg_neg, map_div₀, Complex.conj_ofReal,
    map_inv₀, HeckeCharacter.finiteConductor_inv, harmonicDeg_hecke_inv]
  rw [conj_heckeGaussSum hχ havg hy₀ hy₀']
  have hweight : starRingEnd ℂ (heckeMultiplicativeWeight χ 𝔟₀) =
      heckeMultiplicativeWeight χ⁻¹ 𝔟₀ := by
    have h1 := congrArg (fun w : UnitaryIdealWeight F ↦ w.1 𝔟₀) (unitaryHeckeWeight_inv χ hχ)
    simp only [val_unitaryHeckeWeight, UnitaryIdealWeight.val_conj,
      MultiplicativeIdealWeight.conj_apply] at h1
    exact h1.symm
  have harch : (starRingEnd ℂ (archChar (heckeRealParity χ) (heckeComplexFreq χ)
      (heckeImagExp χ) (mixedEmbedding F (y₀ : F))))⁻¹ =
      (archChar (heckeRealParity χ⁻¹) (heckeComplexFreq χ⁻¹) (heckeImagExp χ⁻¹)
        (mixedEmbedding F (y₀ : F)))⁻¹ := by
    rw [archChar_hecke_inv hχ havg y₀, inv_inv]
    have hnorm := norm_archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
      (mixedEmbedding_norm_ne_zero y₀)
    rw [← Complex.inv_eq_conj hnorm, inv_inv]
  have hI : Complex.I ^ harmonicDeg (heckeRealParity χ) (heckeComplexFreq χ) *
      (-1 : ℂ) ^ harmonicDeg (heckeRealParity χ) (heckeComplexFreq χ) =
      (-Complex.I) ^ harmonicDeg (heckeRealParity χ) (heckeComplexFreq χ) := by
    rw [← mul_pow]; simp
  rw [hweight, harch]
  linear_combination
    (heckeGaussSum χ⁻¹ (y₀ : F) hy₀' /
      (Real.sqrt (Ideal.absNorm χ.finiteConductor : ℝ) : ℂ)) *
    heckeMultiplicativeWeight χ⁻¹ 𝔟₀ *
    (archChar (heckeRealParity χ⁻¹) (heckeComplexFreq χ⁻¹) (heckeImagExp χ⁻¹)
      (mixedEmbedding F (y₀ : F)))⁻¹ * hI

/-- Functional-equation involution: `heckeRootNumber χ * heckeRootNumber χ⁻¹ = 1`. -/
@[simp]
theorem heckeRootNumber_mul_inv {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) :
    heckeRootNumber χ * heckeRootNumber χ⁻¹ = 1 := by
  rw [← conj_heckeRootNumber hχ havg, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    norm_heckeRootNumber hχ havg, one_pow, Complex.ofReal_one]

/-- The inverse of `heckeRootNumber χ` is `heckeRootNumber χ⁻¹`. -/
@[simp]
theorem inv_heckeRootNumber {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) :
    (heckeRootNumber χ)⁻¹ = heckeRootNumber χ⁻¹ :=
  inv_eq_of_mul_eq_one_right (heckeRootNumber_mul_inv hχ havg)

/-- The trivial Hecke character has root number `1`. -/
@[simp]
theorem heckeRootNumber_one : heckeRootNumber (1 : HeckeCharacter F) = 1 := by
  obtain ⟨y₀, 𝔟₀, h𝔟₀, hcop, hy₀, heq⟩ :=
    exists_dual_mul_coprime (1 : HeckeCharacter F).finiteConductor
      (1 : HeckeCharacter F).finiteConductor_ne_bot
  rw [heckeRootNumber_eq HeckeCharacter.shift_one heckeAvgImShift_one h𝔟₀ hcop hy₀ heq]
  have htop : (1 : HeckeCharacter F).finiteConductor = ⊤ := HeckeCharacter.finiteConductor_one
  have hgs : heckeGaussSum (1 : HeckeCharacter F) (y₀ : F) hy₀ = 1 :=
    heckeGaussSum_eq_one_of_finiteConductor_eq_top htop (y₀ : F) hy₀
  have hweight : heckeMultiplicativeWeight (1 : HeckeCharacter F) 𝔟₀ = 1 := by
    have h1 := congrArg (fun w : UnitaryIdealWeight F ↦ w.1 𝔟₀) (unitaryHeckeWeight_one (K := F))
    simp only [val_unitaryHeckeWeight] at h1
    rw [h1]
    change (1 : MultiplicativeIdealWeight F) 𝔟₀ = 1
    simp [h𝔟₀]
  rw [harmonicDeg_hecke_one, pow_zero, one_mul, hgs, htop, Ideal.absNorm_top, Nat.cast_one,
    Real.sqrt_one, Complex.ofReal_one, div_one, hweight, one_mul, heckeRealParity_one,
    heckeComplexFreq_one, heckeImagExp_one, archChar_zero_params, inv_one, one_mul]

private theorem heckeMultiplicativeWeight_mul_cofactor_eq_archChar {χ : HeckeCharacter F}
    (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0)
    (𝔞 : integralIdealsPrimeTo (finiteConductorModulus χ)) {α : 𝓞 F} (hα_ne : α ≠ 0)
    (hα_mem : α ∈ (𝔞 : Ideal (𝓞 F))) (hα_sub : α - 1 ∈ χ.finiteConductor) :
    ∃ 𝔠 : integralIdealsPrimeTo (finiteConductorModulus χ),
      Ideal.span {α} = (𝔞 : Ideal (𝓞 F)) * (𝔠 : Ideal (𝓞 F)) ∧
      heckeMultiplicativeWeight χ (𝔞 : Ideal (𝓞 F)) *
          heckeMultiplicativeWeight χ (𝔠 : Ideal (𝓞 F)) =
        archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (mixedEmbedding F (algebraMap (𝓞 F) F α)) := by
  let 𝔪 := finiteConductorModulus χ; let 𝔣 := χ.finiteConductor
  have hα_mk : Ideal.Quotient.mk 𝔣 α = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk 𝔣), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hα_sub
  obtain ⟨𝔠, h𝔠_eq⟩ := Ideal.dvd_iff_le.mpr
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hα_mem))
  have hα_cop : 𝔪.IsCoprimeTo (Ideal.span {α}) :=
    (isUnit_mk_iff_isCoprimeTo 𝔪 hα_ne).mp (by rw [hα_mk]; exact isUnit_one)
  have h𝔠_cop : 𝔪.IsCoprimeTo 𝔠 := by
    have hp : Ideal.IsPrimeTo ((𝔞 : Ideal (𝓞 F)) * 𝔠) (𝔪.support : Set _) :=
      Ideal.isPrimeTo_iff.mpr (Modulus.isCoprimeTo_iff.mp (h𝔠_eq ▸ hα_cop))
    exact Modulus.isCoprimeTo_iff.mpr (Ideal.isPrimeTo_iff.mp (Ideal.isPrimeTo_mul_iff.mp hp).2)
  have hαF : algebraMap (𝓞 F) F α ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr hα_ne
  let αx : Fˣ := Units.mk0 (algebraMap (𝓞 F) F α) hαF
  refine ⟨⟨𝔠, Modulus.mem_integralIdealsPrimeTo.mpr h𝔠_cop⟩, h𝔠_eq, ?_⟩
  rw [← map_mul (heckeMultiplicativeWeight χ), ← h𝔠_eq,
    heckeMultiplicativeWeight_apply_of_isCoprimeTo χ hα_cop]
  have hprin_eq : FractionalIdeal.mk0 F
      ⟨Ideal.span {α}, mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp hα_cop).1⟩ =
      toPrincipalIdeal (𝓞 F) F αx := Units.ext <| by
    rw [FractionalIdeal.coe_mk0, coe_toPrincipalIdeal, FractionalIdeal.coeIdeal_span_singleton]; rfl
  have hmem : toPrincipalIdeal (𝓞 F) F αx ∈ idealsPrimeTo 𝔪 := by
    rw [← hprin_eq]; exact coe_mk0_mem_idealsPrimeTo hα_cop
  have hsub_eq : (⟨FractionalIdeal.mk0 F
      ⟨Ideal.span {α}, mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp hα_cop).1⟩,
      coe_mk0_mem_idealsPrimeTo hα_cop⟩ : idealsPrimeTo 𝔪) =
      ⟨toPrincipalIdeal (𝓞 F) F αx, hmem⟩ := Subtype.ext hprin_eq
  rw [hsub_eq, idealCharacter_apply_toPrincipalIdeal_general χ αx hmem, Units.val_mul,
    prod_infiniteComponent_inv_eq_archChar hχ havg αx]
  have hα_cop_supp : ∀ w ∈ 𝔪.support, α ∉ w.asIdeal :=
    (isUnit_mk_finiteConductor_iff χ α).mp (by rw [hα_mk]; exact isUnit_one)
  have hfin1 : (((∏ w ∈ 𝔪.support,
      χ.finiteComponent w (Units.map (algebraMap F (w.adicCompletion F)).toMonoidHom αx))⁻¹ :
        ℂˣ) : ℂ) = 1 := by
    have h1 : finiteCondWeightRing χ α = 1 := by rw [← heckeFiniteMulChar_mk, hα_mk, map_one]
    rw [← h1, finiteCondWeightRing_apply_of_ne_zero χ hα_ne hα_cop_supp]
  rw [hfin1, one_mul]; rfl

private theorem dual_diff_mem_dual_one {𝔣 𝔞 𝔞' : Ideal (𝓞 F)} {z₀ : Fˣ}
    (hz₀ : FractionalIdeal.spanSingleton (𝓞 F)⁰ (z₀ : F) *
        (𝔞 : FractionalIdeal (𝓞 F)⁰ F) * (𝔞' : FractionalIdeal (𝓞 F)⁰ F) *
        (𝔣 : FractionalIdeal (𝓞 F)⁰ F) *
        (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) = 1)
    {α α' b : 𝓞 F} (hα_mem : α ∈ 𝔞) (hα'_sub : α' - 1 ∈ 𝔣) (hb_mem : b ∈ 𝔞') :
    algebraMap (𝓞 F) F α * (algebraMap (𝓞 F) F b * (z₀ : F)) -
        algebraMap (𝓞 F) F b *
          (algebraMap (𝓞 F) F α * algebraMap (𝓞 F) F α' * (z₀ : F)) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  let FI := FractionalIdeal (𝓞 F)⁰ F; let sp : F →*₀ FI := FractionalIdeal.spanSingleton (𝓞 F)⁰
  have hD_ne : FractionalIdeal.dual ℤ ℚ (1 : FI) ≠ 0 := FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  have hdiff_eq : algebraMap (𝓞 F) F α * (algebraMap (𝓞 F) F b * (z₀ : F)) -
      algebraMap (𝓞 F) F b * (algebraMap (𝓞 F) F α * algebraMap (𝓞 F) F α' * (z₀ : F)) =
      algebraMap (𝓞 F) F (1 - α') * algebraMap (𝓞 F) F α * algebraMap (𝓞 F) F b * (z₀ : F) := by
    rw [map_sub, map_one]; ring
  rw [hdiff_eq, ← FractionalIdeal.spanSingleton_le_iff_mem]
  have hmem_le {x : 𝓞 F} {I : Ideal (𝓞 F)} (hx : x ∈ I) :
      sp (algebraMap (𝓞 F) F x) ≤ (I : FI) := by
    rw [← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_le_coeIdeal,
      Ideal.span_le]
    exact Set.singleton_subset_iff.mpr hx
  have hprod_le : sp (algebraMap (𝓞 F) F (1 - α') * algebraMap (𝓞 F) F α *
      algebraMap (𝓞 F) F b * (z₀ : F)) * (FractionalIdeal.dual ℤ ℚ (1 : FI))⁻¹ ≤ 1 := by
    rw [← coeIdeal_differentIdeal ℤ ℚ F (𝓞 F), map_mul sp, map_mul sp, map_mul sp]
    have h1 := hmem_le (show 1 - α' ∈ 𝔣 by simpa only [neg_sub] using 𝔣.neg_mem hα'_sub)
    have h2 := hmem_le hα_mem; have h3 := hmem_le hb_mem
    calc _ ≤ (𝔣 : FI) * (𝔞 : FI) * (𝔞' : FI) * sp (z₀ : F) *
            (differentIdeal ℤ (𝓞 F) : FI) := by gcongr
      _ = 1 := by rw [← hz₀]; ring
  have hrew : sp (algebraMap (𝓞 F) F (1 - α') * algebraMap (𝓞 F) F α *
      algebraMap (𝓞 F) F b * (z₀ : F)) =
      (sp (algebraMap (𝓞 F) F (1 - α') * algebraMap (𝓞 F) F α *
        algebraMap (𝓞 F) F b * (z₀ : F)) * (FractionalIdeal.dual ℤ ℚ (1 : FI))⁻¹) *
      FractionalIdeal.dual ℤ ℚ (1 : FI) := by
    calc sp _ = sp _ * ((FractionalIdeal.dual ℤ ℚ (1 : FI))⁻¹ *
            FractionalIdeal.dual ℤ ℚ (1 : FI)) := by rw [inv_mul_cancel₀ hD_ne, mul_one]
      _ = _ := by ring
  rw [hrew]; simpa only [one_mul] using mul_le_mul_left hprod_le _

/-- **Ideal-class dual Gauss-sum identity for general unitary Hecke characters**: for normalized
unitary `χ` (`χ.shift = 0`, `heckeAvgImShift χ = 0`), prime-to ideals `𝔞, 𝔞'`, `z₀ ∈ Fˣ` with
`(z₀) * 𝔞 * 𝔞' * 𝔣 * 𝔇 = 1`, nonzero `α ∈ 𝔞` with `α - 1 ∈ 𝔣`, and any `b ∈ 𝔞'`, the dual Gauss
sum factors into `heckeRootNumber χ * (heckeMultiplicativeWeight χ⁻¹ 𝔞')⁻¹ *
finiteCondWeightRing χ⁻¹ b`. -/
theorem dual_heckeGaussSum_identity {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0)
    (𝔞 𝔞' : integralIdealsPrimeTo (finiteConductorModulus χ)) (z₀ : Fˣ)
    (hz₀ : FractionalIdeal.spanSingleton (𝓞 F)⁰ (z₀ : F) *
        ((𝔞 : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) *
        ((𝔞' : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) *
        (χ.finiteConductor : FractionalIdeal (𝓞 F)⁰ F) *
        (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) = 1)
    {α : 𝓞 F} (hα_ne : α ≠ 0) (hα_mem : α ∈ (𝔞 : Ideal (𝓞 F)))
    (hα_sub : α - 1 ∈ χ.finiteConductor)
    {b : 𝓞 F} (hb_mem : b ∈ (𝔞' : Ideal (𝓞 F)))
    (habz : algebraMap (𝓞 F) F α * (algebraMap (𝓞 F) F b * (z₀ : F)) ∈
      FractionalIdeal.dual ℤ ℚ (χ.finiteConductor : FractionalIdeal (𝓞 F)⁰ F)) :
    (heckeMultiplicativeWeight χ (𝔞 : Ideal (𝓞 F)))⁻¹ *
        (-Complex.I) ^ harmonicDeg (heckeRealParity χ) (heckeComplexFreq χ) *
        (heckeGaussSum χ (algebraMap (𝓞 F) F α * (algebraMap (𝓞 F) F b * (z₀ : F))) habz /
          (Real.sqrt (Ideal.absNorm χ.finiteConductor : ℝ) : ℂ)) *
        (archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (mixedEmbedding F (z₀ : F)))⁻¹ =
      heckeRootNumber χ * (heckeMultiplicativeWeight χ⁻¹ (𝔞' : Ideal (𝓞 F)))⁻¹ *
        finiteCondWeightRing χ⁻¹ b := by
  let 𝔪 := finiteConductorModulus χ; let 𝔣 := χ.finiteConductor
  let p := heckeRealParity χ; let m := heckeComplexFreq χ; let v := heckeImagExp χ
  let FI := FractionalIdeal (𝓞 F)⁰ F; let sp : F →*₀ FI := FractionalIdeal.spanSingleton (𝓞 F)⁰
  have h𝔞'_cop := Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔞'.2)
  obtain ⟨α', hα'_ne, hα'_mem, hα'_sub⟩ := exists_ne_zero_mem_and_sub_one_mem h𝔞'_cop.1 h𝔞'_cop.2
  obtain ⟨𝔠, h𝔠_eq, hchar_α⟩ :=
    heckeMultiplicativeWeight_mul_cofactor_eq_archChar hχ havg 𝔞 hα_ne hα_mem hα_sub
  obtain ⟨𝔠', h𝔠'_eq, hchar_α'⟩ :=
    heckeMultiplicativeWeight_mul_cofactor_eq_archChar hχ havg 𝔞' hα'_ne hα'_mem hα'_sub
  have h𝔠𝔠'_sup := Modulus.isCoprimeTo_iff_sup_eq_top.mp
    (Modulus.mem_integralIdealsPrimeTo.mp (𝔠 * 𝔠').2)
  have hαF : algebraMap (𝓞 F) F α ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr hα_ne
  have hα'F : algebraMap (𝓞 F) F α' ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr hα'_ne
  let y₀ : Fˣ := Units.mk0 (algebraMap (𝓞 F) F α * algebraMap (𝓞 F) F α' * (z₀ : F))
    (mul_ne_zero (mul_ne_zero hαF hα'F) z₀.ne_zero)
  have hy₀_mul : sp (y₀ : F) * (𝔣 : FI) * (differentIdeal ℤ (𝓞 F) : FI) =
      (((𝔠 * 𝔠' : integralIdealsPrimeTo 𝔪) : Ideal (𝓞 F)) : FI) := by
    have h1 : sp (algebraMap (𝓞 F) F α) =
        ((𝔞 : Ideal (𝓞 F)) : FI) * ((𝔠 : Ideal (𝓞 F)) : FI) := by
      rw [← FractionalIdeal.coeIdeal_span_singleton, h𝔠_eq, FractionalIdeal.coeIdeal_mul]
    have h2 : sp (algebraMap (𝓞 F) F α') =
        ((𝔞' : Ideal (𝓞 F)) : FI) * ((𝔠' : Ideal (𝓞 F)) : FI) := by
      rw [← FractionalIdeal.coeIdeal_span_singleton, h𝔠'_eq, FractionalIdeal.coeIdeal_mul]
    have hy : sp (y₀ : F) =
        sp (algebraMap (𝓞 F) F α) * sp (algebraMap (𝓞 F) F α') * sp (z₀ : F) := by
      change sp (algebraMap (𝓞 F) F α * algebraMap (𝓞 F) F α' * (z₀ : F)) = _
      rw [map_mul sp, map_mul sp]
    rw [hy, h1, h2, Submonoid.coe_mul, FractionalIdeal.coeIdeal_mul]
    calc _ = (sp (z₀ : F) * ((𝔞 : Ideal (𝓞 F)) : FI) * ((𝔞' : Ideal (𝓞 F)) : FI) * (𝔣 : FI) *
              (differentIdeal ℤ (𝓞 F) : FI)) *
              (((𝔠 : Ideal (𝓞 F)) : FI) * ((𝔠' : Ideal (𝓞 F)) : FI)) := by ring
      _ = _ := by rw [hz₀, one_mul]
  have hy₀_dual : (y₀ : F) ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FI) := by
    rw [← FractionalIdeal.spanSingleton_le_iff_mem, FractionalIdeal.dual_eq_mul_inv ℤ ℚ]
    have hD_ne : FractionalIdeal.dual ℤ ℚ (1 : FI) ≠ 0 :=
      FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
    have hF_ne : (𝔣 : FI) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr χ.finiteConductor_ne_bot
    have hle : sp (y₀ : F) * (𝔣 : FI) * (FractionalIdeal.dual ℤ ℚ (1 : FI))⁻¹ ≤ 1 := by
      rw [← coeIdeal_differentIdeal ℤ ℚ F (𝓞 F), hy₀_mul]; exact FractionalIdeal.coeIdeal_le_one
    have hrew : sp (y₀ : F) = (sp (y₀ : F) * (𝔣 : FI) * (FractionalIdeal.dual ℤ ℚ (1 : FI))⁻¹) *
        (FractionalIdeal.dual ℤ ℚ (1 : FI) * (𝔣 : FI)⁻¹) := by
      calc sp (y₀ : F) = sp (y₀ : F) * ((𝔣 : FI) * (𝔣 : FI)⁻¹) *
              ((FractionalIdeal.dual ℤ ℚ (1 : FI))⁻¹ * FractionalIdeal.dual ℤ ℚ (1 : FI)) := by
            rw [mul_inv_cancel₀ hF_ne, inv_mul_cancel₀ hD_ne, mul_one, mul_one]
        _ = _ := by ring
    rw [hrew]; simpa only [one_mul] using mul_le_mul_left hle _
  have hgs_eq :
      heckeGaussSum χ (algebraMap (𝓞 F) F α * (algebraMap (𝓞 F) F b * (z₀ : F))) habz =
        finiteCondWeightRing χ⁻¹ b * heckeGaussSum χ (y₀ : F) hy₀_dual := by
    rw [heckeGaussSum_eq_of_sub_mem_dual_one χ habz (algebraMap_mul_mem_dual hy₀_dual b)
      (dual_diff_mem_dual_one hz₀ hα_mem hα'_sub hb_mem), heckeGaussSum_mul χ hy₀_dual b,
      ← finiteCondWeightRing_inv χ b]
  have hW := heckeRootNumber_eq hχ havg h𝔠𝔠'_sup.1 h𝔠𝔠'_sup.2 hy₀_dual hy₀_mul
  have hchar_cc' : heckeMultiplicativeWeight χ
      ((𝔠 * 𝔠' : integralIdealsPrimeTo 𝔪) : Ideal (𝓞 F)) =
      heckeMultiplicativeWeight χ (𝔠 : Ideal (𝓞 F)) *
        heckeMultiplicativeWeight χ (𝔠' : Ideal (𝓞 F)) := by rw [Submonoid.coe_mul, map_mul]
  have hinv_a' : (heckeMultiplicativeWeight χ⁻¹ (𝔞' : Ideal (𝓞 F)))⁻¹ =
      heckeMultiplicativeWeight χ (𝔞' : Ideal (𝓞 F)) := by
    rw [heckeMultiplicativeWeight_inv_eq_inv hχ (Modulus.mem_integralIdealsPrimeTo.mp 𝔞'.2),
      inv_inv]
  have harch_y₀ : (archChar p m v (mixedEmbedding F (y₀ : F)))⁻¹ =
      (archChar p m v (mixedEmbedding F (algebraMap (𝓞 F) F α)))⁻¹ *
      (archChar p m v (mixedEmbedding F (algebraMap (𝓞 F) F α')))⁻¹ *
      (archChar p m v (mixedEmbedding F (z₀ : F)))⁻¹ := by
    change (archChar p m v
        (mixedEmbedding F (algebraMap (𝓞 F) F α * algebraMap (𝓞 F) F α' * (z₀ : F))))⁻¹ = _
    rw [map_mul, map_mul, archChar_mul, archChar_mul, mul_inv, mul_inv]
  have hα_arch_ne : archChar p m v (mixedEmbedding F (algebraMap (𝓞 F) F α)) ≠ 0 :=
    archChar_mixedEmbedding_ne_zero p m v (Units.mk0 (algebraMap (𝓞 F) F α) hαF)
  have hα'_arch_ne : archChar p m v (mixedEmbedding F (algebraMap (𝓞 F) F α')) ≠ 0 :=
    archChar_mixedEmbedding_ne_zero p m v (Units.mk0 (algebraMap (𝓞 F) F α') hα'F)
  have hprod_cancel : heckeMultiplicativeWeight χ (𝔠 : Ideal (𝓞 F)) *
      heckeMultiplicativeWeight χ (𝔠' : Ideal (𝓞 F)) *
      heckeMultiplicativeWeight χ (𝔞' : Ideal (𝓞 F)) *
      (archChar p m v (mixedEmbedding F (y₀ : F)))⁻¹ =
      (heckeMultiplicativeWeight χ (𝔞 : Ideal (𝓞 F)))⁻¹ *
      (archChar p m v (mixedEmbedding F (z₀ : F)))⁻¹ := by
    have h𝔞_ne0 : heckeMultiplicativeWeight χ (𝔞 : Ideal (𝓞 F)) ≠ 0 := by
      rw [heckeMultiplicativeWeight_apply_of_isCoprimeTo χ
        (Modulus.mem_integralIdealsPrimeTo.mp 𝔞.2)]
      exact Units.ne_zero _
    refine mul_left_cancel₀ h𝔞_ne0 ?_
    rw [harch_y₀]
    calc _ = (heckeMultiplicativeWeight χ (𝔞 : Ideal (𝓞 F)) *
              heckeMultiplicativeWeight χ (𝔠 : Ideal (𝓞 F)) *
              (archChar p m v (mixedEmbedding F (algebraMap (𝓞 F) F α)))⁻¹) *
            (heckeMultiplicativeWeight χ (𝔞' : Ideal (𝓞 F)) *
              heckeMultiplicativeWeight χ (𝔠' : Ideal (𝓞 F)) *
              (archChar p m v (mixedEmbedding F (algebraMap (𝓞 F) F α')))⁻¹) *
            (archChar p m v (mixedEmbedding F (z₀ : F)))⁻¹ := by ring
      _ = (archChar p m v (mixedEmbedding F (z₀ : F)))⁻¹ := by
            rw [hchar_α, hchar_α']
            change (archChar p m v _ * (archChar p m v _)⁻¹) *
              (archChar p m v _ * (archChar p m v _)⁻¹) * _ = _
            rw [mul_inv_cancel₀ hα_arch_ne, mul_inv_cancel₀ hα'_arch_ne, one_mul, one_mul]
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ h𝔞_ne0, one_mul]
  rw [hgs_eq, hW, hchar_cc', hinv_a']
  linear_combination (-Complex.I) ^ harmonicDeg p m *
    (heckeGaussSum χ (y₀ : F) hy₀_dual / (Real.sqrt (Ideal.absNorm 𝔣 : ℝ) : ℂ)) *
    finiteCondWeightRing χ⁻¹ b * hprod_cancel.symm

end IdelicZeta
