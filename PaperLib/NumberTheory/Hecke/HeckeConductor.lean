/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckeWeight
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One

import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Finite Conductor Ramified Places and Unramified Prime-Power Weights

For any number field `F` (universe-polymorphic) and any continuous Hecke character
`χ : HeckeCharacter F`, this module defines the finite set `ramifiedFinitePlaces χ` of finite
places at which `χ` is ramified, establishes its characterizations and invariance under twists by
complex powers of the idele class norm, evaluates the attached unitary ideal weight
`TauCeti.LFunctions.unitaryHeckeWeight` on ramified and unramified prime-power ideals, restricts
finite prime-power Euler-logarithm sums to unramified bases, and verifies unitarity, `C_F¹`
triviality, and everywhere-unramified conductors for purely imaginary idele-class norm characters.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.Hecke.ramifiedFinitePlaces`: the finite set `S_χ` of finite places of `F`
  in the support of `TauCeti.LFunctions.finiteConductorModulus χ`.

## Main results

* `PaperLib.NumberTheory.Hecke.ramifiedFinitePlaces_def`,
  `PaperLib.NumberTheory.Hecke.mem_ramifiedFinitePlaces_iff`, and
  `PaperLib.NumberTheory.Hecke.mem_ramifiedFinitePlaces_iff_dvd`: characterizations of
  `v ∈ ramifiedFinitePlaces χ` via nonzero conductor exponent `χ.conductorExponent v ≠ 0` and
  ideal divisibility `v.asIdeal ∣ χ.finiteConductor`.
* `PaperLib.NumberTheory.Hecke.ramifiedFinitePlaces_normPow` and
  `PaperLib.NumberTheory.Hecke.ramifiedFinitePlaces_mul_normPow`: emptiness of
  `ramifiedFinitePlaces (HeckeCharacter.normPow F s)` and invariance under idele-norm twists.
* `PaperLib.NumberTheory.Hecke.unitaryHeckeWeight_primePower_eq_zero_of_mem_ramifiedFinitePlaces`
  and `PaperLib.NumberTheory.Hecke.unitaryHeckeWeight_primePower_eq_pow_finiteComponent`: vanishing
  of `unitaryHeckeWeight χ hχ` at ramified prime powers and local-uniformizer evaluation
  `(χ.finiteComponent v u) ^ e` at unramified prime powers.
* `PaperLib.NumberTheory.Hecke.sum_primePowersLE_filter_unramified_eq`: restriction of finite
  prime-power Euler-logarithm sums to unramified prime bases.
* `PaperLib.NumberTheory.Hecke.normPow_neg_I_mul_trivialOnNormOne`: unitarity, `C_F¹`-triviality,
  and everywhere-unramified conductor of `HeckeCharacter.normPow F (-Complex.I * t₀)` for any
  number field `F` and `t₀ : ℝ`.

## References

* E. Hecke, *Eine neue Art von Zetafunktionen und ihre Beziehungen zur Verteilung der Primzahlen:
  Zweite Mitteilung*, Math. Z. **6** (1920), 11–51, `doi:10.1007/bf01202991`.
* J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften **322**,
  Springer-Verlag, Berlin, 1999, `doi:10.1007/978-3-662-03983-0`.
* W. Narkiewicz, *Elementary and Analytic Theory of Algebraic Numbers*, 3rd ed., Springer
  Monographs in Mathematics, Springer-Verlag, Berlin, 2004, `doi:10.1007/978-3-662-07001-7`.
-/

public noncomputable section

open IsDedekindDomain NumberField TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped BigOperators NumberField nonZeroDivisors

namespace PaperLib.NumberTheory.Hecke

section RamifiedPlaces

variable {F : Type*} [Field F] [NumberField F]

/-- The finite set `S_χ` of finite places of `F` at which a Hecke character `χ` is ramified,
defined as the support of `TauCeti.LFunctions.finiteConductorModulus χ`. -/
def ramifiedFinitePlaces (χ : HeckeCharacter F) : Finset (HeightOneSpectrum (𝓞 F)) :=
  (finiteConductorModulus χ).support

/-- Defining equation for `ramifiedFinitePlaces`. -/
theorem ramifiedFinitePlaces_def (χ : HeckeCharacter F) :
    ramifiedFinitePlaces χ = (finiteConductorModulus χ).support :=
  (rfl)

/-- A finite place belongs to `ramifiedFinitePlaces χ` if and only if its conductor exponent is
nonzero. -/
@[simp]
theorem mem_ramifiedFinitePlaces_iff {χ : HeckeCharacter F} {v : HeightOneSpectrum (𝓞 F)} :
    v ∈ ramifiedFinitePlaces χ ↔ χ.conductorExponent v ≠ 0 := by
  rw [ramifiedFinitePlaces_def, mem_support_finiteConductorModulus_iff,
    HeckeCharacter.dvd_finiteConductor_iff]

/-- A finite place belongs to `ramifiedFinitePlaces χ` if and only if `v.asIdeal` divides
`χ.finiteConductor`. -/
theorem mem_ramifiedFinitePlaces_iff_dvd {χ : HeckeCharacter F} {v : HeightOneSpectrum (𝓞 F)} :
    v ∈ ramifiedFinitePlaces χ ↔ v.asIdeal ∣ χ.finiteConductor :=
  mem_support_finiteConductorModulus_iff χ v

end RamifiedPlaces

/-- The set of ramified finite places of any complex power `HeckeCharacter.normPow F s` of the
idele class norm is empty. -/
@[simp]
theorem ramifiedFinitePlaces_normPow (F : Type*) [Field F] [NumberField F] (s : ℂ) :
    ramifiedFinitePlaces (HeckeCharacter.normPow F s) = ∅ := by
  ext v
  simp only [mem_ramifiedFinitePlaces_iff, Finset.notMem_empty, iff_false, not_not]
  exact (HeckeCharacter.finiteConductor_eq_top_iff _).mp (finiteConductor_normPow s) v

section RamifiedWeights

variable {F : Type*} [Field F] [NumberField F]

/-- Twisting a Hecke character `χ` by a complex power `HeckeCharacter.normPow F s` of the idele
class norm preserves `ramifiedFinitePlaces`. -/
@[simp]
theorem ramifiedFinitePlaces_mul_normPow (χ : HeckeCharacter F) (s : ℂ) :
    ramifiedFinitePlaces (χ * HeckeCharacter.normPow F s) = ramifiedFinitePlaces χ := by
  ext v
  rw [mem_ramifiedFinitePlaces_iff_dvd, finiteConductor_mul_normPow,
    ← mem_ramifiedFinitePlaces_iff_dvd]

/-- At any prime-power ideal whose prime base lies in `ramifiedFinitePlaces χ`, the unitary Hecke
weight vanishes. -/
theorem unitaryHeckeWeight_primePower_eq_zero_of_mem_ramifiedFinitePlaces
    {χ : HeckeCharacter F} (hχ : χ.shift = 0) {A : IdealPrimePower F}
    (hA : primePowerBase A ∈ ramifiedFinitePlaces χ) :
    (unitaryHeckeWeight χ hχ).val (A : Ideal (𝓞 F)) = 0 := by
  rw [← primePowerBase_pow_primePowerExponent A, map_pow]
  have hbad : (unitaryHeckeWeight χ hχ).val (primePowerBase A).asIdeal = 0 := by
    rw [← MultiplicativeIdealWeight.mem_badPrimes, badPrimes_unitaryHeckeWeight]
    exact hA
  rw [hbad, zero_pow (primePowerExponent_pos A).ne']

/-- At any prime-power ideal `A` whose prime base `v` is unramified
(`v ∉ ramifiedFinitePlaces χ`), the unitary Hecke weight evaluates to
`(χ.finiteComponent v u) ^ primePowerExponent A` for every uniformizer `u` of
`v.adicCompletion F`. -/
theorem unitaryHeckeWeight_primePower_eq_pow_finiteComponent
    {χ : HeckeCharacter F} (hχ : χ.shift = 0) {A : IdealPrimePower F}
    (hA : primePowerBase A ∉ ramifiedFinitePlaces χ)
    {u : ((primePowerBase A).adicCompletion F)ˣ}
    (hu : IsUniformizer ((primePowerBase A).adicCompletion F) u) :
    (unitaryHeckeWeight χ hχ).val (A : Ideal (𝓞 F)) =
      (χ.finiteComponent (primePowerBase A) u : ℂ) ^ primePowerExponent A := by
  have hndvd : ¬ (primePowerBase A).asIdeal ∣ χ.finiteConductor :=
    fun hdvd ↦ hA (mem_ramifiedFinitePlaces_iff_dvd.mpr hdvd)
  have hu_val := (primePowerBase A).isUniformizer_iff_valued_eq_exp_neg_one.mp hu
  rw [← primePowerBase_pow_primePowerExponent A, map_pow, val_unitaryHeckeWeight,
    heckeMultiplicativeWeight_apply_prime χ hndvd u hu_val]

/-- Filtering `(primePowersLE F X).filter (fun A ↦ x ≤ N(A))` further to prime-power ideals with
unramified prime base `primePowerBase A ∉ ramifiedFinitePlaces χ` leaves the Euler-logarithm sum of
`unitaryHeckeWeight χ hχ` unchanged. -/
theorem sum_primePowersLE_filter_unramified_eq
    {χ : HeckeCharacter F} (hχ : χ.shift = 0) (X x : ℝ) (s : ℂ)
    [DecidablePred fun A : IdealPrimePower F ↦
      primePowerBase A ∉ ramifiedFinitePlaces χ] :
    ∑ A ∈ ((primePowersLE F X).filter
        (fun A : IdealPrimePower F ↦ x ≤ (Ideal.absNorm (A : Ideal (𝓞 F)) : ℝ))).filter
        (fun A : IdealPrimePower F ↦ primePowerBase A ∉ ramifiedFinitePlaces χ),
      (unitaryHeckeWeight χ hχ).val (A : Ideal (𝓞 F)) /
        ((primePowerExponent A : ℂ) * (Ideal.absNorm (A : Ideal (𝓞 F)) : ℂ) ^ s) =
    ∑ A ∈ (primePowersLE F X).filter
        (fun A : IdealPrimePower F ↦ x ≤ (Ideal.absNorm (A : Ideal (𝓞 F)) : ℝ)),
      (unitaryHeckeWeight χ hχ).val (A : Ideal (𝓞 F)) /
        ((primePowerExponent A : ℂ) * (Ideal.absNorm (A : Ideal (𝓞 F)) : ℂ) ^ s) := by
  refine Finset.sum_filter_of_ne fun A _ hne ↦ ?_
  by_contra hmem
  rw [unitaryHeckeWeight_primePower_eq_zero_of_mem_ramifiedFinitePlaces hχ hmem, zero_div] at hne
  exact hne rfl

end RamifiedWeights

/-- For every number field `F` and every `t₀ : ℝ`, the purely imaginary idele-class norm character
`HeckeCharacter.normPow F (-Complex.I * t₀)` is unitary (`shift = 0`), trivial on the norm-one
idele class group `IdeleClassGroup.normOne F`, and unramified at every finite place. -/
theorem normPow_neg_I_mul_trivialOnNormOne (F : Type*) [Field F] [NumberField F] (t₀ : ℝ) :
    let χ := HeckeCharacter.normPow F (-Complex.I * (t₀ : ℂ))
    χ.shift = 0 ∧ (∀ c ∈ IdeleClassGroup.normOne F, χ c = 1) ∧ ramifiedFinitePlaces χ = ∅ := by
  intro χ
  refine ⟨?_, fun c hc ↦ ?_, ramifiedFinitePlaces_normPow F _⟩
  · rw [HeckeCharacter.shift_normPow]
    simp
  · apply Units.ext
    rw [HeckeCharacter.normPow_apply, IdeleClassGroup.mem_normOne_iff.mp hc]
    simp

example (t₀ : ℝ) :
    let χ := HeckeCharacter.normPow ℚ (-Complex.I * (t₀ : ℂ))
    χ.shift = 0 ∧ (∀ c ∈ IdeleClassGroup.normOne ℚ, χ c = 1) ∧ ramifiedFinitePlaces χ = ∅ :=
  normPow_neg_I_mul_trivialOnNormOne ℚ t₀

end PaperLib.NumberTheory.Hecke
