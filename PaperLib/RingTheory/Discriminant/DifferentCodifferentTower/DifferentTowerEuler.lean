/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Different

import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import TauCeti.NumberTheory.NumberField.WorkedExamples.GaussianRationals.Ramification.Basic
import TauCeti.RingTheory.DedekindDomain.Different
import TauCeti.RingTheory.DedekindDomain.Different.Length
import TauCeti.RingTheory.DedekindDomain.Different.Localization
import TauCeti.RingTheory.DedekindDomain.Different.Tower
import TauCeti.RingTheory.DedekindDomain.Discriminant.Ramification

/-!
# Trace-Dual Codifferent, Localization and Tower Laws, Quotient Length, and Ramification

This module develops the trace-dual codifferent API
`PaperLib.RingTheory.Discriminant.traceDualCodifferent`, its principal-different linear
equivalences and quotient length formulas, localization and tower laws for the codifferent and
Dedekind's different ideal, and ramification index criteria for `differentIdeal A B`, complementing
`Mathlib.RingTheory.DedekindDomain.Different` and `TauCeti.RingTheory.DedekindDomain.Different`
under standard Lean axioms.

## Main definitions

All public definitions and results below live in `namespace PaperLib.RingTheory.Discriminant`:

* `traceDualCodifferent`: the trace-dual codifferent `B* = {x ∈ L | Tr_{L/K}(x B) ⊆ A}` as a
  fractional ideal `FractionalIdeal B⁰ L`.
* `traceDualCodifferentEquivOfDifferentSpan`: linear equivalence `B ≃ₗ[B] B*` when
  `differentIdeal A B` is principal.
* `dedekindDifferentQuotientEquivCodifferent`: quotient equivalence `(B ⧸ 𝔇_{B/A}) ≃ₗ[B] (B* ⧸ B)`
  when `differentIdeal A B` is principal.

## Main results

* `traceDualCodifferent_mem_iff`, `traceDualCodifferent_mem_iff_forall_algebraMap`,
  `traceDualCodifferent_coe`, `traceDualCodifferent_mem_iff_isIntegral`,
  `traceDualCodifferent_inv_eq_coeIdeal_differentIdeal`,
  `traceDualCodifferent_mul_coeIdeal_differentIdeal`, `traceDualCodifferent_gal_apply_mem_iff`,
  `traceDualCodifferent_dual_eq_mul_inv`: duality, Galois invariance, and inverse-different
  characterizations of `traceDualCodifferent`.
* `traceDualCodifferent_localization_submodule`, `traceDualCodifferent_localization_fractional`,
  `dedekindDifferent_localization`: localization compatibility for the codifferent and different.
* `traceDualCodifferent_tower`, `dedekindDifferent_tower_multiplicity_of_liesOver`: tower law for
  the codifferent and nonzero-prime multiplicity tower formula for the different.
* `traceDualCodifferent_length_quotient_eq_differentIdeal`,
  `traceDualCodifferent_length_quotient_eq_multiplicity_mul_finrank`: `A`-module length equalities
  for `B* ⧸ B`.
* `ramification_differentIdeal_dvd_iff_one_lt_ramificationIdx_of_isSeparable`,
  `ramification_differentIdeal_dvd_iff_one_lt_ramificationIdx_of_finite`,
  `ramification_differentIdeal_dvd_iff_one_lt_ramificationIdx_of_moduleFinite_int`,
  `ramification_differentIdeal_dvd_iff_one_lt_ramificationIdx_of_charZero`,
  `ramification_differentIdeal_dvd_iff_one_lt_ramificationIdx`,
  `ramification_differentIdeal_pow_sub_one_dvd`: ramification index divisibility criteria and
  lower bound for `differentIdeal A B`.

## References

* [J. Neukirch, *Algebraic number theory*][Neukirch1992] (1999), Springer-Verlag, Berlin,
  Chapter III, §2, doi:10.1007/978-3-662-03983-0, ISBN 3-540-65399-6.
* [J.-P. Serre, *Corps locaux*][serre1968] (1968), Hermann, Paris, Chapter III, §§3, 6,
  MR354618.

## Tags

codifferent, different ideal, trace dual, Dedekind domain, ramification index, tower law
-/

public section

namespace PaperLib.RingTheory.Discriminant

open Module Polynomial Ideal
open scoped nonZeroDivisors NumberField

section TraceDualCodifferent

universe uA uK uB uL

variable (A : Type uA) (K : Type uK) (B : Type uB) (L : Type uL)
  [CommRing A] [Field K] [CommRing B] [Field L]
  [Algebra A K] [Algebra B L] [Algebra A B] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A B L]
  [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A]
  [IsIntegralClosure B A L] [IsDedekindDomain B] [IsFractionRing B L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- The trace-dual codifferent `B* = {x ∈ L | Tr_{L/K}(x B) ⊆ A}` as a fractional ideal
of `B` in `L`. -/
@[expose]
noncomputable def traceDualCodifferent : FractionalIdeal B⁰ L :=
  FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L)

variable {A K B L}

/-- Membership in `traceDualCodifferent` holds iff all trace pairings with elements of `B`
lie in `A`. -/
theorem traceDualCodifferent_mem_iff {x : L} :
    x ∈ traceDualCodifferent A K B L ↔
      ∀ a ∈ (1 : FractionalIdeal B⁰ L), Algebra.traceForm K L x a ∈ (algebraMap A K).range :=
  FractionalIdeal.mem_dual one_ne_zero

/-- Elementwise trace-integral characterization of `traceDualCodifferent`: `x ∈ B*` iff
`Tr_{L/K}(x b) ∈ A` for every `b ∈ B`. -/
theorem traceDualCodifferent_mem_iff_forall_algebraMap {x : L} :
    x ∈ traceDualCodifferent A K B L ↔
      ∀ b : B, Algebra.trace K L (x * algebraMap B L b) ∈ (algebraMap A K).range := by
  rw [traceDualCodifferent_mem_iff]
  constructor
  · intro hx b
    exact hx (algebraMap B L b) ((FractionalIdeal.mem_one_iff _).mpr ⟨b, rfl⟩)
  · intro hx a ha
    obtain ⟨b, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp ha
    exact hx b

/-- Coercion of `traceDualCodifferent` to a `B`-submodule of `L` equals
`Submodule.traceDual A K (1 : Submodule B L)`. -/
@[simp]
theorem traceDualCodifferent_coe :
    (traceDualCodifferent A K B L : Submodule B L) =
      Submodule.traceDual A K (1 : Submodule B L) :=
  FractionalIdeal.coeToSubmodule_dual_one A K L B

/-- Membership in `traceDualCodifferent` coincides with membership in the submodule trace dual. -/
theorem traceDualCodifferent_mem_iff_mem_submodule {x : L} :
    x ∈ traceDualCodifferent A K B L ↔ x ∈ Submodule.traceDual A K (1 : Submodule B L) := by
  rw [← FractionalIdeal.mem_coeToSubmodule, traceDualCodifferent_coe]

/-- Elementwise integrality characterization of `traceDualCodifferent`: `x ∈ B*` iff
`Tr_{L/K}(x b)` is integral over `A` for every `b ∈ B`. -/
theorem traceDualCodifferent_mem_iff_isIntegral {x : L} :
    x ∈ traceDualCodifferent A K B L ↔
      ∀ b : B, IsIntegral A (Algebra.trace K L (x * algebraMap B L b)) := by
  rw [traceDualCodifferent_mem_iff_forall_algebraMap]
  refine forall_congr' fun _ ↦ ?_
  exact IsIntegrallyClosed.isIntegral_iff.symm

/-- `B ⊆ B*`, i.e., `1 ≤ traceDualCodifferent`. -/
theorem traceDualCodifferent_one_le :
    (1 : FractionalIdeal B⁰ L) ≤ traceDualCodifferent A K B L :=
  FractionalIdeal.one_le_dual_one A K

/-- The codifferent is nonzero whenever `L / K` is finite and separable. -/
theorem traceDualCodifferent_ne_zero :
    traceDualCodifferent A K B L ≠ 0 :=
  FractionalIdeal.dual_ne_zero A K one_ne_zero

/-- The inverse of the codifferent equals the fractional different ideal. -/
theorem traceDualCodifferent_inv_eq_coeIdeal_differentIdeal
    [Module.IsTorsionFree A B] :
    (traceDualCodifferent A K B L)⁻¹ = (differentIdeal A B : FractionalIdeal B⁰ L) :=
  (coeIdeal_differentIdeal A K L B).symm

/-- Product identity `B* · 𝔇_{B/A} = 1` as fractional ideals of `B`. -/
theorem traceDualCodifferent_mul_coeIdeal_differentIdeal
    [Module.IsTorsionFree A B] :
    traceDualCodifferent A K B L * (differentIdeal A B : FractionalIdeal B⁰ L) = 1 := by
  rw [← traceDualCodifferent_inv_eq_coeIdeal_differentIdeal
    (A := A) (K := K) (B := B) (L := L)]
  exact mul_inv_cancel₀ traceDualCodifferent_ne_zero

/-- Different-ideal membership dual characterization: `x ∈ B*` iff `x * y ∈ B` for all
`y ∈ 𝔇_{B/A}`. -/
theorem traceDualCodifferent_mem_iff_forall_mem_differentIdeal
    [Module.IsTorsionFree A B] {x : L} :
    x ∈ traceDualCodifferent A K B L ↔
      ∀ y ∈ differentIdeal A B, x * algebraMap B L y ∈ (1 : Submodule B L) := by
  rw [traceDualCodifferent_mem_iff_mem_submodule]
  exact TauCeti.mem_traceDual_one_iff_forall_mem_differentIdeal

/-- Dual characterization of `differentIdeal` via `traceDualCodifferent`: `y ∈ 𝔇_{B/A}` iff
`x * y ∈ B` for all `x ∈ B*`. -/
theorem dedekindDifferent_mem_iff_forall_mem_traceDualCodifferent
    [Module.IsTorsionFree A B] {y : B} :
    y ∈ differentIdeal A B ↔
      ∀ x ∈ traceDualCodifferent A K B L, x * algebraMap B L y ∈ (1 : Submodule B L) := by
  simp only [traceDualCodifferent_mem_iff_mem_submodule]
  exact TauCeti.mem_differentIdeal_iff_forall_mem_traceDual (K := K) (L := L)

/-- The codifferent of an identity extension `A = B`, `K = L` is `1`. -/
@[simp]
theorem traceDualCodifferent_self (R F : Type*) [CommRing R] [Field F]
    [Algebra R F] [IsFractionRing R F] [IsDedekindDomain R] :
    traceDualCodifferent R F R F = 1 := by
  apply inv_injective
  rw [traceDualCodifferent_inv_eq_coeIdeal_differentIdeal
      (A := R) (K := F) (B := R) (L := F),
    TauCeti.differentIdeal_self, FractionalIdeal.coeIdeal_top, inv_one]

/-- Galois invariance of `traceDualCodifferent`. -/
theorem traceDualCodifferent_gal_apply_mem_iff
    {σ : Gal(L/K)} {x : L} :
    σ x ∈ traceDualCodifferent A K B L ↔ x ∈ traceDualCodifferent A K B L := by
  simp only [traceDualCodifferent_mem_iff_mem_submodule]
  exact TauCeti.apply_mem_traceDual_one_iff

/-- Relation between `FractionalIdeal.dual A K I` and `traceDualCodifferent`:
`I* = B* * I⁻¹`. -/
theorem traceDualCodifferent_dual_eq_mul_inv (I : FractionalIdeal B⁰ L) :
    FractionalIdeal.dual A K I = traceDualCodifferent A K B L * I⁻¹ :=
  FractionalIdeal.dual_eq_mul_inv A K I

/-- When `differentIdeal A B = Ideal.span {δ}`, `B ≃ₗ[B] traceDualCodifferent`. -/
noncomputable def traceDualCodifferentEquivOfDifferentSpan
    [Module.IsTorsionFree A B] {δ : B} (hδ : differentIdeal A B = Ideal.span {δ}) :
    B ≃ₗ[B] traceDualCodifferent A K B L :=
  (TauCeti.equivTraceDualOfDifferentIdealEqSpan hδ).trans
    (LinearEquiv.ofEq _ _ (traceDualCodifferent_coe).symm)

/-- Forward evaluation of `traceDualCodifferentEquivOfDifferentSpan`: divides by `δ`. -/
@[simp]
theorem traceDualCodifferent_equivOfDifferentSpan_apply
    [Module.IsTorsionFree A B] {δ : B} (hδ : differentIdeal A B = Ideal.span {δ}) (b : B) :
    ((traceDualCodifferentEquivOfDifferentSpan (A := A) (K := K) (B := B) (L := L) hδ b :
        traceDualCodifferent A K B L) : L) =
      algebraMap B L b / algebraMap B L δ := by
  rw [traceDualCodifferentEquivOfDifferentSpan]
  exact TauCeti.equivTraceDualOfDifferentIdealEqSpan_apply hδ b

/-- Inverse evaluation of `traceDualCodifferentEquivOfDifferentSpan`: multiplies by `δ`. -/
@[simp]
theorem traceDualCodifferent_equivOfDifferentSpan_symm_apply
    [Module.IsTorsionFree A B] {δ : B} (hδ : differentIdeal A B = Ideal.span {δ})
    (x : traceDualCodifferent A K B L) :
    algebraMap B L ((traceDualCodifferentEquivOfDifferentSpan
      (A := A) (K := K) (B := B) (L := L) hδ).symm x) =
      (x : L) * algebraMap B L δ := by
  have h := congrArg Subtype.val
    ((traceDualCodifferentEquivOfDifferentSpan
      (A := A) (K := K) (B := B) (L := L) hδ).apply_symm_apply x)
  rw [traceDualCodifferent_equivOfDifferentSpan_apply] at h
  exact (div_eq_iff (TauCeti.algebraMap_ne_zero_of_differentIdeal_eq_span
    (K := K) (L := L) hδ)).mp h

end TraceDualCodifferent

section Localization

private lemma algebraMap_injective_of_tower (S Sₘ L : Type*) [CommRing S] [CommRing Sₘ] [Field L]
    [Algebra S Sₘ] [Algebra S L] [Algebra Sₘ L] [IsScalarTower S Sₘ L] [IsFractionRing S L] :
    Function.Injective (algebraMap S Sₘ) :=
  Function.Injective.of_comp (f := algebraMap Sₘ L) (g := algebraMap S Sₘ) <| by
    change Function.Injective ((algebraMap Sₘ L).comp (algebraMap S Sₘ))
    rw [← IsScalarTower.algebraMap_eq S Sₘ L]
    exact IsFractionRing.injective S L

universe uR uRm uS uSm uK uL

variable {R : Type uR} {Rₘ : Type uRm} {S : Type uS} {Sₘ : Type uSm} {K : Type uK} {L : Type uL}
  [CommRing R] [CommRing Rₘ] [CommRing S] [CommRing Sₘ] [Field K] [Field L]
  [Algebra R Rₘ] [Algebra R S] [Algebra Rₘ Sₘ] [Algebra S Sₘ]
  [Algebra R K] [Algebra Rₘ K] [IsScalarTower R Rₘ K]
  [Algebra K L] [Algebra R L] [Algebra Rₘ L] [Algebra S L] [Algebra Sₘ L]
  [IsScalarTower R K L] [IsScalarTower Rₘ K L] [IsScalarTower R S L]
  [IsScalarTower Rₘ Sₘ L] [IsScalarTower S Sₘ L]
  {M : Submonoid R} [IsLocalization M Rₘ] [Module.Finite R S]
  [Algebra R Sₘ] [IsScalarTower R S Sₘ] [IsScalarTower R Sₘ L]
  [IsLocalization (Algebra.algebraMapSubmonoid S M) Sₘ]
  [IsDomain R] [IsFractionRing R K] [IsFractionRing S L] [IsIntegrallyClosed R]
  [IsIntegralClosure S R L] [IsIntegralClosure Sₘ Rₘ L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [IsDedekindDomain S] [IsDomain Rₘ] [IsFractionRing Rₘ K] [IsIntegrallyClosed Rₘ]
  [IsDedekindDomain Sₘ] [IsFractionRing Sₘ L]

include M in
/-- Localization of the codifferent submodule: `span Sₘ B* = (Bₘ)*`. -/
theorem traceDualCodifferent_localization_submodule :
    Submodule.span Sₘ (traceDualCodifferent R K S L : Set L) =
      (traceDualCodifferent Rₘ K Sₘ L : Submodule Sₘ L) := by
  change Submodule.span Sₘ ((traceDualCodifferent R K S L : Submodule S L) : Set L) = _
  rw [traceDualCodifferent_coe, traceDualCodifferent_coe]
  exact TauCeti.span_traceDual_one_eq_traceDual_one (M := M)

include M in
/-- Localization of the fractional-ideal codifferent: `(B*).extended L = (Bₘ)*`. -/
theorem traceDualCodifferent_localization_fractional :
    FractionalIdeal.extended L
        (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective (algebraMap S Sₘ)
          (Function.Injective.of_comp (f := algebraMap Sₘ L) (g := algebraMap S Sₘ)
            (by
              change Function.Injective ((algebraMap Sₘ L).comp (algebraMap S Sₘ))
              rw [← IsScalarTower.algebraMap_eq S Sₘ L]
              exact IsFractionRing.injective S L)))
        (traceDualCodifferent R K S L) =
      traceDualCodifferent Rₘ K Sₘ L := by
  let h : S⁰ ≤ Submonoid.comap (algebraMap S Sₘ) Sₘ⁰ :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective (algebraMap S Sₘ)
      (algebraMap_injective_of_tower S Sₘ L)
  apply FractionalIdeal.coeToSubmodule_injective
  refine (FractionalIdeal.coeToSubmodule_extended_eq_span L h _).trans ?_
  have hmap : IsLocalization.map L (algebraMap S Sₘ) h = RingHom.id L := by
    apply IsFractionRing.ringHom_ext (A := S)
    intro s
    rw [IsLocalization.map_eq, RingHom.id_apply, IsScalarTower.algebraMap_apply S Sₘ L]
  rw [hmap]
  simp only [RingHom.id_apply, Set.image_id']
  exact traceDualCodifferent_localization_submodule (M := M)

include K L M in
/-- Localization of the different ideal: `(𝔇_{S/R}).map Sₘ = 𝔇_{Sₘ/Rₘ}`. -/
theorem dedekindDifferent_localization
    [IsTorsionFree R S] [IsTorsionFree Rₘ Sₘ] :
    (differentIdeal R S).map (algebraMap S Sₘ) = differentIdeal Rₘ Sₘ := by
  let h : S⁰ ≤ Submonoid.comap (algebraMap S Sₘ) Sₘ⁰ :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (algebraMap_injective_of_tower S Sₘ L)
  rw [← FractionalIdeal.coeIdeal_inj (K := L),
    ← FractionalIdeal.extended_coeIdeal_eq_map (K := L) L h,
    ← FractionalIdeal.extendedHom'_apply,
    ← traceDualCodifferent_inv_eq_coeIdeal_differentIdeal (A := R) (K := K) (B := S) (L := L),
    ← traceDualCodifferent_inv_eq_coeIdeal_differentIdeal (A := Rₘ) (K := K) (B := Sₘ) (L := L),
    map_inv₀, FractionalIdeal.extendedHom'_apply]
  congr 1
  exact traceDualCodifferent_localization_fractional (M := M)

end Localization

section TowerLaws

universe uA uK uB uL uC uM

variable (A : Type uA) (K : Type uK) (B : Type uB) (L : Type uL) (C : Type uC) (M : Type uM)
  [CommRing A] [Field K] [CommRing B] [Field L] [CommRing C] [Field M]
  [Algebra A K] [Algebra B L] [Algebra C M]
  [Algebra A B] [Algebra B C] [Algebra A C]
  [Algebra K L] [Algebra L M] [Algebra K M]
  [Algebra A L] [Algebra A M] [Algebra B M]
  [IsScalarTower A K L] [IsScalarTower A B L] [IsScalarTower A C M]
  [IsScalarTower A K M] [IsScalarTower B C M] [IsScalarTower B L M] [IsScalarTower K L M]
  [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A]
  [IsDedekindDomain B] [IsFractionRing B L] [IsIntegralClosure B A L]
  [IsDedekindDomain C] [IsFractionRing C M] [IsIntegralClosure C A M]
  [IsIntegralClosure C B M] [IsTorsionFree B C]
  [FiniteDimensional K L] [FiniteDimensional K M] [FiniteDimensional L M]
  [Algebra.IsSeparable K L] [Algebra.IsSeparable K M] [Algebra.IsSeparable L M]

/-- Fractional-ideal codifferent tower law: `(C/A)* = (C/B)* · extendedHom M C (B/A)*`. -/
theorem traceDualCodifferent_tower :
    traceDualCodifferent A K C M =
      traceDualCodifferent B L C M * (traceDualCodifferent A K B L).extendedHom M C :=
  FractionalIdeal.dual_eq_dual_mul_dual A K L B C M

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra in
/-- Multiplicity tower formula stated directly for nonzero prime ideals `Q` over `P`:
`v_Q(𝔇_{C/A}) = v_Q(𝔇_{C/B}) + e(Q/P) * v_P(𝔇_{B/A})`. -/
theorem dedekindDifferent_tower_multiplicity_of_liesOver
    {A' B' C' : Type*} [CommRing A'] [CommRing B'] [CommRing C']
    [IsDedekindDomain A'] [IsDedekindDomain B'] [IsDedekindDomain C']
    [Algebra A' B'] [Algebra B' C'] [Algebra A' C'] [IsScalarTower A' B' C']
    [Module.Finite A' B'] [Module.Finite B' C']
    [IsTorsionFree A' B'] [IsTorsionFree B' C'] [IsTorsionFree A' C']
    [Algebra.IsSeparable (FractionRing A') (FractionRing C')]
    (P : Ideal B') (Q : Ideal C') [P.IsPrime] [Q.IsPrime] [Q.LiesOver P] (hQ : Q ≠ ⊥) :
    multiplicity Q (differentIdeal A' C') =
      multiplicity Q (differentIdeal B' C') +
        Q.ramificationIdx B' * multiplicity P (differentIdeal A' B') := by
  have hP : P ≠ ⊥ :=
    fun h ↦ hQ (Ideal.eq_bot_of_under_eq_bot (R := B') ((Q.over_def P).symm.trans h))
  let P₀ : IsDedekindDomain.HeightOneSpectrum B' := ⟨P, ‹_›, hP⟩
  let Q₀ : IsDedekindDomain.HeightOneSpectrum C' := ⟨Q, ‹_›, hQ⟩
  exact TauCeti.multiplicity_differentIdeal_tower A' P₀ Q₀

end TowerLaws

private lemma codifferent_quotient_length_eq {R S F : Type*} [CommRing R] [CommRing S]
    [Field F] [Algebra R S] [Algebra S F] [Algebra R F] [IsScalarTower R S F]
    {M₁ M₂ : Submodule S F} (h : M₁ = M₂) :
    Module.length R (M₁ ⧸ (1 : Submodule S F).comap M₁.subtype) =
      Module.length R (M₂ ⧸ (1 : Submodule S F).comap M₂.subtype) := by
  subst h
  rfl

section QuotientAndLength

universe uA uK uL uB

variable (A : Type uA) (K : Type uK) (L : Type uL) (B : Type uB)
  [CommRing A] [Field K] [Field L] [CommRing B]
  [Algebra A K] [Algebra B L] [Algebra A B] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A B L]
  [IsDomain A] [IsFractionRing A K] [IsIntegralClosure B A L]
  [IsIntegrallyClosed A] [IsDedekindDomain B] [IsTorsionFree A B]
  [IsFractionRing B L] [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- When `differentIdeal A B = Ideal.span {δ}`, division by `δ` induces a `B`-linear
isomorphism `B ⧸ 𝔇_{B/A} ≃ₗ[B] B* ⧸ B`. -/
noncomputable def dedekindDifferentQuotientEquivCodifferent
    {δ : B} (hδ : differentIdeal A B = Ideal.span {δ}) :
    (B ⧸ differentIdeal A B) ≃ₗ[B]
      ((traceDualCodifferent A K B L : Submodule B L) ⧸
        (1 : Submodule B L).comap (traceDualCodifferent A K B L : Submodule B L).subtype) :=
  (TauCeti.quotientDifferentIdealEquivTraceDualQuotient hδ).trans
    (Submodule.Quotient.equiv _ _
      (LinearEquiv.ofEq (Submodule.traceDual A K (1 : Submodule B L))
        (traceDualCodifferent A K B L : Submodule B L) (traceDualCodifferent_coe).symm)
      (by ext ⟨y, hy⟩; simp [Submodule.mem_comap]))

/-- Representative evaluation of `dedekindDifferentQuotientEquivCodifferent`: if `x ∈ B*`
satisfies `x * δ = b` in `L`, then `[b] ↦ [x]`. -/
theorem dedekindDifferentQuotientEquivCodifferent_mk
    {δ : B} (hδ : differentIdeal A B = Ideal.span {δ}) (b : B)
    (x : (traceDualCodifferent A K B L : Submodule B L))
    (hx : (x : L) * algebraMap B L δ = algebraMap B L b) :
    dedekindDifferentQuotientEquivCodifferent (A := A) (K := K) (B := B) (L := L) hδ
        (Ideal.Quotient.mk (differentIdeal A B) b) =
      Submodule.Quotient.mk x := by
  have hx' : (x : L) ∈ Submodule.traceDual A K (1 : Submodule B L) :=
    (traceDualCodifferent_mem_iff_mem_submodule (A := A) (K := K) (B := B) (L := L)).mp x.2
  have hmk := TauCeti.quotientDifferentIdealEquivTraceDualQuotient_mk hδ b ⟨x.1, hx'⟩ hx
  dsimp only [dedekindDifferentQuotientEquivCodifferent]
  rw [LinearEquiv.trans_apply, hmk]
  rfl

/-- Forward evaluation of `dedekindDifferentQuotientEquivCodifferent` at `[b]`. -/
@[simp]
theorem dedekindDifferentQuotientEquivCodifferent_apply
    {δ : B} (hδ : differentIdeal A B = Ideal.span {δ}) (b : B) :
    dedekindDifferentQuotientEquivCodifferent (A := A) (K := K) (B := B) (L := L) hδ
        (Ideal.Quotient.mk (differentIdeal A B) b) =
      Submodule.Quotient.mk
        (⟨((traceDualCodifferentEquivOfDifferentSpan (A := A) (K := K) (B := B) (L := L)
              hδ b : traceDualCodifferent A K B L) : L),
            (traceDualCodifferentEquivOfDifferentSpan
              (A := A) (K := K) (B := B) (L := L) hδ b).2⟩ :
          (traceDualCodifferent A K B L : Submodule B L)) := by
  refine dedekindDifferentQuotientEquivCodifferent_mk (A := A) (K := K) (B := B) (L := L) hδ b _ ?_
  rw [traceDualCodifferent_equivOfDifferentSpan_apply]
  exact div_mul_cancel₀ _ (TauCeti.algebraMap_ne_zero_of_differentIdeal_eq_span
    (K := K) (L := L) hδ)

/-- Inverse evaluation of `dedekindDifferentQuotientEquivCodifferent` at `[x]`. -/
@[simp]
theorem dedekindDifferentQuotientEquivCodifferent_symm_apply
    {δ : B} (hδ : differentIdeal A B = Ideal.span {δ})
    (x : (traceDualCodifferent A K B L : Submodule B L)) :
    (dedekindDifferentQuotientEquivCodifferent (A := A) (K := K) (B := B) (L := L) hδ).symm
        (Submodule.Quotient.mk x) =
      Ideal.Quotient.mk (differentIdeal A B)
        ((traceDualCodifferentEquivOfDifferentSpan (A := A) (K := K) (B := B) (L := L) hδ).symm
          ⟨(x : L), x.2⟩) := by
  have hx' : (x : L) ∈ Submodule.traceDual A K (1 : Submodule B L) :=
    (traceDualCodifferent_mem_iff_mem_submodule (A := A) (K := K) (B := B) (L := L)).mp x.2
  let b : B := (traceDualCodifferentEquivOfDifferentSpan
    (A := A) (K := K) (B := B) (L := L) hδ).symm ⟨(x : L), x.2⟩
  have hmul : (x : L) * algebraMap B L δ = algebraMap B L b :=
    (traceDualCodifferent_equivOfDifferentSpan_symm_apply hδ ⟨(x : L), x.2⟩).symm
  have hsymm := TauCeti.quotientDifferentIdealEquivTraceDualQuotient_symm_mk hδ b ⟨x.1, hx'⟩ hmul
  dsimp only [dedekindDifferentQuotientEquivCodifferent]
  rw [LinearEquiv.symm_trans_apply]
  exact hsymm

/-- When the different ideal is principal, the quotient `B / 𝔇_{B/A}` and the codifferent
quotient `B* / B` have the same `A`-module length. -/
theorem traceDualCodifferent_length_quotient_eq_differentIdeal
    [Submodule.IsPrincipal (differentIdeal A B)] :
    Module.length A ((traceDualCodifferent A K B L : Submodule B L) ⧸
        (1 : Submodule B L).comap (traceDualCodifferent A K B L : Submodule B L).subtype) =
      Module.length A (B ⧸ differentIdeal A B) := by
  rw [codifferent_quotient_length_eq (R := A) (traceDualCodifferent_coe)]
  exact TauCeti.length_traceDual_quotient_eq_length_quotient_differentIdeal (A := A) (B := B)
    (K := K) (L := L)

/-- In the local/DVR case with finite residue extension, the `A`-module length of `B* / B`
equals `v_{𝔪_B}(𝔇_{B/A}) * [κ(B) : κ(A)]`. -/
theorem traceDualCodifferent_length_quotient_eq_multiplicity_mul_finrank
    [IsLocalRing A] [IsDiscreteValuationRing B] [IsLocalHom (algebraMap A B)]
    [Module.Finite (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B)] :
    Module.length A ((traceDualCodifferent A K B L : Submodule B L) ⧸
        (1 : Submodule B L).comap (traceDualCodifferent A K B L : Submodule B L).subtype) =
      (multiplicity (IsLocalRing.maximalIdeal B) (differentIdeal A B) : ℕ∞) *
        Module.finrank (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B) := by
  rw [codifferent_quotient_length_eq (R := A) (traceDualCodifferent_coe)]
  exact TauCeti.length_traceDual_quotient_eq_multiplicity_mul_finrank (A := A) (B := B)
    (K := K) (L := L)

end QuotientAndLength

section RamificationCriteria

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

universe uA uB

variable (A : Type uA) (B : Type uB)
  [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] [Module.Finite A B] [Module.IsTorsionFree A B]
  [Algebra.IsSeparable (FractionRing A) (FractionRing B)]

/-- Ramification index criterion directly from residue-field separability
`Algebra.IsSeparable (A ⧸ p) (B ⧸ P)`:
`P ∣ differentIdeal A B ↔ 1 < P.ramificationIdx A`. -/
theorem ramification_differentIdeal_dvd_iff_one_lt_ramificationIdx_of_isSeparable
    {p : Ideal A} [p.IsMaximal] (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    [Algebra.IsSeparable (A ⧸ p) (B ⧸ P)] :
    P ∣ differentIdeal A B ↔ 1 < P.ramificationIdx A := by
  have hepos : 0 < P.ramificationIdx A := Ideal.ramificationIdx_pos A P
  constructor
  · intro hP
    by_contra hle
    have he1 : P.ramificationIdx A = 1 := by omega
    have hPbot : P ≠ ⊥ := by
      rintro rfl
      rw [← Ideal.zero_eq_bot, zero_dvd_iff] at hP
      exact differentIdeal_ne_bot hP
    have hpbot : p ≠ ⊥ :=
      fun h ↦ hPbot (Ideal.eq_bot_of_under_eq_bot (R := A) ((P.over_def p).symm.trans h))
    have hp' : p.map (algebraMap A B) ≠ ⊥ :=
      (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective A B)).not.mpr hpbot
    have hPmax : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hPbot
    obtain ⟨Q, h1, h2⟩ := Ideal.eq_prime_pow_mul_coprime hp' P
    rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count p P hp', he1,
      pow_one] at h2
    exact not_dvd_differentIdeal_of_isCoprime_of_isSeparable A P Q
      (Ideal.isCoprime_iff_sup_eq.mpr h1) h2.symm hP
  · intro hgt
    have hle1 : 1 ≤ P.ramificationIdx A - 1 := by omega
    rw [← pow_one P]
    exact (pow_dvd_pow P hle1).trans
      (by
        rw [TauCeti.pow_dvd_differentIdeal_iff_le_multiplicity A Ideal.IsPrime.ne_top']
        exact TauCeti.ramificationIdx_sub_one_le_multiplicity_differentIdeal A P)

private lemma ramification_differentIdeal_dvd_iff_one_lt_of_perfectField
    {p : Ideal A} [p.IsMaximal] (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (hperf : let _ := Ideal.Quotient.field p; PerfectField (A ⧸ p)) :
    P ∣ differentIdeal A B ↔ 1 < P.ramificationIdx A := by
  by_cases hPbot : P = ⊥
  · rw [hPbot, Ideal.ramificationIdx_bot_eq_one, ← Ideal.zero_eq_bot, zero_dvd_iff]
    simp [differentIdeal_ne_bot]
  · have hPmax : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hPbot
    let _ := Ideal.Quotient.field p
    let _ := Ideal.Quotient.field P
    have : PerfectField (A ⧸ p) := hperf
    have : Module.Finite (A ⧸ p) (B ⧸ P) := Module.Finite.of_restrictScalars_finite A _ _
    have : Algebra.IsAlgebraic (A ⧸ p) (B ⧸ P) := Algebra.IsAlgebraic.of_finite _ _
    have : Algebra.IsSeparable (A ⧸ p) (B ⧸ P) :=
      Algebra.IsAlgebraic.isSeparable_of_perfectField
    exact ramification_differentIdeal_dvd_iff_one_lt_ramificationIdx_of_isSeparable
      A B (p := p) P

/-- Ramification index criterion for finite residue fields `Finite (A ⧸ p)`:
`P ∣ differentIdeal A B ↔ 1 < P.ramificationIdx A`. -/
theorem ramification_differentIdeal_dvd_iff_one_lt_ramificationIdx_of_finite
    {p : Ideal A} [p.IsMaximal] [Finite (A ⧸ p)] (P : Ideal B) [P.IsPrime] [P.LiesOver p] :
    P ∣ differentIdeal A B ↔ 1 < P.ramificationIdx A :=
  ramification_differentIdeal_dvd_iff_one_lt_of_perfectField A B (p := p) P
    (let _ := Ideal.Quotient.field p; inferInstance)

/-- Ramification index criterion when `A` is module-finite over `ℤ` (e.g. rings of integers
of number fields): `P ∣ differentIdeal A B ↔ 1 < P.ramificationIdx A`. -/
theorem ramification_differentIdeal_dvd_iff_one_lt_ramificationIdx_of_moduleFinite_int
    [Module.Finite ℤ A] (P : Ideal B) [P.IsPrime] :
    P ∣ differentIdeal A B ↔ 1 < P.ramificationIdx A := by
  by_cases hPbot : P = ⊥
  · rw [hPbot, Ideal.ramificationIdx_bot_eq_one, ← Ideal.zero_eq_bot, zero_dvd_iff]
    simp [differentIdeal_ne_bot]
  · have hfq : Ring.HasFiniteQuotients A := Ring.HasFiniteQuotients.of_module_finite ℤ A
    have hunder : P.under A ≠ ⊥ :=
      fun h ↦ hPbot (Ideal.eq_bot_of_under_eq_bot (R := A) h)
    have : (P.under A).IsMaximal :=
      @Ring.HasFiniteQuotients.maximalOfPrime A _ hfq (P.under A) _ hunder
    have : Finite (A ⧸ P.under A) := hfq.finiteQuotient hunder
    exact ramification_differentIdeal_dvd_iff_one_lt_ramificationIdx_of_finite
      A B (p := P.under A) P

/-- Ramification index criterion when `A ⧸ p` has characteristic zero:
`P ∣ differentIdeal A B ↔ 1 < P.ramificationIdx A`. -/
theorem ramification_differentIdeal_dvd_iff_one_lt_ramificationIdx_of_charZero
    {p : Ideal A} [p.IsMaximal] [CharZero (A ⧸ p)] (P : Ideal B) [P.IsPrime] [P.LiesOver p] :
    P ∣ differentIdeal A B ↔ 1 < P.ramificationIdx A :=
  ramification_differentIdeal_dvd_iff_one_lt_of_perfectField A B (p := p) P
    (let _ := Ideal.Quotient.field p; inferInstance)

/-- Ramification index criterion using `HasSeparableResidueFieldsAt`:
`P ∣ differentIdeal A B ↔ 1 < P.ramificationIdx A`. -/
theorem ramification_differentIdeal_dvd_iff_one_lt_ramificationIdx
    (P : Ideal B) [P.IsPrime] [Algebra.HasSeparableResidueFieldsAt A B (P.under A)] :
    P ∣ differentIdeal A B ↔ 1 < P.ramificationIdx A := by
  have he : 0 < P.ramificationIdx A := Ideal.ramificationIdx_pos A P
  rw [dvd_differentIdeal_iff, ← Ideal.ramificationIdx_eq_one_iff]
  omega

/-- Divisibility lower bound: `P ^ (e - 1) ∣ differentIdeal A B` for `e = P.ramificationIdx A`. -/
theorem ramification_differentIdeal_pow_sub_one_dvd
    (P : Ideal B) [P.IsPrime] :
    P ^ (P.ramificationIdx A - 1) ∣ differentIdeal A B := by
  rw [TauCeti.pow_dvd_differentIdeal_iff_le_multiplicity A Ideal.IsPrime.ne_top']
  exact TauCeti.ramificationIdx_sub_one_le_multiplicity_differentIdeal A P

end RamificationCriteria

section Witnesses

private lemma isSeparable_fractionRing_ringOfIntegers (K : Type*) [Field K] [NumberField K] :
    let _ := FractionRing.liftAlgebra ℤ (FractionRing (𝓞 K))
    Algebra.IsSeparable (FractionRing ℤ) (FractionRing (𝓞 K)) := by
  let _ := FractionRing.liftAlgebra ℤ (FractionRing (𝓞 K))
  let eZ : FractionRing ℤ ≃+* ℚ := (FractionRing.algEquiv ℤ ℚ).toRingEquiv
  let eK : FractionRing (𝓞 K) ≃+* K := (FractionRing.algEquiv (𝓞 K) K).toRingEquiv
  exact Algebra.IsSeparable.of_equiv_equiv eZ.symm eK.symm
    (RingHom.ext fun x ↦ IsFractionRing.algEquiv_commutes
      (FractionRing.algEquiv ℤ ℚ).symm (FractionRing.algEquiv (𝓞 K) K).symm x)

-- Non-vacuity witness on the trivial extension `ℤ / ℤ`: codifferent `1`, different `⊤`,
-- and relative discriminant `⊤`.
example :
    traceDualCodifferent ℤ ℚ ℤ ℚ = 1 ∧
      differentIdeal ℤ ℤ = ⊤ ∧
      TauCeti.relDiscr ℤ ℤ = ⊤ :=
  ⟨traceDualCodifferent_self ℤ ℚ, TauCeti.differentIdeal_self, TauCeti.relDiscr_self⟩

-- Wild dyadic ramified monogenic witness in `ℚ(i) = CyclotomicField 4 ℚ`:
-- `1 < traceDualCodifferent`, `differentIdeal ℤ (𝓞 K) = (2) ≠ ⊤`, `e = 2`, and `v_𝔭(𝔇) = 2`.
example :
    ∃ (θ : 𝓞 (CyclotomicField 4 ℚ)) (𝔭 : Ideal (𝓞 (CyclotomicField 4 ℚ))),
      Algebra.adjoin ℤ {θ} = ⊤ ∧
      (1 : FractionalIdeal (𝓞 (CyclotomicField 4 ℚ))⁰ (CyclotomicField 4 ℚ)) <
        traceDualCodifferent ℤ ℚ (𝓞 (CyclotomicField 4 ℚ)) (CyclotomicField 4 ℚ) ∧
      differentIdeal ℤ (𝓞 (CyclotomicField 4 ℚ)) ≠ ⊤ ∧
      differentIdeal ℤ (𝓞 (CyclotomicField 4 ℚ)) = Ideal.span {(2 : 𝓞 (CyclotomicField 4 ℚ))} ∧
      𝔭 = Ideal.span {1 + θ} ∧
      𝔭.IsPrime ∧ 𝔭.LiesOver (Ideal.span {(2 : ℤ)}) ∧
      𝔭 ∣ differentIdeal ℤ (𝓞 (CyclotomicField 4 ℚ)) ∧
      𝔭.ramificationIdx ℤ = 2 ∧
      multiplicity 𝔭 (differentIdeal ℤ (𝓞 (CyclotomicField 4 ℚ))) = 2 ∧
      Ideal.span {(2 : ℤ)} ∣ TauCeti.relDiscr ℤ (𝓞 (CyclotomicField 4 ℚ)) ∧
      TauCeti.relDiscr ℤ (𝓞 (CyclotomicField 4 ℚ)) = Ideal.span {(4 : ℤ)} := by
  let K := CyclotomicField 4 ℚ
  have : IsCyclotomicExtension {4} ℚ K := CyclotomicField.isCyclotomicExtension 4 ℚ
  let ζ := IsCyclotomicExtension.zeta 4 ℚ K
  have hζ : IsPrimitiveRoot ζ 4 := IsCyclotomicExtension.zeta_spec 4 ℚ K
  let θ : 𝓞 K := hζ.toInteger
  have hmin : minpoly ℤ θ = X ^ 2 + 1 := by
    have hcyc4 : Polynomial.cyclotomic 4 ℤ = X ^ 2 + 1 := by
      have hprod : (X ^ 2 + 1 : ℤ[X]) * (∏ i ∈ Nat.properDivisors 4, Polynomial.cyclotomic i ℤ) =
          X ^ 4 - 1 := by
        have hpd : Nat.properDivisors 4 = {1, 2} := by decide
        rw [hpd, Finset.prod_insert (by decide), Finset.prod_singleton,
          Polynomial.cyclotomic_one, Polynomial.cyclotomic_two]
        ring
      exact ((Polynomial.eq_cyclotomic_iff (by norm_num : 0 < 4) (X ^ 2 + 1)).mpr hprod).symm
    have hcoe : (θ : K) = ζ := IsPrimitiveRoot.coe_toInteger hζ
    have hμ : IsPrimitiveRoot (θ : K) 4 := hcoe.symm ▸ hζ
    rw [← hcyc4, ← minpoly.algebraMap_eq (FaithfulSMul.algebraMap_injective (𝓞 K) K) θ]
    exact (Polynomial.cyclotomic_eq_minpoly hμ (by norm_num)).symm
  have hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤ := by
    have hcoe : (θ : K) = ζ := IsPrimitiveRoot.coe_toInteger hζ
    rw [hcoe]
    exact IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  let p2 : Ideal ℤ := Ideal.span {(2 : ℤ)}
  let 𝔭 : Ideal (𝓞 K) := Ideal.span {1 + θ}
  have hadj : Algebra.adjoin ℤ {θ} = ⊤ :=
    TauCeti.NumberField.GaussianRationals.adjoin_eq_top hmin hgen
  have hd : differentIdeal ℤ (𝓞 K) = Ideal.span {(2 : 𝓞 K)} :=
    TauCeti.NumberField.GaussianRationals.differentIdeal_eq_span_two hmin hgen
  have hnorm2 : Algebra.norm ℤ (2 : 𝓞 K) = 4 := by
    have hrank : Module.finrank ℤ (𝓞 K) = 2 := by
      rw [NumberField.RingOfIntegers.rank,
        TauCeti.NumberField.GaussianRationals.finrank_eq_two hmin hgen]
    have hcast : (2 : 𝓞 K) = algebraMap ℤ (𝓞 K) 2 := rfl
    rw [hcast, Algebra.norm_algebraMap, hrank]
    norm_num
  have hd_ne_top : differentIdeal ℤ (𝓞 K) ≠ ⊤ := by
    rw [hd, ne_eq, Ideal.span_singleton_eq_top]
    intro hu
    have hunit : IsUnit (Algebra.norm ℤ (2 : 𝓞 K)) := hu.map (Algebra.norm ℤ)
    rw [hnorm2] at hunit
    exact (by decide : ¬ IsUnit (4 : ℤ)) hunit
  have hlt : (1 : FractionalIdeal (𝓞 K)⁰ K) < traceDualCodifferent ℤ ℚ (𝓞 K) K := by
    refine lt_of_le_of_ne traceDualCodifferent_one_le ?_
    intro h1
    apply hd_ne_top
    have hinv : (traceDualCodifferent ℤ ℚ (𝓞 K) K)⁻¹ = 1 := by rw [← h1, inv_one]
    rw [traceDualCodifferent_inv_eq_coeIdeal_differentIdeal,
      ← FractionalIdeal.coeIdeal_top, FractionalIdeal.coeIdeal_inj] at hinv
    exact hinv
  have hp2_max : p2.IsMaximal := Int.ideal_span_isMaximal_of_prime 2
  have hker : RingHom.ker (algebraMap ℤ (𝓞 K)) ≤ p2 := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))]
    exact bot_le
  obtain ⟨P, hPmax, hPunder⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral p2 hker
  have hPprime : P.IsPrime := hPmax.isPrime
  have hPlies : P.LiesOver p2 := ⟨hPunder.symm⟩
  have hPeq : P = 𝔭 :=
    TauCeti.NumberField.GaussianRationals.eq_span_one_add hmin hgen P
  have hp_prime : 𝔭.IsPrime := hPeq ▸ hPprime
  have hp_lies : 𝔭.LiesOver p2 := hPeq ▸ hPlies
  have hp_dvd_diff : 𝔭 ∣ differentIdeal ℤ (𝓞 K) := by
    rw [TauCeti.NumberField.GaussianRationals.differentIdeal_eq_sq hmin hgen 𝔭]
    exact dvd_pow_self 𝔭 (by norm_num)
  have he2 : 𝔭.ramificationIdx ℤ = 2 :=
    TauCeti.NumberField.GaussianRationals.ramificationIdx_eq_two hmin hgen 𝔭
  have hmult2 : multiplicity 𝔭 (differentIdeal ℤ (𝓞 K)) = 2 :=
    TauCeti.NumberField.GaussianRationals.multiplicity_differentIdeal_eq_two hmin hgen 𝔭
  have hp2_dvd_discr : p2 ∣ TauCeti.relDiscr ℤ (𝓞 K) := by
    let _ := FractionRing.liftAlgebra ℤ (FractionRing (𝓞 K))
    have : Algebra.IsSeparable (FractionRing ℤ) (FractionRing (𝓞 K)) :=
      isSeparable_fractionRing_ringOfIntegers K
    have hp2_prime : p2.IsPrime := hp2_max.isPrime
    rw [TauCeti.dvd_relDiscr_iff_exists_not_isUnramifiedAt]
    refine ⟨⟨𝔭, hp_prime, hp_lies⟩, ?_⟩
    exact dvd_differentIdeal_iff.mp hp_dvd_diff
  have hdiscr_eq : TauCeti.relDiscr ℤ (𝓞 K) = Ideal.span {(4 : ℤ)} := by
    rw [TauCeti.relDiscr_def, hd, Ideal.relNorm_singleton, Algebra.intNorm_eq_norm, hnorm2]
  exact ⟨θ, 𝔭, hadj, hlt, hd_ne_top, hd, rfl, hp_prime, hp_lies, hp_dvd_diff, he2, hmult2,
    hp2_dvd_discr, hdiscr_eq⟩

-- Tame ramified monogenic witness in `ℚ(ζ₃) = CyclotomicField 3 ℚ`:
-- at `𝔭 = (ζ₃ - 1)` above `3`, `e = 2` and `v_𝔭(𝔇) = e - 1 = 1`.
example :
    ∃ (θ : 𝓞 (CyclotomicField 3 ℚ)) (𝔭 : Ideal (𝓞 (CyclotomicField 3 ℚ))),
      Algebra.adjoin ℤ {θ} = ⊤ ∧
      𝔭 = Ideal.span {θ - 1} ∧
      𝔭.IsPrime ∧ 𝔭.LiesOver (Ideal.span {(3 : ℤ)}) ∧
      𝔭.ramificationIdx ℤ = 2 ∧
      multiplicity 𝔭 (differentIdeal ℤ (𝓞 (CyclotomicField 3 ℚ))) = 1 ∧
      𝔭 ∣ differentIdeal ℤ (𝓞 (CyclotomicField 3 ℚ)) := by
  let K := CyclotomicField 3 ℚ
  have hcyc3 : IsCyclotomicExtension {3} ℚ K := CyclotomicField.isCyclotomicExtension 3 ℚ
  let ζ := IsCyclotomicExtension.zeta 3 ℚ K
  have hζ : IsPrimitiveRoot ζ 3 := IsCyclotomicExtension.zeta_spec 3 ℚ K
  let θ : 𝓞 K := hζ.toInteger
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let p3 : Ideal ℤ := Ideal.span {(3 : ℤ)}
  let 𝔭 : Ideal (𝓞 K) := Ideal.span {θ - 1}
  have hadj : Algebra.adjoin ℤ {θ} = ⊤ :=
    IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ
  have hp_prime : 𝔭.IsPrime := IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one' 3 hζ
  have hp_lies : 𝔭.LiesOver p3 := by
    have : IsCyclotomicExtension {3 ^ (0 + 1)} ℚ K := by simpa using hcyc3
    have hζ' : IsPrimitiveRoot ζ (3 ^ (0 + 1)) := by simpa using hζ
    exact IsCyclotomicExtension.Rat.liesOver_span_zeta_sub_one 3 0 (hζ := hζ')
  have he2 : 𝔭.ramificationIdx ℤ = 2 := by
    simpa using IsCyclotomicExtension.Rat.ramificationIdx_span_zeta_sub_one' 3 hζ
  have hp3_max : p3.IsMaximal := Int.ideal_span_isMaximal_of_prime 3
  have hp_max : 𝔭.IsMaximal := Ideal.IsPrime.isMaximal hp_prime
    (by
      have : IsCyclotomicExtension {3 ^ (0 + 1)} ℚ K := by simpa using hcyc3
      have hζ' : IsPrimitiveRoot ζ (3 ^ (0 + 1)) := by simpa using hζ
      exact IsCyclotomicExtension.Rat.span_zeta_sub_one_ne_bot 3 0 hζ')
  let _ := FractionRing.liftAlgebra ℤ (FractionRing (𝓞 K))
  have : Algebra.IsSeparable (FractionRing ℤ) (FractionRing (𝓞 K)) :=
    isSeparable_fractionRing_ringOfIntegers K
  have hp3_ne : p3 ≠ ⊥ := by simp [p3]
  have hfin : Finite (ℤ ⧸ p3) :=
    @Ring.HasFiniteQuotients.finiteQuotient ℤ _ inferInstance p3 hp3_ne
  have hmult1 : multiplicity 𝔭 (differentIdeal ℤ (𝓞 K)) = 1 := by
    let _ := Ideal.Quotient.field p3
    let _ := Ideal.Quotient.field 𝔭
    have : Module.Finite (ℤ ⧸ p3) (𝓞 K ⧸ 𝔭) := Module.Finite.of_restrictScalars_finite ℤ _ _
    have : Algebra.IsAlgebraic (ℤ ⧸ p3) (𝓞 K ⧸ 𝔭) := Algebra.IsAlgebraic.of_finite _ _
    have hsep : Algebra.IsSeparable (ℤ ⧸ p3) (𝓞 K ⧸ 𝔭) :=
      Algebra.IsAlgebraic.isSeparable_of_perfectField
    have hne : ((𝔭.ramificationIdx ℤ : ℕ) : ℤ ⧸ p3) ≠ 0 := by
      rw [he2]
      change Ideal.Quotient.mk p3 (2 : ℤ) ≠ 0
      rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      decide
    have htame :=
      (TauCeti.multiplicity_differentIdeal_eq_ramificationIdx_sub_one_iff ℤ 𝔭).mpr ⟨hsep, hne⟩
    omega
  have hp_dvd : 𝔭 ∣ differentIdeal ℤ (𝓞 K) := by
    rw [ramification_differentIdeal_dvd_iff_one_lt_ramificationIdx_of_finite
      ℤ (𝓞 K) (p := p3) 𝔭, he2]
    norm_num
  exact ⟨θ, 𝔭, hadj, rfl, hp_prime, hp_lies, he2, hmult1, hp_dvd⟩

end Witnesses

end PaperLib.RingTheory.Discriminant
