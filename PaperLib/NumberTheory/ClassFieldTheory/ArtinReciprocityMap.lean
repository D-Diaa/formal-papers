module

public import Mathlib.FieldTheory.Galois.Abelian
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Basic

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import TauCeti.NumberTheory.NumberField.Frobenius.Restriction
import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact

/-!
# The Classical Ray-Class Artin Reciprocity Law

This module formulates the classical ideal-theoretic Artin reciprocity law for an extension `K / k`
of number fields at a modulus `𝔪` (`NumberField.HasArtinReciprocityForModulus`) and the weak Artin
reciprocity property asserting the existence of an admissible modulus satisfying reciprocity
(`NumberField.HasWeakArtinReciprocity`), together with their basic functorial properties and the
bridge to the ray-class Artin map `TauCeti.ClassFieldTheory.rayClassArtinMap`.

All results are proved under standard Lean axioms.

## Main definitions

* `NumberField.HasArtinReciprocityForModulus`: existence of a subgroup `H` of the ray class group
  `Cl_𝔪` and a group isomorphism `Cl_𝔪 ⧸ H ≃* Gal(K / k)` sending the class of each prime ideal
  `𝔭` coprime to `𝔪` to an arithmetic Frobenius element at every prime `Q` above `𝔭`.
* `NumberField.HasWeakArtinReciprocity`: existence of an admissible modulus `𝔪` for `K / k`
  satisfying `HasArtinReciprocityForModulus k K 𝔪`.

## Main results

* `NumberField.hasArtinReciprocityForModulus_iff_exists_surjective`: equivalence with the existence
  of a surjective homomorphism `Cl_𝔪 →* Gal(K / k)` sending prime ideals to arithmetic Frobenii.
* `NumberField.HasArtinReciprocityForModulus.of_dvd`: inflation from a modulus `𝔪` to any multiple
  `𝔫` with `𝔪 ∣ 𝔫`.
* `NumberField.HasArtinReciprocityForModulus.isMulCommutative` and
  `NumberField.HasArtinReciprocityForModulus.isAbelianGalois`: Artin reciprocity at any modulus
  forces the Galois group to be abelian.
* `NumberField.HasArtinReciprocityForModulus.tower_bot`: restriction to Galois subextensions.
* `NumberField.HasArtinReciprocityForModulus.self`: the trivial extension `k / k` satisfies Artin
  reciprocity at every modulus.
* `NumberField.hasArtinReciprocityForModulus_of_isAdmissibleModulus`: every admissible modulus of
  an abelian extension satisfies `HasArtinReciprocityForModulus`.
* `NumberField.hasWeakArtinReciprocity_of_isAbelianGalois`: every finite abelian extension of
  number fields satisfies `HasWeakArtinReciprocity`.
* `NumberField.exists_admissibleModulus_dvd_and_hasArtinReciprocity`: every modulus divides an
  admissible modulus satisfying Artin reciprocity.
-/

public section

open IsDedekindDomain TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped NumberField

namespace NumberField

section General

variable (k K : Type*) [Field k] [NumberField k] [Field K] [Algebra k K]

/-- Classical Artin reciprocity for an extension `K / k` at a modulus `𝔪`: there exist a subgroup
`H ≤ Cl_𝔪` and a group isomorphism `Cl_𝔪 ⧸ H ≃* Gal(K / k)` carrying the ray class of every prime
ideal `𝔭` coprime to `𝔪` to an arithmetic Frobenius element at every prime `Q ∣ 𝔭`. -/
def HasArtinReciprocityForModulus (𝔪 : Modulus k) : Prop :=
  ∃ (H : Subgroup (RayClassGroup 𝔪)) (φ : (RayClassGroup 𝔪 ⧸ H) ≃* (K ≃ₐ[k] K)),
    ∀ (𝔭 : HeightOneSpectrum (𝓞 k)) (h𝔭 : 𝔭.asIdeal ∈ integralIdealsPrimeTo 𝔪)
      (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
      IsArithFrobAt (𝓞 k) (φ (QuotientGroup.mk (idealClass 𝔪 ⟨𝔭.asIdeal, h𝔭⟩))) Q

/-- Unfolding equation for `HasArtinReciprocityForModulus`. -/
theorem HasArtinReciprocityForModulus_def (𝔪 : Modulus k) :
    HasArtinReciprocityForModulus k K 𝔪 =
      (∃ (H : Subgroup (RayClassGroup 𝔪)) (φ : (RayClassGroup 𝔪 ⧸ H) ≃* (K ≃ₐ[k] K)),
        ∀ (𝔭 : HeightOneSpectrum (𝓞 k)) (h𝔭 : 𝔭.asIdeal ∈ integralIdealsPrimeTo 𝔪)
          (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
          IsArithFrobAt (𝓞 k) (φ (QuotientGroup.mk (idealClass 𝔪 ⟨𝔭.asIdeal, h𝔭⟩))) Q) := by
  rfl

/-- `HasArtinReciprocityForModulus k K 𝔪` holds if and only if there is a surjective group
homomorphism `ψ : Cl_𝔪 →* Gal(K / k)` carrying every prime ideal `𝔭` coprime to `𝔪` to an
arithmetic Frobenius element at every prime `Q` lying over `𝔭`. -/
theorem hasArtinReciprocityForModulus_iff_exists_surjective (𝔪 : Modulus k) :
    HasArtinReciprocityForModulus k K 𝔪 ↔
      ∃ ψ : RayClassGroup 𝔪 →* (K ≃ₐ[k] K),
        Function.Surjective ψ ∧
        ∀ (𝔭 : HeightOneSpectrum (𝓞 k)) (h𝔭 : 𝔭.asIdeal ∈ integralIdealsPrimeTo 𝔪)
          (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
          IsArithFrobAt (𝓞 k) (ψ (idealClass 𝔪 ⟨𝔭.asIdeal, h𝔭⟩)) Q := by
  constructor
  · rintro ⟨H, φ, hφ⟩
    refine ⟨φ.toMonoidHom.comp (QuotientGroup.mk' H),
      φ.surjective.comp (QuotientGroup.mk'_surjective H), ?_⟩
    intro 𝔭 h𝔭 Q hQp hQl
    exact hφ 𝔭 h𝔭 Q
  · rintro ⟨ψ, hsurj, hψ⟩
    refine ⟨ψ.ker, QuotientGroup.quotientKerEquivOfSurjective ψ hsurj, ?_⟩
    intro 𝔭 h𝔭 Q hQp hQl
    exact hψ 𝔭 h𝔭 Q

end General

/-- Inflation of Artin reciprocity along a divisibility of moduli `𝔪 ∣ 𝔫`. -/
theorem HasArtinReciprocityForModulus.of_dvd {k K : Type*} [Field k] [NumberField k]
    [Field K] [Algebra k K] {𝔪 𝔫 : Modulus k} (h : 𝔪 ∣ 𝔫)
    (hrec : HasArtinReciprocityForModulus k K 𝔪) :
    HasArtinReciprocityForModulus k K 𝔫 := by
  rw [hasArtinReciprocityForModulus_iff_exists_surjective] at hrec ⊢
  obtain ⟨ψ, hsurj, hψ⟩ := hrec
  refine ⟨ψ.comp (classMap h), hsurj.comp (classMap_surjective h), ?_⟩
  intro 𝔭 h𝔭 Q hQp hQl
  have h𝔭' : 𝔭.asIdeal ∈ integralIdealsPrimeTo 𝔪 := integralIdealsPrimeTo_antitone h h𝔭
  have hmap : classMap h (idealClass 𝔫 ⟨𝔭.asIdeal, h𝔭⟩) = idealClass 𝔪 ⟨𝔭.asIdeal, h𝔭'⟩ := by
    rw [classMap_idealClass]
    congr 1
    exact Subtype.ext (coe_integralIdealsPrimeToInclusion h ⟨𝔭.asIdeal, h𝔭⟩)
  simpa [MonoidHom.comp_apply, hmap] using hψ 𝔭 h𝔭' Q

/-- If `K / k` satisfies Artin reciprocity at some modulus `𝔪`, then `Gal(K / k)` is commutative. -/
theorem HasArtinReciprocityForModulus.isMulCommutative {k K : Type*} [Field k] [NumberField k]
    [Field K] [Algebra k K] {𝔪 : Modulus k}
    (hrec : HasArtinReciprocityForModulus k K 𝔪) :
    IsMulCommutative (K ≃ₐ[k] K) := by
  obtain ⟨ψ, hsurj, -⟩ := (hasArtinReciprocityForModulus_iff_exists_surjective k K 𝔪).mp hrec
  refine ⟨⟨fun σ τ ↦ ?_⟩⟩
  obtain ⟨a, rfl⟩ := hsurj σ
  obtain ⟨b, rfl⟩ := hsurj τ
  rw [← map_mul, mul_comm, map_mul]

/-- If a Galois extension `K / k` satisfies Artin reciprocity at some modulus `𝔪`, then `K / k` is
an abelian Galois extension. -/
theorem HasArtinReciprocityForModulus.isAbelianGalois {k K : Type*} [Field k] [NumberField k]
    [Field K] [Algebra k K] [IsGalois k K] {𝔪 : Modulus k}
    (hrec : HasArtinReciprocityForModulus k K 𝔪) :
    IsAbelianGalois k K :=
  have : IsMulCommutative (K ≃ₐ[k] K) := hrec.isMulCommutative
  {}

/-- Artin reciprocity at a modulus `𝔪` descends from `K / k` to any Galois subextension `M / k`. -/
theorem HasArtinReciprocityForModulus.tower_bot {k M K : Type*} [Field k] [NumberField k]
    [Field M] [Field K] [Algebra k M] [Algebra M K]
    [Algebra k K] [IsScalarTower k M K] [IsGalois k M] [IsGalois k K] {𝔪 : Modulus k}
    (hrec : HasArtinReciprocityForModulus k K 𝔪) :
    HasArtinReciprocityForModulus k M 𝔪 := by
  rw [hasArtinReciprocityForModulus_iff_exists_surjective] at hrec ⊢
  obtain ⟨ψ, hsurj, hψ⟩ := hrec
  refine ⟨(AlgEquiv.restrictNormalHom M).comp ψ,
    (AlgEquiv.restrictNormalHom_surjective K).comp hsurj, ?_⟩
  intro 𝔭 h𝔭 Q hQp hQl
  obtain ⟨R, -, hRp, hR_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 K) Q ⊥ (by simp)
  have : R.IsPrime := hRp
  have : R.LiesOver Q := ⟨hR_under.symm⟩
  have : R.LiesOver 𝔭.asIdeal := Ideal.LiesOver.trans R Q 𝔭.asIdeal
  have hfrob := hψ 𝔭 h𝔭 R
  have hres := IsArithFrobAt.restrictNormal (M := M) hfrob
  rwa [hR_under] at hres

/-- The trivial extension `k / k` satisfies Artin reciprocity at every modulus `𝔪`. -/
theorem HasArtinReciprocityForModulus.self (k : Type*) [Field k] [NumberField k]
    (𝔪 : Modulus k) :
    HasArtinReciprocityForModulus k k 𝔪 := by
  rw [hasArtinReciprocityForModulus_iff_exists_surjective]
  refine ⟨1, fun σ ↦ ⟨1, Subsingleton.elim _ _⟩, ?_⟩
  intro 𝔭 h𝔭 Q hQp hQl
  have hQne : Q ≠ ⊥ := by
    intro hbot
    apply 𝔭.ne_bot
    rw [hQl.over, Ideal.under, hbot]
    exact Ideal.comap_bot_of_injective _ fun _ _ h ↦ h
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt k Q hQne
  rw [MonoidHom.one_apply, Subsingleton.elim (1 : k ≃ₐ[k] k) σ]
  exact hσ

section GlobalAbelian

variable (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

/-- Weak Artin reciprocity for an extension `K / k` of number fields: there exists an admissible
modulus `𝔪` of `k` at which `K / k` satisfies classical Artin reciprocity. -/
def HasWeakArtinReciprocity : Prop :=
  ∃ 𝔪 : Modulus k, IsAdmissibleModulus k K 𝔪 ∧ HasArtinReciprocityForModulus k K 𝔪

/-- Unfolding equation for `HasWeakArtinReciprocity`. -/
theorem HasWeakArtinReciprocity_def :
    HasWeakArtinReciprocity k K =
      (∃ 𝔪 : Modulus k, IsAdmissibleModulus k K 𝔪 ∧ HasArtinReciprocityForModulus k K 𝔪) := by
  rfl

/-- Every admissible modulus `𝔪` for a finite abelian extension `K / k` satisfies classical Artin
reciprocity via `TauCeti.ClassFieldTheory.rayClassArtinMap`. -/
theorem hasArtinReciprocityForModulus_of_isAdmissibleModulus [IsAbelianGalois k K] (𝔪 : Modulus k)
    (h : IsAdmissibleModulus k K 𝔪) :
    HasArtinReciprocityForModulus k K 𝔪 := by
  rw [hasArtinReciprocityForModulus_iff_exists_surjective]
  refine ⟨rayClassArtinMap 𝔪 h, rayClassArtinMap_surjective h, ?_⟩
  intro 𝔭 h𝔭 Q hQp hQl
  exact isArithFrobAt_rayClassArtinMap_idealClass h ⟨𝔭.asIdeal, h𝔭⟩ Q

/-- Every finite abelian extension `K / k` of number fields satisfies weak Artin reciprocity,
witnessed by its conductor `abelianConductor k K`. -/
theorem hasWeakArtinReciprocity_of_isAbelianGalois [IsAbelianGalois k K] :
    HasWeakArtinReciprocity k K :=
  ⟨abelianConductor k K, isAdmissibleModulus_abelianConductor k K,
    hasArtinReciprocityForModulus_of_isAdmissibleModulus k K
      (abelianConductor k K) (isAdmissibleModulus_abelianConductor k K)⟩

/-- Given any modulus `𝔫` of `k` and a finite abelian extension `K / k`, there exists an admissible
modulus `𝔪` divisible by `𝔫` at which `K / k` satisfies classical Artin reciprocity. -/
theorem exists_admissibleModulus_dvd_and_hasArtinReciprocity [IsAbelianGalois k K]
    (𝔫 : Modulus k) :
    ∃ 𝔪 : Modulus k, 𝔫 ∣ 𝔪 ∧ IsAdmissibleModulus k K 𝔪 ∧ HasArtinReciprocityForModulus k K 𝔪 := by
  classical
  let 𝔪 : Modulus k :=
    ⟨(abelianConductor k K).finitePart * 𝔫.finitePart,
      mul_ne_zero (abelianConductor k K).finitePart_ne_zero 𝔫.finitePart_ne_zero,
      (abelianConductor k K).infinitePart ∪ 𝔫.infinitePart⟩
  have hcond : abelianConductor k K ∣ 𝔪 :=
    Modulus.dvd_iff.mpr ⟨dvd_mul_right _ _, Finset.subset_union_left⟩
  have h𝔫 : 𝔫 ∣ 𝔪 :=
    Modulus.dvd_iff.mpr ⟨dvd_mul_left _ _, Finset.subset_union_right⟩
  have hadm : IsAdmissibleModulus k K 𝔪 := (isAdmissibleModulus_abelianConductor k K).of_dvd hcond
  exact ⟨𝔪, h𝔫, hadm, hasArtinReciprocityForModulus_of_isAdmissibleModulus k K 𝔪 hadm⟩

end GlobalAbelian

end NumberField
