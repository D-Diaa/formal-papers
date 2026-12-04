/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Basic
public import TauCeti.NumberTheory.NumberField.Discriminant.ArtinMap
public import TauCeti.NumberTheory.NumberField.Ideal.UnramifiedArtinMap
public import TauCeti.NumberTheory.NumberField.RamifiedPrimes

import Mathlib.Algebra.Group.IsCommutative
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.FieldTheory.Galois.Abelian.Basic
import TauCeti.NumberTheory.NumberField.ArtinSymbol
import TauCeti.NumberTheory.NumberField.Discriminant.Ramification
import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Hermite
import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Tower
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Ideal.ArtinMap
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.Ideal.KummerDedekind
import TauCeti.NumberTheory.NumberField.Index.Basic
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.NumberTheory.NumberField.Index.Exponent
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import TauCeti.NumberTheory.NumberField.UnramifiedTower
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.Basic
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.Invariants
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.Splitting
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.Ideal.Away
import TauCeti.RingTheory.DedekindDomain.Ideal.UnitsAway
import TauCeti.RingTheory.DedekindDomain.KummerDedekind
import TauCeti.RingTheory.FractionalIdeal.Operations

/-!
# Bridge Between Ramified Prime Support and the Unramified Artin Map

This module unifies the relative discriminant ramified-prime support
`TauCeti.NumberField.ramifiedSupport`
(`TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Basic`) with the ideal-theoretic
Artin reciprocity homomorphism away from the ramified locus
`TauCeti.NumberFieldArithmetic.artinHomAwayRamifiedSupport`
(`TauCeti.NumberTheory.NumberField.Discriminant.ArtinMap`) and the unrestricted unramified Artin
homomorphism `TauCeti.NumberFieldArithmetic.unramifiedArtinHom`
(`TauCeti.NumberTheory.NumberField.Ideal.UnramifiedArtinMap`), under standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.RamifiedArtinUnitLogInterop.primeAway`: wraps a finite place outside a
  finite set `S` as an element of `idealsAway K S`.

## Main results

* `PaperLib.NumberTheory.RamifiedArtinUnitLogInterop.ramifiedSupport_self_empty_simp`: for the
  identity extension `K / K`, `ramifiedSupport K K = ∅`,
  `idealsAway K (ramifiedSupport K K) = ⊤`, and `artinHomAwayRamifiedSupport` is identically `1`.
* `PaperLib.NumberTheory.RamifiedArtinUnitLogInterop.notMem_ramifiedSupport_unramifiedFrobenius`:
  for an abelian Galois extension `L / K` and `v ∉ ramifiedSupport K L`, every prime above `v` is
  unramified, and there exist a prime `Q` above `v` and a unique Frobenius `σ : L ≃ₐ[K] L`
  matching `artinHomAwayRamifiedSupport`.
* `PaperLib.NumberTheory.RamifiedArtinUnitLogInterop.artinHomAwayRamifiedSupport_primeProd_simp`:
  multiplicativity of `artinHomAwayRamifiedSupport` on finite prime-power products coprime to
  `ramifiedSupport K L`.
* Principal-unit triviality, principal-prime Frobenius evaluation, tower compatibility,
  everywhere-unramified specialization, and rational-base Kummer–Dedekind unramifiedness criteria.

## References

* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992] (1999), Springer,
  doi:10.1007/978-3-662-03983-0.
* S. Lang, *Algebraic Number Theory* (1994), Springer, doi:10.1007/978-1-4612-0853-2.
* J.-P. Serre, *Local Fields* (1979), Springer, doi:10.1007/978-1-4757-5673-9.
* [H. Cohen, *A Course in Computational Algebraic Number Theory*][cohen1993] (1993), Springer,
  doi:10.1007/978-3-662-02945-9.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Polynomial
open TauCeti.NumberField TauCeti.NumberFieldArithmetic
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise

namespace PaperLib.NumberTheory.RamifiedArtinUnitLogInterop

section RamifiedSupportCharacterization

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- A finite place `v` of `K` lies in `ramifiedSupport K L` iff some prime of `𝓞 L` above `v`
fails to be unramified over `𝓞 K`. -/
theorem mem_ramifiedSupport_iff_not_isUnramifiedAt (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ ramifiedSupport K L ↔
      ¬ ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal],
        Algebra.IsUnramifiedAt (𝓞 K) Q := by
  constructor
  · intro hv h
    have hv' : v ∈ ramifiedSupport K L := hv
    rw [TauCeti.NumberField.mem_ramifiedSupport_iff_exists] at hv'
    obtain ⟨P, hP⟩ := hv'
    have : P.1.IsPrime := P.2.1
    have : P.1.LiesOver v.asIdeal := P.2.2
    let _ : Algebra.IsUnramifiedAt (𝓞 K) P.1 := h P.1
    have he := Ideal.ramificationIdx_eq_one_of_isUnramifiedAt (R := 𝓞 K) (p := P.1)
    omega
  · intro h
    by_contra hv
    exact h (fun Q _ _ ↦ isUnramifiedAway_ramifiedSupport v hv Q)

/-- A finite place `v` of `K` lies in `ramifiedSupport K L` iff there exists a prime `Q` of `𝓞 L`
lying over `v.asIdeal` at which `𝓞 L` is not unramified over `𝓞 K`. -/
theorem mem_ramifiedSupport_iff_exists_not_isUnramifiedAt (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ ramifiedSupport K L ↔
      ∃ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime), Q.LiesOver v.asIdeal ∧
        ¬ Algebra.IsUnramifiedAt (𝓞 K) Q := by
  rw [mem_ramifiedSupport_iff_not_isUnramifiedAt]
  push Not
  rfl

/-- A finite place `v` of `K` lies outside `ramifiedSupport K L` iff every prime of `𝓞 L` above
`v` is unramified over `𝓞 K`. -/
theorem notMem_ramifiedSupport_iff_isUnramifiedAt (v : HeightOneSpectrum (𝓞 K)) :
    v ∉ ramifiedSupport K L ↔
      ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal],
        Algebra.IsUnramifiedAt (𝓞 K) Q :=
  (mem_ramifiedSupport_iff_not_isUnramifiedAt v).not_left

/-- A finite place `v` of `K` lies in `ramifiedSupport K L` iff `v.asIdeal` divides the relative
discriminant `TauCeti.relDiscr (𝓞 K) (𝓞 L)`. -/
theorem mem_ramifiedSupport_iff_dvd_relDiscr (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ ramifiedSupport K L ↔ v.asIdeal ∣ TauCeti.relDiscr (𝓞 K) (𝓞 L) :=
  TauCeti.NumberField.mem_ramifiedSupport

/-- Every prime `Q` of `𝓞 L` lying over `v ∉ ramifiedSupport K L` is unramified over `𝓞 K`. -/
theorem isUnramifiedAt_of_notMem_ramifiedSupport {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∉ ramifiedSupport K L) (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    Algebra.IsUnramifiedAt (𝓞 K) Q :=
  isUnramifiedAway_ramifiedSupport v hv Q

end RamifiedSupportCharacterization

section IdealsAwayAPI

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- A prime fractional ideal `v.unitOfPrime K` belongs to `idealsAway K S` iff `v ∉ S`. -/
theorem unitOfPrime_mem_idealsAway_iff {S : Finset (HeightOneSpectrum R)}
    {v : HeightOneSpectrum R} :
    v.unitOfPrime K ∈ idealsAway K S ↔ v ∉ S := by
  constructor
  · intro hv
    exact notMem_of_coe_eq_asIdeal hv (v.coe_unitOfPrime K)
  · intro hv
    rw [mem_idealsAway_iff]
    intro w hw
    rw [v.coe_unitOfPrime K]
    exact FractionalIdeal.count_maximal_coprime K w (fun h ↦ hv (h ▸ hw))

variable (K) in
/-- Construct an element of `idealsAway K S` from a height-one prime `v ∉ S`. -/
noncomputable def primeAway {S : Finset (HeightOneSpectrum R)} (v : HeightOneSpectrum R)
    (hv : v ∉ S) : idealsAway K S :=
  ⟨v.unitOfPrime K, unitOfPrime_mem_idealsAway_iff.mpr hv⟩

variable (K) in
/-- The underlying unit fractional ideal of `primeAway K v hv` is `v.unitOfPrime K`. -/
@[scoped simp]
theorem coe_primeAway {S : Finset (HeightOneSpectrum R)} (v : HeightOneSpectrum R)
    (hv : v ∉ S) :
    ((primeAway K v hv : idealsAway K S) : (FractionalIdeal R⁰ K)ˣ) = v.unitOfPrime K :=
  (rfl)

variable (K) in
/-- The underlying fractional ideal of `primeAway K v hv` is `v.asIdeal`. -/
theorem val_primeAway {S : Finset (HeightOneSpectrum R)} (v : HeightOneSpectrum R)
    (hv : v ∉ S) :
    (((primeAway K v hv : idealsAway K S) : (FractionalIdeal R⁰ K)ˣ) :
      FractionalIdeal R⁰ K) = (v.asIdeal : FractionalIdeal R⁰ K) :=
  v.coe_unitOfPrime K

/-- A height-one prime `v ∉ S` gives an integral ideal `v.asIdeal ∈ integralIdealsAway S`. -/
theorem integralPrimeAway_mem {S : Finset (HeightOneSpectrum R)} {v : HeightOneSpectrum R}
    (hv : v ∉ S) : v.asIdeal ∈ integralIdealsAway (R := R) S :=
  mem_integralIdealsAway_iff_isPrimeTo.mpr (Ideal.isPrimeTo_asIdeal_iff.mpr hv)

/-- Membership of a height-one prime ideal in `integralIdealsAway S` is equivalent to `v ∉ S`. -/
theorem integralPrimeAway_mem_iff {S : Finset (HeightOneSpectrum R)}
    {v : HeightOneSpectrum R} :
    v.asIdeal ∈ integralIdealsAway (R := R) S ↔ v ∉ S :=
  mem_integralIdealsAway_iff_isPrimeTo.trans Ideal.isPrimeTo_asIdeal_iff

/-- Embedding `⟨v.asIdeal, _⟩` via `integralIdealsAwayHom` produces `primeAway K v hv`. -/
@[scoped simp]
theorem integralIdealsAwayHom_integralPrimeAway {S : Finset (HeightOneSpectrum R)}
    (v : HeightOneSpectrum R) (hv : v ∉ S) :
    integralIdealsAwayHom K S ⟨v.asIdeal, integralPrimeAway_mem hv⟩ = primeAway K v hv := by
  apply Subtype.ext
  apply Units.ext
  rw [coe_integralIdealsAwayHom, val_primeAway]

end IdealsAwayAPI

section RamifiedSupportIdealsAway

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- `v.unitOfPrime K` lies in `idealsAway K (ramifiedSupport K L)` iff `v ∉ ramifiedSupport K L`.
-/
theorem unitOfPrime_mem_idealsAway_ramifiedSupport_iff {v : HeightOneSpectrum (𝓞 K)} :
    v.unitOfPrime K ∈ idealsAway K (ramifiedSupport K L) ↔ v ∉ ramifiedSupport K L :=
  unitOfPrime_mem_idealsAway_iff

end RamifiedSupportIdealsAway

/-- For the identity extension `K / K`, the ramified support is empty, every invertible
fractional ideal lies in `idealsAway K (ramifiedSupport K K)`, and the Artin map is trivial. -/
theorem ramifiedSupport_self_empty_simp (K : Type*) [Field K] [NumberField K] :
    ramifiedSupport K K = ∅ ∧
      idealsAway K (ramifiedSupport K K) = ⊤ ∧
      ∀ (hab : ∀ σ τ : K ≃ₐ[K] K, Commute σ τ)
        (I : idealsAway K (ramifiedSupport K K)),
        artinHomAwayRamifiedSupport (K := K) (L := K) hab I = 1 := by
  refine ⟨TauCeti.NumberField.ramifiedSupport_self K, ?_, ?_⟩
  · rw [TauCeti.NumberField.ramifiedSupport_self, eq_top_iff]
    intro I _
    rw [mem_idealsAway_iff]
    intro v hv
    exact (Finset.notMem_empty v hv).elim
  · intro hab I
    exact Subsingleton.elim _ _

section UnramifiedFrobeniusAndSplitting

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

/-- For a Galois extension `L / K` and `v ∉ ramifiedSupport K L`, every prime `Q` above `v`
carries a unique arithmetic Frobenius automorphism in `Gal(L / K)`. -/
theorem existsUnique_isArithFrobAt_of_notMem_ramifiedSupport
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ ramifiedSupport K L)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    ∃! σ : L ≃ₐ[K] L, IsArithFrobAt (𝓞 K) σ Q := by
  have : Algebra.IsUnramifiedAt (𝓞 K) Q := isUnramifiedAway_ramifiedSupport v hv Q
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q
    (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)
  exact ⟨σ, hσ, fun τ hτ ↦ NumberField.isArithFrobAt_eq_of_isUnramifiedAt hτ hσ⟩

variable (hab : ∀ σ τ : L ≃ₐ[K] L, Commute σ τ)

/-- At `v ∉ ramifiedSupport K L`, `artinHomAwayRamifiedSupport hab (primeAway K v hv)` evaluates
to the Frobenius automorphism at any prime `Q` above `v`. -/
theorem artinHomAwayRamifiedSupport_primeAway_eq_frob
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ ramifiedSupport K L)
    (Q : Ideal (𝓞 L)) [Q.LiesOver v.asIdeal] (σ : L ≃ₐ[K] L)
    (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    artinHomAwayRamifiedSupport hab (primeAway K v hv) = σ :=
  artinHomAwayRamifiedSupport_apply_prime hab (primeAway K v hv) v
    (val_primeAway K v hv) Q σ hσ

/-- `artinHomAwayRamifiedSupport hab (primeAway K v hv)` is an arithmetic Frobenius at every
prime `Q` of `𝓞 L` lying over `v.asIdeal`. -/
theorem isArithFrobAt_artinHomAwayRamifiedSupport_primeAway
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ ramifiedSupport K L)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    IsArithFrobAt (𝓞 K) (artinHomAwayRamifiedSupport hab (primeAway K v hv)) Q := by
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q
    (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)
  rwa [artinHomAwayRamifiedSupport_primeAway_eq_frob hab hv Q σ hσ]

/-- The integral prime `v.asIdeal` outside `ramifiedSupport K L` maps under
`artinHomAwayRamifiedSupport` to its Frobenius automorphism. -/
theorem artinHomAwayRamifiedSupport_integralPrime_eq_frob
    (v : HeightOneSpectrum (𝓞 K))
    (hmem : v.asIdeal ∈ integralIdealsAway (R := 𝓞 K) (ramifiedSupport K L))
    (Q : Ideal (𝓞 L)) [Q.LiesOver v.asIdeal] (σ : L ≃ₐ[K] L)
    (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    artinHomAwayRamifiedSupport hab
        (integralIdealsAwayHom K (ramifiedSupport K L) ⟨v.asIdeal, hmem⟩) = σ :=
  artinHomAwayRamifiedSupport_apply_prime hab _ v
    (coe_integralIdealsAwayHom (ramifiedSupport K L) ⟨v.asIdeal, hmem⟩) Q σ hσ

/-- For an abelian Galois extension `L / K` and `v ∉ ramifiedSupport K L`:
1. every prime `Q` of `𝓞 L` over `v.asIdeal` is unramified over `𝓞 K`;
2. there exist a prime `Q` over `v.asIdeal` and a unique arithmetic Frobenius `σ : L ≃ₐ[K] L`
   at `Q` such that `artinHomAwayRamifiedSupport hab I = σ` for every representative `I` of
   `v.asIdeal`. -/
theorem notMem_ramifiedSupport_unramifiedFrobenius
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ ramifiedSupport K L) :
    (∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q) ∧
    ∃ (Q : Ideal (𝓞 L)), Q.IsPrime ∧ Q.LiesOver v.asIdeal ∧
      ∃ σ : L ≃ₐ[K] L, IsArithFrobAt (𝓞 K) σ Q ∧
        (∀ τ : L ≃ₐ[K] L, IsArithFrobAt (𝓞 K) τ Q → τ = σ) ∧
        ∀ I : idealsAway K (ramifiedSupport K L),
          ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
            (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) →
          artinHomAwayRamifiedSupport hab I = σ := by
  refine ⟨fun Q _ _ ↦ isUnramifiedAway_ramifiedSupport v hv Q, ?_⟩
  obtain ⟨Q, hQp, hQl⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L)))
  have : Algebra.IsUnramifiedAt (𝓞 K) Q := isUnramifiedAway_ramifiedSupport v hv Q
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q
    (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)
  refine ⟨Q, hQp, hQl, σ, hσ, fun τ hτ ↦ NumberField.isArithFrobAt_eq_of_isUnramifiedAt hτ hσ, ?_⟩
  intro I hI
  exact artinHomAwayRamifiedSupport_apply_prime hab I v hI Q σ hσ

/-- Outside `ramifiedSupport K L`, `artinElementAway` coincides with `artinHomAwayRamifiedSupport`
evaluated at `primeAway K v hv`. -/
theorem artinElementAway_ramifiedSupport_eq_primeAway
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ ramifiedSupport K L) :
    artinElementAway hab (ramifiedSupport K L) isUnramifiedAway_ramifiedSupport v =
      artinHomAwayRamifiedSupport hab (primeAway K v hv) := by
  rw [artinHomAwayRamifiedSupport_def]
  exact (artinHomAway_apply_eq_artinElementAway hab (ramifiedSupport K L)
    isUnramifiedAway_ramifiedSupport (primeAway K v hv) v (val_primeAway K v hv)).symm

/-- At `v ∉ ramifiedSupport K L`, `artinHomAwayRamifiedSupport hab (primeAway K v hv) = 1` iff a
prime `Q` above `v.asIdeal` has residue degree `1` over `𝓞 K`. -/
theorem artinHomAwayRamifiedSupport_primeAway_eq_one_iff_inertiaDeg_eq_one
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ ramifiedSupport K L)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    artinHomAwayRamifiedSupport hab (primeAway K v hv) = 1 ↔ Q.inertiaDeg (𝓞 K) = 1 := by
  let _ := IsMulCommutative.of_comm fun a b : L ≃ₐ[K] L ↦ (hab a b).eq
  have heq : artinHomAwayRamifiedSupport hab (primeAway K v hv) =
      artinElement hab v.asIdeal (isUnramifiedAway_ramifiedSupport v hv) := by
    rw [← artinElementAway_ramifiedSupport_eq_primeAway hab hv,
      artinElementAway_eq_artinElement hab (ramifiedSupport K L)
        isUnramifiedAway_ramifiedSupport hv]
  rw [heq, ← ConjClasses.mk_injective.eq_iff, ← ConjClasses.one_eq_mk_one,
    ← artinSymbol_eq_mk_artinElement hab v.asIdeal (isUnramifiedAway_ramifiedSupport v hv)]
  exact artinSymbol_eq_one_iff_inertiaDeg_eq_one v.asIdeal
    (isUnramifiedAway_ramifiedSupport v hv) Q

/-- At `v ∉ ramifiedSupport K L`, `artinHomAwayRamifiedSupport hab (primeAway K v hv) = 1` iff
`v.asIdeal` splits completely in `L`, i.e., `(v.asIdeal.primesOver (𝓞 L)).ncard = [L : K]`. -/
theorem artinHomAwayRamifiedSupport_primeAway_eq_one_iff_splitsCompletely
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ ramifiedSupport K L) :
    artinHomAwayRamifiedSupport hab (primeAway K v hv) = 1 ↔
      (v.asIdeal.primesOver (𝓞 L)).ncard = Module.finrank K L := by
  let _ := IsMulCommutative.of_comm fun a b : L ≃ₐ[K] L ↦ (hab a b).eq
  have heq : artinHomAwayRamifiedSupport hab (primeAway K v hv) =
      artinElement hab v.asIdeal (isUnramifiedAway_ramifiedSupport v hv) := by
    rw [← artinElementAway_ramifiedSupport_eq_primeAway hab hv,
      artinElementAway_eq_artinElement hab (ramifiedSupport K L)
        isUnramifiedAway_ramifiedSupport hv]
  rw [heq, ← ConjClasses.mk_injective.eq_iff, ← ConjClasses.one_eq_mk_one,
    ← artinSymbol_eq_mk_artinElement hab v.asIdeal (isUnramifiedAway_ramifiedSupport v hv)]
  exact artinSymbol_eq_one_iff_ncard_primesOver_eq_finrank v.asIdeal
    (isUnramifiedAway_ramifiedSupport v hv)

/-- If `v.asIdeal` splits completely in `L`, then `v ∉ ramifiedSupport K L`, every prime `Q` above
`v.asIdeal` is unramified, and its stabilizer in `Gal(L / K)` is trivial. -/
theorem notMem_ramifiedSupport_of_splitsCompletely
    {v : HeightOneSpectrum (𝓞 K)}
    (hsplit : (v.asIdeal.primesOver (𝓞 L)).ncard = Module.finrank K L)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    v ∉ ramifiedSupport K L ∧
      Algebra.IsUnramifiedAt (𝓞 K) Q ∧
      MulAction.stabilizer (L ≃ₐ[K] L) Q = ⊥ := by
  refine ⟨(notMem_ramifiedSupport_iff_isUnramifiedAt v).mpr
    (fun Q' _ _ ↦ Ideal.isUnramifiedAt_of_ncard_primesOver_eq_finrank v.asIdeal hsplit Q'),
    Ideal.isUnramifiedAt_of_ncard_primesOver_eq_finrank v.asIdeal hsplit Q, ?_⟩
  exact (ncard_primesOver_eq_finrank_iff_stabilizer_eq_bot K L v.asIdeal Q).mp hsplit

end UnramifiedFrobeniusAndSplitting

section Multiplicativity

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (hab : ∀ σ τ : L ≃ₐ[K] L, Commute σ τ)

/-- `artinHomAwayRamifiedSupport` maps `1` to `1`. -/
theorem artinHomAwayRamifiedSupport_one :
    artinHomAwayRamifiedSupport (L := L) hab 1 = 1 :=
  map_one _

/-- `artinHomAwayRamifiedSupport` is multiplicative on `idealsAway K (ramifiedSupport K L)`. -/
theorem artinHomAwayRamifiedSupport_mul (I J : idealsAway K (ramifiedSupport K L)) :
    artinHomAwayRamifiedSupport hab (I * J) =
      artinHomAwayRamifiedSupport hab I * artinHomAwayRamifiedSupport hab J :=
  map_mul _ I J

/-- `artinHomAwayRamifiedSupport` preserves inverses. -/
theorem artinHomAwayRamifiedSupport_inv (I : idealsAway K (ramifiedSupport K L)) :
    artinHomAwayRamifiedSupport hab I⁻¹ = (artinHomAwayRamifiedSupport hab I)⁻¹ :=
  map_inv _ I

/-- `artinHomAwayRamifiedSupport` preserves division. -/
theorem artinHomAwayRamifiedSupport_div (I J : idealsAway K (ramifiedSupport K L)) :
    artinHomAwayRamifiedSupport hab (I / J) =
      artinHomAwayRamifiedSupport hab I / artinHomAwayRamifiedSupport hab J :=
  map_div _ I J

/-- `artinHomAwayRamifiedSupport` preserves natural-number powers. -/
theorem artinHomAwayRamifiedSupport_pow (I : idealsAway K (ramifiedSupport K L)) (n : ℕ) :
    artinHomAwayRamifiedSupport hab (I ^ n) = artinHomAwayRamifiedSupport hab I ^ n :=
  map_pow _ I n

/-- `artinHomAwayRamifiedSupport` preserves integer powers. -/
theorem artinHomAwayRamifiedSupport_zpow (I : idealsAway K (ramifiedSupport K L)) (n : ℤ) :
    artinHomAwayRamifiedSupport hab (I ^ n) = artinHomAwayRamifiedSupport hab I ^ n :=
  map_zpow _ I n

/-- Formula for `artinHomAwayRamifiedSupport` as a `finprod` weighted by `FractionalIdeal.count`.
-/
theorem artinHomAwayRamifiedSupport_finprod_count
    (I : idealsAway K (ramifiedSupport K L)) :
    artinHomAwayRamifiedSupport hab I =
      let _ := IsMulCommutative.of_comm fun a b : L ≃ₐ[K] L ↦ (hab a b).eq
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        artinElementAway hab (ramifiedSupport K L) isUnramifiedAway_ramifiedSupport v ^
          FractionalIdeal.count K v
            ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [artinHomAwayRamifiedSupport_def]
  exact artinHomAway_apply hab (ramifiedSupport K L) isUnramifiedAway_ramifiedSupport I

/-- Multiplicativity of `artinHomAwayRamifiedSupport` on prime-power products coprime to
`ramifiedSupport K L`. -/
theorem artinHomAwayRamifiedSupport_primeProd_simp {ι : Type*}
    (s : Finset ι) (v : ι → HeightOneSpectrum (𝓞 K))
    (hv : ∀ i ∈ s, v i ∉ ramifiedSupport K L)
    (k : ι → ℤ) (Q : ι → Ideal (𝓞 L))
    (hQ : ∀ i ∈ s, (Q i).LiesOver (v i).asIdeal)
    (σ : ι → L ≃ₐ[K] L) (hσ : ∀ i ∈ s, IsArithFrobAt (𝓞 K) (σ i) (Q i))
    (I : idealsAway K (ramifiedSupport K L))
    (hI : (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = ∏ i ∈ s, (v i).unitOfPrime K ^ k i) :
    artinHomAwayRamifiedSupport hab I =
      let _ := IsMulCommutative.of_comm fun a b : L ≃ₐ[K] L ↦ (hab a b).eq
      ∏ i ∈ s, σ i ^ k i := by
  have : IsMulCommutative (L ≃ₐ[K] L) := IsMulCommutative.of_comm fun a b ↦ (hab a b).eq
  have hI_eq : I = ∏ i ∈ s.attach, primeAway K (v i.1) (hv i.1 i.2) ^ k i.1 := by
    apply Subtype.ext
    rw [hI]
    change _ = (idealsAway K (ramifiedSupport K L)).subtype
      (∏ i ∈ s.attach, primeAway K (v i.1) (hv i.1 i.2) ^ k i.1)
    rw [map_prod]
    simp only [Subgroup.coe_subtype, map_zpow, coe_primeAway]
    exact (Finset.prod_attach s (fun i ↦ (v i).unitOfPrime K ^ k i)).symm
  rw [hI_eq, map_prod]
  refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans
    (Finset.prod_attach s (fun j ↦ σ j ^ k j))
  rw [map_zpow]
  have := hQ i.1 i.2
  rw [artinHomAwayRamifiedSupport_primeAway_eq_frob hab (hv i.1 i.2) (Q i.1) (σ i.1) (hσ i.1 i.2)]

/-- Multiplicativity of `artinHomAwayRamifiedSupport` on integral prime-power products coprime to
`ramifiedSupport K L`. -/
theorem artinHomAwayRamifiedSupport_integralPrimeProd_eq_prod_frob {ι : Type*}
    (s : Finset ι) (v : ι → HeightOneSpectrum (𝓞 K))
    (hv : ∀ i ∈ s, v i ∉ ramifiedSupport K L)
    (e : ι → ℕ) (Q : ι → Ideal (𝓞 L))
    (hQ : ∀ i ∈ s, (Q i).LiesOver (v i).asIdeal)
    (σ : ι → L ≃ₐ[K] L) (hσ : ∀ i ∈ s, IsArithFrobAt (𝓞 K) (σ i) (Q i))
    (I : integralIdealsAway (R := 𝓞 K) (ramifiedSupport K L))
    (hI : (I : Ideal (𝓞 K)) = ∏ i ∈ s, (v i).asIdeal ^ e i) :
    artinHomAwayRamifiedSupport hab (integralIdealsAwayHom K (ramifiedSupport K L) I) =
      let _ := IsMulCommutative.of_comm fun a b : L ≃ₐ[K] L ↦ (hab a b).eq
      ∏ i ∈ s, σ i ^ e i := by
  have : IsMulCommutative (L ≃ₐ[K] L) := IsMulCommutative.of_comm fun a b ↦ (hab a b).eq
  have hcoe_prod : ∀ t : Finset ι,
      ((∏ i ∈ t, (v i).asIdeal ^ e i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
        ∏ i ∈ t, ((v i).asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ e i := by
    intro t
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons, FractionalIdeal.coeIdeal_mul,
        FractionalIdeal.coeIdeal_pow, ih]
  have hfrac : ((integralIdealsAwayHom K (ramifiedSupport K L) I :
      idealsAway K (ramifiedSupport K L)) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) =
      ∏ i ∈ s, (v i).unitOfPrime K ^ (e i : ℤ) := by
    apply Units.ext
    rw [coe_integralIdealsAwayHom, hI, Units.coe_prod, hcoe_prod s]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Units.val_zpow_eq_zpow_val, coe_unitOfPrime, zpow_natCast]
  have hz := artinHomAwayRamifiedSupport_primeProd_simp hab s v hv (fun i ↦ (e i : ℤ))
    Q hQ σ hσ (integralIdealsAwayHom K (ramifiedSupport K L) I) hfrac
  simpa only [zpow_natCast] using hz

/-- `artinHomAwayRamifiedSupport hab` is uniquely characterized among monoid homomorphisms out of
`idealsAway K (ramifiedSupport K L)` by sending every unramified prime to its Frobenius. -/
theorem artinHomAwayRamifiedSupport_eq_of_apply_prime
    (φ : idealsAway K (ramifiedSupport K L) →* (L ≃ₐ[K] L))
    (hφ : ∀ (I : idealsAway K (ramifiedSupport K L)) (v : HeightOneSpectrum (𝓞 K)),
      v ∉ ramifiedSupport K L →
      ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
        (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) →
      ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver v.asIdeal) (σ : L ≃ₐ[K] L),
        IsArithFrobAt (𝓞 K) σ Q → φ I = σ) :
    φ = artinHomAwayRamifiedSupport (L := L) hab := by
  rw [artinHomAwayRamifiedSupport_def]
  exact artinHomAway_eq_of_apply_prime hab (ramifiedSupport K L)
    isUnramifiedAway_ramifiedSupport φ hφ

end Multiplicativity

section PrincipalUnitsAndPrimes

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- The principal fractional ideal generated by a ring-of-integers unit `u : (𝓞 K)ˣ` belongs to
`idealsAway K (ramifiedSupport K L)`. -/
theorem spanSingleton_unit_mem_idealsAway (u : (𝓞 K)ˣ) :
    _root_.toPrincipalIdeal (𝓞 K) K
        (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u) ∈
      idealsAway K (ramifiedSupport K L) := by
  have h1 : _root_.toPrincipalIdeal (𝓞 K) K
      (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u) = 1 :=
    (FractionalIdeal.toPrincipalIdeal_eq_one_iff _).mpr ⟨u, rfl⟩
  rw [h1]
  exact (idealsAway K (ramifiedSupport K L)).one_mem

/-- Any element of `idealsAway K (ramifiedSupport K L)` generated by an integral unit
`u : (𝓞 K)ˣ` maps to `1` under `artinHomAwayRamifiedSupport`. -/
theorem artinHomAwayRamifiedSupport_spanSingleton_unit_eq_one [IsGalois K L]
    (hab : ∀ σ τ : L ≃ₐ[K] L, Commute σ τ)
    (u : (𝓞 K)ˣ) (I : idealsAway K (ramifiedSupport K L))
    (hI : ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ ((u : 𝓞 K) : K)) :
    artinHomAwayRamifiedSupport hab I = 1 := by
  have h1 : _root_.toPrincipalIdeal (𝓞 K) K
      (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u) = 1 :=
    (FractionalIdeal.toPrincipalIdeal_eq_one_iff _).mpr ⟨u, rfl⟩
  have hI1 : I = 1 := by
    apply Subtype.ext
    apply Units.ext
    rw [hI, Subgroup.coe_one, Units.val_one]
    have hcoe := congrArg (fun J : (FractionalIdeal (𝓞 K)⁰ K)ˣ ↦
      (J : FractionalIdeal (𝓞 K)⁰ K)) h1
    simpa [coe_toPrincipalIdeal] using hcoe
  rw [hI1, map_one]

/-- A principal prime ideal `Ideal.span {π} = v.asIdeal` with `v ∉ ramifiedSupport K L` defines an
integral ideal in `integralIdealsAway (ramifiedSupport K L)`. -/
theorem integralPrime_span_mem_of_notMem_ramifiedSupport
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ ramifiedSupport K L)
    {π : 𝓞 K} (hπ : Ideal.span {π} = v.asIdeal) :
    Ideal.span {π} ∈ integralIdealsAway (R := 𝓞 K) (ramifiedSupport K L) := by
  rw [hπ]
  exact integralPrimeAway_mem hv

/-- A fractional ideal unit generated by `π : 𝓞 K` with `Ideal.span {π} = v.asIdeal` and
`v ∉ ramifiedSupport K L` belongs to `idealsAway K (ramifiedSupport K L)`. -/
theorem principalPrime_mem_idealsAway_of_notMem_ramifiedSupport
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ ramifiedSupport K L)
    {π : 𝓞 K} (hπ : Ideal.span {π} = v.asIdeal)
    {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hI : (I : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (π : K)) :
    I ∈ idealsAway K (ramifiedSupport K L) := by
  have hIunit : I = v.unitOfPrime K := by
    apply Units.ext
    rw [hI, v.coe_unitOfPrime K, ← hπ, FractionalIdeal.coeIdeal_span_singleton]
  rw [hIunit]
  exact unitOfPrime_mem_idealsAway_ramifiedSupport_iff.mpr hv

/-- Specialization of `artinHomAwayRamifiedSupport` to a principal prime
`Ideal.span {π} = v.asIdeal` outside `ramifiedSupport K L`. -/
theorem artinHomAwayRamifiedSupport_principalPrime_eq_frob [IsGalois K L]
    (hab : ∀ σ τ : L ≃ₐ[K] L, Commute σ τ)
    {v : HeightOneSpectrum (𝓞 K)}
    {π : 𝓞 K} (hπ : Ideal.span {π} = v.asIdeal)
    (I : idealsAway K (ramifiedSupport K L))
    (hI : ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (π : K))
    (Q : Ideal (𝓞 L)) [Q.LiesOver v.asIdeal] (σ : L ≃ₐ[K] L)
    (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    artinHomAwayRamifiedSupport hab I = σ := by
  have hIv : ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [hI, ← hπ, FractionalIdeal.coeIdeal_span_singleton]
  exact artinHomAwayRamifiedSupport_apply_prime hab I v hIv Q σ hσ

/-- A nonzero `x : K` with unit valuation at every prime of `ramifiedSupport K L` generates a
principal fractional ideal in `idealsAway K (ramifiedSupport K L)`. -/
theorem toPrincipalIdeal_mem_idealsAway_of_valuation_eq_one
    {x : K} (hx0 : x ≠ 0) (hx : ∀ v ∈ ramifiedSupport K L, v.valuation K x = 1) :
    _root_.toPrincipalIdeal (𝓞 K) K (Units.mk0 x hx0) ∈
      idealsAway K (ramifiedSupport K L) := by
  rw [toPrincipalIdeal_mem_idealsAway_iff]
  intro v hv
  exact hx v (by simpa using hv)

/-- Evaluation of `artinHomAwayRamifiedSupport` on the principal fractional ideal of `x ≠ 0`
coprime to `ramifiedSupport K L`, as a finite product weighted by `-WithZero.log (v.valuation K x)`.
-/
theorem artinHomAwayRamifiedSupport_principalCoprime_eq_finprod [IsGalois K L]
    (hab : ∀ σ τ : L ≃ₐ[K] L, Commute σ τ)
    {x : K} (hx0 : x ≠ 0) (hx : ∀ v ∈ ramifiedSupport K L, v.valuation K x = 1) :
    artinHomAwayRamifiedSupport hab
        ⟨_root_.toPrincipalIdeal (𝓞 K) K (Units.mk0 x hx0),
          toPrincipalIdeal_mem_idealsAway_of_valuation_eq_one hx0 hx⟩ =
      let _ := IsMulCommutative.of_comm fun a b : L ≃ₐ[K] L ↦ (hab a b).eq
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        artinElementAway hab (ramifiedSupport K L) isUnramifiedAway_ramifiedSupport v ^
          (-WithZero.log (v.valuation K x)) := by
  have : IsMulCommutative (L ≃ₐ[K] L) := IsMulCommutative.of_comm fun a b ↦ (hab a b).eq
  rw [artinHomAwayRamifiedSupport_finprod_count]
  refine finprod_congr fun v ↦ ?_
  have hcount := FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation (A := 𝓞 K) K v
    (Units.mk0 x hx0)
  rw [Units.val_mk0] at hcount
  change artinElementAway hab (ramifiedSupport K L) isUnramifiedAway_ramifiedSupport v ^
      FractionalIdeal.count K v
        ((_root_.toPrincipalIdeal (𝓞 K) K (Units.mk0 x hx0) :
          (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) = _
  rw [hcount]

end PrincipalUnitsAndPrimes

section TowerAndUnramifiedSpecialization

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- In a tower `K ⊆ M ⊆ L` of number fields, `ramifiedSupport K M ⊆ ramifiedSupport K L`. -/
theorem ramifiedSupport_subset_tower (M : Type*) [Field M] [NumberField M]
    [Algebra K M] [Algebra M L] [IsScalarTower K M L] :
    ramifiedSupport K M ⊆ ramifiedSupport K L :=
  TauCeti.NumberField.ramifiedSupport_mono K

/-- In a tower `K ⊆ M ⊆ L`, every fractional ideal away from `ramifiedSupport K L` lies in
`idealsAway K (ramifiedSupport K M)`. -/
theorem idealsAway_ramifiedSupport_antitone_tower (M : Type*) [Field M] [NumberField M]
    [Algebra K M] [Algebra M L] [IsScalarTower K M L] :
    idealsAway K (ramifiedSupport K L) ≤ idealsAway K (ramifiedSupport K M) :=
  idealsAway_antitone K (ramifiedSupport_subset_tower (K := K) (L := L) M)

/-- Tower compatibility of `artinHomAwayRamifiedSupport`: restricting `artinHomAwayRamifiedSupport`
for `L / K` to an intermediate Galois field `M / K` agrees with `artinHomAwayRamifiedSupport` for
`M / K` composed with `idealsAwayInclusion` along `ramifiedSupport K M ⊆ ramifiedSupport K L`. -/
theorem artinHomAwayRamifiedSupport_restrict_tower [IsGalois K L]
    (hab : ∀ σ τ : L ≃ₐ[K] L, Commute σ τ)
    (M : Type*) [Field M] [NumberField M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] [IsGalois K M] :
    (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) M).comp
        (artinHomAwayRamifiedSupport (L := L) hab) =
      (artinHomAwayRamifiedSupport (L := M)
          (TauCeti.commute_of_tower (K := K) (L := L) (M := M) hab)).comp
        (idealsAwayInclusion K (ramifiedSupport_subset_tower (K := K) (L := L) M)) := by
  rw [artinHomAwayRamifiedSupport_def, artinHomAwayRamifiedSupport_def,
    artinHomAway_restrict (L := L) hab (ramifiedSupport K L)
      isUnramifiedAway_ramifiedSupport M]
  exact artinHomAway_mono (L := M)
    (TauCeti.commute_of_tower (K := K) (L := L) (M := M) hab)
    (ramifiedSupport K M) isUnramifiedAway_ramifiedSupport
    (ramifiedSupport K L) (ramifiedSupport_subset_tower (K := K) (L := L) M)
    (isUnramifiedAway_of_intermediateField M (ramifiedSupport K L)
      isUnramifiedAway_ramifiedSupport)

/-- Pointwise tower compatibility for `artinHomAwayRamifiedSupport`. -/
theorem artinHomAwayRamifiedSupport_restrict_tower_apply [IsGalois K L]
    (hab : ∀ σ τ : L ≃ₐ[K] L, Commute σ τ)
    (M : Type*) [Field M] [NumberField M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] [IsGalois K M]
    (I : idealsAway K (ramifiedSupport K L))
    (J : idealsAway K (ramifiedSupport K M))
    (hIJ : (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = I) :
    AlgEquiv.restrictNormalHom (F := K) (K₁ := L) M
        (artinHomAwayRamifiedSupport hab I) =
      artinHomAwayRamifiedSupport (L := M)
        (TauCeti.commute_of_tower (K := K) (L := L) (M := M) hab) J := by
  have h := DFunLike.congr_fun
    (artinHomAwayRamifiedSupport_restrict_tower (K := K) (L := L) hab M) I
  have hJI : idealsAwayInclusion K (ramifiedSupport_subset_tower (K := K) (L := L) M) I = J :=
    Subtype.ext (by rw [coe_idealsAwayInclusion, hIJ])
  simpa only [MonoidHom.comp_apply, hJI] using h

/-- When `ramifiedSupport K L = ∅`, `artinHomAwayRamifiedSupport` agrees with the everywhere
unrestricted Artin map `unramifiedArtinHom`. -/
theorem artinHomAwayRamifiedSupport_eq_unramifiedArtinHom_of_ramifiedSupport_eq_empty
    [IsGalois K L] (hab : ∀ σ τ : L ≃ₐ[K] L, Commute σ τ)
    (hempty : ramifiedSupport K L = ∅) (I : idealsAway K (ramifiedSupport K L)) :
    artinHomAwayRamifiedSupport hab I =
      unramifiedArtinHom (L := L) hab
        (fun v Q _ _ ↦ isUnramifiedAway_ramifiedSupport v (by simp [hempty]) Q)
        (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) := by
  set hur : ∀ (v : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 L)) [Q.IsPrime]
      [Q.LiesOver v.asIdeal], Algebra.IsUnramifiedAt (𝓞 K) Q :=
    fun v Q _ _ ↦ isUnramifiedAway_ramifiedSupport v (by simp [hempty]) Q
  have hcomp : (unramifiedArtinHom (L := L) hab hur).comp
      (idealsAway K (ramifiedSupport K L)).subtype =
      artinHomAwayRamifiedSupport (L := L) hab := by
    refine artinHomAwayRamifiedSupport_eq_of_apply_prime hab _ fun J v _ hJ Q _ hQl σ hσ ↦ ?_
    have hunit : (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = v.unitOfPrime K :=
      Units.ext (hJ.trans (v.coe_unitOfPrime K).symm)
    rw [MonoidHom.comp_apply, Subgroup.coe_subtype, hunit]
    exact unramifiedArtinHom_apply_prime hab hur v Q σ hσ
  exact (DFunLike.congr_fun hcomp I).symm

/-- Hermite–Minkowski discriminant divisibility bound in terms of `ramifiedSupport K L`. -/
theorem natAbs_discr_dvd_of_ramifiedSupport :
    (NumberField.discr L).natAbs ∣
      (Ideal.absNorm (Ideal.span {((Module.finrank K L).factorial : 𝓞 K)} *
        ∏ v ∈ ramifiedSupport K L, v.asIdeal) * (NumberField.discr K).natAbs) ^
          Module.finrank K L :=
  natAbs_discr_dvd_absNorm_factorial_mul_prod_ramifiedSupport_mul_natAbs_discr_pow

end TowerAndUnramifiedSpecialization

section RationalBaseKummerDedekind

attribute [local instance] Ideal.Quotient.field

/-- Over `ℚ`, a height-one prime `v : HeightOneSpectrum (𝓞 ℚ)` lies in `ramifiedSupport ℚ L` iff
its absolute norm `Ideal.absNorm v.asIdeal` lies in `NumberField.ramifiedPrimes L`. -/
theorem mem_ramifiedSupport_rat_iff_mem_ramifiedPrimes
    {L : Type*} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 ℚ)) :
    v ∈ ramifiedSupport ℚ L ↔ Ideal.absNorm v.asIdeal ∈ NumberField.ramifiedPrimes L := by
  set p := Ideal.absNorm v.asIdeal
  have hp : p.Prime := by
    simpa [p, Rat.HeightOneSpectrum.absNorm_asIdeal] using
      Rat.HeightOneSpectrum.prime_natGenerator v
  rw [TauCeti.NumberField.mem_ramifiedSupport_iff_exists, NumberField.mem_ramifiedPrimes_iff,
    and_iff_right hp, Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  push Not
  constructor
  · rintro ⟨Q, hQ⟩
    have : Q.1.IsPrime := Q.2.1
    have : Q.1.LiesOver v.asIdeal := Q.2.2
    have : Q.1.LiesOver (Ideal.span {(p : ℤ)}) := Rat.HeightOneSpectrum.liesOver_span_absNorm v Q.1
    refine ⟨Q.1, ‹_›, this, ?_⟩
    rw [← Ideal.ramificationIdx_ringOfIntegers_rat_eq_int]
    omega
  · rintro ⟨Q, hQp, hQl, hne⟩
    have hunder : Q.under (𝓞 ℚ) = v.asIdeal := by
      rw [Ideal.under_ringOfIntegers_rat_eq_map, ← hQl.over,
        Ideal.map_span, Set.image_singleton, map_natCast,
        Rat.RingOfIntegers.ideal_span_absNorm_eq_self]
    have hlo : Q.LiesOver v.asIdeal := ⟨hunder.symm⟩
    have hlt : 1 < Q.ramificationIdx (𝓞 ℚ) := by
      have hpos : 0 < Q.ramificationIdx (𝓞 ℚ) := Ideal.ramificationIdx_pos (𝓞 ℚ) Q
      rw [Ideal.ramificationIdx_ringOfIntegers_rat_eq_int] at hpos ⊢
      omega
    exact ⟨⟨Q, hQp, hlo⟩, hlt⟩

/-- Over `ℚ`, a height-one prime `v : HeightOneSpectrum (𝓞 ℚ)` lies in `ramifiedSupport ℚ L` iff
`(Ideal.absNorm v.asIdeal : ℤ) ∣ NumberField.discr L`. -/
theorem mem_ramifiedSupport_rat_iff_dvd_discr
    {L : Type*} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 ℚ)) :
    v ∈ ramifiedSupport ℚ L ↔ (Ideal.absNorm v.asIdeal : ℤ) ∣ NumberField.discr L := by
  have hp : (Ideal.absNorm v.asIdeal).Prime := by
    simpa [Rat.HeightOneSpectrum.absNorm_asIdeal] using
      Rat.HeightOneSpectrum.prime_natGenerator v
  exact (mem_ramifiedSupport_rat_iff_mem_ramifiedPrimes v).trans
    (NumberField.mem_ramifiedPrimes_iff_dvd_discr hp)

private lemma multiplicity_eq_one_of_squarefree_of_irreducible_dvd {R : Type*} [CommRing R]
    [IsDomain R] [UniqueFactorizationMonoid R] {f d : R} (hf : Squarefree f)
    (hd : Irreducible d) (hdvd : d ∣ f) :
    multiplicity d f = 1 := by
  have h1 : 1 ≤ multiplicity d f :=
    (FiniteMultiplicity.of_prime_left hd.prime (hf.ne_zero)).le_multiplicity_of_pow_dvd
      (by simpa using hdvd)
  have hnot2 : ¬ 2 ≤ multiplicity d f := by
    intro h2
    have hsq : d ^ 2 ∣ f :=
      dvd_trans (pow_dvd_pow d h2) (pow_multiplicity_dvd d f)
    rw [sq] at hsq
    exact hd.not_isUnit (hf d hsq)
  omega

/-- General Kummer–Dedekind criterion for avoiding `ramifiedSupport K L`: if `θ : 𝓞 L` has
conductor comaximal with `v.asIdeal` and `minpoly (𝓞 K) θ` is squarefree modulo `v.asIdeal`, then
`v ∉ ramifiedSupport K L`. -/
theorem notMem_ramifiedSupport_of_kummerDedekind
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {v : HeightOneSpectrum (𝓞 K)} {θ : 𝓞 L}
    (hx : (conductor (𝓞 K) θ).comap (algebraMap (𝓞 K) (𝓞 L)) ⊔ v.asIdeal = ⊤)
    (hsq : Squarefree ((minpoly (𝓞 K) θ).map (Ideal.Quotient.mk v.asIdeal))) :
    v ∉ ramifiedSupport K L := by
  rw [TauCeti.NumberField.mem_ramifiedSupport_iff_exists]
  rintro ⟨Q, hQ⟩
  classical
  have : v.asIdeal.IsMaximal := v.isMaximal
  have : Fact v.asIdeal.IsMaximal := ⟨v.isMaximal⟩
  let e := TauCeti.KummerDedekind.primesOverEquivNormalizedFactorsMinPolyMk
    v.isMaximal v.ne_bot hx (IsIntegralClosure.isIntegral (𝓞 K) L θ)
  have hQeq : (e.symm (e Q) : v.asIdeal.primesOver (𝓞 L)) = Q := e.symm_apply_apply Q
  have hram :=
    TauCeti.KummerDedekind.ramificationIdx_primesOverEquivNormalizedFactorsMinPolyMk_symm_apply
      v.isMaximal v.ne_bot hx (IsIntegralClosure.isIntegral (𝓞 K) L θ) (e Q).2
  rw [Subtype.coe_eta, hQeq] at hram
  have hd_irr : Irreducible (e Q : ((𝓞 K) ⧸ v.asIdeal)[X]) :=
    UniqueFactorizationMonoid.irreducible_of_normalized_factor _ (e Q).2
  have hd_dvd : (e Q : ((𝓞 K) ⧸ v.asIdeal)[X]) ∣
      (minpoly (𝓞 K) θ).map (Ideal.Quotient.mk v.asIdeal) :=
    UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (e Q).2
  have hmult : multiplicity (e Q : ((𝓞 K) ⧸ v.asIdeal)[X])
      ((minpoly (𝓞 K) θ).map (Ideal.Quotient.mk v.asIdeal)) = 1 :=
    multiplicity_eq_one_of_squarefree_of_irreducible_dvd hsq hd_irr hd_dvd
  rw [hmult] at hram
  omega

/-- **Rational-base Kummer–Dedekind unramifiedness criterion**: if `θ : 𝓞 L` generates `L` over
`ℚ` and `minpoly ℤ θ` reduces to a squarefree polynomial modulo `p = Ideal.absNorm v.asIdeal`, then
`v ∉ ramifiedSupport ℚ L`. -/
theorem notMem_ramifiedSupport_rat_of_kummerDedekind
    {L : Type*} [Field L] [NumberField L] {θ : 𝓞 L}
    (hgen : Algebra.adjoin ℚ {(θ : L)} = ⊤)
    {v : HeightOneSpectrum (𝓞 ℚ)}
    (hsq : Squarefree ((minpoly ℤ θ).map
      (Ideal.Quotient.mk (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)})))) :
    v ∉ ramifiedSupport ℚ L := by
  set p := Ideal.absNorm v.asIdeal
  have hp : Fact p.Prime := ⟨by
    simpa [p, Rat.HeightOneSpectrum.absNorm_asIdeal] using
      Rat.HeightOneSpectrum.prime_natGenerator v⟩
  let e := Polynomial.mapEquiv (Int.quotientSpanNatEquivZMod p)
  have heq : e ((minpoly ℤ θ).map (Ideal.Quotient.mk (Ideal.span {(p : ℤ)}))) =
      (minpoly ℤ θ).map (Int.castRingHom (ZMod p)) := by
    change ((minpoly ℤ θ).map (Ideal.Quotient.mk (Ideal.span {(p : ℤ)}))).map
        (Int.quotientSpanNatEquivZMod p : _ →+* ZMod p) = _
    rw [Polynomial.map_map]
    congr 1
  have hsq_zmod : Squarefree ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))) := by
    rw [← heq]
    intro x hx
    have hx' : e.symm x * e.symm x ∣
        (minpoly ℤ θ).map (Ideal.Quotient.mk (Ideal.span {(p : ℤ)})) := by
      simpa [map_mul] using map_dvd e.symm.toRingHom hx
    have hu := hsq (e.symm x) hx'
    exact (MulEquiv.isUnit_map e.symm.toMulEquiv).mp hu
  have hndvd_idx : ¬ p ∣ IntegralPrimitiveElement.index (⟨θ, hgen⟩ : IntegralPrimitiveElement L) :=
    IntegralPrimitiveElement.not_dvd_index_of_squarefree_map ⟨θ, hgen⟩ hsq_zmod
  have hndvd_exp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ := by
    intro h
    exact hndvd_idx ((IntegralPrimitiveElement.dvd_index_iff_dvd_exponent ⟨θ, hgen⟩).mpr h)
  rw [TauCeti.NumberField.mem_ramifiedSupport_iff_exists]
  rintro ⟨Q, hQ⟩
  have : Q.1.IsPrime := Q.2.1
  have : Q.1.LiesOver v.asIdeal := Q.2.2
  have : Q.1.LiesOver (Ideal.span {(p : ℤ)}) := Rat.HeightOneSpectrum.liesOver_span_absNorm v Q.1
  let Qz : (Ideal.span {(p : ℤ)}).primesOver (𝓞 L) := ⟨Q.1, ‹_›, ‹_›⟩
  have hram := NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_apply
    hndvd_exp Qz
  have hmem := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hndvd_exp Qz).2
  have hirr : Irreducible ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hndvd_exp Qz :
      (ZMod p)[X])) :=
    NumberField.RingOfIntegers.irreducible_monicFactorsMod
      (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hndvd_exp Qz)
  have hdvd : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hndvd_exp Qz : (ZMod p)[X]) ∣
      (minpoly ℤ θ).map (Int.castRingHom (ZMod p)) :=
    NumberField.RingOfIntegers.monicFactorsMod_dvd_map_minpoly _
  have hmult := multiplicity_eq_one_of_squarefree_of_irreducible_dvd hsq_zmod hirr hdvd
  rw [hmult] at hram
  have hram' : Q.1.ramificationIdx (𝓞 ℚ) = 1 := by
    rw [Ideal.ramificationIdx_ringOfIntegers_rat_eq_int]
    exact hram
  omega

end RationalBaseKummerDedekind

section Sqrt5Witnesses

private lemma irreducible_X_sq_sub_X_sub_one_rat :
    Irreducible (X ^ 2 - X - 1 : ℚ[X]) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · have hdeg : (X ^ 2 - X - 1 : ℚ[X]).natDegree = 2 := by compute_degree!
    rw [hdeg]
    decide
  · intro r hr
    rw [Polynomial.IsRoot.def] at hr
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hr
    have hsq : IsSquare (5 : ℚ) := by
      refine ⟨2 * r - 1, ?_⟩
      linear_combination -4 * hr
    have hnsq : ¬ IsSquare (5 : ℚ) := by
      rw [show (5 : ℚ) = ((5 : ℤ) : ℚ) by norm_num, Rat.isSquare_intCast_iff]
      have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
      exact hp5.not_isSquare
    exact hnsq hsq

private lemma minpoly_root_X_sq_sub_X_sub_one :
    let _ : Fact (Irreducible (X ^ 2 - X - 1 : ℚ[X])) := ⟨irreducible_X_sq_sub_X_sub_one_rat⟩
    let L := AdjoinRoot (X ^ 2 - X - 1 : ℚ[X])
    let _ : NumberField L := NumberField.of_module_finite ℚ L
    let θ₀ : L := AdjoinRoot.root (X ^ 2 - X - 1 : ℚ[X])
    have hint : IsIntegral ℤ θ₀ := by
      refine ⟨X ^ 2 - X - 1, ?_, ?_⟩
      · refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one 2 (by compute_degree!) ?_
        compute_degree!
      · have h0 := AdjoinRoot.eval₂_root (X ^ 2 - X - 1 : ℚ[X])
        simpa [Polynomial.aeval_def] using h0
    let θ : 𝓞 L := ⟨θ₀, hint⟩
    minpoly ℤ θ = X ^ 2 - X - 1 ∧ Algebra.adjoin ℚ {(θ : L)} = ⊤ := by
  have : Fact (Irreducible (X ^ 2 - X - 1 : ℚ[X])) := ⟨irreducible_X_sq_sub_X_sub_one_rat⟩
  let L := AdjoinRoot (X ^ 2 - X - 1 : ℚ[X])
  have : Module.Finite ℚ L := by
    have hmonic : (X ^ 2 - X - 1 : ℚ[X]).Monic := by
      refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one 2 (by compute_degree!) ?_
      compute_degree!
    exact hmonic.finite_adjoinRoot
  have : NumberField L := NumberField.of_module_finite ℚ L
  let θ₀ : L := AdjoinRoot.root (X ^ 2 - X - 1 : ℚ[X])
  have hmonicZ : (X ^ 2 - X - 1 : ℤ[X]).Monic := by
    refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one 2 (by compute_degree!) ?_
    compute_degree!
  have hroot0 : Polynomial.aeval θ₀ (X ^ 2 - X - 1 : ℤ[X]) = 0 := by
    have h0 := AdjoinRoot.eval₂_root (X ^ 2 - X - 1 : ℚ[X])
    simpa [Polynomial.aeval_def] using h0
  have hint : IsIntegral ℤ θ₀ := ⟨X ^ 2 - X - 1, hmonicZ, hroot0⟩
  let θ : 𝓞 L := ⟨θ₀, hint⟩
  have hroot_int : Polynomial.aeval θ (X ^ 2 - X - 1 : ℤ[X]) = 0 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
    exact hroot0
  have hminQ : minpoly ℚ θ₀ = X ^ 2 - X - 1 := by
    have hmonicQ : (X ^ 2 - X - 1 : ℚ[X]).Monic := by
      refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one 2 (by compute_degree!) ?_
      compute_degree!
    refine (minpoly.eq_of_irreducible_of_monic irreducible_X_sq_sub_X_sub_one_rat ?_
      hmonicQ).symm
    have h0 := AdjoinRoot.eval₂_root (X ^ 2 - X - 1 : ℚ[X])
    simpa [θ₀, Polynomial.aeval_def] using h0
  have hdegZ : (minpoly ℤ θ).natDegree = 2 := by
    have hrat := NumberField.RingOfIntegers.minpoly_rat_coe θ
    have hcoe : (θ : L) = θ₀ := rfl
    rw [hcoe, hminQ] at hrat
    have hdegQ : (X ^ 2 - X - 1 : ℚ[X]).natDegree = 2 := by compute_degree!
    rw [← (minpoly.monic θ.isIntegral).natDegree_map (algebraMap ℤ ℚ), ← hrat, hdegQ]
  refine ⟨?_, ?_⟩
  · refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic θ.isIntegral)
      hmonicZ (minpoly.isIntegrallyClosed_dvd θ.isIntegral hroot_int) ?_).symm
    rw [hdegZ]
    compute_degree!
  · change Algebra.adjoin ℚ {θ₀} = ⊤
    exact AdjoinRoot.adjoinRoot_eq_top

/-- **Positive non-vacuity witness** in `ℚ(√5) / ℚ`:
exhibits an abelian Galois extension `L / ℚ` (`AdjoinRoot (X ^ 2 - X - 1)`), an inert unramified
prime `v₂` of norm `2` outside `ramifiedSupport ℚ L` with nontrivial Frobenius under
`artinHomAwayRamifiedSupport`, a split unramified prime `v₁₁` of norm `11` outside
`ramifiedSupport ℚ L` with trivial Frobenius under `artinHomAwayRamifiedSupport`, and the ramified
prime `v₅` of norm `5` inside `ramifiedSupport ℚ L`. -/
private theorem exists_ramifiedSupport_unramifiedArtinMap_witness :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
      (hab : ∀ σ τ : L ≃ₐ[ℚ] L, Commute σ τ)
      (v₂ v₁₁ v₅ : HeightOneSpectrum (𝓞 ℚ))
      (hv₂ : v₂ ∉ ramifiedSupport ℚ L) (hv₁₁ : v₁₁ ∉ ramifiedSupport ℚ L),
      Ideal.absNorm v₂.asIdeal = 2 ∧
        Ideal.absNorm v₁₁.asIdeal = 11 ∧
        Ideal.absNorm v₅.asIdeal = 5 ∧
        v₅ ∈ ramifiedSupport ℚ L ∧
        artinHomAwayRamifiedSupport hab (primeAway ℚ v₂ hv₂) ≠ 1 ∧
        artinHomAwayRamifiedSupport hab (primeAway ℚ v₁₁ hv₁₁) = 1 ∧
        ∃ Q₂ : Ideal (𝓞 L), Q₂.IsPrime ∧ Q₂.LiesOver v₂.asIdeal ∧
          IsArithFrobAt (𝓞 ℚ)
            (artinHomAwayRamifiedSupport hab (primeAway ℚ v₂ hv₂)) Q₂ := by
  have : Fact (Irreducible (X ^ 2 - X - 1 : ℚ[X])) := ⟨irreducible_X_sq_sub_X_sub_one_rat⟩
  let L := AdjoinRoot (X ^ 2 - X - 1 : ℚ[X])
  have hmonicQ : (X ^ 2 - X - 1 : ℚ[X]).Monic := by
    refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one 2 (by compute_degree!) ?_
    compute_degree!
  have : Module.Finite ℚ L := hmonicQ.finite_adjoinRoot
  have : NumberField L := NumberField.of_module_finite ℚ L
  have ⟨hmin, hgen⟩ := minpoly_root_X_sq_sub_X_sub_one
  have hfin : Module.finrank ℚ L = 2 := TauCeti.NumberField.Sqrt5.finrank_eq_two hmin hgen
  have : Algebra.IsQuadraticExtension ℚ L := ⟨hfin⟩
  have : IsGalois ℚ L := Algebra.IsQuadraticExtension.isGalois ℚ L
  have hcard : Nat.card (L ≃ₐ[ℚ] L) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, hfin]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclic (L ≃ₐ[ℚ] L) := isCyclic_of_prime_card hcard
  have hab : ∀ σ τ : L ≃ₐ[ℚ] L, Commute σ τ := fun σ τ ↦ by
    let _ := IsCyclic.commGroup (α := L ≃ₐ[ℚ] L)
    exact Commute.all σ τ
  obtain ⟨v₂, hv₂_norm⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_two
  obtain ⟨v₁₁, hv₁₁_norm⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq (by decide : Nat.Prime 11)
  obtain ⟨v₅, hv₅_norm⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_five
  have hdiscr : NumberField.discr L = 5 := TauCeti.NumberField.Sqrt5.discr_eq_five hmin hgen
  have hv₂ : v₂ ∉ ramifiedSupport ℚ L := by
    rw [mem_ramifiedSupport_rat_iff_dvd_discr, hdiscr, hv₂_norm]
    norm_num
  have hv₁₁ : v₁₁ ∉ ramifiedSupport ℚ L := by
    rw [mem_ramifiedSupport_rat_iff_dvd_discr, hdiscr, hv₁₁_norm]
    norm_num
  have hv₅ : v₅ ∈ ramifiedSupport ℚ L := by
    rw [mem_ramifiedSupport_rat_iff_dvd_discr, hdiscr, hv₅_norm]
    norm_num
  have hprimes_eq (v : HeightOneSpectrum (𝓞 ℚ)) :
      (v.asIdeal.primesOver (𝓞 L)) =
        (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}).primesOver (𝓞 L) := by
    ext Q
    simp only [Ideal.primesOver, Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ⟨fun hQ ↦ ?_, fun hQ ↦ ?_⟩
    · exact Rat.HeightOneSpectrum.liesOver_span_absNorm v Q
    · constructor
      rw [Ideal.under_ringOfIntegers_rat_eq_map, ← hQ.over,
        Ideal.map_span, Set.image_singleton, map_natCast,
        Rat.RingOfIntegers.ideal_span_absNorm_eq_self]
  have htwo_inert : artinHomAwayRamifiedSupport hab (primeAway ℚ v₂ hv₂) ≠ 1 := by
    rw [ne_eq, artinHomAwayRamifiedSupport_primeAway_eq_one_iff_splitsCompletely hab hv₂,
      hprimes_eq v₂, hv₂_norm]
    have h2 : ((Ideal.span {((2 : ℕ) : ℤ)}).primesOver (𝓞 L)).ncard = 1 := by
      simpa using TauCeti.NumberField.Sqrt5.ncard_primesOver_two_eq_one hmin hgen
    rw [h2, hfin]
    norm_num
  have heleven_split : artinHomAwayRamifiedSupport hab (primeAway ℚ v₁₁ hv₁₁) = 1 := by
    rw [artinHomAwayRamifiedSupport_primeAway_eq_one_iff_splitsCompletely hab hv₁₁,
      hprimes_eq v₁₁, hv₁₁_norm, hfin]
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact (TauCeti.NumberField.Sqrt5.ncard_primesOver_eq_two_iff_mod_five hmin hgen).mpr
      (Or.inl (by norm_num))
  obtain ⟨Q₂, hQ₂p, hQ₂l⟩ := (inferInstance : Nonempty (v₂.asIdeal.primesOver (𝓞 L)))
  refine ⟨L, inferInstance, inferInstance, inferInstance, hab, v₂, v₁₁, v₅, hv₂, hv₁₁,
    hv₂_norm, hv₁₁_norm, hv₅_norm, hv₅, htwo_inert, heleven_split,
    Q₂, hQ₂p, hQ₂l, isArithFrobAt_artinHomAwayRamifiedSupport_primeAway hab hv₂ Q₂⟩

/-- **Negative / degenerate witness**: in `ℚ(√5) / ℚ`, the ramified prime `v₅` of norm `5` fails
`v₅.unitOfPrime ℚ ∈ idealsAway ℚ (ramifiedSupport ℚ L)`, while in the trivial extension `ℚ / ℚ`,
`ramifiedSupport ℚ ℚ = ∅`. -/
private theorem exists_ramifiedSupport_degenerate_witness :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L)
      (v₅ : HeightOneSpectrum (𝓞 ℚ)),
      Ideal.absNorm v₅.asIdeal = 5 ∧
        v₅ ∈ ramifiedSupport ℚ L ∧
        v₅.unitOfPrime ℚ ∉ idealsAway ℚ (ramifiedSupport ℚ L) ∧
        ramifiedSupport ℚ ℚ = ∅ := by
  have : Fact (Irreducible (X ^ 2 - X - 1 : ℚ[X])) := ⟨irreducible_X_sq_sub_X_sub_one_rat⟩
  let L := AdjoinRoot (X ^ 2 - X - 1 : ℚ[X])
  have hmonicQ : (X ^ 2 - X - 1 : ℚ[X]).Monic := by
    refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one 2 (by compute_degree!) ?_
    compute_degree!
  have : Module.Finite ℚ L := hmonicQ.finite_adjoinRoot
  have : NumberField L := NumberField.of_module_finite ℚ L
  have ⟨hmin, hgen⟩ := minpoly_root_X_sq_sub_X_sub_one
  have hdiscr : NumberField.discr L = 5 := TauCeti.NumberField.Sqrt5.discr_eq_five hmin hgen
  obtain ⟨v₅, hv₅_norm⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_five
  have hv₅ : v₅ ∈ ramifiedSupport ℚ L := by
    rw [mem_ramifiedSupport_rat_iff_dvd_discr, hdiscr, hv₅_norm]
    norm_num
  refine ⟨L, inferInstance, inferInstance, v₅, hv₅_norm, hv₅, ?_,
    TauCeti.NumberField.ramifiedSupport_self ℚ⟩
  exact (unitOfPrime_mem_idealsAway_ramifiedSupport_iff (K := ℚ) (L := L)).not.mpr
    (not_not.mpr hv₅)

end Sqrt5Witnesses

end PaperLib.NumberTheory.RamifiedArtinUnitLogInterop
