/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.RegularLocalRing.Defs

import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.Algebra.QuadraticAlgebra.Etale
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.Flat

/-!
# Regularity and Krull Dimension for Prime Localizations of Étale Algebras

This module establishes local homomorphism properties, maximal-ideal extension, regularity ascent
and descent, and Krull-dimension and prime-height permanence for prime localizations of flat,
formally unramified algebras essentially of finite type—and in particular étale algebras—over
Noetherian and regular local rings (Matsumura, *Commutative Ring Theory*, §§15, 23; Stacks Project,
Tags 00OF, 00P0, 033C). All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

In `namespace PaperLib.RingTheory.RegularLocalRing`:

* `isLocalHom_localization_atPrime_of_comap_eq`: if `M` contracts to `maximalIdeal R`, then
  `R → Localization.AtPrime M` is a local homomorphism.
* `map_comap_localization_atPrime_eq_maximalIdeal_of_formallyUnramified` and
  `map_maximalIdeal_localization_atPrime_of_formallyUnramified`: for a formally unramified
  `R`-algebra `E` essentially of finite type, the contraction of `M` (and `maximalIdeal R` when
  they coincide) generates `maximalIdeal (Localization.AtPrime M)`.
* `isRegularLocalRing_localization_atPrime_iff_of_flat_of_formallyUnramified`,
  `isRegularLocalRing_localization_atPrime_of_flat_of_formallyUnramified`, and
  `isRegularRing_of_flat_of_formallyUnramified`: regularity ascent and descent at prime
  localizations and global regularity.
* `ringKrullDim_localization_atPrime_eq_comap_of_flat_of_formallyUnramified`,
  `height_eq_comap_height_of_flat_of_formallyUnramified`, and
  `ringKrullDim_localization_atPrime_of_flat_of_formallyUnramified`: Krull-dimension and
  prime-height permanence.
* `map_maximalIdeal_localization_atPrime_of_etale`,
  `isRegularLocalRing_localization_atPrime_iff_of_etale`,
  `isRegularLocalRing_localization_atPrime_of_etale`, `isRegularRing_of_etale`,
  `ringKrullDim_localization_atPrime_eq_comap_of_etale`, `height_eq_comap_height_of_etale`,
  `ringKrullDim_localization_atPrime_of_etale`, and
  `isLocalHom_and_isRegularLocalRing_and_dim_of_etale_atPrime`: specializations to étale
  `R`-algebras `[Algebra.Etale R E]`.

## References

* [H. Matsumura, *Commutative Ring Theory*][matsumura1987], Cambridge University Press, 1987,
  §§15, 23 (Theorems 15.1, 23.7), ISBN 9781139171762, doi:10.1017/cbo9781139171762.
* [D. Eisenbud, *Commutative algebra*][Eisenbud1995], Springer, 1995, Ch. 10, 16, 19,
  ISBN 978-0-387-94268-1, doi:10.1007/978-1-4612-5350-1.
* [The Stacks Project Authors, *Stacks Project*][stacks-project], Tags 00OF, 00P0, 033C.

## Tags

regular local ring, etale algebra, formally unramified, Krull dimension, prime localization
-/

public section

namespace PaperLib.RingTheory.RegularLocalRing

open IsLocalRing

section LocalHomAndMaximalIdeal

/-- If `R` is a commutative local semiring, `E` is an `R`-algebra, and `M : Ideal E` is a prime
ideal contracting to `maximalIdeal R`, then `algebraMap R (Localization.AtPrime M)` is a local
ring homomorphism. -/
theorem isLocalHom_localization_atPrime_of_comap_eq {R E : Type*} [CommSemiring R]
    [IsLocalRing R] [CommSemiring E] [Algebra R E] (M : Ideal E) [M.IsPrime]
    (hcomap : M.comap (algebraMap R E) = maximalIdeal R) :
    IsLocalHom (algebraMap R (Localization.AtPrime M)) := by
  refine ⟨fun a ha ↦ ?_⟩
  rw [IsScalarTower.algebraMap_apply R E (Localization.AtPrime M),
    IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime M) M] at ha
  rw [← IsLocalRing.notMem_maximalIdeal, ← hcomap, Ideal.mem_comap]
  exact ha

private lemma map_maximalIdeal_localRingHom_of_formallyUnramified
    {R E : Type*} [CommRing R] [CommRing E] [Algebra R E] [Algebra.EssFiniteType R E]
    [Algebra.FormallyUnramified R E] (M : Ideal E) [M.IsPrime] :
    (maximalIdeal (Localization.AtPrime (M.comap (algebraMap R E)))).map
        (Localization.localRingHom (M.comap (algebraMap R E)) M (algebraMap R E) rfl) =
      maximalIdeal (Localization.AtPrime M) := by
  let p := M.comap (algebraMap R E)
  let _ := Localization.AtPrime.algebraOfLiesOver p M
  have _ : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime M)) :=
    Localization.isLocalHom_localRingHom p M (algebraMap R E) rfl
  have _ : Algebra.EssFiniteType (Localization.AtPrime p) (Localization.AtPrime M) :=
    Algebra.EssFiniteType.of_comp R (Localization.AtPrime p) (Localization.AtPrime M)
  have _ : Algebra.FormallyUnramified (Localization.AtPrime p) (Localization.AtPrime M) :=
    Algebra.FormallyUnramified.of_restrictScalars R (Localization.AtPrime p)
      (Localization.AtPrime M)
  exact Algebra.FormallyUnramified.map_maximalIdeal

/-- For a formally unramified `R`-algebra `E` essentially of finite type over `R` and a prime ideal
`M : Ideal E`, the contraction `M.comap (algebraMap R E)` generates the maximal ideal of
`Localization.AtPrime M`. -/
theorem map_comap_localization_atPrime_eq_maximalIdeal_of_formallyUnramified
    {R E : Type*} [CommRing R] [CommRing E] [Algebra R E] [Algebra.EssFiniteType R E]
    [Algebra.FormallyUnramified R E] (M : Ideal E) [M.IsPrime] :
    (M.comap (algebraMap R E)).map (algebraMap R (Localization.AtPrime M)) =
      maximalIdeal (Localization.AtPrime M) := by
  let p := M.comap (algebraMap R E)
  let _ := Localization.AtPrime.algebraOfLiesOver p M
  rw [IsScalarTower.algebraMap_eq R (Localization.AtPrime p) (Localization.AtPrime M),
    ← Ideal.map_map, IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p)]
  exact map_maximalIdeal_localRingHom_of_formallyUnramified M

/-- For a commutative local ring `R`, a formally unramified `R`-algebra `E` essentially of finite
type over `R`, and a prime ideal `M : Ideal E` contracting to `maximalIdeal R`, the extension of
`maximalIdeal R` to `Localization.AtPrime M` equals `maximalIdeal (Localization.AtPrime M)`. -/
theorem map_maximalIdeal_localization_atPrime_of_formallyUnramified
    {R E : Type*} [CommRing R] [IsLocalRing R] [CommRing E] [Algebra R E]
    [Algebra.EssFiniteType R E] [Algebra.FormallyUnramified R E]
    (M : Ideal E) [M.IsPrime] (hcomap : M.comap (algebraMap R E) = maximalIdeal R) :
    (maximalIdeal R).map (algebraMap R (Localization.AtPrime M)) =
      maximalIdeal (Localization.AtPrime M) := by
  have _ : IsLocalHom (algebraMap R (Localization.AtPrime M)) :=
    isLocalHom_localization_atPrime_of_comap_eq M hcomap
  exact Algebra.FormallyUnramified.map_maximalIdeal

end LocalHomAndMaximalIdeal

section RegularityAndDimension

/-- Ascent and descent of regularity at prime localizations of flat, essentially of finite type,
formally unramified algebras over a Noetherian ring: `Localization.AtPrime M` is a regular local
ring if and only if `Localization.AtPrime (M.comap (algebraMap R E))` is a regular local ring. -/
theorem isRegularLocalRing_localization_atPrime_iff_of_flat_of_formallyUnramified
    {R E : Type*} [CommRing R] [IsNoetherianRing R] [CommRing E] [Algebra R E]
    [Module.Flat R E] [Algebra.EssFiniteType R E] [Algebra.FormallyUnramified R E]
    (M : Ideal E) [M.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime M) ↔
      IsRegularLocalRing (Localization.AtPrime (M.comap (algebraMap R E))) := by
  let p := M.comap (algebraMap R E)
  let _ := Localization.AtPrime.algebraOfLiesOver p M
  have _ : IsNoetherianRing (Localization.AtPrime M) :=
    Algebra.EssFiniteType.isNoetherianRing R (Localization.AtPrime M)
  exact TauCeti.isRegularLocalRing_iff_of_flat_of_map_maximalIdeal_eq
    (map_maximalIdeal_localRingHom_of_formallyUnramified M)

/-- If `R` is a regular local ring and `E` is a flat, essentially of finite type, formally
unramified `R`-algebra, then `Localization.AtPrime M` is a regular local ring for every prime ideal
`M : Ideal E`. -/
theorem isRegularLocalRing_localization_atPrime_of_flat_of_formallyUnramified
    {R E : Type*} [CommRing R] [IsRegularLocalRing R] [CommRing E] [Algebra R E]
    [Module.Flat R E] [Algebra.EssFiniteType R E] [Algebra.FormallyUnramified R E]
    (M : Ideal E) [M.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime M) := by
  have _ : IsRegularRing R := TauCeti.isRegularRing_of_isRegularLocalRing
  exact (isRegularLocalRing_localization_atPrime_iff_of_flat_of_formallyUnramified
    (R := R) M).mpr inferInstance

/-- If `R` is a regular ring and `E` is a flat, essentially of finite type, formally unramified
`R`-algebra, then `E` is a regular ring. -/
theorem isRegularRing_of_flat_of_formallyUnramified
    {R E : Type*} [CommRing R] [IsRegularRing R] [CommRing E] [Algebra R E]
    [Module.Flat R E] [Algebra.EssFiniteType R E] [Algebra.FormallyUnramified R E] :
    IsRegularRing E := by
  have _ : IsNoetherianRing E := Algebra.EssFiniteType.isNoetherianRing R E
  refine ⟨fun M _ ↦ ?_⟩
  exact (isRegularLocalRing_localization_atPrime_iff_of_flat_of_formallyUnramified
    (R := R) M).mpr inferInstance

/-- For a Noetherian ring `R`, a flat, essentially of finite type, formally unramified `R`-algebra
`E`, and a prime ideal `M : Ideal E`, the prime localizations `Localization.AtPrime M` and
`Localization.AtPrime (M.comap (algebraMap R E))` have the same Krull dimension. -/
theorem ringKrullDim_localization_atPrime_eq_comap_of_flat_of_formallyUnramified
    {R E : Type*} [CommRing R] [IsNoetherianRing R] [CommRing E] [Algebra R E]
    [Module.Flat R E] [Algebra.EssFiniteType R E] [Algebra.FormallyUnramified R E]
    (M : Ideal E) [M.IsPrime] :
    ringKrullDim (Localization.AtPrime M) =
      ringKrullDim (Localization.AtPrime (M.comap (algebraMap R E))) := by
  let p := M.comap (algebraMap R E)
  let _ := Localization.AtPrime.algebraOfLiesOver p M
  have _ : IsNoetherianRing (Localization.AtPrime p) :=
    IsLocalization.isNoetherianRing p.primeCompl (Localization.AtPrime p) inferInstance
  have _ : IsNoetherianRing (Localization.AtPrime M) :=
    Algebra.EssFiniteType.isNoetherianRing R (Localization.AtPrime M)
  exact TauCeti.ringKrullDim_eq_of_hasGoingDown_of_map_maximalIdeal_eq
    (map_maximalIdeal_localRingHom_of_formallyUnramified M)

/-- For a Noetherian ring `R`, a flat, essentially of finite type, formally unramified `R`-algebra
`E`, and a prime ideal `M : Ideal E`, `M.height` equals `(M.comap (algebraMap R E)).height`. -/
theorem height_eq_comap_height_of_flat_of_formallyUnramified
    {R E : Type*} [CommRing R] [IsNoetherianRing R] [CommRing E] [Algebra R E]
    [Module.Flat R E] [Algebra.EssFiniteType R E] [Algebra.FormallyUnramified R E]
    (M : Ideal E) [M.IsPrime] :
    M.height = (M.comap (algebraMap R E)).height := by
  have hdim := ringKrullDim_localization_atPrime_eq_comap_of_flat_of_formallyUnramified (R := R) M
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height M,
    IsLocalization.AtPrime.ringKrullDim_eq_height (M.comap (algebraMap R E))] at hdim
  exact WithBot.coe_inj.mp hdim

/-- For a Noetherian local ring `R` (in particular, a regular local ring), a flat, essentially of
finite type, formally unramified `R`-algebra `E`, and a prime ideal `M : Ideal E` contracting to
`maximalIdeal R`, `ringKrullDim (Localization.AtPrime M) = ringKrullDim R`. -/
theorem ringKrullDim_localization_atPrime_of_flat_of_formallyUnramified
    {R E : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing E] [Algebra R E]
    [Module.Flat R E] [Algebra.EssFiniteType R E] [Algebra.FormallyUnramified R E]
    (M : Ideal E) [M.IsPrime] (hcomap : M.comap (algebraMap R E) = maximalIdeal R) :
    ringKrullDim (Localization.AtPrime M) = ringKrullDim R := by
  have _ : IsNoetherianRing (Localization.AtPrime M) :=
    Algebra.EssFiniteType.isNoetherianRing R (Localization.AtPrime M)
  exact TauCeti.ringKrullDim_eq_of_hasGoingDown_of_map_maximalIdeal_eq
    (map_maximalIdeal_localization_atPrime_of_formallyUnramified M hcomap)

end RegularityAndDimension

section Etale

/-- For a commutative local ring `R`, an étale `R`-algebra `E`, and a prime ideal `M : Ideal E`
contracting to `maximalIdeal R`, `(maximalIdeal R).map (algebraMap R (Localization.AtPrime M))`
equals `maximalIdeal (Localization.AtPrime M)`. -/
theorem map_maximalIdeal_localization_atPrime_of_etale
    {R E : Type*} [CommRing R] [IsLocalRing R] [CommRing E] [Algebra R E] [Algebra.Etale R E]
    (M : Ideal E) [M.IsPrime] (hcomap : M.comap (algebraMap R E) = maximalIdeal R) :
    (maximalIdeal R).map (algebraMap R (Localization.AtPrime M)) =
      maximalIdeal (Localization.AtPrime M) :=
  map_maximalIdeal_localization_atPrime_of_formallyUnramified M hcomap

/-- For a Noetherian ring `R`, an étale `R`-algebra `E`, and a prime ideal `M : Ideal E`,
`Localization.AtPrime M` is a regular local ring if and only if
`Localization.AtPrime (M.comap (algebraMap R E))` is a regular local ring. -/
theorem isRegularLocalRing_localization_atPrime_iff_of_etale
    {R E : Type*} [CommRing R] [IsNoetherianRing R] [CommRing E] [Algebra R E]
    [Algebra.Etale R E] (M : Ideal E) [M.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime M) ↔
      IsRegularLocalRing (Localization.AtPrime (M.comap (algebraMap R E))) :=
  isRegularLocalRing_localization_atPrime_iff_of_flat_of_formallyUnramified (R := R) M

/-- For a regular local ring `R`, an étale `R`-algebra `E`, and any prime ideal `M : Ideal E`,
`Localization.AtPrime M` is a regular local ring. -/
theorem isRegularLocalRing_localization_atPrime_of_etale
    {R E : Type*} [CommRing R] [IsRegularLocalRing R] [CommRing E] [Algebra R E]
    [Algebra.Etale R E] (M : Ideal E) [M.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime M) :=
  isRegularLocalRing_localization_atPrime_of_flat_of_formallyUnramified (R := R) M

/-- If `R` is a regular ring and `E` is an étale `R`-algebra, then `E` is a regular ring. -/
theorem isRegularRing_of_etale
    {R E : Type*} [CommRing R] [IsRegularRing R] [CommRing E] [Algebra R E]
    [Algebra.Etale R E] :
    IsRegularRing E :=
  isRegularRing_of_flat_of_formallyUnramified (R := R)

/-- For a Noetherian ring `R`, an étale `R`-algebra `E`, and a prime ideal `M : Ideal E`,
`ringKrullDim (Localization.AtPrime M)` equals
`ringKrullDim (Localization.AtPrime (M.comap (algebraMap R E)))`. -/
theorem ringKrullDim_localization_atPrime_eq_comap_of_etale
    {R E : Type*} [CommRing R] [IsNoetherianRing R] [CommRing E] [Algebra R E]
    [Algebra.Etale R E] (M : Ideal E) [M.IsPrime] :
    ringKrullDim (Localization.AtPrime M) =
      ringKrullDim (Localization.AtPrime (M.comap (algebraMap R E))) :=
  ringKrullDim_localization_atPrime_eq_comap_of_flat_of_formallyUnramified (R := R) M

/-- For a Noetherian ring `R`, an étale `R`-algebra `E`, and a prime ideal `M : Ideal E`,
`M.height` equals `(M.comap (algebraMap R E)).height`. -/
theorem height_eq_comap_height_of_etale
    {R E : Type*} [CommRing R] [IsNoetherianRing R] [CommRing E] [Algebra R E]
    [Algebra.Etale R E] (M : Ideal E) [M.IsPrime] :
    M.height = (M.comap (algebraMap R E)).height :=
  height_eq_comap_height_of_flat_of_formallyUnramified (R := R) M

/-- For a Noetherian local ring `R` (in particular, a regular local ring), an étale `R`-algebra
`E`, and a prime ideal `M : Ideal E` contracting to `maximalIdeal R`,
`ringKrullDim (Localization.AtPrime M) = ringKrullDim R`. -/
theorem ringKrullDim_localization_atPrime_of_etale
    {R E : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing E] [Algebra R E]
    [Algebra.Etale R E] (M : Ideal E) [M.IsPrime]
    (hcomap : M.comap (algebraMap R E) = maximalIdeal R) :
    ringKrullDim (Localization.AtPrime M) = ringKrullDim R :=
  ringKrullDim_localization_atPrime_of_flat_of_formallyUnramified M hcomap

/-- Bundled permanence at a prime `M` of an étale algebra `E` over a regular local ring `R`
contracting to `maximalIdeal R`: `R → Localization.AtPrime M` is a local homomorphism,
`Localization.AtPrime M` is a regular local ring, and
`ringKrullDim (Localization.AtPrime M) = ringKrullDim R`. -/
theorem isLocalHom_and_isRegularLocalRing_and_dim_of_etale_atPrime
    {R E : Type*} [CommRing R] [IsRegularLocalRing R] [CommRing E] [Algebra R E]
    [Algebra.Etale R E] (M : Ideal E) [M.IsPrime]
    (hcomap : M.comap (algebraMap R E) = maximalIdeal R) :
    IsLocalHom (algebraMap R (Localization.AtPrime M)) ∧
      IsRegularLocalRing (Localization.AtPrime M) ∧
      ringKrullDim (Localization.AtPrime M) = ringKrullDim R :=
  ⟨isLocalHom_localization_atPrime_of_comap_eq M hcomap,
    isRegularLocalRing_localization_atPrime_of_etale (R := R) M,
    ringKrullDim_localization_atPrime_of_etale M hcomap⟩

end Etale

section Witnesses

-- Non-vacuity witness 1: 0-dimensional regular local ring `ℚ` with nontrivial rank-2 étale
-- algebra `QuadraticAlgebra ℚ (-1) 0` (`ℚ(i)`).
example :
    ∃ (M : Ideal (QuadraticAlgebra ℚ (-1) 0)) (_ : M.IsPrime),
      M.comap (algebraMap ℚ (QuadraticAlgebra ℚ (-1) 0)) = maximalIdeal ℚ ∧
      IsLocalHom (algebraMap ℚ (Localization.AtPrime M)) ∧
      IsRegularLocalRing (Localization.AtPrime M) ∧
      (maximalIdeal ℚ).map (algebraMap ℚ (Localization.AtPrime M)) =
        maximalIdeal (Localization.AtPrime M) ∧
      ringKrullDim (Localization.AtPrime M) = ringKrullDim ℚ := by
  let E := QuadraticAlgebra ℚ (-1) 0
  have het : Algebra.Etale ℚ E := by
    rw [TauCeti.Algebra.etale_iff_isUnit_discr (QuadraticAlgebra.basis (-1 : ℚ) 0),
      Algebra.discr_quadraticAlgebra, QuadraticAlgebra.discr_def]
    norm_num
  have _ : Module.Finite ℚ E :=
    Module.Finite.of_basis (QuadraticAlgebra.basis (-1 : ℚ) 0)
  have _ : Algebra.IsIntegral ℚ E := Algebra.IsIntegral.of_finite ℚ E
  have hker : RingHom.ker (algebraMap ℚ E) ≤ maximalIdeal ℚ := by
    intro r hr
    rw [RingHom.mem_ker, QuadraticAlgebra.algebraMap_eq] at hr
    have hr0 : r = 0 := congrArg QuadraticAlgebra.re hr
    rw [hr0]
    exact zero_mem _
  obtain ⟨M, hMmax, hMover⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (maximalIdeal ℚ) hker
  have hM : M.IsPrime := hMmax.isPrime
  have hcomap : M.comap (algebraMap ℚ E) = maximalIdeal ℚ := hMover
  exact ⟨M, hM, hcomap, isLocalHom_localization_atPrime_of_comap_eq M hcomap,
    isRegularLocalRing_localization_atPrime_of_etale (R := ℚ) M,
    map_maximalIdeal_localization_atPrime_of_etale M hcomap,
    ringKrullDim_localization_atPrime_of_etale M hcomap⟩

-- Non-vacuity witness 2: 1-dimensional regular local ring `ℚ[X]_{(X)}` with nontrivial rank-2
-- étale algebra `QuadraticAlgebra R (-1) 0` and maximal ideal `M` lying over `maximalIdeal R`.
example :
    ∃ (P : Ideal (Polynomial ℚ)) (_ : P.IsPrime),
      P = Ideal.span {Polynomial.X} ∧
      ∃ (M : Ideal (QuadraticAlgebra (Localization.AtPrime P) (-1) 0)) (_ : M.IsPrime),
        M.comap (algebraMap (Localization.AtPrime P) _) =
          maximalIdeal (Localization.AtPrime P) ∧
        IsLocalHom (algebraMap (Localization.AtPrime P) (Localization.AtPrime M)) ∧
        IsRegularLocalRing (Localization.AtPrime M) ∧
        ringKrullDim (Localization.AtPrime M) = ringKrullDim (Localization.AtPrime P) ∧
        ringKrullDim (Localization.AtPrime P) = 1 := by
  let P : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.X}
  have hP : P.IsPrime :=
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.irreducible_X.prime
  let R := Localization.AtPrime P
  have _ : IsRegularLocalRing R := IsRegularRing.isRegularLocalRing_localization P
  let E := QuadraticAlgebra R (-1) 0
  have het : Algebra.Etale R E := by
    rw [TauCeti.Algebra.etale_iff_isUnit_discr (QuadraticAlgebra.basis (-1 : R) 0),
      Algebra.discr_quadraticAlgebra, QuadraticAlgebra.discr_def]
    have hunit4 : IsUnit (-4 : ℚ) := by norm_num
    simpa [map_neg, map_ofNat] using hunit4.map (algebraMap ℚ R)
  have _ : Module.Finite R E :=
    Module.Finite.of_basis (QuadraticAlgebra.basis (-1 : R) 0)
  have _ : Algebra.IsIntegral R E := Algebra.IsIntegral.of_finite R E
  have hker : RingHom.ker (algebraMap R E) ≤ maximalIdeal R := by
    intro r hr
    rw [RingHom.mem_ker, QuadraticAlgebra.algebraMap_eq] at hr
    have hr0 : r = 0 := congrArg QuadraticAlgebra.re hr
    rw [hr0]
    exact zero_mem _
  obtain ⟨M, hMmax, hMover⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (maximalIdeal R) hker
  have hM : M.IsPrime := hMmax.isPrime
  have hcomap : M.comap (algebraMap R E) = maximalIdeal R := hMover
  have hdimR : ringKrullDim R = 1 := by
    have hne : P ≠ ⊥ := by
      intro hbot
      have hx : Polynomial.X ∈ (⊥ : Ideal (Polynomial ℚ)) :=
        hbot ▸ Ideal.subset_span (Set.mem_singleton Polynomial.X)
      exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hx)
    have _ : IsDiscreteValuationRing R :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (Polynomial ℚ) hne R
    exact IsDiscreteValuationRing.ringKrullDim_eq_one R
  exact ⟨P, hP, rfl, M, hM, hcomap,
    isLocalHom_localization_atPrime_of_comap_eq M hcomap,
    isRegularLocalRing_localization_atPrime_of_etale (R := R) M,
    ringKrullDim_localization_atPrime_of_etale M hcomap, hdimR⟩

-- Non-vacuity witness 3: 1-dimensional global regular ring `ℚ[X]` and its localization away from
-- `X + 1`.
example :
    let E := Localization.Away (Polynomial.X + 1 : Polynomial ℚ)
    let M : Ideal E := (Ideal.span {Polynomial.X}).map (algebraMap (Polynomial ℚ) E)
    Algebra.Etale (Polynomial ℚ) E ∧ IsRegularRing E ∧
      ∃ (_ : M.IsPrime), IsRegularLocalRing (Localization.AtPrime M) := by
  let r : Polynomial ℚ := Polynomial.X + 1
  let E := Localization.Away r
  have het : Algebra.Etale (Polynomial ℚ) E :=
    ⟨Algebra.FormallyEtale.of_isLocalization (Submonoid.powers r),
      IsLocalization.Away.finitePresentation r⟩
  have hregE : IsRegularRing E := isRegularRing_of_etale (R := Polynomial ℚ)
  let P : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.X}
  have hP : P.IsPrime :=
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.irreducible_X.prime
  have hdisj : Disjoint (Submonoid.powers r : Set (Polynomial ℚ)) (P : Set (Polynomial ℚ)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hx
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hx
    change r ^ n = Polynomial.X * q at hq
    have h0 : Polynomial.eval 0 (r ^ n) = 0 := by
      rw [hq, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]
    rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      zero_add, one_pow] at h0
    exact one_ne_zero h0
  let M : Ideal E := P.map (algebraMap (Polynomial ℚ) E)
  have hM : M.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers r) E P hP hdisj
  exact ⟨het, hregE, hM, hregE.isRegularLocalRing_localization M⟩

-- Sharpness witness 4: dropping `hcomap` on `R = ℚ[X]_{(X)}` and `E = Frac(R)` at `M = ⊥`
-- still preserves regularity (`IsRegularLocalRing E_M`), whereas `IsLocalHom` and Krull dimension
-- equality fail.
example :
    ∃ (P : Ideal (Polynomial ℚ)) (_ : P.IsPrime) (_ : IsDomain (Localization.AtPrime P))
      (M : Ideal (Localization.AtPrime (⊥ : Ideal (Localization.AtPrime P)))) (_ : M.IsPrime),
      P = Ideal.span {Polynomial.X} ∧
      M = ⊥ ∧
      IsRegularLocalRing (Localization.AtPrime M) ∧
      M.comap (algebraMap (Localization.AtPrime P) _) ≠
        maximalIdeal (Localization.AtPrime P) ∧
      ¬ IsLocalHom (algebraMap (Localization.AtPrime P) (Localization.AtPrime M)) ∧
      ringKrullDim (Localization.AtPrime M) ≠ ringKrullDim (Localization.AtPrime P) := by
  let P : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.X}
  have hP : P.IsPrime :=
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.irreducible_X.prime
  let R := Localization.AtPrime P
  have _ : IsRegularLocalRing R := IsRegularRing.isRegularLocalRing_localization P
  have hdomR : IsDomain R := TauCeti.IsRegularLocalRing.isDomain
  let E := Localization.AtPrime (⊥ : Ideal R)
  have _ : IsDomain E :=
    IsLocalization.isDomain_localization (⊥ : Ideal R).primeCompl_le_nonZeroDivisors
  have _ : Module.Flat R E := IsLocalization.flat E (⊥ : Ideal R).primeCompl
  have _ : Algebra.EssFiniteType R E :=
    Algebra.EssFiniteType.of_isLocalization E (⊥ : Ideal R).primeCompl
  have _ : Algebra.FormallyUnramified R E :=
    Algebra.FormallyUnramified.of_isLocalization (⊥ : Ideal R).primeCompl
  let M : Ideal E := ⊥
  have hM : M.IsPrime := Ideal.isPrime_bot
  have hreg : IsRegularLocalRing (Localization.AtPrime M) :=
    isRegularLocalRing_localization_atPrime_of_flat_of_formallyUnramified (R := R) M
  have hx_mem : algebraMap (Polynomial ℚ) R Polynomial.X ∈ maximalIdeal R := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P R]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_singleton Polynomial.X))
  have hx_ne : algebraMap (Polynomial ℚ) R Polynomial.X ≠ 0 := by
    intro h0
    have hinj := IsLocalization.injective R P.primeCompl_le_nonZeroDivisors
    exact Polynomial.X_ne_zero (hinj (h0.trans (map_zero _).symm))
  have hcomap_ne : M.comap (algebraMap R E) ≠ maximalIdeal R := by
    intro heq
    have hx_in : algebraMap (Polynomial ℚ) R Polynomial.X ∈ M.comap (algebraMap R E) :=
      heq ▸ hx_mem
    rw [Ideal.mem_comap] at hx_in
    have hinj := IsLocalization.injective E (⊥ : Ideal R).primeCompl_le_nonZeroDivisors
    exact hx_ne (hinj ((Ideal.mem_bot.mp hx_in).trans (map_zero _).symm))
  have hnot_loc : ¬ IsLocalHom (algebraMap R (Localization.AtPrime M)) := by
    intro hloc
    have hunitE : IsUnit (algebraMap R (Localization.AtPrime M)
        (algebraMap (Polynomial ℚ) R Polynomial.X)) := by
      rw [IsScalarTower.algebraMap_apply R E (Localization.AtPrime M)]
      have huE : IsUnit (algebraMap R E (algebraMap (Polynomial ℚ) R Polynomial.X)) := by
        rw [IsLocalization.AtPrime.isUnit_to_map_iff E (⊥ : Ideal R)]
        exact hx_ne
      exact huE.map (algebraMap E (Localization.AtPrime M))
    have hunitR := @IsLocalHom.map_nonunit _ _ _ _ _ _ _ hloc _ hunitE
    exact (IsLocalRing.notMem_maximalIdeal.mpr hunitR) hx_mem
  have hdim_ne : ringKrullDim (Localization.AtPrime M) ≠ ringKrullDim R := by
    have _ : IsField (Localization.AtPrime M) := by
      rw [IsLocalRing.isField_iff_maximalIdeal_eq,
        ← IsLocalization.AtPrime.map_eq_maximalIdeal M (Localization.AtPrime M)]
      change Ideal.map _ (⊥ : Ideal E) = ⊥
      exact Ideal.map_bot
    have hdim0 : ringKrullDim (Localization.AtPrime M) = 0 :=
      ringKrullDim_eq_zero_of_isField ‹IsField (Localization.AtPrime M)›
    have hdimR : ringKrullDim R = 1 := by
      have hne : P ≠ ⊥ := by
        intro hbot
        have hx : Polynomial.X ∈ (⊥ : Ideal (Polynomial ℚ)) :=
          hbot ▸ Ideal.subset_span (Set.mem_singleton Polynomial.X)
        exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hx)
      have _ : IsDiscreteValuationRing R :=
        IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (Polynomial ℚ) hne R
      exact IsDiscreteValuationRing.ringKrullDim_eq_one R
    rw [hdim0, hdimR]
    decide
  exact ⟨P, hP, hdomR, M, hM, rfl, rfl, hreg, hcomap_ne, hnot_loc, hdim_ne⟩

end Witnesses

end PaperLib.RingTheory.RegularLocalRing
