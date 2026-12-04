/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Length
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.EisensteinCongruence
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.EisensteinCongruenceRank

import all PaperLib.NumberTheory.Automorphic.CongruenceIdeal.EisensteinCongruence
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.Tactic.NormNum
import PaperLib.NumberTheory.NumberField.CMField
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Map
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Quotient
import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport

/-!
# Universe-Polymorphic Field Transport for $S$-Ramified Galois Groups and `plusTateShafarevich`

Establishes explicit universe-polymorphic transport of CM number-field arithmetic, maximal
$S$-ramified Galois groups, locally trivial divisible Shafarevich--Tate $\mathbb{Z}_\ell$-modules,
and conjugate-self-dual plus-Shafarevich modules across arbitrary $\mathbb{Q}$-algebra equivalences
`e : E₁ ≃ₐ[ℚ] E₂` (`E₁ : Type u`, `E₂ : Type v`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Field-Isomorphism Invariance of CM and Abelian Arithmetic**:
   - Transports `NumberField`, `IsCMField`, `IsAbelianGalois ℚ`, `Module.finrank ℚ`,
     `(NumberField.discr _).natAbs`, and prime-divisor sets `primesAboveSet` across `e : E₁ ≃ₐ[ℚ]
     E₂`, proving exact complex-conjugation equivariance
     `e (IsCMField.complexConj E₁ x) = IsCMField.complexConj E₂ (e x)`.
2. **Continuous Transport of Maximal $S$-Ramified Galois Groups**:
   - Proves that the algebraic-closure isomorphism underlying `absoluteGaloisGroupMapEquiv` maps
     `unramifiedOutsideMaximalField E₁ S₁` onto `unramifiedOutsideMaximalField E₂ S₂` by
     transporting finite Galois subextensions and formal unramifiedness of localizations across
     commuting squares of ring isomorphisms.
   - Descends `absoluteGaloisGroupMapEquiv` to the continuous group isomorphism
     `fieldTransportUnramifiedGaloisEquiv : G_{E₂, S₂} ≃ₜ* G_{E₁, S₁}` intertwining
     `unramifiedOutsideMk` and `unramifiedOutsideCyclotomicChar`.
3. **$\mathbb{Z}_\ell$-Linear Transport of `tateShafarevichPadicMod` and `plusTateShafarevich`**:
   - Combines `HeightOneSpectrum.adicCompletionCongr` with conjugation invariance of explicit
     first continuous cohomology (`ContCohomology.explicitMap1_eq_of_conj`) to construct the
     explicit $\mathbb{Z}_\ell$-linear equivalence
     `fieldTransportTateShaModEquiv`.
   - Proves that the induced global $H^1$ isomorphism intertwines `galInflationLinearMap` on the
     nose and intertwines `cmConjGalH1` via inner conjugation by a cyclotomically trivial element
     of `Field.absoluteGaloisGroup E₁`, yielding
     `fieldTransportPlusShaEquiv : plusTateShafarevich ℓ E₁ S₁ hS₁ e_wt ≃ₗ[ℤ_[ℓ]]
     plusTateShafarevich ℓ E₂ S₂ hS₂ e_wt` and exact invariance of `Finite`, `Module.length ℤ_[ℓ]`,
     `Module.length ℤ_[ℓ] < ⊤`, and `ENat.toNat (Module.length ℤ_[ℓ] ...)`.

## Main definitions

* `fieldTransportUnramifiedGaloisEquiv`: continuous isomorphism
  `unramifiedOutsideGaloisGroup E₂ S₂ ≃ₜ* unramifiedOutsideGaloisGroup E₁ S₁` induced by
  `e : E₁ ≃ₐ[ℚ] E₂`.
* `fieldTransportTateShaModEquiv`: $\mathbb{Z}_\ell$-linear equivalence between
  `tateShafarevichPadicMod` carriers across `e : E₁ ≃ₐ[ℚ] E₂`.
* `fieldTransportGalDivisibleH1Equiv`: $\mathbb{Z}_\ell$-linear equivalence between
  `galDivisiblePadicH1` carriers across `e : E₁ ≃ₐ[ℚ] E₂`.
* `fieldTransportPlusShaEquiv`: $\mathbb{Z}_\ell$-linear equivalence between
  `plusTateShafarevich` submodules across `e : E₁ ≃ₐ[ℚ] E₂`.

## Main results

* `fieldTransport_numberField`, `fieldTransport_isCMField`, `fieldTransport_complexConj_comm`,
  `fieldTransport_isAbelianGalois`, `fieldTransport_finrank_eq`,
  `fieldTransport_natAbs_discr_eq`, `fieldTransport_mem_primesAboveSet_iff`:
  transport of CM/abelian field structure, complex conjugation, degree, discriminant, and finite
  places above $n$.
* `fieldTransport_unramifiedOutsideGaloisEquiv_mk`,
  `fieldTransport_unramifiedOutsideCyclotomicChar_eq`: compatibility of the $S$-ramified Galois
  transport with `unramifiedOutsideMk` and `unramifiedOutsideCyclotomicChar`.
* `fieldTransport_galInflation_comm`, `fieldTransport_cmConjGalH1_comm`,
  `fieldTransport_plusTateShafarevich_invariants`: intertwining of inflation and complex-conjugation
  involutions on $H^1$, and exact invariance of finiteness and $\mathbb{Z}_\ell$-length of
  `plusTateShafarevich`.

## Source Correspondence

* `\label{thm:stb-field-invariants}` — `fieldTransport_numberField`, `fieldTransport_isCMField`,
  `fieldTransport_complexConj_comm`, `fieldTransport_isAbelianGalois`,
  `fieldTransport_finrank_eq`, `fieldTransport_natAbs_discr_eq`,
  `fieldTransport_mem_primesAboveSet_iff`.
* `\label{thm:stb-unramified-galois}` — `fieldTransportUnramifiedGaloisEquiv`,
  `fieldTransport_unramifiedOutsideGaloisEquiv_mk`,
  `fieldTransport_unramifiedOutsideCyclotomicChar_eq`.
* `\label{thm:stb-plus-sha-transport}` — `fieldTransportTateShaModEquiv`,
  `fieldTransportGalDivisibleH1Equiv`, `fieldTransport_galInflation_comm`,
  `fieldTransport_cmConjGalH1_comm`, `fieldTransportPlusShaEquiv`,
  `fieldTransport_plusTateShafarevich_invariants`.

## References

* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren
  der mathematischen Wissenschaften **323**, Springer, Berlin, 2008.
* G. Shimura, *Abelian Varieties with Complex Multiplication and Modular Functions*, Princeton
  Mathematical Series **46**, Princeton University Press, Princeton, NJ, 1998.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Graduate Texts in Mathematics
  **83**, Springer, New York, 1997.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti
open TauCeti.ContCohomology
open PaperLib.NumberTheory.Automorphic.CongruenceIdeal
open PaperLib.NumberTheory.Iwasawa.CongruenceIdeal
open scoped NumberField

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Transport of CM, Abelian Galois, Degree, Discriminant, and Prime Sets -/

section FieldArithmeticTransport

/-- Transport `NumberField` across any $\mathbb{Q}$-algebra equivalence `e : E₁ ≃ₐ[ℚ] E₂`. -/
theorem fieldTransport_numberField.{u, v} {E₁ : Type u} {E₂ : Type v}
    [Field E₁] [NumberField E₁] [Field E₂] [Algebra ℚ E₂]
    (e : E₁ ≃ₐ[ℚ] E₂) : NumberField E₂ := by
  have hcz : CharZero E₂ := charZero_of_injective_algebraMap (algebraMap ℚ E₂).injective
  have hfin : Module.Finite ℚ E₂ := e.toLinearEquiv.finiteDimensional
  have hAlg : (inferInstance : Algebra ℚ E₂) = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  exact @NumberField.mk E₂ _ hcz (hAlg ▸ hfin)

/-- Transport `IsCMField` across any $\mathbb{Q}$-algebra equivalence `e : E₁ ≃ₐ[ℚ] E₂` between
number fields. -/
theorem fieldTransport_isCMField.{u, v} {E₁ : Type u} {E₂ : Type v}
    [Field E₁] [NumberField E₁] [IsCMField E₁] [Field E₂] [NumberField E₂]
    (e : E₁ ≃ₐ[ℚ] E₂) : IsCMField E₂ := by
  let τ₂ : E₂ ≃ₐ[ℚ] E₂ := e.symm.trans (((IsCMField.complexConj E₁).restrictScalars ℚ).trans e)
  refine (NumberField.isCMField_iff_exists_aut_conj E₂).mpr ⟨τ₂, fun h1 ↦ ?_, fun σ y ↦ ?_⟩
  · apply IsCMField.complexConj_ne_one E₁
    ext x
    have hx := DFunLike.congr_fun h1 (e x)
    exact e.injective (by simpa only [τ₂, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
      AlgEquiv.restrictScalars_apply, AlgEquiv.one_apply] using hx)
  · change σ (e (IsCMField.complexConj E₁ (e.symm y))) = star (σ y)
    have h := IsCMField.complexEmbedding_complexConj E₁ (σ.comp e.toRingHom) (e.symm y)
    change σ (e (IsCMField.complexConj E₁ (e.symm y))) = star (σ (e (e.symm y))) at h
    rwa [e.apply_symm_apply] at h

/-- Any $\mathbb{Q}$-algebra equivalence `e : E₁ ≃ₐ[ℚ] E₂` between CM number fields intertwines
their canonical complex conjugations: `e (complexConj E₁ x) = complexConj E₂ (e x)`. -/
@[simp]
theorem fieldTransport_complexConj_comm.{u, v} {E₁ : Type u} {E₂ : Type v}
    [Field E₁] [NumberField E₁] [IsCMField E₁] [Field E₂] [NumberField E₂] [IsCMField E₂]
    (e : E₁ ≃ₐ[ℚ] E₂) (x : E₁) :
    e (IsCMField.complexConj E₁ x) = IsCMField.complexConj E₂ (e x) := by
  let σ : E₂ →+* ℂ := Classical.arbitrary (E₂ →+* ℂ)
  apply σ.injective
  rw [IsCMField.complexEmbedding_complexConj E₂ σ (e x)]
  exact IsCMField.complexEmbedding_complexConj E₁ (σ.comp e.toRingHom) x

/-- Transport `IsAbelianGalois ℚ` across any $\mathbb{Q}$-algebra equivalence
`e : E₁ ≃ₐ[ℚ] E₂`. -/
theorem fieldTransport_isAbelianGalois.{u, v} {E₁ : Type u} {E₂ : Type v}
    [Field E₁] [Algebra ℚ E₁] [IsAbelianGalois ℚ E₁] [Field E₂] [Algebra ℚ E₂]
    (e : E₁ ≃ₐ[ℚ] E₂) : IsAbelianGalois ℚ E₂ :=
  IsAbelianGalois.of_algHom e.symm.toAlgHom

/-- Degree invariance `Module.finrank ℚ E₂ = Module.finrank ℚ E₁` across `e : E₁ ≃ₐ[ℚ] E₂`. -/
theorem fieldTransport_finrank_eq.{u, v} {E₁ : Type u} {E₂ : Type v}
    [Field E₁] [Algebra ℚ E₁] [Field E₂] [Algebra ℚ E₂]
    (e : E₁ ≃ₐ[ℚ] E₂) : Module.finrank ℚ E₂ = Module.finrank ℚ E₁ :=
  e.symm.toLinearEquiv.finrank_eq

/-- Absolute discriminant invariance `(NumberField.discr E₂).natAbs = (NumberField.discr E₁).natAbs`
across `e : E₁ ≃ₐ[ℚ] E₂`. -/
theorem fieldTransport_natAbs_discr_eq.{u, v} {E₁ : Type u} {E₂ : Type v}
    [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂]
    (e : E₁ ≃ₐ[ℚ] E₂) : (NumberField.discr E₂).natAbs = (NumberField.discr E₁).natAbs :=
  congrArg Int.natAbs (NumberField.discr_eq_discr_of_algEquiv E₂ e.symm)

/-- Transport of prime-divisor sets `primesAboveSet _ n` along
`HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e.toRingEquiv)`. -/
theorem fieldTransport_mem_primesAboveSet_iff.{u, v} {E₁ : Type u} {E₂ : Type v}
    [Field E₁] [Algebra ℚ E₁] [Field E₂] [Algebra ℚ E₂] (e : E₁ ≃ₐ[ℚ] E₂) (n : ℕ)
    (v : HeightOneSpectrum (𝓞 E₁)) :
    v ∈ primesAboveSet E₁ n ↔
      HeightOneSpectrum.equivOfRingEquiv
        (NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv) v ∈ primesAboveSet E₂ n := by
  let eO : 𝓞 E₁ ≃+* 𝓞 E₂ := NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv
  rw [mem_primesAboveSet_iff, mem_primesAboveSet_iff]
  change (n : 𝓞 E₁) ∈ v.asIdeal ↔ (n : 𝓞 E₂) ∈ v.asIdeal.comap eO.symm.toRingHom
  rw [Ideal.mem_comap, map_natCast]

end FieldArithmeticTransport

/-! ### 2. Continuous Transport of Maximal $S$-Ramified Extensions and Galois Groups -/

section UnramifiedGaloisTransport

private theorem formallyUnramified_of_ringEquiv.{u₁, u₂}
    {R₁ A₁ : Type u₁} {R₂ A₂ : Type u₂}
    [CommRing R₁] [CommRing A₁] [Algebra R₁ A₁]
    [CommRing R₂] [CommRing A₂] [Algebra R₂ A₂]
    (eR : R₁ ≃+* R₂) (eA : A₁ ≃+* A₂)
    (hcomm : ∀ r : R₁, eA (algebraMap R₁ A₁ r) = algebraMap R₂ A₂ (eR r))
    [Algebra.FormallyUnramified R₁ A₁] :
    Algebra.FormallyUnramified R₂ A₂ := by
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro B _ _ I hI f₁ f₂ hf
  let _ : Algebra R₁ B := ((algebraMap R₂ B).comp eR.toRingHom).toAlgebra
  let g₁ : A₁ →ₐ[R₁] B :=
    { f₁.toRingHom.comp eA.toRingHom with
      commutes' := fun r ↦ by
        change f₁ (eA (algebraMap R₁ A₁ r)) = algebraMap R₂ B (eR r)
        rw [hcomm r, f₁.commutes] }
  let g₂ : A₁ →ₐ[R₁] B :=
    { f₂.toRingHom.comp eA.toRingHom with
      commutes' := fun r ↦ by
        change f₂ (eA (algebraMap R₁ A₁ r)) = algebraMap R₂ B (eR r)
        rw [hcomm r, f₂.commutes] }
  have hg : (Ideal.Quotient.mkₐ R₁ I).comp g₁ = (Ideal.Quotient.mkₐ R₁ I).comp g₂ := by
    ext a
    exact DFunLike.congr_fun hf (eA a)
  have hgeq : g₁ = g₂ := Algebra.FormallyUnramified.comp_injective I hI hg
  ext y
  have h1 := DFunLike.congr_fun hgeq (eA.symm y)
  change f₁ (eA (eA.symm y)) = f₂ (eA (eA.symm y)) at h1
  simpa only [RingEquiv.apply_symm_apply] using h1

private theorem isUnramifiedIn_of_ringEquiv.{u₁, u₂}
    {R₁ A₁ : Type u₁} {R₂ A₂ : Type u₂}
    [CommRing R₁] [CommRing A₁] [Algebra R₁ A₁]
    [CommRing R₂] [CommRing A₂] [Algebra R₂ A₂]
    (eR : R₁ ≃+* R₂) (eA : A₁ ≃+* A₂)
    (hcomm : ∀ r : R₁, eA (algebraMap R₁ A₁ r) = algebraMap R₂ A₂ (eR r))
    {p₁ : Ideal R₁} {p₂ : Ideal R₂} (hp : p₂ = p₁.map eR.toRingHom)
    (hunr : Algebra.IsUnramifiedIn A₁ p₁) :
    Algebra.IsUnramifiedIn A₂ p₂ := by
  intro Q₂ hQ₂prime hQ₂lies
  let Q₁ : Ideal A₁ := Q₂.comap eA.toRingHom
  have hQ₁prime : Q₁.IsPrime := Q₂.comap_isPrime eA.toRingHom
  have hQ₁lies : Q₁.LiesOver p₁ := by
    refine ⟨Ideal.ext fun r ↦ ?_⟩
    rw [Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap]
    change r ∈ p₁ ↔ eA (algebraMap R₁ A₁ r) ∈ Q₂
    rw [hcomm r]
    have hmem2 : algebraMap R₂ A₂ (eR r) ∈ Q₂ ↔ eR r ∈ p₂ := by
      have hover := hQ₂lies.over
      rw [hover, Ideal.under_def, Ideal.mem_comap]
    rw [hmem2, hp, Ideal.mem_map_iff_of_surjective eR.toRingHom eR.surjective]
    exact ⟨fun hr ↦ ⟨r, hr, rfl⟩, fun ⟨r', hr', heq⟩ ↦ eR.injective heq ▸ hr'⟩
  have _ : Algebra.IsUnramifiedAt R₁ Q₁ := hunr Q₁ hQ₁prime hQ₁lies
  have hmapM : Q₁.primeCompl.map eA.toMonoidHom = Q₂.primeCompl := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      refine ⟨eA.symm y, ?_, eA.apply_symm_apply y⟩
      intro hmem
      have hmem' : eA (eA.symm y) ∈ Q₂ := hmem
      rw [eA.apply_symm_apply] at hmem'
      exact hy hmem'
  let eLoc : Localization.AtPrime Q₁ ≃+* Localization.AtPrime Q₂ :=
    IsLocalization.ringEquivOfRingEquiv
      (Localization.AtPrime Q₁) (Localization.AtPrime Q₂) eA hmapM
  refine formallyUnramified_of_ringEquiv eR eLoc (fun r ↦ ?_)
  change eLoc (algebraMap A₁ (Localization.AtPrime Q₁) (algebraMap R₁ A₁ r)) =
    algebraMap A₂ (Localization.AtPrime Q₂) (algebraMap R₂ A₂ (eR r))
  rw [IsLocalization.ringEquivOfRingEquiv_eq, hcomm r]

private def algClosureEquiv.{u, v} {E₁ : Type u} {E₂ : Type v}
    [Field E₁] [Field E₂] (e : E₁ ≃+* E₂) :
    AlgebraicClosure E₁ ≃+* AlgebraicClosure E₂ :=
  let _ : Algebra E₁ E₂ := e.toRingHom.toAlgebra
  let g : AlgebraicClosure E₁ →ₐ[E₁] AlgebraicClosure E₂ := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure E₁) (AlgebraicClosure E₂) := g.toAlgebra
  have _ : Algebra.IsIntegral E₁ E₂ := Algebra.isIntegral_of_surjective e.surjective
  have _ : Algebra.IsIntegral E₁ (AlgebraicClosure E₂) := Algebra.IsIntegral.trans E₂
  have _ : Algebra.IsIntegral (AlgebraicClosure E₁) (AlgebraicClosure E₂) :=
    Algebra.IsIntegral.tower_top E₁
  (AlgEquiv.ofBijective (IsScalarTower.toAlgHom E₁ (AlgebraicClosure E₁) (AlgebraicClosure E₂))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).toRingEquiv

private theorem algClosureEquiv_algebraMap.{u, v} {E₁ : Type u} {E₂ : Type v}
    [Field E₁] [Field E₂] (e : E₁ ≃+* E₂) (a : E₁) :
    algClosureEquiv e (algebraMap E₁ (AlgebraicClosure E₁) a) =
      algebraMap E₂ (AlgebraicClosure E₂) (e a) := by
  let _ : Algebra E₁ E₂ := e.toRingHom.toAlgebra
  let g : AlgebraicClosure E₁ →ₐ[E₁] AlgebraicClosure E₂ := IsAlgClosed.lift
  exact g.commutes a

private theorem algClosureEquiv_commutes_mapEquiv.{u, v} {E₁ : Type u} {E₂ : Type v}
    [Field E₁] [Field E₂] (e : E₁ ≃+* E₂)
    (g : Field.absoluteGaloisGroup E₂) (x : AlgebraicClosure E₁) :
    algClosureEquiv e (DFunLike.coe (F := Gal(AlgebraicClosure E₁/E₁))
        (TauCeti.absoluteGaloisGroupMapEquiv e g) x) =
      DFunLike.coe (F := Gal(AlgebraicClosure E₂/E₂)) g (algClosureEquiv e x) := by
  rw [TauCeti.absoluteGaloisGroupMapEquiv_apply]
  let _ : Algebra E₁ E₂ := e.toRingHom.toAlgebra
  let lift : AlgebraicClosure E₁ →ₐ[E₁] AlgebraicClosure E₂ := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure E₁) (AlgebraicClosure E₂) := lift.toAlgebra
  exact TauCeti.absoluteGaloisGroup_mapOfAlgebra_commutes E₁ E₂ g x

private def mapIntermediateField.{u, v} {E₁ : Type u} {E₂ : Type v}
    [Field E₁] [Field E₂] (e : E₁ ≃+* E₂) (eBar : AlgebraicClosure E₁ ≃+* AlgebraicClosure E₂)
    (heBar : ∀ a : E₁, eBar (algebraMap E₁ (AlgebraicClosure E₁) a) =
      algebraMap E₂ (AlgebraicClosure E₂) (e a))
    (K₁ : IntermediateField E₁ (AlgebraicClosure E₁)) :
    IntermediateField E₂ (AlgebraicClosure E₂) where
  carrier := eBar '' (K₁ : Set (AlgebraicClosure E₁))
  zero_mem' := ⟨0, K₁.zero_mem, map_zero eBar⟩
  one_mem' := ⟨1, K₁.one_mem, map_one eBar⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, K₁.add_mem hx hy, map_add eBar x y⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, K₁.mul_mem hx hy, map_mul eBar x y⟩
  inv_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x⁻¹, K₁.inv_mem hx, map_inv₀ eBar x⟩
  algebraMap_mem' a :=
    ⟨algebraMap E₁ (AlgebraicClosure E₁) (e.symm a), K₁.algebraMap_mem (e.symm a), by
      rw [heBar, e.apply_symm_apply]⟩

private theorem mem_unramifiedOutsideMaximalField_mp.{u, v}
    {F₁ : Type u} {F₂ : Type v} [Field F₁] [NumberField F₁] [Field F₂] [NumberField F₂]
    (f : F₁ ≃ₐ[ℚ] F₂) (fBar : AlgebraicClosure F₁ ≃+* AlgebraicClosure F₂)
    (hfBar : ∀ a : F₁, fBar (algebraMap F₁ (AlgebraicClosure F₁) a) =
      algebraMap F₂ (AlgebraicClosure F₂) (f a))
    {T₁ : Set (HeightOneSpectrum (𝓞 F₁))} {T₂ : Set (HeightOneSpectrum (𝓞 F₂))}
    (hT : ∀ v : HeightOneSpectrum (𝓞 F₁),
      v ∈ T₁ ↔ HeightOneSpectrum.equivOfRingEquiv
        (NumberField.RingOfIntegers.mapRingEquiv f.toRingEquiv) v ∈ T₂)
    {x : AlgebraicClosure F₁} (hx : x ∈ unramifiedOutsideMaximalField F₁ T₁) :
    fBar x ∈ unramifiedOutsideMaximalField F₂ T₂ := by
  let pull : IntermediateField F₁ (AlgebraicClosure F₁) :=
    mapIntermediateField f.symm.toRingEquiv fBar.symm (fun a ↦ fBar.injective (by
      rw [fBar.apply_symm_apply, hfBar]
      change algebraMap F₂ (AlgebraicClosure F₂) a =
        algebraMap F₂ (AlgebraicClosure F₂) (f (f.symm a))
      rw [f.apply_symm_apply])) (unramifiedOutsideMaximalField F₂ T₂)
  have hle : unramifiedOutsideMaximalField F₁ T₁ ≤ pull := by
    rw [unramifiedOutsideMaximalField_def]
    refine sSup_le ?_
    rintro K₁ ⟨hfin₁, hgal₁, hur₁⟩
    let K₂ : IntermediateField F₂ (AlgebraicClosure F₂) :=
      mapIntermediateField f.toRingEquiv fBar hfBar K₁
    let eK : K₁ ≃+* K₂ :=
      { toFun := fun y ↦ ⟨fBar y.1, ⟨y.1, y.2, rfl⟩⟩
        invFun := fun z ↦ ⟨fBar.symm z.1, by
          rcases z.2 with ⟨y, hy, hyz⟩
          have hy' : y ∈ K₁ := hy
          simpa only [← hyz, RingEquiv.symm_apply_apply] using hy'⟩
        left_inv := fun y ↦ Subtype.ext (fBar.symm_apply_apply y.1)
        right_inv := fun z ↦ Subtype.ext (fBar.apply_symm_apply z.1)
        map_mul' := fun y₁ y₂ ↦ Subtype.ext (map_mul fBar y₁.1 y₂.1)
        map_add' := fun y₁ y₂ ↦ Subtype.ext (map_add fBar y₁.1 y₂.1) }
    have heK_alg : ∀ a : F₁, eK (algebraMap F₁ K₁ a) = algebraMap F₂ K₂ (f a) := fun a ↦
      Subtype.ext (hfBar a)
    let eK_Q : K₁ ≃ₐ[ℚ] K₂ :=
      { eK with
        commutes' := fun q ↦ by
          have hq : algebraMap ℚ K₁ q = algebraMap F₁ K₁ (algebraMap ℚ F₁ q) :=
            IsScalarTower.algebraMap_apply ℚ F₁ K₁ q
          have hq2 : algebraMap ℚ K₂ q = algebraMap F₂ K₂ (algebraMap ℚ F₂ q) :=
            IsScalarTower.algebraMap_apply ℚ F₂ K₂ q
          rw [hq, hq2, ← f.commutes q]
          exact heK_alg (algebraMap ℚ F₁ q) }
    have _ : NumberField K₁ := NumberField.of_module_finite F₁ K₁
    have _ : NumberField K₂ := fieldTransport_numberField eK_Q
    have hfin₂ : FiniteDimensional F₂ K₂ := FiniteDimensional.right ℚ F₂ K₂
    have hnormK₂ : Normal F₂ K₂ := by
      have _ : Algebra.IsAlgebraic F₂ K₂ := Algebra.IsAlgebraic.of_finite F₂ K₂
      have _ : K₁.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois K₁).mpr hgal₁
      let conjG : Gal(AlgebraicClosure F₂/F₂) →* Gal(AlgebraicClosure F₁/F₁) :=
        { toFun := fun g ↦
            { fBar.trans (g.toRingEquiv.trans fBar.symm) with
              commutes' := fun a ↦ by
                change fBar.symm (g (fBar (algebraMap F₁ (AlgebraicClosure F₁) a))) =
                  algebraMap F₁ (AlgebraicClosure F₁) a
                rw [hfBar a, g.commutes, ← hfBar a, fBar.symm_apply_apply] }
          map_one' := AlgEquiv.ext fun z ↦ fBar.symm_apply_apply z
          map_mul' := fun g₁ g₂ ↦ AlgEquiv.ext fun z ↦ by
            change fBar.symm (g₁ (g₂ (fBar z))) =
              fBar.symm (g₁ (fBar (fBar.symm (g₂ (fBar z)))))
            rw [fBar.apply_symm_apply] }
      have hfix_eq : K₂.fixingSubgroup = K₁.fixingSubgroup.comap conjG := by
        ext g
        simp only [IntermediateField.mem_fixingSubgroup_iff, Subgroup.mem_comap]
        constructor
        · intro hg y hy
          have h1 := hg (fBar y) ⟨y, hy, rfl⟩
          change fBar.symm (g (fBar y)) = y
          rw [h1, fBar.symm_apply_apply]
        · rintro hg _ ⟨y, hy, rfl⟩
          have h1 := hg y hy
          exact fBar.symm.injective (h1.trans (fBar.symm_apply_apply y).symm)
      have hnormFix : K₂.fixingSubgroup.Normal :=
        hfix_eq ▸ Subgroup.Normal.comap inferInstance conjG
      exact ((InfiniteGalois.normal_iff_isGalois K₂).mp hnormFix).to_normal
    have hgal₂ : IsGalois F₂ K₂ :=
      { to_isSeparable := Algebra.IsSeparable.of_integral F₂ K₂
        to_normal := hnormK₂ }
    have hur₂ : ∀ w : HeightOneSpectrum (𝓞 F₂), w ∉ T₂ →
        Algebra.IsUnramifiedIn (𝓞 K₂) w.asIdeal := by
      intro w hw
      let eO : 𝓞 F₁ ≃+* 𝓞 F₂ := NumberField.RingOfIntegers.mapRingEquiv f.toRingEquiv
      let eOK : 𝓞 K₁ ≃+* 𝓞 K₂ := NumberField.RingOfIntegers.mapRingEquiv eK
      let v : HeightOneSpectrum (𝓞 F₁) := (HeightOneSpectrum.equivOfRingEquiv eO).symm w
      have hvw : HeightOneSpectrum.equivOfRingEquiv eO v = w :=
        (HeightOneSpectrum.equivOfRingEquiv eO).apply_symm_apply w
      have hv : v ∉ T₁ := fun hv1 ↦ hw (hvw ▸ (hT v).mp hv1)
      have hcommO : ∀ r : 𝓞 F₁,
          eOK (algebraMap (𝓞 F₁) (𝓞 K₁) r) = algebraMap (𝓞 F₂) (𝓞 K₂) (eO r) := fun r ↦
        RingOfIntegers.ext (heK_alg (r : F₁))
      have hw_map : w.asIdeal = v.asIdeal.map eO.toRingHom := by
        rw [← hvw]
        exact asIdeal_equivOfRingEquiv eO v
      exact isUnramifiedIn_of_ringEquiv eO eOK hcommO hw_map (hur₁ v hv)
    have hK₂_le : K₂ ≤ unramifiedOutsideMaximalField F₂ T₂ := by
      rw [unramifiedOutsideMaximalField_def]
      exact le_sSup ⟨hfin₂, hgal₂, hur₂⟩
    intro z hz
    exact ⟨fBar z, hK₂_le ⟨z, hz, rfl⟩, fBar.symm_apply_apply z⟩
  rcases hle hx with ⟨y, hy, hyx⟩
  have : fBar x = y := by rw [← hyx, fBar.apply_symm_apply]
  exact this ▸ hy

private theorem mem_unramifiedOutsideMaximalField_iff.{u, v} {E₁ : Type u} {E₂ : Type v}
    [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂]
    (e : E₁ ≃ₐ[ℚ] E₂)
    {S₁ : Set (HeightOneSpectrum (𝓞 E₁))} {S₂ : Set (HeightOneSpectrum (𝓞 E₂))}
    (hS : ∀ v : HeightOneSpectrum (𝓞 E₁),
      v ∈ S₁ ↔ HeightOneSpectrum.equivOfRingEquiv
        (NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv) v ∈ S₂)
    (x : AlgebraicClosure E₁) :
    x ∈ unramifiedOutsideMaximalField E₁ S₁ ↔
      algClosureEquiv e.toRingEquiv x ∈ unramifiedOutsideMaximalField E₂ S₂ := by
  constructor
  · exact mem_unramifiedOutsideMaximalField_mp.{u, v} e (algClosureEquiv e.toRingEquiv)
      (algClosureEquiv_algebraMap e.toRingEquiv) hS
  · intro hx
    have hT : ∀ w : HeightOneSpectrum (𝓞 E₂),
        w ∈ S₂ ↔ HeightOneSpectrum.equivOfRingEquiv
          (NumberField.RingOfIntegers.mapRingEquiv e.symm.toRingEquiv) w ∈ S₁ := by
      intro w
      let eO := NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv
      have hsymm : NumberField.RingOfIntegers.mapRingEquiv e.symm.toRingEquiv = eO.symm :=
        (NumberField.RingOfIntegers.mapRingEquiv_symm e.toRingEquiv).symm
      rw [hsymm]
      have hspec : HeightOneSpectrum.equivOfRingEquiv eO.symm w =
          (HeightOneSpectrum.equivOfRingEquiv eO).symm w := rfl
      rw [hspec]
      have h1 := hS ((HeightOneSpectrum.equivOfRingEquiv eO).symm w)
      rw [(HeightOneSpectrum.equivOfRingEquiv eO).apply_symm_apply] at h1
      exact h1.symm
    have hback := mem_unramifiedOutsideMaximalField_mp.{v, u} e.symm
      (algClosureEquiv e.toRingEquiv).symm (fun a ↦
        (algClosureEquiv e.toRingEquiv).injective (by
          rw [RingEquiv.apply_symm_apply, algClosureEquiv_algebraMap]
          change algebraMap E₂ (AlgebraicClosure E₂) a =
            algebraMap E₂ (AlgebraicClosure E₂) (e (e.symm a))
          rw [e.apply_symm_apply])) hT hx
    simpa only [RingEquiv.symm_apply_apply] using hback

private def galMapEquivAlg.{u, v} {E₁ : Type u} {E₂ : Type v}
    [Field E₁] [Field E₂] (e : E₁ ≃+* E₂) :
    Gal(AlgebraicClosure E₂/E₂) ≃ₜ* Gal(AlgebraicClosure E₁/E₁) :=
  (show Gal(AlgebraicClosure E₂/E₂) ≃ₜ* Field.absoluteGaloisGroup E₂ from
    ContinuousMulEquiv.refl _).trans <|
    (TauCeti.absoluteGaloisGroupMapEquiv e).trans
      (show Field.absoluteGaloisGroup E₁ ≃ₜ* Gal(AlgebraicClosure E₁/E₁) from
        ContinuousMulEquiv.refl _)

private theorem fixingSubgroup_unramifiedOutside_map.{u, v} {E₁ : Type u} {E₂ : Type v}
    [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂]
    (e : E₁ ≃ₐ[ℚ] E₂)
    {S₁ : Set (HeightOneSpectrum (𝓞 E₁))} {S₂ : Set (HeightOneSpectrum (𝓞 E₂))}
    (hS : ∀ v : HeightOneSpectrum (𝓞 E₁),
      v ∈ S₁ ↔ HeightOneSpectrum.equivOfRingEquiv
        (NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv) v ∈ S₂) :
    (unramifiedOutsideMaximalField E₂ S₂).fixingSubgroup.map
        (galMapEquivAlg e.toRingEquiv).toMonoidHom =
      (unramifiedOutsideMaximalField E₁ S₁).fixingSubgroup := by
  let φ := galMapEquivAlg e.toRingEquiv
  let eBar := algClosureEquiv e.toRingEquiv
  ext g₁
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨g₂, hg₂, rfl⟩ ⟨x, hx⟩
    have hx₂ : eBar x ∈ unramifiedOutsideMaximalField E₂ S₂ :=
      (mem_unramifiedOutsideMaximalField_iff e hS x).mp hx
    have hfix : g₂ (eBar x) = eBar x := hg₂ ⟨eBar x, hx₂⟩
    exact eBar.injective ((algClosureEquiv_commutes_mapEquiv e.toRingEquiv g₂ x).trans hfix)
  · intro hg₁
    refine ⟨φ.symm g₁, ?_, φ.apply_symm_apply g₁⟩
    rintro ⟨y, hy⟩
    let x := eBar.symm y
    have hyx : eBar x = y := eBar.apply_symm_apply y
    have hx₁ : x ∈ unramifiedOutsideMaximalField E₁ S₁ :=
      (mem_unramifiedOutsideMaximalField_iff e hS x).mpr (hyx.symm ▸ hy)
    have hfix : g₁ x = x := hg₁ ⟨x, hx₁⟩
    change (φ.symm g₁) y = y
    rw [← hyx, ← algClosureEquiv_commutes_mapEquiv e.toRingEquiv (φ.symm g₁) x]
    change eBar ((φ (φ.symm g₁)) x) = eBar x
    rw [φ.apply_symm_apply, hfix]

/-- Continuous isomorphism `unramifiedOutsideGaloisGroup E₂ S₂ ≃ₜ* unramifiedOutsideGaloisGroup E₁
S₁` induced by a $\mathbb{Q}$-algebra equivalence `e : E₁ ≃ₐ[ℚ] E₂` carrying `S₁` onto `S₂`. -/
def fieldTransportUnramifiedGaloisEquiv.{u, v} {E₁ : Type u} {E₂ : Type v}
    [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂]
    (e : E₁ ≃ₐ[ℚ] E₂)
    {S₁ : Set (HeightOneSpectrum (𝓞 E₁))} {S₂ : Set (HeightOneSpectrum (𝓞 E₂))}
    (hS : ∀ v : HeightOneSpectrum (𝓞 E₁),
      v ∈ S₁ ↔ HeightOneSpectrum.equivOfRingEquiv
        (NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv) v ∈ S₂) :
    unramifiedOutsideGaloisGroup E₂ S₂ ≃ₜ* unramifiedOutsideGaloisGroup E₁ S₁ :=
  (TauCeti.quotientFixingSubgroupEquiv E₂ (AlgebraicClosure E₂)
      (unramifiedOutsideMaximalField E₂ S₂)).symm.trans <|
    ((galMapEquivAlg e.toRingEquiv).quotientCongr
        (unramifiedOutsideMaximalField E₂ S₂).fixingSubgroup
        (unramifiedOutsideMaximalField E₁ S₁).fixingSubgroup
        (fixingSubgroup_unramifiedOutside_map e hS)).trans
      (TauCeti.quotientFixingSubgroupEquiv E₁ (AlgebraicClosure E₁)
        (unramifiedOutsideMaximalField E₁ S₁))

/-- Compatibility of `fieldTransportUnramifiedGaloisEquiv` with the canonical quotient
projections `unramifiedOutsideMk`. -/
theorem fieldTransport_unramifiedOutsideGaloisEquiv_mk.{u, v} {E₁ : Type u} {E₂ : Type v}
    [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂]
    (e : E₁ ≃ₐ[ℚ] E₂)
    {S₁ : Set (HeightOneSpectrum (𝓞 E₁))} {S₂ : Set (HeightOneSpectrum (𝓞 E₂))}
    (hS : ∀ v : HeightOneSpectrum (𝓞 E₁),
      v ∈ S₁ ↔ HeightOneSpectrum.equivOfRingEquiv
        (NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv) v ∈ S₂)
    (g : Field.absoluteGaloisGroup E₂) :
    fieldTransportUnramifiedGaloisEquiv e hS (unramifiedOutsideMk E₂ S₂ g) =
      unramifiedOutsideMk E₁ S₁ (TauCeti.absoluteGaloisGroupMapEquiv e.toRingEquiv g) := by
  let g' : Gal(AlgebraicClosure E₂/E₂) := g
  rw [fieldTransportUnramifiedGaloisEquiv, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.trans_apply, unramifiedOutsideMk_apply, unramifiedOutsideMk_apply]
  change (TauCeti.quotientFixingSubgroupEquiv E₁ (AlgebraicClosure E₁)
      (unramifiedOutsideMaximalField E₁ S₁))
      (((galMapEquivAlg e.toRingEquiv).quotientCongr
          (unramifiedOutsideMaximalField E₂ S₂).fixingSubgroup
          (unramifiedOutsideMaximalField E₁ S₁).fixingSubgroup
          (fixingSubgroup_unramifiedOutside_map e hS))
        ((TauCeti.quotientFixingSubgroupEquiv E₂ (AlgebraicClosure E₂)
          (unramifiedOutsideMaximalField E₂ S₂)).symm
          (AlgEquiv.restrictNormalHom (unramifiedOutsideMaximalField E₂ S₂) g'))) = _
  rw [TauCeti.quotientFixingSubgroupEquiv_symm_restrictNormalHom,
    ContinuousMulEquiv.quotientCongr_mk, TauCeti.quotientFixingSubgroupEquiv_mk]
  rfl

/-- Compatibility of `unramifiedOutsideCyclotomicChar` across
`fieldTransportUnramifiedGaloisEquiv`. -/
theorem fieldTransport_unramifiedOutsideCyclotomicChar_eq.{u, v} {ℓ : ℕ} [Fact ℓ.Prime]
    {E₁ : Type u} {E₂ : Type v} [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂]
    (e : E₁ ≃ₐ[ℚ] E₂)
    {S₁ : Set (HeightOneSpectrum (𝓞 E₁))} {S₂ : Set (HeightOneSpectrum (𝓞 E₂))}
    (hS : ∀ v : HeightOneSpectrum (𝓞 E₁),
      v ∈ S₁ ↔ HeightOneSpectrum.equivOfRingEquiv
        (NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv) v ∈ S₂)
    (hS₁ : primesAboveSet E₁ ℓ ⊆ S₁) (hS₂ : primesAboveSet E₂ ℓ ⊆ S₂)
    (gBar : unramifiedOutsideGaloisGroup E₂ S₂) :
    unramifiedOutsideCyclotomicChar ℓ E₁ S₁ hS₁
        (fieldTransportUnramifiedGaloisEquiv e hS gBar) =
      unramifiedOutsideCyclotomicChar ℓ E₂ S₂ hS₂ gBar := by
  obtain ⟨g, rfl⟩ := surjective_unramifiedOutsideMk E₂ S₂ gBar
  rw [fieldTransport_unramifiedOutsideGaloisEquiv_mk, unramifiedOutsideCyclotomicChar_mk,
    unramifiedOutsideCyclotomicChar_mk, TauCeti.absoluteGaloisGroupMapEquiv_apply,
    TauCeti.localCyclotomicCharacter_map]

end UnramifiedGaloisTransport

/-! ### 3. $\mathbb{Z}_\ell$-Linear Transport of `plusTateShafarevich` -/

section PlusTateShafarevichTransport

private theorem absoluteGaloisGroup_map_commutes_lift.{u, v} {K : Type u} {L : Type v}
    [Field K] [Field L] (f : K →+* L) (σ : Field.absoluteGaloisGroup L)
    (x : AlgebraicClosure K) :
    let _ : Algebra K L := f.toAlgebra
    (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
        (DFunLike.coe (F := Gal(AlgebraicClosure K/K)) (Field.absoluteGaloisGroup.map f σ) x) =
      DFunLike.coe (F := Gal(AlgebraicClosure L/L)) σ
        ((IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) x) := by
  let _ : Algebra K L := f.toAlgebra
  let lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := lift.toAlgebra
  exact TauCeti.absoluteGaloisGroup_mapOfAlgebra_commutes K L σ x

private theorem exists_conj_absoluteGaloisGroup_map_comp.{u, v, w, t}
    {K : Type u} {L₁ : Type v} {L₂ : Type w} {M : Type t}
    [Field K] [Field L₁] [Field L₂] [Field M]
    (f₁ : K →+* L₁) (g₁ : L₁ →+* M) (f₂ : K →+* L₂) (g₂ : L₂ →+* M)
    (hfg : g₁.comp f₁ = g₂.comp f₂) :
    ∃ h₀ : Field.absoluteGaloisGroup K, ∀ σ : Field.absoluteGaloisGroup M,
      Field.absoluteGaloisGroup.map f₂ (Field.absoluteGaloisGroup.map g₂ σ) =
        h₀⁻¹ * Field.absoluteGaloisGroup.map f₁ (Field.absoluteGaloisGroup.map g₁ σ) * h₀ := by
  let _ : Algebra K M := (g₁.comp f₁).toAlgebra
  let a₁ : AlgebraicClosure K →+* AlgebraicClosure L₁ :=
    (let _ : Algebra K L₁ := f₁.toAlgebra
     (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L₁).toRingHom)
  let b₁ : AlgebraicClosure L₁ →+* AlgebraicClosure M :=
    (let _ : Algebra L₁ M := g₁.toAlgebra
     (IsAlgClosed.lift : AlgebraicClosure L₁ →ₐ[L₁] AlgebraicClosure M).toRingHom)
  let τ₁ : AlgebraicClosure K →ₐ[K] AlgebraicClosure M :=
    { b₁.comp a₁ with
      commutes' := fun k ↦ by
        change b₁ (a₁ (algebraMap K (AlgebraicClosure K) k)) =
          algebraMap M (AlgebraicClosure M) (g₁ (f₁ k))
        have ha₁ : a₁ (algebraMap K (AlgebraicClosure K) k) =
            algebraMap L₁ (AlgebraicClosure L₁) (f₁ k) := by
          let _ : Algebra K L₁ := f₁.toAlgebra
          exact (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L₁).commutes k
        rw [ha₁]
        let _ : Algebra L₁ M := g₁.toAlgebra
        exact (IsAlgClosed.lift : AlgebraicClosure L₁ →ₐ[L₁] AlgebraicClosure M).commutes (f₁ k) }
  let a₂ : AlgebraicClosure K →+* AlgebraicClosure L₂ :=
    (let _ : Algebra K L₂ := f₂.toAlgebra
     (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L₂).toRingHom)
  let b₂ : AlgebraicClosure L₂ →+* AlgebraicClosure M :=
    (let _ : Algebra L₂ M := g₂.toAlgebra
     (IsAlgClosed.lift : AlgebraicClosure L₂ →ₐ[L₂] AlgebraicClosure M).toRingHom)
  let τ₂ : AlgebraicClosure K →ₐ[K] AlgebraicClosure M :=
    { b₂.comp a₂ with
      commutes' := fun k ↦ by
        change b₂ (a₂ (algebraMap K (AlgebraicClosure K) k)) =
          algebraMap M (AlgebraicClosure M) ((g₁.comp f₁) k)
        rw [hfg]
        have ha₂ : a₂ (algebraMap K (AlgebraicClosure K) k) =
            algebraMap L₂ (AlgebraicClosure L₂) (f₂ k) := by
          let _ : Algebra K L₂ := f₂.toAlgebra
          exact (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L₂).commutes k
        rw [ha₂]
        let _ : Algebra L₂ M := g₂.toAlgebra
        exact (IsAlgClosed.lift : AlgebraicClosure L₂ →ₐ[L₂] AlgebraicClosure M).commutes (f₂ k) }
  obtain ⟨h₀, hh₀⟩ := τ₁.exists_comp_eq_of_normal τ₂
  let h₀Abs : Field.absoluteGaloisGroup K := h₀
  refine ⟨h₀Abs, fun σ ↦ AlgEquiv.ext fun x ↦ ?_⟩
  have h1 : ∀ y : AlgebraicClosure K,
      τ₁ (DFunLike.coe (F := Gal(AlgebraicClosure K/K))
        (Field.absoluteGaloisGroup.map f₁ (Field.absoluteGaloisGroup.map g₁ σ)) y) =
      DFunLike.coe (F := Gal(AlgebraicClosure M/M)) σ (τ₁ y) := fun y ↦ by
    have ha : a₁ (DFunLike.coe (F := Gal(AlgebraicClosure K/K))
        (Field.absoluteGaloisGroup.map f₁ (Field.absoluteGaloisGroup.map g₁ σ)) y) =
      DFunLike.coe (F := Gal(AlgebraicClosure L₁/L₁))
        (Field.absoluteGaloisGroup.map g₁ σ) (a₁ y) :=
      absoluteGaloisGroup_map_commutes_lift f₁ (Field.absoluteGaloisGroup.map g₁ σ) y
    have hb : b₁ (DFunLike.coe (F := Gal(AlgebraicClosure L₁/L₁))
        (Field.absoluteGaloisGroup.map g₁ σ) (a₁ y)) =
      DFunLike.coe (F := Gal(AlgebraicClosure M/M)) σ (b₁ (a₁ y)) :=
      absoluteGaloisGroup_map_commutes_lift g₁ σ (a₁ y)
    exact (congrArg b₁ ha).trans hb
  have h2 : ∀ y : AlgebraicClosure K,
      τ₂ (DFunLike.coe (F := Gal(AlgebraicClosure K/K))
        (Field.absoluteGaloisGroup.map f₂ (Field.absoluteGaloisGroup.map g₂ σ)) y) =
      DFunLike.coe (F := Gal(AlgebraicClosure M/M)) σ (τ₂ y) := fun y ↦ by
    have ha : a₂ (DFunLike.coe (F := Gal(AlgebraicClosure K/K))
        (Field.absoluteGaloisGroup.map f₂ (Field.absoluteGaloisGroup.map g₂ σ)) y) =
      DFunLike.coe (F := Gal(AlgebraicClosure L₂/L₂))
        (Field.absoluteGaloisGroup.map g₂ σ) (a₂ y) :=
      absoluteGaloisGroup_map_commutes_lift f₂ (Field.absoluteGaloisGroup.map g₂ σ) y
    have hb : b₂ (DFunLike.coe (F := Gal(AlgebraicClosure L₂/L₂))
        (Field.absoluteGaloisGroup.map g₂ σ) (a₂ y)) =
      DFunLike.coe (F := Gal(AlgebraicClosure M/M)) σ (b₂ (a₂ y)) :=
      absoluteGaloisGroup_map_commutes_lift g₂ σ (a₂ y)
    exact (congrArg b₂ ha).trans hb
  have hτ : ∀ y, τ₂ y = τ₁ (h₀ y) := fun y ↦ DFunLike.congr_fun hh₀.symm y
  have hstep : τ₁ (h₀ (DFunLike.coe (F := Gal(AlgebraicClosure K/K))
      (Field.absoluteGaloisGroup.map f₂ (Field.absoluteGaloisGroup.map g₂ σ)) x)) =
    τ₁ (DFunLike.coe (F := Gal(AlgebraicClosure K/K))
      (Field.absoluteGaloisGroup.map f₁ (Field.absoluteGaloisGroup.map g₁ σ)) (h₀ x)) := by
    rw [← hτ, h2, hτ, ← h1]
  have hstep' := τ₁.injective hstep
  have hinv : DFunLike.coe (F := Gal(AlgebraicClosure K/K))
      (h₀Abs⁻¹ * Field.absoluteGaloisGroup.map f₁ (Field.absoluteGaloisGroup.map g₁ σ) * h₀Abs) x =
      h₀.symm (DFunLike.coe (F := Gal(AlgebraicClosure K/K))
        (Field.absoluteGaloisGroup.map f₁ (Field.absoluteGaloisGroup.map g₁ σ)) (h₀ x)) := rfl
  rw [hinv, ← hstep', h₀.symm_apply_apply]

private def divisibleH1EquivOfAlgEquiv.{u, v} {ℓ : ℕ} [Fact ℓ.Prime]
    {E₁ : Type u} {E₂ : Type v} [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂]
    (e : E₁ ≃ₐ[ℚ] E₂)
    {S₁ : Set (HeightOneSpectrum (𝓞 E₁))} {S₂ : Set (HeightOneSpectrum (𝓞 E₂))}
    (hS : ∀ v : HeightOneSpectrum (𝓞 E₁),
      v ∈ S₁ ↔ HeightOneSpectrum.equivOfRingEquiv
        (NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv) v ∈ S₂)
    (hS₁ : primesAboveSet E₁ ℓ ⊆ S₁) (hS₂ : primesAboveSet E₂ ℓ ⊆ S₂) (j : ℤ) :
    H1 (unramifiedOutsideGaloisGroup E₁ S₁)
        (DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E₁ S₁ hS₁) j) ≃+
      H1 (unramifiedOutsideGaloisGroup E₂ S₂)
        (DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E₂ S₂ hS₂) j) :=
  explicitMap1Equiv _ _ _ _ (fieldTransportUnramifiedGaloisEquiv e hS)
    { toFun := fun m ↦ ⟨m.val⟩, invFun := fun m ↦ ⟨m.val⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    continuous_of_discreteTopology continuous_of_discreteTopology
    (fun g m ↦ DivisiblePadicTateTwist.ext <| by
      change ((unramifiedOutsideCyclotomicChar ℓ E₁ S₁ hS₁
          (fieldTransportUnramifiedGaloisEquiv e hS g) ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val =
        ((unramifiedOutsideCyclotomicChar ℓ E₂ S₂ hS₂ g ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val
      rw [fieldTransport_unramifiedOutsideCyclotomicChar_eq])

private theorem divisibleH1EquivOfAlgEquiv_mem_sha_iff.{u, v} {ℓ : ℕ} [Fact ℓ.Prime]
    {E₁ : Type u} {E₂ : Type v} [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂]
    (e : E₁ ≃ₐ[ℚ] E₂)
    {S₁ : Set (HeightOneSpectrum (𝓞 E₁))} {S₂ : Set (HeightOneSpectrum (𝓞 E₂))}
    (hS : ∀ v : HeightOneSpectrum (𝓞 E₁),
      v ∈ S₁ ↔ HeightOneSpectrum.equivOfRingEquiv
        (NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv) v ∈ S₂)
    (hS₁ : primesAboveSet E₁ ℓ ⊆ S₁) (hS₂ : primesAboveSet E₂ ℓ ⊆ S₂) (j : ℤ)
    (c : H1 (unramifiedOutsideGaloisGroup E₁ S₁)
      (DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E₁ S₁ hS₁) j)) :
    divisibleH1EquivOfAlgEquiv e hS hS₁ hS₂ j c ∈ unramifiedOutsideTateShafarevich ℓ E₂ S₂ hS₂ j ↔
      c ∈ unramifiedOutsideTateShafarevich ℓ E₁ S₁ hS₁ j := by
  let eO : 𝓞 E₁ ≃+* 𝓞 E₂ := NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv
  let eSpec := HeightOneSpectrum.equivOfRingEquiv eO
  let eS : S₁ ≃ S₂ :=
    { toFun := fun v ↦ ⟨eSpec v.1, (hS v.1).mp v.2⟩
      invFun := fun w ↦ ⟨eSpec.symm w.1, (hS (eSpec.symm w.1)).mpr (by
        rw [eSpec.apply_symm_apply]; exact w.2)⟩
      left_inv := fun v ↦ Subtype.ext (eSpec.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (eSpec.apply_symm_apply w.1) }
  rw [mem_unramifiedOutsideTateShafarevich_iff, mem_unramifiedOutsideTateShafarevich_iff]
  rw [← eS.forall_congr_right]
  refine forall_congr' fun v ↦ ?_
  let w : S₂ := eS v
  have hvw : w.1.asIdeal = Ideal.map eO v.1.asIdeal := asIdeal_equivOfRingEquiv eO v.1
  have hval : ∀ x : E₁, w.1.valuation E₂ (e.toRingEquiv x) = v.1.valuation E₁ x := fun x ↦ by
    simpa [eO] using valuation_ringEquivOfRingEquiv (K := E₁) (K' := E₂) eO hvw x
  let e_v : v.1.adicCompletion E₁ ≃+* w.1.adicCompletion E₂ :=
    adicCompletionCongr v.1 w.1 e.toRingEquiv hval
  have hsq : (algebraMap E₂ (w.1.adicCompletion E₂)).comp e.toRingHom =
      e_v.toRingHom.comp (algebraMap E₁ (v.1.adicCompletion E₁)) :=
    RingHom.ext fun a ↦ (adicCompletionCongr_algebraMap hval a).symm
  obtain ⟨h₀, hh₀⟩ := exists_conj_absoluteGaloisGroup_map_comp
    e.toRingHom (algebraMap E₂ (w.1.adicCompletion E₂))
    (algebraMap E₁ (v.1.adicCompletion E₁)) e_v.toRingHom hsq
  let g₀ : unramifiedOutsideGaloisGroup E₁ S₁ := unramifiedOutsideMk E₁ S₁ h₀
  let φS := fieldTransportUnramifiedGaloisEquiv e hS
  let φSHom : unramifiedOutsideGaloisGroup E₂ S₂ →ₜ* unramifiedOutsideGaloisGroup E₁ S₁ := φS
  let loc₁ : Field.absoluteGaloisGroup (v.1.adicCompletion E₁) →ₜ*
      unramifiedOutsideGaloisGroup E₁ S₁ :=
    (unramifiedOutsideMk E₁ S₁).comp
      (Field.absoluteGaloisGroup.map (algebraMap E₁ (v.1.adicCompletion E₁)))
  let loc₂ : Field.absoluteGaloisGroup (w.1.adicCompletion E₂) →ₜ*
      unramifiedOutsideGaloisGroup E₂ S₂ :=
    (unramifiedOutsideMk E₂ S₂).comp
      (Field.absoluteGaloisGroup.map (algebraMap E₂ (w.1.adicCompletion E₂)))
  let φLoc : Field.absoluteGaloisGroup (w.1.adicCompletion E₂) ≃ₜ*
      Field.absoluteGaloisGroup (v.1.adicCompletion E₁) :=
    TauCeti.absoluteGaloisGroupMapEquiv e_v
  let φLocHom : Field.absoluteGaloisGroup (w.1.adicCompletion E₂) →ₜ*
      Field.absoluteGaloisGroup (v.1.adicCompletion E₁) := φLoc
  have hconj : ∀ σ : Field.absoluteGaloisGroup (w.1.adicCompletion E₂),
      (loc₁.comp φLocHom) σ = g₀⁻¹ * (φSHom.comp loc₂) σ * g₀ := by
    intro σ
    change unramifiedOutsideMk E₁ S₁ (Field.absoluteGaloisGroup.map
        (algebraMap E₁ (v.1.adicCompletion E₁)) (φLoc σ)) =
      g₀⁻¹ * φS (unramifiedOutsideMk E₂ S₂
        (Field.absoluteGaloisGroup.map (algebraMap E₂ (w.1.adicCompletion E₂)) σ)) * g₀
    rw [fieldTransport_unramifiedOutsideGaloisEquiv_mk, TauCeti.absoluteGaloisGroupMapEquiv_apply,
      TauCeti.absoluteGaloisGroupMapEquiv_apply, hh₀ σ, map_mul, map_mul, map_inv]
  let val₁ : DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E₁ S₁ hS₁) j →+
      DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ (w.1.adicCompletion E₂)) j :=
    { toFun := fun m ↦ ⟨m.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hval₁_smul : ∀ (σ : Field.absoluteGaloisGroup (w.1.adicCompletion E₂))
      (m : DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E₁ S₁ hS₁) j),
      val₁ ((φSHom.comp loc₂) σ • m) = σ • val₁ m := fun σ m ↦
    DivisiblePadicTateTwist.ext <| by
      change ((unramifiedOutsideCyclotomicChar ℓ E₁ S₁ hS₁ (φS (loc₂ σ)) ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) •
          m.val =
        ((continuousLocalCyclotomicCharacter ℓ (w.1.adicCompletion E₂) σ ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) •
          m.val
      rw [fieldTransport_unramifiedOutsideCyclotomicChar_eq]
      change ((unramifiedOutsideCyclotomicChar ℓ E₂ S₂ hS₂
          (unramifiedOutsideMk E₂ S₂
            (Field.absoluteGaloisGroup.map (algebraMap E₂ (w.1.adicCompletion E₂)) σ)) ^ j :
              ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val =
        ((continuousLocalCyclotomicCharacter ℓ (w.1.adicCompletion E₂) σ ^ j : ℤ_[ℓ]ˣ) :
          ℤ_[ℓ]) • m.val
      rw [unramifiedOutsideCyclotomicChar_mk,
        TauCeti.localCyclotomicCharacter_map, continuousLocalCyclotomicCharacter_apply]
  let u : ℤ_[ℓ]ˣ := unramifiedOutsideCyclotomicChar ℓ E₁ S₁ hS₁ g₀ ^ j
  let qHom : DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E₁ S₁ hS₁) j →+
      DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ (w.1.adicCompletion E₂)) j :=
    { toFun := fun m ↦ ⟨(u : ℤ_[ℓ]) • m.val⟩
      map_zero' := DivisiblePadicTateTwist.ext (smul_zero _)
      map_add' := fun a b ↦ DivisiblePadicTateTwist.ext (smul_add _ a.val b.val) }
  have hqf : ∀ m, qHom m = val₁ (g₀ • m) := fun _ ↦ rfl
  have hEqConj := explicitMap1_eq_of_conj _ _ _ _
    (φSHom.comp loc₂) (loc₁.comp φLocHom)
    val₁ qHom continuous_of_discreteTopology hval₁_smul g₀ hconj hqf
  let eLocH1 :
      H1 (Field.absoluteGaloisGroup (v.1.adicCompletion E₁))
        (DivisiblePadicTateTwist
          (continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion E₁)) j) ≃+
      H1 (Field.absoluteGaloisGroup (w.1.adicCompletion E₂))
        (DivisiblePadicTateTwist
          (continuousLocalCyclotomicCharacter ℓ (w.1.adicCompletion E₂)) j) :=
    explicitMap1Equiv _ _ _ _ φLoc
      { toFun := fun m ↦ ⟨m.val⟩, invFun := fun m ↦ ⟨m.val⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
      continuous_of_discreteTopology continuous_of_discreteTopology
      (fun σ m ↦ DivisiblePadicTateTwist.ext <| by
        change ((continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion E₁) (φLoc σ) ^ j :
            ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val =
          ((continuousLocalCyclotomicCharacter ℓ (w.1.adicCompletion E₂) σ ^ j : ℤ_[ℓ]ˣ) :
            ℤ_[ℓ]) • m.val
        rw [continuousLocalCyclotomicCharacter_apply, continuousLocalCyclotomicCharacter_apply,
          TauCeti.absoluteGaloisGroupMapEquiv_apply, TauCeti.localCyclotomicCharacter_map])
  let uAut :
      H1 (Field.absoluteGaloisGroup (w.1.adicCompletion E₂))
        (DivisiblePadicTateTwist
          (continuousLocalCyclotomicCharacter ℓ (w.1.adicCompletion E₂)) j) ≃+
      H1 (Field.absoluteGaloisGroup (w.1.adicCompletion E₂))
        (DivisiblePadicTateTwist
          (continuousLocalCyclotomicCharacter ℓ (w.1.adicCompletion E₂)) j) :=
    explicitMap1Equiv _ _ _ _ (ContinuousMulEquiv.refl _)
      { toFun := fun m ↦ ⟨(u : ℤ_[ℓ]) • m.val⟩
        invFun := fun m ↦ ⟨((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val⟩
        left_inv := fun m ↦ DivisiblePadicTateTwist.ext (by
          change ((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • ((u : ℤ_[ℓ]) • m.val) = m.val
          rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul])
        right_inv := fun m ↦ DivisiblePadicTateTwist.ext (by
          change (u : ℤ_[ℓ]) • (((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val) = m.val
          rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul])
        map_add' := fun a b ↦ DivisiblePadicTateTwist.ext (smul_add _ a.val b.val) }
      continuous_of_discreteTopology continuous_of_discreteTopology
      (fun σ m ↦ DivisiblePadicTateTwist.ext <| by
        change (u : ℤ_[ℓ]) •
            (((continuousLocalCyclotomicCharacter ℓ (w.1.adicCompletion E₂) σ ^ j : ℤ_[ℓ]ˣ) :
              ℤ_[ℓ]) • m.val) =
          ((continuousLocalCyclotomicCharacter ℓ (w.1.adicCompletion E₂) σ ^ j : ℤ_[ℓ]ˣ) :
            ℤ_[ℓ]) • ((u : ℤ_[ℓ]) • m.val)
        rw [smul_smul, smul_smul, mul_comm])
  have hloc₂_smul : ∀ (σ : Field.absoluteGaloisGroup (w.1.adicCompletion E₂))
      (m : DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E₂ S₂ hS₂) j),
      ({ toFun := fun x ↦ ⟨x.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
        DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E₂ S₂ hS₂) j →+
          DivisiblePadicTateTwist
            (continuousLocalCyclotomicCharacter ℓ (w.1.adicCompletion E₂)) j) (loc₂ σ • m) =
        σ • ({ toFun := fun x ↦ ⟨x.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
          DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E₂ S₂ hS₂) j →+
            DivisiblePadicTateTwist
              (continuousLocalCyclotomicCharacter ℓ (w.1.adicCompletion E₂)) j) m := fun σ m ↦
    DivisiblePadicTateTwist.ext <| by
      change ((unramifiedOutsideCyclotomicChar ℓ E₂ S₂ hS₂
          (unramifiedOutsideMk E₂ S₂
            (Field.absoluteGaloisGroup.map (algebraMap E₂ (w.1.adicCompletion E₂)) σ)) ^ j :
              ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val =
        ((continuousLocalCyclotomicCharacter ℓ (w.1.adicCompletion E₂) σ ^ j : ℤ_[ℓ]ˣ) :
          ℤ_[ℓ]) • m.val
      rw [unramifiedOutsideCyclotomicChar_mk, TauCeti.localCyclotomicCharacter_map,
        continuousLocalCyclotomicCharacter_apply]
  let idS :
      DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E₁ S₁ hS₁) j →+
        DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E₂ S₂ hS₂) j :=
    { toFun := fun x ↦ ⟨x.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hidS_smul : ∀ (g : unramifiedOutsideGaloisGroup E₂ S₂)
      (m : DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E₁ S₁ hS₁) j),
      idS (φSHom g • m) = g • idS m := fun g m ↦
    DivisiblePadicTateTwist.ext <| by
      change ((unramifiedOutsideCyclotomicChar ℓ E₁ S₁ hS₁ (φS g) ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val =
        ((unramifiedOutsideCyclotomicChar ℓ E₂ S₂ hS₂ g ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val
      rw [fieldTransport_unramifiedOutsideCyclotomicChar_eq]
  have hdiv_apply : divisibleH1EquivOfAlgEquiv e hS hS₁ hS₂ j c =
      explicitMap1 _ _ _ _ φSHom idS continuous_of_discreteTopology hidS_smul c := by
    change explicitMap1Equiv _ _ _ _ φS _ _ _ _ c = _
    exact explicitMap1Equiv_apply _ _ _ _ _ _ _ _ _ c
  have hLHS :
      explicitMap1 _ _ _ _ loc₂
          { toFun := fun x ↦ ⟨x.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
          continuous_of_discreteTopology hloc₂_smul
          (divisibleH1EquivOfAlgEquiv e hS hS₁ hS₂ j c) =
        explicitMap1 _ _ _ _ (φSHom.comp loc₂) val₁
          continuous_of_discreteTopology hval₁_smul c := by
    rw [hdiv_apply, ← AddMonoidHom.comp_apply,
      ← explicitMap1_comp (unramifiedOutsideGaloisGroup E₁ S₁) _
        (unramifiedOutsideGaloisGroup E₂ S₂) _ φSHom idS continuous_of_discreteTopology hidS_smul
        (Field.absoluteGaloisGroup (w.1.adicCompletion E₂)) _ loc₂ _
        continuous_of_discreteTopology hloc₂_smul]
    rfl
  have hqHom_smul : ∀ (σ : Field.absoluteGaloisGroup (w.1.adicCompletion E₂))
      (m : DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E₁ S₁ hS₁) j),
      qHom ((loc₁.comp φLocHom) σ • m) = σ • qHom m := fun σ m ↦ by
    calc qHom ((loc₁.comp φLocHom) σ • m)
        = val₁ (g₀ • ((loc₁.comp φLocHom) σ • m)) := hqf _
      _ = val₁ ((φSHom.comp loc₂) σ • (g₀ • m)) := by
          rw [hconj, mul_smul, mul_smul, smul_inv_smul]
      _ = σ • val₁ (g₀ • m) := hval₁_smul _ _
      _ = σ • qHom m := congrArg (σ • ·) (hqf m).symm
  have hloc₁_smul : ∀ (σ : Field.absoluteGaloisGroup (v.1.adicCompletion E₁))
      (m : DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E₁ S₁ hS₁) j),
      ({ toFun := fun x ↦ ⟨x.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
        DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E₁ S₁ hS₁) j →+
          DivisiblePadicTateTwist
            (continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion E₁)) j) (loc₁ σ • m) =
        σ • ({ toFun := fun x ↦ ⟨x.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
          DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E₁ S₁ hS₁) j →+
            DivisiblePadicTateTwist
              (continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion E₁)) j) m := fun σ m ↦
    DivisiblePadicTateTwist.ext <| by
      change ((unramifiedOutsideCyclotomicChar ℓ E₁ S₁ hS₁
          (unramifiedOutsideMk E₁ S₁
            (Field.absoluteGaloisGroup.map (algebraMap E₁ (v.1.adicCompletion E₁)) σ)) ^ j :
              ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val =
        ((continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion E₁) σ ^ j : ℤ_[ℓ]ˣ) :
          ℤ_[ℓ]) • m.val
      rw [unramifiedOutsideCyclotomicChar_mk, TauCeti.localCyclotomicCharacter_map,
        continuousLocalCyclotomicCharacter_apply]
  let idLoc :
      DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion E₁)) j →+
        DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ (w.1.adicCompletion E₂)) j :=
    { toFun := fun x ↦ ⟨x.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hidLoc_smul : ∀ (σ : Field.absoluteGaloisGroup (w.1.adicCompletion E₂))
      (m : DivisiblePadicTateTwist
        (continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion E₁)) j),
      idLoc (φLocHom σ • m) = σ • idLoc m := fun σ m ↦
    DivisiblePadicTateTwist.ext <| by
      change ((continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion E₁) (φLoc σ) ^ j :
          ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val =
        ((continuousLocalCyclotomicCharacter ℓ (w.1.adicCompletion E₂) σ ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) •
          m.val
      rw [continuousLocalCyclotomicCharacter_apply, continuousLocalCyclotomicCharacter_apply,
        TauCeti.absoluteGaloisGroupMapEquiv_apply, TauCeti.localCyclotomicCharacter_map]
  have heLoc_apply : ∀ y, eLocH1 y =
      explicitMap1 _ _ _ _ φLocHom idLoc continuous_of_discreteTopology hidLoc_smul y := fun y ↦ by
    change explicitMap1Equiv _ _ _ _ φLoc _ _ _ _ y = _
    exact explicitMap1Equiv_apply _ _ _ _ _ _ _ _ _ y
  let uMulHom :
      DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ (w.1.adicCompletion E₂)) j →+
        DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ (w.1.adicCompletion E₂)) j :=
    { toFun := fun m ↦ ⟨(u : ℤ_[ℓ]) • m.val⟩
      map_zero' := DivisiblePadicTateTwist.ext (smul_zero _)
      map_add' := fun a b ↦ DivisiblePadicTateTwist.ext (smul_add _ a.val b.val) }
  have huMul_smul : ∀ (σ : Field.absoluteGaloisGroup (w.1.adicCompletion E₂))
      (m : DivisiblePadicTateTwist
        (continuousLocalCyclotomicCharacter ℓ (w.1.adicCompletion E₂)) j),
      uMulHom (ContinuousMonoidHom.id _ σ • m) = σ • uMulHom m := fun σ m ↦
    DivisiblePadicTateTwist.ext <| by
      change (u : ℤ_[ℓ]) •
          (((continuousLocalCyclotomicCharacter ℓ (w.1.adicCompletion E₂) σ ^ j : ℤ_[ℓ]ˣ) :
            ℤ_[ℓ]) • m.val) =
        ((continuousLocalCyclotomicCharacter ℓ (w.1.adicCompletion E₂) σ ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) •
          ((u : ℤ_[ℓ]) • m.val)
      rw [smul_smul, smul_smul, mul_comm]
  have huAut_apply : ∀ y, uAut y =
      explicitMap1 _ _ _ _ (ContinuousMonoidHom.id _) uMulHom
        continuous_of_discreteTopology huMul_smul y := fun y ↦ by
    change explicitMap1Equiv _ _ _ _ (ContinuousMulEquiv.refl _) _ _ _ _ y = _
    exact explicitMap1Equiv_apply _ _ _ _ _ _ _ _ _ y
  have hRHS :
      uAut (eLocH1 (explicitMap1 _ _ _ _ loc₁
          { toFun := fun x ↦ ⟨x.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
          continuous_of_discreteTopology hloc₁_smul c)) =
        explicitMap1 _ _ _ _ (loc₁.comp φLocHom) qHom
          continuous_of_discreteTopology hqHom_smul c := by
    rw [heLoc_apply, huAut_apply, ← AddMonoidHom.comp_apply,
      ← explicitMap1_comp (Field.absoluteGaloisGroup (v.1.adicCompletion E₁)) _
        (Field.absoluteGaloisGroup (w.1.adicCompletion E₂)) _ φLocHom idLoc
        continuous_of_discreteTopology hidLoc_smul
        (Field.absoluteGaloisGroup (w.1.adicCompletion E₂)) _ (ContinuousMonoidHom.id _) uMulHom
        continuous_of_discreteTopology huMul_smul,
      ← AddMonoidHom.comp_apply,
      ← explicitMap1_comp (unramifiedOutsideGaloisGroup E₁ S₁) _
        (Field.absoluteGaloisGroup (v.1.adicCompletion E₁)) _ loc₁ _
        continuous_of_discreteTopology hloc₁_smul
        (Field.absoluteGaloisGroup (w.1.adicCompletion E₂)) _ _ _ _ _]
    refine DFunLike.congr_fun (explicitMap1_congr_of_eq _ _ _ _ _ _ _ _ ?_ ?_) c
    · ext σ; rfl
    · ext m; rfl
  rw [hLHS, ← DFunLike.congr_fun hEqConj c, ← hRHS]
  rw [AddEquiv.map_eq_zero_iff, AddEquiv.map_eq_zero_iff]

private theorem exists_pow_nsmul_h1_eq_zero.{u} {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] [CompactSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ)
    (y : H1 G (DivisiblePadicTateTwist χ j)) :
    ∃ n : ℕ, (ℓ ^ n) • y = 0 := by
  classical
  induction y using QuotientAddGroup.induction_on with
  | _ c =>
    obtain ⟨t, _, ht_fin, ht_cov⟩ :=
      (isCompact_range (mem_Z1_iff.mp c.2).1).elim_finite_subcover_image
        (c := fun z ↦ ({z} : Set (DivisiblePadicTateTwist χ j)))
        (fun z _ ↦ isOpen_discrete {z}) (fun z hz ↦ Set.mem_biUnion hz rfl)
    have hfin : (Set.range c.1).Finite := ht_fin.subset fun z hz ↦ by
      obtain ⟨w, hw, hwz⟩ := Set.mem_iUnion₂.mp (ht_cov hz)
      exact (Set.mem_singleton_iff.mp hwz) ▸ hw
    let kVal (z : DivisiblePadicTateTwist χ j) : ℕ :=
      Classical.choose (exists_pow_nsmul_padicQuotientZ z.val)
    let n : ℕ := ∑ z ∈ hfin.toFinset, kVal z
    refine ⟨n, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul]
    have hc0 : (ℓ ^ n) • c = 0 := Subtype.ext <| funext fun g ↦ by
      have hle : kVal (c.1 g) ≤ n := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (hfin.mem_toFinset.mpr ⟨g, rfl⟩)
      have hval : (((ℓ ^ n) • c : Z1 G _).1 g) = (ℓ ^ n) • c.1 g :=
        congrFun ((AddSubgroup.subtype (Z1 G _)).map_nsmul (ℓ ^ n) c) g
      rw [hval, ← Nat.sub_add_cancel hle, pow_add, mul_nsmul']
      apply DivisiblePadicTateTwist.ext
      change (ℓ ^ (n - kVal (c.1 g))) • ((ℓ ^ kVal (c.1 g)) • (c.1 g).val) = 0
      dsimp only [kVal]
      rw [Classical.choose_spec (exists_pow_nsmul_padicQuotientZ (c.1 g).val), nsmul_zero]
    rw [hc0, QuotientAddGroup.mk_zero]

private theorem addEquiv_map_smul_padicInt.{u, v} {ℓ : ℕ} [Fact ℓ.Prime]
    {M₁ : Type u} {M₂ : Type v} [AddCommGroup M₁] [Module ℤ_[ℓ] M₁]
    [AddCommGroup M₂] [Module ℤ_[ℓ] M₂]
    (e : M₁ ≃+ M₂) (htors : ∀ x : M₁, ∃ n : ℕ, (ℓ ^ n) • x = 0) (z : ℤ_[ℓ]) (x : M₁) :
    e (z • x) = z • e x := by
  obtain ⟨n, hn⟩ := htors x
  let a : ℕ := (z.toZModPow n).val
  have hker : z - (a : ℤ_[ℓ]) ∈ RingHom.ker (PadicInt.toZModPow n) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
  obtain ⟨t, ht⟩ := hker
  have hzx : z • x = a • x := by
    apply sub_eq_zero.mp
    rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], ← sub_smul, ht, mul_comm, mul_smul,
      ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hn, smul_zero]
  have hzex : z • e x = a • e x := by
    apply sub_eq_zero.mp
    rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], ← sub_smul, ht, mul_comm, mul_smul,
      ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← map_nsmul, hn, map_zero, smul_zero]
  rw [hzx, hzex, map_nsmul]

/-- Explicit $\mathbb{Z}_\ell$-linear equivalence transporting `tateShafarevichPadicMod` across
any $\mathbb{Q}$-algebra equivalence `e : E₁ ≃ₐ[ℚ] E₂` preserving the ramification locus. -/
def fieldTransportTateShaModEquiv.{u, v} {ℓ : ℕ} [Fact ℓ.Prime]
    {E₁ : Type u} {E₂ : Type v} [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂]
    (e : E₁ ≃ₐ[ℚ] E₂)
    {S₁ : Set (HeightOneSpectrum (𝓞 E₁))} {S₂ : Set (HeightOneSpectrum (𝓞 E₂))}
    (hS : ∀ v : HeightOneSpectrum (𝓞 E₁),
      v ∈ S₁ ↔ HeightOneSpectrum.equivOfRingEquiv
        (NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv) v ∈ S₂)
    (hS₁ : primesAboveSet E₁ ℓ ⊆ S₁) (hS₂ : primesAboveSet E₂ ℓ ⊆ S₂) (j : ℤ) :
    tateShafarevichPadicMod ℓ E₁ S₁ hS₁ j ≃ₗ[ℤ_[ℓ]] tateShafarevichPadicMod ℓ E₂ S₂ hS₂ j :=
  let eH := divisibleH1EquivOfAlgEquiv e hS hS₁ hS₂ j
  let eAdd : tateShafarevichPadicMod ℓ E₁ S₁ hS₁ j ≃+ tateShafarevichPadicMod ℓ E₂ S₂ hS₂ j :=
    { toFun := fun x ↦ ⟨eH x.1, (divisibleH1EquivOfAlgEquiv_mem_sha_iff e hS hS₁ hS₂ j x.1).mpr x.2⟩
      invFun := fun y ↦ ⟨eH.symm y.1,
        (divisibleH1EquivOfAlgEquiv_mem_sha_iff e hS hS₁ hS₂ j (eH.symm y.1)).mp (by
          rw [eH.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x ↦ Subtype.ext (eH.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eH.apply_symm_apply y.1)
      map_add' := fun x₁ x₂ ↦ Subtype.ext (eH.map_add x₁.1 x₂.1) }
  { toAddEquiv := eAdd
    map_smul' := addEquiv_map_smul_padicInt eAdd fun x ↦ by
      obtain ⟨n, hn⟩ := exists_pow_nsmul_h1_eq_zero
        (unramifiedOutsideCyclotomicChar ℓ E₁ S₁ hS₁) j x.1
      exact ⟨n, Subtype.ext hn⟩ }

/-- Explicit $\mathbb{Z}_\ell$-linear equivalence transporting `galDivisiblePadicH1` across any
$\mathbb{Q}$-algebra equivalence `e : E₁ ≃ₐ[ℚ] E₂`. -/
def fieldTransportGalDivisibleH1Equiv.{u, v} {ℓ : ℕ} [Fact ℓ.Prime]
    {E₁ : Type u} {E₂ : Type v} [Field E₁] [Algebra ℚ E₁] [Field E₂] [Algebra ℚ E₂]
    (e : E₁ ≃ₐ[ℚ] E₂) (j : ℤ) :
    galDivisiblePadicH1 ℓ E₁ j ≃ₗ[ℤ_[ℓ]] galDivisiblePadicH1 ℓ E₂ j :=
  let φ := TauCeti.absoluteGaloisGroupMapEquiv e.toRingEquiv
  let eH : galDivisiblePadicH1 ℓ E₁ j ≃+ galDivisiblePadicH1 ℓ E₂ j :=
    explicitMap1Equiv _ _ _ _ φ
      { toFun := fun m ↦ ⟨m.val⟩, invFun := fun m ↦ ⟨m.val⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
      continuous_of_discreteTopology continuous_of_discreteTopology
      (fun g m ↦ DivisiblePadicTateTwist.ext <| by
        change ((continuousLocalCyclotomicCharacter ℓ E₁ (φ g) ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val =
          ((continuousLocalCyclotomicCharacter ℓ E₂ g ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val
        rw [continuousLocalCyclotomicCharacter_apply, continuousLocalCyclotomicCharacter_apply,
          TauCeti.absoluteGaloisGroupMapEquiv_apply, TauCeti.localCyclotomicCharacter_map])
  { toAddEquiv := eH
    map_smul' := addEquiv_map_smul_padicInt eH
      (exists_pow_nsmul_h1_eq_zero (continuousLocalCyclotomicCharacter ℓ E₁) j) }

/-- Exact commutation of `galInflationLinearMap` with the field-transport equivalences on
`tateShafarevichPadicMod` and `galDivisiblePadicH1`. -/
theorem fieldTransport_galInflation_comm.{u, v} {ℓ : ℕ} [Fact ℓ.Prime]
    {E₁ : Type u} {E₂ : Type v} [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂]
    (e : E₁ ≃ₐ[ℚ] E₂)
    {S₁ : Set (HeightOneSpectrum (𝓞 E₁))} {S₂ : Set (HeightOneSpectrum (𝓞 E₂))}
    (hS : ∀ v : HeightOneSpectrum (𝓞 E₁),
      v ∈ S₁ ↔ HeightOneSpectrum.equivOfRingEquiv
        (NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv) v ∈ S₂)
    (hS₁ : primesAboveSet E₁ ℓ ⊆ S₁) (hS₂ : primesAboveSet E₂ ℓ ⊆ S₂) (j : ℤ)
    (x : tateShafarevichPadicMod ℓ E₁ S₁ hS₁ j) :
    fieldTransportGalDivisibleH1Equiv e j (galInflationLinearMap ℓ E₁ S₁ hS₁ j x) =
      galInflationLinearMap ℓ E₂ S₂ hS₂ j
        (fieldTransportTateShaModEquiv e hS hS₁ hS₂ j x) := by
  let φHom : Field.absoluteGaloisGroup E₂ →ₜ* Field.absoluteGaloisGroup E₁ :=
    TauCeti.absoluteGaloisGroupMapEquiv e.toRingEquiv
  let φSHom : unramifiedOutsideGaloisGroup E₂ S₂ →ₜ* unramifiedOutsideGaloisGroup E₁ S₁ :=
    fieldTransportUnramifiedGaloisEquiv e hS
  let GS₁ := unramifiedOutsideGaloisGroup E₁ S₁
  let MS₁ := DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E₁ S₁ hS₁) j
  let GE₁ := Field.absoluteGaloisGroup E₁
  let ME₁ := DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E₁) j
  let GS₂ := unramifiedOutsideGaloisGroup E₂ S₂
  let MS₂ := DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E₂ S₂ hS₂) j
  let GE₂ := Field.absoluteGaloisGroup E₂
  let ME₂ := DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E₂) j
  change (explicitMap1Equiv GE₁ ME₁ GE₂ ME₂ (TauCeti.absoluteGaloisGroupMapEquiv e.toRingEquiv)
      { toFun := fun m ↦ ⟨m.val⟩, invFun := fun m ↦ ⟨m.val⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
      continuous_of_discreteTopology continuous_of_discreteTopology _)
      (explicitMap1 GS₁ MS₁ GE₁ ME₁ (unramifiedOutsideMk E₁ S₁) (inflationCoeffHom hS₁ j)
        continuous_of_discreteTopology (inflationCoeffHom_smul hS₁ j) x.1) =
    explicitMap1 GS₂ MS₂ GE₂ ME₂ (unramifiedOutsideMk E₂ S₂) (inflationCoeffHom hS₂ j)
      continuous_of_discreteTopology (inflationCoeffHom_smul hS₂ j)
      ((explicitMap1Equiv GS₁ MS₁ GS₂ MS₂ (fieldTransportUnramifiedGaloisEquiv e hS)
        { toFun := fun m ↦ ⟨m.val⟩, invFun := fun m ↦ ⟨m.val⟩,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
        continuous_of_discreteTopology continuous_of_discreteTopology _) x.1)
  rw [explicitMap1Equiv_apply, explicitMap1Equiv_apply]
  exact explicitMap1_explicitMap1_of_comp_eq GS₁ MS₁ GE₁ ME₁
    (unramifiedOutsideMk E₁ S₁) (inflationCoeffHom hS₁ j) continuous_of_discreteTopology
    (inflationCoeffHom_smul hS₁ j) GE₂ ME₂ φHom
    { toFun := fun m ↦ ⟨m.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    continuous_of_discreteTopology _
    (H' := GS₂) (N' := MS₂) φSHom
    { toFun := fun m ↦ ⟨m.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    continuous_of_discreteTopology _
    (unramifiedOutsideMk E₂ S₂) (inflationCoeffHom hS₂ j) continuous_of_discreteTopology
    (inflationCoeffHom_smul hS₂ j)
    (ContinuousMonoidHom.ext fun g ↦ (fieldTransport_unramifiedOutsideGaloisEquiv_mk e hS g).symm)
    rfl x.1

/-- Exact commutation of the conjugate-self-dual involution `cmConjGalH1` with the global $H^1$
field-transport isomorphism `fieldTransportGalDivisibleH1Equiv`. -/
theorem fieldTransport_cmConjGalH1_comm.{u, v} {ℓ : ℕ} [Fact ℓ.Prime]
    {E₁ : Type u} {E₂ : Type v}
    [Field E₁] [NumberField E₁] [IsCMField E₁] [Field E₂] [NumberField E₂] [IsCMField E₂]
    (e : E₁ ≃ₐ[ℚ] E₂) (e_wt : ℕ) (x : galDivisiblePadicH1 ℓ E₁ (-(e_wt : ℤ))) :
    fieldTransportGalDivisibleH1Equiv e (-(e_wt : ℤ)) (cmConjGalH1 ℓ E₁ e_wt x) =
      cmConjGalH1 ℓ E₂ e_wt (fieldTransportGalDivisibleH1Equiv e (-(e_wt : ℤ)) x) := by
  let eBar : AlgebraicClosure E₁ ≃+* AlgebraicClosure E₂ := algClosureEquiv e.toRingEquiv
  let φ := TauCeti.absoluteGaloisGroupMapEquiv e.toRingEquiv
  let φHom : Field.absoluteGaloisGroup E₂ →ₜ* Field.absoluteGaloisGroup E₁ := φ
  let c₁ := cmGalLift E₁
  let c₂ := cmGalLift E₂
  let h₁ : Field.absoluteGaloisGroup E₁ :=
    { c₁.toRingEquiv.trans (eBar.trans (c₂.symm.toRingEquiv.trans eBar.symm)) with
      commutes' := fun a ↦ by
        change eBar.symm (c₂.symm (eBar (c₁ (algebraMap E₁ (AlgebraicClosure E₁) a)))) =
          algebraMap E₁ (AlgebraicClosure E₁) a
        rw [cmGalLift_algebraMap E₁ a, algClosureEquiv_algebraMap,
          AlgEquiv.coe_toRingEquiv, fieldTransport_complexConj_comm e a,
          cmGalLift_symm_algebraMap E₂, IsCMField.complexConj_apply_apply E₂]
        have ha : algebraMap E₂ (AlgebraicClosure E₂) (e a) =
            eBar (algebraMap E₁ (AlgebraicClosure E₁) a) :=
          (algClosureEquiv_algebraMap e.toRingEquiv a).symm
        rw [ha, eBar.symm_apply_apply] }
  have hconj : ∀ g : Field.absoluteGaloisGroup E₂,
      ((cmConjGalContHom E₁).comp φHom) g =
        h₁⁻¹ * (φHom.comp (cmConjGalContHom E₂)) g * h₁ := by
    intro g
    apply AlgEquiv.ext
    intro y
    change c₁.symm (DFunLike.coe (F := Gal(AlgebraicClosure E₁/E₁)) (φ g) (c₁ y)) =
      c₁.symm (eBar.symm (c₂ (eBar (DFunLike.coe (F := Gal(AlgebraicClosure E₁/E₁))
        (φ (cmConjGalContHom E₂ g)) (eBar.symm (c₂.symm (eBar (c₁ y))))))))
    rw [algClosureEquiv_commutes_mapEquiv]
    change c₁.symm (DFunLike.coe (F := Gal(AlgebraicClosure E₁/E₁)) (φ g) (c₁ y)) =
      c₁.symm (eBar.symm (c₂ (c₂.symm (DFunLike.coe (F := Gal(AlgebraicClosure E₂/E₂)) g
        (c₂ (eBar (eBar.symm (c₂.symm (eBar (c₁ y))))))))))
    rw [eBar.apply_symm_apply, c₂.apply_symm_apply, c₂.apply_symm_apply,
      ← algClosureEquiv_commutes_mapEquiv e.toRingEquiv g (c₁ y), eBar.symm_apply_apply]
  have hcyc_h₁ : localCyclotomicCharacter ℓ E₁ h₁ = 1 := by
    rw [localCyclotomicCharacter_apply]
    let c₂Pull : AlgebraicClosure E₁ ≃+* AlgebraicClosure E₁ :=
      eBar.trans (c₂.symm.toRingEquiv.trans eBar.symm)
    let h₁Gal : Gal(AlgebraicClosure E₁/E₁) := h₁
    have hre : h₁Gal.toRingEquiv = c₂Pull * c₁.toRingEquiv := RingEquiv.ext fun _ ↦ rfl
    change cyclotomicCharacter (AlgebraicClosure E₁) ℓ h₁Gal.toRingEquiv = 1
    rw [hre, map_mul]
    have hc₂Pull : cyclotomicCharacter (AlgebraicClosure E₁) ℓ c₂Pull = -1 := by
      have heq := TauCeti.cyclotomicCharacter_eq_of_injective ℓ (f := eBar.toRingHom)
        eBar.injective (g := c₂Pull) (h := c₂.symm.toRingEquiv)
        (fun _ t _ ↦ (eBar.apply_symm_apply (c₂.symm (eBar t))).symm)
        (fun hB i ↦ let ⟨ζ, hζ⟩ := hB i; ⟨eBar.symm ζ, hζ.map_of_injective eBar.symm.injective⟩)
      rw [← heq]
      have hinv : c₂.symm.toRingEquiv = c₂.toRingEquiv⁻¹ := RingEquiv.ext fun _ ↦ rfl
      rw [hinv, map_inv, cyclotomicCharacter_cmGalLift ℓ E₂]
      exact Units.ext (by norm_num)
    rw [hc₂Pull, cyclotomicCharacter_cmGalLift ℓ E₁]
    exact Units.ext (by norm_num)
  let idVal :
      DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E₁) (-(e_wt : ℤ)) →+
        DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E₂) (-(e_wt : ℤ)) :=
    { toFun := fun m ↦ ⟨m.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hidVal_smul : ∀ (g : Field.absoluteGaloisGroup E₂)
      (m : DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E₁) (-(e_wt : ℤ))),
      idVal ((φHom.comp (cmConjGalContHom E₂)) g • m) = g • idVal m :=
    fun g m ↦ DivisiblePadicTateTwist.ext <| by
      change ((continuousLocalCyclotomicCharacter ℓ E₁ (φ (cmConjGalContHom E₂ g)) ^
          (-(e_wt : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val =
        ((continuousLocalCyclotomicCharacter ℓ E₂ g ^ (-(e_wt : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val
      rw [continuousLocalCyclotomicCharacter_apply, continuousLocalCyclotomicCharacter_apply,
        TauCeti.absoluteGaloisGroupMapEquiv_apply, TauCeti.localCyclotomicCharacter_map,
        localCyclotomicCharacter_cmConjGalContHom]
  have hh₁_act : ∀ m :
      DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E₁) (-(e_wt : ℤ)),
      idVal m = idVal (h₁ • m) := fun m ↦ DivisiblePadicTateTwist.ext <| by
    change m.val = ((continuousLocalCyclotomicCharacter ℓ E₁ h₁ ^ (-(e_wt : ℤ)) : ℤ_[ℓ]ˣ) :
      ℤ_[ℓ]) • m.val
    rw [continuousLocalCyclotomicCharacter_apply, hcyc_h₁, one_zpow, Units.val_one, one_smul]
  have hEqConj := explicitMap1_eq_of_conj _ _ _ _
    (φHom.comp (cmConjGalContHom E₂)) ((cmConjGalContHom E₁).comp φHom)
    idVal idVal continuous_of_discreteTopology hidVal_smul h₁ hconj hh₁_act
  have hidVal_smul' : ∀ (g : Field.absoluteGaloisGroup E₂)
      (m : DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E₁) (-(e_wt : ℤ))),
      idVal (((cmConjGalContHom E₁).comp φHom) g • m) = g • idVal m :=
    fun g m ↦ DivisiblePadicTateTwist.ext <| by
      change ((continuousLocalCyclotomicCharacter ℓ E₁ (cmConjGalContHom E₁ (φ g)) ^
          (-(e_wt : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val =
        ((continuousLocalCyclotomicCharacter ℓ E₂ g ^ (-(e_wt : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val
      rw [continuousLocalCyclotomicCharacter_apply, continuousLocalCyclotomicCharacter_apply,
        localCyclotomicCharacter_cmConjGalContHom,
        TauCeti.absoluteGaloisGroupMapEquiv_apply, TauCeti.localCyclotomicCharacter_map]
  have hφ_smul : ∀ (g : Field.absoluteGaloisGroup E₂)
      (m : DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E₁) (-(e_wt : ℤ))),
      idVal (φHom g • m) = g • idVal m := fun g m ↦ DivisiblePadicTateTwist.ext <| by
    change ((continuousLocalCyclotomicCharacter ℓ E₁ (φ g) ^ (-(e_wt : ℤ)) : ℤ_[ℓ]ˣ) :
        ℤ_[ℓ]) • m.val =
      ((continuousLocalCyclotomicCharacter ℓ E₂ g ^ (-(e_wt : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val
    rw [continuousLocalCyclotomicCharacter_apply, continuousLocalCyclotomicCharacter_apply,
      TauCeti.absoluteGaloisGroupMapEquiv_apply, TauCeti.localCyclotomicCharacter_map]
  have hgal_apply : ∀ y : galDivisiblePadicH1 ℓ E₁ (-(e_wt : ℤ)),
      fieldTransportGalDivisibleH1Equiv e (-(e_wt : ℤ)) y =
        explicitMap1 (Field.absoluteGaloisGroup E₁)
          (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E₁) (-(e_wt : ℤ)))
          (Field.absoluteGaloisGroup E₂)
          (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E₂) (-(e_wt : ℤ)))
          φHom idVal continuous_of_discreteTopology hφ_smul y := fun y ↦ by
    dsimp only [fieldTransportGalDivisibleH1Equiv]
    change (explicitMap1Equiv (Field.absoluteGaloisGroup E₁)
        (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E₁) (-(e_wt : ℤ)))
        (Field.absoluteGaloisGroup E₂)
        (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E₂) (-(e_wt : ℤ)))
        φ
        { toFun := fun m ↦ ⟨m.val⟩, invFun := fun m ↦ ⟨m.val⟩,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
        continuous_of_discreteTopology continuous_of_discreteTopology hφ_smul) y = _
    exact explicitMap1Equiv_apply _ _ _ _ _ _ _ _ _ y
  let xH : H1 (Field.absoluteGaloisGroup E₁)
      (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E₁) (-(e_wt : ℤ))) := x
  have hLHS :
      fieldTransportGalDivisibleH1Equiv e (-(e_wt : ℤ)) (cmConjGalH1 ℓ E₁ e_wt x) =
        explicitMap1 _ _ _ _ ((cmConjGalContHom E₁).comp φHom) idVal
          continuous_of_discreteTopology hidVal_smul' xH := by
    rw [hgal_apply]
    change explicitMap1 _ _ _ _ φHom idVal continuous_of_discreteTopology hφ_smul
        (explicitMap1 _ _ _ _ (cmConjGalContHom E₁) (cmConjCoeffHom ℓ E₁ e_wt)
          continuous_of_discreteTopology (cmConjGal_hequiv ℓ E₁ e_wt) xH) = _
    rw [← AddMonoidHom.comp_apply,
      ← explicitMap1_comp (Field.absoluteGaloisGroup E₁) _ (Field.absoluteGaloisGroup E₁) _
        (cmConjGalContHom E₁) (cmConjCoeffHom ℓ E₁ e_wt) continuous_of_discreteTopology
        (cmConjGal_hequiv ℓ E₁ e_wt) (Field.absoluteGaloisGroup E₂) _ φHom idVal
        continuous_of_discreteTopology hφ_smul]
    refine DFunLike.congr_fun (explicitMap1_congr_of_eq _ _ _ _ _ _ _ _ rfl ?_) xH
    ext m
    change ((cmConjCoeffHom ℓ E₁ e_wt) m).val = m.val
    rw [cmConjCoeffHom_apply]
  have hRHS :
      cmConjGalH1 ℓ E₂ e_wt (fieldTransportGalDivisibleH1Equiv e (-(e_wt : ℤ)) x) =
        explicitMap1 _ _ _ _ (φHom.comp (cmConjGalContHom E₂)) idVal
          continuous_of_discreteTopology hidVal_smul xH := by
    rw [hgal_apply]
    change explicitMap1 _ _ _ _ (cmConjGalContHom E₂) (cmConjCoeffHom ℓ E₂ e_wt)
        continuous_of_discreteTopology (cmConjGal_hequiv ℓ E₂ e_wt)
        (explicitMap1 _ _ _ _ φHom idVal continuous_of_discreteTopology hφ_smul xH) = _
    rw [← AddMonoidHom.comp_apply,
      ← explicitMap1_comp (Field.absoluteGaloisGroup E₁) _ (Field.absoluteGaloisGroup E₂) _
        φHom idVal continuous_of_discreteTopology hφ_smul (Field.absoluteGaloisGroup E₂) _
        (cmConjGalContHom E₂) (cmConjCoeffHom ℓ E₂ e_wt) continuous_of_discreteTopology
        (cmConjGal_hequiv ℓ E₂ e_wt)]
    refine DFunLike.congr_fun (explicitMap1_congr_of_eq _ _ _ _ _ _ _ _ rfl ?_) xH
    ext m
    change ((cmConjCoeffHom ℓ E₂ e_wt) (idVal m)).val = (idVal m).val
    rw [cmConjCoeffHom_apply]
  rw [hLHS, hRHS]
  exact DFunLike.congr_fun hEqConj xH

/-- Explicit $\mathbb{Z}_\ell$-linear equivalence transporting
`Automorphic.CongruenceIdeal.plusTateShafarevich` across any $\mathbb{Q}$-algebra equivalence
`e : E₁ ≃ₐ[ℚ] E₂` between CM number fields (arbitrary universes `u, v`). -/
def fieldTransportPlusShaEquiv.{u, v} {ℓ : ℕ} [Fact ℓ.Prime]
    {E₁ : Type u} {E₂ : Type v}
    [Field E₁] [NumberField E₁] [IsCMField E₁] [Field E₂] [NumberField E₂] [IsCMField E₂]
    (e : E₁ ≃ₐ[ℚ] E₂)
    {S₁ : Set (HeightOneSpectrum (𝓞 E₁))} {S₂ : Set (HeightOneSpectrum (𝓞 E₂))}
    (hS : ∀ v : HeightOneSpectrum (𝓞 E₁),
      v ∈ S₁ ↔ HeightOneSpectrum.equivOfRingEquiv
        (NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv) v ∈ S₂)
    (hS₁ : primesAboveSet E₁ ℓ ⊆ S₁) (hS₂ : primesAboveSet E₂ ℓ ⊆ S₂) (e_wt : ℕ) :
    plusTateShafarevich ℓ E₁ S₁ hS₁ e_wt ≃ₗ[ℤ_[ℓ]] plusTateShafarevich ℓ E₂ S₂ hS₂ e_wt :=
  let eMod := fieldTransportTateShaModEquiv e hS hS₁ hS₂ (-(e_wt : ℤ))
  let eH1 := fieldTransportGalDivisibleH1Equiv e (-(e_wt : ℤ))
  have hmem : ∀ x : tateShafarevichPadicMod ℓ E₁ S₁ hS₁ (-(e_wt : ℤ)),
      eMod x ∈ plusTateShafarevich ℓ E₂ S₂ hS₂ e_wt ↔
        x ∈ plusTateShafarevich ℓ E₁ S₁ hS₁ e_wt := fun x ↦ by
    rw [mem_plusTateShafarevich_iff, mem_plusTateShafarevich_iff,
      ← fieldTransport_galInflation_comm e hS hS₁ hS₂ (-(e_wt : ℤ)) x,
      ← fieldTransport_cmConjGalH1_comm e e_wt]
    exact eH1.injective.eq_iff
  { toFun := fun x ↦ ⟨eMod x.1, (hmem x.1).mpr x.2⟩
    invFun := fun y ↦ ⟨eMod.symm y.1, (hmem (eMod.symm y.1)).mp (by
      rw [eMod.apply_symm_apply]; exact y.2)⟩
    left_inv := fun x ↦ Subtype.ext (eMod.symm_apply_apply x.1)
    right_inv := fun y ↦ Subtype.ext (eMod.apply_symm_apply y.1)
    map_add' := fun x₁ x₂ ↦ Subtype.ext (eMod.map_add x₁.1 x₂.1)
    map_smul' := fun r x ↦ Subtype.ext (eMod.map_smul r x.1) }

/-- Exact invariance of `Finite`, `Module.length ℤ_[ℓ]`, `Module.length ℤ_[ℓ] < ⊤`, and
`ENat.toNat (Module.length ℤ_[ℓ] ...)` on `plusTateShafarevich` across `e : E₁ ≃ₐ[ℚ] E₂`. -/
theorem fieldTransport_plusTateShafarevich_invariants.{u, v} {ℓ : ℕ} [Fact ℓ.Prime]
    {E₁ : Type u} {E₂ : Type v}
    [Field E₁] [NumberField E₁] [IsCMField E₁] [Field E₂] [NumberField E₂] [IsCMField E₂]
    (e : E₁ ≃ₐ[ℚ] E₂)
    {S₁ : Set (HeightOneSpectrum (𝓞 E₁))} {S₂ : Set (HeightOneSpectrum (𝓞 E₂))}
    (hS : ∀ v : HeightOneSpectrum (𝓞 E₁),
      v ∈ S₁ ↔ HeightOneSpectrum.equivOfRingEquiv
        (NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv) v ∈ S₂)
    (hS₁ : primesAboveSet E₁ ℓ ⊆ S₁) (hS₂ : primesAboveSet E₂ ℓ ⊆ S₂) (e_wt : ℕ) :
    let P₁ := plusTateShafarevich ℓ E₁ S₁ hS₁ e_wt
    let P₂ := plusTateShafarevich ℓ E₂ S₂ hS₂ e_wt
    (Finite P₁ ↔ Finite P₂) ∧
      Module.length ℤ_[ℓ] P₁ = Module.length ℤ_[ℓ] P₂ ∧
      (Module.length ℤ_[ℓ] P₁ < ⊤ ↔ Module.length ℤ_[ℓ] P₂ < ⊤) ∧
      ENat.toNat (Module.length ℤ_[ℓ] P₁) = ENat.toNat (Module.length ℤ_[ℓ] P₂) := by
  let eP := fieldTransportPlusShaEquiv e hS hS₁ hS₂ e_wt
  have hlen : Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E₁ S₁ hS₁ e_wt) =
      Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E₂ S₂ hS₂ e_wt) :=
    eP.length_eq
  exact ⟨Equiv.finite_iff eP.toEquiv, hlen, by rw [hlen], congrArg ENat.toNat hlen⟩

end PlusTateShafarevichTransport

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
