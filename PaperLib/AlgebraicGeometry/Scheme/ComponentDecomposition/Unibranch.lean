module

public import TauCeti.AlgebraicGeometry.Scheme.Unibranch

import PaperLib.RingTheory.Henselization.Normal.Basic
import PaperLib.RingTheory.Henselization.Normal.Unibranch
import PaperLib.RingTheory.Henselization.Normal.Witness
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk

/-!
# Unibranch and Geometrically Unibranch Schemes

This module develops the Zariski-local theory of unibranch and geometrically unibranch schemes:
unique minimal primes and ring-isomorphism invariance of unibranch and geometrically unibranch
local rings, the pointwise and global scheme predicates `Scheme.IsUnibranchAt` and `IsUnibranch`,
open-immersion, open-cover, `Spec`, and `affineOpens` characterizations of both `IsUnibranch` and
`IsGeometricallyUnibranch`, and irreducibility and integrality of connected locally Noetherian
unibranch and normal schemes.

## Main declarations

* `IsLocalRing.IsUnibranch.isPrime_nilradical`,
  `IsLocalRing.IsUnibranch.minimalPrimes_eq_singleton_nilradical`,
  `IsLocalRing.IsUnibranch.uniqueMinimalPrimes`.
* `IsLocalRing.IsUnibranch.of_ringEquiv`,
  `IsLocalRing.IsGeometricallyUnibranch.of_ringEquiv`,
  `IsLocalRing.isGeometricallyUnibranch_congr`.
* `AlgebraicGeometry.Scheme.IsUnibranchAt`, `AlgebraicGeometry.IsUnibranch`,
  `AlgebraicGeometry.IsUnibranch.isUnibranch_stalk`,
  `AlgebraicGeometry.IsGeometricallyUnibranch.toIsUnibranch`,
  `AlgebraicGeometry.IsUnibranch.of_isOpenImmersion`,
  `AlgebraicGeometry.IsGeometricallyUnibranch.of_isOpenImmersion`,
  `AlgebraicGeometry.isUnibranch_iff_openCover`,
  `AlgebraicGeometry.isGeometricallyUnibranch_iff_openCover`,
  `AlgebraicGeometry.isUnibranch_Spec_iff`,
  `AlgebraicGeometry.isGeometricallyUnibranch_Spec_iff`,
  `AlgebraicGeometry.isUnibranch_iff_forall_affineOpens`,
  `AlgebraicGeometry.isGeometricallyUnibranch_iff_forall_affineOpens`,
  `AlgebraicGeometry.IsUnibranch.irreducibleSpace`,
  `AlgebraicGeometry.IsUnibranch.isIntegral`,
  `AlgebraicGeometry.isIntegral_of_connected_of_isNormalScheme`.
-/

public section

universe u

namespace IsLocalRing

section MinimalPrime

variable (A : Type*) [CommRing A] [IsUnibranch A]

/-- In a unibranch commutative ring `A`, the nilradical `nilradical A` is a prime ideal. -/
theorem IsUnibranch.isPrime_nilradical : (nilradical A).IsPrime :=
  (Ideal.Quotient.isDomain_iff_prime (nilradical A)).mp inferInstance

/-- In a unibranch commutative ring `A`, the nilradical is the unique minimal prime ideal. -/
theorem IsUnibranch.minimalPrimes_eq_singleton_nilradical : minimalPrimes A = {nilradical A} := by
  have : (nilradical A).IsPrime := IsUnibranch.isPrime_nilradical A
  have hrad : (⊥ : Ideal A).radical = nilradical A := rfl
  change (⊥ : Ideal A).minimalPrimes = {nilradical A}
  rw [← Ideal.radical_minimalPrimes, hrad]
  exact Ideal.minimalPrimes_eq_subsingleton_self

namespace IsUnibranch

/-- A unibranch commutative ring `A` has a unique minimal prime ideal, namely `nilradical A`. -/
instance uniqueMinimalPrimes : Unique (minimalPrimes A) where
  default := ⟨nilradical A,
    (minimalPrimes_eq_singleton_nilradical A).symm ▸ Set.mem_singleton _⟩
  uniq p := Subtype.ext <| Set.mem_singleton_iff.mp <|
    minimalPrimes_eq_singleton_nilradical A ▸ p.2

end IsUnibranch

end MinimalPrime

section RingEquiv

private lemma isPurelyInseparable_of_ringEquiv {F₁ E₁ F₂ E₂ : Type*}
    [Field F₁] [Field E₁] [Algebra F₁ E₁] [Field F₂] [Field E₂] [Algebra F₂ E₂]
    (eF : F₁ ≃+* F₂) (eE : E₁ ≃+* E₂)
    (hcomm : ∀ x : F₁, eE (algebraMap F₁ E₁ x) = algebraMap F₂ E₂ (eF x))
    [h : IsPurelyInseparable F₁ E₁] : IsPurelyInseparable F₂ E₂ := by
  obtain ⟨q, _⟩ := ExpChar.exists F₁
  have : ExpChar F₂ q := expChar_of_injective_ringHom eF.toRingHom.injective q
  rw [isPurelyInseparable_iff_pow_mem F₁ q] at h
  rw [isPurelyInseparable_iff_pow_mem F₂ q]
  intro x
  obtain ⟨n, y, hy⟩ := h (eE.symm x)
  exact ⟨n, eF y, by rw [← hcomm, ← eE.eq_symm_apply, map_pow, hy]⟩

private noncomputable def integralClosureReductionEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) :
    integralClosure (A ⧸ nilradical A) (FractionRing (A ⧸ nilradical A)) ≃+*
      integralClosure (B ⧸ nilradical B) (FractionRing (B ⧸ nilradical B)) := by
  let eRed : A ⧸ nilradical A ≃+* B ⧸ nilradical B := e.quotientNilradical
  let eFrac : FractionRing (A ⧸ nilradical A) ≃+* FractionRing (B ⧸ nilradical B) :=
    IsFractionRing.ringEquivOfRingEquiv
      (K := FractionRing (A ⧸ nilradical A)) (L := FractionRing (B ⧸ nilradical B)) eRed
  have hcomp : (algebraMap (B ⧸ nilradical B) (FractionRing (B ⧸ nilradical B))).comp
      eRed.toRingHom = eFrac.toRingHom.comp
        (algebraMap (A ⧸ nilradical A) (FractionRing (A ⧸ nilradical A))) :=
    RingHom.ext fun x ↦ (IsFractionRing.ringEquivOfRingEquiv_algebraMap eRed x).symm
  have hcompSymm : (algebraMap (A ⧸ nilradical A) (FractionRing (A ⧸ nilradical A))).comp
      eRed.symm.toRingHom = eFrac.symm.toRingHom.comp
        (algebraMap (B ⧸ nilradical B) (FractionRing (B ⧸ nilradical B))) :=
    RingHom.ext fun y ↦ (IsFractionRing.ringEquivOfRingEquiv_algebraMap eRed.symm y).symm
  exact
    { toFun := fun x ↦ ⟨eFrac x.1, x.2.map_of_comp_eq eRed.toRingHom eFrac.toRingHom hcomp⟩
      invFun := fun y ↦
        ⟨eFrac.symm y.1, y.2.map_of_comp_eq eRed.symm.toRingHom eFrac.symm.toRingHom hcompSymm⟩
      left_inv := fun x ↦ Subtype.ext (eFrac.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eFrac.apply_symm_apply y.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul eFrac x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add eFrac x.1 y.1) }

private lemma integralClosureReductionEquiv_algebraMap {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (a : A) :
    integralClosureReductionEquiv e (algebraMap A _ a) = algebraMap B _ (e a) :=
  Subtype.ext <| (IsFractionRing.ringEquivOfRingEquiv_algebraMap e.quotientNilradical
    (Ideal.Quotient.mk (nilradical A) a)).trans <|
      congrArg (algebraMap (B ⧸ nilradical B) (FractionRing (B ⧸ nilradical B)))
        (e.quotientNilradical_apply_mk a)

/-- The unibranch property of commutative rings transfers forward along a ring isomorphism. -/
theorem IsUnibranch.of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) [IsUnibranch A] : IsUnibranch B :=
  (isUnibranch_congr e).mp inferInstance

/-- The geometrically unibranch property of local rings transfers forward along a ring
isomorphism. -/
theorem IsGeometricallyUnibranch.of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) [IsGeometricallyUnibranch A] :
    IsGeometricallyUnibranch B := by
  have : IsUnibranch B := IsUnibranch.of_ringEquiv e
  let f := integralClosureReductionEquiv e
  refine { toIsUnibranch := this, isPurelyInseparable := ?_ }
  refine isPurelyInseparable_of_ringEquiv (ResidueField.mapEquiv e) (ResidueField.mapEquiv f) ?_
  intro x; obtain ⟨a, rfl⟩ := residue_surjective x
  change (ResidueField.mapEquiv f) (ResidueField.map (algebraMap A _) (residue A a)) =
    ResidueField.map (algebraMap B _) ((ResidueField.mapEquiv e) (residue A a))
  simp only [ResidueField.mapEquiv_apply, ResidueField.map_residue]
  exact congrArg _ (integralClosureReductionEquiv_algebraMap e a)

/-- Ring-isomorphism invariance of `IsLocalRing.IsGeometricallyUnibranch`. -/
theorem isGeometricallyUnibranch_congr {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) :
    IsGeometricallyUnibranch A ↔ IsGeometricallyUnibranch B :=
  ⟨fun _ ↦ IsGeometricallyUnibranch.of_ringEquiv e,
    fun _ ↦ IsGeometricallyUnibranch.of_ringEquiv e.symm⟩

end RingEquiv

end IsLocalRing

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry

/-- A scheme `X` is *unibranch at* `x` if its stalk `𝒪_{X, x}` is a unibranch local ring. -/
@[expose] def Scheme.IsUnibranchAt (X : Scheme.{u}) (x : X) : Prop :=
  IsLocalRing.IsUnibranch (X.presheaf.stalk x)

/-- Definitional equality for `Scheme.IsUnibranchAt`. -/
theorem Scheme.isUnibranchAt_def (X : Scheme.{u}) (x : X) :
    X.IsUnibranchAt x = IsLocalRing.IsUnibranch (X.presheaf.stalk x) := rfl

/-- A scheme `X` is unibranch at `x` if and only if its stalk `𝒪_{X, x}` is a unibranch
local ring. -/
@[simp, grind =]
theorem Scheme.isUnibranchAt_iff {X : Scheme.{u}} {x : X} :
    X.IsUnibranchAt x ↔ IsLocalRing.IsUnibranch (X.presheaf.stalk x) := Iff.rfl

/-- Every point at which a scheme is geometrically unibranch is also unibranch. -/
theorem Scheme.IsGeometricallyUnibranchAt.isUnibranchAt {X : Scheme.{u}} {x : X}
    (h : X.IsGeometricallyUnibranchAt x) : X.IsUnibranchAt x :=
  (Scheme.isGeometricallyUnibranchAt_iff.mp h).toIsUnibranch

/-- A scheme `X` is *unibranch* if every stalk `𝒪_{X, x}` is a unibranch local ring. -/
class IsUnibranch (X : Scheme.{u}) : Prop where
  /-- Every point of `X` has a unibranch local stalk. -/
  isUnibranchAt : ∀ x : X, X.IsUnibranchAt x

section UnibranchLocality

variable {X : Scheme.{u}}

/-- Pointwise characterization of `IsUnibranch`. -/
theorem isUnibranch_iff_forall_isUnibranchAt : IsUnibranch X ↔ ∀ x : X, X.IsUnibranchAt x :=
  ⟨fun h ↦ h.isUnibranchAt, fun h ↦ ⟨h⟩⟩

/-- Stalkwise characterization of `IsUnibranch`. -/
theorem isUnibranch_iff_forall_stalk :
    IsUnibranch X ↔ ∀ x : X, IsLocalRing.IsUnibranch (X.presheaf.stalk x) :=
  isUnibranch_iff_forall_isUnibranchAt

/-- Pointwise characterization of `IsGeometricallyUnibranch`. -/
theorem isGeometricallyUnibranch_iff_forall_isGeometricallyUnibranchAt :
    IsGeometricallyUnibranch X ↔ ∀ x : X, X.IsGeometricallyUnibranchAt x :=
  ⟨fun h ↦ h.isGeometricallyUnibranchAt, fun h ↦ ⟨h⟩⟩

/-- Stalkwise characterization of `IsGeometricallyUnibranch`. -/
theorem isGeometricallyUnibranch_iff_forall_stalk :
    IsGeometricallyUnibranch X ↔
      ∀ x : X, IsLocalRing.IsGeometricallyUnibranch (X.presheaf.stalk x) :=
  ⟨fun h x ↦ Scheme.isGeometricallyUnibranchAt_iff.mp (h.isGeometricallyUnibranchAt x),
    fun h ↦ ⟨fun x ↦ Scheme.isGeometricallyUnibranchAt_iff.mpr (h x)⟩⟩

namespace IsUnibranch

/-- Every stalk of a unibranch scheme is a unibranch local ring. -/
instance isUnibranch_stalk (X : Scheme.{u}) [IsUnibranch X] (x : X) :
    IsLocalRing.IsUnibranch (X.presheaf.stalk x) := isUnibranchAt x

end IsUnibranch

namespace IsGeometricallyUnibranch

/-- Every geometrically unibranch scheme (and hence every normal or regular scheme) is unibranch. -/
instance toIsUnibranch (X : Scheme.{u}) [IsGeometricallyUnibranch X] :
    IsUnibranch X :=
  ⟨fun x ↦ (isGeometricallyUnibranch_stalk X x).toIsUnibranch⟩

end IsGeometricallyUnibranch

/-- Along an open immersion `f : U ⟶ X`, `X` is unibranch at `f u` iff `U` is unibranch at `u`. -/
theorem Scheme.isUnibranchAt_iff_of_isOpenImmersion {U : Scheme.{u}} (f : U ⟶ X)
    [IsOpenImmersion f] (u : U) : X.IsUnibranchAt (f u) ↔ U.IsUnibranchAt u :=
  IsLocalRing.isUnibranch_congr (asIso (f.stalkMap u)).commRingCatIsoToRingEquiv

/-- Along an open immersion `f : U ⟶ X`, `X` is geometrically unibranch at `f u` iff `U` is
geometrically unibranch at `u`. -/
theorem Scheme.isGeometricallyUnibranchAt_iff_of_isOpenImmersion {U : Scheme.{u}} (f : U ⟶ X)
    [IsOpenImmersion f] (u : U) :
    X.IsGeometricallyUnibranchAt (f u) ↔ U.IsGeometricallyUnibranchAt u :=
  Scheme.isGeometricallyUnibranchAt_iff.trans <|
    (IsLocalRing.isGeometricallyUnibranch_congr
      (asIso (f.stalkMap u)).commRingCatIsoToRingEquiv).trans
      Scheme.isGeometricallyUnibranchAt_iff.symm

/-- The unibranch property descends along open immersions. -/
theorem IsUnibranch.of_isOpenImmersion {U : Scheme.{u}} (f : U ⟶ X) [IsOpenImmersion f]
    [IsUnibranch X] : IsUnibranch U :=
  ⟨fun u ↦ (Scheme.isUnibranchAt_iff_of_isOpenImmersion f u).mp (IsUnibranch.isUnibranchAt (f u))⟩

/-- The geometrically unibranch property descends along open immersions. -/
theorem IsGeometricallyUnibranch.of_isOpenImmersion {U : Scheme.{u}} (f : U ⟶ X)
    [IsOpenImmersion f] [IsGeometricallyUnibranch X] : IsGeometricallyUnibranch U :=
  ⟨fun u ↦ (Scheme.isGeometricallyUnibranchAt_iff_of_isOpenImmersion f u).mp
    (IsGeometricallyUnibranch.isGeometricallyUnibranchAt (f u))⟩

namespace IsUnibranch

/-- Every open subscheme of a unibranch scheme is unibranch. -/
instance opens [IsUnibranch X] (U : X.Opens) : IsUnibranch U :=
  .of_isOpenImmersion U.ι

/-- Every member of an open cover of a unibranch scheme is unibranch. -/
instance openCover [IsUnibranch X] (𝒰 : X.OpenCover) (i : 𝒰.I₀) :
    IsUnibranch (𝒰.X i) := .of_isOpenImmersion (𝒰.f i)

end IsUnibranch

namespace IsGeometricallyUnibranch

/-- Every open subscheme of a geometrically unibranch scheme is geometrically unibranch. -/
instance opens [IsGeometricallyUnibranch X] (U : X.Opens) :
    IsGeometricallyUnibranch U := .of_isOpenImmersion U.ι

/-- Every member of an open cover of a geometrically unibranch scheme is geometrically unibranch. -/
instance openCover [IsGeometricallyUnibranch X] (𝒰 : X.OpenCover)
    (i : 𝒰.I₀) : IsGeometricallyUnibranch (𝒰.X i) := .of_isOpenImmersion (𝒰.f i)

end IsGeometricallyUnibranch

/-- A scheme is unibranch if and only if every member of a given open cover is unibranch. -/
theorem isUnibranch_iff_openCover (𝒰 : X.OpenCover) :
    IsUnibranch X ↔ ∀ i, IsUnibranch (𝒰.X i) :=
  ⟨fun _ _ ↦ inferInstance, fun h ↦ ⟨fun x ↦
    let ⟨y, hy⟩ := 𝒰.covers x
    hy ▸ (Scheme.isUnibranchAt_iff_of_isOpenImmersion (𝒰.f (𝒰.idx x)) y).mpr
      ((h (𝒰.idx x)).isUnibranchAt y)⟩⟩

/-- A scheme is geometrically unibranch iff every member of a given open cover is geometrically
unibranch. -/
theorem isGeometricallyUnibranch_iff_openCover (𝒰 : X.OpenCover) :
    IsGeometricallyUnibranch X ↔ ∀ i, IsGeometricallyUnibranch (𝒰.X i) :=
  ⟨fun _ _ ↦ inferInstance, fun h ↦ ⟨fun x ↦
    let ⟨y, hy⟩ := 𝒰.covers x
    hy ▸ (Scheme.isGeometricallyUnibranchAt_iff_of_isOpenImmersion (𝒰.f (𝒰.idx x)) y).mpr
      ((h (𝒰.idx x)).isGeometricallyUnibranchAt y)⟩⟩

/-- `Spec R` is unibranch iff `Localization.AtPrime p` is unibranch for every prime ideal `p`. -/
theorem isUnibranch_Spec_iff (R : CommRingCat.{u}) :
    IsUnibranch (Spec R) ↔
      ∀ (p : Ideal R) [p.IsPrime], IsLocalRing.IsUnibranch (Localization.AtPrime p) := by
  refine isUnibranch_iff_forall_stalk.trans ⟨fun h p _ ↦ ?_, fun h x ↦ ?_⟩
  · let xp : Spec R := ⟨p, inferInstance⟩; have := h xp
    exact IsLocalRing.IsUnibranch.of_ringEquiv (Spec.stalkIso R xp).commRingCatIsoToRingEquiv
  · have : x.asIdeal.IsPrime := x.isPrime; have := h x.asIdeal
    exact IsLocalRing.IsUnibranch.of_ringEquiv (Spec.stalkIso R x).commRingCatIsoToRingEquiv.symm

/-- `Spec R` is geometrically unibranch iff `Localization.AtPrime p` is geometrically unibranch for
every prime ideal `p`. -/
theorem isGeometricallyUnibranch_Spec_iff (R : CommRingCat.{u}) :
    IsGeometricallyUnibranch (Spec R) ↔
      ∀ (p : Ideal R) [p.IsPrime],
        IsLocalRing.IsGeometricallyUnibranch (Localization.AtPrime p) := by
  refine isGeometricallyUnibranch_iff_forall_stalk.trans ⟨fun h p _ ↦ ?_, fun h x ↦ ?_⟩
  · let xp : Spec R := ⟨p, inferInstance⟩; have := h xp
    exact IsLocalRing.IsGeometricallyUnibranch.of_ringEquiv
      (Spec.stalkIso R xp).commRingCatIsoToRingEquiv
  · have : x.asIdeal.IsPrime := x.isPrime; have := h x.asIdeal
    exact IsLocalRing.IsGeometricallyUnibranch.of_ringEquiv
      (Spec.stalkIso R x).commRingCatIsoToRingEquiv.symm

/-- `X` is unibranch iff `Spec Γ(X, U)` is unibranch for every `U : X.affineOpens`. -/
theorem isUnibranch_iff_forall_affineOpens :
    IsUnibranch X ↔ ∀ U : X.affineOpens, IsUnibranch (Spec Γ(X, U)) := by
  refine ⟨fun _ U ↦ have := U.2.isOpenImmersion_fromSpec; .of_isOpenImmersion U.2.fromSpec,
    fun h ↦ ⟨fun x ↦ ?_⟩⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have := hU.isOpenImmersion_fromSpec; obtain ⟨y, rfl⟩ := hU.range_fromSpec.ge hxU
  exact (Scheme.isUnibranchAt_iff_of_isOpenImmersion hU.fromSpec y).mpr
    ((h ⟨U, hU⟩).isUnibranchAt y)

/-- `X` is geometrically unibranch iff `Spec Γ(X, U)` is geometrically unibranch for every
`U : X.affineOpens`. -/
theorem isGeometricallyUnibranch_iff_forall_affineOpens :
    IsGeometricallyUnibranch X ↔ ∀ U : X.affineOpens, IsGeometricallyUnibranch (Spec Γ(X, U)) := by
  refine ⟨fun _ U ↦ have := U.2.isOpenImmersion_fromSpec; .of_isOpenImmersion U.2.fromSpec,
    fun h ↦ ⟨fun x ↦ ?_⟩⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have := hU.isOpenImmersion_fromSpec; obtain ⟨y, rfl⟩ := hU.range_fromSpec.ge hxU
  exact (Scheme.isGeometricallyUnibranchAt_iff_of_isOpenImmersion hU.fromSpec y).mpr
    ((h ⟨U, hU⟩).isGeometricallyUnibranchAt y)

end UnibranchLocality

section ConnectedUnibranch

/-- Every connected locally Noetherian unibranch scheme is irreducible. -/
theorem IsUnibranch.irreducibleSpace (X : Scheme.{u}) [IsLocallyNoetherian X] [ConnectedSpace X]
    [IsUnibranch X] : IrreducibleSpace X :=
  TauCeti.AlgebraicGeometry.irreducibleSpace_of_connected_of_unique_minimalPrime_stalk X
    fun _ ↦ inferInstance

/-- Every connected locally Noetherian reduced unibranch scheme is integral. -/
theorem IsUnibranch.isIntegral (X : Scheme.{u}) [IsLocallyNoetherian X] [ConnectedSpace X]
    [IsUnibranch X] [IsReduced X] : IsIntegral X :=
  have := IsUnibranch.irreducibleSpace X; isIntegral_of_irreducibleSpace_of_isReduced X

/-- Every connected locally Noetherian normal scheme is integral. -/
theorem isIntegral_of_connected_of_isNormalScheme (X : Scheme.{u}) [IsLocallyNoetherian X]
    [ConnectedSpace X] [TauCeti.AlgebraicGeometry.IsNormalScheme X] : IsIntegral X :=
  IsUnibranch.isIntegral X

end ConnectedUnibranch

end AlgebraicGeometry
