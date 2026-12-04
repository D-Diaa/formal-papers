module

public import PaperLib.AlgebraicGeometry.GoodQueryLocally.AffineCommunication
public import PaperLib.AlgebraicGeometry.GoodQueryLocally.Stalkwise
public import Mathlib.AlgebraicGeometry.Artinian
public import TauCeti.AlgebraicGeometry.Scheme.CohenMacaulay

import TauCeti.RingTheory.MvPolynomial.Noetherian

/-!
# Canonical Affine-Local Scheme Properties and Stalkwise Bridge

This module completes the stalkwise locality bridge to `AlgebraicGeometry.HasAffineObjectProperty`
and instantiates Grothendieck's affine communication correspondence across six foundational classes
of schemes and commutative rings, together with explicit multi-point (`Nontrivial ↥X`) positive and
negative scheme witnesses:

- **Stalkwise `HasAffineObjectProperty` bridge (`instHasAffineObjectPropertyStalkwise`)**: for any
  isomorphism-closed commutative-ring property `L : ObjectProperty CommRingCat.{u}`, the stalkwise
  scheme property `stalkwiseObjectProperty L` has affine object property `L.stalkwise`, so
  `affineOpensLocally L.stalkwise = stalkwiseObjectProperty L` and
  `specRingProperty (stalkwiseObjectProperty L) = L.stalkwise`.
- **(1) Reduced schemes and reduced rings (`isReducedSchemeProp`, `isReducedRingProp`)**:
  `isReducedRingProp` is affine-local, `isReducedSchemeProp` is Zariski-local with affine object
  property `isReducedRingProp` (and equals `stalkwiseObjectProperty isReducedRingProp`), witnessed
  positively on `Spec (.of ℤ)` and negatively on `Spec (.of (ZMod 4 × ZMod 4))`.
- **(2) Locally Noetherian schemes and Noetherian rings (`isLocallyNoetherianProp`,
  `isNoetherianRingProp`)**: `isNoetherianRingProp` is affine-local and corresponds to
  `isLocallyNoetherianProp`, witnessed positively on `Spec (.of ℤ)` and negatively on
  `Spec (.of (MvPolynomial ℕ ℚ))`.
- **(3) Locally Artinian schemes and Artinian rings (`isLocallyArtinianProp`,
  `isArtinianRingProp`)**: `isArtinianRingProp` is affine-local and corresponds to
  `isLocallyArtinianProp`, witnessed positively on `Spec (.of (ZMod 4 × ZMod 4))` and negatively on
  `Spec (.of ℤ)`.
- **(4) Normal schemes and stalkwise integrally closed domains (`isNormalSchemeProp`,
  `isNormalRingProp`, `isIntegrallyClosedDomainProp`)**: `isNormalSchemeProp` coincides with
  `stalkwiseObjectProperty isIntegrallyClosedDomainProp`, is Zariski-local, and has affine object
  property `isNormalRingProp = isIntegrallyClosedDomainProp.stalkwise`, witnessed positively on
  `Spec (.of ℤ)` and negatively on `Spec (.of (ZMod 4 × ZMod 4))`.
- **(5) Regular schemes and regular rings (`isRegularSchemeProp`, `isRegularRingProp`)**:
  `isRegularRingProp` is affine-local and corresponds to `isRegularSchemeProp` (which decomposes as
  `isLocallyNoetherianProp ⊓ stalkwiseObjectProperty (fun R ↦ IsRegularLocalRing R)`), witnessed
  positively on `Spec (.of ℤ)` and negatively on `Spec (.of (ZMod 4 × ZMod 4))`.
- **(6) Cohen–Macaulay schemes and Cohen–Macaulay rings (`isCohenMacaulaySchemeProp`,
  `isCohenMacaulayRingProp`)**: `isCohenMacaulayRingProp` is affine-local and corresponds to
  `isCohenMacaulaySchemeProp` (which decomposes as `isLocallyNoetherianProp` conjoined with
  `stalkwiseObjectProperty (fun R ↦ ∃ (hR : IsLocalRing R), Module.IsCohenMacaulay R R)`),
  witnessed positively on `Spec (.of ℤ)` and negatively on `Spec (.of (MvPolynomial ℕ ℚ))`.

## Main declarations

- `AlgebraicGeometry.instHasAffineObjectPropertyStalkwise`,
  `AlgebraicGeometry.affineOpensLocally_stalkwise`,
  `AlgebraicGeometry.specRingProperty_stalkwiseObjectProperty`: bridge from
  `stalkwiseObjectProperty` and `CategoryTheory.ObjectProperty.stalkwise` to
  `HasAffineObjectProperty`.
- `AlgebraicGeometry.isReducedRingProp`, `AlgebraicGeometry.isReducedSchemeProp`,
  `AlgebraicGeometry.instHasAffineObjectPropertyIsReducedSchemeProp`: affine-locality and
  Zariski-locality for reduced rings and schemes, with `isReducedSchemeProp_spec_int` and
  `not_isReducedSchemeProp_spec_zmod4_prod`.
- `AlgebraicGeometry.isNoetherianRingProp`, `AlgebraicGeometry.isLocallyNoetherianProp`,
  `AlgebraicGeometry.instHasAffineObjectPropertyIsLocallyNoetherianProp`: affine-locality and
  Zariski-locality for Noetherian rings and locally Noetherian schemes, with
  `AlgebraicGeometry.nontrivial_spec_mvPolynomial_nat_rat`, `isLocallyNoetherianProp_spec_int`,
  `not_isLocallyNoetherianProp_spec_mvPolynomial_nat_rat`, and
  `exists_nontrivial_not_isLocallyNoetherianProp`.
- `AlgebraicGeometry.isArtinianRingProp`, `AlgebraicGeometry.isLocallyArtinianProp`,
  `AlgebraicGeometry.instHasAffineObjectPropertyIsLocallyArtinianProp`: affine-locality and
  Zariski-locality for Artinian rings and locally Artinian schemes, with
  `isLocallyArtinianProp_spec_zmod4_prod` and `not_isLocallyArtinianProp_spec_int`.
- `AlgebraicGeometry.isIntegrallyClosedDomainProp`, `AlgebraicGeometry.isNormalRingProp`,
  `AlgebraicGeometry.isNormalSchemeProp`,
  `AlgebraicGeometry.isNormalSchemeProp_eq_stalkwiseObjectProperty`,
  `AlgebraicGeometry.instHasAffineObjectPropertyIsNormalSchemeProp`: affine-locality and
  Zariski-locality for normal rings and schemes, with `isNormalSchemeProp_spec_int` and
  `not_isNormalSchemeProp_spec_zmod4_prod`.
- `AlgebraicGeometry.isRegularRingProp`, `AlgebraicGeometry.isRegularSchemeProp`,
  `AlgebraicGeometry.instHasAffineObjectPropertyIsRegularSchemeProp`: affine-locality and
  Zariski-locality for regular rings and schemes, with `isRegularSchemeProp_spec_int` and
  `not_isRegularSchemeProp_spec_zmod4_prod`.
- `AlgebraicGeometry.isCohenMacaulayRingProp`, `AlgebraicGeometry.isCohenMacaulaySchemeProp`,
  `AlgebraicGeometry.instHasAffineObjectPropertyIsCohenMacaulaySchemeProp`: affine-locality and
  Zariski-locality for Cohen–Macaulay rings and schemes, with
  `isCohenMacaulaySchemeProp_spec_int` and
  `not_isCohenMacaulaySchemeProp_spec_mvPolynomial_nat_rat`.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-! ### Stalkwise `HasAffineObjectProperty` bridge -/

/-- For any isomorphism-closed commutative-ring property `L`, the stalkwise scheme property
`stalkwiseObjectProperty L` has affine object property `L.stalkwise`. -/
instance instHasAffineObjectPropertyStalkwise (L : ObjectProperty CommRingCat.{u})
    [L.IsClosedUnderIsomorphisms] :
    HasAffineObjectProperty (stalkwiseObjectProperty L) L.stalkwise :=
  HasAffineObjectProperty.iff_of_isAffineLocal.mpr
    ⟨inferInstance, stalkwiseObjectProperty_spec_iff L⟩

/-- Lifting `L.stalkwise` across affine open subschemes recovers `stalkwiseObjectProperty L`. -/
@[simp]
theorem affineOpensLocally_stalkwise (L : ObjectProperty CommRingCat.{u})
    [L.IsClosedUnderIsomorphisms] :
    affineOpensLocally L.stalkwise = stalkwiseObjectProperty L :=
  (HasAffineObjectProperty.eq_affineOpensLocally (stalkwiseObjectProperty L)).symm

/-- Restricting `stalkwiseObjectProperty L` to prime spectra recovers `L.stalkwise`. -/
@[simp]
theorem specRingProperty_stalkwiseObjectProperty (L : ObjectProperty CommRingCat.{u})
    [L.IsClosedUnderIsomorphisms] :
    specRingProperty (stalkwiseObjectProperty L) = L.stalkwise :=
  (HasAffineObjectProperty.iff.mp
    (inferInstanceAs (HasAffineObjectProperty (stalkwiseObjectProperty L) L.stalkwise))).2.symm

/-! ### (1) Reduced rings and reduced schemes -/

/-- The object property on `CommRingCat.{u}` asserting that a commutative ring is reduced
(`_root_.IsReduced R`). -/
def isReducedRingProp : ObjectProperty CommRingCat.{u} :=
  fun R ↦ _root_.IsReduced R

/-- Definitional unfolding of `AlgebraicGeometry.isReducedRingProp`. -/
lemma isReducedRingProp_def :
    isReducedRingProp.{u} = fun (R : CommRingCat.{u}) ↦ _root_.IsReduced R :=
  rfl

/-- Evaluation of `isReducedRingProp` at a commutative ring `R`. -/
@[simp, grind =]
theorem isReducedRingProp_apply (R : CommRingCat.{u}) :
    isReducedRingProp R ↔ _root_.IsReduced R :=
  Iff.rfl

/-- Being a reduced commutative ring is invariant under ring isomorphisms. -/
instance instIsClosedUnderIsomorphismsIsReducedRingProp :
    isReducedRingProp.{u}.IsClosedUnderIsomorphisms where
  of_iso {_ _} e hR :=
    have : _root_.IsReduced _ := hR
    isReduced_of_injective e.inv.hom e.symm.commRingCatIsoToRingEquiv.injective

/-- A commutative ring is reduced if and only if every localization at a prime ideal is reduced. -/
theorem isReducedRingProp_eq_stalkwise :
    isReducedRingProp.{u} = isReducedRingProp.{u}.stalkwise := by
  ext R
  rw [isReducedRingProp_apply, ObjectProperty.stalkwise_iff_ideal]
  refine ⟨fun hR p _ ↦ ?_, fun h ↦ ?_⟩
  · have : _root_.IsReduced R := hR
    exact isReduced_localizationPreserves p.primeCompl (Localization.AtPrime p) hR
  · exact @isReduced_ofLocalizationMaximal R _ fun P hP ↦ @h P hP.isPrime

/-- Being a reduced commutative ring is an affine-local ring property. -/
instance instIsAffineLocalIsReducedRingProp : isReducedRingProp.{u}.IsAffineLocal :=
  ObjectProperty.IsAffineLocal.of_localization_maximal
    ((isReducedRingProp.localizationPreserves_iff_root).mpr isReduced_localizationPreserves)
    ((isReducedRingProp.ofLocalizationMaximal_iff_root).mpr isReduced_ofLocalizationMaximal)

/-- The object property on `Scheme.{u}` asserting that a scheme is reduced (`IsReduced X`). -/
def isReducedSchemeProp : ObjectProperty Scheme.{u} :=
  fun X ↦ IsReduced X

/-- Definitional unfolding of `AlgebraicGeometry.isReducedSchemeProp`. -/
lemma isReducedSchemeProp_def :
    isReducedSchemeProp.{u} = fun (X : Scheme.{u}) ↦ IsReduced X :=
  rfl

/-- Evaluation of `isReducedSchemeProp` at a scheme `X`. -/
@[simp, grind =]
theorem isReducedSchemeProp_apply (X : Scheme.{u}) :
    isReducedSchemeProp X ↔ IsReduced X :=
  Iff.rfl

/-- A scheme is reduced if and only if all of its stalks are reduced rings. -/
theorem isReducedSchemeProp_eq_stalkwiseObjectProperty :
    isReducedSchemeProp.{u} = stalkwiseObjectProperty isReducedRingProp.{u} := by
  ext X
  rw [isReducedSchemeProp_apply, stalkwiseObjectProperty_apply]
  exact ⟨fun _ x ↦ (isReducedRingProp_apply _).mpr inferInstance,
    fun h ↦ @isReduced_of_isReduced_stalk X fun x ↦ (isReducedRingProp_apply _).mp (h x)⟩

/-- Being a reduced scheme is a Zariski-local property of schemes. -/
instance instIsZariskiLocalIsReducedSchemeProp : IsZariskiLocal isReducedSchemeProp.{u} :=
  IsZariskiLocal.mk_of_openCover
    (fun _ _ f _ hY ↦ @isReduced_of_isOpenImmersion _ _ f _ hY)
    (fun 𝒰 h ↦ @IsReduced.of_openCover _ 𝒰 h)

/-- Reduced schemes have affine object property `isReducedRingProp`. -/
instance instHasAffineObjectPropertyIsReducedSchemeProp :
    HasAffineObjectProperty isReducedSchemeProp.{u} isReducedRingProp.{u} :=
  HasAffineObjectProperty.iff_of_isAffineLocal.mpr
    ⟨inferInstance, affine_isReduced_iff⟩

/-- Positive multi-point witness: `Spec (.of ℤ)` is reduced. -/
theorem isReducedSchemeProp_spec_int : isReducedSchemeProp (Spec (.of ℤ)) :=
  inferInstanceAs (IsReduced (Spec (.of ℤ)))

/-- Negative multi-point witness: `Spec (.of (ZMod 4 × ZMod 4))` is not reduced since `(2, 0)` is
nonzero with square `0`. -/
theorem not_isReducedSchemeProp_spec_zmod4_prod :
    ¬ isReducedSchemeProp (Spec (.of (ZMod 4 × ZMod 4))) := by
  rw [HasAffineObjectProperty.spec_iff isReducedSchemeProp, isReducedRingProp_apply]
  intro hRed
  have : _root_.IsReduced (ZMod 4 × ZMod 4) := hRed
  have hnil : IsNilpotent ((2 : ZMod 4), (0 : ZMod 4)) := ⟨2, by ext <;> decide⟩
  have hzero : ((2 : ZMod 4), (0 : ZMod 4)) = 0 := hnil.eq_zero
  have h20 : (2 : ZMod 4) = 0 := congrArg Prod.fst hzero
  exact absurd h20 (by decide)

/-- Non-vacuity witness: there exists a multi-point scheme satisfying `isReducedSchemeProp`. -/
theorem exists_nontrivial_isReducedSchemeProp :
    ∃ X : Scheme.{0}, Nontrivial ↥X ∧ isReducedSchemeProp X :=
  ⟨Spec (.of ℤ), nontrivial_spec_int, isReducedSchemeProp_spec_int⟩

/-- Non-tautology witness: there exists a multi-point scheme failing `isReducedSchemeProp`. -/
theorem exists_nontrivial_not_isReducedSchemeProp :
    ∃ X : Scheme.{0}, Nontrivial ↥X ∧ ¬ isReducedSchemeProp X :=
  ⟨Spec (.of (ZMod 4 × ZMod 4)), nontrivial_spec_zmod4_prod,
    not_isReducedSchemeProp_spec_zmod4_prod⟩

/-! ### (2) Noetherian rings and locally Noetherian schemes -/

/-- The object property on `CommRingCat.{u}` asserting that a commutative ring is Noetherian
(`IsNoetherianRing R`). -/
def isNoetherianRingProp : ObjectProperty CommRingCat.{u} :=
  fun R ↦ IsNoetherianRing R

/-- Definitional unfolding of `AlgebraicGeometry.isNoetherianRingProp`. -/
lemma isNoetherianRingProp_def :
    isNoetherianRingProp.{u} = fun (R : CommRingCat.{u}) ↦ IsNoetherianRing R :=
  rfl

/-- Evaluation of `isNoetherianRingProp` at a commutative ring `R`. -/
@[simp, grind =]
theorem isNoetherianRingProp_apply (R : CommRingCat.{u}) :
    isNoetherianRingProp R ↔ IsNoetherianRing R :=
  Iff.rfl

/-- Being a Noetherian commutative ring is invariant under ring isomorphisms. -/
instance instIsClosedUnderIsomorphismsIsNoetherianRingProp :
    isNoetherianRingProp.{u}.IsClosedUnderIsomorphisms where
  of_iso {_ _} e hR :=
    have : IsNoetherianRing _ := hR
    isNoetherianRing_of_ringEquiv _ e.commRingCatIsoToRingEquiv

/-- Being a Noetherian commutative ring is an affine-local ring property. -/
instance instIsAffineLocalIsNoetherianRingProp : isNoetherianRingProp.{u}.IsAffineLocal where
  away_preserves _ f S _ _ _ hR := IsLocalization.isNoetherianRing (Submonoid.powers f) S hR
  of_localization_finite_span _ s hs hf := isNoetherianRing_of_away s hs hf

/-- The object property on `Scheme.{u}` asserting that a scheme is locally Noetherian
(`IsLocallyNoetherian X`). -/
def isLocallyNoetherianProp : ObjectProperty Scheme.{u} :=
  fun X ↦ IsLocallyNoetherian X

/-- Definitional unfolding of `AlgebraicGeometry.isLocallyNoetherianProp`. -/
lemma isLocallyNoetherianProp_def :
    isLocallyNoetherianProp.{u} = fun (X : Scheme.{u}) ↦ IsLocallyNoetherian X :=
  rfl

/-- Evaluation of `isLocallyNoetherianProp` at a scheme `X`. -/
@[simp, grind =]
theorem isLocallyNoetherianProp_apply (X : Scheme.{u}) :
    isLocallyNoetherianProp X ↔ IsLocallyNoetherian X :=
  Iff.rfl

/-- Locally Noetherian schemes are Zariski-local. -/
instance instIsZariskiLocalIsLocallyNoetherianProp :
    IsZariskiLocal isLocallyNoetherianProp.{u} :=
  IsZariskiLocal.mk_of_openCover
    (fun _ _ f _ hY ↦ @isLocallyNoetherian_of_isOpenImmersion _ _ f _ hY)
    (fun 𝒰 h ↦ (isLocallyNoetherian_iff_openCover 𝒰).mpr h)

/-- Locally Noetherian schemes have affine object property `isNoetherianRingProp`. -/
instance instHasAffineObjectPropertyIsLocallyNoetherianProp :
    HasAffineObjectProperty isLocallyNoetherianProp.{u} isNoetherianRingProp.{u} :=
  HasAffineObjectProperty.iff_of_isAffineLocal.mpr
    ⟨inferInstance, fun _ ↦ isLocallyNoetherian_Spec⟩

/-- The underlying topological space of `Spec (.of (MvPolynomial ℕ ℚ))` has at least two distinct
points, since `MvPolynomial ℕ ℚ` is an integral domain that is not a field (`X 0` is a nonzero
nonunit). -/
theorem nontrivial_spec_mvPolynomial_nat_rat :
    Nontrivial ↥(Spec (.of (MvPolynomial ℕ ℚ))) := by
  have hnotField : ¬ IsField (MvPolynomial ℕ ℚ) := by
    intro hF
    obtain ⟨y, hy⟩ := hF.mul_inv_cancel (MvPolynomial.X_ne_zero (0 : ℕ) (R := ℚ))
    have h0 := congrArg MvPolynomial.constantCoeff hy
    simp at h0
  obtain ⟨I, hI_ne_bot, hI_prime⟩ := Ring.not_isField_iff_exists_prime.mp hnotField
  refine ⟨(⊥ : PrimeSpectrum (MvPolynomial ℕ ℚ)), ⟨I, hI_prime⟩, fun h ↦ ?_⟩
  exact hI_ne_bot (congrArg PrimeSpectrum.asIdeal h).symm

/-- Positive multi-point witness: `Spec (.of ℤ)` is locally Noetherian. -/
theorem isLocallyNoetherianProp_spec_int : isLocallyNoetherianProp (Spec (.of ℤ)) :=
  inferInstanceAs (IsLocallyNoetherian (Spec (.of ℤ)))

/-- Negative multi-point witness: `Spec (.of (MvPolynomial ℕ ℚ))` is not locally Noetherian because
a polynomial ring in infinitely many variables over `ℚ` is not Noetherian. -/
theorem not_isLocallyNoetherianProp_spec_mvPolynomial_nat_rat :
    ¬ isLocallyNoetherianProp (Spec (.of (MvPolynomial ℕ ℚ))) := by
  rw [HasAffineObjectProperty.spec_iff isLocallyNoetherianProp, isNoetherianRingProp_apply,
    MvPolynomial.isNoetherianRing_iff]
  exact fun h ↦ not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ) h.2

/-- Non-vacuity witness: there exists a multi-point scheme satisfying `isLocallyNoetherianProp`. -/
theorem exists_nontrivial_isLocallyNoetherianProp :
    ∃ X : Scheme.{0}, Nontrivial ↥X ∧ isLocallyNoetherianProp X :=
  ⟨Spec (.of ℤ), nontrivial_spec_int, isLocallyNoetherianProp_spec_int⟩

/-- Non-tautology witness: there exists a multi-point scheme failing `isLocallyNoetherianProp`. -/
theorem exists_nontrivial_not_isLocallyNoetherianProp :
    ∃ X : Scheme.{0}, Nontrivial ↥X ∧ ¬ isLocallyNoetherianProp X :=
  ⟨Spec (.of (MvPolynomial ℕ ℚ)), nontrivial_spec_mvPolynomial_nat_rat,
    not_isLocallyNoetherianProp_spec_mvPolynomial_nat_rat⟩

/-! ### (3) Artinian rings and locally Artinian schemes -/

/-- The object property on `CommRingCat.{u}` asserting that a commutative ring is Artinian
(`IsArtinianRing R`). -/
def isArtinianRingProp : ObjectProperty CommRingCat.{u} :=
  fun R ↦ IsArtinianRing R

/-- Definitional unfolding of `AlgebraicGeometry.isArtinianRingProp`. -/
lemma isArtinianRingProp_def :
    isArtinianRingProp.{u} = fun (R : CommRingCat.{u}) ↦ IsArtinianRing R :=
  rfl

/-- Evaluation of `isArtinianRingProp` at a commutative ring `R`. -/
@[simp, grind =]
theorem isArtinianRingProp_apply (R : CommRingCat.{u}) :
    isArtinianRingProp R ↔ IsArtinianRing R :=
  Iff.rfl

/-- Being an Artinian commutative ring is invariant under ring isomorphisms. -/
instance instIsClosedUnderIsomorphismsIsArtinianRingProp :
    isArtinianRingProp.{u}.IsClosedUnderIsomorphisms where
  of_iso {_ _} e hR :=
    have : IsArtinianRing _ := hR
    e.commRingCatIsoToRingEquiv.isArtinianRing

/-- The object property on `Scheme.{u}` asserting that a scheme is locally Artinian
(`IsLocallyArtinian X`). -/
def isLocallyArtinianProp : ObjectProperty Scheme.{u} :=
  fun X ↦ IsLocallyArtinian X

/-- Definitional unfolding of `AlgebraicGeometry.isLocallyArtinianProp`. -/
lemma isLocallyArtinianProp_def :
    isLocallyArtinianProp.{u} = fun (X : Scheme.{u}) ↦ IsLocallyArtinian X :=
  rfl

/-- Evaluation of `isLocallyArtinianProp` at a scheme `X`. -/
@[simp, grind =]
theorem isLocallyArtinianProp_apply (X : Scheme.{u}) :
    isLocallyArtinianProp X ↔ IsLocallyArtinian X :=
  Iff.rfl

/-- Locally Artinian schemes are Zariski-local. -/
instance instIsZariskiLocalIsLocallyArtinianProp :
    IsZariskiLocal isLocallyArtinianProp.{u} :=
  IsZariskiLocal.mk_of_openCover
    (fun _ _ f _ hY ↦ @IsLocallyArtinian.of_isImmersion _ _ f _ hY)
    (fun 𝒰 h ↦ (isLocallyArtinian_iff_openCover 𝒰).mpr h)

/-- Being an Artinian commutative ring is an affine-local ring property. -/
instance instIsAffineLocalIsArtinianRingProp : isArtinianRingProp.{u}.IsAffineLocal := by
  have heq : isArtinianRingProp.{u} = specRingProperty isLocallyArtinianProp.{u} := by
    ext R
    exact Scheme.isLocallyArtinianScheme_Spec.symm
  rw [heq]
  infer_instance

/-- Locally Artinian schemes have affine object property `isArtinianRingProp`. -/
instance instHasAffineObjectPropertyIsLocallyArtinianProp :
    HasAffineObjectProperty isLocallyArtinianProp.{u} isArtinianRingProp.{u} :=
  HasAffineObjectProperty.iff_of_isAffineLocal.mpr
    ⟨inferInstance, fun _ ↦ Scheme.isLocallyArtinianScheme_Spec⟩

/-- Positive multi-point witness: `Spec (.of (ZMod 4 × ZMod 4))` is locally Artinian. -/
theorem isLocallyArtinianProp_spec_zmod4_prod :
    isLocallyArtinianProp (Spec (.of (ZMod 4 × ZMod 4))) :=
  (HasAffineObjectProperty.spec_iff isLocallyArtinianProp (.of (ZMod 4 × ZMod 4))).mpr
    (inferInstanceAs (IsArtinianRing (ZMod 4 × ZMod 4)))

/-- Negative multi-point witness: `Spec (.of ℤ)` is not locally Artinian since `2 : ℤ` is a
non-zero-divisor that is not a unit. -/
theorem not_isLocallyArtinianProp_spec_int : ¬ isLocallyArtinianProp (Spec (.of ℤ)) := by
  rw [HasAffineObjectProperty.spec_iff isLocallyArtinianProp, isArtinianRingProp_apply]
  intro hArt
  have : IsArtinianRing ℤ := hArt
  have hunit : IsUnit (2 : ℤ) :=
    IsArtinianRing.isUnit_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_iff_ne_zero.mpr (by decide))
  obtain ⟨u, hu⟩ := hunit
  have hval : u.val * u.inv = 1 := u.val_inv
  rw [hu] at hval
  omega

/-- Non-vacuity witness: there exists a multi-point scheme satisfying `isLocallyArtinianProp`. -/
theorem exists_nontrivial_isLocallyArtinianProp :
    ∃ X : Scheme.{0}, Nontrivial ↥X ∧ isLocallyArtinianProp X :=
  ⟨Spec (.of (ZMod 4 × ZMod 4)), nontrivial_spec_zmod4_prod,
    isLocallyArtinianProp_spec_zmod4_prod⟩

/-- Non-tautology witness: there exists a multi-point scheme failing `isLocallyArtinianProp`. -/
theorem exists_nontrivial_not_isLocallyArtinianProp :
    ∃ X : Scheme.{0}, Nontrivial ↥X ∧ ¬ isLocallyArtinianProp X :=
  ⟨Spec (.of ℤ), nontrivial_spec_int, not_isLocallyArtinianProp_spec_int⟩

/-! ### (4) Normal schemes and stalkwise integrally closed domains -/

/-- The object property on `CommRingCat.{u}` asserting that a commutative ring is an integrally
closed integral domain (`IsDomain R ∧ IsIntegrallyClosed R`). -/
def isIntegrallyClosedDomainProp : ObjectProperty CommRingCat.{u} :=
  fun R ↦ IsDomain R ∧ IsIntegrallyClosed R

/-- Definitional unfolding of `AlgebraicGeometry.isIntegrallyClosedDomainProp`. -/
lemma isIntegrallyClosedDomainProp_def :
    isIntegrallyClosedDomainProp.{u} =
      fun (R : CommRingCat.{u}) ↦ IsDomain R ∧ IsIntegrallyClosed R :=
  rfl

/-- Evaluation of `isIntegrallyClosedDomainProp` at a commutative ring `R`. -/
@[grind =]
theorem isIntegrallyClosedDomainProp_apply (R : CommRingCat.{u}) :
    isIntegrallyClosedDomainProp R ↔ IsDomain R ∧ IsIntegrallyClosed R :=
  Iff.rfl

/-- Being an integrally closed domain is invariant under ring isomorphisms. -/
instance instIsClosedUnderIsomorphismsIsIntegrallyClosedDomainProp :
    isIntegrallyClosedDomainProp.{u}.IsClosedUnderIsomorphisms where
  of_iso {_ _} e := fun ⟨hDom, hIC⟩ ↦
    let er := e.commRingCatIsoToRingEquiv
    have : IsDomain _ := hDom
    ⟨er.symm.toMulEquiv.isDomain _, hIC.of_equiv er⟩

/-- The normal-ring property on `CommRingCat.{u}`: every localization of `R` at a prime ideal is an
integrally closed domain (`isIntegrallyClosedDomainProp.stalkwise`). -/
def isNormalRingProp : ObjectProperty CommRingCat.{u} :=
  isIntegrallyClosedDomainProp.{u}.stalkwise

/-- Definitional unfolding of `AlgebraicGeometry.isNormalRingProp`. -/
lemma isNormalRingProp_def :
    isNormalRingProp.{u} = isIntegrallyClosedDomainProp.{u}.stalkwise :=
  rfl

/-- Evaluation of `isNormalRingProp` at a commutative ring `R`. -/
@[grind =]
theorem isNormalRingProp_apply (R : CommRingCat.{u}) :
    isNormalRingProp R ↔ ∀ p : PrimeSpectrum R,
      IsDomain (Localization.AtPrime p.asIdeal) ∧
        IsIntegrallyClosed (Localization.AtPrime p.asIdeal) :=
  Iff.rfl

/-- Characterization of `isNormalRingProp R` quantifying over prime ideals `p : Ideal R`. -/
theorem isNormalRingProp_iff_ideal (R : CommRingCat.{u}) :
    isNormalRingProp R ↔ ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) :=
  ObjectProperty.stalkwise_iff_ideal isIntegrallyClosedDomainProp R

/-- Being a normal ring is invariant under ring isomorphisms. -/
instance instIsClosedUnderIsomorphismsIsNormalRingProp :
    isNormalRingProp.{u}.IsClosedUnderIsomorphisms :=
  inferInstanceAs isIntegrallyClosedDomainProp.{u}.stalkwise.IsClosedUnderIsomorphisms

/-- Being a normal ring (`isIntegrallyClosedDomainProp.stalkwise`) is an affine-local ring
property. -/
instance instIsAffineLocalIsNormalRingProp : isNormalRingProp.{u}.IsAffineLocal :=
  inferInstanceAs isIntegrallyClosedDomainProp.{u}.stalkwise.IsAffineLocal

/-- The object property on `Scheme.{u}` asserting that a scheme is normal
(`TauCeti.AlgebraicGeometry.IsNormalScheme X`). -/
def isNormalSchemeProp : ObjectProperty Scheme.{u} :=
  fun X ↦ TauCeti.AlgebraicGeometry.IsNormalScheme X

/-- Definitional unfolding of `AlgebraicGeometry.isNormalSchemeProp`. -/
lemma isNormalSchemeProp_def :
    isNormalSchemeProp.{u} =
      fun (X : Scheme.{u}) ↦ TauCeti.AlgebraicGeometry.IsNormalScheme X :=
  rfl

/-- Evaluation of `isNormalSchemeProp` at a scheme `X`. -/
@[simp, grind =]
theorem isNormalSchemeProp_apply (X : Scheme.{u}) :
    isNormalSchemeProp X ↔ TauCeti.AlgebraicGeometry.IsNormalScheme X :=
  Iff.rfl

/-- Normal schemes coincide with schemes whose stalks satisfy `isIntegrallyClosedDomainProp`. -/
theorem isNormalSchemeProp_eq_stalkwiseObjectProperty :
    isNormalSchemeProp.{u} = stalkwiseObjectProperty isIntegrallyClosedDomainProp.{u} := by
  ext X
  exact TauCeti.AlgebraicGeometry.isNormalScheme_iff_forall_stalk

/-- Normal schemes form a Zariski-local property of schemes. -/
instance instIsZariskiLocalIsNormalSchemeProp : IsZariskiLocal isNormalSchemeProp.{u} := by
  rw [isNormalSchemeProp_eq_stalkwiseObjectProperty]
  infer_instance

/-- Normal schemes have affine object property `isNormalRingProp`. -/
instance instHasAffineObjectPropertyIsNormalSchemeProp :
    HasAffineObjectProperty isNormalSchemeProp.{u} isNormalRingProp.{u} :=
  HasAffineObjectProperty.copy
    (P := stalkwiseObjectProperty isIntegrallyClosedDomainProp.{u})
    (Q := isIntegrallyClosedDomainProp.{u}.stalkwise)
    isNormalSchemeProp_eq_stalkwiseObjectProperty.symm
    isNormalRingProp_def.symm

/-- Positive multi-point witness: `Spec (.of ℤ)` is a normal scheme since `ℤ` is an integrally
closed domain. -/
theorem isNormalSchemeProp_spec_int : isNormalSchemeProp (Spec (.of ℤ)) :=
  inferInstanceAs (TauCeti.AlgebraicGeometry.IsNormalScheme (Spec (.of ℤ)))

/-- Negative multi-point witness: `Spec (.of (ZMod 4 × ZMod 4))` is not a normal scheme since
normal schemes are reduced. -/
theorem not_isNormalSchemeProp_spec_zmod4_prod :
    ¬ isNormalSchemeProp (Spec (.of (ZMod 4 × ZMod 4))) := by
  rw [isNormalSchemeProp_apply]
  intro hNorm
  have : IsReduced (Spec (.of (ZMod 4 × ZMod 4))) :=
    @TauCeti.AlgebraicGeometry.IsNormalScheme.isReduced _ hNorm
  exact not_isReducedSchemeProp_spec_zmod4_prod this

/-- Non-vacuity witness: there exists a multi-point scheme satisfying `isNormalSchemeProp`. -/
theorem exists_nontrivial_isNormalSchemeProp :
    ∃ X : Scheme.{0}, Nontrivial ↥X ∧ isNormalSchemeProp X :=
  ⟨Spec (.of ℤ), nontrivial_spec_int, isNormalSchemeProp_spec_int⟩

/-- Non-tautology witness: there exists a multi-point scheme failing `isNormalSchemeProp`. -/
theorem exists_nontrivial_not_isNormalSchemeProp :
    ∃ X : Scheme.{0}, Nontrivial ↥X ∧ ¬ isNormalSchemeProp X :=
  ⟨Spec (.of (ZMod 4 × ZMod 4)), nontrivial_spec_zmod4_prod,
    not_isNormalSchemeProp_spec_zmod4_prod⟩

/-! ### (5) Regular rings and regular schemes -/

/-- The object property on `CommRingCat.{u}` asserting that a commutative ring is regular
(`IsRegularRing R`). -/
def isRegularRingProp : ObjectProperty CommRingCat.{u} :=
  fun R ↦ IsRegularRing R

/-- Definitional unfolding of `AlgebraicGeometry.isRegularRingProp`. -/
lemma isRegularRingProp_def :
    isRegularRingProp.{u} = fun (R : CommRingCat.{u}) ↦ IsRegularRing R :=
  rfl

/-- Evaluation of `isRegularRingProp` at a commutative ring `R`. -/
@[simp, grind =]
theorem isRegularRingProp_apply (R : CommRingCat.{u}) :
    isRegularRingProp R ↔ IsRegularRing R :=
  Iff.rfl

/-- Being a regular commutative ring is invariant under ring isomorphisms. -/
instance instIsClosedUnderIsomorphismsIsRegularRingProp :
    isRegularRingProp.{u}.IsClosedUnderIsomorphisms where
  of_iso {_ _} e hR :=
    have : IsRegularRing _ := hR
    IsRegularRing.of_ringEquiv e.commRingCatIsoToRingEquiv

/-- The object property on `Scheme.{u}` asserting that a scheme is regular
(`TauCeti.AlgebraicGeometry.IsRegular X`). -/
def isRegularSchemeProp : ObjectProperty Scheme.{u} :=
  fun X ↦ TauCeti.AlgebraicGeometry.IsRegular X

/-- Definitional unfolding of `AlgebraicGeometry.isRegularSchemeProp`. -/
lemma isRegularSchemeProp_def :
    isRegularSchemeProp.{u} =
      fun (X : Scheme.{u}) ↦ TauCeti.AlgebraicGeometry.IsRegular X :=
  rfl

/-- Evaluation of `isRegularSchemeProp` at a scheme `X`. -/
@[simp, grind =]
theorem isRegularSchemeProp_apply (X : Scheme.{u}) :
    isRegularSchemeProp X ↔ TauCeti.AlgebraicGeometry.IsRegular X :=
  Iff.rfl

/-- A scheme is regular if and only if it is locally Noetherian and stalkwise a regular local
ring. -/
theorem isRegularSchemeProp_eq_inf_stalkwise :
    isRegularSchemeProp.{u} =
      isLocallyNoetherianProp.{u} ⊓
        stalkwiseObjectProperty (fun R : CommRingCat.{u} ↦ IsRegularLocalRing R) := by
  ext X
  exact TauCeti.AlgebraicGeometry.isRegular_iff_forall_stalk

/-- Regular schemes form a Zariski-local property of schemes. -/
instance instIsZariskiLocalIsRegularSchemeProp : IsZariskiLocal isRegularSchemeProp.{u} :=
  IsZariskiLocal.mk_of_openCover
    (fun _ _ f _ hY ↦ @TauCeti.AlgebraicGeometry.IsRegular.of_isOpenImmersion _ _ f _ hY)
    (fun 𝒰 h ↦ (TauCeti.AlgebraicGeometry.isRegular_iff_openCover 𝒰).mpr h)

/-- Being a regular commutative ring is an affine-local ring property. -/
instance instIsAffineLocalIsRegularRingProp : isRegularRingProp.{u}.IsAffineLocal := by
  have heq : isRegularRingProp.{u} = specRingProperty isRegularSchemeProp.{u} := by
    ext R
    exact (TauCeti.AlgebraicGeometry.isRegular_Spec_iff R).symm
  rw [heq]
  infer_instance

/-- Regular schemes have affine object property `isRegularRingProp`. -/
instance instHasAffineObjectPropertyIsRegularSchemeProp :
    HasAffineObjectProperty isRegularSchemeProp.{u} isRegularRingProp.{u} :=
  HasAffineObjectProperty.iff_of_isAffineLocal.mpr
    ⟨inferInstance, TauCeti.AlgebraicGeometry.isRegular_Spec_iff⟩

/-- Positive multi-point witness: `Spec (.of ℤ)` is a regular scheme since `ℤ` is a Dedekind
domain and hence a regular ring. -/
theorem isRegularSchemeProp_spec_int : isRegularSchemeProp (Spec (.of ℤ)) :=
  inferInstanceAs (TauCeti.AlgebraicGeometry.IsRegular (Spec (.of ℤ)))

/-- Negative multi-point witness: `Spec (.of (ZMod 4 × ZMod 4))` is not a regular scheme since
regular schemes are normal. -/
theorem not_isRegularSchemeProp_spec_zmod4_prod :
    ¬ isRegularSchemeProp (Spec (.of (ZMod 4 × ZMod 4))) := by
  rw [isRegularSchemeProp_apply]
  intro hReg
  have : TauCeti.AlgebraicGeometry.IsNormalScheme (Spec (.of (ZMod 4 × ZMod 4))) :=
    @TauCeti.AlgebraicGeometry.IsRegular.isNormal _ hReg
  exact not_isNormalSchemeProp_spec_zmod4_prod this

/-- Non-vacuity witness: there exists a multi-point scheme satisfying `isRegularSchemeProp`. -/
theorem exists_nontrivial_isRegularSchemeProp :
    ∃ X : Scheme.{0}, Nontrivial ↥X ∧ isRegularSchemeProp X :=
  ⟨Spec (.of ℤ), nontrivial_spec_int, isRegularSchemeProp_spec_int⟩

/-- Non-tautology witness: there exists a multi-point scheme failing `isRegularSchemeProp`. -/
theorem exists_nontrivial_not_isRegularSchemeProp :
    ∃ X : Scheme.{0}, Nontrivial ↥X ∧ ¬ isRegularSchemeProp X :=
  ⟨Spec (.of (ZMod 4 × ZMod 4)), nontrivial_spec_zmod4_prod,
    not_isRegularSchemeProp_spec_zmod4_prod⟩

/-! ### (6) Cohen–Macaulay rings and Cohen–Macaulay schemes -/

/-- The object property on `CommRingCat.{u}` asserting that a commutative ring is Cohen–Macaulay
(`TauCeti.Ring.IsCohenMacaulay R`). -/
def isCohenMacaulayRingProp : ObjectProperty CommRingCat.{u} :=
  fun R ↦ TauCeti.Ring.IsCohenMacaulay R

/-- Definitional unfolding of `AlgebraicGeometry.isCohenMacaulayRingProp`. -/
lemma isCohenMacaulayRingProp_def :
    isCohenMacaulayRingProp.{u} =
      fun (R : CommRingCat.{u}) ↦ TauCeti.Ring.IsCohenMacaulay R :=
  rfl

/-- Evaluation of `isCohenMacaulayRingProp` at a commutative ring `R`. -/
@[simp, grind =]
theorem isCohenMacaulayRingProp_apply (R : CommRingCat.{u}) :
    isCohenMacaulayRingProp R ↔ TauCeti.Ring.IsCohenMacaulay R :=
  Iff.rfl

/-- Being a Cohen–Macaulay commutative ring is invariant under ring isomorphisms. -/
instance instIsClosedUnderIsomorphismsIsCohenMacaulayRingProp :
    isCohenMacaulayRingProp.{u}.IsClosedUnderIsomorphisms where
  of_iso {_ _} e hR :=
    have : TauCeti.Ring.IsCohenMacaulay _ := hR
    e.commRingCatIsoToRingEquiv.isCohenMacaulay

/-- The object property on `Scheme.{u}` asserting that a scheme is Cohen–Macaulay
(`X.IsCohenMacaulay`). -/
def isCohenMacaulaySchemeProp : ObjectProperty Scheme.{u} :=
  fun X ↦ X.IsCohenMacaulay

/-- Definitional unfolding of `AlgebraicGeometry.isCohenMacaulaySchemeProp`. -/
lemma isCohenMacaulaySchemeProp_def :
    isCohenMacaulaySchemeProp.{u} = fun (X : Scheme.{u}) ↦ X.IsCohenMacaulay :=
  rfl

/-- Evaluation of `isCohenMacaulaySchemeProp` at a scheme `X`. -/
@[simp, grind =]
theorem isCohenMacaulaySchemeProp_apply (X : Scheme.{u}) :
    isCohenMacaulaySchemeProp X ↔ X.IsCohenMacaulay :=
  Iff.rfl

/-- A scheme is Cohen–Macaulay if and only if it is locally Noetherian and stalkwise a
Cohen–Macaulay local ring over itself. -/
theorem isCohenMacaulaySchemeProp_eq_inf_stalkwise :
    isCohenMacaulaySchemeProp.{u} =
      isLocallyNoetherianProp.{u} ⊓
        stalkwiseObjectProperty
          (fun R : CommRingCat.{u} ↦
            ∃ (hR : IsLocalRing R), @Module.IsCohenMacaulay R _ hR _ R _ _) := by
  ext X
  exact Scheme.isCohenMacaulay_iff_forall_stalk.trans
    (and_congr_right fun _ ↦ forall_congr' fun x ↦ ⟨fun h ↦ ⟨inferInstance, h⟩, fun ⟨_, h⟩ ↦ h⟩)

/-- Cohen–Macaulay schemes form a Zariski-local property of schemes. -/
instance instIsZariskiLocalIsCohenMacaulaySchemeProp :
    IsZariskiLocal isCohenMacaulaySchemeProp.{u} :=
  IsZariskiLocal.mk_of_openCover
    (fun _ _ f _ hY ↦ @Scheme.IsCohenMacaulay.of_isOpenImmersion _ _ f _ hY)
    (fun 𝒰 h ↦ (Scheme.isCohenMacaulay_iff_openCover 𝒰).mpr h)

/-- Being a Cohen–Macaulay commutative ring is an affine-local ring property. -/
instance instIsAffineLocalIsCohenMacaulayRingProp : isCohenMacaulayRingProp.{u}.IsAffineLocal := by
  have heq : isCohenMacaulayRingProp.{u} = specRingProperty isCohenMacaulaySchemeProp.{u} := by
    ext R
    exact (Scheme.isCohenMacaulay_Spec_iff R).symm
  rw [heq]
  infer_instance

/-- Cohen–Macaulay schemes have affine object property `isCohenMacaulayRingProp`. -/
instance instHasAffineObjectPropertyIsCohenMacaulaySchemeProp :
    HasAffineObjectProperty isCohenMacaulaySchemeProp.{u} isCohenMacaulayRingProp.{u} :=
  HasAffineObjectProperty.iff_of_isAffineLocal.mpr
    ⟨inferInstance, Scheme.isCohenMacaulay_Spec_iff⟩

/-- Positive multi-point witness: `Spec (.of ℤ)` is a Cohen–Macaulay scheme since regular schemes
are Cohen–Macaulay. -/
theorem isCohenMacaulaySchemeProp_spec_int : isCohenMacaulaySchemeProp (Spec (.of ℤ)) :=
  inferInstanceAs (Spec (.of ℤ)).IsCohenMacaulay

/-- Negative multi-point witness: `Spec (.of (MvPolynomial ℕ ℚ))` is not a Cohen–Macaulay scheme
since Cohen–Macaulay schemes are locally Noetherian. -/
theorem not_isCohenMacaulaySchemeProp_spec_mvPolynomial_nat_rat :
    ¬ isCohenMacaulaySchemeProp (Spec (.of (MvPolynomial ℕ ℚ))) := by
  rw [isCohenMacaulaySchemeProp_apply]
  intro hCM
  exact not_isLocallyNoetherianProp_spec_mvPolynomial_nat_rat hCM.toIsLocallyNoetherian

/-- Non-vacuity witness: there exists a multi-point scheme satisfying
`isCohenMacaulaySchemeProp`. -/
theorem exists_nontrivial_isCohenMacaulaySchemeProp :
    ∃ X : Scheme.{0}, Nontrivial ↥X ∧ isCohenMacaulaySchemeProp X :=
  ⟨Spec (.of ℤ), nontrivial_spec_int, isCohenMacaulaySchemeProp_spec_int⟩

/-- Non-tautology witness: there exists a multi-point scheme failing
`isCohenMacaulaySchemeProp`. -/
theorem exists_nontrivial_not_isCohenMacaulaySchemeProp :
    ∃ X : Scheme.{0}, Nontrivial ↥X ∧ ¬ isCohenMacaulaySchemeProp X :=
  ⟨Spec (.of (MvPolynomial ℕ ℚ)), nontrivial_spec_mvPolynomial_nat_rat,
    not_isCohenMacaulaySchemeProp_spec_mvPolynomial_nat_rat⟩

end AlgebraicGeometry
