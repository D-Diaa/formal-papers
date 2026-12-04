module

public import PaperLib.AlgebraicGeometry.RegularLocus.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Henselization
public import TauCeti.RingTheory.StrictHenselization.FromHenselization

import TauCeti.RingTheory.RegularLocalRing.StrictHenselization
import TauCeti.RingTheory.StrictHenselization.Henselian
import TauCeti.RingTheory.StrictHenselization.ResidueField

/-!
# Pointed Étale Stalks and Strict Henselizations of Schemes

This module defines the `Ω`-pointed étale stalk `X.pointedEtaleStalk x Ω` and the strict
henselization `X.strictHenselization x` of a scheme `X` at a point `x : X`, together with their
canonical stalk maps, evaluation maps, comparisons from ordinary henselizations `X.henselization x`,
scheme morphisms `X.fromSpecPointedEtaleStalk x Ω` and `X.fromSpecStrictHenselization x`, ind-étale
structure over affine open sections, residue-field equivalences, strictly henselian local structure,
and Noetherian and regularity characterizations.

## Main declarations

* `AlgebraicGeometry.Scheme.instAlgebraStalkOfResidueField`,
  `AlgebraicGeometry.Scheme.pointedEtaleStalk`, `AlgebraicGeometry.Scheme.toPointedEtaleStalk`,
  `AlgebraicGeometry.Scheme.pointedEtaleStalkToTarget`,
  `AlgebraicGeometry.Scheme.henselizationToPointedEtaleStalk`,
  `AlgebraicGeometry.Scheme.fromSpecPointedEtaleStalk`,
  `AlgebraicGeometry.Scheme.maximalIdeal_pointedEtaleStalk`,
  `AlgebraicGeometry.Scheme.isNoetherianRing_pointedEtaleStalk_iff`,
  `AlgebraicGeometry.Scheme.isRegularLocalRing_pointedEtaleStalk_iff`,
  `AlgebraicGeometry.Scheme.indEtale_pointedEtaleStalk`, and
  `AlgebraicGeometry.Scheme.pointedEtaleStalkResidueFieldEquiv`.
* `AlgebraicGeometry.Scheme.strictHenselization`,
  `AlgebraicGeometry.Scheme.toStrictHenselization`,
  `AlgebraicGeometry.Scheme.strictHenselizationToTarget`,
  `AlgebraicGeometry.Scheme.henselizationToStrictHenselization`,
  `AlgebraicGeometry.Scheme.fromSpecStrictHenselization`,
  `AlgebraicGeometry.Scheme.maximalIdeal_strictHenselization`,
  `AlgebraicGeometry.Scheme.strictHenselizationResidueFieldEquiv`,
  `AlgebraicGeometry.Scheme.instIsSepClosedResidueFieldStrictHenselization`,
  `AlgebraicGeometry.Scheme.isNoetherianRing_strictHenselization_iff`,
  `AlgebraicGeometry.Scheme.isRegularLocalRing_strictHenselization_iff`, and
  `AlgebraicGeometry.Scheme.indEtale_strictHenselization`.
-/

public section

open CategoryTheory IsLocalRing AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

private def residueFieldCarrierRingEquiv (X : Scheme.{u}) (x : X) :
    ↑(X.residueField x) ≃+* IsLocalRing.ResidueField (X.presheaf.stalk x) where
  toFun := id; invFun := id; left_inv _ := rfl; right_inv _ := rfl
  map_mul' _ _ := rfl; map_add' _ _ := rfl

section StalkAlgebraSetup

variable (X : Scheme.{u}) (x : X)

/-- Every `κ(x)`-algebra `Ω` carries a canonical `𝒪_{X, x}`-algebra structure via `X.residue x`. -/
noncomputable scoped instance instAlgebraStalkOfResidueField (Ω : Type*) [CommRing Ω]
    [Algebra (X.residueField x) Ω] : Algebra (X.presheaf.stalk x) Ω :=
  ((algebraMap (X.residueField x) Ω).comp (X.residue x).hom).toAlgebra

/-- The canonical structure map `𝒪_{X, x} → Ω` factors through `X.residue x : 𝒪_{X, x} → κ(x)`. -/
@[simp, grind =] theorem algebraMap_stalk_of_residueField_apply (Ω : Type*) [CommRing Ω]
    [Algebra (X.residueField x) Ω] (r : X.presheaf.stalk x) :
    algebraMap (X.presheaf.stalk x) Ω r = algebraMap (X.residueField x) Ω (X.residue x r) := rfl

/-- Scalar-tower compatibility `𝒪_{X, x} → κ(x) → Ω`. -/
scoped instance instIsScalarTowerStalkResidueField (Ω : Type*) [CommRing Ω]
    [Algebra (X.residueField x) Ω] : IsScalarTower (X.presheaf.stalk x) (X.residueField x) Ω :=
  .of_algebraMap_eq' rfl

/-- When `Ω` is a field extending `κ(x)`, `𝒪_{X, x} → Ω` is a local ring homomorphism. -/
scoped instance instIsLocalHomAlgebraMapStalkOfResidueField (Ω : Type*) [Field Ω]
    [Algebra (X.residueField x) Ω] : IsLocalHom (algebraMap (X.presheaf.stalk x) Ω) := by
  rw [IsScalarTower.algebraMap_eq (X.presheaf.stalk x) (X.residueField x) Ω]
  have : IsLocalHom (algebraMap (X.presheaf.stalk x) (X.residueField x)) :=
    inferInstanceAs (IsLocalHom (IsLocalRing.residue (X.presheaf.stalk x)))
  exact @RingHom.isLocalHom_comp _ _ _ _ _ _ _ _ inferInstance this

end StalkAlgebraSetup

section PointedEtaleStalk

variable (X : Scheme.{u}) (x : X) (Ω : Type u) [Field Ω] [Algebra (X.residueField x) Ω]

/-- The `Ω`-pointed étale stalk `𝒪^et_{X, (x, Ω)}` of `X` at `x : X`. -/
@[expose] noncomputable def pointedEtaleStalk : CommRingCat.{u} :=
  .of (TauCeti.StrictHenselization.algebra (X.presheaf.stalk x) Ω)

/-- Definitional unfolding of `X.pointedEtaleStalk x Ω`. -/
theorem pointedEtaleStalk_def :
    X.pointedEtaleStalk x Ω =
      .of (TauCeti.StrictHenselization.algebra (X.presheaf.stalk x) Ω) := rfl

/-- `X.pointedEtaleStalk x Ω` is a henselian local ring. -/
instance instHenselianLocalRingPointedEtaleStalk : HenselianLocalRing (X.pointedEtaleStalk x Ω) :=
  inferInstanceAs
    (HenselianLocalRing (TauCeti.StrictHenselization.algebra (X.presheaf.stalk x) Ω))

/-- The canonical structure homomorphism `𝒪_{X, x} ⟶ 𝒪^et_{X, (x, Ω)}`. -/
@[expose] noncomputable def toPointedEtaleStalk : X.presheaf.stalk x ⟶ X.pointedEtaleStalk x Ω :=
  CommRingCat.ofHom (algebraMap (X.presheaf.stalk x)
    (TauCeti.StrictHenselization.algebra (X.presheaf.stalk x) Ω))

/-- Definitional unfolding of `X.toPointedEtaleStalk x Ω`. -/
theorem toPointedEtaleStalk_def :
    X.toPointedEtaleStalk x Ω = CommRingCat.ofHom (algebraMap (X.presheaf.stalk x)
      (TauCeti.StrictHenselization.algebra (X.presheaf.stalk x) Ω)) := rfl

/-- The canonical `𝒪_{X, x}`-algebra structure on `X.pointedEtaleStalk x Ω`. -/
noncomputable instance instAlgebraStalkPointedEtaleStalk :
    Algebra (X.presheaf.stalk x) (X.pointedEtaleStalk x Ω) :=
  inferInstanceAs
    (Algebra (X.presheaf.stalk x) (TauCeti.StrictHenselization.algebra (X.presheaf.stalk x) Ω))

/-- `X.toPointedEtaleStalk x Ω` is a local ring homomorphism. -/
instance instIsLocalHomToPointedEtaleStalk : IsLocalHom (X.toPointedEtaleStalk x Ω).hom :=
  TauCeti.StrictHenselization.isLocalHom_algebraMap (X.presheaf.stalk x) Ω

/-- The canonical evaluation homomorphism `ε_{x, Ω} : 𝒪^et_{X, (x, Ω)} ⟶ Ω`. -/
@[expose] noncomputable def pointedEtaleStalkToTarget : X.pointedEtaleStalk x Ω ⟶ .of Ω :=
  CommRingCat.ofHom (TauCeti.StrictHenselization.toTarget (X.presheaf.stalk x) Ω).toRingHom

/-- Definitional unfolding of `X.pointedEtaleStalkToTarget x Ω`. -/
theorem pointedEtaleStalkToTarget_def :
    X.pointedEtaleStalkToTarget x Ω =
      CommRingCat.ofHom (TauCeti.StrictHenselization.toTarget (X.presheaf.stalk x) Ω).toRingHom :=
  rfl

/-- `X.pointedEtaleStalkToTarget x Ω` is a local ring homomorphism. -/
instance instIsLocalHomPointedEtaleStalkToTarget :
    IsLocalHom (X.pointedEtaleStalkToTarget x Ω).hom :=
  isLocalHom_toRingHom (TauCeti.StrictHenselization.toTarget (X.presheaf.stalk x) Ω)

/-- Compatibility of `X.toPointedEtaleStalk x Ω` and `X.pointedEtaleStalkToTarget x Ω` with the
residue-field structure map `𝒪_{X, x} ⟶ κ(x) ⟶ Ω`. -/
@[reassoc (attr := simp)] theorem toPointedEtaleStalk_pointedEtaleStalkToTarget :
    X.toPointedEtaleStalk x Ω ≫ X.pointedEtaleStalkToTarget x Ω =
      X.residue x ≫ CommRingCat.ofHom (algebraMap (X.residueField x) Ω) := by
  ext r; exact (TauCeti.StrictHenselization.toTarget (X.presheaf.stalk x) Ω).commutes r

/-- Elementwise evaluation of `X.pointedEtaleStalkToTarget x Ω` on images of
`X.toPointedEtaleStalk x Ω`. -/
@[simp, grind =] theorem pointedEtaleStalkToTarget_toPointedEtaleStalk_apply
    (r : X.presheaf.stalk x) :
    X.pointedEtaleStalkToTarget x Ω (X.toPointedEtaleStalk x Ω r) =
      algebraMap (X.residueField x) Ω (X.residue x r) :=
  congr($(X.toPointedEtaleStalk_pointedEtaleStalkToTarget x Ω) r)

/-- The canonical comparison homomorphism `ϑ_{x, Ω} : 𝒪ʰ_{X, x} ⟶ 𝒪^et_{X, (x, Ω)}`. -/
@[expose] noncomputable def henselizationToPointedEtaleStalk :
    X.henselization x ⟶ X.pointedEtaleStalk x Ω :=
  CommRingCat.ofHom (TauCeti.StrictHenselization.fromHenselization (X.presheaf.stalk x) Ω).toRingHom

/-- Definitional unfolding of `X.henselizationToPointedEtaleStalk x Ω`. -/
theorem henselizationToPointedEtaleStalk_def :
    X.henselizationToPointedEtaleStalk x Ω = CommRingCat.ofHom
      (TauCeti.StrictHenselization.fromHenselization (X.presheaf.stalk x) Ω).toRingHom := rfl

/-- `X.henselizationToPointedEtaleStalk x Ω` is local. -/
instance instIsLocalHomHenselizationToPointedEtaleStalk :
    IsLocalHom (X.henselizationToPointedEtaleStalk x Ω).hom :=
  isLocalHom_toRingHom (TauCeti.StrictHenselization.fromHenselization (X.presheaf.stalk x) Ω)

/-- Compatibility of `X.henselizationToPointedEtaleStalk x Ω` with the stalk structure maps. -/
@[reassoc (attr := simp)] theorem toHenselization_henselizationToPointedEtaleStalk :
    X.toHenselization x ≫ X.henselizationToPointedEtaleStalk x Ω = X.toPointedEtaleStalk x Ω := by
  ext r; exact (TauCeti.StrictHenselization.fromHenselization (X.presheaf.stalk x) Ω).commutes r

/-- Elementwise compatibility of `X.henselizationToPointedEtaleStalk x Ω` with
`X.toHenselization x`. -/
@[simp, grind =] theorem henselizationToPointedEtaleStalk_toHenselization_apply
    (r : X.presheaf.stalk x) :
    X.henselizationToPointedEtaleStalk x Ω (X.toHenselization x r) =
      X.toPointedEtaleStalk x Ω r :=
  congr($(X.toHenselization_henselizationToPointedEtaleStalk x Ω) r)

/-- The canonical morphism of schemes `η^et_{x, Ω} : Spec (X.pointedEtaleStalk x Ω) ⟶ X`. -/
@[expose] noncomputable def fromSpecPointedEtaleStalk : Spec (X.pointedEtaleStalk x Ω) ⟶ X :=
  Spec.map (X.toPointedEtaleStalk x Ω) ≫ X.fromSpecStalk x

/-- Definitional unfolding of `X.fromSpecPointedEtaleStalk x Ω`. -/
theorem fromSpecPointedEtaleStalk_def :
    X.fromSpecPointedEtaleStalk x Ω = Spec.map (X.toPointedEtaleStalk x Ω) ≫ X.fromSpecStalk x :=
  rfl

/-- `X.fromSpecPointedEtaleStalk x Ω` maps the closed point to `x`. -/
@[simp, grind =] theorem fromSpecPointedEtaleStalk_closedPoint :
    X.fromSpecPointedEtaleStalk x Ω (closedPoint (X.pointedEtaleStalk x Ω)) = x :=
  (congrArg (X.fromSpecStalk x) Spec_closedPoint).trans fromSpecStalk_closedPoint

/-- The preimage under `X.fromSpecPointedEtaleStalk x Ω` of any open neighborhood of `x` is `⊤`. -/
@[simp, grind =] theorem fromSpecPointedEtaleStalk_preimage_eq_top {U : X.Opens} (hxU : x ∈ U) :
    X.fromSpecPointedEtaleStalk x Ω ⁻¹ᵁ U = ⊤ :=
  Scheme.preimage_eq_top_of_closedPoint_mem _
    ((X.fromSpecPointedEtaleStalk_closedPoint x Ω).symm ▸ hxU)

/-- Factorization of `X.fromSpecPointedEtaleStalk x Ω` through `X.fromSpecHenselization x`. -/
@[reassoc (attr := simp)] theorem SpecMap_henselizationToPointedEtaleStalk_fromSpecHenselization :
    Spec.map (X.henselizationToPointedEtaleStalk x Ω) ≫ X.fromSpecHenselization x =
      X.fromSpecPointedEtaleStalk x Ω := by
  rw [fromSpecHenselization_def, fromSpecPointedEtaleStalk_def, ← Spec.map_comp_assoc,
    toHenselization_henselizationToPointedEtaleStalk]

/-- The maximal ideal of `X.pointedEtaleStalk x Ω` is the extension of `maximalIdeal 𝒪_{X, x}`. -/
theorem maximalIdeal_pointedEtaleStalk :
    maximalIdeal (X.pointedEtaleStalk x Ω) =
      (maximalIdeal (X.presheaf.stalk x)).map (X.toPointedEtaleStalk x Ω).hom :=
  TauCeti.StrictHenselization.maximalIdeal_eq_map (X.presheaf.stalk x) Ω

/-- `X.pointedEtaleStalk x Ω` is Noetherian if and only if the stalk `𝒪_{X, x}` is Noetherian. -/
@[simp] theorem isNoetherianRing_pointedEtaleStalk_iff :
    IsNoetherianRing (X.pointedEtaleStalk x Ω) ↔ IsNoetherianRing (X.presheaf.stalk x) :=
  TauCeti.StrictHenselization.isNoetherianRing_algebra_iff (X.presheaf.stalk x) Ω

/-- `X.pointedEtaleStalk x Ω` is a regular local ring if and only if `x ∈ X.regularLocus`. -/
@[simp] theorem isRegularLocalRing_pointedEtaleStalk_iff :
    IsRegularLocalRing (X.pointedEtaleStalk x Ω) ↔ x ∈ X.regularLocus :=
  (TauCeti.StrictHenselization.isRegularLocalRing_iff (X.presheaf.stalk x) Ω).trans
    X.mem_regularLocus.symm

end PointedEtaleStalk

section PointedSectionsAndResidueField

/-- Sections over an open `W` of `X` act on `X.pointedEtaleStalk x Ω` at `x : W` via the stalk. -/
noncomputable instance instAlgebraSectionsPointedEtaleStalk {X : Scheme.{u}} (W : X.Opens)
    (x : W) (Ω : Type u) [Field Ω] [Algebra (X.residueField x) Ω] :
    Algebra Γ(X, W) (X.pointedEtaleStalk x Ω) :=
  (X.presheaf.germ W x x.2 ≫ X.toPointedEtaleStalk x Ω).hom.toAlgebra

/-- Scalar-tower compatibility of `Γ(X, W) → 𝒪_{X, x} → 𝒪^et_{X, (x, Ω)}`. -/
instance instIsScalarTowerSectionsStalkPointedEtaleStalk {X : Scheme.{u}} (W : X.Opens) (x : W)
    (Ω : Type u) [Field Ω] [Algebra (X.residueField x) Ω] :
    IsScalarTower Γ(X, W) (X.presheaf.stalk x) (X.pointedEtaleStalk x Ω) :=
  .of_algebraMap_eq fun _ ↦ rfl

/-- For every affine open `W` of `X` and `x : W`, `X.pointedEtaleStalk x Ω` is ind-étale over
`Γ(X, W)`. -/
theorem indEtale_pointedEtaleStalk {X : Scheme.{u}} {W : X.Opens} (hW : IsAffineOpen W) (x : W)
    (Ω : Type u) [Field Ω] [Algebra (X.residueField x) Ω] :
    TauCeti.Algebra.IndEtale Γ(X, W) (X.pointedEtaleStalk x Ω) :=
  have := hW.isLocalization_stalk x
  have : TauCeti.Algebra.IndEtale Γ(X, W) (X.presheaf.stalk x) :=
    .of_isLocalization (hW.primeIdealOf x).asIdeal.primeCompl
  have : TauCeti.Algebra.IndEtale (X.presheaf.stalk x) (X.pointedEtaleStalk x Ω) :=
    TauCeti.StrictHenselization.indEtale (X.presheaf.stalk x) Ω
  .comp (S := X.presheaf.stalk x) _

variable (X : Scheme.{u}) (x : X) (Ω : Type u) [Field Ω] [Algebra (X.residueField x) Ω]
  [Algebra.IsSeparable (X.residueField x) Ω]

private lemma isSeparable_stalk_residueField
    [Algebra (IsLocalRing.ResidueField (X.presheaf.stalk x)) Ω]
    (hEq : ∀ z, algebraMap (IsLocalRing.ResidueField (X.presheaf.stalk x)) Ω z =
      algebraMap (X.residueField x) Ω ((residueFieldCarrierRingEquiv X x).symm z)) :
    Algebra.IsSeparable (IsLocalRing.ResidueField (X.presheaf.stalk x)) Ω := by
  let : Algebra (X.residueField x) (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    (residueFieldCarrierRingEquiv X x).toRingHom.toAlgebra
  have : IsScalarTower (X.residueField x) (IsLocalRing.ResidueField (X.presheaf.stalk x)) Ω :=
    .of_algebraMap_eq fun z ↦ (hEq ((residueFieldCarrierRingEquiv X x) z)).symm
  exact Algebra.isSeparable_tower_top_of_isSeparable (X.residueField x)
    (IsLocalRing.ResidueField (X.presheaf.stalk x)) Ω

/-- When `Ω` is separable algebraic over `κ(x)`, evaluation induces an `𝒪_{X, x}`-algebra
isomorphism `κ(𝒪^et_{X, (x, Ω)}) ≃ₐ[𝒪_{X, x}] Ω`. -/
noncomputable def pointedEtaleStalkResidueFieldEquiv :
    IsLocalRing.ResidueField (X.pointedEtaleStalk x Ω) ≃ₐ[X.presheaf.stalk x] Ω := by
  let : Algebra (IsLocalRing.ResidueField (X.presheaf.stalk x)) Ω :=
    ((algebraMap (X.residueField x) Ω).comp
      (residueFieldCarrierRingEquiv X x).symm.toRingHom).toAlgebra
  have : IsScalarTower (X.presheaf.stalk x) (IsLocalRing.ResidueField (X.presheaf.stalk x)) Ω :=
    .of_algebraMap_eq' rfl
  have : Algebra.IsSeparable (IsLocalRing.ResidueField (X.presheaf.stalk x)) Ω :=
    isSeparable_stalk_residueField X x Ω fun _ ↦ rfl
  exact TauCeti.StrictHenselization.residueFieldEquiv (X.presheaf.stalk x) Ω

/-- `X.pointedEtaleStalkResidueFieldEquiv x Ω` sends the residue of `a` to
`X.pointedEtaleStalkToTarget x Ω a`. -/
@[simp, grind =] theorem pointedEtaleStalkResidueFieldEquiv_residue
    (a : X.pointedEtaleStalk x Ω) :
    X.pointedEtaleStalkResidueFieldEquiv x Ω
        (IsLocalRing.residue (X.pointedEtaleStalk x Ω) a) =
      X.pointedEtaleStalkToTarget x Ω a := by
  let : Algebra (IsLocalRing.ResidueField (X.presheaf.stalk x)) Ω :=
    ((algebraMap (X.residueField x) Ω).comp
      (residueFieldCarrierRingEquiv X x).symm.toRingHom).toAlgebra
  have : IsScalarTower (X.presheaf.stalk x) (IsLocalRing.ResidueField (X.presheaf.stalk x)) Ω :=
    .of_algebraMap_eq' rfl
  have : Algebra.IsSeparable (IsLocalRing.ResidueField (X.presheaf.stalk x)) Ω :=
    isSeparable_stalk_residueField X x Ω fun _ ↦ rfl
  exact TauCeti.StrictHenselization.residueFieldEquiv_residue (X.presheaf.stalk x) Ω a

/-- The inverse of `X.pointedEtaleStalkResidueFieldEquiv x Ω` maps
`X.pointedEtaleStalkToTarget x Ω a` back to the residue of `a`. -/
@[simp, grind =] theorem pointedEtaleStalkResidueFieldEquiv_symm_pointedEtaleStalkToTarget
    (a : X.pointedEtaleStalk x Ω) :
    (X.pointedEtaleStalkResidueFieldEquiv x Ω).symm (X.pointedEtaleStalkToTarget x Ω a) =
      IsLocalRing.residue (X.pointedEtaleStalk x Ω) a :=
  (X.pointedEtaleStalkResidueFieldEquiv x Ω).symm_apply_eq.mpr
    (X.pointedEtaleStalkResidueFieldEquiv_residue x Ω a).symm

/-- When `Ω` is separable algebraic over `κ(x)` and separably closed, the residue field of
`X.pointedEtaleStalk x Ω` is separably closed. -/
instance instIsSepClosedResidueFieldPointedEtaleStalk [IsSepClosed Ω] :
    IsSepClosed (IsLocalRing.ResidueField (X.pointedEtaleStalk x Ω)) :=
  .of_ringEquiv (X.pointedEtaleStalkResidueFieldEquiv x Ω).symm.toRingEquiv

end PointedSectionsAndResidueField

section StrictHenselization

variable (X : Scheme.{u}) (x : X)

/-- The strict henselization `𝒪^sh_{X, x}` of a scheme `X` at a point `x : X`. -/
@[expose] noncomputable def strictHenselization : CommRingCat.{u} :=
  X.pointedEtaleStalk x (SeparableClosure (X.residueField x))

/-- Definitional unfolding of `X.strictHenselization x`. -/
theorem strictHenselization_def :
    X.strictHenselization x = X.pointedEtaleStalk x (SeparableClosure (X.residueField x)) := rfl

/-- `X.strictHenselization x` is a henselian local ring. -/
instance instHenselianLocalRingStrictHenselization :
    HenselianLocalRing (X.strictHenselization x) :=
  inferInstanceAs
    (HenselianLocalRing (X.pointedEtaleStalk x (SeparableClosure (X.residueField x))))

/-- The canonical structure homomorphism `ι^sh_x : 𝒪_{X, x} ⟶ 𝒪^sh_{X, x}`. -/
@[expose] noncomputable def toStrictHenselization :
    X.presheaf.stalk x ⟶ X.strictHenselization x :=
  X.toPointedEtaleStalk x (SeparableClosure (X.residueField x))

/-- Definitional unfolding of `X.toStrictHenselization x`. -/
theorem toStrictHenselization_def :
    X.toStrictHenselization x = X.toPointedEtaleStalk x (SeparableClosure (X.residueField x)) := rfl

/-- The canonical `𝒪_{X, x}`-algebra structure on `X.strictHenselization x`. -/
noncomputable instance instAlgebraStalkStrictHenselization :
    Algebra (X.presheaf.stalk x) (X.strictHenselization x) :=
  inferInstanceAs
    (Algebra (X.presheaf.stalk x) (X.pointedEtaleStalk x (SeparableClosure (X.residueField x))))

/-- `X.toStrictHenselization x` is a local ring homomorphism. -/
instance instIsLocalHomToStrictHenselization : IsLocalHom (X.toStrictHenselization x).hom :=
  inferInstanceAs (IsLocalHom (X.toPointedEtaleStalk x (SeparableClosure (X.residueField x))).hom)

/-- The canonical evaluation homomorphism `𝒪^sh_{X, x} ⟶ SeparableClosure κ(x)`. -/
@[expose] noncomputable def strictHenselizationToTarget :
    X.strictHenselization x ⟶ .of (SeparableClosure (X.residueField x)) :=
  X.pointedEtaleStalkToTarget x (SeparableClosure (X.residueField x))

/-- Definitional unfolding of `X.strictHenselizationToTarget x`. -/
theorem strictHenselizationToTarget_def :
    X.strictHenselizationToTarget x =
      X.pointedEtaleStalkToTarget x (SeparableClosure (X.residueField x)) := rfl

/-- `X.strictHenselizationToTarget x` is local. -/
instance instIsLocalHomStrictHenselizationToTarget :
    IsLocalHom (X.strictHenselizationToTarget x).hom :=
  inferInstanceAs
    (IsLocalHom (X.pointedEtaleStalkToTarget x (SeparableClosure (X.residueField x))).hom)

/-- Compatibility of `X.toStrictHenselization x` and `X.strictHenselizationToTarget x` with the
residue-field embedding `𝒪_{X, x} ⟶ κ(x) ⟶ SeparableClosure κ(x)`. -/
@[reassoc (attr := simp)] theorem toStrictHenselization_strictHenselizationToTarget :
    X.toStrictHenselization x ≫ X.strictHenselizationToTarget x =
      X.residue x ≫
        CommRingCat.ofHom (algebraMap (X.residueField x) (SeparableClosure (X.residueField x))) :=
  X.toPointedEtaleStalk_pointedEtaleStalkToTarget x (SeparableClosure (X.residueField x))

/-- Elementwise evaluation of `X.strictHenselizationToTarget x` on images of
`X.toStrictHenselization x`. -/
@[simp, grind =] theorem strictHenselizationToTarget_toStrictHenselization_apply
    (r : X.presheaf.stalk x) :
    X.strictHenselizationToTarget x (X.toStrictHenselization x r) =
      algebraMap (X.residueField x) (SeparableClosure (X.residueField x)) (X.residue x r) :=
  X.pointedEtaleStalkToTarget_toPointedEtaleStalk_apply x (SeparableClosure (X.residueField x)) r

/-- The canonical comparison homomorphism `ϑ^sh_x : 𝒪ʰ_{X, x} ⟶ 𝒪^sh_{X, x}`. -/
@[expose] noncomputable def henselizationToStrictHenselization :
    X.henselization x ⟶ X.strictHenselization x :=
  X.henselizationToPointedEtaleStalk x (SeparableClosure (X.residueField x))

/-- Definitional unfolding of `X.henselizationToStrictHenselization x`. -/
theorem henselizationToStrictHenselization_def :
    X.henselizationToStrictHenselization x =
      X.henselizationToPointedEtaleStalk x (SeparableClosure (X.residueField x)) := rfl

/-- `X.henselizationToStrictHenselization x` is local. -/
instance instIsLocalHomHenselizationToStrictHenselization :
    IsLocalHom (X.henselizationToStrictHenselization x).hom :=
  inferInstanceAs
    (IsLocalHom (X.henselizationToPointedEtaleStalk x (SeparableClosure (X.residueField x))).hom)

/-- Compatibility of `X.henselizationToStrictHenselization x` with the stalk structure maps. -/
@[reassoc (attr := simp)] theorem toHenselization_henselizationToStrictHenselization :
    X.toHenselization x ≫ X.henselizationToStrictHenselization x = X.toStrictHenselization x :=
  X.toHenselization_henselizationToPointedEtaleStalk x (SeparableClosure (X.residueField x))

/-- Elementwise compatibility of `X.henselizationToStrictHenselization x` with
`X.toHenselization x`. -/
@[simp, grind =] theorem henselizationToStrictHenselization_toHenselization_apply
    (r : X.presheaf.stalk x) :
    X.henselizationToStrictHenselization x (X.toHenselization x r) = X.toStrictHenselization x r :=
  X.henselizationToPointedEtaleStalk_toHenselization_apply x
    (SeparableClosure (X.residueField x)) r

/-- The canonical morphism of schemes `η^sh_x : Spec (X.strictHenselization x) ⟶ X`. -/
@[expose] noncomputable def fromSpecStrictHenselization : Spec (X.strictHenselization x) ⟶ X :=
  X.fromSpecPointedEtaleStalk x (SeparableClosure (X.residueField x))

/-- Definitional unfolding of `X.fromSpecStrictHenselization x`. -/
theorem fromSpecStrictHenselization_def :
    X.fromSpecStrictHenselization x =
      X.fromSpecPointedEtaleStalk x (SeparableClosure (X.residueField x)) := rfl

/-- `X.fromSpecStrictHenselization x` maps the closed point to `x`. -/
@[simp, grind =] theorem fromSpecStrictHenselization_closedPoint :
    X.fromSpecStrictHenselization x (closedPoint (X.strictHenselization x)) = x :=
  X.fromSpecPointedEtaleStalk_closedPoint x (SeparableClosure (X.residueField x))

/-- The preimage under `X.fromSpecStrictHenselization x` of any open neighborhood of `x` is `⊤`. -/
@[simp, grind =] theorem fromSpecStrictHenselization_preimage_eq_top {U : X.Opens} (hxU : x ∈ U) :
    X.fromSpecStrictHenselization x ⁻¹ᵁ U = ⊤ :=
  X.fromSpecPointedEtaleStalk_preimage_eq_top x (SeparableClosure (X.residueField x)) hxU

/-- Factorization of `X.fromSpecStrictHenselization x` through `X.fromSpecHenselization x`. -/
@[reassoc (attr := simp)] theorem SpecMap_henselizationToStrictHenselization_fromSpecHenselization :
    Spec.map (X.henselizationToStrictHenselization x) ≫ X.fromSpecHenselization x =
      X.fromSpecStrictHenselization x :=
  X.SpecMap_henselizationToPointedEtaleStalk_fromSpecHenselization x
    (SeparableClosure (X.residueField x))

/-- The maximal ideal of `X.strictHenselization x` is the extension of `maximalIdeal 𝒪_{X, x}`. -/
theorem maximalIdeal_strictHenselization :
    maximalIdeal (X.strictHenselization x) =
      (maximalIdeal (X.presheaf.stalk x)).map (X.toStrictHenselization x).hom :=
  X.maximalIdeal_pointedEtaleStalk x (SeparableClosure (X.residueField x))

/-- Canonical `𝒪_{X, x}`-algebra isomorphism `κ(𝒪^sh_{X, x}) ≃ₐ[𝒪_{X, x}] SeparableClosure κ(x)`. -/
noncomputable def strictHenselizationResidueFieldEquiv :
    IsLocalRing.ResidueField (X.strictHenselization x) ≃ₐ[X.presheaf.stalk x]
      SeparableClosure (X.residueField x) :=
  X.pointedEtaleStalkResidueFieldEquiv x (SeparableClosure (X.residueField x))

/-- Definitional unfolding of `X.strictHenselizationResidueFieldEquiv x`. -/
theorem strictHenselizationResidueFieldEquiv_def :
    X.strictHenselizationResidueFieldEquiv x =
      X.pointedEtaleStalkResidueFieldEquiv x (SeparableClosure (X.residueField x)) := (rfl)

/-- `X.strictHenselizationResidueFieldEquiv x` sends the residue of `a` to
`X.strictHenselizationToTarget x a`. -/
@[simp, grind =] theorem strictHenselizationResidueFieldEquiv_residue
    (a : X.strictHenselization x) :
    X.strictHenselizationResidueFieldEquiv x
        (IsLocalRing.residue (X.strictHenselization x) a) =
      X.strictHenselizationToTarget x a :=
  X.pointedEtaleStalkResidueFieldEquiv_residue x (SeparableClosure (X.residueField x)) a

/-- The inverse of `X.strictHenselizationResidueFieldEquiv x` maps
`X.strictHenselizationToTarget x a` back to the residue of `a`. -/
@[simp, grind =] theorem strictHenselizationResidueFieldEquiv_symm_strictHenselizationToTarget
    (a : X.strictHenselization x) :
    (X.strictHenselizationResidueFieldEquiv x).symm (X.strictHenselizationToTarget x a) =
      IsLocalRing.residue (X.strictHenselization x) a :=
  X.pointedEtaleStalkResidueFieldEquiv_symm_pointedEtaleStalkToTarget x
    (SeparableClosure (X.residueField x)) a

/-- The residue field of `X.strictHenselization x` is separably closed, making
`X.strictHenselization x` a strictly henselian local ring. -/
instance instIsSepClosedResidueFieldStrictHenselization :
    IsSepClosed (IsLocalRing.ResidueField (X.strictHenselization x)) :=
  inferInstanceAs
    (IsSepClosed
      (IsLocalRing.ResidueField (X.pointedEtaleStalk x (SeparableClosure (X.residueField x)))))

/-- `X.strictHenselization x` is Noetherian if and only if the stalk `𝒪_{X, x}` is Noetherian. -/
@[simp] theorem isNoetherianRing_strictHenselization_iff :
    IsNoetherianRing (X.strictHenselization x) ↔ IsNoetherianRing (X.presheaf.stalk x) :=
  X.isNoetherianRing_pointedEtaleStalk_iff x (SeparableClosure (X.residueField x))

/-- `X.strictHenselization x` is a regular local ring if and only if `x ∈ X.regularLocus`. -/
@[simp] theorem isRegularLocalRing_strictHenselization_iff :
    IsRegularLocalRing (X.strictHenselization x) ↔ x ∈ X.regularLocus :=
  X.isRegularLocalRing_pointedEtaleStalk_iff x (SeparableClosure (X.residueField x))

end StrictHenselization

section StrictSections

/-- Sections over an open `W` of `X` act on `X.strictHenselization x` at `x : W` via the stalk. -/
noncomputable instance instAlgebraSectionsStrictHenselization {X : Scheme.{u}} (W : X.Opens)
    (x : W) : Algebra Γ(X, W) (X.strictHenselization x) :=
  inferInstanceAs (Algebra Γ(X, W) (X.pointedEtaleStalk x (SeparableClosure (X.residueField x))))

/-- Scalar-tower compatibility of `Γ(X, W) → 𝒪_{X, x} → 𝒪^sh_{X, x}`. -/
instance instIsScalarTowerSectionsStalkStrictHenselization {X : Scheme.{u}} (W : X.Opens)
    (x : W) : IsScalarTower Γ(X, W) (X.presheaf.stalk x) (X.strictHenselization x) :=
  .of_algebraMap_eq fun _ ↦ rfl

/-- For every affine open `W` of `X` and `x : W`, `X.strictHenselization x` is ind-étale over
`Γ(X, W)`. -/
theorem indEtale_strictHenselization {X : Scheme.{u}} {W : X.Opens} (hW : IsAffineOpen W)
    (x : W) : TauCeti.Algebra.IndEtale Γ(X, W) (X.strictHenselization x) :=
  indEtale_pointedEtaleStalk hW x (SeparableClosure (X.residueField x))

end StrictSections

end AlgebraicGeometry.Scheme
