module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Adic

/-!
# Ringed-Space Forgetful Functors and Generic Scheme Support

This module bridges sheafy pre-adic spaces (`TauCeti.SheafyPreAdicSpace`) and adic spaces
(`TauCeti.AdicSpace`) to Grothendieck's category of locally ringed spaces
(`AlgebraicGeometry.LocallyRingedSpace`), establishing the generic global-section scheme support
morphism into `Spec`.

Every sheafy pre-adic space `X` has local stalks (`X.obj.isLocalRing`) and every morphism
`f : X ⟶ Y` induces local ring homomorphisms on stalks (`PreAdicSpace.isLocalHom_stalkMap`),
yielding faithful forgetful functors from `SheafyPreAdicSpace` and `AdicSpace` into
`AlgebraicGeometry.LocallyRingedSpace`. Via `AlgebraicGeometry.ΓSpec.locallyRingedSpaceAdjunction`,
morphisms `X.toLocallyRingedSpace ⟶ Spec R` correspond naturally and bijectively to ring
homomorphisms `R →+* Γ(X, 𝒪_X)`, factoring uniquely through `toSpecΓ X`, which sends each point `x`
to the prime ideal of global sections whose germ at `x` lies in `(X.obj.stalkValuation x).supp`.

## Main declarations

* `TauCeti.SheafyPreAdicSpace.toLocallyRingedSpace`,
  `TauCeti.SheafyPreAdicSpace.toLocallyRingedSpaceHom`,
  `TauCeti.SheafyPreAdicSpace.forgetToLocallyRingedSpace`: faithful forgetful functor from sheafy
  pre-adic spaces to locally ringed spaces.
* `TauCeti.SheafyPreAdicSpace.toSpecΓ`, `TauCeti.SheafyPreAdicSpace.toSpecHomEquiv`: canonical
  scheme support morphism `X^{\mathrm{LRS}} ⟶ Spec Γ(X, 𝒪_X)` and universal `Spec R` bijection.
* `TauCeti.AdicSpace.toLocallyRingedSpace`, `TauCeti.AdicSpace.forgetToLocallyRingedSpace`,
  `TauCeti.AdicSpace.toSpecΓ`, `TauCeti.AdicSpace.toSpecΓ_def`,
  `TauCeti.AdicSpace.toSpecHomEquiv`: locally ringed space bridge and canonical scheme support
  morphism on `AdicSpace`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace TauCeti

universe u

namespace SheafyPreAdicSpace

/-- The locally ringed space underlying a sheafy pre-adic space `X`, equipping
`forgetToRingSheafedSpace.obj X` with `X.obj.isLocalRing`. -/
@[implicit_reducible]
noncomputable def toLocallyRingedSpace (X : SheafyPreAdicSpace.{u}) :
    AlgebraicGeometry.LocallyRingedSpace.{u} where
  toSheafedSpace := forgetToRingSheafedSpace.obj X
  isLocalRing := X.obj.isLocalRing

/-- Definitional unfolding of `SheafyPreAdicSpace.toLocallyRingedSpace`. -/
theorem toLocallyRingedSpace_def (X : SheafyPreAdicSpace.{u}) :
    X.toLocallyRingedSpace = ⟨forgetToRingSheafedSpace.obj X, X.obj.isLocalRing⟩ := rfl

/-- The sheafed space of `X.toLocallyRingedSpace` is `forgetToRingSheafedSpace.obj X`. -/
@[grind =]
theorem toLocallyRingedSpace_toSheafedSpace (X : SheafyPreAdicSpace.{u}) :
    X.toLocallyRingedSpace.toSheafedSpace = forgetToRingSheafedSpace.obj X := rfl

@[simp, grind =]
theorem toLocallyRingedSpace_toPresheafedSpace (X : SheafyPreAdicSpace.{u}) :
    X.toLocallyRingedSpace.toPresheafedSpace = X.obj.toRingPresheafedSpace := rfl

@[simp, grind =]
theorem toLocallyRingedSpace_toTopCat (X : SheafyPreAdicSpace.{u}) :
    X.toLocallyRingedSpace.toTopCat = X.obj.toTopCat := rfl

/-- The morphism of locally ringed spaces induced by a morphism `f : X ⟶ Y` of sheafy pre-adic
spaces; locality on stalks comes from `PreAdicSpace.isLocalHom_stalkMap`. -/
noncomputable def toLocallyRingedSpaceHom {X Y : SheafyPreAdicSpace.{u}} (f : X ⟶ Y) :
    X.toLocallyRingedSpace ⟶ Y.toLocallyRingedSpace :=
  LocallyRingedSpace.homMk (forgetToRingSheafedSpace.map f) fun x ↦
    PreAdicSpace.Hom.stalkMap_def f.hom x ▸ PreAdicSpace.isLocalHom_stalkMap f.hom x

/-- Definitional unfolding of `SheafyPreAdicSpace.toLocallyRingedSpaceHom`. -/
theorem toLocallyRingedSpaceHom_def {X Y : SheafyPreAdicSpace.{u}} (f : X ⟶ Y) :
    toLocallyRingedSpaceHom f =
      LocallyRingedSpace.homMk (forgetToRingSheafedSpace.map f) fun x ↦
        PreAdicSpace.Hom.stalkMap_def f.hom x ▸ PreAdicSpace.isLocalHom_stalkMap f.hom x := rfl

@[simp, grind =]
theorem toLocallyRingedSpaceHom_toHom {X Y : SheafyPreAdicSpace.{u}} (f : X ⟶ Y) :
    (toLocallyRingedSpaceHom f).toHom = PreAdicSpace.toRingPresheafedSpaceHom f.hom.toHom := rfl

@[simp, grind =]
theorem toLocallyRingedSpaceHom_base {X Y : SheafyPreAdicSpace.{u}} (f : X ⟶ Y) :
    (toLocallyRingedSpaceHom f).base = f.hom.base := rfl

@[simp, grind =]
theorem toLocallyRingedSpaceHom_id (X : SheafyPreAdicSpace.{u}) :
    toLocallyRingedSpaceHom (𝟙 X) = 𝟙 X.toLocallyRingedSpace := by
  ext1
  exact CategoryTheory.Functor.map_id (TopCommRingCat.isCompleteSeparated.ι ⋙
    forget₂ TopCommRingCat CommRingCat).mapPresheaf X.obj.toPresheafedSpace

@[simp, grind =]
theorem toLocallyRingedSpaceHom_comp {X Y Z : SheafyPreAdicSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toLocallyRingedSpaceHom (f ≫ g) =
      toLocallyRingedSpaceHom f ≫ toLocallyRingedSpaceHom g := by
  ext1
  exact CategoryTheory.Functor.map_comp (TopCommRingCat.isCompleteSeparated.ι ⋙
    forget₂ TopCommRingCat CommRingCat).mapPresheaf f.hom.toHom g.hom.toHom

/-- The forgetful functor from sheafy pre-adic spaces to Grothendieck's category of locally ringed
spaces, forgetting section-ring topologies and residue-field valuations. -/
@[implicit_reducible]
noncomputable def forgetToLocallyRingedSpace :
    SheafyPreAdicSpace.{u} ⥤ AlgebraicGeometry.LocallyRingedSpace.{u} where
  obj := toLocallyRingedSpace
  map := toLocallyRingedSpaceHom
  map_id := toLocallyRingedSpaceHom_id
  map_comp := toLocallyRingedSpaceHom_comp

@[simp, grind =]
theorem forgetToLocallyRingedSpace_obj (X : SheafyPreAdicSpace.{u}) :
    forgetToLocallyRingedSpace.obj X = X.toLocallyRingedSpace := rfl

@[simp, grind =]
theorem forgetToLocallyRingedSpace_map {X Y : SheafyPreAdicSpace.{u}} (f : X ⟶ Y) :
    forgetToLocallyRingedSpace.map f = toLocallyRingedSpaceHom f := rfl

/-- The forgetful functor from sheafy pre-adic spaces to locally ringed spaces is faithful,
because continuous ring homomorphisms are determined by their underlying ring homomorphisms. -/
instance instFaithfulForgetToLocallyRingedSpace : forgetToLocallyRingedSpace.{u}.Faithful where
  map_injective h := forgetToRingSheafedSpace.map_injective
    (InducedCategory.hom_ext (congrArg LocallyRingedSpace.Hom.toHom h))

/-- The canonical scheme support morphism `X^{\mathrm{LRS}} ⟶ Spec Γ(X^{\mathrm{LRS}})` given by
the unit of the global-sections/spectrum adjunction on locally ringed spaces. -/
noncomputable def toSpecΓ (X : SheafyPreAdicSpace.{u}) :
    X.toLocallyRingedSpace ⟶
      Spec.locallyRingedSpaceObj (LocallyRingedSpace.Γ.obj (op X.toLocallyRingedSpace)) :=
  X.toLocallyRingedSpace.toΓSpec

/-- Definitional unfolding of `SheafyPreAdicSpace.toSpecΓ`. -/
theorem toSpecΓ_def (X : SheafyPreAdicSpace.{u}) :
    X.toSpecΓ = X.toLocallyRingedSpace.toΓSpec := rfl

/-- Naturality of `SheafyPreAdicSpace.toSpecΓ` with respect to morphisms of sheafy pre-adic
spaces. -/
@[reassoc]
theorem toSpecΓ_naturality {X Y : SheafyPreAdicSpace.{u}} (f : X ⟶ Y) :
    toLocallyRingedSpaceHom f ≫ Y.toSpecΓ =
      X.toSpecΓ ≫
        Spec.locallyRingedSpaceMap (LocallyRingedSpace.Γ.map (toLocallyRingedSpaceHom f).op) :=
  identityToΓSpec.naturality (toLocallyRingedSpaceHom f)

/-- Universal property of `toSpecΓ`: morphisms `X.toLocallyRingedSpace ⟶ Spec R` of locally ringed
spaces correspond bijectively to ring homomorphisms `R →+* Γ(X, 𝒪_X)` via
`AlgebraicGeometry.ΓSpec.locallyRingedSpaceAdjunction`. -/
noncomputable def toSpecHomEquiv (X : SheafyPreAdicSpace.{u}) (R : Type u) [CommRing R] :
    (X.toLocallyRingedSpace ⟶ Spec.locallyRingedSpaceObj (CommRingCat.of R)) ≃
      (R →+* LocallyRingedSpace.Γ.obj (op X.toLocallyRingedSpace)) :=
  (ΓSpec.locallyRingedSpaceAdjunction.homEquiv X.toLocallyRingedSpace
    (op (CommRingCat.of R))).symm.trans
    { toFun := fun g ↦ g.unop.hom
      invFun := fun φ ↦ op (CommRingCat.ofHom φ)
      left_inv := fun _ ↦ Quiver.Hom.unop_inj (CommRingCat.hom_ext rfl)
      right_inv := fun _ ↦ rfl }

/-- Evaluation formula for `SheafyPreAdicSpace.toSpecHomEquiv`. -/
@[grind =]
theorem toSpecHomEquiv_apply (X : SheafyPreAdicSpace.{u}) {R : Type u} [CommRing R]
    (β : X.toLocallyRingedSpace ⟶ Spec.locallyRingedSpaceObj (CommRingCat.of R)) :
    X.toSpecHomEquiv R β =
      ((ΓSpec.locallyRingedSpaceAdjunction.homEquiv X.toLocallyRingedSpace
        (op (CommRingCat.of R))).symm β).unop.hom := rfl

/-- The inverse of `SheafyPreAdicSpace.toSpecHomEquiv` factors `Spec(φ)` through `X.toSpecΓ`. -/
@[grind =]
theorem toSpecHomEquiv_symm_apply (X : SheafyPreAdicSpace.{u}) {R : Type u} [CommRing R]
    (φ : R →+* LocallyRingedSpace.Γ.obj (op X.toLocallyRingedSpace)) :
    (X.toSpecHomEquiv R).symm φ =
      X.toSpecΓ ≫ Spec.locallyRingedSpaceMap (CommRingCat.ofHom φ) := rfl

/-- Every morphism `X.toLocallyRingedSpace ⟶ Spec R` of locally ringed spaces factors uniquely
through `X.toSpecΓ`. -/
theorem existsUnique_toSpecΓ_comp_locallyRingedSpaceMap (X : SheafyPreAdicSpace.{u})
    {R : Type u} [CommRing R]
    (β : X.toLocallyRingedSpace ⟶ Spec.locallyRingedSpaceObj (CommRingCat.of R)) :
    ∃! φ : R →+* LocallyRingedSpace.Γ.obj (op X.toLocallyRingedSpace),
      X.toSpecΓ ≫ Spec.locallyRingedSpaceMap (CommRingCat.ofHom φ) = β :=
  ⟨X.toSpecHomEquiv R β, (X.toSpecHomEquiv R).symm_apply_apply β, fun _ hφ ↦
    (X.toSpecHomEquiv R).symm.injective (hφ.trans ((X.toSpecHomEquiv R).symm_apply_apply β).symm)⟩

/-- A global section lies in `(X.toSpecΓ.base x).asIdeal` iff its germ at `x` lies in the
maximal ideal of the stalk at `x`. -/
@[grind =]
theorem mem_toSpecΓ_base_asIdeal_iff_maximalIdeal (X : SheafyPreAdicSpace.{u})
    (x : X.toLocallyRingedSpace)
    (s : LocallyRingedSpace.Γ.obj (op X.toLocallyRingedSpace)) :
    s ∈ ((X.toSpecΓ.base x :
        PrimeSpectrum (LocallyRingedSpace.Γ.obj (op X.toLocallyRingedSpace)))).asIdeal ↔
      X.toLocallyRingedSpace.presheaf.germ ⊤ x (Opens.mem_top x) s ∈
        IsLocalRing.maximalIdeal (X.toLocallyRingedSpace.presheaf.stalk x) := Iff.rfl

/-- Set-level description of `(X.toSpecΓ.base x).asIdeal` via `maximalIdeal 𝒪_{X, x}`. -/
theorem toSpecΓ_base_asIdeal_coe_eq_maximalIdeal (X : SheafyPreAdicSpace.{u})
    (x : X.toLocallyRingedSpace) :
    (((X.toSpecΓ.base x :
        PrimeSpectrum (LocallyRingedSpace.Γ.obj (op X.toLocallyRingedSpace)))).asIdeal :
        Set (LocallyRingedSpace.Γ.obj (op X.toLocallyRingedSpace))) =
      {s | X.toLocallyRingedSpace.presheaf.germ ⊤ x (Opens.mem_top x) s ∈
        IsLocalRing.maximalIdeal (X.toLocallyRingedSpace.presheaf.stalk x)} := rfl

/-- At a point `x` of `X`, a global section belongs to `(X.toSpecΓ.base x).asIdeal` if and only if
its germ at `x` lies in the support of the stalk valuation `X.obj.stalkValuation x`. -/
theorem mem_toSpecΓ_base_asIdeal_iff_stalkValuation (X : SheafyPreAdicSpace.{u}) (x : X.obj)
    (s : LocallyRingedSpace.Γ.obj (op X.toLocallyRingedSpace)) :
    s ∈ ((X.toSpecΓ.base x :
        PrimeSpectrum (LocallyRingedSpace.Γ.obj (op X.toLocallyRingedSpace)))).asIdeal ↔
      X.obj.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x) s ∈
        (X.obj.stalkValuation x).supp := by
  rw [PreAdicSpace.supp_stalkValuation]; rfl

/-- Set-level description of `(X.toSpecΓ.base x).asIdeal` as the global sections killed by the
stalk valuation `X.obj.stalkValuation x`. -/
theorem toSpecΓ_base_asIdeal_coe_eq_stalkValuation (X : SheafyPreAdicSpace.{u}) (x : X.obj) :
    (((X.toSpecΓ.base x :
        PrimeSpectrum (LocallyRingedSpace.Γ.obj (op X.toLocallyRingedSpace)))).asIdeal :
        Set (LocallyRingedSpace.Γ.obj (op X.toLocallyRingedSpace))) =
      {s | X.obj.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x) s ∈
        (X.obj.stalkValuation x).supp} :=
  Set.ext (mem_toSpecΓ_base_asIdeal_iff_stalkValuation X x)

end SheafyPreAdicSpace

namespace AdicSpace

/-- The locally ringed space underlying an adic space `X`. -/
@[implicit_reducible]
noncomputable def toLocallyRingedSpace (X : AdicSpace.{u}) :
    AlgebraicGeometry.LocallyRingedSpace.{u} :=
  (toSheafyPreAdicSpace.obj X).toLocallyRingedSpace

/-- Definitional unfolding of `AdicSpace.toLocallyRingedSpace`. -/
theorem toLocallyRingedSpace_def (X : AdicSpace.{u}) :
    X.toLocallyRingedSpace = (toSheafyPreAdicSpace.obj X).toLocallyRingedSpace := rfl

/-- The forgetful functor from adic spaces to locally ringed spaces, restricting
`SheafyPreAdicSpace.forgetToLocallyRingedSpace` along `AdicSpace.toSheafyPreAdicSpace`. -/
@[implicit_reducible]
noncomputable def forgetToLocallyRingedSpace :
    AdicSpace.{u} ⥤ AlgebraicGeometry.LocallyRingedSpace.{u} :=
  toSheafyPreAdicSpace ⋙ SheafyPreAdicSpace.forgetToLocallyRingedSpace

/-- Definitional unfolding of `AdicSpace.forgetToLocallyRingedSpace`. -/
theorem forgetToLocallyRingedSpace_def :
    forgetToLocallyRingedSpace.{u} =
      toSheafyPreAdicSpace ⋙ SheafyPreAdicSpace.forgetToLocallyRingedSpace := rfl

@[simp, grind =]
theorem forgetToLocallyRingedSpace_obj (X : AdicSpace.{u}) :
    forgetToLocallyRingedSpace.obj X = X.toLocallyRingedSpace := rfl

@[simp, grind =]
theorem forgetToLocallyRingedSpace_map {X Y : AdicSpace.{u}} (f : X ⟶ Y) :
    forgetToLocallyRingedSpace.map f =
      SheafyPreAdicSpace.toLocallyRingedSpaceHom (toSheafyPreAdicSpace.map f) := rfl

/-- The forgetful functor from adic spaces to locally ringed spaces is faithful. -/
instance instFaithfulForgetToLocallyRingedSpace : forgetToLocallyRingedSpace.{u}.Faithful :=
  inferInstanceAs (toSheafyPreAdicSpace ⋙ SheafyPreAdicSpace.forgetToLocallyRingedSpace).Faithful

/-- The canonical scheme support morphism `X^{\mathrm{LRS}} ⟶ Spec Γ(X^{\mathrm{LRS}})` of an adic
space `X`. -/
noncomputable def toSpecΓ (X : AdicSpace.{u}) :
    X.toLocallyRingedSpace ⟶
      Spec.locallyRingedSpaceObj (LocallyRingedSpace.Γ.obj (op X.toLocallyRingedSpace)) :=
  (toSheafyPreAdicSpace.obj X).toSpecΓ

/-- Definitional unfolding of `AdicSpace.toSpecΓ`. -/
theorem toSpecΓ_def (X : AdicSpace.{u}) : X.toSpecΓ = (toSheafyPreAdicSpace.obj X).toSpecΓ := rfl

/-- Naturality of `AdicSpace.toSpecΓ` with respect to morphisms of adic spaces. -/
@[reassoc]
theorem toSpecΓ_naturality {X Y : AdicSpace.{u}} (f : X ⟶ Y) :
    forgetToLocallyRingedSpace.map f ≫ Y.toSpecΓ =
      X.toSpecΓ ≫
        Spec.locallyRingedSpaceMap
          (LocallyRingedSpace.Γ.map (forgetToLocallyRingedSpace.map f).op) :=
  SheafyPreAdicSpace.toSpecΓ_naturality (toSheafyPreAdicSpace.map f)

/-- Universal property of `toSpecΓ` for an adic space `X`: morphisms
`X.toLocallyRingedSpace ⟶ Spec R` correspond bijectively to ring homomorphisms `R →+* Γ(X, 𝒪_X)`. -/
noncomputable def toSpecHomEquiv (X : AdicSpace.{u}) (R : Type u) [CommRing R] :
    (X.toLocallyRingedSpace ⟶ Spec.locallyRingedSpaceObj (CommRingCat.of R)) ≃
      (R →+* LocallyRingedSpace.Γ.obj (op X.toLocallyRingedSpace)) :=
  (toSheafyPreAdicSpace.obj X).toSpecHomEquiv R

/-- Evaluation formula for `AdicSpace.toSpecHomEquiv`. -/
@[grind =]
theorem toSpecHomEquiv_apply (X : AdicSpace.{u}) {R : Type u} [CommRing R]
    (β : X.toLocallyRingedSpace ⟶ Spec.locallyRingedSpaceObj (CommRingCat.of R)) :
    X.toSpecHomEquiv R β = (toSheafyPreAdicSpace.obj X).toSpecHomEquiv R β := rfl

/-- The inverse of `AdicSpace.toSpecHomEquiv` factors `Spec(φ)` through `X.toSpecΓ`. -/
@[grind =]
theorem toSpecHomEquiv_symm_apply (X : AdicSpace.{u}) {R : Type u} [CommRing R]
    (φ : R →+* LocallyRingedSpace.Γ.obj (op X.toLocallyRingedSpace)) :
    (X.toSpecHomEquiv R).symm φ =
      X.toSpecΓ ≫ Spec.locallyRingedSpaceMap (CommRingCat.ofHom φ) := rfl

/-- Every morphism `X.toLocallyRingedSpace ⟶ Spec R` from an adic space factors uniquely through
`X.toSpecΓ`. -/
theorem existsUnique_toSpecΓ_comp_locallyRingedSpaceMap (X : AdicSpace.{u})
    {R : Type u} [CommRing R]
    (β : X.toLocallyRingedSpace ⟶ Spec.locallyRingedSpaceObj (CommRingCat.of R)) :
    ∃! φ : R →+* LocallyRingedSpace.Γ.obj (op X.toLocallyRingedSpace),
      X.toSpecΓ ≫ Spec.locallyRingedSpaceMap (CommRingCat.ofHom φ) = β :=
  (toSheafyPreAdicSpace.obj X).existsUnique_toSpecΓ_comp_locallyRingedSpaceMap β

/-- A global section lies in `(X.toSpecΓ.base x).asIdeal` iff its germ at `x` lies in the
maximal ideal of the stalk at `x`. -/
@[grind =]
theorem mem_toSpecΓ_base_asIdeal_iff_maximalIdeal (X : AdicSpace.{u})
    (x : X.toLocallyRingedSpace)
    (s : LocallyRingedSpace.Γ.obj (op X.toLocallyRingedSpace)) :
    s ∈ ((X.toSpecΓ.base x :
        PrimeSpectrum (LocallyRingedSpace.Γ.obj (op X.toLocallyRingedSpace)))).asIdeal ↔
      X.toLocallyRingedSpace.presheaf.germ ⊤ x (Opens.mem_top x) s ∈
        IsLocalRing.maximalIdeal (X.toLocallyRingedSpace.presheaf.stalk x) := Iff.rfl

/-- At a point `x` of an adic space `X`, a global section belongs to `(X.toSpecΓ.base x).asIdeal`
if and only if its germ at `x` lies in `(X.obj.stalkValuation x).supp`. -/
theorem mem_toSpecΓ_base_asIdeal_iff_stalkValuation (X : AdicSpace.{u}) (x : X.obj)
    (s : LocallyRingedSpace.Γ.obj (op X.toLocallyRingedSpace)) :
    s ∈ ((X.toSpecΓ.base x :
        PrimeSpectrum (LocallyRingedSpace.Γ.obj (op X.toLocallyRingedSpace)))).asIdeal ↔
      X.obj.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x) s ∈
        (X.obj.stalkValuation x).supp :=
  SheafyPreAdicSpace.mem_toSpecΓ_base_asIdeal_iff_stalkValuation (toSheafyPreAdicSpace.obj X) x s

/-- Set-level description of `(X.toSpecΓ.base x).asIdeal` on an adic space `X` via the stalk
valuation support `(X.obj.stalkValuation x).supp`. -/
theorem toSpecΓ_base_asIdeal_coe_eq_stalkValuation (X : AdicSpace.{u}) (x : X.obj) :
    (((X.toSpecΓ.base x :
        PrimeSpectrum (LocallyRingedSpace.Γ.obj (op X.toLocallyRingedSpace)))).asIdeal :
        Set (LocallyRingedSpace.Γ.obj (op X.toLocallyRingedSpace))) =
      {s | X.obj.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x) s ∈
        (X.obj.stalkValuation x).supp} :=
  Set.ext (mem_toSpecΓ_base_asIdeal_iff_stalkValuation X x)

end AdicSpace

end TauCeti
