module

public import PaperLib.AlgebraicGeometry.Endomorphism.Hopfian.Basic
public import PaperLib.RingTheory.Noetherian.Hopfian
public import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms

import TauCeti.AlgebraicGeometry.AffineScheme

/-!
# Affine Anti-Isomorphisms, Proper-to-Affine Factorization, and Closed-Immersion Rigidity

On affine schemes and affine `R`-schemes, contravariant global-section pullback upgrades to monoid
and group anti-isomorphisms (`endAppTopMulEquiv`, `autAppTopMulEquiv`, `overEndAppTopMulEquiv`,
`overAutAppTopMulEquiv`), identifying closed-immersion rigidity with the Hopfian property on global
sections (`isClosedImmersionRigid_iff_isHopfian`,
`Scheme.isRelClosedImmersionRigid_iff_algebra_isHopfian`). For morphisms with bijective `appTop`
(in particular universally closed geometrically reduced connected or geometrically integral
`k`-schemes), `S`-morphisms into affine `S`-schemes factor uniquely through sections and
`End M`/`Aut M` of invertible sheaves reduce to the base ring/field. Finally, Noetherian schemes
are closed-immersion rigid (`IsNoetherian.isClosedImmersionRigid`) and affine morphisms locally of
finite type are relatively closed-immersion rigid over arbitrary bases
(`Scheme.Hom.instIsRelClosedImmersionRigidOfIsAffineHom`, Vasconcelos's theorem).

## Main declarations

* `AlgebraicGeometry.Scheme.endAppTopMulEquiv`, `AlgebraicGeometry.Scheme.autAppTopMulEquiv`,
  `AlgebraicGeometry.Scheme.overEndAppTopMulEquiv`, and
  `AlgebraicGeometry.Scheme.overAutAppTopMulEquiv`: affine monoid and group anti-isomorphisms.
* `AlgebraicGeometry.isClosedImmersionRigid_iff_isHopfian` and
  `AlgebraicGeometry.Scheme.isRelClosedImmersionRigid_iff_algebra_isHopfian`: affine equivalence
  between closed-immersion rigidity and Hopfian rings/algebras.
* `AlgebraicGeometry.Scheme.Hom.sectionEquivHomOverOfAppTopBijective`,
  `AlgebraicGeometry.Scheme.Hom.existsUnique_section_comp_eq_of_appTop_bijective`,
  `AlgebraicGeometry.Scheme.Hom.isIso_of_appTop_bijective`,
  `AlgebraicGeometry.Scheme.Hom.uniqueEndOverOfIsAffineOfAppTopBijective`,
  `AlgebraicGeometry.Scheme.Hom.globalSectionsBaseRingEquivEnd`,
  `AlgebraicGeometry.Scheme.Hom.unitsGlobalSectionsBaseMulEquivAut`, and their field
  specializations `Scheme.sectionEquivHomOverOfGeometricallyReducedConnected`,
  `Scheme.sectionEquivHomOverOfGeometricallyIntegral`,
  `Scheme.fieldRingEquivEndOfGeometricallyReducedConnected`,
  `Scheme.unitsFieldMulEquivAutOfGeometricallyReducedConnected`,
  `Scheme.fieldRingEquivEndOfGeometricallyIntegral`,
  `Scheme.unitsFieldMulEquivAutOfGeometricallyIntegral`.
* `AlgebraicGeometry.IsClosedImmersion.isIso_of_endomorphism`,
  `AlgebraicGeometry.IsNoetherian.isClosedImmersionRigid`,
  `AlgebraicGeometry.IsClosedImmersion.isIso_and_isIso_of_mutual`,
  `AlgebraicGeometry.Scheme.Hom.instIsRelClosedImmersionRigidOfIsAffineHom`, and
  `AlgebraicGeometry.IsClosedImmersion.isIso_of_comp_eq_of_isAffineHom`: Noetherian and Vasconcelos
  closed-immersion rigidity.
-/

@[expose] public section
open CategoryTheory Limits TopologicalSpace AlgebraicGeometry
universe u
noncomputable section

/-! ### 1. Affine Endomorphism Anti-Isomorphisms and Proper-to-Affine Factorization -/

namespace AlgebraicGeometry.Scheme
private lemma toSpecΓ_specMap_isoSpec_inv_appTop {X Y : Scheme.{u}} [IsAffine Y]
    (φ : Γ(Y, ⊤) ⟶ Γ(X, ⊤)) :
    (X.toSpecΓ ≫ Spec.map φ ≫ Y.isoSpec.inv).appTop = φ := by
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.isoSpec_inv_appTop,
    Scheme.toSpecΓ_appTop, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- On an affine scheme `X`, `Scheme.endAppTopMulHom X` upgrades to a monoid isomorphism
`End X ≃* (Γ(X, ⊤) →+* Γ(X, ⊤))ᵐᵒᵖ`. -/
def endAppTopMulEquiv (X : Scheme.{u}) [IsAffine X] :
    End X ≃* (Γ(X, ⊤) →+* Γ(X, ⊤))ᵐᵒᵖ where
  toFun := endAppTopMulHom X
  invFun φ := End.of (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ.unop) ≫ X.isoSpec.inv)
  left_inv f := by
    ext1; apply ext_of_isAffine; exact toSpecΓ_specMap_isoSpec_inv_appTop f.asHom.appTop
  right_inv φ := by
    apply MulOpposite.unop_injective; ext s
    have h := toSpecΓ_specMap_isoSpec_inv_appTop (X := X) (Y := X) (CommRingCat.ofHom φ.unop)
    exact congr(($h).hom s)
  map_mul' := (endAppTopMulHom X).map_mul

/-- Forward action of `endAppTopMulEquiv X` agrees with `endAppTopMulHom X`. -/
@[simp, grind =] theorem endAppTopMulEquiv_apply (X : Scheme.{u}) [IsAffine X] (f : End X) :
    endAppTopMulEquiv X f = endAppTopMulHom X f := rfl

/-- Underlying scheme morphism of `(endAppTopMulEquiv X).symm φ`. -/
@[grind =] theorem endAppTopMulEquiv_symm_apply_asHom (X : Scheme.{u}) [IsAffine X]
    (φ : (Γ(X, ⊤) →+* Γ(X, ⊤))ᵐᵒᵖ) :
    ((endAppTopMulEquiv X).symm φ).asHom =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ.unop) ≫ X.isoSpec.inv := rfl

/-- Action on global sections `Γ(X, ⊤)` of `(endAppTopMulEquiv X).symm φ`. -/
@[simp, grind =] theorem endAppTopMulEquiv_symm_appTop_apply (X : Scheme.{u}) [IsAffine X]
    (φ : (Γ(X, ⊤) →+* Γ(X, ⊤))ᵐᵒᵖ) (s : Γ(X, ⊤)) :
    ((endAppTopMulEquiv X).symm φ).asHom.appTop s = φ.unop s := by
  have h := MulOpposite.op_injective ((endAppTopMulEquiv X).apply_symm_apply φ)
  exact congr($h s)

/-- On an affine scheme `X`, `Scheme.autAppTopMulHom X` upgrades to a group isomorphism
`Aut X ≃* (Γ(X, ⊤) ≃+* Γ(X, ⊤))ᵐᵒᵖ`. -/
def autAppTopMulEquiv (X : Scheme.{u}) [IsAffine X] :
    Aut X ≃* (Γ(X, ⊤) ≃+* Γ(X, ⊤))ᵐᵒᵖ where
  toFun := autAppTopMulHom X
  invFun e := Aut.of
    { hom := ((endAppTopMulEquiv X).symm (MulOpposite.op e.unop.toRingHom)).asHom
      inv := ((endAppTopMulEquiv X).symm (MulOpposite.op e.unop.symm.toRingHom)).asHom
      hom_inv_id := by
        have hm := ((endAppTopMulEquiv X).symm.map_mul
          (MulOpposite.op e.unop.symm.toRingHom) (MulOpposite.op e.unop.toRingHom)).symm
        change (((endAppTopMulEquiv X).symm (MulOpposite.op e.unop.symm.toRingHom)) *
          ((endAppTopMulEquiv X).symm (MulOpposite.op e.unop.toRingHom))).asHom = 𝟙 X
        rw [hm, ← MulOpposite.op_mul,
          show e.unop.toRingHom * e.unop.symm.toRingHom = 1 from
            RingHom.ext e.unop.apply_symm_apply,
          MulOpposite.op_one, map_one, End.one_asHom]
      inv_hom_id := by
        have hm := ((endAppTopMulEquiv X).symm.map_mul
          (MulOpposite.op e.unop.toRingHom) (MulOpposite.op e.unop.symm.toRingHom)).symm
        change (((endAppTopMulEquiv X).symm (MulOpposite.op e.unop.toRingHom)) *
          ((endAppTopMulEquiv X).symm (MulOpposite.op e.unop.symm.toRingHom))).asHom = 𝟙 X
        rw [hm, ← MulOpposite.op_mul,
          show e.unop.symm.toRingHom * e.unop.toRingHom = 1 from
            RingHom.ext e.unop.symm_apply_apply,
          MulOpposite.op_one, map_one, End.one_asHom] }
  left_inv f := by
    ext1; ext1
    exact congrArg End.asHom ((endAppTopMulEquiv X).symm_apply_apply (End.of f.asIso.hom))
  right_inv e := by
    apply MulOpposite.unop_injective; ext s
    exact endAppTopMulEquiv_symm_appTop_apply X (MulOpposite.op e.unop.toRingHom) s
  map_mul' := (autAppTopMulHom X).map_mul

/-- Forward action of `autAppTopMulEquiv X` agrees with `autAppTopMulHom X`. -/
@[simp, grind =] theorem autAppTopMulEquiv_apply (X : Scheme.{u}) [IsAffine X] (f : Aut X) :
    autAppTopMulEquiv X f = autAppTopMulHom X f := rfl

/-- Underlying forward scheme morphism of `(autAppTopMulEquiv X).symm e`. -/
@[grind =] theorem autAppTopMulEquiv_symm_apply_hom (X : Scheme.{u}) [IsAffine X]
    (e : (Γ(X, ⊤) ≃+* Γ(X, ⊤))ᵐᵒᵖ) :
    ((autAppTopMulEquiv X).symm e).asIso.hom =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom e.unop.toRingHom) ≫ X.isoSpec.inv := rfl

/-- Action on global sections `Γ(X, ⊤)` of `(autAppTopMulEquiv X).symm e`. -/
@[simp, grind =] theorem autAppTopMulEquiv_symm_appTop_apply (X : Scheme.{u}) [IsAffine X]
    (e : (Γ(X, ⊤) ≃+* Γ(X, ⊤))ᵐᵒᵖ) (s : Γ(X, ⊤)) :
    ((autAppTopMulEquiv X).symm e).asIso.hom.appTop s = e.unop s :=
  endAppTopMulEquiv_symm_appTop_apply X (MulOpposite.op e.unop.toRingHom) s

/-- On an affine `R`-scheme `X` (`[X.Over (Spec (.of R))] [IsAffine X]`),
`Scheme.overEndAppTopMulHom R X` upgrades to a monoid isomorphism
`End (X.asOver (Spec (.of R))) ≃* (Γ(X, ⊤) →ₐ[R] Γ(X, ⊤))ᵐᵒᵖ`. -/
def overEndAppTopMulEquiv (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    [IsAffine X] :
    End (X.asOver (Spec (.of R))) ≃* (Γ(X, ⊤) →ₐ[R] Γ(X, ⊤))ᵐᵒᵖ where
  toFun := overEndAppTopMulHom R X
  invFun φ := End.of <| Over.homMk
    (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ.unop.toRingHom) ≫ X.isoSpec.inv : X ⟶ X)
    (by
      change (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ.unop.toRingHom) ≫ X.isoSpec.inv) ≫
        (X ↘ Spec (.of R)) = X ↘ Spec (.of R)
      apply ext_of_isAffine
      rw [Scheme.Hom.comp_appTop, toSpecΓ_specMap_isoSpec_inv_appTop,
        ← cancel_epi (Scheme.ΓSpecIso (.of R)).inv]
      ext r
      have hc := φ.unop.commutes r
      rwa [algebraMap_globalSections_eq, Scheme.Modules.baseRingToGlobalSections_apply] at hc)
  left_inv f := by
    ext1; apply Over.OverMorphism.ext
    let fX : X ⟶ X := f.asHom.left
    change X.toSpecΓ ≫ Spec.map fX.appTop ≫ X.isoSpec.inv = fX
    exact ext_of_isAffine (toSpecΓ_specMap_isoSpec_inv_appTop fX.appTop)
  right_inv φ := by
    apply MulOpposite.unop_injective; ext s
    change (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ.unop.toRingHom) ≫ X.isoSpec.inv).appTop s =
      φ.unop s
    have h := toSpecΓ_specMap_isoSpec_inv_appTop (X := X) (Y := X)
      (CommRingCat.ofHom φ.unop.toRingHom)
    exact congr(($h).hom s)
  map_mul' := (overEndAppTopMulHom R X).map_mul

/-- Forward action of `overEndAppTopMulEquiv R X` agrees with `overEndAppTopMulHom R X`. -/
@[simp, grind =] theorem overEndAppTopMulEquiv_apply (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] [IsAffine X] (f : End (X.asOver (Spec (.of R)))) :
    overEndAppTopMulEquiv R X f = overEndAppTopMulHom R X f := rfl

/-- Underlying scheme endomorphism of `(overEndAppTopMulEquiv R X).symm φ`. -/
@[grind =]
theorem overEndAppTopMulEquiv_symm_apply_left (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] [IsAffine X] (φ : (Γ(X, ⊤) →ₐ[R] Γ(X, ⊤))ᵐᵒᵖ) :
    (((overEndAppTopMulEquiv R X).symm φ).asHom.left : X ⟶ X) =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ.unop.toRingHom) ≫ X.isoSpec.inv := rfl

/-- Action on global sections `Γ(X, ⊤)` of `(overEndAppTopMulEquiv R X).symm φ`. -/
@[simp, grind =]
theorem overEndAppTopMulEquiv_symm_appTop_apply (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] [IsAffine X] (φ : (Γ(X, ⊤) →ₐ[R] Γ(X, ⊤))ᵐᵒᵖ) (s : Γ(X, ⊤)) :
    (((overEndAppTopMulEquiv R X).symm φ).asHom.left : X ⟶ X).appTop s = φ.unop s := by
  have h := congrArg (fun ψ : (Γ(X, ⊤) →ₐ[R] Γ(X, ⊤))ᵐᵒᵖ ↦ ψ.unop s)
    ((overEndAppTopMulEquiv R X).apply_symm_apply φ)
  exact h

/-- On an affine `R`-scheme `X`, `Scheme.overAutAppTopMulHom R X` upgrades to a group isomorphism
`Aut (X.asOver (Spec (.of R))) ≃* (Γ(X, ⊤) ≃ₐ[R] Γ(X, ⊤))ᵐᵒᵖ`. -/
def overAutAppTopMulEquiv (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    [IsAffine X] :
    Aut (X.asOver (Spec (.of R))) ≃* (Γ(X, ⊤) ≃ₐ[R] Γ(X, ⊤))ᵐᵒᵖ where
  toFun := overAutAppTopMulHom R X
  invFun e := Aut.of
    { hom := ((overEndAppTopMulEquiv R X).symm (MulOpposite.op e.unop.toAlgHom)).asHom
      inv := ((overEndAppTopMulEquiv R X).symm (MulOpposite.op e.unop.symm.toAlgHom)).asHom
      hom_inv_id := by
        have hm := ((overEndAppTopMulEquiv R X).symm.map_mul
          (MulOpposite.op e.unop.symm.toAlgHom) (MulOpposite.op e.unop.toAlgHom)).symm
        change (((overEndAppTopMulEquiv R X).symm (MulOpposite.op e.unop.symm.toAlgHom)) *
          ((overEndAppTopMulEquiv R X).symm (MulOpposite.op e.unop.toAlgHom))).asHom = 𝟙 _
        rw [hm, ← MulOpposite.op_mul,
          show e.unop.toAlgHom * e.unop.symm.toAlgHom = 1 from AlgHom.ext e.unop.apply_symm_apply,
          MulOpposite.op_one, map_one, End.one_asHom]
      inv_hom_id := by
        have hm := ((overEndAppTopMulEquiv R X).symm.map_mul
          (MulOpposite.op e.unop.toAlgHom) (MulOpposite.op e.unop.symm.toAlgHom)).symm
        change (((overEndAppTopMulEquiv R X).symm (MulOpposite.op e.unop.toAlgHom)) *
          ((overEndAppTopMulEquiv R X).symm (MulOpposite.op e.unop.symm.toAlgHom))).asHom = 𝟙 _
        rw [hm, ← MulOpposite.op_mul,
          show e.unop.symm.toAlgHom * e.unop.toAlgHom = 1 from AlgHom.ext e.unop.symm_apply_apply,
          MulOpposite.op_one, map_one, End.one_asHom] }
  left_inv f := by
    ext1; ext1
    have h := congrArg End.asHom
      ((overEndAppTopMulEquiv R X).symm_apply_apply (End.of f.asIso.hom))
    exact h
  right_inv e := by
    apply MulOpposite.unop_injective; ext s
    exact overEndAppTopMulEquiv_symm_appTop_apply R X (MulOpposite.op e.unop.toAlgHom) s
  map_mul' := (overAutAppTopMulHom R X).map_mul

/-- Forward action of `overAutAppTopMulEquiv R X` agrees with `overAutAppTopMulHom R X`. -/
@[simp, grind =] theorem overAutAppTopMulEquiv_apply (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] [IsAffine X] (f : Aut (X.asOver (Spec (.of R)))) :
    overAutAppTopMulEquiv R X f = overAutAppTopMulHom R X f := rfl

/-- Underlying forward scheme morphism of `(overAutAppTopMulEquiv R X).symm e`. -/
@[grind =]
theorem overAutAppTopMulEquiv_symm_apply_hom_left (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] [IsAffine X] (e : (Γ(X, ⊤) ≃ₐ[R] Γ(X, ⊤))ᵐᵒᵖ) :
    (((overAutAppTopMulEquiv R X).symm e).asIso.hom.left : X ⟶ X) =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom e.unop.toRingHom) ≫ X.isoSpec.inv := rfl

/-- Action on global sections `Γ(X, ⊤)` of `(overAutAppTopMulEquiv R X).symm e`. -/
@[simp, grind =]
theorem overAutAppTopMulEquiv_symm_appTop_apply (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] [IsAffine X] (e : (Γ(X, ⊤) ≃ₐ[R] Γ(X, ⊤))ᵐᵒᵖ) (s : Γ(X, ⊤)) :
    (((overAutAppTopMulEquiv R X).symm e).asIso.hom.left : X ⟶ X).appTop s = e.unop s :=
  overEndAppTopMulEquiv_symm_appTop_apply R X (MulOpposite.op e.unop.toAlgHom) s
end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry
/-- An affine scheme `X` is closed-immersion rigid if and only if its global section ring `Γ(X, ⊤)`
is a Hopfian ring (`PaperLib.Ring.IsHopfian Γ(X, ⊤)`). -/
theorem isClosedImmersionRigid_iff_isHopfian (X : Scheme.{u}) [IsAffine X] :
    IsClosedImmersionRigid X ↔ PaperLib.Ring.IsHopfian Γ(X, ⊤) := by
  rw [isClosedImmersionRigid_iff, PaperLib.Ring.isHopfian_iff]
  constructor
  · intro h φ hsurj
    let f : X ⟶ X := ((Scheme.endAppTopMulEquiv X).symm (MulOpposite.op φ)).asHom
    have hf_app : f.appTop.hom = φ :=
      RingHom.ext (Scheme.endAppTopMulEquiv_symm_appTop_apply X (MulOpposite.op φ))
    have hsurj_f : Function.Surjective f.appTop := by
      change Function.Surjective f.appTop.hom; rwa [hf_app]
    have : IsClosedImmersion f := IsClosedImmersion.of_surjective_of_isAffine f hsurj_f
    have : IsIso f := h f
    have : IsIso f.appTop := Scheme.Γ.map_isIso f.op
    exact hf_app ▸ (ConcreteCategory.bijective_of_isIso f.appTop).1
  · intro h f _
    exact IsClosedImmersion.isIso_of_injective_of_isAffine
      (h (IsClosedImmersion.isAffine_surjective_of_isAffine f).2)

/-- An affine `R`-scheme `X` (`[X.Over (Spec (.of R))] [IsAffine X]`) is relatively
closed-immersion rigid over `Spec (.of R)` if and only if `Γ(X, ⊤)` is a Hopfian `R`-algebra
(`PaperLib.Algebra.IsHopfian R Γ(X, ⊤)`). -/
theorem Scheme.isRelClosedImmersionRigid_iff_algebra_isHopfian (R : Type u) [CommRing R]
    (X : Scheme.{u}) [X.Over (Spec (.of R))] [IsAffine X] :
    (X ↘ Spec (.of R)).IsRelClosedImmersionRigid ↔ PaperLib.Algebra.IsHopfian R Γ(X, ⊤) := by
  rw [Scheme.Hom.isRelClosedImmersionRigid_iff, PaperLib.Algebra.isHopfian_iff]
  constructor
  · intro h φ hsurj
    let f : X ⟶ X := ((Scheme.overEndAppTopMulEquiv R X).symm (MulOpposite.op φ)).asHom.left
    have hf_over : f ≫ (X ↘ Spec (.of R)) = X ↘ Spec (.of R) :=
      ((Scheme.overEndAppTopMulEquiv R X).symm (MulOpposite.op φ)).asHom.w
    have hf_app : f.appTop.hom = φ.toRingHom :=
      RingHom.ext (Scheme.overEndAppTopMulEquiv_symm_appTop_apply R X (MulOpposite.op φ))
    have hsurj_f : Function.Surjective f.appTop := by
      change Function.Surjective f.appTop.hom; rwa [hf_app]
    have : IsClosedImmersion f := IsClosedImmersion.of_surjective_of_isAffine f hsurj_f
    have : IsIso f := h f hf_over
    have : IsIso f.appTop := Scheme.Γ.map_isIso f.op
    change Function.Injective φ.toRingHom
    exact hf_app ▸ (ConcreteCategory.bijective_of_isIso f.appTop).1
  · intro h f _ hfπ
    exact IsClosedImmersion.isIso_of_injective_of_isAffine
      (h (f := f.endAppTopAlgHom R hfπ) (IsClosedImmersion.isAffine_surjective_of_isAffine f).2)

namespace Scheme.Hom
section ConstantGlobalSections
variable {X S Y : Scheme.{u}}
private lemma appTop_comp_symm {A B : Scheme.{u}} (π : A ⟶ B) (hπ : Function.Bijective π.appTop) :
    π.appTop ≫ CommRingCat.ofHom (RingEquiv.ofBijective π.appTop.hom hπ).symm.toRingHom =
      𝟙 Γ(B, ⊤) :=
  CommRingCat.hom_ext (RingHom.ext (RingEquiv.ofBijective π.appTop.hom hπ).symm_apply_apply)

private lemma symm_comp_appTop {A B : Scheme.{u}} (π : A ⟶ B) (hπ : Function.Bijective π.appTop) :
    CommRingCat.ofHom (RingEquiv.ofBijective π.appTop.hom hπ).symm.toRingHom ≫ π.appTop =
      𝟙 Γ(A, ⊤) :=
  CommRingCat.hom_ext (RingHom.ext (RingEquiv.ofBijective π.appTop.hom hπ).apply_symm_apply)

/-- Let `S` be an affine scheme and `π : X ⟶ S` a morphism for which `π.appTop` is bijective on
global sections. For any affine `S`-scheme `ρ : Y ⟶ S`, precomposition with `π` defines a
bijection `{s : S ⟶ Y // s ≫ ρ = 𝟙 S} ≃ {g : X ⟶ Y // g ≫ ρ = π}` between sections of `ρ` and
`S`-morphisms `X ⟶ Y`. -/
def sectionEquivHomOverOfAppTopBijective [IsAffine S] [IsAffine Y]
    (π : X ⟶ S) (hπ : Function.Bijective π.appTop) (ρ : Y ⟶ S) :
    {s : S ⟶ Y // s ≫ ρ = 𝟙 S} ≃ {g : X ⟶ Y // g ≫ ρ = π} where
  toFun s := ⟨π ≫ s.1, by rw [Category.assoc, s.2, Category.comp_id]⟩
  invFun g :=
    ⟨S.toSpecΓ ≫ Spec.map
      (g.1.appTop ≫ CommRingCat.ofHom (RingEquiv.ofBijective π.appTop.hom hπ).symm.toRingHom) ≫
        Y.isoSpec.inv, by
      apply ext_of_isAffine
      rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_specMap_isoSpec_inv_appTop,
        ← Category.assoc, ← Scheme.Hom.comp_appTop, g.2, appTop_comp_symm π hπ,
        Scheme.Hom.id_appTop]⟩
  left_inv s := by
    ext1; apply ext_of_isAffine
    rw [Scheme.toSpecΓ_specMap_isoSpec_inv_appTop, Scheme.Hom.comp_appTop, Category.assoc,
      appTop_comp_symm π hπ, Category.comp_id]
  right_inv g := by
    ext1; apply ext_of_isAffine
    rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_specMap_isoSpec_inv_appTop, Category.assoc,
      symm_comp_appTop π hπ, Category.comp_id]

/-- Underlying morphism of `sectionEquivHomOverOfAppTopBijective π hπ ρ s` is `π ≫ s.1`. -/
@[simp, grind =] theorem sectionEquivHomOverOfAppTopBijective_apply_coe [IsAffine S] [IsAffine Y]
    (π : X ⟶ S) (hπ : Function.Bijective π.appTop) (ρ : Y ⟶ S)
    (s : {s : S ⟶ Y // s ≫ ρ = 𝟙 S}) :
    (sectionEquivHomOverOfAppTopBijective π hπ ρ s : X ⟶ Y) = π ≫ s.1 := rfl

/-- Precomposing the factored section `(sectionEquivHomOverOfAppTopBijective π hπ ρ).symm g` with
`π` recovers `g.1`. -/
@[simp] theorem comp_sectionEquivHomOverOfAppTopBijective_symm [IsAffine S] [IsAffine Y]
    (π : X ⟶ S) (hπ : Function.Bijective π.appTop) (ρ : Y ⟶ S)
    (g : {g : X ⟶ Y // g ≫ ρ = π}) :
    π ≫ ((sectionEquivHomOverOfAppTopBijective π hπ ρ).symm g : S ⟶ Y) = g.1 :=
  congrArg Subtype.val ((sectionEquivHomOverOfAppTopBijective π hπ ρ).apply_symm_apply g)

/-- Every `S`-morphism `g : X ⟶ Y` (`g ≫ ρ = π`) into an affine `S`-scheme factors uniquely as
`π ≫ s` for a section `s : S ⟶ Y` (`s ≫ ρ = 𝟙 S`) whenever `S` is affine and `π.appTop` is
bijective. -/
theorem existsUnique_section_comp_eq_of_appTop_bijective [IsAffine S] [IsAffine Y]
    {π : X ⟶ S} (hπ : Function.Bijective π.appTop) {ρ : Y ⟶ S}
    {g : X ⟶ Y} (hg : g ≫ ρ = π) :
    ∃! s : S ⟶ Y, s ≫ ρ = 𝟙 S ∧ π ≫ s = g := by
  let e := sectionEquivHomOverOfAppTopBijective π hπ ρ
  refine ⟨(e.symm ⟨g, hg⟩).1, ⟨(e.symm ⟨g, hg⟩).2,
    comp_sectionEquivHomOverOfAppTopBijective_symm π hπ ρ ⟨g, hg⟩⟩, fun s ⟨hsρ, hsg⟩ ↦ ?_⟩
  have heq : e ⟨s, hsρ⟩ = ⟨g, hg⟩ := Subtype.ext hsg
  exact congrArg Subtype.val (e.eq_symm_apply.mpr heq)

/-- If both `X` and `S` are affine and `π.appTop : Γ(S, ⊤) ⟶ Γ(X, ⊤)` is bijective, then
`π : X ⟶ S` is an isomorphism of schemes. -/
theorem isIso_of_appTop_bijective [IsAffine X] [IsAffine S] (π : X ⟶ S)
    (hπ : Function.Bijective π.appTop) : IsIso π := by
  refine ⟨S.toSpecΓ ≫ Spec.map
    (CommRingCat.ofHom (RingEquiv.ofBijective π.appTop.hom hπ).symm.toRingHom) ≫ X.isoSpec.inv,
    ext_of_isAffine ?_, ext_of_isAffine ?_⟩
  · rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_specMap_isoSpec_inv_appTop,
      symm_comp_appTop π hπ, Scheme.Hom.id_appTop]
  · rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_specMap_isoSpec_inv_appTop,
      appTop_comp_symm π hπ, Scheme.Hom.id_appTop]

/-- When `X` and `S` are affine and `π.appTop` is bijective, `End (Over.mk π)` is `Unique`. -/
@[instance_reducible]
def uniqueEndOverOfIsAffineOfAppTopBijective [IsAffine X] [IsAffine S]
    (π : X ⟶ S) (hπ : Function.Bijective π.appTop) :
    Unique (End (Over.mk π)) where
  default := 1
  uniq f := by
    have : IsIso π := π.isIso_of_appTop_bijective hπ
    refine End.ext (Over.OverMorphism.ext ?_)
    rw [End.one_asHom, Over.id_left, ← cancel_mono π, Category.id_comp]
    exact f.asHom.w

/-- For any morphism `π : X ⟶ S` with `π.appTop` bijective and any invertible `𝒪_X`-module `M`,
scalar multiplication via `π.appTop` gives a canonical ring isomorphism `Γ(S, ⊤) ≃+* End M`. -/
def globalSectionsBaseRingEquivEnd (π : X ⟶ S) (hπ : Function.Bijective π.appTop)
    (M : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] :
    Γ(S, ⊤) ≃+* End M :=
  (RingEquiv.ofBijective π.appTop.hom hπ).trans (Scheme.Modules.globalSectionsActionRingEquiv M)

/-- Evaluation of `π.globalSectionsBaseRingEquivEnd hπ M` on a base global section `r : Γ(S, ⊤)`.
-/
@[simp, grind =]
theorem globalSectionsBaseRingEquivEnd_apply (π : X ⟶ S) (hπ : Function.Bijective π.appTop)
    (M : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] (r : Γ(S, ⊤)) :
    π.globalSectionsBaseRingEquivEnd hπ M r = End.of (M.globalSectionsSmul (π.appTop r)) := by
  simp [globalSectionsBaseRingEquivEnd]

/-- For any morphism `π : X ⟶ S` with `π.appTop` bijective and any invertible `𝒪_X`-module `M`,
scalar multiplication via `π.appTop` gives a canonical group isomorphism `Γ(S, ⊤)ˣ ≃* Aut M`. -/
def unitsGlobalSectionsBaseMulEquivAut (π : X ⟶ S) (hπ : Function.Bijective π.appTop)
    (M : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] :
    Γ(S, ⊤)ˣ ≃* Aut M :=
  (Units.mapEquiv (RingEquiv.ofBijective π.appTop.hom hπ).toMulEquiv).trans
    (Scheme.Modules.unitsGlobalSectionsMulEquivAut M)

/-- Underlying module morphism of `π.unitsGlobalSectionsBaseMulEquivAut hπ M u` for a unit
`u : Γ(S, ⊤)ˣ`. -/
@[simp, grind =] theorem unitsGlobalSectionsBaseMulEquivAut_apply_hom (π : X ⟶ S)
    (hπ : Function.Bijective π.appTop) (M : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] (u : Γ(S, ⊤)ˣ) :
    (π.unitsGlobalSectionsBaseMulEquivAut hπ M u).asIso.hom =
      M.globalSectionsSmul (π.appTop u) := by
  simp [unitsGlobalSectionsBaseMulEquivAut]
end ConstantGlobalSections
end Scheme.Hom

namespace Scheme
section FieldSpecializations
variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  [UniversallyClosed (X ↘ Spec (.of k))]

/-- For a universally closed, quasi-separated, geometrically reduced, and geometrically connected
`k`-scheme `X` over a field `k` and any affine `k`-scheme `ρ : Y ⟶ Spec (.of k)`, every
`k`-morphism `X ⟶ Y` factors uniquely through a `k`-rational point `Spec (.of k) ⟶ Y`. -/
def sectionEquivHomOverOfGeometricallyReducedConnected
    [QuasiSeparatedSpace X] [GeometricallyReduced (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))] {Y : Scheme.{u}} [IsAffine Y]
    (ρ : Y ⟶ Spec (.of k)) :
    {s : Spec (.of k) ⟶ Y // s ≫ ρ = 𝟙 (Spec (.of k))} ≃
      {g : X ⟶ Y // g ≫ ρ = X ↘ Spec (.of k)} :=
  (X ↘ Spec (.of k)).sectionEquivHomOverOfAppTopBijective
    (X.appTop_bijective_of_geometricallyReduced_of_geometricallyConnected k) ρ

/-- Underlying morphism of `X.sectionEquivHomOverOfGeometricallyReducedConnected k ρ s` is
`(X ↘ Spec (.of k)) ≫ s.1`. -/
@[simp, grind =] theorem sectionEquivHomOverOfGeometricallyReducedConnected_apply_coe
    [QuasiSeparatedSpace X] [GeometricallyReduced (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))] {Y : Scheme.{u}} [IsAffine Y]
    (ρ : Y ⟶ Spec (.of k)) (s : {s : Spec (.of k) ⟶ Y // s ≫ ρ = 𝟙 (Spec (.of k))}) :
    (X.sectionEquivHomOverOfGeometricallyReducedConnected k ρ s : X ⟶ Y) =
      (X ↘ Spec (.of k)) ≫ s.1 := rfl

/-- For a universally closed geometrically integral `k`-scheme `X` over a field `k` in `Scheme.{u}`,
`(X ↘ Spec (.of k)).appTop` is bijective. -/
theorem appTop_bijective_of_geometricallyIntegral_over
    [GeometricallyIntegral (X ↘ Spec (.of k))] :
    Function.Bijective (X ↘ Spec (.of k)).appTop := by
  have hb := X.baseRingToGlobalSections_bijective_of_geometricallyIntegral k
  have hcomp : Scheme.Modules.baseRingToGlobalSections k X =
      (X ↘ Spec (.of k)).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom :=
    RingHom.ext (Scheme.Modules.baseRingToGlobalSections_apply k X)
  rw [hcomp] at hb
  exact (Function.Bijective.of_comp_iff _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv)).mp hb

/-- For a universally closed geometrically integral `k`-scheme `X` over a field `k` and any affine
`k`-scheme `ρ : Y ⟶ Spec (.of k)`, every `k`-morphism `X ⟶ Y` factors uniquely through a
`k`-rational point `Spec (.of k) ⟶ Y`. -/
def sectionEquivHomOverOfGeometricallyIntegral
    [GeometricallyIntegral (X ↘ Spec (.of k))] {Y : Scheme.{u}} [IsAffine Y]
    (ρ : Y ⟶ Spec (.of k)) :
    {s : Spec (.of k) ⟶ Y // s ≫ ρ = 𝟙 (Spec (.of k))} ≃
      {g : X ⟶ Y // g ≫ ρ = X ↘ Spec (.of k)} :=
  (X ↘ Spec (.of k)).sectionEquivHomOverOfAppTopBijective
    (X.appTop_bijective_of_geometricallyIntegral_over k) ρ

/-- Underlying morphism of `X.sectionEquivHomOverOfGeometricallyIntegral k ρ s` is
`(X ↘ Spec (.of k)) ≫ s.1`. -/
@[simp, grind =] theorem sectionEquivHomOverOfGeometricallyIntegral_apply_coe
    [GeometricallyIntegral (X ↘ Spec (.of k))] {Y : Scheme.{u}} [IsAffine Y]
    (ρ : Y ⟶ Spec (.of k)) (s : {s : Spec (.of k) ⟶ Y // s ≫ ρ = 𝟙 (Spec (.of k))}) :
    (X.sectionEquivHomOverOfGeometricallyIntegral k ρ s : X ⟶ Y) =
      (X ↘ Spec (.of k)) ≫ s.1 := rfl

/-- On a universally closed, quasi-separated, geometrically reduced, and geometrically connected
`k`-scheme `X`, `End M` is canonically ring-isomorphic to `k` for any invertible `𝒪_X`-module `M`.
-/
def fieldRingEquivEndOfGeometricallyReducedConnected
    [QuasiSeparatedSpace X] [GeometricallyReduced (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    (M : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] :
    k ≃+* End M :=
  (RingEquiv.ofBijective (Scheme.Modules.baseRingToGlobalSections k X)
    (X.baseRingToGlobalSections_bijective_of_geometricallyReduced_of_geometricallyConnected
      k)).trans (Scheme.Modules.globalSectionsActionRingEquiv M)

/-- Evaluation of `X.fieldRingEquivEndOfGeometricallyReducedConnected k M` on `c : k`. -/
@[simp, grind =] theorem fieldRingEquivEndOfGeometricallyReducedConnected_apply
    [QuasiSeparatedSpace X] [GeometricallyReduced (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    (M : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] (c : k) :
    X.fieldRingEquivEndOfGeometricallyReducedConnected k M c =
      End.of (M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k X c)) := by
  simp [fieldRingEquivEndOfGeometricallyReducedConnected]

/-- On a universally closed, quasi-separated, geometrically reduced, and geometrically connected
`k`-scheme `X`, `Aut M` is canonically group-isomorphic to `kˣ` for any invertible `𝒪_X`-module
`M`. -/
def unitsFieldMulEquivAutOfGeometricallyReducedConnected
    [QuasiSeparatedSpace X] [GeometricallyReduced (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    (M : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] :
    kˣ ≃* Aut M :=
  (Units.mapEquiv (X.fieldRingEquivEndOfGeometricallyReducedConnected k M).toMulEquiv).trans
    (Aut.unitsEndEquivAut M)

/-- Underlying module morphism of `X.unitsFieldMulEquivAutOfGeometricallyReducedConnected k M u`
for `u : kˣ`. -/
@[simp, grind =] theorem unitsFieldMulEquivAutOfGeometricallyReducedConnected_apply_hom
    [QuasiSeparatedSpace X] [GeometricallyReduced (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    (M : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] (u : kˣ) :
    (X.unitsFieldMulEquivAutOfGeometricallyReducedConnected k M u).asIso.hom =
      M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k X u) := by
  change (X.fieldRingEquivEndOfGeometricallyReducedConnected k M u).asHom = _; simp

/-- On a universally closed geometrically integral `k`-scheme `X`, `End M` is canonically
ring-isomorphic to `k` for any invertible `𝒪_X`-module `M`. -/
def fieldRingEquivEndOfGeometricallyIntegral
    [GeometricallyIntegral (X ↘ Spec (.of k))]
    (M : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] :
    k ≃+* End M :=
  (RingEquiv.ofBijective (Scheme.Modules.baseRingToGlobalSections k X)
    (X.baseRingToGlobalSections_bijective_of_geometricallyIntegral k)).trans
    (Scheme.Modules.globalSectionsActionRingEquiv M)

/-- Evaluation of `X.fieldRingEquivEndOfGeometricallyIntegral k M` on `c : k`. -/
@[simp, grind =] theorem fieldRingEquivEndOfGeometricallyIntegral_apply
    [GeometricallyIntegral (X ↘ Spec (.of k))]
    (M : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] (c : k) :
    X.fieldRingEquivEndOfGeometricallyIntegral k M c =
      End.of (M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k X c)) := by
  simp [fieldRingEquivEndOfGeometricallyIntegral]

/-- On a universally closed geometrically integral `k`-scheme `X`, `Aut M` is canonically
group-isomorphic to `kˣ` for any invertible `𝒪_X`-module `M`. -/
def unitsFieldMulEquivAutOfGeometricallyIntegral
    [GeometricallyIntegral (X ↘ Spec (.of k))]
    (M : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] :
    kˣ ≃* Aut M :=
  (Units.mapEquiv (X.fieldRingEquivEndOfGeometricallyIntegral k M).toMulEquiv).trans
    (Aut.unitsEndEquivAut M)

/-- Underlying module morphism of `X.unitsFieldMulEquivAutOfGeometricallyIntegral k M u` for
`u : kˣ`. -/
@[simp, grind =] theorem unitsFieldMulEquivAutOfGeometricallyIntegral_apply_hom
    [GeometricallyIntegral (X ↘ Spec (.of k))]
    (M : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] (u : kˣ) :
    (X.unitsFieldMulEquivAutOfGeometricallyIntegral k M u).asIso.hom =
      M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k X u) := by
  change (X.fieldRingEquivEndOfGeometricallyIntegral k M u).asHom = _; simp
end FieldSpecializations
end Scheme
end AlgebraicGeometry

/-! ### 2. Noetherian and Vasconcelos Closed-Immersion Rigidity -/

namespace AlgebraicGeometry
/-- **Noetherian Closed-Immersion Rigidity**: every closed immersion `f : X ⟶ X` from a Noetherian
scheme `X` (quasi-compact and locally Noetherian) into itself is an isomorphism of schemes. -/
theorem IsClosedImmersion.isIso_of_endomorphism {X : Scheme.{u}} [IsNoetherian X]
    (f : X ⟶ X) [IsClosedImmersion f] : IsIso f := by
  let 𝒰 := X.affineCover.finiteSubcover
  let U : 𝒰.I₀ → X.affineOpens := fun i ↦
    ⟨(𝒰.f i).opensRange, isAffineOpen_opensRange (𝒰.f i)⟩
  have hcov : ⨆ i : 𝒰.I₀, (U i).1 = ⊤ := 𝒰.iSup_opensRange
  have hstab : ∀ i : 𝒰.I₀, ∃ n : ℕ, ∀ m : ℕ, n ≤ m →
      (f.iterateHom n).ker.ideal (U i) = (f.iterateHom m).ker.ideal (U i) := fun i ↦
    monotone_stabilizes_iff_noetherian.mpr (IsLocallyNoetherian.component_noetherian (U i))
      ⟨fun k ↦ (f.iterateHom k).ker.ideal (U i),
        fun _ _ hab ↦ Scheme.IdealSheafData.ideal_mono (f.ker_iterateHom_mono hab) (U i)⟩
  choose n hn using hstab
  classical
  let _ : Fintype 𝒰.I₀ := Fintype.ofFinite 𝒰.I₀
  let N : ℕ := Finset.univ.sup n
  have hker : (f.iterateHom N).ker = (f.iterateHom (N + 1)).ker := by
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top U hcov fun i ↦ ?_
    have hi : n i ≤ N := Finset.le_sup (Finset.mem_univ i)
    exact (hn i N hi).symm.trans (hn i (N + 1) (hi.trans (Nat.le_succ N)))
  let g : X ⟶ X := IsClosedImmersion.lift (f.iterateHom N) (f.iterateHom (N + 1)) hker.le
  have : IsIso g := IsClosedImmersion.isIso_lift (f.iterateHom N) (f.iterateHom (N + 1)) hker
  have hg_eq : g = f := by
    rw [← cancel_mono (f.iterateHom N)]
    have hfac := IsClosedImmersion.lift_fac (f.iterateHom N) (f.iterateHom (N + 1)) hker.le
    change g ≫ f.iterateHom N = f.iterateHom (N + 1) at hfac
    rw [hfac, f.iterateHom_succ']
  rwa [← hg_eq]

namespace IsNoetherian
/-- Every Noetherian scheme is closed-immersion rigid. -/
instance isClosedImmersionRigid (X : Scheme.{u}) [IsNoetherian X] :
    IsClosedImmersionRigid X where
  isIso_of_isClosedImmersion f _ := IsClosedImmersion.isIso_of_endomorphism f
end IsNoetherian

/-- **Mutual Closed-Immersion Rigidity**: if `X` is a Noetherian scheme and `f : X ⟶ Y` and
`g : Y ⟶ X` are closed immersions, then both `f` and `g` are isomorphisms of schemes. -/
theorem IsClosedImmersion.isIso_and_isIso_of_mutual {X Y : Scheme.{u}} [IsNoetherian X]
    (f : X ⟶ Y) (g : Y ⟶ X) [IsClosedImmersion f] [IsClosedImmersion g] :
    IsIso f ∧ IsIso g := by
  have : IsIso (f ≫ g) := IsClosedImmersion.isIso_of_endomorphism (f ≫ g)
  have hg : IsIso g :=
    ⟨inv (f ≫ g) ≫ f,
      by rw [← cancel_mono g, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
        Category.id_comp],
      by rw [Category.assoc]; exact IsIso.inv_hom_id (f ≫ g)⟩
  exact ⟨IsIso.of_isIso_comp_right f g, hg⟩

namespace Scheme.Hom
/-- **Vasconcelos Relative Closed-Immersion Rigidity**: let `S` be an arbitrary scheme (with no
Noetherian assumption on `S`) and let `π : X ⟶ S` be an affine morphism locally of finite type.
Then `π` is relatively closed-immersion rigid over `S`. -/
instance instIsRelClosedImmersionRigidOfIsAffineHom {X S : Scheme.{u}}
    (π : X ⟶ S) [IsAffineHom π] [LocallyOfFiniteType π] :
    π.IsRelClosedImmersionRigid := by
  refine IsRelClosedImmersionRigid.of_iSup_eq_top (fun U : S.affineOpens ↦ U.1)
    (iSup_affineOpens_eq_top S) fun U ↦ ⟨fun fU _ hfU_πU ↦ ?_⟩
  let πU := π ∣_ U.1
  have : IsAffine U.1.toScheme := U.2
  have : IsAffine (π ⁻¹ᵁ U.1).toScheme := U.2.preimage π
  have hft : πU.appTop.hom.FiniteType :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType) (f := πU)).mp inferInstance
  algebraize [πU.appTop.hom]
  let φ : Γ((π ⁻¹ᵁ U.1).toScheme, ⊤) →ₐ[Γ(U.1.toScheme, ⊤)] Γ((π ⁻¹ᵁ U.1).toScheme, ⊤) :=
    { toRingHom := fU.appTop.hom
      commutes' := fun s ↦ by
        have h := congrArg (fun k : (π ⁻¹ᵁ U.1).toScheme ⟶ U.1.toScheme ↦ k.appTop s) hfU_πU
        rwa [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h }
  exact IsClosedImmersion.isIso_of_injective_of_isAffine
    (PaperLib.Algebra.IsHopfian.bijective_of_surjective (f := φ)
      (IsClosedImmersion.isAffine_surjective_of_isAffine fU).2).1
end Scheme.Hom

/-- Explicit theorem form of Vasconcelos's scheme-theoretic closed-immersion rigidity: over any
base scheme `S`, if `π : X ⟶ S` is affine and locally of finite type, then every closed immersion
`f : X ⟶ X` satisfying `f ≫ π = π` is an isomorphism of schemes. -/
theorem IsClosedImmersion.isIso_of_comp_eq_of_isAffineHom {X S : Scheme.{u}} (π : X ⟶ S)
    [IsAffineHom π] [LocallyOfFiniteType π] (f : X ⟶ X) [IsClosedImmersion f]
    (hfπ : f ≫ π = π) : IsIso f :=
  Scheme.Hom.IsRelClosedImmersionRigid.isIso_of_isClosedImmersion (π := π) f hfπ
end AlgebraicGeometry
end
