/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.AffineGroupScheme.WeilRestriction.Basic
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Basic

import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Coordinate
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Points

/-!
# Scheme-Theoretic Weil Restriction Adjunction and Relative Scheme-Valued Points

For a finite projective ring homomorphism `A → B`, this module constructs the scheme-theoretic
base change and Weil restriction functors on `TauCeti.FinitelyPresentedAffineGroupSchemeCat`,
establishes their adjunction, and identifies relative `Spec T`-valued scheme points:

1. **Base change and Weil restriction adjunction**: restricts
   `AffineGroupSchemeCat.baseChangeFunctor` to
   `FinitelyPresentedAffineGroupSchemeCat.baseChangeFunctor`, identifies it with coordinate scalar
   extension (`hopfSpecBaseChangeNatIso`, `baseChangeCoordinateNatIso`), constructs
   `weilRestrictionFunctor` via the finitely presented Hopf-spectrum anti-equivalence, and assembles
   `baseChangeWeilRestrictionAdjunction : baseChangeFunctor A B ⊣ weilRestrictionFunctor A B`
   together with its unit `weilRestrictionUnit`, counit `weilRestrictionCounit`, naturality laws,
   and both triangle identities.
2. **Relative scheme-valued points**: constructs the coordinate and Weil-restriction Hopf-spectrum
   group-object comparisons (`coordinateHopfSpecGrpIso`, `weilRestrictionHopfSpecGrpIso`) and proves
   the multiplicative equivalence `weilRestrictionSchemePointsMulEquiv` identifying `Spec T`-points
   of `Res_{B/A}(G)` over `Spec A` with `Spec (B ⊗[A] T)`-points of `G` over `Spec B`.

## Main declarations

* `TauCeti.finitelyPresentedAffineGroupSchemeProperty_baseChange`
* `TauCeti.FinitelyPresentedAffineGroupSchemeCat.baseChangeFunctor`,
  `TauCeti.FinitelyPresentedAffineGroupSchemeCat.hopfSpecBaseChangeNatIso`,
  `TauCeti.FinitelyPresentedAffineGroupSchemeCat.baseChangeCoordinateNatIso`,
  `TauCeti.FinitelyPresentedAffineGroupSchemeCat.weilRestrictionFunctor`,
  `TauCeti.FinitelyPresentedAffineGroupSchemeCat.baseChangeWeilRestrictionAdjunction`,
  `TauCeti.FinitelyPresentedAffineGroupSchemeCat.weilRestrictionUnit`,
  `TauCeti.FinitelyPresentedAffineGroupSchemeCat.weilRestrictionCounit`,
  `TauCeti.FinitelyPresentedAffineGroupSchemeCat.weilRestriction_left_triangle`,
  `TauCeti.FinitelyPresentedAffineGroupSchemeCat.weilRestriction_right_triangle`
* `TauCeti.FinitelyPresentedAffineGroupSchemeCat.coordinateHopfSpecGrpIso`,
  `TauCeti.FinitelyPresentedAffineGroupSchemeCat.schemePointsMulEquivOfGrpIso`,
  `TauCeti.FinitelyPresentedAffineGroupSchemeCat.coordinateSchemePointsMulEquiv`,
  `TauCeti.FinitelyPresentedAffineGroupSchemeCat.weilRestrictionHopfSpecGrpIso`,
  `TauCeti.FinitelyPresentedAffineGroupSchemeCat.weilRestrictionSchemePointsMulEquiv`
-/

public section

open WithConv CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct CategoryTheory.MonObj

namespace TauCeti

universe u

private noncomputable def fpEquivFunctorCompιIso (R : Type u) [CommRing R] :
    (finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat R).functor ⋙
        (finitelyPresentedAffineGroupSchemeProperty (CommRingCat.of R)).ι ≅
      (forget₂ (FinitelyPresentedCommHopfAlgCat.{u} R) (CommHopfAlgCat.{u} R)).op ⋙
        (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).functor :=
  Functor.fullyFaithfulCancelRight (affineGroupSchemeProperty (CommRingCat.of R)).ι <|
    Functor.associator _ _ _ ≪≫
      finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat.functorCompιIso
        R ≪≫
      Functor.isoWhiskerLeft
        (forget₂ (FinitelyPresentedCommHopfAlgCat.{u} R) (CommHopfAlgCat.{u} R)).op
        (commHopfAlgCatOpEquivAffineGroupSchemeCat.functorCompιIso (CommRingCat.of R)).symm ≪≫
      (Functor.associator _ _ _).symm

/-- Pullback along `Spec B ⟶ Spec A` preserves local finite presentation of affine group
schemes. -/
theorem finitelyPresentedAffineGroupSchemeProperty_baseChange
    (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    (G : FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of A)) :
    finitelyPresentedAffineGroupSchemeProperty (CommRingCat.of B)
      ((AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap A B))).obj
        G.obj) := by
  let E := finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat A
  let H := (E.inverse.obj G).unop
  have hbase : finitelyPresentedAffineGroupSchemeProperty (CommRingCat.of B)
      ((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of B)).functor.obj
        (op (CommHopfAlgCat.baseChange (K := B) H.obj))) := by
    refine (ObjectProperty.prop_inverseImage_iff _
      (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of B)).functor _).mp ?_
    rw [finitelyPresentedAffineGroupSchemeProperty_inverseImage B, ObjectProperty.op_iff,
      finitelyPresentedCommHopfAlgProperty_iff]
    exact inferInstanceAs (Algebra.FinitePresentation B (B ⊗[A] H.obj))
  let eG := (fpEquivFunctorCompιIso A).symm.app (op H) ≪≫
    (finitelyPresentedAffineGroupSchemeProperty (CommRingCat.of A)).ι.mapIso (E.counitIso.app G)
  exact (finitelyPresentedAffineGroupSchemeProperty (CommRingCat.of B)).prop_of_iso
    ((AffineGroupSchemeCat.hopfSpecBaseChangeIso (R := A) (S := B) H.obj).symm ≪≫
      (AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap A B))).mapIso eG)
    hbase

namespace FinitelyPresentedAffineGroupSchemeCat

section SchemeAdjunction

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- Base change of finitely presented affine group schemes along `Spec B ⟶ Spec A`. -/
@[expose] noncomputable def baseChangeFunctor :
    FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of A) ⥤
      FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of B) :=
  (finitelyPresentedAffineGroupSchemeProperty (CommRingCat.of B)).lift
    ((finitelyPresentedAffineGroupSchemeProperty (CommRingCat.of A)).ι ⋙
      AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap A B)))
    (finitelyPresentedAffineGroupSchemeProperty_baseChange A B)

@[simp] lemma baseChangeFunctor_obj_obj (G : FinitelyPresentedAffineGroupSchemeCat (.of A)) :
    ((baseChangeFunctor A B).obj G).obj =
      AffineGroupSchemeCat.baseChange (CommRingCat.ofHom (algebraMap A B)) G.obj := rfl

@[simp] lemma baseChangeFunctor_map_hom
    {G₁ G₂ : FinitelyPresentedAffineGroupSchemeCat (.of A)} (f : G₁ ⟶ G₂) :
    ((baseChangeFunctor A B).map f).hom =
      AffineGroupSchemeCat.baseChangeMap (CommRingCat.ofHom (algebraMap A B)) f.hom := rfl

/-- Compatibility of `FinitelyPresentedAffineGroupSchemeCat.baseChangeFunctor` with the inclusion
into `AffineGroupSchemeCat`. -/
noncomputable def baseChangeFunctorCompιIso :
    baseChangeFunctor A B ⋙ (finitelyPresentedAffineGroupSchemeProperty (CommRingCat.of B)).ι ≅
      (finitelyPresentedAffineGroupSchemeProperty (CommRingCat.of A)).ι ⋙
        AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap A B)) :=
  (finitelyPresentedAffineGroupSchemeProperty (CommRingCat.of B)).liftCompιIso _ _

private noncomputable def hopfBaseChangeFunctorCompιIso :
    FinitelyPresentedCommHopfAlgCat.baseChangeFunctor A B ⋙
        (finitelyPresentedCommHopfAlgProperty B).ι ≅
      (finitelyPresentedCommHopfAlgProperty A).ι ⋙ CommHopfAlgCat.baseChangeFunctor (K := B) :=
  Iso.refl _

/-- Pullback of finitely presented affine group schemes corresponds naturally to scalar extension
of their coordinate Hopf algebras. -/
noncomputable def hopfSpecBaseChangeNatIso :
    (finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat A).functor ⋙
        baseChangeFunctor A B ≅
      (FinitelyPresentedCommHopfAlgCat.baseChangeFunctor A B).op ⋙
        (finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat B).functor :=
  let E_A := finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat A
  let F_AB := (FinitelyPresentedCommHopfAlgCat.baseChangeFunctor A B).op
  Functor.fullyFaithfulCancelRight (finitelyPresentedAffineGroupSchemeProperty (.of B)).ι <|
    Functor.isoWhiskerLeft E_A.functor (baseChangeFunctorCompιIso A B) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (fpEquivFunctorCompιIso A)
        (AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap A B))) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft
        (forget₂ (FinitelyPresentedCommHopfAlgCat.{u} A) (CommHopfAlgCat.{u} A)).op
        (AffineGroupSchemeCat.hopfSpecBaseChangeNatIso (R := A) (S := B)) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (NatIso.op (hopfBaseChangeFunctorCompιIso A B)).symm
        (commHopfAlgCatOpEquivAffineGroupSchemeCat (.of B)).functor ≪≫
      Functor.associator F_AB
        (forget₂ (FinitelyPresentedCommHopfAlgCat.{u} B) (CommHopfAlgCat.{u} B)).op
        (commHopfAlgCatOpEquivAffineGroupSchemeCat (.of B)).functor ≪≫
      (Functor.isoWhiskerLeft F_AB (fpEquivFunctorCompιIso B)).symm ≪≫
      (Functor.associator _ _ _).symm

/-- Natural isomorphism identifying the coordinate Hopf algebra of a base-changed finitely
presented affine group scheme with the scalar extension of its coordinate Hopf algebra. -/
noncomputable def baseChangeCoordinateNatIso :
    baseChangeFunctor A B ⋙
        (finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat B).inverse ≅
      (finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat A).inverse ⋙
        (FinitelyPresentedCommHopfAlgCat.baseChangeFunctor A B).op :=
  let E_A := finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat A
  let E_B := finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat B
  (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight E_A.counitIso.symm _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft E_A.inverse
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (hopfSpecBaseChangeNatIso A B) E_B.inverse ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (FinitelyPresentedCommHopfAlgCat.baseChangeFunctor A B).op
          E_B.unitIso.symm ≪≫ Functor.rightUnitor _)

section WeilRestrictionAdjunction

variable [Module.Finite A B] [Module.Projective A B]

/-- Weil restriction of finitely presented affine group schemes along a finite projective morphism
`Spec B ⟶ Spec A`. -/
@[expose] noncomputable def weilRestrictionFunctor :
    FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of B) ⥤
      FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of A) :=
  (finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat B).inverse ⋙
    (FinitelyPresentedCommHopfAlgCat.weilRestrictionFunctor A B).op ⋙
    (finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat A).functor

/-- **Scheme-theoretic Weil restriction adjunction.** For a finite projective ring map `A → B`,
base change along `Spec B ⟶ Spec A` is left adjoint to Weil restriction on finitely presented
affine group schemes. -/
noncomputable def baseChangeWeilRestrictionAdjunction :
    baseChangeFunctor A B ⊣ weilRestrictionFunctor A B := by
  let E_A := finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat A
  let E_B := finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat B
  exact (E_A.symm.toAdjunction.comp
    ((FinitelyPresentedCommHopfAlgCat.weilRestrictionBaseChangeAdjunction A B).op.comp
      E_B.toAdjunction)).ofNatIsoLeft
    ((Functor.associator E_A.inverse
        (FinitelyPresentedCommHopfAlgCat.baseChangeFunctor A B).op E_B.functor).symm ≪≫
      Functor.isoWhiskerRight (baseChangeCoordinateNatIso A B).symm E_B.functor ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (baseChangeFunctor A B) E_B.counitIso ≪≫
      Functor.rightUnitor _)

/-- The diagonal unit morphism `H₀ ⟶ Res_{B/A}((H₀)_B)` of the scheme-theoretic Weil restriction
adjunction along a finite projective ring map `A → B`. -/
noncomputable def weilRestrictionUnit
    (H₀ : FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of A)) :
    H₀ ⟶ (weilRestrictionFunctor A B).obj ((baseChangeFunctor A B).obj H₀) :=
  (baseChangeWeilRestrictionAdjunction A B).unit.app H₀

/-- Explicit definition of `weilRestrictionUnit` as the unit component of
`baseChangeWeilRestrictionAdjunction`. -/
theorem weilRestrictionUnit_def
    (H₀ : FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of A)) :
    weilRestrictionUnit A B H₀ = (baseChangeWeilRestrictionAdjunction A B).unit.app H₀ := by rfl

/-- Naturality of the scheme-theoretic Weil restriction unit `weilRestrictionUnit`. -/
theorem weilRestrictionUnit_naturality
    {H₀ H₁ : FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of A)} (f : H₀ ⟶ H₁) :
    f ≫ weilRestrictionUnit A B H₁ =
      weilRestrictionUnit A B H₀ ≫
        (weilRestrictionFunctor A B).map ((baseChangeFunctor A B).map f) :=
  (baseChangeWeilRestrictionAdjunction A B).unit.naturality f

/-- The universal-evaluation counit morphism `(Res_{B/A} G)_B ⟶ G` of the scheme-theoretic Weil
restriction adjunction along a finite projective ring map `A → B`. -/
noncomputable def weilRestrictionCounit
    (G : FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of B)) :
    (baseChangeFunctor A B).obj ((weilRestrictionFunctor A B).obj G) ⟶ G :=
  (baseChangeWeilRestrictionAdjunction A B).counit.app G

/-- Explicit definition of `weilRestrictionCounit` as the counit component of
`baseChangeWeilRestrictionAdjunction`. -/
theorem weilRestrictionCounit_def
    (G : FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of B)) :
    weilRestrictionCounit A B G = (baseChangeWeilRestrictionAdjunction A B).counit.app G := by rfl

/-- Naturality of the scheme-theoretic Weil restriction counit `weilRestrictionCounit`. -/
theorem weilRestrictionCounit_naturality
    {G₁ G₂ : FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of B)} (g : G₁ ⟶ G₂) :
    (baseChangeFunctor A B).map ((weilRestrictionFunctor A B).map g) ≫
        weilRestrictionCounit A B G₂ =
      weilRestrictionCounit A B G₁ ≫ g :=
  (baseChangeWeilRestrictionAdjunction A B).counit.naturality g

/-- Left triangle identity for the scheme-theoretic Weil restriction adjunction: base-changing
`weilRestrictionUnit` along `Spec B ⟶ Spec A` and composing with `weilRestrictionCounit` recovers
the identity on `(baseChangeFunctor A B).obj H₀`. -/
@[simp]
theorem weilRestriction_left_triangle
    (H₀ : FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of A)) :
    (baseChangeFunctor A B).map (weilRestrictionUnit A B H₀) ≫
        weilRestrictionCounit A B ((baseChangeFunctor A B).obj H₀) =
      𝟙 ((baseChangeFunctor A B).obj H₀) :=
  (baseChangeWeilRestrictionAdjunction A B).left_triangle_components H₀

/-- Right triangle identity for the scheme-theoretic Weil restriction adjunction: composing
`weilRestrictionUnit` on `(weilRestrictionFunctor A B).obj G` with `weilRestrictionFunctor` applied
to `weilRestrictionCounit` recovers the identity on `(weilRestrictionFunctor A B).obj G`. -/
@[simp]
theorem weilRestriction_right_triangle
    (G : FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of B)) :
    weilRestrictionUnit A B ((weilRestrictionFunctor A B).obj G) ≫
        (weilRestrictionFunctor A B).map (weilRestrictionCounit A B G) =
      𝟙 ((weilRestrictionFunctor A B).obj G) :=
  (baseChangeWeilRestrictionAdjunction A B).right_triangle_components G

end WeilRestrictionAdjunction

end SchemeAdjunction

section SchemePoints

variable (R : Type u) [CommRing R]

/-- A finitely presented affine group scheme is isomorphic as a group object over `Spec R` to the
Hopf spectrum of its coordinate Hopf algebra. -/
noncomputable def coordinateHopfSpecGrpIso
    (G : FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of R)) :
    (hopfSpec (CommRingCat.of R)).obj
        (op ((finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat
          R).inverse.obj G).unop.obj) ≅ G.obj.obj :=
  let E := finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat R
  ((finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat.functorCompιIso
      R).app (E.inverse.obj G)).symm ≪≫
    ((finitelyPresentedAffineGroupSchemeProperty (.of R)).ι ⋙
      (affineGroupSchemeProperty (.of R)).ι).mapIso (E.counitIso.app G)

/-- Transport of relative `Spec T`-points along an isomorphism of group objects over `Spec R`. -/
noncomputable def schemePointsMulEquivOfGrpIso
    {G₁ G₂ : Grp (Over (Spec (CommRingCat.of R)))} (e : G₁ ≅ G₂)
    (T : Type u) [CommRing T] [Algebra R T] :
    ((Spec (CommRingCat.of T)).asOver (Spec (CommRingCat.of R)) ⟶ G₁.X) ≃*
      ((Spec (CommRingCat.of T)).asOver (Spec (CommRingCat.of R)) ⟶ G₂.X) := by
  let eGrp := (Functor.isoWhiskerLeft
    (opOp (CommAlgCat.{u} R) ⋙ (algSpec (CommRingCat.of R)).op)
    (yonedaGrp.mapIso e)).app (CommAlgCat.of R T)
  exact
    { toFun := eGrp.hom.hom
      invFun := eGrp.inv.hom
      left_inv := fun p ↦ congrArg (fun φ : GrpCat.of _ ⟶ GrpCat.of _ ↦ φ.hom p) eGrp.hom_inv_id
      right_inv := fun q ↦ congrArg (fun φ : GrpCat.of _ ⟶ GrpCat.of _ ↦ φ.hom q) eGrp.inv_hom_id
      map_mul' := eGrp.hom.hom.map_mul }

/-- Multiplicative equivalence between `Spec T`-valued scheme points of a finitely presented affine
group scheme and convolution points of its coordinate Hopf algebra. -/
noncomputable def coordinateSchemePointsMulEquiv
    (G : FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of R))
    (T : Type u) [CommRing T] [Algebra R T] :
    ((Spec (CommRingCat.of T)).asOver (Spec (CommRingCat.of R)) ⟶ G.obj.obj.X) ≃*
      WithConv (((finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat
        R).inverse.obj G).unop.obj →ₐ[R] T) :=
  (schemePointsMulEquivOfGrpIso R (coordinateHopfSpecGrpIso R G).symm T).trans
    Spec.mapMulEquiv.symm

variable {R}

/-- Group-object isomorphism between `weilRestrictionFunctor` on `G` and the Hopf spectrum of the
Weil restriction of the coordinate Hopf algebra of `G`. -/
noncomputable def weilRestrictionHopfSpecGrpIso
    (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] [Module.Projective A B]
    (G : FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of B)) :
    ((weilRestrictionFunctor A B).obj G).obj.obj ≅
      (hopfSpec (CommRingCat.of A)).obj
        (op (CommHopfAlgCat.of A (Algebra.WeilRestriction A B
          ((finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat
            B).inverse.obj G).unop.obj))) :=
  (finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat.functorCompιIso
    A).app (op ((FinitelyPresentedCommHopfAlgCat.weilRestrictionFunctor A B).obj
      ((finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat
        B).inverse.obj G).unop))

/-- **Scheme-valued points of the Weil restriction.** For any finitely presented affine group
scheme `G` over `Spec B` and any commutative `A`-algebra `T`, the group of `Spec T`-points of
`(weilRestrictionFunctor A B).obj G` over `Spec A` is multiplicatively isomorphic to the group of
`Spec (B ⊗[A] T)`-points of `G` over `Spec B`. -/
noncomputable def weilRestrictionSchemePointsMulEquiv
    (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] [Module.Projective A B]
    (G : FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of B))
    (T : Type u) [CommRing T] [Algebra A T] :
    ((Spec (CommRingCat.of T)).asOver (Spec (CommRingCat.of A)) ⟶
        ((weilRestrictionFunctor A B).obj G).obj.obj.X) ≃*
      ((Spec (CommRingCat.of (B ⊗[A] T))).asOver (Spec (CommRingCat.of B)) ⟶ G.obj.obj.X) :=
  ((schemePointsMulEquivOfGrpIso A (weilRestrictionHopfSpecGrpIso A B G) T).trans
    Spec.mapMulEquiv.symm).trans
    ((Algebra.WeilRestriction.pointsMulEquiv A B
      ((finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat
        B).inverse.obj G).unop.obj T).trans
      (coordinateSchemePointsMulEquiv B G (B ⊗[A] T)).symm)

end SchemePoints

end FinitelyPresentedAffineGroupSchemeCat

end TauCeti
