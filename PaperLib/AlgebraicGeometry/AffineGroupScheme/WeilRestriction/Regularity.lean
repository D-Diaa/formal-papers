/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.AffineGroupScheme.WeilRestriction.Adjunction
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Connected

import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.Connected
import TauCeti.AlgebraicGeometry.AffineGroupScheme.ClosedImmersion
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Smooth
import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Basic
import TauCeti.RingTheory.WeilRestriction.Etale

/-!
# Regularity Preservation and Torus Separation Witnesses for Weil Restriction

For a finite projective ring homomorphism `A → B`, this module proves preservation laws for
`TauCeti.FinitelyPresentedAffineGroupSchemeCat.weilRestrictionFunctor A B` and exhibits
geometric connectedness and torsion-separation witnesses on `Res_{B/A}(𝔾_{m, B})`:

1. **Coordinate characterizations**: characterizes étaleness
   (`etale_iff_algebraEtale_coordinate_finitelyPresented`), commutativity
   (`isCommMonObj_iff_isCocomm_coordinate_finitelyPresented`), smoothness
   (`smooth_iff_algebraSmooth_coordinate_finitelyPresented`), and closed immersions
   (`isClosedImmersion_iff_surjective_coordinate`) of finitely presented affine group schemes in
   terms of their coordinate Hopf algebras.
2. **Preservation laws**: proves that `weilRestrictionFunctor A B` preserves commutativity,
   closed immersions, formal smoothness, smoothness, formal étaleness, and étaleness (with matching
   typeclass instances).
3. **Multiplicative-group torus and Gaussian-rational witness**: bundles `multiplicativeGroup R`,
   shows over any field `k` and finite-dimensional commutative `k`-algebra `B` that
   `Res_{B/k}(𝔾_{m, B})` is smooth, commutative, and geometrically connected
   (`geometricallyConnected_weilRestriction_gm`), and over `A = ℚ`, `B = ℚ[i]` distinguishes
   `Res_{ℚ[i]/ℚ}(𝔾_{m, ℚ[i]})` from `𝔾_{m, ℚ}` via 4-torsion `ℚ`-points
   (`not_nonempty_iso_weilRestriction_gm_rat`).

## Main declarations

* `TauCeti.algebraEtale_iff_etale_hopfSpec`,
  `TauCeti.etale_iff_algebraEtale_coordinate_finitelyPresented`,
  `TauCeti.isCommMonObj_iff_isCocomm_coordinate_finitelyPresented`
* `FinitelyPresentedAffineGroupSchemeCat.smooth_iff_algebraSmooth_coordinate_finitelyPresented`,
  `FinitelyPresentedAffineGroupSchemeCat.isClosedImmersion_iff_surjective_coordinate`
* `TauCeti.FinitelyPresentedAffineGroupSchemeCat.isCommMonObj_weilRestrictionFunctor`,
  `TauCeti.FinitelyPresentedAffineGroupSchemeCat.isClosedImmersion_weilRestrictionFunctor_map`,
  `TauCeti.FinitelyPresentedAffineGroupSchemeCat.formallySmooth_coordinate_weilRestrictionFunctor`,
  `TauCeti.FinitelyPresentedAffineGroupSchemeCat.smooth_weilRestrictionFunctor`,
  `TauCeti.FinitelyPresentedAffineGroupSchemeCat.formallyEtale_coordinate_weilRestrictionFunctor`,
  `TauCeti.FinitelyPresentedAffineGroupSchemeCat.etale_weilRestrictionFunctor`
* `TauCeti.FinitelyPresentedAffineGroupSchemeCat.multiplicativeGroup`,
  `TauCeti.FinitelyPresentedAffineGroupSchemeCat.multiplicativeGroupSchemePointsMulEquiv`,
  `TauCeti.FinitelyPresentedAffineGroupSchemeCat.weilRestrictionGmSchemePointsMulEquiv`,
  `TauCeti.FinitelyPresentedAffineGroupSchemeCat.smooth_weilRestriction_gm`,
  `TauCeti.FinitelyPresentedAffineGroupSchemeCat.isCommMonObj_weilRestriction_gm`,
  `TauCeti.FinitelyPresentedAffineGroupSchemeCat.geometricallyConnected_weilRestriction_gm`,
  `TauCeti.FinitelyPresentedAffineGroupSchemeCat.finrank_gaussianRationals`,
  `TauCeti.FinitelyPresentedAffineGroupSchemeCat.exists_order_four_point_weilRestriction_gm_rat`,
  `TauCeti.FinitelyPresentedAffineGroupSchemeCat.pow_two_eq_one_of_pow_four_eq_one_gm_rat`,
  `TauCeti.FinitelyPresentedAffineGroupSchemeCat.not_nonempty_iso_weilRestriction_gm_rat`
-/

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct CategoryTheory.MonObj LaurentPolynomial

namespace TauCeti

universe u

section EtaleProperties

private instance smooth_respectsIso_local : MorphismProperty.RespectsIso (@Smooth) := by
  rw [HasRingHomProperty.eq_affineLocally @Smooth]
  exact affineLocally_respectsIso (@RingHom.Smooth) RingHom.Smooth.respectsIso

private instance etale_respectsIso : MorphismProperty.RespectsIso (@Etale) := by
  rw [HasRingHomProperty.eq_affineLocally @Etale]
  exact affineLocally_respectsIso (@RingHom.Etale) RingHom.Etale.respectsIso

/-- A commutative Hopf algebra is étale over its base ring if and only if the structural morphism
of its Hopf spectrum is étale. -/
theorem algebraEtale_iff_etale_hopfSpec (R : Type u) [CommRing R] (H : CommHopfAlgCat.{u} R) :
    Algebra.Etale R H ↔ Etale (((hopfSpec (CommRingCat.of R)).obj (op H)).X.hom) := by
  rw [hopfSpec_obj_X_hom, MorphismProperty.cancel_left_of_respectsIso (P := @Etale)
    (eqToHom (hopfSpec_obj_X_left R H)), HasRingHomProperty.Spec_iff (P := @Etale)]
  exact RingHom.etale_algebraMap.symm

private def etaleAffineGroupSchemeProperty (S : CommRingCat.{u}) :
    ObjectProperty (AffineGroupSchemeCat S) := fun G ↦ Etale G.obj.X.hom

private instance (S : CommRingCat.{u}) :
    (etaleAffineGroupSchemeProperty S).IsClosedUnderIsomorphisms where
  of_iso e hG := (MorphismProperty.over_iso_iff (@Etale)
    ((Grp.forget _).mapIso ((affineGroupSchemeProperty S).ι.mapIso e))).mp hG

/-- A finitely presented affine group scheme has étale structural morphism if and only if its
coordinate Hopf algebra is étale. -/
theorem etale_iff_algebraEtale_coordinate_finitelyPresented
    (R : Type u) [CommRing R] (G : FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of R)) :
    Etale G.obj.obj.X.hom ↔
      Algebra.Etale R
        ((finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat
          R).inverse.obj G).unop.obj :=
  finitelyPresented_objectProperty_iff_coordinate R
    (etaleAffineGroupSchemeProperty (CommRingCat.of R)) (fun H ↦ Algebra.Etale R H)
    (objectProperty_inverseImage_commHopfAlgCatOpEquiv R _ _
      fun H ↦ (algebraEtale_iff_etale_hopfSpec R H).symm) G

private def commAffineGroupSchemeProperty (S : CommRingCat.{u}) :
    ObjectProperty (AffineGroupSchemeCat S) := fun G ↦ IsCommMonObj G.obj.X

private instance (S : CommRingCat.{u}) :
    (commAffineGroupSchemeProperty S).IsClosedUnderIsomorphisms where
  of_iso e hG := isCommMonObj_of_grp_iso ((affineGroupSchemeProperty S).ι.mapIso e) hG

/-- A finitely presented affine group scheme is commutative as a group object if and only if its
coordinate Hopf algebra is cocommutative. -/
theorem isCommMonObj_iff_isCocomm_coordinate_finitelyPresented
    (R : Type u) [CommRing R] (G : FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of R)) :
    IsCommMonObj G.obj.obj.X ↔
      Coalgebra.IsCocomm R
        ((finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat
          R).inverse.obj G).unop.obj :=
  finitelyPresented_objectProperty_iff_coordinate R
    (commAffineGroupSchemeProperty (CommRingCat.of R)) (fun H ↦ Coalgebra.IsCocomm R H)
    (objectProperty_inverseImage_commHopfAlgCatOpEquiv R _ _
      fun H ↦ (isCocomm_iff_isCommMonObj_hopfSpec R H).symm) G

end EtaleProperties

namespace FinitelyPresentedAffineGroupSchemeCat

section Preservation

variable (R : Type u) [CommRing R]

/-- A finitely presented affine group scheme has smooth structural morphism if and only if its
coordinate Hopf algebra is smooth. -/
theorem smooth_iff_algebraSmooth_coordinate_finitelyPresented
    (G : FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of R)) :
    Smooth G.obj.obj.X.hom ↔
      Algebra.Smooth R
        ((finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat
          R).inverse.obj G).unop.obj := by
  rw [← smoothAffineGroupSchemeProperty_iff, ← smoothCommHopfAlgProperty_iff]
  exact finitelyPresented_objectProperty_iff_coordinate R
    (smoothAffineGroupSchemeProperty (CommRingCat.of R)) (smoothCommHopfAlgProperty R)
    (smoothAffineGroupSchemeProperty_inverseImage R) G

private theorem isClosedImmersion_functor_map_iff
    {H K : FinitelyPresentedCommHopfAlgCat.{u} R} (ψ : H ⟶ K) :
    IsClosedImmersion
        (((finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat
          R).functor.map ψ.op).hom.hom.hom.hom.left) ↔
      Function.Surjective (FinitelyPresentedCommHopfAlgCat.toBialgHom ψ) := by
  let S := CommRingCat.of R
  let E := finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat R
  let α :=
    finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat.functorCompιIso R
  have hnat := α.hom.naturality ψ.op
  change (E.functor.map ψ.op).hom.hom ≫ α.hom.app (op H) =
    α.hom.app (op K) ≫ (hopfSpec S).map ψ.hom.op at hnat
  have heq : (E.functor.map ψ.op).hom.hom =
      (α.hom.app (op K) ≫ (hopfSpec S).map ψ.hom.op) ≫ α.inv.app (op H) :=
    (Iso.eq_comp_inv (α.app (op H))).mpr hnat
  rw [← closedSubgroupMorphismProperty_iff (Spec S), heq,
    MorphismProperty.cancel_right_of_respectsIso (P := closedSubgroupMorphismProperty (Spec S)),
    MorphismProperty.cancel_left_of_respectsIso (P := closedSubgroupMorphismProperty (Spec S)),
    closedSubgroupMorphismProperty_iff (Spec S)]
  exact CommHopfAlgCat.isClosedImmersion_hopfSpec_map_iff (S := S) ψ.hom

/-- A morphism of finitely presented affine group schemes is a closed immersion on underlying
schemes if and only if the induced morphism on coordinate Hopf algebras is surjective. -/
theorem isClosedImmersion_iff_surjective_coordinate
    {G₁ G₂ : FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of R)} (f : G₁ ⟶ G₂) :
    IsClosedImmersion f.hom.hom.hom.hom.left ↔
      Function.Surjective
        (FinitelyPresentedCommHopfAlgCat.toBialgHom
          ((finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat
            R).inverse.map f).unop) := by
  let S := CommRingCat.of R
  let E := finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat R
  let F : FinitelyPresentedAffineGroupSchemeCat S ⥤ Grp (Over (Spec S)) :=
    (finitelyPresentedAffineGroupSchemeProperty S).ι ⋙ (affineGroupSchemeProperty S).ι
  have hnat := E.counitIso.hom.naturality f
  change E.functor.map (E.inverse.map f) ≫ E.counitIso.hom.app G₂ =
    E.counitIso.hom.app G₁ ≫ f at hnat
  have hf : f = (E.counitIso.inv.app G₁ ≫ E.functor.map (E.inverse.map f)) ≫
      E.counitIso.hom.app G₂ := by
    rw [Category.assoc, hnat, Iso.inv_hom_id_app_assoc]
  have hf' : F.map f = (F.map (E.counitIso.inv.app G₁) ≫ F.map (E.functor.map (E.inverse.map f))) ≫
      F.map (E.counitIso.hom.app G₂) := by
    conv_lhs => rw [hf]
    rw [F.map_comp, F.map_comp]
  change IsClosedImmersion (F.map f).hom.hom.left ↔ _
  rw [← closedSubgroupMorphismProperty_iff (Spec S), hf',
    MorphismProperty.cancel_right_of_respectsIso (P := closedSubgroupMorphismProperty (Spec S)),
    MorphismProperty.cancel_left_of_respectsIso (P := closedSubgroupMorphismProperty (Spec S)),
    closedSubgroupMorphismProperty_iff (Spec S)]
  exact isClosedImmersion_functor_map_iff R (E.inverse.map f).unop

variable {R}
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
  [Module.Finite A B] [Module.Projective A B]

/-- Weil restriction along a finite projective algebra `A → B` preserves commutativity of finitely
presented affine group schemes. -/
theorem isCommMonObj_weilRestrictionFunctor
    (G : FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of B)) [IsCommMonObj G.obj.obj.X] :
    IsCommMonObj (((weilRestrictionFunctor A B).obj G).obj.obj.X) := by
  have := (isCommMonObj_iff_isCocomm_coordinate_finitelyPresented B G).mp inferInstance
  let W := (FinitelyPresentedCommHopfAlgCat.weilRestrictionFunctor A B).obj
    ((finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat
      B).inverse.obj G).unop
  have hCocommW : Coalgebra.IsCocomm A W.obj := Algebra.WeilRestriction.instIsCocomm
  exact isCommMonObj_of_grp_iso (weilRestrictionHopfSpecGrpIso A B G).symm
    ((isCocomm_iff_isCommMonObj_hopfSpec A W.obj).mp hCocommW)

/-- Commutative group-object instance on the Weil restriction of a commutative finitely presented
affine group scheme. -/
instance instIsCommMonObjWeilRestrictionFunctor
    (G : FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of B)) [IsCommMonObj G.obj.obj.X] :
    IsCommMonObj (((weilRestrictionFunctor A B).obj G).obj.obj.X) :=
  isCommMonObj_weilRestrictionFunctor A B G

/-- Weil restriction along a finite projective algebra `A → B` preserves closed immersions of
finitely presented affine group schemes. -/
theorem isClosedImmersion_weilRestrictionFunctor_map
    {G₁ G₂ : FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of B)} (f : G₁ ⟶ G₂)
    [IsClosedImmersion f.hom.hom.hom.hom.left] :
    IsClosedImmersion (((weilRestrictionFunctor A B).map f).hom.hom.hom.hom.left) := by
  have hsurj := (isClosedImmersion_iff_surjective_coordinate B f).mp inferInstance
  let ψ := ((finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat
    B).inverse.map f).unop
  have hsurjW : Function.Surjective (FinitelyPresentedCommHopfAlgCat.toBialgHom
      ((FinitelyPresentedCommHopfAlgCat.weilRestrictionFunctor A B).map ψ)) := by
    rw [show ⇑(FinitelyPresentedCommHopfAlgCat.toBialgHom
        ((FinitelyPresentedCommHopfAlgCat.weilRestrictionFunctor A B).map ψ)) =
      ⇑(Algebra.WeilRestriction.map A B (FinitelyPresentedCommHopfAlgCat.toBialgHom ψ).toAlgHom)
      from funext (Algebra.WeilRestriction.mapBialgHom_apply _)]
    exact Algebra.WeilRestriction.map_surjective hsurj
  exact (isClosedImmersion_functor_map_iff A
    ((FinitelyPresentedCommHopfAlgCat.weilRestrictionFunctor A B).map ψ)).mpr hsurjW

/-- Closed-immersion instance on the Weil restriction of a closed immersion of finitely presented
affine group schemes. -/
instance instIsClosedImmersionWeilRestrictionFunctorMap
    {G₁ G₂ : FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of B)} (f : G₁ ⟶ G₂)
    [IsClosedImmersion f.hom.hom.hom.hom.left] :
    IsClosedImmersion (((weilRestrictionFunctor A B).map f).hom.hom.hom.hom.left) :=
  isClosedImmersion_weilRestrictionFunctor_map A B f

/-- Weil restriction along a finite projective algebra `A → B` preserves formal smoothness of
the coordinate Hopf algebra of a finitely presented affine group scheme. -/
theorem formallySmooth_coordinate_weilRestrictionFunctor
    (G : FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of B))
    [hFS_B : Algebra.FormallySmooth B
      ((finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat
        B).inverse.obj G).unop.obj] :
    Algebra.FormallySmooth A
      ((finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat
        A).inverse.obj ((weilRestrictionFunctor A B).obj G)).unop.obj := by
  let H := ((finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat
    B).inverse.obj G).unop
  let W := (FinitelyPresentedCommHopfAlgCat.weilRestrictionFunctor A B).obj H
  have : Algebra.FormallySmooth A W.obj := Algebra.WeilRestriction.instFormallySmooth A B H.obj
  let E_A := finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat A
  let eHopf : W.obj ≅ (E_A.inverse.obj ((weilRestrictionFunctor A B).obj G)).unop.obj :=
    (forget₂ (FinitelyPresentedCommHopfAlgCat.{u} A) (CommHopfAlgCat.{u} A)).mapIso
      (Iso.unop (E_A.unitIso.app (op W))).symm
  exact Algebra.FormallySmooth.of_equiv (CommHopfAlgCat.ofIso eHopf).toAlgEquiv

/-- Weil restriction along a finite projective algebra `A → B` preserves smoothness of finitely
presented affine group schemes. -/
theorem smooth_weilRestrictionFunctor
    (G : FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of B)) [Smooth G.obj.obj.X.hom] :
    Smooth (((weilRestrictionFunctor A B).obj G).obj.obj.X.hom) := by
  have := (smooth_iff_algebraSmooth_coordinate_finitelyPresented B G).mp inferInstance
  let H := ((finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat
    B).inverse.obj G).unop
  have hSmoothW : Algebra.Smooth A (Algebra.WeilRestriction A B H.obj) :=
    Algebra.WeilRestriction.instSmooth A B H.obj
  let W := (FinitelyPresentedCommHopfAlgCat.weilRestrictionFunctor A B).obj H
  exact (MorphismProperty.over_iso_iff (@Smooth)
    ((Grp.forget _).mapIso (weilRestrictionHopfSpecGrpIso A B G).symm)).mp
    ((smoothAffineGroupSchemeProperty_iff (CommRingCat.of A) _).mp
      ((algebraSmooth_iff_smooth_hopfSpec A W.obj).mp
        ((smoothCommHopfAlgProperty_iff W.obj).mpr hSmoothW)))

/-- Smoothness instance on the Weil restriction of a smooth finitely presented affine group
scheme. -/
instance instSmoothWeilRestrictionFunctor
    (G : FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of B)) [Smooth G.obj.obj.X.hom] :
    Smooth (((weilRestrictionFunctor A B).obj G).obj.obj.X.hom) :=
  smooth_weilRestrictionFunctor A B G

/-- Weil restriction along a finite projective algebra `A → B` preserves formal étaleness of the
coordinate Hopf algebra of a finitely presented affine group scheme. -/
theorem formallyEtale_coordinate_weilRestrictionFunctor
    (G : FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of B))
    [hFE_B : Algebra.FormallyEtale B
      ((finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat
        B).inverse.obj G).unop.obj] :
    Algebra.FormallyEtale A
      ((finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat
        A).inverse.obj ((weilRestrictionFunctor A B).obj G)).unop.obj := by
  let H := ((finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat
    B).inverse.obj G).unop
  let W := (FinitelyPresentedCommHopfAlgCat.weilRestrictionFunctor A B).obj H
  have : Algebra.FormallyEtale A W.obj := Algebra.WeilRestriction.instFormallyEtale A B H.obj
  let E_A := finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat A
  let eHopf : W.obj ≅ (E_A.inverse.obj ((weilRestrictionFunctor A B).obj G)).unop.obj :=
    (forget₂ (FinitelyPresentedCommHopfAlgCat.{u} A) (CommHopfAlgCat.{u} A)).mapIso
      (Iso.unop (E_A.unitIso.app (op W))).symm
  exact Algebra.FormallyEtale.of_equiv (CommHopfAlgCat.ofIso eHopf).toAlgEquiv

/-- Weil restriction along a finite projective algebra `A → B` preserves étaleness of finitely
presented affine group schemes. -/
theorem etale_weilRestrictionFunctor
    (G : FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of B)) [Etale G.obj.obj.X.hom] :
    Etale (((weilRestrictionFunctor A B).obj G).obj.obj.X.hom) := by
  have := (etale_iff_algebraEtale_coordinate_finitelyPresented B G).mp inferInstance
  let H := ((finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat
    B).inverse.obj G).unop
  have hEtaleW : Algebra.Etale A (Algebra.WeilRestriction A B H.obj) :=
    Algebra.WeilRestriction.instEtale A B H.obj
  let W := (FinitelyPresentedCommHopfAlgCat.weilRestrictionFunctor A B).obj H
  exact (MorphismProperty.over_iso_iff (@Etale)
    ((Grp.forget _).mapIso (weilRestrictionHopfSpecGrpIso A B G).symm)).mp
    ((algebraEtale_iff_etale_hopfSpec A W.obj).mp hEtaleW)

/-- Étaleness instance on the Weil restriction of an étale finitely presented affine group
scheme. -/
instance instEtaleWeilRestrictionFunctor
    (G : FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of B)) [Etale G.obj.obj.X.hom] :
    Etale (((weilRestrictionFunctor A B).obj G).obj.obj.X.hom) :=
  etale_weilRestrictionFunctor A B G

end Preservation

section TorusWitness

/-- The multiplicative group scheme $\mathbb{G}_{m, R}$ as a finitely presented affine group scheme
over `Spec R`, represented by the Laurent polynomial Hopf algebra `R[T;T⁻¹]`. -/
noncomputable def multiplicativeGroup (R : Type u) [CommRing R] :
    FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of R) :=
  (finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat R).functor.obj
    (op (FinitelyPresentedCommHopfAlgCat.of R R[T;T⁻¹]))

/-- The multiplicative group scheme $\mathbb{G}_{m, R}$ is smooth over `Spec R`. -/
instance instSmoothMultiplicativeGroup (R : Type u) [CommRing R] :
    Smooth (multiplicativeGroup R).obj.obj.X.hom := by
  let eObj :=
    (finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat.functorCompιIso
      R).app (op (FinitelyPresentedCommHopfAlgCat.of R R[T;T⁻¹]))
  exact (MorphismProperty.over_iso_iff (@Smooth) ((Grp.forget _).mapIso eObj.symm)).mp
    ((smoothAffineGroupSchemeProperty_iff (CommRingCat.of R) _).mp
      ((algebraSmooth_iff_smooth_hopfSpec R (CommHopfAlgCat.of R R[T;T⁻¹])).mp
        ((smoothCommHopfAlgProperty_iff (CommHopfAlgCat.of R R[T;T⁻¹])).mpr inferInstance)))

/-- The multiplicative group scheme $\mathbb{G}_{m, R}$ is a commutative group object over
`Spec R`. -/
instance instIsCommMonObjMultiplicativeGroup (R : Type u) [CommRing R] :
    IsCommMonObj (multiplicativeGroup R).obj.obj.X :=
  isCommMonObj_of_grp_iso
    ((finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat.functorCompιIso
      R).app (op (FinitelyPresentedCommHopfAlgCat.of R R[T;T⁻¹]))).symm
    (inferInstance :
      IsCommMonObj (((hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R R[T;T⁻¹]))).X))

/-- The `Spec T`-valued scheme points of $\mathbb{G}_{m, R}$ over `Spec R` are multiplicatively
isomorphic to `Tˣ`. -/
noncomputable def multiplicativeGroupSchemePointsMulEquiv
    (R : Type u) [CommRing R] (T : Type u) [CommRing T] [Algebra R T] :
    ((Spec (CommRingCat.of T)).asOver (Spec (CommRingCat.of R)) ⟶
        (multiplicativeGroup R).obj.obj.X) ≃* Tˣ :=
  ((schemePointsMulEquivOfGrpIso R
    ((finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat.functorCompιIso
      R).app (op (FinitelyPresentedCommHopfAlgCat.of R R[T;T⁻¹]))) T).trans
    Spec.mapMulEquiv.symm).trans MultiplicativeGroup.pointsMulEquiv

/-- The `Spec T`-valued scheme points of $\mathrm{Res}_{B/A}(\mathbb{G}_{m, B})$ over `Spec A`
are multiplicatively isomorphic to `(B ⊗[A] T)ˣ`. -/
noncomputable def weilRestrictionGmSchemePointsMulEquiv
    (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] [Module.Projective A B]
    (T : Type u) [CommRing T] [Algebra A T] :
    ((Spec (CommRingCat.of T)).asOver (Spec (CommRingCat.of A)) ⟶
        ((weilRestrictionFunctor A B).obj (multiplicativeGroup B)).obj.obj.X) ≃* (B ⊗[A] T)ˣ :=
  (weilRestrictionSchemePointsMulEquiv A B (multiplicativeGroup B) T).trans
    (multiplicativeGroupSchemePointsMulEquiv B (B ⊗[A] T))

@[simp]
theorem weilRestrictionGmSchemePointsMulEquiv_apply
    (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] [Module.Projective A B]
    (T : Type u) [CommRing T] [Algebra A T]
    (p : (Spec (CommRingCat.of T)).asOver (Spec (CommRingCat.of A)) ⟶
      ((weilRestrictionFunctor A B).obj (multiplicativeGroup B)).obj.obj.X) :
    weilRestrictionGmSchemePointsMulEquiv A B T p =
      multiplicativeGroupSchemePointsMulEquiv B (B ⊗[A] T)
        (weilRestrictionSchemePointsMulEquiv A B (multiplicativeGroup B) T p) := by
  rfl

/-- For a finite-dimensional commutative algebra $B$ over a field $k$, the Weil restriction
$\mathrm{Res}_{B/k}(\mathbb{G}_{m, B})$ has smooth structural morphism. -/
theorem smooth_weilRestriction_gm
    (k B : Type u) [Field k] [CommRing B] [Algebra k B] [Module.Finite k B] :
    Smooth (((weilRestrictionFunctor k B).obj (multiplicativeGroup B)).obj.obj.X.hom) :=
  inferInstance

/-- For a finite-dimensional commutative algebra $B$ over a field $k$, the Weil restriction
$\mathrm{Res}_{B/k}(\mathbb{G}_{m, B})$ is a commutative group scheme. -/
theorem isCommMonObj_weilRestriction_gm
    (k B : Type u) [Field k] [CommRing B] [Algebra k B] [Module.Finite k B] :
    IsCommMonObj (((weilRestrictionFunctor k B).obj (multiplicativeGroup B)).obj.obj.X) :=
  inferInstance

/-- **Geometric connectedness of $\mathrm{Res}_{B/k}(\mathbb{G}_{m, B})$.** Over a field $k$ and a
finite-dimensional commutative $k$-algebra $B$, the Weil restriction of $\mathbb{G}_{m, B}$ is
geometrically connected over $\mathrm{Spec}\,k$. -/
theorem geometricallyConnected_weilRestriction_gm
    (k B : Type u) [Field k] [CommRing B] [Algebra k B] [Module.Finite k B] :
    GeometricallyConnected
      (((weilRestrictionFunctor k B).obj (multiplicativeGroup B)).obj.obj.X.hom) := by
  let E_B := finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat B
  let L := FinitelyPresentedCommHopfAlgCat.of B B[T;T⁻¹]
  let eW : (FinitelyPresentedCommHopfAlgCat.weilRestrictionFunctor k B).obj L ≅
      (FinitelyPresentedCommHopfAlgCat.weilRestrictionFunctor k B).obj
        (E_B.inverse.obj (multiplicativeGroup B)).unop :=
    (FinitelyPresentedCommHopfAlgCat.weilRestrictionFunctor k B).mapIso
      (Iso.unop (E_B.unitIso.app (op L))).symm
  let E_k := finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat k
  let W₀ := (FinitelyPresentedCommHopfAlgCat.weilRestrictionFunctor k B).obj L
  let eSpec : ((weilRestrictionFunctor k B).obj (multiplicativeGroup B)).obj.obj ≅
      (hopfSpec (CommRingCat.of k)).obj (op W₀.obj) :=
    ((finitelyPresentedAffineGroupSchemeProperty (CommRingCat.of k)).ι ⋙
        (affineGroupSchemeProperty (CommRingCat.of k)).ι).mapIso (E_k.functor.mapIso eW.op) ≪≫
      (finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat.functorCompιIso
        k).app (op W₀)
  exact (MorphismProperty.over_iso_iff (@GeometricallyConnected)
    ((Grp.forget _).mapIso eSpec.symm)).mp
    ((geometricallyConnectedCommHopfAlg_iff_geometricallyConnected_hopfSpec k W₀.obj).mp
      Algebra.WeilRestriction.geometricallyConnectedCommHopfAlgProperty_multiplicativeGroup)

/-- Geometric connectedness instance on $\mathrm{Res}_{B/k}(\mathbb{G}_{m, B})$ for a
finite-dimensional commutative algebra $B$ over a field $k$. -/
instance instGeometricallyConnectedWeilRestrictionGm
    (k B : Type u) [Field k] [CommRing B] [Algebra k B] [Module.Finite k B] :
    GeometricallyConnected
      (((weilRestrictionFunctor k B).obj (multiplicativeGroup B)).obj.obj.X.hom) :=
  geometricallyConnected_weilRestriction_gm k B

section GaussianRationalsWitness

open scoped QuadraticAlgebra

/-- The Gaussian rationals $\mathbb{Q}[i] = \mathrm{QuadraticAlgebra}\,\mathbb{Q}\,(-1)\,0$ form a
finite free $\mathbb{Q}$-module of rank $2$. -/
theorem finrank_gaussianRationals :
    Module.finrank ℚ (QuadraticAlgebra ℚ (-1) 0) = 2 :=
  QuadraticAlgebra.finrank_eq_two (-1 : ℚ) (0 : ℚ)

/-- The $\mathbb{Q}$-scheme points of the Weil restriction torus
$\mathrm{Res}_{\mathbb{Q}[i]/\mathbb{Q}}(\mathbb{G}_{m, \mathbb{Q}[i]})$ contain an element of
exact multiplicative order $4$. -/
theorem exists_order_four_point_weilRestriction_gm_rat :
    ∃ u : ((Spec (CommRingCat.of ℚ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        ((weilRestrictionFunctor ℚ (QuadraticAlgebra ℚ (-1) 0)).obj
          (multiplicativeGroup (QuadraticAlgebra ℚ (-1) 0))).obj.obj.X),
      u ^ 4 = 1 ∧ u ^ 2 ≠ 1 := by
  let B := QuadraticAlgebra ℚ (-1) 0
  have hmul : (QuadraticAlgebra.omega : B) * (-QuadraticAlgebra.omega) = 1 := by
    rw [mul_neg, QuadraticAlgebra.omega_mul_omega_eq_mk]; ext <;> simp
  have hmul' : (-QuadraticAlgebra.omega : B) * QuadraticAlgebra.omega = 1 := by
    rw [neg_mul, QuadraticAlgebra.omega_mul_omega_eq_mk]; ext <;> simp
  let iUnit : Bˣ := ⟨QuadraticAlgebra.omega, -QuadraticAlgebra.omega, hmul, hmul'⟩
  have hi2 : (iUnit : B) ^ 2 = -1 := by
    change (QuadraticAlgebra.omega : B) ^ 2 = -1
    rw [sq, QuadraticAlgebra.omega_mul_omega_eq_mk]; ext <;> simp
  have hi4_unit : iUnit ^ 4 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hi2]
    norm_num
  have hi2_ne : iUnit ^ 2 ≠ 1 := by
    intro h
    have hre := congrArg QuadraticAlgebra.re (congrArg Units.val h)
    rw [Units.val_pow_eq_pow_val, Units.val_one, hi2, QuadraticAlgebra.re_neg,
      QuadraticAlgebra.re_one] at hre
    norm_num at hre
  let ePts := (weilRestrictionGmSchemePointsMulEquiv ℚ B ℚ).trans
    (Units.mapEquiv (Algebra.TensorProduct.rid ℚ B B).toMulEquiv)
  refine ⟨ePts.symm iUnit, ?_, fun h ↦ hi2_ne (ePts.symm.injective ?_)⟩
  · rw [← map_pow, hi4_unit, map_one]
  · rw [map_pow, map_one]; exact h

/-- Every $4$-torsion $\mathbb{Q}$-scheme point of the split multiplicative group
$\mathbb{G}_{m, \mathbb{Q}}$ is already $2$-torsion. -/
theorem pow_two_eq_one_of_pow_four_eq_one_gm_rat
    (v : (Spec (CommRingCat.of ℚ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      (multiplicativeGroup ℚ).obj.obj.X) (hv : v ^ 4 = 1) : v ^ 2 = 1 := by
  let e := multiplicativeGroupSchemePointsMulEquiv ℚ ℚ
  apply e.injective; rw [map_pow, map_one]; apply Units.ext
  have hv4 : ((e v : ℚ) ^ 2) ^ 2 = 1 := by
    rw [← pow_mul, show 2 * 2 = 4 by rfl, ← Units.val_pow_eq_pow_val, ← map_pow, hv, map_one,
      Units.val_one]
  have hsq_nonneg : (0 : ℚ) ≤ (e v : ℚ) ^ 2 := sq_nonneg (e v : ℚ)
  rcases sq_eq_one_iff.mp hv4 with h1 | hm1
  · simpa [Units.val_pow_eq_pow_val] using h1
  · linarith

/-- **Nontrivial torus separation witness.** Over $\mathbb{Q}$, the Weil restriction
$\mathrm{Res}_{\mathbb{Q}[i]/\mathbb{Q}}(\mathbb{G}_{m, \mathbb{Q}[i]})$ and the split
multiplicative group $\mathbb{G}_{m, \mathbb{Q}}$ are not isomorphic in
`FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of ℚ)`. -/
theorem not_nonempty_iso_weilRestriction_gm_rat :
    ¬ Nonempty
      ((weilRestrictionFunctor ℚ (QuadraticAlgebra ℚ (-1) 0)).obj
        (multiplicativeGroup (QuadraticAlgebra ℚ (-1) 0)) ≅
        multiplicativeGroup ℚ) := by
  rintro ⟨eIso⟩
  let φ := schemePointsMulEquivOfGrpIso ℚ
    (((finitelyPresentedAffineGroupSchemeProperty (CommRingCat.of ℚ)).ι ⋙
      (affineGroupSchemeProperty (CommRingCat.of ℚ)).ι).mapIso eIso) ℚ
  obtain ⟨u, hu4, hu2⟩ := exists_order_four_point_weilRestriction_gm_rat
  have hφ4 : (φ u) ^ 4 = 1 := by rw [← map_pow, hu4, map_one]
  have hφ2 : (φ u) ^ 2 = 1 := pow_two_eq_one_of_pow_four_eq_one_gm_rat (φ u) hφ4
  exact hu2 (φ.injective (by rw [map_pow, map_one]; exact hφ2))

end GaussianRationalsWitness

end TorusWitness

end FinitelyPresentedAffineGroupSchemeCat

end TauCeti
