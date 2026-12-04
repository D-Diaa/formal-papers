/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points

import Mathlib.Algebra.Category.Grp.Zero
import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Kernel
import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Scheme
import TauCeti.Data.ZMod.Units
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Diagonalizable Group Schemes, Scheme-Valued Points, and Cartier Duality

This module bridges the contravariant diagonalizable group-scheme functor `D(-)`, its relative
Hopf-spectrum presentation, and its functor of `A`-valued points valued in multiplicative
character groups `G →* Aˣ`.

## Main results

* `Algebra.DiagGroupPartialActInterop.schemeFunctorPointsMulEquiv`: multiplicative equivalence
  between `A`-valued points of `(schemeFunctor R).obj G` and characters `G.unop →* Aˣ`.
* `Algebra.DiagGroupPartialActInterop.groupSchemeMap_contravariant_hom_simp`: contravariant
  evaluation formula for `groupSchemeMap` on scheme-valued points.
* `Algebra.DiagGroupPartialActInterop.schemeFunctorIsoHopfSpec_points_compat`: compatibility
  of `schemeFunctorIsoHopfSpec` with `mapMulEquivOfPresentation` and `groupSchemePointsMulEquiv`.
* `Algebra.DiagGroupPartialActInterop.schemePointsCharDualGroupNatIso` and
  `Algebra.DiagGroupPartialActInterop.schemePointsAlgNatIso`: natural isomorphisms of
  `CommGrpCat`-valued functors in both the character group and the test `R`-algebra.
* `Algebra.DiagGroupPartialActInterop.schemePointsMulEquiv_charDual_naturality`: simultaneous
  bifunctorial naturality square in both `f : G ⟶ H` and `phi : A →ₐ[R] B`.
* `Algebra.DiagGroupPartialActInterop.cartierCharacterOfSchemeHom`: Cartier duality bijection
  between diagonalizable group-scheme morphisms and character-group homomorphisms over a
  connected base `PrimeSpectrum R`.
* `Algebra.DiagGroupPartialActInterop.multiplicativeGroupScheme_pointsUnits_equiv`: scheme-valued
  points of `𝔾ₘ` identified multiplicatively with `Aˣ`, compatible with `laurentEvalEquiv`,
  characters, cocharacters, and integer power endomorphisms.
* `Algebra.DiagGroupPartialActInterop.muCharacterGroup`, `muGroupScheme`, and
  `muGroupSchemePointsEquiv`: cyclic group schemes `μₙ = D(ℤ/nℤ)`, their closed immersions
  into `𝔾ₘ`, annihilation by the `n`-th power map, triviality at `n = 1`, and concrete
  non-degeneracy witnesses over `ℚ` and `ZMod 7`.

All proofs use standard Lean axioms.
-/

public section

open CategoryTheory AlgebraicGeometry WithConv
open scoped CategoryTheory.MonObj

namespace Algebra.DiagGroupPartialActInterop

universe u

section SchemeFunctorPoints

/-- The object isomorphism between `((schemeFunctor R).obj G).X` and `(groupScheme R G.unop).X`
induced by `TauCeti.DiagonalizableGroup.schemeFunctor_obj`. -/
private noncomputable def schemeFunctorObjIso (R : Type u) [CommRing R]
    (G : (TauCeti.FGCommGrpCat.{u})ᵒᵖ) :
    ((TauCeti.DiagonalizableGroup.schemeFunctor R).obj G).X ≅
      (TauCeti.DiagonalizableGroup.groupScheme R G.unop).X :=
  (Grp.forget _).mapIso (eqToIso (TauCeti.DiagonalizableGroup.schemeFunctor_obj R G))

private instance schemeFunctorObjIso_isMonHom (R : Type u) [CommRing R]
    (G : (TauCeti.FGCommGrpCat.{u})ᵒᵖ) :
    IsMonHom (schemeFunctorObjIso R G).hom := by
  unfold schemeFunctorObjIso
  rw [Functor.mapIso_hom, Grp.forget_map]
  infer_instance

/-- Scheme-valued `A`-points of `(TauCeti.DiagonalizableGroup.schemeFunctor R).obj G` are
multiplicatively equivalent to characters `G.unop →* Aˣ`. -/
noncomputable def schemeFunctorPointsMulEquiv (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] (G : (TauCeti.FGCommGrpCat.{u})ᵒᵖ) :
    ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      ((TauCeti.DiagonalizableGroup.schemeFunctor R).obj G).X) ≃*
        (G.unop →* Aˣ) :=
  (Hom.mulEquivCongrRight (schemeFunctorObjIso R G)
    ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)))).trans
      (TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A) G.unop)

/-- Definitional expansion of `schemeFunctorPointsMulEquiv` as transport along
`schemeFunctor_obj` followed by `TauCeti.DiagonalizableGroup.schemePointsMulEquiv`. -/
theorem schemeFunctorPointsMulEquiv_def (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] (G : (TauCeti.FGCommGrpCat.{u})ᵒᵖ) :
    (schemeFunctorPointsMulEquiv R A G : _ → _) =
      fun p ↦ TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A) G.unop
        (p ≫ (eqToHom (TauCeti.DiagonalizableGroup.schemeFunctor_obj R G)).hom.hom) := by
  funext p
  rfl

/-- Evaluating `schemeFunctorPointsMulEquiv` transports a point along `schemeFunctor_obj`
and applies `TauCeti.DiagonalizableGroup.schemePointsMulEquiv`. -/
@[simp]
theorem schemeFunctorPointsMulEquiv_apply (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] (G : (TauCeti.FGCommGrpCat.{u})ᵒᵖ)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      ((TauCeti.DiagonalizableGroup.schemeFunctor R).obj G).X) :
    schemeFunctorPointsMulEquiv R A G p =
      TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A) G.unop
        (p ≫ (eqToHom (TauCeti.DiagonalizableGroup.schemeFunctor_obj R G)).hom.hom) := by
  rfl

/-- The inverse of `schemeFunctorPointsMulEquiv` builds the point of `groupScheme R G.unop`
and transports it back along `schemeFunctor_obj`. -/
@[simp]
theorem schemeFunctorPointsMulEquiv_symm_apply (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] (G : (TauCeti.FGCommGrpCat.{u})ᵒᵖ) (chi : G.unop →* Aˣ) :
    (schemeFunctorPointsMulEquiv R A G).symm chi =
      (TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A) G.unop).symm chi ≫
        (eqToHom (TauCeti.DiagonalizableGroup.schemeFunctor_obj R G).symm).hom.hom := by
  rfl

/-- Contravariant evaluation formula for `groupSchemeMap` on scheme-valued points: postcomposing
a point of `D(H)` by `groupSchemeMap R f` precomposes its character by `f`. -/
@[scoped simp]
theorem groupSchemeMap_contravariant_hom_simp {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] {G H : TauCeti.FGCommGrpCat.{u}} (f : G ⟶ H)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (TauCeti.DiagonalizableGroup.groupScheme R H).X)
    (g : G) :
    TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A) G
        (p ≫ (TauCeti.DiagonalizableGroup.groupSchemeMap R f).hom.hom) g =
      TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A) H p
        (f.hom.hom g) := by
  rw [TauCeti.DiagonalizableGroup.schemePointsMulEquiv_groupSchemeMap, MonoidHom.comp_apply]

/-- Postcomposing a scheme-valued point by the identity `groupSchemeMap` leaves its character
unchanged. -/
theorem schemePointsMulEquiv_groupSchemeMap_id {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (G : TauCeti.FGCommGrpCat.{u})
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (TauCeti.DiagonalizableGroup.groupScheme R G).X) :
    TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A) G
        (p ≫ (TauCeti.DiagonalizableGroup.groupSchemeMap R (𝟙 G)).hom.hom) =
      TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A) G p := by
  rw [TauCeti.DiagonalizableGroup.groupSchemeMap_id]
  simp

/-- Postcomposing a scheme-valued point by a composite `groupSchemeMap R (f ≫ g)` applies the
two character precompositions in contravariant order. -/
theorem schemePointsMulEquiv_groupSchemeMap_comp {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] {G H K : TauCeti.FGCommGrpCat.{u}} (f : G ⟶ H) (g : H ⟶ K)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (TauCeti.DiagonalizableGroup.groupScheme R K).X) :
    TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A) G
        (p ≫ (TauCeti.DiagonalizableGroup.groupSchemeMap R (f ≫ g)).hom.hom) =
      ((TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A) K p).comp
        g.hom.hom).comp f.hom.hom := by
  rw [TauCeti.DiagonalizableGroup.schemePointsMulEquiv_groupSchemeMap]
  rfl

/-- Inverse compatibility of `schemePointsMulEquiv` with `groupSchemeMap`: the point attached
to `chi.comp f.hom.hom` is the image of the point attached to `chi` under `groupSchemeMap R f`. -/
@[scoped simp]
theorem schemePointsMulEquiv_groupSchemeMap_symm {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] {G H : TauCeti.FGCommGrpCat.{u}} (f : G ⟶ H) (chi : H →* Aˣ) :
    (TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A) G).symm
        (chi.comp f.hom.hom) =
      (TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A) H).symm chi ≫
        (TauCeti.DiagonalizableGroup.groupSchemeMap R f).hom.hom := by
  apply (TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A) G).injective
  rw [MulEquiv.apply_symm_apply,
    TauCeti.DiagonalizableGroup.schemePointsMulEquiv_groupSchemeMap,
    MulEquiv.apply_symm_apply]

/-- Functorial action of `(schemeFunctor R).map f` under `schemeFunctorPointsMulEquiv`. -/
theorem schemeFunctorPointsMulEquiv_map (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] {G H : (TauCeti.FGCommGrpCat.{u})ᵒᵖ} (f : G ⟶ H)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      ((TauCeti.DiagonalizableGroup.schemeFunctor R).obj G).X) :
    schemeFunctorPointsMulEquiv R A H
        (p ≫ ((TauCeti.DiagonalizableGroup.schemeFunctor R).map f).hom.hom) =
      (schemeFunctorPointsMulEquiv R A G p).comp f.unop.hom.hom := by
  rw [schemeFunctorPointsMulEquiv_apply, schemeFunctorPointsMulEquiv_apply,
    TauCeti.DiagonalizableGroup.schemeFunctor_map]
  have hcomp :
      p ≫ (eqToHom (TauCeti.DiagonalizableGroup.schemeFunctor_obj R G) ≫
          TauCeti.DiagonalizableGroup.groupSchemeMap R f.unop ≫
          eqToHom (TauCeti.DiagonalizableGroup.schemeFunctor_obj R H).symm).hom.hom ≫
        (eqToHom (TauCeti.DiagonalizableGroup.schemeFunctor_obj R H)).hom.hom =
      (p ≫ (eqToHom (TauCeti.DiagonalizableGroup.schemeFunctor_obj R G)).hom.hom) ≫
        (TauCeti.DiagonalizableGroup.groupSchemeMap R f.unop).hom.hom := by
    have hcancel :
        (eqToHom (TauCeti.DiagonalizableGroup.schemeFunctor_obj R H).symm).hom.hom ≫
          (eqToHom (TauCeti.DiagonalizableGroup.schemeFunctor_obj R H)).hom.hom = 𝟙 _ := by
      have h' :
          eqToHom (TauCeti.DiagonalizableGroup.schemeFunctor_obj R H).symm ≫
            eqToHom (TauCeti.DiagonalizableGroup.schemeFunctor_obj R H) = 𝟙 _ := by
        simp
      exact congrArg (fun k ↦ k.hom.hom) h'
    calc
      p ≫ (eqToHom (TauCeti.DiagonalizableGroup.schemeFunctor_obj R G) ≫
            TauCeti.DiagonalizableGroup.groupSchemeMap R f.unop ≫
            eqToHom (TauCeti.DiagonalizableGroup.schemeFunctor_obj R H).symm).hom.hom ≫
          (eqToHom (TauCeti.DiagonalizableGroup.schemeFunctor_obj R H)).hom.hom =
          (p ≫ (eqToHom (TauCeti.DiagonalizableGroup.schemeFunctor_obj R G)).hom.hom) ≫
            (TauCeti.DiagonalizableGroup.groupSchemeMap R f.unop).hom.hom ≫
            ((eqToHom (TauCeti.DiagonalizableGroup.schemeFunctor_obj R H).symm).hom.hom ≫
              (eqToHom (TauCeti.DiagonalizableGroup.schemeFunctor_obj R H)).hom.hom) := by
        simp only [Category.assoc]
        rfl
      _ = _ := by
        rw [hcancel, Category.comp_id]
  rw [Category.assoc, hcomp, TauCeti.DiagonalizableGroup.schemePointsMulEquiv_groupSchemeMap]

/-- The inverse of `TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation` for `groupScheme R G`
agrees with `TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv`. -/
theorem mapMulEquivOfPresentation_symm_eq_groupSchemePointsMulEquiv {R A : Type u}
    [CommRing R] [CommRing A] [Algebra R A] (G : TauCeti.FGCommGrpCat.{u})
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (TauCeti.DiagonalizableGroup.groupScheme R G).X) :
    (TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation
        (TauCeti.DiagonalizableGroup.coordinateRing R G).obj A
        (TauCeti.DiagonalizableGroup.groupScheme_def R G)).symm p =
      TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := R) (A := A) G p := by
  let e := TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation
    (TauCeti.DiagonalizableGroup.coordinateRing R G).obj A
    (TauCeti.DiagonalizableGroup.groupScheme_def R G)
  have hleft :
      (e (TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := R) (A := A) G p)).left =
        p.left := by
    have h1 := TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation_apply_left
      (TauCeti.DiagonalizableGroup.coordinateRing R G).obj A
      (TauCeti.DiagonalizableGroup.groupScheme_def R G)
      (TauCeti.DiagonalizableGroup.groupScheme_X_left R G)
      (TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := R) (A := A) G p)
    have h2 := TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv_apply_left_comp
      (R := R) (A := A) G p
    rw [TauCeti.CommHopfAlgCat.mapMulEquiv_left] at h2
    change (TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation
      (TauCeti.DiagonalizableGroup.coordinateRing R G).obj A
      (TauCeti.DiagonalizableGroup.groupScheme_def R G)
      (TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := R) (A := A) G p)).left = p.left
    rw [h1, ← h2]
    change (p.left ≫ eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R G)) ≫
      eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R G).symm = p.left
    rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hep :
      e (TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := R) (A := A) G p) = p :=
    Over.OverMorphism.ext hleft
  simpa only [e, MulEquiv.symm_apply_apply] using congrArg e.symm hep.symm

private theorem hopfSpecComp_obj (R : Type u) [CommRing R] (G : (TauCeti.FGCommGrpCat.{u})ᵒᵖ) :
    ((TauCeti.DiagonalizableGroup.coordinateRingFunctor R).op ⋙
      (forget₂ (TauCeti.FiniteTypeCommHopfAlgCat.{u, u} R)
        (_root_.CommHopfAlgCat.{u} R)).op ⋙
      AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj G =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (Opposite.op (TauCeti.DiagonalizableGroup.coordinateRing R G.unop).obj) := by
  simp only [Functor.comp_obj, Functor.op_obj,
    TauCeti.DiagonalizableGroup.coordinateRingFunctor_obj]
  rfl

/-- `A`-valued points of `(schemeFunctor R).obj G` mapped along `schemeFunctorIsoHopfSpec`
and `mapMulEquivOfPresentation` into convolution algebra points `WithConv (R[G] →ₐ[R] A)`. -/
noncomputable def schemeFunctorIsoHopfSpecPointsMulEquiv (R A : Type u) [CommRing R]
    [CommRing A] [Algebra R A] (G : (TauCeti.FGCommGrpCat.{u})ᵒᵖ) :
    ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      ((TauCeti.DiagonalizableGroup.schemeFunctor R).obj G).X) ≃*
        WithConv (MonoidAlgebra R G.unop →ₐ[R] A) :=
  let iso :
      ((TauCeti.DiagonalizableGroup.schemeFunctor R).obj G).X ≅
        (((TauCeti.DiagonalizableGroup.coordinateRingFunctor R).op ⋙
          (forget₂ (TauCeti.FiniteTypeCommHopfAlgCat.{u, u} R)
            (_root_.CommHopfAlgCat.{u} R)).op ⋙
          AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj G).X :=
    (Grp.forget _).mapIso ((TauCeti.DiagonalizableGroup.schemeFunctorIsoHopfSpec R).app G)
  have : IsMonHom iso.hom := by
    dsimp only [iso]
    rw [Functor.mapIso_hom, Grp.forget_map]
    infer_instance
  (Hom.mulEquivCongrRight iso
    ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)))).trans
    (TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation
      (TauCeti.DiagonalizableGroup.coordinateRing R G.unop).obj A (hopfSpecComp_obj R G)).symm

/-- Compatibility of `TauCeti.DiagonalizableGroup.schemeFunctorIsoHopfSpec` with
`TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation` and value-algebra naturality: pulling back
along `Spec phi` agrees with `AlgHom.mapValue phi`. -/
theorem schemeFunctorIsoHopfSpec_points_compat {R A B : Type u} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] (G : (TauCeti.FGCommGrpCat.{u})ᵒᵖ)
    (phi : A →ₐ[R] B)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      ((TauCeti.DiagonalizableGroup.schemeFunctor R).obj G).X) :
    schemeFunctorIsoHopfSpecPointsMulEquiv R B G
        ((Spec.map (CommRingCat.ofHom phi.toRingHom)).asOver (Spec (CommRingCat.of R)) ≫ p) =
      AlgHom.mapValue (H := MonoidAlgebra R G.unop) phi
        (schemeFunctorIsoHopfSpecPointsMulEquiv R A G p) := by
  unfold schemeFunctorIsoHopfSpecPointsMulEquiv
  simp only [MulEquiv.trans_apply]
  change (TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation
      (TauCeti.DiagonalizableGroup.coordinateRing R G.unop).obj B (hopfSpecComp_obj R G)).symm
      (((Spec.map (CommRingCat.ofHom phi.toRingHom)).asOver (Spec (CommRingCat.of R)) ≫ p) ≫
        ((TauCeti.DiagonalizableGroup.schemeFunctorIsoHopfSpec R).hom.app G).hom.hom) =
    AlgHom.mapValue (H := MonoidAlgebra R G.unop) phi
      ((TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation
        (TauCeti.DiagonalizableGroup.coordinateRing R G.unop).obj A (hopfSpecComp_obj R G)).symm
        (p ≫ ((TauCeti.DiagonalizableGroup.schemeFunctorIsoHopfSpec R).hom.app G).hom.hom))
  rw [Category.assoc]
  exact TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation_mapValue
    (TauCeti.DiagonalizableGroup.coordinateRing R G.unop).obj phi (hopfSpecComp_obj R G)
    (p ≫ ((TauCeti.DiagonalizableGroup.schemeFunctorIsoHopfSpec R).hom.app G).hom.hom)

/-- `schemeFunctorPointsMulEquiv` factors through `TauCeti.DiagonalizableGroup.pointsMulEquiv`
and `TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation`. -/
theorem schemeFunctorPointsMulEquiv_eq_pointsMulEquiv {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (G : (TauCeti.FGCommGrpCat.{u})ᵒᵖ)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      ((TauCeti.DiagonalizableGroup.schemeFunctor R).obj G).X) :
    schemeFunctorPointsMulEquiv R A G p =
      TauCeti.DiagonalizableGroup.pointsMulEquiv
        ((TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation
          (TauCeti.DiagonalizableGroup.coordinateRing R G.unop).obj A
          (TauCeti.DiagonalizableGroup.groupScheme_def R G.unop)).symm
          (p ≫ (eqToHom (TauCeti.DiagonalizableGroup.schemeFunctor_obj R G)).hom.hom)) := by
  rw [mapMulEquivOfPresentation_symm_eq_groupSchemePointsMulEquiv,
    schemeFunctorPointsMulEquiv_apply,
    TauCeti.DiagonalizableGroup.schemePointsMulEquiv_eq_pointsMulEquiv_groupSchemePointsMulEquiv]

end SchemeFunctorPoints

section FunctorialCartierDuality

/-- The contravariant functor sending a finitely generated commutative group `G` to the
commutative group of `A`-valued scheme points of `D(G)` over `Spec R`. -/
@[expose]
noncomputable def schemePointsGroupFunctor (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] : (TauCeti.FGCommGrpCat.{u})ᵒᵖ ⥤ CommGrpCat.{u} where
  obj G := CommGrpCat.of
    ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (TauCeti.DiagonalizableGroup.groupScheme R G.unop).X)
  map {G H} f := CommGrpCat.ofHom
    { toFun := fun p ↦ p ≫ (TauCeti.DiagonalizableGroup.groupSchemeMap R f.unop).hom.hom
      map_one' := by
        apply (TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A) H.unop).injective
        rw [TauCeti.DiagonalizableGroup.schemePointsMulEquiv_groupSchemeMap, map_one, map_one]
        ext g
        rfl
      map_mul' := fun p q ↦ by
        apply (TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A) H.unop).injective
        rw [TauCeti.DiagonalizableGroup.schemePointsMulEquiv_groupSchemeMap, map_mul, map_mul,
          TauCeti.DiagonalizableGroup.schemePointsMulEquiv_groupSchemeMap,
          TauCeti.DiagonalizableGroup.schemePointsMulEquiv_groupSchemeMap]
        ext g
        rfl }
  map_id G := by
    apply CommGrpCat.hom_ext
    apply MonoidHom.ext
    intro p
    change p ≫ (TauCeti.DiagonalizableGroup.groupSchemeMap R (𝟙 G.unop)).hom.hom = p
    rw [TauCeti.DiagonalizableGroup.groupSchemeMap_id]
    simp
  map_comp f g := by
    apply CommGrpCat.hom_ext
    apply MonoidHom.ext
    intro p
    change p ≫ (TauCeti.DiagonalizableGroup.groupSchemeMap R (g.unop ≫ f.unop)).hom.hom =
      (p ≫ (TauCeti.DiagonalizableGroup.groupSchemeMap R f.unop).hom.hom) ≫
        (TauCeti.DiagonalizableGroup.groupSchemeMap R g.unop).hom.hom
    rw [TauCeti.DiagonalizableGroup.groupSchemeMap_comp]
    rw [Category.assoc]
    rfl

/-- Object evaluation of `schemePointsGroupFunctor`. -/
@[simp]
theorem schemePointsGroupFunctor_obj (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    (G : (TauCeti.FGCommGrpCat.{u})ᵒᵖ) :
    (schemePointsGroupFunctor R A).obj G =
      CommGrpCat.of ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
        (TauCeti.DiagonalizableGroup.groupScheme R G.unop).X) := by
  rfl

/-- Morphism evaluation of `schemePointsGroupFunctor`. -/
@[simp]
theorem schemePointsGroupFunctor_map_apply (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] {G H : (TauCeti.FGCommGrpCat.{u})ᵒᵖ} (f : G ⟶ H)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (TauCeti.DiagonalizableGroup.groupScheme R G.unop).X) :
    (schemePointsGroupFunctor R A).map f p =
      p ≫ (TauCeti.DiagonalizableGroup.groupSchemeMap R f.unop).hom.hom := by
  rfl

/-- The contravariant character-dual functor sending a finitely generated commutative group `G`
to the commutative group `G →* Aˣ`. -/
@[expose]
def charDualGroupFunctor (A : Type u) [CommRing A] :
    (TauCeti.FGCommGrpCat.{u})ᵒᵖ ⥤ CommGrpCat.{u} where
  obj G := CommGrpCat.of (G.unop →* Aˣ)
  map f := CommGrpCat.ofHom
    { toFun := fun chi ↦ chi.comp f.unop.hom.hom
      map_one' := by ext g; rfl
      map_mul' := fun _ _ ↦ by ext g; rfl }
  map_id G := by
    ext chi g
    rfl
  map_comp f g := by
    ext chi x
    rfl

/-- Object evaluation of `charDualGroupFunctor`. -/
@[simp]
theorem charDualGroupFunctor_obj (A : Type u) [CommRing A]
    (G : (TauCeti.FGCommGrpCat.{u})ᵒᵖ) :
    (charDualGroupFunctor A).obj G = CommGrpCat.of (G.unop →* Aˣ) := by
  rfl

/-- Morphism evaluation of `charDualGroupFunctor`. -/
@[simp]
theorem charDualGroupFunctor_map_apply (A : Type u) [CommRing A]
    {G H : (TauCeti.FGCommGrpCat.{u})ᵒᵖ} (f : G ⟶ H) (chi : G.unop →* Aˣ) :
    (charDualGroupFunctor A).map f chi = chi.comp f.unop.hom.hom := by
  rfl

/-- Natural isomorphism between `schemePointsGroupFunctor R A` and `charDualGroupFunctor A`,
witnessing contravariant Cartier duality on `A`-valued points. -/
noncomputable def schemePointsCharDualGroupNatIso (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] :
    schemePointsGroupFunctor R A ≅ charDualGroupFunctor A :=
  NatIso.ofComponents
    (fun G ↦ (TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A)
      G.unop).toCommGrpIso)
    (fun {G H} f ↦ by
      apply CommGrpCat.hom_ext
      apply MonoidHom.ext
      intro p
      exact TauCeti.DiagonalizableGroup.schemePointsMulEquiv_groupSchemeMap
        (R := R) (A := A) f.unop p)

/-- Forward component evaluation of `schemePointsCharDualGroupNatIso`. -/
@[simp]
theorem schemePointsCharDualGroupNatIso_hom_app_apply (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] (G : (TauCeti.FGCommGrpCat.{u})ᵒᵖ)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (TauCeti.DiagonalizableGroup.groupScheme R G.unop).X) :
    (schemePointsCharDualGroupNatIso R A).hom.app G p =
      TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A) G.unop p := by
  rfl

/-- Inverse component evaluation of `schemePointsCharDualGroupNatIso`. -/
@[simp]
theorem schemePointsCharDualGroupNatIso_inv_app_apply (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] (G : (TauCeti.FGCommGrpCat.{u})ᵒᵖ) (chi : G.unop →* Aˣ) :
    (schemePointsCharDualGroupNatIso R A).inv.app G chi =
      (TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A) G.unop).symm chi := by
  rfl

/-- For a fixed finitely generated commutative group `G`, the covariant functor of points
sending a commutative `R`-algebra `A` to `D(G)(A)`. -/
@[expose]
noncomputable def schemePointsAlgFunctor (R : Type u) [CommRing R]
    (G : TauCeti.FGCommGrpCat.{u}) : CommAlgCat.{u} R ⥤ CommGrpCat.{u} where
  obj A := CommGrpCat.of
    ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (TauCeti.DiagonalizableGroup.groupScheme R G).X)
  map {A B} phi := CommGrpCat.ofHom
    { toFun := fun p ↦
        (Spec.map (CommRingCat.ofHom phi.hom.toRingHom)).asOver (Spec (CommRingCat.of R)) ≫ p
      map_one' := by
        apply (TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := B) G).injective
        rw [TauCeti.DiagonalizableGroup.schemePointsMulEquiv_mapValue, map_one, map_one]
        ext g
        simp
      map_mul' := fun p q ↦ by
        apply (TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := B) G).injective
        rw [TauCeti.DiagonalizableGroup.schemePointsMulEquiv_mapValue, map_mul, map_mul,
          TauCeti.DiagonalizableGroup.schemePointsMulEquiv_mapValue,
          TauCeti.DiagonalizableGroup.schemePointsMulEquiv_mapValue]
        ext g
        simp }
  map_id A := by
    apply CommGrpCat.hom_ext
    apply MonoidHom.ext
    intro p
    apply (TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A) G).injective
    change TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A) G
      ((Spec.map (CommRingCat.ofHom (𝟙 A : A ⟶ A).hom.toRingHom)).asOver
        (Spec (CommRingCat.of R)) ≫ p) =
      TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A) G p
    rw [TauCeti.DiagonalizableGroup.schemePointsMulEquiv_mapValue]
    ext g
    rfl
  map_comp {A B C} phi psi := by
    apply CommGrpCat.hom_ext
    apply MonoidHom.ext
    intro p
    apply (TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := C) G).injective
    change TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := C) G
      ((Spec.map (CommRingCat.ofHom (phi ≫ psi).hom.toRingHom)).asOver
        (Spec (CommRingCat.of R)) ≫ p) =
      TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := C) G
        ((Spec.map (CommRingCat.ofHom psi.hom.toRingHom)).asOver
          (Spec (CommRingCat.of R)) ≫
        (Spec.map (CommRingCat.ofHom phi.hom.toRingHom)).asOver
          (Spec (CommRingCat.of R)) ≫ p)
    rw [TauCeti.DiagonalizableGroup.schemePointsMulEquiv_mapValue,
      TauCeti.DiagonalizableGroup.schemePointsMulEquiv_mapValue,
      TauCeti.DiagonalizableGroup.schemePointsMulEquiv_mapValue]
    ext g
    rfl

/-- Object evaluation of `schemePointsAlgFunctor`. -/
@[simp]
theorem schemePointsAlgFunctor_obj (R : Type u) [CommRing R] (G : TauCeti.FGCommGrpCat.{u})
    (A : CommAlgCat.{u} R) :
    (schemePointsAlgFunctor R G).obj A =
      CommGrpCat.of ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
        (TauCeti.DiagonalizableGroup.groupScheme R G).X) := by
  rfl

/-- Morphism evaluation of `schemePointsAlgFunctor`. -/
@[simp]
theorem schemePointsAlgFunctor_map_apply (R : Type u) [CommRing R]
    (G : TauCeti.FGCommGrpCat.{u}) {A B : CommAlgCat.{u} R} (phi : A ⟶ B)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (TauCeti.DiagonalizableGroup.groupScheme R G).X) :
    (schemePointsAlgFunctor R G).map phi p =
      (Spec.map (CommRingCat.ofHom phi.hom.toRingHom)).asOver (Spec (CommRingCat.of R)) ≫ p := by
  rfl

/-- For a fixed finitely generated commutative group `G`, the covariant character-dual functor
sending a commutative `R`-algebra `A` to `G →* Aˣ`. -/
@[expose]
def charDualAlgFunctor (R : Type u) [CommRing R] (G : TauCeti.FGCommGrpCat.{u}) :
    CommAlgCat.{u} R ⥤ CommGrpCat.{u} where
  obj A := CommGrpCat.of (G →* Aˣ)
  map phi := CommGrpCat.ofHom
    { toFun := fun chi ↦ (Units.map phi.hom.toMonoidHom).comp chi
      map_one' := by ext g; simp
      map_mul' := fun _ _ ↦ by ext g; simp }
  map_id A := by
    ext chi g
    rfl
  map_comp phi psi := by
    ext chi g
    rfl

/-- Object evaluation of `charDualAlgFunctor`. -/
@[simp]
theorem charDualAlgFunctor_obj (R : Type u) [CommRing R] (G : TauCeti.FGCommGrpCat.{u})
    (A : CommAlgCat.{u} R) :
    (charDualAlgFunctor R G).obj A = CommGrpCat.of (G →* Aˣ) := by
  rfl

/-- Morphism evaluation of `charDualAlgFunctor`. -/
@[simp]
theorem charDualAlgFunctor_map_apply (R : Type u) [CommRing R]
    (G : TauCeti.FGCommGrpCat.{u}) {A B : CommAlgCat.{u} R} (phi : A ⟶ B) (chi : G →* Aˣ) :
    (charDualAlgFunctor R G).map phi chi = (Units.map phi.hom.toMonoidHom).comp chi := by
  rfl

/-- Natural isomorphism between `schemePointsAlgFunctor R G` and `charDualAlgFunctor R G` in the
test `R`-algebra variable. -/
noncomputable def schemePointsAlgNatIso (R : Type u) [CommRing R]
    (G : TauCeti.FGCommGrpCat.{u}) :
    schemePointsAlgFunctor R G ≅ charDualAlgFunctor R G :=
  NatIso.ofComponents
    (fun A ↦ (TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A)
      G).toCommGrpIso)
    (fun {A B} phi ↦ by
      ext p
      exact TauCeti.DiagonalizableGroup.schemePointsMulEquiv_mapValue
        (R := R) (A := A) (B := B) G phi.hom p)

/-- Forward component evaluation of `schemePointsAlgNatIso`. -/
@[simp]
theorem schemePointsAlgNatIso_hom_app_apply (R : Type u) [CommRing R]
    (G : TauCeti.FGCommGrpCat.{u}) (A : CommAlgCat.{u} R)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (TauCeti.DiagonalizableGroup.groupScheme R G).X) :
    (schemePointsAlgNatIso R G).hom.app A p =
      TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A) G p := by
  rfl

/-- Inverse component evaluation of `schemePointsAlgNatIso`. -/
@[simp]
theorem schemePointsAlgNatIso_inv_app_apply (R : Type u) [CommRing R]
    (G : TauCeti.FGCommGrpCat.{u}) (A : CommAlgCat.{u} R) (chi : G →* Aˣ) :
    (schemePointsAlgNatIso R G).inv.app A chi =
      (TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A) G).symm chi := by
  rfl

/-- Simultaneous bifunctorial naturality square of `schemePointsMulEquiv` in both a character
group homomorphism `f : G ⟶ H` and an `R`-algebra homomorphism `phi : A →ₐ[R] B`. -/
theorem schemePointsMulEquiv_charDual_naturality {R A B : Type u} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] {G H : TauCeti.FGCommGrpCat.{u}} (f : G ⟶ H)
    (phi : A →ₐ[R] B)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (TauCeti.DiagonalizableGroup.groupScheme R H).X) :
    TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := B) G
        ((Spec.map (CommRingCat.ofHom phi.toRingHom)).asOver (Spec (CommRingCat.of R)) ≫ p ≫
          (TauCeti.DiagonalizableGroup.groupSchemeMap R f).hom.hom) =
      ((Units.map phi.toMonoidHom).comp
        (TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A) H p)).comp
        f.hom.hom := by
  rw [← Category.assoc, TauCeti.DiagonalizableGroup.schemePointsMulEquiv_groupSchemeMap,
    TauCeti.DiagonalizableGroup.schemePointsMulEquiv_mapValue]

/-- Specialization of `schemePointsMulEquiv_charDual_naturality` to base `R`-points pushed
forward along `Algebra.ofId R B`. -/
theorem schemePointsMulEquiv_charDual_naturality_base {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] {G H : TauCeti.FGCommGrpCat.{u}} (f : G ⟶ H)
    (p : (Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of R)) ⟶
      (TauCeti.DiagonalizableGroup.groupScheme R H).X) :
    TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := B) G
        ((Spec.map (CommRingCat.ofHom (Algebra.ofId R B).toRingHom)).asOver
          (Spec (CommRingCat.of R)) ≫ p ≫
          (TauCeti.DiagonalizableGroup.groupSchemeMap R f).hom.hom) =
      ((Units.map (Algebra.ofId R B).toMonoidHom).comp
        (TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := R) H p)).comp
        f.hom.hom :=
  schemePointsMulEquiv_charDual_naturality (R := R) (A := R) (B := B) f (Algebra.ofId R B) p

/-- Over a base ring with connected prime spectrum, Cartier duality identifies group-scheme
morphisms `D(H) ⟶ D(G)` bijectively with character-group homomorphisms `G ⟶ H`. -/
noncomputable def cartierCharacterOfSchemeHom (R : Type u) [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] {G H : TauCeti.FGCommGrpCat.{u}} :
    (TauCeti.DiagonalizableGroup.groupScheme R H ⟶
      TauCeti.DiagonalizableGroup.groupScheme R G) ≃ (G ⟶ H) where
  toFun Phi :=
    ((TauCeti.DiagonalizableGroup.fullyFaithfulSchemeFunctor R).preimage
      (eqToHom (TauCeti.DiagonalizableGroup.schemeFunctor_obj R (Opposite.op H)) ≫ Phi ≫
        eqToHom (TauCeti.DiagonalizableGroup.schemeFunctor_obj R (Opposite.op G)).symm)).unop
  invFun f := TauCeti.DiagonalizableGroup.groupSchemeMap R f
  left_inv Phi := by
    have hmap := (TauCeti.DiagonalizableGroup.fullyFaithfulSchemeFunctor R).map_preimage
      (eqToHom (TauCeti.DiagonalizableGroup.schemeFunctor_obj R (Opposite.op H)) ≫ Phi ≫
        eqToHom (TauCeti.DiagonalizableGroup.schemeFunctor_obj R (Opposite.op G)).symm)
    rw [TauCeti.DiagonalizableGroup.schemeFunctor_map] at hmap
    have h1 := (cancel_epi
      (eqToHom (TauCeti.DiagonalizableGroup.schemeFunctor_obj R (Opposite.op H)))).mp
      (by simpa only [Category.assoc] using hmap)
    exact (cancel_mono
      (eqToHom (TauCeti.DiagonalizableGroup.schemeFunctor_obj R (Opposite.op G)).symm)).mp h1
  right_inv f := by
    dsimp only
    have hmap :
        eqToHom (TauCeti.DiagonalizableGroup.schemeFunctor_obj R (Opposite.op H)) ≫
          TauCeti.DiagonalizableGroup.groupSchemeMap R f ≫
          eqToHom (TauCeti.DiagonalizableGroup.schemeFunctor_obj R (Opposite.op G)).symm =
        (TauCeti.DiagonalizableGroup.schemeFunctor R).map f.op := by
      rw [TauCeti.DiagonalizableGroup.schemeFunctor_map]
      rfl
    rw [hmap, (TauCeti.DiagonalizableGroup.fullyFaithfulSchemeFunctor R).preimage_map]
    rfl

/-- Definitional formula for `cartierCharacterOfSchemeHom` via `fullyFaithfulSchemeFunctor`. -/
theorem cartierCharacterOfSchemeHom_def (R : Type u) [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] {G H : TauCeti.FGCommGrpCat.{u}}
    (Phi : TauCeti.DiagonalizableGroup.groupScheme R H ⟶
      TauCeti.DiagonalizableGroup.groupScheme R G) :
    cartierCharacterOfSchemeHom R Phi =
      ((TauCeti.DiagonalizableGroup.fullyFaithfulSchemeFunctor R).preimage
        (eqToHom (TauCeti.DiagonalizableGroup.schemeFunctor_obj R (Opposite.op H)) ≫ Phi ≫
          eqToHom (TauCeti.DiagonalizableGroup.schemeFunctor_obj R
            (Opposite.op G)).symm)).unop := by
  rfl

/-- The inverse of `cartierCharacterOfSchemeHom` is `groupSchemeMap R`. -/
@[simp]
theorem cartierCharacterOfSchemeHom_symm_apply (R : Type u) [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] {G H : TauCeti.FGCommGrpCat.{u}} (f : G ⟶ H) :
    (cartierCharacterOfSchemeHom R).symm f = TauCeti.DiagonalizableGroup.groupSchemeMap R f := by
  rfl

/-- Applying `cartierCharacterOfSchemeHom` to `groupSchemeMap R f` recovers `f`. -/
@[simp]
theorem cartierCharacterOfSchemeHom_groupSchemeMap (R : Type u) [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] {G H : TauCeti.FGCommGrpCat.{u}} (f : G ⟶ H) :
    cartierCharacterOfSchemeHom R (TauCeti.DiagonalizableGroup.groupSchemeMap R f) = f :=
  (cartierCharacterOfSchemeHom R).right_inv f

/-- Applying `groupSchemeMap R` to `cartierCharacterOfSchemeHom R Phi` recovers `Phi`. -/
@[simp]
theorem groupSchemeMap_cartierCharacterOfSchemeHom (R : Type u) [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] {G H : TauCeti.FGCommGrpCat.{u}}
    (Phi : TauCeti.DiagonalizableGroup.groupScheme R H ⟶
      TauCeti.DiagonalizableGroup.groupScheme R G) :
    TauCeti.DiagonalizableGroup.groupSchemeMap R (cartierCharacterOfSchemeHom R Phi) = Phi :=
  (cartierCharacterOfSchemeHom R).left_inv Phi

/-- Over a connected base, any group-scheme morphism `Phi : D(H) ⟶ D(G)` acts on `A`-valued
points by precomposition with `cartierCharacterOfSchemeHom R Phi`. -/
theorem schemePointsMulEquiv_schemeHom {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [ConnectedSpace (PrimeSpectrum R)] {G H : TauCeti.FGCommGrpCat.{u}}
    (Phi : TauCeti.DiagonalizableGroup.groupScheme R H ⟶
      TauCeti.DiagonalizableGroup.groupScheme R G)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (TauCeti.DiagonalizableGroup.groupScheme R H).X) :
    TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A) G (p ≫ Phi.hom.hom) =
      (TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A) H p).comp
        (cartierCharacterOfSchemeHom R Phi).hom.hom := by
  have hPhi := groupSchemeMap_cartierCharacterOfSchemeHom R Phi
  conv_lhs => rw [← hPhi]
  exact TauCeti.DiagonalizableGroup.schemePointsMulEquiv_groupSchemeMap
    (R := R) (A := A) (cartierCharacterOfSchemeHom R Phi) p

end FunctorialCartierDuality

section MultiplicativeGroupScheme

/-- Multiplicative equivalence identifying `A`-valued points of the multiplicative group scheme
`𝔾ₘ` over `Spec R` with the unit group `Aˣ`. -/
@[nolint defsWithUnderscore]
noncomputable def multiplicativeGroupScheme_pointsUnits_equiv (R A : Type u) [CommRing R]
    [CommRing A] [Algebra R A] :
    ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme R).X) ≃* Aˣ :=
  TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv (R := R) (A := A)

/-- Definitional equality between `multiplicativeGroupScheme_pointsUnits_equiv` and
`TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv`. -/
theorem multiplicativeGroupScheme_pointsUnits_equiv_def (R A : Type u) [CommRing R]
    [CommRing A] [Algebra R A] :
    multiplicativeGroupScheme_pointsUnits_equiv R A =
      TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv (R := R) (A := A) := by
  rfl

/-- On an `A`-valued point `p` of `𝔾ₘ`, `multiplicativeGroupScheme_pointsUnits_equiv` evaluates
the corresponding character at `ULift.up (Multiplicative.ofAdd 1)`. -/
@[simp]
theorem multiplicativeGroupScheme_pointsUnits_equiv_apply (R A : Type u) [CommRing R]
    [CommRing A] [Algebra R A]
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme R).X) :
    multiplicativeGroupScheme_pointsUnits_equiv R A p =
      TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A)
        TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup p
        (ULift.up (Multiplicative.ofAdd 1)) :=
  TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv_apply
    (R := R) (A := A) p

/-- The inverse of `multiplicativeGroupScheme_pointsUnits_equiv` sends a unit `u : Aˣ` to the
scheme morphism induced by `TauCeti.DiagonalizableGroup.point` on the integer-power character. -/
theorem multiplicativeGroupScheme_pointsUnits_equiv_symm_apply (R A : Type u) [CommRing R]
    [CommRing A] [Algebra R A] (u : Aˣ) :
    (multiplicativeGroupScheme_pointsUnits_equiv R A).symm u =
      (TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := R) (A := A)
        TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup).symm
        (toConv (TauCeti.DiagonalizableGroup.point (R := R)
          (TauCeti.DiagonalizableGroup.uliftZPowersMulEquiv Aˣ u))) := by
  apply (multiplicativeGroupScheme_pointsUnits_equiv R A).injective
  rw [MulEquiv.apply_symm_apply, multiplicativeGroupScheme_pointsUnits_equiv_apply,
    TauCeti.DiagonalizableGroup.schemePointsMulEquiv_eq_pointsMulEquiv_groupSchemePointsMulEquiv,
    MulEquiv.apply_symm_apply, TauCeti.DiagonalizableGroup.pointsMulEquiv_apply,
    WithConv.ofConv_toConv, TauCeti.DiagonalizableGroup.charOfPoint_point,
    TauCeti.DiagonalizableGroup.uliftZPowersMulEquiv_apply, toAdd_ofAdd, zpow_one]

/-- Expressing `multiplicativeGroupScheme_pointsUnits_equiv` directly through
`TauCeti.DiagonalizableGroup.charOfPoint`. -/
theorem multiplicativeGroupScheme_pointsUnits_equiv_eq_charOfPoint (R A : Type u) [CommRing R]
    [CommRing A] [Algebra R A]
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme R).X) :
    multiplicativeGroupScheme_pointsUnits_equiv R A p =
      TauCeti.DiagonalizableGroup.charOfPoint
        (TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := R) (A := A)
          TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup p).ofConv
        (ULift.up (Multiplicative.ofAdd 1)) := by
  rw [multiplicativeGroupScheme_pointsUnits_equiv_apply,
    TauCeti.DiagonalizableGroup.schemePointsMulEquiv_eq_pointsMulEquiv_groupSchemePointsMulEquiv,
    TauCeti.DiagonalizableGroup.pointsMulEquiv_apply]

/-- Expressing `multiplicativeGroupScheme_pointsUnits_equiv` directly through
`TauCeti.laurentEvalEquiv.symm` on the pulled-back Laurent-polynomial algebra map. -/
theorem multiplicativeGroupScheme_pointsUnits_equiv_eq_laurentEvalEquiv_symm
    (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme R).X) :
    multiplicativeGroupScheme_pointsUnits_equiv R A p =
      TauCeti.laurentEvalEquiv.symm
        (((TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := R) (A := A)
            TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup p).ofConv.comp
          (MonoidAlgebra.mapDomainAlgHom R R
            (MulEquiv.ulift.symm : Multiplicative ℤ ≃*
              ULift.{u} (Multiplicative ℤ)).toMonoidHom)).comp
          (AddMonoidAlgebra.toMultiplicativeAlgEquiv (R := R) R ℤ).toAlgHom) := by
  rw [← TauCeti.DiagonalizableGroup.charOfPoint_ofAdd_one]
  apply Units.ext
  rw [multiplicativeGroupScheme_pointsUnits_equiv_eq_charOfPoint,
    TauCeti.DiagonalizableGroup.charOfPoint_apply_coe,
    TauCeti.DiagonalizableGroup.charOfPoint_apply_coe]
  simp only [AlgHom.comp_apply, MonoidAlgebra.mapDomainAlgHom_apply,
    MonoidAlgebra.mapDomain_single]
  rfl

/-- Naturality of `multiplicativeGroupScheme_pointsUnits_equiv` with respect to an
`R`-algebra homomorphism `phi : A →ₐ[R] B`. -/
theorem multiplicativeGroupScheme_pointsUnits_equiv_mapValue {R A B : Type u} [CommRing R]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (phi : A →ₐ[R] B)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme R).X) :
    multiplicativeGroupScheme_pointsUnits_equiv R B
        ((Spec.map (CommRingCat.ofHom phi.toRingHom)).asOver (Spec (CommRingCat.of R)) ≫ p) =
      Units.map phi.toMonoidHom (multiplicativeGroupScheme_pointsUnits_equiv R A p) :=
  TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv_mapValue
    (R := R) (A := A) (B := B) phi p

/-- Compatibility of `multiplicativeGroupScheme_pointsUnits_equiv` with
`TauCeti.DiagonalizableGroup.characterGroupSchemeMap`. -/
@[simp high]
theorem multiplicativeGroupScheme_pointsUnits_equiv_characterGroupSchemeMap {R A : Type u}
    [CommRing R] [CommRing A] [Algebra R A] (G : TauCeti.FGCommGrpCat.{u}) (g : G)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (TauCeti.DiagonalizableGroup.groupScheme R G).X) :
    multiplicativeGroupScheme_pointsUnits_equiv R A
        (p ≫ (TauCeti.DiagonalizableGroup.characterGroupSchemeMap (R := R) G g).hom.hom) =
      TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A) G p g :=
  TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv_characterGroupSchemeMap
    (R := R) (A := A) G g p

/-- Compatibility of `multiplicativeGroupScheme_pointsUnits_equiv` with
`TauCeti.DiagonalizableGroup.cocharacterGroupSchemeMap`. -/
theorem schemePointsMulEquiv_cocharacterGroupSchemeMap_eq_pointsUnits {R A : Type u}
    [CommRing R] [CommRing A] [Algebra R A] (G : TauCeti.FGCommGrpCat.{u})
    (psi : G →* Multiplicative ℤ)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme R).X) (g : G) :
    TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A) G
        (p ≫ (TauCeti.DiagonalizableGroup.cocharacterGroupSchemeMap (R := R) G psi).hom.hom) g =
      multiplicativeGroupScheme_pointsUnits_equiv R A p ^ (psi g).toAdd :=
  TauCeti.DiagonalizableGroup.schemePointsMulEquiv_cocharacterGroupSchemeMap
    (R := R) (A := A) G psi p g

/-- Compatibility of `multiplicativeGroupScheme_pointsUnits_equiv` with
`TauCeti.DiagonalizableGroup.powEndGroupSchemeMap`. -/
@[simp high]
theorem multiplicativeGroupScheme_pointsUnits_equiv_powEndGroupSchemeMap {R A : Type u}
    [CommRing R] [CommRing A] [Algebra R A] (n : ℤ)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme R).X) :
    multiplicativeGroupScheme_pointsUnits_equiv R A
        (p ≫ (TauCeti.DiagonalizableGroup.powEndGroupSchemeMap (R := R) n).hom.hom) =
      multiplicativeGroupScheme_pointsUnits_equiv R A p ^ n :=
  TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv_powEndGroupSchemeMap
    (R := R) (A := A) n p

end MultiplicativeGroupScheme

section CyclicRootsOfUnityGroupScheme

/-- The finitely generated cyclic character group `ULift (Multiplicative (ZMod n))` defining the
`n`-th roots-of-unity group scheme `μₙ`. -/
noncomputable def muCharacterGroup (n : ℕ) : TauCeti.FGCommGrpCat.{u} :=
  TauCeti.RootsOfUnityGroup.characterGroup.{u} n

/-- Multiplicative identification between the underlying group of `muCharacterGroup n` and
`ULift (Multiplicative (ZMod n))`. -/
noncomputable def muCharacterGroupEquiv (n : ℕ) :
    (muCharacterGroup.{u} n : Type u) ≃* ULift.{u} (Multiplicative (ZMod n)) :=
  MulEquiv.refl _

/-- Every element of `muCharacterGroup n` is `n`-torsion. -/
theorem muCharacterGroup_pow_eq_one (n : ℕ) (x : muCharacterGroup.{u} n) : x ^ n = 1 := by
  apply (muCharacterGroupEquiv.{u} n).injective
  rw [map_pow, map_one]
  rcases muCharacterGroupEquiv.{u} n x with ⟨y⟩
  apply ULift.ext
  change y ^ n = 1
  rw [← ofAdd_toAdd y, ← ofAdd_nsmul, nsmul_eq_mul]
  simp

/-- The diagonalizable roots-of-unity group scheme `μₙ = D(ℤ/nℤ)` over `Spec R`. -/
noncomputable abbrev muGroupScheme (R : Type u) [CommRing R] (n : ℕ) :
    Grp (Over (Spec (CommRingCat.of R))) :=
  TauCeti.DiagonalizableGroup.groupScheme R (muCharacterGroup.{u} n)

/-- Definitional identity `muGroupScheme R n = groupScheme R (muCharacterGroup n)`. -/
theorem muGroupScheme_def (R : Type u) [CommRing R] (n : ℕ) :
    muGroupScheme R n = TauCeti.DiagonalizableGroup.groupScheme R (muCharacterGroup.{u} n) := by
  rfl

/-- The quotient homomorphism from the character group of `𝔾ₘ` onto `muCharacterGroup n`. -/
noncomputable def muInclusionHom (n : ℕ) :
    TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup.{u} ⟶ muCharacterGroup.{u} n :=
  TauCeti.RootsOfUnityGroup.characterQuotient.{u} n

/-- Evaluation of `muInclusionHom n` on lifted integer characters. -/
@[simp]
theorem muInclusionHom_apply_ofAdd (n : ℕ) (k : ℤ) :
    muCharacterGroupEquiv.{u} n
        ((muInclusionHom.{u} n).hom.hom (ULift.up (Multiplicative.ofAdd k))) =
      ULift.up (Multiplicative.ofAdd (k : ZMod n)) := by
  unfold muCharacterGroupEquiv muInclusionHom muCharacterGroup
  rw [MulEquiv.refl_apply, TauCeti.RootsOfUnityGroup.characterQuotient_apply_up,
    TauCeti.RootsOfUnityGroup.toMultiplicativeZMod_ofAdd]

/-- The character quotient `muInclusionHom n` is surjective for every `n`. -/
theorem muInclusionHom_surjective (n : ℕ) :
    Function.Surjective (muInclusionHom.{u} n).hom.hom :=
  TauCeti.RootsOfUnityGroup.characterQuotient_surjective.{u} n

/-- The canonical closed immersion `μₙ ⟶ 𝔾ₘ` induced contravariantly by `muInclusionHom n`. -/
noncomputable def muClosedImmersionMap (R : Type u) [CommRing R] (n : ℕ) :
    muGroupScheme R n ⟶ TauCeti.DiagonalizableGroup.multiplicativeGroupScheme R :=
  TauCeti.DiagonalizableGroup.groupSchemeMap R (muInclusionHom.{u} n)

/-- Definitional identity for `muClosedImmersionMap`. -/
theorem muClosedImmersionMap_def (R : Type u) [CommRing R] (n : ℕ) :
    muClosedImmersionMap R n =
      TauCeti.DiagonalizableGroup.groupSchemeMap R (muInclusionHom.{u} n) := by
  rfl

/-- The canonical morphism `μₙ ⟶ 𝔾ₘ` is a closed immersion of schemes. -/
instance isClosedImmersion_muClosedImmersionMap (R : Type u) [CommRing R] (n : ℕ) :
    IsClosedImmersion (muClosedImmersionMap R n).hom.hom.left := by
  unfold muClosedImmersionMap muInclusionHom muCharacterGroup
  rw [← TauCeti.RootsOfUnityGroup.inclusionGroupSchemeMap_def]
  exact TauCeti.RootsOfUnityGroup.isClosedImmersion_inclusionGroupSchemeMap (R := R) n

/-- Multiplicative equivalence identifying `A`-valued scheme points of `μₙ` over `Spec R` with
Mathlib's canonical subgroup `rootsOfUnity n A`. -/
noncomputable def muGroupSchemePointsEquiv (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] (n : ℕ) :
    ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (muGroupScheme R n).X) ≃* rootsOfUnity n A :=
  TauCeti.RootsOfUnityGroup.schemePointsMulEquiv (R := R) (A := A) n

/-- Evaluating `muGroupSchemePointsEquiv` on a point gives its character value at the standard
cyclic generator of `muCharacterGroup n`. -/
theorem muGroupSchemePointsEquiv_apply_val (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] (n : ℕ)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (muGroupScheme R n).X) :
    (muGroupSchemePointsEquiv R A n p : Aˣ) =
      TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A)
        (muCharacterGroup.{u} n) p
        ((muCharacterGroupEquiv.{u} n).symm (ULift.up (Multiplicative.ofAdd 1))) := by
  apply Units.ext
  have h1 := TauCeti.RootsOfUnityGroup.schemePointsMulEquiv_apply_coe (R := R) (A := A) n p
  have h2 := TauCeti.DiagonalizableGroup.schemePointsMulEquiv_apply_coe (R := R) (A := A)
    (muCharacterGroup.{u} n) p
    ((muCharacterGroupEquiv.{u} n).symm (ULift.up (Multiplicative.ofAdd 1)))
  exact h1.trans h2.symm

/-- Naturality of `muGroupSchemePointsEquiv` with respect to an `R`-algebra homomorphism
`phi : A →ₐ[R] B`. -/
theorem muGroupSchemePointsEquiv_mapValue {R A B : Type u} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] (n : ℕ) (phi : A →ₐ[R] B)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (muGroupScheme R n).X) :
    muGroupSchemePointsEquiv R B n
        ((Spec.map (CommRingCat.ofHom phi.toRingHom)).asOver (Spec (CommRingCat.of R)) ≫ p) =
      restrictRootsOfUnity phi.toMonoidHom n (muGroupSchemePointsEquiv R A n p) :=
  TauCeti.RootsOfUnityGroup.schemePointsMulEquiv_mapValue (R := R) (A := A) (B := B) n phi p

/-- Pushing a point of `μₙ` into `𝔾ₘ` along `muClosedImmersionMap R n` yields the underlying
unit of its `n`-th root of unity. -/
@[simp high]
theorem multiplicativeGroupScheme_pointsUnits_equiv_muClosedImmersionMap {R A : Type u}
    [CommRing R] [CommRing A] [Algebra R A] (n : ℕ)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (muGroupScheme R n).X) :
    multiplicativeGroupScheme_pointsUnits_equiv R A
        (p ≫ (muClosedImmersionMap R n).hom.hom) =
      (muGroupSchemePointsEquiv R A n p : Aˣ) := by
  unfold multiplicativeGroupScheme_pointsUnits_equiv muClosedImmersionMap muInclusionHom
    muGroupSchemePointsEquiv muCharacterGroup
  rw [← TauCeti.RootsOfUnityGroup.inclusionGroupSchemeMap_def]
  exact TauCeti.RootsOfUnityGroup.multiplicativeGroupSchemePointsMulEquiv_inclusionGroupSchemeMap
    (R := R) (A := A) n p

/-- The `n`-th power endomorphism of `𝔾ₘ` kills the image of every `A`-valued point of `μₙ`. -/
theorem multiplicativeGroupScheme_pointsUnits_equiv_muClosedImmersionMap_powEnd {R A : Type u}
    [CommRing R] [CommRing A] [Algebra R A] (n : ℕ)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (muGroupScheme R n).X) :
    multiplicativeGroupScheme_pointsUnits_equiv R A
        (p ≫ (muClosedImmersionMap R n ≫
          TauCeti.DiagonalizableGroup.powEndGroupSchemeMap (R := R) (n : ℤ)).hom.hom) = 1 := by
  have h1 :
      p ≫ (muClosedImmersionMap R n ≫
          TauCeti.DiagonalizableGroup.powEndGroupSchemeMap (R := R) (n : ℤ)).hom.hom =
        (p ≫ (muClosedImmersionMap R n).hom.hom) ≫
          (TauCeti.DiagonalizableGroup.powEndGroupSchemeMap (R := R) (n : ℤ)).hom.hom := by
    rw [Category.assoc]
    rfl
  rw [h1, multiplicativeGroupScheme_pointsUnits_equiv_powEndGroupSchemeMap,
    multiplicativeGroupScheme_pointsUnits_equiv_muClosedImmersionMap, zpow_natCast]
  exact (mem_rootsOfUnity n _).mp (muGroupSchemePointsEquiv R A n p).property

/-- On coordinate-algebra points, `powEnd n` kills the image of `μₙ → 𝔾ₘ` induced by the
canonical quotient `Multiplicative ℤ →* Multiplicative (ZMod n)`. -/
theorem powEnd_pointsMap_zmod_eq_one {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (n : ℕ) (f : WithConv (MonoidAlgebra R (Multiplicative (ZMod n)) →ₐ[R] A)) :
    TauCeti.DiagonalizableGroup.powEnd (R := R) (A := A) (n : ℤ)
      (TauCeti.DiagonalizableGroup.pointsMap (R := R) (A := A)
        (Int.castAddHom (ZMod n)).toMultiplicative f) = 1 := by
  have hhom :
      (Int.castAddHom (ZMod n)).toMultiplicative =
        TauCeti.RootsOfUnityGroup.toMultiplicativeZMod n := by
    apply MonoidHom.ext
    intro x
    rw [← ofAdd_toAdd x, TauCeti.RootsOfUnityGroup.toMultiplicativeZMod_ofAdd]
    rfl
  rw [hhom, ← TauCeti.RootsOfUnityGroup.inclusion_apply]
  exact TauCeti.RootsOfUnityGroup.powEnd_inclusion (R := R) (A := A) n f

/-- The composite `μₙ ⟶ 𝔾ₘ ⟶ 𝔾ₘ` of the closed immersion with the `n`-th power map factors
through the trivial diagonalizable group scheme `D(PUnit)`. -/
theorem muClosedImmersionMap_comp_powEnd_factors_trivial (R : Type u) [CommRing R] (n : ℕ) :
    ∃ (f : muGroupScheme R n ⟶
        TauCeti.DiagonalizableGroup.groupScheme R (TauCeti.FGCommGrpCat.of PUnit.{u + 1}))
      (g : TauCeti.DiagonalizableGroup.groupScheme R (TauCeti.FGCommGrpCat.of PUnit.{u + 1}) ⟶
        TauCeti.DiagonalizableGroup.multiplicativeGroupScheme R),
      muClosedImmersionMap R n ≫
        TauCeti.DiagonalizableGroup.powEndGroupSchemeMap (R := R) (n : ℤ) = f ≫ g := by
  let toTriv :
      TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup.{u} ⟶
        TauCeti.FGCommGrpCat.of PUnit.{u + 1} :=
    TauCeti.FGCommGrpCat.ofHom (1 : _ →* PUnit.{u + 1})
  let fromTriv :
      TauCeti.FGCommGrpCat.of PUnit.{u + 1} ⟶ muCharacterGroup.{u} n :=
    TauCeti.FGCommGrpCat.ofHom (1 : PUnit.{u + 1} →* _)
  refine ⟨TauCeti.DiagonalizableGroup.groupSchemeMap R fromTriv,
    TauCeti.DiagonalizableGroup.groupSchemeMap R toTriv, ?_⟩
  rw [muClosedImmersionMap_def, TauCeti.DiagonalizableGroup.powEndGroupSchemeMap_def,
    TauCeti.DiagonalizableGroup.characterGroupSchemeMap_def,
    ← TauCeti.DiagonalizableGroup.groupSchemeMap_comp,
    ← TauCeti.DiagonalizableGroup.groupSchemeMap_comp]
  congr 1
  apply TauCeti.FGCommGrpCat.hom_ext
  ext ⟨x⟩
  have h1 :
      ((TauCeti.FGCommGrpCat.ofHom
          (TauCeti.DiagonalizableGroup.uliftZPowersMulEquiv
            TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup.{u}
            (ULift.up (Multiplicative.ofAdd (n : ℤ)))) ≫
        muInclusionHom.{u} n).hom.hom (ULift.up x)) =
      ((muInclusionHom.{u} n).hom.hom (ULift.up (Multiplicative.ofAdd (n : ℤ)))) ^ x.toAdd := by
    simp only [TauCeti.FGCommGrpCat.hom_hom_comp, TauCeti.FGCommGrpCat.hom_hom_ofHom,
      MonoidHom.comp_apply, TauCeti.DiagonalizableGroup.uliftZPowersMulEquiv_apply, map_zpow]
  have hn :
      (muInclusionHom.{u} n).hom.hom (ULift.up (Multiplicative.ofAdd (n : ℤ))) = 1 := by
    apply (muCharacterGroupEquiv.{u} n).injective
    rw [muInclusionHom_apply_ofAdd, map_one]
    apply ULift.ext
    change Multiplicative.ofAdd ((n : ℤ) : ZMod n) = 1
    simp
  rw [h1, hn, one_zpow]
  rfl

/-- The character group `muCharacterGroup 1` is isomorphic to the trivial group `PUnit`. -/
private noncomputable def muCharacterGroupOneIsoTrivial :
    muCharacterGroup.{u} 1 ≅ TauCeti.FGCommGrpCat.of PUnit.{u + 1} where
  hom := TauCeti.FGCommGrpCat.ofHom (1 : _ →* PUnit.{u + 1})
  inv := TauCeti.FGCommGrpCat.ofHom (1 : PUnit.{u + 1} →* _)
  hom_inv_id := by
    apply TauCeti.FGCommGrpCat.hom_ext
    ext x
    change (1 : muCharacterGroup.{u} 1) = x
    have hpow := muCharacterGroup_pow_eq_one.{u} 1 x
    simpa only [pow_one] using hpow.symm
  inv_hom_id := by
    apply TauCeti.FGCommGrpCat.hom_ext
    ext ⟨⟩

/-- The group scheme `μ₁` is isomorphic to the trivial diagonalizable group scheme `D(PUnit)`. -/
noncomputable def muGroupSchemeOneIsoTrivial (R : Type u) [CommRing R] :
    muGroupScheme R 1 ≅
      TauCeti.DiagonalizableGroup.groupScheme R (TauCeti.FGCommGrpCat.of PUnit.{u + 1}) where
  hom := TauCeti.DiagonalizableGroup.groupSchemeMap R muCharacterGroupOneIsoTrivial.inv
  inv := TauCeti.DiagonalizableGroup.groupSchemeMap R muCharacterGroupOneIsoTrivial.hom
  hom_inv_id := by
    rw [← TauCeti.DiagonalizableGroup.groupSchemeMap_comp,
      muCharacterGroupOneIsoTrivial.hom_inv_id,
      TauCeti.DiagonalizableGroup.groupSchemeMap_id]
  inv_hom_id := by
    rw [← TauCeti.DiagonalizableGroup.groupSchemeMap_comp,
      muCharacterGroupOneIsoTrivial.inv_hom_id,
      TauCeti.DiagonalizableGroup.groupSchemeMap_id]

/-- Every commutative `R`-algebra `A` has at most one `A`-valued point of `μ₁`. -/
theorem subsingleton_muGroupSchemeOne_points (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] :
    Subsingleton ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (muGroupScheme R 1).X) := by
  refine ⟨fun p q ↦ (muGroupSchemePointsEquiv R A 1).injective ?_⟩
  apply Subtype.ext
  have hp := (mem_rootsOfUnity 1 _).mp (muGroupSchemePointsEquiv R A 1 p).property
  have hq := (mem_rootsOfUnity 1 _).mp (muGroupSchemePointsEquiv R A 1 q).property
  simpa only [pow_one] using hp.trans hq.symm

/-- The group of `A`-valued points of `μ₁` is a zero object in `CommGrpCat`. -/
theorem isZero_schemePointsGroupFunctor_muOne (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] :
    Limits.IsZero ((schemePointsGroupFunctor R A).obj (Opposite.op (muCharacterGroup.{u} 1))) := by
  have : Subsingleton ((schemePointsGroupFunctor R A).obj
      (Opposite.op (muCharacterGroup.{u} 1))) :=
    subsingleton_muGroupSchemeOne_points R A
  exact CommGrpCat.isZero_of_subsingleton _

end CyclicRootsOfUnityGroupScheme

section ConcreteWitnesses

/-- Concrete `ℚ`-points witness for `𝔾ₘ`: the units `2, 3 ∈ ℚˣ` define distinct `ℚ`-points
of `multiplicativeGroupScheme ℚ`, and `powEndGroupSchemeMap 2` sends `3` to `9`. -/
theorem gm_rat_points_witness :
    ∃ p₂ p₃ : (Spec (CommRingCat.of ℚ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℚ).X,
      p₂ ≠ p₃ ∧
      (multiplicativeGroupScheme_pointsUnits_equiv ℚ ℚ p₂ : ℚ) = 2 ∧
      (multiplicativeGroupScheme_pointsUnits_equiv ℚ ℚ p₃ : ℚ) = 3 ∧
      (multiplicativeGroupScheme_pointsUnits_equiv ℚ ℚ
        (p₃ ≫ (TauCeti.DiagonalizableGroup.powEndGroupSchemeMap (R := ℚ) 2).hom.hom) : ℚ) = 9 := by
  let u₂ : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  let u₃ : ℚˣ := Units.mk0 (3 : ℚ) (by norm_num)
  let p₂ := (multiplicativeGroupScheme_pointsUnits_equiv ℚ ℚ).symm u₂
  let p₃ := (multiplicativeGroupScheme_pointsUnits_equiv ℚ ℚ).symm u₃
  refine ⟨p₂, p₃, ?_, ?_, ?_, ?_⟩
  · intro h
    have hval := congrArg (fun p ↦ (multiplicativeGroupScheme_pointsUnits_equiv ℚ ℚ p : ℚ)) h
    simp only [p₂, p₃, MulEquiv.apply_symm_apply, u₂, u₃, Units.val_mk0] at hval
    norm_num at hval
  · simp [p₂, u₂]
  · simp [p₃, u₃]
  · rw [multiplicativeGroupScheme_pointsUnits_equiv_powEndGroupSchemeMap]
    simp only [p₃, MulEquiv.apply_symm_apply, u₃]
    norm_num

/-- Concrete `ℚ`-points witness for `μ₂`: the roots of unity `1` and `-1` define distinct
`ℚ`-points of `muGroupScheme ℚ 2`, `muClosedImmersionMap ℚ 2` sends `-1` to `-1 ∈ 𝔾ₘ(ℚ)`,
and squaring via `powEndGroupSchemeMap 2` sends it to `1`. -/
theorem muTwo_rat_points_witness :
    ∃ p₁ pNeg : (Spec (CommRingCat.of ℚ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      (muGroupScheme ℚ 2).X,
      p₁ ≠ pNeg ∧
      ((muGroupSchemePointsEquiv ℚ ℚ 2 p₁ : ℚˣ) : ℚ) = 1 ∧
      ((muGroupSchemePointsEquiv ℚ ℚ 2 pNeg : ℚˣ) : ℚ) = -1 ∧
      (multiplicativeGroupScheme_pointsUnits_equiv ℚ ℚ
        (pNeg ≫ (muClosedImmersionMap ℚ 2).hom.hom) : ℚ) = -1 ∧
      multiplicativeGroupScheme_pointsUnits_equiv ℚ ℚ
        (pNeg ≫ (muClosedImmersionMap ℚ 2 ≫
          TauCeti.DiagonalizableGroup.powEndGroupSchemeMap (R := ℚ) 2).hom.hom) = 1 := by
  let ζ : rootsOfUnity 2 ℚ := TauCeti.negOneRootsOfUnity
  let p₁ := (muGroupSchemePointsEquiv ℚ ℚ 2).symm 1
  let pNeg := (muGroupSchemePointsEquiv ℚ ℚ 2).symm ζ
  refine ⟨p₁, pNeg, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hζ : (1 : rootsOfUnity 2 ℚ) = ζ := by
      simpa only [p₁, pNeg, MulEquiv.apply_symm_apply] using
        congrArg (muGroupSchemePointsEquiv ℚ ℚ 2) h
    exact TauCeti.negOneRootsOfUnity_ne_one (R := ℚ) (by norm_num) hζ.symm
  · simp [p₁]
  · simp only [pNeg, MulEquiv.apply_symm_apply, ζ, TauCeti.coe_negOneRootsOfUnity]
    rfl
  · rw [multiplicativeGroupScheme_pointsUnits_equiv_muClosedImmersionMap]
    simp only [pNeg, MulEquiv.apply_symm_apply, ζ, TauCeti.coe_negOneRootsOfUnity]
    rfl
  · exact multiplicativeGroupScheme_pointsUnits_equiv_muClosedImmersionMap_powEnd
      (R := ℚ) (A := ℚ) 2 pNeg

/-- The group of `ℚ`-valued points of `μ₂` is nontrivial. -/
theorem nontrivial_muTwo_rat_points :
    Nontrivial ((Spec (CommRingCat.of ℚ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      (muGroupScheme ℚ 2).X) := by
  obtain ⟨p₁, pNeg, hne, _⟩ := muTwo_rat_points_witness
  exact ⟨⟨p₁, pNeg, hne⟩⟩

/-- Concrete `ZMod 7`-points witness for `μ₃`: the residue class `2` has multiplicative order `3`
in `(ZMod 7)ˣ` and gives a nontrivial `ZMod 7`-point of `muGroupScheme (ZMod 7) 3`. -/
theorem muThree_zmod7_points_witness :
    ∃ p₁ p₂ : (Spec (CommRingCat.of (ZMod 7))).asOver (Spec (CommRingCat.of (ZMod 7))) ⟶
      (muGroupScheme (ZMod 7) 3).X,
      p₁ ≠ p₂ ∧
      ((muGroupSchemePointsEquiv (ZMod 7) (ZMod 7) 3 p₁ : (ZMod 7)ˣ) : ZMod 7) = 1 ∧
      ((muGroupSchemePointsEquiv (ZMod 7) (ZMod 7) 3 p₂ : (ZMod 7)ˣ) : ZMod 7) = 2 ∧
      ((muGroupSchemePointsEquiv (ZMod 7) (ZMod 7) 3 p₂ : (ZMod 7)ˣ) ^ 3 = 1) := by
  let u₂ : (ZMod 7)ˣ :=
    ZMod.unitOfCoprime 2 (Nat.coprime_pow_sub_one (by decide : 2 ≠ 0) (by decide : 3 ≠ 0))
  have hord : orderOf u₂ = 3 :=
    ZMod.orderOf_unitOfCoprime_pow_sub_one 2 3 (by decide) (by decide)
  have hpow : u₂ ^ 3 = 1 := by
    rw [← hord, pow_orderOf_eq_one]
  let ζ₂ : rootsOfUnity 3 (ZMod 7) := ⟨u₂, (mem_rootsOfUnity 3 u₂).2 hpow⟩
  let p₁ := (muGroupSchemePointsEquiv (ZMod 7) (ZMod 7) 3).symm 1
  let p₂ := (muGroupSchemePointsEquiv (ZMod 7) (ZMod 7) 3).symm ζ₂
  refine ⟨p₁, p₂, ?_, ?_, ?_, ?_⟩
  · intro h
    have hval := congrArg (fun p ↦
      ((muGroupSchemePointsEquiv (ZMod 7) (ZMod 7) 3 p : (ZMod 7)ˣ) : ZMod 7)) h
    simp only [p₁, p₂, MulEquiv.apply_symm_apply, ζ₂, u₂, OneMemClass.coe_one, Units.val_one,
      ZMod.coe_unitOfCoprime] at hval
    exact absurd hval (by decide)
  · simp [p₁]
  · simp [p₂, ζ₂, u₂]
  · simp [p₂, ζ₂, hpow]

/-- The group of `ZMod 7`-valued points of `μ₃` is nontrivial. -/
theorem nontrivial_muThree_zmod7_points :
    Nontrivial ((Spec (CommRingCat.of (ZMod 7))).asOver (Spec (CommRingCat.of (ZMod 7))) ⟶
      (muGroupScheme (ZMod 7) 3).X) := by
  obtain ⟨p₁, p₂, hne, _⟩ := muThree_zmod7_points_witness
  exact ⟨⟨p₁, p₂, hne⟩⟩

end ConcreteWitnesses

end Algebra.DiagGroupPartialActInterop

end
