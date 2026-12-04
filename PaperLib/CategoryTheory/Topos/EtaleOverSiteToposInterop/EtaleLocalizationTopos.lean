/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Descent.Contraction
public import PaperLib.AlgebraicGeometry.Sites.SmallFunctoriality
public import TauCeti.AlgebraicGeometry.Sites.Etale.Localization

import TauCeti.AlgebraicGeometry.Sites.EtaleSepClosed
import TauCeti.RingTheory.Etale.AdjoinRoot

/-!
# Étale Over-Site Localization, Topos Adjunctions, and Contraction Base Change

This module bridges the over-site localization of the small étale site
(`TauCeti.AlgebraicGeometry.Sites.Etale.Localization`), small étale sheaf functoriality
(`PaperLib.AlgebraicGeometry.Sites.SmallFunctoriality`), and scheme contraction morphisms
(`PaperLib.AlgebraicGeometry.Descent.Contraction`).

All definitions and theorems in this module are proved under standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.Topos.Etale.overBackwardForget`: the composite site functor
  `U.left.Etale ⥤ S.Etale` (`Scheme.Etale.overBackward U ⋙ CategoryTheory.Over.forget U`).
- `PaperLib.CategoryTheory.Topos.Etale.overBackwardForgetAdjunction`: the site-level adjunction
  `overBackwardForget U ⊣ U.hom.smallEtaleBaseChange`.
- `PaperLib.CategoryTheory.Topos.Etale.overStarCompOverForwardIsoBaseChange`,
  `PaperLib.CategoryTheory.Topos.Etale.smallEtaleBaseChangeCompOverBackwardIsoOverStar`,
  `PaperLib.CategoryTheory.Topos.Etale.overForwardIsoEtaleLocalizationInverse`,
  `PaperLib.CategoryTheory.Topos.Etale.overBackwardIsoEtaleLocalizationFunctor`: site-level
  compatibilities connecting `Scheme.Etale.overForward`, `Scheme.Etale.overBackward`,
  `CategoryTheory.Over.star`, `U.hom.smallEtaleBaseChange`, and `etaleLocalizationEquiv`.
- `PaperLib.CategoryTheory.Topos.Etale.sheafRestrictIsoPushforwardOverBackwardForget`,
  `PaperLib.CategoryTheory.Topos.Etale.sheafEquivOverFunctorIsoEtaleSliceSheafEquivInverse`,
  `PaperLib.CategoryTheory.Topos.Etale.sheafEquivOverInverseIsoEtaleSliceSheafEquivFunctor`,
  `PaperLib.CategoryTheory.Topos.Etale.sheafRestrictIsoEtaleSliceInverseOverPullback`: topos-level
  natural isomorphisms comparing `Scheme.Etale.sheafRestrict`, `Scheme.Etale.sheafEquivOver`,
  `overBackwardForget.sheafPushforwardContinuous`, and `etaleSliceSheafEquiv`.
- `PaperLib.CategoryTheory.Topos.Etale.sheafRestrictAdjunction`,
  `PaperLib.CategoryTheory.Topos.Etale.sheafRestrictIsoSmallEtalePullback`: the adjunction
  `Scheme.Etale.sheafRestrict U A ⊣ U.hom.smallEtalePushforward A` for arbitrary coefficient
  categories `A` and its identification with `U.hom.smallEtalePullback A`.

## Main results

- `PaperLib.CategoryTheory.Topos.Etale.instIsContinuousOverBackwardForget`,
  `PaperLib.CategoryTheory.Topos.Etale.instIsCocontinuousOverBackwardForget`,
  `PaperLib.CategoryTheory.Topos.Etale.overBackwardForget_coverPreserving`,
  `PaperLib.CategoryTheory.Topos.Etale.overBackwardForgetAdjunction_isIso_unit_of_mono`:
  site continuity, cocontinuity, cover preservation, and unit invertibility when `U.hom` is mono.
- `PaperLib.CategoryTheory.Topos.Etale.isLeftAdjoint_sheafRestrict`,
  `PaperLib.CategoryTheory.Topos.Etale.preservesColimitsOfSize_sheafRestrict`,
  `PaperLib.CategoryTheory.Topos.Etale.preservesFiniteColimits_sheafRestrict`,
  `PaperLib.CategoryTheory.Topos.Etale.preservesLimitsOfShape_sheafRestrict`,
  `PaperLib.CategoryTheory.Topos.Etale.preservesFiniteLimits_sheafRestrict`,
  `PaperLib.CategoryTheory.Topos.Etale.preservesFiniteLimits_smallEtalePullback_of_etale`,
  `PaperLib.CategoryTheory.Topos.Etale.preservesFiniteColimits_smallEtalePullback_of_etale`,
  `PaperLib.CategoryTheory.Topos.Etale.overForward_overBackward_adjunction_compat`: exactness of
  étale sheaf restriction and pullback, and full adjunction compatibility across site and topos.
- `PaperLib.CategoryTheory.Topos.Etale.contraction_etaleCover_baseChange_simp`,
  `PaperLib.CategoryTheory.Topos.Etale.contraction_comp_etaleCover_baseChange_simp`,
  `PaperLib.CategoryTheory.Topos.Etale.isIso_iff_forall_isIso_sheafRestrict_baseChange`,
  `PaperLib.CategoryTheory.Topos.Etale.instIsContractionPullbackFstOfEtale`,
  `PaperLib.CategoryTheory.Topos.Etale.contraction_etaleCover_lift`,
  `PaperLib.CategoryTheory.Topos.Etale.contraction_over_transitivity_coversTop`,
  `PaperLib.CategoryTheory.Topos.Etale.sepClosed_contraction_etaleCover_splits`: preservation and
  reflection of étale covers along contractions, descent, pullback contraction lifting, cover
  transitivity, and separably closed splitting, plus non-vacuity and sharpness examples over `ℚ`.

See also
`PaperLib.CategoryTheory.Topos.Etale.mem_smallEtaleTopology_iff_functorPushforward_of_isContraction`
for covering-sieve preservation and reflection along contractions.

## References

- Michael Artin, Alexander Grothendieck, and Jean-Louis Verdier, *Séminaire de géométrie
  algébrique du Bois-Marie 1963–1964. Théorie des topos et cohomologie étale des schémas
  (SGA 4), Tome 1: Théorie des topos, Exposés I à IV*, Lecture Notes in Mathematics **269**,
  Springer, 1972, Exposé III, §5 and Exposé IV, doi:10.1007/BFb0081551, Zbl 0234.00007.
- The Stacks Project Authors, *The Stacks Project*, 2018,
  `Sites and Sheaves` (Section `Localization`) and `Étale Cohomology`,
  <https://stacks.math.columbia.edu>.
-/

public section

universe w' w u' v' u

open AlgebraicGeometry CategoryTheory Limits Opposite MorphismProperty TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme (smallEtaleTopology etaleLocalizationFunctor
  etaleLocalizationInverse etaleLocalizationEquiv etaleSliceSheafEquiv
  etaleSliceSheafEquiv_def coversTop_smallEtaleTopology_iff
  mem_smallEtaleTopology_iff ofArrows_mem_smallEtaleTopology_iff
  mem_of_mem_smallEtaleTopology exists_preimage_of_isPullback)

namespace PaperLib.CategoryTheory.Topos.Etale

/-! ### 1. Site-Level Localization Functors and Base-Change Adjunction -/

section SiteLevel

variable {S : Scheme.{u}} (U : S.Etale)

private lemma etaleHom_w {X : Scheme.{u}} {A B : X.Etale} (φ : A ⟶ B) :
    φ.left ≫ B.hom = A.hom :=
  MorphismProperty.Over.w φ

private noncomputable def baseChangeObjIso {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Etale) :
    (f.smallEtaleBaseChange.obj V).left ≅ pullback V.hom f :=
  CategoryTheory.Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app V)

private lemma baseChangeObjIso_hom_snd {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Etale) :
    (baseChangeObjIso f V).hom ≫ pullback.snd V.hom f =
      (f.smallEtaleBaseChange.obj V).hom :=
  CategoryTheory.Over.w (f.smallEtaleBaseChangeCompForgetIso.app V).hom

private lemma baseChangeObjIso_inv_hom {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Etale) :
    (baseChangeObjIso f V).inv ≫ (f.smallEtaleBaseChange.obj V).hom =
      pullback.snd V.hom f :=
  CategoryTheory.Over.w (f.smallEtaleBaseChangeCompForgetIso.app V).inv

private lemma baseChangeObjIso_map_left {X Y : Scheme.{u}} (f : X ⟶ Y) {V W : Y.Etale}
    (g : V ⟶ W) :
    (f.smallEtaleBaseChange.map g).left ≫ (baseChangeObjIso f W).hom =
      (baseChangeObjIso f V).hom ≫
        pullback.lift (pullback.fst V.hom f ≫ g.left) (pullback.snd V.hom f)
          (by simp [pullback.condition, etaleHom_w g]) :=
  congrArg CommaMorphism.left (f.smallEtaleBaseChangeCompForgetIso.hom.naturality g)

private lemma baseChangeObjIso_map_left_fst {X Y : Scheme.{u}} (f : X ⟶ Y) {V W : Y.Etale}
    (g : V ⟶ W) :
    (f.smallEtaleBaseChange.map g).left ≫ (baseChangeObjIso f W).hom ≫ pullback.fst W.hom f =
      (baseChangeObjIso f V).hom ≫ pullback.fst V.hom f ≫ g.left := by
  calc
    (f.smallEtaleBaseChange.map g).left ≫ (baseChangeObjIso f W).hom ≫ pullback.fst W.hom f
        = ((f.smallEtaleBaseChange.map g).left ≫ (baseChangeObjIso f W).hom) ≫
            pullback.fst W.hom f := (Category.assoc _ _ _).symm
    _ = ((baseChangeObjIso f V).hom ≫
          pullback.lift (pullback.fst V.hom f ≫ g.left) (pullback.snd V.hom f)
            (by simp [pullback.condition, etaleHom_w g])) ≫ pullback.fst W.hom f := by
          rw [baseChangeObjIso_map_left]
    _ = (baseChangeObjIso f V).hom ≫ pullback.fst V.hom f ≫ g.left :=
          (Category.assoc _ _ _).trans
            (congrArg ((baseChangeObjIso f V).hom ≫ ·) (pullback.lift_fst _ _ _))

/-- The composite functor `U.left.Etale ⥤ S.Etale` sending an étale `U.left`-scheme
`W ⟶ U.left` to the composite étale `S`-scheme `W ⟶ U.left ⟶ S`. -/
@[expose]
noncomputable def overBackwardForget : U.left.Etale ⥤ S.Etale :=
  Scheme.Etale.overBackward U ⋙ CategoryTheory.Over.forget U

/-- Definitional unfolding of `overBackwardForget`. -/
theorem overBackwardForget_def :
    overBackwardForget U = Scheme.Etale.overBackward U ⋙ CategoryTheory.Over.forget U := rfl

/-- On objects, `overBackwardForget U` sends `W` to `Scheme.Etale.mk (W.hom ≫ U.hom)`. -/
theorem overBackwardForget_obj (W : U.left.Etale) :
    (overBackwardForget U).obj W = Scheme.Etale.mk (W.hom ≫ U.hom) := rfl

/-- The underlying scheme of `(overBackwardForget U).obj W` is `W.left`. -/
@[simp, grind =]
theorem overBackwardForget_obj_left (W : U.left.Etale) :
    ((overBackwardForget U).obj W).left = W.left := rfl

/-- The structure morphism of `(overBackwardForget U).obj W` is `W.hom ≫ U.hom`. -/
@[simp, grind =]
theorem overBackwardForget_obj_hom (W : U.left.Etale) :
    ((overBackwardForget U).obj W).hom = W.hom ≫ U.hom := rfl

/-- On morphisms, `overBackwardForget U` acts as the identity on underlying scheme maps. -/
@[simp, grind =]
theorem overBackwardForget_map_left {V W : U.left.Etale} (φ : V ⟶ W) :
    ((overBackwardForget U).map φ).left = φ.left := rfl

/-- `overBackwardForget U` is continuous from `U.left.smallEtaleTopology` to
`S.smallEtaleTopology`. -/
instance instIsContinuousOverBackwardForget :
    (overBackwardForget U).IsContinuous U.left.smallEtaleTopology S.smallEtaleTopology :=
  Functor.isContinuous_comp (Scheme.Etale.overBackward U) (CategoryTheory.Over.forget U)
    U.left.smallEtaleTopology ((S.smallEtaleTopology).over U) S.smallEtaleTopology

/-- `overBackwardForget U` is cocontinuous from `U.left.smallEtaleTopology` to
`S.smallEtaleTopology`. -/
instance instIsCocontinuousOverBackwardForget :
    (overBackwardForget U).IsCocontinuous U.left.smallEtaleTopology S.smallEtaleTopology :=
  CategoryTheory.isCocontinuous_comp (Scheme.Etale.overBackward U) (CategoryTheory.Over.forget U)
    U.left.smallEtaleTopology ((S.smallEtaleTopology).over U)

/-- `overBackwardForget U` preserves covering sieves for the small étale topologies. -/
theorem overBackwardForget_coverPreserving :
    CoverPreserving U.left.smallEtaleTopology S.smallEtaleTopology (overBackwardForget U) :=
  CoverPreserving.comp U.left.smallEtaleTopology ((S.smallEtaleTopology).over U)
    (Functor.IsDenseSubsite.coverPreserving _ _ (Scheme.Etale.overBackward U))
    (S.smallEtaleTopology.over_forget_coverPreserving U)

private noncomputable def overBackwardForgetToFun {W : U.left.Etale} {V : S.Etale}
    (φ : (overBackwardForget U).obj W ⟶ V) : W ⟶ U.hom.smallEtaleBaseChange.obj V :=
  MorphismProperty.Over.homMk
    (pullback.lift φ.left W.hom (etaleHom_w φ) ≫ (baseChangeObjIso U.hom V).inv)
    ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (baseChangeObjIso_inv_hom U.hom V)).trans (pullback.lift_snd _ _ _)))
    trivial

private noncomputable def overBackwardForgetInvFun {W : U.left.Etale} {V : S.Etale}
    (ψ : W ⟶ U.hom.smallEtaleBaseChange.obj V) : (overBackwardForget U).obj W ⟶ V :=
  MorphismProperty.Over.homMk
    (ψ.left ≫ (baseChangeObjIso U.hom V).hom ≫ pullback.fst V.hom U.hom)
    (by
      calc
        (ψ.left ≫ (baseChangeObjIso U.hom V).hom ≫ pullback.fst V.hom U.hom) ≫ V.hom
            = ψ.left ≫ (baseChangeObjIso U.hom V).hom ≫
                (pullback.fst V.hom U.hom ≫ V.hom) := by
              simp only [Category.assoc]
        _ = ψ.left ≫ (baseChangeObjIso U.hom V).hom ≫ (pullback.snd V.hom U.hom ≫ U.hom) := by
              rw [pullback.condition]
        _ = (ψ.left ≫ (baseChangeObjIso U.hom V).hom ≫ pullback.snd V.hom U.hom) ≫ U.hom := by
              simp only [Category.assoc]
        _ = W.hom ≫ U.hom := by
              rw [baseChangeObjIso_hom_snd, etaleHom_w ψ])
    trivial

private lemma overBackwardForget_left_inv {W : U.left.Etale} {V : S.Etale}
    (φ : (overBackwardForget U).obj W ⟶ V) :
    overBackwardForgetInvFun U (overBackwardForgetToFun U φ) = φ := by
  refine (Scheme.Etale.forget S).map_injective ?_
  ext
  change (pullback.lift φ.left W.hom (etaleHom_w φ) ≫ (baseChangeObjIso U.hom V).inv) ≫
    (baseChangeObjIso U.hom V).hom ≫ pullback.fst V.hom U.hom = φ.left
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  exact pullback.lift_fst _ _ _

private lemma overBackwardForget_right_inv {W : U.left.Etale} {V : S.Etale}
    (ψ : W ⟶ U.hom.smallEtaleBaseChange.obj V) :
    overBackwardForgetToFun U (overBackwardForgetInvFun U ψ) = ψ := by
  refine (Scheme.Etale.forget U.left).map_injective ?_
  ext
  change pullback.lift
      (ψ.left ≫ (baseChangeObjIso U.hom V).hom ≫ pullback.fst V.hom U.hom)
      W.hom _ ≫ (baseChangeObjIso U.hom V).inv = ψ.left
  rw [← cancel_mono (baseChangeObjIso U.hom V).hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  apply pullback.hom_ext
  · exact (pullback.lift_fst _ _ _).trans (Category.assoc _ _ _).symm
  · exact (pullback.lift_snd _ _ _).trans
      ((etaleHom_w ψ).symm.trans
        ((congrArg (ψ.left ≫ ·) (baseChangeObjIso_hom_snd U.hom V).symm).trans
          (Category.assoc _ _ _).symm))

private lemma overBackwardForget_nat_left_symm {W' W : U.left.Etale} {V : S.Etale}
    (f : W' ⟶ W) (ψ : W ⟶ U.hom.smallEtaleBaseChange.obj V) :
    overBackwardForgetInvFun U (f ≫ ψ) =
      (overBackwardForget U).map f ≫ overBackwardForgetInvFun U ψ := by
  refine (Scheme.Etale.forget S).map_injective ?_
  ext
  exact Category.assoc _ _ _

private lemma overBackwardForget_nat_right {W : U.left.Etale} {V V' : S.Etale}
    (φ : (overBackwardForget U).obj W ⟶ V) (g : V ⟶ V') :
    overBackwardForgetToFun U (φ ≫ g) =
      overBackwardForgetToFun U φ ≫ U.hom.smallEtaleBaseChange.map g := by
  refine (Scheme.Etale.forget U.left).map_injective ?_
  ext
  change pullback.lift (φ.left ≫ g.left) W.hom _ ≫ (baseChangeObjIso U.hom V').inv =
    (pullback.lift φ.left W.hom _ ≫ (baseChangeObjIso U.hom V).inv) ≫
      (U.hom.smallEtaleBaseChange.map g).left
  rw [← cancel_mono (baseChangeObjIso U.hom V').hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Category.assoc, Category.assoc, baseChangeObjIso_map_left,
    Iso.inv_hom_id_assoc]
  apply pullback.hom_ext
  · refine (pullback.lift_fst _ _ _).trans ?_
    symm
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (· ≫ g.left) (pullback.lift_fst _ _ _)
  · refine (pullback.lift_snd _ _ _).trans ?_
    symm
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
    exact pullback.lift_snd _ _ _

/-- Site-level adjunction `overBackwardForget U ⊣ U.hom.smallEtaleBaseChange`: morphisms
`W.left ⟶ V.left` over `S` correspond bijectively to `W.left ⟶ (U.hom.smallEtaleBaseChange.obj
V).left` over `U.left`. -/
noncomputable def overBackwardForgetAdjunction :
    overBackwardForget U ⊣ U.hom.smallEtaleBaseChange :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := overBackwardForgetToFun U
          invFun := overBackwardForgetInvFun U
          left_inv := overBackwardForget_left_inv U
          right_inv := overBackwardForget_right_inv U }
      homEquiv_naturality_left_symm := overBackwardForget_nat_left_symm U
      homEquiv_naturality_right := overBackwardForget_nat_right U }

/-- Underlying scheme morphism of `(overBackwardForgetAdjunction U).homEquiv W V φ`. -/
@[simp, grind =]
theorem overBackwardForgetAdjunction_homEquiv_apply_left {W : U.left.Etale} {V : S.Etale}
    (φ : (overBackwardForget U).obj W ⟶ V) :
    ((overBackwardForgetAdjunction U).homEquiv W V φ).left =
      pullback.lift φ.left W.hom (MorphismProperty.Over.w φ) ≫
        (CategoryTheory.Comma.leftIso (U.hom.smallEtaleBaseChangeCompForgetIso.app V)).inv := by
  dsimp [overBackwardForgetAdjunction]
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- Underlying scheme morphism of `((overBackwardForgetAdjunction U).homEquiv W V).symm ψ`. -/
@[simp, grind =]
theorem overBackwardForgetAdjunction_homEquiv_symm_apply_left {W : U.left.Etale} {V : S.Etale}
    (ψ : W ⟶ U.hom.smallEtaleBaseChange.obj V) :
    (((overBackwardForgetAdjunction U).homEquiv W V).symm ψ).left =
      ψ.left ≫
        (CategoryTheory.Comma.leftIso (U.hom.smallEtaleBaseChangeCompForgetIso.app V)).hom ≫
        pullback.fst V.hom U.hom := by
  dsimp [overBackwardForgetAdjunction]
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- Component of the unit of `overBackwardForgetAdjunction U` on underlying schemes. -/
@[simp, grind =]
theorem overBackwardForgetAdjunction_unit_app_left (W : U.left.Etale) :
    ((overBackwardForgetAdjunction U).unit.app W).left =
      pullback.lift (𝟙 W.left) W.hom (Category.id_comp (W.hom ≫ U.hom)) ≫
        (CategoryTheory.Comma.leftIso
          (U.hom.smallEtaleBaseChangeCompForgetIso.app ((overBackwardForget U).obj W))).inv := by
  rw [← Adjunction.homEquiv_id, overBackwardForgetAdjunction_homEquiv_apply_left]
  rfl

/-- Component of the counit of `overBackwardForgetAdjunction U` on underlying schemes. -/
@[simp, grind =]
theorem overBackwardForgetAdjunction_counit_app_left (V : S.Etale) :
    ((overBackwardForgetAdjunction U).counit.app V).left =
      (CategoryTheory.Comma.leftIso (U.hom.smallEtaleBaseChangeCompForgetIso.app V)).hom ≫
        pullback.fst V.hom U.hom := by
  rw [← Adjunction.homEquiv_symm_id, overBackwardForgetAdjunction_homEquiv_symm_apply_left]
  exact Category.id_comp _

/-- When `U.hom` is a monomorphism (e.g. an open immersion), `overBackwardForget U` is fully
faithful, so the unit of `overBackwardForgetAdjunction U` is an isomorphism. -/
theorem overBackwardForgetAdjunction_isIso_unit_of_mono [Mono U.hom] :
    IsIso (overBackwardForgetAdjunction U).unit := by
  have : (overBackwardForget U).Faithful := ⟨fun {V W} f g hfg ↦
    (Scheme.Etale.forget U.left).map_injective (by
      ext; exact congrArg (fun m ↦ ((Scheme.Etale.forget S).map m).left) hfg)⟩
  have : (overBackwardForget U).Full := ⟨fun {V W} f ↦
    ⟨MorphismProperty.Over.homMk f.left
      ((cancel_mono U.hom).mp ((Category.assoc f.left W.hom U.hom).trans (etaleHom_w f))) trivial,
      (Scheme.Etale.forget S).map_injective (by ext; rfl)⟩⟩
  exact Adjunction.unit_isIso_of_L_fully_faithful (overBackwardForgetAdjunction U)

private lemma homEquiv_comp_rightAdjointUniq_hom_app {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R R' : D ⥤ C} (adj₁ : L ⊣ R) (adj₂ : L ⊣ R') (X : C) (Y : D)
    (f : L.obj X ⟶ Y) :
    adj₁.homEquiv X Y f ≫ (adj₁.rightAdjointUniq adj₂).hom.app Y = adj₂.homEquiv X Y f := by
  rw [adj₁.homEquiv_unit, Category.assoc, (adj₁.rightAdjointUniq adj₂).hom.naturality f,
    ← Category.assoc, Adjunction.unit_rightAdjointUniq_hom_app, ← adj₂.homEquiv_unit]

/-- Canonical natural isomorphism identifying
`CategoryTheory.Over.star U ⋙ Scheme.Etale.overForward U` with `U.hom.smallEtaleBaseChange`,
obtained by comparing right adjoints to `overBackwardForget U`. -/
noncomputable def overStarCompOverForwardIsoBaseChange :
    CategoryTheory.Over.star U ⋙ Scheme.Etale.overForward U ≅ U.hom.smallEtaleBaseChange :=
  ((Scheme.Etale.overEquivalence U).symm.toAdjunction.comp
    (CategoryTheory.Over.forgetAdjStar U)).rightAdjointUniq (overBackwardForgetAdjunction U)

/-- Canonical natural isomorphism identifying
`U.hom.smallEtaleBaseChange ⋙ Scheme.Etale.overBackward U` with `CategoryTheory.Over.star U`. -/
noncomputable def smallEtaleBaseChangeCompOverBackwardIsoOverStar :
    U.hom.smallEtaleBaseChange ⋙ Scheme.Etale.overBackward U ≅ CategoryTheory.Over.star U :=
  Functor.isoWhiskerRight (overStarCompOverForwardIsoBaseChange U).symm
      (Scheme.Etale.overBackward U) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (CategoryTheory.Over.star U)
      (Scheme.Etale.overEquivalence U).unitIso.symm ≪≫
    Functor.rightUnitor (CategoryTheory.Over.star U)

/-- Compatibility of `homEquiv` between
`(Scheme.Etale.overEquivalence U).symm.toAdjunction.comp (CategoryTheory.Over.forgetAdjStar U)` and
`overBackwardForgetAdjunction U` along `overStarCompOverForwardIsoBaseChange U`. -/
theorem overEquivalence_forgetAdjStar_homEquiv_compat (W : U.left.Etale) (V : S.Etale)
    (φ : (overBackwardForget U).obj W ⟶ V) :
    (((Scheme.Etale.overEquivalence U).symm.toAdjunction.comp
        (CategoryTheory.Over.forgetAdjStar U)).homEquiv W V φ) ≫
        (overStarCompOverForwardIsoBaseChange U).hom.app V =
      (overBackwardForgetAdjunction U).homEquiv W V φ :=
  homEquiv_comp_rightAdjointUniq_hom_app _ _ W V φ

/-- Unit compatibility for `overStarCompOverForwardIsoBaseChange U`. -/
theorem unit_comp_overStarCompOverForwardIsoBaseChange_hom_app (W : U.left.Etale) :
    (((Scheme.Etale.overEquivalence U).symm.toAdjunction.comp
        (CategoryTheory.Over.forgetAdjStar U)).unit.app W) ≫
        (overStarCompOverForwardIsoBaseChange U).hom.app ((overBackwardForget U).obj W) =
      (overBackwardForgetAdjunction U).unit.app W :=
  Adjunction.unit_rightAdjointUniq_hom_app _ _ W

/-- Counit compatibility for `overStarCompOverForwardIsoBaseChange U`. -/
theorem overStarCompOverForwardIsoBaseChange_hom_app_counit (V : S.Etale) :
    (overBackwardForget U).map ((overStarCompOverForwardIsoBaseChange U).hom.app V) ≫
        (overBackwardForgetAdjunction U).counit.app V =
      (((Scheme.Etale.overEquivalence U).symm.toAdjunction.comp
        (CategoryTheory.Over.forgetAdjStar U)).counit.app V) :=
  Adjunction.rightAdjointUniq_hom_app_counit _ _ V

/-- Underlying morphism relation for `smallEtaleBaseChangeCompOverBackwardIsoOverStar U`. -/
theorem smallEtaleBaseChangeCompOverBackwardIsoOverStar_hom_app_left_left (V : S.Etale) :
    ((smallEtaleBaseChangeCompOverBackwardIsoOverStar U).hom.app V).left.left =
      ((overStarCompOverForwardIsoBaseChange U).inv.app V).left := by
  change ((((Scheme.Etale.overBackward U).map
      ((overStarCompOverForwardIsoBaseChange U).inv.app V)).left ≫
      ((Scheme.Etale.overEquivalence U).unitInv.app ((CategoryTheory.Over.star U).obj V)).left) ≫
      𝟙 _).left = ((overStarCompOverForwardIsoBaseChange U).inv.app V).left
  rw [Category.comp_id]
  rfl

/-- Natural isomorphism `Scheme.Etale.overForward U ≅ etaleLocalizationInverse U`. -/
noncomputable def overForwardIsoEtaleLocalizationInverse :
    Scheme.Etale.overForward U ≅ etaleLocalizationInverse U :=
  NatIso.ofComponents (fun V ↦ MorphismProperty.Over.isoMk (Iso.refl V.left.left)
    (Category.id_comp _))
    (fun _ ↦ (Scheme.Etale.forget U.left).map_injective (by
      ext; exact (Category.comp_id _).trans (Category.id_comp _).symm))

/-- Underlying morphism of `(overForwardIsoEtaleLocalizationInverse U).hom.app V`. -/
@[simp, grind =]
theorem overForwardIsoEtaleLocalizationInverse_hom_app_left (V : CategoryTheory.Over U) :
    ((overForwardIsoEtaleLocalizationInverse U).hom.app V).left = 𝟙 V.left.left := by rfl

/-- Underlying morphism of `(overForwardIsoEtaleLocalizationInverse U).inv.app V`. -/
@[simp, grind =]
theorem overForwardIsoEtaleLocalizationInverse_inv_app_left (V : CategoryTheory.Over U) :
    ((overForwardIsoEtaleLocalizationInverse U).inv.app V).left = 𝟙 V.left.left := by rfl

/-- Natural isomorphism `Scheme.Etale.overBackward U ≅ etaleLocalizationFunctor U`. -/
noncomputable def overBackwardIsoEtaleLocalizationFunctor :
    Scheme.Etale.overBackward U ≅ etaleLocalizationFunctor U :=
  NatIso.ofComponents
    (fun W ↦ CategoryTheory.Over.isoMk
      (MorphismProperty.Over.isoMk (Iso.refl W.left) (Category.id_comp _))
      ((Scheme.Etale.forget S).map_injective (by ext; exact Category.id_comp _)))
    (fun _ ↦ by
      ext1
      refine (Scheme.Etale.forget S).map_injective ?_
      ext
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Underlying morphism of `(overBackwardIsoEtaleLocalizationFunctor U).hom.app W`. -/
@[simp, grind =]
theorem overBackwardIsoEtaleLocalizationFunctor_hom_app_left_left (W : U.left.Etale) :
    ((overBackwardIsoEtaleLocalizationFunctor U).hom.app W).left.left = 𝟙 W.left := by rfl

/-- Underlying morphism of `(overBackwardIsoEtaleLocalizationFunctor U).inv.app W`. -/
@[simp, grind =]
theorem overBackwardIsoEtaleLocalizationFunctor_inv_app_left_left (W : U.left.Etale) :
    ((overBackwardIsoEtaleLocalizationFunctor U).inv.app W).left.left = 𝟙 W.left := by rfl

/-- `Scheme.Etale.overEquivalence U` and `(etaleLocalizationEquiv U).symm` have compatible
adjunctions via `overForwardIsoEtaleLocalizationInverse U` and uniqueness of right adjoints. -/
theorem overEquivalence_adjunction_etaleLocalizationEquiv_compat
    (V : CategoryTheory.Over U) (W : U.left.Etale)
    (f : (Scheme.Etale.overForward U).obj V ⟶ W) :
    let adj₁ := (Scheme.Etale.overEquivalence U).toAdjunction
    let adj₂ := ((etaleLocalizationEquiv U).symm.toAdjunction).ofNatIsoLeft
      (eqToIso (Scheme.etaleLocalizationEquiv_inverse U) ≪≫
        (overForwardIsoEtaleLocalizationInverse U).symm)
    (adj₁.homEquiv V W f) ≫ (adj₁.rightAdjointUniq adj₂).hom.app W = adj₂.homEquiv V W f :=
  homEquiv_comp_rightAdjointUniq_hom_app _ _ V W f

end SiteLevel

/-! ### 2. Topos-Level Adjunction, Exactness, and Compatibility -/

section ToposLevel

variable {S : Scheme.{u}} (U : S.Etale)
variable (A : Type u') [Category.{w} A]

/-- Natural isomorphism identifying `Scheme.Etale.sheafRestrict U A` with sheaf pushforward along
the continuous functor `overBackwardForget U`. -/
noncomputable def sheafRestrictIsoPushforwardOverBackwardForget :
    Scheme.Etale.sheafRestrict U A ≅
      (overBackwardForget U).sheafPushforwardContinuous A
        U.left.smallEtaleTopology S.smallEtaleTopology :=
  NatIso.ofComponents
    (fun F ↦ ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
      intro X Y g
      exact (Category.comp_id _).trans (Category.id_comp _).symm)))
    (fun _ ↦ by
      ext1; ext1; ext X
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Presheaf-level component of `(sheafRestrictIsoPushforwardOverBackwardForget U A).hom.app F`. -/
@[simp, grind =]
theorem sheafRestrictIsoPushforwardOverBackwardForget_hom_app_hom_app
    (F : Sheaf S.smallEtaleTopology A) (W : (U.left.Etale)ᵒᵖ) :
    ((sheafRestrictIsoPushforwardOverBackwardForget U A).hom.app F).hom.app W =
      𝟙 (F.obj.obj (op ((overBackwardForget U).obj W.unop))) := by rfl

/-- Presheaf-level component of `(sheafRestrictIsoPushforwardOverBackwardForget U A).inv.app F`. -/
@[simp, grind =]
theorem sheafRestrictIsoPushforwardOverBackwardForget_inv_app_hom_app
    (F : Sheaf S.smallEtaleTopology A) (W : (U.left.Etale)ᵒᵖ) :
    ((sheafRestrictIsoPushforwardOverBackwardForget U A).inv.app F).hom.app W =
      𝟙 (F.obj.obj (op ((overBackwardForget U).obj W.unop))) := by rfl

private noncomputable def sheafCongrInverseIsoPushforward {C : Type*} [Category* C]
    {D : Type*} [Category* D] (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (e : C ≌ D) [e.inverse.IsDenseSubsite K J]
    (F : C ⥤ D) [F.IsContinuous J K] (h : e.functor = F) :
    (e.sheafCongr J K A).inverse ≅ F.sheafPushforwardContinuous A J K := by
  subst h
  exact NatIso.ofComponents
    (fun G ↦ ObjectProperty.isoMk _ (Iso.refl _))
    (fun _ ↦ by
      ext1; ext1; ext X
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

private noncomputable def sheafCongrFunctorIsoPushforward {C : Type*} [Category* C]
    {D : Type*} [Category* D] (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (e : C ≌ D) [e.inverse.IsDenseSubsite K J]
    (G : D ⥤ C) [G.IsContinuous K J] (h : e.inverse = G) :
    (e.sheafCongr J K A).functor ≅ G.sheafPushforwardContinuous A K J := by
  subst h
  exact NatIso.ofComponents
    (fun F ↦ ObjectProperty.isoMk _ (Iso.refl _))
    (fun _ ↦ by
      ext1; ext1; ext X
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Natural isomorphism identifying `(Scheme.Etale.sheafEquivOver U A).functor` with
`(etaleSliceSheafEquiv U A).inverse`. -/
noncomputable def sheafEquivOverFunctorIsoEtaleSliceSheafEquivInverse :
    (Scheme.Etale.sheafEquivOver U A).functor ≅ (etaleSliceSheafEquiv U A).inverse :=
  sheafCongrFunctorIsoPushforward A ((S.smallEtaleTopology).over U) U.left.smallEtaleTopology
      (Scheme.Etale.overEquivalence U) (Scheme.Etale.overBackward U)
      (Scheme.Etale.overEquivalence_inverse U) ≪≫
    Functor.sheafPushforwardContinuousIso (overBackwardIsoEtaleLocalizationFunctor U) A
      U.left.smallEtaleTopology ((S.smallEtaleTopology).over U) ≪≫
    (sheafCongrInverseIsoPushforward A U.left.smallEtaleTopology ((S.smallEtaleTopology).over U)
      (etaleLocalizationEquiv U) (etaleLocalizationFunctor U)
      (Scheme.etaleLocalizationEquiv_functor U)).symm ≪≫
    eqToIso (congrArg Equivalence.inverse (Scheme.etaleSliceSheafEquiv_def U A).symm)

/-- Natural isomorphism identifying `(Scheme.Etale.sheafEquivOver U A).inverse` with
`(etaleSliceSheafEquiv U A).functor`. -/
noncomputable def sheafEquivOverInverseIsoEtaleSliceSheafEquivFunctor :
    (Scheme.Etale.sheafEquivOver U A).inverse ≅ (etaleSliceSheafEquiv U A).functor :=
  sheafCongrInverseIsoPushforward A ((S.smallEtaleTopology).over U) U.left.smallEtaleTopology
      (Scheme.Etale.overEquivalence U) (Scheme.Etale.overForward U)
      (Scheme.Etale.overEquivalence_functor U) ≪≫
    Functor.sheafPushforwardContinuousIso (overForwardIsoEtaleLocalizationInverse U) A
      ((S.smallEtaleTopology).over U) U.left.smallEtaleTopology ≪≫
    (sheafCongrFunctorIsoPushforward A U.left.smallEtaleTopology ((S.smallEtaleTopology).over U)
      (etaleLocalizationEquiv U) (etaleLocalizationInverse U)
      (Scheme.etaleLocalizationEquiv_inverse U)).symm ≪≫
    eqToIso (congrArg Equivalence.functor (Scheme.etaleSliceSheafEquiv_def U A).symm)

/-- Natural isomorphism identifying `Scheme.Etale.sheafRestrict U A` with
`S.smallEtaleTopology.overPullback A U ⋙ (etaleSliceSheafEquiv U A).inverse`. -/
noncomputable def sheafRestrictIsoEtaleSliceInverseOverPullback :
    Scheme.Etale.sheafRestrict U A ≅
      (S.smallEtaleTopology).overPullback A U ⋙ (etaleSliceSheafEquiv U A).inverse :=
  Functor.isoWhiskerLeft _ (sheafEquivOverFunctorIsoEtaleSliceSheafEquivInverse U A)

/-- Explicit sheaf-topos adjunction
`Scheme.Etale.sheafRestrict U A ⊣ U.hom.smallEtalePushforward A` for any coefficient category
`A`, induced directly from the site-level adjunction `overBackwardForgetAdjunction U`. -/
noncomputable def sheafRestrictAdjunction :
    Scheme.Etale.sheafRestrict U A ⊣ U.hom.smallEtalePushforward A :=
  have : (U.hom.smallEtaleBaseChange).IsContinuous
      S.smallEtaleTopology U.left.smallEtaleTopology :=
    Scheme.Hom.instIsContinuousSmallEtaleBaseChangeEtale (X := U.left) (Y := S) U.hom
  ((overBackwardForgetAdjunction U).sheafPushforwardContinuous (E := A)
    U.left.smallEtaleTopology S.smallEtaleTopology).ofNatIsoLeft
      (sheafRestrictIsoPushforwardOverBackwardForget U A).symm

/-- Definitional expansion of `sheafRestrictAdjunction`. -/
theorem sheafRestrictAdjunction_def :
    have : (U.hom.smallEtaleBaseChange).IsContinuous
        S.smallEtaleTopology U.left.smallEtaleTopology :=
      Scheme.Hom.instIsContinuousSmallEtaleBaseChangeEtale (X := U.left) (Y := S) U.hom
    sheafRestrictAdjunction U A =
      ((overBackwardForgetAdjunction U).sheafPushforwardContinuous (E := A)
        U.left.smallEtaleTopology S.smallEtaleTopology).ofNatIsoLeft
        (sheafRestrictIsoPushforwardOverBackwardForget U A).symm := by rfl

/-- Component of the unit of `sheafRestrictAdjunction U A` on sections over `W : S.Etaleᵒᵖ`. -/
@[simp, grind =]
theorem sheafRestrictAdjunction_unit_app_hom_app (F : Sheaf S.smallEtaleTopology A)
    (W : S.Etaleᵒᵖ) :
    ((sheafRestrictAdjunction U A).unit.app F).hom.app W =
      F.obj.map ((overBackwardForgetAdjunction U).counit.app W.unop).op := by
  rw [sheafRestrictAdjunction_def, Adjunction.ofNatIsoLeft_unit]
  simp only [Functor.id_obj, Functor.const_obj_obj, Functor.comp_obj,
    Scheme.Hom.smallEtalePushforward_obj_obj, Iso.symm_hom, NatTrans.comp_app,
    Functor.whiskerRight_app, ObjectProperty.FullSubcategory.comp_hom,
    Adjunction.sheafPushforwardContinuous_unit_app_hom_app,
    Functor.sheafPushforwardContinuous_map_hom_app,
    sheafRestrictIsoPushforwardOverBackwardForget_inv_app_hom_app, Opposite.op_unop]
  exact Category.comp_id _

/-- Component of the counit of `sheafRestrictAdjunction U A` on sections over
`V : U.left.Etaleᵒᵖ`. -/
@[simp, grind =]
theorem sheafRestrictAdjunction_counit_app_hom_app (G : Sheaf U.left.smallEtaleTopology A)
    (V : U.left.Etaleᵒᵖ) :
    ((sheafRestrictAdjunction U A).counit.app G).hom.app V =
      G.obj.map ((overBackwardForgetAdjunction U).unit.app V.unop).op := by
  rw [sheafRestrictAdjunction_def, Adjunction.ofNatIsoLeft_counit]
  simp only [Functor.id_obj, Functor.const_obj_obj, Functor.comp_obj, Iso.symm_inv,
    NatTrans.comp_app, Functor.whiskerLeft_app, ObjectProperty.FullSubcategory.comp_hom,
    sheafRestrictIsoPushforwardOverBackwardForget_hom_app_hom_app,
    Adjunction.sheafPushforwardContinuous_counit_app_hom_app, Opposite.op_unop]
  exact Category.id_comp _

/-- `Scheme.Etale.sheafRestrict U A` is always a left adjoint, without requiring sheafification or
limit hypotheses on `A`. -/
theorem isLeftAdjoint_sheafRestrict : (Scheme.Etale.sheafRestrict U A).IsLeftAdjoint :=
  (sheafRestrictAdjunction U A).isLeftAdjoint

/-- `Scheme.Etale.sheafRestrict U A` preserves all colimits that exist in the sheaf category. -/
theorem preservesColimitsOfSize_sheafRestrict :
    PreservesColimitsOfSize.{v', w'} (Scheme.Etale.sheafRestrict U A) :=
  (sheafRestrictAdjunction U A).leftAdjoint_preservesColimits

/-- `Scheme.Etale.sheafRestrict U A` preserves finite colimits for any coefficient category `A`.
-/
theorem preservesFiniteColimits_sheafRestrict :
    PreservesFiniteColimits (Scheme.Etale.sheafRestrict U A) :=
  have : PreservesColimitsOfSize.{0, 0} (Scheme.Etale.sheafRestrict U A) :=
    (sheafRestrictAdjunction U A).leftAdjoint_preservesColimits
  PreservesColimitsOfSize.preservesFiniteColimits _

/-- `Scheme.Etale.sheafRestrict U A` preserves limits of any shape `K` for which `A` has
`K`-limits. -/
theorem preservesLimitsOfShape_sheafRestrict (K : Type*) [Category* K] [HasLimitsOfShape K A] :
    PreservesLimitsOfShape K (Scheme.Etale.sheafRestrict U A) := by
  let e := Functor.isoWhiskerRight (sheafRestrictIsoPushforwardOverBackwardForget U A)
      (sheafToPresheaf U.left.smallEtaleTopology A) ≪≫
    (overBackwardForget U).sheafPushforwardContinuousCompSheafToPresheafIso A
      U.left.smallEtaleTopology S.smallEtaleTopology
  have : PreservesLimitsOfShape K
      (sheafToPresheaf S.smallEtaleTopology A ⋙
        (Functor.whiskeringLeft _ _ A).obj (overBackwardForget U).op) :=
    comp_preservesLimitsOfShape _ _
  have : PreservesLimitsOfShape K
      (Scheme.Etale.sheafRestrict U A ⋙ sheafToPresheaf U.left.smallEtaleTopology A) :=
    preservesLimitsOfShape_of_natIso e.symm
  exact preservesLimitsOfShape_of_reflects_of_preserves
    (Scheme.Etale.sheafRestrict U A) (sheafToPresheaf U.left.smallEtaleTopology A)

/-- `Scheme.Etale.sheafRestrict U A` preserves finite limits whenever `A` has finite limits. -/
theorem preservesFiniteLimits_sheafRestrict [HasFiniteLimits A] :
    PreservesFiniteLimits (Scheme.Etale.sheafRestrict U A) :=
  ⟨fun _ _ _ ↦ preservesLimitsOfShape_sheafRestrict U A _⟩

/-- Canonical natural isomorphism
`Scheme.Etale.sheafRestrict U A ≅ U.hom.smallEtalePullback A` obtained by uniqueness of left
adjoints to `U.hom.smallEtalePushforward A`. -/
noncomputable def sheafRestrictIsoSmallEtalePullback
    [(U.hom.smallEtalePushforward A).IsRightAdjoint] :
    Scheme.Etale.sheafRestrict U A ≅ U.hom.smallEtalePullback A :=
  (sheafRestrictAdjunction U A).leftAdjointUniq (U.hom.smallEtaleAdjunction A)

/-- Definitional characterization of `sheafRestrictIsoSmallEtalePullback`. -/
theorem sheafRestrictIsoSmallEtalePullback_def
    [(U.hom.smallEtalePushforward A).IsRightAdjoint] :
    sheafRestrictIsoSmallEtalePullback U A =
      (sheafRestrictAdjunction U A).leftAdjointUniq (U.hom.smallEtaleAdjunction A) := by rfl

/-- Along any étale morphism `U : S.Etale`, `U.hom.smallEtalePullback A` preserves finite limits
whenever `A` has finite limits (without requiring `AB5OfSize` or concreteness on `A`). -/
theorem preservesFiniteLimits_smallEtalePullback_of_etale [HasFiniteLimits A]
    [(U.hom.smallEtalePushforward A).IsRightAdjoint] :
    PreservesFiniteLimits (U.hom.smallEtalePullback A) :=
  have := preservesFiniteLimits_sheafRestrict U A
  preservesFiniteLimits_of_natIso (sheafRestrictIsoSmallEtalePullback U A)

/-- Along any étale morphism `U : S.Etale`, `U.hom.smallEtalePullback A` preserves finite
colimits whenever it exists. -/
theorem preservesFiniteColimits_smallEtalePullback_of_etale
    [(U.hom.smallEtalePushforward A).IsRightAdjoint] :
    PreservesFiniteColimits (U.hom.smallEtalePullback A) :=
  have := preservesFiniteColimits_sheafRestrict U A
  preservesFiniteColimits_of_natIso (sheafRestrictIsoSmallEtalePullback U A)

/-- Unit compatibility between `sheafRestrictAdjunction U A` and `U.hom.smallEtaleAdjunction A`. -/
theorem sheafRestrictAdjunction_unit_compat [(U.hom.smallEtalePushforward A).IsRightAdjoint]
    (F : Sheaf S.smallEtaleTopology A) :
    (sheafRestrictAdjunction U A).unit.app F ≫
        (U.hom.smallEtalePushforward A).map
          ((sheafRestrictIsoSmallEtalePullback U A).hom.app F) =
      (U.hom.smallEtaleAdjunction A).unit.app F :=
  (sheafRestrictAdjunction U A).unit_leftAdjointUniq_hom_app (U.hom.smallEtaleAdjunction A) F

/-- Counit compatibility between `sheafRestrictAdjunction U A` and `U.hom.smallEtaleAdjunction A`.
-/
theorem sheafRestrictAdjunction_counit_compat [(U.hom.smallEtalePushforward A).IsRightAdjoint]
    (G : Sheaf U.left.smallEtaleTopology A) :
    (sheafRestrictIsoSmallEtalePullback U A).inv.app ((U.hom.smallEtalePushforward A).obj G) ≫
        (sheafRestrictAdjunction U A).counit.app G =
      (U.hom.smallEtaleAdjunction A).counit.app G := by
  rw [sheafRestrictIsoSmallEtalePullback_def, Adjunction.leftAdjointUniq_inv_app,
    Adjunction.leftAdjointUniq_hom_app_counit]

/-- `homEquiv` compatibility between `sheafRestrictAdjunction U A` and
`U.hom.smallEtaleAdjunction A` along `sheafRestrictIsoSmallEtalePullback U A`. -/
theorem sheafRestrictAdjunction_homEquiv_compat [(U.hom.smallEtalePushforward A).IsRightAdjoint]
    (F : Sheaf S.smallEtaleTopology A) (G : Sheaf U.left.smallEtaleTopology A)
    (φ : (U.hom.smallEtalePullback A).obj F ⟶ G) :
    (U.hom.smallEtaleAdjunction A).homEquiv F G φ =
      (sheafRestrictAdjunction U A).homEquiv F G
        ((sheafRestrictIsoSmallEtalePullback U A).hom.app F ≫ φ) := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp,
    ← sheafRestrictAdjunction_unit_compat U A F, Category.assoc]

/-- Master compatibility theorem relating `Scheme.Etale.overForward U`,
`Scheme.Etale.overBackward U`, `(Scheme.Etale.overEquivalence U).symm.toAdjunction`,
`Scheme.Etale.sheafRestrict U A`, and `U.hom.smallEtaleAdjunction A`:
1. `homEquiv` compatibility between `U.hom.smallEtaleAdjunction A` and
   `sheafRestrictAdjunction U A`;
2. unit compatibility with `sheafRestrictIsoSmallEtalePullback U A`;
3. counit compatibility with `sheafRestrictIsoSmallEtalePullback U A`;
4. site-level `homEquiv` compatibility between
   `(Scheme.Etale.overEquivalence U).symm.toAdjunction.comp (CategoryTheory.Over.forgetAdjStar U)`
   and `overBackwardForgetAdjunction U`. -/
theorem overForward_overBackward_adjunction_compat
    [(U.hom.smallEtalePushforward A).IsRightAdjoint] :
    (∀ (F : Sheaf S.smallEtaleTopology A) (G : Sheaf U.left.smallEtaleTopology A)
        (φ : (U.hom.smallEtalePullback A).obj F ⟶ G),
      (U.hom.smallEtaleAdjunction A).homEquiv F G φ =
        (sheafRestrictAdjunction U A).homEquiv F G
          ((sheafRestrictIsoSmallEtalePullback U A).hom.app F ≫ φ)) ∧
    (∀ (F : Sheaf S.smallEtaleTopology A),
      (sheafRestrictAdjunction U A).unit.app F ≫
          (U.hom.smallEtalePushforward A).map
            ((sheafRestrictIsoSmallEtalePullback U A).hom.app F) =
        (U.hom.smallEtaleAdjunction A).unit.app F) ∧
    (∀ (G : Sheaf U.left.smallEtaleTopology A),
      (sheafRestrictIsoSmallEtalePullback U A).inv.app ((U.hom.smallEtalePushforward A).obj G) ≫
          (sheafRestrictAdjunction U A).counit.app G =
        (U.hom.smallEtaleAdjunction A).counit.app G) ∧
    (∀ (W : U.left.Etale) (V : S.Etale) (φ : (overBackwardForget U).obj W ⟶ V),
      (((Scheme.Etale.overEquivalence U).symm.toAdjunction.comp
          (CategoryTheory.Over.forgetAdjStar U)).homEquiv W V φ) ≫
          (overStarCompOverForwardIsoBaseChange U).hom.app V =
        (overBackwardForgetAdjunction U).homEquiv W V φ) :=
  ⟨sheafRestrictAdjunction_homEquiv_compat U A,
   sheafRestrictAdjunction_unit_compat U A,
   sheafRestrictAdjunction_counit_compat U A,
   overEquivalence_forgetAdjStar_homEquiv_compat U⟩

end ToposLevel

/-! ### 3. Contraction Composition, Covering Families, and Sieve Functoriality -/

section ContractionCovers

/-- A family `V : ι → CategoryTheory.Over U` covers the terminal object of the localized étale
site `(S.smallEtaleTopology).over U` iff the images of `V i` jointly cover `U.left`. -/
theorem coversTop_over_smallEtaleTopology_iff {S : Scheme.{u}} (U : S.Etale) {ι : Type*}
    (V : ι → CategoryTheory.Over U) :
    ((S.smallEtaleTopology).over U).CoversTop V ↔
      ∀ u : U.left, ∃ i, ∃ v : (V i).left.left, (V i).hom.left v = u := by
  have hT : IsTerminal (CategoryTheory.Over.mk (𝟙 U)) := CategoryTheory.Over.mkIdTerminal
  have hfrom (i : ι) : (hT.from (V i)).left = (V i).hom :=
    (Category.comp_id _).symm.trans (CategoryTheory.Over.w (hT.from (V i)))
  rw [GrothendieckTopology.coversTop_iff_of_isTerminal _ _ hT,
    ← Sieve.ofArrows_eq_ofObjects hT V (fun i ↦ hT.from (V i)),
    GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows,
    ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
  simp only [hfrom, Set.mem_iUnion, Set.mem_range]
  rfl

/-- `Scheme.Etale.overForward U` preserves and reflects `CoversTop`. -/
theorem overForward_coversTop_iff {S : Scheme.{u}} (U : S.Etale) {ι : Type*}
    (V : ι → CategoryTheory.Over U) :
    (smallEtaleTopology U.left).CoversTop (fun i ↦ (Scheme.Etale.overForward U).obj (V i)) ↔
      ((S.smallEtaleTopology).over U).CoversTop V := by
  rw [coversTop_smallEtaleTopology_iff, coversTop_over_smallEtaleTopology_iff]
  rfl

/-- `Scheme.Etale.overBackward U` preserves and reflects `CoversTop`. -/
theorem overBackward_coversTop_iff {S : Scheme.{u}} (U : S.Etale) {ι : Type*}
    (W : ι → U.left.Etale) :
    ((S.smallEtaleTopology).over U).CoversTop
        (fun i ↦ (Scheme.Etale.overBackward U).obj (W i)) ↔
      (smallEtaleTopology U.left).CoversTop W := by
  rw [coversTop_over_smallEtaleTopology_iff, coversTop_smallEtaleTopology_iff]
  rfl

/-- Arbitrary base change along `f : X ⟶ Y` preserves `CoversTop` on small étale sites. -/
theorem coversTop_smallEtaleBaseChange_of_coversTop {X Y : Scheme.{u}} (f : X ⟶ Y)
    {ι : Type*} {U : ι → Y.Etale} (hU : (smallEtaleTopology Y).CoversTop U) :
    (smallEtaleTopology X).CoversTop (fun i ↦ f.smallEtaleBaseChange.obj (U i)) := by
  rw [coversTop_smallEtaleTopology_iff] at hU ⊢
  intro x
  obtain ⟨i, u, hu⟩ := hU (f x)
  obtain ⟨z, _, hzx⟩ :=
    exists_preimage_of_isPullback (IsPullback.of_hasPullback (U i).hom f) u x hu
  refine ⟨i, (baseChangeObjIso f (U i)).inv z, ?_⟩
  change ((baseChangeObjIso f (U i)).inv ≫ (f.smallEtaleBaseChange.obj (U i)).hom) z = x
  rw [baseChangeObjIso_inv_hom]
  exact hzx

/-- Base change along a surjective scheme morphism `f : X ⟶ Y` preserves and reflects
`CoversTop` on small étale sites. -/
theorem surjective_etaleCover_baseChange_iff {X Y : Scheme.{u}} (f : X ⟶ Y) [Surjective f]
    {ι : Type*} (U : ι → Y.Etale) :
    (smallEtaleTopology X).CoversTop (fun i ↦ f.smallEtaleBaseChange.obj (U i)) ↔
      (smallEtaleTopology Y).CoversTop U := by
  refine ⟨fun hX ↦ ?_, fun hY ↦ coversTop_smallEtaleBaseChange_of_coversTop f hY⟩
  rw [coversTop_smallEtaleTopology_iff] at hX ⊢
  intro y
  obtain ⟨x, rfl⟩ := f.surjective y
  obtain ⟨i, z, hz⟩ := hX x
  refine ⟨i, pullback.fst (U i).hom f ((baseChangeObjIso f (U i)).hom z), ?_⟩
  change (pullback.fst (U i).hom f ≫ (U i).hom) ((baseChangeObjIso f (U i)).hom z) = f x
  rw [pullback.condition]
  change f (((baseChangeObjIso f (U i)).hom ≫ pullback.snd (U i).hom f) z) = f x
  rw [baseChangeObjIso_hom_snd]
  exact congrArg f hz

/-- Base change along any contraction `c : X ⟶ Y` preserves and reflects étale covering
families (`CoversTop`). -/
@[simp]
theorem contraction_etaleCover_baseChange_simp {X Y : Scheme.{u}} (c : X ⟶ Y)
    [Scheme.Hom.IsContraction c] {ι : Type*} (U : ι → Y.Etale) :
    (smallEtaleTopology X).CoversTop (fun i ↦ c.smallEtaleBaseChange.obj (U i)) ↔
      (smallEtaleTopology Y).CoversTop U :=
  surjective_etaleCover_baseChange_iff c U

/-- Base change along a composition `f ≫ g` has the same `CoversTop` behavior as iterated base
change `f.smallEtaleBaseChange (g.smallEtaleBaseChange _)`. -/
theorem smallEtaleBaseChangeComp_coversTop_iff {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {ι : Type*} (U : ι → Z.Etale) :
    (smallEtaleTopology X).CoversTop (fun i ↦ (f ≫ g).smallEtaleBaseChange.obj (U i)) ↔
      (smallEtaleTopology X).CoversTop
        (fun i ↦ f.smallEtaleBaseChange.obj (g.smallEtaleBaseChange.obj (U i))) := by
  rw [coversTop_smallEtaleTopology_iff, coversTop_smallEtaleTopology_iff]
  refine forall_congr' fun x ↦ exists_congr fun i ↦ ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · let e := ((Scheme.Hom.smallEtaleBaseChangeComp f g).app (U i))
    exact ⟨e.hom.left z,
      (congrArg (fun (φ : _ ⟶ X) ↦ φ z) (etaleHom_w e.hom)).trans hz⟩
  · let e := ((Scheme.Hom.smallEtaleBaseChangeComp f g).app (U i))
    exact ⟨e.inv.left z,
      (congrArg (fun (φ : _ ⟶ X) ↦ φ z) (etaleHom_w e.inv)).trans hz⟩

/-- Base change along a composition of two contractions `c ≫ d` preserves and reflects étale
covering families. -/
theorem contraction_comp_etaleCover_baseChange_simp {X Y Z : Scheme.{u}}
    (c : X ⟶ Y) (d : Y ⟶ Z) [Scheme.Hom.IsContraction c] [Scheme.Hom.IsContraction d]
    {ι : Type*} (U : ι → Z.Etale) :
    (smallEtaleTopology X).CoversTop (fun i ↦ (c ≫ d).smallEtaleBaseChange.obj (U i)) ↔
      (smallEtaleTopology Z).CoversTop U :=
  contraction_etaleCover_baseChange_simp (c ≫ d) U

/-- Iterated base change along two composable contractions preserves and reflects étale covering
families. -/
theorem contraction_iter_etaleCover_baseChange_iff {X Y Z : Scheme.{u}}
    (c : X ⟶ Y) (d : Y ⟶ Z) [Scheme.Hom.IsContraction c] [Scheme.Hom.IsContraction d]
    {ι : Type*} (U : ι → Z.Etale) :
    (smallEtaleTopology X).CoversTop
        (fun i ↦ c.smallEtaleBaseChange.obj (d.smallEtaleBaseChange.obj (U i))) ↔
      (smallEtaleTopology Z).CoversTop U := by
  rw [contraction_etaleCover_baseChange_simp c, contraction_etaleCover_baseChange_simp d]

/-- Covering-sieve preservation and reflection along base change by a surjective morphism
`f : X ⟶ Y`. -/
theorem mem_smallEtaleTopology_iff_functorPushforward_of_surjective {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Surjective f] {W : Y.Etale} (R : Sieve W) :
    Sieve.functorPushforward f.smallEtaleBaseChange R ∈
        smallEtaleTopology X (f.smallEtaleBaseChange.obj W) ↔
      R ∈ smallEtaleTopology Y W := by
  refine ⟨fun hX ↦ ?_, fun hY ↦
    (Scheme.Hom.coverPreserving_smallEtaleBaseChange_etale f).cover_preserve hY⟩
  rw [mem_smallEtaleTopology_iff] at hX ⊢
  intro w
  obtain ⟨x, hx⟩ := f.surjective (W.hom w)
  obtain ⟨z₀, hzw, _⟩ :=
    exists_preimage_of_isPullback (IsPullback.of_hasPullback W.hom f) w x hx.symm
  let z : (f.smallEtaleBaseChange.obj W).left := (baseChangeObjIso f W).inv z₀
  obtain ⟨Z, h, z₁, hh, hhz⟩ := hX z
  obtain ⟨V, g, k, hg, rfl⟩ := hh
  refine ⟨V, g, pullback.fst V.hom f ((baseChangeObjIso f V).hom (k.left z₁)), hg, ?_⟩
  have hcomm := baseChangeObjIso_map_left_fst f g
  calc
    g.left (pullback.fst V.hom f ((baseChangeObjIso f V).hom (k.left z₁)))
        = ((baseChangeObjIso f V).hom ≫ pullback.fst V.hom f ≫ g.left) (k.left z₁) := rfl
    _ = ((f.smallEtaleBaseChange.map g).left ≫ (baseChangeObjIso f W).hom ≫
          pullback.fst W.hom f) (k.left z₁) := by rw [← hcomm]
    _ = pullback.fst W.hom f ((baseChangeObjIso f W).hom
          ((k ≫ f.smallEtaleBaseChange.map g).left z₁)) := rfl
    _ = pullback.fst W.hom f ((baseChangeObjIso f W).hom z) := by rw [hhz]
    _ = pullback.fst W.hom f (((baseChangeObjIso f W).inv ≫ (baseChangeObjIso f W).hom) z₀) := rfl
    _ = pullback.fst W.hom f z₀ := by rw [Iso.inv_hom_id]; rfl
    _ = w := hzw

/-- Covering-sieve preservation and reflection along base change by a contraction `c : X ⟶ Y`. -/
@[simp, grind =]
theorem mem_smallEtaleTopology_iff_functorPushforward_of_isContraction {X Y : Scheme.{u}}
    (c : X ⟶ Y) [Scheme.Hom.IsContraction c] {W : Y.Etale} (R : Sieve W) :
    Sieve.functorPushforward c.smallEtaleBaseChange R ∈
        smallEtaleTopology X (c.smallEtaleBaseChange.obj W) ↔
      R ∈ smallEtaleTopology Y W :=
  mem_smallEtaleTopology_iff_functorPushforward_of_surjective c R

/-- Covering-sieve preservation and reflection along base change by a composition of two
contractions `c ≫ d`. -/
theorem mem_smallEtaleTopology_iff_functorPushforward_of_contraction_comp {X Y Z : Scheme.{u}}
    (c : X ⟶ Y) (d : Y ⟶ Z) [Scheme.Hom.IsContraction c] [Scheme.Hom.IsContraction d]
    {W : Z.Etale} (R : Sieve W) :
    Sieve.functorPushforward (c ≫ d).smallEtaleBaseChange R ∈
        smallEtaleTopology X ((c ≫ d).smallEtaleBaseChange.obj W) ↔
      R ∈ smallEtaleTopology Z W :=
  mem_smallEtaleTopology_iff_functorPushforward_of_isContraction (c ≫ d) R

/-- Arrow-family covering preservation and reflection under base change along a contraction. -/
theorem ofArrows_mem_smallEtaleTopology_baseChange_iff {X Y : Scheme.{u}} (c : X ⟶ Y)
    [Scheme.Hom.IsContraction c] {W : Y.Etale} {ι : Type*} {V : ι → Y.Etale}
    (g : ∀ i, V i ⟶ W) :
    Sieve.ofArrows _ (fun i ↦ c.smallEtaleBaseChange.map (g i)) ∈
        smallEtaleTopology X (c.smallEtaleBaseChange.obj W) ↔
      Sieve.ofArrows _ g ∈ smallEtaleTopology Y W := by
  rw [← Sieve.functorPushforward_ofArrows]
  exact mem_smallEtaleTopology_iff_functorPushforward_of_isContraction c (Sieve.ofArrows _ g)

/-- Arrow-family covering preservation and reflection under base change along a composition of two
contractions. -/
theorem ofArrows_mem_smallEtaleTopology_comp_baseChange_iff {X Y Z : Scheme.{u}}
    (c : X ⟶ Y) (d : Y ⟶ Z) [Scheme.Hom.IsContraction c] [Scheme.Hom.IsContraction d]
    {W : Z.Etale} {ι : Type*} {V : ι → Z.Etale} (g : ∀ i, V i ⟶ W) :
    Sieve.ofArrows _ (fun i ↦ (c ≫ d).smallEtaleBaseChange.map (g i)) ∈
        smallEtaleTopology X ((c ≫ d).smallEtaleBaseChange.obj W) ↔
      Sieve.ofArrows _ g ∈ smallEtaleTopology Z W :=
  ofArrows_mem_smallEtaleTopology_baseChange_iff (c ≫ d) g

/-- Local-isomorphism descent for étale sheaves on `Y` checked along any family `U` whose
contraction pullback covers `X`. -/
theorem isIso_iff_forall_isIso_sheafRestrict_baseChange {X Y : Scheme.{u}} (c : X ⟶ Y)
    [Scheme.Hom.IsContraction c] {ι : Type*} {U : ι → Y.Etale}
    (hcov : (smallEtaleTopology X).CoversTop (fun i ↦ c.smallEtaleBaseChange.obj (U i)))
    {A : Type u'} [Category.{w} A] {F G : Sheaf (smallEtaleTopology Y) A} (φ : F ⟶ G) :
    IsIso φ ↔ ∀ i, IsIso ((Scheme.Etale.sheafRestrict (U i) A).map φ) := by
  have hY : (smallEtaleTopology Y).CoversTop U :=
    (contraction_etaleCover_baseChange_simp c U).mp hcov
  exact Scheme.Etale.isIso_iff_forall_isIso_sheafRestrict_map
    ((coversTop_smallEtaleTopology_iff U).mp hY) φ

/-- Local-isomorphism descent for étale sheaves on `X` along a contraction pullback of an étale
cover `U` of `Y`. -/
theorem isIso_iff_forall_isIso_sheafRestrict_pullback_cover {X Y : Scheme.{u}} (c : X ⟶ Y)
    [Scheme.Hom.IsContraction c] {ι : Type*} {U : ι → Y.Etale}
    (hcov : (smallEtaleTopology Y).CoversTop U) {A : Type u'} [Category.{w} A]
    {F G : Sheaf (smallEtaleTopology X) A} (ψ : F ⟶ G) :
    IsIso ψ ↔
      ∀ i, IsIso ((Scheme.Etale.sheafRestrict (c.smallEtaleBaseChange.obj (U i)) A).map ψ) :=
  Scheme.Etale.isIso_iff_forall_isIso_sheafRestrict_map
    ((coversTop_smallEtaleTopology_iff _).mp
      ((contraction_etaleCover_baseChange_simp c U).mpr hcov)) ψ

/-- Local-isomorphism descent via `smallEtalePullback` along a cover whose contraction pullback
covers `X`. -/
theorem isIso_iff_forall_isIso_smallEtalePullback_of_contraction {X Y : Scheme.{u}} (c : X ⟶ Y)
    [Scheme.Hom.IsContraction c] {ι : Type*} {U : ι → Y.Etale}
    (hcov : (smallEtaleTopology X).CoversTop (fun i ↦ c.smallEtaleBaseChange.obj (U i)))
    {A : Type u'} [Category.{w} A]
    [∀ i, ((U i).hom.smallEtalePushforward A).IsRightAdjoint]
    {F G : Sheaf (smallEtaleTopology Y) A} (φ : F ⟶ G) :
    IsIso φ ↔ ∀ i, IsIso (((U i).hom.smallEtalePullback A).map φ) := by
  rw [isIso_iff_forall_isIso_sheafRestrict_baseChange c hcov φ]
  refine forall_congr' fun i ↦ ?_
  have hnat := (sheafRestrictIsoSmallEtalePullback (U i) A).hom.naturality φ
  rw [← isIso_comp_right_iff _ ((sheafRestrictIsoSmallEtalePullback (U i) A).hom.app G),
    hnat, isIso_comp_left_iff]

/-- For a universally closed quasi-separated contraction `c : X ⟶ Y` and any `U : Y.Etale`,
the base-change projection `pullback.fst U.hom c : pullback U.hom c ⟶ U.left` is a
contraction. -/
instance instIsContractionPullbackFstOfEtale {X Y : Scheme.{u}} (c : X ⟶ Y)
    [UniversallyClosed c] [QuasiSeparated c] [Scheme.Hom.IsContraction c] (U : Y.Etale) :
    Scheme.Hom.IsContraction (pullback.fst U.hom c) := by
  have : Flat U.hom := (Etale.iff_flat_and_formallyUnramified.mp U.prop).1
  exact Scheme.Hom.IsContraction.of_isPullback (IsPullback.of_hasPullback U.hom c).flip

/-- Over any étale cover `U : ι → Y.Etale` and universally closed quasi-separated contraction
`c : X ⟶ Y`, the base-changed family covers `X` and each projection
`pullback.fst (U i).hom c` is a contraction onto `(U i).left`. -/
theorem contraction_etaleCover_lift {X Y : Scheme.{u}} (c : X ⟶ Y)
    [UniversallyClosed c] [QuasiSeparated c] [Scheme.Hom.IsContraction c]
    {ι : Type*} (U : ι → Y.Etale) :
    ((smallEtaleTopology Y).CoversTop U ↔
        (smallEtaleTopology X).CoversTop (fun i ↦ c.smallEtaleBaseChange.obj (U i))) ∧
      (∀ i, Scheme.Hom.IsContraction (pullback.fst (U i).hom c) ∧
        (CategoryTheory.Comma.leftIso
          (c.smallEtaleBaseChangeCompForgetIso.app (U i))).hom ≫
            pullback.fst (U i).hom c ≫ (U i).hom =
          (c.smallEtaleBaseChange.obj (U i)).hom ≫ c) :=
  ⟨(contraction_etaleCover_baseChange_simp c U).symm, fun i ↦
    ⟨instIsContractionPullbackFstOfEtale c (U i),
      (congrArg ((baseChangeObjIso c (U i)).hom ≫ ·)
        (pullback.condition (f := (U i).hom) (g := c))).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ c) (baseChangeObjIso_hom_snd c (U i))))⟩⟩

/-- Transitivity of contraction-pulled-back étale covers using
`GrothendieckTopology.CoversTop.over`: if `U` covers `Y` and each `V i` covers `Over (U i)`, then
the composite family pulled back along a contraction `c : X ⟶ Y` covers `X`. -/
theorem contraction_over_transitivity_coversTop {X Y : Scheme.{u}} (c : X ⟶ Y)
    [Scheme.Hom.IsContraction c] {ι : Type*} {U : ι → Y.Etale}
    (hU : (smallEtaleTopology Y).CoversTop U)
    {ι' : ι → Type*} {V : (i : ι) → ι' i → CategoryTheory.Over (U i)}
    (hV : ∀ i, ((smallEtaleTopology Y).over (U i)).CoversTop (V i)) :
    (smallEtaleTopology X).CoversTop
      (fun (j : (i : ι) × ι' i) ↦ c.smallEtaleBaseChange.obj (V j.1 j.2).left) := by
  rw [contraction_etaleCover_baseChange_simp]
  exact hU.over hV

/-- Over a separably closed field `Ω`, if the contraction pullback of `U : ι → (Spec (.of Ω)).Etale`
covers `X`, then some component `U i` splits with a section over `Spec (.of Ω)`. -/
theorem sepClosed_contraction_etaleCover_splits {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} (c : X ⟶ Spec (.of Ω)) [Scheme.Hom.IsContraction c]
    {ι : Type*} {U : ι → (Spec (.of Ω)).Etale}
    (hcov : (smallEtaleTopology X).CoversTop (fun i ↦ c.smallEtaleBaseChange.obj (U i))) :
    ∃ i, Nonempty (Scheme.Etale.mk (𝟙 (Spec (.of Ω))) ⟶ U i) := by
  have hΩ := (contraction_etaleCover_baseChange_simp c U).mp hcov
  have hmem := hΩ (Scheme.Etale.mk (𝟙 (Spec (.of Ω))))
  have hsplit := mem_of_mem_smallEtaleTopology (𝟙 (Spec (.of Ω))) hmem (𝟙 _)
  obtain ⟨i, ⟨g⟩⟩ := hsplit
  exact ⟨i, ⟨g⟩⟩

end ContractionCovers

/-! ### 4. Concrete Non-Vacuity and Sharpness Examples -/

section Witnesses

open Polynomial

-- Positive nontrivial example over `ℚ`:
-- for `c := projectiveLine ℚ ↘ Spec (.of ℚ)` and the étale cover
-- `U := Spec (ℚ[X]/(X^2 + 1)) ⟶ Spec ℚ`, `U` covers `Spec ℚ`, the contraction base change
-- `c.smallEtaleBaseChange.obj (U ())` covers `projectiveLine ℚ`, the pullback projection onto
-- `Spec (ℚ[X]/(X^2 + 1))` is a contraction, `c` is a non-injective contraction, and
-- `overForward_overBackward_adjunction_compat` holds explicitly on `U ()`.
example :
    let p : ℚ[X] := Polynomial.X ^ 2 + 1
    let f : Spec (.of (AdjoinRoot p)) ⟶ Spec (.of ℚ) :=
      Spec.map (CommRingCat.ofHom (algebraMap ℚ (AdjoinRoot p)))
    Nontrivial (AdjoinRoot p) ∧
    ∃ (_ : Etale f),
      let c : projectiveLine ℚ ⟶ Spec (.of ℚ) := projectiveLine ℚ ↘ Spec (.of ℚ)
      let U : Unit → (Spec (.of ℚ)).Etale := fun _ ↦ Scheme.Etale.mk f
      Scheme.Hom.IsContraction c ∧
      ¬ Function.Injective c ∧
      ¬ IsIso c ∧
      (smallEtaleTopology (Spec (.of ℚ))).CoversTop U ∧
      (smallEtaleTopology (projectiveLine ℚ)).CoversTop
        (fun i ↦ c.smallEtaleBaseChange.obj (U i)) ∧
      Scheme.Hom.IsContraction (pullback.fst f c) ∧
      ((∀ (F : Sheaf (smallEtaleTopology (Spec (.of ℚ))) (Type 0))
          (G : Sheaf (smallEtaleTopology (U ()).left) (Type 0))
          (φ : ((U ()).hom.smallEtalePullback (Type 0)).obj F ⟶ G),
        ((U ()).hom.smallEtaleAdjunction (Type 0)).homEquiv F G φ =
          (sheafRestrictAdjunction (U ()) (Type 0)).homEquiv F G
            ((sheafRestrictIsoSmallEtalePullback (U ()) (Type 0)).hom.app F ≫ φ)) ∧
       (∀ (W : (U ()).left.Etale) (V : (Spec (.of ℚ)).Etale)
          (ψ : (overBackwardForget (U ())).obj W ⟶ V),
        (((Scheme.Etale.overEquivalence (U ())).symm.toAdjunction.comp
            (CategoryTheory.Over.forgetAdjStar (U ()))).homEquiv W V ψ) ≫
            (overStarCompOverForwardIsoBaseChange (U ())).hom.app V =
          (overBackwardForgetAdjunction (U ())).homEquiv W V ψ)) := by
  let p : ℚ[X] := Polynomial.X ^ 2 + 1
  have hp_eq : p = Polynomial.X ^ 2 - Polynomial.C (-1) := by
    simp only [p, sub_eq_add_neg, map_neg, neg_neg, Polynomial.C_1]
  have hp_monic : p.Monic := by
    rw [hp_eq]
    exact monic_X_pow_sub_C (-1) (by decide)
  have hp_sep : p.Separable := by
    rw [hp_eq]
    exact separable_X_pow_sub_C (-1) (by norm_num) (by norm_num)
  have het_alg : Algebra.Etale ℚ (AdjoinRoot p) := (hp_monic.etale_adjoinRoot_iff).mpr hp_sep
  let φ : CommRingCat.of ℚ ⟶ CommRingCat.of (AdjoinRoot p) :=
    CommRingCat.ofHom (algebraMap ℚ (AdjoinRoot p))
  let f : Spec (.of (AdjoinRoot p)) ⟶ Spec (.of ℚ) := Spec.map φ
  have het : Etale f := HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr het_alg)
  have hnt : Nontrivial (AdjoinRoot p) := by
    refine AdjoinRoot.nontrivial p ?_
    rw [hp_eq, degree_X_pow_sub_C (by decide) (-1)]
    decide
  let c : projectiveLine ℚ ⟶ Spec (.of ℚ) := projectiveLine ℚ ↘ Spec (.of ℚ)
  let U : Unit → (Spec (.of ℚ)).Etale := fun _ ↦ Scheme.Etale.mk f
  have hc : Scheme.Hom.IsContraction c := inferInstance
  have : IsProper c := Scheme.Hom.isProper_projectiveLine_over ℚ
  have hcovℚ : (smallEtaleTopology (Spec (.of ℚ))).CoversTop U := by
    rw [coversTop_smallEtaleTopology_iff]
    intro s
    obtain ⟨u⟩ : Nonempty (Spec (.of (AdjoinRoot p))) :=
      inferInstanceAs (Nonempty (PrimeSpectrum _))
    exact ⟨(), u, Subsingleton.elim _ s⟩
  have hcovP1 : (smallEtaleTopology (projectiveLine ℚ)).CoversTop
      (fun i ↦ c.smallEtaleBaseChange.obj (U i)) :=
    (contraction_etaleCover_baseChange_simp c U).mpr hcovℚ
  have hcompat := overForward_overBackward_adjunction_compat (U ()) (Type 0)
  exact ⟨hnt, het, hc,
    Scheme.Hom.not_injective_projectiveLine_over ℚ,
    Scheme.Hom.not_isIso_projectiveLine_over ℚ,
    hcovℚ, hcovP1, instIsContractionPullbackFstOfEtale c (U ()),
    ⟨hcompat.1, hcompat.2.2.2⟩⟩

-- Negative sharpness example over `ℚ`:
-- using the open affine chart `j := projectiveLine.polynomialChartι ℚ 0 : 𝔸¹_ℚ ⟶ ℙ¹_ℚ`
-- (which is étale and not surjective, hence not a contraction), the singleton family
-- `V := fun _ : Unit ↦ Scheme.Etale.mk j` has a base-change cover of `𝔸¹_ℚ`, yet `V` does NOT
-- cover `ℙ¹_ℚ`, demonstrating that `IsContraction` / `Surjective` is strictly required in
-- `contraction_etaleCover_baseChange_simp`.
example :
    let j : Spec (.of ℚ[X]) ⟶ projectiveLine ℚ := projectiveLine.polynomialChartι ℚ 0
    let V : Unit → (projectiveLine ℚ).Etale := fun _ ↦ Scheme.Etale.mk j
    Etale j ∧
    (smallEtaleTopology (Spec (.of ℚ[X]))).CoversTop
      (fun i ↦ j.smallEtaleBaseChange.obj (V i)) ∧
    ¬ (smallEtaleTopology (projectiveLine ℚ)).CoversTop V ∧
    ¬ Function.Surjective j ∧
    ¬ Scheme.Hom.IsContraction j := by
  let j : Spec (.of ℚ[X]) ⟶ projectiveLine ℚ := projectiveLine.polynomialChartι ℚ 0
  let V : Unit → (projectiveLine ℚ).Etale := fun _ ↦ Scheme.Etale.mk j
  have het : Etale j := inferInstance
  have hcovA1 : (smallEtaleTopology (Spec (.of ℚ[X]))).CoversTop
      (fun i ↦ j.smallEtaleBaseChange.obj (V i)) := by
    rw [coversTop_smallEtaleTopology_iff]
    intro x
    let Δ : Spec (.of ℚ[X]) ⟶ pullback j j := pullback.lift (𝟙 _) (𝟙 _) rfl
    refine ⟨(), (baseChangeObjIso j (V ())).inv (Δ x), ?_⟩
    change ((baseChangeObjIso j (V ())).inv ≫ (j.smallEtaleBaseChange.obj (V ())).hom) (Δ x) = x
    rw [baseChangeObjIso_inv_hom]
    change (Δ ≫ pullback.snd j j) x = x
    exact congrArg (fun (m : _ ⟶ Spec (.of ℚ[X])) ↦ m x) (pullback.lift_snd (𝟙 _) (𝟙 _) rfl)
  have hnotcovP1 : ¬ (smallEtaleTopology (projectiveLine ℚ)).CoversTop V := by
    rw [coversTop_smallEtaleTopology_iff]
    push Not
    refine ⟨projectiveLine.infinity ℚ, fun _ u hu ↦ ?_⟩
    exact projectiveLine.infinity_notMem_range_polynomialChartι ℚ ⟨u, hu⟩
  have hnotsurj : ¬ Function.Surjective j := fun hsurj ↦
    projectiveLine.infinity_notMem_range_polynomialChartι ℚ
      (hsurj (projectiveLine.infinity ℚ))
  have hnotc : ¬ Scheme.Hom.IsContraction j := fun hc ↦
    hnotsurj hc.isQuotientMap.surjective
  exact ⟨het, hcovA1, hnotcovP1, hnotsurj, hnotc⟩

end Witnesses

end PaperLib.CategoryTheory.Topos.Etale
