/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.LerayComparison.SliceLocalization
public import PaperLib.AlgebraicGeometry.Cohomology.ProjBundle.EtaleFilteredLimit
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite

import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Small Étale Slice Restriction, Pullback Identification, and Cohomology Naturality

Following M. Artin, A. Grothendieck, and J.-L. Verdier (*Théorie des topos et cohomologie étale
des schémas (SGA 4)*, Lecture Notes in Math. 269, Springer, 1972, Exposés III–IV) and J. S. Milne
(*Étale Cohomology*, Princeton Univ. Press, 1980, Ch. II–III), this module establishes under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for any scheme `X` and any
étale `X`-scheme `U : X.Etale`:

1. **Local Vanishing Criterion (`isZero_presheafToSheaf_of_locally_zero`)**:
   an abelian presheaf whose sections all vanish locally on a Grothendieck topology has zero
   sheafification.
2. **Pullback vs. Slice Restriction (`smallEtaleSliceSiteAdj`, `smallEtaleSliceRestrictAdj`,
   `smallEtalePullbackIsoSliceRestrict`, `smallEtalePullbackMuIso`)**:
   proves that `U.hom^* : EtaleAbSheaf X ⥤ EtaleAbSheaf U.left` is canonically isomorphic to
   `smallEtaleSliceRestrict X U AddCommGrpCat`, and deduces `U.hom^* (μ_{n, X}) ≅ μ_{n, U.left}`.
3. **Naturality of Small-Étale Cohomology Localization (`etaleH'AddEquivPullbackH`,
   `etaleH'AddEquivPullbackH_naturality`)**:
   identifies `F.H' q U ≃+ H^q_ét(U.left, U.hom^* F)` naturally along every morphism `f : V ⟶ U`
   in `X.Etale` with the pullback map `smallEtaleHMap f.left` and pullback-composition isomorphism.
-/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory CategoryTheory.Limits Opposite
open PaperLib.AlgebraicGeometry.Cohomology PaperLib.EtaleCohomology
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite
open TauCeti.AlgebraicGeometry.Scheme TauCeti.CategoryTheory
open scoped PaperLib.AlgebraicGeometry.Cohomology PaperLib.EtaleCohomology

namespace PaperLib.NumberTheory.Iwasawa.EtaleDim.SliceEtalePullback

universe u

attribute [local instance low] AlgebraicGeometry.Scheme.instAbelianSheafEtaleSmallEtaleTopology

private def mkZMap {A : AddCommGrpCat.{u}} (a : A) :
    AddCommGrpCat.of (ULift.{u} ℤ) ⟶ A :=
  AddCommGrpCat.ofHom
    { toFun := fun n ↦ n.down • a
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp [add_zsmul] }

/-- **Local vanishing implies zero sheafification**: on any Grothendieck site `(C, J)`, if every
section of an abelian presheaf `P` vanishes on a `J`-covering sieve, then its sheafification
`(presheafToSheaf J AddCommGrpCat).obj P` is zero. -/
theorem isZero_presheafToSheaf_of_locally_zero {C : Type*} [Category.{u} C]
    {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{u}]
    (P : Cᵒᵖ ⥤ AddCommGrpCat.{u})
    (hP : ∀ (X : C) (x : P.obj (op X)),
      ∃ S : Sieve X, S ∈ J X ∧ ∀ ⦃Y : C⦄ (f : Y ⟶ X), S f → (P.map f.op).hom x = 0) :
    Limits.IsZero ((presheafToSheaf J AddCommGrpCat.{u}).obj P) := by
  let sh := presheafToSheaf J AddCommGrpCat.{u}
  let adj := sheafificationAdjunction J AddCommGrpCat.{u}
  rw [Limits.IsZero.iff_id_eq_zero]
  apply (adj.homEquiv P (sh.obj P)).injective
  have hzero : adj.homEquiv P (sh.obj P) 0 = 0 := by
    rw [Adjunction.homEquiv_unit, Functor.map_zero, Limits.comp_zero]
  rw [Adjunction.homEquiv_id, hzero]
  refine NatTrans.ext (funext fun X ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ ?_))
  obtain ⟨S, hS, hSx⟩ := hP X.unop x
  let G := sh.obj P
  let s : G.obj.obj X := ((CategoryTheory.toSheafify J P).app X).hom x
  have hsep : mkZMap s = mkZMap (0 : G.obj.obj X) :=
    ((G.property (AddCommGrpCat.of (ULift.{u} ℤ))) S hS).isSeparatedFor.ext fun Y f hf ↦
      AddCommGrpCat.hom_ext (AddMonoidHom.ext fun n ↦ by
        have hs0 : (G.obj.map f.op).hom s = 0 := by
          change ((CategoryTheory.toSheafify J P).app X ≫ G.obj.map f.op).hom x = 0
          rw [← (CategoryTheory.toSheafify J P).naturality f.op]
          change ((CategoryTheory.toSheafify J P).app (op Y)).hom ((P.map f.op).hom x) = 0
          rw [hSx f hf, map_zero]
        change (G.obj.map f.op).hom (n.down • s) = (G.obj.map f.op).hom (n.down • 0)
        rw [map_zsmul, map_zsmul, hs0, map_zero])
  have h1 := ConcreteCategory.congr_hom hsep ⟨1⟩
  change (1 : ℤ) • s = (1 : ℤ) • (0 : G.obj.obj X) at h1
  rw [one_zsmul, one_zsmul] at h1
  exact h1

/-- Equality of underlying presheaves for `smallEtaleSliceRestrict X U` and whiskering along
`etaleLocalizationFunctor U ⋙ Over.forget U`. -/
theorem smallEtaleSliceRestrict_comp_sheafToPresheaf_eq (X : Scheme.{u}) (U : X.Etale) :
    smallEtaleSliceRestrict X U AddCommGrpCat.{u} ⋙
        sheafToPresheaf U.left.smallEtaleTopology AddCommGrpCat.{u} =
      sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙
        (Functor.whiskeringLeft U.left.Etaleᵒᵖ X.Etaleᵒᵖ AddCommGrpCat.{u}).obj
          (X.etaleLocalizationFunctor U ⋙ Over.forget U).op := by
  have h1 : ((X.etaleLocalizationEquiv U).sheafCongr U.left.smallEtaleTopology
        (X.smallEtaleTopology.over U) AddCommGrpCat.{u}).inverse ⋙
        sheafToPresheaf U.left.smallEtaleTopology AddCommGrpCat.{u} =
      sheafToPresheaf (X.smallEtaleTopology.over U) AddCommGrpCat.{u} ⋙
        (Functor.whiskeringLeft U.left.Etaleᵒᵖ (Over U)ᵒᵖ AddCommGrpCat.{u}).obj
          (X.etaleLocalizationEquiv U).functor.op := rfl
  change (X.smallEtaleTopology.overPullback AddCommGrpCat.{u} U ⋙
      (X.etaleSliceSheafEquiv U AddCommGrpCat.{u}).inverse) ⋙ _ = _
  rw [X.etaleSliceSheafEquiv_def U AddCommGrpCat.{u}, Functor.assoc, h1,
    X.etaleLocalizationEquiv_functor]
  rfl

/-- Adjunction between the forgetful functor `U.left.Etale ⥤ X.Etale` and base change along
`U.hom : U.left ⟶ X`. -/
@[expose] def smallEtaleSliceSiteAdj (X : Scheme.{u}) (U : X.Etale) :
    X.etaleLocalizationFunctor U ⋙ Over.forget U ⊣ U.hom.smallEtaleBaseChange :=
  let toF (A : U.left.Etale) (W : X.Etale)
      (h : (X.etaleLocalizationFunctor U ⋙ Over.forget U).obj A ⟶ W) :
      A ⟶ U.hom.smallEtaleBaseChange.obj W :=
    MorphismProperty.Over.homMk
      (pullback.lift A.hom h.left (MorphismProperty.Over.w h).symm ≫
        (smallEtaleBaseChangeIsoPullback U.hom W).inv)
      (by
        rw [Category.assoc, ← smallEtaleBaseChangeIsoPullback_hom_fst U.hom W,
          Iso.inv_hom_id_assoc]
        exact pullback.lift_fst _ _ _)
  let invF (A : U.left.Etale) (W : X.Etale) (g : A ⟶ U.hom.smallEtaleBaseChange.obj W) :
      (X.etaleLocalizationFunctor U ⋙ Over.forget U).obj A ⟶ W :=
    MorphismProperty.Over.homMk (g.left ≫ smallEtaleBaseChangeProj U.hom W) (by
      change (g.left ≫ smallEtaleBaseChangeProj U.hom W) ≫ W.hom = A.hom ≫ U.hom
      rw [Category.assoc, smallEtaleBaseChangeProj_comp_hom, ← Category.assoc,
        MorphismProperty.Over.w g])
  have hproj : ∀ (A : U.left.Etale) (W : X.Etale)
      (h : (X.etaleLocalizationFunctor U ⋙ Over.forget U).obj A ⟶ W),
      (toF A W h).left ≫ smallEtaleBaseChangeProj U.hom W = h.left := fun A W h ↦ by
    change (pullback.lift A.hom h.left (MorphismProperty.Over.w h).symm ≫
        (smallEtaleBaseChangeIsoPullback U.hom W).inv) ≫
      smallEtaleBaseChangeProj U.hom W = h.left
    have hinv : (smallEtaleBaseChangeIsoPullback U.hom W).inv ≫
        smallEtaleBaseChangeProj U.hom W = pullback.snd U.hom W.hom :=
      (Iso.inv_comp_eq _).mpr (smallEtaleBaseChangeIsoPullback_hom_snd U.hom W).symm
    rw [Category.assoc, hinv]
    exact pullback.lift_snd _ _ _
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A W ↦
        { toFun := toF A W
          invFun := invF A W
          left_inv := fun h ↦ MorphismProperty.Over.Hom.ext (hproj A W h)
          right_inv := fun g ↦ smallEtaleBaseChange_hom_ext U.hom
            (hproj A W (invF A W g)) }
      homEquiv_naturality_left_symm := fun f g ↦
        MorphismProperty.Over.Hom.ext (Category.assoc _ _ _)
      homEquiv_naturality_right := fun {A W₁ W₂} h k ↦ smallEtaleBaseChange_hom_ext U.hom (by
        have hL : (toF A W₂ (h ≫ k)).left ≫ smallEtaleBaseChangeProj U.hom W₂ =
            h.left ≫ k.left := hproj A W₂ (h ≫ k)
        have hR : ((toF A W₁ h ≫ U.hom.smallEtaleBaseChange.map k).left) ≫
            smallEtaleBaseChangeProj U.hom W₂ = h.left ≫ k.left := by
          change ((toF A W₁ h).left ≫ (U.hom.smallEtaleBaseChange.map k).left) ≫
            smallEtaleBaseChangeProj U.hom W₂ = h.left ≫ k.left
          rw [Category.assoc, smallEtaleBaseChange_map_proj, ← Category.assoc, hproj A W₁ h]
          rfl
        change (toF A W₂ (h ≫ k)).left ≫ smallEtaleBaseChangeProj U.hom W₂ =
          (toF A W₁ h ≫ U.hom.smallEtaleBaseChange.map k).left ≫ smallEtaleBaseChangeProj U.hom W₂
        exact hL.trans hR.symm) }

/-- Adjunction `smallEtaleSliceRestrict X U ⊣ smallEtalePushforward U.hom` on small étale
abelian sheaves. -/
@[expose] def smallEtaleSliceRestrictAdj (X : Scheme.{u}) (U : X.Etale) :
    smallEtaleSliceRestrict X U AddCommGrpCat.{u} ⊣
      smallEtalePushforward U.hom AddCommGrpCat.{u} :=
  ((smallEtaleSliceSiteAdj X U).op.whiskerLeft AddCommGrpCat.{u}).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (fullyFaithfulSheafToPresheaf U.left.smallEtaleTopology AddCommGrpCat.{u})
    (eqToIso (smallEtaleSliceRestrict_comp_sheafToPresheaf_eq X U).symm)
    (Iso.refl _)

/-- Canonical natural isomorphism `U.hom^* ≅ smallEtaleSliceRestrict X U` for any `U : X.Etale`. -/
@[expose] def smallEtalePullbackIsoSliceRestrict (X : Scheme.{u}) (U : X.Etale) :
    smallEtalePullback AddCommGrpCat.{u} U.hom ≅
      smallEtaleSliceRestrict X U AddCommGrpCat.{u} :=
  (smallEtaleAdjunction AddCommGrpCat.{u} U.hom).leftAdjointUniq
    (smallEtaleSliceRestrictAdj X U)

private lemma smallEtaleSliceSiteAdj_counit_left (X : Scheme.{u}) (U W : X.Etale) :
    ((smallEtaleSliceSiteAdj X U).counit.app W).left = smallEtaleBaseChangeProj U.hom W := by
  have h := (smallEtaleSliceSiteAdj X U).homEquiv_counit (U.hom.smallEtaleBaseChange.obj W) W (𝟙 _)
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  rw [← h]
  exact Category.id_comp (smallEtaleBaseChangeProj U.hom W)

private lemma smallEtaleSliceRestrictAdj_unit_app_app (X : Scheme.{u}) (U : X.Etale)
    (F : EtaleAbSheaf X) (W : X.Etale) :
    ((smallEtaleSliceRestrictAdj X U).unit.app F).hom.app (op W) =
      F.obj.map ((smallEtaleSliceSiteAdj X U).counit.app W).op ≫
        eqToHom (smallEtaleSliceRestrict_obj_obj X U F
          (op (U.hom.smallEtaleBaseChange.obj W))).symm := by
  have h1 := Adjunction.map_restrictFullyFaithful_unit_app
    ((smallEtaleSliceSiteAdj X U).op.whiskerLeft AddCommGrpCat.{u})
    (fullyFaithfulSheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (fullyFaithfulSheafToPresheaf U.left.smallEtaleTopology AddCommGrpCat.{u})
    (L := smallEtaleSliceRestrict X U AddCommGrpCat.{u})
    (R := smallEtalePushforward U.hom AddCommGrpCat.{u})
    (eqToIso (smallEtaleSliceRestrict_comp_sheafToPresheaf_eq X U).symm) (Iso.refl _) F
  have h2 := congrArg (fun η ↦ η.app (op W)) h1
  change ((smallEtaleSliceRestrictAdj X U).unit.app F).hom.app (op W) =
    (𝟙 (F.obj.obj (op W)) ≫ F.obj.map ((smallEtaleSliceSiteAdj X U).counit.app W).op) ≫
      (((eqToHom (smallEtaleSliceRestrict_comp_sheafToPresheaf_eq X U).symm).app F).app
        (op (U.hom.smallEtaleBaseChange.obj W))) ≫ 𝟙 _ at h2
  rw [Category.id_comp, Category.comp_id] at h2
  refine h2.trans (congrArg (F.obj.map _ ≫ ·) ?_)
  rw [eqToHom_app, eqToHom_app]

/-- Canonical isomorphism `U.hom^* (muEtaleSheaf X n) ≅ muEtaleSheaf U.left n` for any étale
`X`-scheme `U : X.Etale`. -/
@[expose] def smallEtalePullbackMuIso (X : Scheme.{u}) (U : X.Etale) (n : ℕ) :
    (smallEtalePullback AddCommGrpCat.{u} U.hom).obj (muEtaleSheaf X n) ≅
      muEtaleSheaf U.left n :=
  let hV (V : U.left.Etaleᵒᵖ) :
      ((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).obj (muEtaleSheaf X n)).obj.obj V =
        (muEtaleSheaf U.left n).obj.obj V :=
    smallEtaleSliceRestrict_obj_obj X U (muEtaleSheaf X n) V
  let eSlice : (smallEtaleSliceRestrict X U AddCommGrpCat.{u}).obj (muEtaleSheaf X n) ≅
      muEtaleSheaf U.left n :=
    ObjectProperty.isoMk _ <| NatIso.ofComponents (fun V ↦ eqToIso (hV V))
      fun {V₁ V₂} φ ↦ by
        rw [smallEtaleSliceRestrict_obj_map]
        have h2 : eqToHom (smallEtaleSliceRestrict_obj_obj X U (muEtaleSheaf X n) V₂).symm ≫
            eqToHom (hV V₂) =
            eqToHom (rfl : (muEtaleSheaf X n).obj.obj
              (op (Scheme.Etale.mk (V₂.unop.hom ≫ U.hom))) =
              (muEtaleSheaf U.left n).obj.obj V₂) :=
          eqToHom_trans _ _
        refine (Category.assoc _ _ _).trans <| (congrArg (eqToHom _ ≫ ·) <|
          (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) h2).trans <| by
            rw [eqToHom_refl]
            exact Category.comp_id _).trans rfl
  ((smallEtalePullbackIsoSliceRestrict X U).app (muEtaleSheaf X n)) ≪≫ eSlice

section SliceCohomologyPullback

/-- Extension-by-zero functor `EtaleAbSheaf U.left ⥤ EtaleAbSheaf X` left adjoint to slice
restriction `smallEtaleSliceRestrict X U`. -/
@[expose] def sliceExtLeft (X : Scheme.{u}) (U : X.Etale) :
    EtaleAbSheaf U.left ⥤ EtaleAbSheaf X :=
  (X.etaleSliceSheafEquiv U AddCommGrpCat.{u}).functor ⋙
    (Over.forget U).sheafPullback AddCommGrpCat.{u}
      (X.smallEtaleTopology.over U) X.smallEtaleTopology

/-- Adjunction `sliceExtLeft X U ⊣ smallEtaleSliceRestrict X U`. -/
@[expose] def sliceExtAdj (X : Scheme.{u}) (U : X.Etale) :
    sliceExtLeft X U ⊣ smallEtaleSliceRestrict X U AddCommGrpCat.{u} :=
  ((X.etaleSliceSheafEquiv U AddCommGrpCat.{u}).toAdjunction).comp
    ((Over.forget U).sheafAdjunctionContinuous AddCommGrpCat.{u}
      (X.smallEtaleTopology.over U) X.smallEtaleTopology)

/-- Adjunction `sliceExtLeft X U ⊣ smallEtalePullback U.hom`. -/
@[expose] def sliceExtPullbackAdj (X : Scheme.{u}) (U : X.Etale) :
    sliceExtLeft X U ⊣ smallEtalePullback AddCommGrpCat.{u} U.hom :=
  (sliceExtAdj X U).ofNatIsoRight (smallEtalePullbackIsoSliceRestrict X U).symm

/-- Exactness of `sliceExtLeft X U` (preserves finite limits and finite colimits). -/
theorem sliceExtLeft_exact (X : Scheme.{u}) (U : X.Etale) :
    PreservesFiniteLimits (sliceExtLeft X U) ∧ PreservesFiniteColimits (sliceExtLeft X U) := by
  have : PreservesFiniteLimits ((X.etaleSliceSheafEquiv U AddCommGrpCat.{u}).functor) :=
    inferInstance
  have : PreservesFiniteColimits ((X.etaleSliceSheafEquiv U AddCommGrpCat.{u}).functor) :=
    inferInstance
  have := ((Over.forget U).sheafAdjunctionContinuous AddCommGrpCat.{u}
    (X.smallEtaleTopology.over U) X.smallEtaleTopology).leftAdjoint_preservesColimits.{0, 0}
  have : PreservesFiniteColimits ((Over.forget U).sheafPullback AddCommGrpCat.{u}
      (X.smallEtaleTopology.over U) X.smallEtaleTopology) := inferInstance
  exact ⟨comp_preservesFiniteLimits _ _, comp_preservesFiniteColimits _ _⟩

/-- Canonical terminal object `𝟙 Y : Y.Etale` on the small étale site of `Y`. -/
@[expose] def etaleIdObj (Y : Scheme.{u}) : Y.Etale := Scheme.Etale.mk (𝟙 Y)

/-- Structure morphism of `etaleIdObj Y`. -/
@[simp] theorem etaleIdObj_hom (Y : Scheme.{u}) : (etaleIdObj Y).hom = 𝟙 Y := rfl

/-- `etaleIdObj Y` is terminal in `Y.Etale`. -/
@[expose] def isTerminalEtaleIdObj (Y : Scheme.{u}) : IsTerminal (etaleIdObj Y) :=
  IsTerminal.ofUniqueHom (fun W ↦ MorphismProperty.Over.homMk W.hom (Category.comp_id _))
    (fun _ m ↦ MorphismProperty.Over.Hom.ext
      ((MorphismProperty.Over.w m).trans (Category.comp_id _).symm))

/-- Canonical isomorphism `Scheme.Etale.mk ((etaleIdObj U.left).hom ≫ U.hom) ≅ U`. -/
@[expose] def etaleMkIdIso (X : Scheme.{u}) (U : X.Etale) :
    Scheme.Etale.mk ((etaleIdObj U.left).hom ≫ U.hom) ≅ U where
  hom := MorphismProperty.Over.homMk (𝟙 U.left) (by
    change 𝟙 U.left ≫ U.hom = 𝟙 U.left ≫ U.hom; rfl)
  inv := MorphismProperty.Over.homMk (𝟙 U.left) (by
    change 𝟙 U.left ≫ (𝟙 U.left ≫ U.hom) = U.hom
    rw [Category.id_comp, Category.id_comp])
  hom_inv_id := MorphismProperty.Over.Hom.ext (Category.id_comp _)
  inv_hom_id := MorphismProperty.Over.Hom.ext (Category.id_comp _)

/-- Canonical morphism `ℤ_{U.left} ⟶ (freeYonedaSheaf U)|_{U.left}` sending `1` to the universal
section over `U`. -/
@[expose] def sliceUnitToFreeYoneda (X : Scheme.{u}) (U : X.Etale) :
    (constantSheaf U.left.smallEtaleTopology AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
      (smallEtaleSliceRestrict X U AddCommGrpCat.{u}).obj
        ((freeYonedaSheafFunctor X.smallEtaleTopology).obj U) :=
  let ZU := (freeYonedaSheafFunctor X.smallEtaleTopology).obj U
  let sU : ZU.obj.obj (op U) := freeYonedaSheafSectionsEquiv X.smallEtaleTopology U ZU (𝟙 ZU)
  let sTop : ((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).obj ZU).obj.obj
      (op (etaleIdObj U.left)) :=
    (eqToHom (smallEtaleSliceRestrict_obj_obj X U ZU (op (etaleIdObj U.left))).symm).hom
      ((ZU.obj.map (etaleMkIdIso X U).hom.op).hom sU)
  ((constantSheafAdj U.left.smallEtaleTopology AddCommGrpCat.{u}
    (isTerminalEtaleIdObj U.left)).homEquiv _ _).symm
    (AddCommGrpCat.ofHom
      { toFun := fun n ↦ n.down • sTop
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp [add_zsmul] })

/-- Canonical isomorphism `u_! ℤ_{U.left} ≅ ℤ_{h_U}` identifying extension by zero of the constant
sheaf `ℤ` with the free abelian sheaf on the representable presheaf `U`. -/
@[expose] def sliceExtConstIsoFreeYoneda (X : Scheme.{u}) (U : X.Etale) :
    (sliceExtLeft X U).obj ((constantSheaf U.left.smallEtaleTopology AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))) ≅
      (freeYonedaSheafFunctor X.smallEtaleTopology).obj U := by
  let ZU := (freeYonedaSheafFunctor X.smallEtaleTopology).obj U
  let cU := (constantSheaf U.left.smallEtaleTopology AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))
  let h : (sliceExtLeft X U).obj cU ⟶ ZU :=
    ((sliceExtAdj X U).homEquiv cU ZU).symm (sliceUnitToFreeYoneda X U)
  have hIso : IsIso h := by
    rw [isIso_iff_coyoneda_map_bijective]
    intro F
    have hcomp : (fun g : ZU ⟶ F ↦ h ≫ g) =
        ((sliceExtAdj X U).homEquiv cU F).symm ∘
        ((constantSheafAdj U.left.smallEtaleTopology AddCommGrpCat.{u}
          (isTerminalEtaleIdObj U.left)).homEquiv _ _).symm ∘
        (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm ∘
        (eqToHom (smallEtaleSliceRestrict_obj_obj X U F (op (etaleIdObj U.left))).symm).hom ∘
        (F.obj.map (etaleMkIdIso X U).hom.op).hom ∘
        (freeYonedaSheafSectionsEquiv X.smallEtaleTopology U F) := by
      funext g
      apply ((sliceExtAdj X U).homEquiv cU F).injective
      apply ((constantSheafAdj U.left.smallEtaleTopology AddCommGrpCat.{u}
        (isTerminalEtaleIdObj U.left)).homEquiv _ _).injective
      apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
      simp only [Function.comp_apply, Equiv.apply_symm_apply, AddEquiv.apply_symm_apply]
      rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply,
        Adjunction.homEquiv_naturality_right]
      dsimp only [sliceUnitToFreeYoneda]
      rw [Equiv.apply_symm_apply]
      change (((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).map g).hom.app
        (op (etaleIdObj U.left))).hom
        ((1 : ℤ) • (eqToHom (smallEtaleSliceRestrict_obj_obj X U ZU
          (op (etaleIdObj U.left))).symm).hom
          ((ZU.obj.map (etaleMkIdIso X U).hom.op).hom
            (freeYonedaSheafSectionsEquiv X.smallEtaleTopology U ZU (𝟙 ZU)))) = _
      rw [one_zsmul, smallEtaleSliceRestrict_map_hom_app]
      have hcancel : (eqToHom (smallEtaleSliceRestrict_obj_obj X U ZU
            (op (etaleIdObj U.left))).symm ≫
          eqToHom (smallEtaleSliceRestrict_obj_obj X U ZU (op (etaleIdObj U.left))) ≫
          g.hom.app (op (Scheme.Etale.mk ((etaleIdObj U.left).hom ≫ U.hom))) ≫
          eqToHom (smallEtaleSliceRestrict_obj_obj X U F (op (etaleIdObj U.left))).symm) =
          g.hom.app (op (Scheme.Etale.mk ((etaleIdObj U.left).hom ≫ U.hom))) ≫
          eqToHom (smallEtaleSliceRestrict_obj_obj X U F (op (etaleIdObj U.left))).symm := by
        simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      change ((eqToHom (smallEtaleSliceRestrict_obj_obj X U ZU (op (etaleIdObj U.left))).symm ≫
          eqToHom (smallEtaleSliceRestrict_obj_obj X U ZU (op (etaleIdObj U.left))) ≫
          g.hom.app (op (Scheme.Etale.mk ((etaleIdObj U.left).hom ≫ U.hom))) ≫
          eqToHom (smallEtaleSliceRestrict_obj_obj X U F (op (etaleIdObj U.left))).symm).hom) _ = _
      rw [hcancel]
      simp only [ConcreteCategory.comp_apply]
      congr 1
      have hnat := ConcreteCategory.congr_hom (g.hom.naturality (etaleMkIdIso X U).hom.op)
        (freeYonedaSheafSectionsEquiv X.smallEtaleTopology U ZU (𝟙 ZU))
      refine hnat.trans (congrArg (F.obj.map (etaleMkIdIso X U).hom.op).hom ?_)
      change (g.hom.app (op U)).hom
        (freeYonedaSheafSectionsEquiv X.smallEtaleTopology U ZU (𝟙 ZU)) = _
      rw [← freeYonedaSheafSectionsEquiv_naturality_right, Category.id_comp]
    rw [hcomp]
    have hb1 := (freeYonedaSheafSectionsEquiv X.smallEtaleTopology U F).bijective
    have hb2 := (ConcreteCategory.isIso_iff_bijective (F.obj.map (etaleMkIdIso X U).hom.op)).mp
      inferInstance
    have hb3 := (ConcreteCategory.isIso_iff_bijective
      (eqToHom (smallEtaleSliceRestrict_obj_obj X U F (op (etaleIdObj U.left))).symm)).mp
      inferInstance
    exact ((sliceExtAdj X U).homEquiv cU F).symm.bijective.comp <|
      ((constantSheafAdj U.left.smallEtaleTopology AddCommGrpCat.{u}
        (isTerminalEtaleIdObj U.left)).homEquiv _ _).symm.bijective.comp <|
      (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm.bijective.comp <|
      hb3.comp (hb2.comp hb1)
  exact asIso h

private def pullbackUnitFreeYoneda (X : Scheme.{u}) (U : X.Etale) :
    (constantSheaf U.left.smallEtaleTopology AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
      (smallEtalePullback AddCommGrpCat.{u} U.hom).obj
        ((freeYonedaSheafFunctor X.smallEtaleTopology).obj U) :=
  sliceUnitToFreeYoneda X U ≫ (smallEtalePullbackIsoSliceRestrict X U).inv.app
    ((freeYonedaSheafFunctor X.smallEtaleTopology).obj U)

/-- **Small-Étale Cohomology Pullback Identification**: for any scheme `X`, étale `U : X.Etale`,
abelian étale sheaf `F`, and degree `q : ℕ`, `F.H' q U ≃+ H^q_ét(U.left, U.hom^* F)`. -/
@[expose] def etaleH'AddEquivPullbackH (X : Scheme.{u}) (U : X.Etale) (F : EtaleAbSheaf X)
    (q : ℕ) :
    F.H' q U ≃+ Sheaf.H ((smallEtalePullback AddCommGrpCat.{u} U.hom).obj F) q := by
  have _ : PreservesFiniteLimits (sliceExtLeft X U) := (sliceExtLeft_exact X U).1
  have _ : PreservesFiniteColimits (sliceExtLeft X U) := (sliceExtLeft_exact X U).2
  have _ : (sliceExtLeft X U).Additive := Functor.additive_of_preserves_binary_products _
  let eIso := sliceExtConstIsoFreeYoneda X U
  let e1 : F.H' q U ≃+ Abelian.Ext ((sliceExtLeft X U).obj
        ((constantSheaf U.left.smallEtaleTopology AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ)))) F q :=
    { toFun := fun x ↦ (Abelian.Ext.mk₀ eIso.hom).comp
        (x : Abelian.Ext ((freeYonedaSheafFunctor X.smallEtaleTopology).obj U) F q) (zero_add q)
      invFun := fun y ↦ (Abelian.Ext.mk₀ eIso.inv).comp y (zero_add q)
      left_inv := fun x ↦ by
        let x' : Abelian.Ext ((freeYonedaSheafFunctor X.smallEtaleTopology).obj U) F q := x
        change (Abelian.Ext.mk₀ eIso.inv).comp ((Abelian.Ext.mk₀ eIso.hom).comp x' (zero_add q))
          (zero_add q) = x'
        rw [← Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ eIso.inv) (Abelian.Ext.mk₀ eIso.hom) x'
            (zero_add 0) (zero_add q) (zero_add q),
          Abelian.Ext.mk₀_comp_mk₀, Iso.inv_hom_id]
        exact Abelian.Ext.mk₀_id_comp x'
      right_inv := fun y ↦ by
        dsimp only
        rw [← Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ eIso.hom) (Abelian.Ext.mk₀ eIso.inv) y
            (zero_add 0) (zero_add q) (zero_add q),
          Abelian.Ext.mk₀_comp_mk₀, Iso.hom_inv_id]
        exact Abelian.Ext.mk₀_id_comp y
      map_add' := fun _ _ ↦ Abelian.Ext.comp_add _ _ _ (zero_add q) }
  exact e1.trans (sliceExtPullbackAdj X U).extEquiv

private lemma etaleH'AddEquivPullbackH_apply (X : Scheme.{u}) (U : X.Etale) (F : EtaleAbSheaf X)
    (q : ℕ) (x : Abelian.Ext ((freeYonedaSheafFunctor X.smallEtaleTopology).obj U) F q) :
    etaleH'AddEquivPullbackH X U F q x =
      (Abelian.Ext.mk₀ (pullbackUnitFreeYoneda X U)).comp
        (x.mapExactFunctor (smallEtalePullback AddCommGrpCat.{u} U.hom)) (zero_add q) := by
  have _ : PreservesFiniteLimits (sliceExtLeft X U) := (sliceExtLeft_exact X U).1
  have _ : PreservesFiniteColimits (sliceExtLeft X U) := (sliceExtLeft_exact X U).2
  have _ : (sliceExtLeft X U).Additive := Functor.additive_of_preserves_binary_products _
  let cU := (constantSheaf U.left.smallEtaleTopology AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))
  let ZU := (freeYonedaSheafFunctor X.smallEtaleTopology).obj U
  have hu : (sliceExtPullbackAdj X U).homEquiv cU ZU (sliceExtConstIsoFreeYoneda X U).hom =
      pullbackUnitFreeYoneda X U := by
    dsimp only [sliceExtPullbackAdj, Adjunction.ofNatIsoRight, pullbackUnitFreeYoneda,
      sliceExtConstIsoFreeYoneda]
    simp only [Adjunction.homEquiv_apply, Iso.symm_hom, NatTrans.comp_app, Category.assoc]
    have h1 := ((sliceExtAdj X U).homEquiv cU ZU).apply_symm_apply (sliceUnitToFreeYoneda X U)
    rw [Adjunction.homEquiv_apply] at h1
    change (sliceExtAdj X U).unit.app cU ≫
        (smallEtalePullbackIsoSliceRestrict X U).inv.app ((sliceExtLeft X U).obj cU) ≫
        (smallEtalePullback AddCommGrpCat.{u} U.hom).map
          (((sliceExtAdj X U).homEquiv cU ZU).symm (sliceUnitToFreeYoneda X U)) = _
    rw [← (smallEtalePullbackIsoSliceRestrict X U).inv.naturality, ← Category.assoc, h1]
  have hdef : etaleH'AddEquivPullbackH X U F q x =
      (sliceExtPullbackAdj X U).extEquiv
        ((Abelian.Ext.mk₀ (sliceExtConstIsoFreeYoneda X U).hom).comp x (zero_add q)) := rfl
  rw [hdef, Adjunction.extEquiv_apply,
    Abelian.Ext.mapExactFunctor_comp (smallEtalePullback AddCommGrpCat.{u} U.hom),
    Abelian.Ext.mapExactFunctor_mk₀ (smallEtalePullback AddCommGrpCat.{u} U.hom),
    ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add q) (zero_add q),
    Abelian.Ext.mk₀_comp_mk₀]
  have hu' : (sliceExtPullbackAdj X U).unit.app cU ≫
      (smallEtalePullback AddCommGrpCat.{u} U.hom).map (sliceExtConstIsoFreeYoneda X U).hom =
      pullbackUnitFreeYoneda X U := by
    rw [Adjunction.homEquiv_apply] at hu
    exact hu
  rw [hu']

private def etaleTerminalToBase (X : Scheme.{u}) (U : X.Etale) (T : U.left.Etale) :
    (X.etaleLocalizationFunctor U ⋙ Over.forget U).obj T ⟶ U :=
  MorphismProperty.Over.homMk T.hom rfl

private lemma equiv₀_etaleH'AddEquivPullbackH (X : Scheme.{u}) (U : X.Etale) (F : EtaleAbSheaf X)
    {T : U.left.Etale} (hT : IsTerminal T)
    (x : Abelian.Ext ((freeYonedaSheafFunctor X.smallEtaleTopology).obj U) F 0) :
    (((smallEtalePullbackIsoSliceRestrict X U).hom.app F).hom.app (op T)).hom
        (Sheaf.H.equiv₀ ((smallEtalePullback AddCommGrpCat.{u} U.hom).obj F) hT
          (etaleH'AddEquivPullbackH X U F 0 x)) =
      (eqToHom (smallEtaleSliceRestrict_obj_obj X U F (op T)).symm).hom
        ((F.obj.map (etaleTerminalToBase X U T).op).hom
          (freeYonedaSheafSectionsEquiv X.smallEtaleTopology U F (Abelian.Ext.addEquiv₀ x))) := by
  let eU := smallEtalePullbackIsoSliceRestrict X U
  let g : (freeYonedaSheafFunctor X.smallEtaleTopology).obj U ⟶ F := Abelian.Ext.addEquiv₀ x
  have hmap : Sheaf.H.map (eU.hom.app F) 0 (etaleH'AddEquivPullbackH X U F 0 x) =
      Abelian.Ext.mk₀ (sliceUnitToFreeYoneda X U ≫
        (smallEtaleSliceRestrict X U AddCommGrpCat.{u}).map g) := by
    rw [Sheaf.H.map_apply, etaleH'AddEquivPullbackH_apply]
    have hx : x = Abelian.Ext.mk₀ g := (Abelian.Ext.addEquiv₀.symm_apply_apply x).symm
    conv_lhs => rw [hx]
    rw [Abelian.Ext.mapExactFunctor_mk₀ (smallEtalePullback AddCommGrpCat.{u} U.hom),
      Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_comp_mk₀]
    congr 1
    dsimp only [pullbackUnitFreeYoneda]
    rw [Category.assoc, Category.assoc, eU.hom.naturality, Iso.inv_hom_id_app_assoc]
  rw [Sheaf.H.equiv₀_naturality hT (eU.hom.app F), hmap]
  let φ := sliceUnitToFreeYoneda X U ≫ (smallEtaleSliceRestrict X U AddCommGrpCat.{u}).map g
  have heq : Sheaf.H.equiv₀ ((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).obj F) hT
      (Abelian.Ext.mk₀ φ) =
      (φ.hom.app (op T)).hom (((CategoryTheory.toSheafify U.left.smallEtaleTopology
        ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} ℤ)))).app (op T)).hom ⟨1⟩) := by
    have h0 : Abelian.Ext.addEquiv₀ (Abelian.Ext.mk₀ φ) = φ :=
      Abelian.Ext.addEquiv₀.apply_symm_apply φ
    simp only [Sheaf.H.equiv₀, AddEquiv.trans_apply, h0]
    rfl
  rw [heq]
  have hnat_ts : (CategoryTheory.toSheafify U.left.smallEtaleTopology
        ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} ℤ)))).app (op T) =
      (CategoryTheory.toSheafify U.left.smallEtaleTopology
        ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} ℤ)))).app (op (etaleIdObj U.left)) ≫
      ((constantSheaf U.left.smallEtaleTopology AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))).obj.map ((isTerminalEtaleIdObj U.left).from T).op := by
    have h := (CategoryTheory.toSheafify U.left.smallEtaleTopology
      ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} ℤ)))).naturality
        ((isTerminalEtaleIdObj U.left).from T).op
    exact (Category.id_comp _).symm.trans h
  rw [hnat_ts, ConcreteCategory.comp_apply]
  have hnatφ := ConcreteCategory.congr_hom
    (φ.hom.naturality ((isTerminalEtaleIdObj U.left).from T).op)
    (((CategoryTheory.toSheafify U.left.smallEtaleTopology
      ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} ℤ)))).app
        (op (etaleIdObj U.left))).hom ⟨1⟩)
  refine hnatφ.trans ?_
  change (((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).obj F).obj.map
    ((isTerminalEtaleIdObj U.left).from T).op).hom
    ((φ.hom.app (op (etaleIdObj U.left))).hom
      (((CategoryTheory.toSheafify U.left.smallEtaleTopology
        ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} ℤ)))).app
          (op (etaleIdObj U.left))).hom ⟨1⟩)) = _
  have htop : (φ.hom.app (op (etaleIdObj U.left))).hom
      (((CategoryTheory.toSheafify U.left.smallEtaleTopology
        ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} ℤ)))).app
          (op (etaleIdObj U.left))).hom ⟨1⟩) =
      (eqToHom (smallEtaleSliceRestrict_obj_obj X U F (op (etaleIdObj U.left))).symm).hom
        ((F.obj.map (etaleMkIdIso X U).hom.op).hom
          (freeYonedaSheafSectionsEquiv X.smallEtaleTopology U F g)) := by
    let adjC := constantSheafAdj U.left.smallEtaleTopology AddCommGrpCat.{u}
      (isTerminalEtaleIdObj U.left)
    have h1 : (adjC.homEquiv _ _ (sliceUnitToFreeYoneda X U)).hom ⟨1⟩ =
        (eqToHom (smallEtaleSliceRestrict_obj_obj X U
          ((freeYonedaSheafFunctor X.smallEtaleTopology).obj U) (op (etaleIdObj U.left))).symm).hom
          ((((freeYonedaSheafFunctor X.smallEtaleTopology).obj U).obj.map
            (etaleMkIdIso X U).hom.op).hom
            (freeYonedaSheafSectionsEquiv X.smallEtaleTopology U _ (𝟙 _))) := by
      dsimp only [adjC, sliceUnitToFreeYoneda]
      rw [Equiv.apply_symm_apply]; exact one_zsmul _
    change (((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).map g).hom.app
      (op (etaleIdObj U.left))).hom
      ((adjC.homEquiv _ _ (sliceUnitToFreeYoneda X U)).hom ⟨1⟩) = _
    rw [h1, smallEtaleSliceRestrict_map_hom_app]
    have hcancel : (eqToHom (smallEtaleSliceRestrict_obj_obj X U _
          (op (etaleIdObj U.left))).symm ≫
        eqToHom (smallEtaleSliceRestrict_obj_obj X U _ (op (etaleIdObj U.left))) ≫
        g.hom.app (op (Scheme.Etale.mk ((etaleIdObj U.left).hom ≫ U.hom))) ≫
        eqToHom (smallEtaleSliceRestrict_obj_obj X U F (op (etaleIdObj U.left))).symm) =
        g.hom.app (op (Scheme.Etale.mk ((etaleIdObj U.left).hom ≫ U.hom))) ≫
        eqToHom (smallEtaleSliceRestrict_obj_obj X U F (op (etaleIdObj U.left))).symm := by
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    change ((eqToHom (smallEtaleSliceRestrict_obj_obj X U _ (op (etaleIdObj U.left))).symm ≫
        eqToHom (smallEtaleSliceRestrict_obj_obj X U _ (op (etaleIdObj U.left))) ≫
        g.hom.app (op (Scheme.Etale.mk ((etaleIdObj U.left).hom ≫ U.hom))) ≫
        eqToHom (smallEtaleSliceRestrict_obj_obj X U F (op (etaleIdObj U.left))).symm).hom) _ = _
    rw [hcancel]
    simp only [ConcreteCategory.comp_apply]
    congr 1
    have hnatg := ConcreteCategory.congr_hom (g.hom.naturality (etaleMkIdIso X U).hom.op)
      (freeYonedaSheafSectionsEquiv X.smallEtaleTopology U _ (𝟙 _))
    refine hnatg.trans (congrArg (F.obj.map (etaleMkIdIso X U).hom.op).hom ?_)
    change (g.hom.app (op U)).hom
      (freeYonedaSheafSectionsEquiv X.smallEtaleTopology U _ (𝟙 _)) = _
    rw [← freeYonedaSheafSectionsEquiv_naturality_right, Category.id_comp]
  rw [htop, smallEtaleSliceRestrict_obj_map]
  have hcancel2 : (eqToHom (smallEtaleSliceRestrict_obj_obj X U F (op (etaleIdObj U.left))).symm ≫
      eqToHom (smallEtaleSliceRestrict_obj_obj X U F (op (etaleIdObj U.left))) ≫
      F.obj.map (((X.etaleLocalizationFunctor U).map
        ((isTerminalEtaleIdObj U.left).from T)).left).op ≫
      eqToHom (smallEtaleSliceRestrict_obj_obj X U F (op T)).symm) =
      F.obj.map (((X.etaleLocalizationFunctor U).map
        ((isTerminalEtaleIdObj U.left).from T)).left).op ≫
      eqToHom (smallEtaleSliceRestrict_obj_obj X U F (op T)).symm := by
    rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl
  change ((eqToHom (smallEtaleSliceRestrict_obj_obj X U F (op (etaleIdObj U.left))).symm ≫
      eqToHom (smallEtaleSliceRestrict_obj_obj X U F (op (etaleIdObj U.left))) ≫
      F.obj.map (((X.etaleLocalizationFunctor U).map
        ((isTerminalEtaleIdObj U.left).from T)).left).op ≫
      eqToHom (smallEtaleSliceRestrict_obj_obj X U F (op T)).symm).hom) _ = _
  rw [hcancel2]
  change (eqToHom (smallEtaleSliceRestrict_obj_obj X U F (op T)).symm).hom
      ((F.obj.map (((X.etaleLocalizationFunctor U).map
        ((isTerminalEtaleIdObj U.left).from T)).left).op).hom
        ((F.obj.map (etaleMkIdIso X U).hom.op).hom
          (freeYonedaSheafSectionsEquiv X.smallEtaleTopology U F g))) = _
  refine congrArg (eqToHom (smallEtaleSliceRestrict_obj_obj X U F (op T)).symm).hom ?_
  change ((F.obj.map (etaleMkIdIso X U).hom.op ≫ F.obj.map (((X.etaleLocalizationFunctor U).map
      ((isTerminalEtaleIdObj U.left).from T)).left).op).hom)
      (freeYonedaSheafSectionsEquiv X.smallEtaleTopology U F g) = _
  have hmap_comp : F.obj.map (etaleMkIdIso X U).hom.op ≫
      F.obj.map (((X.etaleLocalizationFunctor U).map
        ((isTerminalEtaleIdObj U.left).from T)).left).op =
      F.obj.map (((X.etaleLocalizationFunctor U).map
        ((isTerminalEtaleIdObj U.left).from T)).left ≫ (etaleMkIdIso X U).hom).op :=
    (F.obj.map_comp _ _).symm
  rw [hmap_comp]
  have hmorph : ((X.etaleLocalizationFunctor U).map
        ((isTerminalEtaleIdObj U.left).from T)).left ≫ (etaleMkIdIso X U).hom =
      etaleTerminalToBase X U T :=
    MorphismProperty.Over.Hom.ext (Category.comp_id _)
  rw [hmorph]

private lemma eqToHom_symm_comp_assoc {C : Type*} [Category* C] {A B D : C}
    (h : A = B) (f : B ⟶ D) : eqToHom h.symm ≫ eqToHom h ≫ f = f := by
  rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private lemma eqToHom_four_cancel_assoc {C : Type*} [Category* C] {A B D E : C}
    (h1 : B = A) (h2 : D = B) (f : A ⟶ E) :
    eqToHom h1.symm ≫ eqToHom h2.symm ≫ eqToHom h2 ≫ eqToHom h1 ≫ f = f := by
  rw [eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private def sliceCompIsoW (X : Scheme.{u}) {U V : X.Etale} (f : V ⟶ U)
    (W : V.left.Etale) :
    have : Etale (W.hom ≫ f.left) :=
      MorphismProperty.comp_mem _ W.hom f.left W.prop (Etale.of_comp f.left U.hom)
    Scheme.Etale.mk ((W.hom ≫ f.left) ≫ U.hom) ≅ Scheme.Etale.mk (W.hom ≫ V.hom) :=
  { hom := MorphismProperty.Over.homMk (𝟙 W.left) (by
      change 𝟙 W.left ≫ (W.hom ≫ V.hom) = (W.hom ≫ f.left) ≫ U.hom
      rw [Category.id_comp, Category.assoc, MorphismProperty.Over.w f])
    inv := MorphismProperty.Over.homMk (𝟙 W.left) (by
      change 𝟙 W.left ≫ ((W.hom ≫ f.left) ≫ U.hom) = W.hom ≫ V.hom
      rw [Category.id_comp, Category.assoc, MorphismProperty.Over.w f])
    hom_inv_id := MorphismProperty.Over.Hom.ext (Category.id_comp _)
    inv_hom_id := MorphismProperty.Over.Hom.ext (Category.id_comp _) }

private def sliceCompObjIso (X : Scheme.{u}) {U V : X.Etale} (f : V ⟶ U) (hf : Etale f.left)
    (F : EtaleAbSheaf X) :
    let fEt : U.left.Etale := MorphismProperty.Over.mk _ f.left hf
    (smallEtaleSliceRestrict U.left fEt AddCommGrpCat.{u}).obj
        ((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).obj F) ≅
      (smallEtaleSliceRestrict X V AddCommGrpCat.{u}).obj F :=
  let fEt : U.left.Etale := MorphismProperty.Over.mk _ f.left hf
  ObjectProperty.isoMk _ <| NatIso.ofComponents
    (fun W ↦
      eqToIso (smallEtaleSliceRestrict_obj_obj U.left fEt _ W) ≪≫
      eqToIso (smallEtaleSliceRestrict_obj_obj X U F (op (Scheme.Etale.mk (W.unop.hom ≫ fEt.hom))))
        ≪≫ F.obj.mapIso (sliceCompIsoW X f W.unop).symm.op ≪≫
      (eqToIso (smallEtaleSliceRestrict_obj_obj X V F W)).symm)
    fun {W₁ W₂} φ ↦ by
      dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
      have hm1 := smallEtaleSliceRestrict_obj_map U.left fEt
        ((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).obj F) φ
      have hm2 := smallEtaleSliceRestrict_obj_map X U F
        (((U.left.etaleLocalizationFunctor fEt).map φ.unop).left).op
      have hm3 := smallEtaleSliceRestrict_obj_map X V F φ
      rw [hm1, hm3]
      refine (congrArg (· ≫ _) (congrArg (eqToHom _ ≫ ·) (congrArg (· ≫ eqToHom _) hm2))).trans ?_
      simp only [eqToIso.hom, eqToIso.inv, Category.assoc]
      have h1a : eqToHom (smallEtaleSliceRestrict_obj_obj U.left fEt
            ((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).obj F) W₁) ≫
          eqToHom (smallEtaleSliceRestrict_obj_obj X U F
            (op ((U.left.etaleLocalizationFunctor fEt).obj W₁.unop).left)) =
          eqToHom ((smallEtaleSliceRestrict_obj_obj U.left fEt
            ((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).obj F) W₁).trans
            (smallEtaleSliceRestrict_obj_obj X U F (op (Scheme.Etale.mk (W₁.unop.hom ≫ fEt.hom)))))
          := eqToHom_trans _ _
      have hmid := eqToHom_four_cancel_assoc
        (smallEtaleSliceRestrict_obj_obj X U F (op (Scheme.Etale.mk (W₂.unop.hom ≫ fEt.hom))))
        (smallEtaleSliceRestrict_obj_obj U.left fEt
          ((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).obj F) W₂)
        (F.obj.map (sliceCompIsoW X f W₂.unop).inv.op ≫
          eqToHom (smallEtaleSliceRestrict_obj_obj X V F W₂).symm)
      have hR1 := eqToHom_symm_comp_assoc
        (smallEtaleSliceRestrict_obj_obj X V F W₁)
        (F.obj.map (((X.etaleLocalizationFunctor V).map φ.unop).left).op ≫
          eqToHom (smallEtaleSliceRestrict_obj_obj X V F W₂).symm)
      have hL : eqToHom (smallEtaleSliceRestrict_obj_obj U.left fEt
              ((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).obj F) W₁) ≫
            eqToHom (smallEtaleSliceRestrict_obj_obj X U F
              (op ((U.left.etaleLocalizationFunctor fEt).obj W₁.unop).left)) ≫
            F.obj.map (((X.etaleLocalizationFunctor U).map
              (((U.left.etaleLocalizationFunctor fEt).map φ.unop).left)).left).op ≫
            eqToHom (smallEtaleSliceRestrict_obj_obj X U F
              (op ((U.left.etaleLocalizationFunctor fEt).obj W₂.unop).left)).symm ≫
            eqToHom (smallEtaleSliceRestrict_obj_obj U.left fEt
              ((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).obj F) W₂).symm ≫
            eqToHom (smallEtaleSliceRestrict_obj_obj U.left fEt
              ((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).obj F) W₂) ≫
            eqToHom (smallEtaleSliceRestrict_obj_obj X U F
              (op (Scheme.Etale.mk (W₂.unop.hom ≫ fEt.hom)))) ≫
            F.obj.map (sliceCompIsoW X f W₂.unop).inv.op ≫
            eqToHom (smallEtaleSliceRestrict_obj_obj X V F W₂).symm =
          eqToHom ((smallEtaleSliceRestrict_obj_obj U.left fEt
              ((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).obj F) W₁).trans
              (smallEtaleSliceRestrict_obj_obj X U F
                (op (Scheme.Etale.mk (W₁.unop.hom ≫ fEt.hom))))) ≫
            F.obj.map (((X.etaleLocalizationFunctor U).map
              (((U.left.etaleLocalizationFunctor fEt).map φ.unop).left)).left).op ≫
            F.obj.map (sliceCompIsoW X f W₂.unop).inv.op ≫
            eqToHom (smallEtaleSliceRestrict_obj_obj X V F W₂).symm :=
        (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) h1a).trans <|
          (Category.assoc _ _ _).trans <| congrArg (eqToHom _ ≫ ·) <|
            congrArg (F.obj.map _ ≫ ·) hmid
      have hR : eqToHom (smallEtaleSliceRestrict_obj_obj U.left fEt
              ((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).obj F) W₁) ≫
            eqToHom (smallEtaleSliceRestrict_obj_obj X U F
              (op (Scheme.Etale.mk (W₁.unop.hom ≫ fEt.hom)))) ≫
            F.obj.map (sliceCompIsoW X f W₁.unop).inv.op ≫
            eqToHom (smallEtaleSliceRestrict_obj_obj X V F W₁).symm ≫
            eqToHom (smallEtaleSliceRestrict_obj_obj X V F W₁) ≫
            F.obj.map (((X.etaleLocalizationFunctor V).map φ.unop).left).op ≫
            eqToHom (smallEtaleSliceRestrict_obj_obj X V F W₂).symm =
          eqToHom ((smallEtaleSliceRestrict_obj_obj U.left fEt
              ((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).obj F) W₁).trans
              (smallEtaleSliceRestrict_obj_obj X U F
                (op (Scheme.Etale.mk (W₁.unop.hom ≫ fEt.hom))))) ≫
            F.obj.map (sliceCompIsoW X f W₁.unop).inv.op ≫
            F.obj.map (((X.etaleLocalizationFunctor V).map φ.unop).left).op ≫
            eqToHom (smallEtaleSliceRestrict_obj_obj X V F W₂).symm :=
        (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) (eqToHom_trans _ _)).trans <|
          (Category.assoc _ _ _).trans <| congrArg (eqToHom _ ≫ ·) <|
            congrArg (F.obj.map _ ≫ ·) hR1
      refine hL.trans (Eq.trans ?_ hR.symm)
      refine congrArg (eqToHom _ ≫ ·) ?_
      have hF1 : F.obj.map (((X.etaleLocalizationFunctor U).map
            (((U.left.etaleLocalizationFunctor fEt).map φ.unop).left)).left).op ≫
          F.obj.map (sliceCompIsoW X f W₂.unop).inv.op =
          F.obj.map ((sliceCompIsoW X f W₂.unop).inv ≫
            ((X.etaleLocalizationFunctor U).map
              (((U.left.etaleLocalizationFunctor fEt).map φ.unop).left)).left).op :=
        (F.obj.map_comp _ _).symm
      have hF2 : F.obj.map (sliceCompIsoW X f W₁.unop).inv.op ≫
          F.obj.map (((X.etaleLocalizationFunctor V).map φ.unop).left).op =
          F.obj.map (((X.etaleLocalizationFunctor V).map φ.unop).left ≫
            (sliceCompIsoW X f W₁.unop).inv).op :=
        (F.obj.map_comp _ _).symm
      refine (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hF1).trans <|
        (Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hF2)).symm)
      refine congrArg (· ≫ eqToHom (smallEtaleSliceRestrict_obj_obj X V F W₂).symm)
        (congrArg F.obj.map (congrArg Quiver.Hom.op ?_))
      exact MorphismProperty.Over.Hom.ext
        ((Category.id_comp _).trans (Category.comp_id _).symm)

private def sliceCompIso (X : Scheme.{u}) {U V : X.Etale} (f : V ⟶ U) (hf : Etale f.left) :
    let fEt : U.left.Etale := MorphismProperty.Over.mk _ f.left hf
    smallEtaleSliceRestrict X U AddCommGrpCat.{u} ⋙
        smallEtaleSliceRestrict U.left fEt AddCommGrpCat.{u} ≅
      smallEtaleSliceRestrict X V AddCommGrpCat.{u} :=
  let fEt : U.left.Etale := MorphismProperty.Over.mk _ f.left hf
  NatIso.ofComponents (sliceCompObjIso X f hf)
    fun {F₁ F₂} η ↦ Sheaf.hom_ext <| NatTrans.ext <| funext fun W ↦ by
      simp only [Functor.comp_obj, Functor.comp_map, ObjectProperty.FullSubcategory.comp_hom,
        NatTrans.comp_app]
      have hApp (G : EtaleAbSheaf X) : ((sliceCompObjIso X f hf G).hom).hom.app W =
          eqToHom (smallEtaleSliceRestrict_obj_obj U.left fEt _ W) ≫
          eqToHom (smallEtaleSliceRestrict_obj_obj X U G
            (op (Scheme.Etale.mk (W.unop.hom ≫ fEt.hom)))) ≫
          G.obj.map (sliceCompIsoW X f W.unop).inv.op ≫
          eqToHom (smallEtaleSliceRestrict_obj_obj X V G W).symm := rfl
      change (((smallEtaleSliceRestrict U.left fEt AddCommGrpCat.{u}).map
            ((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).map η)).hom.app W) ≫
          ((sliceCompObjIso X f hf F₂).hom).hom.app W =
        ((sliceCompObjIso X f hf F₁).hom).hom.app W ≫
          (((smallEtaleSliceRestrict X V AddCommGrpCat.{u}).map η).hom.app W)
      rw [hApp F₂, hApp F₁,
        smallEtaleSliceRestrict_map_hom_app U.left fEt
          ((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).map η) W,
        smallEtaleSliceRestrict_map_hom_app X U η
          (op (Scheme.Etale.mk (W.unop.hom ≫ fEt.hom))),
        smallEtaleSliceRestrict_map_hom_app X V η W]
      simp only [Category.assoc]
      have hL := eqToHom_four_cancel_assoc
        (smallEtaleSliceRestrict_obj_obj X U F₂ (op (Scheme.Etale.mk (W.unop.hom ≫ fEt.hom))))
        (smallEtaleSliceRestrict_obj_obj U.left fEt _ W)
        (F₂.obj.map (sliceCompIsoW X f W.unop).inv.op ≫
          eqToHom (smallEtaleSliceRestrict_obj_obj X V F₂ W).symm)
      refine congrArg (eqToHom _ ≫ ·) (congrArg (eqToHom _ ≫ ·) ?_)
      refine (congrArg (η.hom.app _ ≫ ·) hL).trans ?_
      refine Eq.trans ?_ (congrArg (F₁.obj.map _ ≫ ·)
        (eqToHom_symm_comp_assoc (smallEtaleSliceRestrict_obj_obj X V F₁ W) _).symm)
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (η.hom.naturality (sliceCompIsoW X f W.unop).inv.op).symm).trans
          (Category.assoc _ _ _))

private lemma eqToHom_lhs_cancel {C : Type*} [Category C] {A B D E G : C}
    (h1 : D = B) (h2 : G = E) (a : A ⟶ B) (b : B ⟶ E) :
    (a ≫ eqToHom h1.symm) ≫ eqToHom h1 ≫ b ≫ eqToHom h2.symm = (a ≫ b) ≫ eqToHom h2.symm := by
  subst h1; subst h2; simp

private lemma eqToHom_rhs_cancel {C : Type*} [Category C] {A B D E G H K L M N : C}
    (h1 : D = B) (h2 : G = E) (h3 : H = G) (h4 : L = K) (h5 : N = M)
    (a : A ⟶ B) (b : B ⟶ E) (c : E ⟶ K) (d : K ⟶ M) :
    ((a ≫ eqToHom h1.symm) ≫ ((eqToHom h1 ≫ b ≫ eqToHom h2.symm) ≫ eqToHom h3.symm) ≫
      eqToHom h3 ≫ eqToHom h2 ≫ c ≫ eqToHom h4.symm) ≫ eqToHom h4 ≫ d ≫ eqToHom h5.symm =
      (a ≫ b ≫ c ≫ d) ≫ eqToHom h5.symm := by
  subst h1; subst h3; subst h2; subst h4; subst h5; simp

private lemma map_op_comp_two_eq_four {C D : Type*} [Category C] [Category D] (G : Cᵒᵖ ⥤ D)
    {A B E H K L : C} (a : B ⟶ A) (b : E ⟶ B) (c : H ⟶ A) (d : K ⟶ H) (e : L ⟶ K) (g : E ⟶ L)
    (h : b ≫ a = g ≫ e ≫ d ≫ c) :
    G.map a.op ≫ G.map b.op = G.map c.op ≫ G.map d.op ≫ G.map e.op ≫ G.map g.op := by
  rw [← G.map_comp, ← op_comp, h, op_comp, op_comp, op_comp,
    G.map_comp, G.map_comp, G.map_comp, Category.assoc, Category.assoc]

private lemma pullbackComp_sliceRestrict_compat (X : Scheme.{u}) {U V : X.Etale} (f : V ⟶ U)
    (hf : Etale f.left) (F : EtaleAbSheaf X) :
    let fEt : U.left.Etale := MorphismProperty.Over.mk _ f.left hf
    (smallEtalePullback AddCommGrpCat.{u} f.left).map
        ((smallEtalePullbackIsoSliceRestrict X U).inv.app F) ≫
      (smallEtalePullbackComp f.left U.hom).inv.app F ≫
      (smallEtalePullbackEq (MorphismProperty.Over.w f)).hom.app F ≫
      (smallEtalePullbackIsoSliceRestrict X V).hom.app F =
      (smallEtalePullbackIsoSliceRestrict U.left fEt).hom.app
        ((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).obj F) ≫
      (sliceCompIso X f hf).hom.app F := by
  intro fEt
  let R_U := smallEtaleSliceRestrict X U AddCommGrpCat.{u}
  let R_V := smallEtaleSliceRestrict X V AddCommGrpCat.{u}
  let eU := smallEtalePullbackIsoSliceRestrict X U
  let eV := smallEtalePullbackIsoSliceRestrict X V
  let ef := smallEtalePullbackIsoSliceRestrict U.left fEt
  let hw : f.left ≫ U.hom = V.hom := MorphismProperty.Over.w f
  let pre := (smallEtalePullbackComp f.left U.hom).hom.app F ≫
    (smallEtalePullback AddCommGrpCat.{u} f.left).map (eU.hom.app F)
  refine (cancel_epi pre).mp ?_
  have hLHS : pre ≫
        ((smallEtalePullback AddCommGrpCat.{u} f.left).map (eU.inv.app F) ≫
          (smallEtalePullbackComp f.left U.hom).inv.app F ≫
          (smallEtalePullbackEq hw).hom.app F ≫ eV.hom.app F) =
      (smallEtalePullbackEq hw).hom.app F ≫ eV.hom.app F := by
    dsimp only [pre]
    rw [Category.assoc, ← Category.assoc ((smallEtalePullback AddCommGrpCat.{u} f.left).map _),
      ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
      Iso.hom_inv_id_app_assoc]
  rw [hLHS]
  apply ((smallEtaleAdjunction AddCommGrpCat.{u} (f.left ≫ U.hom)).homEquiv F (R_V.obj F)).injective
  rw [smallEtaleAdj_homEquiv_pullbackEq hw]
  change (smallEtaleAdjunction AddCommGrpCat.{u} V.hom).homEquiv F (R_V.obj F) (eV.hom.app F) ≫ _ =
    (smallEtaleAdjunction AddCommGrpCat.{u} (f.left ≫ U.hom)).homEquiv F (R_V.obj F)
      ((smallEtalePullbackComp f.left U.hom).hom.app F ≫
        ((smallEtalePullback AddCommGrpCat.{u} f.left).map (eU.hom.app F) ≫
          ef.hom.app (R_U.obj F) ≫ (sliceCompIso X f hf).hom.app F))
  rw [smallEtaleAdj_homEquiv_pullbackComp f.left U.hom]
  have hL_adj : (smallEtaleAdjunction AddCommGrpCat.{u} V.hom).homEquiv F (R_V.obj F)
      (eV.hom.app F) = (smallEtaleSliceRestrictAdj X V).unit.app F := by
    rw [Adjunction.homEquiv_apply]
    exact Adjunction.unit_leftAdjointUniq_hom_app
      (smallEtaleAdjunction AddCommGrpCat.{u} V.hom) (smallEtaleSliceRestrictAdj X V) F
  have hR_adj : ((smallEtaleAdjunction AddCommGrpCat.{u} U.hom).comp
      (smallEtaleAdjunction AddCommGrpCat.{u} f.left)).homEquiv F (R_V.obj F)
      ((smallEtalePullback AddCommGrpCat.{u} f.left).map (eU.hom.app F) ≫
        ef.hom.app (R_U.obj F) ≫ (sliceCompIso X f hf).hom.app F) =
      (smallEtaleSliceRestrictAdj X U).unit.app F ≫
        (smallEtalePushforward U.hom AddCommGrpCat.{u}).map
          ((smallEtaleSliceRestrictAdj U.left fEt).unit.app (R_U.obj F) ≫
            (smallEtalePushforward f.left AddCommGrpCat.{u}).map
              ((sliceCompIso X f hf).hom.app F)) := by
    rw [Adjunction.comp_homEquiv, Equiv.trans_apply,
      Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
    have hf1 : (smallEtaleAdjunction AddCommGrpCat.{u} f.left).homEquiv (R_U.obj F) (R_V.obj F)
        (ef.hom.app (R_U.obj F) ≫ (sliceCompIso X f hf).hom.app F) =
        (smallEtaleSliceRestrictAdj U.left fEt).unit.app (R_U.obj F) ≫
          (smallEtalePushforward f.left AddCommGrpCat.{u}).map
            ((sliceCompIso X f hf).hom.app F) := by
      have hEq : (smallEtaleAdjunction AddCommGrpCat.{u} fEt.hom).homEquiv (R_U.obj F) (R_V.obj F)
          (ef.hom.app (R_U.obj F) ≫ (sliceCompIso X f hf).hom.app F) =
          (smallEtaleAdjunction AddCommGrpCat.{u} fEt.hom).unit.app (R_U.obj F) ≫
            (smallEtalePushforward fEt.hom AddCommGrpCat.{u}).map
              (ef.hom.app (R_U.obj F) ≫ (sliceCompIso X f hf).hom.app F) :=
        (smallEtaleAdjunction AddCommGrpCat.{u} fEt.hom).homEquiv_apply _ _ _
      refine hEq.trans ?_
      rw [Functor.map_comp, ← Category.assoc]
      exact congrArg (· ≫ _) (Adjunction.unit_leftAdjointUniq_hom_app
        (smallEtaleAdjunction AddCommGrpCat.{u} fEt.hom)
        (smallEtaleSliceRestrictAdj U.left fEt) (R_U.obj F))
    rw [hf1, Adjunction.homEquiv_apply]
    exact congrArg (· ≫ _) (Adjunction.unit_leftAdjointUniq_hom_app
      (smallEtaleAdjunction AddCommGrpCat.{u} U.hom) (smallEtaleSliceRestrictAdj X U) F)
  rw [hL_adj, hR_adj]
  refine Sheaf.hom_ext <| NatTrans.ext <| funext fun W ↦ ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    smallEtalePushforwardEq_inv_app_app, smallEtalePushforwardComp_inv_app_app]
  rw [smallEtaleSliceRestrictAdj_unit_app_app X V F W.unop]
  change (F.obj.map ((smallEtaleSliceSiteAdj X V).counit.app W.unop).op ≫
        eqToHom (smallEtaleSliceRestrict_obj_obj X V F
          (op (V.hom.smallEtaleBaseChange.obj W.unop))).symm) ≫
      (R_V.obj F).obj.map ((smallEtaleBaseChangeEq hw).hom.app W.unop).op =
    (((smallEtaleSliceRestrictAdj X U).unit.app F).hom.app W ≫
        (((smallEtaleSliceRestrictAdj U.left fEt).unit.app (R_U.obj F)).hom.app
            (op (U.hom.smallEtaleBaseChange.obj W.unop)) ≫
          ((sliceCompIso X f hf).hom.app F).hom.app
            (op (f.left.smallEtaleBaseChange.obj (U.hom.smallEtaleBaseChange.obj W.unop))))) ≫
      (R_V.obj F).obj.map ((smallEtaleBaseChangeComp f.left U.hom).hom.app W.unop).op
  rw [smallEtaleSliceRestrictAdj_unit_app_app X U F W.unop,
    smallEtaleSliceRestrictAdj_unit_app_app U.left fEt (R_U.obj F)
      (U.hom.smallEtaleBaseChange.obj W.unop)]
  have : Etale ((f.left.smallEtaleBaseChange.obj
      (U.hom.smallEtaleBaseChange.obj W.unop)).hom ≫ fEt.hom) :=
    MorphismProperty.comp_mem _ _ _
      (f.left.smallEtaleBaseChange.obj (U.hom.smallEtaleBaseChange.obj W.unop)).prop hf
  have hcompApp : ((sliceCompIso X f hf).hom.app F).hom.app
        (op (f.left.smallEtaleBaseChange.obj (U.hom.smallEtaleBaseChange.obj W.unop))) =
      eqToHom (smallEtaleSliceRestrict_obj_obj U.left fEt _
        (op (f.left.smallEtaleBaseChange.obj (U.hom.smallEtaleBaseChange.obj W.unop)))) ≫
      eqToHom (smallEtaleSliceRestrict_obj_obj X U F
        (op (Scheme.Etale.mk ((f.left.smallEtaleBaseChange.obj
          (U.hom.smallEtaleBaseChange.obj W.unop)).hom ≫ fEt.hom)))) ≫
      F.obj.map (sliceCompIsoW X f (f.left.smallEtaleBaseChange.obj
        (U.hom.smallEtaleBaseChange.obj W.unop))).inv.op ≫
      eqToHom (smallEtaleSliceRestrict_obj_obj X V F
        (op (f.left.smallEtaleBaseChange.obj (U.hom.smallEtaleBaseChange.obj W.unop)))).symm :=
    rfl
  rw [hcompApp, smallEtaleSliceRestrict_obj_map X V F, smallEtaleSliceRestrict_obj_map X U F]
  refine Eq.trans ?_ (congrArg (_ ≫ ·)
    (smallEtaleSliceRestrict_obj_map X V F
      ((smallEtaleBaseChangeComp f.left U.hom).hom.app W.unop).op)).symm
  let hV_end := smallEtaleSliceRestrict_obj_obj X V F
    (op ((f.left ≫ U.hom).smallEtaleBaseChange.obj W.unop))
  let hV_mid := smallEtaleSliceRestrict_obj_obj X V F
    (op (V.hom.smallEtaleBaseChange.obj W.unop))
  let hU_mid := smallEtaleSliceRestrict_obj_obj X U F
    (op (U.hom.smallEtaleBaseChange.obj W.unop))
  let hU_f := smallEtaleSliceRestrict_obj_obj X U F
    (op (Scheme.Etale.mk ((f.left.smallEtaleBaseChange.obj
      (U.hom.smallEtaleBaseChange.obj W.unop)).hom ≫ fEt.hom)))
  let hf_mid := smallEtaleSliceRestrict_obj_obj U.left fEt (R_U.obj F)
    (op (f.left.smallEtaleBaseChange.obj (U.hom.smallEtaleBaseChange.obj W.unop)))
  let hV_f := smallEtaleSliceRestrict_obj_obj X V F
    (op (f.left.smallEtaleBaseChange.obj (U.hom.smallEtaleBaseChange.obj W.unop)))
  refine (eqToHom_lhs_cancel hV_mid hV_end _ _).trans <|
    Eq.trans ?_ (eqToHom_rhs_cancel hU_mid hU_f hf_mid hV_f hV_end _ _ _ _).symm
  refine congrArg (· ≫ eqToHom hV_end.symm) ?_
  refine map_op_comp_two_eq_four F.obj _ _ _ _ _ _ (MorphismProperty.Over.Hom.ext ?_)
  change ((smallEtaleBaseChangeEq hw).hom.app W.unop).left ≫
      ((smallEtaleSliceSiteAdj X V).counit.app W.unop).left =
    ((smallEtaleBaseChangeComp f.left U.hom).hom.app W.unop).left ≫
      (sliceCompIsoW X f (f.left.smallEtaleBaseChange.obj
        (U.hom.smallEtaleBaseChange.obj W.unop))).inv.left ≫
      ((smallEtaleSliceSiteAdj U.left fEt).counit.app
        (U.hom.smallEtaleBaseChange.obj W.unop)).left ≫
      ((smallEtaleSliceSiteAdj X U).counit.app W.unop).left
  have h1 : ((smallEtaleBaseChangeEq hw).hom.app W.unop).left ≫
      ((smallEtaleSliceSiteAdj X V).counit.app W.unop).left =
      smallEtaleBaseChangeProj (f.left ≫ U.hom) W.unop :=
    (congrArg (_ ≫ ·) (smallEtaleSliceSiteAdj_counit_left X V W.unop)).trans
      (smallEtaleBaseChangeEq_hom_proj hw W.unop)
  have h2 : ((smallEtaleBaseChangeComp f.left U.hom).hom.app W.unop).left ≫
      (sliceCompIsoW X f (f.left.smallEtaleBaseChange.obj
        (U.hom.smallEtaleBaseChange.obj W.unop))).inv.left ≫
      ((smallEtaleSliceSiteAdj U.left fEt).counit.app
        (U.hom.smallEtaleBaseChange.obj W.unop)).left ≫
      ((smallEtaleSliceSiteAdj X U).counit.app W.unop).left =
      smallEtaleBaseChangeProj (f.left ≫ U.hom) W.unop :=
    (congrArg (_ ≫ ·) ((Category.id_comp _).trans
      (congrArg₂ (· ≫ ·)
        (smallEtaleSliceSiteAdj_counit_left U.left fEt (U.hom.smallEtaleBaseChange.obj W.unop))
        (smallEtaleSliceSiteAdj_counit_left X U W.unop)))).trans
      (smallEtaleBaseChangeComp_hom_proj f.left U.hom W.unop)
  exact h1.trans h2.symm

private lemma eqToHom_hchain_aux {C : Type*} [Category C] {A B D E G H : C}
    (h1 : A = B) (h2 : G = D) (h3 : E = G) (f : B ⟶ D) (g : D ⟶ H) :
    eqToHom h1.symm ≫ ((eqToHom h1 ≫ f ≫ eqToHom h2.symm) ≫ eqToHom h3.symm) ≫
      eqToHom h3 ≫ eqToHom h2 ≫ g = f ≫ g := by
  subst h1; subst h3; subst h2; simp

private lemma etaleH'AddEquivPullbackH_naturality_zero (X : Scheme.{u}) {U V : X.Etale}
    (f : V ⟶ U) (F : EtaleAbSheaf X) (x : F.H' 0 U) :
    etaleH'AddEquivPullbackH X V F 0 ((F.cohomologyPresheaf 0).map f.op x) =
      Sheaf.H.map
        ((smallEtalePullbackComp f.left U.hom).inv.app F ≫
          (smallEtalePullbackEq (MorphismProperty.Over.w f)).hom.app F) 0
        (smallEtaleHMap f.left ((smallEtalePullback AddCommGrpCat.{u} U.hom).obj F) 0
          (etaleH'AddEquivPullbackH X U F 0 x)) := by
  have hf : Etale f.left := Etale.of_comp f.left U.hom
  let fEt : U.left.Etale := MorphismProperty.Over.mk _ f.left hf
  let eU := smallEtalePullbackIsoSliceRestrict X U
  let eV := smallEtalePullbackIsoSliceRestrict X V
  let ef := smallEtalePullbackIsoSliceRestrict U.left fEt
  let hw : f.left ≫ U.hom = V.hom := MorphismProperty.Over.w f
  let τ : (smallEtalePullback AddCommGrpCat.{u} f.left).obj
      ((smallEtalePullback AddCommGrpCat.{u} U.hom).obj F) ⟶
      (smallEtalePullback AddCommGrpCat.{u} V.hom).obj F :=
    (smallEtalePullbackComp f.left U.hom).inv.app F ≫ (smallEtalePullbackEq hw).hom.app F
  let TU := etaleTop U.left
  let TV := f.left.smallEtaleBaseChange.obj TU
  let hTV := isTerminalBaseChangeTop f.left
  apply (Sheaf.H.equiv₀ ((smallEtalePullback AddCommGrpCat.{u} V.hom).obj F) hTV).injective
  apply (AddCommGrpCat.mono_iff_injective ((eV.hom.app F).hom.app (op TV))).mp inferInstance
  have hL0 := equiv₀_etaleH'AddEquivPullbackH X V F hTV
    ((F.cohomologyPresheaf 0).map f.op x :
      Abelian.Ext ((freeYonedaSheafFunctor X.smallEtaleTopology).obj V) F 0)
  refine hL0.trans ?_
  rw [Sheaf.H.equiv₀_naturality hTV (eV.hom.app F),
    ← Sheaf.H.map_comp_apply τ (eV.hom.app F),
    ← Sheaf.H.equiv₀_naturality hTV (τ ≫ eV.hom.app F),
    equiv₀_smallEtaleHMap f.left ((smallEtalePullback AddCommGrpCat.{u} U.hom).obj F)]
  have hunit : (smallEtaleAdjunction AddCommGrpCat.{u} f.left).unit.app
        ((smallEtalePullback AddCommGrpCat.{u} U.hom).obj F) ≫
      (smallEtalePushforward f.left AddCommGrpCat.{u}).map (τ ≫ eV.hom.app F) =
      eU.hom.app F ≫
        (smallEtaleSliceRestrictAdj U.left fEt).unit.app
          ((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).obj F) ≫
        (smallEtalePushforward f.left AddCommGrpCat.{u}).map ((sliceCompIso X f hf).hom.app F) := by
    have hcomp := pullbackComp_sliceRestrict_compat X f hf F
    dsimp only at hcomp
    have h1 : τ ≫ eV.hom.app F =
        (smallEtalePullback AddCommGrpCat.{u} f.left).map (eU.hom.app F) ≫
          ef.hom.app ((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).obj F) ≫
          (sliceCompIso X f hf).hom.app F := by
      have hinv : (smallEtalePullback AddCommGrpCat.{u} f.left).map (eU.hom.app F) ≫
          (smallEtalePullback AddCommGrpCat.{u} f.left).map (eU.inv.app F) = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app,
          CategoryTheory.Functor.map_id]
      refine (Category.id_comp (τ ≫ eV.hom.app F)).symm.trans ?_
      rw [← hinv, Category.assoc, Category.assoc]
      exact congrArg ((smallEtalePullback AddCommGrpCat.{u} f.left).map (eU.hom.app F) ≫ ·) hcomp
    rw [h1, CategoryTheory.Functor.map_comp]
    have hnat_u : (smallEtaleAdjunction AddCommGrpCat.{u} f.left).unit.app
          ((smallEtalePullback AddCommGrpCat.{u} U.hom).obj F) ≫
        (smallEtalePushforward f.left AddCommGrpCat.{u}).map
          ((smallEtalePullback AddCommGrpCat.{u} f.left).map (eU.hom.app F)) =
        eU.hom.app F ≫ (smallEtaleAdjunction AddCommGrpCat.{u} f.left).unit.app
          ((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).obj F) :=
      ((smallEtaleAdjunction AddCommGrpCat.{u} f.left).unit.naturality (eU.hom.app F)).symm
    rw [← Category.assoc, hnat_u, Category.assoc]
    have hmap2 : (smallEtalePushforward f.left AddCommGrpCat.{u}).map
        (ef.hom.app ((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).obj F) ≫
          (sliceCompIso X f hf).hom.app F) =
        (smallEtalePushforward fEt.hom AddCommGrpCat.{u}).map
          (ef.hom.app ((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).obj F)) ≫
        (smallEtalePushforward f.left AddCommGrpCat.{u}).map ((sliceCompIso X f hf).hom.app F) :=
      CategoryTheory.Functor.map_comp (smallEtalePushforward fEt.hom AddCommGrpCat.{u}) _ _
    refine congrArg (eU.hom.app F ≫ ·) ?_
    refine (congrArg (_ ≫ ·) hmap2).trans ?_
    exact (Category.assoc _ _ _).symm.trans <|
      congrArg (· ≫ (smallEtalePushforward f.left AddCommGrpCat.{u}).map
        ((sliceCompIso X f hf).hom.app F))
        (Adjunction.unit_leftAdjointUniq_hom_app
          (smallEtaleAdjunction AddCommGrpCat.{u} fEt.hom)
          (smallEtaleSliceRestrictAdj U.left fEt)
          ((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).obj F))
  have hunit_app := ConcreteCategory.congr_hom
    (congrArg (fun η ↦ η.hom.app (op TU)) hunit)
    (Sheaf.H.equiv₀ ((smallEtalePullback AddCommGrpCat.{u} U.hom).obj F) (isTerminalEtaleTop U.left)
      (etaleH'AddEquivPullbackH X U F 0 x))
  change _ = (((smallEtaleAdjunction AddCommGrpCat.{u} f.left).unit.app _ ≫
      (smallEtalePushforward f.left AddCommGrpCat.{u}).map (τ ≫ eV.hom.app F)).hom.app (op TU)).hom
      (Sheaf.H.equiv₀ ((smallEtalePullback AddCommGrpCat.{u} U.hom).obj F)
        (isTerminalEtaleTop U.left) (etaleH'AddEquivPullbackH X U F 0 x))
  rw [hunit_app]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply]
  change _ = (((sliceCompIso X f hf).hom.app F).hom.app (op TV)).hom
    ((((smallEtaleSliceRestrictAdj U.left fEt).unit.app
        ((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).obj F)).hom.app (op TU)).hom
      (((eU.hom.app F).hom.app (op TU)).hom
        (Sheaf.H.equiv₀ ((smallEtalePullback AddCommGrpCat.{u} U.hom).obj F)
          (isTerminalEtaleTop U.left) (etaleH'AddEquivPullbackH X U F 0 x))))
  have hU0 := equiv₀_etaleH'AddEquivPullbackH X U F (isTerminalEtaleTop U.left)
    (x : Abelian.Ext ((freeYonedaSheafFunctor X.smallEtaleTopology).obj U) F 0)
  rw [hU0, smallEtaleSliceRestrictAdj_unit_app_app U.left fEt _ TU,
    smallEtaleSliceRestrict_obj_map X U F]
  have : Etale (TV.hom ≫ fEt.hom) := MorphismProperty.comp_mem _ TV.hom fEt.hom TV.prop hf
  have hchain : (eqToHom (smallEtaleSliceRestrict_obj_obj X U F (op TU)).symm ≫
      ((eqToHom (smallEtaleSliceRestrict_obj_obj X U F (op TU)) ≫
        F.obj.map (((X.etaleLocalizationFunctor U).map
          ((smallEtaleSliceSiteAdj U.left fEt).counit.app TU)).left).op ≫
        eqToHom (smallEtaleSliceRestrict_obj_obj X U F
          (op (Scheme.Etale.mk (TV.hom ≫ fEt.hom)))).symm) ≫
      eqToHom (smallEtaleSliceRestrict_obj_obj U.left fEt _ (op TV)).symm) ≫
      ((sliceCompIso X f hf).hom.app F).hom.app (op TV)) =
      F.obj.map (((X.etaleLocalizationFunctor U).map
        ((smallEtaleSliceSiteAdj U.left fEt).counit.app TU)).left).op ≫
      F.obj.map (sliceCompIsoW X f TV).inv.op ≫
      eqToHom (smallEtaleSliceRestrict_obj_obj X V F (op TV)).symm := by
    have hcompApp : ((sliceCompIso X f hf).hom.app F).hom.app (op TV) =
        eqToHom (smallEtaleSliceRestrict_obj_obj U.left fEt _ (op TV)) ≫
        eqToHom (smallEtaleSliceRestrict_obj_obj X U F
          (op (Scheme.Etale.mk (TV.hom ≫ fEt.hom)))) ≫
        F.obj.map (sliceCompIsoW X f TV).inv.op ≫
        eqToHom (smallEtaleSliceRestrict_obj_obj X V F (op TV)).symm := rfl
    rw [hcompApp]
    exact eqToHom_hchain_aux
      (smallEtaleSliceRestrict_obj_obj X U F (op TU))
      (smallEtaleSliceRestrict_obj_obj X U F (op (Scheme.Etale.mk (TV.hom ≫ fEt.hom))))
      (smallEtaleSliceRestrict_obj_obj U.left fEt _ (op TV)) _ _
  change _ = ((eqToHom (smallEtaleSliceRestrict_obj_obj X U F (op TU)).symm ≫
      ((eqToHom (smallEtaleSliceRestrict_obj_obj X U F (op TU)) ≫
        F.obj.map (((X.etaleLocalizationFunctor U).map
          ((smallEtaleSliceSiteAdj U.left fEt).counit.app TU)).left).op ≫
        eqToHom (smallEtaleSliceRestrict_obj_obj X U F
          (op (Scheme.Etale.mk (TV.hom ≫ fEt.hom)))).symm) ≫
      eqToHom (smallEtaleSliceRestrict_obj_obj U.left fEt _ (op TV)).symm) ≫
      ((sliceCompIso X f hf).hom.app F).hom.app (op TV)).hom)
    ((F.obj.map (etaleTerminalToBase X U (etaleTop U.left)).op).hom
      (freeYonedaSheafSectionsEquiv X.smallEtaleTopology U F (Abelian.Ext.addEquiv₀ x)))
  rw [hchain]
  change (eqToHom (smallEtaleSliceRestrict_obj_obj X V F (op TV)).symm).hom
      ((F.obj.map (etaleTerminalToBase X V TV).op).hom
        (freeYonedaSheafSectionsEquiv X.smallEtaleTopology V F
          (Abelian.Ext.addEquiv₀ ((F.cohomologyPresheaf 0).map f.op x :
            Abelian.Ext ((freeYonedaSheafFunctor X.smallEtaleTopology).obj V) F 0)))) =
    (eqToHom (smallEtaleSliceRestrict_obj_obj X V F (op TV)).symm).hom
      (((F.obj.map (etaleTerminalToBase X U TU).op ≫
          F.obj.map (((X.etaleLocalizationFunctor U).map
            ((smallEtaleSliceSiteAdj U.left fEt).counit.app TU)).left).op ≫
          F.obj.map (sliceCompIsoW X f TV).inv.op).hom)
        (freeYonedaSheafSectionsEquiv X.smallEtaleTopology U F (Abelian.Ext.addEquiv₀ x)))
  refine congrArg (eqToHom (smallEtaleSliceRestrict_obj_obj X V F (op TV)).symm).hom ?_
  let x' : Abelian.Ext ((freeYonedaSheafFunctor X.smallEtaleTopology).obj U) F 0 := x
  let fx' : Abelian.Ext ((freeYonedaSheafFunctor X.smallEtaleTopology).obj V) F 0 :=
    (F.cohomologyPresheaf 0).map f.op x
  have hsec : freeYonedaSheafSectionsEquiv X.smallEtaleTopology V F (Abelian.Ext.addEquiv₀ fx') =
      (F.obj.map f.op).hom
        (freeYonedaSheafSectionsEquiv X.smallEtaleTopology U F (Abelian.Ext.addEquiv₀ x')) := by
    have hadd : Abelian.Ext.addEquiv₀ fx' =
        (freeYonedaSheafFunctor X.smallEtaleTopology).map f ≫ Abelian.Ext.addEquiv₀ x' := by
      apply Abelian.Ext.addEquiv₀.symm.injective
      rw [AddEquiv.symm_apply_apply]
      change (Abelian.Ext.mk₀ ((freeYonedaSheafFunctor X.smallEtaleTopology).map f)).comp x'
          (zero_add 0) = Abelian.Ext.mk₀ _
      have hx' : x' = Abelian.Ext.mk₀ (Abelian.Ext.addEquiv₀ x') :=
        (Abelian.Ext.addEquiv₀.symm_apply_apply x').symm
      conv_lhs => rw [hx']
      exact Abelian.Ext.mk₀_comp_mk₀ _ _
    rw [hadd]
    exact freeYonedaSheafSectionsEquiv_naturality_left X.smallEtaleTopology f F
      (Abelian.Ext.addEquiv₀ x')
  rw [hsec]
  change ((F.obj.map f.op ≫ F.obj.map (etaleTerminalToBase X V TV).op).hom) _ = _
  have hFL : F.obj.map f.op ≫ F.obj.map (etaleTerminalToBase X V TV).op =
      F.obj.map (etaleTerminalToBase X V TV ≫ f).op := (F.obj.map_comp _ _).symm
  have hFR1 : F.obj.map (((X.etaleLocalizationFunctor U).map
        ((smallEtaleSliceSiteAdj U.left fEt).counit.app TU)).left).op ≫
      F.obj.map (sliceCompIsoW X f TV).inv.op =
      F.obj.map ((sliceCompIsoW X f TV).inv ≫
        ((X.etaleLocalizationFunctor U).map
          ((smallEtaleSliceSiteAdj U.left fEt).counit.app TU)).left).op :=
    (F.obj.map_comp _ _).symm
  have hFR2 : F.obj.map (etaleTerminalToBase X U TU).op ≫
      F.obj.map ((sliceCompIsoW X f TV).inv ≫
        ((X.etaleLocalizationFunctor U).map
          ((smallEtaleSliceSiteAdj U.left fEt).counit.app TU)).left).op =
      F.obj.map (((sliceCompIsoW X f TV).inv ≫
        ((X.etaleLocalizationFunctor U).map
          ((smallEtaleSliceSiteAdj U.left fEt).counit.app TU)).left) ≫
        etaleTerminalToBase X U TU).op :=
    (F.obj.map_comp _ _).symm
  rw [hFL, hFR1, hFR2]
  refine congrArg (fun m ↦ (F.obj.map m).hom _) (congrArg Quiver.Hom.op
    (MorphismProperty.Over.Hom.ext ?_))
  change TV.hom ≫ f.left =
    (𝟙 TV.left ≫ ((smallEtaleSliceSiteAdj U.left fEt).counit.app TU).left) ≫ TU.hom
  exact (smallEtaleBaseChangeProj_comp_hom f.left TU).symm.trans <|
    congrArg (· ≫ TU.hom) <|
      (smallEtaleSliceSiteAdj_counit_left U.left fEt TU).symm.trans
        (Category.id_comp ((smallEtaleSliceSiteAdj U.left fEt).counit.app TU).left).symm

/-- **Naturality of `etaleH'AddEquivPullbackH`**: along any morphism `f : V ⟶ U` in `X.Etale`,
restriction on `F.cohomologyPresheaf q` corresponds to `smallEtaleHMap f.left` followed by the
canonical pullback-composition comparison. -/
theorem etaleH'AddEquivPullbackH_naturality (X : Scheme.{u}) {U V : X.Etale} (f : V ⟶ U)
    (F : EtaleAbSheaf X) (q : ℕ) (x : F.H' q U) :
    etaleH'AddEquivPullbackH X V F q ((F.cohomologyPresheaf q).map f.op x) =
      Sheaf.H.map
        ((smallEtalePullbackComp f.left U.hom).inv.app F ≫
          (smallEtalePullbackEq (MorphismProperty.Over.w f)).hom.app F) q
        (smallEtaleHMap f.left ((smallEtalePullback AddCommGrpCat.{u} U.hom).obj F) q
          (etaleH'AddEquivPullbackH X U F q x)) := by
  induction q generalizing F with
  | zero => exact etaleH'AddEquivPullbackH_naturality_zero X f F x
  | succ q ih =>
    have : IsGrothendieckAbelian.{u} (EtaleAbSheaf X) :=
      isGrothendieckAbelian_smallEtaleTopology X
    let I := Injective.under F
    let i : F ⟶ I := Injective.ι F
    let Q := cokernel i
    let SE : ShortComplex (EtaleAbSheaf X) :=
      ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
    have hSE : SE.ShortExact := ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_g_is_cokernel SE (cokernelIsCokernel i)) inferInstance inferInstance
    let xExt : Abelian.Ext ((freeYonedaSheafFunctor X.smallEtaleTopology).obj U) F (q + 1) := x
    have hx0 : xExt.comp (Abelian.Ext.mk₀ i) (add_zero (q + 1)) = 0 :=
      Abelian.Ext.eq_zero_of_injective _
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁
      ((freeYonedaSheafFunctor X.smallEtaleTopology).obj U) hSE xExt hx0 rfl
    have hx_eq : x = y.comp hSE.extClass rfl := hy.symm
    rw [hx_eq]
    have hδ_nat (W : X.Etale)
        (z : Abelian.Ext ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W) SE.X₃ q) :
        etaleH'AddEquivPullbackH X W F (q + 1) (z.comp hSE.extClass rfl) =
          Sheaf.H.δ (hSE.map_of_exact (smallEtalePullback AddCommGrpCat.{u} W.hom)) q (q + 1) rfl
            (etaleH'AddEquivPullbackH X W Q q z) := by
      rw [etaleH'AddEquivPullbackH_apply X W F (q + 1) (z.comp hSE.extClass rfl),
        etaleH'AddEquivPullbackH_apply X W Q q z,
        Abelian.Ext.mapExactFunctor_comp (smallEtalePullback AddCommGrpCat.{u} W.hom),
        ← Abelian.Ext.comp_assoc _ _ _ (zero_add q) rfl (zero_add (q + 1)),
        Abelian.Ext.mapExactFunctor_extClass (smallEtalePullback AddCommGrpCat.{u} W.hom)]
      rfl
    have hmap_δ : (F.cohomologyPresheaf (q + 1)).map f.op (y.comp hSE.extClass rfl) =
        ((Q.cohomologyPresheaf q).map f.op y).comp hSE.extClass rfl :=
      (Abelian.Ext.comp_assoc _ y hSE.extClass (zero_add q) rfl (zero_add (q + 1))).symm
    let hw : f.left ≫ U.hom = V.hom := MorphismProperty.Over.w f
    let τ : smallEtalePullback AddCommGrpCat.{u} U.hom ⋙
        smallEtalePullback AddCommGrpCat.{u} f.left ⟶
        smallEtalePullback AddCommGrpCat.{u} V.hom :=
      (smallEtalePullbackComp f.left U.hom).inv ≫ (smallEtalePullbackEq hw).hom
    let φ : (SE.map (smallEtalePullback AddCommGrpCat.{u} U.hom)).map
          (smallEtalePullback AddCommGrpCat.{u} f.left) ⟶
        SE.map (smallEtalePullback AddCommGrpCat.{u} V.hom) :=
      ShortComplex.homMk (τ.app F) (τ.app I) (τ.app Q)
        (τ.naturality i).symm (τ.naturality (cokernel.π i)).symm
    exact (congrArg (etaleH'AddEquivPullbackH X V F (q + 1)) hmap_δ).trans <|
      (hδ_nat V ((Q.cohomologyPresheaf q).map f.op y)).trans <|
      (congrArg (Sheaf.H.δ (hSE.map_of_exact (smallEtalePullback AddCommGrpCat.{u} V.hom))
        q (q + 1) rfl) (ih Q y)).trans <|
      (smallEtaleHMap_δ f.left
        (hSE.map_of_exact (smallEtalePullback AddCommGrpCat.{u} U.hom))
        (hSE.map_of_exact (smallEtalePullback AddCommGrpCat.{u} V.hom))
        φ q (q + 1) rfl (etaleH'AddEquivPullbackH X U Q q y)).symm.trans <|
      congrArg (Sheaf.H.map (τ.app F) (q + 1))
        (congrArg (smallEtaleHMap f.left ((smallEtalePullback AddCommGrpCat.{u} U.hom).obj F)
          (q + 1)) (hδ_nat U y).symm)

end SliceCohomologyPullback

end PaperLib.NumberTheory.Iwasawa.EtaleDim.SliceEtalePullback
