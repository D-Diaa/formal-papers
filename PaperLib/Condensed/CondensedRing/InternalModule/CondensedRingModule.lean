/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.Homology.ShortComplex.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Condensed.Basic
public import Mathlib.Condensed.Discrete.Basic
public import Mathlib.Condensed.Module
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Topology.Category.Stonean.EffectiveEpi
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs

import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.CategoryTheory.Sites.Coherent.ExtensiveSheaves
import Mathlib.CategoryTheory.Sites.Coherent.SheafComparison
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.PreservesSheafification
import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.Condensed.AB
import Mathlib.Condensed.Discrete.LocallyConstant
import Mathlib.Condensed.Discrete.Module
import Mathlib.Condensed.Epi
import Mathlib.Condensed.Equivalence
import Mathlib.Condensed.TopComparison
import Mathlib.Topology.Category.CompHaus.EffectiveEpi
import Mathlib.Topology.Category.CompHausLike.Limits
import Mathlib.Topology.Category.Profinite.EffectiveEpi
import Mathlib.Topology.Category.Stonean.Adjunctions
import Mathlib.Topology.Category.Stonean.Limits
import TauCeti.Algebra.Category.ModuleCat.Presheaf.InternalHom
import TauCeti.Algebra.Category.ModuleCat.Presheaf.MonoidalClosed
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Hom
import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Over
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import TauCeti.CategoryTheory.Monoidal.Closed.Basic
import TauCeti.CategoryTheory.Monoidal.Closed.Preadditive
import PaperLib.Condensed.Profinite.GleasonCover.GleasonTestSites

/-!
# Condensed Rings, Commutative Condensed Rings, and Internal Condensed Modules

This module develops the foundational algebra of condensed rings, commutative condensed rings,
and internal modules over a condensed ring (`SheafOfModules` over the coherent site `CompHaus`):

1. **Condensed Rings & Sectionwise Algebra**: `CondensedRingObj` (`Condensed.{u} RingCat.{u + 1}`)
   and `CondensedCommRingObj` (`Condensed.{u} CommRingCat.{u + 1}`), forgetful functor to
   condensed rings (`condensedCommRingToRing`), sectionwise ring/commutative-ring operations,
   and finite disjoint union sheaf characterization on `Stonean`.
2. **Condensed Modules Over a Condensed Ring (`CondensedModObj`)**: `SheafOfModules.{u + 1} A`
   for `A : CondensedRingObj.{u}`, sectionwise `Module` structure, unit and free condensed
   modules, section evaluation on `Stonean`, and exactness/faithfulness of the forgetful functor
   to `CondensedAb`.
3. **Discrete and Topological Condensed Rings**: `discreteToCondensedRingFunctor`, full
   faithfulness and adjunction with underlying global sections, continuous-map condensed rings
   associated to topological rings (including `ℤ_[p]`), and comparison with `CondensedMod R`.
4. **Limits, Filtered Colimits, Base Change, and Internal Hom**: completeness, cocompleteness,
   abelian structure, finite biproducts, restriction and extension of scalars adjunction, and
   closed monoidal tensor and internal Hom functors via the small model of `CompHaus`.

## Main declarations

* `Condensed.ProfiniteAnalytic.CondensedRingObj`, `CondensedCommRingObj`,
  `condensedCommRingToRing`: condensed rings and commutative condensed rings.
* `Condensed.ProfiniteAnalytic.CondensedModObj`, `CondensedCommModObj`,
  `unitCondensedMod`, `freeCondensedMod`, `condensedModToSheafAddCommGrp`,
  `condensedModToCondensedAb`, `shortExact_map_condensedModToCondensedAb`: internal condensed
  modules, free generators, and exact forgetful functors.
* `Condensed.ProfiniteAnalytic.discreteToCondensedRingFunctor`, `discreteModEquivCondensedModObj`,
  `topRingToCondensedRing`, `pAdicIntCondensedCommRing`: discrete and topological condensed rings.
* `Condensed.ProfiniteAnalytic.condensedRestrictScalars`, `condensedExtendScalars`,
  `condensedExtendRestrictAdjunction`, `condensedCommModTensor`, `condensedCommModInternalHom`,
  `condensedCommModTensorHomAdjunction`: limits, colimits, abelian structure, scalar adjunctions,
  and closed monoidal tensor–Hom structure.
-/

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite

namespace Condensed.ProfiniteAnalytic

private noncomputable abbrev SmallCompHaus : Type (u + 1) :=
  SmallModel.{u + 1, u, u + 1} CompHaus.{u}

private noncomputable instance instSmallCategorySmallCompHaus :
    SmallCategory SmallCompHaus.{u} :=
  CategoryTheory.smallCategorySmallModel.{u + 1, u, u + 1} CompHaus.{u}

private noncomputable abbrev smallCompHausSite :
    GrothendieckTopology SmallCompHaus.{u} :=
  (CategoryTheory.equivSmallModel.{u + 1, u, u + 1} CompHaus.{u}).inverse.inducedTopology
    (coherentTopology CompHaus.{u})

private lemma hasSheafify_coherent_of_small {A : Type (u + 2)} [Category.{u + 1} A]
    (h : ∀ {D : Type (u + 1)} [SmallCategory D] (K : GrothendieckTopology D), HasSheafify K A) :
    HasSheafify (coherentTopology CompHaus.{u}) A :=
  let _ : HasSheafify ((CategoryTheory.equivSmallModel.{u + 1, u, u +
    1} CompHaus.{u}).inverse.inducedTopology
      (coherentTopology CompHaus.{u})) A :=
    @h SmallCompHaus.{u} instSmallCategorySmallCompHaus _
  CategoryTheory.hasSheafifyEssentiallySmallSite.{u, u + 1, u + 1, u + 2, u + 1}
    (coherentTopology CompHaus.{u}) A

private noncomputable instance instHasSheafifyInducedRingCat :
    HasSheafify smallCompHausSite.{u} RingCat.{u + 1} :=
  @inferInstance (HasSheafify smallCompHausSite.{u} RingCat.{u + 1})
    (by
      let _ : SmallCategory SmallCompHaus.{u} := instSmallCategorySmallCompHaus
      exact inferInstance)

private noncomputable instance instHasSheafifyCoherentRingCat :
    HasSheafify (coherentTopology CompHaus.{u}) RingCat.{u + 1} :=
  hasSheafify_coherent_of_small (fun _ ↦ inferInstance)

private noncomputable instance instHasSheafifyInducedCommRingCat :
    HasSheafify smallCompHausSite.{u} CommRingCat.{u + 1} :=
  @inferInstance (HasSheafify smallCompHausSite.{u} CommRingCat.{u + 1})
    (by
      let _ : SmallCategory SmallCompHaus.{u} := instSmallCategorySmallCompHaus
      exact inferInstance)

private noncomputable instance instHasSheafifyCoherentCommRingCat :
    HasSheafify (coherentTopology CompHaus.{u}) CommRingCat.{u + 1} :=
  hasSheafify_coherent_of_small (fun _ ↦ inferInstance)

private noncomputable instance instHasSheafifyInducedAddCommGrpCat :
    HasSheafify smallCompHausSite.{u} AddCommGrpCat.{u + 1} :=
  @inferInstance (HasSheafify smallCompHausSite.{u} AddCommGrpCat.{u + 1})
    (by
      let _ : SmallCategory SmallCompHaus.{u} := instSmallCategorySmallCompHaus
      exact inferInstance)

private noncomputable instance instHasSheafifyCoherentAddCommGrpCat :
    HasSheafify (coherentTopology CompHaus.{u}) AddCommGrpCat.{u + 1} :=
  hasSheafify_coherent_of_small (fun _ ↦ inferInstance)

private noncomputable instance instWEqualsLocallyBijectiveInducedAddCommGrpCat :
    smallCompHausSite.{u}.WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
  @inferInstance (smallCompHausSite.{u}.WEqualsLocallyBijective AddCommGrpCat.{u + 1})
    (by
      let _ : SmallCategory SmallCompHaus.{u} := instSmallCategorySmallCompHaus
      exact inferInstance)

private noncomputable instance instWEqualsLocallyBijectiveCoherentAddCommGrpCat :
    (coherentTopology CompHaus.{u}).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
  CategoryTheory.GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{
    u, u + 1, u + 1, u + 2, u + 1}
    (coherentTopology CompHaus.{u}) (A := AddCommGrpCat.{u + 1})

private noncomputable def addCommGrpToModuleULiftInt :
    AddCommGrpCat.{u + 1} ⥤ ModuleCat.{u + 1} (ULift.{u + 1, 0} ℤ) where
  obj M :=
    let _ : Module (ULift.{u + 1, 0} ℤ) M :=
      Module.compHom M
        { toFun := ULift.down
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
    ModuleCat.of (ULift.{u + 1, 0} ℤ) M
  map {M N} f :=
    let _ : Module (ULift.{u + 1, 0} ℤ) M :=
      Module.compHom M
        { toFun := ULift.down
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
    let _ : Module (ULift.{u + 1, 0} ℤ) N :=
      Module.compHom N
        { toFun := ULift.down
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
    ModuleCat.ofHom
      { toFun := f.hom
        map_add' := f.hom.map_add
        map_smul' := fun ⟨n⟩ x ↦ map_zsmul f.hom n x }
  map_id _ := rfl
  map_comp _ _ := rfl

private noncomputable def addCommGrpEquivModuleULiftInt :
    AddCommGrpCat.{u + 1} ≌ ModuleCat.{u + 1} (ULift.{u + 1, 0} ℤ) where
  functor := addCommGrpToModuleULiftInt.{u}
  inverse := forget₂ (ModuleCat.{u + 1} (ULift.{u + 1, 0} ℤ)) AddCommGrpCat.{u + 1}
  unitIso := Iso.refl _
  counitIso := NatIso.ofComponents
    (fun M ↦
      ModuleCat.isoMk (Iso.refl _) (fun ⟨n⟩ ↦ by
        apply AddCommGrpCat.hom_ext
        ext x
        have hsmul : ∀ (k : ℤ) (y : M),
            (M.smul (⟨k⟩ : ULift.{u + 1, 0} ℤ)).asHom y = k • y := by
          intro k y
          induction k using Int.induction_on with
          | zero =>
            have hz : (⟨0⟩ : ULift.{u + 1, 0} ℤ) = 0 := rfl
            rw [hz, map_zero, zero_zsmul]
            rfl
          | succ i ih =>
            have ha : (⟨(i : ℤ) + 1⟩ : ULift.{u + 1, 0} ℤ) =
                (⟨(i : ℤ)⟩ : ULift.{u + 1, 0} ℤ) + 1 := rfl
            rw [ha, map_add, map_one, add_zsmul, one_zsmul]
            have hadd : (M.smul ⟨(i : ℤ)⟩ + 1).asHom y = (M.smul ⟨(i : ℤ)⟩).asHom y + y := rfl
            rw [hadd, ih]
          | pred i ih =>
            have hs : (⟨-(i : ℤ) - 1⟩ : ULift.{u + 1, 0} ℤ) =
                (⟨-(i : ℤ)⟩ : ULift.{u + 1, 0} ℤ) - 1 := rfl
            rw [hs, map_sub, map_one, sub_zsmul, one_zsmul]
            have hsub : (M.smul ⟨-(i : ℤ)⟩ - 1).asHom y = (M.smul ⟨-(i : ℤ)⟩).asHom y - y := rfl
            rw [hsub, ih, ← sub_eq_add_neg]
        change (M.smul (⟨n⟩ : ULift.{u + 1, 0} ℤ)).asHom x = n • x
        exact hsmul n x))
    (fun _ ↦ rfl)
  functor_unitIso_comp _ := rfl

private noncomputable instance instIsRightAdjointAddCommGrpToModuleULiftInt :
    addCommGrpToModuleULiftInt.{u}.IsRightAdjoint :=
  inferInstanceAs addCommGrpEquivModuleULiftInt.{u}.symm.inverse.IsRightAdjoint

private noncomputable instance instIsRightAdjointForgetModuleULiftInt :
    (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1, 0} ℤ)) AddCommGrpCat.{u + 1}).IsRightAdjoint :=
  inferInstanceAs addCommGrpEquivModuleULiftInt.{u}.inverse.IsRightAdjoint

private noncomputable instance instHasSheafComposeAddCommGrpToModuleULiftInt :
    (coherentTopology CompHaus.{u}).HasSheafCompose addCommGrpToModuleULiftInt.{u} :=
  inferInstance

private noncomputable instance instHasSheafComposeForgetModuleULiftInt :
    (coherentTopology CompHaus.{u}).HasSheafCompose
      (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1, 0} ℤ)) AddCommGrpCat.{u + 1}) :=
  inferInstance

private noncomputable def sheafComposeAddCommGrpEquivModuleULiftInt :
    Sheaf (coherentTopology CompHaus.{u}) AddCommGrpCat.{u + 1} ≌ CondensedAb.{u} where
  functor := sheafCompose (coherentTopology CompHaus.{u}) addCommGrpToModuleULiftInt.{u}
  inverse := sheafCompose (coherentTopology CompHaus.{u})
    (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1, 0} ℤ)) AddCommGrpCat.{u + 1})
  unitIso := NatIso.ofComponents
    (fun X ↦
      { hom := ⟨𝟙 _⟩
        inv := ⟨𝟙 _⟩
        hom_inv_id := by ext1; exact Category.id_comp _
        inv_hom_id := by ext1; exact Category.id_comp _ })
    (fun _ ↦ rfl)
  counitIso := NatIso.ofComponents
    (fun Y ↦
      let e := NatIso.ofComponents
        (fun X ↦ addCommGrpEquivModuleULiftInt.{u}.counitIso.app (Y.obj.obj X))
        (fun _ ↦ rfl)
      { hom := ⟨e.hom⟩
        inv := ⟨e.inv⟩
        hom_inv_id := by ext1; exact NatTrans.congr_app e.hom_inv_id _
        inv_hom_id := by ext1; exact NatTrans.congr_app e.inv_hom_id _ })
    (fun _ ↦ rfl)
  functor_unitIso_comp X := by
    apply Sheaf.hom_ext
    ext1
    funext S
    apply ModuleCat.hom_ext
    ext x
    rfl

private noncomputable instance instIsEquivalenceSheafComposeAddCommGrp :
    (sheafCompose (coherentTopology CompHaus.{u}) addCommGrpToModuleULiftInt.{u}).IsEquivalence :=
  inferInstanceAs sheafComposeAddCommGrpEquivModuleULiftInt.{u}.functor.IsEquivalence

private noncomputable instance instIsLeftAdjointSheafComposeAddCommGrp :
    (sheafCompose (coherentTopology CompHaus.{u}) addCommGrpToModuleULiftInt.{u}).IsLeftAdjoint :=
  inferInstanceAs sheafComposeAddCommGrpEquivModuleULiftInt.{u}.functor.IsLeftAdjoint

private noncomputable instance instIsRightAdjointSheafComposeAddCommGrp :
    (sheafCompose (coherentTopology CompHaus.{u}) addCommGrpToModuleULiftInt.{u}).IsRightAdjoint :=
  inferInstanceAs sheafComposeAddCommGrpEquivModuleULiftInt.{u}.symm.inverse.IsRightAdjoint

private lemma preservesZeroMorphisms_sheafComposeAddCommGrp :
    (sheafCompose (coherentTopology CompHaus.{u})
      addCommGrpToModuleULiftInt.{u}).PreservesZeroMorphisms := by
  refine ⟨fun X Y ↦ ?_⟩
  apply Sheaf.hom_ext
  ext1
  funext S
  apply ModuleCat.hom_ext
  ext x
  rfl

private instance instAdditiveSheafComposeAddCommGrp :
    (sheafCompose (coherentTopology CompHaus.{u}) addCommGrpToModuleULiftInt.{u}).Additive where
  map_add {X Y f g} := by
    apply Sheaf.hom_ext
    ext1
    funext S
    apply ModuleCat.hom_ext
    ext x
    rfl

private lemma hasSheafifyCoherentAddCommGrpCat :
    HasSheafify (coherentTopology CompHaus.{u}) AddCommGrpCat.{u + 1} :=
  hasSheafify_coherent_of_small.{u} (fun _ ↦ inferInstance)

private lemma wEqualsLocallyBijectiveCoherentAddCommGrpCat :
    (coherentTopology CompHaus.{u}).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
  let _ : smallCompHausSite.{u}.WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    @inferInstance (smallCompHausSite.{u}.WEqualsLocallyBijective AddCommGrpCat.{u + 1})
      (by
        let _ : SmallCategory SmallCompHaus.{u} := instSmallCategorySmallCompHaus
        exact inferInstance)
  CategoryTheory.GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{
    u, u + 1, u + 1, u + 2, u + 1}
    (coherentTopology CompHaus.{u}) (A := AddCommGrpCat.{u + 1})

public section

/-! ### 1. Condensed Rings and Commutative Condensed Rings -/

/-- A condensed ring in universe `u`: a sheaf of rings on `CompHaus.{u}` for the coherent
Grothendieck topology. -/
abbrev CondensedRingObj : Type (u + 2) :=
  Condensed.{u} RingCat.{u + 1}

/-- A commutative condensed ring in universe `u`: a sheaf of commutative rings on
`CompHaus.{u}` for the coherent Grothendieck topology. -/
abbrev CondensedCommRingObj : Type (u + 2) :=
  Condensed.{u} CommRingCat.{u + 1}

/-- View a commutative condensed ring `A : CondensedCommRingObj.{u}` as a condensed ring. -/
abbrev CondensedCommRingObj.toCondensedRing (A : CondensedCommRingObj.{u}) :
    CondensedRingObj.{u} :=
  TauCeti.SheafOfModules.ringCatSheaf A

/-- The forgetful functor from commutative condensed rings to condensed rings. -/
noncomputable def condensedCommRingToRing :
    CondensedCommRingObj.{u} ⥤ CondensedRingObj.{u} :=
  sheafCompose (coherentTopology CompHaus.{u}) (forget₂ CommRingCat RingCat.{u + 1})

@[simp]
lemma condensedCommRingToRing_obj (A : CondensedCommRingObj.{u}) :
    condensedCommRingToRing.obj A = A.toCondensedRing := by
  ext1
  rfl

section CondensedRingAlgebra

variable (A B : CondensedRingObj.{u})

/-- Sectionwise `Ring` structure on `A(S)` for a condensed ring `A` and `S : CompHaus.{u}`. -/
@[instance_reducible] noncomputable def condensedRingSectionRing (S : CompHaus.{u}ᵒᵖ) :
    Ring (A.obj.obj S) :=
  inferInstance

/-- Sectionwise `CommRing` structure on `A(S)` for a commutative condensed ring `A`. -/
@[instance_reducible] noncomputable def condensedCommRingSectionCommRing
    (A : CondensedCommRingObj.{u}) (S : CompHaus.{u}ᵒᵖ) :
    CommRing (A.obj.obj S) :=
  inferInstance

@[scoped simp]
lemma condensedRing_map_one {S T : CompHaus.{u}ᵒᵖ} (f : S ⟶ T) :
    A.obj.map f (1 : A.obj.obj S) = 1 :=
  (A.obj.map f).hom.map_one

@[scoped simp]
lemma condensedRing_map_mul {S T : CompHaus.{u}ᵒᵖ} (f : S ⟶ T) (x y : A.obj.obj S) :
    A.obj.map f (x * y) = A.obj.map f x * A.obj.map f y :=
  (A.obj.map f).hom.map_mul x y

@[scoped simp]
lemma condensedRing_map_add {S T : CompHaus.{u}ᵒᵖ} (f : S ⟶ T) (x y : A.obj.obj S) :
    A.obj.map f (x + y) = A.obj.map f x + A.obj.map f y :=
  (A.obj.map f).hom.map_add x y

@[scoped simp]
lemma condensedRing_map_zero {S T : CompHaus.{u}ᵒᵖ} (f : S ⟶ T) :
    A.obj.map f (0 : A.obj.obj S) = 0 :=
  (A.obj.map f).hom.map_zero

@[scoped simp]
lemma condensedRingHom_app_one {A B : CondensedRingObj.{u}} (φ : A ⟶ B) (S : CompHaus.{u}ᵒᵖ) :
    φ.hom.app S (1 : A.obj.obj S) = 1 :=
  (φ.hom.app S).hom.map_one

@[scoped simp]
lemma condensedRingHom_app_mul {A B : CondensedRingObj.{u}} (φ : A ⟶ B) (S : CompHaus.{u}ᵒᵖ)
    (x y : A.obj.obj S) :
    φ.hom.app S (x * y) = φ.hom.app S x * φ.hom.app S y :=
  (φ.hom.app S).hom.map_mul x y

@[scoped simp]
lemma condensedRingHom_app_add {A B : CondensedRingObj.{u}} (φ : A ⟶ B) (S : CompHaus.{u}ᵒᵖ)
    (x y : A.obj.obj S) :
    φ.hom.app S (x + y) = φ.hom.app S x + φ.hom.app S y :=
  (φ.hom.app S).hom.map_add x y

@[scoped simp]
lemma condensedRingHom_app_zero {A B : CondensedRingObj.{u}} (φ : A ⟶ B) (S : CompHaus.{u}ᵒᵖ) :
    φ.hom.app S (0 : A.obj.obj S) = 0 :=
  (φ.hom.app S).hom.map_zero

/-- Two morphisms of condensed rings `φ, ψ : A ⟶ B` coincide if and only if their components on
all extremally disconnected profinite spaces `S : Stonean.{u}` coincide. -/
theorem condensedRingHom_ext_iff_stonean {A B : CondensedRingObj.{u}} (φ ψ : A ⟶ B) :
    φ = ψ ↔ ∀ S : Stonean.{u}, φ.hom.app ⟨S.compHaus⟩ = ψ.hom.app ⟨S.compHaus⟩ := by
  refine ⟨fun h S ↦ h ▸ rfl, fun h ↦ ?_⟩
  apply (Condensed.StoneanCompHaus.equivalence RingCat.{u + 1}).inverse.map_injective
  ext1
  exact NatTrans.ext (funext fun ⟨S⟩ ↦ h S)

/-- Clausen–Scholze finite disjoint union condition for a presheaf of rings on `Stonean.{u}` to
define a condensed ring via the `Stonean`–`CompHaus` sheaf equivalence. -/
theorem condensedRing_stonean_finiteDisjointUnion_iff
    (F : Stonean.{u}ᵒᵖ ⥤ RingCat.{u + 1}) :
    Presheaf.IsSheaf (coherentTopology Stonean.{u}) F ↔
      ∀ (n : ℕ) (S : Fin n → Stonean.{u}),
        Nonempty (IsLimit (Fan.mk (F.obj ⟨∐ S⟩) (fun i ↦ F.map (Sigma.ι S i).op))) :=
  finiteDisjointUnion_sheafCondition_iff F

end CondensedRingAlgebra

/-! ### 2. Condensed Modules Over a Condensed Ring (`CondensedModObj`) -/

/-- The category of internal condensed left modules over a condensed ring `A : CondensedRingObj`,
realized as `SheafOfModules.{u + 1} A` on the coherent site `CompHaus.{u}`. -/
abbrev CondensedModObj (A : CondensedRingObj.{u}) : Type (u + 2) :=
  SheafOfModules.{u + 1} A

/-- The category of condensed modules over a commutative condensed ring
`A : CondensedCommRingObj.{u}`. -/
abbrev CondensedCommModObj (A : CondensedCommRingObj.{u}) : Type (u + 2) :=
  SheafOfModules.{u + 1} A.toCondensedRing

section CondensedModuleAPI

variable (A : CondensedRingObj.{u})

/-- Sectionwise module structure on `M(S)` over `A(S)` for `M : CondensedModObj.{u} A`. -/
@[instance_reducible] noncomputable def condensedModSectionModule
    (M : CondensedModObj.{u} A) (S : CompHaus.{u}ᵒᵖ) :
    Module (A.obj.obj S) (M.val.obj S) :=
  inferInstance

/-- Sectionwise module structure over a commutative condensed ring `A`. -/
@[instance_reducible] noncomputable def condensedCommModSectionModule
    (A : CondensedCommRingObj.{u}) (M : CondensedCommModObj.{u} A) (S : CompHaus.{u}ᵒᵖ) :
    Module (A.obj.obj S) (M.val.obj S) :=
  inferInstance

/-- The free rank-1 condensed `A`-module (tensor unit `A` viewed as a module over itself). -/
noncomputable def unitCondensedMod : CondensedModObj.{u} A :=
  SheafOfModules.unit A

/-- The free condensed `A`-module `A^(I)` on an index type `I : Type (u + 1)`. -/
noncomputable def freeCondensedMod (I : Type (u + 1)) : CondensedModObj.{u} A :=
  SheafOfModules.free I

/-- Universal property of the rank-1 free condensed module `unitCondensedMod A`: morphisms
`unitCondensedMod A ⟶ M` correspond bijectively to global sections `M.sections`. -/
noncomputable def unitCondensedModHomEquiv (M : CondensedModObj.{u} A) :
    (unitCondensedMod A ⟶ M) ≃ M.sections :=
  SheafOfModules.unitHomEquiv M

/-- Universal property of free condensed modules `freeCondensedMod A I`: morphisms
`freeCondensedMod A I ⟶ M` correspond bijectively to `I`-indexed families of global sections. -/
noncomputable def freeCondensedModHomEquiv
    (M : CondensedModObj.{u} A) (I : Type (u + 1)) :
    (freeCondensedMod A I ⟶ M) ≃ (I → M.sections) :=
  SheafOfModules.freeHomEquiv M

/-- Forgetful functor sending a condensed `A`-module to its underlying sheaf of abelian
groups on `CompHaus.{u}`. -/
noncomputable abbrev condensedModToSheafAddCommGrp :
    CondensedModObj.{u} A ⥤ Sheaf (coherentTopology CompHaus.{u}) AddCommGrpCat.{u + 1} :=
  SheafOfModules.toSheaf.{u + 1} A

/-- Forgetful functor sending a condensed `A`-module to its underlying condensed abelian
group (`CondensedAb.{u}`). -/
noncomputable def condensedModToCondensedAb :
    CondensedModObj.{u} A ⥤ CondensedAb.{u} :=
  condensedModToSheafAddCommGrp.{u} A ⋙
    sheafCompose (coherentTopology CompHaus.{u}) addCommGrpToModuleULiftInt.{u}

/-- Underlying-type equivalence on `X`-sections induced by `condensedModToCondensedAb A`. -/
noncomputable def condensedModToCondensedAbSectionEquiv
    (M : CondensedModObj.{u} A) (X : CompHaus.{u}ᵒᵖ) :
    (M.val.obj X : Type (u + 1)) ≃
      (((condensedModToCondensedAb.{u} A).obj M).obj.obj X : Type (u + 1)) :=
  Equiv.refl _

lemma condensedModToCondensedAb_hom_apply {M N : CondensedModObj.{u} A}
    (φ : M ⟶ N) (X : CompHaus.{u}ᵒᵖ) (x : M.val.obj X) :
    condensedModToCondensedAbSectionEquiv A N X ((φ.val.app X).hom x) =
      (((condensedModToCondensedAb.{u} A).map φ).hom.app X).hom
        (condensedModToCondensedAbSectionEquiv A M X x) := by
  rfl

/-- The forgetful functor `condensedModToCondensedAb A` preserves zero morphisms. -/
instance instPreservesZeroMorphismsCondensedModToCondensedAb :
    (condensedModToCondensedAb.{u} A).PreservesZeroMorphisms := by
  let G := sheafCompose (coherentTopology CompHaus.{u}) addCommGrpToModuleULiftInt.{u}
  let _ : G.PreservesZeroMorphisms := preservesZeroMorphisms_sheafComposeAddCommGrp
  exact CategoryTheory.Functor.preservesZeroMorphisms_comp (condensedModToSheafAddCommGrp.{u} A) G

/-- Evaluation of a condensed `A`-module on an extremally disconnected profinite space
`S : Stonean.{u}`. -/
noncomputable def evalStoneanCondensedMod (S : Stonean.{u}) :
    CondensedModObj.{u} A ⥤ ModuleCat.{u + 1} (A.obj.obj ⟨S.compHaus⟩) :=
  SheafOfModules.evaluation A ⟨S.compHaus⟩

lemma condensedMod_smul_map {M : CondensedModObj.{u} A} {S T : CompHaus.{u}ᵒᵖ}
    (f : S ⟶ T) (a : A.obj.obj S) (m : M.val.obj S) :
    M.val.map f (a • m) = A.obj.map f a • M.val.map f m :=
  M.val.map_smul f a m

lemma condensedModHom_map_smul {M N : CondensedModObj.{u} A} (φ : M ⟶ N)
    (S : CompHaus.{u}ᵒᵖ) (a : A.obj.obj S) (m : M.val.obj S) :
    φ.val.app S (a • m) = a • φ.val.app S m :=
  (φ.val.app S).hom.map_smul a m

/-- Two morphisms of condensed `A`-modules agree if and only if they agree on all `Stonean`
test objects. -/
theorem condensedModHom_ext_iff_stonean {M N : CondensedModObj.{u} A} (φ ψ : M ⟶ N) :
    φ = ψ ↔ ∀ S : Stonean.{u}, φ.val.app ⟨S.compHaus⟩ = ψ.val.app ⟨S.compHaus⟩ := by
  refine ⟨fun h S ↦ h ▸ rfl, fun h ↦ ?_⟩
  apply (SheafOfModules.toSheaf.{u + 1} A).map_injective
  apply (Condensed.StoneanCompHaus.equivalence AddCommGrpCat.{u + 1}).inverse.map_injective
  ext1
  exact NatTrans.ext (funext fun ⟨S⟩ ↦ by
    ext m
    exact ConcreteCategory.congr_hom (h S) m)

/-- A morphism `φ : M ⟶ N` of condensed `A`-modules is an isomorphism if and only if its
component on every `S : Stonean.{u}` is an isomorphism of `A(S)`-modules. -/
theorem condensedModHom_isIso_iff_stonean {M N : CondensedModObj.{u} A} (φ : M ⟶ N) :
    IsIso φ ↔ ∀ S : Stonean.{u}, IsIso (φ.val.app ⟨S.compHaus⟩) := by
  refine ⟨fun h S ↦ ?_, fun h ↦ ?_⟩
  · exact (SheafOfModules.evaluation A ⟨S.compHaus⟩).map_isIso φ
  · have hAb : ∀ S : Stonean.{u},
        IsIso (((SheafOfModules.toSheaf.{u + 1} A).map φ).hom.app ⟨S.compHaus⟩) := by
      intro S
      have hcomp : IsIso (φ.val.app ⟨S.compHaus⟩) := h S
      rw [ConcreteCategory.isIso_iff_bijective] at hcomp ⊢
      exact hcomp
    have hSheaf : IsIso ((SheafOfModules.toSheaf.{u + 1} A).map φ) := by
      let F := (Condensed.StoneanCompHaus.equivalence AddCommGrpCat.{u + 1}).inverse
      have hF : IsIso (F.map ((SheafOfModules.toSheaf.{u + 1} A).map φ)) := by
        rw [← isIso_iff_of_reflects_iso _
          (sheafToPresheaf (coherentTopology Stonean.{u}) AddCommGrpCat.{u + 1})]
        rw [NatTrans.isIso_iff_isIso_app]
        rintro ⟨S⟩
        exact hAb S
      exact isIso_of_reflects_iso _ F
    exact isIso_of_reflects_iso φ (SheafOfModules.toSheaf.{u + 1} A)

/-- The forgetful functor `condensedModToSheafAddCommGrp A` preserves short exact sequences. -/
theorem shortExact_map_condensedModToSheafAddCommGrp
    {S : ShortComplex (CondensedModObj.{u} A)} (hS : S.ShortExact) :
    (S.map (condensedModToSheafAddCommGrp.{u} A)).ShortExact :=
  TauCeti.SheafOfModules.shortExact_map_toSheaf (R := A) hS

/-- The forgetful functor `condensedModToCondensedAb A : CondensedModObj.{u} A ⥤ CondensedAb.{u}`
preserves short exact sequences. -/
theorem shortExact_map_condensedModToCondensedAb
    {S : ShortComplex (CondensedModObj.{u} A)} (hS : S.ShortExact) :
    (S.map (condensedModToCondensedAb.{u} A)).ShortExact := by
  let G := sheafCompose (coherentTopology CompHaus.{u}) addCommGrpToModuleULiftInt.{u}
  let _ : G.Additive := instAdditiveSheafComposeAddCommGrp
  let _ : G.PreservesZeroMorphisms := preservesZeroMorphisms_sheafComposeAddCommGrp
  have h1 : (S.map (condensedModToSheafAddCommGrp.{u} A)).ShortExact :=
    shortExact_map_condensedModToSheafAddCommGrp.{u} A hS
  have _ : Mono (G.map (S.map (condensedModToSheafAddCommGrp.{u} A)).f) := by
    have _ : Mono (S.map (condensedModToSheafAddCommGrp.{u} A)).f := h1.mono_f
    exact G.map_mono _
  have _ : Epi (G.map (S.map (condensedModToSheafAddCommGrp.{u} A)).g) := by
    have _ : Epi (S.map (condensedModToSheafAddCommGrp.{u} A)).g := h1.epi_g
    exact G.map_epi _
  have hmap : ((S.map (condensedModToSheafAddCommGrp.{u} A)).map G).ShortExact :=
    h1.map G
  have hEq : S.map (condensedModToCondensedAb.{u} A) =
      (S.map (condensedModToSheafAddCommGrp.{u} A)).map G :=
    ShortComplex.map_comp S (condensedModToSheafAddCommGrp.{u} A) G
  exact hEq ▸ hmap

end CondensedModuleAPI

/-! ### 3. Discrete and Topological Condensed Rings -/

/-- The discrete condensed ring functor `RingCat.{u + 1} ⥤ CondensedRingObj.{u}`, sending an
ordinary ring `R` to the constant sheaf `R` on `CompHaus.{u}`. -/
noncomputable def discreteToCondensedRingFunctor :
    RingCat.{u + 1} ⥤ CondensedRingObj.{u} :=
  Condensed.discrete.{u} RingCat.{u + 1}

/-- The discrete commutative condensed ring functor
`CommRingCat.{u + 1} ⥤ CondensedCommRingObj.{u}`. -/
noncomputable def discreteToCondensedCommRingFunctor :
    CommRingCat.{u + 1} ⥤ CondensedCommRingObj.{u} :=
  Condensed.discrete.{u} CommRingCat.{u + 1}

/-- Adjunction `discreteToCondensedRingFunctor ⊣ Condensed.underlying RingCat.{u + 1}` between
discrete condensed rings and global sections at the terminal point `*`. -/
noncomputable def discreteCondensedRingAdjunction :
    discreteToCondensedRingFunctor.{u} ⊣ Condensed.underlying.{u} RingCat.{u + 1} :=
  Condensed.discreteUnderlyingAdj RingCat.{u + 1}

/-- Adjunction `discreteToCondensedCommRingFunctor ⊣ Condensed.underlying CommRingCat.{u + 1}`. -/
noncomputable def discreteCondensedCommRingAdjunction :
    discreteToCondensedCommRingFunctor.{u} ⊣ Condensed.underlying.{u} CommRingCat.{u + 1} :=
  Condensed.discreteUnderlyingAdj CommRingCat.{u + 1}

private noncomputable instance instIsIsoDiscreteCondensedRingUnitApp (R : RingCat.{u + 1}) :
    IsIso (discreteCondensedRingAdjunction.{u}.unit.app R) := by
  let J := coherentTopology CompHaus.{u}
  let U := CategoryTheory.forget RingCat.{u + 1}
  let P := (Functor.const CompHaus.{u}ᵒᵖ).obj R
  let isoNat := CategoryTheory.sheafifyComposeIso J U P
  have hfac : U.map (discreteCondensedRingAdjunction.{u}.unit.app R) ≫
      isoNat.inv.app ⟨CompHaus.of PUnit.{u + 1}⟩ =
      (Condensed.discreteUnderlyingAdj (Type (u + 1))).unit.app (U.obj R) := by
    dsimp [discreteCondensedRingAdjunction, discreteToCondensedRingFunctor,
      Condensed.discreteUnderlyingAdj, Condensed.discrete, Condensed.underlying,
      constantSheafAdj, constantPresheafAdj, isoNat]
    exact NatTrans.congr_app (CategoryTheory.sheafComposeIso_inv_fac J U P)
      ⟨CompHaus.of PUnit.{u + 1}⟩
  have hunitType : IsIso ((Condensed.discreteUnderlyingAdj (Type (u + 1))).unit.app (U.obj R)) :=
    inferInstance
  let eApp := isoNat.app ⟨CompHaus.of PUnit.{u + 1}⟩
  have hinvIso : IsIso eApp.inv := Iso.isIso_inv eApp
  have hcompIso : IsIso (U.map (discreteCondensedRingAdjunction.{u}.unit.app R) ≫ eApp.inv) :=
    hfac ▸ hunitType
  have hmapIso : IsIso (U.map (discreteCondensedRingAdjunction.{u}.unit.app R)) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _
      (U.map (discreteCondensedRingAdjunction.{u}.unit.app R)) eApp.inv hinvIso hcompIso
  exact isIso_of_reflects_iso (discreteCondensedRingAdjunction.{u}.unit.app R) U

private noncomputable instance instIsIsoDiscreteCondensedRingUnit :
    IsIso discreteCondensedRingAdjunction.{u}.unit :=
  (NatTrans.isIso_iff_isIso_app discreteCondensedRingAdjunction.{u}.unit).mpr
    instIsIsoDiscreteCondensedRingUnitApp

/-- Full faithfulness of `discreteToCondensedRingFunctor` via the unit isomorphism
`R ≅ (discrete R)(*)`. -/
noncomputable def fullyFaithfulDiscreteToCondensedRing :
    discreteToCondensedRingFunctor.{u}.FullyFaithful :=
  discreteCondensedRingAdjunction.fullyFaithfulLOfIsIsoUnit

/-- Canonical isomorphism identifying global sections `(discrete R)(*)` at the singleton
profinite space `*` with `R`. -/
noncomputable def discreteCondensedRingGlobalSectionsIso (R : RingCat.{u + 1}) :
    R ≅ (discreteToCondensedRingFunctor.{u}.obj R).obj.obj ⟨CompHaus.of PUnit.{u + 1}⟩ :=
  @asIso _ _ _ _ (discreteCondensedRingAdjunction.{u}.unit.app R)
    (instIsIsoDiscreteCondensedRingUnitApp R)

/-- Every discrete condensed ring `discreteToCondensedRingFunctor.obj R` induces a faithful
forgetful functor from `CondensedModObj (discreteToCondensedRingFunctor.obj R)` to
`CondensedMod.{u} R`. -/
noncomputable def condensedModDiscreteToCondensedMod (R : RingCat.{u + 1}) :
    CondensedModObj.{u} (discreteToCondensedRingFunctor.{u}.obj R) ⥤ CondensedMod.{u} R :=
  let e := discreteCondensedRingGlobalSectionsIso.{u} R
  SheafOfModules.forgetToSheafModuleCat (discreteToCondensedRingFunctor.{u}.obj R)
    ⟨CompHaus.of PUnit.{u + 1}⟩
    CompHaus.isTerminalPUnit.op ⋙
    sheafCompose (coherentTopology CompHaus.{u}) (ModuleCat.restrictScalars e.hom.hom)

private noncomputable instance instWEqualsLocallyBijectiveCoherentRingCat :
    (coherentTopology CompHaus.{u}).WEqualsLocallyBijective RingCat.{u + 1} :=
  let _ : smallCompHausSite.{u}.WEqualsLocallyBijective RingCat.{u + 1} :=
    @inferInstance (smallCompHausSite.{u}.WEqualsLocallyBijective RingCat.{u + 1})
      (by
        let _ : SmallCategory SmallCompHaus.{u} := instSmallCategorySmallCompHaus
        exact inferInstance)
  CategoryTheory.GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{
    u, u + 1, u + 1, u + 2, u + 1}
    (coherentTopology CompHaus.{u}) (A := RingCat.{u + 1})

private noncomputable abbrev discreteConstRingPresheaf (R : Type (u + 1)) [Ring R] :
    CompHaus.{u}ᵒᵖ ⥤ RingCat.{u + 1} :=
  (Functor.const CompHaus.{u}ᵒᵖ).obj (RingCat.of R)

private noncomputable def discreteRingSheafifyHom (R : Type (u + 1)) [Ring R] :
    discreteConstRingPresheaf.{u} R ⟶
      (discreteToCondensedRingFunctor.{u}.obj (RingCat.of R)).obj :=
  CategoryTheory.toSheafify (coherentTopology CompHaus.{u}) (discreteConstRingPresheaf.{u} R)

private noncomputable def condensedModToConstPresheaf (R : Type (u + 1)) [Ring R] :
    CondensedMod.{u} R ⥤ PresheafOfModules (discreteConstRingPresheaf.{u} R) where
  obj M :=
    { obj := fun X ↦ M.obj.obj X
      map := fun {X Y} f ↦ ModuleCat.ofHom (R := R)
        { toFun := fun x ↦ (M.obj.map f).hom x
          map_add' := fun x y ↦ map_add (M.obj.map f).hom x y
          map_smul' := fun r x ↦ (M.obj.map f).hom.map_smul r x }
      map_id := fun X ↦ by
        apply ModuleCat.hom_ext; ext x
        change (M.obj.map (𝟙 X)).hom x = x; rw [M.obj.map_id]; rfl
      map_comp := fun f g ↦ by
        apply ModuleCat.hom_ext; ext x
        change (M.obj.map (f ≫ g)).hom x = (M.obj.map g).hom ((M.obj.map f).hom x)
        rw [M.obj.map_comp]; rfl }
  map {M N} φ :=
    { app := fun X ↦ φ.hom.app X
      naturality := fun {X Y} f ↦ by
        apply ModuleCat.hom_ext; ext x
        change (M.obj.map f ≫ φ.hom.app Y).hom x = (φ.hom.app X ≫ N.obj.map f).hom x
        rw [φ.hom.naturality f] }
  map_id _ := by ext X x; rfl
  map_comp _ _ := by ext X x; rfl

private noncomputable def constPresheafToModulePresheaf (R : Type (u + 1)) [Ring R] :
    PresheafOfModules (discreteConstRingPresheaf.{u} R) ⥤
      (CompHaus.{u}ᵒᵖ ⥤ ModuleCat.{u + 1} R) where
  obj M :=
    { obj := fun X ↦ M.obj X
      map := fun {X Y} f ↦ ModuleCat.ofHom (R := R)
        { toFun := fun x ↦ (M.map f).hom x
          map_add' := fun x y ↦ map_add (M.map f).hom x y
          map_smul' := fun r x ↦ (M.map f).hom.map_smul r x }
      map_id := fun X ↦ by
        apply ModuleCat.hom_ext; ext x
        change (M.map (𝟙 X)).hom x = x; rw [M.map_id]; rfl
      map_comp := fun f g ↦ by
        apply ModuleCat.hom_ext; ext x
        change (M.map (f ≫ g)).hom x = (M.map g).hom ((M.map f).hom x)
        rw [M.map_comp]; rfl }
  map {M N} φ :=
    { app := fun X ↦ φ.app X
      naturality := fun {X Y} f ↦ by
        apply ModuleCat.hom_ext; ext x
        exact congrArg (fun (k : M.obj X ⟶ (ModuleCat.restrictScalars _).obj (N.obj Y)) ↦
          k.hom x) (φ.naturality f) }
  map_id _ := by ext1; funext X; rfl
  map_comp _ _ := by ext1; funext X; rfl

private noncomputable def discreteModObjToCondensedModAux (R : Type (u + 1)) [Ring R] :
    CondensedModObj.{u} (discreteToCondensedRingFunctor.{u}.obj (RingCat.of R)) ⥤
      CondensedMod.{u} R where
  obj M :=
    { obj := (constPresheafToModulePresheaf R).obj
        ((PresheafOfModules.restrictScalars (discreteRingSheafifyHom.{u} R)).obj M.val)
      property := by
        have hSheaf := ((condensedModToSheafAddCommGrp _).obj M).property
        let P := (constPresheafToModulePresheaf R).obj
          ((PresheafOfModules.restrictScalars (discreteRingSheafifyHom.{u} R)).obj M.val)
        have hiso : P ⋙ forget₂ (ModuleCat.{u + 1} R) AddCommGrpCat.{u + 1} ≅
            ((condensedModToSheafAddCommGrp _).obj M).obj :=
          NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {X Y} f ↦ by
            apply AddCommGrpCat.hom_ext; ext x; rfl)
        have hSh2 : Presheaf.IsSheaf (coherentTopology CompHaus.{u})
            (P ⋙ forget₂ (ModuleCat.{u + 1} R) AddCommGrpCat.{u + 1}) :=
          (Presheaf.isSheaf_of_iso_iff hiso.symm).mp hSheaf
        have hShSet : Presheaf.IsSheaf (coherentTopology CompHaus.{u})
            (P ⋙ CategoryTheory.forget (ModuleCat.{u + 1} R)) :=
          (Presheaf.isSheaf_iff_isSheaf_forget (coherentTopology CompHaus.{u}) _
            (CategoryTheory.forget AddCommGrpCat.{u + 1})).mp hSh2
        exact Presheaf.isSheaf_coherent_of_hasPullbacks_of_comp P
          (CategoryTheory.forget (ModuleCat.{u + 1} R)) hShSet }
  map {M N} φ :=
    ⟨(constPresheafToModulePresheaf R).map
      ((PresheafOfModules.restrictScalars (discreteRingSheafifyHom.{u} R)).map φ.val)⟩
  map_id _ := by apply Sheaf.hom_ext; ext1; funext X; apply ModuleCat.hom_ext; ext x; rfl
  map_comp _ _ := by apply Sheaf.hom_ext; ext1; funext X; apply ModuleCat.hom_ext; ext x; rfl

private noncomputable def discreteForgetRoundtripIso (R : Type (u + 1)) [Ring R] :
    discreteModObjToCondensedModAux.{u} R ⋙ condensedModToConstPresheaf.{u} R ≅
      SheafOfModules.forget (discreteToCondensedRingFunctor.{u}.obj (RingCat.of R)) ⋙
        PresheafOfModules.restrictScalars (discreteRingSheafifyHom.{u} R) :=
  NatIso.ofComponents
    (fun _ ↦
      { hom :=
          { app := fun _ ↦ 𝟙 _
            naturality := fun _ ↦ by
              apply ModuleCat.hom_ext; ext x; rfl }
        inv :=
          { app := fun _ ↦ 𝟙 _
            naturality := fun _ ↦ by
              apply ModuleCat.hom_ext; ext x; rfl }
        hom_inv_id := by ext X x; rfl
        inv_hom_id := by ext X x; rfl })
    (fun _ ↦ by ext X x; rfl)

/-- Canonical equivalence `CondensedMod.{u} R ≌ CondensedModObj.{u} (discrete R)` identifying
condensed `R`-modules with internal modules over the discrete condensed ring associated to `R`. -/
noncomputable def discreteModEquivCondensedModObj (R : Type (u + 1)) [Ring R] :
    CondensedMod.{u} R ≌
      CondensedModObj.{u} (discreteToCondensedRingFunctor.{u}.obj (RingCat.of R)) := by
  let _ : Presheaf.IsLocallyInjective (coherentTopology CompHaus.{u})
      (discreteRingSheafifyHom.{u} R) :=
    CategoryTheory.GrothendieckTopology.instIsLocallyInjectiveToSheafify _
  let _ : Presheaf.IsLocallySurjective (coherentTopology CompHaus.{u})
      (discreteRingSheafifyHom.{u} R) :=
    CategoryTheory.GrothendieckTopology.instIsLocallySurjectiveToSheafify _
  let Fsh := PresheafOfModules.sheafification (discreteRingSheafifyHom.{u} R)
  let adj := PresheafOfModules.sheafificationAdjunction (discreteRingSheafifyHom.{u} R)
  let eRt := discreteForgetRoundtripIso.{u} R
  have hcounitIso
      (M : CondensedModObj.{u} (discreteToCondensedRingFunctor.{u}.obj (RingCat.of R))) :
      IsIso (adj.counit.app M) := inferInstance
  let unitComp (M : CondensedMod.{u} R) :
      M ≅ (condensedModToConstPresheaf.{u} R ⋙ Fsh ⋙
        discreteModObjToCondensedModAux.{u} R).obj M := by
    let P := (condensedModToConstPresheaf.{u} R).obj M
    let u := adj.unit.app P
    have huAb : (PresheafOfModules.toPresheaf _).map u = CategoryTheory.toSheafify
        (coherentTopology CompHaus.{u}) P.presheaf :=
      PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app
        (discreteRingSheafifyHom.{u} R) P
    have hSheafP : Presheaf.IsSheaf (coherentTopology CompHaus.{u}) P.presheaf := by
      have hM : Presheaf.IsSheaf (coherentTopology CompHaus.{u})
          (M.obj ⋙ forget₂ (ModuleCat.{u + 1} R) AddCommGrpCat.{u + 1}) :=
        (Presheaf.isSheaf_iff_isSheaf_forget (coherentTopology CompHaus.{u}) _
          (CategoryTheory.forget AddCommGrpCat.{u + 1})).mpr
          ((Presheaf.isSheaf_iff_isSheaf_forget (coherentTopology CompHaus.{u}) M.obj
            (CategoryTheory.forget (ModuleCat.{u + 1} R))).mp M.property)
      exact (Presheaf.isSheaf_of_iso_iff (NatIso.ofComponents (fun _ ↦ Iso.refl _)
        (fun _ ↦ by apply AddCommGrpCat.hom_ext; ext x; rfl))).mp hM
    have hisoP : IsIso ((PresheafOfModules.toPresheaf _).map u) := by
      rw [huAb]; exact CategoryTheory.isIso_toSheafify (coherentTopology CompHaus.{u}) hSheafP
    have hisoApp (X : CompHaus.{u}ᵒᵖ) : IsIso (u.app X) := by
      have hisoAb : IsIso (((PresheafOfModules.toPresheaf _).map u).app X) := inferInstance
      let F : ModuleCat.{u + 1} R ⥤ AddCommGrpCat.{u + 1} :=
        forget₂ (ModuleCat.{u + 1} R) AddCommGrpCat.{u + 1}
      have _ : IsIso (F.map (u.app X)) := hisoAb
      exact isIso_of_reflects_iso (u.app X) F
    have hisoU : IsIso u := by
      let Q := (Fsh ⋙ SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars
        (discreteRingSheafifyHom.{u} R)).obj P
      let uInv : Q ⟶ P :=
        { app := fun X ↦ @inv _ _ _ _ (u.app X) (hisoApp X)
          naturality := fun {X Y} f ↦ by
            have _ := hisoApp X; have _ := hisoApp Y
            apply ModuleCat.hom_ext; ext x
            have hx := congrArg (fun (k : P.obj X ⟶ (ModuleCat.restrictScalars _).obj (Q.obj Y)) ↦
              k.hom ((inv (u.app X)).hom x)) (u.naturality f)
            change (u.app Y).hom ((P.map f).hom ((inv (u.app X)).hom x)) =
              (Q.map f).hom ((u.app X).hom ((inv (u.app X)).hom x)) at hx
            have hidX : (u.app X).hom ((inv (u.app X)).hom x) = x :=
              ConcreteCategory.congr_hom (IsIso.inv_hom_id (u.app X)) x
            rw [hidX] at hx
            have hy := congrArg (inv (u.app Y)).hom hx
            have hidY : (inv (u.app Y)).hom ((u.app Y).hom ((P.map f).hom
                ((inv (u.app X)).hom x))) = (P.map f).hom ((inv (u.app X)).hom x) :=
              ConcreteCategory.congr_hom (IsIso.hom_inv_id (u.app Y)) _
            rw [hidY] at hy
            exact hy.symm }
      refine ⟨⟨uInv, ?_, ?_⟩⟩ <;>
        (apply PresheafOfModules.Hom.ext; funext X; let _ := hisoApp X;
          first | exact IsIso.hom_inv_id (u.app X) | exact IsIso.inv_hom_id (u.app X))
    exact
      { hom := ⟨(constPresheafToModulePresheaf R).map u⟩
        inv := ⟨(constPresheafToModulePresheaf R).map (@inv _ _ _ _ u hisoU)⟩
        hom_inv_id := by
          apply Sheaf.hom_ext; ext1; funext X; let _ := hisoU
          change ((constPresheafToModulePresheaf R).map u).app X ≫
              ((constPresheafToModulePresheaf R).map (inv u)).app X = 𝟙 _
          rw [← NatTrans.comp_app, ← (constPresheafToModulePresheaf R).map_comp,
            IsIso.hom_inv_id, (constPresheafToModulePresheaf R).map_id]; rfl
        inv_hom_id := by
          apply Sheaf.hom_ext; ext1; funext X; let _ := hisoU
          change ((constPresheafToModulePresheaf R).map (inv u)).app X ≫
              ((constPresheafToModulePresheaf R).map u).app X = 𝟙 _
          rw [← NatTrans.comp_app, ← (constPresheafToModulePresheaf R).map_comp,
            IsIso.inv_hom_id, (constPresheafToModulePresheaf R).map_id]; rfl }
  refine
    { functor := condensedModToConstPresheaf.{u} R ⋙ Fsh
      inverse := discreteModObjToCondensedModAux.{u} R
      unitIso := NatIso.ofComponents unitComp (fun {M N} φ ↦ by
        apply Sheaf.hom_ext; ext1; funext X; apply ModuleCat.hom_ext; ext x
        have hnat := adj.unit.naturality ((condensedModToConstPresheaf.{u} R).map φ)
        exact congrArg (fun (k : (condensedModToConstPresheaf.{u} R).obj M ⟶
            (Fsh ⋙ SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars
              (discreteRingSheafifyHom.{u} R)).obj ((condensedModToConstPresheaf.{u} R).obj N)) ↦
            (k.app X).hom x) hnat)
      counitIso := NatIso.ofComponents
        (fun M ↦ Fsh.mapIso (eRt.app M) ≪≫ @asIso _ _ _ _ (adj.counit.app M) (hcounitIso M))
        (fun {M N} φ ↦ by
          dsimp
          have hnat := eRt.hom.naturality φ
          dsimp only [Functor.comp_map] at hnat
          rw [← Category.assoc, ← Fsh.map_comp, hnat, Fsh.map_comp, Category.assoc, Category.assoc]
          exact congrArg (Fsh.map (eRt.hom.app M) ≫ ·) (adj.counit.naturality φ))
      functor_unitIso_comp := fun M ↦ by
        dsimp
        have htri := adj.left_triangle_components ((condensedModToConstPresheaf.{u} R).obj M)
        have hEq : (condensedModToConstPresheaf.{u} R).map (unitComp M).hom ≫
            eRt.hom.app (Fsh.obj ((condensedModToConstPresheaf.{u} R).obj M)) =
            adj.unit.app ((condensedModToConstPresheaf.{u} R).obj M) := by
          ext X x; rfl
        rw [← Category.assoc, ← Fsh.map_comp, hEq]
        exact htri }

/-- Canonical underlying-type equivalence on `X`-sections induced by the inverse of
`discreteModEquivCondensedModObj R`. -/
noncomputable def discreteModEquivCondensedModObjInverseSectionEquiv
    (R : Type (u + 1)) [Ring R]
    (M : CondensedModObj.{u} (discreteToCondensedRingFunctor.{u}.obj (RingCat.of R)))
    (X : CompHaus.{u}ᵒᵖ) :
    (((discreteModEquivCondensedModObj.{u} R).inverse.obj M).obj.obj X : Type (u + 1)) ≃
      (M.val.obj X : Type (u + 1)) :=
  Equiv.refl _

lemma discreteModEquivCondensedModObj_inverse_map_apply
    (R : Type (u + 1)) [Ring R]
    (M : CondensedModObj.{u} (discreteToCondensedRingFunctor.{u}.obj (RingCat.of R)))
    {X Y : CompHaus.{u}ᵒᵖ} (f : X ⟶ Y)
    (x : ((discreteModEquivCondensedModObj.{u} R).inverse.obj M).obj.obj X) :
    discreteModEquivCondensedModObjInverseSectionEquiv R M Y
      ((((discreteModEquivCondensedModObj.{u} R).inverse.obj M).obj.map f).hom x) =
      (((condensedModToSheafAddCommGrp _).obj M).obj.map f).hom
        (discreteModEquivCondensedModObjInverseSectionEquiv R M X x) := by
  rfl

lemma discreteModEquivCondensedModObj_inverse_hom_apply
    (R : Type (u + 1)) [Ring R]
    {M N : CondensedModObj.{u} (discreteToCondensedRingFunctor.{u}.obj (RingCat.of R))}
    (φ : M ⟶ N) (X : CompHaus.{u}ᵒᵖ)
    (x : ((discreteModEquivCondensedModObj.{u} R).inverse.obj M).obj.obj X) :
    discreteModEquivCondensedModObjInverseSectionEquiv R N X
      ((((discreteModEquivCondensedModObj.{u} R).inverse.map φ).hom.app X).hom x) =
      (φ.val.app X).hom
        (discreteModEquivCondensedModObjInverseSectionEquiv R M X x) := by
  rfl

/-- For any topological ring `R` in universe `u + 1`, continuous maps `C(S, R)` form a condensed
ring (`topRingToCondensedRing R`), whose underlying condensed set agrees with
`TopCat.toCondensedSet.obj (TopCat.of R)`. -/
@[expose] noncomputable def topRingToCondensedRing
    (R : Type (u + 1)) [Ring R] [TopologicalSpace R] [IsTopologicalRing R] :
    CondensedRingObj.{u} where
  obj :=
    { obj := fun ⟨S⟩ ↦ RingCat.of C(S, R)
      map := fun {S T} f ↦ RingCat.ofHom
        { toFun := fun g ↦ g.comp f.unop.hom.hom
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      map_id := fun ⟨_⟩ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  property := by
    let P : CompHaus.{u}ᵒᵖ ⥤ RingCat.{u + 1} :=
      { obj := fun ⟨S⟩ ↦ RingCat.of C(S, R)
        map := fun {S T} f ↦ RingCat.ofHom
          { toFun := fun g ↦ g.comp f.unop.hom.hom
            map_one' := rfl
            map_mul' := fun _ _ ↦ rfl
            map_zero' := rfl
            map_add' := fun _ _ ↦ rfl }
        map_id := fun ⟨_⟩ ↦ rfl
        map_comp := fun _ _ ↦ rfl }
    change Presheaf.IsSheaf (coherentTopology CompHaus.{u}) P
    have hSet : Presheaf.IsSheaf (coherentTopology CompHaus.{u})
        (P ⋙ CategoryTheory.forget RingCat.{u + 1}) :=
      (Presheaf.isSheaf_of_iso_iff
        (NatIso.ofComponents (fun ⟨_⟩ ↦ Iso.refl _) (fun _ ↦ rfl))).mp
        (TopCat.toCondensedSet (TopCat.of R)).property
    exact Presheaf.isSheaf_coherent_of_hasPullbacks_of_comp P
      (CategoryTheory.forget RingCat.{u + 1}) hSet

/-- Commutative version: any topological commutative ring `R` in universe `u + 1` defines a
commutative condensed ring `topCommRingToCondensedCommRing R`. -/
@[expose] noncomputable def topCommRingToCondensedCommRing
    (R : Type (u + 1)) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    CondensedCommRingObj.{u} where
  obj :=
    { obj := fun ⟨S⟩ ↦ CommRingCat.of C(S, R)
      map := fun {S T} f ↦ CommRingCat.ofHom
        { toFun := fun g ↦ g.comp f.unop.hom.hom
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      map_id := fun ⟨_⟩ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  property := by
    let P : CompHaus.{u}ᵒᵖ ⥤ CommRingCat.{u + 1} :=
      { obj := fun ⟨S⟩ ↦ CommRingCat.of C(S, R)
        map := fun {S T} f ↦ CommRingCat.ofHom
          { toFun := fun g ↦ g.comp f.unop.hom.hom
            map_one' := rfl
            map_mul' := fun _ _ ↦ rfl
            map_zero' := rfl
            map_add' := fun _ _ ↦ rfl }
        map_id := fun ⟨_⟩ ↦ rfl
        map_comp := fun _ _ ↦ rfl }
    change Presheaf.IsSheaf (coherentTopology CompHaus.{u}) P
    have hSet : Presheaf.IsSheaf (coherentTopology CompHaus.{u})
        (P ⋙ CategoryTheory.forget CommRingCat.{u + 1}) :=
      (Presheaf.isSheaf_of_iso_iff
        (NatIso.ofComponents (fun ⟨_⟩ ↦ Iso.refl _) (fun _ ↦ rfl))).mp
        (TopCat.toCondensedSet (TopCat.of R)).property
    exact Presheaf.isSheaf_coherent_of_hasPullbacks_of_comp P
      (CategoryTheory.forget CommRingCat.{u + 1}) hSet

lemma topRingToCondensedRing_map_apply
    (R : Type (u + 1)) [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
    {S T : CompHaus.{u}} (f : S ⟶ T) (g : C(T, R)) (x : S) :
    (show C(S, R) from (topRingToCondensedRing R).obj.map f.op g) x = g (f x) := by
  rfl

/-- Canonical profinite condensed ring of `p`-adic integers `ℤ_[p]` as a commutative condensed
ring in universe `0`, together with its rank-1 free condensed module `unitCondensedMod`. -/
@[expose] noncomputable def pAdicIntCondensedCommRing (p : ℕ) [Fact p.Prime] :
    CondensedCommRingObj.{0} :=
  topCommRingToCondensedCommRing.{0} (ULift.{1, 0} ℤ_[p])

/-- Non-vacuity witness for `CondensedRingObj`, `CondensedCommRingObj`, `CondensedModObj`, and
`discreteToCondensedRingFunctor`: for any prime `p`, `ℤ_[p]` yields a commutative condensed ring
whose global sections satisfy `1 ≠ 0` and whose unit module `unitCondensedMod A.toCondensedRing` is
nontrivial on `*`. -/
theorem condensedRingModule_nondegenerate_witness (p : ℕ) [Fact p.Prime] :
    ∃ (A : CondensedCommRingObj.{0}) (M : CondensedModObj.{0} A.toCondensedRing),
      Nontrivial (M.val.obj ⟨CompHaus.of PUnit.{1}⟩) ∧
        ¬ IsZero M ∧
        (1 : A.obj.obj ⟨CompHaus.of PUnit.{1}⟩) ≠ 0 := by
  let A := pAdicIntCondensedCommRing p
  let M := unitCondensedMod A.toCondensedRing
  have h10 : (1 : A.obj.obj ⟨CompHaus.of PUnit.{1}⟩) ≠ 0 := by
    intro h
    have h0 : (1 : C(CompHaus.of PUnit.{1}, ULift.{1, 0} ℤ_[p])) = 0 := h
    exact one_ne_zero (congr_arg ULift.down (DFunLike.congr_fun h0 PUnit.unit))
  have hNT : Nontrivial (M.val.obj ⟨CompHaus.of PUnit.{1}⟩) := by
    refine ⟨⟨(0 : A.toCondensedRing.obj.obj ⟨CompHaus.of PUnit.{1}⟩),
      (1 : A.toCondensedRing.obj.obj ⟨CompHaus.of PUnit.{1}⟩), ?_⟩⟩
    intro h01
    exact h10 h01.symm
  have hNZ : ¬ IsZero M := fun hZ ↦ by
    have h01 : (0 : A.toCondensedRing.obj.obj ⟨CompHaus.of PUnit.{1}⟩) = 1 := by
      have hid0 : (𝟙 M : M ⟶ M) = 0 := hZ.eq_of_src _ _
      exact congrArg (fun φ : M ⟶ M ↦
        (φ.val.app ⟨CompHaus.of PUnit.{1}⟩).hom
          (1 : A.toCondensedRing.obj.obj ⟨CompHaus.of PUnit.{1}⟩)) hid0.symm
    exact h10 h01.symm
  exact ⟨A, M, hNT, hNZ, h10⟩

/-! ### 4. Limits, Filtered Colimits, Base Change, and Internal Hom -/

section LimitsColimitsAndAdjunctions

/-- `CondensedModObj.{u} A` is complete (has all small limits of size `u + 1`). -/
theorem condensedModObj_hasLimits (A : CondensedRingObj.{u}) :
    Nonempty (HasLimitsOfSize.{u + 1, u + 1} (CondensedModObj.{u} A)) :=
  ⟨inferInstance⟩

/-- `CondensedModObj.{u} A` is cocomplete (has all small colimits of size `u + 1`). -/
noncomputable scoped instance instHasColimitsCondensedModObj (A : CondensedRingObj.{u}) :
    HasColimitsOfSize.{u + 1, u + 1} (CondensedModObj.{u} A) :=
  inferInstance

/-- `CondensedModObj.{u} A` is an abelian category. -/
noncomputable scoped instance instAbelianCondensedModObj (A : CondensedRingObj.{u}) :
    Abelian (CondensedModObj.{u} A) :=
  @SheafOfModules.instAbelian.{u + 1, u, u + 1, u + 1}
    CompHaus.{u} _ (coherentTopology CompHaus.{u}) A
    (by
      let _ := CategoryTheory.smallCategorySmallModel.{u + 1, u, u + 1} CompHaus.{u}
      let _ : HasSheafify ((CategoryTheory.equivSmallModel.{u + 1, u, u + 1}
        CompHaus.{u}).inverse.inducedTopology (coherentTopology CompHaus.{u}))
        AddCommGrpCat.{u + 1} := inferInstance
      exact CategoryTheory.hasSheafifyEssentiallySmallSite.{u, u + 1, u + 1, u + 2, u + 1}
        (coherentTopology CompHaus.{u}) AddCommGrpCat.{u + 1})
    (by
      let _ := CategoryTheory.smallCategorySmallModel.{u + 1, u, u + 1} CompHaus.{u}
      let _ : ((CategoryTheory.equivSmallModel.{u + 1, u, u + 1}
        CompHaus.{u}).inverse.inducedTopology
          (coherentTopology CompHaus.{u})).WEqualsLocallyBijective
        AddCommGrpCat.{u + 1} := inferInstance
      exact CategoryTheory.GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{
        u, u + 1, u + 1, u + 2, u + 1} (coherentTopology CompHaus.{u}) (A := AddCommGrpCat.{u + 1}))

/-- `CondensedModObj.{u} A` admits all finite biproducts. -/
theorem condensedModObj_hasFiniteBiproducts (A : CondensedRingObj.{u}) :
    Nonempty (HasFiniteBiproducts (CondensedModObj.{u} A)) :=
  ⟨inferInstance⟩

/-- `CondensedModObj.{u} A` is locally `(u + 1)`-small (`Category.{u + 1, u + 2}`). -/
theorem condensedModObj_locallySmall (A : CondensedRingObj.{u}) :
    LocallySmall.{u + 1} (CondensedModObj.{u} A) :=
  inferInstance

/-- The forgetful functor `condensedModToSheafAddCommGrp A` preserves all small colimits of size
`u + 1`. -/
noncomputable scoped instance instPreservesColimitsCondensedModToSheafAddCommGrp
    (A : CondensedRingObj.{u}) (D : Type (u + 1)) [Category.{u + 1} D] :
    PreservesColimitsOfShape D (condensedModToSheafAddCommGrp.{u} A) :=
  @TauCeti.SheafOfModules.preservesColimitsOfShape_toSheaf.{
    u + 1, u + 1, u + 1, u, u + 1, u + 1}
    CompHaus.{u} _ (coherentTopology CompHaus.{u}) A
    wEqualsLocallyBijectiveCoherentAddCommGrpCat inferInstance D _ _

/-- The forgetful functor `condensedModToCondensedAb A : CondensedModObj.{u} A ⥤ CondensedAb.{u}`
preserves all small colimits (in particular filtered colimits) of size `u + 1`. -/
noncomputable scoped instance instPreservesColimitsCondensedModToCondensedAb
    (A : CondensedRingObj.{u}) (D : Type (u + 1)) [Category.{u + 1} D] :
    PreservesColimitsOfShape D (condensedModToCondensedAb.{u} A) := by
  unfold condensedModToCondensedAb
  exact Limits.comp_preservesColimitsOfShape (condensedModToSheafAddCommGrp.{u} A)
    (sheafCompose (coherentTopology CompHaus.{u}) addCommGrpToModuleULiftInt.{u})

private noncomputable def smallModelRing (A : CondensedRingObj.{u}) :
    Sheaf smallCompHausSite.{u} RingCat.{u + 1} :=
  ((CategoryTheory.equivSmallModel.{u + 1, u, u + 1} CompHaus.{u}).sheafCongr
    (coherentTopology CompHaus.{u}) smallCompHausSite.{u} RingCat.{u + 1}).functor.obj A

private noncomputable def smallModelUnitMap (A : CondensedRingObj.{u}) :
    A ⟶ ((CategoryTheory.equivSmallModel.{u + 1, u, u + 1}
      CompHaus.{u}).functor.sheafPushforwardContinuous RingCat.{u + 1}
        (coherentTopology CompHaus.{u}) smallCompHausSite.{u}).obj (smallModelRing A) :=
  let e := CategoryTheory.equivSmallModel.{u + 1, u, u + 1} CompHaus.{u}
  ⟨{ app := fun X ↦ A.obj.map (e.unitIso.inv.app X.unop).op
     naturality := fun X Y f ↦ by
       change A.obj.map f ≫ A.obj.map (e.unitIso.inv.app Y.unop).op =
         A.obj.map (e.unitIso.inv.app X.unop).op ≫
           A.obj.map (e.inverse.map (e.functor.map f.unop)).op
       rw [← A.obj.map_comp, ← A.obj.map_comp]
       exact congrArg (fun g ↦ A.obj.map g.op) (e.unitIso.inv.naturality f.unop).symm }⟩

private noncomputable def condensedModEquivSmallModel (A : CondensedRingObj.{u}) :
    SheafOfModules.{u + 1} (smallModelRing A) ≌ CondensedModObj.{u} A := by
  let e := CategoryTheory.equivSmallModel.{u + 1, u, u + 1} CompHaus.{u}
  let J := coherentTopology CompHaus.{u}
  let K := smallCompHausSite.{u}
  let R := smallModelRing A
  let ψ : R ⟶ (e.inverse.sheafPushforwardContinuous RingCat.{u + 1} K J).obj A :=
    ⟨{ app := fun _ ↦ 𝟙 _
       naturality := fun _ _ f ↦ by
         change R.obj.map f ≫ 𝟙 _ = 𝟙 _ ≫ R.obj.map f
         rw [Category.comp_id, Category.id_comp] }⟩
  refine SheafOfModules.pushforwardPushforwardEquivalence e (smallModelUnitMap A) ψ ?_ ?_
  · refine NatTrans.ext (funext fun X ↦ ?_)
    change A.obj.map (e.inverse.map (e.counit.app X.unop)).op =
      𝟙 _ ≫ A.obj.map (e.unitIso.inv.app (e.inverse.obj X.unop)).op
    rw [Category.id_comp, e.unitInv_app_inverse]
  · refine NatTrans.ext (funext fun X ↦ ?_)
    change (A.obj.map (e.unitIso.inv.app X.unop).op ≫ 𝟙 _) ≫
      A.obj.map (e.unit.app X.unop).op = 𝟙 _
    rw [Category.comp_id, ← A.obj.map_comp, ← op_comp, e.unitIso.hom_inv_id_app, op_id,
      A.obj.map_id]

/-- Restriction of scalars
`condensedRestrictScalars φ : CondensedModObj.{u} B ⥤ CondensedModObj.{u} A`
along a homomorphism of condensed rings `φ : A ⟶ B`. -/
@[expose] noncomputable def condensedRestrictScalars
    {A B : CondensedRingObj.{u}} (φ : A ⟶ B) :
    CondensedModObj.{u} B ⥤ CondensedModObj.{u} A :=
  SheafOfModules.restrictScalars φ

/-- Underlying-type equivalence on `X`-sections induced by `condensedRestrictScalars φ`. -/
noncomputable def condensedRestrictScalarsSectionEquiv
    {A B : CondensedRingObj.{u}} (φ : A ⟶ B) (N : CondensedModObj.{u} B) (X : CompHaus.{u}ᵒᵖ) :
    (((condensedRestrictScalars.{u} φ).obj N).val.obj X : Type (u + 1)) ≃
      (N.val.obj X : Type (u + 1)) :=
  Equiv.refl _

@[simp]
lemma condensedRestrictScalarsSectionEquiv_apply
    {A B : CondensedRingObj.{u}} (φ : A ⟶ B) (N : CondensedModObj.{u} B) (X : CompHaus.{u}ᵒᵖ)
    (x : ((condensedRestrictScalars.{u} φ).obj N).val.obj X) :
    condensedRestrictScalarsSectionEquiv φ N X x = x := by
  unfold condensedRestrictScalarsSectionEquiv
  rfl

@[simp]
lemma condensedRestrictScalarsSectionEquiv_symm_apply
    {A B : CondensedRingObj.{u}} (φ : A ⟶ B) (N : CondensedModObj.{u} B) (X : CompHaus.{u}ᵒᵖ)
    (y : N.val.obj X) :
    (condensedRestrictScalarsSectionEquiv φ N X).symm y = y := by
  unfold condensedRestrictScalarsSectionEquiv
  rfl

lemma condensedRestrictScalars_map_apply
    {A B : CondensedRingObj.{u}} (φ : A ⟶ B) (N : CondensedModObj.{u} B)
    {X Y : CompHaus.{u}ᵒᵖ} (f : X ⟶ Y) (x : ((condensedRestrictScalars.{u} φ).obj N).val.obj X) :
    condensedRestrictScalarsSectionEquiv φ N Y
      ((((condensedModToSheafAddCommGrp A).obj
        ((condensedRestrictScalars.{u} φ).obj N)).obj.map f).hom x) =
      (((condensedModToSheafAddCommGrp B).obj N).obj.map f).hom
        (condensedRestrictScalarsSectionEquiv φ N X x) := by
  rfl

lemma condensedRestrictScalars_hom_apply
    {A B : CondensedRingObj.{u}} (φ : A ⟶ B) {M N : CondensedModObj.{u} B}
    (g : M ⟶ N) (X : CompHaus.{u}ᵒᵖ) (x : ((condensedRestrictScalars.{u} φ).obj M).val.obj X) :
    condensedRestrictScalarsSectionEquiv φ N X
      ((((condensedRestrictScalars.{u} φ).map g).val.app X).hom x) =
      (g.val.app X).hom (condensedRestrictScalarsSectionEquiv φ M X x) := by
  rfl

private noncomputable def smallModelRingMap {A B : CondensedRingObj.{u}} (φ : A ⟶ B) :
    smallModelRing A ⟶
      ((𝟭 SmallCompHaus.{u}).sheafPushforwardContinuous RingCat.{u + 1}
        smallCompHausSite.{u} smallCompHausSite.{u}).obj (smallModelRing B) :=
  ⟨{ app := fun X ↦ φ.hom.app ⟨(CategoryTheory.equivSmallModel.{u + 1, u, u + 1}
        CompHaus.{u}).inverse.obj X.unop⟩
     naturality := fun _ _ _ ↦ φ.hom.naturality _ }⟩

private noncomputable instance instIsRightAdjointPresheafSmallModelPushforward
    {A B : CondensedRingObj.{u}} (φ : A ⟶ B) :
    (PresheafOfModules.pushforward.{u + 1}
      (F := 𝟭 SmallCompHaus.{u})
      (smallModelRingMap φ).hom).IsRightAdjoint :=
  @PresheafOfModules.instIsRightAdjointPushforward.{u + 1}
    SmallCompHaus.{u} SmallCompHaus.{u}
    instSmallCategorySmallCompHaus instSmallCategorySmallCompHaus
    (𝟭 SmallCompHaus.{u})
    (smallModelRing B).obj (smallModelRing A).obj
    ((smallModelRingMap φ).hom :
      (smallModelRing A).obj ⟶ (𝟭 SmallCompHaus.{u}).op ⋙ (smallModelRing B).obj)

private noncomputable instance instIsRightAdjointSmallModelPushforward
    {A B : CondensedRingObj.{u}} (φ : A ⟶ B) :
    (SheafOfModules.pushforward.{u + 1}
      (F := 𝟭 SmallCompHaus.{u})
      (smallModelRingMap φ)).IsRightAdjoint :=
  (SheafOfModules.PullbackConstruction.adjunction.{u + 1}
    (smallModelRingMap φ)).isRightAdjoint

/-- Extension of scalars
`condensedExtendScalars φ : CondensedModObj.{u} A ⥤ CondensedModObj.{u} B`
along a homomorphism of condensed rings `φ : A ⟶ B`. -/
noncomputable def condensedExtendScalars
    {A B : CondensedRingObj.{u}} (φ : A ⟶ B) :
    CondensedModObj.{u} A ⥤ CondensedModObj.{u} B :=
  (condensedModEquivSmallModel A).inverse ⋙
    SheafOfModules.pullback.{u + 1} (F := 𝟭 SmallCompHaus.{u})
      (smallModelRingMap φ) ⋙
    (condensedModEquivSmallModel B).functor

private noncomputable def smallModelPsi1 {A B : CondensedRingObj.{u}} (φ : A ⟶ B) :
    let e := CategoryTheory.equivSmallModel.{u + 1, u, u + 1} CompHaus.{u}
    let J := coherentTopology CompHaus.{u}
    let K := smallCompHausSite.{u}
    let _ : (e.functor ⋙ 𝟭 SmallCompHaus.{u}).IsContinuous J K :=
      CategoryTheory.Functor.isContinuous_comp e.functor (𝟭 SmallCompHaus.{u}) J K K
    A ⟶ ((e.functor ⋙ 𝟭 SmallCompHaus.{u}).sheafPushforwardContinuous
      RingCat.{u + 1} J K).obj (smallModelRing B) :=
  let e := CategoryTheory.equivSmallModel.{u + 1, u, u + 1} CompHaus.{u}
  smallModelUnitMap A ≫
    (e.functor.sheafPushforwardContinuous RingCat.{u + 1} (coherentTopology CompHaus.{u})
      smallCompHausSite.{u}).map (smallModelRingMap φ)

private noncomputable def smallModelInvCounitMap (B : CondensedRingObj.{u}) :
    let e := CategoryTheory.equivSmallModel.{u + 1, u, u + 1} CompHaus.{u}
    smallModelRing B ⟶ (e.inverse.sheafPushforwardContinuous RingCat.{u + 1}
      smallCompHausSite.{u} (coherentTopology CompHaus.{u})).obj B :=
  ⟨{ app := fun _ ↦ 𝟙 _
     naturality := fun X Y f ↦ by
       change (smallModelRing B).obj.map f ≫ 𝟙 _ = 𝟙 _ ≫ (smallModelRing B).obj.map f
       rw [Category.comp_id, Category.id_comp] }⟩

private noncomputable def smallModelPsi2 {A B : CondensedRingObj.{u}} (φ : A ⟶ B) :
    let e := CategoryTheory.equivSmallModel.{u + 1, u, u + 1} CompHaus.{u}
    let J := coherentTopology CompHaus.{u}
    let K := smallCompHausSite.{u}
    let _ : (e.functor ⋙ 𝟭 SmallCompHaus.{u} ⋙ e.inverse).IsContinuous J J :=
      CategoryTheory.Functor.isContinuous_comp e.functor (𝟭 SmallCompHaus.{u} ⋙ e.inverse) J K J
    A ⟶ ((e.functor ⋙ 𝟭 SmallCompHaus.{u} ⋙ e.inverse).sheafPushforwardContinuous
      RingCat.{u + 1} J J).obj B :=
  let e := CategoryTheory.equivSmallModel.{u + 1, u, u + 1} CompHaus.{u}
  let J := coherentTopology CompHaus.{u}
  let K := smallCompHausSite.{u}
  let _ : (e.functor ⋙ 𝟭 SmallCompHaus.{u}).IsContinuous J K :=
    CategoryTheory.Functor.isContinuous_comp e.functor (𝟭 SmallCompHaus.{u}) J K K
  smallModelPsi1 φ ≫
    ((e.functor ⋙ 𝟭 SmallCompHaus.{u}).sheafPushforwardContinuous RingCat.{u + 1} J K).map
      (smallModelInvCounitMap B)

private noncomputable def smallModelPsi3 {A B : CondensedRingObj.{u}} (φ : A ⟶ B) :
    let J := coherentTopology CompHaus.{u}
    A ⟶ ((𝟭 CompHaus.{u}).sheafPushforwardContinuous RingCat.{u + 1} J J).obj B :=
  let e := CategoryTheory.equivSmallModel.{u + 1, u, u + 1} CompHaus.{u}
  let J := coherentTopology CompHaus.{u}
  let _ : (e.functor ⋙ 𝟭 SmallCompHaus.{u} ⋙ e.inverse).IsContinuous J J :=
    CategoryTheory.Functor.isContinuous_comp e.functor (𝟭 SmallCompHaus.{u} ⋙ e.inverse)
      J smallCompHausSite.{u} J
  smallModelPsi2 φ ≫
    (Functor.sheafPushforwardContinuousNatTrans e.unitIso.hom RingCat.{u + 1} J J).app B

private noncomputable def smallModelPushforwardCompIsoRestrictScalars
    {A B : CondensedRingObj.{u}} (φ : A ⟶ B) :
    (condensedModEquivSmallModel B).inverse ⋙
        SheafOfModules.pushforward.{u + 1}
          (F := 𝟭 SmallCompHaus.{u}) (smallModelRingMap φ) ⋙
        (condensedModEquivSmallModel A).functor ≅
      SheafOfModules.restrictScalars φ := by
  let e := CategoryTheory.equivSmallModel.{u + 1, u, u + 1} CompHaus.{u}
  let J := coherentTopology CompHaus.{u}
  let K := smallCompHausSite.{u}
  let _ : (e.functor ⋙ 𝟭 SmallCompHaus.{u}).IsContinuous J K :=
    CategoryTheory.Functor.isContinuous_comp e.functor (𝟭 SmallCompHaus.{u}) J K K
  let _ : (e.functor ⋙ 𝟭 SmallCompHaus.{u} ⋙ e.inverse).IsContinuous J J :=
    CategoryTheory.Functor.isContinuous_comp e.functor (𝟭 SmallCompHaus.{u} ⋙ e.inverse) J K J
  let iso1 := SheafOfModules.pushforwardComp.{u + 1} (smallModelUnitMap A) (smallModelRingMap φ)
  let iso2 := SheafOfModules.pushforwardComp.{u + 1} (smallModelPsi1 φ) (smallModelInvCounitMap B)
  let isoPre :=
    Functor.isoWhiskerLeft (SheafOfModules.pushforward.{u + 1} (smallModelInvCounitMap B)) iso1 ≪≫
    iso2
  let isoNat := SheafOfModules.pushforwardNatIso.{u + 1} (smallModelPsi2 φ) e.unitIso
  let idSheaf := (CategoryTheory.Functor.sheafPushforwardContinuousId (C := CompHaus.{u})
    RingCat.{u + 1} J).inv.app B
  have hEq : smallModelPsi3 φ = φ ≫ idSheaf := by
    apply Sheaf.hom_ext; ext1; funext X
    change (A.obj.map (e.unitIso.inv.app X.unop).op ≫
        (φ.hom.app ⟨e.inverse.obj (e.functor.obj X.unop)⟩ ≫ 𝟙 _)) ≫
        B.obj.map (e.unitIso.hom.app X.unop).op =
      φ.hom.app X ≫ 𝟙 _
    rw [Category.comp_id, Category.comp_id, Category.assoc, ← φ.hom.naturality,
      ← Category.assoc, ← A.obj.map_comp, ← op_comp, e.unitIso.hom_inv_id_app, op_id,
      A.obj.map_id, Category.id_comp]; rfl
  let isoCongr := SheafOfModules.pushforwardCongr.{u + 1} hEq
  let iso4 := SheafOfModules.pushforwardComp.{u + 1} (F := 𝟭 CompHaus.{u}) φ idSheaf
  have hIdSheaf : idSheaf = 𝟙 B := by apply Sheaf.hom_ext; ext1; rfl
  let isoId : SheafOfModules.pushforward.{u + 1} (F := 𝟭 CompHaus.{u}) idSheaf ≅ 𝟭 _ :=
    SheafOfModules.pushforwardCongr.{u + 1} hIdSheaf ≪≫ SheafOfModules.pushforwardId B
  exact isoPre ≪≫ isoNat ≪≫ isoCongr ≪≫
    (iso4.symm ≪≫ Functor.isoWhiskerRight isoId _ ≪≫ Functor.leftUnitor _)

/-- Adjunction `condensedExtendScalars φ ⊣ condensedRestrictScalars φ` between extension and
restriction of scalars along a condensed ring homomorphism `φ : A ⟶ B`. -/
noncomputable def condensedExtendRestrictAdjunction
    {A B : CondensedRingObj.{u}} (φ : A ⟶ B) :
    condensedExtendScalars.{u} φ ⊣ condensedRestrictScalars.{u} φ :=
  (((condensedModEquivSmallModel A).symm.toAdjunction.comp
    (SheafOfModules.pullbackPushforwardAdjunction.{u + 1}
      (F := 𝟭 SmallCompHaus.{u}) (smallModelRingMap φ))).comp
    (condensedModEquivSmallModel B).toAdjunction).ofNatIsoRight
    (smallModelPushforwardCompIsoRestrictScalars φ)

private noncomputable def smallModelCommRing (A : CondensedCommRingObj.{u}) :
    Sheaf smallCompHausSite.{u} CommRingCat.{u + 1} :=
  ((CategoryTheory.equivSmallModel.{u + 1, u, u + 1} CompHaus.{u}).sheafCongr
    (coherentTopology CompHaus.{u}) smallCompHausSite.{u} CommRingCat.{u + 1}).functor.obj A

private noncomputable def ringCatSheafSmallModelEquiv (A : CondensedCommRingObj.{u}) :
    @SheafOfModules.{u + 1, u + 1, u + 1, u + 1} SmallCompHaus.{u} _
      smallCompHausSite.{u}
      (@TauCeti.SheafOfModules.ringCatSheaf.{u + 1, u + 1, u + 1}
        SmallCompHaus.{u} _ smallCompHausSite.{u}
        (smallModelCommRing A) inferInstance) ≌
      @SheafOfModules.{u + 1, u + 1, u + 1, u + 1} SmallCompHaus.{u} _
        smallCompHausSite.{u} (smallModelRing A.toCondensedRing) := by
  let D := SmallCompHaus.{u}; let K := smallCompHausSite.{u}
  let R₁ := TauCeti.SheafOfModules.ringCatSheaf (smallModelCommRing A)
  let R₂ := smallModelRing A.toCondensedRing
  let _ : (CategoryTheory.Equivalence.refl (C := D)).functor.IsContinuous K K :=
    (inferInstance : (𝟭 D).IsContinuous K K)
  let _ : (CategoryTheory.Equivalence.refl (C := D)).inverse.IsContinuous K K :=
    (inferInstance : (𝟭 D).IsContinuous K K)
  let φ : R₁ ⟶ ((CategoryTheory.Equivalence.refl (C := D)).functor.sheafPushforwardContinuous
      RingCat.{u + 1} K K).obj R₂ :=
    ⟨{ app := fun _ ↦ 𝟙 _, naturality := fun _ _ f ↦ by
         change R₁.obj.map f ≫ 𝟙 _ = 𝟙 _ ≫ R₂.obj.map f
         rw [Category.comp_id, Category.id_comp]; rfl }⟩
  let ψ : R₂ ⟶ ((CategoryTheory.Equivalence.refl (C := D)).inverse.sheafPushforwardContinuous
      RingCat.{u + 1} K K).obj R₁ :=
    ⟨{ app := fun _ ↦ 𝟙 _, naturality := fun _ _ f ↦ by
         change R₂.obj.map f ≫ 𝟙 _ = 𝟙 _ ≫ R₁.obj.map f
         rw [Category.comp_id, Category.id_comp]; rfl }⟩
  refine SheafOfModules.pushforwardPushforwardEquivalence (CategoryTheory.Equivalence.refl (C := D))
    φ ψ
    (NatTrans.ext (funext fun X ↦ RingCat.hom_ext (RingHom.ext fun x ↦ by
      change R₁.obj.map (𝟙 X) x = (ψ.hom.app X ≫ φ.hom.app X) x; rw [R₁.obj.map_id]; rfl)))
    (NatTrans.ext (funext fun X ↦ RingCat.hom_ext (RingHom.ext fun x ↦ by
      change (φ.hom.app X ≫ ψ.hom.app X) (R₂.obj.map (𝟙 X) x) = x; rw [R₂.obj.map_id]; rfl)))

private noncomputable def condensedCommModEquivSmallModel (A : CondensedCommRingObj.{u}) :
    @SheafOfModules.{u + 1, u + 1, u + 1, u + 1} SmallCompHaus.{u} _
      smallCompHausSite.{u}
      (@TauCeti.SheafOfModules.ringCatSheaf.{u + 1, u + 1, u + 1}
        SmallCompHaus.{u} _ smallCompHausSite.{u}
        (smallModelCommRing A) inferInstance) ≌
      CondensedCommModObj.{u} A :=
  (ringCatSheafSmallModelEquiv A).trans (condensedModEquivSmallModel A.toCondensedRing)

@[instance_reducible]
private noncomputable def condensedCommModMonoidalClosed (A : CondensedCommRingObj.{u}) :
    @MonoidalClosed (CondensedCommModObj.{u} A) _
      (Monoidal.transport (condensedCommModEquivSmallModel A)) :=
  let _ : MonoidalCategory (CondensedCommModObj.{u} A) :=
    Monoidal.transport (condensedCommModEquivSmallModel A)
  MonoidalClosed.ofEquiv (condensedCommModEquivSmallModel A).inverse
    (condensedCommModEquivSmallModel A).symm.toAdjunction

/-- Tensor product bifunctor `M ⊗_A N` on condensed modules over a commutative condensed ring
`A : CondensedCommRingObj.{u}`, transported from `TauCeti.SheafOfModules` across the small model
of `CompHaus.{u}`. -/
noncomputable def condensedCommModTensor (A : CondensedCommRingObj.{u}) :
    CondensedCommModObj.{u} A ⥤ CondensedCommModObj.{u} A ⥤ CondensedCommModObj.{u} A :=
  @MonoidalCategory.curriedTensor (CondensedCommModObj.{u} A) _
    (Monoidal.transport (condensedCommModEquivSmallModel A))

/-- Internal Hom bifunctor `M ⊸ N` on condensed modules over a commutative condensed ring
`A : CondensedCommRingObj.{u}`, right adjoint to `condensedCommModTensor A`. -/
noncomputable def condensedCommModInternalHom (A : CondensedCommRingObj.{u}) :
    (CondensedCommModObj.{u} A)ᵒᵖ ⥤ CondensedCommModObj.{u} A ⥤ CondensedCommModObj.{u} A :=
  @MonoidalClosed.internalHom (CondensedCommModObj.{u} A) _
    (Monoidal.transport (condensedCommModEquivSmallModel A))
    (condensedCommModMonoidalClosed A)

/-- Closed symmetric monoidal tensor–Hom adjunction
`(condensedCommModTensor A).obj M ⊣ (condensedCommModInternalHom A).obj (op M)` on
`CondensedCommModObj.{u} A`. -/
noncomputable def condensedCommModTensorHomAdjunction
    (A : CondensedCommRingObj.{u}) (M : CondensedCommModObj.{u} A) :
    (condensedCommModTensor A).obj M ⊣ (condensedCommModInternalHom A).obj (op M) :=
  @ihom.adjunction (CondensedCommModObj.{u} A) _
    (Monoidal.transport (condensedCommModEquivSmallModel A)) M
    (@MonoidalClosed.closed (CondensedCommModObj.{u} A) _
      (Monoidal.transport (condensedCommModEquivSmallModel A))
      (condensedCommModMonoidalClosed A) M)

end LimitsColimitsAndAdjunctions

end

end Condensed.ProfiniteAnalytic
