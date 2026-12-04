/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Limits.Filtered

import Mathlib.Algebra.Category.Ring.Adjunctions

/-!
# Very Concrete Categories and Ringed Sites

This module develops very concrete categories (`CategoryTheory.VeryConcreteCategory`), ringed
sites (`CategoryTheory.RingedSite`), morphisms of ringed sites (`CategoryTheory.RingedSite.Hom`),
the induced pushforward--pullback adjunction on categories of sheaves of modules over ringed sites,
and concrete positive and negative witnesses. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `CategoryTheory.VeryConcreteCategory`: a category equipped with a faithful, conservative
  forgetful functor to `Type v` preserving `v`-small limits and `v`-small filtered colimits,
  together with canonical instances for `Type v`, `AddCommGrpCat.{v}`, `CommRingCat.{v}`, and
  `ModuleCat.{v} R`.
* `CategoryTheory.RingedSite`: a category `C` equipped with a Grothendieck topology `topology`
  and a structure sheaf `struct` of commutative rings.
* `CategoryTheory.RingedSite.toRingCatSheaf` and `CategoryTheory.RingedSite.Module`: the
  underlying sheaf of rings and the category of sheaves of modules over a ringed site.
* `CategoryTheory.RingedSite.Hom` and `CategoryTheory.RingedSite.instCategoryRingedSite`:
  morphisms of ringed sites and their category structure.
* `CategoryTheory.RingedSite.Hom.pushforward`, `CategoryTheory.RingedSite.Hom.pullback`, and
  `CategoryTheory.RingedSite.Hom.pullbackPushforwardAdjunction`: pushforward, pullback, and the
  pullback--pushforward adjunction on sheaves of modules along a morphism of ringed sites.
* `CategoryTheory.RingedSite.point`: the point ringed site associated to a commutative ring.

## Main results

* `CategoryTheory.instVeryConcreteCategoryType`,
  `CategoryTheory.instVeryConcreteCategoryAddCommGrpCat`,
  `CategoryTheory.instVeryConcreteCategoryCommRingCat`,
  `CategoryTheory.instVeryConcreteCategoryModuleCat`: standard algebraic categories are very
  concrete.
* `CategoryTheory.not_reflectsIsomorphisms_forget_topCat`: for every universe `u`, the forgetful
  functor `TopCat.{u} ⥤ Type u` does not reflect isomorphisms.
* `CategoryTheory.instHasSheafComposeForget₂RingCat`: postcomposition with
  `forget₂ CommRingCat.{w} RingCat.{w}` preserves sheaves on every ringed site.
* `CategoryTheory.RingedSite.Hom.instIsRightAdjointPushforward`: for `w`-small ringed sites,
  module pushforward along any morphism of ringed sites is a right adjoint.
* `CategoryTheory.RingedSite.pointIntModuleAbelian`: the category of sheaves of modules over
  `RingedSite.point.{0} ℤ` is abelian.

## Implementation notes

* General constructions and theorems are universe-polymorphic over site universes `u, v` and
  ring universe `w`.
* Sheaves of modules over a ringed site `R` are defined via `SheafOfModules.{w} R.toRingCatSheaf`
  after forgetting commutativity of `R.struct` along `forget₂ CommRingCat.{w} RingCat.{w}`.

## References

* [M. Artin, A. Grothendieck, and J.-L. Verdier, *Séminaire de géométrie algébrique du Bois-Marie
  1963–1964: Théorie des topos et cohomologie étale des schémas (SGA 4), Tome 1*][sga-4-tome-1]
  (1972), Lecture Notes in Mathematics 269, Springer-Verlag, Berlin, doi:10.1007/bfb0081551,
  Zbl 0234.00007.
* M. Artin, A. Grothendieck, and J.-L. Verdier, *Théorie des Topos et Cohomologie Étale des
  Schémas (SGA 4), Tome 2* (1972), Lecture Notes in Mathematics 270, Springer-Verlag, Berlin,
  Exposé IV, §13, doi:10.1007/bfb0070714.
* [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006] (2006), Grundlehren der
  mathematischen Wissenschaften 332, Springer, Berlin, Chapters 17–18, doi:10.1007/3-540-27950-4.
* [P. T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*][Elephant] (2002),
  Oxford Logic Guides 43, Vol. 1, Oxford University Press, ISBN 978-0-19-853425-9,
  doi:10.1093/oso/9780198515982.001.0001.

## Tags

very concrete category, ringed site, Grothendieck topology, sheaf of modules,
pullback-pushforward adjunction
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w u₁ v₁

namespace CategoryTheory

section VeryConcrete

/-- A category `D` is *very concrete* (over `Type v`) if it admits `v`-small filtered colimits and
is equipped with a faithful, isomorphism-reflecting forgetful functor `forget : D ⥤ Type v` that
preserves `v`-small limits and `v`-small filtered colimits. -/
class VeryConcreteCategory (D : Type u) [Category.{v} D] where
  /-- The underlying-set forgetful functor. -/
  forget : D ⥤ Type v
  /-- Existence of `v`-small filtered colimits in `D`. -/
  [hasFilteredColimits : HasFilteredColimitsOfSize.{v, v} D]
  /-- Faithfulness of the forgetful functor. -/
  [faithful : forget.Faithful]
  /-- Conservativity (reflection of isomorphisms) of the forgetful functor. -/
  [conservative : forget.ReflectsIsomorphisms]
  /-- Preservation of `v`-small limits by the forgetful functor. -/
  [preservesLimits : PreservesLimitsOfSize.{v, v} forget]
  /-- Preservation of `v`-small filtered colimits by the forgetful functor. -/
  [preservesFilteredColimits : PreservesFilteredColimitsOfSize.{v, v} forget]

attribute [instance] VeryConcreteCategory.hasFilteredColimits
  VeryConcreteCategory.faithful VeryConcreteCategory.conservative
  VeryConcreteCategory.preservesLimits VeryConcreteCategory.preservesFilteredColimits

/-- Projection of `VeryConcreteCategory.forget` on a constructor term. -/
@[simp]
theorem VeryConcreteCategory.mk_forget {D : Type u} [Category.{v} D] (F : D ⥤ Type v)
    [HasFilteredColimitsOfSize.{v, v} D] [F.Faithful] [F.ReflectsIsomorphisms]
    [PreservesLimitsOfSize.{v, v} F] [PreservesFilteredColimitsOfSize.{v, v} F] :
    (@VeryConcreteCategory.mk D _ F _ _ _ _ _).forget = F :=
  rfl

/-- `Type v` is a very concrete category with forgetful functor `𝟭 (Type v)`. -/
instance instVeryConcreteCategoryType : VeryConcreteCategory.{v + 1, v} (Type v) where
  forget := 𝟭 (Type v)

/-- The forgetful functor of `VeryConcreteCategory (Type v)` is the identity functor. -/
@[simp]
theorem veryConcreteCategory_forget_type :
    (VeryConcreteCategory.forget : Type v ⥤ Type v) = 𝟭 (Type v) :=
  rfl

/-- `AddCommGrpCat.{v}` is a very concrete category. -/
noncomputable instance instVeryConcreteCategoryAddCommGrpCat :
    VeryConcreteCategory.{v + 1, v} AddCommGrpCat.{v} where
  forget := CategoryTheory.forget AddCommGrpCat.{v}

/-- The forgetful functor of `VeryConcreteCategory AddCommGrpCat.{v}` is
`CategoryTheory.forget AddCommGrpCat.{v}`. -/
@[simp]
theorem veryConcreteCategory_forget_addCommGrpCat :
    (VeryConcreteCategory.forget : AddCommGrpCat.{v} ⥤ Type v) =
      CategoryTheory.forget AddCommGrpCat.{v} :=
  rfl

/-- `CommRingCat.{v}` is a very concrete category. -/
noncomputable instance instVeryConcreteCategoryCommRingCat :
    VeryConcreteCategory.{v + 1, v} CommRingCat.{v} where
  forget := CategoryTheory.forget CommRingCat.{v}

/-- The forgetful functor of `VeryConcreteCategory CommRingCat.{v}` is
`CategoryTheory.forget CommRingCat.{v}`. -/
@[simp]
theorem veryConcreteCategory_forget_commRingCat :
    (VeryConcreteCategory.forget : CommRingCat.{v} ⥤ Type v) =
      CategoryTheory.forget CommRingCat.{v} :=
  rfl

/-- `ModuleCat.{v} R` is a very concrete category for any ring `R`. -/
noncomputable instance instVeryConcreteCategoryModuleCat {R : Type w} [Ring R] :
    VeryConcreteCategory.{max w (v + 1), v} (ModuleCat.{v} R) where
  forget := CategoryTheory.forget (ModuleCat.{v} R)
  preservesFilteredColimits :=
    have : PreservesColimitsOfSize.{v, v} (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) :=
      @ModuleCat.forget₂PreservesColimitsOfSize.{v, w, v, v} R _ _
    have : PreservesFilteredColimitsOfSize.{v, v}
        (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) :=
      Limits.PreservesColimits.preservesFilteredColimits _
    Limits.comp_preservesFilteredColimits
      (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) (CategoryTheory.forget AddCommGrpCat.{v})

/-- The forgetful functor of `VeryConcreteCategory (ModuleCat.{v} R)` is
`CategoryTheory.forget (ModuleCat.{v} R)`. -/
@[simp]
theorem veryConcreteCategory_forget_moduleCat {R : Type w} [Ring R] :
    (VeryConcreteCategory.forget : ModuleCat.{v} R ⥤ Type v) =
      CategoryTheory.forget (ModuleCat.{v} R) :=
  rfl

end VeryConcrete

section RingedSite

/-- A ringed site consists of a category `C`, a Grothendieck topology `topology` on `C`, and a
structure sheaf `struct` of commutative rings on `(C, topology)`. -/
structure RingedSite where
  /-- The underlying category of the site. -/
  C : Type u
  /-- The category instance on `C`. -/
  [cat : Category.{v} C]
  /-- The Grothendieck topology on `C`. -/
  topology : GrothendieckTopology C
  /-- The structure sheaf of commutative rings. -/
  struct : Sheaf topology CommRingCat.{w}

attribute [instance] RingedSite.cat

private theorem forget₂CommRingRingPreservesLimits :
    PreservesLimitsOfSize.{v, max u v} (forget₂ CommRingCat.{w} RingCat.{w}) where
  preservesLimitsOfShape {J} _ :=
    { preservesLimit := fun {F} ↦
        { preserves := fun {c} hc ↦ by
            have hct : IsLimit ((CategoryTheory.forget CommRingCat.{w}).mapCone c) :=
              isLimitOfPreserves (CategoryTheory.forget CommRingCat.{w}) hc
            have hsmall₁ : Small.{w}
                (Functor.sections (F ⋙ CategoryTheory.forget CommRingCat.{w})) :=
              ⟨c.pt, ⟨(Types.isLimitEquivSections hct).symm⟩⟩
            have hsmall₂ : Small.{w}
                (Functor.sections
                  ((F ⋙ forget₂ CommRingCat.{w} RingCat.{w}) ⋙
                    CategoryTheory.forget RingCat.{w})) :=
              hsmall₁
            have : HasLimit (F ⋙ forget₂ CommRingCat.{w} RingCat.{w}) := inferInstance
            have : CreatesLimit F (forget₂ CommRingCat.{w} RingCat.{w}) := inferInstance
            exact ⟨isLimitOfPreserves (forget₂ CommRingCat.{w} RingCat.{w}) hc⟩ } }

/-- The topology of any ringed site admits sheaf composition with
`forget₂ CommRingCat.{w} RingCat.{w}`. -/
noncomputable instance instHasSheafComposeForget₂RingCat (R : RingedSite.{u, v, w}) :
    R.topology.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w}) :=
  @hasSheafCompose_of_preservesLimitsOfSize _ _ _ _ _ _ R.topology
    (forget₂ CommRingCat.{w} RingCat.{w}) forget₂CommRingRingPreservesLimits.{u, v, w}

/-- The underlying sheaf of rings of a ringed site `R`, obtained by forgetting commutativity. -/
@[expose]
noncomputable def RingedSite.toRingCatSheaf (R : RingedSite.{u, v, w}) :
    Sheaf R.topology RingCat.{w} :=
  (sheafCompose R.topology (forget₂ CommRingCat.{w} RingCat.{w})).obj R.struct

/-- The underlying presheaf of `R.toRingCatSheaf` is `R.struct.obj` composed with the forgetful
functor from commutative rings to rings. -/
@[simp]
theorem RingedSite.toRingCatSheaf_val (R : RingedSite.{u, v, w}) :
    R.toRingCatSheaf.obj = R.struct.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w} :=
  rfl

/-- Definitional unfolding of `RingedSite.toRingCatSheaf`. -/
theorem RingedSite.toRingCatSheaf_def (R : RingedSite.{u, v, w}) :
    R.toRingCatSheaf =
      (sheafCompose R.topology (forget₂ CommRingCat.{w} RingCat.{w})).obj R.struct :=
  rfl

/-- The category of sheaves of modules over a ringed site `R`. -/
abbrev RingedSite.Module (R : RingedSite.{u, v, w}) : Type (max u v (w + 1)) :=
  SheafOfModules.{w} R.toRingCatSheaf

namespace RingedSite

/-- A morphism `R ⟶ S` of ringed sites consists of a continuous functor
`functor : S.C ⥤ R.C` together with a comorphism of structure sheaves
`c : S.struct ⟶ functor_* R.struct`. -/
structure Hom (R S : RingedSite.{u, v, w}) where
  /-- The underlying continuous functor between the sites (contravariant on sites). -/
  functor : S.C ⥤ R.C
  /-- Continuity of `functor` with respect to the site topologies. -/
  [isContinuous : functor.IsContinuous S.topology R.topology]
  /-- The comorphism of structure sheaves of commutative rings. -/
  c : S.struct ⟶
    (functor.sheafPushforwardContinuous CommRingCat.{w} S.topology R.topology).obj R.struct

attribute [instance] Hom.isContinuous

/-- Extensionality for morphisms of ringed sites. -/
@[ext (iff := false)]
theorem Hom.ext {R S : RingedSite.{u, v, w}} (φ ψ : Hom R S)
    (hfun : φ.functor = ψ.functor)
    (hc : ∀ U : S.Cᵒᵖ,
      φ.c.hom.app U ≫
        eqToHom (congrArg (fun F : S.C ⥤ R.C ↦ R.struct.obj.obj (op (F.obj (unop U)))) hfun) =
        ψ.c.hom.app U) :
    φ = ψ := by
  rcases φ with ⟨F, hF, c⟩
  rcases ψ with ⟨G, hG, c'⟩
  dsimp only at hfun
  subst hfun
  congr 1
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  exact (Category.comp_id _).symm.trans (hc U)

/-- The identity morphism on a ringed site `R`. -/
@[expose]
def Hom.id (R : RingedSite.{u, v, w}) : Hom R R where
  functor := 𝟭 R.C
  c := 𝟙 R.struct

/-- Composition of morphisms of ringed sites. -/
@[expose]
def Hom.comp {R S T : RingedSite.{u, v, w}} (φ : Hom R S) (ψ : Hom S T) : Hom R T where
  functor := ψ.functor ⋙ φ.functor
  isContinuous := Functor.isContinuous_comp ψ.functor φ.functor T.topology S.topology R.topology
  c := ψ.c ≫
    (ψ.functor.sheafPushforwardContinuous CommRingCat.{w} T.topology S.topology).map φ.c

/-- Category structure on `RingedSite`. -/
instance instCategoryRingedSite : Category (RingedSite.{u₁, v₁, w}) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp φ := by
    apply Hom.ext ((Hom.id _).comp φ) φ rfl
    intro U
    change (φ.c.hom.app U ≫ 𝟙 _) ≫ 𝟙 _ = φ.c.hom.app U
    rw [Category.comp_id, Category.comp_id]
  comp_id φ := by
    apply Hom.ext (φ.comp (Hom.id _)) φ rfl
    intro U
    change (𝟙 _ ≫ φ.c.hom.app U) ≫ 𝟙 _ = φ.c.hom.app U
    rw [Category.id_comp, Category.comp_id]
  assoc φ ψ χ := by
    apply Hom.ext ((φ.comp ψ).comp χ) (φ.comp (ψ.comp χ)) rfl
    intro U
    exact Eq.trans (Category.comp_id _) (Category.assoc _ _ _).symm

/-- Extensionality for morphisms `R ⟶ S` in the category `RingedSite`. -/
@[ext (iff := false)]
theorem hom_ext {R S : RingedSite.{u, v, w}} (φ ψ : R ⟶ S)
    (hfun : φ.functor = ψ.functor)
    (hc : ∀ U : S.Cᵒᵖ,
      φ.c.hom.app U ≫
        eqToHom (congrArg (fun F : S.C ⥤ R.C ↦ R.struct.obj.obj (op (F.obj (unop U)))) hfun) =
        ψ.c.hom.app U) :
    φ = ψ :=
  Hom.ext φ ψ hfun hc

/-- The underlying functor of the identity morphism `𝟙 R` is `𝟭 R.C`. -/
@[simp]
theorem id_functor (R : RingedSite.{u, v, w}) : (𝟙 R : R ⟶ R).functor = 𝟭 R.C :=
  rfl

/-- The comorphism of structure sheaves of `𝟙 R` is `𝟙 R.struct`. -/
@[simp]
theorem id_c (R : RingedSite.{u, v, w}) : (𝟙 R : R ⟶ R).c = 𝟙 R.struct :=
  rfl

/-- The underlying functor of a composite morphism `φ ≫ ψ` is `ψ.functor ⋙ φ.functor`. -/
@[simp]
theorem comp_functor {R S T : RingedSite.{u, v, w}} (φ : R ⟶ S) (ψ : S ⟶ T) :
    (φ ≫ ψ).functor = ψ.functor ⋙ φ.functor :=
  rfl

/-- The comorphism of structure sheaves of a composite morphism `φ ≫ ψ`. -/
@[simp, reassoc]
theorem comp_c {R S T : RingedSite.{u, v, w}} (φ : R ⟶ S) (ψ : S ⟶ T) :
    (φ ≫ ψ).c =
      ψ.c ≫ (ψ.functor.sheafPushforwardContinuous CommRingCat.{w} T.topology S.topology).map φ.c :=
  rfl

namespace Hom

/-- The morphism of sheaves of rings underlying a morphism of ringed sites `φ : R ⟶ S`. -/
@[expose]
def toRingCatHom {R S : RingedSite.{u, v, w}} (φ : R ⟶ S) :
    S.toRingCatSheaf ⟶
      (φ.functor.sheafPushforwardContinuous RingCat.{w} S.topology R.topology).obj
        R.toRingCatSheaf where
  hom := Functor.whiskerRight φ.c.hom (forget₂ CommRingCat.{w} RingCat.{w})

/-- The underlying presheaf morphism of `φ.toRingCatHom`. -/
@[simp]
theorem toRingCatHom_hom {R S : RingedSite.{u, v, w}} (φ : R ⟶ S) :
    φ.toRingCatHom.hom =
      Functor.whiskerRight φ.c.hom (forget₂ CommRingCat.{w} RingCat.{w}) :=
  rfl

/-- Definitional unfolding of `RingedSite.Hom.toRingCatHom`. -/
theorem toRingCatHom_def {R S : RingedSite.{u, v, w}} (φ : R ⟶ S) :
    φ.toRingCatHom =
      ⟨Functor.whiskerRight φ.c.hom (forget₂ CommRingCat.{w} RingCat.{w})⟩ :=
  rfl

/-- `toRingCatHom` sends the identity morphism `𝟙 R` to `𝟙 R.toRingCatSheaf`. -/
@[simp]
theorem toRingCatHom_id (R : RingedSite.{u, v, w}) :
    (𝟙 R : R ⟶ R).toRingCatHom = 𝟙 R.toRingCatSheaf :=
  rfl

/-- `toRingCatHom` respects composition of morphisms of ringed sites. -/
@[simp]
theorem toRingCatHom_comp {R S T : RingedSite.{u, v, w}} (φ : R ⟶ S) (ψ : S ⟶ T) :
    (φ ≫ ψ).toRingCatHom =
      ψ.toRingCatHom ≫
        (ψ.functor.sheafPushforwardContinuous RingCat.{w} T.topology S.topology).map
          φ.toRingCatHom :=
  rfl

/-- For small ringed sites in universe `w`, module pushforward along any morphism is a right
adjoint. -/
noncomputable instance instIsRightAdjointPushforward {R S : RingedSite.{w, w, w}} (φ : R ⟶ S) :
    (SheafOfModules.pushforward.{w} φ.toRingCatHom).IsRightAdjoint :=
  let f : S.toRingCatSheaf.obj ⟶ φ.functor.op ⋙ R.toRingCatSheaf.obj := φ.toRingCatHom.hom
  have : (PresheafOfModules.pushforward.{w} f).IsRightAdjoint := inferInstance
  inferInstance

/-- The pushforward functor `R.Module ⥤ S.Module` induced by a morphism of ringed sites
`φ : R ⟶ S`. -/
@[expose]
noncomputable def pushforward {R S : RingedSite.{u, v, w}} (φ : R ⟶ S) :
    R.Module ⥤ S.Module :=
  SheafOfModules.pushforward.{w} φ.toRingCatHom

/-- Definitional unfolding of `RingedSite.Hom.pushforward`. -/
theorem pushforward_def {R S : RingedSite.{u, v, w}} (φ : R ⟶ S) :
    φ.pushforward = SheafOfModules.pushforward.{w} φ.toRingCatHom :=
  rfl

/-- Underlying presheaf of modules of `(φ.pushforward.obj M)`. -/
@[simp]
theorem pushforward_obj_val {R S : RingedSite.{u, v, w}} (φ : R ⟶ S) (M : R.Module) :
    (φ.pushforward.obj M).val = (PresheafOfModules.pushforward φ.toRingCatHom.hom).obj M.val :=
  rfl

/-- Underlying morphism of presheaves of modules of `(φ.pushforward.map f)`. -/
@[simp]
theorem pushforward_map_val {R S : RingedSite.{u, v, w}} (φ : R ⟶ S) {M N : R.Module}
    (f : M ⟶ N) :
    (φ.pushforward.map f).val = (PresheafOfModules.pushforward φ.toRingCatHom.hom).map f.val :=
  rfl

/-- The pullback functor `S.Module ⥤ R.Module` induced by a morphism of ringed sites
`φ : R ⟶ S`, left adjoint to `φ.pushforward`. -/
@[expose]
noncomputable def pullback {R S : RingedSite.{u, v, w}} (φ : R ⟶ S)
    [(SheafOfModules.pushforward.{w} φ.toRingCatHom).IsRightAdjoint] :
    S.Module ⥤ R.Module :=
  SheafOfModules.pullback.{w} φ.toRingCatHom

/-- Definitional unfolding of `RingedSite.Hom.pullback`. -/
theorem pullback_def {R S : RingedSite.{u, v, w}} (φ : R ⟶ S)
    [(SheafOfModules.pushforward.{w} φ.toRingCatHom).IsRightAdjoint] :
    φ.pullback = SheafOfModules.pullback.{w} φ.toRingCatHom :=
  rfl

/-- The pullback-pushforward adjunction `φ.pullback ⊣ φ.pushforward` for sheaves of modules
along a morphism of ringed sites `φ : R ⟶ S`. -/
@[expose]
noncomputable def pullbackPushforwardAdjunction {R S : RingedSite.{u, v, w}} (φ : R ⟶ S)
    [(SheafOfModules.pushforward.{w} φ.toRingCatHom).IsRightAdjoint] :
    φ.pullback ⊣ φ.pushforward :=
  SheafOfModules.pullbackPushforwardAdjunction.{w} φ.toRingCatHom

/-- Definitional unfolding of `RingedSite.Hom.pullbackPushforwardAdjunction`. -/
theorem pullbackPushforwardAdjunction_def {R S : RingedSite.{u, v, w}} (φ : R ⟶ S)
    [(SheafOfModules.pushforward.{w} φ.toRingCatHom).IsRightAdjoint] :
    φ.pullbackPushforwardAdjunction =
      SheafOfModules.pullbackPushforwardAdjunction.{w} φ.toRingCatHom :=
  rfl

end Hom

/-- The point ringed site associated to a commutative ring `A`, with underlying category
`Discrete PUnit.{u + 1}`, bottom Grothendieck topology `⊥`, and constant sheaf
`CommRingCat.of A`. -/
@[expose]
def point (A : Type w) [CommRing A] : RingedSite.{u, u, w} where
  C := Discrete PUnit.{u + 1}
  topology := ⊥
  struct :=
    ⟨(Functor.const (Discrete PUnit.{u + 1})ᵒᵖ).obj (CommRingCat.of A), Presheaf.isSheaf_bot _⟩

/-- The underlying category of `RingedSite.point.{u} A` is `Discrete PUnit.{u + 1}`. -/
@[simp]
theorem point_C (A : Type w) [CommRing A] : (point.{u} A).C = Discrete PUnit.{u + 1} :=
  rfl

/-- The Grothendieck topology of `RingedSite.point.{u} A` is `⊥`. -/
@[simp]
theorem point_topology (A : Type w) [CommRing A] :
    (point.{u} A).topology = (⊥ : GrothendieckTopology (Discrete PUnit.{u + 1})) :=
  rfl

/-- The underlying presheaf of `RingedSite.point.{u} A` is the constant presheaf at
`CommRingCat.of A`. -/
@[simp]
theorem point_struct_obj (A : Type w) [CommRing A] :
    (point.{u} A).struct.obj =
      (Functor.const (Discrete PUnit.{u + 1})ᵒᵖ).obj (CommRingCat.of A) :=
  rfl

/-- Positive witness: the category of modules `(RingedSite.point.{0} ℤ).Module` over the integer
point ringed site is abelian. -/
@[expose, instance_reducible]
noncomputable def pointIntModuleAbelian : Abelian (RingedSite.point.{0} ℤ).Module :=
  inferInstance

end RingedSite

end RingedSite

section NegativeWitness

/-- Negative witness: for every universe `u`, the forgetful functor
`CategoryTheory.forget TopCat.{u}` does not reflect isomorphisms, witnessed by the identity map
from discrete `ULift.{u} Bool` to indiscrete `ULift.{u} Bool`. -/
theorem not_reflectsIsomorphisms_forget_topCat :
    ¬ (CategoryTheory.forget TopCat.{u}).ReflectsIsomorphisms := by
  intro h
  let f : TopCat.discrete.obj (ULift.{u} Bool) ⟶ TopCat.trivial.obj (ULift.{u} Bool) :=
    TopCat.adj₂.unit.app (TopCat.discrete.obj (ULift.{u} Bool))
  have hfiso : IsIso ((CategoryTheory.forget TopCat.{u}).map f) :=
    inferInstanceAs (IsIso (𝟙 (ULift.{u} Bool)))
  have : IsIso f := @Functor.ReflectsIsomorphisms.reflects _ _ _ _ _ h _ _ f hfiso
  let e : TopCat.discrete.obj (ULift.{u} Bool) ≃ₜ TopCat.trivial.obj (ULift.{u} Bool) :=
    TopCat.homeoOfIso (asIso f)
  let t : TopCat.discrete.obj (ULift.{u} Bool) := ULift.up true
  have hopen : IsOpen ({ULift.up.{u} true} : Set (TopCat.trivial.obj (ULift.{u} Bool))) := by
    have himg : IsOpen (e '' ({t} : Set (TopCat.discrete.obj (ULift.{u} Bool)))) :=
      e.isOpenMap _ (isOpen_discrete _)
    rw [Set.image_singleton] at himg
    exact himg
  change @IsOpen (ULift.{u} Bool) ⊤ ({ULift.up true} : Set (ULift.{u} Bool)) at hopen
  rw [TopologicalSpace.isOpen_top_iff] at hopen
  rcases hopen with h1 | h2
  · exact Set.singleton_ne_empty (ULift.up true) h1
  · have heq : (ULift.up.{u} false : ULift.{u} Bool) = ULift.up.{u} true :=
      Set.mem_singleton_iff.mp (h2 ▸ Set.mem_univ (ULift.up.{u} false))
    exact Bool.noConfusion (congrArg ULift.down heq)

end NegativeWitness

end CategoryTheory
