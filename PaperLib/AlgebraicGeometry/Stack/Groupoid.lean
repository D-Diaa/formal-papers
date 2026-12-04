module

public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import Mathlib.CategoryTheory.Sites.Descent.Precoverage
public import Mathlib.CategoryTheory.Sites.Spaces
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Core

import Mathlib.Topology.Sheaves.SheafCondition.Sites
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Stacks in Groupoids, Maximal Groupoid Cores, and Local Sub-Pseudofunctors

Let `C` be a category and `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}` be a contravariant
category-valued pseudofunctor on `C`. Mathlib's `Pseudofunctor.IsPrestack` and
`Pseudofunctor.IsStack` express descent of morphisms and effective descent of objects with respect
to a Grothendieck topology `J` on `C`, without requiring the fiber categories `F.obj X` to be
groupoids.

This module develops the groupoid-valued descent layer, maximal groupoid cores, topology
monotonicity, and `J`-local full sub-pseudofunctors:
1. **Groupoid-valued pseudofunctors and stacks in groupoids**: `IsInGroupoids`,
   `IsPrestackInGroupoids`, and `IsStackInGroupoids`.
2. **Core pseudofunctor and strong inclusion**: `corePseudofunctor` sending `X` to
   `Cat.of (Core (F.obj X))` and `f` to `(F.map f).toFunctor.core` (identified with
   `CategoryTheory.Core.functorToCoreOfIsIso` via `coreMap_eq_core`), together with the strong
   transformation `coreInclusion : StrongTrans (corePseudofunctor F) F`.
3. **Topology monotonicity, bottom topology, isomorphism descent, and core permanence**:
   monotonicity under `J₁ ≤ J₂`, universal stack instances on `⊥`, groupoid inheritance for
   `F.DescentData f`, covering-family descent of isomorphisms `isIso_iff_of_sieve_mem`, permanence
   of prestack and stack conditions on `corePseudofunctor F`, and fiberwise characterizations of
   `IsInGroupoids F` via `coreInclusion F`.
4. **Pullback-stable and `J`-local object properties**: `ObjectProperty.IsLocal`,
   prestack permanence on `P.fullsubcategory`, equivalence between `ObjectProperty.IsLocal P J` and
   `P.fullsubcategory.IsStack J` on stacks, and `ObjectProperty.isLocal_toGrothendieck_iff`.
5. **Separation witnesses**: nontrivial positive and negative witnesses for `IsInGroupoids` and for
   `ObjectProperty.IsLocal` on `(Opens Bool, Opens.grothendieckTopology Bool)`.

## Main declarations

- `PaperLib.CategoryTheory.Pseudofunctor.IsInGroupoids`, `IsPrestackInGroupoids`,
  `IsStackInGroupoids`
- `PaperLib.CategoryTheory.Pseudofunctor.corePseudofunctor`,
  `PaperLib.CategoryTheory.Pseudofunctor.coreInclusion`
- `PaperLib.CategoryTheory.Pseudofunctor.IsPrestack.of_le`, `IsStack.of_le`,
  `IsPrestackInGroupoids.of_le`, `IsStackInGroupoids.of_le`
- `PaperLib.CategoryTheory.Pseudofunctor.instIsPrestackBot`, `instIsStackBot`,
  `instIsGroupoidDescentData`, `isIso_iff_of_sieve_mem`
- `PaperLib.CategoryTheory.Pseudofunctor.instIsInGroupoidsCorePseudofunctor`,
  `instIsPrestackCorePseudofunctor`, `instIsStackCorePseudofunctor`,
  `isInGroupoids_iff_forall_full_coreInclusion`,
  `isInGroupoids_iff_forall_isEquivalence_coreInclusion`
- `PaperLib.CategoryTheory.Pseudofunctor.ObjectProperty.IsLocal`,
  `instIsPrestackFullsubcategory`, `instIsStackFullsubcategory`,
  `isLocal_of_isStack_fullsubcategory`, `isLocal_iff_isStack_fullsubcategory`,
  `isLocal_toGrothendieck_iff`
- `PaperLib.CategoryTheory.Pseudofunctor.constBoolCatPseudofunctor`,
  `opensBoolFnPseudofunctor`, `opensBoolAllTrueProp`, `opensBoolConstProp`

## References

- P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*,
  Publications Mathématiques de l'IHÉS **36** (1969), 75–109, doi:10.1007/bf02684599.
- G. Laumon and L. Moret-Bailly, *Champs algébriques*, Springer-Verlag, Berlin, 2000,
  ISBN 9783540657613, doi:10.1007/978-3-540-24899-6.
- B. Fantechi, L. Göttsche, L. Illusie, S. Kleiman, N. Nitsure, and A. Vistoli,
  *Fundamental Algebraic Geometry*, American Mathematical Society, Providence, RI, 2006,
  doi:10.1090/surv/123.
- M. Olsson, *Algebraic Spaces and Stacks*, American Mathematical Society, Providence, RI, 2016,
  doi:10.1090/coll/062.
- S. Mac Lane, *Categories for the Working Mathematician*, Springer, New York, 1971,
  doi:10.1007/978-1-4612-9839-7.
-/

public section

open CategoryTheory CategoryTheory.Pseudofunctor Bicategory Opposite Limits TopologicalSpace

universe t w₁ v₁ u₁ v v' u u'

namespace PaperLib.CategoryTheory.Pseudofunctor

/-! ### 1. Groupoid-valued pseudofunctors, stacks in groupoids, and the core pseudofunctor -/

section Groupoids

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- A `Cat`-valued pseudofunctor `F : B ⥤ᵖ Cat` is valued in groupoids (fibered in groupoids) if
every fiber category `F.obj X` is a groupoid, i.e. every morphism in `F.obj X` is an isomorphism. -/
class IsInGroupoids (F : B ⥤ᵖ Cat.{v', u'}) : Prop where
  /-- Every fiber category `F.obj X` is a groupoid. -/
  isGroupoid (X : B) : IsGroupoid (F.obj X)

attribute [scoped instance] IsInGroupoids.isGroupoid

/-- `F` is valued in groupoids if and only if every fiber category `F.obj X` is a groupoid. -/
@[grind =]
lemma isInGroupoids_iff (F : B ⥤ᵖ Cat.{v', u'}) :
    IsInGroupoids F ↔ ∀ X : B, IsGroupoid (F.obj X) :=
  ⟨fun h X ↦ h.isGroupoid X, fun h ↦ ⟨h⟩⟩

end Groupoids

section SiteGroupoids

variable {C : Type u} [Category.{v} C]

/-- A contravariant `Cat`-valued pseudofunctor `F` on `C` is a prestack in groupoids for a
Grothendieck topology `J` if `F` is a prestack for `J` and every fiber category of `F` is a
groupoid. -/
class IsPrestackInGroupoids (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    (J : GrothendieckTopology C) : Prop where
  /-- `F` is a prestack for `J`. -/
  toIsPrestack : F.IsPrestack J
  /-- Every fiber category of `F` is a groupoid. -/
  toIsInGroupoids : IsInGroupoids F

attribute [scoped instance] IsPrestackInGroupoids.toIsPrestack
attribute [instance] IsPrestackInGroupoids.toIsInGroupoids

/-- `F` is a prestack in groupoids for `J` if and only if it is a prestack for `J` and valued in
groupoids. -/
@[grind =]
lemma isPrestackInGroupoids_iff (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    (J : GrothendieckTopology C) :
    IsPrestackInGroupoids F J ↔ F.IsPrestack J ∧ IsInGroupoids F :=
  ⟨fun h ↦ ⟨h.toIsPrestack, h.toIsInGroupoids⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsPrestack := h₁, toIsInGroupoids := h₂ }⟩

/-- A contravariant `Cat`-valued pseudofunctor `F` on `C` is a stack in groupoids for a
Grothendieck topology `J` if `F` is a stack for `J` and every fiber category of `F` is a
groupoid. -/
class IsStackInGroupoids (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    (J : GrothendieckTopology C) : Prop where
  /-- `F` is a stack for `J`. -/
  toIsStack : F.IsStack J
  /-- Every fiber category of `F` is a groupoid. -/
  toIsInGroupoids : IsInGroupoids F

attribute [scoped instance] IsStackInGroupoids.toIsStack
attribute [instance] IsStackInGroupoids.toIsInGroupoids

/-- Every stack in groupoids is a prestack in groupoids. -/
instance IsStackInGroupoids.toIsPrestackInGroupoids (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    (J : GrothendieckTopology C) [IsStackInGroupoids F J] : IsPrestackInGroupoids F J where
  toIsPrestack := inferInstance
  toIsInGroupoids := inferInstance

/-- `F` is a stack in groupoids for `J` if and only if it is a stack for `J` and valued in
groupoids. -/
@[grind =]
lemma isStackInGroupoids_iff (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    (J : GrothendieckTopology C) :
    IsStackInGroupoids F J ↔ F.IsStack J ∧ IsInGroupoids F :=
  ⟨fun h ↦ ⟨h.toIsStack, h.toIsInGroupoids⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsStack := h₁, toIsInGroupoids := h₂ }⟩

/-- The induced functor `(F.map f).toFunctor.core` on isomorphism cores agrees with factoring
`Core.inclusion (F.obj X) ⋙ (F.map f).toFunctor` through `Core (F.obj Y)` via
`CategoryTheory.Core.functorToCoreOfIsIso`. -/
lemma coreMap_eq_core (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) :
    Core.functorToCoreOfIsIso (Core.inclusion (F.obj X) ⋙ (F.map f).toFunctor)
      (fun _ _ g ↦ by have := g.iso.isIso_hom; dsimp; infer_instance) =
      (F.map f).toFunctor.core :=
  Core.functorToCoreOfIsIso_comp_inclusion_self (F.map f).toFunctor.core

/-- The maximal subgroupoid (core) pseudofunctor `corePseudofunctor F` of a contravariant
`Cat`-valued pseudofunctor `F`, assigning to each object `X` the isomorphism core `Core (F.obj X)`
and to each morphism `f` the induced core functor `(F.map f).toFunctor.core`, with unit and
composition natural isomorphisms inherited from `F`. -/
@[expose]
def corePseudofunctor (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) :
    LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'} :=
  LocallyDiscrete.mkCatPseudofunctor
    (obj := fun X ↦ Cat.of (Core (F.obj (.mk X))))
    (map := fun f ↦ (F.map f.toLoc).toFunctor.core)
    (mapId := fun X ↦
      (Cat.Hom.toNatIso (F.mapId (.mk X))).core ≪≫ Functor.coreId (F.obj (.mk X)))
    (mapComp := fun f g fg hfg ↦
      (Cat.Hom.toNatIso (F.mapComp' f.toLoc g.toLoc fg.toLoc (by rw [← hfg]; rfl))).core ≪≫
        Functor.coreComp (F.map f.toLoc).toFunctor (F.map g.toLoc).toFunctor)
    (fun f g h fg gh fgh hfg hgh hfgh _ x ↦ Core.hom_ext <| by
      simpa using F.mapComp'₀₂₃_hom_comp_mapComp'_hom_whiskerRight_app f.toLoc g.toLoc h.toLoc
        fg.toLoc gh.toLoc fgh.toLoc (by rw [← hfg]; rfl) (by rw [← hgh]; rfl)
        (by rw [← hfgh]; rfl) x.of)
    (fun f _ x ↦ Core.hom_ext <| by
      simp [F.mapComp'_id_comp_hom_app f.toLoc x.of, ← Functor.map_comp])
    (fun f _ x ↦ Core.hom_ext <| by simp [F.mapComp'_comp_id_hom_app f.toLoc x.of])

/-- Explicit construction formula for `corePseudofunctor`. -/
lemma corePseudofunctor_def (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) :
    corePseudofunctor F = LocallyDiscrete.mkCatPseudofunctor
      (obj := fun X ↦ Cat.of (Core (F.obj (.mk X))))
      (map := fun f ↦ (F.map f.toLoc).toFunctor.core)
      (mapId := fun X ↦
        (Cat.Hom.toNatIso (F.mapId (.mk X))).core ≪≫ Functor.coreId (F.obj (.mk X)))
      (mapComp := fun f g fg hfg ↦
        (Cat.Hom.toNatIso (F.mapComp' f.toLoc g.toLoc fg.toLoc (by rw [← hfg]; rfl))).core ≪≫
          Functor.coreComp (F.map f.toLoc).toFunctor (F.map g.toLoc).toFunctor)
      (fun f g h fg gh fgh hfg hgh hfgh _ x ↦ Core.hom_ext <| by
        simpa using F.mapComp'₀₂₃_hom_comp_mapComp'_hom_whiskerRight_app f.toLoc g.toLoc h.toLoc
          fg.toLoc gh.toLoc fgh.toLoc (by rw [← hfg]; rfl) (by rw [← hgh]; rfl)
          (by rw [← hfgh]; rfl) x.of)
      (fun f _ x ↦ Core.hom_ext <| by
        simp [F.mapComp'_id_comp_hom_app f.toLoc x.of, ← Functor.map_comp])
      (fun f _ x ↦ Core.hom_ext <| by simp [F.mapComp'_comp_id_hom_app f.toLoc x.of]) :=
  rfl

/-- Fiber category of `corePseudofunctor F` at `X`. -/
@[simp, grind =]
lemma corePseudofunctor_obj (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) (X : LocallyDiscrete Cᵒᵖ) :
    (corePseudofunctor F).obj X = Cat.of (Core (F.obj X)) := rfl

/-- Action of `corePseudofunctor F` on a morphism `f : X ⟶ Y`. -/
@[simp, grind =]
lemma corePseudofunctor_map (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) :
    (corePseudofunctor F).map f = (F.map f).toFunctor.core.toCatHom := rfl

/-- Component of the forward unit isomorphism `((corePseudofunctor F).mapId X).hom` at `x`. -/
@[simp]
lemma corePseudofunctor_mapId_hom_toNatTrans_app (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    (X : LocallyDiscrete Cᵒᵖ) (x : Core (F.obj X)) :
    ((corePseudofunctor F).mapId X).hom.toNatTrans.app x =
      .mk ((Cat.Hom.toNatIso (F.mapId X)).app x.of) := by
  change (((Cat.Hom.toNatIso (F.mapId (.mk X.as))).core ≪≫
    Functor.coreId (F.obj (.mk X.as))).hom.app x) = _
  exact Core.hom_ext (by simp)

/-- Component of the inverse unit isomorphism `((corePseudofunctor F).mapId X).inv` at `x`. -/
@[simp]
lemma corePseudofunctor_mapId_inv_toNatTrans_app (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    (X : LocallyDiscrete Cᵒᵖ) (x : Core (F.obj X)) :
    ((corePseudofunctor F).mapId X).inv.toNatTrans.app x =
      .mk ((Cat.Hom.toNatIso (F.mapId X)).symm.app x.of) := by
  change (((Cat.Hom.toNatIso (F.mapId (.mk X.as))).core ≪≫
    Functor.coreId (F.obj (.mk X.as))).inv.app x) = _
  exact Core.hom_ext (by simp)

/-- Component of the forward composition isomorphism `((corePseudofunctor F).mapComp f g).hom`
at `x`. -/
@[simp]
lemma corePseudofunctor_mapComp_hom_toNatTrans_app (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    {X Y Z : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Core (F.obj X)) :
    ((corePseudofunctor F).mapComp f g).hom.toNatTrans.app x =
      .mk ((Cat.Hom.toNatIso (F.mapComp f g)).app x.of) := by
  change (((Cat.Hom.toNatIso (F.mapComp' f.as.toLoc g.as.toLoc (f.as ≫ g.as).toLoc rfl)).core ≪≫
    Functor.coreComp (F.map f.as.toLoc).toFunctor (F.map g.as.toLoc).toFunctor).hom.app x) = _
  refine Core.hom_ext ?_
  have heq : F.mapComp' f.as.toLoc g.as.toLoc (f.as ≫ g.as).toLoc rfl = F.mapComp f g :=
    F.mapComp'_eq_mapComp f g
  rw [heq]
  exact Category.comp_id ((F.mapComp f g).hom.toNatTrans.app x.of)

/-- Component of the inverse composition isomorphism `((corePseudofunctor F).mapComp f g).inv`
at `x`. -/
@[simp]
lemma corePseudofunctor_mapComp_inv_toNatTrans_app (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    {X Y Z : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Core (F.obj X)) :
    ((corePseudofunctor F).mapComp f g).inv.toNatTrans.app x =
      .mk ((Cat.Hom.toNatIso (F.mapComp f g)).symm.app x.of) := by
  change (((Cat.Hom.toNatIso (F.mapComp' f.as.toLoc g.as.toLoc (f.as ≫ g.as).toLoc rfl)).core ≪≫
    Functor.coreComp (F.map f.as.toLoc).toFunctor (F.map g.as.toLoc).toFunctor).inv.app x) = _
  refine Core.hom_ext ?_
  have heq : F.mapComp' f.as.toLoc g.as.toLoc (f.as ≫ g.as).toLoc rfl = F.mapComp f g :=
    F.mapComp'_eq_mapComp f g
  rw [heq]
  exact Category.id_comp ((F.mapComp f g).inv.toNatTrans.app x.of)

private lemma corePseudofunctor_mapComp'_hom_app (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    {X Y Z : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg)
    (x : Core (F.obj X)) :
    ((corePseudofunctor F).mapComp' f g fg h).hom.toNatTrans.app x =
      .mk ((Cat.Hom.toNatIso (F.mapComp' f g fg h)).app x.of) := by
  subst h
  rw [(corePseudofunctor F).mapComp'_eq_mapComp, F.mapComp'_eq_mapComp,
    corePseudofunctor_mapComp_hom_toNatTrans_app]

private lemma corePseudofunctor_mapComp'_inv_app (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    {X Y Z : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg)
    (x : Core (F.obj X)) :
    ((corePseudofunctor F).mapComp' f g fg h).inv.toNatTrans.app x =
      .mk ((Cat.Hom.toNatIso (F.mapComp' f g fg h)).symm.app x.of) := by
  subst h
  rw [(corePseudofunctor F).mapComp'_eq_mapComp, F.mapComp'_eq_mapComp,
    corePseudofunctor_mapComp_inv_toNatTrans_app]

/-- The canonical strong transformation `corePseudofunctor F ⟶ F` whose component at `X` is the
faithful inclusion `Core.inclusion (F.obj X) : Core (F.obj X) ⥤ F.obj X`. -/
@[expose]
def coreInclusion (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) :
    StrongTrans (corePseudofunctor F) F where
  app X := Cat.Hom.ofFunctor (Core.inclusion (F.obj X))
  naturality f := Cat.Hom.isoMk (Functor.coreCompInclusionIso (F.map f).toFunctor)
  naturality_naturality η := by
    exact naturality_naturality_of_locallyDiscrete (corePseudofunctor F) F
      (fun X ↦ Cat.Hom.ofFunctor (Core.inclusion (F.obj X)))
      (fun f ↦ Cat.Hom.isoMk (Functor.coreCompInclusionIso (F.map f).toFunctor)) η
  naturality_id X := by
    have h (x : Core (F.obj X)) :
        𝟙 _ ≫ (F.mapId X).hom.toNatTrans.app x.of =
          (Core.inclusion (F.obj X)).map
            (((corePseudofunctor F).mapId X).hom.toNatTrans.app x) ≫
            𝟙 _ ≫ 𝟙 _ := by simp
    ext x; exact h x
  naturality_comp {a b c} f g := by
    have h (x : Core (F.obj a)) :
        𝟙 _ ≫ (F.mapComp f g).hom.toNatTrans.app x.of =
          (Core.inclusion (F.obj c)).map
            (((corePseudofunctor F).mapComp f g).hom.toNatTrans.app x) ≫
            (𝟙 _ : ((F.map f).toFunctor.core ⋙
              (F.map g).toFunctor.core ⋙ Core.inclusion (F.obj c)).obj x ⟶ _) ≫ 𝟙 _ ≫
            (𝟙 _ : (((F.map f).toFunctor.core ⋙ Core.inclusion (F.obj b)) ⋙
              (F.map g).toFunctor).obj x ⟶ _) ≫
            (F.map g).toFunctor.map (𝟙 ((F.map f).toFunctor.obj x.of)) ≫
            (𝟙 _ : (Core.inclusion (F.obj a) ⋙
              (F.map f).toFunctor ⋙ (F.map g).toFunctor).obj x ⟶ _) := by
      rw [Category.id_comp, corePseudofunctor_mapComp_hom_toNatTrans_app]
      have hid := (F.map g).toFunctor.map_id ((F.map f).toFunctor.obj x.of)
      refine (Category.comp_id ((F.mapComp f g).hom.toNatTrans.app x.of)).symm.trans ?_
      exact congrArg ((F.mapComp f g).hom.toNatTrans.app x.of ≫ ·)
        (((Category.id_comp _).trans (Category.id_comp _)).trans
          ((Category.id_comp _).trans ((Category.comp_id _).trans hid))).symm
    ext x; exact h x

/-- Explicit component formula for `coreInclusion`. -/
lemma coreInclusion_def (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) (X : LocallyDiscrete Cᵒᵖ) :
    ((coreInclusion F).app X).toFunctor = Core.inclusion (F.obj X) := rfl

/-- Component of `coreInclusion F` at `X` as a `Cat` morphism. -/
@[simp, grind =]
lemma coreInclusion_app (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) (X : LocallyDiscrete Cᵒᵖ) :
    (coreInclusion F).app X = Cat.Hom.ofFunctor (Core.inclusion (F.obj X)) := rfl

/-! ### 2. Topology monotonicity, bottom topology, isomorphism descent, and core permanence -/

/-- If `J₁ ≤ J₂` are Grothendieck topologies on `C` and `F` is a prestack for the finer topology
`J₂`, then `F` is a prestack for the coarser topology `J₁`. -/
lemma IsPrestack.of_le {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    {J₁ J₂ : GrothendieckTopology C} (hle : J₁ ≤ J₂) [F.IsPrestack J₂] :
    F.IsPrestack J₁ where
  isSheaf M N :=
    Presheaf.IsSheaf.of_le (fun Y _ hR ↦ hle Y.left hR) (IsPrestack.isSheaf J₂ M N)

/-- If `J₁ ≤ J₂` are Grothendieck topologies on `C` and `F` is a stack for the finer topology
`J₂`, then `F` is a stack for the coarser topology `J₁`. -/
lemma IsStack.of_le {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    {J₁ J₂ : GrothendieckTopology C} (hle : J₁ ≤ J₂) [F.IsStack J₂] :
    F.IsStack J₁ where
  toIsPrestack := IsPrestack.of_le hle
  essSurj_of_sieve {S} R hR := IsStack.essSurj_of_sieve F R (hle S hR)

/-- If `J₁ ≤ J₂` are Grothendieck topologies on `C` and `F` is a prestack in groupoids for `J₂`,
then `F` is a prestack in groupoids for `J₁`. -/
lemma IsPrestackInGroupoids.of_le {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    {J₁ J₂ : GrothendieckTopology C} (hle : J₁ ≤ J₂) [IsPrestackInGroupoids F J₂] :
    IsPrestackInGroupoids F J₁ where
  toIsPrestack := IsPrestack.of_le hle
  toIsInGroupoids := inferInstance

/-- If `J₁ ≤ J₂` are Grothendieck topologies on `C` and `F` is a stack in groupoids for `J₂`,
then `F` is a stack in groupoids for `J₁`. -/
lemma IsStackInGroupoids.of_le {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    {J₁ J₂ : GrothendieckTopology C} (hle : J₁ ≤ J₂) [IsStackInGroupoids F J₂] :
    IsStackInGroupoids F J₁ where
  toIsStack := IsStack.of_le hle
  toIsInGroupoids := inferInstance

/-- Every contravariant `Cat`-valued pseudofunctor on `C` is a prestack for the bottom (trivial)
Grothendieck topology `⊥`. -/
scoped instance instIsPrestackBot (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) :
    F.IsPrestack (⊥ : GrothendieckTopology C) where
  isSheaf {S} M N := by
    have hbot : (⊥ : GrothendieckTopology C).over S = ⊥ := by
      ext Y R; simp [GrothendieckTopology.mem_over_iff, GrothendieckTopology.bot_covering]
    rw [hbot]
    exact Presheaf.isSheaf_bot (F.presheafHom M N)

/-- Every contravariant `Cat`-valued pseudofunctor on `C` is a stack for the bottom (trivial)
Grothendieck topology `⊥`. -/
scoped instance instIsStackBot (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) :
    F.IsStack (⊥ : GrothendieckTopology C) where
  essSurj_of_sieve {S} R hR := by
    rw [GrothendieckTopology.bot_covering] at hR
    subst hR
    have htop : Sieve.ofArrows (fun (_ : Unit) ↦ S) (fun _ ↦ 𝟙 S) = ⊤ := by
      ext Y g; simp only [Sieve.top_apply, iff_true]; exact ⟨S, g, 𝟙 S, ⟨()⟩, Category.comp_id g⟩
    have hsieve : Sieve.ofArrows (fun (_ : Unit) ↦ S) (fun _ ↦ 𝟙 S) =
        Sieve.ofArrows _ (fun (f : (⊤ : Sieve S).arrows.category) ↦ f.obj.hom) := by
      rw [Sieve.ofArrows_category', Sieve.generate_sieve, htop]
    have hff := F.fullyFaithfulToDescentData (J := (⊥ : GrothendieckTopology C))
      (fun (_ : Unit) ↦ 𝟙 S) (by rw [GrothendieckTopology.bot_covering, htop])
    have := hff.full; have := hff.faithful
    have hess : (F.toDescentData (fun (_ : Unit) ↦ 𝟙 S)).EssSurj :=
      { mem_essImage D := ⟨D.obj (), ⟨DescentData.isoMk
          (fun (_ : Unit) ↦
            ({ hom := (F.mapId (.mk (op S))).hom.toNatTrans.app (D.obj ())
               inv := (F.mapId (.mk (op S))).inv.toNatTrans.app (D.obj ())
               hom_inv_id := Cat.Hom.hom_inv_id_toNatTrans_app (F.mapId (.mk (op S))) (D.obj ())
               inv_hom_id := Cat.Hom.inv_hom_id_toNatTrans_app (F.mapId (.mk (op S))) (D.obj ()) } :
              ((F.toDescentData (fun (_ : Unit) ↦ 𝟙 S)).obj (D.obj ())).obj _ ≅ _))
          (fun _ q ⟨⟩ ⟨⟩ f₁ f₂ hf₁ hf₂ ↦ by
            cases (Category.comp_id f₁).symm.trans hf₁
            cases (Category.comp_id f₂).symm.trans hf₂
            rw [D.hom_self (i := ()) q q hf₁,
              ((F.toDescentData (fun (_ : Unit) ↦ 𝟙 S)).obj (D.obj ())).hom_self (i := ()) q q hf₁,
              Category.comp_id, Category.id_comp])⟩⟩ }
    have hequiv : (F.toDescentData (fun (_ : Unit) ↦ 𝟙 S)).IsEquivalence := {}
    rw [DescentData.isEquivalence_toDescentData_iff_of_sieve_eq F _ _ hsieve] at hequiv
    infer_instance

/-- Every groupoid-valued pseudofunctor is a stack in groupoids for the bottom topology `⊥`. -/
instance instIsStackInGroupoidsBot (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) [IsInGroupoids F] :
    IsStackInGroupoids F (⊥ : GrothendieckTopology C) where
  toIsStack := inferInstance
  toIsInGroupoids := inferInstance

/-- If `F` is valued in groupoids, then the descent category `F.DescentData f` for any family of
morphisms `f : ∀ i, X i ⟶ S` is a groupoid. -/
scoped instance instIsGroupoidDescentData (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    [IsInGroupoids F] {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S) :
    IsGroupoid (F.DescentData f) where
  all_isIso φ := (DescentData.isoMk (fun i ↦ asIso (φ.hom i))
    (fun _ q _ _ f₁ f₂ hf₁ hf₂ ↦ φ.comm q f₁ f₂ hf₁ hf₂)).isIso_hom

/-- **Descent of isomorphisms for prestacks.** If `F` is a prestack for `J` and `{f_i : X_i ⟶ S}`
generates a `J`-covering sieve on `S`, then a morphism `φ : M ⟶ N` in `F.obj (.mk (op S))` is an
isomorphism if and only if each pullback `(F.map (f i).op.toLoc).toFunctor.map φ` is an
isomorphism in `F.obj (.mk (op (X i)))`. -/
theorem isIso_iff_of_sieve_mem (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    {J : GrothendieckTopology C} [F.IsPrestack J]
    {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S) (hf : Sieve.ofArrows X f ∈ J S)
    {M N : F.obj (.mk (op S))} (φ : M ⟶ N) :
    IsIso φ ↔ ∀ i, IsIso ((F.map (f i).op.toLoc).toFunctor.map φ) := by
  refine ⟨fun _ i ↦ inferInstance, fun hφ ↦ ?_⟩
  have hff := F.fullyFaithfulToDescentData f hf
  have := hff.full; have := hff.faithful
  have : IsIso ((F.toDescentData f).map φ) :=
    (DescentData.isoMk (fun i ↦ @asIso _ _ _ _ _ (hφ i)) fun _ q _ _ f₁ f₂ hf₁ hf₂ ↦
      ((F.toDescentData f).map φ).comm q f₁ f₂ hf₁ hf₂).isIso_hom
  exact isIso_of_reflects_iso φ (F.toDescentData f)

/-- The core pseudofunctor `corePseudofunctor F` is always valued in groupoids. -/
noncomputable instance instIsInGroupoidsCorePseudofunctor
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) : IsInGroupoids (corePseudofunctor F) where
  isGroupoid X := by change IsGroupoid (Core (F.obj X)); infer_instance

private lemma corePullHom_iso_hom (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    ⦃X₁ X₂ : C⦄ ⦃M₁ : Core (F.obj (.mk (op X₁)))⦄ ⦃M₂ : Core (F.obj (.mk (op X₂)))⦄
    ⦃Y : C⦄ ⦃f₁ : Y ⟶ X₁⦄ ⦃f₂ : Y ⟶ X₂⦄
    (φ : ((corePseudofunctor F).map f₁.op.toLoc).toFunctor.obj M₁ ⟶
      ((corePseudofunctor F).map f₂.op.toLoc).toFunctor.obj M₂)
    ⦃Y' : C⦄ (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂)
    (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    (LocallyDiscreteOpToCat.pullHom
      (F := corePseudofunctor F) φ g gf₁ gf₂ hgf₁ hgf₂).iso.hom =
      LocallyDiscreteOpToCat.pullHom (F := F) φ.iso.hom g gf₁ gf₂ hgf₁ hgf₂ := by
  have h₁ := corePseudofunctor_mapComp'_hom_app F f₁.op.toLoc g.op.toLoc gf₁.op.toLoc
    (by rw [← hgf₁]; rfl) M₁
  have h₂ := corePseudofunctor_mapComp'_inv_app F f₂.op.toLoc g.op.toLoc gf₂.op.toLoc
    (by rw [← hgf₂]; rfl) M₂
  change (((corePseudofunctor F).mapComp'
      f₁.op.toLoc g.op.toLoc gf₁.op.toLoc _).hom.toNatTrans.app M₁
    ≫ ((corePseudofunctor F).map g.op.toLoc).toFunctor.map φ ≫
    ((corePseudofunctor F).mapComp' f₂.op.toLoc g.op.toLoc
      gf₂.op.toLoc _).inv.toNatTrans.app M₂).iso.hom = _
  rw [h₁, h₂]; rfl

private def coreDescentDataFunctor (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S) :
    (corePseudofunctor F).DescentData f ⥤ F.DescentData f where
  obj D :=
    { obj i := (D.obj i).of
      hom _ q _ _ f₁ f₂ hf₁ hf₂ := (D.hom q f₁ f₂ hf₁ hf₂).iso.hom
      pullHom_hom _ _ g q q' hq _ _ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ :=
        (corePullHom_iso_hom F (D.hom q f₁ f₂ hf₁ hf₂) g gf₁ gf₂ hgf₁ hgf₂).symm.trans
          (congrArg (·.iso.hom) (D.pullHom_hom g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂))
      hom_self _ q _ g hg := congrArg (·.iso.hom) (D.hom_self q g hg)
      hom_comp _ q _ _ _ f₁ f₂ f₃ hf₁ hf₂ hf₃ :=
        congrArg (·.iso.hom) (D.hom_comp q f₁ f₂ f₃ hf₁ hf₂ hf₃) }
  map φ :=
    { hom i := (φ.hom i).iso.hom
      comm _ q _ _ f₁ f₂ hf₁ hf₂ := congrArg (·.iso.hom) (φ.comm q f₁ f₂ hf₁ hf₂) }

private lemma coreToDescentData_hom_iso_hom (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S) (M : Core (F.obj (.mk (op S))))
    {Y : C} (q : Y ⟶ S) {i₁ i₂ : ι} (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) :
    ((((corePseudofunctor F).toDescentData f).obj M).hom q f₁ f₂ hf₁ hf₂).iso.hom =
      ((F.toDescentData f).obj M.of).hom q f₁ f₂ hf₁ hf₂ := by
  have h₁ := corePseudofunctor_mapComp'_inv_app F (f i₁).op.toLoc f₁.op.toLoc q.op.toLoc
    (by rw [← hf₁]; rfl) M
  have h₂ := corePseudofunctor_mapComp'_hom_app F (f i₂).op.toLoc f₂.op.toLoc q.op.toLoc
    (by rw [← hf₂]; rfl) M
  change ((((corePseudofunctor F).mapComp' (f i₁).op.toLoc f₁.op.toLoc
      q.op.toLoc _).inv.toNatTrans.app M) ≫
    (((corePseudofunctor F).mapComp' (f i₂).op.toLoc f₂.op.toLoc
      q.op.toLoc _).hom.toNatTrans.app M)).iso.hom = _
  rw [h₁, h₂]; rfl

/-- If `F` is a prestack for `J`, then its core pseudofunctor `corePseudofunctor F` is a prestack
for `J`. -/
instance instIsPrestackCorePseudofunctor (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    (J : GrothendieckTopology C) [F.IsPrestack J] : (corePseudofunctor F).IsPrestack J :=
  IsPrestack.of_isPrestackFor fun S R hR ↦ by
    have hff := F.fullyFaithfulToDescentData (fun (g : R.arrows.category) ↦ g.obj.hom)
      (by simpa [Sieve.ofArrows_category'] using hR)
    refine ⟨⟨?_, ?_, ?_⟩⟩
    · intro (M : Core (F.obj (.mk (op S)))) (N : Core (F.obj (.mk (op S)))) φ
      exact .mk (hff.preimageIso (DescentData.isoMk
        (D₁ := (F.toDescentData (fun (g : R.arrows.category) ↦ g.obj.hom)).obj M.of)
        (D₂ := (F.toDescentData (fun (g : R.arrows.category) ↦ g.obj.hom)).obj N.of)
        (fun i ↦ (φ.hom i).iso) fun _ q i₁ i₂ f₁ f₂ hf₁ hf₂ ↦ by
          have hc := congrArg (·.iso.hom) (φ.comm q f₁ f₂ hf₁ hf₂)
          have hN := coreToDescentData_hom_iso_hom F _ N q f₁ f₂ hf₁ hf₂
          have hM := coreToDescentData_hom_iso_hom F _ M q f₁ f₂ hf₁ hf₂
          exact (congrArg ((F.map f₁.op.toLoc).toFunctor.map (φ.hom i₁).iso.hom ≫ ·) hN.symm).trans
            (hc.trans (congrArg (· ≫ (F.map f₂.op.toLoc).toFunctor.map (φ.hom i₂).iso.hom) hM))))
    · intro (M : Core (F.obj (.mk (op S)))) (N : Core (F.obj (.mk (op S)))) φ
      exact DescentData.hom_ext fun i ↦ Core.hom_ext
        (congrArg (fun m ↦ m.hom i) (hff.map_preimage (X := M.of) (Y := N.of) _))
    · intro (M : Core (F.obj (.mk (op S)))) (N : Core (F.obj (.mk (op S)))) ψ
      exact Core.hom_ext (hff.map_injective (DescentData.hom_ext fun i ↦
        congrArg (fun m ↦ m.hom i) (hff.map_preimage (X := M.of) (Y := N.of)
          ((F.toDescentData (fun (g : R.arrows.category) ↦ g.obj.hom)).map ψ.iso.hom))))

/-- If `F` is a prestack for `J`, then `corePseudofunctor F` is a prestack in groupoids for
`J`. -/
noncomputable instance instIsPrestackInGroupoidsCorePseudofunctor
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) (J : GrothendieckTopology C) [F.IsPrestack J] :
    IsPrestackInGroupoids (corePseudofunctor F) J where
  toIsPrestack := inferInstance
  toIsInGroupoids := inferInstance

/-- If `F` is a stack for `J`, then its core pseudofunctor `corePseudofunctor F` is a stack
for `J`. -/
instance instIsStackCorePseudofunctor (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    (J : GrothendieckTopology C) [F.IsStack J] : (corePseudofunctor F).IsStack J where
  essSurj_of_sieve {S} R hR :=
    { mem_essImage D := by
        let D' := (coreDescentDataFunctor F (fun (g : R.arrows.category) ↦ g.obj.hom)).obj D
        have := IsStack.essSurj_of_sieve F R hR
        let M := (F.toDescentData (fun (g : R.arrows.category) ↦ g.obj.hom)).objPreimage D'
        let e := (F.toDescentData (fun (g : R.arrows.category) ↦ g.obj.hom)).objObjPreimageIso D'
        refine ⟨.mk M, ⟨DescentData.isoMk
          (fun idx ↦ Core.isoMk
            { hom := e.hom.hom idx
              inv := e.inv.hom idx
              hom_inv_id := congrArg (fun m ↦ m.hom idx) e.hom_inv_id
              inv_hom_id := congrArg (fun m ↦ m.hom idx) e.inv_hom_id })
          fun _ q _ i₂ f₁ f₂ hf₁ hf₂ ↦ Core.hom_ext <|
            (e.hom.comm q f₁ f₂ hf₁ hf₂).trans (congrArg
              (· ≫ (F.map f₂.op.toLoc).toFunctor.map (e.hom.hom i₂))
              (coreToDescentData_hom_iso_hom F _ (.mk M) q f₁ f₂ hf₁ hf₂).symm)⟩⟩ }

/-- If `F` is a stack for `J`, then `corePseudofunctor F` is a stack in groupoids for `J`. -/
noncomputable instance instIsStackInGroupoidsCorePseudofunctor
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) (J : GrothendieckTopology C) [F.IsStack J] :
    IsStackInGroupoids (corePseudofunctor F) J where
  toIsStack := inferInstance
  toIsInGroupoids := inferInstance

/-- A pseudofunctor `F` is valued in groupoids if and only if for every object `X`, the fiber
inclusion functor `((coreInclusion F).app X).toFunctor` is full. -/
theorem isInGroupoids_iff_forall_full_coreInclusion (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) :
    IsInGroupoids F ↔ ∀ X, ((coreInclusion F).app X).toFunctor.Full := by
  rw [isInGroupoids_iff]
  refine forall_congr' fun X ↦ ⟨fun h ↦ ⟨fun φ ↦ ⟨.mk (@asIso _ _ _ _ φ (h.all_isIso φ)), rfl⟩⟩,
    fun h ↦ ⟨fun {M N} φ ↦ ?_⟩⟩
  obtain ⟨ψ, rfl⟩ := h.map_surjective (X := .mk M) (Y := .mk N) φ
  exact ψ.iso.isIso_hom

/-- A pseudofunctor `F` is valued in groupoids if and only if for every object `X`, the fiber
inclusion functor `((coreInclusion F).app X).toFunctor` is an equivalence of categories. -/
theorem isInGroupoids_iff_forall_isEquivalence_coreInclusion
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) :
    IsInGroupoids F ↔ ∀ X, ((coreInclusion F).app X).toFunctor.IsEquivalence := by
  rw [isInGroupoids_iff_forall_full_coreInclusion]
  refine forall_congr' fun X ↦ ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  change (Core.inclusion (F.obj X)).Full at h
  change (Core.inclusion (F.obj X)).IsEquivalence
  have : (Core.inclusion (F.obj X)).EssSurj := ⟨fun M ↦ ⟨.mk M, ⟨Iso.refl M⟩⟩⟩
  exact {}

/-! ### 3. Pullback-stable and `J`-local object properties -/

namespace ObjectProperty

/-- An object property `P : F.ObjectProperty` on a contravariant `Cat`-valued pseudofunctor `F` is
`J`-local for a Grothendieck topology `J` on `C` if it is closed under pullback functors and fiber
isomorphisms, and descends along `J`-covering sieves: whenever all pullbacks of `M` along arrows in
a covering sieve `R ∈ J S` satisfy `P`, `M` itself satisfies `P`. -/
class IsLocal {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} (P : F.ObjectProperty)
    (J : GrothendieckTopology C) : Prop where
  /-- `P` is stable under pullback functors. -/
  toIsClosedUnderMapObj : P.IsClosedUnderMapObj
  /-- `P` is closed under fiber isomorphisms. -/
  toIsClosedUnderIsomorphisms : P.IsClosedUnderIsomorphisms
  /-- Membership in `P` descends along `J`-covering sieves. -/
  of_covering_sieve {S : C} {M : F.obj (.mk (op S))} (R : Sieve S) (hR : R ∈ J S)
    (hM : ∀ ⦃T : C⦄ (f : T ⟶ S), R f →
      P.prop (.mk (op T)) ((F.map f.op.toLoc).toFunctor.obj M)) : P.prop (.mk (op S)) M

attribute [scoped instance] IsLocal.toIsClosedUnderMapObj IsLocal.toIsClosedUnderIsomorphisms

/-- Unfolding characterization of a `J`-local object property `P` on `F`. -/
@[grind =]
lemma isLocal_iff {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} (P : F.ObjectProperty)
    (J : GrothendieckTopology C) :
    IsLocal P J ↔ P.IsClosedUnderMapObj ∧ P.IsClosedUnderIsomorphisms ∧
      ∀ ⦃S : C⦄ ⦃M : F.obj (.mk (op S))⦄ (R : Sieve S), R ∈ J S →
        (∀ ⦃T : C⦄ (f : T ⟶ S), R f →
          P.prop (.mk (op T)) ((F.map f.op.toLoc).toFunctor.obj M)) →
        P.prop (.mk (op S)) M :=
  ⟨fun h ↦ ⟨h.toIsClosedUnderMapObj, h.toIsClosedUnderIsomorphisms,
      fun _ _ R hR hM ↦ h.of_covering_sieve R hR hM⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦
      { toIsClosedUnderMapObj := h₁
        toIsClosedUnderIsomorphisms := h₂
        of_covering_sieve := fun R hR hM ↦ h₃ R hR hM }⟩

/-- If `P` is `J`-local and `{f_i : X_i ⟶ S}` generates a `J`-covering sieve on `S`, then an object
`M` over `S` satisfies `P` whenever every pullback `(F.map (f i).op.toLoc).toFunctor.obj M`
satisfies `P`. -/
lemma IsLocal.of_covering_ofArrows {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    (P : F.ObjectProperty) (J : GrothendieckTopology C) [IsLocal P J]
    {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S) (hf : Sieve.ofArrows X f ∈ J S)
    {M : F.obj (.mk (op S))}
    (hM : ∀ i, P.prop (.mk (op (X i))) ((F.map (f i).op.toLoc).toFunctor.obj M)) :
    P.prop (.mk (op S)) M := by
  refine IsLocal.of_covering_sieve (J := J) (Sieve.ofArrows X f) hf ?_
  rintro T _ ⟨_, p, _, ⟨i⟩, rfl⟩
  exact (P.prop (.mk (op T))).prop_of_iso
    ((Cat.Hom.toNatIso (F.mapComp' (f i).op.toLoc p.op.toLoc (p ≫ f i).op.toLoc rfl)).symm.app M)
    (P.map_obj (hM i) p.op.toLoc)

/-- If `F` is valued in groupoids, then any pullback-stable full sub-pseudofunctor
`P.fullsubcategory` is valued in groupoids. -/
instance instIsInGroupoidsFullsubcategory {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F : B ⥤ᵖ Cat.{v', u'}} (P : F.ObjectProperty) [P.IsClosedUnderMapObj] [IsInGroupoids F] :
    IsInGroupoids P.fullsubcategory where
  isGroupoid X :=
    { all_isIso {M N} φ := by
        let φF : (M : P.Obj X).obj ⟶ (N : P.Obj X).obj := φ.hom
        exact (CategoryTheory.ObjectProperty.isIso_hom_iff (P := P.prop X) φ).mp
          (inferInstanceAs (IsIso φF)) }

private def fullsubcategoryDescentDataFunctor {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    (P : F.ObjectProperty) [P.IsClosedUnderMapObj]
    {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S) :
    P.fullsubcategory.DescentData f ⥤ F.DescentData f where
  obj D :=
    { obj i := (D.obj i).obj
      hom _ q _ _ f₁ f₂ hf₁ hf₂ := (D.hom q f₁ f₂ hf₁ hf₂).hom
      pullHom_hom _ _ g q q' hq _ _ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ :=
        congrArg InducedCategory.Hom.hom
          (D.pullHom_hom g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂)
      hom_self _ q _ g hg := congrArg InducedCategory.Hom.hom (D.hom_self q g hg)
      hom_comp _ q _ _ _ f₁ f₂ f₃ hf₁ hf₂ hf₃ :=
        congrArg InducedCategory.Hom.hom (D.hom_comp q f₁ f₂ f₃ hf₁ hf₂ hf₃) }
  map φ :=
    { hom i := (φ.hom i).hom
      comm _ q _ _ f₁ f₂ hf₁ hf₂ := congrArg InducedCategory.Hom.hom (φ.comm q f₁ f₂ hf₁ hf₂) }

/-- **Prestack permanence for full sub-pseudofunctors.** If `F` is a prestack for `J` and `P` is a
pullback-stable object property on `F` (with no locality or isomorphism-closure assumption), then
the full sub-pseudofunctor `P.fullsubcategory` is a prestack for `J`. -/
scoped instance instIsPrestackFullsubcategory {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    (P : F.ObjectProperty) [P.IsClosedUnderMapObj] (J : GrothendieckTopology C) [F.IsPrestack J] :
    P.fullsubcategory.IsPrestack J where
  isSheaf {_} M N := by
    let e : P.fullsubcategory.presheafHom M N ≅ F.presheafHom M.obj N.obj :=
      NatIso.ofComponents (fun _ ↦ Equiv.toIso
        ⟨fun φ ↦ φ.hom, fun ψ ↦ CategoryTheory.ObjectProperty.homMk ψ,
          fun _ ↦ rfl, fun _ ↦ rfl⟩) fun _ ↦ rfl
    exact (Presheaf.isSheaf_of_iso_iff e).2 (IsPrestack.isSheaf J M.obj N.obj)

/-- If `F` is a prestack in groupoids for `J` and `P` is pullback-stable, then
`P.fullsubcategory` is a prestack in groupoids for `J`. -/
instance instIsPrestackInGroupoidsFullsubcategory {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    (P : F.ObjectProperty) [P.IsClosedUnderMapObj] (J : GrothendieckTopology C)
    [IsPrestackInGroupoids F J] : IsPrestackInGroupoids P.fullsubcategory J where
  toIsPrestack := inferInstance
  toIsInGroupoids := inferInstance

/-- **Stack permanence for `J`-local full sub-pseudofunctors.** If `F` is a stack for `J` and `P`
is a `J`-local object property on `F`, then the full sub-pseudofunctor `P.fullsubcategory` is a
stack for `J`. -/
scoped instance instIsStackFullsubcategory {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    (P : F.ObjectProperty) (J : GrothendieckTopology C) [IsLocal P J] [F.IsStack J] :
    P.fullsubcategory.IsStack J where
  essSurj_of_sieve {S} R hR :=
    { mem_essImage D := by
        let D' := (fullsubcategoryDescentDataFunctor P
          (fun (g : R.arrows.category) ↦ g.obj.hom)).obj D
        have := IsStack.essSurj_of_sieve F R hR
        let M : F.obj (.mk (op S)) :=
          (F.toDescentData (fun (g : R.arrows.category) ↦ g.obj.hom)).objPreimage D'
        let e := (F.toDescentData (fun (g : R.arrows.category) ↦ g.obj.hom)).objObjPreimageIso D'
        have hM : P.prop (.mk (op S)) M :=
          IsLocal.of_covering_sieve (J := J) R hR fun T g hg ↦
            let idx : R.arrows.category := R.arrows.categoryMk g hg
            (P.prop (.mk (op T))).prop_of_iso
              ({ hom := e.inv.hom idx
                 inv := e.hom.hom idx
                 hom_inv_id := congrArg (fun m ↦ m.hom idx) e.inv_hom_id
                 inv_hom_id := congrArg (fun m ↦ m.hom idx) e.hom_inv_id } :
                (D.obj idx).obj ≅ (F.map g.op.toLoc).toFunctor.obj M) (D.obj idx).property
        refine ⟨(⟨M, hM⟩ : P.Obj (.mk (op S))), ⟨DescentData.isoMk
          (fun idx ↦
            { hom := CategoryTheory.ObjectProperty.homMk (e.hom.hom idx)
              inv := CategoryTheory.ObjectProperty.homMk (e.inv.hom idx)
              hom_inv_id := InducedCategory.hom_ext (congrArg (fun m ↦ m.hom idx) e.hom_inv_id)
              inv_hom_id := InducedCategory.hom_ext (congrArg (fun m ↦ m.hom idx) e.inv_hom_id) })
          fun _ q _ _ f₁ f₂ hf₁ hf₂ ↦ InducedCategory.hom_ext (e.hom.comm q f₁ f₂ hf₁ hf₂)⟩⟩ }

/-- If `F` is a stack in groupoids for `J` and `P` is `J`-local, then `P.fullsubcategory` is a
stack in groupoids for `J`. -/
instance instIsStackInGroupoidsFullsubcategory {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    (P : F.ObjectProperty) (J : GrothendieckTopology C) [IsLocal P J] [IsStackInGroupoids F J] :
    IsStackInGroupoids P.fullsubcategory J where
  toIsStack := inferInstance
  toIsInGroupoids := inferInstance

/-- **Converse of stack permanence.** If `F` is a stack for `J` and `P` is a pullback-stable,
isomorphism-closed object property on `F` whose full sub-pseudofunctor `P.fullsubcategory` is also
a stack for `J`, then `P` is `J`-local. -/
theorem isLocal_of_isStack_fullsubcategory {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    (P : F.ObjectProperty) (J : GrothendieckTopology C)
    [P.IsClosedUnderMapObj] [P.IsClosedUnderIsomorphisms]
    [IsStack F J] [IsStack P.fullsubcategory J] : IsLocal P J where
  toIsClosedUnderMapObj := inferInstance
  toIsClosedUnderIsomorphisms := inferInstance
  of_covering_sieve {S M} R hR hM := by
    let canM := (F.toDescentData (fun (g : R.arrows.category) ↦ g.obj.hom)).obj M
    let D : P.fullsubcategory.DescentData (fun (g : R.arrows.category) ↦ g.obj.hom) :=
      { obj idx := ⟨(F.map idx.obj.hom.op.toLoc).toFunctor.obj M, hM idx.obj.hom idx.property⟩
        hom _ q _ _ f₁ f₂ hf₁ hf₂ :=
          CategoryTheory.ObjectProperty.homMk (canM.hom q f₁ f₂ hf₁ hf₂)
        pullHom_hom _ _ g q q' hq _ _ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ :=
          InducedCategory.hom_ext (canM.pullHom_hom g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂)
        hom_self _ q _ g hg := InducedCategory.hom_ext (canM.hom_self q g hg)
        hom_comp _ q _ _ _ f₁ f₂ f₃ hf₁ hf₂ hf₃ :=
          InducedCategory.hom_ext (canM.hom_comp q f₁ f₂ f₃ hf₁ hf₂ hf₃) }
    have := IsStack.essSurj_of_sieve P.fullsubcategory R hR
    let N := (P.fullsubcategory.toDescentData
      (fun (g : R.arrows.category) ↦ g.obj.hom)).objPreimage D
    let e := (P.fullsubcategory.toDescentData
      (fun (g : R.arrows.category) ↦ g.obj.hom)).objObjPreimageIso D
    have hff := F.fullyFaithfulToDescentData
      (fun (g : R.arrows.category) ↦ g.obj.hom) (by simpa [Sieve.ofArrows_category'] using hR)
    exact (P.prop (.mk (op S))).prop_of_iso
      (hff.preimageIso ((fullsubcategoryDescentDataFunctor P _).mapIso e)) N.property

/-- When `F` is a stack for `J`, a pullback-stable and isomorphism-closed object property `P` on `F`
is `J`-local if and only if `P.fullsubcategory` is a stack for `J`. -/
theorem isLocal_iff_isStack_fullsubcategory {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    (P : F.ObjectProperty) (J : GrothendieckTopology C)
    [P.IsClosedUnderMapObj] [P.IsClosedUnderIsomorphisms] [F.IsStack J] :
    IsLocal P J ↔ P.fullsubcategory.IsStack J :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ isLocal_of_isStack_fullsubcategory P J⟩

/-- **Precoverage criterion for locality.** Suppose `C` has pullbacks and `K` is a precoverage on
`C` containing isomorphisms and stable under base change and composition. A pullback-stable,
isomorphism-closed object property `P` on `F` is `K.toGrothendieck`-local if and only if membership
in `P` descends along covering presieves in `K`. -/
theorem isLocal_toGrothendieck_iff [HasPullbacks C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} (P : F.ObjectProperty)
    [P.IsClosedUnderMapObj] [P.IsClosedUnderIsomorphisms]
    (K : Precoverage C) [K.HasIsos] [K.IsStableUnderBaseChange] [K.IsStableUnderComposition] :
    IsLocal P K.toGrothendieck ↔
      ∀ ⦃S : C⦄ ⦃M : F.obj (.mk (op S))⦄ (R : Presieve S), R ∈ K.coverings S →
        (∀ ⦃T : C⦄ (f : T ⟶ S), R f →
          P.prop (.mk (op T)) ((F.map f.op.toLoc).toFunctor.obj M)) →
        P.prop (.mk (op S)) M := by
  refine ⟨fun _ _ M R hR hM ↦ ?_,
    fun h ↦ ⟨inferInstance, inferInstance, fun R hR hM ↦ ?_⟩⟩
  · refine IsLocal.of_covering_sieve (J := K.toGrothendieck) (Sieve.generate R)
      (Precoverage.generate_mem_toGrothendieck hR) ?_
    rintro T _ ⟨_, p, q, hq, rfl⟩
    exact (P.prop (.mk (op T))).prop_of_iso
      ((Cat.Hom.toNatIso (F.mapComp' q.op.toLoc p.op.toLoc (p ≫ q).op.toLoc rfl)).symm.app M)
      (P.map_obj (hM q hq) p.op.toLoc)
  · rw [← K.toGrothendieck_toPretopology_eq_toGrothendieck] at hR
    obtain ⟨R₀, hR₀, hle⟩ := hR
    exact h R₀ hR₀ (fun T f hf ↦ hM f (hle T f hf))

end ObjectProperty

end SiteGroupoids

/-! ### 4. Non-vacuity and separation witnesses -/

section Witnesses

/-- Constant contravariant pseudofunctor on `Bool` (viewed as the two-element preorder category
`false ≤ true`) with fiber category `Cat.of Bool`. -/
@[expose]
def constBoolCatPseudofunctor : LocallyDiscrete Boolᵒᵖ ⥤ᵖ Cat.{0, 0} :=
  ((Functor.const Boolᵒᵖ).obj (Cat.of Bool)).toPseudofunctor'

/-- Explicit formula for `constBoolCatPseudofunctor`. -/
lemma constBoolCatPseudofunctor_def :
    constBoolCatPseudofunctor = ((Functor.const Boolᵒᵖ).obj (Cat.of Bool)).toPseudofunctor' := rfl

/-- Fiber category of `constBoolCatPseudofunctor` at `X`. -/
@[simp, grind =]
lemma constBoolCatPseudofunctor_obj (X : LocallyDiscrete Boolᵒᵖ) :
    constBoolCatPseudofunctor.obj X = Cat.of Bool := rfl

/-- Every fiber of `constBoolCatPseudofunctor` is nontrivial (`false ≠ true`). -/
scoped instance instNontrivialConstBoolCatPseudofunctorObj (X : LocallyDiscrete Boolᵒᵖ) :
    Nontrivial (constBoolCatPseudofunctor.obj X) :=
  inferInstanceAs (Nontrivial Bool)

/-- Every fiber of `corePseudofunctor constBoolCatPseudofunctor` is nontrivial, with two
non-isomorphic objects `.mk false` and `.mk true`. -/
scoped instance instNontrivialCoreConstBoolCatPseudofunctorObj (X : LocallyDiscrete Boolᵒᵖ) :
    Nontrivial ((corePseudofunctor constBoolCatPseudofunctor).obj X) :=
  ⟨.mk false, .mk true, fun h ↦ Bool.false_ne_true (congrArg Core.of h)⟩

/-- Negative witness for `IsInGroupoids`: `constBoolCatPseudofunctor` is a stack for `⊥` with
nontrivial fibers, yet is not valued in groupoids because the arrow `false ⟶ true` in `Bool` is not
invertible. -/
theorem not_isInGroupoids_constBoolCatPseudofunctor :
    ¬ IsInGroupoids constBoolCatPseudofunctor := by
  intro h
  have hGrp : IsGroupoid (constBoolCatPseudofunctor.obj (.mk (op false))) := h.isGroupoid _
  change IsGroupoid Bool at hGrp
  let f : (false : Bool) ⟶ true := homOfLE (Bool.false_le true)
  have : IsIso f := hGrp.all_isIso f
  exact Bool.false_ne_true (le_antisymm (Bool.false_le true) (leOfHom (inv f)))

/-- Positive and negative witnesses for `IsInGroupoids` and `IsStackInGroupoids` on nontrivial
fibers. -/
theorem exists_nontrivial_isInGroupoids_and_not_isInGroupoids :
    (∃ F : LocallyDiscrete Boolᵒᵖ ⥤ᵖ Cat.{0, 0},
      (∀ X, Nontrivial (F.obj X)) ∧ IsStackInGroupoids F ⊥) ∧
    (∃ F : LocallyDiscrete Boolᵒᵖ ⥤ᵖ Cat.{0, 0},
      (∀ X, Nontrivial (F.obj X)) ∧ F.IsStack ⊥ ∧ ¬ IsInGroupoids F) :=
  ⟨⟨corePseudofunctor constBoolCatPseudofunctor,
      instNontrivialCoreConstBoolCatPseudofunctorObj, inferInstance⟩,
   ⟨constBoolCatPseudofunctor, instNontrivialConstBoolCatPseudofunctorObj,
      inferInstance, not_isInGroupoids_constBoolCatPseudofunctor⟩⟩

/-- Contravariant discrete-fiber pseudofunctor on `Opens Bool` (equipped with the discrete
topology) sending each open `U` to `Discrete (U → Bool)` and each inclusion to restriction of
`Bool`-valued functions. -/
@[expose]
def opensBoolFnPseudofunctor : LocallyDiscrete (Opens Bool)ᵒᵖ ⥤ᵖ Cat.{0, 0} :=
  ({ obj := fun U ↦ Cat.of (Discrete (U.unop → Bool))
     map := fun f ↦ Cat.Hom.ofFunctor
       (Discrete.functor fun s ↦ .mk fun x ↦ s ⟨x.1, leOfHom f.unop x.2⟩)
     map_id := fun _ ↦
       Cat.ext (CategoryTheory.Functor.ext (fun ⟨_⟩ ↦ rfl) fun _ _ _ ↦ Discrete.hom_eq)
     map_comp := fun _ _ ↦
       Cat.ext (CategoryTheory.Functor.ext (fun ⟨_⟩ ↦ rfl) fun _ _ _ ↦
         Discrete.hom_eq) } : (Opens Bool)ᵒᵖ ⥤ Cat.{0, 0}).toPseudofunctor'

/-- Fiber category of `opensBoolFnPseudofunctor` over an open subset `U`. -/
@[simp, grind =]
lemma opensBoolFnPseudofunctor_obj (U : LocallyDiscrete (Opens Bool)ᵒᵖ) :
    opensBoolFnPseudofunctor.obj U = Cat.of (Discrete (U.as.unop → Bool)) := rfl

/-- The global-sections fiber of `opensBoolFnPseudofunctor` over `⊤ : Opens Bool` is nontrivial. -/
scoped instance instNontrivialOpensBoolFnTop :
    Nontrivial (opensBoolFnPseudofunctor.obj (.mk (op (⊤ : Opens Bool)))) :=
  ⟨(Discrete.mk fun _ ↦ false : Discrete ((⊤ : Opens Bool) → Bool)),
    (Discrete.mk fun _ ↦ true : Discrete ((⊤ : Opens Bool) → Bool)),
    fun h ↦ Bool.false_ne_true (congrFun (congrArg Discrete.as h) ⟨true, trivial⟩)⟩

/-- Every fiber of `opensBoolFnPseudofunctor` is a discrete category, hence a groupoid. -/
scoped instance instIsInGroupoidsOpensBoolFnPseudofunctor :
    IsInGroupoids opensBoolFnPseudofunctor where
  isGroupoid U := by change IsGroupoid (Discrete (U.as.unop → Bool)); infer_instance

private lemma isPrestack_opensBoolFnPseudofunctor :
    opensBoolFnPseudofunctor.IsPrestack (Opens.grothendieckTopology Bool) := by
  refine IsPrestack.of_isPrestackFor fun U R hR ↦ ?_
  rw [isPrestackFor_iff]
  refine ⟨{ preimage := fun {M N} φ ↦
              Discrete.eqToHom (α := U → Bool) (X := M) (Y := N) (funext fun x ↦ ?_)
            map_preimage := fun _ ↦ DescentData.hom_ext fun _ ↦ Discrete.hom_eq
            preimage_map := fun _ ↦ Discrete.hom_eq }⟩
  have hcov := TopCat.Presheaf.coveringOfPresieve.iSup_eq_of_mem_grothendieck
    (X := TopCat.of Bool) U R.arrows (by simpa using hR)
  have hbSup :
      x.1 ∈ iSup (TopCat.Presheaf.coveringOfPresieve (X := TopCat.of Bool) U R.arrows) :=
    hcov.symm ▸ x.2
  rw [Opens.mem_iSup] at hbSup
  obtain ⟨⟨_, f, hf⟩, hbW⟩ := hbSup
  let idx : R.arrows.category := R.arrows.categoryMk f hf
  exact congrFun (Discrete.eq_of_hom (α := idx.obj.left → Bool) (φ.hom idx)) ⟨x.1, hbW⟩

/-- `opensBoolFnPseudofunctor` is a stack for `Opens.grothendieckTopology Bool`. -/
scoped instance instIsStackOpensBoolFnPseudofunctor :
    opensBoolFnPseudofunctor.IsStack (Opens.grothendieckTopology Bool) where
  toIsPrestack := isPrestack_opensBoolFnPseudofunctor
  essSurj_of_sieve {U} R hR :=
    { mem_essImage D := by
        have hcov := TopCat.Presheaf.coveringOfPresieve.iSup_eq_of_mem_grothendieck
          (X := TopCat.of Bool) U R.arrows (by simpa using hR)
        let glued : U → Bool := fun x ↦ by
          have hbSup :
              x.1 ∈ iSup (TopCat.Presheaf.coveringOfPresieve (X := TopCat.of Bool) U R.arrows) :=
            hcov.symm ▸ x.2
          rw [Opens.mem_iSup] at hbSup
          let idx : R.arrows.category := R.arrows.categoryMk hbSup.choose.2.1 hbSup.choose.2.2
          exact (D.obj idx : Discrete (idx.obj.left → Bool)).as ⟨x.1, hbSup.choose_spec⟩
        let s : opensBoolFnPseudofunctor.obj (.mk (op U)) :=
          (Discrete.mk glued : Discrete (U → Bool))
        refine ⟨s, ⟨DescentData.isoMk
          (fun idx ↦ Discrete.eqToIso (α := idx.obj.left → Bool)
            (X := ((opensBoolFnPseudofunctor.toDescentData
              (fun (g : R.arrows.category) ↦ g.obj.hom)).obj s).obj idx)
            (Y := D.obj idx) (funext fun x ↦ ?_))
          fun _ _ _ _ _ _ _ _ ↦ Discrete.hom_eq⟩⟩
        change glued ⟨x.1, leOfHom idx.obj.hom x.2⟩ =
          (D.obj idx : Discrete (idx.obj.left → Bool)).as x
        dsimp [glued]
        generalize_proofs hbSup
        let idx₀ : R.arrows.category := R.arrows.categoryMk hbSup.choose.2.1 hbSup.choose.2.2
        let V : Opens Bool := idx₀.obj.left ⊓ idx.obj.left
        let f₁ : V ⟶ idx₀.obj.left := homOfLE inf_le_left
        let f₂ : V ⟶ idx.obj.left := homOfLE inf_le_right
        exact congrFun (Discrete.eq_of_hom (α := V → Bool)
          (D.hom (f₁ ≫ idx₀.obj.hom) f₁ f₂ rfl (Subsingleton.elim _ _)))
          ⟨x.1, hbSup.choose_spec, x.2⟩ }

/-- Object property on `opensBoolFnPseudofunctor` cutting out sections identically equal to `true`
on `U`. -/
@[expose]
def opensBoolAllTrueProp : opensBoolFnPseudofunctor.ObjectProperty where
  prop U s := ∀ x : U.as.unop, (s : Discrete (U.as.unop → Bool)).as x = true

/-- Explicit membership characterization for `opensBoolAllTrueProp`. -/
lemma opensBoolAllTrueProp_def (U : LocallyDiscrete (Opens Bool)ᵒᵖ)
    (s : opensBoolFnPseudofunctor.obj U) :
    opensBoolAllTrueProp.prop U s =
      ∀ x : U.as.unop, (s : Discrete (U.as.unop → Bool)).as x = true := rfl

/-- Membership in `opensBoolAllTrueProp` holds if and only if the section is identically `true`. -/
@[grind =]
lemma opensBoolAllTrueProp_prop_iff (U : LocallyDiscrete (Opens Bool)ᵒᵖ)
    (s : opensBoolFnPseudofunctor.obj U) :
    opensBoolAllTrueProp.prop U s ↔
      ∀ x : U.as.unop, (s : Discrete (U.as.unop → Bool)).as x = true := Iff.rfl

/-- Object property on `opensBoolFnPseudofunctor` cutting out globally constant sections on `U`
(`∃ c : Bool, ∀ x ∈ U, s x = c`). -/
@[expose]
def opensBoolConstProp : opensBoolFnPseudofunctor.ObjectProperty where
  prop U s := ∃ c : Bool, ∀ x : U.as.unop, (s : Discrete (U.as.unop → Bool)).as x = c

/-- Explicit membership characterization for `opensBoolConstProp`. -/
lemma opensBoolConstProp_def (U : LocallyDiscrete (Opens Bool)ᵒᵖ)
    (s : opensBoolFnPseudofunctor.obj U) :
    opensBoolConstProp.prop U s =
      ∃ c : Bool, ∀ x : U.as.unop, (s : Discrete (U.as.unop → Bool)).as x = c := rfl

/-- Membership in `opensBoolConstProp` holds if and only if the section is constant on `U`. -/
@[grind =]
lemma opensBoolConstProp_prop_iff (U : LocallyDiscrete (Opens Bool)ᵒᵖ)
    (s : opensBoolFnPseudofunctor.obj U) :
    opensBoolConstProp.prop U s ↔
      ∃ c : Bool, ∀ x : U.as.unop, (s : Discrete (U.as.unop → Bool)).as x = c := Iff.rfl

/-- `opensBoolAllTrueProp` is stable under restriction along inclusions of opens. -/
scoped instance instIsClosedUnderMapObjOpensBoolAllTrueProp :
    opensBoolAllTrueProp.IsClosedUnderMapObj where
  map_obj hM f x := hM ⟨x.1, leOfHom f.as.unop x.2⟩

/-- `opensBoolAllTrueProp` is closed under fiber isomorphisms. -/
scoped instance instIsClosedUnderIsomorphismsOpensBoolAllTrueProp :
    opensBoolAllTrueProp.IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms U :=
    { of_iso e hM x :=
        (congrFun (Discrete.eq_of_hom (α := U.as.unop → Bool) e.hom) x).symm.trans (hM x) }

/-- Positive locality witness: `opensBoolAllTrueProp` is local for
`Opens.grothendieckTopology Bool`. -/
scoped instance instIsLocalOpensBoolAllTrueProp :
    ObjectProperty.IsLocal opensBoolAllTrueProp (Opens.grothendieckTopology Bool) where
  toIsClosedUnderMapObj := inferInstance
  toIsClosedUnderIsomorphisms := inferInstance
  of_covering_sieve {U _} R hR hM x := by
    have hcov := TopCat.Presheaf.coveringOfPresieve.iSup_eq_of_mem_grothendieck
      (X := TopCat.of Bool) U R.arrows (by simpa using hR)
    have hbSup :
        x.1 ∈ iSup (TopCat.Presheaf.coveringOfPresieve (X := TopCat.of Bool) U R.arrows) :=
      hcov.symm ▸ x.2
    rw [Opens.mem_iSup] at hbSup
    obtain ⟨⟨_, f, hf⟩, hbW⟩ := hbSup
    exact hM f hf ⟨x.1, hbW⟩

/-- `opensBoolConstProp` is stable under restriction along inclusions of opens. -/
scoped instance instIsClosedUnderMapObjOpensBoolConstProp :
    opensBoolConstProp.IsClosedUnderMapObj where
  map_obj := fun ⟨c, hc⟩ f ↦ ⟨c, fun x ↦ hc ⟨x.1, leOfHom f.as.unop x.2⟩⟩

/-- `opensBoolConstProp` is closed under fiber isomorphisms. -/
scoped instance instIsClosedUnderIsomorphismsOpensBoolConstProp :
    opensBoolConstProp.IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms U :=
    { of_iso := fun e ⟨c, hc⟩ ↦ ⟨c, fun x ↦
        (congrFun (Discrete.eq_of_hom (α := U.as.unop → Bool) e.hom) x).symm.trans (hc x)⟩ }

/-- Negative locality witness: `opensBoolConstProp` is pullback-stable and isomorphism-closed on
the stack `opensBoolFnPseudofunctor` (hence its full sub-pseudofunctor is a prestack), yet fails
`ObjectProperty.IsLocal` for `Opens.grothendieckTopology Bool` because the identity section on
`⊤ = {false} ⊔ {true}` is constant on each singleton open without being globally constant. -/
theorem not_isLocal_opensBoolConstProp :
    ¬ ObjectProperty.IsLocal opensBoolConstProp (Opens.grothendieckTopology Bool) := by
  intro hloc
  let U : Bool → Opens Bool := fun b ↦ ⟨{b}, isOpen_discrete {b}⟩
  let R : Sieve (⊤ : Opens Bool) := Sieve.ofArrows U (fun _ ↦ homOfLE le_top)
  have hR : R ∈ Opens.grothendieckTopology Bool ⊤ := fun b _ ↦
    ⟨U b, homOfLE le_top, ⟨U b, 𝟙 (U b), homOfLE le_top, ⟨b⟩, Category.id_comp _⟩, rfl⟩
  let idSec : opensBoolFnPseudofunctor.obj (.mk (op (⊤ : Opens Bool))) :=
    (Discrete.mk fun x ↦ x.1 : Discrete ((⊤ : Opens Bool) → Bool))
  have hlocal : ∀ ⦃T : Opens Bool⦄ (f : T ⟶ ⊤), R f →
      opensBoolConstProp.prop (.mk (op T))
        ((opensBoolFnPseudofunctor.map f.op.toLoc).toFunctor.obj idSec) := by
    rintro T _ ⟨_, p, _, ⟨b⟩, rfl⟩
    exact ⟨b, fun x ↦ leOfHom p x.2⟩
  obtain ⟨c, hc⟩ := hloc.of_covering_sieve R hR hlocal
  exact Bool.false_ne_true ((hc ⟨false, trivial⟩).trans (hc ⟨true, trivial⟩).symm)

/-- Consequently, `opensBoolConstProp.fullsubcategory` is a prestack in groupoids on
`(Opens Bool, Opens.grothendieckTopology Bool)` that is not a stack. -/
theorem not_isStack_opensBoolConstProp_fullsubcategory :
    ¬ opensBoolConstProp.fullsubcategory.IsStack (Opens.grothendieckTopology Bool) := by
  rw [← ObjectProperty.isLocal_iff_isStack_fullsubcategory]
  exact not_isLocal_opensBoolConstProp

end Witnesses

end PaperLib.CategoryTheory.Pseudofunctor
