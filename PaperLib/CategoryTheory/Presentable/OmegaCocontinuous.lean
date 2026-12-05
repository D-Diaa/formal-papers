module

public import PaperLib.CategoryTheory.Monad.Endofunctor.BarrLifting
public import PaperLib.CategoryTheory.Monad.Finitary
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Preserves.Bifunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Pi.Basic

/-!
# $\omega$-Cocontinuous Functors, Closure Properties, and Filtered-Colimit Stability

We develop the category `OmegaCocontFunctor.{w', w} C D` of functors `C ⥤ D` preserving
`{w', w}`-small filtered colimits (`ω`-cocontinuous functors), parameterized explicitly by
`{w', w}` so `Type u`-valued functors operate canonically at `{u, u}`.

## Main declarations

- `CategoryTheory.OmegaCocontFunctor`, `instCategory`, `inclusion`, `fullyFaithfulInclusion`,
  `isoMk`: full subcategory of `{w', w}`-filtered-colimit preserving functors `C ⥤ D`.
- `CategoryTheory.Limits.preservesColimitsOfShape_of_preservesFilteredColimitsOfSize`,
  `preservesColimitsOfShape_nat_of_preservesFilteredColimitsOfSize`, `shrink`, `shrinkFunctor`,
  `preservesColimitsOfShape_nat`: universe shrinking and sequential (`ℕ`) colimit preservation.
- `CategoryTheory.Limits.preservesFilteredColimitsOfSize_{const,prod',prod,piEval,pi'}`,
  `preservesColimitsOfSize_{prodFst,prodSnd}`,
  `preservesFilteredColimitsOfSize_{uncurry_binaryProductFunctor,sumFunctor}`: preservation laws.
- `CategoryTheory.OmegaCocontFunctor.{id,comp,const,constFunctor,piEval,piFan}`,
  `{zeroType,oneType,sumType,prodType,evalFunctor}`: closure constructors and `@[simp]`/`_def` API.
- `CategoryTheory.OmegaCocontFunctor.{preservesFilteredColimitsOfSize_colimit,colimitCocone}`,
  `isColimitColimitCocone`, `instHasColimitsOfShape`, `instPreservesColimitsOfShapeInclusion`,
  `instPreservesColimitsOfShapeEvalFunctor`: pointwise colimits in `OmegaCocontFunctor`.
- `CategoryTheory.Functor.hasFiniteSupport_of_preservesFilteredColimitsOfSize`,
  `CategoryTheory.Functor.preservesFilteredColimitsOfSize_iff_hasFiniteSupport`,
  `not_preservesFilteredColimitsOfSize_powersetFunctor`, `idTypeWitness`, `sumIdTypeWitness`,
  `prodIdTypeWitness`: finite-support equivalence and `Type u` witnesses.
-/

public section

namespace CategoryTheory

open Limits

universe w₂' w₂ w' w w₀' w₀ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u t

section OmegaCocontCategory

/-- A functor `C ⥤ D` preserving `{w', w}`-small filtered colimits (`ω`-cocontinuous with
explicit diagram universe parameters `{w', w}`). -/
@[ext]
structure OmegaCocontFunctor (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    Type (max u₁ u₂ v₁ v₂) where
  /-- The underlying functor `C ⥤ D`. -/
  toFunctor : C ⥤ D
  /-- Preservation of `{w', w}`-small filtered colimits. -/
  [preserves : PreservesFilteredColimitsOfSize.{w', w} toFunctor]

attribute [instance] OmegaCocontFunctor.preserves

namespace OmegaCocontFunctor

section BasicAPI

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Object action of an `OmegaCocontFunctor`. -/
@[expose] def obj (F : OmegaCocontFunctor.{w', w} C D) (X : C) : D := F.toFunctor.obj X

/-- Morphism action of an `OmegaCocontFunctor`. -/
@[expose] def map (F : OmegaCocontFunctor.{w', w} C D) {X Y : C} (f : X ⟶ Y) :
    F.obj X ⟶ F.obj Y := F.toFunctor.map f

/-- Definitional unfolding of `OmegaCocontFunctor.obj`. -/
theorem obj_def (F : OmegaCocontFunctor.{w', w} C D) : F.obj = F.toFunctor.obj := rfl

/-- Definitional unfolding of `OmegaCocontFunctor.map`. -/
theorem map_def (F : OmegaCocontFunctor.{w', w} C D) {X Y : C} (f : X ⟶ Y) :
    F.map f = F.toFunctor.map f := rfl

@[simp] theorem toFunctor_obj (F : OmegaCocontFunctor.{w', w} C D) (X : C) :
    F.toFunctor.obj X = F.obj X := rfl

@[simp] theorem toFunctor_map (F : OmegaCocontFunctor.{w', w} C D) {X Y : C} (f : X ⟶ Y) :
    F.toFunctor.map f = F.map f := rfl

@[simp] theorem map_id (F : OmegaCocontFunctor.{w', w} C D) (X : C) :
    F.map (𝟙 X) = 𝟙 (F.obj X) := F.toFunctor.map_id X

@[simp] theorem map_comp (F : OmegaCocontFunctor.{w', w} C D) {X Y Z : C} (f : X ⟶ Y)
    (g : Y ⟶ Z) : F.map (f ≫ g) = F.map f ≫ F.map g := F.toFunctor.map_comp f g

/-- Category structure on `OmegaCocontFunctor.{w', w} C D` with natural transformations as
morphisms, making `OmegaCocontFunctor` a full subcategory of `C ⥤ D`. -/
instance instCategory :
    Category.{max u₁ v₂, max u₁ u₂ v₁ v₂} (OmegaCocontFunctor.{w', w} C D) where
  Hom F G := F.toFunctor ⟶ G.toFunctor
  id F := 𝟙 F.toFunctor
  comp α β := α ≫ β

/-- Extensionality for morphisms in `OmegaCocontFunctor.{w', w} C D`. -/
@[ext] theorem hom_ext {F G : OmegaCocontFunctor.{w', w} C D} {α β : F ⟶ G}
    (h : ∀ X : C, α.app X = β.app X) : α = β := NatTrans.ext (funext h)

@[simp] theorem id_app (F : OmegaCocontFunctor.{w', w} C D) (X : C) :
    (𝟙 F : F ⟶ F).app X = 𝟙 (F.obj X) := rfl

@[simp] theorem comp_app {F G H : OmegaCocontFunctor.{w', w} C D} (α : F ⟶ G) (β : G ⟶ H)
    (X : C) : (α ≫ β).app X = α.app X ≫ β.app X := rfl

variable (C D) in
/-- The forgetful inclusion functor from `OmegaCocontFunctor.{w', w} C D` into `C ⥤ D`. -/
@[expose] def inclusion : OmegaCocontFunctor.{w', w} C D ⥤ (C ⥤ D) where
  obj F := F.toFunctor
  map α := α

/-- Definitional unfolding of `OmegaCocontFunctor.inclusion`. -/
theorem inclusion_def :
    inclusion.{w', w} C D = { obj := fun F ↦ F.toFunctor, map := fun α ↦ α } := rfl

@[simp] theorem inclusion_obj (F : OmegaCocontFunctor.{w', w} C D) :
    (inclusion.{w', w} C D).obj F = F.toFunctor := rfl

@[simp] theorem inclusion_map {F G : OmegaCocontFunctor.{w', w} C D} (α : F ⟶ G) :
    (inclusion.{w', w} C D).map α = α := rfl

/-- The inclusion `OmegaCocontFunctor.{w', w} C D ⥤ (C ⥤ D)` is fully faithful. -/
@[expose]
def fullyFaithfulInclusion : (inclusion.{w', w} C D).FullyFaithful where preimage f := f

instance instFullInclusion : (inclusion.{w', w} C D).Full := fullyFaithfulInclusion.full

instance instFaithfulInclusion : (inclusion.{w', w} C D).Faithful :=
  fullyFaithfulInclusion.faithful

/-- Lift a natural isomorphism `F.toFunctor ≅ G.toFunctor` to an isomorphism in
`OmegaCocontFunctor.{w', w} C D`. -/
@[expose] def isoMk {F G : OmegaCocontFunctor.{w', w} C D} (e : F.toFunctor ≅ G.toFunctor) :
    F ≅ G where
  hom := e.hom; inv := e.inv; hom_inv_id := e.hom_inv_id; inv_hom_id := e.inv_hom_id

/-- Definitional unfolding of `OmegaCocontFunctor.isoMk`. -/
theorem isoMk_def {F G : OmegaCocontFunctor.{w', w} C D} (e : F.toFunctor ≅ G.toFunctor) :
    isoMk e = ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩ := rfl

@[simp] theorem isoMk_hom {F G : OmegaCocontFunctor.{w', w} C D} (e : F.toFunctor ≅ G.toFunctor) :
    (isoMk e).hom = e.hom := rfl

@[simp] theorem isoMk_inv {F G : OmegaCocontFunctor.{w', w} C D} (e : F.toFunctor ≅ G.toFunctor) :
    (isoMk e).inv = e.inv := rfl

end BasicAPI

end OmegaCocontFunctor

end OmegaCocontCategory

namespace Limits

section Shrinking

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A functor preserving `{w', w}`-small filtered colimits preserves colimits of any filtered
shape `J : Type w₂` with `[Category.{w₂'} J]` satisfying `UnivLE.{w₂', w'}` and `UnivLE.{w₂, w}`. -/
theorem preservesColimitsOfShape_of_preservesFilteredColimitsOfSize
    (F : C ⥤ D) [UnivLE.{w₂', w'}] [UnivLE.{w₂, w}] [PreservesFilteredColimitsOfSize.{w', w} F]
    (J : Type w₂) [Category.{w₂'} J] [IsFiltered J] : PreservesColimitsOfShape J F := by
  have := preservesFilteredColimitsOfSize_of_univLE.{w', w, w₂', w₂} F; infer_instance

/-- Every functor preserving filtered colimits of any universe size preserves sequential (`ℕ`)
colimits. -/
theorem preservesColimitsOfShape_nat_of_preservesFilteredColimitsOfSize
    (F : C ⥤ D) [PreservesFilteredColimitsOfSize.{w', w} F] : PreservesColimitsOfShape ℕ F := by
  have := preservesSmallestFilteredColimits_of_preservesFilteredColimits F; infer_instance

end Shrinking

section ConstAndProducts

/-- Constant functors `(Functor.const C).obj X` preserve filtered colimits of every size because
filtered categories are connected. -/
theorem preservesFilteredColimitsOfSize_const
    (C : Type u₁) [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (X : D) :
    PreservesFilteredColimitsOfSize.{w', w} ((Functor.const C).obj X) where
  preserves_filtered_colimits J _ _ := ⟨fun {_} ↦ ⟨fun {_} _ ↦ ⟨by
    have : IsConnected J := IsFiltered.isConnected J
    exact IsColimit.ofIsoColimit (isColimitConstCocone J X)
      (Cocone.ext (Iso.refl X) fun _ ↦ by simp)⟩⟩⟩

private def fstCocone {J : Type w} [Category.{w'} J] {C : Type u₁} [Category.{v₁} C]
    {D₁ : Type u₂} [Category.{v₂} D₁] {D₂ : Type u₃} [Category.{v₃} D₂]
    {K : J ⥤ C} {F : C ⥤ D₁} {G : C ⥤ D₂} (s : Cocone (K ⋙ F.prod' G)) : Cocone (K ⋙ F) where
  pt := s.pt.1
  ι := { app j := (s.ι.app j).1
         naturality _ _ f := by
           dsimp; rw [Category.comp_id]; exact congrArg _root_.Prod.fst (s.w f) }

private def sndCocone {J : Type w} [Category.{w'} J] {C : Type u₁} [Category.{v₁} C]
    {D₁ : Type u₂} [Category.{v₂} D₁] {D₂ : Type u₃} [Category.{v₃} D₂]
    {K : J ⥤ C} {F : C ⥤ D₁} {G : C ⥤ D₂} (s : Cocone (K ⋙ F.prod' G)) : Cocone (K ⋙ G) where
  pt := s.pt.2
  ι := { app j := (s.ι.app j).2
         naturality _ _ f := by
           dsimp; rw [Category.comp_id]; exact congrArg _root_.Prod.snd (s.w f) }

/-- If `F : C ⥤ D₁` and `G : C ⥤ D₂` preserve colimits of shape `J`, then `F.prod' G` preserves
colimits of shape `J`. -/
theorem preservesColimitsOfShape_prod'
    {C : Type u₁} [Category.{v₁} C] {D₁ : Type u₂} [Category.{v₂} D₁]
    {D₂ : Type u₃} [Category.{v₃} D₂] (F : C ⥤ D₁) (G : C ⥤ D₂) (J : Type w) [Category.{w'} J]
    [PreservesColimitsOfShape J F] [PreservesColimitsOfShape J G] :
    PreservesColimitsOfShape J (F.prod' G) where
  preservesColimit {_} := ⟨fun {c} hc ↦ ⟨by
    have hcF := isColimitOfPreserves F hc
    have hcG := isColimitOfPreserves G hc
    exact { desc := fun s ↦ (hcF.desc (fstCocone s), hcG.desc (sndCocone s))
            fac := fun s j ↦ Prod.ext (hcF.fac (fstCocone s) j) (hcG.fac (sndCocone s) j)
            uniq := fun s m hm ↦ Prod.ext
              (hcF.uniq (fstCocone s) m.1 fun j ↦ congrArg _root_.Prod.fst (hm j))
              (hcG.uniq (sndCocone s) m.2 fun j ↦ congrArg _root_.Prod.snd (hm j)) }⟩⟩

/-- If `F : C ⥤ D₁` and `G : C ⥤ D₂` preserve `{w', w}`-filtered colimits, then
`F.prod' G : C ⥤ D₁ × D₂` preserves `{w', w}`-filtered colimits. -/
theorem preservesFilteredColimitsOfSize_prod'
    {C : Type u₁} [Category.{v₁} C] {D₁ : Type u₂} [Category.{v₂} D₁]
    {D₂ : Type u₃} [Category.{v₃} D₂] (F : C ⥤ D₁) (G : C ⥤ D₂)
    [PreservesFilteredColimitsOfSize.{w', w} F] [PreservesFilteredColimitsOfSize.{w', w} G] :
    PreservesFilteredColimitsOfSize.{w', w} (F.prod' G) where
  preserves_filtered_colimits J _ _ := preservesColimitsOfShape_prod' F G J

private def pairFstCocone {J : Type w} [Category.{w'} J] {C₁ : Type u₁} [Category.{v₁} C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] {K : J ⥤ C₁ × C₂} (c : Cocone K)
    (s : Cocone (K ⋙ CategoryTheory.Prod.fst C₁ C₂)) : Cocone K where
  pt := (s.pt, c.pt.2)
  ι := { app j := (s.ι.app j, (c.ι.app j).2)
         naturality _ _ f := by
           apply Prod.ext
           · dsimp; rw [Category.comp_id]; have h := s.w f; dsimp at h; exact h
           · dsimp; rw [Category.comp_id]
             have h := congrArg _root_.Prod.snd (c.w f); dsimp at h; exact h }

private def pairSndCocone {J : Type w} [Category.{w'} J] {C₁ : Type u₁} [Category.{v₁} C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] {K : J ⥤ C₁ × C₂} (c : Cocone K)
    (s : Cocone (K ⋙ CategoryTheory.Prod.snd C₁ C₂)) : Cocone K where
  pt := (c.pt.1, s.pt)
  ι := { app j := ((c.ι.app j).1, s.ι.app j)
         naturality _ _ f := by
           apply Prod.ext
           · dsimp; rw [Category.comp_id]
             have h := congrArg _root_.Prod.fst (c.w f); dsimp at h; exact h
           · dsimp; rw [Category.comp_id]; have h := s.w f; dsimp at h; exact h }

/-- The first projection `CategoryTheory.Prod.fst C₁ C₂ : C₁ × C₂ ⥤ C₁` preserves all colimits
of arbitrary size. -/
theorem preservesColimitsOfSize_prodFst
    (C₁ : Type u₁) [Category.{v₁} C₁] (C₂ : Type u₂) [Category.{v₂} C₂] :
    PreservesColimitsOfSize.{w', w} (CategoryTheory.Prod.fst C₁ C₂) where
  preservesColimitsOfShape {_} _ := ⟨fun {_} ↦ ⟨fun {c} hc ↦ ⟨
    { desc := fun s ↦ (hc.desc (pairFstCocone c s)).1
      fac := fun s j ↦ congrArg _root_.Prod.fst (hc.fac (pairFstCocone c s) j)
      uniq := fun s m hm ↦ congrArg _root_.Prod.fst (hc.uniq (pairFstCocone c s)
        (m, 𝟙 c.pt.2) fun j ↦ Prod.ext (hm j) (Category.comp_id _)) }⟩⟩⟩

/-- The second projection `CategoryTheory.Prod.snd C₁ C₂ : C₁ × C₂ ⥤ C₂` preserves all colimits
of arbitrary size. -/
theorem preservesColimitsOfSize_prodSnd
    (C₁ : Type u₁) [Category.{v₁} C₁] (C₂ : Type u₂) [Category.{v₂} C₂] :
    PreservesColimitsOfSize.{w', w} (CategoryTheory.Prod.snd C₁ C₂) where
  preservesColimitsOfShape {_} _ := ⟨fun {_} ↦ ⟨fun {c} hc ↦ ⟨
    { desc := fun s ↦ (hc.desc (pairSndCocone c s)).2
      fac := fun s j ↦ congrArg _root_.Prod.snd (hc.fac (pairSndCocone c s) j)
      uniq := fun s m hm ↦ congrArg _root_.Prod.snd (hc.uniq (pairSndCocone c s)
        (𝟙 c.pt.1, m) fun j ↦ Prod.ext (Category.comp_id _) (hm j)) }⟩⟩⟩

/-- If `F : C₁ ⥤ D₁` and `G : C₂ ⥤ D₂` preserve colimits of shape `J`, then `F.prod G` preserves
colimits of shape `J`. -/
theorem preservesColimitsOfShape_prod
    {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
    {D₁ : Type u₃} [Category.{v₃} D₁] {D₂ : Type u} [Category.{v₄} D₂]
    (F : C₁ ⥤ D₁) (G : C₂ ⥤ D₂) (J : Type w) [Category.{w'} J]
    [PreservesColimitsOfShape J F] [PreservesColimitsOfShape J G] :
    PreservesColimitsOfShape J (F.prod G) := by
  have := (preservesColimitsOfSize_prodFst.{w', w} C₁ C₂).preservesColimitsOfShape (J := J)
  have := (preservesColimitsOfSize_prodSnd.{w', w} C₁ C₂).preservesColimitsOfShape (J := J)
  have := preservesColimitsOfShape_prod'
    (CategoryTheory.Prod.fst C₁ C₂ ⋙ F) (CategoryTheory.Prod.snd C₁ C₂ ⋙ G) J
  let e : (CategoryTheory.Prod.fst C₁ C₂ ⋙ F).prod' (CategoryTheory.Prod.snd C₁ C₂ ⋙ G) ≅
      F.prod G := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by simp
  exact preservesColimitsOfShape_of_natIso e

/-- If `F : C₁ ⥤ D₁` and `G : C₂ ⥤ D₂` preserve `{w', w}`-filtered colimits, then
`F.prod G : C₁ × C₂ ⥤ D₁ × D₂` preserves `{w', w}`-filtered colimits. -/
theorem preservesFilteredColimitsOfSize_prod
    {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
    {D₁ : Type u₃} [Category.{v₃} D₁] {D₂ : Type u} [Category.{v₄} D₂]
    (F : C₁ ⥤ D₁) (G : C₂ ⥤ D₂)
    [PreservesFilteredColimitsOfSize.{w', w} F] [PreservesFilteredColimitsOfSize.{w', w} G] :
    PreservesFilteredColimitsOfSize.{w', w} (F.prod G) where
  preserves_filtered_colimits J _ _ := preservesColimitsOfShape_prod F G J

end ConstAndProducts

section PiPreservation

private def piUpdate {ι : Type t} (C : ι → Type u) (c : ∀ j, C j) (i : ι) (x : C i)
    [DecidableEq ι] (j : ι) : C j := if h : i = j then h ▸ x else c j

private lemma piUpdate_self {ι : Type t} (C : ι → Type u) (c : ∀ j, C j) (i : ι) (x : C i)
    [DecidableEq ι] : piUpdate C c i x i = x := by simp [piUpdate]

private lemma piUpdate_ne {ι : Type t} (C : ι → Type u) (c : ∀ j, C j) {i j : ι}
    (x : C i) [DecidableEq ι] (h : i ≠ j) : piUpdate C c i x j = c j := by simp [piUpdate, h]

private def piUpdateLift {ι : Type t} {C : ι → Type u} [∀ j, Category.{v₁} (C j)]
    [DecidableEq ι] {A B : ∀ j, C j} (g : A ⟶ B) (i : ι) {z : C i} (f : A i ⟶ z) :
    A ⟶ piUpdate C B i z := fun j ↦
  if h : i = j then by subst h; exact f ≫ eqToHom (piUpdate_self C B i z).symm
  else g j ≫ eqToHom (piUpdate_ne C B z h).symm

private lemma piUpdateLift_self {ι : Type t} {C : ι → Type u} [∀ j, Category.{v₁} (C j)]
    [DecidableEq ι] {A B : ∀ j, C j} (g : A ⟶ B) (i : ι) {z : C i} (f : A i ⟶ z) :
    piUpdateLift g i f i = f ≫ eqToHom (piUpdate_self C B i z).symm := by simp [piUpdateLift]

private lemma comp_piUpdateLift {ι : Type t} {C : ι → Type u} [∀ j, Category.{v₁} (C j)]
    [DecidableEq ι] {A' A B : ∀ j, C j} (u : A' ⟶ A) (g : A ⟶ B) (i : ι) {z : C i}
    (f : A i ⟶ z) :
    u ≫ piUpdateLift g i f = piUpdateLift (u ≫ g) i (u i ≫ f) := by
  ext j; by_cases h : i = j
  · subst h; simp [piUpdateLift]
  · simp [piUpdateLift, h]

private def piEvalLiftCocone {ι : Type t} {C : ι → Type u} [∀ j, Category.{v₁} (C j)]
    [DecidableEq ι] {J : Type w} [Category.{w'} J] {K : J ⥤ ∀ j, C j} (c : Cocone K)
    (i : ι) (s : Cocone (K ⋙ Pi.eval C i)) : Cocone K where
  pt := piUpdate C c.pt i s.pt
  ι := { app k := piUpdateLift (c.ι.app k) i (s.ι.app k)
         naturality x y f := by
           ext j; by_cases h : i = j
           · subst h
             have hs : (K.map f) i ≫ (s.ι.app y : K.obj y i ⟶ s.pt) = s.ι.app x := s.w f
             simp only [Functor.const_obj_obj, Pi.comp_apply, piUpdateLift, ↓reduceDIte,
               Functor.const_obj_map, Pi.id_apply, Category.comp_id]
             exact (Category.assoc ((K.map f) i) (s.ι.app y : K.obj y i ⟶ s.pt) _).symm.trans
               (congrArg (· ≫ _) hs)
           · have hc : (K.map f) j ≫ c.ι.app y j = c.ι.app x j := congrFun (c.w f) j
             simp only [Functor.const_obj_obj, Pi.comp_apply, piUpdateLift, h, ↓reduceDIte,
               Functor.const_obj_map, Pi.id_apply, Category.comp_id]
             rw [← Category.assoc]; exact congrArg (· ≫ _) hc }

/-- Projection `Pi.eval C i : (∀ j, C j) ⥤ C i` preserves colimits of every shape `J`. -/
theorem preservesColimitsOfShape_piEval {ι : Type t} (C : ι → Type u) [∀ j, Category.{v₁} (C j)]
    (i : ι) (J : Type w) [Category.{w'} J] : PreservesColimitsOfShape J (Pi.eval C i) where
  preservesColimit {K} := ⟨fun {c} hc ↦ ⟨by
    classical
    let e (s : Cocone (K ⋙ Pi.eval C i)) : piUpdate C c.pt i s.pt i ≅ s.pt :=
      eqToIso (piUpdate_self C c.pt i s.pt)
    refine
      { desc := fun s ↦ (hc.desc (piEvalLiftCocone c i s)) i ≫ (e s).hom
        fac := fun s k ↦ by
          let sk : K.obj k i ⟶ s.pt := s.ι.app k
          have hfac : c.ι.app k i ≫ hc.desc (piEvalLiftCocone c i s) i = sk ≫ (e s).inv :=
            (congrFun (hc.fac (piEvalLiftCocone c i s) k) i).trans
              (piUpdateLift_self (c.ι.app k) i sk)
          exact (Category.assoc (c.ι.app k i) (hc.desc (piEvalLiftCocone c i s) i)
            (e s).hom).symm.trans ((congrArg (· ≫ (e s).hom) hfac).trans
              ((Category.assoc sk (e s).inv (e s).hom).trans
                (by rw [Iso.inv_hom_id]; exact Category.comp_id sk)))
        uniq := fun s m hm ↦ by
          let m₀ : c.pt i ⟶ s.pt := m
          let m' : c.pt ⟶ piUpdate C c.pt i s.pt := piUpdateLift (𝟙 c.pt) i m₀
          have hm' : ∀ k : J, c.ι.app k ≫ m' = (piEvalLiftCocone c i s).ι.app k := fun k ↦ by
            ext j; by_cases h : i = j
            · subst h; have hmk : c.ι.app k i ≫ m₀ = s.ι.app k := hm k
              simp only [Functor.const_obj_obj, Pi.comp_apply, piUpdateLift, ↓reduceDIte,
                piEvalLiftCocone, m']
              rw [← Category.assoc]; exact congrArg (· ≫ _) hmk
            · simp [m', piEvalLiftCocone, piUpdateLift, h]
          have huniq := congrFun (hc.uniq (piEvalLiftCocone c i s) m' hm') i
          change piUpdateLift (𝟙 c.pt) i m₀ i = hc.desc (piEvalLiftCocone c i s) i at huniq
          rw [piUpdateLift_self] at huniq
          have h1 : m₀ = (m₀ ≫ (e s).inv) ≫ (e s).hom := by simp
          have h2 : (m₀ ≫ (e s).inv) = hc.desc (piEvalLiftCocone c i s) i := huniq
          exact h1.trans (congrArg (· ≫ (e s).hom) h2) }⟩⟩

/-- Projection `Pi.eval C i : (∀ j, C j) ⥤ C i` preserves filtered colimits of every size. -/
theorem preservesFilteredColimitsOfSize_piEval {ι : Type t} (C : ι → Type u)
    [∀ j, Category.{v₁} (C j)] (i : ι) : PreservesFilteredColimitsOfSize.{w', w} (Pi.eval C i) where
  preserves_filtered_colimits J _ _ := preservesColimitsOfShape_piEval C i J

private def piComponentCocone {ι : Type t} {C : Type u₁} [Category.{v₁} C]
    {D : ι → Type u₂} [∀ i, Category.{v₂} (D i)] {J : Type w} [Category.{w'} J] {K : J ⥤ C}
    (G : ∀ i, C ⥤ D i) (s : Cocone (K ⋙ Functor.pi' G)) (i : ι) : Cocone (K ⋙ G i) where
  pt := s.pt i
  ι := { app j := s.ι.app j i
         naturality x y f := by
           let f₀ : (G i).obj (K.obj x) ⟶ s.pt i := s.ι.app x i
           let f₁ : (G i).obj (K.obj y) ⟶ s.pt i := s.ι.app y i
           have hw : (G i).map (K.map f) ≫ f₁ = f₀ := congrFun (s.w f) i
           exact hw.trans (Category.comp_id f₀).symm }

/-- A fan functor `Functor.pi' G : C ⥤ ∀ i, D i` preserves colimits of shape `J` whenever each
component `G i : C ⥤ D i` does. -/
theorem preservesColimitsOfShape_pi' {ι : Type t} {C : Type u₁} [Category.{v₁} C]
    {D : ι → Type u₂} [∀ i, Category.{v₂} (D i)] (G : ∀ i, C ⥤ D i) (J : Type w)
    [Category.{w'} J] [∀ i, PreservesColimitsOfShape J (G i)] :
    PreservesColimitsOfShape J (Functor.pi' G) where
  preservesColimit {_} := ⟨fun {c} hc ↦ ⟨by
    have hci : ∀ i, IsColimit ((G i).mapCocone c) := fun i ↦ isColimitOfPreserves (G i) hc
    exact { desc := fun s i ↦ (hci i).desc (piComponentCocone G s i)
            fac := fun s j ↦ funext fun i ↦ (hci i).fac (piComponentCocone G s i) j
            uniq := fun s m hm ↦ funext fun i ↦
              (hci i).uniq (piComponentCocone G s i) (m i) fun j ↦ congrFun (hm j) i }⟩⟩

/-- A fan functor `Functor.pi' G : C ⥤ ∀ i, D i` preserves `{w', w}`-filtered colimits whenever
each component `G i : C ⥤ D i` does. -/
theorem preservesFilteredColimitsOfSize_pi' {ι : Type t} {C : Type u₁} [Category.{v₁} C]
    {D : ι → Type u₂} [∀ i, Category.{v₂} (D i)] (G : ∀ i, C ⥤ D i)
    [∀ i, PreservesFilteredColimitsOfSize.{w', w} (G i)] :
    PreservesFilteredColimitsOfSize.{w', w} (Functor.pi' G) where
  preserves_filtered_colimits J _ _ := preservesColimitsOfShape_pi' G J

end PiPreservation

section TypeClosurePreservation

private def curryRightCocone {J : Type w} [Category.{w'} J] (D : J ⥤ Type u) (X : Type u)
    (s : Cocone (D ⋙ Types.binaryProductFunctor.obj X)) (x : X) : Cocone D where
  pt := s.pt
  ι := { app j := ↾fun y ↦ s.ι.app j (x, y)
         naturality _ _ f := by ext y; exact (congr($(s.w f) (x, y)) : _) }

private theorem preservesColimitsOfShape_binaryProductFunctor_obj
    (X : Type u) (J : Type w) [Category.{w'} J] :
    PreservesColimitsOfShape J (Types.binaryProductFunctor.obj X) where
  preservesColimit {D} := ⟨fun {c} hc ↦ ⟨
    { desc := fun s ↦ ↾fun p ↦ hc.desc (curryRightCocone D X s p.1) p.2
      fac := fun s j ↦ by ext ⟨x, y⟩; exact (congr($(hc.fac (curryRightCocone D X s x) j) y) : _)
      uniq := fun s m hm ↦ by
        ext ⟨x, y⟩
        have hm' : (↾fun y' ↦ m (x, y')) = hc.desc (curryRightCocone D X s x) :=
          hc.uniq (curryRightCocone D X s x) (↾fun y' ↦ m (x, y')) fun j ↦ by
            ext y'; exact (congr($(hm j) (x, y')) : _)
        exact congr($hm' y) }⟩⟩

private def curryLeftCocone {J : Type w} [Category.{w'} J] (D : J ⥤ Type u) (Y : Type u)
    (s : Cocone (D ⋙ Types.binaryProductFunctor.flip.obj Y)) (y : Y) : Cocone D where
  pt := s.pt
  ι := { app j := ↾fun x ↦ s.ι.app j (x, y)
         naturality _ _ f := by ext x; exact (congr($(s.w f) (x, y)) : _) }

private theorem preservesColimitsOfShape_binaryProductFunctor_flip_obj
    (Y : Type u) (J : Type w) [Category.{w'} J] :
    PreservesColimitsOfShape J (Types.binaryProductFunctor.flip.obj Y) where
  preservesColimit {D} := ⟨fun {c} hc ↦ ⟨
    { desc := fun s ↦ ↾fun p ↦ hc.desc (curryLeftCocone D Y s p.2) p.1
      fac := fun s j ↦ by ext ⟨x, y⟩; exact (congr($(hc.fac (curryLeftCocone D Y s y) j) x) : _)
      uniq := fun s m hm ↦ by
        ext ⟨x, y⟩
        have hm' : (↾fun x' ↦ m (x', y)) = hc.desc (curryLeftCocone D Y s y) :=
          hc.uniq (curryLeftCocone D Y s y) (↾fun x' ↦ m (x', y)) fun j ↦ by
            ext x'; exact (congr($(hm j) (x', y)) : _)
        exact congr($hm' x) }⟩⟩

/-- Cartesian product `Functor.uncurry.obj Types.binaryProductFunctor : Type u × Type u ⥤ Type u`
preserves `{w', w}`-filtered colimits, proved via `PreservesColimit₂` and finality of
`Functor.diag J` (`Functor.final_diag_of_isFiltered`). -/
theorem preservesFilteredColimitsOfSize_uncurry_binaryProductFunctor :
    PreservesFilteredColimitsOfSize.{w', w}
      (Functor.uncurry.obj (Types.binaryProductFunctor : Type u ⥤ Type u ⥤ Type u)) where
  preserves_filtered_colimits J _ _ := ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨by
    let K₁ : J ⥤ Type u := K ⋙ CategoryTheory.Prod.fst (Type u) (Type u)
    let K₂ : J ⥤ Type u := K ⋙ CategoryTheory.Prod.snd (Type u) (Type u)
    have := (preservesColimitsOfSize_prodFst.{w', w} (Type u) (Type u)).preservesColimitsOfShape
      (J := J)
    have := (preservesColimitsOfSize_prodSnd.{w', w} (Type u) (Type u)).preservesColimitsOfShape
      (J := J)
    have hc₁ := isColimitOfPreserves (CategoryTheory.Prod.fst (Type u) (Type u)) hc
    have hc₂ := isColimitOfPreserves (CategoryTheory.Prod.snd (Type u) (Type u)) hc
    have : ∀ x : Type u, PreservesColimit K₁ (Types.binaryProductFunctor.flip.obj x) :=
      fun x ↦ (preservesColimitsOfShape_binaryProductFunctor_flip_obj x J).preservesColimit
    have : ∀ x : Type u, PreservesColimit K₂ (Types.binaryProductFunctor.obj x) :=
      fun x ↦ (preservesColimitsOfShape_binaryProductFunctor_obj x J).preservesColimit
    have hw := (Functor.Final.isColimitWhiskerEquiv (Functor.diag J)
      (Types.binaryProductFunctor.mapCocone₂
        ((CategoryTheory.Prod.fst (Type u) (Type u)).mapCocone c)
        ((CategoryTheory.Prod.snd (Type u) (Type u)).mapCocone c))).symm
      (isColimitOfPreserves₂ Types.binaryProductFunctor hc₁ hc₂)
    let eDiag : K ⋙ Functor.uncurry.obj (Types.binaryProductFunctor : Type u ⥤ Type u ⥤ Type u) ≅
        Functor.diag J ⋙ Functor.uncurry.obj
          (((Functor.whiskeringLeft₂ (Type u)).obj K₁).obj K₂ |>.obj
            Types.binaryProductFunctor) := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl
    refine IsColimit.ofIsoColimit ((IsColimit.precomposeHomEquiv eDiag _).symm hw) ?_
    exact Cocone.ext (Iso.refl _) fun _ ↦ by ext ⟨x, y⟩; rfl⟩⟩⟩

/-- Pointwise disjoint union `X ↦ F.obj X ⊕ G.obj X` preserves `{w', w}`-filtered colimits. -/
theorem preservesFilteredColimitsOfSize_sumFunctor
    {C : Type u₁} [Category.{v₁} C] (F G : C ⥤ Type u)
    [PreservesFilteredColimitsOfSize.{w', w} F] [PreservesFilteredColimitsOfSize.{w', w} G] :
    PreservesFilteredColimitsOfSize.{w', w}
      { obj := fun X ↦ F.obj X ⊕ G.obj X
        map := fun f ↦ ↾(Sum.map (F.map f) (G.map f))
        map_id := fun _ ↦ by ext z; cases z <;> simp
        map_comp := fun _ _ ↦ by ext z; cases z <;> simp } where
  preserves_filtered_colimits J _ _ := ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨by
    let H : C ⥤ Type u :=
      { obj := fun X ↦ F.obj X ⊕ G.obj X
        map := fun f ↦ ↾(Sum.map (F.map f) (G.map f))
        map_id := fun _ ↦ by ext z; cases z <;> simp
        map_comp := fun _ _ ↦ by ext z; cases z <;> simp }
    have hcF := isColimitOfPreserves F hc
    have hcG := isColimitOfPreserves G hc
    refine Types.FilteredColimit.isColimitOf' (K ⋙ H) (H.mapCocone c)
      (fun z ↦ ?_) (fun j z₁ z₂ hz ↦ ?_)
    · rcases z with x | y
      · obtain ⟨j, x', hx'⟩ := Types.jointly_surjective_of_isColimit hcF x
        exact ⟨j, Sum.inl x', congrArg Sum.inl hx'.symm⟩
      · obtain ⟨j, y', hy'⟩ := Types.jointly_surjective_of_isColimit hcG y
        exact ⟨j, Sum.inr y', congrArg Sum.inr hy'.symm⟩
    · rcases z₁ with x₁ | y₁ <;> rcases z₂ with x₂ | y₂
      · obtain ⟨k, f, hf⟩ :=
          (Types.FilteredColimit.isColimit_eq_iff' hcF x₁ x₂).mp (Sum.inl.inj hz)
        exact ⟨k, f, congrArg Sum.inl hf⟩
      · cases hz
      · cases hz
      · obtain ⟨k, f, hf⟩ :=
          (Types.FilteredColimit.isColimit_eq_iff' hcG y₁ y₂).mp (Sum.inr.inj hz)
        exact ⟨k, f, congrArg Sum.inr hf⟩⟩⟩⟩

end TypeClosurePreservation

end Limits

namespace OmegaCocontFunctor

open Limits

section Shrinking

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Shrink the filtered-diagram universe parameters of an `OmegaCocontFunctor` along
`UnivLE.{w₂', w'}` and `UnivLE.{w₂, w}`. -/
@[expose] def shrink [UnivLE.{w₂', w'}] [UnivLE.{w₂, w}]
    (F : OmegaCocontFunctor.{w', w} C D) : OmegaCocontFunctor.{w₂', w₂} C D where
  toFunctor := F.toFunctor
  preserves := preservesFilteredColimitsOfSize_of_univLE.{w', w, w₂', w₂} F.toFunctor

/-- Definitional unfolding of `OmegaCocontFunctor.shrink`. -/
theorem shrink_def [UnivLE.{w₂', w'}] [UnivLE.{w₂, w}] (F : OmegaCocontFunctor.{w', w} C D) :
    (F.shrink.{w₂', w₂}).toFunctor = F.toFunctor := rfl

@[simp] theorem shrink_toFunctor [UnivLE.{w₂', w'}] [UnivLE.{w₂, w}]
    (F : OmegaCocontFunctor.{w', w} C D) : (F.shrink.{w₂', w₂}).toFunctor = F.toFunctor := rfl

@[simp] theorem shrink_obj [UnivLE.{w₂', w'}] [UnivLE.{w₂, w}]
    (F : OmegaCocontFunctor.{w', w} C D) (X : C) : (F.shrink.{w₂', w₂}).obj X = F.obj X := rfl

@[simp] theorem shrink_map [UnivLE.{w₂', w'}] [UnivLE.{w₂, w}]
    (F : OmegaCocontFunctor.{w', w} C D) {X Y : C} (f : X ⟶ Y) :
    (F.shrink.{w₂', w₂}).map f = F.map f := rfl

variable (C D) in
/-- Functorial universe-shrinking
`OmegaCocontFunctor.{w', w} C D ⥤ OmegaCocontFunctor.{w₂', w₂} C D` along `UnivLE.{w₂', w'}` and
`UnivLE.{w₂, w}`. -/
@[expose] def shrinkFunctor [UnivLE.{w₂', w'}] [UnivLE.{w₂, w}] :
    OmegaCocontFunctor.{w', w} C D ⥤ OmegaCocontFunctor.{w₂', w₂} C D where
  obj F := F.shrink.{w₂', w₂}; map α := α

/-- Definitional unfolding of `OmegaCocontFunctor.shrinkFunctor`. -/
theorem shrinkFunctor_def [UnivLE.{w₂', w'}] [UnivLE.{w₂, w}] :
    shrinkFunctor.{w₂', w₂, w', w} C D =
      { obj := fun F ↦ F.shrink.{w₂', w₂}, map := fun α ↦ α } := rfl

@[simp] theorem shrinkFunctor_obj [UnivLE.{w₂', w'}] [UnivLE.{w₂, w}]
    (F : OmegaCocontFunctor.{w', w} C D) :
    (shrinkFunctor.{w₂', w₂, w', w} C D).obj F = F.shrink.{w₂', w₂} := rfl

@[simp] theorem shrinkFunctor_map [UnivLE.{w₂', w'}] [UnivLE.{w₂, w}]
    {F G : OmegaCocontFunctor.{w', w} C D} (α : F ⟶ G) :
    (shrinkFunctor.{w₂', w₂, w', w} C D).map α = α := rfl

/-- Every `OmegaCocontFunctor` preserves sequential (`ℕ`-indexed) colimits. -/
theorem preservesColimitsOfShape_nat (F : OmegaCocontFunctor.{w', w} C D) :
    PreservesColimitsOfShape ℕ F.toFunctor :=
  preservesColimitsOfShape_nat_of_preservesFilteredColimitsOfSize F.toFunctor

end Shrinking

section ClosureConstructors

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- The identity `OmegaCocontFunctor` on `C`. -/
@[expose] def id (C : Type u₁) [Category.{v₁} C] : OmegaCocontFunctor.{w', w} C C where
  toFunctor := 𝟭 C

theorem id_def (C : Type u₁) [Category.{v₁} C] : (id.{w', w} C).toFunctor = 𝟭 C := rfl

@[simp] theorem id_toFunctor (C : Type u₁) [Category.{v₁} C] :
    (id.{w', w} C).toFunctor = 𝟭 C := rfl

@[simp] theorem id_obj (X : C) : (id.{w', w} C).obj X = X := rfl

@[simp] theorem id_map {X Y : C} (f : X ⟶ Y) : (id.{w', w} C).map f = f := rfl

/-- Composition of two `OmegaCocontFunctor`s. -/
@[expose] def comp (F : OmegaCocontFunctor.{w', w} C D) (G : OmegaCocontFunctor.{w', w} D E) :
    OmegaCocontFunctor.{w', w} C E where toFunctor := F.toFunctor ⋙ G.toFunctor

theorem comp_def (F : OmegaCocontFunctor.{w', w} C D) (G : OmegaCocontFunctor.{w', w} D E) :
    (F.comp G).toFunctor = F.toFunctor ⋙ G.toFunctor := rfl

@[simp] theorem comp_toFunctor (F : OmegaCocontFunctor.{w', w} C D)
    (G : OmegaCocontFunctor.{w', w} D E) : (F.comp G).toFunctor = F.toFunctor ⋙ G.toFunctor := rfl

@[simp] theorem comp_obj (F : OmegaCocontFunctor.{w', w} C D)
    (G : OmegaCocontFunctor.{w', w} D E) (X : C) : (F.comp G).obj X = G.obj (F.obj X) := rfl

@[simp] theorem comp_map (F : OmegaCocontFunctor.{w', w} C D)
    (G : OmegaCocontFunctor.{w', w} D E) {X Y : C} (f : X ⟶ Y) :
    (F.comp G).map f = G.map (F.map f) := rfl

/-- Constant functor `C ⥤ D` with value `X : D` as an `OmegaCocontFunctor`. -/
@[expose] def const (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] (X : D) :
    OmegaCocontFunctor.{w', w} C D where
  toFunctor := (Functor.const C).obj X; preserves := preservesFilteredColimitsOfSize_const C X

theorem const_def (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] (X : D) :
    (const.{w', w} C D X).toFunctor = (Functor.const C).obj X := rfl

@[simp] theorem const_toFunctor (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]
    (X : D) : (const.{w', w} C D X).toFunctor = (Functor.const C).obj X := rfl

@[simp] theorem const_obj (X : D) (Y : C) : (const.{w', w} C D X).obj Y = X := rfl

@[simp] theorem const_map (X : D) {Y Z : C} (f : Y ⟶ Z) :
    (const.{w', w} C D X).map f = 𝟙 X := rfl

/-- The constant-functor embedding `D ⥤ OmegaCocontFunctor.{w', w} C D`. -/
@[expose] def constFunctor (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    D ⥤ OmegaCocontFunctor.{w', w} C D where
  obj X := const.{w', w} C D X; map f := (Functor.const C).map f

theorem constFunctor_def (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    constFunctor.{w', w} C D =
      { obj := fun X ↦ const.{w', w} C D X, map := fun f ↦ (Functor.const C).map f } := rfl

@[simp] theorem constFunctor_obj (X : D) :
    (constFunctor.{w', w} C D).obj X = const.{w', w} C D X := rfl

@[simp] theorem constFunctor_map {X Y : D} (f : X ⟶ Y) :
    (constFunctor.{w', w} C D).map f = (Functor.const C).map f := rfl

/-- Projection `Pi.eval C i : (∀ j, C j) ⥤ C i` as an `OmegaCocontFunctor`. -/
@[expose] def piEval {ι : Type t} (C : ι → Type u₁) [∀ j, Category.{v₁} (C j)] (i : ι) :
    OmegaCocontFunctor.{w', w} (∀ j, C j) (C i) where
  toFunctor := Pi.eval C i; preserves := preservesFilteredColimitsOfSize_piEval C i

theorem piEval_def {ι : Type t} (C : ι → Type u₁) [∀ j, Category.{v₁} (C j)] (i : ι) :
    (piEval.{w', w} C i).toFunctor = Pi.eval C i := rfl

@[simp] theorem piEval_toFunctor {ι : Type t} (C : ι → Type u₁) [∀ j, Category.{v₁} (C j)]
    (i : ι) : (piEval.{w', w} C i).toFunctor = Pi.eval C i := rfl

@[simp] theorem piEval_obj {ι : Type t} {C : ι → Type u₁} [∀ j, Category.{v₁} (C j)]
    (i : ι) (X : ∀ j, C j) : (piEval.{w', w} C i).obj X = X i := rfl

@[simp] theorem piEval_map {ι : Type t} {C : ι → Type u₁} [∀ j, Category.{v₁} (C j)]
    (i : ι) {X Y : ∀ j, C j} (f : X ⟶ Y) : (piEval.{w', w} C i).map f = f i := rfl

/-- Tupling / fan of an indexed family of `OmegaCocontFunctor`s into a product category. -/
@[expose] def piFan {ι : Type t} {D' : ι → Type u₂} [∀ i, Category.{v₂} (D' i)]
    (F : ∀ i, OmegaCocontFunctor.{w', w} C (D' i)) :
    OmegaCocontFunctor.{w', w} C (∀ i, D' i) where
  toFunctor := Functor.pi' (fun i ↦ (F i).toFunctor)
  preserves := preservesFilteredColimitsOfSize_pi' (fun i ↦ (F i).toFunctor)

theorem piFan_def {ι : Type t} {D' : ι → Type u₂} [∀ i, Category.{v₂} (D' i)]
    (F : ∀ i, OmegaCocontFunctor.{w', w} C (D' i)) :
    (piFan F).toFunctor = Functor.pi' (fun i ↦ (F i).toFunctor) := rfl

@[simp] theorem piFan_toFunctor {ι : Type t} {D' : ι → Type u₂} [∀ i, Category.{v₂} (D' i)]
    (F : ∀ i, OmegaCocontFunctor.{w', w} C (D' i)) :
    (piFan F).toFunctor = Functor.pi' (fun i ↦ (F i).toFunctor) := rfl

@[simp] theorem piFan_obj {ι : Type t} {D' : ι → Type u₂} [∀ i, Category.{v₂} (D' i)]
    (F : ∀ i, OmegaCocontFunctor.{w', w} C (D' i)) (X : C) (i : ι) :
    (piFan F).obj X i = (F i).obj X := rfl

@[simp] theorem piFan_map {ι : Type t} {D' : ι → Type u₂} [∀ i, Category.{v₂} (D' i)]
    (F : ∀ i, OmegaCocontFunctor.{w', w} C (D' i)) {X Y : C} (f : X ⟶ Y) (i : ι) :
    (piFan F).map f i = (F i).map f := rfl

/-- The initial constant `OmegaCocontFunctor` into `Type u` sending every object to `PEmpty`. -/
@[expose] def zeroType (C : Type u₁) [Category.{v₁} C] : OmegaCocontFunctor.{w', w} C (Type u) :=
  const.{w', w} C (Type u) PEmpty.{u + 1}

theorem zeroType_def (C : Type u₁) [Category.{v₁} C] :
    zeroType.{w', w} C = const.{w', w} C (Type u) PEmpty.{u + 1} := rfl

@[simp] theorem zeroType_toFunctor (C : Type u₁) [Category.{v₁} C] :
    (zeroType.{w', w} C).toFunctor = (Functor.const C).obj PEmpty.{u + 1} := rfl

@[simp] theorem zeroType_obj (X : C) : (zeroType.{w', w} C).obj X = PEmpty.{u + 1} := rfl

@[simp] theorem zeroType_map {X Y : C} (f : X ⟶ Y) :
    (zeroType.{w', w} C).map f = 𝟙 PEmpty.{u + 1} := rfl

/-- The terminal constant `OmegaCocontFunctor` into `Type u` sending every object to `PUnit`. -/
@[expose] def oneType (C : Type u₁) [Category.{v₁} C] : OmegaCocontFunctor.{w', w} C (Type u) :=
  const.{w', w} C (Type u) PUnit.{u + 1}

theorem oneType_def (C : Type u₁) [Category.{v₁} C] :
    oneType.{w', w} C = const.{w', w} C (Type u) PUnit.{u + 1} := rfl

@[simp] theorem oneType_toFunctor (C : Type u₁) [Category.{v₁} C] :
    (oneType.{w', w} C).toFunctor = (Functor.const C).obj PUnit.{u + 1} := rfl

@[simp] theorem oneType_obj (X : C) : (oneType.{w', w} C).obj X = PUnit.{u + 1} := rfl

@[simp] theorem oneType_map {X Y : C} (f : X ⟶ Y) :
    (oneType.{w', w} C).map f = 𝟙 PUnit.{u + 1} := rfl

/-- Pointwise coproduct (disjoint union) `X ↦ F.obj X ⊕ G.obj X` in
`OmegaCocontFunctor.{w', w} C (Type u)`. -/
@[expose] def sumType (F G : OmegaCocontFunctor.{w', w} C (Type u)) :
    OmegaCocontFunctor.{w', w} C (Type u) where
  toFunctor :=
    { obj := fun X ↦ F.obj X ⊕ G.obj X
      map := fun f ↦ ↾(Sum.map (F.map f) (G.map f))
      map_id := fun _ ↦ by ext z; cases z <;> simp
      map_comp := fun _ _ ↦ by ext z; cases z <;> simp }
  preserves := preservesFilteredColimitsOfSize_sumFunctor F.toFunctor G.toFunctor

theorem sumType_def (F G : OmegaCocontFunctor.{w', w} C (Type u)) :
    (F.sumType G).toFunctor =
      { obj := fun X ↦ F.obj X ⊕ G.obj X
        map := fun f ↦ ↾(Sum.map (F.map f) (G.map f))
        map_id := (F.sumType G).toFunctor.map_id
        map_comp := (F.sumType G).toFunctor.map_comp } := rfl

@[simp] theorem sumType_obj (F G : OmegaCocontFunctor.{w', w} C (Type u)) (X : C) :
    (F.sumType G).obj X = (F.obj X ⊕ G.obj X) := rfl

@[simp] theorem sumType_map_apply (F G : OmegaCocontFunctor.{w', w} C (Type u))
    {X Y : C} (f : X ⟶ Y) (z : F.obj X ⊕ G.obj X) :
    ConcreteCategory.hom (X := F.obj X ⊕ G.obj X) (Y := F.obj Y ⊕ G.obj Y)
      ((F.sumType G).map f) z = Sum.map (F.map f) (G.map f) z := rfl

/-- Pointwise product `X ↦ F.obj X × G.obj X` in `OmegaCocontFunctor.{w', w} C (Type u)`. -/
@[expose] def prodType (F G : OmegaCocontFunctor.{w', w} C (Type u)) :
    OmegaCocontFunctor.{w', w} C (Type u) where
  toFunctor := F.toFunctor.prod' G.toFunctor ⋙
    Functor.uncurry.obj (Types.binaryProductFunctor : Type u ⥤ Type u ⥤ Type u)
  preserves := by
    have := preservesFilteredColimitsOfSize_prod' F.toFunctor G.toFunctor
    have := preservesFilteredColimitsOfSize_uncurry_binaryProductFunctor.{w', w, u}
    infer_instance

theorem prodType_def (F G : OmegaCocontFunctor.{w', w} C (Type u)) :
    (F.prodType G).toFunctor = F.toFunctor.prod' G.toFunctor ⋙
      Functor.uncurry.obj (Types.binaryProductFunctor : Type u ⥤ Type u ⥤ Type u) := rfl

@[simp] theorem prodType_obj (F G : OmegaCocontFunctor.{w', w} C (Type u)) (X : C) :
    (F.prodType G).obj X = (F.obj X × G.obj X) := rfl

@[simp] theorem prodType_map_apply (F G : OmegaCocontFunctor.{w', w} C (Type u))
    {X Y : C} (f : X ⟶ Y) (p : F.obj X × G.obj X) :
    ConcreteCategory.hom (X := F.obj X × G.obj X) (Y := F.obj Y × G.obj Y)
      ((F.prodType G).map f) p = Prod.map (F.map f) (G.map f) p := rfl

/-- Evaluation functor `OmegaCocontFunctor.{w', w} C D ⥤ D` at an object `X : C`. -/
@[expose] def evalFunctor (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]
    (X : C) : OmegaCocontFunctor.{w', w} C D ⥤ D where obj F := F.obj X; map α := α.app X

theorem evalFunctor_def (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] (X : C) :
    evalFunctor.{w', w} C D X = { obj := fun F ↦ F.obj X, map := fun α ↦ α.app X } := rfl

@[simp] theorem evalFunctor_obj (X : C) (F : OmegaCocontFunctor.{w', w} C D) :
    (evalFunctor.{w', w} C D X).obj F = F.obj X := rfl

@[simp] theorem evalFunctor_map (X : C) {F G : OmegaCocontFunctor.{w', w} C D} (α : F ⟶ G) :
    (evalFunctor.{w', w} C D X).map α = α.app X := rfl

end ClosureConstructors

section Colimits

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : Type w₀} [Category.{w₀'} J]

private def inducedCoconeAtStage {K : J ⥤ OmegaCocontFunctor.{w', w} C D}
    {I : Type w} [Category.{w'} I] {L : I ⥤ C}
    (c : Cocone (K ⋙ inclusion.{w', w} C D)) (s : Cocone (L ⋙ c.pt)) (j : J) :
    Cocone (L ⋙ (K.obj j).toFunctor) where
  pt := s.pt
  ι :=
    { app i := ((c.ι.app j : (K.obj j).toFunctor ⟶ c.pt)).app (L.obj i) ≫ s.ι.app i
      naturality _ _ f := by
        let η : (K.obj j).toFunctor ⟶ c.pt := c.ι.app j
        dsimp only [Functor.comp_obj, Functor.comp_map, inclusion_obj, Functor.const_obj_obj,
          Functor.const_obj_map]
        rw [Category.comp_id]
        change (K.obj j).toFunctor.map (L.map f) ≫ (η.app (L.obj _) ≫ s.ι.app _) =
          η.app (L.obj _) ≫ s.ι.app _
        rw [← Category.assoc, η.naturality (L.map f), Category.assoc]
        exact congrArg (η.app _ ≫ ·) (s.w f) }

/-- A colimit cocone `c` in `C ⥤ D` of a diagram `K : J ⥤ OmegaCocontFunctor.{w', w} C D`
preserves `{w', w}`-filtered colimits whenever `D` has colimits of shape `J`. -/
theorem preservesFilteredColimitsOfSize_colimit [HasColimitsOfShape J D]
    (K : J ⥤ OmegaCocontFunctor.{w', w} C D)
    {c : Cocone (K ⋙ inclusion.{w', w} C D)} (hc : IsColimit c) :
    PreservesFilteredColimitsOfSize.{w', w} c.pt where
  preserves_filtered_colimits I _ _ := ⟨fun {L} ↦ ⟨fun {d} hd ↦ ⟨by
    have hcd := isColimitOfPreserves ((evaluation C D).obj d.pt) hc
    have hcL : ∀ i : I, IsColimit (((evaluation C D).obj (L.obj i)).mapCocone c) :=
      fun i ↦ isColimitOfPreserves ((evaluation C D).obj (L.obj i)) hc
    have hdj : ∀ j : J, IsColimit ((K.obj j).toFunctor.mapCocone d) :=
      fun j ↦ isColimitOfPreserves (K.obj j).toFunctor hd
    let φ (s : Cocone (L ⋙ c.pt)) (j : J) : (K.obj j).toFunctor.obj d.pt ⟶ s.pt :=
      (hdj j).desc (inducedCoconeAtStage c s j)
    let t (s : Cocone (L ⋙ c.pt)) :
        Cocone ((K ⋙ inclusion.{w', w} C D) ⋙ (evaluation C D).obj d.pt) :=
      { pt := s.pt
        ι :=
          { app := fun j ↦ φ s j
            naturality := fun j₁ j₂ u ↦ by
              dsimp only [Functor.comp_obj, Functor.comp_map, inclusion_obj, inclusion_map,
                evaluation_obj_obj, evaluation_obj_map, Functor.const_obj_obj,
                Functor.const_obj_map]
              rw [Category.comp_id]
              apply (hdj j₁).hom_ext; intro i
              let η₁ : (K.obj j₁).toFunctor ⟶ c.pt := c.ι.app j₁
              let η₂ : (K.obj j₂).toFunctor ⟶ c.pt := c.ι.app j₂
              let κ : (K.obj j₁).toFunctor ⟶ (K.obj j₂).toFunctor := K.map u
              have hu : κ.app (L.obj i) ≫ η₂.app (L.obj i) = η₁.app (L.obj i) := by
                have hcu := congrArg (fun α : (K.obj j₁).toFunctor ⟶ c.pt ↦ α.app (L.obj i))
                  (c.w u)
                change κ.app (L.obj i) ≫ η₂.app (L.obj i) = η₁.app (L.obj i) at hcu
                exact hcu
              have hfac₁ :
                  (K.obj j₁).toFunctor.map (d.ι.app i) ≫ φ s j₁ = η₁.app (L.obj i) ≫ s.ι.app i :=
                (hdj j₁).fac (inducedCoconeAtStage c s j₁) i
              have hfac₂ :
                  (K.obj j₂).toFunctor.map (d.ι.app i) ≫ φ s j₂ = η₂.app (L.obj i) ≫ s.ι.app i :=
                (hdj j₂).fac (inducedCoconeAtStage c s j₂) i
              have hnat : (K.obj j₁).toFunctor.map (d.ι.app i) ≫ κ.app d.pt =
                  κ.app (L.obj i) ≫ (K.obj j₂).toFunctor.map (d.ι.app i) := by
                have h := κ.naturality (d.ι.app i); dsimp only [Functor.const_obj_obj] at h; exact h
              change (K.obj j₁).toFunctor.map (d.ι.app i) ≫ κ.app d.pt ≫ φ s j₂ =
                (K.obj j₁).toFunctor.map (d.ι.app i) ≫ φ s j₁
              rw [← Category.assoc, hnat, Category.assoc, hfac₂, ← Category.assoc, hu, ← hfac₁] } }
    refine
      { desc := fun s ↦ hcd.desc (t s)
        fac := fun s i ↦ by
          apply (hcL i).hom_ext; intro j
          let η : (K.obj j).toFunctor ⟶ c.pt := c.ι.app j
          have hfac : (K.obj j).toFunctor.map (d.ι.app i) ≫ φ s j = η.app (L.obj i) ≫ s.ι.app i :=
            (hdj j).fac (inducedCoconeAtStage c s j) i
          have hnat : (K.obj j).toFunctor.map (d.ι.app i) ≫ η.app d.pt =
              η.app (L.obj i) ≫ c.pt.map (d.ι.app i) := by
            have h := η.naturality (d.ι.app i); dsimp only [Functor.const_obj_obj] at h; exact h
          have hf : η.app d.pt ≫ hcd.desc (t s) = φ s j := hcd.fac (t s) j
          change η.app (L.obj i) ≫ c.pt.map (d.ι.app i) ≫ hcd.desc (t s) =
            η.app (L.obj i) ≫ s.ι.app i
          rw [← Category.assoc, ← hnat, Category.assoc, hf, hfac]
        uniq := fun s m hm ↦ by
          apply hcd.hom_ext; intro j
          let η : (K.obj j).toFunctor ⟶ c.pt := c.ι.app j
          have hf : η.app d.pt ≫ hcd.desc (t s) = φ s j := hcd.fac (t s) j
          change η.app d.pt ≫ m = η.app d.pt ≫ hcd.desc (t s)
          rw [hf]
          apply (hdj j).hom_ext; intro i
          have hfac : (K.obj j).toFunctor.map (d.ι.app i) ≫ φ s j = η.app (L.obj i) ≫ s.ι.app i :=
            (hdj j).fac (inducedCoconeAtStage c s j) i
          have hnat : (K.obj j).toFunctor.map (d.ι.app i) ≫ η.app d.pt =
              η.app (L.obj i) ≫ c.pt.map (d.ι.app i) := by
            have h := η.naturality (d.ι.app i); dsimp only [Functor.const_obj_obj] at h; exact h
          have hmi : c.pt.map (d.ι.app i) ≫ m = s.ι.app i := hm i
          change (K.obj j).toFunctor.map (d.ι.app i) ≫ η.app d.pt ≫ m =
            (K.obj j).toFunctor.map (d.ι.app i) ≫ φ s j
          rw [← Category.assoc, hnat, Category.assoc, hmi, hfac] }⟩⟩⟩

/-- Pointwise colimit cocone for a diagram `K : J ⥤ OmegaCocontFunctor.{w', w} C D` when `D` has
colimits of shape `J`. -/
@[expose] noncomputable def colimitCocone [HasColimitsOfShape J D]
    (K : J ⥤ OmegaCocontFunctor.{w', w} C D) : Cocone K where
  pt := { toFunctor := (colimit.cocone (K ⋙ inclusion.{w', w} C D)).pt
          preserves := preservesFilteredColimitsOfSize_colimit K
            (colimit.isColimit (K ⋙ inclusion.{w', w} C D)) }
  ι := { app j := (colimit.cocone (K ⋙ inclusion.{w', w} C D)).ι.app j
         naturality _ _ u := (colimit.cocone (K ⋙ inclusion.{w', w} C D)).ι.naturality u }

/-- Underlying functor of `colimitCocone K` is the colimit of `K ⋙ inclusion C D` in `C ⥤ D`. -/
@[simp] theorem colimitCocone_pt_toFunctor [HasColimitsOfShape J D]
    (K : J ⥤ OmegaCocontFunctor.{w', w} C D) :
    (colimitCocone K).pt.toFunctor = (colimit.cocone (K ⋙ inclusion.{w', w} C D)).pt := rfl

/-- Universal property showing `colimitCocone K` is a colimit cocone in
`OmegaCocontFunctor.{w', w} C D`. -/
@[expose]
noncomputable def isColimitColimitCocone [HasColimitsOfShape J D]
    (K : J ⥤ OmegaCocontFunctor.{w', w} C D) : IsColimit (colimitCocone K) where
  desc s :=
    (colimit.isColimit (K ⋙ inclusion.{w', w} C D)).desc ((inclusion.{w', w} C D).mapCocone s)
  fac s j :=
    (colimit.isColimit (K ⋙ inclusion.{w', w} C D)).fac ((inclusion.{w', w} C D).mapCocone s) j
  uniq s m hm :=
    (colimit.isColimit (K ⋙ inclusion.{w', w} C D)).uniq ((inclusion.{w', w} C D).mapCocone s) m hm

noncomputable instance instHasColimitsOfShape (J : Type w₀) [Category.{w₀'} J]
    [HasColimitsOfShape J D] : HasColimitsOfShape J (OmegaCocontFunctor.{w', w} C D) where
  has_colimit K := ⟨⟨colimitCocone K, isColimitColimitCocone K⟩⟩

instance instPreservesColimitsOfShapeInclusion (J : Type w₀) [Category.{w₀'} J]
    [HasColimitsOfShape J D] : PreservesColimitsOfShape J (inclusion.{w', w} C D) where
  preservesColimit {K} :=
    preservesColimit_of_preserves_colimit_cocone (isColimitColimitCocone K)
      (colimit.isColimit (K ⋙ inclusion.{w', w} C D))

instance instPreservesColimitsOfShapeEvalFunctor (J : Type w₀) [Category.{w₀'} J]
    [HasColimitsOfShape J D] (X : C) : PreservesColimitsOfShape J (evalFunctor.{w', w} C D X) :=
  let e : inclusion.{w', w} C D ⋙ (evaluation C D).obj X ≅ evalFunctor.{w', w} C D X :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {F G} α ↦ by
      let f : F.obj X ⟶ G.obj X := α.app X
      change f ≫ 𝟙 (G.obj X) = 𝟙 (F.obj X) ≫ f
      simp
  preservesColimitsOfShape_of_natIso e

end Colimits

end OmegaCocontFunctor

section Witnesses

open PaperLib.CategoryTheory (powersetFunctor)

private structure FinsetIdx (X : Type u) where
  val : Finset X

private instance {X : Type u} : Category.{0, u} (FinsetIdx X) where
  Hom a b := PLift (a.val ≤ b.val); id _ := ⟨le_rfl⟩; comp f g := ⟨f.down.trans g.down⟩

private instance {X : Type u} : IsFiltered (FinsetIdx X) where
  cocone_objs a b := by
    classical
    exact ⟨⟨a.val ∪ b.val⟩, ⟨Finset.subset_union_left⟩, ⟨Finset.subset_union_right⟩, ⟨⟩⟩
  cocone_maps {_ _} _ _ := ⟨_, ⟨le_rfl⟩, rfl⟩
  nonempty := ⟨⟨∅⟩⟩

private def finsetDiagram (X : Type u) : FinsetIdx X ⥤ Type u where
  obj s := ↥(s.val : Set X); map h := ↾fun a ↦ ⟨a.1, h.down a.2⟩
  map_id _ := rfl; map_comp _ _ := rfl

private def finsetCocone (X : Type u) : Cocone (finsetDiagram X) where
  pt := X
  ι := { app s := ↾(Subtype.val : ↥(s.val : Set X) → X), naturality _ _ _ := rfl }

private noncomputable def isColimitFinsetCocone (X : Type u) : IsColimit (finsetCocone X) :=
  Types.FilteredColimit.isColimitOf' (finsetDiagram X) (finsetCocone X)
    (fun (x : X) ↦ ⟨⟨{x}⟩, ⟨x, Finset.mem_singleton_self x⟩, rfl⟩)
    (fun s _ _ hab ↦ ⟨s, ⟨le_rfl⟩, Subtype.ext hab⟩)

/-- Any endofunctor `F : Type u ⥤ Type u` preserving `{w', w}`-filtered colimits with
`UnivLE.{u, w}` (in particular `{0, u}` or `{u, u}`) has finite support. -/
theorem Functor.hasFiniteSupport_of_preservesFilteredColimitsOfSize
    (F : Type u ⥤ Type u) [UnivLE.{u, w}] [PreservesFilteredColimitsOfSize.{w', w} F] :
    F.HasFiniteSupport := by
  have : PreservesFilteredColimitsOfSize.{0, u} F :=
    preservesFilteredColimitsOfSize_of_univLE.{w', w, 0, u} F
  intro X θ
  have hc := isColimitOfPreserves F (isColimitFinsetCocone X)
  obtain ⟨s, θ₀, hθ⟩ := Types.jointly_surjective_of_isColimit hc
    (θ : (F.mapCocone (finsetCocone X)).pt)
  exact ⟨s.val, θ₀, hθ⟩

/-- Equivalence between `{w', w}`-filtered-colimit preservation and finite support for
endofunctors `F : Type u ⥤ Type u` whenever `UnivLE.{u, w}` holds (in particular at `{u, u}`). -/
theorem Functor.preservesFilteredColimitsOfSize_iff_hasFiniteSupport
    (F : Type u ⥤ Type u) [UnivLE.{u, w}] :
    PreservesFilteredColimitsOfSize.{w', w} F ↔ F.HasFiniteSupport :=
  ⟨fun _ ↦ Functor.hasFiniteSupport_of_preservesFilteredColimitsOfSize F,
   fun hF ↦ Functor.preservesFilteredColimitsOfSize_of_hasFiniteSupport F hF⟩

/-- Negative witness: the covariant powerset functor `powersetFunctor.{u}` does not preserve
`{u, u}`-filtered colimits. -/
theorem not_preservesFilteredColimitsOfSize_powersetFunctor :
    ¬ PreservesFilteredColimitsOfSize.{u, u} powersetFunctor.{u} := fun _ ↦
  Monad.not_hasFiniteSupport_setTypeMonad
    (Functor.hasFiniteSupport_of_preservesFilteredColimitsOfSize powersetFunctor.{u})

/-- Negative witness at arbitrary `UnivLE.{u, w}`: `powersetFunctor.{u}` does not preserve
`{w', w}`-filtered colimits whenever `UnivLE.{u, w}` holds. -/
theorem not_preservesFilteredColimitsOfSize_powersetFunctor_of_univLE [UnivLE.{u, w}] :
    ¬ PreservesFilteredColimitsOfSize.{w', w} powersetFunctor.{u} := fun _ ↦
  Monad.not_hasFiniteSupport_setTypeMonad
    (Functor.hasFiniteSupport_of_preservesFilteredColimitsOfSize.{w', w} powersetFunctor.{u})

namespace OmegaCocontFunctor

/-- Negative witness: `powersetFunctor.{u}` cannot be the underlying functor of any
`OmegaCocontFunctor.{u, u} (Type u) (Type u)`. -/
theorem not_exists_toFunctor_eq_powersetFunctor :
    ¬ ∃ F : OmegaCocontFunctor.{u, u} (Type u) (Type u), F.toFunctor = powersetFunctor.{u} := by
  rintro ⟨F, hF⟩
  exact not_preservesFilteredColimitsOfSize_powersetFunctor.{u} (hF ▸ F.preserves)

/-- Positive witness: the identity endofunctor in `OmegaCocontFunctor.{u, u} (Type u) (Type u)`. -/
@[expose] def idTypeWitness : OmegaCocontFunctor.{u, u} (Type u) (Type u) :=
  OmegaCocontFunctor.id (Type u)

/-- Definitional unfolding of `idTypeWitness`. -/
theorem idTypeWitness_def :
    idTypeWitness.{u} = OmegaCocontFunctor.id (Type u) := rfl

/-- Positive witness: the doubling functor `X ↦ X ⊕ X` in
`OmegaCocontFunctor.{u, u} (Type u) (Type u)`. -/
@[expose] def sumIdTypeWitness : OmegaCocontFunctor.{u, u} (Type u) (Type u) :=
  OmegaCocontFunctor.sumType (OmegaCocontFunctor.id (Type u)) (OmegaCocontFunctor.id (Type u))

/-- Definitional unfolding of `sumIdTypeWitness`. -/
theorem sumIdTypeWitness_def :
    sumIdTypeWitness.{u} =
      OmegaCocontFunctor.sumType (OmegaCocontFunctor.id (Type u))
        (OmegaCocontFunctor.id (Type u)) := rfl

/-- Positive witness: the squaring functor `X ↦ X × X` in
`OmegaCocontFunctor.{u, u} (Type u) (Type u)`. -/
@[expose] def prodIdTypeWitness : OmegaCocontFunctor.{u, u} (Type u) (Type u) :=
  OmegaCocontFunctor.prodType (OmegaCocontFunctor.id (Type u)) (OmegaCocontFunctor.id (Type u))

/-- Definitional unfolding of `prodIdTypeWitness`. -/
theorem prodIdTypeWitness_def :
    prodIdTypeWitness.{u} =
      OmegaCocontFunctor.prodType (OmegaCocontFunctor.id (Type u))
        (OmegaCocontFunctor.id (Type u)) := rfl

end OmegaCocontFunctor

end Witnesses

end CategoryTheory
