module

public import PaperLib.CategoryTheory.Closed.LocallyCartesianClosed.Over
public import Mathlib.CategoryTheory.Limits.VanKampen

import PaperLib.CategoryTheory.FiberedCategory.BeckChevalley
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Monad.Limits

/-!
# Universal Colimits via Slice Base Change and Left-Exact Reflective Localizations

This module develops the slice base-change theory, left-exact reflective permanence, and topos
versus non-distributive lattice separation witnesses for universal colimits at full
universe-polymorphic generality (`J : Type w`, `[Category.{w'} J]`, `C : Type u`,
`[Category.{v} C]`).

Given a diagram `F : J ⥤ C` and a cocone `c : Cocone F` with vertex `c.pt`, Mathlib's canonical
slice lift `c.toOver` is a cocone in `Over c.pt` over the canonical slice diagram
`c.toCostructuredArrow ⋙ CostructuredArrow.toOver F c.pt` with terminal vertex `Over.mk (𝟙 c.pt)`.
We establish:

1. **Universal colimits of a fixed shape (`CategoryTheory.HasUniversalColimitsOfShape`)**:
   the `Prop`-valued mixin extending `Limits.HasColimitsOfShape J C` by requiring every colimit
   cocone of shape `J` in `C` to satisfy `CategoryTheory.IsUniversalColimit`, together with its
   characterization `CategoryTheory.hasUniversalColimitsOfShape_iff` and colimit promotion
   `CategoryTheory.Limits.IsColimit.isUniversalColimit`.
2. **Single-cocone slice base-change characterizations**:
   for any cocone `c : Cocone F` admitting pullbacks along every morphism into `c.pt`, `c` is a
   universal colimit in `C` if and only if `(Over.pullback f ⋙ Over.forget T).mapCocone c.toOver`
   is colimiting in `C` for every `f : T ⟶ c.pt`
   (`CategoryTheory.isUniversalColimit_iff_forall_isColimit_forget_pullback_toOver`). Universality
   implies that `(Over.pullback f).mapCocone c.toOver` is colimiting in `Over T` and that
   `Over.pullback f` preserves the colimit of the slice lift diagram
   (`CategoryTheory.IsUniversalColimit.isColimitPullbackToOver`,
   `CategoryTheory.IsUniversalColimit.preservesColimit_pullback_toOver`), with full converse
   equivalences whenever `C` admits `J`-colimits or binary products
   (`CategoryTheory.isUniversalColimit_iff_preservesColimit_pullback_toOver`,
   `CategoryTheory.isUniversalColimit_iff_preservesColimit_pullback_toOver_of_hasBinaryProducts`).
3. **Global slice base-change equivalence**:
   for `C` with pullbacks and colimits of shape `J`, `HasUniversalColimitsOfShape J C` holds if and
   only if `Over.pullback f : Over S ⥤ Over T` preserves colimits of shape `J` for every morphism
   `f : T ⟶ S`
   (`CategoryTheory.hasUniversalColimitsOfShape_iff_forall_preservesColimitsOfShape_pullback`,
   `CategoryTheory.Over.preservesColimitsOfShape_pullback_of_hasUniversalColimitsOfShape`).
4. **Left-exact reflective permanence**:
   for a reflective adjunction `adj : L ⊣ i` (`[i.Full] [i.Faithful]`) on a category `C` with
   pullbacks whose reflector `L` preserves pullbacks, `L` maps universal colimit cocones under
   `F ⋙ i` to universal colimit cocones in `D` both directly and after counit precomposition to `F`
   (`CategoryTheory.IsUniversalColimit.map_leftExact_reflective`,
   `CategoryTheory.IsUniversalColimit.map_leftExact_reflective_counit`), and transfers both
   `HasPullbacks` and `HasUniversalColimitsOfShape J` from `C` to `D`
   (`CategoryTheory.HasUniversalColimitsOfShape.of_leftExact_reflective`).
5. **Topos realization in `Type u` and failure in the modular diamond lattice $M_3$**:
   explicit dependent-product pushforward `CategoryTheory.Types.overPushforward f` right adjoint to
   `Over.pullback f` (`CategoryTheory.Types.overPullbackPushforwardAdj`), proving that
   `Over.pullback f` in `Type u` preserves colimits of all shapes and that `Type u` has universal
   colimits of every shape admitting colimits
   (`CategoryTheory.Types.instHasUniversalColimitsOfShape`,
   `CategoryTheory.exists_nontrivial_hasUniversalColimitsOfShape`); contrasted with the 5-element
   modular non-distributive diamond lattice `PaperLib.CategoryTheory.DiamondLattice` ($M_3$),
   which is nontrivial and admits all pullbacks and binary coproducts yet fails to have universal
   binary coproducts (`CategoryTheory.not_hasUniversalColimitsOfShape_walkingPair_diamondLattice`,
   `CategoryTheory.exists_nontrivial_not_hasUniversalColimitsOfShape`).

## Main declarations

- `CategoryTheory.Limits.Cocone.sliceDiagram`, `CategoryTheory.Limits.Cocone.sliceDiagram_def`,
  `CategoryTheory.Limits.Cocone.sliceDiagram_obj_left`,
  `CategoryTheory.Limits.Cocone.sliceDiagram_obj_hom`,
  `CategoryTheory.Limits.Cocone.sliceDiagram_map_left`: canonical slice diagram
  `c.toCostructuredArrow ⋙ CostructuredArrow.toOver F c.pt` underlying `c.toOver`.
- `CategoryTheory.HasUniversalColimitsOfShape`,
  `CategoryTheory.Limits.IsColimit.isUniversalColimit`,
  `CategoryTheory.hasUniversalColimitsOfShape_iff`: shape-global universal colimit mixin and its
  characterization.
- `CategoryTheory.IsUniversalColimit.isColimitForgetPullbackToOver`,
  `CategoryTheory.isUniversalColimit_iff_forall_isColimit_forget_pullback_toOver`,
  `CategoryTheory.IsUniversalColimit.isColimitPullbackToOver`,
  `CategoryTheory.IsUniversalColimit.preservesColimit_pullback_toOver`,
  `CategoryTheory.isUniversalColimit_iff_preservesColimit_pullback_toOver`,
  `CategoryTheory.isUniversalColimit_iff_preservesColimit_pullback_toOver_of_hasBinaryProducts`:
  single-cocone slice base-change characterizations of universal colimit cocones.
- `CategoryTheory.Over.preservesColimitsOfShape_pullback_of_hasUniversalColimitsOfShape`,
  `CategoryTheory.hasUniversalColimitsOfShape_iff_forall_preservesColimitsOfShape_pullback`:
  global equivalence between `HasUniversalColimitsOfShape J C` and `J`-colimit preservation by all
  slice pullback functors `Over.pullback f`.
- `CategoryTheory.reflectiveCounitWhiskerIso`,
  `CategoryTheory.reflectiveCocone`,
  `CategoryTheory.IsUniversalColimit.map_leftExact_reflective`,
  `CategoryTheory.IsUniversalColimit.map_leftExact_reflective_counit`,
  `CategoryTheory.HasUniversalColimitsOfShape.hasPullbacks_of_reflective`,
  `CategoryTheory.HasUniversalColimitsOfShape.of_leftExact_reflective`,
  `CategoryTheory.HasUniversalColimitsOfShape.hasPullbacks_and_of_leftExact_reflective`:
  unconditional permanence of universal colimits across left-exact reflective localizations.
- `CategoryTheory.Types.OverPushforwardObj`,
  `CategoryTheory.Types.overPushforward`,
  `CategoryTheory.Types.overPullbackPushforwardAdj`,
  `CategoryTheory.Types.instIsLeftAdjointOverPullback`,
  `CategoryTheory.Types.instPreservesColimitsOfSizeOverPullback`,
  `CategoryTheory.Types.instHasUniversalColimitsOfShape`,
  `CategoryTheory.exists_nontrivial_hasUniversalColimitsOfShape`: dependent-product right adjoint to
  `Over.pullback f` in `Type u`, universal colimits of all available shapes in `Type u`, and
  positive `[Nontrivial]` witness.
- `CategoryTheory.instBoundedOrderDiamondLattice`,
  `CategoryTheory.instHasPullbacksDiamondLattice`,
  `CategoryTheory.instHasBinaryCoproductsDiamondLattice`,
  `CategoryTheory.exists_isColimit_not_isUniversalColimit_diamondLattice`,
  `CategoryTheory.not_hasUniversalColimitsOfShape_walkingPair_diamondLattice`,
  `CategoryTheory.exists_nontrivial_not_hasUniversalColimitsOfShape`: non-distributive modular
  diamond lattice $M_3$ separation witness and `[Nontrivial]` negative witness.
-/

public section

namespace CategoryTheory

open Category Limits ConcreteCategory

universe w' w v v₂ u u₂

/-! ### 1. Canonical Slice Lift Bridges and Universal Colimits of a Fixed Shape -/

section SliceLiftAndClass

variable {J : Type w} [Category.{w'} J] {C : Type u} [Category.{v} C]

/-- The canonical slice diagram `J ⥤ Over c.pt` associated to a cocone `c : Cocone F` in `C`,
sending each `j : J` to `(F.obj j, c.ι.app j)` via Mathlib's
`c.toCostructuredArrow ⋙ CostructuredArrow.toOver F c.pt` (the domain of `c.toOver`). -/
abbrev Limits.Cocone.sliceDiagram {F : J ⥤ C} (c : Cocone F) : J ⥤ Over c.pt :=
  c.toCostructuredArrow ⋙ CostructuredArrow.toOver F c.pt

/-- Definitional formula for `Cocone.sliceDiagram`. -/
theorem Limits.Cocone.sliceDiagram_def {F : J ⥤ C} (c : Cocone F) :
    c.sliceDiagram = c.toCostructuredArrow ⋙ CostructuredArrow.toOver F c.pt :=
  rfl

/-- At each object `j : J`, the underlying object in `C` of `c.sliceDiagram.obj j` is `F.obj j`. -/
lemma Limits.Cocone.sliceDiagram_obj_left {F : J ⥤ C} (c : Cocone F) (j : J) :
    (c.sliceDiagram.obj j).left = F.obj j :=
  rfl

/-- At each object `j : J`, the structure morphism of `c.sliceDiagram.obj j` over `c.pt` is the
cocone leg `c.ι.app j`. -/
lemma Limits.Cocone.sliceDiagram_obj_hom {F : J ⥤ C} (c : Cocone F) (j : J) :
    (c.sliceDiagram.obj j).hom = c.ι.app j :=
  rfl

/-- On morphisms `φ : i ⟶ j` in `J`, `c.sliceDiagram.map φ` has underlying arrow `F.map φ`. -/
lemma Limits.Cocone.sliceDiagram_map_left {F : J ⥤ C} (c : Cocone F) {i j : J} (φ : i ⟶ j) :
    (c.sliceDiagram.map φ).left = F.map φ :=
  rfl

/-- The underlying object in `C` of the terminal vertex of `c.toOver` is `c.pt`. -/
@[simp, grind =]
lemma Limits.Cocone.toOver_pt_left {F : J ⥤ C} (c : Cocone F) :
    c.toOver.pt.left = c.pt :=
  rfl

/-- The structure morphism of the terminal vertex of `c.toOver` is `𝟙 c.pt`. -/
@[simp, grind =]
lemma Limits.Cocone.toOver_pt_hom {F : J ⥤ C} (c : Cocone F) :
    c.toOver.pt.hom = 𝟙 c.pt :=
  rfl

/-- Each coprojection leg of `c.toOver` has underlying arrow `c.ι.app j` in `C`. -/
@[simp, grind =]
lemma Limits.Cocone.toOver_ι_app_left {F : J ⥤ C} (c : Cocone F) (j : J) :
    (c.toOver.ι.app j).left = c.ι.app j :=
  rfl

/-- A category `C` has universal colimits of shape `J` if `C` admits colimits of shape `J` and
every colimit cocone `c : Cocone F` over a diagram `F : J ⥤ C` is a universal colimit
(`IsUniversalColimit c`). -/
class HasUniversalColimitsOfShape (J : Type w) [Category.{w'} J] (C : Type u) [Category.{v} C] :
    Prop extends HasColimitsOfShape J C where
  /-- Every colimit cocone over a diagram `J ⥤ C` is stable under pullback. -/
  isUniversalColimit_of_isColimit :
    ∀ {F : J ⥤ C} {c : Cocone F}, IsColimit c → IsUniversalColimit c

/-- In a category with universal colimits of shape `J`, every colimit cocone over a diagram
`F : J ⥤ C` is a universal colimit. -/
theorem Limits.IsColimit.isUniversalColimit [HasUniversalColimitsOfShape J C]
    {F : J ⥤ C} {c : Cocone F} (hc : IsColimit c) : IsUniversalColimit c :=
  HasUniversalColimitsOfShape.isUniversalColimit_of_isColimit hc

/-- Logical characterization of `HasUniversalColimitsOfShape J C` as existence of `J`-colimits
together with universality of all colimit cocones of shape `J`. -/
@[grind =]
theorem hasUniversalColimitsOfShape_iff :
    HasUniversalColimitsOfShape J C ↔
      HasColimitsOfShape J C ∧
        ∀ ⦃F : J ⥤ C⦄ (c : Cocone F), IsColimit c → IsUniversalColimit c :=
  ⟨fun h ↦ ⟨h.toHasColimitsOfShape, fun _ _ hc ↦ hc.isUniversalColimit⟩,
   fun ⟨hcolim, huniv⟩ ↦
     { toHasColimitsOfShape := hcolim
       isUniversalColimit_of_isColimit := fun hc ↦ huniv _ hc }⟩

end SliceLiftAndClass

/-! ### 2. Single-Cocone Slice Base-Change Characterizations -/

section SingleCoconeBaseChange

variable {J : Type w} [Category.{w'} J] {C : Type u} [Category.{v} C]

/-- Isomorphism `((Over.pullback f).obj (Over.mk (𝟙 S))).left ≅ T` given by the second pullback
projection along the identity structure morphism `𝟙 S`. -/
private noncomputable def overPullbackMkIdIso {S T : C} (f : T ⟶ S) [HasPullbacksAlong f] :
    ((Over.pullback f).obj (Over.mk (𝟙 S))).left ≅ T where
  hom := pullback.snd (Over.mk (𝟙 S)).hom f
  inv := pullback.lift f (𝟙 T) (by simp)
  hom_inv_id := by
    apply pullback.hom_ext
    · simp [← pullback.condition]
    · simp
  inv_hom_id := by simp

/-- If `c : Cocone F` is a universal colimit in `C` and `C` admits pullbacks along `f : T ⟶ c.pt`,
then the forgotten base-change cocone `(Over.pullback f ⋙ Over.forget T).mapCocone c.toOver` is a
colimit cocone in `C`. -/
noncomputable def IsUniversalColimit.isColimitForgetPullbackToOver
    {F : J ⥤ C} {c : Cocone F} (hc : IsUniversalColimit c)
    {T : C} (f : T ⟶ c.pt) [HasPullbacksAlong f] :
    IsColimit ((Over.pullback f ⋙ Over.forget T).mapCocone c.toOver) := by
  let S := c.toCostructuredArrow ⋙ CostructuredArrow.toOver F c.pt
  let G := S ⋙ (Over.pullback f ⋙ Over.forget T)
  let c₀ : Cocone G := (Over.pullback f ⋙ Over.forget T).mapCocone c.toOver
  let ePt : c₀.pt ≅ T := overPullbackMkIdIso f
  let c' : Cocone G :=
    { pt := T
      ι :=
        { app := fun j ↦ ((Over.pullback f).obj (S.obj j)).hom
          naturality := fun i j φ ↦ by simp [G] } }
  let ec : c₀ ≅ c' := Cocone.ext ePt (fun j ↦
    Over.w ((Over.pullback f).map (c.toOver.ι.app j)))
  let α : G ⟶ F :=
    { app := fun j ↦ pullback.fst (S.obj j).hom f
      naturality := fun i j φ ↦
        pullback.lift_fst
          (f := (S.obj j).hom) (g := f)
          (pullback.fst (S.obj i).hom f ≫ (S.map φ).left)
          (pullback.snd (S.obj i).hom f)
          (by simp [pullback.condition]) }
  have hcomm : α ≫ c.ι = c'.ι ≫ (Functor.const J).map f := by
    ext j
    exact pullback.condition (f := (S.obj j).hom) (g := f)
  have hα : NatTrans.Equifibered α := fun i j φ ↦
    Over.isPullback_pullback_map_left f (S.map φ)
  have hpb : ∀ j : J, IsPullback (c'.ι.app j) (α.app j) f (c.ι.app j) := fun j ↦
    (IsPullback.of_hasPullback (S.obj j).hom f).flip
  exact IsColimit.ofIsoColimit (hc c' α f hcomm hα hpb).some ec.symm

/-- Transports the colimit structure of `(Over.pullback f ⋙ Over.forget c'.pt).mapCocone c.toOver`
to any pullback cocone `c' : Cocone F'` along `f : c'.pt ⟶ c.pt`. -/
private noncomputable def isColimitOfForgetPullbackToOver
    {F : J ⥤ C} {c : Cocone F} {F' : J ⥤ C} (c' : Cocone F') (α : F' ⟶ F) (f : c'.pt ⟶ c.pt)
    [HasPullbacksAlong f]
    (hpb : ∀ j : J, IsPullback (c'.ι.app j) (α.app j) f (c.ι.app j))
    (hc₀ : IsColimit ((Over.pullback f ⋙ Over.forget c'.pt).mapCocone c.toOver)) :
    IsColimit c' := by
  let S := c.toCostructuredArrow ⋙ CostructuredArrow.toOver F c.pt
  have hsq : ∀ j : J, IsPullback (α.app j) (c'.ι.app j) (c.ι.app j) f := fun j ↦ (hpb j).flip
  let θObj : ∀ j : J, F'.obj j ≅ (S ⋙ (Over.pullback f ⋙ Over.forget c'.pt)).obj j :=
    fun j ↦ (hsq j).isoPullback
  let θ : F' ≅ S ⋙ (Over.pullback f ⋙ Over.forget c'.pt) :=
    NatIso.ofComponents θObj (fun {i j} φ ↦ by
      apply pullback.hom_ext
      · have hfst : (((Over.pullback f).map (S.map φ)).left) ≫ pullback.fst (S.obj j).hom f =
            pullback.fst (S.obj i).hom f ≫ (S.map φ).left :=
          pullback.lift_fst _ _ _
        have h1 : (F'.map φ ≫ (θObj j).hom) ≫ pullback.fst (S.obj j).hom f =
            F'.map φ ≫ α.app j := by
          rw [Category.assoc]
          exact congrArg (F'.map φ ≫ ·) (hsq j).isoPullback_hom_fst
        have h2 : ((θObj i).hom ≫ ((Over.pullback f).map (S.map φ)).left) ≫
            pullback.fst (S.obj j).hom f = α.app i ≫ F.map φ := by
          rw [Category.assoc, hfst, ← Category.assoc]
          exact congrArg (· ≫ F.map φ) (hsq i).isoPullback_hom_fst
        exact h1.trans ((α.naturality φ).trans h2.symm)
      · have hsnd : (((Over.pullback f).map (S.map φ)).left) ≫ pullback.snd (S.obj j).hom f =
            pullback.snd (S.obj i).hom f :=
          pullback.lift_snd _ _ _
        have h1 : (F'.map φ ≫ (θObj j).hom) ≫ pullback.snd (S.obj j).hom f =
            F'.map φ ≫ c'.ι.app j := by
          rw [Category.assoc]
          exact congrArg (F'.map φ ≫ ·) (hsq j).isoPullback_hom_snd
        have h2 : ((θObj i).hom ≫ ((Over.pullback f).map (S.map φ)).left) ≫
            pullback.snd (S.obj j).hom f = c'.ι.app i := by
          rw [Category.assoc, hsnd]
          exact (hsq i).isoPullback_hom_snd
        exact h1.trans ((c'.w φ).trans h2.symm))
  let ePt : ((Over.pullback f ⋙ Over.forget c'.pt).mapCocone c.toOver).pt ≅ c'.pt :=
    overPullbackMkIdIso f
  let hc₁ : IsColimit ((Cocone.precompose θ.hom).obj
      ((Over.pullback f ⋙ Over.forget c'.pt).mapCocone c.toOver)) :=
    (IsColimit.precomposeHomEquiv θ _).symm hc₀
  refine IsColimit.ofIsoColimit hc₁ (Cocone.ext ePt fun j ↦ ?_)
  change ((θObj j).hom ≫ ((Over.pullback f).map (c.toOver.ι.app j)).left) ≫
      ePt.hom = c'.ι.app j
  rw [Category.assoc]
  exact (congrArg ((θObj j).hom ≫ ·)
    (Over.w ((Over.pullback f).map (c.toOver.ι.app j)))).trans (hsq j).isoPullback_hom_snd

/-- Slice base-change characterization of universal colimit cocones: assuming pullbacks exist in `C`
along every morphism into `c.pt`, `c` is a universal colimit in `C` if and only if for every object
`T : C` and morphism `f : T ⟶ c.pt`, the forgotten base-change cocone
`(Over.pullback f ⋙ Over.forget T).mapCocone c.toOver` is a colimit cocone in `C`. -/
theorem isUniversalColimit_iff_forall_isColimit_forget_pullback_toOver
    {F : J ⥤ C} (c : Cocone F) [hp : ∀ {T : C} (f : T ⟶ c.pt), HasPullbacksAlong f] :
    IsUniversalColimit c ↔
      ∀ ⦃T : C⦄ (f : T ⟶ c.pt),
        Nonempty (IsColimit ((Over.pullback f ⋙ Over.forget T).mapCocone c.toOver)) := by
  refine ⟨fun hc T f ↦ ?_, fun H F' c' α f _ _ hpb ↦ ?_⟩
  · have : HasPullbacksAlong f := hp f
    exact ⟨hc.isColimitForgetPullbackToOver f⟩
  · have : HasPullbacksAlong f := hp f
    exact ⟨isColimitOfForgetPullbackToOver c' α f hpb (H f).some⟩

/-- Specialization of `isUniversalColimit_iff_forall_isColimit_forget_pullback_toOver` to a category
`C` admitting all pullbacks. -/
theorem isUniversalColimit_iff_forall_isColimit_forget_pullback_toOver_of_hasPullbacks
    [HasPullbacks C] {F : J ⥤ C} (c : Cocone F) :
    IsUniversalColimit c ↔
      ∀ ⦃T : C⦄ (f : T ⟶ c.pt),
        Nonempty (IsColimit ((Over.pullback f ⋙ Over.forget T).mapCocone c.toOver)) :=
  isUniversalColimit_iff_forall_isColimit_forget_pullback_toOver c

/-- If `c : Cocone F` is a universal colimit in `C` and pullbacks exist along `f : T ⟶ c.pt`, then
`(Over.pullback f).mapCocone c.toOver` is a colimit cocone in the slice category `Over T`. -/
noncomputable def IsUniversalColimit.isColimitPullbackToOver
    {F : J ⥤ C} {c : Cocone F} (hc : IsUniversalColimit c)
    {T : C} (f : T ⟶ c.pt) [HasPullbacksAlong f] :
    IsColimit ((Over.pullback f).mapCocone c.toOver) :=
  isColimitOfReflects (Over.forget T) (hc.isColimitForgetPullbackToOver f)

/-- If `c : Cocone F` is a universal colimit in `C` and pullbacks exist along `f : T ⟶ c.pt`, then
`Over.pullback f : Over c.pt ⥤ Over T` preserves the colimit of the canonical slice diagram
`c.toCostructuredArrow ⋙ CostructuredArrow.toOver F c.pt`. -/
theorem IsUniversalColimit.preservesColimit_pullback_toOver
    {F : J ⥤ C} {c : Cocone F} (hc : IsUniversalColimit c)
    {T : C} (f : T ⟶ c.pt) [HasPullbacksAlong f] :
    PreservesColimit (c.toCostructuredArrow ⋙ CostructuredArrow.toOver F c.pt)
      (Over.pullback f) :=
  preservesColimit_of_preserves_colimit_cocone (Over.isColimitToOver hc.isColimit)
    (hc.isColimitPullbackToOver f)

/-- When `C` admits colimits of shape `J` and pullbacks along every morphism into `c.pt`, a cocone
`c : Cocone F` is a universal colimit in `C` if and only if `c` is a colimit cocone in `C` and
`Over.pullback f` preserves the colimit of `c.toCostructuredArrow ⋙ CostructuredArrow.toOver F c.pt`
for every morphism `f : T ⟶ c.pt`. -/
theorem isUniversalColimit_iff_preservesColimit_pullback_toOver
    {F : J ⥤ C} (c : Cocone F) [HasColimitsOfShape J C]
    [hp : ∀ {T : C} (f : T ⟶ c.pt), HasPullbacksAlong f] :
    IsUniversalColimit c ↔
      Nonempty (IsColimit c) ∧
        ∀ ⦃T : C⦄ (f : T ⟶ c.pt),
          PreservesColimit (c.toCostructuredArrow ⋙ CostructuredArrow.toOver F c.pt)
            (Over.pullback f) := by
  refine ⟨fun hc ↦ ⟨⟨hc.isColimit⟩, fun T f ↦ ?_⟩, ?_⟩
  · have : HasPullbacksAlong f := hp f
    exact hc.preservesColimit_pullback_toOver f
  · rintro ⟨⟨hc⟩, hpres⟩
    rw [isUniversalColimit_iff_forall_isColimit_forget_pullback_toOver]
    intro T f
    have : HasPullbacksAlong f := hp f
    have : PreservesColimit (c.toCostructuredArrow ⋙ CostructuredArrow.toOver F c.pt)
        (Over.pullback f) := hpres f
    exact ⟨isColimitOfPreserves (Over.forget T)
      (isColimitOfPreserves (Over.pullback f) (Over.isColimitToOver hc))⟩

/-- When `C` admits binary products (so `Over.forget T` is a left adjoint) and pullbacks along every
morphism into `c.pt`, a cocone `c : Cocone F` is a universal colimit in `C` if and only if `c` is a
colimit cocone in `C` and `Over.pullback f` preserves the colimit of
`c.toCostructuredArrow ⋙ CostructuredArrow.toOver F c.pt` for every morphism `f : T ⟶ c.pt`. -/
theorem isUniversalColimit_iff_preservesColimit_pullback_toOver_of_hasBinaryProducts
    {F : J ⥤ C} (c : Cocone F) [HasBinaryProducts C]
    [hp : ∀ {T : C} (f : T ⟶ c.pt), HasPullbacksAlong f] :
    IsUniversalColimit c ↔
      Nonempty (IsColimit c) ∧
        ∀ ⦃T : C⦄ (f : T ⟶ c.pt),
          PreservesColimit (c.toCostructuredArrow ⋙ CostructuredArrow.toOver F c.pt)
            (Over.pullback f) := by
  refine ⟨fun hc ↦ ⟨⟨hc.isColimit⟩, fun T f ↦ ?_⟩, ?_⟩
  · have : HasPullbacksAlong f := hp f
    exact hc.preservesColimit_pullback_toOver f
  · rintro ⟨⟨hc⟩, hpres⟩
    rw [isUniversalColimit_iff_forall_isColimit_forget_pullback_toOver]
    intro T f
    have : HasPullbacksAlong f := hp f
    have : PreservesColimit (c.toCostructuredArrow ⋙ CostructuredArrow.toOver F c.pt)
        (Over.pullback f) := hpres f
    have : PreservesColimitsOfSize.{w', w} (Over.forget T) :=
      (Over.forgetAdjStar T).leftAdjoint_preservesColimits
    exact ⟨isColimitOfPreserves (Over.forget T)
      (isColimitOfPreserves (Over.pullback f) (Over.isColimitToOver hc))⟩

end SingleCoconeBaseChange

/-! ### 3. Global Equivalence for Categories with Universal Colimits of Shape `J` -/

section GlobalSliceEquivalence

variable {J : Type w} [Category.{w'} J] {C : Type u} [Category.{v} C]

/-- Given a diagram `G : J ⥤ Over S` and a cocone `d : Cocone G`, `G` factors up to canonical
natural isomorphism through postcomposition along `d.pt.hom` applied to the canonical slice diagram
of `(Over.forget S).mapCocone d`. -/
private def overDiagramFactorIso {S : C} {G : J ⥤ Over S} (d : Cocone G) :
    ((Over.forget S).mapCocone d).sliceDiagram ⋙ Over.map d.pt.hom ≅ G :=
  NatIso.ofComponents
    (fun j ↦ Over.isoMk (Iso.refl (G.obj j).left) (by
      change 𝟙 (G.obj j).left ≫ (G.obj j).hom = (d.ι.app j).left ≫ d.pt.hom
      rw [Category.id_comp]
      exact (Over.w (d.ι.app j)).symm))
    (fun {i j} φ ↦ by
      ext
      change (G.map φ).left ≫ 𝟙 (G.obj j).left = 𝟙 (G.obj i).left ≫ (G.map φ).left
      rw [Category.comp_id, Category.id_comp])

/-- In a category `C` with pullbacks and universal colimits of shape `J`, every slice base-change
functor `Over.pullback f : Over S ⥤ Over T` preserves colimits of shape `J`. -/
theorem Over.preservesColimitsOfShape_pullback_of_hasUniversalColimitsOfShape
    [HasPullbacks C] [HasUniversalColimitsOfShape J C] {T S : C} (f : T ⟶ S) :
    PreservesColimitsOfShape J (Over.pullback f) where
  preservesColimit {G} := ⟨fun {d} hd ↦ ⟨by
    let c : Cocone (G ⋙ Over.forget S) := (Over.forget S).mapCocone d
    have hc : IsColimit c := isColimitOfPreserves (Over.forget S) hd
    have hcu : IsUniversalColimit c := hc.isUniversalColimit
    let p : c.pt ⟶ S := d.pt.hom
    let S₀ := c.sliceDiagram
    let eG : S₀ ⋙ Over.map p ≅ G := overDiagramFactorIso d
    have _ : PreservesColimitsOfSize.{w', w} (Over.map (pullback.snd p f)) :=
      (Over.mapPullbackAdj (pullback.snd p f)).leftAdjoint_preservesColimits
    have _ : PreservesColimit S₀ (Over.pullback (pullback.fst p f)) :=
      hcu.preservesColimit_pullback_toOver (pullback.fst p f)
    have hsq : IsPullback (pullback.fst p f) (pullback.snd p f) p f :=
      IsPullback.of_hasPullback p f
    let eBC : Over.pullback (pullback.fst p f) ⋙ Over.map (pullback.snd p f) ≅
        Over.map p ⋙ Over.pullback f :=
      PaperLib.CategoryTheory.Over.beckChevalleyNatIso hsq
    have _ : PreservesColimit S₀ (Over.map p ⋙ Over.pullback f) :=
      preservesColimit_of_natIso S₀ eBC
    have hd_pb : IsColimit ((Over.map p ⋙ Over.pullback f).mapCocone c.toOver) :=
      isColimitOfPreserves (Over.map p ⋙ Over.pullback f) (Over.isColimitToOver hc)
    let ePtOver : ((Over.map p).mapCocone c.toOver).pt ≅ d.pt :=
      Over.isoMk (Iso.refl d.pt.left) (by
        change 𝟙 d.pt.left ≫ d.pt.hom = 𝟙 d.pt.left ≫ d.pt.hom
        rfl)
    let ed : (Over.map p ⋙ Over.pullback f).mapCocone c.toOver ≅
        (Cocone.precompose (Functor.whiskerRight eG.hom (Over.pullback f))).obj
          ((Over.pullback f).mapCocone d) :=
      Cocone.ext ((Over.pullback f).mapIso ePtOver) (fun j ↦ by
        have hmor : ((Over.map p).mapCocone c.toOver).ι.app j ≫ ePtOver.hom =
            eG.hom.app j ≫ d.ι.app j := by
          apply Over.OverMorphism.ext
          exact (Category.comp_id (d.ι.app j).left).trans (Category.id_comp (d.ι.app j).left).symm
        change (Over.pullback f).map (((Over.map p).mapCocone c.toOver).ι.app j) ≫
            (Over.pullback f).map ePtOver.hom =
          (Over.pullback f).map (eG.hom.app j) ≫ (Over.pullback f).map (d.ι.app j)
        rw [← (Over.pullback f).map_comp, ← (Over.pullback f).map_comp, hmor])
    exact (IsColimit.precomposeHomEquiv (Functor.isoWhiskerRight eG (Over.pullback f))
      ((Over.pullback f).mapCocone d)) (IsColimit.ofIsoColimit hd_pb ed)⟩⟩

/-- Global slice base-change characterization: a category `C` with pullbacks and colimits of shape
`J` has universal colimits of shape `J` if and only if for every morphism `f : T ⟶ S` in `C`, the
slice base-change functor `Over.pullback f : Over S ⥤ Over T` preserves colimits of shape `J`. -/
theorem hasUniversalColimitsOfShape_iff_forall_preservesColimitsOfShape_pullback
    [HasPullbacks C] [HasColimitsOfShape J C] :
    HasUniversalColimitsOfShape J C ↔
      ∀ ⦃T S : C⦄ (f : T ⟶ S), PreservesColimitsOfShape J (Over.pullback f) := by
  refine ⟨fun _ _ _ f ↦ Over.preservesColimitsOfShape_pullback_of_hasUniversalColimitsOfShape f,
    fun h ↦ ⟨fun {F c} hc ↦ ?_⟩⟩
  rw [isUniversalColimit_iff_preservesColimit_pullback_toOver]
  refine ⟨⟨hc⟩, fun T f ↦ ?_⟩
  have := h f
  infer_instance

end GlobalSliceEquivalence

/-! ### 4. Permanence under Left-Exact Reflective Localizations -/

section LeftExactReflective

variable {J : Type w} [Category.{w'} J]
variable {C : Type u} [Category.{v} C] {D : Type u₂} [Category.{v₂} D]

/-- The natural isomorphism `(F ⋙ i) ⋙ L ≅ F` induced by the counit isomorphism `i ⋙ L ≅ 𝟭 D`
of a reflective adjunction `adj : L ⊣ i` (`[i.Full] [i.Faithful]`). -/
@[expose]
noncomputable def reflectiveCounitWhiskerIso
    {L : C ⥤ D} {i : D ⥤ C} (adj : L ⊣ i) [i.Full] [i.Faithful] (F : J ⥤ D) :
    (F ⋙ i) ⋙ L ≅ F :=
  Functor.associator F i L ≪≫ Functor.isoWhiskerLeft F (asIso adj.counit) ≪≫ F.rightUnitor

/-- Definitional formula for `reflectiveCounitWhiskerIso`. -/
theorem reflectiveCounitWhiskerIso_def
    {L : C ⥤ D} {i : D ⥤ C} (adj : L ⊣ i) [i.Full] [i.Faithful] (F : J ⥤ D) :
    reflectiveCounitWhiskerIso adj F =
      Functor.associator F i L ≪≫ Functor.isoWhiskerLeft F (asIso adj.counit) ≪≫ F.rightUnitor :=
  rfl

/-- Forward component of `reflectiveCounitWhiskerIso` at `j : J`. -/
@[simp, grind =]
lemma reflectiveCounitWhiskerIso_hom_app
    {L : C ⥤ D} {i : D ⥤ C} (adj : L ⊣ i) [i.Full] [i.Faithful] (F : J ⥤ D) (j : J) :
    (reflectiveCounitWhiskerIso adj F).hom.app j = adj.counit.app (F.obj j) := by
  simp [reflectiveCounitWhiskerIso]

/-- Inverse component of `reflectiveCounitWhiskerIso` at `j : J`. -/
@[simp, grind =]
lemma reflectiveCounitWhiskerIso_inv_app
    {L : C ⥤ D} {i : D ⥤ C} (adj : L ⊣ i) [i.Full] [i.Faithful] (F : J ⥤ D) (j : J) :
    (reflectiveCounitWhiskerIso adj F).inv.app j = inv (adj.counit.app (F.obj j)) := by
  simp [reflectiveCounitWhiskerIso]

/-- Given a reflective adjunction `adj : L ⊣ i` (`[i.Full] [i.Faithful]`) and a cocone
`c : Cocone (F ⋙ i)` in `C`, the reflected cocone under `F` in `D` obtained by precomposing
`L.mapCocone c` with `(reflectiveCounitWhiskerIso adj F).inv`. -/
@[expose]
noncomputable def reflectiveCocone
    {L : C ⥤ D} {i : D ⥤ C} (adj : L ⊣ i) [i.Full] [i.Faithful]
    {F : J ⥤ D} (c : Cocone (F ⋙ i)) : Cocone F :=
  (Cocone.precompose (reflectiveCounitWhiskerIso adj F).inv).obj (L.mapCocone c)

/-- Definitional formula for `reflectiveCocone`. -/
theorem reflectiveCocone_def
    {L : C ⥤ D} {i : D ⥤ C} (adj : L ⊣ i) [i.Full] [i.Faithful]
    {F : J ⥤ D} (c : Cocone (F ⋙ i)) :
    reflectiveCocone adj c =
      (Cocone.precompose (reflectiveCounitWhiskerIso adj F).inv).obj (L.mapCocone c) :=
  rfl

/-- Cocone vertex of `reflectiveCocone adj c`. -/
@[simp, grind =]
lemma reflectiveCocone_pt
    {L : C ⥤ D} {i : D ⥤ C} (adj : L ⊣ i) [i.Full] [i.Faithful]
    {F : J ⥤ D} (c : Cocone (F ⋙ i)) :
    (reflectiveCocone adj c).pt = L.obj c.pt :=
  rfl

/-- Coprojection leg of `reflectiveCocone adj c` at `j : J`. -/
@[simp, grind =]
lemma reflectiveCocone_ι_app
    {L : C ⥤ D} {i : D ⥤ C} (adj : L ⊣ i) [i.Full] [i.Faithful]
    {F : J ⥤ D} (c : Cocone (F ⋙ i)) (j : J) :
    (reflectiveCocone adj c).ι.app j = inv (adj.counit.app (F.obj j)) ≫ L.map (c.ι.app j) := by
  simp [reflectiveCocone]

/-- Let `adj : L ⊣ i` be a reflective adjunction (`[i.Full] [i.Faithful]`) on a category `C` with
pullbacks whose reflector `L` preserves pullbacks. Then for every diagram `F : J ⥤ D` and every
universal colimit cocone `c : Cocone (F ⋙ i)` in `C`, the reflected cocone `L.mapCocone c` is a
universal colimit in `D`. -/
theorem IsUniversalColimit.map_leftExact_reflective
    {L : C ⥤ D} {i : D ⥤ C} (adj : L ⊣ i) [i.Full] [i.Faithful]
    [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan L]
    {F : J ⥤ D} {c : Cocone (F ⋙ i)} (hc : IsUniversalColimit c) :
    IsUniversalColimit (L.mapCocone c) :=
  hc.map_reflective adj

/-- Under a pullback-preserving reflective adjunction `adj : L ⊣ i` (`[i.Full] [i.Faithful]`) on a
category `C` with pullbacks, if `c : Cocone (F ⋙ i)` is a universal colimit in `C`, then the
counit-precomposed cocone `reflectiveCocone adj c` under `F` is a universal colimit in `D`. -/
theorem IsUniversalColimit.map_leftExact_reflective_counit
    {L : C ⥤ D} {i : D ⥤ C} (adj : L ⊣ i) [i.Full] [i.Faithful]
    [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan L]
    {F : J ⥤ D} {c : Cocone (F ⋙ i)} (hc : IsUniversalColimit c) :
    IsUniversalColimit (reflectiveCocone adj c) :=
  (hc.map_leftExact_reflective adj).precompose_isIso (reflectiveCounitWhiskerIso adj F).inv

/-- Any reflective subcategory `D` of a category `C` with pullbacks admits all pullbacks. -/
theorem HasUniversalColimitsOfShape.hasPullbacks_of_reflective
    {L : C ⥤ D} {i : D ⥤ C} (adj : L ⊣ i) [i.Full] [i.Faithful] [HasPullbacks C] :
    HasPullbacks D := by
  let _ : Reflective i := { L := L, adj := adj }
  exact hasLimitsOfShape_of_reflective i

/-- Permanence of universal colimits of shape `J` across a pullback-preserving reflective
localization `adj : L ⊣ i` (`[i.Full] [i.Faithful]`): if `C` has pullbacks and universal colimits of
shape `J`, then `D` also has universal colimits of shape `J`. -/
theorem HasUniversalColimitsOfShape.of_leftExact_reflective
    {L : C ⥤ D} {i : D ⥤ C} (adj : L ⊣ i) [i.Full] [i.Faithful]
    [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan L]
    [HasUniversalColimitsOfShape J C] :
    HasUniversalColimitsOfShape J D := by
  let _ : Reflective i := { L := L, adj := adj }
  refine
    { toHasColimitsOfShape := hasColimitsOfShape_of_reflective i
      isUniversalColimit_of_isColimit := fun {F d} hd ↦ ?_ }
  let c₀ : Cocone (F ⋙ i) := colimit.cocone (F ⋙ i)
  have hc₀ : IsUniversalColimit c₀ := (colimit.isColimit (F ⋙ i)).isUniversalColimit
  have hd₀ : IsUniversalColimit (reflectiveCocone adj c₀) :=
    hc₀.map_leftExact_reflective_counit adj
  exact hd₀.of_iso (hd₀.isColimit.uniqueUpToIso hd)

/-- Combined conclusion for a pullback-preserving reflective localization `adj : L ⊣ i`
(`[i.Full] [i.Faithful]`): if `C` has pullbacks and universal colimits of shape `J`, then `D` has
both pullbacks and universal colimits of shape `J`. -/
theorem HasUniversalColimitsOfShape.hasPullbacks_and_of_leftExact_reflective
    {L : C ⥤ D} {i : D ⥤ C} (adj : L ⊣ i) [i.Full] [i.Faithful]
    [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan L]
    [HasUniversalColimitsOfShape J C] :
    HasPullbacks D ∧ HasUniversalColimitsOfShape J D :=
  ⟨HasUniversalColimitsOfShape.hasPullbacks_of_reflective adj,
   HasUniversalColimitsOfShape.of_leftExact_reflective adj⟩

end LeftExactReflective

/-! ### 5. Topos Realization in `Type u` and Non-Distributive Lattice Counterexample $M_3$ -/

section TypesUniversalColimits

/-- Type of fiberwise sections of `Y : Over T` over the fibers of a map `f : T ⟶ S` in `Type u`:
consists of a base point `base : S` together with a section `sec` lifting every `t : T` with
`f t = base` to a point `Y.left` over `t`. -/
structure Types.OverPushforwardObj {T S : Type u} (f : T ⟶ S) (Y : Over T) : Type u where
  /-- Base element in `S`. -/
  base : S
  /-- Fiberwise section assigning a point in `Y.left` to each element in the fiber over `base`. -/
  sec : (t : T) → f t = base → Y.left
  /-- Section condition `Y.hom (sec t ht) = t` on the fiber over `base`. -/
  hom_sec : ∀ (t : T) (ht : f t = base), Y.hom (sec t ht) = t

/-- Extensionality for `Types.OverPushforwardObj`: two fiberwise sections over `S` agree if their
base points agree and their sections evaluate to the same point on every fiber element. -/
@[ext]
lemma Types.OverPushforwardObj.ext {T S : Type u} {f : T ⟶ S} {Y : Over T}
    {p q : Types.OverPushforwardObj f Y}
    (hbase : p.base = q.base)
    (hsec : ∀ (t : T) (htp : f t = p.base) (htq : f t = q.base), p.sec t htp = q.sec t htq) :
    p = q := by
  cases p with
  | mk bp sp hp =>
    cases q with
    | mk bq sq hq =>
      dsimp at hbase
      subst hbase
      congr
      funext t ht
      exact hsec t ht ht

private lemma Types.OverPushforwardObj.sec_congr {T S : Type u} {f : T ⟶ S} {Y : Over T}
    {p q : Types.OverPushforwardObj f Y} (hpq : p = q) {t t' : T} (htt' : t = t')
    (htp : f t = p.base) (htq : f t' = q.base) :
    p.sec t htp = q.sec t' htq := by
  subst hpq; subst htt'; rfl

/-- Dependent product (pushforward) functor `Over T ⥤ Over S` in `Type u` sending `Y : Over T` to
its bundle of fiberwise sections `Types.OverPushforwardObj f Y` over `S`. -/
@[expose, simps! obj_left obj_hom map_left]
def Types.overPushforward {T S : Type u} (f : T ⟶ S) : Over T ⥤ Over S where
  obj Y := Over.mk (↾fun (p : Types.OverPushforwardObj f Y) ↦ p.base)
  map {Y Y'} g := Over.homMk
    (↾fun p ↦
      { base := p.base
        sec := fun t ht ↦ g.left (p.sec t ht)
        hom_sec := fun t ht ↦ by
          have hw : (g.left ≫ Y'.hom) (p.sec t ht) = Y.hom (p.sec t ht) :=
            congr_hom (Over.w g) (p.sec t ht)
          exact hw.trans (p.hom_sec t ht) })
    rfl

/-- Definitional formula for `(Types.overPushforward f).obj Y`. -/
theorem Types.overPushforward_obj_def {T S : Type u} (f : T ⟶ S) (Y : Over T) :
    (Types.overPushforward f).obj Y = Over.mk (↾fun (p : Types.OverPushforwardObj f Y) ↦ p.base) :=
  rfl

/-- Right adjunction `Over.pullback f ⊣ Types.overPushforward f` in `Type u`, exhibiting local
cartesian closure of `Type u` directly on `Over.pullback f`. -/
noncomputable def Types.overPullbackPushforwardAdj {T S : Type u} (f : T ⟶ S) :
    Over.pullback f ⊣ Types.overPushforward f :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        { toFun := fun u ↦ Over.homMk
            (↾fun x ↦
              { base := X.hom x
                sec := fun t ht ↦
                  u.left ((Types.pullbackIsoPullback X.hom f).inv ⟨(x, t), ht.symm⟩)
                hom_sec := fun t ht ↦ by
                  let pt : Types.PullbackObj X.hom f := ⟨(x, t), ht.symm⟩
                  let p : pullback X.hom f := (Types.pullbackIsoPullback X.hom f).inv pt
                  have hw : (u.left ≫ Y.hom) p = pullback.snd X.hom f p :=
                    congr_hom (Over.w u) p
                  have hsnd : ((Types.pullbackIsoPullback X.hom f).inv ≫
                      pullback.snd X.hom f) pt = t :=
                    congr_hom (Types.pullbackIsoPullback_inv_snd X.hom f) pt
                  exact hw.trans hsnd })
            rfl
          invFun := fun v ↦ Over.homMk
            (↾fun p ↦
              (v.left (pullback.fst X.hom f p)).sec (pullback.snd X.hom f p) (by
                have hv : (v.left ≫ ((Types.overPushforward f).obj Y).hom)
                    (pullback.fst X.hom f p) = X.hom (pullback.fst X.hom f p) :=
                  congr_hom (Over.w v) (pullback.fst X.hom f p)
                have hp : (pullback.fst X.hom f ≫ X.hom) p = (pullback.snd X.hom f ≫ f) p :=
                  congr_hom (pullback.condition (f := X.hom) (g := f)) p
                exact hp.symm.trans hv.symm))
            (by
              ext p
              exact (v.left (pullback.fst X.hom f p)).hom_sec (pullback.snd X.hom f p) _)
          left_inv := fun u ↦ by
            refine Over.OverMorphism.ext
              (ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun p ↦ ?_)
            change u.left ((Types.pullbackIsoPullback X.hom f).inv
              ⟨(pullback.fst X.hom f p, pullback.snd X.hom f p), _⟩) = u.left p
            congr 1
            apply PullbackCone.IsLimit.type_ext (pullbackIsPullback X.hom f)
            · exact congr_hom (Types.pullbackIsoPullback_inv_fst X.hom f) _
            · exact congr_hom (Types.pullbackIsoPullback_inv_snd X.hom f) _
          right_inv := fun v ↦ by
            refine Over.OverMorphism.ext
              (ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun x ↦ ?_)
            apply Types.OverPushforwardObj.ext
            · exact (congr_hom (Over.w v) x).symm
            · intro t htx htv
              dsimp
              let pt : Types.PullbackObj X.hom f := ⟨(x, t), htx.symm⟩
              let p : pullback X.hom f := (Types.pullbackIsoPullback X.hom f).inv pt
              have hfst : pullback.fst X.hom f p = x :=
                congr_hom (Types.pullbackIsoPullback_inv_fst X.hom f) pt
              have hsnd : pullback.snd X.hom f p = t :=
                congr_hom (Types.pullbackIsoPullback_inv_snd X.hom f) pt
              exact Types.OverPushforwardObj.sec_congr (congrArg v.left hfst) hsnd _ htv }
      homEquiv_naturality_left_symm := fun {X' X Y} h v ↦ by
        refine Over.OverMorphism.ext
          (ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun p ↦ ?_)
        dsimp
        have hfst : pullback.fst X.hom f (((Over.pullback f).map h).left p) =
            h.left (pullback.fst X'.hom f p) :=
          congr_hom (pullback.lift_fst
            (f := X.hom) (g := f)
            (pullback.fst X'.hom f ≫ h.left)
            (pullback.snd X'.hom f) _) p
        have hsnd : pullback.snd X.hom f (((Over.pullback f).map h).left p) =
            pullback.snd X'.hom f p :=
          congr_hom (pullback.lift_snd
            (f := X.hom) (g := f)
            (pullback.fst X'.hom f ≫ h.left)
            (pullback.snd X'.hom f) _) p
        exact Types.OverPushforwardObj.sec_congr (congrArg v.left hfst.symm) hsnd.symm _ _
      homEquiv_naturality_right := fun {X Y Y'} u g ↦
        Over.OverMorphism.ext (ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl) }

/-- In `Type u`, every slice base-change functor `Over.pullback f` is a left adjoint. -/
scoped instance Types.instIsLeftAdjointOverPullback {T S : Type u} (f : T ⟶ S) :
    (Over.pullback f).IsLeftAdjoint :=
  ⟨Types.overPushforward f, ⟨Types.overPullbackPushforwardAdj f⟩⟩

/-- In `Type u`, every slice base-change functor `Over.pullback f` preserves colimits of all sizes
and shapes. -/
scoped instance Types.instPreservesColimitsOfSizeOverPullback {T S : Type u} (f : T ⟶ S) :
    PreservesColimitsOfSize.{w', w} (Over.pullback f) :=
  (Types.overPullbackPushforwardAdj f).leftAdjoint_preservesColimits

/-- For any index category `J` such that `Type u` admits `J`-colimits (in particular, every small
category `J : Type u` with `[SmallCategory J]`), `Type u` has universal colimits of shape `J`. -/
instance Types.instHasUniversalColimitsOfShape (J : Type w) [Category.{w'} J]
    [HasColimitsOfShape J (Type u)] : HasUniversalColimitsOfShape J (Type u) :=
  (hasUniversalColimitsOfShape_iff_forall_preservesColimitsOfShape_pullback (J := J)
    (C := Type u)).mpr fun _ _ f ↦
      let _ : PreservesColimitsOfSize.{w', w} (Over.pullback f) :=
        Types.instPreservesColimitsOfSizeOverPullback f
      inferInstance

/-- Positive `[Nontrivial]` witness: for every small index category `J : Type u`, the category
`Type u` is nontrivial (`PEmpty ≠ PUnit`), admits all pullbacks, and has universal colimits of
shape `J`. -/
theorem exists_nontrivial_hasUniversalColimitsOfShape (J : Type u) [SmallCategory J] :
    ∃ (C : Type (u + 1)) (instCat : Category.{u} C),
      Nontrivial C ∧ @HasPullbacks C instCat ∧ @HasUniversalColimitsOfShape J _ C instCat :=
  ⟨Type u, inferInstance,
    ⟨⟨PEmpty, PUnit, fun h ↦ not_isEmpty_of_nonempty PUnit (h ▸ PEmpty.instIsEmpty)⟩⟩,
    inferInstance, inferInstance⟩

end TypesUniversalColimits

section DiamondLatticeCounterexample

open scoped CategoryTheory
open PaperLib.CategoryTheory (DiamondLattice)

/-- Bounded order structure (`bot`, `top`) on the five-element modular diamond lattice
`PaperLib.CategoryTheory.DiamondLattice` ($M_3$). -/
scoped instance instBoundedOrderDiamondLattice : BoundedOrder DiamondLattice where
  top := .top
  le_top x := by
    have h : x ⊓ DiamondLattice.top = x := by cases x <;> rfl
    exact inf_eq_left.mp h
  bot := .bot
  bot_le x := by
    have h : DiamondLattice.bot ⊔ x = x := by cases x <;> rfl
    exact sup_eq_right.mp h

/-- Least element `⊥` of `DiamondLattice` is `DiamondLattice.bot`. -/
theorem DiamondLattice.bot_eq : (⊥ : DiamondLattice) = .bot :=
  rfl

/-- Greatest element `⊤` of `DiamondLattice` is `DiamondLattice.top`. -/
theorem DiamondLattice.top_eq : (⊤ : DiamondLattice) = .top :=
  rfl

/-- As a bounded meet-semilattice viewed as a thin category, the five-element diamond lattice
`DiamondLattice` ($M_3$) admits all pullbacks (binary meets). -/
scoped instance instHasPullbacksDiamondLattice : HasPullbacks DiamondLattice :=
  inferInstance

/-- As a bounded join-semilattice viewed as a thin category, the five-element diamond lattice
`DiamondLattice` ($M_3$) admits all binary coproducts (binary joins). -/
scoped instance instHasBinaryCoproductsDiamondLattice : HasBinaryCoproducts DiamondLattice :=
  inferInstance

/-- Helper constructing `IsPullback` in `DiamondLattice` when the binary meet `z ⊓ x` equals `⊥`. -/
private lemma isPullback_bot_diamondLattice {x z : DiamondLattice} (hinf : z ⊓ x = .bot)
    (fx : (⊥ : DiamondLattice) ⟶ x) (fz : (⊥ : DiamondLattice) ⟶ z)
    (gx : x ⟶ ⊤) (gz : z ⟶ ⊤) :
    IsPullback fz fx gz gx :=
  ⟨⟨Subsingleton.elim _ _⟩,
    ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ homOfLE (by
        change s.pt ≤ DiamondLattice.bot
        have hle : s.pt ≤ z ⊓ x := le_inf s.fst.le s.snd.le
        rwa [hinf] at hle))
      (fun _ ↦ Subsingleton.elim _ _)
      (fun _ ↦ Subsingleton.elim _ _)
      (fun _ _ _ _ ↦ Subsingleton.elim _ _)⟩⟩

/-- In the five-element modular diamond lattice `DiamondLattice` ($M_3$), the binary coproduct
cocone `a ⊔ b = top` is a colimit cocone that fails to be a universal colimit: pulling it back
along `c ⟶ top` yields `(a ⊓ c) ⊔ (b ⊓ c) = bot ⊔ bot = bot ≠ c`. -/
theorem exists_isColimit_not_isUniversalColimit_diamondLattice :
    ∃ (F : Discrete WalkingPair ⥤ DiamondLattice) (c : Cocone F),
      Nonempty (IsColimit c) ∧ ¬ IsUniversalColimit c := by
  let F : Discrete WalkingPair ⥤ DiamondLattice := pair .a .b
  let d : BinaryCofan DiamondLattice.a DiamondLattice.b :=
    BinaryCofan.mk (P := DiamondLattice.top)
      (homOfLE (le_top : DiamondLattice.a ≤ ⊤))
      (homOfLE (le_top : DiamondLattice.b ≤ ⊤))
  have hd : IsColimit d :=
    BinaryCofan.IsColimit.mk d
      (fun {T} f₁ f₂ ↦ homOfLE (by
        change DiamondLattice.top ≤ T
        have hsup : DiamondLattice.a ⊔ DiamondLattice.b ≤ T := sup_le f₁.le f₂.le
        have heq : (DiamondLattice.a ⊔ DiamondLattice.b : DiamondLattice) = .top := rfl
        rwa [heq] at hsup))
      (fun _ _ ↦ Subsingleton.elim _ _)
      (fun _ _ ↦ Subsingleton.elim _ _)
      (fun _ _ _ _ _ ↦ Subsingleton.elim _ _)
  refine ⟨F, d, ⟨hd⟩, fun hu ↦ ?_⟩
  let d' : BinaryCofan DiamondLattice.bot DiamondLattice.bot :=
    BinaryCofan.mk (P := DiamondLattice.c)
      (homOfLE (bot_le : (⊥ : DiamondLattice) ≤ DiamondLattice.c))
      (homOfLE (bot_le : (⊥ : DiamondLattice) ≤ DiamondLattice.c))
  let α : pair DiamondLattice.bot DiamondLattice.bot ⟶ F :=
    mapPair (homOfLE (bot_le : (⊥ : DiamondLattice) ≤ DiamondLattice.a))
      (homOfLE (bot_le : (⊥ : DiamondLattice) ≤ DiamondLattice.b))
  let f : d'.pt ⟶ d.pt := homOfLE (le_top : DiamondLattice.c ≤ ⊤)
  have hcomm : α ≫ d.ι = d'.ι ≫ (Functor.const (Discrete WalkingPair)).map f :=
    NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _)
  have hpb : ∀ j : Discrete WalkingPair, IsPullback (d'.ι.app j) (α.app j) f (d.ι.app j) := by
    rintro ⟨⟨⟩⟩
    · exact isPullback_bot_diamondLattice rfl _ _ _ _
    · exact isPullback_bot_diamondLattice rfl _ _ _ _
  obtain ⟨hd'⟩ := hu d' α f hcomm (.of_discrete _) hpb
  let target : BinaryCofan DiamondLattice.bot DiamondLattice.bot :=
    BinaryCofan.mk (P := DiamondLattice.bot) (𝟙 _) (𝟙 _)
  have hdesc : d'.pt ⟶ DiamondLattice.bot := hd'.desc target
  have hle : DiamondLattice.c ≤ DiamondLattice.bot := hdesc.le
  have hinf : DiamondLattice.c ⊓ DiamondLattice.bot = DiamondLattice.c := inf_eq_left.mpr hle
  have hbot : (DiamondLattice.c ⊓ DiamondLattice.bot : DiamondLattice) = .bot := rfl
  exact absurd (hinf.symm.trans hbot) (by decide)

/-- The five-element modular diamond lattice `DiamondLattice` ($M_3$) has all pullbacks and all
binary coproducts, yet does not have universal binary coproducts
(`¬ HasUniversalColimitsOfShape (Discrete WalkingPair) DiamondLattice`). -/
theorem not_hasUniversalColimitsOfShape_walkingPair_diamondLattice :
    ¬ HasUniversalColimitsOfShape (Discrete WalkingPair) DiamondLattice := by
  intro h
  obtain ⟨_, c, ⟨hc⟩, hnu⟩ := exists_isColimit_not_isUniversalColimit_diamondLattice
  exact hnu hc.isUniversalColimit

/-- Negative `[Nontrivial]` witness: there exists a nontrivial category (`DiamondLattice`, $M_3$)
that admits all pullbacks and all binary coproducts (`HasColimitsOfShape (Discrete WalkingPair)`),
yet fails to satisfy `HasUniversalColimitsOfShape (Discrete WalkingPair)`. -/
theorem exists_nontrivial_not_hasUniversalColimitsOfShape :
    ∃ (C : Type) (instCat : SmallCategory C),
      Nontrivial C ∧
      @HasPullbacks C instCat ∧
      @HasColimitsOfShape (Discrete WalkingPair) _ C instCat ∧
      ¬ @HasUniversalColimitsOfShape (Discrete WalkingPair) _ C instCat :=
  ⟨DiamondLattice, inferInstance, inferInstance, inferInstance, inferInstance,
    not_hasUniversalColimitsOfShape_walkingPair_diamondLattice⟩

end DiamondLatticeCounterexample

end CategoryTheory
