module

public import PaperLib.CategoryTheory.Accessible.Multipresentable.Diagonal
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.ConnectedComponents
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Data.ZMod.Defs

import Mathlib.CategoryTheory.Adjunction.Comma
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.Data.ZMod.Basic
import TauCeti.CategoryTheory.Comma.Over

/-!
# Multi-Adjoints, Local Right Adjoints, and Multi-(Co)limits

Foundational theory of multi-initial/multi-terminal families, multi-(co)limits, local right
adjoints, right multi-adjoints, automatic Beck–Chevalley isomorphisms, Freyd-style multi-adjoint
functor theorems, the co-nerve functor, and closure properties of multireflective subcategories.
All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.CategoryTheory.Limits.MultiInitialFamily`,
  `PaperLib.CategoryTheory.Limits.HasMultiInitialFamily`,
  `PaperLib.CategoryTheory.Limits.WeaklyInitialFamily`,
  `PaperLib.CategoryTheory.Limits.MultiTerminalFamily`,
  `PaperLib.CategoryTheory.Limits.HasMultiTerminalFamily`: small multi-initial, weakly initial, and
  multi-terminal families, with connected-component uniqueness.
- `PaperLib.CategoryTheory.Limits.MultiLimit`, `PaperLib.CategoryTheory.Limits.HasMultiLimit`,
  `PaperLib.CategoryTheory.Limits.IsMultiComplete`,
  `PaperLib.CategoryTheory.Limits.IsMulticontinuous`,
  `PaperLib.CategoryTheory.Limits.MultiColimit`, `PaperLib.CategoryTheory.Limits.HasMultiColimit`,
  `PaperLib.CategoryTheory.Limits.IsMultiCocomplete`,
  `PaperLib.CategoryTheory.Limits.IsMulticocontinuous`:
  multi-(co)limits, multi-(co)completeness, and multi-(co)continuity.
- `PaperLib.CategoryTheory.Limits.HasConnectedLimits`,
  `PaperLib.CategoryTheory.Limits.PreservesConnectedLimits`,
  `PaperLib.CategoryTheory.Limits.hasWidePullbacks_iff_forall_hasProducts_over`,
  `PaperLib.CategoryTheory.Limits.preservesWidePullback_iff_forall_preservesProducts_over`:
  connected-limit classes and wide pullbacks vs. slice products.
- `PaperLib.CategoryTheory.IsRightMultiAdjoint`, `PaperLib.CategoryTheory.IsLocalRightAdjoint`,
  `PaperLib.CategoryTheory.LocalAdjunction`,
  `PaperLib.CategoryTheory.LocalAdjunction.beckChevalleyMate`,
  `PaperLib.CategoryTheory.LocalAdjunction.isIso_beckChevalleyMate`,
  `PaperLib.CategoryTheory.LocalAdjunction.localUnitSelfIso`,
  `PaperLib.CategoryTheory.LocalAdjunction.isIso_of_localUnit_fac`,
  `PaperLib.CategoryTheory.LocalAdjunction.localUnit_iso_of_connected`,
  `PaperLib.CategoryTheory.LocalAdjunction.isInitialLocalUnitOver`:
  local right adjoints, automatic Beck–Chevalley, and local-unit properties.
- `PaperLib.CategoryTheory.isRightMultiAdjoint_of_isLocalRightAdjoint`,
  `PaperLib.CategoryTheory.isRightMultiAdjoint_of_isLocalRightAdjoint_of_preservesEqualizers`,
  `PaperLib.CategoryTheory.isRightMultiAdjoint_iff_solutionSetCondition_preservesConnectedLimits`:
  sharp multi-adjoint functor theorems.
- `PaperLib.CategoryTheory.coNerve`,
  `PaperLib.CategoryTheory.coNerveElementsEquivStructuredArrow`,
  `PaperLib.CategoryTheory.coNerveIsoCoprodCoyoneda`,
  `PaperLib.CategoryTheory.isRightMultiAdjoint_iff_coNerve_elements_connected_limit`,
  `PaperLib.CategoryTheory.isLocalRightAdjoint_iff_coNerve_elements_component_localInitial`:
  co-nerve decomposition into coproducts of corepresentables and componentwise limits.
- `PaperLib.CategoryTheory.hasMultiColimit_of_full_faithful_isRightMultiAdjoint`,
  `PaperLib.CategoryTheory.createsLimitsOfShapeOfIsRelativelyFullFaithful`,
  `PaperLib.CategoryTheory.closures_of_full_multireflective`:
  multireflective subcategory closure theorems.
- Concrete witnesses on `SingleObj (Multiplicative (ZMod 2)) ⥤ Discrete PUnit` and
  `Discrete Bool ⥤ Type 0`.

## References

- Yves Diers, *Familles universelles de morphismes*, 1978.
- Yves Diers, *Multimonads and multimonadic categories*, Journal of Pure and Applied Algebra,
  1980, doi:10.1016/0022-4049(80)90081-x.
- Jiří Adámek and Jiří Rosický, *Locally presentable and accessible categories*,
  London Mathematical Society Lecture Note Series, Vol. 189, Cambridge University Press,
  Cambridge, 1994, ISBN 0-521-42261-2, doi:10.1017/cbo9780511600579.
- Peter T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*, Vol. 1,
  Oxford University Press, 2002, ISBN 978-0-19-853425-9,
  doi:10.1093/oso/9780198515982.001.0001.
-/

public section

universe w w' v v₁ v₂ u u₁ u₂

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open _root_.CategoryTheory.Category _root_.CategoryTheory.Limits _root_.Opposite

/-! ### 1. Multi-initial, weakly initial, and multi-terminal families -/

namespace Limits

/-- A `w`-small multi-initial family in `C`: every `X : C` admits a unique index `i : I` and a
unique morphism `obj i ⟶ X`. -/
structure MultiInitialFamily (C : Type u) [Category.{v} C] where
  /-- Indexing type. -/
  I : Type w
  /-- Objects of the family. -/
  obj : I → C
  /-- Every object receives a unique morphism from a unique member of the family. -/
  uniqueHom : ∀ X : C, Unique ((i : I) × (obj i ⟶ X))

/-- Existence of a `w`-small multi-initial family in `C`. -/
class HasMultiInitialFamily (C : Type u) [Category.{v} C] : Prop where
  /-- Nonemptiness of the type of `w`-small multi-initial families. -/
  nonempty : Nonempty (MultiInitialFamily.{w} C)

/-- A `w`-small weakly initial family in `C`. -/
structure WeaklyInitialFamily (C : Type u) [Category.{v} C] where
  /-- Indexing type. -/
  I : Type w
  /-- Objects of the family. -/
  obj : I → C
  /-- Every object receives at least one morphism from some member of the family. -/
  existsHom : ∀ X : C, ∃ i : I, Nonempty (obj i ⟶ X)

/-- A `w`-small multi-terminal family in `C`: every `X : C` admits a unique index `i : I` and a
unique morphism `X ⟶ obj i`. -/
structure MultiTerminalFamily (C : Type u) [Category.{v} C] where
  /-- Indexing type. -/
  I : Type w
  /-- Objects of the family. -/
  obj : I → C
  /-- Every object admits a unique morphism to a unique member of the family. -/
  uniqueHom : ∀ X : C, Unique ((i : I) × (X ⟶ obj i))

/-- Existence of a `w`-small multi-terminal family in `C`. -/
class HasMultiTerminalFamily (C : Type u) [Category.{v} C] : Prop where
  /-- Nonemptiness of the type of `w`-small multi-terminal families. -/
  nonempty : Nonempty (MultiTerminalFamily.{w} C)

namespace MultiInitialFamily

variable {C : Type u} [Category.{v} C] (M : MultiInitialFamily.{w} C)

/-- The unique index in `M.I` whose object maps to `X`. -/
@[expose] def index (X : C) : M.I := (M.uniqueHom X).default.1

/-- The unique morphism from `M.obj (M.index X)` to `X`. -/
@[expose] def toObj (X : C) : M.obj (M.index X) ⟶ X := (M.uniqueHom X).default.2

lemma index_def (X : C) : M.index X = (M.uniqueHom X).default.1 := rfl

lemma toObj_def (X : C) : M.toObj X = (M.uniqueHom X).default.2 := rfl

lemma index_eq_of_hom {i : M.I} {X : C} (f : M.obj i ⟶ X) : i = M.index X :=
  congrArg Sigma.fst ((M.uniqueHom X).uniq ⟨i, f⟩)

lemma hom_ext {i : M.I} {X : C} {f g : M.obj i ⟶ X} : f = g :=
  eq_of_heq (Sigma.ext_iff.mp
    (((M.uniqueHom X).uniq ⟨i, f⟩).trans ((M.uniqueHom X).uniq ⟨i, g⟩).symm)).2

/-- Existence and uniqueness of an index `i` and morphism `M.obj i ⟶ X`. -/
theorem existsUnique_hom (X : C) : ∃! _ : (i : M.I) × (M.obj i ⟶ X), True :=
  ⟨(M.uniqueHom X).default, trivial, fun p _ ↦ (M.uniqueHom X).uniq p⟩

lemma index_eq_of_arrow {X Y : C} (f : X ⟶ Y) : M.index X = M.index Y :=
  M.index_eq_of_hom (M.toObj X ≫ f)

lemma index_eq_of_zigzag {X Y : C} (h : Zigzag X Y) : M.index X = M.index Y := by
  induction h with
  | refl => rfl
  | tail _ hzag ih =>
    rcases hzag with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · exact ih.trans (M.index_eq_of_arrow f)
    · exact ih.trans (M.index_eq_of_arrow f).symm

@[simp] lemma index_obj (i : M.I) : M.index (M.obj i) = i := (M.index_eq_of_hom (𝟙 (M.obj i))).symm

/-- Every multi-initial family is a weakly initial family. -/
@[expose] def toWeaklyInitialFamily : WeaklyInitialFamily.{w} C :=
  ⟨M.I, M.obj, fun X ↦ ⟨M.index X, ⟨M.toObj X⟩⟩⟩

/-- Every object `M.obj i` is initial in its connected component. -/
def isInitialInComponent (i : M.I) :
    IsInitial (⟨M.obj i, rfl⟩ : (ConnectedComponents.mk (M.obj i)).Component) :=
  IsInitial.ofUniqueHom
    (fun Y ↦
      have hi : M.index Y.obj = i :=
        (M.index_eq_of_zigzag (Quotient.exact' Y.property)).trans (M.index_obj i)
      ObjectProperty.homMk (eqToHom (congrArg M.obj hi.symm) ≫ M.toObj Y.obj))
    (fun _ _ ↦ by ext1; exact M.hom_ext)

/-- The bijection `M.I ≃ ConnectedComponents C` sending `i` to the component of `M.obj i`. -/
@[expose] def indexEquivConnectedComponents : M.I ≃ ConnectedComponents C where
  toFun i := ConnectedComponents.mk (M.obj i)
  invFun := Quotient.lift M.index (fun _ _ h ↦ M.index_eq_of_zigzag h)
  left_inv i := M.index_obj i
  right_inv c := by
    induction c using Quotient.inductionOn' with
    | h X =>
      change ConnectedComponents.mk (M.obj (M.index X)) = ConnectedComponents.mk X
      exact Quotient.sound' (Relation.ReflTransGen.single (Or.inl ⟨M.toObj X⟩))

@[simp] lemma indexEquivConnectedComponents_apply (i : M.I) :
    M.indexEquivConnectedComponents i = ConnectedComponents.mk (M.obj i) := rfl

include M in
lemma small_connectedComponents : Small.{w} (ConnectedComponents C) :=
  small_of_surjective (indexEquivConnectedComponents M).surjective

end MultiInitialFamily

namespace MultiTerminalFamily

variable {C : Type u} [Category.{v} C] (M : MultiTerminalFamily.{w} C)

/-- The unique index in `M.I` whose object receives a morphism from `X`. -/
@[expose] def index (X : C) : M.I := (M.uniqueHom X).default.1

/-- The unique morphism from `X` to `M.obj (M.index X)`. -/
@[expose] def fromObj (X : C) : X ⟶ M.obj (M.index X) := (M.uniqueHom X).default.2

lemma index_def (X : C) : M.index X = (M.uniqueHom X).default.1 := rfl

lemma fromObj_def (X : C) : M.fromObj X = (M.uniqueHom X).default.2 := rfl

lemma index_eq_of_hom {i : M.I} {X : C} (f : X ⟶ M.obj i) : i = M.index X :=
  congrArg Sigma.fst ((M.uniqueHom X).uniq ⟨i, f⟩)

@[simp] lemma index_obj (i : M.I) : M.index (M.obj i) = i := (M.index_eq_of_hom (𝟙 (M.obj i))).symm

end MultiTerminalFamily

/-- An initial object gives a `w`-small multi-initial family indexed by `PUnit`. -/
@[expose] def multiInitialFamilyOfIsInitial {C : Type u} [Category.{v} C] {X : C}
    (hX : IsInitial X) : MultiInitialFamily.{w} C where
  I := PUnit; obj _ := X
  uniqueHom Y := ⟨⟨PUnit.unit, hX.to Y⟩, fun ⟨⟨⟩, f⟩ ↦
    Sigma.ext rfl (heq_of_eq (hX.hom_ext f (hX.to Y)))⟩

/-- A terminal object gives a `w`-small multi-terminal family indexed by `PUnit`. -/
@[expose] def multiTerminalFamilyOfIsTerminal {C : Type u} [Category.{v} C] {X : C}
    (hX : IsTerminal X) : MultiTerminalFamily.{w} C where
  I := PUnit; obj _ := X
  uniqueHom Y := ⟨⟨PUnit.unit, hX.from Y⟩, fun ⟨⟨⟩, f⟩ ↦
    Sigma.ext rfl (heq_of_eq (hX.hom_ext f (hX.from Y)))⟩

/-- Transport a multi-initial family along an equivalence of categories. -/
@[expose] def MultiInitialFamily.ofEquivalence {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (e : C ≌ D) (M : MultiInitialFamily.{w} D) :
    MultiInitialFamily.{w} C where
  I := M.I; obj i := e.inverse.obj (M.obj i)
  uniqueHom X :=
    let eqv : ((i : M.I) × (e.inverse.obj (M.obj i) ⟶ X)) ≃
        ((i : M.I) × (M.obj i ⟶ e.functor.obj X)) :=
      Equiv.sigmaCongrRight fun i ↦ e.symm.toAdjunction.homEquiv (M.obj i) X
    @Equiv.unique _ _ (M.uniqueHom (e.functor.obj X)) eqv

/-- Transport `HasMultiInitialFamily` along an equivalence of categories. -/
theorem hasMultiInitialFamily_of_equivalence {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (e : C ≌ D) [hD : HasMultiInitialFamily.{w} D] :
    HasMultiInitialFamily.{w} C := ⟨⟨hD.nonempty.some.ofEquivalence e⟩⟩

/-- A category has a `w`-small multi-initial family iff its connected components are `w`-small
and every connected component has an initial object. -/
theorem hasMultiInitialFamily_iff_small_and_hasInitial_component (C : Type u) [Category.{v} C] :
    HasMultiInitialFamily.{w} C ↔
      Small.{w} (ConnectedComponents C) ∧ ∀ c : ConnectedComponents C, HasInitial c.Component := by
  constructor
  · rintro ⟨⟨M⟩⟩
    refine ⟨M.small_connectedComponents, fun c ↦ ?_⟩
    let i := M.indexEquivConnectedComponents.symm c
    rw [← M.indexEquivConnectedComponents.apply_symm_apply c]
    exact (M.isInitialInComponent i).hasInitial
  · rintro ⟨hSmall, hInit⟩
    classical
    let e := (equivShrink.{w} (ConnectedComponents C)).symm
    refine ⟨⟨{
      I := Shrink.{w} (ConnectedComponents C)
      obj := fun i ↦ (⊥_ (e i).Component).obj
      uniqueHom := fun X ↦ by
        let i₀ := e.symm (ConnectedComponents.mk X)
        have hcomp : ConnectedComponents.mk X = e i₀ := (e.apply_symm_apply _).symm
        let X' : (e i₀).Component := ⟨X, hcomp⟩
        refine ⟨⟨i₀, (initial.to X').hom⟩, fun ⟨j, f⟩ ↦ ?_⟩
        have hj : j = i₀ := e.injective ((⊥_ (e j).Component).property.symm.trans
          ((Quotient.sound' (Zigzag.of_hom f)).trans hcomp))
        subst hj
        exact Sigma.ext rfl (heq_of_eq (congrArg InducedCategory.Hom.hom
          (initial.hom_ext (ObjectProperty.homMk f : (⊥_ (e i₀).Component) ⟶ X') (initial.to X'))))
    }⟩⟩

/-! ### 2. Multi-limits, multi-colimits, multi-(co)completeness, and multi-(co)continuity -/

section MultiLimits

variable {J : Type u₁} [Category.{v₁} J] {C : Type u} [Category.{v} C]

/-- A `w`-small multilimit of `F : J ⥤ C` is a `w`-small multi-terminal family in `Cone F`. -/
abbrev MultiLimit (F : J ⥤ C) := MultiTerminalFamily.{w} (Cone F)

/-- Existence of a `w`-small multilimit of `F`. -/
abbrev HasMultiLimit (F : J ⥤ C) : Prop := HasMultiTerminalFamily.{w} (Cone F)

/-- A `w`-small multicolimit of `F : J ⥤ C` is a `w`-small multi-initial family in `Cocone F`. -/
abbrev MultiColimit (F : J ⥤ C) := MultiInitialFamily.{w} (Cocone F)

/-- Existence of a `w`-small multicolimit of `F`. -/
abbrev HasMultiColimit (F : J ⥤ C) : Prop := HasMultiInitialFamily.{w} (Cocone F)

/-- A category is multicomplete if every diagram of the given shape size has a multilimit. -/
class IsMultiComplete (C : Type u) [Category.{v} C] : Prop where
  /-- Every diagram admits a `w`-small multilimit. -/
  hasMultiLimit : ∀ {J : Type u₁} [Category.{v₁} J] (F : J ⥤ C), HasMultiLimit.{w} F

/-- A category is multicocomplete if every diagram of the given shape size has a multicolimit. -/
class IsMultiCocomplete (C : Type u) [Category.{v} C] : Prop where
  /-- Every diagram admits a `w`-small multicolimit. -/
  hasMultiColimit : ∀ {J : Type u₁} [Category.{v₁} J] (F : J ⥤ C), HasMultiColimit.{w} F

/-- An ordinary limit cone gives a `w`-small multilimit indexed by `PUnit`. -/
@[expose] def multiLimitOfIsLimit {F : J ⥤ C} {c : Cone F} (hc : IsLimit c) : MultiLimit.{w} F :=
  multiTerminalFamilyOfIsTerminal.{w} (IsLimit.isoUniqueConeMorphism.hom hc |> fun h ↦
    IsTerminal.ofUniqueHom (fun s ↦ (h s).default) (fun s m ↦ (h s).uniq m))

/-- An ordinary colimit cocone gives a `w`-small multicolimit indexed by `PUnit`. -/
@[expose] def multiColimitOfIsColimit {F : J ⥤ C} {c : Cocone F} (hc : IsColimit c) :
    MultiColimit.{w} F :=
  multiInitialFamilyOfIsInitial.{w} (IsColimit.isoUniqueCoconeMorphism.hom hc |> fun h ↦
    IsInitial.ofUniqueHom (fun s ↦ (h s).default) (fun s m ↦ (h s).uniq m))

/-- A functor `U : C ⥤ D` is multicontinuous if every `w`-small multilimit `M` of `F` maps to a
`w`-small multilimit `N` of `F ⋙ U` whose vertices decompose as coproducts over fibers of `M`. -/
class IsMulticontinuous {D : Type u₂} [Category.{v₂} D] (U : C ⥤ D) : Prop where
  /-- Fiberwise coproduct preservation of multilimits. -/
  preserves :
    ∀ {J : Type u₁} [Category.{v₁} J] (F : J ⥤ C) (M : MultiLimit.{w} F),
      ∃ N : MultiLimit.{w} (F ⋙ U),
        ∀ k : N.I,
          let Jk := { j : M.I // N.index (U.mapCone (M.obj j)) = k }
          Nonempty (IsColimit (Cofan.mk (N.obj k).pt (fun j : Jk ↦
            (N.fromObj (U.mapCone (M.obj j.1))).hom ≫
              eqToHom (congrArg (fun idx ↦ (N.obj idx).pt) j.2))))

/-- A functor `U : C ⥤ D` is multicocontinuous if every `w`-small multicolimit `M` of `F` maps to
a `w`-small multicolimit `N` of `F ⋙ U` whose vertices decompose as products over fibers of `M`. -/
class IsMulticocontinuous {D : Type u₂} [Category.{v₂} D] (U : C ⥤ D) : Prop where
  /-- Fiberwise product preservation of multicolimits. -/
  preserves :
    ∀ {J : Type u₁} [Category.{v₁} J] (F : J ⥤ C) (M : MultiColimit.{w} F),
      ∃ N : MultiColimit.{w} (F ⋙ U),
        ∀ k : N.I,
          let Jk := { j : M.I // N.index (U.mapCocone (M.obj j)) = k }
          Nonempty (IsLimit (Fan.mk (N.obj k).pt (fun j : Jk ↦
            eqToHom (congrArg (fun idx ↦ (N.obj idx).pt) j.2.symm) ≫
              (N.toObj (U.mapCocone (M.obj j.1))).hom)))

end MultiLimits

/-! ### 3. Wide pullbacks, slice products, and connected limits -/

section ConnectedLimits

/-- A category `C` has connected limits of size `w`. -/
class HasConnectedLimits (C : Type u) [Category.{v} C] : Prop where
  /-- Existence of limits of every `w`-small connected shape. -/
  hasLimitsOfShape : ∀ (J : Type w) [SmallCategory J] [IsConnected J], HasLimitsOfShape J C

/-- A functor `U : C ⥤ D` preserves connected limits of size `w`. -/
class PreservesConnectedLimits {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (U : C ⥤ D) : Prop where
  /-- Preservation of limits of every `w`-small connected shape. -/
  preservesLimitsOfShape :
    ∀ (J : Type w) [SmallCategory J] [IsConnected J], PreservesLimitsOfShape J U

/-- A category with `w`-small connected limits has `w`-small wide pullbacks. -/
scoped instance instHasWidePullbacksOfHasConnectedLimits (C : Type u) [Category.{v} C]
    [h : HasConnectedLimits.{w} C] : HasWidePullbacks.{w} C :=
  fun J ↦ h.hasLimitsOfShape (WidePullbackShape J)

/-- A category with `w`-small connected limits has equalizers. -/
scoped instance instHasEqualizersOfHasConnectedLimits (C : Type u) [Category.{v} C]
    [h : HasConnectedLimits.{w} C] : HasEqualizers C :=
  have : IsConnected (AsSmall.{w} WalkingParallelPair) :=
    isConnected_of_equivalent (AsSmall.equiv (C := WalkingParallelPair))
  have : HasLimitsOfShape (AsSmall.{w} WalkingParallelPair) C :=
    h.hasLimitsOfShape (AsSmall.{w} WalkingParallelPair)
  hasLimitsOfShape_of_equivalence (AsSmall.equiv (C := WalkingParallelPair)).symm

/-- A functor preserving `w`-small connected limits preserves `w`-small wide pullbacks. -/
scoped instance instPreservesWidePullbacksOfPreservesConnectedLimits
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (U : C ⥤ D)
    [h : PreservesConnectedLimits.{w} U] (J : Type w) :
    PreservesLimitsOfShape (WidePullbackShape J) U :=
  h.preservesLimitsOfShape (WidePullbackShape J)

/-- A functor preserving `w`-small connected limits preserves equalizers. -/
scoped instance instPreservesEqualizersOfPreservesConnectedLimits
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (U : C ⥤ D)
    [h : PreservesConnectedLimits.{w} U] :
    PreservesLimitsOfShape WalkingParallelPair U :=
  have : IsConnected (AsSmall.{w} WalkingParallelPair) :=
    isConnected_of_equivalent (AsSmall.equiv (C := WalkingParallelPair))
  have : PreservesLimitsOfShape (AsSmall.{w} WalkingParallelPair) U :=
    h.preservesLimitsOfShape (AsSmall.{w} WalkingParallelPair)
  preservesLimitsOfShape_of_equiv (AsSmall.equiv (C := WalkingParallelPair)).symm U

private def widePullbackDiagramIsoOver {C : Type u} [Category.{v} C] {J : Type w}
    (G : WidePullbackShape J ⥤ C) :
    G ≅ Over.ConstructProducts.widePullbackDiagramOfDiagramOver (G.obj none)
      (Discrete.functor fun j : J ↦ Over.mk (G.map (WidePullbackShape.Hom.term j))) :=
  NatIso.ofComponents (fun X ↦ match X with | none => Iso.refl _ | some _ => Iso.refl _)
    (fun {X Y} f ↦ by
      cases f with
      | id X =>
        rw [WidePullbackShape.hom_id, _root_.CategoryTheory.Functor.map_id,
          _root_.CategoryTheory.Functor.map_id]
        cases X <;> simp
      | term j => simp)

private def widePullbackOverCompIso {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (U : C ⥤ D) {J : Type w} (A : C) (F : Discrete J ⥤ Over A) :
    Over.ConstructProducts.widePullbackDiagramOfDiagramOver A F ⋙ U ≅
      Over.ConstructProducts.widePullbackDiagramOfDiagramOver (U.obj A)
        (F ⋙ Over.post (X := A) U) :=
  NatIso.ofComponents (fun X ↦ match X with | none => Iso.refl _ | some _ => Iso.refl _)
    (fun {X Y} f ↦ by
      cases f with
      | id X =>
        rw [WidePullbackShape.hom_id, _root_.CategoryTheory.Functor.map_id,
          _root_.CategoryTheory.Functor.map_id]
        cases X <;> simp
      | term j => simp)

/-- A category `C` has `w`-small wide pullbacks if and only if every slice `Over A` has
`w`-small products. -/
theorem hasWidePullbacks_iff_forall_hasProducts_over (C : Type u) [Category.{v} C] :
    HasWidePullbacks.{w} C ↔ ∀ A : C, HasProducts.{w} (Over A) := by
  constructor
  · intro _ A; exact Over.ConstructProducts.over_products_of_widePullbacks (B := A)
  · intro h J
    refine ⟨fun G ↦ ?_⟩
    let F : Discrete J ⥤ Over (G.obj none) :=
      Discrete.functor fun j : J ↦ Over.mk (G.map (WidePullbackShape.Hom.term j))
    have : HasLimit F := (h (G.obj none) J).has_limit F
    have : HasLimit (Over.ConstructProducts.widePullbackDiagramOfDiagramOver (G.obj none) F) :=
      HasLimit.mk ⟨_, IsLimit.ofRightAdjoint
        (Over.ConstructProducts.conesEquiv (G.obj none) F).toAdjunction (limit.isLimit F)⟩
    exact hasLimit_of_iso (widePullbackDiagramIsoOver G).symm

/-- A functor `U : C ⥤ D` preserves `J`-indexed wide pullbacks if and only if every slice functor
`Over.post (X := A) U` preserves `J`-indexed products. -/
theorem preservesWidePullback_iff_forall_preservesProducts_over
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (U : C ⥤ D) (J : Type w) :
    PreservesLimitsOfShape (WidePullbackShape J) U ↔
      ∀ A : C, PreservesLimitsOfShape (Discrete J) (Over.post (X := A) U) := by
  constructor
  · intro _ A
    refine ⟨fun {F} ↦ ⟨fun {c} hc ↦ ?_⟩⟩
    have hc' := IsLimit.ofRightAdjoint (Over.ConstructProducts.conesEquiv A F).toAdjunction hc
    let eDiag := widePullbackOverCompIso U A F
    have hc'' := (IsLimit.postcomposeHomEquiv eDiag _).symm (isLimitOfPreserves U hc')
    have hfin := IsLimit.ofRightAdjoint
      (Over.ConstructProducts.conesEquiv (U.obj A) (F ⋙ Over.post (X := A) U)).symm.toAdjunction
      hc''
    refine ⟨IsLimit.ofIsoLimit hfin (Cone.ext (Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ U.map c.pt.hom = U.map c.pt.hom ≫ 𝟙 _; simp)) fun ⟨j⟩ ↦ by
      ext; change U.map (c.π.app ⟨j⟩).left ≫ 𝟙 _ = 𝟙 _ ≫ U.map (c.π.app ⟨j⟩).left; simp)⟩
  · intro h
    refine ⟨fun {G} ↦ ⟨fun {c} hc ↦ ?_⟩⟩
    let A := G.obj none
    let F : Discrete J ⥤ Over A :=
      Discrete.functor fun j : J ↦ Over.mk (G.map (WidePullbackShape.Hom.term j))
    let eG := widePullbackDiagramIsoOver G
    have hcOver := IsLimit.ofRightAdjoint (Over.ConstructProducts.conesEquiv A F).symm.toAdjunction
      ((IsLimit.postcomposeHomEquiv eG _).symm hc)
    have hpost := have := h A; isLimitOfPreserves (Over.post (X := A) U) hcOver
    have hcU := IsLimit.ofRightAdjoint
      (Over.ConstructProducts.conesEquiv (U.obj A) (F ⋙ Over.post (X := A) U)).toAdjunction hpost
    let eG' := Functor.isoWhiskerRight eG U ≪≫ widePullbackOverCompIso U A F
    refine ⟨IsLimit.ofIsoLimit ((IsLimit.postcomposeInvEquiv eG' _).symm hcU)
      (Cone.ext (Iso.refl _) fun X ↦ ?_)⟩
    cases X with
    | none =>
      change U.map (c.π.app none ≫ 𝟙 _) ≫ 𝟙 _ ≫ U.map (𝟙 _) = 𝟙 _ ≫ U.map (c.π.app none); simp
    | some j =>
      change U.map (c.π.app (some j) ≫ 𝟙 _) ≫ 𝟙 _ ≫ U.map (𝟙 _) = 𝟙 _ ≫ U.map (c.π.app (some j))
      simp

end ConnectedLimits

end Limits

open Limits

/-! ### 4. Right multi-adjoints, local right adjoints, and Beck–Chevalley -/

section MultiAndLocalAdjoints

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A functor `U : C ⥤ D` is a `w`-small right multi-adjoint if every `StructuredArrow B U`
admits a `w`-small multi-initial family. -/
class IsRightMultiAdjoint (U : C ⥤ D) : Prop where
  /-- Every `StructuredArrow B U` has a `w`-small multi-initial family. -/
  hasMultiInitialFamily : ∀ B : D, HasMultiInitialFamily.{w} (StructuredArrow B U)

/-- A functor `U : C ⥤ D` is a local right adjoint if for every `A : C`, `Over.post U` at `A`
is a right adjoint. -/
class IsLocalRightAdjoint (U : C ⥤ D) : Prop where
  /-- Every slice restriction `Over.post U` has a left adjoint. -/
  isRightAdjoint_overPost : ∀ A : C, (Over.post (X := A) U).IsRightAdjoint

/-- Bundled slice-adjunction data witnessing that `U : C ⥤ D` is a local right adjoint. -/
structure LocalAdjunction (U : C ⥤ D) where
  /-- The family of local left adjoints `L_A : Over (U.obj A) ⥤ Over A`. -/
  L : ∀ A : C, Over (U.obj A) ⥤ Over A
  /-- The slice adjunction `L A ⊣ Over.post U` at every object `A : C`. -/
  adj : ∀ A : C, L A ⊣ Over.post (X := A) U

/-- Extract a `LocalAdjunction U` from `[IsLocalRightAdjoint U]`. -/
noncomputable def LocalAdjunction.ofIsLocalRightAdjoint (U : C ⥤ D)
    [h : IsLocalRightAdjoint U] : LocalAdjunction U where
  L A := have := h.isRightAdjoint_overPost A; (Over.post (X := A) U).leftAdjoint
  adj A := have := h.isRightAdjoint_overPost A; Adjunction.ofIsRightAdjoint (Over.post (X := A) U)

/-- A `LocalAdjunction U` witnesses `IsLocalRightAdjoint U`. -/
theorem LocalAdjunction.isLocalRightAdjoint {U : C ⥤ D} (H : LocalAdjunction U) :
    IsLocalRightAdjoint U := ⟨fun A ↦ (H.adj A).isRightAdjoint⟩

namespace LocalAdjunction

variable {U : C ⥤ D} (H : LocalAdjunction U)

/-- The local left-adjoint object `A_f := ((H.L A).obj (Over.mk f)).left`. -/
abbrev localObj (A : C) {B : D} (f : B ⟶ U.obj A) : C := ((H.L A).obj (Over.mk f)).left

/-- The local left-adjoint structure morphism `L_A(f) : A_f ⟶ A`. -/
abbrev localLeftMap (A : C) {B : D} (f : B ⟶ U.obj A) : H.localObj A f ⟶ A :=
  ((H.L A).obj (Over.mk f)).hom

/-- The local unit `η^A_f : B ⟶ U.obj (A_f)`. -/
abbrev localUnit (A : C) {B : D} (f : B ⟶ U.obj A) : B ⟶ U.obj (H.localObj A f) :=
  ((H.adj A).unit.app (Over.mk f)).left

/-- The local unit factorization triangle: `η^A_f ≫ U.map (L_A(f)) = f`. -/
@[reassoc]
lemma localUnit_comp_map_localLeftMap (A : C) {B : D} (f : B ⟶ U.obj A) :
    H.localUnit A f ≫ U.map (H.localLeftMap A f) = f := by
  simpa using Over.w ((H.adj A).unit.app (Over.mk f))

/-- The local unit viewed as an object of `StructuredArrow B U`. -/
abbrev localUnitArrow (A : C) {B : D} (f : B ⟶ U.obj A) : StructuredArrow B U :=
  StructuredArrow.mk (H.localUnit A f)

/-- The canonical morphism `localUnitArrow A f ⟶ StructuredArrow.mk f` in `StructuredArrow B U`. -/
@[expose] def localUnitToArrow (A : C) {B : D} (f : B ⟶ U.obj A) :
    H.localUnitArrow A f ⟶ StructuredArrow.mk f :=
  StructuredArrow.homMk (H.localLeftMap A f) (H.localUnit_comp_map_localLeftMap A f)

@[simp] lemma localUnitToArrow_right (A : C) {B : D} (f : B ⟶ U.obj A) :
    (H.localUnitToArrow A f).right = H.localLeftMap A f := rfl

/-- Universal lift induced by the local unit `η^A_f`. -/
@[expose] def localUnitLift (A : C) {B : D} (f : B ⟶ U.obj A) {A' : C}
    (u : A' ⟶ A) (g : B ⟶ U.obj A') (hg : g ≫ U.map u = f) : H.localObj A f ⟶ A' :=
  (((H.adj A).homEquiv (Over.mk f) (Over.mk u)).symm (Over.homMk g hg)).left

@[reassoc (attr := simp)]
lemma localUnitLift_comp (A : C) {B : D} (f : B ⟶ U.obj A) {A' : C}
    (u : A' ⟶ A) (g : B ⟶ U.obj A') (hg : g ≫ U.map u = f) :
    H.localUnitLift A f u g hg ≫ u = H.localLeftMap A f :=
  Over.w (((H.adj A).homEquiv (Over.mk f) (Over.mk u)).symm (Over.homMk g hg))

@[reassoc (attr := simp)]
lemma localUnit_comp_map_localUnitLift (A : C) {B : D} (f : B ⟶ U.obj A) {A' : C}
    (u : A' ⟶ A) (g : B ⟶ U.obj A') (hg : g ≫ U.map u = f) :
    H.localUnit A f ≫ U.map (H.localUnitLift A f u g hg) = g := by
  have h := congrArg CommaMorphism.left
    (((H.adj A).homEquiv (Over.mk f) (Over.mk u)).apply_symm_apply (Over.homMk g hg))
  rw [Adjunction.homEquiv_unit] at h; exact h

/-- Uniqueness part of the universal property of `localUnit`. -/
lemma localUnitLift_uniq (A : C) {B : D} (f : B ⟶ U.obj A) {A' : C}
    (u : A' ⟶ A) (g : B ⟶ U.obj A') (hg : g ≫ U.map u = f)
    {w : H.localObj A f ⟶ A'} (hwu : w ≫ u = H.localLeftMap A f)
    (hwg : H.localUnit A f ≫ U.map w = g) : w = H.localUnitLift A f u g hg := by
  have h1 : (H.adj A).homEquiv (Over.mk f) (Over.mk u) (Over.homMk w hwu) = Over.homMk g hg := by
    ext; rw [Adjunction.homEquiv_unit]; exact hwg
  have h2 := congrArg ((H.adj A).homEquiv (Over.mk f) (Over.mk u)).symm h1
  rw [Equiv.symm_apply_apply] at h2; exact congrArg CommaMorphism.left h2

/-- Endomorphism uniqueness at a local unit over `A`. -/
lemma localObj_end_eq_id (A : C) {B : D} (f : B ⟶ U.obj A) {e : H.localObj A f ⟶ H.localObj A f}
    (h1 : e ≫ H.localLeftMap A f = H.localLeftMap A f)
    (h2 : H.localUnit A f ≫ U.map e = H.localUnit A f) : e = 𝟙 (H.localObj A f) :=
  (H.localUnitLift_uniq A f (H.localLeftMap A f) (H.localUnit A f)
    (H.localUnit_comp_map_localLeftMap A f) h1 h2).trans
    (H.localUnitLift_uniq A f (H.localLeftMap A f) (H.localUnit A f)
      (H.localUnit_comp_map_localLeftMap A f) (w := 𝟙 _) (Category.id_comp _) (by simp)).symm

/-- Commutation 2-square `Over.post U ⋙ Over.map (U.map u) ⟶ Over.map u ⋙ Over.post U`. -/
@[expose] def postMapTwoSquare {A₁ A₂ : C} (u : A₁ ⟶ A₂) :
    TwoSquare (Over.post (X := A₁) U) (Over.map u) (Over.map (U.map u))
      (Over.post (X := A₂) U) where
  app X := Over.homMk (𝟙 (U.obj X.left)) (by
    change 𝟙 _ ≫ U.map (X.hom ≫ u) = U.map X.hom ≫ U.map u; rw [Category.id_comp, U.map_comp])
  naturality _ _ _ := by
    ext; change U.map _ ≫ 𝟙 _ = 𝟙 _ ≫ U.map _; rw [Category.comp_id, Category.id_comp]; rfl

/-- The Beck–Chevalley mate `Over.map (U.map u) ⋙ H.L A₂ ⟶ H.L A₁ ⋙ Over.map u`. -/
@[expose] def beckChevalleyMate {A₁ A₂ : C} (u : A₁ ⟶ A₂) :
    Over.map (U.map u) ⋙ H.L A₂ ⟶ H.L A₁ ⋙ Over.map u :=
  (mateEquiv (H.adj A₁) (H.adj A₂)).symm (postMapTwoSquare (U := U) u)

lemma beckChevalleyMate_def {A₁ A₂ : C} (u : A₁ ⟶ A₂) :
    H.beckChevalleyMate u =
      (mateEquiv (H.adj A₁) (H.adj A₂)).symm (postMapTwoSquare (U := U) u) := rfl

@[reassoc (attr := simp)]
lemma localUnit_comp_map_beckChevalleyMate_app_left {A₁ A₂ : C} (u : A₁ ⟶ A₂)
    {B : D} (f : B ⟶ U.obj A₁) :
    H.localUnit A₂ (f ≫ U.map u) ≫ U.map ((H.beckChevalleyMate u).app (Over.mk f)).left =
      H.localUnit A₁ f := by
  have h := congrArg CommaMorphism.left
    (unit_mateEquiv_symm (H.adj A₁) (H.adj A₂) (postMapTwoSquare (U := U) u) (Over.mk f))
  change H.localUnit A₁ f ≫ 𝟙 _ =
    H.localUnit A₂ (f ≫ U.map u) ≫ U.map ((H.beckChevalleyMate u).app (Over.mk f)).left at h
  rw [Category.comp_id] at h; exact h.symm

@[reassoc (attr := simp)]
lemma beckChevalleyMate_app_left_comp {A₁ A₂ : C} (u : A₁ ⟶ A₂) {B : D} (f : B ⟶ U.obj A₁) :
    ((H.beckChevalleyMate u).app (Over.mk f)).left ≫ H.localLeftMap A₁ f ≫ u =
      H.localLeftMap A₂ (f ≫ U.map u) := Over.w ((H.beckChevalleyMate u).app (Over.mk f))

/-- **Beck–Chevalley theorem for local right adjoints**: for every morphism `u : A₁ ⟶ A₂` in `C`,
the canonical mate `Over.map (U.map u) ⋙ H.L A₂ ⟶ H.L A₁ ⋙ Over.map u` is a natural
isomorphism. -/
theorem isIso_beckChevalleyMate {A₁ A₂ : C} (u : A₁ ⟶ A₂) :
    IsIso (H.beckChevalleyMate u) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  obtain ⟨B, f, rfl⟩ := Over.mk_surjective X
  let σL : H.localObj A₂ (f ≫ U.map u) ⟶ H.localObj A₁ f :=
    ((H.beckChevalleyMate u).app (Over.mk f)).left
  have hσ_fac := H.localUnit_comp_map_beckChevalleyMate_app_left u f
  have hσ_over := H.beckChevalleyMate_app_left_comp u f
  have hw_tri : H.localUnit A₂ (f ≫ U.map u) ≫ U.map (σL ≫ H.localLeftMap A₁ f) = f := by
    rw [U.map_comp, ← Category.assoc, hσ_fac, H.localUnit_comp_map_localLeftMap]
  let w := H.localUnitLift A₁ f (σL ≫ H.localLeftMap A₁ f) (H.localUnit A₂ (f ≫ U.map u)) hw_tri
  have hw_comp := H.localUnitLift_comp A₁ f _ _ hw_tri
  have hw_unit := H.localUnit_comp_map_localUnitLift A₁ f _ _ hw_tri
  have hinv_left : σL ≫ w = 𝟙 (H.localObj A₂ (f ≫ U.map u)) :=
    H.localObj_end_eq_id A₂ (f ≫ U.map u)
      (by
        calc
          (σL ≫ w) ≫ H.localLeftMap A₂ (f ≫ U.map u) =
              σL ≫ w ≫ σL ≫ H.localLeftMap A₁ f ≫ u := by rw [← hσ_over, Category.assoc]
          _ = σL ≫ (w ≫ σL ≫ H.localLeftMap A₁ f) ≫ u := by simp only [Category.assoc]
          _ = σL ≫ H.localLeftMap A₁ f ≫ u := by rw [hw_comp]
          _ = H.localLeftMap A₂ (f ≫ U.map u) := hσ_over)
      (by rw [U.map_comp, ← Category.assoc, hσ_fac, hw_unit])
  have hinv_right : w ≫ σL = 𝟙 (H.localObj A₁ f) :=
    H.localObj_end_eq_id A₁ f (by rw [Category.assoc, hw_comp])
      (by rw [U.map_comp, ← Category.assoc, hw_unit, hσ_fac])
  refine ⟨⟨Over.homMk w ?_, by ext; exact hinv_left, by ext; exact hinv_right⟩⟩
  change w ≫ H.localLeftMap A₂ (f ≫ U.map u) = H.localLeftMap A₁ f ≫ u
  rw [← hσ_over, ← Category.assoc, ← Category.assoc, hinv_right, Category.id_comp]

/-- Induced isomorphism of local-unit objects in `StructuredArrow B U` along `u : A₁ ⟶ A₂`. -/
noncomputable def localUnitArrowCompIso {A₁ A₂ : C} (u : A₁ ⟶ A₂) {B : D} (f : B ⟶ U.obj A₁) :
    H.localUnitArrow A₂ (f ≫ U.map u) ≅ H.localUnitArrow A₁ f :=
  have := H.isIso_beckChevalleyMate u
  have : IsIso ((H.beckChevalleyMate u).app (Over.mk f)) := inferInstance
  StructuredArrow.isoMk (asIso ((H.beckChevalleyMate u).app (Over.mk f)).left)
    (H.localUnit_comp_map_beckChevalleyMate_app_left u f)

/-- Helper isomorphism of local-unit arrows for equal morphisms `f₁ = f₂`. -/
@[expose] def localUnitArrowEqIso (A : C) {B : D} {f₁ f₂ : B ⟶ U.obj A} (h : f₁ = f₂) :
    H.localUnitArrow A f₁ ≅ H.localUnitArrow A f₂ := eqToIso (by subst h; rfl)

/-- Idempotence of local units: `η^A_f ≅ η^{A_f}_{η^A_f}` in `StructuredArrow B U`. -/
noncomputable def localUnitSelfIso (A : C) {B : D} (f : B ⟶ U.obj A) :
    H.localUnitArrow A f ≅ H.localUnitArrow (H.localObj A f) (H.localUnit A f) :=
  H.localUnitArrowEqIso A (H.localUnit_comp_map_localLeftMap A f).symm ≪≫
    H.localUnitArrowCompIso (H.localLeftMap A f) (H.localUnit A f)

/-- Underlying object isomorphism `A_f ≅ A_{η^A_f}` in `C`. -/
noncomputable def localObjSelfIso (A : C) {B : D} (f : B ⟶ U.obj A) :
    H.localObj A f ≅ H.localObj (H.localObj A f) (H.localUnit A f) :=
  (StructuredArrow.proj B U).mapIso (H.localUnitSelfIso A f)

/-- For any `f : B ⟶ U.obj A`, `L_{A_f}(η^A_f) : A_{η^A_f} ⟶ A_f` is an isomorphism in `C`. -/
theorem isIso_localLeftMap_localUnit (A : C) {B : D} (f : B ⟶ U.obj A) :
    IsIso (H.localLeftMap (H.localObj A f) (H.localUnit A f)) := by
  let eHom : H.localObj A f ⟶ H.localObj (H.localObj A f) (H.localUnit A f) :=
    (H.localUnitSelfIso A f).hom.right
  have : IsIso eHom := (StructuredArrow.proj B U).map_isIso (H.localUnitSelfIso A f).hom
  have heHom_unit : H.localUnit A f ≫ U.map eHom = H.localUnit (H.localObj A f) (H.localUnit A f) :=
    StructuredArrow.w (H.localUnitSelfIso A f).hom
  have heq : eHom ≫ H.localLeftMap (H.localObj A f) (H.localUnit A f) = 𝟙 (H.localObj A f) :=
    H.localObj_end_eq_id A f
      (by
        have hbc := H.beckChevalleyMate_app_left_comp (H.localLeftMap A f) (H.localUnit A f)
        have hfac := H.localUnit_comp_map_localLeftMap A f
        have hstep : eHom ≫ H.localLeftMap (H.localObj A f) (H.localUnit A f) ≫
            H.localLeftMap A f = (H.localUnitArrowEqIso A hfac.symm).hom.right ≫
              H.localLeftMap A (H.localUnit A f ≫ U.map (H.localLeftMap A f)) := by
          change ((H.localUnitArrowEqIso A hfac.symm).hom.right ≫
            ((H.beckChevalleyMate (H.localLeftMap A f)).app (Over.mk (H.localUnit A f))).left) ≫
            H.localLeftMap (H.localObj A f) (H.localUnit A f) ≫ H.localLeftMap A f = _
          rw [Category.assoc, hbc]
        rw [Category.assoc, hstep]
        generalize H.localUnit A f ≫ U.map (H.localLeftMap A f) = f' at hfac ⊢
        cases hfac; simp [localUnitArrowEqIso])
      (by rw [U.map_comp, ← Category.assoc, heHom_unit, H.localUnit_comp_map_localLeftMap])
  have : IsIso (eHom ≫ H.localLeftMap (H.localObj A f) (H.localUnit A f)) := by
    rw [heq]; infer_instance
  exact IsIso.of_isIso_comp_left eHom (H.localLeftMap (H.localObj A f) (H.localUnit A f))

/-- Any morphism `u : A_{f₁} ⟶ A_{f₂}` in `C` satisfying `η^{A₁}_{f₁} ≫ U.map u = η^{A₂}_{f₂}`
is an isomorphism. -/
theorem isIso_of_localUnit_fac {A₁ A₂ : C} {B : D} (f₁ : B ⟶ U.obj A₁) (f₂ : B ⟶ U.obj A₂)
    (u : H.localObj A₁ f₁ ⟶ H.localObj A₂ f₂)
    (hu : H.localUnit A₁ f₁ ≫ U.map u = H.localUnit A₂ f₂) : IsIso u := by
  have : IsIso (H.beckChevalleyMate u) := H.isIso_beckChevalleyMate u
  have : IsIso ((H.beckChevalleyMate u).app (Over.mk (H.localUnit A₁ f₁))) := inferInstance
  have : IsIso ((H.beckChevalleyMate u).app (Over.mk (H.localUnit A₁ f₁))).left := inferInstance
  have : IsIso (H.localLeftMap (H.localObj A₁ f₁) (H.localUnit A₁ f₁)) :=
    H.isIso_localLeftMap_localUnit A₁ f₁
  have hRHS : IsIso (H.localLeftMap (H.localObj A₂ f₂) (H.localUnit A₁ f₁ ≫ U.map u)) := by
    have h2 := H.isIso_localLeftMap_localUnit A₂ f₂
    generalize H.localUnit A₁ f₁ ≫ U.map u = g at hu ⊢; cases hu; exact h2
  have : IsIso (((H.beckChevalleyMate u).app (Over.mk (H.localUnit A₁ f₁))).left ≫
      (H.localLeftMap (H.localObj A₁ f₁) (H.localUnit A₁ f₁) ≫ u)) := by
    rw [H.beckChevalleyMate_app_left_comp u (H.localUnit A₁ f₁)]; exact hRHS
  have : IsIso (H.localLeftMap (H.localObj A₁ f₁) (H.localUnit A₁ f₁) ≫ u) :=
    IsIso.of_isIso_comp_left ((H.beckChevalleyMate u).app (Over.mk (H.localUnit A₁ f₁))).left _
  exact IsIso.of_isIso_comp_left (H.localLeftMap (H.localObj A₁ f₁) (H.localUnit A₁ f₁)) u

/-- Any two structured arrows in the same connected component of `StructuredArrow B U` have
isomorphic local units in `StructuredArrow B U`. -/
theorem localUnit_iso_of_connected {B : D} {X Y : StructuredArrow B U} (h : Zigzag X Y) :
    Nonempty (H.localUnitArrow X.right X.hom ≅ H.localUnitArrow Y.right Y.hom) := by
  induction h with
  | refl => exact ⟨Iso.refl _⟩
  | tail _ hzag ih =>
    rcases ih with ⟨e⟩
    rcases hzag with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
    · exact ⟨e ≪≫ (H.localUnitArrowCompIso φ.right _).symm ≪≫
        H.localUnitArrowEqIso _ (StructuredArrow.w φ)⟩
    · exact ⟨e ≪≫ H.localUnitArrowEqIso _ (StructuredArrow.w φ).symm ≪≫
        H.localUnitArrowCompIso φ.right _⟩

/-- For any `f : B ⟶ U.obj A`, the local unit `η^A_f` together with `L_A(f)` is initial in
`Over (StructuredArrow.mk f)`. -/
def isInitialLocalUnitOver (A : C) {B : D} (f : B ⟶ U.obj A) :
    IsInitial (Over.mk (H.localUnitToArrow A f) : Over (StructuredArrow.mk f)) :=
  IsInitial.ofUniqueHom
    (fun Y ↦ Over.homMk
      (StructuredArrow.homMk
        (H.localUnitLift A f Y.hom.right Y.left.hom (StructuredArrow.w Y.hom))
        (H.localUnit_comp_map_localUnitLift A f Y.hom.right Y.left.hom (StructuredArrow.w Y.hom)))
      (by ext; exact H.localUnitLift_comp A f Y.hom.right Y.left.hom (StructuredArrow.w Y.hom)))
    (fun Y m ↦ by
      ext1; ext1
      exact H.localUnitLift_uniq A f Y.hom.right Y.left.hom (StructuredArrow.w Y.hom)
        (congrArg CommaMorphism.right (Over.w m)) (StructuredArrow.w m.left))

/-- When `C` has equalizers and `U` preserves them, every local unit `η^A_f` is rigid. -/
theorem localUnit_rigid_of_preservesEqualizers [HasEqualizers C]
    [PreservesLimitsOfShape WalkingParallelPair U]
    (A : C) {B : D} (f : B ⟶ U.obj A) {A' : C} (u₁ u₂ : H.localObj A f ⟶ A')
    (h : H.localUnit A f ≫ U.map u₁ = H.localUnit A f ≫ U.map u₂) : u₁ = u₂ := by
  let e : equalizer u₁ u₂ ⟶ H.localObj A f := equalizer.ι u₁ u₂
  let hEq := isLimitForkMapOfIsLimit U (equalizer.condition u₁ u₂) (equalizerIsEqualizer u₁ u₂)
  let l : B ⟶ U.obj (equalizer u₁ u₂) := hEq.lift (Fork.ofι (H.localUnit A f) h)
  have hl : l ≫ U.map e = H.localUnit A f := hEq.fac _ WalkingParallelPair.zero
  have hltri : l ≫ U.map (e ≫ H.localLeftMap A f) = f := by
    rw [U.map_comp, ← Category.assoc, hl, H.localUnit_comp_map_localLeftMap]
  let w := H.localUnitLift A f (e ≫ H.localLeftMap A f) l hltri
  have hwe : w ≫ e = 𝟙 (H.localObj A f) :=
    H.localObj_end_eq_id A f
      (by rw [Category.assoc]; exact H.localUnitLift_comp A f (e ≫ H.localLeftMap A f) l hltri)
      (by rw [U.map_comp, ← Category.assoc, H.localUnit_comp_map_localUnitLift, hl])
  calc
    u₁ = (w ≫ e) ≫ u₁ := by rw [hwe, Category.id_comp]
    _ = w ≫ (e ≫ u₁) := Category.assoc _ _ _
    _ = w ≫ (e ≫ u₂) := by rw [equalizer.condition]
    _ = (w ≫ e) ≫ u₂ := (Category.assoc _ _ _).symm
    _ = u₂ := by rw [hwe, Category.id_comp]

end LocalAdjunction

/-- Every right multi-adjoint is a local right adjoint. -/
theorem isLocalRightAdjoint_of_isRightMultiAdjoint (U : C ⥤ D) [h : IsRightMultiAdjoint.{w} U] :
    IsLocalRightAdjoint U := by
  refine ⟨fun A ↦ ?_⟩
  have : ∀ X : Over (U.obj A), HasInitial (StructuredArrow X (Over.post (X := A) U)) := by
    intro X
    obtain ⟨B, f, rfl⟩ := Over.mk_surjective X
    obtain ⟨M⟩ := (h.hasMultiInitialFamily B).nonempty
    let i₀ := M.index (StructuredArrow.mk f)
    let t₀ : M.obj i₀ ⟶ StructuredArrow.mk f := M.toObj (StructuredArrow.mk f)
    let initObj : StructuredArrow (Over.mk f) (Over.post (X := A) U) :=
      StructuredArrow.mk (Y := Over.mk t₀.right) (Over.homMk (M.obj i₀).hom (StructuredArrow.w t₀))
    refine (IsInitial.ofUniqueHom (X := initObj)
      (fun Y ↦ by
        let φY : StructuredArrow.mk Y.hom.left ⟶ StructuredArrow.mk f :=
          StructuredArrow.homMk Y.right.hom (Over.w Y.hom)
        have hi := M.index_eq_of_arrow φY
        let m : M.obj i₀ ⟶ StructuredArrow.mk Y.hom.left :=
          eqToHom (congrArg M.obj hi.symm) ≫ M.toObj (StructuredArrow.mk Y.hom.left)
        refine StructuredArrow.homMk
          (Over.homMk m.right (congrArg CommaMorphism.right (M.hom_ext (f := m ≫ φY) (g := t₀)))) ?_
        ext; exact StructuredArrow.w m)
      (fun Y g ↦ by
        ext1; ext1
        let g' : M.obj i₀ ⟶ StructuredArrow.mk Y.hom.left :=
          StructuredArrow.homMk g.right.left (congrArg CommaMorphism.left (StructuredArrow.w g))
        exact congrArg CommaMorphism.right (M.hom_ext (f := g')
          (g := eqToHom (congrArg M.obj (M.index_eq_of_hom g')) ≫ M.toObj _)))).hasInitial
  exact isRightAdjointOfStructuredArrowInitials (Over.post (X := A) U)

/-- Every right multi-adjoint satisfies the `w`-small solution set condition. -/
theorem solutionSetCondition_of_isRightMultiAdjoint (U : C ⥤ D) [h : IsRightMultiAdjoint.{w} U] :
    SolutionSetCondition.{w} U := fun B ↦ by
  obtain ⟨M⟩ := (h.hasMultiInitialFamily B).nonempty
  exact ⟨M.I, fun i ↦ (M.obj i).right, fun i ↦ (M.obj i).hom, fun _ f ↦
    ⟨M.index (StructuredArrow.mk f), (M.toObj (StructuredArrow.mk f)).right,
      StructuredArrow.w (M.toObj (StructuredArrow.mk f))⟩⟩

/-- Every local right adjoint preserves all `w`-small wide pullbacks. -/
theorem preservesWidePullbacks_of_isLocalRightAdjoint (U : C ⥤ D) [h : IsLocalRightAdjoint U]
    (J : Type w) : PreservesLimitsOfShape (WidePullbackShape J) U :=
  (preservesWidePullback_iff_forall_preservesProducts_over U J).2 fun A ↦
    have := h.isRightAdjoint_overPost A; inferInstance

/-- Given a connected cone `s` over `F ⋙ U` and a multi-initial family `M` in
`StructuredArrow s.pt U`, all legs `s.π.app j` share the same index in `M.I`. -/
lemma multiInitial_index_cone_const {J : Type u} [Category.{v} J] [IsConnected J]
    {U : C ⥤ D} {F : J ⥤ C} (s : Cone (F ⋙ U))
    (M : MultiInitialFamily.{w} (StructuredArrow s.pt U)) (j k : J) :
    M.index (StructuredArrow.mk (s.π.app j)) = M.index (StructuredArrow.mk (s.π.app k)) :=
  constant_of_preserves_morphisms (fun l ↦ M.index (StructuredArrow.mk (s.π.app l)))
    (fun _ _ f ↦ M.index_eq_of_arrow (StructuredArrow.homMk (F.map f) (by simpa using s.w f))) j k

/-- The cone over `F` induced by a connected cone `s` over `F ⋙ U` and a multi-initial family. -/
noncomputable abbrev coneOfMultiInitial {J : Type u} [Category.{v} J] [IsConnected J]
    {U : C ⥤ D} {F : J ⥤ C} (s : Cone (F ⋙ U))
    (M : MultiInitialFamily.{w} (StructuredArrow s.pt U)) : Cone F :=
  let j₀ : J := Classical.arbitrary J
  let i₀ := M.index (StructuredArrow.mk (s.π.app j₀))
  { pt := (M.obj i₀).right
    π :=
      { app := fun j ↦
          (eqToHom (congrArg M.obj (multiInitial_index_cone_const s M j j₀).symm) ≫
            M.toObj (StructuredArrow.mk (s.π.app j))).right
        naturality := fun j k f ↦ by
          dsimp; rw [Category.id_comp]
          let m₁ : M.obj i₀ ⟶ StructuredArrow.mk (s.π.app k) :=
            eqToHom (congrArg M.obj (multiInitial_index_cone_const s M j j₀).symm) ≫
              M.toObj (StructuredArrow.mk (s.π.app j)) ≫
              StructuredArrow.homMk (F.map f) (by simpa using s.w f)
          let m₂ : M.obj i₀ ⟶ StructuredArrow.mk (s.π.app k) :=
            eqToHom (congrArg M.obj (multiInitial_index_cone_const s M k j₀).symm) ≫
              M.toObj (StructuredArrow.mk (s.π.app k))
          have h12 : m₂.right = m₁.right := congrArg CommaMorphism.right M.hom_ext
          simpa [m₁, m₂, Category.assoc] using h12 } }

/-- Every right multi-adjoint preserves all connected limits of any shape `J`. -/
theorem preservesLimitsOfShape_of_isRightMultiAdjoint_of_isConnected
    (U : C ⥤ D) [h : IsRightMultiAdjoint.{w} U]
    (J : Type u) [Category.{v} J] [IsConnected J] : PreservesLimitsOfShape J U := by
  refine ⟨fun {F} ↦ ⟨fun {c} hc ↦ ⟨IsLimit.mk (fun s ↦ ?_) (fun s j ↦ ?_) (fun s m hm ↦ ?_)⟩⟩⟩
  · let M := (h.hasMultiInitialFamily s.pt).nonempty.some
    exact (M.obj (M.index (StructuredArrow.mk (s.π.app (Classical.arbitrary J))))).hom ≫
      U.map (hc.lift (coneOfMultiInitial s M))
  · dsimp
    let M := (h.hasMultiInitialFamily s.pt).nonempty.some
    let j₀ : J := Classical.arbitrary J
    rw [Category.assoc, ← U.map_comp, hc.fac (coneOfMultiInitial s M) j]
    exact StructuredArrow.w
      (eqToHom (congrArg M.obj (multiInitial_index_cone_const s M j j₀).symm) ≫
        M.toObj (StructuredArrow.mk (s.π.app j)))
  · let M := (h.hasMultiInitialFamily s.pt).nonempty.some
    let j₀ : J := Classical.arbitrary J
    let i₀ := M.index (StructuredArrow.mk (s.π.app j₀))
    have him : M.index (StructuredArrow.mk m) = i₀ :=
      M.index_eq_of_arrow (StructuredArrow.homMk (c.π.app j₀) (by simpa using hm j₀))
    let q : M.obj i₀ ⟶ StructuredArrow.mk m :=
      eqToHom (congrArg M.obj him.symm) ≫ M.toObj (StructuredArrow.mk m)
    have hq_eq : q.right = hc.lift (coneOfMultiInitial s M) := by
      refine hc.uniq (coneOfMultiInitial s M) q.right fun j ↦ ?_
      let m₁ : M.obj i₀ ⟶ StructuredArrow.mk (s.π.app j) :=
        q ≫ StructuredArrow.homMk (c.π.app j) (by simpa using hm j)
      let m₂ : M.obj i₀ ⟶ StructuredArrow.mk (s.π.app j) :=
        eqToHom (congrArg M.obj (multiInitial_index_cone_const s M j j₀).symm) ≫
          M.toObj (StructuredArrow.mk (s.π.app j))
      exact congrArg CommaMorphism.right (M.hom_ext (f := m₁) (g := m₂))
    change m = (M.obj i₀).hom ≫ U.map (hc.lift (coneOfMultiInitial s M))
    rw [← hq_eq]; exact (StructuredArrow.w q).symm

/-- Every right multi-adjoint preserves all `w`-small connected limits. -/
theorem preservesConnectedLimits_of_isRightMultiAdjoint (U : C ⥤ D)
    [IsRightMultiAdjoint.{w'} U] : PreservesConnectedLimits.{w} U :=
  ⟨fun J _ _ ↦ preservesLimitsOfShape_of_isRightMultiAdjoint_of_isConnected U J⟩

end MultiAndLocalAdjoints

/-! ### 5. Sharp multi-adjoint functor theorems -/

section MultiAdjointFunctorTheorems

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (U : C ⥤ D)

/-- **Multi-adjoint criterion from local right adjointness + rigidity + solution set condition**. -/
theorem isRightMultiAdjoint_of_isLocalRightAdjoint (H : LocalAdjunction U)
    (hRigid : ∀ (A : C) {B : D} (f : B ⟶ U.obj A) {A' : C} (u₁ u₂ : H.localObj A f ⟶ A'),
      H.localUnit A f ≫ U.map u₁ = H.localUnit A f ≫ U.map u₂ → u₁ = u₂)
    (hSSC : SolutionSetCondition.{w} U) : IsRightMultiAdjoint.{w} U := by
  refine ⟨fun B ↦ ?_⟩
  rw [hasMultiInitialFamily_iff_small_and_hasInitial_component]
  constructor
  · obtain ⟨ι, _, f, hfac⟩ := hSSC B
    refine small_of_surjective (f := fun i : ι ↦ ConnectedComponents.mk (StructuredArrow.mk (f i)))
      fun c ↦ ?_
    induction c using Quotient.inductionOn' with
    | h X =>
      obtain ⟨i, g, hg⟩ := hfac X.right X.hom
      exact ⟨i, Quotient.sound' (Zigzag.of_hom (StructuredArrow.homMk g hg))⟩
  · intro c
    induction c using Quotient.inductionOn' with
    | h X =>
      let initObj : (ConnectedComponents.mk X).Component :=
        ⟨H.localUnitArrow X.right X.hom,
          Quotient.sound' (Zigzag.of_hom (H.localUnitToArrow X.right X.hom))⟩
      let toComp (Y : (ConnectedComponents.mk X).Component) : initObj ⟶ Y :=
        ObjectProperty.homMk
          ((H.localUnit_iso_of_connected (Quotient.exact' Y.property).symm).some.hom ≫
            H.localUnitToArrow Y.obj.right Y.obj.hom)
      refine (IsInitial.ofUniqueHom (X := initObj) toComp (fun Y m ↦ by
        ext1; ext1
        exact hRigid X.right X.hom _ _
          ((StructuredArrow.w m.hom).trans (StructuredArrow.w (toComp Y).hom).symm))).hasInitial

/-- A local right adjoint from a category with equalizers that preserves equalizers and satisfies
`SolutionSetCondition.{w} U` is a `w`-small right multi-adjoint. -/
theorem isRightMultiAdjoint_of_isLocalRightAdjoint_of_preservesEqualizers
    [IsLocalRightAdjoint U] [HasEqualizers C] [PreservesLimitsOfShape WalkingParallelPair U]
    (hSSC : SolutionSetCondition.{w} U) : IsRightMultiAdjoint.{w} U :=
  let H := LocalAdjunction.ofIsLocalRightAdjoint U
  isRightMultiAdjoint_of_isLocalRightAdjoint U H
    (fun A _ f _ u₁ u₂ h ↦ H.localUnit_rigid_of_preservesEqualizers A f u₁ u₂ h) hSSC

/-- **Freyd-style multi-adjoint functor theorem** (repaired for connected limits):
when `C` is locally `w`-small and has `w`-small connected limits, `U : C ⥤ D` is a `w`-small
right multi-adjoint iff it satisfies `SolutionSetCondition.{w} U` and preserves `w`-small
connected limits. -/
theorem isRightMultiAdjoint_iff_solutionSetCondition_preservesConnectedLimits
    [LocallySmall.{w} C] [HasConnectedLimits.{w} C] :
    IsRightMultiAdjoint.{w} U ↔
      SolutionSetCondition.{w} U ∧ PreservesConnectedLimits.{w} U := by
  constructor
  · intro _; exact ⟨solutionSetCondition_of_isRightMultiAdjoint U,
      preservesConnectedLimits_of_isRightMultiAdjoint U⟩
  · rintro ⟨hSSC, _⟩
    have hLoc : IsLocalRightAdjoint U := by
      refine ⟨fun A ↦ ?_⟩
      have : HasLimitsOfSize.{w, w} (Over A) := inferInstance
      have : PreservesLimitsOfShape WalkingParallelPair (Over.post (X := A) U) :=
        ⟨fun {K} ↦
          have : PreservesLimit K (Over.post (X := A) U ⋙ Over.forget (U.obj A)) :=
            inferInstanceAs <| PreservesLimit K (Over.forget A ⋙ U)
          _root_.CategoryTheory.Limits.preservesLimit_of_reflects_of_preserves _
            (Over.forget (U.obj A))⟩
      have : ∀ J : Type w, PreservesLimitsOfShape (Discrete J) (Over.post (X := A) U) :=
        fun J ↦ (preservesWidePullback_iff_forall_preservesProducts_over U J).1 inferInstance A
      have : PreservesLimitsOfSize.{w, w} (Over.post (X := A) U) :=
        preservesLimits_of_preservesEqualizers_and_products (Over.post (X := A) U)
      have hSSC_over : SolutionSetCondition.{w} (Over.post (X := A) U) := by
        intro X
        obtain ⟨B, f, rfl⟩ := Over.mk_surjective X
        obtain ⟨ι, G, g, hfac⟩ := hSSC B
        let idx := Σ i : ι, Shrink.{w} { u : G i ⟶ A // g i ≫ U.map u = f }
        refine ⟨idx, fun p ↦ Over.mk ((equivShrink.{w} _).symm p.2).1,
          fun p ↦ Over.homMk (g p.1) ((equivShrink.{w} _).symm p.2).2, fun Y h ↦ ?_⟩
        obtain ⟨i, k, hk⟩ := hfac Y.left h.left
        have hku : g i ≫ U.map (k ≫ Y.hom) = f := by
          rw [U.map_comp, ← Category.assoc, hk]; exact Over.w h
        let p : idx := ⟨i, equivShrink.{w} _ ⟨k ≫ Y.hom, hku⟩⟩
        have hp : ((equivShrink.{w} _).symm p.2).1 = k ≫ Y.hom := by simp [p]
        exact ⟨p, Over.homMk k (by simp [hp]), by ext; exact hk⟩
      have : LocallySmall.{w} (Over A) :=
        ⟨fun X Y ↦ small_of_injective (f := fun m : X ⟶ Y ↦ m.left) (fun _ _ h ↦ by ext; exact h)⟩
      exact isRightAdjoint_of_preservesLimits_of_solutionSetCondition (Over.post (X := A) U)
        hSSC_over
    exact isRightMultiAdjoint_of_isLocalRightAdjoint_of_preservesEqualizers U hSSC

end MultiAdjointFunctorTheorems

/-! ### 6. Co-nerve, coproducts of corepresentables, and elements characterizations -/

section CoNerve

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (U : C ⥤ D)

/-- The co-nerve functor `coNerve U : Dᵒᵖ ⥤ (C ⥤ Type v₂)` sending `op B` to `A ↦ (B ⟶ U.obj A)`. -/
@[expose] def coNerve : Dᵒᵖ ⥤ (C ⥤ Type v₂) where
  obj B := U ⋙ coyoneda.obj B
  map f := Functor.whiskerLeft U (coyoneda.map f)
  map_id B := by ext A g; simp
  map_comp f g := by ext A h; simp

@[simp]
lemma coNerve_obj_obj (B : Dᵒᵖ) (A : C) : ((coNerve U).obj B).obj A = (unop B ⟶ U.obj A) := rfl

lemma coNerve_obj_map (B : Dᵒᵖ) {A₁ A₂ : C} (u : A₁ ⟶ A₂) (f : unop B ⟶ U.obj A₁) :
    ((coNerve U).obj B).map u f = f ≫ U.map u := rfl

/-- The category of elements `((coNerve U).obj (op B)).Elements` is equivalent to
`StructuredArrow B U`. -/
@[expose] def coNerveElementsEquivStructuredArrow (B : D) :
    ((coNerve U).obj (op B)).Elements ≌ StructuredArrow B U where
  functor :=
    { obj := fun x ↦ StructuredArrow.mk x.val
      map := fun f ↦ StructuredArrow.homMk f.hom f.map_val }
  inverse :=
    { obj := fun X ↦ Functor.elementsMk _ X.right X.hom
      map := fun f ↦ Functor.Elements.homMk f.right (StructuredArrow.w f) }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- For a `v`-small right multi-adjoint `U : C ⥤ D`, `(coNerve U).obj (op B)` is isomorphic in
`C ⥤ Type v` to `∐ fun i : M.I ↦ coyoneda.obj (op (M.obj i).right)`. -/
noncomputable def coNerveIsoCoprodCoyoneda {C : Type u₁} [Category.{v} C]
    {D : Type u₂} [Category.{v} D] (U : C ⥤ D) {B : D}
    (M : MultiInitialFamily.{v} (StructuredArrow B U)) :
    (coNerve U).obj (op B) ≅ ∐ fun i : M.I ↦ coyoneda.obj (op (M.obj i).right) := by
  let F : Discrete M.I ⥤ (C ⥤ Type v) := Discrete.functor fun i ↦ coyoneda.obj (op (M.obj i).right)
  let c : Cocone F :=
    { pt := (coNerve U).obj (op B)
      ι := Discrete.natTrans fun ⟨i⟩ ↦
        { app := fun A ↦ TypeCat.ofHom fun (u : (M.obj i).right ⟶ A) ↦ (M.obj i).hom ≫ U.map u
          naturality := fun A₁ A₂ g ↦ by
            ext u
            change (M.obj i).hom ≫ U.map (u ≫ g) = ((M.obj i).hom ≫ U.map u) ≫ U.map g
            rw [U.map_comp, Category.assoc] } }
  have hc : IsColimit c :=
    evaluationJointlyReflectsColimits _ fun A ↦ IsColimit.mk
      (fun s ↦ TypeCat.ofHom fun (f : B ⟶ U.obj A) ↦
        (s.ι.app ⟨M.index (StructuredArrow.mk f)⟩) (M.toObj (StructuredArrow.mk f)).right)
      (fun s ⟨i⟩ ↦ by
        ext u
        let X : StructuredArrow B U := StructuredArrow.mk ((M.obj i).hom ≫ U.map u)
        have hpair : (⟨M.index X, (M.toObj X).right⟩ : Σ j : M.I, (M.obj j).right ⟶ A) =
            ⟨i, u⟩ := by
          have haux : ∀ p q : (j : M.I) × (M.obj j ⟶ X), p = q →
              (⟨p.1, p.2.right⟩ : Σ j : M.I, (M.obj j).right ⟶ A) = ⟨q.1, q.2.right⟩ := by
            rintro p _ rfl; rfl
          exact haux _ ⟨i, StructuredArrow.homMk u rfl⟩ ((M.uniqueHom X).uniq _).symm
        change (s.ι.app ⟨M.index X⟩) (M.toObj X).right = (s.ι.app ⟨i⟩) u
        exact congrArg (fun p : Σ j : M.I, (M.obj j).right ⟶ A ↦ (s.ι.app ⟨p.1⟩) p.2) hpair)
      (fun s g hg ↦ by
        ext f
        have hgi := ConcreteCategory.congr_hom (hg ⟨M.index (StructuredArrow.mk f)⟩)
          (M.toObj (StructuredArrow.mk f)).right
        change g ((M.obj (M.index (StructuredArrow.mk f))).hom ≫
            U.map (M.toObj (StructuredArrow.mk f)).right) = _ at hgi
        rw [StructuredArrow.w (M.toObj (StructuredArrow.mk f))] at hgi; exact hgi)
  exact hc.coconePointUniqueUpToIso (colimit.isColimit F)

/-- Componentwise limit characterization of right multi-adjoints via the category of elements
of the co-nerve. -/
theorem isRightMultiAdjoint_iff_coNerve_elements_connected_limit :
    IsRightMultiAdjoint.{w} U ↔
      ∀ B : D,
        Small.{w} (ConnectedComponents ((coNerve U).obj (op B)).Elements) ∧
          ∀ c : ConnectedComponents ((coNerve U).obj (op B)).Elements,
            ∃ (limCone : Cone (c.ι ⋙ Functor.Elements.π ((coNerve U).obj (op B)))),
              Nonempty (IsLimit limCone) ∧ Nonempty (IsLimit (U.mapCone limCone)) := by
  constructor
  · intro h B
    have hE := hasMultiInitialFamily_of_equivalence (coNerveElementsEquivStructuredArrow U B)
      (hD := h.hasMultiInitialFamily B)
    rw [hasMultiInitialFamily_iff_small_and_hasInitial_component] at hE
    refine ⟨hE.1, fun c ↦ ?_⟩
    have : HasInitial c.Component := hE.2 c
    let initObj : c.Component := ⊥_ c.Component
    let limCone : Cone (c.ι ⋙ Functor.Elements.π ((coNerve U).obj (op B))) :=
      { pt := initObj.obj.obj
        π :=
          { app := fun X ↦ (initial.to X).hom.hom
            naturality := fun X Y f ↦ by
              dsimp; rw [Category.id_comp]
              exact (congrArg (fun m ↦ m.hom.hom) (initial.hom_ext (initial.to X ≫ f)
                (initial.to Y))).symm } }
    have hLim : IsLimit limCone :=
      { lift := fun s ↦ s.π.app initObj
        fac := fun s X ↦ by
          change s.π.app initObj ≫ (initial.to X).hom.hom = s.π.app X; exact s.w (initial.to X)
        uniq := fun s m hm ↦ by
          have hid : (initial.to initObj : initObj ⟶ initObj) = 𝟙 initObj := initial.hom_ext _ _
          have h0 : m ≫ (initial.to initObj).hom.hom = s.π.app initObj := hm initObj
          rw [hid] at h0; exact (Category.comp_id m).symm.trans h0 }
    have : PreservesLimitsOfShape c.Component U :=
      preservesLimitsOfShape_of_isRightMultiAdjoint_of_isConnected U c.Component
    exact ⟨limCone, ⟨hLim⟩, ⟨isLimitOfPreserves U hLim⟩⟩
  · intro h
    refine ⟨fun B ↦ ?_⟩
    have hE : HasMultiInitialFamily.{w} ((coNerve U).obj (op B)).Elements := by
      rw [hasMultiInitialFamily_iff_small_and_hasInitial_component]
      obtain ⟨hSmall, hComp⟩ := h B
      refine ⟨hSmall, fun c ↦ ?_⟩
      obtain ⟨limCone, ⟨hLim⟩, ⟨hULim⟩⟩ := hComp c
      let coneU : Cone ((c.ι ⋙ Functor.Elements.π ((coNerve U).obj (op B))) ⋙ U) :=
        { pt := B
          π :=
            { app := fun X ↦ (X.obj.val : B ⟶ U.obj X.obj.obj)
              naturality := fun X Y f ↦ by
                have hmv : (X.obj.val : B ⟶ U.obj X.obj.obj) ≫ U.map f.hom.hom = Y.obj.val :=
                  f.hom.map_val
                change 𝟙 B ≫ (Y.obj.val : B ⟶ U.obj Y.obj.obj) =
                  (X.obj.val : B ⟶ U.obj X.obj.obj) ≫ U.map f.hom.hom
                rw [hmv]; exact Category.id_comp _ } }
      let η : B ⟶ U.obj limCone.pt := hULim.lift coneU
      have hη_fac (X : c.Component) : η ≫ U.map (limCone.π.app X) = X.obj.val := hULim.fac coneU X
      let x₀ : ((coNerve U).obj (op B)).Elements := Functor.elementsMk _ limCone.pt η
      let X₀ : c.Component := Classical.arbitrary c.Component
      let initObj : c.Component := ⟨x₀,
        (Quotient.sound' (Zigzag.of_hom
          (Functor.Elements.homMk (limCone.π.app X₀) (hη_fac X₀)))).trans X₀.property⟩
      refine (IsInitial.ofUniqueHom (X := initObj)
        (fun X ↦ ObjectProperty.homMk (Functor.Elements.homMk (limCone.π.app X) (hη_fac X)))
        (fun X m ↦ by
          ext1; ext1
          have he_id : limCone.π.app initObj = 𝟙 limCone.pt :=
            hLim.hom_ext fun Y ↦
              (limCone.w (ObjectProperty.homMk
                (Functor.Elements.homMk (limCone.π.app Y) (hη_fac Y)) : initObj ⟶ Y)).trans
                (Category.id_comp _).symm
          calc
            m.hom.hom = 𝟙 limCone.pt ≫ m.hom.hom := (Category.id_comp _).symm
            _ = limCone.π.app initObj ≫ m.hom.hom := by rw [he_id]
            _ = limCone.π.app X := limCone.w m)).hasInitial
    exact hasMultiInitialFamily_of_equivalence (coNerveElementsEquivStructuredArrow U B).symm

/-- Local right adjointness characterization via the category of elements of the co-nerve:
`U` is a local right adjoint iff `Over x` has an initial object for every `B : D` and every
`x : ((coNerve U).obj (op B)).Elements`. -/
theorem isLocalRightAdjoint_iff_coNerve_elements_component_localInitial :
    IsLocalRightAdjoint U ↔
      ∀ (B : D) (x : ((coNerve U).obj (op B)).Elements), HasInitial (Over x) := by
  constructor
  · intro _ B x
    let H := LocalAdjunction.ofIsLocalRightAdjoint U
    let e := coNerveElementsEquivStructuredArrow U B
    let eOver : Over x ≌ Over (e.functor.obj x) :=
      { functor := Over.post e.functor
        inverse := Over.post e.inverse ⋙ Over.map (e.unitIso.inv.app x)
        unitIso := NatIso.ofComponents (fun Y ↦ Over.isoMk (e.unitIso.app Y.left))
        counitIso := NatIso.ofComponents (fun Y ↦ Over.isoMk (e.counitIso.app Y.left)) }
    have : HasInitial (Over (e.functor.obj x)) :=
      (H.isInitialLocalUnitOver x.obj x.val).hasInitial
    exact hasInitial_of_equivalence eOver.functor
  · intro h
    refine ⟨fun A ↦ ?_⟩
    have : ∀ X : Over (U.obj A), HasInitial (StructuredArrow X (Over.post (X := A) U)) := by
      intro X
      obtain ⟨B, f, rfl⟩ := Over.mk_surjective X
      let x : ((coNerve U).obj (op B)).Elements := Functor.elementsMk _ A f
      have : HasInitial (Over x) := h B x
      let e : StructuredArrow (Over.mk f) (Over.post (X := A) U) ≌ Over x :=
        { functor :=
            { obj := fun Y ↦ Over.mk (X := x) (Y := Functor.elementsMk _ Y.right.left Y.hom.left)
                (Functor.Elements.homMk Y.right.hom (Over.w Y.hom))
              map := fun m ↦ Over.homMk (Functor.Elements.homMk m.right.left
                (congrArg CommaMorphism.left (StructuredArrow.w m)))
                (by ext; exact Over.w m.right) }
          inverse :=
            { obj := fun Y ↦ StructuredArrow.mk (Y := Over.mk Y.hom.hom)
                (Over.homMk Y.left.val Y.hom.map_val)
              map := fun m ↦ StructuredArrow.homMk
                (Over.homMk m.left.hom (congrArg Functor.Elements.Hom.hom (Over.w m)))
                (by ext; exact m.left.map_val) }
          unitIso := Iso.refl _
          counitIso := Iso.refl _
          functor_unitIso_comp := fun _ ↦ by
            apply Over.OverMorphism.ext; apply Functor.Elements.hom_ext; exact Category.comp_id _ }
      have : e.functor.IsEquivalence := e.isEquivalence_functor
      exact hasInitial_of_equivalence e.functor
    exact isRightAdjointOfStructuredArrowInitials (Over.post (X := A) U)

end CoNerve

/-! ### 7. Closure properties of multireflective subcategories -/

section MultireflectiveClosures

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- For a full and faithful right multi-adjoint `U : C ⥤ D`, if `D` has colimits of shape `J`,
then `C` has `w`-small multicolimits of shape `J`. -/
theorem hasMultiColimit_of_full_faithful_isRightMultiAdjoint
    (U : C ⥤ D) [U.Full] [U.Faithful] [hU : IsRightMultiAdjoint.{w} U]
    {J : Type u} [Category.{v} J] (F : J ⥤ C) [HasColimit (F ⋙ U)] :
    HasMultiColimit.{w} F := by
  obtain ⟨M⟩ := (hU.hasMultiInitialFamily (colimit (F ⋙ U))).nonempty
  let coconeOf (i : M.I) : Cocone F :=
    { pt := (M.obj i).right
      ι :=
        { app := fun j ↦ U.preimage (colimit.ι (F ⋙ U) j ≫ (M.obj i).hom)
          naturality := fun j k f ↦ U.map_injective (by
            simp only [U.map_comp, U.map_preimage, Functor.const_obj_map]
            have hid : U.map (𝟙 (M.obj i).right) = 𝟙 (U.obj (M.obj i).right) := U.map_id _
            have hcmp : (colimit.ι (F ⋙ U) j ≫ (M.obj i).hom) ≫ 𝟙 (U.obj (M.obj i).right) =
                colimit.ι (F ⋙ U) j ≫ (M.obj i).hom := Category.comp_id _
            rw [hid, hcmp, ← Category.assoc]
            exact congrArg (· ≫ (M.obj i).hom) (colimit.w (F ⋙ U) f)) } }
  refine ⟨⟨{
    I := M.I
    obj := coconeOf
    uniqueHom := fun s ↦ by
      let descU : colimit (F ⋙ U) ⟶ U.obj s.pt := colimit.desc (F ⋙ U) (U.mapCocone s)
      let X : StructuredArrow (colimit (F ⋙ U)) U := StructuredArrow.mk descU
      let i₀ := M.index X; let t₀ : M.obj i₀ ⟶ X := M.toObj X
      let mor₀ : coconeOf i₀ ⟶ s :=
        { hom := t₀.right
          w := fun j ↦ U.map_injective (by
            simp only [coconeOf, U.map_comp, U.map_preimage, Category.assoc]
            rw [StructuredArrow.w t₀]; exact colimit.ι_desc (U.mapCocone s) j) }
      refine ⟨⟨i₀, mor₀⟩, fun ⟨i, φ⟩ ↦ ?_⟩
      have hφ_tri : (M.obj i).hom ≫ U.map φ.hom = descU :=
        colimit.hom_ext fun j ↦ by
          rw [← Category.assoc, ← U.map_preimage (colimit.ι (F ⋙ U) j ≫ (M.obj i).hom),
            ← U.map_comp, φ.w j]
          exact (colimit.ι_desc (U.mapCocone s) j).symm
      have heq := (M.uniqueHom X).uniq ⟨i, StructuredArrow.homMk φ.hom hφ_tri⟩
      have hi : i = i₀ := congrArg Sigma.fst heq
      cases hi
      exact Sigma.ext rfl (heq_of_eq (by
        ext; exact congrArg CommaMorphism.right (eq_of_heq (Sigma.ext_iff.mp heq).2))) }⟩⟩

/-- For a relatively full and faithful right multi-adjoint `U : C ⥤ D` and any connected shape `J`,
`U` creates limits of shape `J`. -/
@[instance_reducible]
noncomputable def createsLimitsOfShapeOfIsRelativelyFullFaithful
    (U : C ⥤ D) (hRel : Functor.IsRelativelyFullFaithful U) [hU : IsRightMultiAdjoint.{w} U]
    (J : Type u) [Category.{v} J] [IsConnected J] : CreatesLimitsOfShape J U where
  CreatesLimit {F} :=
    have : U.ReflectsIsomorphisms := hRel.reflectsIsomorphisms
    createsLimitOfReflectsIso fun c hc ↦ by
      let M := (hU.hasMultiInitialFamily c.pt).nonempty.some
      let j₀ : J := Classical.arbitrary J
      let i₀ := M.index (StructuredArrow.mk (c.π.app j₀))
      let p (j : J) : (M.obj i₀).right ⟶ F.obj j := (coneOfMultiInitial c M).π.app j
      have hp_w (j : J) : (M.obj i₀).hom ≫ U.map (p j) = c.π.app j :=
        StructuredArrow.w (eqToHom (congrArg M.obj (multiInitial_index_cone_const c M j j₀).symm) ≫
          M.toObj (StructuredArrow.mk (c.π.app j)))
      let q : U.obj (M.obj i₀).right ⟶ c.pt := hc.lift (U.mapCone (coneOfMultiInitial c M))
      have hq_fac (j : J) : q ≫ c.π.app j = U.map (p j) :=
        hc.fac (U.mapCone (coneOfMultiInitial c M)) j
      have hη_q : (M.obj i₀).hom ≫ q = 𝟙 c.pt :=
        hc.hom_ext fun j ↦ by rw [Category.assoc, hq_fac j, hp_w j, Category.id_comp]
      have hq_η_tri : (q ≫ (M.obj i₀).hom) ≫ U.map (p j₀) = U.map (p j₀) := by
        rw [Category.assoc, hp_w j₀, hq_fac j₀]
      let rSpec := hRel.existsUnique_lift_comm (p j₀) (p j₀) (q ≫ (M.obj i₀).hom) hq_η_tri
      have hr_unit : (M.obj i₀).hom ≫ U.map rSpec.choose = (M.obj i₀).hom := by
        rw [rSpec.choose_spec.1.1, ← Category.assoc, hη_q, Category.id_comp]
      have hr_id : rSpec.choose = 𝟙 (M.obj i₀).right :=
        congrArg CommaMorphism.right
          (M.hom_ext (f := StructuredArrow.homMk rSpec.choose hr_unit) (g := 𝟙 (M.obj i₀)))
      have hq_η : q ≫ (M.obj i₀).hom = 𝟙 (U.obj (M.obj i₀).right) := by
        rw [← rSpec.choose_spec.1.1, hr_id, U.map_id]
      let hConeIso : U.mapCone (coneOfMultiInitial c M) ≅ c :=
        Cone.ext ⟨q, (M.obj i₀).hom, hq_η, hη_q⟩ fun j ↦ (hq_fac j).symm
      have hULift : IsLimit (U.mapCone (coneOfMultiInitial c M)) :=
        IsLimit.ofIsoLimit hc hConeIso.symm
      exact
        { liftedCone := coneOfMultiInitial c M
          validLift := hConeIso
          makesLimit :=
            { lift := fun s ↦
                let fD := hc.lift (U.mapCone s)
                (hRel.existsUnique_lift_comm (s.π.app j₀) (p j₀) (fD ≫ (M.obj i₀).hom)
                  (by rw [Category.assoc, hp_w j₀]; exact hc.fac (U.mapCone s) j₀)).choose
              fac := fun s j ↦ by
                let fD := hc.lift (U.mapCone s)
                have htri (k : J) : (fD ≫ (M.obj i₀).hom) ≫ U.map (p k) = U.map (s.π.app k) := by
                  rw [Category.assoc, hp_w k]; exact hc.fac (U.mapCone s) k
                let liftAt (k : J) : s.pt ⟶ (M.obj i₀).right :=
                  (hRel.existsUnique_lift_comm (s.π.app k) (p k)
                    (fD ≫ (M.obj i₀).hom) (htri k)).choose
                have hspec (k : J) := (hRel.existsUnique_lift_comm (s.π.app k) (p k)
                  (fD ≫ (M.obj i₀).hom) (htri k)).choose_spec
                have hconst : liftAt j₀ = liftAt j :=
                  constant_of_preserves_morphisms liftAt
                    (fun k₁ k₂ g ↦
                      (hspec k₂).2 (liftAt k₁) ⟨(hspec k₁).1.1, by
                        have hw : p k₁ ≫ F.map g = p k₂ := (coneOfMultiInitial c M).w g
                        rw [← hw, ← Category.assoc, (hspec k₁).1.2]; exact s.w g⟩) j₀ j
                change liftAt j₀ ≫ p j = s.π.app j
                rw [hconst]; exact (hspec j).1.2
              uniq := fun s m hm ↦ by
                let fD := hc.lift (U.mapCone s)
                have htri : (fD ≫ (M.obj i₀).hom) ≫ U.map (p j₀) = U.map (s.π.app j₀) := by
                  rw [Category.assoc, hp_w j₀]; exact hc.fac (U.mapCone s) j₀
                have hmap_eq : U.map m = fD ≫ (M.obj i₀).hom :=
                  hULift.hom_ext fun j ↦ by
                    change U.map m ≫ U.map (p j) = (fD ≫ (M.obj i₀).hom) ≫ U.map (p j)
                    rw [← U.map_comp, hm j, Category.assoc, hp_w j]
                    exact (hc.fac (U.mapCone s) j).symm
                exact (hRel.existsUnique_lift_comm (s.π.app j₀) (p j₀)
                  (fD ≫ (M.obj i₀).hom) htri).choose_spec.2 m ⟨hmap_eq, hm j₀⟩ } }

/-- **Closure properties of full multireflective subcategories**: for a full and faithful
`w`-small right multi-adjoint `U : C ⥤ D`:
(1) if `D` has colimits of shape `J`, `C` has `w`-small multicolimits of shape `J`;
(2) if `D` has connected limits of shape `J`, `C` has them and `U` creates them. -/
theorem closures_of_full_multireflective
    (U : C ⥤ D) [U.Full] [U.Faithful] [IsRightMultiAdjoint.{w} U] :
    (∀ (J : Type u) [Category.{v} J] [HasColimitsOfShape J D] (F : J ⥤ C),
      HasMultiColimit.{w} F) ∧
    (∀ (J : Type u) [Category.{v} J] [IsConnected J] [HasLimitsOfShape J D],
      HasLimitsOfShape J C ∧ Nonempty (CreatesLimitsOfShape J U)) :=
  ⟨fun _ _ _ F ↦ hasMultiColimit_of_full_faithful_isRightMultiAdjoint U F, fun J _ _ _ ↦
    let hCr := createsLimitsOfShapeOfIsRelativelyFullFaithful U
      (Functor.IsRelativelyFullFaithful.of_fullyFaithful U) J
    ⟨hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape U, ⟨hCr⟩⟩⟩

end MultireflectiveClosures

/-! ### 8. Concrete nontrivial witnesses -/

section ConcreteWitnesses

/-- The unique functor from `SingleObj (Multiplicative (ZMod 2))` to `Discrete PUnit`. -/
@[expose] def zmod2ToPUnit : SingleObj (Multiplicative (ZMod 2)) ⥤ Discrete PUnit :=
  (Functor.const _).obj ⟨PUnit.unit⟩

/-- `zmod2ToPUnit` is a local right adjoint. -/
theorem isLocalRightAdjoint_zmod2ToPUnit : IsLocalRightAdjoint zmod2ToPUnit := by
  refine ⟨fun A ↦ ?_⟩
  have : ∀ X : Over (zmod2ToPUnit.obj A),
      HasInitial (StructuredArrow X (Over.post (X := A) zmod2ToPUnit)) := fun X ↦
    let initObj : StructuredArrow X (Over.post (X := A) zmod2ToPUnit) :=
      StructuredArrow.mk (Y := Over.mk (𝟙 A))
        (Over.homMk (Discrete.eqToHom rfl) (Subsingleton.elim _ _))
    (IsInitial.ofUniqueHom (X := initObj)
      (fun Y ↦ StructuredArrow.homMk
        (Over.homMk (Groupoid.inv Y.right.hom) (by
          change Groupoid.inv Y.right.hom ≫ Y.right.hom = 𝟙 A
          exact Groupoid.inv_comp Y.right.hom))
        (by ext; exact Subsingleton.elim _ _))
      (fun Y m ↦ by
        ext1; ext1
        have hw : m.right.left ≫ Y.right.hom = 𝟙 A := Over.w m.right
        calc
          m.right.left = m.right.left ≫ (Y.right.hom ≫ Groupoid.inv Y.right.hom) := by
            rw [Groupoid.comp_inv, Category.comp_id]
          _ = (m.right.left ≫ Y.right.hom) ≫ Groupoid.inv Y.right.hom := (Category.assoc _ _ _).symm
          _ = 𝟙 A ≫ Groupoid.inv Y.right.hom := by rw [hw]
          _ = Groupoid.inv Y.right.hom := Category.id_comp _)).hasInitial
  exact isRightAdjointOfStructuredArrowInitials (Over.post (X := A) zmod2ToPUnit)

/-- `zmod2ToPUnit` satisfies `SolutionSetCondition.{0}`. -/
theorem solutionSetCondition_zmod2ToPUnit : SolutionSetCondition.{0} zmod2ToPUnit :=
  fun _ ↦ ⟨PUnit, fun _ ↦ SingleObj.star _, fun _ ↦ Discrete.eqToHom rfl,
    fun _ _ ↦ ⟨PUnit.unit, 𝟙 _, Subsingleton.elim _ _⟩⟩

/-- `zmod2ToPUnit` is not a right multi-adjoint, witnessing the necessity of rigidity /
equalizers in `isRightMultiAdjoint_of_isLocalRightAdjoint`. -/
theorem not_isRightMultiAdjoint_zmod2ToPUnit : ¬ IsRightMultiAdjoint.{w} zmod2ToPUnit := by
  intro h
  obtain ⟨M⟩ := (h.hasMultiInitialFamily ⟨PUnit.unit⟩).nonempty
  let X : StructuredArrow ⟨PUnit.unit⟩ zmod2ToPUnit :=
    StructuredArrow.mk (Y := SingleObj.star _) (Discrete.eqToHom rfl)
  let g₁ : M.obj (M.index X) ⟶ X :=
    StructuredArrow.homMk (1 : Multiplicative (ZMod 2)) (Subsingleton.elim _ _)
  let g₂ : M.obj (M.index X) ⟶ X :=
    StructuredArrow.homMk (Multiplicative.ofAdd (1 : ZMod 2)) (Subsingleton.elim _ _)
  exact zero_ne_one (congrArg Multiplicative.toAdd
    (congrArg CommaMorphism.right (M.hom_ext (f := g₁) (g := g₂))))

/-- The constant functor `Discrete Bool ⥤ Type 0` sending each boolean to `PUnit`. -/
@[expose] def discreteBoolToType : Discrete Bool ⥤ Type 0 := Discrete.functor fun _ ↦ PUnit

/-- `discreteBoolToType` is a `0`-small right multi-adjoint with a two-element multi-initial
family indexed by `Bool`. -/
theorem isRightMultiAdjoint_discreteBoolToType : IsRightMultiAdjoint.{0} discreteBoolToType :=
  ⟨fun _ ↦ ⟨⟨{
    I := Bool
    obj := fun b ↦ StructuredArrow.mk (Y := Discrete.mk b) (TypeCat.ofHom fun _ ↦ PUnit.unit)
    uniqueHom := fun X ↦
      ⟨⟨X.right.as, StructuredArrow.homMk (Discrete.eqToHom rfl) (by ext _; rfl)⟩, fun ⟨b, m⟩ ↦ by
        have hb : b = X.right.as := Discrete.eq_of_hom m.right
        cases hb
        exact Sigma.ext rfl (heq_of_eq (by ext; exact Subsingleton.elim _ _))⟩ }⟩⟩⟩

/-- `discreteBoolToType` is not a right adjoint. -/
theorem not_isRightAdjoint_discreteBoolToType : ¬ discreteBoolToType.IsRightAdjoint := by
  intro h
  have : HasInitial (StructuredArrow PUnit discreteBoolToType) :=
    (isRightAdjoint_iff_hasInitial_structuredArrow.1 h) PUnit
  let fTrue : ⊥_ StructuredArrow PUnit discreteBoolToType ⟶
      StructuredArrow.mk (Y := Discrete.mk true) (TypeCat.ofHom fun _ ↦ PUnit.unit) :=
    initial.to _
  let fFalse : ⊥_ StructuredArrow PUnit discreteBoolToType ⟶
      StructuredArrow.mk (Y := Discrete.mk false) (TypeCat.ofHom fun _ ↦ PUnit.unit) :=
    initial.to _
  exact Bool.noConfusion
    ((Discrete.eq_of_hom fTrue.right).symm.trans (Discrete.eq_of_hom fFalse.right))

end ConcreteWitnesses

end PaperLib.CategoryTheory
