module

public import PaperLib.CategoryTheory.RegularCategory.LiftingProperties.CellularClosure
public import PaperLib.CategoryTheory.MorphismProperty.UniqueLifting
public import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct

import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# Leibniz Lifting Calculus for Parametrized Adjunctions and Monoidal Closed Categories

This module develops Joyal and Tierney's Leibniz lifting calculus for both ordinary diagonal
lifting (`CategoryTheory.HasLiftingProperty`, `CategoryTheory.MorphismProperty.llp`,
`CategoryTheory.MorphismProperty.rlp`) and unique diagonal lifting
(`CategoryTheory.HasUniqueLiftingProperty`, `CategoryTheory.MorphismProperty.ullp`,
`CategoryTheory.MorphismProperty.urlp`), starting from general two-variable parametrized
adjunctions and specializing to monoidal closed categories:

1. **Parametrized Adjunction Unique Lifting**: Equivalence of `HasUniqueLiftingProperty` between a
   Leibniz pushout `sq₁₂.ι` and a Leibniz pullback `sq₁₃.π` across `adj₂ : F ⊣₂ G`.
2. **Pointwise Monoidal Closed Unique Lifting**: Joyal--Tierney equivalences for
   `HasUniqueLiftingProperty` of pushout-products against general morphisms and initial/terminal
   morphisms.
3. **Pushout-Product and Pullback-Hom Morphism Classes**: Arrow-isomorphism-closed classes
   `PaperLib.CategoryTheory.MorphismProperty.pushoutProduct` and
   `PaperLib.CategoryTheory.MorphismProperty.pullbackHom`, two-variable Galois equivalences for
   `(llp, rlp)` and `(ullp, urlp)`, and saturation/cellular-closure stability.
4. **Concrete Nontrivial Witnesses on `Type u`**: Positive and negative witnesses on
   `ULift.{u} Bool` and `ULift.{u} (Fin 3)`.

## Main declarations (inside `namespace PaperLib.CategoryTheory`)
- `ParametrizedAdjunction.hasUniqueLiftingProperty_iff`: unique diagonal lifting equivalence across
  a two-variable parametrized adjunction `F ⊣₂ G`.
- `MonoidalCategory.Arrow.PushoutProduct.hasUniqueLiftingProperty_iff`,
  `MonoidalCategory.Arrow.PushoutProduct.hasUniqueLiftingProperty_iff'`,
  `MonoidalCategory.Arrow.PushoutProduct.hasUniqueLiftingProperty_mk_iff`,
  `MonoidalCategory.Arrow.PushoutProduct.hasUniqueLiftingProperty_mk_iff'`,
  `MonoidalCategory.Arrow.PushoutProduct.hasUniqueLiftingProperty_mk_isInitial_iff`,
  `MonoidalCategory.Arrow.PushoutProduct.hasUniqueLiftingProperty_mk_isInitial_iff'`,
  `MonoidalCategory.Arrow.PushoutProduct.hasUniqueLiftingProperty_mk_isTerminal_iff`:
  pointwise monoidal closed unique lifting equivalences.
- `MorphismProperty.pushoutProduct`, `MorphismProperty.pullbackHom`: arrow-isomorphism-closed
  pushout-product and pullback-hom operations on `MorphismProperty C`.
- `MorphismProperty.pushoutProduct_le_llp_iff`,
  `MorphismProperty.pushoutProduct_le_llp_iff'`,
  `MorphismProperty.le_rlp_pushoutProduct_iff`,
  `MorphismProperty.pullbackHom_le_rlp_iff`,
  `MorphismProperty.pushoutProduct_le_ullp_iff`,
  `MorphismProperty.pushoutProduct_le_ullp_iff'`,
  `MorphismProperty.le_urlp_pushoutProduct_iff`,
  `MorphismProperty.pullbackHom_le_urlp_iff`: class-level two-variable Galois adjunction
  equivalences.
- `MorphismProperty.pushoutProduct_llp_rlp_right_le_llp`,
  `MorphismProperty.pushoutProduct_llp_rlp_left_le_llp`,
  `MorphismProperty.pushoutProduct_llp_rlp_le_llp`,
  `MorphismProperty.pushoutProduct_retracts_transfiniteCompositions_right_le_llp`,
  `MorphismProperty.pushoutProduct_retracts_transfiniteCompositions_le_llp`,
  `MorphismProperty.pushoutProduct_cellularClosure_right_le_llp`,
  `MorphismProperty.pushoutProduct_cellularClosure_left_le_llp`,
  `MorphismProperty.pushoutProduct_cellularClosure_le_llp`,
  `MorphismProperty.pushoutProduct_ullp_urlp_right_le_ullp`,
  `MorphismProperty.pushoutProduct_ullp_urlp_left_le_ullp`,
  `MorphismProperty.pushoutProduct_ullp_urlp_le_ullp`: saturation and cellular closure stability
  of pushout-product lifting.

## Source correspondence (inside `namespace PaperLib.CategoryTheory`)
- `\label{subsec:leibniz-lifting-calculus}`: module overview and scope.
- `\label{def:leibniz-pushout-product-classes}`: `MorphismProperty.pushoutProduct`,
  `MorphismProperty.pushoutProduct_def`, `MorphismProperty.mem_pushoutProduct_iff`,
  `MorphismProperty.mem_pushoutProduct_of_mem`, `MorphismProperty.instRespectsIsoPushoutProduct`,
  `MorphismProperty.pushoutProduct_comm`, `MorphismProperty.pullbackHom`,
  `MorphismProperty.pullbackHom_def`, `MorphismProperty.mem_pullbackHom_iff`,
  `MorphismProperty.mem_pullbackHom_of_mem`, `MorphismProperty.instRespectsIsoPullbackHom`.
- `\label{thm:leibniz-lifting-equivalence}`:
  `ParametrizedAdjunction.hasUniqueLiftingProperty_iff`,
  `MonoidalCategory.Arrow.PushoutProduct.hasUniqueLiftingProperty_iff`,
  `MonoidalCategory.Arrow.PushoutProduct.hasUniqueLiftingProperty_iff'`,
  `MonoidalCategory.Arrow.PushoutProduct.hasUniqueLiftingProperty_mk_iff`,
  `MonoidalCategory.Arrow.PushoutProduct.hasUniqueLiftingProperty_mk_iff'`,
  `MonoidalCategory.Arrow.PushoutProduct.hasUniqueLiftingProperty_mk_isInitial_iff`,
  `MonoidalCategory.Arrow.PushoutProduct.hasUniqueLiftingProperty_mk_isInitial_iff'`,
  `MonoidalCategory.Arrow.PushoutProduct.hasUniqueLiftingProperty_mk_isTerminal_iff`,
  `MonoidalCategory.Arrow.PushoutProduct.hasUniqueLiftingProperty_mk_isInitial_isTerminal_iff`,
  `MonoidalCategory.Arrow.PushoutProduct.hasUniqueLiftingProperty_mk_isInitial_isTerminal_iff'`,
  `MorphismProperty.pushoutProduct_le_llp_iff`, `MorphismProperty.pushoutProduct_le_llp_iff'`,
  `MorphismProperty.le_rlp_pushoutProduct_iff`, `MorphismProperty.pullbackHom_le_rlp_iff`,
  `MorphismProperty.pushoutProduct_le_ullp_iff`, `MorphismProperty.pushoutProduct_le_ullp_iff'`,
  `MorphismProperty.le_urlp_pushoutProduct_iff`, `MorphismProperty.pullbackHom_le_urlp_iff`,
  `MorphismProperty.pushoutProduct_llp_rlp_right_le_llp`,
  `MorphismProperty.pushoutProduct_llp_rlp_left_le_llp`,
  `MorphismProperty.pushoutProduct_llp_rlp_le_llp`,
  `MorphismProperty.pushoutProduct_retracts_transfiniteCompositions_right_le_llp`,
  `MorphismProperty.pushoutProduct_retracts_transfiniteCompositions_le_llp`,
  `MorphismProperty.pushoutProduct_cellularClosure_right_le_llp`,
  `MorphismProperty.pushoutProduct_cellularClosure_left_le_llp`,
  `MorphismProperty.pushoutProduct_cellularClosure_le_llp`,
  `MorphismProperty.pushoutProduct_ullp_urlp_right_le_ullp`,
  `MorphismProperty.pushoutProduct_ullp_urlp_left_le_ullp`,
  `MorphismProperty.pushoutProduct_ullp_urlp_le_ullp`.
-/

public section

universe w v₁ v₂ v₃ v u₁ u₂ u₃ u

open CategoryTheory Opposite Limits MonoidalCategory
open CategoryTheory.Functor (PushoutObjObj PullbackObjObj)
open CategoryTheory.Functor.PushoutObjObj

namespace PaperLib.CategoryTheory

namespace ParametrizedAdjunction

open _root_.CategoryTheory.ParametrizedAdjunction

section UniqueLifting

variable {C₁ : Type u₁} {C₂ : Type u₂} {C₃ : Type u₃}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} C₃]
  {F : C₁ ⥤ C₂ ⥤ C₃} {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂}

/-- Given a parametrized adjunction `adj₂ : F ⊣₂ G`, a Leibniz pushout
`sq₁₂ : F.PushoutObjObj f₁ f₂`, and a Leibniz pullback `sq₁₃ : G.PullbackObjObj f₁ f₃`, the
pushout comparison `sq₁₂.ι` has the unique left lifting property with respect to `f₃` if and only
if `f₂` has the unique left lifting property with respect to the pullback comparison `sq₁₃.π`. -/
theorem hasUniqueLiftingProperty_iff (adj₂ : F ⊣₂ G)
    {X₁ Y₁ : C₁} {f₁ : X₁ ⟶ Y₁} {X₂ Y₂ : C₂} {f₂ : X₂ ⟶ Y₂}
    {X₃ Y₃ : C₃} {f₃ : X₃ ⟶ Y₃}
    (sq₁₂ : F.PushoutObjObj f₁ f₂) (sq₁₃ : G.PullbackObjObj f₁ f₃) :
    HasUniqueLiftingProperty sq₁₂.ι f₃ ↔ HasUniqueLiftingProperty f₂ sq₁₃.π := by
  simp only [Arrow.hasUniqueLiftingProperty_iff]
  constructor
  · intro h β
    obtain ⟨α, rfl⟩ := (adj₂.arrowHomEquiv sq₁₂ sq₁₃).surjective β
    obtain ⟨u⟩ := h α
    exact ⟨@Equiv.unique _ _ u (adj₂.liftStructEquiv sq₁₂ sq₁₃ α).symm⟩
  · intro h α
    obtain ⟨u⟩ := h (adj₂.arrowHomEquiv sq₁₂ sq₁₃ α)
    exact ⟨@Equiv.unique _ _ u (adj₂.liftStructEquiv sq₁₂ sq₁₃ α)⟩

end UniqueLifting

end ParametrizedAdjunction

namespace MonoidalCategory.Arrow.PushoutProduct

open _root_.CategoryTheory.MonoidalCategory.Arrow
open _root_.CategoryTheory.MonoidalCategory.Arrow.PushoutProduct

section PointwiseUniqueLifting

variable {C : Type u} [Category.{v} C]

/-- In a monoidal closed category with pushouts and pullbacks, `(X □ Y).hom` has the unique left
lifting property against `Z.hom` if and only if `Y.hom` has the unique left lifting property
against `((.op X) ⋔ Z).hom`. -/
theorem hasUniqueLiftingProperty_iff [HasPushouts C] [HasPullbacks C]
    [MonoidalCategory C] [MonoidalClosed C] {X Y Z : Arrow C} :
    HasUniqueLiftingProperty (X □ Y).hom Z.hom ↔
      HasUniqueLiftingProperty Y.hom ((.op X) ⋔ Z).hom :=
  ParametrizedAdjunction.hasUniqueLiftingProperty_iff MonoidalClosed.internalHomAdjunction₂
    (PushoutObjObj.ofHasPushout ..) (PullbackObjObj.ofHasPullback ..)

/-- In a braided monoidal closed category with pushouts and pullbacks, `(X □ Y).hom` has the unique
left lifting property against `Z.hom` if and only if `X.hom` has the unique left lifting property
against `((.op Y) ⋔ Z).hom`. -/
theorem hasUniqueLiftingProperty_iff' [HasPushouts C] [HasPullbacks C]
    [MonoidalCategory C] [MonoidalClosed C] [BraidedCategory C] {X Y Z : Arrow C} :
    HasUniqueLiftingProperty (X □ Y).hom Z.hom ↔
      HasUniqueLiftingProperty X.hom ((.op Y) ⋔ Z).hom := by
  rw [← hasUniqueLiftingProperty_iff]
  exact HasUniqueLiftingProperty.iff_of_arrow_iso_left (braiding _ _) _

/-- In a monoidal closed category with pushouts and pullbacks, `(f □ g).hom` has the unique left
lifting property against `h` if and only if `g` has the unique left lifting property against
`((.op f) ⋔ h).hom`. -/
theorem hasUniqueLiftingProperty_mk_iff [HasPushouts C] [HasPullbacks C]
    [MonoidalCategory C] [MonoidalClosed C]
    {A B K L X Y : C} {f : A ⟶ B} {g : K ⟶ L} {h : X ⟶ Y} :
    HasUniqueLiftingProperty (f □ g).hom h ↔
      HasUniqueLiftingProperty g ((.op f) ⋔ h).hom :=
  ParametrizedAdjunction.hasUniqueLiftingProperty_iff MonoidalClosed.internalHomAdjunction₂
    (PushoutObjObj.ofHasPushout ..) (PullbackObjObj.ofHasPullback ..)

/-- In a braided monoidal closed category with pushouts and pullbacks, `(f □ g).hom` has the unique
left lifting property against `h` if and only if `f` has the unique left lifting property against
`((.op g) ⋔ h).hom`. -/
theorem hasUniqueLiftingProperty_mk_iff' [HasPushouts C] [HasPullbacks C]
    [MonoidalCategory C] [MonoidalClosed C] [BraidedCategory C]
    {A B K L X Y : C} {f : A ⟶ B} {g : K ⟶ L} {h : X ⟶ Y} :
    HasUniqueLiftingProperty (f □ g).hom h ↔
      HasUniqueLiftingProperty f ((.op g) ⋔ h).hom := by
  rw [← hasUniqueLiftingProperty_mk_iff]
  exact HasUniqueLiftingProperty.iff_of_arrow_iso_left (braiding _ _) h

/-- In a braided Cartesian monoidal closed category with pushouts, `(i.to B □ g).hom` (for initial
`A`) has the unique left lifting property against `h` if and only if `g` has the unique left
lifting property against `(ihom B).map h`. -/
theorem hasUniqueLiftingProperty_mk_isInitial_iff [HasPushouts C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] [BraidedCategory C]
    {A B K L X Y : C} {g : K ⟶ L} {h : X ⟶ Y}
    (i : IsInitial A) :
    HasUniqueLiftingProperty (i.to B □ g).hom h ↔
      HasUniqueLiftingProperty g ((ihom B).map h) := by
  let e₀ := isInitialIso' (Arrow.mk g) i (W := B)
  let e : Arrow.mk (Arrow.mk (i.to B) □ Arrow.mk g).hom ≅ Arrow.mk (B ◁ g) :=
    Arrow.isoMk (asIso e₀.hom.left) (asIso e₀.hom.right) e₀.hom.w
  exact (HasUniqueLiftingProperty.iff_of_arrow_iso_left e h).trans
    ((ihom.adjunction B).hasUniqueLiftingProperty_iff g h)

/-- In a braided Cartesian monoidal closed category with pushouts, `(f □ i.to L).hom` (for initial
`K`) has the unique left lifting property against `h` if and only if `f` has the unique left
lifting property against `(ihom L).map h`. -/
theorem hasUniqueLiftingProperty_mk_isInitial_iff' [HasPushouts C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] [BraidedCategory C]
    {A B K L X Y : C} {f : A ⟶ B} {h : X ⟶ Y}
    (i : IsInitial K) :
    HasUniqueLiftingProperty (f □ i.to L).hom h ↔
      HasUniqueLiftingProperty f ((ihom L).map h) := by
  rw [← hasUniqueLiftingProperty_mk_isInitial_iff i]
  exact HasUniqueLiftingProperty.iff_of_arrow_iso_left (braiding _ _) h

/-- In a monoidal closed category with pushouts and pullbacks, `(f □ g).hom` has the unique left
lifting property against `t.from X` (for terminal `Y`) if and only if `g` has the unique left
lifting property against `(MonoidalClosed.pre f).app X`. -/
theorem hasUniqueLiftingProperty_mk_isTerminal_iff [HasPushouts C] [HasPullbacks C]
    [MonoidalCategory C] [MonoidalClosed C]
    {A B K L X Y : C} {f : A ⟶ B} {g : K ⟶ L}
    (t : IsTerminal Y) :
    HasUniqueLiftingProperty (f □ g).hom (t.from X) ↔
      HasUniqueLiftingProperty g ((MonoidalClosed.pre f).app X) := by
  rw [hasUniqueLiftingProperty_mk_iff]
  exact HasUniqueLiftingProperty.iff_of_arrow_iso_right g (PullbackHom.isTerminalIso _ t)

/-- In a braided Cartesian monoidal closed category with pushouts, `(i.to B □ g).hom` (for initial
`A`) has the unique left lifting property against `t.from X` (for terminal `Y`) if and only if `g`
has the unique left lifting property against `t.from ((ihom B).obj X)`. -/
theorem hasUniqueLiftingProperty_mk_isInitial_isTerminal_iff [HasPushouts C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] [BraidedCategory C]
    {A B K L X Y : C} {g : K ⟶ L}
    (i : IsInitial A) (t : IsTerminal Y) :
    HasUniqueLiftingProperty (i.to B □ g).hom (t.from X) ↔
      HasUniqueLiftingProperty g (t.from ((ihom B).obj X)) := by
  rw [hasUniqueLiftingProperty_mk_isInitial_iff i]
  exact HasUniqueLiftingProperty.iff_of_arrow_iso_right g
    (Arrow.isoMk' _ _ (Iso.refl _) ((IsTerminal.isTerminalObj (ihom B) _ t).uniqueUpToIso t)
      (t.hom_ext _ _))

/-- In a braided Cartesian monoidal closed category with pushouts, `(f □ i.to L).hom` (for initial
`K`) has the unique left lifting property against `t.from X` (for terminal `Y`) if and only if `f`
has the unique left lifting property against `t.from ((ihom L).obj X)`. -/
theorem hasUniqueLiftingProperty_mk_isInitial_isTerminal_iff' [HasPushouts C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] [BraidedCategory C]
    {A B K L X Y : C} {f : A ⟶ B}
    (i : IsInitial K) (t : IsTerminal Y) :
    HasUniqueLiftingProperty (f □ i.to L).hom (t.from X) ↔
      HasUniqueLiftingProperty f (t.from ((ihom L).obj X)) := by
  rw [hasUniqueLiftingProperty_mk_isInitial_iff' i]
  exact HasUniqueLiftingProperty.iff_of_arrow_iso_right f
    (Arrow.isoMk' _ _ (Iso.refl _) ((IsTerminal.isTerminalObj (ihom L) _ t).uniqueUpToIso t)
      (t.hom_ext _ _))

end PointwiseUniqueLifting

end MonoidalCategory.Arrow.PushoutProduct

namespace MorphismProperty

open _root_.CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

section PushoutProductClass

variable [HasPushouts C] [MonoidalCategory C]

/-- Given morphism properties `I` and `J` on a monoidal category `C` with pushouts,
`I.pushoutProduct J` is the arrow-isomorphism closure of the class of pushout-products
`(Arrow.mk f □ Arrow.mk g).hom` with `f ∈ I` and `g ∈ J`. -/
@[expose]
def pushoutProduct (I J : MorphismProperty C) : MorphismProperty C :=
  fun _ _ h ↦
    ∃ (A B K L : C) (f : A ⟶ B) (g : K ⟶ L),
      I f ∧ J g ∧ Nonempty (Arrow.mk h ≅ (Arrow.mk f □ Arrow.mk g))

/-- Definitional equality for `MorphismProperty.pushoutProduct`. -/
lemma pushoutProduct_def (I J : MorphismProperty C) :
    pushoutProduct I J =
      fun _ _ h ↦
        ∃ (A B K L : C) (f : A ⟶ B) (g : K ⟶ L),
          I f ∧ J g ∧ Nonempty (Arrow.mk h ≅ (Arrow.mk f □ Arrow.mk g)) := rfl

/-- Membership characterization for `MorphismProperty.pushoutProduct`. -/
@[grind =]
lemma mem_pushoutProduct_iff {I J : MorphismProperty C} {X Y : C} {h : X ⟶ Y} :
    pushoutProduct I J h ↔
      ∃ (A B K L : C) (f : A ⟶ B) (g : K ⟶ L),
        I f ∧ J g ∧ Nonempty (Arrow.mk h ≅ (Arrow.mk f □ Arrow.mk g)) := Iff.rfl

/-- For any `f ∈ I` and `g ∈ J`, their pushout-product `(Arrow.mk f □ Arrow.mk g).hom` belongs to
`pushoutProduct I J`. -/
lemma mem_pushoutProduct_of_mem {I J : MorphismProperty C}
    {A B K L : C} {f : A ⟶ B} {g : K ⟶ L} (hf : I f) (hg : J g) :
    pushoutProduct I J (Arrow.mk f □ Arrow.mk g).hom := by
  let X := Arrow.mk f □ Arrow.mk g
  exact ⟨A, B, K, L, f, g, hf, hg, ⟨Arrow.isoMk (Iso.refl X.left) (Iso.refl X.right)⟩⟩

/-- `pushoutProduct I J` is closed under isomorphisms in `Arrow C`. -/
instance instRespectsIsoPushoutProduct (I J : MorphismProperty C) :
    (pushoutProduct I J).RespectsIso :=
  RespectsIso.of_respects_arrow_iso _ fun u v e ⟨A, B, K, L, f, g, hf, hg, ⟨e'⟩⟩ ↦ by
    let e'' : Arrow.mk v.hom ≅ Arrow.mk u.hom :=
      Arrow.isoMk (asIso e.inv.left) (asIso e.inv.right) e.inv.w
    exact ⟨A, B, K, L, f, g, hf, hg, ⟨e'' ≪≫ e'⟩⟩

/-- `pushoutProduct` is monotone in its first argument. -/
lemma pushoutProduct_monotone_left {I₁ I₂ : MorphismProperty C} (J : MorphismProperty C)
    (hI : I₁ ≤ I₂) : pushoutProduct I₁ J ≤ pushoutProduct I₂ J :=
  fun _ _ _ ⟨A, B, K, L, f, g, hf, hg, he⟩ ↦ ⟨A, B, K, L, f, g, hI f hf, hg, he⟩

/-- `pushoutProduct` is monotone in its second argument. -/
lemma pushoutProduct_monotone_right (I : MorphismProperty C) {J₁ J₂ : MorphismProperty C}
    (hJ : J₁ ≤ J₂) : pushoutProduct I J₁ ≤ pushoutProduct I J₂ :=
  fun _ _ _ ⟨A, B, K, L, f, g, hf, hg, he⟩ ↦ ⟨A, B, K, L, f, g, hf, hJ g hg, he⟩

/-- `pushoutProduct` is monotone in both arguments simultaneously. -/
lemma pushoutProduct_mono {I₁ I₂ J₁ J₂ : MorphismProperty C}
    (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) :
    pushoutProduct I₁ J₁ ≤ pushoutProduct I₂ J₂ :=
  fun _ _ _ ⟨A, B, K, L, f, g, hf, hg, he⟩ ↦ ⟨A, B, K, L, f, g, hI f hf, hJ g hg, he⟩

@[simp, grind =]
lemma pushoutProduct_isoClosure_left (I J : MorphismProperty C) :
    pushoutProduct I.isoClosure J = pushoutProduct I J := by
  apply le_antisymm _ (pushoutProduct_monotone_left J I.le_isoClosure)
  rintro X Y h ⟨A, B, K, L, f, g, ⟨A', B', f', hf', ⟨ef⟩⟩, hg, ⟨eh⟩⟩
  exact ⟨A', B', K, L, f', g, hf', hg,
    ⟨eh ≪≫
      (_root_.CategoryTheory.MonoidalCategory.Arrow.pushoutProduct.mapIso ef.symm).app
        (Arrow.mk g)⟩⟩

@[simp, grind =]
lemma pushoutProduct_isoClosure_right (I J : MorphismProperty C) :
    pushoutProduct I J.isoClosure = pushoutProduct I J := by
  apply le_antisymm _ (pushoutProduct_monotone_right I J.le_isoClosure)
  rintro X Y h ⟨A, B, K, L, f, g, hf, ⟨K', L', g', hg', ⟨eg⟩⟩, ⟨eh⟩⟩
  exact ⟨A, B, K', L', f, g', hf, hg',
    ⟨eh ≪≫
      (_root_.CategoryTheory.MonoidalCategory.Arrow.pushoutProduct.obj (Arrow.mk f)).mapIso
        eg.symm⟩⟩

@[simp, grind =]
lemma pushoutProduct_bot_left (J : MorphismProperty C) :
    pushoutProduct (⊥ : MorphismProperty C) J = ⊥ :=
  eq_bot_iff.mpr fun _ _ _ ⟨_, _, _, _, _, _, hf, _, _⟩ ↦ hf

@[simp, grind =]
lemma pushoutProduct_bot_right (I : MorphismProperty C) :
    pushoutProduct I (⊥ : MorphismProperty C) = ⊥ :=
  eq_bot_iff.mpr fun _ _ _ ⟨_, _, _, _, _, _, _, hg, _⟩ ↦ hg

/-- In a braided monoidal category with pushouts, `pushoutProduct` is symmetric in its two
morphism-property arguments. -/
theorem pushoutProduct_comm [BraidedCategory C] (I J : MorphismProperty C) :
    pushoutProduct I J = pushoutProduct J I := by
  have hle : ∀ P Q : MorphismProperty C, pushoutProduct P Q ≤ pushoutProduct Q P :=
    fun P Q _ _ _ ⟨A, B, K, L, f, g, hf, hg, ⟨eh⟩⟩ ↦
      ⟨K, L, A, B, g, f, hg, hf,
        ⟨eh ≪≫
          _root_.CategoryTheory.MonoidalCategory.Arrow.PushoutProduct.braiding
            (Arrow.mk f) (Arrow.mk g)⟩⟩
  exact le_antisymm (hle I J) (hle J I)

end PushoutProductClass

section PullbackHomClass

variable [HasPullbacks C] [MonoidalCategory C] [MonoidalClosed C]

/-- Given morphism properties `I` and `P` on a monoidal closed category `C` with pullbacks,
`I.pullbackHom P` is the arrow-isomorphism closure of the class of pullback-homs
`((Opposite.op (Arrow.mk f)) ⋔ Arrow.mk p).hom` with `f ∈ I` and `p ∈ P`. -/
@[expose]
def pullbackHom (I P : MorphismProperty C) : MorphismProperty C :=
  fun _ _ h ↦
    ∃ (A B X Y : C) (f : A ⟶ B) (p : X ⟶ Y),
      I f ∧ P p ∧ Nonempty (Arrow.mk h ≅ ((Opposite.op (Arrow.mk f)) ⋔ Arrow.mk p))

/-- Definitional equality for `MorphismProperty.pullbackHom`. -/
lemma pullbackHom_def (I P : MorphismProperty C) :
    pullbackHom I P =
      fun _ _ h ↦
        ∃ (A B X Y : C) (f : A ⟶ B) (p : X ⟶ Y),
          I f ∧ P p ∧ Nonempty (Arrow.mk h ≅ ((Opposite.op (Arrow.mk f)) ⋔ Arrow.mk p)) := rfl

/-- Membership characterization for `MorphismProperty.pullbackHom`. -/
@[grind =]
lemma mem_pullbackHom_iff {I P : MorphismProperty C} {U V : C} {h : U ⟶ V} :
    pullbackHom I P h ↔
      ∃ (A B X Y : C) (f : A ⟶ B) (p : X ⟶ Y),
        I f ∧ P p ∧ Nonempty (Arrow.mk h ≅ ((Opposite.op (Arrow.mk f)) ⋔ Arrow.mk p)) := Iff.rfl

/-- For any `f ∈ I` and `p ∈ P`, their pullback-hom
`((Opposite.op (Arrow.mk f)) ⋔ Arrow.mk p).hom` belongs to `pullbackHom I P`. -/
lemma mem_pullbackHom_of_mem {I P : MorphismProperty C}
    {A B X Y : C} {f : A ⟶ B} {p : X ⟶ Y} (hf : I f) (hp : P p) :
    pullbackHom I P ((Opposite.op (Arrow.mk f)) ⋔ Arrow.mk p).hom := by
  let Z := (Opposite.op (Arrow.mk f)) ⋔ Arrow.mk p
  exact ⟨A, B, X, Y, f, p, hf, hp, ⟨Arrow.isoMk (Iso.refl Z.left) (Iso.refl Z.right)⟩⟩

/-- `pullbackHom I P` is closed under isomorphisms in `Arrow C`. -/
instance instRespectsIsoPullbackHom (I P : MorphismProperty C) :
    (pullbackHom I P).RespectsIso :=
  RespectsIso.of_respects_arrow_iso _ fun u v e ⟨A, B, X, Y, f, p, hf, hp, ⟨e'⟩⟩ ↦ by
    let e'' : Arrow.mk v.hom ≅ Arrow.mk u.hom :=
      Arrow.isoMk (asIso e.inv.left) (asIso e.inv.right) e.inv.w
    exact ⟨A, B, X, Y, f, p, hf, hp, ⟨e'' ≪≫ e'⟩⟩

/-- `pullbackHom` is monotone in its first argument. -/
lemma pullbackHom_monotone_left {I₁ I₂ : MorphismProperty C} (P : MorphismProperty C)
    (hI : I₁ ≤ I₂) : pullbackHom I₁ P ≤ pullbackHom I₂ P :=
  fun _ _ _ ⟨A, B, X, Y, f, p, hf, hp, he⟩ ↦ ⟨A, B, X, Y, f, p, hI f hf, hp, he⟩

/-- `pullbackHom` is monotone in its second argument. -/
lemma pullbackHom_monotone_right (I : MorphismProperty C) {P₁ P₂ : MorphismProperty C}
    (hP : P₁ ≤ P₂) : pullbackHom I P₁ ≤ pullbackHom I P₂ :=
  fun _ _ _ ⟨A, B, X, Y, f, p, hf, hp, he⟩ ↦ ⟨A, B, X, Y, f, p, hf, hP p hp, he⟩

/-- `pullbackHom` is monotone in both arguments simultaneously. -/
lemma pullbackHom_mono {I₁ I₂ P₁ P₂ : MorphismProperty C}
    (hI : I₁ ≤ I₂) (hP : P₁ ≤ P₂) :
    pullbackHom I₁ P₁ ≤ pullbackHom I₂ P₂ :=
  fun _ _ _ ⟨A, B, X, Y, f, p, hf, hp, he⟩ ↦ ⟨A, B, X, Y, f, p, hI f hf, hP p hp, he⟩

@[simp, grind =]
lemma pullbackHom_isoClosure_left (I P : MorphismProperty C) :
    pullbackHom I.isoClosure P = pullbackHom I P := by
  apply le_antisymm _ (pullbackHom_monotone_left P I.le_isoClosure)
  rintro U V h ⟨A, B, X, Y, f, p, ⟨A', B', f', hf', ⟨ef⟩⟩, hp, ⟨eh⟩⟩
  exact ⟨A', B', X, Y, f', p, hf', hp,
    ⟨eh ≪≫
      (_root_.CategoryTheory.MonoidalCategory.Arrow.pullbackHom.mapIso ef.op).app (Arrow.mk p)⟩⟩

@[simp, grind =]
lemma pullbackHom_isoClosure_right (I P : MorphismProperty C) :
    pullbackHom I P.isoClosure = pullbackHom I P := by
  apply le_antisymm _ (pullbackHom_monotone_right I P.le_isoClosure)
  rintro U V h ⟨A, B, X, Y, f, p, hf, ⟨X', Y', p', hp', ⟨ep⟩⟩, ⟨eh⟩⟩
  exact ⟨A, B, X', Y', f, p', hf, hp',
    ⟨eh ≪≫
      (_root_.CategoryTheory.MonoidalCategory.Arrow.pullbackHom.obj
        (Opposite.op (Arrow.mk f))).mapIso ep.symm⟩⟩

@[simp, grind =]
lemma pullbackHom_bot_left (P : MorphismProperty C) :
    pullbackHom (⊥ : MorphismProperty C) P = ⊥ :=
  eq_bot_iff.mpr fun _ _ _ ⟨_, _, _, _, _, _, hf, _, _⟩ ↦ hf

@[simp, grind =]
lemma pullbackHom_bot_right (I : MorphismProperty C) :
    pullbackHom I (⊥ : MorphismProperty C) = ⊥ :=
  eq_bot_iff.mpr fun _ _ _ ⟨_, _, _, _, _, _, _, hp, _⟩ ↦ hp

end PullbackHomClass

private noncomputable def arrowMkIsoOfIso {U V : C} {h : U ⟶ V} {W : Arrow C} (e : Arrow.mk h ≅ W) :
    Arrow.mk h ≅ Arrow.mk W.hom :=
  Arrow.isoMk (asIso e.hom.left) (asIso e.hom.right) e.hom.w

section GaloisAndSaturation

variable [HasPushouts C] [HasPullbacks C] [MonoidalCategory C] [MonoidalClosed C]

/-- Class-level Leibniz adjunction equivalence for ordinary lifting: `pushoutProduct I J ≤ P.llp`
holds if and only if `J ≤ (pullbackHom I P).llp`. -/
theorem pushoutProduct_le_llp_iff {I J P : MorphismProperty C} :
    pushoutProduct I J ≤ P.llp ↔ J ≤ (pullbackHom I P).llp := by
  constructor
  · intro h K L g hg U V q ⟨A, B, X, Y, f, p, hf, hp, ⟨eq⟩⟩
    have hfg : HasLiftingProperty (Arrow.mk f □ Arrow.mk g).hom p :=
      h _ (mem_pushoutProduct_of_mem hf hg) p hp
    have hgfp : HasLiftingProperty g ((Opposite.op (Arrow.mk f)) ⋔ Arrow.mk p).hom :=
      _root_.CategoryTheory.MonoidalCategory.Arrow.PushoutProduct.hasLiftingProperty_mk_iff.mp hfg
    exact (HasLiftingProperty.iff_of_arrow_iso_right g (arrowMkIsoOfIso eq)).mpr hgfp
  · intro h U V q ⟨A, B, K, L, f, g, hf, hg, ⟨eq⟩⟩ X Y p hp
    have hgfp : HasLiftingProperty g ((Opposite.op (Arrow.mk f)) ⋔ Arrow.mk p).hom :=
      h g hg _ (mem_pullbackHom_of_mem hf hp)
    have hfg : HasLiftingProperty (Arrow.mk f □ Arrow.mk g).hom p :=
      _root_.CategoryTheory.MonoidalCategory.Arrow.PushoutProduct.hasLiftingProperty_mk_iff.mpr hgfp
    exact (HasLiftingProperty.iff_of_arrow_iso_left (arrowMkIsoOfIso eq) p).mpr hfg

/-- Braided class-level Leibniz adjunction equivalence for ordinary lifting:
`pushoutProduct I J ≤ P.llp` holds if and only if `I ≤ (pullbackHom J P).llp`. -/
theorem pushoutProduct_le_llp_iff' [BraidedCategory C] {I J P : MorphismProperty C} :
    pushoutProduct I J ≤ P.llp ↔ I ≤ (pullbackHom J P).llp := by
  rw [pushoutProduct_comm I J]
  exact pushoutProduct_le_llp_iff

/-- Right-lifting form of the Leibniz adjunction equivalence: `P ≤ (pushoutProduct I J).rlp` holds
if and only if `J ≤ (pullbackHom I P).llp`. -/
theorem le_rlp_pushoutProduct_iff {I J P : MorphismProperty C} :
    P ≤ (pushoutProduct I J).rlp ↔ J ≤ (pullbackHom I P).llp :=
  (le_llp_iff_le_rlp (pushoutProduct I J) P).symm.trans pushoutProduct_le_llp_iff

/-- Pullback-hom right-lifting equivalence: `pullbackHom I P ≤ J.rlp` holds if and only if
`pushoutProduct I J ≤ P.llp`. -/
theorem pullbackHom_le_rlp_iff {I J P : MorphismProperty C} :
    pullbackHom I P ≤ J.rlp ↔ pushoutProduct I J ≤ P.llp :=
  (le_llp_iff_le_rlp J (pullbackHom I P)).symm.trans pushoutProduct_le_llp_iff.symm

/-- Class-level Leibniz adjunction equivalence for unique diagonal lifting:
`pushoutProduct I J ≤ P.ullp` holds if and only if `J ≤ (pullbackHom I P).ullp`. -/
theorem pushoutProduct_le_ullp_iff {I J P : MorphismProperty C} :
    pushoutProduct I J ≤ P.ullp ↔ J ≤ (pullbackHom I P).ullp := by
  constructor
  · intro h K L g hg U V q ⟨A, B, X, Y, f, p, hf, hp, ⟨eq⟩⟩
    have hfg : HasUniqueLiftingProperty (Arrow.mk f □ Arrow.mk g).hom p :=
      h _ (mem_pushoutProduct_of_mem hf hg) p hp
    have hgfp : HasUniqueLiftingProperty g ((Opposite.op (Arrow.mk f)) ⋔ Arrow.mk p).hom :=
      MonoidalCategory.Arrow.PushoutProduct.hasUniqueLiftingProperty_mk_iff.mp hfg
    exact (HasUniqueLiftingProperty.iff_of_arrow_iso_right g (arrowMkIsoOfIso eq)).mpr hgfp
  · intro h U V q ⟨A, B, K, L, f, g, hf, hg, ⟨eq⟩⟩ X Y p hp
    have hgfp : HasUniqueLiftingProperty g ((Opposite.op (Arrow.mk f)) ⋔ Arrow.mk p).hom :=
      h g hg _ (mem_pullbackHom_of_mem hf hp)
    have hfg : HasUniqueLiftingProperty (Arrow.mk f □ Arrow.mk g).hom p :=
      MonoidalCategory.Arrow.PushoutProduct.hasUniqueLiftingProperty_mk_iff.mpr hgfp
    exact (HasUniqueLiftingProperty.iff_of_arrow_iso_left (arrowMkIsoOfIso eq) p).mpr hfg

/-- Braided class-level Leibniz adjunction equivalence for unique diagonal lifting:
`pushoutProduct I J ≤ P.ullp` holds if and only if `I ≤ (pullbackHom J P).ullp`. -/
theorem pushoutProduct_le_ullp_iff' [BraidedCategory C] {I J P : MorphismProperty C} :
    pushoutProduct I J ≤ P.ullp ↔ I ≤ (pullbackHom J P).ullp := by
  rw [pushoutProduct_comm I J]
  exact pushoutProduct_le_ullp_iff

/-- Unique-right-lifting form of the Leibniz adjunction equivalence:
`P ≤ (pushoutProduct I J).urlp` holds if and only if `J ≤ (pullbackHom I P).ullp`. -/
theorem le_urlp_pushoutProduct_iff {I J P : MorphismProperty C} :
    P ≤ (pushoutProduct I J).urlp ↔ J ≤ (pullbackHom I P).ullp :=
  le_ullp_iff_le_urlp.symm.trans pushoutProduct_le_ullp_iff

/-- Pullback-hom unique-right-lifting equivalence: `pullbackHom I P ≤ J.urlp` holds if and only if
`pushoutProduct I J ≤ P.ullp`. -/
theorem pullbackHom_le_urlp_iff {I J P : MorphismProperty C} :
    pullbackHom I P ≤ J.urlp ↔ pushoutProduct I J ≤ P.ullp :=
  le_ullp_iff_le_urlp.symm.trans pushoutProduct_le_ullp_iff.symm

/-- Right-variable saturation stability of pushout-product lifting: if
`pushoutProduct I J ≤ P.llp`, then `pushoutProduct I J.rlp.llp ≤ P.llp`. -/
theorem pushoutProduct_llp_rlp_right_le_llp {I J P : MorphismProperty C}
    (h : pushoutProduct I J ≤ P.llp) :
    pushoutProduct I J.rlp.llp ≤ P.llp := by
  rw [pushoutProduct_le_llp_iff] at h ⊢
  rw [le_llp_iff_le_rlp] at h ⊢
  exact h.trans (le_of_eq J.rlp_llp_rlp.symm)

/-- Left-variable saturation stability of pushout-product lifting in a braided monoidal closed
category: if `pushoutProduct I J ≤ P.llp`, then `pushoutProduct I.rlp.llp J ≤ P.llp`. -/
theorem pushoutProduct_llp_rlp_left_le_llp [BraidedCategory C] {I J P : MorphismProperty C}
    (h : pushoutProduct I J ≤ P.llp) :
    pushoutProduct I.rlp.llp J ≤ P.llp := by
  rw [pushoutProduct_comm] at h ⊢
  exact pushoutProduct_llp_rlp_right_le_llp h

/-- Simultaneous two-variable saturation stability of pushout-product lifting in a braided monoidal
closed category: if `pushoutProduct I J ≤ P.llp`, then
`pushoutProduct I.rlp.llp J.rlp.llp ≤ P.llp`. -/
theorem pushoutProduct_llp_rlp_le_llp [BraidedCategory C] {I J P : MorphismProperty C}
    (h : pushoutProduct I J ≤ P.llp) :
    pushoutProduct I.rlp.llp J.rlp.llp ≤ P.llp :=
  pushoutProduct_llp_rlp_left_le_llp (pushoutProduct_llp_rlp_right_le_llp h)

/-- Cellular-closure stability in the right argument: if `pushoutProduct I J ≤ P.llp`, then closing
`J` under coproducts, pushouts, transfinite compositions, and retracts preserves lifting against
`P`. -/
theorem pushoutProduct_retracts_transfiniteCompositions_right_le_llp
    {I J P : MorphismProperty C} (h : pushoutProduct I J ≤ P.llp) :
    pushoutProduct I (transfiniteCompositions.{w} (coproducts.{w} J).pushouts).retracts ≤ P.llp :=
  (pushoutProduct_monotone_right I
    (retracts_transfiniteComposition_pushouts_coproducts_le_llp_rlp.{w} J)).trans
    (pushoutProduct_llp_rlp_right_le_llp h)

/-- Simultaneous cellular-closure stability in a braided monoidal closed category: if
`pushoutProduct I J ≤ P.llp`, then closing both `I` and `J` under coproducts, pushouts, transfinite
compositions, and retracts preserves lifting against `P`. -/
theorem pushoutProduct_retracts_transfiniteCompositions_le_llp [BraidedCategory C]
    {I J P : MorphismProperty C} (h : pushoutProduct I J ≤ P.llp) :
    pushoutProduct
      (transfiniteCompositions.{w} (coproducts.{w} I).pushouts).retracts
      (transfiniteCompositions.{w} (coproducts.{w} J).pushouts).retracts ≤ P.llp :=
  (pushoutProduct_mono
    (retracts_transfiniteComposition_pushouts_coproducts_le_llp_rlp.{w} I)
    (retracts_transfiniteComposition_pushouts_coproducts_le_llp_rlp.{w} J)).trans
    (pushoutProduct_llp_rlp_le_llp h)

/-- Right-variable cellular-closure stability of pushout-product lifting: if
`pushoutProduct I J ≤ P.llp`, then `pushoutProduct I (cellularClosure.{w} J) ≤ P.llp`. -/
theorem pushoutProduct_cellularClosure_right_le_llp
    {I J P : MorphismProperty C} (h : pushoutProduct I J ≤ P.llp) :
    pushoutProduct I (cellularClosure.{w} J) ≤ P.llp :=
  pushoutProduct_retracts_transfiniteCompositions_right_le_llp h

/-- Left-variable cellular-closure stability of pushout-product lifting in a braided monoidal
closed category: if `pushoutProduct I J ≤ P.llp`, then
`pushoutProduct (cellularClosure.{w} I) J ≤ P.llp`. -/
theorem pushoutProduct_cellularClosure_left_le_llp [BraidedCategory C]
    {I J P : MorphismProperty C} (h : pushoutProduct I J ≤ P.llp) :
    pushoutProduct (cellularClosure.{w} I) J ≤ P.llp := by
  rw [pushoutProduct_comm] at h ⊢
  exact pushoutProduct_cellularClosure_right_le_llp h

/-- Simultaneous two-variable cellular-closure stability in a braided monoidal closed category: if
`pushoutProduct I J ≤ P.llp`, then
`pushoutProduct (cellularClosure.{w} I) (cellularClosure.{w} J) ≤ P.llp`. -/
theorem pushoutProduct_cellularClosure_le_llp [BraidedCategory C]
    {I J P : MorphismProperty C} (h : pushoutProduct I J ≤ P.llp) :
    pushoutProduct (cellularClosure.{w} I) (cellularClosure.{w} J) ≤ P.llp :=
  pushoutProduct_retracts_transfiniteCompositions_le_llp h

/-- Right-variable unique-lifting saturation stability: if `pushoutProduct I J ≤ P.ullp`, then
`pushoutProduct I J.urlp.ullp ≤ P.ullp`. -/
theorem pushoutProduct_ullp_urlp_right_le_ullp {I J P : MorphismProperty C}
    (h : pushoutProduct I J ≤ P.ullp) :
    pushoutProduct I J.urlp.ullp ≤ P.ullp := by
  rw [pushoutProduct_le_ullp_iff] at h ⊢
  rw [le_ullp_iff_le_urlp] at h ⊢
  exact h.trans (le_of_eq J.urlp_ullp_urlp.symm)

/-- Left-variable unique-lifting saturation stability in a braided monoidal closed category: if
`pushoutProduct I J ≤ P.ullp`, then `pushoutProduct I.urlp.ullp J ≤ P.ullp`. -/
theorem pushoutProduct_ullp_urlp_left_le_ullp [BraidedCategory C] {I J P : MorphismProperty C}
    (h : pushoutProduct I J ≤ P.ullp) :
    pushoutProduct I.urlp.ullp J ≤ P.ullp := by
  rw [pushoutProduct_comm] at h ⊢
  exact pushoutProduct_ullp_urlp_right_le_ullp h

/-- Simultaneous two-variable unique-lifting saturation stability in a braided monoidal closed
category: if `pushoutProduct I J ≤ P.ullp`, then
`pushoutProduct I.urlp.ullp J.urlp.ullp ≤ P.ullp`. -/
theorem pushoutProduct_ullp_urlp_le_ullp [BraidedCategory C] {I J P : MorphismProperty C}
    (h : pushoutProduct I J ≤ P.ullp) :
    pushoutProduct I.urlp.ullp J.urlp.ullp ≤ P.ullp :=
  pushoutProduct_ullp_urlp_left_le_ullp (pushoutProduct_ullp_urlp_right_le_ullp h)

end GaloisAndSaturation

section IsomorphismAbsorption

/-- In a monoidal category with pushouts, the pushout-product of `isomorphisms C` on the left with
any morphism property `J` consists exclusively of isomorphisms. -/
theorem pushoutProduct_isomorphisms_left_le_isomorphisms [HasPushouts C] [MonoidalCategory C]
    (J : MorphismProperty C) :
    pushoutProduct (isomorphisms C) J ≤ isomorphisms C := by
  rintro U V h ⟨A, B, K, L, f, g, hf, _, ⟨eh⟩⟩
  have : IsIso f := hf
  let sq := PushoutObjObj.ofHasPushout (curriedTensor C) f g
  have hiso : IsIso sq.ι := by
    refine ⟨⟨(inv f ▷ L) ≫ sq.inr, sq.hom_ext ?_ ?_, ?_⟩⟩
    · have hw : (f ▷ K) ≫ sq.inl = (A ◁ g) ≫ sq.inr := sq.isPushout.w
      have hex : (B ◁ g) ≫ (inv f ▷ L) = (inv f ▷ K) ≫ (A ◁ g) := whisker_exchange (inv f) g
      have hι : sq.inl ≫ sq.ι = B ◁ g := sq.inl_ι
      calc sq.inl ≫ sq.ι ≫ (inv f ▷ L) ≫ sq.inr
          = ((sq.inl ≫ sq.ι) ≫ (inv f ▷ L)) ≫ sq.inr := by simp [Category.assoc]
        _ = ((B ◁ g) ≫ (inv f ▷ L)) ≫ sq.inr := by rw [hι]
        _ = (inv f ▷ K) ≫ (A ◁ g) ≫ sq.inr := by rw [hex, Category.assoc]
        _ = (inv f ▷ K) ≫ (f ▷ K) ≫ sq.inl := by rw [← hw]
        _ = sq.inl ≫ 𝟙 sq.pt := by rw [← comp_whiskerRight_assoc]; simp
    · have hι : sq.inr ≫ sq.ι = f ▷ L := sq.inr_ι
      calc sq.inr ≫ sq.ι ≫ (inv f ▷ L) ≫ sq.inr
          = ((sq.inr ≫ sq.ι) ≫ (inv f ▷ L)) ≫ sq.inr := by simp
        _ = ((f ▷ L) ≫ (inv f ▷ L)) ≫ sq.inr := by rw [hι]
        _ = sq.inr ≫ 𝟙 sq.pt := by rw [← comp_whiskerRight]; simp
    · have hι : sq.inr ≫ sq.ι = f ▷ L := sq.inr_ι
      calc ((inv f ▷ L) ≫ sq.inr) ≫ sq.ι
          = (inv f ▷ L) ≫ (sq.inr ≫ sq.ι) := by rw [Category.assoc]
        _ = (inv f ▷ L) ≫ (f ▷ L) := by rw [hι]
        _ = 𝟙 (B ⊗ L) := by rw [← comp_whiskerRight]; simp
  have : IsIso (Arrow.mk f □ Arrow.mk g).hom := hiso
  exact ((isomorphisms C).arrow_mk_iso_iff (arrowMkIsoOfIso eh)).mpr inferInstance

private lemma isIso_pullbackObjObj_pi_of_isIso [HasPullbacks C] [MonoidalCategory C]
    [MonoidalClosed C] {A B X Y : C} (f : A ⟶ B) [IsIso f] (p : X ⟶ Y) :
    IsIso (PullbackObjObj.ofHasPullback MonoidalClosed.internalHom f p).π := by
  let sq := PullbackObjObj.ofHasPullback MonoidalClosed.internalHom f p
  let invF := (MonoidalClosed.internalHom.map (inv f).op).app X
  have hcomp_id : ∀ Z : C, (MonoidalClosed.internalHom.map f.op).app Z ≫
      (MonoidalClosed.internalHom.map (inv f).op).app Z = 𝟙 _ := fun Z ↦ by
    change (MonoidalClosed.internalHom.map f.op ≫
      MonoidalClosed.internalHom.map (inv f).op).app Z = 𝟙 _
    rw [← CategoryTheory.Functor.map_comp, ← op_comp, IsIso.inv_hom_id, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  have hinv_comp_id : invF ≫ (MonoidalClosed.internalHom.map f.op).app X = 𝟙 _ := by
    change (MonoidalClosed.internalHom.map (inv f).op ≫
      MonoidalClosed.internalHom.map f.op).app X = 𝟙 _
    rw [← CategoryTheory.Functor.map_comp, ← op_comp, IsIso.hom_inv_id, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  refine ⟨⟨sq.fst ≫ invF, ?_, sq.hom_ext ?_ ?_⟩⟩
  · rw [← Category.assoc, sq.π_fst, hcomp_id]
  · rw [Category.assoc, Category.assoc, sq.π_fst, hinv_comp_id, Category.comp_id, Category.id_comp]
  · have hw : sq.fst ≫ (MonoidalClosed.internalHom.obj (Opposite.op A)).map p =
        sq.snd ≫ (MonoidalClosed.internalHom.map f.op).app Y := sq.isPullback.w
    have hex : invF ≫ (MonoidalClosed.internalHom.obj (Opposite.op B)).map p =
        (MonoidalClosed.internalHom.obj (Opposite.op A)).map p ≫
          (MonoidalClosed.internalHom.map (inv f).op).app Y :=
      ((MonoidalClosed.internalHom.map (inv f).op).naturality p).symm
    rw [Category.assoc, Category.assoc, sq.π_snd, hex, ← Category.assoc, hw, Category.assoc,
      hcomp_id, Category.comp_id, Category.id_comp]

/-- In a monoidal closed category with pullbacks, the pullback-hom of `isomorphisms C` on the left
into any morphism property `P` consists exclusively of isomorphisms. -/
theorem pullbackHom_isomorphisms_left_le_isomorphisms [HasPullbacks C] [MonoidalCategory C]
    [MonoidalClosed C] (P : MorphismProperty C) :
    pullbackHom (isomorphisms C) P ≤ isomorphisms C := by
  rintro U V h ⟨A, B, X, Y, f, p, hf, _, ⟨eh⟩⟩
  have : IsIso f := hf
  have : IsIso ((Opposite.op (Arrow.mk f)) ⋔ Arrow.mk p).hom :=
    isIso_pullbackObjObj_pi_of_isIso f p
  exact ((isomorphisms C).arrow_mk_iso_iff (arrowMkIsoOfIso eh)).mpr inferInstance

end IsomorphismAbsorption

section TypeWitnesses

/-- Boolean negation on `ULift.{u} Bool` in `Type u`, serving as a nontrivial involutive
isomorphism. -/
@[expose]
def uliftBoolNotHom : ULift.{u} Bool ⟶ ULift.{u} Bool :=
  TypeCat.ofHom (fun x ↦ ULift.up (!x.down))

/-- Definitional equality for `uliftBoolNotHom`. -/
lemma uliftBoolNotHom_def :
    uliftBoolNotHom.{u} = TypeCat.ofHom (fun x ↦ ULift.up (!x.down)) := rfl

@[simp, grind =]
lemma uliftBoolNotHom_apply (x : ULift.{u} Bool) :
    uliftBoolNotHom.{u} x = ULift.up (!x.down) := rfl

/-- Injective inclusion `ULift.{u} Bool ⟶ ULift.{u} (Fin 3)` sending `false ↦ 0` and `true ↦ 1`. -/
@[expose]
def uliftBoolToFinThreeHom : ULift.{u} Bool ⟶ ULift.{u} (Fin 3) :=
  TypeCat.ofHom (fun x ↦ ULift.up (if x.down then 1 else 0))

/-- Definitional equality for `uliftBoolToFinThreeHom`. -/
lemma uliftBoolToFinThreeHom_def :
    uliftBoolToFinThreeHom.{u} = TypeCat.ofHom (fun x ↦ ULift.up (if x.down then 1 else 0)) := rfl

@[simp, grind =]
lemma uliftBoolToFinThreeHom_apply (x : ULift.{u} Bool) :
    uliftBoolToFinThreeHom.{u} x = ULift.up (if x.down then 1 else 0) := rfl

/-- Surjective folding morphism `ULift.{u} (Fin 3) ⟶ ULift.{u} Bool` sending `0 ↦ false` and
`1, 2 ↦ true`. -/
@[expose]
def uliftFinThreeToBoolHom : ULift.{u} (Fin 3) ⟶ ULift.{u} Bool :=
  TypeCat.ofHom (fun x ↦ ULift.up (x.down.val != 0))

/-- Definitional equality for `uliftFinThreeToBoolHom`. -/
lemma uliftFinThreeToBoolHom_def :
    uliftFinThreeToBoolHom.{u} = TypeCat.ofHom (fun x ↦ ULift.up (x.down.val != 0)) := rfl

@[simp, grind =]
lemma uliftFinThreeToBoolHom_apply (x : ULift.{u} (Fin 3)) :
    uliftFinThreeToBoolHom.{u} x = ULift.up (x.down.val != 0) := rfl

/-- `uliftBoolNotHom` is an isomorphism in `Type u`. -/
theorem isIso_uliftBoolNotHom : IsIso uliftBoolNotHom.{u} :=
  ⟨⟨uliftBoolNotHom, by ext ⟨b⟩; cases b <;> rfl, by ext ⟨b⟩; cases b <;> rfl⟩⟩

/-- `uliftBoolToFinThreeHom` is a monomorphism in `Type u`. -/
theorem mono_uliftBoolToFinThreeHom : Mono uliftBoolToFinThreeHom.{u} := by
  rw [mono_iff_injective]
  rintro ⟨a⟩ ⟨b⟩ h
  have h' : (if a then (1 : Fin 3) else 0) = if b then 1 else 0 := ULift.up.inj h
  cases a <;> cases b <;> first | rfl | exact absurd h' (by decide)

/-- `uliftFinThreeToBoolHom` is not a monomorphism, and hence not an isomorphism, in `Type u`. -/
theorem not_isIso_uliftFinThreeToBoolHom : ¬ IsIso uliftFinThreeToBoolHom.{u} := by
  intro hiso
  have hmono : Mono uliftFinThreeToBoolHom.{u} := inferInstance
  rw [mono_iff_injective] at hmono
  have heq : uliftFinThreeToBoolHom.{u} (ULift.up 1) = uliftFinThreeToBoolHom.{u} (ULift.up 2) :=
    rfl
  have h12 : (1 : Fin 3) = 2 := ULift.up.inj (hmono heq)
  exact absurd h12 (by decide)

/-- Positive witness for `MorphismProperty.pushoutProduct` on nontrivial `Type u` carriers:
the pushout-product of `uliftBoolNotHom` and `uliftBoolToFinThreeHom` belongs to
`pushoutProduct (isomorphisms (Type u)) (monomorphisms (Type u))`. -/
theorem mem_pushoutProduct_uliftBoolNot_uliftBoolToFinThree :
    pushoutProduct (isomorphisms (Type u)) (monomorphisms (Type u))
      (Arrow.mk uliftBoolNotHom.{u} □ Arrow.mk uliftBoolToFinThreeHom.{u}).hom :=
  mem_pushoutProduct_of_mem isIso_uliftBoolNotHom mono_uliftBoolToFinThreeHom

/-- Negative witness for `MorphismProperty.pushoutProduct` on nontrivial `Type u` carriers:
`uliftFinThreeToBoolHom` does not belong to
`pushoutProduct (isomorphisms (Type u)) (monomorphisms (Type u))`. -/
theorem not_mem_pushoutProduct_uliftFinThreeToBool :
    ¬ pushoutProduct (isomorphisms (Type u)) (monomorphisms (Type u))
        uliftFinThreeToBoolHom.{u} :=
  fun h ↦ not_isIso_uliftFinThreeToBoolHom
    (pushoutProduct_isomorphisms_left_le_isomorphisms (monomorphisms (Type u)) _ h)

/-- Positive witness for `MorphismProperty.pullbackHom` on nontrivial `Type u` carriers:
the pullback-hom of `uliftBoolNotHom` into `uliftBoolToFinThreeHom` belongs to
`pullbackHom (isomorphisms (Type u)) (monomorphisms (Type u))`. -/
theorem mem_pullbackHom_uliftBoolNot_uliftBoolToFinThree :
    pullbackHom (isomorphisms (Type u)) (monomorphisms (Type u))
      ((Opposite.op (Arrow.mk uliftBoolNotHom.{u})) ⋔ Arrow.mk uliftBoolToFinThreeHom.{u}).hom :=
  mem_pullbackHom_of_mem isIso_uliftBoolNotHom mono_uliftBoolToFinThreeHom

/-- Negative witness for `MorphismProperty.pullbackHom` on nontrivial `Type u` carriers:
`uliftFinThreeToBoolHom` does not belong to
`pullbackHom (isomorphisms (Type u)) (monomorphisms (Type u))`. -/
theorem not_mem_pullbackHom_uliftFinThreeToBool :
    ¬ pullbackHom (isomorphisms (Type u)) (monomorphisms (Type u))
        uliftFinThreeToBoolHom.{u} :=
  fun h ↦ not_isIso_uliftFinThreeToBoolHom
    (pullbackHom_isomorphisms_left_le_isomorphisms (monomorphisms (Type u)) _ h)

/-- Active positive witness for `HasUniqueLiftingProperty` of a pushout-product on nontrivial
`Type u` carriers: `(Arrow.mk uliftBoolNotHom □ Arrow.mk uliftBoolToFinThreeHom).hom` has the
unique left lifting property against `uliftFinThreeToBoolHom`. -/
theorem hasUniqueLiftingProperty_pushoutProduct_uliftBoolNot :
    HasUniqueLiftingProperty
      (Arrow.mk uliftBoolNotHom.{u} □ Arrow.mk uliftBoolToFinThreeHom.{u}).hom
      uliftFinThreeToBoolHom.{u} := by
  have : IsIso (Arrow.mk uliftBoolNotHom.{u} □ Arrow.mk uliftBoolToFinThreeHom.{u}).hom :=
    pushoutProduct_isomorphisms_left_le_isomorphisms (monomorphisms (Type u)) _
      mem_pushoutProduct_uliftBoolNot_uliftBoolToFinThree
  infer_instance

/-- The pushout-product `(Arrow.mk uliftBoolToFinThreeHom □ Arrow.mk uliftBoolToFinThreeHom).hom`
on `ULift.{u} Bool` and `ULift.{u} (Fin 3)` is not an isomorphism in `Type u`, because `(2, 2)`
lies outside the joint image of the two pushout legs. -/
theorem not_isIso_pushoutProduct_uliftBoolToFinThreeHom :
    ¬ IsIso (Arrow.mk uliftBoolToFinThreeHom.{u} □ Arrow.mk uliftBoolToFinThreeHom.{u}).hom := by
  intro hiso
  let f := uliftBoolToFinThreeHom.{u}
  let sq := PushoutObjObj.ofHasPushout (curriedTensor (Type u)) f f
  have : IsIso sq.ι := hiso
  let isTwo : ULift.{u} (Fin 3) ⟶ ULift.{u} Bool :=
    TypeCat.ofHom (fun x ↦ ULift.up (x.down == 2))
  let π₁ := CartesianMonoidalCategory.fst (ULift.{u} Bool) (ULift.{u} Bool)
  let π₂ := CartesianMonoidalCategory.snd (ULift.{u} Bool) (ULift.{u} Bool)
  let notBoth : (ULift.{u} Bool ⊗ ULift.{u} Bool) ⟶ ULift.{u} Bool :=
    TypeCat.ofHom (fun p ↦ ULift.up (!(π₁ p).down || !(π₂ p).down))
  let c : (ULift.{u} (Fin 3) ⊗ ULift.{u} (Fin 3)) ⟶ ULift.{u} Bool :=
    (isTwo ⊗ₘ isTwo) ≫ notBoth
  let t : (ULift.{u} (Fin 3) ⊗ ULift.{u} (Fin 3)) ⟶ ULift.{u} Bool :=
    TypeCat.ofHom (fun _ ↦ ULift.up true)
  let cf : ULift.{u} Bool ⟶ ULift.{u} Bool := TypeCat.ofHom (fun _ ↦ ULift.up false)
  have hf_isTwo : f ≫ isTwo = cf := by
    ext ⟨b⟩
    cases b <;> rfl
  have h_inl : sq.inl ≫ sq.ι ≫ c = sq.inl ≫ sq.ι ≫ t := by
    have hι : sq.inl ≫ sq.ι = ULift.{u} (Fin 3) ◁ f := sq.inl_ι
    have hex : (ULift.{u} (Fin 3) ◁ f) ≫ (isTwo ⊗ₘ isTwo) = isTwo ⊗ₘ cf := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, hf_isTwo]
    rw [← Category.assoc, hι, ← Category.assoc (ULift.{u} (Fin 3) ◁ f), hex]
    ext p
    have hs : ((isTwo ⊗ₘ cf) ≫ π₂) p = ULift.up false := by
      rw [tensorHom_def, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
        CartesianMonoidalCategory.whiskerRight_snd_assoc]
      rfl
    change (!(π₁ ((isTwo ⊗ₘ cf) p)).down || !(((isTwo ⊗ₘ cf) ≫ π₂) p).down) = true
    rw [hs]; simp
  have h_inr : sq.inr ≫ sq.ι ≫ c = sq.inr ≫ sq.ι ≫ t := by
    have hι : sq.inr ≫ sq.ι = f ▷ ULift.{u} (Fin 3) := sq.inr_ι
    have hex : (f ▷ ULift.{u} (Fin 3)) ≫ (isTwo ⊗ₘ isTwo) = cf ⊗ₘ isTwo := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, hf_isTwo]
    rw [← Category.assoc, hι, ← Category.assoc (f ▷ ULift.{u} (Fin 3)), hex]
    ext p
    have hf' : ((cf ⊗ₘ isTwo) ≫ π₁) p = ULift.up false := by
      rw [tensorHom_def, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
        CartesianMonoidalCategory.whiskerRight_fst]
      rfl
    change (!(((cf ⊗ₘ isTwo) ≫ π₁) p).down || !(π₂ ((cf ⊗ₘ isTwo) p)).down) = true
    rw [hf']; simp
  have hct : c = t := (cancel_epi sq.ι).mp (sq.hom_ext h_inl h_inr)
  let pt2 : ULift.{u} Bool ⟶ ULift.{u} (Fin 3) := TypeCat.ofHom (fun _ ↦ ULift.up 2)
  let pt22 : ULift.{u} Bool ⟶ ULift.{u} (Fin 3) ⊗ ULift.{u} (Fin 3) :=
    CartesianMonoidalCategory.lift pt2 pt2
  have heval : (pt22 ≫ c) (ULift.up true) = (pt22 ≫ t) (ULift.up true) := by rw [hct]
  have hpt : pt22 ≫ (isTwo ⊗ₘ isTwo) =
      CartesianMonoidalCategory.lift (pt2 ≫ isTwo) (pt2 ≫ isTwo) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, tensorHom_def, Category.assoc,
        CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst]
    · rw [Category.assoc, tensorHom_def, Category.assoc,
        CartesianMonoidalCategory.whiskerLeft_snd,
        CartesianMonoidalCategory.whiskerRight_snd_assoc, CartesianMonoidalCategory.lift_snd_assoc,
        CartesianMonoidalCategory.lift_snd]
  have hc22 : (pt22 ≫ c) (ULift.up true) = ULift.up false := by
    change ((pt22 ≫ (isTwo ⊗ₘ isTwo)) ≫ notBoth) (ULift.up true) = ULift.up false
    rw [hpt]
    let q := CartesianMonoidalCategory.lift (pt2 ≫ isTwo) (pt2 ≫ isTwo)
    have h1 : (q ≫ π₁) (ULift.up true) = ULift.up true := by
      rw [CartesianMonoidalCategory.lift_fst]
      rfl
    have h2 : (q ≫ π₂) (ULift.up true) = ULift.up true := by
      rw [CartesianMonoidalCategory.lift_snd]
      rfl
    change ULift.up (!((q ≫ π₁) (ULift.up true)).down || !((q ≫ π₂) (ULift.up true)).down) =
      ULift.up false
    rw [h1, h2]
    rfl
  rw [hc22] at heval
  exact Bool.noConfusion (ULift.up.inj heval)

/-- Negative witness for `HasUniqueLiftingProperty` of a pushout-product on nontrivial `Type u`
carriers: `(Arrow.mk uliftBoolToFinThreeHom □ Arrow.mk uliftBoolToFinThreeHom).hom` does not have
the unique left lifting property against itself. -/
theorem not_hasUniqueLiftingProperty_pushoutProduct_uliftBoolToFinThreeHom :
    ¬ HasUniqueLiftingProperty
      (Arrow.mk uliftBoolToFinThreeHom.{u} □ Arrow.mk uliftBoolToFinThreeHom.{u}).hom
      (Arrow.mk uliftBoolToFinThreeHom.{u} □ Arrow.mk uliftBoolToFinThreeHom.{u}).hom :=
  fun h ↦ not_isIso_pushoutProduct_uliftBoolToFinThreeHom
    ((hasUniqueLiftingProperty_self_iff _).mp h)

end TypeWitnesses

end MorphismProperty

end PaperLib.CategoryTheory
