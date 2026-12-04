module

public import Mathlib.CategoryTheory.Presentable.OrthogonalReflection
public import Mathlib.CategoryTheory.Presentable.SharplyLT.Basic
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import PaperLib.CategoryTheory.Accessible.AdamekRosickyFiltered.PresentableOrthogonalityReflection

import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Presentable.Limits
import Mathlib.CategoryTheory.Presentable.Retracts
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.CategoryTheory.SmallObject.WellOrderInductionData
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.FinCategory.Basic
import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.ObjectProperty.Local

/-!
# `κ`-Accessible Categories, Rank-Raising, Small Orthogonality & Injectivity

This module develops Adámek–Rosický theory for `κ`-directed colimits, `κ`-presentable
objects, rank-raising (`κ ◁ λ`), small-orthogonality-class reflections (`M.isLocal`), and
small injectivity classes (`M^{inj}`) with their transfinite weak reflections under
standard Lean axioms.

## Main declarations
* `IsCardinalDirectedPoset`, `isCardinalPresentable_iff_preservesCardinalDirectedColimits`,
  `kappaPresentable_finiteColimit_retract_closed`: characterization of `κ`-presentable objects via
  `κ`-directed posets and closure under retracts, `κ`-small/finite/countable colimits, and left
  adjoints with `κ`-accessible right adjoints.
* `exists_sharplyLT`, `exists_cardinalPresentable_of_isSmall`: rank-raising (`κ ◁ λ`) and
  common presentability ranks for small morphism classes in locally presentable categories.
* `isLocal_iff_forall_isOrthogonalTo`, `isLocal_ofHoms_eq_orthogonalClass`,
  `orthogonalReflector`, `toOrthogonalReflector`, `smallOrthogonalityClass_isReflectiveSubcat`:
  bridges between Mathlib's `M.isLocal` and `CategoryTheory.IsOrthogonalTo` /
  `CategoryTheory.orthogonalClass`, plus fixed-`κ` and rank-raised reflective localization onto
  `M.isLocal`.
* `IsInjectiveAgainst`, `isLocal_single_iff_isInjectiveAgainst`, `weakInjSuccStruct`,
  `weakInjectiveObj`, `exists_weakInjectiveObj_of_isCardinalLocallyPresentable`,
  `smallInjectivityClass_separation_witness`: small injectivity classes, codiagonal reduction,
  transfinite pushout weak reflections, and sharp `Type u` separation witnesses.
-/

public section

namespace Condensed.NuclearLiquidAccessible

open CategoryTheory CategoryTheory.Limits Opposite

universe w w' v v' u u'

/-! ### 1. `κ`-Directed Posets & Closure of `κ`-Presentable Objects -/

/-- A poset `α` is `κ`-directed if every `w`-small family of elements of cardinality `< κ`
admits an upper bound in `α`. -/
def IsCardinalDirectedPoset (α : Type u) [PartialOrder α] (κ : Cardinal.{w}) : Prop :=
  ∀ ⦃ι : Type w⦄ (f : ι → α), HasCardinalLT ι κ → ∃ b : α, ∀ i : ι, f i ≤ b

/-- Unapplied definitional equality for `IsCardinalDirectedPoset`. -/
theorem isCardinalDirectedPoset_def (α : Type u) [PartialOrder α] (κ : Cardinal.{w}) :
    IsCardinalDirectedPoset α κ =
      (∀ ⦃ι : Type w⦄ (f : ι → α), HasCardinalLT ι κ → ∃ b : α, ∀ i : ι, f i ≤ b) := by
  delta IsCardinalDirectedPoset
  rfl

/-- Elementwise characterization of `IsCardinalDirectedPoset`. -/
theorem isCardinalDirectedPoset_iff (α : Type u) [PartialOrder α] (κ : Cardinal.{w}) :
    IsCardinalDirectedPoset α κ ↔
      ∀ ⦃ι : Type w⦄ (f : ι → α), HasCardinalLT ι κ → ∃ b : α, ∀ i : ι, f i ≤ b :=
  Iff.rfl

/-- Universe-polymorphic upper-bound extraction in a `κ`-directed poset. -/
theorem IsCardinalDirectedPoset.exists_upperBound {α : Type u} [PartialOrder α]
    {κ : Cardinal.{w}} (hα : IsCardinalDirectedPoset α κ)
    {ι : Type u'} (f : ι → α) (hι : HasCardinalLT ι κ) :
    ∃ b : α, ∀ i : ι, f i ≤ b := by
  have : Small.{w} ι := hι.small
  let e := equivShrink.{w} ι
  have hS : HasCardinalLT (Shrink.{w} ι) κ := (hasCardinalLT_iff_of_equiv e κ).mp hι
  obtain ⟨b, hb⟩ := hα (fun s ↦ f (e.symm s)) hS
  exact ⟨b, fun i ↦ by simpa using hb (e i)⟩

/-- A poset is `κ`-directed iff it is `κ`-filtered as a thin category. -/
theorem isCardinalDirectedPoset_iff_isCardinalFiltered (α : Type u) [PartialOrder α]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    IsCardinalDirectedPoset α κ ↔ IsCardinalFiltered α κ := by
  rw [isCardinalFiltered_iff']
  constructor
  · intro h
    refine ⟨fun ι j hι ↦ ?_, fun ι j k f _ hne ↦ ?_⟩
    · obtain ⟨b, hb⟩ := h j hι
      exact ⟨b, fun i ↦ ⟨homOfLE (hb i)⟩⟩
    · exact ⟨k, 𝟙 k, f hne.some, fun i ↦ Subsingleton.elim _ _⟩
  · rintro ⟨h₁, _⟩ ι f hι
    obtain ⟨b, hb⟩ := h₁ f hι
    exact ⟨b, fun i ↦ leOfHom (hb i).some⟩

/-- Adámek–Rosický characterization: an object `X` is `κ`-presentable iff `Hom(X, -)`
preserves all `w`-small `κ`-directed poset colimits. -/
theorem isCardinalPresentable_iff_preservesCardinalDirectedColimits
    {C : Type u} [Category.{v} C] (X : C) (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    IsCardinalPresentable.{w} X κ ↔
      ∀ (α : Type w) [PartialOrder α],
        IsCardinalDirectedPoset α κ → PreservesColimitsOfShape α (coyoneda.obj (op X)) := by
  constructor
  · intro hX α _ hα
    have : IsCardinalFiltered α κ :=
      (isCardinalDirectedPoset_iff_isCardinalFiltered α κ).1 hα
    exact preservesColimitsOfShape_of_isCardinalPresentable X κ α
  · intro h
    refine ⟨fun J _ _ ↦ ⟨fun {F} ↦ ⟨fun {c} hc ↦ ?_⟩⟩⟩
    obtain ⟨α, _, hαFilt, G, hG⟩ := IsCardinalFiltered.exists_cardinal_directed J κ
    have hα : IsCardinalDirectedPoset α κ :=
      (isCardinalDirectedPoset_iff_isCardinalFiltered α κ).2 hαFilt
    have : PreservesColimitsOfShape α (coyoneda.obj (op X)) := h α hα
    have hwc : IsColimit ((coyoneda.obj (op X)).mapCocone (c.whisker G)) :=
      isColimitOfPreserves (coyoneda.obj (op X))
        ((Functor.Final.isColimitWhiskerEquiv G c).symm hc)
    exact ⟨(Functor.Final.isColimitWhiskerEquiv G ((coyoneda.obj (op X)).mapCocone c)) hwc⟩

/-- Canonical presentation in a `κ`-accessible category: `isCardinalPresentable C κ` is dense
and the canonical projection from the costructured arrow category is final. -/
theorem accessibleCategory_dense_canonical_colimit
    (C : Type u) [Category.{v} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory.{w} C κ] (X : C) :
    (isCardinalPresentable C κ).ι.IsDense ∧
    IsCardinalFiltered (CostructuredArrow (isCardinalPresentable C κ).ι X) κ :=
  ⟨inferInstance, inferInstance⟩

/-- A category with `< κ` objects and `< κ` morphisms in each hom-set has `< κ` arrows. -/
theorem hasCardinalLT_arrow_of_hasCardinalLT {J : Type u'} [Category.{v'} J]
    (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hObj : HasCardinalLT J κ) (hHom : ∀ x y : J, HasCardinalLT (x ⟶ y) κ) :
    HasCardinalLT (Arrow J) κ := by
  have h1 : ∀ x : J, HasCardinalLT (Σ y : J, x ⟶ y) κ :=
    fun x ↦ hasCardinalLT_sigma (fun y : J ↦ (x ⟶ y)) κ hObj (hHom x)
  have h2 : HasCardinalLT (Σ (x y : J), x ⟶ y) κ :=
    hasCardinalLT_sigma (fun x : J ↦ Σ y : J, x ⟶ y) κ hObj h1
  exact (hasCardinalLT_iff_of_equiv (Arrow.equivSigma (T := J)) κ).2 h2

private lemma hasLimitsOfShape_type_of_hasCardinalLT_arrow
    {K : Type u'} [Category.{v'} K] {κ : Cardinal.{w}} (hK : HasCardinalLT (Arrow K) κ) :
    HasLimitsOfShape Kᵒᵖ (Type w) := by
  have : Small.{w} (Arrow K) := hK.small
  have : Small.{w} K := small_of_small_arrow K
  have : LocallySmall.{w} K := locallySmall_of_small_arrow K
  have : EssentiallySmall.{w} K := essentiallySmall_of_small_of_locallySmall K
  have : HasLimitsOfSize.{w, w} (Type w) := Limits.Types.hasLimitsOfSize.{w, w, w}
  exact hasLimitsOfShape_of_equivalence (equivSmallModel.{w} Kᵒᵖ).symm

/-- `κ`-presentable objects are closed under `κ`-small colimits (`HasCardinalLT (Arrow K) κ`). -/
theorem isCardinalPresentable_of_kappaSmallColimit {C : Type u} [Category.{v} C]
    [LocallySmall.{w} C] {K : Type u'} [Category.{v'} K] {Y : K ⥤ C}
    (c : Cocone Y) (hc : IsColimit c) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hK : HasCardinalLT (Arrow K) κ) [∀ k, IsCardinalPresentable.{w} (Y.obj k) κ] :
    IsCardinalPresentable.{w} c.pt κ := by
  have : HasLimitsOfShape Kᵒᵖ (Type w) := hasLimitsOfShape_type_of_hasCardinalLT_arrow hK
  exact isCardinalPresentable_of_isColimit c hc κ hK

/-- `κ`-presentable objects are closed under colimits indexed by categories with `< κ`
objects and `< κ` morphisms per hom-set. -/
theorem isCardinalPresentable_of_kappaSmallColimit_of_hasCardinalLT
    {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
    {K : Type u'} [Category.{v'} K] {Y : K ⥤ C} (c : Cocone Y) (hc : IsColimit c)
    (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hObj : HasCardinalLT K κ) (hHom : ∀ x y : K, HasCardinalLT (x ⟶ y) κ)
    [∀ k, IsCardinalPresentable.{w} (Y.obj k) κ] :
    IsCardinalPresentable.{w} c.pt κ :=
  isCardinalPresentable_of_kappaSmallColimit c hc κ
    (hasCardinalLT_arrow_of_hasCardinalLT κ hObj hHom)

/-- `κ`-presentable objects are closed under arbitrary finite colimits. -/
theorem isCardinalPresentable_of_finCategory_isColimit {C : Type u} [Category.{v} C]
    [LocallySmall.{w} C] {K : Type u'} [SmallCategory K] [FinCategory K] {Y : K ⥤ C}
    (c : Cocone Y) (hc : IsColimit c) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [∀ k, IsCardinalPresentable.{w} (Y.obj k) κ] :
    IsCardinalPresentable.{w} c.pt κ :=
  isCardinalPresentable_of_kappaSmallColimit c hc κ
    (hasCardinalLT_of_finite _ κ (Cardinal.IsRegular.aleph0_le Fact.out))

/-- Countable colimits of `κ`-presentable objects are `κ`-presentable whenever `ℵ₀ < κ`
(in particular for `κ = ω₁ = Order.succ ℵ₀`). -/
theorem isCardinalPresentable_countable_isColimit {C : Type u} [Category.{v} C]
    [LocallySmall.{w} C] {K : Type u'} [SmallCategory K] [Countable K]
    [∀ x y : K, Countable (x ⟶ y)] {Y : K ⥤ C} (c : Cocone Y) (hc : IsColimit c)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : Cardinal.aleph0.{w} < κ)
    [∀ k, IsCardinalPresentable.{w} (Y.obj k) κ] :
    IsCardinalPresentable.{w} c.pt κ := by
  have hObj : HasCardinalLT K κ := by
    rw [HasCardinalLT]
    calc Cardinal.lift.{w} (Cardinal.mk K)
        ≤ Cardinal.lift.{w} Cardinal.aleph0.{u'} := Cardinal.lift_le.2 Cardinal.mk_le_aleph0
      _ = Cardinal.lift.{u'} Cardinal.aleph0.{w} := by simp
      _ < Cardinal.lift.{u'} κ := Cardinal.lift_lt.2 hκ
  have hHom : ∀ x y : K, HasCardinalLT (x ⟶ y) κ := by
    intro x y
    rw [HasCardinalLT]
    calc Cardinal.lift.{w} (Cardinal.mk (x ⟶ y))
        ≤ Cardinal.lift.{w} Cardinal.aleph0.{u'} := Cardinal.lift_le.2 Cardinal.mk_le_aleph0
      _ = Cardinal.lift.{u'} Cardinal.aleph0.{w} := by simp
      _ < Cardinal.lift.{u'} κ := Cardinal.lift_lt.2 hκ
  exact isCardinalPresentable_of_kappaSmallColimit_of_hasCardinalLT c hc κ hObj hHom

/-- Initial objects are `κ`-presentable for every regular cardinal `κ`. -/
theorem isCardinalPresentable_of_isInitial {C : Type u} [Category.{v} C]
    [LocallySmall.{w} C] {I : C} (hI : IsInitial I) (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    IsCardinalPresentable.{w} I κ := by
  let c : Cocone (Functor.empty.{0} C) :=
    { pt := I
      ι := { app := fun j ↦ j.as.elim } }
  have hc : IsColimit c :=
    { desc := fun s ↦ hI.to s.pt
      fac := fun s j ↦ j.as.elim
      uniq := fun s m _ ↦ hI.hom_ext m (hI.to s.pt) }
  have : ∀ k : Discrete PEmpty.{1},
      IsCardinalPresentable.{w} ((Functor.empty.{0} C).obj k) κ := fun k ↦ k.as.elim
  exact isCardinalPresentable_of_finCategory_isColimit c hc κ (Y := Functor.empty.{0} C)

/-- The chosen initial object `⊥_ C` is `κ`-presentable for every regular `κ`. -/
theorem isCardinalPresentable_initial {C : Type u} [Category.{v} C]
    [LocallySmall.{w} C] [HasInitial C] (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    IsCardinalPresentable.{w} (⊥_ C) κ :=
  isCardinalPresentable_of_isInitial initialIsInitial κ

/-- Binary coproducts of `κ`-presentable objects are `κ`-presentable. -/
theorem isCardinalPresentable_binaryCoprod {C : Type u} [Category.{v} C]
    [LocallySmall.{w} C] {X Y : C} [HasBinaryCoproduct X Y]
    (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalPresentable.{w} X κ] [IsCardinalPresentable.{w} Y κ] :
    IsCardinalPresentable.{w} (X ⨿ Y) κ := by
  have : ∀ j : Discrete WalkingPair, IsCardinalPresentable.{w} ((pair X Y).obj j) κ := by
    rintro ⟨_ | _⟩ <;> dsimp <;> infer_instance
  exact isCardinalPresentable_of_finCategory_isColimit _ (coprodIsCoprod X Y) κ

/-- Pushouts of `κ`-presentable objects are `κ`-presentable. -/
theorem isCardinalPresentable_pushout {C : Type u} [Category.{v} C]
    [LocallySmall.{w} C] {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) [HasPushout f g]
    (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalPresentable.{w} X κ] [IsCardinalPresentable.{w} Y κ]
    [IsCardinalPresentable.{w} Z κ] :
    IsCardinalPresentable.{w} (pushout f g) κ := by
  have : FinCategory WalkingSpan := inferInstance
  have : ∀ j : WalkingSpan, IsCardinalPresentable.{w} ((span f g).obj j) κ := by
    rintro (_ | _ | _) <;> dsimp <;> infer_instance
  exact isCardinalPresentable_of_finCategory_isColimit _ (pushoutIsPushout f g) κ

/-- Coequalizers of `κ`-presentable objects are `κ`-presentable. -/
theorem isCardinalPresentable_coequalizer {C : Type u} [Category.{v} C]
    [LocallySmall.{w} C] {X Y : C} (f g : X ⟶ Y) [HasCoequalizer f g]
    (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalPresentable.{w} X κ] [IsCardinalPresentable.{w} Y κ] :
    IsCardinalPresentable.{w} (coequalizer f g) κ := by
  have : ∀ j : WalkingParallelPair, IsCardinalPresentable.{w} ((parallelPair f g).obj j) κ := by
    rintro (_ | _) <;> dsimp <;> infer_instance
  exact isCardinalPresentable_of_finCategory_isColimit _ (coequalizerIsCoequalizer f g) κ

/-- `< κ`-indexed coproducts of `κ`-presentable objects are `κ`-presentable. -/
theorem isCardinalPresentable_sigma {C : Type u} [Category.{v} C]
    [LocallySmall.{w} C] {ι : Type u'} (F : ι → C) [HasCoproduct F]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (hι : HasCardinalLT ι κ)
    [∀ i, IsCardinalPresentable.{w} (F i) κ] :
    IsCardinalPresentable.{w} (∐ F) κ := by
  have : ∀ j : Discrete ι, IsCardinalPresentable.{w} ((Discrete.functor F).obj j) κ :=
    fun ⟨i⟩ ↦ by dsimp; infer_instance
  exact isCardinalPresentable_of_kappaSmallColimit _ (coproductIsCoproduct F) κ
    ((hasCardinalLT_arrow_discrete_iff κ).2 hι)

/-- Left adjoints preserve initial objects, binary coproducts, and coequalizers, and any
category with `w`-small colimits has finite colimits. -/
theorem leftAdjoint_preserves_finiteColimit_shapes {C : Type u} {D : Type u'}
    [Category.{v} C] [Category.{v'} D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [HasColimitsOfSize.{w, w} C] :
    HasFiniteColimits C ∧
    (∀ [HasInitial C], Nonempty (IsInitial (F.obj (⊥_ C)))) ∧
    (∀ {X Y : C} [HasBinaryCoproduct X Y],
      Nonempty (IsColimit (BinaryCofan.mk (F.map (coprod.inl : X ⟶ X ⨿ Y))
        (F.map (coprod.inr : Y ⟶ X ⨿ Y))))) ∧
    (∀ {X Y : C} (f g : X ⟶ Y) [HasCoequalizer f g],
      Nonempty (IsColimit (Cofork.ofπ (f := F.map f) (g := F.map g) (F.map (coequalizer.π f g))
        (by rw [← F.map_comp, ← F.map_comp, coequalizer.condition])))) := by
  have : F.IsLeftAdjoint := adj.isLeftAdjoint
  refine ⟨hasFiniteColimits_of_hasColimitsOfSize.{w, w} C,
    @fun _ ↦ ⟨isColimitOfHasInitialOfPreservesColimit F⟩,
    @fun X Y _ ↦ ⟨isColimitOfHasBinaryCoproductOfPreservesColimit F X Y⟩,
    @fun _ _ f g _ ↦ ⟨isColimitOfHasCoequalizerOfPreservesColimit F f g⟩⟩

/-- Bundled closure theorem: in a locally `w`-small category, `κ`-presentable objects are
closed under isomorphisms, retracts, split epimorphisms, `< κ`-small colimits, all finite
colimits (initial, binary coproducts, pushouts, coequalizers), `< κ`-small coproducts, and
left adjoints with `κ`-accessible right adjoints. -/
theorem kappaPresentable_finiteColimit_retract_closed
    {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    (∀ ⦃X Y : C⦄, (X ≅ Y) → IsCardinalPresentable.{w} X κ → IsCardinalPresentable.{w} Y κ) ∧
    (∀ ⦃X Y : C⦄, Retract Y X → IsCardinalPresentable.{w} X κ → IsCardinalPresentable.{w} Y κ) ∧
    (∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsSplitEpi f →
      IsCardinalPresentable.{w} X κ → IsCardinalPresentable.{w} Y κ) ∧
    (∀ ⦃K : Type u'⦄ [Category.{v'} K] (Y : K ⥤ C) (c : Cocone Y), IsColimit c →
      HasCardinalLT (Arrow K) κ → (∀ k, IsCardinalPresentable.{w} (Y.obj k) κ) →
      IsCardinalPresentable.{w} c.pt κ) ∧
    (∀ ⦃K : Type u'⦄ [SmallCategory K] [FinCategory K] (Y : K ⥤ C) (c : Cocone Y),
      IsColimit c → (∀ k, IsCardinalPresentable.{w} (Y.obj k) κ) →
      IsCardinalPresentable.{w} c.pt κ) ∧
    (∀ ⦃ι : Type u'⦄ (F : ι → C) [HasCoproduct F], HasCardinalLT ι κ →
      (∀ i, IsCardinalPresentable.{w} (F i) κ) → IsCardinalPresentable.{w} (∐ F) κ) ∧
    (∀ ⦃D : Type u'⦄ [Category.{v'} D] {F : C ⥤ D} {G : D ⥤ C}, (F ⊣ G) →
      G.IsCardinalAccessible κ → ∀ X : C,
        IsCardinalPresentable.{w} X κ → IsCardinalPresentable.{w} (F.obj X) κ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y e hX
    exact isCardinalPresentable_of_iso e κ
  · intro X Y h hX
    exact Retract.isCardinalPresentable h κ
  · intro X Y f hf hX
    exact Retract.isCardinalPresentable ⟨section_ f, f, IsSplitEpi.id f⟩ κ
  · intro K _ Y c hc hK hY
    exact isCardinalPresentable_of_kappaSmallColimit c hc κ hK
  · intro K _ _ Y c hc hY
    exact isCardinalPresentable_of_finCategory_isColimit c hc κ
  · intro ι F _ hι hF
    exact isCardinalPresentable_sigma F κ hι
  · intro D _ F G adj hG X hX
    exact adj.isCardinalPresentable_leftAdjoint_obj κ X

/-! ### 2. Rank-Raising (`κ ◁ λ`) -/

/-- Every regular cardinal `κ` is sharply smaller than the regular cardinal `(2 ^ κ)⁺`. -/
theorem exists_sharplyLT (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    ∃ (lam : Cardinal.{w}) (_ : Fact lam.IsRegular),
      lam = Order.succ ((2 : Cardinal.{w}) ^ κ) ∧ κ.SharplyLT lam := by
  have hκ : Cardinal.aleph0 ≤ κ := Cardinal.IsRegular.aleph0_le Fact.out
  have : Fact (Order.succ ((2 : Cardinal.{w}) ^ κ)).IsRegular :=
    ⟨Cardinal.isRegular_succ (hκ.trans (Cardinal.cantor _).le)⟩
  exact ⟨Order.succ ((2 : Cardinal.{w}) ^ κ), inferInstance, rfl,
    Cardinal.SharplyLT.succ_two_pow_of_le le_rfl hκ⟩

/-- In a locally `w`-small category, any `w`-small morphism property `M` with `w`-presentable
domains and codomains admits a regular cardinal `lam ≥ κ` making all domains and codomains of
`M` simultaneously `lam`-presentable. -/
theorem exists_cardinalPresentable_of_isSmall_of_presentable
    {C : Type u} [Category.{v} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M]
    (hM : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), M f → IsPresentable.{w} X ∧ IsPresentable.{w} Y) :
    ∃ (lam : Cardinal.{w}) (_ : Fact lam.IsRegular),
      κ ≤ lam ∧
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y), M f →
        IsCardinalPresentable.{w} X lam ∧ IsCardinalPresentable.{w} Y lam := by
  have hDom : ∀ f : M.toSet, ∃ (μ : Cardinal.{w}) (_ : Fact μ.IsRegular),
      IsCardinalPresentable.{w} f.1.left μ ∧ IsCardinalPresentable.{w} f.1.right μ := by
    intro f
    obtain ⟨hL, hR⟩ := hM f.1.hom f.2
    obtain ⟨μL, hLReg, _⟩ := Functor.IsAccessible.exists_cardinal (coyoneda.obj (op f.1.left))
    obtain ⟨μR, hRReg, _⟩ := Functor.IsAccessible.exists_cardinal (coyoneda.obj (op f.1.right))
    have : Fact μL.IsRegular := hLReg
    have : Fact μR.IsRegular := hRReg
    obtain ⟨μ, hμReg, hL', hR'⟩ := Cardinal.SharplyLT.exists_of_pair μL μR
    have : Fact μ.IsRegular := hμReg
    exact ⟨μ, hμReg,
      isCardinalPresentable_of_le f.1.left hL'.le,
      isCardinalPresentable_of_le f.1.right hR'.le⟩
  choose μ hμReg hμL hμR using hDom
  let fam : Option M.toSet → Cardinal.{w}
    | none => κ
    | some f => μ f
  have : ∀ x, Fact (fam x).IsRegular := fun x ↦ match x with
    | none => inferInstance
    | some f => hμReg f
  have hSmallM : Small.{w} M.toSet := MorphismProperty.IsSmall.small_toSet
  have : Small.{w} (Option M.toSet) :=
    ⟨⟨Option (Shrink.{w} M.toSet), ⟨Equiv.optionCongr (equivShrink.{w} M.toSet)⟩⟩⟩
  obtain ⟨lam, _, hlam⟩ := Cardinal.SharplyLT.exists_of_small fam
  refine ⟨lam, inferInstance, (hlam none).le, fun X Y f hf ↦ ?_⟩
  let f' : M.toSet := ⟨Arrow.mk f, hf⟩
  have hle : fam (some f') ≤ lam := (hlam (some f')).le
  have : Fact (fam (some f')).IsRegular := hμReg f'
  have : IsCardinalPresentable.{w} X (fam (some f')) := hμL f'
  have : IsCardinalPresentable.{w} Y (fam (some f')) := hμR f'
  exact ⟨isCardinalPresentable_of_le X hle, isCardinalPresentable_of_le Y hle⟩

/-- In a locally `κ`-presentable category, any `w`-small morphism property `M` admits a
regular cardinal `lam ≥ κ` making `C` locally `lam`-presentable and every domain and codomain
of `M` `lam`-presentable. -/
theorem exists_cardinalPresentable_of_isSmall
    {C : Type u} [Category.{v} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable.{w} C κ]
    (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M] :
    ∃ (lam : Cardinal.{w}) (_ : Fact lam.IsRegular),
      κ ≤ lam ∧ IsCardinalLocallyPresentable.{w} C lam ∧
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y), M f →
        IsCardinalPresentable.{w} X lam ∧ IsCardinalPresentable.{w} Y lam := by
  have : IsAccessibleCategory.{w} C := ⟨κ, inferInstance, inferInstance⟩
  have hM : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), M f → IsPresentable.{w} X ∧ IsPresentable.{w} Y :=
    fun X Y _ _ ↦ ⟨inferInstance, inferInstance⟩
  obtain ⟨lam, hreg, hle, hPres⟩ := exists_cardinalPresentable_of_isSmall_of_presentable κ M hM
  exact ⟨lam, hreg, hle, IsCardinalLocallyPresentable.of_le C hle, hPres⟩

/-! ### 3. Small-Orthogonality-Class Reflection (`M^⊥`) -/

/-- `Z : C` is `M`-local (`M.isLocal Z`) iff `Z` is orthogonal (`CategoryTheory.IsOrthogonalTo`)
to every morphism `f` in `M`. -/
theorem isLocal_iff_forall_isOrthogonalTo {C : Type u} [Category.{v} C]
    (M : MorphismProperty C) (Z : C) :
    M.isLocal Z ↔ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), M f → CategoryTheory.IsOrthogonalTo f Z :=
  M.isLocal_iff Z

/-- `Z : C` is `(MorphismProperty.single f)`-local iff `CategoryTheory.IsOrthogonalTo f Z`. -/
theorem isLocal_single_iff_isOrthogonalTo {C : Type u} [Category.{v} C]
    {X Y : C} (f : X ⟶ Y) (Z : C) :
    (MorphismProperty.single f).isLocal Z ↔ CategoryTheory.IsOrthogonalTo f Z :=
  MorphismProperty.isLocal_single_iff_bijective f Z

/-- For a family `S : I → Arrow C`, `(MorphismProperty.ofHoms (fun i ↦ (S i).hom)).isLocal`
coincides with `CategoryTheory.orthogonalClass S`. -/
theorem isLocal_ofHoms_eq_orthogonalClass {C : Type u} [Category.{v} C]
    {I : Type w} (S : I → Arrow C) :
    (MorphismProperty.ofHoms (fun i ↦ (S i).hom)).isLocal =
      CategoryTheory.orthogonalClass S := by
  ext Z
  rw [isLocal_iff_forall_isOrthogonalTo, orthogonalClass_iff, isOrthogonalToFamily_iff]
  constructor
  · intro h i
    exact h (S i).hom (MorphismProperty.ofHoms.mk i)
  · rintro h X Y f ⟨i⟩
    exact h i

/-- `M`-locality (`M.isLocal`) is closed under retracts. -/
theorem isLocal_of_retract {C : Type u} [Category.{v} C]
    {M : MorphismProperty C} {Z' Z : C} (r : Retract Z' Z) (hZ : M.isLocal Z) :
    M.isLocal Z' := by
  rw [isLocal_iff_forall_isOrthogonalTo] at hZ ⊢
  intro X Y f hf
  exact isOrthogonalTo_of_retract r (hZ f hf)

/-- `M`-locality (`M.isLocal`) is closed under `κ`-filtered colimits when domains and codomains
of `M` are `κ`-presentable. -/
theorem isLocal_of_isColimit_cardinalFiltered {C : Type u} [Category.{v} C]
    {M : MorphismProperty C} (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hM : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), M f →
      IsCardinalPresentable.{w} X κ ∧ IsCardinalPresentable.{w} Y κ)
    {J : Type u'} [Category.{v'} J] [EssentiallySmall.{w} J] [IsCardinalFiltered J κ]
    {F : J ⥤ C} {c : Cocone F} (hc : IsColimit c)
    (hF : ∀ j, M.isLocal (F.obj j)) :
    M.isLocal c.pt := by
  have := M.isClosedUnderCardinalFilteredColimits_isLocal κ hM
  have := ObjectProperty.IsClosedUnderCardinalFilteredColimits.isCardinalClosedUnderColimitsOfShape
    M.isLocal κ J
  exact M.isLocal.prop_of_isColimit hc hF

/-- `M`-locality (`M.isLocal`) is closed under `κ`-directed poset colimits when domains and
codomains of `M` are `κ`-presentable. -/
theorem isLocal_of_isColimit_cardinalDirected {C : Type u} [Category.{v} C]
    {M : MorphismProperty C} (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hM : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), M f →
      IsCardinalPresentable.{w} X κ ∧ IsCardinalPresentable.{w} Y κ)
    {α : Type u'} [PartialOrder α] [EssentiallySmall.{w} α] (hα : IsCardinalDirectedPoset α κ)
    {F : α ⥤ C} {c : Cocone F} (hc : IsColimit c)
    (hF : ∀ a, M.isLocal (F.obj a)) :
    M.isLocal c.pt := by
  have : IsCardinalFiltered α κ := (isCardinalDirectedPoset_iff_isCardinalFiltered α κ).1 hα
  exact isLocal_of_isColimit_cardinalFiltered κ hM hc hF

/-- Fixed-`κ` reflection object constructed via transfinite orthogonal reflection. -/
noncomputable def orthogonalReflectorObj {C : Type u} [Category.{v} C]
    [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C]
    (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M]
    (Z : C) (κ : Cardinal.{w}) [Fact κ.IsRegular] : C := by
  have : Nonempty κ.ord.ToType := by simpa using Cardinal.IsRegular.ne_zero Fact.out
  let _ := WellFoundedLT.toOrderBot κ.ord.ToType
  have := OrthogonalReflection.D₁.hasCoproductsOfShape.{w} M
  have := OrthogonalReflection.D₂.hasColimitsOfShape.{w} M
  exact OrthogonalReflection.reflectionObj M Z κ

/-- Canonical morphism `Z ⟶ orthogonalReflectorObj M Z κ`. -/
noncomputable def orthogonalReflectionMor {C : Type u} [Category.{v} C]
    [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C]
    (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M]
    (Z : C) (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    Z ⟶ orthogonalReflectorObj M Z κ := by
  have : Nonempty κ.ord.ToType := by simpa using Cardinal.IsRegular.ne_zero Fact.out
  let _ := WellFoundedLT.toOrderBot κ.ord.ToType
  have := OrthogonalReflection.D₁.hasCoproductsOfShape.{w} M
  have := OrthogonalReflection.D₂.hasColimitsOfShape.{w} M
  exact OrthogonalReflection.reflection M Z κ

/-- The fixed-`κ` reflection object `orthogonalReflectorObj M Z κ` belongs to `M.isLocal` when
all domains and codomains of `M` are `κ`-presentable. -/
theorem isLocal_orthogonalReflectorObj {C : Type u} [Category.{v} C]
    [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C]
    (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M]
    (Z : C) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hM : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), M f →
      IsCardinalPresentable.{w} X κ ∧ IsCardinalPresentable.{w} Y κ) :
    M.isLocal (orthogonalReflectorObj M Z κ) := by
  have : Nonempty κ.ord.ToType := by simpa using Cardinal.IsRegular.ne_zero Fact.out
  let _ := WellFoundedLT.toOrderBot κ.ord.ToType
  have := OrthogonalReflection.D₁.hasCoproductsOfShape.{w} M
  have := OrthogonalReflection.D₂.hasColimitsOfShape.{w} M
  exact OrthogonalReflection.isLocal_reflectionObj Z hM

/-- The fixed-`κ` reflection morphism `orthogonalReflectionMor M Z κ` is `M.isLocal`-local. -/
theorem isLocal_orthogonalReflectionMor {C : Type u} [Category.{v} C]
    [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C]
    (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M]
    (Z : C) (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    M.isLocal.isLocal (orthogonalReflectionMor M Z κ) := by
  have : Nonempty κ.ord.ToType := by simpa using Cardinal.IsRegular.ne_zero Fact.out
  let _ := WellFoundedLT.toOrderBot κ.ord.ToType
  have := OrthogonalReflection.D₁.hasCoproductsOfShape.{w} M
  have := OrthogonalReflection.D₂.hasColimitsOfShape.{w} M
  exact OrthogonalReflection.isLocal_isLocal_reflection M Z κ

/-- Universal property bijection `(orthogonalReflectorObj M Z κ ⟶ A) ≃ (Z ⟶ A)` for
`M.isLocal A`. -/
noncomputable def orthogonalReflectorObjHomEquiv {C : Type u} [Category.{v} C]
    [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C]
    (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M]
    (Z A : C) (κ : Cardinal.{w}) [Fact κ.IsRegular] (hA : M.isLocal A) :
    (orthogonalReflectorObj M Z κ ⟶ A) ≃ (Z ⟶ A) :=
  Equiv.ofBijective _ (isLocal_orthogonalReflectionMor M Z κ A hA)

/-- Applying `orthogonalReflectorObjHomEquiv` evaluates via precomposition with
`orthogonalReflectionMor`. -/
@[simp]
theorem orthogonalReflectorObjHomEquiv_apply {C : Type u} [Category.{v} C]
    [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C]
    (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M]
    (Z A : C) (κ : Cardinal.{w}) [Fact κ.IsRegular] (hA : M.isLocal A)
    (g : orthogonalReflectorObj M Z κ ⟶ A) :
    orthogonalReflectorObjHomEquiv M Z A κ hA g = orthogonalReflectionMor M Z κ ≫ g := by
  delta orthogonalReflectorObjHomEquiv
  rfl

/-- In a locally presentable category, `M.isLocal.ι` is a right adjoint for any `w`-small
morphism property `M` (via rank-raising). -/
theorem isRightAdjoint_ι_isLocal_of_isLocallyPresentable {C : Type u} [Category.{v} C]
    [IsLocallyPresentable.{w} C] (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M] :
    M.isLocal.ι.IsRightAdjoint := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  obtain ⟨lam, _, _, _, hlam⟩ := exists_cardinalPresentable_of_isSmall κ M
  exact MorphismProperty.isRightAdjoint_ι_isLocal M lam hlam

/-- Explicit `Reflective M.isLocal.ι` data in a locally presentable category. -/
@[instance_reducible]
noncomputable def orthogonalReflectorReflective {C : Type u} [Category.{v} C]
    [IsLocallyPresentable.{w} C] (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M] :
    Reflective M.isLocal.ι :=
  have := isRightAdjoint_ι_isLocal_of_isLocallyPresentable M
  { L := M.isLocal.ι.leftAdjoint
    adj := Adjunction.ofIsRightAdjoint M.isLocal.ι }

/-- The reflector functor `C ⥤ M.isLocal.FullSubcategory`. -/
noncomputable def orthogonalReflectorFunctor {C : Type u} [Category.{v} C]
    [IsLocallyPresentable.{w} C] (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M] :
    C ⥤ M.isLocal.FullSubcategory :=
  (orthogonalReflectorReflective M).L

/-- The reflected `M`-orthogonal object associated to `Z : C`. -/
noncomputable def orthogonalReflector {C : Type u} [Category.{v} C]
    [IsLocallyPresentable.{w} C] (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M]
    (Z : C) : C :=
  ((orthogonalReflectorFunctor M).obj Z).obj

/-- The canonical reflection morphism `Z ⟶ orthogonalReflector M Z`. -/
noncomputable def toOrthogonalReflector {C : Type u} [Category.{v} C]
    [IsLocallyPresentable.{w} C] (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M]
    (Z : C) : Z ⟶ orthogonalReflector M Z :=
  (orthogonalReflectorReflective M).adj.unit.app Z

/-- Every reflected object `orthogonalReflector M Z` belongs to `M.isLocal`. -/
theorem isLocal_orthogonalReflector {C : Type u} [Category.{v} C]
    [IsLocallyPresentable.{w} C] (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M]
    (Z : C) :
    M.isLocal (orthogonalReflector M Z) :=
  ((orthogonalReflectorFunctor M).obj Z).property

private lemma isLocal_range_isLocal_eq {C : Type u} [Category.{v} C] (M : MorphismProperty C) :
    ObjectProperty.isLocal (fun Z : C ↦ Z ∈ Set.range M.isLocal.ι.obj) = M.isLocal.isLocal := by
  ext X Y f
  constructor
  · intro hf Z hZ
    exact hf Z ⟨⟨Z, hZ⟩, rfl⟩
  · rintro hf Z ⟨A, rfl⟩
    exact hf A.obj A.property

/-- The canonical reflection unit `toOrthogonalReflector M Z` is `M.isLocal`-local. -/
theorem isLocal_toOrthogonalReflector {C : Type u} [Category.{v} C]
    [IsLocallyPresentable.{w} C] (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M]
    (Z : C) :
    M.isLocal.isLocal (toOrthogonalReflector M Z) := by
  have h := ObjectProperty.isLocal_adj_unit_app (orthogonalReflectorReflective M).adj Z
  rwa [isLocal_range_isLocal_eq] at h

/-- `orthogonalReflectorFunctor M` exhibits `M.isLocal.FullSubcategory` as a localization of `C`
at `M.isLocal.isLocal`. -/
theorem orthogonalReflectorFunctor_isLocalization {C : Type u} [Category.{v} C]
    [IsLocallyPresentable.{w} C] (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M] :
    (orthogonalReflectorFunctor M).IsLocalization M.isLocal.isLocal := by
  have h := ObjectProperty.isLocalization_isLocal (orthogonalReflectorReflective M).adj
  rwa [isLocal_range_isLocal_eq] at h

/-- The reflection bijection `(orthogonalReflector M Z ⟶ A) ≃ (Z ⟶ A)` for `M.isLocal A`. -/
noncomputable def orthogonalReflectorHomEquiv {C : Type u} [Category.{v} C]
    [IsLocallyPresentable.{w} C] (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M]
    (Z A : C) (hA : M.isLocal A) :
    (orthogonalReflector M Z ⟶ A) ≃ (Z ⟶ A) :=
  Equiv.ofBijective _ (isLocal_toOrthogonalReflector M Z A hA)

/-- Applying `orthogonalReflectorHomEquiv` evaluates via precomposition with
`toOrthogonalReflector`. -/
@[simp]
theorem orthogonalReflectorHomEquiv_apply {C : Type u} [Category.{v} C]
    [IsLocallyPresentable.{w} C] (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M]
    (Z A : C) (hA : M.isLocal A) (g : orthogonalReflector M Z ⟶ A) :
    orthogonalReflectorHomEquiv M Z A hA g = toOrthogonalReflector M Z ≫ g := by
  delta orthogonalReflectorHomEquiv
  rfl

/-- Completeness of `M.isLocal`: in a locally presentable category (with `w`-small limits),
`M.isLocal.FullSubcategory` has all `w`-small limits and `M.isLocal.ι` preserves them. -/
theorem smallOrthogonalityClass_hasLimits_and_preservesLimits
    {C : Type u} [Category.{v} C] [IsLocallyPresentable.{w} C] [HasLimitsOfSize.{w, w} C]
    (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M] :
    HasLimitsOfSize.{w, w} M.isLocal.FullSubcategory ∧
    (∀ (J : Type w) [SmallCategory J], PreservesLimitsOfShape J M.isLocal.ι) := by
  let _ : Reflective M.isLocal.ι := orthogonalReflectorReflective M
  exact ⟨hasLimits_of_reflective M.isLocal.ι, fun J _ ↦ inferInstance⟩

/-- Fixed-`κ` theorem: if `C` is locally `κ`-presentable and all domains and codomains of `M`
are `κ`-presentable, then `M.isLocal` is a reflective locally `κ`-presentable subcategory and
`M.isLocal.ι.leftAdjoint` is a Bousfield localization for `M.isLocal.isLocal`. -/
theorem smallOrthogonalityClass_isReflectiveSubcat_of_cardinal
    {C : Type u} [Category.{v} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable.{w} C κ]
    (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M]
    (hM : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), M f →
      IsCardinalPresentable.{w} X κ ∧ IsCardinalPresentable.{w} Y κ) :
    Nonempty (Reflective M.isLocal.ι) ∧
    IsCardinalLocallyPresentable.{w} M.isLocal.FullSubcategory κ ∧
    IsLocallyPresentable.{w} M.isLocal.FullSubcategory ∧
    (∀ Z : C, M.isLocal (orthogonalReflectorObj M Z κ) ∧
      M.isLocal.isLocal (orthogonalReflectionMor M Z κ) ∧
      ∀ A : C, M.isLocal A →
        Function.Bijective (fun (g : orthogonalReflectorObj M Z κ ⟶ A) ↦
          orthogonalReflectionMor M Z κ ≫ g)) := by
  have : IsLocallyPresentable.{w} C := ⟨κ, inferInstance, inferInstance⟩
  have : IsCardinalLocallyPresentable.{w} M.isLocal.FullSubcategory κ :=
    MorphismProperty.isLocallyPresentable_isLocal M κ hM
  refine ⟨⟨orthogonalReflectorReflective M⟩, inferInstance, ⟨κ, inferInstance, inferInstance⟩,
    fun Z ↦ ⟨isLocal_orthogonalReflectorObj M Z κ hM,
      isLocal_orthogonalReflectionMor M Z κ, fun A hA ↦
        isLocal_orthogonalReflectionMor M Z κ A hA⟩⟩

/-- Small-orthogonality-class reflection theorem (rank-raised): in a locally `κ`-presentable
category `C`, for any `w`-small morphism property `M`, `M.isLocal` is a reflective, locally
`λ`-presentable subcategory for some regular `λ ≥ κ`, and the reflection functor exhibits
`IsLocalization M.isLocal.isLocal` with `M.isLocal`-local unit `Z ⟶ orthogonalReflector M Z`. -/
theorem smallOrthogonalityClass_isReflectiveSubcat
    {C : Type u} [Category.{v} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable.{w} C κ]
    (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M] :
    Nonempty (Reflective M.isLocal.ι) ∧
    (∃ (lam : Cardinal.{w}) (_ : Fact lam.IsRegular),
      κ ≤ lam ∧ IsCardinalLocallyPresentable.{w} M.isLocal.FullSubcategory lam) ∧
    IsLocallyPresentable.{w} M.isLocal.FullSubcategory ∧
    (∃ (L : C ⥤ M.isLocal.FullSubcategory) (adj : L ⊣ M.isLocal.ι),
      L.IsLocalization M.isLocal.isLocal ∧
      ∀ Z : C, M.isLocal (M.isLocal.ι.obj (L.obj Z)) ∧
        M.isLocal.isLocal (adj.unit.app Z) ∧
        ∀ A : C, M.isLocal A →
          Function.Bijective (fun (g : M.isLocal.ι.obj (L.obj Z) ⟶ A) ↦
            adj.unit.app Z ≫ g)) := by
  have : IsLocallyPresentable.{w} C := ⟨κ, inferInstance, inferInstance⟩
  obtain ⟨lam, hreg, hle, hCLam, hM⟩ := exists_cardinalPresentable_of_isSmall κ M
  have : Fact lam.IsRegular := hreg
  have : IsCardinalLocallyPresentable.{w} C lam := hCLam
  have : IsCardinalLocallyPresentable.{w} M.isLocal.FullSubcategory lam :=
    MorphismProperty.isLocallyPresentable_isLocal M lam hM
  refine ⟨⟨orthogonalReflectorReflective M⟩, ⟨lam, hreg, hle, inferInstance⟩,
    ⟨lam, hreg, inferInstance⟩, orthogonalReflectorFunctor M,
    (orthogonalReflectorReflective M).adj, orthogonalReflectorFunctor_isLocalization M,
    fun Z ↦ ⟨isLocal_orthogonalReflector M Z, isLocal_toOrthogonalReflector M Z,
      fun A hA ↦ isLocal_toOrthogonalReflector M Z A hA⟩⟩

/-! ### 4. Small Injectivity Classes (`M^{inj}`), Weak Reflections & Separation in `Type u` -/

/-- `Z : C` is injective with respect to `M` (`Z ∈ M^{inj}`) if every morphism `X ⟶ Z`
extends along every morphism `f : X ⟶ Y` in `M`. -/
def IsInjectiveAgainst {C : Type u} [Category.{v} C]
    (M : MorphismProperty C) (Z : C) : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y), M f → ∀ g : X ⟶ Z, ∃ h : Y ⟶ Z, f ≫ h = g

/-- Unapplied definitional equality for `IsInjectiveAgainst`. -/
theorem isInjectiveAgainst_def {C : Type u} [Category.{v} C] (M : MorphismProperty C) :
    IsInjectiveAgainst M = fun Z ↦
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y), M f → ∀ g : X ⟶ Z, ∃ h : Y ⟶ Z, f ≫ h = g := by
  delta IsInjectiveAgainst
  rfl

/-- Elementwise characterization of `IsInjectiveAgainst`. -/
theorem isInjectiveAgainst_iff {C : Type u} [Category.{v} C]
    (M : MorphismProperty C) (Z : C) :
    IsInjectiveAgainst M Z ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y), M f → ∀ g : X ⟶ Z, ∃ h : Y ⟶ Z, f ≫ h = g :=
  Iff.rfl

/-- `Z` is `M`-injective iff `Z ⟶ ⊤_ C` has the right lifting property with respect to `M`. -/
theorem isInjectiveAgainst_iff_rlp_terminal {C : Type u} [Category.{v} C] [HasTerminal C]
    (M : MorphismProperty C) (Z : C) :
    IsInjectiveAgainst M Z ↔ M.rlp (terminal.from Z) := by
  constructor
  · intro hZ X Y f hf
    refine ⟨fun {t b} _ ↦ ?_⟩
    obtain ⟨h, hh⟩ := hZ f hf t
    exact ⟨⟨{ l := h, fac_left := hh, fac_right := terminal.hom_ext _ _ }⟩⟩
  · intro hrlp X Y f hf g
    have sq : CommSq g f (terminal.from Z) (terminal.from Y) := ⟨terminal.hom_ext _ _⟩
    have : HasLiftingProperty f (terminal.from Z) := hrlp f hf
    exact ⟨sq.lift, sq.fac_left⟩

/-- Adámek–Rosický orthogonality-as-injectivity lemma: `Z` is `(MorphismProperty.single f)`-local
iff `Z` is injective against both `f` and its codiagonal `CategoryTheory.codiagHom f`. -/
theorem isLocal_single_iff_isInjectiveAgainst {C : Type u} [Category.{v} C]
    {X Y : C} (f : X ⟶ Y) [HasPushout f f] (Z : C) :
    (MorphismProperty.single f).isLocal Z ↔
      IsInjectiveAgainst (MorphismProperty.single f) Z ∧
        IsInjectiveAgainst (MorphismProperty.single (CategoryTheory.codiagHom f)) Z := by
  rw [isLocal_single_iff_isOrthogonalTo, CategoryTheory.isOrthogonalTo_iff_exists_and_codiag]
  constructor
  · rintro ⟨hf, hcod⟩
    refine ⟨?_, ?_⟩
    · rintro A B g ⟨_⟩ u
      exact hf u
    · rintro A B g ⟨_⟩ w
      exact hcod w
  · rintro ⟨hf, hcod⟩
    exact ⟨fun u ↦ hf f (MorphismProperty.prop_single f) u,
      fun w ↦ hcod (CategoryTheory.codiagHom f) (MorphismProperty.prop_single _) w⟩

/-- `M`-injectivity is closed under isomorphism. -/
theorem isInjectiveAgainst_of_iso {C : Type u} [Category.{v} C]
    {M : MorphismProperty C} {Z Z' : C} (e : Z ≅ Z') (hZ : IsInjectiveAgainst M Z) :
    IsInjectiveAgainst M Z' := by
  intro X Y f hf g
  obtain ⟨h, hh⟩ := hZ f hf (g ≫ e.inv)
  exact ⟨h ≫ e.hom, by simp [reassoc_of% hh]⟩

/-- `M`-injectivity is closed under retracts. -/
theorem isInjectiveAgainst_of_retract {C : Type u} [Category.{v} C]
    {M : MorphismProperty C} {Z' Z : C} (r : Retract Z' Z) (hZ : IsInjectiveAgainst M Z) :
    IsInjectiveAgainst M Z' := by
  intro X Y f hf g
  obtain ⟨h, hh⟩ := hZ f hf (g ≫ r.i)
  exact ⟨h ≫ r.r, by simp [reassoc_of% hh, r.retract]⟩

/-- `M`-injectivity is closed under arbitrary products (`Fan` limit cones). -/
theorem isInjectiveAgainst_of_isLimit_fan {C : Type u} [Category.{v} C]
    {M : MorphismProperty C} {ι : Type u'} {Z : ι → C} {c : Fan Z}
    (hc : IsLimit c) (hZ : ∀ i, IsInjectiveAgainst M (Z i)) :
    IsInjectiveAgainst M c.pt := by
  intro X Y f hf g
  choose h hh using fun i ↦ hZ i f hf (g ≫ c.proj i)
  refine ⟨hc.lift (Fan.mk Y h), hc.hom_ext fun i ↦ ?_⟩
  rw [Category.assoc, hc.fac (Fan.mk Y h) i]
  exact hh i.as

/-- `M`-injectivity is closed under chosen products `∏ᶜ Z`. -/
theorem isInjectiveAgainst_pi {C : Type u} [Category.{v} C]
    {M : MorphismProperty C} {ι : Type u'} (Z : ι → C) [HasProduct Z]
    (hZ : ∀ i, IsInjectiveAgainst M (Z i)) :
    IsInjectiveAgainst M (∏ᶜ Z) :=
  isInjectiveAgainst_of_isLimit_fan (productIsProduct Z) hZ

/-- `M`-injectivity is closed under `κ`-filtered colimits when domains of `M` are
`κ`-presentable. -/
theorem isInjectiveAgainst_of_isColimit_cardinalFiltered {C : Type u} [Category.{v} C]
    {M : MorphismProperty C} (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hM : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), M f → IsCardinalPresentable.{w} X κ)
    {J : Type u'} [Category.{v'} J] [EssentiallySmall.{w} J] [IsCardinalFiltered J κ]
    {F : J ⥤ C} {c : Cocone F} (hc : IsColimit c)
    (hF : ∀ j, IsInjectiveAgainst M (F.obj j)) :
    IsInjectiveAgainst M c.pt := by
  intro X Y f hf g
  have := hM f hf
  obtain ⟨j, g', rfl⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hc g
  obtain ⟨h', hh'⟩ := hF j f hf g'
  exact ⟨h' ≫ c.ι.app j, by simp [reassoc_of% hh']⟩

/-- `M`-injectivity is closed under `κ`-directed poset colimits when domains of `M` are
`κ`-presentable. -/
theorem isInjectiveAgainst_of_isColimit_cardinalDirected {C : Type u} [Category.{v} C]
    {M : MorphismProperty C} (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hM : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), M f → IsCardinalPresentable.{w} X κ)
    {α : Type u'} [PartialOrder α] [EssentiallySmall.{w} α] (hα : IsCardinalDirectedPoset α κ)
    {F : α ⥤ C} {c : Cocone F} (hc : IsColimit c)
    (hF : ∀ a, IsInjectiveAgainst M (F.obj a)) :
    IsInjectiveAgainst M c.pt := by
  have : IsCardinalFiltered α κ := (isCardinalDirectedPoset_iff_isCardinalFiltered α κ).1 hα
  exact isInjectiveAgainst_of_isColimit_cardinalFiltered κ hM hc hF

@[instance_reducible]
private noncomputable def weakOrderBot (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    OrderBot κ.ord.ToType :=
  let _ : Nonempty κ.ord.ToType := by simpa using Cardinal.IsRegular.ne_zero Fact.out
  WellFoundedLT.toOrderBot κ.ord.ToType

private lemma hasCoproduct_D1_obj1 {C : Type u} [Category.{v} C]
    [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C]
    (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M] (W : C) :
    HasCoproduct (OrthogonalReflection.D₁.obj₁ (W := M) (Z := W)) := by
  have := OrthogonalReflection.D₁.hasCoproductsOfShape.{w} M W
  infer_instance

private lemma hasCoproduct_D1_obj2 {C : Type u} [Category.{v} C]
    [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C]
    (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M] (W : C) :
    HasCoproduct (OrthogonalReflection.D₁.obj₂ (W := M) (Z := W)) := by
  have := OrthogonalReflection.D₁.hasCoproductsOfShape.{w} M W
  infer_instance

private noncomputable def weakStepObj {C : Type u} [Category.{v} C]
    [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C]
    (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M] (W : C) : C := by
  have := hasCoproduct_D1_obj1 M W
  have := hasCoproduct_D1_obj2 M W
  exact OrthogonalReflection.step M W

private noncomputable def weakToStepMor {C : Type u} [Category.{v} C]
    [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C]
    (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M] (W : C) :
    W ⟶ weakStepObj M W := by
  have := hasCoproduct_D1_obj1 M W
  have := hasCoproduct_D1_obj2 M W
  exact OrthogonalReflection.toStep M W

/-- One-step pushout-of-coproduct `SuccStruct` for the small-object weak reflection. -/
noncomputable def weakInjSuccStruct {C : Type u} [Category.{v} C]
    [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C]
    (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M] (Z : C) :
    SmallObject.SuccStruct C where
  X₀ := Z
  succ := weakStepObj M
  toSucc := weakToStepMor M

/-- Weakly injective reflection object obtained by iterating `weakInjSuccStruct` along `κ`. -/
noncomputable def weakInjectiveObj {C : Type u} [Category.{v} C]
    [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C]
    (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M]
    (Z : C) (κ : Cardinal.{w}) [Fact κ.IsRegular] : C := by
  let _ := weakOrderBot κ
  exact (weakInjSuccStruct M Z).iteration κ.ord.ToType

/-- Canonical morphism `Z ⟶ weakInjectiveObj M Z κ`. -/
noncomputable def toWeakInjectiveObj {C : Type u} [Category.{v} C]
    [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C]
    (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M]
    (Z : C) (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    Z ⟶ weakInjectiveObj M Z κ := by
  let _ := weakOrderBot κ
  exact (weakInjSuccStruct M Z).ιIteration κ.ord.ToType

/-- `toWeakInjectiveObj` is a transfinite composition of one-step `toStep` pushouts. -/
theorem weakInjectiveObj_transfiniteComposition {C : Type u} [Category.{v} C]
    [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C]
    (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M]
    (Z : C) (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    ∃ (_ : OrderBot κ.ord.ToType),
      Nonempty ((weakInjSuccStruct M Z).prop.TransfiniteCompositionOfShape
        κ.ord.ToType (toWeakInjectiveObj M Z κ)) := by
  let _ := weakOrderBot κ
  exact ⟨weakOrderBot κ, ⟨(weakInjSuccStruct M Z).transfiniteCompositionOfShapeιIteration _⟩⟩

private lemma toStep_extension {C : Type u} [Category.{v} C]
    [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C]
    (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M]
    (W : C) {X Y : C} (f : X ⟶ Y) (hf : M f) (g : X ⟶ W) :
    ∃ (h : Y ⟶ weakStepObj M W), f ≫ h = g ≫ weakToStepMor M W := by
  have := hasCoproduct_D1_obj1 M W
  have := hasCoproduct_D1_obj2 M W
  dsimp only [weakStepObj, weakToStepMor]
  refine ⟨OrthogonalReflection.D₁.ιRight f hf g ≫ pushout.inl _ _, ?_⟩
  rw [← Category.assoc, ← OrthogonalReflection.D₁.ιLeft_comp_t, Category.assoc,
    pushout.condition, OrthogonalReflection.D₁.ιLeft_comp_l_assoc]

private lemma toStep_weak_factor {C : Type u} [Category.{v} C]
    [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C]
    (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M]
    (W : C) {A : C} (hA : IsInjectiveAgainst M A) (φ : W ⟶ A) :
    ∃ (ψ : weakStepObj M W ⟶ A), weakToStepMor M W ≫ ψ = φ := by
  have := hasCoproduct_D1_obj1 M W
  have := hasCoproduct_D1_obj2 M W
  dsimp only [weakStepObj, weakToStepMor]
  choose k hk using fun (d : OrthogonalReflection.D₁ M W) ↦ hA d.1.1.hom d.1.2 (d.2 ≫ φ)
  refine ⟨pushout.desc
    (Sigma.desc (f := OrthogonalReflection.D₁.obj₂ (W := M) (Z := W)) k) φ ?_,
    pushout.inr_desc _ _ _⟩
  ext d
  have hL : Sigma.ι (OrthogonalReflection.D₁.obj₁ (W := M) (Z := W)) d ≫
      OrthogonalReflection.D₁.l M W ≫ φ = d.2 ≫ φ := by
    dsimp only [OrthogonalReflection.D₁.l]
    erw [← Category.assoc, Sigma.ι_comp_desc]
    rfl
  have h1 : Sigma.ι (OrthogonalReflection.D₁.obj₁ (W := M) (Z := W)) d ≫
      OrthogonalReflection.D₁.t M W ≫
      Sigma.desc (f := OrthogonalReflection.D₁.obj₂ (W := M) (Z := W)) k =
      d.1.1.hom ≫ k d := by
    erw [← Category.assoc, OrthogonalReflection.D₁.ι_comp_t, Category.assoc, Sigma.ι_comp_desc]
    rfl
  exact h1.trans ((hk d).trans hL.symm)

private lemma isInjectiveAgainst_succStruct_iteration {C : Type u} [Category.{v} C]
    [HasColimitsOfSize.{w, w} C] (M : MorphismProperty C)
    (Φ : SmallObject.SuccStruct C) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [OrderBot κ.ord.ToType]
    (hDom : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), M f → IsCardinalPresentable.{w} X κ)
    (hStep : ∀ (W : C) {X Y : C} (f : X ⟶ Y), M f → ∀ (g : X ⟶ W),
      ∃ h : Y ⟶ Φ.succ W, f ≫ h = g ≫ Φ.toSucc W) :
    IsInjectiveAgainst M (Φ.iteration κ.ord.ToType) := by
  let F := Φ.iterationFunctor κ.ord.ToType
  have hNoMax : NoMaxOrder κ.ord.ToType :=
    Cardinal.noMaxOrder (Cardinal.IsRegular.aleph0_le Fact.out)
  intro X Y f hf g
  have := hDom f hf
  obtain ⟨j, g', rfl⟩ :=
    IsCardinalPresentable.exists_hom_of_isColimit κ (Φ.isColimitIterationCocone κ.ord.ToType) g
  obtain ⟨h, hh⟩ := hStep (F.obj j) f hf g'
  let e := Φ.iterationFunctorObjSuccIso j (not_isMax j)
  have hmap : F.map (homOfLE (Order.le_succ j)) = Φ.toSucc (F.obj j) ≫ e.inv :=
    Φ.iterationFunctor_map_succ j (not_isMax j)
  have hnat : F.map (homOfLE (Order.le_succ j)) ≫
      (Φ.iterationCocone κ.ord.ToType).ι.app (Order.succ j) =
      (Φ.iterationCocone κ.ord.ToType).ι.app j :=
    (Φ.iterationCocone κ.ord.ToType).w (homOfLE (Order.le_succ j))
  have hstep : Φ.toSucc (F.obj j) ≫
      e.inv ≫ (Φ.iterationCocone κ.ord.ToType).ι.app (Order.succ j) =
      (Φ.iterationCocone κ.ord.ToType).ι.app j := by
    calc Φ.toSucc (F.obj j) ≫ e.inv ≫ (Φ.iterationCocone κ.ord.ToType).ι.app (Order.succ j)
        = (Φ.toSucc (F.obj j) ≫ e.inv) ≫
            (Φ.iterationCocone κ.ord.ToType).ι.app (Order.succ j) :=
          (Category.assoc _ _ _).symm
      _ = F.map (homOfLE (Order.le_succ j)) ≫
            (Φ.iterationCocone κ.ord.ToType).ι.app (Order.succ j) :=
          congrArg (· ≫ (Φ.iterationCocone κ.ord.ToType).ι.app (Order.succ j)) hmap.symm
      _ = (Φ.iterationCocone κ.ord.ToType).ι.app j := hnat
  refine ⟨h ≫ e.inv ≫ (Φ.iterationCocone κ.ord.ToType).ι.app (Order.succ j), ?_⟩
  calc f ≫ h ≫ e.inv ≫ (Φ.iterationCocone κ.ord.ToType).ι.app (Order.succ j)
      = (f ≫ h) ≫ e.inv ≫ (Φ.iterationCocone κ.ord.ToType).ι.app (Order.succ j) :=
        (Category.assoc _ _ _).symm
    _ = (g' ≫ Φ.toSucc (F.obj j)) ≫
          e.inv ≫ (Φ.iterationCocone κ.ord.ToType).ι.app (Order.succ j) :=
        congrArg (· ≫ e.inv ≫ (Φ.iterationCocone κ.ord.ToType).ι.app (Order.succ j)) hh
    _ = g' ≫ Φ.toSucc (F.obj j) ≫
          e.inv ≫ (Φ.iterationCocone κ.ord.ToType).ι.app (Order.succ j) :=
        Category.assoc _ _ _
    _ = g' ≫ (Φ.iterationCocone κ.ord.ToType).ι.app j := congrArg (g' ≫ ·) hstep

private lemma weak_factorization_succStruct_iteration {C : Type u} [Category.{v} C]
    [HasColimitsOfSize.{w, w} C] (Φ : SmallObject.SuccStruct C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [OrderBot κ.ord.ToType] {A : C}
    (hStep : ∀ (W : C) (ψ : W ⟶ A), ∃ ψ' : Φ.succ W ⟶ A, Φ.toSucc W ≫ ψ' = ψ)
    (φ : Φ.X₀ ⟶ A) :
    ∃ (ψ : Φ.iteration κ.ord.ToType ⟶ A), Φ.ιIteration κ.ord.ToType ≫ ψ = φ := by
  let F := Φ.iterationFunctor κ.ord.ToType
  have hNoMax : NoMaxOrder κ.ord.ToType :=
    Cardinal.noMaxOrder (Cardinal.IsRegular.aleph0_le Fact.out)
  let d : (F.op ⋙ yoneda.obj A).WellOrderInductionData :=
    Functor.WellOrderInductionData.ofExists (fun j hj ψ ↦ by
      let e := Φ.iterationFunctorObjSuccIso j hj
      have hmap : F.map (homOfLE (Order.le_succ j)) = Φ.toSucc (F.obj j) ≫ e.inv :=
        Φ.iterationFunctor_map_succ j hj
      obtain ⟨ψ', hψ'⟩ := hStep (F.obj j) ψ
      refine ⟨e.hom ≫ ψ', ?_⟩
      change F.map (homOfLE (Order.le_succ j)) ≫ e.hom ≫ ψ' = ψ
      rw [hmap, Category.assoc, e.inv_hom_id_assoc]
      exact hψ')
      (fun j hj s ↦ by
        let c : Cocone ((Set.principalSegIio j).monotone.functor ⋙ F) :=
          { pt := A
            ι.app k := s.1 (op k)
            ι.naturality _ _ α := (s.2 α.op).trans (Category.comp_id (s.1 (op _))).symm }
        exact ⟨(F.isColimitOfIsWellOrderContinuous j hj).desc c, fun k hk ↦ by
          simpa using (F.isColimitOfIsWellOrderContinuous j hj).fac c ⟨k, hk⟩⟩)
  let σ := d.sectionsMk ((Φ.iterationFunctorObjBotIso κ.ord.ToType).hom ≫ φ)
  let c : Cocone F :=
    { pt := A
      ι.app j := σ.1 (op j)
      ι.naturality _ _ f := (σ.2 f.op).trans (Category.comp_id (σ.1 (op _))).symm }
  refine ⟨(Φ.isColimitIterationCocone κ.ord.ToType).desc c, ?_⟩
  calc Φ.ιIteration κ.ord.ToType ≫ (Φ.isColimitIterationCocone κ.ord.ToType).desc c
      = ((Φ.iterationFunctorObjBotIso κ.ord.ToType).inv ≫
          (Φ.iterationCocone κ.ord.ToType).ι.app ⊥) ≫
          (Φ.isColimitIterationCocone κ.ord.ToType).desc c := rfl
    _ = (Φ.iterationFunctorObjBotIso κ.ord.ToType).inv ≫
          ((Φ.iterationCocone κ.ord.ToType).ι.app ⊥ ≫
          (Φ.isColimitIterationCocone κ.ord.ToType).desc c) := by rw [Category.assoc]
    _ = (Φ.iterationFunctorObjBotIso κ.ord.ToType).inv ≫ σ.1 (op ⊥) := by
        rw [(Φ.isColimitIterationCocone κ.ord.ToType).fac c ⊥]
    _ = (Φ.iterationFunctorObjBotIso κ.ord.ToType).inv ≫
          (Φ.iterationFunctorObjBotIso κ.ord.ToType).hom ≫ φ := by
        rw [d.sectionsMk_val_op_bot ((Φ.iterationFunctorObjBotIso κ.ord.ToType).hom ≫ φ)]
    _ = φ := by rw [Iso.inv_hom_id_assoc]

/-- If all domains of `M` are `κ`-presentable, `weakInjectiveObj M Z κ` is `M`-injective. -/
theorem isInjectiveAgainst_weakInjectiveObj {C : Type u} [Category.{v} C]
    [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C]
    (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M]
    (Z : C) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hDom : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), M f → IsCardinalPresentable.{w} X κ) :
    IsInjectiveAgainst M (weakInjectiveObj M Z κ) := by
  let _ := weakOrderBot κ
  exact isInjectiveAgainst_succStruct_iteration M (weakInjSuccStruct M Z) κ hDom
    (fun W _ _ f hf g ↦ toStep_extension M W f hf g)

/-- Every morphism `Z ⟶ A` into an `M`-injective object `A` factors weakly through
`toWeakInjectiveObj M Z κ`. -/
theorem weakInjectiveObj_weak_factorization {C : Type u} [Category.{v} C]
    [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C]
    (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M]
    (Z : C) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    {A : C} (hA : IsInjectiveAgainst M A) (φ : Z ⟶ A) :
    ∃ (ψ : weakInjectiveObj M Z κ ⟶ A), toWeakInjectiveObj M Z κ ≫ ψ = φ := by
  let _ := weakOrderBot κ
  exact weak_factorization_succStruct_iteration (weakInjSuccStruct M Z) κ
    (fun W ψ ↦ toStep_weak_factor M W hA ψ) φ

/-- Small-object weak reflection in a locally `κ`-presentable category via rank-raising. -/
theorem exists_weakInjectiveObj_of_isCardinalLocallyPresentable
    {C : Type u} [Category.{v} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable.{w} C κ]
    (M : MorphismProperty C) [MorphismProperty.IsSmall.{w} M] (Z : C) :
    ∃ (lam : Cardinal.{w}) (_ : Fact lam.IsRegular),
      κ ≤ lam ∧
      IsInjectiveAgainst M (weakInjectiveObj M Z lam) ∧
      ∀ {A : C}, IsInjectiveAgainst M A → ∀ (φ : Z ⟶ A),
        ∃ (ψ : weakInjectiveObj M Z lam ⟶ A), toWeakInjectiveObj M Z lam ≫ ψ = φ := by
  obtain ⟨lam, hreg, hle, _, hM⟩ := exists_cardinalPresentable_of_isSmall κ M
  have : Fact lam.IsRegular := hreg
  exact ⟨lam, hreg, hle,
    isInjectiveAgainst_weakInjectiveObj M Z lam (fun X Y f hf ↦ (hM f hf).1),
    fun hA φ ↦ weakInjectiveObj_weak_factorization M Z lam hA φ⟩

/-! ### 5. Non-Vacuity & Sharp Separation Witnesses in `Type u` -/

/-- Canonical surjection `ULift.{u} Bool ⟶ PUnit.{u + 1}` in `Type u`. -/
def boolToPUnit : (ULift.{u} Bool : Type u) ⟶ PUnit.{u + 1} :=
  TypeCat.ofHom (fun _ ↦ PUnit.unit)

/-- Canonical inclusion `PEmpty.{u + 1} ⟶ PUnit.{u + 1}` in `Type u`. -/
def pEmptyToPUnit : (PEmpty.{u + 1} : Type u) ⟶ PUnit.{u + 1} :=
  TypeCat.ofHom PEmpty.elim

/-- In `Type u`, `(MorphismProperty.single boolToPUnit.{u}).isLocal` characterizes
subsingletons. -/
theorem type_orthogonal_boolToPUnit_iff (Z : Type u) :
    (MorphismProperty.single boolToPUnit.{u}).isLocal Z ↔ Subsingleton Z := by
  rw [isLocal_single_iff_isOrthogonalTo]
  exact CategoryTheory.isOrthogonalTo_boolToPUnit_iff_subsingleton Z

attribute [local instance] Cardinal.fact_isRegular_aleph0 in
/-- In `Type u`, `(MorphismProperty.single boolToPUnit).isLocal` (`Subsingleton` types) is
nonempty, reflective, and locally finitely presentable. -/
theorem type_orthogonal_boolToPUnit_reflective :
    let M : MorphismProperty (Type u) := MorphismProperty.single boolToPUnit.{u}
    MorphismProperty.IsSmall.{u} M ∧
    M.isLocal PUnit.{u + 1} ∧
    M.isLocal PEmpty.{u + 1} ∧
    ¬ M.isLocal (ULift.{u} Bool) ∧
    Nonempty (Reflective M.isLocal.ι) ∧
    IsCardinalLocallyPresentable.{u} M.isLocal.FullSubcategory Cardinal.aleph0.{u} := by
  intro M
  have : Small.{u} Unit :=
    small_of_surjective (f := fun _ : PUnit.{u + 1} ↦ ()) (fun _ ↦ ⟨PUnit.unit, rfl⟩)
  have : MorphismProperty.IsSmall.{u} M := by
    change MorphismProperty.IsSmall.{u}
      (MorphismProperty.ofHoms (fun (_ : Unit) ↦ boolToPUnit.{u}))
    infer_instance
  have hM : ∀ ⦃X Y : Type u⦄ (f : X ⟶ Y), M f →
      IsCardinalPresentable.{u} X Cardinal.aleph0.{u} ∧
        IsCardinalPresentable.{u} Y Cardinal.aleph0.{u} := by
    rintro X Y f ⟨_⟩
    rw [CategoryTheory.Types.isCardinalPresentable_iff,
      CategoryTheory.Types.isCardinalPresentable_iff]
    exact ⟨hasCardinalLT_of_finite _ _ le_rfl, hasCardinalLT_of_finite _ _ le_rfl⟩
  obtain ⟨hR, hLCP, _, _⟩ :=
    smallOrthogonalityClass_isReflectiveSubcat_of_cardinal Cardinal.aleph0.{u} M hM
  refine ⟨inferInstance, ?_, ?_, ?_, hR, hLCP⟩
  · rw [type_orthogonal_boolToPUnit_iff]
    infer_instance
  · rw [type_orthogonal_boolToPUnit_iff]
    infer_instance
  · rw [type_orthogonal_boolToPUnit_iff]
    intro hSub
    exact Bool.false_ne_true (congrArg ULift.down (hSub.elim (ULift.up false) (ULift.up true)))

/-- In `Type u`, injectivity against `{PEmpty ⟶ PUnit}` characterizes nonempty types. -/
theorem type_injective_pEmptyToPUnit_iff (Z : Type u) :
    IsInjectiveAgainst (MorphismProperty.single pEmptyToPUnit.{u}) Z ↔ Nonempty Z := by
  constructor
  · intro hZ
    obtain ⟨h, _⟩ := hZ pEmptyToPUnit.{u} (MorphismProperty.prop_single _)
      (TypeCat.ofHom PEmpty.elim)
    exact ⟨h PUnit.unit⟩
  · rintro ⟨z₀⟩ X Y f ⟨_⟩ g
    refine ⟨TypeCat.ofHom (fun _ ↦ z₀), ?_⟩
    ext x
    exact x.elim

/-- In `Type u`, `(MorphismProperty.single pEmptyToPUnit)^{inj}` (`Nonempty` types) is NOT
closed under equalizers. -/
theorem type_injective_pEmptyToPUnit_not_closed_equalizers :
    let P : ObjectProperty (Type u) :=
      fun Z ↦ IsInjectiveAgainst (MorphismProperty.single pEmptyToPUnit.{u}) Z
    ¬ P.IsClosedUnderLimitsOfShape WalkingParallelPair := by
  intro P hClosed
  let B : Type u := ULift.{u} Bool
  let neg : B ⟶ B := TypeCat.ofHom (fun b ↦ ULift.up (!b.down))
  have hF : ∀ j : WalkingParallelPair, P ((parallelPair (𝟙 B) neg).obj j) := by
    rintro (_ | _) <;> dsimp [P] <;> rw [type_injective_pEmptyToPUnit_iff] <;> exact ⟨⟨true⟩⟩
  have hEq : P (equalizer (𝟙 B) neg) :=
    P.prop_limit (parallelPair (𝟙 B) neg) hF
  rw [show P (equalizer (𝟙 B) neg) ↔ Nonempty (equalizer (𝟙 B) neg) from
    type_injective_pEmptyToPUnit_iff _] at hEq
  obtain ⟨e⟩ := hEq
  have hc := congrArg (fun m ↦ (m e).down) (equalizer.condition (𝟙 B) neg)
  dsimp [neg] at hc
  cases hval : ((equalizer.ι (𝟙 B) neg) e).down <;> simp_all

/-- In `Type u`, `(MorphismProperty.single pEmptyToPUnit)^{inj}` (`Nonempty` types) is NOT
a reflective subcategory (`ι` is not a right adjoint). -/
theorem type_injective_pEmptyToPUnit_not_reflective :
    let P : ObjectProperty (Type u) :=
      fun Z ↦ IsInjectiveAgainst (MorphismProperty.single pEmptyToPUnit.{u}) Z
    ¬ P.ι.IsRightAdjoint := by
  intro P hAdj
  let L := P.ι.leftAdjoint
  let adj := Adjunction.ofIsRightAdjoint P.ι
  let A := L.obj PEmpty.{u + 1}
  have hA : Nonempty A.obj := (type_injective_pEmptyToPUnit_iff A.obj).1 A.property
  let B : P.FullSubcategory := ⟨ULift.{u} Bool, (type_injective_pEmptyToPUnit_iff _).2 ⟨⟨true⟩⟩⟩
  let f₁ : A ⟶ B := ObjectProperty.homMk (TypeCat.ofHom (fun _ ↦ ULift.up true))
  let f₂ : A ⟶ B := ObjectProperty.homMk (TypeCat.ofHom (fun _ ↦ ULift.up false))
  have huniq : adj.homEquiv PEmpty.{u + 1} B f₁ = adj.homEquiv PEmpty.{u + 1} B f₂ := by
    ext x
    exact x.elim
  have heq : f₁ = f₂ := (adj.homEquiv PEmpty.{u + 1} B).injective huniq
  have hpt : (f₁.hom (hA.some)).down = (f₂.hom (hA.some)).down :=
    congrArg (fun m ↦ (m.hom hA.some).down) heq
  simp [f₁, f₂] at hpt

attribute [local instance] Cardinal.fact_isRegular_aleph0 in
/-- Sharp separation bundle in `Type u`: `(single pEmptyToPUnit)^{inj}` is a small injectivity
class closed under arbitrary products and `ℵ₀`-filtered colimits, yet neither closed under
equalizers nor reflective, contrasting with the reflective locally finitely presentable
small orthogonality class `(single boolToPUnit)^⊥`. -/
theorem smallInjectivityClass_separation_witness :
    let M : MorphismProperty (Type u) := MorphismProperty.single boolToPUnit.{u}
    let M' : MorphismProperty (Type u) := MorphismProperty.single pEmptyToPUnit.{u}
    let P' : ObjectProperty (Type u) := fun Z ↦ IsInjectiveAgainst M' Z
    (MorphismProperty.IsSmall.{u} M ∧ Nonempty (Reflective M.isLocal.ι) ∧
      IsCardinalLocallyPresentable.{u} M.isLocal.FullSubcategory Cardinal.aleph0.{u}) ∧
    (MorphismProperty.IsSmall.{u} M' ∧
      (∀ (ι : Type u) (Z : ι → Type u),
        (∀ i, IsInjectiveAgainst M' (Z i)) → IsInjectiveAgainst M' (∏ᶜ Z)) ∧
      (∀ (J : Type u) [SmallCategory J] [IsFiltered J] (F : J ⥤ Type u) (c : Cocone F),
        IsColimit c → (∀ j, IsInjectiveAgainst M' (F.obj j)) → IsInjectiveAgainst M' c.pt) ∧
      ¬ P'.IsClosedUnderLimitsOfShape WalkingParallelPair ∧
      ¬ P'.ι.IsRightAdjoint) := by
  intro M M' P'
  have : Small.{u} Unit :=
    small_of_surjective (f := fun _ : PUnit.{u + 1} ↦ ()) (fun _ ↦ ⟨PUnit.unit, rfl⟩)
  have : MorphismProperty.IsSmall.{u} M' := by
    change MorphismProperty.IsSmall.{u}
      (MorphismProperty.ofHoms (fun (_ : Unit) ↦ pEmptyToPUnit.{u}))
    infer_instance
  obtain ⟨hMs, _, _, _, hRefl, hLCP⟩ := type_orthogonal_boolToPUnit_reflective.{u}
  refine ⟨⟨hMs, hRefl, hLCP⟩, ⟨inferInstance, ?_, ?_, ?_, ?_⟩⟩
  · intro ι Z hZ
    exact isInjectiveAgainst_pi Z hZ
  · intro J _ _ F c hc hF
    have : IsCardinalFiltered J Cardinal.aleph0.{u} :=
      (isCardinalFiltered_aleph0_iff J).2 inferInstance
    refine isInjectiveAgainst_of_isColimit_cardinalFiltered Cardinal.aleph0.{u} ?_ hc hF
    rintro X Y f ⟨_⟩
    rw [CategoryTheory.Types.isCardinalPresentable_iff]
    exact hasCardinalLT_of_finite _ _ le_rfl
  · exact type_injective_pEmptyToPUnit_not_closed_equalizers.{u}
  · exact type_injective_pEmptyToPUnit_not_reflective.{u}

end Condensed.NuclearLiquidAccessible
