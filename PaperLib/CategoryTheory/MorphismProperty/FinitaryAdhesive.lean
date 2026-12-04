module

public import PaperLib.CategoryTheory.MorphismProperty.AdhesiveHLR
public import Mathlib.CategoryTheory.Subobject.Basic

/-!
# Finitary Adhesive HLR Categories, Effective Unions, and Finitary Restriction

This module develops `M`-initial objects, finite coproducts, `M`-effective unions, `M`-finite
objects, and the finitary restriction of high-level replacement (HLR) and `M`-adhesive categories
under standard Lean axioms:

1. **`M`-initial objects, strictness, and finite coproducts (`MorphismProperty.IsMInitial`,
   `MorphismProperty.HasMInitial`)**: an initial object `I` whose unique morphisms `I ⟶ A` all
   belong to `M` is strict with respect to monomorphisms and `M`-morphisms
   (`IsMInitial.isIso_of_mem`, `isIso_of_mem_to_mInitial`), and in any `VerticalWeakAdhesiveHLR`
   (`MAdhesive`) category with an `M`-initial object, pushouts over the `M`-initial object
   construct disjoint binary coproducts with injections in `M`
   (`hasBinaryCoproducts_of_hasMInitial`, `coprod_inl_mem`, `coprod_inr_mem`,
   `isPullback_mInitialTo_coprod`) as well as all finite coproducts
   (`hasFiniteCoproducts_of_hasMInitial`).
2. **`M`-effective unions (`MorphismProperty.HasEffectiveUnions`)**: stability of `M` under the
   mediating morphism from the pushout of a pullback of two `M`-morphisms, satisfied by
   `monomorphisms C` in any `HorizontalWeakAdhesiveHLR` or `Adhesive` category and by
   `isomorphisms C` in any category.
3. **`M`-subobjects, `M`-finite objects, and closure properties (`MorphismProperty.MSubobject`,
   `MorphismProperty.IsMFinite`, `MorphismProperty.IsFinitary`)**: isomorphism classes of
   `M`-monomorphisms into `X`, independence of chosen representatives (`mem_arrow_mk_iff`), and
   closure of `IsMFinite` under isomorphisms, `M`-initial objects, `M`-subobjects, pullbacks along
   `M`, and pushouts along `M` in `VerticalWeakAdhesiveHLR` categories (`IsMFinite.of_isPushout`).
4. **Finitary restriction (`MorphismProperty.FinitaryRestriction`,
   `MorphismProperty.finitaryMorphismProperty`)**: the full subcategory of `M`-finite objects
   carries a canonical bijection `MSubobject (finitaryMorphismProperty M) X ≃ MSubobject M X.obj`,
   is unconditionally `IsFinitary`, and inherits `IsHLRClass`, `VerticalWeakAdhesiveHLR`
   (`MAdhesive`), `HorizontalWeakAdhesiveHLR`, `WeakAdhesiveHLR`, `HasMInitial`,
   `HasEffectiveUnions`, and (when `IsMFinite M` is closed under cospan limits in `C`)
   `AdhesiveHLR`.
5. **Finite sets (`FintypeCat.instHasMInitialMonomorphisms`,
   `FintypeCat.instHasEffectiveUnionsMonomorphisms`, `FintypeCat.instIsFinitaryMonomorphisms`)**:
   the category `FintypeCat.{u}` of finite types is finitary with `M`-initial object and effective
   unions for `monomorphisms FintypeCat.{u}`.

## Main declarations

* `CategoryTheory.MorphismProperty.IsMInitial`,
  `CategoryTheory.MorphismProperty.HasMInitial`,
  `CategoryTheory.MorphismProperty.mInitial`,
  `CategoryTheory.MorphismProperty.mInitialTo`: `M`-initial objects and canonical morphisms.
* `CategoryTheory.MorphismProperty.IsMInitial.isIso_of_mem`,
  `CategoryTheory.MorphismProperty.isIso_of_mem_to_mInitial`,
  `CategoryTheory.MorphismProperty.hasBinaryCoproducts_of_hasMInitial`,
  `CategoryTheory.MorphismProperty.hasFiniteCoproducts_of_hasMInitial`,
  `CategoryTheory.MorphismProperty.coprod_inl_mem`,
  `CategoryTheory.MorphismProperty.coprod_inr_mem`,
  `CategoryTheory.MorphismProperty.isPullback_mInitialTo_coprod`: strictness and disjoint finite
  coproducts in `MAdhesive` categories with an `M`-initial object.
* `CategoryTheory.MorphismProperty.HasEffectiveUnions`: `M`-effective unions and canonical
  instances for `monomorphisms C` and `isomorphisms C`.
* `CategoryTheory.MorphismProperty.MSubobject`,
  `CategoryTheory.MorphismProperty.IsMFinite`,
  `CategoryTheory.MorphismProperty.IsFinitary`: `M`-subobjects, `M`-finite objects, and finitary
  categories, with `IsMFinite.of_mem`, `IsMFinite.of_isPullback`, and `IsMFinite.of_isPushout`.
* `CategoryTheory.MorphismProperty.FinitaryRestriction`,
  `CategoryTheory.MorphismProperty.finitaryMorphismProperty`,
  `CategoryTheory.MorphismProperty.mSubobjectFinitaryEquiv`: finitary restriction and inheritance
  of the adhesive HLR hierarchy.
-/

public section

universe v u

namespace CategoryTheory.MorphismProperty

open Limits

section MInitialAndCoproducts

variable {C : Type u} [Category.{v} C]

/-- An object `I : C` is *`M`-initial* if `I` is an initial object in `C` and every morphism out of
`I` belongs to `M`. -/
structure IsMInitial (M : MorphismProperty C) (I : C) : Prop where
  /-- The object `I` is initial in `C`. -/
  nonempty_isInitial : Nonempty (IsInitial I)
  /-- Every morphism with domain `I` belongs to `M`. -/
  mem_of_from : ∀ ⦃A : C⦄ (f : I ⟶ A), M f

/-- Characterization of `IsMInitial` as a conjunction. -/
theorem isMInitial_iff (M : MorphismProperty C) (I : C) :
    M.IsMInitial I ↔ Nonempty (IsInitial I) ∧ ∀ ⦃A : C⦄ (f : I ⟶ A), M f :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Construct `IsMInitial` from a witness `hI : IsInitial I` and membership of the canonical
morphisms `hI.to A` in `M`. -/
theorem IsMInitial.of_isInitial {M : MorphismProperty C} {I : C} (hI : IsInitial I)
    (hmem : ∀ A : C, M (hI.to A)) : M.IsMInitial I :=
  ⟨⟨hI⟩, fun {A} f => by rw [hI.hom_ext f (hI.to A)]; exact hmem A⟩

/-- Extract a `Limits.IsInitial` witness from `IsMInitial`. -/
noncomputable def IsMInitial.isInitial {M : MorphismProperty C} {I : C} (hI : M.IsMInitial I) :
    IsInitial I :=
  Classical.choice hI.nonempty_isInitial

/-- The unique morphism from an `M`-initial object `I` to `A`. -/
noncomputable def IsMInitial.to {M : MorphismProperty C} {I : C} (hI : M.IsMInitial I) (A : C) :
    I ⟶ A :=
  hI.isInitial.to A

/-- The canonical morphism `hI.to A` from an `M`-initial object belongs to `M`. -/
theorem IsMInitial.to_mem {M : MorphismProperty C} {I : C} (hI : M.IsMInitial I) (A : C) :
    M (hI.to A) :=
  hI.mem_of_from _

/-- Any two morphisms out of an `M`-initial object are equal. -/
theorem IsMInitial.hom_ext {M : MorphismProperty C} {I A : C} (hI : M.IsMInitial I)
    (f g : I ⟶ A) : f = g :=
  hI.isInitial.hom_ext f g

/-- `IsMInitial` is invariant under isomorphism when `M` respects isomorphisms. -/
theorem IsMInitial.of_iso {M : MorphismProperty C} [M.RespectsIso] {I J : C}
    (hI : M.IsMInitial I) (e : I ≅ J) : M.IsMInitial J :=
  ⟨⟨IsInitial.ofIso hI.isInitial e⟩, fun {_} f =>
    (M.cancel_left_of_respectsIso e.hom f).mp (hI.mem_of_from (e.hom ≫ f))⟩

/-- **Strictness of `M`-initial objects for monomorphisms**: every monomorphism into an `M`-initial
object is an isomorphism. -/
theorem IsMInitial.isIso_of_mono {M : MorphismProperty C} {I X : C} (hI : M.IsMInitial I)
    (f : X ⟶ I) [Mono f] : IsIso f := by
  refine ⟨⟨hI.to X, ?_, hI.hom_ext _ _⟩⟩
  rw [← cancel_mono f, Category.assoc, hI.hom_ext (hI.to X ≫ f) (𝟙 I),
    Category.comp_id, Category.id_comp]

/-- **Strictness of `M`-initial objects for `M`-morphisms**: in any HLR class `M`, every
`M`-morphism into an `M`-initial object is an isomorphism. -/
theorem IsMInitial.isIso_of_mem {M : MorphismProperty C} [IsHLRClass M] {I X : C}
    (hI : M.IsMInitial I) {f : X ⟶ I} (hf : M f) : IsIso f :=
  have := M.mono_of hf
  hI.isIso_of_mono f

/-- Typeclass asserting that `(C, M)` admits an `M`-initial object. -/
class HasMInitial (M : MorphismProperty C) : Prop where
  /-- Existence of an `M`-initial object in `C`. -/
  exists_isMInitial : ∃ I : C, M.IsMInitial I

/-- A chosen `M`-initial object when `[HasMInitial M]` holds. -/
noncomputable def mInitial (M : MorphismProperty C) [HasMInitial M] : C :=
  Classical.choose (HasMInitial.exists_isMInitial (M := M))

/-- The chosen object `mInitial M` satisfies `IsMInitial`. -/
theorem mInitial_isMInitial (M : MorphismProperty C) [HasMInitial M] :
    M.IsMInitial (mInitial M) :=
  Classical.choose_spec (HasMInitial.exists_isMInitial (M := M))

/-- `mInitial M` is an initial object of `C`. -/
noncomputable def mInitialIsInitial (M : MorphismProperty C) [HasMInitial M] :
    IsInitial (mInitial M) :=
  (mInitial_isMInitial M).isInitial

/-- The unique morphism from `mInitial M` to `A`. -/
noncomputable def mInitialTo (M : MorphismProperty C) [HasMInitial M] (A : C) :
    mInitial M ⟶ A :=
  (mInitialIsInitial M).to A

/-- Every morphism out of `mInitial M` belongs to `M`. -/
theorem mInitial_mem_of_from (M : MorphismProperty C) [HasMInitial M] {A : C}
    (f : mInitial M ⟶ A) : M f :=
  (mInitial_isMInitial M).mem_of_from f

/-- The canonical morphism `mInitialTo M A : mInitial M ⟶ A` belongs to `M`. -/
theorem mInitialTo_mem (M : MorphismProperty C) [HasMInitial M] (A : C) :
    M (mInitialTo M A) :=
  mInitial_mem_of_from M _

/-- Uniqueness of morphisms out of `mInitial M`. -/
theorem mInitialTo_unique (M : MorphismProperty C) [HasMInitial M] {A : C}
    (f : mInitial M ⟶ A) : f = mInitialTo M A :=
  (mInitialIsInitial M).hom_ext f _

/-- Any two morphisms out of `mInitial M` are equal. -/
theorem mInitial_hom_ext (M : MorphismProperty C) [HasMInitial M] {A : C}
    (f g : mInitial M ⟶ A) : f = g :=
  (mInitialIsInitial M).hom_ext f g

/-- Composing `mInitialTo M A` with `f : A ⟶ B` yields `mInitialTo M B`. -/
@[simp]
theorem mInitialTo_comp (M : MorphismProperty C) [HasMInitial M] {A B : C} (f : A ⟶ B) :
    mInitialTo M A ≫ f = mInitialTo M B :=
  mInitial_hom_ext M _ _

/-- The canonical morphism from `mInitial M` to itself is the identity. -/
@[simp]
theorem mInitialTo_self (M : MorphismProperty C) [HasMInitial M] :
    mInitialTo M (mInitial M) = 𝟙 (mInitial M) :=
  mInitial_hom_ext M _ _

/-- Every `M`-morphism into `mInitial M` is an isomorphism when `M` is an HLR class. -/
theorem isIso_of_mem_to_mInitial {M : MorphismProperty C} [IsHLRClass M] [HasMInitial M]
    {X : C} {f : X ⟶ mInitial M} (hf : M f) : IsIso f :=
  (mInitial_isMInitial M).isIso_of_mem hf

/-- Existence of an `M`-initial object implies `HasInitial C`. -/
theorem HasMInitial.hasInitial (M : MorphismProperty C) [HasMInitial M] : HasInitial C :=
  (mInitialIsInitial M).hasInitial

/-- In any HLR class `M` with `[HasMInitial M]`, `C` belongs to `InitialMonoClass`. -/
theorem HasMInitial.initialMonoClass (M : MorphismProperty C) [IsHLRClass M] [HasMInitial M] :
    InitialMonoClass C :=
  InitialMonoClass.of_isInitial (mInitialIsInitial M) fun X => M.mono_of (mInitialTo_mem M X)

/-- Any pushout square over an initial object `I` exhibits a binary coproduct cofan. -/
noncomputable def isColimitBinaryCofanOfIsPushout {I A B P : C} (hI : IsInitial I)
    {iA : I ⟶ A} {iB : I ⟶ B} {inl : A ⟶ P} {inr : B ⟶ P}
    (hpo : IsPushout iA iB inl inr) : IsColimit (BinaryCofan.mk inl inr) :=
  BinaryCofan.IsColimit.mk _
    (fun f g => hpo.desc f g (hI.hom_ext _ _))
    (fun f g => hpo.inl_desc f g (hI.hom_ext _ _))
    (fun f g => hpo.inr_desc f g (hI.hom_ext _ _))
    (fun _ _ _ h₁ h₂ =>
      hpo.hom_ext (h₁.trans (hpo.inl_desc _ _ _).symm) (h₂.trans (hpo.inr_desc _ _ _).symm))

/-- Conversely, every colimiting binary cofan forms a pushout square over any initial object. -/
theorem isPushout_of_isColimit_binaryCofan {I A B : C} (hI : IsInitial I)
    {c : BinaryCofan A B} (hc : IsColimit c) :
    IsPushout (hI.to A) (hI.to B) c.inl c.inr where
  w := hI.hom_ext _ _
  isColimit' :=
    ⟨PushoutCocone.IsColimit.mk _
      (fun s => (BinaryCofan.IsColimit.desc' hc s.inl s.inr).1)
      (fun s => (BinaryCofan.IsColimit.desc' hc s.inl s.inr).2.1)
      (fun s => (BinaryCofan.IsColimit.desc' hc s.inl s.inr).2.2)
      (fun s _ h₁ h₂ =>
        BinaryCofan.IsColimit.hom_ext hc
          (h₁.trans (BinaryCofan.IsColimit.desc' hc s.inl s.inr).2.1.symm)
          (h₂.trans (BinaryCofan.IsColimit.desc' hc s.inl s.inr).2.2.symm))⟩

/-- The binary cofan of `A` and `B` constructed as the pushout of `mInitialTo M A` and
`mInitialTo M B` in a `VerticalWeakAdhesiveHLR` category. -/
noncomputable def mInitialBinaryCofan (M : MorphismProperty C) [VerticalWeakAdhesiveHLR M]
    [HasMInitial M] (A B : C) : BinaryCofan A B :=
  let := VerticalWeakAdhesiveHLR.hasPushout_of_mem_left
    (mInitialTo M A) (mInitialTo M B) (mInitialTo_mem M A)
  BinaryCofan.mk (pushout.inl (mInitialTo M A) (mInitialTo M B))
    (pushout.inr (mInitialTo M A) (mInitialTo M B))

/-- `mInitialBinaryCofan M A B` is a colimit cocone exhibiting `A ⨿ B`. -/
noncomputable def mInitialBinaryCofanIsColimit (M : MorphismProperty C)
    [VerticalWeakAdhesiveHLR M] [HasMInitial M] (A B : C) :
    IsColimit (mInitialBinaryCofan M A B) :=
  let := VerticalWeakAdhesiveHLR.hasPushout_of_mem_left
    (mInitialTo M A) (mInitialTo M B) (mInitialTo_mem M A)
  isColimitBinaryCofanOfIsPushout (mInitialIsInitial M)
    (IsPushout.of_hasPushout (mInitialTo M A) (mInitialTo M B))

/-- The left injection of `mInitialBinaryCofan M A B` belongs to `M`. -/
theorem mInitialBinaryCofan_inl_mem (M : MorphismProperty C) [VerticalWeakAdhesiveHLR M]
    [HasMInitial M] (A B : C) : M (mInitialBinaryCofan M A B).inl :=
  let := VerticalWeakAdhesiveHLR.hasPushout_of_mem_left
    (mInitialTo M A) (mInitialTo M B) (mInitialTo_mem M A)
  M.of_isPushout (IsPushout.of_hasPushout (mInitialTo M A) (mInitialTo M B)) (mInitialTo_mem M B)

/-- The right injection of `mInitialBinaryCofan M A B` belongs to `M`. -/
theorem mInitialBinaryCofan_inr_mem (M : MorphismProperty C) [VerticalWeakAdhesiveHLR M]
    [HasMInitial M] (A B : C) : M (mInitialBinaryCofan M A B).inr :=
  let := VerticalWeakAdhesiveHLR.hasPushout_of_mem_left
    (mInitialTo M A) (mInitialTo M B) (mInitialTo_mem M A)
  M.of_isPushout (IsPushout.of_hasPushout (mInitialTo M A) (mInitialTo M B)).flip
    (mInitialTo_mem M A)

/-- Every pair of objects in a `VerticalWeakAdhesiveHLR` category with `[HasMInitial M]` admits a
binary coproduct. -/
theorem hasBinaryCoproduct_of_hasMInitial (M : MorphismProperty C) [VerticalWeakAdhesiveHLR M]
    [HasMInitial M] (A B : C) : HasBinaryCoproduct A B :=
  HasColimit.mk ⟨mInitialBinaryCofan M A B, mInitialBinaryCofanIsColimit M A B⟩

/-- Every `VerticalWeakAdhesiveHLR` (`MAdhesive`) category with `[HasMInitial M]` has all binary
coproducts. -/
theorem hasBinaryCoproducts_of_hasMInitial (M : MorphismProperty C) [VerticalWeakAdhesiveHLR M]
    [HasMInitial M] : HasBinaryCoproducts C :=
  have := fun {X Y : C} => hasBinaryCoproduct_of_hasMInitial M X Y
  hasBinaryCoproducts_of_hasColimit_pair C

/-- Every `VerticalWeakAdhesiveHLR` (`MAdhesive`) category with `[HasMInitial M]` has all finite
coproducts. -/
theorem hasFiniteCoproducts_of_hasMInitial (M : MorphismProperty C) [VerticalWeakAdhesiveHLR M]
    [HasMInitial M] : HasFiniteCoproducts C := by
  have := HasMInitial.hasInitial M
  have := hasBinaryCoproducts_of_hasMInitial M
  exact hasFiniteCoproducts_of_has_binary_and_initial

/-- For any binary coproduct `A ⨿ B` in a category with an HLR class `M` and `[HasMInitial M]`,
the left coproduct injection `coprod.inl : A ⟶ A ⨿ B` belongs to `M`. -/
theorem coprod_inl_mem (M : MorphismProperty C) [IsHLRClass M] [HasMInitial M] (A B : C)
    [HasBinaryCoproduct A B] : M (coprod.inl : A ⟶ A ⨿ B) :=
  M.of_isPushout
    (isPushout_of_isColimit_binaryCofan (c := BinaryCofan.mk coprod.inl coprod.inr)
      (mInitialIsInitial M) (coprodIsCoprod A B))
    (mInitialTo_mem M B)

/-- For any binary coproduct `A ⨿ B` in a category with an HLR class `M` and `[HasMInitial M]`,
the right coproduct injection `coprod.inr : B ⟶ A ⨿ B` belongs to `M`. -/
theorem coprod_inr_mem (M : MorphismProperty C) [IsHLRClass M] [HasMInitial M] (A B : C)
    [HasBinaryCoproduct A B] : M (coprod.inr : B ⟶ A ⨿ B) :=
  M.of_isPushout
    (isPushout_of_isColimit_binaryCofan (c := BinaryCofan.mk coprod.inl coprod.inr)
      (mInitialIsInitial M) (coprodIsCoprod A B)).flip
    (mInitialTo_mem M A)

/-- **Disjointness of binary coproducts**: in a `VerticalWeakAdhesiveHLR` (`MAdhesive`) category
with `[HasMInitial M]`, the pullback of `coprod.inl` and `coprod.inr` is `mInitial M`. -/
theorem isPullback_mInitialTo_coprod (M : MorphismProperty C) [VerticalWeakAdhesiveHLR M]
    [HasMInitial M] (A B : C) [HasBinaryCoproduct A B] :
    IsPullback (mInitialTo M A) (mInitialTo M B) (coprod.inl : A ⟶ A ⨿ B) coprod.inr :=
  VerticalWeakAdhesiveHLR.isPullback_of_isPushout_left (mInitialTo_mem M A)
    (isPushout_of_isColimit_binaryCofan (c := BinaryCofan.mk coprod.inl coprod.inr)
      (mInitialIsInitial M) (coprodIsCoprod A B))

end MInitialAndCoproducts

section EffectiveUnions

variable {C : Type u} [Category.{v} C]

/-- `(C, M)` has *`M`-effective unions* if whenever a pullback square `IsPullback b₁ b₂ d₁ d₂` of
`M`-morphisms is split by a pushout square `IsPushout b₁ b₂ c₁ c₂` of `M`-morphisms, the induced
mediating union morphism `hpo.desc d₁ d₂ hpb.w` belongs to `M`. -/
class HasEffectiveUnions (M : MorphismProperty C) : Prop where
  /-- The mediating morphism from the pushout of a pullback of `M`-morphisms belongs to `M`. -/
  desc_mem_of_isPushout_of_isPullback :
    ∀ {A B₁ B₂ D E : C} {b₁ : A ⟶ B₁} {b₂ : A ⟶ B₂} {c₁ : B₁ ⟶ D} {c₂ : B₂ ⟶ D}
      {d₁ : B₁ ⟶ E} {d₂ : B₂ ⟶ E},
      M b₁ → M b₂ → M c₁ → M c₂ → M d₁ → M d₂ →
      (hpo : IsPushout b₁ b₂ c₁ c₂) → (hpb : IsPullback b₁ b₂ d₁ d₂) →
      M (hpo.desc d₁ d₂ hpb.w)

/-- Constructor for `HasEffectiveUnions` requiring only membership of the outer cospan legs
`d₁` and `d₂` in `M`. -/
theorem HasEffectiveUnions.of_desc_mem {M : MorphismProperty C}
    (h : ∀ {A B₁ B₂ D E : C} {b₁ : A ⟶ B₁} {b₂ : A ⟶ B₂} {c₁ : B₁ ⟶ D} {c₂ : B₂ ⟶ D}
      {d₁ : B₁ ⟶ E} {d₂ : B₂ ⟶ E},
      M d₁ → M d₂ → (hpo : IsPushout b₁ b₂ c₁ c₂) → (hpb : IsPullback b₁ b₂ d₁ d₂) →
      M (hpo.desc d₁ d₂ hpb.w)) : HasEffectiveUnions M :=
  ⟨fun _ _ _ _ hd₁ hd₂ hpo hpb => h hd₁ hd₂ hpo hpb⟩

/-- When `M` is stable under base change and cobase change, `HasEffectiveUnions.desc_mem` requires
only `M d₁` and `M d₂`. -/
theorem HasEffectiveUnions.desc_mem {M : MorphismProperty C}
    [M.IsStableUnderBaseChange] [M.IsStableUnderCobaseChange] [HasEffectiveUnions M]
    {A B₁ B₂ D E : C} {b₁ : A ⟶ B₁} {b₂ : A ⟶ B₂} {c₁ : B₁ ⟶ D} {c₂ : B₂ ⟶ D}
    {d₁ : B₁ ⟶ E} {d₂ : B₂ ⟶ E} (hd₁ : M d₁) (hd₂ : M d₂)
    (hpo : IsPushout b₁ b₂ c₁ c₂) (hpb : IsPullback b₁ b₂ d₁ d₂) :
    M (hpo.desc d₁ d₂ hpb.w) := by
  have hb₂ : M b₂ := M.of_isPullback hpb hd₁
  have hb₁ : M b₁ := M.of_isPullback hpb.flip hd₂
  have hc₁ : M c₁ := M.of_isPushout hpo hb₂
  have hc₂ : M c₂ := M.of_isPushout hpo.flip hb₁
  exact HasEffectiveUnions.desc_mem_of_isPushout_of_isPullback hb₁ hb₂ hc₁ hc₂ hd₁ hd₂ hpo hpb

/-- Specialisation of `HasEffectiveUnions.desc_mem` to chosen `pullback` and `pushout` objects. -/
theorem HasEffectiveUnions.pushout_desc_mem {M : MorphismProperty C}
    [M.IsStableUnderBaseChange] [M.IsStableUnderCobaseChange] [HasEffectiveUnions M]
    {Z A B : C} {a : A ⟶ Z} {b : B ⟶ Z} (ha : M a) (hb : M b)
    [HasPullback a b] [HasPushout (pullback.fst a b) (pullback.snd a b)] :
    M (pushout.desc a b pullback.condition) := by
  have hpo := IsPushout.of_hasPushout (pullback.fst a b) (pullback.snd a b)
  have h_eq : pushout.desc a b pullback.condition = hpo.desc a b pullback.condition := by
    apply pushout.hom_ext <;> simp
  rw [h_eq]
  exact HasEffectiveUnions.desc_mem ha hb hpo (IsPullback.of_hasPullback a b)

/-- In any horizontally weak adhesive HLR category for `monomorphisms C`, unions of subobjects are
effective (`HasEffectiveUnions (monomorphisms C)`). -/
instance instHasEffectiveUnionsMonomorphisms [HorizontalWeakAdhesiveHLR (monomorphisms C)] :
    HasEffectiveUnions (monomorphisms C) :=
  HasEffectiveUnions.of_desc_mem fun hd₁ hd₂ hpo hpb => by
    rw [monomorphisms.iff]
    exact HorizontalWeakAdhesiveHLR.mono_desc_of_isPushout_of_isPullback hd₁ hd₂ hpo hpb

/-- Every adhesive category has effective unions of monomorphisms. -/
theorem instHasEffectiveUnionsOfAdhesive [Adhesive C] :
    HasEffectiveUnions (monomorphisms C) :=
  inferInstance

/-- On any category `C`, the class of isomorphisms has effective unions. -/
instance instHasEffectiveUnionsIsomorphisms : HasEffectiveUnions (isomorphisms C) where
  desc_mem_of_isPushout_of_isPullback {_ _ _ _ _ _ _ c₁ _ d₁ d₂} _ _ hc₁ _ hd₁ _ hpo hpb := by
    rw [isomorphisms.iff] at hc₁ hd₁ ⊢
    have h_eq : hpo.desc d₁ d₂ hpb.w = inv c₁ ≫ d₁ := by
      rw [IsIso.eq_inv_comp, hpo.inl_desc]
    rw [h_eq]
    infer_instance

end EffectiveUnions

section MSubobjectsAndFiniteness

variable {C : Type u} [Category.{v} C]

/-- When `M` respects isomorphisms, the chosen representative arrow `(Subobject.mk f).arrow` of a
monomorphism `f` belongs to `M` if and only if `f` belongs to `M`. -/
theorem mem_arrow_mk_iff (M : MorphismProperty C) [M.RespectsIso] {X Y : C}
    (f : Y ⟶ X) [Mono f] : M (Subobject.mk f).arrow ↔ M f := by
  rw [← Subobject.underlyingIso_hom_comp_eq_mk f, M.cancel_left_of_respectsIso]

/-- Independence of representatives for `M`-subobjects: `S.arrow ∈ M` holds if and only if every
monomorphic representative `f` of `S` belongs to `M`. -/
theorem mem_arrow_iff_forall_mk (M : MorphismProperty C) [M.RespectsIso] {X : C}
    (S : Subobject X) :
    M S.arrow ↔ ∀ ⦃Y : C⦄ (f : Y ⟶ X) [Mono f], Subobject.mk f = S → M f := by
  constructor
  · rintro hS Y f _ rfl
    exact (mem_arrow_mk_iff M f).mp hS
  · intro h
    exact h S.arrow (Subobject.mk_arrow S)

/-- The type of *`M`-subobjects* of `X : C`, defined as subobjects `S : Subobject X` whose
canonical monomorphism `S.arrow` belongs to `M`. -/
@[expose]
def MSubobject (M : MorphismProperty C) (X : C) : Type (max u v) :=
  { S : Subobject X // M S.arrow }

/-- Underlying `Subobject X` of an `M`-subobject. -/
def MSubobject.subobject {M : MorphismProperty C} {X : C} (S : MSubobject M X) : Subobject X :=
  S.1

/-- The canonical monomorphism into `X` representing an `M`-subobject `S`. -/
noncomputable def MSubobject.arrow {M : MorphismProperty C} {X : C} (S : MSubobject M X) :
    (S.subobject : C) ⟶ X :=
  S.subobject.arrow

/-- The canonical arrow of an `M`-subobject belongs to `M`. -/
theorem MSubobject.arrow_mem {M : MorphismProperty C} {X : C} (S : MSubobject M X) :
    M S.arrow :=
  S.2

/-- The canonical arrow of an `M`-subobject is a monomorphism. -/
instance MSubobject.instMonoArrow {M : MorphismProperty C} {X : C} (S : MSubobject M X) :
    Mono S.arrow :=
  inferInstanceAs (Mono S.subobject.arrow)

/-- Two `M`-subobjects are equal if their underlying subobjects are equal. -/
@[ext]
theorem MSubobject.ext {M : MorphismProperty C} {X : C} {S T : MSubobject M X}
    (h : S.subobject = T.subobject) : S = T :=
  Subtype.ext h

/-- Construct an `M`-subobject from `S : Subobject X` and `hS : M S.arrow`. -/
def MSubobject.mk' {M : MorphismProperty C} {X : C} (S : Subobject X) (hS : M S.arrow) :
    MSubobject M X :=
  ⟨S, hS⟩

/-- Underlying subobject of `MSubobject.mk'`. -/
@[simp]
theorem MSubobject.subobject_mk' {M : MorphismProperty C} {X : C} (S : Subobject X)
    (hS : M S.arrow) : (MSubobject.mk' S hS).subobject = S := by
  rfl

/-- Construct an `M`-subobject from a monomorphism `f : Y ⟶ X` satisfying `M f`. -/
def MSubobject.ofMem {M : MorphismProperty C} [M.RespectsIso] {X Y : C} (f : Y ⟶ X) [Mono f]
    (hf : M f) : MSubobject M X :=
  ⟨Subobject.mk f, (mem_arrow_mk_iff M f).mpr hf⟩

/-- Underlying subobject of `MSubobject.ofMem`. -/
@[simp]
theorem MSubobject.subobject_ofMem {M : MorphismProperty C} [M.RespectsIso] {X Y : C}
    (f : Y ⟶ X) [Mono f] (hf : M f) : (MSubobject.ofMem f hf).subobject = Subobject.mk f := by
  rfl

/-- Canonical equivalence between `MSubobject M X` and `{ S : Subobject X // M S.arrow }`. -/
def MSubobject.equivSubtype (M : MorphismProperty C) (X : C) :
    MSubobject M X ≃ { S : Subobject X // M S.arrow } :=
  Equiv.refl _

/-- Partial order on `MSubobject M X` inherited from `Subobject X`. -/
instance MSubobject.instPartialOrder (M : MorphismProperty C) (X : C) :
    PartialOrder (MSubobject M X) :=
  Subtype.partialOrder _

/-- `MSubobject M X` is inhabited by the maximal `M`-subobject `𝟙 X` when `M` contains
identities and respects isomorphisms. -/
instance MSubobject.instInhabited (M : MorphismProperty C) [M.ContainsIdentities] [M.RespectsIso]
    (X : C) : Inhabited (MSubobject M X) :=
  ⟨MSubobject.ofMem (𝟙 X) (M.id_mem X)⟩

/-- An isomorphism `e : X ≅ Y` induces a bijection `MSubobject M X ≃ MSubobject M Y` when `M`
respects isomorphisms. -/
noncomputable def MSubobject.equivOfIso (M : MorphismProperty C) [M.RespectsIso]
    {X Y : C} (e : X ≅ Y) : MSubobject M X ≃ MSubobject M Y where
  toFun S := MSubobject.ofMem (S.arrow ≫ e.hom)
    ((M.cancel_right_of_respectsIso S.arrow e.hom).mpr S.arrow_mem)
  invFun T := MSubobject.ofMem (T.arrow ≫ e.inv)
    ((M.cancel_right_of_respectsIso T.arrow e.inv).mpr T.arrow_mem)
  left_inv S := by
    apply MSubobject.ext
    dsimp [MSubobject.arrow]
    refine (Subobject.mk_eq_mk_of_comm ((Subobject.mk (S.subobject.arrow ≫ e.hom)).arrow ≫ e.inv)
      S.subobject.arrow (Subobject.underlyingIso (S.subobject.arrow ≫ e.hom)) ?_).trans
      (Subobject.mk_arrow _)
    rw [Iso.eq_comp_inv, Category.assoc]
    exact Subobject.underlyingIso_hom_comp_eq_mk (S.subobject.arrow ≫ e.hom)
  right_inv T := by
    apply MSubobject.ext
    dsimp [MSubobject.arrow]
    refine (Subobject.mk_eq_mk_of_comm ((Subobject.mk (T.subobject.arrow ≫ e.inv)).arrow ≫ e.hom)
      T.subobject.arrow (Subobject.underlyingIso (T.subobject.arrow ≫ e.inv)) ?_).trans
      (Subobject.mk_arrow _)
    rw [← e.symm_inv, Iso.eq_comp_inv, e.symm_hom, Category.assoc]
    exact Subobject.underlyingIso_hom_comp_eq_mk (T.subobject.arrow ≫ e.inv)

/-- An object `X : C` is *`M`-finite* if `MSubobject M X` is finite. -/
def IsMFinite (M : MorphismProperty C) (X : C) : Prop :=
  Finite (MSubobject M X)

/-- Definitional unfolding of `IsMFinite`. -/
theorem isMFinite_def (M : MorphismProperty C) (X : C) :
    M.IsMFinite X = Finite (MSubobject M X) := by
  rfl

/-- Logical equivalence unfolding `IsMFinite`. -/
@[simp, grind =]
theorem isMFinite_iff (M : MorphismProperty C) (X : C) :
    M.IsMFinite X ↔ Finite (MSubobject M X) := by
  rfl

/-- `(C, M)` is *finitary* if every object of `C` has only finitely many `M`-subobjects. -/
class IsFinitary (M : MorphismProperty C) : Prop where
  /-- Every object of `C` is `M`-finite. -/
  isMFinite : ∀ X : C, M.IsMFinite X

/-- `IsMFinite` is preserved along isomorphisms when `M` respects isomorphisms. -/
theorem IsMFinite.of_iso {M : MorphismProperty C} [M.RespectsIso] {X Y : C} (e : X ≅ Y)
    (hX : M.IsMFinite X) : M.IsMFinite Y :=
  @Finite.of_equiv _ _ hX (MSubobject.equivOfIso M e)

/-- Isomorphic objects have equivalent `IsMFinite` predicates. -/
theorem IsMFinite.iff_of_iso {M : MorphismProperty C} [M.RespectsIso] {X Y : C} (e : X ≅ Y) :
    M.IsMFinite X ↔ M.IsMFinite Y :=
  ⟨IsMFinite.of_iso e, IsMFinite.of_iso e.symm⟩

/-- The object property `IsMFinite M` is closed under isomorphisms when `M` respects
isomorphisms. -/
instance instIsClosedUnderIsomorphismsIsMFinite {M : MorphismProperty C} [M.RespectsIso] :
    ObjectProperty.IsClosedUnderIsomorphisms (IsMFinite M) where
  of_iso e hX := IsMFinite.of_iso e hX

/-- Every `M`-initial object in an HLR class has at most one `M`-subobject. -/
theorem IsMInitial.subsingleton_mSubobject {M : MorphismProperty C} [IsHLRClass M] {I : C}
    (hI : M.IsMInitial I) : Subsingleton (MSubobject M I) :=
  ⟨fun S T => by
    apply MSubobject.ext
    have := hI.isIso_of_mem S.arrow_mem
    have := hI.isIso_of_mem T.arrow_mem
    have hS : S.subobject = Subobject.mk (𝟙 I) :=
      Subobject.eq_mk_of_comm (𝟙 I) (asIso S.arrow) (Category.comp_id _)
    have hT : T.subobject = Subobject.mk (𝟙 I) :=
      Subobject.eq_mk_of_comm (𝟙 I) (asIso T.arrow) (Category.comp_id _)
    exact hS.trans hT.symm⟩

/-- Every `M`-initial object in an HLR class is `M`-finite. -/
theorem IsMInitial.isMFinite {M : MorphismProperty C} [IsHLRClass M] {I : C}
    (hI : M.IsMInitial I) : M.IsMFinite I :=
  have := hI.subsingleton_mSubobject
  Finite.of_subsingleton

/-- `mInitial M` is `M`-finite in any HLR class with `[HasMInitial M]`. -/
theorem mInitial_isMFinite (M : MorphismProperty C) [IsHLRClass M] [HasMInitial M] :
    M.IsMFinite (mInitial M) :=
  (mInitial_isMInitial M).isMFinite

/-- **Closure of `IsMFinite` under `M`-subobjects**: if `f : X ⟶ Y` belongs to an HLR class `M`
and `Y` is `M`-finite, then `X` is `M`-finite. -/
theorem IsMFinite.of_mem {M : MorphismProperty C} [IsHLRClass M] {X Y : C} {f : X ⟶ Y}
    (hf : M f) (hY : M.IsMFinite Y) : M.IsMFinite X := by
  have : Mono f := M.mono_of hf
  have : Finite (MSubobject M Y) := hY
  let φ : MSubobject M X → MSubobject M Y := fun S =>
    MSubobject.ofMem (S.arrow ≫ f) (M.comp_mem _ _ S.arrow_mem hf)
  refine Finite.of_injective φ fun S T hST => ?_
  have hmk : Subobject.mk (S.arrow ≫ f) = Subobject.mk (T.arrow ≫ f) :=
    congrArg MSubobject.subobject hST
  let e := Subobject.isoOfMkEqMk (S.arrow ≫ f) (T.arrow ≫ f) hmk
  have he : e.hom ≫ T.arrow = S.arrow := by
    rw [← cancel_mono f, Category.assoc]
    exact Subobject.ofMkLEMk_comp hmk.le
  exact MSubobject.ext (Subobject.eq_of_comm e he)

/-- **Closure of `IsMFinite` under pullbacks along `M`**: if `IsPullback fst snd f g` with `M f`
and `Y` is `M`-finite, then `P` is `M`-finite. -/
theorem IsMFinite.of_isPullback {M : MorphismProperty C} [IsHLRClass M]
    {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hpb : IsPullback fst snd f g) (hf : M f) (hY : M.IsMFinite Y) : M.IsMFinite P :=
  IsMFinite.of_mem (M.of_isPullback hpb hf) hY

/-- Symmetric pullback closure of `IsMFinite` when the right cospan leg belongs to `M`. -/
theorem IsMFinite.of_isPullback_right {M : MorphismProperty C} [IsHLRClass M]
    {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hpb : IsPullback fst snd f g) (hg : M g) (hX : M.IsMFinite X) : M.IsMFinite P :=
  IsMFinite.of_isPullback hpb.flip hg hX

/-- Auxiliary order-reflection step for `IsMFinite.of_isPushout`: in a `VerticalWeakAdhesiveHLR`
category, the order on `MSubobject M Z` is reflected by pulling back along the cospan legs of a
pushout `IsPushout f g h i` along `f ∈ M`. -/
private theorem subobject_le_of_pullback_le {M : MorphismProperty C} [VerticalWeakAdhesiveHLR M]
    {W X Y Z : C} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    (hpo : IsPushout f g h i) (hf : M f) (S T : MSubobject M Z)
    [HasPullback h S.arrow] [HasPullback i S.arrow]
    [HasPullback h T.arrow] [HasPullback i T.arrow]
    (h_mono_XS : Mono (pullback.fst h S.arrow)) (h_mono_YS : Mono (pullback.fst i S.arrow))
    (h_mono_XT : Mono (pullback.fst h T.arrow)) (h_mono_YT : Mono (pullback.fst i T.arrow))
    (hx : Subobject.mk (pullback.fst h S.arrow) ≤ Subobject.mk (pullback.fst h T.arrow))
    (hy : Subobject.mk (pullback.fst i S.arrow) ≤ Subobject.mk (pullback.fst i T.arrow)) :
    S.subobject ≤ T.subobject := by
  let xS := pullback.fst h S.arrow
  let h'S := pullback.snd h S.arrow
  let yS := pullback.fst i S.arrow
  let i'S := pullback.snd i S.arrow
  let xT := pullback.fst h T.arrow
  let h'T := pullback.snd h T.arrow
  let yT := pullback.fst i T.arrow
  let i'T := pullback.snd i T.arrow
  let uX := Subobject.ofMkLEMk xS xT hx
  let uY := Subobject.ofMkLEMk yS yT hy
  have huX : uX ≫ xT = xS := Subobject.ofMkLEMk_comp hx
  have huY : uY ≫ yT = yS := Subobject.ofMkLEMk_comp hy
  have : HasPullback xS f := VerticalWeakAdhesiveHLR.hasPullback_of_mem_right xS f hf
  have hvk : hpo.IsVerticalVanKampen M := VerticalWeakAdhesiveHLR.vertical_van_kampen hf hpo
  obtain ⟨W', f', g', αW, pb_f, pb_g, hpo_S⟩ :=
    hvk.exists_cube_filling S.arrow_mem
      (IsPullback.of_hasPullback h S.arrow).flip
      (IsPullback.of_hasPullback i S.arrow).flip
  have h_comm : f' ≫ uX ≫ h'T = g' ≫ uY ≫ i'T := by
    rw [← cancel_mono T.arrow]
    calc
      (f' ≫ uX ≫ h'T) ≫ T.arrow
          = f' ≫ uX ≫ (h'T ≫ T.arrow) := by simp [Category.assoc]
      _ = f' ≫ (uX ≫ xT) ≫ h := by
        rw [← (pullback.condition (f := h) (g := T.arrow)), Category.assoc]
      _ = (f' ≫ xS) ≫ h := by rw [huX, Category.assoc]
      _ = αW ≫ f ≫ h := by rw [pb_f.w, Category.assoc]
      _ = (αW ≫ g) ≫ i := by rw [hpo.w, Category.assoc]
      _ = (g' ≫ yS) ≫ i := by rw [← pb_g.w]
      _ = g' ≫ (uY ≫ yT) ≫ i := by rw [← huY, Category.assoc]
      _ = g' ≫ uY ≫ (i'T ≫ T.arrow) := by
        rw [Category.assoc, (pullback.condition (f := i) (g := T.arrow))]
      _ = (g' ≫ uY ≫ i'T) ≫ T.arrow := by simp [Category.assoc]
  let φ : (S.subobject : C) ⟶ (T.subobject : C) := hpo_S.desc (uX ≫ h'T) (uY ≫ i'T) h_comm
  refine Subobject.le_of_comm φ ?_
  apply hpo_S.hom_ext
  · rw [← Category.assoc, hpo_S.inl_desc, Category.assoc]
    change uX ≫ (h'T ≫ T.arrow) = h'S ≫ S.arrow
    rw [← (pullback.condition (f := h) (g := T.arrow)), ← Category.assoc, huX,
      (pullback.condition (f := h) (g := S.arrow))]
  · rw [← Category.assoc, hpo_S.inr_desc, Category.assoc]
    change uY ≫ (i'T ≫ T.arrow) = i'S ≫ S.arrow
    rw [← (pullback.condition (f := i) (g := T.arrow)), ← Category.assoc, huY,
      (pullback.condition (f := i) (g := S.arrow))]

/-- **Closure of `IsMFinite` under pushouts along `M`**: in a `VerticalWeakAdhesiveHLR`
(`MAdhesive`) category, if `IsPushout f g h i` with `M f` and both `X` and `Y` are `M`-finite,
then `Z` is `M`-finite. -/
theorem IsMFinite.of_isPushout {M : MorphismProperty C} [VerticalWeakAdhesiveHLR M]
    {W X Y Z : C} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    (hpo : IsPushout f g h i) (hf : M f) (hX : M.IsMFinite X) (hY : M.IsMFinite Y) :
    M.IsMFinite Z := by
  have : Finite (MSubobject M X) := hX
  have : Finite (MSubobject M Y) := hY
  have hp_h : ∀ S : MSubobject M Z, HasPullback h S.arrow :=
    fun S => VerticalWeakAdhesiveHLR.hasPullback_of_mem_right h S.arrow S.arrow_mem
  have hp_i : ∀ S : MSubobject M Z, HasPullback i S.arrow :=
    fun S => VerticalWeakAdhesiveHLR.hasPullback_of_mem_right i S.arrow S.arrow_mem
  let ψ : MSubobject M Z → MSubobject M X × MSubobject M Y := fun S =>
    let := hp_h S
    let := hp_i S
    have hxS : M (pullback.fst h S.arrow) := M.pullback_fst h S.arrow S.arrow_mem
    have hyS : M (pullback.fst i S.arrow) := M.pullback_fst i S.arrow S.arrow_mem
    have := M.mono_of hxS
    have := M.mono_of hyS
    (MSubobject.ofMem (pullback.fst h S.arrow) hxS,
      MSubobject.ofMem (pullback.fst i S.arrow) hyS)
  refine Finite.of_injective ψ fun S T hST => ?_
  let := hp_h S
  let := hp_i S
  let := hp_h T
  let := hp_i T
  have hxS := M.mono_of (M.pullback_fst h S.arrow S.arrow_mem)
  have hyS := M.mono_of (M.pullback_fst i S.arrow S.arrow_mem)
  have hxT := M.mono_of (M.pullback_fst h T.arrow T.arrow_mem)
  have hyT := M.mono_of (M.pullback_fst i T.arrow T.arrow_mem)
  have h1 : Subobject.mk (pullback.fst h S.arrow) = Subobject.mk (pullback.fst h T.arrow) :=
    congrArg (fun p => p.1.subobject) hST
  have h2 : Subobject.mk (pullback.fst i S.arrow) = Subobject.mk (pullback.fst i T.arrow) :=
    congrArg (fun p => p.2.subobject) hST
  exact MSubobject.ext (le_antisymm
    (subobject_le_of_pullback_le hpo hf S T hxS hyS hxT hyT h1.le h2.le)
    (subobject_le_of_pullback_le hpo hf T S hxT hyT hxS hyS h1.ge h2.ge))

/-- Symmetric pushout closure of `IsMFinite` when the right span leg belongs to `M`. -/
theorem IsMFinite.of_isPushout_right {M : MorphismProperty C} [VerticalWeakAdhesiveHLR M]
    {W X Y Z : C} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    (hpo : IsPushout f g h i) (hg : M g) (hX : M.IsMFinite X) (hY : M.IsMFinite Y) :
    M.IsMFinite Z :=
  IsMFinite.of_isPushout hpo.flip hg hY hX

/-- Binary coproducts preserve `IsMFinite` in any `VerticalWeakAdhesiveHLR` category with
`[HasMInitial M]`. -/
theorem IsMFinite.coprod {M : MorphismProperty C} [VerticalWeakAdhesiveHLR M] [HasMInitial M]
    {A B : C} [HasBinaryCoproduct A B] (hA : M.IsMFinite A) (hB : M.IsMFinite B) :
    M.IsMFinite (A ⨿ B) :=
  IsMFinite.of_isPushout
    (isPushout_of_isColimit_binaryCofan (c := BinaryCofan.mk coprod.inl coprod.inr)
      (mInitialIsInitial M) (coprodIsCoprod A B))
    (mInitialTo_mem M A) hA hB

end MSubobjectsAndFiniteness

section FinitaryRestriction

variable {C : Type u} [Category.{v} C]

/-- The full subcategory of `C` spanned by the `M`-finite objects. -/
abbrev FinitaryRestriction (M : MorphismProperty C) : Type u :=
  ObjectProperty.FullSubcategory (IsMFinite M)

/-- The restricted morphism property on `FinitaryRestriction M`, consisting of morphisms whose
underlying morphism in `C` belongs to `M`. -/
def finitaryMorphismProperty (M : MorphismProperty C) :
    MorphismProperty (FinitaryRestriction M) :=
  M.inverseImage (ObjectProperty.ι (IsMFinite M))

/-- Definitional unfolding of `finitaryMorphismProperty`. -/
theorem finitaryMorphismProperty_def (M : MorphismProperty C) :
    finitaryMorphismProperty M = M.inverseImage (ObjectProperty.ι (IsMFinite M)) := by
  rfl

/-- Membership in `finitaryMorphismProperty M` reduces to membership of the underlying morphism in
`M`. -/
@[simp, grind =]
theorem finitaryMorphismProperty_iff (M : MorphismProperty C)
    {X Y : FinitaryRestriction M} (f : X ⟶ Y) :
    finitaryMorphismProperty M f ↔ M f.hom := by
  rfl

private theorem finitaryMorphismProperty_isMultiplicative (M : MorphismProperty C)
    [M.IsMultiplicative] : (finitaryMorphismProperty M).IsMultiplicative where
  id_mem X := M.id_mem X.obj
  comp_mem f g hf hg := M.comp_mem f.hom g.hom hf hg

private theorem finitaryMorphismProperty_respectsIso (M : MorphismProperty C) [IsHLRClass M] :
    (finitaryMorphismProperty M).RespectsIso :=
  have := finitaryMorphismProperty_isMultiplicative M
  respectsIso_of_isStableUnderComposition fun _ _ f hf => by
    rw [isomorphisms.iff] at hf
    exact M.of_isIso f.hom

private theorem mono_of_finitary {M : MorphismProperty C} [IsHLRClass M]
    {X Y : FinitaryRestriction M} {f : X ⟶ Y} (hf : finitaryMorphismProperty M f) : Mono f :=
  have : Mono ((ObjectProperty.ι (IsMFinite M)).map f) := M.mono_of hf
  (ObjectProperty.ι (IsMFinite M)).mono_of_mono_map this

/-- Canonical bijection between `(finitaryMorphismProperty M)`-subobjects of `X` in
`FinitaryRestriction M` and `M`-subobjects of `X.obj` in `C`. -/
noncomputable def mSubobjectFinitaryEquiv (M : MorphismProperty C) [IsHLRClass M]
    (X : FinitaryRestriction M) :
    MSubobject (finitaryMorphismProperty M) X ≃ MSubobject M X.obj :=
  let := finitaryMorphismProperty_respectsIso M
  { toFun := fun S =>
      have : Mono S.arrow.hom := M.mono_of S.arrow_mem
      MSubobject.ofMem S.arrow.hom S.arrow_mem
    invFun := fun T =>
      let Y : FinitaryRestriction M := ⟨(T.subobject : C), IsMFinite.of_mem T.arrow_mem X.property⟩
      let fT : Y ⟶ X := ObjectProperty.homMk T.arrow
      have : Mono fT := mono_of_finitary T.arrow_mem
      MSubobject.ofMem fT T.arrow_mem
    left_inv := fun S => by
      have : Mono S.arrow.hom := M.mono_of S.arrow_mem
      let T := MSubobject.ofMem S.arrow.hom S.arrow_mem
      let Y : FinitaryRestriction M := ⟨(T.subobject : C), IsMFinite.of_mem T.arrow_mem X.property⟩
      let fT : Y ⟶ X := ObjectProperty.homMk T.arrow
      have : Mono fT := mono_of_finitary T.arrow_mem
      apply MSubobject.ext
      dsimp only [MSubobject.subobject_ofMem]
      let eC : (Subobject.mk S.arrow.hom : C) ≅ (S.subobject : FinitaryRestriction M).obj :=
        Subobject.underlyingIso S.arrow.hom
      let eD : Y ≅ (S.subobject : FinitaryRestriction M) :=
        ObjectProperty.isoMk (IsMFinite M) eC
      refine Subobject.mk_eq_of_comm fT eD ?_
      ext
      exact Subobject.underlyingIso_hom_comp_eq_mk S.arrow.hom
    right_inv := fun T => by
      let Y : FinitaryRestriction M := ⟨(T.subobject : C), IsMFinite.of_mem T.arrow_mem X.property⟩
      let fT : Y ⟶ X := ObjectProperty.homMk T.arrow
      have : Mono fT := mono_of_finitary T.arrow_mem
      let S₀ := MSubobject.ofMem (M := finitaryMorphismProperty M) fT T.arrow_mem
      have : Mono S₀.arrow.hom := M.mono_of S₀.arrow_mem
      apply MSubobject.ext
      dsimp only [MSubobject.subobject_ofMem]
      let eD : (Subobject.mk fT : FinitaryRestriction M) ≅ Y := Subobject.underlyingIso fT
      refine (Subobject.mk_eq_mk_of_comm S₀.arrow.hom T.arrow
        ((ObjectProperty.ι (IsMFinite M)).mapIso eD) ?_).trans (Subobject.mk_arrow T.subobject)
      exact (ObjectProperty.ι (IsMFinite M)).congr_map
        (Subobject.underlyingIso_hom_comp_eq_mk fT) }

/-- **Finitariness of `FinitaryRestriction M`**: for any HLR class `M`, the restricted category
`(FinitaryRestriction M, finitaryMorphismProperty M)` is finitary. -/
instance instIsFinitaryFinitaryMorphismProperty {M : MorphismProperty C} [IsHLRClass M] :
    IsFinitary (finitaryMorphismProperty M) where
  isMFinite X := by
    rw [isMFinite_iff]
    exact @Finite.of_equiv _ _ X.property (mSubobjectFinitaryEquiv M X).symm

/-- Lift a pullback square in `C` whose apex is `M`-finite to a pullback square in
`FinitaryRestriction M`. -/
private theorem isPullback_finitary_of_isPullback {M : MorphismProperty C}
    {P X Y Z : FinitaryRestriction M} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hpb : IsPullback fst.hom snd.hom f.hom g.hom) :
    IsPullback fst snd f g where
  w := ObjectProperty.hom_ext _ hpb.w
  isLimit' :=
    ⟨PullbackCone.IsLimit.mk _
      (fun s => ObjectProperty.homMk
        (hpb.lift s.fst.hom s.snd.hom (congrArg InducedCategory.Hom.hom s.condition)))
      (fun _ => ObjectProperty.hom_ext _ (hpb.lift_fst _ _ _))
      (fun _ => ObjectProperty.hom_ext _ (hpb.lift_snd _ _ _))
      (fun _ _ h₁ h₂ => ObjectProperty.hom_ext _ <|
        hpb.hom_ext
          ((congrArg InducedCategory.Hom.hom h₁).trans (hpb.lift_fst _ _ _).symm)
          ((congrArg InducedCategory.Hom.hom h₂).trans (hpb.lift_snd _ _ _).symm))⟩

/-- Lift a pushout square in `C` whose nadir is `M`-finite to a pushout square in
`FinitaryRestriction M`. -/
private theorem isPushout_finitary_of_isPushout {M : MorphismProperty C}
    {W X Y Z : FinitaryRestriction M} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    (hpo : IsPushout f.hom g.hom h.hom i.hom) :
    IsPushout f g h i where
  w := ObjectProperty.hom_ext _ hpo.w
  isColimit' :=
    ⟨PushoutCocone.IsColimit.mk _
      (fun s => ObjectProperty.homMk
        (hpo.desc s.inl.hom s.inr.hom (congrArg InducedCategory.Hom.hom s.condition)))
      (fun _ => ObjectProperty.hom_ext _ (hpo.inl_desc _ _ _))
      (fun _ => ObjectProperty.hom_ext _ (hpo.inr_desc _ _ _))
      (fun _ _ h₁ h₂ => ObjectProperty.hom_ext _ <|
        hpo.hom_ext
          ((congrArg InducedCategory.Hom.hom h₁).trans (hpo.inl_desc _ _ _).symm)
          ((congrArg InducedCategory.Hom.hom h₂).trans (hpo.inr_desc _ _ _).symm))⟩

/-- If `f` and `g` admit a pullback in `C` whose apex is `M`-finite, then any pullback square of
`f` and `g` in `FinitaryRestriction M` projects to a pullback square in `C`. -/
private theorem isPullback_hom_of_exists_isMFinite_pullback {M : MorphismProperty C}
    {P X Y Z : FinitaryRestriction M} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (hpb : IsPullback fst snd f g)
    {Q₀ : C} {p₁ : Q₀ ⟶ X.obj} {p₂ : Q₀ ⟶ Y.obj}
    (hq : IsPullback p₁ p₂ f.hom g.hom) (hQ₀ : M.IsMFinite Q₀) :
    IsPullback fst.hom snd.hom f.hom g.hom := by
  let Q : FinitaryRestriction M := ⟨Q₀, hQ₀⟩
  have hpbQ : IsPullback (ObjectProperty.homMk p₁ : Q ⟶ X) (ObjectProperty.homMk p₂ : Q ⟶ Y) f g :=
    isPullback_finitary_of_isPullback hq
  let e : P ≅ Q := IsLimit.conePointUniqueUpToIso hpb.isLimit hpbQ.isLimit
  have he₁ : e.hom.hom ≫ p₁ = fst.hom :=
    congrArg InducedCategory.Hom.hom
      (hpb.isLimit.conePointUniqueUpToIso_hom_comp hpbQ.isLimit WalkingCospan.left)
  have he₂ : e.hom.hom ≫ p₂ = snd.hom :=
    congrArg InducedCategory.Hom.hom
      (hpb.isLimit.conePointUniqueUpToIso_hom_comp hpbQ.isLimit WalkingCospan.right)
  exact hq.of_iso ((ObjectProperty.ι (IsMFinite M)).mapIso e).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [← he₁]) (by simp [← he₂]) (by simp) (by simp)

/-- If `f` and `g` admit a pushout in `C` whose nadir is `M`-finite, then any pushout square of
`f` and `g` in `FinitaryRestriction M` projects to a pushout square in `C`. -/
private theorem isPushout_hom_of_exists_isMFinite_pushout {M : MorphismProperty C}
    {W X Y Z : FinitaryRestriction M} {f : W ⟶ X} {g : W ⟶ Y}
    {h : X ⟶ Z} {i : Y ⟶ Z} (hpo : IsPushout f g h i)
    {R₀ : C} {q₁ : X.obj ⟶ R₀} {q₂ : Y.obj ⟶ R₀}
    (hr : IsPushout f.hom g.hom q₁ q₂) (hR₀ : M.IsMFinite R₀) :
    IsPushout f.hom g.hom h.hom i.hom := by
  let R : FinitaryRestriction M := ⟨R₀, hR₀⟩
  have hpoR : IsPushout f g (ObjectProperty.homMk q₁ : X ⟶ R) (ObjectProperty.homMk q₂ : Y ⟶ R) :=
    isPushout_finitary_of_isPushout hr
  let e : R ≅ Z := IsColimit.coconePointUniqueUpToIso hpoR.isColimit hpo.isColimit
  have he₁ : q₁ ≫ e.hom.hom = h.hom :=
    congrArg InducedCategory.Hom.hom
      (hpoR.isColimit.comp_coconePointUniqueUpToIso_hom hpo.isColimit WalkingSpan.left)
  have he₂ : q₂ ≫ e.hom.hom = i.hom :=
    congrArg InducedCategory.Hom.hom
      (hpoR.isColimit.comp_coconePointUniqueUpToIso_hom hpo.isColimit WalkingSpan.right)
  exact hr.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((ObjectProperty.ι (IsMFinite M)).mapIso e)
    (by simp) (by simp) (by simpa using he₁) (by simpa using he₂)

private theorem isPullback_hom_of_mem_left {M : MorphismProperty C} [VerticalWeakAdhesiveHLR M]
    {P X Y Z : FinitaryRestriction M} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hpb : IsPullback fst snd f g) (hf : M f.hom) :
    IsPullback fst.hom snd.hom f.hom g.hom := by
  have : HasPullback f.hom g.hom := VerticalWeakAdhesiveHLR.hasPullback_of_mem_left _ _ hf
  have hq := IsPullback.of_hasPullback f.hom g.hom
  exact isPullback_hom_of_exists_isMFinite_pullback hpb hq
    (IsMFinite.of_isPullback hq hf Y.property)

private theorem isPullback_hom_of_mem_right {M : MorphismProperty C} [VerticalWeakAdhesiveHLR M]
    {P X Y Z : FinitaryRestriction M} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hpb : IsPullback fst snd f g) (hg : M g.hom) :
    IsPullback fst.hom snd.hom f.hom g.hom :=
  (isPullback_hom_of_mem_left hpb.flip hg).flip

private theorem isPushout_hom_of_mem_left {M : MorphismProperty C} [VerticalWeakAdhesiveHLR M]
    {W X Y Z : FinitaryRestriction M} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    (hpo : IsPushout f g h i) (hf : M f.hom) :
    IsPushout f.hom g.hom h.hom i.hom := by
  have : HasPushout f.hom g.hom := VerticalWeakAdhesiveHLR.hasPushout_of_mem_left _ _ hf
  have hr := IsPushout.of_hasPushout f.hom g.hom
  exact isPushout_hom_of_exists_isMFinite_pushout hpo hr
    (IsMFinite.of_isPushout hr hf X.property Y.property)

private theorem isPushout_hom_of_mem_right {M : MorphismProperty C} [VerticalWeakAdhesiveHLR M]
    {W X Y Z : FinitaryRestriction M} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    (hpo : IsPushout f g h i) (hg : M g.hom) :
    IsPushout f.hom g.hom h.hom i.hom :=
  (isPushout_hom_of_mem_left hpo.flip hg).flip

private theorem hasPullback_finitary_of_mem_left {M : MorphismProperty C}
    [VerticalWeakAdhesiveHLR M] {X Y S : FinitaryRestriction M} (f : X ⟶ S) (g : Y ⟶ S)
    (hf : finitaryMorphismProperty M f) : HasPullback f g := by
  have : HasPullback f.hom g.hom := VerticalWeakAdhesiveHLR.hasPullback_of_mem_left _ _ hf
  have hq := IsPullback.of_hasPullback f.hom g.hom
  let Q : FinitaryRestriction M :=
    ⟨pullback f.hom g.hom, IsMFinite.of_isPullback hq hf Y.property⟩
  exact (isPullback_finitary_of_isPullback
    (P := Q) (fst := ObjectProperty.homMk (pullback.fst f.hom g.hom))
    (snd := ObjectProperty.homMk (pullback.snd f.hom g.hom)) hq).hasPullback

private theorem hasPushout_finitary_of_mem_left {M : MorphismProperty C}
    [VerticalWeakAdhesiveHLR M] {X Y S : FinitaryRestriction M} (f : S ⟶ X) (g : S ⟶ Y)
    (hf : finitaryMorphismProperty M f) : HasPushout f g := by
  have : HasPushout f.hom g.hom := VerticalWeakAdhesiveHLR.hasPushout_of_mem_left _ _ hf
  have hr := IsPushout.of_hasPushout f.hom g.hom
  let R : FinitaryRestriction M :=
    ⟨pushout f.hom g.hom, IsMFinite.of_isPushout hr hf X.property Y.property⟩
  exact (isPushout_finitary_of_isPushout
    (Z := R) (h := ObjectProperty.homMk (pushout.inl f.hom g.hom))
    (i := ObjectProperty.homMk (pushout.inr f.hom g.hom)) hr).hasPushout

/-- **Finitary Restriction (`IsHLRClass`)**: in a `VerticalWeakAdhesiveHLR` (`MAdhesive`) category,
`finitaryMorphismProperty M` is an HLR morphism class on `FinitaryRestriction M`. -/
instance instIsHLRClassFinitary {M : MorphismProperty C} [VerticalWeakAdhesiveHLR M] :
    IsHLRClass (finitaryMorphismProperty M) where
  id_mem X := M.id_mem X.obj
  comp_mem f g hf hg := M.comp_mem f.hom g.hom hf hg
  toIsStableUnderBaseChange :=
    ⟨fun sq hg => M.of_isPullback (isPullback_hom_of_mem_left sq hg) hg⟩
  toIsStableUnderCobaseChange :=
    ⟨fun sq hf => M.of_isPushout (isPushout_hom_of_mem_right sq hf) hf⟩
  le_monomorphisms _ _ f hf := by
    rw [monomorphisms.iff]
    exact mono_of_finitary (f := f) hf
  isomorphisms_le _ _ f hf := by
    rw [isomorphisms.iff] at hf
    exact M.of_isIso f.hom

/-- **Braatz et al.'s Finitary Restriction Theorem (`MAdhesive` / `VerticalWeakAdhesiveHLR`)**: if
`(C, M)` is `VerticalWeakAdhesiveHLR` (`MAdhesive`), then
`(FinitaryRestriction M, finitaryMorphismProperty M)` is a finitary `VerticalWeakAdhesiveHLR`
(`MAdhesive`) category. -/
instance instVerticalWeakAdhesiveHLRFinitary {M : MorphismProperty C}
    [VerticalWeakAdhesiveHLR M] :
    VerticalWeakAdhesiveHLR (finitaryMorphismProperty M) where
  hasPullback_of_mem_left := hasPullback_finitary_of_mem_left
  hasPushout_of_mem_left := hasPushout_finitary_of_mem_left
  vertical_van_kampen {_ _ _ _ f g h i} hf H := by
    have HC : IsPushout f.hom g.hom h.hom i.hom := isPushout_hom_of_mem_left H hf
    have hvk := (IsPushout.isVerticalVanKampen_iff M HC).mp
      (VerticalWeakAdhesiveHLR.vertical_van_kampen (M := M) hf HC)
    rw [IsPushout.isVerticalVanKampen_iff]
    intro W' X' Y' Z' f' g' h' i' αW αX αY αZ hαW hαX hαY hαZ pb_f pb_g sq_h sq_i sq_top
    have pb_f_C := isPullback_hom_of_mem_left pb_f hαX
    have pb_g_C := isPullback_hom_of_mem_left pb_g hαY
    have hf' : M f'.hom := M.of_isPullback pb_f_C.flip hf
    have h_iff := hvk f'.hom g'.hom h'.hom i'.hom αW.hom αX.hom αY.hom αZ.hom
      hαW hαX hαY hαZ pb_f_C pb_g_C
      ⟨congrArg InducedCategory.Hom.hom sq_h.w⟩
      ⟨congrArg InducedCategory.Hom.hom sq_i.w⟩
      ⟨congrArg InducedCategory.Hom.hom sq_top.w⟩
    constructor
    · intro hpo_top
      obtain ⟨hh_C, hi_C⟩ := h_iff.mp (isPushout_hom_of_mem_left hpo_top hf')
      exact ⟨isPullback_finitary_of_isPullback hh_C, isPullback_finitary_of_isPullback hi_C⟩
    · rintro ⟨hh_D, hi_D⟩
      exact isPushout_finitary_of_isPushout
        (h_iff.mpr ⟨isPullback_hom_of_mem_left hh_D hαZ, isPullback_hom_of_mem_left hi_D hαZ⟩)

/-- **Finitary Restriction (`HorizontalWeakAdhesiveHLR`)**: if `(C, M)` is `WeakAdhesiveHLR`, then
`(FinitaryRestriction M, finitaryMorphismProperty M)` is `HorizontalWeakAdhesiveHLR`. -/
instance instHorizontalWeakAdhesiveHLRFinitary {M : MorphismProperty C} [WeakAdhesiveHLR M] :
    HorizontalWeakAdhesiveHLR (finitaryMorphismProperty M) where
  hasPullback_of_mem_left := hasPullback_finitary_of_mem_left
  hasPushout_of_mem_left := hasPushout_finitary_of_mem_left
  horizontal_van_kampen {_ _ _ _ f g h i} hf H := by
    have HC : IsPushout f.hom g.hom h.hom i.hom := isPushout_hom_of_mem_left H hf
    have hvk := (IsPushout.isHorizontalVanKampen_iff M HC).mp
      (HorizontalWeakAdhesiveHLR.horizontal_van_kampen (M := M) hf HC)
    rw [IsPushout.isHorizontalVanKampen_iff]
    intro W' X' Y' Z' f' g' h' i' αW αX αY αZ hf_m hg_m hh_m hi_m hf'_m hg'_m hh'_m hi'_m
      pb_f pb_g sq_h sq_i sq_top
    have pb_f_C := isPullback_hom_of_mem_right pb_f hf_m
    have pb_g_C := isPullback_hom_of_mem_right pb_g hg_m
    have h_iff := hvk f'.hom g'.hom h'.hom i'.hom αW.hom αX.hom αY.hom αZ.hom
      hf_m hg_m hh_m hi_m hf'_m hg'_m hh'_m hi'_m pb_f_C pb_g_C
      ⟨congrArg InducedCategory.Hom.hom sq_h.w⟩
      ⟨congrArg InducedCategory.Hom.hom sq_i.w⟩
      ⟨congrArg InducedCategory.Hom.hom sq_top.w⟩
    constructor
    · intro hpo_top
      obtain ⟨hh_C, hi_C⟩ := h_iff.mp (isPushout_hom_of_mem_left hpo_top hf'_m)
      exact ⟨isPullback_finitary_of_isPullback hh_C, isPullback_finitary_of_isPullback hi_C⟩
    · rintro ⟨hh_D, hi_D⟩
      exact isPushout_finitary_of_isPushout
        (h_iff.mpr ⟨isPullback_hom_of_mem_right hh_D hh_m,
          isPullback_hom_of_mem_right hi_D hi_m⟩)

/-- **Finitary Restriction (`WeakAdhesiveHLR`)**: if `(C, M)` is `WeakAdhesiveHLR`, then
`(FinitaryRestriction M, finitaryMorphismProperty M)` is a finitary `WeakAdhesiveHLR` category. -/
instance instWeakAdhesiveHLRFinitary {M : MorphismProperty C} [WeakAdhesiveHLR M] :
    WeakAdhesiveHLR (finitaryMorphismProperty M) where

/-- **Finitary Restriction (`AdhesiveHLR`)**: if `(C, M)` is `AdhesiveHLR`, `C` has pullbacks, and
`IsMFinite M` is closed under pullbacks (`WalkingCospan`-shaped limits), then
`(FinitaryRestriction M, finitaryMorphismProperty M)` is a finitary `AdhesiveHLR` category. -/
theorem adhesiveHLR_finitary (M : MorphismProperty C) [AdhesiveHLR M] [HasPullbacks C]
    (hclosed : ObjectProperty.IsClosedUnderLimitsOfShape (IsMFinite M) WalkingCospan) :
    AdhesiveHLR (finitaryMorphismProperty M) where
  hasPullback_of_mem_left := hasPullback_finitary_of_mem_left
  hasPushout_of_mem_left := hasPushout_finitary_of_mem_left
  van_kampen {_ _ _ _ f g h i} hf H := by
    have := hclosed
    have HC : IsPushout f.hom g.hom h.hom i.hom := isPushout_hom_of_mem_left H hf
    have hvk := AdhesiveHLR.van_kampen (M := M) hf HC
    have pb_hom : ∀ {A B X₀ Y₀ : FinitaryRestriction M} {p₁ : A ⟶ X₀} {p₂ : A ⟶ Y₀}
        {q₁ : X₀ ⟶ B} {q₂ : Y₀ ⟶ B}, IsPullback p₁ p₂ q₁ q₂ →
        IsPullback p₁.hom p₂.hom q₁.hom q₂.hom := fun {A B X₀ Y₀ p₁ p₂ q₁ q₂} hpb => by
      have h_prop : M.IsMFinite (limit (cospan q₁.hom q₂.hom)) :=
        ObjectProperty.prop_limit (IsMFinite M) (cospan q₁.hom q₂.hom)
          (by rintro (_ | _ | _) <;> [exact B.property; exact X₀.property; exact Y₀.property])
      exact isPullback_hom_of_exists_isMFinite_pullback hpb
        (IsPullback.of_hasPullback q₁.hom q₂.hom) h_prop
    intro W' X' Y' Z' f' g' h' i' αW αX αY αZ pb_f pb_g sq_h sq_i sq_top
    have pb_f_C := pb_hom pb_f
    have pb_g_C := pb_hom pb_g
    have hf' : M f'.hom := M.of_isPullback pb_f_C.flip hf
    have h_iff := hvk f'.hom g'.hom h'.hom i'.hom αW.hom αX.hom αY.hom αZ.hom
      pb_f_C pb_g_C
      ⟨congrArg InducedCategory.Hom.hom sq_h.w⟩
      ⟨congrArg InducedCategory.Hom.hom sq_i.w⟩
      ⟨congrArg InducedCategory.Hom.hom sq_top.w⟩
    constructor
    · intro hpo_top
      obtain ⟨hh_C, hi_C⟩ := h_iff.mp (isPushout_hom_of_mem_left hpo_top hf')
      exact ⟨isPullback_finitary_of_isPullback hh_C, isPullback_finitary_of_isPullback hi_C⟩
    · rintro ⟨hh_D, hi_D⟩
      exact isPushout_finitary_of_isPushout (h_iff.mpr ⟨pb_hom hh_D, pb_hom hi_D⟩)

/-- **Finitary Restriction (`HasMInitial`)**: if `M` is an HLR class with `[HasMInitial M]`, then
`(FinitaryRestriction M, finitaryMorphismProperty M)` inherits `[HasMInitial]`. -/
instance instHasMInitialFinitary {M : MorphismProperty C} [IsHLRClass M] [HasMInitial M] :
    HasMInitial (finitaryMorphismProperty M) where
  exists_isMInitial := by
    let I : FinitaryRestriction M := ⟨mInitial M, mInitial_isMFinite M⟩
    have hI : IsInitial I :=
      IsInitial.ofUniqueHom (fun A => ObjectProperty.homMk (mInitialTo M A.obj))
        (fun A f => ObjectProperty.hom_ext _ (mInitialTo_unique M f.hom))
    exact ⟨I, IsMInitial.of_isInitial hI fun A => by
      rw [finitaryMorphismProperty_iff, hI.hom_ext (hI.to A)
        (ObjectProperty.homMk (mInitialTo M A.obj))]
      exact mInitialTo_mem M A.obj⟩

/-- **Finitary Restriction (`HasEffectiveUnions`)**: if `(C, M)` is `VerticalWeakAdhesiveHLR` with
`[HasEffectiveUnions M]`, then `(FinitaryRestriction M, finitaryMorphismProperty M)` inherits
`[HasEffectiveUnions]`. -/
instance instHasEffectiveUnionsFinitary {M : MorphismProperty C}
    [VerticalWeakAdhesiveHLR M] [HasEffectiveUnions M] :
    HasEffectiveUnions (finitaryMorphismProperty M) where
  desc_mem_of_isPushout_of_isPullback {_ _ _ _ _ b₁ b₂ _ _ d₁ d₂}
      hb₁ hb₂ hc₁ hc₂ hd₁ hd₂ hpo hpb := by
    have hpo_C := isPushout_hom_of_mem_left hpo hb₁
    have hpb_C := isPullback_hom_of_mem_left hpb hd₁
    have h_desc : (hpo.desc d₁ d₂ hpb.w).hom = hpo_C.desc d₁.hom d₂.hom hpb_C.w := by
      apply hpo_C.hom_ext
      · rw [← ObjectProperty.FullSubcategory.comp_hom, hpo.inl_desc, hpo_C.inl_desc]
      · rw [← ObjectProperty.FullSubcategory.comp_hom, hpo.inr_desc, hpo_C.inr_desc]
    rw [finitaryMorphismProperty_iff, h_desc]
    exact HasEffectiveUnions.desc_mem_of_isPushout_of_isPullback (M := M)
      hb₁ hb₂ hc₁ hc₂ hd₁ hd₂ hpo_C hpb_C

end FinitaryRestriction

end CategoryTheory.MorphismProperty

namespace FintypeCat

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty

/-- The category `FintypeCat.{u}` of finite types has an `M`-initial object with respect to
monomorphisms (witnessed by `FintypeCat.of PEmpty`). -/
instance instHasMInitialMonomorphisms :
    HasMInitial (monomorphisms FintypeCat.{u}) where
  exists_isMInitial := by
    let I : FintypeCat.{u} := FintypeCat.of PEmpty.{u + 1}
    have hI : IsInitial I :=
      IsInitial.ofUniqueHom (fun _ => FintypeCat.homMk PEmpty.elim)
        (fun _ m => by ext x; exact x.elim)
    refine ⟨I, IsMInitial.of_isInitial hI fun A => ?_⟩
    rw [monomorphisms.iff]
    exact ⟨fun g₁ _ _ => by ext x; exact (g₁ x).elim⟩

/-- The category `FintypeCat.{u}` of finite types has effective unions of monomorphisms. -/
instance instHasEffectiveUnionsMonomorphisms :
    HasEffectiveUnions (monomorphisms FintypeCat.{u}) :=
  inferInstance

/-- The category `FintypeCat.{u}` of finite types is finitary with respect to monomorphisms. -/
instance instIsFinitaryMonomorphisms :
    IsFinitary (monomorphisms FintypeCat.{u}) where
  isMFinite X := by
    rw [isMFinite_iff]
    let rangeMap : MSubobject (monomorphisms FintypeCat.{u}) X → Set X :=
      fun S => Set.range S.arrow
    refine Finite.of_injective rangeMap fun S T hST => ?_
    have sub_le : ∀ (A B : MSubobject (monomorphisms FintypeCat.{u}) X),
        Set.range A.arrow ⊆ Set.range B.arrow → A.subobject ≤ B.subobject := fun A B hAB => by
      let u : (A.subobject : FintypeCat.{u}) ⟶ (B.subobject : FintypeCat.{u}) :=
        FintypeCat.homMk fun a => Classical.choose (hAB ⟨a, rfl⟩)
      refine Subobject.le_of_comm u ?_
      ext a
      exact Classical.choose_spec (hAB ⟨a, rfl⟩)
    exact MSubobject.ext (le_antisymm (sub_le S T hST.le) (sub_le T S hST.ge))

end FintypeCat
