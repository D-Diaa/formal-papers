module

public import PaperLib.AlgebraicGeometry.Scheme.RelativeSpec.BaseSection

import PaperLib.AlgebraicGeometry.GoodQueryLocally.ZariskiLocal

/-!
# Units, Finite Limits and Colimits, and Finite Coproducts for Relative Spectra

For an arbitrary base scheme `X`, Grothendieck's relative spectrum functor
`relativeSpec X : (QuasicoherentAlgebra X)ᵒᵖ ⥤ AffineSchemeOver X`
establishes a contravariant equivalence between quasi-coherent commutative `𝒪_X`-algebras and
schemes affine over `X`. Building on the initial trivial algebra
`PaperLib.AlgebraicGeometry.QuasicoherentAlgebra.trivial X` and terminal identity scheme
`PaperLib.AlgebraicGeometry.AffineSchemeOver.id X` from
`PaperLib.AlgebraicGeometry.Scheme.RelativeSpec.BaseSection`, this module develops:

1. The canonical pushforward isomorphism `(𝟙 X)_* 𝒪_X ≅ 𝒪_X`
   (`PaperLib.AlgebraicGeometry.QuasicoherentAlgebra.pushforwardIdIso`) and terminal projection
   `PaperLib.AlgebraicGeometry.AffineSchemeOver.toId`.
2. Completeness of `AffineSchemeOver X` under all finite limits (created and preserved by the
   forgetful functor to `Over X`, with pullbacks computing scheme fiber products and equalizers
   embedding as closed immersions) and cocompleteness of `QuasicoherentAlgebra X` under all finite
   colimits, carrying pushout squares of algebras to Cartesian pullback squares of schemes.
3. Initial empty schemes and binary disjoint-union coproducts in `AffineSchemeOver X` (preserved by
   the forgetful functor to `Scheme`), dual finite products in `QuasicoherentAlgebra X` with
   terminal zero algebra and `Spec_X(A ⨯ B) ≅ Spec_X(A) ⨿ Spec_X(B)`, and the failure of
   quasi-compactness and affineness for infinite coproduct fold morphisms `∐ (fun _ : I ↦ X) ⟶ X`
   over any nonempty base scheme `X`, contrasted with the positive `[Nontrivial]` binary coproduct
   `Spec ℤ ⨿ Spec ℤ ⟶ Spec ℤ`.

## Main declarations

- `PaperLib.AlgebraicGeometry.AffineSchemeOver.toId`,
  `PaperLib.AlgebraicGeometry.QuasicoherentAlgebra.pushforwardIdIso`: terminal projection to
  `PaperLib.AlgebraicGeometry.AffineSchemeOver.id X` and canonical isomorphism
  `(𝟙 X)_* 𝒪_X ≅ 𝒪_X`.
- `PaperLib.AlgebraicGeometry.createsFiniteLimitsForgetAffineSchemeOver`,
  `PaperLib.AlgebraicGeometry.preservesFiniteLimitsForgetAffineSchemeOver`,
  `PaperLib.AlgebraicGeometry.AffineSchemeOver.isPullback_pullback_left`,
  `PaperLib.AlgebraicGeometry.AffineSchemeOver.isClosedImmersion_equalizer_ι_left`,
  `PaperLib.AlgebraicGeometry.isPullback_relativeSpecMap_of_isPushout`: finite limits in
  `AffineSchemeOver X`, closed-immersion equalizers, finite colimits in `QuasicoherentAlgebra X`,
  and pushout-to-pullback squares.
- `PaperLib.AlgebraicGeometry.AffineSchemeOver.empty`,
  `PaperLib.AlgebraicGeometry.AffineSchemeOver.fromEmpty`,
  `PaperLib.AlgebraicGeometry.AffineSchemeOver.isInitialEmpty`,
  `PaperLib.AlgebraicGeometry.AffineSchemeOver.coprodObj`,
  `PaperLib.AlgebraicGeometry.AffineSchemeOver.binaryCofanIsColimit`,
  `PaperLib.AlgebraicGeometry.QuasicoherentAlgebra.zero`,
  `PaperLib.AlgebraicGeometry.QuasicoherentAlgebra.isTerminalZero`,
  `PaperLib.AlgebraicGeometry.relativeSpecZeroIso`,
  `PaperLib.AlgebraicGeometry.relativeSpecProdIso`:
  finite coproducts in `AffineSchemeOver X` and dual finite products in `QuasicoherentAlgebra X`.
- `PaperLib.AlgebraicGeometry.isAffineHom_id_forall`,
  `PaperLib.AlgebraicGeometry.not_quasiCompact_sigmaDesc_id`,
  `PaperLib.AlgebraicGeometry.not_isAffineHom_sigmaDesc_id`,
  `PaperLib.AlgebraicGeometry.not_isAffineHom_sigmaDesc_id_spec_int`,
  `PaperLib.AlgebraicGeometry.nontrivial_coprodObj_id_spec_int_and_not_isAffineHom_sigmaDesc`:
  infinite coproduct obstruction over nonempty base schemes and concrete `[Nontrivial]`
  finite-vs-infinite coproduct witnesses over `Spec ℤ`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace PaperLib.AlgebraicGeometry

open scoped PaperLib.CategoryTheory.CommMon PaperLib.AlgebraicGeometry.QuasicoherentAlgebra
open scoped PaperLib.AlgebraicGeometry.AffineSchemeOver

/-! ### 1. Identity Affine Scheme and Disjoint Coproducts -/

namespace AffineSchemeOver

variable {X : Scheme.{u}}

/-- The canonical projection morphism `V ⟶ id X` in `AffineSchemeOver X`. -/
@[expose] def toId (V : AffineSchemeOver X) :
    V ⟶ PaperLib.AlgebraicGeometry.AffineSchemeOver.id X :=
  MorphismProperty.Over.homMk V.hom (Category.comp_id V.hom)

lemma toId_def (V : AffineSchemeOver X) :
    toId V = MorphismProperty.Over.homMk V.hom (Category.comp_id V.hom) := rfl

@[simp, grind =]
lemma toId_left (V : AffineSchemeOver X) : (toId V).left = V.hom := rfl

@[simp, grind =]
lemma toId_id (X : Scheme.{u}) :
    toId (PaperLib.AlgebraicGeometry.AffineSchemeOver.id X) =
      𝟙 (PaperLib.AlgebraicGeometry.AffineSchemeOver.id X) :=
  Subsingleton.elim _ _

-- Not `@[simp]` so `toId V` stays intact in the LHS of `toId_left` and `toId_id`.
@[grind =]
lemma toId_eq_default (V : AffineSchemeOver X) : toId V = default := Subsingleton.elim _ _

/-- The empty affine `X`-scheme `(⊥_ Scheme, initial.to X)` in `AffineSchemeOver X`, where
`⊥_ Scheme` is the initial empty scheme. -/
@[expose] def empty (X : Scheme.{u}) : AffineSchemeOver X :=
  MorphismProperty.Over.mk ⊤ (Limits.initial.to X) inferInstance

lemma empty_def (X : Scheme.{u}) :
    empty X = MorphismProperty.Over.mk ⊤ (Limits.initial.to X)
      (inferInstance : IsAffineHom (Limits.initial.to X)) := rfl

@[simp, grind =]
lemma empty_left (X : Scheme.{u}) : (empty X).left = ⊥_ Scheme.{u} := rfl

@[simp, grind =]
lemma empty_hom (X : Scheme.{u}) : (empty X).hom = Limits.initial.to X := rfl

/-- The canonical morphism from the empty affine `X`-scheme `empty X` to an affine `X`-scheme
`V`. -/
@[expose] def fromEmpty (V : AffineSchemeOver X) : empty X ⟶ V :=
  MorphismProperty.Over.homMk (Limits.initial.to V.left) (Limits.initial.to_comp V.hom)

lemma fromEmpty_def (V : AffineSchemeOver X) :
    fromEmpty V = MorphismProperty.Over.homMk (initial.to V.left) (initial.to_comp V.hom) := rfl

@[simp, grind =]
lemma fromEmpty_left (V : AffineSchemeOver X) : (fromEmpty V).left = Limits.initial.to V.left := rfl

/-- The empty affine `X`-scheme `empty X` admits a unique morphism to every affine `X`-scheme
`V`. -/
instance uniqueHomFromEmpty (V : AffineSchemeOver X) : Unique (empty X ⟶ V) where
  default := fromEmpty V
  uniq _ := MorphismProperty.Over.Hom.ext (Limits.initial.hom_ext _ _)

/-- The empty affine `X`-scheme `empty X` is initial in `AffineSchemeOver X`. -/
@[expose] def isInitialEmpty (X : Scheme.{u}) : IsInitial (empty X) :=
  IsInitial.ofUnique (empty X)

/-- The category `AffineSchemeOver X` of affine `X`-schemes has an initial object. -/
scoped instance instHasInitial (X : Scheme.{u}) : HasInitial (AffineSchemeOver X) :=
  (isInitialEmpty X).hasInitial

/-- The binary disjoint-union coproduct `(V.left ⨿ W.left, coprod.desc V.hom W.hom)` of two
affine `X`-schemes `V` and `W` in `AffineSchemeOver X`. -/
@[expose] def coprodObj (V W : AffineSchemeOver X) : AffineSchemeOver X :=
  MorphismProperty.Over.mk ⊤ (Limits.coprod.desc V.hom W.hom) inferInstance

lemma coprodObj_def (V W : AffineSchemeOver X) :
    coprodObj V W = MorphismProperty.Over.mk ⊤ (Limits.coprod.desc V.hom W.hom)
      (inferInstance : IsAffineHom (Limits.coprod.desc V.hom W.hom)) := rfl

@[simp, grind =]
lemma coprodObj_left (V W : AffineSchemeOver X) : (coprodObj V W).left = (V.left ⨿ W.left) := rfl

@[simp, grind =]
lemma coprodObj_hom (V W : AffineSchemeOver X) :
    (coprodObj V W).hom = Limits.coprod.desc V.hom W.hom := rfl

/-- The left open-and-closed coproduct injection `V ⟶ coprodObj V W` in `AffineSchemeOver X`. -/
@[expose] def inl (V W : AffineSchemeOver X) : V ⟶ coprodObj V W :=
  MorphismProperty.Over.homMk Limits.coprod.inl (Limits.coprod.inl_desc V.hom W.hom)

lemma inl_def (V W : AffineSchemeOver X) :
    inl V W = MorphismProperty.Over.homMk coprod.inl (coprod.inl_desc V.hom W.hom) := rfl

/-- The right open-and-closed coproduct injection `W ⟶ coprodObj V W` in `AffineSchemeOver X`. -/
@[expose] def inr (V W : AffineSchemeOver X) : W ⟶ coprodObj V W :=
  MorphismProperty.Over.homMk Limits.coprod.inr (Limits.coprod.inr_desc V.hom W.hom)

lemma inr_def (V W : AffineSchemeOver X) :
    inr V W = MorphismProperty.Over.homMk coprod.inr (coprod.inr_desc V.hom W.hom) := rfl

@[simp, grind =]
lemma inl_left (V W : AffineSchemeOver X) : (inl V W).left = Limits.coprod.inl := rfl

@[simp, grind =]
lemma inr_left (V W : AffineSchemeOver X) : (inr V W).left = Limits.coprod.inr := rfl

/-- The universal coproduct descent morphism `coprodObj V W ⟶ Z` in `AffineSchemeOver X` induced
by morphisms `f : V ⟶ Z` and `g : W ⟶ Z` over `X`. -/
@[expose] def coprodDesc {V W Z : AffineSchemeOver X} (f : V ⟶ Z) (g : W ⟶ Z) :
    coprodObj V W ⟶ Z :=
  MorphismProperty.Over.homMk (Limits.coprod.desc f.left g.left) <| by
    apply Limits.coprod.hom_ext
    · exact (Limits.coprod.inl_desc_assoc f.left g.left Z.hom).trans
        ((MorphismProperty.Over.w f).trans (Limits.coprod.inl_desc V.hom W.hom).symm)
    · exact (Limits.coprod.inr_desc_assoc f.left g.left Z.hom).trans
        ((MorphismProperty.Over.w g).trans (Limits.coprod.inr_desc V.hom W.hom).symm)

lemma coprodDesc_def {V W Z : AffineSchemeOver X} (f : V ⟶ Z) (g : W ⟶ Z) :
    coprodDesc f g =
      MorphismProperty.Over.homMk (Limits.coprod.desc f.left g.left) (by
        apply Limits.coprod.hom_ext
        · exact (Limits.coprod.inl_desc_assoc f.left g.left Z.hom).trans
            ((MorphismProperty.Over.w f).trans (Limits.coprod.inl_desc V.hom W.hom).symm)
        · exact (Limits.coprod.inr_desc_assoc f.left g.left Z.hom).trans
            ((MorphismProperty.Over.w g).trans (Limits.coprod.inr_desc V.hom W.hom).symm)) :=
  rfl

@[simp, grind =]
lemma coprodDesc_left {V W Z : AffineSchemeOver X} (f : V ⟶ Z) (g : W ⟶ Z) :
    (coprodDesc f g).left = Limits.coprod.desc f.left g.left := rfl

@[reassoc (attr := simp)]
lemma inl_coprodDesc {V W Z : AffineSchemeOver X} (f : V ⟶ Z) (g : W ⟶ Z) :
    inl V W ≫ coprodDesc f g = f :=
  MorphismProperty.Over.Hom.ext (Limits.coprod.inl_desc f.left g.left)

@[reassoc (attr := simp)]
lemma inr_coprodDesc {V W Z : AffineSchemeOver X} (f : V ⟶ Z) (g : W ⟶ Z) :
    inr V W ≫ coprodDesc f g = g :=
  MorphismProperty.Over.Hom.ext (Limits.coprod.inr_desc f.left g.left)

end AffineSchemeOver

/-! ### 2. Canonical Isomorphism `(𝟙 X)_* 𝒪_X ≅ 𝒪_X` -/

/-- Pushing forward regular functions along `𝟙 X : X ⟶ X` yields a canonical isomorphism
`(𝟙 X)_* 𝒪_X ≅ 𝒪_X` in `QuasicoherentAlgebra X`. -/
@[expose] def QuasicoherentAlgebra.pushforwardIdIso (X : Scheme.{u}) :
    ((affineFunctions X).obj (PaperLib.AlgebraicGeometry.AffineSchemeOver.id X)).unop ≅
      PaperLib.AlgebraicGeometry.QuasicoherentAlgebra.trivial X :=
  (initialUnopOfTerminal
    ((PaperLib.AlgebraicGeometry.AffineSchemeOver.isTerminalId X).isTerminalObj
      (affineFunctions X) _)).uniqueUpToIso
    (PaperLib.AlgebraicGeometry.QuasicoherentAlgebra.isInitialTrivial X)

lemma QuasicoherentAlgebra.pushforwardIdIso_def (X : Scheme.{u}) :
    QuasicoherentAlgebra.pushforwardIdIso X =
      (initialUnopOfTerminal
        ((PaperLib.AlgebraicGeometry.AffineSchemeOver.isTerminalId X).isTerminalObj
          (affineFunctions X) _)).uniqueUpToIso
        (PaperLib.AlgebraicGeometry.QuasicoherentAlgebra.isInitialTrivial X) :=
  rfl

@[simp, grind =]
lemma QuasicoherentAlgebra.pushforwardIdIso_inv (X : Scheme.{u}) :
    (QuasicoherentAlgebra.pushforwardIdIso X).inv =
      (default : PaperLib.AlgebraicGeometry.QuasicoherentAlgebra.trivial X ⟶
        ((affineFunctions X).obj (PaperLib.AlgebraicGeometry.AffineSchemeOver.id X)).unop) :=
  Subsingleton.elim _ _

/-! ### 3. Finite Limits in `AffineSchemeOver X` and Finite Colimits in `QuasicoherentAlgebra X` -/

/-- The category `AffineSchemeOver X` of affine `X`-schemes admits all finite limits. -/
scoped instance AffineSchemeOver.instHasFiniteLimits (X : Scheme.{u}) :
    HasFiniteLimits (AffineSchemeOver X) := by
  apply MorphismProperty.Over.hasFiniteLimits

/-- The category `AffineSchemeOver X` of affine `X`-schemes admits pullbacks. -/
scoped instance AffineSchemeOver.instHasPullbacks (X : Scheme.{u}) :
    HasPullbacks (AffineSchemeOver X) :=
  inferInstance

/-- The category `AffineSchemeOver X` of affine `X`-schemes admits equalizers. -/
scoped instance AffineSchemeOver.instHasEqualizers (X : Scheme.{u}) :
    HasEqualizers (AffineSchemeOver X) := inferInstance

/-- The category `AffineSchemeOver X` of affine `X`-schemes admits all finite products. -/
scoped instance AffineSchemeOver.instHasFiniteProducts (X : Scheme.{u}) :
    HasFiniteProducts (AffineSchemeOver X) := inferInstance

/-- The forgetful inclusion functor from `AffineSchemeOver X` to `Over X` creates all finite
limits. -/
scoped instance createsFiniteLimitsForgetAffineSchemeOver (X : Scheme.{u}) :
    CreatesFiniteLimits
      (MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{u}) ⊤ X) :=
  MorphismProperty.Over.instCreatesFiniteLimitsTopOverForget
    (@IsAffineHom : MorphismProperty Scheme.{u}) X

/-- The forgetful inclusion functor from `AffineSchemeOver X` to `Over X` preserves all finite
limits. -/
scoped instance preservesFiniteLimitsForgetAffineSchemeOver (X : Scheme.{u}) :
    PreservesFiniteLimits
      (MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{u}) ⊤ X) :=
  MorphismProperty.Over.instPreservesFiniteLimitsTopOverForget
    (@IsAffineHom : MorphismProperty Scheme.{u}) X

/-- For any cospan `f : V ⟶ W`, `g : Z ⟶ W` in `AffineSchemeOver X`, the underlying scheme
projections of the pullback in `AffineSchemeOver X` form a Cartesian pullback square in
`Scheme`. -/
theorem AffineSchemeOver.isPullback_pullback_left {X : Scheme.{u}} {V W Z : AffineSchemeOver X}
    (f : V ⟶ W) (g : Z ⟶ W) :
    IsPullback (Limits.pullback.fst f g).left (Limits.pullback.snd f g).left f.left g.left :=
  (IsPullback.of_hasPullback f g).map
    (MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{u}) ⊤ X ⋙
      CategoryTheory.Over.forget X)

/-- For any parallel pair `f, g : V ⟶ W` in `AffineSchemeOver X`, the underlying scheme morphism
of their equalizer inclusion `equalizer.ι f g` is a closed immersion. -/
instance AffineSchemeOver.isClosedImmersion_equalizer_ι_left {X : Scheme.{u}}
    {V W : AffineSchemeOver X} (f g : V ⟶ W) :
    IsClosedImmersion (Limits.equalizer.ι f g).left := by
  let F := MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{u}) ⊤ X
  have heq : (PreservesEqualizer.iso F f g).inv.left ≫ (Limits.equalizer.ι f g).left =
      (Limits.equalizer.ι (F.map f) (F.map g)).left :=
    congrArg CommaMorphism.left (PreservesEqualizer.iso_inv_ι F f g)
  have : IsIso (PreservesEqualizer.iso F f g).inv.left :=
    inferInstanceAs <| IsIso <|
      (CategoryTheory.Over.forget X).map (PreservesEqualizer.iso F f g).inv
  have : IsSeparated (F.obj W).hom := inferInstanceAs (IsSeparated W.hom)
  exact (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion
    (PreservesEqualizer.iso F f g).inv.left (Limits.equalizer.ι f g).left).mp
    (heq.symm ▸ _root_.AlgebraicGeometry.isClosedImmersion_equalizer_ι_left (F.map f) (F.map g))

/-- The category `QuasicoherentAlgebra X` of quasi-coherent commutative `𝒪_X`-algebras admits all
finite colimits. -/
scoped instance QuasicoherentAlgebra.instHasFiniteColimits (X : Scheme.{u}) :
    HasFiniteColimits (QuasicoherentAlgebra X) where
  out _ _ _ := by
    have : HasFiniteLimits (QuasicoherentAlgebra X)ᵒᵖ :=
      ⟨fun _ _ _ ↦ Adjunction.hasLimitsOfShape_of_equivalence (relativeSpec X)⟩
    rw [← hasLimitsOfShape_opposite_opposite_iff]
    infer_instance

/-- The category `QuasicoherentAlgebra X` admits all coequalizers. -/
scoped instance QuasicoherentAlgebra.instHasCoequalizers (X : Scheme.{u}) :
    HasCoequalizers (QuasicoherentAlgebra X) := inferInstance

/-- The category `QuasicoherentAlgebra X` admits all pushouts. -/
scoped instance QuasicoherentAlgebra.instHasPushouts (X : Scheme.{u}) :
    HasPushouts (QuasicoherentAlgebra X) := inferInstance

/-- The category `QuasicoherentAlgebra X` admits all finite coproducts. -/
scoped instance QuasicoherentAlgebra.instHasFiniteCoproducts (X : Scheme.{u}) :
    HasFiniteCoproducts (QuasicoherentAlgebra X) := inferInstance

/-- The contravariant relative spectrum functor `relativeSpec X` preserves all limits of any
size. -/
scoped instance preservesLimitsOfSizeRelativeSpec (X : Scheme.{u}) :
    PreservesLimitsOfSize (relativeSpec X) := inferInstance

/-- The contravariant relative spectrum functor `relativeSpec X` preserves all finite limits. -/
scoped instance preservesFiniteLimitsRelativeSpec (X : Scheme.{u}) :
    PreservesFiniteLimits (relativeSpec X) := inferInstance

/-- Applying `CommMon.relativeSpecMap` to a pushout square in `QuasicoherentAlgebra X` produces a
Cartesian pullback square of schemes in `Scheme`. -/
theorem isPullback_relativeSpecMap_of_isPushout {X : Scheme.{u}}
    {C A B P : QuasicoherentAlgebra X} {α : C ⟶ A} {β : C ⟶ B} {ι₁ : A ⟶ P} {ι₂ : B ⟶ P}
    (h : IsPushout α β ι₁ ι₂) :
    IsPullback (CommMon.relativeSpecMap ι₁.hom) (CommMon.relativeSpecMap ι₂.hom)
      (CommMon.relativeSpecMap α.hom) (CommMon.relativeSpecMap β.hom) :=
  ((h.op.map (relativeSpec X)).map
    (MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{u}) ⊤ X ⋙
      CategoryTheory.Over.forget X)).flip

/-! ### 4. Finite Coproducts in `AffineSchemeOver X`, Product Algebras, and Infinite Obstruction -/

namespace AffineSchemeOver

variable {X : Scheme.{u}}

/-- The binary cofan `V ⟶ coprodObj V W ⟵ W` in `AffineSchemeOver X`. -/
abbrev binaryCofan (V W : AffineSchemeOver X) : BinaryCofan V W :=
  BinaryCofan.mk (P := coprodObj V W) (inl V W) (inr V W)

/-- The disjoint-union affine `X`-scheme `coprodObj V W` equipped with `inl V W` and `inr V W` is a
binary coproduct colimit cocone in `AffineSchemeOver X`. -/
@[expose] def binaryCofanIsColimit (V W : AffineSchemeOver X) : IsColimit (binaryCofan V W) :=
  BinaryCofan.IsColimit.mk _ coprodDesc inl_coprodDesc inr_coprodDesc fun f g _ hl hr ↦
    MorphismProperty.Over.Hom.ext <| Limits.coprod.hom_ext
      ((congrArg (fun h ↦ h.left) hl).trans (Limits.coprod.inl_desc f.left g.left).symm)
      ((congrArg (fun h ↦ h.left) hr).trans (Limits.coprod.inr_desc f.left g.left).symm)

/-- The category `AffineSchemeOver X` of affine `X`-schemes admits binary coproducts. -/
scoped instance instHasBinaryCoproducts (X : Scheme.{u}) :
    HasBinaryCoproducts (AffineSchemeOver X) :=
  @hasBinaryCoproducts_of_hasColimit_pair _ _ fun {V W} ↦
    ⟨⟨⟨_, binaryCofanIsColimit V W⟩⟩⟩

/-- The category `AffineSchemeOver X` of affine `X`-schemes admits all finite coproducts. -/
scoped instance instHasFiniteCoproducts (X : Scheme.{u}) :
    HasFiniteCoproducts (AffineSchemeOver X) :=
  hasFiniteCoproducts_of_has_binary_and_initial

/-- The forgetful functor from `AffineSchemeOver X` to `Scheme` preserves all finite coproducts. -/
scoped instance preservesFiniteCoproductsForgetToScheme (X : Scheme.{u}) :
    PreservesFiniteCoproducts
      (MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{u}) ⊤ X ⋙
        CategoryTheory.Over.forget X) where
  preserves n := by
    let G := MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{u}) ⊤ X ⋙
      CategoryTheory.Over.forget X
    have hInit : PreservesColimit (Functor.empty.{0} (AffineSchemeOver X)) G := by
      apply preservesColimit_of_preserves_colimit_cocone (isInitialEmpty X)
      exact (isColimitMapCoconeEmptyCoconeEquiv G (empty X)).symm initialIsInitial
    have : PreservesColimitsOfShape (Discrete PEmpty.{1}) G :=
      preservesColimitsOfShape_pempty_of_preservesInitial G
    have : PreservesColimitsOfShape (Discrete WalkingPair) G :=
      { preservesColimit {K} := by
          have : PreservesColimit (pair (K.obj ⟨.left⟩) (K.obj ⟨.right⟩)) G := by
            apply preservesColimit_of_preserves_colimit_cocone
              (binaryCofanIsColimit (K.obj ⟨.left⟩) (K.obj ⟨.right⟩))
            exact (isColimitMapCoconeBinaryCofanEquiv G _ _).symm (coprodIsCoprod _ _)
          exact preservesColimit_of_iso_diagram G (diagramIsoPair K).symm }
    exact preservesShape_fin_of_preserves_binary_and_initial G n

end AffineSchemeOver

namespace QuasicoherentAlgebra

open scoped PaperLib.AlgebraicGeometry.AffineSchemeOver

/-- The zero quasi-coherent commutative `𝒪_X`-algebra `(initial.to X)_* 𝒪_∅`, defined as the
coordinate algebra of the initial empty affine `X`-scheme. -/
@[expose] def zero (X : Scheme.{u}) : QuasicoherentAlgebra X :=
  ((affineFunctions X).obj (AffineSchemeOver.empty X)).unop

lemma zero_def (X : Scheme.{u}) :
    zero X = ((affineFunctions X).obj (AffineSchemeOver.empty X)).unop := rfl

@[simp, grind =]
lemma zero_obj (X : Scheme.{u}) :
    (zero X).obj = (Limits.initial.to X).pushforwardStructureAlgebra := rfl

/-- The zero quasi-coherent algebra `zero X` is terminal in `QuasicoherentAlgebra X`. -/
@[expose] def isTerminalZero (X : Scheme.{u}) : IsTerminal (zero X) :=
  terminalUnopOfInitial <|
    (isColimitMapCoconeEmptyCoconeEquiv (affineFunctions X) (AffineSchemeOver.empty X))
      (isColimitOfPreserves (affineFunctions X) (AffineSchemeOver.isInitialEmpty X))

/-- The category `QuasicoherentAlgebra X` has a terminal object. -/
scoped instance instHasTerminal (X : Scheme.{u}) : HasTerminal (QuasicoherentAlgebra X) :=
  (isTerminalZero X).hasTerminal

/-- The category `QuasicoherentAlgebra X` admits binary products. -/
scoped instance instHasBinaryProducts (X : Scheme.{u}) :
    HasBinaryProducts (QuasicoherentAlgebra X) :=
  have : HasCoproductsOfShape WalkingPair (QuasicoherentAlgebra X)ᵒᵖ :=
    Adjunction.hasColimitsOfShape_of_equivalence (relativeSpec X)
  hasProductsOfShape_of_opposite WalkingPair

/-- The category `QuasicoherentAlgebra X` admits all finite products. -/
scoped instance instHasFiniteProducts (X : Scheme.{u}) :
    HasFiniteProducts (QuasicoherentAlgebra X) :=
  hasFiniteProducts_of_has_binary_and_terminal

end QuasicoherentAlgebra

/-- The relative spectrum of the zero quasi-coherent algebra `QuasicoherentAlgebra.zero X` is
canonically isomorphic in `AffineSchemeOver X` to the empty affine `X`-scheme. -/
@[expose] def relativeSpecZeroIso (X : Scheme.{u}) :
    (relativeSpec X).obj (op (QuasicoherentAlgebra.zero X)) ≅ AffineSchemeOver.empty X :=
  (relativeSpecCounit X).app (AffineSchemeOver.empty X)

lemma relativeSpecZeroIso_def (X : Scheme.{u}) :
    relativeSpecZeroIso X = (relativeSpecCounit X).app (AffineSchemeOver.empty X) :=
  rfl

@[simp, grind =]
lemma relativeSpecZeroIso_hom_left (X : Scheme.{u}) :
    (relativeSpecZeroIso X).hom.left = (Limits.initial.to X).relativeSpecFunctionsToScheme :=
  relativeSpecCounit_hom_app_left (AffineSchemeOver.empty X)

@[simp, grind =]
lemma relativeSpecZeroIso_inv_left (X : Scheme.{u}) :
    (relativeSpecZeroIso X).inv.left = inv (Limits.initial.to X).relativeSpecFunctionsToScheme :=
  relativeSpecCounit_inv_app_left (AffineSchemeOver.empty X)

/-- The underlying scheme of the relative spectrum of the zero quasi-coherent algebra on `X` is
empty. -/
instance isEmpty_relativeSpec_zero (X : Scheme.{u}) :
    IsEmpty ((QuasicoherentAlgebra.zero X).obj.relativeSpec) := by
  have : IsIso (relativeSpecZeroIso X).hom.left :=
    inferInstanceAs <| IsIso <|
      (MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{u}) ⊤ X ⋙
        CategoryTheory.Over.forget X).map (relativeSpecZeroIso X).hom
  have : IsEmpty (AffineSchemeOver.empty X).left :=
    inferInstanceAs (IsEmpty (⊥_ Scheme.{u}))
  exact (relativeSpecZeroIso X).hom.left.homeomorph.isEmpty

/-- For quasi-coherent commutative `𝒪_X`-algebras `A` and `B`, the relative spectrum of their
binary product `A ⨯ B` is canonically isomorphic in `AffineSchemeOver X` to the disjoint-union
coproduct `coprodObj ((relativeSpec X).obj (op A)) ((relativeSpec X).obj (op B))`. -/
@[expose] def relativeSpecProdIso {X : Scheme.{u}} (A B : QuasicoherentAlgebra X) :
    (relativeSpec X).obj (op (A ⨯ B)) ≅
      AffineSchemeOver.coprodObj ((relativeSpec X).obj (op A)) ((relativeSpec X).obj (op B)) :=
  (relativeSpec X).mapIso (opProdIsoCoprod A B) ≪≫
    IsColimit.coconePointUniqueUpToIso
      (mapIsColimitOfPreservesOfIsColimit (relativeSpec X) _ _ (coprodIsCoprod (op A) (op B)))
      (AffineSchemeOver.binaryCofanIsColimit _ _)

lemma relativeSpecProdIso_def {X : Scheme.{u}} (A B : QuasicoherentAlgebra X) :
    relativeSpecProdIso A B =
      (relativeSpec X).mapIso (opProdIsoCoprod A B) ≪≫
        IsColimit.coconePointUniqueUpToIso
          (mapIsColimitOfPreservesOfIsColimit (relativeSpec X) _ _ (coprodIsCoprod (op A) (op B)))
          (AffineSchemeOver.binaryCofanIsColimit _ _) :=
  rfl

@[reassoc (attr := simp)]
lemma inl_relativeSpecProdIso_inv {X : Scheme.{u}} (A B : QuasicoherentAlgebra X) :
    AffineSchemeOver.inl ((relativeSpec X).obj (op A)) ((relativeSpec X).obj (op B)) ≫
        (relativeSpecProdIso A B).inv =
      (relativeSpec X).map (Limits.prod.fst : A ⨯ B ⟶ A).op := by
  have h1 := IsColimit.comp_coconePointUniqueUpToIso_inv
    (mapIsColimitOfPreservesOfIsColimit (relativeSpec X) _ _ (coprodIsCoprod (op A) (op B)))
    (AffineSchemeOver.binaryCofanIsColimit ((relativeSpec X).obj (op A))
      ((relativeSpec X).obj (op B))) ⟨WalkingPair.left⟩
  have h2 : (relativeSpec X).map coprod.inl ≫ (relativeSpec X).map (opProdIsoCoprod A B).inv =
      (relativeSpec X).map (Limits.prod.fst : A ⨯ B ⟶ A).op := by
    rw [← (relativeSpec X).map_comp, inl_opProdIsoCoprod_inv]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans h2)

@[reassoc (attr := simp)]
lemma inr_relativeSpecProdIso_inv {X : Scheme.{u}} (A B : QuasicoherentAlgebra X) :
    AffineSchemeOver.inr ((relativeSpec X).obj (op A)) ((relativeSpec X).obj (op B)) ≫
        (relativeSpecProdIso A B).inv =
      (relativeSpec X).map (Limits.prod.snd : A ⨯ B ⟶ B).op := by
  have h1 := IsColimit.comp_coconePointUniqueUpToIso_inv
    (mapIsColimitOfPreservesOfIsColimit (relativeSpec X) _ _ (coprodIsCoprod (op A) (op B)))
    (AffineSchemeOver.binaryCofanIsColimit ((relativeSpec X).obj (op A))
      ((relativeSpec X).obj (op B))) ⟨WalkingPair.right⟩
  have h2 : (relativeSpec X).map coprod.inr ≫ (relativeSpec X).map (opProdIsoCoprod A B).inv =
      (relativeSpec X).map (Limits.prod.snd : A ⨯ B ⟶ B).op := by
    rw [← (relativeSpec X).map_comp, inr_opProdIsoCoprod_inv]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans h2)

@[reassoc (attr := simp)]
lemma map_fst_relativeSpecProdIso_hom {X : Scheme.{u}} (A B : QuasicoherentAlgebra X) :
    (relativeSpec X).map (Limits.prod.fst : A ⨯ B ⟶ A).op ≫ (relativeSpecProdIso A B).hom =
      AffineSchemeOver.inl ((relativeSpec X).obj (op A)) ((relativeSpec X).obj (op B)) := by
  rw [← inl_relativeSpecProdIso_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[reassoc (attr := simp)]
lemma map_snd_relativeSpecProdIso_hom {X : Scheme.{u}} (A B : QuasicoherentAlgebra X) :
    (relativeSpec X).map (Limits.prod.snd : A ⨯ B ⟶ B).op ≫ (relativeSpecProdIso A B).hom =
      AffineSchemeOver.inr ((relativeSpec X).obj (op A)) ((relativeSpec X).obj (op B)) := by
  rw [← inr_relativeSpecProdIso_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Every summand structure morphism in a constant family `fun _ : I ↦ 𝟙 X` is an affine
morphism. -/
theorem isAffineHom_id_forall (X : Scheme.{u}) {I : Type u} : ∀ _ : I, IsAffineHom (𝟙 X) :=
  fun _ ↦ inferInstance

/-- Over any nonempty scheme `X` and infinite index type `I`, the induced morphism
`Limits.Sigma.desc (fun _ : I ↦ 𝟙 X)` from the scheme-theoretic coproduct of copies of `(X, 𝟙 X)`
is not quasi-compact. -/
theorem not_quasiCompact_sigmaDesc_id (X : Scheme.{u}) [Nonempty X] {I : Type u} [Infinite I] :
    ¬ QuasiCompact (Limits.Sigma.desc (fun _ : I ↦ 𝟙 X)) := by
  intro hqc
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let g : I → Scheme.{u} := fun _ ↦ X
  let p : (∐ g) ⟶ X := Limits.Sigma.desc (fun _ : I ↦ 𝟙 X)
  have hcomp : IsCompact (p ⁻¹ᵁ U : Set ↑(∐ g)) :=
    (quasiCompact_iff_forall_isAffineOpen.mp hqc) U hU
  let V : I → Set ↑(∐ g) := fun i ↦ Set.range (Limits.Sigma.ι g i)
  have hopen : ∀ i : I, IsOpen (V i) := fun i ↦ (Limits.Sigma.ι g i).isOpenEmbedding.isOpen_range
  have hcov : (p ⁻¹ᵁ U : Set ↑(∐ g)) ⊆ ⋃ i : I, V i := by
    intro z _
    obtain ⟨⟨i, y⟩, rfl⟩ := (sigmaMk g).surjective z
    exact Set.mem_iUnion.mpr ⟨i, y, (sigmaMk_mk g i y).symm⟩
  obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover V hopen hcov
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset s
  have hmem : Limits.Sigma.ι g j x ∈ (p ⁻¹ᵁ U : Set ↑(∐ g)) := by
    change p (Limits.Sigma.ι g j x) ∈ U
    rw [← Scheme.Hom.comp_apply, Limits.Sigma.ι_comp_desc]
    exact hxU
  obtain ⟨i, hi, y, hy⟩ := Set.mem_iUnion₂.mp (hs hmem)
  have hij : i = j := (Sigma.mk.inj_iff.mp ((sigmaι_eq_iff g i j y x).mp hy)).1
  exact hj (hij ▸ hi)

/-- Over any nonempty scheme `X` and infinite index type `I`, the induced morphism
`Limits.Sigma.desc (fun _ : I ↦ 𝟙 X)` from the scheme-theoretic coproduct of copies of `(X, 𝟙 X)`
is not an affine morphism, obstructing infinite coproducts in `AffineSchemeOver X`. -/
theorem not_isAffineHom_sigmaDesc_id (X : Scheme.{u}) [Nonempty X] {I : Type u} [Infinite I] :
    ¬ IsAffineHom (Limits.Sigma.desc (fun _ : I ↦ 𝟙 X)) :=
  fun h ↦ by
    have : IsAffineHom (Limits.Sigma.desc (fun _ : I ↦ 𝟙 X)) := h
    have hqc : QuasiCompact (Limits.Sigma.desc (fun _ : I ↦ 𝟙 X)) := inferInstance
    exact not_quasiCompact_sigmaDesc_id X hqc

/-- Concrete `[Nontrivial]` witness over `Spec ℤ`: the countably infinite fold morphism
`∐ (fun _ : ℕ ↦ Spec ℤ) ⟶ Spec ℤ` is not an affine morphism. -/
theorem not_isAffineHom_sigmaDesc_id_spec_int :
    ¬ IsAffineHom (Limits.Sigma.desc (fun _ : ℕ ↦ 𝟙 (Spec (.of ℤ)))) :=
  not_isAffineHom_sigmaDesc_id (Spec (.of ℤ))

/-- Concrete `[Nontrivial]` finite-vs-infinite coproduct witness over `Spec ℤ`: the base
`Spec ℤ` and the binary disjoint union `Spec ℤ ⨿ Spec ℤ` are nontrivial schemes whose binary
fold morphism `(Spec ℤ ⨿ Spec ℤ) ⟶ Spec ℤ` is affine, in contrast to the countably infinite
fold `∐ (fun _ : ℕ ↦ Spec ℤ) ⟶ Spec ℤ`. -/
theorem nontrivial_coprodObj_id_spec_int_and_not_isAffineHom_sigmaDesc :
    Nontrivial (Spec (.of ℤ)) ∧
      Nontrivial (AffineSchemeOver.coprodObj
        (PaperLib.AlgebraicGeometry.AffineSchemeOver.id (Spec (.of ℤ)))
        (PaperLib.AlgebraicGeometry.AffineSchemeOver.id (Spec (.of ℤ)))).left ∧
      IsAffineHom (AffineSchemeOver.coprodObj
        (PaperLib.AlgebraicGeometry.AffineSchemeOver.id (Spec (.of ℤ)))
        (PaperLib.AlgebraicGeometry.AffineSchemeOver.id (Spec (.of ℤ)))).hom ∧
      ¬ IsAffineHom (Limits.Sigma.desc (fun _ : ℕ ↦ 𝟙 (Spec (.of ℤ)))) := by
  refine ⟨_root_.AlgebraicGeometry.nontrivial_spec_int, ?_, inferInstance,
    not_isAffineHom_sigmaDesc_id_spec_int⟩
  obtain ⟨x, y, hxy⟩ := _root_.AlgebraicGeometry.nontrivial_spec_int
  let ι : Spec (.of ℤ) ⟶ Spec (.of ℤ) ⨿ Spec (.of ℤ) := Limits.coprod.inl
  let p : Spec (.of ℤ) ⨿ Spec (.of ℤ) ⟶ Spec (.of ℤ) :=
    Limits.coprod.desc (𝟙 (Spec (.of ℤ))) (𝟙 (Spec (.of ℤ)))
  refine ⟨ι x, ι y, fun h ↦ hxy ?_⟩
  have h' : (ι ≫ p) x = (ι ≫ p) y := by
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, h]
  have hid : ι ≫ p = 𝟙 (Spec (.of ℤ)) := Limits.coprod.inl_desc _ _
  rw [hid] at h'
  exact h'

end PaperLib.AlgebraicGeometry

end
