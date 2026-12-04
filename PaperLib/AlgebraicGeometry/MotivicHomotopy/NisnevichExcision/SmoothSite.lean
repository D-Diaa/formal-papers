module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Sites.Nisnevich.Basic

import Mathlib.CategoryTheory.Sites.Subcanonical
import Mathlib.CategoryTheory.Sites.SubcanonicalOver

/-!
# Field-Point Lifting and the Smooth Nisnevich Site $\mathrm{Sm}_S$

This module establishes the field-point lifting criterion for Nisnevich coverings of schemes,
develops the category $\mathrm{Sm}_S$ of smooth separated schemes of finite type over a base scheme
$S$ together with standard smooth objects and smooth-base-change pullbacks, and constructs the
subcanonical smooth Nisnevich Grothendieck topology $\tau_{\mathrm{Nis}}$ on $\mathrm{Sm}_S$.

## Main declarations

- `TauCeti.AlgebraicGeometry.Scheme.isNisnevichCovering_iff_forall_field_lift`: field-point lifting
  characterization of Nisnevich coverings on `Scheme.{u}`.
- `AlgebraicGeometry.isSmoothSepFiniteType`, `AlgebraicGeometry.SmoothOver`,
  `AlgebraicGeometry.SmoothOver.forget`, `AlgebraicGeometry.SmoothOver.forgetToScheme`,
  `AlgebraicGeometry.SmoothOver.base`, `AlgebraicGeometry.SmoothOver.affineSpace`,
  `AlgebraicGeometry.SmoothOver.affineLine`, `AlgebraicGeometry.SmoothOver.multiplicativeGroup`,
  `AlgebraicGeometry.SmoothOver.openSubscheme`,
  `AlgebraicGeometry.SmoothOver.projectiveLineOverRing`,
  `AlgebraicGeometry.SmoothOver.projectiveLine`: the category $\mathrm{Sm}_S$ and standard objects.
- `AlgebraicGeometry.SmoothOver.IsNisnevichCovering`,
  `AlgebraicGeometry.SmoothOver.isNisnevichCovering_iff_forall_field_lift`,
  `AlgebraicGeometry.SmoothOver.smoothNisnevichPrecoverage`,
  `AlgebraicGeometry.SmoothOver.smoothNisnevichTopology`,
  `AlgebraicGeometry.SmoothOver.ofArrows_mem_smoothNisnevichTopology_iff`,
  `AlgebraicGeometry.SmoothOver.mem_smoothNisnevichTopology_iff`: smooth Nisnevich coverings and
  Grothendieck topology on $\mathrm{Sm}_S$.
-/

@[expose] public noncomputable section

universe v u

open CategoryTheory Limits Opposite TopologicalSpace
  AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme

/-! ### 1. Field-Point Lifting Criterion for Nisnevich Coverings -/

namespace TauCeti.AlgebraicGeometry.Scheme

/-- **Field-point lifting criterion for Nisnevich coverings.** A family `{p_i : U_i ⟶ X}` of
morphisms of schemes is a Nisnevich covering if and only if each `p_i` is étale and every morphism
`g : Spec (.of F) ⟶ X` from the spectrum of a field `F` lifts to some `U_i` along `p_i`. -/
theorem isNisnevichCovering_iff_forall_field_lift {X : Scheme.{u}} {ι : Type*}
    {U : ι → Scheme.{u}} (p : ∀ i, U i ⟶ X) :
    IsNisnevichCovering p ↔ (∀ i, Etale (p i)) ∧
      ∀ (F : Type u) [Field F] (g : Spec (.of F) ⟶ X),
        ∃ (i : ι) (g' : Spec (.of F) ⟶ U i), g' ≫ p i = g := by
  refine ⟨fun hp ↦ ⟨hp.etale, fun F _ g ↦ ?_⟩, fun ⟨het, hlift⟩ ↦ ⟨het, fun x ↦ ?_⟩⟩
  · obtain ⟨⟨x, φ⟩, rfl⟩ := (X.SpecToEquivOfField F).symm.surjective g
    obtain ⟨i, u, rfl, hiso⟩ := hp.exists_isIso x
    refine ⟨i, Spec.map (inv ((p i).residueFieldMap u) ≫ φ) ≫ (U i).fromSpecResidueField u, ?_⟩
    rw [Category.assoc, ← (p i).SpecMap_residueFieldMap_fromSpecResidueField u,
      ← Spec.map_comp_assoc, IsIso.hom_inv_id_assoc]; rfl
  · obtain ⟨i, g', hg'⟩ := hlift (X.residueField x) (X.fromSpecResidueField x)
    let ξ : Spec (X.residueField x) := IsLocalRing.closedPoint (X.residueField x)
    refine ⟨i, g' ξ, by rw [← Scheme.Hom.comp_apply, hg', Scheme.fromSpecResidueField_apply], ?_⟩
    have hiso_x : IsIso ((X.fromSpecResidueField x).residueFieldMap ξ) := by
      rw [Scheme.fromSpecResidueField]; infer_instance
    have : IsIso ((g' ≫ p i).residueFieldMap ξ) := hg'.symm ▸ hiso_x
    exact Scheme.Hom.isIso_residueFieldMap_of_comp g' (p i) ξ

end TauCeti.AlgebraicGeometry.Scheme

/-! ### 2. The Smooth Separated Finite-Type Category `Sm_S` and Smooth Nisnevich Site -/

namespace AlgebraicGeometry

/-- The morphism property on `Scheme.{u}` of being smooth, separated, locally of finite type, and
quasi-compact (that is, smooth, separated, and of finite type). -/
def isSmoothSepFiniteType : MorphismProperty Scheme.{u} :=
  @Smooth ⊓ @IsSeparated ⊓ @LocallyOfFiniteType ⊓ @QuasiCompact

/-- Definitional expansion of `isSmoothSepFiniteType` as the infimum of `Smooth`, `IsSeparated`,
`LocallyOfFiniteType`, and `QuasiCompact`. -/
theorem isSmoothSepFiniteType_def :
    isSmoothSepFiniteType.{u} = (@Smooth ⊓ @IsSeparated ⊓ @LocallyOfFiniteType ⊓ @QuasiCompact :
      MorphismProperty Scheme.{u}) := rfl

/-- A scheme morphism belongs to `isSmoothSepFiniteType` if and only if it is smooth, separated,
locally of finite type, and quasi-compact. -/
@[grind =]
theorem isSmoothSepFiniteType_iff {X Y : Scheme.{u}} {f : X ⟶ Y} :
    isSmoothSepFiniteType f ↔ Smooth f ∧ IsSeparated f ∧ LocallyOfFiniteType f ∧ QuasiCompact f :=
  ⟨fun h ↦ ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩

/-- `isSmoothSepFiniteType` contains all identity morphisms. -/
instance instContainsIdentitiesIsSmoothSepFiniteType :
    isSmoothSepFiniteType.{u}.ContainsIdentities where
  id_mem _ := ⟨⟨⟨inferInstance, inferInstance⟩, inferInstance⟩, inferInstance⟩

/-- `isSmoothSepFiniteType` is stable under composition of scheme morphisms. -/
instance instIsStableUnderCompositionIsSmoothSepFiniteType :
    isSmoothSepFiniteType.{u}.IsStableUnderComposition where
  comp_mem _ _ hf hg := by
    have := hf.1.1.1; have := hf.1.1.2; have := hf.1.2; have := hf.2
    have := hg.1.1.1; have := hg.1.1.2; have := hg.1.2; have := hg.2
    exact ⟨⟨⟨inferInstance, inferInstance⟩, inferInstance⟩, inferInstance⟩

/-- `isSmoothSepFiniteType` is a multiplicative morphism property. -/
instance instIsMultiplicativeIsSmoothSepFiniteType :
    isSmoothSepFiniteType.{u}.IsMultiplicative where

/-- `isSmoothSepFiniteType` is stable under arbitrary base change in `Scheme.{u}`. -/
instance instIsStableUnderBaseChangeIsSmoothSepFiniteType :
    isSmoothSepFiniteType.{u}.IsStableUnderBaseChange where
  of_isPullback h hg :=
    ⟨⟨⟨MorphismProperty.of_isPullback (P := @Smooth) h hg.1.1.1,
       MorphismProperty.of_isPullback (P := @IsSeparated) h hg.1.1.2⟩,
      MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) h hg.1.2⟩,
     MorphismProperty.of_isPullback (P := @QuasiCompact) h hg.2⟩

/-- `isSmoothSepFiniteType` respects isomorphisms on both sides. -/
instance instRespectsIsoIsSmoothSepFiniteType :
    isSmoothSepFiniteType.{u}.RespectsIso := inferInstance

/-- The category $\mathrm{Sm}_S$ of smooth, separated schemes of finite type over $S$. -/
def SmoothOver (S : Scheme.{u}) : Type (u + 1) := isSmoothSepFiniteType.Over ⊤ S
deriving Category

/-- Definitional equality identifying `SmoothOver S` with `isSmoothSepFiniteType.Over ⊤ S`. -/
theorem SmoothOver_def (S : Scheme.{u}) : SmoothOver S = isSmoothSepFiniteType.Over ⊤ S := rfl

namespace SmoothOver

/-- The fully faithful forgetful functor $\mathrm{Sm}_S \to \mathrm{Sch}/S$. -/
def forget (S : Scheme.{u}) : SmoothOver S ⥤ Over S :=
  MorphismProperty.Over.forget isSmoothSepFiniteType ⊤ S

/-- Definitional expansion of `SmoothOver.forget S`. -/
theorem forget_def (S : Scheme.{u}) :
    forget S = MorphismProperty.Over.forget isSmoothSepFiniteType ⊤ S := rfl

/-- The composite forgetful functor $\mathrm{Sm}_S \to \mathrm{Sch}/S \to \mathrm{Sch}$. -/
def forgetToScheme (S : Scheme.{u}) : SmoothOver S ⥤ Scheme.{u} := forget S ⋙ Over.forget S

/-- Definitional expansion of `SmoothOver.forgetToScheme S` as `forget S ⋙ Over.forget S`. -/
theorem forgetToScheme_def (S : Scheme.{u}) : forgetToScheme S = forget S ⋙ Over.forget S := rfl

/-- `SmoothOver.forget S` is a full functor. -/
instance instFullForget (S : Scheme.{u}) : (forget S).Full :=
  (MorphismProperty.Comma.forgetFullyFaithful _ _ _).full

/-- `SmoothOver.forget S` is a faithful functor. -/
instance instFaithfulForget (S : Scheme.{u}) : (forget S).Faithful :=
  (MorphismProperty.Comma.forgetFullyFaithful _ _ _).faithful

/-- Build an object of `SmoothOver S` from a smooth, separated, finite-type morphism `f : X ⟶ S`. -/
abbrev mk {S X : Scheme.{u}} (f : X ⟶ S) [Smooth f] [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] : SmoothOver S :=
  MorphismProperty.Over.mk ⊤ f ⟨⟨⟨‹_›, ‹_›⟩, ‹_›⟩, ‹_›⟩

/-- Build a morphism in `SmoothOver S` from a scheme morphism commuting with the structure maps. -/
abbrev homMk {S : Scheme.{u}} {X Y : SmoothOver S}
    (f : ((forget S).obj X).left ⟶ ((forget S).obj Y).left)
    (w : f ≫ ((forget S).obj Y).hom = ((forget S).obj X).hom := by cat_disch) : X ⟶ Y :=
  MorphismProperty.Over.homMk f w

/-- Applying `SmoothOver.forget S` to `SmoothOver.mk f` yields `Over.mk f`. -/
lemma forget_mk {S X : Scheme.{u}} (f : X ⟶ S) [Smooth f] [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] : (forget S).obj (mk f) = Over.mk f := rfl

/-- On objects, `SmoothOver.forgetToScheme S` returns the underlying scheme
`((forget S).obj X).left`. -/
@[simp, grind =]
lemma forgetToScheme_obj {S : Scheme.{u}} (X : SmoothOver S) :
    (forgetToScheme S).obj X = ((forget S).obj X).left := rfl

/-- On morphisms, `SmoothOver.forgetToScheme S` returns the underlying scheme morphism
`((forget S).map f).left`. -/
@[simp, grind =]
lemma forgetToScheme_map {S : Scheme.{u}} {X Y : SmoothOver S} (f : X ⟶ Y) :
    (forgetToScheme S).map f = ((forget S).map f).left := rfl

/-- Every object of `SmoothOver S` has a smooth structure morphism to `S`. -/
instance instSmoothHom (S : Scheme.{u}) (X : SmoothOver S) : Smooth ((forget S).obj X).hom :=
  X.prop.1.1.1

/-- Every object of `SmoothOver S` has a separated structure morphism to `S`. -/
instance instIsSeparatedHom (S : Scheme.{u}) (X : SmoothOver S) :
    IsSeparated ((forget S).obj X).hom := X.prop.1.1.2

/-- Every object of `SmoothOver S` has a locally-of-finite-type structure morphism to `S`. -/
instance instLocallyOfFiniteTypeHom (S : Scheme.{u}) (X : SmoothOver S) :
    LocallyOfFiniteType ((forget S).obj X).hom := X.prop.1.2

/-- Every object of `SmoothOver S` has a quasi-compact structure morphism to `S`. -/
instance instQuasiCompactHom (S : Scheme.{u}) (X : SmoothOver S) :
    QuasiCompact ((forget S).obj X).hom := X.prop.2

/-- Every morphism in `SmoothOver S` is separated on underlying schemes. -/
instance instIsSeparatedLeft {S : Scheme.{u}} {X Y : SmoothOver S} (f : X ⟶ Y) :
    IsSeparated ((forget S).map f).left := by
  have : IsSeparated (((forget S).map f).left ≫ ((forget S).obj Y).hom) := by
    rw [Over.w ((forget S).map f)]; infer_instance
  exact IsSeparated.of_comp ((forget S).map f).left ((forget S).obj Y).hom

/-- Every morphism in `SmoothOver S` is locally of finite type on underlying schemes. -/
instance instLocallyOfFiniteTypeLeft {S : Scheme.{u}} {X Y : SmoothOver S} (f : X ⟶ Y) :
    LocallyOfFiniteType ((forget S).map f).left := by
  have : LocallyOfFiniteType (((forget S).map f).left ≫ ((forget S).obj Y).hom) := by
    rw [Over.w ((forget S).map f)]; infer_instance
  exact locallyOfFiniteType_of_comp ((forget S).map f).left ((forget S).obj Y).hom

/-- Every morphism in `SmoothOver S` is quasi-compact on underlying schemes. -/
instance instQuasiCompactLeft {S : Scheme.{u}} {X Y : SmoothOver S} (f : X ⟶ Y) :
    QuasiCompact ((forget S).map f).left := by
  have : QuasiCompact (((forget S).map f).left ≫ ((forget S).obj Y).hom) := by
    rw [Over.w ((forget S).map f)]; infer_instance
  exact QuasiCompact.of_comp ((forget S).map f).left ((forget S).obj Y).hom

/-- Any morphism `f : X ⟶ Y` in `SmoothOver S` whose underlying scheme morphism is smooth belongs
to `isSmoothSepFiniteType`. -/
theorem isSmoothSepFiniteType_of_smooth_left {S : Scheme.{u}} {X Y : SmoothOver S}
    (f : X ⟶ Y) [Smooth ((forget S).map f).left] :
    isSmoothSepFiniteType ((forget S).map f).left :=
  ⟨⟨⟨‹_›, inferInstance⟩, inferInstance⟩, inferInstance⟩

/-- The base scheme $S$ viewed as the terminal object $\mathrm{id}_S : S \to S$ of
$\mathrm{Sm}_S$. -/
def base (S : Scheme.{u}) : SmoothOver S := mk (𝟙 S)

/-- Definitional expansion of `SmoothOver.base S` as `mk (𝟙 S)`. -/
theorem base_def (S : Scheme.{u}) : base S = mk (𝟙 S) := rfl

/-- `SmoothOver.base S` is terminal in `SmoothOver S`. -/
def isTerminalBase (S : Scheme.{u}) : IsTerminal (base S) :=
  MorphismProperty.Over.mkIdTerminal isSmoothSepFiniteType S

/-- `SmoothOver S` has a terminal object. -/
instance instHasTerminal (S : Scheme.{u}) : HasTerminal (SmoothOver S) :=
  (isTerminalBase S).hasTerminal

/-- `SmoothOver.forget S` creates terminal objects. -/
instance instCreatesTerminalForget (S : Scheme.{u}) :
    CreatesLimitsOfShape (Discrete PEmpty.{1}) (forget S) :=
  inferInstanceAs (CreatesLimitsOfShape (Discrete PEmpty.{1})
    (MorphismProperty.Over.forget isSmoothSepFiniteType ⊤ S))

/-- `SmoothOver.forget S` creates binary products (relative fiber products over $S$). -/
@[instance_reducible]
def createsBinaryProduct {S : Scheme.{u}} (X Y : SmoothOver S) :
    CreatesLimit (pair X Y) (forget S) := by
  have : HasLimit (pair X Y ⋙ forget S) :=
    hasLimit_of_iso (diagramIsoPair (pair X Y ⋙ forget S)).symm
  let limO : Over S := limit (pair X Y ⋙ forget S)
  let fan : BinaryFan ((forget S).obj X) ((forget S).obj Y) :=
    BinaryFan.mk (limit.π (pair X Y ⋙ forget S) ⟨WalkingPair.left⟩)
      (limit.π (pair X Y ⋙ forget S) ⟨WalkingPair.right⟩)
  have hlim' : IsLimit ((Cone.postcompose (diagramIsoPair (pair X Y ⋙ forget S)).hom).obj
      (limit.cone (pair X Y ⋙ forget S))) :=
    (IsLimit.postcomposeHomEquiv (diagramIsoPair (pair X Y ⋙ forget S))
      (limit.cone (pair X Y ⋙ forget S))).symm (limit.isLimit _)
  have hfan : IsLimit fan := IsLimit.ofIsoLimit hlim'
    (Cone.ext (Iso.refl _) (by rintro ⟨_ | _⟩ <;> simp [fan]))
  have hpb : IsPullback fan.fst.left fan.snd.left ((forget S).obj X).hom ((forget S).obj Y).hom :=
    Over.isPullback_of_binaryFan_isLimit fan hfan
  have hprop : isSmoothSepFiniteType limO.hom := by
    rw [← Over.w (limit.π (pair X Y ⋙ forget S) ⟨WalkingPair.left⟩)]
    exact isSmoothSepFiniteType.comp_mem _ _ (MorphismProperty.of_isPullback hpb.flip Y.prop) X.prop
  exact createsLimitOfFullyFaithfulOfIso (⟨limO, hprop⟩ : SmoothOver S) (Iso.refl _)

/-- `SmoothOver S` admits all binary products (fiber products over $S$). -/
instance instHasBinaryProducts (S : Scheme.{u}) : HasBinaryProducts (SmoothOver S) :=
  let _ (X Y : SmoothOver S) : HasLimit (pair X Y) := by
    have : HasLimit (pair X Y ⋙ forget S) :=
      hasLimit_of_iso (diagramIsoPair (pair X Y ⋙ forget S)).symm
    let _ := createsBinaryProduct X Y; exact hasLimit_of_created (pair X Y) (forget S)
  hasBinaryProducts_of_hasLimit_pair (SmoothOver S)

/-- `SmoothOver S` admits all finite products. -/
instance instHasFiniteProducts (S : Scheme.{u}) : HasFiniteProducts (SmoothOver S) :=
  hasFiniteProducts_of_has_binary_and_terminal

/-- `SmoothOver.forget S` creates pullbacks along any morphism `g : Y ⟶ Z` in `SmoothOver S` whose
underlying scheme morphism is smooth (in particular, étale or an open immersion). -/
@[instance_reducible]
def createsPullbackOfSmoothRight {S : Scheme.{u}} {X Y Z : SmoothOver S}
    (f : X ⟶ Z) (g : Y ⟶ Z) [Smooth ((forget S).map g).left] :
    CreatesLimit (cospan f g) (forget S) := by
  let limO : Over S := limit (cospan f g ⋙ forget S)
  have hpb : IsPullback ((limit.π (cospan f g ⋙ forget S) .left).left)
      ((limit.π (cospan f g ⋙ forget S) .right).left)
      ((forget S).map f).left ((forget S).map g).left :=
    IsPullback.of_isLimit_cone (isLimitOfPreserves (Over.forget S) (limit.isLimit _))
  have hprop : isSmoothSepFiniteType limO.hom := by
    rw [← Over.w (limit.π (cospan f g ⋙ forget S) .left)]
    exact isSmoothSepFiniteType.comp_mem _ _
      (MorphismProperty.of_isPullback hpb.flip (isSmoothSepFiniteType_of_smooth_left g)) X.prop
  exact createsLimitOfFullyFaithfulOfIso (⟨limO, hprop⟩ : SmoothOver S) (Iso.refl _)

/-- Pullbacks along smooth right legs exist in `SmoothOver S`. -/
theorem hasPullback_of_smooth_right {S : Scheme.{u}} {X Y Z : SmoothOver S}
    (f : X ⟶ Z) (g : Y ⟶ Z) [Smooth ((forget S).map g).left] : HasPullback f g :=
  let _ := createsPullbackOfSmoothRight f g; hasLimit_of_created (cospan f g) (forget S)

/-- `SmoothOver.forget S` creates pullbacks along any morphism `f : X ⟶ Z` in `SmoothOver S` whose
underlying scheme morphism is smooth. -/
@[instance_reducible]
def createsPullbackOfSmoothLeft {S : Scheme.{u}} {X Y Z : SmoothOver S}
    (f : X ⟶ Z) (g : Y ⟶ Z) [Smooth ((forget S).map f).left] :
    CreatesLimit (cospan f g) (forget S) := by
  let limO : Over S := limit (cospan f g ⋙ forget S)
  have hpb : IsPullback ((limit.π (cospan f g ⋙ forget S) .left).left)
      ((limit.π (cospan f g ⋙ forget S) .right).left)
      ((forget S).map f).left ((forget S).map g).left :=
    IsPullback.of_isLimit_cone (isLimitOfPreserves (Over.forget S) (limit.isLimit _))
  have hprop : isSmoothSepFiniteType limO.hom := by
    rw [← Over.w (limit.π (cospan f g ⋙ forget S) .right)]
    exact isSmoothSepFiniteType.comp_mem _ _
      (MorphismProperty.of_isPullback hpb (isSmoothSepFiniteType_of_smooth_left f)) Y.prop
  exact createsLimitOfFullyFaithfulOfIso (⟨limO, hprop⟩ : SmoothOver S) (Iso.refl _)

/-- Pullbacks along smooth left legs exist in `SmoothOver S`. -/
theorem hasPullback_of_smooth_left {S : Scheme.{u}} {X Y Z : SmoothOver S}
    (f : X ⟶ Z) (g : Y ⟶ Z) [Smooth ((forget S).map f).left] : HasPullback f g :=
  let _ := createsPullbackOfSmoothLeft f g; hasLimit_of_created (cospan f g) (forget S)

/-- Relative affine space $\mathbb{A}^n_S = \mathbb{A}(n; S)$ over $S$ in `SmoothOver S`. -/
def affineSpace (n : Type u) [Finite n] (S : Scheme.{u}) : SmoothOver S := mk (𝔸(n; S) ↘ S)

/-- Definitional expansion of `SmoothOver.affineSpace n S`. -/
theorem affineSpace_def (n : Type u) [Finite n] (S : Scheme.{u}) :
    affineSpace n S = mk (𝔸(n; S) ↘ S) := rfl

/-- The relative affine line $\mathbb{A}^1_S = \mathbb{A}(\mathrm{PUnit}; S)$ in `SmoothOver S`. -/
def affineLine (S : Scheme.{u}) : SmoothOver S := affineSpace PUnit.{u + 1} S

/-- Definitional expansion of `SmoothOver.affineLine S`. -/
theorem affineLine_def (S : Scheme.{u}) : affineLine S = affineSpace PUnit.{u + 1} S := rfl

/-- Any quasi-compact open immersion `j : U ⟶ X` into `X : SmoothOver S` defines an object in
`SmoothOver S`. -/
def openSubscheme {S : Scheme.{u}} (X : SmoothOver S) {U : Scheme.{u}}
    (j : U ⟶ ((forget S).obj X).left) [IsOpenImmersion j] [QuasiCompact j] : SmoothOver S :=
  mk (j ≫ ((forget S).obj X).hom)

/-- The canonical inclusion morphism `openSubscheme X j ⟶ X` in `SmoothOver S`. -/
def openSubschemeι {S : Scheme.{u}} (X : SmoothOver S) {U : Scheme.{u}}
    (j : U ⟶ ((forget S).obj X).left) [IsOpenImmersion j] [QuasiCompact j] :
    openSubscheme X j ⟶ X := homMk j rfl

/-- The relative multiplicative group scheme $\mathbb{G}_{m, S} = D(t) \subseteq \mathbb{A}^1_S$ in
`SmoothOver S`. -/
def multiplicativeGroup (S : Scheme.{u}) : SmoothOver S :=
  have h1 : IsOpenImmersion
      ((𝔸(PUnit.{u + 1}; S)).basicOpen (AffineSpace.coord S PUnit.unit)).ι := inferInstance
  have h2 : QuasiCompact
      ((𝔸(PUnit.{u + 1}; S)).basicOpen (AffineSpace.coord S PUnit.unit)).ι := inferInstance
  @openSubscheme S (affineLine S) _
    ((𝔸(PUnit.{u + 1}; S)).basicOpen (AffineSpace.coord S PUnit.unit)).ι h1 h2

/-- The open immersion $\mathbb{G}_{m, S} \hookrightarrow \mathbb{A}^1_S$ in `SmoothOver S`. -/
def multiplicativeGroupι (S : Scheme.{u}) : multiplicativeGroup S ⟶ affineLine S :=
  have h1 : IsOpenImmersion
      ((𝔸(PUnit.{u + 1}; S)).basicOpen (AffineSpace.coord S PUnit.unit)).ι := inferInstance
  have h2 : QuasiCompact
      ((𝔸(PUnit.{u + 1}; S)).basicOpen (AffineSpace.coord S PUnit.unit)).ι := inferInstance
  @openSubschemeι S (affineLine S) _
    ((𝔸(PUnit.{u + 1}; S)).basicOpen (AffineSpace.coord S PUnit.unit)).ι h1 h2

/-- The projective line $\mathbb{P}^1_R = \mathrm{Proj}\,R[X_0, X_1]$ in
`SmoothOver (Spec (.of R))`. -/
def projectiveLineOverRing (R : Type u) [CommRing R] : SmoothOver (Spec (.of R)) :=
  have : Smooth (TauCeti.AlgebraicGeometry.projectiveLine R ↘ Spec (.of R)) :=
    SmoothOfRelativeDimension.smooth 1 _
  mk (TauCeti.AlgebraicGeometry.projectiveLine R ↘ Spec (.of R))

/-- The relative projective line $\mathbb{P}^1_S = S \times_{\mathrm{Spec}(\mathbb{Z})}
\mathbb{P}^1_{\mathbb{Z}}$ over an arbitrary base scheme $S$ in `SmoothOver S`. -/
def projectiveLine (S : Scheme.{u}) : SmoothOver S :=
  let P1Z := TauCeti.AlgebraicGeometry.projectiveLine (ULift.{u} ℤ)
  let πZ : P1Z ⟶ Spec (.of (ULift.{u} ℤ)) := P1Z ↘ Spec (.of (ULift.{u} ℤ))
  have : IsIso (terminal.from (Spec (.of (ULift.{u} ℤ)))) :=
    isIso_of_isTerminal specULiftZIsTerminal.{u} terminalIsTerminal _
  have hπZ : isSmoothSepFiniteType πZ :=
    ⟨⟨⟨SmoothOfRelativeDimension.smooth 1 πZ, inferInstance⟩, inferInstance⟩, inferInstance⟩
  have hterm : isSmoothSepFiniteType (terminal.from P1Z) := by
    rw [← terminal.comp_from πZ]
    exact isSmoothSepFiniteType.comp_mem _ _ hπZ (isSmoothSepFiniteType.of_isIso _)
  MorphismProperty.Over.mk ⊤ (pullback.fst (terminal.from S) (terminal.from P1Z))
    (MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip hterm)

/-- A family of morphisms `{p_i : U_i ⟶ X}` in `SmoothOver S` is a Nisnevich covering if the
underlying family of scheme morphisms is a Nisnevich covering. -/
def IsNisnevichCovering {S : Scheme.{u}} {X : SmoothOver S} {ι : Type*}
    {U : ι → SmoothOver S} (p : ∀ i, U i ⟶ X) : Prop :=
  TauCeti.AlgebraicGeometry.Scheme.IsNisnevichCovering (fun i ↦ (forgetToScheme S).map (p i))

/-- A family `p` in `SmoothOver S` is a Nisnevich covering if and only if its image under
`SmoothOver.forgetToScheme S` is a Nisnevich covering of schemes. -/
@[grind =]
theorem isNisnevichCovering_iff {S : Scheme.{u}} {X : SmoothOver S} {ι : Type*}
    {U : ι → SmoothOver S} {p : ∀ i, U i ⟶ X} :
    IsNisnevichCovering p ↔ TauCeti.AlgebraicGeometry.Scheme.IsNisnevichCovering
      (fun i ↦ (forgetToScheme S).map (p i)) := Iff.rfl

/-- **Field-point lifting criterion in `SmoothOver S`.** A family `{p_i : U_i ⟶ X}` in
`SmoothOver S` is a Nisnevich covering if and only if each underlying morphism is étale and every
field-valued point `g : Spec (.of F) ⟶ X` lifts to some `U_i`. -/
theorem isNisnevichCovering_iff_forall_field_lift {S : Scheme.{u}} {X : SmoothOver S} {ι : Type*}
    {U : ι → SmoothOver S} (p : ∀ i, U i ⟶ X) :
    IsNisnevichCovering p ↔ (∀ i, Etale ((forgetToScheme S).map (p i))) ∧
      ∀ (F : Type u) [Field F] (g : Spec (.of F) ⟶ (forgetToScheme S).obj X),
        ∃ (i : ι) (g' : Spec (.of F) ⟶ (forgetToScheme S).obj (U i)),
          g' ≫ (forgetToScheme S).map (p i) = g :=
  TauCeti.AlgebraicGeometry.Scheme.isNisnevichCovering_iff_forall_field_lift _

/-- Every Zariski open cover in `SmoothOver S` is a Nisnevich covering in `SmoothOver S`. -/
theorem isNisnevichCovering_of_zariski {S : Scheme.{u}} {X : SmoothOver S} {ι : Type*}
    {U : ι → SmoothOver S} {p : ∀ i, U i ⟶ X}
    (hp : Presieve.ofArrows (fun i ↦ (forgetToScheme S).obj (U i))
      (fun i ↦ (forgetToScheme S).map (p i)) ∈
        Scheme.zariskiPrecoverage ((forgetToScheme S).obj X)) :
    IsNisnevichCovering p :=
  TauCeti.AlgebraicGeometry.Scheme.isNisnevichCovering_of_zariski hp

/-- The Nisnevich precoverage on `SmoothOver S`, pulled back along `SmoothOver.forgetToScheme S`. -/
def smoothNisnevichPrecoverage (S : Scheme.{u}) : Precoverage (SmoothOver S) :=
  nisnevichPrecoverage.comap (forgetToScheme S)

/-- Definitional expansion of `SmoothOver.smoothNisnevichPrecoverage S`. -/
theorem smoothNisnevichPrecoverage_def (S : Scheme.{u}) :
    smoothNisnevichPrecoverage S = nisnevichPrecoverage.comap (forgetToScheme S) := rfl

/-- A presieve `Presieve.ofArrows U p` belongs to `smoothNisnevichPrecoverage S X` if and only if
`p` is a Nisnevich covering in `SmoothOver S`. -/
@[simp, grind =]
theorem ofArrows_mem_smoothNisnevichPrecoverage_iff {S : Scheme.{u}} {X : SmoothOver S}
    {ι : Type*} {U : ι → SmoothOver S} {p : ∀ i, U i ⟶ X} :
    Presieve.ofArrows U p ∈ smoothNisnevichPrecoverage S X ↔ IsNisnevichCovering p := by
  rw [smoothNisnevichPrecoverage, Precoverage.mem_comap_iff, Presieve.map_ofArrows,
    ofArrows_mem_nisnevichPrecoverage_iff, isNisnevichCovering_iff]

/-- `smoothNisnevichPrecoverage S` contains all isomorphisms in `SmoothOver S`. -/
instance instHasIsosSmoothNisnevichPrecoverage (S : Scheme.{u}) :
    (smoothNisnevichPrecoverage S).HasIsos := by
  dsimp [smoothNisnevichPrecoverage]; infer_instance

/-- `smoothNisnevichPrecoverage S` is stable under composition in `SmoothOver S`. -/
instance instIsStableUnderCompSmoothNisnevichPrecoverage (S : Scheme.{u}) :
    (smoothNisnevichPrecoverage S).IsStableUnderComposition := by
  dsimp [smoothNisnevichPrecoverage]; infer_instance

/-- `smoothNisnevichPrecoverage S` admits pullbacks along arbitrary morphisms in `SmoothOver S`. -/
instance instHasPullbacksSmoothNisnevichPrecoverage (S : Scheme.{u}) :
    (smoothNisnevichPrecoverage S).HasPullbacks where
  hasPullbacks_of_mem {X Y R} f hR := ⟨fun {Z g} hg ↦ by
    have : Etale ((forget S).map g).left :=
      (mem_nisnevichPrecoverage_iff.mp hR).1 ((forgetToScheme S).map g) (R.map_map hg)
    exact hasPullback_of_smooth_left g f⟩

/-- `smoothNisnevichPrecoverage S` is stable under base change in `SmoothOver S`. -/
instance instIsStableUnderBaseChangeSmoothNisnevichPrecoverage (S : Scheme.{u}) :
    (smoothNisnevichPrecoverage S).IsStableUnderBaseChange where
  mem_coverings_of_isPullback {ι} Z X f hf Y g P p₁ p₂ h := by
    rw [ofArrows_mem_smoothNisnevichPrecoverage_iff, isNisnevichCovering_iff] at hf ⊢
    refine hf.of_isPullback ((forgetToScheme S).map g)
      (fun i ↦ (forgetToScheme S).map (p₁ i)) (fun i ↦ (forgetToScheme S).map (p₂ i)) fun i ↦ ?_
    have : Etale ((forget S).map (f i)).left := hf.etale i
    let _ := createsPullbackOfSmoothRight g (f i)
    have : PreservesLimit (cospan g (f i)) (forgetToScheme S) := by
      dsimp [forgetToScheme]; exact Limits.comp_preservesLimit (forget S) (Over.forget S)
    exact Functor.map_isPullback (forgetToScheme S) (h i)

/-- `SmoothOver.forget S` preserves pairwise pullbacks of smooth Nisnevich coverings. -/
instance instPullbacksPreservedByForget (S : Scheme.{u}) :
    (smoothNisnevichPrecoverage S).PullbacksPreservedBy (forget S) where
  preservesPairwisePullbacks_of_mem {X R} hR := ⟨fun {Y₁ Y₂ f₁ f₂} _ hf₂ ↦ by
    have : Etale ((forget S).map f₂).left :=
      (mem_nisnevichPrecoverage_iff.mp hR).1 ((forgetToScheme S).map f₂) (R.map_map hf₂)
    let _ := createsPullbackOfSmoothRight f₁ f₂
    infer_instance⟩

/-- `SmoothOver.forgetToScheme S` preserves pairwise pullbacks of smooth Nisnevich coverings. -/
instance instPullbacksPreservedByForgetToScheme (S : Scheme.{u}) :
    (smoothNisnevichPrecoverage S).PullbacksPreservedBy (forgetToScheme S) where
  preservesPairwisePullbacks_of_mem {X R} hR := ⟨fun {Y₁ Y₂ f₁ f₂} _ hf₂ ↦ by
    have : Etale ((forget S).map f₂).left :=
      (mem_nisnevichPrecoverage_iff.mp hR).1 ((forgetToScheme S).map f₂) (R.map_map hf₂)
    let _ := createsPullbackOfSmoothRight f₁ f₂
    dsimp [forgetToScheme]; exact Limits.comp_preservesLimit (forget S) (Over.forget S)⟩

/-- The smooth Nisnevich Grothendieck topology $\tau_{\mathrm{Nis}}$ on $\mathrm{Sm}_S$. -/
def smoothNisnevichTopology (S : Scheme.{u}) : GrothendieckTopology (SmoothOver S) :=
  (smoothNisnevichPrecoverage S).toGrothendieck

/-- Definitional expansion of `SmoothOver.smoothNisnevichTopology S`. -/
theorem smoothNisnevichTopology_def (S : Scheme.{u}) :
    smoothNisnevichTopology S = (smoothNisnevichPrecoverage S).toGrothendieck := rfl

/-- `SmoothOver.forget S` is continuous from `(SmoothOver S, smoothNisnevichTopology S)` to
`(Over S, nisnevichTopology.over S)`. -/
instance instIsContinuousForget (S : Scheme.{u}) :
    (forget S).IsContinuous (smoothNisnevichTopology S) (nisnevichTopology.over S) := by
  rw [over_toGrothendieck_eq_toGrothendieck_comap_forget]
  exact Functor.isContinuous_toGrothendieck_of_pullbacksPreservedBy (forget S)
    (smoothNisnevichPrecoverage S) (nisnevichPrecoverage.comap (Over.forget S))
    (by rw [← Precoverage.comap_comp]; exact le_rfl)

/-- `SmoothOver.forgetToScheme S` is continuous from `(SmoothOver S, smoothNisnevichTopology S)`
to `(Scheme.{u}, nisnevichTopology)`. -/
instance instIsContinuousForgetToScheme (S : Scheme.{u}) :
    (forgetToScheme S).IsContinuous (smoothNisnevichTopology S) nisnevichTopology :=
  Functor.isContinuous_toGrothendieck_of_pullbacksPreservedBy (forgetToScheme S)
    (smoothNisnevichPrecoverage S) nisnevichPrecoverage le_rfl

/-- `SmoothOver.forgetToScheme S` is cover-preserving from `smoothNisnevichTopology S` to
`nisnevichTopology`. -/
theorem coverPreserving_forgetToScheme (S : Scheme.{u}) :
    CoverPreserving (smoothNisnevichTopology S) nisnevichTopology (forgetToScheme S) where
  cover_preserve {X R} hR := by
    rw [smoothNisnevichTopology,
      Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hR
    obtain ⟨T, hT, hle⟩ := hR
    exact mem_nisnevichTopology_iff.mpr ⟨T.map (forgetToScheme S), hT, fun Y g ⟨hf⟩ ↦
      ⟨_, _, 𝟙 _, hle _ _ hf, (Category.id_comp _).symm⟩⟩

/-- The smooth Nisnevich topology on `SmoothOver S` is subcanonical. -/
instance instSubcanonicalSmoothNisnevichTopology (S : Scheme.{u}) :
    (smoothNisnevichTopology S).Subcanonical :=
  GrothendieckTopology.subcanonical_of_full_of_faithful (forget S)
    (smoothNisnevichTopology S) (nisnevichTopology.over S)

/-- A sieve `R` on `X : SmoothOver S` belongs to `smoothNisnevichTopology S X` if and only if `R`
contains a Nisnevich covering family `{p_i : U_i ⟶ X}` in `SmoothOver S`. -/
theorem mem_smoothNisnevichTopology_iff {S : Scheme.{u}} {X : SmoothOver S} {R : Sieve X} :
    R ∈ smoothNisnevichTopology S X ↔
      ∃ (ι : Type (u + 1)) (U : ι → SmoothOver S) (p : ∀ i, U i ⟶ X),
        IsNisnevichCovering p ∧ Sieve.ofArrows U p ≤ R := by
  rw [smoothNisnevichTopology, Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition]
  refine ⟨fun ⟨T, hT, hle⟩ ↦ ?_, fun ⟨ι, U, p, hp, hle⟩ ↦
    ⟨Presieve.ofArrows U p, ofArrows_mem_smoothNisnevichPrecoverage_iff.mpr hp,
      (Sieve.generate_le_iff _ _).mp hle⟩⟩
  obtain ⟨ι, U, p, rfl⟩ := T.exists_eq_ofArrows
  exact ⟨ι, U, p, ofArrows_mem_smoothNisnevichPrecoverage_iff.mp hT,
    (Sieve.generate_le_iff _ _).mpr hle⟩

/-- A family of étale morphisms `{p_i : U_i ⟶ X}` in `SmoothOver S` generates a covering sieve of
`smoothNisnevichTopology S` if and only if it is a Nisnevich covering. -/
@[simp, grind =]
theorem ofArrows_mem_smoothNisnevichTopology_iff {S : Scheme.{u}} {X : SmoothOver S}
    {ι : Type*} {U : ι → SmoothOver S} (p : ∀ i, U i ⟶ X)
    [∀ i, Etale ((forgetToScheme S).map (p i))] :
    Sieve.ofArrows U p ∈ smoothNisnevichTopology S X ↔ IsNisnevichCovering p := by
  refine ⟨fun h ↦ ?_, fun hp ↦ Precoverage.generate_mem_toGrothendieck
    (ofArrows_mem_smoothNisnevichPrecoverage_iff.mpr hp)⟩
  have h' := (coverPreserving_forgetToScheme S).cover_preserve h
  rw [Sieve.functorPushforward_ofArrows, mem_nisnevichTopology_iff] at h'
  obtain ⟨T, hT, hle⟩ := h'
  refine ⟨fun i ↦ inferInstance, fun x ↦ ?_⟩
  obtain ⟨Y, g, hg, y, rfl, hiso⟩ := (mem_nisnevichPrecoverage_iff.mp hT).2 x
  obtain ⟨V, k, _, ⟨i⟩, rfl⟩ := hle _ g hg
  exact ⟨i, k y, rfl, @Scheme.Hom.isIso_residueFieldMap_of_comp _ _ _ k _ y hiso⟩

end SmoothOver

end AlgebraicGeometry
