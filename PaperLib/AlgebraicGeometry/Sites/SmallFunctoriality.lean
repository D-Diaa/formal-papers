module

public import PaperLib.AlgebraicGeometry.Sites.SmallNisnevich
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import TauCeti.AlgebraicGeometry.Sites.Etale.TopologicalInvariance
public import TauCeti.CategoryTheory.Sites.Pullback

import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
import Mathlib.CategoryTheory.Sites.Point.Comap
import TauCeti.RingTheory.Etale.AdjoinRoot

/-!
# Base Change Functoriality and Localization of Small Étale and Nisnevich Sites

This module develops base-change functoriality for small étale and Nisnevich sites along arbitrary
scheme morphisms, constructs the direct and inverse image functors with their adjunctions, stalk
compatibilities, and left-exactness, and proves the slice localization equivalence for étale
$X$-schemes $U = (U_0 \to X)$:

1. **Base-change functoriality**: `hasSheafCompose_smallEtaleTopology` and
   `hasSheafCompose_smallNisnevichTopology` transport `HasSheafCompose` from `S.AffineEtale`;
   `f.smallEtaleBaseChange` preserves finite limits, is representably flat, cover-preserving, and
   continuous for both topologies, with `smallEtaleBaseChangeId` and `smallEtaleBaseChangeComp`.
2. **Direct/inverse image, stalks, and exactness**: `f.smallEtalePushforward A` and
   `f.smallNisnevichPushforward A` admit left adjoints `f.smallEtalePullback A` and
   `f.smallNisnevichPullback A` under `u`-small (co)limits and weak sheafification, commute with
   geometric and Henselian stalks, and preserve finite limits for concrete categories `A` with
   `AB5OfSize.{u, u} A`, finite limits, and `u`-small products and colimits whose forgetful functor
   preserves `u`-small limits and filtered colimits and reflects isomorphisms (including `Type u`
   and `AddCommGrpCat.{u}`).
3. **Étale slice localization and witnesses**: `etaleLocalizationEquiv U : U.left.Etale ≌ Over U`
   is a dense-subsite equivalence in both directions for both topologies, inducing
   `etaleSliceSheafEquiv U A` and `nisnevichSliceSheafEquiv U A`. Over `ℚ`, base change along
   `𝟙 (Spec (.of ℚ))` is full while base change along `Spec (ℚ[X]/(X^2 + 1)) ⟶ Spec ℚ` is not.

## Main declarations

- `Scheme.hasSheafCompose_smallEtaleTopology`, `Scheme.hasSheafCompose_smallNisnevichTopology`
- `Hom.smallEtaleBaseChangeId`, `Hom.smallEtaleBaseChangeComp`, `Hom.smallEtalePushforward`,
  `Hom.smallNisnevichPushforward`, `Hom.smallEtalePullback`, `Hom.smallNisnevichPullback`
- `Hom.smallEtalePullbackStalkIso`, `Hom.smallNisnevichPullbackStalkIso`,
  `Scheme.etaleLocalizationEquiv`, `Scheme.etaleSliceSheafEquiv`, `Scheme.nisnevichSliceSheafEquiv`
-/

public noncomputable section

open CategoryTheory Limits MorphismProperty Opposite

universe u w u'

namespace AlgebraicGeometry.Scheme

/-! ### 1. Sheaf Postcomposition on Small Étale and Small Nisnevich Sites -/

section SheafCompose

variable {A : Type*} [Category* A] {B : Type*} [Category* B]

private def preOneHypercoverMulticospanComp {C : Type*} [Category* C] {S : C}
    (F : A ⥤ B) (E : PreOneHypercover.{u} S) (P : Cᵒᵖ ⥤ A) :
    (E.multicospanIndex (P ⋙ F)).multicospan ≅ (E.multicospanIndex P).multicospan ⋙ F :=
  NatIso.ofComponents
    (fun | .left a => Iso.refl (F.obj (P.obj (op (E.X a))))
         | .right b => Iso.refl (F.obj (P.obj (op (E.Y b.2)))))
    (by
      rintro (a | b) (a | b) (f | f | f)
      · change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ F.map (𝟙 _); rw [F.map_id]
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
      · change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ F.map (𝟙 _); rw [F.map_id])

private def preOneHypercoverMapMultifork {C : Type*} [Category* C] {S : C}
    (F : A ⥤ B) (E : PreOneHypercover.{u} S) (P : Cᵒᵖ ⥤ A) : F.mapCone (E.multifork P) ≅
      (Cone.postcompose (preOneHypercoverMulticospanComp F E P).hom).obj (E.multifork (P ⋙ F)) :=
  Cone.ext (Iso.refl (F.obj (P.obj (op S)))) (by
    rintro (a | b)
    · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · change F.map (P.map _ ≫ P.map _) = 𝟙 _ ≫ (F.map _ ≫ F.map _) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id, F.map_comp])

private lemma hasSheafCompose_of_essentiallySmall_oneHypercoverDense
    {C : Type*} [Category* C] [EssentiallySmall.{u} C] {D : Type*} [Category* D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) (G : C ⥤ D)
    [G.IsDenseSubsite J K] [G.IsOneHypercoverDense.{u} J K]
    (F : A ⥤ B) [PreservesLimitsOfSize.{u, u} F] : K.HasSheafCompose F := by
  let e := equivSmallModel.{u} C
  let J₀ := e.inverse.inducedTopology J
  have : J₀.HasSheafCompose F := ⟨fun P hP ↦ Presheaf.isSheaf_comp_of_isSheaf J₀ P F hP⟩
  have : J.HasSheafCompose F := e.hasSheafCompose J J₀ F
  refine ⟨fun P hP ↦ ?_⟩
  let d := fun X ↦ G.oneHypercoverDenseData J K X
  rw [Functor.OneHypercoverDenseData.isSheaf_iff d] at hP ⊢
  refine ⟨GrothendieckTopology.HasSheafCompose.isSheaf (J := J) (F := F) _ hP.1, fun X ↦ ?_⟩
  obtain ⟨hlim⟩ := hP.2 X
  exact ⟨IsLimit.postcomposeHomEquiv (preOneHypercoverMulticospanComp F (d X).toPreOneHypercover P)
    _ (IsLimit.ofIsoLimit (isLimitOfPreserves F hlim)
      (preOneHypercoverMapMultifork F (d X).toPreOneHypercover P))⟩

/-- Functors preserving `u`-small limits preserve sheaves on `S.smallEtaleTopology`. -/
theorem hasSheafCompose_smallEtaleTopology (S : Scheme.{u}) (G : A ⥤ B)
    [PreservesLimitsOfSize.{u, u} G] : S.smallEtaleTopology.HasSheafCompose G :=
  hasSheafCompose_of_essentiallySmall_oneHypercoverDense
    (AffineEtale.topology S) S.smallEtaleTopology (AffineEtale.Spec S) G

/-- Functors preserving `u`-small limits preserve sheaves on `S.smallNisnevichTopology`. -/
theorem hasSheafCompose_smallNisnevichTopology (S : Scheme.{u}) (G : A ⥤ B)
    [PreservesLimitsOfSize.{u, u} G] : S.smallNisnevichTopology.HasSheafCompose G :=
  hasSheafCompose_of_essentiallySmall_oneHypercoverDense
    (AffineEtale.nisnevichTopology S) S.smallNisnevichTopology (AffineEtale.Spec S) G

end SheafCompose

/-! ### 2. Base-Change Site Functoriality -/

namespace Hom

section BaseChangeSite

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- `f.smallEtaleBaseChange : Y.Etale ⥤ X.Etale` preserves all finite limits. -/
instance instPreservesFiniteLimitsSmallEtaleBaseChange :
    PreservesFiniteLimits f.smallEtaleBaseChange := by
  have := preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0}
    (CategoryTheory.Over.pullback f) (fun _ _ _ ↦ inferInstance)
  have := comp_preservesFiniteLimits (Etale.forget Y) (CategoryTheory.Over.pullback f)
  have := preservesFiniteLimits_of_natIso f.smallEtaleBaseChangeCompForgetIso.symm
  exact preservesFiniteLimits_of_reflects_of_preserves f.smallEtaleBaseChange (Etale.forget X)

/-- The base-change functor `f.smallEtaleBaseChange : Y.Etale ⥤ X.Etale` is representably flat. -/
instance instRepresentablyFlatSmallEtaleBaseChange :
    RepresentablyFlat f.smallEtaleBaseChange :=
  flat_of_preservesFiniteLimits f.smallEtaleBaseChange

private lemma isPullback_overPullback_map {U V : CategoryTheory.Over Y} (h : V ⟶ U) :
    IsPullback ((CategoryTheory.Over.pullback f).map h).left
      (pullback.fst V.hom f) (pullback.fst U.hom f) h.left := by
  have hcomm : ((CategoryTheory.Over.pullback f).map h).left ≫ pullback.fst U.hom f =
      pullback.fst V.hom f ≫ h.left := by
    dsimp [CategoryTheory.Over.pullback]; exact pullback.lift_fst _ _ _
  have hsnd : ((CategoryTheory.Over.pullback f).map h).left ≫ pullback.snd U.hom f =
      pullback.snd V.hom f := by
    dsimp [CategoryTheory.Over.pullback]; exact pullback.lift_snd _ _ _
  have htot : IsPullback (pullback.fst V.hom f)
      (((CategoryTheory.Over.pullback f).map h).left ≫ pullback.snd U.hom f)
      (h.left ≫ U.hom) f := by
    rw [hsnd, CategoryTheory.Over.w h]; exact IsPullback.of_hasPullback V.hom f
  exact (IsPullback.of_bot htot hcomm.symm (IsPullback.of_hasPullback U.hom f)).flip

private def baseChangeObjPullbackIso (U : Y.Etale) :
    ((Etale.forget X).obj (f.smallEtaleBaseChange.obj U)).left ≅
      pullback ((Etale.forget Y).obj U).hom f :=
  CategoryTheory.Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U)

private lemma isPullback_smallEtaleBaseChange_map {U V : Y.Etale} (h : V ⟶ U) :
    IsPullback (f.smallEtaleBaseChange.map h).left
      ((baseChangeObjPullbackIso f V).hom ≫ pullback.fst ((Etale.forget Y).obj V).hom f)
      ((baseChangeObjPullbackIso f U).hom ≫ pullback.fst ((Etale.forget Y).obj U).hom f)
      h.left := by
  let eV := baseChangeObjPullbackIso f V
  let eU := baseChangeObjPullbackIso f U
  let k := ((CategoryTheory.Over.pullback f).map ((Etale.forget Y).map h)).left
  let m := ((Etale.forget X).map (f.smallEtaleBaseChange.map h)).left
  have hnat : m ≫ eU.hom = eV.hom ≫ k :=
    congrArg CommaMorphism.left (f.smallEtaleBaseChangeCompForgetIso.hom.naturality h)
  have htop : k ≫ eU.inv = eV.inv ≫ m := by
    rw [← cancel_epi eV.hom, ← Category.assoc, ← hnat, Category.assoc,
      eV.hom_inv_id_assoc, eU.hom_inv_id, Category.comp_id]
  exact IsPullback.of_iso (isPullback_overPullback_map f ((Etale.forget Y).map h)) eV.symm eU.symm
    (Iso.refl ((Etale.forget Y).obj V).left) (Iso.refl ((Etale.forget Y).obj U).left)
    htop (eV.inv_hom_id_assoc _).symm (eU.inv_hom_id_assoc _).symm (Category.comp_id _)

/-- `f.smallEtaleBaseChange` is cover-preserving for the small étale topologies. -/
theorem coverPreserving_smallEtaleBaseChange_etale :
    CoverPreserving Y.smallEtaleTopology X.smallEtaleTopology f.smallEtaleBaseChange where
  cover_preserve {U S} hS := by
    obtain ⟨α, W, h, rfl⟩ := S.exists_eq_ofArrows
    rw [Sieve.functorPushforward_ofArrows]
    rw [ofArrows_mem_smallEtaleTopology_iff] at hS ⊢
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    let pU := (baseChangeObjPullbackIso f U).hom ≫ pullback.fst ((Etale.forget Y).obj U).hom f
    have hmem : pU x ∈ (Set.univ : Set U.left) := Set.mem_univ _
    rw [← hS] at hmem
    obtain ⟨_, ⟨i, rfl⟩, w, hw⟩ := hmem
    obtain ⟨z, hz₁, -⟩ := exists_preimage_of_isPullback
      (isPullback_smallEtaleBaseChange_map f (h i)) x w hw.symm
    exact ⟨i, z, hz₁⟩

/-- `f.smallEtaleBaseChange` is continuous for the small étale topologies. -/
instance instIsContinuousSmallEtaleBaseChangeEtale :
    f.smallEtaleBaseChange.IsContinuous Y.smallEtaleTopology X.smallEtaleTopology :=
  Functor.isContinuous_of_coverPreserving
    (compatiblePreservingOfFlat X.smallEtaleTopology f.smallEtaleBaseChange)
    f.coverPreserving_smallEtaleBaseChange_etale

/-- `f.smallEtaleBaseChange` is cover-preserving for the small Nisnevich topologies. -/
theorem coverPreserving_smallEtaleBaseChange_nisnevich :
    CoverPreserving Y.smallNisnevichTopology X.smallNisnevichTopology f.smallEtaleBaseChange where
  cover_preserve {U S} hS := by
    rw [mem_smallNisnevichTopology_iff] at hS ⊢
    obtain ⟨ι, W, h, hh, hle⟩ := hS
    refine ⟨ι, fun i ↦ f.smallEtaleBaseChange.obj (W i),
      fun i ↦ f.smallEtaleBaseChange.map (h i), ?_, ?_⟩
    · exact hh.of_isPullback ((baseChangeObjPullbackIso f U).hom ≫
          pullback.fst ((Etale.forget Y).obj U).hom f) _ _
        fun i ↦ isPullback_smallEtaleBaseChange_map f (h i)
    · rw [← Sieve.functorPushforward_ofArrows]; exact Sieve.functorPushforward_monotone _ _ hle

/-- `f.smallEtaleBaseChange` is continuous for the small Nisnevich topologies. -/
instance instIsContinuousSmallEtaleBaseChangeNisnevich :
    f.smallEtaleBaseChange.IsContinuous Y.smallNisnevichTopology X.smallNisnevichTopology :=
  Functor.isContinuous_of_coverPreserving
    (compatiblePreservingOfFlat X.smallNisnevichTopology f.smallEtaleBaseChange)
    f.coverPreserving_smallEtaleBaseChange_nisnevich

end BaseChangeSite

/-- Base change along `𝟙 X` on the small étale site is canonically isomorphic to `𝟭 X.Etale`. -/
def smallEtaleBaseChangeId (X : Scheme.{u}) : smallEtaleBaseChange (𝟙 X) ≅ 𝟭 X.Etale :=
  ((Etale.forgetFullyFaithful X).whiskeringRight X.Etale).preimageIso
    ((smallEtaleBaseChangeCompForgetIso (𝟙 X)) ≪≫
      Functor.isoWhiskerLeft (Etale.forget X) CategoryTheory.Over.pullbackId ≪≫
      Functor.rightUnitor (Etale.forget X) ≪≫ (Functor.leftUnitor (Etale.forget X)).symm)

section BaseChangeComp

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- Base change along `f ≫ g` is naturally isomorphic to
`g.smallEtaleBaseChange ⋙ f.smallEtaleBaseChange` on small étale categories. -/
def smallEtaleBaseChangeComp :
    smallEtaleBaseChange (f ≫ g) ≅ g.smallEtaleBaseChange ⋙ f.smallEtaleBaseChange :=
  ((Etale.forgetFullyFaithful X).whiskeringRight Z.Etale).preimageIso
    ((smallEtaleBaseChangeCompForgetIso (f ≫ g)) ≪≫
      Functor.isoWhiskerLeft (Etale.forget Z) (CategoryTheory.Over.pullbackComp f g) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (smallEtaleBaseChangeCompForgetIso g).symm _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (smallEtaleBaseChangeCompForgetIso f).symm ≪≫
      (Functor.associator _ _ _).symm)

end BaseChangeComp

/-! ### 3. Direct and Inverse Image Functors, Stalk Compatibility, and Left-Exactness -/

section PushforwardPullback

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

section DirectImage

variable (A : Type u') [Category.{w} A]

/-- The direct-image functor `f_*^ét` along `f : X ⟶ Y` on small étale sheaves. -/
@[expose] def smallEtalePushforward : Sheaf X.smallEtaleTopology A ⥤ Sheaf Y.smallEtaleTopology A :=
  f.smallEtaleBaseChange.sheafPushforwardContinuous A Y.smallEtaleTopology X.smallEtaleTopology

/-- Definitional expansion of `smallEtalePushforward`. -/
theorem smallEtalePushforward_def : f.smallEtalePushforward A =
    f.smallEtaleBaseChange.sheafPushforwardContinuous A Y.smallEtaleTopology
      X.smallEtaleTopology := rfl

/-- Evaluating `f.smallEtalePushforward A` on a sheaf `F` at `U` restricts along base change. -/
@[simp, grind =] lemma smallEtalePushforward_obj_obj (F : Sheaf X.smallEtaleTopology A)
    (U : Y.Etaleᵒᵖ) : ((f.smallEtalePushforward A).obj F).obj.obj U =
      F.obj.obj (op (f.smallEtaleBaseChange.obj U.unop)) := rfl

/-- Restriction maps of `(f.smallEtalePushforward A).obj F` are pulled back along base change. -/
@[simp, grind =] lemma smallEtalePushforward_obj_map (F : Sheaf X.smallEtaleTopology A)
    {U V : Y.Etaleᵒᵖ} (φ : U ⟶ V) : ((f.smallEtalePushforward A).obj F).obj.map φ =
      F.obj.map (f.smallEtaleBaseChange.map φ.unop).op := rfl

/-- Component at `U` of `(f.smallEtalePushforward A).map η` evaluates `η` on the base change. -/
@[simp, grind =] lemma smallEtalePushforward_map_hom_app {F G : Sheaf X.smallEtaleTopology A}
    (η : F ⟶ G) (U : Y.Etaleᵒᵖ) : ((f.smallEtalePushforward A).map η).hom.app U =
      η.hom.app (op (f.smallEtaleBaseChange.obj U.unop)) := rfl

/-- The direct-image functor `f_*^Nis` along `f : X ⟶ Y` on small Nisnevich sheaves. -/
@[expose] def smallNisnevichPushforward :
    Sheaf X.smallNisnevichTopology A ⥤ Sheaf Y.smallNisnevichTopology A :=
  f.smallEtaleBaseChange.sheafPushforwardContinuous A
    Y.smallNisnevichTopology X.smallNisnevichTopology

/-- Definitional expansion of `smallNisnevichPushforward`. -/
theorem smallNisnevichPushforward_def : f.smallNisnevichPushforward A =
    f.smallEtaleBaseChange.sheafPushforwardContinuous A Y.smallNisnevichTopology
      X.smallNisnevichTopology := rfl

/-- Evaluating `f.smallNisnevichPushforward A` on `F` at `U` restricts along base change. -/
@[simp, grind =] lemma smallNisnevichPushforward_obj_obj (F : Sheaf X.smallNisnevichTopology A)
    (U : Y.Etaleᵒᵖ) : ((f.smallNisnevichPushforward A).obj F).obj.obj U =
      F.obj.obj (op (f.smallEtaleBaseChange.obj U.unop)) := rfl

/-- Restriction maps of `(f.smallNisnevichPushforward A).obj F` pull back along base change. -/
@[simp, grind =] lemma smallNisnevichPushforward_obj_map (F : Sheaf X.smallNisnevichTopology A)
    {U V : Y.Etaleᵒᵖ} (φ : U ⟶ V) : ((f.smallNisnevichPushforward A).obj F).obj.map φ =
      F.obj.map (f.smallEtaleBaseChange.map φ.unop).op := rfl

/-- Component at `U` of `(f.smallNisnevichPushforward A).map η` evaluates `η` on base change. -/
@[simp, grind =] lemma smallNisnevichPushforward_map_hom_app
    {F G : Sheaf X.smallNisnevichTopology A} (η : F ⟶ G) (U : Y.Etaleᵒᵖ) :
    ((f.smallNisnevichPushforward A).map η).hom.app U =
      η.hom.app (op (f.smallEtaleBaseChange.obj U.unop)) := rfl

end DirectImage

private instance instHasPointwiseLeftKanExtensionSpecCompBaseChange
    {A : Type u'} [Category.{w} A] [HasColimitsOfSize.{u, u} A] (P : Y.AffineEtaleᵒᵖ ⥤ A) :
    (AffineEtale.Spec Y ⋙ f.smallEtaleBaseChange).op.HasPointwiseLeftKanExtension P := fun U ↦
  have : HasColimitsOfShape
      (CostructuredArrow (AffineEtale.Spec Y ⋙ f.smallEtaleBaseChange).op U) A :=
    hasColimitsOfShape_of_essentiallySmall.{u} _ _
  inferInstance

private lemma isRightAdjoint_pushforward_of_oneHypercoverDense
    (J₀ : GrothendieckTopology Y.AffineEtale) (J : GrothendieckTopology Y.Etale)
    (K : GrothendieckTopology X.Etale) [(AffineEtale.Spec Y).IsDenseSubsite J₀ J]
    [(AffineEtale.Spec Y).IsOneHypercoverDense.{u} J₀ J] [f.smallEtaleBaseChange.IsContinuous J K]
    (A : Type u') [Category.{w} A] [HasLimitsOfSize.{u, u} A] [HasColimitsOfSize.{u, u} A]
    [HasWeakSheafify K A] :
    (f.smallEtaleBaseChange.sheafPushforwardContinuous A J K).IsRightAdjoint := by
  have := Functor.isContinuous_comp (AffineEtale.Spec Y) f.smallEtaleBaseChange J₀ J K
  have := Functor.isEquivalence_of_isOneHypercoverDense (AffineEtale.Spec Y) J₀ J A
  exact (Functor.isRightAdjoint_comp_iff_left
    (f.smallEtaleBaseChange.sheafPushforwardContinuous A J K)
    ((AffineEtale.Spec Y).sheafPushforwardContinuous A J₀ J)).mp
    (inferInstanceAs (((AffineEtale.Spec Y ⋙ f.smallEtaleBaseChange).sheafPushforwardContinuous A
      J₀ K).IsRightAdjoint))

/-- `f.smallEtalePushforward A` is a right adjoint under `u`-small (co)limits and weak
sheafification on `X`. -/
instance instIsRightAdjointSmallEtalePushforward
    (A : Type u') [Category.{w} A] [HasLimitsOfSize.{u, u} A]
    [HasColimitsOfSize.{u, u} A] [HasWeakSheafify X.smallEtaleTopology A] :
    (f.smallEtalePushforward A).IsRightAdjoint :=
  isRightAdjoint_pushforward_of_oneHypercoverDense f
    (AffineEtale.topology Y) Y.smallEtaleTopology X.smallEtaleTopology A

/-- `f.smallNisnevichPushforward A` is a right adjoint under `u`-small (co)limits and weak
sheafification on `X`. -/
instance instIsRightAdjointSmallNisnevichPushforward
    (A : Type u') [Category.{w} A] [HasLimitsOfSize.{u, u} A]
    [HasColimitsOfSize.{u, u} A] [HasWeakSheafify X.smallNisnevichTopology A] :
    (f.smallNisnevichPushforward A).IsRightAdjoint :=
  isRightAdjoint_pushforward_of_oneHypercoverDense f
    (AffineEtale.nisnevichTopology Y) Y.smallNisnevichTopology X.smallNisnevichTopology A

section InverseImage

variable (A : Type u') [Category.{w} A]

/-- The inverse-image functor `f^*_ét` left adjoint to `f.smallEtalePushforward A`. -/
@[expose] def smallEtalePullback [(f.smallEtalePushforward A).IsRightAdjoint] :
    Sheaf Y.smallEtaleTopology A ⥤ Sheaf X.smallEtaleTopology A :=
  have : (f.smallEtaleBaseChange.sheafPushforwardContinuous A
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint := ‹_›
  f.smallEtaleBaseChange.sheafPullback A Y.smallEtaleTopology X.smallEtaleTopology

/-- Definitional expansion of `smallEtalePullback`. -/
theorem smallEtalePullback_def [(f.smallEtalePushforward A).IsRightAdjoint] :
    have : (f.smallEtaleBaseChange.sheafPushforwardContinuous A
        Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint := ‹_›
    f.smallEtalePullback A =
      f.smallEtaleBaseChange.sheafPullback A Y.smallEtaleTopology X.smallEtaleTopology := rfl

/-- The adjunction `f.smallEtalePullback A ⊣ f.smallEtalePushforward A` on small étale sheaves. -/
def smallEtaleAdjunction [(f.smallEtalePushforward A).IsRightAdjoint] :
    f.smallEtalePullback A ⊣ f.smallEtalePushforward A :=
  have : (f.smallEtaleBaseChange.sheafPushforwardContinuous A
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint := ‹_›
  f.smallEtaleBaseChange.sheafAdjunctionContinuous A Y.smallEtaleTopology X.smallEtaleTopology

/-- Definitional expansion of `smallEtaleAdjunction`. -/
theorem smallEtaleAdjunction_def [(f.smallEtalePushforward A).IsRightAdjoint] :
    have : (f.smallEtaleBaseChange.sheafPushforwardContinuous A
        Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint := ‹_›
    f.smallEtaleAdjunction A = f.smallEtaleBaseChange.sheafAdjunctionContinuous A
      Y.smallEtaleTopology X.smallEtaleTopology := by rfl

/-- The inverse-image functor `f^*_Nis` left adjoint to `f.smallNisnevichPushforward A`. -/
@[expose] def smallNisnevichPullback [(f.smallNisnevichPushforward A).IsRightAdjoint] :
    Sheaf Y.smallNisnevichTopology A ⥤ Sheaf X.smallNisnevichTopology A :=
  have : (f.smallEtaleBaseChange.sheafPushforwardContinuous A
      Y.smallNisnevichTopology X.smallNisnevichTopology).IsRightAdjoint := ‹_›
  f.smallEtaleBaseChange.sheafPullback A Y.smallNisnevichTopology X.smallNisnevichTopology

/-- Definitional expansion of `smallNisnevichPullback`. -/
theorem smallNisnevichPullback_def [(f.smallNisnevichPushforward A).IsRightAdjoint] :
    have : (f.smallEtaleBaseChange.sheafPushforwardContinuous A
        Y.smallNisnevichTopology X.smallNisnevichTopology).IsRightAdjoint := ‹_›
    f.smallNisnevichPullback A = f.smallEtaleBaseChange.sheafPullback A
      Y.smallNisnevichTopology X.smallNisnevichTopology := rfl

/-- The adjunction `f.smallNisnevichPullback A ⊣ f.smallNisnevichPushforward A`. -/
def smallNisnevichAdjunction [(f.smallNisnevichPushforward A).IsRightAdjoint] :
    f.smallNisnevichPullback A ⊣ f.smallNisnevichPushforward A :=
  have : (f.smallEtaleBaseChange.sheafPushforwardContinuous A
      Y.smallNisnevichTopology X.smallNisnevichTopology).IsRightAdjoint := ‹_›
  f.smallEtaleBaseChange.sheafAdjunctionContinuous A
    Y.smallNisnevichTopology X.smallNisnevichTopology

/-- Definitional expansion of `smallNisnevichAdjunction`. -/
theorem smallNisnevichAdjunction_def [(f.smallNisnevichPushforward A).IsRightAdjoint] :
    have : (f.smallEtaleBaseChange.sheafPushforwardContinuous A
        Y.smallNisnevichTopology X.smallNisnevichTopology).IsRightAdjoint := ‹_›
    f.smallNisnevichAdjunction A = f.smallEtaleBaseChange.sheafAdjunctionContinuous A
      Y.smallNisnevichTopology X.smallNisnevichTopology := by rfl

end InverseImage

/-- Inverse image of abelian sheaves on the small étale site is additive. -/
instance instAdditiveSmallEtalePullback : (f.smallEtalePullback AddCommGrpCat.{u}).Additive :=
  have : (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  Functor.sheafPullback_additive f.smallEtaleBaseChange
    (J := Y.smallEtaleTopology) (K := X.smallEtaleTopology)

/-- Inverse image of abelian sheaves on the small étale site preserves finite colimits. -/
instance instPreservesFiniteColimitsSmallEtalePullback :
    PreservesFiniteColimits (f.smallEtalePullback AddCommGrpCat.{u}) :=
  have : (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  Functor.preservesFiniteColimits_sheafPullback f.smallEtaleBaseChange
    (J := Y.smallEtaleTopology) (K := X.smallEtaleTopology)

/-- Inverse image of abelian sheaves on the small Nisnevich site is additive. -/
instance instAdditiveSmallNisnevichPullback :
    (f.smallNisnevichPullback AddCommGrpCat.{u}).Additive :=
  have : (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallNisnevichTopology X.smallNisnevichTopology).IsRightAdjoint :=
    f.instIsRightAdjointSmallNisnevichPushforward AddCommGrpCat.{u}
  Functor.sheafPullback_additive f.smallEtaleBaseChange
    (J := Y.smallNisnevichTopology) (K := X.smallNisnevichTopology)

/-- Inverse image of abelian sheaves on the small Nisnevich site preserves finite colimits. -/
instance instPreservesFiniteColimitsSmallNisnevichPullback :
    PreservesFiniteColimits (f.smallNisnevichPullback AddCommGrpCat.{u}) :=
  have : (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallNisnevichTopology X.smallNisnevichTopology).IsRightAdjoint :=
    f.instIsRightAdjointSmallNisnevichPushforward AddCommGrpCat.{u}
  Functor.preservesFiniteColimits_sheafPullback f.smallEtaleBaseChange
    (J := Y.smallNisnevichTopology) (K := X.smallNisnevichTopology)

private def baseChangeCoyonedaIso {Z₀ : Scheme.{u}} (x : Z₀ ⟶ X) :
    f.smallEtaleBaseChange ⋙ (Etale.forget X ⋙ coyoneda.obj (op (CategoryTheory.Over.mk x))) ≅
      Etale.forget Y ⋙ coyoneda.obj (op (CategoryTheory.Over.mk (x ≫ f))) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight f.smallEtaleBaseChangeCompForgetIso _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (Etale.forget Y) (Functor.corepresentableByEquiv
      ((CategoryTheory.Over.mapPullbackAdj f).corepresentableBy (CategoryTheory.Over.mk x))).symm

private def elementsEquivalenceOfIso {C : Type*} [Category* C] {F G : C ⥤ Type u} (e : F ≅ G) :
    F.Elements ≌ G.Elements where
  functor := NatTrans.mapElements e.hom
  inverse := NatTrans.mapElements e.inv
  unitIso := NatIso.ofComponents (fun a ↦ Functor.Elements.isoMk (.refl a.1) (by simp))
  counitIso := NatIso.ofComponents (fun b ↦ Functor.Elements.isoMk (.refl b.1) (by simp))

private lemma initiallySmall_elements_of_iso {C : Type*} [Category* C]
    {F G : C ⥤ Type u} (e : F ≅ G) [InitiallySmall.{u} G.Elements] :
    InitiallySmall.{u} F.Elements :=
  let eqv := elementsEquivalenceOfIso e.symm
  have : eqv.functor.IsLeftAdjoint := eqv.toAdjunction.isLeftAdjoint
  initiallySmall_of_initial_of_initiallySmall eqv.functor

private def sheafFiberComapIsoOfFiberIso {J : GrothendieckTopology Y.Etale}
    {K : GrothendieckTopology X.Etale} [f.smallEtaleBaseChange.IsContinuous J K]
    (hcp : CoverPreserving J K f.smallEtaleBaseChange) (ΦX : K.Point) (ΦY : J.Point)
    (pIso : f.smallEtaleBaseChange ⋙ ΦX.fiber ≅ ΦY.fiber) (A : Type u') [Category.{w} A]
    [HasProducts.{u} A] [HasColimitsOfSize.{u, u} A]
    [(f.smallEtaleBaseChange.sheafPushforwardContinuous A J K).IsRightAdjoint] :
    f.smallEtaleBaseChange.sheafPullback A J K ⋙ ΦX.sheafFiber ≅ ΦY.sheafFiber :=
  have := initiallySmall_elements_of_iso pIso (G := ΦY.fiber)
  let ptIso : ΦY ≅ ΦX.comap f.smallEtaleBaseChange hcp :=
    ⟨⟨pIso.hom⟩, ⟨pIso.inv⟩, GrothendieckTopology.Point.hom_ext pIso.inv_hom_id,
      GrothendieckTopology.Point.hom_ext pIso.hom_inv_id⟩
  (ΦX.sheafFiberComapIso f.smallEtaleBaseChange hcp A).symm ≪≫
    ⟨ptIso.hom.sheafFiber, ptIso.inv.sheafFiber,
      by rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, ptIso.inv_hom_id]; simp,
      by rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, ptIso.hom_inv_id]; simp⟩

/-- Geometric stalk compatibility `(f^*_ét -) ⋙ stalk_x ≅ stalk_{x ≫ f}`. -/
def smallEtalePullbackStalkIso {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (A : Type u') [Category.{w} A] [HasProducts.{u} A] [HasColimitsOfSize.{u, u} A]
    [(f.smallEtalePushforward A).IsRightAdjoint] :
    f.smallEtalePullback A ⋙ (pointSmallEtale x).sheafFiber ≅
      (pointSmallEtale (x ≫ f)).sheafFiber :=
  have : (f.smallEtaleBaseChange.sheafPushforwardContinuous A
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint := ‹_›
  sheafFiberComapIsoOfFiberIso f f.coverPreserving_smallEtaleBaseChange_etale
    (pointSmallEtale x) (pointSmallEtale (x ≫ f)) (baseChangeCoyonedaIso f x) A

/-- Objectwise geometric stalk isomorphism `((f^*_ét F)_x ≅ F_{x ≫ f})`. -/
def smallEtalePullbackStalkObjIso {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
    {A : Type u'} [Category.{w} A] [HasProducts.{u} A] [HasColimitsOfSize.{u, u} A]
    [(f.smallEtalePushforward A).IsRightAdjoint] (F : Sheaf Y.smallEtaleTopology A) :
    (pointSmallEtale x).sheafFiber.obj ((f.smallEtalePullback A).obj F) ≅
      (pointSmallEtale (x ≫ f)).sheafFiber.obj F :=
  (f.smallEtalePullbackStalkIso x A).app F

/-- Henselian stalk compatibility `(f^*_Nis -) ⋙ stalk_h ≅ stalk_{h ≫ f}`. -/
def smallNisnevichPullbackStalkIso {H : Type u} [CommRing H] [HenselianLocalRing H]
    (h : Spec (.of H) ⟶ X) (A : Type u') [Category.{w} A] [HasProducts.{u} A]
    [HasColimitsOfSize.{u, u} A] [(f.smallNisnevichPushforward A).IsRightAdjoint] :
    f.smallNisnevichPullback A ⋙ (pointSmallNisnevich h).sheafFiber ≅
      (pointSmallNisnevich (h ≫ f)).sheafFiber :=
  have : (f.smallEtaleBaseChange.sheafPushforwardContinuous A
      Y.smallNisnevichTopology X.smallNisnevichTopology).IsRightAdjoint := ‹_›
  sheafFiberComapIsoOfFiberIso f f.coverPreserving_smallEtaleBaseChange_nisnevich
    (pointSmallNisnevich h) (pointSmallNisnevich (h ≫ f)) (baseChangeCoyonedaIso f h) A

/-- Objectwise Henselian stalk isomorphism `((f^*_Nis F)_h ≅ F_{h ≫ f})`. -/
def smallNisnevichPullbackStalkObjIso {H : Type u} [CommRing H] [HenselianLocalRing H]
    (h : Spec (.of H) ⟶ X) {A : Type u'} [Category.{w} A] [HasProducts.{u} A]
    [HasColimitsOfSize.{u, u} A] [(f.smallNisnevichPushforward A).IsRightAdjoint]
    (F : Sheaf Y.smallNisnevichTopology A) :
    (pointSmallNisnevich h).sheafFiber.obj ((f.smallNisnevichPullback A).obj F) ≅
      (pointSmallNisnevich (h ≫ f)).sheafFiber.obj F :=
  (f.smallNisnevichPullbackStalkIso h A).app F

section LeftExact

variable (A : Type u') [Category.{w} A] [HasColimitsOfSize.{u, u} A]
  [HasFiniteLimits A] [AB5OfSize.{u, u} A]
  {FA : A → A → Type*} {CA : A → Type u} [∀ M N, FunLike (FA M N) (CA M) (CA N)]
  [ConcreteCategory.{u} A FA] [(CategoryTheory.forget A).ReflectsIsomorphisms]
  [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]

private lemma preservesFiniteLimits_of_conservative_points
    {J : GrothendieckTopology Y.Etale} {K : GrothendieckTopology X.Etale}
    [K.HasSheafCompose (CategoryTheory.forget A)]
    (L : Sheaf J A ⥤ Sheaf K A) {ι : Type*} (fam : ι → K.Point)
    (hcons : (ObjectProperty.ofObj fam).IsConservativeFamilyOfPoints)
    (hstalk : ∀ i, ∃ Ψ : J.Point, Nonempty (L ⋙ (fam i).sheafFiber ≅ Ψ.sheafFiber)) :
    PreservesFiniteLimits L := by
  have hjri := hcons.jointlyReflectIsomorphisms A
  refine preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0} L fun I _ _ ↦
    ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
  have : ∀ Φ : (ObjectProperty.ofObj fam).FullSubcategory,
      PreservesLimit D (L ⋙ Φ.obj.sheafFiber) := fun Φ ↦ by
    obtain ⟨i, hi⟩ := (ObjectProperty.ofObj_iff fam Φ.obj).mp Φ.property
    obtain ⟨Ψ, ⟨e⟩⟩ := hstalk i
    rw [← hi]; exact preservesLimit_of_natIso D e.symm
  exact hjri.jointlyReflectsLimit (fun Φ ↦ isLimitOfPreserves (L ⋙ Φ.obj.sheafFiber) hc)

/-- `f.smallEtalePullback A` preserves finite limits for concrete `A` with `AB5OfSize.{u, u}`,
finite limits, `u`-small products and colimits, and a conservative `forget A` preserving `u`-small
limits and filtered colimits. -/
instance instPreservesFiniteLimitsSmallEtalePullback [HasProducts.{u} A]
    [PreservesLimitsOfSize.{u, u} (CategoryTheory.forget A)]
    [(f.smallEtalePushforward A).IsRightAdjoint] :
    PreservesFiniteLimits (f.smallEtalePullback A) := by
  have := hasSheafCompose_smallEtaleTopology X (CategoryTheory.forget A)
  exact preservesFiniteLimits_of_conservative_points A (f.smallEtalePullback A) _
    (isConservativeFamilyOfPoints_pointSmallEtale' X)
    fun _ ↦ ⟨_, ⟨f.smallEtalePullbackStalkIso _ A⟩⟩

/-- `f.smallNisnevichPullback A` preserves finite limits for concrete `A` with `AB5OfSize.{u, u}`,
finite limits, `u`-small products and colimits, and a conservative `forget A` preserving `u`-small
limits and filtered colimits. -/
instance instPreservesFiniteLimitsSmallNisnevichPullback [HasProducts.{u} A]
    [PreservesLimitsOfSize.{u, u} (CategoryTheory.forget A)]
    [(f.smallNisnevichPushforward A).IsRightAdjoint] :
    PreservesFiniteLimits (f.smallNisnevichPullback A) := by
  have := hasSheafCompose_smallNisnevichTopology X (CategoryTheory.forget A)
  refine preservesFiniteLimits_of_conservative_points A (f.smallNisnevichPullback A) _
    (isConservativeFamilyOfPoints_pointSmallNisnevichAt X) fun p ↦ ?_
  let h := ((Etale.forget X).obj ((AffineEtale.Spec X).obj p.1)).left.fromSpecHenselization p.2 ≫
    ((Etale.forget X).obj ((AffineEtale.Spec X).obj p.1)).hom
  exact ⟨pointSmallNisnevich (h ≫ f),
    ⟨Functor.isoWhiskerLeft (f.smallNisnevichPullback A) (eqToIso (congrArg
      (GrothendieckTopology.Point.sheafFiber (A := A))
      (pointSmallNisnevichAt_def ((AffineEtale.Spec X).obj p.1) p.2))) ≪≫
      f.smallNisnevichPullbackStalkIso h A⟩⟩

end LeftExact

/-- Inverse image of set-valued sheaves on the small étale site preserves all finite limits. -/
theorem preservesFiniteLimits_smallEtalePullback_type :
    PreservesFiniteLimits (f.smallEtalePullback (Type u)) := inferInstance

/-- Inverse image of set-valued sheaves on the small Nisnevich site preserves all finite limits. -/
theorem preservesFiniteLimits_smallNisnevichPullback_type :
    PreservesFiniteLimits (f.smallNisnevichPullback (Type u)) := inferInstance

/-- Inverse image of abelian group sheaves on the small étale site preserves all finite limits. -/
theorem preservesFiniteLimits_smallEtalePullback_addCommGrp :
    PreservesFiniteLimits (f.smallEtalePullback AddCommGrpCat.{u}) := inferInstance

/-- Inverse image of abelian group sheaves on the small Nisnevich site preserves finite limits. -/
theorem preservesFiniteLimits_smallNisnevichPullback_addCommGrp :
    PreservesFiniteLimits (f.smallNisnevichPullback AddCommGrpCat.{u}) := inferInstance

end PushforwardPullback

end Hom

/-! ### 4. Étale Slice Localization Equivalence -/

section EtaleLocalization

variable {X : Scheme.{u}} (U : X.Etale)

private lemma etale_hom_w {S : Scheme.{u}} {A B : S.Etale} (f : A ⟶ B) :
    f.left ≫ B.hom = A.hom :=
  CategoryTheory.Over.w ((Etale.forget S).map f)

private def mkEtaleIso {S : Scheme.{u}} {A B : S.Etale} (e : A.left ≅ B.left)
    (w : e.hom ≫ B.hom = A.hom) : A ≅ B where
  hom := MorphismProperty.Over.Hom.mk (CategoryTheory.Over.homMk e.hom w) trivial
  inv := MorphismProperty.Over.Hom.mk (CategoryTheory.Over.homMk e.inv
    (show e.inv ≫ A.hom = B.hom by rw [Iso.inv_comp_eq, w])) trivial
  hom_inv_id := (Etale.forget S).map_injective (by ext; exact e.hom_inv_id)
  inv_hom_id := (Etale.forget S).map_injective (by ext; exact e.inv_hom_id)

/-- The étale localization functor `Λ_U : U.left.Etale ⥤ CategoryTheory.Over U`. -/
@[expose] def etaleLocalizationFunctor : U.left.Etale ⥤ CategoryTheory.Over U where
  obj V := CategoryTheory.Over.mk (MorphismProperty.Over.Hom.mk
    (A := Etale.mk (V.hom ≫ U.hom)) (B := U) (CategoryTheory.Over.homMk V.hom rfl) trivial)
  map {V₁ V₂} φ := CategoryTheory.Over.homMk
    (MorphismProperty.Over.Hom.mk (CategoryTheory.Over.homMk φ.left
      (show φ.left ≫ V₂.hom ≫ U.hom = V₁.hom ≫ U.hom by rw [← Category.assoc, etale_hom_w φ]))
      trivial)
    ((Etale.forget X).map_injective (by ext; exact etale_hom_w φ))
  map_id _ := by ext1; exact (Etale.forget X).map_injective (by ext; rfl)
  map_comp _ _ := by ext1; exact (Etale.forget X).map_injective (by ext; rfl)

/-- The underlying `X`-étale object of `(etaleLocalizationFunctor U).obj V` is `V.hom ≫ U.hom`. -/
@[simp, grind =] lemma etaleLocalizationFunctor_obj_left (V : U.left.Etale) :
    ((etaleLocalizationFunctor U).obj V).left = Etale.mk (V.hom ≫ U.hom) := rfl

/-- The structure morphism of `(etaleLocalizationFunctor U).obj V` over `U` is `V.hom`. -/
@[simp, grind =] lemma etaleLocalizationFunctor_obj_hom_left (V : U.left.Etale) :
    ((etaleLocalizationFunctor U).obj V).hom.left = V.hom := rfl

/-- `etaleLocalizationFunctor U` preserves the underlying scheme morphism of `φ`. -/
@[simp, grind =] lemma etaleLocalizationFunctor_map_left_left {V₁ V₂ : U.left.Etale} (φ : V₁ ⟶ V₂) :
    ((etaleLocalizationFunctor U).map φ).left.left = φ.left := rfl

/-- Quasi-inverse `CategoryTheory.Over U ⥤ U.left.Etale` to `etaleLocalizationFunctor U`. -/
@[expose] def etaleLocalizationInverse : CategoryTheory.Over U ⥤ U.left.Etale where
  obj W := Etale.mk W.hom.left
  map ψ := MorphismProperty.Over.Hom.mk (CategoryTheory.Over.homMk ψ.left.left
    (congrArg (fun m ↦ ((Etale.forget X).map m).left) (CategoryTheory.Over.w ψ))) trivial
  map_id _ := (Etale.forget U.left).map_injective (by ext; rfl)
  map_comp _ _ := (Etale.forget U.left).map_injective (by ext; rfl)

/-- `(etaleLocalizationInverse U).obj W` is the `U.left`-étale scheme `Etale.mk W.hom.left`. -/
@[simp, grind =] lemma etaleLocalizationInverse_obj (W : CategoryTheory.Over U) :
    (etaleLocalizationInverse U).obj W = Etale.mk W.hom.left := rfl

/-- `etaleLocalizationInverse U` preserves the underlying scheme morphism of `ψ`. -/
@[simp, grind =] lemma etaleLocalizationInverse_map_left {W₁ W₂ : CategoryTheory.Over U}
    (ψ : W₁ ⟶ W₂) : ((etaleLocalizationInverse U).map ψ).left = ψ.left.left := rfl

/-- Equivalence `U.left.Etale ≌ CategoryTheory.Over U` for any `U : X.Etale`. -/
def etaleLocalizationEquiv : U.left.Etale ≌ CategoryTheory.Over U where
  functor := etaleLocalizationFunctor U
  inverse := etaleLocalizationInverse U
  unitIso := NatIso.ofComponents (fun V ↦ mkEtaleIso (Iso.refl V.left) (Category.id_comp V.hom))
    (fun {V₁ V₂} φ ↦ (Etale.forget U.left).map_injective (by
      ext; change φ.left ≫ 𝟙 V₂.left = 𝟙 V₁.left ≫ φ.left; rw [Category.comp_id, Category.id_comp]))
  counitIso := NatIso.ofComponents
    (fun W ↦ CategoryTheory.Over.isoMk
      (mkEtaleIso (Iso.refl W.left.left)
        (show 𝟙 W.left.left ≫ W.left.hom = W.hom.left ≫ U.hom by
          rw [Category.id_comp, etale_hom_w W.hom]))
      ((Etale.forget X).map_injective (by ext; exact Category.id_comp _)))
    (fun {W₁ W₂} ψ ↦ by
      ext1; refine (Etale.forget X).map_injective ?_
      ext; change ψ.left.left ≫ 𝟙 W₂.left.left = 𝟙 W₁.left.left ≫ ψ.left.left
      rw [Category.comp_id, Category.id_comp])
  functor_unitIso_comp _ := by
    ext1; exact (Etale.forget X).map_injective (by ext; exact Category.comp_id _)

/-- The forward functor of `etaleLocalizationEquiv U` is `etaleLocalizationFunctor U`. -/
@[simp, grind =] lemma etaleLocalizationEquiv_functor :
    (etaleLocalizationEquiv U).functor = etaleLocalizationFunctor U := by rfl

/-- The inverse functor of `etaleLocalizationEquiv U` is `etaleLocalizationInverse U`. -/
@[simp, grind =] lemma etaleLocalizationEquiv_inverse :
    (etaleLocalizationEquiv U).inverse = etaleLocalizationInverse U := by rfl

/-- `(etaleLocalizationEquiv U).inverse` is a dense subsite for the small étale topologies. -/
instance instIsDenseSubsiteEtaleLocalizationInverseEtale :
    (etaleLocalizationEquiv U).inverse.IsDenseSubsite
      (X.smallEtaleTopology.over U) U.left.smallEtaleTopology where
  functorPushforward_mem_iff {W R} := by
    obtain ⟨α, Z, g, rfl⟩ := R.exists_eq_ofArrows
    rw [etaleLocalizationEquiv_inverse, Sieve.functorPushforward_ofArrows,
      GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows,
      ofArrows_mem_smallEtaleTopology_iff, ofArrows_mem_smallEtaleTopology_iff]
    rfl

/-- `(etaleLocalizationEquiv U).functor` is a dense subsite for the small étale topologies. -/
instance instIsDenseSubsiteEtaleLocalizationFunctorEtale :
    (etaleLocalizationEquiv U).functor.IsDenseSubsite
      U.left.smallEtaleTopology (X.smallEtaleTopology.over U) := inferInstance

/-- `etaleLocalizationFunctor U` is continuous for the small étale topologies. -/
instance instIsContinuousEtaleLocalizationFunctorEtale : (etaleLocalizationFunctor U).IsContinuous
    U.left.smallEtaleTopology (X.smallEtaleTopology.over U) := by
  rw [← etaleLocalizationEquiv_functor]; infer_instance

/-- `etaleLocalizationFunctor U` is cocontinuous for the small étale topologies. -/
instance instIsCocontinuousEtaleLocalizationFunctorEtale :
    (etaleLocalizationFunctor U).IsCocontinuous U.left.smallEtaleTopology
      (X.smallEtaleTopology.over U) := by rw [← etaleLocalizationEquiv_functor]; infer_instance

/-- `etaleLocalizationInverse U` is continuous for the small étale topologies. -/
instance instIsContinuousEtaleLocalizationInverseEtale : (etaleLocalizationInverse U).IsContinuous
    (X.smallEtaleTopology.over U) U.left.smallEtaleTopology := by
  rw [← etaleLocalizationEquiv_inverse]; infer_instance

/-- `etaleLocalizationInverse U` is cocontinuous for the small étale topologies. -/
instance instIsCocontinuousEtaleLocalizationInverseEtale :
    (etaleLocalizationInverse U).IsCocontinuous (X.smallEtaleTopology.over U)
      U.left.smallEtaleTopology := by rw [← etaleLocalizationEquiv_inverse]; infer_instance

/-- `etaleLocalizationFunctor U` is cover-preserving for the small étale topologies. -/
theorem coverPreserving_etaleLocalizationFunctor_etale : CoverPreserving U.left.smallEtaleTopology
    (X.smallEtaleTopology.over U) (etaleLocalizationFunctor U) := by
  rw [← etaleLocalizationEquiv_functor]
  exact Functor.IsDenseSubsite.coverPreserving _ _ (etaleLocalizationEquiv U).functor

/-- `etaleLocalizationInverse U` is cover-preserving for the small étale topologies. -/
theorem coverPreserving_etaleLocalizationInverse_etale : CoverPreserving
    (X.smallEtaleTopology.over U) U.left.smallEtaleTopology (etaleLocalizationInverse U) := by
  rw [← etaleLocalizationEquiv_inverse]
  exact Functor.IsDenseSubsite.coverPreserving _ _ (etaleLocalizationEquiv U).inverse

/-- `(etaleLocalizationEquiv U).inverse` is a dense subsite for the small Nisnevich topologies. -/
instance instIsDenseSubsiteEtaleLocalizationInverseNisnevich :
    (etaleLocalizationEquiv U).inverse.IsDenseSubsite
      (X.smallNisnevichTopology.over U) U.left.smallNisnevichTopology where
  functorPushforward_mem_iff {W R} := by
    obtain ⟨α, Z, g, rfl⟩ := R.exists_eq_ofArrows
    rw [etaleLocalizationEquiv_inverse, Sieve.functorPushforward_ofArrows,
      GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows,
      ofArrows_mem_smallNisnevichTopology_iff, ofArrows_mem_smallNisnevichTopology_iff]
    rfl

/-- `(etaleLocalizationEquiv U).functor` is a dense subsite for the small Nisnevich topologies. -/
instance instIsDenseSubsiteEtaleLocalizationFunctorNisnevich :
    (etaleLocalizationEquiv U).functor.IsDenseSubsite
      U.left.smallNisnevichTopology (X.smallNisnevichTopology.over U) := inferInstance

/-- `etaleLocalizationFunctor U` is continuous for the small Nisnevich topologies. -/
instance instIsContinuousEtaleLocalizationFunctorNisnevich :
    (etaleLocalizationFunctor U).IsContinuous U.left.smallNisnevichTopology
      (X.smallNisnevichTopology.over U) := by rw [← etaleLocalizationEquiv_functor]; infer_instance

/-- `etaleLocalizationFunctor U` is cocontinuous for the small Nisnevich topologies. -/
instance instIsCocontinuousEtaleLocalizationFunctorNisnevich :
    (etaleLocalizationFunctor U).IsCocontinuous U.left.smallNisnevichTopology
      (X.smallNisnevichTopology.over U) := by rw [← etaleLocalizationEquiv_functor]; infer_instance

/-- `etaleLocalizationInverse U` is continuous for the small Nisnevich topologies. -/
instance instIsContinuousEtaleLocalizationInverseNisnevich :
    (etaleLocalizationInverse U).IsContinuous (X.smallNisnevichTopology.over U)
      U.left.smallNisnevichTopology := by rw [← etaleLocalizationEquiv_inverse]; infer_instance

/-- `etaleLocalizationInverse U` is cocontinuous for the small Nisnevich topologies. -/
instance instIsCocontinuousEtaleLocalizationInverseNisnevich :
    (etaleLocalizationInverse U).IsCocontinuous (X.smallNisnevichTopology.over U)
      U.left.smallNisnevichTopology := by rw [← etaleLocalizationEquiv_inverse]; infer_instance

/-- `etaleLocalizationFunctor U` is cover-preserving for the small Nisnevich topologies. -/
theorem coverPreserving_etaleLocalizationFunctor_nisnevich :
    CoverPreserving U.left.smallNisnevichTopology (X.smallNisnevichTopology.over U)
      (etaleLocalizationFunctor U) := by
  rw [← etaleLocalizationEquiv_functor]
  exact Functor.IsDenseSubsite.coverPreserving _ _ (etaleLocalizationEquiv U).functor

/-- `etaleLocalizationInverse U` is cover-preserving for the small Nisnevich topologies. -/
theorem coverPreserving_etaleLocalizationInverse_nisnevich :
    CoverPreserving (X.smallNisnevichTopology.over U) U.left.smallNisnevichTopology
      (etaleLocalizationInverse U) := by
  rw [← etaleLocalizationEquiv_inverse]
  exact Functor.IsDenseSubsite.coverPreserving _ _ (etaleLocalizationEquiv U).inverse

/-- Equivalence `Sheaf U.left.smallEtaleTopology A ≌ Sheaf (X.smallEtaleTopology.over U) A`. -/
def etaleSliceSheafEquiv (A : Type*) [Category* A] :
    Sheaf U.left.smallEtaleTopology A ≌ Sheaf (X.smallEtaleTopology.over U) A :=
  (etaleLocalizationEquiv U).sheafCongr U.left.smallEtaleTopology (X.smallEtaleTopology.over U) A

/-- Definitional expansion of `etaleSliceSheafEquiv`. -/
theorem etaleSliceSheafEquiv_def (A : Type*) [Category* A] : etaleSliceSheafEquiv U A =
    (etaleLocalizationEquiv U).sheafCongr U.left.smallEtaleTopology
      (X.smallEtaleTopology.over U) A := by rfl

/-- `(etaleSliceSheafEquiv U A).functor` evaluates `F` along `etaleLocalizationInverse U`. -/
@[simp, grind =] lemma etaleSliceSheafEquiv_functor_obj_obj (A : Type*) [Category* A]
    (F : Sheaf U.left.smallEtaleTopology A) (W : (CategoryTheory.Over U)ᵒᵖ) :
    ((etaleSliceSheafEquiv U A).functor.obj F).obj.obj W =
      F.obj.obj (op ((etaleLocalizationInverse U).obj W.unop)) := by
  rw [etaleSliceSheafEquiv_def]; simp

/-- `(etaleSliceSheafEquiv U A).inverse` evaluates `G` along `etaleLocalizationFunctor U`. -/
@[simp, grind =] lemma etaleSliceSheafEquiv_inverse_obj_obj (A : Type*) [Category* A]
    (G : Sheaf (X.smallEtaleTopology.over U) A) (V : U.left.Etaleᵒᵖ) :
    ((etaleSliceSheafEquiv U A).inverse.obj G).obj.obj V =
      G.obj.obj (op ((etaleLocalizationFunctor U).obj V.unop)) := by
  rw [etaleSliceSheafEquiv_def]; simp

/-- Equivalence of Nisnevich sheaf categories on `U.left` and on `Over U`. -/
def nisnevichSliceSheafEquiv (A : Type*) [Category* A] :
    Sheaf U.left.smallNisnevichTopology A ≌ Sheaf (X.smallNisnevichTopology.over U) A :=
  (etaleLocalizationEquiv U).sheafCongr
    U.left.smallNisnevichTopology (X.smallNisnevichTopology.over U) A

/-- Definitional expansion of `nisnevichSliceSheafEquiv`. -/
theorem nisnevichSliceSheafEquiv_def (A : Type*) [Category* A] : nisnevichSliceSheafEquiv U A =
    (etaleLocalizationEquiv U).sheafCongr U.left.smallNisnevichTopology
      (X.smallNisnevichTopology.over U) A := by rfl

/-- `(nisnevichSliceSheafEquiv U A).functor` evaluates `F` along `etaleLocalizationInverse U`. -/
@[simp, grind =] lemma nisnevichSliceSheafEquiv_functor_obj_obj (A : Type*) [Category* A]
    (F : Sheaf U.left.smallNisnevichTopology A) (W : (CategoryTheory.Over U)ᵒᵖ) :
    ((nisnevichSliceSheafEquiv U A).functor.obj F).obj.obj W =
      F.obj.obj (op ((etaleLocalizationInverse U).obj W.unop)) := by
  rw [nisnevichSliceSheafEquiv_def]; simp

/-- `(nisnevichSliceSheafEquiv U A).inverse` evaluates `G` along `etaleLocalizationFunctor U`. -/
@[simp, grind =] lemma nisnevichSliceSheafEquiv_inverse_obj_obj (A : Type*) [Category* A]
    (G : Sheaf (X.smallNisnevichTopology.over U) A) (V : U.left.Etaleᵒᵖ) :
    ((nisnevichSliceSheafEquiv U A).inverse.obj G).obj.obj V =
      G.obj.obj (op ((etaleLocalizationFunctor U).obj V.unop)) := by
  rw [nisnevichSliceSheafEquiv_def]; simp

end EtaleLocalization

/-! ### 5. Nontrivial Base-Change Witnesses -/

section NontrivialWitnesses

open Polynomial

/-- Positive nontrivial witness: over `ℚ`, base change along `𝟙 (Spec (.of ℚ))` is full. -/
theorem exists_nontrivial_full_smallEtaleBaseChange :
    ∃ (R S : Type) (_ : CommRing R) (_ : CommRing S) (f : Spec (.of S) ⟶ Spec (.of R)),
      Nontrivial R ∧ Nontrivial S ∧ Etale f ∧ f.smallEtaleBaseChange.Full :=
  have := Functor.isEquivalence_of_iso (Hom.smallEtaleBaseChangeId (Spec (.of ℚ))).symm
  ⟨ℚ, ℚ, inferInstance, inferInstance, 𝟙 _, inferInstance, inferInstance, inferInstance,
    inferInstance⟩

/-- Over `ℚ`, base change along `Spec (ℚ[X]/(X^2 + 1)) ⟶ Spec ℚ` is not full. -/
theorem exists_nontrivial_not_full_smallEtaleBaseChange :
    ∃ (R S : Type) (_ : CommRing R) (_ : CommRing S) (f : Spec (.of S) ⟶ Spec (.of R)),
      Nontrivial R ∧ Nontrivial S ∧ Etale f ∧ ¬ f.smallEtaleBaseChange.Full := by
  let p : ℚ[X] := Polynomial.X ^ 2 - Polynomial.C (-1)
  have hp_monic : p.Monic := monic_X_pow_sub_C (-1) (by decide)
  have hp_sep : p.Separable := separable_X_pow_sub_C (-1) (by norm_num) (by norm_num)
  have het_alg : Algebra.Etale ℚ (AdjoinRoot p) := (hp_monic.etale_adjoinRoot_iff).mpr hp_sep
  let φ : CommRingCat.of ℚ ⟶ CommRingCat.of (AdjoinRoot p) :=
    CommRingCat.ofHom (algebraMap ℚ (AdjoinRoot p))
  let f : Spec (.of (AdjoinRoot p)) ⟶ Spec (.of ℚ) := Spec.map φ
  have het : Etale f := HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr het_alg)
  have hnt : Nontrivial (AdjoinRoot p) := by
    refine AdjoinRoot.nontrivial p ?_; rw [degree_X_pow_sub_C (by decide) (-1)]; decide
  refine ⟨ℚ, AdjoinRoot p, inferInstance, inferInstance, f, inferInstance, hnt, het, fun hfull ↦ ?_⟩
  let T₁ : (Spec (.of ℚ)).Etale := Etale.mk (𝟙 (Spec (.of ℚ)))
  let V : (Spec (.of ℚ)).Etale := Etale.mk f
  let diagOver : (CategoryTheory.Over.pullback f).obj ((Etale.forget (Spec (.of ℚ))).obj T₁) ⟶
      (CategoryTheory.Over.pullback f).obj ((Etale.forget (Spec (.of ℚ))).obj V) :=
    CategoryTheory.Over.homMk
      (pullback.lift (pullback.snd (𝟙 (Spec (.of ℚ))) f) (pullback.snd (𝟙 (Spec (.of ℚ))) f) rfl)
      (pullback.lift_snd _ _ _)
  let diag := (f.smallEtaleBaseChangeCompForgetIso.app T₁).hom ≫ diagOver ≫
    (f.smallEtaleBaseChangeCompForgetIso.app V).inv
  obtain ⟨s, _⟩ := hfull.map_surjective ((Etale.forget (Spec (.of (AdjoinRoot p)))).preimage diag)
  let s_hom : Spec (.of ℚ) ⟶ Spec (.of (AdjoinRoot p)) :=
    ((Etale.forget (Spec (.of ℚ))).map s).left
  have hs_w : s_hom ≫ f = 𝟙 (Spec (.of ℚ)) :=
    CategoryTheory.Over.w ((Etale.forget (Spec (.of ℚ))).map s)
  let ψ : CommRingCat.of (AdjoinRoot p) ⟶ CommRingCat.of ℚ := Spec.preimage s_hom
  have hcomp : φ ≫ ψ = 𝟙 (CommRingCat.of ℚ) := Spec.map_injective (by
    rw [Spec.map_comp, Spec.map_id]
    change Spec.map (Spec.preimage s_hom) ≫ f = 𝟙 (Spec (.of ℚ))
    rwa [Spec.map_preimage])
  let r : ℚ := ψ.hom (AdjoinRoot.root p)
  have hr : r ^ 2 - (-1) = 0 := by
    have hmap := congrArg ψ.hom (show (AdjoinRoot.root p) ^ 2 - algebraMap ℚ (AdjoinRoot p) (-1) = 0
      by simpa [p] using AdjoinRoot.eval₂_root p)
    have hφψ : ψ.hom (algebraMap ℚ (AdjoinRoot p) (-1)) = -1 := congr($hcomp (-1))
    simpa [r, hφψ] using hmap
  linarith [sq_nonneg r]

end NontrivialWitnesses

end AlgebraicGeometry.Scheme
