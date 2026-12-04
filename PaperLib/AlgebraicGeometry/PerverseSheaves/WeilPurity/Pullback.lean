module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.WeilPurity.Cohomology
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import Mathlib.CategoryTheory.Sites.Over

/-!
# Contravariant Pro-Étale Pullback Functoriality on $\ell$-adic Cohomology

This module constructs the base-change functor `Scheme.Hom.proEtBaseChange : Y.ProEt ⥤ X.ProEt` on
small pro-étale sites along an arbitrary scheme morphism `f : X ⟶ Y`, proves that it preserves
finite limits, is representably flat, final, and continuous, and induces exact sheaf pullback on
`Ab.{u + 1}`-valued pro-étale sheaves. Using the comparison map `ellAdicPullbackComparison`, it
defines the contravariant `ℤ_[ℓ]`-linear and `AlgebraicClosure ℚ_[ℓ]`-linear cohomology pullbacks
`ellAdicCohomologyPullback` and `ellAdicCohomologyAlgClosedPullback`, establishes identity and
composition functoriality, identifies degree-`0` pullback with precomposition of continuous maps,
and packages scheme isomorphisms into linear equivalences `ellAdicCohomologyAlgClosedIsoOfIso`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.proEtBaseChange`,
  `AlgebraicGeometry.Scheme.Hom.instPreservesFiniteLimitsProEtBaseChange`,
  `AlgebraicGeometry.Scheme.Hom.instRepresentablyFlatProEtBaseChange`,
  `AlgebraicGeometry.Scheme.Hom.instFinalProEtBaseChange`,
  `AlgebraicGeometry.Scheme.Hom.coverPreserving_proEtBaseChange`,
  `AlgebraicGeometry.Scheme.Hom.instIsContinuousProEtBaseChange`,
  `AlgebraicGeometry.Scheme.Hom.instIsRightAdjointProEtSheafPushforward`,
  `AlgebraicGeometry.Scheme.Hom.instPreservesFiniteLimitsProEtSheafPullback`
* `AlgebraicGeometry.Scheme.Hom.ellAdicPullbackComparison`,
  `AlgebraicGeometry.Scheme.Hom.ellAdicPullbackComparison_smul`,
  `AlgebraicGeometry.Scheme.Hom.ellAdicCohomologyPullback`,
  `AlgebraicGeometry.Scheme.Hom.ellAdicCohomologyPullback_id`,
  `AlgebraicGeometry.Scheme.Hom.ellAdicCohomologyPullback_comp`
* `AlgebraicGeometry.Scheme.Hom.ellAdicCohomologyAlgClosedPullback`,
  `AlgebraicGeometry.Scheme.Hom.ellAdicCohomologyAlgClosedPullback_id`,
  `AlgebraicGeometry.Scheme.Hom.ellAdicCohomologyAlgClosedPullback_comp`,
  `AlgebraicGeometry.Scheme.Hom.ellAdicCohomologyZeroLinearEquiv_ellAdicCohomologyPullback`,
  `AlgebraicGeometry.Scheme.ellAdicCohomologyAlgClosedIsoOfIso`,
  `AlgebraicGeometry.Scheme.ellAdicCohomologyAlgClosedIsoOfIso_symm_toLinearMap`
-/

public section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

private noncomputable abbrev uliftEllAdicSheaf (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] :
    Sheaf (ProEt.topology X) Ab.{u + 1} :=
  (sheafCompose (ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj (X.ellAdicSheaf ℓ)

private noncomputable abbrev uliftEllAdicSheafSmul (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime]
    (a : ℤ_[ℓ]) : uliftEllAdicSheaf X ℓ ⟶ uliftEllAdicSheaf X ℓ :=
  (sheafCompose (ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).map
    (X.ellAdicSheafSmul ℓ a)

namespace Hom

section ProEtBaseChange

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- Base-change functor `f.proEtBaseChange : Y.ProEt ⥤ X.ProEt` on small pro-étale sites along an
arbitrary morphism of schemes `f : X ⟶ Y`. -/
@[expose] noncomputable def proEtBaseChange : Y.ProEt ⥤ X.ProEt :=
  have : MorphismProperty.HasPullbacksAlong (@WeaklyEtale) f := ⟨fun _ _ ↦ inferInstance⟩
  have : MorphismProperty.IsStableUnderBaseChangeAlong (@WeaklyEtale) f :=
    ⟨fun hpb hW ↦ @MorphismProperty.IsStableUnderBaseChange.of_isPullback _ _
      @WeaklyEtale WeaklyEtale.instIsStableUnderBaseChangeScheme _ _ _ _ _ _ _ _ hpb hW⟩
  MorphismProperty.Over.pullback @WeaklyEtale ⊤ f

/-- Definitional expansion of `AlgebraicGeometry.Scheme.Hom.proEtBaseChange` on underlying objects
over `X`. -/
theorem proEtBaseChange_obj_left (U : Y.ProEt) :
    (f.proEtBaseChange.obj U).left = pullback U.hom f := rfl

/-- The structure morphism of `f.proEtBaseChange.obj U` over `X` is `pullback.snd U.hom f`. -/
@[simp]
theorem proEtBaseChange_obj_hom (U : Y.ProEt) :
    (f.proEtBaseChange.obj U).hom = pullback.snd U.hom f := rfl

/-- `f.proEtBaseChange` preserves all finite limits. -/
instance instPreservesFiniteLimitsProEtBaseChange : PreservesFiniteLimits f.proEtBaseChange := by
  have : PreservesFiniteLimits (ProEt.forget Y ⋙ CategoryTheory.Over.pullback f) :=
    comp_preservesFiniteLimits (ProEt.forget Y) (CategoryTheory.Over.pullback f)
  have heq : f.proEtBaseChange ⋙ ProEt.forget X ≅
      ProEt.forget Y ⋙ CategoryTheory.Over.pullback f := Iso.refl _
  have : PreservesFiniteLimits (f.proEtBaseChange ⋙ ProEt.forget X) :=
    preservesFiniteLimits_of_natIso heq.symm
  exact preservesFiniteLimits_of_reflects_of_preserves f.proEtBaseChange (ProEt.forget X)

/-- `f.proEtBaseChange` is representably flat. -/
instance instRepresentablyFlatProEtBaseChange : RepresentablyFlat f.proEtBaseChange :=
  flat_of_preservesFiniteLimits f.proEtBaseChange

/-- `f.proEtBaseChange` is final. -/
instance instFinalProEtBaseChange : f.proEtBaseChange.Final :=
  final_of_representablyFlat f.proEtBaseChange

private lemma proEt_restrictedTopology_eq (S : Scheme.{u}) :
    (ProEt.forget S).restrictedTopology (proetaleTopology.over S) = ProEt.topology S := by
  rw [ProEt.topology_eq_inducedTopology]
  have hcp : CoverPreserving ((ProEt.forget S).restrictedTopology (proetaleTopology.over S))
      (proetaleTopology.over S) (ProEt.forget S) :=
    Functor.coverPreserving_restrictedTopology (ProEt.forget S) (proetaleTopology.over S)
  have : (ProEt.forget S).IsContinuous
      ((ProEt.forget S).restrictedTopology (proetaleTopology.over S))
      (proetaleTopology.over S) :=
    (Functor.isContinuous_iff_coverPreserving (F := ProEt.forget S)
      (J := (ProEt.forget S).restrictedTopology (proetaleTopology.over S))
      (K := proetaleTopology.over S)).mpr hcp
  exact Functor.restrictedTopology_eq_inducedTopology (F := ProEt.forget S)
    (K := proetaleTopology.over S)

/-- `f.proEtBaseChange` preserves covering sieves for the small pro-étale topologies. -/
theorem coverPreserving_proEtBaseChange :
    CoverPreserving (ProEt.topology Y) (ProEt.topology X) f.proEtBaseChange where
  cover_preserve {U S} hS := by
    rw [← proEt_restrictedTopology_eq X, Functor.mem_restrictedTopology_iff]
    have h1 : S.functorPushforward (ProEt.forget Y) ∈
        proetaleTopology.over Y ((ProEt.forget Y).obj U) :=
      (CoverPreserving.of_isContinuous (ProEt.forget Y) _ _).cover_preserve hS
    have h2 := (GrothendieckTopology.coverPreserving_overPullback
      (J := proetaleTopology) f).cover_preserve h1
    rw [← Sieve.functorPushforward_comp] at h2 ⊢
    exact h2

/-- `f.proEtBaseChange` is continuous for the small pro-étale topologies. -/
instance instIsContinuousProEtBaseChange :
    f.proEtBaseChange.IsContinuous (ProEt.topology Y) (ProEt.topology X) :=
  (Functor.isContinuous_iff_coverPreserving (F := f.proEtBaseChange)
    (J := ProEt.topology Y) (K := ProEt.topology X)).mpr f.coverPreserving_proEtBaseChange

private instance instHasColimitsOfShapeCostructuredArrowProEt (K : X.ProEtᵒᵖ) :
    HasColimitsOfShape (CostructuredArrow f.proEtBaseChange.op K) Ab.{u + 1} := by
  have : HasColimitsOfSize.{u, u + 1} Ab.{u + 1} :=
    hasColimitsOfSizeShrink.{u, u + 1, u + 1, u + 1} Ab.{u + 1}
  exact inferInstance

private instance instHasPointwiseLeftKanExtensionProEt (P : Y.ProEtᵒᵖ ⥤ Ab.{u + 1}) :
    f.proEtBaseChange.op.HasPointwiseLeftKanExtension P := fun _ ↦ inferInstance

/-- Direct image `f.proEtBaseChange.sheafPushforwardContinuous Ab.{u + 1}` admits a left adjoint.
-/
instance instIsRightAdjointProEtSheafPushforward :
    (f.proEtBaseChange.sheafPushforwardContinuous Ab.{u + 1}
      (ProEt.topology Y) (ProEt.topology X)).IsRightAdjoint :=
  inferInstance

private noncomputable def proEtLanEvaluationIsoColim (K : X.ProEtᵒᵖ) :
    (f.proEtBaseChange.op.lan : (Y.ProEtᵒᵖ ⥤ Ab.{u + 1}) ⥤ X.ProEtᵒᵖ ⥤ Ab.{u + 1}) ⋙
      (CategoryTheory.evaluation X.ProEtᵒᵖ Ab.{u + 1}).obj K ≅
      (Functor.whiskeringLeft _ _ Ab.{u + 1}).obj
        (CostructuredArrow.proj f.proEtBaseChange.op K) ⋙ colim :=
  NatIso.ofComponents
    (fun G ↦ IsColimit.coconePointUniqueUpToIso
      (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit f.proEtBaseChange.op G K)
      (colimit.isColimit _))
    (fun {G₁ G₂} φ ↦ by
      apply (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit
        f.proEtBaseChange.op G₁ K).hom_ext
      intro T
      have h₁ (G : Y.ProEtᵒᵖ ⥤ Ab.{u + 1}) :=
        IsColimit.comp_coconePointUniqueUpToIso_hom
          (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit f.proEtBaseChange.op G K)
          (colimit.isColimit _) T
      have h₂ := NatTrans.congr_app (f.proEtBaseChange.op.lanUnit.naturality φ) T.left
      dsimp at h₁ h₂ ⊢
      simp only [Functor.lan, Functor.lanUnit, Category.assoc] at h₁ h₂ ⊢
      rw [reassoc_of% (h₁ G₁), ι_colimMap, NatTrans.naturality_assoc, ← reassoc_of% h₂, h₁ G₂]
      rfl)

private instance instPreservesFiniteLimitsProEtLan :
    PreservesFiniteLimits
      (f.proEtBaseChange.op.lan : (Y.ProEtᵒᵖ ⥤ Ab.{u + 1}) ⥤ X.ProEtᵒᵖ ⥤ Ab.{u + 1}) := by
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0}
  intro J _ _
  apply preservesLimitsOfShape_of_evaluation
    (f.proEtBaseChange.op.lan : (Y.ProEtᵒᵖ ⥤ Ab.{u + 1}) ⥤ X.ProEtᵒᵖ ⥤ Ab.{u + 1}) J
  intro K
  have : IsFiltered (CostructuredArrow f.proEtBaseChange.op K) :=
    IsFiltered.of_equivalence (structuredArrowOpEquivalence f.proEtBaseChange (unop K))
  have : HasFilteredColimitsOfSize.{u, u + 1} Ab.{u + 1} :=
    hasFilteredColimitsOfSize_shrink.{u, u + 1, u + 1, u + 1} (C := Ab.{u + 1})
  have : AB5OfSize.{u, u + 1} Ab.{u + 1} := inferInstance
  have : PreservesFiniteLimits
      (colim : (CostructuredArrow f.proEtBaseChange.op K ⥤ Ab.{u + 1}) ⥤ Ab.{u + 1}) :=
    HasExactColimitsOfShape.preservesFiniteLimits
  exact preservesLimitsOfShape_of_natIso (proEtLanEvaluationIsoColim f K).symm

/-- Inverse image `f.proEtBaseChange.sheafPullback Ab.{u + 1}` preserves finite limits. -/
instance instPreservesFiniteLimitsProEtSheafPullback :
    PreservesFiniteLimits
      (f.proEtBaseChange.sheafPullback Ab.{u + 1} (ProEt.topology Y) (ProEt.topology X)) :=
  Functor.sheafPullbackConstruction.preservesFiniteLimits f.proEtBaseChange Ab.{u + 1}
    (ProEt.topology Y) (ProEt.topology X)

private noncomputable abbrev proEtPushforward {A B : Scheme.{u}} (h : A ⟶ B) :=
  h.proEtBaseChange.sheafPushforwardContinuous Ab.{u + 1} (ProEt.topology B) (ProEt.topology A)

private noncomputable abbrev proEtPullback {A B : Scheme.{u}} (h : A ⟶ B) :=
  h.proEtBaseChange.sheafPullback Ab.{u + 1} (ProEt.topology B) (ProEt.topology A)

private noncomputable abbrev proEtAdj {A B : Scheme.{u}} (h : A ⟶ B) :=
  h.proEtBaseChange.sheafAdjunctionContinuous Ab.{u + 1} (ProEt.topology B) (ProEt.topology A)

private noncomputable abbrev proEtConstIso {A B : Scheme.{u}} (h : A ⟶ B) :=
  h.proEtBaseChange.sheafPullbackConstantSheafIso Ab.{u + 1}
    (ProEt.topology B) (ProEt.topology A) (AddCommGrpCat.of (ULift.{u + 1} ℤ))

private noncomputable def ellAdicPushforwardComparison (ℓ : ℕ) [Fact ℓ.Prime] :
    uliftEllAdicSheaf Y ℓ ⟶ (proEtPushforward f).obj (uliftEllAdicSheaf X ℓ) where
  hom :=
    { app U := AddCommGrpCat.ofHom
        { toFun (g : ULift.{u + 1} C(U.unop.left, ℤ_[ℓ])) :=
            ULift.up (g.down.comp (pullback.fst U.unop.hom f).base.hom)
          map_zero' := by apply ULift.ext; exact ContinuousMap.ext fun _ ↦ rfl
          map_add' _ _ := by apply ULift.ext; exact ContinuousMap.ext fun _ ↦ rfl }
      naturality U V h := by
        ext (g : ULift.{u + 1} C(U.unop.left, ℤ_[ℓ]))
        apply ULift.ext
        apply ContinuousMap.ext
        intro x
        have hcomm : (f.proEtBaseChange.map h.unop).left ≫ pullback.fst U.unop.hom f =
            pullback.fst V.unop.hom f ≫ h.unop.left := by
          dsimp [proEtBaseChange, MorphismProperty.Over.pullback]
          exact pullback.lift_fst _ _ _
        exact congrArg (fun k : (f.proEtBaseChange.obj V.unop).left ⟶ U.unop.left ↦
          g.down (k x)) hcomm.symm }

private lemma ellAdicPushforwardComparison_smul (ℓ : ℕ) [Fact ℓ.Prime] (a : ℤ_[ℓ]) :
    uliftEllAdicSheafSmul Y ℓ a ≫ ellAdicPushforwardComparison f ℓ =
      ellAdicPushforwardComparison f ℓ ≫
        (proEtPushforward f).map (uliftEllAdicSheafSmul X ℓ a) := by
  ext U (g : ULift.{u + 1} C(U.unop.left, ℤ_[ℓ]))
  apply ULift.ext
  exact ContinuousMap.ext fun _ ↦ rfl

/-- Canonical comparison morphism `f^* (ulift (Y.ellAdicSheaf ℓ)) ⟶ ulift (X.ellAdicSheaf ℓ)`
adjoint to pulling back continuous `ℤ_[ℓ]`-valued functions along `pullback.fst`. -/
noncomputable def ellAdicPullbackComparison (ℓ : ℕ) [Fact ℓ.Prime] :
    (f.proEtBaseChange.sheafPullback Ab.{u + 1} (ProEt.topology Y) (ProEt.topology X)).obj
      ((sheafCompose (ProEt.topology Y) AddCommGrpCat.uliftFunctor.{u + 1}).obj
        (Y.ellAdicSheaf ℓ)) ⟶
    (sheafCompose (ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj (X.ellAdicSheaf ℓ) :=
  ((proEtAdj f).homEquiv _ _).symm (ellAdicPushforwardComparison f ℓ)

/-- `ellAdicPullbackComparison` commutes with `ℤ_[ℓ]`-scalar multiplication on the coefficient
sheaves. -/
theorem ellAdicPullbackComparison_smul (ℓ : ℕ) [Fact ℓ.Prime] (a : ℤ_[ℓ]) :
    (f.proEtBaseChange.sheafPullback Ab.{u + 1} (ProEt.topology Y) (ProEt.topology X)).map
      ((sheafCompose (ProEt.topology Y) AddCommGrpCat.uliftFunctor.{u + 1}).map
        (Y.ellAdicSheafSmul ℓ a)) ≫ f.ellAdicPullbackComparison ℓ =
      f.ellAdicPullbackComparison ℓ ≫
        (sheafCompose (ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).map
          (X.ellAdicSheafSmul ℓ a) := by
  apply ((proEtAdj f).homEquiv _ _).injective
  rw [(proEtAdj f).homEquiv_naturality_left, (proEtAdj f).homEquiv_naturality_right]
  dsimp [ellAdicPullbackComparison]
  rw [Equiv.apply_symm_apply]
  exact ellAdicPushforwardComparison_smul f ℓ a

private lemma ext_map_pullback_eq_of_natTrans
    {A : Type (u + 2)} [Category.{u + 1} A] [Abelian A] [HasExt.{u + 1} A]
    {B : Type (u + 2)} [Category.{u + 1} B] [Abelian B] [HasExt.{u + 1} B]
    {pb₁ pb₂ : A ⥤ B}
    [pb₁.Additive] [pb₂.Additive] [PreservesFiniteLimits pb₁] [PreservesFiniteColimits pb₁]
    [PreservesFiniteLimits pb₂] [PreservesFiniteColimits pb₂] (τ : pb₁ ⟶ pb₂)
    {P_A G : A} {P_B H : B}
    {c₁ : P_B ⟶ pb₁.obj P_A} {c₂ : P_B ⟶ pb₂.obj P_A}
    (hc : c₁ ≫ τ.app P_A = c₂)
    {φ₁ : pb₁.obj G ⟶ H} {φ₂ : pb₂.obj G ⟶ H}
    (hφ : τ.app G ≫ φ₂ = φ₁) (n : ℕ) (x : Abelian.Ext P_A G n) :
    ((Abelian.Ext.mk₀ c₁).comp (x.mapExactFunctor pb₁) (zero_add n)).comp
        (Abelian.Ext.mk₀ φ₁) (add_zero n) =
      ((Abelian.Ext.mk₀ c₂).comp (x.mapExactFunctor pb₂) (zero_add n)).comp
        (Abelian.Ext.mk₀ φ₂) (add_zero n) := by
  rw [← hφ, ← Abelian.Ext.mk₀_comp_mk₀,
    ← Abelian.Ext.comp_assoc _ (Abelian.Ext.mk₀ (τ.app G)) (Abelian.Ext.mk₀ φ₂)
      (add_zero n) (add_zero 0) (add_zero n),
    Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ c₁) (x.mapExactFunctor pb₁)
      (Abelian.Ext.mk₀ (τ.app G)) (zero_add n) (add_zero n) (zero_add n),
    Abelian.Ext.mapExactFunctor_comp_mk₀_natTransApp x τ,
    ← Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ c₁) (Abelian.Ext.mk₀ (τ.app P_A))
      (x.mapExactFunctor pb₂) (zero_add 0) (zero_add n) (zero_add n),
    Abelian.Ext.mk₀_comp_mk₀, hc]

private lemma ext_map_pullback_id_eq
    {A : Type (u + 2)} [Category.{u + 1} A] [Abelian A] [HasExt.{u + 1} A]
    {pb : A ⥤ A} [pb.Additive] [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
    (τ : pb ⟶ 𝟭 A) {P G : A} {c : P ⟶ pb.obj P}
    (hc : c ≫ τ.app P = 𝟙 P) {φ : pb.obj G ⟶ G} (hφ : τ.app G ≫ 𝟙 G = φ)
    (n : ℕ) (x : Abelian.Ext P G n) :
    ((Abelian.Ext.mk₀ c).comp (x.mapExactFunctor pb) (zero_add n)).comp
        (Abelian.Ext.mk₀ φ) (add_zero n) = x := by
  rw [ext_map_pullback_eq_of_natTrans τ hc hφ n x, Abelian.Ext.id_mapExactFunctor,
    Abelian.Ext.mk₀_id_comp]
  exact Abelian.Ext.comp_mk₀_id x

private lemma ext_map_pullback_comp_eq
    {A : Type (u + 2)} [Category.{u + 1} A] [Abelian A] [HasExt.{u + 1} A]
    {B : Type (u + 2)} [Category.{u + 1} B] [Abelian B] [HasExt.{u + 1} B]
    {C : Type (u + 2)} [Category.{u + 1} C] [Abelian C] [HasExt.{u + 1} C]
    {pb₁₂ : C ⥤ A} {pb₂ : C ⥤ B} {pb₁ : B ⥤ A}
    [pb₁₂.Additive] [pb₂.Additive] [pb₁.Additive]
    [PreservesFiniteLimits pb₁₂] [PreservesFiniteColimits pb₁₂]
    [PreservesFiniteLimits pb₂] [PreservesFiniteColimits pb₂]
    [PreservesFiniteLimits pb₁] [PreservesFiniteColimits pb₁]
    (τ : pb₁₂ ⟶ pb₂ ⋙ pb₁)
    {P_C G : C} {P_B H : B} {P_A K : A}
    {c₁₂ : P_A ⟶ pb₁₂.obj P_C} {c₁ : P_A ⟶ pb₁.obj P_B} {c₂ : P_B ⟶ pb₂.obj P_C}
    (hc : c₁₂ ≫ τ.app P_C = c₁ ≫ pb₁.map c₂)
    {φ₁₂ : pb₁₂.obj G ⟶ K} {φ₂ : pb₂.obj G ⟶ H} {φ₁ : pb₁.obj H ⟶ K}
    (hφ : τ.app G ≫ (pb₁.map φ₂ ≫ φ₁) = φ₁₂)
    (n : ℕ) (x : Abelian.Ext P_C G n) :
    ((Abelian.Ext.mk₀ c₁₂).comp (x.mapExactFunctor pb₁₂) (zero_add n)).comp
        (Abelian.Ext.mk₀ φ₁₂) (add_zero n) =
      ((Abelian.Ext.mk₀ c₁).comp
          ((((Abelian.Ext.mk₀ c₂).comp (x.mapExactFunctor pb₂) (zero_add n)).comp
            (Abelian.Ext.mk₀ φ₂) (add_zero n)).mapExactFunctor pb₁) (zero_add n)).comp
        (Abelian.Ext.mk₀ φ₁) (add_zero n) := by
  rw [ext_map_pullback_eq_of_natTrans τ hc hφ n x, Abelian.Ext.comp_mapExactFunctor,
    Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_comp,
    Abelian.Ext.mapExactFunctor_mk₀, Abelian.Ext.mapExactFunctor_mk₀,
    ← Abelian.Ext.mk₀_comp_mk₀, ← Abelian.Ext.mk₀_comp_mk₀,
    Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ c₁) (Abelian.Ext.mk₀ (pb₁.map c₂))
      ((x.mapExactFunctor pb₂).mapExactFunctor pb₁) (zero_add 0) (zero_add n) (zero_add n),
    ← Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ c₁)
      ((Abelian.Ext.mk₀ (pb₁.map c₂)).comp ((x.mapExactFunctor pb₂).mapExactFunctor pb₁)
        (zero_add n))
      (Abelian.Ext.mk₀ (pb₁.map φ₂)) (zero_add n) (add_zero n) (zero_add n),
    Abelian.Ext.comp_assoc _ (Abelian.Ext.mk₀ (pb₁.map φ₂)) (Abelian.Ext.mk₀ φ₁)
      (add_zero n) (add_zero 0) (add_zero n)]

private lemma ext_map_pullback_naturality
    {A : Type (u + 2)} [Category.{u + 1} A] [Abelian A] [HasExt.{u + 1} A]
    {B : Type (u + 2)} [Category.{u + 1} B] [Abelian B] [HasExt.{u + 1} B]
    (pb : A ⥤ B) [pb.Additive] [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
    {P_A G : A} {P_B H : B}
    (c : P_B ⟶ pb.obj P_A) (φ : pb.obj G ⟶ H)
    {sG : G ⟶ G} {sH : H ⟶ H} (hcomm : pb.map sG ≫ φ = φ ≫ sH)
    (n : ℕ) (x : Abelian.Ext P_A G n) :
    ((Abelian.Ext.mk₀ c).comp ((x.comp (Abelian.Ext.mk₀ sG) (add_zero n)).mapExactFunctor pb)
        (zero_add n)).comp (Abelian.Ext.mk₀ φ) (add_zero n) =
      (((Abelian.Ext.mk₀ c).comp (x.mapExactFunctor pb) (zero_add n)).comp
        (Abelian.Ext.mk₀ φ) (add_zero n)).comp (Abelian.Ext.mk₀ sH) (add_zero n) := by
  rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
    ← Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ c) (x.mapExactFunctor pb)
      (Abelian.Ext.mk₀ (pb.map sG)) (zero_add n) (add_zero n) (zero_add n),
    Abelian.Ext.comp_assoc _ (Abelian.Ext.mk₀ (pb.map sG)) (Abelian.Ext.mk₀ φ)
      (add_zero n) (add_zero 0) (add_zero n),
    Abelian.Ext.mk₀_comp_mk₀, hcomm, ← Abelian.Ext.mk₀_comp_mk₀,
    ← Abelian.Ext.comp_assoc _ (Abelian.Ext.mk₀ φ) (Abelian.Ext.mk₀ sH)
      (add_zero n) (add_zero 0) (add_zero n)]

/-- Contravariant `ℤ_[ℓ]`-linear pullback on $\ell$-adic cohomology
`f^* : Y.EllAdicCohomology ℓ n →ₗ[ℤ_[ℓ]] X.EllAdicCohomology ℓ n` along `f : X ⟶ Y`. -/
noncomputable def ellAdicCohomologyPullback (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    Y.EllAdicCohomology ℓ n →ₗ[ℤ_[ℓ]] X.EllAdicCohomology ℓ n where
  toFun x :=
    Sheaf.H.map (f.ellAdicPullbackComparison ℓ) n
      (Sheaf.H.pullback (proEtPullback f) (proEtConstIso f).inv (uliftEllAdicSheaf Y ℓ) n x)
  map_add' x y := by
    let x' : (uliftEllAdicSheaf Y ℓ).H n := x
    let y' : (uliftEllAdicSheaf Y ℓ).H n := y
    change Sheaf.H.map (f.ellAdicPullbackComparison ℓ) n
        (Sheaf.H.pullback (proEtPullback f) (proEtConstIso f).inv
          (uliftEllAdicSheaf Y ℓ) n (x' + y')) = _
    rw [map_add, map_add]
    rfl
  map_smul' a x := by
    let y : (uliftEllAdicSheaf Y ℓ).H n := x
    change Sheaf.H.map (f.ellAdicPullbackComparison ℓ) n
        (Sheaf.H.pullback (proEtPullback f) (proEtConstIso f).inv (uliftEllAdicSheaf Y ℓ) n
          (Sheaf.H.map (uliftEllAdicSheafSmul Y ℓ a) n y)) =
      Sheaf.H.map (uliftEllAdicSheafSmul X ℓ a) n
        (Sheaf.H.map (f.ellAdicPullbackComparison ℓ) n
          (Sheaf.H.pullback (proEtPullback f) (proEtConstIso f).inv (uliftEllAdicSheaf Y ℓ) n y))
    simp only [Sheaf.H.map_apply, Sheaf.H.pullback_apply]
    exact ext_map_pullback_naturality (proEtPullback f) (proEtConstIso f).inv
      (f.ellAdicPullbackComparison ℓ) (f.ellAdicPullbackComparison_smul ℓ a) n y

/-- Definitional expansion of `AlgebraicGeometry.Scheme.Hom.ellAdicCohomologyPullback`. -/
theorem ellAdicCohomologyPullback_apply (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    (x : Y.EllAdicCohomology ℓ n) :
    f.ellAdicCohomologyPullback ℓ n x =
      Sheaf.H.map (f.ellAdicPullbackComparison ℓ) n
        (Sheaf.H.pullback
          (f.proEtBaseChange.sheafPullback Ab.{u + 1} (ProEt.topology Y) (ProEt.topology X))
          (f.proEtBaseChange.sheafPullbackConstantSheafIso Ab.{u + 1}
            (ProEt.topology Y) (ProEt.topology X) (AddCommGrpCat.of (ULift ℤ))).inv
          ((sheafCompose (ProEt.topology Y) AddCommGrpCat.uliftFunctor.{u + 1}).obj
            (Y.ellAdicSheaf ℓ)) n x) := (rfl)

/-- Contravariant `AlgebraicClosure ℚ_[ℓ]`-linear pullback on algebraically closed $\ell$-adic
cohomology along `f : X ⟶ Y`. -/
noncomputable def ellAdicCohomologyAlgClosedPullback (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    Y.EllAdicCohomologyAlgClosed ℓ n →ₗ[AlgebraicClosure ℚ_[ℓ]]
      X.EllAdicCohomologyAlgClosed ℓ n :=
  (f.ellAdicCohomologyPullback ℓ n).baseChange (AlgebraicClosure ℚ_[ℓ])

/-- Definitional expansion of `AlgebraicGeometry.Scheme.Hom.ellAdicCohomologyAlgClosedPullback`. -/
theorem ellAdicCohomologyAlgClosedPullback_def (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    f.ellAdicCohomologyAlgClosedPullback ℓ n =
      (f.ellAdicCohomologyPullback ℓ n).baseChange (AlgebraicClosure ℚ_[ℓ]) := (rfl)

private noncomputable def sheafIsoOfNatIso {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {F G : Sheaf J Ab.{u + 1}} (e : F.obj ≅ G.obj) : F ≅ G where
  hom := ⟨e.hom⟩
  inv := ⟨e.inv⟩
  hom_inv_id := Sheaf.hom_ext e.hom_inv_id
  inv_hom_id := Sheaf.hom_ext e.inv_hom_id

private noncomputable def pullbackIdRightSchemeIso {S T : Scheme.{u}} (h : T ⟶ S) :
    pullback h (𝟙 S) ≅ T where
  hom := pullback.fst h (𝟙 S)
  inv := pullback.lift (𝟙 T) h (by simp)
  hom_inv_id := by
    apply pullback.hom_ext
    · simp
    · simpa [Category.comp_id] using pullback.condition (f := h) (g := 𝟙 S)
  inv_hom_id := by simp

private lemma weaklyEtale_hasPullbacksAlong {A B : Scheme.{u}} (h : A ⟶ B) :
    MorphismProperty.HasPullbacksAlong (@WeaklyEtale) h := ⟨fun _ _ ↦ inferInstance⟩

private lemma weaklyEtale_isStableUnderBaseChangeAlong {A B : Scheme.{u}} (h : A ⟶ B) :
    MorphismProperty.IsStableUnderBaseChangeAlong (@WeaklyEtale) h :=
  ⟨fun hpb hW ↦ @MorphismProperty.IsStableUnderBaseChange.of_isPullback _ _
    @WeaklyEtale WeaklyEtale.instIsStableUnderBaseChangeScheme _ _ _ _ _ _ _ _ hpb hW⟩

private noncomputable def proEtBaseChangeIdIso (S : Scheme.{u}) :
    Hom.proEtBaseChange (𝟙 S) ≅ 𝟭 S.ProEt :=
  NatIso.ofComponents
    (fun U ↦ MorphismProperty.Over.isoMk (pullbackIdRightSchemeIso U.hom) (by
      change pullback.fst U.hom (𝟙 S) ≫ U.hom = pullback.snd U.hom (𝟙 S)
      simpa using pullback.condition (f := U.hom) (g := 𝟙 S)))
    (fun {U V} h ↦ by
      apply (ProEt.forget S).map_injective
      ext
      dsimp [proEtBaseChange, MorphismProperty.Over.pullback, pullbackIdRightSchemeIso]
      exact pullback.lift_fst _ _ _)

private noncomputable def proEtPushforwardIdIso (S : Scheme.{u}) :
    proEtPushforward (𝟙 S) ≅ 𝟭 (Sheaf (ProEt.topology S) Ab.{u + 1}) :=
  NatIso.ofComponents
    (fun F ↦ sheafIsoOfNatIso (Functor.isoWhiskerRight (NatIso.op (proEtBaseChangeIdIso S)).symm
      F.obj))
    (fun {F G} η ↦ by
      apply Sheaf.hom_ext; apply NatTrans.ext; funext U
      exact (η.hom.naturality ((proEtBaseChangeIdIso S).inv.app U.unop).op).symm)

/-- Pullback on $\ell$-adic cohomology along the identity morphism is the identity linear map. -/
@[simp]
theorem ellAdicCohomologyPullback_id (S : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    Hom.ellAdicCohomologyPullback (𝟙 S) ℓ n = LinearMap.id := by
  let adj₁ := proEtAdj (𝟙 S)
  let adj₂ := (Adjunction.id (C := Sheaf (ProEt.topology S) Ab.{u + 1})).ofNatIsoRight
    (proEtPushforwardIdIso S).symm
  let τ := Adjunction.leftAdjointUniq adj₁ adj₂
  have hc : (proEtConstIso (𝟙 S)).inv ≫ τ.hom.app _ = 𝟙 _ := by
    rw [Iso.inv_comp_eq, Category.comp_id]
    let adj := (sheafificationAdjunction (ProEt.topology S) Ab.{u + 1}).comp adj₁
    apply (adj.homEquiv _ _).injective
    have hR := Functor.homEquiv_sheafPullbackConstantSheafHom_comp
      (Hom.proEtBaseChange (𝟙 S)) Ab.{u + 1} (ProEt.topology S) (ProEt.topology S)
      (AddCommGrpCat.of (ULift.{u + 1} ℤ)) (𝟙 _)
    rw [Category.comp_id] at hR
    rw [Functor.sheafPullbackConstantSheafIso_hom]
    change adj.homEquiv _ _ (τ.hom.app _) =
      adj.homEquiv _ _ ((Hom.proEtBaseChange (𝟙 S)).sheafPullbackConstantSheafHom Ab.{u + 1}
        (ProEt.topology S) (ProEt.topology S) (AddCommGrpCat.of (ULift.{u + 1} ℤ)))
    rw [hR, Adjunction.comp_homEquiv, Equiv.trans_apply,
      Adjunction.homEquiv_leftAdjointUniq_hom_app,
      Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app]
    apply NatTrans.ext; funext U
    simp only [adj₂, Adjunction.ofNatIsoRight_unit, Functor.whiskerLeft_app,
      Adjunction.id_unit, Category.id_comp]
    dsimp [proEtPushforwardIdIso, sheafIsoOfNatIso]
    simp only [Category.comp_id]
    have hnat := (toSheafify (ProEt.topology S)
      ((Functor.const S.ProEtᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).naturality
      ((proEtBaseChangeIdIso S).hom.app U.unop).op
    simp only [Functor.const_obj_map] at hnat
    exact hnat.symm
  have hφ : τ.hom.app (uliftEllAdicSheaf S ℓ) ≫ 𝟙 _ =
      Hom.ellAdicPullbackComparison (𝟙 S) ℓ := by
    rw [Category.comp_id]
    apply (adj₁.homEquiv _ _).injective
    rw [Adjunction.homEquiv_leftAdjointUniq_hom_app]
    simp only [adj₂, Adjunction.ofNatIsoRight_unit, Functor.whiskerLeft_app,
      Adjunction.id_unit, Category.id_comp]
    dsimp [ellAdicPullbackComparison]
    rw [Equiv.apply_symm_apply]
    ext U (g : ULift.{u + 1} C(U.unop.left, ℤ_[ℓ]))
    rfl
  ext x
  let y : (uliftEllAdicSheaf S ℓ).H n := x
  change Sheaf.H.map (Hom.ellAdicPullbackComparison (𝟙 S) ℓ) n
      (Sheaf.H.pullback (proEtPullback (𝟙 S)) (proEtConstIso (𝟙 S)).inv
        (uliftEllAdicSheaf S ℓ) n y) = y
  rw [Sheaf.H.map_apply, Sheaf.H.pullback_apply]
  exact ext_map_pullback_id_eq τ.hom hc hφ n y

private noncomputable def proEtBaseChangeCompIso :
    (f ≫ g).proEtBaseChange ≅ g.proEtBaseChange ⋙ f.proEtBaseChange :=
  have := weaklyEtale_hasPullbacksAlong f; have := weaklyEtale_hasPullbacksAlong g
  have := weaklyEtale_isStableUnderBaseChangeAlong f
  have := weaklyEtale_isStableUnderBaseChangeAlong g
  MorphismProperty.Over.pullbackComp (P := @WeaklyEtale) (Q := ⊤) f g

private noncomputable def proEtPushforwardCompIso :
    proEtPushforward (f ≫ g) ≅ proEtPushforward f ⋙ proEtPushforward g :=
  NatIso.ofComponents
    (fun F ↦ sheafIsoOfNatIso (Functor.isoWhiskerRight
      (NatIso.op (proEtBaseChangeCompIso f g)).symm F.obj))
    (fun {F G} η ↦ by
      apply Sheaf.hom_ext; apply NatTrans.ext; funext U
      exact (η.hom.naturality ((proEtBaseChangeCompIso f g).inv.app U.unop).op).symm)

private lemma proEtPullbackComp_const_hom
    (τ : proEtPullback (f ≫ g) ≅ proEtPullback g ⋙ proEtPullback f)
    (hτ : τ = Adjunction.leftAdjointUniq (proEtAdj (f ≫ g))
      (((proEtAdj g).comp (proEtAdj f)).ofNatIsoRight (proEtPushforwardCompIso f g).symm)) :
    (proEtConstIso (f ≫ g)).inv ≫ τ.hom.app _ =
      (proEtConstIso f).inv ≫ (proEtPullback f).map (proEtConstIso g).inv := by
  suffices h : τ.hom.app _ ≫ (proEtPullback f).map (proEtConstIso g).hom ≫
      (proEtConstIso f).hom = (proEtConstIso (f ≫ g)).hom by
    rw [Iso.inv_comp_eq, ← h]
    simp only [Category.assoc]
    rw [Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  let adj₁ := proEtAdj (f ≫ g)
  let adj := (sheafificationAdjunction (ProEt.topology Z) Ab.{u + 1}).comp adj₁
  apply (adj.homEquiv _ _).injective
  have hR := Functor.homEquiv_sheafPullbackConstantSheafHom_comp
    (f ≫ g).proEtBaseChange Ab.{u + 1} (ProEt.topology Z) (ProEt.topology X)
    (AddCommGrpCat.of (ULift.{u + 1} ℤ)) (𝟙 _)
  rw [Category.comp_id] at hR
  conv_rhs => rw [Functor.sheafPullbackConstantSheafIso_hom]
  change adj.homEquiv _ _
      (τ.hom.app _ ≫ (proEtPullback f).map (proEtConstIso g).hom ≫ (proEtConstIso f).hom) =
    adj.homEquiv _ _ ((f ≫ g).proEtBaseChange.sheafPullbackConstantSheafHom Ab.{u + 1}
      (ProEt.topology Z) (ProEt.topology X) (AddCommGrpCat.of (ULift.{u + 1} ℤ)))
  rw [hR]
  have hL1 : adj₁.homEquiv _ _
      (τ.hom.app _ ≫ (proEtPullback f).map (proEtConstIso g).hom ≫ (proEtConstIso f).hom) =
      (((proEtAdj g).comp (proEtAdj f)).homEquiv _ _
        ((proEtPullback f).map (proEtConstIso g).hom ≫ (proEtConstIso f).hom)) ≫
        (proEtPushforwardCompIso f g).inv.app _ := by
    subst hτ
    rw [adj₁.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app,
      Adjunction.ofNatIsoRight_unit, NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc,
      ← NatTrans.naturality, ← Category.assoc, ← Adjunction.homEquiv_unit]
    rfl
  have hL2 : (sheafificationAdjunction (ProEt.topology Z) Ab.{u + 1}).homEquiv _ _
      (((proEtAdj g).comp (proEtAdj f)).homEquiv _ _
        ((proEtPullback f).map (proEtConstIso g).hom ≫ (proEtConstIso f).hom)) =
      Functor.whiskerLeft (g.proEtBaseChange ⋙ f.proEtBaseChange).op
        ((sheafificationAdjunction (ProEt.topology X) Ab.{u + 1}).homEquiv
          ((Functor.const X.ProEtᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) _ (𝟙 _)) := by
    have hstep : (proEtAdj f).homEquiv _ _
        ((proEtPullback f).map (proEtConstIso g).hom ≫ (proEtConstIso f).hom) =
        g.proEtBaseChange.sheafPullbackConstantSheafHom Ab.{u + 1}
            (ProEt.topology Z) (ProEt.topology Y) (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ≫
          (proEtAdj f).homEquiv _ _
            (f.proEtBaseChange.sheafPullbackConstantSheafHom Ab.{u + 1}
              (ProEt.topology Y) (ProEt.topology X) (AddCommGrpCat.of (ULift.{u + 1} ℤ))) := by
      rw [(proEtAdj f).homEquiv_naturality_left (proEtConstIso g).hom (proEtConstIso f).hom,
        Functor.sheafPullbackConstantSheafIso_hom, Functor.sheafPullbackConstantSheafIso_hom]
      rfl
    have hfEq := Functor.homEquiv_sheafPullbackConstantSheafHom_comp
      f.proEtBaseChange Ab.{u + 1} (ProEt.topology Y) (ProEt.topology X)
      (AddCommGrpCat.of (ULift.{u + 1} ℤ)) (𝟙 _)
    rw [Category.comp_id, Adjunction.comp_homEquiv, Equiv.trans_apply] at hfEq
    have hgEq := Functor.homEquiv_sheafPullbackConstantSheafHom_comp
      g.proEtBaseChange Ab.{u + 1} (ProEt.topology Z) (ProEt.topology Y)
      (AddCommGrpCat.of (ULift.{u + 1} ℤ))
      ((proEtAdj f).homEquiv _ _ (f.proEtBaseChange.sheafPullbackConstantSheafHom Ab.{u + 1}
        (ProEt.topology Y) (ProEt.topology X) (AddCommGrpCat.of (ULift.{u + 1} ℤ))))
    rw [Adjunction.comp_homEquiv, Equiv.trans_apply] at hgEq
    exact (congrArg (fun k ↦ (sheafificationAdjunction (ProEt.topology Z) Ab.{u + 1}).homEquiv _ _
      ((proEtAdj g).homEquiv _ _ k)) hstep).trans (hgEq.trans (by rw [hfEq]; rfl))
  have hL : adj.homEquiv _ _
      (τ.hom.app _ ≫ (proEtPullback f).map (proEtConstIso g).hom ≫ (proEtConstIso f).hom) =
      ((sheafificationAdjunction (ProEt.topology Z) Ab.{u + 1}).homEquiv _ _
        (((proEtAdj g).comp (proEtAdj f)).homEquiv _ _
          ((proEtPullback f).map (proEtConstIso g).hom ≫ (proEtConstIso f).hom))) ≫
        ((proEtPushforwardCompIso f g).inv.app _).hom := by
    rw [Adjunction.comp_homEquiv, Equiv.trans_apply]
    exact (congrArg ((sheafificationAdjunction (ProEt.topology Z) Ab.{u + 1}).homEquiv _ _)
      hL1).trans ((sheafificationAdjunction (ProEt.topology Z) Ab.{u + 1}).homEquiv_naturality_right
        _ _)
  rw [hL, hL2]
  simp only [Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app]
  apply NatTrans.ext; funext U
  dsimp [proEtPushforwardCompIso, sheafIsoOfNatIso]
  simp only [Category.comp_id]
  have hnat := (toSheafify (ProEt.topology X)
    ((Functor.const X.ProEtᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).naturality
    ((proEtBaseChangeCompIso f g).hom.app U.unop).op
  simp only [Functor.const_obj_map] at hnat
  exact hnat.symm

/-- Contravariant functoriality of `ellAdicCohomologyPullback` under scheme composition:
`(f ≫ g)^* = f^* ∘ g^*`. -/
theorem ellAdicCohomologyPullback_comp (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    (f ≫ g).ellAdicCohomologyPullback ℓ n =
      (f.ellAdicCohomologyPullback ℓ n).comp (g.ellAdicCohomologyPullback ℓ n) := by
  let adj₁ := proEtAdj (f ≫ g)
  let adj₂ := ((proEtAdj g).comp (proEtAdj f)).ofNatIsoRight (proEtPushforwardCompIso f g).symm
  let τ := Adjunction.leftAdjointUniq adj₁ adj₂
  have hc := proEtPullbackComp_const_hom f g τ rfl
  let φ₂ : (proEtPullback g ⋙ proEtPullback f).obj (uliftEllAdicSheaf Z ℓ) ⟶
      uliftEllAdicSheaf X ℓ :=
    (proEtPullback f).map (g.ellAdicPullbackComparison ℓ) ≫ f.ellAdicPullbackComparison ℓ
  have hφ : τ.hom.app (uliftEllAdicSheaf Z ℓ) ≫ φ₂ = (f ≫ g).ellAdicPullbackComparison ℓ := by
    apply (adj₁.homEquiv _ _).injective
    rw [adj₁.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app,
      Adjunction.ofNatIsoRight_unit, NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc,
      ← NatTrans.naturality, ← Category.assoc]
    dsimp [ellAdicPullbackComparison]
    rw [Equiv.apply_symm_apply]
    have hcomp : ((proEtAdj g).comp (proEtAdj f)).homEquiv _ _ φ₂ =
        ellAdicPushforwardComparison g ℓ ≫
          (proEtPushforward g).map (ellAdicPushforwardComparison f ℓ) := by
      dsimp [φ₂]
      rw [Adjunction.comp_homEquiv, Equiv.trans_apply, Adjunction.homEquiv_naturality_left,
        Adjunction.homEquiv_naturality_right]
      dsimp [ellAdicPullbackComparison]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change (((proEtAdj g).comp (proEtAdj f)).homEquiv _ _ φ₂) ≫
        (proEtPushforwardCompIso f g).inv.app (uliftEllAdicSheaf X ℓ) = _
    rw [hcomp]
    ext U (h : ULift.{u + 1} C(U.unop.left, ℤ_[ℓ]))
    apply ULift.ext; apply ContinuousMap.ext; intro x
    have hfst : ((proEtBaseChangeCompIso f g).hom.app U.unop).left ≫
        pullback.fst (pullback.snd U.unop.hom g) f ≫ pullback.fst U.unop.hom g =
        pullback.fst U.unop.hom (f ≫ g) := by
      have := weaklyEtale_hasPullbacksAlong f; have := weaklyEtale_hasPullbacksAlong g
      have := weaklyEtale_isStableUnderBaseChangeAlong f
      have := weaklyEtale_isStableUnderBaseChangeAlong g
      exact MorphismProperty.Over.pullbackComp_left_fst_fst (P := @WeaklyEtale) (Q := ⊤) f g U.unop
    exact congrArg (fun k : ((f ≫ g).proEtBaseChange.obj U.unop).left ⟶ U.unop.left ↦
      h.down (k x)) hfst
  ext x
  let y : (uliftEllAdicSheaf Z ℓ).H n := x
  change Sheaf.H.map ((f ≫ g).ellAdicPullbackComparison ℓ) n
      (Sheaf.H.pullback (proEtPullback (f ≫ g)) (proEtConstIso (f ≫ g)).inv
        (uliftEllAdicSheaf Z ℓ) n y) =
    Sheaf.H.map (f.ellAdicPullbackComparison ℓ) n
      (Sheaf.H.pullback (proEtPullback f) (proEtConstIso f).inv (uliftEllAdicSheaf Y ℓ) n
        (Sheaf.H.map (g.ellAdicPullbackComparison ℓ) n
          (Sheaf.H.pullback (proEtPullback g) (proEtConstIso g).inv
            (uliftEllAdicSheaf Z ℓ) n y)))
  simp only [Sheaf.H.map_apply, Sheaf.H.pullback_apply]
  exact ext_map_pullback_comp_eq τ.hom hc hφ n y

/-- Pullback on algebraically closed $\ell$-adic cohomology along the identity is the identity. -/
@[simp]
theorem ellAdicCohomologyAlgClosedPullback_id (S : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    Hom.ellAdicCohomologyAlgClosedPullback (𝟙 S) ℓ n = LinearMap.id := by
  rw [ellAdicCohomologyAlgClosedPullback_def, ellAdicCohomologyPullback_id]
  exact LinearMap.baseChange_id

/-- Contravariant functoriality of `ellAdicCohomologyAlgClosedPullback` under composition. -/
theorem ellAdicCohomologyAlgClosedPullback_comp (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    (f ≫ g).ellAdicCohomologyAlgClosedPullback ℓ n =
      (f.ellAdicCohomologyAlgClosedPullback ℓ n).comp
        (g.ellAdicCohomologyAlgClosedPullback ℓ n) := by
  rw [ellAdicCohomologyAlgClosedPullback_def, ellAdicCohomologyAlgClosedPullback_def,
    ellAdicCohomologyAlgClosedPullback_def, ellAdicCohomologyPullback_comp]
  exact LinearMap.baseChange_comp _ _

/-- Degree-`0` pullback on $\ell$-adic cohomology corresponds under
`ellAdicCohomologyZeroLinearEquiv` to precomposition of continuous functions with `f.base.hom`. -/
theorem ellAdicCohomologyZeroLinearEquiv_ellAdicCohomologyPullback (ℓ : ℕ) [Fact ℓ.Prime]
    (x : Y.EllAdicCohomology ℓ 0) :
    ellAdicCohomologyZeroLinearEquiv X ℓ (f.ellAdicCohomologyPullback ℓ 0 x) =
      (ellAdicCohomologyZeroLinearEquiv Y ℓ x).comp f.base.hom := by
  let x' : (uliftEllAdicSheaf Y ℓ).H 0 := x
  let y' : (uliftEllAdicSheaf X ℓ).H 0 := f.ellAdicCohomologyPullback ℓ 0 x
  let T_Y : Y.ProEt := ProEt.mk (𝟙 Y)
  let hT_Y : IsTerminal T_Y := ProEt.isTerminalMkId Y
  let hT_X : IsTerminal (ProEt.mk (𝟙 X)) := ProEt.isTerminalMkId X
  let huT : IsTerminal (f.proEtBaseChange.obj T_Y) :=
    IsTerminal.isTerminalObj f.proEtBaseChange T_Y hT_Y
  let eT : ProEt.mk (𝟙 X) ≅ f.proEtBaseChange.obj T_Y := hT_X.uniqueUpToIso huT
  let g0 : X ⟶ pullback (𝟙 Y) f := eT.hom.left
  have heT_fst : g0 ≫ pullback.fst (𝟙 Y) f = f := by
    have hcond : pullback.fst (𝟙 Y) f = pullback.snd (𝟙 Y) f ≫ f := by
      simpa using pullback.condition (f := 𝟙 Y) (g := f)
    have hw : g0 ≫ pullback.snd (𝟙 Y) f = 𝟙 X :=
      CategoryTheory.Over.w ((ProEt.forget X).map eT.hom)
    rw [hcond, ← Category.assoc, hw, Category.id_comp]
  have h1 := Sheaf.H.equiv₀_naturality huT (f.ellAdicPullbackComparison ℓ)
    (Sheaf.H.pullback (proEtPullback f) (proEtConstIso f).inv (uliftEllAdicSheaf Y ℓ) 0 x')
  have h2 := Sheaf.H.equiv₀_pullback_sheafPullback (J := ProEt.topology Y) (K := ProEt.topology X)
    f.proEtBaseChange hT_Y huT (uliftEllAdicSheaf Y ℓ) x'
  have h3 : (f.ellAdicPullbackComparison ℓ).hom.app (op (f.proEtBaseChange.obj T_Y))
      (((proEtAdj f).unit.app (uliftEllAdicSheaf Y ℓ)).hom.app (op T_Y)
        (Sheaf.H.equiv₀ (uliftEllAdicSheaf Y ℓ) hT_Y x')) =
      (ellAdicPushforwardComparison f ℓ).hom.app (op T_Y)
        (Sheaf.H.equiv₀ (uliftEllAdicSheaf Y ℓ) hT_Y x') := by
    have hadj : (proEtAdj f).unit.app (uliftEllAdicSheaf Y ℓ) ≫
        (proEtPushforward f).map (f.ellAdicPullbackComparison ℓ) =
        ellAdicPushforwardComparison f ℓ :=
      Equiv.apply_symm_apply ((proEtAdj f).homEquiv _ _) (ellAdicPushforwardComparison f ℓ)
    have hcomp := ConcreteCategory.congr_hom
      (congrArg (fun η ↦ η.hom.app (op T_Y)) hadj)
      (Sheaf.H.equiv₀ (uliftEllAdicSheaf Y ℓ) hT_Y x')
    exact (CategoryTheory.ConcreteCategory.comp_apply _ _ _).symm.trans hcomp
  have hterm : Sheaf.H.equiv₀ (uliftEllAdicSheaf X ℓ) hT_X y' =
      (uliftEllAdicSheaf X ℓ).obj.map eT.hom.op
        (Sheaf.H.equiv₀ (uliftEllAdicSheaf X ℓ) huT y') := by
    obtain ⟨m, hm⟩ := Abelian.Ext.addEquiv₀.symm.surjective y'
    rw [← hm, Sheaf.H.equiv₀, Sheaf.H.equiv₀, AddEquiv.trans_apply, AddEquiv.trans_apply,
      AddEquiv.trans_apply, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
    have hM : (constantSheafAdj (ProEt.topology X) Ab.{u + 1} hT_X).homAddEquiv _ _ m =
        (constantSheafAdj (ProEt.topology X) Ab.{u + 1} huT).homAddEquiv _ _ m ≫
          (uliftEllAdicSheaf X ℓ).obj.map eT.hom.op := by
      have hnat := (toSheafify (ProEt.topology X)
        ((Functor.const X.ProEtᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫ m.hom).naturality
        eT.hom.op
      change (toSheafify (ProEt.topology X)
          ((Functor.const X.ProEtᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫ m.hom).app
          (op (ProEt.mk (𝟙 X))) =
        (toSheafify (ProEt.topology X)
          ((Functor.const X.ProEtᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫ m.hom).app
          (op ((proEtBaseChange f).obj T_Y)) ≫ (uliftEllAdicSheaf X ℓ).obj.map eT.hom.op
      exact (Category.id_comp _).symm.trans hnat
    rw [hM]; rfl
  let gY : C(Y, ℤ_[ℓ]) := ULift.down (Sheaf.H.equiv₀ (uliftEllAdicSheaf Y ℓ) hT_Y x')
  rw [ellAdicCohomologyZeroLinearEquiv_apply, ellAdicCohomologyZeroLinearEquiv_apply]
  change ULift.down (Sheaf.H.equiv₀ (uliftEllAdicSheaf X ℓ) hT_X y') = gY.comp f.base.hom
  rw [hterm, show y' = Sheaf.H.map (f.ellAdicPullbackComparison ℓ) 0
    (Sheaf.H.pullback (proEtPullback f) (proEtConstIso f).inv (uliftEllAdicSheaf Y ℓ) 0 x')
    from rfl, ← h1, h2, h3]
  exact ContinuousMap.ext fun z ↦ congrArg (fun k : X ⟶ Y ↦ gY (k z)) heT_fst

end ProEtBaseChange

end Hom

/-- An isomorphism of schemes `e : X ≅ Y` induces a canonical `AlgebraicClosure ℚ_[ℓ]`-linear
equivalence on algebraically closed $\ell$-adic cohomology in every degree `n`. -/
noncomputable def ellAdicCohomologyAlgClosedIsoOfIso {X Y : Scheme.{u}} (e : X ≅ Y)
    (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    Y.EllAdicCohomologyAlgClosed ℓ n ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
      X.EllAdicCohomologyAlgClosed ℓ n :=
  LinearEquiv.ofLinearMap
    (e.hom.ellAdicCohomologyAlgClosedPullback ℓ n)
    (e.inv.ellAdicCohomologyAlgClosedPullback ℓ n)
    (by
      rw [← Hom.ellAdicCohomologyAlgClosedPullback_comp, e.hom_inv_id,
        Hom.ellAdicCohomologyAlgClosedPullback_id])
    (by
      rw [← Hom.ellAdicCohomologyAlgClosedPullback_comp, e.inv_hom_id,
        Hom.ellAdicCohomologyAlgClosedPullback_id])

/-- The underlying linear map of `ellAdicCohomologyAlgClosedIsoOfIso e ℓ n` is
`e.hom.ellAdicCohomologyAlgClosedPullback ℓ n`. -/
@[simp]
theorem ellAdicCohomologyAlgClosedIsoOfIso_toLinearMap {X Y : Scheme.{u}} (e : X ≅ Y)
    (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    (ellAdicCohomologyAlgClosedIsoOfIso e ℓ n).toLinearMap =
      e.hom.ellAdicCohomologyAlgClosedPullback ℓ n := (rfl)

/-- The underlying linear map of `(ellAdicCohomologyAlgClosedIsoOfIso e ℓ n).symm` is
`e.inv.ellAdicCohomologyAlgClosedPullback ℓ n`. -/
@[simp]
theorem ellAdicCohomologyAlgClosedIsoOfIso_symm_toLinearMap {X Y : Scheme.{u}} (e : X ≅ Y)
    (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    (ellAdicCohomologyAlgClosedIsoOfIso e ℓ n).symm.toLinearMap =
      e.inv.ellAdicCohomologyAlgClosedPullback ℓ n := (rfl)

end AlgebraicGeometry.Scheme
