module

public import PaperLib.Topology.Sheaves.SectionSupport.Basic
public import PaperLib.Topology.Sheaves.SectionSupport.Family
public import PaperLib.Topology.Sheaves.SectionSupport.Pullback
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Sheaves.Over
public import TauCeti.CategoryTheory.Sites.ExtensionByZero
public import TauCeti.Topology.Sheaves.ClosedEmbedding
public import TauCeti.Topology.Sheaves.LocalCohomology.Basic

import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.Topology.Connected.PathConnected

/-!
# Topological Open Extension by Zero and Open-Closed Excision

For a topological space `X`, an open subset `U : Opens X` with subspace `(Opens.toTopCat X).obj U`
and inclusion `j = U.inclusion'`, and its closed complement `Z = (U.compl : Closeds X)` with closed
inclusion `i = U.compl.closedInclusion`, we construct open extension by zero
`TopologicalSpace.Opens.extensionByZero` (`j_!`), prove `j_! ⊣ j⁻¹`, exactness, stalk formulas,
unit invertibility `id ≅ j⁻¹ j_!`, and full faithfulness, and establish the unconditional
open-closed excision short exact sequence `0 ⟶ j_!(j⁻¹ F) ⟶ F ⟶ i_*(i⁻¹ F) ⟶ 0`, section
left-exactness, kernel identification with `F.supportedSectionsSheaf U.compl`, and the concrete
`[Nontrivial]` non-flasqueness witness `j_!(j⁻¹ ℤ_ℝ)` on `ℝ \ {0} ↪ ℝ`.

## Main declarations
* `TopologicalSpace.Opens.extensionByZero`, `TopologicalSpace.Opens.extensionByZeroAdjunction`,
  `TopCat.Sheaf.openExtensionCounit`,
  `TopCat.Sheaf.closedPushforwardUnit`, `TopCat.Sheaf.openClosedShortComplex`,
  `TopCat.Sheaf.openClosedShortComplexFunctor`
* `TopologicalSpace.Opens.extensionByZeroStalkNatIso`,
  `TopologicalSpace.Opens.extensionByZeroStalkIso`,
  `TopologicalSpace.Opens.isZero_stalk_extensionByZero_of_notMem`,
  `TopologicalSpace.Opens.isIso_extensionByZeroAdjunction_unit`,
  `TopologicalSpace.Opens.extensionByZeroCompRestrictIso`,
  `TopologicalSpace.Opens.fullyFaithfulExtensionByZero`
* `TopCat.Sheaf.openClosedShortComplex_shortExact`,
  `TopCat.Sheaf.openClosedSectionsShortComplex_exact`,
  `TopCat.Sheaf.supportedSectionsSheafIsoKernelRestrict`,
  `TopCat.Sheaf.realNonzeroOpen`, `TopCat.Sheaf.realPuncturedExtensionInt`,
  `TopCat.Sheaf.not_isFlasque_realPuncturedExtensionInt`
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace Topology TopCat.Presheaf ZeroObject

universe w₁ w₂ u v

noncomputable section

namespace TopologicalSpace.Opens
section ExtensionFunctor
variable {X : TopCat.{u}} (U : Opens X)
/-- Open extension by zero `j_! : Sh(U, A) ⥤ Sh(X, A)` along `U ↪ X`, defined by transporting
sheaves to `(Opens X) / U`, extending presheaves by zero outside `U`, and sheafifying on `X`. -/
@[expose] def extensionByZero (A : Type v) [Category.{u} A] [HasZeroObject A] [HasZeroMorphisms A]
    [HasWeakSheafify (Opens.grothendieckTopology X) A] :
    ((Opens.toTopCat X).obj U).Sheaf A ⥤ X.Sheaf A :=
  (U.sheafEquivOver (A := A)).inverse ⋙ sheafToPresheaf ((Opens.grothendieckTopology X).over U) A ⋙
    TauCeti.CategoryTheory.PresheafExtensionByZero.functor U ⋙
    presheafToSheaf (Opens.grothendieckTopology X) A

/-- Definitional expansion of `TopologicalSpace.Opens.extensionByZero`. -/
lemma extensionByZero_def (A : Type v) [Category.{u} A] [HasZeroObject A] [HasZeroMorphisms A]
    [HasWeakSheafify (Opens.grothendieckTopology X) A] :
    U.extensionByZero A = (U.sheafEquivOver (A := A)).inverse ⋙
      sheafToPresheaf ((Opens.grothendieckTopology X).over U) A ⋙
      TauCeti.CategoryTheory.PresheafExtensionByZero.functor U ⋙
      presheafToSheaf (Opens.grothendieckTopology X) A := rfl

/-- Action of `TopologicalSpace.Opens.extensionByZero` on a sheaf over `U`. -/
lemma extensionByZero_obj (A : Type v) [Category.{u} A]
    [HasZeroObject A] [HasZeroMorphisms A] [HasWeakSheafify (Opens.grothendieckTopology X) A]
    (G : ((Opens.toTopCat X).obj U).Sheaf A) :
    (U.extensionByZero A).obj G = (presheafToSheaf (Opens.grothendieckTopology X) A).obj
      ((TauCeti.CategoryTheory.PresheafExtensionByZero.functor U).obj
        ((U.sheafEquivOver (A := A)).inverse.obj G).obj) := rfl

/-- Action of `TopologicalSpace.Opens.extensionByZero` on a morphism of sheaves over `U`. -/
lemma extensionByZero_map (A : Type v) [Category.{u} A]
    [HasZeroObject A] [HasZeroMorphisms A] [HasWeakSheafify (Opens.grothendieckTopology X) A]
    {G₁ G₂ : ((Opens.toTopCat X).obj U).Sheaf A} (α : G₁ ⟶ G₂) :
    (U.extensionByZero A).map α = (presheafToSheaf (Opens.grothendieckTopology X) A).map
      ((TauCeti.CategoryTheory.PresheafExtensionByZero.functor U).map
        ((U.sheafEquivOver (A := A)).inverse.map α).hom) := rfl

private def overExtensionAdjunction (A : Type v) [Category.{u} A]
    [HasZeroObject A] [HasZeroMorphisms A] [HasSheafify (Opens.grothendieckTopology X) A] :
    (sheafToPresheaf ((Opens.grothendieckTopology X).over U) A ⋙
      TauCeti.CategoryTheory.PresheafExtensionByZero.functor U ⋙
      presheafToSheaf (Opens.grothendieckTopology X) A) ⊣
    (Opens.grothendieckTopology X).overPullback A U :=
  ((TauCeti.CategoryTheory.PresheafExtensionByZero.adjunction U).comp
    (sheafificationAdjunction (Opens.grothendieckTopology X) A)).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf ((Opens.grothendieckTopology X).over U) A)
    (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)

/-- Open extension by zero is left adjoint to open restriction `U.sheafRestrict`: `j_! ⊣ j⁻¹`. -/
def extensionByZeroAdjunction (A : Type v) [Category.{u} A]
    [HasZeroObject A] [HasZeroMorphisms A] [HasSheafify (Opens.grothendieckTopology X) A] :
    U.extensionByZero A ⊣ (U.sheafRestrict : X.Sheaf A ⥤ ((Opens.toTopCat X).obj U).Sheaf A) :=
  (U.sheafEquivOver.symm.toAdjunction.comp (overExtensionAdjunction U A)).ofNatIsoRight
    U.overPullbackSheafEquivOver

/-- `U.extensionByZero A` is a left adjoint functor. -/
instance isLeftAdjoint_extensionByZero (A : Type v) [Category.{u} A]
    [HasZeroObject A] [HasZeroMorphisms A] [HasSheafify (Opens.grothendieckTopology X) A] :
    (U.extensionByZero A).IsLeftAdjoint := (U.extensionByZeroAdjunction A).isLeftAdjoint

/-- Formula for the forward adjunction equivalence of `U.extensionByZeroAdjunction A` via its
unit. -/
@[simp, grind =] lemma extensionByZeroAdjunction_homEquiv_apply (A : Type v) [Category.{u} A]
    [HasZeroObject A] [HasZeroMorphisms A] [HasSheafify (Opens.grothendieckTopology X) A]
    {G : ((Opens.toTopCat X).obj U).Sheaf A} {F : X.Sheaf A}
    (f : (U.extensionByZero A).obj G ⟶ F) :
    (U.extensionByZeroAdjunction A).homEquiv G F f = (U.extensionByZeroAdjunction A).unit.app G ≫
      (U.sheafRestrict : X.Sheaf A ⥤ ((Opens.toTopCat X).obj U).Sheaf A).map f :=
  Adjunction.homEquiv_unit (U.extensionByZeroAdjunction A) G F f

/-- Formula for the inverse adjunction equivalence of `U.extensionByZeroAdjunction A` via its
counit. -/
@[simp, grind =] lemma extensionByZeroAdjunction_homEquiv_symm_apply (A : Type v) [Category.{u} A]
    [HasZeroObject A] [HasZeroMorphisms A] [HasSheafify (Opens.grothendieckTopology X) A]
    {G : ((Opens.toTopCat X).obj U).Sheaf A} {F : X.Sheaf A}
    (g : G ⟶ (U.sheafRestrict : X.Sheaf A ⥤ ((Opens.toTopCat X).obj U).Sheaf A).obj F) :
    ((U.extensionByZeroAdjunction A).homEquiv G F).symm g =
      (U.extensionByZero A).map g ≫ (U.extensionByZeroAdjunction A).counit.app F :=
  Adjunction.homEquiv_counit (U.extensionByZeroAdjunction A) G F g

/-- Open extension by zero preserves finite limits. -/
instance preservesFiniteLimits_extensionByZero (A : Type v) [Category.{u} A]
    [HasZeroObject A] [HasZeroMorphisms A] [HasFiniteLimits A]
    [HasSheafify (Opens.grothendieckTopology X) A] :
    PreservesFiniteLimits (U.extensionByZero A) := by
  have : PreservesFiniteLimits (TauCeti.CategoryTheory.PresheafExtensionByZero.functor U ⋙
    presheafToSheaf (Opens.grothendieckTopology X) A) := comp_preservesFiniteLimits _ _
  have : PreservesFiniteLimits (sheafToPresheaf ((Opens.grothendieckTopology X).over U) A ⋙
    TauCeti.CategoryTheory.PresheafExtensionByZero.functor U ⋙
    presheafToSheaf (Opens.grothendieckTopology X) A) := comp_preservesFiniteLimits _ _
  exact comp_preservesFiniteLimits (U.sheafEquivOver (A := A)).inverse _

/-- Open extension by zero preserves colimits of every size as a left adjoint. -/
instance preservesColimitsOfSize_extensionByZero (A : Type v) [Category.{u} A]
    [HasZeroObject A] [HasZeroMorphisms A] [HasSheafify (Opens.grothendieckTopology X) A] :
    PreservesColimitsOfSize.{w₁, w₂} (U.extensionByZero A) :=
  (U.extensionByZeroAdjunction A).leftAdjoint_preservesColimits

/-- Open extension by zero on abelian sheaf categories is additive. -/
instance additive_extensionByZero (A : Type v) [Category.{u} A] [Abelian A]
    [HasSheafify (Opens.grothendieckTopology X) A] : (U.extensionByZero A).Additive :=
  Functor.additive_of_preserves_binary_products (U.extensionByZero A)

/-- Open extension by zero preserves homology in abelian sheaf categories. -/
instance preservesHomology_extensionByZero (A : Type v) [Category.{u} A] [Abelian A]
    [HasSheafify (Opens.grothendieckTopology X) A] : (U.extensionByZero A).PreservesHomology :=
  Functor.preservesHomologyOfExact (U.extensionByZero A)

/-- Open extension by zero preserves exactness of short complexes of sheaves. -/
theorem exact_map_extensionByZero {A : Type v} [Category.{u} A] [Abelian A]
    [HasSheafify (Opens.grothendieckTopology X) A]
    {S : ShortComplex (((Opens.toTopCat X).obj U).Sheaf A)} (hS : S.Exact) :
    (S.map (U.extensionByZero A)).Exact := hS.map (U.extensionByZero A)

/-- Open extension by zero preserves short exact sequences of sheaves. -/
theorem shortExact_map_extensionByZero {A : Type v} [Category.{u} A] [Abelian A]
    [HasSheafify (Opens.grothendieckTopology X) A]
    {S : ShortComplex (((Opens.toTopCat X).obj U).Sheaf A)} (hS : S.ShortExact) :
    (S.map (U.extensionByZero A)).ShortExact := hS.map_of_exact (U.extensionByZero A)

/-- Direct-image adjunction `U.sheafRestrict ⊣ TopCat.Sheaf.pushforward A U.inclusion'` induced by
the Galois connection between open-image and preimage functors along `U.inclusion'`. -/
def sheafRestrictPushforwardAdjunction (A : Type v) [Category.{u} A] :
    (U.sheafRestrict : X.Sheaf A ⥤ ((Opens.toTopCat X).obj U).Sheaf A) ⊣
      TopCat.Sheaf.pushforward A U.inclusion' :=
  (Adjunction.whiskerLeft A U.isOpenEmbedding.isOpenMap.adjunction.op).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology X) A)
    (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology ((Opens.toTopCat X).obj U)) A)
    (Iso.refl _) (Iso.refl _)

/-- Evaluation of the unit `F ⟶ j_*(j⁻¹ F)` of `U.sheafRestrictPushforwardAdjunction A` on an
open subset `W : Opens X`. -/
@[simp, grind =] lemma sheafRestrictPushforwardAdjunction_unit_app_hom_app
    (A : Type v) [Category.{u} A] (F : X.Sheaf A) (W : Opens X) :
    (((U.sheafRestrictPushforwardAdjunction A).unit.app F).hom.app (op W)) =
      F.presheaf.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W).op := by
  have h := congr_app (Adjunction.map_restrictFullyFaithful_unit_app
    (L := (U.sheafRestrict : X.Sheaf A ⥤ ((Opens.toTopCat X).obj U).Sheaf A))
    (R := TopCat.Sheaf.pushforward A U.inclusion')
    (Adjunction.whiskerLeft A U.isOpenEmbedding.isOpenMap.adjunction.op)
    (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology X) A)
    (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology ((Opens.toTopCat X).obj U)) A)
    (Iso.refl _) (Iso.refl _) F) (op W)
  dsimp [sheafRestrictPushforwardAdjunction] at h ⊢
  refine h.trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) (Category.comp_id _)).trans ((Category.comp_id _).trans ?_)
  refine (Category.id_comp _).trans ?_
  dsimp [Adjunction.whiskerLeft]
  exact Category.comp_id _
end ExtensionFunctor
section StalksAndFullFaithfulness
variable {X : TopCat.{u}} (U : Opens X)
private lemma over_mk_homOfLE_eq {U' : Opens X} (V : Over U') :
    Over.mk (homOfLE (leOfHom V.hom)) = V := by cases V with | mk _ right _ => cases right; rfl

private def presheafRestrictExtensionIso (A : Type v) [Category.{u} A]
    [HasZeroObject A] [HasZeroMorphisms A] :
    TauCeti.CategoryTheory.PresheafExtensionByZero.functor (D := A) U ⋙
      (Functor.whiskeringLeft (Over U)ᵒᵖ (Opens X)ᵒᵖ A).obj (Over.forget U).op ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun F ↦ NatIso.ofComponents
      (fun V ↦
        (TauCeti.CategoryTheory.PresheafExtensionByZero.evaluationIso U (leOfHom V.unop.hom)).app
          F ≪≫ F.mapIso (eqToIso (congrArg op (over_mk_homOfLE_eq V.unop))))
      (fun {V _} f ↦ by
        dsimp
        have hf : ((TauCeti.CategoryTheory.PresheafExtensionByZero.functor U).obj F).map
            f.unop.left.op =
          ((TauCeti.CategoryTheory.PresheafExtensionByZero.functor U).obj F).map
            (homOfLE (leOfHom f.unop.left)).op := rfl
        rw [hf, TauCeti.CategoryTheory.PresheafExtensionByZero.map_comp_evaluationIso_hom_app_assoc
          U F (leOfHom f.unop.left) (leOfHom V.unop.hom), Category.assoc, ← F.map_comp,
          ← F.map_comp]
        congr 2))
    (fun {_ _} α ↦ by
      ext V; dsimp; rw [Category.assoc, α.naturality]
      exact (TauCeti.CategoryTheory.PresheafExtensionByZero.evaluationIso U
        (leOfHom V.unop.hom)).hom.naturality_assoc α _)

private def restrictPresheafExtensionIso (A : Type v) [Category.{u} A]
    [HasZeroObject A] [HasZeroMorphisms A] :
    (U.sheafEquivOver (A := A)).inverse ⋙
      sheafToPresheaf ((Opens.grothendieckTopology X).over U) A ⋙
      TauCeti.CategoryTheory.PresheafExtensionByZero.functor U ⋙
      (Functor.whiskeringLeft (Opens ((Opens.toTopCat X).obj U))ᵒᵖ (Opens X)ᵒᵖ A).obj
        U.isOpenEmbedding.isOpenMap.functor.op ≅
    sheafToPresheaf (Opens.grothendieckTopology ((Opens.toTopCat X).obj U)) A :=
  Functor.isoWhiskerLeft ((U.sheafEquivOver (A := A)).inverse ⋙ sheafToPresheaf _ A)
      (Functor.isoWhiskerRight (presheafRestrictExtensionIso U A)
        ((Functor.whiskeringLeft (Opens ((Opens.toTopCat X).obj U))ᵒᵖ (Over U)ᵒᵖ A).obj
          U.overEquivalence.inverse.op)) ≪≫
    Functor.isoWhiskerRight (U.sheafEquivOver (A := A)).counitIso (sheafToPresheaf _ A)
section RestrictStalks
variable {A : Type v} [Category.{u} A] [HasColimits A]
private def openEmbeddingStalkNatIso (x : (Opens.toTopCat X).obj U) :
    (Functor.whiskeringLeft (Opens ((Opens.toTopCat X).obj U))ᵒᵖ (Opens X)ᵒᵖ A).obj
        U.isOpenEmbedding.isOpenMap.functor.op ⋙
      stalkFunctor A x ≅ stalkFunctor A (U.inclusion' x) :=
  have : Functor.Final (U.isOpenEmbedding.functorNhds x).op :=
    Functor.final_of_adjunction (U.isOpenEmbedding.adjunctionNhds x).op
  NatIso.ofComponents
    (fun P ↦ Functor.Final.colimitIso (U.isOpenEmbedding.functorNhds x).op
      ((OpenNhds.inclusion (U.inclusion' x)).op ⋙ P))
    (fun {P₁ P₂} α ↦ stalk_hom_ext _ fun W hxW ↦ by
      have h1 := stalkFunctor_map_germ_assoc W x hxW
        (Functor.whiskerLeft U.isOpenEmbedding.isOpenMap.functor.op α)
        (colimit.pre ((OpenNhds.inclusion (U.inclusion' x)).op ⋙ P₂)
          (U.isOpenEmbedding.functorNhds x).op)
      have h2 := colimit.ι_pre ((OpenNhds.inclusion (U.inclusion' x)).op ⋙ P₂)
        (U.isOpenEmbedding.functorNhds x).op (op ⟨W, hxW⟩)
      have h3 := colimit.ι_pre_assoc ((OpenNhds.inclusion (U.inclusion' x)).op ⋙ P₁)
        (U.isOpenEmbedding.functorNhds x).op (op ⟨W, hxW⟩)
        ((stalkFunctor A (U.inclusion' x)).map α)
      have h4 := stalkFunctor_map_germ (U.isOpenEmbedding.isOpenMap.functor.obj W)
        (U.inclusion' x) ⟨x, hxW, rfl⟩ α
      exact h1.trans ((congrArg (α.app _ ≫ ·) h2).trans (h4.symm.trans h3.symm)))

/-- Restricting a sheaf on `X` to `U` preserves stalks at every `x : U`, naturally in the sheaf. -/
def sheafRestrictStalkNatIso (x : (Opens.toTopCat X).obj U) :
    (U.sheafRestrict : X.Sheaf A ⥤ ((Opens.toTopCat X).obj U).Sheaf A) ⋙
      TopCat.Sheaf.forget A ((Opens.toTopCat X).obj U) ⋙ stalkFunctor A x ≅
      TopCat.Sheaf.forget A X ⋙ stalkFunctor A (U.inclusion' x) :=
  Functor.isoWhiskerLeft (TopCat.Sheaf.forget A X) (openEmbeddingStalkNatIso U x)

/-- Componentwise stalk isomorphism `(j⁻¹ F)_x ≅ F_x` for `x : U`. -/
@[expose] def sheafRestrictStalkIso (F : X.Sheaf A) (x : (Opens.toTopCat X).obj U) :
    TopCat.Presheaf.stalk (X := (Opens.toTopCat X).obj U) (U.sheafRestrict.obj F).obj x ≅
      F.presheaf.stalk (U.inclusion' x) := (U.sheafRestrictStalkNatIso x).app F

/-- Forward component of `U.sheafRestrictStalkNatIso x` at a sheaf `F` on `X`. -/
@[simp, grind =] lemma sheafRestrictStalkNatIso_hom_app
    (F : X.Sheaf A) (x : (Opens.toTopCat X).obj U) :
    (U.sheafRestrictStalkNatIso x).hom.app F = (U.sheafRestrictStalkIso F x).hom := rfl

/-- Inverse component of `U.sheafRestrictStalkNatIso x` at a sheaf `F` on `X`. -/
@[simp, grind =] lemma sheafRestrictStalkNatIso_inv_app
    (F : X.Sheaf A) (x : (Opens.toTopCat X).obj U) :
    (U.sheafRestrictStalkNatIso x).inv.app F = (U.sheafRestrictStalkIso F x).inv := rfl
end RestrictStalks
section OutsideStalks
variable {A : Type v} [Category.{u} A] [HasZeroObject A] [HasZeroMorphisms A] [HasColimits A]
  [HasWeakSheafify (Opens.grothendieckTopology X) A]
/-- At `x ∉ U`, the stalk of `(U.extensionByZero A).obj G` vanishes. -/
theorem isZero_stalk_extensionByZero_of_notMem
    (G : ((Opens.toTopCat X).obj U).Sheaf A) {x : X} (hx : x ∉ U) :
    IsZero (((U.extensionByZero A).obj G).presheaf.stalk x) := by
  let P : X.Presheaf A := (TauCeti.CategoryTheory.PresheafExtensionByZero.functor U).obj
    ((U.sheafEquivOver (A := A)).inverse.obj G).obj
  have : HasTerminal A := hasTerminal_of_unique (0 : A)
  have : IsIso ((stalkFunctor A x).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P)) :=
    stalkFunctor_map_unit_toSheafify_isIso x A P
  refine (asIso ((stalkFunctor A x).map
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P))).isZero_iff.mp ?_
  exact colim.map_isZero ((Functor.isZero_iff _).mpr fun W ↦
    TauCeti.CategoryTheory.PresheafExtensionByZero.isZero_obj_of_not_le U _
      fun hWU ↦ hx (hWU W.unop.2))
end OutsideStalks
section ConcreteUnitIso
variable (A : Type v) [Category.{u} A] [HasZeroObject A] [HasZeroMorphisms A]
  [HasColimits A] [HasLimits A]
  {FA : A → A → Type*} {CA : A → Type u} [∀ Y Z, FunLike (FA Y Z) (CA Y) (CA Z)]
  [instCC : ConcreteCategory.{u} A FA] [PreservesFilteredColimits (forget A)]
  [PreservesLimits (forget A)] [(forget A).ReflectsIsomorphisms]
private def toExtensionByZeroCompRestrict :
    𝟭 (((Opens.toTopCat X).obj U).Sheaf A) ⟶
      U.extensionByZero A ⋙
        (U.sheafRestrict : X.Sheaf A ⥤ ((Opens.toTopCat X).obj U).Sheaf A) where
  app G := ObjectProperty.homMk
    (((restrictPresheafExtensionIso U A).inv.app G) ≫
      Functor.whiskerLeft U.isOpenEmbedding.isOpenMap.functor.op
        (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
          ((TauCeti.CategoryTheory.PresheafExtensionByZero.functor U).obj
            ((U.sheafEquivOver (A := A)).inverse.obj G).obj)))
  naturality {_ _} α := by
    apply ObjectProperty.hom_ext; refine NatTrans.ext (funext fun W ↦ ?_)
    have h1W := congr_app ((restrictPresheafExtensionIso U A).inv.naturality α) W
    have h2W := congr_app (CategoryTheory.toSheafify_naturality (Opens.grothendieckTopology X)
      ((TauCeti.CategoryTheory.PresheafExtensionByZero.functor U).map
        ((U.sheafEquivOver (A := A)).inverse.map α).hom))
      (U.isOpenEmbedding.isOpenMap.functor.op.obj W)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1W).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2W).trans (Category.assoc _ _ _).symm)))

include instCC in
private lemma isIso_toExtensionByZeroCompRestrict : IsIso (toExtensionByZeroCompRestrict U A) := by
  have : HasTerminal A := hasTerminal_of_unique (0 : A)
  refine (NatTrans.isIso_iff_isIso_app _).mpr fun G ↦ ?_
  have : ∀ x : (Opens.toTopCat X).obj U,
      IsIso ((stalkFunctor A x).map ((toExtensionByZeroCompRestrict U A).app G).hom) := fun x ↦ by
    let P : X.Presheaf A := (TauCeti.CategoryTheory.PresheafExtensionByZero.functor U).obj
      ((U.sheafEquivOver (A := A)).inverse.obj G).obj
    let e₁ := ((restrictPresheafExtensionIso U A).app G).symm
    let f₂ := Functor.whiskerLeft U.isOpenEmbedding.isOpenMap.functor.op
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P)
    change IsIso ((stalkFunctor A x).map (e₁.hom ≫ f₂))
    rw [(stalkFunctor A x).map_comp e₁.hom f₂]
    have : IsIso ((stalkFunctor A x).map e₁.hom) := ((stalkFunctor A x).mapIso e₁).isIso_hom
    let g₁ := (openEmbeddingStalkNatIso (A := A) U x).hom.app P
    let g₂ := (openEmbeddingStalkNatIso (A := A) U x).hom.app
      (CategoryTheory.sheafify (Opens.grothendieckTopology X) P)
    have : IsIso g₁ := ((openEmbeddingStalkNatIso (A := A) U x).app P).isIso_hom
    have : IsIso g₂ := ((openEmbeddingStalkNatIso (A := A) U x).app _).isIso_hom
    have : IsIso ((stalkFunctor A (U.inclusion' x)).map
        (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P)) :=
      stalkFunctor_map_unit_toSheafify_isIso (U.inclusion' x) A P
    have hnat : (stalkFunctor A x).map f₂ ≫ g₂ = g₁ ≫ (stalkFunctor A (U.inclusion' x)).map
        (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P) :=
      (openEmbeddingStalkNatIso (A := A) U x).hom.naturality
        (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P)
    have : IsIso ((stalkFunctor A x).map f₂ ≫ g₂) := by rw [hnat]; exact IsIso.comp_isIso
    have : IsIso ((stalkFunctor A x).map f₂) := IsIso.of_isIso_comp_right _ g₂
    exact IsIso.comp_isIso
  exact isIso_of_stalkFunctor_map_iso ((toExtensionByZeroCompRestrict U A).app G)

include instCC in
/-- The adjunction unit `id ⟶ j⁻¹ j_!` of `U.extensionByZeroAdjunction A` is a natural isomorphism
for concrete categories `A` with standard limit/colimit preservation on `forget A`. -/
theorem isIso_extensionByZeroAdjunction_unit : IsIso (U.extensionByZeroAdjunction A).unit := by
  have := isIso_toExtensionByZeroCompRestrict U A
  exact Adjunction.isIso_unit_of_iso (U.extensionByZeroAdjunction A)
    (asIso (toExtensionByZeroCompRestrict U A)).symm

include instCC in
/-- Restricting `j_! G` to `U` recovers `G` naturally via the inverse of the adjunction unit. -/
def extensionByZeroCompRestrictIso :
    U.extensionByZero A ⋙
      (U.sheafRestrict : X.Sheaf A ⥤ ((Opens.toTopCat X).obj U).Sheaf A) ≅ 𝟭 _ :=
  have := U.isIso_extensionByZeroAdjunction_unit A
  (asIso (U.extensionByZeroAdjunction A).unit).symm

include instCC in
/-- Open extension by zero `U.extensionByZero A` is fully faithful. -/
def fullyFaithfulExtensionByZero : (U.extensionByZero A).FullyFaithful :=
  have := U.isIso_extensionByZeroAdjunction_unit A
  (U.extensionByZeroAdjunction A).fullyFaithfulLOfIsIsoUnit

include instCC in
/-- Preimage of `(U.extensionByZero A).map f` under `U.fullyFaithfulExtensionByZero A` recovers
`f`. -/
lemma fullyFaithfulExtensionByZero_preimage
    {G₁ G₂ : ((Opens.toTopCat X).obj U).Sheaf A} (f : G₁ ⟶ G₂) :
    (U.fullyFaithfulExtensionByZero A).preimage ((U.extensionByZero A).map f) = f :=
  (U.fullyFaithfulExtensionByZero A).preimage_map f

/-- The unit of `U.extensionByZeroAdjunction AddCommGrpCat` is a natural isomorphism. -/
instance isIso_extensionByZeroAdjunction_unit_addCommGrpCat :
    IsIso (U.extensionByZeroAdjunction AddCommGrpCat.{u}).unit :=
  U.isIso_extensionByZeroAdjunction_unit AddCommGrpCat.{u}

/-- The unit of `U.extensionByZeroAdjunction (ModuleCat R)` is a natural isomorphism. -/
instance isIso_extensionByZeroAdjunction_unit_moduleCat {R : Type u} [Ring R] :
    IsIso (U.extensionByZeroAdjunction (ModuleCat.{u} R)).unit :=
  U.isIso_extensionByZeroAdjunction_unit (ModuleCat.{u} R)

/-- Open extension by zero on sheaves of abelian groups is full. -/
instance full_extensionByZero_addCommGrpCat : (U.extensionByZero AddCommGrpCat.{u}).Full :=
  (U.fullyFaithfulExtensionByZero AddCommGrpCat.{u}).full

/-- Open extension by zero on sheaves of abelian groups is faithful. -/
instance faithful_extensionByZero_addCommGrpCat : (U.extensionByZero AddCommGrpCat.{u}).Faithful :=
  (U.fullyFaithfulExtensionByZero AddCommGrpCat.{u}).faithful

/-- Open extension by zero on sheaves of `R`-modules is full. -/
instance full_extensionByZero_moduleCat {R : Type u} [Ring R] :
    (U.extensionByZero (ModuleCat.{u} R)).Full :=
  (U.fullyFaithfulExtensionByZero (ModuleCat.{u} R)).full

/-- Open extension by zero on sheaves of `R`-modules is faithful. -/
instance faithful_extensionByZero_moduleCat {R : Type u} [Ring R] :
    (U.extensionByZero (ModuleCat.{u} R)).Faithful :=
  (U.fullyFaithfulExtensionByZero (ModuleCat.{u} R)).faithful
end ConcreteUnitIso
section InsideStalks
variable {A : Type v} [Category.{u} A] [HasZeroObject A] [HasZeroMorphisms A]
  [HasColimits A] [HasSheafify (Opens.grothendieckTopology X) A]
  [IsIso (U.extensionByZeroAdjunction A).unit]
/-- Natural stalk isomorphism `(j_! G)_{j(x)} ≅ G_x` at `x : U` from stalk invariance under open
restriction together with `j⁻¹ j_! ≅ id`. -/
def extensionByZeroStalkNatIso (x : (Opens.toTopCat X).obj U) :
    U.extensionByZero A ⋙ TopCat.Sheaf.forget A X ⋙ stalkFunctor A (U.inclusion' x) ≅
      TopCat.Sheaf.forget A ((Opens.toTopCat X).obj U) ⋙ stalkFunctor A x :=
  Functor.isoWhiskerLeft (U.extensionByZero A) (U.sheafRestrictStalkNatIso x).symm ≪≫
    Functor.isoWhiskerRight (asIso (U.extensionByZeroAdjunction A).unit).symm
      (TopCat.Sheaf.forget A ((Opens.toTopCat X).obj U) ⋙ stalkFunctor A x)

/-- Stalk isomorphism `((U.extensionByZero A).obj G).presheaf.stalk (U.inclusion' x) ≅
G.presheaf.stalk x` at `x : U`. -/
@[expose] def extensionByZeroStalkIso (G : ((Opens.toTopCat X).obj U).Sheaf A)
    (x : (Opens.toTopCat X).obj U) :
    ((U.extensionByZero A).obj G).presheaf.stalk (U.inclusion' x) ≅ G.presheaf.stalk x :=
  (U.extensionByZeroStalkNatIso x).app G

/-- Forward component of `U.extensionByZeroStalkNatIso x` at a sheaf `G` over `U`. -/
@[simp, grind =] lemma extensionByZeroStalkNatIso_hom_app (G : ((Opens.toTopCat X).obj U).Sheaf A)
    (x : (Opens.toTopCat X).obj U) :
    (U.extensionByZeroStalkNatIso x).hom.app G = (U.extensionByZeroStalkIso G x).hom := rfl

/-- Inverse component of `U.extensionByZeroStalkNatIso x` at a sheaf `G` over `U`. -/
@[simp, grind =] lemma extensionByZeroStalkNatIso_inv_app (G : ((Opens.toTopCat X).obj U).Sheaf A)
    (x : (Opens.toTopCat X).obj U) :
    (U.extensionByZeroStalkNatIso x).inv.app G = (U.extensionByZeroStalkIso G x).inv := rfl

/-- Naturality of `U.extensionByZeroStalkIso` with respect to morphisms of sheaves over `U`. -/
@[reassoc] theorem extensionByZeroStalkIso_naturality {G₁ G₂ : ((Opens.toTopCat X).obj U).Sheaf A}
    (α : G₁ ⟶ G₂) (x : (Opens.toTopCat X).obj U) :
    (stalkFunctor A (U.inclusion' x)).map ((U.extensionByZero A).map α).hom ≫
      (U.extensionByZeroStalkIso G₂ x).hom =
      (U.extensionByZeroStalkIso G₁ x).hom ≫ (stalkFunctor A x).map α.hom :=
  (U.extensionByZeroStalkNatIso x).hom.naturality α

/-- Compatibility of `extensionByZeroStalkIso` with `j_!(j⁻¹ F) ⟶ F` at `x : U`. -/
@[reassoc (attr := simp)] theorem extensionByZeroStalkIso_inv_comp_counit (F : X.Sheaf A)
    (x : (Opens.toTopCat X).obj U) :
    (U.extensionByZeroStalkIso
        ((U.sheafRestrict : X.Sheaf A ⥤ ((Opens.toTopCat X).obj U).Sheaf A).obj F) x).inv ≫
      (stalkFunctor A x.1).map ((U.extensionByZeroAdjunction A).counit.app F).hom =
      (U.sheafRestrictStalkIso F x).hom := by
  let R : X.Sheaf A ⥤ ((Opens.toTopCat X).obj U).Sheaf A := U.sheafRestrict
  let S_U := TopCat.Sheaf.forget A ((Opens.toTopCat X).obj U) ⋙ stalkFunctor A x
  have htri := (U.extensionByZeroAdjunction A).right_triangle_components F
  have hmap : S_U.map ((U.extensionByZeroAdjunction A).unit.app (R.obj F)) ≫
      S_U.map (R.map ((U.extensionByZeroAdjunction A).counit.app F)) = 𝟙 (S_U.obj (R.obj F)) :=
    (S_U.map_comp _ _).symm.trans ((congrArg S_U.map htri).trans (S_U.map_id (R.obj F)))
  have hnat := (U.sheafRestrictStalkNatIso x).hom.naturality
    ((U.extensionByZeroAdjunction A).counit.app F)
  exact (Category.assoc _ _ _).trans ((congrArg _ hnat.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hmap).trans (Category.id_comp _))))

/-- At every `x : U`, the adjunction counit `j_!(j⁻¹ F) ⟶ F` induces an isomorphism on stalks. -/
theorem isIso_stalk_extensionByZeroAdjunction_counit (F : X.Sheaf A)
    (x : (Opens.toTopCat X).obj U) :
    IsIso ((stalkFunctor A (U.inclusion' x)).map
      ((U.extensionByZeroAdjunction A).counit.app F).hom) := by
  let R : X.Sheaf A ⥤ ((Opens.toTopCat X).obj U).Sheaf A := U.sheafRestrict
  let e₁ := U.extensionByZeroStalkIso (R.obj F) x
  let e₂ := U.sheafRestrictStalkIso F x
  have heq : (stalkFunctor A (U.inclusion' x)).map
      ((U.extensionByZeroAdjunction A).counit.app F).hom = e₁.hom ≫ e₂.hom :=
    (Iso.inv_comp_eq e₁).mp (U.extensionByZeroStalkIso_inv_comp_counit F x)
  rw [heq]; exact (e₁ ≪≫ e₂).isIso_hom
end InsideStalks
end StalksAndFullFaithfulness
end TopologicalSpace.Opens

namespace TopCat.Sheaf
section ExcisionSequence
variable {X : TopCat.{u}} (U : Opens X)
/-- Counit morphism `ε_F : j_!(j⁻¹ F) ⟶ F` of `U.extensionByZeroAdjunction AddCommGrpCat`. -/
@[expose] def openExtensionCounit (F : X.Sheaf AddCommGrpCat.{u}) :
    (U.extensionByZero AddCommGrpCat.{u}).obj
      ((U.sheafRestrict : X.Sheaf AddCommGrpCat.{u} ⥤
        ((Opens.toTopCat X).obj U).Sheaf AddCommGrpCat.{u}).obj F) ⟶ F :=
  (U.extensionByZeroAdjunction AddCommGrpCat.{u}).counit.app F

/-- Definitional expansion of `TopCat.Sheaf.openExtensionCounit`. -/
lemma openExtensionCounit_def (F : X.Sheaf AddCommGrpCat.{u}) :
    openExtensionCounit U F = (U.extensionByZeroAdjunction AddCommGrpCat.{u}).counit.app F := rfl

/-- Naturality of `TopCat.Sheaf.openExtensionCounit` with respect to morphisms of abelian
sheaves. -/
@[reassoc] lemma openExtensionCounit_naturality
    {F₁ F₂ : X.Sheaf AddCommGrpCat.{u}} (φ : F₁ ⟶ F₂) :
    (U.extensionByZero AddCommGrpCat.{u}).map
      ((U.sheafRestrict : X.Sheaf AddCommGrpCat.{u} ⥤
        ((Opens.toTopCat X).obj U).Sheaf AddCommGrpCat.{u}).map φ) ≫
      openExtensionCounit U F₂ = openExtensionCounit U F₁ ≫ φ :=
  (U.extensionByZeroAdjunction AddCommGrpCat.{u}).counit.naturality φ

/-- Stalk compatibility of `TopCat.Sheaf.openExtensionCounit` with `extensionByZeroStalkIso` and
`sheafRestrictStalkIso` at `x : U`. -/
@[reassoc (attr := simp)] lemma extensionByZeroStalkIso_inv_comp_openExtensionCounit
    (F : X.Sheaf AddCommGrpCat.{u}) (x : (Opens.toTopCat X).obj U) :
    (U.extensionByZeroStalkIso
        ((U.sheafRestrict : X.Sheaf AddCommGrpCat.{u} ⥤
          ((Opens.toTopCat X).obj U).Sheaf AddCommGrpCat.{u}).obj F) x).inv ≫
      (stalkFunctor AddCommGrpCat.{u} x.1).map (openExtensionCounit U F).hom =
      (U.sheafRestrictStalkIso F x).hom := U.extensionByZeroStalkIso_inv_comp_counit F x

/-- Unit morphism `η_F : F ⟶ i_*(i⁻¹ F)` of `TopCat.Sheaf.pullbackPushforwardAdjunction` along
`i = U.compl.closedInclusion`. -/
@[expose] def closedPushforwardUnit (F : X.Sheaf AddCommGrpCat.{u}) :
    F ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat.{u} U.compl.closedInclusion).obj
      ((TopCat.Sheaf.pullback AddCommGrpCat.{u} U.compl.closedInclusion).obj F) :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} U.compl.closedInclusion).unit.app F

/-- Definitional expansion of `TopCat.Sheaf.closedPushforwardUnit`. -/
lemma closedPushforwardUnit_def (F : X.Sheaf AddCommGrpCat.{u}) :
    closedPushforwardUnit U F = (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u}
      U.compl.closedInclusion).unit.app F := rfl

/-- Naturality of `TopCat.Sheaf.closedPushforwardUnit` with respect to morphisms of abelian
sheaves. -/
@[reassoc] lemma closedPushforwardUnit_naturality
    {F₁ F₂ : X.Sheaf AddCommGrpCat.{u}} (φ : F₁ ⟶ F₂) :
    φ ≫ closedPushforwardUnit U F₂ = closedPushforwardUnit U F₁ ≫
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u} U.compl.closedInclusion).map
        ((TopCat.Sheaf.pullback AddCommGrpCat.{u} U.compl.closedInclusion).map φ) :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u}
    U.compl.closedInclusion).unit.naturality φ

/-- Outside `X \ U` (at any point `x ∈ U`), the stalk of `i_*(i⁻¹ F)` vanishes. -/
theorem isZero_stalk_closedPushforward_of_mem (F : X.Sheaf AddCommGrpCat.{u})
    {x : X} (hx : x ∈ U) :
    IsZero ((((TopCat.Sheaf.pushforward AddCommGrpCat.{u} U.compl.closedInclusion).obj
      ((TopCat.Sheaf.pullback AddCommGrpCat.{u} U.compl.closedInclusion).obj F)).presheaf).stalk
      x) := by
  refine TauCeti.Topology.isZero_stalk_pushforward_of_notMem_closure_range
    U.compl.closedInclusion _ ?_
  rw [U.compl.isClosedEmbedding_closedInclusion.isClosed_range.closure_eq,
    U.compl.range_closedInclusion]
  exact not_not.mpr hx

/-- Along any inducing continuous map `i : Z ⟶ X`, the sheaf adjunction unit `F ⟶ i_*(i⁻¹ F)`
induces an isomorphism on stalks at every image point `i z`. -/
theorem isIso_stalk_pullbackPushforwardAdjunction_unit {Z : TopCat.{u}} {i : Z ⟶ X}
    (hi : IsInducing i) (F : X.Sheaf AddCommGrpCat.{u}) (z : Z) :
    IsIso ((stalkFunctor AddCommGrpCat.{u} (i z)).map
      ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i).unit.app F).hom) := by
  let adj₁ := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i
  let adj₂ := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Opens.map i)
    AddCommGrpCat.{u} (Opens.grothendieckTopology X) (Opens.grothendieckTopology Z)
  have hun := Adjunction.unit_leftAdjointUniq_hom_app adj₁ adj₂ F
  let P := (TopCat.Presheaf.pullback AddCommGrpCat.{u} i).obj F.presheaf
  let Q := CategoryTheory.sheafify (Opens.grothendieckTopology Z) P
  let u₀ := (TopCat.Presheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i).unit.app F.presheaf
  let v₀ := (TopCat.Presheaf.pushforward AddCommGrpCat.{u} i).map
    (CategoryTheory.toSheafify (Opens.grothendieckTopology Z) P)
  have hadj₂ : (adj₂.unit.app F).hom = u₀ ≫ v₀ := by
    have h := Adjunction.map_restrictFullyFaithful_unit_app
      (L := Functor.sheafPullbackConstruction.sheafPullback (Opens.map i) AddCommGrpCat.{u}
        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Z))
      (R := (Opens.map i).sheafPushforwardContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Z))
      (((Opens.map i).op.lanAdjunction AddCommGrpCat.{u}).comp
        (sheafificationAdjunction (Opens.grothendieckTopology Z) AddCommGrpCat.{u}))
      (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
      (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _) F
    refine NatTrans.ext (funext fun W ↦ ?_)
    have hW := congr_app h W
    dsimp [adj₂, Functor.sheafPullbackConstruction.sheafAdjunctionContinuous,
      TopCat.Presheaf.pullbackPushforwardAdjunction, u₀, v₀, P, Q] at hW ⊢
    exact hW.trans (by ext; rfl)
  have hpush_Q := stalkPushforward.stalkPushforward_iso_of_isInducing AddCommGrpCat.{u} hi Q z
  have hsheaf := stalkFunctor_map_unit_toSheafify_isIso z AddCommGrpCat.{u} P
  have hpull := (TopCat.Presheaf.stalkPullbackIso AddCommGrpCat.{u} i F.presheaf z).isIso_hom
  have hcomp₂ : (stalkFunctor AddCommGrpCat.{u} (i z)).map (u₀ ≫ v₀) ≫
      stalkPushforward AddCommGrpCat.{u} i Q z =
      stalkPullbackHom AddCommGrpCat.{u} i F.presheaf z ≫
        (stalkFunctor AddCommGrpCat.{u} z).map
          (CategoryTheory.toSheafify (Opens.grothendieckTopology Z) P) :=
    (congrArg (· ≫ stalkPushforward AddCommGrpCat.{u} i Q z)
      ((stalkFunctor AddCommGrpCat.{u} (i z)).map_comp u₀ v₀)).trans
      ((Category.assoc _ _ _).trans (congrArg ((stalkFunctor AddCommGrpCat.{u} (i z)).map u₀ ≫ ·)
        (TauCeti.Topology.stalkPushforward_naturality i
          (CategoryTheory.toSheafify (Opens.grothendieckTopology Z) P) z)))
  have hiso_comp₂ : IsIso ((stalkFunctor AddCommGrpCat.{u} (i z)).map (u₀ ≫ v₀) ≫
      stalkPushforward AddCommGrpCat.{u} i Q z) :=
    hcomp₂.symm ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ hpull hsheaf
  have hiso₂ := @IsIso.of_isIso_comp_right _ _ _ _ _
    ((stalkFunctor AddCommGrpCat.{u} (i z)).map (u₀ ≫ v₀))
    (stalkPushforward AddCommGrpCat.{u} i Q z) hpush_Q hiso_comp₂
  let G_stalk := TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ stalkFunctor AddCommGrpCat.{u} (i z)
  have hmap₁ : G_stalk.map (adj₁.unit.app F) ≫
      G_stalk.map ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).map
        ((adj₁.leftAdjointUniq adj₂).hom.app F)) =
      (stalkFunctor AddCommGrpCat.{u} (i z)).map (u₀ ≫ v₀) := by
    rw [← G_stalk.map_comp, hun]; exact congrArg (stalkFunctor AddCommGrpCat.{u} (i z)).map hadj₂
  have hiso_uniq := ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} i ⋙ G_stalk).mapIso
    ((adj₁.leftAdjointUniq adj₂).app F)).isIso_hom
  exact @IsIso.of_isIso_comp_right _ _ _ _ _
    (G_stalk.map (adj₁.unit.app F)) _ hiso_uniq (hmap₁.symm ▸ hiso₂)

/-- At any point `z : X \ U`, `closedPushforwardUnit U F` induces an isomorphism on stalks. -/
theorem isIso_stalk_closedPushforwardUnit (F : X.Sheaf AddCommGrpCat.{u})
    (z : TopCat.of ↥(U.compl : Closeds X)) :
    IsIso ((stalkFunctor AddCommGrpCat.{u} (U.compl.closedInclusion z)).map
      (closedPushforwardUnit U F).hom) :=
  isIso_stalk_pullbackPushforwardAdjunction_unit
    U.compl.isClosedEmbedding_closedInclusion.isEmbedding.isInducing F z

/-- The composite `j_!(j⁻¹ F) ⟶ F ⟶ i_*(i⁻¹ F)` vanishes unconditionally. -/
@[reassoc (attr := simp)] theorem openExtensionCounit_comp_closedPushforwardUnit
    (F : X.Sheaf AddCommGrpCat.{u}) :
    openExtensionCounit U F ≫ closedPushforwardUnit U F = 0 := by
  apply ObjectProperty.hom_ext; ext ⟨W⟩ s
  refine section_ext _ W _ _ fun x hxW ↦ ?_
  let S_x := TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ stalkFunctor AddCommGrpCat.{u} x
  have hcomp : S_x.map (openExtensionCounit U F ≫ closedPushforwardUnit U F) = 0 := by
    rw [S_x.map_comp]
    by_cases hxU : x ∈ U
    · exact (isZero_stalk_closedPushforward_of_mem U F hxU).eq_of_tgt _ _
    · exact (U.isZero_stalk_extensionByZero_of_notMem _ hxU).eq_of_src _ _
  have h1 := stalkFunctor_map_germ_apply W x hxW
    (openExtensionCounit U F ≫ closedPushforwardUnit U F).hom s
  have h2 : S_x.map (openExtensionCounit U F ≫ closedPushforwardUnit U F)
      ((((U.extensionByZero AddCommGrpCat.{u}).obj (U.sheafRestrict.obj F)).presheaf).germ
        W x hxW s) = 0 := by rw [hcomp]; rfl
  exact (h1.symm.trans h2).trans (map_zero _).symm

/-- Bundled open-closed excision short complex `j_!(j⁻¹ F) ⟶ F ⟶ i_*(i⁻¹ F)`. -/
@[expose] def openClosedShortComplex (F : X.Sheaf AddCommGrpCat.{u}) :
    ShortComplex (X.Sheaf AddCommGrpCat.{u}) :=
  ShortComplex.mk (openExtensionCounit U F) (closedPushforwardUnit U F)
    (openExtensionCounit_comp_closedPushforwardUnit U F)

/-- First term `j_!(j⁻¹ F)` of `TopCat.Sheaf.openClosedShortComplex U F`. -/
@[simp, grind =] lemma openClosedShortComplex_X₁ (F : X.Sheaf AddCommGrpCat.{u}) :
    (openClosedShortComplex U F).X₁ = (U.extensionByZero AddCommGrpCat.{u}).obj
      ((U.sheafRestrict : X.Sheaf AddCommGrpCat.{u} ⥤
        ((Opens.toTopCat X).obj U).Sheaf AddCommGrpCat.{u}).obj F) := rfl

/-- Middle term `F` of `TopCat.Sheaf.openClosedShortComplex U F`. -/
@[simp, grind =] lemma openClosedShortComplex_X₂ (F : X.Sheaf AddCommGrpCat.{u}) :
    (openClosedShortComplex U F).X₂ = F := rfl

/-- Third term `i_*(i⁻¹ F)` of `TopCat.Sheaf.openClosedShortComplex U F`. -/
@[simp, grind =] lemma openClosedShortComplex_X₃ (F : X.Sheaf AddCommGrpCat.{u}) :
    (openClosedShortComplex U F).X₃ =
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u} U.compl.closedInclusion).obj
        ((TopCat.Sheaf.pullback AddCommGrpCat.{u} U.compl.closedInclusion).obj F) := rfl

/-- First morphism `ε_F : j_!(j⁻¹ F) ⟶ F` of `TopCat.Sheaf.openClosedShortComplex U F`. -/
@[simp, grind =] lemma openClosedShortComplex_f (F : X.Sheaf AddCommGrpCat.{u}) :
    (openClosedShortComplex U F).f = openExtensionCounit U F := rfl

/-- Second morphism `η_F : F ⟶ i_*(i⁻¹ F)` of `TopCat.Sheaf.openClosedShortComplex U F`. -/
@[simp, grind =] lemma openClosedShortComplex_g (F : X.Sheaf AddCommGrpCat.{u}) :
    (openClosedShortComplex U F).g = closedPushforwardUnit U F := rfl

/-- Functorial open-closed excision short complex in `X.Sheaf AddCommGrpCat`. -/
@[expose] def openClosedShortComplexFunctor :
    X.Sheaf AddCommGrpCat.{u} ⥤ ShortComplex (X.Sheaf AddCommGrpCat.{u}) where
  obj := openClosedShortComplex U
  map φ :=
    { τ₁ := (U.extensionByZero AddCommGrpCat.{u}).map
        ((U.sheafRestrict : X.Sheaf AddCommGrpCat.{u} ⥤
          ((Opens.toTopCat X).obj U).Sheaf AddCommGrpCat.{u}).map φ)
      τ₂ := φ
      τ₃ := (TopCat.Sheaf.pushforward AddCommGrpCat.{u} U.compl.closedInclusion).map
        ((TopCat.Sheaf.pullback AddCommGrpCat.{u} U.compl.closedInclusion).map φ)
      comm₁₂ := openExtensionCounit_naturality U φ
      comm₂₃ := closedPushforwardUnit_naturality U φ }
  map_id F := by
    let R : X.Sheaf AddCommGrpCat.{u} ⥤ ((Opens.toTopCat X).obj U).Sheaf AddCommGrpCat.{u} :=
      U.sheafRestrict
    refine ShortComplex.hom_ext _ _ ?_ rfl ?_
    · exact (congrArg (U.extensionByZero AddCommGrpCat.{u}).map (R.map_id F)).trans
        ((U.extensionByZero AddCommGrpCat.{u}).map_id _)
    · exact (congrArg (TopCat.Sheaf.pushforward AddCommGrpCat.{u} U.compl.closedInclusion).map
        ((TopCat.Sheaf.pullback AddCommGrpCat.{u} U.compl.closedInclusion).map_id F)).trans
        ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} U.compl.closedInclusion).map_id _)
  map_comp φ ψ := by
    let R : X.Sheaf AddCommGrpCat.{u} ⥤ ((Opens.toTopCat X).obj U).Sheaf AddCommGrpCat.{u} :=
      U.sheafRestrict
    refine ShortComplex.hom_ext _ _ ?_ rfl ?_
    · exact (congrArg (U.extensionByZero AddCommGrpCat.{u}).map (R.map_comp φ ψ)).trans
        ((U.extensionByZero AddCommGrpCat.{u}).map_comp _ _)
    · exact (congrArg (TopCat.Sheaf.pushforward AddCommGrpCat.{u} U.compl.closedInclusion).map
        ((TopCat.Sheaf.pullback AddCommGrpCat.{u} U.compl.closedInclusion).map_comp φ ψ)).trans
        ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} U.compl.closedInclusion).map_comp _ _)

/-- Action of `TopCat.Sheaf.openClosedShortComplexFunctor U` on an abelian sheaf `F`. -/
@[simp, grind =] lemma openClosedShortComplexFunctor_obj (F : X.Sheaf AddCommGrpCat.{u}) :
    (openClosedShortComplexFunctor U).obj F = openClosedShortComplex U F := rfl

private lemma exact_of_mono_g {C : Type*} [Category* C] [Abelian C]
    {T : ShortComplex C} [Mono T.g] : T.Exact := by
  rw [T.exact_iff_kernel_ι_comp_cokernel_π_zero]
  have hι : kernel.ι T.g = 0 := by rw [← cancel_mono T.g, kernel.condition, zero_comp]
  rw [hι, zero_comp]

private lemma exact_of_epi_f {C : Type*} [Category* C] [Abelian C]
    {T : ShortComplex C} [Epi T.f] : T.Exact := by
  rw [T.exact_iff_kernel_ι_comp_cokernel_π_zero,
    (isZero_cokernel_of_epi T.f).eq_of_tgt (cokernel.π T.f) 0, comp_zero]

private lemma epi_of_stalkFunctor_map_epi {F G : X.Sheaf AddCommGrpCat.{u}} (f : F ⟶ G)
    (h : ∀ x : X, Epi ((stalkFunctor AddCommGrpCat.{u} x).map f.hom)) : Epi f := by
  let T : ShortComplex (X.Sheaf AddCommGrpCat.{u}) := ShortComplex.mk f (0 : G ⟶ 0) comp_zero
  have hT : T.Exact := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact T).mpr fun x ↦ by
    let S := TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ stalkFunctor AddCommGrpCat.{u} x
    have : Epi (T.map S).f := h x
    exact exact_of_epi_f
  rw [T.exact_iff_kernel_ι_comp_cokernel_π_zero] at hT
  have : IsIso (kernel.ι T.g) := kernel.ι_of_zero (f := T.g) rfl
  refine Abelian.epi_of_cokernel_π_eq_zero f ?_
  rw [← cancel_epi (kernel.ι T.g), comp_zero]; exact hT

/-- The open extension counit `ε_F : j_!(j⁻¹ F) ⟶ F` is a monomorphism. -/
instance mono_openExtensionCounit (F : X.Sheaf AddCommGrpCat.{u}) :
    Mono (openExtensionCounit U F) := by
  rw [mono_iff_stalk_mono]; intro x
  by_cases hxU : x ∈ U
  · have : IsIso ((stalkFunctor AddCommGrpCat.{u} x).map (openExtensionCounit U F).hom) :=
      U.isIso_stalk_extensionByZeroAdjunction_counit F ⟨x, hxU⟩
    infer_instance
  · exact (U.isZero_stalk_extensionByZero_of_notMem _ hxU).mono _

/-- The closed pushforward unit `η_F : F ⟶ i_*(i⁻¹ F)` is an epimorphism. -/
instance epi_closedPushforwardUnit (F : X.Sheaf AddCommGrpCat.{u}) :
    Epi (closedPushforwardUnit U F) := by
  refine epi_of_stalkFunctor_map_epi _ fun x ↦ ?_
  by_cases hxU : x ∈ U
  · exact (isZero_stalk_closedPushforward_of_mem U F hxU).epi _
  · have : IsIso ((stalkFunctor AddCommGrpCat.{u} x).map (closedPushforwardUnit U F).hom) :=
      isIso_stalk_closedPushforwardUnit U F ⟨x, hxU⟩
    infer_instance

/-- Exactness at `F` of the unconditional open-closed excision sequence. -/
theorem openClosedShortComplex_exact (F : X.Sheaf AddCommGrpCat.{u}) :
    (openClosedShortComplex U F).Exact := by
  rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]; intro x
  let S := TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ stalkFunctor AddCommGrpCat.{u} x
  by_cases hxU : x ∈ U
  · have : IsIso ((openClosedShortComplex U F).map S).f :=
      U.isIso_stalk_extensionByZeroAdjunction_counit F ⟨x, hxU⟩
    exact exact_of_epi_f
  · have : IsIso ((openClosedShortComplex U F).map S).g :=
      isIso_stalk_closedPushforwardUnit U F ⟨x, hxU⟩
    exact exact_of_mono_g

/-- **Unconditional Open-Closed Excision Short Exact Sequence**: for any topological space `X`, any
open subset `U : Opens X`, and any sheaf `F` of abelian groups on `X`, the sequence
`0 ⟶ j_!(j⁻¹ F) ⟶ F ⟶ i_*(i⁻¹ F) ⟶ 0` is short exact in `X.Sheaf AddCommGrpCat`. -/
theorem openClosedShortComplex_shortExact (F : X.Sheaf AddCommGrpCat.{u}) :
    (openClosedShortComplex U F).ShortExact where
  exact := openClosedShortComplex_exact U F
  mono_f := mono_openExtensionCounit U F
  epi_g := epi_closedPushforwardUnit U F

/-- Evaluating the open-closed excision sequence on sections over `W : Opens X` gives a short
complex of abelian groups `(j_! j⁻¹ F)(W) ⟶ F(W) ⟶ (i_* i⁻¹ F)(W)`. -/
@[expose] def openClosedSectionsShortComplex (F : X.Sheaf AddCommGrpCat.{u}) (W : Opens X) :
    ShortComplex AddCommGrpCat.{u} :=
  (openClosedShortComplex U F).map
    (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
      (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op W))

/-- First morphism of `TopCat.Sheaf.openClosedSectionsShortComplex U F W`. -/
@[simp, grind =] lemma openClosedSectionsShortComplex_f
    (F : X.Sheaf AddCommGrpCat.{u}) (W : Opens X) :
    (openClosedSectionsShortComplex U F W).f = (openExtensionCounit U F).hom.app (op W) := rfl

/-- Second morphism of `TopCat.Sheaf.openClosedSectionsShortComplex U F W`. -/
@[simp, grind =] lemma openClosedSectionsShortComplex_g
    (F : X.Sheaf AddCommGrpCat.{u}) (W : Opens X) :
    (openClosedSectionsShortComplex U F W).g = (closedPushforwardUnit U F).hom.app (op W) := rfl

/-- Evaluating `openExtensionCounit U F` on sections over `W : Opens X` gives a monomorphism. -/
instance mono_openExtensionCounit_app (F : X.Sheaf AddCommGrpCat.{u}) (W : Opens X) :
    Mono ((openExtensionCounit U F).hom.app (op W)) :=
  (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
    (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op W)).map_mono (openExtensionCounit U F)

/-- Taking sections over `W : Opens X` maps the open-closed excision sequence to a left-exact
sequence `0 ⟶ (j_! j⁻¹ F)(W) ⟶ F(W) ⟶ (i_* i⁻¹ F)(W)` of abelian groups. -/
theorem openClosedSectionsShortComplex_exact (F : X.Sheaf AddCommGrpCat.{u}) (W : Opens X) :
    (openClosedSectionsShortComplex U F W).Exact :=
  (openClosedShortComplex_exact U F).map_of_mono_of_preservesKernel
    (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
      (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op W))
    (mono_openExtensionCounit U F) inferInstance

/-- Canonical isomorphism between TauCeti's closed-support subsheaf
`F.supportedSectionsSheaf U.compl` (`Γ_{X \ U}(F)`) and the kernel of the open-restriction
adjunction unit `F ⟶ j_*(j⁻¹ F)`. -/
def supportedSectionsSheafIsoKernelRestrict (F : X.Sheaf AddCommGrpCat.{u}) :
    F.supportedSectionsSheaf U.compl ≅
      kernel ((U.sheafRestrictPushforwardAdjunction AddCommGrpCat.{u}).unit.app F) := by
  let η : F ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat.{u} U.inclusion').obj
      (U.sheafRestrict.obj F) := (U.sheafRestrictPushforwardAdjunction AddCommGrpCat.{u}).unit.app F
  have hmem_iff : ∀ (W : Opens X) (s : F.presheaf.obj (op W)),
      s ∈ F.supportedSections U.compl W ↔ η.hom.app (op W) s = 0 := fun W s ↦ by
    rw [CategoryTheory.Sheaf.mem_supportedSections_iff,
      U.sheafRestrictPushforwardAdjunction_unit_app_hom_app AddCommGrpCat.{u} F W]
    have heq : U.isOpenEmbedding.isOpenMap.functor.obj ((Opens.map U.inclusion').obj W) =
        W ⊓ U.compl.compl := by ext x; simp [Opens.compl_compl]
    let e := eqToIso heq
    have h1 : F.presheaf.map (U.compl.complInclusion W).op =
        F.presheaf.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W).op ≫
          F.presheaf.map e.inv.op := by
      rw [← F.presheaf.map_comp, ← op_comp,
        show e.inv ≫ U.isOpenEmbedding.isOpenMap.adjunction.counit.app W =
          U.compl.complInclusion W from Subsingleton.elim _ _]
    refine ⟨fun hs ↦ ?_, fun hs ↦ congr($(h1) s).trans
      ((congrArg (F.presheaf.map e.inv.op) hs).trans (map_zero _))⟩
    have h2 := congr($(h1) s); rw [hs] at h2
    exact (ConcreteCategory.bijective_of_isIso (F.presheaf.map e.inv.op)).1
      (h2.symm.trans (map_zero _).symm)
  have hcond : F.supportedSectionsι U.compl ≫ η = 0 := by
    apply ObjectProperty.hom_ext; ext ⟨W⟩ s
    have happ : ((F.supportedSectionsι U.compl ≫ η).hom.app (op W)) s =
        η.hom.app (op W) ((F.supportedSectionsι U.compl).hom.app (op W) s) := rfl
    have hz : ((0 : F.supportedSectionsSheaf U.compl ⟶
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} U.inclusion').obj
          (U.sheafRestrict.obj F)).hom.app (op W)) s = 0 := rfl
    exact happ.trans (((congrArg (η.hom.app (op W))
      (CategoryTheory.Sheaf.supportedSectionsι_hom_app_apply F U.compl (op W) s)).trans
        ((hmem_iff W s.1).mp s.2)).trans hz.symm)
  exact (KernelFork.IsLimit.ofι _ hcond
    (fun φ hφ ↦ CategoryTheory.Sheaf.supportedSectionsLift φ fun W s ↦
      (hmem_iff W.unop _).mpr (by simpa using congr($(hφ).hom.app W s)))
    (fun _ _ ↦ CategoryTheory.Sheaf.supportedSectionsLift_ι _ _)
    (fun _ _ _ hm ↦ by
      rw [← cancel_mono (F.supportedSectionsι U.compl), hm,
        CategoryTheory.Sheaf.supportedSectionsLift_ι])).conePointUniqueUpToIso (limit.isLimit _)

/-- Compatibility of `supportedSectionsSheafIsoKernelRestrict` with the kernel inclusion. -/
@[reassoc (attr := simp)] lemma supportedSectionsSheafIsoKernelRestrict_hom_comp_ι
    (F : X.Sheaf AddCommGrpCat.{u}) :
    (supportedSectionsSheafIsoKernelRestrict U F).hom ≫
      kernel.ι ((U.sheafRestrictPushforwardAdjunction AddCommGrpCat.{u}).unit.app F) =
      F.supportedSectionsι U.compl :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ (limit.isLimit _) WalkingParallelPair.zero

/-- Compatibility of the inverse of `supportedSectionsSheafIsoKernelRestrict` with
`CategoryTheory.Sheaf.supportedSectionsι`. -/
@[reassoc (attr := simp)] lemma supportedSectionsSheafIsoKernelRestrict_inv_comp_supportedSectionsι
    (F : X.Sheaf AddCommGrpCat.{u}) :
    (supportedSectionsSheafIsoKernelRestrict U F).inv ≫ F.supportedSectionsι U.compl =
      kernel.ι ((U.sheafRestrictPushforwardAdjunction AddCommGrpCat.{u}).unit.app F) := by
  rw [Iso.inv_comp_eq, supportedSectionsSheafIsoKernelRestrict_hom_comp_ι]
end ExcisionSequence
end TopCat.Sheaf

namespace TopCat.Sheaf
section RealPuncturedWitness
/-- The punctured real line `U = ℝ \ {0}` as an open subset of `TopCat.of ℝ`. -/
@[expose] def realNonzeroOpen : Opens (TopCat.of ℝ) :=
  ⟨({0} : Set ℝ)ᶜ, isClosed_singleton.isOpen_compl⟩

/-- Definitional expansion of `TopCat.Sheaf.realNonzeroOpen`. -/
lemma realNonzeroOpen_def :
    realNonzeroOpen = ⟨({0} : Set ℝ)ᶜ, isClosed_singleton.isOpen_compl⟩ := rfl

/-- Membership criterion for `TopCat.Sheaf.realNonzeroOpen`: `x ∈ ℝ \ {0}` iff `x ≠ 0`. -/
@[simp, grind =] lemma mem_realNonzeroOpen_iff {x : ℝ} : x ∈ realNonzeroOpen ↔ x ≠ 0 := Iff.rfl

/-- Extension by zero `j_!(j⁻¹ ℤ_ℝ)` of the locally constant integer sheaf from `ℝ \ {0}` to `ℝ`. -/
@[expose] def realPuncturedExtensionInt : (TopCat.of ℝ).Sheaf AddCommGrpCat.{0} :=
  (realNonzeroOpen.extensionByZero AddCommGrpCat.{0}).obj
    ((realNonzeroOpen.sheafRestrict :
        (TopCat.of ℝ).Sheaf AddCommGrpCat.{0} ⥤
          ((Opens.toTopCat (TopCat.of ℝ)).obj realNonzeroOpen).Sheaf AddCommGrpCat.{0}).obj
      (TopCat.locallyConstantAbSheaf (TopCat.of ℝ) ℤ))

/-- At `1 ∈ ℝ \ {0}`, the stalk of `realPuncturedExtensionInt` is canonically isomorphic to `ℤ`. -/
def realPuncturedExtensionIntStalkOneIso :
    realPuncturedExtensionInt.presheaf.stalk (1 : TopCat.of ℝ) ≅ AddCommGrpCat.of ℤ :=
  let pt : (Opens.toTopCat (TopCat.of ℝ)).obj realNonzeroOpen := ⟨1, one_ne_zero⟩
  realNonzeroOpen.extensionByZeroStalkIso _ pt ≪≫ realNonzeroOpen.sheafRestrictStalkIso _ pt ≪≫
    TopCat.locallyConstantAbStalkIso (X := TopCat.of ℝ) (R := ℤ) (1 : TopCat.of ℝ)

/-- `j_!(j⁻¹ ℤ_ℝ)` is nonzero on `ℝ` because its stalk at `1 ∈ ℝ \ {0}` is isomorphic to `ℤ`. -/
theorem not_isZero_realPuncturedExtensionInt : ¬ IsZero realPuncturedExtensionInt := fun hZero ↦
  one_ne_zero <| (AddCommGrpCat.subsingleton_of_isZero <|
    ((TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero realPuncturedExtensionInt).mp hZero
      (1 : TopCat.of ℝ)).of_iso realPuncturedExtensionIntStalkOneIso.symm).elim (1 : ℤ) 0

/-- Global sections of `ℤ_ℝ` over connected `ℝ` are canonically isomorphic to `ℤ`. -/
def realLocallyConstantIntGlobalIso :
    (TopCat.locallyConstantAbSheaf (TopCat.of ℝ) ℤ).presheaf.obj (op ⊤) ≅
      AddCommGrpCat.of ℤ := by
  have : PreconnectedSpace ↥(⊤ : Opens (TopCat.of ℝ)) :=
    Subtype.preconnectedSpace (isPreconnected_univ : _root_.IsPreconnected (Set.univ : Set ℝ))
  exact AddEquiv.toAddCommGrpIso
    { toFun := fun (f : LocallyConstant ↥(⊤ : Opens (TopCat.of ℝ)) ℤ) ↦
        f ⟨0, Opens.mem_top (0 : ℝ)⟩
      invFun := fun n ↦
        (LocallyConstant.const _ n : LocallyConstant ↥(⊤ : Opens (TopCat.of ℝ)) ℤ)
      left_inv := fun (f : LocallyConstant ↥(⊤ : Opens (TopCat.of ℝ)) ℤ) ↦
        LocallyConstant.ext fun x ↦
          LocallyConstant.apply_eq_of_preconnectedSpace f ⟨0, Opens.mem_top (0 : ℝ)⟩ x
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }

/-- Global sections of `ℤ_ℝ` form a nontrivial abelian group (`≅ ℤ`). -/
theorem nontrivial_globalSections_realLocallyConstantInt :
    Nontrivial ((TopCat.locallyConstantAbSheaf (TopCat.of ℝ) ℤ).presheaf.obj (op ⊤)) :=
  realLocallyConstantIntGlobalIso.addCommGroupIsoToAddEquiv.symm.injective.nontrivial

/-- Despite `j_!(j⁻¹ ℤ_ℝ)` being nonzero, its group of global sections over `ℝ` vanishes: any
global section injects into `ℤ_ℝ(ℝ) ≅ ℤ` yet has zero germ at `0 ∉ ℝ \ {0}`. -/
theorem isZero_globalSections_realPuncturedExtensionInt :
    IsZero (realPuncturedExtensionInt.presheaf.obj (op ⊤)) := by
  let F := TopCat.locallyConstantAbSheaf (TopCat.of ℝ) ℤ
  have : PreconnectedSpace ↥(⊤ : Opens (TopCat.of ℝ)) :=
    Subtype.preconnectedSpace (isPreconnected_univ : _root_.IsPreconnected (Set.univ : Set ℝ))
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  refine subsingleton_of_forall_eq 0 fun s ↦ ?_
  let ε : realPuncturedExtensionInt.presheaf.obj (op ⊤) ⟶ F.presheaf.obj (op ⊤) :=
    (openExtensionCounit realNonzeroOpen F).hom.app (op ⊤)
  refine ((AddCommGrpCat.mono_iff_injective ε).mp
    (mono_openExtensionCounit_app realNonzeroOpen F ⊤)) ?_
  let t : LocallyConstant ↥(⊤ : Opens (TopCat.of ℝ)) ℤ := ε s
  have hStalkZero : IsZero (realPuncturedExtensionInt.presheaf.stalk (0 : TopCat.of ℝ)) :=
    realNonzeroOpen.isZero_stalk_extensionByZero_of_notMem _ (not_not.mpr rfl)
  have hGermS : realPuncturedExtensionInt.presheaf.germ ⊤ (0 : TopCat.of ℝ)
      (Opens.mem_top (0 : ℝ)) s = 0 :=
    (AddCommGrpCat.subsingleton_of_isZero hStalkZero).elim _ _
  have hGermT : F.presheaf.germ ⊤ (0 : TopCat.of ℝ) (Opens.mem_top (0 : ℝ)) t = 0 :=
    (stalkFunctor_map_germ_apply ⊤ (0 : TopCat.of ℝ) (Opens.mem_top (0 : ℝ))
      (openExtensionCounit realNonzeroOpen F).hom s).symm.trans
      ((congrArg _ hGermS).trans (map_zero _))
  have ht0 : t ⟨0, Opens.mem_top (0 : ℝ)⟩ = 0 :=
    (TopCat.locallyConstantAbStalkIso_hom_germ (X := TopCat.of ℝ) (R := ℤ)
      (0 : TopCat.of ℝ) ⊤ (Opens.mem_top (0 : ℝ)) t).symm.trans
      ((congrArg _ hGermT).trans (map_zero _))
  have ht_eq_zero : t = 0 := LocallyConstant.ext fun x ↦
    (LocallyConstant.apply_eq_of_preconnectedSpace t x ⟨0, Opens.mem_top (0 : ℝ)⟩).trans ht0
  exact ht_eq_zero.trans (map_zero ε.hom).symm

/-- Global sections of `i_*(i⁻¹ ℤ_ℝ)` over `ℝ` (with `i : {0} ↪ ℝ`) are canonically isomorphic to
`ℤ` via the stalk at `0`. -/
def realOriginSkyscraperIntGlobalIso :
    ((((TopCat.Sheaf.pushforward AddCommGrpCat.{0} realNonzeroOpen.compl.closedInclusion).obj
      ((TopCat.Sheaf.pullback AddCommGrpCat.{0} realNonzeroOpen.compl.closedInclusion).obj
        (TopCat.locallyConstantAbSheaf (TopCat.of ℝ) ℤ))).presheaf).obj (op ⊤)) ≅
      AddCommGrpCat.of ℤ := by
  let F := TopCat.locallyConstantAbSheaf (TopCat.of ℝ) ℤ
  let i := realNonzeroOpen.compl.closedInclusion
  let P := ((TopCat.Sheaf.pullback AddCommGrpCat.{0} i).obj F).presheaf
  let z₀ : TopCat.of ↥(realNonzeroOpen.compl : Closeds (TopCat.of ℝ)) := ⟨0, not_not.mpr rfl⟩
  let W_top : Opens (TopCat.of ↥(realNonzeroOpen.compl : Closeds (TopCat.of ℝ))) := ⊤
  have hsub : ∀ y : TopCat.of ↥(realNonzeroOpen.compl : Closeds (TopCat.of ℝ)), y = z₀ :=
    fun ⟨y, hy⟩ ↦ Subtype.ext (not_not.mp hy)
  have hW : ∀ (W : Opens (TopCat.of ↥(realNonzeroOpen.compl : Closeds (TopCat.of ℝ)))),
      z₀ ∈ W → W = W_top := fun W hzW ↦
    Opens.ext (Set.eq_univ_of_forall fun y ↦ (hsub y).symm ▸ hzW)
  let nhdTop : OpenNhds z₀ := ⟨W_top, Opens.mem_top z₀⟩
  let c : Cocone ((OpenNhds.inclusion z₀).op ⋙ P) :=
    { pt := P.obj (op W_top)
      ι := { app := fun V ↦ P.map (eqToHom (congrArg op (hW V.unop.1 V.unop.2)))
             naturality := fun _ _ _ ↦ by
               dsimp; rw [Category.comp_id, ← P.map_comp]; congr 1 } }
  let eGerm : P.obj (op W_top) ≅ P.stalk z₀ :=
    { hom := P.germ W_top z₀ (Opens.mem_top z₀)
      inv := colimit.desc ((OpenNhds.inclusion z₀).op ⋙ P) c
      hom_inv_id := (colimit.ι_desc c (op nhdTop)).trans (P.map_id _)
      inv_hom_id := stalk_hom_ext P fun V hzV ↦ by
        have hV := hW V hzV; subst hV
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (colimit.ι_desc c (op nhdTop))).trans
          ((congrArg (· ≫ _) (P.map_id _)).trans ((Category.id_comp _).trans
            (Category.id_comp _).symm))) }
  have := stalkPushforward.stalkPushforward_iso_of_isInducing AddCommGrpCat.{0}
    realNonzeroOpen.compl.isClosedEmbedding_closedInclusion.isEmbedding.isInducing P z₀
  have := isIso_stalk_closedPushforwardUnit realNonzeroOpen F z₀
  exact P.mapIso (eqToIso (congrArg op (Opens.ext (Set.eq_univ_of_forall fun y ↦
      Opens.mem_top (i y))))) ≪≫ eGerm ≪≫
    (asIso (stalkPushforward AddCommGrpCat.{0} i P z₀)).symm ≪≫
    (asIso ((stalkFunctor AddCommGrpCat.{0} (i z₀)).map
      (closedPushforwardUnit realNonzeroOpen F).hom)).symm ≪≫
    TopCat.locallyConstantAbStalkIso (X := TopCat.of ℝ) (R := ℤ) (i z₀)

/-- Global sections of `i_*(i⁻¹ ℤ_ℝ)` over `ℝ` (with `i : {0} ↪ ℝ`) form a nontrivial abelian
group (`≅ ℤ`). -/
theorem nontrivial_globalSections_realOriginSkyscraperInt :
    Nontrivial
      ((((TopCat.Sheaf.pushforward AddCommGrpCat.{0} realNonzeroOpen.compl.closedInclusion).obj
        ((TopCat.Sheaf.pullback AddCommGrpCat.{0} realNonzeroOpen.compl.closedInclusion).obj
          (TopCat.locallyConstantAbSheaf (TopCat.of ℝ) ℤ))).presheaf).obj (op ⊤)) :=
  realOriginSkyscraperIntGlobalIso.addCommGroupIsoToAddEquiv.symm.injective.nontrivial

/-- `j_!(j⁻¹ ℤ_ℝ)` on `ℝ` is not flasque: its global sections over `ℝ` vanish, whereas its sections
over `U = ℝ \ {0}` recover `ℤ_ℝ(U)` and contain the nonzero constant section `1`. -/
theorem not_isFlasque_realPuncturedExtensionInt :
    ¬ TopCat.Sheaf.IsFlasque realPuncturedExtensionInt := by
  intro hFlasque
  let F := TopCat.locallyConstantAbSheaf (TopCat.of ℝ) ℤ
  let R : (TopCat.of ℝ).Sheaf AddCommGrpCat.{0} ⥤
      ((Opens.toTopCat (TopCat.of ℝ)).obj realNonzeroOpen).Sheaf AddCommGrpCat.{0} :=
    realNonzeroOpen.sheafRestrict
  let e : R.obj realPuncturedExtensionInt ≅ R.obj F :=
    (realNonzeroOpen.extensionByZeroCompRestrictIso AddCommGrpCat.{0}).app (R.obj F)
  let U_top : Opens ((Opens.toTopCat (TopCat.of ℝ)).obj realNonzeroOpen) := ⊤
  let V : Opens (TopCat.of ℝ) := realNonzeroOpen.isOpenEmbedding.isOpenMap.functor.obj U_top
  have hsurj_res : Function.Surjective
      (realPuncturedExtensionInt.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op) :=
    (AddCommGrpCat.epi_iff_surjective _).mp
      (TopCat.Presheaf.IsFlasque.epi (F := realPuncturedExtensionInt.presheaf)
        (homOfLE (le_top : V ≤ ⊤)).op)
  have : Subsingleton (realPuncturedExtensionInt.presheaf.obj (op ⊤)) :=
    AddCommGrpCat.subsingleton_of_isZero isZero_globalSections_realPuncturedExtensionInt
  have : Subsingleton ((R.obj realPuncturedExtensionInt).presheaf.obj (op U_top)) :=
    hsurj_res.subsingleton
  have hSubRF : Subsingleton ((R.obj F).presheaf.obj (op U_top)) :=
    (ConcreteCategory.bijective_of_isIso (e.inv.hom.app (op U_top))).1.subsingleton
  let pt : (Opens.toTopCat (TopCat.of ℝ)).obj realNonzeroOpen := ⟨1, one_ne_zero⟩
  have h1V : (1 : ℝ) ∈ V := ⟨pt, Opens.mem_top pt, rfl⟩
  have heq := hSubRF.elim (LocallyConstant.const ↥V (1 : ℤ)) (LocallyConstant.const ↥V (0 : ℤ))
  exact one_ne_zero (congrArg (fun f : LocallyConstant ↥V ℤ ↦ f ⟨1, h1V⟩) heq)
end RealPuncturedWitness
end TopCat.Sheaf
end
