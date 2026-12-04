/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Point.Comap
public import Mathlib.CategoryTheory.Sites.Point.Monoidal
public import Mathlib.CategoryTheory.Sites.Pullback
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.ModSheafCohom
public import TauCeti.CategoryTheory.Sites.Pullback

/-!
# Exact Strong-Monoidal Site Pullbacks

Following A. Grothendieck (SGA 4, Exposés IV–VIII), this module establishes general reusable
exactness, linearity, and strong-monoidality infrastructure for morphisms of sites (ZERO
uninstantiated hypotheses, ZERO `sorry`, ZERO `axiom`, ZERO `import all`):

1. **Exactness Transport via Essentially Small Dense Subsites**
   (`isRightAdjoint_and_preservesFiniteLimits_of_factor`, `additive_sheafPushforwardContinuous`,
   `linear_sheafPushforwardContinuous`, `linear_sheafPullback`): transports existence of sheaf
   pullback `u^*` and finite-limit preservation across an essentially small dense subsite.
2. **Strong Monoidality of Site Pullbacks via Points**
   (`instLaxMonoidalSheafPushforwardContinuous`, `monoidalSheafPullbackOfPoints`): constructs the
   canonical lax-monoidal structure on `u_*` and proves that `u^* : Sheaf J (ModuleCat Λ) ⥤
   Sheaf K (ModuleCat Λ)` is strong monoidal whenever `(D, K)` has a conservative family of points.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.SitePullbackMonoidal

universe u

/-! ### 1. Exactness Transport via Essentially Small Dense Subsites -/

section ExactnessTransport

/-- **Pushforward Right-Adjointness and Pullback Left-Exactness via Dense Essentially-Small
Factorization** (`\label{thm:sct-spm-exact}`): if `u = u₀ ⋙ ι` factors through an essentially
small site `(D₀, K₀)` whose pushforward along `ι` is an equivalence of sheaf categories via a
representably flat continuous functor `u₀` from an essentially small site `(C, J)`, then `u_*` is
a right adjoint and `u^*` preserves finite limits. -/
theorem isRightAdjoint_and_preservesFiniteLimits_of_factor
    {C : Type*} [Category.{u} C] {J : GrothendieckTopology C} [EssentiallySmall.{u} C]
    {D₀ : Type*} [Category.{u} D₀] {K₀ : GrothendieckTopology D₀} [EssentiallySmall.{u} D₀]
    {D : Type*} [Category.{u} D] {K : GrothendieckTopology D}
    (ι : D₀ ⥤ D) (u₀ : C ⥤ D₀)
    (A : Type*) [Category.{u} A]
    {FA : A → A → Type*} {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
    [ConcreteCategory.{u} A FA] [PreservesLimits (CategoryTheory.forget A)]
    [HasColimitsOfSize.{u, u} A] [HasLimitsOfSize.{u, u} A]
    [(CategoryTheory.forget A).ReflectsIsomorphisms]
    [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]
    [ι.IsContinuous K₀ K] [(ι.sheafPushforwardContinuous A K₀ K).IsEquivalence]
    [u₀.IsContinuous J K₀] [RepresentablyFlat u₀] [(u₀ ⋙ ι).IsContinuous J K] :
    ((u₀ ⋙ ι).sheafPushforwardContinuous A J K).IsRightAdjoint ∧
      ∀ (_ : ((u₀ ⋙ ι).sheafPushforwardContinuous A J K).IsRightAdjoint),
        PreservesFiniteLimits ((u₀ ⋙ ι).sheafPullback A J K) := by
  let eC : C ≌ SmallModel.{u} C := equivSmallModel.{u} C
  let eD₀ : D₀ ≌ SmallModel.{u} D₀ := equivSmallModel.{u} D₀
  let Jsm : GrothendieckTopology (SmallModel.{u} C) := eC.inverse.inducedTopology J
  let Ksm : GrothendieckTopology (SmallModel.{u} D₀) := eD₀.inverse.inducedTopology K₀
  let uSm : SmallModel.{u} C ⥤ SmallModel.{u} D₀ := eC.inverse ⋙ u₀ ⋙ eD₀.functor
  have : RepresentablyFlat uSm := inferInstance
  have : eC.inverse.IsContinuous Jsm J := inferInstance
  have : eD₀.functor.IsContinuous K₀ Ksm := inferInstance
  have : uSm.IsContinuous Jsm Ksm := by
    have : (u₀ ⋙ eD₀.functor).IsContinuous J Ksm :=
      Functor.isContinuous_comp u₀ eD₀.functor J K₀ Ksm
    exact Functor.isContinuous_comp eC.inverse (u₀ ⋙ eD₀.functor) Jsm J Ksm
  have : HasSheafify Jsm A := inferInstance
  have : HasSheafify Ksm A := inferInstance
  have : ∀ (F : (SmallModel.{u} C)ᵒᵖ ⥤ A), uSm.op.HasLeftKanExtension F :=
    fun _ ↦ inferInstance
  have hAdjSm : (uSm.sheafPushforwardContinuous A Jsm Ksm).IsRightAdjoint :=
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous uSm A Jsm Ksm).isRightAdjoint
  have hLimSm : PreservesFiniteLimits (uSm.sheafPullback A Jsm Ksm) := by
    have : PreservesLimitsOfSize.{0, 0} (CategoryTheory.forget A) :=
      preservesLimitsOfSize_shrink (CategoryTheory.forget A)
    have : ReflectsLimits (CategoryTheory.forget A) := reflectsLimits_of_reflectsIsomorphisms
    have : ReflectsLimitsOfSize.{0, 0} (CategoryTheory.forget A) :=
      reflectsLimits_of_reflectsIsomorphisms
    exact Functor.sheafPullbackConstruction.preservesFiniteLimits uSm A Jsm Ksm
  let EC : Sheaf J A ≌ Sheaf Jsm A := eC.sheafCongr J Jsm A
  let ED₀ : Sheaf K₀ A ≌ Sheaf Ksm A := eD₀.sheafCongr K₀ Ksm A
  let Eι : Sheaf K A ≌ Sheaf K₀ A := (ι.sheafPushforwardContinuous A K₀ K).asEquivalence
  let pfComp : Sheaf K A ⥤ Sheaf J A :=
    Eι.functor ⋙ ED₀.functor ⋙ uSm.sheafPushforwardContinuous A Jsm Ksm ⋙ EC.inverse
  let αX (X : C) :
      ι.obj (u₀.obj X) ≅
        ι.obj (eD₀.inverse.obj (eD₀.functor.obj (u₀.obj (eC.inverse.obj (eC.functor.obj X))))) :=
    ι.mapIso (u₀.mapIso (eC.unitIso.app X) ≪≫
      eD₀.unitIso.app (u₀.obj (eC.inverse.obj (eC.functor.obj X))))
  let isoPf : pfComp ≅ (u₀ ⋙ ι).sheafPushforwardContinuous A J K :=
    NatIso.ofComponents
      (fun G ↦ ObjectProperty.isoMk _ <|
        NatIso.ofComponents (fun X ↦ G.obj.mapIso (αX X.unop).op)
          (fun {X Y} f ↦ by
            have hnat : (αX Y.unop).hom ≫ ι.map (eD₀.inverse.map (eD₀.functor.map
                (u₀.map (eC.inverse.map (eC.functor.map f.unop))))) =
                ι.map (u₀.map f.unop) ≫ (αX X.unop).hom := by
              change ι.map (u₀.map (eC.unit.app Y.unop) ≫
                  eD₀.unit.app (u₀.obj (eC.inverse.obj (eC.functor.obj Y.unop)))) ≫
                  ι.map (eD₀.inverse.map (eD₀.functor.map
                    (u₀.map (eC.inverse.map (eC.functor.map f.unop))))) =
                ι.map (u₀.map f.unop) ≫
                  ι.map (u₀.map (eC.unit.app X.unop) ≫
                    eD₀.unit.app (u₀.obj (eC.inverse.obj (eC.functor.obj X.unop))))
              rw [← ι.map_comp, ← ι.map_comp]
              congr 1
              have hD := eD₀.unit.naturality (u₀.map (eC.inverse.map (eC.functor.map f.unop)))
              have hC := eC.unit.naturality f.unop
              dsimp only [Functor.comp_map, Functor.id_map] at hD hC
              rw [Category.assoc, ← hD, ← Category.assoc, ← u₀.map_comp, ← hC, u₀.map_comp,
                Category.assoc]
            change G.obj.map (ι.map (eD₀.inverse.map (eD₀.functor.map
                (u₀.map (eC.inverse.map (eC.functor.map f.unop)))))).op ≫
              G.obj.map (αX Y.unop).hom.op =
              G.obj.map (αX X.unop).hom.op ≫ G.obj.map (ι.map (u₀.map f.unop)).op
            rw [← G.obj.map_comp, ← G.obj.map_comp, ← op_comp, ← op_comp, hnat]))
      (fun {G₁ G₂} f ↦ by
        apply Sheaf.hom_ext
        apply NatTrans.ext
        funext X
        exact (f.hom.naturality (αX X.unop).hom.op).symm)
  have hAdjComp : pfComp.IsRightAdjoint :=
    have : Eι.functor.IsRightAdjoint := Eι.symm.toAdjunction.isRightAdjoint
    have : ED₀.functor.IsRightAdjoint := ED₀.symm.toAdjunction.isRightAdjoint
    have : EC.inverse.IsRightAdjoint := EC.toAdjunction.isRightAdjoint
    inferInstance
  have hAdjU : ((u₀ ⋙ ι).sheafPushforwardContinuous A J K).IsRightAdjoint :=
    Functor.isRightAdjoint_of_iso isoPf
  refine ⟨hAdjU, fun _ ↦ ?_⟩
  let adjComp : (EC.functor ⋙ uSm.sheafPullback A Jsm Ksm ⋙ ED₀.inverse ⋙ Eι.inverse) ⊣
      pfComp :=
    EC.toAdjunction.comp <|
      (uSm.sheafAdjunctionContinuous A Jsm Ksm).comp <|
        ED₀.symm.toAdjunction.comp Eι.symm.toAdjunction
  let adjU : ((u₀ ⋙ ι).sheafPullback A J K) ⊣ pfComp :=
    ((u₀ ⋙ ι).sheafAdjunctionContinuous A J K).ofNatIsoRight isoPf.symm
  let isoPb : ((u₀ ⋙ ι).sheafPullback A J K) ≅
      EC.functor ⋙ uSm.sheafPullback A Jsm Ksm ⋙ ED₀.inverse ⋙ Eι.inverse :=
    adjU.leftAdjointUniq adjComp
  exact preservesFiniteLimits_of_natIso isoPb.symm

end ExactnessTransport

/-! ### 2. Linearity and Strong Monoidality of Site Pullbacks -/

section MonoidalPullback

variable {C : Type*} [Category.{u} C] (J : GrothendieckTopology C)
variable {D : Type*} [Category.{u} D] (K : GrothendieckTopology D)
variable (Λ : Type u) [CommRing Λ]

/-- Pushforward of sheaves of `Λ`-modules along any continuous functor is additive
(`\label{lem:sct-spm-linear}`). -/
instance additive_sheafPushforwardContinuous (u : C ⥤ D) [u.IsContinuous J K] :
    (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K).Additive where
  map_add := by
    intro _ _ _ _
    ext X
    rfl

/-- Pushforward of sheaves of `Λ`-modules along any continuous functor is `Λ`-linear
(`\label{lem:sct-spm-linear}`). -/
instance linear_sheafPushforwardContinuous (u : C ⥤ D) [u.IsContinuous J K] :
    (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K).Linear Λ where
  map_smul _ _ := by
    ext X
    rfl

/-- Pullback of sheaves of `Λ`-modules along a continuous functor is `Λ`-linear whenever it exists
(`\label{lem:sct-spm-linear}`). -/
theorem linear_sheafPullback (u : C ⥤ D) [u.IsContinuous J K]
    [(u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K).IsRightAdjoint] :
    (u.sheafPullback (ModuleCat.{u} Λ) J K).Linear Λ := by
  let adj := u.sheafAdjunctionContinuous (ModuleCat.{u} Λ) J K
  have : (u.sheafPullback (ModuleCat.{u} Λ) J K).Additive := adj.left_adjoint_additive
  refine ⟨fun {F G} f c ↦ ?_⟩
  apply (adj.homEquiv F ((u.sheafPullback (ModuleCat.{u} Λ) J K).obj G)).injective
  have hL : adj.homEquiv F _ ((u.sheafPullback (ModuleCat.{u} Λ) J K).map (c • f)) =
      c • adj.homEquiv F _ ((u.sheafPullback (ModuleCat.{u} Λ) J K).map f) := by
    rw [← Category.comp_id ((u.sheafPullback (ModuleCat.{u} Λ) J K).map (c • f)),
      ← Category.comp_id ((u.sheafPullback (ModuleCat.{u} Λ) J K).map f),
      adj.homEquiv_naturality_left, adj.homEquiv_naturality_left, Linear.smul_comp]
  have hR : adj.homEquiv F _ (c • (u.sheafPullback (ModuleCat.{u} Λ) J K).map f) =
      c • adj.homEquiv F _ ((u.sheafPullback (ModuleCat.{u} Λ) J K).map f) := by
    rw [adj.homEquiv_unit, adj.homEquiv_unit, Functor.map_smul, Linear.comp_smul]
  exact hL.trans hR.symm

variable [HasSheafify J (ModuleCat.{u} Λ)] [HasSheafify K (ModuleCat.{u} Λ)]
variable [(J.W (A := ModuleCat.{u} Λ)).IsMonoidal] [(K.W (A := ModuleCat.{u} Λ)).IsMonoidal]

attribute [local instance] Sheaf.monoidalCategory

/-- Canonical natural isomorphism identifying `u_*` with
`sheafToPresheaf K ⋙ whiskeringLeft u.op ⋙ presheafToSheaf J`
(`\label{lem:sct-spm-lax}`). -/
@[expose] def sheafPushforwardCompFactorIso (u : C ⥤ D) [u.IsContinuous J K] :
    sheafToPresheaf K (ModuleCat.{u} Λ) ⋙
      (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (ModuleCat.{u} Λ)).obj u.op ⋙
      presheafToSheaf J (ModuleCat.{u} Λ) ≅
    u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K := by
  have : (sheafToPresheaf J (ModuleCat.{u} Λ)).Full :=
    (fullyFaithfulSheafToPresheaf J (ModuleCat.{u} Λ)).full
  have : (sheafToPresheaf J (ModuleCat.{u} Λ)).Faithful :=
    (fullyFaithfulSheafToPresheaf J (ModuleCat.{u} Λ)).faithful
  have hIso : ∀ G : Sheaf K (ModuleCat.{u} Λ),
      IsIso ((sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app
        ((u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K).obj G)) := fun G ↦ by
    have : Epi ((sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app
        ((u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K).obj G)) :=
      Adjunction.counit_epi_of_R_faithful (sheafificationAdjunction J (ModuleCat.{u} Λ)) _
    have : IsSplitMono ((sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app
        ((u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K).obj G)) :=
      Adjunction.counit_isSplitMono_of_R_full (sheafificationAdjunction J (ModuleCat.{u} Λ)) _
    exact isIso_of_epi_of_isSplitMono _
  exact NatIso.ofComponents
    (fun G ↦ @asIso _ _ _ _ ((sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app
      ((u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K).obj G)) (hIso G))
    (fun {_ _} f ↦
      (sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.naturality
        ((u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K).map f))

omit [HasSheafify K (ModuleCat.{u} Λ)] [(J.W (A := ModuleCat.{u} Λ)).IsMonoidal]
  [(K.W (A := ModuleCat.{u} Λ)).IsMonoidal] in
@[simp] lemma sheafPushforwardCompFactorIso_hom_app (u : C ⥤ D) [u.IsContinuous J K]
    (G : Sheaf K (ModuleCat.{u} Λ)) :
    (sheafPushforwardCompFactorIso J K Λ u).hom.app G =
      (sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app
        ((u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K).obj G) := by
  unfold sheafPushforwardCompFactorIso
  rfl

/-- Lax monoidal structure on `u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K`
(`\label{lem:sct-spm-lax}`). -/
@[expose, instance_reducible]
def instLaxMonoidalSheafPushforwardContinuous (u : C ⥤ D) [u.IsContinuous J K] :
    (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K).LaxMonoidal :=
  let : (sheafToPresheaf K (ModuleCat.{u} Λ)).LaxMonoidal :=
    (sheafificationAdjunction K (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
  let i := sheafPushforwardCompFactorIso J K Λ u
  let F := sheafToPresheaf K (ModuleCat.{u} Λ) ⋙
    (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (ModuleCat.{u} Λ)).obj u.op ⋙
    presheafToSheaf J (ModuleCat.{u} Λ)
  Functor.LaxMonoidal.ofTensorHom
    (ε := Functor.LaxMonoidal.ε F ≫ i.hom.app (𝟙_ _))
    (μ := fun X Y ↦ (i.inv.app X ⊗ₘ i.inv.app Y) ≫ Functor.LaxMonoidal.μ F X Y ≫ i.hom.app (X ⊗ Y))
    (μ_natural := fun {X Y X' Y'} f g ↦ by
      simp only [Category.assoc, ← i.hom.naturality]
      rw [← Category.assoc _ (i.inv.app Y ⊗ₘ i.inv.app Y'), tensorHom_comp_tensorHom,
        i.inv.naturality f, i.inv.naturality g, ← tensorHom_comp_tensorHom, Category.assoc,
        Functor.LaxMonoidal.μ_natural_assoc F f g])
    (associativity := fun X Y Z ↦ by
      simp only [Category.assoc, ← i.hom.naturality]
      have h1 : (((i.inv.app X ⊗ₘ i.inv.app Y) ≫ Functor.LaxMonoidal.μ F X Y ≫
            i.hom.app (X ⊗ Y)) ⊗ₘ 𝟙 _) ≫ (i.inv.app (X ⊗ Y) ⊗ₘ i.inv.app Z) =
          (((i.inv.app X ⊗ₘ i.inv.app Y) ⊗ₘ i.inv.app Z) ≫
            (Functor.LaxMonoidal.μ F X Y ⊗ₘ 𝟙 (F.obj Z))) := by
        rw [tensorHom_comp_tensorHom, Category.id_comp, Category.assoc, Category.assoc,
          Iso.hom_inv_id_app, Category.comp_id, tensorHom_comp_tensorHom, Category.comp_id]
      have h2 : (𝟙 _ ⊗ₘ ((i.inv.app Y ⊗ₘ i.inv.app Z) ≫ Functor.LaxMonoidal.μ F Y Z ≫
            i.hom.app (Y ⊗ Z))) ≫ (i.inv.app X ⊗ₘ i.inv.app (Y ⊗ Z)) =
          ((i.inv.app X ⊗ₘ (i.inv.app Y ⊗ₘ i.inv.app Z)) ≫
            (𝟙 (F.obj X) ⊗ₘ Functor.LaxMonoidal.μ F Y Z)) := by
        rw [tensorHom_comp_tensorHom, Category.id_comp, Category.assoc, Category.assoc,
          Iso.hom_inv_id_app, Category.comp_id, tensorHom_comp_tensorHom, Category.comp_id]
      rw [← Category.assoc _ (i.inv.app (X ⊗ Y) ⊗ₘ i.inv.app Z), h1, Category.assoc,
        tensorHom_id, Functor.LaxMonoidal.associativity_assoc F X Y Z,
        ← Category.assoc (𝟙 _ ⊗ₘ _) (i.inv.app X ⊗ₘ i.inv.app (Y ⊗ Z)), h2,
        ← Category.assoc _ (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom, associator_naturality,
        id_tensorHom, Category.assoc, Category.assoc])
    (left_unitality := fun X ↦ by
      simp only [Category.assoc, ← i.hom.naturality]
      have h1 : ((Functor.LaxMonoidal.ε F ≫ i.hom.app (𝟙_ _)) ⊗ₘ 𝟙 _) ≫
            (i.inv.app (𝟙_ _) ⊗ₘ i.inv.app X) =
          (𝟙 _ ⊗ₘ i.inv.app X) ≫ (Functor.LaxMonoidal.ε F ⊗ₘ 𝟙 (F.obj X)) := by
        rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.assoc,
          Iso.hom_inv_id_app, Category.comp_id, Category.id_comp, Category.id_comp,
          Category.comp_id]
      rw [← Category.assoc _ (i.inv.app (𝟙_ _) ⊗ₘ i.inv.app X), h1, Category.assoc, tensorHom_id]
      have hlu := Functor.LaxMonoidal.left_unitality_assoc F X (i.hom.app X)
      change (λ_ ((u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K).obj X)).hom =
        (𝟙 _ ⊗ₘ i.inv.app X) ≫
          Functor.LaxMonoidal.ε F ▷ F.obj X ≫ Functor.LaxMonoidal.μ F (𝟙_ _) X ≫
            F.map (λ_ X).hom ≫ i.hom.app X
      rw [← hlu, ← Category.assoc, id_tensorHom, leftUnitor_naturality, Category.assoc,
        Iso.inv_hom_id_app, Category.comp_id])
    (right_unitality := fun X ↦ by
      simp only [Category.assoc, ← i.hom.naturality]
      have h1 : (𝟙 _ ⊗ₘ (Functor.LaxMonoidal.ε F ≫ i.hom.app (𝟙_ _))) ≫
            (i.inv.app X ⊗ₘ i.inv.app (𝟙_ _)) =
          (i.inv.app X ⊗ₘ 𝟙 _) ≫ (𝟙 (F.obj X) ⊗ₘ Functor.LaxMonoidal.ε F) := by
        rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.assoc,
          Iso.hom_inv_id_app, Category.comp_id, Category.id_comp, Category.id_comp,
          Category.comp_id]
      rw [← Category.assoc _ (i.inv.app X ⊗ₘ i.inv.app (𝟙_ _)), h1, Category.assoc, id_tensorHom]
      have hru := Functor.LaxMonoidal.right_unitality_assoc F X (i.hom.app X)
      change (ρ_ ((u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K).obj X)).hom =
        (i.inv.app X ⊗ₘ 𝟙 _) ≫
          F.obj X ◁ Functor.LaxMonoidal.ε F ≫ Functor.LaxMonoidal.μ F X (𝟙_ _) ≫
            F.map (ρ_ X).hom ≫ i.hom.app X
      rw [← hru, ← Category.assoc, tensorHom_id, rightUnitor_naturality, Category.assoc,
        Iso.inv_hom_id_app, Category.comp_id])

private lemma skyscraper_homEquiv_app_π {C' : Type*} [Category.{u} C']
    {J' : GrothendieckTopology C'} (Ψ : GrothendieckTopology.Point.{u} J')
    (F : Sheaf J' (ModuleCat.{u} Λ)) (M : ModuleCat.{u} Λ)
    (f : (Ψ.sheafFiber (A := ModuleCat.{u} Λ)).obj F ⟶ M) (Y : C') (y : Ψ.fiber.obj Y) :
    ((Ψ.skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)).homEquiv F M f).hom.app (op Y) ≫
      Pi.π (fun _ : Ψ.fiber.obj Y ↦ M) y = Ψ.toPresheafFiber Y y F.obj ≫ f :=
  (congrArg (fun τ ↦ τ.app (op Y) ≫ Pi.π (fun _ : Ψ.fiber.obj Y ↦ M) y)
    (Ψ.skyscraperSheafAdjunction_homEquiv_apply_hom (A := ModuleCat.{u} Λ) (F := F) f)).trans
    (Ψ.skyscraperPresheafHomEquiv_app_π f Y y)

/-- Explicit formula for the unit map `ε` of `instLaxMonoidalSheafPushforwardContinuous`
(`\label{lem:sct-spm-lax}`). -/
lemma instLaxMonoidalSheafPushforwardContinuous_ε (u : C ⥤ D) [u.IsContinuous J K] :
    let := instLaxMonoidalSheafPushforwardContinuous J K Λ u
    let : (sheafToPresheaf K (ModuleCat.{u} Λ)).LaxMonoidal :=
      (sheafificationAdjunction K (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
    Functor.LaxMonoidal.ε (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K) =
      Functor.LaxMonoidal.ε (sheafToPresheaf K (ModuleCat.{u} Λ) ⋙
          (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (ModuleCat.{u} Λ)).obj u.op ⋙
          presheafToSheaf J (ModuleCat.{u} Λ)) ≫
        (sheafPushforwardCompFactorIso J K Λ u).hom.app (𝟙_ _) :=
  rfl

/-- Explicit formula for the tensor comparison map `μ` of
`instLaxMonoidalSheafPushforwardContinuous` (`\label{lem:sct-spm-lax}`). -/
lemma instLaxMonoidalSheafPushforwardContinuous_μ (u : C ⥤ D) [u.IsContinuous J K]
    (X Y : Sheaf K (ModuleCat.{u} Λ)) :
    let := instLaxMonoidalSheafPushforwardContinuous J K Λ u
    let : (sheafToPresheaf K (ModuleCat.{u} Λ)).LaxMonoidal :=
      (sheafificationAdjunction K (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
    let i := sheafPushforwardCompFactorIso J K Λ u
    Functor.LaxMonoidal.μ (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K) X Y =
      (i.inv.app X ⊗ₘ i.inv.app Y) ≫
        Functor.LaxMonoidal.μ (sheafToPresheaf K (ModuleCat.{u} Λ) ⋙
          (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (ModuleCat.{u} Λ)).obj u.op ⋙
          presheafToSheaf J (ModuleCat.{u} Λ)) X Y ≫
        i.hom.app (X ⊗ Y) :=
  rfl

/-- Compatibility of the lax monoidal unit `ε` of continuous sheaf pushforward with
sheafification (`\label{lem:sct-spm-lax}`). -/
lemma laxMonoidal_sheafPushforward_toSheafify_ε (u : C ⥤ D) [u.IsContinuous J K] (X : C) :
    let := instLaxMonoidalSheafPushforwardContinuous J K Λ u
    (toSheafify J (𝟙_ (Cᵒᵖ ⥤ ModuleCat.{u} Λ))).app (op X) ≫
        (Functor.OplaxMonoidal.η (presheafToSheaf J (ModuleCat.{u} Λ))).hom.app (op X) ≫
        (Functor.LaxMonoidal.ε (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K)).hom.app
          (op X) =
      (toSheafify K (𝟙_ (Dᵒᵖ ⥤ ModuleCat.{u} Λ))).app (op (u.obj X)) ≫
        (Functor.OplaxMonoidal.η (presheafToSheaf K (ModuleCat.{u} Λ))).hom.app (op (u.obj X)) := by
  let _instK : (sheafToPresheaf K (ModuleCat.{u} Λ)).LaxMonoidal :=
    (sheafificationAdjunction K (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
  let _instPush := instLaxMonoidalSheafPushforwardContinuous J K Λ u
  have : (sheafToPresheaf J (ModuleCat.{u} Λ)).Full :=
    (fullyFaithfulSheafToPresheaf J (ModuleCat.{u} Λ)).full
  have : (sheafToPresheaf J (ModuleCat.{u} Λ)).Faithful :=
    (fullyFaithfulSheafToPresheaf J (ModuleCat.{u} Λ)).faithful
  let α : 𝟙_ (Cᵒᵖ ⥤ ModuleCat.{u} Λ) ⟶
      ((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (ModuleCat.{u} Λ)).obj u.op).obj
        ((sheafToPresheaf K (ModuleCat.{u} Λ)).obj (𝟙_ (Sheaf K (ModuleCat.{u} Λ)))) :=
    Functor.LaxMonoidal.ε ((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (ModuleCat.{u} Λ)).obj u.op) ≫
      ((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (ModuleCat.{u} Λ)).obj u.op).map
        (Functor.LaxMonoidal.ε (sheafToPresheaf K (ModuleCat.{u} Λ)))
  have h1 : toSheafify J (𝟙_ (Cᵒᵖ ⥤ ModuleCat.{u} Λ)) ≫
      ((Functor.OplaxMonoidal.η (presheafToSheaf J (ModuleCat.{u} Λ))) ≫
        Functor.LaxMonoidal.ε (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K)).hom = α := by
    have htri := (sheafificationAdjunction J (ModuleCat.{u} Λ)).right_triangle_components
      ((u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K).obj (𝟙_ _))
    have hnat := (sheafificationAdjunction J (ModuleCat.{u} Λ)).unit.naturality α
    dsimp only [Functor.comp_map, Functor.id_map] at hnat
    have hεu : Functor.LaxMonoidal.ε (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K) =
        Functor.LaxMonoidal.ε (presheafToSheaf J (ModuleCat.{u} Λ)) ≫
          (presheafToSheaf J (ModuleCat.{u} Λ)).map α ≫
          (sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app
            ((u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K).obj (𝟙_ _)) := by
      let c : (presheafToSheaf J (ModuleCat.{u} Λ)).obj
            (((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (ModuleCat.{u} Λ)).obj u.op).obj
              ((sheafToPresheaf K (ModuleCat.{u} Λ)).obj (𝟙_ (Sheaf K (ModuleCat.{u} Λ))))) ⟶
          (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K).obj (𝟙_ _) :=
        (sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app
          ((u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K).obj (𝟙_ _))
      have hLHS : Functor.LaxMonoidal.ε (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K) =
          (Functor.LaxMonoidal.ε (presheafToSheaf J (ModuleCat.{u} Λ)) ≫
            (presheafToSheaf J (ModuleCat.{u} Λ)).map
              (Functor.LaxMonoidal.ε
                ((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (ModuleCat.{u} Λ)).obj u.op)) ≫
            (presheafToSheaf J (ModuleCat.{u} Λ)).map
              (((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (ModuleCat.{u} Λ)).obj u.op).map
                (Functor.LaxMonoidal.ε (sheafToPresheaf K (ModuleCat.{u} Λ))))) ≫ c := rfl
      refine hLHS.trans ?_
      rw [Category.assoc, Category.assoc, ← Category.assoc ((presheafToSheaf J _).map _),
        ← CategoryTheory.Functor.map_comp]
    have hηε : Functor.OplaxMonoidal.η (presheafToSheaf J (ModuleCat.{u} Λ)) ≫
        Functor.LaxMonoidal.ε (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K) =
        (presheafToSheaf J (ModuleCat.{u} Λ)).map α ≫
        (sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app
          ((u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K).obj (𝟙_ _)) := by
      rw [hεu, ← Category.assoc, Functor.Monoidal.η_ε, Category.id_comp]
    rw [hηε]
    change (sheafificationAdjunction J (ModuleCat.{u} Λ)).unit.app _ ≫
      (sheafToPresheaf J (ModuleCat.{u} Λ)).map ((presheafToSheaf J (ModuleCat.{u} Λ)).map α) ≫
        (sheafToPresheaf J (ModuleCat.{u} Λ)).map
          ((sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app
            ((u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K).obj (𝟙_ _))) = α
    rw [← Category.assoc, ← hnat, Category.assoc]
    exact (congrArg (α ≫ ·) htri).trans (Category.comp_id α)
  have h2 := congrArg (fun τ ↦ τ.app (op X)) h1
  refine h2.trans ?_
  change 𝟙 _ ≫ (toSheafify K (𝟙_ (Dᵒᵖ ⥤ ModuleCat.{u} Λ))).app (op (u.obj X)) ≫
      (Functor.OplaxMonoidal.η (presheafToSheaf K (ModuleCat.{u} Λ))).hom.app (op (u.obj X)) = _
  exact Category.id_comp _

private lemma skyscraper_comap_laxMonoidal_ε (u : C ⥤ D) [u.IsContinuous J K] [RepresentablyFlat u]
    (hu : CoverPreserving J K u) (Φ : GrothendieckTopology.Point.{u} K)
    [InitiallySmall.{u} (u ⋙ Φ.fiber).Elements] :
    let := instLaxMonoidalSheafPushforwardContinuous J K Λ u
    let : (Φ.skyscraperSheafFunctor (A := ModuleCat.{u} Λ)).LaxMonoidal :=
      (Φ.skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
    let : ((Φ.comap u hu).skyscraperSheafFunctor (A := ModuleCat.{u} Λ)).LaxMonoidal :=
      ((Φ.comap u hu).skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
    Functor.LaxMonoidal.ε
        (Φ.skyscraperSheafFunctor (A := ModuleCat.{u} Λ) ⋙
          u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K) =
      Functor.LaxMonoidal.ε ((Φ.comap u hu).skyscraperSheafFunctor (A := ModuleCat.{u} Λ)) := by
  let _instPush := instLaxMonoidalSheafPushforwardContinuous J K Λ u
  let _instSky : (Φ.skyscraperSheafFunctor (A := ModuleCat.{u} Λ)).LaxMonoidal :=
    (Φ.skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
  let _instSkyC : ((Φ.comap u hu).skyscraperSheafFunctor (A := ModuleCat.{u} Λ)).LaxMonoidal :=
    ((Φ.comap u hu).skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
  apply (cancel_epi (Functor.OplaxMonoidal.η (presheafToSheaf J (ModuleCat.{u} Λ)))).mp
  apply ((sheafificationAdjunction J (ModuleCat.{u} Λ)).homEquiv _ _).injective
  apply NatTrans.ext
  funext X
  rcases X with ⟨X⟩
  apply Limits.Pi.hom_ext
  intro x
  let x' : (Φ.comap u hu).fiber.obj X := x
  let xΦ : Φ.fiber.obj (u.obj X) := x
  have hL : (toSheafify J (𝟙_ (Cᵒᵖ ⥤ ModuleCat.{u} Λ))).app (op X) ≫
      (Functor.OplaxMonoidal.η (presheafToSheaf J (ModuleCat.{u} Λ))).hom.app (op X) ≫
      (Functor.LaxMonoidal.ε (Φ.skyscraperSheafFunctor (A := ModuleCat.{u} Λ) ⋙
        u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K)).hom.app (op X) ≫
      Pi.π (fun _ : Φ.fiber.obj (u.obj X) ↦ 𝟙_ (ModuleCat.{u} Λ)) xΦ =
        𝟙 (𝟙_ (ModuleCat.{u} Λ)) := by
    have hε := laxMonoidal_sheafPushforward_toSheafify_ε J K Λ u X
    have hskyΦ : (Functor.LaxMonoidal.ε
        (Φ.skyscraperSheafFunctor (A := ModuleCat.{u} Λ))).hom.app (op (u.obj X)) ≫
        Pi.π (fun _ : Φ.fiber.obj (u.obj X) ↦ 𝟙_ (ModuleCat.{u} Λ)) xΦ =
        Φ.toPresheafFiber (u.obj X) xΦ (𝟙_ (Sheaf K (ModuleCat.{u} Λ))).obj ≫
          Functor.OplaxMonoidal.η (Φ.sheafFiber (A := ModuleCat.{u} Λ)) :=
      skyscraper_homEquiv_app_π Λ Φ (𝟙_ (Sheaf K (ModuleCat.{u} Λ)))
        (𝟙_ (ModuleCat.{u} Λ)) (Functor.OplaxMonoidal.η (Φ.sheafFiber (A := ModuleCat.{u} Λ)))
        (u.obj X) xΦ
    let ηΦ : Φ.presheafFiber.obj (𝟙_ (Sheaf K (ModuleCat.{u} Λ))).obj ⟶ 𝟙_ (ModuleCat.{u} Λ) :=
      Functor.OplaxMonoidal.η (Φ.sheafFiber (A := ModuleCat.{u} Λ))
    let τK : 𝟙_ (Dᵒᵖ ⥤ ModuleCat.{u} Λ) ⟶ (𝟙_ (Sheaf K (ModuleCat.{u} Λ))).obj :=
      toSheafify K (𝟙_ (Dᵒᵖ ⥤ ModuleCat.{u} Λ)) ≫
        (Functor.OplaxMonoidal.η (presheafToSheaf K (ModuleCat.{u} Λ))).hom
    have hmon : (Φ.presheafFiber (A := ModuleCat.{u} Λ)).map τK ≫ ηΦ =
        Functor.OplaxMonoidal.η (Φ.presheafFiber (A := ModuleCat.{u} Λ)) := by
      have hunit := NatTrans.IsMonoidal.unit
        (τ := (Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).inv)
      have hcomp : ((Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).inv.app (𝟙_ _)) ≫
          Functor.OplaxMonoidal.η
            (presheafToSheaf K (ModuleCat.{u} Λ) ⋙ Φ.sheafFiber (A := ModuleCat.{u} Λ)) =
          Functor.OplaxMonoidal.η (Φ.presheafFiber (A := ModuleCat.{u} Λ)) := by
        rw [← cancel_epi (Functor.LaxMonoidal.ε (Φ.presheafFiber (A := ModuleCat.{u} Λ))),
          Functor.Monoidal.ε_η, ← Category.assoc, hunit, Functor.Monoidal.ε_η]
      exact ((congrArg (· ≫ ηΦ) (CategoryTheory.Functor.map_comp _ _ _)).trans
        (Category.assoc _ _ _)).trans hcomp
    have hstep1 : (toSheafify J (𝟙_ (Cᵒᵖ ⥤ ModuleCat.{u} Λ))).app (op X) ≫
          (Functor.OplaxMonoidal.η (presheafToSheaf J (ModuleCat.{u} Λ))).hom.app (op X) ≫
          (Functor.LaxMonoidal.ε (Φ.skyscraperSheafFunctor (A := ModuleCat.{u} Λ) ⋙
            u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K)).hom.app (op X) ≫
          Pi.π (fun _ : Φ.fiber.obj (u.obj X) ↦ 𝟙_ (ModuleCat.{u} Λ)) xΦ =
        ((toSheafify J (𝟙_ (Cᵒᵖ ⥤ ModuleCat.{u} Λ))).app (op X) ≫
            (Functor.OplaxMonoidal.η (presheafToSheaf J (ModuleCat.{u} Λ))).hom.app (op X) ≫
            (Functor.LaxMonoidal.ε (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K)).hom.app
              (op X)) ≫
          ((Functor.LaxMonoidal.ε (Φ.skyscraperSheafFunctor (A := ModuleCat.{u} Λ))).hom.app
            (op (u.obj X)) ≫ Pi.π (fun _ : Φ.fiber.obj (u.obj X) ↦ 𝟙_ (ModuleCat.{u} Λ)) xΦ) := by
      simp only [Functor.LaxMonoidal.comp_ε, Category.assoc]; rfl
    have hstep3 : τK.app (op (u.obj X)) ≫
          (Φ.toPresheafFiber (u.obj X) xΦ (𝟙_ (Sheaf K (ModuleCat.{u} Λ))).obj ≫ ηΦ) =
        (Φ.toPresheafFiber (u.obj X) xΦ (𝟙_ (Dᵒᵖ ⥤ ModuleCat.{u} Λ)) ≫
          (Φ.presheafFiber (A := ModuleCat.{u} Λ)).map τK) ≫ ηΦ := by
      rw [← Category.assoc, ← Φ.toPresheafFiber_naturality τK (u.obj X) xΦ]
    exact hstep1.trans ((congrArg₂ (· ≫ ·) hε hskyΦ).trans (hstep3.trans (by
      rw [Category.assoc, hmon, Φ.toPresheafFiber_η (u.obj X) xΦ])))
  have hR : (toSheafify J (𝟙_ (Cᵒᵖ ⥤ ModuleCat.{u} Λ))).app (op X) ≫
      (Functor.OplaxMonoidal.η (presheafToSheaf J (ModuleCat.{u} Λ))).hom.app (op X) ≫
      (Functor.LaxMonoidal.ε
        ((Φ.comap u hu).skyscraperSheafFunctor (A := ModuleCat.{u} Λ))).hom.app
        (op X) ≫ Pi.π (fun _ : (Φ.comap u hu).fiber.obj X ↦ 𝟙_ (ModuleCat.{u} Λ)) x' =
      𝟙 (𝟙_ (ModuleCat.{u} Λ)) := by
    have hskyC : (Functor.LaxMonoidal.ε
        ((Φ.comap u hu).skyscraperSheafFunctor (A := ModuleCat.{u} Λ))).hom.app (op X) ≫
        Pi.π (fun _ : (Φ.comap u hu).fiber.obj X ↦ 𝟙_ (ModuleCat.{u} Λ)) x' =
        (Φ.comap u hu).toPresheafFiber X x' (𝟙_ (Sheaf J (ModuleCat.{u} Λ))).obj ≫
          Functor.OplaxMonoidal.η ((Φ.comap u hu).sheafFiber (A := ModuleCat.{u} Λ)) :=
      skyscraper_homEquiv_app_π Λ (Φ.comap u hu) (𝟙_ (Sheaf J (ModuleCat.{u} Λ)))
        (𝟙_ (ModuleCat.{u} Λ))
        (Functor.OplaxMonoidal.η ((Φ.comap u hu).sheafFiber (A := ModuleCat.{u} Λ))) X x'
    let ηC : (Φ.comap u hu).presheafFiber.obj (𝟙_ (Sheaf J (ModuleCat.{u} Λ))).obj ⟶
        𝟙_ (ModuleCat.{u} Λ) :=
      Functor.OplaxMonoidal.η ((Φ.comap u hu).sheafFiber (A := ModuleCat.{u} Λ))
    let τJ : 𝟙_ (Cᵒᵖ ⥤ ModuleCat.{u} Λ) ⟶ (𝟙_ (Sheaf J (ModuleCat.{u} Λ))).obj :=
      toSheafify J (𝟙_ (Cᵒᵖ ⥤ ModuleCat.{u} Λ)) ≫
        (Functor.OplaxMonoidal.η (presheafToSheaf J (ModuleCat.{u} Λ))).hom
    have hmon : ((Φ.comap u hu).presheafFiber (A := ModuleCat.{u} Λ)).map τJ ≫ ηC =
        Functor.OplaxMonoidal.η ((Φ.comap u hu).presheafFiber (A := ModuleCat.{u} Λ)) := by
      have hunit := NatTrans.IsMonoidal.unit
        (τ := ((Φ.comap u hu).presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).inv)
      have hcomp : (((Φ.comap u hu).presheafToSheafCompSheafFiberIso
            (ModuleCat.{u} Λ)).inv.app (𝟙_ _)) ≫
          Functor.OplaxMonoidal.η
            (presheafToSheaf J (ModuleCat.{u} Λ) ⋙
              (Φ.comap u hu).sheafFiber (A := ModuleCat.{u} Λ)) =
          Functor.OplaxMonoidal.η ((Φ.comap u hu).presheafFiber (A := ModuleCat.{u} Λ)) := by
        rw [← cancel_epi (Functor.LaxMonoidal.ε
            ((Φ.comap u hu).presheafFiber (A := ModuleCat.{u} Λ))),
          Functor.Monoidal.ε_η, ← Category.assoc, hunit, Functor.Monoidal.ε_η]
      exact ((congrArg (· ≫ ηC) (CategoryTheory.Functor.map_comp _ _ _)).trans
        (Category.assoc _ _ _)).trans hcomp
    have hstep1 : (toSheafify J (𝟙_ (Cᵒᵖ ⥤ ModuleCat.{u} Λ))).app (op X) ≫
          (Functor.OplaxMonoidal.η (presheafToSheaf J (ModuleCat.{u} Λ))).hom.app (op X) ≫
          (Functor.LaxMonoidal.ε
            ((Φ.comap u hu).skyscraperSheafFunctor (A := ModuleCat.{u} Λ))).hom.app (op X) ≫
          Pi.π (fun _ : (Φ.comap u hu).fiber.obj X ↦ 𝟙_ (ModuleCat.{u} Λ)) x' =
        τJ.app (op X) ≫ ((Φ.comap u hu).toPresheafFiber X x' (𝟙_ (Sheaf J (ModuleCat.{u} Λ))).obj ≫
          ηC) := by
      rw [← Category.assoc, hskyC]; rfl
    have hstep2 : τJ.app (op X) ≫
          ((Φ.comap u hu).toPresheafFiber X x' (𝟙_ (Sheaf J (ModuleCat.{u} Λ))).obj ≫ ηC) =
        ((Φ.comap u hu).toPresheafFiber X x' (𝟙_ (Cᵒᵖ ⥤ ModuleCat.{u} Λ)) ≫
          ((Φ.comap u hu).presheafFiber (A := ModuleCat.{u} Λ)).map τJ) ≫ ηC := by
      rw [← Category.assoc, ← (Φ.comap u hu).toPresheafFiber_naturality τJ X x']
    exact hstep1.trans (hstep2.trans (by
      rw [Category.assoc, hmon, (Φ.comap u hu).toPresheafFiber_η X x']))
  calc ((sheafificationAdjunction J (ModuleCat.{u} Λ)).homEquiv _ _
          (Functor.OplaxMonoidal.η (presheafToSheaf J (ModuleCat.{u} Λ)) ≫
            Functor.LaxMonoidal.ε (Φ.skyscraperSheafFunctor (A := ModuleCat.{u} Λ) ⋙
              u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K))).app (op X) ≫
          Pi.π (fun _ : Φ.fiber.obj (u.obj X) ↦ 𝟙_ (ModuleCat.{u} Λ)) xΦ
      = (toSheafify J (𝟙_ (Cᵒᵖ ⥤ ModuleCat.{u} Λ))).app (op X) ≫
          (Functor.OplaxMonoidal.η (presheafToSheaf J (ModuleCat.{u} Λ))).hom.app (op X) ≫
          (Functor.LaxMonoidal.ε (Φ.skyscraperSheafFunctor (A := ModuleCat.{u} Λ) ⋙
            u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K)).hom.app (op X) ≫
          Pi.π (fun _ : Φ.fiber.obj (u.obj X) ↦ 𝟙_ (ModuleCat.{u} Λ)) xΦ := by
        simp only [Adjunction.homEquiv_unit]; rfl
    _ = 𝟙 (𝟙_ (ModuleCat.{u} Λ)) := hL
    _ = (toSheafify J (𝟙_ (Cᵒᵖ ⥤ ModuleCat.{u} Λ))).app (op X) ≫
          (Functor.OplaxMonoidal.η (presheafToSheaf J (ModuleCat.{u} Λ))).hom.app (op X) ≫
          (Functor.LaxMonoidal.ε
            ((Φ.comap u hu).skyscraperSheafFunctor (A := ModuleCat.{u} Λ))).hom.app (op X) ≫
          Pi.π (fun _ : (Φ.comap u hu).fiber.obj X ↦ 𝟙_ (ModuleCat.{u} Λ)) x' := hR.symm
    _ = ((sheafificationAdjunction J (ModuleCat.{u} Λ)).homEquiv _ _
          (Functor.OplaxMonoidal.η (presheafToSheaf J (ModuleCat.{u} Λ)) ≫
            Functor.LaxMonoidal.ε
              ((Φ.comap u hu).skyscraperSheafFunctor (A := ModuleCat.{u} Λ)))).app (op X) ≫
          Pi.π (fun _ : (Φ.comap u hu).fiber.obj X ↦ 𝟙_ (ModuleCat.{u} Λ)) x' := by
        simp only [Adjunction.homEquiv_unit]; rfl

private lemma skyscraper_laxMonoidal_μ_app_π {C' : Type*} [Category.{u} C']
    {J' : GrothendieckTopology C'}
    [HasSheafify J' (ModuleCat.{u} Λ)] [(J'.W (A := ModuleCat.{u} Λ)).IsMonoidal]
    (Ψ : GrothendieckTopology.Point.{u} J') (N₁ N₂ : ModuleCat.{u} Λ)
    (Y : C') (y : Ψ.fiber.obj Y) :
    let : (Ψ.skyscraperSheafFunctor (A := ModuleCat.{u} Λ)).LaxMonoidal :=
      (Ψ.skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
    (toSheafify J' ((Ψ.skyscraperSheafFunctor.obj N₁).obj ⊗
        (Ψ.skyscraperSheafFunctor.obj N₂).obj)).app (op Y) ≫
      ((Functor.OplaxMonoidal.δ (presheafToSheaf J' (ModuleCat.{u} Λ))
          (Ψ.skyscraperSheafFunctor.obj N₁).obj (Ψ.skyscraperSheafFunctor.obj N₂).obj ≫
        ((sheafificationAdjunction J' (ModuleCat.{u} Λ)).counit.app
          (Ψ.skyscraperSheafFunctor.obj N₁) ⊗ₘ
          (sheafificationAdjunction J' (ModuleCat.{u} Λ)).counit.app
            (Ψ.skyscraperSheafFunctor.obj N₂))).hom.app (op Y)) ≫
      (Functor.LaxMonoidal.μ (Ψ.skyscraperSheafFunctor (A := ModuleCat.{u} Λ)) N₁ N₂).hom.app
        (op Y) ≫ Pi.π (fun _ : Ψ.fiber.obj Y ↦ N₁ ⊗ N₂) y =
      (Pi.π (fun _ : Ψ.fiber.obj Y ↦ N₁) y ⊗ₘ Pi.π (fun _ : Ψ.fiber.obj Y ↦ N₂) y) := by
  let _ : (Ψ.skyscraperSheafFunctor (A := ModuleCat.{u} Λ)).LaxMonoidal :=
    (Ψ.skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
  let τJ : (Ψ.skyscraperSheafFunctor.obj N₁).obj ⊗ (Ψ.skyscraperSheafFunctor.obj N₂).obj ⟶
      (Ψ.skyscraperSheafFunctor.obj N₁ ⊗ Ψ.skyscraperSheafFunctor.obj N₂).obj :=
    toSheafify J' ((Ψ.skyscraperSheafFunctor.obj N₁).obj ⊗
        (Ψ.skyscraperSheafFunctor.obj N₂).obj) ≫
      (Functor.OplaxMonoidal.δ (presheafToSheaf J' (ModuleCat.{u} Λ)) _ _ ≫
        ((sheafificationAdjunction J' (ModuleCat.{u} Λ)).counit.app
          (Ψ.skyscraperSheafFunctor.obj N₁) ⊗ₘ
          (sheafificationAdjunction J' (ModuleCat.{u} Λ)).counit.app
            (Ψ.skyscraperSheafFunctor.obj N₂))).hom
  let δΨ : (Ψ.presheafFiber (A := ModuleCat.{u} Λ)).obj
        (Ψ.skyscraperSheafFunctor.obj N₁ ⊗ Ψ.skyscraperSheafFunctor.obj N₂).obj ⟶
      (Ψ.presheafFiber (A := ModuleCat.{u} Λ)).obj (Ψ.skyscraperSheafFunctor.obj N₁).obj ⊗
        (Ψ.presheafFiber (A := ModuleCat.{u} Λ)).obj (Ψ.skyscraperSheafFunctor.obj N₂).obj :=
    Functor.OplaxMonoidal.δ (Ψ.sheafFiber (A := ModuleCat.{u} Λ))
      (Ψ.skyscraperSheafFunctor.obj N₁) (Ψ.skyscraperSheafFunctor.obj N₂)
  let cN : (Ψ.presheafFiber (A := ModuleCat.{u} Λ)).obj (Ψ.skyscraperSheafFunctor.obj N₁).obj ⊗
        (Ψ.presheafFiber (A := ModuleCat.{u} Λ)).obj (Ψ.skyscraperSheafFunctor.obj N₂).obj ⟶
      N₁ ⊗ N₂ :=
    ((Ψ.skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)).counit.app N₁ ⊗ₘ
      (Ψ.skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)).counit.app N₂)
  have hsky' : (Functor.LaxMonoidal.μ (Ψ.skyscraperSheafFunctor (A := ModuleCat.{u} Λ))
        N₁ N₂).hom.app (op Y) ≫ Pi.π (fun _ : Ψ.fiber.obj Y ↦ N₁ ⊗ N₂) y =
      Ψ.toPresheafFiber Y y (Ψ.skyscraperSheafFunctor.obj N₁ ⊗
        Ψ.skyscraperSheafFunctor.obj N₂).obj ≫ δΨ ≫ cN :=
    skyscraper_homEquiv_app_π Λ Ψ
      (Ψ.skyscraperSheafFunctor.obj N₁ ⊗ Ψ.skyscraperSheafFunctor.obj N₂) (N₁ ⊗ N₂)
      (Functor.OplaxMonoidal.δ (Ψ.sheafFiber (A := ModuleCat.{u} Λ)) _ _ ≫
        ((Ψ.skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)).counit.app N₁ ⊗ₘ
          (Ψ.skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)).counit.app N₂)) Y y
  have hδ : (Ψ.presheafFiber (A := ModuleCat.{u} Λ)).map τJ ≫ δΨ =
      Functor.OplaxMonoidal.δ (Ψ.presheafFiber (A := ModuleCat.{u} Λ)) _ _ := by
    let iso := Ψ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)
    have ht := NatTrans.IsMonoidal.tensor (τ := iso.inv)
      (Ψ.skyscraperSheafFunctor.obj N₁).obj (Ψ.skyscraperSheafFunctor.obj N₂).obj
    have hinv : iso.inv.app ((Ψ.skyscraperSheafFunctor.obj N₁).obj ⊗
          (Ψ.skyscraperSheafFunctor.obj N₂).obj) ≫
        Functor.OplaxMonoidal.δ
          (presheafToSheaf J' (ModuleCat.{u} Λ) ⋙ Ψ.sheafFiber (A := ModuleCat.{u} Λ))
          (Ψ.skyscraperSheafFunctor.obj N₁).obj (Ψ.skyscraperSheafFunctor.obj N₂).obj =
        Functor.OplaxMonoidal.δ (Ψ.presheafFiber (A := ModuleCat.{u} Λ))
          (Ψ.skyscraperSheafFunctor.obj N₁).obj (Ψ.skyscraperSheafFunctor.obj N₂).obj ≫
          (iso.inv.app (Ψ.skyscraperSheafFunctor.obj N₁).obj ⊗ₘ
            iso.inv.app (Ψ.skyscraperSheafFunctor.obj N₂).obj) := by
      rw [← cancel_epi (Functor.LaxMonoidal.μ (Ψ.presheafFiber (A := ModuleCat.{u} Λ)) _ _),
        ← Category.assoc, ht, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id,
        ← Category.assoc, Functor.Monoidal.μ_δ, Category.id_comp]
    have htri : ∀ (S : Sheaf J' (ModuleCat.{u} Λ)),
        iso.inv.app S.obj ≫ (Ψ.sheafFiber (A := ModuleCat.{u} Λ)).map
          ((sheafificationAdjunction J' (ModuleCat.{u} Λ)).counit.app S) = 𝟙 _ := fun S ↦ by
      change (Ψ.presheafFiber (A := ModuleCat.{u} Λ)).map (toSheafify J' S.obj) ≫
        (Ψ.presheafFiber (A := ModuleCat.{u} Λ)).map
          ((sheafificationAdjunction J' (ModuleCat.{u} Λ)).counit.app S).hom = _
      rw [← CategoryTheory.Functor.map_comp]
      have htS := (sheafificationAdjunction J' (ModuleCat.{u} Λ)).right_triangle_components S
      exact (congrArg (Ψ.presheafFiber (A := ModuleCat.{u} Λ)).map htS).trans
        (CategoryTheory.Functor.map_id _ _)
    have hnat := Functor.OplaxMonoidal.δ_natural (Ψ.sheafFiber (A := ModuleCat.{u} Λ))
      ((sheafificationAdjunction J' (ModuleCat.{u} Λ)).counit.app (Ψ.skyscraperSheafFunctor.obj N₁))
      ((sheafificationAdjunction J' (ModuleCat.{u} Λ)).counit.app (Ψ.skyscraperSheafFunctor.obj N₂))
    have h1 : (Ψ.presheafFiber (A := ModuleCat.{u} Λ)).map τJ ≫ δΨ =
        iso.inv.app _ ≫
          (Ψ.sheafFiber (A := ModuleCat.{u} Λ)).map
            (Functor.OplaxMonoidal.δ (presheafToSheaf J' (ModuleCat.{u} Λ)) _ _) ≫
          (Ψ.sheafFiber (A := ModuleCat.{u} Λ)).map
            ((sheafificationAdjunction J' (ModuleCat.{u} Λ)).counit.app
                (Ψ.skyscraperSheafFunctor.obj N₁) ⊗ₘ
              (sheafificationAdjunction J' (ModuleCat.{u} Λ)).counit.app
                (Ψ.skyscraperSheafFunctor.obj N₂)) ≫
          Functor.OplaxMonoidal.δ (Ψ.sheafFiber (A := ModuleCat.{u} Λ)) _ _ := by
      have hm := CategoryTheory.Functor.map_comp (Ψ.presheafFiber (A := ModuleCat.{u} Λ))
        (toSheafify J' ((Ψ.skyscraperSheafFunctor.obj N₁).obj ⊗
          (Ψ.skyscraperSheafFunctor.obj N₂).obj))
        ((Functor.OplaxMonoidal.δ (presheafToSheaf J' (ModuleCat.{u} Λ)) _ _ ≫
          ((sheafificationAdjunction J' (ModuleCat.{u} Λ)).counit.app
              (Ψ.skyscraperSheafFunctor.obj N₁) ⊗ₘ
            (sheafificationAdjunction J' (ModuleCat.{u} Λ)).counit.app
              (Ψ.skyscraperSheafFunctor.obj N₂))).hom)
      have hm2 := CategoryTheory.Functor.map_comp (Ψ.sheafFiber (A := ModuleCat.{u} Λ))
        (Functor.OplaxMonoidal.δ (presheafToSheaf J' (ModuleCat.{u} Λ)) _ _)
        ((sheafificationAdjunction J' (ModuleCat.{u} Λ)).counit.app
            (Ψ.skyscraperSheafFunctor.obj N₁) ⊗ₘ
          (sheafificationAdjunction J' (ModuleCat.{u} Λ)).counit.app
            (Ψ.skyscraperSheafFunctor.obj N₂))
      refine (congrArg (· ≫ δΨ) (hm.trans (congrArg (_ ≫ ·) hm2))).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
    have h2 : iso.inv.app _ ≫
          (Ψ.sheafFiber (A := ModuleCat.{u} Λ)).map
            (Functor.OplaxMonoidal.δ (presheafToSheaf J' (ModuleCat.{u} Λ)) _ _) ≫
          (Ψ.sheafFiber (A := ModuleCat.{u} Λ)).map
            ((sheafificationAdjunction J' (ModuleCat.{u} Λ)).counit.app
                (Ψ.skyscraperSheafFunctor.obj N₁) ⊗ₘ
              (sheafificationAdjunction J' (ModuleCat.{u} Λ)).counit.app
                (Ψ.skyscraperSheafFunctor.obj N₂)) ≫
          Functor.OplaxMonoidal.δ (Ψ.sheafFiber (A := ModuleCat.{u} Λ)) _ _ =
        (iso.inv.app _ ≫
          Functor.OplaxMonoidal.δ
            (presheafToSheaf J' (ModuleCat.{u} Λ) ⋙ Ψ.sheafFiber (A := ModuleCat.{u} Λ)) _ _) ≫
          ((Ψ.sheafFiber (A := ModuleCat.{u} Λ)).map
              ((sheafificationAdjunction J' (ModuleCat.{u} Λ)).counit.app
                (Ψ.skyscraperSheafFunctor.obj N₁)) ⊗ₘ
            (Ψ.sheafFiber (A := ModuleCat.{u} Λ)).map
              ((sheafificationAdjunction J' (ModuleCat.{u} Λ)).counit.app
                (Ψ.skyscraperSheafFunctor.obj N₂))) := by
      rw [← hnat, ← Category.assoc, ← Category.assoc]; rfl
    have hinv' : iso.inv.app
          ((sheafToPresheaf J' (ModuleCat.{u} Λ)).obj (Ψ.skyscraperSheafFunctor.obj N₁) ⊗
            (sheafToPresheaf J' (ModuleCat.{u} Λ)).obj (Ψ.skyscraperSheafFunctor.obj N₂)) ≫
        Functor.OplaxMonoidal.δ
          (presheafToSheaf J' (ModuleCat.{u} Λ) ⋙ Ψ.sheafFiber (A := ModuleCat.{u} Λ))
          ((sheafToPresheaf J' (ModuleCat.{u} Λ)).obj (Ψ.skyscraperSheafFunctor.obj N₁))
          ((sheafToPresheaf J' (ModuleCat.{u} Λ)).obj (Ψ.skyscraperSheafFunctor.obj N₂)) =
        Functor.OplaxMonoidal.δ (Ψ.presheafFiber (A := ModuleCat.{u} Λ))
          (Ψ.skyscraperSheafFunctor.obj N₁).obj (Ψ.skyscraperSheafFunctor.obj N₂).obj ≫
          (iso.inv.app (Ψ.skyscraperSheafFunctor.obj N₁).obj ⊗ₘ
            iso.inv.app (Ψ.skyscraperSheafFunctor.obj N₂).obj) := hinv
    exact h1.trans (h2.trans (by
      rw [hinv', Category.assoc, tensorHom_comp_tensorHom, htri _, htri _]
      exact (congrArg (_ ≫ ·) (id_tensorHom_id _ _)).trans (Category.comp_id _)))
  have hε : ∀ (N : ModuleCat.{u} Λ),
      Ψ.toPresheafFiber Y y (Ψ.skyscraperSheafFunctor.obj N).obj ≫
        (Ψ.skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)).counit.app N = Pi.π _ y := fun N ↦ by
    have h1 := skyscraper_homEquiv_app_π Λ Ψ (Ψ.skyscraperSheafFunctor.obj N) N
      ((Ψ.skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)).counit.app N) Y y
    have h2 : (Ψ.skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)).homEquiv
        (Ψ.skyscraperSheafFunctor.obj N) N
        ((Ψ.skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)).counit.app N) = 𝟙 _ := by
      simp [Adjunction.homEquiv_unit]
    rw [h2] at h1
    exact (Category.id_comp _).symm.trans h1 |>.symm
  have hstep1 : (toSheafify J' ((Ψ.skyscraperSheafFunctor.obj N₁).obj ⊗
          (Ψ.skyscraperSheafFunctor.obj N₂).obj)).app (op Y) ≫
        ((Functor.OplaxMonoidal.δ (presheafToSheaf J' (ModuleCat.{u} Λ))
            (Ψ.skyscraperSheafFunctor.obj N₁).obj (Ψ.skyscraperSheafFunctor.obj N₂).obj ≫
          ((sheafificationAdjunction J' (ModuleCat.{u} Λ)).counit.app
            (Ψ.skyscraperSheafFunctor.obj N₁) ⊗ₘ
            (sheafificationAdjunction J' (ModuleCat.{u} Λ)).counit.app
              (Ψ.skyscraperSheafFunctor.obj N₂))).hom.app (op Y)) ≫
        (Functor.LaxMonoidal.μ (Ψ.skyscraperSheafFunctor (A := ModuleCat.{u} Λ)) N₁ N₂).hom.app
          (op Y) ≫ Pi.π (fun _ : Ψ.fiber.obj Y ↦ N₁ ⊗ N₂) y =
      (τJ.app (op Y) ≫ Ψ.toPresheafFiber Y y _) ≫ δΨ ≫ cN := by
    rw [← Category.assoc, hsky', Category.assoc]; rfl
  have hstep2 : (τJ.app (op Y) ≫ Ψ.toPresheafFiber Y y _) ≫ δΨ ≫ cN =
      Ψ.toPresheafFiber Y y _ ≫ ((Ψ.presheafFiber (A := ModuleCat.{u} Λ)).map τJ ≫ δΨ) ≫ cN := by
    rw [← Ψ.toPresheafFiber_naturality τJ Y y, Category.assoc, Category.assoc]
  have hstep3 : Ψ.toPresheafFiber Y y _ ≫
        ((Ψ.presheafFiber (A := ModuleCat.{u} Λ)).map τJ ≫ δΨ) ≫ cN =
      (Ψ.toPresheafFiber Y y (Ψ.skyscraperSheafFunctor.obj N₁).obj ⊗ₘ
        Ψ.toPresheafFiber Y y (Ψ.skyscraperSheafFunctor.obj N₂).obj) ≫
        ((Ψ.skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)).counit.app N₁ ⊗ₘ
          (Ψ.skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)).counit.app N₂) := by
    rw [hδ, ← Category.assoc, Ψ.toPresheafFiber_δ Y y]; rfl
  exact hstep1.trans (hstep2.trans (hstep3.trans
    ((tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (· ⊗ₘ ·) (hε N₁) (hε N₂)))))

private lemma skyscraper_comap_laxMonoidal_μ (u : C ⥤ D) [u.IsContinuous J K] [RepresentablyFlat u]
    (hu : CoverPreserving J K u) (Φ : GrothendieckTopology.Point.{u} K)
    [InitiallySmall.{u} (u ⋙ Φ.fiber).Elements] (M₁ M₂ : ModuleCat.{u} Λ) :
    let := instLaxMonoidalSheafPushforwardContinuous J K Λ u
    let : (Φ.skyscraperSheafFunctor (A := ModuleCat.{u} Λ)).LaxMonoidal :=
      (Φ.skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
    let : ((Φ.comap u hu).skyscraperSheafFunctor (A := ModuleCat.{u} Λ)).LaxMonoidal :=
      ((Φ.comap u hu).skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
    Functor.LaxMonoidal.μ
        (Φ.skyscraperSheafFunctor (A := ModuleCat.{u} Λ) ⋙
          u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K) M₁ M₂ =
      Functor.LaxMonoidal.μ
        ((Φ.comap u hu).skyscraperSheafFunctor (A := ModuleCat.{u} Λ)) M₁ M₂ := by
  let _instPush := instLaxMonoidalSheafPushforwardContinuous J K Λ u
  let _instSky : (Φ.skyscraperSheafFunctor (A := ModuleCat.{u} Λ)).LaxMonoidal :=
    (Φ.skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
  let _instSkyC : ((Φ.comap u hu).skyscraperSheafFunctor (A := ModuleCat.{u} Λ)).LaxMonoidal :=
    ((Φ.comap u hu).skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
  have : (sheafToPresheaf J (ModuleCat.{u} Λ)).Full :=
    (fullyFaithfulSheafToPresheaf J (ModuleCat.{u} Λ)).full
  have : (sheafToPresheaf J (ModuleCat.{u} Λ)).Faithful :=
    (fullyFaithfulSheafToPresheaf J (ModuleCat.{u} Λ)).faithful
  let S₁ := (Φ.skyscraperSheafFunctor (A := ModuleCat.{u} Λ)).obj M₁
  let S₂ := (Φ.skyscraperSheafFunctor (A := ModuleCat.{u} Λ)).obj M₂
  let uS₁ := (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K).obj S₁
  let uS₂ := (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K).obj S₂
  have hPre : ∀ f g : uS₁ ⊗ uS₂ ⟶ (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K).obj
      ((Φ.skyscraperSheafFunctor (A := ModuleCat.{u} Λ)).obj (M₁ ⊗ M₂)),
      ((Functor.OplaxMonoidal.δ (presheafToSheaf J (ModuleCat.{u} Λ)) uS₁.obj uS₂.obj ≫
        ((sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app uS₁ ⊗ₘ
          (sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app uS₂)) ≫ f =
      (Functor.OplaxMonoidal.δ (presheafToSheaf J (ModuleCat.{u} Λ)) uS₁.obj uS₂.obj ≫
        ((sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app uS₁ ⊗ₘ
          (sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app uS₂)) ≫ g) → f = g :=
    fun _ _ hfg ↦ (cancel_epi _).mp hfg
  apply hPre
  apply ((sheafificationAdjunction J (ModuleCat.{u} Λ)).homEquiv _ _).injective
  apply NatTrans.ext
  funext X
  rcases X with ⟨X⟩
  apply Limits.Pi.hom_ext
  intro x
  let x' : (Φ.comap u hu).fiber.obj X := x
  let xΦ : Φ.fiber.obj (u.obj X) := x
  have hR := skyscraper_laxMonoidal_μ_app_π Λ (Φ.comap u hu) M₁ M₂ X x'
  have hL := skyscraper_laxMonoidal_μ_app_π Λ Φ M₁ M₂ (u.obj X) xΦ
  have hmid : (toSheafify J (uS₁.obj ⊗ uS₂.obj)).app (op X) ≫
      ((Functor.OplaxMonoidal.δ (presheafToSheaf J (ModuleCat.{u} Λ)) uS₁.obj uS₂.obj ≫
        ((sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app uS₁ ⊗ₘ
          (sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app uS₂)) ≫
        Functor.LaxMonoidal.μ (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K) S₁ S₂).hom.app
          (op X) =
      (toSheafify K (S₁.obj ⊗ S₂.obj)).app (op (u.obj X)) ≫
        ((Functor.OplaxMonoidal.δ (presheafToSheaf K (ModuleCat.{u} Λ)) S₁.obj S₂.obj ≫
          ((sheafificationAdjunction K (ModuleCat.{u} Λ)).counit.app S₁ ⊗ₘ
            (sheafificationAdjunction K (ModuleCat.{u} Λ)).counit.app S₂))).hom.app
          (op (u.obj X)) := by
    let : (sheafToPresheaf K (ModuleCat.{u} Λ)).LaxMonoidal :=
      (sheafificationAdjunction K (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
    have htri := (sheafificationAdjunction J (ModuleCat.{u} Λ)).right_triangle_components
      ((u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K).obj (S₁ ⊗ S₂))
    have hnat := (sheafificationAdjunction J (ModuleCat.{u} Λ)).unit.naturality
      (((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (ModuleCat.{u} Λ)).obj u.op).map
        (Functor.LaxMonoidal.μ (sheafToPresheaf K (ModuleCat.{u} Λ)) S₁ S₂))
    have hcomp : toSheafify J (uS₁.obj ⊗ uS₂.obj) ≫
        ((Functor.OplaxMonoidal.δ (presheafToSheaf J (ModuleCat.{u} Λ)) uS₁.obj uS₂.obj ≫
          ((sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app uS₁ ⊗ₘ
            (sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app uS₂)) ≫
          Functor.LaxMonoidal.μ (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K) S₁ S₂).hom =
        ((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (ModuleCat.{u} Λ)).obj u.op).map
          (Functor.LaxMonoidal.μ (sheafToPresheaf K (ModuleCat.{u} Λ)) S₁ S₂) := by
      let β := ((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (ModuleCat.{u} Λ)).obj u.op).map
        (Functor.LaxMonoidal.μ (sheafToPresheaf K (ModuleCat.{u} Λ)) S₁ S₂)
      let c : (presheafToSheaf J (ModuleCat.{u} Λ)).obj
            (((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (ModuleCat.{u} Λ)).obj u.op).obj
              ((sheafToPresheaf K (ModuleCat.{u} Λ)).obj (S₁ ⊗ S₂))) ⟶
          (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K).obj (S₁ ⊗ S₂) :=
        (sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app
          ((u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K).obj (S₁ ⊗ S₂))
      have hμu : (Functor.OplaxMonoidal.δ (presheafToSheaf J (ModuleCat.{u} Λ)) uS₁.obj uS₂.obj ≫
            ((sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app uS₁ ⊗ₘ
              (sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app uS₂)) ≫
          Functor.LaxMonoidal.μ (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K) S₁ S₂ =
          (presheafToSheaf J (ModuleCat.{u} Λ)).map β ≫ c := by
        let i1 := (sheafPushforwardCompFactorIso J K Λ u).inv.app S₁
        let i2 := (sheafPushforwardCompFactorIso J K Λ u).inv.app S₂
        have hLHS : Functor.LaxMonoidal.μ
              (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K) S₁ S₂ =
            (i1 ⊗ₘ i2) ≫
              (Functor.LaxMonoidal.μ (presheafToSheaf J (ModuleCat.{u} Λ)) _ _ ≫
                (presheafToSheaf J (ModuleCat.{u} Λ)).map
                  (Functor.LaxMonoidal.μ
                    ((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (ModuleCat.{u} Λ)).obj u.op) _ _ ≫ β)) ≫ c :=
          by
          change (i1 ⊗ₘ i2) ≫
              (Functor.LaxMonoidal.μ (presheafToSheaf J (ModuleCat.{u} Λ)) _ _ ≫
                (presheafToSheaf J (ModuleCat.{u} Λ)).map
                  (Functor.LaxMonoidal.μ
                    ((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (ModuleCat.{u} Λ)).obj u.op) _ _) ≫
                (presheafToSheaf J (ModuleCat.{u} Λ)).map β) ≫ c = _
          rw [Category.assoc, ← CategoryTheory.Functor.map_comp]
          simp only [Category.assoc]
        have h1 : (Functor.OplaxMonoidal.δ (presheafToSheaf J (ModuleCat.{u} Λ)) uS₁.obj uS₂.obj ≫
              ((sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app uS₁ ⊗ₘ
                (sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app uS₂)) ≫
            Functor.LaxMonoidal.μ (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K) S₁ S₂ =
            Functor.OplaxMonoidal.δ (presheafToSheaf J (ModuleCat.{u} Λ))
              (((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (ModuleCat.{u} Λ)).obj u.op).obj
                ((sheafToPresheaf K (ModuleCat.{u} Λ)).obj S₁))
              (((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (ModuleCat.{u} Λ)).obj u.op).obj
                ((sheafToPresheaf K (ModuleCat.{u} Λ)).obj S₂)) ≫
              (Functor.LaxMonoidal.μ (presheafToSheaf J (ModuleCat.{u} Λ)) _ _ ≫
                (presheafToSheaf J (ModuleCat.{u} Λ)).map
                  (Functor.LaxMonoidal.μ
                    ((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (ModuleCat.{u} Λ)).obj u.op) _ _ ≫ β)) ≫ c :=
          by
          have hid1 : (sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app uS₁ ≫ i1 =
              𝟙 ((presheafToSheaf J (ModuleCat.{u} Λ)).obj
                (((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (ModuleCat.{u} Λ)).obj u.op).obj
                  ((sheafToPresheaf K (ModuleCat.{u} Λ)).obj S₁))) :=
            IsIso.hom_inv_id _
          have hid2 : (sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app uS₂ ≫ i2 =
              𝟙 ((presheafToSheaf J (ModuleCat.{u} Λ)).obj
                (((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (ModuleCat.{u} Λ)).obj u.op).obj
                  ((sheafToPresheaf K (ModuleCat.{u} Λ)).obj S₂))) :=
            IsIso.hom_inv_id _
          rw [hLHS, Category.assoc,
            ← Category.assoc ((sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app uS₁ ⊗ₘ _),
            tensorHom_comp_tensorHom, hid1, hid2]
          exact congrArg (_ ≫ ·) ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans
            (Category.id_comp _))
        refine h1.trans ?_
        rw [← Category.assoc, ← Category.assoc, Functor.Monoidal.δ_μ, Category.id_comp]
        change (presheafToSheaf J (ModuleCat.{u} Λ)).map (𝟙 _ ≫ β) ≫ c = _
        rw [Category.id_comp]
      rw [hμu]
      change (sheafificationAdjunction J (ModuleCat.{u} Λ)).unit.app _ ≫
        (sheafToPresheaf J (ModuleCat.{u} Λ)).map ((presheafToSheaf J (ModuleCat.{u} Λ)).map β) ≫
        (sheafToPresheaf J (ModuleCat.{u} Λ)).map
          ((sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app
            ((u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K).obj (S₁ ⊗ S₂))) = β
      dsimp only [Functor.comp_map, Functor.id_map] at hnat
      rw [← Category.assoc, ← hnat, Category.assoc]
      exact (congrArg (β ≫ ·) htri).trans (Category.comp_id β)
    exact congrArg (fun τ ↦ τ.app (op X)) hcomp
  have hL' : ((sheafificationAdjunction J (ModuleCat.{u} Λ)).homEquiv _ _
          ((Functor.OplaxMonoidal.δ (presheafToSheaf J (ModuleCat.{u} Λ)) uS₁.obj uS₂.obj ≫
            ((sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app uS₁ ⊗ₘ
              (sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app uS₂)) ≫
            Functor.LaxMonoidal.μ (Φ.skyscraperSheafFunctor (A := ModuleCat.{u} Λ) ⋙
              u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K) M₁ M₂)).app (op X) ≫
          Pi.π (fun _ : Φ.fiber.obj (u.obj X) ↦ M₁ ⊗ M₂) xΦ =
      (Pi.π (fun _ : (Φ.comap u hu).fiber.obj X ↦ M₁) x' ⊗ₘ
        Pi.π (fun _ : (Φ.comap u hu).fiber.obj X ↦ M₂) x') := by
    have h1 : ((sheafificationAdjunction J (ModuleCat.{u} Λ)).homEquiv _ _
            ((Functor.OplaxMonoidal.δ (presheafToSheaf J (ModuleCat.{u} Λ)) uS₁.obj uS₂.obj ≫
              ((sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app uS₁ ⊗ₘ
                (sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app uS₂)) ≫
              Functor.LaxMonoidal.μ (Φ.skyscraperSheafFunctor (A := ModuleCat.{u} Λ) ⋙
                u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K) M₁ M₂)).app (op X) ≫
            Pi.π (fun _ : Φ.fiber.obj (u.obj X) ↦ M₁ ⊗ M₂) xΦ =
        ((toSheafify J (uS₁.obj ⊗ uS₂.obj)).app (op X) ≫
          ((Functor.OplaxMonoidal.δ (presheafToSheaf J (ModuleCat.{u} Λ)) uS₁.obj uS₂.obj ≫
            ((sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app uS₁ ⊗ₘ
              (sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app uS₂)) ≫
            Functor.LaxMonoidal.μ (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K) S₁
              S₂).hom.app (op X)) ≫
          ((Functor.LaxMonoidal.μ (Φ.skyscraperSheafFunctor (A := ModuleCat.{u} Λ)) M₁ M₂).hom.app
            (op (u.obj X)) ≫ Pi.π (fun _ : Φ.fiber.obj (u.obj X) ↦ M₁ ⊗ M₂) xΦ) := by
      simp only [Adjunction.homEquiv_unit, Functor.LaxMonoidal.comp_μ, Category.assoc]; rfl
    have h2 : ((toSheafify J (uS₁.obj ⊗ uS₂.obj)).app (op X) ≫
          ((Functor.OplaxMonoidal.δ (presheafToSheaf J (ModuleCat.{u} Λ)) uS₁.obj uS₂.obj ≫
            ((sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app uS₁ ⊗ₘ
              (sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app uS₂)) ≫
            Functor.LaxMonoidal.μ (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K) S₁
              S₂).hom.app (op X)) ≫
          ((Functor.LaxMonoidal.μ (Φ.skyscraperSheafFunctor (A := ModuleCat.{u} Λ)) M₁ M₂).hom.app
            (op (u.obj X)) ≫ Pi.π (fun _ : Φ.fiber.obj (u.obj X) ↦ M₁ ⊗ M₂) xΦ) =
        ((toSheafify K (S₁.obj ⊗ S₂.obj)).app (op (u.obj X)) ≫
          ((Functor.OplaxMonoidal.δ (presheafToSheaf K (ModuleCat.{u} Λ)) S₁.obj S₂.obj ≫
            ((sheafificationAdjunction K (ModuleCat.{u} Λ)).counit.app S₁ ⊗ₘ
              (sheafificationAdjunction K (ModuleCat.{u} Λ)).counit.app S₂))).hom.app
            (op (u.obj X))) ≫
          ((Functor.LaxMonoidal.μ (Φ.skyscraperSheafFunctor (A := ModuleCat.{u} Λ)) M₁ M₂).hom.app
            (op (u.obj X)) ≫ Pi.π (fun _ : Φ.fiber.obj (u.obj X) ↦ M₁ ⊗ M₂) xΦ) :=
      congrArg (· ≫ _) hmid
    exact h1.trans (h2.trans ((Category.assoc _ _ _).trans hL))
  have hR' : ((sheafificationAdjunction J (ModuleCat.{u} Λ)).homEquiv _ _
          ((Functor.OplaxMonoidal.δ (presheafToSheaf J (ModuleCat.{u} Λ)) uS₁.obj uS₂.obj ≫
            ((sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app uS₁ ⊗ₘ
              (sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app uS₂)) ≫
            Functor.LaxMonoidal.μ
              ((Φ.comap u hu).skyscraperSheafFunctor (A := ModuleCat.{u} Λ)) M₁ M₂)).app (op X) ≫
          Pi.π (fun _ : (Φ.comap u hu).fiber.obj X ↦ M₁ ⊗ M₂) x' =
      (Pi.π (fun _ : (Φ.comap u hu).fiber.obj X ↦ M₁) x' ⊗ₘ
        Pi.π (fun _ : (Φ.comap u hu).fiber.obj X ↦ M₂) x') := by
    have h1 : ((sheafificationAdjunction J (ModuleCat.{u} Λ)).homEquiv _ _
            ((Functor.OplaxMonoidal.δ (presheafToSheaf J (ModuleCat.{u} Λ)) uS₁.obj uS₂.obj ≫
              ((sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app uS₁ ⊗ₘ
                (sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app uS₂)) ≫
              Functor.LaxMonoidal.μ
                ((Φ.comap u hu).skyscraperSheafFunctor (A := ModuleCat.{u} Λ)) M₁ M₂)).app (op X) ≫
            Pi.π (fun _ : (Φ.comap u hu).fiber.obj X ↦ M₁ ⊗ M₂) x' =
        (toSheafify J (((Φ.comap u hu).skyscraperSheafFunctor.obj M₁).obj ⊗
            ((Φ.comap u hu).skyscraperSheafFunctor.obj M₂).obj)).app (op X) ≫
          ((Functor.OplaxMonoidal.δ (presheafToSheaf J (ModuleCat.{u} Λ))
              ((Φ.comap u hu).skyscraperSheafFunctor.obj M₁).obj
              ((Φ.comap u hu).skyscraperSheafFunctor.obj M₂).obj ≫
            ((sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app
                ((Φ.comap u hu).skyscraperSheafFunctor.obj M₁) ⊗ₘ
              (sheafificationAdjunction J (ModuleCat.{u} Λ)).counit.app
                ((Φ.comap u hu).skyscraperSheafFunctor.obj M₂))).hom.app (op X)) ≫
          (Functor.LaxMonoidal.μ
            ((Φ.comap u hu).skyscraperSheafFunctor (A := ModuleCat.{u} Λ)) M₁ M₂).hom.app (op X) ≫
            Pi.π (fun _ : (Φ.comap u hu).fiber.obj X ↦ M₁ ⊗ M₂) x' := by
      simp only [Adjunction.homEquiv_unit]; rfl
    exact h1.trans hR
  exact hL'.trans hR'.symm

/-- **Strong Monoidality of Site Pullback** (`\label{thm:sct-spm-monoidal}`):
given a representably flat, cover-preserving continuous functor `u : C ⥤ D` whose pushforward has a
left adjoint `u^*`, if a family of points `Φ_i` of `(D, K)` jointly reflects isomorphisms on
`Sheaf K (ModuleCat.{u} Λ)` and satisfies `InitiallySmall (u ⋙ Φ_i.fiber).Elements`, then
`u.sheafPullback (ModuleCat.{u} Λ) J K` is a strong monoidal functor. -/
@[instance_reducible]
def monoidalSheafPullbackOfPoints (u : C ⥤ D) [u.IsContinuous J K] [RepresentablyFlat u]
    (hu : CoverPreserving J K u)
    [(u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K).IsRightAdjoint]
    {ι : Type*} (Φ : ι → GrothendieckTopology.Point.{u} K)
    [∀ i, InitiallySmall.{u} (u ⋙ (Φ i).fiber).Elements]
    (hCons : ∀ {F₁ F₂ : Sheaf K (ModuleCat.{u} Λ)} (f : F₁ ⟶ F₂),
      (∀ i, IsIso (((Φ i).sheafFiber (A := ModuleCat.{u} Λ)).map f)) → IsIso f) :
    (u.sheafPullback (ModuleCat.{u} Λ) J K).Monoidal := by
  let := instLaxMonoidalSheafPushforwardContinuous J K Λ u
  let : (u.sheafPullback (ModuleCat.{u} Λ) J K).OplaxMonoidal :=
    (u.sheafAdjunctionContinuous (ModuleCat.{u} Λ) J K).leftAdjointOplaxMonoidal
  have hunitEq : ∀ (i : ι) (F : Sheaf J (ModuleCat.{u} Λ)),
      let adj₁ := (u.sheafAdjunctionContinuous (ModuleCat.{u} Λ) J K).comp
        ((Φ i).skyscraperSheafAdjunction (A := ModuleCat.{u} Λ))
      let adj₂ := ((Φ i).comap u hu).skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)
      adj₂.unit.app F ≫
          (((Φ i).comap u hu).skyscraperSheafFunctor (A := ModuleCat.{u} Λ)).map
            (((Φ i).sheafFiberComapIso u hu (ModuleCat.{u} Λ)).hom.app F) =
        adj₁.unit.app F := fun i F ↦ by
    let adj₁ := (u.sheafAdjunctionContinuous (ModuleCat.{u} Λ) J K).comp
      ((Φ i).skyscraperSheafAdjunction (A := ModuleCat.{u} Λ))
    let adj₂ := ((Φ i).comap u hu).skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)
    have hconj := unit_conjugateEquiv_symm adj₁ adj₂
      ((Φ i).skyscraperSheafFunctorCompSheafPushforwardContinuous u hu (ModuleCat.{u} Λ)).hom F
    exact hconj.symm.trans (Category.comp_id _)
  have hIsoη : IsIso (Functor.OplaxMonoidal.η (u.sheafPullback (ModuleCat.{u} Λ) J K)) := by
    apply hCons
    intro i
    let : ((Φ i).skyscraperSheafFunctor (A := ModuleCat.{u} Λ)).LaxMonoidal :=
      ((Φ i).skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
    let : (((Φ i).comap u hu).skyscraperSheafFunctor (A := ModuleCat.{u} Λ)).LaxMonoidal :=
      (((Φ i).comap u hu).skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
    let adj₁ := (u.sheafAdjunctionContinuous (ModuleCat.{u} Λ) J K).comp
      ((Φ i).skyscraperSheafAdjunction (A := ModuleCat.{u} Λ))
    let adj₂ := ((Φ i).comap u hu).skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)
    have hη_eq : ((Φ i).sheafFiberComapIso u hu (ModuleCat.{u} Λ)).hom.app (𝟙_ _) ≫
        Functor.OplaxMonoidal.η (u.sheafPullback (ModuleCat.{u} Λ) J K ⋙
          (Φ i).sheafFiber (A := ModuleCat.{u} Λ)) =
        Functor.OplaxMonoidal.η (((Φ i).comap u hu).sheafFiber (A := ModuleCat.{u} Λ)) := by
      apply (adj₂.homEquiv (𝟙_ _) (𝟙_ _)).injective
      rw [adj₂.homEquiv_unit, adj₂.homEquiv_unit, Functor.map_comp, ← Category.assoc,
        hunitEq i (𝟙_ _)]
      have h1 := adj₁.unit_app_unit_comp_map_η
      have h2 := adj₂.unit_app_unit_comp_map_η
      exact h1.trans ((skyscraper_comap_laxMonoidal_ε J K Λ u hu (Φ i)).trans h2.symm)
    have : IsIso (((Φ i).sheafFiberComapIso u hu (ModuleCat.{u} Λ)).hom.app (𝟙_ _) ≫
        Functor.OplaxMonoidal.η (u.sheafPullback (ModuleCat.{u} Λ) J K ⋙
          (Φ i).sheafFiber (A := ModuleCat.{u} Λ))) :=
      hη_eq.symm ▸ inferInstance
    have : IsIso (Functor.OplaxMonoidal.η (u.sheafPullback (ModuleCat.{u} Λ) J K ⋙
        (Φ i).sheafFiber (A := ModuleCat.{u} Λ))) :=
      IsIso.of_isIso_comp_left
        (((Φ i).sheafFiberComapIso u hu (ModuleCat.{u} Λ)).hom.app (𝟙_ _)) _
    exact IsIso.of_isIso_comp_right
      (((Φ i).sheafFiber (A := ModuleCat.{u} Λ)).map
        (Functor.OplaxMonoidal.η (u.sheafPullback (ModuleCat.{u} Λ) J K)))
      (Functor.OplaxMonoidal.η ((Φ i).sheafFiber (A := ModuleCat.{u} Λ)))
  have hIsoδ : ∀ (F₁ F₂ : Sheaf J (ModuleCat.{u} Λ)),
      IsIso (Functor.OplaxMonoidal.δ (u.sheafPullback (ModuleCat.{u} Λ) J K) F₁ F₂) := by
    intro F₁ F₂
    apply hCons
    intro i
    let : ((Φ i).skyscraperSheafFunctor (A := ModuleCat.{u} Λ)).LaxMonoidal :=
      ((Φ i).skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
    let : (((Φ i).comap u hu).skyscraperSheafFunctor (A := ModuleCat.{u} Λ)).LaxMonoidal :=
      (((Φ i).comap u hu).skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
    let e := (Φ i).sheafFiberComapIso u hu (ModuleCat.{u} Λ)
    let adj₁ := (u.sheafAdjunctionContinuous (ModuleCat.{u} Λ) J K).comp
      ((Φ i).skyscraperSheafAdjunction (A := ModuleCat.{u} Λ))
    let adj₂ := ((Φ i).comap u hu).skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)
    have hδ_eq : e.hom.app (F₁ ⊗ F₂) ≫
        Functor.OplaxMonoidal.δ (u.sheafPullback (ModuleCat.{u} Λ) J K ⋙
          (Φ i).sheafFiber (A := ModuleCat.{u} Λ)) F₁ F₂ =
        Functor.OplaxMonoidal.δ (((Φ i).comap u hu).sheafFiber (A := ModuleCat.{u} Λ)) F₁ F₂ ≫
          (e.hom.app F₁ ⊗ₘ e.hom.app F₂) := by
      let M₁ := ((Φ i).sheafFiber (A := ModuleCat.{u} Λ)).obj
        ((u.sheafPullback (ModuleCat.{u} Λ) J K).obj F₁)
      let M₂ := ((Φ i).sheafFiber (A := ModuleCat.{u} Λ)).obj
        ((u.sheafPullback (ModuleCat.{u} Λ) J K).obj F₂)
      apply (adj₂.homEquiv (F₁ ⊗ F₂) (M₁ ⊗ M₂)).injective
      have hμ := skyscraper_comap_laxMonoidal_μ J K Λ u hu (Φ i) M₁ M₂
      have h1 := adj₁.unit_app_tensor_comp_map_δ F₁ F₂
      have h2 := adj₂.unit_app_tensor_comp_map_δ F₁ F₂
      have hcompL : adj₂.homEquiv (F₁ ⊗ F₂) (M₁ ⊗ M₂)
            (e.hom.app (F₁ ⊗ F₂) ≫
              Functor.OplaxMonoidal.δ (u.sheafPullback (ModuleCat.{u} Λ) J K ⋙
                (Φ i).sheafFiber (A := ModuleCat.{u} Λ)) F₁ F₂) =
          (adj₁.unit.app F₁ ⊗ₘ adj₁.unit.app F₂) ≫
            Functor.LaxMonoidal.μ ((Φ i).skyscraperSheafFunctor (A := ModuleCat.{u} Λ) ⋙
              u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K) M₁ M₂ := by
        rw [adj₂.homEquiv_unit, Functor.map_comp, ← Category.assoc, hunitEq i (F₁ ⊗ F₂)]
        exact h1
      have hcompR : adj₂.homEquiv (F₁ ⊗ F₂) (M₁ ⊗ M₂)
            (Functor.OplaxMonoidal.δ (((Φ i).comap u hu).sheafFiber (A := ModuleCat.{u} Λ)) F₁ F₂ ≫
              (e.hom.app F₁ ⊗ₘ e.hom.app F₂)) =
          (adj₁.unit.app F₁ ⊗ₘ adj₁.unit.app F₂) ≫
            Functor.LaxMonoidal.μ
              (((Φ i).comap u hu).skyscraperSheafFunctor (A := ModuleCat.{u} Λ)) M₁ M₂ := by
        rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit, h2, Category.assoc,
          ← Functor.LaxMonoidal.μ_natural, ← Category.assoc, tensorHom_comp_tensorHom,
          hunitEq i F₁, hunitEq i F₂]
        rfl
      exact hcompL.trans ((congrArg (_ ≫ ·) hμ).trans hcompR.symm)
    have : IsIso (e.hom.app (F₁ ⊗ F₂) ≫
        Functor.OplaxMonoidal.δ (u.sheafPullback (ModuleCat.{u} Λ) J K ⋙
          (Φ i).sheafFiber (A := ModuleCat.{u} Λ)) F₁ F₂) :=
      hδ_eq.symm ▸ inferInstance
    have : IsIso (Functor.OplaxMonoidal.δ (u.sheafPullback (ModuleCat.{u} Λ) J K ⋙
        (Φ i).sheafFiber (A := ModuleCat.{u} Λ)) F₁ F₂) :=
      IsIso.of_isIso_comp_left (e.hom.app (F₁ ⊗ F₂)) _
    exact IsIso.of_isIso_comp_right
      (((Φ i).sheafFiber (A := ModuleCat.{u} Λ)).map
        (Functor.OplaxMonoidal.δ (u.sheafPullback (ModuleCat.{u} Λ) J K) F₁ F₂))
      (Functor.OplaxMonoidal.δ ((Φ i).sheafFiber (A := ModuleCat.{u} Λ)) _ _)
  exact Functor.Monoidal.ofOplaxMonoidal (u.sheafPullback (ModuleCat.{u} Λ) J K)

/-- The underlying oplax monoidal structure of `monoidalSheafPullbackOfPoints` is definitionally
the canonical left-adjoint oplax monoidal structure adjoint to
`instLaxMonoidalSheafPushforwardContinuous` (`\label{thm:sct-spm-monoidal}`). -/
lemma monoidalSheafPullbackOfPoints_toOplaxMonoidal (u : C ⥤ D) [u.IsContinuous J K]
    [RepresentablyFlat u] (hu : CoverPreserving J K u)
    [(u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K).IsRightAdjoint]
    {ι : Type*} (Φ : ι → GrothendieckTopology.Point.{u} K)
    [∀ i, InitiallySmall.{u} (u ⋙ (Φ i).fiber).Elements]
    (hCons : ∀ {F₁ F₂ : Sheaf K (ModuleCat.{u} Λ)} (f : F₁ ⟶ F₂),
      (∀ i, IsIso (((Φ i).sheafFiber (A := ModuleCat.{u} Λ)).map f)) → IsIso f) :
    (monoidalSheafPullbackOfPoints J K Λ u hu Φ hCons).toOplaxMonoidal =
      let := instLaxMonoidalSheafPushforwardContinuous J K Λ u
      (u.sheafAdjunctionContinuous (ModuleCat.{u} Λ) J K).leftAdjointOplaxMonoidal := by
  unfold monoidalSheafPullbackOfPoints
  rfl

/-- Adjunction mate characterization of the unit comparison `η` of
`monoidalSheafPullbackOfPoints` (`\label{thm:sct-spm-monoidal}`). -/
lemma monoidalSheafPullbackOfPoints_homEquiv_η (u : C ⥤ D) [u.IsContinuous J K]
    [RepresentablyFlat u] (hu : CoverPreserving J K u)
    [(u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K).IsRightAdjoint]
    {ι : Type*} (Φ : ι → GrothendieckTopology.Point.{u} K)
    [∀ i, InitiallySmall.{u} (u ⋙ (Φ i).fiber).Elements]
    (hCons : ∀ {F₁ F₂ : Sheaf K (ModuleCat.{u} Λ)} (f : F₁ ⟶ F₂),
      (∀ i, IsIso (((Φ i).sheafFiber (A := ModuleCat.{u} Λ)).map f)) → IsIso f) :
    let := instLaxMonoidalSheafPushforwardContinuous J K Λ u
    let := monoidalSheafPullbackOfPoints J K Λ u hu Φ hCons
    (u.sheafAdjunctionContinuous (ModuleCat.{u} Λ) J K).homEquiv (𝟙_ _) (𝟙_ _)
        (Functor.OplaxMonoidal.η (u.sheafPullback (ModuleCat.{u} Λ) J K)) =
      Functor.LaxMonoidal.ε (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K) := by
  let := instLaxMonoidalSheafPushforwardContinuous J K Λ u
  let _instM := monoidalSheafPullbackOfPoints J K Λ u hu Φ hCons
  change (u.sheafAdjunctionContinuous (ModuleCat.{u} Λ) J K).homEquiv (𝟙_ _) (𝟙_ _)
      (_instM.toOplaxMonoidal.η) = _
  rw [monoidalSheafPullbackOfPoints_toOplaxMonoidal]
  exact ((u.sheafAdjunctionContinuous (ModuleCat.{u} Λ) J K).homEquiv
    (𝟙_ _) (𝟙_ _)).apply_symm_apply _

/-- Adjunction mate characterization of the tensor comparison `δ` of
`monoidalSheafPullbackOfPoints` (`\label{thm:sct-spm-monoidal}`). -/
lemma monoidalSheafPullbackOfPoints_homEquiv_δ (u : C ⥤ D) [u.IsContinuous J K]
    [RepresentablyFlat u] (hu : CoverPreserving J K u)
    [(u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K).IsRightAdjoint]
    {ι : Type*} (Φ : ι → GrothendieckTopology.Point.{u} K)
    [∀ i, InitiallySmall.{u} (u ⋙ (Φ i).fiber).Elements]
    (hCons : ∀ {F₁ F₂ : Sheaf K (ModuleCat.{u} Λ)} (f : F₁ ⟶ F₂),
      (∀ i, IsIso (((Φ i).sheafFiber (A := ModuleCat.{u} Λ)).map f)) → IsIso f)
    (F₁ F₂ : Sheaf J (ModuleCat.{u} Λ)) :
    let := instLaxMonoidalSheafPushforwardContinuous J K Λ u
    let := monoidalSheafPullbackOfPoints J K Λ u hu Φ hCons
    let adj := u.sheafAdjunctionContinuous (ModuleCat.{u} Λ) J K
    adj.homEquiv (F₁ ⊗ F₂) _
        (Functor.OplaxMonoidal.δ (u.sheafPullback (ModuleCat.{u} Λ) J K) F₁ F₂) =
      (adj.unit.app F₁ ⊗ₘ adj.unit.app F₂) ≫
        Functor.LaxMonoidal.μ (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K) _ _ := by
  let := instLaxMonoidalSheafPushforwardContinuous J K Λ u
  let _instM := monoidalSheafPullbackOfPoints J K Λ u hu Φ hCons
  let adj := u.sheafAdjunctionContinuous (ModuleCat.{u} Λ) J K
  change adj.homEquiv (F₁ ⊗ F₂) _ (_instM.toOplaxMonoidal.δ F₁ F₂) = _
  rw [monoidalSheafPullbackOfPoints_toOplaxMonoidal]
  exact (adj.homEquiv (F₁ ⊗ F₂) _).apply_symm_apply _

end MonoidalPullback


end PaperLib.NumberTheory.Iwasawa.SouleChernTower.SitePullbackMonoidal
