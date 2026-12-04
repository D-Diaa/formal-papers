module

public import PaperLib.AlgebraicGeometry.EtaleCohomology.TopologicalInvariance
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Dual
public import TauCeti.Algebra.Coalgebra.Comodule.ExteriorAlgebra.Power
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Character
public import TauCeti.Algebra.Coalgebra.Comodule.Product
public import TauCeti.Algebra.Coalgebra.Subcomodule.Quotient
public import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Functor

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Character Weight Decompositions, Brauer Twisting, Giraud Contraction, and Integral Transforms

Foundations (under standard Lean axioms) for Brauer-twisted morphisms, torsion subgroups,
diagonalizable-group weight
decompositions, Giraud contraction equivalences, and categorical integral-transform functors:

1. **Cohomological Brauer group, twisted morphisms, and torsion subgroups**: `Scheme.EtaleBrauer`,
   contravariant `smallEtaleGmCohomologyMap` (`id`/`comp`), `etaleBrauerPullback`,
   `etaleBrauerPrimeToExpCharPullback`, `relativeTwistingClass`, `IsUntwistedMorphism`,
   `IsTwistedSchemeIso`, `primeToExpCharSubgroup` / `primeToExpCharSubgroupMap`, and
   `nTorsionSubgroup` / `nTorsionSubgroupMap`.
2. **Pure-weight comodules & determinant weight laws**: `IsPureWeight` on `MonoidAlgebra R X`
   comodules, closure under subcomodules, quotients, products, tensors (`a * b`), duals (`a⁻¹`),
   and exterior powers (`a ^ d`), plus `det_coefficientMatrix_eq_single_pow`,
   `detWeight_alternating_eq_pow`, and `prod_detWeight_eq_zpow`.
3. **Giraud character contraction**: abelian category `PureWeightComodule R X a`,
   `giraudContractionFunctor`, exact abelian equivalence `giraudContractionEquiv`, and triangulated
   equivalences `giraudContractionDerivedEquiv` / `giraudContractionBoundedDerivedEquiv`.
4. **Canonical integral-transform (Fourier–Mukai) functors**: `integralTransformFunctor`,
   `integralTransformFunctorMap`, `integralTransformFunctorIso`, and
   `integralTransformFunctorUnitIso`.

## Main declarations

- `AlgebraicGeometry.Scheme.EtaleBrauer`, `AlgebraicGeometry.Scheme.Hom.smallEtaleGmCohomologyMap`,
  `AlgebraicGeometry.Scheme.Hom.etaleBrauerPullback`,
  `AlgebraicGeometry.Scheme.Hom.etaleBrauerPrimeToExpCharPullback`,
  `AlgebraicGeometry.Scheme.relativeTwistingClass`, `AlgebraicGeometry.Scheme.IsUntwistedMorphism`,
  `AlgebraicGeometry.Scheme.IsTwistedSchemeIso`, `AlgebraicGeometry.primeToExpCharSubgroup`,
  `AlgebraicGeometry.primeToExpCharSubgroupMap`, `AlgebraicGeometry.nTorsionSubgroup`,
  `AlgebraicGeometry.nTorsionSubgroupMap`.
- `AlgebraicGeometry.IsPureWeight`, `AlgebraicGeometry.isPureWeight_tensor`,
  `AlgebraicGeometry.isPureWeight_dual`, `AlgebraicGeometry.isPureWeight_exteriorPower`,
  `AlgebraicGeometry.det_coefficientMatrix_eq_single_pow`,
  `AlgebraicGeometry.detWeight_alternating_eq_pow`, `AlgebraicGeometry.prod_detWeight_eq_zpow`.
- `AlgebraicGeometry.PureWeightComodule`, `AlgebraicGeometry.giraudContractionEquiv`,
  `AlgebraicGeometry.giraudContractionDerivedEquiv`,
  `AlgebraicGeometry.giraudContractionBoundedDerivedEquiv`.
- `AlgebraicGeometry.integralTransformFunctor`, `AlgebraicGeometry.integralTransformFunctorMap`,
  `AlgebraicGeometry.integralTransformFunctorIso`,
  `AlgebraicGeometry.integralTransformFunctorUnitIso`.
-/

@[expose] public section

open CategoryTheory Abelian Limits Opposite TauCeti
open scoped TensorProduct MonoidalCategory

universe u v w

namespace AlgebraicGeometry

/-! ### 1. Cohomological Brauer Group, Twisted Morphisms, and Torsion Subgroups -/

namespace Scheme

private lemma ext_map_pullback_eq_of_natTrans
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasExt.{u} A] [HasExt.{u} B]
    {pb₁ pb₂ : A ⥤ B} [pb₁.Additive] [PreservesFiniteLimits pb₁] [PreservesFiniteColimits pb₁]
    [pb₂.Additive] [PreservesFiniteLimits pb₂] [PreservesFiniteColimits pb₂]
    (τ : pb₁ ⟶ pb₂) {I : A} {I' : B} {c₁ : I' ⟶ pb₁.obj I} {c₂ : I' ⟶ pb₂.obj I}
    (hc : c₁ ≫ τ.app I = c₂) {G : A} {F : B}
    {φ₁ : pb₁.obj G ⟶ F} {φ₂ : pb₂.obj G ⟶ F} (hφ : τ.app G ≫ φ₂ = φ₁)
    (n : ℕ) (x : Ext I G n) :
    ((Ext.mk₀ c₁).comp (x.mapExactFunctor pb₁) (zero_add n)).comp (Ext.mk₀ φ₁) (add_zero n) =
      ((Ext.mk₀ c₂).comp (x.mapExactFunctor pb₂) (zero_add n)).comp (Ext.mk₀ φ₂) (add_zero n) := by
  rw [← hφ, ← hc]
  calc ((Ext.mk₀ c₁).comp (x.mapExactFunctor pb₁) (zero_add n)).comp
        (Ext.mk₀ (τ.app G ≫ φ₂)) (add_zero n)
      = ((Ext.mk₀ c₁).comp (x.mapExactFunctor pb₁) (zero_add n)).comp
          ((Ext.mk₀ (τ.app G)).comp (Ext.mk₀ φ₂) (add_zero 0)) (add_zero n) := by
          rw [Ext.mk₀_comp_mk₀]
    _ = (((Ext.mk₀ c₁).comp (x.mapExactFunctor pb₁) (zero_add n)).comp
          (Ext.mk₀ (τ.app G)) (add_zero n)).comp (Ext.mk₀ φ₂) (add_zero n) := by
          rw [Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (add_zero n)]
    _ = ((Ext.mk₀ c₁).comp ((x.mapExactFunctor pb₁).comp (Ext.mk₀ (τ.app G)) (add_zero n))
          (zero_add n)).comp (Ext.mk₀ φ₂) (add_zero n) := by
          rw [Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (zero_add n)]
    _ = ((Ext.mk₀ c₁).comp ((Ext.mk₀ (τ.app _)).comp (x.mapExactFunctor pb₂) (zero_add n))
          (zero_add n)).comp (Ext.mk₀ φ₂) (add_zero n) := by
          rw [Ext.mapExactFunctor_comp_mk₀_natTransApp]
    _ = (((Ext.mk₀ c₁).comp (Ext.mk₀ (τ.app _)) (zero_add 0)).comp
          (x.mapExactFunctor pb₂) (zero_add n)).comp (Ext.mk₀ φ₂) (add_zero n) := by
          rw [Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n)]
    _ = ((Ext.mk₀ (c₁ ≫ τ.app _)).comp (x.mapExactFunctor pb₂) (zero_add n)).comp
          (Ext.mk₀ φ₂) (add_zero n) := by rw [Ext.mk₀_comp_mk₀]

private lemma ext_mapExactFunctor_sandwich
    {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
    [HasExt.{u} A] [HasExt.{u} B] [HasExt.{u} C]
    (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {I₀ : C} {I₁ : B} {I₂ G₂ : A} {G₁ : B} {G₀ : C}
    (c₁ : I₀ ⟶ F.obj I₁) (c₂ : I₁ ⟶ G.obj I₂)
    (φ₂ : G.obj G₂ ⟶ G₁) (φ₁ : F.obj G₁ ⟶ G₀) (n : ℕ) (z : Ext I₂ G₂ n) :
    ((Ext.mk₀ (c₁ ≫ F.map c₂)).comp ((z.mapExactFunctor G).mapExactFunctor F) (zero_add n)).comp
        (Ext.mk₀ (F.map φ₂ ≫ φ₁)) (add_zero n) =
      ((Ext.mk₀ c₁).comp ((((Ext.mk₀ c₂).comp (z.mapExactFunctor G) (zero_add n)).comp
        (Ext.mk₀ φ₂) (add_zero n)).mapExactFunctor F) (zero_add n)).comp
        (Ext.mk₀ φ₁) (add_zero n) := by
  symm
  rw [Ext.mapExactFunctor_comp F, Ext.mapExactFunctor_comp F,
    Ext.mapExactFunctor_mk₀ F, Ext.mapExactFunctor_mk₀ F,
    ← Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add n),
    ← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n),
    Ext.comp_assoc_of_third_deg_zero _ _ _ (add_zero n),
    Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]

private theorem hasExt_smallEtale (S : Scheme.{u}) :
    HasExt.{u} (Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) := inferInstance

attribute [local instance 2000] hasExt_smallEtale

/-- The cohomological Brauer group $\mathrm{Br}'(X) := H^2(X_{\text{ét}}, \mathbb{G}_m)$. -/
abbrev EtaleBrauer (X : Scheme.{u}) : Type u := X.smallEtaleGm.H 2

private lemma conjugateIsoEquiv_symm_hom_comp
    {C D : Type*} [Category* C] [Category* D] {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (e : R₂ ≅ R₁) (A : C) (B : D) (h : L₂.obj A ⟶ B) :
    adj₁.homEquiv A B (((conjugateIsoEquiv adj₂ adj₁).symm e).hom.app A ≫ h) =
      adj₂.homEquiv A B h ≫ e.hom.app B := by
  have hunit := unit_conjugateEquiv adj₂ adj₁ ((conjugateEquiv adj₂ adj₁).symm e.hom) A
  rw [(conjugateEquiv adj₂ adj₁).apply_symm_apply] at hunit
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc]
  change (adj₁.unit.app A ≫ R₁.map (((conjugateEquiv adj₂ adj₁).symm e.hom).app A)) ≫ R₁.map h = _
  rw [← hunit, Category.assoc, ← e.hom.naturality, Category.assoc]

private lemma conjugateIsoEquiv_symm_hom_id
    {C : Type*} [Category* C] {L R : C ⥤ C} (adj : L ⊣ R) (e : 𝟭 C ≅ R) (A : C) :
    adj.homEquiv A A (((conjugateIsoEquiv Adjunction.id adj).symm e).hom.app A) = e.hom.app A := by
  have h := conjugateIsoEquiv_symm_hom_comp adj Adjunction.id e A A (𝟙 ((𝟭 C).obj A))
  have hid : Adjunction.id.homEquiv A A (𝟙 ((𝟭 C).obj A)) = 𝟙 A := by
    rw [Adjunction.homEquiv_unit]; simp
  rwa [Category.comp_id, hid, Category.id_comp] at h

private lemma comp_chain_reduce {C : Type*} [Category* C]
    {x₁ x₂ x₃ x₄ x₅ x₇ x₉ y₆ : C}
    (a : x₁ ⟶ x₂) (b : x₂ ⟶ x₃) (c : x₃ ⟶ x₄) (d : x₄ ⟶ x₅)
    (e : x₅ ⟶ x₄) (f : x₄ ⟶ x₇) (g : x₇ ⟶ y₆) (h : y₆ ⟶ x₉)
    (f' : x₃ ⟶ y₆) (c' : y₆ ⟶ x₇) (a' : x₂ ⟶ x₉)
    (h1 : d ≫ e = 𝟙 x₄) (h2 : c ≫ f = f' ≫ c') (h3 : c' ≫ g = 𝟙 y₆) (h4 : b ≫ f' ≫ h = a') :
    (a ≫ b ≫ c ≫ d) ≫ (e ≫ f) ≫ (g ≫ h) = a ≫ a' := by
  calc (a ≫ b ≫ c ≫ d) ≫ (e ≫ f) ≫ (g ≫ h)
      = a ≫ b ≫ c ≫ (d ≫ e) ≫ f ≫ g ≫ h := by simp only [Category.assoc]
    _ = a ≫ b ≫ (c ≫ f) ≫ g ≫ h := by rw [h1, Category.id_comp, Category.assoc]
    _ = a ≫ b ≫ f' ≫ (c' ≫ g) ≫ h := by rw [h2]; simp only [Category.assoc]
    _ = a ≫ a' := by rw [h3, Category.id_comp, h4]

namespace Hom

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y)

/-- Covariant morphism `𝔾_{m,Y_ét} ⟶ f_{*,ét} 𝔾_{m,X_ét}` induced by `f` on units. -/
noncomputable def smallEtaleGmPushforwardHom :
    Y.smallEtaleGm ⟶ (f.smallEtalePushforward AddCommGrpCat.{u}).obj X.smallEtaleGm where
  hom :=
    { app U := AddCommGrpCat.ofHom
        (Units.map (f.smallEtaleStructureSheafPushforwardHom.hom.app U).hom.toMonoidHom).toAdditive
      naturality {U V} φ := by
        ext a; apply Additive.toMul.injective; apply Units.ext
        exact congr($(f.smallEtaleStructureSheafPushforwardHom.hom.naturality φ) a.toMul.val) }

/-- Evaluation of `smallEtaleGmPushforwardHom` on sections over `U : Y.Etale`. -/
theorem smallEtaleGmPushforwardHom_app_apply (U : Y.Etale) (a : Additive Γ(U.left, ⊤)ˣ) :
    f.smallEtaleGmPushforwardHom.hom.app (op U) a =
      Additive.ofMul
        (Units.map (f.smallEtaleStructureSheafPushforwardHom.hom.app (op U)).hom.toMonoidHom
          a.toMul) := rfl

/-- Adjoint pullback morphism `f^*_ét 𝔾_{m,Y_ét} ⟶ 𝔾_{m,X_ét}`. -/
noncomputable def smallEtaleGmPullbackHom :
    (f.smallEtalePullback AddCommGrpCat.{u}).obj Y.smallEtaleGm ⟶ X.smallEtaleGm :=
  ((f.smallEtaleAdjunction AddCommGrpCat.{u}).homEquiv Y.smallEtaleGm X.smallEtaleGm).symm
    f.smallEtaleGmPushforwardHom

/-- Contravariant cohomology pullback `H^n(Y_ét, 𝔾_m) →+ H^n(X_ét, 𝔾_m)` along `f : X ⟶ Y`. -/
noncomputable def smallEtaleGmCohomologyMap (n : ℕ) : Y.smallEtaleGm.H n →+ X.smallEtaleGm.H n :=
  (Sheaf.H.map f.smallEtaleGmPullbackHom n).comp (f.smallEtaleCohomologyPullback Y.smallEtaleGm n)

/-- Pointwise evaluation of `smallEtaleGmCohomologyMap`. -/
@[simp, grind =] theorem smallEtaleGmCohomologyMap_apply (n : ℕ) (y : Y.smallEtaleGm.H n) :
    f.smallEtaleGmCohomologyMap n y =
      Sheaf.H.map f.smallEtaleGmPullbackHom n
        (f.smallEtaleCohomologyPullback Y.smallEtaleGm n y) := rfl

private noncomputable def sheafPushforwardNatIsoOfBaseIso
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {D : Type*} [Category* D] {K : GrothendieckTopology D}
    {F G : C ⥤ D} (hF : F.IsContinuous J K) (hG : G.IsContinuous J K) (e : F ≅ G) :
    let _ := hF; let _ := hG
    G.sheafPushforwardContinuous AddCommGrpCat.{u} J K ≅
      F.sheafPushforwardContinuous AddCommGrpCat.{u} J K :=
  let _ := hF; let _ := hG
  NatIso.ofComponents
    (fun S ↦
      { hom := ⟨Functor.whiskerRight (NatIso.op e).hom S.obj⟩
        inv := ⟨Functor.whiskerRight (NatIso.op e).inv S.obj⟩
        hom_inv_id := by
          apply Sheaf.hom_ext; apply NatTrans.ext; funext U
          change S.obj.map (e.hom.app U.unop).op ≫ S.obj.map (e.inv.app U.unop).op = 𝟙 _
          rw [← S.obj.map_comp, ← op_comp, Iso.inv_hom_id_app, op_id, S.obj.map_id]
        inv_hom_id := by
          apply Sheaf.hom_ext; apply NatTrans.ext; funext U
          change S.obj.map (e.inv.app U.unop).op ≫ S.obj.map (e.hom.app U.unop).op = 𝟙 _
          rw [← S.obj.map_comp, ← op_comp, Iso.hom_inv_id_app, op_id, S.obj.map_id] })
    (fun η ↦ by
      apply Sheaf.hom_ext; apply NatTrans.ext; funext U
      exact (η.hom.naturality (e.hom.app U.unop).op).symm)

private noncomputable def localBaseChangeId (X : Scheme.{u}) :
    smallEtaleBaseChange (𝟙 X) ≅ 𝟭 X.Etale :=
  ((Etale.forgetFullyFaithful X).whiskeringRight X.Etale).preimageIso
    ((smallEtaleBaseChangeCompForgetIso (𝟙 X)) ≪≫
      Functor.isoWhiskerLeft (Etale.forget X) CategoryTheory.Over.pullbackId ≪≫
      Functor.rightUnitor (Etale.forget X) ≪≫ (Functor.leftUnitor (Etale.forget X)).symm)

private lemma localBaseChangeId_hom_app_left (X : Scheme.{u}) (U : X.Etale) :
    ((localBaseChangeId X).hom.app U).left =
      (Comma.leftIso ((smallEtaleBaseChangeCompForgetIso (𝟙 X)).app U)).hom ≫
        pullback.fst ((Etale.forget X).obj U).hom (𝟙 X) := by
  have h1 := ((Etale.forgetFullyFaithful X).whiskeringRight X.Etale).map_preimage
    (((smallEtaleBaseChangeCompForgetIso (𝟙 X)) ≪≫
      Functor.isoWhiskerLeft (Etale.forget X) CategoryTheory.Over.pullbackId ≪≫
      Functor.rightUnitor (Etale.forget X) ≪≫ (Functor.leftUnitor (Etale.forget X)).symm).hom)
  have h2 : ((localBaseChangeId X).hom.app U).left = _ := congrArg (fun α ↦ (α.app U).left) h1
  refine h2.trans ?_
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.rightUnitor_hom_app, Iso.symm_hom, Functor.leftUnitor_inv_app,
    CategoryTheory.Over.comp_left, CategoryTheory.Over.id_left]
  have hpb := congrArg CommaMorphism.left <|
    conjugateEquiv_counit (CategoryTheory.Over.mapPullbackAdj (𝟙 X))
      (Adjunction.id (C := CategoryTheory.Over X)) (CategoryTheory.Over.mapId X).inv
      ((Etale.forget X).obj U)
  simp only [Functor.id_map, Adjunction.id_counit, NatTrans.id_app, CategoryTheory.Over.comp_left,
    CategoryTheory.Over.mapPullbackAdj_counit_app, CategoryTheory.Over.id_left] at hpb
  have hpb' : (CategoryTheory.Over.pullbackId.hom.app ((Etale.forget X).obj U)).left =
      pullback.fst ((Etale.forget X).obj U).hom (𝟙 X) :=
    (Category.comp_id _).symm.trans (hpb.trans (Category.id_comp _))
  rw [hpb']; simp only [Category.comp_id]; rfl

/-- Identity functoriality of `smallEtaleGmCohomologyMap` in every degree `n : ℕ`. -/
@[simp, grind =] theorem smallEtaleGmCohomologyMap_id (X : Scheme.{u}) (n : ℕ) :
    smallEtaleGmCohomologyMap (𝟙 X) n = AddMonoidHom.id (X.smallEtaleGm.H n) := by
  have _ : ((smallEtaleBaseChange (𝟙 X)).sheafPushforwardContinuous AddCommGrpCat.{u}
      X.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
    instIsRightAdjointSmallEtalePushforward (𝟙 X) AddCommGrpCat.{u}
  let adj₁ : smallEtalePullback (𝟙 X) AddCommGrpCat.{u} ⊣
      smallEtalePushforward (𝟙 X) AddCommGrpCat.{u} :=
    (smallEtaleBaseChange (𝟙 X)).sheafAdjunctionContinuous AddCommGrpCat.{u}
      X.smallEtaleTopology X.smallEtaleTopology
  let pfIso : 𝟭 (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) ≅
      smallEtalePushforward (𝟙 X) AddCommGrpCat.{u} :=
    sheafPushforwardNatIsoOfBaseIso inferInstance inferInstance (localBaseChangeId X)
  let τIso := (conjugateIsoEquiv Adjunction.id adj₁).symm pfIso
  have hconst : smallEtaleConstantSheafComparison (𝟙 X) ≫
      τIso.hom.app ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (.of (ULift ℤ))) =
      𝟙 _ := by
    let cX := (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift ℤ))
    let Z₀ := (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj cX
    let isoZ : (smallEtalePullback (𝟙 X) AddCommGrpCat.{u}).obj Z₀ ≅ Z₀ :=
      (smallEtaleBaseChange (𝟙 X)).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
        X.smallEtaleTopology X.smallEtaleTopology (AddCommGrpCat.of (ULift ℤ))
    change isoZ.inv ≫ τIso.hom.app Z₀ = 𝟙 Z₀
    rw [Iso.inv_comp_eq, Category.comp_id]; symm
    rw [Functor.sheafPullbackConstantSheafIso_hom]
    apply (((sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u}).comp adj₁).homEquiv
      _ _).injective
    have hL := (smallEtaleBaseChange (𝟙 X)).homEquiv_sheafPullbackConstantSheafHom_comp
      AddCommGrpCat.{u} X.smallEtaleTopology X.smallEtaleTopology (AddCommGrpCat.of (ULift ℤ))
      (𝟙 Z₀)
    rw [Category.comp_id] at hL; refine hL.trans ?_
    rw [Adjunction.comp_homEquiv, Equiv.trans_apply]
    change _ = (sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u}).homEquiv _ _
      (adj₁.homEquiv Z₀ Z₀ (τIso.hom.app Z₀))
    rw [conjugateIsoEquiv_symm_hom_id adj₁ pfIso Z₀]
    apply NatTrans.ext; funext U; rw [Adjunction.homEquiv_apply, Adjunction.homEquiv_apply]
    change (toSheafify X.smallEtaleTopology cX).app (op ((smallEtaleBaseChange (𝟙 X)).obj U.unop)) ≫
        𝟙 _ =
      (toSheafify X.smallEtaleTopology cX).app U ≫
        Z₀.obj.map ((localBaseChangeId X).hom.app U.unop).op
    exact (Category.comp_id _).trans ((Category.id_comp _).symm.trans
      ((toSheafify X.smallEtaleTopology cX).naturality ((localBaseChangeId X).hom.app U.unop).op))
  have hgm : τIso.hom.app X.smallEtaleGm ≫ 𝟙 X.smallEtaleGm = smallEtaleGmPullbackHom (𝟙 X) := by
    refine (Category.comp_id (f := τIso.hom.app X.smallEtaleGm)).trans ?_
    apply (adj₁.homEquiv X.smallEtaleGm X.smallEtaleGm).injective
    have hRhs : adj₁.homEquiv X.smallEtaleGm X.smallEtaleGm (smallEtaleGmPullbackHom (𝟙 X)) =
        smallEtaleGmPushforwardHom (𝟙 X) := by
      rw [smallEtaleGmPullbackHom, smallEtaleAdjunction_def]; exact Equiv.apply_symm_apply _ _
    rw [hRhs, conjugateIsoEquiv_symm_hom_id adj₁ pfIso X.smallEtaleGm]
    apply Sheaf.hom_ext; apply NatTrans.ext; funext U; ext a
    apply Additive.toMul.injective; apply Units.ext
    exact congrArg (fun k ↦ k.appTop a.toMul.val) (localBaseChangeId_hom_app_left X U.unop)
  ext y
  rw [smallEtaleGmCohomologyMap_apply, AddMonoidHom.id_apply, Sheaf.H.map_apply,
    smallEtaleCohomologyPullback_apply, ext_map_pullback_eq_of_natTrans τIso.hom hconst hgm n y,
    Ext.id_mapExactFunctor, Ext.mk₀_id_comp]
  exact Ext.comp_mk₀_id y

private noncomputable def localBaseChangeComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    smallEtaleBaseChange (f ≫ g) ≅ g.smallEtaleBaseChange ⋙ f.smallEtaleBaseChange :=
  ((Etale.forgetFullyFaithful X).whiskeringRight Z.Etale).preimageIso
    ((smallEtaleBaseChangeCompForgetIso (f ≫ g)) ≪≫
      Functor.isoWhiskerLeft (Etale.forget Z) (CategoryTheory.Over.pullbackComp f g) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (smallEtaleBaseChangeCompForgetIso g).symm _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (smallEtaleBaseChangeCompForgetIso f).symm ≪≫
      (Functor.associator _ _ _).symm)

private lemma localBaseChangeComp_hom_app_left_comp_fst (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Etale) :
    ((localBaseChangeComp f g).hom.app U).left ≫
      ((Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app
          (g.smallEtaleBaseChange.obj U))).hom ≫
        pullback.fst ((Etale.forget Y).obj (g.smallEtaleBaseChange.obj U)).hom f) ≫
      ((Comma.leftIso (g.smallEtaleBaseChangeCompForgetIso.app U)).hom ≫
        pullback.fst ((Etale.forget Z).obj U).hom g) =
      (Comma.leftIso ((f ≫ g).smallEtaleBaseChangeCompForgetIso.app U)).hom ≫
        pullback.fst ((Etale.forget Z).obj U).hom (f ≫ g) := by
  have h1 := ((Etale.forgetFullyFaithful X).whiskeringRight Z.Etale).map_preimage
    (((f ≫ g).smallEtaleBaseChangeCompForgetIso ≪≫
      Functor.isoWhiskerLeft (Etale.forget Z) (CategoryTheory.Over.pullbackComp f g) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight g.smallEtaleBaseChangeCompForgetIso.symm _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ f.smallEtaleBaseChangeCompForgetIso.symm ≪≫
      (Functor.associator _ _ _).symm).hom)
  have h2 : ((localBaseChangeComp f g).hom.app U).left = _ := congrArg (fun α ↦ (α.app U).left) h1
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, CategoryTheory.Over.comp_left,
    Category.comp_id, Category.id_comp, Iso.symm_hom] at h2
  have hinvf := congrArg CommaMorphism.left
    (f.smallEtaleBaseChangeCompForgetIso.inv_hom_id_app (g.smallEtaleBaseChange.obj U))
  have hinvg := congrArg CommaMorphism.left (g.smallEtaleBaseChangeCompForgetIso.inv_hom_id_app U)
  have hnatg : ((CategoryTheory.Over.pullback f).map
      (g.smallEtaleBaseChangeCompForgetIso.inv.app U)).left ≫
      pullback.fst ((Etale.forget Y).obj (g.smallEtaleBaseChange.obj U)).hom f =
      pullback.fst ((CategoryTheory.Over.pullback g).obj ((Etale.forget Z).obj U)).hom f ≫
        (g.smallEtaleBaseChangeCompForgetIso.inv.app U).left := pullback.lift_fst _ _ _
  have hpb := congrArg CommaMorphism.left <|
    conjugateEquiv_counit (CategoryTheory.Over.mapPullbackAdj (f ≫ g))
      ((CategoryTheory.Over.mapPullbackAdj f).comp (CategoryTheory.Over.mapPullbackAdj g))
      (CategoryTheory.Over.mapComp f g).inv ((Etale.forget Z).obj U)
  simp only [Functor.comp_map, Adjunction.comp_counit_app, CategoryTheory.Over.comp_left,
    CategoryTheory.Over.mapPullbackAdj_counit_app, CategoryTheory.Over.map_map_left,
    CategoryTheory.Over.homMk_left] at hpb
  exact (congrArg (· ≫ _) h2).trans
    (comp_chain_reduce _ _ _ _ _ _ _ _ _ _ _ hinvf hnatg hinvg hpb)

private noncomputable def smallEtalePushforwardCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    f.smallEtalePushforward AddCommGrpCat.{u} ⋙ g.smallEtalePushforward AddCommGrpCat.{u} ≅
      (f ≫ g).smallEtalePushforward AddCommGrpCat.{u} :=
  sheafPushforwardNatIsoOfBaseIso inferInstance
    (Functor.isContinuous_comp g.smallEtaleBaseChange f.smallEtaleBaseChange
      Z.smallEtaleTopology Y.smallEtaleTopology X.smallEtaleTopology)
    (localBaseChangeComp f g)

private noncomputable def smallEtalePullbackCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).smallEtalePullback AddCommGrpCat.{u} ≅
      g.smallEtalePullback AddCommGrpCat.{u} ⋙ f.smallEtalePullback AddCommGrpCat.{u} :=
  have _ : ((f ≫ g).smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Z.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
    (f ≫ g).instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  have _ : (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  have _ : (g.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Z.smallEtaleTopology Y.smallEtaleTopology).IsRightAdjoint :=
    g.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  let adj₁ : (f ≫ g).smallEtalePullback AddCommGrpCat.{u} ⊣
      (f ≫ g).smallEtalePushforward AddCommGrpCat.{u} :=
    (f ≫ g).smallEtaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{u}
      Z.smallEtaleTopology X.smallEtaleTopology
  let adjf : f.smallEtalePullback AddCommGrpCat.{u} ⊣ f.smallEtalePushforward AddCommGrpCat.{u} :=
    f.smallEtaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology
  let adjg : g.smallEtalePullback AddCommGrpCat.{u} ⊣ g.smallEtalePushforward AddCommGrpCat.{u} :=
    g.smallEtaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{u}
      Z.smallEtaleTopology Y.smallEtaleTopology
  (conjugateIsoEquiv (adjg.comp adjf) adj₁).symm (smallEtalePushforwardCompIso f g)

private lemma smallEtaleGmCohomologyMap_comp_const (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).smallEtaleConstantSheafComparison ≫
      (smallEtalePullbackCompIso f g).hom.app
        ((constantSheaf Z.smallEtaleTopology AddCommGrpCat.{u}).obj (.of (ULift ℤ))) =
      f.smallEtaleConstantSheafComparison ≫
        (f.smallEtalePullback AddCommGrpCat.{u}).map g.smallEtaleConstantSheafComparison := by
  have _ : ((f ≫ g).smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Z.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
    (f ≫ g).instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  have _ : (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  have _ : (g.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Z.smallEtaleTopology Y.smallEtaleTopology).IsRightAdjoint :=
    g.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  let adj₁ : (f ≫ g).smallEtalePullback AddCommGrpCat.{u} ⊣
      (f ≫ g).smallEtalePushforward AddCommGrpCat.{u} :=
    (f ≫ g).smallEtaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{u}
      Z.smallEtaleTopology X.smallEtaleTopology
  let adjf : f.smallEtalePullback AddCommGrpCat.{u} ⊣ f.smallEtalePushforward AddCommGrpCat.{u} :=
    f.smallEtaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology
  let adjg : g.smallEtalePullback AddCommGrpCat.{u} ⊣ g.smallEtalePushforward AddCommGrpCat.{u} :=
    g.smallEtaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{u}
      Z.smallEtaleTopology Y.smallEtaleTopology
  let cZ := (Functor.const Z.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift ℤ))
  let cY := (Functor.const Y.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift ℤ))
  let cX := (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift ℤ))
  let ZZ := (presheafToSheaf Z.smallEtaleTopology AddCommGrpCat.{u}).obj cZ
  let ZY := (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj cY
  let ZX := (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj cX
  let isofg : ((f ≫ g).smallEtalePullback AddCommGrpCat.{u}).obj ZZ ≅ ZX :=
    (f ≫ g).smallEtaleBaseChange.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
      Z.smallEtaleTopology X.smallEtaleTopology (AddCommGrpCat.of (ULift ℤ))
  let isof : (f.smallEtalePullback AddCommGrpCat.{u}).obj ZY ≅ ZX :=
    f.smallEtaleBaseChange.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology (AddCommGrpCat.of (ULift ℤ))
  let isog : (g.smallEtalePullback AddCommGrpCat.{u}).obj ZZ ≅ ZY :=
    g.smallEtaleBaseChange.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
      Z.smallEtaleTopology Y.smallEtaleTopology (AddCommGrpCat.of (ULift ℤ))
  have hhom : isofg.hom = (smallEtalePullbackCompIso f g).hom.app ZZ ≫
      (f.smallEtalePullback AddCommGrpCat.{u}).map isog.hom ≫ isof.hom := by
    rw [Functor.sheafPullbackConstantSheafIso_hom, Functor.sheafPullbackConstantSheafIso_hom,
      Functor.sheafPullbackConstantSheafIso_hom]
    apply (((sheafificationAdjunction Z.smallEtaleTopology AddCommGrpCat.{u}).comp adj₁).homEquiv
      _ _).injective
    have hL := (f ≫ g).smallEtaleBaseChange.homEquiv_sheafPullbackConstantSheafHom_comp
      AddCommGrpCat.{u} Z.smallEtaleTopology X.smallEtaleTopology (AddCommGrpCat.of (ULift ℤ))
      (𝟙 ZX)
    rw [Category.comp_id] at hL; refine hL.trans ?_
    let hfHom := f.smallEtaleBaseChange.homEquiv_sheafPullbackConstantSheafHom_comp
      AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology (AddCommGrpCat.of (ULift ℤ))
      (𝟙 ZX)
    rw [Category.comp_id, Adjunction.comp_homEquiv, Equiv.trans_apply,
      Adjunction.homEquiv_id] at hfHom
    let fHom := f.smallEtaleBaseChange.sheafPullbackConstantSheafHom AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology (AddCommGrpCat.of (ULift ℤ))
    let gHom := g.smallEtaleBaseChange.sheafPullbackConstantSheafHom AddCommGrpCat.{u}
      Z.smallEtaleTopology Y.smallEtaleTopology (AddCommGrpCat.of (ULift ℤ))
    have hmid : adjf.homEquiv ((g.smallEtalePullback AddCommGrpCat.{u}).obj ZZ) ZX
        ((f.smallEtalePullback AddCommGrpCat.{u}).map gHom ≫ fHom) =
        gHom ≫ adjf.homEquiv ZY ZX fHom :=
      adjf.homEquiv_naturality_left _ _
    have hRg := g.smallEtaleBaseChange.homEquiv_sheafPullbackConstantSheafHom_comp
      AddCommGrpCat.{u} Z.smallEtaleTopology Y.smallEtaleTopology (AddCommGrpCat.of (ULift ℤ))
      (adjf.homEquiv ZY ZX fHom)
    rw [Adjunction.comp_homEquiv, Equiv.trans_apply] at hRg
    have hRhs :
        (((sheafificationAdjunction Z.smallEtaleTopology AddCommGrpCat.{u}).comp adj₁).homEquiv
          cZ ZX)
          ((smallEtalePullbackCompIso f g).hom.app ZZ ≫
            (f.smallEtalePullback AddCommGrpCat.{u}).map gHom ≫ fHom) =
        (sheafificationAdjunction Z.smallEtaleTopology AddCommGrpCat.{u}).homEquiv _ _
          (adjg.homEquiv ZZ _ (gHom ≫ adjf.homEquiv ZY ZX fHom) ≫
            (smallEtalePushforwardCompIso f g).hom.app ZX) := by
      rw [Adjunction.comp_homEquiv, Equiv.trans_apply]
      change (sheafificationAdjunction Z.smallEtaleTopology AddCommGrpCat.{u}).homEquiv _ _
        (adj₁.homEquiv ZZ ZX (((conjugateIsoEquiv (adjg.comp adjf) adj₁).symm
          (smallEtalePushforwardCompIso f g)).hom.app ZZ ≫
            ((f.smallEtalePullback AddCommGrpCat.{u}).map gHom ≫ fHom))) = _
      rw [conjugateIsoEquiv_symm_hom_comp adj₁ (adjg.comp adjf) (smallEtalePushforwardCompIso f g),
        Adjunction.comp_homEquiv, Equiv.trans_apply, hmid]
      rfl
    refine Eq.trans ?_ hRhs.symm
    apply NatTrans.ext; funext U
    have hRgU :
        (toSheafify Z.smallEtaleTopology cZ).app U ≫
          ((adjg.homEquiv ZZ _ (gHom ≫ adjf.homEquiv ZY ZX fHom)).hom.app U) =
        (toSheafify Y.smallEtaleTopology cY).app (op (g.smallEtaleBaseChange.obj U.unop)) ≫
          ((adjf.homEquiv ZY ZX fHom).hom.app (op (g.smallEtaleBaseChange.obj U.unop))) := by
      have h := congrArg (fun α ↦ α.app U) hRg; rw [Adjunction.homEquiv_apply] at h; exact h
    have hRfU :
        (toSheafify Y.smallEtaleTopology cY).app (op (g.smallEtaleBaseChange.obj U.unop)) ≫
          ((adjf.homEquiv ZY ZX fHom).hom.app (op (g.smallEtaleBaseChange.obj U.unop))) =
        (toSheafify X.smallEtaleTopology cX).app
          (op (f.smallEtaleBaseChange.obj (g.smallEtaleBaseChange.obj U.unop))) := by
      have h := congrArg (fun α ↦ α.app (op (g.smallEtaleBaseChange.obj U.unop))) hfHom
      rw [Adjunction.homEquiv_apply] at h; exact h
    change (toSheafify X.smallEtaleTopology cX).app
        (op ((f ≫ g).smallEtaleBaseChange.obj U.unop)) =
      ((toSheafify Z.smallEtaleTopology cZ).app U ≫
        ((adjg.homEquiv ZZ _ (gHom ≫ adjf.homEquiv ZY ZX fHom)).hom.app U)) ≫
        ZX.obj.map ((localBaseChangeComp f g).hom.app U.unop).op
    rw [hRgU, hRfU]
    exact (Category.id_comp _).symm.trans ((toSheafify X.smallEtaleTopology cX).naturality
      ((localBaseChangeComp f g).hom.app U.unop).op)
  have _ : IsIso ((f.smallEtalePullback AddCommGrpCat.{u}).map isog.hom ≫ isof.hom) := by
    have _ := Iso.isIso_hom isog; have _ := Iso.isIso_hom isof; exact inferInstance
  change isofg.inv ≫ (smallEtalePullbackCompIso f g).hom.app ZZ =
    isof.inv ≫ (f.smallEtalePullback AddCommGrpCat.{u}).map isog.inv
  refine (cancel_mono ((f.smallEtalePullback AddCommGrpCat.{u}).map isog.hom ≫ isof.hom)).mp ?_
  have hL : (isofg.inv ≫ (smallEtalePullbackCompIso f g).hom.app ZZ) ≫
      ((f.smallEtalePullback AddCommGrpCat.{u}).map isog.hom ≫ isof.hom) = 𝟙 ZX := by
    rw [Category.assoc, ← hhom]; exact isofg.inv_hom_id
  have hR : (isof.inv ≫ (f.smallEtalePullback AddCommGrpCat.{u}).map isog.inv) ≫
      ((f.smallEtalePullback AddCommGrpCat.{u}).map isog.hom ≫ isof.hom) = 𝟙 ZX := by
    rw [Category.assoc, ← Category.assoc ((f.smallEtalePullback _).map _),
      ← CategoryTheory.Functor.map_comp, isog.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp, isof.inv_hom_id]
  exact hL.trans hR.symm

private lemma smallEtaleGmCohomologyMap_comp_gm (f : X ⟶ Y) (g : Y ⟶ Z) :
    (smallEtalePullbackCompIso f g).hom.app Z.smallEtaleGm ≫
      ((f.smallEtalePullback AddCommGrpCat.{u}).map g.smallEtaleGmPullbackHom ≫
        f.smallEtaleGmPullbackHom) = (f ≫ g).smallEtaleGmPullbackHom := by
  have _ : ((f ≫ g).smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Z.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
    (f ≫ g).instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  have _ : (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  have _ : (g.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Z.smallEtaleTopology Y.smallEtaleTopology).IsRightAdjoint :=
    g.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  let adj₁ : (f ≫ g).smallEtalePullback AddCommGrpCat.{u} ⊣
      (f ≫ g).smallEtalePushforward AddCommGrpCat.{u} :=
    (f ≫ g).smallEtaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{u}
      Z.smallEtaleTopology X.smallEtaleTopology
  let adjf : f.smallEtalePullback AddCommGrpCat.{u} ⊣ f.smallEtalePushforward AddCommGrpCat.{u} :=
    f.smallEtaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology
  let adjg : g.smallEtalePullback AddCommGrpCat.{u} ⊣ g.smallEtalePushforward AddCommGrpCat.{u} :=
    g.smallEtaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{u}
      Z.smallEtaleTopology Y.smallEtaleTopology
  apply (adj₁.homEquiv Z.smallEtaleGm X.smallEtaleGm).injective
  have hRhs : adj₁.homEquiv Z.smallEtaleGm X.smallEtaleGm (f ≫ g).smallEtaleGmPullbackHom =
      (f ≫ g).smallEtaleGmPushforwardHom := by
    rw [smallEtaleGmPullbackHom, smallEtaleAdjunction_def]; exact Equiv.apply_symm_apply _ _
  have hgf : adjg.homEquiv Z.smallEtaleGm Y.smallEtaleGm g.smallEtaleGmPullbackHom =
      g.smallEtaleGmPushforwardHom := by
    rw [smallEtaleGmPullbackHom, smallEtaleAdjunction_def]; exact Equiv.apply_symm_apply _ _
  have hff : adjf.homEquiv Y.smallEtaleGm X.smallEtaleGm f.smallEtaleGmPullbackHom =
      f.smallEtaleGmPushforwardHom := by
    rw [smallEtaleGmPullbackHom, smallEtaleAdjunction_def]; exact Equiv.apply_symm_apply _ _
  change adj₁.homEquiv Z.smallEtaleGm X.smallEtaleGm
      (((conjugateIsoEquiv (adjg.comp adjf) adj₁).symm
        (smallEtalePushforwardCompIso f g)).hom.app Z.smallEtaleGm ≫
          ((f.smallEtalePullback AddCommGrpCat.{u}).map g.smallEtaleGmPullbackHom ≫
            f.smallEtaleGmPullbackHom)) = _
  rw [hRhs,
    conjugateIsoEquiv_symm_hom_comp adj₁ (adjg.comp adjf) (smallEtalePushforwardCompIso f g),
    Adjunction.comp_homEquiv, Equiv.trans_apply, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right, hff, hgf]
  apply Sheaf.hom_ext; apply NatTrans.ext; funext U; ext a
  change X.smallEtaleGm.obj.map ((localBaseChangeComp f g).hom.app U.unop).op
      (f.smallEtaleGmPushforwardHom.hom.app (op (g.smallEtaleBaseChange.obj U.unop))
        (g.smallEtaleGmPushforwardHom.hom.app U a)) =
    (f ≫ g).smallEtaleGmPushforwardHom.hom.app U a
  apply Additive.toMul.injective; apply Units.ext
  have hmap := congrArg Scheme.Hom.appTop (localBaseChangeComp_hom_app_left_comp_fst f g U.unop)
  simp only [Scheme.Hom.comp_appTop] at hmap
  exact congrArg (fun k ↦ k a.toMul.val) hmap

/-- Contravariant composition functoriality of `smallEtaleGmCohomologyMap` in every degree `n`. -/
@[simp, grind =] theorem smallEtaleGmCohomologyMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    (f ≫ g).smallEtaleGmCohomologyMap n =
      (f.smallEtaleGmCohomologyMap n).comp (g.smallEtaleGmCohomologyMap n) := by
  ext z
  rw [smallEtaleGmCohomologyMap_apply, AddMonoidHom.comp_apply, smallEtaleGmCohomologyMap_apply,
    smallEtaleGmCohomologyMap_apply, Sheaf.H.map_apply, smallEtaleCohomologyPullback_apply,
    ext_map_pullback_eq_of_natTrans (smallEtalePullbackCompIso f g).hom
      (smallEtaleGmCohomologyMap_comp_const f g) (smallEtaleGmCohomologyMap_comp_gm f g) n z,
    Ext.comp_mapExactFunctor, Sheaf.H.map_apply, smallEtaleCohomologyPullback_apply,
    Sheaf.H.map_apply, smallEtaleCohomologyPullback_apply]
  exact ext_mapExactFunctor_sandwich (f.smallEtalePullback AddCommGrpCat.{u})
    (g.smallEtalePullback AddCommGrpCat.{u}) f.smallEtaleConstantSheafComparison
    g.smallEtaleConstantSheafComparison g.smallEtaleGmPullbackHom f.smallEtaleGmPullbackHom n z

/-- Contravariant cohomological Brauer pullback `f^* : H^2(Y_ét, 𝔾_m) →+ H^2(X_ét, 𝔾_m)`. -/
noncomputable def etaleBrauerPullback : Y.EtaleBrauer →+ X.EtaleBrauer :=
  f.smallEtaleGmCohomologyMap 2

/-- Definitional unfolding of `etaleBrauerPullback`. -/
theorem etaleBrauerPullback_def : f.etaleBrauerPullback = f.smallEtaleGmCohomologyMap 2 := rfl

/-- Identity functoriality of `etaleBrauerPullback`. -/
@[simp, grind =] theorem etaleBrauerPullback_id (X : Scheme.{u}) :
    etaleBrauerPullback (𝟙 X) = AddMonoidHom.id X.EtaleBrauer := smallEtaleGmCohomologyMap_id X 2

/-- Elementwise identity law for `etaleBrauerPullback`. -/
theorem etaleBrauerPullback_id_apply (X : Scheme.{u}) (α : X.EtaleBrauer) :
    etaleBrauerPullback (𝟙 X) α = α := by rw [etaleBrauerPullback_id]; rfl

/-- Composition functoriality of `etaleBrauerPullback`. -/
@[simp, grind =] theorem etaleBrauerPullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).etaleBrauerPullback = f.etaleBrauerPullback.comp g.etaleBrauerPullback :=
  smallEtaleGmCohomologyMap_comp f g 2

/-- Elementwise composition law for `etaleBrauerPullback`. -/
theorem etaleBrauerPullback_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (γ : Z.EtaleBrauer) :
    (f ≫ g).etaleBrauerPullback γ = f.etaleBrauerPullback (g.etaleBrauerPullback γ) := by
  rw [etaleBrauerPullback_comp]; rfl

end Hom

section TwistedMorphism

variable {X Y Z : Scheme.{u}}

/-- The relative Brauer twisting class $f^*\beta - \alpha \in \mathrm{Br}'(X)$. -/
noncomputable def relativeTwistingClass (f : X ⟶ Y) (α : X.EtaleBrauer) (β : Y.EtaleBrauer) :
    X.EtaleBrauer := f.etaleBrauerPullback β - α

/-- Definitional unfolding of `relativeTwistingClass`. -/
theorem relativeTwistingClass_def (f : X ⟶ Y) (α : X.EtaleBrauer) (β : Y.EtaleBrauer) :
    relativeTwistingClass f α β = f.etaleBrauerPullback β - α := rfl

/-- `relativeTwistingClass` on the identity morphism equals `β - α`. -/
@[simp, grind =] theorem relativeTwistingClass_id (α β : X.EtaleBrauer) :
    relativeTwistingClass (𝟙 X) α β = β - α := by
  rw [relativeTwistingClass_def, Hom.etaleBrauerPullback_id_apply]

private lemma hom_sub_telescope {G₁ G₂ G₃ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [AddCommGroup G₃] (φ : G₂ →+ G₁) (ψ : G₃ →+ G₂) (α : G₁) (β : G₂) (γ : G₃) :
    φ (ψ γ) - α = φ (ψ γ - β) + (φ β - α) := by
  rw [map_sub, sub_add_sub_cancel]

/-- Cocycle addition formula for `relativeTwistingClass` along `f ≫ g`. -/
theorem relativeTwistingClass_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (α : X.EtaleBrauer) (β : Y.EtaleBrauer) (γ : Z.EtaleBrauer) :
    relativeTwistingClass (f ≫ g) α γ =
      f.etaleBrauerPullback (relativeTwistingClass g β γ) + relativeTwistingClass f α β := by
  rw [relativeTwistingClass_def, relativeTwistingClass_def, relativeTwistingClass_def,
    Hom.etaleBrauerPullback_comp_apply]
  exact hom_sub_telescope f.etaleBrauerPullback g.etaleBrauerPullback α β γ

/-- A morphism `f : X ⟶ Y` is *untwisted* relative to `(α, β)` if `f^* β = α`. -/
def IsUntwistedMorphism (f : X ⟶ Y) (α : X.EtaleBrauer) (β : Y.EtaleBrauer) : Prop :=
  f.etaleBrauerPullback β = α

/-- Definitional unfolding of `IsUntwistedMorphism`. -/
theorem isUntwistedMorphism_def (f : X ⟶ Y) (α : X.EtaleBrauer) (β : Y.EtaleBrauer) :
    IsUntwistedMorphism f α β ↔ f.etaleBrauerPullback β = α := Iff.rfl

/-- Characterization of `IsUntwistedMorphism` via vanishing of `relativeTwistingClass`. -/
@[simp, grind =] theorem isUntwistedMorphism_iff (f : X ⟶ Y) (α : X.EtaleBrauer)
    (β : Y.EtaleBrauer) : IsUntwistedMorphism f α β ↔ relativeTwistingClass f α β = 0 :=
  sub_eq_zero.symm

/-- The identity morphism on `(X, α)` is untwisted. -/
theorem isUntwistedMorphism_id (α : X.EtaleBrauer) : IsUntwistedMorphism (𝟙 X) α α :=
  Hom.etaleBrauerPullback_id_apply X α

/-- Composition of untwisted morphisms is untwisted. -/
theorem isUntwistedMorphism_comp {f : X ⟶ Y} {g : Y ⟶ Z}
    {α : X.EtaleBrauer} {β : Y.EtaleBrauer} {γ : Z.EtaleBrauer}
    (hf : IsUntwistedMorphism f α β) (hg : IsUntwistedMorphism g β γ) :
    IsUntwistedMorphism (f ≫ g) α γ := by
  rw [IsUntwistedMorphism, Hom.etaleBrauerPullback_comp_apply, hg, hf]

/-- A morphism `f : X ⟶ Y` is a twisted scheme isomorphism `(X, α) ≃ (Y, β)` if `IsIso f` and
`f^* β = α`. -/
def IsTwistedSchemeIso (f : X ⟶ Y) (α : X.EtaleBrauer) (β : Y.EtaleBrauer) : Prop :=
  IsIso f ∧ IsUntwistedMorphism f α β

/-- Definitional unfolding of `IsTwistedSchemeIso`. -/
theorem isTwistedSchemeIso_def (f : X ⟶ Y) (α : X.EtaleBrauer) (β : Y.EtaleBrauer) :
    IsTwistedSchemeIso f α β ↔ IsIso f ∧ IsUntwistedMorphism f α β := Iff.rfl

/-- Characterization of `IsTwistedSchemeIso`. -/
@[simp, grind =] theorem isTwistedSchemeIso_iff (f : X ⟶ Y) (α : X.EtaleBrauer)
    (β : Y.EtaleBrauer) :
    IsTwistedSchemeIso f α β ↔ IsIso f ∧ f.etaleBrauerPullback β = α := Iff.rfl

/-- The identity morphism is a twisted scheme isomorphism `(X, α) ≃ (X, α)`. -/
theorem isTwistedSchemeIso_id (α : X.EtaleBrauer) : IsTwistedSchemeIso (𝟙 X) α α :=
  ⟨inferInstance, isUntwistedMorphism_id α⟩

/-- Composition of twisted scheme isomorphisms is a twisted scheme isomorphism. -/
theorem isTwistedSchemeIso_comp {f : X ⟶ Y} {g : Y ⟶ Z}
    {α : X.EtaleBrauer} {β : Y.EtaleBrauer} {γ : Z.EtaleBrauer}
    (hf : IsTwistedSchemeIso f α β) (hg : IsTwistedSchemeIso g β γ) :
    IsTwistedSchemeIso (f ≫ g) α γ :=
  have := hf.1; have := hg.1; ⟨inferInstance, isUntwistedMorphism_comp hf.2 hg.2⟩

/-- The inverse of a twisted scheme isomorphism `(X, α) ≃ (Y, β)` is `(Y, β) ≃ (X, α)`. -/
theorem isTwistedSchemeIso_inv {f : X ⟶ Y} {α : X.EtaleBrauer} {β : Y.EtaleBrauer}
    (hf : IsTwistedSchemeIso f α β) :
    have _ := hf.1; IsTwistedSchemeIso (inv f) β α := by
  have _ := hf.1
  refine ⟨inferInstance, ?_⟩
  exact (congrArg (inv f).etaleBrauerPullback hf.2.symm).trans
    ((Hom.etaleBrauerPullback_comp_apply (inv f) f β).symm.trans
      ((congrArg (fun h : Y ⟶ Y ↦ h.etaleBrauerPullback β) (IsIso.inv_hom_id f)).trans
        (Hom.etaleBrauerPullback_id_apply Y β)))

/-- Positive `[Nontrivial]` witness for `IsTwistedSchemeIso` on `Spec (.of ℚ)`. -/
theorem isTwistedSchemeIso_id_specRat :
    Nontrivial Γ(Spec (.of ℚ), ⊤) ∧ IsTwistedSchemeIso (𝟙 (Spec (.of ℚ))) 0 0 :=
  ⟨(Scheme.ΓSpecIso (.of ℚ)).commRingCatIsoToRingEquiv.nontrivial, isTwistedSchemeIso_id 0⟩

/-- Negative witness: `Spec (.of ℚ) ⟶ Spec (.of ℤ)` fails `IsTwistedSchemeIso`. -/
theorem not_isTwistedSchemeIso_specRatToSpecInt :
    ¬ IsTwistedSchemeIso (Spec.map (CommRingCat.ofHom (Int.castRingHom ℚ))) 0 0 := by
  rintro ⟨hiso, -⟩
  have _ : IsIso (Scheme.Spec.map (CommRingCat.ofHom (Int.castRingHom ℚ)).op) := hiso
  have _ : IsIso (CommRingCat.ofHom (Int.castRingHom ℚ)).op :=
    isIso_of_fully_faithful Scheme.Spec (CommRingCat.ofHom (Int.castRingHom ℚ)).op
  have _ : IsIso (CommRingCat.ofHom (Int.castRingHom ℚ)) := isIso_of_op _
  obtain ⟨n, hn⟩ := (ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom (Int.castRingHom ℚ))).2
    (1 / 2 : ℚ)
  have h2 : (2 * n : ℤ) = 1 := by
    have : ((2 * n : ℤ) : ℚ) = (1 : ℚ) := by push_cast; linarith [show (n : ℚ) = 1 / 2 from hn]
    exact_mod_cast this
  omega

/-- Negative witness: distinct Brauer classes are not related by `𝟙 X`. -/
theorem not_isUntwistedMorphism_id_of_ne {α β : X.EtaleBrauer} (hne : α ≠ β) :
    ¬ IsUntwistedMorphism (𝟙 X) α β := by
  rw [IsUntwistedMorphism, Hom.etaleBrauerPullback_id_apply]; exact hne.symm

end TwistedMorphism

end Scheme

section TorsionSubgroups

/-- Subgroup of elements of an additive abelian group `G` of finite additive order coprime to `p`.
-/
def primeToExpCharSubgroup (p : ℕ) (G : Type*) [AddCommGroup G] : AddSubgroup G where
  carrier := {g : G | ∃ n : ℕ, 0 < n ∧ Nat.Coprime n p ∧ n • g = 0}
  zero_mem' := ⟨1, Nat.one_pos, Nat.coprime_one_left p, smul_zero 1⟩
  add_mem' := by
    rintro a b ⟨m, hm_pos, hm_cop, hma⟩ ⟨n, hn_pos, hn_cop, hnb⟩
    refine ⟨m * n, Nat.mul_pos hm_pos hn_pos, hm_cop.mul_left hn_cop, ?_⟩
    rw [smul_add, mul_nsmul, hma, smul_zero, zero_add, mul_comm m n, mul_nsmul, hnb, smul_zero]
  neg_mem' := fun ⟨n, hpos, hcop, hna⟩ ↦ ⟨n, hpos, hcop, by rw [smul_neg, hna, neg_zero]⟩

/-- Membership characterization for `primeToExpCharSubgroup`. -/
@[simp, grind =] theorem mem_primeToExpCharSubgroup_iff {p : ℕ} {G : Type*} [AddCommGroup G]
    {g : G} : g ∈ primeToExpCharSubgroup p G ↔ ∃ n : ℕ, 0 < n ∧ Nat.Coprime n p ∧ n • g = 0 :=
  Iff.rfl

/-- Characterization of `primeToExpCharSubgroup p G` via `IsOfFinAddOrder` and `addOrderOf`. -/
theorem mem_primeToExpCharSubgroup_iff_addOrderOf {p : ℕ} {G : Type*} [AddCommGroup G] {g : G} :
    g ∈ primeToExpCharSubgroup p G ↔ IsOfFinAddOrder g ∧ Nat.Coprime (addOrderOf g) p :=
  ⟨fun ⟨n, hpos, hcop, hng⟩ ↦
      ⟨isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hpos, hng⟩,
        hcop.coprime_dvd_left (addOrderOf_dvd_of_nsmul_eq_zero hng)⟩,
    fun ⟨hfin, hcop⟩ ↦
      ⟨addOrderOf g, addOrderOf_pos_iff.mpr hfin, hcop, addOrderOf_nsmul_eq_zero g⟩⟩

/-- Additive homomorphisms preserve `primeToExpCharSubgroup`. -/
theorem map_mem_primeToExpCharSubgroup {p : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) {g : G} (hg : g ∈ primeToExpCharSubgroup p G) :
    f g ∈ primeToExpCharSubgroup p H := by
  obtain ⟨n, hpos, hcop, hng⟩ := hg
  exact ⟨n, hpos, hcop, by rw [← map_nsmul, hng, map_zero]⟩

/-- Induced additive homomorphism on prime-to-`p` torsion subgroups. -/
def primeToExpCharSubgroupMap (p : ℕ) {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) : primeToExpCharSubgroup p G →+ primeToExpCharSubgroup p H where
  toFun g := ⟨f g.1, map_mem_primeToExpCharSubgroup f g.2⟩
  map_zero' := Subtype.ext (map_zero f)
  map_add' a b := Subtype.ext (map_add f a.1 b.1)

/-- Definitional unfolding of `primeToExpCharSubgroupMap`. -/
theorem primeToExpCharSubgroupMap_def (p : ℕ) {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (g : primeToExpCharSubgroup p G) :
    primeToExpCharSubgroupMap p f g = ⟨f g.1, map_mem_primeToExpCharSubgroup f g.2⟩ := rfl

/-- Underlying value of `primeToExpCharSubgroupMap`. -/
@[simp, grind =] theorem coe_primeToExpCharSubgroupMap (p : ℕ) {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] (f : G →+ H) (g : primeToExpCharSubgroup p G) :
    (primeToExpCharSubgroupMap p f g : H) = f g := rfl

/-- Identity functoriality of `primeToExpCharSubgroupMap`. -/
@[simp, grind =] theorem primeToExpCharSubgroupMap_id (p : ℕ) (G : Type*) [AddCommGroup G] :
    primeToExpCharSubgroupMap p (AddMonoidHom.id G) =
      AddMonoidHom.id (primeToExpCharSubgroup p G) := by ext; rfl

/-- Composition functoriality of `primeToExpCharSubgroupMap`. -/
@[simp, grind =] theorem primeToExpCharSubgroupMap_comp (p : ℕ) {G H K : Type*}
    [AddCommGroup G] [AddCommGroup H] [AddCommGroup K] (g : H →+ K) (f : G →+ H) :
    primeToExpCharSubgroupMap p (g.comp f) =
      (primeToExpCharSubgroupMap p g).comp (primeToExpCharSubgroupMap p f) := by ext; rfl

/-- Positive and negative `[Nontrivial]` witnesses for `primeToExpCharSubgroup 2 (ZMod 6)`. -/
theorem primeToExpCharSubgroup_two_zmod6_witness :
    (2 : ZMod 6) ∈ primeToExpCharSubgroup 2 (ZMod 6) ∧
      (3 : ZMod 6) ∉ primeToExpCharSubgroup 2 (ZMod 6) := by
  refine ⟨⟨3, by decide, by decide, by decide⟩, ?_⟩
  rintro ⟨n, -, hcop, hzero⟩
  have hdvd : (6 : ℕ) ∣ n * 3 :=
    (ZMod.natCast_eq_zero_iff (n * 3) 6).mp (by simpa [nsmul_eq_mul] using hzero)
  have h2 : 2 ∣ Nat.gcd n 2 := Nat.dvd_gcd (by omega) dvd_rfl
  rw [hcop.gcd_eq_one] at h2; exact absurd h2 (by decide)

/-- The `n`-torsion subgroup `{g ∈ G | n • g = 0}` of an additive abelian group `G`. -/
def nTorsionSubgroup (n : ℕ) (G : Type*) [AddCommGroup G] : AddSubgroup G where
  carrier := {g : G | n • g = 0}
  zero_mem' := smul_zero n
  add_mem' := fun {a b} (ha : n • a = 0) (hb : n • b = 0) ↦ by
    change n • (a + b) = 0; rw [smul_add, ha, hb, add_zero]
  neg_mem' := fun {a} (ha : n • a = 0) ↦ by
    change n • (-a) = 0; rw [smul_neg, ha, neg_zero]

/-- Membership characterization for `nTorsionSubgroup`. -/
@[simp, grind =] theorem mem_nTorsionSubgroup_iff {n : ℕ} {G : Type*} [AddCommGroup G] {g : G} :
    g ∈ nTorsionSubgroup n G ↔ n • g = 0 := Iff.rfl

/-- Additive homomorphisms preserve `nTorsionSubgroup`. -/
theorem map_mem_nTorsionSubgroup {n : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) {g : G} (hg : g ∈ nTorsionSubgroup n G) : f g ∈ nTorsionSubgroup n H := by
  rw [mem_nTorsionSubgroup_iff, ← map_nsmul, mem_nTorsionSubgroup_iff.mp hg, map_zero]

/-- Induced additive homomorphism on `n`-torsion subgroups. -/
def nTorsionSubgroupMap (n : ℕ) {G H : Type*} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) :
    nTorsionSubgroup n G →+ nTorsionSubgroup n H where
  toFun g := ⟨f g.1, map_mem_nTorsionSubgroup f g.2⟩
  map_zero' := Subtype.ext (map_zero f)
  map_add' a b := Subtype.ext (map_add f a.1 b.1)

/-- Definitional unfolding of `nTorsionSubgroupMap`. -/
theorem nTorsionSubgroupMap_def (n : ℕ) {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (g : nTorsionSubgroup n G) :
    nTorsionSubgroupMap n f g = ⟨f g.1, map_mem_nTorsionSubgroup f g.2⟩ := rfl

/-- Underlying value of `nTorsionSubgroupMap`. -/
@[simp, grind =] theorem coe_nTorsionSubgroupMap (n : ℕ) {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] (f : G →+ H) (g : nTorsionSubgroup n G) :
    (nTorsionSubgroupMap n f g : H) = f g := rfl

/-- Identity functoriality of `nTorsionSubgroupMap`. -/
@[simp, grind =] theorem nTorsionSubgroupMap_id (n : ℕ) (G : Type*) [AddCommGroup G] :
    nTorsionSubgroupMap n (AddMonoidHom.id G) = AddMonoidHom.id (nTorsionSubgroup n G) := by
  ext; rfl

/-- Composition functoriality of `nTorsionSubgroupMap`. -/
@[simp, grind =] theorem nTorsionSubgroupMap_comp (n : ℕ) {G H K : Type*}
    [AddCommGroup G] [AddCommGroup H] [AddCommGroup K] (g : H →+ K) (f : G →+ H) :
    nTorsionSubgroupMap n (g.comp f) =
      (nTorsionSubgroupMap n g).comp (nTorsionSubgroupMap n f) := by ext; rfl

/-- Every `n`-torsion element with `0 < n` and `Nat.Coprime n p` lies in
`primeToExpCharSubgroup p G`. -/
theorem nTorsionSubgroup_le_primeToExpCharSubgroup {n p : ℕ} (hn : 0 < n) (hcop : Nat.Coprime n p)
    (G : Type*) [AddCommGroup G] : nTorsionSubgroup n G ≤ primeToExpCharSubgroup p G :=
  fun _ hg ↦ ⟨n, hn, hcop, mem_nTorsionSubgroup_iff.mp hg⟩

/-- Positive and negative `[Nontrivial]` witnesses for `nTorsionSubgroup 3 (ZMod 6)`. -/
theorem nTorsionSubgroup_three_zmod6_witness :
    (2 : ZMod 6) ∈ nTorsionSubgroup 3 (ZMod 6) ∧ (3 : ZMod 6) ∉ nTorsionSubgroup 3 (ZMod 6) :=
  ⟨by rw [mem_nTorsionSubgroup_iff]; decide, by rw [mem_nTorsionSubgroup_iff]; decide⟩

end TorsionSubgroups

namespace Scheme.Hom

variable {X Y Z : Scheme.{u}}

/-- Induced contravariant pullback on prime-to-`p` torsion subgroups of cohomological Brauer
groups. -/
noncomputable def etaleBrauerPrimeToExpCharPullback (p : ℕ) (f : X ⟶ Y) :
    primeToExpCharSubgroup p Y.EtaleBrauer →+ primeToExpCharSubgroup p X.EtaleBrauer :=
  primeToExpCharSubgroupMap p f.etaleBrauerPullback

/-- Definitional unfolding of `etaleBrauerPrimeToExpCharPullback`. -/
theorem etaleBrauerPrimeToExpCharPullback_def (p : ℕ) (f : X ⟶ Y) :
    f.etaleBrauerPrimeToExpCharPullback p = primeToExpCharSubgroupMap p f.etaleBrauerPullback :=
  rfl

/-- Underlying Brauer pullback value of `etaleBrauerPrimeToExpCharPullback`. -/
@[simp, grind =] theorem coe_etaleBrauerPrimeToExpCharPullback (p : ℕ) (f : X ⟶ Y)
    (β : primeToExpCharSubgroup p Y.EtaleBrauer) :
    (f.etaleBrauerPrimeToExpCharPullback p β : X.EtaleBrauer) = f.etaleBrauerPullback β := rfl

/-- Identity functoriality of `etaleBrauerPrimeToExpCharPullback`. -/
@[simp, grind =] theorem etaleBrauerPrimeToExpCharPullback_id (p : ℕ) (X : Scheme.{u}) :
    etaleBrauerPrimeToExpCharPullback p (𝟙 X) =
      AddMonoidHom.id (primeToExpCharSubgroup p X.EtaleBrauer) := by
  rw [etaleBrauerPrimeToExpCharPullback_def, etaleBrauerPullback_id, primeToExpCharSubgroupMap_id]

/-- Composition functoriality of `etaleBrauerPrimeToExpCharPullback`. -/
@[simp, grind =] theorem etaleBrauerPrimeToExpCharPullback_comp (p : ℕ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).etaleBrauerPrimeToExpCharPullback p =
      (f.etaleBrauerPrimeToExpCharPullback p).comp (g.etaleBrauerPrimeToExpCharPullback p) := by
  rw [etaleBrauerPrimeToExpCharPullback_def, etaleBrauerPrimeToExpCharPullback_def,
    etaleBrauerPrimeToExpCharPullback_def, etaleBrauerPullback_comp,
    primeToExpCharSubgroupMap_comp]

end Scheme.Hom

/-! ### 2. Pure-Weight Comodules for Diagonalizable Groups `D(X)` & Determinant Weight Laws -/

/-- A right `R[X]`-comodule `M` has *pure weight `a : X`* if `Comodule.weightSpace R X M a = ⊤`. -/
def IsPureWeight (R : Type u) (X : Type v) (M : Type w) [CommSemiring R]
    [AddCommMonoid M] [Module R M] [Comodule R (MonoidAlgebra R X) M] (a : X) : Prop :=
  Comodule.weightSpace R X M a = ⊤

section PureWeightBasic

variable {R : Type u} {X : Type v} {M : Type w}
variable [CommSemiring R] [AddCommMonoid M] [Module R M] [Comodule R (MonoidAlgebra R X) M]

/-- Definitional unfolding of `IsPureWeight`. -/
theorem isPureWeight_def {a : X} : IsPureWeight R X M a ↔ Comodule.weightSpace R X M a = ⊤ :=
  Iff.rfl

/-- Pointwise coaction characterization of pure weight `a`. -/
@[simp, grind =] theorem isPureWeight_iff_coaction_eq {a : X} :
    IsPureWeight R X M a ↔
      ∀ v : M, Comodule.coact (R := R) (C := MonoidAlgebra R X) v =
        v ⊗ₜ[R] MonoidAlgebra.single a (1 : R) := by
  rw [IsPureWeight, Submodule.eq_top_iff']; simp [Comodule.mem_weightSpace]

/-- Characterization of pure weight `a` by vanishing of all off-`a` weight spaces. -/
theorem isPureWeight_iff_forall_ne_eq_bot {a : X} :
    IsPureWeight R X M a ↔ ∀ b : X, b ≠ a → Comodule.weightSpace R X M b = ⊥ := by
  constructor
  · intro h b hne; rw [Submodule.eq_bot_iff]
    exact fun v hv ↦ (Comodule.weightProj_of_mem hv).symm.trans
      (Comodule.weightProj_of_mem_of_ne hne (h ▸ Submodule.mem_top))
  · intro h; refine top_unique ?_; rw [← Comodule.iSup_weightSpace_eq_top R X M]
    refine iSup_le fun b ↦ ?_
    by_cases hba : b = a
    · subst hba; exact le_rfl
    · rw [h b hba]; exact bot_le

/-- A nontrivial pure-weight comodule has a unique weight. -/
theorem isPureWeight_unique [Nontrivial M] {a b : X}
    (ha : IsPureWeight R X M a) (hb : IsPureWeight R X M b) : a = b := by
  by_contra hne
  have hbot : Comodule.weightSpace R X M b = ⊥ :=
    (isPureWeight_iff_forall_ne_eq_bot.mp ha) b (Ne.symm hne)
  rw [hb] at hbot
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  exact hv ((Submodule.mem_bot R).mp (hbot ▸ Submodule.mem_top))

end PureWeightBasic

/-- Canonical pure weight-`a` right `R[X]`-comodule structure `v ↦ v ⊗ single a 1` on `M`. -/
@[instance_reducible]
noncomputable def pureWeightComoduleStructure (R : Type u) [CommSemiring R] {X : Type v} (a : X)
    (M : Type w) [AddCommMonoid M] [Module R M] : Comodule R (MonoidAlgebra R X) M where
  coact := (TensorProduct.mk R M (MonoidAlgebra R X)).flip (MonoidAlgebra.single a (1 : R))
  coassoc := by
    ext v; simp [(MonoidAlgebra.isGroupLikeElem_single_one (R := R) a).comul_eq_tmul_self]
  lTensor_counit_comp_coact := by
    ext v; simp [(MonoidAlgebra.isGroupLikeElem_single_one (R := R) a).counit_eq_one]

/-- Evaluation of the coaction of `pureWeightComoduleStructure`. -/
@[simp] theorem pureWeightComoduleStructure_coact_apply (R : Type u) [CommSemiring R]
    {X : Type v} (a : X) (M : Type w) [AddCommMonoid M] [Module R M] (v : M) :
    (pureWeightComoduleStructure R a M).coact v = v ⊗ₜ[R] MonoidAlgebra.single a (1 : R) := rfl

/-- `pureWeightComoduleStructure R a M` has pure weight `a`. -/
theorem isPureWeight_pureWeightComoduleStructure (R : Type u) [CommSemiring R] {X : Type v} (a : X)
    (M : Type w) [AddCommMonoid M] [Module R M] :
    @IsPureWeight R X M _ _ _ (pureWeightComoduleStructure R a M) a :=
  (@isPureWeight_iff_coaction_eq R X M _ _ _ (pureWeightComoduleStructure R a M) a).mpr fun _ ↦ rfl

section ClosureProperties

attribute [local instance] Subcomodule.instComodule Subcomodule.instComoduleQuotient
  Comodule.Prod Comodule.tensor Comodule.dual Comodule.exteriorPower

variable {R : Type u} {X : Type v}

/-- Every subcomodule of a pure weight-`a` comodule has pure weight `a`. -/
theorem isPureWeight_subcomodule [CommSemiring R] {M : Type w} [AddCommMonoid M] [Module R M]
    [Comodule R (MonoidAlgebra R X) M] {a : X} (hM : IsPureWeight R X M a)
    (N : Subcomodule R (MonoidAlgebra R X) M) : IsPureWeight R X N a := by
  rw [isPureWeight_iff_coaction_eq]; intro v
  refine (Comodule.tensorCoeffEquiv R X N).injective (Finsupp.ext fun x ↦ Subtype.ext ?_)
  have h1 : (Comodule.tensorCoeffEquiv R X N
      (Comodule.coact (R := R) (C := MonoidAlgebra R X) v) x : M) =
      Comodule.weightProj R X M x v.1 := by
    simpa [Comodule.weightProj_apply] using (Subcomodule.subtype N).map_weightProj x v
  rw [h1]; classical
  simp only [Comodule.tensorCoeffEquiv_tmul, Finsupp.mapRange_apply, MonoidAlgebra.coeff_single]
  by_cases hxa : x = a
  · subst hxa; simp [Comodule.weightProj_of_mem (hM ▸ Submodule.mem_top)]
  · simp [hxa, Comodule.weightProj_of_mem_of_ne hxa (hM ▸ Submodule.mem_top)]

/-- Every quotient of a pure weight-`a` comodule has pure weight `a`. -/
theorem isPureWeight_quotient [CommRing R] {M : Type w} [AddCommGroup M] [Module R M]
    [Comodule R (MonoidAlgebra R X) M] {a : X} (hM : IsPureWeight R X M a)
    (N : Subcomodule R (MonoidAlgebra R X) M) : IsPureWeight R X (M ⧸ N.toSubmodule) a := by
  rw [isPureWeight_iff_coaction_eq]; intro q
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N.toSubmodule q
  change N.quotientCoact (Submodule.Quotient.mk m) = _
  rw [Subcomodule.quotientCoact_mk, isPureWeight_iff_coaction_eq.mp hM m, TensorProduct.map_tmul]
  rfl

/-- Direct sums (products) of pure weight-`a` comodules have pure weight `a`. -/
theorem isPureWeight_prod [CommSemiring R] {M N : Type*} [AddCommMonoid M] [Module R M]
    [Comodule R (MonoidAlgebra R X) M] [AddCommMonoid N] [Module R N]
    [Comodule R (MonoidAlgebra R X) N] {a : X}
    (hM : IsPureWeight R X M a) (hN : IsPureWeight R X N a) : IsPureWeight R X (M × N) a := by
  rw [isPureWeight_iff_coaction_eq]; rintro ⟨m, n⟩
  change Comodule.prodCoact (R := R) (C := MonoidAlgebra R X) (m, n) = _
  rw [Comodule.prodCoact_apply, isPureWeight_iff_coaction_eq.mp hM m,
    isPureWeight_iff_coaction_eq.mp hN n, TensorProduct.map_tmul, TensorProduct.map_tmul,
    ← TensorProduct.add_tmul]
  simp

/-- Tensor products of pure weight-`a` and weight-`b` comodules have pure weight `a * b`. -/
theorem isPureWeight_tensor [CommSemiring R] [Monoid X] {M N : Type*} [AddCommMonoid M]
    [Module R M] [Comodule R (MonoidAlgebra R X) M] [AddCommMonoid N] [Module R N]
    [Comodule R (MonoidAlgebra R X) N] {a b : X}
    (hM : IsPureWeight R X M a) (hN : IsPureWeight R X N b) :
    IsPureWeight R X (M ⊗[R] N) (a * b) := by
  rw [IsPureWeight, Submodule.eq_top_iff']; intro t
  induction t using TensorProduct.inductionOn with
  | tmul m n =>
    exact Comodule.tmul_mem_weightSpace_tensor (hM ▸ Submodule.mem_top) (hN ▸ Submodule.mem_top)
  | add _ _ hx hy => exact add_mem hx hy

/-- Duals of finite projective pure weight-`a` comodules over `R[X]` have pure weight `a⁻¹`. -/
theorem isPureWeight_dual [CommSemiring R] [Group X] {M : Type*} [AddCommMonoid M] [Module R M]
    [Comodule R (MonoidAlgebra R X) M] [Module.Finite R M] [Module.Projective R M] {a : X}
    (hM : IsPureWeight R X M a) : IsPureWeight R X (Module.Dual R M) a⁻¹ := by
  rw [IsPureWeight, Submodule.eq_top_iff']; intro φ
  rw [Comodule.mem_weightSpace_dual_iff, inv_inv]; intro h hne v hv
  rw [(isPureWeight_iff_forall_ne_eq_bot.mp hM) h hne, Submodule.mem_bot] at hv; rw [hv, map_zero]

/-- **Exterior-power weight law**: `⋀[R]^d M` of a pure weight-`a` comodule has weight `a ^ d`. -/
theorem isPureWeight_exteriorPower [CommRing R] [CommMonoid X] {M : Type*} [AddCommGroup M]
    [Module R M] [Comodule R (MonoidAlgebra R X) M] {a : X}
    (hM : IsPureWeight R X M a) (d : ℕ) : IsPureWeight R X (⋀[R]^d M) (a ^ d) := by
  rw [IsPureWeight, eq_top_iff, ← exteriorPower.ιMulti_span R d M, Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  rw [SetLike.mem_coe, Comodule.mem_weightSpace]
  apply DirectSum.subtype_rTensor_injective (fun i : ℕ ↦ ⋀[R]^i M) (MonoidAlgebra R X) d
  rw [Comodule.exteriorPower_coact, Comodule.subtype_rTensor_exteriorPowerCoact,
    LinearMap.rTensor_tmul, Submodule.subtype_apply, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_apply, map_list_prod]
  have hprod : ∀ l : List M,
      (l.map fun m ↦ Comodule.exteriorAlgebraCoact R (MonoidAlgebra R X) M
        (ExteriorAlgebra.ι R m)).prod =
      (l.map (ExteriorAlgebra.ι R)).prod ⊗ₜ[R] ((MonoidAlgebra.single a (1 : R)) ^ l.length) := by
    intro l; induction l with
    | nil => simp [Algebra.TensorProduct.one_def]
    | cons m ms ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.length_cons,
        Comodule.exteriorAlgebraCoact_ι, isPureWeight_iff_coaction_eq.mp hM m,
        LinearMap.rTensor_tmul, ih, pow_succ']
      exact Algebra.TensorProduct.tmul_mul_tmul (R := R) (A := ExteriorAlgebra R M)
        (B := MonoidAlgebra R X) _ _ _ _
  have hmap := hprod (List.ofFn v)
  rw [List.length_ofFn, MonoidAlgebra.single_pow, one_pow] at hmap
  simpa only [List.map_ofFn, Function.comp_def] using hmap

/-- **Determinant weight law**: for a basis `b : Fin d → V` of a pure weight-`a` comodule `V`,
`det (coefficientMatrix b) = MonoidAlgebra.single (a ^ d) 1`. -/
theorem det_coefficientMatrix_eq_single_pow [CommRing R] [CommMonoid X] {V : Type*}
    [AddCommGroup V] [Module R V] [Comodule R (MonoidAlgebra R X) V]
    {a : X} (hV : IsPureWeight R X V a) {d : ℕ} (b : Module.Basis (Fin d) R V) :
    (Comodule.coefficientMatrix (C := MonoidAlgebra R X) b).det =
      MonoidAlgebra.single (a ^ d) (1 : R) := by
  simpa using DiagonalizableGroup.map_det_coefficientMatrix_of_forall_mem_weightSpace
    (BialgHom.id R (MonoidAlgebra R X))
    (fun w ↦ by
      rw [DiagonalizableGroup.mem_weightSpace, isPureWeight_iff_coaction_eq.mp hV w,
        TensorProduct.map_tmul]
      rfl) b

/-- **Alternating-map determinant weight law**: scaling inputs of `f : AlternatingMap R V M (Fin d)`
by `g (single a 1)` multiplies `f` by `g (single (a ^ d) 1)`. -/
theorem detWeight_alternating_eq_pow [CommRing R] [Monoid X] {V M : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M]
    (g : MonoidAlgebra R X →ₐ[R] R) (a : X) {d : ℕ}
    (f : AlternatingMap R V M (Fin d)) (v : Fin d → V) :
    f (fun i ↦ g (MonoidAlgebra.single a (1 : R)) • v i) =
      g (MonoidAlgebra.single (a ^ d) (1 : R)) • f v := by
  rw [AlternatingMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← map_pow, MonoidAlgebra.single_pow, one_pow]

/-- **Graded complex determinant weight law**:
`∏ i ∈ s, (a ^ d i) ^ ((-1)^i) = a ^ (∑ i ∈ s, (-1)^i * d i)`. -/
theorem prod_detWeight_eq_zpow {X : Type*} [CommGroup X] (a : X) (s : Finset ℤ) (d : ℤ → ℕ) :
    ∏ i ∈ s, (a ^ d i) ^ (((-1 : ℤˣ) ^ i : ℤˣ) : ℤ) =
      a ^ (∑ i ∈ s, (((-1 : ℤˣ) ^ i : ℤˣ) : ℤ) * (d i : ℤ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add, ih,
      ← zpow_natCast a (d i), ← zpow_mul, mul_comm (d i : ℤ)]

/-- Positive and negative `[Nontrivial]` witnesses for `IsPureWeight` on `ℤ[Multiplicative ℤ]`. -/
theorem isPureWeight_witness_int {a b : Multiplicative ℤ} (hne : a ≠ b) :
    @IsPureWeight ℤ (Multiplicative ℤ) ℤ _ _ _ (pureWeightComoduleStructure ℤ a ℤ) a ∧
      ¬ @IsPureWeight ℤ (Multiplicative ℤ) ℤ _ _ _ (pureWeightComoduleStructure ℤ a ℤ) b := by
  have ha := isPureWeight_pureWeightComoduleStructure ℤ a ℤ
  exact ⟨ha, fun hb ↦ hne (@isPureWeight_unique _ _ _ _ _ _ (pureWeightComoduleStructure ℤ a ℤ)
    inferInstance _ _ ha hb)⟩

end ClosureProperties

/-! ### 3. Giraud Character Contraction and Pure-Weight Abelian & Derived Equivalences -/

/-- Object property selecting pure weight-`a` comodules in `ComoduleCat R (MonoidAlgebra R X)`. -/
def isPureWeightProperty (R : Type u) [CommRing R] (X : Type v) (a : X) :
    ObjectProperty (ComoduleCat.{u, max u v, w} R (MonoidAlgebra R X)) :=
  fun M ↦ IsPureWeight R X M a

/-- Full subcategory of right `R[X]`-comodules of pure weight `a`. -/
abbrev PureWeightComodule (R : Type u) [CommRing R] (X : Type v) (a : X) :=
  (isPureWeightProperty.{u, v, w} R X a).FullSubcategory

/-- Any `R`-linear equivalence between pure weight-`a` comodules upgrades to an isomorphism in
`PureWeightComodule R X a`. -/
noncomputable def pureWeightIsoOfLinearEquiv {R : Type u} [CommRing R] {X : Type v} {a : X}
    {M N : PureWeightComodule.{u, v, w} R X a} (e : (M.obj : Type w) ≃ₗ[R] (N.obj : Type w)) :
    M ≅ N where
  hom := ObjectProperty.homMk
    { toLinearMap := e.toLinearMap
      map_coact := by
        ext m; simp only [LinearMap.comp_apply, isPureWeight_iff_coaction_eq.mp M.property m,
          TensorProduct.map_tmul, LinearMap.id_apply]
        exact (isPureWeight_iff_coaction_eq.mp N.property (e m)).symm }
  inv := ObjectProperty.homMk
    { toLinearMap := e.symm.toLinearMap
      map_coact := by
        ext n; simp only [LinearMap.comp_apply, isPureWeight_iff_coaction_eq.mp N.property n,
          TensorProduct.map_tmul, LinearMap.id_apply]
        exact (isPureWeight_iff_coaction_eq.mp M.property (e.symm n)).symm }
  hom_inv_id := by ext m; exact e.symm_apply_apply m
  inv_hom_id := by ext n; exact e.apply_symm_apply n

section AbelianEquiv

variable (R : Type u) [CommRing R] (X : Type v) (a : X)

/-- Forgetful functor `PureWeightComodule R X a ⥤ ModuleCat R`. -/
noncomputable def pureWeightComoduleForget :
    PureWeightComodule.{u, v, w} R X a ⥤ ModuleCat.{w} R where
  obj M := @ModuleCat.of R _ M.obj (Module.addCommMonoidToAddCommGroup R) _
  map {M N} f := @ModuleCat.ofHom R _ M.obj N.obj (Module.addCommMonoidToAddCommGroup R) _
    (Module.addCommMonoidToAddCommGroup R) _ f.hom.toLinearMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Canonical functor `ModuleCat R ⥤ PureWeightComodule R X a` equipping `M` with `v ↦ v ⊗ a`. -/
noncomputable def pureWeightComoduleOfModule :
    ModuleCat.{w} R ⥤ PureWeightComodule.{u, v, w} R X a where
  obj M :=
    let _ : Comodule R (MonoidAlgebra R X) M := pureWeightComoduleStructure R a M
    ⟨ComoduleCat.of R (MonoidAlgebra R X) M, isPureWeight_pureWeightComoduleStructure R a M⟩
  map {M N} f :=
    let _ : Comodule R (MonoidAlgebra R X) M := pureWeightComoduleStructure R a M
    let _ : Comodule R (MonoidAlgebra R X) N := pureWeightComoduleStructure R a N
    ObjectProperty.homMk
      (X := ⟨ComoduleCat.of R (MonoidAlgebra R X) M,
        isPureWeight_pureWeightComoduleStructure R a M⟩)
      (Y := ⟨ComoduleCat.of R (MonoidAlgebra R X) N,
        isPureWeight_pureWeightComoduleStructure R a N⟩)
      ({ toLinearMap := f.hom
         map_coact := by
           ext m
           change TensorProduct.map f.hom LinearMap.id (m ⊗ₜ[R] MonoidAlgebra.single a (1 : R)) =
             f.hom m ⊗ₜ[R] MonoidAlgebra.single a (1 : R)
           simp } : Comodule.Hom R (MonoidAlgebra R X) M N)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Canonical equivalence `PureWeightComodule R X a ≌ ModuleCat R`. -/
noncomputable def pureWeightComoduleEquivModuleCat :
    PureWeightComodule.{u, v, w} R X a ≌ ModuleCat.{w} R where
  functor := pureWeightComoduleForget R X a
  inverse := pureWeightComoduleOfModule R X a
  unitIso := NatIso.ofComponents (fun _ ↦ pureWeightIsoOfLinearEquiv (LinearEquiv.refl R _))
    (fun _ ↦ by ext; rfl)
  counitIso := NatIso.ofComponents (fun _ ↦ LinearEquiv.toModuleIso (LinearEquiv.refl R _))
    (fun _ ↦ by ext; rfl)
  functor_unitIso_comp _ := by ext; rfl

/-- `PureWeightComodule R X a` is preadditive. -/
noncomputable instance instPreadditivePureWeightComodule :
    Preadditive (PureWeightComodule.{u, v, w} R X a) :=
  Preadditive.ofFullyFaithful (isPureWeightProperty.{u, v, w} R X a).fullyFaithfulι

/-- `pureWeightComoduleForget R X a` is additive. -/
noncomputable instance instAdditivePureWeightComoduleForget :
    (pureWeightComoduleForget.{u, v, w} R X a).Additive where map_add {_ _ _ _} := rfl

/-- `PureWeightComodule R X a` has finite products. -/
noncomputable instance instHasFiniteProductsPureWeightComodule :
    HasFiniteProducts (PureWeightComodule.{u, v, w} R X a) :=
  ⟨fun _ ↦
    Adjunction.hasLimitsOfShape_of_equivalence (pureWeightComoduleEquivModuleCat R X a).functor⟩

/-- `PureWeightComodule R X a` is an abelian category. -/
noncomputable instance instAbelianPureWeightComodule :
    Abelian (PureWeightComodule.{u, v, w} R X a) :=
  abelianOfEquivalence (pureWeightComoduleEquivModuleCat R X a).functor

/-- Standard `HasDerivedCategory` instance for `PureWeightComodule R X a`. -/
noncomputable instance instHasDerivedCategoryPureWeightComodule :
    HasDerivedCategory (PureWeightComodule.{u, v, w} R X a) :=
  HasDerivedCategory.standard (PureWeightComodule.{u, v, w} R X a)

end AbelianEquiv

section Contraction

variable (R : Type u) [CommRing R] {X : Type v} [CommGroup X]

/-- Character-group map `c ↦ (i c, j c)` dual to Giraud contraction `σ_{(i,j)} : G × G → G`. -/
def giraudCharacterHom (i j : X →* X) : X →* X × X := i.prod j

/-- Evaluation of `giraudCharacterHom`. -/
@[simp, grind =] theorem giraudCharacterHom_apply (i j : X →* X) (c : X) :
    giraudCharacterHom i j c = (i c, j c) := rfl

/-- Corestriction along `giraudCharacterHom i j` maps pure weight `c` to `(i c, j c)`. -/
theorem isPureWeight_corestrict_giraudCharacterHom (i j : X →* X) {c : X}
    {M : Type w} [AddCommMonoid M] [Module R M] [Comodule R (MonoidAlgebra R X) M]
    (hM : IsPureWeight R X M c) :
    @IsPureWeight R (X × X) M _ _ _
      (Comodule.Corestrict (MonoidAlgebra.mapDomainBialgHom R (giraudCharacterHom i j)).toCoalgHom)
      (i c, j c) := by
  let π := (MonoidAlgebra.mapDomainBialgHom R (giraudCharacterHom i j)).toCoalgHom
  rw [@isPureWeight_iff_coaction_eq R (X × X) M _ _ _ (Comodule.Corestrict π)]
  intro v
  rw [Comodule.corestrict_coact_apply, isPureWeight_iff_coaction_eq.mp hM v, TensorProduct.map_tmul]
  exact congrArg (v ⊗ₜ[R] ·)
    (MonoidAlgebra.mapDomainBialgHom_single (R := R) (giraudCharacterHom i j) c (1 : R))

/-- Giraud contraction functor
`PureWeightComodule R X c ⥤ PureWeightComodule R (X × X) (i c, j c)`. -/
noncomputable def giraudContractionFunctor (i j : X →* X) (c : X) :
    PureWeightComodule.{u, v, w} R X c ⥤ PureWeightComodule.{u, v, w} R (X × X) (i c, j c) where
  obj M :=
    ⟨(ComoduleCat.corestrict
        (MonoidAlgebra.mapDomainBialgHom R (giraudCharacterHom i j)).toCoalgHom).obj M.obj,
      isPureWeight_corestrict_giraudCharacterHom R i j (M := M.obj) M.property⟩
  map f := ObjectProperty.homMk
    ((ComoduleCat.corestrict
      (MonoidAlgebra.mapDomainBialgHom R (giraudCharacterHom i j)).toCoalgHom).map f.hom)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Quasi-inverse functor `PureWeightComodule R (X × X) (i c, j c) ⥤ PureWeightComodule R X c`. -/
noncomputable def giraudContractionInverse (i j : X →* X) (c : X) :
    PureWeightComodule.{u, v, w} R (X × X) (i c, j c) ⥤ PureWeightComodule.{u, v, w} R X c :=
  pureWeightComoduleForget R (X × X) (i c, j c) ⋙ pureWeightComoduleOfModule R X c

/-- **Giraud character contraction equivalence of abelian categories**: corestriction along
`σ_{(i,j)}` is an exact additive equivalence
`PureWeightComodule R X c ≌ PureWeightComodule R (X × X) (i c, j c)`. -/
noncomputable def giraudContractionEquiv (i j : X →* X) (c : X) :
    PureWeightComodule.{u, v, w} R X c ≌ PureWeightComodule.{u, v, w} R (X × X) (i c, j c) where
  functor := giraudContractionFunctor R i j c
  inverse := giraudContractionInverse R i j c
  unitIso := NatIso.ofComponents (fun _ ↦ pureWeightIsoOfLinearEquiv (LinearEquiv.refl R _))
    (fun _ ↦ by ext; rfl)
  counitIso := NatIso.ofComponents (fun _ ↦ pureWeightIsoOfLinearEquiv (LinearEquiv.refl R _))
    (fun _ ↦ by ext; rfl)
  functor_unitIso_comp _ := by ext; rfl

/-- `giraudContractionFunctor` is additive. -/
noncomputable instance instAdditiveGiraudContractionFunctor (i j : X →* X) (c : X) :
    (giraudContractionFunctor.{u, v, w} R i j c).Additive where map_add {_ _ _ _} := by ext; rfl

/-- The forward functor of `giraudContractionEquiv` is additive. -/
noncomputable instance instAdditiveGiraudContractionEquivFunctor (i j : X →* X) (c : X) :
    (giraudContractionEquiv.{u, v, w} R i j c).functor.Additive :=
  instAdditiveGiraudContractionFunctor R i j c

/-- Triangulated equivalence of unbounded derived categories induced by Giraud contraction. -/
noncomputable abbrev giraudContractionDerivedEquiv (i j : X →* X) (c : X) :
    DerivedCategory (PureWeightComodule.{u, v, w} R X c) ≌
      DerivedCategory (PureWeightComodule.{u, v, w} R (X × X) (i c, j c)) :=
  (giraudContractionEquiv.{u, v, w} R i j c).mapDerivedCategory

/-- Triangulated equivalence of bounded derived categories induced by Giraud contraction. -/
noncomputable abbrev giraudContractionBoundedDerivedEquiv (i j : X →* X) (c : X) :
    DerivedCategory.Bounded (PureWeightComodule.{u, v, w} R X c) ≌
      DerivedCategory.Bounded (PureWeightComodule.{u, v, w} R (X × X) (i c, j c)) :=
  (giraudContractionEquiv.{u, v, w} R i j c).mapBoundedDerivedCategory

end Contraction

/-! ### 4. Canonical Integral-Transform (Fourier–Mukai) Functors -/

section IntegralTransform

variable {C₁ C₂ C₁₂ : Type*} [Category* C₁] [Category* C₂] [Category* C₁₂] [MonoidalCategory C₁₂]

/-- Canonical integral-transform (Fourier–Mukai) functor `Φ_P := push₂ ∘ (- ⊗ P) ∘ pull₁`
associated to a kernel `P : C₁₂`. -/
def integralTransformFunctor (pull₁ : C₁ ⥤ C₁₂) (push₂ : C₁₂ ⥤ C₂) (P : C₁₂) : C₁ ⥤ C₂ :=
  pull₁ ⋙ MonoidalCategory.tensorRight P ⋙ push₂

/-- Definitional unfolding of `integralTransformFunctor`. -/
theorem integralTransformFunctor_def (pull₁ : C₁ ⥤ C₁₂) (push₂ : C₁₂ ⥤ C₂) (P : C₁₂) :
    integralTransformFunctor pull₁ push₂ P = pull₁ ⋙ MonoidalCategory.tensorRight P ⋙ push₂ := rfl

/-- Object action of `integralTransformFunctor`. -/
@[simp, grind =] theorem integralTransformFunctor_obj (pull₁ : C₁ ⥤ C₁₂) (push₂ : C₁₂ ⥤ C₂)
    (P : C₁₂) (X : C₁) :
    (integralTransformFunctor pull₁ push₂ P).obj X = push₂.obj (pull₁.obj X ⊗ P) := rfl

/-- Morphism action of `integralTransformFunctor`. -/
@[simp, grind =] theorem integralTransformFunctor_map (pull₁ : C₁ ⥤ C₁₂) (push₂ : C₁₂ ⥤ C₂)
    (P : C₁₂) {X Y : C₁} (f : X ⟶ Y) :
    (integralTransformFunctor pull₁ push₂ P).map f = push₂.map (pull₁.map f ▷ P) := rfl

/-- Natural transformation between integral-transform functors induced by a kernel morphism
`φ : P ⟶ Q`. -/
def integralTransformFunctorMap (pull₁ : C₁ ⥤ C₁₂) (push₂ : C₁₂ ⥤ C₂) {P Q : C₁₂} (φ : P ⟶ Q) :
    integralTransformFunctor pull₁ push₂ P ⟶ integralTransformFunctor pull₁ push₂ Q where
  app X := push₂.map (pull₁.obj X ◁ φ)
  naturality {X Y} f := by
    change push₂.map (pull₁.map f ▷ P) ≫ push₂.map (pull₁.obj Y ◁ φ) =
      push₂.map (pull₁.obj X ◁ φ) ≫ push₂.map (pull₁.map f ▷ Q)
    rw [← push₂.map_comp, ← push₂.map_comp, MonoidalCategory.whisker_exchange]

/-- Component evaluation of `integralTransformFunctorMap`. -/
@[simp, grind =] theorem integralTransformFunctorMap_app (pull₁ : C₁ ⥤ C₁₂) (push₂ : C₁₂ ⥤ C₂)
    {P Q : C₁₂} (φ : P ⟶ Q) (X : C₁) :
    (integralTransformFunctorMap pull₁ push₂ φ).app X = push₂.map (pull₁.obj X ◁ φ) := rfl

/-- Identity functoriality of `integralTransformFunctorMap`. -/
@[simp, grind =] theorem integralTransformFunctorMap_id (pull₁ : C₁ ⥤ C₁₂) (push₂ : C₁₂ ⥤ C₂)
    (P : C₁₂) :
    integralTransformFunctorMap pull₁ push₂ (𝟙 P) = 𝟙 (integralTransformFunctor pull₁ push₂ P) := by
  ext X; simp

/-- Composition functoriality of `integralTransformFunctorMap`. -/
@[simp, grind =] theorem integralTransformFunctorMap_comp (pull₁ : C₁ ⥤ C₁₂) (push₂ : C₁₂ ⥤ C₂)
    {P Q R : C₁₂} (φ : P ⟶ Q) (ψ : Q ⟶ R) :
    integralTransformFunctorMap pull₁ push₂ (φ ≫ ψ) =
      integralTransformFunctorMap pull₁ push₂ φ ≫ integralTransformFunctorMap pull₁ push₂ ψ := by
  ext X; simp

/-- Natural isomorphism between integral-transform functors induced by a kernel isomorphism
`e : P ≅ Q`. -/
def integralTransformFunctorIso (pull₁ : C₁ ⥤ C₁₂) (push₂ : C₁₂ ⥤ C₂) {P Q : C₁₂} (e : P ≅ Q) :
    integralTransformFunctor pull₁ push₂ P ≅ integralTransformFunctor pull₁ push₂ Q where
  hom := integralTransformFunctorMap pull₁ push₂ e.hom
  inv := integralTransformFunctorMap pull₁ push₂ e.inv
  hom_inv_id := by
    rw [← integralTransformFunctorMap_comp, e.hom_inv_id, integralTransformFunctorMap_id]
  inv_hom_id := by
    rw [← integralTransformFunctorMap_comp, e.inv_hom_id, integralTransformFunctorMap_id]

/-- Forward morphism of `integralTransformFunctorIso`. -/
@[simp, grind =] theorem integralTransformFunctorIso_hom (pull₁ : C₁ ⥤ C₁₂) (push₂ : C₁₂ ⥤ C₂)
    {P Q : C₁₂} (e : P ≅ Q) :
    (integralTransformFunctorIso pull₁ push₂ e).hom =
      integralTransformFunctorMap pull₁ push₂ e.hom := rfl

/-- Inverse morphism of `integralTransformFunctorIso`. -/
@[simp, grind =] theorem integralTransformFunctorIso_inv (pull₁ : C₁ ⥤ C₁₂) (push₂ : C₁₂ ⥤ C₂)
    {P Q : C₁₂} (e : P ≅ Q) :
    (integralTransformFunctorIso pull₁ push₂ e).inv =
      integralTransformFunctorMap pull₁ push₂ e.inv := rfl

/-- On any monoidal category `C`, the integral transform with unit kernel `𝟙_ C` and identity
pullback/pushforward is canonically isomorphic to `𝟭 C`. -/
def integralTransformFunctorUnitIso (C : Type*) [Category* C] [MonoidalCategory C] :
    integralTransformFunctor (𝟭 C) (𝟭 C) (𝟙_ C) ≅ 𝟭 C :=
  NatIso.ofComponents MonoidalCategory.rightUnitor fun f ↦ by simp

/-- Positive and negative `[Nontrivial]` witnesses for `integralTransformFunctor` on `ModuleCat ℚ`:
kernel `ℚ` recovers `𝟭 (ModuleCat ℚ)` while the zero kernel `PUnit` does not. -/
theorem integralTransformFunctor_moduleCatRat_witness :
    Nontrivial (ModuleCat.of ℚ ℚ) ∧
      Nonempty (integralTransformFunctor (𝟭 (ModuleCat.{0} ℚ)) (𝟭 (ModuleCat.{0} ℚ))
        (ModuleCat.of ℚ ℚ) ≅ 𝟭 (ModuleCat.{0} ℚ)) ∧
      ¬ Nonempty (integralTransformFunctor (𝟭 (ModuleCat.{0} ℚ)) (𝟭 (ModuleCat.{0} ℚ))
        (ModuleCat.of ℚ PUnit) ≅ 𝟭 (ModuleCat.{0} ℚ)) := by
  refine ⟨inferInstance, ⟨integralTransformFunctorUnitIso (ModuleCat.{0} ℚ)⟩, ?_⟩
  rintro ⟨e⟩
  have hsub : Subsingleton ((integralTransformFunctor (𝟭 (ModuleCat.{0} ℚ)) (𝟭 (ModuleCat.{0} ℚ))
      (ModuleCat.of ℚ PUnit)).obj (ModuleCat.of ℚ ℚ)) := by
    refine ⟨fun a b ↦ ?_⟩
    have hzero : ∀ t : ℚ ⊗[ℚ] PUnit, t = 0 := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul x y => rw [Subsingleton.elim y 0, TensorProduct.tmul_zero]
      | add x y hx hy => rw [hx, hy, add_zero]
    exact (hzero a).trans (hzero b).symm
  have h10 : (1 : ℚ) = (0 : ℚ) := by
    have hcomp := congrArg (fun g ↦ g.hom (1 : ℚ)) (e.app (ModuleCat.of ℚ ℚ)).inv_hom_id
    have hcomp0 := congrArg (fun g ↦ g.hom (0 : ℚ)) (e.app (ModuleCat.of ℚ ℚ)).inv_hom_id
    simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply,
      LinearMap.id_apply] at hcomp hcomp0
    rw [← hcomp, Subsingleton.elim ((e.app (ModuleCat.of ℚ ℚ)).inv.hom (1 : ℚ))
      ((e.app (ModuleCat.of ℚ ℚ)).inv.hom (0 : ℚ)), hcomp0]
  exact one_ne_zero h10

end IntegralTransform

end AlgebraicGeometry
