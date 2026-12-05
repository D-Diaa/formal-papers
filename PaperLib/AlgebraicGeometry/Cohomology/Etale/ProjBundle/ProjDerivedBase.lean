/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.ProjStalkLimit
public import TauCeti.AlgebraicGeometry.Sites.Etale.GeometricPoint

import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCompositionCommShift
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import PaperLib.AlgebraicGeometry.Cohomology.Etale.EtaleSheafExcision
import TauCeti.CategoryTheory.Abelian.Injective.Ext
/-!
# Derived Base Change over Strictly Henselian Stalks

We establish strictly Henselian global-sections exactness, étale Beck–Chevalley, and the
bounded-below derived base-change transformation for `π : ℙ^{N-1}_S → S` over `Spec A → Spec R`:

1. Strictly Henselian global-sections exactness (`preservesHomology_Gamma_of_strictHenselian`,
   `preservesFiniteColimits_Gamma_of_strictHenselian`).
2. Étale Beck–Chevalley natural transformation (`bcSheafNat`, `bcSheafNat_comp`,
   `isIso_bcSheafNat_of_etale`), global-sections base change over strict Henselizations
   (`isIso_projBaseChangeNat_of_strictHenselization`), and bounded-below derived base change
   (`projBaseChangeDerived`, `projBaseChangeDerived_singlePlusComparison`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open CategoryTheory Abelian Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme TauCeti.StrictHenselization
open PaperLib PaperLib.EtaleCohomology
open scoped TensorProduct PaperLib
universe u
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
private abbrev etT (S : Scheme.{u}) := S.smallEtaleTopology

private abbrev EtSh (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{u}

private abbrev sb {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtaleBaseChange

private abbrev sP {X Y : Scheme.{u}} (f : X ⟶ Y) := smallEtaleBaseChangeProj f

private abbrev sbP {X Y : Scheme.{u}} (f : X ⟶ Y) := smallEtaleBaseChangeIsoPullback f

private abbrev eF {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  PaperLib.EtaleCohomology.smallEtalePushforward f AddCommGrpCat.{u}

private abbrev eB {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} f

private abbrev eA {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  PaperLib.EtaleCohomology.smallEtaleAdjunction AddCommGrpCat.{u} f

private abbrev pC := @PaperLib.EtaleCohomology.smallEtalePushforwardComp

private abbrev pE := @PaperLib.EtaleCohomology.smallEtalePushforwardEq

private abbrev bC := @PaperLib.EtaleCohomology.smallEtalePullbackComp

private abbrev bE := @PaperLib.EtaleCohomology.smallEtalePullbackEq

private abbrev cbc := @PaperLib.EtaleCohomology.coneBaseChangeIso

private abbrev cA := @congrArg

private abbrev cH := @ConcreteCategory.congr_hom

private lemma instAdditive_eF {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (PaperLib.EtaleCohomology.smallEtalePushforward f AddCommGrpCat.{u}).Additive :=
  (eA f).right_adjoint_additive

private lemma instPresLim_eF {X Y : Scheme.{u}} (f : X ⟶ Y) :
    PreservesFiniteLimits (PaperLib.EtaleCohomology.smallEtalePushforward f AddCommGrpCat.{u}) :=
  have := (eA f).rightAdjoint_preservesLimits
  inferInstance
attribute [local instance] instAdditive_eF instPresLim_eF
/-! ### 1. Strictly Henselian Global-Sections Exactness -/
section StrictlyHenselianStalks
/-- Exactness of global sections `Sheaf.Γ` on `Spec A` for strictly Henselian local `A`. -/
lemma preservesHomology_Gamma_of_strictHenselian (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] :
    (Sheaf.Γ (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{u}).PreservesHomology :=
  have := preservesEpimorphisms_Gamma_of_isLocalSite (Spec (.of A)).smallEtaleTopology
  Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- Global sections on `Spec A` preserve finite colimits for strictly Henselian local `A`. -/
lemma preservesFiniteColimits_Gamma_of_strictHenselian (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] :
    PreservesFiniteColimits (Sheaf.Γ (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{u}) :=
  have := preservesHomology_Gamma_of_strictHenselian A
  Functor.preservesFiniteColimits_of_preservesHomology _
end StrictlyHenselianStalks
/-! ### 2. Étale Beck–Chevalley and Derived Base Change over Strict Henselizations -/
section EtaleBeckChevalleyAndDerivedBaseChange
/-- Natural equivalence between `PaperLib.EtaleCohomology.smallEtalePullback` and
`Scheme.Hom.smallEtalePullback`. -/
def smallEtalePullbackEquivIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} f ≅
      f.smallEtalePullback AddCommGrpCat.{u} :=
  (PaperLib.EtaleCohomology.smallEtaleAdjunction AddCommGrpCat.{u} f).leftAdjointUniq
    (f.smallEtaleAdjunction AddCommGrpCat.{u})

/-- Adjunction-mate characterization of `(smallEtalePullbackEquivIso f).hom.app F`. -/
lemma smallEtalePullbackEquivIso_homEquiv {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    (PaperLib.EtaleCohomology.smallEtaleAdjunction AddCommGrpCat.{u} f).homEquiv F _
        ((smallEtalePullbackEquivIso f).hom.app F) =
      (f.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app F :=
  Adjunction.homEquiv_leftAdjointUniq_hom_app
    (PaperLib.EtaleCohomology.smallEtaleAdjunction AddCommGrpCat.{u} f)
    (f.smallEtaleAdjunction AddCommGrpCat.{u}) F

private lemma pE_hom_app {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (F : EtSh X)
    (U : Y.Etaleᵒᵖ) :
    ((pE h).hom.app F).hom.app U =
      F.obj.map ((smallEtaleBaseChangeEq h.symm).hom.app U.unop).op := by
  rw [← smallEtalePushforwardEq_inv_eq_symm h.symm]
  exact smallEtalePushforwardEq_inv_app_app h.symm F U

private lemma pC_hom_app {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (F : EtSh X)
    (U : Z.Etaleᵒᵖ) :
    ((pC f g).hom.app F).hom.app U =
      F.obj.map ((smallEtaleBaseChangeComp f g).inv.app U.unop).op := by
  have hInv := smallEtalePushforwardComp_inv_app_app f g F U
  have hComp : ((pC f g).hom.app F).hom.app U ≫ ((pC f g).inv.app F).hom.app U = 𝟙 _ :=
    cA (fun α : ((eF (f ≫ g)).obj F) ⟶ _ ↦ α.hom.app U) ((pC f g).hom_inv_id_app F)
  have hIso : IsIso (((pC f g).inv.app F).hom.app U) :=
    hInv ▸ (F.obj.mapIso ((smallEtaleBaseChangeComp f g).app U.unop).op |>.symm).isIso_inv
  apply (cancel_mono (((pC f g).inv.app F).hom.app U)).mp
  rw [hComp, hInv]; change 𝟙 _ = F.obj.map _ ≫ F.obj.map _
  rw [← F.obj.map_comp, ← op_comp, Iso.hom_inv_id_app, op_id]; exact (F.obj.map_id _).symm

@[reassoc]
private lemma sbC_inv_proj {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Etale) :
    ((smallEtaleBaseChangeComp f g).inv.app U).left ≫ smallEtaleBaseChangeProj (f ≫ g) U =
      smallEtaleBaseChangeProj f (g.smallEtaleBaseChange.obj U) ≫ smallEtaleBaseChangeProj g U := by
  have h1 := smallEtaleBaseChangeComp_hom_proj f g U
  have h3 : ((smallEtaleBaseChangeComp f g).inv.app U).left ≫
      ((smallEtaleBaseChangeComp f g).hom.app U).left = 𝟙 _ :=
    cA (fun φ : (sb f).obj ((sb g).obj U) ⟶ (sb f).obj ((sb g).obj U) ↦ φ.left)
      ((smallEtaleBaseChangeComp f g).inv_hom_id_app U)
  rw [← h1, ← Category.assoc, ← Category.assoc, h3, Category.id_comp]

@[reassoc]
private lemma sbE_hom_proj {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (U : Y.Etale) :
    ((smallEtaleBaseChangeEq h).hom.app U).left ≫ smallEtaleBaseChangeProj g U =
      smallEtaleBaseChangeProj f U :=
  smallEtaleBaseChangeEq_hom_proj h U

/-- Sheaf-level Beck–Chevalley natural transformation `g^* π_* ⟶ π'_* f^*` for any commuting
square `f ≫ π = π' ≫ g`. -/
def bcSheafNat {P' P T S : Scheme.{u}} {f : P' ⟶ P} {π' : P' ⟶ T} {π : P ⟶ S} {g : T ⟶ S}
    (w : f ≫ π = π' ≫ g) :
    PaperLib.EtaleCohomology.smallEtalePushforward π AddCommGrpCat.{u} ⋙
        PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} g ⟶
      PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} f ⋙
        PaperLib.EtaleCohomology.smallEtalePushforward π' AddCommGrpCat.{u} where
  app E :=
    ((PaperLib.EtaleCohomology.smallEtaleAdjunction AddCommGrpCat.{u} g).homEquiv
      ((PaperLib.EtaleCohomology.smallEtalePushforward π AddCommGrpCat.{u}).obj E)
      ((PaperLib.EtaleCohomology.smallEtalePushforward π' AddCommGrpCat.{u}).obj
        ((PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} f).obj E))).symm <|
      (PaperLib.EtaleCohomology.smallEtalePushforward π AddCommGrpCat.{u}).map
          ((PaperLib.EtaleCohomology.smallEtaleAdjunction AddCommGrpCat.{u} f).unit.app E) ≫
        (PaperLib.EtaleCohomology.smallEtalePushforwardComp f π).inv.app
          ((PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} f).obj E) ≫
        (PaperLib.EtaleCohomology.smallEtalePushforwardEq w).hom.app
          ((PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} f).obj E) ≫
        (PaperLib.EtaleCohomology.smallEtalePushforwardComp π' g).hom.app
          ((PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} f).obj E)
  naturality {E₁ E₂} φ := by
    let eAg := PaperLib.EtaleCohomology.smallEtaleAdjunction AddCommGrpCat.{u} g
    let eAf := PaperLib.EtaleCohomology.smallEtaleAdjunction AddCommGrpCat.{u} f
    let eFπ := PaperLib.EtaleCohomology.smallEtalePushforward π AddCommGrpCat.{u}
    let eFπ' := PaperLib.EtaleCohomology.smallEtalePushforward π' AddCommGrpCat.{u}
    let eFf := PaperLib.EtaleCohomology.smallEtalePushforward f AddCommGrpCat.{u}
    let eBg := PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} g
    let eBf := PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} f
    apply (eAg.homEquiv _ _).injective
    change eAg.homEquiv _ _ (eBg.map (eFπ.map φ) ≫ _) =
      eAg.homEquiv _ _ (_ ≫ eFπ'.map (eBf.map φ))
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hu : φ ≫ eAf.unit.app E₂ = eAf.unit.app E₁ ≫ eFf.map (eBf.map φ) :=
      eAf.unit.naturality φ
    have h1 := (PaperLib.EtaleCohomology.smallEtalePushforwardComp f π).inv.naturality (eBf.map φ)
    have h2 := (PaperLib.EtaleCohomology.smallEtalePushforwardEq w).hom.naturality (eBf.map φ)
    have h3 := (PaperLib.EtaleCohomology.smallEtalePushforwardComp π' g).hom.naturality (eBf.map φ)
    dsimp only [Functor.comp_map] at h1 h2 h3
    rw [← eFπ.map_comp_assoc, hu, eFπ.map_comp_assoc, Category.assoc, Category.assoc,
      Category.assoc, reassoc_of% h1, reassoc_of% h2, h3]

/-- Adjunction-mate characterization of `(bcSheafNat w).app E`. -/
lemma bcSheafNat_homEquiv {P' P T S : Scheme.{u}} {f : P' ⟶ P} {π' : P' ⟶ T} {π : P ⟶ S}
    {g : T ⟶ S} (w : f ≫ π = π' ≫ g) (E : Sheaf P.smallEtaleTopology AddCommGrpCat.{u}) :
    (PaperLib.EtaleCohomology.smallEtaleAdjunction AddCommGrpCat.{u} g).homEquiv _ _
        ((bcSheafNat w).app E) =
      (PaperLib.EtaleCohomology.smallEtalePushforward π AddCommGrpCat.{u}).map
          ((PaperLib.EtaleCohomology.smallEtaleAdjunction AddCommGrpCat.{u} f).unit.app E) ≫
        (PaperLib.EtaleCohomology.smallEtalePushforwardComp f π).inv.app
          ((PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} f).obj E) ≫
        (PaperLib.EtaleCohomology.smallEtalePushforwardEq w).hom.app
          ((PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} f).obj E) ≫
        (PaperLib.EtaleCohomology.smallEtalePushforwardComp π' g).hom.app
          ((PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} f).obj E) :=
  Equiv.apply_symm_apply _ _

/-- Horizontal pasting compatibility of `bcSheafNat` for two adjacent commuting squares. -/
lemma bcSheafNat_comp {P₃ P₂ P₁ S₃ S₂ S₁ : Scheme.{u}}
    {f₂ : P₃ ⟶ P₂} {f₁ : P₂ ⟶ P₁} {π₃ : P₃ ⟶ S₃} {π₂ : P₂ ⟶ S₂} {π₁ : P₁ ⟶ S₁}
    {g₂ : S₃ ⟶ S₂} {g₁ : S₂ ⟶ S₁}
    (w₁ : f₁ ≫ π₁ = π₂ ≫ g₁) (w₂ : f₂ ≫ π₂ = π₃ ≫ g₂)
    (w₁₂ : (f₂ ≫ f₁) ≫ π₁ = π₃ ≫ (g₂ ≫ g₁))
    (E : Sheaf P₁.smallEtaleTopology AddCommGrpCat.{u}) :
    (PaperLib.EtaleCohomology.smallEtalePullbackComp g₂ g₁).hom.app
        ((PaperLib.EtaleCohomology.smallEtalePushforward π₁ AddCommGrpCat.{u}).obj E) ≫
      (PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} g₂).map
        ((bcSheafNat w₁).app E) ≫
      (bcSheafNat w₂).app
        ((PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} f₁).obj E) ≫
      (PaperLib.EtaleCohomology.smallEtalePushforward π₃ AddCommGrpCat.{u}).map
        ((PaperLib.EtaleCohomology.smallEtalePullbackComp f₂ f₁).inv.app E) =
    (bcSheafNat w₁₂).app E := by
  let M := (eB (f₂ ≫ f₁)).obj E
  change (bC g₂ g₁).hom.app ((eF π₁).obj E) ≫ (eB g₂).map ((bcSheafNat w₁).app E) ≫
      (bcSheafNat w₂).app ((eB f₁).obj E) ≫ (eF π₃).map ((bC f₂ f₁).inv.app E) =
    (bcSheafNat w₁₂).app E
  apply ((eA (g₂ ≫ g₁)).homEquiv ((eF π₁).obj E) ((eF π₃).obj M)).injective
  have hRHS : (eA (g₂ ≫ g₁)).homEquiv ((eF π₁).obj E) ((eF π₃).obj M) ((bcSheafNat w₁₂).app E) =
      (eF π₁).map ((eA (f₂ ≫ f₁)).unit.app E) ≫ (pC (f₂ ≫ f₁) π₁).inv.app M ≫
        (pE w₁₂).hom.app M ≫ (pC π₃ (g₂ ≫ g₁)).hom.app M := by
    dsimp only [bcSheafNat]; exact Equiv.apply_symm_apply _ _
  rw [hRHS, smallEtaleAdj_homEquiv_pullbackComp g₂ g₁]
  have hcomp_hom : ((eA g₁).comp (eA g₂)).homEquiv ((eF π₁).obj E) ((eF π₃).obj M)
      ((eB g₂).map ((bcSheafNat w₁).app E) ≫ (bcSheafNat w₂).app ((eB f₁).obj E) ≫
        (eF π₃).map ((bC f₂ f₁).inv.app E)) =
      ((eA g₁).homEquiv _ _ ((bcSheafNat w₁).app E)) ≫
        (eF g₁).map ((eA g₂).homEquiv _ _ ((bcSheafNat w₂).app ((eB f₁).obj E))) ≫
        (eF g₁).map ((eF g₂).map ((eF π₃).map ((bC f₂ f₁).inv.app E))) := by
    have hnat2 := (eA g₂).unit.naturality ((bcSheafNat w₁).app E)
    dsimp only [Functor.id_map, Functor.comp_map, Functor.comp_obj] at hnat2
    change (eA g₁).homEquiv _ _ ((eA g₂).homEquiv _ _
      ((eB g₂).map ((bcSheafNat w₁).app E) ≫ (bcSheafNat w₂).app ((eB f₁).obj E) ≫
        (eF π₃).map ((bC f₂ f₁).inv.app E))) = _
    simp only [Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
    rw [← (eF g₁).map_comp_assoc, ← hnat2, (eF g₁).map_comp_assoc]; rfl
  rw [hcomp_hom]
  dsimp only [bcSheafNat, Functor.comp_obj]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hunit12 : (eA f₁).unit.app E ≫ (eF f₁).map ((eA f₂).unit.app ((eB f₁).obj E)) ≫
      (pC f₂ f₁).inv.app ((eB f₂).obj ((eB f₁).obj E)) ≫
      (eF (f₂ ≫ f₁)).map ((bC f₂ f₁).inv.app E) = (eA (f₂ ≫ f₁)).unit.app E := by
    have h0 := smallEtaleAdj_homEquiv_pullbackComp f₂ f₁ ((bC f₂ f₁).inv.app E)
    rw [Iso.hom_inv_id_app] at h0
    have h1 : (eA (f₂ ≫ f₁)).homEquiv E M (𝟙 M) = (eA (f₂ ≫ f₁)).unit.app E := by
      rw [Adjunction.homEquiv_unit, (eF (f₂ ≫ f₁)).map_id]; exact Category.comp_id _
    rw [h1] at h0; rw [h0]
    have hnat := (pC f₂ f₁).inv.naturality ((bC f₂ f₁).inv.app E)
    dsimp only [Functor.comp_map, Functor.comp_obj] at hnat
    change _ = (((eA f₁).unit.app E ≫ (eF f₁).map ((eA f₂).unit.app ((eB f₁).obj E))) ≫
      (eF f₁).map ((eF f₂).map ((bC f₂ f₁).inv.app E))) ≫ (pC f₂ f₁).inv.app M
    rw [Category.assoc, Category.assoc, hnat]
  have hpush : (eF π₁).map ((eA f₁).unit.app E) ≫ (pC f₁ π₁).inv.app ((eB f₁).obj E) ≫
      (pE w₁).hom.app ((eB f₁).obj E) ≫ (pC π₂ g₁).hom.app ((eB f₁).obj E) ≫
      (eF g₁).map ((eF π₂).map ((eA f₂).unit.app ((eB f₁).obj E)) ≫
        (pC f₂ π₂).inv.app _ ≫ (pE w₂).hom.app _ ≫ (pC π₃ g₂).hom.app _) ≫
      (eF g₁).map ((eF g₂).map ((eF π₃).map ((bC f₂ f₁).inv.app E))) ≫ (pC g₂ g₁).inv.app _ =
      (eF π₁).map ((eA f₁).unit.app E ≫ (eF f₁).map ((eA f₂).unit.app ((eB f₁).obj E)) ≫
        (pC f₂ f₁).inv.app _ ≫ (eF (f₂ ≫ f₁)).map ((bC f₂ f₁).inv.app E)) ≫
      (pC (f₂ ≫ f₁) π₁).inv.app M ≫ (pE w₁₂).hom.app M ≫ (pC π₃ (g₂ ≫ g₁)).hom.app M := by
    simp only [Functor.map_comp, Category.assoc]
    have hn1 := (pC π₂ g₁).hom.naturality ((eA f₂).unit.app ((eB f₁).obj E))
    have hn2 := (pE w₁).hom.naturality ((eA f₂).unit.app ((eB f₁).obj E))
    have hn3 := (pC f₁ π₁).inv.naturality ((eA f₂).unit.app ((eB f₁).obj E))
    dsimp only [Functor.comp_map] at hn1 hn2 hn3
    rw [← reassoc_of% hn1, ← reassoc_of% hn2, ← reassoc_of% hn3]
    congr 1; congr 1
    have hnat_u := (pC π₂ g₁).hom.naturality ((eF f₂).map ((bC f₂ f₁).inv.app E))
    have hnat_v := (pE w₁).hom.naturality ((eF f₂).map ((bC f₂ f₁).inv.app E))
    have hnat_w := (pC f₁ π₁).inv.naturality ((eF f₂).map ((bC f₂ f₁).inv.app E))
    dsimp only [Functor.comp_map, Functor.comp_obj] at hnat_u hnat_v hnat_w
    rw [← (eF g₁).map_comp_assoc, ← (eF g₁).map_comp_assoc, ← (eF g₁).map_comp_assoc]
    have hnat_c := (pC f₂ π₂).inv.naturality ((bC f₂ f₁).inv.app E)
    have hnat_e := (pE w₂).hom.naturality ((bC f₂ f₁).inv.app E)
    have hnat_d := (pC π₃ g₂).hom.naturality ((bC f₂ f₁).inv.app E)
    dsimp only [Functor.comp_map, Functor.comp_obj] at hnat_c hnat_e hnat_d
    have hswap : (pC f₁ π₁).inv.app ((eF f₂).obj ((eB f₂).obj ((eB f₁).obj E))) ≫
        (pE w₁).hom.app _ ≫ (pC π₂ g₁).hom.app _ ≫
        (eF g₁).map ((pC f₂ π₂).inv.app _ ≫ (pE w₂).hom.app _ ≫
          (pC π₃ g₂).hom.app _ ≫ (eF g₂).map ((eF π₃).map ((bC f₂ f₁).inv.app E))) ≫
        (pC g₂ g₁).inv.app _ =
        (eF π₁).map ((eF f₁).map ((eF f₂).map ((bC f₂ f₁).inv.app E))) ≫
        (pC f₁ π₁).inv.app ((eF f₂).obj M) ≫ (pE w₁).hom.app ((eF f₂).obj M) ≫
        (pC π₂ g₁).hom.app ((eF f₂).obj M) ≫
        (eF g₁).map ((pC f₂ π₂).inv.app M ≫ (pE w₂).hom.app M ≫ (pC π₃ g₂).hom.app M) ≫
        (pC g₂ g₁).inv.app ((eF π₃).obj M) := by
      rw [← hnat_d, ← reassoc_of% hnat_e, ← reassoc_of% hnat_c]
      simp only [Functor.map_comp, Category.assoc]
      rw [← reassoc_of% hnat_u, ← reassoc_of% hnat_v, ← reassoc_of% hnat_w]
    dsimp only [Functor.comp_obj] at hswap ⊢
    change (pC f₁ π₁).inv.app ((eF f₂).obj ((eB f₂).obj ((eB f₁).obj E))) ≫
        (pE w₁).hom.app _ ≫ (pC π₂ g₁).hom.app _ ≫
        (eF g₁).map ((pC f₂ π₂).inv.app _ ≫ (pE w₂).hom.app _ ≫
          (pC π₃ g₂).hom.app _ ≫ (eF g₂).map ((eF π₃).map ((bC f₂ f₁).inv.app E))) ≫
        (pC g₂ g₁).inv.app _ = _
    rw [hswap]
    have hnat_f := (pC f₂ f₁).inv.naturality ((bC f₂ f₁).inv.app E)
    dsimp only [Functor.comp_map, Functor.comp_obj] at hnat_f
    rw [← (eF π₁).map_comp_assoc, ← hnat_f, (eF π₁).map_comp_assoc]
    congr 1
    simp only [Functor.map_comp, Category.assoc]
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦ ?_))
    have hG1 : ∀ {F₁ F₂ : EtSh S₂} (α : F₁ ⟶ F₂),
        ((eF g₁).map α).hom.app U = α.hom.app (op ((sb g₁).obj U.unop)) := fun _ ↦ rfl
    have hP1 : ∀ {F₁ F₂ : EtSh P₁} (α : F₁ ⟶ F₂),
        ((eF π₁).map α).hom.app U = α.hom.app (op ((sb π₁).obj U.unop)) := fun _ ↦ rfl
    have hFmap : ∀ {X Y : Scheme.{u}} (h : X ⟶ Y) (G : EtSh X) (V W : Y.Etaleᵒᵖ) (α : V ⟶ W),
        ((eF h).obj G).obj.map α = G.obj.map ((sb h).map α.unop).op := fun _ _ _ _ _ ↦ rfl
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, hG1, hP1,
      smallEtalePushforwardComp_inv_app_app,
      pC_hom_app, pE_hom_app, hFmap, unop_op]
    change M.obj.map _ ≫ M.obj.map _ ≫ M.obj.map _ ≫ M.obj.map _ ≫ M.obj.map _ ≫
        M.obj.map _ ≫ M.obj.map _ = M.obj.map _ ≫ M.obj.map _ ≫ M.obj.map _ ≫ M.obj.map _
    simp only [← M.obj.map_comp, ← op_comp]
    refine cA (fun α : _ ⟶ _ ↦ M.obj.map α.op) ?_
    rw [← cancel_mono ((smallEtaleBaseChangeComp f₂ f₁).inv.app ((sb π₁).obj U.unop))]
    simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    have hComp : ∀ {X : Scheme.{u}} {U V W : X.Etale} (a : U ⟶ V) (b : V ⟶ W),
        (a ≫ b).left = a.left ≫ b.left := fun _ _ ↦ rfl
    apply smallEtaleBaseChange_hom_ext (f₂ ≫ f₁)
    apply smallEtaleBaseChange_scheme_hom_ext π₁ U.unop
    · have hL : ∀ {A B : Scheme.{u}} {h : A ⟶ B} {X Y : B.Etale} (α : X ⟶ Y) {Z : Scheme.{u}}
          (k : Y.left ⟶ Z), (h.smallEtaleBaseChange.map α).left ≫ smallEtaleBaseChangeProj h Y ≫ k =
          smallEtaleBaseChangeProj h X ≫ α.left ≫ k :=
        fun {A B h X Y} α {Z} k ↦ by
          rw [← Category.assoc, smallEtaleBaseChange_map_proj h α, Category.assoc]
      have hCP : ∀ {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (W : C.Etale) {Z : Scheme.{u}}
          (k : W.left ⟶ Z),
          ((smallEtaleBaseChangeComp f g).hom.app W).left ≫
            smallEtaleBaseChangeProj f (g.smallEtaleBaseChange.obj W) ≫
            smallEtaleBaseChangeProj g W ≫ k =
          smallEtaleBaseChangeProj (f ≫ g) W ≫ k :=
        fun {A B C} f g W {Z} k ↦ by
          rw [← Category.assoc, ← Category.assoc,
            Category.assoc ((smallEtaleBaseChangeComp f g).hom.app W).left,
            smallEtaleBaseChangeComp_hom_proj]
      dsimp only [sb, Functor.comp_obj]
      simp only [hComp, Category.assoc, Quiver.Hom.unop_op, hL, hCP,
        smallEtaleBaseChangeComp_hom_proj,
        sbC_inv_proj_assoc, sbE_hom_proj_assoc, sbC_inv_proj, sbE_hom_proj]
    · have hW : ∀ {A : Scheme.{u}} {X Y : A.Etale} (α : X ⟶ Y) {Z : Scheme.{u}} (k : A ⟶ Z),
          α.left ≫ Y.hom ≫ k = X.hom ≫ k := fun {A X Y} α {Z} k ↦ by
        rw [← Category.assoc, MorphismProperty.Over.w α]
      simp only [hComp, Category.assoc, smallEtaleBaseChangeProj_comp_hom, hW]
  simpa only [Category.assoc, hunit12] using hpush

private def restrictSiteAdj {X U : Scheme.{u}} (j : U ⟶ X) [Etale j] :
    ((Scheme.Etale.overEquivalence (Scheme.Etale.mk j)).inverse ⋙
      Over.forget (Scheme.Etale.mk j)) ⊣ j.smallEtaleBaseChange :=
  let F := (Scheme.Etale.overEquivalence (Scheme.Etale.mk j)).inverse ⋙
    Over.forget (Scheme.Etale.mk j)
  have hfst (V : X.Etale) : (sbP j V).inv ≫ ((sb j).obj V).hom = pullback.fst j V.hom :=
    (cA ((sbP j V).inv ≫ ·) (smallEtaleBaseChangeIsoPullback_hom_fst j V).symm).trans
      (Iso.inv_hom_id_assoc (sbP j V) _)
  have hsnd (V : X.Etale) : (sbP j V).inv ≫ sP j V = pullback.snd j V.hom := (cA ((sbP j V).inv ≫ ·)
      (smallEtaleBaseChangeIsoPullback_hom_snd j V).symm).trans
      (Iso.inv_hom_id_assoc (sbP j V) _)
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun W ↦ MorphismProperty.Over.homMk
            (pullback.lift W.hom (𝟙 W.left) (Category.id_comp _).symm ≫ (sbP j (F.obj W)).inv)
            ((Category.assoc _ _ _).trans <|
              (cA (_ ≫ ·) (hfst (F.obj W))).trans (pullback.lift_fst _ _ _))
          naturality := fun {W₁ W₂} u ↦ smallEtaleBaseChange_hom_ext j <|
            ((Category.assoc _ _ _).trans <| (cA (u.left ≫ ·) ((Category.assoc _ _ _).trans <|
                (cA (_ ≫ ·) (hsnd (F.obj W₂))).trans (pullback.lift_snd _ _ _))).trans
              (Category.comp_id _)).trans <|
              ((Category.assoc _ _ _).trans <| (cA (_ ≫ ·) (smallEtaleBaseChange_map_proj j
                  (F.map u))).trans <| (Category.assoc _ _ _).symm.trans <|
                (cA (· ≫ u.left) ((Category.assoc _ _ _).trans <|
                  (cA (_ ≫ ·) (hsnd (F.obj W₁))).trans (pullback.lift_snd _ _ _))).trans
                (Category.id_comp _)).symm }
      counit :=
        { app := fun V ↦ MorphismProperty.Over.homMk (smallEtaleBaseChangeProj j V)
            (smallEtaleBaseChangeProj_comp_hom j V)
          naturality := fun {V₁ V₂} u ↦ MorphismProperty.Over.Hom.ext
            (smallEtaleBaseChange_map_proj j u) }
      left_triangle := NatTrans.ext (funext fun W ↦ MorphismProperty.Over.Hom.ext <|
        (Category.assoc _ _ _).trans <|
          (cA (_ ≫ ·) (hsnd (F.obj W))).trans (pullback.lift_snd _ _ _))
      right_triangle := NatTrans.ext (funext fun V ↦ smallEtaleBaseChange_hom_ext j <| by
          let W := (sb j).obj V
          have h1 : ((sb j).map (MorphismProperty.Over.homMk (smallEtaleBaseChangeProj j V)
              (smallEtaleBaseChangeProj_comp_hom j V))).left ≫
              sP j V = sP j (F.obj W) ≫ sP j V :=
            smallEtaleBaseChange_map_proj j _
          have h2 : (pullback.lift W.hom (𝟙 W.left) (Category.id_comp _).symm ≫
              (sbP j (F.obj W)).inv) ≫ sP j (F.obj W) = 𝟙 W.left :=
            (Category.assoc _ _ _).trans <| (cA (_ ≫ ·) (hsnd (F.obj W))).trans
              (pullback.lift_snd _ _ _)
          exact (Category.assoc _ _ _).trans <| (cA (_ ≫ ·) h1).trans <|
            (Category.assoc _ _ _).symm.trans <| (cA (· ≫ sP j V) h2).trans <|
            (Category.id_comp _).trans (Category.id_comp _).symm) }

private def restrictAdj {X U : Scheme.{u}} (j : U ⟶ X) [Etale j] :
    Scheme.Etale.sheafRestrict (Scheme.Etale.mk j) AddCommGrpCat.{u} ⊣ eF j :=
  (Adjunction.whiskerLeft AddCommGrpCat.{u} (restrictSiteAdj j).op).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (fullyFaithfulSheafToPresheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm)
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm)

/-- **Étale Beck–Chevalley**: for a Cartesian square `hPb : IsPullback f π' π g` with `g` étale,
the base-change natural transformation `(bcSheafNat hPb.w).app E : g^* π_* E ⟶ π'_* f^* E` is
an isomorphism for every abelian étale sheaf `E`. -/
lemma isIso_bcSheafNat_of_etale {P' P T S : Scheme.{u}} {f : P' ⟶ P} {π' : P' ⟶ T}
    {π : P ⟶ S} {g : T ⟶ S} (hPb : IsPullback f π' π g) [Etale g]
    (E : Sheaf P.smallEtaleTopology AddCommGrpCat.{u}) :
    IsIso ((bcSheafNat hPb.w).app E) := by
  have _ : Etale f := MorphismProperty.of_isPullback hPb.flip inferInstance
  let U_g : S.Etale := Scheme.Etale.mk g; let U_f : P.Etale := Scheme.Etale.mk f
  let F_g : T.Etale ⥤ S.Etale := (Scheme.Etale.overEquivalence U_g).inverse ⋙ Over.forget U_g
  let F_f : P'.Etale ⥤ P.Etale := (Scheme.Etale.overEquivalence U_f).inverse ⋙ Over.forget U_f
  let eRg : Scheme.Etale.sheafRestrict U_g AddCommGrpCat.{u} ≅ eB g :=
    (restrictAdj g).leftAdjointUniq (eA g)
  let eRf : Scheme.Etale.sheafRestrict U_f AddCommGrpCat.{u} ≅ eB f :=
    (restrictAdj f).leftAdjointUniq (eA f)
  let siteIsoObj (V : T.Etale) : (sb π).obj (F_g.obj V) ≅ F_f.obj ((sb π').obj V) := by
    let eV1 := sbP π (F_g.obj V); let eV2 := sbP π' V
    let toP' : ((sb π).obj (F_g.obj V)).left ⟶ P' :=
      hPb.lift ((sb π).obj (F_g.obj V)).hom (sP π (F_g.obj V) ≫ V.hom) ((Category.assoc _ _ _).trans
          (smallEtaleBaseChangeProj_comp_hom π (F_g.obj V))).symm
    let fwd : ((sb π).obj (F_g.obj V)).left ⟶ ((sb π').obj V).left :=
      pullback.lift toP' (sP π (F_g.obj V)) (hPb.lift_snd _ _ _) ≫ eV2.inv
    let bwd : ((sb π').obj V).left ⟶ ((sb π).obj (F_g.obj V)).left :=
      pullback.lift (((sb π').obj V).hom ≫ f) (sP π' V)
        ((Category.assoc _ _ _).trans <| (cA (((sb π').obj V).hom ≫ ·) hPb.w).trans <|
          (Category.assoc _ _ _).symm.trans <|
          (cA (· ≫ g) (smallEtaleBaseChangeProj_comp_hom π' V).symm).trans
            (Category.assoc _ _ _)) ≫ eV1.inv
    have hinv_fst (X Y : Scheme.{u}) (h : X ⟶ Y) (W : Y.Etale) :
        (sbP h W).inv ≫ ((sb h).obj W).hom = pullback.fst h W.hom :=
      (cA ((sbP h W).inv ≫ ·) (smallEtaleBaseChangeIsoPullback_hom_fst h W).symm).trans
        (Iso.inv_hom_id_assoc (sbP h W) _)
    have hinv_snd (X Y : Scheme.{u}) (h : X ⟶ Y) (W : Y.Etale) :
        (sbP h W).inv ≫ sP h W = pullback.snd h W.hom :=
      (cA ((sbP h W).inv ≫ ·) (smallEtaleBaseChangeIsoPullback_hom_snd h W).symm).trans
        (Iso.inv_hom_id_assoc (sbP h W) _)
    have hfwd_hom : fwd ≫ ((sb π').obj V).hom ≫ f = ((sb π).obj (F_g.obj V)).hom :=
      (Category.assoc _ _ _).trans <| (cA (_ ≫ ·) ((Category.assoc _ _ _).symm.trans <|
        cA (· ≫ f) (hinv_fst P' T π' V))).trans <|
        (Category.assoc _ _ _).symm.trans <|
        (cA (· ≫ f) (pullback.lift_fst _ _ _)).trans (hPb.lift_fst _ _ _)
    have hfwd_proj : fwd ≫ sP π' V = sP π (F_g.obj V) :=
      (Category.assoc _ _ _).trans <| (cA (_ ≫ ·) (hinv_snd P' T π' V)).trans
        (pullback.lift_snd _ _ _)
    have hbwd_hom : bwd ≫ ((sb π).obj (F_g.obj V)).hom = ((sb π').obj V).hom ≫ f :=
      (Category.assoc _ _ _).trans <| (cA (_ ≫ ·) (hinv_fst P S π (F_g.obj V))).trans
        (pullback.lift_fst _ _ _)
    have hbwd_proj : bwd ≫ sP π (F_g.obj V) = sP π' V :=
      (Category.assoc _ _ _).trans <| (cA (_ ≫ ·) (hinv_snd P S π (F_g.obj V))).trans
        (pullback.lift_snd _ _ _)
    refine MorphismProperty.Over.isoMk
      { hom := fwd, inv := bwd
        hom_inv_id := smallEtaleBaseChange_scheme_hom_ext π (F_g.obj V)
          ((Category.assoc _ _ _).trans <| (cA (fwd ≫ ·) hbwd_proj).trans <|
            hfwd_proj.trans (Category.id_comp _).symm)
          ((Category.assoc _ _ _).trans <| (cA (fwd ≫ ·) hbwd_hom).trans <|
            hfwd_hom.trans (Category.id_comp _).symm)
        inv_hom_id := smallEtaleBaseChange_scheme_hom_ext π' V
          ((Category.assoc _ _ _).trans <| (cA (bwd ≫ ·) hfwd_proj).trans <|
            hbwd_proj.trans (Category.id_comp _).symm)
          (hPb.hom_ext ((Category.assoc _ _ _).trans <| (Category.assoc _ _ _).trans <|
              (cA (bwd ≫ ·) hfwd_hom).trans <| hbwd_hom.trans (Category.id_comp _).symm)
            ((Category.assoc _ _ _).trans <| (Category.assoc _ _ _).trans <| (cA ((bwd ≫ fwd) ≫ ·)
                (smallEtaleBaseChangeProj_comp_hom π' V).symm).trans <|
              (Category.assoc _ _ _).symm.trans <|
              (cA (· ≫ V.hom) ((Category.assoc _ _ _).trans <|
                (cA (bwd ≫ ·) hfwd_proj).trans hbwd_proj)).trans <|
              (smallEtaleBaseChangeProj_comp_hom π' V).trans (Category.id_comp _).symm)) }
      hfwd_hom
  have hSiteProj (V : T.Etale) : (siteIsoObj V).hom.left ≫ sP π' V = sP π (F_g.obj V) :=
    (Category.assoc _ _ _).trans <| (cA (_ ≫ ·) ((cA ((sbP π' V).inv ≫ ·)
        (smallEtaleBaseChangeIsoPullback_hom_snd π' V).symm).trans
        (Iso.inv_hom_id_assoc (sbP π' V) _))).trans (pullback.lift_snd _ _ _)
  let siteIso : F_g ⋙ sb π ≅ sb π' ⋙ F_f :=
    NatIso.ofComponents siteIsoObj fun {V₁ V₂} u ↦ MorphismProperty.Over.Hom.ext <|
      smallEtaleBaseChange_scheme_hom_ext π' V₂
        ((Category.assoc _ _ _).trans <| (cA (_ ≫ ·) (hSiteProj V₂)).trans <|
          (smallEtaleBaseChange_map_proj π (F_g.map u)).trans <|
          (cA (· ≫ u.left) (hSiteProj V₁).symm).trans <| (Category.assoc _ _ _).trans <|
          (cA ((siteIsoObj V₁).hom.left ≫ ·) (smallEtaleBaseChange_map_proj π' u).symm).trans
            (Category.assoc _ _ _).symm)
        (hPb.hom_ext ((Category.assoc _ _ _).trans <| (Category.assoc _ _ _).trans <|
            (cA (_ ≫ ·) (MorphismProperty.Over.w (siteIsoObj V₂).hom)).trans <|
            (MorphismProperty.Over.w ((sb π).map (F_g.map u))).trans <|
            (MorphismProperty.Over.w (siteIsoObj V₁).hom).symm.trans <|
            (cA ((siteIsoObj V₁).hom.left ≫ ·)
              (cA (· ≫ f) (MorphismProperty.Over.w ((sb π').map u)).symm)).trans <|
            (cA ((siteIsoObj V₁).hom.left ≫ ·) (Category.assoc _ _ _)).trans
              (Category.assoc _ _ _).symm)
          ((Category.assoc _ _ _).trans <| (Category.assoc _ _ _).trans <|
            (cA (_ ≫ ·) (cA ((siteIsoObj V₂).hom.left ≫ ·)
              (smallEtaleBaseChangeProj_comp_hom π' V₂).symm)).trans <|
            (cA (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
              (cA (· ≫ V₂.hom) (hSiteProj V₂)))).trans <|
            (Category.assoc _ _ _).symm.trans <|
            (cA (· ≫ V₂.hom) (smallEtaleBaseChange_map_proj π (F_g.map u))).trans <|
            (Category.assoc _ _ _).trans <|
            (cA (sP π (F_g.obj V₁) ≫ ·) (MorphismProperty.Over.w u)).trans <|
            (cA (· ≫ V₁.hom) (hSiteProj V₁).symm).trans <| (Category.assoc _ _ _).trans <|
            (cA ((siteIsoObj V₁).hom.left ≫ ·) ((smallEtaleBaseChangeProj_comp_hom π' V₁).trans <|
                cA (· ≫ π') (MorphismProperty.Over.w ((sb π').map u)).symm)).trans <|
            (cA ((siteIsoObj V₁).hom.left ≫ ·) (Category.assoc _ _ _)).trans
              (Category.assoc _ _ _).symm))
  let eRestBC : (Scheme.Etale.sheafRestrict U_g AddCommGrpCat.{u}).obj ((eF π).obj E) ≅
      (eF π').obj ((Scheme.Etale.sheafRestrict U_f AddCommGrpCat.{u}).obj E) :=
    ObjectProperty.isoMk _ (NatIso.ofComponents (fun V ↦ E.obj.mapIso (siteIso.app V.unop).symm.op)
      (fun {V₁ V₂} u ↦ (E.obj.map_comp _ _).symm.trans <| (cA E.obj.map op_comp.symm).trans <|
        (cA (fun φ : _ ⟶ _ ↦ E.obj.map φ.op) (siteIso.inv.naturality u.unop).symm).trans <|
        (cA E.obj.map op_comp).trans (E.obj.map_comp _ _)))
  have hKey : eRg.hom.app ((eF π).obj E) ≫ (bcSheafNat hPb.w).app E =
      eRestBC.hom ≫ (eF π').map (eRf.hom.app E) := by
    apply ((restrictAdj g).homEquiv _ _).injective
    have hL : (restrictAdj g).homEquiv _ _ (eRg.hom.app ((eF π).obj E) ≫ (bcSheafNat hPb.w).app E) =
        (eA g).homEquiv _ _ ((bcSheafNat hPb.w).app E) :=
      (Adjunction.homEquiv_unit (restrictAdj g) _ _ _).trans <|
        (cA (_ ≫ ·) ((eF g).map_comp _ _)).trans <| (Category.assoc _ _ _).symm.trans <|
        (cA (· ≫ _) (Adjunction.unit_leftAdjointUniq_hom_app (restrictAdj g)
          (eA g) ((eF π).obj E))).trans (Adjunction.homEquiv_unit (eA g) _ _ _).symm
    have hRf_unit : (eA f).unit.app E = (restrictAdj f).unit.app E ≫ (eF f).map (eRf.hom.app E) :=
      (Adjunction.unit_leftAdjointUniq_hom_app (restrictAdj f) (eA f) E).symm
    have hR := (restrictAdj g).homEquiv_naturality_right
      (X := (eF π).obj E) eRestBC.hom ((eF π').map (eRf.hom.app E))
    refine hL.trans (Eq.trans ?_ hR.symm)
    dsimp only [bcSheafNat, Functor.comp_obj]
    rw [Equiv.apply_symm_apply, hRf_unit]
    refine (cA (· ≫ _) ((eF π).map_comp _ _)).trans ?_
    rw [Category.assoc]
    have hnat : (eF π).map ((eF f).map (eRf.hom.app E)) ≫ (pC f π).inv.app ((eB f).obj E) ≫
          (pE hPb.w).hom.app ((eB f).obj E) ≫ (pC π' g).hom.app ((eB f).obj E) =
        ((pC f π).inv.app ((Scheme.Etale.sheafRestrict U_f AddCommGrpCat.{u}).obj E) ≫
          (pE hPb.w).hom.app ((Scheme.Etale.sheafRestrict U_f AddCommGrpCat.{u}).obj E) ≫
          (pC π' g).hom.app ((Scheme.Etale.sheafRestrict U_f AddCommGrpCat.{u}).obj E)) ≫
        (eF g).map ((eF π').map (eRf.hom.app E)) := by
      have h1 : (eF π).map ((eF f).map (eRf.hom.app E)) ≫ (pC f π).inv.app ((eB f).obj E) =
          (pC f π).inv.app ((Scheme.Etale.sheafRestrict U_f AddCommGrpCat.{u}).obj E) ≫
            (eF (f ≫ π)).map (eRf.hom.app E) := (pC f π).inv.naturality (eRf.hom.app E)
      have h2 : (eF (f ≫ π)).map (eRf.hom.app E) ≫ (pE hPb.w).hom.app ((eB f).obj E) =
          (pE hPb.w).hom.app ((Scheme.Etale.sheafRestrict U_f AddCommGrpCat.{u}).obj E) ≫
            (eF (π' ≫ g)).map (eRf.hom.app E) := (pE hPb.w).hom.naturality (eRf.hom.app E)
      have h3 : (eF (π' ≫ g)).map (eRf.hom.app E) ≫ (pC π' g).hom.app ((eB f).obj E) =
          (pC π' g).hom.app ((Scheme.Etale.sheafRestrict U_f AddCommGrpCat.{u}).obj E) ≫
            (eF g).map ((eF π').map (eRf.hom.app E)) := (pC π' g).hom.naturality (eRf.hom.app E)
      let x1 := (pE hPb.w).hom.app ((eB f).obj E) ≫ (pC π' g).hom.app ((eB f).obj E)
      let y1 := (pC f π).inv.app ((Scheme.Etale.sheafRestrict U_f AddCommGrpCat.{u}).obj E)
      let y2 := (pE hPb.w).hom.app ((Scheme.Etale.sheafRestrict U_f AddCommGrpCat.{u}).obj E)
      let y3 := (pC π' g).hom.app ((Scheme.Etale.sheafRestrict U_f AddCommGrpCat.{u}).obj E)
      exact (Category.assoc _ _ x1).symm.trans <| (cA (· ≫ x1) h1).trans <|
        (Category.assoc y1 _ x1).trans <| (cA (y1 ≫ ·) <| (Category.assoc _ _ _).symm.trans <|
          (cA (· ≫ (pC π' g).hom.app ((eB f).obj E)) h2).trans <| (Category.assoc y2 _ _).trans <|
          cA (y2 ≫ ·) h3).trans <| (Category.assoc y1 y2 _).symm.trans <|
        (Category.assoc (y1 ≫ y2) y3 _).symm.trans (cA (· ≫ _) (Category.assoc y1 y2 y3))
    refine (cA (_ ≫ ·) hnat).trans ((Category.assoc _ _ _).symm.trans (cA (· ≫ _) ?_))
    refine Eq.trans ?_ ((restrictAdj g).homEquiv_unit _ _ _).symm
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦ ?_))
    have hLHS : ((eF π).map ((restrictAdj f).unit.app E)).hom.app U ≫
          ((pC f π).inv.app ((Scheme.Etale.sheafRestrict U_f AddCommGrpCat.{u}).obj E)).hom.app U ≫
          ((pE hPb.w).hom.app
            ((Scheme.Etale.sheafRestrict U_f AddCommGrpCat.{u}).obj E)).hom.app U ≫
          ((pC π' g).hom.app
            ((Scheme.Etale.sheafRestrict U_f AddCommGrpCat.{u}).obj E)).hom.app U =
        E.obj.map ((restrictSiteAdj f).counit.app ((sb π).obj U.unop)).op ≫
          E.obj.map (F_f.map ((smallEtaleBaseChangeComp f π).hom.app U.unop)).op ≫
          E.obj.map (F_f.map ((smallEtaleBaseChangeEq hPb.w.symm).hom.app U.unop)).op ≫
          E.obj.map (F_f.map ((smallEtaleBaseChangeComp π' g).inv.app U.unop)).op :=
      cA (_ ≫ ·) <| (cA (· ≫ _) (smallEtalePushforwardComp_inv_app_app f π _ U)).trans <|
        cA (_ ≫ ·) <| (cA (· ≫ _) (pE_hom_app hPb.w _ U)).trans <|
        cA (_ ≫ ·) (pC_hom_app π' g _ U)
    have hRHS : ((restrictAdj g).unit.app ((eF π).obj E)).hom.app U ≫
          ((eF g).map eRestBC.hom).hom.app U =
        E.obj.map ((sb π).map ((restrictSiteAdj g).counit.app U.unop)).op ≫
          E.obj.map (siteIso.app ((sb g).obj U.unop)).inv.op := rfl
    refine hLHS.trans (Eq.trans ?_ hRHS.symm)
    simp only [← E.obj.map_comp, ← op_comp]
    congr 2
    apply smallEtaleBaseChange_hom_ext π
    have hbwd_p : (siteIsoObj ((sb g).obj U.unop)).inv.left ≫
        sP π (F_g.obj ((sb g).obj U.unop)) = sP π' ((sb g).obj U.unop) :=
      (Category.assoc _ _ _).trans <| (cA (_ ≫ ·) ((cA ((sbP π _).inv ≫ ·)
          (smallEtaleBaseChangeIsoPullback_hom_snd π _).symm).trans
          (Iso.inv_hom_id_assoc (sbP π _) _))).trans (pullback.lift_snd _ _ _)
    have hL1 : (((F_f.map ((smallEtaleBaseChangeComp π' g).inv.app U.unop) ≫
            F_f.map ((smallEtaleBaseChangeEq hPb.w.symm).hom.app U.unop)) ≫
          F_f.map ((smallEtaleBaseChangeComp f π).hom.app U.unop)) ≫
          (restrictSiteAdj f).counit.app ((sb π).obj U.unop)).left ≫ sP π U.unop =
        sP π' ((sb g).obj U.unop) ≫ sP g U.unop :=
      (Category.assoc _ _ _).trans <| (Category.assoc _ _ _).trans <|
        (Category.assoc _ _ _).trans <| (cA (_ ≫ ·) <| (cA (_ ≫ ·) <|
          smallEtaleBaseChangeComp_hom_proj f π U.unop).trans <|
          sbE_hom_proj hPb.w.symm U.unop).trans <| sbC_inv_proj π' g U.unop
    have hR1 : ((siteIso.app ((sb g).obj U.unop)).inv ≫
          (sb π).map ((restrictSiteAdj g).counit.app U.unop)).left ≫ sP π U.unop =
        sP π' ((sb g).obj U.unop) ≫ sP g U.unop :=
      (Category.assoc _ _ _).trans <|
        (cA (_ ≫ ·) (smallEtaleBaseChange_map_proj π
          ((restrictSiteAdj g).counit.app U.unop))).trans <|
        (Category.assoc _ _ _).symm.trans (cA (· ≫ sP g U.unop) hbwd_p)
    exact hL1.trans hR1.symm
  have hIsoComp : IsIso (eRg.hom.app ((eF π).obj E) ≫ (bcSheafNat hPb.w).app E) :=
    hKey ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ eRestBC.isIso_hom ((eF π').mapIso (eRf.app E)).isIso_hom
  exact IsIso.of_isIso_comp_left (eRg.hom.app ((eF π).obj E)) ((bcSheafNat hPb.w).app E)

/-- Global-sections base-change natural transformation
`Γ(Spec A, f^* π_* E) ⟶ Γ(ℙ^{N-1}_A, f_P^* E)` for any `f : Spec A ⟶ S`. -/
def projBaseChangeNat {S : Scheme.{u}} (A : Type u) [CommRing A]
    (f : Spec (.of A) ⟶ S) (N : ℕ) :
    ((projSpaceProj S N).smallEtalePushforward AddCommGrpCat.{u} ⋙
      PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} f ⋙
      Sheaf.Γ (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{u}) ⟶
    (PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} (projSpaceBaseChangeMap f N) ⋙
      Sheaf.Γ (projSpaceOver (Spec (.of A)) N).smallEtaleTopology AddCommGrpCat.{u}) :=
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (bcSheafNat (projSpaceBaseChangeMap_proj f N)) _ ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ (PaperLib.smallEtalePushforwardCompΓIso
      (projSpaceProj (Spec (.of A)) N)).hom

/-- Componentwise formula for `projBaseChangeNat`. -/
lemma projBaseChangeNat_app {S : Scheme.{u}} (A : Type u) [CommRing A]
    (f : Spec (.of A) ⟶ S) (N : ℕ)
    (E : Sheaf (projSpaceOver S N).smallEtaleTopology AddCommGrpCat.{u}) :
    (projBaseChangeNat A f N).app E =
      (Sheaf.Γ (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{u}).map
          ((bcSheafNat (projSpaceBaseChangeMap_proj f N)).app E) ≫
        (PaperLib.smallEtalePushforwardCompΓIso (projSpaceProj (Spec (.of A)) N)).hom.app
          ((PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u}
            (projSpaceBaseChangeMap f N)).obj E) :=
  (Category.id_comp _).trans (cA (_ ≫ ·) (Category.id_comp _))

private lemma bcSquare_topStage_comm {T S S₀ : Scheme.{u}} (g : T ⟶ S) (h₁ : S ⟶ S₀)
    (h₂ : T ⟶ S₀) (hw : g ≫ h₁ = h₂) (N : ℕ) (E : EtSh (projSpaceOver S₀ N))
    (hTPT_g : IsTerminal ((sb (projSpaceBaseChangeMap g N)).obj
      ((sb (projSpaceProj S N)).obj (Scheme.Etale.mk (𝟙 S))))) :
    let gP := projSpaceBaseChangeMap g N; let h₁P := projSpaceBaseChangeMap h₁ N
    let h₂P := projSpaceBaseChangeMap h₂ N
    let hwP : gP ≫ h₁P = h₂P :=
      (projSpaceBaseChangeMap_comp g h₁ N).symm.trans (cA (projSpaceBaseChangeMap · N) hw)
    let π₀ := projSpaceProj S₀ N; let πS := projSpaceProj S N; let πT := projSpaceProj T N
    let topS : S.Etale := Scheme.Etale.mk (𝟙 S); let topT : T.Etale := Scheme.Etale.mk (𝟙 T)
    let topPS : (projSpaceOver S N).Etale := (sb πS).obj topS
    let hTT := Scheme.Etale.mkIdTerminal T; let hTPT := isTerminalBaseChangeMkId πT
    let hTT_g := isTerminalBaseChangeMkId g
    let isoB := (bC g h₁).symm.app ((eF π₀).obj E) ≪≫ (bE hw).app ((eF π₀).obj E)
    let isoP := (bC gP h₁P).symm.app E ≪≫ (bE hwP).app E
    ((bcSheafNat (projSpaceBaseChangeMap_proj h₁ N)).app E).hom.app (op topS) ≫
        ((eA gP).homEquiv _ _ isoP.hom).hom.app (op topPS) ≫
        ((eB h₂P).obj E).obj.map (hTPT_g.uniqueUpToIso hTPT).inv.op =
      ((eA g).homEquiv _ _ isoB.hom).hom.app (op topS) ≫
        ((eB h₂).obj ((eF π₀).obj E)).obj.map (hTT_g.uniqueUpToIso hTT).inv.op ≫
        ((bcSheafNat (projSpaceBaseChangeMap_proj h₂ N)).app E).hom.app (op topT) := by
  intro gP h₁P h₂P hwP π₀ πS πT topS topT topPS hTT hTPT hTT_g isoB isoP
  let eT := hTT_g.uniqueUpToIso hTT
  have hw12 : (gP ≫ h₁P) ≫ π₀ = πT ≫ (g ≫ h₁) := by
    rw [hwP, hw]; exact projSpaceBaseChangeMap_proj h₂ N
  have hcomp := bcSheafNat_comp (projSpaceBaseChangeMap_proj h₁ N)
    (projSpaceBaseChangeMap_proj g N) hw12 E
  have hSheaf : isoB.hom ≫ (bcSheafNat (projSpaceBaseChangeMap_proj h₂ N)).app E =
      (eB g).map ((bcSheafNat (projSpaceBaseChangeMap_proj h₁ N)).app E) ≫
        (bcSheafNat (projSpaceBaseChangeMap_proj g N)).app ((eB h₁P).obj E) ≫
        (eF πT).map isoP.hom := by
    change ((bC g h₁).inv.app ((eF π₀).obj E) ≫ (bE hw).hom.app ((eF π₀).obj E)) ≫ _ =
      _ ≫ _ ≫ (eF πT).map ((bC gP h₁P).inv.app E ≫ (bE hwP).hom.app E)
    rw [← cancel_epi ((bC g h₁).hom.app ((eF π₀).obj E)), Category.assoc, Iso.hom_inv_id_app_assoc]
    have hpbEq_refl : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (F : EtSh Y),
        (bE (rfl : f = f)).hom.app F = 𝟙 _ := fun f F ↦ ((eA f).homEquiv F _).injective <| by
      have h := smallEtaleAdj_homEquiv_pullbackEq (rfl : f = f) (𝟙 ((eB f).obj F))
      rw [Category.comp_id] at h
      refine h.trans (by
        have hpf : (pE (rfl : f = f)).inv.app ((eB f).obj F) = 𝟙 _ :=
          ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦ by
            rw [smallEtalePushforwardEq_inv_app_app,
              show (smallEtaleBaseChangeEq (rfl : f = f)).hom.app U.unop =
                𝟙 _ from smallEtaleBaseChange_hom_ext f
                  ((sbE_hom_proj rfl U.unop).trans (Category.id_comp _).symm),
              op_id, ((eB f).obj F).obj.map_id]; rfl))
        rw [hpf, Category.comp_id])
    have hEq1 : ∀ {h₂' : T ⟶ S₀} {h₂P' : projSpaceOver T N ⟶ projSpaceOver S₀ N}
        (e1 : g ≫ h₁ = h₂') (e2 : gP ≫ h₁P = h₂P') (w : h₂P' ≫ π₀ = πT ≫ h₂'),
        (bE e1).hom.app ((eF π₀).obj E) ≫ (bcSheafNat w).app E =
          (bcSheafNat (by rw [e2, e1]; exact w)).app E ≫ (eF πT).map ((bE e2).hom.app E) := by
      rintro _ _ rfl rfl w
      rw [hpbEq_refl, hpbEq_refl, Category.id_comp, (eF πT).map_id]
      exact (Category.comp_id _).symm
    rw [hEq1 hw hwP (projSpaceBaseChangeMap_proj h₂ N), ← hcomp]
    simp only [Category.assoc, Functor.map_comp]; rfl
  have h1 := cA (fun α : _ ⟶ (eF πT).obj ((eB h₂P).obj E) ↦
    ((eA g).homEquiv _ _ α).hom.app (op topS)) hSheaf
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right] at h1
  have hbcG : (eA g).homEquiv ((eF πS).obj ((eB h₁P).obj E))
      ((eF πT).obj ((eB gP).obj ((eB h₁P).obj E)))
      ((bcSheafNat (projSpaceBaseChangeMap_proj g N)).app ((eB h₁P).obj E)) =
      (eF πS).map ((eA gP).unit.app ((eB h₁P).obj E)) ≫ (pC gP πS).inv.app _ ≫
        (pE (projSpaceBaseChangeMap_proj g N)).hom.app _ ≫ (pC πT g).hom.app _ :=
    Equiv.apply_symm_apply _ _
  dsimp only [Functor.comp_obj] at h1 hbcG
  rw [hbcG] at h1
  have hNat' : ((eB h₂).obj ((eF π₀).obj E)).obj.map (hTT_g.uniqueUpToIso hTT).inv.op ≫
      ((bcSheafNat (projSpaceBaseChangeMap_proj h₂ N)).app E).hom.app (op topT) =
      ((bcSheafNat (projSpaceBaseChangeMap_proj h₂ N)).app E).hom.app (op ((sb g).obj topS)) ≫
      ((eB h₂P).obj E).obj.map ((sb πT).map (hTT_g.uniqueUpToIso hTT).inv).op :=
    ((bcSheafNat (projSpaceBaseChangeMap_proj h₂ N)).app E).hom.naturality eT.inv.op
  refine Eq.trans ?_ (cA (_ ≫ ·) hNat').symm
  change _ = (((eA g).homEquiv _ _ isoB.hom).hom.app (op topS) ≫
    ((bcSheafNat (projSpaceBaseChangeMap_proj h₂ N)).app E).hom.app (op ((sb g).obj topS))) ≫
    ((eB h₂P).obj E).obj.map ((sb πT).map eT.inv).op
  rw [show ((eA g).homEquiv _ _ isoB.hom).hom.app (op topS) ≫
      ((bcSheafNat (projSpaceBaseChangeMap_proj h₂ N)).app E).hom.app (op ((sb g).obj topS)) =
      ((eA g).homEquiv _ _ isoB.hom ≫
        (eF g).map ((bcSheafNat (projSpaceBaseChangeMap_proj h₂ N)).app E)).hom.app (op topS) from
      rfl, h1]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    smallEtalePushforwardComp_inv_app_app, pC_hom_app, pE_hom_app]
  have hUnitP : ((eA gP).homEquiv _ _ isoP.hom).hom.app (op topPS) =
      ((eA gP).unit.app ((eB h₁P).obj E)).hom.app (op topPS) ≫
        isoP.hom.hom.app (op ((sb gP).obj topPS)) :=
    cA (fun α : _ ⟶ (eF gP).obj ((eB h₂P).obj E) ↦ α.hom.app (op topPS))
      (Adjunction.homEquiv_unit (eA gP) _ _ _)
  rw [hUnitP]
  let γ : (sb πT).obj ((sb g).obj topS) ⟶ (sb gP).obj topPS :=
    (smallEtaleBaseChangeComp πT g).inv.app topS ≫ (smallEtaleBaseChangeEq
        (projSpaceBaseChangeMap_proj g N).symm).hom.app topS ≫
      (smallEtaleBaseChangeComp gP πS).hom.app topS
  have hγ : ((eB gP).obj ((eB h₁P).obj E)).obj.map
        ((smallEtaleBaseChangeComp gP πS).hom.app topS).op ≫
      ((eB gP).obj ((eB h₁P).obj E)).obj.map ((smallEtaleBaseChangeEq
          (projSpaceBaseChangeMap_proj g N).symm).hom.app topS).op ≫
      ((eB gP).obj ((eB h₁P).obj E)).obj.map ((smallEtaleBaseChangeComp πT g).inv.app topS).op =
      ((eB gP).obj ((eB h₁P).obj E)).obj.map γ.op := by
    simp only [γ, op_comp, Functor.map_comp, Category.assoc]
  change ((bcSheafNat (projSpaceBaseChangeMap_proj h₁ N)).app E).hom.app (op topS) ≫
      (((eA gP).unit.app ((eB h₁P).obj E)).hom.app (op topPS) ≫
        isoP.hom.hom.app (op ((sb gP).obj topPS))) ≫
        ((eB h₂P).obj E).obj.map (hTPT_g.uniqueUpToIso hTPT).inv.op =
    ((bcSheafNat (projSpaceBaseChangeMap_proj h₁ N)).app E).hom.app (op topS) ≫
      (((eA gP).unit.app ((eB h₁P).obj E)).hom.app (op topPS) ≫
        (((eB gP).obj ((eB h₁P).obj E)).obj.map _ ≫ ((eB gP).obj ((eB h₁P).obj E)).obj.map _ ≫
          ((eB gP).obj ((eB h₁P).obj E)).obj.map _) ≫
        isoP.hom.hom.app (op ((sb πT).obj ((sb g).obj topS))) ≫
        ((eB h₂P).obj E).obj.map ((sb πT).map eT.inv).op)
  refine cA (((bcSheafNat (projSpaceBaseChangeMap_proj h₁ N)).app E).hom.app (op topS) ≫ ·) ?_
  refine (Category.assoc _ _ _).trans
    (cA (((eA gP).unit.app ((eB h₁P).obj E)).hom.app (op topPS) ≫ ·) ?_)
  have hNat : ((eB gP).obj ((eB h₁P).obj E)).obj.map γ.op ≫
        isoP.hom.hom.app (op ((sb πT).obj ((sb g).obj topS))) ≫
        ((eB h₂P).obj E).obj.map ((sb πT).map eT.inv).op =
      isoP.hom.hom.app (op ((sb gP).obj topPS)) ≫
        ((eB h₂P).obj E).obj.map (hTPT_g.uniqueUpToIso hTPT).inv.op := by
    have hN := isoP.hom.hom.naturality γ.op; dsimp only [Functor.comp_obj] at hN
    rw [reassoc_of% hN, ← ((eB h₂P).obj E).obj.map_comp, ← op_comp]
    congr 2; congr 1; exact hTPT_g.hom_ext _ _
  exact hNat.symm.trans (cA (· ≫ _) hγ.symm)

/-- Projective space `ℙ^{N-1}_S` over a quasi-compact base scheme `S` is quasi-compact. -/
lemma compactSpace_projSpaceOver (S : Scheme.{u}) [CompactSpace S] (N : ℕ) :
    CompactSpace (projSpaceOver S N) :=
  have : QuasiCompact (projSpaceProj S N) :=
    ⟨fun _ _ ↦ (@Scheme.Hom.isProperMap _ _ (projSpaceProj S N)
      (instIsProperProjSpaceProj S N).toUniversallyClosed).isCompact_preimage⟩
  QuasiCompact.compactSpace_of_compactSpace (projSpaceProj S N)

/-- Projective space `ℙ^{N-1}_S` over a quasi-separated base scheme `S` is quasi-separated. -/
lemma quasiSeparatedSpace_projSpaceOver (S : Scheme.{u}) [QuasiSeparatedSpace S] (N : ℕ) :
    QuasiSeparatedSpace (projSpaceOver S N) :=
  have : IsClosedImmersion (pullback.diagonal (projSpaceProj S N)) :=
    (instIsProperProjSpaceProj S N).toIsSeparated.isClosedImmersion_diagonal
  have : QuasiSeparated (projSpaceProj S N) := ⟨inferInstance⟩
  quasiSeparatedSpace_of_quasiSeparated (projSpaceProj S N)

/-- Structure morphism from stage `i` of the strict-Henselization diagram to `Spec R`. -/
@[expose] def shStageMap (R Ω₀ : Type u) [CommRing R] [Field Ω₀] [Algebra R Ω₀]
    (i : (SmallModel (Neighbourhood R Ω₀))ᵒᵖ) :
    (strictHenselizationBaseDiagram R Ω₀).obj i ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R
    ((equivSmallModel (Neighbourhood R Ω₀)).inverse.obj i.unop).obj.left))

/-- Transition compatibility of `shStageMap` along the strict-Henselization diagram. -/
@[simp] lemma shStageMap_comp (R Ω₀ : Type u) [CommRing R] [Field Ω₀] [Algebra R Ω₀]
    {j i} (u : j ⟶ i) :
    (strictHenselizationBaseDiagram R Ω₀).map u ≫ shStageMap R Ω₀ i = shStageMap R Ω₀ j := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _; rw [← Spec.map_comp]; congr 1
  apply CommRingCat.hom_ext; ext r
  exact ((equivSmallModel (Neighbourhood R Ω₀)).inverse.map u.unop).hom.left.hom.commutes r

/-- Limit-cone compatibility of `shStageMap` with `Spec (algebra R Ω₀) ⟶ Spec R`. -/
@[simp] lemma shStageMap_lim (R Ω₀ : Type u) [CommRing R] [Field Ω₀] [Algebra R Ω₀] (i) :
    (strictHenselizationBaseCone R Ω₀).π.app i ≫ shStageMap R Ω₀ i =
      Spec.map (CommRingCat.ofHom (algebraMap R (TauCeti.StrictHenselization.algebra R Ω₀))) := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _; rw [← Spec.map_comp]; congr 1
  apply CommRingCat.hom_ext; ext r
  exact (TauCeti.StrictHenselization.stage R Ω₀
    ((equivSmallModel (Neighbourhood R Ω₀)).inverse.obj i.unop)).commutes r

/-- Every stage morphism `shStageMap R Ω₀ i` is étale. -/
lemma shStageMap_etale (R Ω₀ : Type u) [CommRing R] [Field Ω₀] [Algebra R Ω₀] (i) :
    Etale (shStageMap R Ω₀ i) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr <| (RingHom.etale_algebraMap (R := R)
      (S := ((equivSmallModel (Neighbourhood R Ω₀)).inverse.obj i.unop).obj.left)).mpr
      (TauCeti.StrictHenselization.Neighbourhood.etale R Ω₀ _)

/-- For `A = StrictHenselization.algebra R Ω₀` and `f : Spec A ⟶ Spec R`, global-sections base
change `projBaseChangeNat` is an isomorphism on every abelian small étale sheaf `E` on
`ℙ^{N-1}_{Spec R}`. -/
lemma isIso_projBaseChangeNat_of_strictHenselization (R Ω₀ : Type u) [CommRing R] [Field Ω₀]
    [Algebra R Ω₀] (N : ℕ)
    (E : Sheaf (projSpaceOver (Spec (.of R)) N).smallEtaleTopology AddCommGrpCat.{u}) :
    let A := TauCeti.StrictHenselization.algebra R Ω₀
    let f : Spec (.of A) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R A))
    IsIso ((projBaseChangeNat A f N).app E) := by
  intro A f
  let _ := IsFiltered.of_equivalence (equivSmallModel (Neighbourhood R Ω₀))
  let D := strictHenselizationBaseDiagram R Ω₀
  let c := strictHenselizationBaseCone R Ω₀
  let hc := isLimitStrictHenselizationBaseCone R Ω₀
  let DP := projSpaceDiagram D N; let cP := projSpaceCone c N
  let hcP := isLimitProjSpaceCone c hc N
  have _ : ∀ {j i} (u : j ⟶ i), IsAffineHom (D.map u) := fun _ ↦ by
    change IsAffineHom (Spec.map _); infer_instance
  have _ : ∀ {j i} (u : j ⟶ i), IsAffineHom (DP.map u) := fun u ↦
    MorphismProperty.of_isPullback (isPullback_projSpaceBaseChange (D.map u) N).flip inferInstance
  let πR := projSpaceProj (Spec (.of R)) N; let πA := projSpaceProj (Spec (.of A)) N
  let fP := projSpaceBaseChangeMap f N
  let p := shStageMap R Ω₀
  have hp : ∀ {j i} (u : j ⟶ i), D.map u ≫ p i = p j := fun u ↦ shStageMap_comp R Ω₀ u
  have hpLim : ∀ i, c.π.app i ≫ p i = f := shStageMap_lim R Ω₀
  have hpEt : ∀ i, Etale (p i) := shStageMap_etale R Ω₀
  let pP (i) : DP.obj i ⟶ projSpaceOver (Spec (.of R)) N := projSpaceBaseChangeMap (p i) N
  have hpP : ∀ {j i} (u : j ⟶ i), DP.map u ≫ pP i = pP j := fun {j i} u ↦
    (projSpaceBaseChangeMap_comp (D.map u) (p i) N).symm.trans (cA (projSpaceBaseChangeMap · N)
      (hp u))
  have hpPLim : ∀ i, cP.π.app i ≫ pP i = fP := fun i ↦
    (projSpaceBaseChangeMap_comp (c.π.app i) (p i) N).symm.trans (cA (projSpaceBaseChangeMap · N)
      (hpLim i))
  let T_A : (Spec (.of A)).Etale := Scheme.Etale.mk (𝟙 (Spec (.of A)))
  let T_PA : (projSpaceOver (Spec (.of A)) N).Etale := (sb πA).obj T_A
  let hTA : IsTerminal T_A := Scheme.Etale.mkIdTerminal (Spec (.of A))
  let hTPA : IsTerminal T_PA := isTerminalBaseChangeMkId πA
  let eΓA := (Sheaf.ΓNatIsoSheafSections (etT (Spec (.of A))) AddCommGrpCat.{u} hTA).app
    ((eB f).obj ((πR.smallEtalePushforward AddCommGrpCat.{u}).obj E))
  let eΓA' := (Sheaf.ΓNatIsoSheafSections (etT (Spec (.of A))) AddCommGrpCat.{u} hTA).app
    ((eF πA).obj ((eB fP).obj E))
  let ePF := (PaperLib.smallEtalePushforwardCompΓIso πA).app ((eB fP).obj E)
  let eTarget := ePF.symm ≪≫ eΓA'
  have hEval : eΓA.inv ≫ (projBaseChangeNat A f N).app E ≫ eTarget.hom =
      ((bcSheafNat (projSpaceBaseChangeMap_proj f N)).app E).hom.app (op T_A) := by
    have hPBC : (projBaseChangeNat A f N).app E =
        (Sheaf.Γ (etT (Spec (.of A))) AddCommGrpCat.{u}).map
            ((bcSheafNat (projSpaceBaseChangeMap_proj f N)).app E) ≫ ePF.hom :=
      (Category.id_comp _).trans (cA (_ ≫ ·) (Category.id_comp _))
    have hNat : (Sheaf.Γ (etT (Spec (.of A))) AddCommGrpCat.{u}).map
          ((bcSheafNat (projSpaceBaseChangeMap_proj f N)).app E) ≫ eΓA'.hom =
        eΓA.hom ≫ ((bcSheafNat (projSpaceBaseChangeMap_proj f N)).app E).hom.app (op T_A) :=
      (Sheaf.ΓNatIsoSheafSections (etT (Spec (.of A))) AddCommGrpCat.{u} hTA).hom.naturality
        ((bcSheafNat (projSpaceBaseChangeMap_proj f N)).app E)
    exact (cA (eΓA.inv ≫ ·) <| (cA (· ≫ eTarget.hom) hPBC).trans <|
      (Category.assoc _ _ _).trans <|
      (cA (_ ≫ ·) (ePF.hom_inv_id_assoc eΓA'.hom)).trans hNat).trans (eΓA.inv_hom_id_assoc _)
  rw [← isIso_comp_left_iff eΓA.inv, ← isIso_comp_right_iff _ eTarget.hom, Category.assoc, hEval]
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
  let bcStage (i) : (eB (p i)).obj ((eF πR).obj E) ≅ (eF (projSpaceProj (D.obj i) N)).obj
      ((eB (pP i)).obj E) :=
    @asIso _ _ _ _ ((bcSheafNat (projSpaceBaseChangeMap_proj (p i) N)).app E)
      (have := hpEt i; isIso_bcSheafNat_of_etale (isPullback_projSpaceBaseChange (p i) N) E)
  let topStage (i) : (D.obj i).Etale := Scheme.Etale.mk (𝟙 (D.obj i))
  let topPStage (i) : (DP.obj i).Etale := (sb (projSpaceProj (D.obj i) N)).obj (topStage i)
  let hTopStage (i) : IsTerminal (topStage i) := Scheme.Etale.mkIdTerminal (D.obj i)
  let hTopPStage (i) : IsTerminal (topPStage i) := isTerminalBaseChangeMkId _
  let hTA_i (i) : IsTerminal ((sb (c.π.app i)).obj (topStage i)) :=
    isTerminalBaseChangeMkId (c.π.app i)
  let hTPA_i (i) : IsTerminal ((sb (cP.π.app i)).obj (topPStage i)) :=
    have := preservesFiniteLimits_smallEtaleBaseChange (cP.π.app i)
    (hTopPStage i).isTerminalObj (sb (cP.π.app i)) (topPStage i)
  have hStageComm (i) :
      (bcStage i).hom.hom.app (op (topStage i)) ≫ pbToLim pP E cP fP hpPLim i (topPStage i) ≫
        ((eB fP).obj E).obj.map ((hTPA_i i).uniqueUpToIso hTPA).inv.op =
      pbToLim p ((eF πR).obj E) c f hpLim i (topStage i) ≫
        ((eB f).obj ((eF πR).obj E)).obj.map ((hTA_i i).uniqueUpToIso hTA).inv.op ≫
        ((bcSheafNat (projSpaceBaseChangeMap_proj f N)).app E).hom.app (op T_A) :=
    bcSquare_topStage_comm (T := Spec (.of A)) (c.π.app i) (p i) f (hpLim i) N E (hTPA_i i)
  let hTPk_tr {k l} (v : k ⟶ l) : IsTerminal ((sb (DP.map v)).obj (topPStage l)) :=
    have := preservesFiniteLimits_smallEtaleBaseChange (DP.map v)
    (hTopPStage l).isTerminalObj (sb (DP.map v)) (topPStage l)
  have hTransComm {k l} (v : k ⟶ l) :
      (bcStage l).hom.hom.app (op (topStage l)) ≫ (pbTrans pP hpP E v).hom.app (op (topPStage l)) ≫
        ((eB (pP k)).obj E).obj.map ((hTPk_tr v).uniqueUpToIso (hTopPStage k)).inv.op =
      (pbTrans p hp ((eF πR).obj E) v).hom.app (op (topStage l)) ≫
        ((eB (p k)).obj ((eF πR).obj E)).obj.map
          ((isTerminalBaseChangeMkId (D.map v)).uniqueUpToIso (hTopStage k)).inv.op ≫
        (bcStage k).hom.hom.app (op (topStage k)) := by
    rw [pbTrans_homEquiv, pbTrans_homEquiv, pbTransIso_hom, pbTransIso_hom]
    exact bcSquare_topStage_comm (D.map v) (p l) (p k) (hp v) N E (hTPk_tr v)
  have hCompD (i) : CompactSpace (D.obj i) := by change CompactSpace (Spec _); infer_instance
  have hQSD (i) : QuasiSeparatedSpace (D.obj i) := by
    change QuasiSeparatedSpace (Spec _); infer_instance
  have hCompDP (i) : CompactSpace (DP.obj i) :=
    have := hCompD i; compactSpace_projSpaceOver (D.obj i) N
  have hQSDP (i) : QuasiSeparatedSpace (DP.obj i) :=
    have := hQSD i; quasiSeparatedSpace_projSpaceOver (D.obj i) N
  let hQTop (i) : PaperLib.EtaleCohomology.EtaleQCQS (D.obj i) :=
    ⟨topStage i, (PaperLib.EtaleCohomology.isQCQSEtale_iff (topStage i)).mpr ⟨hCompD i, hQSD i⟩⟩
  let hQPTop (i) : PaperLib.EtaleCohomology.EtaleQCQS (DP.obj i) :=
    ⟨topPStage i, (PaperLib.EtaleCohomology.isQCQSEtale_iff (topPStage i)).mpr <| by
      let eI := (hTopPStage i).uniqueUpToIso (Scheme.Etale.mkIdTerminal (DP.obj i))
      have : CompactSpace (Scheme.Etale.mk (𝟙 (DP.obj i))).left := hCompDP i
      have : QuasiSeparatedSpace (Scheme.Etale.mk (𝟙 (DP.obj i))).left := hQSDP i
      have : IsIso eI.hom.left :=
        ((Scheme.Etale.forget (DP.obj i) ⋙ Over.forget _).mapIso eI).isIso_hom
      exact ⟨QuasiCompact.compactSpace_of_compactSpace eI.hom.left,
        quasiSeparatedSpace_of_quasiSeparated eI.hom.left⟩⟩
  let i₀ : (SmallModel (Neighbourhood R Ω₀))ᵒᵖ := IsCofiltered.nonempty.some
  let φ := ((bcSheafNat (projSpaceBaseChangeMap_proj f N)).app E).hom.app (op T_A)
  have cC : ∀ {X Y Z : AddCommGrpCat.{u}} (u : X ⟶ Y) (v : Y ⟶ Z) (z : X), (u ≫ v) z = v (u z) :=
    fun _ _ _ ↦ rfl
  have hmap_eq_zero : ∀ {X : Scheme.{u}} {F : EtSh X} {U V : X.Etale} (e : U ≅ V)
      {y : F.obj.obj (op U)}, F.obj.map e.inv.op y = 0 → y = 0 := fun {X F U V} e {y} hy ↦ by
    have h := cA (F.obj.map e.hom.op) hy
    rw [← cC, ← F.obj.map_comp, ← op_comp, Iso.hom_inv_id, op_id, F.obj.map_id] at h
    exact h.trans (map_zero _)
  have hDescTop : ∀ {X : Scheme.{u}} {F : EtSh X} {U₀ U₁ U₂ U₃ : X.Etale}
      (e₀ : U₁ ≅ U₀) (e₁ : U₂ ≅ U₀) (a : U₁ ⟶ U₃) (b : U₂ ⟶ U₃), e₁.inv ≫ b = e₀.inv ≫ a →
      ∀ (x : F.obj.obj (op U₀)) (y : F.obj.obj (op U₃)),
        F.obj.map a.op y = F.obj.map e₀.hom.op x → F.obj.map e₁.inv.op (F.obj.map b.op y) = x :=
    fun {X F U₀ U₁ U₂ U₃} e₀ e₁ a b hterm x y hy ↦ by
      have hM : F.obj.map b.op ≫ F.obj.map e₁.inv.op = F.obj.map a.op ≫ F.obj.map e₀.inv.op := by
        rw [← F.obj.map_comp, ← op_comp, hterm, op_comp, F.obj.map_comp]
      have hId : F.obj.map e₀.hom.op ≫ F.obj.map e₀.inv.op = 𝟙 _ := by
        rw [← F.obj.map_comp, ← op_comp, Iso.inv_hom_id, op_id, F.obj.map_id]
      exact (cH hM y).trans ((cA _ hy).trans (cH hId x))
  constructor
  · refine (injective_iff_map_eq_zero φ.hom).mpr fun x hx ↦ ?_
    let x' := ((eB f).obj ((eF πR).obj E)).obj.map ((hTA_i i₀).uniqueUpToIso hTA).hom.op x
    obtain ⟨l, u, xl_u, hxl_u⟩ := pb_section_descend p hp ((eF πR).obj E) c hc f hpLim (hQTop i₀) x'
    let eDu := (isTerminalBaseChangeMkId (D.map u)).uniqueUpToIso (hTopStage l)
    let xl := ((eB (p l)).obj ((eF πR).obj E)).obj.map eDu.inv.op xl_u
    have hxl : ((eB f).obj ((eF πR).obj E)).obj.map ((hTA_i l).uniqueUpToIso hTA).inv.op
        (pbToLim p ((eF πR).obj E) c f hpLim l (topStage l) xl) = x :=
      (cA _ (cH (pbToLim_nat p ((eF πR).obj E) c f hpLim l eDu.inv) xl_u)).trans <|
        hDescTop ((hTA_i i₀).uniqueUpToIso hTA) ((hTA_i l).uniqueUpToIso hTA)
          (cbc c u (topStage i₀)).hom ((sb (c.π.app l)).map eDu.inv)
          (have := preservesFiniteLimits_smallEtaleBaseChange (c.π.app l)
           ((isTerminalBaseChangeMkId (D.map u)).isTerminalObj (sb (c.π.app l)) _).hom_ext _ _)
          x _ hxl_u
    let sl : (pbStage pP E l).obj.obj (op (topPStage l)) :=
      (bcStage l).hom.hom.app (op (topStage l)) xl
    have hsl0 : pbToLim pP E cP fP hpPLim l (topPStage l) sl = 0 := by
      have hsc := cH (hStageComm l) xl
      change ((eB fP).obj E).obj.map ((hTPA_i l).uniqueUpToIso hTPA).inv.op
          (pbToLim pP E cP fP hpPLim l (topPStage l) sl) =
        φ (((eB f).obj ((eF πR).obj E)).obj.map ((hTA_i l).uniqueUpToIso hTA).inv.op
          (pbToLim p ((eF πR).obj E) c f hpLim l (topStage l) xl)) at hsc
      exact hmap_eq_zero ((hTPA_i l).uniqueUpToIso hTPA) (hsc.trans (by rw [hxl]; exact hx))
    obtain ⟨k, v, hv⟩ := pb_vanish_descend pP hpP E cP hcP fP hpPLim (hQPTop l) sl hsl0
    have hvk : ((eB (p k)).obj ((eF πR).obj E)).obj.map
        ((isTerminalBaseChangeMkId (D.map v)).uniqueUpToIso (hTopStage k)).inv.op
        ((pbTrans p hp ((eF πR).obj E) v).hom.app (op (topStage l)) xl) = 0 := by
      have htc := cH (hTransComm v) xl
      change ((eB (pP k)).obj E).obj.map ((hTPk_tr v).uniqueUpToIso (hTopPStage k)).inv.op
          ((pbTrans pP hpP E v).hom.app (op (topPStage l)) sl) =
        (bcStage k).hom.hom.app (op (topStage k)) (((eB (p k)).obj ((eF πR).obj E)).obj.map
            ((isTerminalBaseChangeMkId (D.map v)).uniqueUpToIso (hTopStage k)).inv.op
            ((pbTrans p hp ((eF πR).obj E) v).hom.app (op (topStage l)) xl)) at htc
      have h0 : (bcStage k).hom.hom.app (op (topStage k)) _ = 0 :=
        htc.symm.trans ((cA (((eB (pP k)).obj E).obj.map
          ((hTPk_tr v).uniqueUpToIso (hTopPStage k)).inv.op) hv).trans (map_zero _))
      have hhi : (bcStage k).hom.hom.app (op (topStage k)) ≫
          (bcStage k).inv.hom.app (op (topStage k)) = 𝟙 _ :=
        cA (fun α : (eB (p k)).obj ((eF πR).obj E) ⟶ _ ↦ α.hom.app (op (topStage k)))
          (bcStage k).hom_inv_id
      exact (cH hhi _).symm.trans ((cA ((bcStage k).inv.hom.app (op (topStage k))) h0).trans
        (map_zero _))
    have hv_zero : (pbTrans p hp ((eF πR).obj E) v).hom.app (op (topStage l)) xl = 0 :=
      hmap_eq_zero ((isTerminalBaseChangeMkId (D.map v)).uniqueUpToIso (hTopStage k)) hvk
    have hlim0 : pbToLim p ((eF πR).obj E) c f hpLim l (topStage l) xl = 0 := by
      have hc0 := (cH (pbToLim_comp p hp ((eF πR).obj E) c f hpLim v (topStage l)) xl).symm
      change pbToLim p ((eF πR).obj E) c f hpLim l (topStage l) xl =
        ((eB f).obj ((eF πR).obj E)).obj.map _ (pbToLim p ((eF πR).obj E) c f hpLim k _
            ((pbTrans p hp ((eF πR).obj E) v).hom.app (op (topStage l)) xl)) at hc0
      rw [hc0, hv_zero]; exact (cA _ (map_zero _)).trans (map_zero _)
    rw [← hxl, hlim0]; exact map_zero _
  · intro t
    let t' := ((eB fP).obj E).obj.map ((hTPA_i i₀).uniqueUpToIso hTPA).hom.op t
    obtain ⟨l, u, sl_u, hsl_u⟩ := pb_section_descend pP hpP E cP hcP fP hpPLim (hQPTop i₀) t'
    let hTPl_u : IsTerminal ((sb (DP.map u)).obj (topPStage i₀)) :=
      have := preservesFiniteLimits_smallEtaleBaseChange (DP.map u)
      (hTopPStage i₀).isTerminalObj (sb (DP.map u)) (topPStage i₀)
    let eDPu := hTPl_u.uniqueUpToIso (hTopPStage l)
    let sl := ((eB (pP l)).obj E).obj.map eDPu.inv.op sl_u
    let xl := (bcStage l).inv.hom.app (op (topStage l)) sl
    refine ⟨((eB f).obj ((eF πR).obj E)).obj.map ((hTA_i l).uniqueUpToIso hTA).inv.op
      (pbToLim p ((eF πR).obj E) c f hpLim l (topStage l) xl), ?_⟩
    have hsc := (cH (hStageComm l) xl).symm
    change ((bcSheafNat (projSpaceBaseChangeMap_proj f N)).app E).hom.app (op T_A)
        (((eB f).obj ((eF πR).obj E)).obj.map ((hTA_i l).uniqueUpToIso hTA).inv.op
          (pbToLim p ((eF πR).obj E) c f hpLim l (topStage l) xl)) =
      ((eB fP).obj E).obj.map ((hTPA_i l).uniqueUpToIso hTPA).inv.op
        (pbToLim pP E cP fP hpPLim l (topPStage l)
          ((bcStage l).hom.hom.app (op (topStage l)) xl)) at hsc
    have hbc_cancel : (bcStage l).hom.hom.app (op (topStage l)) xl = sl :=
      cH (cA (fun α : (eF (projSpaceProj (D.obj l) N)).obj ((eB (pP l)).obj E) ⟶ _ ↦
        α.hom.app (op (topStage l))) (bcStage l).inv_hom_id) sl
    exact hsc.trans <| (cA _ (cA _ hbc_cancel)).trans <|
      (cA _ (cH (pbToLim_nat pP E cP fP hpPLim l eDPu.inv) sl_u)).trans <|
        hDescTop ((hTPA_i i₀).uniqueUpToIso hTPA) ((hTPA_i l).uniqueUpToIso hTPA)
          (cbc cP u (topPStage i₀)).hom ((sb (cP.π.app l)).map eDPu.inv)
          (have := preservesFiniteLimits_smallEtaleBaseChange (cP.π.app l)
           (hTPl_u.isTerminalObj (sb (cP.π.app l)) _).hom_ext _ _)
          t _ hsl_u

/-- Derived base-change natural transformation
`Rπ_{S*} ⋙ mapDPlus (f^* ⋙ Γ(Spec A)) ⟶ mapDPlus f_P^* ⋙ RΓ(ℙ^{N-1}_A)`
for any morphism `f : Spec A ⟶ S` from a strictly Henselian local scheme `Spec A`. -/
@[expose] def projBaseChangeDerived {S : Scheme.{u}} (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] (f : Spec (.of A) ⟶ S)
    (N : ℕ) [HasDerivedCategory (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf (projSpaceOver S N).smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf (projSpaceOver (Spec (.of A)) N).smallEtaleTopology
      AddCommGrpCat.{u})] [HasDerivedCategory AddCommGrpCat.{u}] :
    let πS := projSpaceProj S N; let _ := preservesFiniteColimits_Gamma_of_strictHenselian A
    (πS.smallEtalePushforward AddCommGrpCat.{u}).rightDerivedFunctorPlus ⋙
        mapDPlus (PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} f ⋙
          Sheaf.Γ (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{u}) ⟶
      mapDPlus (PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u}
          (projSpaceBaseChangeMap f N)) ⋙
        (Sheaf.Γ (projSpaceOver (Spec (.of A)) N).smallEtaleTopology
          AddCommGrpCat.{u}).rightDerivedFunctorPlus :=
  let _ := preservesFiniteColimits_Gamma_of_strictHenselian A
  let pfS := (projSpaceProj S N).smallEtalePushforward AddCommGrpCat.{u}
  let pb := PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} f
  let pbP := PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u}
    (projSpaceBaseChangeMap f N)
  let ΓA := Sheaf.Γ (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{u}
  let ΓPA := Sheaf.Γ (projSpaceOver (Spec (.of A)) N).smallEtaleTopology AddCommGrpCat.{u}
  let F₁ := pfS ⋙ (pb ⋙ ΓA)
  let ePlus := mapCochainComplexPlusCompIso pbP ΓPA (pbP ⋙ ΓPA) (Iso.refl _)
  let β : F₁.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⟶
      DerivedCategory.Plus.Q ⋙ (mapDPlus pbP ⋙ ΓPA.rightDerivedFunctorPlus) :=
    Functor.whiskerRight (NatTrans.mapCochainComplexPlus (projBaseChangeNat A f N))
        DerivedCategory.Plus.Q ≫
      Functor.whiskerRight ePlus.inv DerivedCategory.Plus.Q ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft pbP.mapCochainComplexPlus ΓPA.rightDerivedFunctorPlusUnit ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (mapDPlusFactors pbP).hom ΓPA.rightDerivedFunctorPlus ≫
      (Functor.associator _ _ _).hom
  (rightDerivedPlusCompExactIso pfS (pb ⋙ ΓA)).inv ≫
    F₁.rightDerivedFunctorPlus.rightDerivedDesc F₁.rightDerivedFunctorPlusUnit
      (CochainComplex.Plus.quasiIso _) _ β

instance instCommShiftProjBaseChangeDerived {S : Scheme.{u}} (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] (f : Spec (.of A) ⟶ S)
    (N : ℕ) [HasDerivedCategory (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf (projSpaceOver S N).smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf (projSpaceOver (Spec (.of A)) N).smallEtaleTopology
      AddCommGrpCat.{u})] [HasDerivedCategory AddCommGrpCat.{u}] :
    let _ := preservesFiniteColimits_Gamma_of_strictHenselian A
    NatTrans.CommShift (projBaseChangeDerived A f N) ℤ := by
  let _ := preservesFiniteColimits_Gamma_of_strictHenselian A
  dsimp only [projBaseChangeDerived]
  let fP := projSpaceBaseChangeMap f N
  let pfS := (projSpaceProj S N).smallEtalePushforward AddCommGrpCat.{u}
  let ΓA := Sheaf.Γ (etT (Spec (.of A))) AddCommGrpCat.{u}
  let ΓPA := Sheaf.Γ (etT (projSpaceOver (Spec (.of A)) N)) AddCommGrpCat.{u}
  let F₁ := pfS ⋙ (eB f ⋙ ΓA); let F₂ := eB fP ⋙ ΓPA
  let ePlus := mapCochainComplexPlusCompIso (eB fP) ΓPA F₂ (Iso.refl F₂)
  let β : F₁.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⟶
      DerivedCategory.Plus.Q ⋙ (mapDPlus (eB fP) ⋙ ΓPA.rightDerivedFunctorPlus) :=
    Functor.whiskerRight (NatTrans.mapCochainComplexPlus (projBaseChangeNat A f N))
        DerivedCategory.Plus.Q ≫
      Functor.whiskerRight ePlus.inv DerivedCategory.Plus.Q ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (eB fP).mapCochainComplexPlus ΓPA.rightDerivedFunctorPlusUnit ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (mapDPlusFactors (eB fP)).hom ΓPA.rightDerivedFunctorPlus ≫
      (Functor.associator _ _ _).hom
  have : NatTrans.CommShift (NatTrans.mapCochainComplexPlus (projBaseChangeNat A f N)) ℤ := by
    refine NatTrans.CommShift.of_comp_faithful (CochainComplex.Plus.ι AddCommGrpCat.{u}) ?_
    have hEq : Functor.whiskerRight (NatTrans.mapCochainComplexPlus (projBaseChangeNat A f N))
        (CochainComplex.Plus.ι AddCommGrpCat.{u}) = F₁.mapCochainComplexPlusCompι.hom ≫
        Functor.whiskerLeft (CochainComplex.Plus.ι _)
          (NatTrans.mapHomologicalComplex (projBaseChangeNat A f N) (.up ℤ)) ≫
        F₂.mapCochainComplexPlusCompι.inv := by ext K; rfl
    rw [hEq]; infer_instance
  have : NatTrans.CommShift ePlus.inv ℤ := NatTrans.CommShift.of_iso_inv ePlus ℤ
  have : NatTrans.CommShift (rightDerivedPlusCompExactIso pfS (eB f ⋙ ΓA)).inv ℤ :=
    NatTrans.CommShift.of_iso_inv (rightDerivedPlusCompExactIso pfS (eB f ⋙ ΓA)) ℤ
  have : NatTrans.CommShift β ℤ := by dsimp only [β]; infer_instance
  have : NatTrans.CommShift (F₁.rightDerivedFunctorPlus.rightDerivedDesc
      F₁.rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso _) _ β) ℤ :=
    NatTrans.CommShift.of_isRightDerivedFunctor F₁.rightDerivedFunctorPlusUnit
      β (𝟙 _) (CochainComplex.Plus.quasiIso _)
      ((F₁.rightDerivedFunctorPlus.rightDerived_fac F₁.rightDerivedFunctorPlusUnit
        (CochainComplex.Plus.quasiIso _) _ _).trans (Category.id_comp _).symm)
  exact NatTrans.CommShift.comp (τ := (rightDerivedPlusCompExactIso pfS (eB f ⋙ ΓA)).inv)
    (τ' := F₁.rightDerivedFunctorPlus.rightDerivedDesc F₁.rightDerivedFunctorPlusUnit
      (CochainComplex.Plus.quasiIso _) _ β) ℤ

/-- Compatibility of `projBaseChangeDerived` with `rightDerivedFunctorPlusUnit` and
`projBaseChangeNat` on every bounded-below cochain complex `K`. -/
lemma unit_comp_projBaseChangeDerived_app {S : Scheme.{u}} (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] (f : Spec (.of A) ⟶ S)
    (N : ℕ) [HasDerivedCategory (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf (projSpaceOver S N).smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf (projSpaceOver (Spec (.of A)) N).smallEtaleTopology
      AddCommGrpCat.{u})] [HasDerivedCategory AddCommGrpCat.{u}]
    (K : CochainComplex.Plus
      (Sheaf (projSpaceOver S N).smallEtaleTopology AddCommGrpCat.{u})) :
    let _ := preservesFiniteColimits_Gamma_of_strictHenselian A
    let pfS := (projSpaceProj S N).smallEtalePushforward AddCommGrpCat.{u}
    let pbP := PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u}
      (projSpaceBaseChangeMap f N)
    let ΓA := Sheaf.Γ (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{u}
    let ΓPA := Sheaf.Γ (projSpaceOver (Spec (.of A)) N).smallEtaleTopology AddCommGrpCat.{u}
    let G₁ := PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} f ⋙ ΓA
    (pfS ⋙ G₁).rightDerivedFunctorPlusUnit.app K ≫
        (rightDerivedPlusCompExactIso pfS G₁).hom.app (DerivedCategory.Plus.Q.obj K) ≫
        (projBaseChangeDerived A f N).app (DerivedCategory.Plus.Q.obj K) =
      DerivedCategory.Plus.Q.map
          ((NatTrans.mapCochainComplexPlus (projBaseChangeNat A f N)).app K ≫
            (mapCochainComplexPlusCompIso pbP ΓPA (pbP ⋙ ΓPA) (Iso.refl _)).inv.app K) ≫
        ΓPA.rightDerivedFunctorPlusUnit.app (pbP.mapCochainComplexPlus.obj K) ≫
        ΓPA.rightDerivedFunctorPlus.map ((mapDPlusFactors pbP).hom.app K) := by
  intro _ pfS pbP ΓA ΓPA G₁
  change (pfS ⋙ G₁).rightDerivedFunctorPlusUnit.app K ≫
    (rightDerivedPlusCompExactIso pfS G₁).hom.app (DerivedCategory.Plus.Q.obj K) ≫
    ((rightDerivedPlusCompExactIso pfS G₁).inv.app (DerivedCategory.Plus.Q.obj K) ≫
      (Functor.rightDerivedDesc (pfS ⋙ G₁).rightDerivedFunctorPlus
        (pfS ⋙ G₁).rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso _) _ _).app
        (DerivedCategory.Plus.Q.obj K)) = _
  rw [Iso.hom_inv_id_app_assoc, Functor.rightDerived_fac_app]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id,
    Category.assoc, DerivedCategory.Plus.Q.map_comp]; rfl

private abbrev sPlus (C : Type*) [Category* C] [Abelian C] (p : ℤ) (X : C) :
    CochainComplex.Plus C := ⟨(CochainComplex.singleFunctor C p).obj X, p, inferInstance⟩

private lemma ffWhiskerRight_preimageIso_hom {C D J : Type*} [Category* C] [Category* D]
    [Category* J] {F : C ⥤ D} (hF : F.FullyFaithful) {G H : J ⥤ C} (e : G ⋙ F ≅ H ⋙ F)
    (X : J) : F.map (((hF.whiskeringRight J).preimageIso e).hom.app X) = e.hom.app X :=
  NatTrans.congr_app ((hF.whiskeringRight J).map_preimage e.hom) X

private lemma ffWhiskerRight_preimageIso_inv {C D J : Type*} [Category* C] [Category* D]
    [Category* J] {F : C ⥤ D} (hF : F.FullyFaithful) {G H : J ⥤ C} (e : G ⋙ F ≅ H ⋙ F)
    (X : J) : F.map (((hF.whiskeringRight J).preimageIso e).inv.app X) = e.inv.app X :=
  NatTrans.congr_app ((hF.whiskeringRight J).map_preimage e.inv) X

private def toQSingle {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (p : ℤ) (X : C) : (DerivedCategory.Plus.singleFunctor C p).obj X ≅
      DerivedCategory.Plus.Q.obj (sPlus C p X) :=
  DerivedCategory.TStructure.t.plus.fullyFaithfulι.preimageIso
    ((DerivedCategory.Plus.singleFunctorιIso C p).app X ≪≫
      (DerivedCategory.singleFunctorIsoCompQ C p).app X ≪≫
      (DerivedCategory.Plus.QCompιIso C).symm.app (sPlus C p X))

private lemma toQSingle_ι_hom {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (p : ℤ) (X : C) : DerivedCategory.Plus.ι.map (toQSingle p X).hom =
      (DerivedCategory.Plus.singleFunctorιIso C p).hom.app X ≫
        (DerivedCategory.singleFunctorIsoCompQ C p).hom.app X ≫
        (DerivedCategory.Plus.QCompιIso C).inv.app (sPlus C p X) := by simp [toQSingle]

private lemma toQSingle_ι_inv {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (p : ℤ) (X : C) : DerivedCategory.Plus.ι.map (toQSingle p X).inv =
      (DerivedCategory.Plus.QCompιIso C).hom.app (sPlus C p X) ≫
        (DerivedCategory.singleFunctorIsoCompQ C p).inv.app X ≫
        (DerivedCategory.Plus.singleFunctorιIso C p).inv.app X := by simp [toQSingle]

private lemma mapCochainComplexPlusCompIso_inv_hom {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂]
    [Category* C₃] [Abelian C₁] [Abelian C₂] [Abelian C₃] (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃)
    [F.Additive] [G.Additive] (K : CochainComplex.Plus C₁) :
    ((mapCochainComplexPlusCompIso F G (F ⋙ G) (Iso.refl (F ⋙ G))).inv.app K).hom =
      (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).inv.app K.obj := by
  have h := ffWhiskerRight_preimageIso_inv (CochainComplex.Plus.fullyFaithfulι C₃)
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ G.mapCochainComplexPlusCompι ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight F.mapCochainComplexPlusCompι _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)) ≪≫
      (F ⋙ G).mapCochainComplexPlusCompι.symm) K
  exact h.trans (by simp [Functor.mapCochainComplexPlusCompι])

private lemma singlePlusRightDerivedComparison_eq {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [Abelian C₁] [Abelian C₂] [EnoughInjectives C₁] [HasDerivedCategory C₁] [HasDerivedCategory C₂]
    (F : C₁ ⥤ C₂) [F.Additive] (p : ℤ) (X : C₁) :
    singlePlusRightDerivedComparison F p X =
      (toQSingle p (F.obj X)).hom ≫ DerivedCategory.Plus.Q.map (ObjectProperty.homMk
          (X := sPlus C₂ p (F.obj X)) (Y := F.mapCochainComplexPlus.obj (sPlus C₁ p X))
          ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) p).inv.app X)) ≫
        F.rightDerivedFunctorPlusUnit.app (sPlus C₁ p X) ≫
        F.rightDerivedFunctorPlus.map (toQSingle p X).inv := rfl

private lemma mapDPlus_toQSingle_inv {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [Abelian C₁] [Abelian C₂] [HasDerivedCategory C₁] [HasDerivedCategory C₂]
    (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (p : ℤ) (X : C₁) :
    (mapDPlus F).map (toQSingle p X).inv =
      (mapDPlusFactors F).inv.app (sPlus C₁ p X) ≫ DerivedCategory.Plus.Q.map (ObjectProperty.homMk
          (X := F.mapCochainComplexPlus.obj (sPlus C₁ p X)) (Y := sPlus C₂ p (F.obj X))
          ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) p).hom.app X)) ≫
        (toQSingle p (F.obj X)).inv ≫ (mapDPlusSingleIso F p).inv.app X := by
  apply DerivedCategory.TStructure.t.plus.fullyFaithfulι.map_injective
  let α : F.mapCochainComplexPlus.obj (sPlus C₁ p X) ⟶ sPlus C₂ p (F.obj X) :=
    ObjectProperty.homMk ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) p).hom.app X)
  have hQ : DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map α) ≫
        (DerivedCategory.Plus.QCompιIso C₂).hom.app (sPlus C₂ p (F.obj X)) =
      (DerivedCategory.Plus.QCompιIso C₂).hom.app (F.mapCochainComplexPlus.obj (sPlus C₁ p X)) ≫
        DerivedCategory.Q.map α.hom := (DerivedCategory.Plus.QCompιIso C₂).hom.naturality α
  have hBody : F.mapDerivedCategory.map ((DerivedCategory.Plus.QCompιIso C₁).hom.app (sPlus C₁ p
      X) ≫
        (DerivedCategory.singleFunctorIsoCompQ C₁ p).inv.app X ≫
        (DerivedCategory.Plus.singleFunctorιIso C₁ p).inv.app X) =
      (F.mapDerivedCategory.map ((DerivedCategory.Plus.QCompιIso C₁).hom.app (sPlus C₁ p X)) ≫
        F.mapDerivedCategoryFactors.hom.app (sPlus C₁ p X).obj ≫
        (DerivedCategory.Plus.QCompιIso C₂).inv.app (F.mapCochainComplexPlus.obj (sPlus C₁ p X))) ≫
      DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map α) ≫
      ((DerivedCategory.Plus.QCompιIso C₂).hom.app (sPlus C₂ p (F.obj X)) ≫
        (DerivedCategory.singleFunctorIsoCompQ C₂ p).inv.app (F.obj X) ≫
        (DerivedCategory.Plus.singleFunctorιIso C₂ p).inv.app (F.obj X)) ≫
      ((DerivedCategory.Plus.singleFunctorιIso C₂ p).hom.app (F.obj X) ≫
        (F.mapDerivedCategorySingleFunctor p).inv.app X ≫
        F.mapDerivedCategory.map ((DerivedCategory.Plus.singleFunctorιIso C₁ p).inv.app X)) := by
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% hQ, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app_assoc]
    simp only [Functor.mapDerivedCategorySingleFunctor, Iso.trans_inv, Iso.symm_inv,
      NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerLeft_inv,
      Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.assoc,
      Iso.inv_hom_id_app_assoc]
    rw [← DerivedCategory.Q.map_comp_assoc]
    change _ = _ ≫ F.mapDerivedCategoryFactors.hom.app _ ≫ DerivedCategory.Q.map
        ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) p).hom.app X ≫
          (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) p).inv.app X) ≫
      F.mapDerivedCategoryFactors.inv.app _ ≫ _
    rw [Iso.hom_inv_id_app, show DerivedCategory.Q.map
          (𝟙 ((HomologicalComplex.single C₁ (.up ℤ) p ⋙
            F.mapHomologicalComplex (.up ℤ)).obj X)) = 𝟙 _ from
        CategoryTheory.Functor.map_id DerivedCategory.Q _]
    dsimp only [Functor.comp_obj]; rw [Category.id_comp, Iso.hom_inv_id_app_assoc]
  change F.mapDerivedCategory.map (DerivedCategory.Plus.ι.map (toQSingle p X).inv) =
    DerivedCategory.Plus.ι.map ((mapDPlusFactors F).inv.app (sPlus C₁ p X)) ≫
      DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map α) ≫
      DerivedCategory.Plus.ι.map (toQSingle p (F.obj X)).inv ≫
      DerivedCategory.Plus.ι.map ((mapDPlusSingleIso F p).inv.app X)
  rw [mapDPlusFactors_iota_inv, toQSingle_ι_inv, toQSingle_ι_inv, mapDPlusSingleIso_iota_inv]
  exact hBody

/-- Compatibility of `projBaseChangeDerived` with `singlePlusRightDerivedComparison` in any
cohomological degree `p : ℤ`. -/
lemma projBaseChangeDerived_singlePlusComparison {S : Scheme.{u}} (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] (f : Spec (.of A) ⟶ S)
    (N : ℕ) [HasDerivedCategory (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf (projSpaceOver S N).smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf (projSpaceOver (Spec (.of A)) N).smallEtaleTopology
      AddCommGrpCat.{u})]
    [HasDerivedCategory AddCommGrpCat.{u}] (p : ℤ)
    (E : Sheaf (projSpaceOver S N).smallEtaleTopology AddCommGrpCat.{u}) :
    let _ := preservesFiniteColimits_Gamma_of_strictHenselian A
    let πS := projSpaceProj S N; let fP := projSpaceBaseChangeMap f N
    let ΓA := Sheaf.Γ (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{u}
    let ΓPA := Sheaf.Γ (projSpaceOver (Spec (.of A)) N).smallEtaleTopology AddCommGrpCat.{u}
    let pfS := πS.smallEtalePushforward AddCommGrpCat.{u}
    let pbP := PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} fP
    let G₁ := PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} f ⋙ ΓA
    (mapDPlusSingleIso G₁ p).inv.app (pfS.obj E) ≫
      (mapDPlus G₁).map (singlePlusRightDerivedComparison pfS p E) ≫
      (projBaseChangeDerived A f N).app ((DerivedCategory.Plus.singleFunctor _ p).obj E) =
    (DerivedCategory.Plus.singleFunctor AddCommGrpCat.{u} p).map ((projBaseChangeNat A f N).app E) ≫
      singlePlusRightDerivedComparison ΓPA p (pbP.obj E) ≫
      ΓPA.rightDerivedFunctorPlus.map ((mapDPlusSingleIso pbP p).inv.app E) := by
  intro _ πS fP ΓA ΓPA pfS pbP G₁
  let F₁ := pfS ⋙ G₁; let F₂ := pbP ⋙ ΓPA
  let objP := sPlus (EtSh (projSpaceOver S N)) p E
  let toQP := toQSingle p E
  have hStep : (mapDPlusSingleIso G₁ p).inv.app (pfS.obj E) ≫
      (mapDPlus G₁).map (singlePlusRightDerivedComparison pfS p E) ≫
      (mapDPlus G₁).map (pfS.rightDerivedFunctorPlus.map toQP.hom) =
      (toQSingle p (F₁.obj E)).hom ≫ DerivedCategory.Plus.Q.map (ObjectProperty.homMk
          (X := sPlus AddCommGrpCat.{u} p (F₁.obj E)) (Y := F₁.mapCochainComplexPlus.obj objP)
          ((HomologicalComplex.singleMapHomologicalComplex F₁ (.up ℤ) p).inv.app E)) ≫
        F₁.rightDerivedFunctorPlusUnit.app objP ≫
        (rightDerivedPlusCompExactIso pfS G₁).hom.app (DerivedCategory.Plus.Q.obj objP) := by
    rw [unit_comp_rightDerivedPlusCompExactIso_hom pfS G₁ objP,
      singlePlusRightDerivedComparison_eq pfS p E]
    change _ ≫ (mapDPlus G₁).map (_ ≫ _ ≫ _ ≫ pfS.rightDerivedFunctorPlus.map toQP.inv) ≫
      (mapDPlus G₁).map (pfS.rightDerivedFunctorPlus.map toQP.hom) = _
    rw [← (mapDPlus G₁).map_comp, Category.assoc, Category.assoc, Category.assoc,
      ← pfS.rightDerivedFunctorPlus.map_comp, Iso.inv_hom_id, pfS.rightDerivedFunctorPlus.map_id,
      Category.comp_id]
    simp only [Functor.map_comp]
    rw [← Category.assoc ((mapDPlusSingleIso G₁ p).inv.app (pfS.obj E)),
      ← Category.assoc ((mapDPlusSingleIso G₁ p).inv.app (pfS.obj E) ≫ _),
      ← Category.assoc (toQSingle p (F₁.obj E)).hom,
      ← Category.assoc ((toQSingle p (F₁.obj E)).hom ≫ _),
      ← Category.assoc (((toQSingle p (F₁.obj E)).hom ≫ _) ≫ _)]
    refine cA (· ≫ (mapDPlus G₁).map (pfS.rightDerivedFunctorPlusUnit.app objP)) ?_
    let φ₁ : sPlus (EtSh S) p (pfS.obj E) ⟶ pfS.mapCochainComplexPlus.obj objP :=
      ObjectProperty.homMk
        ((HomologicalComplex.singleMapHomologicalComplex pfS (.up ℤ) p).inv.app E)
    let φ₂ : sPlus AddCommGrpCat.{u} p (F₁.obj E) ⟶
        G₁.mapCochainComplexPlus.obj (pfS.mapCochainComplexPlus.obj objP) :=
      ObjectProperty.homMk
          (X := sPlus AddCommGrpCat.{u} p (F₁.obj E)) (Y := F₁.mapCochainComplexPlus.obj objP)
          ((HomologicalComplex.singleMapHomologicalComplex F₁ (.up ℤ) p).inv.app E) ≫
        (mapCochainComplexPlusCompIso pfS G₁ F₁ (Iso.refl F₁)).inv.app objP
    rw [Category.assoc (toQSingle p (F₁.obj E)).hom, ← DerivedCategory.Plus.Q.map_comp]
    apply DerivedCategory.TStructure.t.plus.fullyFaithfulι.map_injective
    have hQ1 : DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map φ₁) ≫
          (DerivedCategory.Plus.QCompιIso (EtSh S)).hom.app (pfS.mapCochainComplexPlus.obj objP) =
        (DerivedCategory.Plus.QCompιIso (EtSh S)).hom.app (sPlus (EtSh S) p (pfS.obj E)) ≫
          DerivedCategory.Q.map φ₁.hom :=
      (DerivedCategory.Plus.QCompιIso (EtSh S)).hom.naturality φ₁
    have hQ2 : DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map φ₂) ≫
          (DerivedCategory.Plus.QCompιIso AddCommGrpCat.{u}).hom.app
            (G₁.mapCochainComplexPlus.obj (pfS.mapCochainComplexPlus.obj objP)) =
        (DerivedCategory.Plus.QCompιIso AddCommGrpCat.{u}).hom.app
            (sPlus AddCommGrpCat.{u} p (F₁.obj E)) ≫
          DerivedCategory.Q.map φ₂.hom :=
      (DerivedCategory.Plus.QCompιIso AddCommGrpCat.{u}).hom.naturality φ₂
    have hDF := G₁.mapDerivedCategoryFactors.inv.naturality φ₁.hom
    dsimp only [Functor.comp_map] at hDF
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
    change (DerivedCategory.Plus.ι.map ((mapDPlusSingleIso G₁ p).inv.app (pfS.obj E)) ≫
        G₁.mapDerivedCategory.map (DerivedCategory.Plus.ι.map (toQSingle p (pfS.obj E)).hom)) ≫
        G₁.mapDerivedCategory.map (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map φ₁)) =
      (DerivedCategory.Plus.ι.map (toQSingle p (F₁.obj E)).hom ≫
        DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map φ₂)) ≫
        DerivedCategory.Plus.ι.map
          ((mapDPlusFactors G₁).hom.app (pfS.mapCochainComplexPlus.obj objP))
    have hQ1' : (DerivedCategory.Plus.QCompιIso (EtSh S)).inv.app (sPlus (EtSh S) p (pfS.obj E)) ≫
          DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map φ₁) =
        DerivedCategory.Q.map φ₁.hom ≫ (DerivedCategory.Plus.QCompιIso (EtSh S)).inv.app
            (pfS.mapCochainComplexPlus.obj objP) := by
      rw [← cancel_mono ((DerivedCategory.Plus.QCompιIso (EtSh S)).hom.app _), Category.assoc,
        Category.assoc, Iso.inv_hom_id_app]
      dsimp only [Functor.comp_obj, ObjectProperty.ι_obj]
      rw [Category.comp_id, hQ1, Iso.inv_hom_id_app_assoc]
    have hBody : (((DerivedCategory.Plus.singleFunctorιIso AddCommGrpCat.{u} p).hom.app (F₁.obj E) ≫
            (G₁.mapDerivedCategorySingleFunctor p).inv.app (pfS.obj E) ≫
            G₁.mapDerivedCategory.map
              ((DerivedCategory.Plus.singleFunctorιIso (EtSh S) p).inv.app (pfS.obj E))) ≫
          G₁.mapDerivedCategory.map ((DerivedCategory.Plus.singleFunctorιIso (EtSh S) p).hom.app
              (pfS.obj E) ≫ (DerivedCategory.singleFunctorIsoCompQ (EtSh S) p).hom.app (pfS.obj E) ≫
            (DerivedCategory.Plus.QCompιIso (EtSh S)).inv.app (sPlus (EtSh S) p (pfS.obj E)))) ≫
          G₁.mapDerivedCategory.map (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map φ₁)) =
        (((DerivedCategory.Plus.singleFunctorιIso AddCommGrpCat.{u} p).hom.app (F₁.obj E) ≫
            (DerivedCategory.singleFunctorIsoCompQ AddCommGrpCat.{u} p).hom.app (F₁.obj E) ≫
            (DerivedCategory.Plus.QCompιIso AddCommGrpCat.{u}).inv.app
              (sPlus AddCommGrpCat.{u} p (F₁.obj E))) ≫
          DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map φ₂)) ≫
          ((DerivedCategory.Plus.QCompιIso AddCommGrpCat.{u}).hom.app
              (G₁.mapCochainComplexPlus.obj (pfS.mapCochainComplexPlus.obj objP)) ≫
            G₁.mapDerivedCategoryFactors.inv.app (pfS.mapCochainComplexPlus.obj objP).obj ≫
            G₁.mapDerivedCategory.map ((DerivedCategory.Plus.QCompιIso (EtSh S)).inv.app
              (pfS.mapCochainComplexPlus.obj objP))) := by
      simp only [Functor.map_comp, Category.assoc]
      rw [reassoc_of% hQ2, Iso.inv_hom_id_app_assoc,
        ← G₁.mapDerivedCategory.map_comp ((DerivedCategory.Plus.QCompιIso (EtSh S)).inv.app _),
        hQ1', G₁.mapDerivedCategory.map_comp]
      simp only [Functor.mapDerivedCategorySingleFunctor, Iso.trans_inv, Iso.symm_inv,
        NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerLeft_inv,
        Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app,
        Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.assoc]
      rw [← G₁.mapDerivedCategory.map_comp_assoc
          ((DerivedCategory.Plus.singleFunctorιIso (EtSh S) p).inv.app _),
        Iso.inv_hom_id_app, G₁.mapDerivedCategory.map_id, Category.id_comp,
        ← G₁.mapDerivedCategory.map_comp_assoc, Iso.inv_hom_id_app,
        G₁.mapDerivedCategory.map_id, Category.id_comp, ← reassoc_of% hDF,
        ← DerivedCategory.Q.map_comp_assoc]
      congr 3; congr 1
      change (HomologicalComplex.singleMapHomologicalComplex G₁ (.up ℤ) p).inv.app (pfS.obj E) ≫
          (G₁.mapHomologicalComplex (.up ℤ)).map
            ((HomologicalComplex.singleMapHomologicalComplex pfS (.up ℤ) p).inv.app E) =
        (HomologicalComplex.singleMapHomologicalComplex F₁ (.up ℤ) p).inv.app E ≫
          ((mapCochainComplexPlusCompIso pfS G₁ F₁ (Iso.refl F₁)).inv.app objP).hom
      rw [mapCochainComplexPlusCompIso_inv_hom,
        HomologicalComplex.singleMapHomologicalComplex_comp_inv_app pfS G₁ (.up ℤ) p E]
      ext n; simp [Functor.mapHomologicalComplexCompIso]; rfl
    rw [mapDPlusSingleIso_iota_inv, toQSingle_ι_hom, toQSingle_ι_hom, mapDPlusFactors_iota_hom]
    exact hBody
  have hLcancel : ((mapDPlusSingleIso G₁ p).inv.app (pfS.obj E) ≫
      (mapDPlus G₁).map (singlePlusRightDerivedComparison pfS p E)) ≫
      (projBaseChangeDerived A f N).app ((DerivedCategory.Plus.singleFunctor _ p).obj E) =
      ((mapDPlusSingleIso G₁ p).inv.app (pfS.obj E) ≫
        (mapDPlus G₁).map (singlePlusRightDerivedComparison pfS p E) ≫
        (mapDPlus G₁).map (pfS.rightDerivedFunctorPlus.map toQP.hom)) ≫
      (projBaseChangeDerived A f N).app (DerivedCategory.Plus.Q.obj objP) ≫
      ΓPA.rightDerivedFunctorPlus.map ((mapDPlus pbP).map toQP.inv) := by
    have hnat := (projBaseChangeDerived A f N).naturality toQP.hom
    dsimp only [Functor.comp_map] at hnat
    simp only [Category.assoc]
    rw [reassoc_of% hnat, ← ΓPA.rightDerivedFunctorPlus.map_comp, ← (mapDPlus pbP).map_comp,
      Iso.hom_inv_id, (mapDPlus pbP).map_id, ΓPA.rightDerivedFunctorPlus.map_id, Category.comp_id]
  have hDesc := unit_comp_projBaseChangeDerived_app A f N objP
  have hCh : ObjectProperty.homMk (X := sPlus AddCommGrpCat.{u} p (F₁.obj E))
        (Y := F₁.mapCochainComplexPlus.obj objP)
        ((HomologicalComplex.singleMapHomologicalComplex F₁ (.up ℤ) p).inv.app E) ≫
      (NatTrans.mapCochainComplexPlus (projBaseChangeNat A f N)).app objP ≫
      (mapCochainComplexPlusCompIso pbP ΓPA F₂ (Iso.refl F₂)).inv.app objP =
      ObjectProperty.homMk
        (X := sPlus AddCommGrpCat.{u} p (F₁.obj E)) (Y := sPlus AddCommGrpCat.{u} p (F₂.obj E))
        ((CochainComplex.singleFunctor AddCommGrpCat.{u} p).map ((projBaseChangeNat A f N).app E)) ≫
      ObjectProperty.homMk (X := sPlus AddCommGrpCat.{u} p (F₂.obj E))
        (Y := ΓPA.mapCochainComplexPlus.obj (sPlus _ p (pbP.obj E)))
        ((HomologicalComplex.singleMapHomologicalComplex ΓPA (.up ℤ) p).inv.app (pbP.obj E)) ≫
      ΓPA.mapCochainComplexPlus.map (ObjectProperty.homMk (X := sPlus _ p (pbP.obj E))
        (Y := pbP.mapCochainComplexPlus.obj objP)
        ((HomologicalComplex.singleMapHomologicalComplex pbP (.up ℤ) p).inv.app E)) := by
    refine ObjectProperty.hom_ext _ ?_
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
      NatTrans.mapCochainComplexPlus_app_hom, Functor.mapCochainComplexPlus_map_hom]
    dsimp only [πS, fP, F₁, F₂, pfS, G₁, pbP, ΓA, ΓPA]
    rw [mapCochainComplexPlusCompIso_inv_hom]
    change (HomologicalComplex.singleMapHomologicalComplex _ (.up ℤ) p).inv.app E ≫
        ((projBaseChangeNat A f N).mapHomologicalComplex (.up ℤ)).app
          ((HomologicalComplex.single _ (.up ℤ) p).obj E) ≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl _) (.up ℤ)).inv.app _ = _
    rw [HomologicalComplex.natTransMapHomologicalComplex_app_single_obj, Category.assoc,
      Category.assoc, Iso.inv_hom_id_app_assoc,
      HomologicalComplex.singleMapHomologicalComplex_comp_inv_app]
    ext n; simp [Functor.mapHomologicalComplexCompIso]
  have hToQNat : (toQSingle p (F₁.obj E)).hom ≫ DerivedCategory.Plus.Q.map (ObjectProperty.homMk
        (X := sPlus AddCommGrpCat.{u} p (F₁.obj E)) (Y := sPlus AddCommGrpCat.{u} p (F₂.obj E))
        ((CochainComplex.singleFunctor AddCommGrpCat.{u} p).map
          ((projBaseChangeNat A f N).app E))) =
      (DerivedCategory.Plus.singleFunctor AddCommGrpCat.{u} p).map
          ((projBaseChangeNat A f N).app E) ≫
        (toQSingle p (F₂.obj E)).hom := by
    apply DerivedCategory.TStructure.t.plus.fullyFaithfulι.map_injective
    have h1 := (DerivedCategory.Plus.singleFunctorιIso AddCommGrpCat.{u} p).hom.naturality
      ((projBaseChangeNat A f N).app E)
    have h2 := (DerivedCategory.singleFunctorIsoCompQ AddCommGrpCat.{u} p).hom.naturality
      ((projBaseChangeNat A f N).app E)
    have h3 := (DerivedCategory.Plus.QCompιIso AddCommGrpCat.{u}).inv.naturality
      (ObjectProperty.homMk
        (X := sPlus AddCommGrpCat.{u} p (F₁.obj E)) (Y := sPlus AddCommGrpCat.{u} p (F₂.obj E))
        ((CochainComplex.singleFunctor AddCommGrpCat.{u} p).map ((projBaseChangeNat A f N).app E)))
    dsimp only [Functor.comp_map] at h1 h2 h3
    change DerivedCategory.Plus.ι.map (toQSingle p (F₁.obj E)).hom ≫
        DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map _) =
      DerivedCategory.Plus.ι.map _ ≫ DerivedCategory.Plus.ι.map (toQSingle p (F₂.obj E)).hom
    rw [toQSingle_ι_hom, toQSingle_ι_hom, Category.assoc, Category.assoc, ← h3]
    change _ ≫ (DerivedCategory.singleFunctorIsoCompQ AddCommGrpCat.{u} p).hom.app _ ≫
      DerivedCategory.Q.map
        ((CochainComplex.singleFunctor AddCommGrpCat.{u} p).map ((projBaseChangeNat A f N).app E)) ≫
      _ = _
    dsimp only [Functor.comp_obj, πS, fP, F₁, F₂, pfS, G₁, pbP, ΓA, ΓPA] at h1 h2 ⊢
    rw [← reassoc_of% h2, ← reassoc_of% h1]; rfl
  have hNatU := ΓPA.rightDerivedFunctorPlusUnit.naturality (ObjectProperty.homMk
    (X := sPlus _ p (pbP.obj E)) (Y := pbP.mapCochainComplexPlus.obj objP)
    ((HomologicalComplex.singleMapHomologicalComplex pbP (.up ℤ) p).inv.app E))
  dsimp only [Functor.comp_map] at hNatU
  rw [← Category.assoc ((mapDPlusSingleIso G₁ p).inv.app _), hLcancel, hStep]
  simp only [Category.assoc]
  rw [reassoc_of% hDesc, ← DerivedCategory.Plus.Q.map_comp_assoc, hCh,
    DerivedCategory.Plus.Q.map_comp, DerivedCategory.Plus.Q.map_comp, Category.assoc,
    Category.assoc, reassoc_of% hToQNat, mapDPlus_toQSingle_inv pbP p E,
    ← ΓPA.rightDerivedFunctorPlus.map_comp]
  dsimp only [objP]
  rw [(mapDPlusFactors pbP).hom_inv_id_app_assoc, ΓPA.rightDerivedFunctorPlus.map_comp,
    ΓPA.rightDerivedFunctorPlus.map_comp, reassoc_of% hNatU,
    ← ΓPA.rightDerivedFunctorPlus.map_comp_assoc, ← DerivedCategory.Plus.Q.map_comp,
    ← ObjectProperty.homMk_comp]
  have hInv : ObjectProperty.homMk (X := sPlus _ p (pbP.obj E)) (Y := sPlus _ p (pbP.obj E))
        ((HomologicalComplex.singleMapHomologicalComplex pbP (.up ℤ) p).inv.app E ≫
          (HomologicalComplex.singleMapHomologicalComplex pbP (.up ℤ) p).hom.app E) = 𝟙 _ :=
    ObjectProperty.hom_ext _ (Iso.inv_hom_id_app _ E)
  rw [hInv, DerivedCategory.Plus.Q.map_id, ΓPA.rightDerivedFunctorPlus.map_id, Category.id_comp]
  refine cA (_ ≫ ·) ?_
  change _ ≫ _ ≫ _ ≫ _ ≫ _ = (_ ≫ _ ≫ _ ≫ _) ≫ _
  simp only [Category.assoc]; rfl
end EtaleBeckChevalleyAndDerivedBaseChange
end PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
