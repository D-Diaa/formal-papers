/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.EtaleDim.GenericPointPush
public import TauCeti.CategoryTheory.Sites.SheafCohomology.FreeYoneda
public import TauCeti.CategoryTheory.Sites.SheafCohomology.HigherDirectImage
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.Edge
public import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence

import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Site-Polymorphic Two-Row Leray Exactness and Connecting Sequences

This module builds the site-polymorphic connecting morphism
$\delta_S \colon u_* S_3 \to R^1 u_* S_1$ associated to a short exact sequence $S$ of abelian
sheaves along a continuous functor $u \colon C \to D$ between Grothendieck sites, establishes
exactness of the induced $R^1 u_*$ four-term sequence when $R^1 u_* S_2 = 0$, and derives the
two-row Leray vanishing theorems in degrees $q = 2$ and $q \ge 3$ when $R^k u_* \mathcal{F} = 0$
for all $k \ge 2$. These are then specialized to the generic-point pushforward
$j_* \colon \mathrm{EtSh}(K) \to \mathrm{EtSh}(R)$.

## References

* M. Artin, A. Grothendieck, J.-L. Verdier, *SGA 4, Tome 2*, LNM 270, Springer, 1972, Exp. V, VIII.
* J. S. Milne, *Étale Cohomology*, Princeton Univ. Press, 1980, Ch. III, §§1–2.
-/

public section

noncomputable section

universe u v w

open CategoryTheory Opposite AlgebraicGeometry Scheme TauCeti TauCeti.CategoryTheory Limits
  ZeroObject
open PaperLib.NumberTheory.Iwasawa.DedekindEtalePic
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EtaleYonedaCup
open PaperLib.NumberTheory.Iwasawa.EtaleDim.FieldEtaleGalois
open PaperLib.NumberTheory.Iwasawa.EtaleDim.StrictHenselPush
open PaperLib.NumberTheory.Iwasawa.EtaleDim.GenericPointVanishing
open PaperLib.NumberTheory.Iwasawa.EtaleDim.GenericPointPush

namespace PaperLib.NumberTheory.Iwasawa.EtaleDim.TwoRowLeray

/-! ### 1. Site-Polymorphic Presheaf Connecting Morphism and 2-Row Leray Exactness -/

section AbstractSite

variable {C : Type v} [Category.{u} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{u}]
variable {D : Type w} [Category.{u} D] {K : GrothendieckTopology D}
  [HasSheafify K AddCommGrpCat.{u}]

/-- Presheaf connecting morphism `S.X₃.obj ⟶ S.X₁.cohomologyPresheaf 1` for a short exact sequence
`S` of abelian sheaves on any site `(D, K)`. -/
@[expose] def sitePresheafConnectingDelta [HasExt.{u} (Sheaf K AddCommGrpCat.{u})]
    {S : ShortComplex (Sheaf K AddCommGrpCat.{u})} (hS : S.ShortExact) :
    S.X₃.obj ⟶ S.X₁.cohomologyPresheaf 1 where
  app U := AddCommGrpCat.ofHom
    { toFun := fun s ↦
        (Abelian.Ext.mk₀ ((freeYonedaSheafSectionsEquiv K U.unop S.X₃).symm s)).comp
          hS.extClass (zero_add 1)
      map_zero' := by
        change (Abelian.Ext.mk₀ ((freeYonedaSheafSectionsEquiv K U.unop S.X₃).symm 0)).comp
            hS.extClass (zero_add 1) = 0
        rw [map_zero, Abelian.Ext.mk₀_zero, Abelian.Ext.zero_comp]
      map_add' := fun a b ↦ by
        change (Abelian.Ext.mk₀ ((freeYonedaSheafSectionsEquiv K U.unop S.X₃).symm (a + b))).comp
            hS.extClass (zero_add 1) =
          (Abelian.Ext.mk₀ ((freeYonedaSheafSectionsEquiv K U.unop S.X₃).symm a)).comp
              hS.extClass (zero_add 1) +
            (Abelian.Ext.mk₀ ((freeYonedaSheafSectionsEquiv K U.unop S.X₃).symm b)).comp
              hS.extClass (zero_add 1)
        rw [map_add, Abelian.Ext.mk₀_add, Abelian.Ext.add_comp] }
  naturality {U V} i := by
    ext s
    have hR : (S.X₁.cohomologyPresheaf 1).map i
        ((Abelian.Ext.mk₀ ((freeYonedaSheafSectionsEquiv K U.unop S.X₃).symm s)).comp
          hS.extClass (zero_add 1)) =
        (Abelian.Ext.mk₀ ((freeYonedaSheafFunctor K).map i.unop)).comp
          ((Abelian.Ext.mk₀ ((freeYonedaSheafSectionsEquiv K U.unop S.X₃).symm s)).comp
            hS.extClass (zero_add 1)) (zero_add 1) :=
      Sheaf.cohomologyPresheaf_map_apply S.X₁ i.unop 1 _
    change (Abelian.Ext.mk₀ ((freeYonedaSheafSectionsEquiv K V.unop S.X₃).symm
        (S.X₃.obj.map i s))).comp hS.extClass (zero_add 1) =
      (S.X₁.cohomologyPresheaf 1).map i
        ((Abelian.Ext.mk₀ ((freeYonedaSheafSectionsEquiv K U.unop S.X₃).symm s)).comp
          hS.extClass (zero_add 1))
    rw [hR, ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
      Abelian.Ext.mk₀_comp_mk₀]
    congr 2
    apply (freeYonedaSheafSectionsEquiv K V.unop S.X₃).injective
    rw [freeYonedaSheafSectionsEquiv_naturality_left, AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply]; rfl

/-- Naturality of `sitePresheafConnectingDelta` along morphisms of short exact sequences. -/
theorem sitePresheafConnectingDelta_natural [HasExt.{u} (Sheaf K AddCommGrpCat.{u})]
    {S₁ S₂ : ShortComplex (Sheaf K AddCommGrpCat.{u})} (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact)
    (φ : S₁ ⟶ S₂) :
    φ.τ₃.hom ≫ sitePresheafConnectingDelta h₂ =
      sitePresheafConnectingDelta h₁ ≫ (Sheaf.cohomologyPresheafFunctor K 1).map φ.τ₁ := by
  ext U s
  let α : (freeYonedaSheafFunctor K).obj U.unop ⟶ S₁.X₃ :=
    (freeYonedaSheafSectionsEquiv K U.unop S₁.X₃).symm s
  have hL : (sitePresheafConnectingDelta h₂).app U (φ.τ₃.hom.app U s) =
      (Abelian.Ext.mk₀ (α ≫ φ.τ₃)).comp h₂.extClass (zero_add 1) := by
    change (Abelian.Ext.mk₀ ((freeYonedaSheafSectionsEquiv K U.unop S₂.X₃).symm
        (φ.τ₃.hom.app U s))).comp h₂.extClass (zero_add 1) = _
    rw [← freeYonedaSheafSectionsEquiv_symm_naturality_right]
  have hR : ((Sheaf.cohomologyPresheafFunctor K 1).map φ.τ₁).app U
      ((sitePresheafConnectingDelta h₁).app U s) =
      ((Abelian.Ext.mk₀ α).comp h₁.extClass (zero_add 1)).comp
        (Abelian.Ext.mk₀ φ.τ₁) (add_zero 1) :=
    rfl
  change (sitePresheafConnectingDelta h₂).app U (φ.τ₃.hom.app U s) =
    ((Sheaf.cohomologyPresheafFunctor K 1).map φ.τ₁).app U
      ((sitePresheafConnectingDelta h₁).app U s)
  rw [hL, hR]
  have hmk : Abelian.Ext.mk₀ (α ≫ φ.τ₃) =
      (Abelian.Ext.mk₀ α).comp (Abelian.Ext.mk₀ φ.τ₃) (zero_add 0) :=
    (Abelian.Ext.mk₀_comp_mk₀ α φ.τ₃).symm
  calc (Abelian.Ext.mk₀ (α ≫ φ.τ₃)).comp h₂.extClass (zero_add 1)
      = ((Abelian.Ext.mk₀ α).comp (Abelian.Ext.mk₀ φ.τ₃) (zero_add 0)).comp h₂.extClass
          (zero_add 1) := by rw [hmk]
    _ = (Abelian.Ext.mk₀ α).comp ((Abelian.Ext.mk₀ φ.τ₃).comp h₂.extClass (zero_add 1))
          (zero_add 1) :=
        Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1)
    _ = (Abelian.Ext.mk₀ α).comp (h₁.extClass.comp (Abelian.Ext.mk₀ φ.τ₁) (add_zero 1))
          (zero_add 1) := by rw [ShortComplex.ShortExact.extClass_naturality h₁ h₂ φ]
    _ = ((Abelian.Ext.mk₀ α).comp h₁.extClass (zero_add 1)).comp (Abelian.Ext.mk₀ φ.τ₁)
          (add_zero 1) :=
        (Abelian.Ext.comp_assoc _ _ _ (zero_add 1) (add_zero 1) (zero_add 1)).symm

private lemma g_comp_sitePresheafConnectingDelta [HasExt.{u} (Sheaf K AddCommGrpCat.{u})]
    {S : ShortComplex (Sheaf K AddCommGrpCat.{u})} (hS : S.ShortExact) :
    S.g.hom ≫ sitePresheafConnectingDelta hS = 0 := by
  ext U s
  let α : (freeYonedaSheafFunctor K).obj U.unop ⟶ S.X₂ :=
    (freeYonedaSheafSectionsEquiv K U.unop S.X₂).symm s
  have h1 : (sitePresheafConnectingDelta hS).app U (S.g.hom.app U s) =
      (Abelian.Ext.mk₀ (α ≫ S.g)).comp hS.extClass (zero_add 1) := by
    change (Abelian.Ext.mk₀ ((freeYonedaSheafSectionsEquiv K U.unop S.X₃).symm
        (S.g.hom.app U s))).comp hS.extClass (zero_add 1) = _
    rw [← freeYonedaSheafSectionsEquiv_symm_naturality_right]
  change (sitePresheafConnectingDelta hS).app U (S.g.hom.app U s) = 0
  rw [h1]
  have hmk : Abelian.Ext.mk₀ (α ≫ S.g) =
      (Abelian.Ext.mk₀ α).comp (Abelian.Ext.mk₀ S.g) (zero_add 0) :=
    (Abelian.Ext.mk₀_comp_mk₀ α S.g).symm
  rw [hmk, Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
    hS.comp_extClass, Abelian.Ext.comp_zero]; rfl

/-- Componentwise additive equivalence for `siteCohomologyPresheafShiftIsoOfInjective`. -/
@[expose] def siteCohomologyPresheafShiftEquiv [HasExt.{u} (Sheaf K AddCommGrpCat.{u})]
    {S : ShortComplex (Sheaf K AddCommGrpCat.{u})} (hS : S.ShortExact) [Injective S.X₂]
    (q : ℕ) (hq : 1 ≤ q) (U : D) :
    Abelian.Ext ((freeYonedaSheafFunctor K).obj U) S.X₃ q ≃+
      Abelian.Ext ((freeYonedaSheafFunctor K).obj U) S.X₁ (q + 1) :=
  let f : Abelian.Ext ((freeYonedaSheafFunctor K).obj U) S.X₃ q →+
      Abelian.Ext ((freeYonedaSheafFunctor K).obj U) S.X₁ (q + 1) :=
    { toFun := fun x ↦ x.comp hS.extClass rfl
      map_zero' := by rw [Abelian.Ext.zero_comp]
      map_add' := fun a b ↦ Abelian.Ext.add_comp a b hS.extClass rfl }
  AddEquiv.ofBijective f <| by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS x rfl hx
      obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
      have hsub := Abelian.Ext.subsingleton_of_injective ((freeYonedaSheafFunctor K).obj U) S.X₂ m
      have hy0 : y = 0 := hsub.elim y 0
      rw [hy0, Abelian.Ext.zero_comp] at hy
      exact hy.symm
    · intro z
      have hsub := Abelian.Ext.subsingleton_of_injective ((freeYonedaSheafFunctor K).obj U) S.X₂ q
      have hz0 : z.comp (Abelian.Ext.mk₀ S.f) (add_zero (q + 1)) = 0 := hsub.elim _ 0
      exact Abelian.Ext.covariant_sequence_exact₁ _ hS z hz0 rfl

/-- For an injective middle term `S.X₂`, postcomposition with `hS.extClass` induces an isomorphism
of cohomology presheaves `S.X₃.cohomologyPresheaf q ≅ S.X₁.cohomologyPresheaf (q + 1)` (`q ≥ 1`). -/
@[expose] def siteCohomologyPresheafShiftIsoOfInjective [HasExt.{u} (Sheaf K AddCommGrpCat.{u})]
    {S : ShortComplex (Sheaf K AddCommGrpCat.{u})} (hS : S.ShortExact) [Injective S.X₂]
    (q : ℕ) (hq : 1 ≤ q) :
    S.X₃.cohomologyPresheaf q ≅ S.X₁.cohomologyPresheaf (q + 1) :=
  NatIso.ofComponents (fun U ↦ (siteCohomologyPresheafShiftEquiv hS q hq U.unop).toAddCommGrpIso)
    (fun {U V} i ↦ by
      ext (x : Abelian.Ext ((freeYonedaSheafFunctor K).obj U.unop) S.X₃ q)
      exact Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ ((freeYonedaSheafFunctor K).map i.unop))
        x hS.extClass (zero_add q) rfl (zero_add (q + 1)))

end AbstractSite

section AbstractSitePush

variable {C : Type v} [Category.{u} C] {D : Type w} [Category.{u} D]

/-- Connecting morphism `δ_S : u_* S.X₃ ⟶ R^1 u_* S.X₁` for any continuous site functor `u`. -/
@[expose] def sitePushConnectingDelta (u : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) [u.IsContinuous J K]
    [HasSheafify J AddCommGrpCat.{u}] [HasSheafify K AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf K AddCommGrpCat.{u})] [HasInjectiveResolutions (Sheaf K AddCommGrpCat.{u})]
    {S : ShortComplex (Sheaf K AddCommGrpCat.{u})} (hS : S.ShortExact) :
    (u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj S.X₃ ⟶
      (u.sheafHigherDirectImage AddCommGrpCat.{u} J K 1).obj S.X₁ :=
  let sh := presheafToSheaf J AddCommGrpCat.{u}
  let push := u.sheafPushforwardContinuous AddCommGrpCat.{u} J K
  let ePre := (u.sheafPushforwardContinuousCompSheafToPresheafIso AddCommGrpCat.{u} J K).app S.X₃
  (asIso (sheafificationAdjunction J AddCommGrpCat.{u}).counit).inv.app (push.obj S.X₃) ≫
    sh.map (ePre.hom ≫ Functor.whiskerLeft u.op (sitePresheafConnectingDelta hS)) ≫
    (u.sheafHigherDirectImageObjIsoSheafify J K S.X₁ 1).inv

private lemma sitePush_g_comp_delta (u : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) [u.IsContinuous J K]
    [HasSheafify J AddCommGrpCat.{u}] [HasSheafify K AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf K AddCommGrpCat.{u})] [HasInjectiveResolutions (Sheaf K AddCommGrpCat.{u})]
    {S : ShortComplex (Sheaf K AddCommGrpCat.{u})} (hS : S.ShortExact) :
    (u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).map S.g ≫
      sitePushConnectingDelta u J K hS = 0 := by
  let sh := presheafToSheaf J AddCommGrpCat.{u}
  let push := u.sheafPushforwardContinuous AddCommGrpCat.{u} J K
  let counitIso := asIso (sheafificationAdjunction J AddCommGrpCat.{u}).counit
  let eIso := u.sheafPushforwardContinuousCompSheafToPresheafIso AddCommGrpCat.{u} J K
  have hnat : push.map S.g ≫ counitIso.inv.app (push.obj S.X₃) =
      counitIso.inv.app (push.obj S.X₂) ≫ sh.map (push.map S.g).hom :=
    counitIso.inv.naturality (push.map S.g)
  dsimp only [sitePushConnectingDelta]
  rw [← Category.assoc, hnat, Category.assoc, ← CategoryTheory.Functor.map_comp_assoc]
  have hnat_e : (push.map S.g).hom ≫ (eIso.app S.X₃).hom =
      (eIso.app S.X₂).hom ≫ Functor.whiskerLeft u.op S.g.hom :=
    eIso.hom.naturality S.g
  have hcomp : (push.map S.g).hom ≫
      ((eIso.app S.X₃).hom ≫ Functor.whiskerLeft u.op (sitePresheafConnectingDelta hS)) = 0 := by
    rw [← Category.assoc, hnat_e, Category.assoc]
    refine NatTrans.ext (funext fun U ↦ ?_)
    have h0 : S.g.hom.app (u.op.obj U) ≫ (sitePresheafConnectingDelta hS).app (u.op.obj U) = 0 :=
      NatTrans.congr_app (g_comp_sitePresheafConnectingDelta hS) (u.op.obj U)
    change (eIso.app S.X₂).hom.app U ≫
        (S.g.hom.app (u.op.obj U) ≫ (sitePresheafConnectingDelta hS).app (u.op.obj U)) = 0
    rw [h0, comp_zero]
  rw [hcomp, CategoryTheory.Functor.map_zero, zero_comp, comp_zero]

private lemma siteSheafFiber_counitInv_comp_iso_hom
    {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{u}]
    (Φ : GrothendieckTopology.Point.{u} J) (G : Sheaf J AddCommGrpCat.{u}) :
    (Φ.sheafFiber (A := AddCommGrpCat.{u})).map
        ((asIso (sheafificationAdjunction J AddCommGrpCat.{u}).counit).inv.app G) ≫
      (Φ.presheafToSheafCompSheafFiberIso AddCommGrpCat.{u}).hom.app G.obj =
    𝟙 ((Φ.presheafFiber (A := AddCommGrpCat.{u})).obj G.obj) := by
  let ε := (sheafificationAdjunction J AddCommGrpCat.{u}).counit
  let fib := Φ.sheafFiber (A := AddCommGrpCat.{u})
  let eFib := Φ.presheafToSheafCompSheafFiberIso AddCommGrpCat.{u}
  have htri : CategoryTheory.toSheafify J G.obj ≫ (ε.app G).hom = 𝟙 G.obj :=
    (sheafificationAdjunction J AddCommGrpCat.{u}).right_triangle_components G
  have hinv : eFib.inv.app G.obj ≫ fib.map ((asIso ε).hom.app G) =
      𝟙 ((Φ.presheafFiber (A := AddCommGrpCat.{u})).obj G.obj) := by
    have h1 := congrArg (Φ.presheafFiber (A := AddCommGrpCat.{u})).map htri
    simpa [eFib, fib, GrothendieckTopology.Point.presheafToSheafCompSheafFiberIso,
      GrothendieckTopology.Point.sheafFiber] using h1
  have hhi : fib.map ((asIso ε).hom.app G) ≫ fib.map ((asIso ε).inv.app G) =
      𝟙 (fib.obj ((sheafToPresheaf J AddCommGrpCat.{u} ⋙
        presheafToSheaf J AddCommGrpCat.{u}).obj G)) := by
    rw [← CategoryTheory.Functor.map_comp, (asIso ε).hom_inv_id_app G]
    exact CategoryTheory.Functor.map_id _ _
  have heq : fib.map ((asIso ε).inv.app G) = eFib.inv.app G.obj := by
    have h1 : eFib.inv.app G.obj ≫ (fib.map ((asIso ε).hom.app G) ≫ fib.map ((asIso ε).inv.app G)) =
        eFib.inv.app G.obj :=
      (congrArg (eFib.inv.app G.obj ≫ ·) hhi).trans (Category.comp_id _)
    have h2 : (eFib.inv.app G.obj ≫ fib.map ((asIso ε).hom.app G)) ≫ fib.map ((asIso ε).inv.app G) =
        fib.map ((asIso ε).inv.app G) :=
      (congrArg (· ≫ fib.map ((asIso ε).inv.app G)) hinv).trans (Category.id_comp _)
    exact h2.symm.trans ((Category.assoc _ _ _).trans h1)
  exact (congrArg (· ≫ eFib.hom.app G.obj) heq).trans (eFib.inv_hom_id_app G.obj)

private lemma sitePush_delta_stalk_eq (u : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) [u.IsContinuous J K]
    [HasSheafify J AddCommGrpCat.{u}] [HasSheafify K AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf K AddCommGrpCat.{u})] [HasInjectiveResolutions (Sheaf K AddCommGrpCat.{u})]
    {S : ShortComplex (Sheaf K AddCommGrpCat.{u})} (hS : S.ShortExact)
    (Φ : GrothendieckTopology.Point.{u} J) :
    let fib := Φ.sheafFiber (A := AddCommGrpCat.{u})
    let eFib := Φ.presheafToSheafCompSheafFiberIso AddCommGrpCat.{u}
    let eIso := u.sheafPushforwardContinuousCompSheafToPresheafIso AddCommGrpCat.{u} J K
    let hIso1 := u.sheafHigherDirectImageObjIsoSheafify J K S.X₁ 1
    let eR1 := fib.mapIso hIso1 ≪≫ eFib.app _
    fib.map (sitePushConnectingDelta u J K hS) ≫ eR1.hom =
      (Φ.presheafFiber (A := AddCommGrpCat.{u})).map
        ((eIso.app S.X₃).hom ≫ Functor.whiskerLeft u.op (sitePresheafConnectingDelta hS)) := by
  intro fib eFib eIso hIso1 eR1
  let push := u.sheafPushforwardContinuous AddCommGrpCat.{u} J K
  let ψ := (eIso.app S.X₃).hom ≫ Functor.whiskerLeft u.op (sitePresheafConnectingDelta hS)
  let cInv := (asIso (sheafificationAdjunction J AddCommGrpCat.{u}).counit).inv.app (push.obj S.X₃)
  have h1 : fib.map (sitePushConnectingDelta u J K hS) ≫ eR1.hom = fib.map cInv ≫
      (fib.map ((presheafToSheaf J AddCommGrpCat.{u}).map ψ) ≫
        eFib.hom.app (u.op ⋙ S.X₁.cohomologyPresheaf 1)) := by
    change fib.map (cInv ≫ (presheafToSheaf J AddCommGrpCat.{u}).map ψ ≫ hIso1.inv) ≫
        (fib.map hIso1.hom ≫ eFib.hom.app (u.op ⋙ S.X₁.cohomologyPresheaf 1)) = _
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      Category.assoc, Category.assoc,
      ← CategoryTheory.Functor.map_comp_assoc fib hIso1.inv hIso1.hom,
      hIso1.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  have h2 : fib.map ((presheafToSheaf J AddCommGrpCat.{u}).map ψ) ≫
        eFib.hom.app (u.op ⋙ S.X₁.cohomologyPresheaf 1) =
      eFib.hom.app (push.obj S.X₃).obj ≫ (Φ.presheafFiber (A := AddCommGrpCat.{u})).map ψ :=
    eFib.hom.naturality ψ
  have h3 : fib.map cInv ≫ eFib.hom.app (push.obj S.X₃).obj =
      𝟙 ((Φ.presheafFiber (A := AddCommGrpCat.{u})).obj (push.obj S.X₃).obj) :=
    siteSheafFiber_counitInv_comp_iso_hom Φ (push.obj S.X₃)
  have h4 : fib.map cInv ≫
        (fib.map ((presheafToSheaf J AddCommGrpCat.{u}).map ψ) ≫
          eFib.hom.app (u.op ⋙ S.X₁.cohomologyPresheaf 1)) =
      (fib.map cInv ≫ eFib.hom.app (push.obj S.X₃).obj) ≫
        (Φ.presheafFiber (A := AddCommGrpCat.{u})).map ψ :=
    (congrArg (fib.map cInv ≫ ·) h2).trans (Category.assoc _ _ _).symm
  have h5 : (fib.map cInv ≫ eFib.hom.app (push.obj S.X₃).obj) ≫
        (Φ.presheafFiber (A := AddCommGrpCat.{u})).map ψ =
      (Φ.presheafFiber (A := AddCommGrpCat.{u})).map ψ :=
    (congrArg (· ≫ (Φ.presheafFiber (A := AddCommGrpCat.{u})).map ψ) h3).trans (Category.id_comp _)
  exact h1.trans (h4.trans h5)

private lemma sitePush_delta_epi_at_point (u : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) [u.IsContinuous J K]
    [HasSheafify J AddCommGrpCat.{u}] [HasSheafify K AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf K AddCommGrpCat.{u})] [HasInjectiveResolutions (Sheaf K AddCommGrpCat.{u})]
    {S : ShortComplex (Sheaf K AddCommGrpCat.{u})} (hS : S.ShortExact)
    (hX₂ : Limits.IsZero ((u.sheafHigherDirectImage AddCommGrpCat.{u} J K 1).obj S.X₂))
    (Φ : GrothendieckTopology.Point.{u} J) :
    Epi ((Φ.sheafFiber (A := AddCommGrpCat.{u})).map (sitePushConnectingDelta u J K hS)) := by
  let push := u.sheafPushforwardContinuous AddCommGrpCat.{u} J K
  let fib := Φ.sheafFiber (A := AddCommGrpCat.{u})
  let eFib := Φ.presheafToSheafCompSheafFiberIso AddCommGrpCat.{u}
  let eIso := u.sheafPushforwardContinuousCompSheafToPresheafIso AddCommGrpCat.{u} J K
  let hIso1 := u.sheafHigherDirectImageObjIsoSheafify J K S.X₁ 1
  let hIso2 := u.sheafHigherDirectImageObjIsoSheafify J K S.X₂ 1
  let eR1 : fib.obj ((u.sheafHigherDirectImage AddCommGrpCat.{u} J K 1).obj S.X₁) ≅
      (Φ.presheafFiber (A := AddCommGrpCat.{u})).obj (u.op ⋙ S.X₁.cohomologyPresheaf 1) :=
    fib.mapIso hIso1 ≪≫ eFib.app _
  let eR2 : fib.obj ((u.sheafHigherDirectImage AddCommGrpCat.{u} J K 1).obj S.X₂) ≅
      (Φ.presheafFiber (A := AddCommGrpCat.{u})).obj (u.op ⋙ S.X₂.cohomologyPresheaf 1) :=
    fib.mapIso hIso2 ≪≫ eFib.app _
  have hδ_fib := sitePush_delta_stalk_eq u J K hS Φ
  rw [AddCommGrpCat.epi_iff_surjective]
  intro y
  obtain ⟨U, v, z, hz⟩ := Φ.toPresheafFiber_jointly_surjective (eR1.hom y)
  have hZero2 : Subsingleton ((Φ.presheafFiber (A := AddCommGrpCat.{u})).obj
      (u.op ⋙ S.X₂.cohomologyPresheaf 1)) :=
    AddCommGrpCat.isZero_iff_subsingleton.mp (Limits.IsZero.of_iso (fib.map_isZero hX₂) eR2.symm)
  have hz0 : Φ.toPresheafFiber U v (u.op ⋙ S.X₂.cohomologyPresheaf 1)
      (((Sheaf.cohomologyPresheafFunctor K 1).map S.f).app (op (u.obj U)) z) =
      Φ.toPresheafFiber U v (u.op ⋙ S.X₂.cohomologyPresheaf 1) 0 := hZero2.elim _ _
  obtain ⟨W, f, w, hfw, hfz⟩ := (Φ.toPresheafFiber_eq_iff' U v _ 0).mp hz0
  have hfz' : (((S.X₁.cohomologyPresheaf 1).map (u.map f).op z) :
      Abelian.Ext ((freeYonedaSheafFunctor K).obj (u.obj W)) S.X₁ 1).comp
      (Abelian.Ext.mk₀ S.f) (add_zero 1) = 0 := by
    have hnat := ConcreteCategory.congr_hom
      (((Sheaf.cohomologyPresheafFunctor K 1).map S.f).naturality (u.map f).op) z
    simp only [ConcreteCategory.comp_apply] at hnat
    change ((Sheaf.cohomologyPresheafFunctor K 1).map S.f).app (op (u.obj W))
        ((S.X₁.cohomologyPresheaf 1).map (u.map f).op z) = 0
    rw [hnat]
    exact hfz.trans (map_zero _)
  obtain ⟨α, hα⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hS
    ((S.X₁.cohomologyPresheaf 1).map (u.map f).op z) hfz' (zero_add 1)
  let α' : Abelian.Ext ((freeYonedaSheafFunctor K).obj (u.obj W)) S.X₃ 0 := α
  let s : S.X₃.obj.obj (op (u.obj W)) :=
    freeYonedaSheafSectionsEquiv K (u.obj W) S.X₃ (Abelian.Ext.addEquiv₀ α')
  let s' : (push.obj S.X₃).obj.obj (op W) := (eIso.app S.X₃).inv.app (op W) s
  refine ⟨Φ.toPresheafFiber W w (push.obj S.X₃).obj s', ?_⟩
  apply (AddEquiv.ofBijective eR1.hom.hom
    ((ConcreteCategory.isIso_iff_bijective eR1.hom).mp inferInstance)).injective
  change eR1.hom (fib.map (sitePushConnectingDelta u J K hS)
    (Φ.toPresheafFiber W w (push.obj S.X₃).obj s')) = eR1.hom y
  have hcomp : eR1.hom (fib.map (sitePushConnectingDelta u J K hS)
      (Φ.toPresheafFiber W w (push.obj S.X₃).obj s')) =
      (Φ.presheafFiber (A := AddCommGrpCat.{u})).map
        ((eIso.app S.X₃).hom ≫ Functor.whiskerLeft u.op (sitePresheafConnectingDelta hS))
        (Φ.toPresheafFiber W w (push.obj S.X₃).obj s') :=
    ConcreteCategory.congr_hom hδ_fib (Φ.toPresheafFiber W w (push.obj S.X₃).obj s')
  rw [hcomp]
  have hnat : (Φ.presheafFiber (A := AddCommGrpCat.{u})).map
        ((eIso.app S.X₃).hom ≫ Functor.whiskerLeft u.op (sitePresheafConnectingDelta hS))
        (Φ.toPresheafFiber W w (push.obj S.X₃).obj s') =
      Φ.toPresheafFiber W w (u.op ⋙ S.X₁.cohomologyPresheaf 1)
        (((eIso.app S.X₃).hom ≫ Functor.whiskerLeft u.op (sitePresheafConnectingDelta hS)).app
          (op W) s') :=
    ConcreteCategory.congr_hom
      (Φ.toPresheafFiber_naturality ((eIso.app S.X₃).hom ≫
        Functor.whiskerLeft u.op (sitePresheafConnectingDelta hS)) W w) s'
  rw [hnat]
  have hinv : (eIso.app S.X₃).hom.app (op W) s' = s :=
    ConcreteCategory.congr_hom ((eIso.app S.X₃).inv_hom_id_app (op W)) s
  have hval : (sitePresheafConnectingDelta hS).app (op (u.obj W)) s =
      (S.X₁.cohomologyPresheaf 1).map (u.map f).op z := by
    change (Abelian.Ext.mk₀ ((freeYonedaSheafSectionsEquiv K (u.obj W) S.X₃).symm s)).comp
        hS.extClass (zero_add 1) = _
    have hs' : (freeYonedaSheafSectionsEquiv K (u.obj W) S.X₃).symm s =
        Abelian.Ext.addEquiv₀ α' := AddEquiv.symm_apply_apply _ _
    rw [hs', Abelian.Ext.mk₀_addEquiv₀_apply]
    exact hα
  have hres : ((eIso.app S.X₃).hom ≫
      Functor.whiskerLeft u.op (sitePresheafConnectingDelta hS)).app (op W) s' =
      (u.op ⋙ S.X₁.cohomologyPresheaf 1).map f.op z := by
    change (sitePresheafConnectingDelta hS).app (op (u.obj W))
        ((eIso.app S.X₃).hom.app (op W) s') = _
    rw [hinv, hval]; rfl
  rw [hres, ← hz]
  have hw := ConcreteCategory.congr_hom
    (Φ.toPresheafFiber_w f w (u.op ⋙ S.X₁.cohomologyPresheaf 1)) z
  simp only [ConcreteCategory.comp_apply] at hw
  rw [hfw] at hw
  exact hw

private lemma sitePush_r1_exact_at_point (u : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) [u.IsContinuous J K]
    [HasSheafify J AddCommGrpCat.{u}] [HasSheafify K AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf K AddCommGrpCat.{u})] [HasInjectiveResolutions (Sheaf K AddCommGrpCat.{u})]
    {S : ShortComplex (Sheaf K AddCommGrpCat.{u})} (hS : S.ShortExact)
    (Φ : GrothendieckTopology.Point.{u} J) :
    let push := u.sheafPushforwardContinuous AddCommGrpCat.{u} J K
    let jf := push.map S.f
    let ιC : cokernel jf ⟶ push.obj S.X₃ :=
      cokernel.desc jf (push.map S.g)
        (by rw [← CategoryTheory.Functor.map_comp, S.zero, CategoryTheory.Functor.map_zero])
    let δ := sitePushConnectingDelta u J K hS
    ((ShortComplex.mk ιC δ (by
      apply coequalizer.hom_ext; rw [cokernel.π_desc_assoc, comp_zero]
      exact sitePush_g_comp_delta u J K hS)).map
        (Φ.sheafFiber (A := AddCommGrpCat.{u}))).Exact := by
  intro push jf ιC δ
  let fib := Φ.sheafFiber (A := AddCommGrpCat.{u})
  let eFib := Φ.presheafToSheafCompSheafFiberIso AddCommGrpCat.{u}
  let eIso := u.sheafPushforwardContinuousCompSheafToPresheafIso AddCommGrpCat.{u} J K
  let hIso1 := u.sheafHigherDirectImageObjIsoSheafify J K S.X₁ 1
  let eR1 : fib.obj ((u.sheafHigherDirectImage AddCommGrpCat.{u} J K 1).obj S.X₁) ≅
      (Φ.presheafFiber (A := AddCommGrpCat.{u})).obj (u.op ⋙ S.X₁.cohomologyPresheaf 1) :=
    fib.mapIso hIso1 ≪≫ eFib.app _
  have hδ_fib := sitePush_delta_stalk_eq u J K hS Φ
  rw [ShortComplex.ab_exact_iff]
  intro x₃ hx₃
  obtain ⟨U, v, s', rfl⟩ := Φ.toPresheafFiber_jointly_surjective x₃
  have hx₃' : (Φ.presheafFiber (A := AddCommGrpCat.{u})).map
      ((eIso.app S.X₃).hom ≫ Functor.whiskerLeft u.op (sitePresheafConnectingDelta hS))
      (Φ.toPresheafFiber U v (push.obj S.X₃).obj s') = 0 := by
    have hc : eR1.hom (fib.map δ (Φ.toPresheafFiber U v (push.obj S.X₃).obj s')) =
        (Φ.presheafFiber (A := AddCommGrpCat.{u})).map
          ((eIso.app S.X₃).hom ≫ Functor.whiskerLeft u.op (sitePresheafConnectingDelta hS))
          (Φ.toPresheafFiber U v (push.obj S.X₃).obj s') :=
      ConcreteCategory.congr_hom hδ_fib (Φ.toPresheafFiber U v (push.obj S.X₃).obj s')
    change fib.map δ (Φ.toPresheafFiber U v (push.obj S.X₃).obj s') = 0 at hx₃
    exact hc.symm.trans (by rw [hx₃, map_zero])
  have hnat0 : (Φ.presheafFiber (A := AddCommGrpCat.{u})).map
        ((eIso.app S.X₃).hom ≫ Functor.whiskerLeft u.op (sitePresheafConnectingDelta hS))
        (Φ.toPresheafFiber U v (push.obj S.X₃).obj s') =
      Φ.toPresheafFiber U v (u.op ⋙ S.X₁.cohomologyPresheaf 1)
        ((sitePresheafConnectingDelta hS).app (op (u.obj U))
          ((eIso.app S.X₃).hom.app (op U) s')) :=
    ConcreteCategory.congr_hom
      (Φ.toPresheafFiber_naturality ((eIso.app S.X₃).hom ≫
        Functor.whiskerLeft u.op (sitePresheafConnectingDelta hS)) U v) s'
  have hx₃'' : Φ.toPresheafFiber U v (u.op ⋙ S.X₁.cohomologyPresheaf 1)
      ((sitePresheafConnectingDelta hS).app (op (u.obj U)) ((eIso.app S.X₃).hom.app (op U) s')) =
      Φ.toPresheafFiber U v (u.op ⋙ S.X₁.cohomologyPresheaf 1) 0 :=
    (hnat0.symm.trans hx₃').trans (map_zero _).symm
  obtain ⟨W, f, w, hfw, hfz⟩ := (Φ.toPresheafFiber_eq_iff' U v _ 0).mp hx₃''
  let sW : S.X₃.obj.obj (op (u.obj W)) :=
    S.X₃.obj.map (u.map f).op ((eIso.app S.X₃).hom.app (op U) s')
  have hδsW : (Abelian.Ext.mk₀ ((freeYonedaSheafSectionsEquiv K (u.obj W) S.X₃).symm sW)).comp
      hS.extClass (zero_add 1) = 0 := by
    have hnatd := ConcreteCategory.congr_hom
      ((sitePresheafConnectingDelta hS).naturality (u.map f).op) ((eIso.app S.X₃).hom.app (op U) s')
    simp only [ConcreteCategory.comp_apply] at hnatd
    change (sitePresheafConnectingDelta hS).app (op (u.obj W)) sW = 0
    rw [hnatd]
    exact hfz.trans (map_zero _)
  obtain ⟨β, hβ⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS
    (Abelian.Ext.mk₀ ((freeYonedaSheafSectionsEquiv K (u.obj W) S.X₃).symm sW)) (zero_add 1) hδsW
  let tW : S.X₂.obj.obj (op (u.obj W)) :=
    freeYonedaSheafSectionsEquiv K (u.obj W) S.X₂ (Abelian.Ext.addEquiv₀ β)
  have hgtW : S.g.hom.app (op (u.obj W)) tW = sW := by
    dsimp only [tW]
    rw [← freeYonedaSheafSectionsEquiv_naturality_right]
    have hβ' : Abelian.Ext.addEquiv₀ β ≫ S.g =
        (freeYonedaSheafSectionsEquiv K (u.obj W) S.X₃).symm sW :=
      (TauCeti.ext_addEquiv₀_comp_mk₀ β S.g).symm.trans <|
        (congrArg Abelian.Ext.addEquiv₀ hβ).trans (Abelian.Ext.addEquiv₀.apply_symm_apply _)
    rw [hβ', AddEquiv.apply_symm_apply]
  let t' : (push.obj S.X₂).obj.obj (op W) := (eIso.app S.X₂).inv.app (op W) tW
  refine ⟨fib.map (cokernel.π jf) (Φ.toPresheafFiber W w (push.obj S.X₂).obj t'), ?_⟩
  change fib.map ιC (fib.map (cokernel.π jf) (Φ.toPresheafFiber W w (push.obj S.X₂).obj t')) =
    Φ.toPresheafFiber U v (push.obj S.X₃).obj s'
  have hcomp_g : fib.map ιC (fib.map (cokernel.π jf)
      (Φ.toPresheafFiber W w (push.obj S.X₂).obj t')) =
      fib.map (push.map S.g) (Φ.toPresheafFiber W w (push.obj S.X₂).obj t') := by
    have hm : fib.map (cokernel.π jf) ≫ fib.map ιC = fib.map (push.map S.g) := by
      rw [← CategoryTheory.Functor.map_comp, cokernel.π_desc]
    exact ConcreteCategory.congr_hom hm (Φ.toPresheafFiber W w (push.obj S.X₂).obj t')
  rw [hcomp_g]
  have hnatg := ConcreteCategory.congr_hom
    (Φ.toPresheafFiber_naturality (push.map S.g).hom W w) t'
  simp only [ConcreteCategory.comp_apply] at hnatg
  change (Φ.presheafFiber (A := AddCommGrpCat.{u})).map (push.map S.g).hom
      (Φ.toPresheafFiber W w (push.obj S.X₂).obj t') = _
  rw [hnatg]
  have hgs : (push.map S.g).hom.app (op W) t' = (push.obj S.X₃).obj.map f.op s' := by
    apply (AddEquiv.ofBijective ((eIso.app S.X₃).hom.app (op W)).hom
      ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance)).injective
    have h1 : (eIso.app S.X₃).hom.app (op W) ((push.map S.g).hom.app (op W) t') =
        S.g.hom.app (op (u.obj W)) ((eIso.app S.X₂).hom.app (op W) t') :=
      (ConcreteCategory.comp_apply ((push.map S.g).hom.app (op W))
          ((eIso.app S.X₃).hom.app (op W)) t').symm.trans
        ((ConcreteCategory.congr_hom (NatTrans.congr_app (eIso.hom.naturality S.g) (op W)) t').trans
          (ConcreteCategory.comp_apply ((eIso.app S.X₂).hom.app (op W))
            (S.g.hom.app (op (u.obj W))) t'))
    have h2 : (eIso.app S.X₂).hom.app (op W) t' = tW :=
      (ConcreteCategory.comp_apply ((eIso.app S.X₂).inv.app (op W))
          ((eIso.app S.X₂).hom.app (op W)) tW).symm.trans
        (ConcreteCategory.congr_hom ((eIso.app S.X₂).inv_hom_id_app (op W)) tW)
    have h3 : (eIso.app S.X₃).hom.app (op W) ((push.obj S.X₃).obj.map f.op s') = sW :=
      (ConcreteCategory.comp_apply ((push.obj S.X₃).obj.map f.op)
          ((eIso.app S.X₃).hom.app (op W)) s').symm.trans
        ((ConcreteCategory.congr_hom ((eIso.app S.X₃).hom.naturality f.op) s').trans
          (ConcreteCategory.comp_apply ((eIso.app S.X₃).hom.app (op U))
            (S.X₃.obj.map (u.map f).op) s'))
    exact h1.trans ((congrArg (S.g.hom.app (op (u.obj W))) h2).trans (hgtW.trans h3.symm))
  rw [hgs]
  have hw := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w f w (push.obj S.X₃).obj) s'
  simp only [ConcreteCategory.comp_apply] at hw
  rw [hfw] at hw
  exact hw

/-- Pointwise short exactness of `0 → C → u_* S.X₃ --(δ_S)--> R^1 u_* S.X₁ → 0` at any site point
`Φ` of `(C, J)` when `R^1 u_* S.X₂ = 0`. -/
theorem shortExact_sitePush_r1_at_point (u : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) [u.IsContinuous J K]
    [HasSheafify J AddCommGrpCat.{u}] [HasSheafify K AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf K AddCommGrpCat.{u})] [HasInjectiveResolutions (Sheaf K AddCommGrpCat.{u})]
    {S : ShortComplex (Sheaf K AddCommGrpCat.{u})} (hS : S.ShortExact)
    (hX₂ : Limits.IsZero ((u.sheafHigherDirectImage AddCommGrpCat.{u} J K 1).obj S.X₂))
    (Φ : GrothendieckTopology.Point.{u} J) :
    let push := u.sheafPushforwardContinuous AddCommGrpCat.{u} J K
    let jf := push.map S.f
    let ιC : cokernel jf ⟶ push.obj S.X₃ :=
      cokernel.desc jf (push.map S.g)
        (by rw [← CategoryTheory.Functor.map_comp, S.zero, CategoryTheory.Functor.map_zero])
    let δ := sitePushConnectingDelta u J K hS
    ((ShortComplex.mk ιC δ (by
      apply coequalizer.hom_ext; rw [cokernel.π_desc_assoc, comp_zero]
      exact sitePush_g_comp_delta u J K hS)).map
        (Φ.sheafFiber (A := AddCommGrpCat.{u}))).ShortExact := by
  intro push jf ιC δ
  have _ : Mono S.f := hS.mono_f
  have _ : Mono jf := push.map_mono S.f
  have hEx1 : (ShortComplex.mk jf (push.map S.g)
      (by rw [← CategoryTheory.Functor.map_comp, S.zero, CategoryTheory.Functor.map_zero])).Exact :=
    hS.exact.map_of_mono_of_preservesKernel push inferInstance inferInstance
  have _ : Mono ιC := hEx1.mono_cokernelDesc
  exact ShortComplex.ShortExact.mk'
    (sitePush_r1_exact_at_point u J K hS Φ)
    ((Φ.sheafFiber (A := AddCommGrpCat.{u})).map_mono ιC)
    (sitePush_delta_epi_at_point u J K hS hX₂ Φ)

private lemma sitePush_delta_natural_id (u : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) [u.IsContinuous J K]
    [HasSheafify J AddCommGrpCat.{u}] [HasSheafify K AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf K AddCommGrpCat.{u})] [HasInjectiveResolutions (Sheaf K AddCommGrpCat.{u})]
    {F X₂ X₃ Y₂ Y₃ : Sheaf K AddCommGrpCat.{u}}
    {f₁ : F ⟶ X₂} {g₁ : X₂ ⟶ X₃} {z₁ : f₁ ≫ g₁ = 0}
    {f₂ : F ⟶ Y₂} {g₂ : Y₂ ⟶ Y₃} {z₂ : f₂ ≫ g₂ = 0}
    (h₁ : (ShortComplex.mk f₁ g₁ z₁).ShortExact)
    (h₂ : (ShortComplex.mk f₂ g₂ z₂).ShortExact)
    (α : X₂ ⟶ Y₂) (β : X₃ ⟶ Y₃) (hα : f₁ ≫ α = f₂) (hβ : g₁ ≫ β = α ≫ g₂) :
    (u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).map β ≫
      sitePushConnectingDelta u J K h₂ = sitePushConnectingDelta u J K h₁ := by
  let sh := presheafToSheaf J AddCommGrpCat.{u}
  let push := u.sheafPushforwardContinuous AddCommGrpCat.{u} J K
  let counitIso := asIso (sheafificationAdjunction J AddCommGrpCat.{u}).counit
  let eIso := u.sheafPushforwardContinuousCompSheafToPresheafIso AddCommGrpCat.{u} J K
  let φ : ShortComplex.mk f₁ g₁ z₁ ⟶ ShortComplex.mk f₂ g₂ z₂ :=
    { τ₁ := 𝟙 F, τ₂ := α, τ₃ := β,
      comm₁₂ := by rw [Category.id_comp]; exact hα.symm,
      comm₂₃ := hβ.symm }
  have hpre : β.hom ≫ sitePresheafConnectingDelta h₂ = sitePresheafConnectingDelta h₁ := by
    have h := sitePresheafConnectingDelta_natural h₁ h₂ φ
    have hid : (Sheaf.cohomologyPresheafFunctor K 1).map (𝟙 F) = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    change β.hom ≫ sitePresheafConnectingDelta h₂ =
      sitePresheafConnectingDelta h₁ ≫ (Sheaf.cohomologyPresheafFunctor K 1).map (𝟙 F) at h
    rw [hid, Category.comp_id] at h
    exact h
  dsimp only [sitePushConnectingDelta]
  have hnatβ : push.map β ≫ counitIso.inv.app (push.obj Y₃) =
      counitIso.inv.app (push.obj X₃) ≫ sh.map (push.map β).hom :=
    counitIso.inv.naturality (push.map β)
  rw [← Category.assoc, hnatβ, Category.assoc, ← CategoryTheory.Functor.map_comp_assoc]
  have hnat_e : (push.map β).hom ≫ (eIso.app Y₃).hom =
      (eIso.app X₃).hom ≫ Functor.whiskerLeft u.op β.hom :=
    eIso.hom.naturality β
  have hcomp : (push.map β).hom ≫
      ((eIso.app Y₃).hom ≫ Functor.whiskerLeft u.op (sitePresheafConnectingDelta h₂)) =
      (eIso.app X₃).hom ≫ Functor.whiskerLeft u.op (sitePresheafConnectingDelta h₁) := by
    rw [← Category.assoc, hnat_e, Category.assoc, ← Functor.whiskerLeft_comp, hpre]
  rw [hcomp]

private lemma isZero_siteHigherDirectImage_one_of_injective (u : C ⥤ D)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) [u.IsContinuous J K]
    [HasSheafify J AddCommGrpCat.{u}] [HasSheafify K AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf K AddCommGrpCat.{u})] [HasInjectiveResolutions (Sheaf K AddCommGrpCat.{u})]
    (I : Sheaf K AddCommGrpCat.{u}) [Injective I] :
    Limits.IsZero ((u.sheafHigherDirectImage AddCommGrpCat.{u} J K 1).obj I) := by
  let hIso := u.sheafHigherDirectImageObjIsoSheafify J K I 1
  have hPre0 : Limits.IsZero (u.op ⋙ I.cohomologyPresheaf 1) :=
    Functor.isZero _ fun _ ↦
      AddCommGrpCat.isZero_iff_subsingleton.mpr (Abelian.Ext.subsingleton_of_injective _ _ _)
  exact Limits.IsZero.of_iso (CategoryTheory.Functor.map_isZero _ hPre0) hIso

/-- Site-polymorphic 2-row Leray vanishing in degrees `q ≥ 3`. -/
theorem subsingleton_H_sitePushforward_of_r_ge_two_zero (u : C ⥤ D)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) [u.IsContinuous J K]
    [HasSheafify J AddCommGrpCat.{u}] [HasSheafify K AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf J AddCommGrpCat.{u})] [HasExt.{u} (Sheaf K AddCommGrpCat.{u})]
    [EnoughInjectives (Sheaf K AddCommGrpCat.{u})]
    [HasInjectiveResolutions (Sheaf K AddCommGrpCat.{u})]
    {pull : Sheaf J AddCommGrpCat.{u} ⥤ Sheaf K AddCommGrpCat.{u}}
    (adj : pull ⊣ u.sheafPushforwardContinuous AddCommGrpCat.{u} J K)
    [PreservesFiniteLimits pull]
    (hcons : ∀ S : ShortComplex (Sheaf J AddCommGrpCat.{u}),
      (∀ Φ : GrothendieckTopology.Point.{u} J,
        (S.map (Φ.sheafFiber (A := AddCommGrpCat.{u}))).ShortExact) → S.ShortExact)
    (F : Sheaf K AddCommGrpCat.{u})
    (hRge2 : ∀ k, 2 ≤ k →
      Limits.IsZero ((u.sheafHigherDirectImage AddCommGrpCat.{u} J K k).obj F))
    (m : ℕ)
    (hR1 : Subsingleton
      (Sheaf.H ((u.sheafHigherDirectImage AddCommGrpCat.{u} J K 1).obj F) (m + 1)))
    (hK : Subsingleton (Sheaf.H F (m + 3)))
    (hEdge : ∀ (Q : Sheaf K AddCommGrpCat.{u}) (q : ℕ),
      (∀ k, 1 ≤ k → k ≤ q →
        Limits.IsZero ((u.sheafHigherDirectImage AddCommGrpCat.{u} J K k).obj Q)) →
      Subsingleton (Sheaf.H Q q) →
      Subsingleton (Sheaf.H ((u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj Q) q)) :
    Subsingleton
      (Sheaf.H ((u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj F) (m + 3)) := by
  let push := u.sheafPushforwardContinuous AddCommGrpCat.{u} J K
  let I := Injective.under F
  let ι : F ⟶ I := Injective.ι F
  let Q := cokernel ι
  let S : ShortComplex (Sheaf K AddCommGrpCat.{u}) :=
    ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel ι)) inferInstance inferInstance
  have hI_R1 : Limits.IsZero ((u.sheafHigherDirectImage AddCommGrpCat.{u} J K 1).obj I) :=
    isZero_siteHigherDirectImage_one_of_injective u J K I
  have hQ_Rk : ∀ k, 1 ≤ k →
      Limits.IsZero ((u.sheafHigherDirectImage AddCommGrpCat.{u} J K k).obj Q) := fun k hk ↦ by
    let ePre := siteCohomologyPresheafShiftIsoOfInjective hS k hk
    let eSh := (u.sheafHigherDirectImageObjIsoSheafify J K Q k) ≪≫
      (presheafToSheaf J AddCommGrpCat.{u}).mapIso (Functor.isoWhiskerLeft u.op ePre) ≪≫
      (u.sheafHigherDirectImageObjIsoSheafify J K F (k + 1)).symm
    exact Limits.IsZero.of_iso (hRge2 (k + 1) (by omega)) eSh
  have hQ_K : Subsingleton (Sheaf.H Q (m + 2)) :=
    Sheaf.H.subsingleton_X₃ hS (m + 2) (m + 3) rfl
      (Abelian.Ext.subsingleton_of_injective _ _ _) hK
  have hQ_X : Subsingleton (Sheaf.H (push.obj Q) (m + 2)) :=
    hEdge Q (m + 2) (fun k hk _ ↦ hQ_Rk k hk) hQ_K
  have _ : Mono (push.map ι) := push.map_mono ι
  have hS1 : (ShortComplex.mk (push.map ι) (cokernel.π (push.map ι))
      (cokernel.condition (push.map ι))).ShortExact :=
    ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (push.map ι)))
      inferInstance inferInstance
  have hS2 : (ShortComplex.mk
      (cokernel.desc (push.map S.f) (push.map S.g)
        (by rw [← CategoryTheory.Functor.map_comp, S.zero, CategoryTheory.Functor.map_zero]))
      (sitePushConnectingDelta u J K hS)
      (by apply coequalizer.hom_ext; rw [cokernel.π_desc_assoc, comp_zero]
          exact sitePush_g_comp_delta u J K hS)).ShortExact :=
    hcons _ (fun Φ ↦ shortExact_sitePush_r1_at_point u J K hS hI_R1 Φ)
  have hC : Subsingleton (Sheaf.H (cokernel (push.map ι)) (m + 2)) :=
    Sheaf.H.subsingleton_X₁ hS2 (m + 1) (m + 2) rfl hR1 hQ_X
  have hI_X : Subsingleton (Sheaf.H (push.obj I) (m + 3)) :=
    Sheaf.H.subsingleton_H_succ_obj_of_injective adj I (m + 2)
  exact Sheaf.H.subsingleton_X₁ hS1 (m + 2) (m + 3) rfl hC hI_X

/-- Site-polymorphic 2-row Leray vanishing in degree `q = 2`. -/
theorem subsingleton_H2_sitePushforward_of_surj_connecting (u : C ⥤ D)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) [u.IsContinuous J K]
    [HasSheafify J AddCommGrpCat.{u}] [HasSheafify K AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf J AddCommGrpCat.{u})] [HasExt.{u} (Sheaf K AddCommGrpCat.{u})]
    [EnoughInjectives (Sheaf K AddCommGrpCat.{u})]
    [HasInjectiveResolutions (Sheaf K AddCommGrpCat.{u})]
    {pull : Sheaf J AddCommGrpCat.{u} ⥤ Sheaf K AddCommGrpCat.{u}}
    (adj : pull ⊣ u.sheafPushforwardContinuous AddCommGrpCat.{u} J K)
    [PreservesFiniteLimits pull]
    (hcons : ∀ S : ShortComplex (Sheaf J AddCommGrpCat.{u}),
      (∀ Φ : GrothendieckTopology.Point.{u} J,
        (S.map (Φ.sheafFiber (A := AddCommGrpCat.{u}))).ShortExact) → S.ShortExact)
    {S : ShortComplex (Sheaf K AddCommGrpCat.{u})} (hS : S.ShortExact)
    (hRge2 : ∀ k, 2 ≤ k →
      Limits.IsZero ((u.sheafHigherDirectImage AddCommGrpCat.{u} J K k).obj S.X₁))
    (hsurj : Function.Surjective (Sheaf.H.map (sitePushConnectingDelta u J K hS) 0))
    (hK2 : Subsingleton (Sheaf.H S.X₁ 2))
    (hEdge : ∀ (Q : Sheaf K AddCommGrpCat.{u}) (q : ℕ),
      (∀ k, 1 ≤ k → k ≤ q →
        Limits.IsZero ((u.sheafHigherDirectImage AddCommGrpCat.{u} J K k).obj Q)) →
      Subsingleton (Sheaf.H Q q) →
      Subsingleton (Sheaf.H ((u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj Q) q)) :
    Subsingleton (Sheaf.H ((u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj S.X₁) 2) := by
  let push := u.sheafPushforwardContinuous AddCommGrpCat.{u} J K
  let F := S.X₁
  let I := Injective.under F
  let ι : F ⟶ I := Injective.ι F
  let Q := cokernel ι
  let SI : ShortComplex (Sheaf K AddCommGrpCat.{u}) :=
    ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
  have hSI : SI.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel ι)) inferInstance inferInstance
  have hI_R1 : Limits.IsZero ((u.sheafHigherDirectImage AddCommGrpCat.{u} J K 1).obj I) :=
    isZero_siteHigherDirectImage_one_of_injective u J K I
  have hQ_Rk : ∀ k, 1 ≤ k →
      Limits.IsZero ((u.sheafHigherDirectImage AddCommGrpCat.{u} J K k).obj Q) := fun k hk ↦ by
    let ePre := siteCohomologyPresheafShiftIsoOfInjective hSI k hk
    let eSh := (u.sheafHigherDirectImageObjIsoSheafify J K Q k) ≪≫
      (presheafToSheaf J AddCommGrpCat.{u}).mapIso (Functor.isoWhiskerLeft u.op ePre) ≪≫
      (u.sheafHigherDirectImageObjIsoSheafify J K F (k + 1)).symm
    exact Limits.IsZero.of_iso (hRge2 (k + 1) (by omega)) eSh
  have _ : Mono S.f := hS.mono_f
  let α : S.X₂ ⟶ I := Injective.factorThru ι S.f
  have hα : S.f ≫ α = ι := Injective.comp_factorThru ι S.f
  let β : S.X₃ ⟶ Q := hS.gIsCokernel.desc (CokernelCofork.ofπ (α ≫ cokernel.π ι) (by
    rw [← Category.assoc, hα, cokernel.condition]))
  have hβ : S.g ≫ β = α ≫ cokernel.π ι := hS.gIsCokernel.fac _ WalkingParallelPair.one
  have hδ_nat : push.map β ≫ sitePushConnectingDelta u J K hSI =
      sitePushConnectingDelta u J K hS :=
    sitePush_delta_natural_id u J K hS hSI α β hα hβ
  have hsurjI : Function.Surjective (Sheaf.H.map (sitePushConnectingDelta u J K hSI) 0) := by
    intro y
    obtain ⟨x, hx⟩ := hsurj y
    refine ⟨Sheaf.H.map (push.map β) 0 x, ?_⟩
    rw [← Sheaf.H.map_comp_apply, hδ_nat]
    exact hx
  have _ : Mono (push.map ι) := push.map_mono ι
  have hS1 : (ShortComplex.mk (push.map ι) (cokernel.π (push.map ι))
      (cokernel.condition (push.map ι))).ShortExact :=
    ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (push.map ι)))
      inferInstance inferInstance
  have hS2 : (ShortComplex.mk
      (cokernel.desc (push.map SI.f) (push.map SI.g)
        (by rw [← CategoryTheory.Functor.map_comp, SI.zero, CategoryTheory.Functor.map_zero]))
      (sitePushConnectingDelta u J K hSI)
      (by apply coequalizer.hom_ext; rw [cokernel.π_desc_assoc, comp_zero]
          exact sitePush_g_comp_delta u J K hSI)).ShortExact :=
    hcons _ (fun Φ ↦ shortExact_sitePush_r1_at_point u J K hSI hI_R1 Φ)
  have hQ_K : Subsingleton (Sheaf.H Q 1) :=
    Sheaf.H.subsingleton_X₃ hSI 1 2 rfl
      (Abelian.Ext.subsingleton_of_injective _ _ _) hK2
  have hQ_X : Subsingleton (Sheaf.H (push.obj Q) 1) :=
    hEdge Q 1 (fun k hk _ ↦ hQ_Rk k hk) hQ_K
  have hC1 : Subsingleton (Sheaf.H (cokernel (push.map ι)) 1) := by
    refine subsingleton_of_forall_eq 0 fun c ↦ ?_
    have hmap0 : Sheaf.H.map (cokernel.desc (push.map SI.f) (push.map SI.g)
        (by rw [← CategoryTheory.Functor.map_comp, SI.zero, CategoryTheory.Functor.map_zero]))
        1 c = 0 := Subsingleton.elim _ _
    obtain ⟨y, hy⟩ := (Sheaf.H.exact_δ_map hS2 0 1 rfl c).mp hmap0
    obtain ⟨q, rfl⟩ := hsurjI y
    rw [← hy]
    exact (Sheaf.H.exact_map_δ hS2 0 1 rfl
      (Sheaf.H.map (sitePushConnectingDelta u J K hSI) 0 q)).mpr ⟨q, rfl⟩
  have hI_X : Subsingleton (Sheaf.H (push.obj I) 2) :=
    Sheaf.H.subsingleton_H_succ_obj_of_injective adj I 1
  exact Sheaf.H.subsingleton_X₁ hS1 1 2 rfl hC1 hI_X

end AbstractSitePush

/-! ### 2. Specialization to `genericPushforward R K` -/

/-- A short complex in `EtSh R` is short exact if and only if it is short exact on every geometric
stalk `shSitePoint R (ptSepClos R x)`. -/
theorem shortExact_iff_forall_ptGeomHom {R : Type u} [CommRing R] (T : ShortComplex (EtSh R)) :
    T.ShortExact ↔ ∀ x : PrimeSpectrum R,
      (T.map ((shSitePoint R (ptSepClos R x)).sheafFiber (A := AddCommGrpCat.{u}))).ShortExact := by
  have hcons := Scheme.isConservative_pointSmallEtale
    (fun x : PrimeSpectrum R ↦ specHom (algebraMap R (ptSepClos R x)))
    (Set.eq_univ_iff_forall.mpr fun x : PrimeSpectrum R ↦ Set.mem_iUnion.mpr
      ⟨x, ⟨⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext (by
        have _ := isScalarTower_ptSepClos R x
        ext r
        change algebraMap R (ptSepClos R x) r = 0 ↔ r ∈ x.asIdeal
        rw [IsScalarTower.algebraMap_apply R (Localization.AtPrime x.asIdeal) (ptSepClos R x),
          IsScalarTower.algebraMap_apply (Localization.AtPrime x.asIdeal)
            (ptKappa R x) (ptSepClos R x), map_eq_zero]
        exact (IsLocalRing.residue_eq_zero_iff _).trans
          (IsLocalization.AtPrime.to_map_mem_maximal_iff _ x.asIdeal r))⟩⟩)
  have href := hcons.jointlyReflectIsomorphisms AddCommGrpCat.{u}
  rw [href.shortExact_iff]
  exact ⟨fun hT x ↦ hT ⟨_, ⟨x⟩⟩, fun hT ⟨_, ⟨x⟩⟩ ↦ hT x⟩

/-- Connecting morphism `δ_S : j_* S.X₃ ⟶ R^1 j_* S.X₁` for the generic-point pushforward. -/
@[expose] def genericPushConnectingDelta (R : Type u) [CommRing R] (K : Type u) [Field K]
    [Algebra R K] {S : ShortComplex (EtSh K)} (hS : S.ShortExact) :
    (genericPushforward R K).obj S.X₃ ⟶ (genericHigherDirectImage R K 1).obj S.X₁ :=
  sitePushConnectingDelta (genericBaseChange R K)
    (specScheme R).smallEtaleTopology (specScheme K).smallEtaleTopology hS


/-- Precomposing `genericPushConnectingDelta` with `j_* S.g` gives zero. -/
@[simp] lemma genericPushforward_map_g_comp_connectingDelta (R : Type u) [CommRing R] (K : Type u)
    [Field K] [Algebra R K] {S : ShortComplex (EtSh K)} (hS : S.ShortExact) :
    (genericPushforward R K).map S.g ≫ genericPushConnectingDelta R K hS = 0 :=
  sitePush_g_comp_delta (genericBaseChange R K)
    (specScheme R).smallEtaleTopology (specScheme K).smallEtaleTopology hS

/-- Short exactness of `0 → j_* S.X₁ → j_* S.X₂ → C → 0` and `0 → C → j_* S.X₃ → R^1 j_* S.X₁ → 0`
when `R^1 j_* S.X₂ = 0`. -/
theorem shortExact_genericPush_r1 (R : Type u) [CommRing R] (K : Type u) [Field K] [Algebra R K]
    {S : ShortComplex (EtSh K)} (hS : S.ShortExact)
    (hX₂ : Limits.IsZero ((genericHigherDirectImage R K 1).obj S.X₂)) :
    let jf := (genericPushforward R K).map S.f
    let C := cokernel jf
    let ιC : C ⟶ (genericPushforward R K).obj S.X₃ :=
      cokernel.desc jf ((genericPushforward R K).map S.g)
        (by rw [← CategoryTheory.Functor.map_comp, S.zero, CategoryTheory.Functor.map_zero])
    let δ := genericPushConnectingDelta R K hS
    (ShortComplex.mk jf (cokernel.π jf) (cokernel.condition jf)).ShortExact ∧
    (ShortComplex.mk ιC δ (by
      apply coequalizer.hom_ext
      rw [cokernel.π_desc_assoc, comp_zero]
      exact sitePush_g_comp_delta (genericBaseChange R K)
        (specScheme R).smallEtaleTopology (specScheme K).smallEtaleTopology hS)).ShortExact := by
  intro jf C ιC δ
  have _ : Mono S.f := hS.mono_f
  have _ : Mono jf := (genericPushforward R K).map_mono S.f
  refine ⟨ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel jf)) inferInstance inferInstance,
    (shortExact_iff_forall_ptGeomHom _).mpr fun x ↦
      shortExact_sitePush_r1_at_point (genericBaseChange R K)
        (specScheme R).smallEtaleTopology (specScheme K).smallEtaleTopology hS hX₂
        (shSitePoint R (ptSepClos R x))⟩

/-- **Degree `q ≥ 3` Vanishing via 2-Row Leray** for `genericPushforward R K`. -/
theorem subsingleton_H_genericPushforward_of_r_ge_two_zero
    (R : Type u) [CommRing R] (K : Type u) [Field K] [Algebra R K]
    (F : EtSh K) (hRge2 : ∀ k, 2 ≤ k → Limits.IsZero ((genericHigherDirectImage R K k).obj F))
    (m : ℕ)
    (hR1 : Subsingleton (Sheaf.H ((genericHigherDirectImage R K 1).obj F) (m + 1)))
    (hK : Subsingleton (Sheaf.H F (m + 3))) :
    Subsingleton (Sheaf.H ((genericPushforward R K).obj F) (m + 3)) :=
  subsingleton_H_sitePushforward_of_r_ge_two_zero (genericBaseChange R K)
    (specScheme R).smallEtaleTopology (specScheme K).smallEtaleTopology
    (genericAdjunction R K)
    (fun S h ↦ (shortExact_iff_forall_ptGeomHom S).mpr fun x ↦ h (shSitePoint R (ptSepClos R x)))
    F hRge2 m hR1 hK
    (fun Q q hQ _ ↦ ((genericLerayEdge_bijective_of_isZero R K Q q hQ).1).subsingleton)

/-- **Degree `q = 2` Vanishing via 2-Row Leray** for `genericPushforward R K`. -/
theorem subsingleton_H2_genericPushforward_of_surj_connecting
    (R : Type u) [CommRing R] (K : Type u) [Field K] [Algebra R K]
    {S : ShortComplex (EtSh K)} (hS : S.ShortExact)
    (hRge2 : ∀ k, 2 ≤ k → Limits.IsZero ((genericHigherDirectImage R K k).obj S.X₁))
    (hsurj : Function.Surjective (Sheaf.H.map (genericPushConnectingDelta R K hS) 0))
    (hK2 : Subsingleton (Sheaf.H S.X₁ 2)) :
    Subsingleton (Sheaf.H ((genericPushforward R K).obj S.X₁) 2) :=
  subsingleton_H2_sitePushforward_of_surj_connecting (genericBaseChange R K)
    (specScheme R).smallEtaleTopology (specScheme K).smallEtaleTopology
    (genericAdjunction R K)
    (fun S' h ↦ (shortExact_iff_forall_ptGeomHom S').mpr fun x ↦ h (shSitePoint R (ptSepClos R x)))
    hS hRge2 hsurj hK2
    (fun Q q hQ _ ↦ ((genericLerayEdge_bijective_of_isZero R K Q q hQ).1).subsingleton)

end PaperLib.NumberTheory.Iwasawa.EtaleDim.TwoRowLeray
