/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.LerayComparison.SliceLocalization
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleTwistLine
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TestRingAcyclicity

import Mathlib.Algebra.FiveLemma
import TauCeti.Algebra.Homology.Ext.AcyclicResolution
import TauCeti.CategoryTheory.Sites.ConstantSheaf

/-!
# Small Étale to Test-Ring Cohomology Comparison and Galois Equivariance

This module constructs the canonical comparison homomorphism `testRingSmallEtaleHom` from small
étale cohomology of constant abelian sheaves to test-ring cohomology, proves its naturality and
explicit Galois equivariance (`testRingSmallEtaleHom_galoisEquivariant`), establishes the
Grothendieck acyclic-resolution criterion `IsTestRingEtaleAcyclic`, upgrades the comparison map to
a natural and `Gal`-equivariant isomorphism `testRingSmallEtaleIso`, and verifies unconditional
test-ring étale acyclicity for every affine test scheme `Spec A`
(`isTestRingEtaleAcyclic_spec_testRing`).

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier (eds.), *Théorie des topos et cohomologie étale des
  schémas (SGA 4), Tome 2*, LNM 270, Springer (1972), Exposés V–VIII, doi:10.1007/BFb0061319.
* B. Bhatt and A. Mathew, *The arc-topology*, Duke Math. J. 170 (2021), no. 9, 1899–1988,
  doi:10.1215/00127094-2020-0088.
* A. Grothendieck, *Sur quelques points d'algèbre homologique*, Tôhoku Math. J. (2) 9 (1957),
  119–221, doi:10.2748/tmj/1178244839.
* J. S. Milne, *Étale Cohomology*, Princeton Math. Ser. 33, Princeton Univ. Press (1980),
  ISBN 978-0-691-08238-7.

All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Abelian AlgebraicGeometry
open PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
open scoped _root_.AlgebraicGeometry.Scheme

universe u w

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

private local instance (priority := high) instHasSheafifySmallEtaleAb (X : Scheme.{u}) :
    HasSheafify X.smallEtaleTopology AddCommGrpCat.{u} := inferInstance
private local instance (priority := high) instHasExtSmallEtaleAb (X : Scheme.{u}) :
    @HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) _ CategoryTheory.sheafIsAbelian :=
  (inferInstance : HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}))
private local instance (priority := high) instEnoughInjectivesSmallEtaleAb (X : Scheme.{u}) :
    EnoughInjectives (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) := inferInstance

private lemma colimit_ι_eq_of_obj_eq {J C : Type*} [Category* J] [Category* C] (D : J ⥤ C)
    [HasColimit D] {a b : J} (h : a = b) (hD : D.obj a = D.obj b) :
    colimit.ι D a = eqToHom hD ≫ colimit.ι D b := by subst h; simp

section TestRingComparison


/-- Associativity of precomposition, postcomposition, and exact-functor action on `Ext`. -/
theorem ext_pre_post_mapExactFunctor {𝒜 ℬ 𝒞 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞]
    [Abelian 𝒜] [Abelian ℬ] [Abelian 𝒞] [HasExt.{u} 𝒜] [HasExt.{u} ℬ] [HasExt.{w} 𝒞]
    (F : 𝒜 ⥤ ℬ) (G : ℬ ⥤ 𝒞) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {X₁ : 𝒞} {X₂ : ℬ} {X₃ Y₃ : 𝒜} {Y₂ : ℬ} {Y₁ : 𝒞}
    (a : X₁ ⟶ G.obj X₂) (b : X₂ ⟶ F.obj X₃) (c : F.obj Y₃ ⟶ Y₂) (d : G.obj Y₂ ⟶ Y₁)
    (n : ℕ) (ξ : Ext X₃ Y₃ n) :
    ((Ext.mk₀ a).comp ((((Ext.mk₀ b).comp (ξ.mapExactFunctor F) (zero_add n)).comp
        (Ext.mk₀ c) (add_zero n)).mapExactFunctor G) (zero_add n)).comp (Ext.mk₀ d) (add_zero n) =
      ((Ext.mk₀ (a ≫ G.map b)).comp (ξ.mapExactFunctor (F ⋙ G)) (zero_add n)).comp
        (Ext.mk₀ (G.map c ≫ d)) (add_zero n) := by
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (zero_add n),
    ← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n), Ext.mk₀_comp_mk₀,
    Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (add_zero n), Ext.mk₀_comp_mk₀,
    ← Ext.comp_mapExactFunctor]


/-- Canonical small étale cohomology pullback
`(smallEtaleConstSheaf X Λ).H n →+ (smallEtaleConstSheaf X' Λ).H n`. -/
abbrev smallEtaleConstPullback {X' X : Scheme.{0}} (f : X' ⟶ X) (Λ : AddCommGrpCat.{0})
    (n : ℕ) : (smallEtaleConstSheaf X Λ).H n →+ (smallEtaleConstSheaf X' Λ).H n :=
  (Sheaf.H.map (f.smallEtaleBaseChange.sheafPullbackConstantSheafIso AddCommGrpCat.{0}
      X.smallEtaleTopology X'.smallEtaleTopology Λ).hom n).comp
    (Sheaf.H.pullback (f.smallEtalePullback AddCommGrpCat.{0}) (smallEtaleConstComp f)
      (smallEtaleConstSheaf X Λ) n)

/-- Evaluation of `smallEtaleConstPullback f Λ n` on a cohomology class. -/
theorem smallEtaleConstPullback_apply {X' X : Scheme.{0}} (f : X' ⟶ X)
    (Λ : AddCommGrpCat.{0}) (n : ℕ) (ξ : (smallEtaleConstSheaf X Λ).H n) :
    smallEtaleConstPullback f Λ n ξ =
      Sheaf.H.map (f.smallEtaleBaseChange.sheafPullbackConstantSheafIso AddCommGrpCat.{0}
        X.smallEtaleTopology X'.smallEtaleTopology Λ).hom n
        (Sheaf.H.pullback (f.smallEtalePullback AddCommGrpCat.{0}) (smallEtaleConstComp f)
          (smallEtaleConstSheaf X Λ) n ξ) := rfl


/-- Naturality of pre- and post-composed `Ext` along a natural transformation of exact functors. -/
theorem ext_map_pullback_eq_of_natTrans {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ]
    [Abelian 𝒜] [Abelian ℬ] [HasExt.{u} 𝒜] [HasExt.{w} ℬ]
    {pb₁ pb₂ : ℬ ⥤ 𝒜} [pb₁.Additive] [pb₂.Additive]
    [PreservesFiniteLimits pb₁] [PreservesFiniteColimits pb₁]
    [PreservesFiniteLimits pb₂] [PreservesFiniteColimits pb₂] (τ : pb₁ ⟶ pb₂) {I_B G : ℬ}
    {I_A K : 𝒜} {c₁ : I_A ⟶ pb₁.obj I_B} {c₂ : I_A ⟶ pb₂.obj I_B} (hc : c₁ ≫ τ.app I_B = c₂)
    {φ₁ : pb₁.obj G ⟶ K} {φ₂ : pb₂.obj G ⟶ K} (hφ : τ.app G ≫ φ₂ = φ₁) (n : ℕ) (x : Ext I_B G n) :
    ((Ext.mk₀ c₁).comp (x.mapExactFunctor pb₁) (zero_add n)).comp (Ext.mk₀ φ₁) (add_zero n) =
      ((Ext.mk₀ c₂).comp (x.mapExactFunctor pb₂) (zero_add n)).comp (Ext.mk₀ φ₂) (add_zero n) := by
  rw [← hφ, ← hc, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (add_zero n),
    Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (zero_add n),
    Ext.mapExactFunctor_comp_mk₀_natTransApp,
    ← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n), Ext.mk₀_comp_mk₀]


/-- Additive equivalence on sheaf cohomology induced by a sheaf isomorphism. -/
@[expose] def sheafHAddEquivOfIso {C : Type*} [Category* C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{u}] [HasExt.{u} (Sheaf J AddCommGrpCat.{u})]
    {F G : Sheaf J AddCommGrpCat.{u}} (e : F ≅ G) (n : ℕ) : F.H n ≃+ G.H n where
  toFun := Sheaf.H.map e.hom n; invFun := Sheaf.H.map e.inv n
  left_inv x := by rw [← Sheaf.H.map_comp_apply, e.hom_inv_id, Sheaf.H.map_id_apply]
  right_inv x := by rw [← Sheaf.H.map_comp_apply, e.inv_hom_id, Sheaf.H.map_id_apply]
  map_add' := map_add _


/-- Canonical morphism `mk (𝟙 X') ⟶ f^* (mk (𝟙 X))` in `X'.Etale`. -/
@[expose] def smallEtaleBaseChangeTerminalMorph {X' X : Scheme.{0}} (f : X' ⟶ X) :
    Scheme.Etale.mk (𝟙 X') ⟶ f.smallEtaleBaseChange.obj (Scheme.Etale.mk (𝟙 X)) :=
  (Scheme.Etale.forgetFullyFaithful X').preimage <|
    (CategoryTheory.Over.isoMk (@asIso _ _ _ _ (pullback.snd (𝟙 X) f)
      (IsPullback.of_hasPullback (𝟙 X) f).isIso_snd_of_isIso) (Category.comp_id _)).symm.hom ≫
      f.smallEtaleBaseChangeCompForgetIso.inv.app (Scheme.Etale.mk (𝟙 X))

/-- Compatibility of `smallEtaleConstComp f` with the free-Yoneda terminal sheaf isomorphism. -/
theorem freeYonedaTerminalPullback_comm {X' X : Scheme.{0}} (f : X' ⟶ X) :
    smallEtaleConstComp f ≫
        (f.smallEtaleBaseChange.sheafPullback AddCommGrpCat.{0} X.smallEtaleTopology
          X'.smallEtaleTopology).map
          (Scheme.Etale.mkIdTerminal X).freeYonedaSheafIsoConstant.inv =
      (Scheme.Etale.mkIdTerminal X').freeYonedaSheafIsoConstant.inv ≫
        (TauCeti.CategoryTheory.freeYonedaSheafFunctor X'.smallEtaleTopology).map
          (smallEtaleBaseChangeTerminalMorph f) ≫
        (f.smallEtaleBaseChange.freeYonedaSheafToSheafPullback
          X.smallEtaleTopology X'.smallEtaleTopology).app (Scheme.Etale.mk (𝟙 X)) := by
  let hTX := Scheme.Etale.mkIdTerminal X; let hTX' := Scheme.Etale.mkIdTerminal X'
  let adj := f.smallEtaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{0}
    X.smallEtaleTopology X'.smallEtaleTopology
  let Z0 : AddCommGrpCat.{0} := AddCommGrpCat.of (ULift.{0} ℤ)
  let P := f.smallEtaleBaseChange.sheafPullback AddCommGrpCat.{0} X.smallEtaleTopology
    X'.smallEtaleTopology
  let G := P.obj ((TauCeti.CategoryTheory.freeYonedaSheafFunctor X.smallEtaleTopology).obj
    (Scheme.Etale.mk (𝟙 X)))
  apply ((constantSheafAdj X'.smallEtaleTopology AddCommGrpCat.{0} hTX').homEquiv Z0 G).injective
  apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
  let rhs1 : (TauCeti.CategoryTheory.freeYonedaSheafFunctor X'.smallEtaleTopology).obj
      (Scheme.Etale.mk (𝟙 X')) ⟶ G :=
    (TauCeti.CategoryTheory.freeYonedaSheafFunctor X'.smallEtaleTopology).map
      (smallEtaleBaseChangeTerminalMorph f) ≫
    (f.smallEtaleBaseChange.freeYonedaSheafToSheafPullback
      X.smallEtaleTopology X'.smallEtaleTopology).app (Scheme.Etale.mk (𝟙 X))
  have hrhs : AddCommGrpCat.uliftZMultiplesAddEquiv _
      ((constantSheafAdj X'.smallEtaleTopology AddCommGrpCat.{0} hTX').homEquiv Z0 G
        (hTX'.freeYonedaSheafIsoConstant.inv ≫ rhs1)) =
      G.obj.map (smallEtaleBaseChangeTerminalMorph f).op
        ((adj.unit.app _).hom.app (op (Scheme.Etale.mk (𝟙 X)))
          (TauCeti.CategoryTheory.freeYonedaSheafSectionsEquiv X.smallEtaleTopology
            (Scheme.Etale.mk (𝟙 X)) _ (𝟙 _))) := by
    rw [hTX'.freeYonedaSheafSectionsEquiv_inv_comp G rhs1]
    dsimp only [rhs1]
    rw [TauCeti.CategoryTheory.freeYonedaSheafSectionsEquiv_naturality_left]
    exact congrArg (G.obj.map (smallEtaleBaseChangeTerminalMorph f).op)
      (Functor.freeYonedaSheafSectionsEquiv_freeYonedaSheafToSheafPullback_app
        X.smallEtaleTopology X'.smallEtaleTopology f.smallEtaleBaseChange (Scheme.Etale.mk (𝟙 X)))
  refine Eq.trans ?_ hrhs.symm
  have h1 := hTX.freeYonedaSheafSectionsEquiv_inv_comp
    ((TauCeti.CategoryTheory.freeYonedaSheafFunctor X.smallEtaleTopology).obj
      (Scheme.Etale.mk (𝟙 X))) (𝟙 _)
  rw [Category.comp_id] at h1
  have hunit := ConcreteCategory.congr_hom (NatTrans.congr_app
    (f.smallEtaleBaseChange.whiskerLeft_toSheafify_comp_sheafPullbackConstantSheafIso_inv
      AddCommGrpCat.{0} X.smallEtaleTopology X'.smallEtaleTopology Z0)
    (op (Scheme.Etale.mk (𝟙 X)))) (ULift.up 1)
  have hto := ConcreteCategory.congr_hom ((toSheafify X'.smallEtaleTopology
    ((Functor.const X'.Etaleᵒᵖ).obj Z0)).naturality (smallEtaleBaseChangeTerminalMorph f).op)
    (ULift.up 1)
  have hnat := ConcreteCategory.congr_hom
    ((smallEtaleConstComp f ≫ P.map hTX.freeYonedaSheafIsoConstant.inv).hom.naturality
      (smallEtaleBaseChangeTerminalMorph f).op)
    ((toSheafify X'.smallEtaleTopology ((Functor.const X'.Etaleᵒᵖ).obj Z0)).app
      (op (f.smallEtaleBaseChange.obj (Scheme.Etale.mk (𝟙 X)))) (ULift.up 1))
  have hunat := ConcreteCategory.congr_hom
    (congrArg (fun α ↦ α.hom.app (op (Scheme.Etale.mk (𝟙 X))))
    (adj.unit.naturality hTX.freeYonedaSheafIsoConstant.inv))
    (((toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj Z0)).app
      (op (Scheme.Etale.mk (𝟙 X)))) (ULift.up 1))
  change (((smallEtaleConstComp f ≫ P.map hTX.freeYonedaSheafIsoConstant.inv).hom.app
      (op (Scheme.Etale.mk (𝟙 X'))))
      (((toSheafify X'.smallEtaleTopology ((Functor.const X'.Etaleᵒᵖ).obj Z0)).app
        (op (Scheme.Etale.mk (𝟙 X')))) (ULift.up 1))) = _
  refine (congrArg _ hto).trans <| (ConcreteCategory.comp_apply ..).symm.trans <|
    hnat.trans <| (ConcreteCategory.comp_apply ..).trans <|
    congrArg (G.obj.map (smallEtaleBaseChangeTerminalMorph f).op) <|
    (ConcreteCategory.comp_apply ..).trans <|
    (congrArg ((P.map hTX.freeYonedaSheafIsoConstant.inv).hom.app _) hunit).trans <|
    (ConcreteCategory.comp_apply ..).symm.trans <| hunat.symm.trans <|
    (ConcreteCategory.comp_apply ..).trans <|
      congrArg ((adj.unit.app _).hom.app (op (Scheme.Etale.mk (𝟙 X)))) h1


/-- Naturality of the inverse left-isomorphism of `smallEtaleBaseChangeCompForgetIso`. -/
theorem smallEtaleBaseChange_leftIso_inv_nat {U X : Scheme.{0}} (j : U ⟶ X)
    {V₁ V₂ : X.Etale} (f : V₁ ⟶ V₂) :
    (Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app V₁)).inv ≫
        (j.smallEtaleBaseChange.map f).left =
      ((CategoryTheory.Over.pullback j).map ((Scheme.Etale.forget X).map f)).left ≫
        (Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app V₂)).inv := by
  let e₁ := Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app V₁)
  let e₂ := Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app V₂)
  exact (cancel_epi e₁.hom).mp <| (cancel_mono e₂.hom).mp <|
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ e₂.hom) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) e₁.hom_inv_id).trans (Category.id_comp _)))).trans <|
      (congrArg CommaMorphism.left (j.smallEtaleBaseChangeCompForgetIso.hom.naturality f)).trans <|
      (congrArg (e₁.hom ≫ ·) ((Category.comp_id _).symm.trans <|
        (congrArg (_ ≫ ·) e₂.inv_hom_id.symm).trans (Category.assoc _ _ _).symm)).trans
        (Category.assoc _ _ _).symm


/-- Adjunction `etaleLocalizationFunctor ⋙ Over.forget ⊣ smallEtaleBaseChange`. -/
@[expose] def etaleForgetBaseChangeAdj {U X : Scheme.{0}} (j : U ⟶ X) [Etale j] :
    X.etaleLocalizationFunctor (Scheme.Etale.mk j) ⋙
      CategoryTheory.Over.forget (Scheme.Etale.mk j) ⊣
      j.smallEtaleBaseChange :=
  let L := X.etaleLocalizationFunctor (Scheme.Etale.mk j) ⋙
    CategoryTheory.Over.forget (Scheme.Etale.mk j)
  Adjunction.mkOfUnitCounit
    { unit :=
        { app W := (Scheme.Etale.forgetFullyFaithful U).preimage <|
            CategoryTheory.Over.homMk (pullback.lift (𝟙 W.left) W.hom (Category.id_comp _) ≫
              (Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app (L.obj W))).inv) <|
              (Category.assoc _ _ _).trans <|
                (congrArg (pullback.lift (𝟙 W.left) W.hom (Category.id_comp _) ≫ ·)
                  (CategoryTheory.Over.w
                    (j.smallEtaleBaseChangeCompForgetIso.inv.app (L.obj W)))).trans
                  (pullback.lift_snd _ _ _)
          naturality {W₁ W₂} g := MorphismProperty.Over.Hom.ext <| by
            let e₁ := Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app (L.obj W₁))
            let e₂ := Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app (L.obj W₂))
            have hnat := smallEtaleBaseChange_leftIso_inv_nat j (L.map g)
            change g.left ≫ pullback.lift (𝟙 W₂.left) W₂.hom (Category.id_comp _) ≫ e₂.inv =
              (pullback.lift (𝟙 W₁.left) W₁.hom (Category.id_comp _) ≫ e₁.inv) ≫
                (j.smallEtaleBaseChange.map (L.map g)).left
            refine (Category.assoc _ _ _).symm.trans <|
              (congrArg (· ≫ e₂.inv) (pullback.hom_ext ?_ ?_)).trans <|
                (Category.assoc _ _ _).trans <|
                  (congrArg (_ ≫ ·) hnat.symm).trans (Category.assoc _ _ _).symm
            · exact (Category.assoc _ _ _).trans <|
                (congrArg (g.left ≫ ·) (pullback.lift_fst _ _ _)).trans <|
                (Category.comp_id g.left).trans <| (Category.id_comp g.left).symm.trans <|
                (congrArg (· ≫ g.left) (pullback.lift_fst _ _ _).symm).trans <|
                (Category.assoc _ _ _).trans
                  (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _).symm)
            · exact (Category.assoc _ _ _).trans <|
                (congrArg (g.left ≫ ·) (pullback.lift_snd _ _ _)).trans <|
                (MorphismProperty.Over.w g).trans <| (pullback.lift_snd _ _ _).symm.trans <|
                (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _).symm).trans
                  (Category.assoc _ _ _).symm }
      counit :=
        { app V := MorphismProperty.Over.homMk
            ((Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app V)).hom ≫
              pullback.fst V.hom j) <|
            (Category.assoc _ _ _).trans <|
              (congrArg (_ ≫ ·) pullback.condition).trans <|
              (Category.assoc _ _ _).symm.trans <|
                congrArg (· ≫ j) (CategoryTheory.Over.w
                  (j.smallEtaleBaseChangeCompForgetIso.hom.app V))
          naturality {V₁ V₂} f := MorphismProperty.Over.Hom.ext <| by
            have hnat := congrArg CommaMorphism.left
              (j.smallEtaleBaseChangeCompForgetIso.hom.naturality f)
            exact (Category.assoc _ _ _).symm.trans <|
              (congrArg (· ≫ pullback.fst V₂.hom j) hnat).trans <|
              (Category.assoc _ _ _).trans <|
              (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
                (Category.assoc _ _ _).symm }
      left_triangle := NatTrans.ext <| funext fun W ↦ MorphismProperty.Over.Hom.ext <| by
        let eW := Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app (L.obj W))
        change (pullback.lift (𝟙 W.left) W.hom (Category.id_comp _) ≫ eW.inv) ≫
            (eW.hom ≫ pullback.fst _ j) = 𝟙 W.left
        exact (Category.assoc _ _ _).trans <|
          (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc eW _)).trans (pullback.lift_fst _ _ _)
      right_triangle := NatTrans.ext <| funext fun V ↦ MorphismProperty.Over.Hom.ext <| by
        let eV := Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app V)
        let eLV := Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app
          (L.obj (j.smallEtaleBaseChange.obj V)))
        let cV : L.obj (j.smallEtaleBaseChange.obj V) ⟶ V :=
          MorphismProperty.Over.homMk (eV.hom ≫ pullback.fst V.hom j) <|
            (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) pullback.condition).trans <|
              (Category.assoc _ _ _).symm.trans <| congrArg (· ≫ j)
                (CategoryTheory.Over.w (j.smallEtaleBaseChangeCompForgetIso.hom.app V))
        have hnat := smallEtaleBaseChange_leftIso_inv_nat j cV
        change (pullback.lift (𝟙 _) _ _ ≫ eLV.inv) ≫ (j.smallEtaleBaseChange.map cV).left = 𝟙 _
        refine (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) hnat).trans <|
          (Category.assoc _ _ _).symm.trans <|
          (Iso.comp_inv_eq eV).mpr <| (pullback.hom_ext ?_ ?_).trans (Category.id_comp eV.hom).symm
        · exact (Category.assoc _ _ _).trans <|
            (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans <|
            (Category.assoc _ _ _).symm.trans <|
            (congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans (Category.id_comp _)
        · exact (Category.assoc _ _ _).trans <|
            (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans <|
            (pullback.lift_snd _ _ _).trans
              (CategoryTheory.Over.w (j.smallEtaleBaseChangeCompForgetIso.hom.app V)).symm }

/-- Adjunction `smallEtaleSliceRestrict ⊣ smallEtalePushforward` for étale `j : U ⟶ X`. -/
@[expose] def smallEtaleSliceRestrictAdj {U X : Scheme.{0}} (j : U ⟶ X) [Etale j] :
    smallEtaleSliceRestrict X (Scheme.Etale.mk j) AddCommGrpCat.{0} ⊣
      j.smallEtalePushforward AddCommGrpCat.{0} :=
  let adjB := etaleForgetBaseChangeAdj j
  let S := smallEtaleSliceRestrict X (Scheme.Etale.mk j) AddCommGrpCat.{0}
  let P := j.smallEtalePushforward AddCommGrpCat.{0}
  let uApp (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{0}) : F ⟶ P.obj (S.obj F) :=
    ⟨{ app V := F.obj.map (adjB.counit.app V.unop).op ≫
        eqToHom (smallEtaleSliceRestrict_obj_obj X (Scheme.Etale.mk j) F
          (op (j.smallEtaleBaseChange.obj V.unop))).symm
       naturality {V₁ V₂} φ := by
        have hmap := smallEtaleSliceRestrict_obj_map X (Scheme.Etale.mk j) F
          (j.smallEtaleBaseChange.map φ.unop).op
        let h1 := smallEtaleSliceRestrict_obj_obj X (Scheme.Etale.mk j) F
          (op (j.smallEtaleBaseChange.obj V₁.unop))
        let h2 := smallEtaleSliceRestrict_obj_obj X (Scheme.Etale.mk j) F
          (op (j.smallEtaleBaseChange.obj V₂.unop))
        have hEq : eqToHom h1.symm ≫ eqToHom h1 = 𝟙 _ :=
          (eqToHom_trans _ _).trans (eqToHom_refl _ rfl)
        have hR : F.obj.map (adjB.counit.app V₁.unop).op ≫ eqToHom h1.symm ≫
            (S.obj F).obj.map (j.smallEtaleBaseChange.map φ.unop).op =
            F.obj.map (((X.etaleLocalizationFunctor (Scheme.Etale.mk j)).map
              (j.smallEtaleBaseChange.map φ.unop)).left ≫ adjB.counit.app V₁.unop).op ≫
              eqToHom h2.symm :=
          (congrArg (fun m ↦ F.obj.map (adjB.counit.app V₁.unop).op ≫ eqToHom h1.symm ≫ m)
            hmap).trans <|
          (congrArg (F.obj.map (adjB.counit.app V₁.unop).op ≫ ·)
            ((Category.assoc _ _ _).symm.trans <|
              (congrArg (· ≫ _) hEq).trans (Category.id_comp _))).trans <|
          (Category.assoc _ _ _).symm.trans <| congrArg (· ≫ eqToHom h2.symm)
            ((F.obj.map_comp _ _).symm.trans (congrArg F.obj.map op_comp.symm))
        exact ((Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ eqToHom h2.symm) ((F.obj.map_comp _ _).symm.trans
            (congrArg F.obj.map op_comp.symm))).trans <|
          congrArg (fun m ↦ F.obj.map m.op ≫ eqToHom h2.symm)
            (adjB.counit.naturality φ.unop).symm).trans
          ((Category.assoc _ _ _).trans hR).symm }⟩
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := uApp
          naturality {F G} η := Sheaf.hom_ext <| NatTrans.ext <| funext fun V ↦ by
            let hF := smallEtaleSliceRestrict_obj_obj X (Scheme.Etale.mk j) F
              (op (j.smallEtaleBaseChange.obj V.unop))
            let hG := smallEtaleSliceRestrict_obj_obj X (Scheme.Etale.mk j) G
              (op (j.smallEtaleBaseChange.obj V.unop))
            have hEq : eqToHom hF.symm ≫ eqToHom hF = 𝟙 _ :=
              (eqToHom_trans _ _).trans (eqToHom_refl _ rfl)
            have hm := smallEtaleSliceRestrict_map_hom_app X (Scheme.Etale.mk j) η
              (op (j.smallEtaleBaseChange.obj V.unop))
            have hR : (F.obj.map (adjB.counit.app V.unop).op ≫ eqToHom hF.symm) ≫
                (S.map η).hom.app (op (j.smallEtaleBaseChange.obj V.unop)) =
                (F.obj.map (adjB.counit.app V.unop).op ≫ η.hom.app _) ≫ eqToHom hG.symm :=
              (Category.assoc _ _ _).trans <|
              (congrArg (F.obj.map (adjB.counit.app V.unop).op ≫ ·)
                ((congrArg (eqToHom hF.symm ≫ ·) hm).trans <|
                  (Category.assoc _ _ _).symm.trans <|
                    (congrArg (· ≫ _) hEq).trans (Category.id_comp _))).trans
                (Category.assoc _ _ _).symm
            exact ((Category.assoc _ _ _).symm.trans <|
              congrArg (· ≫ eqToHom hG.symm)
                (η.hom.naturality (adjB.counit.app V.unop).op).symm).trans hR.symm }
      counit :=
        { app G := ⟨{
            app W := eqToHom (smallEtaleSliceRestrict_obj_obj X (Scheme.Etale.mk j)
              (P.obj G) W) ≫ G.obj.map (adjB.unit.app W.unop).op
            naturality {W₁ W₂} ψ := by
              have hmap := smallEtaleSliceRestrict_obj_map X (Scheme.Etale.mk j) (P.obj G) ψ
              let h1 := smallEtaleSliceRestrict_obj_obj X (Scheme.Etale.mk j) (P.obj G) W₁
              let h2 := smallEtaleSliceRestrict_obj_obj X (Scheme.Etale.mk j) (P.obj G) W₂
              have hEq : eqToHom h2.symm ≫ eqToHom h2 = 𝟙 _ :=
                (eqToHom_trans _ _).trans (eqToHom_refl _ rfl)
              have hL : (S.obj (P.obj G)).obj.map ψ ≫
                  (eqToHom h2 ≫ G.obj.map (adjB.unit.app W₂.unop).op) =
                  eqToHom h1 ≫ G.obj.map (adjB.unit.app W₂.unop ≫
                    j.smallEtaleBaseChange.map
                      (((X.etaleLocalizationFunctor (Scheme.Etale.mk j)).map ψ.unop).left)).op :=
                (congrArg (· ≫ (eqToHom h2 ≫ G.obj.map (adjB.unit.app W₂.unop).op)) hmap).trans <|
                (Category.assoc _ _ _).trans <| congrArg (eqToHom h1 ≫ ·) <|
                (Category.assoc _ _ _).trans <|
                (congrArg (G.obj.map (j.smallEtaleBaseChange.map _).op ≫ ·)
                  ((Category.assoc _ _ _).symm.trans <|
                    (congrArg (· ≫ _) hEq).trans (Category.id_comp _))).trans <|
                (G.obj.map_comp _ _).symm.trans (congrArg G.obj.map op_comp.symm)
              have hR : (eqToHom h1 ≫ G.obj.map (adjB.unit.app W₁.unop).op) ≫ G.obj.map ψ =
                  eqToHom h1 ≫ G.obj.map (ψ.unop ≫ adjB.unit.app W₁.unop).op :=
                (Category.assoc _ _ _).trans <| congrArg (eqToHom h1 ≫ ·) <|
                (G.obj.map_comp _ _).symm.trans (congrArg G.obj.map op_comp.symm)
              exact hL.trans ((congrArg (fun m ↦ eqToHom h1 ≫ G.obj.map m.op)
                (adjB.unit.naturality ψ.unop).symm).trans hR.symm) }⟩
          naturality {G₁ G₂} η := Sheaf.hom_ext <| NatTrans.ext <| funext fun W ↦ by
            let h1 := smallEtaleSliceRestrict_obj_obj X (Scheme.Etale.mk j) (P.obj G₁) W
            let h2 := smallEtaleSliceRestrict_obj_obj X (Scheme.Etale.mk j) (P.obj G₂) W
            have hEq : eqToHom h2.symm ≫ eqToHom h2 = 𝟙 _ :=
              (eqToHom_trans _ _).trans (eqToHom_refl _ rfl)
            have hm := smallEtaleSliceRestrict_map_hom_app X (Scheme.Etale.mk j) (P.map η) W
            have hL : (S.map (P.map η)).hom.app W ≫
                (eqToHom h2 ≫ G₂.obj.map (adjB.unit.app W.unop).op) =
                eqToHom h1 ≫ (η.hom.app _ ≫ G₂.obj.map (adjB.unit.app W.unop).op) :=
              (congrArg (· ≫ (eqToHom h2 ≫ G₂.obj.map (adjB.unit.app W.unop).op)) hm).trans <|
              (Category.assoc _ _ _).trans <| congrArg (eqToHom h1 ≫ ·) <|
              (Category.assoc _ _ _).trans <| congrArg (η.hom.app _ ≫ ·) <|
              (Category.assoc _ _ _).symm.trans <|
                (congrArg (· ≫ _) hEq).trans (Category.id_comp _)
            exact hL.trans <| (congrArg (eqToHom h1 ≫ ·)
              (η.hom.naturality (adjB.unit.app W.unop).op).symm).trans (Category.assoc _ _ _).symm }
      left_triangle := NatTrans.ext <| funext fun F ↦ Sheaf.hom_ext <|
        NatTrans.ext <| funext fun W ↦ by
        let LW : X.Etale := ((X.etaleLocalizationFunctor (Scheme.Etale.mk j)).obj W.unop).left
        let h1 := smallEtaleSliceRestrict_obj_obj X (Scheme.Etale.mk j) F W
        let h2 := smallEtaleSliceRestrict_obj_obj X (Scheme.Etale.mk j) (P.obj (S.obj F)) W
        let h3 := smallEtaleSliceRestrict_obj_obj X (Scheme.Etale.mk j) F
          (op (j.smallEtaleBaseChange.obj LW))
        have hEq2 : eqToHom h2.symm ≫ eqToHom h2 = 𝟙 _ :=
          (eqToHom_trans _ _).trans (eqToHom_refl _ rfl)
        have hEq3 : eqToHom h3.symm ≫ eqToHom h3 = 𝟙 _ :=
          (eqToHom_trans _ _).trans (eqToHom_refl _ rfl)
        have hEq1 : eqToHom h1 ≫ eqToHom h1.symm = 𝟙 _ :=
          (eqToHom_trans _ _).trans (eqToHom_refl _ rfl)
        have htri : ((X.etaleLocalizationFunctor (Scheme.Etale.mk j)).map
            (adjB.unit.app W.unop)).left ≫ adjB.counit.app LW = 𝟙 LW :=
          adjB.left_triangle_components W.unop
        have hm := smallEtaleSliceRestrict_map_hom_app X (Scheme.Etale.mk j) (uApp F) W
        have hmap := smallEtaleSliceRestrict_obj_map X (Scheme.Etale.mk j) F
          (adjB.unit.app W.unop).op
        change ((S.map (uApp F)).hom.app W) ≫ 𝟙 _ ≫
          (eqToHom h2 ≫ (S.obj F).obj.map (adjB.unit.app W.unop).op) = 𝟙 _
        refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans ?_
        refine (congrArg (· ≫ (eqToHom h2 ≫ (S.obj F).obj.map (adjB.unit.app W.unop).op))
          hm).trans ?_
        refine (Category.assoc _ _ _).trans <| (congrArg (eqToHom h1 ≫ ·) ?_).trans hEq1
        refine (Category.assoc _ _ _).trans <|
          (congrArg ((F.obj.map (adjB.counit.app LW).op ≫ eqToHom h3.symm) ≫ ·)
            ((Category.assoc _ _ _).symm.trans <|
              (congrArg (· ≫ _) hEq2).trans (Category.id_comp _))).trans ?_
        refine (congrArg ((F.obj.map (adjB.counit.app LW).op ≫ eqToHom h3.symm) ≫ ·) hmap).trans ?_
        refine (Category.assoc _ _ _).trans <|
          (congrArg (F.obj.map (adjB.counit.app LW).op ≫ ·)
            ((Category.assoc _ _ _).symm.trans <|
              (congrArg (· ≫ _) hEq3).trans (Category.id_comp _))).trans ?_
        refine (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ eqToHom h1.symm)
            ((F.obj.map_comp _ _).symm.trans <|
              (congrArg F.obj.map (op_comp.symm.trans (congrArg Opposite.op htri))).trans
                (F.obj.map_id _))).trans (Category.id_comp _)
      right_triangle := NatTrans.ext <| funext fun G ↦ Sheaf.hom_ext <|
        NatTrans.ext <| funext fun V ↦ by
        let hO := smallEtaleSliceRestrict_obj_obj X (Scheme.Etale.mk j) (P.obj G)
          (op (j.smallEtaleBaseChange.obj V.unop))
        have hEq : eqToHom hO.symm ≫ eqToHom hO = 𝟙 _ :=
          (eqToHom_trans _ _).trans (eqToHom_refl _ rfl)
        have htri : adjB.unit.app (j.smallEtaleBaseChange.obj V.unop) ≫
            j.smallEtaleBaseChange.map (adjB.counit.app V.unop) = 𝟙 _ :=
          adjB.right_triangle_components V.unop
        change (G.obj.map (j.smallEtaleBaseChange.map (adjB.counit.app V.unop)).op ≫
            eqToHom hO.symm) ≫ 𝟙 _ ≫
            (eqToHom hO ≫ G.obj.map (adjB.unit.app (j.smallEtaleBaseChange.obj V.unop)).op) = 𝟙 _
        exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans <|
          (Category.assoc _ _ _).trans <|
          (congrArg (G.obj.map (j.smallEtaleBaseChange.map (adjB.counit.app V.unop)).op ≫ ·)
            ((Category.assoc _ _ _).symm.trans <|
              (congrArg (· ≫ _) hEq).trans (Category.id_comp _))).trans <|
          (G.obj.map_comp _ _).symm.trans <|
          (congrArg G.obj.map (op_comp.symm.trans (congrArg Opposite.op htri))).trans
            (G.obj.map_id _) }

/-- Canonical isomorphism `j^* ≅ smallEtaleSliceRestrict X (mk j)` for étale `j : U ⟶ X`. -/
@[expose] def smallEtalePullbackIsoSliceRestrict {U X : Scheme.{0}} (j : U ⟶ X) [Etale j] :
    j.smallEtaleBaseChange.sheafPullback AddCommGrpCat.{0}
        X.smallEtaleTopology U.smallEtaleTopology ≅
      smallEtaleSliceRestrict X (Scheme.Etale.mk j) AddCommGrpCat.{0} :=
  (j.smallEtaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{0} X.smallEtaleTopology
    U.smallEtaleTopology).leftAdjointUniq (smallEtaleSliceRestrictAdj j)

private lemma injective_of_adj {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] {L : 𝒜 ⥤ ℬ} {R : ℬ ⥤ 𝒜}
    (adj : L ⊣ R) [L.PreservesMonomorphisms] (I : ℬ) [Injective I] : Injective (R.obj I) := by
  constructor; intro X Y f g _
  have _ : Mono (L.map g) := L.map_mono g
  refine ⟨adj.homEquiv Y I (Injective.factorThru ((adj.homEquiv X I).symm f) (L.map g)), ?_⟩
  rw [← adj.homEquiv_naturality_left, Injective.comp_factorThru, Equiv.apply_symm_apply]

/-- Pullback along an étale morphism preserves injective abelian sheaves. -/
theorem smallEtalePullback_preservesInjective {U X : Scheme.{0}} (j : U ⟶ X) [Etale j]
    (I : Sheaf X.smallEtaleTopology AddCommGrpCat.{0}) [Injective I] :
    Injective ((j.smallEtaleBaseChange.sheafPullback AddCommGrpCat.{0} X.smallEtaleTopology
      U.smallEtaleTopology).obj I) := by
  open scoped PaperLib.AlgebraicGeometry.Cohomology in
  have _ : Injective ((X.smallEtaleTopology.overPullback AddCommGrpCat.{0}
      (Scheme.Etale.mk j)).obj I) :=
    injective_of_adj ((CategoryTheory.Over.forget (Scheme.Etale.mk j)).sheafAdjunctionContinuous
      AddCommGrpCat.{0} (X.smallEtaleTopology.over (Scheme.Etale.mk j)) X.smallEtaleTopology) I
  have hS : Injective ((smallEtaleSliceRestrict X (Scheme.Etale.mk j) AddCommGrpCat.{0}).obj I) :=
    injective_of_adj (X.etaleSliceSheafEquiv (Scheme.Etale.mk j) AddCommGrpCat.{0}).toAdjunction
      ((X.smallEtaleTopology.overPullback AddCommGrpCat.{0} (Scheme.Etale.mk j)).obj I)
  exact @Injective.of_iso _ _ _ _ ((smallEtalePullbackIsoSliceRestrict j).app I).symm hS

end TestRingComparison

end PaperLib.AlgebraicGeometry.Cohomology.Etale
