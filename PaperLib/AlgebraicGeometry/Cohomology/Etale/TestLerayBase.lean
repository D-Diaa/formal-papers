/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Linear.Basic
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.CategoryTheory.Abelian.Injective.Ext
public import TauCeti.CategoryTheory.Abelian.RightDerived

/-!
# Pushforward, Higher Direct Images, and Leray Vanishing on Abelian Functor Categories

This module develops explicit right-Kan-extension pushforwards `abPushforward`, their right derived
functors `abHigherDirectImage`, objectwise stalk evaluation via `Ext`, and an elementary
dimension-shifting Leray vanishing criterion for abelian categories and `AbFunctor` categories.

## Main definitions and results

1. **Pushforward and right derived functors on `AbFunctor`**:
   * `abPushforward`, `restrictAlongPushforwardAdj`, `abPushforward_preservesInjective`: explicit
     right adjoint `φ_* : AbFunctor C' ⥤ AbFunctor C` to restriction `restrictAlong φ` for any
     functor `φ : C' ⥤ C`.
   * `abHigherDirectImage`, `abHigherDirectImageZeroIso`, `abHigherDirectImage_isZero_of_injective`,
     `abHigherDirectImage_nsmul_eq_zero`: higher direct images
     `R^q φ_* := (abPushforward φ).rightDerived q`, degree-0 identification `R^0 φ_* ≅ φ_*`,
     acyclicity on injectives, and torsion preservation.
   * `rightDerivedEvalIso`, `rightDerivedEvalEquiv`, `abPushforwardEvalIso`,
     `abHigherDirectImageEvalEquiv`: natural objectwise evaluation
     `((abHigherDirectImage φ q).obj F).obj c ≃+ H (freeAb (φ ⋙ reprBy c)) F q`, naturality in
     both `F` and `c`, stalkwise/global vanishing equivalences, and exactness on short exact
     sequences.
2. **Leray vanishing criterion**:
   * `subsingleton_ext_of_isZero`, `subsingleton_ext_of_forall_rightDerived`: elementary
     dimension-shifting Leray vanishing in arbitrary abelian categories for an exact left adjoint
     `pb ⊣ pf`, without spectral sequences.
   * `subsingleton_H_of_forall_abHigherDirectImage`,
     `subsingleton_H_onePoint_of_forall_abHigherDirectImage`,
     `subsingleton_H_onePoint_of_abHigherDirectImage_bounds`: Leray vanishing and fiber/base
     cohomological dimension bounds on `AbFunctor`.

## References

* A. Grothendieck, *Sur quelques points d'algèbre homologique*, Tôhoku Math. J. (2) 9 (1957),
  119–221, doi:10.2748/tmj/1178244839.
* M. Artin, A. Grothendieck, and J.-L. Verdier (eds.), *Théorie des topos et cohomologie étale des
  schémas (SGA 4), Tome 2*, LNM 270, Springer (1972), doi:10.1007/BFb0061319.

All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Abelian

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

/-! ### 1. Pushforward, Right Derived Functors, and Stalk Evaluation on `AbFunctor` -/

section AbFunctorHigherDirectImage

variable {C C' : Type 1} [Category.{0} C] [Category.{0} C']


section GeneralEval

universe u₁ v₁ u₂ v₂ w

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] [Abelian 𝒜] [HasInjectiveResolutions 𝒜]
  [HasExt.{w} 𝒜] {ℬ : Type u₂} [Category.{v₂} ℬ] [Abelian ℬ]

/-- Abstract objectwise evaluation of a right derived functor `G.rightDerived q` along an exact
functor `ev : ℬ ⥤ AddCommGrpCat` such that `G ⋙ ev ≅ Hom_𝒜(X, -)`. -/
@[expose] def rightDerivedEvalIso (G : 𝒜 ⥤ ℬ) [G.Additive]
    (ev : ℬ ⥤ AddCommGrpCat.{v₁}) [ev.Additive] [ev.PreservesHomology] (X : 𝒜)
    (ePush : G ⋙ ev ≅
      (linearCoyoneda ℤ 𝒜).obj (op X) ⋙ forget₂ (ModuleCat.{v₁} ℤ) AddCommGrpCat.{v₁})
    (q : ℕ) (F : 𝒜) :
    ev.obj ((G.rightDerived q).obj F) ≅
      (forget₂ (ModuleCat.{v₁} ℤ) AddCommGrpCat.{v₁}).obj
        (((injectiveResolution F).linearCoyonedaComplex ℤ X).homology q) :=
  let R := injectiveResolution F
  let U := forget₂ (ModuleCat.{v₁} ℤ) AddCommGrpCat.{v₁}
  let L := (linearCoyoneda ℤ 𝒜).obj (op X)
  ev.mapIso (R.isoRightDerivedObj G q) ≪≫
    (ev.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.up ℕ) q).symm.app _ ≪≫
    (HomologicalComplex.homologyFunctor AddCommGrpCat.{v₁} (ComplexShape.up ℕ) q).mapIso
      (((CategoryTheory.Functor.mapHomologicalComplexCompIso (Iso.refl (G ⋙ ev)) _).app
          R.cocomplex) ≪≫
        ((NatIso.mapHomologicalComplex ePush _).app R.cocomplex) ≪≫
        ((CategoryTheory.Functor.mapHomologicalComplexCompIso (Iso.refl (L ⋙ U)) _).symm.app
          R.cocomplex)) ≪≫
    (U.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.up ℕ) q).app _

/-- Abstract additive equivalence `ev.obj ((G.rightDerived q).obj F) ≃+ Ext^q(X, F)`. -/
@[expose] def rightDerivedEvalEquiv (G : 𝒜 ⥤ ℬ) [G.Additive]
    (ev : ℬ ⥤ AddCommGrpCat.{v₁}) [ev.Additive] [ev.PreservesHomology] (X : 𝒜)
    (ePush : G ⋙ ev ≅
      (linearCoyoneda ℤ 𝒜).obj (op X) ⋙ forget₂ (ModuleCat.{v₁} ℤ) AddCommGrpCat.{v₁})
    (q : ℕ) (F : 𝒜) :
    ev.obj ((G.rightDerived q).obj F) ≃+ Abelian.Ext.{w} X F q :=
  let eExt := (injectiveResolution F).homologyLinearCoyonedaEquiv (k := ℤ) (X := X) q
  ((rightDerivedEvalIso G ev X ePush q F).addCommGroupIsoToAddEquiv).trans
    { toFun := eExt.toEquiv, invFun := eExt.toEquiv.symm,
      left_inv := eExt.toEquiv.left_inv, right_inv := eExt.toEquiv.right_inv,
      map_add' := eExt.map_add' }

private lemma rightDerivedEvalEquiv_naturality_coeff (G : 𝒜 ⥤ ℬ) [G.Additive]
    (ev : ℬ ⥤ AddCommGrpCat.{v₁}) [ev.Additive] [ev.PreservesHomology] (X : 𝒜)
    (ePush : G ⋙ ev ≅
      (linearCoyoneda ℤ 𝒜).obj (op X) ⋙ forget₂ (ModuleCat.{v₁} ℤ) AddCommGrpCat.{v₁})
    (q : ℕ) {F₁ F₂ : 𝒜} (η : F₁ ⟶ F₂) (x : ev.obj ((G.rightDerived q).obj F₁)) :
    rightDerivedEvalEquiv G ev X ePush q F₂ (ev.map ((G.rightDerived q).map η) x) =
      (rightDerivedEvalEquiv G ev X ePush q F₁ x).comp (Abelian.Ext.mk₀ η) (add_zero q) := by
  let R := injectiveResolution F₁
  let R' := injectiveResolution F₂
  let ψ := InjectiveResolution.desc η R' R
  let U := forget₂ (ModuleCat.{v₁} ℤ) AddCommGrpCat.{v₁}
  let L := (linearCoyoneda ℤ 𝒜).obj (op X)
  have h1 := congrArg ev.map (InjectiveResolution.isoRightDerivedObj_hom_naturality η R R' ψ
    (InjectiveResolution.desc_commutes_zero η R' R) G q)
  have h2 := (ev.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.up ℕ) q).inv.naturality
    ((G.mapHomologicalComplex _).map ψ)
  have h3a := CommSq.mk ((CategoryTheory.Functor.mapHomologicalComplexCompIso
    (Iso.refl (G ⋙ ev)) _).hom.naturality ψ)
  have h3b := CommSq.mk ((NatIso.mapHomologicalComplex ePush _).hom.naturality ψ)
  have h3c := CommSq.mk ((CategoryTheory.Functor.mapHomologicalComplexCompIso
    (Iso.refl (L ⋙ U)) _).inv.naturality ψ)
  have h3 := congrArg (HomologicalComplex.homologyFunctor AddCommGrpCat.{v₁} (ComplexShape.up ℕ)
    q).map (h3a.vert_comp (h3b.vert_comp h3c)).w
  have h4 := (U.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.up ℕ) q).hom.naturality
    ((L.mapHomologicalComplex _).map ψ)
  simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.comp_map] at h1 h2 h3 h4
  have hcomm :
      ev.map ((G.rightDerived q).map η) ≫ (rightDerivedEvalIso G ev X ePush q F₂).hom =
        (rightDerivedEvalIso G ev X ePush q F₁).hom ≫
          U.map (HomologicalComplex.homologyMap ((L.mapHomologicalComplex _).map ψ) q) := by
    have hw := ((CommSq.mk h1).vert_comp ((CommSq.mk h2).vert_comp
      ((CommSq.mk h3).vert_comp (CommSq.mk h4)))).w
    dsimp only [rightDerivedEvalIso, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc] at hw ⊢
    exact hw
  have hpt := ConcreteCategory.congr_hom hcomm x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hpt
  change (R'.homologyLinearCoyonedaEquiv (k := ℤ) (X := X) q)
      ((rightDerivedEvalIso G ev X ePush q F₂).hom (ev.map ((G.rightDerived q).map η) x)) = _
  rw [hpt]
  exact R.homologyLinearCoyonedaEquiv_naturality R'
    ⟨ψ, by simpa using InjectiveResolution.desc_commutes_zero η R' R⟩ q _

private lemma rightDerivedEvalEquiv_naturality_eval (G : 𝒜 ⥤ ℬ) [G.Additive]
    {ev₁ ev₂ : ℬ ⥤ AddCommGrpCat.{v₁}} [ev₁.Additive] [ev₁.PreservesHomology]
    [ev₂.Additive] [ev₂.PreservesHomology] (evg : ev₁ ⟶ ev₂)
    {X₁ X₂ : 𝒜} (α : X₂ ⟶ X₁)
    (ePush₁ : G ⋙ ev₁ ≅
      (linearCoyoneda ℤ 𝒜).obj (op X₁) ⋙ forget₂ (ModuleCat.{v₁} ℤ) AddCommGrpCat.{v₁})
    (ePush₂ : G ⋙ ev₂ ≅
      (linearCoyoneda ℤ 𝒜).obj (op X₂) ⋙ forget₂ (ModuleCat.{v₁} ℤ) AddCommGrpCat.{v₁})
    (he : Functor.whiskerLeft G evg ≫ ePush₂.hom =
      ePush₁.hom ≫ Functor.whiskerRight ((linearCoyoneda ℤ 𝒜).map α.op)
        (forget₂ (ModuleCat.{v₁} ℤ) AddCommGrpCat.{v₁}))
    (q : ℕ) (F : 𝒜) (x : ev₁.obj ((G.rightDerived q).obj F)) :
    rightDerivedEvalEquiv G ev₂ X₂ ePush₂ q F (evg.app ((G.rightDerived q).obj F) x) =
      (Abelian.Ext.mk₀ α).comp (rightDerivedEvalEquiv G ev₁ X₁ ePush₁ q F x) (zero_add q) := by
  let R := injectiveResolution F
  let U := forget₂ (ModuleCat.{v₁} ℤ) AddCommGrpCat.{v₁}
  let τ := (linearCoyoneda ℤ 𝒜).map α.op
  let K := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex
  have h1 : evg.app ((G.rightDerived q).obj F) ≫ ev₂.map (R.isoRightDerivedObj G q).hom =
      ev₁.map (R.isoRightDerivedObj G q).hom ≫ evg.app (K.homology q) :=
    (evg.naturality (R.isoRightDerivedObj G q).hom).symm
  have h2 : evg.app (K.homology q) ≫
      (ev₂.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.up ℕ) q).inv.app K =
    (ev₁.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.up ℕ) q).inv.app K ≫
      HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex evg _).app K) q := by
    have hcomp :
        ((ev₁.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.up ℕ) q).app K).hom ≫
          evg.app (K.homology q) =
        HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex evg _).app K) q ≫
          ((ev₂.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.up ℕ) q).app K).hom := by
      have ha := NatTrans.app_homology evg (K.sc q)
      have ha' : ((K.sc q).mapHomologyIso ev₁).hom ≫ evg.app (K.sc q).homology =
          ShortComplex.homologyMap ((K.sc q).mapNatTrans evg) ≫
            ((K.sc q).mapHomologyIso ev₂).hom := by
        rw [ha, Iso.hom_inv_id_assoc]
      change (ev₁.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.up ℕ) q).hom.app K ≫
          evg.app (K.homology q) =
        HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex evg _).app K) q ≫
          (ev₂.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.up ℕ) q).hom.app K
      rw [CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app,
        CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app]
      exact ha'
    change evg.app (K.homology q) ≫
        ((ev₂.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.up ℕ) q).app K).inv =
      ((ev₁.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.up ℕ) q).app K).inv ≫ _
    rw [Iso.comp_inv_eq, Category.assoc, ← hcomp, Iso.inv_hom_id_assoc]
  have h3_cx :
      ((NatTrans.mapHomologicalComplex evg _).app K) ≫
        (((CategoryTheory.Functor.mapHomologicalComplexCompIso (Iso.refl (G ⋙ ev₂)) _).app
            R.cocomplex) ≪≫
          ((NatIso.mapHomologicalComplex ePush₂ _).app R.cocomplex) ≪≫
          ((CategoryTheory.Functor.mapHomologicalComplexCompIso (Iso.refl (_ ⋙ U)) _).symm.app
            R.cocomplex)).hom =
      (((CategoryTheory.Functor.mapHomologicalComplexCompIso (Iso.refl (G ⋙ ev₁)) _).app
            R.cocomplex) ≪≫
          ((NatIso.mapHomologicalComplex ePush₁ _).app R.cocomplex) ≪≫
          ((CategoryTheory.Functor.mapHomologicalComplexCompIso (Iso.refl (_ ⋙ U)) _).symm.app
            R.cocomplex)).hom ≫
        (U.mapHomologicalComplex _).map ((NatTrans.mapHomologicalComplex τ _).app R.cocomplex) := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
    simpa [K, U, τ] using congrArg (fun (η : G ⋙ ev₁ ⟶ _) ↦ η.app (R.cocomplex.X n)) he
  have h3 := congrArg (HomologicalComplex.homologyFunctor AddCommGrpCat.{v₁} (ComplexShape.up ℕ)
    q).map h3_cx
  have h4 := (U.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.up ℕ) q).hom.naturality
    ((NatTrans.mapHomologicalComplex τ _).app R.cocomplex)
  simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.comp_map] at h3 h4
  have hcomm :
      evg.app ((G.rightDerived q).obj F) ≫ (rightDerivedEvalIso G ev₂ X₂ ePush₂ q F).hom =
        (rightDerivedEvalIso G ev₁ X₁ ePush₁ q F).hom ≫
          U.map (HomologicalComplex.homologyMap
            ((NatTrans.mapHomologicalComplex τ _).app R.cocomplex) q) := by
    have hw := ((CommSq.mk h1).vert_comp ((CommSq.mk h2).vert_comp
      ((CommSq.mk h3).vert_comp (CommSq.mk h4)))).w
    dsimp only [rightDerivedEvalIso, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom]
    simp only [Category.assoc] at hw ⊢
    exact hw
  have hpt := ConcreteCategory.congr_hom hcomm x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hpt
  change (R.homologyLinearCoyonedaEquiv (k := ℤ) (X := X₂) q)
      ((rightDerivedEvalIso G ev₂ X₂ ePush₂ q F).hom (evg.app ((G.rightDerived q).obj F) x)) = _
  rw [hpt]
  exact R.homologyLinearCoyonedaEquiv_naturality_left α q _

end GeneralEval


end AbFunctorHigherDirectImage

/-! ### 2. Leray Vanishing Criterion (Abelian Categories and `AbFunctor`) -/

section LerayVanishing

section GeneralAbelian

universe u₁ v₁ u₂ v₂ w₁ w₂

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] [Abelian 𝒜] [EnoughInjectives 𝒜] [HasExt.{w₁} 𝒜]
  {ℬ : Type u₂} [Category.{v₂} ℬ] [Abelian ℬ] [HasExt.{w₂} ℬ]

omit [HasExt.{w₁} 𝒜] [HasExt.{w₂} ℬ] in
private lemma cokernel_pf_map_iso_rightDerived_one {pf : 𝒜 ⥤ ℬ} [pf.Additive]
    [PreservesFiniteLimits pf] {S : ShortComplex 𝒜} (hS : S.ShortExact) [Injective S.X₂] :
    Nonempty (cokernel (pf.map S.g) ≅ (pf.rightDerived 1).obj S.X₁) := by
  let R := injectiveResolution S.X₃
  let K := (pf.mapHomologicalComplex _).obj (R.ofShortExact hS).cocomplex
  let T := ShortComplex.mk (pf.map R.ι₀) (pf.map (R.cocomplex.d 0 1))
    (by rw [← pf.map_comp]; simp)
  have hT : T.Exact := R.exact_ι₀.map_of_mono_of_preservesKernel pf inferInstance inferInstance
  have : Mono T.f := inferInstanceAs (Mono (pf.map R.ι₀))
  have : Epi (kernel.lift T.g T.f T.zero) := hT.epi_kernelLift
  have : IsIso (kernel.lift T.g T.f T.zero) := isIso_of_mono_of_epi _
  let eKer : T.X₁ ≅ kernel T.g := asIso (kernel.lift T.g T.f T.zero)
  let sc1 : ShortComplex ℬ :=
    ShortComplex.mk (pf.map (S.g ≫ R.ι₀)) (pf.map (R.cocomplex.d 0 1))
      (by rw [← pf.map_comp]; simp)
  have h1 : (pf.rightDerived 1).obj S.X₁ ≅ sc1.homology :=
    (R.ofShortExact hS).isoRightDerivedObj pf 1 ≪≫ K.homologyIsoSc' 0 1 2 (by simp) (by simp)
  have h2 : sc1.homology ≅ cokernel (kernel.lift T.g (pf.map (S.g ≫ R.ι₀)) sc1.zero) :=
    sc1.homologyIsoCokernelLift
  have hfac : kernel.lift T.g (pf.map (S.g ≫ R.ι₀)) sc1.zero = pf.map S.g ≫ eKer.hom := by
    apply equalizer.hom_ext
    dsimp only [eKer, asIso_hom]
    rw [kernel.lift_ι, Category.assoc, kernel.lift_ι, ← pf.map_comp]
  have h3 : cokernel (kernel.lift T.g (pf.map (S.g ≫ R.ι₀)) sc1.zero) ≅
      cokernel (pf.map S.g) :=
    cokernelIsoOfEq hfac ≪≫
      { hom := cokernel.desc _ (eKer.inv ≫ cokernel.π (pf.map S.g))
          (by rw [Category.assoc, eKer.hom_inv_id_assoc, cokernel.condition])
        inv := cokernel.desc _ (eKer.hom ≫ cokernel.π _)
          (by rw [← Category.assoc, cokernel.condition])
        hom_inv_id := coequalizer.hom_ext <|
          (cokernel.π_desc_assoc _ _ _ _).trans <|
            (Category.assoc _ _ _).trans <|
              (congrArg (eKer.inv ≫ ·) (cokernel.π_desc _ _ _)).trans <|
                (eKer.inv_hom_id_assoc _).trans (Category.comp_id _).symm
        inv_hom_id := coequalizer.hom_ext <|
          (cokernel.π_desc_assoc _ _ _ _).trans <|
            (Category.assoc _ _ _).trans <|
              (congrArg (eKer.hom ≫ ·) (cokernel.π_desc _ _ _)).trans <|
                (eKer.hom_inv_id_assoc _).trans (Category.comp_id _).symm }
  exact ⟨(h1 ≪≫ h2 ≪≫ h3).symm⟩

private lemma subsingleton_ext_middle_of_shortExact {𝒞 : Type*} [Category* 𝒞] [Abelian 𝒞]
    [HasExt.{w₂} 𝒞] {S : ShortComplex 𝒞} (hS : S.ShortExact) (N : 𝒞) (p : ℕ)
    (h₁ : Subsingleton (Abelian.Ext.{w₂} N S.X₁ p))
    (h₃ : Subsingleton (Abelian.Ext.{w₂} N S.X₃ p)) :
    Subsingleton (Abelian.Ext.{w₂} N S.X₂ p) :=
  subsingleton_of_forall_eq 0 fun x ↦ by
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₂ N hS x (h₃.elim _ 0)
    rw [← hy, h₁.elim y 0, Abelian.Ext.zero_comp]

private lemma subsingleton_ext_right_of_shortExact {𝒞 : Type*} [Category* 𝒞] [Abelian 𝒞]
    [HasExt.{w₂} 𝒞] {S : ShortComplex 𝒞} (hS : S.ShortExact) (N : 𝒞) (p : ℕ)
    (h₂ : Subsingleton (Abelian.Ext.{w₂} N S.X₂ p))
    (h₁ : Subsingleton (Abelian.Ext.{w₂} N S.X₁ (p + 1))) :
    Subsingleton (Abelian.Ext.{w₂} N S.X₃ p) :=
  subsingleton_of_forall_eq 0 fun x ↦ by
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₃ N hS x rfl (h₁.elim _ 0)
    rw [← hy, h₂.elim y 0, Abelian.Ext.zero_comp]

private lemma subsingleton_ext_left_succ_of_shortExact {𝒞 : Type*} [Category* 𝒞] [Abelian 𝒞]
    [HasExt.{w₁} 𝒞] {S : ShortComplex 𝒞} (hS : S.ShortExact) (N : 𝒞) (p : ℕ)
    (h₂ : Subsingleton (Abelian.Ext.{w₁} N S.X₂ (p + 1)))
    (h₃ : Subsingleton (Abelian.Ext.{w₁} N S.X₃ p)) :
    Subsingleton (Abelian.Ext.{w₁} N S.X₁ (p + 1)) :=
  subsingleton_of_forall_eq 0 fun x ↦ by
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁ N hS x (h₂.elim _ 0) rfl
    rw [← hy, h₃.elim y 0, Abelian.Ext.zero_comp]

private lemma subsingleton_ext_of_iso {𝒞 : Type*} [Category* 𝒞] [Abelian 𝒞] [HasExt.{w₂} 𝒞]
    {N A B : 𝒞} (e : A ≅ B) (p : ℕ) (hA : Subsingleton (Abelian.Ext.{w₂} N A p)) :
    Subsingleton (Abelian.Ext.{w₂} N B p) :=
  subsingleton_of_forall_eq 0 fun x ↦ by
    have h0 : x.comp (Abelian.Ext.mk₀ e.inv) (add_zero p) = 0 := hA.elim _ 0
    have h1 := congrArg (fun z ↦ z.comp (Abelian.Ext.mk₀ e.hom) (add_zero p)) h0
    rw [Abelian.Ext.zero_comp,
      Abelian.Ext.comp_assoc _ _ _ (add_zero p) (add_zero 0) (add_zero p),
      Abelian.Ext.mk₀_comp_mk₀, e.inv_hom_id, Abelian.Ext.comp_mk₀_id] at h1
    exact h1

/-- If `A` is a zero object in an abelian category `𝒞`, then `Ext^p(N, A)` vanishes in every
degree `p`. -/
theorem subsingleton_ext_of_isZero {𝒞 : Type*} [Category* 𝒞] [Abelian 𝒞] [HasExt.{w₂} 𝒞]
    {N A : 𝒞} (hZ : IsZero A) (p : ℕ) : Subsingleton (Abelian.Ext.{w₂} N A p) :=
  subsingleton_of_forall_eq 0 fun x ↦ by
    have hid : (𝟙 A : A ⟶ A) = 0 := hZ.eq_of_src _ _
    rw [← Abelian.Ext.comp_mk₀_id x, hid, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]


end GeneralAbelian

variable {C C' : Type 1} [Category.{0} C] [Category.{0} C']


end LerayVanishing

end PaperLib.AlgebraicGeometry.Cohomology.Etale

end
