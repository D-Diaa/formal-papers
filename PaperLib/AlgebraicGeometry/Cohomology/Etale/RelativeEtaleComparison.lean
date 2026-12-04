/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TestRingComparison
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Relative

import Mathlib.Algebra.FiveLemma
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import TauCeti.CategoryTheory.Sites.ConstantSheaf

/-!
# Relative Small Étale to Test-Ring Cohomology Comparison and Galois Equivariance

For an étale monomorphism `j : U ⟶ X`, this module constructs the relative small étale to
test-ring comparison homomorphism `testRingSmallEtaleRelativeHom`, proves its compatibility with
`relativeH'.toH'` and the connecting homomorphism `δ`
(`testRingSmallEtaleRelativeHom_delta`), upgrades
it to the relative comparison isomorphism `testRingSmallEtaleRelativeIso` under test-ring étale
acyclicity of `X` and `U`, and proves full naturality (`testRingSmallEtaleRelativeIso_naturality`)
and explicit Galois equivariance (`testRingSmallEtaleRelativeIso_galoisEquivariant`) on base-changed
pairs `(Y_Ω, U_Ω)`.

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier (eds.), *Théorie des topos et cohomologie étale des
  schémas (SGA 4), Tome 2*, LNM 270, Springer (1972), Exposés V–VIII, doi:10.1007/BFb0061319.
* B. Bhatt and A. Mathew, *The arc-topology*, Duke Math. J. 170 (2021), no. 9, 1899–1988,
  doi:10.1215/00127094-2020-0088.
* U. Görtz and T. Wedhorn, *Algebraic Geometry II: Cohomology of Schemes*, Springer Spektrum
  (2023), doi:10.1007/978-3-658-43031-3, ISBN 978-3-658-43031-3.
* J. S. Milne, *Étale Cohomology*, Princeton Math. Ser. 33, Princeton Univ. Press (1980),
  ISBN 978-0-691-08238-7.

All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Abelian AlgebraicGeometry
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
open scoped _root_.AlgebraicGeometry.Scheme

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

private local instance (priority := high) instHasSheafifySmallEtaleAb (X : Scheme.{0}) :
    HasSheafify X.smallEtaleTopology AddCommGrpCat.{0} := inferInstance
private local instance (priority := high) instHasExtSmallEtaleAb (X : Scheme.{0}) :
    @HasExt.{0} (Sheaf X.smallEtaleTopology AddCommGrpCat.{0}) _ CategoryTheory.sheafIsAbelian :=
  (inferInstance : HasExt.{0} (Sheaf X.smallEtaleTopology AddCommGrpCat.{0}))
private local instance (priority := high) instEnoughInjectivesSmallEtaleAb (X : Scheme.{0}) :
    EnoughInjectives (Sheaf X.smallEtaleTopology AddCommGrpCat.{0}) := inferInstance
private local instance instPFLBaseChange {U X : Scheme.{0}} (f : U ⟶ X) :
    PreservesFiniteLimits (f.smallEtaleBaseChange.sheafPullback AddCommGrpCat.{0}
      X.smallEtaleTopology U.smallEtaleTopology) :=
  inferInstanceAs (PreservesFiniteLimits (f.smallEtalePullback AddCommGrpCat.{0}))
private local instance instPFCBaseChange {U X : Scheme.{0}} (f : U ⟶ X) :
    PreservesFiniteColimits (f.smallEtaleBaseChange.sheafPullback AddCommGrpCat.{0}
      X.smallEtaleTopology U.smallEtaleTopology) :=
  inferInstanceAs (PreservesFiniteColimits (f.smallEtalePullback AddCommGrpCat.{0}))
private local instance instAddBaseChange {U X : Scheme.{0}} (f : U ⟶ X) :
    (f.smallEtaleBaseChange.sheafPullback AddCommGrpCat.{0}
      X.smallEtaleTopology U.smallEtaleTopology).Additive :=
  inferInstanceAs ((f.smallEtalePullback AddCommGrpCat.{0}).Additive)

private lemma colimit_ι_eq_of_obj_eq {J C : Type*} [Category* J] [Category* C] (D : J ⥤ C)
    [HasColimit D] {a b : J} (h : a = b) (hD : D.obj a = D.obj b) :
    colimit.ι D a = eqToHom hD ≫ colimit.ι D b := by subst h; simp

private lemma ext_pre_mapExactFunctor_pre_post.{u, v, w} {𝒜 ℬ 𝒞 : Type*} [Category* 𝒜] [Category* ℬ]
    [Category* 𝒞] [Abelian 𝒜] [Abelian ℬ] [Abelian 𝒞] [HasExt.{u} 𝒜] [HasExt.{v} ℬ] [HasExt.{w} 𝒞]
    (F : 𝒜 ⥤ ℬ) (G : ℬ ⥤ 𝒞) [F.Additive] [G.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {A B : 𝒜} {C₁ C₂ : ℬ} {D₁ : 𝒞} (u : D₁ ⟶ G.obj C₁) (v : C₁ ⟶ F.obj A) (w : F.obj B ⟶ C₂)
    (n : ℕ) (ξ : Abelian.Ext A B n) : (Abelian.Ext.mk₀ u).comp
      ((((Abelian.Ext.mk₀ v).comp (ξ.mapExactFunctor F) (zero_add n)).comp
        (Abelian.Ext.mk₀ w) (add_zero n)).mapExactFunctor G) (zero_add n) =
      ((Abelian.Ext.mk₀ (u ≫ G.map v)).comp (ξ.mapExactFunctor (F ⋙ G)) (zero_add n)).comp
        (Abelian.Ext.mk₀ (G.map w)) (add_zero n) := by
  rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_comp,
    Abelian.Ext.mapExactFunctor_mk₀, Abelian.Ext.mapExactFunctor_mk₀,
    ← Abelian.Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (zero_add n),
    ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n),
    Abelian.Ext.mk₀_comp_mk₀, ← Abelian.Ext.comp_mapExactFunctor]

private lemma ext_pre_mapExactFunctor_eq {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ]
    [Abelian 𝒜] [Abelian ℬ] [HasExt.{0} 𝒜] [HasExt.{0} ℬ]
    (P : 𝒜 ⥤ ℬ) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    {A B₁ B₂ C : 𝒜} {D : ℬ} (u₁ : D ⟶ P.obj B₁) (u₂ : D ⟶ P.obj B₂)
    (v₁ : B₁ ⟶ A) (v₂ : B₂ ⟶ A) (h : u₁ ≫ P.map v₁ = u₂ ≫ P.map v₂) (n : ℕ)
    (x : Abelian.Ext A C n) : (Abelian.Ext.mk₀ u₁).comp (((Abelian.Ext.mk₀ v₁).comp x
      (zero_add n)).mapExactFunctor P) (zero_add n) = (Abelian.Ext.mk₀ u₂).comp
      (((Abelian.Ext.mk₀ v₂).comp x (zero_add n)).mapExactFunctor P) (zero_add n) := by
  rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_comp,
    Abelian.Ext.mapExactFunctor_mk₀, Abelian.Ext.mapExactFunctor_mk₀,
    ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n),
    ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n),
    Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_comp_mk₀, h]

section RelativeEtaleComparison

/-- Étale morphism `mk j ⟶ mk (𝟙 X)` in `X.Etale` attached to an étale morphism `j : U ⟶ X`. -/
@[expose] def etaleHomOfMono {U X : Scheme.{0}} (j : U ⟶ X) [Etale j] :
    Scheme.Etale.mk j ⟶ Scheme.Etale.mk (𝟙 X) :=
  MorphismProperty.Over.homMk j (Category.comp_id j)

@[simp] lemma etaleHomOfMono_left {U X : Scheme.{0}} (j : U ⟶ X) [Etale j] :
    (etaleHomOfMono j).left = j := rfl

instance instMonoEtaleHomOfMono {U X : Scheme.{0}} (j : U ⟶ X) [Etale j] [Mono j] :
    Mono (etaleHomOfMono j) := ⟨fun _ _ h ↦ MorphismProperty.Over.Hom.ext <| (cancel_mono j).mp <|
  congrArg (fun (q : _ ⟶ Scheme.Etale.mk (𝟙 X)) ↦ q.left) h⟩


/-- Diagonal morphism `mk (𝟙 U) ⟶ j^* (mk j)` in `U.Etale`. -/
@[expose] def diagPullbackHom {U X : Scheme.{0}} (j : U ⟶ X) [Etale j] :
    Scheme.Etale.mk (𝟙 U) ⟶ j.smallEtaleBaseChange.obj (Scheme.Etale.mk j) :=
  (Scheme.Etale.forgetFullyFaithful U).preimage <| CategoryTheory.Over.homMk
    (pullback.lift (𝟙 U) (𝟙 U) rfl ≫ (Comma.leftIso
      (j.smallEtaleBaseChangeCompForgetIso.app (Scheme.Etale.mk j))).inv) <|
    (Category.assoc _ _ _).trans <| (congrArg (pullback.lift (𝟙 U) (𝟙 U) rfl ≫ ·)
      (CategoryTheory.Over.w (j.smallEtaleBaseChangeCompForgetIso.inv.app
        (Scheme.Etale.mk j)))).trans (pullback.lift_snd _ _ _)

/-- Comparison morphism `ℤ_U ⟶ j^* (ℤ[mk j])` on `U.smallEtaleTopology`. -/
@[expose] def smallEtalePullbackFreeYonedaComp {U X : Scheme.{0}} (j : U ⟶ X) [Etale j] :
    smallEtaleConstSheaf U (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶
      (j.smallEtaleBaseChange.sheafPullback AddCommGrpCat.{0} X.smallEtaleTopology
        U.smallEtaleTopology).obj
        ((TauCeti.CategoryTheory.freeYonedaSheafFunctor X.smallEtaleTopology).obj
          (Scheme.Etale.mk j)) :=
  (Scheme.Etale.mkIdTerminal U).freeYonedaSheafIsoConstant.inv ≫
    (TauCeti.CategoryTheory.freeYonedaSheafFunctor U.smallEtaleTopology).map (diagPullbackHom j) ≫
    (j.smallEtaleBaseChange.freeYonedaSheafToSheafPullback
      X.smallEtaleTopology U.smallEtaleTopology).app (Scheme.Etale.mk j)

/-- Pullback homomorphism `H^n(mk j, Λ_X) →+ H^n_ét(U, Λ_U)` along an étale morphism `j : U ⟶ X`. -/
@[expose] def smallEtalePullbackH' {U X : Scheme.{0}} (j : U ⟶ X) [Etale j] (Λ : AddCommGrpCat.{0})
    (n : ℕ) : (smallEtaleConstSheaf X Λ).H' n (Scheme.Etale.mk j) →+
      (smallEtaleConstSheaf U Λ).H n :=
  (Sheaf.H.map (j.smallEtaleBaseChange.sheafPullbackConstantSheafIso AddCommGrpCat.{0}
      X.smallEtaleTopology U.smallEtaleTopology Λ).hom n).comp
    (((Abelian.Ext.mk₀ (smallEtalePullbackFreeYonedaComp j)).precomp _ (zero_add n)).comp
      ((j.smallEtalePullback AddCommGrpCat.{0}).mapExtAddHom _ (smallEtaleConstSheaf X Λ) n))

private lemma smallEtalePullback_zero_slice_cancel {U X : Scheme.{0}} (j : U ⟶ X) [Etale j]
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{0}) :
    let tU : U.Etale := Scheme.Etale.mk (𝟙 U)
    let wIso : Scheme.Etale.mk (𝟙 U ≫ j) ≅ Scheme.Etale.mk j :=
      MorphismProperty.Over.isoMk (Iso.refl U) (Category.id_comp j)
    let hEqT := smallEtaleSliceRestrict_obj_obj X (Scheme.Etale.mk j) G (op tU)
    (((smallEtaleSliceRestrictAdj j).unit.app G).hom.app (op (Scheme.Etale.mk j)) ≫
      ((smallEtaleSliceRestrict X (Scheme.Etale.mk j) AddCommGrpCat.{0}).obj G).obj.map
        (diagPullbackHom j).op ≫ (eqToHom hEqT : _ ⟶ G.obj.obj (op (Scheme.Etale.mk (𝟙 U ≫ j)))) ≫
        G.obj.map wIso.inv.op) =
      𝟙 (G.obj.obj (op (Scheme.Etale.mk j))) := by
  intro tU wIso hEqT
  let cJ : Scheme.Etale.mk ((j.smallEtaleBaseChange.obj (Scheme.Etale.mk j)).hom ≫ j) ⟶
      Scheme.Etale.mk j := (etaleForgetBaseChangeAdj j).counit.app (Scheme.Etale.mk j)
  let dL : Scheme.Etale.mk (𝟙 U ≫ j) ⟶
      Scheme.Etale.mk ((j.smallEtaleBaseChange.obj (Scheme.Etale.mk j)).hom ≫ j) :=
    ((X.etaleLocalizationFunctor (Scheme.Etale.mk j)).map (diagPullbackHom j)).left
  let hEqJ := smallEtaleSliceRestrict_obj_obj X (Scheme.Etale.mk j) G
    (op (j.smallEtaleBaseChange.obj (Scheme.Etale.mk j)))
  let f₁ : G.obj.obj (op (Scheme.Etale.mk j)) ⟶ _ :=
    ((smallEtaleSliceRestrictAdj j).unit.app G).hom.app (op (Scheme.Etale.mk j))
  let f₂ := ((smallEtaleSliceRestrict X (Scheme.Etale.mk j) AddCommGrpCat.{0}).obj G).obj.map
    (diagPullbackHom j).op
  let f₃ : _ ⟶ G.obj.obj (op (Scheme.Etale.mk (𝟙 U ≫ j))) := eqToHom hEqT
  let f₄ := G.obj.map wIso.inv.op
  have hmap : f₂ = eqToHom hEqJ ≫ G.obj.map dL.op ≫ eqToHom hEqT.symm :=
    smallEtaleSliceRestrict_obj_map X (Scheme.Etale.mk j) G (diagPullbackHom j).op
  have hdiag : (wIso.inv ≫ dL) ≫ cJ = 𝟙 (Scheme.Etale.mk j) :=
    (Category.assoc _ _ _).trans <| MorphismProperty.Over.Hom.ext <| (Category.id_comp _).trans <|
      (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _)).trans
        (pullback.lift_fst _ _ _)
  have hunitApp : f₁ = G.obj.map cJ.op ≫ eqToHom hEqJ.symm := rfl
  have hEq1 : eqToHom hEqJ.symm ≫ eqToHom hEqJ = 𝟙 _ :=
    (eqToHom_trans _ _).trans (eqToHom_refl _ rfl)
  have hEq2 : eqToHom hEqT.symm ≫ eqToHom hEqT = 𝟙 _ :=
    (eqToHom_trans _ _).trans (eqToHom_refl _ rfl)
  have hstep1 : f₁ ≫ f₂ ≫ f₃ ≫ f₄ =
      (G.obj.map cJ.op ≫ eqToHom hEqJ.symm) ≫
        (eqToHom hEqJ ≫ G.obj.map dL.op ≫ eqToHom hEqT.symm) ≫ f₃ ≫ f₄ :=
    (congrArg (· ≫ f₂ ≫ f₃ ≫ f₄) hunitApp).trans (congrArg (fun m ↦ _ ≫ m ≫ f₃ ≫ f₄) hmap)
  have hstep2 : (G.obj.map cJ.op ≫ eqToHom hEqJ.symm) ≫
        (eqToHom hEqJ ≫ G.obj.map dL.op ≫ eqToHom hEqT.symm) ≫ f₃ ≫ f₄ =
      G.obj.map cJ.op ≫ G.obj.map dL.op ≫ G.obj.map wIso.inv.op :=
    (Category.assoc _ _ _).trans <| congrArg (G.obj.map cJ.op ≫ ·) <|
      (congrArg (eqToHom hEqJ.symm ≫ ·) (Category.assoc _ _ _)).trans <|
      ((Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _) hEq1).trans (Category.id_comp _)).trans <|
      (Category.assoc _ _ _).trans <| congrArg (G.obj.map dL.op ≫ ·) <|
        (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hEq2).trans (Category.id_comp _)
  have hstep3 : G.obj.map cJ.op ≫ G.obj.map dL.op ≫ G.obj.map wIso.inv.op = 𝟙 _ :=
    (congrArg (G.obj.map cJ.op ≫ ·)
      ((G.obj.map_comp _ _).symm.trans (congrArg G.obj.map op_comp.symm))).trans <|
      (G.obj.map_comp _ _).symm.trans <|
      (congrArg G.obj.map (op_comp.symm.trans (congrArg Opposite.op hdiag))).trans (G.obj.map_id _)
  exact hstep1.trans (hstep2.trans hstep3)

private lemma smallEtalePullback_ext_bijective_zero {U X : Scheme.{0}} (j : U ⟶ X) [Etale j]
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{0}) :
    Function.Bijective (fun x : Abelian.Ext
        ((TauCeti.CategoryTheory.freeYonedaSheafFunctor X.smallEtaleTopology).obj
          (Scheme.Etale.mk j)) G 0 ↦
      (Abelian.Ext.mk₀ (smallEtalePullbackFreeYonedaComp j)).comp
        (x.mapExactFunctor (j.smallEtaleBaseChange.sheafPullback AddCommGrpCat.{0}
          X.smallEtaleTopology U.smallEtaleTopology)) (zero_add 0)) := by
  let P := j.smallEtaleBaseChange.sheafPullback AddCommGrpCat.{0} X.smallEtaleTopology
    U.smallEtaleTopology
  let Zj := (TauCeti.CategoryTheory.freeYonedaSheafFunctor X.smallEtaleTopology).obj
    (Scheme.Etale.mk j)
  let φ0 : Abelian.Ext Zj G 0 →+ (P.obj G).H 0 :=
    ((Abelian.Ext.mk₀ (smallEtalePullbackFreeYonedaComp j)).precomp (P.obj G) (zero_add 0)).comp
      (P.mapExtAddHom Zj G 0)
  let tU : U.Etale := Scheme.Etale.mk (𝟙 U); let e := (smallEtalePullbackIsoSliceRestrict j).app G
  let eH0 := Sheaf.H.equiv₀ (P.obj G) (Scheme.Etale.mkIdTerminal U)
  let eG0 := TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv G (Scheme.Etale.mk j)
  let wIso : Scheme.Etale.mk (𝟙 U ≫ j) ≅ Scheme.Etale.mk j :=
    MorphismProperty.Over.isoMk (Iso.refl U) (Category.id_comp j)
  let hEqT := smallEtaleSliceRestrict_obj_obj X (Scheme.Etale.mk j) G (op tU)
  let eS : (P.obj G).obj.obj (op tU) ≃+ G.obj.obj (op (Scheme.Etale.mk j)) :=
    ((asIso (e.hom.hom.app (op tU))).addCommGroupIsoToAddEquiv).trans <|
      ((eqToIso hEqT).trans (G.obj.mapIso wIso.op).symm).addCommGroupIsoToAddEquiv
  have hcomp : ∀ x : Abelian.Ext Zj G 0, eS (eH0 (φ0 x)) = eG0 x := fun x ↦ by
    let adj := j.smallEtaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{0}
      X.smallEtaleTopology U.smallEtaleTopology
    let g : Zj ⟶ G := Abelian.Ext.addEquiv₀ x
    have hφ : Abelian.Ext.addEquiv₀ (φ0 x) = smallEtalePullbackFreeYonedaComp j ≫ P.map g := by
      change Abelian.Ext.addEquiv₀ ((Abelian.Ext.mk₀ (smallEtalePullbackFreeYonedaComp j)).comp
        (x.mapExactFunctor P) (zero_add 0)) = _
      have hx : x = Abelian.Ext.mk₀ g := (Abelian.Ext.mk₀_addEquiv₀_apply x).symm
      conv_lhs => rw [hx, Abelian.Ext.mapExactFunctor_mk₀, Abelian.Ext.mk₀_comp_mk₀]
      have hmk : Abelian.Ext.mk₀ (smallEtalePullbackFreeYonedaComp j ≫ P.map g) =
          Abelian.Ext.addEquiv₀.symm (smallEtalePullbackFreeYonedaComp j ≫ P.map g) := by
        conv_lhs => rw [← Abelian.Ext.addEquiv₀.apply_symm_apply
          (smallEtalePullbackFreeYonedaComp j ≫ P.map g)]
        exact Abelian.Ext.mk₀_addEquiv₀_apply _
      rw [hmk, Abelian.Ext.addEquiv₀.apply_symm_apply]
    have hsec : eH0 (φ0 x) = (P.obj G).obj.map (diagPullbackHom j).op
        ((adj.unit.app G).hom.app (op (Scheme.Etale.mk j)) (eG0 x)) := by
      have hinv := (Scheme.Etale.mkIdTerminal U).freeYonedaSheafSectionsEquiv_inv_comp (P.obj G)
        ((TauCeti.CategoryTheory.freeYonedaSheafFunctor U.smallEtaleTopology).map
          (diagPullbackHom j) ≫ (j.smallEtaleBaseChange.freeYonedaSheafToSheafPullback
            X.smallEtaleTopology U.smallEtaleTopology).app (Scheme.Etale.mk j) ≫ P.map g)
      change AddCommGrpCat.uliftZMultiplesAddEquiv _ ((constantSheafAdj U.smallEtaleTopology
        AddCommGrpCat.{0} (Scheme.Etale.mkIdTerminal U)).homEquiv _ _
        (Abelian.Ext.addEquiv₀ (φ0 x))) = _
      rw [hφ, smallEtalePullbackFreeYonedaComp, Category.assoc, Category.assoc, hinv,
        TauCeti.CategoryTheory.freeYonedaSheafSectionsEquiv_naturality_left,
        TauCeti.CategoryTheory.freeYonedaSheafSectionsEquiv_naturality_right,
        Functor.freeYonedaSheafSectionsEquiv_freeYonedaSheafToSheafPullback_app,
        ← Functor.sheafAdjunctionContinuous_unit_app_hom_app_freeYonedaSheafSectionsEquiv]
      exact congrArg _ (congrArg _
        (TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv_apply G (Scheme.Etale.mk j) x).symm)
    rw [hsec]
    have hunit : adj.unit.app G ≫ (j.smallEtalePushforward AddCommGrpCat.{0}).map e.hom =
        (smallEtaleSliceRestrictAdj j).unit.app G :=
      Adjunction.unit_leftAdjointUniq_hom_app adj (smallEtaleSliceRestrictAdj j) G
    have hnat := ConcreteCategory.congr_hom (e.hom.hom.naturality (diagPullbackHom j).op)
      ((adj.unit.app G).hom.app (op (Scheme.Etale.mk j)) (eG0 x))
    have hu := ConcreteCategory.congr_hom (congrArg (fun α ↦ α.hom.app (op (Scheme.Etale.mk j)))
      hunit) (eG0 x)
    have h0' : (e.hom.hom.app (op tU)) ((P.obj G).obj.map (diagPullbackHom j).op
          ((adj.unit.app G).hom.app (op (Scheme.Etale.mk j)) (eG0 x))) =
        ((smallEtaleSliceRestrict X (Scheme.Etale.mk j) AddCommGrpCat.{0}).obj G).obj.map
          (diagPullbackHom j).op (((smallEtaleSliceRestrictAdj j).unit.app G).hom.app
            (op (Scheme.Etale.mk j)) (eG0 x)) :=
      ((ConcreteCategory.comp_apply ..).symm.trans hnat).trans <|
        (ConcreteCategory.comp_apply ..).trans <|
          congrArg (((smallEtaleSliceRestrict X (Scheme.Etale.mk j)
            AddCommGrpCat.{0}).obj G).obj.map (diagPullbackHom j).op)
            ((ConcreteCategory.comp_apply ..).symm.trans hu)
    change (G.obj.map wIso.inv.op) ((eqToHom hEqT) ((e.hom.hom.app (op tU)) _)) = eG0 x
    rw [h0']
    let f₁ : G.obj.obj (op (Scheme.Etale.mk j)) ⟶ _ :=
      ((smallEtaleSliceRestrictAdj j).unit.app G).hom.app (op (Scheme.Etale.mk j))
    let f₂ := ((smallEtaleSliceRestrict X (Scheme.Etale.mk j) AddCommGrpCat.{0}).obj G).obj.map
      (diagPullbackHom j).op
    let f₃ : _ ⟶ G.obj.obj (op (Scheme.Etale.mk (𝟙 U ≫ j))) := eqToHom hEqT
    let f₄ := G.obj.map wIso.inv.op
    exact (ConcreteCategory.comp_apply f₃ f₄ _).symm.trans <|
      (ConcreteCategory.comp_apply f₂ (f₃ ≫ f₄) _).symm.trans <|
      (ConcreteCategory.comp_apply f₁ (f₂ ≫ f₃ ≫ f₄) _).symm.trans <|
      (ConcreteCategory.congr_hom (smallEtalePullback_zero_slice_cancel j G) (eG0 x)).trans
        (ConcreteCategory.id_apply _)
  have hbij : Function.Bijective (eS ∘ eH0 ∘ φ0) := by
    rw [show (eS ∘ eH0 ∘ φ0) = eG0 from funext hcomp]; exact eG0.bijective
  exact ((eS.bijective.comp eH0.bijective).of_comp_iff' _).mp hbij

private lemma smallEtalePullback_ext_bijective {U X : Scheme.{0}} (j : U ⟶ X) [Etale j]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{0}) (n : ℕ) :
    Function.Bijective (fun x : Abelian.Ext
        ((TauCeti.CategoryTheory.freeYonedaSheafFunctor X.smallEtaleTopology).obj
          (Scheme.Etale.mk j)) F n ↦
      (Abelian.Ext.mk₀ (smallEtalePullbackFreeYonedaComp j)).comp
        (x.mapExactFunctor (j.smallEtalePullback AddCommGrpCat.{0})) (zero_add n)) := by
  let P := j.smallEtaleBaseChange.sheafPullback AddCommGrpCat.{0} X.smallEtaleTopology
    U.smallEtaleTopology
  change Function.Bijective (fun x : Abelian.Ext _ F n ↦
    (Abelian.Ext.mk₀ (smallEtalePullbackFreeYonedaComp j)).comp (x.mapExactFunctor P) (zero_add n))
  let Zj := (TauCeti.CategoryTheory.freeYonedaSheafFunctor X.smallEtaleTopology).obj
    (Scheme.Etale.mk j)
  let φ (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{0}) (k : ℕ) :
      Abelian.Ext Zj G k →+ (P.obj G).H k :=
    ((Abelian.Ext.mk₀ (smallEtalePullbackFreeYonedaComp j)).precomp (P.obj G) (zero_add k)).comp
      (P.mapExtAddHom Zj G k)
  have h0 : ∀ G : Sheaf X.smallEtaleTopology AddCommGrpCat.{0}, Function.Bijective (φ G 0) :=
    fun G ↦ smallEtalePullback_ext_bijective_zero j G
  induction n generalizing F with
  | zero => exact h0 F
  | succ k ih =>
    let S := TauCeti.injectiveCokernelSequence F
    have hS := TauCeti.injectiveCokernelSequence_shortExact F
    have hPS : (S.map P).ShortExact := hS.map_of_exact P
    have _ : Injective (S.map P).X₂ := smallEtalePullback_preservesInjective j S.X₂
    have hδ : ∀ (m : ℕ) (x : Abelian.Ext Zj S.X₃ m),
        φ F (m + 1) (x.comp hS.extClass rfl) = (φ S.X₃ m x).comp hPS.extClass rfl := fun m x ↦ by
      change (Abelian.Ext.mk₀ (smallEtalePullbackFreeYonedaComp j)).comp
          ((x.comp hS.extClass rfl).mapExactFunctor P) (zero_add (m + 1)) =
        ((Abelian.Ext.mk₀ (smallEtalePullbackFreeYonedaComp j)).comp
          (x.mapExactFunctor P) (zero_add m)).comp hPS.extClass rfl
      rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_extClass,
        Abelian.Ext.comp_assoc _ _ _ (zero_add m) rfl (zero_add (m + 1))]
    have hSub (m : ℕ) : Subsingleton ((S.map P).X₂.H (m + 1)) :=
      ⟨fun a b ↦ (Abelian.Ext.eq_zero_of_injective a).trans
        (Abelian.Ext.eq_zero_of_injective b).symm⟩
    cases k with
    | zero =>
      have hcomm1 : (Sheaf.H.map (P.map S.g) 0).comp (φ S.X₂ 0) =
          (φ S.X₃ 0).comp ((Abelian.Ext.mk₀ S.g).postcomp Zj (add_zero 0)) := by
        ext x; change (((Abelian.Ext.mk₀ _).comp (x.mapExactFunctor P) (zero_add 0)).comp
            (Abelian.Ext.mk₀ (P.map S.g)) (add_zero 0)) =
          (Abelian.Ext.mk₀ _).comp ((x.comp (Abelian.Ext.mk₀ S.g) (add_zero 0)).mapExactFunctor P)
            (zero_add 0)
        rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
          Abelian.Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add 0)]
      have hcomm2 : (Sheaf.H.δ hPS 0 1 rfl).comp (φ S.X₃ 0) =
          (φ F 1).comp (hS.extClass.postcomp Zj rfl) := AddMonoidHom.ext fun x ↦ (hδ 0 x).symm
      have hBot1 := Sheaf.H.exact_map_δ hPS 0 1 rfl
      have hSurjTop : Function.Surjective (hS.extClass.postcomp Zj (rfl : 0 + 1 = 1)) := fun y ↦
        Abelian.Ext.covariant_sequence_exact₁ Zj hS y (Abelian.Ext.eq_zero_of_injective _)
          (rfl : 0 + 1 = 1)
      have hSurjBot : Function.Surjective (Sheaf.H.δ hPS 0 1 rfl) :=
        Sheaf.H.δ_surjective hPS 0 1 rfl (hSub 0)
      refine ⟨(injective_iff_map_eq_zero (φ F 1)).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
      · obtain ⟨z, rfl⟩ := hSurjTop x
        obtain ⟨w, hw⟩ := (hBot1 _).mp ((DFunLike.congr_fun hcomm2 z).trans hx)
        obtain ⟨w', rfl⟩ := (h0 S.X₂).2 w
        have hz : ((Abelian.Ext.mk₀ S.g).postcomp Zj (add_zero 0)) w' = z :=
          (h0 S.X₃).1 ((DFunLike.congr_fun hcomm1 w').symm.trans hw)
        rw [← hz]; change (w'.comp (Abelian.Ext.mk₀ S.g) (add_zero 0)).comp hS.extClass rfl = 0
        rw [Abelian.Ext.comp_assoc_of_second_deg_zero _ _ _ rfl, hS.comp_extClass,
          Abelian.Ext.comp_zero]
      · obtain ⟨z, rfl⟩ := hSurjBot y; obtain ⟨z', rfl⟩ := (h0 S.X₃).2 z
        exact ⟨hS.extClass.postcomp Zj rfl z', (DFunLike.congr_fun hcomm2 z').symm⟩
    | succ m =>
      have hTop : Function.Bijective (hS.extClass.postcomp Zj (rfl : m + 1 + 1 = m + 2)) :=
        ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ by
            obtain ⟨y, rfl⟩ := Abelian.Ext.covariant_sequence_exact₃ Zj hS x rfl hx
            rw [Abelian.Ext.eq_zero_of_injective y, Abelian.Ext.zero_comp],
          fun y ↦ Abelian.Ext.covariant_sequence_exact₁ Zj hS y
            (Abelian.Ext.eq_zero_of_injective _) rfl⟩
      have hBot := Sheaf.H.δ_bijective hPS (m + 1) (m + 2) rfl (hSub m) (hSub (m + 1))
      have hsq : φ F (m + 2) ∘ hS.extClass.postcomp Zj rfl =
          Sheaf.H.δ hPS (m + 1) (m + 2) rfl ∘ φ S.X₃ (m + 1) := funext (hδ (m + 1))
      exact (Function.Bijective.of_comp_iff (φ F (m + 2)) hTop).mp (hsq ▸ hBot.comp (ih S.X₃))

private lemma smallEtalePullbackH'_bijective {U X : Scheme.{0}} (j : U ⟶ X) [Etale j]
    (Λ : AddCommGrpCat.{0}) (n : ℕ) :
    Function.Bijective (smallEtalePullbackH' j Λ n) :=
  ((sheafHAddEquivOfIso (j.smallEtaleBaseChange.sheafPullbackConstantSheafIso AddCommGrpCat.{0}
    X.smallEtaleTopology U.smallEtaleTopology Λ) n).bijective).comp
    (smallEtalePullback_ext_bijective j (smallEtaleConstSheaf X Λ) n)


private lemma smallEtaleBaseChange_square_comm {U' X' U X : Scheme.{0}} {j' : U' ⟶ X'}
    {j : U ⟶ X} {f : X' ⟶ X} {fU : U' ⟶ U} [Etale j'] [Etale j] (hsq : j' ≫ f = fU ≫ j) :
    let aU : Scheme.Etale.mk j' ⟶ f.smallEtaleBaseChange.obj (Scheme.Etale.mk j) :=
      (Scheme.Etale.forgetFullyFaithful X').preimage <|
        CategoryTheory.Over.homMk (pullback.lift fU j' hsq.symm ≫
          (Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app (Scheme.Etale.mk j))).inv) <|
          (Category.assoc _ _ _).trans <|
            (congrArg (pullback.lift fU j' hsq.symm ≫ ·)
              (CategoryTheory.Over.w (f.smallEtaleBaseChangeCompForgetIso.inv.app
                (Scheme.Etale.mk j)))).trans (pullback.lift_snd _ _ _)
    etaleHomOfMono j' ≫ smallEtaleBaseChangeTerminalMorph f =
      aU ≫ f.smallEtaleBaseChange.map (etaleHomOfMono j) := by
  intro aU; refine MorphismProperty.Over.Hom.ext ?_
  let eT := Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app (Scheme.Etale.mk (𝟙 X)))
  let eJ := Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app (Scheme.Etale.mk j))
  have hnat := smallEtaleBaseChange_leftIso_inv_nat f (etaleHomOfMono j)
  change j' ≫ (inv (pullback.snd (𝟙 X) f)) ≫ eT.inv =
    (pullback.lift fU j' hsq.symm ≫ eJ.inv) ≫ (f.smallEtaleBaseChange.map (etaleHomOfMono j)).left
  refine ((Category.assoc _ _ _).symm.trans ?_).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hnat.symm).trans (Category.assoc _ _ _).symm))
  refine congrArg (· ≫ eT.inv) (pullback.hom_ext ?_ ?_)
  · exact (Category.assoc _ _ _).trans <| (congrArg (j' ≫ ·) ((Category.comp_id _).symm.trans <|
      (congrArg (_ ≫ ·) pullback.condition).trans <| (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ f) (IsIso.inv_hom_id (pullback.snd (𝟙 X) f))).trans
        (Category.id_comp f))).trans <|
      hsq.trans <| (congrArg (· ≫ j) (pullback.lift_fst _ _ _).symm).trans <|
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _).symm)
  · exact (Category.assoc _ _ _).trans <|
      (congrArg (j' ≫ ·) (IsIso.inv_hom_id (pullback.snd (𝟙 X) f))).trans <|
      (Category.comp_id j').trans <| (pullback.lift_snd _ _ _).symm.trans <|
      (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _).symm).trans (Category.assoc _ _ _).symm


/-- Relative free-Yoneda pullback comparison morphism for a commuting square `j' ≫ f = fU ≫ j`. -/
@[expose] def smallEtaleRelativeComp {U' X' U X : Scheme.{0}} {j' : U' ⟶ X'} {j : U ⟶ X}
    {f : X' ⟶ X} {fU : U' ⟶ U} [Etale j'] [Etale j] (hsq : j' ≫ f = fU ≫ j) :
    TauCeti.CategoryTheory.relativeFreeYonedaSheaf X'.smallEtaleTopology (etaleHomOfMono j') ⟶
      (f.smallEtaleBaseChange.sheafPullback AddCommGrpCat.{0} X.smallEtaleTopology
        X'.smallEtaleTopology).obj
        (TauCeti.CategoryTheory.relativeFreeYonedaSheaf X.smallEtaleTopology (etaleHomOfMono j)) :=
  let P := f.smallEtaleBaseChange.sheafPullback AddCommGrpCat.{0} X.smallEtaleTopology
    X'.smallEtaleTopology
  cokernel.desc _ ((TauCeti.CategoryTheory.freeYonedaSheafFunctor X'.smallEtaleTopology).map
    (smallEtaleBaseChangeTerminalMorph f) ≫
    (f.smallEtaleBaseChange.freeYonedaSheafToSheafPullback
      X.smallEtaleTopology X'.smallEtaleTopology).app (Scheme.Etale.mk (𝟙 X)) ≫
    P.map (cokernel.π _)) (by
      rw [← Functor.map_comp_assoc, smallEtaleBaseChange_square_comm hsq, Functor.map_comp_assoc]
      have hnat := (f.smallEtaleBaseChange.freeYonedaSheafToSheafPullback
        X.smallEtaleTopology X'.smallEtaleTopology).naturality (etaleHomOfMono j)
      dsimp only [Functor.comp_map] at hnat
      rw [reassoc_of% hnat, ← P.map_comp, cokernel.condition, P.map_zero, Limits.comp_zero,
        Limits.comp_zero])

/-- Contravariant relative small étale cohomology pullback along a morphism of pairs
`(X', U') ⟶ (X, U)` with `j' ≫ f = fU ≫ j`. -/
@[expose] def smallEtaleRelativePullback {U' X' U X : Scheme.{0}} {j' : U' ⟶ X'} {j : U ⟶ X}
    {f : X' ⟶ X} {fU : U' ⟶ U} [Etale j'] [Etale j] (hsq : j' ≫ f = fU ≫ j)
    (Λ : AddCommGrpCat.{0}) (n : ℕ) :
    (smallEtaleConstSheaf X Λ).relativeH' (etaleHomOfMono j) n →+
      (smallEtaleConstSheaf X' Λ).relativeH' (etaleHomOfMono j') n :=
  let cF' : (f.smallEtalePullback AddCommGrpCat.{0}).obj (smallEtaleConstSheaf X Λ) ⟶
      smallEtaleConstSheaf X' Λ :=
    (f.smallEtaleBaseChange.sheafPullbackConstantSheafIso AddCommGrpCat.{0}
      X.smallEtaleTopology X'.smallEtaleTopology Λ).hom
  ((Abelian.Ext.mk₀ cF').postcomp _ (add_zero n)).comp
    (((Abelian.Ext.mk₀ (smallEtaleRelativeComp hsq)).precomp _ (zero_add n)).comp
      ((f.smallEtalePullback AddCommGrpCat.{0}).mapExtAddHom _ (smallEtaleConstSheaf X Λ) n))


/-- Base change preserves étale morphisms on `baseChangeSchemeMap j`. -/
instance instEtaleBaseChangeSchemeMap {R : CommRingCat.{0}} {Ω : Type} [CommRing Ω] [Algebra R Ω]
    {U Y : Over (Spec R)} (j : U ⟶ Y) [Etale j.left] :
    Etale (baseChangeSchemeMap (R := R) (Ω := Ω) j) := by
  let s := Spec.map (CommRingCat.ofHom (algebraMap R Ω))
  have h1 : IsPullback (baseChangeSchemeMap (R := R) (Ω := Ω) j ≫ pullback.snd Y.hom s)
      (pullback.fst U.hom s) s (j.left ≫ Y.hom) := by
    rw [baseChangeSchemeMap_snd j, Over.w j]; exact (IsPullback.of_hasPullback U.hom s).flip
  have hpb := IsPullback.of_right h1 (baseChangeSchemeMap_fst j)
    (IsPullback.of_hasPullback Y.hom s).flip
  exact (HasRingHomProperty.isStableUnderBaseChange (P := @Etale.{0})
    RingHom.Etale.isStableUnderBaseChange).of_isPullback hpb.flip ‹Etale j.left›

/-- Base change preserves monomorphisms on `baseChangeSchemeMap j`. -/
instance instMonoBaseChangeSchemeMap {R : CommRingCat.{0}} {Ω : Type} [CommRing Ω] [Algebra R Ω]
    {U Y : Over (Spec R)} (j : U ⟶ Y) [Mono j.left] :
    Mono (baseChangeSchemeMap (R := R) (Ω := Ω) j) := ⟨fun _ _ h ↦ pullback.hom_ext
  ((cancel_mono j.left).mp <| by simpa only [Category.assoc, baseChangeSchemeMap_fst] using
                                   congrArg (· ≫ pullback.fst Y.hom _) h)
  (by simpa only [Category.assoc, baseChangeSchemeMap_snd] using
        congrArg (· ≫ pullback.snd Y.hom _) h)⟩

/-- Commutation of `baseChangeSchemeMap j` with the Galois automorphisms on `U_Ω` and `Y_Ω`. -/
theorem baseChangeSchemeMap_galois_comm (R : CommRingCat.{0}) (Ω : Type) [CommRing Ω]
    [Algebra R Ω] (Γ : Type*) [Group Γ] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
    {U Y : Over (Spec R)} (j : U ⟶ Y) (g : Γ) :
    baseChangeSchemeMap (R := R) (Ω := Ω) j ≫ (baseChangeGaloisAut R Ω Γ Y g).hom =
      (baseChangeGaloisAut R Ω Γ U g).hom ≫ baseChangeSchemeMap (R := R) (Ω := Ω) j := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, baseChangeGaloisAut_hom_fst, baseChangeSchemeMap_fst, Category.assoc,
      baseChangeSchemeMap_fst, ← Category.assoc, baseChangeGaloisAut_hom_fst]
  · rw [Category.assoc, baseChangeGaloisAut_hom_snd, ← Category.assoc, baseChangeSchemeMap_snd,
      Category.assoc, baseChangeSchemeMap_snd, baseChangeGaloisAut_hom_snd]


end RelativeEtaleComparison

end PaperLib.AlgebraicGeometry.Cohomology.Etale
