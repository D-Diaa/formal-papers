/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.ProjCupAssoc
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.ProjLineSlice

import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.Basic

/-!
# Relative Cup Pullback and Closed-Support Units

Unconditional small-étale cohomology and closed-support unit lemmas under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
1. **Composition of relative $\mu_n$-pullbacks** (`RelativePullbackComp`): proves
   `relativeH'Pullback_comp_mu`, identifying $(f \circ g)^* = g^* \circ f^*$ on relative small-étale
   cohomology with $\mu_n$-coefficients.
2. **Open-immersion pullback and right relative cups** (`OpenImmersionRelCup`): constructs the
   transparent open-immersion comparison $j^*_{\mathrm{Ab}} \circ U_X \cong U_U \circ
   j^*_{\mathrm{Mod}}$ (`forgetModSheafPullbackIsoOpen`), proves its unit and twist-$1$
   compatibilities, compares relative free module sheaves under $j^*$, and proves open-immersion
   pullback compatibility of right relative cups (`relCup_pullback_compat`).
3. **Closed-support unit stalks, exactness, and retraction factorizations**
   (`ClosedSupportUnitAndRetract`): establishes stalk bijectivity of $\Lambda_X \to i_* \Lambda_Z$
   along a closed immersion $i : Z \hookrightarrow X$, flatness/exactness of `- ⊗ i_* Λ_Z`, the
   transparent identification $i_* \Lambda_Z \cong \Lambda_{X, U}$
   (`closedPushforwardUnitIsoTrans`), the unit-normalized projection formula
   (`pullbackTensorClosedPushforwardUnitIsoNorm`), and the retraction factorization
   $\Lambda_{W_V, U_V} \to i_* \Lambda_V$ (`closedRetract_relFreeMod_factor`).

## References
* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4*, Tome 2–3, LNM **270, 305**, 1972–1973.
* P. Deligne, *Cohomologie étale (SGA 4½)*, LNM **569**, Springer, 1977.
* J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980, Ch. III & Ch. VI §5.
-/

public noncomputable section
open CategoryTheory Abelian Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open HomogeneousLocalization TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme
open TauCeti.CategoryTheory PaperLib.AlgebraicGeometry.Cohomology.Etale
open PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
open scoped Polynomial TensorProduct PaperLib ZeroObject
universe u
namespace PaperLib

/-! ### 1. Composition of Relative $\mu_n$-Pullbacks -/
section RelativePullbackComp

private lemma smallEtaleBaseChangeProj_comp_hom_local {Z X : Scheme.{u}} (i : Z ⟶ X)
    (W : X.Etale) :
    smallEtaleBaseChangeProj i W ≫ W.hom = (i.smallEtaleBaseChange.obj W).hom ≫ i :=
  let e := Comma.leftIso (i.smallEtaleBaseChangeCompForgetIso.app W)
  (congrArg (· ≫ W.hom) (smallEtaleBaseChangeProj_eq i W)).trans <|
    (Category.assoc e.hom (pullback.fst W.hom i) W.hom).trans <|
    (congrArg (e.hom ≫ ·) (pullback.condition (f := W.hom) (g := i))).trans <|
      (Category.assoc e.hom (pullback.snd W.hom i) i).symm.trans <|
        congrArg (· ≫ i) (Over.w (i.smallEtaleBaseChangeCompForgetIso.hom.app W))
private def bcCompLocal {Z X Y : Scheme.{u}} (g : Z ⟶ X) (f : X ⟶ Y) :
    (g ≫ f).smallEtaleBaseChange ≅ f.smallEtaleBaseChange ⋙ g.smallEtaleBaseChange :=
  let sbcI {A B : Scheme.{u}} (h : A ⟶ B) := h.smallEtaleBaseChangeCompForgetIso
  NatIso.ofComponents (fun U ↦ (Scheme.Etale.forgetFullyFaithful Z).preimageIso
      ((sbcI (g ≫ f)).app U ≪≫ (Over.pullbackComp g f).app ((Scheme.Etale.forget Y).obj U) ≪≫
        (Over.pullback g).mapIso ((sbcI f).app U).symm ≪≫
        ((sbcI g).app (f.smallEtaleBaseChange.obj U)).symm))
    (fun h ↦ (Scheme.Etale.forgetFullyFaithful Z).map_injective <| by
      simp only [Functor.map_comp, Functor.FullyFaithful.preimageIso_hom,
        Functor.FullyFaithful.map_preimage, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
        Functor.comp_map, Category.assoc]
      have h1 := (sbcI (g ≫ f)).hom.naturality h
      have h2 := (Over.pullbackComp g f).hom.naturality ((Scheme.Etale.forget Y).map h)
      have h3 := congrArg (Over.pullback g).map ((sbcI f).inv.naturality h)
      have h4 := (sbcI g).inv.naturality (f.smallEtaleBaseChange.map h)
      simp only [Functor.comp_map, Functor.map_comp] at h1 h2 h3 h4
      change _ ≫ (sbcI (g ≫ f)).hom.app _ ≫ (Over.pullbackComp g f).hom.app _ ≫
          (Over.pullback g).map ((sbcI f).inv.app _) ≫ (sbcI g).inv.app _ = _
      rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4]; rfl)
private lemma bcCompLocal_hom_proj {Z X Y : Scheme.{u}} (g : Z ⟶ X) (f : X ⟶ Y) (U : Y.Etale) :
    ((bcCompLocal g f).hom.app U).left ≫
        smallEtaleBaseChangeProj g (f.smallEtaleBaseChange.obj U) ≫
        smallEtaleBaseChangeProj f U =
      smallEtaleBaseChangeProj (g ≫ f) U := by
  let A := (Scheme.Etale.forget Y).obj U
  let eF := Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U)
  let eG := Comma.leftIso (g.smallEtaleBaseChangeCompForgetIso.app (f.smallEtaleBaseChange.obj U))
  let eGF := Comma.leftIso ((g ≫ f).smallEtaleBaseChangeCompForgetIso.app U)
  have hcomp : ((Over.pullbackComp g f).hom.app A).left ≫ pullback.fst (pullback.snd U.hom f) g ≫
      pullback.fst U.hom f = pullback.fst U.hom (g ≫ f) :=
    (congrArg CommaMorphism.left <| conjugateEquiv_counit (Over.mapPullbackAdj (g ≫ f))
      ((Over.mapPullbackAdj g).comp (Over.mapPullbackAdj f)) (Over.mapComp g f).inv A).trans
      (Category.id_comp _)
  have hnat : ((Over.pullback g).map (f.smallEtaleBaseChangeCompForgetIso.app U).inv).left ≫
      pullback.fst _ g ≫ smallEtaleBaseChangeProj f U =
      pullback.fst (pullback.snd U.hom f) g ≫ pullback.fst U.hom f :=
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ smallEtaleBaseChangeProj f U) (pullback.lift_fst _ _ _)).trans <|
      (Category.assoc _ _ _).trans <| congrArg (pullback.fst _ g ≫ ·) <|
        (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ pullback.fst U.hom f) eF.inv_hom_id).trans (Category.id_comp _)
  have hf : ((bcCompLocal g f).hom.app U).left ≫ eG.hom = eGF.hom ≫
      ((Over.pullbackComp g f).hom.app A).left ≫
      ((Over.pullback g).map (f.smallEtaleBaseChangeCompForgetIso.app U).inv).left :=
    let h0 : ((bcCompLocal g f).hom.app U).left = eGF.hom ≫
        ((Over.pullbackComp g f).hom.app A).left ≫
        ((Over.pullback g).map (f.smallEtaleBaseChangeCompForgetIso.app U).inv).left ≫ eG.inv :=
      congrArg CommaMorphism.left <| (Scheme.Etale.forgetFullyFaithful Z).map_preimage _
    (congrArg (· ≫ eG.hom) h0).trans <| (Category.assoc _ _ _).trans <| congrArg (eGF.hom ≫ ·) <|
      (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <| (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) eG.inv_hom_id).trans (Category.comp_id _)
  exact (Category.assoc _ _ _).symm.trans <| (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ pullback.fst _ g ≫ smallEtaleBaseChangeProj f U) hf).trans <|
    (Category.assoc _ _ _).trans <| congrArg (eGF.hom ≫ ·) <| (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) hnat).trans hcomp
private def pfCompAbLocal {Z X Y : Scheme.{u}} (g : Z ⟶ X) (f : X ⟶ Y) :
    g.smallEtalePushforward AddCommGrpCat.{u} ⋙ f.smallEtalePushforward AddCommGrpCat.{u} ≅
      (g ≫ f).smallEtalePushforward AddCommGrpCat.{u} :=
  NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _ <|
      NatIso.ofComponents (fun U ↦ F.obj.mapIso ((bcCompLocal g f).app U.unop).op)
        (fun {_ _} h ↦ ((F.obj.map_comp _ _).symm.trans (congrArg (fun k ↦ F.obj.map k.op)
            ((bcCompLocal g f).hom.naturality h.unop).symm)).trans (F.obj.map_comp _ _)))
    (fun {_ _} α ↦ Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦
      (α.hom.naturality ((bcCompLocal g f).hom.app U.unop).op).symm)
private def pbCompAbLocal {Z X Y : Scheme.{u}} (g : Z ⟶ X) (f : X ⟶ Y) :
    f.smallEtalePullback AddCommGrpCat.{u} ⋙ g.smallEtalePullback AddCommGrpCat.{u} ≅
      (g ≫ f).smallEtalePullback AddCommGrpCat.{u} :=
  (((f.smallEtaleAdjunction AddCommGrpCat.{u}).comp
    (g.smallEtaleAdjunction AddCommGrpCat.{u})).ofNatIsoRight
      (pfCompAbLocal g f)).leftAdjointUniq ((g ≫ f).smallEtaleAdjunction AddCommGrpCat.{u})
private lemma smallEtaleMuPullbackHom_comp {Z X Y : Scheme.{u}} (g : Z ⟶ X) (f : X ⟶ Y) (n : ℕ) :
    (pbCompAbLocal g f).inv.app (Y.smallEtaleMu n) ≫
        (g.smallEtalePullback AddCommGrpCat.{u}).map (smallEtaleMuPullbackHom f n) ≫
        smallEtaleMuPullbackHom g n =
      smallEtaleMuPullbackHom (g ≫ f) n := by
  let Ab := AddCommGrpCat.{u}; let ePF := pfCompAbLocal g f; let ePB := pbCompAbLocal g f
  let adjF := f.smallEtaleAdjunction Ab; let adjG := g.smallEtaleAdjunction Ab
  let adjGF := (g ≫ f).smallEtaleAdjunction Ab
  let pfF := f.smallEtalePushforward Ab; let pfG := g.smallEtalePushforward Ab
  let pbF := f.smallEtalePullback Ab; let pbG := g.smallEtalePullback Ab
  apply (adjGF.homEquiv (Y.smallEtaleMu n) (Z.smallEtaleMu n)).injective
  rw [show adjGF.homEquiv _ _ (smallEtaleMuPullbackHom (g ≫ f) n) =
      smallEtaleMuPushforwardHom (g ≫ f) n from Equiv.apply_symm_apply _ _]
  have hinv : adjGF.homEquiv (Y.smallEtaleMu n) ((pbF ⋙ pbG).obj (Y.smallEtaleMu n))
      (ePB.inv.app (Y.smallEtaleMu n)) = adjF.unit.app (Y.smallEtaleMu n) ≫
      pfF.map (adjG.unit.app (pbF.obj (Y.smallEtaleMu n))) ≫
        ePF.hom.app (pbG.obj (pbF.obj (Y.smallEtaleMu n))) := by
    dsimp only [ePB, pbCompAbLocal]
    rw [Adjunction.leftAdjointUniq_inv_app, Adjunction.homEquiv_leftAdjointUniq_hom_app]
    apply Sheaf.hom_ext; apply NatTrans.ext; funext V; rfl
  rw [adjGF.homEquiv_naturality_right, hinv]
  have hnatE := ePF.hom.naturality (pbG.map (smallEtaleMuPullbackHom f n) ≫
    smallEtaleMuPullbackHom g n)
  have hnatG := adjG.unit.naturality (smallEtaleMuPullbackHom f n)
  dsimp only [Functor.id_map, Functor.comp_map] at hnatE hnatG
  rw [Category.assoc, Category.assoc, ← hnatE, ← Category.assoc (pfF.map _), ← pfF.map_comp,
    pfG.map_comp, ← Category.assoc (adjG.unit.app _), ← hnatG, Category.assoc,
    show adjG.unit.app (X.smallEtaleMu n) ≫ pfG.map (smallEtaleMuPullbackHom g n) =
      smallEtaleMuPushforwardHom g n from
        (adjG.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _),
    pfF.map_comp, Category.assoc, ← Category.assoc (adjF.unit.app (Y.smallEtaleMu n)),
    show adjF.unit.app (Y.smallEtaleMu n) ≫ pfF.map (smallEtaleMuPullbackHom f n) =
      smallEtaleMuPushforwardHom f n from
        (adjF.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)]
  ext U z; apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
  change (((bcCompLocal g f).hom.app U.unop).left.appTop)
      ((smallEtaleBaseChangeProj g (f.smallEtaleBaseChange.obj U.unop)).appTop
        ((smallEtaleBaseChangeProj f U.unop).appTop z.toMul.1.1)) =
    (smallEtaleBaseChangeProj (g ≫ f) U.unop).appTop z.toMul.1.1
  let p1 := smallEtaleBaseChangeProj f U.unop
  let p2 := smallEtaleBaseChangeProj g (f.smallEtaleBaseChange.obj U.unop)
  let p3 := ((bcCompLocal g f).hom.app U.unop).left; let a := z.toMul.1.1
  exact (congrArg p3.appTop ((ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop p2 p1) a).trans
      (ConcreteCategory.comp_apply p1.appTop p2.appTop a)).symm).trans <|
    (ConcreteCategory.comp_apply (p2 ≫ p1).appTop p3.appTop a).symm.trans <|
    (ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop p3 (p2 ≫ p1)) a).symm.trans <|
    ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop (bcCompLocal_hom_proj g f U.unop)) a
private lemma freeYonedaSheafToSheafPullback_comp_local {Z X Y : Scheme.{u}} (g : Z ⟶ X)
    (f : X ⟶ Y) (W : Y.Etale) :
    (freeYonedaSheafFunctor Z.smallEtaleTopology).map ((bcCompLocal g f).hom.app W) ≫
      (smallEtaleFreeYonedaToPullback g).app (f.smallEtaleBaseChange.obj W) ≫
      (g.smallEtalePullback AddCommGrpCat.{u}).map ((smallEtaleFreeYonedaToPullback f).app W) ≫
      (pbCompAbLocal g f).hom.app ((freeYonedaSheafFunctor Y.smallEtaleTopology).obj W) =
      (smallEtaleFreeYonedaToPullback (g ≫ f)).app W := by
  let Ab := AddCommGrpCat.{u}
  let sX := X.smallEtaleTopology; let sY := Y.smallEtaleTopology; let sZ := Z.smallEtaleTopology
  let fW := f.smallEtaleBaseChange.obj W; let gfW := g.smallEtaleBaseChange.obj fW
  have _ : (g.smallEtaleBaseChange.sheafPushforwardContinuous Ab sX sZ).IsRightAdjoint :=
    g.instIsRightAdjointSmallEtalePushforward Ab
  have _ : (f.smallEtaleBaseChange.sheafPushforwardContinuous Ab sY sX).IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward Ab
  have _ : ((g ≫ f).smallEtaleBaseChange.sheafPushforwardContinuous Ab sY sZ).IsRightAdjoint :=
    (g ≫ f).instIsRightAdjointSmallEtalePushforward Ab
  have hsec (A B : Scheme.{u}) (h : A ⟶ B) (U : B.Etale) :
      freeYonedaSheafSectionsEquiv A.smallEtaleTopology (h.smallEtaleBaseChange.obj U)
          ((h.smallEtalePullback Ab).obj ((freeYonedaSheafFunctor B.smallEtaleTopology).obj U))
          ((smallEtaleFreeYonedaToPullback h).app U) =
        ((h.smallEtaleAdjunction Ab).unit.app
            ((freeYonedaSheafFunctor B.smallEtaleTopology).obj U)).hom.app (op U)
          (freeYonedaSheafSectionsEquiv B.smallEtaleTopology U _ (𝟙 _)) := by
    have _ : (h.smallEtaleBaseChange.sheafPushforwardContinuous Ab B.smallEtaleTopology
        A.smallEtaleTopology).IsRightAdjoint := h.instIsRightAdjointSmallEtalePushforward Ab
    rw [h.smallEtaleAdjunction_def Ab]
    exact Functor.freeYonedaSheafSectionsEquiv_freeYonedaSheafToSheafPullback_app
      B.smallEtaleTopology A.smallEtaleTopology h.smallEtaleBaseChange U
  let eBC := bcCompLocal g f; let ePF := pfCompAbLocal g f; let ePB := pbCompAbLocal g f
  let adjF := f.smallEtaleAdjunction Ab; let adjG := g.smallEtaleAdjunction Ab
  let adjGF := (g ≫ f).smallEtaleAdjunction Ab
  let FW := (freeYonedaSheafFunctor sY).obj W
  let sW := freeYonedaSheafSectionsEquiv sY W FW (𝟙 FW)
  let sX_id := freeYonedaSheafSectionsEquiv sX fW ((freeYonedaSheafFunctor sX).obj fW) (𝟙 _)
  apply (freeYonedaSheafSectionsEquiv sZ ((g ≫ f).smallEtaleBaseChange.obj W) _).injective
  rw [freeYonedaSheafSectionsEquiv_naturality_left, freeYonedaSheafSectionsEquiv_naturality_right]
  dsimp only [Functor.comp_obj, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply]
  rw [hsec Z X g fW, hsec Z Y (g ≫ f) W]
  have hnatG := ConcreteCategory.congr_hom
    (congrArg (fun τ ↦ τ.hom.app (op fW))
      (adjG.unit.naturality ((smallEtaleFreeYonedaToPullback f).app W))) sX_id
  simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ConcreteCategory.comp_apply,
    Scheme.Hom.smallEtalePushforward_map_hom_app] at hnatG
  have hsecF : ((smallEtaleFreeYonedaToPullback f).app W).hom.app (op fW) sX_id =
      (adjF.unit.app FW).hom.app (op W) sW :=
    ((freeYonedaSheafSectionsEquiv_naturality_right sX (𝟙 _)
      ((smallEtaleFreeYonedaToPullback f).app W)).symm.trans
        (congrArg _ (Category.id_comp _))).trans (hsec X Y f W)
  have hmid : (((g.smallEtalePullback Ab).map ((smallEtaleFreeYonedaToPullback f).app W)).hom.app
        (op gfW) ≫ (ePB.hom.app FW).hom.app (op gfW))
        ((adjG.unit.app ((freeYonedaSheafFunctor sX).obj fW)).hom.app (op fW) sX_id) =
      ((adjF.comp adjG).unit.app FW ≫ ((g.smallEtalePushforward Ab ⋙
        f.smallEtalePushforward Ab).map (ePB.hom.app FW))).hom.app (op W) sW :=
    (ConcreteCategory.comp_apply _ _ _).trans <|
      congrArg ((ePB.hom.app FW).hom.app _) (hnatG.symm.trans
        (congrArg ((adjG.unit.app _).hom.app _) hsecF))
  have hsheaf : ((adjF.comp adjG).unit.app FW ≫ ((g.smallEtalePushforward Ab ⋙
        f.smallEtalePushforward Ab).map (ePB.hom.app FW))) ≫
        ePF.hom.app ((g ≫ f).smallEtalePullback Ab |>.obj FW) = adjGF.unit.app FW := by
    have htri := Adjunction.homEquiv_leftAdjointUniq_hom_app
      ((adjF.comp adjG).ofNatIsoRight ePF) adjGF FW
    rw [Adjunction.homEquiv_unit] at htri
    change ((adjF.comp adjG).unit.app FW ≫ ePF.hom.app _) ≫
        ((g ≫ f).smallEtalePushforward Ab).map (ePB.hom.app FW) = adjGF.unit.app FW at htri
    rw [Category.assoc, ePF.hom.naturality (ePB.hom.app FW), ← Category.assoc]; exact htri
  have happ := ConcreteCategory.congr_hom (congrArg (fun τ ↦ τ.hom.app (op W)) hsheaf) sW
  exact (congrArg (((g ≫ f).smallEtalePullback Ab |>.obj FW).obj.map (eBC.hom.app W).op)
    hmid).trans ((ConcreteCategory.comp_apply _ _ sW).symm.trans happ)
/-- Composition functoriality $g^* \circ f^* = (f \circ g)^*$ of `relativeH'Pullback` for
$\mu_n$-coefficients along scheme morphisms $g : Z \to X$ and $f : X \to Y$. -/
theorem relativeH'Pullback_comp_mu {Z X Y : Scheme.{u}} (g : Z ⟶ X) (f : X ⟶ Y) (n : ℕ)
    {U_Z V_Z : Z.Etale} {U_X V_X : X.Etale} {U_Y V_Y : Y.Etale}
    (i_Z : U_Z ⟶ V_Z) (i_X : U_X ⟶ V_X) (i_Y : U_Y ⟶ V_Y)
    (u_X : U_X ⟶ f.smallEtaleBaseChange.obj U_Y) (v_X : V_X ⟶ f.smallEtaleBaseChange.obj V_Y)
    (w_X : i_X ≫ v_X = u_X ≫ f.smallEtaleBaseChange.map i_Y)
    (u_Z : U_Z ⟶ g.smallEtaleBaseChange.obj U_X) (v_Z : V_Z ⟶ g.smallEtaleBaseChange.obj V_X)
    (w_Z : i_Z ≫ v_Z = u_Z ≫ g.smallEtaleBaseChange.map i_X)
    (u_GF : U_Z ⟶ (g ≫ f).smallEtaleBaseChange.obj U_Y)
    (v_GF : V_Z ⟶ (g ≫ f).smallEtaleBaseChange.obj V_Y)
    (w_GF : i_Z ≫ v_GF = u_GF ≫ (g ≫ f).smallEtaleBaseChange.map i_Y)
    (hv : v_GF.left ≫ smallEtaleBaseChangeProj (g ≫ f) V_Y =
      v_Z.left ≫ smallEtaleBaseChangeProj g V_X ≫ v_X.left ≫ smallEtaleBaseChangeProj f V_Y)
    (q : ℕ) (x : (Y.smallEtaleMu n).relativeH' i_Y q) :
    relativeH'Pullback g i_Z i_X u_Z v_Z w_Z (smallEtaleMuPullbackHom g n) q
        (relativeH'Pullback f i_X i_Y u_X v_X w_X (smallEtaleMuPullbackHom f n) q x) =
      relativeH'Pullback (g ≫ f) i_Z i_Y u_GF v_GF w_GF
        (smallEtaleMuPullbackHom (g ≫ f) n) q x := by
  let Ab := AddCommGrpCat.{u}
  let pbF := f.smallEtalePullback Ab; let pbG := g.smallEtalePullback Ab
  let pbGF := (g ≫ f).smallEtalePullback Ab
  let ePB := pbCompAbLocal g f; let eBC := bcCompLocal g f
  have hv_bc : v_Z ≫ g.smallEtaleBaseChange.map v_X = v_GF ≫ eBC.hom.app V_Y := by
    let eG := Comma.leftIso (g.smallEtaleBaseChangeCompForgetIso.app
      (f.smallEtaleBaseChange.obj V_Y))
    let eF := Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app V_Y)
    apply MorphismProperty.Over.Hom.ext; apply (cancel_mono eG.hom).mp
    refine pullback.hom_ext ?_ ?_
    · apply (cancel_mono eF.hom).mp; refine pullback.hom_ext ?_ ?_
      · have hnorm (γ : V_Z ⟶ g.smallEtaleBaseChange.obj (f.smallEtaleBaseChange.obj V_Y)) :
            (((γ.left ≫ eG.hom) ≫ pullback.fst (f.smallEtaleBaseChange.obj V_Y).hom g) ≫ eF.hom) ≫
              pullback.fst V_Y.hom f =
            γ.left ≫ smallEtaleBaseChangeProj g (f.smallEtaleBaseChange.obj V_Y) ≫
              smallEtaleBaseChangeProj f V_Y :=
          (Category.assoc _ eF.hom _).trans <| (congrArg (· ≫ smallEtaleBaseChangeProj f V_Y)
            (Category.assoc γ.left eG.hom _)).trans (Category.assoc γ.left _ _)
        have hL : (v_Z ≫ g.smallEtaleBaseChange.map v_X).left ≫
            smallEtaleBaseChangeProj g (f.smallEtaleBaseChange.obj V_Y) ≫
            smallEtaleBaseChangeProj f V_Y =
            v_Z.left ≫ smallEtaleBaseChangeProj g V_X ≫ v_X.left ≫
              smallEtaleBaseChangeProj f V_Y :=
          (Category.assoc v_Z.left (g.smallEtaleBaseChange.map v_X).left _).trans <|
            congrArg (v_Z.left ≫ ·) <| (Category.assoc _ _ _).symm.trans <|
              (congrArg (· ≫ smallEtaleBaseChangeProj f V_Y)
                (smallEtaleBaseChangeProj_naturality g v_X)).trans (Category.assoc _ v_X.left _)
        have hR : (v_GF ≫ eBC.hom.app V_Y).left ≫
            smallEtaleBaseChangeProj g (f.smallEtaleBaseChange.obj V_Y) ≫
            smallEtaleBaseChangeProj f V_Y = v_GF.left ≫ smallEtaleBaseChangeProj (g ≫ f) V_Y :=
          (Category.assoc v_GF.left (eBC.hom.app V_Y).left _).trans <|
            congrArg (v_GF.left ≫ ·) (bcCompLocal_hom_proj g f V_Y)
        exact (hnorm _).trans <| hL.trans <| hv.symm.trans <| hR.symm.trans (hnorm _).symm
      · have hsnd (γ : V_Z ⟶ g.smallEtaleBaseChange.obj (f.smallEtaleBaseChange.obj V_Y)) :
            (((γ.left ≫ eG.hom) ≫ pullback.fst (f.smallEtaleBaseChange.obj V_Y).hom g) ≫ eF.hom) ≫
              pullback.snd V_Y.hom f = V_Z.hom ≫ g :=
          (Category.assoc _ eF.hom _).trans <|
            (congrArg (_ ≫ ·) (Over.w (f.smallEtaleBaseChangeCompForgetIso.hom.app V_Y))).trans <|
            (congrArg (· ≫ (f.smallEtaleBaseChange.obj V_Y).hom)
              (Category.assoc γ.left eG.hom _)).trans <|
            (Category.assoc γ.left _ _).trans <|
            (congrArg (γ.left ≫ ·) (smallEtaleBaseChangeProj_comp_hom_local g _)).trans <|
            (Category.assoc γ.left _ g).symm.trans <|
              congrArg (· ≫ g) (MorphismProperty.Over.w γ)
        exact (hsnd _).trans (hsnd _).symm
    · have hw (γ : V_Z ⟶ g.smallEtaleBaseChange.obj (f.smallEtaleBaseChange.obj V_Y)) :
          (γ.left ≫ eG.hom) ≫ pullback.snd (f.smallEtaleBaseChange.obj V_Y).hom g = V_Z.hom :=
        (Category.assoc γ.left eG.hom _).trans <|
          (congrArg (γ.left ≫ ·) (Over.w (g.smallEtaleBaseChangeCompForgetIso.hom.app _))).trans
            (MorphismProperty.Over.w γ)
      exact (hw _).trans (hw _).symm
  have hrel : relativeFreeYonedaPullbackHom g i_Z i_X u_Z v_Z w_Z ≫
        pbG.map (relativeFreeYonedaPullbackHom f i_X i_Y u_X v_X w_X) ≫
        ePB.hom.app (relativeFreeYonedaSheaf Y.smallEtaleTopology i_Y) =
      relativeFreeYonedaPullbackHom (g ≫ f) i_Z i_Y u_GF v_GF w_GF := by
    apply (cancel_epi (cokernel.π ((freeYonedaSheafFunctor Z.smallEtaleTopology).map i_Z))).mp
    rw [cokernel_π_relativeFreeYonedaPullbackHom_assoc, cokernel_π_relativeFreeYonedaPullbackHom,
      ← pbG.map_comp_assoc, cokernel_π_relativeFreeYonedaPullbackHom, pbG.map_comp, pbG.map_comp]
    have hnatC := (smallEtaleFreeYonedaToPullback g).naturality v_X
    have hnatE := ePB.hom.naturality
      (cokernel.π ((freeYonedaSheafFunctor Y.smallEtaleTopology).map i_Y))
    dsimp only [Functor.comp_map] at hnatC hnatE; simp only [Category.assoc] at hnatE ⊢
    rw [hnatE, ← Category.assoc ((smallEtaleFreeYonedaToPullback g).app V_X), ← hnatC]
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, hv_bc, Functor.map_comp_assoc,
      reassoc_of% (freeYonedaSheafToSheafPullback_comp_local g f V_Y)]
  rw [relativeH'Pullback_apply, relativeH'Pullback_apply, relativeH'Pullback_apply]
  have hnatE := Ext.mapExactFunctor_comp_mk₀_natTransApp x ePB.hom
  rw [Ext.comp_mapExactFunctor] at hnatE
  have hmid : (x.mapExactFunctor pbF).mapExactFunctor pbG = (Ext.mk₀ (ePB.hom.app _)).comp
      ((x.mapExactFunctor pbGF).comp (Ext.mk₀ (ePB.inv.app (Y.smallEtaleMu n))) (add_zero q))
      (zero_add q) := by
    have hid : (ePB.hom.app (Y.smallEtaleMu n) ≫ ePB.inv.app (Y.smallEtaleMu n) :
        pbG.obj (pbF.obj (Y.smallEtaleMu n)) ⟶ _) = 𝟙 _ := Iso.hom_inv_id_app ePB _
    rw [← Ext.comp_mk₀_id ((x.mapExactFunctor pbF).mapExactFunctor pbG), ← hid,
      ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, hnatE,
      Ext.comp_assoc_of_third_deg_zero]
  let rG := relativeFreeYonedaPullbackHom g i_Z i_X u_Z v_Z w_Z
  let rF := relativeFreeYonedaPullbackHom f i_X i_Y u_X v_X w_X
  let φf := smallEtaleMuPullbackHom f n; let φg := smallEtaleMuPullbackHom g n
  rw [Ext.mapExactFunctor_comp (F := pbG), Ext.mapExactFunctor_comp (F := pbG),
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀,
    ← Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (pbG.map rF)),
    Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ (pbG.map φf)) (Ext.mk₀ φg), Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ rG),
    ← Ext.comp_assoc_of_second_deg_zero (Ext.mk₀ rG), Ext.mk₀_comp_mk₀, hmid,
    ← Ext.comp_assoc_of_second_deg_zero (Ext.mk₀ (rG ≫ pbG.map rF)), Ext.mk₀_comp_mk₀,
    Category.assoc, hrel, Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, smallEtaleMuPullbackHom_comp]

end RelativePullbackComp

/-! ### 2. Open-Immersion Pullback and Right Relative Cups -/
section OpenImmersionRelCup
private def etaleSheafRestrictAdjModLocal {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (A : Type (u + 1)) [Category.{u} A] :
    Scheme.Etale.sheafRestrict (Scheme.Etale.mk j) A ⊣ j.smallEtalePushforward A :=
  (Adjunction.whiskerLeft A (etaleSheafRestrictSiteAdj j).op).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf X.smallEtaleTopology A)
    (fullyFaithfulSheafToPresheaf U.smallEtaleTopology A)
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm)
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm)
/-- Transparent comparison $j^*_{\mathrm{Ab}} \circ U_X \cong U_U \circ j^*_{\mathrm{Mod}}$ for
an open immersion $j : U \hookrightarrow X$, uniquely characterized by its unit identity
`forgetModSheafPullbackIsoOpen_unit`. -/
def forgetModSheafPullbackIsoOpen {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (Λ : Type u) [CommRing Λ] :
    forgetModSheaf X Λ ⋙ j.smallEtalePullback AddCommGrpCat.{u} ≅
      j.smallEtalePullback (ModuleCat.{u} Λ) ⋙ forgetModSheaf U Λ :=
  let M := ModuleCat.{u} Λ; let Ab := AddCommGrpCat.{u}
  let eAb := (etaleSheafRestrictAdjModLocal j Ab).leftAdjointUniq (j.smallEtaleAdjunction Ab)
  let eMod := (etaleSheafRestrictAdjModLocal j M).leftAdjointUniq (j.smallEtaleAdjunction M)
  let eRes : forgetModSheaf X Λ ⋙ Scheme.Etale.sheafRestrict (Scheme.Etale.mk j) Ab ≅
      Scheme.Etale.sheafRestrict (Scheme.Etale.mk j) M ⋙ forgetModSheaf U Λ :=
    NatIso.ofComponents (fun _ ↦ ObjectProperty.isoMk _ (Iso.refl _)) fun _ ↦
      Sheaf.hom_ext <| NatTrans.ext <| funext fun _ ↦
        (Category.comp_id _).trans (Category.id_comp _).symm
  Functor.isoWhiskerLeft (forgetModSheaf X Λ) eAb.symm ≪≫ eRes ≪≫
    Functor.isoWhiskerRight eMod (forgetModSheaf U Λ)
/-- Adjunction-unit characterization of `forgetModSheafPullbackIsoOpen` for an open immersion
$j : U \hookrightarrow X$. -/
theorem forgetModSheafPullbackIsoOpen_unit {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (Λ : Type u) [CommRing Λ]
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (j.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app ((forgetModSheaf X Λ).obj F) ≫
        (j.smallEtalePushforward AddCommGrpCat.{u}).map
          ((forgetModSheafPullbackIsoOpen j Λ).hom.app F) =
      (forgetModSheaf X Λ).map ((j.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app F) ≫
        (forgetModSheafPushforwardIso j Λ).hom.app ((j.smallEtalePullback (ModuleCat.{u} Λ)).obj F)
      := by
  let M := ModuleCat.{u} Λ; let Ab := AddCommGrpCat.{u}
  let adjS_Ab := etaleSheafRestrictAdjModLocal j Ab
  let adjS_M := etaleSheafRestrictAdjModLocal j M
  let adjAb := j.smallEtaleAdjunction Ab; let adjM := j.smallEtaleAdjunction M
  let eAb := adjS_Ab.leftAdjointUniq adjAb; let eMod := adjS_M.leftAdjointUniq adjM
  have h1 : adjAb.unit.app ((forgetModSheaf X Λ).obj F) ≫
        (j.smallEtalePushforward Ab).map (eAb.inv.app ((forgetModSheaf X Λ).obj F)) =
      adjS_Ab.unit.app ((forgetModSheaf X Λ).obj F) := by
    have h := Adjunction.homEquiv_leftAdjointUniq_hom_app adjAb adjS_Ab ((forgetModSheaf X Λ).obj F)
    rw [Adjunction.homEquiv_unit] at h; exact h
  have h2 : adjS_M.unit.app F ≫ (j.smallEtalePushforward M).map (eMod.hom.app F) =
      adjM.unit.app F := by
    have h := Adjunction.homEquiv_leftAdjointUniq_hom_app adjS_M adjM F
    exact (adjS_M.homEquiv_unit F _ _).symm.trans h
  have hS : adjS_Ab.unit.app ((forgetModSheaf X Λ).obj F) =
      (forgetModSheaf X Λ).map (adjS_M.unit.app F) ≫
        (forgetModSheafPushforwardIso j Λ).hom.app _ := by
    have hU (A : Type (u + 1)) [Category.{u} A] (G : Sheaf X.smallEtaleTopology A) (V : X.Etaleᵒᵖ) :
        ((etaleSheafRestrictAdjModLocal j A).unit.app G).hom.app V =
          G.obj.map ((etaleSheafRestrictSiteAdj j).counit.app V.unop).op := by
      let c1 : sheafToPresheaf X.smallEtaleTopology A ⋙ (Functor.whiskeringLeft _ _ _).obj
            ((Scheme.Etale.overEquivalence (Scheme.Etale.mk j)).inverse ⋙
              Over.forget (Scheme.Etale.mk j)).op ≅
          Scheme.Etale.sheafRestrict (Scheme.Etale.mk j) A ⋙
            sheafToPresheaf U.smallEtaleTopology A :=
        NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
          (Category.comp_id _).trans (Category.id_comp _).symm
      let c2 : sheafToPresheaf U.smallEtaleTopology A ⋙
            (Functor.whiskeringLeft _ _ _).obj j.smallEtaleBaseChange.op ≅
          j.smallEtalePushforward A ⋙ sheafToPresheaf X.smallEtaleTopology A :=
        NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
          (Category.comp_id _).trans (Category.id_comp _).symm
      have h := congrArg (fun τ : G.obj ⟶ _ ↦ τ.app V)
        (Adjunction.map_restrictFullyFaithful_unit_app
          (Adjunction.whiskerLeft A (etaleSheafRestrictSiteAdj j).op)
          (fullyFaithfulSheafToPresheaf X.smallEtaleTopology A)
          (fullyFaithfulSheafToPresheaf U.smallEtaleTopology A) c1 c2 G)
      exact h.trans <| (NatTrans.comp_app _ _ V).trans <|
        (congrArg (_ ≫ ·) ((NatTrans.comp_app _ _ V).trans (Category.comp_id (𝟙 _)))).trans <|
        (Category.comp_id _).trans
          (Adjunction.whiskerLeft_unit_app_app A (etaleSheafRestrictSiteAdj j).op G.obj V)
    ext V s
    change (adjS_Ab.unit.app ((forgetModSheaf X Λ).obj F)).hom.app V s =
      (adjS_M.unit.app F).hom.app V s
    rw [hU Ab ((forgetModSheaf X Λ).obj F) V, hU M F V]; rfl
  ext V s
  have h1s := ConcreteCategory.congr_hom (congrArg (fun τ ↦ τ.hom.app V) h1) s
  have hSs := ConcreteCategory.congr_hom (congrArg (fun τ ↦ τ.hom.app V) hS) s
  have h2s := ConcreteCategory.congr_hom (congrArg (fun τ : F ⟶ _ ↦ τ.hom.app V) h2)
    (s : F.obj.obj V)
  exact (congrArg (((forgetModSheaf U Λ).map (eMod.hom.app F)).hom.app
    (op (j.smallEtaleBaseChange.obj V.unop))) (h1s.trans hSs)).trans h2s
/-- Canonical comparison $\Lambda_{f^* V} \to f^* \Lambda_V$ of free small-étale module sheaves
along $f : X \to Y$. -/
@[expose] def freeModToPullback {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u) [CommRing Λ]
    (V : Y.Etale) :
    (freeModuleYonedaSheafFunctor X.smallEtaleTopology Λ).obj (f.smallEtaleBaseChange.obj V) ⟶
      (f.smallEtalePullback (ModuleCat.{u} Λ)).obj
        ((freeModuleYonedaSheafFunctor Y.smallEtaleTopology Λ).obj V) :=
  (freeModuleYonedaSheafSectionsEquiv X.smallEtaleTopology Λ (f.smallEtaleBaseChange.obj V) _).symm
    (((f.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app
        ((freeModuleYonedaSheafFunctor Y.smallEtaleTopology Λ).obj V)).hom.app (op V)
      (freeModuleYonedaSheafSectionsEquiv Y.smallEtaleTopology Λ V _ (𝟙 _)))
/-- Naturality of `freeModToPullback` in $V \in Y_{\mathrm{ét}}$. -/
theorem freeModToPullback_naturality {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u)
    [CommRing Λ] {V₁ V₂ : Y.Etale} (g : V₁ ⟶ V₂) :
    (freeModuleYonedaSheafFunctor X.smallEtaleTopology Λ).map (f.smallEtaleBaseChange.map g) ≫
        freeModToPullback f Λ V₂ =
      freeModToPullback f Λ V₁ ≫
        (f.smallEtalePullback (ModuleCat.{u} Λ)).map
          ((freeModuleYonedaSheafFunctor Y.smallEtaleTopology Λ).map g) := by
  let sX := X.smallEtaleTopology; let sY := Y.smallEtaleTopology
  let FY := freeModuleYonedaSheafFunctor sY Λ; let adj := f.smallEtaleAdjunction (ModuleCat.{u} Λ)
  apply (freeModuleYonedaSheafSectionsEquiv sX Λ (f.smallEtaleBaseChange.obj V₁) _).injective
  rw [freeModuleYonedaSheafSectionsEquiv_naturality_left,
    freeModuleYonedaSheafSectionsEquiv_naturality_right]
  have hL : freeModuleYonedaSheafSectionsEquiv sX Λ (f.smallEtaleBaseChange.obj V₂) _
        (freeModToPullback f Λ V₂) =
      ((adj.unit.app (FY.obj V₂)).hom.app (op V₂))
        (freeModuleYonedaSheafSectionsEquiv sY Λ V₂ _ (𝟙 _)) := LinearEquiv.apply_symm_apply _ _
  have hR : freeModuleYonedaSheafSectionsEquiv sX Λ (f.smallEtaleBaseChange.obj V₁) _
        (freeModToPullback f Λ V₁) =
      ((adj.unit.app (FY.obj V₁)).hom.app (op V₁))
        (freeModuleYonedaSheafSectionsEquiv sY Λ V₁ _ (𝟙 _)) := LinearEquiv.apply_symm_apply _ _
  rw [hL, hR]
  have h1 := ConcreteCategory.congr_hom ((adj.unit.app (FY.obj V₂)).hom.naturality g.op)
    (freeModuleYonedaSheafSectionsEquiv sY Λ V₂ _ (𝟙 _))
  have h2 := ConcreteCategory.congr_hom
    (congrArg (fun τ ↦ τ.hom.app (op V₁)) (adj.unit.naturality (FY.map g)))
    (freeModuleYonedaSheafSectionsEquiv sY Λ V₁ _ (𝟙 _))
  have hsec : (FY.obj V₂).obj.map g.op (freeModuleYonedaSheafSectionsEquiv sY Λ V₂ _ (𝟙 _)) =
      (FY.map g).hom.app (op V₁) (freeModuleYonedaSheafSectionsEquiv sY Λ V₁ _ (𝟙 _)) := by
    rw [← freeModuleYonedaSheafSectionsEquiv_naturality_left,
      ← freeModuleYonedaSheafSectionsEquiv_naturality_right, Category.comp_id, Category.id_comp]
  exact h1.symm.trans ((congrArg ((adj.unit.app (FY.obj V₂)).hom.app (op V₁)) hsec).trans h2)
/-- Induced comparison $\Lambda_{V_X, U_X} \to f^* \Lambda_{V_Y, U_Y}$ of relative free module
sheaves for a commuting square $(u, v)$ over $f : X \to Y$. -/
@[expose] def relFreeModPullbackHom {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u) [CommRing Λ]
    {U_X V_X : X.Etale} {U_Y V_Y : Y.Etale} (i_X : U_X ⟶ V_X) (i_Y : U_Y ⟶ V_Y)
    (u : U_X ⟶ f.smallEtaleBaseChange.obj U_Y) (v : V_X ⟶ f.smallEtaleBaseChange.obj V_Y)
    (w : i_X ≫ v = u ≫ f.smallEtaleBaseChange.map i_Y) :
    relativeFreeModuleYonedaSheaf X.smallEtaleTopology Λ i_X ⟶
      (f.smallEtalePullback (ModuleCat.{u} Λ)).obj
        (relativeFreeModuleYonedaSheaf Y.smallEtaleTopology Λ i_Y) :=
  cokernel.desc ((freeModuleYonedaSheafFunctor X.smallEtaleTopology Λ).map i_X)
    ((freeModuleYonedaSheafFunctor X.smallEtaleTopology Λ).map v ≫ freeModToPullback f Λ V_Y ≫
      (f.smallEtalePullback (ModuleCat.{u} Λ)).map
        (cokernel.π ((freeModuleYonedaSheafFunctor Y.smallEtaleTopology Λ).map i_Y))) <| by
    rw [← Functor.map_comp_assoc, w, Functor.map_comp_assoc,
      reassoc_of% (freeModToPullback_naturality f Λ i_Y), ← Functor.map_comp,
      cokernel.condition, Functor.map_zero, Limits.comp_zero, Limits.comp_zero]
/-- Cokernel-projection identity for `relFreeModPullbackHom`. -/
@[reassoc (attr := simp)] theorem cokernel_π_relFreeModPullbackHom {X Y : Scheme.{u}} (f : X ⟶ Y)
    (Λ : Type u) [CommRing Λ] {U_X V_X : X.Etale} {U_Y V_Y : Y.Etale}
    (i_X : U_X ⟶ V_X) (i_Y : U_Y ⟶ V_Y) (u : U_X ⟶ f.smallEtaleBaseChange.obj U_Y)
    (v : V_X ⟶ f.smallEtaleBaseChange.obj V_Y)
    (w : i_X ≫ v = u ≫ f.smallEtaleBaseChange.map i_Y) :
    cokernel.π ((freeModuleYonedaSheafFunctor X.smallEtaleTopology Λ).map i_X) ≫
        relFreeModPullbackHom f Λ i_X i_Y u v w =
      (freeModuleYonedaSheafFunctor X.smallEtaleTopology Λ).map v ≫ freeModToPullback f Λ V_Y ≫
        (f.smallEtalePullback (ModuleCat.{u} Λ)).map
          (cokernel.π ((freeModuleYonedaSheafFunctor Y.smallEtaleTopology Λ).map i_Y)) :=
  cokernel.π_desc _ _ _
/-- Compatibility of `relativeFreeYonedaPullbackHom` and `relFreeModPullbackHom` under forgetting
module structure along an open immersion $j : U \hookrightarrow X$. -/
theorem relFreeYoneda_compat_relFreeModPullback {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (Λ : Type u) [CommRing Λ]
    {U_U V_U : U.Etale} {U_X V_X : X.Etale} (i_U : U_U ⟶ V_U) (i_X : U_X ⟶ V_X)
    (u : U_U ⟶ j.smallEtaleBaseChange.obj U_X) (v : V_U ⟶ j.smallEtaleBaseChange.obj V_X)
    (w : i_U ≫ v = u ≫ j.smallEtaleBaseChange.map i_X) :
    relativeFreeYonedaPullbackHom j i_U i_X u v w ≫
        (j.smallEtalePullback AddCommGrpCat.{u}).map
          (relativeFreeYonedaToForgetRelativeFreeModule X Λ i_X) ≫
        (forgetModSheafPullbackIsoOpen j Λ).hom.app
          (relativeFreeModuleYonedaSheaf X.smallEtaleTopology Λ i_X) =
      relativeFreeYonedaToForgetRelativeFreeModule U Λ i_U ≫
        (forgetModSheaf U Λ).map (relFreeModPullbackHom j Λ i_U i_X u v w) := by
  let Ab := AddCommGrpCat.{u}; let M := ModuleCat.{u} Λ
  let pbAb := j.smallEtalePullback Ab; let pbM := j.smallEtalePullback M
  let eF := forgetModSheafPullbackIsoOpen j Λ
  let sU := U.smallEtaleTopology; let sX := X.smallEtaleTopology
  let jV := j.smallEtaleBaseChange.obj V_X
  have hV : (smallEtaleFreeYonedaToPullback j).app V_X ≫
        pbAb.map (freeYonedaToForgetFreeModule X Λ V_X) ≫
        eF.hom.app ((freeModuleYonedaSheafFunctor sX Λ).obj V_X) =
      freeYonedaToForgetFreeModule U Λ jV ≫ (forgetModSheaf U Λ).map (freeModToPullback j Λ V_X)
      := by
    let FV := (freeModuleYonedaSheafFunctor sX Λ).obj V_X
    let ZV := (freeYonedaSheafFunctor sX).obj V_X
    let zId := freeYonedaSheafSectionsEquiv sX V_X ZV (𝟙 ZV)
    let fId := freeModuleYonedaSheafSectionsEquiv sX Λ V_X FV (𝟙 FV)
    apply (freeYonedaSheafSectionsEquiv sU jV _).injective
    rw [freeYonedaSheafSectionsEquiv_naturality_right,
      freeYonedaSheafSectionsEquiv_naturality_right]
    have hsecL : freeYonedaSheafSectionsEquiv sU jV ((freeYonedaSheafFunctor sX ⋙ pbAb).obj V_X)
          ((smallEtaleFreeYonedaToPullback j).app V_X) =
        ((j.smallEtaleAdjunction Ab).unit.app ZV).hom.app (op V_X) zId := by
      have _ : (j.smallEtaleBaseChange.sheafPushforwardContinuous Ab sX sU).IsRightAdjoint :=
        j.instIsRightAdjointSmallEtalePushforward Ab
      rw [j.smallEtaleAdjunction_def Ab]
      exact Functor.freeYonedaSheafSectionsEquiv_freeYonedaSheafToSheafPullback_app sX sU
        j.smallEtaleBaseChange V_X
    rw [hsecL]
    have hnat1 := ConcreteCategory.congr_hom (congrArg (fun τ ↦ τ.hom.app (op V_X))
      ((j.smallEtaleAdjunction Ab).unit.naturality (freeYonedaToForgetFreeModule X Λ V_X))) zId
    have h1 : (freeYonedaToForgetFreeModule X Λ V_X).hom.app (op V_X) zId = fId := by
      rw [← freeYonedaSheafSectionsEquiv_naturality_right, Category.id_comp]
      exact AddEquiv.apply_symm_apply _ _
    have hu0 := congrArg (fun τ ↦ τ.hom.app (op V_X)) (forgetModSheafPullbackIsoOpen_unit j Λ FV)
    have hu := ConcreteCategory.congr_hom hu0 fId
    have hR1 : freeYonedaSheafSectionsEquiv sU jV _ (freeYonedaToForgetFreeModule U Λ jV) =
        freeModuleYonedaSheafSectionsEquiv sU Λ jV _ (𝟙 _) := AddEquiv.apply_symm_apply _ _
    rw [hR1]
    have hR2 : ((forgetModSheaf U Λ).map (freeModToPullback j Λ V_X)).hom.app (op jV)
          (freeModuleYonedaSheafSectionsEquiv sU Λ jV _ (𝟙 _)) =
        ((j.smallEtaleAdjunction M).unit.app FV).hom.app (op V_X) fId := by
      change (freeModToPullback j Λ V_X).hom.app (op jV) _ = _
      rw [← freeModuleYonedaSheafSectionsEquiv_naturality_right, Category.id_comp]
      exact LinearEquiv.apply_symm_apply _ _
    rw [hR2]
    have h1' : ((pbAb.map (freeYonedaToForgetFreeModule X Λ V_X)).hom.app (op jV))
          (((j.smallEtaleAdjunction Ab).unit.app ZV).hom.app (op V_X) zId) =
        ((j.smallEtaleAdjunction Ab).unit.app ((forgetModSheaf X Λ).obj FV)).hom.app (op V_X) fId
        := by
      have hnat1' : ((j.smallEtalePushforward Ab).map
            (pbAb.map (freeYonedaToForgetFreeModule X Λ V_X))).hom.app (op V_X)
            (((j.smallEtaleAdjunction Ab).unit.app ZV).hom.app (op V_X) zId) =
          ((j.smallEtaleAdjunction Ab).unit.app ((forgetModSheaf X Λ).obj FV)).hom.app (op V_X)
            ((freeYonedaToForgetFreeModule X Λ V_X).hom.app (op V_X) zId) :=
        (ConcreteCategory.comp_apply _ _ _).symm.trans <| hnat1.symm.trans <|
          ConcreteCategory.comp_apply _ _ _
      exact hnat1'.trans (congrArg _ h1)
    have hu' : ((j.smallEtalePushforward Ab).map (eF.hom.app FV)).hom.app (op V_X)
          (((j.smallEtaleAdjunction Ab).unit.app ((forgetModSheaf X Λ).obj FV)).hom.app (op V_X)
            fId) =
        ((forgetModSheafPushforwardIso j Λ).hom.app (pbM.obj FV)).hom.app (op V_X)
          (((forgetModSheaf X Λ).map ((j.smallEtaleAdjunction M).unit.app FV)).hom.app (op V_X) fId)
        := (ConcreteCategory.comp_apply _ _ _).symm.trans <| hu.trans <|
          ConcreteCategory.comp_apply _ _ _
    exact (congrArg ((eF.hom.app FV).hom.app (op jV)) h1').trans hu'
  apply (cancel_epi (cokernel.π ((freeYonedaSheafFunctor U.smallEtaleTopology).map i_U))).mp
  rw [cokernel_π_relativeFreeYonedaPullbackHom_assoc,
    cokernel_π_relativeFreeYonedaToForgetRelativeFreeModule_assoc, ← (forgetModSheaf U Λ).map_comp]
  dsimp only [relFreeModPullbackHom]; rw [cokernel.π_desc, (forgetModSheaf U Λ).map_comp,
    (forgetModSheaf U Λ).map_comp, ← freeYonedaToForgetFreeModule_naturality_assoc]
  have hnatE := eF.hom.naturality
    (cokernel.π ((freeModuleYonedaSheafFunctor X.smallEtaleTopology Λ).map i_X))
  dsimp only [Functor.comp_map] at hnatE
  rw [← pbAb.map_comp_assoc, cokernel_π_relativeFreeYonedaToForgetRelativeFreeModule,
    pbAb.map_comp, Category.assoc]
  change _ ≫ _ ≫ _ ≫ pbAb.map _ ≫ eF.hom.app (cokernel _) = _
  rw [hnatE]; congr 1
  rw [← Category.assoc (pbAb.map (freeYonedaToForgetFreeModule X Λ V_X))
    (eF.hom.app ((freeModuleYonedaSheafFunctor X.smallEtaleTopology Λ).obj V_X)),
    ← Category.assoc ((smallEtaleFreeYonedaToPullback j).app V_X), hV, Category.assoc]
private lemma relCup_pullback_compat_core {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [MonoidalCategory C] [MonoidalCategory D] [HasExt.{u} C] [HasExt.{u} D]
    (pb : C ⥤ D) [pb.Additive] [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
    {K_U MaU M1U MiU : D} {K_X MaX M1X MiX : C}
    [(tensorRight K_U).Additive] [PreservesFiniteLimits (tensorRight K_U)]
    [PreservesFiniteColimits (tensorRight K_U)]
    [(tensorRight K_X).Additive] [PreservesFiniteLimits (tensorRight K_X)]
    [PreservesFiniteColimits (tensorRight K_X)]
    [(tensorLeft MaX).Additive] [PreservesFiniteLimits (tensorLeft MaX)]
    [PreservesFiniteColimits (tensorLeft MaX)]
    [(tensorLeft MaU).Additive] [PreservesFiniteLimits (tensorLeft MaU)]
    [PreservesFiniteColimits (tensorLeft MaU)]
    (rK : K_U ⟶ pb.obj K_X) (ε : 𝟙_ D ⟶ pb.obj (𝟙_ C))
    (φa : pb.obj MaX ⟶ MaU) (φ1 : pb.obj M1X ⟶ M1U) (φi : pb.obj MiX ⟶ MiU)
    (mX : MaX ⊗ M1X ⟶ MiX) (mU : MaU ⊗ M1U ⟶ MiU)
    (σR : pb ⋙ tensorRight K_U ⟶ tensorRight K_X ⋙ pb)
    (σL : tensorLeft MaX ⋙ pb ⟶ pb ⋙ tensorLeft MaU)
    (hunit : rK ≫ pb.map (λ_ K_X).inv = (λ_ K_U).inv ≫ (ε ▷ K_U) ≫ σR.app (𝟙_ C))
    (hmid : σR.app MaX ≫ σL.app K_X = (φa ▷ K_U) ≫ (MaU ◁ rK))
    (hadd : pb.map mX ≫ φi = σL.app M1X ≫ (MaU ◁ φ1) ≫ mU)
    {r : ℕ} (gX : Ext.{u} (𝟙_ C) MaX r) (τ_X : Ext.{u} K_X M1X 2) :
    let gU : Ext.{u} (𝟙_ D) MaU r :=
      (Ext.mk₀ ε).comp ((gX.mapExactFunctor pb).comp (Ext.mk₀ φa) (add_zero r)) (zero_add r)
    let τ_U : Ext.{u} K_U M1U 2 :=
      (Ext.mk₀ rK).comp ((τ_X.mapExactFunctor pb).comp (Ext.mk₀ φ1) (add_zero 2)) (zero_add 2)
    let cupX : Ext.{u} K_X MiX (r + 2) :=
      ((Ext.mk₀ (λ_ K_X).inv).comp (gX.mapExactFunctor (tensorRight K_X)) (zero_add r)).comp
        ((τ_X.mapExactFunctor (tensorLeft MaX)).comp (Ext.mk₀ mX) (add_zero 2)) rfl
    (Ext.mk₀ rK).comp ((cupX.mapExactFunctor pb).comp (Ext.mk₀ φi) (add_zero (r + 2)))
        (zero_add (r + 2)) =
      ((Ext.mk₀ (λ_ K_U).inv).comp (gU.mapExactFunctor (tensorRight K_U)) (zero_add r)).comp
        ((τ_U.mapExactFunctor (tensorLeft MaU)).comp (Ext.mk₀ mU) (add_zero 2)) rfl := by
  intro gU τ_U cupX
  have hnatR := Ext.mapExactFunctor_comp_mk₀_natTransApp gX σR
  have hnatL := Ext.mapExactFunctor_comp_mk₀_natTransApp τ_X σL
  rw [Ext.comp_mapExactFunctor, Ext.comp_mapExactFunctor] at hnatR hnatL
  let L_pb := (gX.mapExactFunctor (tensorRight K_X)).mapExactFunctor pb
  let R_pb := (τ_X.mapExactFunctor (tensorLeft MaX)).mapExactFunctor pb
  let L_u := (gX.mapExactFunctor pb).mapExactFunctor (tensorRight K_U)
  let R_u := (τ_X.mapExactFunctor pb).mapExactFunctor (tensorLeft MaU)
  have hL : (Ext.mk₀ (rK ≫ pb.map (λ_ K_X).inv)).comp L_pb (zero_add r) =
      (((Ext.mk₀ (λ_ K_U).inv).comp ((Ext.mk₀ (ε ▷ K_U)).comp L_u (zero_add r)) (zero_add r)).comp
        (Ext.mk₀ (σR.app MaX)) (add_zero r)) := by
    rw [hunit, ← Ext.mk₀_comp_mk₀ (λ_ K_U).inv, ← Ext.mk₀_comp_mk₀ (ε ▷ K_U),
      Ext.comp_assoc_of_second_deg_zero (Ext.mk₀ (λ_ K_U).inv),
      Ext.comp_assoc_of_second_deg_zero (Ext.mk₀ (ε ▷ K_U))]
    change (Ext.mk₀ (λ_ K_U).inv).comp ((Ext.mk₀ (ε ▷ K_U)).comp
      ((Ext.mk₀ (σR.app (𝟙_ C))).comp L_pb (zero_add r)) (zero_add r)) (zero_add r) = _
    rw [← hnatR, ← Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (ε ▷ K_U)),
      ← Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (λ_ K_U).inv)]
  have hR : R_pb.comp (Ext.mk₀ (pb.map mX ≫ φi)) (add_zero 2) =
      (Ext.mk₀ (σL.app K_X)).comp ((R_u.comp (Ext.mk₀ (MaU ◁ φ1)) (add_zero 2)).comp
        (Ext.mk₀ mU) (add_zero 2)) (zero_add 2) := by
    rw [hadd, ← Ext.mk₀_comp_mk₀ (σL.app M1X),
      ← Ext.comp_assoc_of_third_deg_zero R_pb (Ext.mk₀ (σL.app M1X)),
      hnatL, Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (σL.app K_X)),
      ← Ext.mk₀_comp_mk₀ (MaU ◁ φ1), ← Ext.comp_assoc_of_third_deg_zero R_u (Ext.mk₀ (MaU ◁ φ1))]
  dsimp only [cupX, gU, τ_U]
  rw [Ext.mapExactFunctor_comp (F := pb), Ext.mapExactFunctor_comp (F := pb),
    Ext.mapExactFunctor_comp (F := pb), Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero _ _ (Ext.mk₀ φi),
    Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ (pb.map mX)) (Ext.mk₀ φi), Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc (Ext.mk₀ rK) _ _ (zero_add r) rfl (by omega),
    ← Ext.comp_assoc_of_second_deg_zero (Ext.mk₀ rK), Ext.mk₀_comp_mk₀,
    Ext.mapExactFunctor_comp (F := tensorRight K_U),
    Ext.mapExactFunctor_comp (F := tensorRight K_U), Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_comp (F := tensorLeft MaU),
    Ext.mapExactFunctor_comp (F := tensorLeft MaU), Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀]
  dsimp only [tensorRight, Functor.flip_obj_map, curriedTensor_map_app, curriedTensor_obj_map]
  rw [← Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (ε ▷ K_U)),
    ← Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (λ_ K_U).inv),
    Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (MaU ◁ rK)) _ (Ext.mk₀ mU), hL, hR,
    Ext.comp_assoc _ (Ext.mk₀ (σR.app MaX)) _ (add_zero r) (zero_add 2) rfl,
    ← Ext.comp_assoc_of_second_deg_zero (Ext.mk₀ (σR.app MaX)), Ext.mk₀_comp_mk₀, hmid,
    ← Ext.mk₀_comp_mk₀ (φa ▷ K_U), Ext.comp_assoc_of_second_deg_zero (Ext.mk₀ (φa ▷ K_U)),
    ← Ext.comp_assoc _ (Ext.mk₀ (φa ▷ K_U)) _ (add_zero r) (zero_add 2) rfl]
/-- Pullback compatibility of right relative cups along a morphism $j : U \to X$ with respect to a
comparison morphism $r_K : K_U \to j^* K_X$. -/
theorem relCup_pullback_compat {U X : Scheme.{u}} (j : U ⟶ X)
    (n : ℕ) [NeZero n] (hnX : IsUnit (n : Γ(X, ⊤))) (i : ℤ) (r : ℕ)
    {K_U : Sheaf U.smallEtaleTopology (ModuleCat.{u} (ZModLift.{u} n))}
    {K_X : Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZModLift.{u} n))}
    [(tensorRight K_U).Additive] [PreservesFiniteLimits (tensorRight K_U)]
    [PreservesFiniteColimits (tensorRight K_U)]
    [(tensorRight K_X).Additive] [PreservesFiniteLimits (tensorRight K_X)]
    [PreservesFiniteColimits (tensorRight K_X)]
    (rK : K_U ⟶ (j.smallEtalePullback (ModuleCat.{u} (ZModLift.{u} n))).obj K_X)
    (γ_X : (smallEtaleTateTwist X n (i - 1)).H r)
    (τ_X : Ext.{u} K_X (smallEtaleTateTwistMod X n 1) 2) :
    let Λ := ZModLift.{u} n; let M := ModuleCat.{u} Λ
    let pb := j.smallEtalePullback M; let hnU := isUnit_natCast_of_hom j hnX
    let MaX := smallEtaleTateTwistMod X n (i - 1); let MaU := smallEtaleTateTwistMod U n (i - 1)
    let M1X := smallEtaleTateTwistMod X n 1; let M1U := smallEtaleTateTwistMod U n 1
    let MiX := smallEtaleTateTwistMod X n i; let MiU := smallEtaleTateTwistMod U n i
    let _ := preservesFiniteLimits_tensorLeft_tateTwist X n hnX (i - 1)
    let _ := preservesFiniteColimits_tensorLeft_tateTwist X n hnX (i - 1)
    let _ : (tensorLeft MaX).Additive := preservesFiniteLimits_le_additiveFunctor _ _ _
      ((ObjectProperty.preservesFiniteLimits_iff _).mpr inferInstance)
    let _ := preservesFiniteLimits_tensorLeft_tateTwist U n hnU (i - 1)
    let _ := preservesFiniteColimits_tensorLeft_tateTwist U n hnU (i - 1)
    let _ : (tensorLeft MaU).Additive := preservesFiniteLimits_le_additiveFunctor _ _ _
      ((ObjectProperty.preservesFiniteLimits_iff _).mpr inferInstance)
    let mX : MaX ⊗ M1X ⟶ MiX :=
      (smallEtaleTateTwistModAddIso X n hnX (i - 1) 1).hom ≫ eqToHom (by congr 1; omega)
    let mU : MaU ⊗ M1U ⟶ MiU :=
      (smallEtaleTateTwistModAddIso U n hnU (i - 1) 1).hom ≫ eqToHom (by congr 1; omega)
    let gX := (forgetModuleExtAddEquiv X Λ MaX r).symm γ_X
    let gU := (forgetModuleExtAddEquiv U Λ MaU r).symm
      (smallEtaleTateTwistCohomologyPullback j n hnX (i - 1) r γ_X)
    let τ_U : Ext.{u} K_U M1U 2 :=
      (Ext.mk₀ rK).comp ((τ_X.mapExactFunctor pb).comp
        (Ext.mk₀ (smallEtaleTateTwistModPullbackIso j n hnX 1).hom) (add_zero 2)) (zero_add 2)
    let cupX : Ext.{u} K_X MiX (r + 2) :=
      ((Ext.mk₀ (λ_ K_X).inv).comp (gX.mapExactFunctor (tensorRight K_X)) (zero_add r)).comp
        ((τ_X.mapExactFunctor (tensorLeft MaX)).comp (Ext.mk₀ mX) (add_zero 2)) rfl
    (Ext.mk₀ rK).comp ((cupX.mapExactFunctor pb).comp
        (Ext.mk₀ (smallEtaleTateTwistModPullbackIso j n hnX i).hom) (add_zero (r + 2)))
        (zero_add (r + 2)) =
      ((Ext.mk₀ (λ_ K_U).inv).comp (gU.mapExactFunctor (tensorRight K_U)) (zero_add r)).comp
        ((τ_U.mapExactFunctor (tensorLeft MaU)).comp (Ext.mk₀ mU) (add_zero 2)) rfl := by
  intro Λ M pb hnU MaX MaU M1X M1U MiX MiU _ _ _ _ _ _ mX mU gX gU τ_U cupX
  let φa := (smallEtaleTateTwistModPullbackIso j n hnX (i - 1)).hom
  let φ1 := (smallEtaleTateTwistModPullbackIso j n hnX 1).hom
  let φi := (smallEtaleTateTwistModPullbackIso j n hnX i).hom
  let σR : pb ⋙ tensorRight K_U ⟶ tensorRight K_X ⋙ pb :=
    { app A := (pb.obj A ◁ rK) ≫ (Functor.Monoidal.μIso pb A K_X).hom
      naturality {A B} f := by
        dsimp only [Functor.comp_obj, Functor.comp_map, tensorRight, Functor.flip_obj_obj,
          Functor.flip_obj_map, curriedTensor_obj_obj, curriedTensor_map_app]
        rw [← MonoidalCategory.whisker_exchange_assoc, Category.assoc]
        congr 1; exact Functor.LaxMonoidal.μ_natural_left pb f K_X }
  let σL : tensorLeft MaX ⋙ pb ⟶ pb ⋙ tensorLeft MaU :=
    { app B := (Functor.Monoidal.μIso pb MaX B).inv ≫ (φa ▷ pb.obj B)
      naturality {B₁ B₂} f := by
        dsimp only [Functor.comp_obj, Functor.comp_map, curriedTensor_obj_obj,
          curriedTensor_obj_map]
        rw [Category.assoc, ← MonoidalCategory.whisker_exchange, ← Category.assoc, ← Category.assoc]
        congr 1; exact (Functor.OplaxMonoidal.δ_natural_right pb MaX f).symm }
  have hunit : rK ≫ pb.map (λ_ K_X).inv =
      (λ_ K_U).inv ≫ ((Functor.Monoidal.εIso pb).hom ▷ K_U) ≫ σR.app (𝟙_ _) := by
    dsimp only [σR]
    have hlu := Functor.OplaxMonoidal.oplax_left_unitality pb K_X
    have hlu' : (λ_ (pb.obj K_X)).inv ≫ ((Functor.Monoidal.εIso pb).hom ▷ pb.obj K_X) ≫
        (Functor.Monoidal.μIso pb (𝟙_ _) K_X).hom = pb.map (λ_ K_X).inv := by
      rw [hlu, Category.assoc, Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
        Functor.Monoidal.εIso_hom, Functor.Monoidal.η_ε, MonoidalCategory.id_whiskerRight,
        Category.id_comp, Functor.Monoidal.μIso_hom, Functor.Monoidal.δ_μ, Category.comp_id]
    rw [← hlu', ← Category.assoc rK, leftUnitor_inv_naturality, Category.assoc]
    congr 1
    exact MonoidalCategory.whisker_exchange_assoc (Functor.Monoidal.εIso pb).hom rK
      (Functor.Monoidal.μIso pb (𝟙_ _) K_X).hom
  have hmid : σR.app MaX ≫ σL.app K_X = (φa ▷ K_U) ≫ (MaU ◁ rK) := by
    dsimp only [σR, σL]
    rw [Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.whisker_exchange]
  have hadd : pb.map mX ≫ φi = σL.app M1X ≫ (MaU ◁ φ1) ≫ mU := by
    dsimp only [σL, mX, mU]; rw [Functor.map_comp, Category.assoc, Category.assoc]
    have heq_pb : ∀ {k₁ k₂ : ℤ} (hk : k₁ = k₂),
        pb.map (eqToHom (by rw [hk])) ≫ (smallEtaleTateTwistModPullbackIso j n hnX k₂).hom =
        (smallEtaleTateTwistModPullbackIso j n hnX k₁).hom ≫ eqToHom (by rw [hk]) := by
      rintro k₁ _ rfl; simp
    rw [heq_pb (show (i - 1) + 1 = i by omega),
      ← Category.assoc _ (smallEtaleTateTwistModPullbackIso j n hnX _).hom,
      ← cancel_epi (Functor.Monoidal.μIso pb MaX M1X).hom, Iso.hom_inv_id_assoc,
      ← Category.assoc _ (MaU ◁ φ1), ← MonoidalCategory.tensorHom_def,
      ← Category.assoc (Functor.Monoidal.μIso pb MaX M1X).hom]
    exact congrArg (· ≫ eqToHom (by congr 1; omega))
      (smallEtaleTateTwistModPullbackIso_add j n hnX (i - 1) 1)
  have hgU : gU = (Ext.mk₀ (Functor.Monoidal.εIso pb).hom).comp
      ((gX.mapExactFunctor pb).comp (Ext.mk₀ φa) (add_zero r)) (zero_add r) :=
    forgetModuleExtAddEquiv_smallEtaleTateTwistPullback j n hnX (i - 1) r γ_X
  rw [hgU]
  exact relCup_pullback_compat_core pb rK (Functor.Monoidal.εIso pb).hom φa φ1 φi mX mU σR σL
    hunit hmid hadd gX τ_X
/-- Adjunction identification of `smallEtaleTateTwistPushforwardHom` with
`forgetModSheafPullbackIsoOpen` for an open immersion $j : U \hookrightarrow X$. -/
theorem homEquiv_forgetModSheafPullbackIsoOpen_tateTwist {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (n : ℕ) [NeZero n] (hnX : IsUnit (n : Γ(X, ⊤))) (i : ℤ) :
    let Λ := ZModLift.{u} n
    (j.smallEtaleAdjunction AddCommGrpCat.{u}).homEquiv (smallEtaleTateTwist X n i)
        (smallEtaleTateTwist U n i)
        ((forgetModSheafPullbackIsoOpen j Λ).hom.app (smallEtaleTateTwistMod X n i) ≫
          (forgetModSheaf U Λ).map (smallEtaleTateTwistModPullbackIso j n hnX i).hom) =
      smallEtaleTateTwistPushforwardHom j n hnX i := by
  intro Λ; let M := ModuleCat.{u} Λ; let Ab := AddCommGrpCat.{u}
  let adjAb := j.smallEtaleAdjunction Ab; let adjM := j.smallEtaleAdjunction M
  let pfAb := j.smallEtalePushforward Ab; let pfM := j.smallEtalePushforward M
  let MiX := smallEtaleTateTwistMod X n i
  rw [adjAb.homEquiv_unit]
  change adjAb.unit.app ((forgetModSheaf X Λ).obj MiX) ≫
      pfAb.map ((forgetModSheafPullbackIsoOpen j Λ).hom.app MiX ≫
        (forgetModSheaf U Λ).map (smallEtaleTateTwistModPullbackIso j n hnX i).hom) = _
  rw [pfAb.map_comp, ← Category.assoc,
    forgetModSheafPullbackIsoOpen_unit j Λ MiX, Category.assoc]
  have hnat := (forgetModSheafPushforwardIso j Λ).hom.naturality
    (smallEtaleTateTwistModPullbackIso j n hnX i).hom
  dsimp only [Functor.comp_map] at hnat
  rw [← hnat, ← Category.assoc, ← (forgetModSheaf X Λ).map_comp]
  exact congrArg (fun m ↦ (forgetModSheaf X Λ).map m ≫
      (forgetModSheafPushforwardIso j Λ).hom.app (smallEtaleTateTwistMod U n i))
    (adjM.homEquiv_unit MiX (smallEtaleTateTwistMod U n i)
      (smallEtaleTateTwistModPullbackIso j n hnX i).hom).symm
/-- Along an open immersion $j : U \hookrightarrow X$, `smallEtaleTateTwistCohomologyPullback`
agrees with `j.smallEtaleCohomologyPullback` followed by `forgetModSheafPullbackIsoOpen` and
`smallEtaleTateTwistModPullbackIso`. -/
theorem smallEtaleTateTwistCohomologyPullback_open_eq {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (n : ℕ) [NeZero n] (hnX : IsUnit (n : Γ(X, ⊤))) (i : ℤ) (q : ℕ)
    (x : (smallEtaleTateTwist X n i).H q) :
    let Λ := ZModLift.{u} n
    smallEtaleTateTwistCohomologyPullback j n hnX i q x =
      Sheaf.H.map ((forgetModSheafPullbackIsoOpen j Λ).hom.app (smallEtaleTateTwistMod X n i) ≫
          (forgetModSheaf U Λ).map (smallEtaleTateTwistModPullbackIso j n hnX i).hom) q
        (j.smallEtaleCohomologyPullback (smallEtaleTateTwist X n i) q x) := by
  intro Λ
  change j.smallEtaleLerayEdge (smallEtaleTateTwist U n i) q
      (Sheaf.H.map (smallEtaleTateTwistPushforwardHom j n hnX i) q x) = _
  rw [Scheme.Hom.smallEtaleLerayEdge_apply, Scheme.Hom.smallEtaleCohomologyPullback_naturality,
    ← Sheaf.H.map_comp_apply]
  have hmorph : (j.smallEtalePullback AddCommGrpCat.{u}).map
        (smallEtaleTateTwistPushforwardHom j n hnX i) ≫
        (j.smallEtaleAdjunction AddCommGrpCat.{u}).counit.app (smallEtaleTateTwist U n i) =
      (forgetModSheafPullbackIsoOpen j Λ).hom.app (smallEtaleTateTwistMod X n i) ≫
        (forgetModSheaf U Λ).map (smallEtaleTateTwistModPullbackIso j n hnX i).hom := by
    apply ((j.smallEtaleAdjunction AddCommGrpCat.{u}).homEquiv (smallEtaleTateTwist X n i)
      (smallEtaleTateTwist U n i)).injective
    refine Eq.trans ?_ (homEquiv_forgetModSheafPullbackIsoOpen_tateTwist j n hnX i).symm
    exact ((j.smallEtaleAdjunction AddCommGrpCat.{u}).homEquiv_naturality_left _ _).trans <| by
      rw [Adjunction.homEquiv_unit, Adjunction.right_triangle_components, Category.comp_id]
  exact congrArg (fun φ ↦ Sheaf.H.map φ q _) hmorph
/-- Twist-$1$ compatibility of `forgetModSheafPullbackIsoOpen` with `smallEtaleTateTwistOneIso` and
`smallEtaleMuPullbackHom` along an open immersion $j : U \hookrightarrow X$. -/
theorem forgetModSheafPullbackIsoOpen_tateTwistOne {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (n : ℕ) [NeZero n] (hnX : IsUnit (n : Γ(X, ⊤))) :
    (forgetModSheafPullbackIsoOpen j (ZModLift.{u} n)).hom.app (smallEtaleTateTwistMod X n 1) ≫
        (forgetModSheaf U (ZModLift.{u} n)).map (smallEtaleTateTwistModPullbackIso j n hnX 1).hom ≫
        (smallEtaleTateTwistOneIso U n).hom =
      (j.smallEtalePullback AddCommGrpCat.{u}).map (smallEtaleTateTwistOneIso X n).hom ≫
        smallEtaleMuPullbackHom j n := by
  let Λ := ZModLift.{u} n; let M := ModuleCat.{u} Λ; let Ab := AddCommGrpCat.{u}
  let adjAb := j.smallEtaleAdjunction Ab; let adjM := j.smallEtaleAdjunction M
  let pbM := j.smallEtalePullback M; let pfM := j.smallEtalePushforward M
  let pfAb := j.smallEtalePushforward Ab
  have hL : adjAb.homEquiv (smallEtaleTateTwist X n 1) (U.smallEtaleMu n)
        ((forgetModSheafPullbackIsoOpen j Λ).hom.app (smallEtaleTateTwistMod X n 1) ≫
          (forgetModSheaf U Λ).map (smallEtaleTateTwistModPullbackIso j n hnX 1).hom ≫
          (smallEtaleTateTwistOneIso U n).hom) =
      smallEtaleTateTwistPushforwardHom j n hnX 1 ≫ pfAb.map (smallEtaleTateTwistOneIso U n).hom
      := by
    let φ1 : (j.smallEtalePullback Ab).obj (smallEtaleTateTwist X n 1) ⟶
        smallEtaleTateTwist U n 1 :=
      (forgetModSheafPullbackIsoOpen j Λ).hom.app (smallEtaleTateTwistMod X n 1) ≫
        (forgetModSheaf U Λ).map (smallEtaleTateTwistModPullbackIso j n hnX 1).hom
    change adjAb.homEquiv _ _ (φ1 ≫ (smallEtaleTateTwistOneIso U n).hom) = _
    rw [adjAb.homEquiv_naturality_right]
    exact congrArg (· ≫ pfAb.map (smallEtaleTateTwistOneIso U n).hom)
      (homEquiv_forgetModSheafPullbackIsoOpen_tateTwist j n hnX 1)
  have hR : adjAb.homEquiv (smallEtaleTateTwist X n 1) (U.smallEtaleMu n)
        ((j.smallEtalePullback Ab).map (smallEtaleTateTwistOneIso X n).hom ≫
          smallEtaleMuPullbackHom j n) =
      (smallEtaleTateTwistOneIso X n).hom ≫ smallEtaleMuPushforwardHom j n :=
    (adjAb.homEquiv_naturality_left _ _).trans <| congrArg ((smallEtaleTateTwistOneIso X n).hom ≫ ·)
      (Equiv.apply_symm_apply _ _)
  refine (adjAb.homEquiv (smallEtaleTateTwist X n 1) (U.smallEtaleMu n)).injective
    (hL.trans (Eq.trans ?_ hR.symm))
  have hmod : adjM.homEquiv _ _ (smallEtaleTateTwistModPullbackIso j n hnX 1).hom ≫
        pfM.map (smallEtaleTateTwistModOneIso U n).hom =
      (smallEtaleTateTwistModOneIso X n).hom ≫ smallEtaleMuModPushforwardHom j n := by
    apply (adjM.homEquiv _ _).symm.injective
    rw [Adjunction.homEquiv_naturality_right_symm, Adjunction.homEquiv_naturality_left_symm,
      Equiv.symm_apply_apply]
    change ((Functor.Monoidal.μIso pbM (𝟙_ _) (smallEtaleMuMod X n)).inv ≫
        ((Functor.Monoidal.εIso pbM).inv ▷ pbM.obj (smallEtaleMuMod X n)) ≫
        (𝟙 _ ⊗ₘ (smallEtaleMuModPullbackIso j n hnX).hom)) ≫ (λ_ (smallEtaleMuMod U n)).hom =
      pbM.map (λ_ (smallEtaleMuMod X n)).hom ≫ (adjM.homEquiv _ _).symm
        (smallEtaleMuModPushforwardHom j n)
    rw [Category.assoc, Category.assoc, MonoidalCategory.id_tensorHom, leftUnitor_naturality,
      ← Category.assoc _ (λ_ _).hom]
    have hlu_inv : (λ_ (pbM.obj (smallEtaleMuMod X n))).inv =
        pbM.map (λ_ (smallEtaleMuMod X n)).inv ≫
          (Functor.Monoidal.μIso pbM (𝟙_ _) (smallEtaleMuMod X n)).inv ≫
          ((Functor.Monoidal.εIso pbM).inv ▷ pbM.obj (smallEtaleMuMod X n)) :=
      Functor.OplaxMonoidal.oplax_left_unitality pbM (smallEtaleMuMod X n)
    have hlu : ((Functor.Monoidal.μIso pbM (𝟙_ _) (smallEtaleMuMod X n)).inv ≫
        ((Functor.Monoidal.εIso pbM).inv ▷ pbM.obj (smallEtaleMuMod X n))) ≫
        (λ_ (pbM.obj (smallEtaleMuMod X n))).hom = pbM.map (λ_ (smallEtaleMuMod X n)).hom := by
      rw [← cancel_epi (pbM.map (λ_ (smallEtaleMuMod X n)).inv), ← Category.assoc,
        ← pbM.map_comp, Iso.inv_hom_id, pbM.map_id, ← Category.assoc,
        Category.assoc (pbM.map (λ_ (smallEtaleMuMod X n)).inv), ← hlu_inv, Iso.inv_hom_id]
    rw [← Category.assoc (Functor.Monoidal.μIso pbM _ _).inv, ← Category.assoc, hlu,
      smallEtaleMuModPullbackIso_hom]
  have hfg := congrArg (fun m ↦ (forgetModSheaf X Λ).map m ≫
    (forgetModSheafPushforwardIso j Λ).hom.app (smallEtaleMuMod U n) ≫
    pfAb.map (smallEtaleMuModForgetIso U n).hom) hmod
  have hnatPF := (forgetModSheafPushforwardIso j Λ).hom.naturality
    (smallEtaleTateTwistModOneIso U n).hom
  dsimp only [Functor.comp_map] at hnatPF
  rw [smallEtaleTateTwistOneIso_eq, smallEtaleTateTwistOneIso_eq, Iso.trans_hom, Iso.trans_hom,
    Functor.mapIso_hom, Functor.mapIso_hom]
  change ((forgetModSheaf X Λ).map _ ≫ (forgetModSheafPushforwardIso j Λ).hom.app _) ≫
      pfAb.map ((forgetModSheaf U Λ).map (smallEtaleTateTwistModOneIso U n).hom ≫
        (smallEtaleMuModForgetIso U n).hom) =
    ((forgetModSheaf X Λ).map (smallEtaleTateTwistModOneIso X n).hom ≫
      (smallEtaleMuModForgetIso X n).hom) ≫ smallEtaleMuPushforwardHom j n
  rw [pfAb.map_comp, Category.assoc,
    ← Category.assoc ((forgetModSheafPushforwardIso j Λ).hom.app _), ← hnatPF,
    Category.assoc ((forgetModSheaf X Λ).map _) ((forgetModSheafPushforwardIso j Λ).hom.app _),
    ← Category.assoc ((forgetModSheaf X Λ).map _) ((forgetModSheaf X Λ).map _),
    ← (forgetModSheaf X Λ).map_comp, hfg, (forgetModSheaf X Λ).map_comp, Category.assoc,
    Category.assoc]
  exact congrArg ((forgetModSheaf X Λ).map (smallEtaleTateTwistModOneIso X n).hom ≫ ·)
    (Sheaf.hom_ext <| NatTrans.ext <| funext fun _ ↦
      AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦ rfl)
/-- Along an open immersion $j : U \hookrightarrow X$ with $n \in \Gamma(X, \mathcal{O}_X)^\times$,
`smallEtaleMuPullbackHom j n : j^* μ_{n, X} ⟶ μ_{n, U}` is an isomorphism. -/
theorem isIso_smallEtaleMuPullbackHom_of_isOpenImmersion {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (n : ℕ) [NeZero n] (hnX : IsUnit (n : Γ(X, ⊤))) :
    IsIso (smallEtaleMuPullbackHom j n) := by
  have h1 : IsIso ((forgetModSheafPullbackIsoOpen j (ZModLift.{u} n)).hom.app
      (smallEtaleTateTwistMod X n 1)) :=
    inferInstanceAs (IsIso (((forgetModSheafPullbackIsoOpen j (ZModLift.{u} n)).app _).hom))
  have _ : IsIso ((j.smallEtalePullback AddCommGrpCat.{u}).map (smallEtaleTateTwistOneIso X n).hom ≫
      smallEtaleMuPullbackHom j n) := by
    rw [← forgetModSheafPullbackIsoOpen_tateTwistOne j n hnX]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1
      (@IsIso.comp_isIso _ _ _ _ _ _ _
        ((forgetModSheaf U (ZModLift.{u} n)).map_isIso
          (smallEtaleTateTwistModPullbackIso j n hnX 1).hom)
        (smallEtaleTateTwistOneIso U n).isIso_hom)
  exact IsIso.of_isIso_comp_left
    ((j.smallEtalePullback AddCommGrpCat.{u}).map (smallEtaleTateTwistOneIso X n).hom) _
/-- Under `forgetRelativeModuleExtAddEquiv`, pulling back a relative module `Ext` class along an
open immersion $j : U \hookrightarrow X$ matches `relativeH'Pullback`. -/
theorem forgetRelativeModuleExt_openPullback_tateTwist {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (n : ℕ) [NeZero n] (hnX : IsUnit (n : Γ(X, ⊤))) (i : ℤ)
    {U_U V_U : U.Etale} {U_X V_X : X.Etale} (i_U : U_U ⟶ V_U) (i_X : U_X ⟶ V_X)
    [Mono i_U] [Mono i_X]
    (u : U_U ⟶ j.smallEtaleBaseChange.obj U_X) (v : V_U ⟶ j.smallEtaleBaseChange.obj V_X)
    (w : i_U ≫ v = u ≫ j.smallEtaleBaseChange.map i_X) (q : ℕ)
    (x : Ext.{u} (relativeFreeModuleYonedaSheaf X.smallEtaleTopology (ZModLift.{u} n) i_X)
      (smallEtaleTateTwistMod X n i) q) :
    let Λ := ZModLift.{u} n; let M := ModuleCat.{u} Λ; let pbM := j.smallEtalePullback M
    let x_U : Ext.{u} (relativeFreeModuleYonedaSheaf U.smallEtaleTopology Λ i_U)
        (smallEtaleTateTwistMod U n i) q :=
      (Ext.mk₀ (relFreeModPullbackHom j Λ i_U i_X u v w)).comp
        ((x.mapExactFunctor pbM).comp
          (Ext.mk₀ (smallEtaleTateTwistModPullbackIso j n hnX i).hom) (add_zero q)) (zero_add q)
    forgetRelativeModuleExtAddEquiv U Λ i_U (smallEtaleTateTwistMod U n i) q x_U =
      relativeH'Pullback j i_U i_X u v w
        ((forgetModSheafPullbackIsoOpen j Λ).hom.app (smallEtaleTateTwistMod X n i) ≫
          (forgetModSheaf U Λ).map (smallEtaleTateTwistModPullbackIso j n hnX i).hom) q
        (forgetRelativeModuleExtAddEquiv X Λ i_X (smallEtaleTateTwistMod X n i) q x) := by
  intro Λ M pbM x_U
  let Ab := AddCommGrpCat.{u}; let pbAb := j.smallEtalePullback Ab
  let eF := forgetModSheafPullbackIsoOpen j Λ
  rw [forgetRelativeModuleExtAddEquiv_apply, forgetRelativeModuleExtAddEquiv_apply,
    relativeH'Pullback_apply]
  dsimp only [x_U]
  rw [Ext.mapExactFunctor_comp (F := forgetModSheaf U Λ),
    Ext.mapExactFunctor_comp (F := forgetModSheaf U Λ),
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀,
    ← Ext.comp_assoc_of_second_deg_zero
      (Ext.mk₀ (relativeFreeYonedaToForgetRelativeFreeModule U Λ i_U)),
    Ext.mk₀_comp_mk₀, ← relFreeYoneda_compat_relFreeModPullback j Λ i_U i_X u v w,
    ← Ext.mk₀_comp_mk₀ (relativeFreeYonedaPullbackHom j i_U i_X u v w),
    ← Ext.mk₀_comp_mk₀ (pbAb.map (relativeFreeYonedaToForgetRelativeFreeModule X Λ i_X)),
    Ext.comp_assoc_of_second_deg_zero (Ext.mk₀ (relativeFreeYonedaPullbackHom j i_U i_X u v w)),
    Ext.comp_assoc_of_second_deg_zero (Ext.mk₀ (pbAb.map _)),
    ← Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (eF.hom.app _))]
  have hnat := Ext.mapExactFunctor_comp_mk₀_natTransApp x eF.hom
  rw [Ext.comp_mapExactFunctor, Ext.comp_mapExactFunctor] at hnat
  rw [← hnat, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.mapExactFunctor_comp (F := pbAb), Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (pbAb.map _))]
/-- Twist-$1$ specialization of `forgetRelativeModuleExt_openPullback_tateTwist` to $\mu_n$ under
`smallEtaleTateTwistOneIso`. -/
theorem forgetRelativeModuleExt_openPullback_tateTwistOne {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (n : ℕ) [NeZero n] (hnX : IsUnit (n : Γ(X, ⊤)))
    {U_U V_U : U.Etale} {U_X V_X : X.Etale} (i_U : U_U ⟶ V_U) (i_X : U_X ⟶ V_X)
    [Mono i_U] [Mono i_X]
    (u : U_U ⟶ j.smallEtaleBaseChange.obj U_X) (v : V_U ⟶ j.smallEtaleBaseChange.obj V_X)
    (w : i_U ≫ v = u ≫ j.smallEtaleBaseChange.map i_X) (q : ℕ)
    (τ_X : Ext.{u} (relativeFreeModuleYonedaSheaf X.smallEtaleTopology (ZModLift.{u} n) i_X)
      (smallEtaleTateTwistMod X n 1) q) :
    let Λ := ZModLift.{u} n; let M := ModuleCat.{u} Λ; let pbM := j.smallEtalePullback M
    let τ_U : Ext.{u} (relativeFreeModuleYonedaSheaf U.smallEtaleTopology Λ i_U)
        (smallEtaleTateTwistMod U n 1) q :=
      (Ext.mk₀ (relFreeModPullbackHom j Λ i_U i_X u v w)).comp
        ((τ_X.mapExactFunctor pbM).comp
          (Ext.mk₀ (smallEtaleTateTwistModPullbackIso j n hnX 1).hom) (add_zero q)) (zero_add q)
    (forgetRelativeModuleExtAddEquiv U Λ i_U (smallEtaleTateTwistMod U n 1) q τ_U).comp
        (Ext.mk₀ (smallEtaleTateTwistOneIso U n).hom) (add_zero q) =
      relativeH'Pullback j i_U i_X u v w (smallEtaleMuPullbackHom j n) q
        ((forgetRelativeModuleExtAddEquiv X Λ i_X (smallEtaleTateTwistMod X n 1) q τ_X).comp
          (Ext.mk₀ (smallEtaleTateTwistOneIso X n).hom) (add_zero q)) := by
  intro Λ M pbM τ_U
  let pbAb := j.smallEtalePullback AddCommGrpCat.{u}
  let φ1 : pbAb.obj (smallEtaleTateTwist X n 1) ⟶ smallEtaleTateTwist U n 1 :=
    (forgetModSheafPullbackIsoOpen j Λ).hom.app (smallEtaleTateTwistMod X n 1) ≫
      (forgetModSheaf U Λ).map (smallEtaleTateTwistModPullbackIso j n hnX 1).hom
  let a : (smallEtaleTateTwist X n 1).relativeH' i_X q :=
    forgetRelativeModuleExtAddEquiv X Λ i_X (smallEtaleTateTwistMod X n 1) q τ_X
  have h1 : forgetRelativeModuleExtAddEquiv U Λ i_U (smallEtaleTateTwistMod U n 1) q τ_U =
      (Ext.mk₀ (relativeFreeYonedaPullbackHom j i_U i_X u v w)).comp
        ((a.mapExactFunctor pbAb).comp (Ext.mk₀ φ1) (add_zero q)) (zero_add q) :=
    forgetRelativeModuleExt_openPullback_tateTwist j n hnX 1 i_U i_X u v w q τ_X
  refine (congrArg (fun z : (smallEtaleTateTwist U n 1).relativeH' i_U q ↦
      z.comp (Ext.mk₀ (smallEtaleTateTwistOneIso U n).hom) (add_zero q)) h1).trans ?_
  rw [relativeH'Pullback_apply]
  change ((Ext.mk₀ (relativeFreeYonedaPullbackHom j i_U i_X u v w)).comp
        ((a.mapExactFunctor pbAb).comp (Ext.mk₀ φ1) (add_zero q)) (zero_add q)).comp
      (Ext.mk₀ (smallEtaleTateTwistOneIso U n).hom) (add_zero q) =
    (Ext.mk₀ (relativeFreeYonedaPullbackHom j i_U i_X u v w)).comp
      (((a.comp (Ext.mk₀ (smallEtaleTateTwistOneIso X n).hom) (add_zero q)).mapExactFunctor
          pbAb).comp (Ext.mk₀ (smallEtaleMuPullbackHom j n)) (add_zero q)) (zero_add q)
  rw [Ext.mapExactFunctor_comp (F := pbAb), Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero _ _ (Ext.mk₀ (smallEtaleTateTwistOneIso U n).hom),
    Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ φ1) (Ext.mk₀ (smallEtaleTateTwistOneIso U n).hom),
    Ext.comp_assoc_of_third_deg_zero (a.mapExactFunctor pbAb) _
      (Ext.mk₀ (smallEtaleMuPullbackHom j n)),
    Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
  congr 3
  exact (Category.assoc _ _ _).trans (forgetModSheafPullbackIsoOpen_tateTwistOne j n hnX)

end OpenImmersionRelCup

/-! ### 3. Closed-Support Unit Stalks, Exactness, and Retraction Factorizations -/
section ClosedSupportUnitAndRetract
private lemma exists_lift_closedImmersion_field {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] {Ω : Type u} [Field Ω] (xbar : Spec (.of Ω) ⟶ X)
    (hx : xbar default ∈ Set.range i) : ∃ zbar : Spec (.of Ω) ⟶ Z, zbar ≫ i = xbar := by
  obtain ⟨z, hz⟩ := hx
  have hker : i.ker ≤ xbar.ker := Scheme.IdealSheafData.le_def.mpr fun V s hs ↦ by
    by_cases hmV : xbar default ∈ V.1
    · have hi0 : i.stalkMap z (X.presheaf.germ V.1 (i z) (hz ▸ hmV) s) = 0 := by
        rw [Scheme.Hom.germ_stalkMap_apply,
          show i.app V.1 s = 0 by simpa [Scheme.Hom.ker_apply] using hs, map_zero]
      have hm : X.presheaf.germ V.1 (i z) (hz ▸ hmV) s ∈ IsLocalRing.maximalIdeal _ := by
        by_contra hu; exact not_isUnit_zero (hi0 ▸
          (IsLocalRing.notMem_maximalIdeal.mp hu).map (i.stalkMap z).hom)
      have hmem' : X.presheaf.germ V.1 (xbar default) hmV s ∈ IsLocalRing.maximalIdeal _ :=
        (fun (y : X) (hy : y ∈ V.1) (heq : y = xbar default)
          (h : X.presheaf.germ V.1 y hy s ∈ IsLocalRing.maximalIdeal _) ↦ by subst heq; exact h)
          (i z) (hz ▸ hmV) hz hm
      have hV_top : xbar ⁻¹ᵁ V.1 = ⊤ := eq_top_iff.mpr fun a _ ↦ Subsingleton.elim a default ▸ hmV
      have hF : IsField Γ(Spec (.of Ω), xbar ⁻¹ᵁ V.1) := MulEquiv.isField (Field.toIsField Ω)
        (((Spec (.of Ω)).presheaf.mapIso (eqToIso hV_top.symm).op ≪≫
          Scheme.ΓSpecIso (.of Ω)).commRingCatIsoToRingEquiv.toMulEquiv)
      rw [Scheme.Hom.ker_apply]; by_contra hne
      exact (IsLocalRing.mem_maximalIdeal _).mp hmem' (isUnit_of_map_unit (xbar.stalkMap _).hom
        _ (by rw [Scheme.Hom.germ_stalkMap_apply]; exact (isUnit_iff_exists_inv.mpr
          (hF.mul_inv_cancel hne)).map ((Spec (.of Ω)).presheaf.germ _ default hmV).hom))
    · have hV_bot : xbar ⁻¹ᵁ V.1 = ⊥ :=
        eq_bot_iff.mpr fun a ha ↦ hmV (Subsingleton.elim a default ▸ ha)
      have _ : Subsingleton Γ(Spec (.of Ω), xbar ⁻¹ᵁ V.1) := by rw [hV_bot]; infer_instance
      rw [Scheme.Hom.ker_apply]; exact Subsingleton.elim _ _
  exact ⟨IsClosedImmersion.lift i xbar hker, IsClosedImmersion.lift_fac i xbar hker⟩
/-- For a closed immersion $i : Z \hookrightarrow X$ and geometric point $\bar{z} :
\mathrm{Spec}(\Omega) \to Z$, the unit morphism $\Lambda_X \to i_* \Lambda_Z$ is an isomorphism
on the geometric stalk at $i \circ \bar{z}$. -/
theorem isIso_etaleStalk_closedUnitMap {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (n : ℕ) [NeZero n] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (zbar : Spec (.of Ω) ⟶ Z) :
    let Λ := ZModLift.{u} n; let M := ModuleCat.{u} Λ
    let uTop : 𝟙_ (Sheaf X.smallEtaleTopology M) ⟶
        (i.smallEtalePushforward M).obj (𝟙_ (Sheaf Z.smallEtaleTopology M)) :=
      (i.smallEtaleAdjunction M).unit.app (𝟙_ _) ≫ (i.smallEtalePushforward M).map
        (Functor.Monoidal.εIso (i.smallEtalePullback M)).inv
    IsIso ((etaleStalk Λ (zbar ≫ i)).map uTop) := by
  intro Λ M uTop
  let adjI := i.smallEtaleAdjunction M; let pbI := i.smallEtalePullback M
  let pfI := i.smallEtalePushforward M; let pbs := smallEtalePullbackStalkIsoMod i Λ zbar
  let stX := etaleStalk Λ (zbar ≫ i); let stZ := etaleStalk Λ zbar
  let φ : ModuleCat.of Λ Λ ⟶ stX.obj (pfI.obj (𝟙_ _)) :=
    (Functor.Monoidal.εIso stX).hom ≫ stX.map uTop
  let ψ : stX.obj (pfI.obj (𝟙_ _)) ⟶ ModuleCat.of Λ Λ :=
    pbs.inv.app (pfI.obj (𝟙_ _)) ≫ stZ.map (adjI.counit.app (𝟙_ _)) ≫
      (Functor.Monoidal.εIso stZ).inv
  have hφψ : φ ≫ ψ = 𝟙 (ModuleCat.of Λ Λ) := by
    dsimp only [φ, ψ]
    have hnat := pbs.inv.naturality uTop; dsimp only [Functor.comp_map] at hnat
    have hcou : pbI.map uTop ≫ adjI.counit.app (𝟙_ _) = (Functor.Monoidal.εIso pbI).inv := by
      have hu : uTop = adjI.homEquiv (𝟙_ _) (𝟙_ _) (Functor.Monoidal.εIso pbI).inv :=
        (adjI.homEquiv_unit (𝟙_ _) (𝟙_ _) (Functor.Monoidal.εIso pbI).inv).symm
      rw [hu]; exact (adjI.homEquiv_counit (𝟙_ _) (𝟙_ _) _).symm.trans (Equiv.symm_apply_apply _ _)
    rw [Category.assoc, ← Category.assoc (stX.map uTop), hnat, Category.assoc,
      ← Category.assoc (stZ.map (pbI.map uTop)), ← stZ.map_comp, hcou]
    change (Functor.Monoidal.εIso stX).hom ≫ pbs.inv.app (𝟙_ _) ≫
      stZ.map (Functor.OplaxMonoidal.η pbI) ≫ (Functor.Monoidal.εIso stZ).inv = 𝟙 _
    rw [← Category.assoc (pbs.inv.app _), ← Category.assoc (Functor.Monoidal.εIso stX).hom]
    change (Functor.LaxMonoidal.ε stX ≫ pbs.inv.app (𝟙_ _) ≫
      stZ.map (Functor.OplaxMonoidal.η pbI)) ≫ (Functor.Monoidal.εIso stZ).inv = 𝟙 _
    rw [etaleStalk_smallEtalePullback_η i Λ zbar]; exact (Functor.Monoidal.εIso stZ).hom_inv_id
  have hInj : Function.Injective φ := fun a b hab ↦ by
    have h1 := congrArg ψ hab
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, hφψ] at h1; exact h1
  let Uf := forget₂ M AddCommGrpCat.{u}
  let eTgt : stX.obj (pfI.obj (𝟙_ _)) ≃ ZMod n :=
    (((Scheme.pointSmallEtale (zbar ≫ i)).sheafFiberCompIso Uf).symm.app (pfI.obj (𝟙_ _)) ≪≫
      (Scheme.pointSmallEtale (zbar ≫ i)).sheafFiber.mapIso
        ((forgetModSheafPushforwardIso i Λ).app (𝟙_ _)) ≪≫
      closedPushforwardStalkIsoOfMem i zbar ((forgetModSheaf Z Λ).obj (𝟙_ _)) ≪≫
      ((Scheme.pointSmallEtale zbar).sheafFiberCompIso Uf).app (𝟙_ _) ≪≫
      Uf.mapIso (Functor.Monoidal.εIso stZ).symm).addCommGroupIsoToAddEquiv.toEquiv.trans
      Equiv.ulift
  let _ := Fintype.ofEquiv (ZMod n) Equiv.ulift.symm; let _ := Fintype.ofEquiv (ZMod n) eTgt.symm
  have _ : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).mpr
    ((Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hInj, (Fintype.card_congr Equiv.ulift).trans (Fintype.card_congr eTgt.symm)⟩)
  exact IsIso.of_isIso_comp_left (Functor.Monoidal.εIso stX).hom (stX.map uTop)
/-- Exactness of `- ⊗ i_* Λ_Z` on $\mathbf{Sh}(X_{\mathrm{ét}}, \mathrm{Mod}_\Lambda)$ for a
closed immersion $i : Z \hookrightarrow X$ ($\Lambda = \mathbb{Z}/n\mathbb{Z}$). -/
theorem exact_tensorRight_closedPushforwardUnit {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (n : ℕ) [NeZero n] :
    let Λ := ZModLift.{u} n
    let K := (i.smallEtalePushforward (ModuleCat.{u} Λ)).obj
      (𝟙_ (Sheaf Z.smallEtaleTopology (ModuleCat.{u} Λ)))
    (tensorRight K).Additive ∧ PreservesFiniteLimits (tensorRight K) ∧
      PreservesFiniteColimits (tensorRight K) := by
  intro Λ K; refine exact_tensorRight_of_stalks_flat Λ K fun Ω _ _ xbar ↦ ?_
  by_cases hmem : xbar default ∈ Set.range i
  · obtain ⟨zbar, rfl⟩ := exists_lift_closedImmersion_field i xbar hmem
    have _ := isIso_etaleStalk_closedUnitMap i n zbar
    let M := ModuleCat.{u} Λ
    let uTop : 𝟙_ (Sheaf X.smallEtaleTopology M) ⟶ K := (i.smallEtaleAdjunction M).unit.app (𝟙_ _) ≫
      (i.smallEtalePushforward M).map (Functor.Monoidal.εIso (i.smallEtalePullback M)).inv
    exact Module.Flat.of_linearEquiv (((Functor.Monoidal.εIso (etaleStalk Λ (zbar ≫ i)) ≪≫
      asIso ((etaleStalk Λ (zbar ≫ i)).map uTop)).symm).toLinearEquiv)
  · have h0 := isZero_closedPushforwardModStalk_of_notMem_range i Λ (𝟙_ _) xbar hmem
    have _ : Subsingleton ((etaleStalk Λ xbar).obj K) := ⟨fun a b ↦
      (ConcreteCategory.congr_hom (h0.eq_of_src (𝟙 _) 0) a).trans
        (ConcreteCategory.congr_hom (h0.eq_of_src (𝟙 _) 0) b).symm⟩
    exact Module.Flat.of_linearEquiv (R := Λ) (M := Empty → Λ) (N := (etaleStalk Λ xbar).obj K)
      { toFun := fun _ (x : Empty) ↦ x.elim, invFun := fun _ ↦ 0,
        left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ funext fun x ↦ x.elim,
        map_add' := fun _ _ ↦ funext fun x ↦ x.elim, map_smul' := fun _ _ ↦ funext fun x ↦ x.elim }
/-- Canonical isomorphism $i_* \Lambda_Z \cong \Lambda_{X, U}$ for complementary closed
$i : Z \hookrightarrow X$ and open $j : U \hookrightarrow X$, uniquely characterized on
`cokernel.π` by `closedPushforwardUnitIsoTrans_inv_cokernel`. -/
def closedPushforwardUnitIsoTrans {U Z X : Scheme.{u}} (i : Z ⟶ X) (j : U ⟶ X)
    [IsClosedImmersion i] [IsOpenImmersion j] (hcompl : Set.range j = (Set.range i)ᶜ)
    (n : ℕ) [NeZero n] :
    let Λ := ZModLift.{u} n; let M := ModuleCat.{u} Λ
    (i.smallEtalePushforward M).obj (𝟙_ (Sheaf Z.smallEtaleTopology M)) ≅
      relativeFreeModuleYonedaSheaf X.smallEtaleTopology Λ
        (MorphismProperty.Over.homMk j (Category.comp_id j) :
          Scheme.Etale.mk j ⟶ Scheme.Etale.mk (𝟙 X)) := by
  intro Λ M; let sX := X.smallEtaleTopology; let FY := freeModuleYonedaSheafFunctor sX Λ
  let jEt : Scheme.Etale.mk j ⟶ Scheme.Etale.mk (𝟙 X) :=
    MorphismProperty.Over.homMk j (Category.comp_id j)
  let adjI := i.smallEtaleAdjunction M; let pfI := i.smallEtalePushforward M
  let uTop : 𝟙_ (Sheaf sX M) ⟶ pfI.obj (𝟙_ _) :=
    adjI.unit.app (𝟙_ _) ≫ pfI.map (Functor.Monoidal.εIso (i.smallEtalePullback M)).inv
  have hj0 : FY.map jEt ≫ (etaleUnitIsoFreeTop X Λ).inv ≫ uTop = 0 := by
    apply (freeModuleYonedaSheafSectionsEquiv sX Λ (Scheme.Etale.mk j) (pfI.obj (𝟙_ _))).injective
    rw [map_zero]
    have : IsEmpty (i.smallEtaleBaseChange.obj (Scheme.Etale.mk j)).left := ⟨fun y ↦ by
      have hcomp := smallEtaleBaseChangeProj_comp_hom_local i (Scheme.Etale.mk j)
      have hjr : j (smallEtaleBaseChangeProj i (Scheme.Etale.mk j) y) ∈ Set.range j := ⟨_, rfl⟩
      rw [hcompl] at hjr
      exact hjr ⟨(i.smallEtaleBaseChange.obj (Scheme.Etale.mk j)).hom y,
        (congrArg (fun φ : _ ⟶ X ↦ φ y) hcomp).symm⟩⟩
    exact (subsingleton_obj_of_isEmpty_smallEtale ((forgetModSheaf Z Λ).obj (𝟙_ _))
      (i.smallEtaleBaseChange.obj (Scheme.Etale.mk j))).elim _ _
  let α : relativeFreeModuleYonedaSheaf sX Λ jEt ⟶ pfI.obj (𝟙_ _) :=
    cokernel.desc (FY.map jEt) ((etaleUnitIsoFreeTop X Λ).inv ≫ uTop) hj0
  let eU := closedPushforwardUnitIsoRelativeFreeModule i j hcompl Λ
  have hIso : IsIso α := isIso_of_forall_isIso_etaleStalk α fun Ω _ _ xbar ↦ by
    let st := etaleStalk Λ xbar
    by_cases hmem : xbar default ∈ Set.range i
    · obtain ⟨zbar, rfl⟩ := exists_lift_closedImmersion_field i xbar hmem
      have _ := isIso_etaleStalk_closedUnitMap i n zbar
      have hSurj : Function.Surjective (st.map (cokernel.π (FY.map jEt))) :=
        (ModuleCat.epi_iff_surjective _).mp (Functor.map_epi st (cokernel.π (FY.map jEt)))
      let eSrc : st.obj (FY.obj (Scheme.Etale.mk (𝟙 X))) ≃ ZMod n :=
        (st.mapIso (etaleUnitIsoFreeTop X Λ).symm ≪≫
          (Functor.Monoidal.εIso st).symm).toLinearEquiv.toEquiv.trans Equiv.ulift
      let eTgt : st.obj (relativeFreeModuleYonedaSheaf sX Λ jEt) ≃ ZMod n :=
        (st.mapIso eU.symm ≪≫ (asIso (st.map uTop)).symm ≪≫
          (Functor.Monoidal.εIso st).symm).toLinearEquiv.toEquiv.trans Equiv.ulift
      let _ := Fintype.ofEquiv (ZMod n) eSrc.symm; let _ := Fintype.ofEquiv (ZMod n) eTgt.symm
      have hIsoπ : IsIso (st.map (cokernel.π (FY.map jEt))) :=
        (ConcreteCategory.isIso_iff_bijective _).mpr ((Fintype.bijective_iff_surjective_and_card
          _).mpr ⟨hSurj, (Fintype.card_congr eSrc).trans (Fintype.card_congr eTgt.symm)⟩)
      have _ : IsIso (st.map (cokernel.π (FY.map jEt)) ≫ st.map α) := by
        rw [← st.map_comp, cokernel.π_desc, st.map_comp]; infer_instance
      exact IsIso.of_isIso_comp_left (st.map (cokernel.π (FY.map jEt))) (st.map α)
    · have hTgt0 := isZero_closedPushforwardModStalk_of_notMem_range i Λ (𝟙_ _) xbar hmem
      exact ⟨0, (hTgt0.of_iso (st.mapIso eU.symm)).eq_of_src _ _, hTgt0.eq_of_src _ _⟩
  exact (@asIso _ _ _ _ α hIso).symm
/-- Exact characterizing identity for `(closedPushforwardUnitIsoTrans i j hcompl n).inv` on
`cokernel.π`. -/
theorem closedPushforwardUnitIsoTrans_inv_cokernel {U Z X : Scheme.{u}} (i : Z ⟶ X)
    (j : U ⟶ X) [IsClosedImmersion i] [IsOpenImmersion j] (hcompl : Set.range j = (Set.range i)ᶜ)
    (n : ℕ) [NeZero n] :
    let Λ := ZModLift.{u} n; let M := ModuleCat.{u} Λ
    let jEt : Scheme.Etale.mk j ⟶ Scheme.Etale.mk (𝟙 X) :=
      MorphismProperty.Over.homMk j (Category.comp_id j)
    cokernel.π ((freeModuleYonedaSheafFunctor X.smallEtaleTopology Λ).map jEt) ≫
        (closedPushforwardUnitIsoTrans i j hcompl n).inv =
      (etaleUnitIsoFreeTop X Λ).inv ≫ (i.smallEtaleAdjunction M).unit.app (𝟙_ _) ≫
        (i.smallEtalePushforward M).map
          (Functor.Monoidal.εIso (i.smallEtalePullback M)).inv :=
  cokernel.π_desc _ _ _
/-- Unit-normalized projection formula $\pi^* G \otimes i_* \Lambda_Z \cong i_* G$ for a retracted
closed immersion $\pi \circ i = \mathrm{id}_Z$. -/
@[expose] def pullbackTensorClosedPushforwardUnitIsoNorm {Z X : Scheme.{u}} (i : Z ⟶ X) (π : X ⟶ Z)
    [IsClosedImmersion i] (hret : i ≫ π = 𝟙 Z) (Λ : Type u) [CommRing Λ] :
    π.smallEtalePullback (ModuleCat.{u} Λ) ⋙
        tensorRight ((i.smallEtalePushforward (ModuleCat.{u} Λ)).obj
          (𝟙_ (Sheaf Z.smallEtaleTopology (ModuleCat.{u} Λ)))) ≅
      i.smallEtalePushforward (ModuleCat.{u} Λ) :=
  let M := ModuleCat.{u} Λ
  let pbπ := π.smallEtalePullback M; let pfI := i.smallEtalePushforward M
  let eProj := pullbackTensorClosedPushforwardUnitIso i π hret Λ
  let cIso : pfI.obj (𝟙_ _) ≅ pfI.obj (𝟙_ _) :=
    (λ_ (pfI.obj (𝟙_ _))).symm ≪≫ whiskerRightIso (Functor.Monoidal.εIso pbπ) (pfI.obj (𝟙_ _)) ≪≫
      eProj.app (𝟙_ _)
  NatIso.ofComponents (fun G ↦ whiskerLeftIso (pbπ.obj G) cIso.symm ≪≫ eProj.app G)
    fun {G H} f ↦ by
      change (pbπ.map f ▷ pfI.obj (𝟙_ _)) ≫ (pbπ.obj H ◁ cIso.inv) ≫ eProj.hom.app H =
        ((pbπ.obj G ◁ cIso.inv) ≫ eProj.hom.app G) ≫ pfI.map f
      rw [← MonoidalCategory.whisker_exchange_assoc, Category.assoc]
      have hnat := eProj.hom.naturality f
      dsimp only [Functor.comp_map, tensorRight, Functor.flip_obj_map, curriedTensor_map_app]
        at hnat
      rw [hnat]
/-- Unit-normalization identity for `pullbackTensorClosedPushforwardUnitIsoNorm` at
$G = \mathbb{1}$. -/
theorem pullbackTensorClosedPushforwardUnitIsoNorm_unit {Z X : Scheme.{u}} (i : Z ⟶ X)
    (π : X ⟶ Z) [IsClosedImmersion i] (hret : i ≫ π = 𝟙 Z) (Λ : Type u) [CommRing Λ] :
    let M := ModuleCat.{u} Λ
    let pbπ := π.smallEtalePullback M; let pfI := i.smallEtalePushforward M
    ((Functor.Monoidal.εIso pbπ).hom ▷ pfI.obj (𝟙_ _)) ≫
        (pullbackTensorClosedPushforwardUnitIsoNorm i π hret Λ).hom.app (𝟙_ _) =
      (λ_ (pfI.obj (𝟙_ _))).hom := by
  intro M pbπ pfI
  let eProj := pullbackTensorClosedPushforwardUnitIso i π hret Λ
  let cIso : pfI.obj (𝟙_ _) ≅ pfI.obj (𝟙_ _) :=
    (λ_ (pfI.obj (𝟙_ _))).symm ≪≫ whiskerRightIso (Functor.Monoidal.εIso pbπ) (pfI.obj (𝟙_ _)) ≪≫
      eProj.app (𝟙_ _)
  change ((Functor.Monoidal.εIso pbπ).hom ▷ pfI.obj (𝟙_ _)) ≫
    (pbπ.obj (𝟙_ _) ◁ cIso.inv) ≫ eProj.hom.app (𝟙_ _) = (λ_ (pfI.obj (𝟙_ _))).hom
  rw [← MonoidalCategory.whisker_exchange_assoc]
  have hc : ((Functor.Monoidal.εIso pbπ).hom ▷ pfI.obj (𝟙_ _)) ≫ eProj.hom.app (𝟙_ _) =
      (λ_ (pfI.obj (𝟙_ _))).hom ≫ cIso.hom := by
    dsimp only [cIso]; simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      Iso.hom_inv_id_assoc]; rfl
  rw [hc, leftUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
private def retractBaseChangeObjIso {Z X : Scheme.{u}} (i : Z ⟶ X) (π : X ⟶ Z)
    (hret : i ≫ π = 𝟙 Z) (V : Z.Etale) :
    i.smallEtaleBaseChange.obj (π.smallEtaleBaseChange.obj V) ≅ V :=
  let e1 : (i ≫ π).smallEtaleBaseChange.obj V ≅ (Scheme.Hom.smallEtaleBaseChange (𝟙 Z)).obj V :=
    eqToIso (by rw [hret])
  let eId : (Scheme.Hom.smallEtaleBaseChange (𝟙 Z)).obj V ≅ V :=
    let e := Comma.leftIso ((Scheme.Hom.smallEtaleBaseChangeCompForgetIso (𝟙 Z)).app V)
    let eP : pullback V.hom (𝟙 Z) ≅ V.left :=
      ⟨pullback.fst _ _, pullback.lift (𝟙 V.left) V.hom (by simp),
        by apply pullback.hom_ext <;> simp [pullback.condition], pullback.lift_fst _ _ _⟩
    MorphismProperty.Over.isoMk (e ≪≫ eP)
      ((Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) (pullback.condition.trans
        (Category.comp_id _))).trans (Over.w
          ((Scheme.Hom.smallEtaleBaseChangeCompForgetIso (𝟙 Z)).hom.app V))))
  ((Scheme.Hom.smallEtaleBaseChangeComp i π).app V).symm ≪≫ e1 ≪≫ eId
/-- The canonical unit morphism $u_{\mathrm{top}} : \Lambda_X \to i_* \Lambda_Z$ maps the
canonical section $1 \in \Gamma(W, \Lambda_X)$ to $1 \in \Gamma(i^* W, \Lambda_Z)$. -/
theorem closedUnitMap_app_unitPre {Z X : Scheme.{u}} (i : Z ⟶ X) (Λ : Type u) [CommRing Λ]
    (W : X.Etale) :
    let M := ModuleCat.{u} Λ
    let uTop : 𝟙_ (Sheaf X.smallEtaleTopology M) ⟶
        (i.smallEtalePushforward M).obj (𝟙_ (Sheaf Z.smallEtaleTopology M)) :=
      (i.smallEtaleAdjunction M).unit.app (𝟙_ _) ≫ (i.smallEtalePushforward M).map
        (Functor.Monoidal.εIso (i.smallEtalePullback M)).inv
    let unitPreX : 𝟙_ (X.Etaleᵒᵖ ⥤ M) ⟶ (𝟙_ (Sheaf X.smallEtaleTopology M)).obj :=
      toSheafify X.smallEtaleTopology (𝟙_ _) ≫
        (Functor.Monoidal.εIso (presheafToSheaf X.smallEtaleTopology M)).inv.hom
    let unitPreZ : 𝟙_ (Z.Etaleᵒᵖ ⥤ M) ⟶ (𝟙_ (Sheaf Z.smallEtaleTopology M)).obj :=
      toSheafify Z.smallEtaleTopology (𝟙_ _) ≫
        (Functor.Monoidal.εIso (presheafToSheaf Z.smallEtaleTopology M)).inv.hom
    uTop.hom.app (op W) (unitPreX.app (op W) (1 : Λ)) =
      unitPreZ.app (op (i.smallEtaleBaseChange.obj W)) (1 : Λ) := by
  intro M uTop unitPreX unitPreZ
  let adjI := i.smallEtaleAdjunction M; let pbI := i.smallEtalePullback M
  have hFiberUnit (S : Scheme.{u}) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
      (s : Spec (.of Ω) ⟶ S) (U : S.Etale) (u : (Scheme.pointSmallEtale s).fiber.obj U) :
      let Φ := Scheme.pointSmallEtale s; let L := presheafToSheaf S.smallEtaleTopology M
      let uPre : 𝟙_ (S.Etaleᵒᵖ ⥤ M) ⟶ (𝟙_ (Sheaf S.smallEtaleTopology M)).obj :=
        toSheafify S.smallEtaleTopology (𝟙_ _) ≫ (Functor.Monoidal.εIso L).inv.hom
      Φ.toPresheafFiber U u (𝟙_ (Sheaf S.smallEtaleTopology M)).obj (uPre.app (op U) (1 : Λ)) =
        (Functor.Monoidal.εIso (etaleStalk Λ s)).hom (1 : Λ) := by
    intro Φ L uPre
    have h1 := ConcreteCategory.congr_hom (Φ.toPresheafFiber_naturality uPre U u) (1 : Λ)
    have h2 : Φ.presheafFiber.map uPre = (Φ.presheafToSheafCompSheafFiberIso M).inv.app (𝟙_ _) ≫
        Φ.sheafFiber.map (Functor.Monoidal.εIso L).inv := by
      dsimp only [uPre]; rw [Φ.presheafFiber.map_comp]; rfl
    have hε : Functor.LaxMonoidal.ε Φ.presheafFiber ≫
        (Φ.presheafToSheafCompSheafFiberIso M).inv.app (𝟙_ _) ≫
          Φ.sheafFiber.map (Functor.Monoidal.εIso L).inv =
        (Functor.Monoidal.εIso (etaleStalk Λ s)).hom := by
      have hεL : (Functor.Monoidal.εIso (etaleStalk Λ s)).hom ≫
          Φ.sheafFiber.map (Functor.Monoidal.εIso L).hom = Functor.LaxMonoidal.ε Φ.presheafFiber ≫
            (Φ.presheafToSheafCompSheafFiberIso M).inv.app (𝟙_ _) :=
        (Functor.LaxMonoidal.comp_ε L Φ.sheafFiber).symm.trans <|
          (Iso.eq_comp_inv ((Φ.presheafToSheafCompSheafFiberIso M).app (𝟙_ _))).mpr
            (NatTrans.IsMonoidal.unit (τ := (Φ.presheafToSheafCompSheafFiberIso M).hom))
      rw [← Category.assoc, ← hεL, Category.assoc, ← Φ.sheafFiber.map_comp, Iso.hom_inv_id,
        Φ.sheafFiber.map_id, Category.comp_id]
    have h2' : Φ.presheafFiber.map uPre (Φ.toPresheafFiber U u (𝟙_ (S.Etaleᵒᵖ ⥤ M)) (1 : Λ)) =
        ((Φ.presheafToSheafCompSheafFiberIso M).inv.app (𝟙_ _) ≫
            Φ.sheafFiber.map (Functor.Monoidal.εIso L).inv)
          ((Functor.LaxMonoidal.ε (Φ.presheafFiber (A := M))) (1 : Λ)) := by
      rw [← Φ.toPresheafFiber_ε (A := M) U u]; exact ConcreteCategory.congr_hom h2 _
    exact (ConcreteCategory.comp_apply _ _ _).symm.trans <| h1.symm.trans <|
      (ConcreteCategory.comp_apply _ _ _).trans <| h2'.trans <|
        (ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom hε (1 : Λ))
  let iW := i.smallEtaleBaseChange.obj W
  refine eq_of_forall_toPresheafFiber_eq (𝟙_ (Sheaf Z.smallEtaleTopology M)) iW _ _
    fun Ω _ _ q ↦ ?_
  let z : Spec (.of Ω) ⟶ Z := q ≫ iW.hom
  let qFib : (Scheme.pointSmallEtale z).fiber.obj iW := Over.homMk q rfl
  let wFib : (Scheme.pointSmallEtale (z ≫ i)).fiber.obj W :=
    (smallEtaleBaseChangeFiberIso i z).hom.app W qFib
  have hwInv : (smallEtaleBaseChangeFiberIso i z).inv.app W wFib = qFib := by
    have h := ConcreteCategory.congr_hom ((smallEtaleBaseChangeFiberIso i z).hom_inv_id_app W) qFib
    simpa only [Functor.comp_obj, ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using h
  have hInv : (adjI.homEquiv (𝟙_ _) (𝟙_ _)).symm uTop = (Functor.Monoidal.εIso pbI).inv := by
    have hu : uTop = adjI.homEquiv (𝟙_ _) (𝟙_ _) (Functor.Monoidal.εIso pbI).inv :=
      (adjI.homEquiv_unit (𝟙_ _) (𝟙_ _) (Functor.Monoidal.εIso pbI).inv).symm
    rw [hu, Equiv.symm_apply_apply]
  have hSt := ConcreteCategory.congr_hom
    (toPresheafFiber_smallEtalePullbackStalkIsoMod_inv_comp_map i Λ z uTop W wFib)
    (unitPreX.app (op W) (1 : Λ))
  rw [hwInv, hInv] at hSt
  have hL : (Scheme.pointSmallEtale z).toPresheafFiber iW qFib
        (𝟙_ (Sheaf Z.smallEtaleTopology M)).obj
        (uTop.hom.app (op W) (unitPreX.app (op W) (1 : Λ))) =
      ((smallEtalePullbackStalkIsoMod i Λ z).inv.app (𝟙_ _) ≫
          (etaleStalk Λ z).map (Functor.Monoidal.εIso pbI).inv)
        ((Scheme.pointSmallEtale (z ≫ i)).toPresheafFiber W wFib
          (𝟙_ (Sheaf X.smallEtaleTopology M)).obj (unitPreX.app (op W) (1 : Λ))) :=
    (ConcreteCategory.comp_apply _ _ _).symm.trans <| hSt.symm.trans <|
      ConcreteCategory.comp_apply _ _ _
  refine hL.trans ?_
  rw [hFiberUnit X (z ≫ i) W wFib, hFiberUnit Z z iW qFib, Functor.Monoidal.εIso_inv,
    Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_hom]
  have hη := ConcreteCategory.congr_hom (etaleStalk_smallEtalePullback_η i Λ z) (1 : Λ)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hη; exact hη
/-- **Retraction neighborhood factorization**: for a retracted closed immersion $\pi \circ i =
\mathrm{id}_Z$ with open complement $j : U \hookrightarrow X$ and any $V \in Z_{\mathrm{ét}}$,
letting $W_V = \pi^* V$ and $U_V = W_V \times_X U \hookrightarrow W_V$, there exists a morphism
$\psi_V : \Lambda_{W_V, U_V} \to i_* \Lambda_V$ factoring the canonical map $\Lambda_{W_V, U_V}
\to \Lambda_{X, U} \cong i_* \Lambda_Z$ through $i_* (\Lambda_V \to \Lambda_Z)$. -/
theorem closedRetract_relFreeMod_factor {U Z X : Scheme.{u}} (i : Z ⟶ X) (j : U ⟶ X) (π : X ⟶ Z)
    [IsClosedImmersion i] [hj : IsOpenImmersion j] (hret : i ≫ π = 𝟙 Z)
    (hcompl : Set.range j = (Set.range i)ᶜ) (n : ℕ) [NeZero n] (V : Z.Etale) :
    let Λ := ZModLift.{u} n; let M := ModuleCat.{u} Λ
    let W_V : X.Etale := π.smallEtaleBaseChange.obj V
    let U_V_open : W_V.left.Opens := W_V.hom ⁻¹ᵁ j.opensRange
    let U_V : X.Etale := @Scheme.Etale.mk X _ (U_V_open.ι ≫ W_V.hom)
      (MorphismProperty.comp_mem @Etale _ _ inferInstance W_V.prop)
    let i_V : U_V ⟶ W_V := MorphismProperty.Over.homMk U_V_open.ι rfl
    let jEt : Scheme.Etale.mk j ⟶ Scheme.Etale.mk (𝟙 X) :=
      MorphismProperty.Over.homMk j (Category.comp_id j)
    let u_V : U_V ⟶ Scheme.Etale.mk j :=
      MorphismProperty.Over.homMk
        (@IsOpenImmersion.lift _ _ _ j (U_V_open.ι ≫ W_V.hom) hj fun _ ⟨y, hy⟩ ↦ hy ▸ y.2)
        (@IsOpenImmersion.lift_fac _ _ _ j (U_V_open.ι ≫ W_V.hom) hj _)
    let v_V : W_V ⟶ Scheme.Etale.mk (𝟙 X) := (Scheme.Etale.mkIdTerminal X).from W_V
    let a_V : (freeModuleYonedaSheafFunctor Z.smallEtaleTopology Λ).obj V ⟶
        𝟙_ (Sheaf Z.smallEtaleTopology M) :=
      (freeModuleYonedaSheafFunctor Z.smallEtaleTopology Λ).map
        ((Scheme.Etale.mkIdTerminal Z).from V) ≫ (etaleUnitIsoFreeTop Z Λ).inv
    ∃ ψ_V : relativeFreeModuleYonedaSheaf X.smallEtaleTopology Λ i_V ⟶
        (i.smallEtalePushforward M).obj
          ((freeModuleYonedaSheafFunctor Z.smallEtaleTopology Λ).obj V),
      ψ_V ≫ (i.smallEtalePushforward M).map a_V =
        relativeFreeModuleYonedaSheafMap X.smallEtaleTopology Λ i_V jEt u_V v_V
          ((Scheme.Etale.mkIdTerminal X).hom_ext _ _) ≫
        (closedPushforwardUnitIsoTrans i j hcompl n).inv := by
  intro Λ M W_V U_V_open U_V i_V jEt u_V v_V a_V
  let sX := X.smallEtaleTopology; let sZ := Z.smallEtaleTopology
  let FX := freeModuleYonedaSheafFunctor sX Λ; let FZ := freeModuleYonedaSheafFunctor sZ Λ
  let pfI := i.smallEtalePushforward M; let eRet := retractBaseChangeObjIso i π hret V
  let sV : (pfI.obj (FZ.obj V)).obj.obj (op W_V) :=
    (FZ.obj V).obj.map eRet.hom.op (freeModuleYonedaSheafSectionsEquiv sZ Λ V (FZ.obj V) (𝟙 _))
  let ψ₀ := (freeModuleYonedaSheafSectionsEquiv sX Λ W_V (pfI.obj (FZ.obj V))).symm sV
  have h0 : FX.map i_V ≫ ψ₀ = 0 := by
    apply (freeModuleYonedaSheafSectionsEquiv sX Λ U_V (pfI.obj (FZ.obj V))).injective
    rw [map_zero]
    have : IsEmpty (i.smallEtaleBaseChange.obj U_V).left := ⟨fun y ↦ by
      have hcomp := smallEtaleBaseChangeProj_comp_hom_local i U_V
      have hyU : (U_V_open.ι ≫ W_V.hom) (smallEtaleBaseChangeProj i U_V y) ∈ Set.range j :=
        (smallEtaleBaseChangeProj i U_V y).2
      rw [hcompl] at hyU
      exact hyU ⟨(i.smallEtaleBaseChange.obj U_V).hom y,
        (congrArg (fun φ : _ ⟶ X ↦ φ y) hcomp).symm⟩⟩
    exact (subsingleton_obj_of_isEmpty_smallEtale ((forgetModSheaf Z Λ).obj (FZ.obj V))
      (i.smallEtaleBaseChange.obj U_V)).elim _ _
  refine ⟨cokernel.desc (FX.map i_V) ψ₀ h0, ?_⟩
  apply (cancel_epi (cokernel.π (FX.map i_V))).mp
  rw [cokernel.π_desc_assoc, cokernel_π_relativeFreeModuleYonedaSheafMap_assoc,
    closedPushforwardUnitIsoTrans_inv_cokernel]
  apply (freeModuleYonedaSheafSectionsEquiv sX Λ W_V (pfI.obj (𝟙_ _))).injective
  let unitPreX : 𝟙_ (X.Etaleᵒᵖ ⥤ M) ⟶ (𝟙_ (Sheaf sX M)).obj :=
    toSheafify sX (𝟙_ _) ≫ (Functor.Monoidal.εIso (presheafToSheaf sX M)).inv.hom
  let unitPreZ : 𝟙_ (Z.Etaleᵒᵖ ⥤ M) ⟶ (𝟙_ (Sheaf sZ M)).obj :=
    toSheafify sZ (𝟙_ _) ≫ (Functor.Monoidal.εIso (presheafToSheaf sZ M)).inv.hom
  let uTop : 𝟙_ (Sheaf sX M) ⟶ pfI.obj (𝟙_ _) := (i.smallEtaleAdjunction M).unit.app (𝟙_ _) ≫
    pfI.map (Functor.Monoidal.εIso (i.smallEtalePullback M)).inv
  have hInvVal (S : Scheme.{u}) : freeModuleYonedaSheafSectionsEquiv S.smallEtaleTopology Λ
        (Scheme.Etale.mk (𝟙 S)) (𝟙_ (Sheaf S.smallEtaleTopology M)) (etaleUnitIsoFreeTop S Λ).inv =
      (toSheafify S.smallEtaleTopology (𝟙_ _) ≫
        (Functor.Monoidal.εIso (presheafToSheaf S.smallEtaleTopology M)).inv.hom).app
        (op (Scheme.Etale.mk (𝟙 S))) (1 : Λ) := LinearEquiv.apply_symm_apply _ _
  let iW := i.smallEtaleBaseChange.obj W_V
  let fzV := freeModuleYonedaSheafSectionsEquiv sZ Λ V (FZ.obj V) (𝟙 _)
  have hLHS : freeModuleYonedaSheafSectionsEquiv sX Λ W_V (pfI.obj (𝟙_ _)) (ψ₀ ≫ pfI.map a_V) =
      unitPreZ.app (op iW) (1 : Λ) := by
    rw [freeModuleYonedaSheafSectionsEquiv_naturality_right,
      show freeModuleYonedaSheafSectionsEquiv sX Λ W_V (pfI.obj (FZ.obj V)) ψ₀ = sV from
        LinearEquiv.apply_symm_apply _ _]
    change a_V.hom.app (op iW) ((FZ.obj V).obj.map eRet.hom.op fzV) = _
    have hnatA := ConcreteCategory.congr_hom (a_V.hom.naturality eRet.hom.op) fzV
    have haV : a_V.hom.app (op V) fzV = unitPreZ.app (op V) (1 : Λ) := by
      have h1 := freeModuleYonedaSheafSectionsEquiv_naturality_right sZ Λ (𝟙 (FZ.obj V)) a_V
      rw [Category.id_comp] at h1; rw [← h1]; dsimp only [a_V]
      rw [freeModuleYonedaSheafSectionsEquiv_naturality_left, hInvVal Z]
      exact (ConcreteCategory.congr_hom
        (unitPreZ.naturality ((Scheme.Etale.mkIdTerminal Z).from V).op) (1 : Λ)).symm
    rw [← ConcreteCategory.comp_apply, hnatA, ConcreteCategory.comp_apply, haV]
    exact (ConcreteCategory.congr_hom (unitPreZ.naturality eRet.hom.op) (1 : Λ)).symm
  have hRHS : freeModuleYonedaSheafSectionsEquiv sX Λ W_V (pfI.obj (𝟙_ _))
        (FX.map v_V ≫ (etaleUnitIsoFreeTop X Λ).inv ≫ uTop) =
      uTop.hom.app (op W_V) (unitPreX.app (op W_V) (1 : Λ)) := by
    rw [← Category.assoc, freeModuleYonedaSheafSectionsEquiv_naturality_right,
      freeModuleYonedaSheafSectionsEquiv_naturality_left, hInvVal X]
    have hnatX := ConcreteCategory.congr_hom (unitPreX.naturality v_V.op) (1 : Λ)
    exact congrArg (uTop.hom.app (op W_V)) hnatX.symm
  exact hLHS.trans ((closedUnitMap_app_unitPre i Λ W_V).symm.trans hRHS.symm)
end ClosedSupportUnitAndRetract
-- Concrete unconditional ground witness over `ℚ`
private theorem projPurityCup_rat_witness :
    IsIso (smallEtaleMuPullbackHom (projectiveLine.polynomialChartι ℚ 0) 2) :=
  isIso_smallEtaleMuPullbackHom_of_isOpenImmersion (projectiveLine.polynomialChartι ℚ 0) 2
    (isUnit_natCast_of_hom (projSpaceToSpec ℚ 2)
      (isUnitSpecOfField (isUnit_iff_ne_zero.mpr (by norm_num))))
end PaperLib
