/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import PaperLib.AlgebraicGeometry.Cohomology.ProjBundle.SpreadingOutEtale
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Injective
public import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import TauCeti.Algebra.Category.Grp.IsSheafFor
import TauCeti.Algebra.Homology.HomologySequenceLemmas
import TauCeti.CategoryTheory.Sites.EpiMono
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Exact
import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal

/-! # Filtered Limits of QCQS Small Étale Cohomology (SGA 4 Exposé VII §5.8)
Degenerate Čech acyclicity, compatible étale sheaf systems, and SGA 4 Exposé VII §5.8
(`colim_i H^q_ét(X_i, ℱ_i) ≅ H^q_ét(X, lim ℱ)` for cofiltered qcqs limits, pullbacks, `ℙ^{N-1}`). -/
public section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open Category (assoc id_comp comp_id)
open ConcreteCategory (congr_hom hom_ext)
open Sheaf (H)
open AddCommGrpCat (ofHom hom_ofHom)
open Set (range mem_univ mem_iUnion mem_iUnion₂)
open TopologicalSpace (Opens)
open Equiv (apply_symm_apply)
open Adjunction (homEquiv_id)
open ObjectProperty (homMk)
open ObjectProperty.FullSubcategory (comp_hom)
open NatTrans (comp_app)
open HomologicalComplex (comp_f exactAt_iff' singleObjXSelf)
open ShortComplex (ab_exact_iff ab_exact_iff_function_exact)
open Abelian.Ext (subsingleton_of_injective)
open Iso (inv_hom_id_assoc hom_inv_id_assoc hom_inv_id_app inv_hom_id_app
  hom_inv_id_app_assoc inv_hom_id_app_assoc)
open TauCeti (cokernelSequence_shortExact)
open TauCeti.CategoryTheory (cechAugmentation quasiIsoAt_cechAugmentation_zero_iff
  cechAugmentation_naturality cechAugmentation_f_zero_comp_π cechComplexFunctor_map_f_π
  shortExact_map_cechComplexFunctor exactAt_cechComplexFunctor_obj_of_injective)
universe u v
namespace PaperLib.EtaleCohomology
attribute [local instance low] AlgebraicGeometry.Scheme.instAbelianSheafEtaleSmallEtaleTopology
private abbrev Ab := AddCommGrpCat.{u}
private abbrev cA := @congrArg
private abbrev cH := @congr_hom
private abbrev pfCiA := @smallEtalePushforwardComp_inv_app_app
private abbrev pfEiA := @smallEtalePushforwardEq_inv_app_app
private abbrev pfIdA := @smallEtalePushforwardId_inv_app_app
private abbrev pET := @smallEtalePushforwardEq_hom_trans
private abbrev affπ := @isAffineHom_π_app
private abbrev etT (S : Scheme.{u}) := Scheme.smallEtaleTopology S
private abbrev EtSh (X : Scheme.{u}) := EtaleAbSheaf X
private abbrev sb {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtaleBaseChange
private abbrev sP {X Y : Scheme.{u}} (f : X ⟶ Y) := smallEtaleBaseChangeProj f
private abbrev sbP {X Y : Scheme.{u}} (f : X ⟶ Y) := smallEtaleBaseChangeIsoPullback f
private abbrev eF {X Y : Scheme.{u}} (f : X ⟶ Y) := smallEtalePushforward f AddCommGrpCat.{u}
private abbrev eB {X Y : Scheme.{u}} (f : X ⟶ Y) := smallEtalePullback AddCommGrpCat.{u} f
private abbrev eA {X Y : Scheme.{u}} (f : X ⟶ Y) := smallEtaleAdjunction AddCommGrpCat.{u} f
private abbrev bcI := @smallEtaleBaseChangeId
private abbrev bcC := @smallEtaleBaseChangeComp
private abbrev bcE := @smallEtaleBaseChangeEq
private abbrev pI := @smallEtalePushforwardId
private abbrev pC := @smallEtalePushforwardComp
private abbrev pE := @smallEtalePushforwardEq
private abbrev bI := @smallEtalePullbackId
private abbrev bC := @smallEtalePullbackComp
private abbrev bE := @smallEtalePullbackEq
private abbrev bCE {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (h : k = f ≫ g) :=
  (bcE h).trans (bcC f g)
private abbrev cF := @cechComplexFunctor
private abbrev hM := @smallEtaleHMap
private abbrev cbc := @coneBaseChangeIso
private abbrev uZ (G : Ab.{u}) := AddCommGrpCat.uliftZMultiplesAddEquiv G
private abbrev qcs (X : Scheme.{u}) := CompactSpace X ∧ QuasiSeparatedSpace X
private abbrev monoInj := @AddCommGrpCat.mono_iff_injective
private abbrev etFgt (X : Scheme.{u}) := Scheme.Etale.forget X ⋙ Over.forget X
private abbrev tTop := @isTerminalEtaleTop
private abbrev tBC := @isTerminalBaseChangeTop
private abbrev UL (m : ℕ) := ULift.{u} (Fin m)
private lemma piAb_ext {J : Type*} (G : J → Ab.{u}) [HasLimit (Discrete.functor G)]
    {x y : (∏ᶜ G : Ab.{u})} (h : ∀ j, Pi.π G j x = Pi.π G j y) : x = y :=
  (uZ (∏ᶜ G)).symm.injective <| Pi.hom_ext _ _ fun j ↦ (uZ (G j)).injective <| by
    change Pi.π G j (uZ (∏ᶜ G) ((uZ (∏ᶜ G)).symm x)) = Pi.π G j (uZ (∏ᶜ G) ((uZ (∏ᶜ G)).symm y))
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]; exact h j
private def piAb_mk {J : Type*} (G : J → Ab.{u}) [HasLimit (Discrete.functor G)]
    (s : ∀ j, G j) : (∏ᶜ G : Ab.{u}) := Pi.lift (fun j ↦ (uZ (G j)).symm (s j)) ⟨1⟩
private lemma piAb_mk_π {J : Type*} (G : J → Ab.{u}) [HasLimit (Discrete.functor G)]
    (s : ∀ j, G j) (j : J) : Pi.π G j (piAb_mk G s) = s j := by
  dsimp only [piAb_mk]; rw [← comp_apply, limit.lift_π]; exact (uZ (G j)).apply_symm_apply (s j)
section PrivSch
variable {X Y Z : Scheme.{u}}
private lemma qIso (e : X ⟶ Y) [IsIso e] [CompactSpace Y] [QuasiSeparatedSpace Y] : qcs X :=
  ⟨QuasiCompact.compactSpace_of_compactSpace e, quasiSeparatedSpace_of_quasiSeparated e⟩
private abbrev adjEq := @smallEtaleAdj_homEquiv_pullbackEq
private abbrev adjComp := @smallEtaleAdj_homEquiv_pullbackComp
private abbrev pES := @smallEtalePushforwardEq_inv_eq_symm
private abbrev heR := @Adjunction.homEquiv_naturality_right
private abbrev heL := @Adjunction.homEquiv_naturality_left
private lemma pEr (f : X ⟶ Y) (F : EtSh X) : (pE (rfl : f = f)).hom.app F = 𝟙 _ := by
  rw [← cancel_mono ((pE (rfl : f = f)).hom.app F), id_comp]; exact (pET rfl rfl F).symm
private lemma bEr (f : X ⟶ Y) (F : EtSh Y) : (bE (rfl : f = f)).hom.app F = 𝟙 _ :=
  ((eA f).homEquiv _ _).injective <| by
    rw [← comp_id ((bE (rfl : f = f)).hom.app F), adjEq rfl, pES, pEr, comp_id]
private lemma qcqsP (Z : EtaleQCQS X) : qcs Z.obj.left := (isQCQSEtale_iff Z.obj).mp Z.property
private abbrev qMk (Z : X.Etale) (h : qcs Z.left) : EtaleQCQS X := ⟨Z, (isQCQSEtale_iff Z).mpr h⟩
private abbrev qPb {U V W : EtaleQCQS X} (f : U ⟶ W) (g : V ⟶ W) := qMk (pullback f.hom g.hom) <| by
  obtain ⟨_, _⟩ := qcqsP U; obtain ⟨_, _⟩ := qcqsP V; have := (qcqsP W).2
  let e : (pullback f.hom g.hom).left ≅ pullback f.hom.left g.hom.left := PreservesPullback.iso
    (etFgt X) f.hom g.hom
  have := compactSpace_pullback_of_qcqs f.hom.left g.hom.left
  have := quasiSeparatedSpace_pullback_of_qcqs f.hom.left g.hom.left; exact qIso e.hom
private abbrev qTop (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X] := qMk (etaleTop X) <|
    by
  let g : etaleTop X ⟶ Scheme.Etale.mk (𝟙 X) := MorphismProperty.Over.homMk (etaleTop X).hom
    (comp_id _)
  let f : Scheme.Etale.mk (𝟙 X) ⟶ etaleTop X := (tTop X).from (Scheme.Etale.mk (𝟙 X))
  let e : etaleTop X ≅ Scheme.Etale.mk (𝟙 X) := ⟨g, f, (tTop X).hom_ext _ _,
    MorphismProperty.Over.Hom.ext ((Over.w (f ≫ g).hom).trans (comp_id _).symm)⟩
  exact @qIso _ X e.hom.left ((etFgt X).mapIso e).isIso_hom ‹_› ‹_›
private lemma pfNat {f : X ⟶ Y} {F : EtSh Y} {G : EtSh X} (α : F ⟶ (eF f).obj G) {U V : Y.Etale} (v
    : U ⟶ V) : F.obj.map v.op ≫ α.hom.app (op U) = α.hom.app (op V) ≫ G.obj.map ((sb f).map v).op :=
      α.hom.naturality v.op
private lemma shMap (F : EtSh X) {U V W : X.Etale} (f : U ⟶ V) (g : V ⟶ W) (s) :
    F.obj.map f.op (F.obj.map g.op s) = F.obj.map (f ≫ g).op s := by
      rw [op_comp, F.obj.map_comp, comp_apply]
private lemma shIH (F : EtSh X) {U V : X.Etale} (e : U ≅ V) (s) :
    F.obj.map e.inv.op (F.obj.map e.hom.op s) = s := by
      rw [shMap, Iso.inv_hom_id, op_id, F.obj.map_id, ConcreteCategory.id_apply]
private lemma shHI (F : EtSh X) {U V : X.Etale} (e : U ≅ V) (s) :
    F.obj.map e.hom.op (F.obj.map e.inv.op s) = s := by
      rw [shMap, Iso.hom_inv_id, op_id, F.obj.map_id, ConcreteCategory.id_apply]
private lemma pfCE_app {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (h : k = f ≫ g) (G : EtSh X) (U :
    Z.Etale) : (((pC f g).inv.app G ≫ (pE h).inv.app G).hom.app (op U) : G.obj.obj (op ((sb f).obj
    ((sb g).obj U))) ⟶ G.obj.obj (op ((sb k).obj U))) = G.obj.map ((bCE h).hom.app U).op :=
  (congrArg₂ (· ≫ ·) (pfCiA f g G (op U)) (pfEiA h G (op U))).trans (G.obj.map_comp _ _).symm
private abbrev qbc (f : X ⟶ Y) [IsAffineHom f] (Z : EtaleQCQS Y) : EtaleQCQS X :=
  qMk ((sb f).obj Z.obj) <| by
    have : CompactSpace ((𝟭 Scheme).obj Z.obj.left) := (qcqsP Z).1
    have : QuasiSeparatedSpace ((𝟭 Scheme).obj Z.obj.left) := (qcqsP Z).2
    have := (compact_qs_pullback_of_isAffineHom f Z.obj.hom).1
    have := (compact_qs_pullback_of_isAffineHom f Z.obj.hom).2; exact qIso (sbP f Z.obj).hom
/-! ### 1. Degenerate Čech Acyclicity on Étale Sites -/
private abbrev overSig {U W : X.Etale} (P : (Over U)ᵒᵖ ⥤ Ab.{u}) (g : W ⟶ U) :=
  Sigma.ι (fun k : W ⟶ U ↦ P.obj (op (Over.mk k))) g
private abbrev omk {U A B : X.Etale} {g₁ : A ⟶ U} {g₂ : B ⟶ U} (h : A ⟶ B)
    (w : h ≫ g₂ = g₁) : Over.mk g₁ ⟶ Over.mk g₂ := Over.homMk h w
private lemma over_sigma_eq {U W : X.Etale} (P : (Over U)ᵒᵖ ⥤ Ab.{u}) {g₁ g₂ : W ⟶ U} (h : g₁ = g₂)
    : P.map (omk (g₁ := g₁) (g₂ := g₂) (𝟙 W) (by simp [h])).op ≫ overSig P g₁ = overSig P g₂ := by
  subst h; rw [show omk (g₁ := g₁) (𝟙 W) (by simp) = 𝟙 _ by ext; rfl, op_id, P.map_id, id_comp]
private def extZ (U : X.Etale) : ((Over U)ᵒᵖ ⥤ Ab.{u}) ⥤ (X.Etaleᵒᵖ ⥤ Ab.{u}) where
  obj P := ⟨fun W ↦ ∐ fun g : W.unop ⟶ U ↦ P.obj (op (Over.mk g)),
    fun h ↦ Sigma.desc fun g ↦ P.map (omk h.unop rfl).op ≫ overSig P (h.unop ≫ g),
    fun _ ↦ Sigma.hom_ext _ _ fun g ↦ by
      simp only [Sigma.ι_comp_desc, comp_id, unop_id]; exact over_sigma_eq P (id_comp g),
    fun {W₃ W₂ W₁} h₁ h₂ ↦ Sigma.hom_ext _ _ fun g ↦ by
      simp only [Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, assoc, unop_comp]
      rw [show omk (g₂ := g) (h₂.unop ≫ h₁.unop) rfl = omk (g₁ := (h₂.unop ≫ h₁.unop) ≫ g)
          (g₂ := h₂.unop ≫ h₁.unop ≫ g) (𝟙 _) (by simp [assoc]) ≫ omk h₂.unop rfl ≫ omk h₁.unop rfl
            by
          ext; simp, op_comp, op_comp, P.map_comp, P.map_comp, assoc, assoc]
      congr 2; exact over_sigma_eq P (assoc _ _ _)⟩
  map α := ⟨fun _ ↦ Sigma.desc fun g ↦ α.app (op (Over.mk g)) ≫ overSig _ g,
    fun _ _ _ ↦ Sigma.hom_ext _ _ fun _ ↦ by simp [NatTrans.naturality_assoc]⟩
  map_id _ := NatTrans.ext (funext fun _ ↦ Sigma.hom_ext _ _ fun _ ↦ by simp)
  map_comp _ _ := NatTrans.ext (funext fun _ ↦ Sigma.hom_ext _ _ fun _ ↦ by simp)
private def extZAdj (U : X.Etale) :
    extZ U ⊣ (Functor.whiskeringLeft (Over U)ᵒᵖ X.Etaleᵒᵖ Ab.{u}).obj (Over.forget U).op :=
  Adjunction.mkOfHomEquiv ⟨fun P Q ↦ ⟨fun φ ↦ ⟨fun V ↦ overSig P V.unop.hom ≫ φ.app (op
    V.unop.left),
      fun {V₂ V₁} h ↦ by
        have hw : h.unop.left ≫ V₂.unop.hom = V₁.unop.hom := Over.w h.unop
        have he : (omk (g₂ := V₂.unop.hom) h.unop.left rfl : _ ⟶ V₂.unop) =
            omk (g₁ := h.unop.left ≫ V₂.unop.hom) (g₂ := V₁.unop.hom) (𝟙 _) (by simp [hw]) ≫ h.unop
              := by ext; simp
        have hL : P.map (omk (g₂ := V₂.unop.hom) h.unop.left rfl).op ≫ overSig P (h.unop.left ≫
          V₂.unop.hom) = P.map h ≫ overSig P V₁.unop.hom := by
              rw [he, op_comp, P.map_comp, assoc, over_sigma_eq P hw]; rfl
        exact (assoc _ _ _).symm.trans <| (cA (· ≫ φ.app (op V₁.unop.left)) hL.symm).trans <|
          (cA (· ≫ _) (Sigma.ι_comp_desc _ V₂.unop.hom).symm).trans <|
            (assoc _ _ _).trans <| (cA (_ ≫ ·) (φ.naturality h.unop.left.op)).trans (assoc _ _
              _).symm⟩,
    fun ψ ↦ ⟨fun W ↦ Sigma.desc fun g : W.unop ⟶ U ↦ ψ.app (op (Over.mk g)),
      fun {W₂ W₁} h ↦ Sigma.hom_ext _ _ fun g ↦ by
        dsimp [extZ]
        rw [Sigma.ι_comp_desc_assoc, assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc]
        exact ψ.naturality (omk (g₂ := g) h.unop rfl).op⟩,
    fun _ ↦ NatTrans.ext (funext fun _ ↦ Sigma.hom_ext _ _ fun g ↦ Sigma.ι_comp_desc _ g),
    fun _ ↦ NatTrans.ext (funext fun V ↦ by cases V with | op v => cases v with | mk _ _ h =>
      exact Sigma.ι_comp_desc _ h)⟩,
    fun f _ ↦ NatTrans.ext (funext fun _ ↦ Sigma.hom_ext _ _ fun g ↦ by
      change Sigma.ι _ g ≫ Sigma.desc _ = Sigma.ι _ g ≫ Sigma.desc _ ≫ Sigma.desc _
      rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, assoc, Sigma.ι_comp_desc]; rfl),
    fun _ _ ↦ NatTrans.ext (funext fun _ ↦ (assoc _ _ _).symm)⟩
private lemma presFL_extZ (U : X.Etale) : PreservesFiniteLimits (extZ U) :=
  ⟨fun J _ _ ↦ preservesLimitsOfShape_of_evaluation (extZ U) J fun W ↦
    preservesLimitsOfShape_of_natIso (NatIso.ofComponents (F := extZ U ⋙ (evaluation X.Etaleᵒᵖ
      Ab.{u}).obj W)
      (G := (Functor.whiskeringLeft (Discrete (W.unop ⟶ U)) (Over U)ᵒᵖ Ab.{u}).obj
        (Discrete.functor fun g ↦ op (Over.mk g)) ⋙ colim)
      (fun P ↦ HasColimit.isoOfNatIso (Discrete.compNatIsoDiscrete (fun g ↦ op (Over.mk g)) P).symm)
      (fun _ ↦ Sigma.hom_ext _ _ fun _ ↦ by simp [extZ, HasColimit.ι_isoOfNatIso_hom_assoc])).symm⟩
private lemma injOver (U : X.Etale) (E : EtSh X) [Injective E] : Injective (E.over U).obj :=
  have : Injective E.obj := (sheafificationAdjunction _ _).map_injective E inferInstance
  have := presFL_extZ U; (extZAdj U).map_injective E.obj inferInstance
private lemma qcqs_of_over_iso {U : X.Etale} {A B : Over U} (e : A ≅ B) [CompactSpace B.left.left]
    [QuasiSeparatedSpace B.left.left] : qcs A.left.left := by
  have : IsIso ((Over.forget U).map e.hom) := (Over.forget U).map_isIso e.hom
  have : IsIso e.hom.left.left := (etFgt X).map_isIso ((Over.forget U).map e.hom)
  exact qIso e.hom.left.left
private lemma qcqs_pi_over {U : X.Etale} [CompactSpace U.left] [QuasiSeparatedSpace U.left]
    {ι : Type*} (V : ι → Over U) (hV : ∀ a, qcs (V a).left.left)
    (n : ℕ) (a : Fin (n + 1) → ι) : qcs (∏ᶜ fun j : Fin (n + 1) ↦ V (a j)).left.left := by
  induction n with
  | zero =>
    have : Unique (Fin 1) := Fin.instUnique
    exact @qcqs_of_over_iso _ _ _ _ (productUniqueIso fun j : Fin 1 ↦ V (a j)) (hV _).1 (hV _).2
  | succ n ih =>
    let P := ∏ᶜ fun j : Fin (n + 1) ↦ V (a j.castSucc); obtain ⟨_, _⟩ := ih (fun j ↦ a j.castSucc)
    let Q := V (a (Fin.last (n + 1))); obtain ⟨_, _⟩ := hV (a (Fin.last (n + 1)))
    let pb : Over U := Over.mk (pullback.fst P.hom Q.hom ≫ P.hom)
    let qP : pb ⟶ P := Over.homMk (pullback.fst P.hom Q.hom) rfl
    let qQ : pb ⟶ Q := Over.homMk (pullback.snd P.hom Q.hom) pullback.condition.symm
    let cPb : Fan fun j : Fin (n + 2) ↦ V (a j) := Fan.mk pb fun j ↦ Fin.lastCases qQ (fun i ↦ qP ≫
      Pi.π (fun k : Fin (n + 1) ↦ V (a k.castSucc)) i) j
    have hcL : cPb.proj (Fin.last (n + 1)) = qQ := by
      dsimp only [cPb, Fan.proj, Fan.mk_π_app]; exact Fin.lastCases_last ..
    have hcC (i : Fin (n + 1)) : cPb.proj i.castSucc = qP ≫ Pi.π (fun k : Fin (n + 1) ↦ V (a
      k.castSucc)) i := by
      dsimp only [cPb, Fan.proj, Fan.mk_π_app]; exact Fin.lastCases_castSucc ..
    let fk (s : Fan fun j : Fin (n + 2) ↦ V (a j)) := Fan.mk s.pt fun k : Fin (n + 1) ↦ s.proj
      k.castSucc
    let hLim : IsLimit cPb := Fan.IsLimit.mk cPb
      (fun s ↦ Over.homMk (pullback.lift (Pi.lift fun i ↦ s.proj i.castSucc : s.pt ⟶ P).left (s.proj
        (Fin.last _)).left ((Over.w _).trans (Over.w _).symm))
        (by change pullback.lift _ _ _ ≫ pullback.fst P.hom Q.hom ≫ P.hom = _; rw
              [pullback.lift_fst_assoc]; exact Over.w _))
      (fun s j ↦ Fin.lastCases (by rw [hcL]; exact Over.OverMorphism.ext (pullback.lift_snd _ _ _))
        (fun i ↦ by rw [hcC i]; exact Over.OverMorphism.ext <| (pullback.lift_fst_assoc _ _ _
                      _).trans (cA CommaMorphism.left (limit.lift_π (fk s) ⟨i⟩))) j)
      (fun s m hm ↦ Over.OverMorphism.ext <| pullback.hom_ext ((cA CommaMorphism.left (Pi.hom_ext _
        _ fun i : Fin (n + 1) ↦ (assoc m qP _).trans <| ((hcC i ▸ hm i.castSucc) : m ≫ qP ≫ _ =
        _).trans (limit.lift_π (fk s) ⟨i⟩).symm)).trans (pullback.lift_fst _ _ _).symm) ((cA
        CommaMorphism.left ((hcL ▸ hm (Fin.last _)) : m ≫ qQ = _)).trans (pullback.lift_snd _ _
        _).symm))
    have hpb := qcqsP (qPb (U := qMk P.left ⟨‹_›, ‹_›⟩) (V := qMk Q.left ⟨‹_›, ‹_›⟩) (W := qMk U
      ⟨‹_›, ‹_›⟩) (homMk P.hom) (homMk Q.hom))
    have : CompactSpace cPb.pt.left.left := hpb.1
    have : QuasiSeparatedSpace cPb.pt.left.left := hpb.2
    exact qcqs_of_over_iso ((limit.isLimit _).conePointUniqueUpToIso hLim)
private abbrev aug0 {U : X.Etale} {m : ℕ} (V : UL m → Over U) (F : EtSh X) :=
  (singleObjXSelf _ 0 _).inv ≫ (cechAugmentation V (Over.mkIdTerminal (X := U)) (F.over U).obj).f 0
private lemma aug0_d {U : X.Etale} {m : ℕ} (V : UL m → Over U) (F : EtSh X) :
    aug0 V F ≫ ((cF V).obj (F.over U).obj).d 0 1 = 0 :=
  (assoc _ _ _).trans <| (cA (_ ≫ ·) ((cechAugmentation V (Over.mkIdTerminal (X := U))
    (F.over U).obj).comm 0 1)).trans (by
      simp only [CochainComplex.single₀_obj_zero, CochainComplex.single₀ObjXSelf, Iso.refl_inv,
        HomologicalComplex.single_obj_d, id_comp]; exact Limits.zero_comp)
private lemma aug0_ex {U : X.Etale} {m : ℕ} (V : UL m → Over U) (hVcov : ⋃ a, range (V a).hom.left =
    Set.univ) (F : EtSh X) : Function.Injective (aug0 V F) ∧ ∀ x : ((cF V).obj (F.over U).obj).X 0,
    ((cF V).obj (F.over U).obj).d 0 1 x = 0 → ∃ y : (F.over U).obj.obj (op (Over.mk (𝟙 U))), aug0 V
    F y = x := by
  let hT := Over.mkIdTerminal (X := U); let C := (cF V).obj (F.over U).obj
  have hcov : Sieve.ofArrows V (fun a ↦ hT.from (V a)) ∈ (etT X).over U (Over.mk (𝟙 U)) :=
    (Scheme.mem_over_smallEtaleTopology_iff _).mpr fun x ↦ by
      obtain ⟨a, y, hy⟩ := mem_iUnion.mp (hVcov.symm ▸ mem_univ x)
      refine ⟨V a, hT.from (V a), y, ⟨V a, 𝟙 _, hT.from (V a), ⟨a⟩, id_comp _⟩, ?_⟩
      rwa [show (hT.from _).left = (V a).hom from (comp_id _).symm.trans (Over.w (hT.from _))]
  have hqi : QuasiIsoAt (cechAugmentation V hT (F.over U).obj) 0 :=
    (quasiIsoAt_cechAugmentation_zero_iff V hT (F.over U).obj).2 fun E ↦
      (Presieve.isSheafFor_iff_generate _).2 ((F.over U).property E.unop _ hcov)
  let sc := C.sc' 0 0 1; let l := sc.liftCycles (aug0 V F) (aug0_d V F)
  have : IsIso l := (ShortComplex.quasiIso_iff_isIso_liftCycles _ rfl rfl rfl).1
    ((CochainComplex.quasiIsoAt₀_iff _).1 hqi)
  have hfac : aug0 V F = l ≫ sc.iCycles := (sc.liftCycles_i (aug0 V F) (aug0_d V F)).symm
  refine ⟨(monoInj (aug0 V F)).1 (by rw [hfac]; exact mono_comp _ _), fun x hx ↦ ?_⟩
  have hxm : (uZ _).symm x ≫ C.d 0 1 = 0 := (uZ _).injective <| by
    change C.d 0 1 (uZ _ ((uZ _).symm x)) = 0; rw [AddEquiv.apply_symm_apply, hx]
  have hc : (sc.liftCycles ((uZ _).symm x) hxm ≫ inv l) ≫ aug0 V F = (uZ _).symm x := by
    rw [assoc, hfac, IsIso.inv_hom_id_assoc, sc.liftCycles_i]; rfl
  exact ⟨(sc.liftCycles ((uZ _).symm x) hxm ≫ inv l) ⟨1⟩, (cA (fun m : AddCommGrpCat.of (ULift.{u}
    ℤ) ⟶ _ ↦ m ⟨1⟩) hc).trans (AddEquiv.apply_symm_apply (uZ _) x)⟩
private abbrev ovF (U : X.Etale) : EtSh X ⥤ ((Over U)ᵒᵖ ⥤ Ab.{u}) :=
  sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj (Over.forget U).op
private lemma subsing_H'1 (P : X.Etale → Prop) (Cov : ∀ {U : X.Etale} {m : ℕ}, (UL m → Over U) →
    Prop) (hRef : ∀ U, P U → ∀ {R : Sieve U}, R ∈ etT X U → ∃ (m : ℕ) (V : UL m → Over U), Cov V ∧
    (⋃ a, range (V a).hom.left = Set.univ) ∧ ∀ a, R (V a).hom) (I : EtSh X) (hI : ∀ U, P U → ∀ (m :
    ℕ) (V : UL m → Over U), Cov V → ((cF V).obj (I.over U).obj).ExactAt 1) (U : X.Etale) (hPU : P U)
    : Subsingleton (I.H' 1 U) := by
  let S := ShortComplex.cokernelSequence (Injective.ι I)
  have hS : S.ShortExact := cokernelSequence_shortExact (Injective.ι I)
  refine Sheaf.H'.subsingleton_X₁_one hS U (fun s ↦ ?_) (subsingleton_of_injective _ _ _)
  have hloc := (Sheaf.isLocallySurjective_iff_epi' (φ := S.g)).2 hS.epi_g
  obtain ⟨m, V, hVcov_p, hVcov, hVmem⟩ := hRef U hPU (hloc.imageSieve_mem s)
  choose e he using hVmem; let hT := Over.mkIdTerminal (X := U); let ov := ovF U
  let C := cF (A := Ab.{u}) V
  let C1 := C.obj (ov.obj S.X₁); let C2 := C.obj (ov.obj S.X₂); let C3 := C.obj (ov.obj S.X₃)
  let mf := C.map (ov.map S.f); let mg := C.map (ov.map S.g)
  have ha : aug0 V S.X₂ ≫ mg.f 0 = S.g.hom.app (op U) ≫ aug0 V S.X₃ :=
    (assoc _ _ _).trans <| (cA (_ ≫ ·) (cA (fun m ↦ m.f 0) (cechAugmentation_naturality V hT
      (S.X₂.over U).obj (ov.map S.g)))).trans
      (by simp only [aug0, CochainComplex.single₀_obj_zero, CochainComplex.single₀ObjXSelf,
            Iso.refl_inv, comp_f,
            CochainComplex.single₀_map_f_zero, id_comp]; exact (id_comp _).symm)
  let PV (a : Fin 1 → UL m) := ∏ᶜ fun j : Fin 1 ↦ V (a j)
  let F₂ (a) := (ov.obj S.X₂).obj (op (PV a)); let F₃ (a) := (ov.obj S.X₃).obj (op (PV a))
  let e₀ : C2.X 0 := piAb_mk F₂ fun a ↦ S.X₂.obj.map (Pi.π (fun j : Fin 1 ↦ V (a j)) 0).left.op (e
    (a 0))
  have hπe₀ : mg.f 0 e₀ = aug0 V S.X₃ s := piAb_ext F₃ fun a ↦ by
    refine (cH (cechComplexFunctor_map_f_π V (ov.obj S.X₂) (ov.map S.g) 0 a) e₀).trans ?_
    change S.g.hom.app (op (PV a).left) (Pi.π F₂ a e₀) = _
    rw [piAb_mk_π F₂ _ a, ← comp_apply, S.g.hom.naturality, comp_apply, show S.g.hom.app (op (V (a
      0)).left) (e (a 0)) = S.X₃.obj.map (V (a 0)).hom.op s from he (a 0), ← comp_apply,
      ← S.X₃.obj.map_comp, ← op_comp, show (Pi.π (fun j : Fin 1 ↦ V (a j)) 0).left ≫ (V (a 0)).hom =
      (hT.from (PV a)).left from (Over.w _).trans ((comp_id _).symm.trans (Over.w (hT.from
      _))).symm]
    exact (cH ((assoc _ _ _).trans <| (cA (_ ≫ ·) (cechAugmentation_f_zero_comp_π V hT (S.X₃.over
      U).obj a)).trans (id_comp _)) s).symm
  have hπd : mg.f 1 (C2.d 0 1 e₀) = 0 := (cH (mg.comm 0 1) e₀).symm.trans <| (cA (C3.d 0 1)
    hπe₀).trans <| (comp_apply (aug0 V S.X₃) (C3.d 0 1) s).symm.trans (cH (aug0_d V S.X₃) s)
  obtain ⟨(z₁ : C1.X 1), hz₁⟩ := ((ab_exact_iff_function_exact _).1
    (hS.exact.map_of_mono_of_preservesKernel (ov ⋙ C ⋙ HomologicalComplex.eval _ _ 1) inferInstance
      inferInstance) _).1 hπd
  have hdz₁ : C1.d 1 2 z₁ = 0 := (monoInj _).1 (Functor.map_mono (ov ⋙ C ⋙ HomologicalComplex.eval _
    _ 2) S.f) <| (cA (fun m ↦ m z₁) (mf.comm 1 2)).symm.trans <| (cA (C2.d 1 2) hz₁).trans <|
    (by rw [← comp_apply, C2.d_comp_d]; rfl : C2.d 1 2 (C2.d 0 1 e₀) = 0).trans (map_zero _).symm
  obtain ⟨(b₀ : C1.X 0), hb₀⟩ := ((ab_exact_iff_function_exact _).1 ((exactAt_iff' C1 0 1 2
    (by simp) (by simp)).mp (hI U hPU m V hVcov_p)) z₁).1 hdz₁
  obtain ⟨eU, heU⟩ := (aug0_ex V hVcov S.X₂).2 (e₀ - mf.f 0 b₀) <| (map_sub _ _ _).trans <| (cA (_ -
    ·) ((cA (fun m ↦ m b₀) (mf.comm 0 1)).trans <| (cA (mf.f 1) hb₀).trans hz₁)).trans (sub_self _)
  refine ⟨eU, (aug0_ex V hVcov S.X₃).1 <| (cH ha eU).symm.trans ?_⟩
  have h0 : mf.f 0 ≫ mg.f 0 = 0 := by rw [← comp_f, ← C.map_comp, ← ov.map_comp, S.zero,
                                        ov.map_zero, C.map_zero]; rfl
  exact (comp_apply _ _ eU).trans <| (cA (mg.f 0) heU).trans <| (map_sub _ _ _).trans <|
    (congrArg₂ (· - ·) hπe₀ ((comp_apply _ _ b₀).symm.trans (cH h0 b₀))).trans (sub_zero _)
end PrivSch
/-- **Degenerate Čech acyclicity (Cartan's criterion on a basis of the small étale site).**
Exact positive-degree Čech complexes on a basis `(P, Cov)` imply `H^{q+1}(U, I) = 0` for `P U`. -/
theorem subsingleton_H'_of_cech_exact {X : Scheme.{u}} (P : X.Etale → Prop) (Cov : ∀ {U : X.Etale}
    {m : ℕ}, (ULift.{u} (Fin m) → Over U) → Prop) (hRef : ∀ (U : X.Etale), P U → ∀ {R : Sieve U}, R
    ∈ Scheme.smallEtaleTopology X U → ∃ (m : ℕ) (V : ULift.{u} (Fin m) → Over U), Cov V ∧ (⋃ a,
    range (V a).hom.left = Set.univ) ∧ ∀ a, R (V a).hom) (hProd : ∀ (U : X.Etale), P U → ∀ {m : ℕ}
    (V : ULift.{u} (Fin m) → Over U), Cov V → ∀ (k : ℕ) (a : Fin (k + 1) → ULift.{u} (Fin m)), P (∏ᶜ
    fun j ↦ V (a j)).left) (I : EtaleAbSheaf X) (hI : ∀ (U : X.Etale), P U → ∀ (m : ℕ) (V :
    ULift.{u} (Fin m) → Over U), Cov V → ∀ n : ℕ, ((cechComplexFunctor V).obj (I.over
    U).obj).ExactAt (n + 1)) : ∀ (q : ℕ) (U : X.Etale), P U → Subsingleton (I.H' (q + 1) U) := by
  intro q; induction q generalizing I with
  | zero => exact fun U hPU ↦ subsing_H'1 P Cov hRef I (fun W hW m V hV ↦ hI W hW m V hV 0) U hPU
  | succ q ih =>
    intro U hPU; let S := ShortComplex.cokernelSequence (Injective.ι I)
    have hS : S.ShortExact := cokernelSequence_shortExact (Injective.ι I)
    refine Sheaf.H'.subsingleton_X₁ hS U (q + 1) (ih S.X₃ (fun W hW m V hV n ↦ ?_) U hPU)
      (subsingleton_of_injective _ _ _)
    have hSC : ((S.map (ovF W)).map (cF V)).ShortExact := shortExact_map_cechComplexFunctor V (S.map
      (ovF W)) fun k a ↦ Sheaf.H'.shortExact_map_sheafSections hS (∏ᶜ fun j ↦ V (a j)).left
      (subsing_H'1 P Cov hRef I (fun W' hW' m V hV ↦ hI W' hW' m V hV 0) _ (hProd W hW V hV k a))
    have hE : ((cF V).obj ((Injective.under I).over W).obj).ExactAt (n + 1) := by
      have := injOver W (Injective.under I); exact exactAt_cechComplexFunctor_obj_of_injective V _ n
    exact (ShortComplex.exact_iff_isZero_homology _).mpr (ShortComplex.Exact.isZero_X₂
      (hSC.homology_exact₃ (n + 1) (n + 2) rfl) (hE.isZero_homology.eq_of_src _ _)
      ((hI W hW m V hV (n + 1)).isZero_homology.eq_of_tgt _ _))
/-! ### 2. Compatible Étale Sheaf Systems and Filtered Limit Cohomology Diagrams -/
/-- A compatible family of abelian étale sheaves along `D : I ⥤ Scheme`, given by sheaves `ℱ_i`
on `D.obj i` and compatible transition morphisms `ℱ_j ⟶ (D.map f)_* ℱ_i`. -/
structure CompatibleEtaleSheaf {I : Type u} [SmallCategory I] (D : I ⥤ Scheme.{u}) where
  /-- The abelian étale sheaf on `D.obj i`. -/
  sheaf (i : I) : Sheaf (Scheme.smallEtaleTopology (D.obj i)) AddCommGrpCat.{u}
  /-- The transition morphism `ℱ_j ⟶ (D.map f)_* ℱ_i` for `f : i ⟶ j`. -/
  map {i j : I} (f : i ⟶ j) :
    sheaf j ⟶ (smallEtalePushforward (D.map f) AddCommGrpCat.{u}).obj (sheaf i)
  /-- Compatibility with identity morphisms. -/
  map_id (i : I) :
    map (𝟙 i) = (smallEtalePushforwardId (D.obj i)).inv.app (sheaf i) ≫
      (smallEtalePushforwardEq (D.map_id i).symm).hom.app (sheaf i)
  /-- Compatibility with composition of morphisms. -/
  map_comp {i j k : I} (f : i ⟶ j) (g : j ⟶ k) :
    map (f ≫ g) = map g ≫ (smallEtalePushforward (D.map g) AddCommGrpCat.{u}).map (map f) ≫
      (smallEtalePushforwardComp (D.map f) (D.map g)).inv.app (sheaf i) ≫
      (smallEtalePushforwardEq (D.map_comp f g).symm).hom.app (sheaf i)
/-- A morphism between compatible families of abelian étale sheaves on `D`. -/
@[ext] structure CompatibleEtaleSheaf.Hom {I : Type u} [SmallCategory I] {D : I ⥤ Scheme.{u}}
    (ℱ 𝒢 : CompatibleEtaleSheaf D) where
  /-- Component at each index `i : I`. -/
  app (i : I) : ℱ.sheaf i ⟶ 𝒢.sheaf i
  /-- Naturality with respect to transition maps. -/
  naturality {i j : I} (f : i ⟶ j) :
    ℱ.map f ≫ (smallEtalePushforward (D.map f) AddCommGrpCat.{u}).map (app i) = app j ≫ 𝒢.map f
private abbrev CS := @CompatibleEtaleSheaf
private abbrev tM {I : Type u} [SmallCategory I] {D : I ⥤ Scheme.{u}} (ℱ : CS D) {i j : I} (f : i ⟶
    j) : (eB (D.map f)).obj (ℱ.sheaf j) ⟶ ℱ.sheaf i := ((eA (D.map f)).homEquiv _ _).symm (ℱ.map f)
private lemma tM_nat {I : Type u} [SmallCategory I] {D : I ⥤ Scheme.{u}} {ℱ 𝒢 : CS D} (φ : ℱ.Hom 𝒢)
    {i j : I} (f : i ⟶ j) : tM ℱ f ≫ φ.app i = (eB (D.map f)).map (φ.app j) ≫ tM 𝒢 f :=
  ((eA (D.map f)).homEquiv _ _).injective <| by
    rw [heL, heR, apply_symm_apply, apply_symm_apply]; exact φ.naturality f
private lemma cHE_app {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F₁ : C ⥤ D} {G₁ : D ⥤ C} {F₂ : D ⥤ E} {G₂ : E ⥤ D} (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂)
    {X : C} {Y : E} (f : F₂.obj (F₁.obj X) ⟶ Y) : (adj₁.comp adj₂).homEquiv X Y f =
      adj₁.homEquiv X (G₂.obj Y) (adj₂.homEquiv (F₁.obj X) Y f) := by
  simp [Adjunction.homEquiv_apply, Adjunction.comp]
private lemma hE_map {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    {X Y : C} (f : X ⟶ Y) : adj.homEquiv X (F.obj Y) (F.map f) = f ≫ adj.unit.app Y := by
  rw [← comp_id (F.map f), heL, homEquiv_id]
private lemma pf_coh_id {X Y : Scheme.{u}} (p : X ⟶ Y) (d : Y ⟶ Y) (hd : d = 𝟙 Y)
    (hp : p ≫ d = p) (F : EtSh X) : (pI Y).inv.app ((eF p).obj F) ≫
      (pE hd.symm).hom.app ((eF p).obj F) ≫ (pC p d).inv.app F ≫ (pE hp.symm).inv.app F = 𝟙 _ := by
  subst hd; refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦ ?_))
  have heq : ((bcE hp.symm).hom.app U.unop ≫ (bcC p (𝟙 Y)).hom.app U.unop) ≫ (sb p).map ((bcI
    Y).hom.app U.unop) = 𝟙 _ := smallEtaleBaseChange_hom_ext p <| (assoc _ _ _).trans <| (cA (_ ≫ ·)
    ((assoc _ _ _).trans <| (cA (_ ≫ ·) ((smallEtaleBaseChange_map_proj p _).trans (cA (_ ≫ ·)
    (smallEtaleBaseChangeId_hom_left Y U.unop)))).trans (smallEtaleBaseChangeComp_hom_proj p (𝟙 Y)
    U.unop))).trans <| (smallEtaleBaseChangeEq_hom_proj hp.symm U.unop).trans (id_comp _).symm
  simp only [comp_hom, comp_app, pEr (𝟙 Y), id_comp, pfIdA ((eF p).obj F) U,
    pfCiA p (𝟙 Y) F U, pfEiA hp.symm F U]
  exact ((cA (_ ≫ ·) (F.obj.map_comp _ _).symm).trans (F.obj.map_comp _ _).symm).trans <|
    (cA F.obj.map (cA Quiver.Hom.op heq)).trans (F.obj.map_id _)
private lemma pf_coh_idl {X Y : Scheme.{u}} (e : X ⟶ X) (p : X ⟶ Y) (he : e = 𝟙 X)
    (h : e ≫ p = p) (G : EtSh X) : (eF p).map ((pI X).inv.app G ≫ (pE he.symm).hom.app G) ≫
      (pC e p).inv.app G ≫ (pE h).hom.app G = 𝟙 _ := by
  subst he; refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦ ?_))
  have heq : (bcE h.symm).hom.app U.unop ≫ (bcC (𝟙 X) p).hom.app U.unop ≫ (bcI X).hom.app ((sb
    p).obj U.unop) = 𝟙 _ := smallEtaleBaseChange_hom_ext p <| (assoc _ _ _).trans <| (cA (_ ≫ ·)
    ((cA (_ ≫ ·) (cA (· ≫ sP p U.unop) (smallEtaleBaseChangeId_hom_left X ((sb p).obj
    U.unop)))).trans (smallEtaleBaseChangeComp_hom_proj (𝟙 X) p U.unop))).trans <|
    (smallEtaleBaseChangeEq_hom_proj h.symm U.unop).trans (id_comp _).symm
  rw [pEr (𝟙 X), comp_id]
  simp only [comp_hom, comp_app, show ((eF p).map ((pI X).inv.app G)).hom.app U = G.obj.map ((bcI
    X).hom.app ((sb p).obj U.unop)).op from pfIdA G (op ((sb p).obj U.unop)), pfCiA (𝟙 X) p G U,
    ← pES h.symm G, pfEiA h.symm G U]
  exact ((cA (_ ≫ ·) (G.obj.map_comp _ _).symm).trans (G.obj.map_comp _ _).symm).trans <|
    (cA G.obj.map (cA Quiver.Hom.op heq)).trans (G.obj.map_id _)
private lemma pfi_coh_id {X Y : Scheme.{u}} (p : X ⟶ Y) (d : Y ⟶ Y) (hd : d = 𝟙 Y)
    (hp : p ≫ d = p) (F : EtSh X) : (pE hp.symm).hom.app F ≫ (pC p d).hom.app F =
      (pI Y).inv.app ((eF p).obj F) ≫ (pE hd.symm).hom.app ((eF p).obj F) := by
  have h := cA (· ≫ (pE hp.symm).hom.app F ≫ (pC p d).hom.app F) (pf_coh_id p d hd hp F)
  simp only [assoc, inv_hom_id_app_assoc, inv_hom_id_app, id_comp] at h; exact h.symm
private lemma pfi_coh_comp {W X Y Z : Scheme.{u}} (a : W ⟶ X) (b : W ⟶ Y) (c : W ⟶ Z) (f : X ⟶ Y) (g
    : Y ⟶ Z) (fg : X ⟶ Z) (hfg : fg = f ≫ g) (hf : a ≫ f = b) (hg : b ≫ g = c) (hp : a ≫ fg = c) (F
    : EtSh W) : (pE hp.symm).hom.app F ≫ (pC a fg).hom.app F = (pE hg.symm).hom.app F ≫ (pC b
    g).hom.app F ≫ (eF g).map ((pE hf.symm).hom.app F ≫ (pC a f).hom.app F) ≫ (pC f g).inv.app _ ≫
    (pE hfg.symm).hom.app _ := by
  have h := cA (fun α ↦ (pE hg.symm).hom.app F ≫ (pC b g).hom.app F ≫ (eF g).map ((pE
    hf.symm).hom.app F ≫ (pC a f).hom.app F) ≫ α ≫ (pE hp.symm).hom.app F ≫ (pC a fg).hom.app F)
    (smallEtalePushforward_coherence_comp a b c f g fg hfg hf hg hp F)
  simp only [assoc, inv_hom_id_app_assoc, inv_hom_id_app] at h
  have hL : ((pE hf.symm).hom.app F ≫ (pC a f).hom.app F) ≫ (pC a f).inv.app F ≫ (pE
    hf.symm).inv.app F = 𝟙 _ := by
    rw [assoc, hom_inv_id_app_assoc, hom_inv_id_app]
  rw [← (eF g).map_comp_assoc, hL, (eF g).map_id, id_comp, hom_inv_id_app_assoc,
    hom_inv_id_app_assoc] at h; exact h.symm
/-- The filtered diagram `i ↦ (c.π.app i)^* ℱ_i` of abelian étale sheaves on `c.pt`. -/
def limitEtaleSheafDiagram {I : Type u} [SmallCategory I] {D : I ⥤ Scheme.{u}} (c : Cone D) (ℱ :
    CompatibleEtaleSheaf D) : Iᵒᵖ ⥤ Sheaf (Scheme.smallEtaleTopology c.pt) AddCommGrpCat.{u} :=
  ⟨fun i ↦ (eB (c.π.app i.unop)).obj (ℱ.sheaf i.unop),
   fun {j i} f ↦ (bE (c.w f.unop).symm).hom.app (ℱ.sheaf j.unop) ≫ (bC (c.π.app i.unop) (D.map
     f.unop)).hom.app (ℱ.sheaf j.unop) ≫ (eB (c.π.app i.unop)).map (tM ℱ f.unop),
   fun i ↦ by
    simp only [unop_id]; let π := c.π.app i.unop; apply ((eA π).homEquiv _ _).injective
    rw [adjEq, adjComp, cHE_app, hE_map, heR, apply_symm_apply, ℱ.map_id i.unop, assoc, assoc,
      assoc, ← (pE (D.map_id i.unop).symm).hom.naturality_assoc, ← (pI (D.obj
        i.unop)).inv.naturality_assoc,
      pf_coh_id π (D.map (𝟙 i.unop)) (D.map_id i.unop) (c.w (𝟙 i.unop)), comp_id, homEquiv_id]; rfl,
   fun {k j i} g f ↦ by
    simp only [unop_comp]; let π (x : I) := c.π.app x
    apply ((eA (π k.unop)).homEquiv _ _).injective
    have hstep (a b : I) (e : a ⟶ b) (G : EtSh c.pt) (ψ : (eB (π a)).obj (ℱ.sheaf a) ⟶ G) : (eA (π
      b)).homEquiv _ G (((bE (c.w e).symm).hom.app _ ≫ (bC (π a) (D.map e)).hom.app _ ≫ (eB (π
      a)).map (tM ℱ e)) ≫ ψ) = ℱ.map e ≫ (eF (D.map e)).map ((eA (π a)).homEquiv _ G ψ) ≫ (pC (π a)
      (D.map e)).inv.app G ≫ (pE (c.w e).symm).inv.app G := by
      rw [assoc, adjEq, assoc, adjComp, assoc, cHE_app, heL, heR, apply_symm_apply, assoc]
    have hL := hstep i.unop k.unop (f.unop ≫ g.unop) _ (𝟙 _)
    have hR₂ := hstep i.unop j.unop f.unop _ (𝟙 _)
    rw [comp_id, homEquiv_id] at hL hR₂; change (eA (π k.unop)).homEquiv _ _ _ = _
    rw [hL, hstep j.unop k.unop g.unop, hR₂, ℱ.map_comp f.unop g.unop]
    simp only [assoc, Functor.map_comp]; congr 1; congr 1
    rw [← (pE (D.map_comp f.unop g.unop).symm).hom.naturality_assoc,
      ← (pC (D.map f.unop) (D.map g.unop)).inv.naturality_assoc]
    exact cA (_ ≫ ·) (smallEtalePushforward_coherence_comp (π i.unop) (π j.unop) (π k.unop)
      (D.map f.unop) (D.map g.unop) (D.map (f.unop ≫ g.unop)) (D.map_comp f.unop g.unop)
      (c.w f.unop) (c.w g.unop) (c.w (f.unop ≫ g.unop)) _)⟩
/-- The limit abelian étale sheaf `colim_i (c.π.app i)^* ℱ_i` on `c.pt`. -/
def limitEtaleSheaf {I : Type u} [SmallCategory I] {D : I ⥤ Scheme.{u}}
    (c : Cone D) (ℱ : CompatibleEtaleSheaf D) :
    Sheaf (Scheme.smallEtaleTopology c.pt) AddCommGrpCat.{u} := colimit (limitEtaleSheafDiagram c ℱ)
/-- The morphism of diagrams `limitEtaleSheafDiagram c ℱ ⟶ limitEtaleSheafDiagram c 𝒢`. -/
def limitEtaleSheafDiagramMap {I : Type u} [SmallCategory I] {D : I ⥤ Scheme.{u}}
    (c : Cone D) {ℱ 𝒢 : CompatibleEtaleSheaf D} (φ : ℱ.Hom 𝒢) :
    limitEtaleSheafDiagram c ℱ ⟶ limitEtaleSheafDiagram c 𝒢 :=
  ⟨fun i ↦ (eB (c.π.app i.unop)).map (φ.app i.unop), fun {j i} f ↦ by
    let πj := c.π.app j.unop; let πi := c.π.app i.unop; apply ((eA πj).homEquiv _ _).injective
    change (eA πj).homEquiv _ _ (((bE (c.w f.unop).symm).hom.app _ ≫ (bC πi (D.map f.unop)).hom.app
      _ ≫ (eB πi).map (tM ℱ f.unop)) ≫ (eB πi).map (φ.app i.unop)) = (eA πj).homEquiv _ _ ((eB
      πj).map (φ.app j.unop) ≫ (bE (c.w f.unop).symm).hom.app _ ≫ (bC πi (D.map f.unop)).hom.app _ ≫
      (eB πi).map (tM 𝒢 f.unop))
    rw [assoc, assoc, adjEq, adjComp, heL, adjEq, adjComp, cHE_app, cHE_app, ← Functor.map_comp,
      hE_map, hE_map, assoc, heR, heR, heR, apply_symm_apply, apply_symm_apply, φ.naturality]
    simp only [assoc]⟩
/-- The induced morphism `limitEtaleSheaf c ℱ ⟶ limitEtaleSheaf c 𝒢`. -/
def limitEtaleSheafMap {I : Type u} [SmallCategory I] {D : I ⥤ Scheme.{u}}
    (c : Cone D) {ℱ 𝒢 : CompatibleEtaleSheaf D} (φ : ℱ.Hom 𝒢) :
    limitEtaleSheaf c ℱ ⟶ limitEtaleSheaf c 𝒢 := colimMap (limitEtaleSheafDiagramMap c φ)
private abbrev lD := @limitEtaleSheafDiagram
private abbrev lS := @limitEtaleSheaf
private abbrev lDM := @limitEtaleSheafDiagramMap
private abbrev lM := @limitEtaleSheafMap
/-- The filtered diagram `i ↦ H^q_ét(D.obj i, ℱ_i)` of étale cohomology groups. -/
@[expose] def etaleCohomologyDiagram {I : Type u} [SmallCategory I] (D : I ⥤ Scheme.{u})
    (ℱ : CompatibleEtaleSheaf D) (q : ℕ) : Iᵒᵖ ⥤ AddCommGrpCat.{u} :=
  ⟨fun i ↦ AddCommGrpCat.of (H (ℱ.sheaf i.unop) q),
   fun {j _} f ↦ smallEtaleHMap (D.map f.unop) (ℱ.sheaf j.unop) q ≫
     ofHom (H.map (((smallEtaleAdjunction _ (D.map f.unop)).homEquiv _ _).symm (ℱ.map f.unop)) q),
   fun i ↦ by
    simp only [unop_id]
    have ht : tM ℱ (𝟙 i.unop) = (bE (D.map_id i.unop)).hom.app _ ≫ (bI _).hom.app _ :=
      ((eA (D.map (𝟙 i.unop))).homEquiv _ _).injective <| by
        rw [apply_symm_apply, adjEq, ← comp_id ((bI _).hom.app _),
          smallEtaleAdj_homEquiv_pullbackId]
        change ℱ.map (𝟙 i.unop) = (𝟙 _ ≫ _) ≫ _; rw [id_comp, ℱ.map_id i.unop, pES]
    dsimp only [tM, eA] at ht; rw [ht]; ext x
    simp only [AddCommGrpCat.hom_comp, hom_ofHom, AddMonoidHom.comp_apply, H.map_comp_apply]
    rw [show H.map ((bE (D.map_id i.unop)).hom.app _) q (hM (D.map (𝟙 i.unop)) _ q x) = hM (𝟙 _) _ q
      x from cH (smallEtaleHMap_eq (D.map_id i.unop) (ℱ.sheaf i.unop) q) x]
    exact cH (smallEtaleHMap_id (ℱ.sheaf i.unop) q) x,
   fun {k j i} g f ↦ by
    simp only [unop_comp]; let df := D.map f.unop; let dg := D.map g.unop
    have ht : tM ℱ (f.unop ≫ g.unop) = (bE (D.map_comp f.unop g.unop)).hom.app _ ≫
        (bC df dg).hom.app _ ≫ (eB df).map (tM ℱ g.unop) ≫ tM ℱ f.unop :=
      ((eA (D.map (f.unop ≫ g.unop))).homEquiv _ _).injective <| by
        rw [apply_symm_apply, adjEq, adjComp, cHE_app, heL, heR, apply_symm_apply, apply_symm_apply,
          ℱ.map_comp f.unop g.unop, assoc, assoc, pES]
    dsimp only [tM, eA] at ht; rw [ht]; ext x
    simp only [AddCommGrpCat.hom_comp, hom_ofHom, AddMonoidHom.comp_apply, H.map_comp_apply]
    rw [show H.map ((bE (D.map_comp f.unop g.unop)).hom.app _) q (hM (D.map (f.unop ≫ g.unop)) _ q
      x) = hM (df ≫ dg) _ q x from cH (smallEtaleHMap_eq (D.map_comp f.unop g.unop) _ q) x, show
      H.map ((bC df dg).hom.app _) q (hM (df ≫ dg) _ q x) = hM df _ q (hM dg _ q x) from cH
      (smallEtaleHMap_comp df dg _ q) x]
    exact cA (H.map (tM ℱ f.unop) q) (smallEtaleHMap_naturality df (tM ℱ g.unop) q _).symm⟩
section PrivCoh
private lemma hasExt_et (X : Scheme.{u}) :
    HasExt.{u} (Sheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u}) := instHasExtEtaleAbSheaf X
attribute [local instance high] hasExt_et
/-- The canonical cocone `H^q_ét(D.obj i, ℱ_i) ⟶ H^q_ét(c.pt, limitEtaleSheaf c ℱ)`. -/
def etaleCohomologyCocone {I : Type u} [SmallCategory I] {D : I ⥤ Scheme.{u}} (c : Cone D) (ℱ :
    CompatibleEtaleSheaf D) (q : ℕ) : Cocone (etaleCohomologyDiagram D ℱ q) :=
  ⟨AddCommGrpCat.of (H (limitEtaleSheaf c ℱ) q),
   ⟨fun i ↦ hM (c.π.app i.unop) (ℱ.sheaf i.unop) q ≫ ofHom (H.map (colimit.ι (lD c ℱ) i) q),
    fun {j i} f ↦ by
      ext x; let πi := c.π.app i.unop; let df := D.map f.unop
      let ιi : (eB πi).obj (ℱ.sheaf i.unop) ⟶ lS c ℱ := colimit.ι (lD c ℱ) i
      let b : (eB (πi ≫ df)).obj (ℱ.sheaf j.unop) ⟶ (eB πi).obj ((eB df).obj (ℱ.sheaf j.unop)) :=
        (bC πi df).hom.app _
      have hw : (bE (c.w f.unop).symm).hom.app (ℱ.sheaf j.unop) ≫ b ≫ (eB πi).map (tM ℱ f.unop) ≫ ιi
        = colimit.ι (lD c ℱ) j :=
        ((cA (_ ≫ ·) (assoc b _ ιi).symm).trans (assoc _ _ _).symm).trans (colimit.w (lD c ℱ) f)
      have hR : H.map (colimit.ι (lD c ℱ) j) q (hM (c.π.app j.unop) (ℱ.sheaf j.unop) q x) = H.map ιi
        q (H.map ((eB πi).map (tM ℱ f.unop)) q (hM πi _ q (hM df (ℱ.sheaf j.unop) q x))) := (cA (fun
        φ ↦ H.map φ q (hM (c.π.app j.unop) (ℱ.sheaf j.unop) q x)) hw.symm).trans <|
        (H.map_comp_apply _ _ _).trans <| (H.map_comp_apply _ _ _).trans <| (H.map_comp_apply _ _
        _).trans <| cA (H.map ιi q) (cA (H.map ((eB πi).map (tM ℱ f.unop)) q) <| (cA (H.map b q) (cH
        (smallEtaleHMap_eq (c.w f.unop).symm _ q) x)).trans (cH (smallEtaleHMap_comp πi df _ q) x))
      change H.map ιi q (hM πi _ q (H.map (tM ℱ f.unop) q (hM df _ q x))) =
        H.map (colimit.ι (lD c ℱ) j) q (hM (c.π.app j.unop) (ℱ.sheaf j.unop) q x)
      rw [hR]; exact cA (H.map ιi q) (smallEtaleHMap_naturality πi _ q _)⟩⟩
private abbrev cD := @etaleCohomologyDiagram
private abbrev cC := @etaleCohomologyCocone
/-! ### 3. SGA 4 Exposé VII §5.8: Filtered Colimits of QCQS Small Étale Cohomology -/
private lemma filtEx {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ Ab.{u}) (x : ToType (colimit F)) : ∃ (j : J) (y : F.obj j), colimit.ι F j y = x :=
  Types.jointly_surjective_of_isColimit (isColimitOfPreserves (forget Ab.{u}) (colimit.isColimit F))
    x
private lemma filtZero {J : Type u} [SmallCategory J] [IsFiltered J] (F : J ⥤ Ab.{u}) {j : J} {y :
    F.obj j} (h : colimit.ι F j y = 0) : ∃ (k : J) (f : j ⟶ k), F.map f y = 0 := by
  obtain ⟨k, f₁, f₂, h12⟩ := (Types.FilteredColimit.isColimit_eq_iff _
    (isColimitOfPreserves (forget Ab.{u}) (colimit.isColimit F))).mp (show colimit.ι F j y =
      colimit.ι F j 0 by rw [h, map_zero])
  exact ⟨IsFiltered.coeq f₁ f₂, f₁ ≫ IsFiltered.coeqHom f₁ f₂, by
    rw [F.map_comp, comp_apply, show F.map f₁ y = F.map f₂ 0 from h12, map_zero, map_zero]⟩
private lemma filtBnd {J : Type u} [SmallCategory J] [IsFiltered J] {α : Type*}
    (s : Finset α) (j₀ : J) (k : α → J) (f : ∀ a, j₀ ⟶ k a) :
    ∃ (l : J) (u : j₀ ⟶ l), ∀ a ∈ s, ∃ h : k a ⟶ l, f a ≫ h = u := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨j₀, 𝟙 j₀, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | insert a s _ ih =>
    obtain ⟨l₁, u₁, hu₁⟩ := ih; let e₁ := IsFiltered.leftToMax l₁ (k a)
    let e₂ := IsFiltered.rightToMax l₁ (k a); let q := IsFiltered.coeqHom (u₁ ≫ e₁) (f a ≫ e₂)
    refine ⟨IsFiltered.coeq (u₁ ≫ e₁) (f a ≫ e₂), (u₁ ≫ e₁) ≫ q, fun b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact ⟨e₂ ≫ q, by rw [← assoc, ← IsFiltered.coeq_condition]⟩
    · obtain ⟨h, hh⟩ := hu₁ b hbs; exact ⟨h ≫ e₁ ≫ q, by rw [← assoc, ← assoc, hh]⟩
private lemma cofiltBnd {I : Type u} [SmallCategory I] [IsCofiltered I] {α : Type*}
    (s : Finset α) (i₀ : I) (k : α → I) (f : ∀ a, k a ⟶ i₀) :
    ∃ (l : I) (u : l ⟶ i₀), ∀ a ∈ s, ∃ h : l ⟶ k a, h ≫ f a = u :=
  let ⟨l, u, hu⟩ := filtBnd (J := Iᵒᵖ) s (op i₀) (fun a ↦ op (k a)) (fun a ↦ (f a).op)
  ⟨l.unop, u.unop, fun a ha ↦ let ⟨h, hh⟩ := hu a ha; ⟨h.unop, cA Quiver.Hom.unop hh⟩⟩
private lemma shFor_fin {X : Scheme.{u}} (G : EtSh X) {U : X.Etale} {m : ℕ} (V : Fin m → X.Etale) (f
    : ∀ a, V a ⟶ U) (hcov : ⋃ a, range (f a).left = Set.univ) : Presieve.IsSheafFor (G.obj ⋙ forget
    Ab.{u}) (Presieve.ofArrows V f) := (Presieve.isSheafFor_comp_forget_addCommGrpCat_iff
    (Presieve.ofArrows V f) G.obj).mpr fun E ↦ (Presieve.isSheafFor_iff_generate _).2 (G.property
    E.unop _ ((Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr hcov))
private lemma sh_sep {X : Scheme.{u}} (G : EtSh X) {U : X.Etale} {m : ℕ}
    (V : Fin m → X.Etale) (f : ∀ a, V a ⟶ U) (hcov : ⋃ a, range (f a).left = Set.univ)
    {s : G.obj.obj (op U)} (hs : ∀ a, G.obj.map (f a).op s = 0) : s = 0 := by
  obtain ⟨_, -, huniq⟩ := (Presieve.isSheafFor_arrows_iff (G.obj ⋙ forget Ab.{u}) f).mp (shFor_fin G
    V f hcov) (fun _ ↦ (0 : G.obj.obj (op (V _)))) (fun _ _ _ _ _ _ ↦ (map_zero (G.obj.map
    _).hom).trans (map_zero (G.obj.map _).hom).symm)
  exact (huniq s hs).trans (huniq 0 fun a ↦ map_zero (G.obj.map (f a).op).hom).symm
private lemma sh_glue {X : Scheme.{u}} (G : EtSh X) {U : X.Etale} {m : ℕ} (V : Fin m → X.Etale) (f :
    ∀ a, V a ⟶ U) (hcov : ⋃ a, range (f a).left = Set.univ) (x : ∀ a, G.obj.obj (op (V a))) (hx : ∀
    a b, G.obj.map (pullback.fst (f a) (f b)).op (x a) = G.obj.map (pullback.snd (f a) (f b)).op (x
    b)) : ∃ s : G.obj.obj (op U), ∀ a, G.obj.map (f a).op s = x a :=
  let ⟨s, hs, _⟩ := (Presieve.isSheafFor_arrows_iff_pullbacks (G.obj ⋙ forget Ab.{u}) f).mp
    (shFor_fin G V f hcov) x hx; ⟨s, hs⟩
private abbrev secF {X : Scheme.{u}} {J : Type u} [SmallCategory J] (F : J ⥤ EtSh X)
    (U : X.Etale) := F ⋙ (sheafSections (etT X) Ab.{u}).obj (op U)
private def cSI {X : Scheme.{u}} {J : Type u} [SmallCategory J] [IsFiltered J] (F : J ⥤ EtSh X) (U :
    EtaleQCQS X) : { e : colimit (secF F U.obj) ≅ (colimit F).obj.obj (op U.obj) // ∀ j, colimit.ι
    (secF F U.obj) j ≫ e.hom = (colimit.ι F j).hom.app (op U.obj) } := by
  classical
  let qT := qcqsEtaleTopology X
  let R := (EtaleQCQS.ι X).sheafPushforwardContinuous Ab.{u} qT (etT X)
  have := Functor.isEquivalence_of_isOneHypercoverDense (EtaleQCQS.ι X) qT (etT X) Ab.{u}
  let adjR := R.asEquivalence.toAdjunction
  have : PreservesColimit F R := (adjR.leftAdjoint_preservesColimits.preservesColimitsOfShape (J :=
    J)).preservesColimit
  let D0 := F ⋙ R ⋙ sheafToPresheaf _ _; let P : (EtaleQCQS X)ᵒᵖ ⥤ Ab.{u} := colimit D0
  let sF (W : EtaleQCQS X) := secF F W.obj; let ιS (W) := colimit.ι (sF W)
  let E (W : EtaleQCQS X) := (evaluation (EtaleQCQS X)ᵒᵖ Ab.{u}).obj (op W)
  let ev (W : EtaleQCQS X) : P.obj (op W) ≅ colimit (sF W) := preservesColimitIso (E W) D0 ≪≫
    HasColimit.isoOfNatIso (NatIso.ofComponents (F := D0 ⋙ E W) (G := sF W) (fun _ ↦ Iso.refl _)
    (fun _ ↦ (comp_id _).trans (id_comp _).symm))
  have hev_ι (W : EtaleQCQS X) (j : J) : (colimit.ι D0 j).app (op W) ≫ (ev W).hom = ιS W j :=
    (assoc _ _ _).symm.trans <| (cA (· ≫ _) (ι_preservesColimitIso_hom (E W) D0 j)).trans <|
      (ι_colimMap _ j).trans (id_comp _)
  let secMap {W₁ W₂ : EtaleQCQS X} (g : W₁ ⟶ W₂) : sF W₂ ⟶ sF W₁ :=
    ⟨fun j ↦ (F.obj j).obj.map g.hom.op, fun _ _ α ↦ ((F.map α).hom.naturality g.hom.op).symm⟩
  let sm {W₁ W₂ : EtaleQCQS X} (g : W₁ ⟶ W₂) := colimMap (secMap g)
  have hev_nat {W₁ W₂} (g : W₁ ⟶ W₂) : P.map g.op ≫ (ev W₁).hom = (ev W₂).hom ≫ sm g := by
    rw [← cancel_epi (ev W₂).inv, inv_hom_id_assoc]; refine colimit.hom_ext fun j ↦ ?_
    exact (cA (· ≫ _) (hev_ι W₂ j).symm).trans <| (assoc _ _ _).trans <| (cA (_ ≫ ·)
      (hom_inv_id_assoc (ev W₂) _)).trans <| (NatTrans.naturality_assoc (colimit.ι D0 j) g.op (ev
      W₁).hom).symm.trans <| (cA (_ ≫ ·) (hev_ι W₁ j)).trans (ι_colimMap (secMap g) j).symm
  have hP : Presheaf.IsSheaf qT P := by
    let fm {j k : J} (u : j ⟶ k) (A : EtaleQCQS X) := (F.map u).hom.app (op A.obj)
    let Fg (j : J) {A B : X.Etale} (g : A ⟶ B) := (F.obj j).obj.map g.op
    refine isSheaf_qcqsEtaleTopology_of_fin_cover P ?_ ?_
    · intro W m V f hcov s hs; obtain ⟨j₀, s₀, hs₀⟩ := filtEx _ ((ev W).hom s)
      have hzero (a) : ∃ (k : J) (u : j₀ ⟶ k), Fg k (f a).hom (fm u W s₀) = 0 := by
        obtain ⟨k, u, hu⟩ := filtZero _ ((cH (ι_colimMap (secMap (f a)) j₀) s₀).symm.trans <|
          (cA (sm (f a)) hs₀).trans <| (cH (hev_nat (f a)) s).symm.trans
            (by rw [comp_apply, hs a, map_zero]))
        exact ⟨k, u, (cH ((F.map u).hom.naturality (f a).hom.op) s₀).symm.trans hu⟩
      choose k u hu using hzero; obtain ⟨l, v, hv⟩ := filtBnd Finset.univ j₀ k u
      have hsl : fm v W s₀ = 0 := sh_sep _ _ (fun a ↦ (f a).hom) hcov fun a ↦ by
        obtain ⟨h, hh⟩ := hv a (Finset.mem_univ a); dsimp only [fm]; rw [← hh, F.map_comp]
        exact (cH ((F.map h).hom.naturality (f a).hom.op) _).symm.trans
          ((cA _ (hu a)).trans (map_zero ((F.map h).hom.app (op (V a).obj)).hom))
      apply (monoInj (ev W).hom).1 inferInstance; rw [map_zero, ← hs₀, ← cH (colimit.w (sF W) v) s₀]
      exact (cA (ιS W l) hsl).trans (map_zero _)
    · intro W m V f hcov x hx; choose j₀ x₀ hx₀ using fun a ↦ filtEx _ ((ev (V a)).hom (x a))
      obtain ⟨j₁, hj₁⟩ := IsFiltered.sup_objs_exists (Finset.univ.image j₀)
      let t₀ (a) : j₀ a ⟶ j₁ := (hj₁ (Finset.mem_image_of_mem j₀ (Finset.mem_univ a))).some
      let y (a) := fm (t₀ a) (V a) (x₀ a)
      have hy (a) : ιS (V a) j₁ (y a) = (ev (V a)).hom (x a) := (cH (colimit.w (sF (V a)) (t₀ a))
        (x₀ a)).trans (hx₀ a)
      let p1 (a b) := pullback.fst (f a).hom (f b).hom
      let p2 (a b) := pullback.snd (f a).hom (f b).hom
      have hpair (p : Fin m × Fin m) : ∃ (k : J) (u : j₁ ⟶ k), Fg k (p1 p.1 p.2) (fm u (V p.1) (y
        p.1)) = Fg k (p2 p.1 p.2) (fm u (V p.2) (y p.2)) := by
        let Q := qPb (f p.1) (f p.2); let q₁ : Q ⟶ V p.1 := homMk (p1 p.1 p.2)
        let q₂ : Q ⟶ V p.2 := homMk (p2 p.1 p.2)
        have hstep (a) (q : Q ⟶ V a) : ιS Q j₁ (Fg j₁ q.hom (y a)) = (ev Q).hom (P.map q.op (x a))
          := (cH (ι_colimMap (secMap q) j₁) (y a)).symm.trans <| (cA (sm q) (hy a)).trans (cH
          (hev_nat q) (x a)).symm
        obtain ⟨k, u, hu⟩ := filtZero _ (show ιS Q j₁ (Fg j₁ q₁.hom (y p.1) - Fg j₁ q₂.hom (y p.2))
          = 0 by
          rw [map_sub, sub_eq_zero, hstep p.1 q₁, hstep p.2 q₂, hx p.1 p.2 Q q₁ q₂
            (ObjectProperty.hom_ext _ pullback.condition)])
        exact ⟨k, u, sub_eq_zero.mp <| (congrArg₂ (· - ·) (cH ((F.map u).hom.naturality (p1 p.1
          p.2).op) (y p.1)).symm (cH ((F.map u).hom.naturality (p2 p.1 p.2).op) (y p.2)).symm).trans
          ((map_sub ((F.map u).hom.app (op Q.obj)).hom _ _).symm.trans hu)⟩
      choose k u hu using hpair; obtain ⟨l, v, hv⟩ := filtBnd Finset.univ j₁ k u
      obtain ⟨s_l, hs_l⟩ := sh_glue (F.obj l) (fun a ↦ (V a).obj) (fun a ↦ (f a).hom) hcov (fun a ↦
        fm v (V a) (y a)) fun a b ↦ by
        obtain ⟨h, hh⟩ := hv (a, b) (Finset.mem_univ _); dsimp only [fm]; rw [← hh, F.map_comp]
        exact (cH ((F.map h).hom.naturality (p1 a b).op) _).symm.trans <| (cA ((F.map h).hom.app _)
          (hu (a, b))).trans (cH ((F.map h).hom.naturality (p2 a b).op) _)
      refine ⟨(ev W).inv (ιS W l s_l), fun a ↦ (monoInj (ev (V a)).hom).1 inferInstance ?_⟩
      exact (cH (hev_nat (f a)) _).trans <| (cA (sm (f a)) (cH (ev W).inv_hom_id _)).trans <|
        (cH (ι_colimMap (secMap (f a)) l) s_l).trans <| (cA (ιS (V a) l) (hs_l a)).trans <| (cH
          (colimit.w (sF (V a)) v) (y a)).trans (hy a)
  let cS : Cocone (F ⋙ R) := ⟨⟨P, hP⟩, ⟨fun j ↦ ⟨colimit.ι D0 j⟩, fun _ _ f ↦ ObjectProperty.hom_ext
    _ (colimit.w D0 f)⟩⟩
  let hcS : IsColimit cS := isColimitOfReflects (sheafToPresheaf qT Ab.{u}) (colimit.isColimit _)
  let hPR := isColimitOfPreserves R (colimit.isColimit F)
  let eC := hPR.coconePointUniqueUpToIso hcS
  refine ⟨(ev U).symm ≪≫ ((sheafSections qT Ab.{u}).obj (op U)).mapIso eC.symm, fun j ↦ (assoc _ _
    _).symm.trans <| (cA (· ≫ eC.inv.hom.app _) ((Iso.comp_inv_eq (ev U)).mpr (hev_ι U
    j).symm)).trans <| cA (fun α : R.obj (F.obj j) ⟶ R.obj (colimit F) ↦ α.hom.app _)
    (hPR.comp_coconePointUniqueUpToIso_inv hcS j)⟩
section LimSections
variable {I : Type u} [SmallCategory I] {D : I ⥤ Scheme.{u}}
private lemma cbc_hom_eq (c : Cone D) {j i : I} (f : j ⟶ i) (U : (D.obj i).Etale) :
    (cbc c f U).hom = (bCE (c.w f).symm).hom.app U :=
  smallEtaleBaseChange_hom_ext (c.π.app j) <| smallEtaleBaseChange_scheme_hom_ext (D.map f) U
    (by have h1 : (((bCE (c.w f).symm).hom.app U).left ≫ sP (c.π.app j) _) ≫ sP (D.map f) U = sP
          (c.π.app i) U := by
          change ((((bcE _).hom.app U).left ≫ ((bcC _ _).hom.app U).left) ≫ _) ≫ _ = _
          rw [assoc, assoc, smallEtaleBaseChangeComp_hom_proj, smallEtaleBaseChangeEq_hom_proj]
        rw [assoc, coneBaseChangeIso_hom_proj_left, h1])
    (let p := smallEtaleBaseChangeProj_comp_hom (c.π.app j) ((sb (D.map f)).obj U)
     (assoc _ _ _).trans <| (cA (_ ≫ ·) p).trans <| (assoc _ _ _).symm.trans <|
       (cA (· ≫ c.π.app j) ((Over.w (cbc c f U).hom.hom).trans (Over.w ((bCE (c.w f).symm).hom.app
         U).hom).symm)).trans <|
         (assoc _ _ _).trans <| (cA (_ ≫ ·) p.symm).trans (assoc _ _ _).symm)
private lemma cbc_nat (c : Cone D) {j i : I} (f : j ⟶ i) {U V : (D.obj i).Etale} (u : U ⟶ V) : (sb
    (c.π.app i)).map u ≫ (cbc c f V).hom = (cbc c f U).hom ≫ (sb (c.π.app j)).map ((sb (D.map
    f)).map u) := by
  rw [cbc_hom_eq, cbc_hom_eq]; exact (bCE (c.w f).symm).hom.naturality u
private lemma csMapZero (ℱ : CS D) {k l m} {h : k ⟶ l} {g : l ⟶ m} {w : k ⟶ m} (hw : h ≫ g = w)
    {U} {s} (hs : (ℱ.map g).hom.app (op U) s = 0) : (ℱ.map w).hom.app (op U) s = 0 := by
  subst hw; refine (cH (cA (fun α : ℱ.sheaf m ⟶ _ ↦ α.hom.app (op U)) (ℱ.map_comp h g)) s).trans ?_
  change ((pE _).hom.app _).hom.app _ (((pC _ _).inv.app _).hom.app _ ((((eF _).map _).hom.app _)
    ((ℱ.map g).hom.app (op U) s))) = 0
  rw [hs, map_zero, map_zero, map_zero]
private def lm (c : Cone D) (ℱ : CS D) (i : I) (U : (D.obj i).Etale) :
    (ℱ.sheaf i).obj.obj (op U) ⟶ (lS c ℱ).obj.obj (op ((sb (c.π.app i)).obj U)) :=
  ((eA (c.π.app i)).homEquiv _ _ (colimit.ι (lD c ℱ) (op i))).hom.app (op U)
private lemma lmE (c : Cone D) (ℱ : CS D) (i : I) (U : (D.obj i).Etale) : lm c ℱ i U = ((eA (c.π.app
    i)).unit.app (ℱ.sheaf i)).hom.app (op U) ≫ (colimit.ι (lD c ℱ) (op i)).hom.app (op ((sb (c.π.app
    i)).obj U)) := cA (fun α : ℱ.sheaf i ⟶ (eF (c.π.app i)).obj (lS c ℱ) ↦ α.hom.app (op U))
    (Adjunction.homEquiv_unit (eA (c.π.app i)) _ _ _)
private lemma lmN (c : Cone D) (ℱ : CS D) (i : I) {U V} (v : V ⟶ U) : (ℱ.sheaf i).obj.map v.op ≫ lm
    c ℱ i V = lm c ℱ i U ≫ (lS c ℱ).obj.map ((sb (c.π.app i)).map v).op :=
  ((eA (c.π.app i)).homEquiv _ _ (colimit.ι (lD c ℱ) (op i))).hom.naturality v.op
private lemma lmC (c : Cone D) (ℱ : CS D) {j i} (f : j ⟶ i) (U : (D.obj i).Etale) : (ℱ.map
    f).hom.app (op U) ≫ lm c ℱ j ((sb (D.map f)).obj U) ≫ (lS c ℱ).obj.map (cbc c f U).hom.op = lm c
    ℱ i U := by
  let ιj : (eB (c.π.app j)).obj (ℱ.sheaf j) ⟶ lS c ℱ := colimit.ι (lD c ℱ) (op j)
  have hw : (bE (c.w f).symm).hom.app (ℱ.sheaf i) ≫ (bC (c.π.app j) (D.map f)).hom.app (ℱ.sheaf i) ≫
      (eB (c.π.app j)).map (tM ℱ f) ≫ ιj = colimit.ι (lD c ℱ) (op i) :=
    ((cA (_ ≫ ·) (assoc _ _ _).symm).trans (assoc _ _ _).symm).trans (colimit.w (lD c ℱ) f.op)
  have hhe := cA ((eA (c.π.app i)).homEquiv _ _) hw
  rw [adjEq (c.w f).symm, adjComp (c.π.app j) (D.map f), cHE_app, heL, heR, apply_symm_apply] at hhe
  have happ := cA (fun α : ℱ.sheaf i ⟶ (eF (c.π.app i)).obj (lS c ℱ) ↦ α.hom.app (op U)) hhe
  exact (assoc _ _ _).symm.trans <| (cA ((ℱ.map f).hom.app (op U) ≫ lm c ℱ j _ ≫ ·) ((pfCE_app (c.w
    f).symm (lS c ℱ) U).trans (cA (lS c ℱ).obj.map (cA Quiver.Hom.op (cbc_hom_eq c f
    U).symm))).symm).trans ((assoc _ _ _).symm.trans happ)
private lemma lmNa (c : Cone D) (ℱ : CS D) (i : I) {U V} (v : V ⟶ U) (s) : lm c ℱ i V ((ℱ.sheaf
    i).obj.map v.op s) = (lS c ℱ).obj.map ((sb (c.π.app i)).map v).op (lm c ℱ i U s) :=
  (comp_apply _ _ s).symm.trans (cH (lmN c ℱ i v) s)
private lemma lmCa (c : Cone D) (ℱ : CS D) {j i} (f : j ⟶ i) (U) (s) : (lS c ℱ).obj.map (cbc c f
    U).hom.op (lm c ℱ j ((sb (D.map f)).obj U) ((ℱ.map f).hom.app (op U) s)) = lm c ℱ i U s :=
  (comp_apply _ _ _).symm.trans <| (comp_apply _ _ s).symm.trans (cH (lmC c ℱ f U) s)
variable [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
private lemma lmI (c : Cone D) (hc : IsLimit c) (ℱ : CS D) {i₀ : I} (Z₀ : EtaleQCQS (D.obj i₀)) (s :
    (ℱ.sheaf i₀).obj.obj (op Z₀.obj)) (hs : lm c ℱ i₀ Z₀.obj s = 0) : ∃ (k : I) (g : k ⟶ i₀), (ℱ.map
    g).hom.app (op Z₀.obj) s = 0 := by
  classical
  let π₀ := c.π.app i₀; have : IsAffineHom π₀ := affπ D c hc i₀
  let Zlim := qbc π₀ Z₀; let ηs : ((eB π₀).obj (ℱ.sheaf i₀)).obj.obj (op Zlim.obj) :=
    ((eA π₀).unit.app (ℱ.sheaf i₀)).hom.app (op Z₀.obj) s
  have hcol0 : colimit.ι (secF (lD c ℱ) Zlim.obj) (op i₀) ηs = 0 := (monoInj (cSI (lD c ℱ)
    Zlim).1.hom).1 inferInstance <| (map_zero (cSI (lD c ℱ) Zlim).1.hom.hom).symm ▸ (cH ((cSI (lD c
    ℱ) Zlim).2 (op i₀)) ηs).trans ((cH (lmE c ℱ i₀ Z₀.obj) s).symm.trans hs)
  obtain ⟨j_op, f_op, hf⟩ := filtZero _ hcol0
  let j := j_op.unop; let f : j ⟶ i₀ := f_op.unop; let πj := c.π.app j; let Fj := ℱ.sheaf j
  let Zj := qbc (D.map f) Z₀; let sj : Fj.obj.obj (op Zj.obj) := (ℱ.map f).hom.app (op Z₀.obj) s
  have hunit_j : ((eA πj).unit.app Fj).hom.app (op Zj.obj) sj = 0 := by
    let e := cbc c f Z₀.obj; have hπeq : π₀ = πj ≫ D.map f := (c.w f).symm
    let dmap : (eB π₀).obj (ℱ.sheaf i₀) ⟶ (eB πj).obj Fj := (lD c ℱ).map f.op
    have hm : (eA π₀).homEquiv (ℱ.sheaf i₀) ((eB πj).obj Fj) dmap = ℱ.map f ≫ (eF (D.map f)).map
      ((eA πj).unit.app Fj) ≫ (pC πj (D.map f)).inv.app _ ≫ (pE hπeq).inv.app _ := by
      have hmap : dmap = (bE hπeq).hom.app (ℱ.sheaf i₀) ≫ (bC πj (D.map f)).hom.app (ℱ.sheaf i₀) ≫
        (eB πj).map (tM ℱ f) := rfl
      rw [hmap, adjEq hπeq, adjComp πj (D.map f), cHE_app, ← comp_id ((eB πj).map _), heL,
        homEquiv_id, heR, apply_symm_apply, assoc, assoc]
    have hdiag : ((lD c ℱ).map f.op).hom.app (op Zlim.obj) ηs = ((eB πj).obj Fj).obj.map e.hom.op
      (((eA πj).unit.app Fj).hom.app (op Zj.obj) sj) := (cH (cA (fun α : ℱ.sheaf i₀ ⟶ _ ↦ α.hom.app
      (op Z₀.obj)) ((Adjunction.homEquiv_unit (eA π₀) _ _ _).symm.trans hm)) s).trans <| (cH
      (pfCE_app hπeq _ Z₀.obj) _).trans (cA (fun φ ↦ ((eB πj).obj Fj).obj.map φ.op _) (cbc_hom_eq c
      f Z₀.obj).symm)
    exact (shIH ((eB πj).obj Fj) e _).symm.trans <| (cA (((eB πj).obj Fj).obj.map e.inv.op)
      (hdiag.symm.trans hf)).trans (map_zero _)
  have : IsAffineHom πj := affπ D c hc j
  have : CompactSpace ((sb πj).obj Zj.obj).left := (qcqsP (qbc πj Zj)).1
  choose V v hv_zero hv_mem using fun x : ((sb πj).obj Zj.obj).left ↦
    exists_etale_vanish_of_unit_eq_zero πj Fj Zj.obj sj hunit_j x
  obtain ⟨fin, hfin⟩ := CompactSpace.elim_nhds_subcover (fun x ↦ range ((sb πj).map (v x)).left)
    (fun x ↦ ((sb πj).map (v x)).left.isOpenMap.isOpen_range.mem_nhds (hv_mem x))
  let Ω : Zj.obj.left.Opens := ⨆ x ∈ fin, ⟨range (v x).left, (v x).left.isOpenMap.isOpen_range⟩
  let D' := pullbackDiagram D j Zj.obj.hom; let c' := pullbackCone D c j Zj.obj.hom
  have : CompactSpace ((𝟭 Scheme).obj Zj.obj.left) := (qcqsP Zj).1
  have : QuasiSeparatedSpace ((𝟭 Scheme).obj Zj.obj.left) := (qcqsP Zj).2
  have (m : Over j) := compactSpace_pullbackDiagram_obj D j Zj.obj.hom m
  have (m : Over j) := quasiSeparatedSpace_pullbackDiagram_obj D j Zj.obj.hom m
  let eZj := sbP πj Zj.obj; let s2 := pullback.snd (D.map (𝟙 j)) Zj.obj.hom
  let Ω₀ : (D'.obj (Over.mk (𝟙 j))).Opens := s2 ⁻¹ᵁ Ω
  have hΩtop : c'.π.app (Over.mk (𝟙 j)) ⁻¹ᵁ Ω₀ = ⊤ := Opens.ext <| by
    rw [Opens.coe_top, Scheme.Hom.coe_preimage]; ext y
    simp only [Set.mem_preimage, mem_univ, iff_true]
    obtain ⟨x, hxfin, z, hz⟩ := mem_iUnion₂.mp (show eZj.inv y ∈ ⋃ x ∈ fin, range ((sb πj).map (v
      x)).left by rw [hfin]; trivial)
    change (pbBaseMap πj (c.w (𝟙 j)) Zj.obj.hom ≫ s2) y ∈ (Ω : Set Zj.obj.left)
    rw [pbBaseMap_snd]; simp only [Ω, Opens.coe_iSup, Opens.coe_mk, mem_iUnion]
    refine ⟨x, hxfin, sP πj (V x) z, (cA (fun φ : _ ⟶ Zj.obj.left ↦ φ z)
      (smallEtaleBaseChange_map_proj πj (v x)).symm).trans <|
      (cA (sP πj Zj.obj) hz).trans <| (cA (fun φ : _ ⟶ Zj.obj.left ↦ φ (eZj.inv y))
        (smallEtaleBaseChangeIsoPullback_hom_snd πj Zj.obj).symm).trans <|
        (Scheme.Hom.comp_apply eZj.inv _ y).symm.trans (by rw [inv_hom_id_assoc])⟩
  obtain ⟨k, fkj, hk⟩ := exists_map_eq_top D' c' (isLimitPullbackCone D c hc j Zj.obj.hom) Ω₀ hΩtop
  let g : k.left ⟶ j := k.hom; let dg := D.map g; let Fk := ℱ.sheaf k.left
  refine ⟨k.left, g ≫ f, ?_⟩
  let sk : Fk.obj.obj (op ((sb dg).obj Zj.obj)) := (ℱ.map g).hom.app (op Zj.obj) sj
  have hcomp : (ℱ.map (g ≫ f)).hom.app _ s = Fk.obj.map ((bCE (D.map_comp g f)).hom.app Z₀.obj).op
    sk := by
    have hmc := cH (cA (fun α : ℱ.sheaf i₀ ⟶ _ ↦ α.hom.app (op Z₀.obj)) (ℱ.map_comp g f)) s
    rw [← pES (D.map_comp g f)] at hmc; exact hmc.trans (cH (pfCE_app (D.map_comp g f) _ Z₀.obj) sk)
  suffices hzero_k : sk = 0 by exact hcomp.trans ((cA _ hzero_k).trans (map_zero _))
  let eFin : Fin fin.card ≃ fin := (Fintype.equivFinOfCardEq (Fintype.card_coe fin)).symm
  refine sh_sep Fk (fun a ↦ (sb dg).obj (V (eFin a).1)) (fun a ↦ (sb dg).map (v (eFin a).1)) ?_ fun
    a ↦ (cH ((ℱ.map g).hom.naturality (v (eFin a).1).op) sj).symm.trans <| (cA ((ℱ.map g).hom.app _)
    (hv_zero (eFin a).1)).trans (map_zero _)
  ext y; simp only [mem_iUnion, mem_univ, iff_true]; let eZk := sbP dg Zj.obj
  have hmemΩ : sP dg Zj.obj y ∈ (Ω : Set Zj.obj.left) := Eq.mp (cA (· ∈ (Ω : Set Zj.obj.left)) <|
    (Scheme.Hom.comp_apply (D'.map fkj) s2 (eZk.hom y)).symm.trans <| (cA (fun φ : _ ⟶ Zj.obj.left ↦
    φ (eZk.hom y)) ((cA (· ≫ s2) (pullbackDiagram_map D j Zj.obj.hom fkj)).trans (pbBaseMap_snd
    ..))).trans <| (Scheme.Hom.comp_apply eZk.hom (pullback.snd dg Zj.obj.hom) y).symm.trans <| cA
    (fun φ : _ ⟶ Zj.obj.left ↦ φ y) (smallEtaleBaseChangeIsoPullback_hom_snd dg Zj.obj)) (Eq.mp (cA
    (fun U : (D'.obj k).Opens ↦ eZk.hom y ∈ U) hk.symm) trivial)
  simp only [Ω, Opens.coe_iSup, Opens.coe_mk, mem_iUnion] at hmemΩ
  obtain ⟨x, hx, hz⟩ := hmemΩ; let q := eFin.symm ⟨x, hx⟩
  exact ⟨q, by rw [range_smallEtaleBaseChange_map, show (eFin q).1 = x from cA Subtype.val
                 (eFin.apply_symm_apply _)]; exact hz⟩
private lemma lmS (c : Cone D) (hc : IsLimit c) (ℱ : CS D) {i₀ : I} (Z₀ : EtaleQCQS (D.obj i₀))
    (t : (lS c ℱ).obj.obj (op ((sb (c.π.app i₀)).obj Z₀.obj))) :
    ∃ (l : I) (f : l ⟶ i₀) (s : (ℱ.sheaf l).obj.obj (op ((sb (D.map f)).obj Z₀.obj))),
      (lS c ℱ).obj.map (cbc c f Z₀.obj).hom.op (lm c ℱ l _ s) = t := by
  classical
  let L := lS c ℱ; let cI := colimit.ι (lD c ℱ)
  have htrans {a b : I} (f : b ⟶ a) (Za : EtaleQCQS (D.obj a)) (ta : L.obj.obj (op ((sb (c.π.app
    a)).obj Za.obj))) :
      (∃ (l : I) (g : l ⟶ b) (s : (ℱ.sheaf l).obj.obj _), L.obj.map (cbc c g _).hom.op (lm c ℱ l _
        s) = L.obj.map (cbc c f Za.obj).inv.op ta) →
      ∃ (l : I) (h : l ⟶ a) (s : (ℱ.sheaf l).obj.obj _), L.obj.map (cbc c h Za.obj).hom.op (lm c ℱ l
        _ s) = ta := fun ⟨l, g, s, hs⟩ ↦
    ⟨l, g ≫ f, (ℱ.sheaf l).obj.map ((bCE (D.map_comp g f)).hom.app Za.obj).op s, by
      rw [lmNa c ℱ l _ s, shMap, coneBaseChangeIso_comp c g f Za.obj, ← shMap]
      dsimp only [Functor.comp_obj]; rw [hs, shHI]⟩
  have : IsAffineHom (c.π.app i₀) := affπ D c hc i₀; let Zlim := qbc (c.π.app i₀) Z₀
  obtain ⟨j_op, t', ht'⟩ := filtEx _ ((cSI (lD c ℱ) Zlim).1.inv t)
  have ht'_lim : (cI j_op).hom.app (op Zlim.obj) t' = t := (cH ((cSI _ Zlim).2 j_op) t').symm.trans
    <| (cA (cSI _ Zlim).1.hom ht').trans (cH (cSI _ Zlim).1.inv_hom_id t)
  let i₁ := IsCofiltered.min i₀ j_op.unop; let f₁ := IsCofiltered.minToLeft i₀ j_op.unop
  let g₁ := IsCofiltered.minToRight i₀ j_op.unop
  apply htrans f₁ Z₀ t; let π₁ := c.π.app i₁; let Z₁ := qbc (D.map f₁) Z₀; let e₁ := cbc c f₁ Z₀.obj
  let F1 := ℱ.sheaf i₁
  let t₁ := ((eB π₁).obj F1).obj.map e₁.inv.op (((lD c ℱ).map g₁.op).hom.app (op Zlim.obj) t')
  have ht₁_lim : (cI (op i₁)).hom.app (op ((sb π₁).obj Z₁.obj)) t₁ = L.obj.map e₁.inv.op t := (cH
    ((cI (op i₁)).hom.naturality e₁.inv.op) _).trans <| cA (L.obj.map e₁.inv.op) <| (cH (cA (fun α :
    _ ⟶ L ↦ α.hom.app (op Zlim.obj)) (colimit.w (lD c ℱ) g₁.op)) t').trans ht'_lim
  have : IsAffineHom π₁ := affπ D c hc i₁
  have : CompactSpace ((sb π₁).obj Z₁.obj).left := (qcqsP (qbc π₁ Z₁)).1
  choose Vx rx Wx hWx ax bx hbm hbO hgm using exists_etale_germ_eq_of_pullback π₁ F1 Z₁.obj t₁
  obtain ⟨fin, hfin⟩ := CompactSpace.elim_nhds_subcover (fun x ↦ range (bx x).left) (fun x ↦ (bx
    x).left.isOpenMap.isOpen_range.mem_nhds (hbm x))
  let eFin : Fin fin.card ≃ fin := (Fintype.equivFinOfCardEq (Fintype.card_coe fin)).symm
  let V (a) := Vx (eFin a).1; let r (a) := rx (eFin a).1; let W (a) : c.pt.Etale := Wx (eFin a).1
  have : ∀ a, IsAffine (W a).left := fun a ↦ hWx (eFin a).1; let aM (a) := ax (eFin a).1
  let bM (a) := bx (eFin a).1
  have hcW : ⋃ a, range (bM a).left = Set.univ := by
    ext y; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨x, hx, hz⟩ := mem_iUnion₂.mp (Eq.mp (cA (y ∈ ·) hfin.symm) trivial)
    let q := eFin.symm ⟨x, hx⟩
    exact ⟨q, by change y ∈ range (bx (eFin q).1).left; rw [show (eFin q).1 = x from cA Subtype.val
                   (eFin.apply_symm_apply _)]; exact hz⟩
  obtain ⟨k₁, u₁, U₁, g₁c, hc₁, heW⟩ := exists_etale_cover_descend c hc Z₁ W bM (fun a ↦ hbO _) hcW
  apply htrans u₁ Z₁ (L.obj.map e₁.inv.op t); choose eWa heWa using heW
  let d₁ := D.map u₁; let t₂ := L.obj.map (cbc c u₁ Z₁.obj).inv.op (L.obj.map e₁.inv.op t)
  choose k₂ u₂ α₂ hα₂ using fun a ↦ exists_etale_hom_descend_smallEtale c hc (U₁ a) _ ((eWa a).hom ≫
    aM a ≫ (cbc c u₁ (V a)).hom)
  obtain ⟨k₃, u₃, hu₃⟩ := cofiltBnd Finset.univ k₁ k₂ u₂; apply htrans u₃ (qbc d₁ Z₁) t₂
  let d₃ := D.map u₃; let F₃ := sb (c.π.app k₃); let Z₃ := qbc d₃ (qbc d₁ Z₁)
  let c1 (A) := cbc c u₁ A; let c3 (A) := cbc c u₃ A; let S1 := sb d₁; let Fk := ℱ.sheaf k₃
  let t₃ := L.obj.map (c3 (S1.obj Z₁.obj)).inv.op t₂; let U₃ (a) := qbc d₃ (U₁ a)
  let g₃ (a) : (U₃ a).obj ⟶ Z₃.obj := (sb d₃).map (g₁c a)
  have hcov₃ : ⋃ a, range (g₃ a).left = Set.univ := range_baseChange_cover d₃ hc₁
  have hsec₃ (a) : ∃ s₃ : Fk.obj.obj (op (U₃ a).obj), lm c ℱ k₃ (U₃ a).obj s₃ = L.obj.map (F₃.map
    (g₃ a)).op t₃ := by
    obtain ⟨h, hh⟩ := hu₃ a (Finset.mem_univ a)
    let eU := (bCE (by rw [← D.map_comp, hh])).app (U₁ a).obj
    let eV := (bCE (by rw [← D.map_comp, hh])).app (S1.obj (V a))
    let α₃ : (U₃ a).obj ⟶ (sb d₃).obj (S1.obj (V a)) := eU.hom ≫ (sb (D.map h)).map (α₂ a) ≫ eV.inv
    let r₁ : (ℱ.sheaf k₁).obj.obj (op (S1.obj (V a))) := (ℱ.map u₁).hom.app _ (r a)
    let r₃ : Fk.obj.obj (op ((sb d₃).obj (S1.obj (V a)))) := (ℱ.map u₃).hom.app _ r₁
    refine ⟨Fk.obj.map α₃.op r₃, ?_⟩; rw [lmNa c ℱ k₃ α₃ r₃]
    have hr3_lim : lm c ℱ k₃ _ r₃ = L.obj.map (c3 _).inv.op (L.obj.map (c1 (V a)).inv.op (lm c ℱ i₁
      (V a) (r a))) := (shIH L (c3 _) _).symm.trans (cA (L.obj.map (c3 _).inv.op) <| (lmCa c ℱ u₃
      (S1.obj (V a)) r₁).trans <| (shIH L (c1 (V a)) _).symm.trans (cA (L.obj.map (c1 (V a)).inv.op)
      (lmCa c ℱ u₁ (V a) (r a))))
    have hα₃_lim : (c3 (U₁ a).obj).hom ≫ F₃.map α₃ = (eWa a).hom ≫ aM a ≫ (c1 (V a)).hom ≫ (c3
      (S1.obj (V a))).hom := by
      have hUV (A) : (c3 A).hom ≫ F₃.map (((bCE (by rw [← D.map_comp, hh])).app A).hom) = (cbc c (u₂
        a) A).hom ≫ (cbc c h _).hom := by
        subst hh; exact coneBaseChangeIso_comp c h (u₂ a) A
      rw [← cancel_mono (F₃.map eV.hom), assoc, show F₃.map α₃ ≫ F₃.map eV.hom = F₃.map eU.hom ≫
        F₃.map ((sb (D.map h)).map (α₂ a)) by
        rw [← Functor.map_comp]; dsimp only [α₃]
        rw [assoc, assoc, Iso.inv_hom_id, comp_id, Functor.map_comp], ← assoc]
      dsimp only [eU, eV]; rw [hUV _, assoc, (cbc_nat c h (α₂ a)).symm, ← assoc, hα₂ a]
      simp only [assoc]; rw [hUV _]
    have hg₃_lim : (c3 (U₁ a).obj).hom ≫ F₃.map (g₃ a) = (eWa a).hom ≫ bM a ≫ (c1 Z₁.obj).hom ≫ (c3
      (S1.obj Z₁.obj)).hom := by
      rw [(cbc_nat c u₃ (g₁c a)).symm, heWa a, assoc, assoc]
    have hg : L.obj.map (aM a).op (lm c ℱ i₁ _ (r a)) = L.obj.map (bM a).op (L.obj.map e₁.inv.op t)
      := by
      rw [cH (lmE c ℱ i₁ (V a)) (r a), ← ht₁_lim]
      exact (cH ((cI (op i₁)).hom.naturality (aM a).op) _).symm.trans <| (cA ((cI (op i₁)).hom.app
        _) (hgm (eFin a).1)).trans (cH ((cI (op i₁)).hom.naturality (bM a).op) t₁)
    have hmor {A : (D.obj i₁).Etale} {φ : (U₃ a).obj ⟶ (sb d₃).obj (S1.obj A)} {ψ : W a ⟶ (sb
      π₁).obj A} (hφ : (c3 (U₁ a).obj).hom ≫ F₃.map φ = (eWa a).hom ≫ ψ ≫ (c1 A).hom ≫ (c3 (S1.obj
      A)).hom) : F₃.map φ ≫ (c3 _).inv ≫ (c1 A).inv = (c3 (U₁ a).obj).inv ≫ (eWa a).hom ≫ ψ := by
      rw [Iso.eq_inv_comp, ← assoc, hφ]
      simp only [assoc, hom_inv_id_assoc, Iso.hom_inv_id, comp_id]
    rw [hr3_lim, shMap, shMap, assoc, hmor hα₃_lim, show t₃ = L.obj.map (c3 _).inv.op (L.obj.map (c1
      Z₁.obj).inv.op (L.obj.map e₁.inv.op t)) from rfl, shMap, shMap, assoc, hmor hg₃_lim, ← shMap,
      ← shMap, ← shMap, ← shMap, hg]
  choose s₃ hs₃ using hsec₃
  have hov (p : Fin fin.card × Fin fin.card) : ∃ (lp : I) (wp : lp ⟶ k₃), (ℱ.map wp).hom.app _
      (Fk.obj.map (pullback.fst (g₃ p.1) (g₃ p.2)).op (s₃ p.1) - Fk.obj.map (pullback.snd (g₃ p.1)
        (g₃ p.2)).op (s₃ p.2)) = 0 := by
    refine lmI c hc ℱ (qPb (homMk (g₃ p.1)) (homMk (g₃ p.2))) _ ?_; rw [map_sub, sub_eq_zero]
    exact (lmNa c ℱ k₃ _ (s₃ p.1)).trans <| (cA _ (hs₃ p.1)).trans <| (shMap ..).trans <|
      (cA (fun φ : _ ⟶ _ ↦ L.obj.map φ.op t₃)
        (by rw [← Functor.map_comp, ← Functor.map_comp, pullback.condition])).trans <|
        (shMap ..).symm.trans <| (cA _ (hs₃ p.2).symm).trans (lmNa c ℱ k₃ _ (s₃ p.2)).symm
  choose lp wp hwp using hov; obtain ⟨l, w, hw⟩ := cofiltBnd Finset.univ k₃ lp wp
  let dw := D.map w; let Fl := ℱ.sheaf l; let Ul (a) := (sb dw).obj (U₃ a).obj
  let gl (a) : Ul a ⟶ (sb dw).obj Z₃.obj := (sb dw).map (g₃ a)
  obtain ⟨s_l, hs_l⟩ := sh_glue Fl Ul gl (range_baseChange_cover dw hcov₃) (fun a ↦ (ℱ.map
    w).hom.app (op (U₃ a).obj) (s₃ a)) fun a b ↦ by
    have := preservesFiniteLimits_smallEtaleBaseChange dw
    let eP := PreservesPullback.iso (sb dw) (g₃ a) (g₃ b)
    apply (monoInj (Fl.obj.map eP.hom.op)).1 inferInstance
    let pf := pullback.fst (g₃ a) (g₃ b); let ps := pullback.snd (g₃ a) (g₃ b)
    refine (shMap Fl _ _ _).trans <| (cA (fun φ : _ ⟶ _ ↦ Fl.obj.map φ.op _)
      (PreservesPullback.iso_hom_fst (sb dw) (g₃ a) (g₃ b))).trans <|
      Eq.trans ?_ ((cA (fun φ : _ ⟶ _ ↦ Fl.obj.map φ.op _) (PreservesPullback.iso_hom_snd (sb dw)
        (g₃ a) (g₃ b))).symm.trans (shMap Fl _ _ _).symm)
    have hnat {A B : (D.obj k₃).Etale} (p : A ⟶ B) (x) := (comp_apply _ _ x).symm.trans <|
      (cH ((ℱ.map w).hom.naturality p.op) x).symm.trans (comp_apply _ _ x)
    refine sub_eq_zero.mp <| ((congrArg₂ (· - ·) (hnat pf (s₃ a)) (hnat ps (s₃ b))).trans (map_sub
      ((ℱ.map w).hom.app _).hom _ _).symm).trans ?_
    obtain ⟨h, hh⟩ := hw (a, b) (Finset.mem_univ _); exact csMapZero ℱ hh (hwp (a, b))
  refine ⟨l, w, s_l, sub_eq_zero.mp <| sh_sep L (fun a ↦ F₃.obj (U₃ a).obj) (fun a ↦ F₃.map (g₃ a))
    (range_baseChange_cover (c.π.app k₃) hcov₃) fun a ↦ (map_sub _ _ _).trans (sub_eq_zero.mpr ?_)⟩
  rw [← hs₃ a, shMap, cbc_nat c w (g₃ a), ← shMap, ← lmNa c ℱ l (gl a) s_l, hs_l a]
  exact lmCa c ℱ w (U₃ a).obj (s₃ a)
end LimSections
private lemma hasProducts_etSh (X : Scheme.{u}) : HasProducts.{u} (EtSh X) :=
  fun J ↦ (Sheaf.hasLimitsOfSize (J := etT X) (D := Ab.{u})).has_limits_of_shape (Discrete J)
private lemma pf_presLim {X Y : Scheme.{u}} (f : X ⟶ Y) : PreservesLimitsOfSize.{u, u} (eF f) :=
  (eA f).rightAdjoint_preservesLimits
section InjAndCech
attribute [local instance] hasProducts_etSh pf_presLim
variable {I : Type u} [SmallCategory I] {D : I ⥤ Scheme.{u}}
private abbrev iD (ℱ : CS D) (j : I) (p : (k : I) × (k ⟶ j)) : EtSh (D.obj j) :=
  (eF (D.map p.2)).obj (Injective.under (ℱ.sheaf p.1))
private abbrev lP (ℱ : CS D) {i j : I} (f : i ⟶ j) :=
  isLimitOfPreserves (eF (D.map f)) (limit.isLimit (Discrete.functor (iD ℱ i)))
private def iK (ℱ : CS D) {i j : I} (f : i ⟶ j) : Cone (Discrete.functor (iD ℱ i) ⋙ eF (D.map f)) :=
  ⟨∏ᶜ iD ℱ j, Discrete.natTrans fun ⟨q⟩ ↦ Pi.π (iD ℱ j) ⟨q.1, q.2 ≫ f⟩ ≫
    (pE (D.map_comp q.2 f)).hom.app _ ≫ (pC (D.map q.2) (D.map f)).hom.app _⟩
private def iMap (ℱ : CS D) {i j : I} (f : i ⟶ j) : ∏ᶜ iD ℱ j ⟶ (eF (D.map f)).obj (∏ᶜ iD ℱ i) :=
  (lP ℱ f).lift (iK ℱ f)
private lemma iExt (ℱ : CS D) {i j : I} (f : i ⟶ j) {A : EtSh (D.obj j)} {α β : A ⟶ (eF (D.map
    f)).obj (∏ᶜ iD ℱ i)} (h : ∀ q, α ≫ (eF (D.map f)).map (Pi.π (iD ℱ i) q) = β ≫ (eF (D.map f)).map
    (Pi.π (iD ℱ i) q)) : α = β := (lP ℱ f).hom_ext fun ⟨q⟩ ↦ h q
private lemma limPf_fac (ℱ : CS D) {i j : I} (f : i ⟶ j) (q : (k : I) × (k ⟶ i)) : iMap ℱ f ≫ (eF
    (D.map f)).map (Pi.π (iD ℱ i) q) = Pi.π (iD ℱ j) ⟨q.1, q.2 ≫ f⟩ ≫ (pE (D.map_comp q.2
    f)).hom.app _ ≫ (pC (D.map q.2) (D.map f)).hom.app _ := (lP ℱ f).fac (iK ℱ f) ⟨q⟩
private def iCS (ℱ : CS D) : CS D :=
  ⟨fun j ↦ ∏ᶜ iD ℱ j, fun f ↦ iMap ℱ f, fun i ↦ by
    refine iExt ℱ (𝟙 i) fun ⟨k, u⟩ ↦ ?_; rw [limPf_fac ℱ (𝟙 i) ⟨k, u⟩]
    rw [assoc, ← (pE (D.map_id i).symm).hom.naturality, ← (pI _).inv.naturality_assoc]
    dsimp only [Functor.id_map]
    have hπ : ∀ {v : k ⟶ i} (hv : u ≫ 𝟙 i = v), Pi.π (iD ℱ i) ⟨k, u ≫ 𝟙 i⟩ ≫
        (pE (cA (fun w : k ⟶ i ↦ D.map w) hv)).hom.app _ = Pi.π (iD ℱ i) ⟨k, v⟩ := by
          rintro _ rfl; rw [pEr]; exact comp_id _
    have h1 := pfi_coh_id (D.map u) (D.map (𝟙 i)) (D.map_id i) (by rw [← D.map_comp, comp_id])
      (Injective.under (ℱ.sheaf k))
    rw [← h1, ← hπ (comp_id u), assoc, ← assoc ((pE _).hom.app _), ← pET],
  fun {i j k} f g ↦ by
    let df := D.map f; let dg := D.map g; let dfg := D.map (f ≫ g)
    refine iExt ℱ (f ≫ g) fun ⟨a, u⟩ ↦ ?_
    rw [limPf_fac ℱ (f ≫ g) ⟨a, u⟩]
    rw [assoc, assoc, assoc, ← (pE (D.map_comp f g).symm).hom.naturality,
      ← assoc ((pC ..).inv.app _), ← (pC df dg).inv.naturality, Functor.comp_map, assoc,
      ← (eF dg).map_comp_assoc, limPf_fac ℱ f ⟨a, u⟩, (eF dg).map_comp, (eF dg).map_comp,
      ← assoc (iMap ℱ g), ← assoc (iMap ℱ g), limPf_fac ℱ g ⟨a, u ≫ f⟩]
    have hπ : ∀ {w : a ⟶ k} (hw : (u ≫ f) ≫ g = w), Pi.π (iD ℱ k) ⟨a, w⟩ ≫
        (pE (show D.map w = D.map u ≫ dfg by rw [← hw, ← D.map_comp, assoc])).hom.app _ =
        Pi.π (iD ℱ k) ⟨a, (u ≫ f) ≫ g⟩ ≫ (pE
          (by rw [← D.map_comp, assoc] : D.map u ≫ dfg = _).symm).hom.app _ := by rintro _ rfl; rfl
    have hinv := pfi_coh_comp (D.map u) (D.map (u ≫ f)) (D.map ((u ≫ f) ≫ g)) df dg dfg
      (D.map_comp f g) (D.map_comp u f).symm (D.map_comp (u ≫ f) g).symm
        (by rw [← D.map_comp, assoc]) (Injective.under (ℱ.sheaf a))
    simp only [assoc, (eF dg).map_comp] at hinv ⊢
    rw [← assoc (Pi.π (iD ℱ k) ⟨a, u ≫ f ≫ g⟩), hπ (assoc u f g), assoc, hinv]⟩
private lemma inj_iCS (ℱ : CS D) (j : I) : Injective ((iCS ℱ).sheaf j) := by
  have (p : _) : Injective (iD ℱ j p) := (eA (D.map p.2)).map_injective _ inferInstance
  dsimp only [iCS]; exact inferInstance
private def iCSι (ℱ : CS D) : ℱ.Hom (iCS ℱ) :=
  ⟨fun j ↦ Pi.lift fun p : (k : I) × (k ⟶ j) ↦ ℱ.map p.2 ≫ (eF (D.map p.2)).map (Injective.ι
    (ℱ.sheaf p.1)),
   fun {i j} f ↦ by
    refine iExt ℱ f fun q ↦ ?_; dsimp only [iCS]
    rw [assoc, assoc, limPf_fac ℱ f q]
    rw [← (eF (D.map f)).map_comp, limit.lift_π_assoc, limit.lift_π]; dsimp only [Fan.mk_π_app]
    rw [(eF (D.map f)).map_comp, ← assoc (ℱ.map f), ℱ.map_comp q.2 f]; simp only [assoc]
    rw [← (pE (D.map_comp q.2 f).symm).hom.naturality_assoc, ← (pC (D.map q.2) (D.map
      f)).inv.naturality_assoc,
      ← assoc ((pE (D.map_comp q.2 f).symm).hom.app _),
      ← pET (D.map_comp q.2 f).symm (D.map_comp q.2 f),
      pEr (D.map q.2 ≫ D.map f), id_comp, inv_hom_id_app, comp_id]; rfl⟩
private lemma monoIι (ℱ : CS D) (j : I) : Mono ((iCSι ℱ).app j) := by
  let π₀ := Pi.π (iD ℱ j) ⟨j, 𝟙 j⟩
  have : Mono (ℱ.map (𝟙 j)) := by rw [ℱ.map_id j]; infer_instance
  have : Mono ((iCSι ℱ).app j ≫ π₀) := by
    rw [show (iCSι ℱ).app j ≫ π₀ = ℱ.map (𝟙 j) ≫ (eF (D.map (𝟙 j))).map (Injective.ι (ℱ.sheaf j))
      from limit.lift_π _ (Discrete.mk (⟨j, 𝟙 j⟩ : (k : I) × (k ⟶ j)))]; infer_instance
  exact mono_of_mono ((iCSι ℱ).app j) π₀
private def ckS {ℱ 𝒢 : CS D} (φ : ℱ.Hom 𝒢) : CS D :=
  ⟨fun j ↦ cokernel (φ.app j), fun {i j} f ↦ cokernel.desc (φ.app j) (𝒢.map f ≫ (eF (D.map f)).map
    (cokernel.π (φ.app i))) <| by
    rw [← assoc, ← φ.naturality f, assoc, ← (eF (D.map f)).map_comp, cokernel.condition, (eF (D.map
      f)).map_zero, Limits.comp_zero],
  fun i ↦ coequalizer.hom_ext <| by
    rw [show cokernel.π (φ.app i) ≫ cokernel.desc _ _ _ = _ from cokernel.π_desc _ _ _, 𝒢.map_id i,
      assoc, ← (pE (D.map_id i).symm).hom.naturality, ← assoc ((pI (D.obj i)).inv.app _),
      ← (pI (D.obj i)).inv.naturality]; rfl,
  fun {i j k} f g ↦ coequalizer.hom_ext <| by
    change cokernel.π (φ.app k) ≫ _ = cokernel.π (φ.app k) ≫ _
    rw [cokernel.π_desc, ← assoc (cokernel.π (φ.app k)), cokernel.π_desc, assoc (𝒢.map g),
      ← assoc ((eF (D.map g)).map _), ← (eF (D.map g)).map_comp, cokernel.π_desc,
      (eF (D.map g)).map_comp, 𝒢.map_comp f g]; simp only [assoc]
    rw [← (pE (D.map_comp f g).symm).hom.naturality, ← assoc ((pC ..).inv.app _), ← (pC (D.map f)
      (D.map g)).inv.naturality]; rfl⟩
private def ckπ {ℱ 𝒢 : CS D} (φ : ℱ.Hom 𝒢) : 𝒢.Hom (ckS φ) :=
  ⟨fun j ↦ cokernel.π (φ.app j), fun _ ↦ (cokernel.π_desc _ _ _).symm⟩
private lemma lDMc (c : Cone D) {ℱ 𝒢 : CS D} (φ : ℱ.Hom 𝒢) : lDM c φ ≫ lDM c (ckπ φ) = 0 :=
    NatTrans.ext (funext fun i ↦ ((eB (c.π.app i.unop)).map_comp (φ.app i.unop) (cokernel.π (φ.app
    i.unop))).symm.trans <| (cA (eB (c.π.app i.unop)).map (cokernel.condition (φ.app i.unop))).trans
    (Functor.map_zero (eB (c.π.app i.unop)) _ _))
private lemma lMc (c : Cone D) {ℱ 𝒢 : CS D} (φ : ℱ.Hom 𝒢) : lM c φ ≫ lM c (ckπ φ) = 0 := by
  let col := colim (J := Iᵒᵖ) (C := EtSh c.pt); change col.map _ ≫ col.map _ = 0
  rw [← col.map_comp, lDMc, col.map_zero]
variable [IsCofiltered I]
private lemma seLim (c : Cone D) {ℱ 𝒢 : CS D} (φ : ℱ.Hom 𝒢) (hφ : ∀ i, Mono (φ.app i)) :
    (ShortComplex.mk (lM c φ) (lM c (ckπ φ)) (lMc c φ)).ShortExact := by
  let Sdiag := ShortComplex.mk (lDM c φ) (lDM c (ckπ φ)) (lDMc c φ)
  let col := colim (J := Iᵒᵖ) (C := EtSh c.pt)
  have hSd : Sdiag.ShortExact := ShortComplex.shortExact_of_forall_evaluation Sdiag fun i ↦ by
    have := hφ i.unop
    exact ShortComplex.shortExact_of_iso (ShortComplex.isoMk (S₁ := (ShortComplex.cokernelSequence
      (φ.app i.unop)).map (eB (c.π.app i.unop))) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by exact (id_comp _).trans (comp_id _).symm) (by exact (id_comp _).trans (comp_id _).symm))
      ((cokernelSequence_shortExact (φ.app i.unop)).map_of_exact (eB (c.π.app i.unop)))
  exact ShortComplex.shortExact_of_iso (ShortComplex.isoMk (S₁ := Sdiag.map col) (S₂ := _) (Iso.refl
    _) (Iso.refl _) (Iso.refl _) (by exact (id_comp _).trans (comp_id _).symm)
    (by exact (id_comp _).trans (comp_id _).symm)) (hSd.map_of_exact col)
end InjAndCech
private lemma presProdOver {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    [PreservesFiniteLimits F] (B : C) (n : ℕ) : PreservesLimitsOfShape (Discrete (Fin n)) (Over.post
    (X := B) F) := by
  open Over.ConstructProducts in
  refine ⟨fun {K} ↦ ⟨fun {c} hc ↦ ?_⟩⟩
  let eDiag : widePullbackDiagramOfDiagramOver B K ⋙ F ≅ widePullbackDiagramOfDiagramOver (F.obj B)
    (K ⋙ Over.post F) :=
    NatIso.ofComponents (fun x ↦ match x with | none => Iso.refl _ | some _ => Iso.refl _)
      (fun {x y} f ↦ by cases f with
        | id => cases x <;> (change F.map (𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _; rw [F.map_id, id_comp])
        | term j => change F.map (K.obj ⟨j⟩).hom ≫ 𝟙 _ = 𝟙 _ ≫ F.map (K.obj ⟨j⟩).hom; simp)
  let cT := (Cone.postcompose eDiag.hom).obj (F.mapCone (conesEquivInverseObj B K c))
  have hcT : IsLimit cT := (IsLimit.postcomposeHomEquiv eDiag _).symm (isLimitOfPreserves F
    (IsLimit.ofRightAdjoint (conesEquiv B K).toAdjunction hc))
  exact ⟨IsLimit.ofIsoLimit (IsLimit.ofRightAdjoint (conesEquiv (F.obj B) (K ⋙ Over.post
    F)).symm.toAdjunction hcT)
    (Cone.ext (c' := (Over.post F).mapCone c) (Over.isoMk (Iso.refl (F.obj c.pt.left)) ((id_comp
      _).trans (comp_id _).symm))
      fun ⟨j⟩ ↦ by ext1; exact (comp_id (F.map (c.π.app ⟨j⟩).left)).trans (id_comp _).symm)⟩
private lemma piCompIso {X Y : Scheme.{u}} (f : X ⟶ Y) {Z : Y.Etale} {U : X.Etale}
    (eZ : (sb f).obj Z ≅ U) {m r : ℕ} (W : UL m → Over Z) (a : Fin (r + 1) → UL m) :
    IsIso (piComparison (Over.post (sb f) ⋙ Over.map eZ.hom) fun j ↦ W (a j)) := by
  have := preservesFiniteLimits_smallEtaleBaseChange f; have := presProdOver (sb f) Z (r + 1)
  have : (Over.map eZ.hom).IsEquivalence := (CategoryTheory.Equivalence.mk (Over.map eZ.hom)
    (Over.map eZ.inv) (NatIso.ofComponents (fun _ ↦ Over.isoMk (Iso.refl _) (by simp))
    (by intros; ext; simp)) (NatIso.ofComponents (fun _ ↦ Over.isoMk (Iso.refl _) (by simp))
    (by intros; ext; simp))).isEquivalence_functor
  exact inferInstance
section CechModel
variable {I : Type u} [SmallCategory I] {D : I ⥤ Scheme.{u}}
private def cmP (ℐ : CS D) {k₀ : I} (Zk₀ : (D.obj k₀).Etale) (l : I) (f : l ⟶ k₀) : (Over Zk₀)ᵒᵖ ⥤
    Ab.{u} := (Over.post (sb (D.map f))).op ⋙ ((ℐ.sheaf l).over ((sb (D.map f)).obj Zk₀)).obj
private def cmL (c : Cone D) (ℐ : CS D) {U : c.pt.Etale} {k₀ : I}
    {Zk₀ : (D.obj k₀).Etale} (eZk₀ : (sb (c.π.app k₀)).obj Zk₀ ≅ U) (l : I) (f : l ⟶ k₀) :
    cmP ℐ Zk₀ l f ⟶ (Over.post (sb (c.π.app k₀)) ⋙ Over.map eZk₀.hom).op ⋙ ((lS c ℐ).over U).obj :=
  ⟨fun X ↦ lm c ℐ l ((sb (D.map f)).obj X.unop.left) ≫ (lS c ℐ).obj.map (cbc c f
    X.unop.left).hom.op,
   fun _ _ u ↦ by
    change (ℐ.sheaf l).obj.map ((sb (D.map f)).map u.unop.left).op ≫ lm c ℐ l _ ≫ _ =
      lm c ℐ l _ ≫ (lS c ℐ).obj.map _ ≫ (lS c ℐ).obj.map ((sb (c.π.app k₀)).map u.unop.left).op
    rw [← assoc, lmN c ℐ l _, assoc, ← (lS c ℐ).obj.map_comp, ← op_comp, ← (lS c ℐ).obj.map_comp,
      ← op_comp, cbc_nat c f u.unop.left]⟩
private def cmS (ℐ : CS D) {k₀ : I} (Zk₀ : (D.obj k₀).Etale) {l₁ l₂ : I} (f₁ : l₁ ⟶ k₀) (g : l₂ ⟶
    l₁) : cmP ℐ Zk₀ l₁ f₁ ⟶ cmP ℐ Zk₀ l₂ (g ≫ f₁) := ⟨fun X ↦ (ℐ.map g).hom.app (op ((sb (D.map
    f₁)).obj X.unop.left)) ≫ (ℐ.sheaf l₂).obj.map ((bCE (D.map_comp g f₁)).hom.app X.unop.left).op,
    fun _ _ u ↦ (assoc _ _ _).symm.trans <| (cA (· ≫ _) (pfNat (ℐ.map g) ((sb (D.map f₁)).map
    u.unop.left))).trans <| (assoc _ _ _).trans <| cA (_ ≫ ·) <| ((ℐ.sheaf l₂).obj.map_comp _
    _).symm.trans <| (cA (ℐ.sheaf l₂).obj.map (cA Quiver.Hom.op ((bCE (D.map_comp g
    f₁)).hom.naturality u.unop.left).symm)).trans ((ℐ.sheaf l₂).obj.map_comp _ _)⟩
private lemma cmS_L (c : Cone D) (ℐ : CS D) {U : c.pt.Etale} {k₀ : I} {Zk₀ : (D.obj k₀).Etale} (eZk₀
    : (sb (c.π.app k₀)).obj Zk₀ ≅ U) {l₁ l₂ : I} (f₁ : l₁ ⟶ k₀) (g : l₂ ⟶ l₁) : cmS ℐ Zk₀ f₁ g ≫ cmL
    c ℐ eZk₀ l₂ (g ≫ f₁) = cmL c ℐ eZk₀ l₁ f₁ := NatTrans.ext (funext fun X ↦ (assoc _ _ _).trans <|
    (cA (_ ≫ ·) <| (assoc _ _ _).symm.trans <| (cA (· ≫ _) (lmN c ℐ l₂ _)).trans <| (assoc _ _
    _).trans <| cA (_ ≫ ·) <| ((lS c ℐ).obj.map_comp _ _).symm.trans <| (cA (lS c ℐ).obj.map ((cA
    Quiver.Hom.op (coneBaseChangeIso_comp c g f₁ X.unop.left)).trans op_comp)).trans ((lS c
    ℐ).obj.map_comp _ _)).trans <| (cA (_ ≫ ·) (assoc _ _ _).symm).trans <| (assoc _ _ _).symm.trans
    (cA (· ≫ (lS c ℐ).obj.map (cbc c f₁ X.unop.left).hom.op) (lmC c ℐ g ((sb (D.map f₁)).obj
    X.unop.left))))
private def Modeled (c : Cone D) (U : c.pt.Etale) : Prop :=
  ∃ (i : I) (Z : EtaleQCQS (D.obj i)), Nonempty ((sb (c.π.app i)).obj Z.obj ≅ U)
private def ModeledCover (c : Cone D) {U : c.pt.Etale} {m : ℕ} (V : UL m → Over U) : Prop := ∃ (k :
    I) (Zk : EtaleQCQS (D.obj k)) (eZk : (sb (c.π.app k)).obj Zk.obj ≅ U) (Wk : UL m → Over Zk.obj),
    (∀ a, qcs (Wk a).left.left) ∧ V = (Over.post (sb (c.π.app k)) ⋙ Over.map eZk.hom).obj ∘ Wk
private lemma etIsoIH {X : Scheme.{u}} {A B : X.Etale} (e : A ≅ B) : e.inv.left ≫ e.hom.left = 𝟙
    B.left := cA CommaMorphism.left ((Scheme.Etale.forget X).congr_map e.inv_hom_id)
private lemma mRef [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] (c : Cone D) (hc :
    IsLimit c) (U : c.pt.Etale) (hU : Modeled c U) {R : Sieve U} (hR : R ∈ etT c.pt U) : ∃ (m : ℕ)
    (V : UL m → Over U), ModeledCover c V ∧ (⋃ a, range (V a).hom.left = Set.univ) ∧ ∀ a, R (V
    a).hom := by
  obtain ⟨i₀, Z₀, ⟨eU₀⟩⟩ := hU; let π₀ := c.π.app i₀; let Zb := (sb π₀).obj Z₀.obj
  have : IsAffineHom π₀ := affπ D c hc i₀; have : CompactSpace Zb.left := (qcqsP (qbc π₀ Z₀)).1
  have : IsIso eU₀.inv.left := ((etFgt c.pt).mapIso eU₀.symm).isIso_hom
  have : IsIso eU₀.hom.left := ((etFgt c.pt).mapIso eU₀).isIso_hom
  have : CompactSpace U.left := QuasiCompact.compactSpace_of_compactSpace eU₀.inv.left
  obtain ⟨m, W, f, hWf, hcov⟩ := exists_fin_affine_etale_cover_of_mem_smallEtaleTopology hR
  have (a : Fin m) : IsAffine (W a).left := (hWf a).1; let b (a : Fin m) : W a ⟶ Zb := f a ≫ eU₀.inv
  have hO (a : Fin m) : ∃ O : Zb.left.Opens, IsAffineOpen O ∧ range (b a).left ⊆ (O : Set _) := by
    obtain ⟨O, hOaff, hOsub⟩ := (hWf a).2.2
    refine ⟨eU₀.hom.left ⁻¹ᵁ O, hOaff.preimage_of_isIso eU₀.hom.left, fun _ ⟨z, hz⟩ ↦ ?_⟩
    subst hz; change eU₀.hom.left (eU₀.inv.left ((f a).left z)) ∈ O
    rw [← Scheme.Hom.comp_apply, etIsoIH eU₀]; exact hOsub ⟨z, rfl⟩
  have hcovb : ⋃ a, range (b a).left = Set.univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨a, z, hz⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ (eU₀.hom.left x))
    exact ⟨a, z, by change eU₀.inv.left ((f a).left z) = x; rw [hz, ← Scheme.Hom.comp_apply, show
                      eU₀.hom.left ≫ eU₀.inv.left = 𝟙 _ from etIsoIH eU₀.symm]; rfl⟩
  obtain ⟨k, u, Uk, gk, hcovk, heW⟩ := exists_etale_cover_descend c hc Z₀ W b hO hcovb
  let πk := c.π.app k; let Zk := qbc (D.map u) Z₀; let eZk := (cbc c u Z₀.obj).symm ≪≫ eU₀
  let Wk (a : UL m) : Over Zk.obj := Over.mk (gk a.down)
  let V (a : UL m) : Over U := (Over.post (sb πk) ⋙ Over.map eZk.hom).obj (Wk a)
  refine ⟨m, V, ⟨k, Zk, eZk, Wk, fun a ↦ qcqsP (Uk a.down), rfl⟩, ?_, fun a ↦ ?_⟩
  · have hrc := range_baseChange_cover πk hcovk; ext x; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨a, z, hz⟩ := mem_iUnion.mp (hrc.symm ▸ mem_univ (eZk.inv.left x))
    exact ⟨⟨a⟩, z, by change eZk.hom.left (((sb πk).map (gk a)).left z) = x; rw [hz,
                        ← Scheme.Hom.comp_apply, etIsoIH eZk]; rfl⟩
  · obtain ⟨eW, heW⟩ := heW a.down
    rw [show (V a).hom = eW.hom ≫ f a.down by
      change (sb πk).map (gk a.down) ≫ (cbc c u Z₀.obj).inv ≫ eU₀.hom = _
      rw [heW]; simp only [b, assoc, hom_inv_id_assoc, Iso.inv_hom_id, comp_id]]
    exact R.downward_closed (hWf a.down).2.1 eW.hom
private lemma mProd (c : Cone D) (U : c.pt.Etale) {m : ℕ} (V : UL m → Over U) (hV : ModeledCover c
    V) (r : ℕ) (a : Fin (r + 1) → UL m) : Modeled c (∏ᶜ fun j ↦ V (a j)).left := by
  obtain ⟨k, Zk, eZk, Wk, hWk, rfl⟩ := hV; have := piCompIso (c.π.app k) eZk Wk a
  obtain ⟨_, _⟩ := qcqsP Zk
  exact ⟨k, qMk (∏ᶜ fun j ↦ Wk (a j)).left (qcqs_pi_over Wk hWk r a), ⟨(Over.forget U).mapIso (asIso
    (piComparison (Over.post (sb (c.π.app k)) ⋙ Over.map eZk.hom) fun j ↦ Wk (a j)))⟩⟩
private lemma cech_ex_injLim [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] (c : Cone
    D) (hc : IsLimit c) (ℐ : CS D) (hℐ : ∀ i, Injective (ℐ.sheaf i)) (U : c.pt.Etale) (m : ℕ) (V :
    UL m → Over U) (hV : ModeledCover c V) (n : ℕ) : ((cF V).obj ((lS c ℐ).over U).obj).ExactAt (n +
    1) := by
  classical
  obtain ⟨k₀, Zk₀, eZk₀, Wk₀, hWk₀, rfl⟩ := hV; obtain ⟨_, _⟩ := qcqsP Zk₀
  let L := lS c ℐ; let Z := Zk₀.obj; let Ix (r : ℕ) := Fin (r + 1) → UL m
  let C := cF (A := Ab.{u}) Wk₀
  let P₀ : Over Z ⥤ Over U := Over.post (sb (c.π.app k₀)) ⋙ Over.map eZk₀.hom
  change ((cF fun i ↦ P₀.obj (Wk₀ i)).obj (L.over U).obj).ExactAt (n + 1)
  rw [← Functor.exactAt_cechComplexFunctor_obj_comp_iff P₀ Wk₀ (L.over U).obj
    (fun _ a ↦ piCompIso (c.π.app k₀) eZk₀ Wk₀ a) (n + 1), exactAt_iff' _ n (n + 1) (n + 2)
      (by simp) (by simp), ab_exact_iff]
  let Qlim := P₀.op ⋙ (L.over U).obj; intro z hz; let PW {r : ℕ} (a : Ix r) := ∏ᶜ fun j ↦ Wk₀ (a j)
  let Tlim (a' : Ix (n + 1)) := Qlim.obj (op (PW a'))
  have hlift (a : Ix (n + 1)) : ∃ (la : I) (fa : la ⟶ k₀) (sa : (cmP ℐ Z la fa).obj (op (PW a))),
      (cmL c ℐ eZk₀ la fa).app (op (PW a)) sa = Pi.π Tlim a z :=
    lmS c hc ℐ (qMk (PW a).left (qcqs_pi_over Wk₀ hWk₀ (n + 1) a)) _
  choose la fa sa hsa using hlift; obtain ⟨l₁, f₁, hf₁⟩ := cofiltBnd Finset.univ k₀ la fa
  let Q₁ := cmP ℐ Z l₁ f₁; let α₁ := cmL c ℐ eZk₀ l₁ f₁
  let cπ := cechComplexFunctor_map_f_π (A := Ab.{u}) Wk₀
  have hs₁_ex (a) : ∃ s₁ : Q₁.obj (op (PW a)), α₁.app (op (PW a)) s₁ = Pi.π Tlim a z := by
    obtain ⟨ha, hha⟩ := hf₁ a (Finset.mem_univ a); subst hha
    exact ⟨(cmS ℐ Z (fa a) ha).app (op (PW a)) (sa a), (cH (cA (fun τ ↦ τ.app (op _)) (cmS_L c ℐ
      eZk₀ (fa a) ha)) (sa a)).trans (hsa a)⟩
  choose s₁ hs₁ using hs₁_ex; let T₁ (a' : Ix (n + 1)) := Q₁.obj (op (PW a'))
  let z₁ : (C.obj Q₁).X (n + 1) := piAb_mk T₁ s₁
  have hz₁_lim : (C.map α₁).f (n + 1) z₁ = z := piAb_ext Tlim fun a ↦ (cH (cπ Q₁ α₁ (n + 1) a)
    z₁).trans <| (cA (α₁.app _) (piAb_mk_π T₁ s₁ a)).trans (hs₁ a)
  let w₁ := (C.obj Q₁).d (n + 1) (n + 2) z₁; let W₁ (b' : Ix (n + 2)) := Q₁.obj (op (PW b'))
  let Wlim (b' : Ix (n + 2)) := Qlim.obj (op (PW b'))
  have hw₁_lim : (C.map α₁).f (n + 2) w₁ = 0 := (cH ((C.map α₁).comm (n + 1) (n + 2)) z₁).symm.trans
    <| (cA ((C.obj Qlim).d (n + 1) (n + 2)) hz₁_lim).trans hz
  have hwk (b : Ix (n + 2)) : ∃ (lb : I) (gb : lb ⟶ l₁), (ℐ.map gb).hom.app _ (Pi.π W₁ b w₁) = 0
    := by
    refine lmI c hc ℐ (qbc (D.map f₁) (qMk (PW b).left (qcqs_pi_over Wk₀ hWk₀ (n + 2) b))) _ ?_
    have h0 : α₁.app (op (PW b)) (Pi.π W₁ b w₁) = 0 := (cH (cπ Q₁ α₁ (n + 2) b) w₁).symm.trans <|
      (cA (Pi.π Wlim b) hw₁_lim).trans (map_zero (Pi.π Wlim b).hom)
    exact (shIH (lS c ℐ) (cbc c f₁ (PW b).left) _).symm.trans <| (cA (L.obj.map (cbc c f₁ (PW
      b).left).inv.op) h0).trans (map_zero _)
  choose lb gb hgb using hwk; obtain ⟨l₂, g₂, hg₂⟩ := cofiltBnd Finset.univ l₁ lb gb
  let Q₂ := cmP ℐ Z l₂ (g₂ ≫ f₁); let β := cmS ℐ Z f₁ g₂; let α₂ := cmL c ℐ eZk₀ l₂ (g₂ ≫ f₁)
  let z₂ := (C.map β).f (n + 1) z₁
  have hz₂ : (C.obj Q₂).d (n + 1) (n + 2) z₂ = 0 := by
    rw [show (C.obj Q₂).d _ _ z₂ = (C.map β).f (n + 2) w₁ from cH ((C.map β).comm (n + 1) (n + 2))
      z₁]
    refine piAb_ext (fun b' : Ix (n + 2) ↦ Q₂.obj (op (PW b'))) fun b ↦ ((cH (cπ Q₁ β (n + 2) b)
      w₁).trans ?_).trans (map_zero _).symm
    obtain ⟨hb, hhb⟩ := hg₂ b (Finset.mem_univ b)
    exact (cA ((ℐ.sheaf l₂).obj.map _) (csMapZero ℐ hhb (hgb b))).trans (map_zero _)
  have hEx₂ : (C.obj Q₂).ExactAt (n + 1) := by
    let d := D.map (g₂ ≫ f₁); have := preservesFiniteLimits_smallEtaleBaseChange d
    have hP₂ (r) (a : Ix r) : IsIso (piComparison (Over.post (sb d)) fun j ↦ Wk₀ (a j)) :=
      have := presProdOver (sb d) Z (r + 1); inferInstance
    dsimp only [C, Q₂, cmP]; rw [Functor.exactAt_cechComplexFunctor_obj_comp_iff (Over.post (sb d)
      (X := Z)) Wk₀ _ hP₂ (n + 1)]
    have := hℐ l₂
    exact @exactAt_cechComplexFunctor_obj_of_injective _ _ _ _ _ _ (injOver _ (ℐ.sheaf l₂)) n
  obtain ⟨y, hy⟩ := (ab_exact_iff _).mp ((exactAt_iff' _ n _ _ (by simp) (by simp)).mp hEx₂) z₂ hz₂
  let f2 := C.map α₂
  refine ⟨f2.f n y, (cH (f2.comm n (n + 1)) y).trans <| (cA (f2.f (n + 1)) hy).trans <|
    (cH (show (C.map β).f (n + 1) ≫ f2.f (n + 1) = (C.map α₁).f (n + 1) by
      rw [← comp_f, ← C.map_comp, cmS_L c ℐ eZk₀ f₁ g₂]) z₁).trans hz₁_lim⟩
private lemma subHInj [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)] (c : Cone D) (hc : IsLimit c)
    (ℐ : CS D) (hℐ : ∀ i, Injective (ℐ.sheaf i)) (q : ℕ) : Subsingleton (H (lS c ℐ) (q + 1)) := by
  let i₀ : I := IsCofiltered.nonempty.some
  have hTop : Modeled c (etaleTop c.pt) := ⟨i₀, qTop _, ⟨(tBC (c.π.app i₀)).uniqueUpToIso (tTop _)⟩⟩
  have := subsingleton_H'_of_cech_exact (Modeled c) (ModeledCover c) (mRef c hc)
    (fun U _ _ V hV k a ↦ mProd c U V hV k a) (lS c ℐ)
    (fun U _ m V hV n ↦ cech_ex_injLim c hc ℐ hℐ U m V hV n) q (etaleTop c.pt) hTop
  exact (Sheaf.cohomologyPresheafObjIsoH (lS c ℐ) (q + 1) (tTop
    c.pt)).addCommGroupIsoToAddEquiv.symm.subsingleton
end CechModel
private lemma eq0T {X : Scheme.{u}} (F : EtSh X) {T₁ T₂ : X.Etale}
    (hT₁ : IsTerminal T₁) (hT₂ : IsTerminal T₂) (x : H F 0) :
    H.equiv₀ F hT₂ x = F.obj.map (hT₁.uniqueUpToIso hT₂).inv.op (H.equiv₀ F hT₁ x) := by
  obtain ⟨g, rfl⟩ := Abelian.Ext.addEquiv₀.symm.surjective x; let e := hT₁.uniqueUpToIso hT₂
  simp only [H.equiv₀, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  change uZ _ ((constantSheafAdj _ _ hT₂).homEquiv _ _ g) = F.obj.map e.inv.op (uZ _
    ((constantSheafAdj _ _ hT₁).homEquiv _ _ g))
  rw [show (constantSheafAdj (etT X) Ab.{u} hT₂).homEquiv _ _ g = (constantSheafAdj (etT X) Ab.{u}
    hT₁).homEquiv _ _ g ≫ F.obj.map e.inv.op by
    rw [Adjunction.homEquiv_apply, Adjunction.homEquiv_apply, assoc]
    change (constantSheafAdj _ _ hT₂).unit.app _ ≫ g.hom.app (op T₂) =
      (constantSheafAdj _ _ hT₁).unit.app _ ≫ g.hom.app (op T₁) ≫ F.obj.map e.inv.op
    rw [← g.hom.naturality e.inv.op, ← assoc, constantSheafAdj_unit_natural hT₂ hT₁ e.inv]]; rfl
private lemma eq0M {X : Scheme.{u}} {F G : EtSh X} (φ : F ⟶ G) {T : X.Etale} (hT : IsTerminal T) (x
    : H F 0) : H.equiv₀ G hT (H.map φ 0 x) = φ.hom.app (op T) (H.equiv₀ F hT x) := by
  obtain ⟨g, rfl⟩ := Abelian.Ext.addEquiv₀.symm.surjective x
  simp only [H.equiv₀, AddEquiv.trans_apply, H.addEquiv₀_map, AddEquiv.apply_symm_apply]
  change uZ _ ((constantSheafAdj _ _ hT).homEquiv _ _ (g ≫ φ)) = φ.hom.app (op T) (uZ _
    ((constantSheafAdj _ _ hT).homEquiv _ _ g)); rw [heR]; rfl
private lemma bij_reSq {A₁ B₁ C₁ A₂ B₂ C₂ : Ab.{u}} {f₁ : A₁ ⟶ B₁} {g₁ : B₁ ⟶ C₁} {f₂ : A₂ ⟶ B₂} {g₂
    : B₂ ⟶ C₂} {α : A₁ ⟶ A₂} {β : B₁ ⟶ B₂} {γ : C₁ ⟶ C₂} (h1 : f₁ ≫ β = α ≫ f₂) (h2 : g₁ ≫ γ = β ≫
    g₂) (hfg1 : f₁ ≫ g₁ = 0) (hg1 : Function.Surjective g₁) (hg2 : Function.Surjective g₂) (hEx2 : ∀
    b, g₂ b = 0 → ∃ a, f₂ a = b) (hα : Function.Surjective α) (hβ : Function.Bijective β) :
    Function.Bijective γ := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c₁ hc₁ ↦ ?_, fun c₂ ↦ ?_⟩
  · obtain ⟨b₁, rfl⟩ := hg1 c₁
    obtain ⟨a₂, ha₂⟩ := hEx2 (β b₁) ((cH h2 b₁).symm.trans hc₁)
    obtain ⟨a₁, rfl⟩ := hα a₂; rw [← hβ.1 ((cH h1 a₁).trans ha₂)]; exact cH hfg1 a₁
  · obtain ⟨b₂, rfl⟩ := hg2 c₂; obtain ⟨b₁, rfl⟩ := hβ.2 b₂; exact ⟨g₁ b₁, cH h2 b₁⟩
private def cohDMap {I : Type u} [SmallCategory I] (D : I ⥤ Scheme.{u}) {ℱ 𝒢 : CS D}
    (φ : ℱ.Hom 𝒢) (q : ℕ) : cD D ℱ q ⟶ cD D 𝒢 q :=
  ⟨fun i ↦ ofHom (H.map (φ.app i.unop) q), fun {j i} f ↦ hom_ext _ _ fun x ↦ by
    change H.map (φ.app i.unop) q (H.map (tM ℱ f.unop) q (hM (D.map f.unop) _ q x)) =
      H.map (tM 𝒢 f.unop) q (hM (D.map f.unop) _ q (H.map (φ.app j.unop) q x))
    rw [smallEtaleHMap_naturality (D.map f.unop) (φ.app j.unop) q x,
      ← H.map_comp_apply, ← H.map_comp_apply, tM_nat φ f.unop]⟩
private lemma bij_cohDesc {I : Type u} [SmallCategory I] [IsCofiltered I]
    {D : I ⥤ Scheme.{u}} [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)] (c : Cone D) (hc : IsLimit c)
    (q : ℕ) : ∀ ℱ : CS D, Function.Bijective (colimit.desc (cD D ℱ q) (cC c ℱ q)) := by
  induction q with
  | zero =>
    intro ℱ; let L := lS c ℱ; let D0 := cD D ℱ 0; let C0 := cC c ℱ 0
    let Fi (i : I) := ℱ.sheaf i; let top (i : I) := etaleTop (D.obj i)
    let eT (i : I) := (tBC (c.π.app i)).uniqueUpToIso (tTop c.pt)
    have hι0 (i : I) (x : H (Fi i) 0) : H.equiv₀ L (tTop c.pt) (C0.ι.app (op i) x) = L.obj.map (eT
      i).inv.op (lm c ℱ i (top i) (H.equiv₀ (Fi i) (tTop (D.obj i)) x)) := (eq0T L (tBC (c.π.app i))
      (tTop c.pt) _).trans <| cA _ <| (eq0M (colimit.ι (lD c ℱ) (op i)) (tBC (c.π.app i)) _).trans
      <| (cA ((colimit.ι (lD c ℱ) (op i)).hom.app _) (equiv₀_smallEtaleHMap (c.π.app i) (Fi i)
      x)).trans <| (comp_apply _ _ _).symm.trans (cH (lmE c ℱ i (top i)).symm _)
    have hmap0 {j i : I} (f : j ⟶ i) (x : H (Fi i) 0) : H.equiv₀ (Fi j) (tBC (D.map f)) (D0.map f.op
      x) = (ℱ.map f).hom.app (op (top i)) (H.equiv₀ (Fi i) (tTop (D.obj i)) x) := by
      change H.equiv₀ (Fi j) (tBC (D.map f)) (H.map (tM ℱ f) 0 (hM (D.map f) _ 0 x)) = _
      rw [eq0M, equiv₀_smallEtaleHMap]
      have h := cA (fun α : Fi i ⟶ (eF (D.map f)).obj (Fi j) ↦ α.hom.app (op (top i))) ((eA (D.map
        f)).homEquiv_unit _ _ (tM ℱ f))
      rw [apply_symm_apply] at h; exact (comp_apply _ _ _).symm.trans (cH h.symm _)
    refine ⟨(injective_iff_map_eq_zero _).2 fun u hu ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨i_op, x, rfl⟩ := filtEx D0 u
      have hsec0 : lm c ℱ i_op.unop (top i_op.unop) (H.equiv₀ (Fi i_op.unop) (tTop (D.obj
        i_op.unop)) x) = 0 := by
        have h2 := cA (L.obj.map (eT i_op.unop).hom.op) ((hι0 i_op.unop x).symm.trans
          ((cA _ ((cH (colimit.ι_desc C0 i_op) x).symm.trans hu)).trans (map_zero _)))
        dsimp only [L] at h2; rwa [map_zero, shHI] at h2
      obtain ⟨j, f, hf⟩ := lmI c hc ℱ (qTop (D.obj i_op.unop)) _ hsec0
      rw [← cH (colimit.w D0 f.op) x, comp_apply, (H.equiv₀ (Fi j) (tBC (D.map f))).injective
        ((hmap0 f x).trans (hf.trans (map_zero _).symm))]; exact map_zero _
    · obtain ⟨i₀⟩ := IsCofiltered.nonempty (C := I)
      obtain ⟨l, f, s, hs⟩ := lmS c hc ℱ (qTop _) (L.obj.map (eT i₀).hom.op (H.equiv₀ L (tTop _) y))
      let eL := (tBC (D.map f)).uniqueUpToIso (tTop (D.obj l))
      let x := (H.equiv₀ (Fi l) (tTop (D.obj l))).symm ((Fi l).obj.map eL.inv.op s)
      refine ⟨colimit.ι D0 (op l) x, (H.equiv₀ L (tTop c.pt)).injective <| ?_⟩
      change H.equiv₀ L (tTop c.pt) ((colimit.ι D0 (op l) ≫ colimit.desc D0 C0) x) = _
      rw [colimit.ι_desc]; refine (hι0 l x).trans ?_
      rw [AddEquiv.apply_symm_apply, lmNa c ℱ l eL.inv s, shMap, (IsTerminal.ofIso (tBC (c.π.app
        i₀)) (cbc c f (top i₀))).hom_ext ((eT l).inv ≫ (sb (c.π.app l)).map eL.inv) ((eT i₀).inv ≫
        (cbc c f (top i₀)).hom), ← shMap, hs, shIH]
  | succ q ih =>
    intro ℱ
    suffices ∀ (ℐ 𝒬 : CS D) (ι : ℱ.Hom ℐ) (π : ℐ.Hom 𝒬) (h0 : ∀ i, ι.app i ≫ π.app i = 0)
        (_ : ∀ i, (ShortComplex.mk (ι.app i) (π.app i) (h0 i)).ShortExact)
        (h0inf : lM c ι ≫ lM c π = 0) (_ : (ShortComplex.mk (lM c ι) (lM c π) h0inf).ShortExact)
        (_ : ∀ i, Injective (ℐ.sheaf i)) (_ : Subsingleton (H (lS c ℐ) (q + 1))),
        Function.Bijective (colimit.desc (cD D ℱ (q + 1)) (cC c ℱ (q + 1))) from
      let ι := iCSι ℱ; this (iCS ℱ) (ckS ι) ι (ckπ ι) (fun i ↦ cokernel.condition _)
        (fun i ↦ by have := monoIι ℱ i; exact cokernelSequence_shortExact _) (lMc c ι) (seLim c ι
                      (monoIι ℱ)) (inj_iCS ℱ) (subHInj c hc _ (inj_iCS ℱ) q)
    intro ℐ 𝒬 ι π h0 hSi h0inf hSinf hInj hLI
    let δNat : cD D 𝒬 q ⟶ cD D ℱ (q + 1) := ⟨fun i ↦ ofHom (H.δ (hSi i.unop) q (q + 1) rfl), fun {j
      i} f ↦ hom_ext _ _ fun x ↦ (smallEtaleHMap_δ (D.map f.unop) (hSi j.unop) (hSi i.unop)
      (ShortComplex.Hom.mk (tM ℱ f.unop) (tM ℐ f.unop) (tM 𝒬 f.unop) (tM_nat ι f.unop) (tM_nat π
      f.unop)) q (q + 1) rfl x).symm⟩
    refine bij_reSq (f₁ := colimMap (cohDMap D π q)) (g₁ := colimMap δNat) (f₂ := ofHom (H.map (lM c
      π) q)) (g₂ := ofHom (H.δ hSinf q (q + 1) rfl)) ?_ ?_ ?_ ?_ (H.δ_surjective hSinf q (q + 1) rfl
      hLI) (fun b hb ↦ (H.exact_map_δ hSinf q (q + 1) rfl b).1 hb) (ih ℐ).2 (ih 𝒬)
    · refine colimit.hom_ext fun i ↦ (ι_colimMap_assoc (cohDMap D π q) i _).trans <|
        (cA (_ ≫ ·) (colimit.ι_desc (cC c 𝒬 q) i)).trans <| Eq.trans (hom_ext _ _ fun x ↦ ?_)
          (colimit.ι_desc_assoc (cC c ℐ q) i _).symm
      let y : H ((lD c ℐ).obj i) q := hM (c.π.app i.unop) (ℐ.sheaf i.unop) q x
      change H.map (colimit.ι (lD c 𝒬) i) q (hM (c.π.app i.unop) _ q (H.map (π.app i.unop) q x)) =
        H.map (colimMap (lDM c π)) q (H.map (colimit.ι (lD c ℐ) i) q y)
      exact (cA (H.map (colimit.ι (lD c 𝒬) i) q) (smallEtaleHMap_naturality (c.π.app i.unop) (π.app
        i.unop) q x)).trans <| (H.map_comp_apply ((lDM c π).app i) (colimit.ι (lD c 𝒬) i)
        y).symm.trans <| (cA (fun φ ↦ H.map φ q y) (ι_colimMap (lDM c π) i).symm).trans
        (H.map_comp_apply (colimit.ι (lD c ℐ) i) (colimMap (lDM c π)) y)
    · refine colimit.hom_ext fun i ↦ (ι_colimMap_assoc δNat i _).trans <|
        (cA (_ ≫ ·) (colimit.ι_desc (cC c ℱ (q + 1)) i)).trans <| Eq.trans ?_ (colimit.ι_desc_assoc
          (cC c 𝒬 q) i _).symm
      exact hom_ext _ _ fun x ↦ smallEtaleHMap_δ (c.π.app i.unop) (hSi i.unop) hSinf
        (ShortComplex.Hom.mk (colimit.ι (lD c ℱ) i) (colimit.ι (lD c ℐ) i) (colimit.ι (lD c 𝒬) i)
          (ι_colimMap (lDM c ι) i) (ι_colimMap (lDM c π) i)) q (q + 1) rfl x
    · refine colimit.hom_ext fun i ↦ (ι_colimMap_assoc (cohDMap D π q) i (colimMap δNat)).trans <|
        (cA (_ ≫ ·) (ι_colimMap δNat i)).trans <| (assoc _ _ _).symm.trans <|
        (cA (· ≫ colimit.ι (cD D ℱ (q + 1)) i) (hom_ext _ _ fun x ↦ (H.exact_map_δ (hSi i.unop) q (q
          + 1) rfl _).2 ⟨x, rfl⟩)).trans <| Limits.zero_comp.trans Limits.comp_zero.symm
    · intro u; obtain ⟨i, x, rfl⟩ := filtEx _ u; have := hInj i.unop
      obtain ⟨a, rfl⟩ := H.δ_surjective (hSi _) q (q + 1) rfl (subsingleton_of_injective _ _ _) x
      exact ⟨colimit.ι (cD D 𝒬 q) i a, cH (ι_colimMap δNat i) a⟩
end PrivCoh
/-- **SGA 4 Exposé VII §5.8 (Filtered limits of QCQS small étale cohomology).** -/
def isColimitEtaleCohomologyCocone {I : Type u} [SmallCategory I] [IsCofiltered I] {D : I ⥤
    Scheme.{u}} [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] [∀ i, CompactSpace (D.obj i)] [∀ i,
    QuasiSeparatedSpace (D.obj i)] (c : Cone D) (hc : IsLimit c) (ℱ : CompatibleEtaleSheaf D) (q :
    ℕ) : IsColimit (etaleCohomologyCocone c ℱ q) := by
  have : IsIso (colimit.desc (etaleCohomologyDiagram D ℱ q) (etaleCohomologyCocone c ℱ q)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bij_cohDesc c hc q ℱ)
  exact IsColimit.ofIsoColimit (colimit.isColimit (etaleCohomologyDiagram D ℱ q))
    (Cocone.ext (asIso (colimit.desc _ _)) fun i ↦ colimit.ι_desc _ i)
/-- The canonical isomorphism `colim_i H^q_ét(D.obj i, ℱ_i) ≅ H^q_ét(c.pt, limitEtaleSheaf c ℱ)`. -/
def etaleCohomologyFilteredColimitIso {I : Type u} [SmallCategory I] [IsCofiltered I] {D : I ⥤
    Scheme.{u}} [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] [∀ i, CompactSpace (D.obj i)] [∀ i,
    QuasiSeparatedSpace (D.obj i)] (c : Cone D) (hc : IsLimit c) (ℱ : CompatibleEtaleSheaf D) (q :
    ℕ) : colimit (etaleCohomologyDiagram D ℱ q) ≅ AddCommGrpCat.of (H (limitEtaleSheaf c ℱ) q) :=
  (colimit.isColimit (etaleCohomologyDiagram D ℱ q)).coconePointUniqueUpToIso
    (isColimitEtaleCohomologyCocone c hc ℱ q)
private lemma pb_comp_id {X Y : Scheme.{u}} (e : X ⟶ X) (p : X ⟶ Y) (he : e = 𝟙 X) (h : e ≫ p = p)
    (F : EtSh Y) : (bC e p).inv.app F ≫ (bE h).hom.app F = (bE he).hom.app ((eB p).obj F) ≫ (bI
    X).hom.app ((eB p).obj F) := by
  let Fp := (eB p).obj F
  rw [show (bC e p).inv.app F = ((bC e p).app F).inv from rfl, Iso.inv_comp_eq]
  apply ((eA (e ≫ p)).homEquiv F Fp).injective
  rw [show ((bC e p).app F).hom = (bC e p).hom.app F from rfl, ← comp_id ((bE h).hom.app F),
    adjEq h (𝟙 _), adjComp e p, cHE_app, adjEq he, ← comp_id ((bI X).hom.app _),
    smallEtaleAdj_homEquiv_pullbackId, heR, heR, assoc, assoc, ← (eF p).map_comp_assoc]
  have h1 := cA (· ≫ (pE h).inv.app _) (pf_coh_idl e p he h Fp)
  simp only [assoc, hom_inv_id_app, comp_id, id_comp] at h1
  rw [← pES he] at h1; dsimp only [Functor.id_obj]; rw [← h1]
private lemma pb_coh {W X Y Z : Scheme.{u}} (f : W ⟶ X) (g : X ⟶ Y) (p : Y ⟶ Z) {fg : W ⟶ Y} (hfg :
    f ≫ g = fg) {gp : X ⟶ Z} (hgp : g ≫ p = gp) {fgp : W ⟶ Z} (h1 : fg ≫ p = fgp) (h2 : f ≫ gp =
    fgp) (F : EtSh Z) : (bE hfg.symm).hom.app ((eB p).obj F) ≫ (bC f g).hom.app ((eB p).obj F) ≫ (eB
    f).map ((bC g p).inv.app F ≫ (bE hgp).hom.app F) ≫ (bC f gp).inv.app F ≫ (bE h2).hom.app F = (bC
    fg p).inv.app F ≫ (bE h1).hom.app F := by
  subst hfg hgp h1; let Fp := (eB p).obj F; let G := (eB ((f ≫ g) ≫ p)).obj F
  simp only [bEr, id_comp, comp_id]; rw [← cancel_epi ((bC f g).inv.app Fp), inv_hom_id_app_assoc,
    ← cancel_epi ((eB f).map ((bC g p).hom.app F)), ← (eB f).map_comp_assoc, hom_inv_id_app,
    (eB f).map_id, id_comp, ← cancel_epi ((bC f (g ≫ p)).hom.app F), hom_inv_id_app_assoc]
  apply ((eA (f ≫ g ≫ p)).homEquiv F G).injective
  have hFG : ((eA g).comp (eA f)).homEquiv Fp G ((bC f g).inv.app Fp ≫ (bC (f ≫ g) p).inv.app F) =
      (eA (f ≫ g)).homEquiv Fp G ((bC (f ≫ g) p).inv.app F) ≫ (pC f g).hom.app G := by
    rw [show (pC f g).hom.app G = ((pC f g).app G).hom from rfl, ← Iso.comp_inv_eq]
    exact (adjComp f g _).symm.trans (by rw [← assoc, hom_inv_id_app, id_comp])
  have hFGP : ((eA p).comp (eA (f ≫ g))).homEquiv F G ((bC (f ≫ g) p).inv.app F) =
      (eA ((f ≫ g) ≫ p)).homEquiv F G (𝟙 G) ≫ (pC (f ≫ g) p).hom.app G := by
    rw [show (pC (f ≫ g) p).hom.app G = ((pC (f ≫ g) p).app G).hom from rfl, ← Iso.comp_inv_eq]
    exact (adjComp (f ≫ g) p _).symm.trans (by rw [hom_inv_id_app])
  rw [← comp_id ((bE h2).hom.app F), adjEq h2 (𝟙 _), adjComp f _, cHE_app, heL, adjComp g p,
    cHE_app]
  dsimp only [Functor.comp_obj]
  rw [← cHE_app (eA g) (eA f), hFG, heR, ← cHE_app (eA p) (eA (f ≫ g)), hFGP, pES h2 G]
  simp only [assoc]
  have hstep := cA (· ≫ (pC f _).inv.app G) (pfi_coh_comp f (f ≫ g) _ g p (g ≫ p) rfl rfl rfl h2 G)
  simp only [pEr, id_comp, comp_id, assoc, hom_inv_id_app] at hstep; exact cA (_ ≫ ·) hstep
/-- Compatible étale sheaf system obtained by pulling back `F` on `S` along `p i : D.obj i ⟶ S`. -/
@[expose] def pullbackCompatibleEtaleSheaf {I : Type u} [SmallCategory I] {D : I ⥤ Scheme.{u}}
    {S : Scheme.{u}} (p : ∀ i, D.obj i ⟶ S) (hp : ∀ {i j} (f : i ⟶ j), D.map f ≫ p j = p i)
    (F : Sheaf (Scheme.smallEtaleTopology S) AddCommGrpCat.{u}) : CompatibleEtaleSheaf D :=
  ⟨fun i ↦ (smallEtalePullback AddCommGrpCat.{u} (p i)).obj F,
   fun {i j} f ↦ (smallEtaleAdjunction _ (D.map f)).homEquiv _ _
    ((smallEtalePullbackComp (D.map f) (p j)).inv.app F ≫ (smallEtalePullbackEq (hp f)).hom.app F),
   fun i ↦ by
     rw [pb_comp_id (D.map (𝟙 i)) (p i) (D.map_id i) (hp (𝟙 i)) F, adjEq (D.map_id i),
       ← comp_id ((bI (D.obj i)).hom.app _), smallEtaleAdj_homEquiv_pullbackId]
     dsimp only [Functor.id_obj]; rw [id_comp, pES],
   fun {i j k} f g ↦ by
     rw [← pb_coh (D.map f) (D.map g) (p k) (D.map_comp f g).symm (hp g) (hp (f ≫ g)) (hp f) F,
       adjEq (D.map_comp f g), adjComp (D.map f) (D.map g), cHE_app, heL, heR, pES]; rfl⟩
/-- For a pullback system `p i^* F`, the limit sheaf on `c.pt` is isomorphic to `p_lim^* F`. -/
def limitEtaleSheafPullbackIso {I : Type u} [SmallCategory I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
    (c : Cone D) {S : Scheme.{u}} (p : ∀ i, D.obj i ⟶ S) (hp : ∀ {i j} (f : i ⟶ j), D.map f ≫ p j =
    p i) (p_lim : c.pt ⟶ S) (hp_lim : ∀ i, c.π.app i ≫ p i = p_lim) (F : Sheaf
    (Scheme.smallEtaleTopology S) AddCommGrpCat.{u}) : limitEtaleSheaf c
    (pullbackCompatibleEtaleSheaf p hp F) ≅ (smallEtalePullback AddCommGrpCat.{u} p_lim).obj F := by
  let eDiag : limitEtaleSheafDiagram c (pullbackCompatibleEtaleSheaf p hp F) ≅ (Functor.const
    Iᵒᵖ).obj ((eB p_lim).obj F) := NatIso.ofComponents (fun i ↦ (bC (c.π.app i.unop) (p
    i.unop)).symm.app F ≪≫ (bE (hp_lim i.unop)).app F) fun {i j} f ↦ (cA (fun ψ ↦ ((bE (c.w
    f.unop).symm).hom.app _ ≫ (bC (c.π.app j.unop) (D.map f.unop)).hom.app _ ≫ (eB (c.π.app
    j.unop)).map ψ) ≫ (bC (c.π.app j.unop) (p j.unop)).inv.app F ≫ (bE (hp_lim j.unop)).hom.app F)
    (Equiv.symm_apply_apply ((eA (D.map f.unop)).homEquiv _ _) _)).trans <| ((assoc _ _ _).trans <|
    (cA (_ ≫ ·) (assoc _ _ _)).trans <| pb_coh (c.π.app j.unop) (D.map f.unop) (p i.unop) (c.w
    f.unop) (hp f.unop) (hp_lim i.unop) (hp_lim j.unop) F).trans (comp_id _).symm
  let i₀ : I := IsCofiltered.nonempty.some
  exact HasColimit.isoOfNatIso eDiag ≪≫
    (colimit.isColimit ((Functor.const Iᵒᵖ).obj ((eB p_lim).obj F))).coconePointUniqueUpToIso
      (⟨fun s ↦ s.ι.app (op i₀), fun s j ↦ by
        obtain ⟨k, fa, fb, _⟩ := IsCofilteredOrEmpty.cone_objs j.unop i₀
        exact (id_comp _).trans ((by simpa using (s.w fb.op).symm : s.ι.app (op i₀) = s.ι.app (op
          k)).trans (by simpa using (s.w fa.op) : s.ι.app (op k) = s.ι.app j)),
       fun _ _ hm ↦ (id_comp _).symm.trans (hm (op i₀))⟩ : IsColimit ⟨(eB p_lim).obj F, ⟨fun _ ↦ 𝟙
         _, fun _ _ _ ↦ by simp⟩⟩)
/-- **SGA 4 Exposé VII §5.8 (Pullback sheaf form).** -/
def etaleCohomologyPullbackFilteredColimitIso {I : Type u} [SmallCategory I] [IsCofiltered I] {D : I
    ⥤ Scheme.{u}} [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] [∀ i, CompactSpace (D.obj i)] [∀ i,
    QuasiSeparatedSpace (D.obj i)] (c : Cone D) (hc : IsLimit c) {S : Scheme.{u}} (p : ∀ i, D.obj i
    ⟶ S) (hp : ∀ {i j} (f : i ⟶ j), D.map f ≫ p j = p i) (p_lim : c.pt ⟶ S) (hp_lim : ∀ i, c.π.app i
    ≫ p i = p_lim) (F : Sheaf (Scheme.smallEtaleTopology S) AddCommGrpCat.{u}) (q : ℕ) : colimit
    (etaleCohomologyDiagram D (pullbackCompatibleEtaleSheaf p hp F) q) ≅ AddCommGrpCat.of (H
    ((smallEtalePullback AddCommGrpCat.{u} p_lim).obj F) q) := etaleCohomologyFilteredColimitIso c
    hc (pullbackCompatibleEtaleSheaf p hp F) q ≪≫ (Sheaf.functorH (Scheme.smallEtaleTopology c.pt)
    q).mapIso (limitEtaleSheafPullbackIso c p hp p_lim hp_lim F)
/-- **SGA 4 Exposé VII §5.8 for projective space `ℙ^{N-1}` over a cofiltered base.** -/
def etaleCohomologyProjSpaceFilteredColimitIso {I : Type u} [SmallCategory I] [IsCofiltered I] {D :
    I ⥤ Scheme.{u}} [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] [∀ i, CompactSpace (D.obj i)] [∀ i,
    QuasiSeparatedSpace (D.obj i)] (c : Cone D) (hc : IsLimit c) {S : Scheme.{u}} (N : ℕ) (s : ∀ i,
    D.obj i ⟶ S) (hs : ∀ {i j} (f : i ⟶ j), D.map f ≫ s j = s i) (s_lim : c.pt ⟶ S) (hs_lim : ∀ i,
    c.π.app i ≫ s i = s_lim) (F : Sheaf (Scheme.smallEtaleTopology (projSpaceOver S N))
    AddCommGrpCat.{u}) (q : ℕ) : colimit (etaleCohomologyDiagram (projSpaceOverDiagram D N)
    (pullbackCompatibleEtaleSheaf (fun i ↦ projSpaceOverMap (s i) N) (fun f ↦ (projSpaceOverMap_comp
    (D.map f) (s _) N).symm.trans (congrArg (projSpaceOverMap · N) (hs f))) F) q) ≅ AddCommGrpCat.of
    (H ((smallEtalePullback AddCommGrpCat.{u} (projSpaceOverMap s_lim N)).obj F) q) := by
  let P := projSpaceOverDiagram D N; let pm {A B : Scheme.{u}} (g : A ⟶ B) := projSpaceOverMap g N
  have (i j : I) (f : i ⟶ j) : IsAffineHom (P.map f) := isAffineHom_projSpaceOverMap (D.map f) N
  have (i : I) : CompactSpace (P.obj i) := compactSpace_projSpaceOver (D.obj i) N
  have (i : I) : QuasiSeparatedSpace (P.obj i) := quasiSeparatedSpace_projSpaceOver (D.obj i) N
  exact etaleCohomologyPullbackFilteredColimitIso (projSpaceOverCone D c N)
    (isLimitProjSpaceOverCone D c hc N) _ _ (pm s_lim) (fun i ↦ (projSpaceOverMap_comp (c.π.app i)
    (s i) N).symm.trans (congrArg pm (hs_lim i))) F q
end PaperLib.EtaleCohomology
