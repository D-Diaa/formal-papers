/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.FinitePushforwardStalk

import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import TauCeti.AlgebraicGeometry.Sites.Etale.GeometricPoint
import TauCeti.FieldTheory.IsSepClosed
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.Henselian.Quotient
import TauCeti.RingTheory.Henselian.Semiperfect
import TauCeti.RingTheory.StrictHenselization.Henselian
import TauCeti.RingTheory.StrictHenselization.Map
import TauCeti.RingTheory.StrictHenselization.MaximalIdeal

/-!
# Finite Base Change on the Small Étale Site (SGA 4 VIII §5.6)

This module proves the **Finite Base Change Theorem** (SGA 4, Exposé VIII, §5.6) unconditionally
on the small étale site `Scheme.smallEtaleTopology` with cohomology `Sheaf.H`:

* `smallEtaleBaseChangeHom`: the canonical Beck–Chevalley base-change morphism
  `π^* (f_* F) ⟶ f'_* (π'^* F)` associated to any commuting square `π' ≫ f = f' ≫ π`.
* `smallEtaleBaseChangeHom_naturality`: naturality of `smallEtaleBaseChangeHom` in `F`.
* `isLocalRing_tensorProduct_of_finite_strictHenselian`: if `A →+* A'` is a local homomorphism
  from a strictly Henselian local ring `A` to a Henselian local ring `A'` and `B` is a finite
  local `A`-algebra, then `B ⊗_A A'` is local and `B →+* B ⊗_A A'` is a local homomorphism.
* `isIso_smallEtaleBaseChangeHom_of_isFinite` and `finiteBaseChangeIso`: for every Cartesian square
  `IsPullback π' f' f π` with `[IsFinite f]` and every abelian small-étale sheaf `F` on `X`, the
  canonical Beck–Chevalley morphism `π^* (f_* F) ⟶ f'_* (π'^* F)` is an isomorphism.
* `finiteBaseChangeCohomologyAddEquiv`: the resulting cohomology isomorphism
  `H^q_ét(Y', π^* (f_* F)) ≃+ H^q_ét(X', π'^* F)` in every degree `q : ℕ`.

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4*, Tome 2, Exposé VIII §5 (LNM 270, 1972).
* J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980, Ch. II §3 and Ch. VI §2.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct
open Category (assoc id_comp comp_id)
open scoped AlgebraicGeometry.Scheme

universe u

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

private abbrev Ab := AddCommGrpCat.{u}

private abbrev EtSh (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{u}

private abbrev cA := @congrArg

private abbrev cH := @ConcreteCategory.congr_hom

private abbrev crH := @CommRingCat.ofHom.{u}

private abbrev oMk := @MorphismProperty.Over.homMk

private abbrev etMk := @Scheme.Etale.mk.{u}

private abbrev ptEt := @Scheme.pointSmallEtale.{u}

private abbrev eB {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtalePullback Ab.{u}

private abbrev eF {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtalePushforward Ab.{u}

private abbrev eA {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtaleAdjunction Ab.{u}

private abbrev sbc {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtaleBaseChange

private abbrev sbcP {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  PaperLib.EtaleCohomology.smallEtaleBaseChangeProj f

private abbrev pbI {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback f

private def ptSheafFiberObjIso {X : Scheme.{u}} {Φ₁ Φ₂ : X.smallEtaleTopology.Point} (e : Φ₁ ≅ Φ₂)
    (H : EtSh.{u} X) : Φ₂.sheafFiber.obj H ≅ Φ₁.sheafFiber.obj H where
  hom := e.hom.sheafFiber.app H
  inv := e.inv.sheafFiber.app H
  hom_inv_id := by
    change (e.hom.sheafFiber ≫ e.inv.sheafFiber).app H = 𝟙 _
    rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, e.inv_hom_id,
      GrothendieckTopology.Point.Hom.sheafFiber_id]; rfl
  inv_hom_id := by
    change (e.inv.sheafFiber ≫ e.hom.sheafFiber).app H = 𝟙 _
    rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, e.hom_inv_id,
      GrothendieckTopology.Point.Hom.sheafFiber_id]; rfl

private lemma ptSheafFiberObjIso_eqToIso_toPresheafFiber {X : Scheme.{u}}
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] {x₁ x₂ : Spec (.of Ω) ⟶ X} (h : x₁ = x₂)
    (H : EtSh.{u} X) (V : X.Etale) (v : (ptEt x₂).fiber.obj V) (s : H.obj.obj (op V)) :
    (ptSheafFiberObjIso (eqToIso (congrArg ptEt h)) H).hom
        ((ptEt x₂).toPresheafFiber V v H.obj s) =
      (ptEt x₁).toPresheafFiber V (Over.homMk v.left ((Over.w v).trans h.symm)) H.obj s := by
  subst h
  simp only [eqToIso_refl, ptSheafFiberObjIso, Iso.refl_hom,
    GrothendieckTopology.Point.Hom.sheafFiber_id, NatTrans.id_app]
  exact cA (fun u ↦ (ptEt x₁).toPresheafFiber V u H.obj s) (Over.OverMorphism.ext rfl)

private lemma pbI_inv_fst'' {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Etale) {T : Scheme.{u}}
    (u : T ⟶ pullback f V.hom) :
    (u ≫ (pbI f V).inv) ≫ ((sbc f).obj V).hom = u ≫ pullback.fst f V.hom := by
  rw [assoc, ← PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback_hom_fst f V,
    Iso.inv_hom_id_assoc]

private lemma pbI_inv_snd'' {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Etale) {T : Scheme.{u}}
    (u : T ⟶ pullback f V.hom) :
    (u ≫ (pbI f V).inv) ≫ sbcP f V = u ≫ pullback.snd f V.hom := by
  dsimp only [sbcP]
  rw [assoc, ← PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback_hom_snd f V,
    Iso.inv_hom_id_assoc]

private def isTerminalBaseChangeMkId {X Y : Scheme.{u}} (f : X ⟶ Y) :
    IsTerminal (f.smallEtaleBaseChange.obj (etMk (𝟙 Y))) :=
  IsTerminal.ofUniqueHom
    (fun U ↦ oMk
      (pullback.lift U.hom (U.hom ≫ f) (comp_id _).symm ≫ (pbI f (etMk (𝟙 Y))).inv)
      ((pbI_inv_fst'' f (etMk (𝟙 Y)) _).trans (pullback.lift_fst _ _ _)) trivial)
    fun U m ↦ PaperLib.EtaleCohomology.smallEtaleBaseChange_hom_ext f <| by
      have hm (g : U ⟶ f.smallEtaleBaseChange.obj (etMk (𝟙 Y))) :
          g.left ≫ sbcP f (etMk (𝟙 Y)) = U.hom ≫ f := by
        rw [← comp_id (g.left ≫ _)]
        exact (assoc g.left _ (etMk (𝟙 Y)).hom).trans <|
          (cA (g.left ≫ ·)
            (PaperLib.EtaleCohomology.smallEtaleBaseChangeProj_comp_hom f _)).trans <|
            (assoc g.left _ f).symm.trans (cA (· ≫ f) (MorphismProperty.Over.w g))
      exact (hm m).trans (hm _).symm

private lemma smallEtaleCohomologyPullback_zero_eq_unit {X Y : Scheme.{u}} (f : X ⟶ Y)
    (G : EtSh.{u} Y) (x : G.H 0) :
    Sheaf.H.equiv₀ ((eB f).obj G) (Scheme.Etale.mkIdTerminal X)
        (f.smallEtaleCohomologyPullback G 0 x) =
      ((eB f).obj G).obj.map
          ((Scheme.Etale.mkIdTerminal X).uniqueUpToIso (isTerminalBaseChangeMkId f)).hom.op
          (((eA f).unit.app G).hom.app (op (etMk (𝟙 Y)))
            (Sheaf.H.equiv₀ G (Scheme.Etale.mkIdTerminal Y) x)) := by
  have : (f.smallEtaleBaseChange.sheafPushforwardContinuous Ab.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward Ab.{u}
  have : PreservesFiniteLimits (f.smallEtaleBaseChange.sheafPullback Ab.{u}
      Y.smallEtaleTopology X.smallEtaleTopology) :=
    f.instPreservesFiniteLimitsSmallEtalePullback Ab.{u}
  let hTY := Scheme.Etale.mkIdTerminal Y; let hTX := Scheme.Etale.mkIdTerminal X
  let hTbc := isTerminalBaseChangeMkId f
  have h1' : Sheaf.H.equiv₀ ((eB f).obj G) hTbc (f.smallEtaleCohomologyPullback G 0 x) =
      ((eA f).unit.app G).hom.app (op (etMk (𝟙 Y))) (Sheaf.H.equiv₀ G hTY x) := by
    rw [show eA f = f.smallEtaleBaseChange.sheafAdjunctionContinuous Ab.{u}
          Y.smallEtaleTopology X.smallEtaleTopology from f.smallEtaleAdjunction_def Ab.{u},
      f.smallEtaleCohomologyPullback_def G 0, f.smallEtaleConstantSheafComparison_def]
    exact Sheaf.H.equiv₀_pullback_sheafPullback (J := Y.smallEtaleTopology)
      (K := X.smallEtaleTopology) f.smallEtaleBaseChange hTY hTbc G x
  have h2 (T₁ T₂ : X.Etale) (hT₁ : IsTerminal T₁) (hT₂ : IsTerminal T₂) (m : T₁ ⟶ T₂)
      (y : ((eB f).obj G).H 0) :
      ((eB f).obj G).obj.map m.op (Sheaf.H.equiv₀ ((eB f).obj G) hT₂ y) =
        Sheaf.H.equiv₀ ((eB f).obj G) hT₁ y := by
    obtain ⟨g, rfl⟩ := Abelian.Ext.addEquiv₀.symm.surjective y
    simp only [Sheaf.H.equiv₀, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
    let Z₀ := (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ))
    have hM : (constantSheafAdj X.smallEtaleTopology Ab.{u} hT₂).homAddEquiv _ _ g ≫
        ((eB f).obj G).obj.map m.op =
        (constantSheafAdj X.smallEtaleTopology Ab.{u} hT₁).homAddEquiv _ _ g :=
      ((toSheafify X.smallEtaleTopology Z₀ ≫ g.hom).naturality m.op).symm.trans <|
        (cA (· ≫ _) (rfl : Z₀.map m.op = 𝟙 _)).trans (id_comp _)
    exact cH hM (ULift.up (1 : ℤ))
  exact (h2 _ _ hTX hTbc (hTX.uniqueUpToIso hTbc).hom _).symm.trans (cA _ h1')

private lemma pfC_hom_app_app {A B C : Scheme.{u}} (g : A ⟶ B) (h : B ⟶ C) (L : EtSh.{u} A)
    (U : C.Etale) :
    ((PaperLib.EtaleCohomology.smallEtalePushforwardComp g h).hom.app L).hom.app (op U) =
      L.obj.map ((PaperLib.EtaleCohomology.smallEtaleBaseChangeComp g h).inv.app U).op := by
  have : IsIso (((PaperLib.EtaleCohomology.smallEtalePushforwardComp g h).inv.app L).hom.app
      (op U)) := (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U)).map_isIso _
  apply (cancel_mono (((PaperLib.EtaleCohomology.smallEtalePushforwardComp g h).inv.app L).hom.app
    (op U))).mp
  have hL : ((PaperLib.EtaleCohomology.smallEtalePushforwardComp g h).hom.app L).hom.app (op U) ≫
      ((PaperLib.EtaleCohomology.smallEtalePushforwardComp g h).inv.app L).hom.app (op U) =
      𝟙 (L.obj.obj (op ((sbc (g ≫ h)).obj U))) :=
    cA (fun η : (eF (g ≫ h)).obj L ⟶ _ ↦ η.hom.app (op U))
      ((PaperLib.EtaleCohomology.smallEtalePushforwardComp g h).hom_inv_id_app L)
  refine hL.trans (Eq.symm ?_)
  rw [PaperLib.EtaleCohomology.smallEtalePushforwardComp_inv_app_app]
  change L.obj.map _ ≫ L.obj.map _ = _
  rw [← L.obj.map_comp, ← op_comp, Iso.hom_inv_id_app, op_id, L.obj.map_id]

private lemma eA_eq {X Y : Scheme.{u}} (f : X ⟶ Y) :
    eA f = PaperLib.EtaleCohomology.smallEtaleAdjunction Ab.{u} f :=
  f.smallEtaleAdjunction_def Ab.{u}

private lemma pbUnitComp {A B C : Scheme.{u}} (g : A ⟶ B) (h : B ⟶ C) (k : A ⟶ C) (hk : g ≫ h = k)
    (G : EtSh.{u} C) (U : C.Etale) (s : G.obj.obj (op U)) :
    let ψ := (PaperLib.EtaleCohomology.smallEtalePullbackComp g h).inv.app G ≫
      (PaperLib.EtaleCohomology.smallEtalePullbackEq hk).hom.app G
    ψ.hom.app (op ((sbc g).obj ((sbc h).obj U)))
        (((eA g).unit.app ((eB h).obj G)).hom.app (op ((sbc h).obj U))
          (((eA h).unit.app G).hom.app (op U) s)) =
      ((eB k).obj G).obj.map
        ((PaperLib.EtaleCohomology.smallEtaleBaseChangeComp g h).inv.app U ≫
          (PaperLib.EtaleCohomology.smallEtaleBaseChangeEq hk).hom.app U).op
        (((eA k).unit.app G).hom.app (op U) s) := by
  intro ψ; simp only [eA_eq]
  let etA {X Y : Scheme.{u}} (f : X ⟶ Y) := PaperLib.EtaleCohomology.smallEtaleAdjunction Ab.{u} f
  let L := (PaperLib.EtaleCohomology.smallEtalePullback Ab.{u} k).obj G
  have hcomp : ((etA h).comp (etA g)).homEquiv G L ψ =
      (etA k).unit.app G ≫ (PaperLib.EtaleCohomology.smallEtalePushforwardEq hk).inv.app L ≫
        (PaperLib.EtaleCohomology.smallEtalePushforwardComp g h).hom.app L := by
    have h6 := PaperLib.EtaleCohomology.smallEtaleAdj_homEquiv_pullbackComp g h (ψ := ψ)
    rw [show (PaperLib.EtaleCohomology.smallEtalePullbackComp g h).hom.app G ≫ ψ =
          (PaperLib.EtaleCohomology.smallEtalePullbackEq hk).hom.app G by
        dsimp only [ψ]; rw [Iso.hom_inv_id_app_assoc],
      ← comp_id ((PaperLib.EtaleCohomology.smallEtalePullbackEq hk).hom.app G)] at h6
    have h7 := PaperLib.EtaleCohomology.smallEtaleAdj_homEquiv_pullbackEq hk (F := G) (ψ := 𝟙 L)
    rw [Adjunction.homEquiv_id] at h7
    apply (cancel_mono ((PaperLib.EtaleCohomology.smallEtalePushforwardComp g h).inv.app L)).mp
    rw [assoc, assoc, (PaperLib.EtaleCohomology.smallEtalePushforwardComp g h).hom_inv_id_app L,
      comp_id]
    exact (h7.symm.trans h6).symm
  have hs := cH (cA (fun η : G ⟶ _ ↦ η.hom.app (op U)) hcomp) s
  change ψ.hom.app _ (((etA g).unit.app ((eB h).obj G)).hom.app _
      (((etA h).unit.app G).hom.app (op U) s)) =
    ((PaperLib.EtaleCohomology.smallEtalePushforwardComp g h).hom.app L).hom.app (op U)
      (((PaperLib.EtaleCohomology.smallEtalePushforwardEq hk).inv.app L).hom.app (op U)
        (((etA k).unit.app G).hom.app (op U) s)) at hs
  rw [PaperLib.EtaleCohomology.smallEtalePushforwardEq_inv_app_app, pfC_hom_app_app] at hs
  exact hs.trans <| cH ((L.obj.map_comp
    ((PaperLib.EtaleCohomology.smallEtaleBaseChangeEq hk).hom.app U).op
    ((PaperLib.EtaleCohomology.smallEtaleBaseChangeComp g h).inv.app U).op).symm.trans
    (cA L.obj.map op_comp.symm)) _

private lemma pbUnitComp_id {A B C : Scheme.{u}} (g : A ⟶ B) (h : B ⟶ C)
    (G : EtSh.{u} C) (U : C.Etale) (s : G.obj.obj (op U)) :
    ((PaperLib.EtaleCohomology.smallEtalePullbackComp g h).inv.app G).hom.app
        (op ((sbc g).obj ((sbc h).obj U)))
        (((eA g).unit.app ((eB h).obj G)).hom.app (op ((sbc h).obj U))
          (((eA h).unit.app G).hom.app (op U) s)) =
      ((eB (g ≫ h)).obj G).obj.map
        ((PaperLib.EtaleCohomology.smallEtaleBaseChangeComp g h).inv.app U).op
        (((eA (g ≫ h)).unit.app G).hom.app (op U) s) := by
  simp only [eA_eq]
  let etA {X Y : Scheme.{u}} (f : X ⟶ Y) := PaperLib.EtaleCohomology.smallEtaleAdjunction Ab.{u} f
  let L := (PaperLib.EtaleCohomology.smallEtalePullback Ab.{u} (g ≫ h)).obj G
  let ci := (PaperLib.EtaleCohomology.smallEtalePullbackComp g h).inv.app G
  have hcomp : ((etA h).comp (etA g)).homEquiv G L ci =
      (etA (g ≫ h)).unit.app G ≫
        (PaperLib.EtaleCohomology.smallEtalePushforwardComp g h).hom.app L := by
    have h6 := PaperLib.EtaleCohomology.smallEtaleAdj_homEquiv_pullbackComp g h (ψ := ci)
    rw [(PaperLib.EtaleCohomology.smallEtalePullbackComp g h).hom_inv_id_app G,
      Adjunction.homEquiv_id] at h6
    apply (cancel_mono ((PaperLib.EtaleCohomology.smallEtalePushforwardComp g h).inv.app L)).mp
    rw [assoc, (PaperLib.EtaleCohomology.smallEtalePushforwardComp g h).hom_inv_id_app L]
    exact h6.symm.trans (comp_id ((etA (g ≫ h)).unit.app G)).symm
  have hs := cH (cA (fun η : G ⟶ _ ↦ η.hom.app (op U)) hcomp) s
  change ci.hom.app _ (((etA g).unit.app ((eB h).obj G)).hom.app _
      (((etA h).unit.app G).hom.app (op U) s)) =
    ((PaperLib.EtaleCohomology.smallEtalePushforwardComp g h).hom.app L).hom.app (op U)
      (((etA (g ≫ h)).unit.app G).hom.app (op U) s) at hs
  rw [pfC_hom_app_app] at hs; exact hs

private def sectionsPullback {X Y : Scheme.{u}} (f : X ⟶ Y) (G : EtSh.{u} Y) :
    G.obj.obj (op (etMk (𝟙 Y))) ⟶ ((eB f).obj G).obj.obj (op (etMk (𝟙 X))) :=
  ((eA f).unit.app G).hom.app (op (etMk (𝟙 Y))) ≫
    ((eB f).obj G).obj.map
      ((Scheme.Etale.mkIdTerminal X).uniqueUpToIso (isTerminalBaseChangeMkId f)).hom.op

private lemma isIso_sectionsPullback_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f]
    (G : EtSh.{u} Y) : IsIso (sectionsPullback f G) := by
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
  let eY := Sheaf.H.equiv₀ G (Scheme.Etale.mkIdTerminal Y)
  let eX := Sheaf.H.equiv₀ ((eB f).obj G) (Scheme.Etale.mkIdTerminal X)
  have hcomp : (sectionsPullback f G : _ → _) ∘ eY = eX ∘ f.smallEtaleCohomologyPullback G 0 :=
    funext fun x ↦ (smallEtaleCohomologyPullback_zero_eq_unit f G x).symm
  have hbij : Function.Bijective ((sectionsPullback f G : _ → _) ∘ eY) :=
    hcomp ▸ eX.bijective.comp (f.bijective_smallEtaleCohomologyPullback G 0)
  have heq : (sectionsPullback f G : _ → _) = ((sectionsPullback f G : _ → _) ∘ eY) ∘ eY.symm :=
    funext fun s ↦ congrArg (sectionsPullback f G) (eY.apply_symm_apply s).symm
  exact heq ▸ hbij.comp eY.symm.bijective

private lemma isIso_sectionsPullback_comp {A B C : Scheme.{u}} (g : A ⟶ B) (h : B ⟶ C)
    (k : A ⟶ C) (hk : g ≫ h = k) (G : EtSh.{u} C)
    [IsIso (sectionsPullback h G)] [IsIso (sectionsPullback g ((eB h).obj G))] :
    IsIso (sectionsPullback k G) := by
  let ψ : (eB g).obj ((eB h).obj G) ≅ (eB k).obj G :=
    (PaperLib.EtaleCohomology.smallEtalePullbackComp g h).symm.app G ≪≫
      (PaperLib.EtaleCohomology.smallEtalePullbackEq hk).app G
  have hEq : sectionsPullback h G ≫ sectionsPullback g ((eB h).obj G) ≫
      ψ.hom.hom.app (op (etMk (𝟙 A))) = sectionsPullback k G := by
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro s
    let tB := ((Scheme.Etale.mkIdTerminal B).uniqueUpToIso (isTerminalBaseChangeMkId h)).hom
    let tA := ((Scheme.Etale.mkIdTerminal A).uniqueUpToIso (isTerminalBaseChangeMkId g)).hom
    let tK := ((Scheme.Etale.mkIdTerminal A).uniqueUpToIso (isTerminalBaseChangeMkId k)).hom
    let s1 := ((eA h).unit.app G).hom.app (op (etMk (𝟙 C))) s
    let s2 := ((eB h).obj G).obj.map tB.op s1
    let uA := ((eA g).unit.app ((eB h).obj G)).hom; let L := (eB k).obj G
    change ψ.hom.hom.app (op (etMk (𝟙 A))) (((eB g).obj ((eB h).obj G)).obj.map tA.op
      (uA.app (op (etMk (𝟙 B))) s2)) = L.obj.map tK.op (((eA k).unit.app G).hom.app _ s)
    have h1 := cH (ψ.hom.hom.naturality tA.op) (uA.app (op (etMk (𝟙 B))) s2)
    have h2 := cH (uA.naturality tB.op) s1
    have h3 := cH (ψ.hom.hom.naturality ((sbc g).map tB).op) (uA.app _ s1)
    have h4 := pbUnitComp g h k hk G (etMk (𝟙 C)) s
    let m1 := (PaperLib.EtaleCohomology.smallEtaleBaseChangeComp g h).inv.app (etMk (𝟙 C)) ≫
      (PaperLib.EtaleCohomology.smallEtaleBaseChangeEq hk).hom.app (etMk (𝟙 C))
    have hcomp1 : L.obj.map m1.op ≫ L.obj.map ((sbc g).map tB).op =
        L.obj.map ((sbc g).map tB ≫ m1).op :=
      (L.obj.map_comp _ _).symm.trans (cA L.obj.map op_comp.symm)
    have hcomp2 : L.obj.map ((sbc g).map tB ≫ m1).op ≫ L.obj.map tA.op =
        L.obj.map (tA ≫ (sbc g).map tB ≫ m1).op :=
      (L.obj.map_comp _ _).symm.trans (cA L.obj.map op_comp.symm)
    have h5 : tA ≫ (sbc g).map tB ≫ m1 = tK := (isTerminalBaseChangeMkId k).hom_ext _ _
    refine h1.trans <| (cA (L.obj.map tA.op)
      ((cA (ψ.hom.hom.app _) h2).trans (h3.trans (cA (L.obj.map ((sbc g).map tB).op) h4)))).trans ?_
    exact (cA (L.obj.map tA.op) (cH hcomp1 _)).trans <|
      (cH hcomp2 _).trans (cH (cA (fun z ↦ L.obj.map z.op) h5) _)
  have : IsIso (ψ.hom.hom.app (op (etMk (𝟙 A)))) :=
    (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj _).map_isIso ψ.hom
  rw [← hEq]; infer_instance

@[reassoc] private lemma bcC_inv_proj' {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Etale) :
    ((PaperLib.EtaleCohomology.smallEtaleBaseChangeComp f g).inv.app U).left ≫
        sbcP (f ≫ g) U =
      sbcP f ((sbc g).obj U) ≫ sbcP g U := by
  dsimp only [sbcP]
  have hih : ((PaperLib.EtaleCohomology.smallEtaleBaseChangeComp f g).inv.app U).left ≫
      ((PaperLib.EtaleCohomology.smallEtaleBaseChangeComp f g).hom.app U).left = 𝟙 _ :=
    cA CommaMorphism.left ((Scheme.Etale.forget X).congr_map
      ((PaperLib.EtaleCohomology.smallEtaleBaseChangeComp f g).inv_hom_id_app U))
  rw [← PaperLib.EtaleCohomology.smallEtaleBaseChangeComp_hom_proj f g U, ← assoc, ← assoc, hih,
    id_comp]

@[reassoc] private lemma bcE_hom_proj' {X Y : Scheme.{u}} {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂)
    (U : Y.Etale) :
    ((PaperLib.EtaleCohomology.smallEtaleBaseChangeEq h).hom.app U).left ≫ sbcP f₂ U =
      sbcP f₁ U :=
  PaperLib.EtaleCohomology.smallEtaleBaseChangeEq_hom_proj h U

/-! ### Section 1: Beck–Chevalley Morphism and Purely Inseparable Local Tensor Products -/

section BeckChevalleyAndTensorLocal

/-- **Canonical Beck–Chevalley base-change morphism** `π^* (f_* F) ⟶ f'_* (π'^* F)` associated to
a commuting square `π' ≫ f = f' ≫ π` on the small étale site. -/
@[expose] def smallEtaleBaseChangeHom {X Y X' Y' : Scheme.{u}}
    {π' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {π : Y' ⟶ Y} (w : π' ≫ f = f' ≫ π)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (π.smallEtalePullback AddCommGrpCat.{u}).obj
      ((f.smallEtalePushforward AddCommGrpCat.{u}).obj F) ⟶
    (f'.smallEtalePushforward AddCommGrpCat.{u}).obj
      ((π'.smallEtalePullback AddCommGrpCat.{u}).obj F) :=
  ((π.smallEtaleAdjunction AddCommGrpCat.{u}).homEquiv _ _).symm <|
    (f.smallEtalePushforward AddCommGrpCat.{u}).map
      ((π'.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app F) ≫
    (PaperLib.EtaleCohomology.smallEtalePushforwardComp π' f).inv.app
      ((π'.smallEtalePullback AddCommGrpCat.{u}).obj F) ≫
    (PaperLib.EtaleCohomology.smallEtalePushforwardEq w).hom.app
      ((π'.smallEtalePullback AddCommGrpCat.{u}).obj F) ≫
    (PaperLib.EtaleCohomology.smallEtalePushforwardComp f' π).hom.app
      ((π'.smallEtalePullback AddCommGrpCat.{u}).obj F)

/-- Naturality of `smallEtaleBaseChangeHom` in the sheaf `F`. -/
theorem smallEtaleBaseChangeHom_naturality {X Y X' Y' : Scheme.{u}}
    {π' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {π : Y' ⟶ Y} (w : π' ≫ f = f' ≫ π)
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) :
    (π.smallEtalePullback AddCommGrpCat.{u}).map
        ((f.smallEtalePushforward AddCommGrpCat.{u}).map φ) ≫
      smallEtaleBaseChangeHom w G =
    smallEtaleBaseChangeHom w F ≫
      (f'.smallEtalePushforward AddCommGrpCat.{u}).map
        ((π'.smallEtalePullback AddCommGrpCat.{u}).map φ) := by
  apply ((eA π).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  dsimp only [smallEtaleBaseChangeHom]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let F' := (eB π').obj F; let G' := (eB π').obj G; let φ' := (eB π').map φ
  let c₁ := (PaperLib.EtaleCohomology.smallEtalePushforwardComp π' f).inv
  let c₂ := (PaperLib.EtaleCohomology.smallEtalePushforwardEq w).hom
  let c₃ := (PaperLib.EtaleCohomology.smallEtalePushforwardComp f' π).hom
  let uF := (eF f).map ((eA π').unit.app F); let uG := (eF f).map ((eA π').unit.app G)
  have h0 : (eF f).map φ ≫ uG = uF ≫ (eF f).map ((eF π').map φ') :=
    ((eF f).map_comp _ _).symm.trans <|
      (cA (eF f).map ((eA π').unit.naturality φ)).trans ((eF f).map_comp _ _)
  have h1 : (eF f).map ((eF π').map φ') ≫ c₁.app G' = c₁.app F' ≫ (eF (π' ≫ f)).map φ' :=
    c₁.naturality φ'
  have h2 : (eF (π' ≫ f)).map φ' ≫ c₂.app G' = c₂.app F' ≫ (eF (f' ≫ π)).map φ' := c₂.naturality φ'
  have h3 : (eF (f' ≫ π)).map φ' ≫ c₃.app G' = c₃.app F' ≫ (eF π).map ((eF f').map φ') :=
    c₃.naturality φ'
  have s1 : (eF f).map φ ≫ uG ≫ c₁.app G' ≫ c₂.app G' ≫ c₃.app G' =
      uF ≫ (eF f).map ((eF π').map φ') ≫ c₁.app G' ≫ c₂.app G' ≫ c₃.app G' :=
    (assoc ((eF f).map φ) uG _).symm.trans <|
      (cA (· ≫ c₁.app G' ≫ c₂.app G' ≫ c₃.app G') h0).trans (assoc uF _ _)
  have s2 : uF ≫ (eF f).map ((eF π').map φ') ≫ c₁.app G' ≫ c₂.app G' ≫ c₃.app G' =
      uF ≫ c₁.app F' ≫ (eF (π' ≫ f)).map φ' ≫ c₂.app G' ≫ c₃.app G' :=
    cA (uF ≫ ·) <| (assoc ((eF f).map ((eF π').map φ')) (c₁.app G') _).symm.trans <|
      (cA (· ≫ c₂.app G' ≫ c₃.app G') h1).trans (assoc (c₁.app F') _ _)
  have s3 : uF ≫ c₁.app F' ≫ (eF (π' ≫ f)).map φ' ≫ c₂.app G' ≫ c₃.app G' =
      uF ≫ c₁.app F' ≫ c₂.app F' ≫ (eF (f' ≫ π)).map φ' ≫ c₃.app G' :=
    cA (uF ≫ c₁.app F' ≫ ·) <| (assoc ((eF (π' ≫ f)).map φ') (c₂.app G') (c₃.app G')).symm.trans <|
      (cA (· ≫ c₃.app G') h2).trans (assoc (c₂.app F') _ _)
  have s4 : uF ≫ c₁.app F' ≫ c₂.app F' ≫ (eF (f' ≫ π)).map φ' ≫ c₃.app G' =
      (uF ≫ c₁.app F' ≫ c₂.app F' ≫ c₃.app F') ≫ (eF π).map ((eF f').map φ') :=
    (cA (uF ≫ c₁.app F' ≫ c₂.app F' ≫ ·) h3).trans <|
      (cA (uF ≫ c₁.app F' ≫ ·) (assoc (c₂.app F') (c₃.app F') _).symm).trans <|
      (cA (uF ≫ ·) (assoc (c₁.app F') _ _).symm).trans (assoc uF _ _).symm
  exact s1.trans (s2.trans (s3.trans s4))

private lemma moduleFinite_tensorProduct_right' {A A' B : Type u} [CommRing A] [CommRing A']
    [Algebra A A'] [CommRing B] [Algebra A B] [Module.Finite A B] :
    let _ : Algebra A' (B ⊗[A] A') := Algebra.TensorProduct.rightAlgebra
    Module.Finite A' (B ⊗[A] A') := by
  let _ : Algebra A' (B ⊗[A] A') := Algebra.TensorProduct.rightAlgebra
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := B)
  refine Module.Finite.of_fg_top ⟨s.image (· ⊗ₜ[A] (1 : A')), eq_top_iff.mpr fun z _ ↦ ?_⟩
  refine TensorProduct.inductionOn z (fun b a' ↦ ?_) (fun _ _ ↦ Submodule.add_mem _)
  refine Submodule.span_induction (p := fun b _ ↦ b ⊗ₜ[A] a' ∈ Submodule.span A' _)
    (fun x hx ↦ ?_) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ h₁ h₂)
    (fun r x _ hx ↦ ?_) (hs.symm ▸ Submodule.mem_top : b ∈ Submodule.span A (s : Set B))
  · rw [show x ⊗ₜ[A] a' = a' • (x ⊗ₜ[A] (1 : A')) by
      change x ⊗ₜ[A] a' = ((1 : B) ⊗ₜ[A] a') * (x ⊗ₜ[A] (1 : A'))
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]]
    exact Submodule.smul_mem _ a' (Submodule.subset_span (Finset.mem_image_of_mem _ hx))
  · rw [show (r • x) ⊗ₜ[A] a' = (algebraMap A A' r) • (x ⊗ₜ[A] a') by
      rw [TensorProduct.smul_tmul, Algebra.smul_def]
      change x ⊗ₜ[A] (algebraMap A A' r * a') = ((1 : B) ⊗ₜ[A] algebraMap A A' r) * (x ⊗ₜ[A] a')
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
    exact Submodule.smul_mem _ _ hx

private lemma isLocalRing_tensorProduct_aux {A A' B k kB k' : Type u}
    [CommRing A] [IsLocalRing A] [CommRing A'] [IsLocalRing A'] [Algebra A A']
    [IsLocalHom (algebraMap A A')] [CommRing B] [IsLocalRing B] [Algebra A B] [Module.Finite A B]
    [IsLocalHom (algebraMap A B)]
    [Field k] [Field kB] [Field k'] [Algebra k kB] [Algebra k k'] [IsPurelyInseparable k kB]
    (rA : A →+* k) (rB : B →+* kB) (rA' : A' →+* k')
    (hrA_surj : Function.Surjective rA) (hrB_surj : Function.Surjective rB)
    (hrA'_surj : Function.Surjective rA')
    (hrA_ker : RingHom.ker rA = IsLocalRing.maximalIdeal A)
    (hrB_ker : RingHom.ker rB = IsLocalRing.maximalIdeal B)
    (hrA'_ker : RingHom.ker rA' = IsLocalRing.maximalIdeal A')
    (hB_comm : ∀ a, rB (algebraMap A B a) = algebraMap k kB (rA a))
    (hA'_comm : ∀ a, rA' (algebraMap A A' a) = algebraMap k k' (rA a)) :
    IsLocalRing (B ⊗[A] A') ∧
      IsLocalHom (Algebra.TensorProduct.includeLeftRingHom (R := A) (A := B) (B := A')) := by
  let _ : Algebra A (kB ⊗[k] k') := ((algebraMap k (kB ⊗[k] k')).comp rA).toAlgebra
  let qAlg : B ⊗[A] A' →ₐ[A] kB ⊗[k] k' :=
    Algebra.TensorProduct.lift
      ({ toRingHom := (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := kB) (B := k')).comp
          rB
         commutes' a := by
          change rB (algebraMap A B a) ⊗ₜ[k] (1 : k') = algebraMap k (kB ⊗[k] k') (rA a)
          rw [hB_comm a, ← Algebra.TensorProduct.algebraMap_apply] } : B →ₐ[A] (kB ⊗[k] k'))
      ({ toRingHom := (Algebra.TensorProduct.includeRight (R := k) (A := kB)
          (B := k')).toRingHom.comp rA'
         commutes' a := by
          change (1 : kB) ⊗ₜ[k] rA' (algebraMap A A' a) = algebraMap k (kB ⊗[k] k') (rA a)
          rw [hA'_comm a, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
            ← Algebra.algebraMap_eq_smul_one, ← Algebra.TensorProduct.algebraMap_apply] } :
        A' →ₐ[A] (kB ⊗[k] k'))
      fun _ _ ↦ Commute.all _ _
  let q : B ⊗[A] A' →+* kB ⊗[k] k' := qAlg.toRingHom
  have hNontrivT : Nontrivial (kB ⊗[k] k') := by
    let b1 := Module.Basis.ofVectorSpace k kB; let b2 := Module.Basis.ofVectorSpace k k'
    have h1 := Module.Basis.index_nonempty b1; have h2 := Module.Basis.index_nonempty b2
    let F : kB ⊗[k] k' →ₗ[k] k :=
      TensorProduct.lift (LinearMap.mk₂ k (fun x y ↦ b1.coord h1.some x * b2.coord h2.some y)
        (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
        (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm]))
    refine ⟨⟨b1 h1.some ⊗ₜ[k] b2 h2.some, 0, fun h ↦ one_ne_zero (α := k) ?_⟩⟩
    have hF := congrArg F h
    simp only [map_zero, F, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one] at hF
    exact hF
  have : Nontrivial (B ⊗[A] A') := RingHom.domain_nontrivial q
  let p := ringExpChar k; have hp : ExpChar k p := ringExpChar.expChar k
  have hp0 : p ≠ 0 := by
    have h := hp; generalize p = q0 at h
    cases h with | zero => exact one_ne_zero | prime hq => exact hq.ne_zero
  have hpT : ExpChar (kB ⊗[k] k') p :=
    expChar_of_injective_ringHom (algebraMap k (kB ⊗[k] k')).injective p
  have hpow (z : kB ⊗[k] k') : ∃ (N : ℕ) (c : k'), z ^ (p ^ N) = 1 ⊗ₜ[k] c := by
    refine TensorProduct.inductionOn z (fun x y ↦ ?_) ?_
    · obtain ⟨N, a, ha⟩ := (isPurelyInseparable_iff_pow_mem k p).mp inferInstance x
      refine ⟨N, algebraMap k k' a * y ^ (p ^ N), ?_⟩
      rw [Algebra.TensorProduct.tmul_pow, ← ha,
        show algebraMap k kB a = a • (1 : kB) by rw [Algebra.algebraMap_eq_smul_one],
        TensorProduct.smul_tmul, Algebra.smul_def]
    · rintro u v ⟨N₁, c₁, h₁⟩ ⟨N₂, c₂, h₂⟩
      refine ⟨N₁ + N₂, c₁ ^ (p ^ N₂) + c₂ ^ (p ^ N₁), ?_⟩
      rw [add_pow_expChar_pow, pow_add, pow_mul, h₁, mul_comm (p ^ N₁) (p ^ N₂), pow_mul, h₂,
        Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, one_pow,
        TensorProduct.tmul_add]
  have hker_le (M : Ideal (B ⊗[A] A')) [M.IsMaximal] : RingHom.ker q ≤ M := by
    let incR := (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := A')).toRingHom
    let incL := Algebra.TensorProduct.includeLeftRingHom (R := A) (A := B) (B := A')
    have hM_A' : Ideal.comap incR M = IsLocalRing.maximalIdeal A' := by
      let _ : Algebra A' (B ⊗[A] A') := Algebra.TensorProduct.rightAlgebra
      have : Module.Finite A' (B ⊗[A] A') := moduleFinite_tensorProduct_right'
      have : Algebra.IsIntegral A' (B ⊗[A] A') := Algebra.IsIntegral.of_finite A' (B ⊗[A] A')
      exact Ideal.comap_eq_maximalIdeal_of_isIntegral (R := A') M
    have hM_A : Ideal.comap (algebraMap A (B ⊗[A] A')) M = IsLocalRing.maximalIdeal A := by
      have hcomp : algebraMap A (B ⊗[A] A') = incR.comp (algebraMap A A') :=
        RingHom.ext fun a ↦ by
          change algebraMap A (B ⊗[A] A') a = (1 : B) ⊗ₜ[A] algebraMap A A' a
          rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
            TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
      rw [hcomp, ← Ideal.comap_comap, hM_A']
      ext a; simp [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    have hM_B : Ideal.comap incL M = IsLocalRing.maximalIdeal B :=
      IsLocalRing.eq_maximalIdeal <|
        Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap A B)
          (fun b ↦ Algebra.IsIntegral.isIntegral (R := A) b) (Ideal.comap incL M) (by
            rw [Ideal.comap_comap, show incL.comp (algebraMap A B) = algebraMap A (B ⊗[A] A') from
              RingHom.ext fun _ ↦ rfl, hM_A]
            exact IsLocalRing.maximalIdeal.isMaximal A)
    let J := Ideal.map incL (IsLocalRing.maximalIdeal B) ⊔
      Ideal.map incR (IsLocalRing.maximalIdeal A')
    have hJ_le_M : J ≤ M := sup_le (Ideal.map_le_iff_le_comap.mpr hM_B.ge)
      (Ideal.map_le_iff_le_comap.mpr hM_A'.ge)
    have hker_eq : RingHom.ker q ≤ J := by
      let eA : (A ⧸ IsLocalRing.maximalIdeal A) ≃+* k :=
        (Ideal.quotEquivOfEq hrA_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hrA_surj)
      let eB : (B ⧸ IsLocalRing.maximalIdeal B) ≃+* kB :=
        (Ideal.quotEquivOfEq hrB_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hrB_surj)
      let eA' : (A' ⧸ IsLocalRing.maximalIdeal A') ≃+* k' :=
        (Ideal.quotEquivOfEq hrA'_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hrA'_surj)
      have heA (a : A) : eA.symm (rA a) = Ideal.Quotient.mk _ a := eA.injective (by simp [eA])
      have heB (b : B) : eB.symm (rB b) = Ideal.Quotient.mk _ b := eB.injective (by simp [eB])
      have heA' (a' : A') : eA'.symm (rA' a') = Ideal.Quotient.mk _ a' :=
        eA'.injective (by simp [eA'])
      let qA : k →+* (B ⊗[A] A') ⧸ J :=
        (Ideal.Quotient.lift (IsLocalRing.maximalIdeal A)
          ((Ideal.Quotient.mk J).comp (algebraMap A (B ⊗[A] A'))) fun a ha ↦ by
            refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left ?_)
            change incL (algebraMap A B a) ∈ Ideal.map incL (IsLocalRing.maximalIdeal B)
            exact Ideal.mem_map_of_mem incL ((IsLocalRing.mem_maximalIdeal _).mpr fun hu ↦
              ((IsLocalRing.mem_maximalIdeal a).mp ha)
                (isUnit_of_map_unit (algebraMap A B) a hu))).comp eA.symm.toRingHom
      let _ : Algebra k ((B ⊗[A] A') ⧸ J) := qA.toAlgebra
      let qB : kB →+* (B ⊗[A] A') ⧸ J :=
        (Ideal.Quotient.lift (IsLocalRing.maximalIdeal B) ((Ideal.Quotient.mk J).comp incL)
          fun _ hb ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.mem_sup_left (Ideal.mem_map_of_mem incL hb))).comp eB.symm.toRingHom
      let qA' : k' →+* (B ⊗[A] A') ⧸ J :=
        (Ideal.Quotient.lift (IsLocalRing.maximalIdeal A') ((Ideal.Quotient.mk J).comp incR)
          fun _ ha' ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.mem_sup_right (Ideal.mem_map_of_mem incR ha'))).comp eA'.symm.toRingHom
      let qJ : kB ⊗[k] k' →+* (B ⊗[A] A') ⧸ J :=
        (Algebra.TensorProduct.lift
          { toRingHom := qB
            commutes' c := by
              obtain ⟨a, rfl⟩ := hrA_surj c
              change qB (algebraMap k kB (rA a)) = qA (rA a)
              rw [← hB_comm a]; dsimp only [qB, qA]
              simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, heB, heA,
                Ideal.Quotient.lift_mk]; rfl }
          { toRingHom := qA'
            commutes' c := by
              obtain ⟨a, rfl⟩ := hrA_surj c
              change qA' (algebraMap k k' (rA a)) = qA (rA a)
              rw [← hA'_comm a]; dsimp only [qA', qA]
              simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, heA', heA,
                Ideal.Quotient.lift_mk]
              change Ideal.Quotient.mk J ((1 : B) ⊗ₜ[A] algebraMap A A' a) =
                Ideal.Quotient.mk J (algebraMap A B a ⊗ₜ[A] (1 : A'))
              congr 1; rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
                ← Algebra.algebraMap_eq_smul_one] }
          fun _ _ ↦ Commute.all _ _).toRingHom
      have hcomp : qJ.comp q = Ideal.Quotient.mk J := by
        apply RingHom.ext; intro x
        refine TensorProduct.inductionOn x (fun b a' ↦ ?_) (fun u v hu hv ↦ by
          simp only [RingHom.comp_apply, map_add] at hu hv ⊢; rw [hu, hv])
        change qJ ((rB b ⊗ₜ[k] (1 : k')) * ((1 : kB) ⊗ₜ[k] rA' a')) =
          Ideal.Quotient.mk J (b ⊗ₜ[A] a')
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        change qB (rB b) * qA' (rA' a') = Ideal.Quotient.mk J (b ⊗ₜ[A] a')
        dsimp only [qB, qA']
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, heB, heA',
          Ideal.Quotient.lift_mk]
        change Ideal.Quotient.mk J (b ⊗ₜ[A] (1 : A')) * Ideal.Quotient.mk J ((1 : B) ⊗ₜ[A] a') = _
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      intro x hx; rw [RingHom.mem_ker] at hx
      exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [← hcomp, RingHom.comp_apply, hx, map_zero])
    exact hker_eq.trans hJ_le_M
  have hLocRing : IsLocalRing (B ⊗[A] A') := IsLocalRing.of_unique_max_ideal <| by
    obtain ⟨M₀, hM₀⟩ := Ideal.exists_maximal (B ⊗[A] A')
    refine ⟨M₀, hM₀, fun M hM ↦ ?_⟩
    have hsub (P Q : Ideal (B ⊗[A] A')) [P.IsMaximal] [Q.IsMaximal] : P ≤ Q := fun x hx ↦ by
      obtain ⟨N, c, hc⟩ := hpow (q x)
      have hc0 : c = 0 := by
        by_contra hcne; obtain ⟨a', ha'⟩ := hrA'_surj c⁻¹
        have hy : q ((1 : B) ⊗ₜ[A] a') = 1 ⊗ₜ[k] c⁻¹ := by
          change (rB 1 ⊗ₜ[k] (1 : k')) * ((1 : kB) ⊗ₜ[k] rA' a') = _
          rw [map_one, ha', Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        have h1 : x ^ (p ^ N) * ((1 : B) ⊗ₜ[A] a') - 1 ∈ RingHom.ker q := by
          rw [RingHom.mem_ker, map_sub, map_mul, map_pow, map_one, hc, hy,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_inv_cancel₀ hcne,
            Algebra.TensorProduct.one_def, sub_self]
        have hxy : x ^ (p ^ N) * ((1 : B) ⊗ₜ[A] a') ∈ P := P.mul_mem_right _
          (P.pow_mem_of_mem hx (p ^ N) (Nat.pos_of_ne_zero (pow_ne_zero N hp0)))
        exact Ideal.IsMaximal.ne_top ‹_› ((Ideal.eq_top_iff_one P).mpr
          (by simpa using P.sub_mem hxy (hker_le P h1)))
      exact (Ideal.IsMaximal.isPrime ‹_›).mem_of_pow_mem (p ^ N)
        (hker_le Q (by rw [RingHom.mem_ker, map_pow, hc, hc0, TensorProduct.tmul_zero]))
    exact le_antisymm (hsub M M₀) (hsub M₀ M)
  refine ⟨hLocRing, IsLocalHom.mk fun b hb ↦ ?_⟩
  by_contra hnb
  have hmem : b ∈ IsLocalRing.maximalIdeal B := (IsLocalRing.mem_maximalIdeal b).mpr hnb
  have hq0 : q (b ⊗ₜ[A] (1 : A')) = 0 := by
    change qAlg (b ⊗ₜ[A] (1 : A')) = 0; rw [Algebra.TensorProduct.lift_tmul]
    change (rB b ⊗ₜ[k] (1 : k')) * ((1 : kB) ⊗ₜ[k] rA' 1) = 0
    rw [RingHom.mem_ker.mp (hrB_ker.symm ▸ hmem), TensorProduct.zero_tmul, zero_mul]
  exact IsLocalRing.notMem_maximalIdeal.mpr hb
    (hker_le (IsLocalRing.maximalIdeal (B ⊗[A] A')) (RingHom.mem_ker.mpr hq0))

/-- Base change of a finite local algebra `B` along a local homomorphism `A →+* A'` from a strictly
Henselian local ring `A` to a Henselian local ring `A'` remains a local ring, and `B →+* B ⊗_A A'`
is a local homomorphism. -/
theorem isLocalRing_tensorProduct_of_finite_strictHenselian {A A' B : Type u}
    [CommRing A] [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
    [CommRing A'] [HenselianLocalRing A'] [Algebra A A'] [IsLocalHom (algebraMap A A')]
    [CommRing B] [IsLocalRing B] [Algebra A B] [Module.Finite A B] :
    IsLocalRing (B ⊗[A] A') ∧
      IsLocalHom (Algebra.TensorProduct.includeLeftRingHom (R := A) (A := B) (B := A')) := by
  have hB := strictHenselian_of_finite_local (A := A) (B := B); have := hB.2.2
  let k := IsLocalRing.ResidueField A; let k' := IsLocalRing.ResidueField A'
  let kB := IsLocalRing.ResidueField B
  let _ : Algebra k k' := (IsLocalRing.ResidueField.map (algebraMap A A')).toAlgebra
  let _ : Algebra k kB := (IsLocalRing.ResidueField.map (algebraMap A B)).toAlgebra
  have hAlg : Algebra.IsAlgebraic k kB := ⟨fun y ↦ by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨p, hpm, hpb⟩ := Algebra.IsIntegral.isIntegral (R := A) b
    refine ⟨p.map (IsLocalRing.residue A), (hpm.map _).ne_zero, ?_⟩
    change Polynomial.eval₂ (algebraMap k kB) (IsLocalRing.residue B b)
      (p.map (IsLocalRing.residue A)) = 0
    have hcomp : (algebraMap k kB).comp (IsLocalRing.residue A) =
        (IsLocalRing.residue B).comp (algebraMap A B) :=
      RingHom.ext fun a ↦ IsLocalRing.ResidueField.map_residue (algebraMap A B) a
    rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, hpb, map_zero]⟩
  have : IsPurelyInseparable k kB := inferInstance
  exact isLocalRing_tensorProduct_aux (A := A) (A' := A') (B := B) (k := k) (kB := kB) (k' := k')
    (IsLocalRing.residue A) (IsLocalRing.residue B) (IsLocalRing.residue A')
    Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective
    (IsLocalRing.ker_residue (R := A)) (IsLocalRing.ker_residue (R := B))
    (IsLocalRing.ker_residue (R := A'))
    (fun a ↦ (IsLocalRing.ResidueField.map_residue (algebraMap A B) a).symm)
    (fun a ↦ (IsLocalRing.ResidueField.map_residue (algebraMap A A') a).symm)

end BeckChevalleyAndTensorLocal

/-! ### Section 2: Finite Base Change Theorem (SGA 4 VIII §5.6) -/

section FiniteBaseChangeTheorem

private def cornerIncludeLeft {A A' B : Type u} [CommRing A] [CommRing A'] [Algebra A A']
    [CommRing B] [Algebra A B] {e : B} (he : IsIdempotentElem e) :
    he.Corner →+* (he.map (Algebra.TensorProduct.includeLeftRingHom (R := A) (A := B)
      (B := A'))).Corner :=
  let incL := Algebra.TensorProduct.includeLeftRingHom (R := A) (A := B) (B := A')
  { toFun x := ⟨incL x.1, (Subsemigroup.mem_corner_iff (he.map incL)).mpr
      ⟨(map_mul incL e x.1).symm.trans (cA incL (he.mul_corner_val x)),
       (map_mul incL x.1 e).symm.trans (cA incL (he.corner_val_mul x))⟩⟩
    map_one' := Subtype.ext rfl, map_mul' _ _ := Subtype.ext (map_mul _ _ _)
    map_zero' := Subtype.ext (map_zero _), map_add' _ _ := Subtype.ext (map_add _ _ _) }

private lemma corner_tensor_strictHenselian {A A' B : Type u}
    [CommRing A] [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
    [CommRing A'] [HenselianLocalRing A'] [IsSepClosed (IsLocalRing.ResidueField A')]
    [Algebra A A'] [IsLocalHom (algebraMap A A')]
    [CommRing B] [Algebra A B] [Module.Finite A B]
    {e : B} (he : IsIdempotentElem e) [IsLocalRing he.Corner] :
    let incL := Algebra.TensorProduct.includeLeftRingHom (R := A) (A := B) (B := A')
    ∃ (_ : HenselianLocalRing he.Corner) (_ : HenselianLocalRing (he.map incL).Corner),
      IsSepClosed (IsLocalRing.ResidueField he.Corner) ∧
      IsSepClosed (IsLocalRing.ResidueField (he.map incL).Corner) ∧
      IsLocalHom (cornerIncludeLeft (A := A) (A' := A') he) := by
  intro incL; let B' := B ⊗[A] A'; let e' : B' := incL e; let he' := he.map incL
  let B_i := he.Corner; let B'_i := he'.Corner; let m := cornerIncludeLeft (A := A) (A' := A') he
  have : Module.Finite B B_i := Module.Finite.of_surjective (Algebra.ofId B B_i).toLinearMap
    fun y ↦ ⟨y.1, Subtype.ext (he.corner_val_mul y)⟩
  have : IsScalarTower A B B_i := ⟨fun a b c ↦ Subtype.ext (smul_assoc a b c.1)⟩
  have : Module.Finite A B_i := Module.Finite.trans B B_i
  have hBi := strictHenselian_of_finite_local (A := A) (B := B_i)
  have := hBi.1; have := hBi.2.1
  have : SMulCommClass A B_i B_i := ⟨fun r x y ↦ Subtype.ext (mul_smul_comm r x.1 y.1).symm⟩
  have : IsScalarTower A B_i B_i := ⟨fun r x y ↦ Subtype.ext (smul_mul_assoc r x.1 y.1)⟩
  let _ : CommRing (B_i ⊗[A] A') := Algebra.TensorProduct.instCommRing
  let fwd : B_i ⊗[A] A' →+* B'_i :=
    (Algebra.TensorProduct.lift
      { toRingHom := m
        commutes' a := Subtype.ext <| by
          change incL (algebraMap A B_i a).1 = (algebraMap A B'_i a).1
          rw [IsIdempotentElem.Corner.val_algebraMap, IsIdempotentElem.Corner.val_algebraMap,
            Algebra.smul_def, Algebra.smul_def, map_mul]; rfl }
      { toRingHom := (cornerCompress he').comp
          (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := A')).toRingHom
        commutes' a := Subtype.ext <| by
          change (he'.compress ((1 : B) ⊗ₜ[A] algebraMap A A' a)).1 = (algebraMap A B'_i a).1
          rw [he'.val_compress, IsIdempotentElem.Corner.val_algebraMap, Algebra.smul_def,
            Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
            ← Algebra.algebraMap_eq_smul_one, ← Algebra.TensorProduct.algebraMap_apply]
          calc e' * algebraMap A B' a * e' = algebraMap A B' a * (e' * e') := by ring
            _ = algebraMap A B' a * e' := by rw [he'.eq] }
      fun _ _ ↦ Commute.all _ _).toRingHom
  let linBwd : B →ₗ[A] A' →ₗ[A] B_i ⊗[A] A' :=
    LinearMap.mk₂ A (fun b a' ↦ (cornerCompress he b) ⊗ₜ[A] a')
      (fun _ _ _ ↦ by simp [TensorProduct.add_tmul])
      (fun r b a' ↦ (cA (· ⊗ₜ[A] a') (he.compress_smul r b)).trans
        (TensorProduct.smul_tmul' r _ a').symm)
      (fun _ _ _ ↦ by simp [TensorProduct.tmul_add]) (fun _ _ _ ↦ by simp [TensorProduct.tmul_smul])
  let bwd : B'_i →+* B_i ⊗[A] A' :=
    { toFun y := TensorProduct.lift linBwd y.1
      map_one' := (cA (· ⊗ₜ[A] (1 : A')) (he.compress_val (1 : B_i))).trans
        Algebra.TensorProduct.one_def.symm
      map_mul' x y := by
        have hmul (u v : B') : TensorProduct.lift linBwd (u * v) =
            TensorProduct.lift linBwd u * TensorProduct.lift linBwd v := by
          refine TensorProduct.inductionOn u (fun b₁ a₁ ↦ ?_)
            (fun _ _ h₁ h₂ ↦ by simp [add_mul, h₁, h₂])
          refine TensorProduct.inductionOn v (fun b₂ a₂ ↦ ?_)
            (fun _ _ h₁ h₂ ↦ by simp [mul_add, h₁, h₂])
          rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.lift.tmul,
            TensorProduct.lift.tmul, TensorProduct.lift.tmul]
          exact (cA (· ⊗ₜ[A] (a₁ * a₂)) (map_mul (cornerCompress he) b₁ b₂)).trans
            (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm
        exact hmul x.1 y.1
      map_zero' := map_zero (TensorProduct.lift linBwd)
      map_add' x y := map_add (TensorProduct.lift linBwd) x.1 y.1 }
  let eTens : B_i ⊗[A] A' ≃+* B'_i :=
    RingEquiv.ofRingHom fwd bwd
      (RingHom.ext fun y ↦ Subtype.ext <| by
        have h1 (u : B') : (fwd (TensorProduct.lift linBwd u)).1 = e' * u * e' := by
          refine TensorProduct.inductionOn u (fun b a' ↦ ?_) (fun u₁ u₂ h₁ h₂ ↦ by
            rw [map_add, map_add]; change (fwd (TensorProduct.lift linBwd u₁)).1 + _ = _
            rw [h₁, h₂]; ring)
          change incL (he.compress b).1 * (he'.compress ((1 : B) ⊗ₜ[A] a')).1 = _
          rw [he.val_compress, he'.val_compress]
          change ((e * b * e) ⊗ₜ[A] (1 : A')) *
              ((e ⊗ₜ[A] (1 : A')) * ((1 : B) ⊗ₜ[A] a') * (e ⊗ₜ[A] (1 : A'))) =
            (e ⊗ₜ[A] (1 : A')) * (b ⊗ₜ[A] a') * (e ⊗ₜ[A] (1 : A'))
          simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]; congr 1
          calc e * b * e * (e * e) = e * b * (e * e) * e := by ring
            _ = e * b * e := by rw [he.eq, mul_assoc (e * b), he.eq]
        exact (h1 y.1).trans <|
          calc e' * y.1 * e' = y.1 * e' := by rw [he'.mul_corner_val y]
            _ = y.1 := he'.corner_val_mul y)
      (RingHom.ext fun x ↦ by
        refine TensorProduct.inductionOn x (fun b a' ↦ ?_) (fun u v h₁ h₂ ↦ by
          change bwd (fwd (u + v)) = u + v; rw [map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂)
        change TensorProduct.lift linBwd (incL b.1 * (he'.compress ((1 : B) ⊗ₜ[A] a')).1) = _
        rw [he'.val_compress]
        have hb : incL b.1 * (e' * ((1 : B) ⊗ₜ[A] a') * e') = b.1 ⊗ₜ[A] a' := by
          change (b.1 ⊗ₜ[A] (1 : A')) *
              ((e ⊗ₜ[A] (1 : A')) * ((1 : B) ⊗ₜ[A] a') * (e ⊗ₜ[A] (1 : A'))) = b.1 ⊗ₜ[A] a'
          simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]; congr 1
          calc b.1 * (e * e) = e * b.1 := by rw [he.eq, mul_comm]
            _ = b.1 := he.mul_corner_val b
        rw [hb]; exact cA (· ⊗ₜ[A] a') (he.compress_val b))
  have hTloc := isLocalRing_tensorProduct_of_finite_strictHenselian (A := A) (A' := A') (B := B_i)
  have : IsLocalRing (B_i ⊗[A] A') := hTloc.1; have := hTloc.2
  let _ : Algebra A' (B_i ⊗[A] A') := Algebra.TensorProduct.rightAlgebra
  let _ : Module A' (B_i ⊗[A] A') := Algebra.toModule
  have : Module.Finite A' (B_i ⊗[A] A') := moduleFinite_tensorProduct_right'
  have hBi' := strictHenselian_of_finite_local (A := A') (B := B_i ⊗[A] A')
  have := hBi'.1; have := hBi'.2.1; have : IsLocalRing B'_i := eTens.isLocalRing
  refine ⟨hBi.1, RingHom.henselianLocalRing_of_surjective eTens.toRingHom eTens.surjective, hBi.2.1,
    IsSepClosed.of_ringEquiv (IsLocalRing.ResidueField.mapEquiv eTens), ?_⟩
  have hfac : m = eTens.toRingHom.comp
      (Algebra.TensorProduct.includeLeftRingHom (R := A) (A := B_i) (B := A')) :=
    RingHom.ext fun x ↦ Subtype.ext (by
      change incL x.1 = incL x.1 * (he'.compress ((1 : B) ⊗ₜ[A] (1 : A'))).1
      rw [he'.val_compress]
      change x.1 ⊗ₜ[A] (1 : A') = (x.1 ⊗ₜ[A] (1 : A')) *
        ((e ⊗ₜ[A] (1 : A')) * ((1 : B) ⊗ₜ[A] (1 : A')) * (e ⊗ₜ[A] (1 : A')))
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one]; congr 1
      calc x.1 = e * x.1 := (he.mul_corner_val x).symm
        _ = (e * e) * x.1 := by rw [he.eq]
        _ = x.1 * (e * e) := by ring)
  exact IsLocalHom.mk fun u hu ↦ hTloc.2.map_nonunit u
    (by change IsUnit (m u) at hu; rw [hfac] at hu; simpa using hu.map eTens.symm.toRingHom)

private lemma bijective_sectionsPullback_finite_strictHenselian {A A' B : Type u}
    [CommRing A] [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
    [CommRing A'] [HenselianLocalRing A'] [IsSepClosed (IsLocalRing.ResidueField A')]
    [Algebra A A'] [IsLocalHom (algebraMap A A')]
    [CommRing B] [Algebra A B] [Module.Finite A B]
    (G0 : EtSh.{u} (Spec (.of B))) :
    let incL := Algebra.TensorProduct.includeLeftRingHom (R := A) (A := B) (B := A')
    let fInc : Spec (.of (B ⊗[A] A')) ⟶ Spec (.of B) := Spec.map (crH incL)
    let hT := (Scheme.Etale.mkIdTerminal (Spec (.of (B ⊗[A] A')))).uniqueUpToIso
      (isTerminalBaseChangeMkId fInc)
    Function.Bijective
      (((eA fInc).unit.app G0).hom.app (op (etMk (𝟙 (Spec (.of B))))) ≫
        ((eB fInc).obj G0).obj.map hT.hom.op) := by
  intro incL fInc hT
  have : TauCeti.IsSemiperfectRing B := TauCeti.IsSemiperfectRing.of_henselianRing A B
  obtain ⟨n, e, he, hloc⟩ :=
    TauCeti.IsSemiperfectRing.exists_completeOrthogonalIdempotents_isLocalRing_corner (A := B)
  let B' := B ⊗[A] A'; let e' (i : Fin n) : B' := incL (e i)
  have he' : CompleteOrthogonalIdempotents e' :=
    { idem i := (he.idem i).map incL
      ortho {i j} hij := by
        change incL (e i) * incL (e j) = 0; rw [← map_mul, he.ortho hij, map_zero]
      complete := by change ∑ i : Fin n, incL (e i) = 1; rw [← map_sum, he.complete, map_one] }
  let m_i (i : Fin n) : (he.idem i).Corner →+* (he'.idem i).Corner :=
    cornerIncludeLeft (A := A) (A' := A') (he.idem i)
  let f_i (i : Fin n) : Spec (.of (he.idem i).Corner) ⟶ Spec (.of B) :=
    Spec.map (crH (cornerCompress (he.idem i)))
  let f'_i (i : Fin n) : Spec (.of (he'.idem i).Corner) ⟶ Spec (.of B') :=
    Spec.map (crH (cornerCompress (he'.idem i)))
  have hsq_i (i : Fin n) : Spec.map (crH (m_i i)) ≫ f_i i = f'_i i ≫ fInc := by
    dsimp only [f_i, f'_i, fInc]; rw [← Spec.map_comp, ← Spec.map_comp]; congr 1
    apply CommRingCat.hom_ext; ext x; apply Subtype.ext
    change incL ((he.idem i).compress x).1 = ((he'.idem i).compress (incL x)).1
    rw [(he.idem i).val_compress, (he'.idem i).val_compress, map_mul, map_mul]
  let U_i (i : Fin n) : (Spec (.of B)).Etale :=
    have := isOpenImmersion_specCorner (he.idem i); etMk (f_i i)
  let U'_i (i : Fin n) : (Spec (.of B')).Etale :=
    have := isOpenImmersion_specCorner (he'.idem i); etMk (f'_i i)
  let g_i (i : Fin n) : U_i i ⟶ etMk (𝟙 (Spec (.of B))) := oMk (f_i i) (comp_id _) trivial
  let g'_i (i : Fin n) : U'_i i ⟶ etMk (𝟙 (Spec (.of B'))) := oMk (f'_i i) (comp_id _) trivial
  let θ := ((eA fInc).unit.app G0).hom.app (op (etMk (𝟙 (Spec (.of B))))) ≫
    ((eB fInc).obj G0).obj.map hT.hom.op
  have hfac_i (i : Fin n) :
      ∃ e_i : G0.obj.obj (op (U_i i)) ≅ ((eB fInc).obj G0).obj.obj (op (U'_i i)),
        ∀ s : G0.obj.obj (op (etMk (𝟙 (Spec (.of B))))),
          ((eB fInc).obj G0).obj.map (g'_i i).op (θ s) = e_i.hom (G0.obj.map (g_i i).op s) := by
    let B_i := (he.idem i).Corner; let B'_i := (he'.idem i).Corner
    have : IsLocalRing B_i := hloc i
    obtain ⟨hHB, hHB', hSB, hSB', hLM⟩ :=
      corner_tensor_strictHenselian (A := A) (A' := A') (he.idem i)
    have : HenselianLocalRing B_i := hHB; have : HenselianLocalRing B'_i := hHB'
    have := hSB; have := hSB'; have := hLM
    have := isOpenImmersion_specCorner (he.idem i); have := isOpenImmersion_specCorner (he'.idem i)
    let sBi := Spec.map (crH (IsLocalRing.residue B_i))
    let sBi' := Spec.map (crH (IsLocalRing.residue B'_i))
    let rBi := Spec.map (crH (IsLocalRing.ResidueField.map (m_i i)))
    have hrBi : rBi ≫ sBi = sBi' ≫ Spec.map (crH (m_i i)) := by
      dsimp only [rBi, sBi, sBi']; rw [← Spec.map_comp, ← Spec.map_comp]
      exact cA Spec.map <| CommRingCat.hom_ext <| RingHom.ext fun b ↦
        (IsLocalRing.ResidueField.map_residue (m_i i) b).symm
    let gp1 : TauCeti.AlgebraicGeometry.Scheme.GeometricPoint (Spec (.of B)) :=
      ⟨IsLocalRing.ResidueField B_i, sBi ≫ f_i i⟩
    let gp2 : TauCeti.AlgebraicGeometry.Scheme.GeometricPoint (Spec (.of B)) :=
      ⟨IsLocalRing.ResidueField B'_i, (sBi' ≫ f'_i i) ≫ fInc⟩
    let eGp : gp2 ⟶ gp1 := TauCeti.AlgebraicGeometry.Scheme.GeometricPoint.homMk rBi <| by
      change rBi ≫ sBi ≫ f_i i = (sBi' ≫ f'_i i) ≫ fInc
      rw [← assoc, hrBi, assoc, hsq_i i, assoc]
    let ePt : ptEt ((sBi' ≫ f'_i i) ≫ fInc) ≅ ptEt (sBi ≫ f_i i) :=
      @asIso _ _ _ _ ((TauCeti.AlgebraicGeometry.Scheme.GeometricPoint.toPointFunctor _).map eGp)
        (TauCeti.AlgebraicGeometry.Scheme.GeometricPoint.isIso_toPointFunctor_map eGp)
    let isoL := strictHenselianEtaleSectionsIsoClosedStalk B_i (f_i i) G0
    let isoR := strictHenselianEtaleSectionsIsoClosedStalk B'_i (f'_i i) ((eB fInc).obj G0)
    let isoP := smallEtalePullbackStalkObjIso fInc (sBi' ≫ f'_i i) G0
    let e_i : G0.obj.obj (op (U_i i)) ≅ ((eB fInc).obj G0).obj.obj (op (U'_i i)) :=
      isoL ≪≫ ptSheafFiberObjIso ePt G0 ≪≫ isoP.symm ≪≫ isoR.symm
    refine ⟨e_i, fun s ↦ ?_⟩
    apply (ConcreteCategory.bijective_of_isIso isoR.hom).1
    apply (ConcreteCategory.bijective_of_isIso isoP.hom).1
    have hR : isoP.hom (isoR.hom (e_i.hom (G0.obj.map (g_i i).op s))) =
        ePt.hom.sheafFiber.app G0 (isoL.hom (G0.obj.map (g_i i).op s)) := by
      dsimp only [e_i, Iso.trans_hom, Iso.symm_hom, ptSheafFiberObjIso]
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
        ← ConcreteCategory.comp_apply isoR.inv isoR.hom, isoR.inv_hom_id, ConcreteCategory.id_apply,
        ← ConcreteCategory.comp_apply isoP.inv isoP.hom, isoP.inv_hom_id, ConcreteCategory.id_apply]
    have hmc : ((eB fInc).obj G0).obj.map hT.hom.op ≫ ((eB fInc).obj G0).obj.map (g'_i i).op =
        ((eB fInc).obj G0).obj.map (g'_i i ≫ hT.hom).op :=
      (((eB fInc).obj G0).obj.map_comp _ _).symm.trans (cA ((eB fInc).obj G0).obj.map op_comp.symm)
    let u0 := ((eA fInc).unit.app G0).hom.app (op (etMk (𝟙 (Spec (.of B))))) s
    have hL1 : isoP.hom (isoR.hom (((eB fInc).obj G0).obj.map (g'_i i).op (θ s))) =
        isoP.hom ((ptEt (sBi' ≫ f'_i i)).toPresheafFiber (U'_i i) (Over.homMk sBi' rfl)
          ((eB fInc).obj G0).obj (((eB fInc).obj G0).obj.map (g'_i i ≫ hT.hom).op u0)) :=
      cA isoP.hom <| (cH (strictHenselianEtaleSectionsIsoClosedStalk_hom B'_i (f'_i i)
        ((eB fInc).obj G0)) _).trans <|
        cA ((ptEt (sBi' ≫ f'_i i)).toPresheafFiber (U'_i i) (Over.homMk sBi' rfl)
          ((eB fInc).obj G0).obj) (cH hmc u0)
    let uPt : (ptEt ((sBi' ≫ f'_i i) ≫ fInc)).fiber.obj (etMk (𝟙 (Spec (.of B)))) :=
      Over.homMk (((ptEt (sBi' ≫ f'_i i)).fiber.map (g'_i i ≫ hT.hom) (Over.homMk sBi' rfl)).left ≫
        sbcP fInc (etMk (𝟙 (Spec (.of B)))))
        ((assoc _ _ _).trans <| (cA (_ ≫ ·)
          (PaperLib.EtaleCohomology.smallEtaleBaseChangeProj_comp_hom fInc _)).trans <|
          (assoc _ _ fInc).symm.trans (cA (· ≫ fInc) (Over.w _)))
    let vPt : (ptEt ((sBi' ≫ f'_i i) ≫ fInc)).fiber.obj (etMk (𝟙 (Spec (.of B)))) :=
      ePt.hom.hom.app (etMk (𝟙 (Spec (.of B))))
        ((ptEt (sBi ≫ f_i i)).fiber.map (g_i i) (Over.homMk sBi rfl))
    have hL2 : isoP.hom ((ptEt (sBi' ≫ f'_i i)).toPresheafFiber (U'_i i) (Over.homMk sBi' rfl)
          ((eB fInc).obj G0).obj (((eB fInc).obj G0).obj.map (g'_i i ≫ hT.hom).op u0)) =
        (ptEt ((sBi' ≫ f'_i i) ≫ fInc)).toPresheafFiber (etMk (𝟙 (Spec (.of B)))) uPt G0.obj s :=
      (cA isoP.hom (cH ((ptEt (sBi' ≫ f'_i i)).toPresheafFiber_w (g'_i i ≫ hT.hom)
        (Over.homMk sBi' rfl) ((eB fInc).obj G0).obj) u0)).trans
        (smallEtalePullbackStalkObjIso_hom_toPresheafFiber fInc (sBi' ≫ f'_i i) G0
          (etMk (𝟙 (Spec (.of B)))) _ s)
    have hR1 : ePt.hom.sheafFiber.app G0 (isoL.hom (G0.obj.map (g_i i).op s)) =
        ePt.hom.sheafFiber.app G0 ((ptEt (sBi ≫ f_i i)).toPresheafFiber (etMk (𝟙 (Spec (.of B))))
          ((ptEt (sBi ≫ f_i i)).fiber.map (g_i i) (Over.homMk sBi rfl)) G0.obj s) :=
      cA (ePt.hom.sheafFiber.app G0) <|
        (cH (strictHenselianEtaleSectionsIsoClosedStalk_hom B_i (f_i i) G0) _).trans
          (cH ((ptEt (sBi ≫ f_i i)).toPresheafFiber_w (g_i i) (Over.homMk sBi rfl) G0.obj) s)
    have hD : ePt.hom.sheafFiber.app G0
        ((ptEt (sBi ≫ f_i i)).toPresheafFiber (etMk (𝟙 (Spec (.of B))))
          ((ptEt (sBi ≫ f_i i)).fiber.map (g_i i) (Over.homMk sBi rfl)) G0.obj s) =
        (ptEt ((sBi' ≫ f'_i i) ≫ fInc)).toPresheafFiber (etMk (𝟙 (Spec (.of B)))) vPt G0.obj s := by
      change (ePt.hom.presheafFiber.app G0.obj) _ = _
      simp only [GrothendieckTopology.Point.Hom.presheafFiber_app, ← ConcreteCategory.comp_apply,
        GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc]; rfl
    have huv : vPt = uPt := Over.OverMorphism.ext <|
      (comp_id vPt.left).symm.trans <| (Over.w vPt).trans <| (Over.w uPt).symm.trans (comp_id _)
    exact (hL1.trans hL2).trans ((hR.trans (hR1.trans hD)).trans
      (cA (fun u ↦ (ptEt ((sBi' ≫ f'_i i) ≫ fInc)).toPresheafFiber (etMk (𝟙 (Spec (.of B))))
        u G0.obj s) huv)).symm
  choose e_i he_i using hfac_i
  refine ⟨(injective_iff_map_eq_zero _).mpr fun s hs ↦ ?_, fun t ↦ ?_⟩
  · refine sh_sep_smallEtale G0 U_i g_i (range_specCorner_cover he) fun i ↦
      (ConcreteCategory.bijective_of_isIso (e_i i).hom).1 <| by
        rw [map_zero, ← he_i i s, hs, map_zero]
  · obtain ⟨s, hs⟩ := sh_glue_smallEtale G0 U_i g_i (range_specCorner_cover he)
      (fun i ↦ (e_i i).inv (((eB fInc).obj G0).obj.map (g'_i i).op t)) fun i j ↦ by
        by_cases hij : i = j
        · subst hij; have := isOpenImmersion_specCorner (he.idem i)
          have : Mono (g_i i) := ⟨fun _ _ hab ↦ MorphismProperty.Over.Hom.ext <|
            (cancel_mono (f_i i)).mp (cA (·.left) hab)⟩
          rw [(cancel_mono (g_i i)).mp (pullback.condition : pullback.fst (g_i i) (g_i i) ≫ _ = _)]
        · let eP := PreservesPullback.iso (Scheme.Etale.forget _ ⋙ Over.forget _) (g_i i) (g_i j)
          have : IsEmpty (pullback (g_i i) (g_i j)).left :=
            ⟨fun z ↦ (isEmpty_pullback_specCorner he hij).false (eP.hom z)⟩
          exact @Subsingleton.elim _ (subsingleton_obj_of_isEmpty_smallEtale G0 _) _ _
    refine ⟨s, sub_eq_zero.mp <| sh_sep_smallEtale ((eB fInc).obj G0) U'_i g'_i
      (range_specCorner_cover he') fun i ↦ ?_⟩
    rw [map_sub, sub_eq_zero, he_i i s, hs i]; exact cH (e_i i).inv_hom_id _

private lemma finiteStalkToStrictLocal_apply {X Y : Scheme.{u}} (f : X ⟶ Y) {R Ω : Type u}
    [CommRing R] [Field Ω] [Algebra R Ω] [IsSepClosed Ω] (ι : Spec (.of R) ⟶ Y)
    (F : EtSh.{u} X) (V : Y.Etale)
    (v : (ptEt (Spec.map (crH (algebraMap R Ω)) ≫ ι)).fiber.obj V)
    (s : ((eF f).obj F).obj.obj (op V)) :
    let ysh := Spec.map (crH (algebraMap R (TauCeti.StrictHenselization.algebra R Ω))) ≫ ι
    let p := pullback.fst f ysh
    finiteStalkToStrictLocal (Ω := Ω) f ι F
        ((ptEt (Spec.map (crH (algebraMap R Ω)) ≫ ι)).toPresheafFiber V v ((eF f).obj F).obj s) =
      ((eB p).obj F).obj.map (finiteStalkLiftMap f ι V v).op
        (((eA p).unit.app F).hom.app (op ((sbc f).obj V)) s) :=
  cH ((ptEt (Spec.map (crH (algebraMap R Ω)) ≫ ι)).toPresheafFiber_presheafFiberDesc _ _ V v) s

private lemma pbUnitComp_square {A B C D : Scheme.{u}} (q : A ⟶ B) (p : B ⟶ D) (p' : A ⟶ C)
    (π' : C ⟶ D) (hqp : q ≫ p = p' ≫ π') (F : EtSh.{u} D) (U : D.Etale)
    (s : F.obj.obj (op U)) :
    let eComp : (eB q).obj ((eB p).obj F) ≅ (eB p').obj ((eB π').obj F) :=
      (PaperLib.EtaleCohomology.smallEtalePullbackComp q p).symm.app F ≪≫
      (PaperLib.EtaleCohomology.smallEtalePullbackEq hqp).app F ≪≫
      (PaperLib.EtaleCohomology.smallEtalePullbackComp p' π').app F
    eComp.hom.hom.app (op ((sbc q).obj ((sbc p).obj U)))
        (((eA q).unit.app ((eB p).obj F)).hom.app (op ((sbc p).obj U))
          (((eA p).unit.app F).hom.app (op U) s)) =
      ((eB p').obj ((eB π').obj F)).obj.map
        ((PaperLib.EtaleCohomology.smallEtaleBaseChangeComp q p).inv.app U ≫
         (PaperLib.EtaleCohomology.smallEtaleBaseChangeEq hqp).hom.app U ≫
         (PaperLib.EtaleCohomology.smallEtaleBaseChangeComp p' π').hom.app U).op
        (((eA p').unit.app ((eB π').obj F)).hom.app (op ((sbc π').obj U))
          (((eA π').unit.app F).hom.app (op U) s)) := by
  intro eComp
  let ψ1 := (PaperLib.EtaleCohomology.smallEtalePullbackComp q p).inv.app F ≫
    (PaperLib.EtaleCohomology.smallEtalePullbackEq hqp).hom.app F
  let c := (PaperLib.EtaleCohomology.smallEtalePullbackComp p' π').hom.app F
  let ci := (PaperLib.EtaleCohomology.smallEtalePullbackComp p' π').inv.app F
  let L := (eB p').obj ((eB π').obj F); let M := (eB (p' ≫ π')).obj F
  let m1 := (PaperLib.EtaleCohomology.smallEtaleBaseChangeComp q p).inv.app U ≫
    (PaperLib.EtaleCohomology.smallEtaleBaseChangeEq hqp).hom.app U
  let m2 := (PaperLib.EtaleCohomology.smallEtaleBaseChangeComp p' π').hom.app U
  let m2i := (PaperLib.EtaleCohomology.smallEtaleBaseChangeComp p' π').inv.app U
  let s' := ((eA p').unit.app ((eB π').obj F)).hom.app (op ((sbc π').obj U))
    (((eA π').unit.app F).hom.app (op U) s)
  have h1 := pbUnitComp q p (p' ≫ π') hqp F U s; have h2 := pbUnitComp_id p' π' F U s
  have h2' : ((eA (p' ≫ π')).unit.app F).hom.app (op U) s =
      M.obj.map m2.op (ci.hom.app (op ((sbc p').obj ((sbc π').obj U))) s') := by
    have hmc : M.obj.map m2i.op ≫ M.obj.map m2.op = 𝟙 _ :=
      (M.obj.map_comp m2i.op m2.op).symm.trans <|
        (cA M.obj.map (op_comp.symm.trans (cA Quiver.Hom.op (Iso.hom_inv_id_app _ U)))).trans
          ((cA M.obj.map op_id).trans (M.obj.map_id _))
    exact (cH hmc.symm _).trans (cA (M.obj.map m2.op) h2.symm)
  have hfacE : eComp.hom = ψ1 ≫ c := (assoc _ _ _).symm
  have hstep1 : eComp.hom.hom.app (op ((sbc q).obj ((sbc p).obj U)))
      (((eA q).unit.app ((eB p).obj F)).hom.app (op ((sbc p).obj U))
        (((eA p).unit.app F).hom.app (op U) s)) =
      c.hom.app (op ((sbc q).obj ((sbc p).obj U)))
        (M.obj.map m1.op (((eA (p' ≫ π')).unit.app F).hom.app (op U) s)) :=
    (cH (cA (fun η : (eB q).obj ((eB p).obj F) ⟶ L ↦ η.hom.app _) hfacE) _).trans
      (cA (c.hom.app _) h1)
  have hnat1 := cH (c.hom.naturality m1.op) (((eA (p' ≫ π')).unit.app F).hom.app (op U) s)
  have hnat2 := cH (c.hom.naturality m2.op) (ci.hom.app (op ((sbc p').obj ((sbc π').obj U))) s')
  have hcancel : c.hom.app (op ((sbc p').obj ((sbc π').obj U)))
      (ci.hom.app (op ((sbc p').obj ((sbc π').obj U))) s') = s' :=
    cH (cA (fun η : L ⟶ L ↦ η.hom.app _)
      ((PaperLib.EtaleCohomology.smallEtalePullbackComp p' π').inv_hom_id_app F)) s'
  have hcomp : L.obj.map m2.op ≫ L.obj.map m1.op = L.obj.map (m1 ≫ m2).op :=
    (L.obj.map_comp m2.op m1.op).symm.trans (cA L.obj.map op_comp.symm)
  have hA : m1 ≫ m2 = (PaperLib.EtaleCohomology.smallEtaleBaseChangeComp q p).inv.app U ≫
      (PaperLib.EtaleCohomology.smallEtaleBaseChangeEq hqp).hom.app U ≫ m2 := assoc _ _ m2
  exact hstep1.trans <| hnat1.trans <|
    (cA (L.obj.map m1.op) ((cA (c.hom.app _) h2').trans (hnat2.trans (cA (L.obj.map m2.op)
      hcancel)))).trans <|
    (cH hcomp s').trans (cH (cA (fun z ↦ L.obj.map z.op) hA) s')

private lemma isIso_finiteBaseChange_qStar {X Y X' Y' : Scheme.{u}}
    {π' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {π : Y' ⟶ Y} (hpb : IsPullback π' f' f π)
    [IsFinite f] (F : EtSh.{u} X)
    {A A' : Type u} [CommRing A] [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
    [CommRing A'] [HenselianLocalRing A'] [IsSepClosed (IsLocalRing.ResidueField A')]
    (τ : A →+* A') [IsLocalHom τ]
    (ysh : Spec (.of A) ⟶ Y) (ysh' : Spec (.of A') ⟶ Y')
    (hτ_sq : Spec.map (crH τ) ≫ ysh = ysh' ≫ π) :
    let q : pullback f' ysh' ⟶ pullback f ysh :=
      pullback.lift (pullback.fst f' ysh' ≫ π') (pullback.snd f' ysh' ≫ Spec.map (crH τ))
        (by rw [assoc, hpb.w, ← assoc (pullback.fst f' ysh'), pullback.condition, assoc, ← hτ_sq,
          assoc])
    IsIso (sectionsPullback q ((eB (pullback.fst f ysh)).obj F)) := by
  intro q
  let X_A := pullback f ysh; let X'_A' := pullback f' ysh'; let p : X_A ⟶ X := pullback.fst f ysh
  have hqp : q ≫ p = pullback.fst f' ysh' ≫ π' := pullback.lift_fst _ _ _
  have hq_pb : IsPullback q (pullback.snd f' ysh') (pullback.snd f ysh) (Spec.map (crH τ)) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f ysh)
    rw [show q ≫ pullback.fst f ysh = pullback.fst f' ysh' ≫ π' from pullback.lift_fst _ _ _, hτ_sq]
    exact (IsPullback.of_hasPullback f' ysh').paste_horiz hpb
  have : IsFinite (pullback.snd f ysh) := inferInstance
  have : IsAffine X_A := isAffine_of_isAffineHom (pullback.snd f ysh)
  let eBiso := X_A.isoSpec; let B := Γ(X_A, ⊤)
  let φB : CommRingCat.of A ⟶ B := (Scheme.ΓSpecIso (.of A)).inv ≫ (pullback.snd f ysh).appTop
  have hφB_spec : Spec.map φB = eBiso.inv ≫ pullback.snd f ysh := by
    rw [Iso.eq_inv_comp]; change X_A.toSpecΓ ≫ Spec.map φB = _
    rw [show Spec.map φB = Spec.map (pullback.snd f ysh).appTop ≫
        Spec.map (Scheme.ΓSpecIso (.of A)).inv from Spec.map_comp _ _, ← assoc,
      ← Scheme.toSpecΓ_naturality _, assoc, ← SpecMap_ΓSpecIso_hom (.of A), ← Spec.map_comp,
      Iso.inv_hom_id, Spec.map_id, comp_id]
  let _ : Algebra A B := φB.hom.toAlgebra; let _ : Algebra A A' := τ.toAlgebra
  have : Module.Finite A B := RingHom.finite_algebraMap.mp
    ((IsFinite.SpecMap_iff φB).mp (hφB_spec.symm ▸ inferInstance))
  let B' := B ⊗[A] A'
  let eX'_iso : X'_A' ≅ Spec (.of B') :=
    hq_pb.isoPullback ≪≫
    asIso (pullback.map (pullback.snd f ysh) (Spec.map (crH τ)) (Spec.map φB) (Spec.map (crH τ))
      eBiso.hom (𝟙 _) (𝟙 _) (by rw [hφB_spec, ← assoc, eBiso.hom_inv_id, id_comp, comp_id])
      (by simp)) ≪≫ pullbackSpecIso A B A'
  let incL := Algebra.TensorProduct.includeLeftRingHom (R := A) (A := B) (B := A')
  let fInc : Spec (.of B') ⟶ Spec (.of B) := Spec.map (crH incL)
  have hq_spec : q ≫ eBiso.hom = eX'_iso.hom ≫ fInc := by
    dsimp only [eX'_iso, Iso.trans_hom, fInc, incL]; rw [assoc, assoc, pullbackSpecIso_hom_fst]
    change q ≫ eBiso.hom = hq_pb.isoPullback.hom ≫
      pullback.lift (pullback.fst _ _ ≫ eBiso.hom) _ _ ≫
      pullback.fst (Spec.map φB) (Spec.map (crH τ))
    rw [pullback.lift_fst, ← assoc, hq_pb.isoPullback_hom_fst]
  have hq_eq : (eX'_iso.hom ≫ fInc) ≫ eBiso.inv = q := by
    rw [← hq_spec, assoc, eBiso.hom_inv_id, comp_id]
  let G0 := (eB eBiso.inv).obj ((eB p).obj F)
  have := isIso_sectionsPullback_of_isIso eBiso.inv ((eB p).obj F)
  have : IsIso (sectionsPullback fInc G0) := (ConcreteCategory.isIso_iff_bijective _).mpr
    (bijective_sectionsPullback_finite_strictHenselian (A := A) (A' := A') (B := B) G0)
  have := isIso_sectionsPullback_of_isIso eX'_iso.hom ((eB fInc).obj G0)
  have := isIso_sectionsPullback_comp eX'_iso.hom fInc (eX'_iso.hom ≫ fInc) rfl G0
  exact isIso_sectionsPullback_comp (eX'_iso.hom ≫ fInc) eBiso.inv q hq_eq ((eB p).obj F)

private lemma finiteBaseChange_stalk_square {X Y X' Y' : Scheme.{u}}
    {π' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {π : Y' ⟶ Y} (hpb : IsPullback π' f' f π)
    [IsFinite f] [IsFinite f'] (F : EtSh.{u} X)
    {R R' Ω : Type u} [CommRing R] [CommRing R'] [Field Ω] [IsSepClosed Ω]
    [Algebra R Ω] [Algebra R' Ω]
    (ι : Spec (.of R) ⟶ Y) [IsOpenImmersion ι]
    (ι' : Spec (.of R') ⟶ Y') [IsOpenImmersion ι']
    (ρ : CommRingCat.of R ⟶ CommRingCat.of R') (hρ_spec : Spec.map ρ ≫ ι = ι' ≫ π)
    (hρ_alg : (RingHom.id Ω).comp (algebraMap R Ω) = (algebraMap R' Ω).comp ρ.hom) :
    let y0 : Spec (.of Ω) ⟶ Y := Spec.map (crH (algebraMap R Ω)) ≫ ι
    let y0' : Spec (.of Ω) ⟶ Y' := Spec.map (crH (algebraMap R' Ω)) ≫ ι'
    let A := TauCeti.StrictHenselization.algebra R Ω
    let A' := TauCeti.StrictHenselization.algebra R' Ω
    let τ : A →+* A' := TauCeti.StrictHenselization.map ρ.hom (RingHom.id Ω) hρ_alg
    let ysh : Spec (.of A) ⟶ Y := Spec.map (crH (algebraMap R A)) ≫ ι
    let ysh' : Spec (.of A') ⟶ Y' := Spec.map (crH (algebraMap R' A')) ≫ ι'
    have hτ_sq : Spec.map (crH τ) ≫ ysh = ysh' ≫ π := by
      dsimp only [ysh, ysh']; rw [← assoc, ← Spec.map_comp,
        show crH (algebraMap R A) ≫ crH τ = ρ ≫ crH (algebraMap R' A') from
          CommRingCat.hom_ext (TauCeti.StrictHenselization.map_comp_algebraMap _ _ _),
        Spec.map_comp, assoc, hρ_spec, ← assoc]
    let p := pullback.fst f ysh; let p' := pullback.fst f' ysh'
    let q : pullback f' ysh' ⟶ pullback f ysh :=
      pullback.lift (p' ≫ π') (pullback.snd f' ysh' ≫ Spec.map (crH τ))
        (by rw [assoc, hpb.w, ← assoc p', pullback.condition, assoc, ← hτ_sq, assoc])
    let eComp : (eB q).obj ((eB p).obj F) ≅ (eB p').obj ((eB π').obj F) :=
      (PaperLib.EtaleCohomology.smallEtalePullbackComp q p).symm.app F ≪≫
      (PaperLib.EtaleCohomology.smallEtalePullbackEq (pullback.lift_fst _ _ _)).app F ≪≫
      (PaperLib.EtaleCohomology.smallEtalePullbackComp p' π').app F
    let qStar := sectionsPullback q ((eB p).obj F) ≫ eComp.hom.hom.app (op (etMk (𝟙 _)))
    have hy_comm : y0 = y0' ≫ π := by
      dsimp only [y0, y0']; rw [assoc, ← hρ_spec, ← assoc, ← Spec.map_comp]
      exact cA (· ≫ ι) (cA Spec.map (CommRingCat.hom_ext hρ_alg))
    (ptEt y0').sheafFiber.map (smallEtaleBaseChangeHom hpb.w F) ≫
        (finitePushforwardStalkIsoStrictLocal (Ω := Ω) f' ι' ((eB π').obj F)).hom =
      (smallEtalePullbackStalkObjIso π y0' ((eF f).obj F)).hom ≫
        (ptSheafFiberObjIso (eqToIso (congrArg ptEt hy_comm)) ((eF f).obj F)).hom ≫
        (finitePushforwardStalkIsoStrictLocal (Ω := Ω) f ι F).hom ≫ qStar := by
  intro y0 y0' A A' τ ysh ysh' hτ_sq p p' q eComp qStar hy_comm
  let X_A := pullback f ysh; let X'_A' := pullback f' ysh'
  have hqp : q ≫ p = p' ≫ π' := pullback.lift_fst _ _ _
  let α_f := finitePushforwardStalkIsoStrictLocal (Ω := Ω) f ι F
  let α_f' := finitePushforwardStalkIsoStrictLocal (Ω := Ω) f' ι' ((eB π').obj F)
  let stπ := smallEtalePullbackStalkObjIso π y0' ((eF f).obj F)
  let eY : ptEt y0 ≅ ptEt (y0' ≫ π) := eqToIso (congrArg ptEt hy_comm)
  let L := (eB p').obj ((eB π').obj F)
  refine (ptEt y0').presheafFiber_hom_ext fun U' u' ↦ AddCommGrpCat.hom_ext <|
    AddMonoidHom.ext fun s' ↦ ?_
  have h_gen (V : Y.Etale) (v : (ptEt (y0' ≫ π)).fiber.obj V)
      (s : ((eF f).obj F).obj.obj (op V)) :
      ((ptEt y0').sheafFiber.map (smallEtaleBaseChangeHom hpb.w F) ≫ α_f'.hom)
        (stπ.inv ((ptEt (y0' ≫ π)).toPresheafFiber V v ((eF f).obj F).obj s)) =
      (stπ.hom ≫ (ptSheafFiberObjIso eY ((eF f).obj F)).hom ≫ α_f.hom ≫ qStar)
        (stπ.inv ((ptEt (y0' ≫ π)).toPresheafFiber V v ((eF f).obj F).obj s)) := by
    let v' : (ptEt y0').fiber.obj ((sbc π).obj V) :=
      Over.homMk (pullback.lift y0' v.left (Over.w v).symm ≫ (pbI π V).inv)
        ((pbI_inv_fst'' π V _).trans (pullback.lift_fst _ _ _))
    let v0 : (ptEt y0).fiber.obj V := Over.homMk v.left ((Over.w v).trans hy_comm.symm)
    have hst_inv : stπ.inv ((ptEt (y0' ≫ π)).toPresheafFiber V v ((eF f).obj F).obj s) =
        (ptEt y0').toPresheafFiber ((sbc π).obj V) v' ((eB π).obj ((eF f).obj F)).obj
          (((eA π).unit.app ((eF f).obj F)).hom.app (op V) s) := by
      apply (ConcreteCategory.bijective_of_isIso stπ.hom).1
      have hL : stπ.hom (stπ.inv ((ptEt (y0' ≫ π)).toPresheafFiber V v ((eF f).obj F).obj s)) =
          (ptEt (y0' ≫ π)).toPresheafFiber V v ((eF f).obj F).obj s := cH stπ.inv_hom_id _
      refine hL.trans (Eq.symm ?_)
      rw [smallEtalePullbackStalkObjIso_hom_toPresheafFiber]
      exact cA (fun u ↦ (ptEt (y0' ≫ π)).toPresheafFiber V u ((eF f).obj F).obj s) <|
        Over.OverMorphism.ext <| (pbI_inv_snd'' π V _).trans (pullback.lift_snd _ _ _)
    let mMate := (PaperLib.EtaleCohomology.smallEtaleBaseChangeComp f' π).inv.app V ≫
      (PaperLib.EtaleCohomology.smallEtaleBaseChangeEq hpb.w.symm).hom.app V ≫
      (PaperLib.EtaleCohomology.smallEtaleBaseChangeComp π' f).hom.app V
    have hmate : ((eA π).unit.app ((eF f).obj F)).hom.app (op V) ≫
        (smallEtaleBaseChangeHom hpb.w F).hom.app (op ((sbc π).obj V)) =
        ((eA π').unit.app F).hom.app (op ((sbc f).obj V)) ≫
        ((eB π').obj F).obj.map mMate.op := by
      have h1 := ((eA π).homEquiv _ _).apply_symm_apply
        ((eF f).map ((eA π').unit.app F) ≫
          (PaperLib.EtaleCohomology.smallEtalePushforwardComp π' f).inv.app _ ≫
          (PaperLib.EtaleCohomology.smallEtalePushforwardEq hpb.w).hom.app _ ≫
          (PaperLib.EtaleCohomology.smallEtalePushforwardComp f' π).hom.app _)
      have h2 := cA (fun η : (eF f).obj F ⟶ _ ↦ η.hom.app (op V)) h1
      let P := (eB π').obj F
      let a1 := (PaperLib.EtaleCohomology.smallEtaleBaseChangeComp π' f).hom.app V
      let a2 := (PaperLib.EtaleCohomology.smallEtaleBaseChangeEq hpb.w.symm).hom.app V
      let a3 := (PaperLib.EtaleCohomology.smallEtaleBaseChangeComp f' π).inv.app V
      have h3 : (((PaperLib.EtaleCohomology.smallEtalePushforwardComp π' f).inv.app P).hom.app
          (op V)) ≫
          (((PaperLib.EtaleCohomology.smallEtalePushforwardEq hpb.w).hom.app P).hom.app (op V)) ≫
          (((PaperLib.EtaleCohomology.smallEtalePushforwardComp f' π).hom.app P).hom.app (op V)) =
          P.obj.map a1.op ≫ P.obj.map a2.op ≫ P.obj.map a3.op := by
        rw [PaperLib.EtaleCohomology.smallEtalePushforwardComp_inv_app_app,
          ← PaperLib.EtaleCohomology.smallEtalePushforwardEq_inv_eq_symm hpb.w.symm,
          PaperLib.EtaleCohomology.smallEtalePushforwardEq_inv_app_app, pfC_hom_app_app]; rfl
      have hc1 : P.obj.map a2.op ≫ P.obj.map a3.op = P.obj.map (a3 ≫ a2).op :=
        (P.obj.map_comp _ _).symm.trans (cA P.obj.map op_comp.symm)
      have hc2 : P.obj.map a1.op ≫ P.obj.map (a3 ≫ a2).op = P.obj.map ((a3 ≫ a2) ≫ a1).op :=
        (P.obj.map_comp _ _).symm.trans (cA P.obj.map op_comp.symm)
      exact h2.trans (cA (((eA π').unit.app F).hom.app (op ((sbc f).obj V)) ≫ ·)
        (h3.trans <| (cA (P.obj.map a1.op ≫ ·) hc1).trans <|
          hc2.trans (cA (fun z ↦ P.obj.map z.op) (assoc a3 a2 a1))))
    let mL : etMk (𝟙 X'_A') ⟶ (sbc p').obj ((sbc π').obj ((sbc f).obj V)) :=
      finiteStalkLiftMap f' ι' ((sbc π).obj V) v' ≫ (sbc p').map mMate
    let s1 := ((eA p').unit.app ((eB π').obj F)).hom.app (op ((sbc π').obj ((sbc f).obj V)))
      (((eA π').unit.app F).hom.app (op ((sbc f).obj V)) s)
    have hL_eval : ((ptEt y0').sheafFiber.map (smallEtaleBaseChangeHom hpb.w F) ≫ α_f'.hom)
        (stπ.inv ((ptEt (y0' ≫ π)).toPresheafFiber V v ((eF f).obj F).obj s)) =
        L.obj.map mL.op s1 := by
      rw [hst_inv]
      have hnat_bc := cH ((ptEt y0').toPresheafFiber_naturality
        (smallEtaleBaseChangeHom hpb.w F).hom ((sbc π).obj V) v')
        (((eA π).unit.app ((eF f).obj F)).hom.app (op V) s)
      have hs1 : ((ptEt y0').sheafFiber.map (smallEtaleBaseChangeHom hpb.w F) ≫ α_f'.hom)
          ((ptEt y0').toPresheafFiber ((sbc π).obj V) v' ((eB π).obj ((eF f).obj F)).obj
            (((eA π).unit.app ((eF f).obj F)).hom.app (op V) s)) =
          α_f'.hom ((ptEt y0').toPresheafFiber ((sbc π).obj V) v'
            ((eF f').obj ((eB π').obj F)).obj
            (((eB π').obj F).obj.map mMate.op
              (((eA π').unit.app F).hom.app (op ((sbc f).obj V)) s))) :=
        (cA α_f'.hom hnat_bc).trans <|
          cA (fun x ↦ α_f'.hom ((ptEt y0').toPresheafFiber ((sbc π).obj V) v'
            ((eF f').obj ((eB π').obj F)).obj x)) (cH hmate s)
      have hs2 := finiteStalkToStrictLocal_apply (Ω := Ω) f' ι' ((eB π').obj F)
        ((sbc π).obj V) v'
        (((eB π').obj F).obj.map mMate.op (((eA π').unit.app F).hom.app (op ((sbc f).obj V)) s))
      have hnat_p' := cH (((eA p').unit.app ((eB π').obj F)).hom.naturality mMate.op)
        (((eA π').unit.app F).hom.app (op ((sbc f).obj V)) s)
      have hmc : L.obj.map ((sbc p').map mMate).op ≫
          L.obj.map (finiteStalkLiftMap f' ι' ((sbc π).obj V) v').op = L.obj.map mL.op :=
        (L.obj.map_comp _ _).symm.trans (cA L.obj.map op_comp.symm)
      exact hs1.trans <| hs2.trans <| (cA (L.obj.map _) hnat_p').trans (cH hmc s1)
    let tQ := ((Scheme.Etale.mkIdTerminal X'_A').uniqueUpToIso (isTerminalBaseChangeMkId q)).hom
    let mR1 : etMk (𝟙 X'_A') ⟶ (sbc q).obj ((sbc p).obj ((sbc f).obj V)) :=
      tQ ≫ (sbc q).map (finiteStalkLiftMap f ι V v0)
    let mR2 := (PaperLib.EtaleCohomology.smallEtaleBaseChangeComp q p).inv.app ((sbc f).obj V) ≫
      (PaperLib.EtaleCohomology.smallEtaleBaseChangeEq hqp).hom.app ((sbc f).obj V) ≫
      (PaperLib.EtaleCohomology.smallEtaleBaseChangeComp p' π').hom.app ((sbc f).obj V)
    let mR : etMk (𝟙 X'_A') ⟶ (sbc p').obj ((sbc π').obj ((sbc f).obj V)) := mR1 ≫ mR2
    have hR_eval : (stπ.hom ≫ (ptSheafFiberObjIso eY ((eF f).obj F)).hom ≫ α_f.hom ≫ qStar)
        (stπ.inv ((ptEt (y0' ≫ π)).toPresheafFiber V v ((eF f).obj F).obj s)) =
        L.obj.map mR.op s1 := by
      have hs0 : stπ.hom (stπ.inv ((ptEt (y0' ≫ π)).toPresheafFiber V v ((eF f).obj F).obj s)) =
          (ptEt (y0' ≫ π)).toPresheafFiber V v ((eF f).obj F).obj s := cH stπ.inv_hom_id _
      have hs1 := ptSheafFiberObjIso_eqToIso_toPresheafFiber hy_comm ((eF f).obj F) V v s
      have hs2 := finiteStalkToStrictLocal_apply (Ω := Ω) f ι F V v0 s
      let sP := ((eA p).unit.app F).hom.app (op ((sbc f).obj V)) s
      let uQ := ((eA q).unit.app ((eB p).obj F)).hom
      have hnat_q := cH (uQ.naturality (finiteStalkLiftMap f ι V v0).op) sP
      have hmcQ : ((eB q).obj ((eB p).obj F)).obj.map ((sbc q).map (finiteStalkLiftMap f ι V v0)).op
          ≫ ((eB q).obj ((eB p).obj F)).obj.map tQ.op =
          ((eB q).obj ((eB p).obj F)).obj.map mR1.op :=
        (((eB q).obj ((eB p).obj F)).obj.map_comp _ _).symm.trans
          (cA ((eB q).obj ((eB p).obj F)).obj.map op_comp.symm)
      have hnatE := cH (eComp.hom.hom.naturality mR1.op) (uQ.app _ sP)
      have hunit := pbUnitComp_square q p p' π' hqp F ((sbc f).obj V) s
      have hmcL : L.obj.map mR2.op ≫ L.obj.map mR1.op = L.obj.map mR.op :=
        (L.obj.map_comp _ _).symm.trans (cA L.obj.map op_comp.symm)
      change qStar (α_f.hom ((ptSheafFiberObjIso eY ((eF f).obj F)).hom (stπ.hom (stπ.inv _)))) = _
      rw [hs0, hs1, finitePushforwardStalkIsoStrictLocal_hom, hs2]
      change eComp.hom.hom.app (op (etMk (𝟙 X'_A')))
        (((eB q).obj ((eB p).obj F)).obj.map tQ.op
          (uQ.app (op (etMk (𝟙 X_A)))
            (((eB p).obj F).obj.map (finiteStalkLiftMap f ι V v0).op sP))) = _
      exact (cA (eComp.hom.hom.app _ ∘ ((eB q).obj ((eB p).obj F)).obj.map tQ.op) hnat_q).trans <|
        (cA (eComp.hom.hom.app _) (cH hmcQ (uQ.app _ sP))).trans <|
        hnatE.trans <| (cA (L.obj.map mR1.op) hunit).trans (cH hmcL s1)
    have hw1 {Z : X'.Etale} (γ : etMk (𝟙 X'_A') ⟶ (sbc p').obj Z) :
        (γ.left ≫ sbcP p' Z) ≫ Z.hom = 𝟙 X'_A' ≫ p' := by
      rw [assoc, PaperLib.EtaleCohomology.smallEtaleBaseChangeProj_comp_hom, ← assoc,
        MorphismProperty.Over.w γ]; rfl
    have hw2 {U : X.Etale} (γ : etMk (𝟙 X'_A') ⟶ (sbc p').obj ((sbc π').obj U)) :
        ((γ.left ≫ sbcP p' ((sbc π').obj U)) ≫ sbcP π' U) ≫ U.hom = 𝟙 X'_A' ≫ p' ≫ π' :=
      (assoc (γ.left ≫ sbcP p' ((sbc π').obj U)) (sbcP π' U) U.hom).trans <|
        (cA ((γ.left ≫ sbcP p' ((sbc π').obj U)) ≫ ·)
          (PaperLib.EtaleCohomology.smallEtaleBaseChangeProj_comp_hom π' U)).trans <|
        (assoc (γ.left ≫ sbcP p' ((sbc π').obj U)) ((sbc π').obj U).hom π').symm.trans <|
        (cA (· ≫ π') (hw1 γ)).trans (assoc (𝟙 X'_A') p' π')
    have hmLR : mL = mR := by
      refine PaperLib.EtaleCohomology.smallEtaleBaseChange_hom_ext p' ?_
      refine PaperLib.EtaleCohomology.smallEtaleBaseChange_scheme_hom_ext π' ((sbc f).obj V) ?_
        ((hw1 mL).trans (hw1 mR).symm)
      refine PaperLib.EtaleCohomology.smallEtaleBaseChange_scheme_hom_ext f V ?_
        ((hw2 mL).trans (hw2 mR).symm)
      have hσ_compat :
          Spec.map (crH τ) ≫
            (existsUnique_strictHenselization_lift ι V v0.left (Over.w v0)).choose =
          (existsUnique_strictHenselization_lift ι' ((sbc π).obj V) v'.left (Over.w v')).choose ≫
            sbcP π V := by
        let σV := (existsUnique_strictHenselization_lift ι V v0.left (Over.w v0)).choose
        let σV' := (existsUnique_strictHenselization_lift ι' ((sbc π).obj V) v'.left
          (Over.w v')).choose
        have h1 : (Spec.map (crH τ) ≫ σV) ≫ V.hom = ysh' ≫ π := by
          rw [assoc, (existsUnique_strictHenselization_lift ι V v0.left
            (Over.w v0)).choose_spec.1.1, hτ_sq]
        have h2 : (σV' ≫ sbcP π V) ≫ V.hom = ysh' ≫ π := by
          rw [assoc, PaperLib.EtaleCohomology.smallEtaleBaseChangeProj_comp_hom, ← assoc,
            (existsUnique_strictHenselization_lift ι' ((sbc π).obj V) v'.left
              (Over.w v')).choose_spec.1.1]
        have ht_pt :
            Spec.map (crH (TauCeti.StrictHenselization.toTarget R' Ω).toRingHom) default =
            IsLocalRing.closedPoint A' := PrimeSpectrum.ext <| by
          change Ideal.comap (TauCeti.StrictHenselization.toTarget R' Ω).toRingHom ⊥ =
            IsLocalRing.maximalIdeal A'
          rw [← RingHom.ker_eq_comap_bot]
          exact TauCeti.StrictHenselization.ker_toTarget_eq_maximalIdeal R' Ω
        refine eq_of_etale_localRing_closedPoint V.hom _ ht_pt (h1.trans h2.symm) ?_
        let tR' := Spec.map (crH (TauCeti.StrictHenselization.toTarget R' Ω).toRingHom)
        let tR := Spec.map (crH (TauCeti.StrictHenselization.toTarget R Ω).toRingHom)
        have ht_comp : tR' ≫ Spec.map (crH τ) = tR := by
          dsimp only [tR', tR]; rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext
          exact TauCeti.StrictHenselization.toTarget_comp_map ρ.hom (RingHom.id Ω) hρ_alg
        have hL' : tR' ≫ Spec.map (crH τ) ≫ σV = v0.left :=
          (assoc tR' (Spec.map (crH τ)) σV).symm.trans <|
            (cA (· ≫ σV) ht_comp).trans
              (existsUnique_strictHenselization_lift ι V v0.left (Over.w v0)).choose_spec.1.2
        have hR' : tR' ≫ σV' ≫ sbcP π V = v0.left :=
          (assoc tR' σV' (sbcP π V)).symm.trans <|
            (cA (· ≫ sbcP π V) (existsUnique_strictHenselization_lift ι' ((sbc π).obj V) v'.left
              (Over.w v')).choose_spec.1.2).trans <|
              (pbI_inv_snd'' π V _).trans (pullback.lift_snd _ _ _)
        exact hL'.trans hR'.symm
      have hcomp_pr : ((PaperLib.EtaleCohomology.smallEtaleBaseChangeComp p' π').hom.app
          ((sbc f).obj V)).left ≫ sbcP p' ((sbc π').obj ((sbc f).obj V)) ≫
            sbcP π' ((sbc f).obj V) = sbcP (p' ≫ π') ((sbc f).obj V) :=
        PaperLib.EtaleCohomology.smallEtaleBaseChangeComp_hom_proj p' π' ((sbc f).obj V)
      have hLHS : ((mL.left ≫ sbcP p' ((sbc π').obj ((sbc f).obj V))) ≫
            sbcP π' ((sbc f).obj V)) ≫ sbcP f V = pullback.snd f' ysh' ≫ Spec.map (crH τ) ≫
            (existsUnique_strictHenselization_lift ι V v0.left (Over.w v0)).choose := by
        let l' := (finiteStalkLiftMap f' ι' ((sbc π).obj V) v').left
        let a1 := ((PaperLib.EtaleCohomology.smallEtaleBaseChangeComp π' f).hom.app V).left
        let a2 := ((PaperLib.EtaleCohomology.smallEtaleBaseChangeEq hpb.w.symm).hom.app V).left
        let a3 := ((PaperLib.EtaleCohomology.smallEtaleBaseChangeComp f' π).inv.app V).left
        have hpr1 : a1 ≫ sbcP π' ((sbc f).obj V) ≫ sbcP f V = sbcP (π' ≫ f) V :=
          PaperLib.EtaleCohomology.smallEtaleBaseChangeComp_hom_proj π' f V
        have hpr2 : a2 ≫ sbcP (π' ≫ f) V = sbcP (f' ≫ π) V := bcE_hom_proj' hpb.w.symm V
        have hpr3 : a3 ≫ sbcP (f' ≫ π) V = sbcP f' ((sbc π).obj V) ≫ sbcP π V :=
          bcC_inv_proj' f' π V
        have hmP : ((sbc p').map mMate).left ≫ sbcP p' ((sbc π').obj ((sbc f).obj V)) =
            sbcP p' ((sbc f').obj ((sbc π).obj V)) ≫ a3 ≫ a2 ≫ a1 :=
          PaperLib.EtaleCohomology.smallEtaleBaseChange_map_proj p' mMate
        change (((l' ≫ ((sbc p').map mMate).left) ≫ sbcP p' ((sbc π').obj ((sbc f).obj V))) ≫
            sbcP π' ((sbc f).obj V)) ≫ sbcP f V = _
        rw [assoc l', hmP]; simp only [assoc]
        rw [hpr1, hpr2, hpr3, ← assoc (sbcP p' _), ← assoc l', finiteStalkLiftMap_proj]
        exact (assoc (pullback.snd f' ysh') _ (sbcP π V)).trans
          (cA (pullback.snd f' ysh' ≫ ·) hσ_compat.symm)
      have hRHS : ((mR.left ≫ sbcP p' ((sbc π').obj ((sbc f).obj V))) ≫
            sbcP π' ((sbc f).obj V)) ≫ sbcP f V = pullback.snd f' ysh' ≫ Spec.map (crH τ) ≫
            (existsUnique_strictHenselization_lift ι V v0.left (Over.w v0)).choose := by
        let b1 := ((PaperLib.EtaleCohomology.smallEtaleBaseChangeComp q p).inv.app
          ((sbc f).obj V)).left
        let b2 := ((PaperLib.EtaleCohomology.smallEtaleBaseChangeEq hqp).hom.app
          ((sbc f).obj V)).left
        let b3 := ((PaperLib.EtaleCohomology.smallEtaleBaseChangeComp p' π').hom.app
          ((sbc f).obj V)).left
        have hb3 : b3 ≫ sbcP p' ((sbc π').obj ((sbc f).obj V)) ≫ sbcP π' ((sbc f).obj V) ≫
              sbcP f V = sbcP (p' ≫ π') ((sbc f).obj V) ≫ sbcP f V := by
          rw [← assoc (sbcP p' _), ← assoc b3, hcomp_pr]
        have htQ_proj : tQ.left ≫ sbcP q (etMk (𝟙 X_A)) = q := by
          rw [← comp_id (tQ.left ≫ sbcP q (etMk (𝟙 X_A)))]
          exact (assoc tQ.left _ (etMk (𝟙 X_A)).hom).trans <|
            (cA (tQ.left ≫ ·)
              (PaperLib.EtaleCohomology.smallEtaleBaseChangeProj_comp_hom q _)).trans <|
              (assoc tQ.left _ q).symm.trans <| (cA (· ≫ q) (MorphismProperty.Over.w tQ)).trans
                (id_comp q)
        change ((((tQ.left ≫ ((sbc q).map (finiteStalkLiftMap f ι V v0)).left) ≫ b1 ≫ b2 ≫ b3) ≫
            sbcP p' ((sbc π').obj ((sbc f).obj V))) ≫ sbcP π' ((sbc f).obj V)) ≫ sbcP f V = _
        simp only [assoc]
        rw [hb3, bcE_hom_proj'_assoc, bcC_inv_proj'_assoc,
          PaperLib.EtaleCohomology.smallEtaleBaseChange_map_proj_assoc, finiteStalkLiftMap_proj]
        exact (assoc tQ.left _ _).symm.trans <| (cA (· ≫ _) htQ_proj).trans <|
          (assoc q _ _).symm.trans <| (cA (· ≫ _) (pullback.lift_snd _ _ _)).trans (assoc _ _ _)
      exact hLHS.trans hRHS.symm
    exact hL_eval.trans <| (cH (cA (fun z ↦ L.obj.map z.op) hmLR) s1).trans hR_eval.symm
  have hsurj : Function.Surjective stπ.inv := (ConcreteCategory.bijective_of_isIso stπ.inv).2
  obtain ⟨z, hz⟩ := hsurj ((ptEt y0').toPresheafFiber U' u' ((eB π).obj ((eF f).obj F)).obj s')
  obtain ⟨V, v, s, rfl⟩ := (ptEt (y0' ≫ π)).toPresheafFiber_jointly_surjective z
  change ((ptEt y0').sheafFiber.map (smallEtaleBaseChangeHom hpb.w F) ≫ α_f'.hom)
      ((ptEt y0').toPresheafFiber U' u' ((eB π).obj ((eF f).obj F)).obj s') =
    (stπ.hom ≫ (ptSheafFiberObjIso eY ((eF f).obj F)).hom ≫ α_f.hom ≫ qStar)
      ((ptEt y0').toPresheafFiber U' u' ((eB π).obj ((eF f).obj F)).obj s')
  exact (cA _ hz.symm).trans <| (h_gen V v s).trans (cA _ hz)

/-- **SGA 4 VIII §5.6 (Finite Base Change — isomorphism of the Beck–Chevalley morphism)**: for any
Cartesian square `IsPullback π' f' f π` with `[IsFinite f]` and any abelian small-étale sheaf `F`
on `X`, the canonical base-change morphism `π^* (f_* F) ⟶ f'_* (π'^* F)` is an isomorphism. -/
theorem isIso_smallEtaleBaseChangeHom_of_isFinite {X Y X' Y' : Scheme.{u}}
    {π' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {π : Y' ⟶ Y} (hpb : IsPullback π' f' f π)
    [IsFinite f] (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    IsIso (smallEtaleBaseChangeHom hpb.w F) := by
  have : IsFinite f' := MorphismProperty.of_isPullback hpb inferInstance
  refine isIso_of_stalks_isIso (smallEtaleBaseChangeHom hpb.w F) fun Ω _ _ y' ↦ ?_
  let y : Spec (.of Ω) ⟶ Y := y' ≫ π
  let covY := Y.affineOpenCover; let idxY := covY.idx (y default)
  let R : Type u := covY.X idxY; let ι : Spec (.of R) ⟶ Y := covY.f idxY
  have hsubY : Set.range y ⊆ Set.range ι := fun _ ⟨z, hz⟩ ↦
    hz ▸ Subsingleton.elim z default ▸ covY.covers (y default)
  let ψR : CommRingCat.of R ⟶ CommRingCat.of Ω :=
    (Scheme.Spec.preimage (IsOpenImmersion.lift ι y hsubY)).unop
  let _ : Algebra R Ω := ψR.hom.toAlgebra
  have hy_eq : Spec.map (crH (algebraMap R Ω)) ≫ ι = y := by
    change Scheme.Spec.map ψR.op ≫ ι = y; rw [Quiver.Hom.op_unop, Scheme.Spec.map_preimage]
    exact IsOpenImmersion.lift_fac _ _ _
  obtain ⟨_, ⟨U', hU'aff, rfl⟩, hy'U', hU'sub⟩ := Y'.isBasis_affineOpens.exists_subset_of_mem_open
    (show y' default ∈ (π ⁻¹' Set.range ι) from hsubY ⟨default, rfl⟩)
    (ι.isOpenMap.isOpen_range.preimage π.continuous)
  let U'o : Y'.Opens := U'; let R' : Type u := Γ(U'o.toScheme, ⊤)
  have : IsAffine U'o.toScheme := hU'aff
  let ι' : Spec (.of R') ⟶ Y' := U'o.toScheme.isoSpec.inv ≫ U'o.ι
  have : IsOpenImmersion ι' := inferInstance
  have hsubY' : Set.range y' ⊆ Set.range ι' := fun _ ⟨z, hz⟩ ↦ by
    rw [← hz, Subsingleton.elim z default]
    exact ⟨U'o.toScheme.isoSpec.hom ⟨y' default, hy'U'⟩, cA (fun φ : U'o.toScheme ⟶ Y' ↦
      φ ⟨y' default, hy'U'⟩) (U'o.toScheme.isoSpec.hom_inv_id_assoc U'o.ι)⟩
  let ψR' : CommRingCat.of R' ⟶ CommRingCat.of Ω :=
    (Scheme.Spec.preimage (IsOpenImmersion.lift ι' y' hsubY')).unop
  let _ : Algebra R' Ω := ψR'.hom.toAlgebra
  have hy'_eq : Spec.map (crH (algebraMap R' Ω)) ≫ ι' = y' := by
    change Scheme.Spec.map ψR'.op ≫ ι' = y'; rw [Quiver.Hom.op_unop, Scheme.Spec.map_preimage]
    exact IsOpenImmersion.lift_fac _ _ _
  have hsub_π : Set.range (ι' ≫ π) ⊆ Set.range ι := fun _ ⟨z, hz⟩ ↦
    hz ▸ hU'sub (U'o.toScheme.isoSpec.inv z).2
  let ρ : CommRingCat.of R ⟶ CommRingCat.of R' :=
    (Scheme.Spec.preimage (IsOpenImmersion.lift ι (ι' ≫ π) hsub_π)).unop
  have hρ_spec : Spec.map ρ ≫ ι = ι' ≫ π := by
    change Scheme.Spec.map ρ.op ≫ ι = ι' ≫ π; rw [Quiver.Hom.op_unop, Scheme.Spec.map_preimage]
    exact IsOpenImmersion.lift_fac _ _ _
  have hρ_alg : (RingHom.id Ω).comp (algebraMap R Ω) = (algebraMap R' Ω).comp ρ.hom := by
    change (crH (algebraMap R Ω)).hom = (ρ ≫ crH (algebraMap R' Ω)).hom
    refine CommRingCat.hom_ext_iff.mp <| Quiver.Hom.op_inj <| Scheme.Spec.map_injective ?_
    rw [op_comp, Scheme.Spec.map_comp]; apply (cancel_mono ι).mp
    change Spec.map (crH (algebraMap R Ω)) ≫ ι = Spec.map (crH (algebraMap R' Ω)) ≫ Spec.map ρ ≫ ι
    rw [hy_eq, hρ_spec, ← assoc, hy'_eq]
  let A := TauCeti.StrictHenselization.algebra R Ω
  let A' := TauCeti.StrictHenselization.algebra R' Ω
  let τ : A →+* A' := TauCeti.StrictHenselization.map ρ.hom (RingHom.id Ω) hρ_alg
  have : IsLocalHom τ := TauCeti.StrictHenselization.isLocalHom_map ρ.hom (RingHom.id Ω) hρ_alg
  let ysh : Spec (.of A) ⟶ Y := Spec.map (crH (algebraMap R A)) ≫ ι
  let ysh' : Spec (.of A') ⟶ Y' := Spec.map (crH (algebraMap R' A')) ≫ ι'
  have hτ_sq : Spec.map (crH τ) ≫ ysh = ysh' ≫ π := by
    dsimp only [ysh, ysh']; rw [← assoc, ← Spec.map_comp,
      show crH (algebraMap R A) ≫ crH τ = ρ ≫ crH (algebraMap R' A') from
        CommRingCat.hom_ext (TauCeti.StrictHenselization.map_comp_algebraMap _ _ _),
      Spec.map_comp, assoc, hρ_spec, ← assoc]
  have _ := isIso_finiteBaseChange_qStar hpb F τ ysh ysh' hτ_sq
  have hsq := finiteBaseChange_stalk_square hpb F ι ι' ρ hρ_spec hρ_alg
  rw [← hy'_eq]
  have : IsIso ((ptEt (Spec.map (crH (algebraMap R' Ω)) ≫ ι')).sheafFiber.map
      (smallEtaleBaseChangeHom hpb.w F) ≫
      (finitePushforwardStalkIsoStrictLocal (Ω := Ω) f' ι' ((eB π').obj F)).hom) :=
    hsq.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_right _
    (finitePushforwardStalkIsoStrictLocal (Ω := Ω) f' ι' ((eB π').obj F)).hom

/-- **SGA 4 VIII §5.6 (Finite Base Change Isomorphism)**: for any Cartesian square
`IsPullback π' f' f π` with `[IsFinite f]` and any abelian small-étale sheaf `F` on `X`,
`π^* (f_* F) ≅ f'_* (π'^* F)`. -/
@[expose] def finiteBaseChangeIso {X Y X' Y' : Scheme.{u}}
    {π' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {π : Y' ⟶ Y} (hpb : IsPullback π' f' f π)
    [IsFinite f] (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (π.smallEtalePullback AddCommGrpCat.{u}).obj
      ((f.smallEtalePushforward AddCommGrpCat.{u}).obj F) ≅
    (f'.smallEtalePushforward AddCommGrpCat.{u}).obj
      ((π'.smallEtalePullback AddCommGrpCat.{u}).obj F) :=
  @asIso _ _ _ _ (smallEtaleBaseChangeHom hpb.w F)
    (isIso_smallEtaleBaseChangeHom_of_isFinite hpb F)

/-- The forward map of `finiteBaseChangeIso` is `smallEtaleBaseChangeHom`. -/
@[simp] theorem finiteBaseChangeIso_hom {X Y X' Y' : Scheme.{u}}
    {π' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {π : Y' ⟶ Y} (hpb : IsPullback π' f' f π)
    [IsFinite f] (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (finiteBaseChangeIso hpb F).hom = smallEtaleBaseChangeHom hpb.w F := rfl

/-- **Finite Base Change on Cohomology**: for any Cartesian square `IsPullback π' f' f π` with
`[IsFinite f]` and any abelian small-étale sheaf `F` on `X`,
`H^q_ét(Y', π^* (f_* F)) ≃+ H^q_ét(X', π'^* F)` in every degree `q : ℕ`. -/
@[expose] def finiteBaseChangeCohomologyAddEquiv {X Y X' Y' : Scheme.{u}}
    {π' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {π : Y' ⟶ Y} (hpb : IsPullback π' f' f π)
    [IsFinite f] (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    (((π.smallEtalePullback AddCommGrpCat.{u}).obj
      ((f.smallEtalePushforward AddCommGrpCat.{u}).obj F)).H q) ≃+
    (((π'.smallEtalePullback AddCommGrpCat.{u}).obj F).H q) :=
  have : IsFinite f' := MorphismProperty.of_isPullback hpb inferInstance
  (((Sheaf.functorH Y'.smallEtaleTopology q).mapIso
      (finiteBaseChangeIso hpb F)).addCommGroupIsoToAddEquiv).trans
    (finitePushforwardCohomologyAddEquiv f' ((π'.smallEtalePullback AddCommGrpCat.{u}).obj F) q)

end FiniteBaseChangeTheorem

end PaperLib.AlgebraicGeometry.Cohomology.Etale
