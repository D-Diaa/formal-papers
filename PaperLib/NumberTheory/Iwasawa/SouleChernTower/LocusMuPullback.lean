/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivProjAction

/-!
# Equivariant `μ_n` Restriction-Pullback Commutation on the Small Étale Site

Following M. Artin, A. Grothendieck, and J.-L. Verdier (*SGA 4*, Lecture Notes in Math. **270**,
**305**, Springer, 1972–1973), A. Grothendieck (*Bull. Soc. Math. France* **86** (1958), 137–154),
and J. S. Milne (*Étale Cohomology*, Princeton Math. Ser. **33**, 1980), this module proves the
two functoriality identities on equivariant `μ_n`-cohomology `Sheaf.H (muEquivEtaleSheaf H X ρ n) q`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Restriction-Pullback Commutation (`equivMuRestrict_equivMuPullback`)**:
   group restriction `equivMuRestrict` along `φ : H₁ →* H₂` commutes with equivariant scheme
   pullback `equivMuPullback` along an `H₂`-equivariant morphism `f : X ⟶ Y`.
2. **Section Cancellation (`equivMuRestrict_comp_id`)**:
   restricting along `φ₁ : H₁ →* H₂` followed by a right inverse `φ₂ : H₂ →* H₁`
   (`φ₁.comp φ₂ = id`) recovers the canonical action-cast identification.

(`\label{sec:sct-lmp-main}`).
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivProjAction
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleTopos

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.LocusMuPullback

/-! ### 1. Polymorphic `Sheaf.H` Pullback Commutation and Action-Cast Helpers -/

section EquivMuFunctoriality

private lemma sheafH_pullback_square_comm {C₁ C₂ C₃ C₄ : Type*}
    [Category.{0} C₁] [Category.{0} C₂] [Category.{0} C₃] [Category.{0} C₄]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    {J₃ : GrothendieckTopology C₃} {J₄ : GrothendieckTopology C₄}
    [HasSheafify J₁ AddCommGrpCat.{0}] [HasSheafify J₂ AddCommGrpCat.{0}]
    [HasSheafify J₃ AddCommGrpCat.{0}] [HasSheafify J₄ AddCommGrpCat.{0}]
    [HasExt.{0} (Sheaf J₁ AddCommGrpCat.{0})] [HasExt.{0} (Sheaf J₂ AddCommGrpCat.{0})]
    [HasExt.{0} (Sheaf J₃ AddCommGrpCat.{0})] [HasExt.{0} (Sheaf J₄ AddCommGrpCat.{0})]
    (pb₂ : Sheaf J₄ AddCommGrpCat.{0} ⥤ Sheaf J₂ AddCommGrpCat.{0})
    (RX : Sheaf J₂ AddCommGrpCat.{0} ⥤ Sheaf J₁ AddCommGrpCat.{0})
    (RY : Sheaf J₄ AddCommGrpCat.{0} ⥤ Sheaf J₃ AddCommGrpCat.{0})
    (pb₁ : Sheaf J₃ AddCommGrpCat.{0} ⥤ Sheaf J₁ AddCommGrpCat.{0})
    [pb₂.Additive] [PreservesFiniteLimits pb₂] [PreservesFiniteColimits pb₂]
    [RX.Additive] [PreservesFiniteLimits RX] [PreservesFiniteColimits RX]
    [RY.Additive] [PreservesFiniteLimits RY] [PreservesFiniteColimits RY]
    [pb₁.Additive] [PreservesFiniteLimits pb₁] [PreservesFiniteColimits pb₁]
    (σ : RY ⋙ pb₁ ⟶ pb₂ ⋙ RX)
    (c₂ : (constantSheaf J₂ AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶
      pb₂.obj ((constantSheaf J₄ AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ))))
    (cX : (constantSheaf J₁ AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶
      RX.obj ((constantSheaf J₂ AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ))))
    (cY : (constantSheaf J₃ AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶
      RY.obj ((constantSheaf J₄ AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ))))
    (c₁ : (constantSheaf J₁ AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶
      pb₁.obj ((constantSheaf J₃ AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ))))
    {F : Sheaf J₄ AddCommGrpCat.{0}} {G : Sheaf J₂ AddCommGrpCat.{0}}
    {K : Sheaf J₃ AddCommGrpCat.{0}} {H : Sheaf J₁ AddCommGrpCat.{0}}
    (m₂ : pb₂.obj F ⟶ G) (mX : RX.obj G ⟶ H) (mY : RY.obj F ⟶ K) (m₁ : pb₁.obj K ⟶ H)
    (hσUnit : c₁ ≫ pb₁.map cY ≫ σ.app _ = cX ≫ RX.map c₂)
    (hMu : σ.app F ≫ RX.map m₂ ≫ mX = pb₁.map mY ≫ m₁)
    (q : ℕ) (α : Sheaf.H F q) :
    Sheaf.H.map mX q (Sheaf.H.pullback RX cX G q
        (Sheaf.H.map m₂ q (Sheaf.H.pullback pb₂ c₂ F q α))) =
      Sheaf.H.map m₁ q (Sheaf.H.pullback pb₁ c₁ K q
        (Sheaf.H.map mY q (Sheaf.H.pullback RY cY F q α))) := by
  rw [Sheaf.H.pullback_naturality, Sheaf.H.pullback_naturality,
    ← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply,
    ← Sheaf.H.pullback_comp_apply, ← Sheaf.H.pullback_comp_apply]
  simp only [Sheaf.H.pullback_apply, Sheaf.H.map_apply]
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, ← hMu]
  rw [← Ext.mk₀_comp_mk₀ (σ.app F), ← Ext.comp_assoc_of_third_deg_zero]
  change ((Ext.mk₀ (cX ≫ RX.map c₂)).comp (α.mapExactFunctor (pb₂ ⋙ RX)) (zero_add q)).comp
      (Ext.mk₀ (RX.map m₂ ≫ mX)) (add_zero q) =
    (Ext.mk₀ (c₁ ≫ pb₁.map cY)).comp
      ((α.mapExactFunctor (RY ⋙ pb₁)).comp
        ((Ext.mk₀ (σ.app F)).comp (Ext.mk₀ (RX.map m₂ ≫ mX)) (zero_add 0)) (add_zero q))
      (zero_add q)
  rw [← Ext.comp_assoc_of_third_deg_zero (α.mapExactFunctor (RY ⋙ pb₁)),
    Ext.mapExactFunctor_comp_mk₀_natTransApp α σ, Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (σ.app _)),
    ← Ext.comp_assoc (Ext.mk₀ (c₁ ≫ pb₁.map cY)) (Ext.mk₀ (σ.app _)) _ (zero_add 0) (zero_add q)
      (zero_add q), Ext.mk₀_comp_mk₀, Category.assoc, hσUnit]

private lemma sheafH_pullback_iso_id {C : Type*} [Category.{0} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{0}] [HasExt.{0} (Sheaf J AddCommGrpCat.{0})]
    (R : Sheaf J AddCommGrpCat.{0} ⥤ Sheaf J AddCommGrpCat.{0})
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (hF : R ≅ 𝟭 _)
    (c : (constantSheaf J AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶
      R.obj ((constantSheaf J AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ))))
    {F : Sheaf J AddCommGrpCat.{0}} (m : R.obj F ⟶ F)
    (hMu : hF.inv.app F ≫ m = 𝟙 F) (hC : c ≫ hF.hom.app _ = 𝟙 _) (q : ℕ) (α : Sheaf.H F q) :
    Sheaf.H.map m q (Sheaf.H.pullback R c F q α) = α := by
  simp only [Sheaf.H.pullback_apply, Sheaf.H.map_apply]
  have hId := Ext.mapExactFunctor_comp_mk₀_natTransApp α hF.hom
  rw [Ext.comp_assoc_of_third_deg_zero]
  have hL : (α.mapExactFunctor R).comp (Ext.mk₀ m) (add_zero q) =
      (Ext.mk₀ (hF.hom.app _)).comp (α.mapExactFunctor (𝟭 _)) (zero_add q) := by
    have hInv := congrArg (fun f ↦ (Ext.mk₀ (hF.hom.app _)).comp
        ((α.mapExactFunctor (𝟭 _)).comp (Ext.mk₀ f) (add_zero q)) (zero_add q)) hMu
    dsimp only [Functor.id_obj] at hInv
    rw [Ext.comp_mk₀_id] at hInv
    rw [← hInv, ← Ext.comp_assoc_of_third_deg_zero, ← hId,
      Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, ← Category.assoc,
      Iso.hom_inv_id_app, Category.id_comp]
  rw [hL, ← Ext.comp_assoc (Ext.mk₀ c) (Ext.mk₀ (hF.hom.app _)) _ (zero_add 0) (zero_add q)
      (zero_add q), Ext.mk₀_comp_mk₀, hC, Ext.mk₀_id_comp]
  exact Ext.id_mapExactFunctor α

private lemma sheafH_pullback_comp3_id {C₁ C₂ C₃ : Type*}
    [Category.{0} C₁] [Category.{0} C₂] [Category.{0} C₃]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂} {J₃ : GrothendieckTopology C₃}
    [HasSheafify J₁ AddCommGrpCat.{0}] [HasSheafify J₂ AddCommGrpCat.{0}]
    [HasSheafify J₃ AddCommGrpCat.{0}]
    [HasExt.{0} (Sheaf J₁ AddCommGrpCat.{0})] [HasExt.{0} (Sheaf J₂ AddCommGrpCat.{0})]
    [HasExt.{0} (Sheaf J₃ AddCommGrpCat.{0})]
    (R₁ : Sheaf J₃ AddCommGrpCat.{0} ⥤ Sheaf J₁ AddCommGrpCat.{0})
    (R₂ : Sheaf J₁ AddCommGrpCat.{0} ⥤ Sheaf J₂ AddCommGrpCat.{0})
    (R₃ : Sheaf J₂ AddCommGrpCat.{0} ⥤ Sheaf J₃ AddCommGrpCat.{0})
    [R₁.Additive] [PreservesFiniteLimits R₁] [PreservesFiniteColimits R₁]
    [R₂.Additive] [PreservesFiniteLimits R₂] [PreservesFiniteColimits R₂]
    [R₃.Additive] [PreservesFiniteLimits R₃] [PreservesFiniteColimits R₃]
    (hF : (R₁ ⋙ R₂) ⋙ R₃ ≅ 𝟭 _)
    (c₁ : (constantSheaf J₁ AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶
      R₁.obj ((constantSheaf J₃ AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ))))
    (c₂ : (constantSheaf J₂ AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶
      R₂.obj ((constantSheaf J₁ AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ))))
    (c₃ : (constantSheaf J₃ AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶
      R₃.obj ((constantSheaf J₂ AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ))))
    {F : Sheaf J₃ AddCommGrpCat.{0}} {G : Sheaf J₁ AddCommGrpCat.{0}}
    {K : Sheaf J₂ AddCommGrpCat.{0}}
    (m₁ : R₁.obj F ⟶ G) (m₂ : R₂.obj G ⟶ K) (m₃ : R₃.obj K ⟶ F)
    (hMu : hF.inv.app F ≫ R₃.map (R₂.map m₁ ≫ m₂) ≫ m₃ = 𝟙 F)
    (hC : (c₃ ≫ R₃.map (c₂ ≫ R₂.map c₁)) ≫ hF.hom.app _ = 𝟙 _)
    (q : ℕ) (α : Sheaf.H F q) :
    Sheaf.H.map m₃ q (Sheaf.H.pullback R₃ c₃ K q
        (Sheaf.H.map m₂ q (Sheaf.H.pullback R₂ c₂ G q
          (Sheaf.H.map m₁ q (Sheaf.H.pullback R₁ c₁ F q α))))) =
      α := by
  rw [Sheaf.H.pullback_naturality R₂, ← Sheaf.H.map_comp_apply, ← Sheaf.H.pullback_comp_apply,
    Sheaf.H.pullback_naturality R₃, ← Sheaf.H.map_comp_apply]
  change Sheaf.H.map (R₃.map (R₂.map m₁ ≫ m₂) ≫ m₃) q
      (Sheaf.H.pullback R₃ c₃ ((R₁ ⋙ R₂).obj F) q
        (Sheaf.H.pullback (R₁ ⋙ R₂) (c₂ ≫ R₂.map c₁) F q α)) = α
  rw [← Sheaf.H.pullback_comp_apply]
  exact sheafH_pullback_iso_id ((R₁ ⋙ R₂) ⋙ R₃) hF (c₃ ≫ R₃.map (c₂ ≫ R₂.map c₁))
    (R₃.map (R₂.map m₁ ≫ m₂) ≫ m₃) hMu hC q α

private lemma toSheafify_comp_equivConstRestrict {H₁ H₂ : Type} [Group H₁] [Group H₂]
    {X : Scheme.{0}} (ρ : H₂ →* Aut X) (φ : H₁ →* H₂) (U : (EquivEtaleSite H₁ X (ρ.comp φ))ᵒᵖ)
    (k : ULift.{0} ℤ) :
    (equivConstRestrict ρ φ (AddCommGrpCat.of (ULift.{0} ℤ))).hom.app U
        ((toSheafify (equivEtaleTopology H₁ X (ρ.comp φ))
          ((Functor.const _).obj (AddCommGrpCat.of (ULift.{0} ℤ)))).app U k) =
      (toSheafify (equivEtaleTopology H₂ X ρ)
        ((Functor.const _).obj (AddCommGrpCat.of (ULift.{0} ℤ)))).app
        (op ((restrictActionFunctor ρ φ).obj U.unop)) k := by
  have heq : ((sheafificationAdjunction (equivEtaleTopology H₁ X (ρ.comp φ))
        AddCommGrpCat.{0}).homEquiv _ _)
        (equivConstRestrict ρ φ (AddCommGrpCat.of (ULift.{0} ℤ))) =
      Functor.whiskerLeft (restrictActionFunctor ρ φ).op
        (toSheafify (equivEtaleTopology H₂ X ρ)
          ((Functor.const _).obj (AddCommGrpCat.of (ULift.{0} ℤ)))) :=
    Equiv.apply_symm_apply _ _
  rw [Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app] at heq
  exact ConcreteCategory.congr_hom (NatTrans.congr_app heq U) k

/-- **Restriction-Pullback Commutation for Equivariant `μ_n` Cohomology**
(`\label{thm:sct-lmp-comm}`): group restriction along `φ : H₁ →* H₂` commutes with equivariant
scheme pullback along any `H₂`-equivariant morphism `f : X ⟶ Y`. -/
theorem equivMuRestrict_equivMuPullback {H₁ H₂ : Type} [Group H₁] [Group H₂]
    {X Y : Scheme.{0}} {ρX : H₂ →* Aut X} {ρY : H₂ →* Aut Y}
    (φ : H₁ →* H₂) (f : X ⟶ Y)
    (hρ : ∀ h : H₂, (ρX h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom)
    (hρ₁ : ∀ h : H₁, ((ρX.comp φ) h).asIso.hom ≫ f = f ≫ ((ρY.comp φ) h).asIso.hom)
    (n q : ℕ) (α : Sheaf.H (muEquivEtaleSheaf H₂ Y ρY n) q) :
    equivMuRestrict ρX φ n q (equivMuPullback f hρ n q α) =
      equivMuPullback f hρ₁ n q (equivMuRestrict ρY φ n q α) := by
  let JY₂ := equivEtaleTopology H₂ Y ρY; let JX₂ := equivEtaleTopology H₂ X ρX
  let JY₁ := equivEtaleTopology H₁ Y (ρY.comp φ); let JX₁ := equivEtaleTopology H₁ X (ρX.comp φ)
  let pb₂ := (equivBaseChangeFunctor f hρ).sheafPullback AddCommGrpCat.{0} JY₂ JX₂
  let pb₁ := (equivBaseChangeFunctor f hρ₁).sheafPullback AddCommGrpCat.{0} JY₁ JX₁
  let adj₂ := (equivBaseChangeFunctor f hρ).sheafAdjunctionContinuous AddCommGrpCat.{0} JY₂ JX₂
  let adj₁ := (equivBaseChangeFunctor f hρ₁).sheafAdjunctionContinuous AddCommGrpCat.{0} JY₁ JX₁
  let RY := equivSheafRestrict ρY φ AddCommGrpCat.{0}
  let RX := equivSheafRestrict ρX φ AddCommGrpCat.{0}
  let c₂ := ((equivBaseChangeFunctor f hρ).sheafPullbackConstantSheafIso AddCommGrpCat.{0} JY₂ JX₂
    (AddCommGrpCat.of (ULift.{0} ℤ))).inv
  let c₁ := ((equivBaseChangeFunctor f hρ₁).sheafPullbackConstantSheafIso AddCommGrpCat.{0} JY₁ JX₁
    (AddCommGrpCat.of (ULift.{0} ℤ))).inv
  let cY := equivConstRestrict ρY φ (AddCommGrpCat.of (ULift.{0} ℤ))
  let cX := equivConstRestrict ρX φ (AddCommGrpCat.of (ULift.{0} ℤ))
  let ePush : (equivBaseChangeFunctor f hρ).sheafPushforwardContinuous AddCommGrpCat.{0} JY₂ JX₂ ⋙
        RY ≅
      RX ⋙ (equivBaseChangeFunctor f hρ₁).sheafPushforwardContinuous AddCommGrpCat.{0} JY₁ JX₁ :=
    NatIso.ofComponents (fun G ↦ ObjectProperty.isoMk _ (NatIso.ofComponents
      (fun _ ↦ Iso.refl _) fun {U V} ψ ↦ (Category.comp_id _).trans (Category.id_comp _).symm))
      fun {G₁ G₂} g ↦ by ext U x; rfl
  let σ : RY ⋙ pb₁ ⟶ pb₂ ⋙ RX :=
    { app := fun G ↦ (adj₁.homEquiv (RY.obj G) (RX.obj (pb₂.obj G))).symm
        (RY.map (adj₂.unit.app G) ≫ ePush.hom.app (pb₂.obj G))
      naturality := fun {G₁ G₂} g ↦ by
        apply (adj₁.homEquiv _ _).injective; dsimp only [Functor.comp_obj, Functor.comp_map]
        have hEP := ePush.hom.naturality (pb₂.map g); dsimp only [Functor.comp_map] at hEP
        have hU := adj₂.unit.naturality g
        dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hU
        rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.assoc, ← hEP,
          ← Category.assoc, ← RY.map_comp, hU, RY.map_comp, Category.assoc] }
  have hσUnit : c₁ ≫ pb₁.map cY ≫ σ.app ((constantSheaf JY₂ AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of (ULift.{0} ℤ))) = cX ≫ RX.map c₂ := by
    let eC₂ := (equivBaseChangeFunctor f hρ).sheafPullbackConstantSheafIso AddCommGrpCat.{0}
      JY₂ JX₂ (AddCommGrpCat.of (ULift.{0} ℤ))
    let eC₁ := (equivBaseChangeFunctor f hρ₁).sheafPullbackConstantSheafIso AddCommGrpCat.{0}
      JY₁ JX₁ (AddCommGrpCat.of (ULift.{0} ℤ))
    apply (cancel_epi eC₁.hom).mp
    rw [← Category.assoc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    apply (cancel_mono (RX.map eC₂.hom)).mp
    rw [Category.assoc eC₁.hom, Category.assoc cX, ← RX.map_comp, Iso.inv_hom_id, RX.map_id,
      Category.comp_id, Category.assoc]
    apply (adj₁.homEquiv _ _).injective
    have hEP := ePush.hom.naturality eC₂.hom; dsimp only [Functor.comp_map] at hEP
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
      Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Category.assoc, ← hEP,
      ← Category.assoc (RY.map _), ← RY.map_comp]
    have hEq2 : adj₂.unit.app ((constantSheaf JY₂ AddCommGrpCat.{0}).obj
          (AddCommGrpCat.of (ULift.{0} ℤ))) ≫
        ((equivBaseChangeFunctor f hρ).sheafPushforwardContinuous AddCommGrpCat.{0} JY₂ JX₂).map
          eC₂.hom = adj₂.homEquiv _ _ eC₂.hom :=
      (Adjunction.homEquiv_unit adj₂ _ _ eC₂.hom).symm
    have hEq1 : adj₁.homEquiv _ _ eC₁.hom ≫
        ((equivBaseChangeFunctor f hρ₁).sheafPushforwardContinuous AddCommGrpCat.{0} JY₁ JX₁).map
          cX = adj₁.homEquiv _ _ (eC₁.hom ≫ cX) :=
      (Adjunction.homEquiv_naturality_right adj₁ eC₁.hom cX).symm
    rw [hEq2, hEq1]
    apply ((sheafificationAdjunction JY₁ AddCommGrpCat.{0}).homEquiv _ _).injective; ext U k
    have hL : ((sheafificationAdjunction JY₁ AddCommGrpCat.{0}).homEquiv _ _
          (cY ≫ RY.map (adj₂.homEquiv _ _ eC₂.hom))).app U k =
        (toSheafify JX₂ ((Functor.const _).obj (AddCommGrpCat.of (ULift.{0} ℤ)))).app
          (op ((restrictActionFunctor ρX φ).obj
            ((equivBaseChangeFunctor f hρ₁).obj U.unop))) k := by
      have h1 := (equivBaseChangeFunctor f hρ).homEquiv_sheafPullbackConstantSheafHom_comp
        AddCommGrpCat.{0} JY₂ JX₂ (AddCommGrpCat.of (ULift.{0} ℤ)) (𝟙 _)
      rw [Category.comp_id, ← (equivBaseChangeFunctor f hρ).sheafPullbackConstantSheafIso_hom,
        Adjunction.homEquiv_id, sheafificationAdjunction_unit_app] at h1
      change (RY.map (adj₂.homEquiv _ _ eC₂.hom)).hom.app U
          (cY.hom.app U ((toSheafify JY₁
            ((Functor.const _).obj (AddCommGrpCat.of (ULift.{0} ℤ)))).app U k)) = _
      dsimp only [cY]
      rw [toSheafify_comp_equivConstRestrict]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app h1 (op ((restrictActionFunctor ρY φ).obj U.unop))) k
    have hR : ((sheafificationAdjunction JY₁ AddCommGrpCat.{0}).homEquiv _ _
          (adj₁.homEquiv _ _ (eC₁.hom ≫ cX))).app U k =
        (toSheafify JX₂ ((Functor.const _).obj (AddCommGrpCat.of (ULift.{0} ℤ)))).app
          (op ((restrictActionFunctor ρX φ).obj
            ((equivBaseChangeFunctor f hρ₁).obj U.unop))) k := by
      have h2 := (equivBaseChangeFunctor f hρ₁).homEquiv_sheafPullbackConstantSheafHom_comp
        AddCommGrpCat.{0} JY₁ JX₁ (AddCommGrpCat.of (ULift.{0} ℤ)) cX
      rw [← (equivBaseChangeFunctor f hρ₁).sheafPullbackConstantSheafIso_hom] at h2
      have hcX : ((sheafificationAdjunction JX₁ AddCommGrpCat.{0}).homEquiv _ _) cX =
          Functor.whiskerLeft (restrictActionFunctor ρX φ).op
            (toSheafify JX₂ ((Functor.const _).obj (AddCommGrpCat.of (ULift.{0} ℤ)))) :=
        Equiv.apply_symm_apply _ _
      rw [hcX] at h2
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h2 U) k
    change (ePush.hom.app _).hom.app U
        (((sheafificationAdjunction JY₁ AddCommGrpCat.{0}).homEquiv _ _
          (cY ≫ RY.map (adj₂.homEquiv _ _ eC₂.hom))).app U k) =
      ((sheafificationAdjunction JY₁ AddCommGrpCat.{0}).homEquiv _ _
        (adj₁.homEquiv _ _ (eC₁.hom ≫ cX))).app U k
    exact hL.trans hR.symm
  have hMu : σ.app (muEquivEtaleSheaf H₂ Y ρY n) ≫ RX.map (equivMuPullbackHom f hρ n) ≫
        (equivMuRestrictIso ρX φ n).hom =
      pb₁.map (equivMuRestrictIso ρY φ n).hom ≫ equivMuPullbackHom f hρ₁ n := by
    apply (adj₁.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
    dsimp only [σ, Functor.comp_obj]
    have hEP := ePush.hom.naturality (equivMuPullbackHom f hρ n)
    dsimp only [Functor.comp_map] at hEP
    have h2 : adj₂.unit.app (muEquivEtaleSheaf H₂ Y ρY n) ≫
        ((equivBaseChangeFunctor f hρ).sheafPushforwardContinuous AddCommGrpCat.{0} JY₂ JX₂).map
          (equivMuPullbackHom f hρ n) = equivMuPushforward f hρ n :=
      (adj₂.homEquiv (muEquivEtaleSheaf H₂ Y ρY n) (muEquivEtaleSheaf H₂ X ρX n)).apply_symm_apply _
    have h1 : (adj₁.homEquiv (muEquivEtaleSheaf H₁ Y (ρY.comp φ) n)
          (muEquivEtaleSheaf H₁ X (ρX.comp φ) n)) (equivMuPullbackHom f hρ₁ n) =
        equivMuPushforward f hρ₁ n :=
      (adj₁.homEquiv _ _).apply_symm_apply _
    rw [Equiv.apply_symm_apply, Functor.map_comp, Category.assoc,
      ← Category.assoc (ePush.hom.app _), ← hEP, Category.assoc, ← Category.assoc (RY.map _),
      ← RY.map_comp, h2, h1]
    ext U ζ; rfl
  exact sheafH_pullback_square_comm pb₂ RX RY pb₁ σ c₂ cX cY c₁
    (equivMuPullbackHom f hρ n) (equivMuRestrictIso ρX φ n).hom
    (equivMuRestrictIso ρY φ n).hom (equivMuPullbackHom f hρ₁ n) hσUnit hMu q α

private def equivSiteCast {H : Type} [Group H] {X : Scheme.{0}}
    {ρ₁ ρ₂ : H →* Aut X} (h : ρ₁ = ρ₂) :
    EquivEtaleSite H X ρ₂ ⥤ EquivEtaleSite H X ρ₁ where
  obj U := ⟨U.toEtale⟩
  map f := ⟨f.groupElem, f.left, by rw [h]; exact f.w⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma equivSiteCast_isContinuous {H : Type} [Group H] {X : Scheme.{0}}
    {ρ₁ ρ₂ : H →* Aut X} (h : ρ₁ = ρ₂) :
    (equivSiteCast h).IsContinuous (equivEtaleTopology H X ρ₂) (equivEtaleTopology H X ρ₁) := by
  subst h
  have hId : equivSiteCast (rfl : ρ₁ = ρ₁) = 𝟭 _ := rfl
  rw [hId]; infer_instance

private def equivSheafCast {H : Type} [Group H] {X : Scheme.{0}}
    {ρ₁ ρ₂ : H →* Aut X} (h : ρ₁ = ρ₂) :
    Sheaf (equivEtaleTopology H X ρ₁) AddCommGrpCat.{0} ⥤
      Sheaf (equivEtaleTopology H X ρ₂) AddCommGrpCat.{0} :=
  have := equivSiteCast_isContinuous h
  (equivSiteCast h).sheafPushforwardContinuous AddCommGrpCat.{0}
    (equivEtaleTopology H X ρ₂) (equivEtaleTopology H X ρ₁)

private def equivSheafCast_iso_id {H : Type} [Group H] {X : Scheme.{0}} (ρ : H →* Aut X) :
    equivSheafCast (rfl : ρ = ρ) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun G ↦ ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun _ ↦ Iso.refl _) fun {U V} ψ ↦ (Category.comp_id _).trans (Category.id_comp _).symm))
    fun {G₁ G₂} g ↦ by ext U x; rfl

private lemma equivSheafCast_additive {H : Type} [Group H] {X : Scheme.{0}}
    {ρ₁ ρ₂ : H →* Aut X} (h : ρ₁ = ρ₂) : (equivSheafCast h).Additive := by
  subst h; exact Functor.additive_of_iso (equivSheafCast_iso_id ρ₁).symm

private lemma equivSheafCast_preservesFiniteLimits {H : Type} [Group H] {X : Scheme.{0}}
    {ρ₁ ρ₂ : H →* Aut X} (h : ρ₁ = ρ₂) : PreservesFiniteLimits (equivSheafCast h) := by
  subst h; exact preservesFiniteLimits_of_natIso (equivSheafCast_iso_id ρ₁).symm

private lemma equivSheafCast_preservesFiniteColimits {H : Type} [Group H] {X : Scheme.{0}}
    {ρ₁ ρ₂ : H →* Aut X} (h : ρ₁ = ρ₂) : PreservesFiniteColimits (equivSheafCast h) := by
  subst h; exact preservesFiniteColimits_of_natIso (equivSheafCast_iso_id ρ₁).symm

private def equivSheafCast_const {H : Type} [Group H] {X : Scheme.{0}}
    {ρ₁ ρ₂ : H →* Aut X} (h : ρ₁ = ρ₂) :
    (constantSheaf (equivEtaleTopology H X ρ₂) AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶
      (equivSheafCast h).obj ((constantSheaf (equivEtaleTopology H X ρ₁) AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of (ULift.{0} ℤ))) :=
  ((sheafificationAdjunction (equivEtaleTopology H X ρ₂) AddCommGrpCat.{0}).homEquiv _ _).symm
    (Functor.whiskerLeft (equivSiteCast h).op
      (toSheafify (equivEtaleTopology H X ρ₁)
        ((Functor.const _).obj (AddCommGrpCat.of (ULift.{0} ℤ)))))

private def equivSheafCast_muHom {H : Type} [Group H] {X : Scheme.{0}}
    {ρ₁ ρ₂ : H →* Aut X} (h : ρ₁ = ρ₂) (n : ℕ) :
    (equivSheafCast h).obj (muEquivEtaleSheaf H X ρ₁ n) ⟶ muEquivEtaleSheaf H X ρ₂ n :=
  ObjectProperty.homMk
    { app := fun _ ↦ 𝟙 _
      naturality := fun _ _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm }

private lemma toSheafify_comp_equivSheafCast_const {H : Type} [Group H] {X : Scheme.{0}}
    {ρ₁ ρ₂ : H →* Aut X} (h : ρ₁ = ρ₂) (U : (EquivEtaleSite H X ρ₂)ᵒᵖ) (k : ULift.{0} ℤ) :
    (equivSheafCast_const h).hom.app U
        ((toSheafify (equivEtaleTopology H X ρ₂)
          ((Functor.const _).obj (AddCommGrpCat.of (ULift.{0} ℤ)))).app U k) =
      (toSheafify (equivEtaleTopology H X ρ₁)
        ((Functor.const _).obj (AddCommGrpCat.of (ULift.{0} ℤ)))).app
        (op ((equivSiteCast h).obj U.unop)) k := by
  have heq : ((sheafificationAdjunction (equivEtaleTopology H X ρ₂) AddCommGrpCat.{0}).homEquiv
        _ _) (equivSheafCast_const h) =
      Functor.whiskerLeft (equivSiteCast h).op
        (toSheafify (equivEtaleTopology H X ρ₁)
          ((Functor.const _).obj (AddCommGrpCat.of (ULift.{0} ℤ)))) :=
    Equiv.apply_symm_apply _ _
  rw [Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app] at heq
  exact ConcreteCategory.congr_hom (NatTrans.congr_app heq U) k

private lemma eq_cast_symm_of_cast_eq {α : Type*} {P : α → Type*} {a b : α} (h : a = b)
    {x : P a} {y : P b} (hx : cast (congrArg P h) x = y) :
    x = cast (congrArg P h.symm) y := by
  subst h; exact hx

private lemma equivSheafCast_H {H : Type} [Group H] {X : Scheme.{0}}
    {ρ₁ ρ₂ : H →* Aut X} (h : ρ₁ = ρ₂) (n q : ℕ)
    (α : Sheaf.H (muEquivEtaleSheaf H X ρ₁ n) q) :
    have := equivSheafCast_additive h
    have := equivSheafCast_preservesFiniteLimits h
    have := equivSheafCast_preservesFiniteColimits h
    Sheaf.H.map (equivSheafCast_muHom h n) q
        (Sheaf.H.pullback (equivSheafCast h) (equivSheafCast_const h) _ q α) =
      cast (congrArg (fun ρ' ↦ Sheaf.H (muEquivEtaleSheaf H X ρ' n) q) h) α := by
  subst h
  have := equivSheafCast_additive (rfl : ρ₁ = ρ₁)
  have := equivSheafCast_preservesFiniteLimits (rfl : ρ₁ = ρ₁)
  have := equivSheafCast_preservesFiniteColimits (rfl : ρ₁ = ρ₁)
  refine sheafH_pullback_iso_id (equivSheafCast (rfl : ρ₁ = ρ₁)) (equivSheafCast_iso_id ρ₁)
    (equivSheafCast_const (rfl : ρ₁ = ρ₁)) (equivSheafCast_muHom (rfl : ρ₁ = ρ₁) n)
    (by ext U ζ; rfl) ?_ q α
  apply ((sheafificationAdjunction _ AddCommGrpCat.{0}).homEquiv _ _).injective; ext U k
  change ((equivSheafCast_iso_id ρ₁).hom.app _).hom.app U
      ((equivSheafCast_const (rfl : ρ₁ = ρ₁)).hom.app U
        ((toSheafify _ ((Functor.const _).obj (AddCommGrpCat.of (ULift.{0} ℤ)))).app U k)) =
    (toSheafify _ ((Functor.const _).obj (AddCommGrpCat.of (ULift.{0} ℤ)))).app U k
  rw [toSheafify_comp_equivSheafCast_const]; rfl

/-- **Section Cancellation for Equivariant `μ_n` Restriction** (`\label{thm:sct-lmp-comp}`):
restricting along `φ₁ : H₁ →* H₂` and then along a right inverse `φ₂ : H₂ →* H₁`
(`φ₁.comp φ₂ = id`) recovers the canonical action-cast identification. -/
theorem equivMuRestrict_comp_id {H₁ H₂ : Type} [Group H₁] [Group H₂]
    {X : Scheme.{0}} (ρ : H₂ →* Aut X) (φ₁ : H₁ →* H₂) (φ₂ : H₂ →* H₁)
    (hcomp : φ₁.comp φ₂ = MonoidHom.id H₂) (n q : ℕ)
    (α : Sheaf.H (muEquivEtaleSheaf H₂ X ρ n) q) :
    equivMuRestrict (ρ.comp φ₁) φ₂ n q (equivMuRestrict ρ φ₁ n q α) =
      cast (congrArg (fun ρ' ↦ Sheaf.H (muEquivEtaleSheaf H₂ X ρ' n) q)
        (by rw [MonoidHom.comp_assoc, hcomp, MonoidHom.comp_id] :
          (ρ.comp φ₁).comp φ₂ = ρ).symm) α := by
  have hρ : (ρ.comp φ₁).comp φ₂ = ρ := by rw [MonoidHom.comp_assoc, hcomp, MonoidHom.comp_id]
  have := equivSheafCast_additive hρ
  have := equivSheafCast_preservesFiniteLimits hρ
  have := equivSheafCast_preservesFiniteColimits hρ
  let R₁ := equivSheafRestrict ρ φ₁ AddCommGrpCat.{0}
  let R₂ := equivSheafRestrict (ρ.comp φ₁) φ₂ AddCommGrpCat.{0}
  let R₃ := equivSheafCast hρ
  let hF : (R₁ ⋙ R₂) ⋙ R₃ ≅ 𝟭 _ :=
    NatIso.ofComponents (fun G ↦ ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ ↦ Iso.refl _)
      fun {U V} ψ ↦ by
        change G.obj.map _ ≫ 𝟙 _ = 𝟙 _ ≫ G.obj.map _
        rw [Category.comp_id, Category.id_comp]
        exact congrArg G.obj.map (Quiver.Hom.unop_inj (EquivEtaleHom.hom_ext H₂ X ρ
          (DFunLike.congr_fun hcomp ψ.unop.groupElem) rfl))))
      fun {G₁ G₂} g ↦ by ext U x; rfl
  let c₁ := equivConstRestrict ρ φ₁ (AddCommGrpCat.of (ULift.{0} ℤ))
  let c₂ := equivConstRestrict (ρ.comp φ₁) φ₂ (AddCommGrpCat.of (ULift.{0} ℤ))
  let c₃ := equivSheafCast_const hρ
  let m₁ := (equivMuRestrictIso ρ φ₁ n).hom
  let m₂ := (equivMuRestrictIso (ρ.comp φ₁) φ₂ n).hom
  let m₃ := equivSheafCast_muHom hρ n
  have hMu : hF.inv.app (muEquivEtaleSheaf H₂ X ρ n) ≫ R₃.map (R₂.map m₁ ≫ m₂) ≫ m₃ = 𝟙 _ := by
    ext U ζ; rfl
  have hC : (c₃ ≫ R₃.map (c₂ ≫ R₂.map c₁)) ≫ hF.hom.app _ = 𝟙 _ := by
    apply ((sheafificationAdjunction _ AddCommGrpCat.{0}).homEquiv _ _).injective; ext U k
    change (hF.hom.app _).hom.app U ((R₃.map (c₂ ≫ R₂.map c₁)).hom.app U (c₃.hom.app U
        ((toSheafify _ ((Functor.const _).obj (AddCommGrpCat.of (ULift.{0} ℤ)))).app U k))) =
      (toSheafify _ ((Functor.const _).obj (AddCommGrpCat.of (ULift.{0} ℤ)))).app U k
    dsimp only [c₃]
    rw [toSheafify_comp_equivSheafCast_const]
    change (hF.hom.app _).hom.app U (c₁.hom.app _ (c₂.hom.app _ _)) = _
    dsimp only [c₁, c₂, Functor.op_obj]
    rw [toSheafify_comp_equivConstRestrict, toSheafify_comp_equivConstRestrict]; rfl
  have hId := sheafH_pullback_comp3_id R₁ R₂ R₃ hF c₁ c₂ c₃ m₁ m₂ m₃ hMu hC q α
  exact eq_cast_symm_of_cast_eq (P := fun ρ' ↦ Sheaf.H (muEquivEtaleSheaf H₂ X ρ' n) q) hρ
    ((equivSheafCast_H hρ n q _).symm.trans hId)

end EquivMuFunctoriality

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.LocusMuPullback
