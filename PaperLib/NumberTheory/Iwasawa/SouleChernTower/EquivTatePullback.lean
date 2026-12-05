/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Point.Comap
public import Mathlib.CategoryTheory.Sites.Point.Monoidal
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivProjAction
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivTateRing

import Mathlib.RingTheory.AdjoinRoot
import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.Basic

/-!
# Strong Monoidality and Tate-Twist Pullback Isomorphisms on Equivariant Étale Sites

Following A. Grothendieck (SGA 4, Exposés IV & VIII, LNM **269**–**270**, 1972) and J. S. Milne
(*Étale Cohomology*, Princeton Math. Ser. **33**, 1980, Ch. II–III), this module establishes
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **Strong Monoidality of Equivariant Pullback (`isIso_δ_equivBaseChange_sheafPullback_mod`)**:
   for any $H$-equivariant scheme morphism $f : X \to Y$, the oplax tensorator
   $\delta_{f^*} : f^*(F_1 \otimes F_2) \xrightarrow{\sim} f^* F_1 \otimes f^* F_2$ on
   `EquivModSheaf` is an isomorphism.
2. **Roots-of-Unity and Tate-Twist Pullback Isomorphisms (`isIso_muModEquivPullbackHom`,
   `isIso_tateTwistPullbackHom`)**: whenever $n$ is invertible on $Y$ and $X$,
   $f^*(\mu_{n, Y}^{\otimes k}) \xrightarrow{\sim} \mu_{n, X}^{\otimes k}$ is an isomorphism for
   every $k \in \mathbb{N}$.
3. **Exposed Equivariant Tate-Cohomology Pullback (`equivTatePullbackHom`)**: the additive pullback
   $H^p_H(Y, \mu_n^{\otimes k}) \to H^p_H(X, \mu_n^{\otimes k})$ together with its exact-functor
   vanishing criterion `mapExactFunctor_eq_zero_of_equivTatePullbackHom_eq_zero`.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.MonoidalCategory
  Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal Abelian Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme TauCeti TauCeti.AlgebraicGeometry.Scheme
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivProjAction
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivTateRing
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleTopos
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EtaleYonedaCup

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivTatePullback

universe u

section Abbrevs
private abbrev EBC := @equivBaseChangeFunctor

private abbrev ETop := @equivEtaleTopology

private abbrev ESite := @EquivEtaleSite

private abbrev ModSh := @EquivModSheaf

private abbrev MMod (n : ℕ) := ModuleCat.{u} (ZModULift.{u} n)

private abbrev S2P := @sheafToPresheaf

private abbrev cA := @congrArg

private abbrev cH := @ConcreteCategory.congr_hom

private lemma sh_ext {C A : Type*} [Category* C] [Category* A] {J : GrothendieckTopology C}
    {F G : Sheaf J A} {f g : F ⟶ G} (h : ∀ V, f.hom.app V = g.hom.app V) : f = g :=
  ObjectProperty.hom_ext _ <| NatTrans.ext <| funext h

private lemma aut_hom_comp {X : Scheme.{u}} {H : Type u} [Group H] (ρ : H →* Aut X) (a b : H) :
    (ρ a).asIso.hom ≫ (ρ b).asIso.hom = (ρ (b * a)).asIso.hom := by rw [map_mul]; rfl

private lemma aut_hom_one {X : Scheme.{u}} {H : Type u} [Group H] (ρ : H →* Aut X) :
    (ρ 1).asIso.hom = 𝟙 X := by rw [map_one, Aut.one_asIso]; rfl

end Abbrevs

/-! ### 1. Strong Monoidality of Equivariant Pullback -/

section PullbackMonoidal
variable {H : Type u} [Group H]

private lemma presheafFiber_map_μ_S2P_comp_δ {X : Scheme.{u}} {ρ : H →* Aut X}
    (Λ : Type u) [CommRing Λ]
    (Θ : GrothendieckTopology.Point.{u} (equivEtaleTopology H X ρ))
    (F G : EquivModSheaf H X ρ Λ) :
    Θ.presheafFiber.map (μ (S2P (ETop H X ρ) (ModuleCat.{u} Λ)) F G) ≫ δ Θ.sheafFiber F G =
      δ Θ.presheafFiber F.obj G.obj := by
  let J := ETop H X ρ; let M := ModuleCat.{u} Λ; let adjS := sheafificationAdjunction J M
  let L := presheafToSheaf J M; let eΘ := Θ.presheafToSheafCompSheafFiberIso M
  let d : L.obj (F.obj ⊗ G.obj) ⟶ F ⊗ G :=
    δ L F.obj G.obj ≫ (adjS.counit.app F ⊗ₘ adjS.counit.app G)
  have hμ : Θ.presheafFiber.map (μ (S2P J M) F G) =
      eΘ.inv.app (F.obj ⊗ G.obj) ≫ Θ.sheafFiber.map d := Θ.presheafFiber.map_comp _ _
  have hε (K : EquivModSheaf H X ρ Λ) :
      eΘ.inv.app K.obj ≫ Θ.sheafFiber.map (adjS.counit.app K) = 𝟙 _ :=
    (Θ.presheafFiber.map_comp _ _).symm.trans <|
      (cA Θ.presheafFiber.map (adjS.right_triangle_components K)).trans (Θ.presheafFiber.map_id _)
  have hinv : eΘ.inv.app (F.obj ⊗ G.obj) ≫ Θ.sheafFiber.map (δ L F.obj G.obj) ≫
      δ Θ.sheafFiber (L.obj F.obj) (L.obj G.obj) =
      δ Θ.presheafFiber F.obj G.obj ≫ (eΘ.inv.app F.obj ⊗ₘ eΘ.inv.app G.obj) := by
    have hM := NatTrans.IsMonoidal.tensor (τ := eΘ.hom) F.obj G.obj
    have hM' : μ Θ.sheafFiber (L.obj F.obj) (L.obj G.obj) ≫ Θ.sheafFiber.map (μ L F.obj G.obj) ≫
        eΘ.hom.app (F.obj ⊗ G.obj) =
        (eΘ.hom.app F.obj ⊗ₘ eΘ.hom.app G.obj) ≫ μ Θ.presheafFiber F.obj G.obj :=
      (assoc ..).symm.trans hM
    refine (cancel_epi (μ Θ.sheafFiber (L.obj F.obj) (L.obj G.obj) ≫
      Θ.sheafFiber.map (μ L F.obj G.obj) ≫ eΘ.hom.app (F.obj ⊗ G.obj))).mp ?_
    calc (μ Θ.sheafFiber (L.obj F.obj) (L.obj G.obj) ≫ Θ.sheafFiber.map (μ L F.obj G.obj) ≫
            eΘ.hom.app (F.obj ⊗ G.obj)) ≫ eΘ.inv.app (F.obj ⊗ G.obj) ≫
            Θ.sheafFiber.map (δ L F.obj G.obj) ≫ δ Θ.sheafFiber (L.obj F.obj) (L.obj G.obj)
        = μ Θ.sheafFiber (L.obj F.obj) (L.obj G.obj) ≫
            Θ.sheafFiber.map (μ L F.obj G.obj ≫ δ L F.obj G.obj) ≫
            δ Θ.sheafFiber (L.obj F.obj) (L.obj G.obj) := by
          simp only [assoc, Iso.hom_inv_id_app_assoc, Functor.map_comp]
      _ = 𝟙 _ := by rw [μ_δ L, Θ.sheafFiber.map_id, id_comp, μ_δ Θ.sheafFiber]
      _ = (μ Θ.sheafFiber (L.obj F.obj) (L.obj G.obj) ≫ Θ.sheafFiber.map (μ L F.obj G.obj) ≫
            eΘ.hom.app (F.obj ⊗ G.obj)) ≫ δ Θ.presheafFiber F.obj G.obj ≫
            (eΘ.inv.app F.obj ⊗ₘ eΘ.inv.app G.obj) := by
          rw [hM', assoc, μ_δ_assoc Θ.presheafFiber, tensorHom_comp_tensorHom, Iso.hom_inv_id_app,
            Iso.hom_inv_id_app, id_tensorHom_id]
          rfl
  have hnat := δ_natural Θ.sheafFiber (adjS.counit.app F) (adjS.counit.app G)
  have h1 : Θ.sheafFiber.map d ≫ δ Θ.sheafFiber F G =
      Θ.sheafFiber.map (δ L F.obj G.obj) ≫ δ Θ.sheafFiber (L.obj F.obj) (L.obj G.obj) ≫
        (Θ.sheafFiber.map (adjS.counit.app F) ⊗ₘ Θ.sheafFiber.map (adjS.counit.app G)) :=
    (cA (· ≫ δ Θ.sheafFiber F G) (Θ.sheafFiber.map_comp _ _)).trans <|
      (assoc ..).trans (cA (Θ.sheafFiber.map (δ L F.obj G.obj) ≫ ·) hnat.symm)
  exact (cA (· ≫ δ Θ.sheafFiber F G) hμ).trans <| (assoc ..).trans <|
    (cA (eΘ.inv.app (F.obj ⊗ G.obj) ≫ ·) h1).trans <|
    (assoc ..).symm.trans <| (assoc ..).symm.trans <|
    (cA (· ≫ (Θ.sheafFiber.map (adjS.counit.app F) ⊗ₘ Θ.sheafFiber.map (adjS.counit.app G)))
      ((assoc ..).trans hinv)).trans <| (assoc ..).trans <|
    (cA (δ Θ.presheafFiber F.obj G.obj ≫ ·) <|
      (tensorHom_comp_tensorHom (eΘ.inv.app F.obj) (eΘ.inv.app G.obj)
        (Θ.sheafFiber.map (adjS.counit.app F)) (Θ.sheafFiber.map (adjS.counit.app G))).trans <|
      (cA (· ⊗ₘ _) (hε F)).trans <| (cA (_ ⊗ₘ ·) (hε G)).trans (id_tensorHom_id _ _)).trans
    (comp_id _)

private lemma skyscraper_μ_pi {X : Scheme.{u}} {ρ : H →* Aut X}
    (Λ : Type u) [CommRing Λ]
    (Θ : GrothendieckTopology.Point.{u} (equivEtaleTopology H X ρ))
    (A B : ModuleCat.{u} Λ) (U : EquivEtaleSite H X ρ) (v : Θ.fiber.obj U) :
    let M := ModuleCat.{u} Λ
    let SΘ := Θ.skyscraperSheafFunctor (A := M)
    let : SΘ.LaxMonoidal := Θ.skyscraperSheafAdjunction.rightAdjointLaxMonoidal
    (μ (S2P (ETop H X ρ) M) (SΘ.obj A) (SΘ.obj B)).app (op U) ≫ (μ SΘ A B).hom.app (op U) ≫
        Pi.π (fun _ : Θ.fiber.obj U ↦ (A ⊗ B : ModuleCat.{u} Λ)) v =
      Pi.π (fun _ : Θ.fiber.obj U ↦ A) v ⊗ₘ Pi.π (fun _ : Θ.fiber.obj U ↦ B) v := by
  let J := ETop H X ρ; let M := ModuleCat.{u} Λ; let adjΘ := Θ.skyscraperSheafAdjunction (A := M)
  let SΘ := Θ.skyscraperSheafFunctor (A := M)
  let : SΘ.LaxMonoidal := adjΘ.rightAdjointLaxMonoidal
  let φ : Θ.presheafFiber.obj ((S2P J M).obj (SΘ.obj A ⊗ SΘ.obj B)) ⟶ (A ⊗ B : ModuleCat.{u} Λ) :=
    δ Θ.sheafFiber (SΘ.obj A) (SΘ.obj B) ≫ (adjΘ.counit.app A ⊗ₘ adjΘ.counit.app B)
  have hμ : (μ SΘ A B).hom = Θ.skyscraperPresheafHomEquiv φ :=
    Θ.skyscraperSheafAdjunction_homEquiv_apply_hom φ
  have hcou (K : M) : Θ.toPresheafFiber U v (SΘ.obj K).obj ≫ adjΘ.counit.app K =
      Pi.π (fun _ : Θ.fiber.obj U ↦ K) v := by
    have h1 : adjΘ.counit.app K = Θ.skyscraperPresheafHomEquiv.symm (𝟙 (SΘ.obj K).obj) := by
      rw [← Adjunction.homEquiv_symm_id adjΘ]
      exact Θ.skyscraperSheafAdjunction_homEquiv_symm_apply _
    rw [h1]
    exact (Θ.toPresheafFiber_skyscraperPresheafHomEquiv_symm (𝟙 (SΘ.obj K).obj) U v).trans
      (id_comp _)
  have hstep1 : (μ (S2P J M) (SΘ.obj A) (SΘ.obj B)).app (op U) ≫ (μ SΘ A B).hom.app (op U) ≫
      Pi.π (fun _ : Θ.fiber.obj U ↦ (A ⊗ B : ModuleCat.{u} Λ)) v =
      (μ (S2P J M) (SΘ.obj A) (SΘ.obj B)).app (op U) ≫
        Θ.toPresheafFiber U v ((S2P J M).obj (SΘ.obj A ⊗ SΘ.obj B)) ≫ φ :=
    (cA (fun τ : (S2P J M).obj (SΘ.obj A ⊗ SΘ.obj B) ⟶ Θ.skyscraperPresheaf (A ⊗ B : M) ↦
      (μ (S2P J M) (SΘ.obj A) (SΘ.obj B)).app (op U) ≫ τ.app (op U) ≫
        Pi.π (fun _ : Θ.fiber.obj U ↦ (A ⊗ B : M)) v) hμ).trans <|
      cA ((μ (S2P J M) (SΘ.obj A) (SΘ.obj B)).app (op U) ≫ ·)
        (Θ.skyscraperPresheafHomEquiv_app_π φ U v)
  have hstep2 : (μ (S2P J M) (SΘ.obj A) (SΘ.obj B)).app (op U) ≫
      Θ.toPresheafFiber U v ((S2P J M).obj (SΘ.obj A ⊗ SΘ.obj B)) ≫ φ =
      Θ.toPresheafFiber U v ((S2P J M).obj (SΘ.obj A) ⊗ (S2P J M).obj (SΘ.obj B)) ≫
        Θ.presheafFiber.map (μ (S2P J M) (SΘ.obj A) (SΘ.obj B)) ≫ φ :=
    (Θ.toPresheafFiber_naturality_assoc (μ (S2P J M) (SΘ.obj A) (SΘ.obj B)) U v φ).symm
  refine (hstep1.trans hstep2).trans ?_
  dsimp only [φ]
  have hstep3 : Θ.toPresheafFiber U v ((S2P J M).obj (SΘ.obj A) ⊗ (S2P J M).obj (SΘ.obj B)) ≫
      Θ.presheafFiber.map (μ (S2P J M) (SΘ.obj A) (SΘ.obj B)) ≫
      δ Θ.sheafFiber (SΘ.obj A) (SΘ.obj B) ≫ (adjΘ.counit.app A ⊗ₘ adjΘ.counit.app B) =
      Θ.toPresheafFiber U v ((S2P J M).obj (SΘ.obj A) ⊗ (S2P J M).obj (SΘ.obj B)) ≫
      δ Θ.presheafFiber (SΘ.obj A).obj (SΘ.obj B).obj ≫ (adjΘ.counit.app A ⊗ₘ adjΘ.counit.app B) :=
    cA (Θ.toPresheafFiber U v _ ≫ ·) <| (assoc ..).symm.trans <|
      cA (· ≫ (adjΘ.counit.app A ⊗ₘ adjΘ.counit.app B))
        (presheafFiber_map_μ_S2P_comp_δ Λ Θ (SΘ.obj A) (SΘ.obj B))
  refine hstep3.trans ?_
  exact (assoc ..).symm.trans <| (cA (· ≫ (adjΘ.counit.app A ⊗ₘ adjΘ.counit.app B))
    (Θ.toPresheafFiber_δ U v (SΘ.obj A).obj (SΘ.obj B).obj)).trans <|
    (tensorHom_comp_tensorHom ..).trans <| (cA (· ⊗ₘ _) (hcou A)).trans (cA (_ ⊗ₘ ·) (hcou B))

variable {X Y : Scheme.{u}} {ρX : H →* Aut X} {ρY : H →* Aut Y}
  (f : X ⟶ Y) (hρ : ∀ h, (ρX h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom)

/-- **Strong Monoidality of Equivariant Pullback**: the oplax tensorator `δ_{f^*}` is an
isomorphism for every equivariant scheme morphism `f : X ⟶ Y`. -/
theorem isIso_δ_equivBaseChange_sheafPullback_mod (Λ : Type u) [CommRing Λ]
    (F₁ F₂ : EquivModSheaf H Y ρY Λ) :
    IsIso (δ ((equivBaseChangeFunctor f hρ).sheafPullback (ModuleCat.{u} Λ)
      (equivEtaleTopology H Y ρY) (equivEtaleTopology H X ρX)) F₁ F₂) := by
  let u := EBC f hρ; let JY := ETop H Y ρY; let JX := ETop H X ρX; let M := ModuleCat.{u} Λ
  let pb := u.sheafPullback M JY JX; let pf := u.sheafPushforwardContinuous M JY JX
  let adjM := u.sheafAdjunctionContinuous M JY JX
  let hF := coverPreserving_equivBaseChangeFunctor f hρ
  refine isIso_of_forall_equivStalk H X ρX Λ (δ pb F₁ F₂) fun x ↦ ?_
  let Φ := equivGeomPoint H X ρX x
  have : InitiallySmall.{u} (u ⋙ Φ.fiber).Elements := initiallySmall_comap_elements f hρ Φ
  let Ψ := Φ.comap u hF
  let adjΦ := Φ.skyscraperSheafAdjunction (A := M)
  let adjΨ := Ψ.skyscraperSheafAdjunction (A := M)
  let : (Φ.skyscraperSheafFunctor (A := M)).LaxMonoidal := adjΦ.rightAdjointLaxMonoidal
  let : (Ψ.skyscraperSheafFunctor (A := M)).LaxMonoidal := adjΨ.rightAdjointLaxMonoidal
  let SΦ := Φ.skyscraperSheafFunctor (A := M); let SΨ := Ψ.skyscraperSheafFunctor (A := M)
  have hμEq (A B : M) : μ (SΦ ⋙ pf) A B = μ SΨ A B :=
    equivSheaf_tensor_hom_ext Λ <| NatTrans.ext <| funext fun V ↦ Pi.hom_ext _ _ fun v ↦ by
      have hL : (μ (S2P JY M) (pf.obj (SΦ.obj A)) (pf.obj (SΦ.obj B)) ≫
          (μ (SΦ ⋙ pf) A B).hom).app V =
          (μ (S2P JX M) (SΦ.obj A) (SΦ.obj B) ≫ (μ SΦ A B).hom).app (op (u.obj V.unop)) := by
        change (μ (S2P JY M) _ _ ≫ (μ pf (SΦ.obj A) (SΦ.obj B)).hom ≫
          (pf.map (μ SΦ A B)).hom).app V = _
        rw [← assoc (μ (S2P JY M) _ _), equivPushforward_μ_hom Λ u]; rfl
      refine (cA (· ≫ Pi.π _ v) hL).trans ?_
      exact (assoc ..).trans <| (skyscraper_μ_pi Λ Φ A B (u.obj V.unop) v).trans <|
        (skyscraper_μ_pi Λ Ψ A B V.unop v).symm.trans (assoc ..).symm
  let eSt : Ψ.sheafFiber ≅ pb ⋙ Φ.sheafFiber := Φ.sheafFiberComapIso u hF M
  have heSt_app (F : ModSh H Y ρY Λ) :
      adjΨ.homEquiv F ((pb ⋙ Φ.sheafFiber).obj F) (eSt.hom.app F) =
        (adjM.comp adjΦ).unit.app F :=
    (adjΨ.homEquiv_unit ..).trans <|
      (unit_conjugateEquiv_symm (adjM.comp adjΦ) adjΨ (𝟙 _) F).symm.trans (comp_id _)
  have hcomm : eSt.hom.app (F₁ ⊗ F₂) ≫ Φ.sheafFiber.map (δ pb F₁ F₂) ≫
      δ Φ.sheafFiber (pb.obj F₁) (pb.obj F₂) =
      δ Ψ.sheafFiber F₁ F₂ ≫ (eSt.hom.app F₁ ⊗ₘ eSt.hom.app F₂) := by
    refine (adjΨ.homEquiv (F₁ ⊗ F₂) _).injective ?_
    have hL : adjΨ.homEquiv (F₁ ⊗ F₂) _ (eSt.hom.app (F₁ ⊗ F₂) ≫
        δ (pb ⋙ Φ.sheafFiber) F₁ F₂) =
        ((adjM.comp adjΦ).unit.app F₁ ⊗ₘ (adjM.comp adjΦ).unit.app F₂) ≫ μ SΨ _ _ := by
      rw [adjΨ.homEquiv_naturality_right, heSt_app (F₁ ⊗ F₂)]
      exact (Adjunction.unit_app_tensor_comp_map_δ (adj := adjM.comp adjΦ) F₁ F₂).trans
        (cA (_ ≫ ·) (hμEq _ _))
    have hR : adjΨ.homEquiv (F₁ ⊗ F₂) _
        (δ Ψ.sheafFiber F₁ F₂ ≫ (eSt.hom.app F₁ ⊗ₘ eSt.hom.app F₂)) =
        ((adjM.comp adjΦ).unit.app F₁ ⊗ₘ (adjM.comp adjΦ).unit.app F₂) ≫ μ SΨ _ _ := by
      rw [adjΨ.homEquiv_unit, SΨ.map_comp,
        Adjunction.unit_app_tensor_comp_map_δ_assoc (adj := adjΨ) F₁ F₂, ← μ_natural SΨ,
        tensorHom_comp_tensorHom_assoc, ← adjΨ.homEquiv_unit, ← adjΨ.homEquiv_unit,
        heSt_app F₁, heSt_app F₂]
      rfl
    exact hL.trans hR.symm
  have hI1 : IsIso (eSt.hom.app (F₁ ⊗ F₂) ≫ Φ.sheafFiber.map (δ pb F₁ F₂) ≫
      δ Φ.sheafFiber (pb.obj F₁) (pb.obj F₂)) := hcomm.symm ▸ inferInstance
  have hI2 : IsIso (Φ.sheafFiber.map (δ pb F₁ F₂) ≫ δ Φ.sheafFiber (pb.obj F₁) (pb.obj F₂)) :=
    @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ (eSt.app (F₁ ⊗ F₂)).isIso_hom hI1
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ inferInstance hI2

/-! ### 2. Roots-of-Unity and Tate-Twist Pullback Isomorphisms -/

/-- Exposed pushforward morphism `muModEquivSheaf Y n ⟶ f_*(muModEquivSheaf X n)`. -/
@[expose] def muModEquivPushforward (n : ℕ) :
    muModEquivSheaf H Y ρY n ⟶
      ((equivBaseChangeFunctor f hρ).sheafPushforwardContinuous (ModuleCat.{u} (ZModULift.{u} n))
        (equivEtaleTopology H Y ρY) (equivEtaleTopology H X ρX)).obj (muModEquivSheaf H X ρX n) :=
  ⟨⟨fun U ↦ ModuleCat.ofHom (rootsOfUnityZModMap n (pullback.fst U.unop.toEtale.hom f).appTop.hom),
    fun {U V} ψ ↦ ModuleCat.hom_ext <| LinearMap.ext fun u ↦ congrArg Additive.ofMul <|
      Subtype.ext <| Units.ext <| congrArg (fun φ : Γ(U.unop.toEtale.left, ⊤) ⟶ _ ↦
          φ.hom u.toMul.1.val) <|
          (Scheme.Hom.comp_appTop (pullback.fst V.unop.toEtale.hom f) ψ.unop.left).symm.trans <|
            (congrArg Scheme.Hom.appTop (pullback.lift_fst _ _ _).symm).trans <|
              Scheme.Hom.comp_appTop ((equivBaseChangeFunctor f hρ).map ψ.unop).left _⟩⟩

/-- Exposed adjoint pullback morphism `f^*(muModEquivSheaf Y n) ⟶ muModEquivSheaf X n`. -/
@[expose] def muModEquivPullbackHom (n : ℕ) :
    ((equivBaseChangeFunctor f hρ).sheafPullback (ModuleCat.{u} (ZModULift.{u} n))
      (equivEtaleTopology H Y ρY) (equivEtaleTopology H X ρX)).obj (muModEquivSheaf H Y ρY n) ⟶
      muModEquivSheaf H X ρX n :=
  (((equivBaseChangeFunctor f hρ).sheafAdjunctionContinuous _ _ _).homEquiv _ _).symm
    (muModEquivPushforward f hρ n)

section FiberIsoHelpers
variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (xbar : Spec (.of Ω) ⟶ X)

private def ebcTwist (V : ESite H Y ρY) (g : H) : Y.Etale :=
  have := V.toEtale.prop; Scheme.Etale.mk (V.toEtale.hom ≫ (ρY g⁻¹).asIso.hom)

private def ebcBeta (V : ESite H Y ρY) (g : H) :
    (forgetActionFunctor H Y ρY).obj (ebcTwist V g) ⟶ V where
  groupElem := g
  left := 𝟙 V.toEtale.left
  w := (assoc ..).trans <| (cA (V.toEtale.hom ≫ ·) ((aut_hom_comp ρY g⁻¹ g).trans <|
    (cA (fun k ↦ (ρY k).asIso.hom) (mul_inv_cancel g)).trans (aut_hom_one ρY))).trans <|
    (comp_id _).trans (id_comp _).symm

private lemma ebcPbCond (V : ESite H Y ρY) (W : X.Etale)
    (α : (forgetActionFunctor H X ρX).obj W ⟶ (EBC f hρ).obj V) :
    (α.left ≫ pullback.fst V.toEtale.hom f) ≫ (V.toEtale.hom ≫ (ρY α.groupElem⁻¹).asIso.hom) =
      W.hom ≫ f := by
  have hpc : pullback.fst V.toEtale.hom f ≫ V.toEtale.hom =
      pullback.snd V.toEtale.hom f ≫ f := pullback.condition
  have hw : α.left ≫ pullback.snd V.toEtale.hom f = W.hom ≫ (ρX α.groupElem).asIso.hom := α.w.symm
  have h1 : (α.left ≫ pullback.fst V.toEtale.hom f) ≫ (V.toEtale.hom ≫
      (ρY α.groupElem⁻¹).asIso.hom) =
      (α.left ≫ pullback.snd V.toEtale.hom f) ≫ f ≫ (ρY α.groupElem⁻¹).asIso.hom :=
    (assoc ..).trans <| (cA (α.left ≫ ·) ((assoc ..).symm.trans <|
      (cA (· ≫ (ρY α.groupElem⁻¹).asIso.hom) hpc).trans (assoc ..))).trans (assoc ..).symm
  have h2 : (α.left ≫ pullback.snd V.toEtale.hom f) ≫ f ≫ (ρY α.groupElem⁻¹).asIso.hom =
      W.hom ≫ (ρX α.groupElem).asIso.hom ≫ f ≫ (ρY α.groupElem⁻¹).asIso.hom :=
    (cA (· ≫ f ≫ (ρY α.groupElem⁻¹).asIso.hom) hw).trans (assoc ..)
  exact h1.trans <| h2.trans <| cA (W.hom ≫ ·) <| (assoc ..).symm.trans <|
    (cA (· ≫ (ρY α.groupElem⁻¹).asIso.hom) (hρ α.groupElem)).trans <|
    (assoc ..).trans <| (cA (f ≫ ·) ((aut_hom_comp ρY α.groupElem α.groupElem⁻¹).trans <|
      (cA (fun k ↦ (ρY k).asIso.hom) (inv_mul_cancel _)).trans (aut_hom_one ρY))).trans
      (comp_id _)

private def ebcMkT (V : ESite H Y ρY) (e : (Scheme.pointSmallEtale xbar).fiber.Elements)
    (α : (forgetActionFunctor H X ρX).obj e.1 ⟶ (EBC f hρ).obj V) :
    (Scheme.pointSmallEtale (xbar ≫ f)).fiber.obj (ebcTwist V α.groupElem) :=
  let e' : Over.mk xbar ⟶ (Scheme.Etale.forget X).obj e.1 := e.2
  Over.homMk (e'.left ≫ α.left ≫ pullback.fst V.toEtale.hom f) <|
    (assoc ..).trans <| (cA (e'.left ≫ ·) (ebcPbCond f hρ V e.1 α)).trans <|
      (assoc ..).symm.trans (cA (· ≫ f) (Over.w e'))

private def ebcToEl (V : ESite H Y ρY) (e : (Scheme.pointSmallEtale xbar).fiber.Elements)
    (α : (forgetActionFunctor H X ρX).obj e.1 ⟶ (EBC f hρ).obj V) :
    (GrothendieckTopology.Point.ofIsCofiltered.fiber.{u}
      (Functor.Elements.π (Scheme.pointSmallEtale (xbar ≫ f)).fiber ⋙
        forgetActionFunctor H Y ρY)).obj V :=
  GrothendieckTopology.Point.ofIsCofiltered.fiberMk.{u}
    (U := (Scheme.pointSmallEtale (xbar ≫ f)).fiber.elementsMk (ebcTwist V α.groupElem)
      (ebcMkT f hρ xbar V e α)) (ebcBeta V α.groupElem)

private lemma ebcToEl_w (V : ESite H Y ρY)
    {e₁ e₂ : (Scheme.pointSmallEtale xbar).fiber.Elements} (q : e₁ ⟶ e₂)
    (α : (forgetActionFunctor H X ρX).obj e₂.1 ⟶ (EBC f hρ).obj V) :
    ebcToEl f hρ xbar V e₁ ((forgetActionFunctor H X ρX).map q.1 ≫ α) =
      ebcToEl f hρ xbar V e₂ α := by
  let e₁' : Over.mk xbar ⟶ (Scheme.Etale.forget X).obj e₁.1 := e₁.2
  let e₂' : Over.mk xbar ⟶ (Scheme.Etale.forget X).obj e₂.1 := e₂.2
  have hg : ((forgetActionFunctor H X ρX).map q.1 ≫ α).groupElem = α.groupElem :=
    mul_one α.groupElem
  have hL : e₁'.left ≫ ((forgetActionFunctor H X ρX).map q.1 ≫ α).left ≫
      pullback.fst V.toEtale.hom f = e₂'.left ≫ α.left ≫ pullback.fst V.toEtale.hom f := by
    have hq : e₁'.left ≫ q.1.left = e₂'.left := cA (·.left) q.2
    exact (assoc _ _ _).symm.trans <| (assoc _ _ _).symm.trans <|
      (cA (· ≫ α.left ≫ pullback.fst V.toEtale.hom f) hq).trans (assoc _ _ _).symm
  have hmk : ∀ (g₁ g₂ : H) (_ : g₁ = g₂) (l₁ l₂ : Spec (.of Ω) ⟶ V.toEtale.left) (_ : l₁ = l₂)
      (w₁ w₂),
      GrothendieckTopology.Point.ofIsCofiltered.fiberMk.{u}
        (p := Functor.Elements.π (Scheme.pointSmallEtale (xbar ≫ f)).fiber ⋙
          forgetActionFunctor H Y ρY)
        (U := (Scheme.pointSmallEtale (xbar ≫ f)).fiber.elementsMk (ebcTwist V g₁)
          (Over.homMk l₁ w₁)) (ebcBeta V g₁) =
      GrothendieckTopology.Point.ofIsCofiltered.fiberMk.{u}
        (p := Functor.Elements.π (Scheme.pointSmallEtale (xbar ≫ f)).fiber ⋙
          forgetActionFunctor H Y ρY)
        (U := (Scheme.pointSmallEtale (xbar ≫ f)).fiber.elementsMk (ebcTwist V g₂)
          (Over.homMk l₂ w₂)) (ebcBeta V g₂) := by rintro g _ rfl l _ rfl _ _; rfl
  exact hmk _ _ hg _ _ hL _ _

private def ebcInvEl (V : ESite H Y ρY) (d : (Scheme.pointSmallEtale (xbar ≫ f)).fiber.Elements)
    (β : (forgetActionFunctor H Y ρY).obj d.1 ⟶ V) :
    (GrothendieckTopology.Point.ofIsCofiltered.fiber.{u}
      (Functor.Elements.π (Scheme.pointSmallEtale xbar).fiber ⋙
        forgetActionFunctor H X ρX)).obj ((EBC f hρ).obj V) :=
  let U := (etaleBaseChange f).obj d.1
  let d' : Over.mk (xbar ≫ f) ⟶ (Scheme.Etale.forget Y).obj d.1 := d.2
  let s : (Scheme.pointSmallEtale xbar).fiber.obj U :=
    Over.homMk (pullback.lift d'.left xbar (Over.w d')) (pullback.lift_snd ..)
  GrothendieckTopology.Point.ofIsCofiltered.fiberMk.{u}
    (U := (Scheme.pointSmallEtale xbar).fiber.elementsMk U s) ((EBC f hρ).map β)

private lemma ebcInvEl_w (V : ESite H Y ρY)
    {d₁ d₂ : (Scheme.pointSmallEtale (xbar ≫ f)).fiber.Elements} (r : d₁ ⟶ d₂)
    (β : (forgetActionFunctor H Y ρY).obj d₂.1 ⟶ V) :
    ebcInvEl f hρ xbar V d₁ ((forgetActionFunctor H Y ρY).map r.1 ≫ β) =
      ebcInvEl f hρ xbar V d₂ β := by
  let Φ₀ := Scheme.pointSmallEtale xbar
  let U₁ := (etaleBaseChange f).obj d₁.1; let U₂ := (etaleBaseChange f).obj d₂.1
  let d₁' : Over.mk (xbar ≫ f) ⟶ (Scheme.Etale.forget Y).obj d₁.1 := d₁.2
  let d₂' : Over.mk (xbar ≫ f) ⟶ (Scheme.Etale.forget Y).obj d₂.1 := d₂.2
  let s₁ : Φ₀.fiber.obj U₁ :=
    Over.homMk (pullback.lift d₁'.left xbar (Over.w d₁')) (pullback.lift_snd ..)
  let s₂ : Φ₀.fiber.obj U₂ :=
    Over.homMk (pullback.lift d₂'.left xbar (Over.w d₂')) (pullback.lift_snd ..)
  let q : Φ₀.fiber.elementsMk U₁ s₁ ⟶ Φ₀.fiber.elementsMk U₂ s₂ :=
    ⟨(etaleBaseChange f).map r.1, Over.OverMorphism.ext <| pullback.hom_ext
      ((assoc ..).trans <| (cA (_ ≫ ·) (pullback.lift_fst ..)).trans <|
        (pullback.lift_fst_assoc ..).trans <| (cA (·.left) r.2).trans (pullback.lift_fst ..).symm)
      ((assoc ..).trans <| (cA (_ ≫ ·) (pullback.lift_snd ..)).trans <|
        (pullback.lift_snd ..).trans (pullback.lift_snd ..).symm)⟩
  have hmap : (EBC f hρ).map ((forgetActionFunctor H Y ρY).map r.1) =
      (forgetActionFunctor H X ρX).map q.1 :=
    EquivEtaleHom.hom_ext H X ρX rfl <| pullback.hom_ext
      ((pullback.lift_fst ..).trans (pullback.lift_fst ..).symm)
      ((pullback.lift_snd ..).trans <| (cA (_ ≫ ·) (aut_hom_one ρX)).trans <|
        (comp_id _).trans (pullback.lift_snd ..).symm)
  change GrothendieckTopology.Point.ofIsCofiltered.fiberMk.{u}
    (p := Functor.Elements.π Φ₀.fiber ⋙ forgetActionFunctor H X ρX)
    (U := Φ₀.fiber.elementsMk U₁ s₁) ((EBC f hρ).map ((forgetActionFunctor H Y ρY).map r.1 ≫ β)) = _
  rw [(EBC f hρ).map_comp, hmap]
  exact GrothendieckTopology.Point.ofIsCofiltered.fiberMk_map_comp.{u}
    (p := Functor.Elements.π Φ₀.fiber ⋙ forgetActionFunctor H X ρX) q ((EBC f hρ).map β)

private def ebcFiberToCocone (V : ESite H Y ρY) :
    Cocone ((Functor.Elements.π (Scheme.pointSmallEtale xbar).fiber ⋙
      forgetActionFunctor H X ρX).op ⋙ shrinkYoneda.{u}.obj ((EBC f hρ).obj V)) where
  pt := (GrothendieckTopology.Point.ofIsCofiltered.fiber.{u}
    (Functor.Elements.π (Scheme.pointSmallEtale (xbar ≫ f)).fiber ⋙
      forgetActionFunctor H Y ρY)).obj V
  ι :=
    { app := fun e ↦
        TypeCat.ofHom fun a ↦ ebcToEl f hρ xbar V e.unop (shrinkYonedaObjObjEquiv.{u} a)
      naturality := fun {e₂ e₁} q ↦ by
        ext a
        change ebcToEl f hρ xbar V e₁.unop
            (shrinkYonedaObjObjEquiv.{u} (((Functor.Elements.π (Scheme.pointSmallEtale xbar).fiber ⋙
              forgetActionFunctor H X ρX).op ⋙ shrinkYoneda.{u}.obj ((EBC f hρ).obj V)).map q a)) =
          ebcToEl f hρ xbar V e₂.unop (shrinkYonedaObjObjEquiv.{u} a)
        obtain ⟨α, rfl⟩ := shrinkYonedaObjObjEquiv.{u}.symm.surjective a
        simp only [Functor.comp_map, shrinkYoneda_obj_map_shrinkYonedaObjObjEquiv_symm.{u},
          shrinkYonedaObjObjEquiv.apply_symm_apply]
        exact ebcToEl_w f hρ xbar V q.unop α }

private def ebcFiberInvCocone (V : ESite H Y ρY) :
    Cocone ((Functor.Elements.π (Scheme.pointSmallEtale (xbar ≫ f)).fiber ⋙
      forgetActionFunctor H Y ρY).op ⋙ shrinkYoneda.{u}.obj V) where
  pt := (GrothendieckTopology.Point.ofIsCofiltered.fiber.{u}
    (Functor.Elements.π (Scheme.pointSmallEtale xbar).fiber ⋙
      forgetActionFunctor H X ρX)).obj ((EBC f hρ).obj V)
  ι :=
    { app := fun d ↦
        TypeCat.ofHom fun b ↦ ebcInvEl f hρ xbar V d.unop (shrinkYonedaObjObjEquiv.{u} b)
      naturality := fun {d₂ d₁} r ↦ by
        ext b
        change ebcInvEl f hρ xbar V d₁.unop
            (shrinkYonedaObjObjEquiv.{u}
              (((Functor.Elements.π (Scheme.pointSmallEtale (xbar ≫ f)).fiber ⋙
                forgetActionFunctor H Y ρY).op ⋙ shrinkYoneda.{u}.obj V).map r b)) =
          ebcInvEl f hρ xbar V d₂.unop (shrinkYonedaObjObjEquiv.{u} b)
        obtain ⟨β, rfl⟩ := shrinkYonedaObjObjEquiv.{u}.symm.surjective b
        simp only [Functor.comp_map, shrinkYoneda_obj_map_shrinkYonedaObjObjEquiv_symm.{u},
          shrinkYonedaObjObjEquiv.apply_symm_apply]
        exact ebcInvEl_w f hρ xbar V r.unop β }

private def ebcFiberTo (V : ESite H Y ρY) :
    (GrothendieckTopology.Point.ofIsCofiltered.fiber.{u}
      (Functor.Elements.π (Scheme.pointSmallEtale xbar).fiber ⋙
        forgetActionFunctor H X ρX)).obj ((EBC f hρ).obj V) ⟶
    (GrothendieckTopology.Point.ofIsCofiltered.fiber.{u}
      (Functor.Elements.π (Scheme.pointSmallEtale (xbar ≫ f)).fiber ⋙
        forgetActionFunctor H Y ρY)).obj V :=
  colimit.desc _ (ebcFiberToCocone f hρ xbar V)

private def ebcFiberInv (V : ESite H Y ρY) :
    (GrothendieckTopology.Point.ofIsCofiltered.fiber.{u}
      (Functor.Elements.π (Scheme.pointSmallEtale (xbar ≫ f)).fiber ⋙
        forgetActionFunctor H Y ρY)).obj V ⟶
    (GrothendieckTopology.Point.ofIsCofiltered.fiber.{u}
      (Functor.Elements.π (Scheme.pointSmallEtale xbar).fiber ⋙
        forgetActionFunctor H X ρX)).obj ((EBC f hρ).obj V) :=
  colimit.desc _ (ebcFiberInvCocone f hρ xbar V)

private lemma ebcFiberTo_mk (V : ESite H Y ρY) (e : (Scheme.pointSmallEtale xbar).fiber.Elements)
    (α : (forgetActionFunctor H X ρX).obj e.1 ⟶ (EBC f hρ).obj V) :
    ebcFiberTo f hρ xbar V
        (GrothendieckTopology.Point.ofIsCofiltered.fiberMk.{u}
          (p := Functor.Elements.π (Scheme.pointSmallEtale xbar).fiber ⋙
            forgetActionFunctor H X ρX) (U := e) α) = ebcToEl f hρ xbar V e α :=
  (cH (colimit.ι_desc (ebcFiberToCocone f hρ xbar V) (op e))
    (shrinkYonedaObjObjEquiv.{u} (X := (EBC f hρ).obj V)
      (Y := op ((forgetActionFunctor H X ρX).obj e.1)) |>.symm α)).trans
    (cA (ebcToEl f hρ xbar V e) (shrinkYonedaObjObjEquiv.{u}.apply_symm_apply α))

private lemma ebcFiberInv_mk (V : ESite H Y ρY)
    (d : (Scheme.pointSmallEtale (xbar ≫ f)).fiber.Elements)
    (β : (forgetActionFunctor H Y ρY).obj d.1 ⟶ V) :
    ebcFiberInv f hρ xbar V
        (GrothendieckTopology.Point.ofIsCofiltered.fiberMk.{u}
          (p := Functor.Elements.π (Scheme.pointSmallEtale (xbar ≫ f)).fiber ⋙
            forgetActionFunctor H Y ρY) (U := d) β) = ebcInvEl f hρ xbar V d β :=
  (cH (colimit.ι_desc (ebcFiberInvCocone f hρ xbar V) (op d))
    (shrinkYonedaObjObjEquiv.{u} (X := V)
      (Y := op ((forgetActionFunctor H Y ρY).obj d.1)) |>.symm β)).trans
    (cA (ebcInvEl f hρ xbar V d) (shrinkYonedaObjObjEquiv.{u}.apply_symm_apply β))

private lemma ebcFiber_hom_inv (V : ESite H Y ρY) :
    ebcFiberTo f hρ xbar V ≫ ebcFiberInv f hρ xbar V = 𝟙 _ := by
  let Φ₀ := Scheme.pointSmallEtale xbar
  let Ψ₀ := Scheme.pointSmallEtale (xbar ≫ f)
  let pX := Functor.Elements.π Φ₀.fiber ⋙ forgetActionFunctor H X ρX
  ext x
  obtain ⟨e, α, rfl⟩ :=
    GrothendieckTopology.Point.ofIsCofiltered.fiberMk_jointly_surjective.{u} x
  let g := α.groupElem; let V' := ebcTwist V g; let U' := (etaleBaseChange f).obj V'
  let e' : Over.mk xbar ⟶ (Scheme.Etale.forget X).obj e.1 := e.2
  let qL : e.1.left ⟶ U'.left := pullback.lift (α.left ≫ pullback.fst V.toEtale.hom f)
    e.1.hom (ebcPbCond f hρ V e.1 α)
  let q : e.1 ⟶ U' := mkEtaleHom X qL (pullback.lift_snd ..)
  let t := ebcMkT f hρ xbar V e α
  let s' : Φ₀.fiber.obj U' :=
    Over.homMk (pullback.lift t.left xbar (Over.w t)) (pullback.lift_snd ..)
  have hqE : Φ₀.fiber.map q e.2 = s' := Over.OverMorphism.ext <| pullback.hom_ext
    ((assoc ..).trans <|
      (cA (e'.left ≫ ·) (pullback.lift_fst ..)).trans (pullback.lift_fst ..).symm)
    ((assoc ..).trans <| (cA (e'.left ≫ ·) (pullback.lift_snd ..)).trans <|
      (Over.w e').trans (pullback.lift_snd ..).symm)
  let qE : e ⟶ Φ₀.fiber.elementsMk U' s' := ⟨q, hqE⟩
  have hfac : (forgetActionFunctor H X ρX).map q ≫ (EBC f hρ).map (ebcBeta V g) = α :=
    EquivEtaleHom.hom_ext H X ρX (mul_one g) <| pullback.hom_ext
      ((assoc ..).trans <| (cA (qL ≫ ·) ((pullback.lift_fst ..).trans (comp_id _))).trans
        (pullback.lift_fst ..))
      ((assoc ..).trans <| (cA (qL ≫ ·) (pullback.lift_snd ..)).trans <|
        (assoc ..).symm.trans <| (cA (· ≫ (ρX g).asIso.hom) (pullback.lift_snd ..)).trans α.w)
  change ebcFiberInv f hρ xbar V (ebcFiberTo f hρ xbar V _) = _
  rw [ebcFiberTo_mk f hρ xbar V e α]
  change ebcFiberInv f hρ xbar V (GrothendieckTopology.Point.ofIsCofiltered.fiberMk.{u}
    (p := Functor.Elements.π Ψ₀.fiber ⋙ forgetActionFunctor H Y ρY)
    (U := Ψ₀.fiber.elementsMk V' t) (ebcBeta V g)) = _
  rw [ebcFiberInv_mk f hρ xbar V (Ψ₀.fiber.elementsMk V' t) (ebcBeta V g)]
  change GrothendieckTopology.Point.ofIsCofiltered.fiberMk.{u}
    (p := pX) (U := Φ₀.fiber.elementsMk U' s') ((EBC f hρ).map (ebcBeta V g)) = _
  rw [← hfac]
  exact (GrothendieckTopology.Point.ofIsCofiltered.fiberMk_map_comp.{u} (p := pX) qE
    ((EBC f hρ).map (ebcBeta V g))).symm

private lemma ebcFiber_inv_hom (V : ESite H Y ρY) :
    ebcFiberInv f hρ xbar V ≫ ebcFiberTo f hρ xbar V = 𝟙 _ := by
  let Φ₀ := Scheme.pointSmallEtale xbar; let Ψ₀ := Scheme.pointSmallEtale (xbar ≫ f)
  let pY := Functor.Elements.π Ψ₀.fiber ⋙ forgetActionFunctor H Y ρY
  ext y
  obtain ⟨d, β, rfl⟩ :=
    GrothendieckTopology.Point.ofIsCofiltered.fiberMk_jointly_surjective.{u} y
  let g := β.groupElem; let V' := ebcTwist V g
  let d' : Over.mk (xbar ≫ f) ⟶ (Scheme.Etale.forget Y).obj d.1 := d.2
  let r : d.1 ⟶ V' := mkEtaleHom Y β.left <|
    (assoc ..).symm.trans <| (cA (· ≫ (ρY g⁻¹).asIso.hom) β.w).symm.trans <|
      (assoc ..).trans <| (cA (d.1.hom ≫ ·) ((aut_hom_comp ρY g g⁻¹).trans <|
        (cA (fun k ↦ (ρY k).asIso.hom) (inv_mul_cancel g)).trans (aut_hom_one ρY))).trans
        (comp_id _)
  let s : Φ₀.fiber.obj ((etaleBaseChange f).obj d.1) :=
    Over.homMk (pullback.lift d'.left xbar (Over.w d')) (pullback.lift_snd ..)
  let e := Φ₀.fiber.elementsMk ((etaleBaseChange f).obj d.1) s
  let t' := ebcMkT f hρ xbar V e ((EBC f hρ).map β)
  have h1 : ((EBC f hρ).map β).left ≫ pullback.fst V.toEtale.hom f =
      pullback.fst d.1.hom f ≫ β.left := pullback.lift_fst _ _ _
  have h2 : s.left ≫ pullback.fst d.1.hom f = d'.left := pullback.lift_fst _ _ _
  have hrE : Ψ₀.fiber.map r d.2 = t' := Over.OverMorphism.ext <|
    ((cA (s.left ≫ ·) h1).trans <|
      (assoc s.left (pullback.fst d.1.hom f) β.left).symm.trans (cA (· ≫ β.left) h2)).symm
  let rE : d ⟶ Ψ₀.fiber.elementsMk V' t' := ⟨r, hrE⟩
  have hfac : (forgetActionFunctor H Y ρY).map r ≫ ebcBeta V g = β :=
    EquivEtaleHom.hom_ext H Y ρY (mul_one g) (comp_id _)
  change ebcFiberTo f hρ xbar V (ebcFiberInv f hρ xbar V _) = _
  rw [ebcFiberInv_mk f hρ xbar V d β]
  change ebcFiberTo f hρ xbar V (GrothendieckTopology.Point.ofIsCofiltered.fiberMk.{u}
    (p := Functor.Elements.π Φ₀.fiber ⋙ forgetActionFunctor H X ρX) (U := e)
    ((EBC f hρ).map β)) = _
  rw [ebcFiberTo_mk f hρ xbar V e ((EBC f hρ).map β)]
  change GrothendieckTopology.Point.ofIsCofiltered.fiberMk.{u}
    (p := pY) (U := Ψ₀.fiber.elementsMk V' t') (ebcBeta V g) = _
  rw [← hfac]
  exact (GrothendieckTopology.Point.ofIsCofiltered.fiberMk_map_comp.{u} (p := pY) rE
    (ebcBeta V g)).symm

private lemma ebcFiber_nat {V₁ V₂ : ESite H Y ρY} (ψ : V₁ ⟶ V₂) :
    (GrothendieckTopology.Point.ofIsCofiltered.fiber.{u}
        (Functor.Elements.π (Scheme.pointSmallEtale xbar).fiber ⋙
          forgetActionFunctor H X ρX)).map ((EBC f hρ).map ψ) ≫ ebcFiberTo f hρ xbar V₂ =
      ebcFiberTo f hρ xbar V₁ ≫
        (GrothendieckTopology.Point.ofIsCofiltered.fiber.{u}
          (Functor.Elements.π (Scheme.pointSmallEtale (xbar ≫ f)).fiber ⋙
            forgetActionFunctor H Y ρY)).map ψ := by
  let Φ₀ := Scheme.pointSmallEtale xbar; let Ψ₀ := Scheme.pointSmallEtale (xbar ≫ f)
  let pX := Functor.Elements.π Φ₀.fiber ⋙ forgetActionFunctor H X ρX
  let pY := Functor.Elements.π Ψ₀.fiber ⋙ forgetActionFunctor H Y ρY
  ext x
  obtain ⟨e, α, rfl⟩ :=
    GrothendieckTopology.Point.ofIsCofiltered.fiberMk_jointly_surjective.{u} x
  let g₁ := α.groupElem; let g₂ := ψ.groupElem
  let e' : Over.mk xbar ⟶ (Scheme.Etale.forget X).obj e.1 := e.2
  let r : ebcTwist V₁ g₁ ⟶ ebcTwist V₂ (g₂ * g₁) := mkEtaleHom Y ψ.left <|
    (assoc ..).symm.trans <| (cA (· ≫ (ρY (g₂ * g₁)⁻¹).asIso.hom) ψ.w).symm.trans <|
      (assoc ..).trans <| cA (V₁.toEtale.hom ≫ ·) ((aut_hom_comp ρY g₂ (g₂ * g₁)⁻¹).trans <|
        cA (fun k ↦ (ρY k).asIso.hom) ((cA (· * g₂) (mul_inv_rev g₂ g₁)).trans
          (inv_mul_cancel_right g₁⁻¹ g₂)))
  have hrE : Ψ₀.fiber.map r (ebcMkT f hρ xbar V₁ e α) =
      ebcMkT f hρ xbar V₂ e (α ≫ (EBC f hρ).map ψ) := Over.OverMorphism.ext <|
    (assoc ..).trans <| cA (e'.left ≫ ·) ((assoc ..).trans <|
      (cA (α.left ≫ ·) (pullback.lift_fst ..).symm).trans (assoc ..).symm)
  let rE : Ψ₀.fiber.elementsMk (ebcTwist V₁ g₁) (ebcMkT f hρ xbar V₁ e α) ⟶
      Ψ₀.fiber.elementsMk (ebcTwist V₂ (g₂ * g₁)) (ebcMkT f hρ xbar V₂ e (α ≫ (EBC f hρ).map ψ)) :=
    ⟨r, hrE⟩
  have hfac : (forgetActionFunctor H Y ρY).map r ≫ ebcBeta V₂ (g₂ * g₁) = ebcBeta V₁ g₁ ≫ ψ :=
    EquivEtaleHom.hom_ext H Y ρY (mul_one _) ((comp_id _).trans (id_comp _).symm)
  change ebcFiberTo f hρ xbar V₂ ((GrothendieckTopology.Point.ofIsCofiltered.fiber.{u} pX).map
    ((EBC f hρ).map ψ) _) = (GrothendieckTopology.Point.ofIsCofiltered.fiber.{u} pY).map ψ
      (ebcFiberTo f hρ xbar V₁ _)
  rw [GrothendieckTopology.Point.ofIsCofiltered.fiber_map_fiberMk.{u} (p := pX),
    ebcFiberTo_mk f hρ xbar V₂ e (α ≫ (EBC f hρ).map ψ),
    ebcFiberTo_mk f hρ xbar V₁ e α]
  change GrothendieckTopology.Point.ofIsCofiltered.fiberMk.{u} (p := pY)
      (U := Ψ₀.fiber.elementsMk (ebcTwist V₂ (g₂ * g₁))
        (ebcMkT f hρ xbar V₂ e (α ≫ (EBC f hρ).map ψ))) (ebcBeta V₂ (g₂ * g₁)) =
    (GrothendieckTopology.Point.ofIsCofiltered.fiber.{u} pY).map ψ
      (GrothendieckTopology.Point.ofIsCofiltered.fiberMk.{u} (p := pY)
        (U := Ψ₀.fiber.elementsMk (ebcTwist V₁ g₁) (ebcMkT f hρ xbar V₁ e α)) (ebcBeta V₁ g₁))
  rw [GrothendieckTopology.Point.ofIsCofiltered.fiber_map_fiberMk.{u} (p := pY), ← hfac]
  exact (GrothendieckTopology.Point.ofIsCofiltered.fiberMk_map_comp.{u} (p := pY) rE
    (ebcBeta V₂ (g₂ * g₁))).symm

private def equivBaseChangeFiberIso :
    let Φ := (Scheme.pointSmallEtale xbar).map (forgetActionFunctor H X ρX) (ETop H X ρX)
    let Ψ := (Scheme.pointSmallEtale (xbar ≫ f)).map (forgetActionFunctor H Y ρY) (ETop H Y ρY)
    equivBaseChangeFunctor f hρ ⋙ Φ.fiber ≅ Ψ.fiber :=
  NatIso.ofComponents (fun V ↦
    { hom := ebcFiberTo f hρ xbar V, inv := ebcFiberInv f hρ xbar V
      hom_inv_id := ebcFiber_hom_inv f hρ xbar V
      inv_hom_id := ebcFiber_inv_hom f hρ xbar V })
    fun ψ ↦ ebcFiber_nat f hρ xbar ψ

end FiberIsoHelpers

private def muModEval (S : Scheme.{u}) (n : ℕ) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ S) :
    (Scheme.pointSmallEtale s).presheafFiber.obj (muModEtaleSheaf S n).obj ⟶
      ModuleCat.of (ZModULift.{u} n) (RootsOfUnityZMod Ω n) :=
  (Scheme.pointSmallEtale s).presheafFiberDesc
    (fun U u ↦ ModuleCat.ofHom (rootsOfUnityZModMap n
      ((Scheme.ΓSpecIso (.of Ω)).hom.hom.comp u.left.appTop.hom)))
    fun {U V} g u ↦ by
      ext α; refine cA Additive.ofMul <| Subtype.ext <| Units.ext ?_
      exact (cA (fun θ : Γ(V.left, ⊤) ⟶ Γ(Spec (.of Ω), ⊤) ↦
        (Scheme.ΓSpecIso (.of Ω)).hom.hom (θ.hom (α.toMul.1 : Γ(V.left, ⊤))))
        (Scheme.Hom.comp_appTop u.left g.left)).symm

private lemma muModEval_toPresheafFiber (S : Scheme.{u}) (n : ℕ) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) (U : S.Etale)
    (u : (Scheme.pointSmallEtale s).fiber.obj U) :
    (Scheme.pointSmallEtale s).toPresheafFiber U u (muModEtaleSheaf S n).obj ≫ muModEval S n s =
      ModuleCat.ofHom (rootsOfUnityZModMap n
        ((Scheme.ΓSpecIso (.of Ω)).hom.hom.comp u.left.appTop.hom)) :=
  (Scheme.pointSmallEtale s).toPresheafFiber_presheafFiberDesc _ _ U u

private lemma muModEval_surj_affine {S : Scheme.{u}} {n : ℕ} (hn : IsUnit (n : Γ(S, ⊤)))
    (hn0 : n ≠ 0) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (R₀ : CommRingCat.{u}) (f₁ : Spec R₀ ⟶ S) [IsOpenImmersion f₁]
    (sR : Spec (.of Ω) ⟶ Spec R₀) (hsR : sR ≫ f₁ = s) (ζ : RootsOfUnityZMod Ω n) :
    ∃ z, muModEval S n s z = ζ := by
  have : Etale f₁ := inferInstance
  let ψR := Spec.preimage sR; have hsR_eq : Spec.map ψR = sR := Spec.map_preimage sR
  have hnR : IsUnit (n : R₀) := by
    simpa only [map_natCast] using (hn.map f₁.appTop.hom).map (Scheme.ΓSpecIso R₀).hom.hom
  let B : Type u := standardTameCover R₀ (1 : R₀) n
  have : Algebra.Etale R₀ B := standardTameCover_etale isUnit_one hnR
  let ιB : R₀ ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap R₀ B)
  let q := Spec.map ιB
  have : Etale q :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  let U : S.Etale := Scheme.Etale.mk (q ≫ f₁)
  let wB : B := AdjoinRoot.root (Polynomial.X ^ n - Polynomial.C (1 : R₀))
  have hwB : wB ^ n = 1 := by
    have hrt : Polynomial.aeval wB (Polynomial.X ^ n - Polynomial.C (1 : R₀)) = 0 :=
      (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hrt
    exact hrt.trans (map_one _)
  let wU : Bˣ := ⟨wB, wB ^ (n - 1),
    by rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0), hwB],
    by rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0), hwB]⟩
  let zΩ : Ω := (ζ.toMul.1 : Ω)
  have hzΩ : zΩ ^ n = 1 := cA Units.val ((mem_rootsOfUnity n _).mp ζ.toMul.2)
  have hlc : Polynomial.eval₂ ψR.hom zΩ (Polynomial.X ^ n - Polynomial.C (1 : R₀)) = 0 := by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      map_one, hzΩ, sub_self]
  let ψB : CommRingCat.of B ⟶ CommRingCat.of Ω := CommRingCat.ofHom (AdjoinRoot.lift ψR.hom zΩ hlc)
  have hψB : ιB ≫ ψB = ψR := by ext _; exact AdjoinRoot.lift_of hlc
  let uL := Spec.map ψB
  let u : (Scheme.pointSmallEtale s).fiber.obj U :=
    Over.homMk uL (by
      change Spec.map ψB ≫ (q ≫ f₁) = s
      rw [← assoc, ← Spec.map_comp, hψB, hsR_eq, hsR])
  let uB : Γ(Spec (.of B), ⊤)ˣ := Units.map (Scheme.ΓSpecIso (.of B)).inv.hom.toMonoidHom wU
  have huB : uB ^ n = 1 := Units.ext <|
    (map_pow (Scheme.ΓSpecIso (.of B)).inv.hom wB n).symm.trans <|
      (cA _ hwB).trans (map_one _)
  let αU : RootsOfUnityZMod Γ(U.left, ⊤) n := Additive.ofMul ⟨uB, (mem_rootsOfUnity n uB).mpr huB⟩
  refine ⟨(Scheme.pointSmallEtale s).toPresheafFiber U u (muModEtaleSheaf S n).obj αU, ?_⟩
  have hev := cH (muModEval_toPresheafFiber S n s U u) αU
  refine hev.trans <| cA Additive.ofMul <| Subtype.ext <| Units.ext ?_
  have hSpecB : ψB ≫ (Scheme.ΓSpecIso (.of Ω)).inv = (Scheme.ΓSpecIso (.of B)).inv ≫ uL.appTop :=
    (cA Quiver.Hom.unop (ΓSpec.adjunction.counit.naturality ψB.op)).symm
  have hcomm : (Scheme.ΓSpecIso (.of B)).inv ≫ uL.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom = ψB :=
    (assoc ..).symm.trans <| (cA (· ≫ (Scheme.ΓSpecIso (.of Ω)).hom) hSpecB.symm).trans <|
      (assoc ..).trans <| (cA (ψB ≫ ·) (Scheme.ΓSpecIso (.of Ω)).inv_hom_id).trans (comp_id _)
  exact (cA (fun θ : CommRingCat.of B ⟶ CommRingCat.of Ω ↦ θ.hom wB) hcomm).trans
    (AdjoinRoot.lift_root hlc)

private lemma muModEval_surj (S : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤)))
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) :
    Function.Surjective (muModEval S n s) := by
  intro ζ
  let p0 : Spec (.of Ω) := ⟨⊥, inferInstance⟩
  have hnΩ : IsUnit (n : Ω) := by
    simpa only [map_natCast] using (hn.map s.appTop.hom).map (Scheme.ΓSpecIso (.of Ω)).hom.hom
  have hn0 : n ≠ 0 := fun h0 ↦ hnΩ.ne_zero (h0 ▸ Nat.cast_zero)
  let xS : S := s p0; let i := S.affineCover.idx xS
  let X₀ : Scheme.{u} := S.affineCover.X i; let f₀ : X₀ ⟶ S := S.affineCover.f i
  let R₀ : CommRingCat.{u} := Γ(X₀, ⊤); let f₁ : Spec R₀ ⟶ S := X₀.isoSpec.inv ≫ f₀
  have : IsOpenImmersion f₀ := inferInstance; have : IsOpenImmersion f₁ := inferInstance
  obtain ⟨x₀, hx₀⟩ := S.affineCover.covers xS
  have hrange : Set.range s ⊆ Set.range f₁ := by
    rintro _ ⟨y, rfl⟩; rw [Subsingleton.elim y p0]
    refine ⟨X₀.isoSpec.hom x₀, ?_⟩
    change f₀ ((X₀.isoSpec.hom ≫ X₀.isoSpec.inv) x₀) = xS; rw [X₀.isoSpec.hom_inv_id]; exact hx₀
  exact muModEval_surj_affine hn hn0 s R₀ f₁ (IsOpenImmersion.lift f₁ s hrange)
    (IsOpenImmersion.lift_fac f₁ s hrange) ζ

/-- **Roots-of-Unity Pullback Isomorphism**: whenever `n` is invertible on `Y` and `X`,
`muModEquivPullbackHom f hρ n : f^*(μ_{n, Y}) ⟶ μ_{n, X}` is an isomorphism. -/
theorem isIso_muModEquivPullbackHom (n : ℕ)
    (hnY : IsUnit (n : Γ(Y, ⊤))) (hnX : IsUnit (n : Γ(X, ⊤))) :
    IsIso (muModEquivPullbackHom f hρ n) := by
  let Λ := ZModULift.{u} n; let M := MMod.{u} n; let u := EBC f hρ
  let JY := ETop H Y ρY; let JX := ETop H X ρX
  let pb := u.sheafPullback M JY JX; let pf := u.sheafPushforwardContinuous M JY JX
  let adjM := u.sheafAdjunctionContinuous M JY JX
  let hF := coverPreserving_equivBaseChangeFunctor f hρ
  let μY := muModEquivSheaf H Y ρY n; let μX := muModEquivSheaf H X ρX n
  refine isIso_of_forall_equivStalk H X ρX Λ (muModEquivPullbackHom f hρ n) fun x ↦ ?_
  let Ω := SeparableClosure (X.residueField x)
  let xbar : Spec (.of Ω) ⟶ X := (SpecToEquivOfField Ω X).symm
    ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) Ω)⟩
  let Φ₀ := Scheme.pointSmallEtale xbar; let Ψ₀ := Scheme.pointSmallEtale (xbar ≫ f)
  let Φ := equivGeomPoint H X ρX x
  have : InitiallySmall.{u} (u ⋙ Φ.fiber).Elements := initiallySmall_comap_elements f hρ Φ
  let Ψ := Φ.comap u hF
  let FY := forgetActionFunctor H Y ρY; let FX := forgetActionFunctor H X ρX
  let Ψe := Ψ₀.map FY JY
  let eF : Ψ.fiber ≅ Ψe.fiber := equivBaseChangeFiberIso f hρ xbar
  let skyHom (A : M) (V : (ESite H Y ρY)ᵒᵖ) :
      (∏ᶜ fun _ : (Ψ.fiber.op.obj V).unop ↦ A) ⟶ (∏ᶜ fun _ : (Ψe.fiber.op.obj V).unop ↦ A) :=
    Pi.lift fun v ↦ Pi.π (fun _ : (Ψ.fiber.op.obj V).unop ↦ A) (eF.inv.app V.unop v)
  let skyInv (A : M) (V : (ESite H Y ρY)ᵒᵖ) :
      (∏ᶜ fun _ : (Ψe.fiber.op.obj V).unop ↦ A) ⟶ (∏ᶜ fun _ : (Ψ.fiber.op.obj V).unop ↦ A) :=
    Pi.lift fun w ↦ Pi.π (fun _ : (Ψe.fiber.op.obj V).unop ↦ A) (eF.hom.app V.unop w)
  have hskyHI (A V) : skyHom A V ≫ skyInv A V = 𝟙 _ := Pi.hom_ext _ _ fun w ↦ by
    dsimp only [skyHom, skyInv]
    rw [assoc, limit.lift_π, Fan.mk_π_app, limit.lift_π, Fan.mk_π_app, id_comp]
    exact cA (Pi.π _) (cH (eF.hom_inv_id_app V.unop) w)
  have hskyIH (A V) : skyInv A V ≫ skyHom A V = 𝟙 _ := Pi.hom_ext _ _ fun v ↦ by
    dsimp only [skyHom, skyInv]
    rw [assoc, limit.lift_π, Fan.mk_π_app, limit.lift_π, Fan.mk_π_app, id_comp]
    exact cA (Pi.π _) (cH (eF.inv_hom_id_app V.unop) v)
  have hskyNat (A) {V₁ V₂} (ψ : V₁ ⟶ V₂) :
      (Pi.lift fun w : (Ψ.fiber.op.obj V₂).unop ↦
        Pi.π (fun _ : (Ψ.fiber.op.obj V₁).unop ↦ A) (Ψ.fiber.map ψ.unop w)) ≫ skyHom A V₂ =
      skyHom A V₁ ≫ Pi.lift fun v : (Ψe.fiber.op.obj V₂).unop ↦
        Pi.π (fun _ : (Ψe.fiber.op.obj V₁).unop ↦ A) (Ψe.fiber.map ψ.unop v) :=
    Pi.hom_ext _ _ fun v ↦ by
      dsimp only [skyHom]
      rw [assoc, limit.lift_π, Fan.mk_π_app, assoc, limit.lift_π, Fan.mk_π_app,
        limit.lift_π, Fan.mk_π_app, limit.lift_π, Fan.mk_π_app]
      exact cA (Pi.π (fun _ : (Ψ.fiber.op.obj V₁).unop ↦ A))
        (cH (eF.inv.naturality ψ.unop) v).symm
  let eSky : Ψ.skyscraperSheafFunctor (A := M) ≅ Ψe.skyscraperSheafFunctor :=
    NatIso.ofComponents (fun A ↦ ObjectProperty.isoMk (Presheaf.IsSheaf JY) <|
      NatIso.ofComponents (fun V ↦ ⟨skyHom A V, skyInv A V, hskyHI A V, hskyIH A V⟩)
        (fun ψ ↦ hskyNat A ψ)) fun {A B} α ↦ sh_ext fun V ↦ Pi.hom_ext _ _ fun v ↦ by
      change (Limits.Pi.map (fun _ : (Ψ.fiber.op.obj V).unop ↦ α) ≫ skyHom B V) ≫
          Pi.π (fun _ : (Ψe.fiber.op.obj V).unop ↦ B) v =
        (skyHom A V ≫ Limits.Pi.map (fun _ : (Ψe.fiber.op.obj V).unop ↦ α)) ≫
          Pi.π (fun _ : (Ψe.fiber.op.obj V).unop ↦ B) v
      dsimp only [skyHom]
      rw [assoc, limit.lift_π, Fan.mk_π_app, Limits.Pi.map_π, assoc, Limits.Pi.map_π,
        limit.lift_π_assoc, Fan.mk_π_app]
  let adjΦ := Φ.skyscraperSheafAdjunction (A := M)
  let adjΨ := Ψ.skyscraperSheafAdjunction (A := M)
  let adjΨe := Ψe.skyscraperSheafAdjunction (A := M)
  let eFib : Ψe.sheafFiber (A := M) ≅ Ψ.sheafFiber :=
    (conjugateIsoEquiv adjΨ adjΨe).symm eSky
  let eSt : Ψ.sheafFiber (A := M) ≅ pb ⋙ Φ.sheafFiber := Φ.sheafFiberComapIso u hF M
  let iX₁ := Φ₀.presheafFiberMapObjIso FX JX μX.obj
  let iX₂ := Φ₀.presheafFiber.mapIso
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ (comp_id _).trans (id_comp _).symm :
      FX.op ⋙ μX.obj ≅ (muModEtaleSheaf X n).obj)
  let iY₁ := Ψ₀.presheafFiberMapObjIso FY JY μY.obj
  let iY₂ := Ψ₀.presheafFiber.mapIso
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ (comp_id _).trans (id_comp _).symm :
      FY.op ⋙ μY.obj ≅ (muModEtaleSheaf Y n).obj)
  let RΩ := ModuleCat.of Λ (RootsOfUnityZMod Ω n)
  let evX : Φ.sheafFiber.obj μX ⟶ RΩ := iX₁.hom ≫ iX₂.hom ≫ muModEval X n xbar
  let evY : Ψe.sheafFiber.obj μY ⟶ RΩ := iY₁.hom ≫ iY₂.hom ≫ muModEval Y n (xbar ≫ f)
  have hcomp : (eFib.hom.app μY ≫ eSt.hom.app μY ≫
      Φ.sheafFiber.map (muModEquivPullbackHom f hρ n)) ≫ evX = evY := by
    rw [assoc, assoc]
    have hL : adjΨe.homEquiv μY RΩ (eFib.hom.app μY ≫ eSt.hom.app μY ≫
        Φ.sheafFiber.map (muModEquivPullbackHom f hρ n) ≫ evX) =
        muModEquivPushforward f hρ n ≫ pf.map (adjΦ.homEquiv μX RΩ evX) ≫ eSky.hom.app RΩ := by
      have h1 : adjΨe.homEquiv μY (Ψ.sheafFiber.obj μY) (eFib.hom.app μY) =
          adjΨ.unit.app μY ≫ eSky.hom.app (Ψ.sheafFiber.obj μY) :=
        (adjΨe.homEquiv_unit ..).trans (unit_conjugateEquiv_symm adjΨ adjΨe eSky.hom μY).symm
      have h2 : adjΨ.homEquiv μY ((pb ⋙ Φ.sheafFiber).obj μY) (eSt.hom.app μY) =
          (adjM.comp adjΦ).unit.app μY :=
        (adjΨ.homEquiv_unit ..).trans <|
          (unit_conjugateEquiv_symm (adjM.comp adjΦ) adjΨ (𝟙 _) μY).symm.trans (comp_id _)
      have hmid : adjΨ.homEquiv μY RΩ (eSt.hom.app μY ≫
          Φ.sheafFiber.map (muModEquivPullbackHom f hρ n) ≫ evX) =
          muModEquivPushforward f hρ n ≫ pf.map (adjΦ.homEquiv μX RΩ evX) := by
        rw [adjΨ.homEquiv_naturality_right, h2]
        change (adjM.comp adjΦ).homEquiv μY RΩ
          (Φ.sheafFiber.map (muModEquivPullbackHom f hρ n) ≫ evX) = _
        rw [Adjunction.comp_homEquiv, Equiv.trans_apply, adjΦ.homEquiv_naturality_left,
          adjM.homEquiv_naturality_right,
          show adjM.homEquiv μY μX (muModEquivPullbackHom f hρ n) =
            muModEquivPushforward f hρ n from Equiv.apply_symm_apply _ _]
      rw [adjΨe.homEquiv_naturality_right, h1, assoc, ← eSky.hom.naturality,
        ← assoc (adjΨ.unit.app μY)]
      exact (cA (· ≫ eSky.hom.app RΩ) ((adjΨ.homEquiv_unit ..).symm.trans hmid)).trans (assoc ..)
    refine Ψ₀.presheafFiberMap_hom_ext FY JY fun W t ↦ ?_
    let v : Ψe.fiber.obj (FY.obj W) :=
      GrothendieckTopology.Point.ofIsCofiltered.fiberMk.{u}
        (p := Functor.Elements.π Ψ₀.fiber ⋙ FY) (U := Ψ₀.fiber.elementsMk W t) (𝟙 (FY.obj W))
    have hL' : Ψe.toPresheafFiber (FY.obj W) v μY.obj ≫ (eFib.hom.app μY ≫ eSt.hom.app μY ≫
        Φ.sheafFiber.map (muModEquivPullbackHom f hρ n) ≫ evX) =
        (adjΨe.homEquiv μY RΩ (eFib.hom.app μY ≫ eSt.hom.app μY ≫
          Φ.sheafFiber.map (muModEquivPullbackHom f hρ n) ≫ evX)).hom.app (op (FY.obj W)) ≫
          Pi.π _ v := by
      rw [← Ψe.skyscraperPresheafHomEquiv_app_π, ← Ψe.skyscraperSheafAdjunction_homEquiv_apply_hom]
      rfl
    have hR' : Ψe.toPresheafFiber (FY.obj W) v μY.obj ≫ evY =
        ModuleCat.ofHom (rootsOfUnityZModMap n
          ((Scheme.ΓSpecIso (.of Ω)).hom.hom.comp t.left.appTop.hom)) := by
      have hi1 := Ψ₀.toPresheafFiberMap_presheafFiberMapObjIso_hom FY JY μY.obj W t
      have hi2 : Ψ₀.toPresheafFiber W t (FY.op ⋙ μY.obj) ≫ iY₂.hom =
          Ψ₀.toPresheafFiber W t (muModEtaleSheaf Y n).obj :=
        (Ψ₀.toPresheafFiber_naturality _ W t).trans (id_comp _)
      exact (assoc ..).symm.trans <| (cA (· ≫ iY₂.hom ≫ muModEval Y n (xbar ≫ f)) hi1).trans <|
        (assoc ..).symm.trans <| (cA (· ≫ muModEval Y n (xbar ≫ f)) hi2).trans <|
          Ψ₀.toPresheafFiber_presheafFiberDesc _ _ W t
    refine (hL'.trans ?_).trans hR'.symm
    have happ : (adjΨe.homEquiv μY RΩ (eFib.hom.app μY ≫ eSt.hom.app μY ≫
        Φ.sheafFiber.map (muModEquivPullbackHom f hρ n) ≫ evX)).hom.app (op (FY.obj W)) ≫
          Pi.π (fun _ : (Ψe.fiber.op.obj (op (FY.obj W))).unop ↦ RΩ) v =
        (muModEquivPushforward f hρ n).hom.app (op (FY.obj W)) ≫
          ((adjΦ.homEquiv μX RΩ evX).hom.app (op (u.obj (FY.obj W))) ≫
            Pi.π (fun _ : (Φ.fiber.op.obj (op (u.obj (FY.obj W)))).unop ↦ RΩ)
              (eF.inv.app (FY.obj W) v)) :=
      (cA (fun τ ↦ τ.hom.app (op (FY.obj W)) ≫ Pi.π _ v) hL).trans <|
        (assoc ..).trans <| cA ((muModEquivPushforward f hρ n).hom.app (op (FY.obj W)) ≫ ·) <|
          (assoc ..).trans <| cA ((adjΦ.homEquiv μX RΩ evX).hom.app (op (u.obj (FY.obj W))) ≫ ·)
            (limit.lift_π (Fan.mk _ _) (.mk v))
    refine happ.trans ?_
    have hX' : ((adjΦ.homEquiv μX RΩ evX).hom.app (op (u.obj (FY.obj W)))) ≫
        Pi.π (fun _ : (Φ.fiber.op.obj (op (u.obj (FY.obj W)))).unop ↦ RΩ)
          (eF.inv.app (FY.obj W) v) =
        Φ.toPresheafFiber (u.obj (FY.obj W)) (eF.inv.app (FY.obj W) v) μX.obj ≫ evX := by
      let evX' : Φ.presheafFiber.obj μX.obj ⟶ RΩ := evX
      exact (cA (fun τ : μX.obj ⟶ Φ.skyscraperPresheaf RΩ ↦
          τ.app (op (u.obj (FY.obj W))) ≫
            Pi.π (fun _ : Φ.fiber.obj (u.obj (FY.obj W)) ↦ RΩ) (eF.inv.app (FY.obj W) v))
        (Φ.skyscraperSheafAdjunction_homEquiv_apply_hom evX')).trans
        (Φ.skyscraperPresheafHomEquiv_app_π evX' (u.obj (FY.obj W)) (eF.inv.app (FY.obj W) v))
    refine (cA ((muModEquivPushforward f hρ n).hom.app (op (FY.obj W)) ≫ ·) hX').trans ?_
    let U := (etaleBaseChange f).obj W
    let s : Φ₀.fiber.obj U :=
      Over.homMk (pullback.lift t.left xbar (Over.w t)) (pullback.lift_snd ..)
    have hinvV : eF.inv.app (FY.obj W) v =
        GrothendieckTopology.Point.ofIsCofiltered.fiberMk.{u}
          (p := Functor.Elements.π Φ₀.fiber ⋙ FX) (U := Φ₀.fiber.elementsMk U s)
          (𝟙 (FX.obj U)) := by
      refine (ebcFiberInv_mk f hρ xbar (FY.obj W) (Ψ₀.fiber.elementsMk W t) (𝟙 (FY.obj W))).trans ?_
      change GrothendieckTopology.Point.ofIsCofiltered.fiberMk.{u}
        (p := Functor.Elements.π Φ₀.fiber ⋙ FX) (U := Φ₀.fiber.elementsMk U s)
        (u.map (𝟙 (FY.obj W))) = _
      exact cA (GrothendieckTopology.Point.ofIsCofiltered.fiberMk.{u}
        (p := Functor.Elements.π Φ₀.fiber ⋙ FX) (U := Φ₀.fiber.elementsMk U s)) (u.map_id _)
    have hXev : Φ.toPresheafFiber (u.obj (FY.obj W)) (eF.inv.app (FY.obj W) v) μX.obj ≫ evX =
        ModuleCat.ofHom (rootsOfUnityZModMap n
          ((Scheme.ΓSpecIso (.of Ω)).hom.hom.comp s.left.appTop.hom)) := by
      refine (cA (fun z ↦ Φ.toPresheafFiber (u.obj (FY.obj W)) z μX.obj ≫ evX) hinvV).trans ?_
      have hi1 := Φ₀.toPresheafFiberMap_presheafFiberMapObjIso_hom FX JX μX.obj U s
      have hi2 : Φ₀.toPresheafFiber U s (FX.op ⋙ μX.obj) ≫ iX₂.hom =
          Φ₀.toPresheafFiber U s (muModEtaleSheaf X n).obj :=
        (Φ₀.toPresheafFiber_naturality _ U s).trans (id_comp _)
      exact (assoc ..).symm.trans <| (cA (· ≫ iX₂.hom ≫ muModEval X n xbar) hi1).trans <|
        (assoc ..).symm.trans <| (cA (· ≫ muModEval X n xbar) hi2).trans <|
          muModEval_toPresheafFiber X n xbar U s
    refine (cA ((muModEquivPushforward f hρ n).hom.app (op (FY.obj W)) ≫ ·) hXev).trans ?_
    refine ModuleCat.hom_ext <| LinearMap.ext fun (α : RootsOfUnityZMod Γ(W.left, ⊤) n) ↦
      cA Additive.ofMul <| Subtype.ext <| Units.ext <|
      cA (fun θ : Γ(W.left, ⊤) ⟶ Γ(Spec (.of Ω), ⊤) ↦
        (Scheme.ΓSpecIso (.of Ω)).hom.hom (θ.hom (α.toMul.1 : Γ(W.left, ⊤)))) <|
      (Scheme.Hom.comp_appTop s.left (pullback.fst W.hom f)).symm.trans <|
        cA Scheme.Hom.appTop (pullback.lift_fst ..)
  have hnΩ : IsUnit (n : Ω) := by
    simpa only [map_natCast] using (hnX.map xbar.appTop.hom).map (Scheme.ΓSpecIso (.of Ω)).hom.hom
  have : NeZero n := ⟨fun h0 ↦ hnΩ.ne_zero (h0 ▸ Nat.cast_zero)⟩
  let eSelfY : (Ψe.sheafFiber (A := M)).obj μY ≅ ModuleCat.of Λ Λ :=
    iY₁ ≪≫ iY₂ ≪≫ etaleStalkMuModEtaleSheafIsoSelf Y n hnY (xbar ≫ f)
  let eSelfX : (Φ.sheafFiber (A := M)).obj μX ≅ ModuleCat.of Λ Λ :=
    iX₁ ≪≫ iX₂ ≪≫ etaleStalkMuModEtaleSheafIsoSelf X n hnX xbar
  let eSelfC : RΩ ≅ ModuleCat.of Λ Λ := (rootsOfUnityZModLinearEquivSelf n hnΩ).symm.toModuleIso
  let : Fintype ((Ψe.sheafFiber (A := M)).obj μY) :=
    Fintype.ofEquiv Λ eSelfY.toLinearEquiv.symm.toEquiv
  let : Fintype ((Φ.sheafFiber (A := M)).obj μX) :=
    Fintype.ofEquiv Λ eSelfX.toLinearEquiv.symm.toEquiv
  let : Fintype RΩ := Fintype.ofEquiv Λ eSelfC.toLinearEquiv.symm.toEquiv
  have hSurjY : Function.Surjective evY :=
    (muModEval_surj Y n hnY (xbar ≫ f)).comp
      (((ConcreteCategory.isIso_iff_bijective (iY₁.hom ≫ iY₂.hom)).mp inferInstance).2)
  let θ := eFib.hom.app μY ≫ eSt.hom.app μY ≫ Φ.sheafFiber.map (muModEquivPullbackHom f hρ n)
  have hSurjX : Function.Surjective evX := fun c ↦
    let ⟨a, ha⟩ := hSurjY c
    ⟨θ a, (ConcreteCategory.comp_apply θ evX a).symm.trans ((cH hcomp a).trans ha)⟩
  have hEvY : IsIso evY := (ConcreteCategory.isIso_iff_bijective evY).mpr <|
    (Fintype.bijective_iff_surjective_and_card evY).mpr ⟨hSurjY,
      (Fintype.card_congr eSelfY.toLinearEquiv.toEquiv).trans
        (Fintype.card_congr eSelfC.toLinearEquiv.toEquiv).symm⟩
  have hEvX : IsIso evX := (ConcreteCategory.isIso_iff_bijective evX).mpr <|
    (Fintype.bijective_iff_surjective_and_card evX).mpr ⟨hSurjX,
      (Fintype.card_congr eSelfX.toLinearEquiv.toEquiv).trans
        (Fintype.card_congr eSelfC.toLinearEquiv.toEquiv).symm⟩
  have hIsoComp : IsIso (θ ≫ evX) := hcomp.symm ▸ hEvY
  have h0 : IsIso θ := @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hEvX hIsoComp
  have h1 : IsIso (eSt.hom.app μY ≫ Φ.sheafFiber.map (muModEquivPullbackHom f hρ n)) :=
    @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ (eFib.app μY).isIso_hom h0
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ (eSt.app μY).isIso_hom h1

/-- Exposed Tate-twist pullback morphism `f^*(μ_{n, Y}^{⊗ k}) ⟶ μ_{n, X}^{⊗ k}`. -/
@[expose] def tateTwistPullbackHom (n : ℕ) :
    ∀ k : ℕ, ((equivBaseChangeFunctor f hρ).sheafPullback (ModuleCat.{u} (ZModULift.{u} n))
      (equivEtaleTopology H Y ρY) (equivEtaleTopology H X ρX)).obj
        (tateTwistEquivSheaf H Y ρY n k) ⟶ tateTwistEquivSheaf H X ρX n k
  | 0 => η ((equivBaseChangeFunctor f hρ).sheafPullback (ModuleCat.{u} (ZModULift.{u} n))
      (equivEtaleTopology H Y ρY) (equivEtaleTopology H X ρX))
  | k + 1 => δ ((equivBaseChangeFunctor f hρ).sheafPullback (ModuleCat.{u} (ZModULift.{u} n))
      (equivEtaleTopology H Y ρY) (equivEtaleTopology H X ρX)) _ _ ≫
      (tateTwistPullbackHom n k ⊗ₘ muModEquivPullbackHom f hρ n)

@[simp] theorem tateTwistPullbackHom_zero (n : ℕ) :
    tateTwistPullbackHom f hρ n 0 =
      η ((equivBaseChangeFunctor f hρ).sheafPullback (ModuleCat.{u} (ZModULift.{u} n))
        (equivEtaleTopology H Y ρY) (equivEtaleTopology H X ρX)) := rfl

@[simp] theorem tateTwistPullbackHom_succ (n k : ℕ) :
    tateTwistPullbackHom f hρ n (k + 1) =
      δ ((equivBaseChangeFunctor f hρ).sheafPullback (ModuleCat.{u} (ZModULift.{u} n))
        (equivEtaleTopology H Y ρY) (equivEtaleTopology H X ρX)) _ _ ≫
        (tateTwistPullbackHom f hρ n k ⊗ₘ muModEquivPullbackHom f hρ n) := rfl

/-- **Tate-Twist Pullback Isomorphism**: `f^*(μ_{n, Y}^{⊗ k}) ≅ μ_{n, X}^{⊗ k}` whenever `n` is
invertible on `Y` and `X`. -/
theorem isIso_tateTwistPullbackHom (n : ℕ)
    (hnY : IsUnit (n : Γ(Y, ⊤))) (hnX : IsUnit (n : Γ(X, ⊤))) :
    ∀ k : ℕ, IsIso (tateTwistPullbackHom f hρ n k)
  | 0 => isIso_η_equivBaseChange_sheafPullback_mod (ZModULift.{u} n) f hρ
  | k + 1 =>
    have := isIso_δ_equivBaseChange_sheafPullback_mod f hρ (ZModULift.{u} n)
      (tateTwistEquivSheaf H Y ρY n k) (muModEquivSheaf H Y ρY n)
    have := isIso_tateTwistPullbackHom n hnY hnX k
    have := isIso_muModEquivPullbackHom f hρ n hnY hnX
    IsIso.comp_isIso

/-! ### 3. Equivariant Tate-Cohomology Pullback -/

/-- Exposed equivariant Tate-cohomology pullback `H^p_H(Y, μ_n^{⊗ k}) →+ H^p_H(X, μ_n^{⊗ k})`. -/
@[expose] def equivTatePullbackHom (n p k : ℕ) :
    EquivTateCohom H Y ρY n p k →+ EquivTateCohom H X ρX n p k where
  toFun α :=
    ((Ext.mk₀ (inv (η ((equivBaseChangeFunctor f hρ).sheafPullback (ModuleCat.{u} (ZModULift.{u} n))
      (equivEtaleTopology H Y ρY) (equivEtaleTopology H X ρX))))).comp
      (α.mapExactFunctor ((equivBaseChangeFunctor f hρ).sheafPullback
        (ModuleCat.{u} (ZModULift.{u} n)) (equivEtaleTopology H Y ρY) (equivEtaleTopology H X ρX)))
      (zero_add p)).comp (Ext.mk₀ (tateTwistPullbackHom f hρ n k)) (add_zero p)
  map_zero' := by rw [Ext.mapExactFunctor_zero, Ext.comp_zero, Ext.zero_comp]
  map_add' _ _ := by rw [Ext.mapExactFunctor_add, Ext.comp_add, Ext.add_comp]

/-- Vanishing of `equivTatePullbackHom` implies vanishing of the raw exact-functor pullback `f^* α`
whenever `n` is invertible on `Y` and `X`. -/
theorem mapExactFunctor_eq_zero_of_equivTatePullbackHom_eq_zero (n p k : ℕ)
    (hnY : IsUnit (n : Γ(Y, ⊤))) (hnX : IsUnit (n : Γ(X, ⊤)))
    (α : EquivTateCohom H Y ρY n p k)
    (h0 : equivTatePullbackHom f hρ n p k α = 0) :
    α.mapExactFunctor ((equivBaseChangeFunctor f hρ).sheafPullback (ModuleCat.{u} (ZModULift.{u} n))
      (equivEtaleTopology H Y ρY) (equivEtaleTopology H X ρX)) = 0 := by
  let pb := (EBC f hρ).sheafPullback (MMod.{u} n) (ETop H Y ρY) (ETop H X ρX)
  have : IsIso (tateTwistPullbackHom f hρ n k) := isIso_tateTwistPullbackHom f hρ n hnY hnX k
  have h1 : ((Ext.mk₀ (η pb)).comp
      (equivTatePullbackHom f hρ n p k α) (zero_add p)).comp
      (Ext.mk₀ (inv (tateTwistPullbackHom f hρ n k))) (add_zero p) = 0 := by
    rw [h0, Ext.comp_zero, Ext.zero_comp]
  rw [← h1]
  change α.mapExactFunctor pb = ((Ext.mk₀ (η pb)).comp
    (((Ext.mk₀ (inv (η pb))).comp (α.mapExactFunctor pb) (zero_add p)).comp
      (Ext.mk₀ (tateTwistPullbackHom f hρ n k)) (add_zero p)) (zero_add p)).comp
    (Ext.mk₀ (inv (tateTwistPullbackHom f hρ n k))) (add_zero p)
  rw [← Ext.comp_assoc (Ext.mk₀ (η pb)) _ (Ext.mk₀ (tateTwistPullbackHom f hρ n k))
      (zero_add p) (add_zero p) (by omega),
    ← Ext.comp_assoc (Ext.mk₀ (η pb)) (Ext.mk₀ (inv (η pb))) (α.mapExactFunctor pb)
      (zero_add 0) (zero_add p) (zero_add p),
    Ext.mk₀_comp_mk₀, IsIso.hom_inv_id, Ext.mk₀_id_comp,
    Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ (tateTwistPullbackHom f hρ n k)),
    Ext.mk₀_comp_mk₀, IsIso.hom_inv_id, Ext.comp_mk₀_id]

end PullbackMonoidal

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivTatePullback
