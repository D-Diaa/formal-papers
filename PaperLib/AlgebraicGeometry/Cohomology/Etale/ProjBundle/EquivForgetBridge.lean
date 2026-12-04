/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivLeraySpec

/-!
# Equivariant Action-Forgetting Monoidal Bridge and Cohomology Compatibility

Following A. Grothendieck (SGA 4, Exposés VII–VIII; *La théorie des classes de Chern*, 1958),
P. Deligne (SGA 4½, 1977), and C. Soulé (*Invent. Math.* **55**, 1979), we establish strong
monoidality of the action-forgetting functor `equivSheafForget`, prove compatibility of
`equivModForgetAbTateIso` with tensor powers and pushforwards, and relate equivariant first Chern
classes and Kummer connecting homomorphisms to their non-equivariant étale counterparts. All proofs
use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.MonoidalCategory
  Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal CategoryTheory.Abelian
  CategoryTheory.Triangulated CategoryTheory.Pretriangulated Opposite AlgebraicGeometry Scheme
  TopologicalSpace TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleTopos
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EtaleYonedaCup
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.DerivedPlusAdj
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.AcyclicDerivedComp
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleBaseChange
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivProjAction
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivTateRing
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivLerayHirsch
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivLeraySpec
open scoped TensorProduct ZeroObject PaperLib

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivForgetBridge

universe u

private abbrev Ab := AddCommGrpCat.{u}
private abbrev S2P := @sheafToPresheaf
private abbrev ETop := @equivEtaleTopology

/-! ### 1. Strong Monoidality of `equivSheafForget`, Tate-Twist Bridge, and Action Forgetting -/

section EquivForgetBridge

private abbrev MMod (n : ℕ) := ModuleCat.{u} (ZModLift.{u} n)
private abbrev ZU : Ab.{u} := AddCommGrpCat.of (ULift.{u} ℤ)

private lemma ab_ext {A B : Ab.{u}} {f g : A ⟶ B} (h : ∀ x, f.hom x = g.hom x) : f = g :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext h)

private lemma sh_ext {C A : Type*} [Category* C] [Category* A] {J : GrothendieckTopology C}
    {F G : Sheaf J A} {f g : F ⟶ G} (h : ∀ V, f.hom.app V = g.hom.app V) : f = g :=
  ObjectProperty.hom_ext _ <| NatTrans.ext <| funext h

section MonoidalForget

variable (H : Type u) [Group H] (X : Scheme.{u}) (ρ : H →* Aut X) (Λ : Type u) [CommRing Λ]

/-- Canonical lax-monoidal structure on `equivSheafForget H X ρ (ModuleCat.{u} Λ)`. -/
@[expose, instance_reducible]
def equivSheafForgetLaxMonoidal :
    (equivSheafForget H X ρ (ModuleCat.{u} Λ)).LaxMonoidal :=
  let J := X.smallEtaleTopology; let K := equivEtaleTopology H X ρ; let M := ModuleCat.{u} Λ
  let u := forgetActionFunctor H X ρ
  let pf := equivSheafForget H X ρ M
  let F : EquivModSheaf H X ρ Λ ⥤ Sheaf J M :=
    sheafToPresheaf K M ⋙ ((Functor.whiskeringLeft _ _ _).obj u.op) ⋙ presheafToSheaf J M
  let i : F ≅ pf := NatIso.ofComponents (fun G ↦ @asIso _ _ _ _ ((sheafificationAdjunction J
    M).counit.app (pf.obj G)) (isIso_sheafificationAdjunction_counit _)) fun f ↦
    (sheafificationAdjunction J M).counit.naturality (pf.map f)
  { ε := ε F ≫ i.hom.app (𝟙_ _)
    μ := fun A B ↦ (i.inv.app A ⊗ₘ i.inv.app B) ≫ μ F A B ≫ i.hom.app (A ⊗ B)
    μ_natural_left := fun f Z ↦ by
      rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, i.inv.naturality, id_comp,
        ← comp_id (i.inv.app Z), ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
        μ_natural_left_assoc, comp_id, assoc, assoc, i.hom.naturality]
    μ_natural_right := fun Z g ↦ by
      rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, i.inv.naturality, id_comp,
        ← comp_id (i.inv.app Z), ← tensorHom_comp_tensorHom_assoc, id_tensorHom,
        μ_natural_right_assoc, comp_id, assoc, assoc, i.hom.naturality]
    associativity := fun A B C ↦ by
      simp only [comp_whiskerRight, whiskerLeft_comp, assoc]
      let iA := i.inv.app A; let iB := i.inv.app B; let iC := i.inv.app C
      have hL : ((iA ⊗ₘ iB) ▷ pf.obj C) ≫ (μ F A B ▷ pf.obj C) ≫
          (i.hom.app (A ⊗ B) ▷ pf.obj C) ≫ (i.inv.app (A ⊗ B) ⊗ₘ iC) =
          ((iA ⊗ₘ iB) ⊗ₘ iC) ≫ (μ F A B ▷ F.obj C) := by
        rw [← tensorHom_id (i.hom.app _), tensorHom_comp_tensorHom, Iso.hom_inv_id_app, id_comp,
          ← tensorHom_id (iA ⊗ₘ iB), ← tensorHom_id (μ F A B), tensorHom_comp_tensorHom, comp_id,
          id_comp, tensorHom_comp_tensorHom, id_comp, ← tensorHom_id (μ F A B),
          tensorHom_comp_tensorHom, comp_id]
      have hR : (pf.obj A ◁ (iB ⊗ₘ iC)) ≫ (pf.obj A ◁ μ F B C) ≫
          (pf.obj A ◁ i.hom.app (B ⊗ C)) ≫ (iA ⊗ₘ i.inv.app (B ⊗ C)) =
          (iA ⊗ₘ (iB ⊗ₘ iC)) ≫ (F.obj A ◁ μ F B C) := by
        rw [← id_tensorHom _ (i.hom.app _), tensorHom_comp_tensorHom, Iso.hom_inv_id_app, id_comp,
          ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, comp_id, id_comp,
          tensorHom_comp_tensorHom, id_comp, ← id_tensorHom, tensorHom_comp_tensorHom, comp_id]
      rw [reassoc_of% hL, ← i.hom.naturality, Functor.LaxMonoidal.associativity_assoc F A B C,
        reassoc_of% hR, associator_naturality_assoc]
    left_unitality := fun A ↦ by
      simp only [assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app,
        comp_id, id_comp]
      rw [← i.hom.naturality, ← id_comp (ε F), ← comp_id (i.inv.app A),
        ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
        ← Functor.LaxMonoidal.left_unitality_assoc F, id_tensorHom, leftUnitor_naturality_assoc,
        Iso.inv_hom_id_app, comp_id]
    right_unitality := fun A ↦ by
      simp only [assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app,
        comp_id, id_comp]
      rw [← i.hom.naturality, ← id_comp (ε F), ← comp_id (i.inv.app A),
        ← tensorHom_comp_tensorHom_assoc, id_tensorHom,
        ← Functor.LaxMonoidal.right_unitality_assoc F, tensorHom_id, rightUnitor_naturality_assoc,
        Iso.inv_hom_id_app, comp_id] }

private lemma equivSheafForget_ε_hom :
    let _ : (equivSheafForget H X ρ (ModuleCat.{u} Λ)).LaxMonoidal :=
      equivSheafForgetLaxMonoidal H X ρ Λ
    let _ : (S2P X.smallEtaleTopology (ModuleCat.{u} Λ)).LaxMonoidal :=
      (sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
    ε (S2P X.smallEtaleTopology (ModuleCat.{u} Λ)) ≫
        (ε (equivSheafForget H X ρ (ModuleCat.{u} Λ))).hom =
      Functor.whiskerLeft (forgetActionFunctor H X ρ).op
        (ε (S2P (ETop H X ρ) (ModuleCat.{u} Λ))) := by
  let _ : (equivSheafForget H X ρ (ModuleCat.{u} Λ)).LaxMonoidal :=
    equivSheafForgetLaxMonoidal H X ρ Λ
  let _ : (S2P X.smallEtaleTopology (ModuleCat.{u} Λ)).LaxMonoidal :=
    (sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
  let J := X.smallEtaleTopology; let K := ETop H X ρ; let M := ModuleCat.{u} Λ
  let LJ := presheafToSheaf J M; let pf := equivSheafForget H X ρ M
  let adjJ := sheafificationAdjunction J M
  let φ : 𝟙_ (X.Etaleᵒᵖ ⥤ M) ⟶ (pf.obj (𝟙_ _)).obj :=
    Functor.whiskerLeft (forgetActionFunctor H X ρ).op (ε (S2P K M))
  have h1 : η LJ ≫ ((ε LJ ≫ LJ.map (𝟙 _)) ≫ LJ.map φ ≫ adjJ.counit.app (pf.obj (𝟙_ _))) =
      LJ.map φ ≫ adjJ.counit.app (pf.obj (𝟙_ _)) := by
    rw [LJ.map_id, comp_id, ← assoc, ← assoc, η_ε LJ, id_comp]
  change (toSheafify J _ ≫ (η LJ).hom) ≫
    (((ε LJ ≫ LJ.map (𝟙 _)) ≫ LJ.map φ ≫ adjJ.counit.app (pf.obj (𝟙_ _)))).hom = φ
  rw [assoc]
  change toSheafify J _ ≫ (S2P J M).map
    (η LJ ≫ ((ε LJ ≫ LJ.map (𝟙 _)) ≫ LJ.map φ ≫ adjJ.counit.app (pf.obj (𝟙_ _)))) = φ
  rw [h1]
  change toSheafify J _ ≫ (LJ.map φ).hom ≫ (adjJ.counit.app (pf.obj (𝟙_ _))).hom = φ
  rw [← assoc, ← toSheafify_naturality J φ, assoc]
  exact (congrArg (φ ≫ ·) (adjJ.right_triangle_components (pf.obj (𝟙_ _)))).trans (comp_id φ)

private lemma equivSheafForget_μ_hom (F G : EquivModSheaf H X ρ Λ) :
    let _ : (equivSheafForget H X ρ (ModuleCat.{u} Λ)).LaxMonoidal :=
      equivSheafForgetLaxMonoidal H X ρ Λ
    let _ : (S2P X.smallEtaleTopology (ModuleCat.{u} Λ)).LaxMonoidal :=
      (sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
    μ (S2P X.smallEtaleTopology (ModuleCat.{u} Λ))
        ((equivSheafForget H X ρ (ModuleCat.{u} Λ)).obj F)
        ((equivSheafForget H X ρ (ModuleCat.{u} Λ)).obj G) ≫
        (μ (equivSheafForget H X ρ (ModuleCat.{u} Λ)) F G).hom =
      Functor.whiskerLeft (forgetActionFunctor H X ρ).op
        (μ (S2P (ETop H X ρ) (ModuleCat.{u} Λ)) F G) := by
  let _ : (equivSheafForget H X ρ (ModuleCat.{u} Λ)).LaxMonoidal :=
    equivSheafForgetLaxMonoidal H X ρ Λ
  let _ : (S2P X.smallEtaleTopology (ModuleCat.{u} Λ)).LaxMonoidal :=
    (sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
  let J := X.smallEtaleTopology; let K := ETop H X ρ; let M := ModuleCat.{u} Λ
  let LJ := presheafToSheaf J M; let adjJ := sheafificationAdjunction J M
  let pf := equivSheafForget H X ρ M
  let c (A : EquivModSheaf H X ρ Λ) := @asIso _ _ _ _ (adjJ.counit.app (pf.obj A))
    (isIso_sheafificationAdjunction_counit _)
  let φ : (pf.obj F).obj ⊗ (pf.obj G).obj ⟶ (pf.obj (F ⊗ G)).obj :=
    Functor.whiskerLeft (forgetActionFunctor H X ρ).op (μ (S2P K M) F G)
  let lhs := δ LJ ((S2P J M).obj (pf.obj F)) ((S2P J M).obj (pf.obj G)) ≫
    ((c F).hom ⊗ₘ (c G).hom)
  let rhs := ((c F).inv ⊗ₘ (c G).inv) ≫
    ((μ LJ ((S2P J M).obj (pf.obj F)) ((S2P J M).obj (pf.obj G)) ≫ LJ.map (𝟙 _)) ≫
      LJ.map φ) ≫ adjJ.counit.app (pf.obj (F ⊗ G))
  have h1 : lhs ≫ rhs = LJ.map φ ≫ adjJ.counit.app (pf.obj (F ⊗ G)) := by
    dsimp only [lhs, rhs]
    rw [LJ.map_id, comp_id, assoc, ← assoc ((c F).hom ⊗ₘ (c G).hom), tensorHom_comp_tensorHom,
      (c F).hom_inv_id, (c G).hom_inv_id, id_tensorHom_id, id_comp, assoc, δ_μ_assoc LJ]
  change (toSheafify J _ ≫ lhs.hom) ≫ rhs.hom = φ; rw [assoc]
  change toSheafify J _ ≫ (S2P J M).map (lhs ≫ rhs) = φ; rw [h1]
  change toSheafify J _ ≫ (LJ.map φ).hom ≫ (adjJ.counit.app (pf.obj (F ⊗ G))).hom = φ
  rw [← assoc, ← toSheafify_naturality J φ, assoc]
  exact (congrArg (φ ≫ ·) (adjJ.right_triangle_components (pf.obj (F ⊗ G)))).trans (comp_id φ)

private lemma isIso_forget_of_whisker {F₁ : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)}
    {G₂ : EquivModSheaf H X ρ Λ}
    (f : F₁ ⟶ (equivSheafForget H X ρ (ModuleCat.{u} Λ)).obj G₂)
    (Q₁ : (EquivEtaleSite H X ρ)ᵒᵖ ⥤ ModuleCat.{u} Λ)
    (α : (forgetActionFunctor H X ρ).op ⋙ Q₁ ⟶ F₁.obj) (β : Q₁ ⟶ G₂.obj)
    (heq : α ≫ f.hom = Functor.whiskerLeft (forgetActionFunctor H X ρ).op β)
    (hα : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X),
      IsIso ((Scheme.pointSmallEtale s).presheafFiber.map α))
    (hβ : ∀ Ψ : GrothendieckTopology.Point.{u} (ETop H X ρ), IsIso (Ψ.presheafFiber.map β)) :
    IsIso f := by
  let u := forgetActionFunctor H X ρ; let K := ETop H X ρ
  refine isIso_of_forall_isIso_etaleStalk f fun Ω _ _ s ↦ ?_
  let Φ := Scheme.pointSmallEtale s
  have hm : Φ.presheafFiber.map α ≫ Φ.sheafFiber.map f =
      Φ.presheafFiber.map (Functor.whiskerLeft u.op β) :=
    (Φ.presheafFiber.map_comp α f.hom).symm.trans (congrArg Φ.presheafFiber.map heq)
  have _ := hβ (Φ.map u K); have h1 := hα Ω s
  let e := Φ.presheafFiberMapIso u K (ModuleCat.{u} Λ)
  have hR : IsIso (Φ.presheafFiber.map (Functor.whiskerLeft u.op β)) :=
    have : IsIso (e.hom.app _ ≫ Φ.presheafFiber.map (Functor.whiskerLeft u.op β)) :=
      e.hom.naturality β ▸ inferInstance
    IsIso.of_isIso_comp_left (e.hom.app _) _
  have h2 : IsIso (Φ.presheafFiber.map α ≫ Φ.sheafFiber.map f) := hm ▸ hR
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h1 h2

/-- The lax unit morphism `ε` of `equivSheafForget` on `ModuleCat Λ` is an isomorphism. -/
theorem isIso_ε_equivSheafForget_mod :
    let _ : (equivSheafForget H X ρ (ModuleCat.{u} Λ)).LaxMonoidal :=
      equivSheafForgetLaxMonoidal H X ρ Λ
    IsIso (ε (equivSheafForget H X ρ (ModuleCat.{u} Λ))) :=
  let _ : (equivSheafForget H X ρ (ModuleCat.{u} Λ)).LaxMonoidal :=
    equivSheafForgetLaxMonoidal H X ρ Λ
  let _ : (S2P X.smallEtaleTopology (ModuleCat.{u} Λ)).LaxMonoidal :=
    (sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
  have hεEt (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
      IsIso ((Scheme.pointSmallEtale s).presheafFiber.map
        (ε (S2P X.smallEtaleTopology (ModuleCat.{u} Λ)))) := by
    let Φ := Scheme.pointSmallEtale s
    let L := presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)
    have hη : IsIso (Φ.sheafFiber.map (η L)) := inferInstance
    rw [show Φ.presheafFiber.map (ε (S2P X.smallEtaleTopology (ModuleCat.{u} Λ))) =
        (Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).inv.app _ ≫
          Φ.sheafFiber.map (η L) from Φ.presheafFiber.map_comp _ _]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hη
  have hεEq (Ψ : GrothendieckTopology.Point.{u} (ETop H X ρ)) :
      IsIso (Ψ.presheafFiber.map (ε (S2P (ETop H X ρ) (ModuleCat.{u} Λ)))) := by
    let L := presheafToSheaf (ETop H X ρ) (ModuleCat.{u} Λ)
    have hη : IsIso (Ψ.sheafFiber.map (η L)) := inferInstance
    rw [show Ψ.presheafFiber.map (ε (S2P (ETop H X ρ) (ModuleCat.{u} Λ))) =
        (Ψ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).inv.app _ ≫
          Ψ.sheafFiber.map (η L) from Ψ.presheafFiber.map_comp _ _]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hη
  isIso_forget_of_whisker H X ρ Λ (ε (equivSheafForget H X ρ _))
    (𝟙_ ((EquivEtaleSite H X ρ)ᵒᵖ ⥤ ModuleCat.{u} Λ))
    (ε (S2P X.smallEtaleTopology (ModuleCat.{u} Λ)))
    (ε (S2P (ETop H X ρ) (ModuleCat.{u} Λ)))
    (equivSheafForget_ε_hom H X ρ Λ) hεEt hεEq

/-- The lax tensor morphism `μ` of `equivSheafForget` on `ModuleCat Λ` is an isomorphism. -/
theorem isIso_μ_equivSheafForget_mod (F G : EquivModSheaf H X ρ Λ) :
    let _ : (equivSheafForget H X ρ (ModuleCat.{u} Λ)).LaxMonoidal :=
      equivSheafForgetLaxMonoidal H X ρ Λ
    IsIso (μ (equivSheafForget H X ρ (ModuleCat.{u} Λ)) F G) :=
  let _ : (equivSheafForget H X ρ (ModuleCat.{u} Λ)).LaxMonoidal :=
    equivSheafForgetLaxMonoidal H X ρ Λ
  let _ : (S2P X.smallEtaleTopology (ModuleCat.{u} Λ)).LaxMonoidal :=
    (sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
  let F' := (equivSheafForget H X ρ (ModuleCat.{u} Λ)).obj F
  let G' := (equivSheafForget H X ρ (ModuleCat.{u} Λ)).obj G
  have hμEt (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
      IsIso ((Scheme.pointSmallEtale s).presheafFiber.map
        (μ (S2P X.smallEtaleTopology (ModuleCat.{u} Λ)) F' G')) := by
    let Φ := Scheme.pointSmallEtale s; let M := ModuleCat.{u} Λ
    let adj := sheafificationAdjunction X.smallEtaleTopology M
    let L := presheafToSheaf X.smallEtaleTopology M
    let d := δ L F'.obj G'.obj ≫ (adj.counit.app F' ⊗ₘ adj.counit.app G')
    have hδ : IsIso (Φ.sheafFiber.map d) := inferInstance
    rw [show Φ.presheafFiber.map (μ (S2P X.smallEtaleTopology M) F' G') =
        (Φ.presheafToSheafCompSheafFiberIso M).inv.app (F'.obj ⊗ G'.obj) ≫
          Φ.sheafFiber.map d from Φ.presheafFiber.map_comp _ _]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hδ
  have hμEq (Ψ : GrothendieckTopology.Point.{u} (ETop H X ρ)) :
      IsIso (Ψ.presheafFiber.map (μ (S2P (ETop H X ρ) (ModuleCat.{u} Λ)) F G)) := by
    let M := ModuleCat.{u} Λ; let adj := sheafificationAdjunction (ETop H X ρ) M
    let L := presheafToSheaf (ETop H X ρ) M
    let d := δ L F.obj G.obj ≫ (adj.counit.app F ⊗ₘ adj.counit.app G)
    have hδ : IsIso (Ψ.sheafFiber.map d) := inferInstance
    rw [show Ψ.presheafFiber.map (μ (S2P (ETop H X ρ) M) F G) =
        (Ψ.presheafToSheafCompSheafFiberIso M).inv.app (F.obj ⊗ G.obj) ≫
          Ψ.sheafFiber.map d from Ψ.presheafFiber.map_comp _ _]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hδ
  isIso_forget_of_whisker H X ρ Λ (μ (equivSheafForget H X ρ _) F G) (F.obj ⊗ G.obj)
    (μ (S2P X.smallEtaleTopology (ModuleCat.{u} Λ)) F' G')
    (μ (S2P (ETop H X ρ) (ModuleCat.{u} Λ)) F G)
    (equivSheafForget_μ_hom H X ρ Λ F G) hμEt hμEq

/-- Strong monoidal structure on `equivSheafForget H X ρ (ModuleCat.{u} Λ)`. -/
instance monoidalEquivSheafForgetMod :
    (equivSheafForget H X ρ (ModuleCat.{u} Λ)).Monoidal :=
  let _ : (equivSheafForget H X ρ (ModuleCat.{u} Λ)).LaxMonoidal :=
    equivSheafForgetLaxMonoidal H X ρ Λ
  have _ := isIso_ε_equivSheafForget_mod H X ρ Λ
  have _ := isIso_μ_equivSheafForget_mod H X ρ Λ
  Functor.Monoidal.ofLaxMonoidal (equivSheafForget H X ρ (ModuleCat.{u} Λ))

end MonoidalForget

section TateForgetBridge

variable (H : Type u) [Group H] (X : Scheme.{u}) (ρ : H →* Aut X)

/-- Canonical isomorphism identifying `equivSheafForget` applied to `muModEquivSheaf` with
`smallEtaleMuMod`. -/
@[expose] def equivSheafForgetMuModIso (n : ℕ) [NeZero n] :
    (equivSheafForget H X ρ (ModuleCat.{u} (ZModLift.{u} n))).obj (muModEquivSheaf H X ρ n) ≅
      smallEtaleMuMod X n :=
  ObjectProperty.isoMk (Presheaf.IsSheaf X.smallEtaleTopology) <|
    NatIso.ofComponents (fun U ↦
      let _ := rootsOfUnityZModModule Γ(U.unop.left, ⊤) n
      have hm {M : Type u} [AddCommGroup M] (m₁ m₂ : Module (ZModLift.{u} n) M)
          (c : ZModLift.{u} n) (x : M) :
          @SMul.smul _ _ m₁.toSMul c x = @SMul.smul _ _ m₂.toSMul c x := by
        rw [show c = ((c.down.val : ℕ) : ZModLift.{u} n) from zmodLift_eq_natCast c]
        exact (@Nat.cast_smul_eq_nsmul (ZModLift.{u} n) M _ _ m₁ c.down.val x).trans
          (@Nat.cast_smul_eq_nsmul (ZModLift.{u} n) M _ _ m₂ c.down.val x).symm
      { hom := ModuleCat.ofHom
          { toFun := id, map_add' := fun _ _ ↦ rfl
            map_smul' := fun c x ↦ hm (instModuleZModULiftRootsOfUnityZMod Γ(U.unop.left, ⊤) n)
              (rootsOfUnityZModModule Γ(U.unop.left, ⊤) n) c x }
        inv := ModuleCat.ofHom
          { toFun := id, map_add' := fun _ _ ↦ rfl
            map_smul' := fun c x ↦ hm (rootsOfUnityZModModule Γ(U.unop.left, ⊤) n)
              (instModuleZModULiftRootsOfUnityZMod Γ(U.unop.left, ⊤) n) c x }
        hom_inv_id := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl
        inv_hom_id := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl })
      fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

/-- Canonical isomorphism identifying `equivSheafForget` applied to `tateTwistEquivSheaf n k`
with `smallEtaleTateTwistMod X n k`. -/
@[expose] def equivSheafForgetTateIso (n : ℕ) [NeZero n] : ∀ k : ℕ,
    (equivSheafForget H X ρ (ModuleCat.{u} (ZModLift.{u} n))).obj
        (tateTwistEquivSheaf H X ρ n k) ≅
      smallEtaleTateTwistMod X n (k : ℤ)
  | 0 => (εIso (equivSheafForget H X ρ (ModuleCat.{u} (ZModLift.{u} n)))).symm
  | k + 1 => (μIso (equivSheafForget H X ρ (ModuleCat.{u} (ZModLift.{u} n))) _ _).symm ≪≫
      tensorIso (equivSheafForgetTateIso n k) (equivSheafForgetMuModIso H X ρ n)

/-- Base-case evaluation of `equivSheafForgetTateIso` at twist `0`. -/
@[simp] lemma equivSheafForgetTateIso_zero (n : ℕ) [NeZero n] :
    equivSheafForgetTateIso H X ρ n 0 =
      (εIso (equivSheafForget H X ρ (ModuleCat.{u} (ZModLift.{u} n)))).symm := rfl

/-- Canonical isomorphism identifying `equivModForgetAb` applied to `tateTwistEquivSheaf n k`
with `smallEtaleTateTwist X n k`. -/
@[expose] def equivModForgetAbTateIso (n : ℕ) [NeZero n] (k : ℕ) :
    (equivModForgetAb H X ρ n).obj (tateTwistEquivSheaf H X ρ n k) ≅
      smallEtaleTateTwist X n (k : ℤ) :=
  (forgetModSheaf X (ZModLift.{u} n)).mapIso (equivSheafForgetTateIso H X ρ n k)

private lemma monoidalForgetMulZero {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    {A : C} {A' : D} (eA : F.obj A ≅ A') :
    μ F A (𝟙_ C) ≫ F.map (ρ_ A).hom ≫ eA.hom = (eA.hom ⊗ₘ (εIso F).inv) ≫ (ρ_ A').hom := by
  rw [← cancel_epi (F.obj A ◁ ε F), ← assoc _ (F.map _), ← assoc (F.obj A ◁ _),
    ← Functor.LaxMonoidal.right_unitality F A, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, id_comp,
    show ε F ≫ (εIso F).inv = 𝟙 _ from (εIso F).hom_inv_id, tensorHom_id,
    ← rightUnitor_naturality]

private lemma monoidalForgetMulStep {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    {A B M AB : C} {A' B' M' AB' : D}
    (eA : F.obj A ≅ A') (eB : F.obj B ≅ B') (eM : F.obj M ≅ M') (eAB : F.obj AB ≅ AB')
    (m : A ⊗ B ⟶ AB) (m' : A' ⊗ B' ⟶ AB')
    (ih : μ F A B ≫ F.map m ≫ eAB.hom = (eA.hom ⊗ₘ eB.hom) ≫ m') :
    μ F A (B ⊗ M) ≫ F.map ((α_ A B M).inv ≫ (m ▷ M)) ≫
        ((μIso F AB M).inv ≫ (eAB.hom ⊗ₘ eM.hom)) =
      (eA.hom ⊗ₘ ((μIso F B M).inv ≫ (eB.hom ⊗ₘ eM.hom))) ≫
        ((α_ A' B' M').inv ≫ (m' ▷ M')) := by
  apply (cancel_epi ((α_ (F.obj A) (F.obj B) (F.obj M)).hom ≫
    (F.obj A ◁ (μIso F B M).hom))).mp
  have hμAB : μ F AB M ≫ (μIso F AB M).inv = 𝟙 _ := (μIso F AB M).hom_inv_id
  have hμB : μ F B M ≫ (μIso F B M).inv = 𝟙 _ := (μIso F B M).hom_inv_id
  change ((α_ _ _ _).hom ≫ (_ ◁ μ F B M)) ≫ μ F A (B ⊗ M) ≫
      F.map ((α_ A B M).inv ≫ (m ▷ M)) ≫ ((μIso F AB M).inv ≫ (eAB.hom ⊗ₘ eM.hom)) =
    ((α_ _ _ _).hom ≫ (_ ◁ μ F B M)) ≫
      (eA.hom ⊗ₘ ((μIso F B M).inv ≫ (eB.hom ⊗ₘ eM.hom))) ≫ ((α_ A' B' M').inv ≫ (m' ▷ M'))
  rw [assoc, assoc, ← Functor.LaxMonoidal.associativity_assoc F A B M,
    Functor.map_comp, assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id, F.map_id, id_comp,
    ← assoc (μ F (A ⊗ B) M), ← μ_natural_left F m M, assoc, ← assoc (μ F AB M), hμAB, id_comp,
    ← assoc (μ F A B ▷ _), ← comp_whiskerRight, ← tensorHom_id, tensorHom_comp_tensorHom, id_comp,
    assoc, ih, ← id_tensorHom _ (μ F B M), tensorHom_comp_tensorHom_assoc, id_comp,
    show μ F B M ≫ (μIso F B M).inv ≫ (eB.hom ⊗ₘ eM.hom) = eB.hom ⊗ₘ eM.hom by
      rw [← assoc, hμB, id_comp],
    ← associator_naturality_assoc, Iso.hom_inv_id_assoc]
  have hlhs : (((eA.hom ⊗ₘ eB.hom) ≫ m') ⊗ₘ eM.hom) =
      (((eA.hom ⊗ₘ eB.hom) ≫ m') ⊗ₘ (eM.hom ≫ 𝟙 _)) := by rw [comp_id]
  exact hlhs.trans ((tensorHom_comp_tensorHom (eA.hom ⊗ₘ eB.hom) eM.hom m' (𝟙 M')).symm.trans
    (congrArg (((eA.hom ⊗ₘ eB.hom) ⊗ₘ eM.hom) ≫ ·) (tensorHom_id m' M')))

/-- Multiplicativity of `equivSheafForgetTateIso` with respect to tensor powers. -/
theorem equivSheafForgetTateIso_mul (n : ℕ) [NeZero n] (a : ℕ) : ∀ b : ℕ,
    μ (equivSheafForget H X ρ (ModuleCat.{u} (ZModLift.{u} n)))
        (tateTwistEquivSheaf H X ρ n a) (tateTwistEquivSheaf H X ρ n b) ≫
      (equivSheafForget H X ρ (ModuleCat.{u} (ZModLift.{u} n))).map
        (tateTwistEquivMulIso H X ρ n a b).hom ≫
      (equivSheafForgetTateIso H X ρ n (a + b)).hom =
    ((equivSheafForgetTateIso H X ρ n a).hom ⊗ₘ (equivSheafForgetTateIso H X ρ n b).hom) ≫
      (sheafTensorPowerAddIso (smallEtaleMuMod X n) a b).hom
  | 0 => monoidalForgetMulZero (equivSheafForget H X ρ (ModuleCat.{u} (ZModLift.{u} n)))
      (equivSheafForgetTateIso H X ρ n a)
  | b + 1 => monoidalForgetMulStep (equivSheafForget H X ρ (ModuleCat.{u} (ZModLift.{u} n)))
      (equivSheafForgetTateIso H X ρ n a) (equivSheafForgetTateIso H X ρ n b)
      (equivSheafForgetMuModIso H X ρ n) (equivSheafForgetTateIso H X ρ n (a + b))
      (tateTwistEquivMulIso H X ρ n a b).hom (sheafTensorPowerAddIso (smallEtaleMuMod X n) a b).hom
      (equivSheafForgetTateIso_mul n a b)

/-- Natural isomorphism commuting equivariant module-sheaf pushforward with `equivSheafForget`. -/
@[expose] def equivPushforwardForgetModIso {P B : Scheme.{u}} {ρP : H →* Aut P}
    {ρB : H →* Aut B} (π : P ⟶ B)
    (hπ : ∀ h, (ρP h).asIso.hom ≫ π = π ≫ (ρB h).asIso.hom) (Λ : Type u) [CommRing Λ] :
    (equivBaseChangeFunctor π hπ).sheafPushforwardContinuous (ModuleCat.{u} Λ)
        (equivEtaleTopology H B ρB) (equivEtaleTopology H P ρP) ⋙
        equivSheafForget H B ρB (ModuleCat.{u} Λ) ≅
      equivSheafForget H P ρP (ModuleCat.{u} Λ) ⋙ π.smallEtalePushforward (ModuleCat.{u} Λ) :=
  let eS := forgetActionBaseChangeIso π hπ
  NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk (Presheaf.IsSheaf B.smallEtaleTopology) <|
      NatIso.ofComponents (fun U ↦ F.obj.mapIso (eS.app U.unop).op) fun {U V} φ ↦ by
        change F.obj.map ((forgetActionFunctor H B ρB ⋙ equivBaseChangeFunctor π hπ).map φ.unop).op
            ≫ F.obj.map (eS.hom.app V.unop).op =
          F.obj.map (eS.hom.app U.unop).op ≫
            F.obj.map ((π.smallEtaleBaseChange ⋙ forgetActionFunctor H P ρP).map φ.unop).op
        rw [← F.obj.map_comp, ← F.obj.map_comp, ← op_comp, ← op_comp,
          (eS.hom.naturality φ.unop).symm])
    fun {F G} α ↦ ObjectProperty.hom_ext (Presheaf.IsSheaf B.smallEtaleTopology) <|
      NatTrans.ext <| funext fun U ↦ (α.hom.naturality (eS.hom.app U.unop).op).symm

private lemma mate_succ_step
    {C1 C2 D1 D2 : Type*} [Category* C1] [Category* C2] [Category* D1] [Category* D2]
    [MonoidalCategory C1] [MonoidalCategory C2] [MonoidalCategory D1] [MonoidalCategory D2]
    (fB' : C1 ⥤ D1) (fP' : C2 ⥤ D2) (pbEq' : C1 ⥤ C2) (pbEt' : D1 ⥤ D2)
    [fB'.Monoidal] [fP'.Monoidal] [pbEq'.OplaxMonoidal] [pbEt'.Monoidal]
    (m0 : ∀ X : C1, pbEt'.obj (fB'.obj X) ⟶ fP'.obj (pbEq'.obj X))
    {A1 B1 : C1} {A2 B2 : C2} {A3 B3 : D1} {A4 B4 : D2}
    (tA : pbEq'.obj A1 ⟶ A2) (tB : pbEq'.obj B1 ⟶ B2)
    (eA2 : fP'.obj A2 ⟶ A4) (eB2 : fP'.obj B2 ⟶ B4)
    (eA1 : fB'.obj A1 ⟶ A3) (eB1 : fB'.obj B1 ⟶ B3)
    (pA : pbEt'.obj A3 ⟶ A4) (pB : pbEt'.obj B3 ⟶ B4)
    (hd : m0 (A1 ⊗ B1) ≫ fP'.map (δ pbEq' A1 B1) ≫ δ fP' (pbEq'.obj A1) (pbEq'.obj B1) =
      pbEt'.map (δ fB' A1 B1) ≫ δ pbEt' (fB'.obj A1) (fB'.obj B1) ≫ (m0 A1 ⊗ₘ m0 B1))
    (hA : m0 A1 ≫ fP'.map tA ≫ eA2 = pbEt'.map eA1 ≫ pA)
    (hB : m0 B1 ≫ fP'.map tB ≫ eB2 = pbEt'.map eB1 ≫ pB) :
    m0 (A1 ⊗ B1) ≫ fP'.map (δ pbEq' A1 B1 ≫ (tA ⊗ₘ tB)) ≫
        (μIso fP' A2 B2).inv ≫ (eA2 ⊗ₘ eB2) =
      pbEt'.map ((μIso fB' A1 B1).inv ≫ (eA1 ⊗ₘ eB1)) ≫
        (μIso pbEt' A3 B3).inv ≫ (pA ⊗ₘ pB) := by
  rw [fP'.map_comp, assoc,
    show (μIso fP' A2 B2).inv = δ fP' A2 B2 from rfl,
    ← δ_natural_assoc fP', ← assoc (fP'.map (δ pbEq' A1 B1)), ← assoc (m0 (A1 ⊗ B1)), hd,
    assoc, assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hA, hB,
    ← tensorHom_comp_tensorHom, pbEt'.map_comp, assoc,
    show (μIso fB' A1 B1).inv = δ fB' A1 B1 from rfl,
    show (μIso pbEt' A3 B3).inv = δ pbEt' A3 B3 from rfl,
    ← δ_natural_assoc pbEt']

/-- Compatibility of `equivModForgetAbTateIso` with equivariant Tate-twist pushforward. -/
theorem equivModForgetAbTateIso_pushforward {P B : Scheme.{u}} {ρP : H →* Aut P}
    {ρB : H →* Aut B} (π : P ⟶ B)
    (hπ : ∀ h, (ρP h).asIso.hom ≫ π = π ≫ (ρB h).asIso.hom)
    (n : ℕ) [NeZero n] (hnB : IsUnit (n : Γ(B, ⊤))) (m : ℕ) :
    (equivModForgetAb H B ρB n).map (equivTateTwistPushforwardHom π hπ n m) ≫
      (equivPushforwardForgetAbIso π hπ n).hom.app (tateTwistEquivSheaf H P ρP n m) ≫
      (π.smallEtalePushforward Ab.{u}).map (equivModForgetAbTateIso H P ρP n m).hom =
    (equivModForgetAbTateIso H B ρB n m).hom ≫
      smallEtaleTateTwistPushforwardHom π n hnB (m : ℤ) := by
  let Λ := ZModLift.{u} n; let M := MMod.{u} n
  let fB := equivSheafForget H B ρB M; let fP := equivSheafForget H P ρP M
  let uEq := equivBaseChangeFunctor π hπ
  let pbEq := uEq.sheafPullback M (ETop H B ρB) (ETop H P ρP)
  let pfEq := uEq.sheafPushforwardContinuous M (ETop H B ρB) (ETop H P ρP)
  let adjEq := uEq.sheafAdjunctionContinuous M (ETop H B ρB) (ETop H P ρP)
  let pbEt := π.smallEtalePullback M; let pfEt := π.smallEtalePushforward M
  let adjEt := π.smallEtaleAdjunction M
  let ePF := equivPushforwardForgetModIso H π hπ Λ
  suffices hMod : fB.map (equivTateTwistPushforwardHom π hπ n m) ≫
      ePF.hom.app (tateTwistEquivSheaf H P ρP n m) ≫
      pfEt.map (equivSheafForgetTateIso H P ρP n m).hom =
      (equivSheafForgetTateIso H B ρB n m).hom ≫
        adjEt.homEquiv _ _ (smallEtaleTateTwistModPullbackIso π n hnB (m : ℤ)).hom by
    have hfg := congrArg (fun φ ↦ (forgetModSheaf B Λ).map φ ≫
      (forgetModSheafPushforwardIso π Λ).hom.app (smallEtaleTateTwistMod P n (m : ℤ))) hMod
    simp only [Functor.map_comp, assoc] at hfg
    have hnat : (forgetModSheafPushforwardIso π Λ).hom.app _ ≫
        (π.smallEtalePushforward Ab.{u}).map ((forgetModSheaf P Λ).map
          (equivSheafForgetTateIso H P ρP n m).hom) =
        (forgetModSheaf B Λ).map (pfEt.map (equivSheafForgetTateIso H P ρP n m).hom) ≫
          (forgetModSheafPushforwardIso π Λ).hom.app _ :=
      ((forgetModSheafPushforwardIso π Λ).hom.naturality _).symm
    have heqPF : (forgetModSheaf B Λ).map (ePF.hom.app (tateTwistEquivSheaf H P ρP n m)) ≫
        (forgetModSheafPushforwardIso π Λ).hom.app (fP.obj (tateTwistEquivSheaf H P ρP n m)) =
        (equivPushforwardForgetAbIso π hπ n).hom.app (tateTwistEquivSheaf H P ρP n m) :=
      sh_ext fun U ↦ ab_ext fun _ ↦ rfl
    rw [← hnat, ← assoc ((forgetModSheaf B Λ).map (ePF.hom.app _)), heqPF] at hfg
    exact hfg
  let mat0 (A : EquivModSheaf H B ρB Λ) : pbEt.obj (fB.obj A) ⟶ fP.obj (pbEq.obj A) :=
    (adjEt.homEquiv (fB.obj A) (fP.obj (pbEq.obj A))).symm
      (fB.map (adjEq.unit.app A) ≫ ePF.hom.app (pbEq.obj A))
  have hmat0 (A) : adjEt.homEquiv _ _ (mat0 A) =
      fB.map (adjEq.unit.app A) ≫ ePF.hom.app (pbEq.obj A) := Equiv.apply_symm_apply _ _
  have hePF_nat {U V W} (h : U ⟶ V) (k : pfEt.obj (fP.obj V) ⟶ W) :
      ePF.hom.app U ≫ pfEt.map (fP.map h) ≫ k = fB.map (pfEq.map h) ≫ ePF.hom.app V ≫ k :=
    (ePF.hom.naturality_assoc h k).symm
  have hPF_ε : ε (pfEq ⋙ fB) ≫ ePF.hom.app (𝟙_ _) = ε (fP ⋙ pfEt) := by
    let _ : (S2P B.smallEtaleTopology M).LaxMonoidal :=
      (sheafificationAdjunction B.smallEtaleTopology M).rightAdjointLaxMonoidal
    let _ : (S2P P.smallEtaleTopology M).LaxMonoidal :=
      (sheafificationAdjunction P.smallEtaleTopology M).rightAdjointLaxMonoidal
    let SB := S2P B.smallEtaleTopology M; let SP := S2P P.smallEtaleTopology M
    let eS := forgetActionBaseChangeIso π hπ
    have hL : ε SB ≫ (ε (pfEq ⋙ fB)).hom =
        Functor.whiskerLeft (forgetActionFunctor H B ρB ⋙ uEq).op
          (ε (S2P (ETop H P ρP) M)) := by
      change (ε SB ≫ (ε fB).hom) ≫ Functor.whiskerLeft (forgetActionFunctor H B ρB).op (ε pfEq).hom
        = _
      rw [equivSheafForget_ε_hom H B ρB Λ]
      change Functor.whiskerLeft (forgetActionFunctor H B ρB).op
        (ε (S2P (ETop H B ρB) M) ≫ (ε pfEq).hom) = _
      rw [equivPushforward_ε_hom Λ uEq]; rfl
    have hR : ε SB ≫ (ε (fP ⋙ pfEt)).hom =
        Functor.whiskerLeft (π.smallEtaleBaseChange ⋙ forgetActionFunctor H P ρP).op
          (ε (S2P (ETop H P ρP) M)) := by
      change (ε SB ≫ (ε pfEt).hom) ≫ Functor.whiskerLeft π.smallEtaleBaseChange.op (ε fP).hom = _
      have hpf : ε SB ≫ (ε pfEt).hom = Functor.whiskerLeft π.smallEtaleBaseChange.op (ε SP) := by
        let adjB := sheafificationAdjunction B.smallEtaleTopology M
        let LB := presheafToSheaf B.smallEtaleTopology M
        let Fpre := SP ⋙
          (Functor.whiskeringLeft B.Etaleᵒᵖ P.Etaleᵒᵖ M).obj π.smallEtaleBaseChange.op
        let eF := smallEtalePushforwardFactorIso π Λ
        have hεB : ε SB = toSheafify B.smallEtaleTopology (𝟙_ _) ≫ (η LB).hom := by
          rw [Adjunction.rightAdjointLaxMonoidal_ε, Adjunction.homEquiv_unit]; rfl
        have hsh : η LB ≫ ε pfEt = LB.map (ε Fpre) ≫ eF.hom.app (𝟙_ _) := by
          have hε : ε pfEt = (ε LB ≫ LB.map (ε Fpre)) ≫ eF.hom.app (𝟙_ _) :=
            congrArg (· ≫ eF.hom.app (𝟙_ _)) (Functor.LaxMonoidal.comp_ε Fpre LB)
          rw [hε, ← assoc, ← assoc, η_ε LB, id_comp]
        have htri : toSheafify B.smallEtaleTopology (Fpre.obj (𝟙_ _)) ≫
            (eF.hom.app (𝟙_ _)).hom = 𝟙 (Fpre.obj (𝟙_ _)) :=
          adjB.right_triangle_components (pfEt.obj (𝟙_ _))
        have h1 : ε SB ≫ (ε pfEt).hom = ε Fpre := by
          rw [hεB, assoc, show (η LB).hom ≫ (ε pfEt).hom = (η LB ≫ ε pfEt).hom from rfl, hsh]
          change toSheafify B.smallEtaleTopology (𝟙_ _) ≫ (LB.map (ε Fpre)).hom ≫
            (eF.hom.app (𝟙_ _)).hom = ε Fpre
          rw [← assoc, ← toSheafify_naturality _ (ε Fpre), assoc]
          exact (congrArg (ε Fpre ≫ ·) htri).trans (comp_id _)
        exact h1.trans (NatTrans.ext <| funext fun V ↦ by
          simp [Fpre, Functor.LaxMonoidal.comp_ε, id_comp])
      rw [hpf]
      change Functor.whiskerLeft π.smallEtaleBaseChange.op (ε SP ≫ (ε fP).hom) = _
      rw [equivSheafForget_ε_hom H P ρP Λ]; rfl
    refine (cancel_epi (η (presheafToSheaf B.smallEtaleTopology M))).mp <|
      ((sheafificationAdjunction B.smallEtaleTopology M).homEquiv _ _).injective <|
        NatTrans.ext <| funext fun V ↦ ?_
    have hL1 := NatTrans.congr_app hL V; have hR1 := NatTrans.congr_app hR V
    change (ε SB ≫ (ε (pfEq ⋙ fB)).hom).app V ≫ (ePF.hom.app (𝟙_ _)).hom.app V =
      (ε SB ≫ (ε (fP ⋙ pfEt)).hom).app V
    rw [hL1, hR1]
    exact ((ε (S2P (ETop H P ρP) M)).naturality (eS.hom.app V.unop).op).symm.trans (id_comp _)
  have hPF_μ (A C : EquivModSheaf H P ρP Λ) :
      μ (pfEq ⋙ fB) A C ≫ ePF.hom.app (A ⊗ C) =
        (ePF.hom.app A ⊗ₘ ePF.hom.app C) ≫ μ (fP ⋙ pfEt) A C := by
    let _ : (S2P B.smallEtaleTopology M).LaxMonoidal :=
      (sheafificationAdjunction B.smallEtaleTopology M).rightAdjointLaxMonoidal
    let _ : (S2P P.smallEtaleTopology M).LaxMonoidal :=
      (sheafificationAdjunction P.smallEtaleTopology M).rightAdjointLaxMonoidal
    let SB := S2P B.smallEtaleTopology M; let SP := S2P P.smallEtaleTopology M
    let eS := forgetActionBaseChangeIso π hπ
    let adjB := sheafificationAdjunction B.smallEtaleTopology M
    let LB := presheafToSheaf B.smallEtaleTopology M
    have hL : μ SB _ _ ≫ (μ (pfEq ⋙ fB) A C).hom =
        Functor.whiskerLeft (forgetActionFunctor H B ρB ⋙ uEq).op
          (μ (S2P (ETop H P ρP) M) A C) := by
      change (μ SB _ _ ≫ (μ fB _ _).hom) ≫
        Functor.whiskerLeft (forgetActionFunctor H B ρB).op (μ pfEq A C).hom = _
      rw [equivSheafForget_μ_hom H B ρB Λ]
      change Functor.whiskerLeft (forgetActionFunctor H B ρB).op
        (μ (S2P (ETop H B ρB) M) (pfEq.obj A) (pfEq.obj C) ≫ (μ pfEq A C).hom) = _
      rw [equivPushforward_μ_hom Λ uEq A C]; rfl
    have hR : μ SB _ _ ≫ (μ (fP ⋙ pfEt) A C).hom =
        Functor.whiskerLeft (π.smallEtaleBaseChange ⋙ forgetActionFunctor H P ρP).op
          (μ (S2P (ETop H P ρP) M) A C) := by
      change (μ SB _ _ ≫ (μ pfEt _ _).hom) ≫
        Functor.whiskerLeft π.smallEtaleBaseChange.op (μ fP A C).hom = _
      have hpf : μ SB _ _ ≫ (μ pfEt (fP.obj A) (fP.obj C)).hom =
          Functor.whiskerLeft π.smallEtaleBaseChange.op (μ SP (fP.obj A) (fP.obj C)) := by
        let Fpre := SP ⋙
          (Functor.whiskeringLeft B.Etaleᵒᵖ P.Etaleᵒᵖ M).obj π.smallEtaleBaseChange.op
        let eF := smallEtalePushforwardFactorIso π Λ
        have hμB : μ SB (pfEt.obj (fP.obj A)) (pfEt.obj (fP.obj C)) =
            toSheafify B.smallEtaleTopology (Fpre.obj (fP.obj A) ⊗ Fpre.obj (fP.obj C)) ≫
              (δ LB (Fpre.obj (fP.obj A)) (Fpre.obj (fP.obj C)) ≫
                (eF.hom.app (fP.obj A) ⊗ₘ eF.hom.app (fP.obj C))).hom := by
          rw [Adjunction.rightAdjointLaxMonoidal_μ, Adjunction.homEquiv_unit]; rfl
        have hcan : (δ LB (Fpre.obj (fP.obj A)) (Fpre.obj (fP.obj C)) ≫
            (eF.hom.app (fP.obj A) ⊗ₘ eF.hom.app (fP.obj C))) ≫ μ pfEt (fP.obj A) (fP.obj C) =
            LB.map (μ Fpre (fP.obj A) (fP.obj C)) ≫ eF.hom.app (fP.obj A ⊗ fP.obj C) := by
          have heq : μ pfEt (fP.obj A) (fP.obj C) =
              (eF.inv.app (fP.obj A) ⊗ₘ eF.inv.app (fP.obj C)) ≫
              (μ LB (Fpre.obj (fP.obj A)) (Fpre.obj (fP.obj C)) ≫
                LB.map (μ Fpre (fP.obj A) (fP.obj C))) ≫ eF.hom.app (fP.obj A ⊗ fP.obj C) :=
            congrArg ((eF.inv.app _ ⊗ₘ eF.inv.app _) ≫ · ≫ eF.hom.app _)
              (Functor.LaxMonoidal.comp_μ Fpre LB (fP.obj A) (fP.obj C))
          rw [heq]; simp only [assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app]
          have hid : (𝟙 ((Fpre ⋙ LB).obj (fP.obj A)) ⊗ₘ 𝟙 ((Fpre ⋙ LB).obj (fP.obj C))) =
              𝟙 (LB.obj (Fpre.obj (fP.obj A)) ⊗ LB.obj (Fpre.obj (fP.obj C))) :=
            id_tensorHom_id _ _
          rw [hid, id_comp, δ_μ_assoc LB]
        have htri : toSheafify B.smallEtaleTopology (Fpre.obj (fP.obj A ⊗ fP.obj C)) ≫
            (eF.hom.app (fP.obj A ⊗ fP.obj C)).hom = 𝟙 _ :=
          adjB.right_triangle_components (pfEt.obj (fP.obj A ⊗ fP.obj C))
        have h1 : μ SB (pfEt.obj (fP.obj A)) (pfEt.obj (fP.obj C)) ≫
            (μ pfEt (fP.obj A) (fP.obj C)).hom = μ Fpre (fP.obj A) (fP.obj C) := by
          have hstep : toSheafify B.smallEtaleTopology _ ≫
              ((δ LB _ _ ≫ (eF.hom.app (fP.obj A) ⊗ₘ eF.hom.app (fP.obj C))) ≫
                μ pfEt (fP.obj A) (fP.obj C)).hom =
              toSheafify B.smallEtaleTopology _ ≫
                (LB.map (μ Fpre (fP.obj A) (fP.obj C))).hom ≫
                  (eF.hom.app (fP.obj A ⊗ fP.obj C)).hom :=
            congrArg (fun q ↦ toSheafify B.smallEtaleTopology _ ≫ q.hom) hcan
          have hnat : toSheafify B.smallEtaleTopology _ ≫
              (LB.map (μ Fpre (fP.obj A) (fP.obj C))).hom =
              μ Fpre (fP.obj A) (fP.obj C) ≫ toSheafify B.smallEtaleTopology _ :=
            (adjB.unit.naturality (μ Fpre (fP.obj A) (fP.obj C))).symm
          exact (congrArg (· ≫ _) hμB).trans ((assoc _ _ _).trans (hstep.trans
            ((assoc _ _ _).symm.trans ((congrArg (· ≫ _) hnat).trans
              ((assoc _ _ _).trans ((congrArg (_ ≫ ·) htri).trans (comp_id _)))))))
        exact h1.trans (NatTrans.ext <| funext fun V ↦ by
          simp only [Fpre, Functor.LaxMonoidal.comp_μ, Monoidal.tensorObj_obj,
            Functor.whiskerLeft_app, Functor.op_obj]
          exact id_comp _)
      rw [hpf]
      change Functor.whiskerLeft π.smallEtaleBaseChange.op
        (μ SP (fP.obj A) (fP.obj C) ≫ (μ fP A C).hom) = _
      rw [equivSheafForget_μ_hom H P ρP Λ A C]; rfl
    let e0 : LB.obj (SB.obj (fB.obj (pfEq.obj A)) ⊗ SB.obj (fB.obj (pfEq.obj C))) ⟶
        fB.obj (pfEq.obj A) ⊗ fB.obj (pfEq.obj C) :=
      δ LB _ _ ≫ (adjB.counit.app (fB.obj (pfEq.obj A)) ⊗ₘ adjB.counit.app (fB.obj (pfEq.obj C)))
    have _ : IsIso e0 := inferInstance
    refine (cancel_epi e0).mp <| (adjB.homEquiv _ _).injective <| NatTrans.ext <| funext fun V ↦ ?_
    have hL1 := NatTrans.congr_app hL V; have hR1 := NatTrans.congr_app hR V
    have hμN := NatTrans.congr_app (μ_natural SB (ePF.hom.app A) (ePF.hom.app C)) V
    have hLHS : ((adjB.homEquiv _ _) (e0 ≫ μ (pfEq ⋙ fB) A C ≫ ePF.hom.app (A ⊗ C))).app V =
        (μ SB ((pfEq ⋙ fB).obj A) ((pfEq ⋙ fB).obj C) ≫ (μ (pfEq ⋙ fB) A C).hom).app V ≫
          (ePF.hom.app (A ⊗ C)).hom.app V := by
      simp only [e0, adjB.homEquiv_unit, assoc]; rfl
    have hRHS : ((adjB.homEquiv _ _) (e0 ≫ (ePF.hom.app A ⊗ₘ ePF.hom.app C) ≫
          μ (fP ⋙ pfEt) A C)).app V =
        ((μ SB ((pfEq ⋙ fB).obj A) ((pfEq ⋙ fB).obj C) ≫
            SB.map (ePF.hom.app A ⊗ₘ ePF.hom.app C)).app V) ≫ (μ (fP ⋙ pfEt) A C).hom.app V := by
      simp only [e0, adjB.homEquiv_unit, assoc]; rfl
    rw [hLHS, hRHS, hL1, ← hμN]
    change _ = ((ePF.hom.app A).hom.app V ⊗ₘ (ePF.hom.app C).hom.app V) ≫
      (μ SB ((fP ⋙ pfEt).obj A) ((fP ⋙ pfEt).obj C) ≫ (μ (fP ⋙ pfEt) A C).hom).app V
    rw [hR1]
    exact ((μ (S2P (ETop H P ρP) M) A C).naturality (eS.hom.app V.unop).op).symm
  have hmat_η : mat0 (𝟙_ _) ≫ fP.map (η pbEq) ≫ η fP = pbEt.map (η fB) ≫ η pbEt := by
    refine (adjEt.homEquiv _ _).injective <| (cancel_epi (εIso fB).hom).mp ?_
    change ε fB ≫ adjEt.homEquiv _ _ (mat0 (𝟙_ _) ≫ fP.map (η pbEq) ≫ η fP) =
      ε fB ≫ adjEt.homEquiv _ _ (pbEt.map (η fB) ≫ η pbEt)
    rw [adjEt.homEquiv_naturality_right (mat0 (𝟙_ _)), adjEt.homEquiv_naturality_left (η fB),
      hmat0 (𝟙_ _), pfEt.map_comp, assoc, hePF_nat (η pbEq), ← fB.map_comp_assoc,
      Adjunction.unit_app_unit_comp_map_η (adj := adjEq), ← assoc (ε fB),
      show ε fB ≫ fB.map (ε pfEq) = ε (pfEq ⋙ fB) from rfl, reassoc_of% hPF_ε,
      show ε (fP ⋙ pfEt) ≫ pfEt.map (η fP) = ε pfEt from (assoc ..).trans <|
        (congrArg (_ ≫ ·) ((pfEt.map_comp ..).symm.trans <|
          (congrArg pfEt.map (ε_η fP)).trans (pfEt.map_id _))).trans (comp_id _),
      adjEt.homEquiv_unit, ε_η_assoc fB, Adjunction.unit_app_unit_comp_map_η (adj := adjEt)]
  have hmat_δ (A C : EquivModSheaf H B ρB Λ) :
      mat0 (A ⊗ C) ≫ fP.map (δ pbEq A C) ≫ δ fP (pbEq.obj A) (pbEq.obj C) =
        pbEt.map (δ fB A C) ≫ δ pbEt (fB.obj A) (fB.obj C) ≫ (mat0 A ⊗ₘ mat0 C) := by
    refine (adjEt.homEquiv _ _).injective <| (cancel_epi (μIso fB A C).hom).mp ?_
    change μ fB A C ≫ adjEt.homEquiv _ _ (mat0 (A ⊗ C) ≫ fP.map (δ pbEq A C) ≫ δ fP _ _) =
      μ fB A C ≫ adjEt.homEquiv _ _ (pbEt.map (δ fB A C) ≫ δ pbEt _ _ ≫ (mat0 A ⊗ₘ mat0 C))
    rw [adjEt.homEquiv_naturality_right (mat0 (A ⊗ C)), hmat0 (A ⊗ C), pfEt.map_comp, assoc,
      hePF_nat (δ pbEq A C), ← fB.map_comp_assoc,
      Adjunction.unit_app_tensor_comp_map_δ (adj := adjEq), fB.map_comp, assoc,
      ← μ_natural_assoc fB, adjEt.homEquiv_naturality_left, adjEt.homEquiv_naturality_right,
      adjEt.homEquiv_unit, μ_δ_assoc fB, assoc,
      Adjunction.unit_app_tensor_comp_map_δ_assoc (adj := adjEt), ← μ_natural pfEt,
      tensorHom_comp_tensorHom_assoc, ← adjEt.homEquiv_unit, ← adjEt.homEquiv_unit, hmat0 A,
      hmat0 C, ← cancel_mono (pfEt.map (μ fP (pbEq.obj A) (pbEq.obj C)))]
    simp only [assoc, ← pfEt.map_comp, δ_μ fP, pfEt.map_id]
    have hcid : ePF.hom.app (pbEq.obj A ⊗ pbEq.obj C) ≫
        𝟙 (pfEt.obj (fP.obj (pbEq.obj A ⊗ pbEq.obj C))) =
        ePF.hom.app (pbEq.obj A ⊗ pbEq.obj C) := comp_id _
    rw [hcid, ← tensorHom_comp_tensorHom_assoc]
    exact congrArg ((fB.map (adjEq.unit.app A) ⊗ₘ fB.map (adjEq.unit.app C)) ≫ ·)
      ((assoc _ _ _).symm.trans (hPF_μ (pbEq.obj A) (pbEq.obj C)))
  have hmat_mu : mat0 (muModEquivSheaf H B ρB n) ≫ fP.map (muModPullbackHom π hπ n) ≫
      (equivSheafForgetMuModIso H P ρP n).hom =
      pbEt.map (equivSheafForgetMuModIso H B ρB n).hom ≫
        (smallEtaleMuModPullbackIso π n hnB).hom := by
    refine (adjEt.homEquiv _ _).injective ?_
    rw [adjEt.homEquiv_naturality_right (mat0 _), hmat0 _, adjEt.homEquiv_naturality_left,
      pfEt.map_comp, assoc, hePF_nat (muModPullbackHom π hπ n),
      ← fB.map_comp_assoc,
      show adjEq.unit.app _ ≫ pfEq.map (muModPullbackHom π hπ n) = muModPushforward π hπ n from
        (adjEq.homEquiv_unit ..).symm.trans (Equiv.apply_symm_apply _ _),
      show adjEt.homEquiv _ _ (smallEtaleMuModPullbackIso π n hnB).hom =
        smallEtaleMuModPushforwardHom π n from
          (congrArg (adjEt.homEquiv _ _) (smallEtaleMuModPullbackIso_hom π n hnB)).trans
            (Equiv.apply_symm_apply _ _)]
    refine sh_ext fun U ↦ ModuleCat.hom_ext <| LinearMap.ext fun u ↦ ?_
    apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
    change ((Comma.leftIso (π.smallEtaleBaseChangeCompForgetIso.app U.unop)).hom ≫
        pullback.fst U.unop.hom π).appTop.hom u.toMul.1.val =
      (π.smallEtaleStructureSheafPushforwardHom.hom.app U).hom u.toMul.1.val
    rfl
  suffices hMate : ∀ k : ℕ,
      mat0 (tateTwistEquivSheaf H B ρB n k) ≫
        fP.map (tateTwistTransition pbEq (muModPullbackHom π hπ n) k) ≫
        (equivSheafForgetTateIso H P ρP n k).hom =
      pbEt.map (equivSheafForgetTateIso H B ρB n k).hom ≫
        (smallEtaleTateTwistModPullbackIso π n hnB (k : ℤ)).hom by
    have h1 := congrArg (adjEt.homEquiv _ _) (hMate m)
    rw [adjEt.homEquiv_naturality_right (mat0 _), hmat0 _, adjEt.homEquiv_naturality_left,
      pfEt.map_comp, assoc, hePF_nat, ← fB.map_comp_assoc] at h1
    exact h1
  intro k; induction k with
  | zero =>
      exact hmat_η.trans (congrArg (pbEt.map (equivSheafForgetTateIso H B ρB n 0).hom ≫ ·)
        (smallEtaleTateTwistModPullbackIso_zero_hom π n hnB).symm)
  | succ k ih =>
      let Tk := tateTwistEquivSheaf H B ρB n k
      let Mk := muModEquivSheaf H B ρB n
      have hsucc : (smallEtaleTateTwistModPullbackIso π n hnB ((k + 1 : ℕ) : ℤ)).hom =
          (μIso pbEt (smallEtaleTateTwistMod B n (k : ℤ)) (smallEtaleMuMod B n)).inv ≫
            ((smallEtaleTateTwistModPullbackIso π n hnB (k : ℤ)).hom ⊗ₘ
              (smallEtaleMuModPullbackIso π n hnB).hom) := by
        let pb := π.smallEtalePullback (ModuleCat.{u} (ZModLift.{u} n))
        have hstep {W X Y Z A B' : Sheaf P.smallEtaleTopology (ModuleCat.{u} (ZModLift.{u} n))}
            (m : W ⟶ X ⊗ A) (f1 : X ⟶ Y) (f2 : Y ⟶ Z) (g2 : A ⟶ B') :
            (m ≫ (f1 ▷ A)) ≫ (f2 ⊗ₘ g2) = m ≫ ((f1 ≫ f2) ⊗ₘ g2) := by
          rw [assoc, ← tensorHom_id, tensorHom_comp_tensorHom, id_comp]
        exact hstep
          (μIso pb (sheafTensorPower (smallEtaleMuMod B n) k) (smallEtaleMuMod B n)).inv
          (smallEtalePullbackSheafTensorPowerIso π (smallEtaleMuMod B n) k).hom
          (sheafTensorPowerMapIso (smallEtaleMuModPullbackIso π n hnB) k).hom
          (smallEtaleMuModPullbackIso π n hnB).hom
      rw [hsucc]
      exact mate_succ_step fB fP pbEq pbEt mat0
        (tateTwistTransition pbEq (muModPullbackHom π hπ n) k) (muModPullbackHom π hπ n)
        (equivSheafForgetTateIso H P ρP n k).hom (equivSheafForgetMuModIso H P ρP n).hom
        (equivSheafForgetTateIso H B ρB n k).hom (equivSheafForgetMuModIso H B ρB n).hom
        (smallEtaleTateTwistModPullbackIso π n hnB (k : ℤ)).hom
        (smallEtaleMuModPullbackIso π n hnB).hom
        (hmat_δ Tk Mk) ih hmat_mu

end TateForgetBridge

section ActionForgetCohom

variable (H : Type u) [Group H] (X : Scheme.{u}) (ρ : H →* Aut X)

instance additive_equivSheafForget_ab :
    (equivSheafForget H X ρ AddCommGrpCat.{u}).Additive where

instance preservesFiniteLimits_equivSheafForget_ab :
    PreservesFiniteLimits (equivSheafForget H X ρ AddCommGrpCat.{u}) :=
  ⟨fun I _ _ ↦
    have _ : PreservesLimitsOfShape I
        (equivSheafForget H X ρ AddCommGrpCat.{u} ⋙
          sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
      preservesLimitsOfShape_of_natIso
        ((forgetActionFunctor H X ρ).sheafPushforwardContinuousCompSheafToPresheafIso
          AddCommGrpCat.{u} X.smallEtaleTopology (equivEtaleTopology H X ρ)).symm (J := I)
    preservesLimitsOfShape_of_reflects_of_preserves _
      (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u})⟩

instance preservesFiniteColimits_equivSheafForget_ab :
    PreservesFiniteColimits (equivSheafForget H X ρ AddCommGrpCat.{u}) :=
  have := AddCommGrpCat.adj.{u}.rightAdjoint_preservesLimits
  preservesFiniteColimits_of_points _ (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X) _
    fun ⟨_, ⟨x⟩⟩ ↦ preservesFiniteColimits_of_natIso
      ((smallEtaleGeomPt X x).sheafFiberMapIso (forgetActionFunctor H X ρ)
        (equivEtaleTopology H X ρ) AddCommGrpCat.{u})

/-- Canonical constant-sheaf comparison `ℤ_X ⟶ equivSheafForget(ℤ_X^H)`. -/
@[expose] def equivConstForget :
    (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
      (equivSheafForget H X ρ AddCommGrpCat.{u}).obj
        ((constantSheaf (equivEtaleTopology H X ρ) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ))) :=
  ((sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u}).homEquiv _ _).symm
    (Functor.whiskerLeft (forgetActionFunctor H X ρ).op
      (toSheafify (equivEtaleTopology H X ρ)
        ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} ℤ)))))

private lemma homEquiv_equivConstForget :
    (sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u}).homEquiv _ _
        (equivConstForget H X ρ) =
      Functor.whiskerLeft (forgetActionFunctor H X ρ).op
        (toSheafify (equivEtaleTopology H X ρ)
          ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} ℤ)))) :=
  ((sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u}).homEquiv _ _).apply_symm_apply
    _

/-- Canonical isomorphism identifying `equivSheafForget` applied to `gmEquivEtaleSheaf` with
`X.smallEtaleGm`. -/
@[expose] def equivForgetGmIso :
    (equivSheafForget H X ρ AddCommGrpCat.{u}).obj (gmEquivEtaleSheaf H X ρ) ≅ X.smallEtaleGm :=
  ObjectProperty.isoMk (Presheaf.IsSheaf X.smallEtaleTopology)
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ AddCommGrpCat.hom_ext <|
      AddMonoidHom.ext fun _ ↦ rfl)

/-- Canonical isomorphism identifying `equivSheafForget` applied to `muEquivEtaleSheaf` with
`X.smallEtaleMu n`. -/
@[expose] def equivForgetMuIso (n : ℕ) :
    (equivSheafForget H X ρ AddCommGrpCat.{u}).obj (muEquivEtaleSheaf H X ρ n) ≅
      X.smallEtaleMu n :=
  ObjectProperty.isoMk (Presheaf.IsSheaf X.smallEtaleTopology)
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ AddCommGrpCat.hom_ext <|
      AddMonoidHom.ext fun _ ↦ rfl)

/-- Action-forgetting homomorphism `H^q_H(X, 𝔾_m) →+ H^q_{ét}(X, 𝔾_m)`. -/
@[expose] def equivForgetGmCohom (q : ℕ) :
    Sheaf.H (gmEquivEtaleSheaf H X ρ) q →+ X.smallEtaleGm.H q :=
  (Sheaf.H.map (equivForgetGmIso H X ρ).hom q).comp
    (Sheaf.H.pullback (equivSheafForget H X ρ AddCommGrpCat.{u}) (equivConstForget H X ρ) _ q)

/-- Action-forgetting homomorphism `H^q_H(X, μ_n) →+ H^q_{ét}(X, μ_n)`. -/
@[expose] def equivForgetMuCohom (n q : ℕ) :
    Sheaf.H (muEquivEtaleSheaf H X ρ n) q →+ (X.smallEtaleMu n).H q :=
  (Sheaf.H.map (equivForgetMuIso H X ρ n).hom q).comp
    (Sheaf.H.pullback (equivSheafForget H X ρ AddCommGrpCat.{u}) (equivConstForget H X ρ) _ q)

/-- Action forgetting commutes with the Kummer connecting homomorphism. -/
theorem equivForgetMuCohom_kummer (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤)))
    (x : Sheaf.H (gmEquivEtaleSheaf H X ρ) 1) :
    equivForgetMuCohom H X ρ n 2 (equivKummerDelta ρ n hn 1 x) =
      smallEtaleKummerDeltaOne X n hn (equivForgetGmCohom H X ρ 1 x) := by
  refine Sheaf.H.map_pullback_δ (equivSheafForget H X ρ AddCommGrpCat.{u}) (equivConstForget H X ρ)
    (shortExact_equivEtaleKummerSequence H X ρ n hn)
    (Scheme.shortExact_smallEtaleKummerShortComplex X n hn)
    ⟨(equivForgetMuIso H X ρ n).hom, (equivForgetGmIso H X ρ).hom, (equivForgetGmIso H X ρ).hom,
      sh_ext fun U ↦ ab_ext fun u ↦ by
        let u' : Additive (rootsOfUnity n Γ(U.unop.left, ⊤)) := u
        change (X.smallEtaleMuToGm n).hom.app U u' = _
        rw [Scheme.smallEtaleMuToGm_app_apply]; rfl,
      sh_ext fun U ↦ ab_ext fun u ↦ by
        let u' : Additive Γ(U.unop.left, ⊤)ˣ := u
        change (X.smallEtalePowHom n).hom.app U u' = _
        rw [Scheme.smallEtalePowHom_app_apply]; rfl⟩
    1 2 rfl x

end ActionForgetCohom

private lemma ext_tri_conj
    {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
    [Abelian C₁] [Abelian C₂] [Abelian C₃]
    [HasExt.{u} C₁] [HasExt.{u} C₂] [HasExt.{u} C₃]
    (F₁ : C₁ ⥤ C₂) (F₂ : C₂ ⥤ C₃) (G : C₁ ⥤ C₃)
    [F₁.Additive] [F₂.Additive] [G.Additive]
    [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
    [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (τ : F₁ ⋙ F₂ ⟶ G)
    {X Y : C₁} {U₂ V₂ : C₂} {U₃ V₃ : C₃} {q : ℕ}
    (α : Ext.{u} X Y q)
    (a₁ : U₂ ⟶ F₁.obj X) (b₁ : F₁.obj Y ⟶ V₂)
    (a₂ : U₃ ⟶ F₂.obj U₂) (b₂ : F₂.obj V₂ ⟶ V₃)
    (aG : U₃ ⟶ G.obj X) (bG : G.obj Y ⟶ V₃)
    (hU : a₂ ≫ F₂.map a₁ ≫ τ.app X = aG)
    (hV : F₂.map b₁ ≫ b₂ = τ.app Y ≫ bG) :
    ((Ext.mk₀ a₂).comp
      ((((Ext.mk₀ a₁).comp (α.mapExactFunctor F₁) (zero_add q)).comp
        (Ext.mk₀ b₁) (add_zero q)).mapExactFunctor F₂) (zero_add q)).comp
      (Ext.mk₀ b₂) (add_zero q) =
    ((Ext.mk₀ aG).comp (α.mapExactFunctor G) (zero_add q)).comp (Ext.mk₀ bG) (add_zero q) := by
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero _ _ (Ext.mk₀ b₂),
    Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ (F₂.map b₁)),
    ← Ext.comp_assoc (Ext.mk₀ a₂) _ ((Ext.mk₀ (F₂.map b₁)).comp (Ext.mk₀ b₂) (add_zero 0))
      (zero_add q) (add_zero q) (zero_add q),
    ← Ext.comp_assoc (Ext.mk₀ a₂) (Ext.mk₀ (F₂.map a₁)) _ (zero_add 0) (zero_add q) (zero_add q),
    Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, hV, ← Ext.mk₀_comp_mk₀ (τ.app Y),
    ← Ext.comp_assoc _ (Ext.mk₀ (τ.app Y)) _ (add_zero q) (add_zero 0) (add_zero q),
    ← Ext.comp_mapExactFunctor α F₁ F₂,
    Ext.comp_assoc (Ext.mk₀ (a₂ ≫ F₂.map a₁)) (α.mapExactFunctor (F₁ ⋙ F₂)) (Ext.mk₀ (τ.app Y))
      (zero_add q) (add_zero q) (zero_add q),
    Ext.mapExactFunctor_comp_mk₀_natTransApp α τ,
    ← Ext.comp_assoc (Ext.mk₀ (a₂ ≫ F₂.map a₁)) (Ext.mk₀ (τ.app X)) _
      (zero_add 0) (zero_add q) (zero_add q),
    Ext.mk₀_comp_mk₀, assoc, hU]

private lemma ext_square_conj
    {C₁ C₂ C₃ C₄ : Type*} [Category* C₁] [Category* C₂] [Category* C₃] [Category* C₄]
    [Abelian C₁] [Abelian C₂] [Abelian C₃] [Abelian C₄]
    [HasExt.{u} C₁] [HasExt.{u} C₂] [HasExt.{u} C₃] [HasExt.{u} C₄]
    (F₁ : C₁ ⥤ C₂) (F₂ : C₂ ⥤ C₄) (G₁ : C₁ ⥤ C₃) (G₂ : C₃ ⥤ C₄)
    [F₁.Additive] [F₂.Additive] [G₁.Additive] [G₂.Additive]
    [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
    [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
    [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
    [PreservesFiniteLimits G₂] [PreservesFiniteColimits G₂]
    (τ : G₁ ⋙ G₂ ⟶ F₁ ⋙ F₂)
    {X Y : C₁} {U₂ V₂ : C₂} {U₃ V₃ : C₃} {U₄ V₄ : C₄} {q : ℕ}
    (α : Ext.{u} X Y q)
    (aF₁ : U₂ ⟶ F₁.obj X) (bF₁ : F₁.obj Y ⟶ V₂)
    (aF₂ : U₄ ⟶ F₂.obj U₂) (bF₂ : F₂.obj V₂ ⟶ V₄)
    (aG₁ : U₃ ⟶ G₁.obj X) (bG₁ : G₁.obj Y ⟶ V₃)
    (aG₂ : U₄ ⟶ G₂.obj U₃) (bG₂ : G₂.obj V₃ ⟶ V₄)
    (hU : aG₂ ≫ G₂.map aG₁ ≫ τ.app X = aF₂ ≫ F₂.map aF₁)
    (hV : τ.app Y ≫ F₂.map bF₁ ≫ bF₂ = G₂.map bG₁ ≫ bG₂) :
    ((Ext.mk₀ aF₂).comp
      ((((Ext.mk₀ aF₁).comp (α.mapExactFunctor F₁) (zero_add q)).comp
        (Ext.mk₀ bF₁) (add_zero q)).mapExactFunctor F₂) (zero_add q)).comp
      (Ext.mk₀ bF₂) (add_zero q) =
    ((Ext.mk₀ aG₂).comp
      ((((Ext.mk₀ aG₁).comp (α.mapExactFunctor G₁) (zero_add q)).comp
        (Ext.mk₀ bG₁) (add_zero q)).mapExactFunctor G₂) (zero_add q)).comp
      (Ext.mk₀ bG₂) (add_zero q) := by
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero _ _ (Ext.mk₀ bF₂),
    Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ (F₂.map bF₁)),
    Ext.comp_assoc_of_third_deg_zero _ _ (Ext.mk₀ bG₂),
    Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ (G₂.map bG₁)),
    ← Ext.comp_assoc (Ext.mk₀ aF₂) _ ((Ext.mk₀ (F₂.map bF₁)).comp (Ext.mk₀ bF₂) (add_zero 0))
      (zero_add q) (add_zero q) (zero_add q),
    ← Ext.comp_assoc (Ext.mk₀ aF₂) (Ext.mk₀ (F₂.map aF₁)) _ (zero_add 0) (zero_add q) (zero_add q),
    ← Ext.comp_assoc (Ext.mk₀ aG₂) _ ((Ext.mk₀ (G₂.map bG₁)).comp (Ext.mk₀ bG₂) (add_zero 0))
      (zero_add q) (add_zero q) (zero_add q),
    ← Ext.comp_assoc (Ext.mk₀ aG₂) (Ext.mk₀ (G₂.map aG₁)) _ (zero_add 0) (zero_add q) (zero_add q),
    Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀,
    ← hU, ← assoc, ← Ext.mk₀_comp_mk₀ (aG₂ ≫ G₂.map aG₁),
    Ext.comp_assoc (Ext.mk₀ (aG₂ ≫ G₂.map aG₁)) (Ext.mk₀ (τ.app X)) _
      (zero_add 0) (zero_add q) (zero_add q),
    ← Ext.comp_mapExactFunctor α F₁ F₂, ← Ext.mapExactFunctor_comp_mk₀_natTransApp α τ,
    Ext.comp_mapExactFunctor α G₁ G₂,
    Ext.comp_assoc (Ext.mk₀ (aG₂ ≫ G₂.map aG₁)) _ (Ext.mk₀ (F₂.map bF₁ ≫ bF₂))
      (zero_add q) (add_zero q) (zero_add q),
    Ext.comp_assoc _ (Ext.mk₀ (τ.app Y)) (Ext.mk₀ (F₂.map bF₁ ≫ bF₂))
      (add_zero q) (add_zero 0) (add_zero q),
    Ext.mk₀_comp_mk₀, hV,
    ← Ext.comp_assoc (Ext.mk₀ (aG₂ ≫ G₂.map aG₁)) _ (Ext.mk₀ (G₂.map bG₁ ≫ bG₂))
      (zero_add q) (add_zero q) (zero_add q)]

/-- Action forgetting absorbs group restriction on `H^q_H(X, μ_n)`. -/
theorem equivForgetMuCohom_restrict {H₁ H₂ : Type u} [Group H₁] [Group H₂] {X : Scheme.{u}}
    (ρ : H₂ →* Aut X) (φ : H₁ →* H₂) (n q : ℕ) (x : Sheaf.H (muEquivEtaleSheaf H₂ X ρ n) q) :
    equivForgetMuCohom H₁ X (ρ.comp φ) n q (equivMuRestrict ρ φ n q x) =
      equivForgetMuCohom H₂ X ρ n q x := by
  let F₁ := equivSheafForget H₁ X (ρ.comp φ) Ab.{u}
  let F₂ := equivSheafForget H₂ X ρ Ab.{u}
  let R := equivSheafRestrict ρ φ Ab.{u}
  let eRF : R ⋙ F₁ ≅ F₂ := NatIso.ofComponents (fun F ↦
    ObjectProperty.isoMk (Presheaf.IsSheaf X.smallEtaleTopology)
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {_ _} _ ↦ by
        change F.obj.map _ ≫ 𝟙 _ = 𝟙 _ ≫ F.obj.map _; rw [comp_id, id_comp]; congr 1
        exact congrArg Quiver.Hom.op (EquivEtaleHom.hom_ext H₂ X ρ (map_one φ) rfl)))
    fun _ ↦ sh_ext fun _ ↦ (comp_id _).trans (id_comp _).symm
  let c₁ := equivConstForget H₁ X (ρ.comp φ)
  let c₂ := equivConstForget H₂ X ρ
  let cR := equivConstRestrict ρ φ ZU.{u}
  let adj := sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u}
  have hc : c₁ ≫ F₁.map cR ≫ eRF.hom.app _ = c₂ := by
    refine (adj.homEquiv _ _).injective ?_
    rw [adj.homEquiv_naturality_right c₁]
    change ((sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u}).homEquiv _ _ c₁) ≫
        (F₁.map cR).hom ≫ (eRF.hom.app _).hom =
      (sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u}).homEquiv _ _ c₂
    rw [homEquiv_equivConstForget H₁ X (ρ.comp φ), homEquiv_equivConstForget H₂ X ρ]
    refine NatTrans.ext <| funext fun U ↦ ?_
    have hcR := NatTrans.congr_app
      ((sheafificationAdjunction (ETop H₁ X (ρ.comp φ)) Ab.{u}).homEquiv_unit _ _ cR).symm
      (op ((forgetActionFunctor H₁ X (ρ.comp φ)).obj U.unop))
    have hcR0 : ((sheafificationAdjunction (ETop H₁ X (ρ.comp φ)) AddCommGrpCat.{u}).homEquiv
          _ _ cR).app (op ((forgetActionFunctor H₁ X (ρ.comp φ)).obj U.unop)) =
        (toSheafify (ETop H₂ X ρ) ((Functor.const _).obj ZU.{u})).app
          (op ((forgetActionFunctor H₂ X ρ).obj U.unop)) := by
      let eR := (sheafificationAdjunction (equivEtaleTopology H₁ X (ρ.comp φ))
        AddCommGrpCat.{u}).homEquiv
        ((Functor.const (EquivEtaleSite H₁ X (ρ.comp φ))ᵒᵖ).obj ZU.{u})
        ((equivSheafRestrict ρ φ AddCommGrpCat.{u}).obj
          ((constantSheaf (equivEtaleTopology H₂ X ρ) AddCommGrpCat.{u}).obj ZU.{u}))
      exact NatTrans.congr_app (eR.apply_symm_apply _)
        (op ((forgetActionFunctor H₁ X (ρ.comp φ)).obj U.unop))
    change ((toSheafify (ETop H₁ X (ρ.comp φ)) _).app _ ≫ cR.hom.app _) ≫ 𝟙 _ = _
    rw [comp_id]; exact hcR.trans hcR0
  have hμ : F₁.map (equivMuRestrictIso ρ φ n).hom ≫ (equivForgetMuIso H₁ X (ρ.comp φ) n).hom =
      eRF.hom.app (muEquivEtaleSheaf H₂ X ρ n) ≫ (equivForgetMuIso H₂ X ρ n).hom :=
    sh_ext fun _ ↦ ab_ext fun _ ↦ rfl
  change Sheaf.H.map (equivForgetMuIso H₁ X (ρ.comp φ) n).hom q
      (Sheaf.H.pullback F₁ c₁ _ q
        (Sheaf.H.map (equivMuRestrictIso ρ φ n).hom q (Sheaf.H.pullback R cR _ q x))) =
    Sheaf.H.map (equivForgetMuIso H₂ X ρ n).hom q (Sheaf.H.pullback F₂ c₂ _ q x)
  rw [Sheaf.H.map_apply, Sheaf.H.pullback_apply, Sheaf.H.map_apply, Sheaf.H.pullback_apply,
    Sheaf.H.map_apply, Sheaf.H.pullback_apply]
  exact ext_tri_conj R F₁ F₂ eRF.hom x cR (equivMuRestrictIso ρ φ n).hom c₁
    (equivForgetMuIso H₁ X (ρ.comp φ) n).hom c₂ (equivForgetMuIso H₂ X ρ n).hom hc hμ

private lemma monoidal_one_leftUnitor {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    {M : C} {M' : D} (eM : F.obj M ≅ M') :
    ((μIso F (𝟙_ C) M).inv ≫ ((εIso F).inv ⊗ₘ eM.hom)) ≫ (λ_ M').hom =
      F.map (λ_ M).hom ≫ eM.hom := by
  rw [assoc, tensorHom_def, assoc, leftUnitor_naturality, ← assoc, ← assoc]
  congr 1
  rw [← cancel_epi (F.map (λ_ M).inv), ← assoc, ← assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id]
  have h1 := Functor.OplaxMonoidal.oplax_left_unitality F M
  rw [assoc (F.map (λ_ M).inv)]
  change (F.map (λ_ M).inv ≫ δ F (𝟙_ C) M ≫ (η F ▷ F.obj M)) ≫ (λ_ (F.obj M)).hom = 𝟙 _
  rw [← h1, Iso.inv_hom_id]

/-- Action forgetting commutes with equivariant scheme pullback on `H^q_H(-, μ_n)`. -/
theorem equivForgetMuCohom_pullback {H : Type u} [Group H] {X Y : Scheme.{u}}
    {ρX : H →* Aut X} {ρY : H →* Aut Y} (f : X ⟶ Y)
    (hρ : ∀ h, (ρX h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom) (n q : ℕ)
    (x : Sheaf.H (muEquivEtaleSheaf H Y ρY n) q) :
    equivForgetMuCohom H X ρX n q (equivMuPullback f hρ n q x) =
      smallEtaleMuCohomologyPullback f n q (equivForgetMuCohom H Y ρY n q x) := by
  let FX := equivSheafForget H X ρX Ab.{u}; let FY := equivSheafForget H Y ρY Ab.{u}
  let uEq := equivBaseChangeFunctor f hρ
  let pbEq := uEq.sheafPullback Ab.{u} (ETop H Y ρY) (ETop H X ρX)
  let pfEq := uEq.sheafPushforwardContinuous Ab.{u} (ETop H Y ρY) (ETop H X ρX)
  let adjEq := uEq.sheafAdjunctionContinuous Ab.{u} (ETop H Y ρY) (ETop H X ρX)
  let pbEt := f.smallEtalePullback AddCommGrpCat.{u}
  let pfEt := f.smallEtalePushforward AddCommGrpCat.{u}
  let adjEt := f.smallEtaleAdjunction AddCommGrpCat.{u}
  let eS := forgetActionBaseChangeIso f hρ
  let ePF : pfEq ⋙ FY ≅ FX ⋙ pfEt :=
    NatIso.ofComponents (fun G ↦ ObjectProperty.isoMk (Presheaf.IsSheaf Y.smallEtaleTopology) <|
      NatIso.ofComponents (fun U ↦ G.obj.mapIso (eS.app U.unop).op) fun {U V} φ ↦ by
        change G.obj.map ((forgetActionFunctor H Y ρY ⋙ uEq).map φ.unop).op ≫
            G.obj.map (eS.hom.app V.unop).op =
          G.obj.map (eS.hom.app U.unop).op ≫
            G.obj.map ((f.smallEtaleBaseChange ⋙ forgetActionFunctor H X ρX).map φ.unop).op
        rw [← G.obj.map_comp, ← G.obj.map_comp, ← op_comp, ← op_comp,
          (eS.hom.naturality φ.unop).symm])
      fun {G₁ G₂} α ↦ sh_ext fun U ↦ (α.hom.naturality (eS.hom.app U.unop).op).symm
  let τ : FY ⋙ pbEt ⟶ pbEq ⋙ FX :=
    { app := fun G ↦ (adjEt.homEquiv (FY.obj G) (FX.obj (pbEq.obj G))).symm
        (FY.map (adjEq.unit.app G) ≫ ePF.hom.app (pbEq.obj G))
      naturality := fun {G₁ G₂} g ↦ (adjEt.homEquiv _ _).injective <| by
        dsimp only [Functor.comp_obj, Functor.comp_map]
        rw [adjEt.homEquiv_naturality_left, adjEt.homEquiv_naturality_right,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply, assoc,
          show ePF.hom.app (pbEq.obj G₁) ≫ pfEt.map (FX.map (pbEq.map g)) =
            FY.map (pfEq.map (pbEq.map g)) ≫ ePF.hom.app (pbEq.obj G₂) from
            (ePF.hom.naturality (pbEq.map g)).symm, ← assoc, ← FY.map_comp,
          show g ≫ adjEq.unit.app G₂ = adjEq.unit.app G₁ ≫ pfEq.map (pbEq.map g) from
            adjEq.unit.naturality g, FY.map_comp, assoc] }
  have hτ_mu : τ.app (muEquivEtaleSheaf H Y ρY n) ≫ FX.map (equivMuPullbackHom f hρ n) ≫
      (equivForgetMuIso H X ρX n).hom =
      pbEt.map (equivForgetMuIso H Y ρY n).hom ≫ smallEtaleMuPullbackHom f n := by
    refine (adjEt.homEquiv _ _).injective ?_
    rw [adjEt.homEquiv_naturality_right (τ.app _), adjEt.homEquiv_naturality_left,
      show adjEt.homEquiv _ _ (τ.app _) = _ from Equiv.apply_symm_apply _ _,
      pfEt.map_comp, assoc,
      show ePF.hom.app _ ≫ pfEt.map (FX.map (equivMuPullbackHom f hρ n)) ≫
          pfEt.map (equivForgetMuIso H X ρX n).hom =
        FY.map (pfEq.map (equivMuPullbackHom f hρ n)) ≫ ePF.hom.app _ ≫
          pfEt.map (equivForgetMuIso H X ρX n).hom from
        (ePF.hom.naturality_assoc (equivMuPullbackHom f hρ n) _).symm,
      ← FY.map_comp_assoc,
      show adjEq.unit.app _ ≫ pfEq.map (equivMuPullbackHom f hρ n) = equivMuPushforward f hρ n
        from (adjEq.homEquiv_unit ..).symm.trans (Equiv.apply_symm_apply _ _),
      show adjEt.homEquiv _ _ (smallEtaleMuPullbackHom f n) = smallEtaleMuPushforwardHom f n
        from Equiv.apply_symm_apply _ _]
    refine sh_ext fun U ↦ ab_ext fun u ↦ ?_
    apply congrArg Additive.ofMul; apply Subtype.ext; apply Units.ext
    change ((Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U.unop)).hom ≫
        pullback.fst U.unop.hom f).appTop.hom u.toMul.1.val =
      (f.smallEtaleStructureSheafPushforwardHom.hom.app U).hom u.toMul.1.val
    rfl
  have _ : (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  let cIsoEq := uEq.sheafPullbackConstantSheafIso AddCommGrpCat.{u} (ETop H Y ρY) (ETop H X ρX)
    (AddCommGrpCat.of (ULift.{u} ℤ))
  let cIsoEt : pbEt.obj ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))) ≅
      (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ)) :=
    f.smallEtaleBaseChange.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology (AddCommGrpCat.of (ULift.{u} ℤ))
  have hτ_c : f.smallEtaleConstantSheafComparison ≫ pbEt.map (equivConstForget H Y ρY) ≫
      τ.app ((constantSheaf (ETop H Y ρY) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))) =
      equivConstForget H X ρX ≫ FX.map cIsoEq.inv := by
    have hstep1 : cIsoEt.hom ≫ (equivConstForget H X ρX ≫ FX.map cIsoEq.inv) ≫ FX.map cIsoEq.hom =
        cIsoEt.hom ≫ equivConstForget H X ρX := by
      rw [assoc, ← FX.map_comp, Iso.inv_hom_id, FX.map_id, comp_id]
    have hL0 : cIsoEt.hom ≫ (f.smallEtaleConstantSheafComparison ≫
        pbEt.map (equivConstForget H Y ρY) ≫ τ.app _) ≫ FX.map cIsoEq.hom =
        pbEt.map (equivConstForget H Y ρY) ≫ τ.app _ ≫ FX.map cIsoEq.hom := by
      have hci : cIsoEt.hom ≫ f.smallEtaleConstantSheafComparison = 𝟙 _ := cIsoEt.hom_inv_id
      rw [← assoc, ← assoc, hci, id_comp, assoc]
    refine (cancel_epi cIsoEt.hom).mp <| (cancel_mono (FX.map cIsoEq.hom)).mp ?_
    refine (assoc _ _ _).trans <| (hL0.trans <| ?_).trans <|
      (hstep1.symm.trans (assoc _ _ _).symm)
    let adjJY := sheafificationAdjunction Y.smallEtaleTopology AddCommGrpCat.{u}
    let adjJX := sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u}
    refine ((adjJY.comp adjEt).homEquiv _ _).injective ?_
    have hRHS : ((adjJY.comp adjEt).homEquiv _ _)
        (cIsoEt.hom ≫ equivConstForget H X ρX) =
        Functor.whiskerLeft f.smallEtaleBaseChange.op
          (adjJX.homEquiv _ _ (equivConstForget H X ρX)) := by
      dsimp only [adjEt, cIsoEt, adjJY, adjJX]
      rw [f.smallEtaleAdjunction_def AddCommGrpCat.{u},
        f.smallEtaleBaseChange.sheafPullbackConstantSheafIso_hom]
      exact f.smallEtaleBaseChange.homEquiv_sheafPullbackConstantSheafHom_comp
        AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology
        (AddCommGrpCat.of (ULift.{u} ℤ)) (equivConstForget H X ρX)
    refine Eq.trans ?_ hRHS.symm
    rw [Adjunction.comp_homEquiv, Equiv.trans_apply]
    change (adjJY.homEquiv _ _) ((adjEt.homEquiv _ _)
      (pbEt.map (equivConstForget H Y ρY) ≫ τ.app _ ≫ FX.map cIsoEq.hom)) = _
    have hePF_c : ePF.hom.app (pbEq.obj _) ≫ pfEt.map (FX.map cIsoEq.hom) =
        FY.map (pfEq.map cIsoEq.hom) ≫ ePF.hom.app _ :=
      (ePF.hom.naturality cIsoEq.hom).symm
    rw [adjEt.homEquiv_naturality_left, adjEt.homEquiv_naturality_right (τ.app _),
      show adjEt.homEquiv _ _ (τ.app _) = _ from Equiv.apply_symm_apply _ _,
      assoc, hePF_c, ← FY.map_comp_assoc]
    have h2 := uEq.homEquiv_sheafPullbackConstantSheafHom_comp Ab.{u}
      (ETop H Y ρY) (ETop H X ρX) ZU.{u} (𝟙 _)
    rw [comp_id, Adjunction.comp_homEquiv, Equiv.trans_apply] at h2
    rw [adjJY.homEquiv_naturality_right]
    refine NatTrans.ext <| funext fun V ↦ ?_
    have hCFY := NatTrans.congr_app (homEquiv_equivConstForget H Y ρY) V
    have hCFX := NatTrans.congr_app (homEquiv_equivConstForget H X ρX)
      (f.smallEtaleBaseChange.op.obj V)
    let W := op ((forgetActionFunctor H Y ρY).obj V.unop)
    have h2W : ((sheafificationAdjunction (ETop H Y ρY) Ab.{u}).homEquiv _ _
        (adjEq.unit.app ((constantSheaf (ETop H Y ρY) Ab.{u}).obj ZU.{u}) ≫
          pfEq.map cIsoEq.hom)).app W =
        (toSheafify (ETop H X ρX) ((Functor.const _).obj ZU.{u})).app
          (op (uEq.obj ((forgetActionFunctor H Y ρY).obj V.unop))) := by
      have h1 := NatTrans.congr_app h2 W
      have hId : (((sheafificationAdjunction (ETop H X ρX) Ab.{u}).homEquiv _ _)
            (𝟙 ((presheafToSheaf (ETop H X ρX) Ab.{u}).obj ((Functor.const _).obj ZU.{u})))).app
          (uEq.op.obj W) =
          (toSheafify (ETop H X ρX) ((Functor.const _).obj ZU.{u})).app (uEq.op.obj W) :=
        NatTrans.congr_app ((sheafificationAdjunction (ETop H X ρX) Ab.{u}).homEquiv_id _) _
      have hEqU : adjEq.homEquiv _ _ cIsoEq.hom =
          adjEq.unit.app ((constantSheaf (ETop H Y ρY) Ab.{u}).obj ZU.{u}) ≫
            pfEq.map cIsoEq.hom := adjEq.homEquiv_unit _ _ _
      rw [← hEqU, uEq.sheafPullbackConstantSheafIso_hom]
      exact h1.trans hId
    have hL : (toSheafify (ETop H Y ρY) ((Functor.const _).obj ZU.{u})).app W ≫
        (adjEq.unit.app ((constantSheaf (ETop H Y ρY) Ab.{u}).obj ZU.{u}) ≫
          pfEq.map cIsoEq.hom).hom.app W =
        (toSheafify (ETop H X ρX) ((Functor.const _).obj ZU.{u})).app
          (op (uEq.obj ((forgetActionFunctor H Y ρY).obj V.unop))) :=
      (NatTrans.congr_app
        ((sheafificationAdjunction (ETop H Y ρY) Ab.{u}).homEquiv_unit _ _ _).symm W).trans h2W
    have hLHS : ((adjJY.homEquiv _ _ (equivConstForget H Y ρY)) ≫
          (S2P Y.smallEtaleTopology AddCommGrpCat.{u}).map
            (FY.map (adjEq.unit.app _ ≫ pfEq.map cIsoEq.hom) ≫ ePF.hom.app _)).app V =
        ((adjJY.homEquiv _ _ (equivConstForget H Y ρY)).app V ≫
          (adjEq.unit.app ((constantSheaf (ETop H Y ρY) Ab.{u}).obj ZU.{u}) ≫
            pfEq.map cIsoEq.hom).hom.app W) ≫
          ((constantSheaf (ETop H X ρX) Ab.{u}).obj ZU.{u}).obj.map (eS.hom.app V.unop).op :=
      (assoc _ _ _).symm
    have hRHS_V : (Functor.whiskerLeft f.smallEtaleBaseChange.op
          (adjJX.homEquiv _ _ (equivConstForget H X ρX))).app V =
        (toSheafify (ETop H X ρX) ((Functor.const _).obj ZU.{u})).app
          (op ((forgetActionFunctor H X ρX).obj (f.smallEtaleBaseChange.obj V.unop))) :=
      hCFX
    refine hLHS.trans (Eq.trans ?_ hRHS_V.symm)
    rw [hCFY]
    exact (congrArg (· ≫ _) hL).trans
      (((toSheafify (ETop H X ρX) ((Functor.const _).obj ZU.{u})).naturality
        (eS.hom.app V.unop).op).symm.trans (id_comp _))
  rw [smallEtaleMuCohomologyPullback_eq, f.smallEtaleCohomologyPullback_def]
  change Sheaf.H.map (equivForgetMuIso H X ρX n).hom q
      (Sheaf.H.pullback FX (equivConstForget H X ρX) _ q
        (Sheaf.H.map (equivMuPullbackHom f hρ n) q (Sheaf.H.pullback pbEq cIsoEq.inv _ q x))) =
    Sheaf.H.map (smallEtaleMuPullbackHom f n) q
      (Sheaf.H.pullback pbEt f.smallEtaleConstantSheafComparison _ q
        (Sheaf.H.map (equivForgetMuIso H Y ρY n).hom q
          (Sheaf.H.pullback FY (equivConstForget H Y ρY) _ q x)))
  rw [Sheaf.H.map_apply, Sheaf.H.pullback_apply, Sheaf.H.map_apply, Sheaf.H.pullback_apply,
    Sheaf.H.map_apply, Sheaf.H.pullback_apply, Sheaf.H.map_apply, Sheaf.H.pullback_apply]
  exact ext_square_conj pbEq FX FY pbEt τ x
    cIsoEq.inv (equivMuPullbackHom f hρ n)
    (equivConstForget H X ρX) (equivForgetMuIso H X ρX n).hom
    (equivConstForget H Y ρY) (equivForgetMuIso H Y ρY n).hom
    f.smallEtaleConstantSheafComparison (smallEtaleMuPullbackHom f n) hτ_c hτ_mu

private lemma equivModToAbEquiv_apply_eq {H : Type u} [Group H] {X : Scheme.{u}}
    {ρ : H →* Aut X} {n : ℕ} (F : EquivModSheaf H X ρ (ZModULift.{u} n)) (q : ℕ)
    (α : Ext (𝟙_ (EquivModSheaf H X ρ (ZModULift.{u} n))) F q) :
    equivModToAbEquiv F q α = equivModToAbHom F q α := rfl

private def equivModForgetCommIso {H : Type u} [Group H] {X : Scheme.{u}} {ρ : H →* Aut X}
    (n : ℕ) :
    equivModToAbFunctor H X ρ n ⋙ equivSheafForget H X ρ Ab.{u} ≅
      equivSheafForget H X ρ (ModuleCat.{u} (ZModLift.{u} n)) ⋙
        forgetModSheaf X (ZModLift.{u} n) :=
  NatIso.ofComponents (fun _ ↦ ObjectProperty.isoMk _ (Iso.refl _))
    fun _ ↦ sh_ext fun _ ↦ ab_ext fun _ ↦ rfl

private lemma equivForgetTateOne_hU {H : Type u} [Group H] {X : Scheme.{u}} {ρ : H →* Aut X}
    (n : ℕ) :
    let Λ := ZModLift.{u} n
    let FEq := equivSheafForget H X ρ (ModuleCat.{u} Λ)
    let U_et := forgetModSheaf X Λ
    let FAb := equivSheafForget H X ρ Ab.{u}
    equivConstForget H X ρ ≫ FAb.map (equivModToAbUnit H X ρ n) ≫
        (equivModForgetCommIso (H := H) (X := X) (ρ := ρ) n).hom.app (𝟙_ _) =
      constantIntToForgetUnit X Λ ≫ U_et.map (εIso FEq).hom := by
  intro Λ FEq U_et FAb
  let U_eq := equivModToAbFunctor H X ρ n
  let eF := equivModForgetCommIso (H := H) (X := X) (ρ := ρ) n
  let adj := sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u}
  let adjE := sheafificationAdjunction (ETop H X ρ) AddCommGrpCat.{u}
  refine (adj.homEquiv _ _).injective <| NatTrans.ext <| funext fun V ↦ ab_ext fun z ↦ ?_
  have hL := congrArg (fun τ : _ ⟶ (U_et.obj (FEq.obj (𝟙_ _))).obj ↦ (τ.app V).hom z)
    (adj.homEquiv_naturality_right (equivConstForget H X ρ)
      (FAb.map (equivModToAbUnit H X ρ n) ≫ eF.hom.app (𝟙_ _)))
  have hR := congrArg (fun τ : _ ⟶ (U_et.obj (FEq.obj (𝟙_ _))).obj ↦ (τ.app V).hom z)
    (adj.homEquiv_naturality_right (constantIntToForgetUnit X Λ) (U_et.map (εIso FEq).hom))
  have hCF : ((adj.homEquiv _ _ (equivConstForget H X ρ)).app V).hom z =
      ((toSheafify (ETop H X ρ) ((Functor.const _).obj ZU.{u})).app
        (op ((forgetActionFunctor H X ρ).obj V.unop))).hom z :=
    congrArg (fun τ : (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
        ((equivSheafForget H X ρ AddCommGrpCat.{u}).obj
          ((constantSheaf (equivEtaleTopology H X ρ) AddCommGrpCat.{u}).obj
            (AddCommGrpCat.of (ULift.{u} ℤ)))).obj ↦ (τ.app V).hom z)
      (homEquiv_equivConstForget H X ρ)
  let V' := op ((forgetActionFunctor H X ρ).obj V.unop)
  have hE1 : ((equivModToAbUnit H X ρ n).hom.app V').hom
      (((toSheafify (ETop H X ρ) ((Functor.const _).obj ZU.{u})).app V').hom z) =
      ((ε (S2P (ETop H X ρ) (MMod.{u} n))).app V').hom (z.down : Λ) := by
    have ht := congrArg (fun τ : _ ⟶ _ ↦ (τ.app V').hom z)
      (adjE.homEquiv_unit ((Functor.const _).obj ZU.{u}) _ (equivModToAbUnit H X ρ n))
    have hev : ((adjE.homEquiv _ _ (equivModToAbUnit H X ρ n)).app V').hom z =
        ((ε (S2P (ETop H X ρ) (MMod.{u} n))).app V').hom (z.down : Λ) :=
      congrArg (fun τ : _ ⟶ _ ↦ (τ.app V').hom z)
        ((adjE.homEquiv ((Functor.const (EquivEtaleSite H X ρ)ᵒᵖ).obj ZU.{u})
          (U_eq.obj (𝟙_ _))).apply_symm_apply _)
    exact ht.symm.trans hev
  let _ : (S2P X.smallEtaleTopology (MMod.{u} n)).LaxMonoidal :=
    (sheafificationAdjunction X.smallEtaleTopology (MMod.{u} n)).rightAdjointLaxMonoidal
  have hε := congrArg (fun σ : ModuleCat.of Λ Λ ⟶ _ ↦ σ.hom (z.down : Λ))
    (NatTrans.congr_app (equivSheafForget_ε_hom H X ρ Λ) V)
  have hR0 : ((adj.homEquiv _ _ (constantIntToForgetUnit X Λ)).app V).hom z =
      ((ε (S2P X.smallEtaleTopology (MMod.{u} n))).app V).hom (z.down : Λ) :=
    congrArg (fun τ : _ ⟶ _ ↦ (τ.app V).hom z)
      ((adj.homEquiv ((Functor.const X.Etaleᵒᵖ).obj ZU.{u})
        (U_et.obj (𝟙_ _))).apply_symm_apply _)
  refine hL.trans (Eq.trans ?_ hR.symm)
  change ((equivModToAbUnit H X ρ n).hom.app V').hom
      (((adj.homEquiv _ _ (equivConstForget H X ρ)).app V).hom z) =
    ((εIso FEq).hom.hom.app V).hom
      (((adj.homEquiv _ _ (constantIntToForgetUnit X Λ)).app V).hom z)
  rw [hCF, hE1, hR0]; exact hε.symm

private lemma equivForgetTateOne_hM {H : Type u} [Group H] {X : Scheme.{u}} {ρ : H →* Aut X}
    (n : ℕ) [NeZero n] :
    let Λ := ZModLift.{u} n
    let U_eq := equivModToAbFunctor H X ρ n
    let U_et := forgetModSheaf X Λ
    let FAb := equivSheafForget H X ρ Ab.{u}
    (equivModForgetCommIso (H := H) (X := X) (ρ := ρ) n).hom.app
        (tateTwistEquivSheaf H X ρ n 1) ≫
      U_et.map (equivSheafForgetTateIso H X ρ n 1).hom ≫ (smallEtaleTateTwistOneIso X n).hom =
      FAb.map (U_eq.map (λ_ (muModEquivSheaf H X ρ n)).hom ≫ (muModToAbIso H X ρ n).hom) ≫
        (equivForgetMuIso H X ρ n).hom := by
  intro Λ U_eq U_et FAb
  let FEq := equivSheafForget H X ρ (ModuleCat.{u} Λ)
  let eF := equivModForgetCommIso (H := H) (X := X) (ρ := ρ) n
  have hlu : (equivSheafForgetTateIso H X ρ n 1).hom ≫ (smallEtaleTateTwistModOneIso X n).hom =
      FEq.map (λ_ (muModEquivSheaf H X ρ n)).hom ≫ (equivSheafForgetMuModIso H X ρ n).hom :=
    monoidal_one_leftUnitor FEq (equivSheafForgetMuModIso H X ρ n)
  rw [smallEtaleTateTwistOneIso_eq, Iso.trans_hom, ← assoc (U_et.map _)]
  change eF.hom.app _ ≫ (U_et.map _ ≫ U_et.map (smallEtaleTateTwistModOneIso X n).hom) ≫ _ = _
  rw [← U_et.map_comp, hlu, U_et.map_comp, assoc, ← assoc (eF.hom.app _)]
  have hnat : eF.hom.app (tateTwistEquivSheaf H X ρ n 1) ≫
      U_et.map (FEq.map (λ_ (muModEquivSheaf H X ρ n)).hom) =
      FAb.map (U_eq.map (λ_ (muModEquivSheaf H X ρ n)).hom) ≫
        eF.hom.app (muModEquivSheaf H X ρ n) :=
    (eF.hom.naturality (λ_ (muModEquivSheaf H X ρ n)).hom).symm
  rw [hnat, assoc, FAb.map_comp, assoc]
  exact congrArg (FAb.map (U_eq.map (λ_ (muModEquivSheaf H X ρ n)).hom) ≫ ·)
    (sh_ext fun _ ↦ ab_ext fun _ ↦ rfl)

/-- Degree-`(q, 1)` compatibility relating action-forgetting on `EquivTateCohom` (via
`equivSheafForget`) to `equivForgetMuCohom` (via `equivTateOneToAbEquiv` and
`forgetModuleExtAddEquiv`). -/
theorem equivForgetTateOne_eq {H : Type u} [Group H] {X : Scheme.{u}} {ρ : H →* Aut X}
    (n q : ℕ) [NeZero n] (α : EquivTateCohom H X ρ n q 1) :
    let FEq := equivSheafForget H X ρ (ModuleCat.{u} (ZModLift.{u} n))
    Sheaf.H.map (smallEtaleTateTwistOneIso X n).hom q
      (forgetModuleExtAddEquiv X (ZModLift.{u} n) (smallEtaleTateTwistMod X n 1) q
        (((Ext.mk₀ (εIso FEq).hom).comp (α.mapExactFunctor FEq) (zero_add q)).comp
          (Ext.mk₀ (equivSheafForgetTateIso H X ρ n 1).hom) (add_zero q))) =
    equivForgetMuCohom H X ρ n q (equivTateOneToAbEquiv H X ρ n q α) := by
  let Λ := ZModLift.{u} n; let FEq := equivSheafForget H X ρ (ModuleCat.{u} Λ)
  let U_eq := equivModToAbFunctor H X ρ n; let U_et := forgetModSheaf X Λ
  let FAb := equivSheafForget H X ρ Ab.{u}
  let eF := equivModForgetCommIso (H := H) (X := X) (ρ := ρ) n
  have hU := equivForgetTateOne_hU (H := H) (X := X) (ρ := ρ) n
  have hM := equivForgetTateOne_hM (H := H) (X := X) (ρ := ρ) n
  let bF₁ : FEq.obj (tateTwistEquivSheaf H X ρ n 1) ⟶ smallEtaleTateTwistMod X n 1 :=
    (equivSheafForgetTateIso H X ρ n 1).hom
  let bF₂ : U_et.obj (smallEtaleTateTwistMod X n 1) ⟶ X.smallEtaleMu n :=
    (smallEtaleTateTwistOneIso X n).hom
  let x1 := ((Ext.mk₀ (εIso FEq).hom).comp (α.mapExactFunctor FEq) (zero_add q)).comp
    (Ext.mk₀ bF₁) (add_zero q)
  have hL : Sheaf.H.map (smallEtaleTateTwistOneIso X n).hom q
      (forgetModuleExtAddEquiv X Λ (smallEtaleTateTwistMod X n 1) q x1) =
      ((Ext.mk₀ (constantIntToForgetUnit X Λ)).comp (x1.mapExactFunctor U_et) (zero_add q)).comp
        (Ext.mk₀ bF₂) (add_zero q) :=
    (Sheaf.H.map_apply (smallEtaleTateTwistOneIso X n).hom _).trans
      (congrArg (fun β ↦ β.comp (Ext.mk₀ bF₂) (add_zero q))
        (forgetModuleExtAddEquiv_apply X Λ (smallEtaleTateTwistMod X n 1) q x1))
  have hR : equivForgetMuCohom H X ρ n q (equivTateOneToAbEquiv H X ρ n q α) =
      ((Ext.mk₀ (equivConstForget H X ρ)).comp
        ((((Ext.mk₀ (equivModToAbUnit H X ρ n)).comp (α.mapExactFunctor U_eq) (zero_add q)).comp
          (Ext.mk₀ (U_eq.map (λ_ _).hom ≫ (muModToAbIso H X ρ n).hom)) (add_zero q)).mapExactFunctor
          FAb) (zero_add q)).comp
        (Ext.mk₀ (equivForgetMuIso H X ρ n).hom) (add_zero q) := by
    change Sheaf.H.map (equivForgetMuIso H X ρ n).hom q
        (Sheaf.H.pullback FAb (equivConstForget H X ρ) _ q
          (Sheaf.H.map (U_eq.map (λ_ _).hom ≫ (muModToAbIso H X ρ n).hom) q
            (equivModToAbEquiv (tateTwistEquivSheaf H X ρ n 1) q α))) = _
    rw [Sheaf.H.map_apply, Sheaf.H.pullback_apply, Sheaf.H.map_apply, equivModToAbEquiv_apply_eq]
    rfl
  exact hL.trans ((ext_square_conj FEq U_et U_eq FAb eF.hom α
    (εIso FEq).hom bF₁ (constantIntToForgetUnit X Λ) bF₂
    (equivModToAbUnit H X ρ n) (U_eq.map (λ_ _).hom ≫ (muModToAbIso H X ρ n).hom)
    (equivConstForget H X ρ) (equivForgetMuIso H X ρ n).hom hU hM).trans hR.symm)

end EquivForgetBridge

end PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivForgetBridge
