/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import PaperLib.AlgebraicGeometry.TangentPositivity.SpreadSmooth

import TauCeti.AlgebraicGeometry.Modules.Pullback.Quasicoherent

/-!
# Spreading line-bundle trivializations to finitely generated subrings

This module provides `exists_fg_subring_spread_trivialization`: given a finitely generated subring
`R₀ ⊆ K` of a field `K`, a homogeneous ideal `I₀` in `R₀[X₀, …, X_M]`, and an invertible sheaf `T₀`
on `Proj (R₀[X₀, …, X_M] ⧸ I₀)` whose pullback along `Proj (K[X] ⧸ I) ⟶ Proj (R₀[X] ⧸ I₀)` is
trivial, there exists a finitely generated subring `R₂ ⊆ K` containing `R₀` over which the pullback
of `T₀` is already trivial.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry

noncomputable section

section TrivializationSpread

/-- If `M` is an invertible sheaf on `X` and `φ : 𝟙_ X.Modules ⟶ M`, `ψ : M ⟶ 𝟙_ X.Modules`
satisfy `φ ≫ ψ = 𝟙 _`, then `ψ ≫ φ = 𝟙 M` as well (so `φ` is an isomorphism). -/
private lemma comp_eq_id_of_comp_eq_id_unit {X : Scheme.{u}} {M : X.Modules}
    [TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) M]
    (φ : 𝟙_ X.Modules ⟶ M) (ψ : M ⟶ 𝟙_ X.Modules)
    (hφψ : φ ≫ ψ = 𝟙 (𝟙_ X.Modules)) : ψ ≫ φ = 𝟙 M := by
  obtain ⟨r, hr, -⟩ := Scheme.Modules.existsUnique_globalSectionsSmul_eq M (ψ ≫ φ)
  have hcomm : φ ≫ M.globalSectionsSmul r = (𝟙_ X.Modules).globalSectionsSmul r ≫ φ :=
    (Scheme.Modules.globalSectionsSmul_naturality φ r).symm
  have hsmul_id : (𝟙_ X.Modules).globalSectionsSmul r = 𝟙 (𝟙_ X.Modules) := by
    calc (𝟙_ X.Modules).globalSectionsSmul r
        = (𝟙_ X.Modules).globalSectionsSmul r ≫ (φ ≫ ψ) := by rw [hφψ, Category.comp_id]
      _ = ((𝟙_ X.Modules).globalSectionsSmul r ≫ φ) ≫ ψ := (Category.assoc _ _ _).symm
      _ = (φ ≫ M.globalSectionsSmul r) ≫ ψ := by rw [hcomm]
      _ = (φ ≫ (ψ ≫ φ)) ≫ ψ := by rw [hr]
      _ = ((φ ≫ ψ) ≫ φ) ≫ ψ := by rw [Category.assoc φ ψ φ]
      _ = 𝟙 (𝟙_ X.Modules) := by rw [hφψ, Category.id_comp, hφψ]
  have hr1 : r = 1 :=
    (Scheme.Modules.existsUnique_globalSectionsSmul_eq (𝟙_ X.Modules) (𝟙 _)).unique
      hsmul_id (Scheme.Modules.globalSectionsSmul_one _)
  rw [← hr, hr1, Scheme.Modules.globalSectionsSmul_one]

/-- On any scheme `Y`, given `M N : Y.Modules`, `ev : M ⊗ N ≅ 𝟙_ Y.Modules`, and global sections
`a : Γ(M, ⊤)` and `b : Γ(N, ⊤)`, the evaluation of `φ(a) ≫ ψ(b)` on `1 : Γ(Y, ⊤)` equals
`ev.hom.app ⊤ (μ (a ⊗ₜ b))`. -/
private lemma pairing_unitHom_eq_ev_mu {Y : Scheme.{u}} {M N : Y.Modules}
    (ev : M ⊗ N ≅ 𝟙_ Y.Modules) (a : Γ(M, ⊤)) (b : Γ(N, ⊤)) :
    let φ : 𝟙_ Y.Modules ⟶ M := M.unitHomEquivTop.symm a
    let β : 𝟙_ Y.Modules ⟶ N := N.unitHomEquivTop.symm b
    let ψ : M ⟶ 𝟙_ Y.Modules := (ρ_ M).inv ≫ (M ◁ β) ≫ ev.hom
    (φ ≫ ψ).app ⊤ (1 : Γ(Y, ⊤)) =
      ev.hom.app ⊤ (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) M N (a ⊗ₜ b)) := by
  intro φ β ψ
  let F := Scheme.Modules.sectionsFunctor (X := Y) ⊤
  have hcomp : φ ≫ (ρ_ M).inv ≫ (M ◁ β) = (ρ_ (𝟙_ Y.Modules)).inv ≫ (φ ⊗ₘ β) := by
    rw [← Category.assoc, MonoidalCategory.rightUnitor_inv_naturality φ, Category.assoc,
      ← MonoidalCategory.tensorHom_def]
  have h1 : (φ ≫ ψ).app ⊤ (1 : Γ(Y, ⊤)) =
      ev.hom.app ⊤ (((ρ_ (𝟙_ Y.Modules)).inv ≫ (φ ⊗ₘ β)).app ⊤ (1 : Γ(Y, ⊤))) := by
    have hassoc : φ ≫ ψ = ((ρ_ (𝟙_ Y.Modules)).inv ≫ (φ ⊗ₘ β)) ≫ ev.hom := by
      calc φ ≫ (ρ_ M).inv ≫ (M ◁ β) ≫ ev.hom
          = (φ ≫ (ρ_ M).inv ≫ (M ◁ β)) ≫ ev.hom := by simp only [Category.assoc]
        _ = ((ρ_ (𝟙_ Y.Modules)).inv ≫ (φ ⊗ₘ β)) ≫ ev.hom := by rw [hcomp]
    rw [hassoc, Scheme.Modules.Hom.comp_app]
    rfl
  rw [h1]
  congr 1
  let oneF : F.obj (𝟙_ Y.Modules) := (1 : Γ(Y, ⊤))
  have hru := congrArg (fun f ↦ f (oneF ⊗ₜ[Γ(Y, ⊤)] (1 : Γ(Y, ⊤))))
    (Functor.LaxMonoidal.right_unitality F (𝟙_ Y.Modules))
  have hε : Functor.LaxMonoidal.ε F (1 : Γ(Y, ⊤)) = oneF := by
    rw [Scheme.Modules.sectionsFunctor_ε ⊤]; rfl
  have hμ11 : (F.map (ρ_ (𝟙_ Y.Modules)).hom)
      (Functor.LaxMonoidal.μ F (𝟙_ Y.Modules) (𝟙_ Y.Modules)
        (oneF ⊗ₜ[Γ(Y, ⊤)] oneF)) = oneF := by
    rw [ModuleCat.MonoidalCategory.rightUnitor_hom_apply,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      ModuleCat.MonoidalCategory.whiskerLeft_apply, hε, one_smul] at hru
    exact hru.symm
  have hρ1 : (F.map (ρ_ (𝟙_ Y.Modules)).inv) (1 : Γ(Y, ⊤)) =
      Functor.LaxMonoidal.μ F (𝟙_ Y.Modules) (𝟙_ Y.Modules)
        (oneF ⊗ₜ[Γ(Y, ⊤)] oneF) := by
    calc (F.map (ρ_ (𝟙_ Y.Modules)).inv) oneF
        = (F.map (ρ_ (𝟙_ Y.Modules)).inv) ((F.map (ρ_ (𝟙_ Y.Modules)).hom)
            (Functor.LaxMonoidal.μ F (𝟙_ Y.Modules) (𝟙_ Y.Modules)
              (oneF ⊗ₜ[Γ(Y, ⊤)] oneF))) := by rw [hμ11]
      _ = (F.map ((ρ_ (𝟙_ Y.Modules)).hom ≫ (ρ_ (𝟙_ Y.Modules)).inv))
            (Functor.LaxMonoidal.μ F (𝟙_ Y.Modules) (𝟙_ Y.Modules)
              (oneF ⊗ₜ[Γ(Y, ⊤)] oneF)) := by rw [F.map_comp]; rfl
      _ = Functor.LaxMonoidal.μ F (𝟙_ Y.Modules) (𝟙_ Y.Modules)
            (oneF ⊗ₜ[Γ(Y, ⊤)] oneF) := by rw [Iso.hom_inv_id, F.map_id]; rfl
  have hnat := congrArg (fun f ↦ f (oneF ⊗ₜ[Γ(Y, ⊤)] oneF))
    (Functor.LaxMonoidal.μ_natural F φ β)
  have hφ1 : (F.map φ) oneF = a :=
    (Scheme.Modules.unitHomEquivTop_apply M φ).symm.trans (M.unitHomEquivTop.apply_symm_apply a)
  have hβ1 : (F.map β) oneF = b :=
    (Scheme.Modules.unitHomEquivTop_apply N β).symm.trans (N.unitHomEquivTop.apply_symm_apply b)
  change (F.map (φ ⊗ₘ β)) ((F.map (ρ_ (𝟙_ Y.Modules)).inv) (1 : Γ(Y, ⊤))) = _
  rw [hρ1]
  change (Functor.LaxMonoidal.μ F (𝟙_ Y.Modules) (𝟙_ Y.Modules) ≫ F.map (φ ⊗ₘ β))
    (oneF ⊗ₜ[Γ(Y, ⊤)] oneF) = _
  rw [← hnat]
  change (Functor.LaxMonoidal.μ F M N) ((F.map φ) oneF ⊗ₜ (F.map β) oneF) = _
  rw [hφ1, hβ1]

private lemma pullbackObjUnitIso_appTop_pullbackSections {X Y : Scheme.{u}} (g : Y ⟶ X)
    (f : Γ(X, ⊤)) :
    (Scheme.Modules.pullbackObjUnitIso g).hom.app ⊤ (g.pullbackSections (𝟙_ X.Modules) ⊤ f) =
      g.appTop f := by
  have h := g.pullbackObjUnitIso_hom_app_pullbackSections_ε ⊤ f
  rw [Scheme.Modules.sectionsFunctor_ε, Scheme.Modules.sectionsFunctor_ε] at h
  exact h

/-- The pulled-back evaluation isomorphism `g^* L ⊗ g^* L^∨ ≅ 𝟙_ Y.Modules`. -/
private def pullbackEvaluationDualIso {X Y : Scheme.{u}} (g : Y ⟶ X) (L : InvertibleSheaf X) :
    (Scheme.Modules.pullback g).obj L.obj ⊗ (Scheme.Modules.pullback g).obj L.obj.dual ≅
      𝟙_ Y.Modules :=
  let _ : IsIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) L.obj L.obj.dual) :=
    Scheme.Modules.isIso_pullback_δ_of_isQuasicoherent g L.obj L.obj.dual
  (asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) L.obj L.obj.dual)).symm ≪≫
    (Scheme.Modules.pullback g).mapIso (InvertibleSheaf.evaluationDualIsoSheaf L) ≪≫
    Scheme.Modules.pullbackObjUnitIso g

private lemma pullback_ev_mu_pullbackSections {X Y : Scheme.{u}} (g : Y ⟶ X)
    (L : InvertibleSheaf X) (u : Γ(L.obj, ⊤)) (v : Γ(L.obj.dual, ⊤)) :
    (pullbackEvaluationDualIso g L).hom.app ⊤
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) _ _
          (g.pullbackSections L.obj ⊤ u ⊗ₜ g.pullbackSections L.obj.dual ⊤ v)) =
      g.appTop ((InvertibleSheaf.evaluationDualIsoSheaf L).hom.app ⊤
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) L.obj L.obj.dual (u ⊗ₜ v))) := by
  let _ : IsIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) L.obj L.obj.dual) :=
    Scheme.Modules.isIso_pullback_δ_of_isQuasicoherent g L.obj L.obj.dual
  let ev₀ : L.obj ⊗ L.obj.dual ≅ 𝟙_ X.Modules := InvertibleSheaf.evaluationDualIsoSheaf L
  let m₀ := Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) L.obj L.obj.dual (u ⊗ₜ v)
  have hδ : (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) L.obj L.obj.dual).app ⊤
      (g.pullbackSections (L.obj ⊗ L.obj.dual) ⊤ m₀) =
      Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) _ _
        (g.pullbackSections L.obj ⊤ u ⊗ₜ g.pullbackSections L.obj.dual ⊤ v) :=
    g.δ_app_pullbackSections_μ L.obj ⊤ L.obj.dual u v
  have hδ_inv : ((asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) L.obj
      L.obj.dual)).inv).app ⊤
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) _ _
        (g.pullbackSections L.obj ⊤ u ⊗ₜ g.pullbackSections L.obj.dual ⊤ v)) =
      g.pullbackSections (L.obj ⊗ L.obj.dual) ⊤ m₀ := by
    rw [← hδ]
    have hcomp := congrArg (fun α : (Scheme.Modules.pullback g).obj (L.obj ⊗ L.obj.dual) ⟶
        (Scheme.Modules.pullback g).obj (L.obj ⊗ L.obj.dual) ↦ α.app ⊤)
      (asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) L.obj L.obj.dual)).hom_inv_id
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app, asIso_hom] at hcomp
    have hcomp' := ConcreteCategory.congr_hom hcomp
      (g.pullbackSections (L.obj ⊗ L.obj.dual) ⊤ m₀)
    exact hcomp'
  have hnat : ((Scheme.Modules.pullback g).map ev₀.hom).app ⊤
      (g.pullbackSections (L.obj ⊗ L.obj.dual) ⊤ m₀) =
      g.pullbackSections (𝟙_ X.Modules) ⊤ (ev₀.hom.app ⊤ m₀) :=
    g.pullbackSections_naturality (L.obj ⊗ L.obj.dual) ⊤ ev₀.hom m₀
  change (Scheme.Modules.pullbackObjUnitIso g).hom.app ⊤
    (((Scheme.Modules.pullback g).map ev₀.hom).app ⊤
      (((asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) L.obj L.obj.dual)).inv).app ⊤
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) _ _
          (g.pullbackSections L.obj ⊤ u ⊗ₜ g.pullbackSections L.obj.dual ⊤ v)))) = _
  rw [hδ_inv, hnat]
  exact pullbackObjUnitIso_appTop_pullbackSections g (ev₀.hom.app ⊤ m₀)

private lemma ev_mu_sum_smul {Y : Scheme.{u}} {M N : Y.Modules}
    (ev : M ⊗ N ≅ 𝟙_ Y.Modules) {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (r : ι₁ → Γ(Y, ⊤)) (s : ι₂ → Γ(Y, ⊤)) (u : ι₁ → Γ(M, ⊤)) (v : ι₂ → Γ(N, ⊤)) :
    ev.hom.app ⊤ (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) M N
        ((∑ i : ι₁, r i • u i) ⊗ₜ[Γ(Y, ⊤)] (∑ j : ι₂, s j • v j))) =
      ∑ i : ι₁, ∑ j : ι₂, (r i * s j) •
        ev.hom.app ⊤ (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) M N
          (u i ⊗ₜ[Γ(Y, ⊤)] v j)) := by
  let f := (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) M N ≫
    (Scheme.Modules.sectionsFunctor ⊤).map ev.hom).hom
  let u' : ι₁ → (Scheme.Modules.sectionsFunctor ⊤).obj M := u
  let v' : ι₂ → (Scheme.Modules.sectionsFunctor ⊤).obj N := v
  change f ((∑ i : ι₁, r i • u' i) ⊗ₜ[Γ(Y, ⊤)] (∑ j : ι₂, s j • v' j)) =
    ∑ i : ι₁, ∑ j : ι₂, (r i * s j) • f (u' i ⊗ₜ[Γ(Y, ⊤)] v' j)
  rw [TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TensorProduct.smul_tmul, smul_smul, TensorProduct.tmul_smul, map_smul]

private lemma presheaf_map_leTop_preimage_top {X₀ X₁ : Scheme.{u}} (g : X₁ ⟶ X₀) (r : Γ(X₁, ⊤)) :
    X₁.presheaf.map (Opens.leTop (g ⁻¹ᵁ ⊤)).op r = r := by
  change X₁.presheaf.map (𝟙 (op (⊤ : X₁.Opens))) r = r
  rw [X₁.presheaf.map_id]
  rfl

private lemma baseRingToStructurePresheaf_app_preimage_top {S : Type u} [CommRing S]
    {X₀ X₁ : Scheme.{u}} [X₁.Over (Spec (.of S))] (g : X₁ ⟶ X₀) (c : S) :
    ((X₁.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ ⊤))).hom c =
      ((X₁.baseRingToStructurePresheaf S).app (op ⊤)).hom c := by
  have hnat := ConcreteCategory.congr_hom
    ((X₁.baseRingToStructurePresheaf S).naturality (Opens.leTop (g ⁻¹ᵁ ⊤)).op) c
  exact hnat.trans (presheaf_map_leTop_preimage_top g _)

private lemma smul_preimage_top {S : Type u} [CommRing S] {X₀ X₁ : Scheme.{u}}
    [X₁.Over (Spec (.of S))] (g : X₁ ⟶ X₀) (F : X₁.Modules) (c : S)
    (x : Γ(F, g ⁻¹ᵁ ⊤)) :
    ((X₁.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ ⊤))).hom c • x =
      ((X₁.baseRingToStructurePresheaf S).app (op ⊤)).hom c • x := by
  have hnat := ConcreteCategory.congr_hom
    ((X₁.baseRingToStructurePresheaf S).naturality (Opens.leTop (g ⁻¹ᵁ ⊤)).op) c
  change ((X₁.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ ⊤))).hom c • x =
    (X₁.presheaf.map (Opens.leTop (g ⁻¹ᵁ ⊤)).op
      (((X₁.baseRingToStructurePresheaf S).app (op ⊤)).hom c)) • x
  exact congrArg (· • x) hnat

private lemma exists_pairing_eq_one_of_iso {Y : Scheme.{u}} {M N : Y.Modules}
    (ev : M ⊗ N ≅ 𝟙_ Y.Modules) (e : M ≅ 𝟙_ Y.Modules) :
    ∃ (a : Γ(M, ⊤)) (b : Γ(N, ⊤)),
      ev.hom.app ⊤ (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) M N (a ⊗ₜ b)) =
        (1 : Γ(Y, ⊤)) := by
  let β : 𝟙_ Y.Modules ≅ N := ev.symm ≪≫ MonoidalCategory.whiskerRightIso e N ≪≫ λ_ N
  let a : Γ(M, ⊤) := M.unitHomEquivTop e.inv
  let b : Γ(N, ⊤) := N.unitHomEquivTop β.hom
  refine ⟨a, b, ?_⟩
  have hpair := pairing_unitHom_eq_ev_mu ev a b
  dsimp only at hpair
  rw [M.unitHomEquivTop.symm_apply_apply e.inv, N.unitHomEquivTop.symm_apply_apply β.hom] at hpair
  rw [← hpair]
  have hev_eq : (e.inv ▷ N) ≫ ev.hom = (λ_ N).hom ≫ β.inv := by
    dsimp only [β]
    simp only [Iso.trans_inv, Iso.symm_inv, MonoidalCategory.whiskerRightIso_inv,
      Category.assoc, Iso.hom_inv_id_assoc]
  have hcomp_id : e.inv ≫ (ρ_ M).inv ≫ (M ◁ β.hom) ≫ ev.hom = 𝟙 (𝟙_ Y.Modules) := by
    calc e.inv ≫ (ρ_ M).inv ≫ (M ◁ β.hom) ≫ ev.hom
        = (e.inv ≫ (ρ_ M).inv) ≫ (M ◁ β.hom) ≫ ev.hom := by rw [Category.assoc]
      _ = (ρ_ (𝟙_ Y.Modules)).inv ≫ (e.inv ▷ 𝟙_ Y.Modules) ≫ (M ◁ β.hom) ≫ ev.hom := by
          rw [MonoidalCategory.rightUnitor_inv_naturality e.inv, Category.assoc]
      _ = (ρ_ (𝟙_ Y.Modules)).inv ≫ (e.inv ⊗ₘ β.hom) ≫ ev.hom := by
          rw [← Category.assoc (e.inv ▷ _), ← MonoidalCategory.tensorHom_def]
      _ = (ρ_ (𝟙_ Y.Modules)).inv ≫ (𝟙_ Y.Modules ◁ β.hom) ≫ (e.inv ▷ N) ≫ ev.hom := by
          rw [MonoidalCategory.tensorHom_def', Category.assoc]
      _ = (ρ_ (𝟙_ Y.Modules)).inv ≫ (𝟙_ Y.Modules ◁ β.hom) ≫ (λ_ N).hom ≫ β.inv := by rw [hev_eq]
      _ = (ρ_ (𝟙_ Y.Modules)).inv ≫ ((λ_ (𝟙_ Y.Modules)).hom ≫ β.hom) ≫ β.inv := by
          rw [← Category.assoc (𝟙_ Y.Modules ◁ β.hom),
            MonoidalCategory.leftUnitor_naturality β.hom, Category.assoc]
      _ = (ρ_ (𝟙_ Y.Modules)).inv ≫ (λ_ (𝟙_ Y.Modules)).hom := by
          rw [Category.assoc, β.hom_inv_id, Category.comp_id]
      _ = 𝟙 (𝟙_ Y.Modules) := by rw [MonoidalCategory.unitors_equal, Iso.inv_hom_id]
  rw [hcomp_id]; rfl

private lemma nonempty_iso_unit_of_pairing_eq_one {Y : Scheme.{u}} {M N : Y.Modules}
    [TauCeti.SheafOfModules.IsInvertible (R := Y.ringCatSheaf) M]
    (ev : M ⊗ N ≅ 𝟙_ Y.Modules) (a : Γ(M, ⊤)) (b : Γ(N, ⊤))
    (h : ev.hom.app ⊤ (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) M N (a ⊗ₜ b)) =
      (1 : Γ(Y, ⊤))) : Nonempty (M ≅ 𝟙_ Y.Modules) := by
  let φ : 𝟙_ Y.Modules ⟶ M := M.unitHomEquivTop.symm a
  let β : 𝟙_ Y.Modules ⟶ N := N.unitHomEquivTop.symm b
  let ψ : M ⟶ 𝟙_ Y.Modules := (ρ_ M).inv ≫ (M ◁ β) ≫ ev.hom
  have hφψ_1 : (φ ≫ ψ).app ⊤ (1 : Γ(Y, ⊤)) = (1 : Γ(Y, ⊤)) := by
    rw [pairing_unitHom_eq_ev_mu ev a b]; exact h
  have hφψ : φ ≫ ψ = 𝟙 (𝟙_ Y.Modules) :=
    (𝟙_ Y.Modules).unitHomEquivTop.injective
      ((Scheme.Modules.unitHomEquivTop_apply (𝟙_ Y.Modules) (φ ≫ ψ)).trans
        (hφψ_1.trans (Scheme.Modules.unitHomEquivTop_apply (𝟙_ Y.Modules) (𝟙 (𝟙_ Y.Modules))).symm))
  exact ⟨⟨ψ, φ, comp_eq_id_of_comp_eq_id_unit φ ψ hφψ, hφψ⟩⟩

private lemma exists_span_pullbackSections_top_of_isPullback {R S : Type u} [CommRing R]
    [CommRing S] [Algebra R S] [Module.Flat R S] {X₀ X₁ : Scheme.{u}}
    [X₀.Over (Spec (.of R))] [X₁.Over (Spec (.of S))]
    [CompactSpace X₀] [QuasiSeparatedSpace X₀]
    {g : X₁ ⟶ X₀} (hpb : IsPullback g (X₁ ↘ Spec (.of S)) (X₀ ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (P : X₀.Modules) [P.IsQuasicoherent]
    (s : Γ((Scheme.Modules.pullback g).obj P, ⊤)) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → S) (u : ι → Γ(P, ⊤)),
      s = ∑ i : ι,
        ((X₁.baseRingToStructurePresheaf S).app (op ⊤)).hom (c i) •
          g.pullbackSections P ⊤ (u i) := by
  let _ : Algebra R Γ(X₀, ⊤) := ((X₀.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  let _ : Algebra S Γ(X₁, g ⁻¹ᵁ ⊤) :=
    ((X₁.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ ⊤))).hom.toAlgebra
  let _ : Module R Γ(P, ⊤) := Module.compHom Γ(P, ⊤) (algebraMap R Γ(X₀, ⊤))
  let _ : Module S Γ((Scheme.Modules.pullback g).obj P, g ⁻¹ᵁ ⊤) :=
    Module.compHom _ (algebraMap S Γ(X₁, g ⁻¹ᵁ ⊤))
  let _ : Module R Γ((Scheme.Modules.pullback g).obj P, g ⁻¹ᵁ ⊤) :=
    Module.compHom _ (algebraMap R S)
  have _ : IsScalarTower R Γ(X₀, ⊤) Γ(P, ⊤) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have _ : IsScalarTower S Γ(X₁, g ⁻¹ᵁ ⊤) Γ((Scheme.Modules.pullback g).obj P, g ⁻¹ᵁ ⊤) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have _ : IsScalarTower R S Γ((Scheme.Modules.pullback g).obj P, g ⁻¹ᵁ ⊤) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hcomp_uc : IsCompact ((⊤ : X₀.Opens) : Set X₀) := by simpa using isCompact_univ (X := X₀)
  have hcomp_qs : IsQuasiSeparated ((⊤ : X₀.Opens) : Set X₀) := by
    simpa using isQuasiSeparated_univ (α := X₀)
  have hbc := g.isBaseChange_pullbackSections_of_isQuasiSeparated P hpb hcomp_uc hcomp_qs
  have hbase : ∀ z : S ⊗[R] Γ(P, ⊤),
      ∃ (ι : Type) (_ : Fintype ι) (c : ι → S) (u : ι → Γ(P, ⊤)),
        hbc.equiv z = ∑ i : ι,
          ((X₁.baseRingToStructurePresheaf S).app (op ⊤)).hom (c i) •
            g.pullbackSections P ⊤ (u i) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c u =>
      refine ⟨PUnit, inferInstance, fun _ ↦ c, fun _ ↦ u, ?_⟩
      rw [IsBaseChange.equiv_tmul, Scheme.Hom.pullbackSectionsBaseLinear_apply,
        Fintype.sum_unique]
      exact (IsScalarTower.algebraMap_smul Γ(X₁, g ⁻¹ᵁ ⊤) c (g.pullbackSections P ⊤ u)).symm.trans
        (smul_preimage_top g ((Scheme.Modules.pullback g).obj P) c (g.pullbackSections P ⊤ u))
    | add z₁ z₂ ih₁ ih₂ =>
      obtain ⟨ι₁, _, c₁, u₁, h₁⟩ := ih₁
      obtain ⟨ι₂, _, c₂, u₂, h₂⟩ := ih₂
      refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim c₁ c₂, Sum.elim u₁ u₂, ?_⟩
      rw [map_add, h₁, h₂, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
  obtain ⟨z, hz⟩ := hbc.equiv.surjective s
  obtain ⟨ι, hF, c, u, h⟩ := hbase z
  exact ⟨ι, hF, c, u, hz.symm.trans h⟩

private lemma exists_pair_spans_of_mk_pullback_eq_one {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] {X₀ X₁ : Scheme.{u}}
    [X₀.Over (Spec (.of R))] [X₁.Over (Spec (.of S))]
    [CompactSpace X₀] [QuasiSeparatedSpace X₀]
    {g : X₁ ⟶ X₀} (hpb : IsPullback g (X₁ ↘ Spec (.of S)) (X₀ ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (T₀ : InvertibleSheaf X₀)
    (hT : LineBundleClass.mk ((InvertibleSheaf.pullback g).obj T₀) = 1) :
    ∃ (ι₁ ι₂ : Type) (_ : Fintype ι₁) (_ : Fintype ι₂)
      (c : ι₁ → S) (d : ι₂ → S) (u : ι₁ → Γ(T₀.obj, ⊤)) (v : ι₂ → Γ(T₀.obj.dual, ⊤)),
      ∑ i : ι₁, ∑ j : ι₂,
        ((X₁.baseRingToStructurePresheaf S).app (op ⊤)).hom (c i * d j) *
          g.appTop ((InvertibleSheaf.evaluationDualIsoSheaf T₀).hom.app ⊤
            (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) T₀.obj T₀.obj.dual
              (u i ⊗ₜ v j))) = (1 : Γ(X₁, ⊤)) := by
  obtain ⟨e⟩ := LineBundleClass.mk_eq_one_iff.mp hT
  let e₁ : (Scheme.Modules.pullback g).obj T₀.obj ≅ 𝟙_ X₁.Modules :=
    (eqToIso (InvertibleSheaf.pullback_obj_obj g T₀)).symm ≪≫ e
  obtain ⟨a₁, b₁, hpair⟩ := exists_pairing_eq_one_of_iso (pullbackEvaluationDualIso g T₀) e₁
  have _ : T₀.obj.dual.IsQuasicoherent := by rw [← InvertibleSheaf.dual_obj T₀]; infer_instance
  obtain ⟨ι₁, _, c, u, ha₁⟩ := exists_span_pullbackSections_top_of_isPullback hpb T₀.obj a₁
  obtain ⟨ι₂, _, d, v, hb₁⟩ := exists_span_pullbackSections_top_of_isPullback hpb T₀.obj.dual b₁
  refine ⟨ι₁, ι₂, inferInstance, inferInstance, c, d, u, v, ?_⟩
  let r₁ : ι₁ → Γ(X₁, ⊤) := fun i ↦
    X₁.presheaf.map (Opens.leTop (g ⁻¹ᵁ ⊤)).op
      (((X₁.baseRingToStructurePresheaf S).app (op ⊤)).hom (c i))
  let s₁ : ι₂ → Γ(X₁, ⊤) := fun j ↦
    X₁.presheaf.map (Opens.leTop (g ⁻¹ᵁ ⊤)).op
      (((X₁.baseRingToStructurePresheaf S).app (op ⊤)).hom (d j))
  have h1 : (1 : Γ(X₁, ⊤)) = ∑ i : ι₁, ∑ j : ι₂, (r₁ i * s₁ j) •
      (pullbackEvaluationDualIso g T₀).hom.app ⊤
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) _ _
          (g.pullbackSections T₀.obj ⊤ (u i) ⊗ₜ
            g.pullbackSections T₀.obj.dual ⊤ (v j))) :=
    hpair.symm.trans (by
      rw [ha₁, hb₁]
      exact ev_mu_sum_smul (pullbackEvaluationDualIso g T₀) r₁ s₁
        (fun i ↦ g.pullbackSections T₀.obj ⊤ (u i))
        (fun j ↦ g.pullbackSections T₀.obj.dual ⊤ (v j)))
  refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_).trans h1.symm
  rw [pullback_ev_mu_pullbackSections g T₀ (u i) (v j), map_mul]
  dsimp only [r₁, s₁]
  rw [presheaf_map_leTop_preimage_top, presheaf_map_leTop_preimage_top]
  exact (smul_eq_mul _ _).symm

private lemma mk_pullback_eq_one_of_sum_eq_one {S : Type u} [CommRing S] {X₀ X₂ : Scheme.{u}}
    [X₂.Over (Spec (.of S))] (g₂ : X₂ ⟶ X₀) (T₀ : InvertibleSheaf X₀)
    {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (c : ι₁ → S) (d : ι₂ → S) (u : ι₁ → Γ(T₀.obj, ⊤)) (v : ι₂ → Γ(T₀.obj.dual, ⊤))
    (hsum : ∑ i : ι₁, ∑ j : ι₂,
      ((X₂.baseRingToStructurePresheaf S).app (op ⊤)).hom (c i * d j) *
        g₂.appTop ((InvertibleSheaf.evaluationDualIsoSheaf T₀).hom.app ⊤
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) T₀.obj T₀.obj.dual
            (u i ⊗ₜ v j))) = (1 : Γ(X₂, ⊤))) :
    LineBundleClass.mk ((InvertibleSheaf.pullback g₂).obj T₀) = 1 := by
  let a₂ : Γ((Scheme.Modules.pullback g₂).obj T₀.obj, ⊤) :=
    ∑ i : ι₁, ((X₂.baseRingToStructurePresheaf S).app (op ⊤)).hom (c i) •
      g₂.pullbackSections T₀.obj ⊤ (u i)
  let b₂ : Γ((Scheme.Modules.pullback g₂).obj T₀.obj.dual, ⊤) :=
    ∑ j : ι₂, ((X₂.baseRingToStructurePresheaf S).app (op ⊤)).hom (d j) •
      g₂.pullbackSections T₀.obj.dual ⊤ (v j)
  let r₂ : ι₁ → Γ(X₂, ⊤) := fun i ↦
    X₂.presheaf.map (Opens.leTop (g₂ ⁻¹ᵁ ⊤)).op
      (((X₂.baseRingToStructurePresheaf S).app (op ⊤)).hom (c i))
  let s₂ : ι₂ → Γ(X₂, ⊤) := fun j ↦
    X₂.presheaf.map (Opens.leTop (g₂ ⁻¹ᵁ ⊤)).op
      (((X₂.baseRingToStructurePresheaf S).app (op ⊤)).hom (d j))
  have hpair₂ : (pullbackEvaluationDualIso g₂ T₀).hom.app ⊤
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) _ _ (a₂ ⊗ₜ b₂)) =
      (1 : Γ(X₂, ⊤)) := by
    refine (ev_mu_sum_smul (pullbackEvaluationDualIso g₂ T₀) r₂ s₂
      (fun i ↦ g₂.pullbackSections T₀.obj ⊤ (u i))
      (fun j ↦ g₂.pullbackSections T₀.obj.dual ⊤ (v j))).trans ?_
    refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_).trans hsum
    rw [pullback_ev_mu_pullbackSections g₂ T₀ (u i) (v j), map_mul]
    dsimp only [r₂, s₂]
    rw [presheaf_map_leTop_preimage_top, presheaf_map_leTop_preimage_top]
    rfl
  have _ : TauCeti.SheafOfModules.IsInvertible (R := X₂.ringCatSheaf)
      ((Scheme.Modules.pullback g₂).obj T₀.obj) := by
    rw [← InvertibleSheaf.pullback_obj_obj g₂ T₀]
    exact ((InvertibleSheaf.pullback g₂).obj T₀).property
  obtain ⟨e₂⟩ := nonempty_iso_unit_of_pairing_eq_one (pullbackEvaluationDualIso g₂ T₀) a₂ b₂ hpair₂
  rw [LineBundleClass.mk_eq_one_iff]
  exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj g₂ T₀) ≪≫ e₂⟩

private lemma cancelBaseChange_tmul_sub_eq_zero {K : Type u} [Field K]
    {R₀ R₁ : Subring K} (hR₀₁ : R₀ ≤ R₁) {M : Type u} [AddCommGroup M] [Module R₀ M]
    {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (a : ι₁ → ι₂ → R₁) (w : ι₁ → ι₂ → M) (m₀ : M)
    (hK : (∑ i : ι₁, ∑ j : ι₂, (a i j : K) ⊗ₜ[R₀] w i j) - (1 : K) ⊗ₜ[R₀] m₀ = 0) :
    let _ : Algebra R₀ R₁ := (Subring.inclusion hR₀₁).toAlgebra
    (1 : K) ⊗ₜ[R₁] ((∑ i : ι₁, ∑ j : ι₂, a i j ⊗ₜ[R₀] w i j) - (1 : R₁) ⊗ₜ[R₀] m₀) = 0 := by
  let _ : Algebra R₀ R₁ := (Subring.inclusion hR₀₁).toAlgebra
  have _ : IsScalarTower R₀ R₁ K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let eAssoc : K ⊗[R₁] (R₁ ⊗[R₀] M) ≃ₗ[K] K ⊗[R₀] M :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange R₀ R₁ K K M
  apply eAssoc.injective
  rw [map_zero, TensorProduct.tmul_sub, map_sub, TensorProduct.tmul_sum, map_sum]
  have h1 : ∀ i : ι₁, eAssoc ((1 : K) ⊗ₜ[R₁] (∑ j : ι₂, a i j ⊗ₜ[R₀] w i j)) =
      ∑ j : ι₂, (a i j : K) ⊗ₜ[R₀] w i j := fun i ↦ by
    rw [TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [eAssoc, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Algebra.smul_def,
      mul_one]
    rfl
  have h2 : eAssoc ((1 : K) ⊗ₜ[R₁] ((1 : R₁) ⊗ₜ[R₀] m₀)) = (1 : K) ⊗ₜ[R₀] m₀ := by
    simp only [eAssoc, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Algebra.smul_def,
      mul_one, map_one]
  rw [Finset.sum_congr rfl (fun i _ ↦ h1 i), h2]
  exact hK

private lemma globalSections_baseChange_sub_eq_zero {K : Type u} [Field K]
    (R₀ : Subring K) {X₀ XK : Scheme.{u}} [X₀.Over (Spec (.of R₀))] [XK.Over (Spec (.of K))]
    [CompactSpace X₀] [QuasiSeparatedSpace X₀]
    {gK : XK ⟶ X₀} (hpb : IsPullback gK (XK ↘ Spec (.of K)) (X₀ ↘ Spec (.of R₀))
      (Spec.map (CommRingCat.ofHom (algebraMap R₀ K))))
    {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (a : ι₁ → ι₂ → K) (w : ι₁ → ι₂ → Γ(X₀, ⊤))
    (hsumK : ∑ i : ι₁, ∑ j : ι₂,
      ((XK.baseRingToStructurePresheaf K).app (op ⊤)).hom (a i j) * gK.appTop (w i j) =
      (1 : Γ(XK, ⊤))) :
    let _ : Algebra R₀ Γ(X₀, ⊤) := ((X₀.baseRingToStructurePresheaf R₀).app (op ⊤)).hom.toAlgebra
    (∑ i : ι₁, ∑ j : ι₂, a i j ⊗ₜ[R₀] w i j) - (1 : K) ⊗ₜ[R₀] (1 : Γ(X₀, ⊤)) = 0 := by
  have _ : Module.Flat R₀ K := flat_of_subring_field R₀
  let _ : Algebra R₀ Γ(X₀, ⊤) := ((X₀.baseRingToStructurePresheaf R₀).app (op ⊤)).hom.toAlgebra
  let _ : Algebra K Γ(XK, gK ⁻¹ᵁ ⊤) :=
    ((XK.baseRingToStructurePresheaf K).app (op (gK ⁻¹ᵁ ⊤))).hom.toAlgebra
  let _ : Module R₀ Γ(𝟙_ X₀.Modules, ⊤) := Module.compHom _ (algebraMap R₀ Γ(X₀, ⊤))
  let _ : Module K Γ((Scheme.Modules.pullback gK).obj (𝟙_ X₀.Modules), gK ⁻¹ᵁ ⊤) :=
    Module.compHom _ (algebraMap K Γ(XK, gK ⁻¹ᵁ ⊤))
  let _ : Module R₀ Γ((Scheme.Modules.pullback gK).obj (𝟙_ X₀.Modules), gK ⁻¹ᵁ ⊤) :=
    Module.compHom _ (algebraMap R₀ K)
  have _ : IsScalarTower R₀ Γ(X₀, ⊤) Γ(𝟙_ X₀.Modules, ⊤) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have _ : IsScalarTower K Γ(XK, gK ⁻¹ᵁ ⊤)
      Γ((Scheme.Modules.pullback gK).obj (𝟙_ X₀.Modules), gK ⁻¹ᵁ ⊤) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have _ : IsScalarTower R₀ K Γ((Scheme.Modules.pullback gK).obj (𝟙_ X₀.Modules), gK ⁻¹ᵁ ⊤) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let eUnit : Γ(X₀, ⊤) ≃ₗ[R₀] Γ(𝟙_ X₀.Modules, ⊤) :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcomp_uc : IsCompact ((⊤ : X₀.Opens) : Set X₀) := by simpa using isCompact_univ (X := X₀)
  have hcomp_qs : IsQuasiSeparated ((⊤ : X₀.Opens) : Set X₀) := by
    simpa using isQuasiSeparated_univ (α := X₀)
  have _ : (𝟙_ X₀.Modules).IsQuasicoherent := TauCeti.AlgebraicGeometry.isQuasicoherent_unit X₀
  have hbcU := gK.isBaseChange_pullbackSections_of_isQuasiSeparated (𝟙_ X₀.Modules)
    hpb hcomp_uc hcomp_qs
  let eK : K ⊗[R₀] Γ(X₀, ⊤) ≃ₗ[K]
      Γ((Scheme.Modules.pullback gK).obj (𝟙_ X₀.Modules), gK ⁻¹ᵁ ⊤) :=
    (eUnit.baseChange R₀ K _ _).trans hbcU.equiv
  let φ : Γ((Scheme.Modules.pullback gK).obj (𝟙_ X₀.Modules), gK ⁻¹ᵁ ⊤) →+ Γ(XK, ⊤) :=
    ((Scheme.Modules.pullbackObjUnitIso gK).hom.app ⊤).hom
  have hterm : ∀ (c : K) (f : Γ(X₀, ⊤)),
      φ (eK (c ⊗ₜ[R₀] f)) =
        ((XK.baseRingToStructurePresheaf K).app (op ⊤)).hom c * gK.appTop f := fun c f ↦ by
    change φ (hbcU.equiv (c ⊗ₜ[R₀] eUnit f)) = _
    rw [IsBaseChange.equiv_tmul, Scheme.Hom.pullbackSectionsBaseLinear_apply,
      ← IsScalarTower.algebraMap_smul Γ(XK, gK ⁻¹ᵁ ⊤) c
        (gK.pullbackSections (𝟙_ X₀.Modules) ⊤ (eUnit f))]
    change φ (((XK.baseRingToStructurePresheaf K).app (op (gK ⁻¹ᵁ ⊤))).hom c •
        gK.pullbackSections (𝟙_ X₀.Modules) ⊤ f) = _
    rw [baseRingToStructurePresheaf_app_preimage_top gK c]
    let y : Γ((Scheme.Modules.pullback gK).obj (𝟙_ X₀.Modules), ⊤) :=
      gK.pullbackSections (𝟙_ X₀.Modules) ⊤ f
    change (Scheme.Modules.pullbackObjUnitIso gK).hom.app ⊤
      ((((XK.baseRingToStructurePresheaf K).app (op ⊤)).hom c) • y) = _
    rw [Scheme.Modules.Hom.app_smul, pullbackObjUnitIso_appTop_pullbackSections]
    rfl
  have heq_img : φ (eK ((∑ i : ι₁, ∑ j : ι₂, a i j ⊗ₜ[R₀] w i j) -
      (1 : K) ⊗ₜ[R₀] (1 : Γ(X₀, ⊤)))) = 0 := by
    rw [map_sub, map_sum, map_sub, map_sum]
    have hsum : ∑ i : ι₁, φ (eK (∑ j : ι₂, a i j ⊗ₜ[R₀] w i j)) =
        ∑ i : ι₁, ∑ j : ι₂,
          ((XK.baseRingToStructurePresheaf K).app (op ⊤)).hom (a i j) * gK.appTop (w i j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ hterm (a i j) (w i j)
    rw [hsum, hterm 1 1, map_one, map_one, mul_one, hsumK, sub_self]
  have hinj : Function.Injective φ :=
    (ConcreteCategory.bijective_of_isIso ((Scheme.Modules.pullbackObjUnitIso gK).hom.app ⊤)).1
  exact eK.injective (hinj (heq_img.trans (by rw [map_zero, map_zero])))

private lemma tmul_sub_eq_zero_of_isPullback {K : Type u} [Field K]
    {R₀ R₁ : Subring K} (hR₀₁ : R₀ ≤ R₁)
    {X₀ XK : Scheme.{u}} [X₀.Over (Spec (.of R₀))] [XK.Over (Spec (.of K))]
    [CompactSpace X₀] [QuasiSeparatedSpace X₀]
    {gK : XK ⟶ X₀} (hpb : IsPullback gK (XK ↘ Spec (.of K)) (X₀ ↘ Spec (.of R₀))
      (Spec.map (CommRingCat.ofHom (algebraMap R₀ K))))
    {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (c₁ : ι₁ → R₁) (d₁ : ι₂ → R₁)
    (w : ι₁ → ι₂ → Γ(X₀, ⊤))
    (hsumK : ∑ i : ι₁, ∑ j : ι₂,
      ((XK.baseRingToStructurePresheaf K).app (op ⊤)).hom ((c₁ i : K) * (d₁ j : K)) *
        gK.appTop (w i j) = (1 : Γ(XK, ⊤))) :
    let _ : Algebra R₀ R₁ := (Subring.inclusion hR₀₁).toAlgebra
    let _ : Algebra R₀ Γ(X₀, ⊤) := ((X₀.baseRingToStructurePresheaf R₀).app (op ⊤)).hom.toAlgebra
    (1 : K) ⊗ₜ[R₁]
      ((∑ i : ι₁, ∑ j : ι₂, (c₁ i * d₁ j) ⊗ₜ[R₀] w i j) -
        (1 : R₁) ⊗ₜ[R₀] (1 : Γ(X₀, ⊤))) = 0 := by
  let _ : Algebra R₀ Γ(X₀, ⊤) := ((X₀.baseRingToStructurePresheaf R₀).app (op ⊤)).hom.toAlgebra
  have hK := globalSections_baseChange_sub_eq_zero R₀ hpb (fun i j ↦ (c₁ i : K) * (d₁ j : K)) w
    hsumK
  exact cancelBaseChange_tmul_sub_eq_zero hR₀₁ (fun i j ↦ c₁ i * d₁ j) w 1 hK

private lemma sum_eq_one_of_r_unit {K : Type u} [Field K]
    {R₀ R₁ R₂ : Subring K} (hR₀₁ : R₀ ≤ R₁) (hR₁₂ : R₁ ≤ R₂)
    {X₀ X₂ : Scheme.{u}} [X₀.Over (Spec (.of R₀))] [X₂.Over (Spec (.of R₂))]
    (g₂ : X₂ ⟶ X₀)
    (hsq : let _ : Algebra R₀ R₂ := (Subring.inclusion (hR₀₁.trans hR₁₂)).toAlgebra
      CommSq g₂ (X₂ ↘ Spec (.of R₂)) (X₀ ↘ Spec (.of R₀))
        (Spec.map (CommRingCat.ofHom (algebraMap R₀ R₂))))
    {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (c₁ : ι₁ → R₁) (d₁ : ι₂ → R₁)
    (w : ι₁ → ι₂ → Γ(X₀, ⊤)) {r : R₁} (hr_ne : r ≠ 0) (hr_inv : (r : K)⁻¹ ∈ R₂)
    (hrz : let _ : Algebra R₀ R₁ := (Subring.inclusion hR₀₁).toAlgebra
      let _ : Algebra R₀ Γ(X₀, ⊤) := ((X₀.baseRingToStructurePresheaf R₀).app (op ⊤)).hom.toAlgebra
      r • ((∑ i : ι₁, ∑ j : ι₂, (c₁ i * d₁ j) ⊗ₜ[R₀] w i j) -
        (1 : R₁) ⊗ₜ[R₀] (1 : Γ(X₀, ⊤))) = 0) :
    ∑ i : ι₁, ∑ j : ι₂,
      ((X₂.baseRingToStructurePresheaf R₂).app (op ⊤)).hom
        (Subring.inclusion hR₁₂ (c₁ i) * Subring.inclusion hR₁₂ (d₁ j)) *
        g₂.appTop (w i j) = (1 : Γ(X₂, ⊤)) := by
  let _ : Algebra R₀ R₁ := (Subring.inclusion hR₀₁).toAlgebra
  let _ : Algebra R₀ R₂ := (Subring.inclusion (hR₀₁.trans hR₁₂)).toAlgebra
  let _ : Algebra R₁ R₂ := (Subring.inclusion hR₁₂).toAlgebra
  have _ : IsScalarTower R₀ R₁ R₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra R₀ Γ(X₀, ⊤) := ((X₀.baseRingToStructurePresheaf R₀).app (op ⊤)).hom.toAlgebra
  let _ : Algebra R₂ Γ(X₂, ⊤) := ((X₂.baseRingToStructurePresheaf R₂).app (op ⊤)).hom.toAlgebra
  have hg₂_alg : ∀ x : R₀, g₂.appTop (algebraMap R₀ Γ(X₀, ⊤) x) =
      algebraMap R₂ Γ(X₂, ⊤) (algebraMap R₀ R₂ x) := by
    let _ : Algebra R₀ Γ(X₂, g₂ ⁻¹ᵁ ⊤) :=
      ((g₂.app ⊤).hom.comp ((X₀.baseRingToStructurePresheaf R₀).app (op ⊤)).hom).toAlgebra
    let _ : Algebra R₂ Γ(X₂, g₂ ⁻¹ᵁ ⊤) :=
      ((X₂.baseRingToStructurePresheaf R₂).app (op (g₂ ⁻¹ᵁ ⊤))).hom.toAlgebra
    have _ := Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app g₂ ⊤ hsq
    intro x
    exact (IsScalarTower.algebraMap_apply R₀ R₂ Γ(X₂, g₂ ⁻¹ᵁ ⊤) x).trans
      (baseRingToStructurePresheaf_app_preimage_top g₂ (algebraMap R₀ R₂ x))
  let _ : Algebra R₀ Γ(X₂, ⊤) := ((algebraMap R₂ Γ(X₂, ⊤)).comp (algebraMap R₀ R₂)).toAlgebra
  have _ : IsScalarTower R₀ R₂ Γ(X₂, ⊤) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let eval₂ : R₂ ⊗[R₀] Γ(X₀, ⊤) →ₗ[R₂] Γ(X₂, ⊤) :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun a ↦
          { toFun := fun f ↦ algebraMap R₂ Γ(X₂, ⊤) a * g₂.appTop f
            map_add' := fun _ _ ↦ by rw [map_add, mul_add]
            map_smul' := fun x f ↦ by
              dsimp only [RingHom.id_apply]
              rw [Algebra.smul_def, map_mul, hg₂_alg, Algebra.smul_def]
              change algebraMap R₂ Γ(X₂, ⊤) a *
                  (algebraMap R₂ Γ(X₂, ⊤) (algebraMap R₀ R₂ x) * g₂.appTop f) =
                algebraMap R₂ Γ(X₂, ⊤) (algebraMap R₀ R₂ x) *
                  (algebraMap R₂ Γ(X₂, ⊤) a * g₂.appTop f)
              rw [mul_left_comm] }
        map_add' := fun a b ↦ by
          ext f
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
          rw [map_add, add_mul]
        map_smul' := fun r a ↦ by
          ext f
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
          rw [smul_eq_mul, map_mul, Algebra.smul_def, mul_assoc] }
  let z₁ : R₁ ⊗[R₀] Γ(X₀, ⊤) :=
    (∑ i : ι₁, ∑ j : ι₂, (c₁ i * d₁ j) ⊗ₜ[R₀] w i j) - (1 : R₁) ⊗ₜ[R₀] (1 : Γ(X₀, ⊤))
  let f₁₂ : R₁ →ₗ[R₀] R₂ := (Algebra.linearMap R₁ R₂).restrictScalars R₀
  let z₂ : R₂ ⊗[R₀] Γ(X₀, ⊤) := LinearMap.rTensor Γ(X₀, ⊤) f₁₂ z₁
  have hrz₂ : algebraMap R₁ R₂ r • z₂ = 0 := by
    have h1 := congrArg (LinearMap.rTensor Γ(X₀, ⊤) f₁₂) hrz
    rw [map_zero] at h1
    have hsmul : ∀ t : R₁ ⊗[R₀] Γ(X₀, ⊤),
        LinearMap.rTensor Γ(X₀, ⊤) f₁₂ (r • t) =
          algebraMap R₁ R₂ r • LinearMap.rTensor Γ(X₀, ⊤) f₁₂ t := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul a f =>
        change (algebraMap R₁ R₂ (r * a)) ⊗ₜ[R₀] f =
          (algebraMap R₁ R₂ r * algebraMap R₁ R₂ a) ⊗ₜ[R₀] f
        rw [map_mul]
      | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    rwa [hsmul] at h1
  have hr_unit : IsUnit (algebraMap R₁ R₂ r) :=
    IsUnit.of_mul_eq_one (⟨(r : K)⁻¹, hr_inv⟩ : R₂)
      (Subtype.ext (mul_inv_cancel₀ fun h ↦ hr_ne (Subtype.ext h)))
  have hz₂_zero : z₂ = 0 := by
    obtain ⟨u₂, hu₂⟩ := hr_unit
    rw [← one_smul R₂ z₂, ← Units.inv_mul u₂, mul_smul, hu₂, hrz₂, smul_zero]
  have hev := congrArg eval₂ hz₂_zero; rw [map_zero] at hev
  have hev_tmul : ∀ (a : R₁) (f : Γ(X₀, ⊤)),
      eval₂ (LinearMap.rTensor Γ(X₀, ⊤) f₁₂ (a ⊗ₜ[R₀] f)) =
        ((X₂.baseRingToStructurePresheaf R₂).app (op ⊤)).hom (Subring.inclusion hR₁₂ a) *
          g₂.appTop f := fun _ _ ↦ rfl
  have hev_eq : eval₂ z₂ = (∑ i : ι₁, ∑ j : ι₂,
      ((X₂.baseRingToStructurePresheaf R₂).app (op ⊤)).hom
        (Subring.inclusion hR₁₂ (c₁ i) * Subring.inclusion hR₁₂ (d₁ j)) *
        g₂.appTop (w i j)) - (1 : Γ(X₂, ⊤)) := by
    dsimp only [z₂, z₁]
    rw [map_sub, map_sub, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hev_tmul, map_mul]
    · rw [hev_tmul, map_one, map_one, map_one, mul_one]
  rw [hev_eq, sub_eq_zero] at hev; exact hev

private lemma exists_r_annihilator_of_mk_pullback_eq_one {K : Type u} [Field K]
    (R₀ : Subring K) (s₀ : Finset K) (hs₀ : R₀ = Subring.closure (s₀ : Set K))
    {X₀ XK : Scheme.{u}} [X₀.Over (Spec (.of R₀))] [XK.Over (Spec (.of K))]
    [CompactSpace X₀] [QuasiSeparatedSpace X₀]
    {gK : XK ⟶ X₀} (hpb : IsPullback gK (XK ↘ Spec (.of K)) (X₀ ↘ Spec (.of R₀))
      (Spec.map (CommRingCat.ofHom (algebraMap R₀ K))))
    (T₀ : InvertibleSheaf X₀)
    (hT : LineBundleClass.mk ((InvertibleSheaf.pullback gK).obj T₀) = 1) :
    ∃ (ι₁ ι₂ : Type) (_ : Fintype ι₁) (_ : Fintype ι₂) (s₁ : Finset K)
      (hR₀₁ : R₀ ≤ Subring.closure (s₁ : Set K))
      (c₁ : ι₁ → Subring.closure (s₁ : Set K)) (d₁ : ι₂ → Subring.closure (s₁ : Set K))
      (u : ι₁ → Γ(T₀.obj, ⊤)) (v : ι₂ → Γ(T₀.obj.dual, ⊤))
      (r : Subring.closure (s₁ : Set K)),
      r ≠ 0 ∧
        let _ : Algebra R₀ (Subring.closure (s₁ : Set K)) := (Subring.inclusion hR₀₁).toAlgebra
        let _ : Algebra R₀ Γ(X₀, ⊤) :=
          ((X₀.baseRingToStructurePresheaf R₀).app (op ⊤)).hom.toAlgebra
        let w : ι₁ → ι₂ → Γ(X₀, ⊤) := fun i j ↦
          (InvertibleSheaf.evaluationDualIsoSheaf T₀).hom.app ⊤
            (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) T₀.obj T₀.obj.dual
              (u i ⊗ₜ v j))
        r • ((∑ i : ι₁, ∑ j : ι₂, (c₁ i * d₁ j) ⊗ₜ[R₀] w i j) -
          (1 : Subring.closure (s₁ : Set K)) ⊗ₜ[R₀] (1 : Γ(X₀, ⊤))) = 0 := by
  classical
  have _ : Module.Flat R₀ K := flat_of_subring_field R₀
  obtain ⟨ι₁, ι₂, _, _, c, d, u, v, hsumK⟩ := exists_pair_spans_of_mk_pullback_eq_one hpb T₀ hT
  let s₁ : Finset K := s₀ ∪ Finset.univ.image c ∪ Finset.univ.image d
  let R₁ : Subring K := Subring.closure (s₁ : Set K)
  have hR₀₁ : R₀ ≤ R₁ := by
    rw [hs₀]; exact Subring.closure_mono (Finset.coe_subset.mpr
      (Finset.subset_union_left.trans Finset.subset_union_left))
  let c₁ : ι₁ → R₁ := fun i ↦ ⟨c i, Subring.subset_closure (Finset.mem_coe.mpr
    (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem c (Finset.mem_univ i)))))⟩
  let d₁ : ι₂ → R₁ := fun j ↦ ⟨d j, Subring.subset_closure (Finset.mem_coe.mpr
    (Finset.mem_union_right _ (Finset.mem_image_of_mem d (Finset.mem_univ j))))⟩
  let w : ι₁ → ι₂ → Γ(X₀, ⊤) := fun i j ↦
    (InvertibleSheaf.evaluationDualIsoSheaf T₀).hom.app ⊤
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) T₀.obj T₀.obj.dual (u i ⊗ₜ v j))
  let _ : Algebra R₀ R₁ := (Subring.inclusion hR₀₁).toAlgebra
  let _ : Algebra R₀ Γ(X₀, ⊤) := ((X₀.baseRingToStructurePresheaf R₀).app (op ⊤)).hom.toAlgebra
  have hz₁_zero := tmul_sub_eq_zero_of_isPullback hR₀₁ hpb c₁ d₁ w hsumK
  obtain ⟨r, hr_ne, hrz⟩ := exists_ne_zero_smul_eq_zero_of_tmul_eq_zero R₁ hz₁_zero
  exact ⟨ι₁, ι₂, inferInstance, inferInstance, s₁, hR₀₁, c₁, d₁, u, v, r, hr_ne, hrz⟩

private lemma mk_pullback_eq_one_of_r_annihilator {K : Type u} [Field K]
    {R₀ R₁ R₂ : Subring K} (hR₀₁ : R₀ ≤ R₁) (hR₁₂ : R₁ ≤ R₂)
    {X₀ X₂ : Scheme.{u}} [X₀.Over (Spec (.of R₀))] [X₂.Over (Spec (.of R₂))]
    (g₂ : X₂ ⟶ X₀)
    (hsq : let _ : Algebra R₀ R₂ := (Subring.inclusion (hR₀₁.trans hR₁₂)).toAlgebra
      CommSq g₂ (X₂ ↘ Spec (.of R₂)) (X₀ ↘ Spec (.of R₀))
        (Spec.map (CommRingCat.ofHom (algebraMap R₀ R₂))))
    (T₀ : InvertibleSheaf X₀) {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (c₁ : ι₁ → R₁) (d₁ : ι₂ → R₁) (u : ι₁ → Γ(T₀.obj, ⊤)) (v : ι₂ → Γ(T₀.obj.dual, ⊤))
    {r : R₁} (hr_ne : r ≠ 0) (hr_inv : (r : K)⁻¹ ∈ R₂)
    (hrz : let _ : Algebra R₀ R₁ := (Subring.inclusion hR₀₁).toAlgebra
      let _ : Algebra R₀ Γ(X₀, ⊤) :=
        ((X₀.baseRingToStructurePresheaf R₀).app (op ⊤)).hom.toAlgebra
      let w : ι₁ → ι₂ → Γ(X₀, ⊤) := fun i j ↦
        (InvertibleSheaf.evaluationDualIsoSheaf T₀).hom.app ⊤
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) T₀.obj T₀.obj.dual
            (u i ⊗ₜ v j))
      r • ((∑ i : ι₁, ∑ j : ι₂, (c₁ i * d₁ j) ⊗ₜ[R₀] w i j) -
        (1 : R₁) ⊗ₜ[R₀] (1 : Γ(X₀, ⊤))) = 0) :
    LineBundleClass.mk ((InvertibleSheaf.pullback g₂).obj T₀) = 1 := by
  let w : ι₁ → ι₂ → Γ(X₀, ⊤) := fun i j ↦
    (InvertibleSheaf.evaluationDualIsoSheaf T₀).hom.app ⊤
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) T₀.obj T₀.obj.dual (u i ⊗ₜ v j))
  have hsum₂ := sum_eq_one_of_r_unit hR₀₁ hR₁₂ g₂ hsq c₁ d₁ w hr_ne hr_inv hrz
  exact mk_pullback_eq_one_of_sum_eq_one g₂ T₀
    (fun i ↦ Subring.inclusion hR₁₂ (c₁ i)) (fun j ↦ Subring.inclusion hR₁₂ (d₁ j)) u v hsum₂

/-- **Spreading a line-bundle trivialization from `K` to a finitely generated subring `R₂ ⊆ K`.**
Given a finitely generated subring `R₀ ⊆ K`, a homogeneous ideal `I₀` over `R₀`, and an invertible
sheaf `T₀` on `Proj I₀.quotientGrading` whose pullback along `projBaseChangeMap K I₀` is trivial,
there exists a finitely generated subring `R₂ ⊆ K` containing `R₀` over which the pullback of `T₀`
along `projBaseChangeMap R₂ I₀` is already trivial. -/
theorem exists_fg_subring_spread_trivialization {K : Type u} [Field K] {M : ℕ}
    (R₀ : Subring K) (hfg₀ : ∃ s : Finset K, R₀ = Subring.closure (s : Set K))
    (I₀ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R₀))
    (T₀ : InvertibleSheaf (Proj I₀.quotientGrading))
    (hT : LineBundleClass.mk
      ((InvertibleSheaf.pullback (projBaseChangeMap K I₀)).obj T₀) = 1) :
    ∃ (R₂ : Subring K) (_ : ∃ s : Finset K, R₂ = Subring.closure (s : Set K))
      (hR : R₀ ≤ R₂),
      LineBundleClass.mk
        ((InvertibleSheaf.pullback
          (@projBaseChangeMap R₀ _ M R₂ _ (Subring.inclusion hR).toAlgebra I₀)).obj T₀) = 1 := by
  classical
  have _ : CompactSpace (Proj I₀.quotientGrading) := proj_compactSpace I₀
  have _ : QuasiSeparatedSpace (Proj I₀.quotientGrading) := proj_quasiSeparatedSpace I₀
  obtain ⟨s₀, hs₀⟩ := hfg₀
  obtain ⟨ι₁, ι₂, _, _, s₁, hR₀₁, c₁, d₁, u, v, r, hr_ne, hrz⟩ :=
    exists_r_annihilator_of_mk_pullback_eq_one R₀ s₀ hs₀
      (isPullback_projBaseChangeMap (S := K) I₀) T₀ hT
  let s₂ : Finset K := insert (r : K)⁻¹ s₁
  let R₂ : Subring K := Subring.closure (s₂ : Set K)
  have hR₁₂ : Subring.closure (s₁ : Set K) ≤ R₂ :=
    Subring.closure_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
  have hR₀₂ : R₀ ≤ R₂ := hR₀₁.trans hR₁₂
  let _ : Algebra R₀ R₂ := (Subring.inclusion hR₀₂).toAlgebra
  refine ⟨R₂, ⟨s₂, rfl⟩, hR₀₂, ?_⟩
  exact mk_pullback_eq_one_of_r_annihilator hR₀₁ hR₁₂ (projBaseChangeMap R₂ I₀)
    (isPullback_projBaseChangeMap (S := R₂) I₀).toCommSq T₀ c₁ d₁ u v hr_ne
    (Subring.subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))) hrz

end TrivializationSpread

end

end AlgebraicGeometry
