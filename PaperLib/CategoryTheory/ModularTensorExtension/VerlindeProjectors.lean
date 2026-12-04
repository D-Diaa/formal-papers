module

public import PaperLib.CategoryTheory.ModularTensorExtension.ModularPartialTrace

/-!
# Unified Monodromy, Verlinde Operators, and Verlinde Projectors

Constructs the unified left-linear monodromy `monodromy e₁ e₂ Z F`, its left partial trace
`monodromyTrace e₁ e₂ Z F` (the Verlinde operator `Φ_Z(F)`), and the Verlinde idempotent
projectors `verlindeProj` on `LeftLinearFunctor B M₁ M₂`, proving fusion multiplicativity,
the Hopf-link partial-trace action law, character classification on simples, and the Verlinde
partial-trace formula.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory

open PaperLib.CategoryTheory
open Category Limits MonoidalCategory BraidedCategory MonoidalLeftAction ExactPairing
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxMonoidal Functor.OplaxMonoidal
open Module TauCeti HasRightDual

universe v₁ v₂ v₃ u₁ u₂ u₃

/-! ### Unified Monodromy and Verlinde Operators -/

section Monodromy

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]
  {M₁ : Type u₂} [Category.{v₂} M₁] [MonoidalLeftAction B M₁]
  {M₂ : Type u₃} [Category.{v₃} M₂] [MonoidalLeftAction B M₂]
  {σ : BraidedAutoequiv B}

/-- Unified monodromy automorphism on `F.comp (alphaPlusObj B M₂ Z)` induced by representations
`e₁ : alphaPlus B M₁ ≅ σ ⋙ alphaMinus B M₁` and `e₂ : alphaPlus B M₂ ≅ σ ⋙ alphaMinus B M₂`. -/
def monodromy (e₁ : alphaPlus B M₁ ≅ σ.functor ⋙ alphaMinus B M₁)
    (e₂ : alphaPlus B M₂ ≅ σ.functor ⋙ alphaMinus B M₂) (Z : B)
    (F : LeftLinearFunctor B M₁ M₂) :
    F.comp (alphaPlusObj B M₂ Z) ⟶ F.comp (alphaPlusObj B M₂ Z) :=
  (alphaPlusCommutorGen Z F).hom ≫
    LeftLinearFunctor.whiskerRightComp (e₁.hom.app Z) F ≫
    (alphaMinusCommutorGen (σ.functor.obj Z) F).inv ≫
    LeftLinearFunctor.whiskerLeftComp F (e₂.inv.app Z)

@[simp] lemma monodromy_app (e₁ : alphaPlus B M₁ ≅ σ.functor ⋙ alphaMinus B M₁)
    (e₂ : alphaPlus B M₂ ≅ σ.functor ⋙ alphaMinus B M₂) (Z : B)
    (F : LeftLinearFunctor B M₁ M₂) (m : M₁) :
    (monodromy e₁ e₂ Z F).hom.app m =
      μₗ F.toFunctor Z m ≫
        F.toFunctor.map ((e₁.hom.app Z).hom.app m) ≫
        δₗ F.toFunctor (σ.functor.obj Z) m ≫
        (e₂.inv.app Z).hom.app (F.toFunctor.obj m) := rfl

theorem monodromy_naturality_functor (e₁ : alphaPlus B M₁ ≅ σ.functor ⋙ alphaMinus B M₁)
    (e₂ : alphaPlus B M₂ ≅ σ.functor ⋙ alphaMinus B M₂) (Z : B)
    {F G : LeftLinearFunctor B M₁ M₂} (τ : F ⟶ G) :
    LeftLinearFunctor.whiskerRightComp τ (alphaPlusObj B M₂ Z) ≫ monodromy e₁ e₂ Z G =
      monodromy e₁ e₂ Z F ≫ LeftLinearFunctor.whiskerRightComp τ (alphaPlusObj B M₂ Z) := by
  ext m
  let f₁ : Z ⊙ₗ m ⟶ σ.functor.obj Z ⊙ₗ m := (e₁.hom.app Z).hom.app m
  let g₂G : σ.functor.obj Z ⊙ₗ G.toFunctor.obj m ⟶ Z ⊙ₗ G.toFunctor.obj m :=
    (e₂.inv.app Z).hom.app (G.toFunctor.obj m)
  let g₂F : σ.functor.obj Z ⊙ₗ F.toFunctor.obj m ⟶ Z ⊙ₗ F.toFunctor.obj m :=
    (e₂.inv.app Z).hom.app (F.toFunctor.obj m)
  change Z ⊴ₗ τ.hom.app m ≫ μₗ G.toFunctor Z m ≫ G.toFunctor.map f₁ ≫
      δₗ G.toFunctor (σ.functor.obj Z) m ≫ g₂G =
    (μₗ F.toFunctor Z m ≫ F.toFunctor.map f₁ ≫
      δₗ F.toFunctor (σ.functor.obj Z) m ≫ g₂F) ≫ Z ⊴ₗ τ.hom.app m
  simp only [assoc]
  rw [← NatTrans.IsLeftLinear.μₗ_comp_app_assoc τ.hom Z m,
    ← τ.hom.naturality_assoc f₁,
    NatTrans.IsLeftLinear.app_comp_δₗ_assoc τ.hom (σ.functor.obj Z) m]
  have hnat : σ.functor.obj Z ⊴ₗ τ.hom.app m ≫ g₂G = g₂F ≫ Z ⊴ₗ τ.hom.app m :=
    (e₂.inv.app Z).hom.naturality (τ.hom.app m)
  exact congrArg (μₗ F.toFunctor Z m ≫ F.toFunctor.map f₁ ≫
    δₗ F.toFunctor (σ.functor.obj Z) m ≫ ·) hnat

theorem monodromy_naturality_obj (e₁ : alphaPlus B M₁ ≅ σ.functor ⋙ alphaMinus B M₁)
    (e₂ : alphaPlus B M₂ ≅ σ.functor ⋙ alphaMinus B M₂) {Z Z' : B} (g : Z ⟶ Z')
    (F : LeftLinearFunctor B M₁ M₂) :
    LeftLinearFunctor.whiskerLeftComp F ((alphaPlus B M₂).map g) ≫ monodromy e₁ e₂ Z' F =
      monodromy e₁ e₂ Z F ≫ LeftLinearFunctor.whiskerLeftComp F ((alphaPlus B M₂).map g) := by
  ext m
  let f₁ : Z ⊙ₗ m ⟶ σ.functor.obj Z ⊙ₗ m := (e₁.hom.app Z).hom.app m
  let f₁' : Z' ⊙ₗ m ⟶ σ.functor.obj Z' ⊙ₗ m := (e₁.hom.app Z').hom.app m
  let g₂ : σ.functor.obj Z ⊙ₗ F.toFunctor.obj m ⟶ Z ⊙ₗ F.toFunctor.obj m :=
    (e₂.inv.app Z).hom.app (F.toFunctor.obj m)
  let g₂' : σ.functor.obj Z' ⊙ₗ F.toFunctor.obj m ⟶ Z' ⊙ₗ F.toFunctor.obj m :=
    (e₂.inv.app Z').hom.app (F.toFunctor.obj m)
  change g ⊵ₗ F.toFunctor.obj m ≫ μₗ F.toFunctor Z' m ≫ F.toFunctor.map f₁' ≫
      δₗ F.toFunctor (σ.functor.obj Z') m ≫ g₂' =
    (μₗ F.toFunctor Z m ≫ F.toFunctor.map f₁ ≫
      δₗ F.toFunctor (σ.functor.obj Z) m ≫ g₂) ≫ g ⊵ₗ F.toFunctor.obj m
  simp only [assoc]
  have h1 : g ⊵ₗ m ≫ f₁' = f₁ ≫ σ.functor.map g ⊵ₗ m :=
    congrArg (fun k ↦ k.hom.app m) (e₁.hom.naturality g)
  have h2 : σ.functor.map g ⊵ₗ F.toFunctor.obj m ≫ g₂' = g₂ ≫ g ⊵ₗ F.toFunctor.obj m :=
    congrArg (fun k ↦ k.hom.app (F.toFunctor.obj m)) (e₂.inv.naturality g)
  rw [μₗ_naturality_left_assoc F.toFunctor g m, ← F.toFunctor.map_comp_assoc, h1,
    F.toFunctor.map_comp_assoc, δₗ_naturality_left_assoc F.toFunctor (σ.functor.map g) m, h2]

theorem monodromy_id (e : alphaPlus B M₁ ≅ σ.functor ⋙ alphaMinus B M₁) (Z : B) :
    monodromy e e Z (LeftLinearFunctor.id B M₁) =
      𝟙 ((LeftLinearFunctor.id B M₁).comp (alphaPlusObj B M₁ Z)) := by
  ext m
  let f₁ : Z ⊙ₗ m ⟶ σ.functor.obj Z ⊙ₗ m := (e.hom.app Z).hom.app m
  let g₁ : σ.functor.obj Z ⊙ₗ m ⟶ Z ⊙ₗ m := (e.inv.app Z).hom.app m
  change 𝟙 (Z ⊙ₗ m) ≫ f₁ ≫ 𝟙 (σ.functor.obj Z ⊙ₗ m) ≫ g₁ = 𝟙 (Z ⊙ₗ m)
  rw [id_comp, id_comp]
  exact congrArg (fun k ↦ k.hom.app m) (e.hom_inv_id_app Z)

/-- Action of `alphaPlusObj B M₂ X` on `monodromy e₁ e₂ Z F`. -/
theorem monodromy_comp_alphaPlusObj (e₁ : alphaPlus B M₁ ≅ σ.functor ⋙ alphaMinus B M₁)
    (e₂ : alphaPlus B M₂ ≅ σ.functor ⋙ alphaMinus B M₂) (Z X : B)
    (F : LeftLinearFunctor B M₁ M₂) (m : M₁) :
    (monodromy e₁ e₂ Z (F.comp (alphaPlusObj B M₂ X))).hom.app m =
      (αₗ Z X (F.toFunctor.obj m)).inv ≫ (β_ Z X).hom ⊵ₗ (F.toFunctor.obj m) ≫
        (αₗ X Z (F.toFunctor.obj m)).hom ≫
        X ⊴ₗ ((monodromy e₁ e₂ Z F).hom.app m) ≫
        (αₗ X Z (F.toFunctor.obj m)).inv ≫ (β_ X Z).hom ⊵ₗ (F.toFunctor.obj m) ≫
        (αₗ Z X (F.toFunctor.obj m)).hom := by
  let n := F.toFunctor.obj m
  let f₁ : Z ⊙ₗ m ⟶ σ.functor.obj Z ⊙ₗ m := (e₁.hom.app Z).hom.app m
  let g₂ : σ.functor.obj Z ⊙ₗ n ⟶ Z ⊙ₗ n := (e₂.inv.app Z).hom.app n
  let g₂' : σ.functor.obj Z ⊙ₗ (X ⊙ₗ n) ⟶ Z ⊙ₗ (X ⊙ₗ n) := (e₂.inv.app Z).hom.app (X ⊙ₗ n)
  have hll' : (αₗ X (σ.functor.obj Z) n).inv ≫ (β_ (σ.functor.obj Z) X).inv ⊵ₗ n ≫
      (αₗ (σ.functor.obj Z) X n).hom ≫ g₂' =
      X ⊴ₗ g₂ ≫ (αₗ X Z n).inv ≫ (β_ X Z).hom ⊵ₗ n ≫ (αₗ Z X n).hom := by
    have hll : ((αₗ X (σ.functor.obj Z) n).inv ≫ (β_ (σ.functor.obj Z) X).inv ⊵ₗ n ≫
        (αₗ (σ.functor.obj Z) X n).hom) ≫ g₂' =
        X ⊴ₗ g₂ ≫ ((αₗ X Z n).inv ≫ (β_ X Z).hom ⊵ₗ n ≫ (αₗ Z X n).hom) :=
      NatTrans.IsLeftLinear.μₗ_comp_app (e₂.inv.app Z).hom X n
    simpa only [assoc] using hll
  change (((αₗ Z X n).inv ≫ (β_ Z X).hom ⊵ₗ n ≫ (αₗ X Z n).hom) ≫ X ⊴ₗ μₗ F.toFunctor Z m) ≫
      X ⊴ₗ F.toFunctor.map f₁ ≫
      (X ⊴ₗ δₗ F.toFunctor (σ.functor.obj Z) m ≫ (αₗ X (σ.functor.obj Z) n).inv ≫
        (β_ (σ.functor.obj Z) X).inv ⊵ₗ n ≫ (αₗ (σ.functor.obj Z) X n).hom) ≫ g₂' =
    (αₗ Z X n).inv ≫ (β_ Z X).hom ⊵ₗ n ≫ (αₗ X Z n).hom ≫
      X ⊴ₗ (μₗ F.toFunctor Z m ≫ F.toFunctor.map f₁ ≫
        δₗ F.toFunctor (σ.functor.obj Z) m ≫ g₂) ≫
      (αₗ X Z n).inv ≫ (β_ X Z).hom ⊵ₗ n ≫ (αₗ Z X n).hom
  simp only [actionHomRight_comp, assoc]
  exact congrArg ((αₗ Z X n).inv ≫ (β_ Z X).hom ⊵ₗ n ≫ (αₗ X Z n).hom ≫
    X ⊴ₗ μₗ F.toFunctor Z m ≫ X ⊴ₗ F.toFunctor.map f₁ ≫
    X ⊴ₗ δₗ F.toFunctor (σ.functor.obj Z) m ≫ ·) hll'

/-- On `alphaPlusObj B M₁ X`, `monodromy e e Z` is the double braiding of `Z` and `X`. -/
theorem monodromy_alphaPlusObj (e : alphaPlus B M₁ ≅ σ.functor ⋙ alphaMinus B M₁) (Z X : B) :
    monodromy e e Z (alphaPlusObj B M₁ X) =
      μ (alphaPlus B M₁) Z X ≫
        (alphaPlus B M₁).map ((β_ Z X).hom ≫ (β_ X Z).hom) ≫
        δ (alphaPlus B M₁) Z X := by
  ext m
  have h := monodromy_comp_alphaPlusObj e e Z X (LeftLinearFunctor.id B M₁) m
  have hid : (monodromy e e Z (LeftLinearFunctor.id B M₁)).hom.app m = 𝟙 (Z ⊙ₗ m) := by
    rw [monodromy_id]; rfl
  let f₁ : Z ⊙ₗ m ⟶ σ.functor.obj Z ⊙ₗ m := (e.hom.app Z).hom.app m
  let g₂ : σ.functor.obj Z ⊙ₗ (X ⊙ₗ m) ⟶ Z ⊙ₗ (X ⊙ₗ m) := (e.inv.app Z).hom.app (X ⊙ₗ m)
  have h' : (monodromy e e Z (alphaPlusObj B M₁ X)).hom.app m =
      (monodromy e e Z ((LeftLinearFunctor.id B M₁).comp (alphaPlusObj B M₁ X))).hom.app m := by
    change ((αₗ Z X m).inv ≫ (β_ Z X).hom ⊵ₗ m ≫ (αₗ X Z m).hom) ≫
        X ⊴ₗ f₁ ≫
        ((αₗ X (σ.functor.obj Z) m).inv ≫ (β_ (σ.functor.obj Z) X).inv ⊵ₗ m ≫
          (αₗ (σ.functor.obj Z) X m).hom) ≫ g₂ =
      (((αₗ Z X m).inv ≫ (β_ Z X).hom ⊵ₗ m ≫ (αₗ X Z m).hom) ≫ X ⊴ₗ 𝟙 (Z ⊙ₗ m)) ≫
        X ⊴ₗ f₁ ≫
        (X ⊴ₗ 𝟙 (σ.functor.obj Z ⊙ₗ m) ≫ (αₗ X (σ.functor.obj Z) m).inv ≫
          (β_ (σ.functor.obj Z) X).inv ⊵ₗ m ≫ (αₗ (σ.functor.obj Z) X m).hom) ≫ g₂
    simp only [actionHomRight_id, id_comp, comp_id]
  rw [h', h, hid]
  change (αₗ Z X m).inv ≫ (β_ Z X).hom ⊵ₗ m ≫ (αₗ X Z m).hom ≫ X ⊴ₗ 𝟙 (Z ⊙ₗ m) ≫
      (αₗ X Z m).inv ≫ (β_ X Z).hom ⊵ₗ m ≫ (αₗ Z X m).hom =
    (αₗ Z X m).inv ≫ ((β_ Z X).hom ≫ (β_ X Z).hom) ⊵ₗ m ≫ (αₗ Z X m).hom
  simp only [actionHomRight_id, id_comp, Iso.hom_inv_id_assoc, comp_actionHomLeft, assoc]

/-- Tensor product law for `monodromy e₁ e₂ (Z₁ ⊗ Z₂) F`. -/
theorem monodromy_tensor (e₁ : alphaPlus B M₁ ≅ σ.functor ⋙ alphaMinus B M₁)
    (e₂ : alphaPlus B M₂ ≅ σ.functor ⋙ alphaMinus B M₂)
    [NatTrans.IsMonoidal e₁.hom] [NatTrans.IsMonoidal e₂.hom]
    (Z₁ Z₂ : B) (F : LeftLinearFunctor B M₁ M₂) (m : M₁) :
    (monodromy e₁ e₂ (Z₁ ⊗ Z₂) F).hom.app m =
      (β_ Z₂ Z₁).inv ⊵ₗ (F.toFunctor.obj m) ≫
        (αₗ Z₂ Z₁ (F.toFunctor.obj m)).hom ≫
        Z₂ ⊴ₗ ((monodromy e₁ e₂ Z₁ F).hom.app m) ≫
        (αₗ Z₂ Z₁ (F.toFunctor.obj m)).inv ≫
        (β_ Z₂ Z₁).hom ⊵ₗ (F.toFunctor.obj m) ≫
        (αₗ Z₁ Z₂ (F.toFunctor.obj m)).hom ≫
        Z₁ ⊴ₗ ((monodromy e₁ e₂ Z₂ F).hom.app m) ≫
        (αₗ Z₁ Z₂ (F.toFunctor.obj m)).inv := by
  let n := F.toFunctor.obj m
  let f₁₂ : (Z₁ ⊗ Z₂) ⊙ₗ m ⟶ σ.functor.obj (Z₁ ⊗ Z₂) ⊙ₗ m := (e₁.hom.app (Z₁ ⊗ Z₂)).hom.app m
  let g₁₂ : σ.functor.obj (Z₁ ⊗ Z₂) ⊙ₗ n ⟶ (Z₁ ⊗ Z₂) ⊙ₗ n := (e₂.inv.app (Z₁ ⊗ Z₂)).hom.app n
  let f₁ : Z₁ ⊙ₗ (Z₂ ⊙ₗ m) ⟶ σ.functor.obj Z₁ ⊙ₗ (Z₂ ⊙ₗ m) := (e₁.hom.app Z₁).hom.app (Z₂ ⊙ₗ m)
  let f₂ : Z₂ ⊙ₗ m ⟶ σ.functor.obj Z₂ ⊙ₗ m := (e₁.hom.app Z₂).hom.app m
  let g₁ : σ.functor.obj Z₁ ⊙ₗ (Z₂ ⊙ₗ n) ⟶ Z₁ ⊙ₗ (Z₂ ⊙ₗ n) := (e₂.inv.app Z₁).hom.app (Z₂ ⊙ₗ n)
  let g₁s : σ.functor.obj Z₁ ⊙ₗ (σ.functor.obj Z₂ ⊙ₗ n) ⟶ Z₁ ⊙ₗ (σ.functor.obj Z₂ ⊙ₗ n) :=
    (e₂.inv.app Z₁).hom.app (σ.functor.obj Z₂ ⊙ₗ n)
  let g₁f : σ.functor.obj Z₁ ⊙ₗ F.toFunctor.obj (Z₂ ⊙ₗ m) ⟶ Z₁ ⊙ₗ F.toFunctor.obj (Z₂ ⊙ₗ m) :=
    (e₂.inv.app Z₁).hom.app (F.toFunctor.obj (Z₂ ⊙ₗ m))
  let g₂ : σ.functor.obj Z₂ ⊙ₗ n ⟶ Z₂ ⊙ₗ n := (e₂.inv.app Z₂).hom.app n
  have he₁' : (αₗ Z₁ Z₂ m).inv ≫ f₁₂ =
      f₁ ≫ σ.functor.obj Z₁ ⊴ₗ f₂ ≫ (αₗ (σ.functor.obj Z₁) (σ.functor.obj Z₂) m).inv ≫
        μ σ.functor Z₁ Z₂ ⊵ₗ m := by
    have he₁ := congrArg (fun k ↦ k.hom.app m) (NatTrans.IsMonoidal.tensor (τ := e₁.hom) Z₁ Z₂)
    change (αₗ Z₁ Z₂ m).inv ≫ f₁₂ =
      (f₁ ≫ σ.functor.obj Z₁ ⊴ₗ f₂) ≫
        (αₗ (σ.functor.obj Z₁) (σ.functor.obj Z₂) m).inv ≫ μ σ.functor Z₁ Z₂ ⊵ₗ m at he₁
    simpa only [assoc] using he₁
  have _ : NatTrans.IsMonoidal e₂.inv := inferInstance
  have he₂' : (αₗ (σ.functor.obj Z₁) (σ.functor.obj Z₂) n).inv ≫ μ σ.functor Z₁ Z₂ ⊵ₗ n ≫ g₁₂ =
      σ.functor.obj Z₁ ⊴ₗ g₂ ≫ g₁ ≫ (αₗ Z₁ Z₂ n).inv := by
    have he₂ := congrArg (fun k ↦ k.hom.app n) (NatTrans.IsMonoidal.tensor (τ := e₂.inv) Z₁ Z₂)
    change ((αₗ (σ.functor.obj Z₁) (σ.functor.obj Z₂) n).inv ≫ μ σ.functor Z₁ Z₂ ⊵ₗ n) ≫ g₁₂ =
      (g₁s ≫ Z₁ ⊴ₗ g₂) ≫ (αₗ Z₁ Z₂ n).inv at he₂
    rw [← assoc, he₂, assoc]
    have hnat : σ.functor.obj Z₁ ⊴ₗ g₂ ≫ g₁ = g₁s ≫ Z₁ ⊴ₗ g₂ :=
      (e₂.inv.app Z₁).hom.naturality g₂
    rw [← reassoc_of% hnat]
  have hμF : μₗ F.toFunctor (Z₁ ⊗ Z₂) m =
      (αₗ Z₁ Z₂ n).hom ≫ Z₁ ⊴ₗ μₗ F.toFunctor Z₂ m ≫ μₗ F.toFunctor Z₁ (Z₂ ⊙ₗ m) ≫
        F.toFunctor.map (αₗ Z₁ Z₂ m).inv := by
    rw [← cancel_mono (F.toFunctor.map (αₗ Z₁ Z₂ m).hom), assoc, assoc, assoc,
      ← F.toFunctor.map_comp, Iso.inv_hom_id, F.toFunctor.map_id, comp_id,
      μₗ_associativity F.toFunctor Z₁ Z₂ m]
  have hδF : F.toFunctor.map (αₗ (σ.functor.obj Z₁) (σ.functor.obj Z₂) m).inv ≫
      δₗ F.toFunctor (σ.functor.obj Z₁ ⊗ σ.functor.obj Z₂) m =
      δₗ F.toFunctor (σ.functor.obj Z₁) (σ.functor.obj Z₂ ⊙ₗ m) ≫
        σ.functor.obj Z₁ ⊴ₗ δₗ F.toFunctor (σ.functor.obj Z₂) m ≫
        (αₗ (σ.functor.obj Z₁) (σ.functor.obj Z₂) n).inv :=
    (δₗ_associativity_inv F.toFunctor (σ.functor.obj Z₁) (σ.functor.obj Z₂) m).symm
  let γ₁' : Z₁ ⊙ₗ F.toFunctor.obj (Z₂ ⊙ₗ m) ⟶ Z₁ ⊙ₗ F.toFunctor.obj (Z₂ ⊙ₗ m) :=
    (monodromy e₁ e₂ Z₁ F).hom.app (Z₂ ⊙ₗ m)
  let γ₁ : Z₁ ⊙ₗ n ⟶ Z₁ ⊙ₗ n := (monodromy e₁ e₂ Z₁ F).hom.app m
  have hstep1 : (monodromy e₁ e₂ (Z₁ ⊗ Z₂) F).hom.app m =
      (αₗ Z₁ Z₂ n).hom ≫ Z₁ ⊴ₗ μₗ F.toFunctor Z₂ m ≫ γ₁' ≫
        Z₁ ⊴ₗ (F.toFunctor.map f₂ ≫ δₗ F.toFunctor (σ.functor.obj Z₂) m ≫ g₂) ≫
        (αₗ Z₁ Z₂ n).inv := by
    change μₗ F.toFunctor (Z₁ ⊗ Z₂) m ≫ F.toFunctor.map f₁₂ ≫
        δₗ F.toFunctor (σ.functor.obj (Z₁ ⊗ Z₂)) m ≫ g₁₂ = _
    rw [hμF, assoc, assoc, assoc, ← F.toFunctor.map_comp_assoc, he₁',
      F.toFunctor.map_comp_assoc, F.toFunctor.map_comp_assoc, F.toFunctor.map_comp_assoc,
      δₗ_naturality_left_assoc F.toFunctor (μ σ.functor Z₁ Z₂) m, reassoc_of% hδF,
      reassoc_of% (δₗ_naturality_right F.toFunctor (σ.functor.obj Z₁) f₂), he₂']
    have hnat2 :
        σ.functor.obj Z₁ ⊴ₗ (F.toFunctor.map f₂ ≫ δₗ F.toFunctor (σ.functor.obj Z₂) m ≫ g₂) ≫ g₁ =
        g₁f ≫ Z₁ ⊴ₗ (F.toFunctor.map f₂ ≫ δₗ F.toFunctor (σ.functor.obj Z₂) m ≫ g₂) :=
      (e₂.inv.app Z₁).hom.naturality (F.toFunctor.map f₂ ≫ δₗ F.toFunctor (σ.functor.obj Z₂) m ≫ g₂)
    simp only [actionHomRight_comp, assoc] at hnat2 ⊢
    rw [reassoc_of% hnat2]
    have hγ₁' : γ₁' = μₗ F.toFunctor Z₁ (Z₂ ⊙ₗ m) ≫ F.toFunctor.map f₁ ≫
        δₗ F.toFunctor (σ.functor.obj Z₁) (Z₂ ⊙ₗ m) ≫ g₁f :=
      monodromy_app e₁ e₂ Z₁ F (Z₂ ⊙ₗ m)
    rw [hγ₁']
    simp only [assoc]
  have hll' : Z₁ ⊴ₗ μₗ F.toFunctor Z₂ m ≫ γ₁' =
      (αₗ Z₁ Z₂ n).inv ≫ (β_ Z₂ Z₁).inv ⊵ₗ n ≫ (αₗ Z₂ Z₁ n).hom ≫ Z₂ ⊴ₗ γ₁ ≫
        (αₗ Z₂ Z₁ n).inv ≫ (β_ Z₂ Z₁).hom ⊵ₗ n ≫ (αₗ Z₁ Z₂ n).hom ≫
        Z₁ ⊴ₗ μₗ F.toFunctor Z₂ m := by
    have hll : (((αₗ Z₂ Z₁ n).inv ≫ (β_ Z₂ Z₁).hom ⊵ₗ n ≫ (αₗ Z₁ Z₂ n).hom) ≫
        Z₁ ⊴ₗ μₗ F.toFunctor Z₂ m) ≫ γ₁' =
        Z₂ ⊴ₗ γ₁ ≫ (((αₗ Z₂ Z₁ n).inv ≫ (β_ Z₂ Z₁).hom ⊵ₗ n ≫ (αₗ Z₁ Z₂ n).hom) ≫
          Z₁ ⊴ₗ μₗ F.toFunctor Z₂ m) :=
      NatTrans.IsLeftLinear.μₗ_comp_app (monodromy e₁ e₂ Z₁ F).hom Z₂ m
    rw [← cancel_epi ((αₗ Z₂ Z₁ n).inv ≫ (β_ Z₂ Z₁).hom ⊵ₗ n ≫ (αₗ Z₁ Z₂ n).hom)]
    simp only [assoc, Iso.hom_inv_id_assoc, hom_inv_actionHomLeft_assoc, Iso.inv_hom_id_assoc]
    simpa only [assoc] using hll
  rw [hstep1, reassoc_of% hll', Iso.hom_inv_id_assoc, ← actionHomRight_comp_assoc]
  rfl

variable [RigidCategory B] [PivotalCategory B]

/-- The Verlinde operator `Φ_Z(F) := modPartialTrace Z (monodromy e₁ e₂ Z F) : F ⟶ F`. -/
def monodromyTrace (e₁ : alphaPlus B M₁ ≅ σ.functor ⋙ alphaMinus B M₁)
    (e₂ : alphaPlus B M₂ ≅ σ.functor ⋙ alphaMinus B M₂) (Z : B)
    (F : LeftLinearFunctor B M₁ M₂) : F ⟶ F :=
  modPartialTrace Z (monodromy e₁ e₂ Z F)

theorem monodromyTrace_naturality (e₁ : alphaPlus B M₁ ≅ σ.functor ⋙ alphaMinus B M₁)
    (e₂ : alphaPlus B M₂ ≅ σ.functor ⋙ alphaMinus B M₂) (Z : B)
    {F G : LeftLinearFunctor B M₁ M₂} (τ : F ⟶ G) :
    τ ≫ monodromyTrace e₁ e₂ Z G = monodromyTrace e₁ e₂ Z F ≫ τ :=
  modPartialTrace_naturality Z τ _ _ (monodromy_naturality_functor e₁ e₂ Z τ)

theorem monodromyTrace_congr (e₁ : alphaPlus B M₁ ≅ σ.functor ⋙ alphaMinus B M₁)
    (e₂ : alphaPlus B M₂ ≅ σ.functor ⋙ alphaMinus B M₂) {Z Z' : B} (iso : Z ≅ Z')
    (F : LeftLinearFunctor B M₁ M₂) :
    monodromyTrace e₁ e₂ Z F = monodromyTrace e₁ e₂ Z' F := by
  let γZ : F.comp (alphaPlusObj B M₂ Z) ⟶ F.comp (alphaPlusObj B M₂ Z) := monodromy e₁ e₂ Z F
  let γZ' : F.comp (alphaPlusObj B M₂ Z') ⟶ F.comp (alphaPlusObj B M₂ Z') := monodromy e₁ e₂ Z' F
  let wH : F.comp (alphaPlusObj B M₂ Z) ⟶ F.comp (alphaPlusObj B M₂ Z') :=
    LeftLinearFunctor.whiskerLeftComp F ((alphaPlus B M₂).map iso.hom)
  let wI : F.comp (alphaPlusObj B M₂ Z') ⟶ F.comp (alphaPlusObj B M₂ Z) :=
    LeftLinearFunctor.whiskerLeftComp F ((alphaPlus B M₂).map iso.inv)
  have h1 : γZ = wH ≫ (γZ' ≫ wI) := by
    ext m
    have hnm := congrArg (fun k ↦ k.hom.app m) (monodromy_naturality_obj e₁ e₂ iso.hom F)
    let γm : Z ⊙ₗ F.toFunctor.obj m ⟶ Z ⊙ₗ F.toFunctor.obj m := γZ.hom.app m
    let γm' : Z' ⊙ₗ F.toFunctor.obj m ⟶ Z' ⊙ₗ F.toFunctor.obj m := γZ'.hom.app m
    change γm = iso.hom ⊵ₗ F.toFunctor.obj m ≫ γm' ≫ iso.inv ⊵ₗ F.toFunctor.obj m
    change iso.hom ⊵ₗ F.toFunctor.obj m ≫ γm' = γm ≫ iso.hom ⊵ₗ F.toFunctor.obj m at hnm
    rw [reassoc_of% hnm, ← comp_actionHomLeft, Iso.hom_inv_id, id_actionHomLeft, comp_id]
  have h2 : (γZ' ≫ wI) ≫ wH = γZ' := by
    ext m
    let γm' : Z' ⊙ₗ F.toFunctor.obj m ⟶ Z' ⊙ₗ F.toFunctor.obj m := γZ'.hom.app m
    change (γm' ≫ iso.inv ⊵ₗ F.toFunctor.obj m) ≫ iso.hom ⊵ₗ F.toFunctor.obj m = γm'
    rw [assoc, ← comp_actionHomLeft, Iso.inv_hom_id, id_actionHomLeft, comp_id]
  exact calc
    modPartialTrace Z γZ = modPartialTrace Z (wH ≫ (γZ' ≫ wI)) := congrArg (modPartialTrace Z) h1
    _ = modPartialTrace Z' ((γZ' ≫ wI) ≫ wH) := modPartialTrace_cyclicity iso.hom (γZ' ≫ wI)
    _ = modPartialTrace Z' γZ' := congrArg (modPartialTrace Z') h2

theorem monodromyTrace_biproduct [Preadditive B] [Linear ℂ B] [Preadditive M₂] [Linear ℂ M₂]
    (hb₂ : IsBilinearLeftAction ℂ B M₂)
    (e₁ : alphaPlus B M₁ ≅ σ.functor ⋙ alphaMinus B M₁)
    (e₂ : alphaPlus B M₂ ≅ σ.functor ⋙ alphaMinus B M₂)
    {ι : Type*} [Fintype ι] (f : ι → B) [HasBiproduct f] (F : LeftLinearFunctor B M₁ M₂) :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
    monodromyTrace e₁ e₂ (⨁ f) F = ∑ i : ι, monodromyTrace e₁ e₂ (f i) F := by
  dsimp only
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
  let γF : F.comp (alphaPlusObj B M₂ (⨁ f)) ⟶ F.comp (alphaPlusObj B M₂ (⨁ f)) :=
    monodromy e₁ e₂ (⨁ f) F
  let wπ (i : ι) : F.comp (alphaPlusObj B M₂ (⨁ f)) ⟶ F.comp (alphaPlusObj B M₂ (f i)) :=
    LeftLinearFunctor.whiskerLeftComp F ((alphaPlus B M₂).map (biproduct.π f i))
  let wι (i : ι) : F.comp (alphaPlusObj B M₂ (f i)) ⟶ F.comp (alphaPlusObj B M₂ (⨁ f)) :=
    LeftLinearFunctor.whiskerLeftComp F ((alphaPlus B M₂).map (biproduct.ι f i))
  let term (i : ι) :
      F.comp (alphaPlusObj B M₂ (⨁ f)) ⟶ F.comp (alphaPlusObj B M₂ (⨁ f)) :=
    wπ i ≫ (wι i ≫ γF)
  have hsplit : γF = ∑ i : ι, term i := by
    ext m
    let n := F.toFunctor.obj m
    let γ : (⨁ f) ⊙ₗ n ⟶ (⨁ f) ⊙ₗ n := γF.hom.app m
    let _ := (hb₂.2 n).1
    have hsum : (∑ i : ι, term i).hom.app m =
        ∑ i : ι, (biproduct.π f i ≫ biproduct.ι f i) ⊵ₗ n ≫ γ := by
      have happ (s : Finset ι) : (∑ i ∈ s, term i).hom.app m =
          ∑ i ∈ s, (biproduct.π f i ≫ biproduct.ι f i) ⊵ₗ n ≫ γ := by
        classical
        induction s using Finset.induction with
        | empty =>
          rw [Finset.sum_empty, Finset.sum_empty, LeftLinearFunctor.zero_hom_app hb₂]
          rfl
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, LeftLinearFunctor.add_hom_app hb₂, ih]
          congr 1
          change biproduct.π f a ⊵ₗ n ≫ biproduct.ι f a ⊵ₗ n ≫ γ =
            (biproduct.π f a ≫ biproduct.ι f a) ⊵ₗ n ≫ γ
          rw [comp_actionHomLeft, assoc]
      exact happ Finset.univ
    change γ = _
    rw [hsum, ← Preadditive.sum_comp]
    have hact : ∑ i : ι, (biproduct.π f i ≫ biproduct.ι f i) ⊵ₗ n =
        (∑ i : ι, biproduct.π f i ≫ biproduct.ι f i) ⊵ₗ n :=
      ((actionRight B n).map_sum _ _).symm
    rw [hact, biproduct.total, id_actionHomLeft, id_comp]
  change modPartialTrace (⨁ f) γF = _
  rw [hsplit, modPartialTrace_sum hb₂]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h2 : (wι i ≫ γF) ≫ wπ i = monodromy e₁ e₂ (f i) F := by
    ext m
    have hnm := congrArg (fun k ↦ k.hom.app m)
      (monodromy_naturality_obj e₁ e₂ (biproduct.ι f i) F)
    let γm : f i ⊙ₗ F.toFunctor.obj m ⟶ f i ⊙ₗ F.toFunctor.obj m :=
      (monodromy e₁ e₂ (f i) F).hom.app m
    let γFm : (⨁ f) ⊙ₗ F.toFunctor.obj m ⟶ (⨁ f) ⊙ₗ F.toFunctor.obj m := γF.hom.app m
    change (biproduct.ι f i ⊵ₗ F.toFunctor.obj m ≫ γFm) ≫
        biproduct.π f i ⊵ₗ F.toFunctor.obj m = γm
    change biproduct.ι f i ⊵ₗ F.toFunctor.obj m ≫ γFm =
        γm ≫ biproduct.ι f i ⊵ₗ F.toFunctor.obj m at hnm
    rw [hnm, assoc, ← comp_actionHomLeft, biproduct.ι_π_self, id_actionHomLeft, comp_id]
  exact (modPartialTrace_cyclicity (biproduct.π f i) (wι i ≫ γF)).trans
    (congrArg (modPartialTrace (f i)) h2)

private lemma modPartialTrace_id_app (Z : B) (F : LeftLinearFunctor B M₁ M₂) (m : M₁) :
    (modPartialTrace Z (𝟙 (F.comp (alphaPlusObj B M₂ Z)))).hom.app m =
      (λₗ[B] (F.toFunctor.obj m)).inv ≫ (pivCoev Z ≫ ε_ Z Zᘁ) ⊵ₗ (F.toFunctor.obj m) ≫
        (λₗ[B] (F.toFunctor.obj m)).hom := by
  rw [modPartialTrace_app]
  change (λₗ[B] (F.toFunctor.obj m)).inv ≫ pivCoev Z ⊵ₗ (F.toFunctor.obj m) ≫
      (αₗ Zᘁ Z (F.toFunctor.obj m)).hom ≫ Zᘁ ⊴ₗ 𝟙 (Z ⊙ₗ F.toFunctor.obj m) ≫
      (αₗ Zᘁ Z (F.toFunctor.obj m)).inv ≫ ε_ Z Zᘁ ⊵ₗ (F.toFunctor.obj m) ≫
      (λₗ[B] (F.toFunctor.obj m)).hom = _
  simp only [actionHomRight_id, id_comp, Iso.hom_inv_id_assoc, ← comp_actionHomLeft_assoc]

theorem monodromyTrace_tensorUnit (e₁ : alphaPlus B M₁ ≅ σ.functor ⋙ alphaMinus B M₁)
    (e₂ : alphaPlus B M₂ ≅ σ.functor ⋙ alphaMinus B M₂)
    [NatTrans.IsMonoidal e₁.hom] [NatTrans.IsMonoidal e₂.hom]
    (F : LeftLinearFunctor B M₁ M₂) :
    monodromyTrace e₁ e₂ (𝟙_ B) F = 𝟙 F := by
  have hm : monodromy e₁ e₂ (𝟙_ B) F = 𝟙 (F.comp (alphaPlusObj B M₂ (𝟙_ B))) := by
    ext m
    let n := F.toFunctor.obj m
    let f₁ : (𝟙_ B) ⊙ₗ m ⟶ σ.functor.obj (𝟙_ B) ⊙ₗ m := (e₁.hom.app (𝟙_ B)).hom.app m
    let g₁ : σ.functor.obj (𝟙_ B) ⊙ₗ n ⟶ (𝟙_ B) ⊙ₗ n := (e₂.inv.app (𝟙_ B)).hom.app n
    have he₁ : (λₗ[B] m).inv ≫ f₁ = (λₗ[B] m).inv ≫ ε σ.functor ⊵ₗ m :=
      congrArg (fun k ↦ k.hom.app m) (NatTrans.IsMonoidal.unit (τ := e₁.hom))
    have _ : NatTrans.IsMonoidal e₂.inv := inferInstance
    have he₂ : (λₗ[B] n).inv ≫ ε σ.functor ⊵ₗ n ≫ g₁ = (λₗ[B] n).inv := by
      have h := congrArg (fun k ↦ k.hom.app n) (NatTrans.IsMonoidal.unit (τ := e₂.inv))
      change ((λₗ[B] n).inv ≫ ε σ.functor ⊵ₗ n) ≫ g₁ = (λₗ[B] n).inv at h
      simpa only [assoc] using h
    have hμ : μₗ F.toFunctor (𝟙_ B) m = (λₗ[B] n).hom ≫ F.toFunctor.map (λₗ[B] m).inv := by
      rw [← cancel_mono (F.toFunctor.map (λₗ[B] m).hom), assoc, ← F.toFunctor.map_comp,
        Iso.inv_hom_id, F.toFunctor.map_id, comp_id, ← μₗ_unitality F.toFunctor m]
    have hδ : F.toFunctor.map (λₗ[B] m).inv ≫ δₗ F.toFunctor (𝟙_ B) m = (λₗ[B] n).inv := by
      rw [← δₗ_unitality_inv F.toFunctor m]
    change μₗ F.toFunctor (𝟙_ B) m ≫ F.toFunctor.map f₁ ≫
        δₗ F.toFunctor (σ.functor.obj (𝟙_ B)) m ≫ g₁ = 𝟙 ((𝟙_ B) ⊙ₗ n)
    rw [hμ, assoc, ← F.toFunctor.map_comp_assoc, he₁,
      F.toFunctor.map_comp_assoc, δₗ_naturality_left_assoc F.toFunctor (ε σ.functor) m,
      reassoc_of% hδ]
    change (λₗ[B] n).hom ≫ (λₗ[B] n).inv ≫ ε σ.functor ⊵ₗ n ≫ g₁ = 𝟙 ((𝟙_ B) ⊙ₗ n)
    rw [he₂, Iso.hom_inv_id]
  ext m
  rw [monodromyTrace, hm, modPartialTrace_id_app, pivCoev_comp_eval, leftDim_unit,
    id_actionHomLeft, id_comp, Iso.inv_hom_id]
  rfl

/-- Multiplicativity `Φ_{Z₁ ⊗ Z₂}(F) = Φ_{Z₁}(F) ≫ Φ_{Z₂}(F)` of Verlinde operators. -/
theorem monodromyTrace_tensor (e₁ : alphaPlus B M₁ ≅ σ.functor ⋙ alphaMinus B M₁)
    (e₂ : alphaPlus B M₂ ≅ σ.functor ⋙ alphaMinus B M₂)
    [NatTrans.IsMonoidal e₁.hom] [NatTrans.IsMonoidal e₂.hom]
    (Z₁ Z₂ : B) (F : LeftLinearFunctor B M₁ M₂) :
    monodromyTrace e₁ e₂ (Z₁ ⊗ Z₂) F =
      monodromyTrace e₁ e₂ Z₁ F ≫ monodromyTrace e₁ e₂ Z₂ F := by
  ext m
  let n := F.toFunctor.obj m
  let γ₁ : Z₁ ⊙ₗ n ⟶ Z₁ ⊙ₗ n := (monodromy e₁ e₂ Z₁ F).hom.app m
  let γ₂ : Z₂ ⊙ₗ n ⟶ Z₂ ⊙ₗ n := (monodromy e₁ e₂ Z₂ F).hom.app m
  let γ₁₂ : (Z₁ ⊗ Z₂) ⊙ₗ n ⟶ (Z₁ ⊗ Z₂) ⊙ₗ n := (monodromy e₁ e₂ (Z₁ ⊗ Z₂) F).hom.app m
  let A : Z₁ ⊙ₗ (Z₂ ⊙ₗ n) ⟶ Z₁ ⊙ₗ (Z₂ ⊙ₗ n) :=
    (αₗ Z₁ Z₂ n).inv ≫ (β_ Z₂ Z₁).inv ⊵ₗ n ≫ (αₗ Z₂ Z₁ n).hom ≫ Z₂ ⊴ₗ γ₁ ≫
      (αₗ Z₂ Z₁ n).inv ≫ (β_ Z₂ Z₁).hom ⊵ₗ n ≫ (αₗ Z₁ Z₂ n).hom
  -- Step 1: Nested partial trace decomposition of `modPartialTrace (Z₁ ⊗ Z₂)`.
  have hnest : (monodromyTrace e₁ e₂ (Z₁ ⊗ Z₂) F).hom.app m =
      (λₗ[B] n).inv ≫ pivCoev Z₂ ⊵ₗ n ≫ (αₗ Z₂ᘁ Z₂ n).hom ≫
        Z₂ᘁ ⊴ₗ ((λₗ[B] (Z₂ ⊙ₗ n)).inv ≫ pivCoev Z₁ ⊵ₗ (Z₂ ⊙ₗ n) ≫
          (αₗ Z₁ᘁ Z₁ (Z₂ ⊙ₗ n)).hom ≫ Z₁ᘁ ⊴ₗ (A ≫ Z₁ ⊴ₗ γ₂) ≫
          (αₗ Z₁ᘁ Z₁ (Z₂ ⊙ₗ n)).inv ≫ ε_ Z₁ Z₁ᘁ ⊵ₗ (Z₂ ⊙ₗ n) ≫ (λₗ[B] (Z₂ ⊙ₗ n)).hom) ≫
        (αₗ Z₂ᘁ Z₂ n).inv ≫ ε_ Z₂ Z₂ᘁ ⊵ₗ n ≫ (λₗ[B] n).hom := by
    have hAZ : (αₗ Z₁ Z₂ n).inv ≫ γ₁₂ ≫ (αₗ Z₁ Z₂ n).hom = A ≫ Z₁ ⊴ₗ γ₂ := by
      have hmt : γ₁₂ = (β_ Z₂ Z₁).inv ⊵ₗ n ≫ (αₗ Z₂ Z₁ n).hom ≫ Z₂ ⊴ₗ γ₁ ≫
          (αₗ Z₂ Z₁ n).inv ≫ (β_ Z₂ Z₁).hom ⊵ₗ n ≫ (αₗ Z₁ Z₂ n).hom ≫
          Z₁ ⊴ₗ γ₂ ≫ (αₗ Z₁ Z₂ n).inv :=
        monodromy_tensor e₁ e₂ Z₁ Z₂ F m
      rw [hmt]
      simp only [A, assoc, Iso.inv_hom_id, comp_id]
    rw [monodromyTrace, modPartialTrace_app]
    change (λₗ[B] n).inv ≫ pivCoev (Z₁ ⊗ Z₂) ⊵ₗ n ≫ (αₗ (Z₁ ⊗ Z₂)ᘁ (Z₁ ⊗ Z₂) n).hom ≫
        (Z₁ ⊗ Z₂)ᘁ ⊴ₗ γ₁₂ ≫ (αₗ (Z₁ ⊗ Z₂)ᘁ (Z₁ ⊗ Z₂) n).inv ≫
        ε_ (Z₁ ⊗ Z₂) (Z₁ ⊗ Z₂)ᘁ ⊵ₗ n ≫ (λₗ[B] n).hom = _
    let iso := rightDualTensorIso Z₁ Z₂
    have hcoev : pivCoev (Z₁ ⊗ Z₂) ≫ iso.hom ▷ (Z₁ ⊗ Z₂) =
        pivCoev Z₂ ≫ (ρ_ Z₂ᘁ).inv ▷ Z₂ ≫ (Z₂ᘁ ◁ pivCoev Z₁) ▷ Z₂ ≫
          (α_ Z₂ᘁ Z₁ᘁ Z₁).inv ▷ Z₂ ≫ (α_ (Z₂ᘁ ⊗ Z₁ᘁ) Z₁ Z₂).hom := by
      have h0 := pivotalExactPairing_tensor_coevaluation Z₁ Z₂
      let _ : ExactPairing Z₁ᘁ Z₁ := pivotalExactPairing Z₁
      let _ : ExactPairing Z₂ᘁ Z₂ := pivotalExactPairing Z₂
      rw [ExactPairing.tensor_coevaluation] at h0
      rw [h0]
      change η_ Z₂ᘁ Z₂ ⊗≫ (Z₂ᘁ ◁ η_ Z₁ᘁ Z₁) ▷ Z₂ ⊗≫ 𝟙 ((Z₂ᘁ ⊗ Z₁ᘁ) ⊗ Z₁ ⊗ Z₂) =
        η_ Z₂ᘁ Z₂ ≫ (ρ_ Z₂ᘁ).inv ▷ Z₂ ≫ (Z₂ᘁ ◁ η_ Z₁ᘁ Z₁) ▷ Z₂ ≫
          (α_ Z₂ᘁ Z₁ᘁ Z₁).inv ▷ Z₂ ≫ (α_ (Z₂ᘁ ⊗ Z₁ᘁ) Z₁ Z₂).hom
      monoidal
    have hev : iso.inv ▷ (Z₁ ⊗ Z₂) ≫ ε_ (Z₁ ⊗ Z₂) (Z₁ ⊗ Z₂)ᘁ =
        (α_ (Z₂ᘁ ⊗ Z₁ᘁ) Z₁ Z₂).inv ≫ (α_ Z₂ᘁ Z₁ᘁ Z₁).hom ▷ Z₂ ≫
          (Z₂ᘁ ◁ ε_ Z₁ Z₁ᘁ) ▷ Z₂ ≫ (ρ_ Z₂ᘁ).hom ▷ Z₂ ≫ ε_ Z₂ Z₂ᘁ := by
      have h0 := (rightDualTensorIso_inv_whiskerRight_evaluation Z₁ Z₂).symm
      rw [ExactPairing.tensor_evaluation] at h0
      rw [← h0]; monoidal
    have hmid : (Z₁ ⊗ Z₂)ᘁ ⊴ₗ γ₁₂ =
        iso.hom ⊵ₗ ((Z₁ ⊗ Z₂) ⊙ₗ n) ≫ (Z₂ᘁ ⊗ Z₁ᘁ) ⊴ₗ γ₁₂ ≫ iso.inv ⊵ₗ ((Z₁ ⊗ Z₂) ⊙ₗ n) := by
      rw [← action_exchange_assoc, ← comp_actionHomLeft, Iso.hom_inv_id, id_actionHomLeft, comp_id]
    have hstep : pivCoev (Z₁ ⊗ Z₂) ⊵ₗ n ≫ (αₗ (Z₁ ⊗ Z₂)ᘁ (Z₁ ⊗ Z₂) n).hom ≫
        (Z₁ ⊗ Z₂)ᘁ ⊴ₗ γ₁₂ ≫ (αₗ (Z₁ ⊗ Z₂)ᘁ (Z₁ ⊗ Z₂) n).inv ≫
        ε_ (Z₁ ⊗ Z₂) (Z₁ ⊗ Z₂)ᘁ ⊵ₗ n =
        (pivCoev (Z₁ ⊗ Z₂) ≫ iso.hom ▷ (Z₁ ⊗ Z₂)) ⊵ₗ n ≫
          (αₗ ((Z₂ᘁ : B) ⊗ Z₁ᘁ) (Z₁ ⊗ Z₂) n).hom ≫ ((Z₂ᘁ : B) ⊗ Z₁ᘁ) ⊴ₗ γ₁₂ ≫
          (αₗ ((Z₂ᘁ : B) ⊗ Z₁ᘁ) (Z₁ ⊗ Z₂) n).inv ≫
          (iso.inv ▷ (Z₁ ⊗ Z₂) ≫ ε_ (Z₁ ⊗ Z₂) (Z₁ ⊗ Z₂)ᘁ) ⊵ₗ n := by
      rw [hmid]
      simp only [comp_actionHomLeft, whiskerRight_actionHomLeft, assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% hstep, hcoev, hev]
    have hL : (pivCoev Z₂ ≫ (ρ_ Z₂ᘁ).inv ▷ Z₂ ≫ (Z₂ᘁ ◁ pivCoev Z₁) ▷ Z₂ ≫
        (α_ Z₂ᘁ Z₁ᘁ Z₁).inv ▷ Z₂ ≫ (α_ ((Z₂ᘁ : B) ⊗ Z₁ᘁ) Z₁ Z₂).hom) ⊵ₗ n ≫
        (αₗ ((Z₂ᘁ : B) ⊗ Z₁ᘁ) (Z₁ ⊗ Z₂) n).hom =
        pivCoev Z₂ ⊵ₗ n ≫ (αₗ Z₂ᘁ Z₂ n).hom ≫
        (Z₂ᘁ : B) ⊴ₗ ((λₗ[B] (Z₂ ⊙ₗ n)).inv ≫ pivCoev Z₁ ⊵ₗ (Z₂ ⊙ₗ n) ≫
          (αₗ Z₁ᘁ Z₁ (Z₂ ⊙ₗ n)).hom ≫ (Z₁ᘁ : B) ⊴ₗ (αₗ Z₁ Z₂ n).inv) ≫
        (αₗ Z₂ᘁ Z₁ᘁ ((Z₁ ⊗ Z₂) ⊙ₗ n)).inv := by
      simp only [comp_actionHomLeft, whiskerRight_actionHomLeft, whiskerLeft_actionHomLeft,
        actionHomRight_comp, assoc, actionRightUnitor_inv, actionAssoc_inv_eq, actionAssoc_hom_eq]
      have hcomm :
          (αₗ Z₂ᘁ Z₁ᘁ (Z₁ ⊙ₗ (Z₂ ⊙ₗ n))).inv ≫ ((Z₂ᘁ : B) ⊗ Z₁ᘁ) ⊴ₗ (αₗ Z₁ Z₂ n).inv =
          (Z₂ᘁ : B) ⊴ₗ ((Z₁ᘁ : B) ⊴ₗ (αₗ Z₁ Z₂ n).inv) ≫
            (αₗ Z₂ᘁ Z₁ᘁ ((Z₁ ⊗ Z₂) ⊙ₗ n)).inv := by
        rw [← cancel_mono (αₗ Z₂ᘁ Z₁ᘁ ((Z₁ ⊗ Z₂) ⊙ₗ n)).hom]
        simp only [assoc, tensor_actionHomRight_assoc, Iso.inv_hom_id_assoc,
          Iso.inv_hom_id, comp_id]
      simp only [Iso.inv_hom_id_assoc, Iso.inv_hom_id, comp_id, hcomm]
    have hR : (αₗ Z₂ᘁ Z₁ᘁ ((Z₁ ⊗ Z₂) ⊙ₗ n)).inv ≫
        (αₗ ((Z₂ᘁ : B) ⊗ Z₁ᘁ) (Z₁ ⊗ Z₂) n).inv ≫
        ((α_ ((Z₂ᘁ : B) ⊗ Z₁ᘁ) Z₁ Z₂).inv ≫ (α_ Z₂ᘁ Z₁ᘁ Z₁).hom ▷ Z₂ ≫
          (Z₂ᘁ ◁ ε_ Z₁ Z₁ᘁ) ▷ Z₂ ≫ (ρ_ Z₂ᘁ).hom ▷ Z₂ ≫ ε_ Z₂ Z₂ᘁ) ⊵ₗ n =
        (Z₂ᘁ : B) ⊴ₗ ((Z₁ᘁ : B) ⊴ₗ (αₗ Z₁ Z₂ n).hom ≫ (αₗ Z₁ᘁ Z₁ (Z₂ ⊙ₗ n)).inv ≫
          ε_ Z₁ Z₁ᘁ ⊵ₗ (Z₂ ⊙ₗ n) ≫ (λₗ[B] (Z₂ ⊙ₗ n)).hom) ≫
        (αₗ Z₂ᘁ Z₂ n).inv ≫ ε_ Z₂ Z₂ᘁ ⊵ₗ n := by
      simp only [comp_actionHomLeft, whiskerRight_actionHomLeft, whiskerLeft_actionHomLeft,
        actionHomRight_comp, assoc, actionAssoc_inv_eq, actionAssoc_hom_eq, rightUnitor_actionHom]
      have hcomm' :
          (αₗ Z₂ᘁ Z₁ᘁ ((Z₁ ⊗ Z₂) ⊙ₗ n)).inv ≫ ((Z₂ᘁ : B) ⊗ Z₁ᘁ) ⊴ₗ (αₗ Z₁ Z₂ n).hom =
          (Z₂ᘁ : B) ⊴ₗ ((Z₁ᘁ : B) ⊴ₗ (αₗ Z₁ Z₂ n).hom) ≫
            (αₗ Z₂ᘁ Z₁ᘁ (Z₁ ⊙ₗ (Z₂ ⊙ₗ n))).inv := by
        rw [← cancel_mono (αₗ Z₂ᘁ Z₁ᘁ (Z₁ ⊙ₗ (Z₂ ⊙ₗ n))).hom]
        simp only [assoc, tensor_actionHomRight_assoc, Iso.inv_hom_id_assoc,
          Iso.inv_hom_id, comp_id]
      simp only [Iso.inv_hom_id_assoc, reassoc_of% hcomm']
    have hmid2 : (αₗ Z₂ᘁ Z₁ᘁ ((Z₁ ⊗ Z₂) ⊙ₗ n)).inv ≫ ((Z₂ᘁ : B) ⊗ Z₁ᘁ) ⊴ₗ γ₁₂ =
        (Z₂ᘁ : B) ⊴ₗ ((Z₁ᘁ : B) ⊴ₗ γ₁₂) ≫ (αₗ Z₂ᘁ Z₁ᘁ ((Z₁ ⊗ Z₂) ⊙ₗ n)).inv := by
      rw [← cancel_mono (αₗ Z₂ᘁ Z₁ᘁ ((Z₁ ⊗ Z₂) ⊙ₗ n)).hom]
      simp only [assoc, tensor_actionHomRight_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, comp_id]
    rw [reassoc_of% hL, reassoc_of% hmid2, reassoc_of% hR]
    simp only [← actionHomRight_comp_assoc, assoc]
    rw [hAZ]
  -- Step 2: Pull `Z₁ ⊴ₗ γ₂` out of the inner `Z₁`-trace.
  have hpullR : (λₗ[B] (Z₂ ⊙ₗ n)).inv ≫ pivCoev Z₁ ⊵ₗ (Z₂ ⊙ₗ n) ≫
      (αₗ Z₁ᘁ Z₁ (Z₂ ⊙ₗ n)).hom ≫ Z₁ᘁ ⊴ₗ (A ≫ Z₁ ⊴ₗ γ₂) ≫
      (αₗ Z₁ᘁ Z₁ (Z₂ ⊙ₗ n)).inv ≫ ε_ Z₁ Z₁ᘁ ⊵ₗ (Z₂ ⊙ₗ n) ≫ (λₗ[B] (Z₂ ⊙ₗ n)).hom =
      ((λₗ[B] (Z₂ ⊙ₗ n)).inv ≫ pivCoev Z₁ ⊵ₗ (Z₂ ⊙ₗ n) ≫
        (αₗ Z₁ᘁ Z₁ (Z₂ ⊙ₗ n)).hom ≫ Z₁ᘁ ⊴ₗ A ≫
        (αₗ Z₁ᘁ Z₁ (Z₂ ⊙ₗ n)).inv ≫ ε_ Z₁ Z₁ᘁ ⊵ₗ (Z₂ ⊙ₗ n) ≫ (λₗ[B] (Z₂ ⊙ₗ n)).hom) ≫ γ₂ := by
    have hinv : Z₁ᘁ ⊴ₗ (Z₁ ⊴ₗ γ₂) ≫ (αₗ Z₁ᘁ Z₁ (Z₂ ⊙ₗ n)).inv =
        (αₗ Z₁ᘁ Z₁ (Z₂ ⊙ₗ n)).inv ≫ (Z₁ᘁ ⊗ Z₁) ⊴ₗ γ₂ := by
      rw [← cancel_epi (αₗ Z₁ᘁ Z₁ (Z₂ ⊙ₗ n)).hom, Iso.hom_inv_id_assoc, ← tensor_actionHomRight]
    simp only [actionHomRight_comp, assoc]
    rw [reassoc_of% hinv, action_exchange_assoc, actionUnitIso_hom_naturality]
  -- Step 3: Evaluate the inner `Z₁`-trace of `A` as `Z₂ ⊴ₗ Φ_{Z₁}(F).hom.app m`.
  have hinner : (λₗ[B] (Z₂ ⊙ₗ n)).inv ≫ pivCoev Z₁ ⊵ₗ (Z₂ ⊙ₗ n) ≫
      (αₗ Z₁ᘁ Z₁ (Z₂ ⊙ₗ n)).hom ≫ Z₁ᘁ ⊴ₗ A ≫
      (αₗ Z₁ᘁ Z₁ (Z₂ ⊙ₗ n)).inv ≫ ε_ Z₁ Z₁ᘁ ⊵ₗ (Z₂ ⊙ₗ n) ≫ (λₗ[B] (Z₂ ⊙ₗ n)).hom =
      Z₂ ⊴ₗ ((monodromyTrace e₁ e₂ Z₁ F).hom.app m) := by
    have hslideL : (λ_ Z₂).inv ≫ pivCoev Z₁ ▷ Z₂ ≫ (α_ Z₁ᘁ Z₁ Z₂).hom ≫
        Z₁ᘁ ◁ (β_ Z₂ Z₁).inv =
        (ρ_ Z₂).inv ≫ Z₂ ◁ pivCoev Z₁ ≫ (α_ Z₂ Z₁ᘁ Z₁).inv ≫
          (β_ Z₂ Z₁ᘁ).hom ▷ Z₁ ≫ (α_ Z₁ᘁ Z₂ Z₁).hom := by
      have hb := braiding_inv_naturality_left (pivCoev Z₁) Z₂
      rw [braiding_tensor_right_inv, braiding_inv_tensorUnit_right] at hb
      rw [← cancel_mono ((α_ Z₁ᘁ Z₂ Z₁).inv ≫ (β_ Z₂ Z₁ᘁ).inv ▷ Z₁ ≫ (α_ Z₂ Z₁ᘁ Z₁).hom)]
      simp only [assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id,
        id_whiskerRight, id_comp, Iso.inv_hom_id, comp_id]
      simpa only [assoc, Iso.inv_hom_id_assoc] using congrArg ((λ_ Z₂).inv ≫ ·) hb
    have hslideR : Z₁ᘁ ◁ (β_ Z₂ Z₁).hom ≫ (α_ Z₁ᘁ Z₁ Z₂).inv ≫ ε_ Z₁ Z₁ᘁ ▷ Z₂ ≫ (λ_ Z₂).hom =
        (α_ Z₁ᘁ Z₂ Z₁).inv ≫ (β_ Z₂ Z₁ᘁ).inv ▷ Z₁ ≫ (α_ Z₂ Z₁ᘁ Z₁).hom ≫
          Z₂ ◁ ε_ Z₁ Z₁ᘁ ≫ (ρ_ Z₂).hom := by
      have hb := braiding_naturality_right Z₂ (ε_ Z₁ Z₁ᘁ)
      rw [braiding_tensor_right_hom, braiding_tensorUnit_right] at hb
      rw [← cancel_epi ((α_ Z₂ Z₁ᘁ Z₁).inv ≫ (β_ Z₂ Z₁ᘁ).hom ▷ Z₁ ≫ (α_ Z₁ᘁ Z₂ Z₁).hom)]
      simp only [assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id,
        id_whiskerRight, id_comp, Iso.inv_hom_id_assoc]
      simpa only [assoc, Iso.inv_hom_id, comp_id] using congrArg (· ≫ (λ_ Z₂).hom) hb.symm
    have hL_act : (λₗ[B] (Z₂ ⊙ₗ n)).inv ≫ pivCoev Z₁ ⊵ₗ (Z₂ ⊙ₗ n) ≫
        (αₗ Z₁ᘁ Z₁ (Z₂ ⊙ₗ n)).hom ≫ Z₁ᘁ ⊴ₗ ((αₗ Z₁ Z₂ n).inv ≫ (β_ Z₂ Z₁).inv ⊵ₗ n ≫
          (αₗ Z₂ Z₁ n).hom) =
        Z₂ ⊴ₗ ((λₗ[B] n).inv ≫ pivCoev Z₁ ⊵ₗ n ≫ (αₗ Z₁ᘁ Z₁ n).hom) ≫
          (αₗ Z₂ Z₁ᘁ (Z₁ ⊙ₗ n)).inv ≫ (β_ Z₂ Z₁ᘁ).hom ⊵ₗ (Z₁ ⊙ₗ n) ≫
          (αₗ Z₁ᘁ Z₂ (Z₁ ⊙ₗ n)).hom := by
      have h := congrArg (fun f ↦ f ⊵ₗ n ≫ (αₗ Z₁ᘁ (Z₂ ⊗ Z₁) n).hom ≫
        Z₁ᘁ ⊴ₗ (αₗ Z₂ Z₁ n).hom) hslideL
      simp only [comp_actionHomLeft, whiskerRight_actionHomLeft, whiskerLeft_actionHomLeft,
        assoc, actionLeftUnitor_inv, actionRightUnitor_inv,
        actionAssoc_hom_eq, actionAssoc_inv_eq] at h
      simp only [actionHomRight_comp, assoc, Iso.inv_hom_id_assoc] at h ⊢
      simpa only [← actionHomRight_comp_assoc, ← actionHomRight_comp, Iso.inv_hom_id,
        Iso.inv_hom_id_assoc, actionHomRight_id, id_comp, comp_id] using h
    have hR_act : Z₁ᘁ ⊴ₗ ((αₗ Z₂ Z₁ n).inv ≫ (β_ Z₂ Z₁).hom ⊵ₗ n ≫ (αₗ Z₁ Z₂ n).hom) ≫
        (αₗ Z₁ᘁ Z₁ (Z₂ ⊙ₗ n)).inv ≫ ε_ Z₁ Z₁ᘁ ⊵ₗ (Z₂ ⊙ₗ n) ≫ (λₗ[B] (Z₂ ⊙ₗ n)).hom =
        (αₗ Z₁ᘁ Z₂ (Z₁ ⊙ₗ n)).inv ≫ (β_ Z₂ Z₁ᘁ).inv ⊵ₗ (Z₁ ⊙ₗ n) ≫
          (αₗ Z₂ Z₁ᘁ (Z₁ ⊙ₗ n)).hom ≫
          Z₂ ⊴ₗ ((αₗ Z₁ᘁ Z₁ n).inv ≫ ε_ Z₁ Z₁ᘁ ⊵ₗ n ≫ (λₗ[B] n).hom) := by
      have h := congrArg (fun f ↦ Z₁ᘁ ⊴ₗ (αₗ Z₂ Z₁ n).inv ≫ (αₗ Z₁ᘁ (Z₂ ⊗ Z₁) n).inv ≫ f ⊵ₗ n)
        hslideR
      simp only [comp_actionHomLeft, whiskerRight_actionHomLeft, whiskerLeft_actionHomLeft,
        leftUnitor_actionHom, rightUnitor_actionHom, assoc, actionAssoc_inv_eq,
        actionAssoc_hom_eq] at h
      simp only [actionHomRight_comp, assoc, Iso.inv_hom_id_assoc] at h ⊢
      simpa only [← actionHomRight_comp_assoc, ← actionHomRight_comp, Iso.inv_hom_id,
        Iso.inv_hom_id_assoc, actionHomRight_id, id_comp, comp_id] using h
    have hmidγ : (αₗ Z₂ Z₁ᘁ (Z₁ ⊙ₗ n)).inv ≫ (β_ Z₂ Z₁ᘁ).hom ⊵ₗ (Z₁ ⊙ₗ n) ≫
        (αₗ Z₁ᘁ Z₂ (Z₁ ⊙ₗ n)).hom ≫ Z₁ᘁ ⊴ₗ (Z₂ ⊴ₗ γ₁) ≫
        (αₗ Z₁ᘁ Z₂ (Z₁ ⊙ₗ n)).inv ≫ (β_ Z₂ Z₁ᘁ).inv ⊵ₗ (Z₁ ⊙ₗ n) ≫
        (αₗ Z₂ Z₁ᘁ (Z₁ ⊙ₗ n)).hom = Z₂ ⊴ₗ (Z₁ᘁ ⊴ₗ γ₁) := by
      have hinv1 : Z₁ᘁ ⊴ₗ (Z₂ ⊴ₗ γ₁) ≫ (αₗ Z₁ᘁ Z₂ (Z₁ ⊙ₗ n)).inv =
          (αₗ Z₁ᘁ Z₂ (Z₁ ⊙ₗ n)).inv ≫ (Z₁ᘁ ⊗ Z₂) ⊴ₗ γ₁ := by
        rw [← cancel_epi (αₗ Z₁ᘁ Z₂ (Z₁ ⊙ₗ n)).hom, Iso.hom_inv_id_assoc, ← tensor_actionHomRight]
      rw [reassoc_of% hinv1, Iso.hom_inv_id_assoc, action_exchange_assoc,
        ← comp_actionHomLeft_assoc, Iso.hom_inv_id, id_actionHomLeft, id_comp,
        tensor_actionHomRight]
      simp only [assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, comp_id]
    calc
      (λₗ[B] (Z₂ ⊙ₗ n)).inv ≫ pivCoev Z₁ ⊵ₗ (Z₂ ⊙ₗ n) ≫
          (αₗ Z₁ᘁ Z₁ (Z₂ ⊙ₗ n)).hom ≫ Z₁ᘁ ⊴ₗ A ≫
          (αₗ Z₁ᘁ Z₁ (Z₂ ⊙ₗ n)).inv ≫ ε_ Z₁ Z₁ᘁ ⊵ₗ (Z₂ ⊙ₗ n) ≫ (λₗ[B] (Z₂ ⊙ₗ n)).hom
          = ((λₗ[B] (Z₂ ⊙ₗ n)).inv ≫ pivCoev Z₁ ⊵ₗ (Z₂ ⊙ₗ n) ≫
              (αₗ Z₁ᘁ Z₁ (Z₂ ⊙ₗ n)).hom ≫
              Z₁ᘁ ⊴ₗ ((αₗ Z₁ Z₂ n).inv ≫ (β_ Z₂ Z₁).inv ⊵ₗ n ≫ (αₗ Z₂ Z₁ n).hom)) ≫
            Z₁ᘁ ⊴ₗ (Z₂ ⊴ₗ γ₁) ≫
            (Z₁ᘁ ⊴ₗ ((αₗ Z₂ Z₁ n).inv ≫ (β_ Z₂ Z₁).hom ⊵ₗ n ≫ (αₗ Z₁ Z₂ n).hom) ≫
              (αₗ Z₁ᘁ Z₁ (Z₂ ⊙ₗ n)).inv ≫ ε_ Z₁ Z₁ᘁ ⊵ₗ (Z₂ ⊙ₗ n) ≫
              (λₗ[B] (Z₂ ⊙ₗ n)).hom) := by
        simp only [A, actionHomRight_comp, assoc]
      _ = Z₂ ⊴ₗ ((λₗ[B] n).inv ≫ pivCoev Z₁ ⊵ₗ n ≫ (αₗ Z₁ᘁ Z₁ n).hom) ≫
            Z₂ ⊴ₗ (Z₁ᘁ ⊴ₗ γ₁) ≫
            Z₂ ⊴ₗ ((αₗ Z₁ᘁ Z₁ n).inv ≫ ε_ Z₁ Z₁ᘁ ⊵ₗ n ≫ (λₗ[B] n).hom) := by
        rw [hL_act, hR_act]; simp only [assoc, reassoc_of% hmidγ]
      _ = Z₂ ⊴ₗ ((monodromyTrace e₁ e₂ Z₁ F).hom.app m) := by
        rw [monodromyTrace, modPartialTrace_app]
        simp only [← actionHomRight_comp, assoc]
        rfl
  -- Step 4: Pull `Z₂ ⊴ₗ Φ_{Z₁}(F).hom.app m` out on the left of the outer `Z₂`-trace.
  let φ₁ : n ⟶ n := (monodromyTrace e₁ e₂ Z₁ F).hom.app m
  change (monodromyTrace e₁ e₂ (Z₁ ⊗ Z₂) F).hom.app m =
    φ₁ ≫ (monodromyTrace e₁ e₂ Z₂ F).hom.app m
  rw [hnest, hpullR, hinner]
  conv_rhs => rw [monodromyTrace, modPartialTrace_app]
  change (λₗ[B] n).inv ≫ pivCoev Z₂ ⊵ₗ n ≫ (αₗ Z₂ᘁ Z₂ n).hom ≫
      Z₂ᘁ ⊴ₗ (Z₂ ⊴ₗ φ₁ ≫ γ₂) ≫ (αₗ Z₂ᘁ Z₂ n).inv ≫ ε_ Z₂ Z₂ᘁ ⊵ₗ n ≫ (λₗ[B] n).hom =
    φ₁ ≫ (λₗ[B] n).inv ≫ pivCoev Z₂ ⊵ₗ n ≫ (αₗ Z₂ᘁ Z₂ n).hom ≫
      Z₂ᘁ ⊴ₗ γ₂ ≫ (αₗ Z₂ᘁ Z₂ n).inv ≫ ε_ Z₂ Z₂ᘁ ⊵ₗ n ≫ (λₗ[B] n).hom
  rw [← actionUnitIso_inv_naturality_assoc, action_exchange_assoc,
    tensor_actionHomRight_assoc, Iso.inv_hom_id_assoc, ← actionHomRight_comp_assoc]

/-! ### Evaluation of Verlinde Operators under a Modular Realization -/

section ModularMonodromyEval

variable {I : Type*} [Fintype I] [DecidableEq I] {M : ModularFusionRing I}
  [Abelian B] [Linear ℂ B] [IsFiniteSemisimpleCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B]
  [SphericalCategory B] [BalancedCategory B] [RibbonCategory B]
  [Simple (𝟙_ B)] [FiniteDimensional ℂ (𝟙_ B ⟶ 𝟙_ B)]

theorem monodromyTrace_fusion [Preadditive M₂] [Linear ℂ M₂]
    (hb₂ : IsBilinearLeftAction ℂ B M₂)
    {e : I ≃ SimpleClasses B} (h : IsModularRealization M B e)
    (e₁ : alphaPlus B M₁ ≅ σ.functor ⋙ alphaMinus B M₁)
    (e₂ : alphaPlus B M₂ ≅ σ.functor ⋙ alphaMinus B M₂)
    [NatTrans.IsMonoidal e₁.hom] [NatTrans.IsMonoidal e₂.hom]
    (a b : I) (F : LeftLinearFunctor B M₁ M₂) :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
    let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
    monodromyTrace e₁ e₂ (e a).repr F ≫ monodromyTrace e₁ e₂ (e b).repr F =
      ∑ c : I, (M.fusion a b c : ℂ) • monodromyTrace e₁ e₂ (e c).repr F := by
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
  let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
  rw [← monodromyTrace_tensor e₁ e₂ (e a).repr (e b).repr F]
  obtain ⟨ι, hι, f, hf, hbf, ⟨d⟩⟩ :=
    IsFiniteSemisimpleCategory.exists_biproduct_simples ((e a).repr ⊗ (e b).repr)
  let _ := hι; let _ := hf; let _ := hbf
  rw [monodromyTrace_congr e₁ e₂ d F, monodromyTrace_biproduct hb₂ e₁ e₂ f F]
  have hterm (r : ι) :
      monodromyTrace e₁ e₂ (f r) F =
        monodromyTrace e₁ e₂ (e (e.symm (SimpleClasses.classOf (f r)))).repr F := by
    let k := e.symm (SimpleClasses.classOf (f r))
    have hk : f r ≅ (e k).repr := by
      simpa [k] using (SimpleClasses.classOfReprIso (f r)).symm
    exact monodromyTrace_congr e₁ e₂ hk F
  simp_rw [hterm]
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι))
    (t := (Finset.univ : Finset I))
    (g := fun r ↦ e.symm (SimpleClasses.classOf (f r))) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_congr rfl (fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]), Finset.sum_const]
  have hcard :
      (Finset.univ.filter (fun r ↦ e.symm (SimpleClasses.classOf (f r)) = c)).card =
        M.fusion a b c := by
    rw [← h.map_fusion a b c, simpleMultiplicities_apply_eq_card f d (e c),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext r; simp [Equiv.symm_apply_eq]
  rw [hcard, Nat.cast_smul_eq_nsmul]

theorem monodromyTrace_id [Preadditive M₁] [Linear ℂ M₁]
    (hb₁ : IsBilinearLeftAction ℂ B M₁)
    {e : I ≃ SimpleClasses B} (h : IsModularRealization M B e)
    (e₁ : alphaPlus B M₁ ≅ σ.functor ⋙ alphaMinus B M₁) (k : I) :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₁
    let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₁
    monodromyTrace e₁ e₁ (e k).repr (LeftLinearFunctor.id B M₁) =
      (M.qdim k : ℂ) • 𝟙 (LeftLinearFunctor.id B M₁) := by
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₁
  let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₁
  ext m
  let _ := (hb₁.2 m).1
  let _ := (hb₁.2 m).2
  rw [monodromyTrace, monodromy_id, modPartialTrace_app, LeftLinearFunctor.smul_hom_app hb₁,
    LeftLinearFunctor.id_hom, NatTrans.id_app]
  change (λₗ[B] m).inv ≫ pivCoev (e k).repr ⊵ₗ m ≫
      (αₗ (e k).reprᘁ (e k).repr m).hom ≫
      (e k).reprᘁ ⊴ₗ 𝟙 ((e k).repr ⊙ₗ m) ≫
      (αₗ (e k).reprᘁ (e k).repr m).inv ≫
      ε_ (e k).repr (e k).reprᘁ ⊵ₗ m ≫ (λₗ[B] m).hom = (M.qdim k : ℂ) • 𝟙 m
  simp only [actionHomRight_id, id_comp, Iso.hom_inv_id_assoc,
    ← comp_actionHomLeft_assoc, pivCoev_comp_eval, h.leftDim_eq k]
  have hsmul : ((M.qdim k : ℂ) • 𝟙 (𝟙_ B)) ⊵ₗ m = (M.qdim k : ℂ) • 𝟙 (𝟙_ B ⊙ₗ m) := by
    change (actionRight B m).map ((M.qdim k : ℂ) • 𝟙 (𝟙_ B)) = _
    rw [Functor.map_smul, Functor.map_id]; rfl
  rw [hsmul, Linear.smul_comp, Linear.comp_smul, id_comp, Iso.inv_hom_id]

theorem monodromyTrace_alphaPlusObj [Preadditive M₁] [Linear ℂ M₁]
    (hb₁ : IsBilinearLeftAction ℂ B M₁)
    {e : I ≃ SimpleClasses B} (h : IsModularRealization M B e)
    (e₁ : alphaPlus B M₁ ≅ σ.functor ⋙ alphaMinus B M₁) (k j : I) :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₁
    let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₁
    monodromyTrace e₁ e₁ (e k).repr (alphaPlusObj B M₁ (e j).repr) =
      (M.sMatrix k j / (M.qdim j : ℂ)) • 𝟙 (alphaPlusObj B M₁ (e j).repr) := by
  dsimp only
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₁
  let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₁
  rw [monodromyTrace, monodromy_alphaPlusObj e₁ (e k).repr (e j).repr]
  change modPartialTrace (M₁ := M₁) (M₂ := M₁) (e k).repr
      (μ (alphaPlus B M₁) (e k).repr (e j).repr ≫
        (alphaPlus B M₁).map ((β_ (e k).repr (e j).repr).hom ≫
          (β_ (e j).repr (e k).repr).hom) ≫
        δ (alphaPlus B M₁) (e k).repr (e j).repr) = _
  rw [modPartialTrace_alphaPlus, leftPartialTrace_doubleBraiding h k j]
  ext m
  let _ := (hb₁.2 m).1
  let _ := (hb₁.2 m).2
  rw [LeftLinearFunctor.smul_hom_app hb₁, LeftLinearFunctor.id_hom, NatTrans.id_app]
  change (actionRight B m).map ((M.sMatrix k j / (M.qdim j : ℂ)) • 𝟙 (e j).repr) = _
  rw [Functor.map_smul, Functor.map_id]
  rfl

/-- **Hopf-link action lemma**: left partial trace over `S_j` of `Φ_{S_k}(F.comp (α⁺(S_j)))`
equals `(S_{j, k} / d_k) • Φ_{S_k}(F)`. -/
theorem modPartialTrace_monodromyTrace_comp_alphaPlusObj [Preadditive M₂] [Linear ℂ M₂]
    (hb₂ : IsBilinearLeftAction ℂ B M₂)
    {e : I ≃ SimpleClasses B} (h : IsModularRealization M B e)
    (e₁ : alphaPlus B M₁ ≅ σ.functor ⋙ alphaMinus B M₁)
    (e₂ : alphaPlus B M₂ ≅ σ.functor ⋙ alphaMinus B M₂)
    (j k : I) (F : LeftLinearFunctor B M₁ M₂) :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
    let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
    modPartialTrace (e j).repr
      (monodromyTrace e₁ e₂ (e k).repr (F.comp (alphaPlusObj B M₂ (e j).repr))) =
      (M.sMatrix j k / (M.qdim k : ℂ)) • monodromyTrace e₁ e₂ (e k).repr F := by
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
  let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
  have _ : ∀ U V : B, FiniteDimensional ℂ (U ⟶ V) := finiteDimensional_hom_of_rightRigid
  let X := (e j).repr
  let Z := (e k).repr
  let W : B := Xᘁ ⊗ (Zᘁ ⊗ X)
  let h₁ : 𝟙_ B ⟶ W ⊗ Z :=
    𝟙 _ ⊗≫ pivCoev X ⊗≫ Xᘁ ◁ pivCoev Z ▷ X ⊗≫ Xᘁ ◁ Zᘁ ◁ (β_ Z X).hom ⊗≫ 𝟙 _
  let h₂ : W ⊗ Z ⟶ 𝟙_ B :=
    𝟙 _ ⊗≫ Xᘁ ◁ Zᘁ ◁ (β_ X Z).hom ⊗≫ Xᘁ ◁ ε_ Z Zᘁ ▷ X ⊗≫ ε_ X Xᘁ ⊗≫ 𝟙 _
  let m₁ : Zᘁ ⟶ W := (λ_ Zᘁ).inv ≫ h₁ ▷ Zᘁ ≫ (α_ W Z Zᘁ).hom ≫ W ◁ pivEval Z ≫ (ρ_ W).hom
  let m₂ : W ⟶ Zᘁ := (ρ_ W).inv ≫ W ◁ η_ Z Zᘁ ≫ (α_ W Z Zᘁ).inv ≫ h₂ ▷ Zᘁ ≫ (λ_ Zᘁ).hom
  have hm₁ : pivCoev Z ≫ m₁ ▷ Z = h₁ := by
    dsimp only [m₁]
    calc
      pivCoev Z ≫ ((λ_ Zᘁ).inv ≫ h₁ ▷ Zᘁ ≫ (α_ W Z Zᘁ).hom ≫ W ◁ pivEval Z ≫ (ρ_ W).hom) ▷ Z
          = 𝟙 _ ⊗≫ (𝟙_ B ◁ pivCoev Z ≫ h₁ ▷ (Zᘁ ⊗ Z)) ⊗≫ W ◁ pivEval Z ▷ Z ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ h₁ ⊗≫ W ◁ (Z ◁ pivCoev Z ⊗≫ pivEval Z ▷ Z) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = h₁ := by rw [pivCoev_pivEval'']; monoidal
  have hm₂ : m₂ ▷ Z ≫ ε_ Z Zᘁ = h₂ := by
    dsimp only [m₂]
    calc
      ((ρ_ W).inv ≫ W ◁ η_ Z Zᘁ ≫ (α_ W Z Zᘁ).inv ≫ h₂ ▷ Zᘁ ≫ (λ_ Zᘁ).hom) ▷ Z ≫ ε_ Z Zᘁ
          = 𝟙 _ ⊗≫ W ◁ η_ Z Zᘁ ▷ Z ⊗≫ (h₂ ▷ (Zᘁ ⊗ Z) ≫ 𝟙_ B ◁ ε_ Z Zᘁ) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ W ◁ (η_ Z Zᘁ ▷ Z ⊗≫ Z ◁ ε_ Z Zᘁ) ⊗≫ h₂ ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = h₂ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  have _ : Simple Zᘁ := TauCeti.simple_rightDual Z
  let c : ℂ := endAlgEquivOfSimple ℂ Zᘁ (End.of (m₁ ≫ m₂))
  have hcm : m₁ ≫ m₂ = c • 𝟙 Zᘁ :=
    (endAlgEquivOfSimple_smul_id (k := ℂ) (End.of (m₁ ≫ m₂))).symm
  have hh₁₂_a : h₁ ≫ h₂ = (c * (M.qdim k : ℂ)) • 𝟙 (𝟙_ B) := by
    rw [← hm₁, ← hm₂, assoc, ← comp_whiskerRight_assoc, hcm, MonoidalLinear.smul_whiskerRight,
      id_whiskerRight, Linear.smul_comp, Linear.comp_smul, id_comp, pivCoev_comp_eval,
      h.leftDim_eq k, smul_smul]
  have hh₁₂_b : h₁ ≫ h₂ = M.sMatrix j k • 𝟙 (𝟙_ B) := by
    have heq : h₁ ≫ h₂ =
        TauCeti.leftTrace (leftPartialTrace Z ((β_ Z X).hom ≫ (β_ X Z).hom)) := by
      dsimp only [h₁, h₂]
      rw [TauCeti.leftTrace_def, leftPartialTrace_def]
      simp only [whiskerLeft_comp, assoc]
      monoidal
    rw [heq, ← TauCeti.trace_eq_leftTrace, trace_leftPartialTrace, ← hopfLink_def,
      hopfLink_symm, h.hopfLink_eq j k]
  have hc : c = M.sMatrix j k / (M.qdim k : ℂ) := by
    have hq : (M.qdim k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero k)
    exact (eq_div_iff hq).2 (eq_of_smul_id_eq_smul_id (hh₁₂_a.symm.trans hh₁₂_b))
  ext m
  let n := F.toFunctor.obj m
  let γ : Z ⊙ₗ n ⟶ Z ⊙ₗ n := (monodromy e₁ e₂ Z F).hom.app m
  let _ := (hb₂.2 (Z ⊙ₗ n)).1
  let _ := (hb₂.2 (Z ⊙ₗ n)).2
  rw [LeftLinearFunctor.smul_hom_app hb₂, modPartialTrace_app, monodromyTrace, modPartialTrace_app,
    monodromyTrace, modPartialTrace_app, monodromy_comp_alphaPlusObj e₁ e₂ Z X F m]
  change (λₗ[B] n).inv ≫ pivCoev X ⊵ₗ n ≫ (αₗ Xᘁ X n).hom ≫
      Xᘁ ⊴ₗ ((λₗ[B] (X ⊙ₗ n)).inv ≫ pivCoev Z ⊵ₗ (X ⊙ₗ n) ≫ (αₗ Zᘁ Z (X ⊙ₗ n)).hom ≫
        Zᘁ ⊴ₗ ((αₗ Z X n).inv ≫ (β_ Z X).hom ⊵ₗ n ≫ (αₗ X Z n).hom ≫ X ⊴ₗ γ ≫
          (αₗ X Z n).inv ≫ (β_ X Z).hom ⊵ₗ n ≫ (αₗ Z X n).hom) ≫
        (αₗ Zᘁ Z (X ⊙ₗ n)).inv ≫ ε_ Z Zᘁ ⊵ₗ (X ⊙ₗ n) ≫ (λₗ[B] (X ⊙ₗ n)).hom) ≫
      (αₗ Xᘁ X n).inv ≫ ε_ X Xᘁ ⊵ₗ n ≫ (λₗ[B] n).hom =
    (M.sMatrix j k / (M.qdim k : ℂ)) •
      ((λₗ[B] n).inv ≫ pivCoev Z ⊵ₗ n ≫ (αₗ Zᘁ Z n).hom ≫ Zᘁ ⊴ₗ γ ≫
        (αₗ Zᘁ Z n).inv ≫ ε_ Z Zᘁ ⊵ₗ n ≫ (λₗ[B] n).hom)
  have hLHS : (λₗ[B] n).inv ≫ pivCoev X ⊵ₗ n ≫ (αₗ Xᘁ X n).hom ≫
      Xᘁ ⊴ₗ ((λₗ[B] (X ⊙ₗ n)).inv ≫ pivCoev Z ⊵ₗ (X ⊙ₗ n) ≫ (αₗ Zᘁ Z (X ⊙ₗ n)).hom ≫
        Zᘁ ⊴ₗ ((αₗ Z X n).inv ≫ (β_ Z X).hom ⊵ₗ n ≫ (αₗ X Z n).hom ≫ X ⊴ₗ γ ≫
          (αₗ X Z n).inv ≫ (β_ X Z).hom ⊵ₗ n ≫ (αₗ Z X n).hom) ≫
        (αₗ Zᘁ Z (X ⊙ₗ n)).inv ≫ ε_ Z Zᘁ ⊵ₗ (X ⊙ₗ n) ≫ (λₗ[B] (X ⊙ₗ n)).hom) ≫
      (αₗ Xᘁ X n).inv ≫ ε_ X Xᘁ ⊵ₗ n ≫ (λₗ[B] n).hom =
      (λₗ[B] n).inv ≫ h₁ ⊵ₗ n ≫ (αₗ W Z n).hom ≫ W ⊴ₗ γ ≫
        (αₗ W Z n).inv ≫ h₂ ⊵ₗ n ≫ (λₗ[B] n).hom := by
    have h₁_act : h₁ ⊵ₗ n ≫ (αₗ W Z n).hom =
        pivCoev X ⊵ₗ n ≫ (αₗ Xᘁ X n).hom ≫
          Xᘁ ⊴ₗ ((λₗ[B] (X ⊙ₗ n)).inv ≫ pivCoev Z ⊵ₗ (X ⊙ₗ n) ≫ (αₗ Zᘁ Z (X ⊙ₗ n)).hom ≫
            Zᘁ ⊴ₗ ((αₗ Z X n).inv ≫ (β_ Z X).hom ⊵ₗ n ≫ (αₗ X Z n).hom)) ≫
          Xᘁ ⊴ₗ (αₗ Zᘁ X (Z ⊙ₗ n)).inv ≫ (αₗ Xᘁ (Zᘁ ⊗ X) (Z ⊙ₗ n)).inv := by
      have h₁_eq : h₁ = pivCoev X ≫ Xᘁ ◁ (λ_ X).inv ≫ Xᘁ ◁ (pivCoev Z ▷ X) ≫
          Xᘁ ◁ (α_ Zᘁ Z X).hom ≫ Xᘁ ◁ (Zᘁ ◁ (β_ Z X).hom) ≫
          Xᘁ ◁ (α_ Zᘁ X Z).inv ≫ (α_ Xᘁ (Zᘁ ⊗ X) Z).inv := by
        dsimp only [h₁, W]; monoidal
      rw [h₁_eq]; dsimp only [W]
      simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, whiskerRight_actionHomLeft,
        assoc, actionLeftUnitor_inv, actionAssoc_hom_eq, actionAssoc_inv_eq]
      simp only [actionHomRight_comp, assoc, Iso.inv_hom_id_assoc]
      simp only [← actionHomRight_comp_assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc,
        actionHomRight_id, id_comp, comp_id]
    have h₂_act : (αₗ W Z n).inv ≫ h₂ ⊵ₗ n =
        (αₗ Xᘁ (Zᘁ ⊗ X) (Z ⊙ₗ n)).hom ≫ Xᘁ ⊴ₗ (αₗ Zᘁ X (Z ⊙ₗ n)).hom ≫
          Xᘁ ⊴ₗ (Zᘁ ⊴ₗ ((αₗ X Z n).inv ≫ (β_ X Z).hom ⊵ₗ n ≫ (αₗ Z X n).hom) ≫
            (αₗ Zᘁ Z (X ⊙ₗ n)).inv ≫ ε_ Z Zᘁ ⊵ₗ (X ⊙ₗ n) ≫ (λₗ[B] (X ⊙ₗ n)).hom) ≫
          (αₗ Xᘁ X n).inv ≫ ε_ X Xᘁ ⊵ₗ n := by
      have h₂_eq : h₂ = (α_ Xᘁ (Zᘁ ⊗ X) Z).hom ≫ Xᘁ ◁ (α_ Zᘁ X Z).hom ≫
          Xᘁ ◁ (Zᘁ ◁ (β_ X Z).hom) ≫ Xᘁ ◁ (α_ Zᘁ Z X).inv ≫
          Xᘁ ◁ (ε_ Z Zᘁ ▷ X) ≫ Xᘁ ◁ (λ_ X).hom ≫ ε_ X Xᘁ := by
        dsimp only [h₂, W]; monoidal
      rw [h₂_eq]; dsimp only [W]
      simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, whiskerRight_actionHomLeft,
        leftUnitor_actionHom, assoc, actionAssoc_hom_eq, actionAssoc_inv_eq]
      simp only [actionHomRight_comp, assoc, Iso.inv_hom_id_assoc]
      simp only [← actionHomRight_comp_assoc, Iso.inv_hom_id_assoc]
    have hWγ : Xᘁ ⊴ₗ (αₗ Zᘁ X (Z ⊙ₗ n)).inv ≫ (αₗ Xᘁ (Zᘁ ⊗ X) (Z ⊙ₗ n)).inv ≫ W ⊴ₗ γ ≫
        (αₗ Xᘁ (Zᘁ ⊗ X) (Z ⊙ₗ n)).hom ≫ Xᘁ ⊴ₗ (αₗ Zᘁ X (Z ⊙ₗ n)).hom =
        Xᘁ ⊴ₗ (Zᘁ ⊴ₗ (X ⊴ₗ γ)) := by
      dsimp only [W]
      rw [tensor_actionHomRight_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc,
        ← actionHomRight_comp_assoc, ← actionHomRight_comp]
      simp only [assoc, tensor_actionHomRight_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, comp_id]
    rw [reassoc_of% h₁_act, reassoc_of% h₂_act, reassoc_of% hWγ]
    simp [actionHomRight_comp, assoc]
  rw [hLHS, ← hm₁, ← hm₂]
  simp only [comp_actionHomLeft, whiskerRight_actionHomLeft, assoc]
  rw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc, ← action_exchange_assoc,
    ← comp_actionHomLeft_assoc, hcm]
  have hsmul : (c • 𝟙 (Zᘁ : B)) ⊵ₗ (Z ⊙ₗ n) = c • 𝟙 ((Zᘁ : B) ⊙ₗ (Z ⊙ₗ n)) := by
    change (actionRight B (Z ⊙ₗ n)).map (c • 𝟙 (Zᘁ : B)) = _
    rw [Functor.map_smul, Functor.map_id]; rfl
  rw [hsmul, hc, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul,
    Linear.comp_smul, id_comp]

end ModularMonodromyEval

end Monodromy

/-! ### Verlinde Character Classification and Projectors -/

section VerlindeProjectors

variable {I : Type*} [Fintype I] [DecidableEq I] {M : ModularFusionRing I}

/-- Every nonzero fusion-ring character of a modular fusion ring is of the form
`a ↦ S_{a, x} / d_x` for a unique label `x : I`. -/
theorem exists_unique_verlindeIndex (χ : I → ℂ) (h1 : χ M.unit = 1)
    (hmul : ∀ a b : I, χ a * χ b = ∑ c : I, (M.fusion a b c : ℂ) * χ c) :
    ∃! x : I, ∀ a : I, χ a = M.sMatrix a x / (M.qdim x : ℂ) := by
  have hD : (M.globalDim : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr M.globalDim_ne_zero
  let w (x : I) : ℂ := ∑ k : I, star (M.sMatrix k x) * χ k
  have heig (a x : I) : χ a * w x = (M.sMatrix a x / (M.qdim x : ℂ)) * w x := by
    have hq : (M.qdim x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero x)
    have hfus (c : I) :
        ∑ k : I, (M.fusion a k c : ℂ) * star (M.sMatrix k x) =
          (M.sMatrix a x / (M.qdim x : ℂ)) * star (M.sMatrix c x) := by
      calc
        ∑ k : I, (M.fusion a k c : ℂ) * star (M.sMatrix k x)
            = (M.globalDim : ℂ)⁻¹ * ∑ k : I, ∑ y : I,
                (M.sMatrix a y * star (M.sMatrix c y) / (M.qdim y : ℂ)) *
                  (star (M.sMatrix k x) * M.sMatrix k y) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [M.verlinde a k c, ← ModularFusionRing.globalDim_def, mul_assoc,
                Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (M.globalDim : ℂ)⁻¹ * ∑ y : I,
              (M.sMatrix a y * star (M.sMatrix c y) / (M.qdim y : ℂ)) *
                ∑ k : I, star (M.sMatrix k x) * M.sMatrix k y := by
              congr 1; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
        _ = (M.globalDim : ℂ)⁻¹ *
              ((M.sMatrix a x * star (M.sMatrix c x) / (M.qdim x : ℂ)) * (M.globalDim : ℂ)) := by
              congr 1; rw [Finset.sum_eq_single x]
              · rw [M.sMatrix_col_orthog x x]; simp
              · intro y _ hyx; rw [M.sMatrix_col_orthog x y]; simp [Ne.symm hyx]
              · intro hx; exact (hx (Finset.mem_univ x)).elim
        _ = (M.sMatrix a x / (M.qdim x : ℂ)) * star (M.sMatrix c x) := by field_simp [hD]
    calc
      χ a * w x = ∑ k : I, star (M.sMatrix k x) * (χ a * χ k) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ k : I, ∑ c : I, ((M.fusion a k c : ℂ) * star (M.sMatrix k x)) * χ c := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hmul a k, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ c : I, (∑ k : I, (M.fusion a k c : ℂ) * star (M.sMatrix k x)) * χ c := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul ..).symm
      _ = (M.sMatrix a x / (M.qdim x : ℂ)) * w x := by
        simp_rw [hfus]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hex : ∃ x : I, w x ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum : ∑ x : I, M.sMatrix M.unit x * w x = (M.globalDim : ℂ) := by
      calc
        ∑ x : I, M.sMatrix M.unit x * w x
            = ∑ k : I, (∑ x : I, M.sMatrix M.unit x * star (M.sMatrix k x)) * χ k := by
              simp_rw [w, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (M.globalDim : ℂ) * χ M.unit := by
              rw [Finset.sum_eq_single M.unit]
              · rw [M.sMatrix_orthog]; simp [ModularFusionRing.globalDim_def]
              · intro k _ hk; rw [M.sMatrix_orthog]; simp [Ne.symm hk]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
        _ = (M.globalDim : ℂ) := by rw [h1, mul_one]
    have hzero : ∑ x : I, M.sMatrix M.unit x * w x = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by rw [hall x, mul_zero]
    exact hD (hsum.symm.trans hzero)
  obtain ⟨x, hwx⟩ := hex
  refine ⟨x, fun a ↦ mul_right_cancel₀ hwx (heig a x), fun y hy ↦ ?_⟩
  have hcol : ∑ a : I, star (M.sMatrix a y) * (M.sMatrix a x / (M.qdim x : ℂ)) =
      ∑ a : I, star (M.sMatrix a y) * (M.sMatrix a y / (M.qdim y : ℂ)) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← hy a, mul_right_cancel₀ hwx (heig a x)]
  have hL : ∑ a : I, star (M.sMatrix a y) * (M.sMatrix a x / (M.qdim x : ℂ)) =
      (if y = x then (M.globalDim : ℂ) else 0) / (M.qdim x : ℂ) := by
    calc
      _ = (∑ a : I, star (M.sMatrix a y) * M.sMatrix a x) / (M.qdim x : ℂ) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by rw [M.sMatrix_col_orthog y x]
  have hR : ∑ a : I, star (M.sMatrix a y) * (M.sMatrix a y / (M.qdim y : ℂ)) =
      (M.globalDim : ℂ) / (M.qdim y : ℂ) := by
    calc
      _ = (∑ a : I, star (M.sMatrix a y) * M.sMatrix a y) / (M.qdim y : ℂ) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by rw [M.sMatrix_col_orthog y y]; simp
  rw [hL, hR] at hcol
  by_contra hyx
  simp only [hyx, ↓reduceIte, zero_div] at hcol
  exact div_ne_zero hD (Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero y)) hcol.symm

variable {B : Type u₁} [Category.{v₁} B] [Abelian B] [Linear ℂ B]
  [IsFiniteSemisimpleCategory B] [MonoidalCategory B] [MonoidalPreadditive B]
  [MonoidalLinear ℂ B] [BraidedCategory B] [RigidCategory B] [PivotalCategory B]
  [SphericalCategory B] [BalancedCategory B] [RibbonCategory B]
  [Simple (𝟙_ B)] [FiniteDimensional ℂ (𝟙_ B ⟶ 𝟙_ B)]
  {σ : BraidedAutoequiv B}

section ProjectorsLinear

variable {M₁ : Type u₂} [Category.{v₂} M₁] [MonoidalLeftAction B M₁]
  {M₂ : Type u₃} [Category.{v₃} M₂] [Preadditive M₂] [Linear ℂ M₂] [MonoidalLeftAction B M₂]

/-- The Verlinde projector `P_z(F) : F ⟶ F` on a module functor `F : LeftLinearFunctor B M₁ M₂`. -/
def verlindeProj (hb₂ : IsBilinearLeftAction ℂ B M₂)
    {e : I ≃ SimpleClasses B} (_h : IsModularRealization M B e)
    (e₁ : alphaPlus B M₁ ≅ σ.functor ⋙ alphaMinus B M₁)
    (e₂ : alphaPlus B M₂ ≅ σ.functor ⋙ alphaMinus B M₂)
    (z : I) (F : LeftLinearFunctor B M₁ M₂) : F ⟶ F :=
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
  let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
  ((M.qdim z : ℂ) / (M.globalDim : ℂ)) •
    ∑ k : I, star (M.sMatrix k z) • monodromyTrace e₁ e₂ (e k).repr F

theorem verlindeProj_naturality (hb₂ : IsBilinearLeftAction ℂ B M₂)
    {e : I ≃ SimpleClasses B} (h : IsModularRealization M B e)
    (e₁ : alphaPlus B M₁ ≅ σ.functor ⋙ alphaMinus B M₁)
    (e₂ : alphaPlus B M₂ ≅ σ.functor ⋙ alphaMinus B M₂)
    (z : I) {F G : LeftLinearFunctor B M₁ M₂} (τ : F ⟶ G) :
    τ ≫ verlindeProj hb₂ h e₁ e₂ z G = verlindeProj hb₂ h e₁ e₂ z F ≫ τ := by
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
  let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
  simp only [verlindeProj, Linear.comp_smul, Linear.smul_comp, Preadditive.comp_sum,
    Preadditive.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [monodromyTrace_naturality]

/-- On a simple module functor `F` with Verlinde index `y`, `P_z(F)` is `𝟙 F` if `y = z` and `0`
otherwise. -/
theorem verlindeProj_of_simple (hb₂ : IsBilinearLeftAction ℂ B M₂)
    {e : I ≃ SimpleClasses B} (h : IsModularRealization M B e)
    (e₁ : alphaPlus B M₁ ≅ σ.functor ⋙ alphaMinus B M₁)
    (e₂ : alphaPlus B M₂ ≅ σ.functor ⋙ alphaMinus B M₂)
    {F : LeftLinearFunctor B M₁ M₂} {y : I}
    (hy : let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
      let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
      ∀ k : I, monodromyTrace e₁ e₂ (e k).repr F = (M.sMatrix k y / (M.qdim y : ℂ)) • 𝟙 F)
    (z : I) :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
    let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
    verlindeProj hb₂ h e₁ e₂ z F = (if y = z then (1 : ℂ) else 0) • 𝟙 F := by
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
  let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
  have hD : (M.globalDim : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr M.globalDim_ne_zero
  have hqy : (M.qdim y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero y)
  rw [verlindeProj]
  simp_rw [hy, smul_smul, ← Finset.sum_smul, smul_smul]
  congr 1
  have hsum : ∑ k : I, star (M.sMatrix k z) * (M.sMatrix k y / (M.qdim y : ℂ)) =
      (if z = y then (M.globalDim : ℂ) else 0) / (M.qdim y : ℂ) := by
    calc
      _ = (∑ k : I, star (M.sMatrix k z) * M.sMatrix k y) / (M.qdim y : ℂ) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by rw [M.sMatrix_col_orthog z y]
  rw [hsum]
  by_cases hzy : y = z
  · subst hzy; simp only [ite_true]; field_simp [hD, hqy]
  · simp [hzy, Ne.symm hzy]

/-- **Verlinde partial-trace formula**: for a simple functor `F` of Verlinde index `y`, the partial
trace over `S_j` of `P_z(F.comp (α⁺(S_j)))` is `(d_z / d_y) * N_{j, y}^z • 𝟙 F`. -/
theorem modPartialTrace_verlindeProj_comp_alphaPlusObj (hb₂ : IsBilinearLeftAction ℂ B M₂)
    {e : I ≃ SimpleClasses B} (h : IsModularRealization M B e)
    (e₁ : alphaPlus B M₁ ≅ σ.functor ⋙ alphaMinus B M₁)
    (e₂ : alphaPlus B M₂ ≅ σ.functor ⋙ alphaMinus B M₂)
    {F : LeftLinearFunctor B M₁ M₂} {y : I}
    (hy : let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
      let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
      ∀ k : I, monodromyTrace e₁ e₂ (e k).repr F = (M.sMatrix k y / (M.qdim y : ℂ)) • 𝟙 F)
    (j z : I) :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
    let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
    modPartialTrace (e j).repr
      (verlindeProj hb₂ h e₁ e₂ z (F.comp (alphaPlusObj B M₂ (e j).repr))) =
      (((M.qdim z : ℂ) / (M.qdim y : ℂ)) * (M.fusion j y z : ℂ)) • 𝟙 F := by
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
  let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
  rw [verlindeProj, modPartialTrace_smul hb₂, modPartialTrace_sum hb₂]
  have hterm (k : I) :
      modPartialTrace (e j).repr
        (star (M.sMatrix k z) •
          monodromyTrace e₁ e₂ (e k).repr (F.comp (alphaPlusObj B M₂ (e j).repr))) =
      (star (M.sMatrix k z) * (M.sMatrix j k / (M.qdim k : ℂ)) *
        (M.sMatrix k y / (M.qdim y : ℂ))) • 𝟙 F := by
    rw [modPartialTrace_smul hb₂,
      modPartialTrace_monodromyTrace_comp_alphaPlusObj hb₂ h e₁ e₂ j k F, hy k,
      smul_smul, smul_smul, mul_assoc]
  simp_rw [hterm, ← Finset.sum_smul, smul_smul]
  congr 1
  rw [M.verlinde j y z, ← ModularFusionRing.globalDim_def]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [M.sMatrix_symm k y, M.sMatrix_symm k z]
  ring

end ProjectorsLinear

section ProjectorsSemisimple

variable {M₁ : Type u₂} [Category.{v₂} M₁] [Abelian M₁] [Linear ℂ M₁]
  [IsFiniteSemisimpleCategory M₁] [Finite (SimpleClasses M₁)]
  [∀ X Y : M₁, FiniteDimensional ℂ (X ⟶ Y)] [MonoidalLeftAction B M₁]
  {M₂ : Type u₃} [Category.{v₃} M₂] [Abelian M₂] [Linear ℂ M₂]
  [IsFiniteSemisimpleCategory M₂] [Finite (SimpleClasses M₂)]
  [∀ X Y : M₂, FiniteDimensional ℂ (X ⟶ Y)] [MonoidalLeftAction B M₂]

omit [∀ (X Y : M₁), FiniteDimensional ℂ (X ⟶ Y)]
  [IsFiniteSemisimpleCategory M₂] [Finite (SimpleClasses M₂)] in
/-- Every simple module functor `F` has a unique Verlinde index `y : I` such that
`Φ_{S_k}(F) = (S_{k, y} / d_y) • 𝟙 F` for all `k : I`. -/
theorem exists_unique_verlindeIndex_of_simple
    (hb₁ : IsBilinearLeftAction ℂ B M₁) (hb₂ : IsBilinearLeftAction ℂ B M₂)
    {e : I ≃ SimpleClasses B} (h : IsModularRealization M B e)
    (e₁ : alphaPlus B M₁ ≅ σ.functor ⋙ alphaMinus B M₁)
    (e₂ : alphaPlus B M₂ ≅ σ.functor ⋙ alphaMinus B M₂)
    [NatTrans.IsMonoidal e₁.hom] [NatTrans.IsMonoidal e₂.hom]
    (F : LeftLinearFunctor B M₁ M₂)
    (hF : let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂; Simple F) :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
    let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
    ∃! y : I, ∀ k : I,
      monodromyTrace e₁ e₂ (e k).repr F = (M.sMatrix k y / (M.qdim y : ℂ)) • 𝟙 F := by
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
  let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
  let _ := LeftLinearFunctor.abelianOfBilinear (M₁ := M₁) hb₂
  have _ : Finite (SimpleClasses B) := Finite.of_equiv I e
  have _ : ∀ U V : B, FiniteDimensional ℂ (U ⟶ V) := finiteDimensional_hom_of_rightRigid
  have _ : ∀ U V : LeftLinearFunctor B M₁ M₂, FiniteDimensional ℂ (U ⟶ V) := fun U V ↦
    LeftLinearFunctor.finiteDimensional_hom hb₁ hb₂ U V
  let _ : Simple F := hF
  let χ (k : I) : ℂ := endAlgEquivOfSimple ℂ F (End.of (monodromyTrace e₁ e₂ (e k).repr F))
  have hχ (k : I) : monodromyTrace e₁ e₂ (e k).repr F = χ k • 𝟙 F :=
    (endAlgEquivOfSimple_smul_id (k := ℂ) (End.of (monodromyTrace e₁ e₂ (e k).repr F))).symm
  have hunit : χ M.unit = 1 := by
    have hu : (e M.unit).repr ≅ 𝟙_ B := by
      rw [h.map_unit]; exact SimpleClasses.classOfReprIso (𝟙_ B)
    have h1 := monodromyTrace_congr e₁ e₂ hu F
    rw [monodromyTrace_tensorUnit e₁ e₂ F, hχ M.unit] at h1
    exact eq_of_smul_id_eq_smul_id (by simpa using h1)
  have hmul (a b : I) : χ a * χ b = ∑ c : I, (M.fusion a b c : ℂ) * χ c := by
    have hf := monodromyTrace_fusion hb₂ h e₁ e₂ a b F
    simp_rw [hχ, Linear.smul_comp, Linear.comp_smul, id_comp, smul_smul, ← Finset.sum_smul] at hf
    exact eq_of_smul_id_eq_smul_id hf
  obtain ⟨y, hy, huniq⟩ := exists_unique_verlindeIndex χ hunit hmul
  refine ⟨y, fun k ↦ by rw [hχ k, hy k], fun y' hy' ↦ huniq y' fun k ↦ ?_⟩
  exact eq_of_smul_id_eq_smul_id ((hχ k).symm.trans (hy' k))

omit [Finite (SimpleClasses M₂)] in
/-- Every Verlinde projector `P_z(F)` is an idempotent in `LeftLinearFunctor B M₁ M₂`. -/
theorem verlindeProj_idem (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂)
    {e : I ≃ SimpleClasses B} (h : IsModularRealization M B e)
    (e₁ : alphaPlus B M₁ ≅ σ.functor ⋙ alphaMinus B M₁)
    (e₂ : alphaPlus B M₂ ≅ σ.functor ⋙ alphaMinus B M₂)
    [NatTrans.IsMonoidal e₁.hom] [NatTrans.IsMonoidal e₂.hom]
    (z : I) (F : LeftLinearFunctor B M₁ M₂) :
    verlindeProj hb₂ h e₁ e₂ z F ≫ verlindeProj hb₂ h e₁ e₂ z F =
      verlindeProj hb₂ h e₁ e₂ z F := by
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
  let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
  let _ := LeftLinearFunctor.abelianOfBilinear (M₁ := M₁) hb₂
  have _ : Finite (SimpleClasses B) := Finite.of_equiv I e
  have _ : ∀ U V : B, FiniteDimensional ℂ (U ⟶ V) := finiteDimensional_hom_of_rightRigid
  let _ := LeftLinearFunctor.isFiniteSemisimpleCategory (B := B) (M₁ := M₁) (M₂ := M₂) hb₁ hb₂
  obtain ⟨ι, hι, f, hf, hbf, ⟨d⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples F
  let _ := hι; let _ := hf; let _ := hbf
  rw [← cancel_mono d.hom, ← cancel_epi d.inv]
  refine biproduct.hom_ext' _ _ fun a ↦ biproduct.hom_ext _ _ fun b ↦ ?_
  have hnat1 : d.inv ≫ verlindeProj hb₂ h e₁ e₂ z F =
      verlindeProj hb₂ h e₁ e₂ z (⨁ f) ≫ d.inv := verlindeProj_naturality hb₂ h e₁ e₂ z d.inv
  have hnat2 : biproduct.ι f a ≫ verlindeProj hb₂ h e₁ e₂ z (⨁ f) =
      verlindeProj hb₂ h e₁ e₂ z (f a) ≫ biproduct.ι f a :=
    verlindeProj_naturality hb₂ h e₁ e₂ z (biproduct.ι f a)
  obtain ⟨y, hy, -⟩ := exists_unique_verlindeIndex_of_simple hb₁ hb₂ h e₁ e₂ (f a) (hf a)
  have hpa := verlindeProj_of_simple hb₂ h e₁ e₂ hy z
  have hconj : d.inv ≫ verlindeProj hb₂ h e₁ e₂ z F ≫ d.hom =
      verlindeProj hb₂ h e₁ e₂ z (⨁ f) := by
    rw [reassoc_of% hnat1, d.inv_hom_id, comp_id]
  have hconj2 : d.inv ≫ verlindeProj hb₂ h e₁ e₂ z F ≫
      verlindeProj hb₂ h e₁ e₂ z F ≫ d.hom =
      verlindeProj hb₂ h e₁ e₂ z (⨁ f) ≫ verlindeProj hb₂ h e₁ e₂ z (⨁ f) := by
    simp only [← hconj, assoc, d.hom_inv_id_assoc]
  simp only [assoc]
  rw [reassoc_of% hconj2, reassoc_of% hconj, reassoc_of% hnat2, reassoc_of% hnat2, hpa]
  split_ifs <;> simp

end ProjectorsSemisimple

end VerlindeProjectors

end CategoryTheory
