module

public import PaperLib.CategoryTheory.ModularTensorExtension.AlphaInduction
public import PaperLib.CategoryTheory.ModularTensorExtension.PivotalMates
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Creates
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
public import TauCeti.CategoryTheory.Monoidal.Braided.Balanced.Basic
public import TauCeti.CategoryTheory.Monoidal.Center.Induction.Adjunction
public import TauCeti.CategoryTheory.Monoidal.Limits
public import TauCeti.CategoryTheory.Monoidal.Preadditive
public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.CategoryTheory.Semisimple.Split

/-!
# The Twisted Drinfeld Center of a Braided Autoequivalence

Given a braided strong monoidal autoequivalence `σ : BraidedAutoequiv B` on a rigid braided
abelian `ℂ`-linear category `B`, the twisted Drinfeld center `TwistedCenter B σ` consists of
pairs `(X, c)` where `c.β U : X ⊗ σ(U) ≅ U ⊗ X` is a natural monoidal family of isomorphisms.

We establish:
- `TwistedHalfBraiding.ofHom`: automatic invertibility in a left rigid category;
- `Category`, `Preadditive`, `Linear ℂ`, `Abelian`, and `FiniteDimensional` Hom-spaces on
  `TwistedCenter B σ` via creation of finite limits and colimits by `TwistedCenter.forget`;
- a bilinear left `B`-module category structure `MonoidalLeftAction B (TwistedCenter B σ)`;
- twisted induction `twistedInduction : B ⥤ TwistedCenter B σ` with a Maschke split monomorphism
  yielding `IsFiniteSemisimpleCategory (TwistedCenter B σ)`,
  `Finite (SimpleClasses (TwistedCenter B σ))`, and a nonzero object;
- a monoidal natural isomorphism
  `alphaPlus B (TwistedCenter B σ) ≅ σ.functor ⋙ alphaMinus B (TwistedCenter B σ)`
  showing `RepresentsBraidedAutoequiv B (TwistedCenter B σ) σ`.
-/

public section

noncomputable section

namespace CategoryTheory

open PaperLib.CategoryTheory
open Category Limits MonoidalCategory BraidedCategory MonoidalLeftAction
open Functor.LaxMonoidal Functor.OplaxMonoidal Module TauCeti HasRightDual

universe v₁ u₁

/-! ### Twisted Half-Braidings and Automatic Invertibility -/

section TwistedHalfBraidingDef

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]

/-- A `σ`-twisted half-braiding on `X : B` is a natural, monoidal family of isomorphisms
`β U : X ⊗ σ.functor.obj U ≅ U ⊗ X`. -/
structure TwistedHalfBraiding (σ : BraidedAutoequiv B) (X : B) where
  /-- Component isomorphism `X ⊗ σ(U) ≅ U ⊗ X`. -/
  β : ∀ U : B, X ⊗ σ.functor.obj U ≅ U ⊗ X
  /-- Monoidal compatibility with `δ σ.functor`. -/
  monoidal : ∀ U U' : B,
    (β (U ⊗ U')).hom =
      X ◁ δ σ.functor U U' ≫ (α_ X (σ.functor.obj U) (σ.functor.obj U')).inv ≫
        (β U).hom ▷ σ.functor.obj U' ≫ (α_ U X (σ.functor.obj U')).hom ≫
        U ◁ (β U').hom ≫ (α_ U U' X).inv
  /-- Naturality in `U`. -/
  naturality : ∀ {U U' : B} (f : U ⟶ U'),
    X ◁ σ.functor.map f ≫ (β U').hom = (β U).hom ≫ f ▷ X

namespace TwistedHalfBraiding

attribute [reassoc] monoidal naturality

variable {σ : BraidedAutoequiv B} {X : B}

@[ext]
theorem ext {c₁ c₂ : TwistedHalfBraiding σ X} (h : ∀ U : B, (c₁.β U).hom = (c₂.β U).hom) :
    c₁ = c₂ := by
  cases c₁; cases c₂; congr; funext U; exact Iso.ext (h U)

@[reassoc]
theorem naturality_inv (c : TwistedHalfBraiding σ X) {U U' : B} (f : U ⟶ U') :
    f ▷ X ≫ (c.β U').inv = (c.β U).inv ≫ X ◁ σ.functor.map f := by
  rw [Iso.comp_inv_eq, assoc, Iso.eq_inv_comp, c.naturality]

@[reassoc]
theorem monoidal_inv (c : TwistedHalfBraiding σ X) (U U' : B) :
    (c.β (U ⊗ U')).inv =
      (α_ U U' X).hom ≫ U ◁ (c.β U').inv ≫ (α_ U X (σ.functor.obj U')).inv ≫
        (c.β U).inv ▷ σ.functor.obj U' ≫ (α_ X (σ.functor.obj U) (σ.functor.obj U')).hom ≫
        X ◁ μ σ.functor U U' := by
  rw [← cancel_epi (c.β (U ⊗ U')).hom, Iso.hom_inv_id, c.monoidal]
  simp only [assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, ← whiskerLeft_comp_assoc,
    ← comp_whiskerRight_assoc, Iso.hom_inv_id, whiskerLeft_id, id_whiskerRight, id_comp,
    ← whiskerLeft_comp, Functor.Monoidal.δ_μ]

@[reassoc]
theorem β_tensorUnit_hom (c : TwistedHalfBraiding σ X) :
    (c.β (𝟙_ B)).hom = X ◁ η σ.functor ≫ (ρ_ X).hom ≫ (λ_ X).inv := by
  have h1 := c.monoidal (𝟙_ B) (𝟙_ B)
  have h2 := congrArg
    (fun u ↦ X ◁ (ε σ.functor ▷ σ.functor.obj (𝟙_ B) ≫ μ σ.functor (𝟙_ B) (𝟙_ B)) ≫ u ≫
      (α_ (𝟙_ B) (𝟙_ B) X).hom) h1
  have hL_eq : ε σ.functor ▷ σ.functor.obj (𝟙_ B) ≫ μ σ.functor (𝟙_ B) (𝟙_ B) =
      (λ_ (σ.functor.obj (𝟙_ B))).hom ≫ σ.functor.map (λ_ (𝟙_ B)).inv := by
    rw [← cancel_mono (σ.functor.map (λ_ (𝟙_ B)).hom), assoc, assoc, ← σ.functor.map_comp,
      Iso.inv_hom_id, σ.functor.map_id, comp_id]
    exact (Functor.LaxMonoidal.left_unitality σ.functor (𝟙_ B)).symm
  have hL : X ◁ (ε σ.functor ▷ σ.functor.obj (𝟙_ B) ≫ μ σ.functor (𝟙_ B) (𝟙_ B)) ≫
      (c.β (𝟙_ B ⊗ 𝟙_ B)).hom ≫ (α_ (𝟙_ B) (𝟙_ B) X).hom =
      (α_ X (𝟙_ B) (σ.functor.obj (𝟙_ B))).inv ≫
        ((ρ_ X).hom ≫ (λ_ X).inv) ▷ σ.functor.obj (𝟙_ B) ≫
        (α_ (𝟙_ B) X (σ.functor.obj (𝟙_ B))).hom ≫ 𝟙_ B ◁ (c.β (𝟙_ B)).hom := by
    rw [hL_eq, whiskerLeft_comp, assoc, c.naturality_assoc]
    calc
      _ = X ◁ (λ_ (σ.functor.obj (𝟙_ B))).hom ≫ (c.β (𝟙_ B)).hom ≫
            (λ_ (𝟙_ B ⊗ X)).inv := by monoidal
      _ = X ◁ (λ_ (σ.functor.obj (𝟙_ B))).hom ≫ (λ_ (X ⊗ σ.functor.obj (𝟙_ B))).inv ≫
            𝟙_ B ◁ (c.β (𝟙_ B)).hom := by
        rw [leftUnitor_inv_naturality]
      _ = _ := by monoidal
  have hR : X ◁ (ε σ.functor ▷ σ.functor.obj (𝟙_ B) ≫ μ σ.functor (𝟙_ B) (𝟙_ B)) ≫
      (X ◁ δ σ.functor (𝟙_ B) (𝟙_ B) ≫
        (α_ X (σ.functor.obj (𝟙_ B)) (σ.functor.obj (𝟙_ B))).inv ≫
        (c.β (𝟙_ B)).hom ▷ σ.functor.obj (𝟙_ B) ≫
        (α_ (𝟙_ B) X (σ.functor.obj (𝟙_ B))).hom ≫ 𝟙_ B ◁ (c.β (𝟙_ B)).hom ≫
        (α_ (𝟙_ B) (𝟙_ B) X).inv) ≫ (α_ (𝟙_ B) (𝟙_ B) X).hom =
      (α_ X (𝟙_ B) (σ.functor.obj (𝟙_ B))).inv ≫
        (X ◁ ε σ.functor ≫ (c.β (𝟙_ B)).hom) ▷ σ.functor.obj (𝟙_ B) ≫
        (α_ (𝟙_ B) X (σ.functor.obj (𝟙_ B))).hom ≫ 𝟙_ B ◁ (c.β (𝟙_ B)).hom := by
    simp only [assoc, Iso.inv_hom_id, comp_id, ← whiskerLeft_comp_assoc, Functor.Monoidal.μ_δ,
      comp_id]
    monoidal
  rw [hL, hR] at h2
  have h3 : ((ρ_ X).hom ≫ (λ_ X).inv) ▷ σ.functor.obj (𝟙_ B) =
      (X ◁ ε σ.functor ≫ (c.β (𝟙_ B)).hom) ▷ σ.functor.obj (𝟙_ B) := by
    have h2' := (cancel_epi (α_ X (𝟙_ B) (σ.functor.obj (𝟙_ B))).inv).1 h2
    rw [← assoc, ← assoc] at h2'
    have h2'' := (cancel_mono (𝟙_ B ◁ (c.β (𝟙_ B)).hom)).1 h2'
    exact (cancel_mono (α_ (𝟙_ B) X (σ.functor.obj (𝟙_ B))).hom).1 h2''
  have h4 : (ρ_ X).hom ≫ (λ_ X).inv = X ◁ ε σ.functor ≫ (c.β (𝟙_ B)).hom := by
    have h3' := congrArg
      (fun u ↦ (ρ_ (X ⊗ 𝟙_ B)).inv ≫ (X ⊗ 𝟙_ B) ◁ ε σ.functor ≫ u ≫
        (𝟙_ B ⊗ X) ◁ η σ.functor ≫ (ρ_ (𝟙_ B ⊗ X)).hom) h3
    simp only [← whisker_exchange_assoc, ← whiskerLeft_comp_assoc,
      Functor.Monoidal.ε_η, whiskerLeft_id, id_comp, rightUnitor_naturality,
      Iso.inv_hom_id_assoc] at h3'
    exact h3'
  rw [← cancel_epi (X ◁ ε σ.functor), ← h4, ← whiskerLeft_comp_assoc, Functor.Monoidal.ε_η,
    whiskerLeft_id, id_comp]

@[reassoc]
theorem β_tensorUnit_inv (c : TwistedHalfBraiding σ X) :
    (c.β (𝟙_ B)).inv = (λ_ X).hom ≫ (ρ_ X).inv ≫ X ◁ ε σ.functor := by
  rw [← cancel_epi (c.β (𝟙_ B)).hom, Iso.hom_inv_id, c.β_tensorUnit_hom]
  simp only [assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, ← whiskerLeft_comp,
    Functor.Monoidal.η_ε, whiskerLeft_id]

section OfHom

variable (γ : ∀ U : B, X ⊗ σ.functor.obj U ⟶ U ⊗ X)

/-- Candidate inverse of `γ U : X ⊗ σ(U) ⟶ U ⊗ X` for an exact pairing `ExactPairing Y U`. -/
def invOfHom (Y U : B) [ExactPairing Y U] : U ⊗ X ⟶ X ⊗ σ.functor.obj U :=
  𝟙 _ ⊗≫ U ◁ X ◁ (ε σ.functor ≫ σ.functor.map (η_ Y U) ≫ δ σ.functor Y U) ⊗≫
    U ◁ γ Y ▷ σ.functor.obj U ⊗≫ ε_ Y U ▷ X ▷ σ.functor.obj U ⊗≫ 𝟙 _

private theorem map_coevaluation_evaluation'' (Y U : B) [ExactPairing Y U] :
    σ.functor.obj U ◁ (ε σ.functor ≫ σ.functor.map (η_ Y U) ≫ δ σ.functor Y U) ⊗≫
      (μ σ.functor U Y ≫ σ.functor.map (ε_ Y U) ≫ η σ.functor) ▷ σ.functor.obj U = ⊗𝟙.hom := by
  have h1 : (ρ_ (σ.functor.obj U)).inv ≫ σ.functor.obj U ◁ ε σ.functor ≫
      μ σ.functor U (𝟙_ B) = σ.functor.map (ρ_ U).inv := by
    rw [← cancel_mono (σ.functor.map (ρ_ U).hom), assoc, assoc, ← σ.functor.map_comp,
      Iso.inv_hom_id, σ.functor.map_id]
    have hr := (Functor.LaxMonoidal.right_unitality σ.functor U).symm
    rw [hr, Iso.inv_hom_id]
  have h2 : μ σ.functor U (𝟙_ B) ≫ σ.functor.map (U ◁ η_ Y U) =
      σ.functor.obj U ◁ σ.functor.map (η_ Y U) ≫ μ σ.functor U (Y ⊗ U) :=
    (Functor.LaxMonoidal.μ_natural_right σ.functor U (η_ Y U)).symm
  have h3 : μ σ.functor U (Y ⊗ U) ≫ σ.functor.map (α_ U Y U).inv =
      σ.functor.obj U ◁ δ σ.functor Y U ≫
        (α_ (σ.functor.obj U) (σ.functor.obj Y) (σ.functor.obj U)).inv ≫
        μ σ.functor U Y ▷ σ.functor.obj U ≫ μ σ.functor (U ⊗ Y) U := by
    rw [← cancel_mono (σ.functor.map (α_ U Y U).hom), assoc, ← σ.functor.map_comp,
      Iso.inv_hom_id, σ.functor.map_id, comp_id]
    have ha := Functor.LaxMonoidal.associativity σ.functor U Y U
    rw [assoc, assoc, assoc, ha, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
      Functor.Monoidal.δ_μ, whiskerLeft_id, id_comp]
  have h4 : μ σ.functor (U ⊗ Y) U ≫ σ.functor.map (ε_ Y U ▷ U) =
      σ.functor.map (ε_ Y U) ▷ σ.functor.obj U ≫ μ σ.functor (𝟙_ B) U :=
    (Functor.LaxMonoidal.μ_natural_left σ.functor (ε_ Y U) U).symm
  have h5 : μ σ.functor (𝟙_ B) U ≫ σ.functor.map (λ_ U).hom =
      η σ.functor ▷ σ.functor.obj U ≫ (λ_ (σ.functor.obj U)).hom := by
    rw [← cancel_epi (ε σ.functor ▷ σ.functor.obj U), ← comp_whiskerRight_assoc,
      Functor.Monoidal.ε_η, id_whiskerRight, id_comp]
    exact (Functor.LaxMonoidal.left_unitality σ.functor U).symm
  have hzz : (ρ_ U).inv ≫ U ◁ η_ Y U ≫ (α_ U Y U).inv ≫ ε_ Y U ▷ U ≫ (λ_ U).hom = 𝟙 U := by
    have hz := ExactPairing.coevaluation_evaluation'' (X := Y) (Y := U)
    have hz' := congrArg (fun u ↦ (ρ_ U).inv ≫ u ≫ (λ_ U).hom) hz
    have hL : (ρ_ U).inv ≫ (U ◁ η_ Y U ⊗≫ ε_ Y U ▷ U) ≫ (λ_ U).hom =
        (ρ_ U).inv ≫ U ◁ η_ Y U ≫ (α_ U Y U).inv ≫ ε_ Y U ▷ U ≫ (λ_ U).hom := by monoidal
    have hR : (ρ_ U).inv ≫ (⊗𝟙 : U ⊗ 𝟙_ B ≅ 𝟙_ B ⊗ U).hom ≫ (λ_ U).hom = 𝟙 U := by monoidal
    rw [hL, hR] at hz'; exact hz'
  have hmap := congrArg σ.functor.map hzz
  simp only [Functor.map_comp, σ.functor.map_id] at hmap
  rw [← h1, assoc, assoc, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4, h5] at hmap
  have hmap' := congrArg (fun u ↦ (ρ_ (σ.functor.obj U)).hom ≫ u ≫ (λ_ (σ.functor.obj U)).inv)
    hmap
  simp only [assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, comp_id, id_comp] at hmap'
  calc
    _ = (ρ_ (σ.functor.obj U)).hom ≫ (ρ_ (σ.functor.obj U)).inv ≫
          σ.functor.obj U ◁ ε σ.functor ≫ σ.functor.obj U ◁ σ.functor.map (η_ Y U) ≫
          σ.functor.obj U ◁ δ σ.functor Y U ≫
          (α_ (σ.functor.obj U) (σ.functor.obj Y) (σ.functor.obj U)).inv ≫
          μ σ.functor U Y ▷ σ.functor.obj U ≫ σ.functor.map (ε_ Y U) ▷ σ.functor.obj U ≫
          η σ.functor ▷ σ.functor.obj U ≫ (λ_ (σ.functor.obj U)).hom ≫
          (λ_ (σ.functor.obj U)).inv := by monoidal
    _ = (ρ_ (σ.functor.obj U)).hom ≫ (λ_ (σ.functor.obj U)).inv := by
      simpa only [assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, comp_id] using hmap'
    _ = _ := by monoidal

variable {γ} (unit : γ (𝟙_ B) = X ◁ η σ.functor ≫ (ρ_ X).hom ≫ (λ_ X).inv)
  (monoidal : ∀ U U' : B,
    γ (U ⊗ U') =
      X ◁ δ σ.functor U U' ≫ (α_ X (σ.functor.obj U) (σ.functor.obj U')).inv ≫
        γ U ▷ σ.functor.obj U' ≫ (α_ U X (σ.functor.obj U')).hom ≫
        U ◁ γ U' ≫ (α_ U U' X).inv)
  (naturality : ∀ {U U' : B} (f : U ⟶ U'),
    X ◁ σ.functor.map f ≫ γ U' = γ U ≫ f ▷ X)
include unit monoidal naturality

theorem hom_comp_invOfHom (Y U : B) [ExactPairing Y U] :
    γ U ≫ invOfHom γ Y U = 𝟙 (X ⊗ σ.functor.obj U) := by
  have h := naturality (ε_ Y U)
  rw [monoidal, unit] at h
  have h' : (α_ X (σ.functor.obj U) (σ.functor.obj Y)).inv ≫ γ U ▷ σ.functor.obj Y ≫
      (α_ U X (σ.functor.obj Y)).hom ≫ U ◁ γ Y ≫ (α_ U Y X).inv ≫ ε_ Y U ▷ X =
      X ◁ (μ σ.functor U Y ≫ σ.functor.map (ε_ Y U) ≫ η σ.functor) ≫ (ρ_ X).hom ≫ (λ_ X).inv := by
    have h1 := congrArg (X ◁ μ σ.functor U Y ≫ ·) h
    simp only [assoc, ← whiskerLeft_comp_assoc, Functor.Monoidal.μ_δ, whiskerLeft_id,
      id_comp] at h1
    simpa only [whiskerLeft_comp, assoc] using h1.symm
  calc
    _ = 𝟙 _ ⊗≫ (γ U ▷ 𝟙_ B ≫
          (U ⊗ X) ◁ (ε σ.functor ≫ σ.functor.map (η_ Y U) ≫ δ σ.functor Y U)) ⊗≫
          U ◁ γ Y ▷ σ.functor.obj U ⊗≫ ε_ Y U ▷ X ▷ σ.functor.obj U ⊗≫ 𝟙 _ := by
      rw [invOfHom]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ σ.functor.obj U ◁ (ε σ.functor ≫ σ.functor.map (η_ Y U) ≫ δ σ.functor Y U) ⊗≫
          ((α_ X (σ.functor.obj U) (σ.functor.obj Y)).inv ≫ γ U ▷ σ.functor.obj Y ≫
            (α_ U X (σ.functor.obj Y)).hom ≫ U ◁ γ Y ≫ (α_ U Y X).inv ≫
            ε_ Y U ▷ X) ▷ σ.functor.obj U ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (σ.functor.obj U ◁ (ε σ.functor ≫ σ.functor.map (η_ Y U) ≫ δ σ.functor Y U) ⊗≫
          (μ σ.functor U Y ≫ σ.functor.map (ε_ Y U) ≫ η σ.functor) ▷ σ.functor.obj U) ⊗≫ 𝟙 _ := by
      rw [h']; monoidal
    _ = _ := by rw [map_coevaluation_evaluation'']; monoidal

theorem invOfHom_comp_hom (Y U : B) [ExactPairing Y U] :
    invOfHom γ Y U ≫ γ U = 𝟙 (U ⊗ X) := by
  have h := naturality (η_ Y U)
  rw [monoidal, unit] at h
  have h' : X ◁ (ε σ.functor ≫ σ.functor.map (η_ Y U) ≫ δ σ.functor Y U) ≫
      (α_ X (σ.functor.obj Y) (σ.functor.obj U)).inv ≫ γ Y ▷ σ.functor.obj U ≫
      (α_ Y X (σ.functor.obj U)).hom ≫ Y ◁ γ U ≫ (α_ Y U X).inv =
      (ρ_ X).hom ≫ (λ_ X).inv ≫ η_ Y U ▷ X := by
    have h1 := congrArg (X ◁ ε σ.functor ≫ ·) h
    simp only [assoc, ← whiskerLeft_comp_assoc, Functor.Monoidal.ε_η, whiskerLeft_id,
      id_comp] at h1
    simpa only [whiskerLeft_comp, assoc] using h1
  calc
    _ = 𝟙 _ ⊗≫ U ◁ X ◁ (ε σ.functor ≫ σ.functor.map (η_ Y U) ≫ δ σ.functor Y U) ⊗≫
          U ◁ γ Y ▷ σ.functor.obj U ⊗≫
          (ε_ Y U ▷ (X ⊗ σ.functor.obj U) ≫ 𝟙_ B ◁ γ U) ⊗≫ 𝟙 _ := by
      rw [invOfHom]; monoidal
    _ = 𝟙 _ ⊗≫ U ◁ (X ◁ (ε σ.functor ≫ σ.functor.map (η_ Y U) ≫ δ σ.functor Y U) ≫
          (α_ X (σ.functor.obj Y) (σ.functor.obj U)).inv ≫ γ Y ▷ σ.functor.obj U ≫
          (α_ Y X (σ.functor.obj U)).hom ≫ Y ◁ γ U ≫ (α_ Y U X).inv) ⊗≫
          ε_ Y U ▷ U ▷ X ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (U ◁ η_ Y U ⊗≫ ε_ Y U ▷ U) ▷ X ⊗≫ 𝟙 _ := by
      rw [h']; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- Construct a `TwistedHalfBraiding` from forward components alone in a left rigid category. -/
def ofHom [LeftRigidCategory B] : TwistedHalfBraiding σ X where
  β U :=
    { hom := γ U
      inv := invOfHom γ (ᘁU) U
      hom_inv_id := hom_comp_invOfHom unit monoidal naturality (ᘁU) U
      inv_hom_id := invOfHom_comp_hom unit monoidal naturality (ᘁU) U }
  monoidal := monoidal
  naturality := naturality

@[simp]
theorem ofHom_β_hom [LeftRigidCategory B] (U : B) :
    ((ofHom unit monoidal naturality).β U).hom = γ U := by rfl

end OfHom

end TwistedHalfBraiding

end TwistedHalfBraidingDef

/-! ### The Twisted Drinfeld Center Category and Abelian Structure -/

section TwistedCenterCat

variable (B : Type u₁) [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]
variable (σ : BraidedAutoequiv B)

/-- The `σ`-twisted Drinfeld center of `B`: pairs `(X, c)` of an object `X : B` and a
`σ`-twisted half-braiding `c : TwistedHalfBraiding σ X`. -/
structure TwistedCenter where
  /-- Underlying object in `B`. -/
  obj : B
  /-- `σ`-twisted half-braiding on `obj`. -/
  halfBraiding : TwistedHalfBraiding σ obj

namespace TwistedCenter

variable {B σ}

/-- Morphisms in `TwistedCenter B σ`: morphisms in `B` intertwining the twisted half-braidings. -/
structure Hom (X Y : TwistedCenter B σ) where
  /-- Underlying morphism in `B`. -/
  f : X.obj ⟶ Y.obj
  /-- Intertwining condition with the twisted half-braidings. -/
  comm : ∀ U : B, f ▷ σ.functor.obj U ≫ (Y.halfBraiding.β U).hom =
    (X.halfBraiding.β U).hom ≫ U ◁ f

@[ext]
theorem Hom.ext {X Y : TwistedCenter B σ} {g₁ g₂ : Hom X Y} (h : g₁.f = g₂.f) : g₁ = g₂ := by
  cases g₁; cases g₂; congr

instance instCategory : Category.{v₁} (TwistedCenter B σ) where
  Hom := Hom
  id X := { f := 𝟙 X.obj, comm := fun U ↦ by simp }
  comp g h :=
    { f := g.f ≫ h.f
      comm := fun U ↦ by
        rw [comp_whiskerRight, assoc, h.comm, ← assoc, g.comm, assoc, ← whiskerLeft_comp] }

@[ext]
theorem hom_ext {X Y : TwistedCenter B σ} {g₁ g₂ : X ⟶ Y} (h : g₁.f = g₂.f) : g₁ = g₂ :=
  Hom.ext h

@[simp] theorem id_f (X : TwistedCenter B σ) : Hom.f (𝟙 X) = 𝟙 X.obj := by rfl

@[simp] theorem comp_f {X Y Z : TwistedCenter B σ} (g : X ⟶ Y) (h : Y ⟶ Z) :
    (g ≫ h).f = g.f ≫ h.f := by rfl

@[reassoc]
theorem Hom.comm_inv {X Y : TwistedCenter B σ} (g : X ⟶ Y) (U : B) :
    U ◁ g.f ≫ (Y.halfBraiding.β U).inv = (X.halfBraiding.β U).inv ≫ g.f ▷ σ.functor.obj U := by
  rw [Iso.comp_inv_eq, assoc, Iso.eq_inv_comp, g.comm]

/-- Construct an isomorphism in `TwistedCenter B σ` from an intertwining isomorphism in `B`. -/
@[expose]
def isoMk {X Y : TwistedCenter B σ} (e : X.obj ≅ Y.obj)
    (he : ∀ U : B, e.hom ▷ σ.functor.obj U ≫ (Y.halfBraiding.β U).hom =
      (X.halfBraiding.β U).hom ≫ U ◁ e.hom) : X ≅ Y where
  hom := { f := e.hom, comm := he }
  inv :=
    { f := e.inv
      comm := fun U ↦ by
        rw [← cancel_epi (e.hom ▷ σ.functor.obj U), ← comp_whiskerRight_assoc, e.hom_inv_id,
          id_whiskerRight, id_comp, reassoc_of% (he U), ← whiskerLeft_comp, e.hom_inv_id,
          whiskerLeft_id, comp_id] }
  hom_inv_id := by ext; exact e.hom_inv_id
  inv_hom_id := by ext; exact e.inv_hom_id

variable (B σ) in
/-- Forgetful functor `TwistedCenter B σ ⥤ B`. -/
@[expose]
def forget : TwistedCenter B σ ⥤ B where
  obj X := X.obj
  map g := g.f

@[simp] theorem forget_obj (X : TwistedCenter B σ) : (forget B σ).obj X = X.obj := by rfl

@[simp] theorem forget_map {X Y : TwistedCenter B σ} (g : X ⟶ Y) :
    (forget B σ).map g = g.f := by rfl

instance instFaithfulForget : (forget B σ).Faithful where
  map_injective h := hom_ext h

instance instReflectsIsomorphismsForget : (forget B σ).ReflectsIsomorphisms where
  reflects {X Y} g hg := by
    let _ : IsIso g.f := hg
    let e : X ≅ Y := isoMk (asIso g.f) g.comm
    exact inferInstanceAs (IsIso e.hom)

section PreadditiveLinear

variable [Preadditive B] [MonoidalPreadditive B]

instance instPreadditive : Preadditive (TwistedCenter B σ) where
  homGroup X Y :=
    { zero := { f := 0, comm := fun U ↦ by simp }
      add := fun g h ↦ { f := g.f + h.f, comm := fun U ↦ by simp [g.comm, h.comm] }
      neg := fun g ↦ { f := -g.f, comm := fun U ↦ by simp [g.comm] }
      sub := fun g h ↦ { f := g.f - h.f, comm := fun U ↦ by simp [g.comm, h.comm] }
      nsmul := fun n g ↦ { f := n • g.f, comm := fun U ↦ by simp [g.comm] }
      zsmul := fun n g ↦ { f := n • g.f, comm := fun U ↦ by simp [g.comm] }
      add_assoc := fun _ _ _ ↦ hom_ext (add_assoc _ _ _)
      zero_add := fun _ ↦ hom_ext (zero_add _)
      add_zero := fun _ ↦ hom_ext (add_zero _)
      nsmul_zero := fun _ ↦ hom_ext (zero_smul ℕ _)
      nsmul_succ := fun n _ ↦ hom_ext (succ_nsmul _ n)
      zsmul_zero' := fun _ ↦ hom_ext (zero_smul ℤ _)
      zsmul_succ' := fun n g ↦ hom_ext (SubNegMonoid.zsmul_succ' n g.f)
      zsmul_neg' := fun n g ↦ hom_ext (SubNegMonoid.zsmul_neg' n g.f)
      sub_eq_add_neg := fun _ _ ↦ hom_ext (sub_eq_add_neg _ _)
      neg_add_cancel := fun _ ↦ hom_ext (neg_add_cancel _)
      add_comm := fun _ _ ↦ hom_ext (add_comm _ _) }
  add_comp _ _ _ f g h := hom_ext (Preadditive.add_comp _ _ _ f.f g.f h.f)
  comp_add _ _ _ f g h := hom_ext (Preadditive.comp_add _ _ _ f.f g.f h.f)

@[simp] theorem zero_f {X Y : TwistedCenter B σ} : (0 : X ⟶ Y).f = 0 := by rfl

@[simp] theorem add_f {X Y : TwistedCenter B σ} (g h : X ⟶ Y) :
    (g + h).f = g.f + h.f := by rfl

@[simp] theorem neg_f {X Y : TwistedCenter B σ} (g : X ⟶ Y) : (-g).f = -g.f := by rfl

@[simp] theorem sub_f {X Y : TwistedCenter B σ} (g h : X ⟶ Y) :
    (g - h).f = g.f - h.f := by rfl

instance instAdditiveForget : (forget B σ).Additive where

@[simp]
theorem sum_f {X Y : TwistedCenter B σ} {ι : Type*} (s : Finset ι) (g : ι → (X ⟶ Y)) :
    (∑ i ∈ s, g i).f = ∑ i ∈ s, (g i).f :=
  (forget B σ).map_sum g s

instance instLinear [Linear ℂ B] [MonoidalLinear ℂ B] : Linear ℂ (TwistedCenter B σ) where
  homModule X Y :=
    { smul r g := { f := r • g.f, comm := fun U ↦ by simp [g.comm] }
      one_smul := fun _ ↦ hom_ext (one_smul ℂ _)
      mul_smul := fun _ _ _ ↦ hom_ext (mul_smul _ _ _)
      smul_zero := fun _ ↦ hom_ext (smul_zero _)
      smul_add := fun _ _ _ ↦ hom_ext (smul_add _ _ _)
      add_smul := fun _ _ _ ↦ hom_ext (add_smul _ _ _)
      zero_smul := fun _ ↦ hom_ext (zero_smul ℂ _) }
  smul_comp _ _ _ r f g := hom_ext (Linear.smul_comp _ _ _ r f.f g.f)
  comp_smul _ _ _ f r g := hom_ext (Linear.comp_smul _ _ _ f.f r g.f)

@[simp]
theorem smul_f [Linear ℂ B] [MonoidalLinear ℂ B] {X Y : TwistedCenter B σ} (r : ℂ) (g : X ⟶ Y) :
    (r • g).f = r • g.f := by rfl

instance instLinearForget [Linear ℂ B] [MonoidalLinear ℂ B] : (forget B σ).Linear ℂ where

instance instFiniteDimensionalHom [Linear ℂ B] [MonoidalLinear ℂ B]
    [∀ X Y : B, FiniteDimensional ℂ (X ⟶ Y)] (X Y : TwistedCenter B σ) :
    FiniteDimensional ℂ (X ⟶ Y) :=
  FiniteDimensional.of_injective ((forget B σ).mapLinearMap ℂ) (forget B σ).map_injective

end PreadditiveLinear

section LimitsAbelian

universe w' w

/-- Induced twisted half-braiding on the point of a limit cone preserved by tensoring. -/
@[expose]
def halfBraidingOfIsLimit {J : Type w} [Category.{w'} J] {F : J ⥤ B}
    (b : ∀ j, TwistedHalfBraiding σ (F.obj j))
    (hb : ∀ ⦃i j : J⦄ (f : i ⟶ j) (U : B),
      F.map f ▷ σ.functor.obj U ≫ ((b j).β U).hom = ((b i).β U).hom ≫ U ◁ F.map f)
    {c : Cone F} (hc : IsLimit c)
    [∀ U : B, PreservesLimit F (tensorLeft U)]
    [∀ U : B, PreservesLimit F (tensorRight U)] :
    TwistedHalfBraiding σ c.pt where
  β U := IsLimit.conePointsIsoOfNatIso (isLimitOfPreserves (tensorRight (σ.functor.obj U)) hc)
    (isLimitOfPreserves (tensorLeft U) hc)
    (NatIso.ofComponents (fun j ↦ (b j).β U) (fun f ↦ hb f U))
  monoidal U U' := hc.hom_ext_whiskerLeft fun j ↦ by
    have h (W : B) (k : J) :
        (IsLimit.conePointsIsoOfNatIso (isLimitOfPreserves (tensorRight (σ.functor.obj W)) hc)
          (isLimitOfPreserves (tensorLeft W) hc)
          (NatIso.ofComponents (fun i ↦ (b i).β W) (fun f ↦ hb f W))).hom ≫
          W ◁ c.π.app k = c.π.app k ▷ σ.functor.obj W ≫ ((b k).β W).hom :=
      IsLimit.conePointsIsoOfNatIso_hom_comp _ _ _ k
    rw [h (U ⊗ U') j, TwistedHalfBraiding.monoidal]
    calc
      _ = (c.π.app j ▷ σ.functor.obj (U ⊗ U') ≫ F.obj j ◁ δ σ.functor U U') ≫
            (α_ (F.obj j) (σ.functor.obj U) (σ.functor.obj U')).inv ≫
            ((b j).β U).hom ▷ σ.functor.obj U' ≫ (α_ U (F.obj j) (σ.functor.obj U')).hom ≫
            U ◁ ((b j).β U').hom ≫ (α_ U U' (F.obj j)).inv := by simp only [assoc]
      _ = c.pt ◁ δ σ.functor U U' ≫ (α_ c.pt (σ.functor.obj U) (σ.functor.obj U')).inv ≫
            (c.π.app j ▷ σ.functor.obj U ≫ ((b j).β U).hom) ▷ σ.functor.obj U' ≫
            (α_ U (F.obj j) (σ.functor.obj U')).hom ≫ U ◁ ((b j).β U').hom ≫
            (α_ U U' (F.obj j)).inv := by
        rw [← whisker_exchange]; monoidal
      _ = c.pt ◁ δ σ.functor U U' ≫ (α_ c.pt (σ.functor.obj U) (σ.functor.obj U')).inv ≫
            (IsLimit.conePointsIsoOfNatIso (isLimitOfPreserves (tensorRight (σ.functor.obj U)) hc)
              (isLimitOfPreserves (tensorLeft U) hc)
              (NatIso.ofComponents (fun i ↦ (b i).β U) (fun f ↦ hb f U))).hom ▷
                σ.functor.obj U' ≫
            (α_ U c.pt (σ.functor.obj U')).hom ≫
            U ◁ (c.π.app j ▷ σ.functor.obj U' ≫ ((b j).β U').hom) ≫ (α_ U U' (F.obj j)).inv := by
        rw [← h U j]; monoidal
      _ = _ := by rw [← h U' j]; monoidal
  naturality {U U'} f := hc.hom_ext_whiskerLeft fun j ↦ by
    have h (W : B) (k : J) :
        (IsLimit.conePointsIsoOfNatIso (isLimitOfPreserves (tensorRight (σ.functor.obj W)) hc)
          (isLimitOfPreserves (tensorLeft W) hc)
          (NatIso.ofComponents (fun i ↦ (b i).β W) (fun f ↦ hb f W))).hom ≫
          W ◁ c.π.app k = c.π.app k ▷ σ.functor.obj W ≫ ((b k).β W).hom :=
      IsLimit.conePointsIsoOfNatIso_hom_comp _ _ _ k
    simp only [assoc, ← whisker_exchange]
    simp only [h, reassoc_of% (h U j), whisker_exchange_assoc, TwistedHalfBraiding.naturality]

/-- Induced twisted half-braiding on the point of a colimit cocone preserved by tensoring. -/
@[expose]
def halfBraidingOfIsColimit {J : Type w} [Category.{w'} J] {F : J ⥤ B}
    (b : ∀ j, TwistedHalfBraiding σ (F.obj j))
    (hb : ∀ ⦃i j : J⦄ (f : i ⟶ j) (U : B),
      F.map f ▷ σ.functor.obj U ≫ ((b j).β U).hom = ((b i).β U).hom ≫ U ◁ F.map f)
    {c : Cocone F} (hc : IsColimit c)
    [∀ U : B, PreservesColimit F (tensorLeft U)]
    [∀ U : B, PreservesColimit F (tensorRight U)] :
    TwistedHalfBraiding σ c.pt where
  β U := IsColimit.coconePointsIsoOfNatIso
    (isColimitOfPreserves (tensorRight (σ.functor.obj U)) hc)
    (isColimitOfPreserves (tensorLeft U) hc)
    (NatIso.ofComponents (fun j ↦ (b j).β U) (fun f ↦ hb f U))
  monoidal U U' := hc.hom_ext_whiskerRight fun j ↦ by
    have h (W : B) (k : J) :
        c.ι.app k ▷ σ.functor.obj W ≫
          (IsColimit.coconePointsIsoOfNatIso
            (isColimitOfPreserves (tensorRight (σ.functor.obj W)) hc)
            (isColimitOfPreserves (tensorLeft W) hc)
            (NatIso.ofComponents (fun i ↦ (b i).β W) (fun f ↦ hb f W))).hom =
          ((b k).β W).hom ≫ W ◁ c.ι.app k :=
      IsColimit.comp_coconePointsIsoOfNatIso_hom
        (isColimitOfPreserves (tensorRight (σ.functor.obj W)) hc)
        (isColimitOfPreserves (tensorLeft W) hc) _ k
    rw [h (U ⊗ U') j, TwistedHalfBraiding.monoidal]
    calc
      _ = F.obj j ◁ δ σ.functor U U' ≫ (α_ (F.obj j) (σ.functor.obj U) (σ.functor.obj U')).inv ≫
            ((b j).β U).hom ▷ σ.functor.obj U' ≫ (α_ U (F.obj j) (σ.functor.obj U')).hom ≫
            U ◁ (((b j).β U').hom ≫ U' ◁ c.ι.app j) ≫ (α_ U U' c.pt).inv := by monoidal
      _ = F.obj j ◁ δ σ.functor U U' ≫ (α_ (F.obj j) (σ.functor.obj U) (σ.functor.obj U')).inv ≫
            (((b j).β U).hom ≫ U ◁ c.ι.app j) ▷ σ.functor.obj U' ≫
            (α_ U c.pt (σ.functor.obj U')).hom ≫
            U ◁ (IsColimit.coconePointsIsoOfNatIso
              (isColimitOfPreserves (tensorRight (σ.functor.obj U')) hc)
              (isColimitOfPreserves (tensorLeft U') hc)
              (NatIso.ofComponents (fun i ↦ (b i).β U') (fun f ↦ hb f U'))).hom ≫
            (α_ U U' c.pt).inv := by
        rw [← h U' j]; monoidal
      _ = (F.obj j ◁ δ σ.functor U U' ≫ c.ι.app j ▷ (σ.functor.obj U ⊗ σ.functor.obj U')) ≫
            (α_ c.pt (σ.functor.obj U) (σ.functor.obj U')).inv ≫
            (IsColimit.coconePointsIsoOfNatIso
              (isColimitOfPreserves (tensorRight (σ.functor.obj U)) hc)
              (isColimitOfPreserves (tensorLeft U) hc)
              (NatIso.ofComponents (fun i ↦ (b i).β U) (fun f ↦ hb f U))).hom ▷
                σ.functor.obj U' ≫
            (α_ U c.pt (σ.functor.obj U')).hom ≫
            U ◁ (IsColimit.coconePointsIsoOfNatIso
              (isColimitOfPreserves (tensorRight (σ.functor.obj U')) hc)
              (isColimitOfPreserves (tensorLeft U') hc)
              (NatIso.ofComponents (fun i ↦ (b i).β U') (fun f ↦ hb f U'))).hom ≫
            (α_ U U' c.pt).inv := by
        rw [← h U j]; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  naturality {U U'} f := hc.hom_ext_whiskerRight fun j ↦ by
    have h (W : B) (k : J) :
        c.ι.app k ▷ σ.functor.obj W ≫
          (IsColimit.coconePointsIsoOfNatIso
            (isColimitOfPreserves (tensorRight (σ.functor.obj W)) hc)
            (isColimitOfPreserves (tensorLeft W) hc)
            (NatIso.ofComponents (fun i ↦ (b i).β W) (fun f ↦ hb f W))).hom =
          ((b k).β W).hom ≫ W ◁ c.ι.app k :=
      IsColimit.comp_coconePointsIsoOfNatIso_hom
        (isColimitOfPreserves (tensorRight (σ.functor.obj W)) hc)
        (isColimitOfPreserves (tensorLeft W) hc) _ k
    dsimp only [Functor.const_obj_obj]
    simp only [← whisker_exchange, ← whisker_exchange_assoc, h, reassoc_of% (h U j),
      TwistedHalfBraiding.naturality_assoc]
    rfl

theorem halfBraidingOfIsLimit_comp_π {J : Type w} [Category.{w'} J] {F : J ⥤ B}
    (b : ∀ j, TwistedHalfBraiding σ (F.obj j))
    (hb : ∀ ⦃i j : J⦄ (f : i ⟶ j) (U : B),
      F.map f ▷ σ.functor.obj U ≫ ((b j).β U).hom = ((b i).β U).hom ≫ U ◁ F.map f)
    {c : Cone F} (hc : IsLimit c)
    [∀ U : B, PreservesLimit F (tensorLeft U)]
    [∀ U : B, PreservesLimit F (tensorRight U)] (U : B) (j : J) :
    ((halfBraidingOfIsLimit b hb hc).β U).hom ≫ U ◁ c.π.app j =
      c.π.app j ▷ σ.functor.obj U ≫ ((b j).β U).hom :=
  IsLimit.conePointsIsoOfNatIso_hom_comp _ _ _ j

theorem halfBraidingOfIsColimit_ι_comp {J : Type w} [Category.{w'} J] {F : J ⥤ B}
    (b : ∀ j, TwistedHalfBraiding σ (F.obj j))
    (hb : ∀ ⦃i j : J⦄ (f : i ⟶ j) (U : B),
      F.map f ▷ σ.functor.obj U ≫ ((b j).β U).hom = ((b i).β U).hom ≫ U ◁ F.map f)
    {c : Cocone F} (hc : IsColimit c)
    [∀ U : B, PreservesColimit F (tensorLeft U)]
    [∀ U : B, PreservesColimit F (tensorRight U)] (U : B) (j : J) :
    c.ι.app j ▷ σ.functor.obj U ≫ ((halfBraidingOfIsColimit b hb hc).β U).hom =
      ((b j).β U).hom ≫ U ◁ c.ι.app j :=
  IsColimit.comp_coconePointsIsoOfNatIso_hom
    (isColimitOfPreserves (tensorRight (σ.functor.obj U)) hc)
    (isColimitOfPreserves (tensorLeft U) hc) _ j

instance forgetCreatesLimit {J : Type w} [Category.{w'} J] (K : J ⥤ TwistedCenter B σ)
    [∀ U : B, PreservesLimit (K ⋙ forget B σ) (tensorLeft U)]
    [∀ U : B, PreservesLimit (K ⋙ forget B σ) (tensorRight U)] :
    CreatesLimit K (forget B σ) :=
  createsLimitOfReflectsIso fun c hc ↦
    let hb := halfBraidingOfIsLimit (F := K ⋙ forget B σ) (fun j ↦ (K.obj j).halfBraiding)
      (fun _ _ f U ↦ (K.map f).comm U) hc
    let lCone : Cone K :=
      { pt := ⟨c.pt, hb⟩
        π :=
          { app := fun j ↦
              { f := c.π.app j
                comm := fun U ↦ (halfBraidingOfIsLimit_comp_π (F := K ⋙ forget B σ)
                  (fun k ↦ (K.obj k).halfBraiding) (fun _ _ f V ↦ (K.map f).comm V) hc U j).symm }
            naturality := fun _ _ f ↦ hom_ext ((id_comp _).trans (c.w f).symm) } }
    { liftedCone := lCone
      validLift := Cone.ext (Iso.refl _) fun _ ↦ (id_comp _).symm
      makesLimit :=
        { lift := fun s ↦
            { f := hc.lift ((forget B σ).mapCone s)
              comm := fun U ↦ hc.hom_ext_whiskerLeft fun j ↦ by
                let l : s.pt.obj ⟶ c.pt := hc.lift ((forget B σ).mapCone s)
                let p : c.pt ⟶ (K.obj j).obj := c.π.app j
                let fj : s.pt.obj ⟶ (K.obj j).obj := (s.π.app j).f
                have hfac : l ≫ p = fj := hc.fac ((forget B σ).mapCone s) j
                have hπ : (hb.β U).hom ≫ U ◁ p =
                    p ▷ σ.functor.obj U ≫ ((K.obj j).halfBraiding.β U).hom :=
                  halfBraidingOfIsLimit_comp_π (F := K ⋙ forget B σ)
                    (fun k ↦ (K.obj k).halfBraiding) (fun _ _ f V ↦ (K.map f).comm V) hc U j
                change (l ▷ σ.functor.obj U ≫ (hb.β U).hom) ≫ U ◁ p =
                  ((s.pt.halfBraiding.β U).hom ≫ U ◁ l) ≫ U ◁ p
                rw [assoc, hπ, ← comp_whiskerRight_assoc, hfac, assoc, ← whiskerLeft_comp, hfac]
                exact (s.π.app j).comm U }
          fac := fun s j ↦ hom_ext (hc.fac ((forget B σ).mapCone s) j)
          uniq := fun s m hm ↦ hom_ext
            (hc.uniq ((forget B σ).mapCone s) m.f fun j ↦ congrArg Hom.f (hm j)) } }

instance forgetCreatesColimit {J : Type w} [Category.{w'} J] (K : J ⥤ TwistedCenter B σ)
    [∀ U : B, PreservesColimit (K ⋙ forget B σ) (tensorLeft U)]
    [∀ U : B, PreservesColimit (K ⋙ forget B σ) (tensorRight U)] :
    CreatesColimit K (forget B σ) :=
  createsColimitOfReflectsIso fun c hc ↦
    let hb := halfBraidingOfIsColimit (F := K ⋙ forget B σ) (fun j ↦ (K.obj j).halfBraiding)
      (fun _ _ f U ↦ (K.map f).comm U) hc
    let lCocone : Cocone K :=
      { pt := ⟨c.pt, hb⟩
        ι :=
          { app := fun j ↦
              { f := c.ι.app j
                comm := fun U ↦ halfBraidingOfIsColimit_ι_comp (F := K ⋙ forget B σ)
                  (fun k ↦ (K.obj k).halfBraiding) (fun _ _ f V ↦ (K.map f).comm V) hc U j }
            naturality := fun _ _ f ↦ hom_ext ((c.w f).trans (comp_id _).symm) } }
    { liftedCocone := lCocone
      validLift := Cocone.ext (Iso.refl _) fun _ ↦ comp_id _
      makesColimit :=
        { desc := fun s ↦
            { f := hc.desc ((forget B σ).mapCocone s)
              comm := fun U ↦ hc.hom_ext_whiskerRight fun j ↦ by
                let d : c.pt ⟶ s.pt.obj := hc.desc ((forget B σ).mapCocone s)
                let q : (K.obj j).obj ⟶ c.pt := c.ι.app j
                let fj : (K.obj j).obj ⟶ s.pt.obj := (s.ι.app j).f
                have hfac : q ≫ d = fj := hc.fac ((forget B σ).mapCocone s) j
                have hι : q ▷ σ.functor.obj U ≫ (hb.β U).hom =
                    ((K.obj j).halfBraiding.β U).hom ≫ U ◁ q :=
                  halfBraidingOfIsColimit_ι_comp (F := K ⋙ forget B σ)
                    (fun k ↦ (K.obj k).halfBraiding) (fun _ _ f V ↦ (K.map f).comm V) hc U j
                change q ▷ σ.functor.obj U ≫ d ▷ σ.functor.obj U ≫ (s.pt.halfBraiding.β U).hom =
                  q ▷ σ.functor.obj U ≫ (hb.β U).hom ≫ U ◁ d
                rw [← comp_whiskerRight_assoc, hfac, ← assoc, hι, assoc, ← whiskerLeft_comp, hfac]
                exact (s.ι.app j).comm U }
          fac := fun s j ↦ hom_ext (hc.fac ((forget B σ).mapCocone s) j)
          uniq := fun s m hm ↦ hom_ext
            (hc.uniq ((forget B σ).mapCocone s) m.f fun j ↦ congrArg Hom.f (hm j)) } }

instance forgetCreatesLimitsOfShape (J : Type w) [Category.{w'} J]
    [∀ U : B, PreservesLimitsOfShape J (tensorLeft U)]
    [∀ U : B, PreservesLimitsOfShape J (tensorRight U)] :
    CreatesLimitsOfShape J (forget B σ) where

instance forgetCreatesColimitsOfShape (J : Type w) [Category.{w'} J]
    [∀ U : B, PreservesColimitsOfShape J (tensorLeft U)]
    [∀ U : B, PreservesColimitsOfShape J (tensorRight U)] :
    CreatesColimitsOfShape J (forget B σ) where

instance hasFiniteLimits [HasFiniteLimits B] [RigidCategory B] :
    HasFiniteLimits (TwistedCenter B σ) :=
  ⟨fun _ _ _ ↦ hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (forget B σ)⟩

instance preservesFiniteLimitsForget [HasFiniteLimits B] [RigidCategory B] :
    PreservesFiniteLimits (forget B σ) :=
  ⟨fun _ _ _ ↦ inferInstance⟩

instance hasFiniteColimits [HasFiniteColimits B] [RigidCategory B] :
    HasFiniteColimits (TwistedCenter B σ) :=
  ⟨fun _ _ _ ↦ hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (forget B σ)⟩

instance preservesFiniteColimitsForget [HasFiniteColimits B] [RigidCategory B] :
    PreservesFiniteColimits (forget B σ) :=
  ⟨fun _ _ _ ↦ inferInstance⟩

instance instAbelian [Abelian B] [MonoidalPreadditive B] [RigidCategory B] :
    Abelian (TwistedCenter B σ) :=
  have _ : ∀ (X Y : TwistedCenter B σ) (f : X ⟶ Y),
      IsIso (Abelian.coimageImageComparison f) := fun _ _ f ↦
    have _ : IsIso ((forget B σ).map (Abelian.coimageImageComparison f)) :=
      IsIso.of_isIso_fac_right
        (Abelian.PreservesCoimage.hom_coimageImageComparison (forget B σ) f).symm
    isIso_of_reflects_iso (Abelian.coimageImageComparison f) (forget B σ)
  Abelian.ofCoimageImageComparisonIsIso

end LimitsAbelian

/-! ### Left `B`-Module Action on `TwistedCenter B σ` -/

section LeftAction

/-- Left action of `Y : B` on a `σ`-twisted half-braiding via `(β_ Y U).hom`. -/
@[expose]
def actionHalfBraiding (Y : B) (X : TwistedCenter B σ) :
    TwistedHalfBraiding σ (Y ⊗ X.obj) where
  β U := α_ Y X.obj (σ.functor.obj U) ≪≫ whiskerLeftIso Y (X.halfBraiding.β U) ≪≫
    (α_ Y U X.obj).symm ≪≫ whiskerRightIso (β_ Y U) X.obj ≪≫ α_ U Y X.obj
  monoidal U U' := by
    simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom,
      X.halfBraiding.monoidal, braiding_tensor_right_hom]
    calc
      _ = 𝟙 _ ⊗≫ Y ◁ X.obj ◁ δ σ.functor U U' ⊗≫ Y ◁ (X.halfBraiding.β U).hom ▷ σ.functor.obj U' ⊗≫
            ((Y ⊗ U) ◁ (X.halfBraiding.β U').hom ≫ (β_ Y U).hom ▷ (U' ⊗ X.obj)) ⊗≫
            U ◁ (β_ Y U').hom ▷ X.obj ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  naturality {U U'} f := by
    simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom, assoc]
    calc
      _ = 𝟙 _ ⊗≫ Y ◁ (X.obj ◁ σ.functor.map f ≫ (X.halfBraiding.β U').hom) ⊗≫
            (β_ Y U').hom ▷ X.obj ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ Y ◁ (X.halfBraiding.β U).hom ⊗≫ (Y ◁ f ≫ (β_ Y U').hom) ▷ X.obj ⊗≫ 𝟙 _ := by
        rw [X.halfBraiding.naturality]; monoidal
      _ = _ := by rw [braiding_naturality_right]; monoidal

@[simp]
theorem actionHalfBraiding_β_hom (Y : B) (X : TwistedCenter B σ) (U : B) :
    ((actionHalfBraiding Y X).β U).hom =
      (α_ Y X.obj (σ.functor.obj U)).hom ≫ Y ◁ (X.halfBraiding.β U).hom ≫
        (α_ Y U X.obj).inv ≫ (β_ Y U).hom ▷ X.obj ≫ (α_ U Y X.obj).hom := by rfl

@[simp]
theorem actionHalfBraiding_β_inv (Y : B) (X : TwistedCenter B σ) (U : B) :
    ((actionHalfBraiding Y X).β U).inv =
      (α_ U Y X.obj).inv ≫ (β_ Y U).inv ▷ X.obj ≫ (α_ Y U X.obj).hom ≫
        Y ◁ (X.halfBraiding.β U).inv ≫ (α_ Y X.obj (σ.functor.obj U)).inv := by
  simp [actionHalfBraiding, assoc]

theorem actionHomLeft_comm {Y Y' : B} (f : Y ⟶ Y') (X : TwistedCenter B σ) (U : B) :
    (f ▷ X.obj) ▷ σ.functor.obj U ≫ ((actionHalfBraiding Y' X).β U).hom =
      ((actionHalfBraiding Y X).β U).hom ≫ U ◁ (f ▷ X.obj) := by
  simp only [actionHalfBraiding_β_hom]
  calc
    _ = 𝟙 _ ⊗≫ (f ▷ (X.obj ⊗ σ.functor.obj U) ≫ Y' ◁ (X.halfBraiding.β U).hom) ⊗≫
          (β_ Y' U).hom ▷ X.obj ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ (X.halfBraiding.β U).hom ⊗≫ (f ▷ U ≫ (β_ Y' U).hom) ▷ X.obj ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [braiding_naturality_left]; monoidal

theorem actionHomRight_comm (Y : B) {X X' : TwistedCenter B σ} (g : X ⟶ X') (U : B) :
    (Y ◁ g.f) ▷ σ.functor.obj U ≫ ((actionHalfBraiding Y X').β U).hom =
      ((actionHalfBraiding Y X).β U).hom ≫ U ◁ (Y ◁ g.f) := by
  simp only [actionHalfBraiding_β_hom]
  calc
    _ = 𝟙 _ ⊗≫ Y ◁ (g.f ▷ σ.functor.obj U ≫ (X'.halfBraiding.β U).hom) ⊗≫
          (β_ Y U).hom ▷ X'.obj ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ (X.halfBraiding.β U).hom ⊗≫
          ((Y ⊗ U) ◁ g.f ≫ (β_ Y U).hom ▷ X'.obj) ⊗≫ 𝟙 _ := by
      rw [g.comm]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

instance instMonoidalLeftActionStruct : MonoidalLeftActionStruct B (TwistedCenter B σ) where
  actionObj Y X := ⟨Y ⊗ X.obj, actionHalfBraiding Y X⟩
  actionHomLeft f X := { f := f ▷ X.obj, comm := actionHomLeft_comm f X }
  actionHomRight Y {_ _} g := { f := Y ◁ g.f, comm := actionHomRight_comm Y g }
  actionHom {Y Y'} {X X'} f g :=
    { f := f ⊗ₘ g.f
      comm := fun U ↦ by
        rw [tensorHom_def, comp_whiskerRight_assoc, whiskerLeft_comp,
          actionHomRight_comm Y' g U, ← assoc, actionHomLeft_comm f X U, assoc] }
  actionAssocIso Y₁ Y₂ X := isoMk (α_ Y₁ Y₂ X.obj) fun U ↦ by
    simp only [actionHalfBraiding_β_hom, braiding_tensor_left_hom]
    calc
      _ = 𝟙 _ ⊗≫ Y₁ ◁ Y₂ ◁ (X.halfBraiding.β U).hom ⊗≫ Y₁ ◁ (β_ Y₂ U).hom ▷ X.obj ⊗≫
            (β_ Y₁ U).hom ▷ Y₂ ▷ X.obj ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by monoidal
  actionUnitIso X := isoMk (λ_ X.obj) fun U ↦ by
    simp only [actionHalfBraiding_β_hom, braiding_tensorUnit_left]
    monoidal

instance instMonoidalLeftAction : MonoidalLeftAction B (TwistedCenter B σ) where
  actionHom_def _ _ := hom_ext (tensorHom_def _ _)
  actionHomRight_id _ _ := hom_ext (whiskerLeft_id _ _)
  id_actionHomLeft _ _ := hom_ext (id_whiskerRight _ _)
  actionHom_comp _ _ _ _ := hom_ext (tensorHom_comp_tensorHom _ _ _ _).symm
  actionAssocIso_hom_naturality _ _ _ := hom_ext (associator_naturality _ _ _)
  actionUnitIso_hom_naturality _ := hom_ext (leftUnitor_naturality _).symm
  whiskerLeft_actionHomLeft c {c' c''} f d := hom_ext (by
    change (c ◁ f) ▷ d.obj = (α_ c c' d.obj).hom ≫ c ◁ (f ▷ d.obj) ≫ (α_ c c'' d.obj).inv
    monoidal)
  whiskerRight_actionHomLeft {c c'} c'' f d := hom_ext (by
    change (f ▷ c'') ▷ d.obj = (α_ c c'' d.obj).hom ≫ f ▷ (c'' ⊗ d.obj) ≫ (α_ c' c'' d.obj).inv
    monoidal)
  associator_actionHom c₁ c₂ c₃ d := hom_ext (by
    change (α_ c₁ c₂ c₃).hom ▷ d.obj ≫ (α_ c₁ (c₂ ⊗ c₃) d.obj).hom ≫ c₁ ◁ (α_ c₂ c₃ d.obj).hom =
      (α_ (c₁ ⊗ c₂) c₃ d.obj).hom ≫ (α_ c₁ c₂ (c₃ ⊗ d.obj)).hom
    monoidal)
  leftUnitor_actionHom c d := hom_ext (by
    change (λ_ c).hom ▷ d.obj = (α_ (𝟙_ B) c d.obj).hom ≫ (λ_ (c ⊗ d.obj)).hom
    monoidal)
  rightUnitor_actionHom c d := hom_ext (by
    change (ρ_ c).hom ▷ d.obj = (α_ c (𝟙_ B) d.obj).hom ≫ c ◁ (λ_ d.obj).hom
    monoidal)

@[simp] theorem actionObj_obj (Y : B) (X : TwistedCenter B σ) :
    (Y ⊙ₗ X).obj = Y ⊗ X.obj := by rfl

@[simp] theorem actionObj_halfBraiding (Y : B) (X : TwistedCenter B σ) :
    (Y ⊙ₗ X).halfBraiding = actionHalfBraiding Y X := by rfl

@[simp] theorem actionHomLeft_f {Y Y' : B} (f : Y ⟶ Y') (X : TwistedCenter B σ) :
    (f ⊵ₗ X).f = f ▷ X.obj := by rfl

@[simp] theorem actionHomRight_f (Y : B) {X X' : TwistedCenter B σ} (g : X ⟶ X') :
    (Y ⊴ₗ g).f = Y ◁ g.f := by rfl

@[simp] theorem actionAssocIso_hom_f (Y₁ Y₂ : B) (X : TwistedCenter B σ) :
    (αₗ Y₁ Y₂ X).hom.f = (α_ Y₁ Y₂ X.obj).hom := by rfl

@[simp] theorem actionAssocIso_inv_f (Y₁ Y₂ : B) (X : TwistedCenter B σ) :
    (αₗ Y₁ Y₂ X).inv.f = (α_ Y₁ Y₂ X.obj).inv := by rfl

@[simp] theorem actionUnitIso_hom_f (X : TwistedCenter B σ) :
    (λₗ[B] X).hom.f = (λ_ X.obj).hom := by rfl

@[simp] theorem actionUnitIso_inv_f (X : TwistedCenter B σ) :
    (λₗ[B] X).inv.f = (λ_ X.obj).inv := by rfl

theorem isBilinearLeftAction [Preadditive B] [Linear ℂ B] [MonoidalPreadditive B]
    [MonoidalLinear ℂ B] : IsBilinearLeftAction ℂ B (TwistedCenter B σ) :=
  ⟨fun Y ↦ ⟨⟨fun {_ _} f g ↦ hom_ext (by
      change Y ◁ (f.f + g.f) = Y ◁ f.f + Y ◁ g.f
      exact MonoidalPreadditive.whiskerLeft_add f.f g.f)⟩,
    ⟨fun f r ↦ hom_ext (by
      change Y ◁ (r • f.f) = r • (Y ◁ f.f)
      exact MonoidalLinear.whiskerLeft_smul Y r f.f)⟩⟩,
   fun X ↦ ⟨⟨fun {_ _} f g ↦ hom_ext (by
      change (f + g) ▷ X.obj = f ▷ X.obj + g ▷ X.obj
      exact MonoidalPreadditive.add_whiskerRight f g)⟩,
    ⟨fun f r ↦ hom_ext (by
      change (r • f) ▷ X.obj = r • (f ▷ X.obj)
      exact MonoidalLinear.smul_whiskerRight r f X.obj)⟩⟩⟩

end LeftAction

/-! ### Twisted Induction -/

section TwistedInductionTerm

variable [Preadditive B] [Linear ℂ B] [MonoidalPreadditive B] [MonoidalLinear ℂ B]
  [RigidCategory B] [σ.functor.Additive] [Functor.Linear ℂ σ.functor]

/-- Bilinear building block for the twisted half-braiding on `twistedInduction.obj X`. -/
def twistedInductionTerm (X : B) {S T U U' : B} :
    (U ⊗ T ⟶ S) →ₗ[ℂ] (S ⟶ U' ⊗ T) →ₗ[ℂ]
      ((S ⊗ X ⊗ rightDual (σ.functor.obj S)) ⊗ σ.functor.obj U ⟶
        U' ⊗ T ⊗ X ⊗ rightDual (σ.functor.obj T)) :=
  LinearMap.mk₂ ℂ
    (fun g f ↦ 𝟙 _ ⊗≫ f ▷ X ▷ rightDual (σ.functor.obj S) ▷ σ.functor.obj U ⊗≫
      U' ◁ T ◁ X ◁
        Center.inductionMate ℂ (σ.functor.obj U) (μ σ.functor U T ≫ σ.functor.map g))
    (fun g₁ g₂ f ↦ by simp [monoidalComp, σ.functor.map_add, Preadditive.comp_add])
    (fun c g f ↦ by simp [monoidalComp, σ.functor.map_smul, Linear.comp_smul])
    (fun g f₁ f₂ ↦ by simp [monoidalComp])
    (fun c g f ↦ by simp [monoidalComp])

theorem twistedInductionTerm_apply (X : B) {S T U U' : B} (g : U ⊗ T ⟶ S)
    (f : S ⟶ U' ⊗ T) :
    twistedInductionTerm (σ := σ) X g f =
      𝟙 _ ⊗≫ f ▷ X ▷ rightDual (σ.functor.obj S) ▷ σ.functor.obj U ⊗≫
        U' ◁ T ◁ X ◁
          Center.inductionMate ℂ (σ.functor.obj U) (μ σ.functor U T ≫ σ.functor.map g) := by rfl

private theorem whiskerLeft_comp_twistedInductionTerm (X : B) {S T U U₁ U' : B} (h : U ⟶ U₁)
    (g : U₁ ⊗ T ⟶ S) (f : S ⟶ U' ⊗ T) :
    (S ⊗ X ⊗ rightDual (σ.functor.obj S)) ◁ σ.functor.map h ≫
        twistedInductionTerm (σ := σ) X g f =
      twistedInductionTerm (σ := σ) X (h ▷ T ≫ g) f := by
  rw [twistedInductionTerm_apply, twistedInductionTerm_apply]
  have hm : rightDual (σ.functor.obj S) ◁ σ.functor.map h ≫
      Center.inductionMate ℂ (σ.functor.obj U₁) (μ σ.functor U₁ T ≫ σ.functor.map g) =
      Center.inductionMate ℂ (σ.functor.obj U) (μ σ.functor U T ≫ σ.functor.map (h ▷ T ≫ g)) := by
    rw [Center.whiskerLeft_comp_inductionMate, Functor.LaxMonoidal.μ_natural_left_assoc,
      ← σ.functor.map_comp]
  rw [← hm]
  calc
    _ = 𝟙 _ ⊗≫ ((S ⊗ X ⊗ rightDual (σ.functor.obj S)) ◁ σ.functor.map h ≫
          (f ▷ (X ⊗ rightDual (σ.functor.obj S))) ▷ σ.functor.obj U₁) ⊗≫
          U' ◁ T ◁ X ◁
            Center.inductionMate ℂ (σ.functor.obj U₁) (μ σ.functor U₁ T ≫ σ.functor.map g) := by
      monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

private theorem twistedInductionTerm_comp_whiskerRight (X : B) {S T U U' U'' : B}
    (g : U ⊗ T ⟶ S) (f : S ⟶ U' ⊗ T) (h : U' ⟶ U'') :
    twistedInductionTerm (σ := σ) X g f ≫ h ▷ (T ⊗ X ⊗ rightDual (σ.functor.obj T)) =
      twistedInductionTerm (σ := σ) X g (f ≫ h ▷ T) := by
  rw [twistedInductionTerm_apply, twistedInductionTerm_apply]
  calc
    _ = 𝟙 _ ⊗≫ f ▷ X ▷ rightDual (σ.functor.obj S) ▷ σ.functor.obj U ⊗≫
          (U' ◁ (T ◁ X ◁ Center.inductionMate ℂ (σ.functor.obj U)
              (μ σ.functor U T ≫ σ.functor.map g)) ≫
            h ▷ (T ⊗ X ⊗ rightDual (σ.functor.obj T))) := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

private theorem whiskerRight_comp_twistedInductionTerm {X X' S T U U' : B} (h : X ⟶ X')
    (g : U ⊗ T ⟶ S) (f : S ⟶ U' ⊗ T) :
    (S ◁ h ▷ rightDual (σ.functor.obj S)) ▷ σ.functor.obj U ≫
        twistedInductionTerm (σ := σ) X' g f =
      twistedInductionTerm (σ := σ) X g f ≫ U' ◁ T ◁ h ▷ rightDual (σ.functor.obj T) := by
  rw [twistedInductionTerm_apply, twistedInductionTerm_apply]
  calc
    _ = 𝟙 _ ⊗≫ (S ◁ (h ▷ (rightDual (σ.functor.obj S) ⊗ σ.functor.obj U)) ≫
          f ▷ (X' ⊗ rightDual (σ.functor.obj S) ⊗ σ.functor.obj U)) ⊗≫
          U' ◁ T ◁ X' ◁
            Center.inductionMate ℂ (σ.functor.obj U) (μ σ.functor U T ≫ σ.functor.map g) ⊗≫
          𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ f ▷ X ▷ rightDual (σ.functor.obj S) ▷ σ.functor.obj U ⊗≫
          U' ◁ T ◁ (h ▷ (rightDual (σ.functor.obj S) ⊗ σ.functor.obj U) ≫
            X' ◁ Center.inductionMate ℂ (σ.functor.obj U)
              (μ σ.functor U T ≫ σ.functor.map g)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

private theorem twistedInductionTerm_tensor (X : B) {U V S T R : B}
    (g : U ⊗ T ⟶ S) (f : S ⟶ U ⊗ T) (g' : V ⊗ R ⟶ T) (f' : T ⟶ V ⊗ R) :
    twistedInductionTerm (σ := σ) X ((α_ U V R).hom ≫ U ◁ g' ≫ g) (f ≫ U ◁ f' ≫ (α_ U V R).inv) =
      (S ⊗ X ⊗ rightDual (σ.functor.obj S)) ◁ δ σ.functor U V ≫
        (α_ _ _ _).inv ≫ twistedInductionTerm (σ := σ) X g f ▷ σ.functor.obj V ≫
        (α_ _ _ _).hom ≫ U ◁ twistedInductionTerm (σ := σ) X g' f' ≫ (α_ _ _ _).inv := by
  have hm : Center.inductionMate ℂ (σ.functor.obj (U ⊗ V))
      (μ σ.functor (U ⊗ V) R ≫ σ.functor.map ((α_ U V R).hom ≫ U ◁ g' ≫ g)) =
      rightDual (σ.functor.obj S) ◁ δ σ.functor U V ≫
        (α_ (rightDual (σ.functor.obj S)) (σ.functor.obj U) (σ.functor.obj V)).inv ≫
        Center.inductionMate ℂ (σ.functor.obj U) (μ σ.functor U T ≫ σ.functor.map g) ▷
          σ.functor.obj V ≫
        Center.inductionMate ℂ (σ.functor.obj V) (μ σ.functor V R ≫ σ.functor.map g') := by
    rw [← Center.inductionMate_tensor, Center.whiskerLeft_comp_inductionMate]
    congr 1
    have ha := Functor.LaxMonoidal.associativity σ.functor U V R
    have hδ : δ σ.functor U V ▷ σ.functor.obj R ≫
        (α_ (σ.functor.obj U) (σ.functor.obj V) (σ.functor.obj R)).hom ≫
        σ.functor.obj U ◁ μ σ.functor V R ≫ μ σ.functor U (V ⊗ R) =
        μ σ.functor (U ⊗ V) R ≫ σ.functor.map (α_ U V R).hom := by
      rw [← ha, ← comp_whiskerRight_assoc, Functor.Monoidal.δ_μ, id_whiskerRight, id_comp]
    rw [Functor.map_comp, Functor.map_comp, ← reassoc_of% hδ]
    simp only [whiskerLeft_comp, assoc, Functor.LaxMonoidal.μ_natural_right_assoc]
  rw [twistedInductionTerm_apply, twistedInductionTerm_apply, twistedInductionTerm_apply, hm]
  symm
  calc
    _ = 𝟙 _ ⊗≫ ((S ⊗ X ⊗ rightDual (σ.functor.obj S)) ◁ δ σ.functor U V ≫
          (f ▷ (X ⊗ rightDual (σ.functor.obj S))) ▷ (σ.functor.obj U ⊗ σ.functor.obj V)) ⊗≫
          U ◁ (T ◁ (X ◁ Center.inductionMate ℂ (σ.functor.obj U)
              (μ σ.functor U T ≫ σ.functor.map g) ▷ σ.functor.obj V) ≫
            f' ▷ (X ⊗ rightDual (σ.functor.obj T) ⊗ σ.functor.obj V)) ⊗≫
          U ◁ V ◁ R ◁ X ◁ Center.inductionMate ℂ (σ.functor.obj V)
            (μ σ.functor V R ≫ σ.functor.map g') ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ f ▷ X ▷ rightDual (σ.functor.obj S) ▷ σ.functor.obj (U ⊗ V) ⊗≫
          U ◁ (T ◁ (X ◁ rightDual (σ.functor.obj S) ◁ δ σ.functor U V) ≫
            f' ▷ (X ⊗ rightDual (σ.functor.obj S) ⊗ σ.functor.obj U ⊗ σ.functor.obj V)) ⊗≫
          U ◁ V ◁ R ◁ X ◁ Center.inductionMate ℂ (σ.functor.obj U)
            (μ σ.functor U T ≫ σ.functor.map g) ▷ σ.functor.obj V ⊗≫
          U ◁ V ◁ R ◁ X ◁ Center.inductionMate ℂ (σ.functor.obj V)
            (μ σ.functor V R ≫ σ.functor.map g') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, whisker_exchange]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

private theorem twistedInductionTerm_leftUnitor (X S : B) :
    twistedInductionTerm (σ := σ) X (λ_ S).hom (λ_ S).inv =
      (S ⊗ X ⊗ rightDual (σ.functor.obj S)) ◁ η σ.functor ≫ (ρ_ _).hom ≫ (λ_ _).inv := by
  have hμ : μ σ.functor (𝟙_ B) S ≫ σ.functor.map (λ_ S).hom =
      η σ.functor ▷ σ.functor.obj S ≫ (λ_ (σ.functor.obj S)).hom := by
    rw [← cancel_epi (ε σ.functor ▷ σ.functor.obj S), ← comp_whiskerRight_assoc,
      Functor.Monoidal.ε_η, id_whiskerRight, id_comp]
    exact (Functor.LaxMonoidal.left_unitality σ.functor S).symm
  have hm : Center.inductionMate ℂ (σ.functor.obj (𝟙_ B))
      (μ σ.functor (𝟙_ B) S ≫ σ.functor.map (λ_ S).hom) =
      rightDual (σ.functor.obj S) ◁ η σ.functor ≫ (ρ_ (rightDual (σ.functor.obj S))).hom := by
    rw [hμ, ← Center.whiskerLeft_comp_inductionMate]
    congr 1
    rw [Center.inductionMate_apply]
    calc
      _ = 𝟙 _ ⊗≫ (rightDual (σ.functor.obj S) ◁ η_ (σ.functor.obj S) (rightDual (σ.functor.obj S))
            ⊗≫ ε_ (σ.functor.obj S) (rightDual (σ.functor.obj S)) ▷
              rightDual (σ.functor.obj S)) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  rw [twistedInductionTerm_apply, hm]
  monoidal

end TwistedInductionTerm

section TwistedInduction

variable [Abelian B] [Linear ℂ B] [IsFiniteSemisimpleCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B]
  [∀ X Y : B, FiniteDimensional ℂ (X ⟶ Y)]
  [σ.functor.Additive] [Functor.Linear ℂ σ.functor]

/-- The `(S, T)` component of the twisted half-braiding on `twistedInduction.obj X`. -/
def twistedInductionβComponent (X U : B) (S T : SimpleClasses B) :
    (S.repr ⊗ X ⊗ rightDual (σ.functor.obj S.repr)) ⊗ σ.functor.obj U ⟶
      U ⊗ T.repr ⊗ X ⊗ rightDual (σ.functor.obj T.repr) :=
  ∑ i, twistedInductionTerm (σ := σ) X
    ((finBasis ℂ (S.repr ⟶ U ⊗ T.repr)).homDual i)
    (finBasis ℂ (S.repr ⟶ U ⊗ T.repr) i)

theorem twistedInductionβComponent_eq (X U : B) (S T : SimpleClasses B)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ (S.repr ⟶ U ⊗ T.repr)) :
    twistedInductionβComponent (σ := σ) X U S T =
      ∑ i, twistedInductionTerm (σ := σ) X (b.homDual i) (b i) :=
  Basis.sum_homDual_eq _ _ _

private theorem whiskerLeft_comp_twistedInductionβComponent (X : B) {U U' : B} (f : U ⟶ U')
    (S T : SimpleClasses B) :
    (S.repr ⊗ X ⊗ rightDual (σ.functor.obj S.repr)) ◁ σ.functor.map f ≫
        twistedInductionβComponent (σ := σ) X U' S T =
      twistedInductionβComponent (σ := σ) X U S T ≫
        f ▷ (T.repr ⊗ X ⊗ rightDual (σ.functor.obj T.repr)) := by
  simp only [twistedInductionβComponent, Preadditive.comp_sum, Preadditive.sum_comp,
    whiskerLeft_comp_twistedInductionTerm, twistedInductionTerm_comp_whiskerRight]
  exact (Basis.sum_homDual_comp _ _ (f ▷ T.repr) (twistedInductionTerm (σ := σ) X)).symm

private theorem whiskerRight_comp_twistedInductionβComponent {X X' : B} (h : X ⟶ X') (U : B)
    (S T : SimpleClasses B) :
    (S.repr ◁ h ▷ rightDual (σ.functor.obj S.repr)) ▷ σ.functor.obj U ≫
        twistedInductionβComponent (σ := σ) X' U S T =
      twistedInductionβComponent (σ := σ) X U S T ≫
        U ◁ T.repr ◁ h ▷ rightDual (σ.functor.obj T.repr) := by
  simp only [twistedInductionβComponent, Preadditive.comp_sum, Preadditive.sum_comp,
    whiskerRight_comp_twistedInductionTerm]

private theorem twistedInductionβComponent_tensorUnit_self (X : B) (S : SimpleClasses B) :
    twistedInductionβComponent (σ := σ) X (𝟙_ B) S S =
      (S.repr ⊗ X ⊗ rightDual (σ.functor.obj S.repr)) ◁ η σ.functor ≫
        (ρ_ _).hom ≫ (λ_ _).inv := by
  have hv : (λ_ S.repr).inv ≠ 0 := fun h ↦
    CategoryTheory.id_ne_zero S.repr (by simpa [h] using (λ_ S.repr).inv_hom_id.symm)
  let b : Basis (Fin 1) ℂ (S.repr ⟶ 𝟙_ B ⊗ S.repr) :=
    Basis.mk (v := fun _ ↦ (λ_ S.repr).inv) (linearIndependent_unique_iff.2 hv) <| by
      rintro f -
      obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ (f ≫ (λ_ _).hom)
      rw [Set.range_const, Submodule.mem_span_singleton]
      exact ⟨c, by simpa using hc =≫ (λ_ _).inv⟩
  have hd : b.homDual 0 = (λ_ S.repr).hom :=
    ((b.eq_homDual_iff _ 0).2 fun i ↦ by simp [b, Fin.fin_one_eq_zero i]).symm
  rw [twistedInductionβComponent_eq (σ := σ) X _ S S b, Fin.sum_univ_one, hd, Basis.mk_apply,
    twistedInductionTerm_leftUnitor]

private theorem twistedInductionβComponent_tensorUnit_of_ne (X : B) {S T : SimpleClasses B}
    (h : S ≠ T) : twistedInductionβComponent (σ := σ) X (𝟙_ B) S T = 0 := by
  have := SimpleClasses.homOrthogonal_repr (D := B) h
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← comp_id (finBasis ℂ _ i), ← (λ_ T.repr).hom_inv_id, ← assoc,
    Subsingleton.elim (_ ≫ (λ_ T.repr).hom) 0, zero_comp, map_zero]

variable [Finite (SimpleClasses B)]

private theorem twistedInductionβComponent_tensor (X U V : B) (S R : SimpleClasses B) :
    let _ := Fintype.ofFinite (SimpleClasses B)
    twistedInductionβComponent (σ := σ) X (U ⊗ V) S R =
      ∑ T : SimpleClasses B,
        (S.repr ⊗ X ⊗ rightDual (σ.functor.obj S.repr)) ◁ δ σ.functor U V ≫
          (α_ _ _ _).inv ≫ twistedInductionβComponent (σ := σ) X U S T ▷ σ.functor.obj V ≫
          (α_ _ _ _).hom ≫ U ◁ twistedInductionβComponent (σ := σ) X V T R ≫
          (α_ _ _ _).inv := by
  let _ := Fintype.ofFinite (SimpleClasses B)
  let _ : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
  set c' := finBasis ℂ (S.repr ⟶ U ⊗ V ⊗ R.repr)
  have h₁ : twistedInductionβComponent (σ := σ) X (U ⊗ V) S R =
      ∑ j, twistedInductionTerm (σ := σ) X ((α_ U V R.repr).hom ≫ c'.homDual j)
        (c' j ≫ (α_ U V R.repr).inv) := by
    simpa [twistedInductionβComponent] using
      Basis.sum_homDual_comp (finBasis ℂ (S.repr ⟶ (U ⊗ V) ⊗ R.repr)) c' (α_ U V R.repr).hom
        ((twistedInductionTerm (σ := σ) X).compl₂ (Linear.rightComp ℂ S.repr (α_ U V R.repr).inv))
  have h₂ := sum_homDual_eq_sum_map_homDual (tensorLeft U) (V ⊗ R.repr) S.repr c'
    (fun T ↦ finBasis ℂ (T.repr ⟶ V ⊗ R.repr))
    (fun T ↦ finBasis ℂ (S.repr ⟶ U ⊗ T.repr))
    (((twistedInductionTerm (σ := σ) X).comp (Linear.leftComp ℂ S.repr (α_ U V R.repr).hom)).compl₂
      (Linear.rightComp ℂ S.repr (α_ U V R.repr).inv))
  simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, Linear.leftComp_apply,
    Linear.rightComp_apply, curriedTensor_obj_map, assoc, twistedInductionTerm_tensor] at h₂
  rw [h₁, h₂]
  simp only [twistedInductionβComponent, sum_whiskerRight, whiskerLeft_sum, Preadditive.comp_sum,
    Preadditive.sum_comp]

/-- The `S`-summand `S.repr ⊗ X ⊗ (σ S.repr)ᘁ` of `twistedInduction.obj X`. -/
abbrev twistedSummand (σ : BraidedAutoequiv B) (X : B) (S : SimpleClasses B) : B :=
  S.repr ⊗ X ⊗ rightDual (σ.functor.obj S.repr)

/-- Underlying object `⨁ S, S.repr ⊗ X ⊗ (σ S.repr)ᘁ` of `twistedInduction.obj X`. -/
abbrev twistedIndObj (σ : BraidedAutoequiv B) (X : B) : B :=
  let _ : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
  ⨁ twistedSummand σ X

/-- Underlying morphism of the twisted half-braiding on `twistedInduction.obj X`. -/
def twistedIndβHom (X U : B) :
    twistedIndObj σ X ⊗ σ.functor.obj U ⟶ U ⊗ twistedIndObj σ X :=
  let _ := Fintype.ofFinite (SimpleClasses B)
  let _ : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
  ∑ S : SimpleClasses B, ∑ T : SimpleClasses B,
    biproduct.π (twistedSummand σ X) S ▷ σ.functor.obj U ≫
      twistedInductionβComponent (σ := σ) X U S T ≫ U ◁ biproduct.ι (twistedSummand σ X) T

@[reassoc]
theorem ι_twistedIndβHom_π (X U : B) (S T : SimpleClasses B) :
    let _ : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
    biproduct.ι (twistedSummand σ X) S ▷ σ.functor.obj U ≫
      twistedIndβHom (σ := σ) X U ≫ U ◁ biproduct.π (twistedSummand σ X) T =
      twistedInductionβComponent (σ := σ) X U S T := by
  classical
  let _ := Fintype.ofFinite (SimpleClasses B)
  let _ : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
  simp only [twistedIndβHom, Preadditive.comp_sum, Preadditive.sum_comp, assoc,
    ← whiskerLeft_comp, ← comp_whiskerRight_assoc, biproduct.ι_π]
  rw [Finset.sum_eq_single S, Finset.sum_eq_single T]
  · simp
  · intro T' _ hT'; simp [hT']
  · simp
  · intro S' _ hS'; simp [Ne.symm hS']
  · simp

omit [Linear ℂ B] [IsFiniteSemisimpleCategory B] [MonoidalLinear ℂ B]
  [∀ (X Y : B), FiniteDimensional ℂ (X ⟶ Y)] [σ.functor.Additive]
  [Functor.Linear ℂ σ.functor] in
private theorem twistedIndObj_hom_ext (X : B) {X' W W' : B}
    {f g : twistedIndObj σ X ⊗ W ⟶ W' ⊗ twistedIndObj σ X'}
    (h : let _ : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
      ∀ S T : SimpleClasses B,
      biproduct.ι (twistedSummand σ X) S ▷ W ≫ f ≫ W' ◁ biproduct.π (twistedSummand σ X') T =
      biproduct.ι (twistedSummand σ X) S ▷ W ≫ g ≫ W' ◁ biproduct.π (twistedSummand σ X') T) :
    f = g := by
  let _ := Fintype.ofFinite (SimpleClasses B)
  let _ : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
  have key (φ : twistedIndObj σ X ⊗ W ⟶ W' ⊗ twistedIndObj σ X') :
      φ = ∑ S : SimpleClasses B, ∑ T : SimpleClasses B,
        biproduct.π (twistedSummand σ X) S ▷ W ≫
          (biproduct.ι (twistedSummand σ X) S ▷ W ≫ φ ≫
            W' ◁ biproduct.π (twistedSummand σ X') T) ≫
          W' ◁ biproduct.ι (twistedSummand σ X') T := by
    calc
      φ = (∑ S : SimpleClasses B,
              biproduct.π (twistedSummand σ X) S ≫ biproduct.ι (twistedSummand σ X) S) ▷ W ≫
            φ ≫ W' ◁ (∑ T : SimpleClasses B,
              biproduct.π (twistedSummand σ X') T ≫ biproduct.ι (twistedSummand σ X') T) := by
        rw [biproduct.total, biproduct.total, id_whiskerRight, whiskerLeft_id, id_comp, comp_id]
      _ = _ := by
        simp only [sum_whiskerRight, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum,
          comp_whiskerRight, whiskerLeft_comp, assoc]
        exact Finset.sum_comm
  rw [key f, key g]
  refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
  rw [h S T]

/-- Twisted half-braiding on `twistedIndObj σ X`. -/
def twistedIndHalfBraiding (X : B) : TwistedHalfBraiding σ (twistedIndObj σ X) :=
  TwistedHalfBraiding.ofHom
    (γ := twistedIndβHom (σ := σ) X)
    (unit := by
      let _ : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
      refine twistedIndObj_hom_ext (σ := σ) X fun S T ↦ ?_
      rw [ι_twistedIndβHom_π]
      have hpull :
          biproduct.ι (twistedSummand σ X) S ▷ σ.functor.obj (𝟙_ B) ≫
            (twistedIndObj σ X ◁ η σ.functor ≫ (ρ_ (twistedIndObj σ X)).hom ≫
              (λ_ (twistedIndObj σ X)).inv) ≫ 𝟙_ B ◁ biproduct.π (twistedSummand σ X) T =
          (twistedSummand σ X S) ◁ η σ.functor ≫
            (biproduct.ι (twistedSummand σ X) S ≫ biproduct.π (twistedSummand σ X) T) ▷ 𝟙_ B ≫
            (ρ_ (twistedSummand σ X T)).hom ≫ (λ_ (twistedSummand σ X T)).inv := by
        calc
          _ = 𝟙 _ ⊗≫ (biproduct.ι (twistedSummand σ X) S ▷ σ.functor.obj (𝟙_ B) ≫
                twistedIndObj σ X ◁ η σ.functor) ⊗≫
                biproduct.π (twistedSummand σ X) T ⊗≫ 𝟙 _ := by monoidal
          _ = _ := by rw [← whisker_exchange]; monoidal
      rw [hpull]
      by_cases h : S = T
      · subst h
        rw [twistedInductionβComponent_tensorUnit_self, biproduct.ι_π_self, id_whiskerRight,
          id_comp]
      · rw [twistedInductionβComponent_tensorUnit_of_ne X h, biproduct.ι_π_ne _ h]
        simp)
    (monoidal := fun U V ↦ by
      let _ := Fintype.ofFinite (SimpleClasses B)
      let _ : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
      refine twistedIndObj_hom_ext (σ := σ) X fun S R ↦ ?_
      rw [ι_twistedIndβHom_π, twistedInductionβComponent_tensor]
      calc
        _ = ∑ T : SimpleClasses B,
              (biproduct.ι (twistedSummand σ X) S ▷ σ.functor.obj (U ⊗ V) ≫
                twistedIndObj σ X ◁ δ σ.functor U V) ≫
              (α_ _ _ _).inv ≫
              (twistedIndβHom (σ := σ) X U ≫ U ◁ biproduct.π (twistedSummand σ X) T ≫
                U ◁ biproduct.ι (twistedSummand σ X) T) ▷ σ.functor.obj V ≫
              (α_ _ _ _).hom ≫ U ◁ twistedIndβHom (σ := σ) X V ≫
              (α_ _ _ _).inv ≫ (U ⊗ V) ◁ biproduct.π (twistedSummand σ X) R := by
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [← whisker_exchange, ← ι_twistedIndβHom_π (σ := σ) X U S T,
            ← ι_twistedIndβHom_π (σ := σ) X V T R]
          monoidal
        _ = biproduct.ι (twistedSummand σ X) S ▷ σ.functor.obj (U ⊗ V) ≫
              twistedIndObj σ X ◁ δ σ.functor U V ≫ (α_ _ _ _).inv ≫
              (twistedIndβHom (σ := σ) X U ≫ U ◁ (∑ T : SimpleClasses B,
                biproduct.π (twistedSummand σ X) T ≫ biproduct.ι (twistedSummand σ X) T)) ▷
                σ.functor.obj V ≫
              (α_ _ _ _).hom ≫ U ◁ twistedIndβHom (σ := σ) X V ≫
              (α_ _ _ _).inv ≫ (U ⊗ V) ◁ biproduct.π (twistedSummand σ X) R := by
          simp only [whiskerLeft_sum, Preadditive.comp_sum, sum_whiskerRight, Preadditive.sum_comp,
            whiskerLeft_comp, assoc]
        _ = _ := by rw [biproduct.total, whiskerLeft_id, comp_id]; simp only [assoc])
    (naturality := fun {U U'} f ↦ by
      let _ : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
      refine twistedIndObj_hom_ext (σ := σ) X fun S T ↦ ?_
      simp only [assoc]
      rw [← whisker_exchange_assoc, ι_twistedIndβHom_π, whiskerLeft_comp_twistedInductionβComponent,
        ← ι_twistedIndβHom_π, assoc, assoc, whisker_exchange])

@[simp]
theorem twistedIndHalfBraiding_β_hom (X U : B) :
    ((twistedIndHalfBraiding (σ := σ) X).β U).hom = twistedIndβHom (σ := σ) X U := by rfl

theorem twistedInductionMap_comm {X X' : B} (h : X ⟶ X') (U : B) :
    let _ : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
    (biproduct.map fun S : SimpleClasses B ↦
        S.repr ◁ h ▷ rightDual (σ.functor.obj S.repr)) ▷ σ.functor.obj U ≫
        ((twistedIndHalfBraiding (σ := σ) X').β U).hom =
      ((twistedIndHalfBraiding (σ := σ) X).β U).hom ≫
        U ◁ (biproduct.map fun S : SimpleClasses B ↦
          S.repr ◁ h ▷ rightDual (σ.functor.obj S.repr)) := by
  let _ : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
  refine twistedIndObj_hom_ext (σ := σ) X fun S T ↦ ?_
  rw [twistedIndHalfBraiding_β_hom, twistedIndHalfBraiding_β_hom]
  calc
    _ = (biproduct.ι (twistedSummand σ X) S ≫
          biproduct.map fun R ↦ R.repr ◁ h ▷ rightDual (σ.functor.obj R.repr)) ▷
          σ.functor.obj U ≫
          twistedIndβHom (σ := σ) X' U ≫ U ◁ biproduct.π (twistedSummand σ X') T := by
      simp only [comp_whiskerRight, assoc]
    _ = (S.repr ◁ h ▷ rightDual (σ.functor.obj S.repr)) ▷ σ.functor.obj U ≫
          twistedInductionβComponent (σ := σ) X' U S T := by
      rw [biproduct.ι_map, comp_whiskerRight_assoc, ι_twistedIndβHom_π]
    _ = twistedInductionβComponent (σ := σ) X U S T ≫
          U ◁ T.repr ◁ h ▷ rightDual (σ.functor.obj T.repr) :=
      whiskerRight_comp_twistedInductionβComponent (σ := σ) h U S T
    _ = biproduct.ι (twistedSummand σ X) S ▷ σ.functor.obj U ≫
          twistedIndβHom (σ := σ) X U ≫
          U ◁ (biproduct.map (fun R ↦ R.repr ◁ h ▷ rightDual (σ.functor.obj R.repr)) ≫
            biproduct.π (twistedSummand σ X') T) := by
      rw [biproduct.map_π, whiskerLeft_comp, ι_twistedIndβHom_π_assoc]
    _ = _ := by simp only [whiskerLeft_comp, assoc]

/-- The twisted induction functor `B ⥤ TwistedCenter B σ`, sending `X` to
`twistedIndObj σ X = ⨁ S, S.repr ⊗ X ⊗ (σ S.repr)ᘁ` with `twistedIndHalfBraiding`. -/
@[expose]
def twistedInduction : B ⥤ TwistedCenter B σ where
  obj X := ⟨twistedIndObj σ X, twistedIndHalfBraiding (σ := σ) X⟩
  map {X X'} h :=
    let _ : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
    { f := biproduct.map fun S ↦ S.repr ◁ h ▷ rightDual (σ.functor.obj S.repr)
      comm := twistedInductionMap_comm h }
  map_id X := hom_ext (by
    let _ : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
    exact biproduct.hom_ext' _ _ fun S ↦ by simp)
  map_comp f g := hom_ext (by
    let _ : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
    exact biproduct.hom_ext' _ _ fun S ↦ by simp)

@[simp]
theorem twistedInduction_obj_obj (X : B) :
    ((twistedInduction (σ := σ)).obj X).obj = twistedIndObj σ X := by rfl

@[simp]
theorem twistedInduction_obj_β_hom (X U : B) :
    (((twistedInduction (σ := σ)).obj X).halfBraiding.β U).hom =
      twistedIndβHom (σ := σ) X U :=
  twistedIndHalfBraiding_β_hom X U

theorem twistedInduction_map_f {X X' : B} (h : X ⟶ X') :
    let _ : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
    ((twistedInduction (σ := σ)).map h).f =
      biproduct.map fun S : SimpleClasses B ↦ S.repr ◁ h ▷ rightDual (σ.functor.obj S.repr) := by
  rfl

end TwistedInduction

end TwistedCenter

end TwistedCenterCat

end CategoryTheory
