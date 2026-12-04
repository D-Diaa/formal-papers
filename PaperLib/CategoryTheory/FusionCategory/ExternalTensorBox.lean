module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import TauCeti.CategoryTheory.Monoidal.Braided.Ribbon
public import TauCeti.CategoryTheory.Monoidal.Linear
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Spherical
public import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory
public import PaperLib.CategoryTheory.Monoidal.Transparent

/-!
# External Tensor Box of Linear Categories

This module constructs the external tensor box `CategoryTheory.ExternalTensorBox k C D` of two
`k`-linear categories `C` and `D` over a commutative ring `k`: its objects are pairs `(X, Y)` of
objects of `C` and `D`, its morphism modules are tensor products
`(X₁ ⟶ X₂) ⊗[k] (Y₁ ⟶ Y₂)`, and composition is induced by the `k`-bilinear map
`(f₁ ⊗ₜ g₁) ≫ (f₂ ⊗ₜ g₂) = (f₁ ≫ f₂) ⊗ₜ (g₁ ≫ g₂)`.

When `C` and `D` carry monoidal, braided, rigid, pivotal, spherical, balanced, or ribbon
structures, `ExternalTensorBox k C D` inherits them componentwise, with multiplicative left and
right traces (`ExternalTensorBox.leftTrace_tmul`, `ExternalTensorBox.rightTrace_tmul`) and
multiplicative categorical Hopf links (`ExternalTensorBox.hopfLink_eq_tmul`).

Given two `k`-linear additive functors `F₁ : C ⥤ E` and `F₂ : D ⥤ E` into a `k`-linear monoidal
category `E`, the bilinear tensor product functor `externalBoxTensorFunctor F₁ F₂` sends
`(X, Y) ↦ F₁.obj X ⊗ F₂.obj Y` and `f ⊗ₜ g ↦ F₁.map f ⊗ₘ F₂.map g`. It is additive and
`k`-linear; when `E` is braided and `F₁`, `F₂` are strong monoidal, it acquires a strong monoidal
structure, and when `F₁`, `F₂` are braided and their images braided-centralize each other
(`∀ X Y, BraidedCentralizes (F₁.obj X) (F₂.obj Y)`), it is braided.

## Main declarations

* `CategoryTheory.ExternalTensorBox`: the external tensor box category with `Category`,
  `Preadditive`, `Linear k`, `MonoidalCategory`, `MonoidalPreadditive`, `MonoidalLinear k`,
  `BraidedCategory`, `RigidCategory`, `TauCeti.PivotalCategory`, `TauCeti.SphericalCategory`,
  `TauCeti.BalancedCategory`, and `TauCeti.RibbonCategory` instances.
* `CategoryTheory.ExternalTensorBox.tmul_comp_tmul`, `CategoryTheory.ExternalTensorBox.isoMk`:
  pure-tensor composition and componentwise isomorphism constructor.
* `CategoryTheory.ExternalTensorBox.leftTrace_tmul`,
  `CategoryTheory.ExternalTensorBox.rightTrace_tmul`,
  `CategoryTheory.ExternalTensorBox.hopfLink_eq_tmul`: multiplicativity of traces and Hopf links.
* `CategoryTheory.externalBoxTensorFunctor`: bilinear functor lift
  `ExternalTensorBox k C D ⥤ E` with `Additive`, `Functor.Linear k`, `Functor.Monoidal`, and
  `Functor.Braided` instances.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
open CategoryTheory.ExactPairing
open scoped TensorProduct

namespace CategoryTheory

universe w v₁ v₂ v₃ u₁ u₂ u₃

/-- The **external tensor box** of two `k`-linear categories `C` and `D`: objects are pairs
`⟨X, Y⟩` with `X : C` and `Y : D`, and morphisms from `⟨X₁, Y₁⟩` to `⟨X₂, Y₂⟩` are elements of
the `k`-module tensor product `(X₁ ⟶ X₂) ⊗[k] (Y₁ ⟶ Y₂)`. -/
@[ext]
structure ExternalTensorBox (k : Type w) [CommRing k] (C : Type u₁) (D : Type u₂) where
  /-- The first component object in `C`. -/
  fst : C
  /-- The second component object in `D`. -/
  snd : D

namespace ExternalTensorBox

section Category

variable {k : Type w} [CommRing k]
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]

/-- The `k`-bilinear composition map on morphism tensor products of `ExternalTensorBox k C D`. -/
def compBilin (X Y Z : ExternalTensorBox k C D) :
    ((X.fst ⟶ Y.fst) ⊗[k] (X.snd ⟶ Y.snd)) →ₗ[k]
      ((Y.fst ⟶ Z.fst) ⊗[k] (Y.snd ⟶ Z.snd)) →ₗ[k]
        ((X.fst ⟶ Z.fst) ⊗[k] (X.snd ⟶ Z.snd)) :=
  TensorProduct.map₂ (Linear.comp (S := k) X.fst Y.fst Z.fst)
    (Linear.comp (S := k) X.snd Y.snd Z.snd)

/-- Definitional unfolding of `ExternalTensorBox.compBilin`. -/
theorem compBilin_def (X Y Z : ExternalTensorBox k C D) :
    compBilin X Y Z =
      TensorProduct.map₂ (Linear.comp (S := k) X.fst Y.fst Z.fst)
        (Linear.comp (S := k) X.snd Y.snd Z.snd) := rfl

@[simp, grind =]
theorem compBilin_tmul (X Y Z : ExternalTensorBox k C D)
    (f₁ : X.fst ⟶ Y.fst) (g₁ : X.snd ⟶ Y.snd) (f₂ : Y.fst ⟶ Z.fst) (g₂ : Y.snd ⟶ Z.snd) :
    compBilin X Y Z (f₁ ⊗ₜ[k] g₁) (f₂ ⊗ₜ[k] g₂) = (f₁ ≫ f₂) ⊗ₜ[k] (g₁ ≫ g₂) := rfl

/-- The category structure on `ExternalTensorBox k C D`. -/
instance instCategory : Category.{max v₁ v₂} (ExternalTensorBox k C D) where
  Hom X Y := (X.fst ⟶ Y.fst) ⊗[k] (X.snd ⟶ Y.snd)
  id X := 𝟙 X.fst ⊗ₜ[k] 𝟙 X.snd
  comp f g := compBilin _ _ _ f g
  id_comp {X Y} u := by
    induction u using TensorProduct.inductionOn with
    | tmul f g => simp
    | add x y hx hy => rw [map_add, hx, hy]
  comp_id {X Y} u := by
    induction u using TensorProduct.inductionOn with
    | tmul f g => simp
    | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy]
  assoc {W X Y Z} u v t := by
    induction u using TensorProduct.inductionOn with
    | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
    | tmul f₁ g₁ =>
      induction v using TensorProduct.inductionOn with
      | add y₁ y₂ hy₁ hy₂ => simp only [map_add, LinearMap.add_apply, hy₁, hy₂]
      | tmul f₂ g₂ =>
        induction t using TensorProduct.inductionOn with
        | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
        | tmul f₃ g₃ => simp only [compBilin_tmul, Category.assoc]

/-- Constructor for a pure-tensor morphism `f ⊗ₜ g : X ⟶ Y` in `ExternalTensorBox k C D`. -/
abbrev homMk {X Y : ExternalTensorBox k C D} (f : X.fst ⟶ Y.fst) (g : X.snd ⟶ Y.snd) : X ⟶ Y :=
  f ⊗ₜ[k] g

/-- The identity morphism on `X` in `ExternalTensorBox k C D` is `𝟙 X.fst ⊗ₜ 𝟙 X.snd`. -/
@[simp, grind =]
theorem id_def (X : ExternalTensorBox k C D) :
    (𝟙 X : X ⟶ X) = homMk (𝟙 X.fst) (𝟙 X.snd) := rfl

/-- Composition of pure-tensor morphisms in `ExternalTensorBox k C D`. -/
@[simp, grind =]
theorem tmul_comp_tmul {X Y Z : ExternalTensorBox k C D}
    (f₁ : X.fst ⟶ Y.fst) (g₁ : X.snd ⟶ Y.snd) (f₂ : Y.fst ⟶ Z.fst) (g₂ : Y.snd ⟶ Z.snd) :
    homMk (k := k) (X := X) (Y := Y) f₁ g₁ ≫ homMk (k := k) (X := Y) (Y := Z) f₂ g₂ =
      homMk (k := k) (X := X) (Y := Z) (f₁ ≫ f₂) (g₁ ≫ g₂) := rfl

/-- Additive group structure on morphism spaces of `ExternalTensorBox k C D`. -/
instance instAddCommGroupHom (X Y : ExternalTensorBox k C D) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup ((X.fst ⟶ Y.fst) ⊗[k] (X.snd ⟶ Y.snd)))

/-- `k`-module structure on morphism spaces of `ExternalTensorBox k C D`. -/
instance instModuleHom (X Y : ExternalTensorBox k C D) : Module k (X ⟶ Y) :=
  inferInstanceAs (Module k ((X.fst ⟶ Y.fst) ⊗[k] (X.snd ⟶ Y.snd)))

/-- The preadditive structure on `ExternalTensorBox k C D`. -/
instance instPreadditive : Preadditive (ExternalTensorBox k C D) where
  homGroup := instAddCommGroupHom
  add_comp X Y Z f f' g := by
    change compBilin X Y Z (f + f') g = compBilin X Y Z f g + compBilin X Y Z f' g
    rw [map_add, LinearMap.add_apply]
  comp_add X Y Z f g g' := by
    change compBilin X Y Z f (g + g') = compBilin X Y Z f g + compBilin X Y Z f g'
    rw [map_add]

/-- The `k`-linear structure on `ExternalTensorBox k C D`. -/
instance instLinear : Linear k (ExternalTensorBox k C D) where
  homModule := instModuleHom
  smul_comp X Y Z r f g := by
    change compBilin X Y Z (r • f) g = r • compBilin X Y Z f g
    rw [map_smul, LinearMap.smul_apply]
  comp_smul X Y Z f r g := by
    change compBilin X Y Z f (r • g) = r • compBilin X Y Z f g
    rw [map_smul]

/-- Induction principle on morphisms of `ExternalTensorBox k C D` by pure tensors and sums. -/
theorem hom_inductionOn {X Y : ExternalTensorBox k C D} {motive : (X ⟶ Y) → Prop} (u : X ⟶ Y)
    (tmul : ∀ (f : X.fst ⟶ Y.fst) (g : X.snd ⟶ Y.snd), motive (homMk f g))
    (add : ∀ (x y : X ⟶ Y), motive x → motive y → motive (x + y)) : motive u :=
  TensorProduct.inductionOn (motive := motive) u tmul add

/-- Componentwise isomorphism constructor in `ExternalTensorBox k C D`. -/
def isoMk {X Y : ExternalTensorBox k C D} (e₁ : X.fst ≅ Y.fst) (e₂ : X.snd ≅ Y.snd) : X ≅ Y where
  hom := homMk e₁.hom e₂.hom
  inv := homMk e₁.inv e₂.inv
  hom_inv_id := by rw [tmul_comp_tmul, e₁.hom_inv_id, e₂.hom_inv_id, id_def]
  inv_hom_id := by rw [tmul_comp_tmul, e₁.inv_hom_id, e₂.inv_hom_id, id_def]

@[simp, grind =]
theorem isoMk_hom {X Y : ExternalTensorBox k C D} (e₁ : X.fst ≅ Y.fst) (e₂ : X.snd ≅ Y.snd) :
    (isoMk (k := k) e₁ e₂).hom = homMk (k := k) (X := X) (Y := Y) e₁.hom e₂.hom := rfl

@[simp, grind =]
theorem isoMk_inv {X Y : ExternalTensorBox k C D} (e₁ : X.fst ≅ Y.fst) (e₂ : X.snd ≅ Y.snd) :
    (isoMk (k := k) e₁ e₂).inv = homMk (k := k) (X := Y) (Y := X) e₁.inv e₂.inv := rfl

end Category

/-! ### Componentwise Monoidal, Braided, Rigid, Pivotal, Spherical, Balanced, Ribbon Structures -/

section Monoidal

variable {k : Type w} [CommRing k]
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]

/-- The `k`-bilinear morphism tensor product map on `ExternalTensorBox k C D`. -/
def tensorHomBilin (X₁ Y₁ X₂ Y₂ : ExternalTensorBox k C D) :
    ((X₁.fst ⟶ Y₁.fst) ⊗[k] (X₁.snd ⟶ Y₁.snd)) →ₗ[k]
      ((X₂.fst ⟶ Y₂.fst) ⊗[k] (X₂.snd ⟶ Y₂.snd)) →ₗ[k]
        ((X₁.fst ⊗ X₂.fst ⟶ Y₁.fst ⊗ Y₂.fst) ⊗[k] (X₁.snd ⊗ X₂.snd ⟶ Y₁.snd ⊗ Y₂.snd)) :=
  TensorProduct.map₂
    (LinearMap.mk₂ k (fun (f₁ : X₁.fst ⟶ Y₁.fst) (f₂ : X₂.fst ⟶ Y₂.fst) ↦ f₁ ⊗ₘ f₂)
      (fun _ _ _ ↦ MonoidalPreadditive.add_tensor _ _ _)
      (fun _ _ _ ↦ smul_tensorHom _ _ _)
      (fun _ _ _ ↦ MonoidalPreadditive.tensor_add _ _ _)
      (fun _ _ _ ↦ tensorHom_smul _ _ _))
    (LinearMap.mk₂ k (fun (g₁ : X₁.snd ⟶ Y₁.snd) (g₂ : X₂.snd ⟶ Y₂.snd) ↦ g₁ ⊗ₘ g₂)
      (fun _ _ _ ↦ MonoidalPreadditive.add_tensor _ _ _)
      (fun _ _ _ ↦ smul_tensorHom _ _ _)
      (fun _ _ _ ↦ MonoidalPreadditive.tensor_add _ _ _)
      (fun _ _ _ ↦ tensorHom_smul _ _ _))

@[simp, grind =]
theorem tensorHomBilin_tmul {X₁ Y₁ X₂ Y₂ : ExternalTensorBox k C D}
    (f₁ : X₁.fst ⟶ Y₁.fst) (g₁ : X₁.snd ⟶ Y₁.snd)
    (f₂ : X₂.fst ⟶ Y₂.fst) (g₂ : X₂.snd ⟶ Y₂.snd) :
    tensorHomBilin X₁ Y₁ X₂ Y₂ (f₁ ⊗ₜ[k] g₁) (f₂ ⊗ₜ[k] g₂) =
      (f₁ ⊗ₘ f₂) ⊗ₜ[k] (g₁ ⊗ₘ g₂) := rfl

/-- Componentwise monoidal structure data on `ExternalTensorBox k C D`. -/
instance instMonoidalCategoryStruct : MonoidalCategoryStruct (ExternalTensorBox k C D) where
  tensorObj X Y := ⟨X.fst ⊗ Y.fst, X.snd ⊗ Y.snd⟩
  tensorUnit := ⟨𝟙_ C, 𝟙_ D⟩
  tensorHom f g := tensorHomBilin _ _ _ _ f g
  whiskerLeft X _ _ g := tensorHomBilin X X _ _ (𝟙 X) g
  whiskerRight f Y := tensorHomBilin _ _ Y Y f (𝟙 Y)
  associator X Y Z := isoMk (α_ X.fst Y.fst Z.fst) (α_ X.snd Y.snd Z.snd)
  leftUnitor X := isoMk (λ_ X.fst) (λ_ X.snd)
  rightUnitor X := isoMk (ρ_ X.fst) (ρ_ X.snd)

@[simp, grind =]
theorem tensorObj_fst (X Y : ExternalTensorBox k C D) : (X ⊗ Y).fst = X.fst ⊗ Y.fst := rfl

@[simp, grind =]
theorem tensorObj_snd (X Y : ExternalTensorBox k C D) : (X ⊗ Y).snd = X.snd ⊗ Y.snd := rfl

@[simp, grind =]
theorem tensorUnit_fst : (𝟙_ (ExternalTensorBox k C D)).fst = 𝟙_ C := rfl

@[simp, grind =]
theorem tensorUnit_snd : (𝟙_ (ExternalTensorBox k C D)).snd = 𝟙_ D := rfl

@[simp, grind =]
theorem tensorHom_tmul {X₁ Y₁ X₂ Y₂ : ExternalTensorBox k C D}
    (f₁ : X₁.fst ⟶ Y₁.fst) (g₁ : X₁.snd ⟶ Y₁.snd)
    (f₂ : X₂.fst ⟶ Y₂.fst) (g₂ : X₂.snd ⟶ Y₂.snd) :
    homMk (k := k) (X := X₁) (Y := Y₁) f₁ g₁ ⊗ₘ homMk (k := k) (X := X₂) (Y := Y₂) f₂ g₂ =
      homMk (k := k) (X := X₁ ⊗ X₂) (Y := Y₁ ⊗ Y₂) (f₁ ⊗ₘ f₂) (g₁ ⊗ₘ g₂) := rfl

@[simp, grind =]
theorem whiskerLeft_tmul (X : ExternalTensorBox k C D) {Y₁ Y₂ : ExternalTensorBox k C D}
    (f : Y₁.fst ⟶ Y₂.fst) (g : Y₁.snd ⟶ Y₂.snd) :
    X ◁ homMk (k := k) (X := Y₁) (Y := Y₂) f g =
      homMk (k := k) (X := X ⊗ Y₁) (Y := X ⊗ Y₂) (X.fst ◁ f) (X.snd ◁ g) := by
  change homMk (k := k) (X := X ⊗ Y₁) (Y := X ⊗ Y₂) (𝟙 X.fst ⊗ₘ f) (𝟙 X.snd ⊗ₘ g) = _
  rw [id_tensorHom, id_tensorHom]

@[simp, grind =]
theorem whiskerRight_tmul {X₁ X₂ : ExternalTensorBox k C D}
    (f : X₁.fst ⟶ X₂.fst) (g : X₁.snd ⟶ X₂.snd) (Y : ExternalTensorBox k C D) :
    homMk (k := k) (X := X₁) (Y := X₂) f g ▷ Y =
      homMk (k := k) (X := X₁ ⊗ Y) (Y := X₂ ⊗ Y) (f ▷ Y.fst) (g ▷ Y.snd) := by
  change homMk (k := k) (X := X₁ ⊗ Y) (Y := X₂ ⊗ Y) (f ⊗ₘ 𝟙 Y.fst) (g ⊗ₘ 𝟙 Y.snd) = _
  rw [tensorHom_id, tensorHom_id]

@[simp, grind =]
theorem associator_hom (X Y Z : ExternalTensorBox k C D) :
    (α_ X Y Z).hom =
      homMk (k := k) (X := (X ⊗ Y) ⊗ Z) (Y := X ⊗ Y ⊗ Z)
        (α_ X.fst Y.fst Z.fst).hom (α_ X.snd Y.snd Z.snd).hom := rfl

@[simp, grind =]
theorem associator_inv (X Y Z : ExternalTensorBox k C D) :
    (α_ X Y Z).inv =
      homMk (k := k) (X := X ⊗ Y ⊗ Z) (Y := (X ⊗ Y) ⊗ Z)
        (α_ X.fst Y.fst Z.fst).inv (α_ X.snd Y.snd Z.snd).inv := rfl

@[simp, grind =]
theorem leftUnitor_hom (X : ExternalTensorBox k C D) :
    (λ_ X).hom = homMk (k := k) (X := 𝟙_ _ ⊗ X) (Y := X) (λ_ X.fst).hom (λ_ X.snd).hom := rfl

@[simp, grind =]
theorem leftUnitor_inv (X : ExternalTensorBox k C D) :
    (λ_ X).inv = homMk (k := k) (X := X) (Y := 𝟙_ _ ⊗ X) (λ_ X.fst).inv (λ_ X.snd).inv := rfl

@[simp, grind =]
theorem rightUnitor_hom (X : ExternalTensorBox k C D) :
    (ρ_ X).hom = homMk (k := k) (X := X ⊗ 𝟙_ _) (Y := X) (ρ_ X.fst).hom (ρ_ X.snd).hom := rfl

@[simp, grind =]
theorem rightUnitor_inv (X : ExternalTensorBox k C D) :
    (ρ_ X).inv = homMk (k := k) (X := X) (Y := X ⊗ 𝟙_ _) (ρ_ X.fst).inv (ρ_ X.snd).inv := rfl

private lemma tensorHom_add_left {X₁ Y₁ X₂ Y₂ : ExternalTensorBox k C D}
    (a b : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : (a + b) ⊗ₘ g = (a ⊗ₘ g) + (b ⊗ₘ g) := by
  change tensorHomBilin X₁ Y₁ X₂ Y₂ (a + b) g = _
  rw [map_add, LinearMap.add_apply]; rfl

private lemma tensorHom_add_right {X₁ Y₁ X₂ Y₂ : ExternalTensorBox k C D}
    (f : X₁ ⟶ Y₁) (a b : X₂ ⟶ Y₂) : f ⊗ₘ (a + b) = (f ⊗ₘ a) + (f ⊗ₘ b) := by
  change tensorHomBilin X₁ Y₁ X₂ Y₂ f (a + b) = _
  rw [map_add]; rfl

/-- The monoidal category structure on `ExternalTensorBox k C D`. -/
instance instMonoidalCategory : MonoidalCategory (ExternalTensorBox k C D) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y ↦ by
      rw [id_def, id_def, tensorHom_tmul, id_tensorHom_id, id_tensorHom_id]; rfl)
    (id_tensorHom := fun _ _ _ _ ↦ rfl)
    (tensorHom_id := fun _ _ ↦ rfl)
    (tensorHom_comp_tensorHom := fun {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ ↦ by
      induction f₁ using hom_inductionOn with
      | add a b ha hb =>
        rw [tensorHom_add_left, Preadditive.add_comp, Preadditive.add_comp, tensorHom_add_left,
          ha, hb]
      | tmul a₁ b₁ =>
        induction f₂ using hom_inductionOn with
        | add a b ha hb =>
          rw [tensorHom_add_right, Preadditive.add_comp, Preadditive.add_comp, tensorHom_add_right,
            ha, hb]
        | tmul a₂ b₂ =>
          induction g₁ using hom_inductionOn with
          | add a b ha hb =>
            rw [tensorHom_add_left, Preadditive.comp_add, Preadditive.comp_add, tensorHom_add_left,
              ha, hb]
          | tmul c₁ d₁ =>
            induction g₂ using hom_inductionOn with
            | add a b ha hb =>
              rw [tensorHom_add_right, Preadditive.comp_add, Preadditive.comp_add,
                tensorHom_add_right, ha, hb]
            | tmul c₂ d₂ =>
              simp only [tmul_comp_tmul, tensorHom_tmul,
                MonoidalCategory.tensorHom_comp_tensorHom])
    (associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ ↦ by
      induction f₁ using hom_inductionOn with
      | add a b ha hb =>
        rw [tensorHom_add_left, tensorHom_add_left, Preadditive.add_comp, tensorHom_add_left,
          Preadditive.comp_add, ha, hb]
      | tmul a₁ b₁ =>
        induction f₂ using hom_inductionOn with
        | add a b ha hb =>
          rw [tensorHom_add_right, tensorHom_add_left, Preadditive.add_comp, tensorHom_add_left,
            tensorHom_add_right, Preadditive.comp_add, ha, hb]
        | tmul a₂ b₂ =>
          induction f₃ using hom_inductionOn with
          | add a b ha hb =>
            rw [tensorHom_add_right, Preadditive.add_comp, tensorHom_add_right, tensorHom_add_right,
              Preadditive.comp_add, ha, hb]
          | tmul a₃ b₃ =>
            simp only [tensorHom_tmul, associator_hom, tmul_comp_tmul,
              MonoidalCategory.associator_naturality])
    (leftUnitor_naturality := fun {X Y} f ↦ by
      induction f using hom_inductionOn with
      | add a b ha hb =>
        rw [tensorHom_add_right, Preadditive.add_comp, Preadditive.comp_add, ha, hb]
      | tmul a b =>
        simp only [id_def, tensorUnit_fst, tensorUnit_snd, tensorHom_tmul, leftUnitor_hom,
          tmul_comp_tmul, id_tensorHom, MonoidalCategory.leftUnitor_naturality])
    (rightUnitor_naturality := fun {X Y} f ↦ by
      induction f using hom_inductionOn with
      | add a b ha hb =>
        rw [tensorHom_add_left, Preadditive.add_comp, Preadditive.comp_add, ha, hb]
      | tmul a b =>
        simp only [id_def, tensorUnit_fst, tensorUnit_snd, tensorHom_tmul, rightUnitor_hom,
          tmul_comp_tmul, tensorHom_id, MonoidalCategory.rightUnitor_naturality])
    (pentagon := fun W X Y Z ↦ by
      simp only [associator_hom, id_def, tensorHom_tmul, id_tensorHom, tensorHom_id,
        tmul_comp_tmul, tensorObj_fst, tensorObj_snd, MonoidalCategory.pentagon])
    (triangle := fun X Y ↦ by
      simp only [associator_hom, leftUnitor_hom, rightUnitor_hom, id_def, tensorHom_tmul,
        id_tensorHom, tensorHom_id, tmul_comp_tmul, tensorUnit_fst, tensorUnit_snd,
        MonoidalCategory.triangle])

/-- The monoidal preadditive structure on `ExternalTensorBox k C D`. -/
instance instMonoidalPreadditive : MonoidalPreadditive (ExternalTensorBox k C D) where
  whiskerLeft_zero := fun {X Y Z} ↦ by
    change tensorHomBilin X X Y Z (𝟙 X) 0 = 0
    simp
  zero_whiskerRight := fun {X Y Z} ↦ by
    change tensorHomBilin Y Z X X 0 (𝟙 X) = 0
    simp
  whiskerLeft_add := fun {X Y Z} f g ↦ by
    change tensorHomBilin X X Y Z (𝟙 X) (f + g) = _
    rw [map_add]; rfl
  add_whiskerRight := fun {X Y Z} f g ↦ by
    change tensorHomBilin Y Z X X (f + g) (𝟙 X) = _
    rw [map_add, LinearMap.add_apply]; rfl

/-- The `k`-linear monoidal structure on `ExternalTensorBox k C D`. -/
instance instMonoidalLinear : MonoidalLinear k (ExternalTensorBox k C D) where
  whiskerLeft_smul := fun X {Y Z} r f ↦ by
    change tensorHomBilin X X Y Z (𝟙 X) (r • f) = _
    rw [map_smul]; rfl
  smul_whiskerRight := fun r {Y Z} f X ↦ by
    change tensorHomBilin Y Z X X (r • f) (𝟙 X) = _
    rw [map_smul, LinearMap.smul_apply]; rfl

end Monoidal

section Braided

variable {k : Type w} [CommRing k]
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
variable [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D]

/-- Componentwise braided structure on `ExternalTensorBox k C D`. -/
instance instBraidedCategory : BraidedCategory (ExternalTensorBox k C D) where
  braiding X Y := isoMk (β_ X.fst Y.fst) (β_ X.snd Y.snd)
  braiding_naturality_right X {Y₁ Y₂} f := by
    induction f using hom_inductionOn with
    | add a b ha hb =>
      rw [MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight,
        Preadditive.add_comp, Preadditive.comp_add, ha, hb]
    | tmul a b =>
      simp only [whiskerLeft_tmul, whiskerRight_tmul, isoMk_hom, tmul_comp_tmul,
        braiding_naturality_right]
  braiding_naturality_left {X₁ X₂} f Y := by
    induction f using hom_inductionOn with
    | add a b ha hb =>
      rw [MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
        Preadditive.add_comp, Preadditive.comp_add, ha, hb]
    | tmul a b =>
      simp only [whiskerLeft_tmul, whiskerRight_tmul, isoMk_hom, tmul_comp_tmul,
        braiding_naturality_left]
  hexagon_forward X Y Z := by
    simp only [associator_hom, isoMk_hom, whiskerRight_tmul, whiskerLeft_tmul, tmul_comp_tmul,
      tensorObj_fst, tensorObj_snd, hexagon_forward]
  hexagon_reverse X Y Z := by
    simp only [associator_inv, isoMk_hom, whiskerRight_tmul, whiskerLeft_tmul, tmul_comp_tmul,
      tensorObj_fst, tensorObj_snd, hexagon_reverse]

@[simp, grind =]
theorem braiding_hom (X Y : ExternalTensorBox k C D) :
    (β_ X Y).hom =
      homMk (k := k) (X := X ⊗ Y) (Y := Y ⊗ X) (β_ X.fst Y.fst).hom (β_ X.snd Y.snd).hom := rfl

@[simp, grind =]
theorem braiding_inv (X Y : ExternalTensorBox k C D) :
    (β_ X Y).inv =
      homMk (k := k) (X := Y ⊗ X) (Y := X ⊗ Y) (β_ X.fst Y.fst).inv (β_ X.snd Y.snd).inv := rfl

end Braided

section Rigid

variable {k : Type w} [CommRing k]
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]

/-- Componentwise exact pairing on `ExternalTensorBox k C D`. -/
@[instance_reducible]
def exactPairing {X X' : ExternalTensorBox k C D}
    (p₁ : ExactPairing X.fst X'.fst) (p₂ : ExactPairing X.snd X'.snd) :
    ExactPairing X X' where
  coevaluation' := homMk (η_ X.fst X'.fst) (η_ X.snd X'.snd)
  evaluation' := homMk (ε_ X.fst X'.fst) (ε_ X.snd X'.snd)
  coevaluation_evaluation' := by
    simp only [whiskerLeft_tmul, whiskerRight_tmul, associator_inv, rightUnitor_hom,
      leftUnitor_inv, tmul_comp_tmul, coevaluation_evaluation]
  evaluation_coevaluation' := by
    simp only [whiskerLeft_tmul, whiskerRight_tmul, associator_hom, leftUnitor_hom,
      rightUnitor_inv, tmul_comp_tmul, evaluation_coevaluation]

/-- Componentwise right dual on `ExternalTensorBox k C D`. -/
instance instHasRightDual (X : ExternalTensorBox k C D)
    [HasRightDual X.fst] [HasRightDual X.snd] : HasRightDual X where
  rightDual := ⟨X.fstᘁ, X.sndᘁ⟩
  exact := exactPairing HasRightDual.exact HasRightDual.exact

/-- Componentwise left dual on `ExternalTensorBox k C D`. -/
instance instHasLeftDual (X : ExternalTensorBox k C D)
    [HasLeftDual X.fst] [HasLeftDual X.snd] : HasLeftDual X where
  leftDual := ⟨ᘁX.fst, ᘁX.snd⟩
  exact := exactPairing HasLeftDual.exact HasLeftDual.exact

@[simp, grind =]
theorem rightDual_fst (X : ExternalTensorBox k C D) [HasRightDual X.fst] [HasRightDual X.snd] :
    (Xᘁ).fst = X.fstᘁ := rfl

@[simp, grind =]
theorem rightDual_snd (X : ExternalTensorBox k C D) [HasRightDual X.fst] [HasRightDual X.snd] :
    (Xᘁ).snd = X.sndᘁ := rfl

@[simp, grind =]
theorem coevaluation_rightDual (X : ExternalTensorBox k C D)
    [HasRightDual X.fst] [HasRightDual X.snd] :
    η_ X Xᘁ = homMk (k := k) (X := 𝟙_ _) (Y := X ⊗ Xᘁ) (η_ X.fst X.fstᘁ) (η_ X.snd X.sndᘁ) := rfl

@[simp, grind =]
theorem evaluation_rightDual (X : ExternalTensorBox k C D)
    [HasRightDual X.fst] [HasRightDual X.snd] :
    ε_ X Xᘁ = homMk (k := k) (X := Xᘁ ⊗ X) (Y := 𝟙_ _) (ε_ X.fst X.fstᘁ) (ε_ X.snd X.sndᘁ) := rfl

/-- Componentwise right rigid structure on `ExternalTensorBox k C D`. -/
instance instRightRigidCategory [RightRigidCategory C] [RightRigidCategory D] :
    RightRigidCategory (ExternalTensorBox k C D) where

/-- Componentwise left rigid structure on `ExternalTensorBox k C D`. -/
instance instLeftRigidCategory [LeftRigidCategory C] [LeftRigidCategory D] :
    LeftRigidCategory (ExternalTensorBox k C D) where

/-- Componentwise rigid structure on `ExternalTensorBox k C D`. -/
instance instRigidCategory [RigidCategory C] [RigidCategory D] :
    RigidCategory (ExternalTensorBox k C D) where

/-- The right adjoint mate of a pure tensor `f ⊗ₜ g` is `fᘁ ⊗ₜ gᘁ`. -/
@[simp, grind =]
theorem rightMate_tmul {X X' Y Y' : ExternalTensorBox k C D}
    (pX₁ : ExactPairing X.fst X'.fst) (pX₂ : ExactPairing X.snd X'.snd)
    (pY₁ : ExactPairing Y.fst Y'.fst) (pY₂ : ExactPairing Y.snd Y'.snd)
    (f : X.fst ⟶ Y.fst) (g : X.snd ⟶ Y.snd) :
    ExactPairing.rightMate (exactPairing pX₁ pX₂) (exactPairing pY₁ pY₂) (homMk f g) =
      homMk (k := k) (X := Y') (Y := X')
        (ExactPairing.rightMate pX₁ pY₁ f) (ExactPairing.rightMate pX₂ pY₂ g) := by
  let _ : ExactPairing X X' := exactPairing pX₁ pX₂
  let _ : ExactPairing Y Y' := exactPairing pY₁ pY₂
  refine ExactPairing.rightHom_ext (X := X) (Y := X') ?_
  rw [ExactPairing.rightMate_comp_evaluation]
  have hL : (homMk (k := k) (X := Y') (Y := X')
        (ExactPairing.rightMate pX₁ pY₁ f) (ExactPairing.rightMate pX₂ pY₂ g) ▷ X) ≫
      @ExactPairing.evaluation _ _ _ X X' (exactPairing pX₁ pX₂) =
      homMk (k := k) (X := Y' ⊗ X) (Y := 𝟙_ _)
        ((ExactPairing.rightMate pX₁ pY₁ f ▷ X.fst) ≫ ε_ X.fst X'.fst)
        ((ExactPairing.rightMate pX₂ pY₂ g ▷ X.snd) ≫ ε_ X.snd X'.snd) := by
    rw [whiskerRight_tmul]; rfl
  have hR : (Y' ◁ homMk (k := k) (X := X) (Y := Y) f g) ≫
      @ExactPairing.evaluation _ _ _ Y Y' (exactPairing pY₁ pY₂) =
      homMk (k := k) (X := Y' ⊗ X) (Y := 𝟙_ _)
        ((Y'.fst ◁ f) ≫ ε_ Y.fst Y'.fst)
        ((Y'.snd ◁ g) ≫ ε_ Y.snd Y'.snd) := by
    rw [whiskerLeft_tmul]; rfl
  rw [hR, hL, ExactPairing.rightMate_comp_evaluation, ExactPairing.rightMate_comp_evaluation]

/-- The right adjoint mate of a pure tensor `f ⊗ₜ g` with respect to ambient right duals is
`fᘁ ⊗ₜ gᘁ`. -/
@[simp, grind =]
theorem rightAdjointMate_tmul {X Y : ExternalTensorBox k C D}
    [HasRightDual X.fst] [HasRightDual X.snd] [HasRightDual Y.fst] [HasRightDual Y.snd]
    (f : X.fst ⟶ Y.fst) (g : X.snd ⟶ Y.snd) :
    ((homMk (k := k) (X := X) (Y := Y) f g)ᘁ : Yᘁ ⟶ Xᘁ) =
      homMk (k := k) (X := Yᘁ) (Y := Xᘁ) (fᘁ) (gᘁ) := by
  rw [TauCeti.rightAdjointMate_eq_rightMate, TauCeti.rightAdjointMate_eq_rightMate,
    TauCeti.rightAdjointMate_eq_rightMate]
  exact rightMate_tmul (X := X) (X' := Xᘁ) (Y := Y) (Y' := Yᘁ)
    HasRightDual.exact HasRightDual.exact HasRightDual.exact HasRightDual.exact f g

private lemma rightDualTensorIso_hom_box [RightRigidCategory C] [RightRigidCategory D]
    (X Y : ExternalTensorBox k C D) :
    (rightDualTensorIso X Y).hom =
      homMk (k := k) (X := (X ⊗ Y)ᘁ) (Y := Yᘁ ⊗ Xᘁ)
        (rightDualTensorIso X.fst Y.fst).hom (rightDualTensorIso X.snd Y.snd).hom := by
  have hform : ∀ {M : Type (max u₁ u₂)} [Category.{max v₁ v₂} M] [MonoidalCategory M] (A B : M)
      [HasRightDual A] [HasRightDual B],
      ε_ (A ⊗ B) (Bᘁ ⊗ Aᘁ) = (α_ Bᘁ Aᘁ (A ⊗ B)).hom ≫ Bᘁ ◁ (α_ Aᘁ A B).inv ≫
        Bᘁ ◁ (ε_ A Aᘁ ▷ B) ≫ Bᘁ ◁ (λ_ B).hom ≫ ε_ B Bᘁ := fun A B _ _ ↦ by
    rw [ExactPairing.tensor_evaluation]; monoidal
  have hev : ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) =
      homMk (k := k) (X := (Yᘁ ⊗ Xᘁ) ⊗ X ⊗ Y) (Y := 𝟙_ _)
        (ε_ (X.fst ⊗ Y.fst) (Y.fstᘁ ⊗ X.fstᘁ)) (ε_ (X.snd ⊗ Y.snd) (Y.sndᘁ ⊗ X.sndᘁ)) := by
    have hX := hform X Y
    have h1 : ε_ (X.fst ⊗ Y.fst) (Y.fstᘁ ⊗ X.fstᘁ) =
        (α_ Y.fstᘁ X.fstᘁ (X.fst ⊗ Y.fst)).hom ≫ Y.fstᘁ ◁ (α_ X.fstᘁ X.fst Y.fst).inv ≫
          Y.fstᘁ ◁ (ε_ X.fst X.fstᘁ ▷ Y.fst) ≫ Y.fstᘁ ◁ (λ_ Y.fst).hom ≫ ε_ Y.fst Y.fstᘁ := by
      rw [ExactPairing.tensor_evaluation]; monoidal
    have h2 : ε_ (X.snd ⊗ Y.snd) (Y.sndᘁ ⊗ X.sndᘁ) =
        (α_ Y.sndᘁ X.sndᘁ (X.snd ⊗ Y.snd)).hom ≫ Y.sndᘁ ◁ (α_ X.sndᘁ X.snd Y.snd).inv ≫
          Y.sndᘁ ◁ (ε_ X.snd X.sndᘁ ▷ Y.snd) ≫ Y.sndᘁ ◁ (λ_ Y.snd).hom ≫ ε_ Y.snd Y.sndᘁ := by
      rw [ExactPairing.tensor_evaluation]; monoidal
    rw [hX, h1, h2]
    simp only [associator_hom, associator_inv, evaluation_rightDual, leftUnitor_hom,
      whiskerRight_tmul, whiskerLeft_tmul, tmul_comp_tmul, rightDual_fst, rightDual_snd,
      tensorObj_fst, tensorObj_snd]
  refine ExactPairing.rightHom_ext (X := X ⊗ Y) (Y := Yᘁ ⊗ Xᘁ) ?_
  rw [TauCeti.rightDualTensorIso_hom_whiskerRight_evaluation, whiskerRight_tmul, hev,
    tmul_comp_tmul, evaluation_rightDual]
  exact congrArg₂ (homMk (k := k) (X := (X ⊗ Y)ᘁ ⊗ X ⊗ Y) (Y := 𝟙_ _))
    (TauCeti.rightDualTensorIso_hom_whiskerRight_evaluation X.fst Y.fst).symm
    (TauCeti.rightDualTensorIso_hom_whiskerRight_evaluation X.snd Y.snd).symm

private lemma rightDualTensorIso_inv_box [RightRigidCategory C] [RightRigidCategory D]
    (X Y : ExternalTensorBox k C D) :
    (rightDualTensorIso X Y).inv =
      homMk (k := k) (X := Yᘁ ⊗ Xᘁ) (Y := (X ⊗ Y)ᘁ)
        (rightDualTensorIso X.fst Y.fst).inv (rightDualTensorIso X.snd Y.snd).inv := by
  refine Iso.inv_ext ?_
  rw [rightDualTensorIso_hom_box, tmul_comp_tmul, Iso.hom_inv_id, Iso.hom_inv_id, id_def]

private lemma rightDualUnitIso_hom_box [RightRigidCategory C] [RightRigidCategory D] :
    (rightDualIso (RightRigidCategory.rightDual (𝟙_ (ExternalTensorBox k C D))).exact
      exactPairingUnit).hom =
    homMk (k := k) (X := (𝟙_ (ExternalTensorBox k C D))ᘁ) (Y := 𝟙_ (ExternalTensorBox k C D))
      (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).hom
      (rightDualIso (RightRigidCategory.rightDual (𝟙_ D)).exact exactPairingUnit).hom := by
  refine ExactPairing.rightHom_ext (X := 𝟙_ (ExternalTensorBox k C D))
    (Y := 𝟙_ (ExternalTensorBox k C D)) ?_
  rw [ExactPairing.rightDualIso_hom_whiskerRight_evaluation, whiskerRight_tmul,
    TauCeti.ExactPairing.unit_evaluation, rightUnitor_hom, tmul_comp_tmul]
  have h1 := ExactPairing.rightDualIso_hom_whiskerRight_evaluation
    (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
  have h2 := ExactPairing.rightDualIso_hom_whiskerRight_evaluation
    (RightRigidCategory.rightDual (𝟙_ D)).exact exactPairingUnit
  rw [TauCeti.ExactPairing.unit_evaluation] at h1 h2
  rw [evaluation_rightDual]
  exact congrArg₂ (homMk (k := k) (X := (𝟙_ _)ᘁ ⊗ 𝟙_ _) (Y := 𝟙_ _)) h1.symm h2.symm

private lemma rightDualUnitIso_inv_box [RightRigidCategory C] [RightRigidCategory D] :
    (rightDualIso (RightRigidCategory.rightDual (𝟙_ (ExternalTensorBox k C D))).exact
      exactPairingUnit).inv =
    homMk (k := k) (X := 𝟙_ (ExternalTensorBox k C D)) (Y := (𝟙_ (ExternalTensorBox k C D))ᘁ)
      (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).inv
      (rightDualIso (RightRigidCategory.rightDual (𝟙_ D)).exact exactPairingUnit).inv := by
  refine Iso.inv_ext ?_
  rw [rightDualUnitIso_hom_box, tmul_comp_tmul, Iso.hom_inv_id, Iso.hom_inv_id, id_def]

private lemma rightAdjointMate_add [RigidCategory C] [RigidCategory D]
    {X Y : ExternalTensorBox k C D} (a b : X ⟶ Y) : (a + b)ᘁ = aᘁ + bᘁ := by
  refine ExactPairing.rightHom_ext (X := X) (Y := Xᘁ) ?_
  rw [CategoryTheory.rightAdjointMate_comp_evaluation, MonoidalPreadditive.add_whiskerRight,
    Preadditive.add_comp, CategoryTheory.rightAdjointMate_comp_evaluation,
    CategoryTheory.rightAdjointMate_comp_evaluation, MonoidalPreadditive.whiskerLeft_add,
    Preadditive.add_comp]

/-- Componentwise pivotal structure on `ExternalTensorBox k C D`. -/
instance instPivotalCategory [RigidCategory C] [RigidCategory D]
    [TauCeti.PivotalCategory C] [TauCeti.PivotalCategory D] :
    TauCeti.PivotalCategory (ExternalTensorBox k C D) where
  pivotalIso := NatIso.ofComponents
    (fun X ↦ isoMk (Y := ((Xᘁ : ExternalTensorBox k C D)ᘁ))
      (TauCeti.pivotalIsoApp X.fst) (TauCeti.pivotalIsoApp X.snd))
    (fun {X Y} f ↦ by
      induction f using hom_inductionOn with
      | add a b ha hb =>
        change (a + b) ≫ _ = _ ≫ ((a + b)ᘁ)ᘁ
        rw [rightAdjointMate_add, rightAdjointMate_add, Preadditive.add_comp, Preadditive.comp_add]
        exact congrArg₂ (· + ·) ha hb
      | tmul a b =>
        change homMk (k := k) (X := X) (Y := Y) a b ≫
            homMk (k := k) (X := Y) (Y := ((Yᘁ : ExternalTensorBox k C D)ᘁ))
              (TauCeti.pivotalIsoApp Y.fst).hom (TauCeti.pivotalIsoApp Y.snd).hom =
          homMk (k := k) (X := X) (Y := ((Xᘁ : ExternalTensorBox k C D)ᘁ))
              (TauCeti.pivotalIsoApp X.fst).hom (TauCeti.pivotalIsoApp X.snd).hom ≫
            ((homMk (k := k) (X := X) (Y := Y) a b)ᘁ)ᘁ
        rw [rightAdjointMate_tmul, rightAdjointMate_tmul, tmul_comp_tmul, tmul_comp_tmul,
          TauCeti.pivotalIsoApp_hom_naturality, TauCeti.pivotalIsoApp_hom_naturality])
  pivotalIso_isMonoidal :=
    { unit := by
        rw [Functor.LaxMonoidal.id_ε, Category.id_comp,
          TauCeti.doubleRightDualFunctor_ε_eq_rightAdjointMate]
        let U : ExternalTensorBox k C D := 𝟙_ (ExternalTensorBox k C D)
        change homMk (k := k) (X := U) (Y := ((Uᘁ : ExternalTensorBox k C D)ᘁ))
            (TauCeti.pivotalIsoApp (𝟙_ C)).hom (TauCeti.pivotalIsoApp (𝟙_ D)).hom = _
        rw [TauCeti.pivotalIsoApp_unit_hom, TauCeti.pivotalIsoApp_unit_hom,
          TauCeti.doubleRightDualFunctor_ε_eq_rightAdjointMate,
          TauCeti.doubleRightDualFunctor_ε_eq_rightAdjointMate,
          rightDualUnitIso_inv_box, rightDualUnitIso_hom_box]
        have hmate :
            @rightAdjointMate (ExternalTensorBox k C D) _ _ _ _
              (RightRigidCategory.rightDual (Uᘁ)) (RightRigidCategory.rightDual U)
              (homMk (k := k) (X := Uᘁ) (Y := U)
                (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).hom
                (rightDualIso (RightRigidCategory.rightDual (𝟙_ D)).exact exactPairingUnit).hom) =
            homMk (k := k) (X := Uᘁ) (Y := ((Uᘁ : ExternalTensorBox k C D)ᘁ))
              (@rightAdjointMate C _ _ _ _
                (RightRigidCategory.rightDual _) (RightRigidCategory.rightDual (𝟙_ C))
                (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).hom)
              (@rightAdjointMate D _ _ _ _
                (RightRigidCategory.rightDual _) (RightRigidCategory.rightDual (𝟙_ D))
                (rightDualIso (RightRigidCategory.rightDual (𝟙_ D)).exact exactPairingUnit).hom) :=
          @rightAdjointMate_tmul k _ C _ _ _ D _ _ _ _ _ _ _ _ _ (Uᘁ) U
            (RightRigidCategory.rightDual _) (RightRigidCategory.rightDual _)
            (RightRigidCategory.rightDual (𝟙_ C)) (RightRigidCategory.rightDual (𝟙_ D)) _ _
        rw [hmate, tmul_comp_tmul]
      tensor X Y := by
        rw [Functor.LaxMonoidal.id_μ, Category.id_comp, TauCeti.doubleRightDualFunctor_μ]
        change homMk (k := k) (X := X ⊗ Y) (Y := (((X ⊗ Y)ᘁ : ExternalTensorBox k C D)ᘁ))
            (TauCeti.pivotalIsoApp (X.fst ⊗ Y.fst)).hom
            (TauCeti.pivotalIsoApp (X.snd ⊗ Y.snd)).hom =
          (homMk (k := k) (X := X) (Y := ((Xᘁ : ExternalTensorBox k C D)ᘁ))
              (TauCeti.pivotalIsoApp X.fst).hom (TauCeti.pivotalIsoApp X.snd).hom ⊗ₘ
            homMk (k := k) (X := Y) (Y := ((Yᘁ : ExternalTensorBox k C D)ᘁ))
              (TauCeti.pivotalIsoApp Y.fst).hom (TauCeti.pivotalIsoApp Y.snd).hom) ≫ _
        rw [TauCeti.pivotalIsoApp_tensor_hom, TauCeti.pivotalIsoApp_tensor_hom,
          TauCeti.doubleRightDualFunctor_μ, TauCeti.doubleRightDualFunctor_μ,
          rightDualTensorIso_inv_box, rightDualTensorIso_hom_box, rightAdjointMate_tmul,
          tensorHom_tmul, tmul_comp_tmul, tmul_comp_tmul]
        rfl }

@[simp, grind =]
theorem pivotalIsoApp_hom [RigidCategory C] [RigidCategory D]
    [TauCeti.PivotalCategory C] [TauCeti.PivotalCategory D] (X : ExternalTensorBox k C D) :
    (TauCeti.pivotalIsoApp X).hom =
      homMk (k := k) (X := X) (Y := ((Xᘁ : ExternalTensorBox k C D)ᘁ))
        (TauCeti.pivotalIsoApp X.fst).hom (TauCeti.pivotalIsoApp X.snd).hom := by
  rw [← TauCeti.pivotalIso_hom_app]; rfl

@[simp, grind =]
theorem pivotalIsoApp_inv [RigidCategory C] [RigidCategory D]
    [TauCeti.PivotalCategory C] [TauCeti.PivotalCategory D] (X : ExternalTensorBox k C D) :
    (TauCeti.pivotalIsoApp X).inv =
      homMk (k := k) (X := ((Xᘁ : ExternalTensorBox k C D)ᘁ)) (Y := X)
        (TauCeti.pivotalIsoApp X.fst).inv (TauCeti.pivotalIsoApp X.snd).inv := by
  rw [← TauCeti.pivotalIso_inv_app]; rfl

/-- In `ExternalTensorBox k C D`, the left trace of a pure tensor `f ⊗ₜ g` is the pure tensor of
the left traces `leftTrace f ⊗ₜ leftTrace g`. -/
@[simp, grind =]
theorem leftTrace_tmul [RigidCategory C] [RigidCategory D]
    [TauCeti.PivotalCategory C] [TauCeti.PivotalCategory D]
    {X : ExternalTensorBox k C D} (f : X.fst ⟶ X.fst) (g : X.snd ⟶ X.snd) :
    TauCeti.leftTrace (homMk (k := k) (X := X) (Y := X) f g) =
      homMk (k := k) (X := 𝟙_ (ExternalTensorBox k C D)) (Y := 𝟙_ (ExternalTensorBox k C D))
        (TauCeti.leftTrace f) (TauCeti.leftTrace g) := by
  rw [TauCeti.leftTrace_eq_pivotalIsoApp, TauCeti.leftTrace_eq_pivotalIsoApp,
    TauCeti.leftTrace_eq_pivotalIsoApp]
  simp only [coevaluation_rightDual, pivotalIsoApp_inv, whiskerLeft_tmul, evaluation_rightDual,
    tmul_comp_tmul]
  rfl

/-- In `ExternalTensorBox k C D`, the right trace of a pure tensor `f ⊗ₜ g` is the pure tensor of
the right traces `rightTrace f ⊗ₜ rightTrace g`. -/
@[simp, grind =]
theorem rightTrace_tmul [RigidCategory C] [RigidCategory D]
    [TauCeti.PivotalCategory C] [TauCeti.PivotalCategory D]
    {X : ExternalTensorBox k C D} (f : X.fst ⟶ X.fst) (g : X.snd ⟶ X.snd) :
    TauCeti.rightTrace (homMk (k := k) (X := X) (Y := X) f g) =
      homMk (k := k) (X := 𝟙_ (ExternalTensorBox k C D)) (Y := 𝟙_ (ExternalTensorBox k C D))
        (TauCeti.rightTrace f) (TauCeti.rightTrace g) := by
  rw [TauCeti.rightTrace_eq_pivotalIsoApp, TauCeti.rightTrace_eq_pivotalIsoApp,
    TauCeti.rightTrace_eq_pivotalIsoApp]
  simp only [coevaluation_rightDual, pivotalIsoApp_hom, whiskerRight_tmul, evaluation_rightDual,
    tmul_comp_tmul]
  rfl

/-- Componentwise spherical structure on `ExternalTensorBox k C D`. -/
instance instSphericalCategory [RigidCategory C] [RigidCategory D]
    [TauCeti.PivotalCategory C] [TauCeti.PivotalCategory D]
    [TauCeti.SphericalCategory C] [TauCeti.SphericalCategory D] :
    TauCeti.SphericalCategory (ExternalTensorBox k C D) where
  leftTrace_eq_rightTrace {X} f := by
    induction f using hom_inductionOn with
    | add a b ha hb => rw [TauCeti.leftTrace_add, TauCeti.rightTrace_add, ha, hb]
    | tmul a b =>
      rw [leftTrace_tmul, rightTrace_tmul, TauCeti.SphericalCategory.leftTrace_eq_rightTrace a,
        TauCeti.SphericalCategory.leftTrace_eq_rightTrace b]

/-- In a spherical external tensor box, the trace of `f ⊗ₜ g` is `trace f ⊗ₜ trace g`. -/
@[simp, grind =]
theorem trace_tmul [RigidCategory C] [RigidCategory D]
    [TauCeti.PivotalCategory C] [TauCeti.PivotalCategory D]
    [TauCeti.SphericalCategory C] [TauCeti.SphericalCategory D]
    {X : ExternalTensorBox k C D} (f : X.fst ⟶ X.fst) (g : X.snd ⟶ X.snd) :
    TauCeti.trace (homMk (k := k) (X := X) (Y := X) f g) =
      homMk (k := k) (X := 𝟙_ (ExternalTensorBox k C D)) (Y := 𝟙_ (ExternalTensorBox k C D))
        (TauCeti.trace f) (TauCeti.trace g) := by
  rw [TauCeti.trace_eq_leftTrace, TauCeti.trace_eq_leftTrace, TauCeti.trace_eq_leftTrace]
  exact leftTrace_tmul f g

/-- The categorical Hopf link on `ExternalTensorBox k C D` multiplies componentwise as a pure
tensor `hopfLink X₁ X₂ ⊗ₜ hopfLink Y₁ Y₂`. -/
@[simp, grind =]
theorem hopfLink_eq_tmul [BraidedCategory C] [BraidedCategory D]
    [RigidCategory C] [RigidCategory D]
    [TauCeti.PivotalCategory C] [TauCeti.PivotalCategory D]
    [TauCeti.SphericalCategory C] [TauCeti.SphericalCategory D]
    (X₁ X₂ : C) (Y₁ Y₂ : D) :
    hopfLink (⟨X₁, Y₁⟩ : ExternalTensorBox k C D) ⟨X₂, Y₂⟩ =
      homMk (k := k) (X := 𝟙_ (ExternalTensorBox k C D)) (Y := 𝟙_ (ExternalTensorBox k C D))
        (hopfLink X₁ X₂) (hopfLink Y₁ Y₂) := by
  rw [hopfLink_def, hopfLink_def, hopfLink_def, braiding_hom, braiding_hom, tmul_comp_tmul,
    trace_tmul]

end Rigid

section BalancedRibbon

variable {k : Type w} [CommRing k]
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
variable [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D]

/-- Componentwise balanced structure on `ExternalTensorBox k C D`. -/
instance instBalancedCategory [TauCeti.BalancedCategory C] [TauCeti.BalancedCategory D] :
    TauCeti.BalancedCategory (ExternalTensorBox k C D) where
  twist := NatIso.ofComponents
    (fun X ↦ isoMk (TauCeti.BalancedCategory.twist.app X.fst)
      (TauCeti.BalancedCategory.twist.app X.snd))
    (fun {X Y} f ↦ by
      induction f using hom_inductionOn with
      | add a b ha hb =>
        change (a + b) ≫ _ = _ ≫ (a + b)
        rw [Preadditive.add_comp, Preadditive.comp_add]
        exact congrArg₂ (· + ·) ha hb
      | tmul a b =>
        change homMk a b ≫ (isoMk _ _).hom = (isoMk _ _).hom ≫ homMk a b
        simp only [isoMk_hom, tmul_comp_tmul]
        exact congrArg₂ (homMk (k := k) (X := X) (Y := Y))
          (TauCeti.BalancedCategory.twist.hom.naturality a)
          (TauCeti.BalancedCategory.twist.hom.naturality b))
  twist_tensor X Y := by
    change homMk (k := k) (X := X ⊗ Y) (Y := X ⊗ Y)
        (TauCeti.BalancedCategory.twist.hom.app (X.fst ⊗ Y.fst))
        (TauCeti.BalancedCategory.twist.hom.app (X.snd ⊗ Y.snd)) =
      (homMk (TauCeti.BalancedCategory.twist.hom.app X.fst)
          (TauCeti.BalancedCategory.twist.hom.app X.snd) ⊗ₘ
        homMk (TauCeti.BalancedCategory.twist.hom.app Y.fst)
          (TauCeti.BalancedCategory.twist.hom.app Y.snd)) ≫
        (β_ X Y).hom ≫ (β_ Y X).hom
    rw [tensorHom_tmul, braiding_hom, braiding_hom, tmul_comp_tmul, tmul_comp_tmul]
    exact congrArg₂ (homMk (k := k) (X := X ⊗ Y) (Y := X ⊗ Y))
      (TauCeti.BalancedCategory.twist_tensor X.fst Y.fst)
      (TauCeti.BalancedCategory.twist_tensor X.snd Y.snd)

@[simp, grind =]
theorem twist_hom_app [TauCeti.BalancedCategory C] [TauCeti.BalancedCategory D]
    (X : ExternalTensorBox k C D) :
    (TauCeti.BalancedCategory.twist (C := ExternalTensorBox k C D)).hom.app X =
      homMk (k := k) (X := X) (Y := X)
        (TauCeti.BalancedCategory.twist.hom.app X.fst)
        (TauCeti.BalancedCategory.twist.hom.app X.snd) := rfl

@[simp, grind =]
theorem twist_inv_app [TauCeti.BalancedCategory C] [TauCeti.BalancedCategory D]
    (X : ExternalTensorBox k C D) :
    (TauCeti.BalancedCategory.twist (C := ExternalTensorBox k C D)).inv.app X =
      homMk (k := k) (X := X) (Y := X)
        (TauCeti.BalancedCategory.twist.inv.app X.fst)
        (TauCeti.BalancedCategory.twist.inv.app X.snd) := rfl

/-- Componentwise ribbon structure on `ExternalTensorBox k C D`. -/
instance instRibbonCategory [RigidCategory C] [RigidCategory D]
    [TauCeti.BalancedCategory C] [TauCeti.BalancedCategory D]
    [TauCeti.RibbonCategory C] [TauCeti.RibbonCategory D] :
    TauCeti.RibbonCategory (ExternalTensorBox k C D) where
  twist_rightDual X := by
    rw [twist_hom_app, twist_hom_app, rightAdjointMate_tmul]
    exact congrArg₂ (homMk (k := k) (X := Xᘁ) (Y := Xᘁ))
      (TauCeti.RibbonCategory.twist_rightDual X.fst)
      (TauCeti.RibbonCategory.twist_rightDual X.snd)

end BalancedRibbon

end ExternalTensorBox

/-! ### Bilinear Tensor Product Functor out of `ExternalTensorBox` -/

section ExternalBoxTensorFunctor

variable {k : Type w} [CommRing k]
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
variable {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear k E]
variable [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]

/-- Morphism map of `externalBoxTensorFunctor F₁ F₂` as a `k`-linear map out of the morphism
tensor product `(X.fst ⟶ Y.fst) ⊗[k] (X.snd ⟶ Y.snd)`. -/
def externalBoxTensorMap (F₁ : C ⥤ E) (F₂ : D ⥤ E)
    [F₁.Additive] [Functor.Linear k F₁] [F₂.Additive] [Functor.Linear k F₂]
    (X Y : ExternalTensorBox k C D) :
    (X ⟶ Y) →ₗ[k] (F₁.obj X.fst ⊗ F₂.obj X.snd ⟶ F₁.obj Y.fst ⊗ F₂.obj Y.snd) :=
  TensorProduct.lift <| LinearMap.mk₂ k
    (fun (f : X.fst ⟶ Y.fst) (g : X.snd ⟶ Y.snd) ↦ F₁.map f ⊗ₘ F₂.map g)
    (fun f₁ f₂ g ↦ by rw [F₁.map_add, MonoidalPreadditive.add_tensor])
    (fun r f g ↦ by rw [F₁.map_smul, smul_tensorHom])
    (fun f g₁ g₂ ↦ by rw [F₂.map_add, MonoidalPreadditive.tensor_add])
    (fun r f g ↦ by rw [F₂.map_smul, tensorHom_smul])

@[simp, grind =]
theorem externalBoxTensorMap_tmul (F₁ : C ⥤ E) (F₂ : D ⥤ E)
    [F₁.Additive] [Functor.Linear k F₁] [F₂.Additive] [Functor.Linear k F₂]
    {X Y : ExternalTensorBox k C D} (f : X.fst ⟶ Y.fst) (g : X.snd ⟶ Y.snd) :
    externalBoxTensorMap (k := k) F₁ F₂ X Y (ExternalTensorBox.homMk f g) =
      F₁.map f ⊗ₘ F₂.map g := rfl

/-- The bilinear tensor product functor `ExternalTensorBox k C D ⥤ E` induced by two `k`-linear
additive functors `F₁ : C ⥤ E` and `F₂ : D ⥤ E`, sending `⟨X, Y⟩ ↦ F₁.obj X ⊗ F₂.obj Y` and
`f ⊗ₜ g ↦ F₁.map f ⊗ₘ F₂.map g`. -/
def externalBoxTensorFunctor (F₁ : C ⥤ E) (F₂ : D ⥤ E)
    [F₁.Additive] [Functor.Linear k F₁] [F₂.Additive] [Functor.Linear k F₂] :
    ExternalTensorBox k C D ⥤ E where
  obj X := F₁.obj X.fst ⊗ F₂.obj X.snd
  map {X Y} u := externalBoxTensorMap (k := k) F₁ F₂ X Y u
  map_id X := by
    rw [ExternalTensorBox.id_def, externalBoxTensorMap_tmul, F₁.map_id, F₂.map_id, id_tensorHom_id]
  map_comp {X Y Z} u v := by
    induction u using ExternalTensorBox.hom_inductionOn with
    | add a b ha hb =>
      rw [Preadditive.add_comp, map_add, map_add, Preadditive.add_comp, ha, hb]
    | tmul f₁ g₁ =>
      induction v using ExternalTensorBox.hom_inductionOn with
      | add a b ha hb =>
        rw [Preadditive.comp_add, map_add, map_add, Preadditive.comp_add, ha, hb]
      | tmul f₂ g₂ =>
        rw [ExternalTensorBox.tmul_comp_tmul, externalBoxTensorMap_tmul,
          externalBoxTensorMap_tmul, externalBoxTensorMap_tmul, F₁.map_comp, F₂.map_comp,
          tensorHom_comp_tensorHom]

@[simp, grind =]
theorem externalBoxTensorFunctor_obj (F₁ : C ⥤ E) (F₂ : D ⥤ E)
    [F₁.Additive] [Functor.Linear k F₁] [F₂.Additive] [Functor.Linear k F₂]
    (X : ExternalTensorBox k C D) :
    (externalBoxTensorFunctor (k := k) F₁ F₂).obj X = F₁.obj X.fst ⊗ F₂.obj X.snd := rfl

@[simp, grind =]
theorem externalBoxTensorFunctor_map_tmul (F₁ : C ⥤ E) (F₂ : D ⥤ E)
    [F₁.Additive] [Functor.Linear k F₁] [F₂.Additive] [Functor.Linear k F₂]
    {X Y : ExternalTensorBox k C D} (f : X.fst ⟶ Y.fst) (g : X.snd ⟶ Y.snd) :
    (externalBoxTensorFunctor (k := k) F₁ F₂).map
        (ExternalTensorBox.homMk (k := k) (X := X) (Y := Y) f g) =
      F₁.map f ⊗ₘ F₂.map g := rfl

/-- `externalBoxTensorFunctor F₁ F₂` is additive. -/
instance instAdditiveExternalBoxTensorFunctor (F₁ : C ⥤ E) (F₂ : D ⥤ E)
    [F₁.Additive] [Functor.Linear k F₁] [F₂.Additive] [Functor.Linear k F₂] :
    (externalBoxTensorFunctor (k := k) F₁ F₂).Additive where
  map_add {_ _ f g} := map_add (externalBoxTensorMap (k := k) F₁ F₂ _ _) f g

/-- `externalBoxTensorFunctor F₁ F₂` is `k`-linear. -/
instance instLinearExternalBoxTensorFunctor (F₁ : C ⥤ E) (F₂ : D ⥤ E)
    [F₁.Additive] [Functor.Linear k F₁] [F₂.Additive] [Functor.Linear k F₂] :
    (externalBoxTensorFunctor (k := k) F₁ F₂).Linear k where
  map_smul f r := map_smul (externalBoxTensorMap (k := k) F₁ F₂ _ _) r f

section MonoidalLift

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
variable [BraidedCategory E]

/-- The strong monoidal structure data on `externalBoxTensorFunctor F₁ F₂` when `E` is braided
and `F₁`, `F₂` are strong monoidal functors. -/
def externalBoxTensorFunctorCoreMonoidal (F₁ : C ⥤ E) (F₂ : D ⥤ E)
    [F₁.Additive] [Functor.Linear k F₁] [F₂.Additive] [Functor.Linear k F₂]
    [F₁.Monoidal] [F₂.Monoidal] :
    (externalBoxTensorFunctor (k := k) F₁ F₂).CoreMonoidal where
  εIso := (λ_ (𝟙_ E)).symm ≪≫ tensorIso (Functor.Monoidal.εIso F₁) (Functor.Monoidal.εIso F₂)
  μIso X Y :=
    { hom := tensorμ (F₁.obj X.fst) (F₂.obj X.snd) (F₁.obj Y.fst) (F₂.obj Y.snd) ≫
        (Functor.LaxMonoidal.μ F₁ X.fst Y.fst ⊗ₘ Functor.LaxMonoidal.μ F₂ X.snd Y.snd)
      inv := (Functor.OplaxMonoidal.δ F₁ X.fst Y.fst ⊗ₘ Functor.OplaxMonoidal.δ F₂ X.snd Y.snd) ≫
        tensorδ (F₁.obj X.fst) (F₂.obj X.snd) (F₁.obj Y.fst) (F₂.obj Y.snd)
      hom_inv_id := by
        change (tensorμ (F₁.obj X.fst) (F₂.obj X.snd) (F₁.obj Y.fst) (F₂.obj Y.snd) ≫
            (Functor.LaxMonoidal.μ F₁ X.fst Y.fst ⊗ₘ Functor.LaxMonoidal.μ F₂ X.snd Y.snd)) ≫
          ((Functor.OplaxMonoidal.δ F₁ X.fst Y.fst ⊗ₘ Functor.OplaxMonoidal.δ F₂ X.snd Y.snd) ≫
            tensorδ (F₁.obj X.fst) (F₂.obj X.snd) (F₁.obj Y.fst) (F₂.obj Y.snd)) =
          𝟙 ((F₁.obj X.fst ⊗ F₂.obj X.snd) ⊗ F₁.obj Y.fst ⊗ F₂.obj Y.snd)
        rw [Category.assoc, ← Category.assoc (Functor.LaxMonoidal.μ F₁ X.fst Y.fst ⊗ₘ _),
          tensorHom_comp_tensorHom, Functor.Monoidal.μ_δ, Functor.Monoidal.μ_δ,
          id_tensorHom_id, Category.id_comp, tensorμ_tensorδ]
      inv_hom_id := by
        change ((Functor.OplaxMonoidal.δ F₁ X.fst Y.fst ⊗ₘ Functor.OplaxMonoidal.δ F₂ X.snd Y.snd) ≫
            tensorδ (F₁.obj X.fst) (F₂.obj X.snd) (F₁.obj Y.fst) (F₂.obj Y.snd)) ≫
          (tensorμ (F₁.obj X.fst) (F₂.obj X.snd) (F₁.obj Y.fst) (F₂.obj Y.snd) ≫
            (Functor.LaxMonoidal.μ F₁ X.fst Y.fst ⊗ₘ Functor.LaxMonoidal.μ F₂ X.snd Y.snd)) =
          𝟙 (F₁.obj (X.fst ⊗ Y.fst) ⊗ F₂.obj (X.snd ⊗ Y.snd))
        rw [Category.assoc, tensorδ_tensorμ_assoc, tensorHom_comp_tensorHom,
          Functor.Monoidal.δ_μ, Functor.Monoidal.δ_μ, id_tensorHom_id] }
  μIso_hom_natural_left {X Y} u Z := by
    let m (A B : ExternalTensorBox k C D) :
        (externalBoxTensorFunctor (k := k) F₁ F₂).obj A ⊗
          (externalBoxTensorFunctor (k := k) F₁ F₂).obj B ⟶
            (externalBoxTensorFunctor (k := k) F₁ F₂).obj (A ⊗ B) :=
      tensorμ (F₁.obj A.fst) (F₂.obj A.snd) (F₁.obj B.fst) (F₂.obj B.snd) ≫
        (Functor.LaxMonoidal.μ F₁ A.fst B.fst ⊗ₘ Functor.LaxMonoidal.μ F₂ A.snd B.snd)
    change ((externalBoxTensorFunctor (k := k) F₁ F₂).map u ▷
        (externalBoxTensorFunctor (k := k) F₁ F₂).obj Z) ≫ m Y Z =
      m X Z ≫ (externalBoxTensorFunctor (k := k) F₁ F₂).map (u ▷ Z)
    induction u using ExternalTensorBox.hom_inductionOn with
    | add a b ha hb =>
      rw [Functor.map_add, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
        MonoidalPreadditive.add_whiskerRight, Functor.map_add, Preadditive.comp_add, ha, hb]
    | tmul f g =>
      rw [ExternalTensorBox.whiskerRight_tmul]
      change ((F₁.map f ⊗ₘ F₂.map g) ▷ (F₁.obj Z.fst ⊗ F₂.obj Z.snd)) ≫
        (tensorμ (F₁.obj Y.fst) (F₂.obj Y.snd) (F₁.obj Z.fst) (F₂.obj Z.snd) ≫
          (Functor.LaxMonoidal.μ F₁ Y.fst Z.fst ⊗ₘ Functor.LaxMonoidal.μ F₂ Y.snd Z.snd)) =
        (tensorμ (F₁.obj X.fst) (F₂.obj X.snd) (F₁.obj Z.fst) (F₂.obj Z.snd) ≫
          (Functor.LaxMonoidal.μ F₁ X.fst Z.fst ⊗ₘ Functor.LaxMonoidal.μ F₂ X.snd Z.snd)) ≫
        (F₁.map (f ▷ Z.fst) ⊗ₘ F₂.map (g ▷ Z.snd))
      rw [tensorμ_natural_left_assoc, Category.assoc, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom, Functor.LaxMonoidal.μ_natural_left,
        Functor.LaxMonoidal.μ_natural_left]
  μIso_hom_natural_right {X Y} Z u := by
    let m (A B : ExternalTensorBox k C D) :
        (externalBoxTensorFunctor (k := k) F₁ F₂).obj A ⊗
          (externalBoxTensorFunctor (k := k) F₁ F₂).obj B ⟶
            (externalBoxTensorFunctor (k := k) F₁ F₂).obj (A ⊗ B) :=
      tensorμ (F₁.obj A.fst) (F₂.obj A.snd) (F₁.obj B.fst) (F₂.obj B.snd) ≫
        (Functor.LaxMonoidal.μ F₁ A.fst B.fst ⊗ₘ Functor.LaxMonoidal.μ F₂ A.snd B.snd)
    change ((externalBoxTensorFunctor (k := k) F₁ F₂).obj Z ◁
        (externalBoxTensorFunctor (k := k) F₁ F₂).map u) ≫ m Z Y =
      m Z X ≫ (externalBoxTensorFunctor (k := k) F₁ F₂).map (Z ◁ u)
    induction u using ExternalTensorBox.hom_inductionOn with
    | add a b ha hb =>
      rw [Functor.map_add, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
        MonoidalPreadditive.whiskerLeft_add, Functor.map_add, Preadditive.comp_add, ha, hb]
    | tmul f g =>
      rw [ExternalTensorBox.whiskerLeft_tmul]
      change ((F₁.obj Z.fst ⊗ F₂.obj Z.snd) ◁ (F₁.map f ⊗ₘ F₂.map g)) ≫
        (tensorμ (F₁.obj Z.fst) (F₂.obj Z.snd) (F₁.obj Y.fst) (F₂.obj Y.snd) ≫
          (Functor.LaxMonoidal.μ F₁ Z.fst Y.fst ⊗ₘ Functor.LaxMonoidal.μ F₂ Z.snd Y.snd)) =
        (tensorμ (F₁.obj Z.fst) (F₂.obj Z.snd) (F₁.obj X.fst) (F₂.obj X.snd) ≫
          (Functor.LaxMonoidal.μ F₁ Z.fst X.fst ⊗ₘ Functor.LaxMonoidal.μ F₂ Z.snd X.snd)) ≫
        (F₁.map (Z.fst ◁ f) ⊗ₘ F₂.map (Z.snd ◁ g))
      rw [tensorμ_natural_right_assoc, Category.assoc, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom, Functor.LaxMonoidal.μ_natural_right,
        Functor.LaxMonoidal.μ_natural_right]
  associativity X Y Z := by
    change ((tensorμ (F₁.obj X.fst) (F₂.obj X.snd) (F₁.obj Y.fst) (F₂.obj Y.snd) ≫
        (Functor.LaxMonoidal.μ F₁ X.fst Y.fst ⊗ₘ Functor.LaxMonoidal.μ F₂ X.snd Y.snd)) ▷
          (F₁.obj Z.fst ⊗ F₂.obj Z.snd)) ≫
      (tensorμ (F₁.obj (X.fst ⊗ Y.fst)) (F₂.obj (X.snd ⊗ Y.snd)) (F₁.obj Z.fst) (F₂.obj Z.snd) ≫
        (Functor.LaxMonoidal.μ F₁ (X.fst ⊗ Y.fst) Z.fst ⊗ₘ
          Functor.LaxMonoidal.μ F₂ (X.snd ⊗ Y.snd) Z.snd)) ≫
      (F₁.map (α_ X.fst Y.fst Z.fst).hom ⊗ₘ F₂.map (α_ X.snd Y.snd Z.snd).hom) =
      (α_ (F₁.obj X.fst ⊗ F₂.obj X.snd) (F₁.obj Y.fst ⊗ F₂.obj Y.snd)
        (F₁.obj Z.fst ⊗ F₂.obj Z.snd)).hom ≫
      ((F₁.obj X.fst ⊗ F₂.obj X.snd) ◁
        (tensorμ (F₁.obj Y.fst) (F₂.obj Y.snd) (F₁.obj Z.fst) (F₂.obj Z.snd) ≫
          (Functor.LaxMonoidal.μ F₁ Y.fst Z.fst ⊗ₘ Functor.LaxMonoidal.μ F₂ Y.snd Z.snd))) ≫
      tensorμ (F₁.obj X.fst) (F₂.obj X.snd)
        (F₁.obj (Y.fst ⊗ Z.fst)) (F₂.obj (Y.snd ⊗ Z.snd)) ≫
      (Functor.LaxMonoidal.μ F₁ X.fst (Y.fst ⊗ Z.fst) ⊗ₘ
        Functor.LaxMonoidal.μ F₂ X.snd (Y.snd ⊗ Z.snd))
    rw [comp_whiskerRight_assoc, MonoidalCategory.whiskerLeft_comp_assoc]
    calc
      (tensorμ (F₁.obj X.fst) (F₂.obj X.snd) (F₁.obj Y.fst) (F₂.obj Y.snd) ▷
          (F₁.obj Z.fst ⊗ F₂.obj Z.snd)) ≫
        ((Functor.LaxMonoidal.μ F₁ X.fst Y.fst ⊗ₘ Functor.LaxMonoidal.μ F₂ X.snd Y.snd) ▷
          (F₁.obj Z.fst ⊗ F₂.obj Z.snd)) ≫
        (tensorμ (F₁.obj (X.fst ⊗ Y.fst)) (F₂.obj (X.snd ⊗ Y.snd)) (F₁.obj Z.fst) (F₂.obj Z.snd) ≫
          (Functor.LaxMonoidal.μ F₁ (X.fst ⊗ Y.fst) Z.fst ⊗ₘ
            Functor.LaxMonoidal.μ F₂ (X.snd ⊗ Y.snd) Z.snd)) ≫
        (F₁.map (α_ X.fst Y.fst Z.fst).hom ⊗ₘ F₂.map (α_ X.snd Y.snd Z.snd).hom)
        = (tensorμ (F₁.obj X.fst) (F₂.obj X.snd) (F₁.obj Y.fst) (F₂.obj Y.snd) ▷
            (F₁.obj Z.fst ⊗ F₂.obj Z.snd)) ≫
          tensorμ (F₁.obj X.fst ⊗ F₁.obj Y.fst) (F₂.obj X.snd ⊗ F₂.obj Y.snd)
            (F₁.obj Z.fst) (F₂.obj Z.snd) ≫
          ((Functor.LaxMonoidal.μ F₁ X.fst Y.fst ▷ F₁.obj Z.fst ≫
              Functor.LaxMonoidal.μ F₁ (X.fst ⊗ Y.fst) Z.fst ≫
              F₁.map (α_ X.fst Y.fst Z.fst).hom) ⊗ₘ
            (Functor.LaxMonoidal.μ F₂ X.snd Y.snd ▷ F₂.obj Z.snd ≫
              Functor.LaxMonoidal.μ F₂ (X.snd ⊗ Y.snd) Z.snd ≫
              F₂.map (α_ X.snd Y.snd Z.snd).hom)) := by
          simp only [Category.assoc]
          rw [tensorμ_natural_left_assoc]
          simp only [tensorHom_comp_tensorHom]
      _ = (tensorμ (F₁.obj X.fst) (F₂.obj X.snd) (F₁.obj Y.fst) (F₂.obj Y.snd) ▷
            (F₁.obj Z.fst ⊗ F₂.obj Z.snd)) ≫
          tensorμ (F₁.obj X.fst ⊗ F₁.obj Y.fst) (F₂.obj X.snd ⊗ F₂.obj Y.snd)
            (F₁.obj Z.fst) (F₂.obj Z.snd) ≫
          ((α_ (F₁.obj X.fst) (F₁.obj Y.fst) (F₁.obj Z.fst)).hom ⊗ₘ
            (α_ (F₂.obj X.snd) (F₂.obj Y.snd) (F₂.obj Z.snd)).hom) ≫
          ((F₁.obj X.fst ◁ Functor.LaxMonoidal.μ F₁ Y.fst Z.fst ≫
              Functor.LaxMonoidal.μ F₁ X.fst (Y.fst ⊗ Z.fst)) ⊗ₘ
            (F₂.obj X.snd ◁ Functor.LaxMonoidal.μ F₂ Y.snd Z.snd ≫
              Functor.LaxMonoidal.μ F₂ X.snd (Y.snd ⊗ Z.snd))) := by
          simp only [Functor.LaxMonoidal.associativity, ← tensorHom_comp_tensorHom]
      _ = (α_ (F₁.obj X.fst ⊗ F₂.obj X.snd) (F₁.obj Y.fst ⊗ F₂.obj Y.snd)
            (F₁.obj Z.fst ⊗ F₂.obj Z.snd)).hom ≫
          ((F₁.obj X.fst ⊗ F₂.obj X.snd) ◁
            tensorμ (F₁.obj Y.fst) (F₂.obj Y.snd) (F₁.obj Z.fst) (F₂.obj Z.snd)) ≫
          tensorμ (F₁.obj X.fst) (F₂.obj X.snd)
            (F₁.obj Y.fst ⊗ F₁.obj Z.fst) (F₂.obj Y.snd ⊗ F₂.obj Z.snd) ≫
          ((F₁.obj X.fst ◁ Functor.LaxMonoidal.μ F₁ Y.fst Z.fst ⊗ₘ
              F₂.obj X.snd ◁ Functor.LaxMonoidal.μ F₂ Y.snd Z.snd) ≫
            (Functor.LaxMonoidal.μ F₁ X.fst (Y.fst ⊗ Z.fst) ⊗ₘ
              Functor.LaxMonoidal.μ F₂ X.snd (Y.snd ⊗ Z.snd))) := by
          rw [tensor_associativity_assoc, ← tensorHom_comp_tensorHom]
      _ = _ := by
          rw [← tensorμ_natural_right_assoc]
  left_unitality X := by
    change (λ_ (F₁.obj X.fst ⊗ F₂.obj X.snd)).hom =
      (((λ_ (𝟙_ E)).inv ≫ (Functor.LaxMonoidal.ε F₁ ⊗ₘ Functor.LaxMonoidal.ε F₂)) ▷
          (F₁.obj X.fst ⊗ F₂.obj X.snd)) ≫
        (tensorμ (F₁.obj (𝟙_ C)) (F₂.obj (𝟙_ D)) (F₁.obj X.fst) (F₂.obj X.snd) ≫
          (Functor.LaxMonoidal.μ F₁ (𝟙_ C) X.fst ⊗ₘ Functor.LaxMonoidal.μ F₂ (𝟙_ D) X.snd)) ≫
        (F₁.map (λ_ X.fst).hom ⊗ₘ F₂.map (λ_ X.snd).hom)
    rw [comp_whiskerRight_assoc, Category.assoc, tensorμ_natural_left_assoc,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    have h1 := Functor.LaxMonoidal.left_unitality F₁ X.fst
    have h2 := Functor.LaxMonoidal.left_unitality F₂ X.snd
    rw [← h1, ← h2]
    exact tensor_left_unitality (F₁.obj X.fst) (F₂.obj X.snd)
  right_unitality X := by
    change (ρ_ (F₁.obj X.fst ⊗ F₂.obj X.snd)).hom =
      ((F₁.obj X.fst ⊗ F₂.obj X.snd) ◁
          ((λ_ (𝟙_ E)).inv ≫ (Functor.LaxMonoidal.ε F₁ ⊗ₘ Functor.LaxMonoidal.ε F₂))) ≫
        (tensorμ (F₁.obj X.fst) (F₂.obj X.snd) (F₁.obj (𝟙_ C)) (F₂.obj (𝟙_ D)) ≫
          (Functor.LaxMonoidal.μ F₁ X.fst (𝟙_ C) ⊗ₘ Functor.LaxMonoidal.μ F₂ X.snd (𝟙_ D))) ≫
        (F₁.map (ρ_ X.fst).hom ⊗ₘ F₂.map (ρ_ X.snd).hom)
    rw [MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, tensorμ_natural_right_assoc,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    have h1 := Functor.LaxMonoidal.right_unitality F₁ X.fst
    have h2 := Functor.LaxMonoidal.right_unitality F₂ X.snd
    rw [← h1, ← h2]
    exact tensor_right_unitality (F₁.obj X.fst) (F₂.obj X.snd)

/-- Strong monoidal structure on `externalBoxTensorFunctor F₁ F₂` for strong monoidal functors
`F₁ : C ⥤ E`, `F₂ : D ⥤ E` into a braided monoidal `k`-linear category `E`. -/
instance instMonoidalExternalBoxTensorFunctor (F₁ : C ⥤ E) (F₂ : D ⥤ E)
    [F₁.Additive] [Functor.Linear k F₁] [F₂.Additive] [Functor.Linear k F₂]
    [F₁.Monoidal] [F₂.Monoidal] :
    (externalBoxTensorFunctor (k := k) F₁ F₂).Monoidal :=
  (externalBoxTensorFunctorCoreMonoidal (k := k) F₁ F₂).toMonoidal

/-- Evaluation of the tensorator `μ` of `externalBoxTensorFunctor F₁ F₂`. -/
@[simp]
theorem externalBoxTensorFunctor_μ (F₁ : C ⥤ E) (F₂ : D ⥤ E)
    [F₁.Additive] [Functor.Linear k F₁] [F₂.Additive] [Functor.Linear k F₂]
    [F₁.Monoidal] [F₂.Monoidal] (X Y : ExternalTensorBox k C D) :
    Functor.LaxMonoidal.μ (externalBoxTensorFunctor (k := k) F₁ F₂) X Y =
      tensorμ (F₁.obj X.fst) (F₂.obj X.snd) (F₁.obj Y.fst) (F₂.obj Y.snd) ≫
        (Functor.LaxMonoidal.μ F₁ X.fst Y.fst ⊗ₘ Functor.LaxMonoidal.μ F₂ X.snd Y.snd) := rfl

/-- Evaluation of the unit comparison `ε` of `externalBoxTensorFunctor F₁ F₂`. -/
@[simp]
theorem externalBoxTensorFunctor_ε (F₁ : C ⥤ E) (F₂ : D ⥤ E)
    [F₁.Additive] [Functor.Linear k F₁] [F₂.Additive] [Functor.Linear k F₂]
    [F₁.Monoidal] [F₂.Monoidal] :
    Functor.LaxMonoidal.ε (externalBoxTensorFunctor (k := k) F₁ F₂) =
      (λ_ (𝟙_ E)).inv ≫ (Functor.LaxMonoidal.ε F₁ ⊗ₘ Functor.LaxMonoidal.ε F₂) := rfl

omit [Preadditive E] [MonoidalPreadditive E] in
/-- Braided interchange law for `tensorμ` when `X₁` braided-centralizes `Y₂`. -/
@[reassoc]
private lemma braiding_tensorμ_of_braidedCentralizes
    {X₁ X₂ Y₁ Y₂ : E} (hcent : BraidedCentralizes X₁ Y₂) :
    tensorμ X₁ X₂ Y₁ Y₂ ≫ ((β_ X₁ Y₁).hom ⊗ₘ (β_ X₂ Y₂).hom) =
      (β_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂)).hom ≫ tensorμ Y₁ Y₂ X₁ X₂ := by
  have h12 : (β_ X₁ Y₂).hom ≫ (β_ Y₂ X₁).hom = 𝟙 (X₁ ⊗ Y₂) := hcent
  have h1 : (β_ X₁ Y₁).hom ▷ (X₂ ⊗ Y₂) ≫ (Y₁ ⊗ X₁) ◁ (β_ X₂ Y₂).hom =
      (X₁ ⊗ Y₁) ◁ (β_ X₂ Y₂).hom ≫ (β_ X₁ Y₁).hom ▷ (Y₂ ⊗ X₂) :=
    (whisker_exchange (β_ X₁ Y₁).hom (β_ X₂ Y₂).hom).symm
  have h2 : X₁ ◁ (β_ X₂ Y₁).hom ▷ Y₂ ⊗≫ X₁ ◁ Y₁ ◁ (β_ X₂ Y₂).hom =
      𝟙 _ ⊗≫ X₁ ◁ (β_ X₂ (Y₁ ⊗ Y₂)).hom ⊗≫ 𝟙 _ := by
    rw [braiding_tensor_right_hom]
    monoidal
  have h3 : (β_ X₁ Y₁).hom ▷ Y₂ ▷ X₂ ⊗≫ Y₁ ◁ (β_ X₁ Y₂).hom ▷ X₂ =
      𝟙 _ ⊗≫ (β_ X₁ (Y₁ ⊗ Y₂)).hom ▷ X₂ ⊗≫ 𝟙 _ := by
    rw [braiding_tensor_right_hom]
    monoidal
  calc
    tensorμ X₁ X₂ Y₁ Y₂ ≫ ((β_ X₁ Y₁).hom ⊗ₘ (β_ X₂ Y₂).hom)
      = 𝟙 _ ⊗≫ X₁ ◁ (β_ X₂ Y₁).hom ▷ Y₂ ⊗≫
        ((β_ X₁ Y₁).hom ▷ (X₂ ⊗ Y₂) ≫ (Y₁ ⊗ X₁) ◁ (β_ X₂ Y₂).hom) ⊗≫ 𝟙 _ := by
          dsimp only [tensorμ]
          rw [tensorHom_def]
          monoidal
    _ = 𝟙 _ ⊗≫ (X₁ ◁ (β_ X₂ Y₁).hom ▷ Y₂ ⊗≫ X₁ ◁ Y₁ ◁ (β_ X₂ Y₂).hom) ⊗≫
        (β_ X₁ Y₁).hom ▷ Y₂ ▷ X₂ ⊗≫
        Y₁ ◁ ((β_ X₁ Y₂).hom ≫ (β_ Y₂ X₁).hom) ▷ X₂ ⊗≫ 𝟙 _ := by
          rw [h1, h12]
          monoidal
    _ = 𝟙 _ ⊗≫ X₁ ◁ (β_ X₂ (Y₁ ⊗ Y₂)).hom ⊗≫
        ((β_ X₁ Y₁).hom ▷ Y₂ ▷ X₂ ⊗≫ Y₁ ◁ (β_ X₁ Y₂).hom ▷ X₂) ⊗≫
        Y₁ ◁ (β_ Y₂ X₁).hom ▷ X₂ ⊗≫ 𝟙 _ := by
          rw [h2]
          monoidal
    _ = 𝟙 _ ⊗≫ X₁ ◁ (β_ X₂ (Y₁ ⊗ Y₂)).hom ⊗≫
        (β_ X₁ (Y₁ ⊗ Y₂)).hom ▷ X₂ ⊗≫
        Y₁ ◁ (β_ Y₂ X₁).hom ▷ X₂ ⊗≫ 𝟙 _ := by
          rw [h3]
          monoidal
    _ = (β_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂)).hom ≫ tensorμ Y₁ Y₂ X₁ X₂ := by
          dsimp only [tensorμ]
          rw [braiding_tensor_left_hom]
          monoidal

/-- When `F₁ : C ⥤ E` and `F₂ : D ⥤ E` are braided strong monoidal functors whose images
braided-centralize each other (`∀ X Y, BraidedCentralizes (F₁.obj X) (F₂.obj Y)`),
`externalBoxTensorFunctor F₁ F₂` is braided. -/
@[instance_reducible]
def externalBoxTensorFunctorBraided [BraidedCategory C] [BraidedCategory D]
    (F₁ : C ⥤ E) (F₂ : D ⥤ E)
    [F₁.Additive] [Functor.Linear k F₁] [F₂.Additive] [Functor.Linear k F₂]
    [F₁.Braided] [F₂.Braided]
    (hcent : ∀ (X : C) (Y : D), BraidedCentralizes (F₁.obj X) (F₂.obj Y)) :
    (externalBoxTensorFunctor (k := k) F₁ F₂).Braided where
  braided X Y := by
    rw [externalBoxTensorFunctor_μ, externalBoxTensorFunctor_μ, ExternalTensorBox.braiding_hom,
      externalBoxTensorFunctor_map_tmul]
    change (tensorμ (F₁.obj X.fst) (F₂.obj X.snd) (F₁.obj Y.fst) (F₂.obj Y.snd) ≫
        (Functor.LaxMonoidal.μ F₁ X.fst Y.fst ⊗ₘ Functor.LaxMonoidal.μ F₂ X.snd Y.snd)) ≫
      (F₁.map (β_ X.fst Y.fst).hom ⊗ₘ F₂.map (β_ X.snd Y.snd).hom) =
      (β_ (F₁.obj X.fst ⊗ F₂.obj X.snd) (F₁.obj Y.fst ⊗ F₂.obj Y.snd)).hom ≫
        tensorμ (F₁.obj Y.fst) (F₂.obj Y.snd) (F₁.obj X.fst) (F₂.obj X.snd) ≫
        (Functor.LaxMonoidal.μ F₁ Y.fst X.fst ⊗ₘ Functor.LaxMonoidal.μ F₂ Y.snd X.snd)
    rw [Category.assoc, tensorHom_comp_tensorHom, Functor.LaxBraided.braided,
      Functor.LaxBraided.braided, ← tensorHom_comp_tensorHom,
      braiding_tensorμ_of_braidedCentralizes_assoc (hcent X.fst Y.snd)]

end MonoidalLift

end ExternalBoxTensorFunctor

end CategoryTheory
