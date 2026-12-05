module

public import PaperLib.AlgebraicTopology.Cobordism.TopologicalFieldTheory.ConvolutionEnd
public import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory
public import PaperLib.CategoryTheory.ModularTensorExtension.RibbonEnvelopes
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.RingTheory.TensorProduct.Maps

import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive
import TauCeti.CategoryTheory.Monoidal.Rigid.Simple

/-!
# Categorical Deligne Tensor Product of Linear and Ribbon Categories

Constructs the universe-polymorphic $k$-linear external tensor product category
`TensorProdCat k C₁ C₂`, equips it with preadditive, $k$-linear, monoidal, braided, rigid,
pivotal, spherical, balanced, and ribbon structures together with trace, quantum-dimension,
Hopf-link, and twist multiplicativity, establishes the convolution-algebra tensor equivalence
`frobConvEndTensorEquiv` and `Mat_.embedding` invariance `frobConvEndEmbeddingEquiv` for external
Frobenius monoid objects, and defines the additive Deligne tensor product
`DeligneTensorProd k C₁ C₂ := Mat_ (TensorProdCat k C₁ C₂)` equipped with canonical balanced
and ribbon structures.

## Main declarations

- `CategoryTheory.TensorProdCat`: the $k$-linear tensor product category with hom-modules
  `TensorProduct k (X.fst ⟶ Y.fst) (X.snd ⟶ Y.snd)`, `Category`, `Preadditive`, `Linear k`,
  `MonoidalCategory`, `MonoidalPreadditive`, `MonoidalLinear k`, `BraidedCategory`,
  `RigidCategory`, `TauCeti.PivotalCategory`, `TauCeti.SphericalCategory`,
  `TauCeti.BalancedCategory`, and `TauCeti.RibbonCategory` instances.
- `CategoryTheory.TensorProdCat.trace_tmul`, `CategoryTheory.TensorProdCat.quantumDim_mk`,
  `CategoryTheory.TensorProdCat.hopfLink_mk`,
  `CategoryTheory.TensorProdCat.balancedOfBraidedPivotal_twist_hom_app`: multiplicativity of
  categorical traces, quantum dimensions, Hopf links, and canonical balanced twists.
- `CategoryTheory.TensorProdCat.instMonObj`, `CategoryTheory.TensorProdCat.instComonObj`,
  `CategoryTheory.TensorProdCat.instIsFrobeniusMonObj`,
  `CategoryTheory.TensorProdCat.instIsCommMonObj`,
  `CategoryTheory.TensorProdCat.instIsCommComonObj`, `CategoryTheory.frobConvEndTensorEquiv`,
  `CategoryTheory.convTrace_tensorProd`, `CategoryTheory.frobConvEndEmbeddingEquiv`: external
  tensor products of Frobenius monoid objects, convolution-algebra factorization, and invariance
  along `Mat_.embedding`.
- `CategoryTheory.DeligneTensorProd`, `CategoryTheory.deligneTwistIso`,
  `CategoryTheory.deligneProdBalancedCategory`,
  `CategoryTheory.deligneProd_twist_hom_app_embedding`,
  `CategoryTheory.deligneProdRibbonCategory`: the additive Deligne tensor product and its lifted
  balanced and ribbon structures.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory ExactPairing
open scoped TensorProduct MonObj ComonObj

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory

open PaperLib.CategoryTheory

/-! ### 1. The `k`-Linear Tensor Product Category `TensorProdCat` -/

/-- Objects of the $k$-linear external tensor product category $C_1 \boxtimes_k^{\mathrm{pre}} C_2$
are pairs $(X_1, X_2)$ of objects from $C_1$ and $C_2$. -/
@[ext]
structure TensorProdCat (k : Type w) [CommRing k] (C₁ : Type u₁) (C₂ : Type u₂) where
  /-- First component object in `C₁`. -/
  fst : C₁
  /-- Second component object in `C₂`. -/
  snd : C₂

namespace TensorProdCat

section LinearCategory

variable {k : Type w} [CommRing k] {C₁ : Type u₁} {C₂ : Type u₂}
variable [Category.{v₁} C₁] [Category.{v₂} C₂] [Preadditive C₁] [Preadditive C₂]
variable [Linear k C₁] [Linear k C₂]

/-- Bilinear composition on `TensorProdCat k C₁ C₂` induced by `Linear.comp` on each factor. -/
def compMap {X Y Z : TensorProdCat k C₁ C₂} :
    ((X.fst ⟶ Y.fst) ⊗[k] (X.snd ⟶ Y.snd)) →ₗ[k]
      ((Y.fst ⟶ Z.fst) ⊗[k] (Y.snd ⟶ Z.snd)) →ₗ[k]
        ((X.fst ⟶ Z.fst) ⊗[k] (X.snd ⟶ Z.snd)) :=
  TensorProduct.map₂ (Linear.comp (S := k) X.fst Y.fst Z.fst)
    (Linear.comp (S := k) X.snd Y.snd Z.snd)

private lemma compMap_tmul {X Y Z : TensorProdCat k C₁ C₂}
    (f₁ : X.fst ⟶ Y.fst) (f₂ : X.snd ⟶ Y.snd) (g₁ : Y.fst ⟶ Z.fst) (g₂ : Y.snd ⟶ Z.snd) :
    compMap (f₁ ⊗ₜ[k] f₂) (g₁ ⊗ₜ[k] g₂) = (f₁ ≫ g₁) ⊗ₜ[k] (f₂ ≫ g₂) := by
  simp [compMap, Linear.comp]

/-- Category structure on `TensorProdCat k C₁ C₂` with tensor-product hom-modules. -/
instance instCategory : Category.{max v₁ v₂} (TensorProdCat k C₁ C₂) where
  Hom X Y := (X.fst ⟶ Y.fst) ⊗[k] (X.snd ⟶ Y.snd)
  id X := 𝟙 X.fst ⊗ₜ[k] 𝟙 X.snd
  comp f g := compMap f g
  id_comp {X Y} f := by
    induction f using TensorProduct.inductionOn with
    | tmul f₁ f₂ => rw [compMap_tmul, Category.id_comp, Category.id_comp]
    | add x y hx hy => rw [map_add, hx, hy]
  comp_id {X Y} f := by
    induction f using TensorProduct.inductionOn with
    | tmul f₁ f₂ => rw [compMap_tmul, Category.comp_id, Category.comp_id]
    | add x y hx hy =>
      change compMap (x + y) _ = x + y; rw [map_add, LinearMap.add_apply, hx, hy]
  assoc {W X Y Z} f g h := by
    induction f using TensorProduct.inductionOn with
    | add a b ha hb =>
      change compMap (compMap (a + b) g) h = compMap (a + b) (compMap g h)
      simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul f₁ f₂ =>
      induction g using TensorProduct.inductionOn with
      | add a b ha hb =>
        change compMap (compMap _ (a + b)) h = compMap _ (compMap (a + b) h)
        simp only [map_add, LinearMap.add_apply, ha, hb]
      | tmul g₁ g₂ =>
        induction h using TensorProduct.inductionOn with
        | add a b ha hb =>
          change compMap (compMap _ _) (a + b) = compMap _ (compMap _ (a + b))
          simp only [map_add, ha, hb]
        | tmul h₁ h₂ =>
          change compMap (compMap _ _) _ = compMap _ (compMap _ _)
          simp only [compMap_tmul, Category.assoc]

/-- Pure-tensor constructor viewed as a morphism in `TensorProdCat k C₁ C₂`. -/
def tmulHom {X Y : TensorProdCat k C₁ C₂} (f₁ : X.fst ⟶ Y.fst) (f₂ : X.snd ⟶ Y.snd) : X ⟶ Y :=
  f₁ ⊗ₜ[k] f₂

/-- The identity morphism on `X : TensorProdCat k C₁ C₂` is `tmulHom (𝟙 X.fst) (𝟙 X.snd)`. -/
@[simp] theorem id_eq_tmul (X : TensorProdCat k C₁ C₂) :
    (𝟙 X : X ⟶ X) = tmulHom (𝟙 X.fst) (𝟙 X.snd) := rfl

/-- Composition of pure tensors in `TensorProdCat k C₁ C₂` acts componentwise. -/
@[simp] theorem tmul_comp_tmul {X Y Z : TensorProdCat k C₁ C₂}
    (f₁ : X.fst ⟶ Y.fst) (f₂ : X.snd ⟶ Y.snd) (g₁ : Y.fst ⟶ Z.fst) (g₂ : Y.snd ⟶ Z.snd) :
    tmulHom (X := X) (Y := Y) f₁ f₂ ≫ tmulHom (X := Y) (Y := Z) g₁ g₂ =
      tmulHom (X := X) (Y := Z) (f₁ ≫ g₁) (f₂ ≫ g₂) := compMap_tmul f₁ f₂ g₁ g₂

/-- Reassociating form of `tmul_comp_tmul`. -/
@[simp] theorem tmul_comp_tmul_assoc {W X Y Z : TensorProdCat k C₁ C₂}
    (f₁ : W.fst ⟶ X.fst) (f₂ : W.snd ⟶ X.snd) (g₁ : X.fst ⟶ Y.fst) (g₂ : X.snd ⟶ Y.snd)
    (h : Y ⟶ Z) :
    tmulHom (X := W) (Y := X) f₁ f₂ ≫ tmulHom (X := X) (Y := Y) g₁ g₂ ≫ h =
      tmulHom (X := W) (Y := Y) (f₁ ≫ g₁) (f₂ ≫ g₂) ≫ h := by
  rw [← Category.assoc, tmul_comp_tmul]

/-- Preadditive structure on `TensorProdCat k C₁ C₂` from tensor-product hom-groups. -/
instance instPreadditive : Preadditive (TensorProdCat k C₁ C₂) where
  homGroup X Y := inferInstanceAs (AddCommGroup ((X.fst ⟶ Y.fst) ⊗[k] (X.snd ⟶ Y.snd)))
  add_comp X Y Z f f' g := by
    let f₀ : (X.fst ⟶ Y.fst) ⊗[k] (X.snd ⟶ Y.snd) := f
    let f'₀ : (X.fst ⟶ Y.fst) ⊗[k] (X.snd ⟶ Y.snd) := f'
    let g₀ : (Y.fst ⟶ Z.fst) ⊗[k] (Y.snd ⟶ Z.snd) := g
    change compMap (f₀ + f'₀) g₀ = compMap f₀ g₀ + compMap f'₀ g₀
    rw [map_add, LinearMap.add_apply]
  comp_add X Y Z f g g' := by
    let f₀ : (X.fst ⟶ Y.fst) ⊗[k] (X.snd ⟶ Y.snd) := f
    let g₀ : (Y.fst ⟶ Z.fst) ⊗[k] (Y.snd ⟶ Z.snd) := g
    let g'₀ : (Y.fst ⟶ Z.fst) ⊗[k] (Y.snd ⟶ Z.snd) := g'
    change compMap f₀ (g₀ + g'₀) = compMap f₀ g₀ + compMap f₀ g'₀; rw [map_add]

/-- $k$-linear structure on `TensorProdCat k C₁ C₂` from tensor-product hom-modules. -/
instance instLinear : Linear k (TensorProdCat k C₁ C₂) where
  homModule X Y := inferInstanceAs (Module k ((X.fst ⟶ Y.fst) ⊗[k] (X.snd ⟶ Y.snd)))
  smul_comp X Y Z r f g := by
    let f₀ : (X.fst ⟶ Y.fst) ⊗[k] (X.snd ⟶ Y.snd) := f
    let g₀ : (Y.fst ⟶ Z.fst) ⊗[k] (Y.snd ⟶ Z.snd) := g
    change compMap (r • f₀) g₀ = r • compMap f₀ g₀; rw [map_smul, LinearMap.smul_apply]
  comp_smul X Y Z f r g := by
    let f₀ : (X.fst ⟶ Y.fst) ⊗[k] (X.snd ⟶ Y.snd) := f
    let g₀ : (Y.fst ⟶ Z.fst) ⊗[k] (Y.snd ⟶ Z.snd) := g
    change compMap f₀ (r • g₀) = r • compMap f₀ g₀; rw [map_smul]

@[simp] theorem smul_tmulHom {X Y : TensorProdCat k C₁ C₂} (r : k)
    (f₁ : X.fst ⟶ Y.fst) (f₂ : X.snd ⟶ Y.snd) :
    tmulHom (X := X) (Y := Y) (r • f₁) f₂ = r • tmulHom (X := X) (Y := Y) f₁ f₂ :=
  TensorProduct.smul_tmul' r f₁ f₂

@[simp] theorem tmulHom_smul {X Y : TensorProdCat k C₁ C₂} (r : k)
    (f₁ : X.fst ⟶ Y.fst) (f₂ : X.snd ⟶ Y.snd) :
    tmulHom (X := X) (Y := Y) f₁ (r • f₂) = r • tmulHom (X := X) (Y := Y) f₁ f₂ :=
  TensorProduct.tmul_smul r f₁ f₂

@[simp] theorem zero_tmulHom {X Y : TensorProdCat k C₁ C₂} (f₂ : X.snd ⟶ Y.snd) :
    tmulHom (X := X) (Y := Y) 0 f₂ = 0 := TensorProduct.zero_tmul _ f₂

@[simp] theorem tmulHom_zero {X Y : TensorProdCat k C₁ C₂} (f₁ : X.fst ⟶ Y.fst) :
    tmulHom (X := X) (Y := Y) f₁ 0 = 0 := TensorProduct.tmul_zero _ f₁

/-- Construct an isomorphism `⟨X₁, X₂⟩ ≅ ⟨Y₁, Y₂⟩` in `TensorProdCat k C₁ C₂` from component
isomorphisms. -/
def isoMk {X₁ Y₁ : C₁} {X₂ Y₂ : C₂} (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂) :
    (⟨X₁, X₂⟩ : TensorProdCat k C₁ C₂) ≅ ⟨Y₁, Y₂⟩ where
  hom := tmulHom e₁.hom e₂.hom
  inv := tmulHom e₁.inv e₂.inv
  hom_inv_id := by rw [tmul_comp_tmul, e₁.hom_inv_id, e₂.hom_inv_id, id_eq_tmul]
  inv_hom_id := by rw [tmul_comp_tmul, e₁.inv_hom_id, e₂.inv_hom_id, id_eq_tmul]

@[simp] theorem isoMk_hom {X₁ Y₁ : C₁} {X₂ Y₂ : C₂} (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂) :
    (isoMk (k := k) e₁ e₂).hom = tmulHom (X := ⟨X₁, X₂⟩) (Y := ⟨Y₁, Y₂⟩) e₁.hom e₂.hom := rfl

@[simp] theorem isoMk_inv {X₁ Y₁ : C₁} {X₂ Y₂ : C₂} (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂) :
    (isoMk (k := k) e₁ e₂).inv = tmulHom (X := ⟨Y₁, Y₂⟩) (Y := ⟨X₁, X₂⟩) e₁.inv e₂.inv := rfl

end LinearCategory

section Monoidal

variable {k : Type w} [CommRing k] {C₁ : Type u₁} {C₂ : Type u₂}
variable [Category.{v₁} C₁] [Category.{v₂} C₂] [Preadditive C₁] [Preadditive C₂]
variable [Linear k C₁] [Linear k C₂] [MonoidalCategory C₁] [MonoidalCategory C₂]
variable [MonoidalPreadditive C₁] [MonoidalPreadditive C₂]
variable [MonoidalLinear k C₁] [MonoidalLinear k C₂]

/-- Left whiskering map on `TensorProdCat k C₁ C₂`. -/
def whiskerLeftLinear (X : TensorProdCat k C₁ C₂) {Y₁ Y₂ : TensorProdCat k C₁ C₂} :
    ((Y₁.fst ⟶ Y₂.fst) ⊗[k] (Y₁.snd ⟶ Y₂.snd)) →ₗ[k]
      ((X.fst ⊗ Y₁.fst ⟶ X.fst ⊗ Y₂.fst) ⊗[k] (X.snd ⊗ Y₁.snd ⟶ X.snd ⊗ Y₂.snd)) :=
  TensorProduct.map
    ⟨⟨(X.fst ◁ ·), MonoidalPreadditive.whiskerLeft_add⟩, MonoidalLinear.whiskerLeft_smul X.fst⟩
    ⟨⟨(X.snd ◁ ·), MonoidalPreadditive.whiskerLeft_add⟩, MonoidalLinear.whiskerLeft_smul X.snd⟩

/-- Right whiskering map on `TensorProdCat k C₁ C₂`. -/
def whiskerRightLinear {X₁ X₂ : TensorProdCat k C₁ C₂} (Y : TensorProdCat k C₁ C₂) :
    ((X₁.fst ⟶ X₂.fst) ⊗[k] (X₁.snd ⟶ X₂.snd)) →ₗ[k]
      ((X₁.fst ⊗ Y.fst ⟶ X₂.fst ⊗ Y.fst) ⊗[k] (X₁.snd ⊗ Y.snd ⟶ X₂.snd ⊗ Y.snd)) :=
  TensorProduct.map
    ⟨⟨(· ▷ Y.fst), MonoidalPreadditive.add_whiskerRight⟩,
      fun r f ↦ MonoidalLinear.smul_whiskerRight r f Y.fst⟩
    ⟨⟨(· ▷ Y.snd), MonoidalPreadditive.add_whiskerRight⟩,
      fun r f ↦ MonoidalLinear.smul_whiskerRight r f Y.snd⟩

/-- Bilinear tensor product of morphisms on `TensorProdCat k C₁ C₂`. -/
def tensorHomLinear {X₁ Y₁ X₂ Y₂ : TensorProdCat k C₁ C₂} :
    ((X₁.fst ⟶ Y₁.fst) ⊗[k] (X₁.snd ⟶ Y₁.snd)) →ₗ[k]
      ((X₂.fst ⟶ Y₂.fst) ⊗[k] (X₂.snd ⟶ Y₂.snd)) →ₗ[k]
        ((X₁.fst ⊗ X₂.fst ⟶ Y₁.fst ⊗ Y₂.fst) ⊗[k] (X₁.snd ⊗ X₂.snd ⟶ Y₁.snd ⊗ Y₂.snd)) :=
  TensorProduct.map₂
    (LinearMap.mk₂ k (fun (f₁ : X₁.fst ⟶ Y₁.fst) (f₂ : X₂.fst ⟶ Y₂.fst) ↦ f₁ ⊗ₘ f₂)
      (fun _ _ _ ↦ by simp [tensorHom_def]) (fun _ _ _ ↦ by simp [tensorHom_def])
      (fun _ _ _ ↦ by simp [tensorHom_def]) (fun _ _ _ ↦ by simp [tensorHom_def]))
    (LinearMap.mk₂ k (fun (f₁ : X₁.snd ⟶ Y₁.snd) (f₂ : X₂.snd ⟶ Y₂.snd) ↦ f₁ ⊗ₘ f₂)
      (fun _ _ _ ↦ by simp [tensorHom_def]) (fun _ _ _ ↦ by simp [tensorHom_def])
      (fun _ _ _ ↦ by simp [tensorHom_def]) (fun _ _ _ ↦ by simp [tensorHom_def]))

/-- Monoidal structure on `TensorProdCat k C₁ C₂` computed componentwise. -/
instance instMonoidalCategoryStruct : MonoidalCategoryStruct (TensorProdCat k C₁ C₂) where
  tensorObj X Y := ⟨X.fst ⊗ Y.fst, X.snd ⊗ Y.snd⟩
  whiskerLeft X _ _ f := whiskerLeftLinear X f
  whiskerRight f Y := whiskerRightLinear Y f
  tensorHom f g := tensorHomLinear f g
  tensorUnit := ⟨𝟙_ C₁, 𝟙_ C₂⟩
  associator X Y Z := isoMk (α_ X.fst Y.fst Z.fst) (α_ X.snd Y.snd Z.snd)
  leftUnitor X := isoMk (λ_ X.fst) (λ_ X.snd)
  rightUnitor X := isoMk (ρ_ X.fst) (ρ_ X.snd)

private lemma wL_add (X : TensorProdCat k C₁ C₂) {Y₁ Y₂ : TensorProdCat k C₁ C₂} (a b : Y₁ ⟶ Y₂) :
    X ◁ (a + b) = X ◁ a + X ◁ b := map_add (whiskerLeftLinear X) a b

private lemma add_wR {X₁ X₂ : TensorProdCat k C₁ C₂} (Y : TensorProdCat k C₁ C₂) (a b : X₁ ⟶ X₂) :
    (a + b) ▷ Y = a ▷ Y + b ▷ Y := map_add (whiskerRightLinear Y) a b

private lemma tH_add_l {X₁ Y₁ X₂ Y₂ : TensorProdCat k C₁ C₂} (a b : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (a + b) ⊗ₘ g = a ⊗ₘ g + b ⊗ₘ g := by
  change tensorHomLinear (a + b) g = tensorHomLinear a g + tensorHomLinear b g
  rw [map_add, LinearMap.add_apply]

private lemma tH_add_r {X₁ Y₁ X₂ Y₂ : TensorProdCat k C₁ C₂} (f : X₁ ⟶ Y₁) (a b : X₂ ⟶ Y₂) :
    f ⊗ₘ (a + b) = f ⊗ₘ a + f ⊗ₘ b := map_add (tensorHomLinear f) a b

/-- Monoidal category instance on `TensorProdCat k C₁ C₂`. -/
instance instMonoidalCategory : MonoidalCategory (TensorProdCat k C₁ C₂) where
  tensorHom_def {X₁ Y₁ X₂ Y₂} f g := by
    induction f using TensorProduct.inductionOn with
    | add a b ha hb => rw [tH_add_l, add_wR, Preadditive.add_comp, ha, hb]
    | tmul f₁ f₂ =>
      induction g using TensorProduct.inductionOn with
      | add a b ha hb => rw [tH_add_r, wL_add, Preadditive.comp_add, ha, hb]
      | tmul g₁ g₂ =>
        change (f₁ ⊗ₘ g₁) ⊗ₜ[k] (f₂ ⊗ₘ g₂) = compMap (X := X₁ ⊗ X₂) (Y := Y₁ ⊗ X₂) (Z := Y₁ ⊗ Y₂)
          ((f₁ ▷ X₂.fst) ⊗ₜ[k] (f₂ ▷ X₂.snd)) ((Y₁.fst ◁ g₁) ⊗ₜ[k] (Y₁.snd ◁ g₂))
        rw [compMap_tmul, ← tensorHom_def, ← tensorHom_def]
  id_tensorHom_id X Y := by
    change (𝟙 X.fst ⊗ₘ 𝟙 Y.fst) ⊗ₜ[k] (𝟙 X.snd ⊗ₘ 𝟙 Y.snd) =
      𝟙 (X.fst ⊗ Y.fst) ⊗ₜ[k] 𝟙 (X.snd ⊗ Y.snd)
    rw [id_tensorHom_id, id_tensorHom_id]
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ := by
    induction f₁ using TensorProduct.inductionOn with
    | add a b ha hb => rw [tH_add_l, Preadditive.add_comp, Preadditive.add_comp, tH_add_l, ha, hb]
    | tmul f₁a f₁b =>
      induction f₂ using TensorProduct.inductionOn with
      | add a b ha hb => rw [tH_add_r, Preadditive.add_comp, Preadditive.add_comp, tH_add_r, ha, hb]
      | tmul f₂a f₂b =>
        induction g₁ using TensorProduct.inductionOn with
        | add a b ha hb =>
          rw [tH_add_l, Preadditive.comp_add, Preadditive.comp_add, tH_add_l, ha, hb]
        | tmul g₁a g₁b =>
          induction g₂ using TensorProduct.inductionOn with
          | add a b ha hb =>
            rw [tH_add_r, Preadditive.comp_add, Preadditive.comp_add, tH_add_r, ha, hb]
          | tmul g₂a g₂b =>
            change compMap (X := X₁ ⊗ X₂) (Y := Y₁ ⊗ Y₂) (Z := Z₁ ⊗ Z₂)
                ((f₁a ⊗ₘ f₂a) ⊗ₜ[k] (f₁b ⊗ₘ f₂b)) ((g₁a ⊗ₘ g₂a) ⊗ₜ[k] (g₁b ⊗ₘ g₂b)) =
              tensorHomLinear (X₁ := X₁) (Y₁ := Z₁) (X₂ := X₂) (Y₂ := Z₂)
                (compMap (X := X₁) (Y := Y₁) (Z := Z₁) (f₁a ⊗ₜ[k] f₁b) (g₁a ⊗ₜ[k] g₁b))
                (compMap (X := X₂) (Y := Y₂) (Z := Z₂) (f₂a ⊗ₜ[k] f₂b) (g₂a ⊗ₜ[k] g₂b))
            rw [compMap_tmul, compMap_tmul, compMap_tmul]
            change ((f₁a ⊗ₘ f₂a) ≫ (g₁a ⊗ₘ g₂a)) ⊗ₜ[k] ((f₁b ⊗ₘ f₂b) ≫ (g₁b ⊗ₘ g₂b)) =
              ((f₁a ≫ g₁a) ⊗ₘ (f₂a ≫ g₂a)) ⊗ₜ[k] ((f₁b ≫ g₁b) ⊗ₘ (f₂b ≫ g₂b))
            rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  whiskerLeft_id X Y := by
    change (X.fst ◁ 𝟙 Y.fst) ⊗ₜ[k] (X.snd ◁ 𝟙 Y.snd) = 𝟙 (X.fst ⊗ Y.fst) ⊗ₜ[k] 𝟙 (X.snd ⊗ Y.snd)
    rw [whiskerLeft_id, whiskerLeft_id]
  id_whiskerRight X Y := by
    change (𝟙 X.fst ▷ Y.fst) ⊗ₜ[k] (𝟙 X.snd ▷ Y.snd) = 𝟙 (X.fst ⊗ Y.fst) ⊗ₜ[k] 𝟙 (X.snd ⊗ Y.snd)
    rw [id_whiskerRight, id_whiskerRight]
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    induction f₁ using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [tH_add_l, tH_add_l, tH_add_l, Preadditive.add_comp, Preadditive.comp_add, ha, hb]
    | tmul f₁a f₁b =>
      induction f₂ using TensorProduct.inductionOn with
      | add a b ha hb =>
        rw [tH_add_r, tH_add_l, tH_add_l, tH_add_r, Preadditive.add_comp, Preadditive.comp_add,
          ha, hb]
      | tmul f₂a f₂b =>
        induction f₃ using TensorProduct.inductionOn with
        | add a b ha hb =>
          rw [tH_add_r, tH_add_r, tH_add_r, Preadditive.add_comp, Preadditive.comp_add, ha, hb]
        | tmul f₃a f₃b =>
          change compMap (X := (X₁ ⊗ X₂) ⊗ X₃) (Y := (Y₁ ⊗ Y₂) ⊗ Y₃) (Z := Y₁ ⊗ Y₂ ⊗ Y₃)
              (((f₁a ⊗ₘ f₂a) ⊗ₘ f₃a) ⊗ₜ[k] ((f₁b ⊗ₘ f₂b) ⊗ₘ f₃b))
              ((α_ Y₁.fst Y₂.fst Y₃.fst).hom ⊗ₜ[k] (α_ Y₁.snd Y₂.snd Y₃.snd).hom) =
            compMap (X := (X₁ ⊗ X₂) ⊗ X₃) (Y := X₁ ⊗ X₂ ⊗ X₃) (Z := Y₁ ⊗ Y₂ ⊗ Y₃)
              ((α_ X₁.fst X₂.fst X₃.fst).hom ⊗ₜ[k] (α_ X₁.snd X₂.snd X₃.snd).hom)
              ((f₁a ⊗ₘ (f₂a ⊗ₘ f₃a)) ⊗ₜ[k] (f₁b ⊗ₘ (f₂b ⊗ₘ f₃b)))
          rw [compMap_tmul, compMap_tmul, associator_naturality, associator_naturality]
  leftUnitor_naturality {X Y} f := by
    induction f using TensorProduct.inductionOn with
    | add a b ha hb => rw [wL_add, Preadditive.add_comp, Preadditive.comp_add, ha, hb]
    | tmul f₁ f₂ =>
      change compMap (X := ⟨𝟙_ C₁, 𝟙_ C₂⟩ ⊗ X) (Y := ⟨𝟙_ C₁, 𝟙_ C₂⟩ ⊗ Y) (Z := Y)
          ((𝟙_ C₁ ◁ f₁) ⊗ₜ[k] (𝟙_ C₂ ◁ f₂)) ((λ_ Y.fst).hom ⊗ₜ[k] (λ_ Y.snd).hom) =
        compMap (X := ⟨𝟙_ C₁, 𝟙_ C₂⟩ ⊗ X) (Y := X) (Z := Y)
          ((λ_ X.fst).hom ⊗ₜ[k] (λ_ X.snd).hom) (f₁ ⊗ₜ[k] f₂)
      rw [compMap_tmul, compMap_tmul, leftUnitor_naturality, leftUnitor_naturality]
  rightUnitor_naturality {X Y} f := by
    induction f using TensorProduct.inductionOn with
    | add a b ha hb => rw [add_wR, Preadditive.add_comp, Preadditive.comp_add, ha, hb]
    | tmul f₁ f₂ =>
      change compMap (X := X ⊗ ⟨𝟙_ C₁, 𝟙_ C₂⟩) (Y := Y ⊗ ⟨𝟙_ C₁, 𝟙_ C₂⟩) (Z := Y)
          ((f₁ ▷ 𝟙_ C₁) ⊗ₜ[k] (f₂ ▷ 𝟙_ C₂)) ((ρ_ Y.fst).hom ⊗ₜ[k] (ρ_ Y.snd).hom) =
        compMap (X := X ⊗ ⟨𝟙_ C₁, 𝟙_ C₂⟩) (Y := X) (Z := Y)
          ((ρ_ X.fst).hom ⊗ₜ[k] (ρ_ X.snd).hom) (f₁ ⊗ₜ[k] f₂)
      rw [compMap_tmul, compMap_tmul, rightUnitor_naturality, rightUnitor_naturality]
  pentagon W X Y Z := by
    change compMap (X := ((W ⊗ X) ⊗ Y) ⊗ Z) (Y := (W ⊗ X ⊗ Y) ⊗ Z) (Z := W ⊗ X ⊗ Y ⊗ Z)
        (((α_ W.fst X.fst Y.fst).hom ▷ Z.fst) ⊗ₜ[k] ((α_ W.snd X.snd Y.snd).hom ▷ Z.snd))
        (compMap (X := (W ⊗ X ⊗ Y) ⊗ Z) (Y := W ⊗ (X ⊗ Y) ⊗ Z) (Z := W ⊗ X ⊗ Y ⊗ Z)
          ((α_ W.fst (X.fst ⊗ Y.fst) Z.fst).hom ⊗ₜ[k] (α_ W.snd (X.snd ⊗ Y.snd) Z.snd).hom)
          ((W.fst ◁ (α_ X.fst Y.fst Z.fst).hom) ⊗ₜ[k] (W.snd ◁ (α_ X.snd Y.snd Z.snd).hom))) =
      compMap (X := ((W ⊗ X) ⊗ Y) ⊗ Z) (Y := (W ⊗ X) ⊗ Y ⊗ Z) (Z := W ⊗ X ⊗ Y ⊗ Z)
        ((α_ (W.fst ⊗ X.fst) Y.fst Z.fst).hom ⊗ₜ[k] (α_ (W.snd ⊗ X.snd) Y.snd Z.snd).hom)
        ((α_ W.fst X.fst (Y.fst ⊗ Z.fst)).hom ⊗ₜ[k] (α_ W.snd X.snd (Y.snd ⊗ Z.snd)).hom)
    rw [compMap_tmul, compMap_tmul, compMap_tmul, pentagon, pentagon]
  triangle X Y := by
    change compMap (X := (X ⊗ 𝟙_ _) ⊗ Y) (Y := X ⊗ 𝟙_ _ ⊗ Y) (Z := X ⊗ Y)
        ((α_ X.fst (𝟙_ C₁) Y.fst).hom ⊗ₜ[k] (α_ X.snd (𝟙_ C₂) Y.snd).hom)
        ((X.fst ◁ (λ_ Y.fst).hom) ⊗ₜ[k] (X.snd ◁ (λ_ Y.snd).hom)) =
      ((ρ_ X.fst).hom ▷ Y.fst) ⊗ₜ[k] ((ρ_ X.snd).hom ▷ Y.snd)
    rw [compMap_tmul, triangle, triangle]

@[simp] theorem tensorObj_fst (X Y : TensorProdCat k C₁ C₂) : (X ⊗ Y).fst = X.fst ⊗ Y.fst := rfl

@[simp] theorem tensorObj_snd (X Y : TensorProdCat k C₁ C₂) : (X ⊗ Y).snd = X.snd ⊗ Y.snd := rfl

@[simp] theorem tensorUnit_fst : (𝟙_ (TensorProdCat k C₁ C₂)).fst = 𝟙_ C₁ := rfl

@[simp] theorem tensorUnit_snd : (𝟙_ (TensorProdCat k C₁ C₂)).snd = 𝟙_ C₂ := rfl

@[simp] theorem whiskerLeft_tmul (X : TensorProdCat k C₁ C₂) {Y₁ Y₂ : TensorProdCat k C₁ C₂}
    (f₁ : Y₁.fst ⟶ Y₂.fst) (f₂ : Y₁.snd ⟶ Y₂.snd) :
    X ◁ tmulHom (X := Y₁) (Y := Y₂) f₁ f₂ =
      tmulHom (X := X ⊗ Y₁) (Y := X ⊗ Y₂) (X.fst ◁ f₁) (X.snd ◁ f₂) := rfl

@[simp] theorem whiskerRight_tmul {X₁ X₂ : TensorProdCat k C₁ C₂} (Y : TensorProdCat k C₁ C₂)
    (f₁ : X₁.fst ⟶ X₂.fst) (f₂ : X₁.snd ⟶ X₂.snd) :
    tmulHom (X := X₁) (Y := X₂) f₁ f₂ ▷ Y =
      tmulHom (X := X₁ ⊗ Y) (Y := X₂ ⊗ Y) (f₁ ▷ Y.fst) (f₂ ▷ Y.snd) := rfl

@[simp] theorem tensorHom_tmul {X₁ Y₁ X₂ Y₂ : TensorProdCat k C₁ C₂}
    (f₁ : X₁.fst ⟶ Y₁.fst) (f₂ : X₁.snd ⟶ Y₁.snd)
    (g₁ : X₂.fst ⟶ Y₂.fst) (g₂ : X₂.snd ⟶ Y₂.snd) :
    tmulHom (X := X₁) (Y := Y₁) f₁ f₂ ⊗ₘ tmulHom (X := X₂) (Y := Y₂) g₁ g₂ =
      tmulHom (X := X₁ ⊗ X₂) (Y := Y₁ ⊗ Y₂) (f₁ ⊗ₘ g₁) (f₂ ⊗ₘ g₂) := rfl

@[simp] theorem associator_hom_eq (X Y Z : TensorProdCat k C₁ C₂) :
    (α_ X Y Z).hom = tmulHom (X := (X ⊗ Y) ⊗ Z) (Y := X ⊗ Y ⊗ Z)
      (α_ X.fst Y.fst Z.fst).hom (α_ X.snd Y.snd Z.snd).hom := rfl

@[simp] theorem associator_inv_eq (X Y Z : TensorProdCat k C₁ C₂) :
    (α_ X Y Z).inv = tmulHom (X := X ⊗ Y ⊗ Z) (Y := (X ⊗ Y) ⊗ Z)
      (α_ X.fst Y.fst Z.fst).inv (α_ X.snd Y.snd Z.snd).inv := rfl

@[simp] theorem leftUnitor_hom_eq (X : TensorProdCat k C₁ C₂) :
    (λ_ X).hom = tmulHom (X := 𝟙_ _ ⊗ X) (Y := X) (λ_ X.fst).hom (λ_ X.snd).hom := rfl

@[simp] theorem leftUnitor_inv_eq (X : TensorProdCat k C₁ C₂) :
    (λ_ X).inv = tmulHom (X := X) (Y := 𝟙_ _ ⊗ X) (λ_ X.fst).inv (λ_ X.snd).inv := rfl

@[simp] theorem rightUnitor_hom_eq (X : TensorProdCat k C₁ C₂) :
    (ρ_ X).hom = tmulHom (X := X ⊗ 𝟙_ _) (Y := X) (ρ_ X.fst).hom (ρ_ X.snd).hom := rfl

@[simp] theorem rightUnitor_inv_eq (X : TensorProdCat k C₁ C₂) :
    (ρ_ X).inv = tmulHom (X := X) (Y := X ⊗ 𝟙_ _) (ρ_ X.fst).inv (ρ_ X.snd).inv := rfl

/-- Monoidal preadditivity of `TensorProdCat k C₁ C₂`. -/
instance instMonoidalPreadditive : MonoidalPreadditive (TensorProdCat k C₁ C₂) where
  whiskerLeft_zero := map_zero (whiskerLeftLinear _)
  zero_whiskerRight := map_zero (whiskerRightLinear _)
  whiskerLeft_add f g := map_add (whiskerLeftLinear _) f g
  add_whiskerRight f g := map_add (whiskerRightLinear _) f g

/-- Monoidal $k$-linearity of `TensorProdCat k C₁ C₂`. -/
instance instMonoidalLinear : MonoidalLinear k (TensorProdCat k C₁ C₂) where
  whiskerLeft_smul _ _ _ r f := map_smul (whiskerLeftLinear _) r f
  smul_whiskerRight r _ _ f _ := map_smul (whiskerRightLinear _) r f

/-! ### 2. Braided, Rigid, Pivotal, Spherical, Balanced, and Ribbon Structures -/

/-- Componentwise braiding on `TensorProdCat k C₁ C₂`. -/
instance instBraidedCategory [BraidedCategory C₁] [BraidedCategory C₂] :
    BraidedCategory (TensorProdCat k C₁ C₂) where
  braiding X Y := isoMk (β_ X.fst Y.fst) (β_ X.snd Y.snd)
  braiding_naturality_right X {Y₁ Y₂} f := by
    induction f using TensorProduct.inductionOn with
    | add a b ha hb =>
      change (X ◁ (a + b)) ≫ _ = _ ≫ ((a + b) ▷ X)
      rw [MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight,
        Preadditive.add_comp, Preadditive.comp_add, ha, hb]
    | tmul f₁ f₂ =>
      change (X ◁ tmulHom (X := Y₁) (Y := Y₂) f₁ f₂) ≫ (isoMk _ _).hom =
        (isoMk _ _).hom ≫ (tmulHom (X := Y₁) (Y := Y₂) f₁ f₂ ▷ X)
      simp [braiding_naturality_right]
  braiding_naturality_left {X₁ X₂} f Y := by
    induction f using TensorProduct.inductionOn with
    | add a b ha hb =>
      change ((a + b) ▷ Y) ≫ _ = _ ≫ (Y ◁ (a + b))
      rw [MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
        Preadditive.add_comp, Preadditive.comp_add, ha, hb]
    | tmul f₁ f₂ =>
      change (tmulHom (X := X₁) (Y := X₂) f₁ f₂ ▷ Y) ≫ (isoMk _ _).hom =
        (isoMk _ _).hom ≫ (Y ◁ tmulHom (X := X₁) (Y := X₂) f₁ f₂)
      simp [braiding_naturality_left]
  hexagon_forward X Y Z := by
    change (α_ X Y Z).hom ≫ (isoMk _ _).hom ≫ (α_ Y Z X).hom =
      ((isoMk _ _).hom ▷ Z) ≫ (α_ Y X Z).hom ≫ (Y ◁ (isoMk _ _).hom); simp
  hexagon_reverse X Y Z := by
    change (α_ X Y Z).inv ≫ (isoMk _ _).hom ≫ (α_ Z X Y).inv =
      (X ◁ (isoMk _ _).hom) ≫ (α_ X Z Y).inv ≫ ((isoMk _ _).hom ▷ Y); simp

@[simp] theorem braiding_hom_eq [BraidedCategory C₁] [BraidedCategory C₂]
    (X Y : TensorProdCat k C₁ C₂) :
    (β_ X Y).hom = tmulHom (X := X ⊗ Y) (Y := Y ⊗ X) (β_ X.fst Y.fst).hom (β_ X.snd Y.snd).hom :=
  rfl

@[simp] theorem braiding_inv_eq [BraidedCategory C₁] [BraidedCategory C₂]
    (X Y : TensorProdCat k C₁ C₂) :
    (β_ X Y).inv = tmulHom (X := Y ⊗ X) (Y := X ⊗ Y) (β_ X.fst Y.fst).inv (β_ X.snd Y.snd).inv :=
  rfl

/-- Componentwise exact pairing in `TensorProdCat k C₁ C₂`. -/
@[instance_reducible]
def exactPairing {X₁ Y₁ : C₁} {X₂ Y₂ : C₂} (p₁ : ExactPairing X₁ Y₁) (p₂ : ExactPairing X₂ Y₂) :
    ExactPairing (⟨X₁, X₂⟩ : TensorProdCat k C₁ C₂) ⟨Y₁, Y₂⟩ where
  coevaluation' := tmulHom (X := 𝟙_ _) (Y := (⟨X₁, X₂⟩ : TensorProdCat k C₁ C₂) ⊗ ⟨Y₁, Y₂⟩)
    (@ExactPairing.coevaluation C₁ _ _ X₁ Y₁ p₁) (@ExactPairing.coevaluation C₂ _ _ X₂ Y₂ p₂)
  evaluation' := tmulHom (X := (⟨Y₁, Y₂⟩ : TensorProdCat k C₁ C₂) ⊗ ⟨X₁, X₂⟩) (Y := 𝟙_ _)
    (@ExactPairing.evaluation C₁ _ _ X₁ Y₁ p₁) (@ExactPairing.evaluation C₂ _ _ X₂ Y₂ p₂)
  coevaluation_evaluation' := by
    change (_ ◁ tmulHom (X := 𝟙_ _) (Y := (⟨X₁, X₂⟩ : TensorProdCat k C₁ C₂) ⊗ ⟨Y₁, Y₂⟩)
        (@ExactPairing.coevaluation C₁ _ _ X₁ Y₁ p₁) (@ExactPairing.coevaluation C₂ _ _ X₂ Y₂ p₂)) ≫
      (α_ _ _ _).inv ≫
      (tmulHom (X := (⟨Y₁, Y₂⟩ : TensorProdCat k C₁ C₂) ⊗ ⟨X₁, X₂⟩) (Y := 𝟙_ _)
        (@ExactPairing.evaluation C₁ _ _ X₁ Y₁ p₁) (@ExactPairing.evaluation C₂ _ _ X₂ Y₂ p₂) ▷ _) =
      (ρ_ _).hom ≫ (λ_ _).inv
    simp [ExactPairing.coevaluation_evaluation]
  evaluation_coevaluation' := by
    change (tmulHom (X := 𝟙_ _) (Y := (⟨X₁, X₂⟩ : TensorProdCat k C₁ C₂) ⊗ ⟨Y₁, Y₂⟩)
        (@ExactPairing.coevaluation C₁ _ _ X₁ Y₁ p₁) (@ExactPairing.coevaluation C₂ _ _ X₂ Y₂ p₂) ▷
        _) ≫ (α_ _ _ _).hom ≫
      (_ ◁ tmulHom (X := (⟨Y₁, Y₂⟩ : TensorProdCat k C₁ C₂) ⊗ ⟨X₁, X₂⟩) (Y := 𝟙_ _)
        (@ExactPairing.evaluation C₁ _ _ X₁ Y₁ p₁) (@ExactPairing.evaluation C₂ _ _ X₂ Y₂ p₂)) =
      (λ_ _).hom ≫ (ρ_ _).inv
    simp [ExactPairing.evaluation_coevaluation]

/-- Right dual in `TensorProdCat k C₁ C₂` computed componentwise. -/
instance instHasRightDual (X : TensorProdCat k C₁ C₂) [HasRightDual X.fst] [HasRightDual X.snd] :
    HasRightDual X where
  rightDual := ⟨X.fstᘁ, X.sndᘁ⟩
  exact := exactPairing HasRightDual.exact HasRightDual.exact

/-- Left dual in `TensorProdCat k C₁ C₂` computed componentwise. -/
instance instHasLeftDual (X : TensorProdCat k C₁ C₂) [HasLeftDual X.fst] [HasLeftDual X.snd] :
    HasLeftDual X where
  leftDual := ⟨ᘁX.fst, ᘁX.snd⟩
  exact := exactPairing HasLeftDual.exact HasLeftDual.exact

/-- Rigid category instance on `TensorProdCat k C₁ C₂`. -/
instance instRigidCategory [RigidCategory C₁] [RigidCategory C₂] :
    RigidCategory (TensorProdCat k C₁ C₂) where
  rightDual X := instHasRightDual X
  leftDual X := instHasLeftDual X

@[simp] theorem rightDual_fst [RigidCategory C₁] [RigidCategory C₂] (X : TensorProdCat k C₁ C₂) :
    (Xᘁ).fst = X.fstᘁ := rfl

@[simp] theorem rightDual_snd [RigidCategory C₁] [RigidCategory C₂] (X : TensorProdCat k C₁ C₂) :
    (Xᘁ).snd = X.sndᘁ := rfl

@[simp] theorem coevaluation_rightDual_eq [RigidCategory C₁] [RigidCategory C₂]
    (X : TensorProdCat k C₁ C₂) :
    η_ X Xᘁ = tmulHom (X := 𝟙_ _) (Y := X ⊗ Xᘁ) (η_ X.fst X.fstᘁ) (η_ X.snd X.sndᘁ) := rfl

@[simp] theorem evaluation_rightDual_eq [RigidCategory C₁] [RigidCategory C₂]
    (X : TensorProdCat k C₁ C₂) :
    ε_ X Xᘁ = tmulHom (X := Xᘁ ⊗ X) (Y := 𝟙_ _) (ε_ X.fst X.fstᘁ) (ε_ X.snd X.sndᘁ) := rfl

/-- Right adjoint mates of pure tensors in `TensorProdCat k C₁ C₂` act componentwise. -/
@[simp] theorem rightAdjointMate_tmul [RigidCategory C₁] [RigidCategory C₂]
    {X Y : TensorProdCat k C₁ C₂} (f₁ : X.fst ⟶ Y.fst) (f₂ : X.snd ⟶ Y.snd) :
    (tmulHom (X := X) (Y := Y) f₁ f₂)ᘁ = tmulHom (X := Yᘁ) (Y := Xᘁ) (f₁ᘁ) (f₂ᘁ) := by
  apply ExactPairing.rightHom_ext (X := X) (Y := Xᘁ)
  rw [rightAdjointMate_comp_evaluation]; simp [rightAdjointMate_comp_evaluation]

private lemma rightDualTensorIso_hom_eq [RigidCategory C₁] [RigidCategory C₂]
    (X Y : TensorProdCat k C₁ C₂) :
    (rightDualTensorIso X Y).hom = tmulHom (X := (X ⊗ Y)ᘁ) (Y := Yᘁ ⊗ Xᘁ)
      (rightDualTensorIso X.fst Y.fst).hom (rightDualTensorIso X.snd Y.snd).hom := by
  apply ExactPairing.rightHom_ext (X := X ⊗ Y) (Y := Yᘁ ⊗ Xᘁ)
  rw [TauCeti.rightDualTensorIso_hom_whiskerRight_evaluation]
  have hev : (ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ)) = tmulHom (X := (Yᘁ ⊗ Xᘁ) ⊗ X ⊗ Y) (Y := 𝟙_ _)
      (ε_ (X.fst ⊗ Y.fst) (Y.fstᘁ ⊗ X.fstᘁ)) (ε_ (X.snd ⊗ Y.snd) (Y.sndᘁ ⊗ X.sndᘁ)) := by
    simp [ExactPairing.tensor_evaluation, monoidalComp]
  rw [hev, whiskerRight_tmul, tmul_comp_tmul]; dsimp only [tensorObj_fst, tensorObj_snd]
  rw [TauCeti.rightDualTensorIso_hom_whiskerRight_evaluation,
    TauCeti.rightDualTensorIso_hom_whiskerRight_evaluation]; rfl

private lemma rightDualTensorIso_inv_eq [RigidCategory C₁] [RigidCategory C₂]
    (X Y : TensorProdCat k C₁ C₂) :
    (rightDualTensorIso X Y).inv = tmulHom (X := Yᘁ ⊗ Xᘁ) (Y := (X ⊗ Y)ᘁ)
      (rightDualTensorIso X.fst Y.fst).inv (rightDualTensorIso X.snd Y.snd).inv := by
  apply (cancel_mono (rightDualTensorIso X Y).hom).mp
  rw [Iso.inv_hom_id, rightDualTensorIso_hom_eq, tmul_comp_tmul, Iso.inv_hom_id,
    Iso.inv_hom_id, id_eq_tmul]

private lemma rightDualUnitIso_hom_eq [RigidCategory C₁] [RigidCategory C₂] :
    (rightDualIso (RightRigidCategory.rightDual (𝟙_ (TensorProdCat k C₁ C₂))).exact
        exactPairingUnit).hom =
      tmulHom (X := (𝟙_ (TensorProdCat k C₁ C₂))ᘁ) (Y := 𝟙_ (TensorProdCat k C₁ C₂))
        (rightDualIso (RightRigidCategory.rightDual (𝟙_ C₁)).exact exactPairingUnit).hom
        (rightDualIso (RightRigidCategory.rightDual (𝟙_ C₂)).exact exactPairingUnit).hom := by
  let _ : ExactPairing (𝟙_ (TensorProdCat k C₁ C₂)) (𝟙_ (TensorProdCat k C₁ C₂)) := exactPairingUnit
  apply ExactPairing.rightHom_ext (X := 𝟙_ _) (Y := 𝟙_ _)
  rw [ExactPairing.rightDualIso_hom_whiskerRight_evaluation]
  have hev : (@ExactPairing.evaluation (TensorProdCat k C₁ C₂) _ _ _ _ exactPairingUnit) =
      tmulHom (X := 𝟙_ _ ⊗ 𝟙_ _) (Y := 𝟙_ _)
        (@ExactPairing.evaluation C₁ _ _ _ _ exactPairingUnit)
        (@ExactPairing.evaluation C₂ _ _ _ _ exactPairingUnit) := by
    simp [TauCeti.ExactPairing.unit_evaluation]
  rw [hev, whiskerRight_tmul, tmul_comp_tmul]; dsimp only [tensorUnit_fst, tensorUnit_snd]
  rw [ExactPairing.rightDualIso_hom_whiskerRight_evaluation,
    ExactPairing.rightDualIso_hom_whiskerRight_evaluation]; rfl

private lemma rightDualUnitIso_inv_eq [RigidCategory C₁] [RigidCategory C₂] :
    (rightDualIso (RightRigidCategory.rightDual (𝟙_ (TensorProdCat k C₁ C₂))).exact
        exactPairingUnit).inv =
      tmulHom (X := 𝟙_ (TensorProdCat k C₁ C₂)) (Y := (𝟙_ (TensorProdCat k C₁ C₂))ᘁ)
        (rightDualIso (RightRigidCategory.rightDual (𝟙_ C₁)).exact exactPairingUnit).inv
        (rightDualIso (RightRigidCategory.rightDual (𝟙_ C₂)).exact exactPairingUnit).inv := by
  apply (cancel_mono (rightDualIso (RightRigidCategory.rightDual
    (𝟙_ (TensorProdCat k C₁ C₂))).exact exactPairingUnit).hom).mp
  rw [Iso.inv_hom_id, rightDualUnitIso_hom_eq, tmul_comp_tmul, Iso.inv_hom_id,
    Iso.inv_hom_id, id_eq_tmul]

/-- Componentwise pivotal isomorphism at an object `X : TensorProdCat k C₁ C₂`. -/
def pivotalAppIso [RigidCategory C₁] [RigidCategory C₂]
    [TauCeti.PivotalCategory C₁] [TauCeti.PivotalCategory C₂] (X : TensorProdCat k C₁ C₂) :
    X ≅ (TauCeti.doubleRightDualFunctor (TensorProdCat k C₁ C₂)).obj X :=
  isoMk (TauCeti.pivotalIsoApp X.fst) (TauCeti.pivotalIsoApp X.snd)

/-- Pivotal structure on `TensorProdCat k C₁ C₂` computed componentwise. -/
instance instPivotalCategory [RigidCategory C₁] [RigidCategory C₂]
    [TauCeti.PivotalCategory C₁] [TauCeti.PivotalCategory C₂] :
    TauCeti.PivotalCategory (TensorProdCat k C₁ C₂) where
  pivotalIso :=
    NatIso.ofComponents pivotalAppIso fun {X Y} f ↦ by
      induction f using TensorProduct.inductionOn with
      | add a b ha hb =>
        let a' : X ⟶ Y := a; let b' : X ⟶ Y := b
        change (a' + b') ≫ (pivotalAppIso Y).hom =
          (pivotalAppIso X).hom ≫ (TauCeti.doubleRightDualFunctor _).map (a' + b')
        have hmap : (TauCeti.doubleRightDualFunctor (TensorProdCat k C₁ C₂)).map (a' + b') =
            (TauCeti.doubleRightDualFunctor (TensorProdCat k C₁ C₂)).map a' +
            (TauCeti.doubleRightDualFunctor (TensorProdCat k C₁ C₂)).map b' := by
          simp only [TauCeti.doubleRightDualFunctor_map, TauCeti.rightAdjointMate_add]; rfl
        rw [hmap, Preadditive.add_comp, Preadditive.comp_add]; exact congrArg₂ (· + ·) ha hb
      | tmul f₁ f₂ =>
        change tmulHom (X := X) (Y := Y) f₁ f₂ ≫ (pivotalAppIso Y).hom =
          (pivotalAppIso X).hom ≫
            (TauCeti.doubleRightDualFunctor _).map (tmulHom (X := X) (Y := Y) f₁ f₂)
        rw [TauCeti.doubleRightDualFunctor_map, rightAdjointMate_tmul, rightAdjointMate_tmul]
        change tmulHom (X := X) (Y := Y) f₁ f₂ ≫ (isoMk _ _).hom =
          (isoMk _ _).hom ≫ tmulHom (X := (Xᘁ)ᘁ) (Y := (Yᘁ)ᘁ) (f₁ᘁᘁ) (f₂ᘁᘁ)
        simp [TauCeti.pivotalIsoApp_hom_naturality]
  pivotalIso_isMonoidal :=
    { unit := by
        rw [Functor.LaxMonoidal.id_ε, Category.id_comp,
          TauCeti.doubleRightDualFunctor_ε_eq_rightAdjointMate]
        change tmulHom (X := 𝟙_ _) (Y := ((𝟙_ (TensorProdCat k C₁ C₂))ᘁ)ᘁ)
            (TauCeti.pivotalIsoApp (𝟙_ C₁)).hom (TauCeti.pivotalIsoApp (𝟙_ C₂)).hom = _
        rw [rightDualUnitIso_inv_eq, rightDualUnitIso_hom_eq, rightAdjointMate_tmul,
          tmul_comp_tmul, TauCeti.pivotalIsoApp_unit_hom, TauCeti.pivotalIsoApp_unit_hom,
          TauCeti.doubleRightDualFunctor_ε_eq_rightAdjointMate,
          TauCeti.doubleRightDualFunctor_ε_eq_rightAdjointMate]
      tensor X Y := by
        rw [Functor.LaxMonoidal.id_μ, Category.id_comp, TauCeti.doubleRightDualFunctor_μ]
        change tmulHom (X := X ⊗ Y) (Y := ((X ⊗ Y)ᘁ)ᘁ)
            (TauCeti.pivotalIsoApp (X.fst ⊗ Y.fst)).hom
            (TauCeti.pivotalIsoApp (X.snd ⊗ Y.snd)).hom =
          ((pivotalAppIso X).hom ⊗ₘ (pivotalAppIso Y).hom) ≫
            (rightDualTensorIso Yᘁ Xᘁ).inv ≫ (rightDualTensorIso X Y).homᘁ
        rw [rightDualTensorIso_inv_eq, rightDualTensorIso_hom_eq, rightAdjointMate_tmul]
        change tmulHom (X := X ⊗ Y) (Y := ((X ⊗ Y)ᘁ)ᘁ) _ _ =
          ((isoMk _ _).hom ⊗ₘ (isoMk _ _).hom) ≫
            tmulHom (X := (Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ) (Y := (Yᘁ ⊗ Xᘁ)ᘁ) _ _ ≫
            tmulHom (X := (Yᘁ ⊗ Xᘁ)ᘁ) (Y := ((X ⊗ Y)ᘁ)ᘁ) _ _
        simp only [isoMk_hom, tensorHom_tmul, tmul_comp_tmul, TauCeti.pivotalIsoApp_tensor_hom,
          TauCeti.doubleRightDualFunctor_μ, rightDual_fst, rightDual_snd]; rfl }

@[simp] theorem pivotalIsoApp_hom_eq [RigidCategory C₁] [RigidCategory C₂]
    [TauCeti.PivotalCategory C₁] [TauCeti.PivotalCategory C₂] (X : TensorProdCat k C₁ C₂) :
    (TauCeti.pivotalIsoApp X).hom = tmulHom (X := X) (Y := (Xᘁ)ᘁ)
      (TauCeti.pivotalIsoApp X.fst).hom (TauCeti.pivotalIsoApp X.snd).hom := by
  rw [← TauCeti.pivotalIso_hom_app]; rfl

@[simp] theorem pivotalIsoApp_inv_eq [RigidCategory C₁] [RigidCategory C₂]
    [TauCeti.PivotalCategory C₁] [TauCeti.PivotalCategory C₂] (X : TensorProdCat k C₁ C₂) :
    (TauCeti.pivotalIsoApp X).inv = tmulHom (X := (Xᘁ)ᘁ) (Y := X)
      (TauCeti.pivotalIsoApp X.fst).inv (TauCeti.pivotalIsoApp X.snd).inv := by
  rw [← TauCeti.pivotalIso_inv_app]; rfl

/-- Left trace of a pure tensor in `TensorProdCat k C₁ C₂` is the tensor product of left traces. -/
@[simp] theorem leftTrace_tmul [RigidCategory C₁] [RigidCategory C₂]
    [TauCeti.PivotalCategory C₁] [TauCeti.PivotalCategory C₂]
    {X : TensorProdCat k C₁ C₂} (f₁ : X.fst ⟶ X.fst) (f₂ : X.snd ⟶ X.snd) :
    TauCeti.leftTrace (tmulHom (X := X) (Y := X) f₁ f₂) =
      tmulHom (X := 𝟙_ _) (Y := 𝟙_ _) (TauCeti.leftTrace f₁) (TauCeti.leftTrace f₂) := by
  simp only [TauCeti.leftTrace_eq_pivotalIsoApp, coevaluation_rightDual_eq, pivotalIsoApp_inv_eq,
    whiskerLeft_tmul, evaluation_rightDual_eq, tmul_comp_tmul, rightDual_fst, rightDual_snd]

/-- Right trace of a pure tensor in `TensorProdCat k C₁ C₂` is the tensor product of right
traces. -/
@[simp] theorem rightTrace_tmul [RigidCategory C₁] [RigidCategory C₂]
    [TauCeti.PivotalCategory C₁] [TauCeti.PivotalCategory C₂]
    {X : TensorProdCat k C₁ C₂} (f₁ : X.fst ⟶ X.fst) (f₂ : X.snd ⟶ X.snd) :
    TauCeti.rightTrace (tmulHom (X := X) (Y := X) f₁ f₂) =
      tmulHom (X := 𝟙_ _) (Y := 𝟙_ _) (TauCeti.rightTrace f₁) (TauCeti.rightTrace f₂) := by
  simp only [TauCeti.rightTrace_eq_pivotalIsoApp, coevaluation_rightDual_eq, pivotalIsoApp_hom_eq,
    whiskerRight_tmul, evaluation_rightDual_eq, tmul_comp_tmul, rightDual_fst, rightDual_snd]

/-- Spherical structure on `TensorProdCat k C₁ C₂`. -/
instance instSphericalCategory [RigidCategory C₁] [RigidCategory C₂]
    [TauCeti.PivotalCategory C₁] [TauCeti.PivotalCategory C₂]
    [TauCeti.SphericalCategory C₁] [TauCeti.SphericalCategory C₂] :
    TauCeti.SphericalCategory (TensorProdCat k C₁ C₂) where
  leftTrace_eq_rightTrace {X} f := by
    induction f using TensorProduct.inductionOn with
    | add a b ha hb => rw [TauCeti.leftTrace_add, TauCeti.rightTrace_add, ha, hb]
    | tmul f₁ f₂ =>
      change TauCeti.leftTrace (tmulHom (X := X) (Y := X) f₁ f₂) =
        TauCeti.rightTrace (tmulHom (X := X) (Y := X) f₁ f₂)
      rw [leftTrace_tmul, rightTrace_tmul, TauCeti.SphericalCategory.leftTrace_eq_rightTrace,
        TauCeti.SphericalCategory.leftTrace_eq_rightTrace]

/-- Trace of a pure tensor in `TensorProdCat k C₁ C₂` is the tensor product of component traces. -/
@[simp] theorem trace_tmul [RigidCategory C₁] [RigidCategory C₂]
    [TauCeti.PivotalCategory C₁] [TauCeti.PivotalCategory C₂]
    [TauCeti.SphericalCategory C₁] [TauCeti.SphericalCategory C₂]
    {X : TensorProdCat k C₁ C₂} (f₁ : X.fst ⟶ X.fst) (f₂ : X.snd ⟶ X.snd) :
    TauCeti.trace (tmulHom (X := X) (Y := X) f₁ f₂) =
      tmulHom (X := 𝟙_ _) (Y := 𝟙_ _) (TauCeti.trace f₁) (TauCeti.trace f₂) := by
  rw [TauCeti.trace_eq_leftTrace, TauCeti.trace_eq_leftTrace, TauCeti.trace_eq_leftTrace,
    leftTrace_tmul]

/-- Quantum dimensions in `TensorProdCat k C₁ C₂` factor as pure tensors. -/
@[simp] theorem quantumDim_mk [RigidCategory C₁] [RigidCategory C₂]
    [TauCeti.PivotalCategory C₁] [TauCeti.PivotalCategory C₂]
    [TauCeti.SphericalCategory C₁] [TauCeti.SphericalCategory C₂] (X₁ : C₁) (X₂ : C₂) :
    TauCeti.quantumDim (⟨X₁, X₂⟩ : TensorProdCat k C₁ C₂) =
      tmulHom (X := 𝟙_ _) (Y := 𝟙_ _) (TauCeti.quantumDim X₁) (TauCeti.quantumDim X₂) := by
  rw [← TauCeti.trace_id, ← TauCeti.trace_id, ← TauCeti.trace_id, id_eq_tmul, trace_tmul]

/-- Hopf links in `TensorProdCat k C₁ C₂` factor as pure tensors. -/
@[simp] theorem hopfLink_mk [BraidedCategory C₁] [BraidedCategory C₂]
    [RigidCategory C₁] [RigidCategory C₂]
    [TauCeti.PivotalCategory C₁] [TauCeti.PivotalCategory C₂]
    [TauCeti.SphericalCategory C₁] [TauCeti.SphericalCategory C₂]
    (X₁ Y₁ : C₁) (X₂ Y₂ : C₂) :
    hopfLink (⟨X₁, X₂⟩ : TensorProdCat k C₁ C₂) ⟨Y₁, Y₂⟩ =
      tmulHom (X := 𝟙_ _) (Y := 𝟙_ _) (hopfLink X₁ Y₁) (hopfLink X₂ Y₂) := by
  rw [hopfLink_def, hopfLink_def, hopfLink_def, braiding_hom_eq, braiding_hom_eq,
    tmul_comp_tmul, trace_tmul]

/-- The Drinfeld isomorphism of a braided rigid `TensorProdCat` acts componentwise. -/
theorem drinfeldIso_inv_eq [BraidedCategory C₁] [BraidedCategory C₂]
    [RigidCategory C₁] [RigidCategory C₂] (X : TensorProdCat k C₁ C₂) :
    (TauCeti.drinfeldIso X).inv = tmulHom (X := (Xᘁ)ᘁ) (Y := X) (TauCeti.drinfeldIso X.fst).inv
      (TauCeti.drinfeldIso X.snd).inv := by
  simp only [TauCeti.drinfeldIso_inv_eq, rightUnitor_inv_eq, coevaluation_rightDual_eq,
    whiskerLeft_tmul, associator_inv_eq, braiding_hom_eq, whiskerRight_tmul, associator_hom_eq,
    evaluation_rightDual_eq, rightUnitor_hom_eq, tmul_comp_tmul, rightDual_fst, rightDual_snd]

/-- The canonical balanced twist `balancedOfBraidedPivotal` of `TensorProdCat k C₁ C₂` factors as
the tensor product of the factor twists. -/
theorem balancedOfBraidedPivotal_twist_hom_app [BraidedCategory C₁] [BraidedCategory C₂]
    [RigidCategory C₁] [RigidCategory C₂]
    [TauCeti.PivotalCategory C₁] [TauCeti.PivotalCategory C₂] (X₁ : C₁) (X₂ : C₂) :
    (TauCeti.balancedOfBraidedPivotal (TensorProdCat k C₁ C₂)).twist.hom.app ⟨X₁, X₂⟩ =
      tmulHom (X := (⟨X₁, X₂⟩ : TensorProdCat k C₁ C₂)) (Y := ⟨X₁, X₂⟩)
        ((TauCeti.balancedOfBraidedPivotal C₁).twist.hom.app X₁)
        ((TauCeti.balancedOfBraidedPivotal C₂).twist.hom.app X₂) := by
  simp only [TauCeti.balancedOfBraidedPivotal_twist_hom_app, pivotalIsoApp_hom_eq,
    drinfeldIso_inv_eq, tmul_comp_tmul]

/-- Componentwise balanced structure on `TensorProdCat k C₁ C₂` from arbitrary balanced structures
on `C₁` and `C₂`. -/
instance instBalancedCategory [BraidedCategory C₁] [BraidedCategory C₂]
    [TauCeti.BalancedCategory C₁] [TauCeti.BalancedCategory C₂] :
    TauCeti.BalancedCategory (TensorProdCat k C₁ C₂) where
  twist :=
    NatIso.ofComponents
      (fun X ↦ isoMk (TauCeti.BalancedCategory.twist.app X.fst)
        (TauCeti.BalancedCategory.twist.app X.snd))
      fun {X Y} f ↦ by
        induction f using TensorProduct.inductionOn with
        | add a b ha hb =>
          let a' : X ⟶ Y := a; let b' : X ⟶ Y := b
          change (a' + b') ≫ _ = _ ≫ (a' + b')
          rw [Preadditive.add_comp, Preadditive.comp_add]; exact congrArg₂ (· + ·) ha hb
        | tmul f₁ f₂ =>
          change tmulHom (X := X) (Y := Y) f₁ f₂ ≫
              tmulHom (X := Y) (Y := Y) (TauCeti.BalancedCategory.twist.hom.app Y.fst)
                (TauCeti.BalancedCategory.twist.hom.app Y.snd) =
            tmulHom (X := X) (Y := X) (TauCeti.BalancedCategory.twist.hom.app X.fst)
              (TauCeti.BalancedCategory.twist.hom.app X.snd) ≫
              tmulHom (X := X) (Y := Y) f₁ f₂
          rw [tmul_comp_tmul, tmul_comp_tmul]
          have h1 := TauCeti.BalancedCategory.twist.hom.naturality f₁
          have h2 := TauCeti.BalancedCategory.twist.hom.naturality f₂
          dsimp only [Functor.id_map, Functor.id_obj] at h1 h2; rw [h1, h2]
  twist_tensor X Y := by
    change tmulHom (X := X ⊗ Y) (Y := X ⊗ Y)
        (TauCeti.BalancedCategory.twist.hom.app (X.fst ⊗ Y.fst))
        (TauCeti.BalancedCategory.twist.hom.app (X.snd ⊗ Y.snd)) =
      (tmulHom (X := X) (Y := X) (TauCeti.BalancedCategory.twist.hom.app X.fst)
          (TauCeti.BalancedCategory.twist.hom.app X.snd) ⊗ₘ
        tmulHom (X := Y) (Y := Y) (TauCeti.BalancedCategory.twist.hom.app Y.fst)
          (TauCeti.BalancedCategory.twist.hom.app Y.snd)) ≫
        (β_ X Y).hom ≫ (β_ Y X).hom
    rw [TauCeti.BalancedCategory.twist_tensor, TauCeti.BalancedCategory.twist_tensor]
    simp only [tensorHom_tmul, braiding_hom_eq, tmul_comp_tmul]

@[simp] theorem twist_hom_app_eq [BraidedCategory C₁] [BraidedCategory C₂]
    [TauCeti.BalancedCategory C₁] [TauCeti.BalancedCategory C₂] (X : TensorProdCat k C₁ C₂) :
    TauCeti.BalancedCategory.twist.hom.app X =
      tmulHom (X := X) (Y := X) (TauCeti.BalancedCategory.twist.hom.app X.fst)
        (TauCeti.BalancedCategory.twist.hom.app X.snd) := rfl

/-- Componentwise ribbon structure on `TensorProdCat k C₁ C₂`. -/
instance instRibbonCategory [BraidedCategory C₁] [BraidedCategory C₂]
    [RigidCategory C₁] [RigidCategory C₂]
    [TauCeti.BalancedCategory C₁] [TauCeti.BalancedCategory C₂]
    [TauCeti.RibbonCategory C₁] [TauCeti.RibbonCategory C₂] :
    TauCeti.RibbonCategory (TensorProdCat k C₁ C₂) where
  twist_rightDual X := by
    rw [twist_hom_app_eq, twist_hom_app_eq, rightAdjointMate_tmul]
    dsimp only [rightDual_fst, rightDual_snd]
    rw [TauCeti.RibbonCategory.twist_rightDual, TauCeti.RibbonCategory.twist_rightDual]

/-! ### 3. External Tensor Product of Frobenius Algebras -/

/-- External tensor product of internal monoid objects in `TensorProdCat k C₁ C₂`. -/
instance instMonObj (B₁ : C₁) (B₂ : C₂) [MonObj B₁] [MonObj B₂] :
    MonObj (⟨B₁, B₂⟩ : TensorProdCat k C₁ C₂) where
  one := tmulHom (X := 𝟙_ _) (Y := (⟨B₁, B₂⟩ : TensorProdCat k C₁ C₂)) η[B₁] η[B₂]
  mul := tmulHom (X := (⟨B₁, B₂⟩ : TensorProdCat k C₁ C₂) ⊗ ⟨B₁, B₂⟩) (Y := ⟨B₁, B₂⟩) μ[B₁] μ[B₂]
  one_mul := by
    change (tmulHom (X := 𝟙_ _) (Y := (⟨B₁, B₂⟩ : TensorProdCat k C₁ C₂)) η[B₁] η[B₂] ▷ _) ≫
      tmulHom (X := (⟨B₁, B₂⟩ : TensorProdCat k C₁ C₂) ⊗ ⟨B₁, B₂⟩) (Y := ⟨B₁, B₂⟩) μ[B₁] μ[B₂] = _
    simp [MonObj.one_mul]
  mul_one := by
    change (_ ◁ tmulHom (X := 𝟙_ _) (Y := (⟨B₁, B₂⟩ : TensorProdCat k C₁ C₂)) η[B₁] η[B₂]) ≫
      tmulHom (X := (⟨B₁, B₂⟩ : TensorProdCat k C₁ C₂) ⊗ ⟨B₁, B₂⟩) (Y := ⟨B₁, B₂⟩) μ[B₁] μ[B₂] = _
    simp [MonObj.mul_one]
  mul_assoc := by
    let B : TensorProdCat k C₁ C₂ := ⟨B₁, B₂⟩
    change (tmulHom (X := B ⊗ B) (Y := B) μ[B₁] μ[B₂] ▷ B) ≫
        tmulHom (X := B ⊗ B) (Y := B) μ[B₁] μ[B₂] =
      (α_ B B B).hom ≫ (B ◁ tmulHom (X := B ⊗ B) (Y := B) μ[B₁] μ[B₂]) ≫
        tmulHom (X := B ⊗ B) (Y := B) μ[B₁] μ[B₂]
    simp [MonObj.mul_assoc]

/-- External tensor product of internal comonoid objects in `TensorProdCat k C₁ C₂`. -/
instance instComonObj (B₁ : C₁) (B₂ : C₂) [ComonObj B₁] [ComonObj B₂] :
    ComonObj (⟨B₁, B₂⟩ : TensorProdCat k C₁ C₂) where
  counit := tmulHom (X := (⟨B₁, B₂⟩ : TensorProdCat k C₁ C₂)) (Y := 𝟙_ _) ε[B₁] ε[B₂]
  comul := tmulHom (X := (⟨B₁, B₂⟩ : TensorProdCat k C₁ C₂)) (Y := ⟨B₁, B₂⟩ ⊗ ⟨B₁, B₂⟩) Δ[B₁] Δ[B₂]
  counit_comul := by
    change tmulHom (X := (⟨B₁, B₂⟩ : TensorProdCat k C₁ C₂)) (Y := ⟨B₁, B₂⟩ ⊗ ⟨B₁, B₂⟩)
      Δ[B₁] Δ[B₂] ≫ (tmulHom (X := (⟨B₁, B₂⟩ : TensorProdCat k C₁ C₂)) (Y := 𝟙_ _) ε[B₁] ε[B₂] ▷ _)
      = _
    simp [ComonObj.counit_comul]
  comul_counit := by
    change tmulHom (X := (⟨B₁, B₂⟩ : TensorProdCat k C₁ C₂)) (Y := ⟨B₁, B₂⟩ ⊗ ⟨B₁, B₂⟩)
      Δ[B₁] Δ[B₂] ≫ (_ ◁ tmulHom (X := (⟨B₁, B₂⟩ : TensorProdCat k C₁ C₂)) (Y := 𝟙_ _) ε[B₁] ε[B₂])
      = _
    simp [ComonObj.comul_counit]
  comul_assoc := by
    change tmulHom (X := (⟨B₁, B₂⟩ : TensorProdCat k C₁ C₂)) (Y := ⟨B₁, B₂⟩ ⊗ ⟨B₁, B₂⟩)
        Δ[B₁] Δ[B₂] ≫ (_ ◁ tmulHom (X := (⟨B₁, B₂⟩ : TensorProdCat k C₁ C₂))
          (Y := ⟨B₁, B₂⟩ ⊗ ⟨B₁, B₂⟩) Δ[B₁] Δ[B₂]) =
      tmulHom (X := (⟨B₁, B₂⟩ : TensorProdCat k C₁ C₂)) (Y := ⟨B₁, B₂⟩ ⊗ ⟨B₁, B₂⟩) Δ[B₁] Δ[B₂] ≫
        (tmulHom (X := (⟨B₁, B₂⟩ : TensorProdCat k C₁ C₂)) (Y := ⟨B₁, B₂⟩ ⊗ ⟨B₁, B₂⟩)
          Δ[B₁] Δ[B₂] ▷ _) ≫ (α_ _ _ _).hom
    simp [ComonObj.comul_assoc]

@[simp] theorem one_eq_tmul (B₁ : C₁) (B₂ : C₂) [MonObj B₁] [MonObj B₂] :
    η[(⟨B₁, B₂⟩ : TensorProdCat k C₁ C₂)] =
      tmulHom (X := 𝟙_ _) (Y := ⟨B₁, B₂⟩) η[B₁] η[B₂] := rfl

@[simp] theorem mul_eq_tmul (B₁ : C₁) (B₂ : C₂) [MonObj B₁] [MonObj B₂] :
    μ[(⟨B₁, B₂⟩ : TensorProdCat k C₁ C₂)] =
      tmulHom (X := (⟨B₁, B₂⟩ : TensorProdCat k C₁ C₂) ⊗ ⟨B₁, B₂⟩) (Y := ⟨B₁, B₂⟩) μ[B₁] μ[B₂] :=
  rfl

@[simp] theorem counit_eq_tmul (B₁ : C₁) (B₂ : C₂) [ComonObj B₁] [ComonObj B₂] :
    ε[(⟨B₁, B₂⟩ : TensorProdCat k C₁ C₂)] =
      tmulHom (X := (⟨B₁, B₂⟩ : TensorProdCat k C₁ C₂)) (Y := 𝟙_ _) ε[B₁] ε[B₂] := rfl

@[simp] theorem comul_eq_tmul (B₁ : C₁) (B₂ : C₂) [ComonObj B₁] [ComonObj B₂] :
    Δ[(⟨B₁, B₂⟩ : TensorProdCat k C₁ C₂)] =
      tmulHom (X := (⟨B₁, B₂⟩ : TensorProdCat k C₁ C₂)) (Y := ⟨B₁, B₂⟩ ⊗ ⟨B₁, B₂⟩) Δ[B₁] Δ[B₂] :=
  rfl

/-- External tensor product of Frobenius monoid objects is a Frobenius monoid object. -/
instance instIsFrobeniusMonObj (B₁ : C₁) (B₂ : C₂) [MonObj B₁] [MonObj B₂]
    [ComonObj B₁] [ComonObj B₂] [IsFrobeniusMonObj B₁] [IsFrobeniusMonObj B₂] :
    IsFrobeniusMonObj (⟨B₁, B₂⟩ : TensorProdCat k C₁ C₂) where
  left_eq_right := by
    rw [FrobeniusMonObj.left_def, FrobeniusMonObj.right_def]
    simp only [comul_eq_tmul, mul_eq_tmul, whiskerRight_tmul, whiskerLeft_tmul,
      associator_hom_eq, associator_inv_eq, tmul_comp_tmul]
    congr 1 <;> exact IsFrobeniusMonObj.left_eq_right

/-- External tensor product of commutative monoid objects is commutative. -/
instance instIsCommMonObj [BraidedCategory C₁] [BraidedCategory C₂]
    (B₁ : C₁) (B₂ : C₂) [MonObj B₁] [MonObj B₂] [IsCommMonObj B₁] [IsCommMonObj B₂] :
    IsCommMonObj (⟨B₁, B₂⟩ : TensorProdCat k C₁ C₂) where
  mul_comm := by simp [IsCommMonObj.mul_comm]

/-- External tensor product of cocommutative comonoid objects is cocommutative. -/
instance instIsCommComonObj [BraidedCategory C₁] [BraidedCategory C₂]
    (B₁ : C₁) (B₂ : C₂) [ComonObj B₁] [ComonObj B₂] [IsCommComonObj B₁] [IsCommComonObj B₂] :
    IsCommComonObj (⟨B₁, B₂⟩ : TensorProdCat k C₁ C₂) where
  comul_comm := by simp [IsCommComonObj.comul_comm]

end Monoidal

end TensorProdCat

/-! ### 4. Convolution Algebra Factorization and `Mat_.embedding` Invariance -/

section ConvolutionFactorization

variable {k : Type w} [CommRing k] {C₁ : Type u₁} {C₂ : Type u₂}
variable [Category.{v₁} C₁] [Category.{v₂} C₂] [Preadditive C₁] [Preadditive C₂]
variable [Linear k C₁] [Linear k C₂] [MonoidalCategory C₁] [MonoidalCategory C₂]
variable [MonoidalPreadditive C₁] [MonoidalPreadditive C₂]
variable [MonoidalLinear k C₁] [MonoidalLinear k C₂]

/-- The convolution algebra of an external tensor product `⟨B₁, B₂⟩` in `TensorProdCat k C₁ C₂`
is canonically isomorphic as a $k$-algebra to `FrobConvEnd B₁ ⊗[k] FrobConvEnd B₂`. -/
def frobConvEndTensorEquiv (B₁ : C₁) (B₂ : C₂)
    [MonObj B₁] [MonObj B₂] [ComonObj B₁] [ComonObj B₂] :
    FrobConvEnd (⟨B₁, B₂⟩ : TensorProdCat k C₁ C₂) ≃ₐ[k]
      FrobConvEnd B₁ ⊗[k] FrobConvEnd B₂ :=
  let B : TensorProdCat k C₁ C₂ := ⟨B₁, B₂⟩
  let eLin : (FrobConvEnd B₁ ⊗[k] FrobConvEnd B₂) ≃ₗ[k] FrobConvEnd B :=
    (TensorProduct.congr (FrobConvEnd.homLinearEquiv k) (FrobConvEnd.homLinearEquiv k)).trans
      (FrobConvEnd.homLinearEquiv (B := B) k).symm
  (Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct eLin
    (fun f₁ g₁ f₂ g₂ ↦ by
      apply FrobConvEnd.ext
      change TensorProdCat.tmulHom (X := B) (Y := B)
          (Δ[B₁] ≫ (f₁.hom ⊗ₘ g₁.hom) ≫ μ[B₁]) (Δ[B₂] ≫ (f₂.hom ⊗ₘ g₂.hom) ≫ μ[B₂]) =
        Δ[B] ≫ (TensorProdCat.tmulHom (X := B) (Y := B) f₁.hom f₂.hom ⊗ₘ
          TensorProdCat.tmulHom (X := B) (Y := B) g₁.hom g₂.hom) ≫ μ[B]
      simp only [B, TensorProdCat.comul_eq_tmul, TensorProdCat.mul_eq_tmul,
        TensorProdCat.tensorHom_tmul, TensorProdCat.tmul_comp_tmul])
    (by
      apply FrobConvEnd.ext
      change TensorProdCat.tmulHom (X := B) (Y := B) (ε[B₁] ≫ η[B₁]) (ε[B₂] ≫ η[B₂]) = ε[B] ≫ η[B]
      simp only [B, TensorProdCat.counit_eq_tmul, TensorProdCat.one_eq_tmul,
        TensorProdCat.tmul_comp_tmul])).symm

@[simp] theorem frobConvEndTensorEquiv_symm_tmul (B₁ : C₁) (B₂ : C₂)
    [MonObj B₁] [MonObj B₂] [ComonObj B₁] [ComonObj B₂]
    (f₁ : FrobConvEnd B₁) (f₂ : FrobConvEnd B₂) :
    (frobConvEndTensorEquiv (k := k) B₁ B₂).symm (f₁ ⊗ₜ[k] f₂) =
      FrobConvEnd.of (TensorProdCat.tmulHom (X := ⟨B₁, B₂⟩) (Y := ⟨B₁, B₂⟩) f₁.hom f₂.hom) := rfl

@[simp] theorem frobConvEndTensorEquiv_of_tmul (B₁ : C₁) (B₂ : C₂)
    [MonObj B₁] [MonObj B₂] [ComonObj B₁] [ComonObj B₂] (f₁ : B₁ ⟶ B₁) (f₂ : B₂ ⟶ B₂) :
    frobConvEndTensorEquiv (k := k) B₁ B₂
        (FrobConvEnd.of (TensorProdCat.tmulHom (X := ⟨B₁, B₂⟩) (Y := ⟨B₁, B₂⟩) f₁ f₂)) =
      FrobConvEnd.of f₁ ⊗ₜ[k] FrobConvEnd.of f₂ := by
  apply (frobConvEndTensorEquiv (k := k) B₁ B₂).symm.injective; simp

/-- Multiplicativity of the convolution trace on pure tensors in `TensorProdCat k C₁ C₂`. -/
theorem convTrace_tensorProd {B₁ : C₁} {B₂ : C₂}
    [MonObj B₁] [MonObj B₂] [ComonObj B₁] [ComonObj B₂]
    (e₁ : End (𝟙_ C₁) ≃ₐ[k] k) (e₂ : End (𝟙_ C₂) ≃ₐ[k] k)
    (e₁₂ : End (𝟙_ (TensorProdCat k C₁ C₂)) ≃ₐ[k] k)
    (he₁₂ : ∀ (u₁ : 𝟙_ C₁ ⟶ 𝟙_ C₁) (u₂ : 𝟙_ C₂ ⟶ 𝟙_ C₂),
      e₁₂ (End.of (TensorProdCat.tmulHom (X := 𝟙_ _) (Y := 𝟙_ _) u₁ u₂)) =
        e₁ (End.of u₁) * e₂ (End.of u₂))
    (f₁ : B₁ ⟶ B₁) (f₂ : B₂ ⟶ B₂) :
    convTrace e₁₂
        (FrobConvEnd.of (TensorProdCat.tmulHom (X := ⟨B₁, B₂⟩) (Y := ⟨B₁, B₂⟩) f₁ f₂)) =
      convTrace e₁ (FrobConvEnd.of f₁) * convTrace e₂ (FrobConvEnd.of f₂) := by
  simp only [convTrace_of, TensorProdCat.one_eq_tmul, TensorProdCat.counit_eq_tmul,
    TensorProdCat.tmul_comp_tmul]
  exact he₁₂ _ _

end ConvolutionFactorization

section MatEmbeddingFrobenius

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- Transport of a monoid object along the strong monoidal embedding `Mat_.embedding C`. -/
@[instance_reducible]
def matEmbeddingMonObj (B : C) [MonObj B] : MonObj ((Mat_.embedding C).obj B) :=
  Functor.monObjObj (F := Mat_.embedding C) B

/-- Transport of a comonoid object along the strong monoidal embedding `Mat_.embedding C`. -/
@[instance_reducible]
def matEmbeddingComonObj (B : C) [ComonObj B] : ComonObj ((Mat_.embedding C).obj B) :=
  Functor.obj.instComonObj B (Mat_.embedding C)

/-- `Mat_.embedding C` preserves Frobenius monoid objects. -/
theorem isFrobeniusMonObj_matEmbedding (B : C) [MonObj B] [ComonObj B] [IsFrobeniusMonObj B] :
    let _ := matEmbeddingMonObj B
    let _ := matEmbeddingComonObj B
    IsFrobeniusMonObj ((Mat_.embedding C).obj B) := by
  let _ := matEmbeddingMonObj B; let _ := matEmbeddingComonObj B
  let E := Mat_.embedding C
  have hμL {X Y Z : C} (f : X ⟶ Y) :
      E.map f ▷ E.obj Z ≫ Functor.LaxMonoidal.μ E Y Z =
        Functor.LaxMonoidal.μ E X Z ≫ E.map (f ▷ Z) := by
    simpa only [Functor.map_id, tensorHom_id] using Functor.LaxMonoidal.μ_natural E f (𝟙 Z)
  have hμR {X Y Z : C} (g : Y ⟶ Z) :
      E.obj X ◁ E.map g ≫ Functor.LaxMonoidal.μ E X Z =
        Functor.LaxMonoidal.μ E X Y ≫ E.map (X ◁ g) := by
    simpa only [Functor.map_id, id_tensorHom] using Functor.LaxMonoidal.μ_natural E (𝟙 X) g
  have hδL {X Y Z : C} (f : X ⟶ Y) :
      Functor.OplaxMonoidal.δ E X Z ≫ E.map f ▷ E.obj Z =
        E.map (f ▷ Z) ≫ Functor.OplaxMonoidal.δ E Y Z := by
    simpa only [Functor.map_id, tensorHom_id] using Functor.OplaxMonoidal.δ_natural E f (𝟙 Z)
  have hδR {X Y Z : C} (g : Y ⟶ Z) :
      Functor.OplaxMonoidal.δ E X Y ≫ E.obj X ◁ E.map g =
        E.map (X ◁ g) ≫ Functor.OplaxMonoidal.δ E X Z := by
    simpa only [Functor.map_id, id_tensorHom] using Functor.OplaxMonoidal.δ_natural E (𝟙 X) g
  have hL : FrobeniusMonObj.left (E.obj B) =
      Functor.LaxMonoidal.μ E B B ≫ E.map (FrobeniusMonObj.left B) ≫
        Functor.OplaxMonoidal.δ E B B := by
    rw [FrobeniusMonObj.left_def, FrobeniusMonObj.left_def]
    change (E.map Δ[B] ≫ Functor.OplaxMonoidal.δ E B B) ▷ E.obj B ≫
        (α_ (E.obj B) (E.obj B) (E.obj B)).hom ≫
        E.obj B ◁ (Functor.LaxMonoidal.μ E B B ≫ E.map μ[B]) = _
    have hmid : Functor.OplaxMonoidal.δ E B B ▷ E.obj B ≫ (α_ (E.obj B) (E.obj B) (E.obj B)).hom ≫
          E.obj B ◁ Functor.LaxMonoidal.μ E B B =
        Functor.LaxMonoidal.μ E (B ⊗ B) B ≫ E.map (α_ B B B).hom ≫
          Functor.OplaxMonoidal.δ E B (B ⊗ B) := by
      rw [← cancel_epi (Functor.LaxMonoidal.μ E B B ▷ E.obj B), ← comp_whiskerRight_assoc,
        Functor.Monoidal.μ_δ, id_whiskerRight, Category.id_comp,
        ← cancel_mono (Functor.LaxMonoidal.μ E B (B ⊗ B)), Category.assoc, Category.assoc,
        Category.assoc, Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]
      exact (Functor.LaxMonoidal.associativity E B B B).symm
    calc (E.map Δ[B] ≫ Functor.OplaxMonoidal.δ E B B) ▷ E.obj B ≫
            (α_ (E.obj B) (E.obj B) (E.obj B)).hom ≫
            E.obj B ◁ (Functor.LaxMonoidal.μ E B B ≫ E.map μ[B])
        = E.map Δ[B] ▷ E.obj B ≫ (Functor.OplaxMonoidal.δ E B B ▷ E.obj B ≫
            (α_ (E.obj B) (E.obj B) (E.obj B)).hom ≫ E.obj B ◁ Functor.LaxMonoidal.μ E B B) ≫
            E.obj B ◁ E.map μ[B] := by
          simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = E.map Δ[B] ▷ E.obj B ≫ (Functor.LaxMonoidal.μ E (B ⊗ B) B ≫ E.map (α_ B B B).hom ≫
            Functor.OplaxMonoidal.δ E B (B ⊗ B)) ≫ E.obj B ◁ E.map μ[B] := by rw [hmid]
      _ = Functor.LaxMonoidal.μ E B B ≫ E.map (Δ[B] ▷ B) ≫ E.map (α_ B B B).hom ≫
            E.map (B ◁ μ[B]) ≫ Functor.OplaxMonoidal.δ E B B := by
          simp only [Category.assoc, hδR]; rw [← Category.assoc, hμL, Category.assoc]
      _ = _ := by simp only [Functor.map_comp, Category.assoc]
  have hR : FrobeniusMonObj.right (E.obj B) =
      Functor.LaxMonoidal.μ E B B ≫ E.map (FrobeniusMonObj.right B) ≫
        Functor.OplaxMonoidal.δ E B B := by
    rw [FrobeniusMonObj.right_def, FrobeniusMonObj.right_def]
    change E.obj B ◁ (E.map Δ[B] ≫ Functor.OplaxMonoidal.δ E B B) ≫
        (α_ (E.obj B) (E.obj B) (E.obj B)).inv ≫
        (Functor.LaxMonoidal.μ E B B ≫ E.map μ[B]) ▷ E.obj B = _
    have hmid : E.obj B ◁ Functor.OplaxMonoidal.δ E B B ≫ (α_ (E.obj B) (E.obj B) (E.obj B)).inv ≫
          Functor.LaxMonoidal.μ E B B ▷ E.obj B =
        Functor.LaxMonoidal.μ E B (B ⊗ B) ≫ E.map (α_ B B B).inv ≫
          Functor.OplaxMonoidal.δ E (B ⊗ B) B := by
      rw [← cancel_epi (E.obj B ◁ Functor.LaxMonoidal.μ E B B),
        ← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.μ_δ, whiskerLeft_id,
        Category.id_comp, ← cancel_mono (Functor.LaxMonoidal.μ E (B ⊗ B) B), Category.assoc,
        Category.assoc, Category.assoc, Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]
      exact (Functor.LaxMonoidal.associativity_inv E B B B).symm
    calc E.obj B ◁ (E.map Δ[B] ≫ Functor.OplaxMonoidal.δ E B B) ≫
            (α_ (E.obj B) (E.obj B) (E.obj B)).inv ≫
            (Functor.LaxMonoidal.μ E B B ≫ E.map μ[B]) ▷ E.obj B
        = E.obj B ◁ E.map Δ[B] ≫ (E.obj B ◁ Functor.OplaxMonoidal.δ E B B ≫
            (α_ (E.obj B) (E.obj B) (E.obj B)).inv ≫ Functor.LaxMonoidal.μ E B B ▷ E.obj B) ≫
            E.map μ[B] ▷ E.obj B := by
          simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = E.obj B ◁ E.map Δ[B] ≫ (Functor.LaxMonoidal.μ E B (B ⊗ B) ≫ E.map (α_ B B B).inv ≫
            Functor.OplaxMonoidal.δ E (B ⊗ B) B) ≫ E.map μ[B] ▷ E.obj B := by rw [hmid]
      _ = Functor.LaxMonoidal.μ E B B ≫ E.map (B ◁ Δ[B]) ≫ E.map (α_ B B B).inv ≫
            E.map (μ[B] ▷ B) ≫ Functor.OplaxMonoidal.δ E B B := by
          simp only [Category.assoc, hδL]; rw [← Category.assoc, hμR, Category.assoc]
      _ = _ := by simp only [Functor.map_comp, Category.assoc]
  exact ⟨by rw [hL, hR, IsFrobeniusMonObj.left_eq_right]⟩

/-- `Mat_.embedding C` preserves commutative monoid objects. -/
theorem isCommMonObj_matEmbedding [BraidedCategory C] (B : C) [MonObj B] [IsCommMonObj B] :
    let _ := matEmbeddingMonObj B
    IsCommMonObj ((Mat_.embedding C).obj B) := by
  let _ := matEmbeddingMonObj B
  constructor
  change (β_ ((Mat_.embedding C).obj B) ((Mat_.embedding C).obj B)).hom ≫
      Functor.LaxMonoidal.μ (Mat_.embedding C) B B ≫ (Mat_.embedding C).map μ[B] =
    Functor.LaxMonoidal.μ (Mat_.embedding C) B B ≫ (Mat_.embedding C).map μ[B]
  rw [← Category.assoc, ← Functor.LaxBraided.braided, Category.assoc, ← Functor.map_comp,
    IsCommMonObj.mul_comm]

/-- `Mat_.embedding C` preserves cocommutative comonoid objects. -/
theorem isCommComonObj_matEmbedding [BraidedCategory C] (B : C) [ComonObj B] [IsCommComonObj B] :
    let _ := matEmbeddingComonObj B
    IsCommComonObj ((Mat_.embedding C).obj B) := by
  let _ := matEmbeddingComonObj B
  constructor
  change ((Mat_.embedding C).map Δ[B] ≫ Functor.OplaxMonoidal.δ (Mat_.embedding C) B B) ≫
      (β_ ((Mat_.embedding C).obj B) ((Mat_.embedding C).obj B)).hom =
    (Mat_.embedding C).map Δ[B] ≫ Functor.OplaxMonoidal.δ (Mat_.embedding C) B B
  have hδ : Functor.OplaxMonoidal.δ (Mat_.embedding C) B B ≫
      (β_ ((Mat_.embedding C).obj B) ((Mat_.embedding C).obj B)).hom =
      (Mat_.embedding C).map (β_ B B).hom ≫ Functor.OplaxMonoidal.δ (Mat_.embedding C) B B := by
    rw [← cancel_mono (Functor.LaxMonoidal.μ (Mat_.embedding C) B B), Category.assoc,
      Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id, ← Functor.LaxBraided.braided,
      Functor.Monoidal.δ_μ_assoc]
  rw [Category.assoc, hδ, ← Functor.map_comp_assoc, IsCommComonObj.comul_comm]

/-- `Mat_.embedding C` induces a $k$-algebra isomorphism on convolution endomorphism algebras. -/
def frobConvEndEmbeddingEquiv {k : Type w} [CommSemiring k] [Linear k C] [MonoidalLinear k C]
    (B : C) [MonObj B] [ComonObj B] :
    let _ := matEmbeddingMonObj B
    let _ := matEmbeddingComonObj B
    FrobConvEnd ((Mat_.embedding C).obj B) ≃ₐ[k] FrobConvEnd B := by
  let _ := matEmbeddingMonObj B; let _ := matEmbeddingComonObj B
  let E := Mat_.embedding C
  have hmul (f g : B ⟶ B) :
      E.map (Δ[B] ≫ (f ⊗ₘ g) ≫ μ[B]) = Δ[E.obj B] ≫ (E.map f ⊗ₘ E.map g) ≫ μ[E.obj B] := by
    change E.map (Δ[B] ≫ (f ⊗ₘ g) ≫ μ[B]) = (E.map Δ[B] ≫ Functor.OplaxMonoidal.δ E B B) ≫
      (E.map f ⊗ₘ E.map g) ≫ Functor.LaxMonoidal.μ E B B ≫ E.map μ[B]
    simp only [Functor.map_comp, Category.assoc]
    rw [← Category.assoc (E.map f ⊗ₘ E.map g), Functor.LaxMonoidal.μ_natural,
      Category.assoc, Functor.Monoidal.δ_μ_assoc]
  have hone : E.map (ε[B] ≫ η[B]) = ε[E.obj B] ≫ η[E.obj B] := by
    change E.map (ε[B] ≫ η[B]) =
      (E.map ε[B] ≫ Functor.OplaxMonoidal.η E) ≫ Functor.LaxMonoidal.ε E ≫ E.map η[B]
    rw [Functor.map_comp, Category.assoc, Functor.Monoidal.η_ε_assoc]
  refine (AlgEquiv.ofBijective
    ({ toFun := fun g ↦ FrobConvEnd.of (E.map g.hom)
       map_one' := by apply FrobConvEnd.ext; exact hone
       map_mul' := fun f g ↦ by apply FrobConvEnd.ext; exact hmul f.hom g.hom
       map_zero' := by apply FrobConvEnd.ext; exact E.map_zero B B
       map_add' := fun f g ↦ by apply FrobConvEnd.ext; exact E.map_add
       commutes' := fun r ↦ by
         apply FrobConvEnd.ext
         change E.map (r • (ε[B] ≫ η[B])) = r • (ε[E.obj B] ≫ η[E.obj B])
         rw [E.map_smul, hone] } : FrobConvEnd B →ₐ[k] FrobConvEnd (E.obj B))
    ⟨fun f g h ↦ by apply FrobConvEnd.ext; exact E.map_injective (congrArg FrobConvEnd.hom h),
     fun f ↦ ⟨FrobConvEnd.of (f.hom PUnit.unit PUnit.unit), by
       apply FrobConvEnd.ext; ext ⟨⟩ ⟨⟩
       exact Mat_.embedding_map_apply (f.hom PUnit.unit PUnit.unit) PUnit.unit PUnit.unit⟩⟩).symm

end MatEmbeddingFrobenius

/-! ### 5. Balanced and Ribbon Structures on `DeligneTensorProd` and Modular Realization Closure -/

/-- The additive Deligne tensor product $C_1 \boxtimes_k C_2 \coloneqq \mathrm{Mat}(C_1
\boxtimes_k^{\mathrm{pre}} C_2)$ of two $k$-linear categories. -/
abbrev DeligneTensorProd (k : Type w) [CommRing k] (C₁ : Type u₁) (C₂ : Type u₂) :=
  Mat_ (TensorProdCat k C₁ C₂)

section DeligneBalancedRibbon

variable {k : Type w} [CommRing k] {C₁ : Type u₁} {C₂ : Type u₂}
variable [Category.{v₁} C₁] [Category.{v₂} C₂] [Preadditive C₁] [Preadditive C₂]
variable [Linear k C₁] [Linear k C₂] [MonoidalCategory C₁] [MonoidalCategory C₂]
variable [MonoidalPreadditive C₁] [MonoidalPreadditive C₂]
variable [MonoidalLinear k C₁] [MonoidalLinear k C₂] [BraidedCategory C₁] [BraidedCategory C₂]

/-- Diagonal twist automorphism of an object `M : DeligneTensorProd k C₁ C₂`. -/
def deligneTwistIso (M : DeligneTensorProd k C₁ C₂) [TauCeti.BalancedCategory C₁]
    [TauCeti.BalancedCategory C₂] : M ≅ M :=
  Mat_.isoOfEquiv (M := M) (N := M) (Equiv.refl M.ι) fun i ↦
    (TauCeti.BalancedCategory.twist (C := TensorProdCat k C₁ C₂)).app (M.X i)

/-- Diagonal balanced structure on `DeligneTensorProd k C₁ C₂` lifted from arbitrary balanced
structures on `C₁` and `C₂`. -/
instance deligneProdBalancedCategory [TauCeti.BalancedCategory C₁] [TauCeti.BalancedCategory C₂] :
    TauCeti.BalancedCategory (DeligneTensorProd k C₁ C₂) where
  twist :=
    NatIso.ofComponents (fun M ↦ deligneTwistIso (k := k) (C₁ := C₁) (C₂ := C₂) M) fun {M N} f ↦ by
      rw [← Iso.eq_comp_inv, Category.assoc]
      ext i j
      refine Eq.trans ?_
        (Mat_.isoOfEquiv_hom_comp_apply (M := M) (N := M) (Equiv.refl M.ι)
          (fun r ↦ (TauCeti.BalancedCategory.twist (C := TensorProdCat k C₁ C₂)).app (M.X r))
          (f ≫ (deligneTwistIso N).inv) i j).symm
      refine Eq.trans ?_ (congrArg
        (((TauCeti.BalancedCategory.twist (C := TensorProdCat k C₁ C₂)).app (M.X i)).hom ≫ ·)
        (Mat_.comp_isoOfEquiv_inv_apply (M := N) (N := N) (Equiv.refl N.ι)
          (fun r ↦ (TauCeti.BalancedCategory.twist (C := TensorProdCat k C₁ C₂)).app (N.X r))
          f i j).symm)
      have hnat := TauCeti.BalancedCategory.twist.hom.naturality (f i j)
      have hinv : TauCeti.BalancedCategory.twist.hom.app (N.X j) ≫
          TauCeti.BalancedCategory.twist.inv.app (N.X j) = 𝟙 (N.X j) :=
        TauCeti.BalancedCategory.twist.hom_inv_id_app (N.X j)
      dsimp only [Functor.id_map, Functor.id_obj] at hnat hinv
      change f i j = TauCeti.BalancedCategory.twist.hom.app (M.X i) ≫
        f i j ≫ TauCeti.BalancedCategory.twist.inv.app (N.X j)
      rw [← Category.assoc, ← hnat, Category.assoc, hinv, Category.comp_id]
  twist_tensor M N := by
    classical
    change (deligneTwistIso (M ⊗ N)).hom =
      ((deligneTwistIso M).hom ⊗ₘ (deligneTwistIso N).hom) ≫ (β_ M N).hom ≫ (β_ N M).hom
    rw [← Category.comp_id (deligneTwistIso (M ⊗ N)).hom, ← Category.comp_id (β_ N M).hom]
    ext ⟨i, j⟩ ⟨a, b⟩
    have hL : ((deligneTwistIso (M ⊗ N)).hom ≫ 𝟙 (M ⊗ N)) (i, j) (a, b) =
        TauCeti.BalancedCategory.twist.hom.app (M.X i ⊗ N.X j) ≫ (𝟙 (M ⊗ N)) (i, j) (a, b) :=
      Mat_.isoOfEquiv_hom_comp_apply (M := M ⊗ N) (N := M ⊗ N) (Equiv.refl (M.ι × N.ι))
        (fun p ↦ (TauCeti.BalancedCategory.twist (C := TensorProdCat k C₁ C₂)).app
          ((M ⊗ N).X p)) (𝟙 (M ⊗ N)) (i, j) (a, b)
    have hR : (((deligneTwistIso M).hom ⊗ₘ (deligneTwistIso N).hom) ≫
          (β_ M N).hom ≫ (β_ N M).hom ≫ 𝟙 (M ⊗ N)) (i, j) (a, b) =
        ((TauCeti.BalancedCategory.twist.hom.app (M.X i) ⊗ₘ
            TauCeti.BalancedCategory.twist.hom.app (N.X j)) ≫
          (β_ (M.X i) (N.X j)).hom ≫ (β_ (N.X j) (M.X i)).hom ≫ (𝟙 (M ⊗ N)) (i, j) (a, b)) := by
      dsimp only [deligneTwistIso]
      rw [tensorHom_def, Category.assoc,
        Mat_.isoOfEquiv_hom_whiskerRight_comp_apply (M₁ := M) (M₂ := M) (Equiv.refl M.ι)
          (fun r ↦ (TauCeti.BalancedCategory.twist (C := TensorProdCat k C₁ C₂)).app (M.X r)) N,
        Mat_.whiskerLeft_isoOfEquiv_hom_comp_apply M (N₁ := N) (N₂ := N) (Equiv.refl N.ι)
          (fun r ↦ (TauCeti.BalancedCategory.twist (C := TensorProdCat k C₁ C₂)).app (N.X r)),
        Mat_.g2_braid_hom_comp_ap, Mat_.g2_braid_hom_comp_ap]
      simp only [Equiv.refl_apply, ← tensorHom_def_assoc]
      rfl
    rw [hL, hR, TauCeti.BalancedCategory.twist_tensor]; simp only [Category.assoc]

@[simp] theorem deligneProd_twist_hom_app_embedding [TauCeti.BalancedCategory C₁]
    [TauCeti.BalancedCategory C₂] (X : TensorProdCat k C₁ C₂) :
    TauCeti.BalancedCategory.twist.hom.app ((Mat_.embedding (TensorProdCat k C₁ C₂)).obj X) =
      (Mat_.embedding (TensorProdCat k C₁ C₂)).map (TauCeti.BalancedCategory.twist.hom.app X) := by
  ext u v
  change (deligneTwistIso ((Mat_.embedding (TensorProdCat k C₁ C₂)).obj X)).hom u v = _
  cases u; cases v
  exact (Mat_.isoOfEquiv_hom_apply_self _ _ _).trans
    (Mat_.embedding_map_apply _ PUnit.unit PUnit.unit).symm

/-- Ribbon structure on `DeligneTensorProd k C₁ C₂` lifted from ribbon structures on `C₁` and
`C₂`. -/
instance deligneProdRibbonCategory [RigidCategory C₁] [RigidCategory C₂]
    [TauCeti.BalancedCategory C₁] [TauCeti.BalancedCategory C₂]
    [TauCeti.RibbonCategory C₁] [TauCeti.RibbonCategory C₂] :
    TauCeti.RibbonCategory (DeligneTensorProd k C₁ C₂) where
  twist_rightDual M := by
    classical
    change (deligneTwistIso (Mᘁ)).hom = ((deligneTwistIso M).hom)ᘁ
    ext i j
    rw [Mat_.rightAdjointMate_apply]
    have hL : (deligneTwistIso (Mᘁ)).hom i j =
        @dite ((Mᘁ).X i ⟶ (Mᘁ).X j) (i = j) (Classical.propDecidable _)
          (fun h ↦ TauCeti.BalancedCategory.twist.hom.app ((M.X i)ᘁ) ≫
            eqToHom (congrArg (Mᘁ).X h)) (fun _ ↦ 0) :=
      Mat_.isoOfEquiv_hom_apply (M := Mᘁ) (N := Mᘁ) (Equiv.refl M.ι)
        (fun r ↦ (TauCeti.BalancedCategory.twist (C := TensorProdCat k C₁ C₂)).app ((Mᘁ).X r)) i j
    have hR : (deligneTwistIso M).hom j i =
        @dite (M.X j ⟶ M.X i) (j = i) (Classical.propDecidable _)
          (fun h ↦ TauCeti.BalancedCategory.twist.hom.app (M.X j) ≫
            eqToHom (congrArg M.X h)) (fun _ ↦ 0) :=
      Mat_.isoOfEquiv_hom_apply (M := M) (N := M) (Equiv.refl M.ι)
        (fun r ↦ (TauCeti.BalancedCategory.twist (C := TensorProdCat k C₁ C₂)).app (M.X r)) j i
    rw [hL, hR]
    by_cases hij : i = j
    · subst hij; simp [TauCeti.RibbonCategory.twist_rightDual]
    · simp [hij, Ne.symm hij]

end DeligneBalancedRibbon

end CategoryTheory
