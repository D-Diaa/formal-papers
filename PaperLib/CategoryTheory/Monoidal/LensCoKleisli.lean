module

public import PaperLib.CategoryTheory.Monoidal.MonoidalLens
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Comon_
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# CoKleisli Category of Backward-Monad Lenses and Concrete Witnesses

This module develops the coKleisli category `CategoryTheory.LensCokl C T` of backward-monad
lenses for a strong monad `T` over a symmetric monoidal category `C`.

## Main declarations

1. `CategoryTheory.LensCokl`: objects wrapping `MonoidalLens C`, morphisms whose backward maps
   land in `T.monad`, pure chart constructors `ofPair` and `ofPairIso`, and the `Category`
   instance.
2. Symmetric monoidal structure on `LensCokl C T.toStrongMonad` for any braided monoidal monad
   `T : MonoidalMonad C` (`[T.IsBraided]`), via `MonoidalCategory`, `BraidedCategory`, and
   `SymmetricCategory` instances, together with the canonical strong symmetric monoidal
   output-inclusion functor `LensCokl.outpInclusion : C ⥤ LensCokl C T.toStrongMonad` when `C`
   is cartesian symmetric monoidal.
3. Concrete non-degenerate witnesses in `Type 0` built from `Bool`, `ℕ`, the identity monoidal
   monad, the commutative writer monoidal monad on `(ℕ, 0, +)`, and `LensCokl.outpInclusion`.

All proofs rely only on standard Lean axioms.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory BraidedCategory
open scoped ComonObj MonObj

/-! ### Private coherence helpers -/

section PrivateHelpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

private lemma comp_tensorHom_eq {A B C' D E : C} (u : A ⟶ B) (v : B ⟶ C') (w : D ⟶ E) :
    (u ≫ v) ⊗ₘ w = (u ▷ D) ≫ (v ⊗ₘ w) := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]

private lemma tensorHom_comp_eq {A B C' D E : C} (w : A ⟶ B) (u : C' ⟶ D) (v : D ⟶ E) :
    w ⊗ₘ (u ≫ v) = (A ◁ u) ≫ (w ⊗ₘ v) := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]

private lemma comon_assoc_prefix {X Y Z W : C} [ComonObj X] [ComonObj Y]
    (p : X ⟶ Y) [IsComonHom p] (q : Y ⊗ Z ⟶ W) :
    (Δ[X] ▷ Z) ≫ (α_ X X Z).hom ≫ (X ◁ (p ▷ Z ≫ q)) ≫ (Δ[X] ▷ W) ≫ (α_ X X W).hom ≫
      (X ◁ (p ▷ W)) =
      (Δ[X] ▷ Z) ≫ (α_ X X Z).hom ≫ (X ◁ (p ▷ Z)) ≫ (X ◁ (Δ[Y] ▷ Z)) ≫
        (X ◁ (α_ Y Y Z).hom) ≫ (X ◁ (Y ◁ q)) := by
  have hmid : ((p ⊗ₘ p) ▷ Z) ≫ (α_ Y Y Z).hom ≫ (Y ◁ q) =
      (α_ X X Z).hom ≫ (X ◁ (p ▷ Z ≫ q)) ≫ (p ▷ W) := by
    rw [tensorHom_def, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
      associator_naturality_left_assoc, ← MonoidalCategory.whiskerLeft_comp, whisker_exchange]
  calc
    (Δ[X] ▷ Z) ≫ (α_ X X Z).hom ≫ (X ◁ (p ▷ Z ≫ q)) ≫ (Δ[X] ▷ W) ≫ (α_ X X W).hom ≫
        (X ◁ (p ▷ W))
        = ((Δ[X] ≫ (Δ[X] ▷ X)) ▷ Z) ≫ (α_ (X ⊗ X) X Z).hom ≫ (α_ X X (X ⊗ Z)).hom ≫
            (X ◁ (X ◁ (p ▷ Z ≫ q))) ≫ (X ◁ (p ▷ W)) := by
          rw [whisker_exchange_assoc, associator_naturality_right_assoc,
            ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc]
    _ = ((Δ[X] ≫ (Δ[X] ▷ X)) ▷ Z) ≫ ((α_ X X X).hom ▷ Z) ≫ (α_ X (X ⊗ X) Z).hom ≫
            (X ◁ (α_ X X Z).hom) ≫ (X ◁ (X ◁ (p ▷ Z ≫ q))) ≫ (X ◁ (p ▷ W)) := by
          rw [pentagon_assoc]
    _ = ((Δ[X] ≫ (X ◁ Δ[X])) ▷ Z) ≫ (α_ X (X ⊗ X) Z).hom ≫
            (X ◁ ((p ⊗ₘ p) ▷ Z)) ≫ (X ◁ (α_ Y Y Z).hom) ≫ (X ◁ (Y ◁ q)) := by
          rw [← comp_whiskerRight_assoc, Category.assoc, ← ComonObj.comul_assoc]
          simp only [← MonoidalCategory.whiskerLeft_comp, hmid]
    _ = (Δ[X] ▷ Z) ≫ (α_ X X Z).hom ≫ (X ◁ (p ▷ Z)) ≫ (X ◁ (Δ[Y] ▷ Z)) ≫
            (X ◁ (α_ Y Y Z).hom) ≫ (X ◁ (Y ◁ q)) := by
          rw [comp_whiskerRight_assoc, associator_naturality_middle_assoc,
            ← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight,
            ← IsComonHom.hom_comul, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp_assoc]

variable [SymmetricCategory C]

private lemma comon_associator_hom_hom (X Y Z : Comon C) :
    (α_ X Y Z).hom.hom = (α_ X.X Y.X Z.X).hom := by
  rw [Comon.monoidal_associator_hom_hom]
  change (𝟙 (X.X ⊗ Y.X) ▷ Z.X) ≫ (α_ X.X Y.X Z.X).hom ≫ (X.X ◁ 𝟙 (Y.X ⊗ Z.X)) = _
  simp

private lemma comon_associator_inv_hom (X Y Z : Comon C) :
    (α_ X Y Z).inv.hom = (α_ X.X Y.X Z.X).inv := by
  rw [Comon.monoidal_associator_inv_hom]
  change (X.X ◁ 𝟙 (Y.X ⊗ Z.X)) ≫ (α_ X.X Y.X Z.X).inv ≫ (𝟙 (X.X ⊗ Y.X) ▷ Z.X) = _
  simp

private lemma comon_leftUnitor_hom_hom (X : Comon C) : (λ_ X).hom.hom = (λ_ X.X).hom := by
  rw [Comon.monoidal_leftUnitor_hom_hom]
  change (𝟙 (𝟙_ C) ▷ X.X) ≫ (λ_ X.X).hom = _
  simp

private lemma comon_rightUnitor_hom_hom (X : Comon C) : (ρ_ X).hom.hom = (ρ_ X.X).hom := by
  rw [Comon.monoidal_rightUnitor_hom_hom]
  change (X.X ◁ 𝟙 (𝟙_ C)) ≫ (ρ_ X.X).hom = _
  simp

@[reassoc]
private lemma tensorμ_comp_tensorμ (X₁ X₂ Y₁ Y₂ : C) :
    tensorμ X₁ X₂ Y₁ Y₂ ≫ tensorμ X₁ Y₁ X₂ Y₂ = 𝟙 ((X₁ ⊗ X₂) ⊗ Y₁ ⊗ Y₂) := by
  have h : tensorμ X₁ Y₁ X₂ Y₂ = tensorδ X₁ X₂ Y₁ Y₂ := by
    simp [tensorμ, tensorδ, SymmetricCategory.braiding_swap_eq_inv_braiding]
  rw [h, tensorμ_tensorδ]

private lemma braiding_tensor_comp_tensorμ (A₁ A₂ B₁ B₂ : C) :
    (β_ (A₁ ⊗ A₂) (B₁ ⊗ B₂)).hom ≫ tensorμ B₁ B₂ A₁ A₂ =
      tensorμ A₁ A₂ B₁ B₂ ≫ ((β_ A₁ B₁).hom ⊗ₘ (β_ A₂ B₂).hom) := by
  have hL :
      (β_ (A₁ ⊗ A₂) (B₁ ⊗ B₂)).hom ≫ tensorμ B₁ B₂ A₁ A₂ =
        𝟙 _ ⊗≫ A₁ ◁ (β_ A₂ B₁).hom ▷ B₂ ⊗≫ (β_ A₁ B₁).hom ▷ A₂ ▷ B₂ ⊗≫
          B₁ ◁ A₁ ◁ (β_ A₂ B₂).hom ⊗≫ B₁ ◁ ((β_ A₁ B₂).hom ≫ (β_ B₂ A₁).hom) ▷ A₂ ⊗≫ 𝟙 _ := by
    simp only [tensorμ, braiding_tensor_right_hom, braiding_tensor_left_hom]
    monoidal
  rw [hL, SymmetricCategory.symmetry]
  simp only [tensorμ, tensorHom_def]
  monoidal

@[reassoc]
private lemma tensorμ_comp_assoc_swap (a₁ b₁ a₂ b₂ e₁ e₂ : C) :
    (tensorμ a₁ b₁ a₂ b₂ ▷ (e₁ ⊗ e₂)) ≫ (α_ (a₁ ⊗ a₂) (b₁ ⊗ b₂) (e₁ ⊗ e₂)).hom ≫
      ((a₁ ⊗ a₂) ◁ tensorμ b₁ b₂ e₁ e₂) ≫ tensorμ a₁ a₂ (b₁ ⊗ e₁) (b₂ ⊗ e₂) =
      tensorμ (a₁ ⊗ b₁) (a₂ ⊗ b₂) e₁ e₂ ≫ ((α_ a₁ b₁ e₁).hom ⊗ₘ (α_ a₂ b₂ e₂).hom) := by
  rw [← tensor_associativity, ← comp_whiskerRight_assoc, tensorμ_comp_tensorμ, id_whiskerRight,
    Category.id_comp]

@[reassoc]
private lemma whiskerLeft_braiding_inv_comp_tensorμ (A₁ A₂ B₁ B₂ : C) :
    ((A₁ ⊗ A₂) ◁ (β_ B₁ B₂).inv) ≫ tensorμ A₁ A₂ B₁ B₂ =
      ((β_ A₁ A₂).hom ▷ (B₂ ⊗ B₁)) ≫ tensorμ A₂ A₁ B₂ B₁ ≫
        (β_ (A₂ ⊗ B₂) (A₁ ⊗ B₁)).hom := by
  have h1 :
      tensorμ A₂ A₁ B₂ B₁ ≫ (β_ (A₂ ⊗ B₂) (A₁ ⊗ B₁)).hom =
        ((β_ A₂ A₁).hom ⊗ₘ (β_ B₂ B₁).hom) ≫ tensorμ A₁ A₂ B₁ B₂ := by
    calc
      tensorμ A₂ A₁ B₂ B₁ ≫ (β_ (A₂ ⊗ B₂) (A₁ ⊗ B₁)).hom
          = tensorμ A₂ A₁ B₂ B₁ ≫ (β_ (A₂ ⊗ B₂) (A₁ ⊗ B₁)).hom ≫
              tensorμ A₁ B₁ A₂ B₂ ≫ tensorμ A₁ A₂ B₁ B₂ := by
            rw [tensorμ_comp_tensorμ, Category.comp_id]
      _ = tensorμ A₂ A₁ B₂ B₁ ≫ (tensorμ A₂ B₂ A₁ B₁ ≫
            ((β_ A₂ A₁).hom ⊗ₘ (β_ B₂ B₁).hom)) ≫ tensorμ A₁ A₂ B₁ B₂ := by
            rw [← Category.assoc ((β_ _ _).hom), braiding_tensor_comp_tensorμ]
      _ = ((β_ A₂ A₁).hom ⊗ₘ (β_ B₂ B₁).hom) ≫ tensorμ A₁ A₂ B₁ B₂ := by
            rw [← Category.assoc, ← Category.assoc, tensorμ_comp_tensorμ, Category.id_comp]
  rw [h1, tensorHom_def]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, SymmetricCategory.symmetry, id_whiskerRight, Category.id_comp,
    SymmetricCategory.braiding_swap_eq_inv_braiding]

@[reassoc]
private lemma leftUnitor_inv_tensorμ (X Y : C) :
    ((𝟙_ C ⊗ X) ◁ (λ_ Y).inv) ≫ tensorμ (𝟙_ C) X (𝟙_ C) Y ≫
      ((λ_ (𝟙_ C)).hom ▷ (X ⊗ Y)) = ((λ_ X).hom ▷ Y) ≫ (λ_ (X ⊗ Y)).inv := by
  rw [← cancel_mono (λ_ (X ⊗ Y)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← leftUnitor_monoidal, tensorHom_def', ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]

@[reassoc]
private lemma rightUnitor_inv_tensorμ (X Y : C) :
    ((X ⊗ 𝟙_ C) ◁ (ρ_ Y).inv) ≫ tensorμ X (𝟙_ C) Y (𝟙_ C) ≫
      ((X ⊗ Y) ◁ (λ_ (𝟙_ C)).hom) = ((ρ_ X).hom ▷ Y) ≫ (ρ_ (X ⊗ Y)).inv := by
  rw [← cancel_mono (ρ_ (X ⊗ Y)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← rightUnitor_monoidal, tensorHom_def', ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]

@[reassoc]
private lemma associator_inv_tensorμ (X₁ X₂ X₃ Y₁ Y₂ Y₃ : C) :
    (((X₁ ⊗ X₂) ⊗ X₃) ◁ (α_ Y₁ Y₂ Y₃).inv) ≫ tensorμ (X₁ ⊗ X₂) X₃ (Y₁ ⊗ Y₂) Y₃ ≫
      (tensorμ X₁ X₂ Y₁ Y₂ ▷ (X₃ ⊗ Y₃)) =
      ((α_ X₁ X₂ X₃).hom ▷ (Y₁ ⊗ Y₂ ⊗ Y₃)) ≫ tensorμ X₁ (X₂ ⊗ X₃) Y₁ (Y₂ ⊗ Y₃) ≫
        ((X₁ ⊗ Y₁) ◁ tensorμ X₂ X₃ Y₂ Y₃) ≫ (α_ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂) (X₃ ⊗ Y₃)).inv := by
  rw [← cancel_mono (α_ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂) (X₃ ⊗ Y₃)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [associator_monoidal, tensorHom_def', Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]

@[reassoc]
private lemma tensorμ_leftUnitor_hom (d₁ d₂ : C) :
    tensorμ (𝟙_ C) (𝟙_ C) d₁ d₂ ≫ ((λ_ d₁).hom ⊗ₘ (λ_ d₂).hom) =
      ((λ_ (𝟙_ C)).hom ▷ (d₁ ⊗ d₂)) ≫ (λ_ (d₁ ⊗ d₂)).hom := by
  rw [← cancel_epi ((λ_ (𝟙_ C)).inv ▷ (d₁ ⊗ d₂)), ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp]
  exact (tensor_left_unitality d₁ d₂).symm

end PrivateHelpers

/-! ### 1. CoKleisli Category of Backward-Monad Lenses -/

/-- Objects of the coKleisli category of backward-monad lenses for a strong monad `T` on a
symmetric monoidal category `C`, wrapping objects of `MonoidalLens C`. -/
@[ext]
structure LensCokl (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    (T : StrongMonad C) where
  /-- The underlying monoidal lens object. -/
  as : MonoidalLens C

namespace LensCokl

section Strong

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {T : StrongMonad C}

/-- A morphism in `LensCokl C T` from `c` to `d`: a forward comonoid homomorphism
`c.as.outp ⟶ d.as.outp` and a monadic backward map
`c.as.outp.X ⊗ d.as.inpt ⟶ T.monad.obj c.as.inpt`. -/
@[ext]
structure Hom (c d : LensCokl C T) where
  /-- Forward comonoid homomorphism. -/
  outpHom : c.as.outp ⟶ d.as.outp
  /-- Monadic backward update morphism. -/
  inptHom : c.as.outp.X ⊗ d.as.inpt ⟶ T.monad.obj c.as.inpt

/-- The identity morphism in `LensCokl C T`. -/
def id (c : LensCokl C T) : Hom c c where
  outpHom := 𝟙 c.as.outp
  inptHom := (ε[c.as.outp.X] ▷ c.as.inpt) ≫ (λ_ c.as.inpt).hom ≫ T.monad.η.app c.as.inpt

theorem id_def (c : LensCokl C T) :
    LensCokl.id c =
      ⟨𝟙 c.as.outp,
        (ε[c.as.outp.X] ▷ c.as.inpt) ≫ (λ_ c.as.inpt).hom ≫
          T.monad.η.app c.as.inpt⟩ := rfl

/-- Composition of morphisms in `LensCokl C T`. -/
def comp {c d e : LensCokl C T} (f : Hom c d) (g : Hom d e) : Hom c e where
  outpHom := f.outpHom ≫ g.outpHom
  inptHom :=
    (Δ[c.as.outp.X] ▷ e.as.inpt) ≫ (α_ c.as.outp.X c.as.outp.X e.as.inpt).hom ≫
      (c.as.outp.X ◁ (f.outpHom.hom ▷ e.as.inpt ≫ g.inptHom)) ≫
      T.strength c.as.outp.X d.as.inpt ≫ T.monad.map f.inptHom ≫ T.monad.μ.app c.as.inpt

theorem comp_def {c d e : LensCokl C T} (f : Hom c d) (g : Hom d e) :
    LensCokl.comp f g =
      ⟨f.outpHom ≫ g.outpHom,
        (Δ[c.as.outp.X] ▷ e.as.inpt) ≫ (α_ c.as.outp.X c.as.outp.X e.as.inpt).hom ≫
          (c.as.outp.X ◁ (f.outpHom.hom ▷ e.as.inpt ≫ g.inptHom)) ≫
          T.strength c.as.outp.X d.as.inpt ≫ T.monad.map f.inptHom ≫
          T.monad.μ.app c.as.inpt⟩ := rfl

/-- Category structure on `LensCokl C T`. -/
instance instCategory : Category (LensCokl C T) where
  Hom := Hom
  id := id
  comp := comp
  id_comp {c d} f := by
    apply Hom.ext
    · simp [id, comp]
    · dsimp [id, comp]
      simp only [Functor.map_comp, Category.assoc, T.monad.right_unit, Category.comp_id,
        id_whiskerRight, Category.id_comp]
      rw [← T.strength_natural_left_assoc, T.strength_leftUnitor,
        whisker_exchange_assoc, ← associator_naturality_left_assoc,
        ← comp_whiskerRight_assoc, ComonObj.counit_comul]
      have h1 : (λ_ c.as.outp.X).inv ▷ d.as.inpt ≫ (α_ (𝟙_ C) c.as.outp.X d.as.inpt).hom =
          (λ_ (c.as.outp.X ⊗ d.as.inpt)).inv := by monoidal
      rw [reassoc_of% h1, ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  comp_id {c d} f := by
    apply Hom.ext
    · simp [id, comp]
    · dsimp [id, comp]
      rw [← comp_whiskerRight_assoc, IsComonHom.hom_counit]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [T.strength_η_assoc, ← T.monad.unit_naturality_assoc, T.monad.left_unit, Category.comp_id,
        ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, ComonObj.comul_counit]
      have htri : (ρ_ c.as.outp.X).inv ▷ d.as.inpt ≫ (α_ c.as.outp.X (𝟙_ C) d.as.inpt).hom ≫
          c.as.outp.X ◁ (λ_ d.as.inpt).hom = 𝟙 (c.as.outp.X ⊗ d.as.inpt) := by monoidal
      rw [reassoc_of% htri]
  assoc {c d e b} f g h := by
    apply Hom.ext
    · simp [comp]
    · dsimp [comp]
      simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Functor.map_comp,
        Category.assoc]
      rw [← T.strength_natural_left_assoc, T.strength_associator_assoc,
        ← T.strength_natural_right_assoc, ← T.strength_natural_right_assoc, T.monad.assoc,
        T.monad.mu_naturality_assoc, T.strength_μ_assoc]
      have hswap :
          (c.as.outp.X ◁ T.strength c.as.outp.X e.as.inpt) ≫
              (c.as.outp.X ◁ T.monad.map (f.outpHom.hom ▷ e.as.inpt)) =
            (c.as.outp.X ◁ (f.outpHom.hom ▷ T.monad.obj e.as.inpt)) ≫
              (c.as.outp.X ◁ T.strength d.as.outp.X e.as.inpt) := by
        rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
          T.strength_natural_left]
      rw [reassoc_of% hswap]
      have hpref := comon_assoc_prefix f.outpHom.hom (g.outpHom.hom ▷ b.as.inpt ≫ h.inptHom)
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at hpref
      rw [reassoc_of% hpref]

@[ext] theorem hom_ext {c d : LensCokl C T} {f g : c ⟶ d}
    (hout : f.outpHom = g.outpHom) (hin : f.inptHom = g.inptHom) : f = g :=
  Hom.ext hout hin

@[simp] theorem id_outpHom (c : LensCokl C T) : (𝟙 c : c ⟶ c).outpHom = 𝟙 c.as.outp := rfl

@[simp] theorem id_inptHom (c : LensCokl C T) :
    (𝟙 c : c ⟶ c).inptHom =
      (ε[c.as.outp.X] ▷ c.as.inpt) ≫ (λ_ c.as.inpt).hom ≫ T.monad.η.app c.as.inpt := rfl

@[simp] theorem comp_outpHom {c d e : LensCokl C T} (f : c ⟶ d) (g : d ⟶ e) :
    (f ≫ g).outpHom = f.outpHom ≫ g.outpHom := rfl

@[simp] theorem comp_inptHom {c d e : LensCokl C T} (f : c ⟶ d) (g : d ⟶ e) :
    (f ≫ g).inptHom =
      (Δ[c.as.outp.X] ▷ e.as.inpt) ≫ (α_ c.as.outp.X c.as.outp.X e.as.inpt).hom ≫
        (c.as.outp.X ◁ (f.outpHom.hom ▷ e.as.inpt ≫ g.inptHom)) ≫
        T.strength c.as.outp.X d.as.inpt ≫ T.monad.map f.inptHom ≫
        T.monad.μ.app c.as.inpt := rfl

/-- Construct a chart (pure) morphism in `LensCokl C T` from a forward comonoid homomorphism
and a backward morphism in `C`. -/
def ofPair {c d : LensCokl C T} (f : c.as.outp ⟶ d.as.outp) (g : d.as.inpt ⟶ c.as.inpt) :
    c ⟶ d where
  outpHom := f
  inptHom := (ε[c.as.outp.X] ▷ d.as.inpt) ≫ (λ_ d.as.inpt).hom ≫ g ≫ T.monad.η.app c.as.inpt

theorem ofPair_def {c d : LensCokl C T}
    (f : c.as.outp ⟶ d.as.outp) (g : d.as.inpt ⟶ c.as.inpt) :
    ofPair f g =
      ⟨f, (ε[c.as.outp.X] ▷ d.as.inpt) ≫ (λ_ d.as.inpt).hom ≫ g ≫
        T.monad.η.app c.as.inpt⟩ := rfl

@[simp] theorem ofPair_outpHom {c d : LensCokl C T}
    (f : c.as.outp ⟶ d.as.outp) (g : d.as.inpt ⟶ c.as.inpt) : (ofPair f g).outpHom = f := rfl

@[simp] theorem ofPair_inptHom {c d : LensCokl C T}
    (f : c.as.outp ⟶ d.as.outp) (g : d.as.inpt ⟶ c.as.inpt) :
    (ofPair f g).inptHom =
      (ε[c.as.outp.X] ▷ d.as.inpt) ≫ (λ_ d.as.inpt).hom ≫ g ≫ T.monad.η.app c.as.inpt := rfl

@[simp] theorem ofPair_id (c : LensCokl C T) : ofPair (𝟙 c.as.outp) (𝟙 c.as.inpt) = 𝟙 c := by
  apply hom_ext <;> simp

/-- Backward component of postcomposing a `LensCokl` morphism with a pure chart `ofPair f g`. -/
theorem comp_ofPair_inptHom {c d e : LensCokl C T} (h : c ⟶ d)
    (f : d.as.outp ⟶ e.as.outp) (g : e.as.inpt ⟶ d.as.inpt) :
    (h ≫ ofPair f g).inptHom = (c.as.outp.X ◁ g) ≫ h.inptHom := by
  simp only [comp_inptHom, ofPair_inptHom, ← comp_whiskerRight_assoc, IsComonHom.hom_counit,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [T.strength_η_assoc, ← T.monad.unit_naturality_assoc, T.monad.left_unit, Category.comp_id,
    ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, ComonObj.comul_counit]
  have htri : (ρ_ c.as.outp.X).inv ▷ e.as.inpt ≫ (α_ c.as.outp.X (𝟙_ C) e.as.inpt).hom ≫
      c.as.outp.X ◁ (λ_ e.as.inpt).hom = 𝟙 (c.as.outp.X ⊗ e.as.inpt) := by monoidal
  rw [reassoc_of% htri]

/-- Backward component of precomposing a `LensCokl` morphism with a pure chart `ofPair f g`. -/
theorem ofPair_comp_inptHom {c d e : LensCokl C T}
    (f : c.as.outp ⟶ d.as.outp) (g : d.as.inpt ⟶ c.as.inpt) (h : d ⟶ e) :
    (ofPair f g ≫ h).inptHom = (f.hom ▷ e.as.inpt) ≫ h.inptHom ≫ T.monad.map g := by
  simp only [comp_inptHom, ofPair_inptHom, Functor.map_comp, Category.assoc,
    T.monad.right_unit, Category.comp_id]
  rw [← T.strength_natural_left_assoc, T.strength_leftUnitor_assoc,
    whisker_exchange_assoc, ← associator_naturality_left_assoc,
    ← comp_whiskerRight_assoc, ComonObj.counit_comul]
  have h1 : (λ_ c.as.outp.X).inv ▷ e.as.inpt ≫ (α_ (𝟙_ C) c.as.outp.X e.as.inpt).hom =
      (λ_ (c.as.outp.X ⊗ e.as.inpt)).inv := by monoidal
  rw [reassoc_of% h1, ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc]
  simp

@[simp] theorem ofPair_comp {c d e : LensCokl C T}
    (f₁ : c.as.outp ⟶ d.as.outp) (g₁ : d.as.inpt ⟶ c.as.inpt)
    (f₂ : d.as.outp ⟶ e.as.outp) (g₂ : e.as.inpt ⟶ d.as.inpt) :
    ofPair f₁ g₁ ≫ ofPair f₂ g₂ = ofPair (f₁ ≫ f₂) (g₂ ≫ g₁) := by
  apply hom_ext
  · rfl
  · rw [ofPair_comp_inptHom, ofPair_inptHom, Category.assoc, ← comp_whiskerRight_assoc,
      IsComonHom.hom_counit, Category.assoc, Category.assoc, ← T.monad.unit_naturality]
    simp only [ofPair_inptHom, Category.assoc]

/-- Construct an isomorphism in `LensCokl C T` from output comonoid and input isomorphisms. -/
def ofPairIso {c d : LensCokl C T} (f : c.as.outp ≅ d.as.outp) (g : c.as.inpt ≅ d.as.inpt) :
    c ≅ d where
  hom := ofPair f.hom g.inv
  inv := ofPair f.inv g.hom
  hom_inv_id := by simp
  inv_hom_id := by simp

@[simp] theorem ofPairIso_hom {c d : LensCokl C T}
    (f : c.as.outp ≅ d.as.outp) (g : c.as.inpt ≅ d.as.inpt) :
    (ofPairIso f g).hom = ofPair f.hom g.inv := rfl

@[simp] theorem ofPairIso_inv {c d : LensCokl C T}
    (f : c.as.outp ≅ d.as.outp) (g : c.as.inpt ≅ d.as.inpt) :
    (ofPairIso f g).inv = ofPair f.inv g.hom := rfl

end Strong

/-! ### 2. Symmetric Monoidal Structure for Braided Monoidal Monads -/

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {T : MonoidalMonad C}

/-- Tensor product of morphisms in `LensCokl C T.toStrongMonad`. -/
def tensorHom {c₁ d₁ c₂ d₂ : LensCokl C T.toStrongMonad} (f : c₁ ⟶ d₁) (g : c₂ ⟶ d₂) :
    LensCokl.mk (T := T.toStrongMonad) (c₁.as ⊗ c₂.as) ⟶
      LensCokl.mk (T := T.toStrongMonad) (d₁.as ⊗ d₂.as) where
  outpHom := f.outpHom ⊗ₘ g.outpHom
  inptHom :=
    tensorμ c₁.as.outp.X c₂.as.outp.X d₁.as.inpt d₂.as.inpt ≫
      (f.inptHom ⊗ₘ g.inptHom) ≫
      Functor.LaxMonoidal.μ (T.monad : C ⥤ C) c₁.as.inpt c₂.as.inpt

theorem tensorHom_def {c₁ d₁ c₂ d₂ : LensCokl C T.toStrongMonad} (f : c₁ ⟶ d₁) (g : c₂ ⟶ d₂) :
    LensCokl.tensorHom f g =
      ⟨f.outpHom ⊗ₘ g.outpHom,
        tensorμ c₁.as.outp.X c₂.as.outp.X d₁.as.inpt d₂.as.inpt ≫
          (f.inptHom ⊗ₘ g.inptHom) ≫
          Functor.LaxMonoidal.μ (T.monad : C ⥤ C) c₁.as.inpt c₂.as.inpt⟩ := rfl

/-- Monoidal category data on `LensCokl C T.toStrongMonad`. -/
instance instMonoidalCategoryStruct : MonoidalCategoryStruct (LensCokl C T.toStrongMonad) where
  tensorObj c d := ⟨c.as ⊗ d.as⟩
  whiskerLeft c _ _ g := tensorHom (𝟙 c) g
  whiskerRight f d := tensorHom f (𝟙 d)
  tensorHom := tensorHom
  tensorUnit := ⟨𝟙_ (MonoidalLens C)⟩
  associator c d e :=
    ofPairIso (α_ c.as.outp d.as.outp e.as.outp) (α_ c.as.inpt d.as.inpt e.as.inpt)
  leftUnitor c := ofPairIso (λ_ c.as.outp) (λ_ c.as.inpt)
  rightUnitor c := ofPairIso (ρ_ c.as.outp) (ρ_ c.as.inpt)

@[simp] theorem tensorObj_as (c d : LensCokl C T.toStrongMonad) :
    (c ⊗ d).as = c.as ⊗ d.as := rfl

@[simp] theorem tensorUnit_as :
    (𝟙_ (LensCokl C T.toStrongMonad)).as = 𝟙_ (MonoidalLens C) := rfl

@[simp] theorem tensorHom_outpHom {c₁ d₁ c₂ d₂ : LensCokl C T.toStrongMonad}
    (f : c₁ ⟶ d₁) (g : c₂ ⟶ d₂) : (f ⊗ₘ g).outpHom = f.outpHom ⊗ₘ g.outpHom := rfl

@[simp] theorem tensorHom_inptHom {c₁ d₁ c₂ d₂ : LensCokl C T.toStrongMonad}
    (f : c₁ ⟶ d₁) (g : c₂ ⟶ d₂) :
    (f ⊗ₘ g).inptHom =
      tensorμ c₁.as.outp.X c₂.as.outp.X d₁.as.inpt d₂.as.inpt ≫
        (f.inptHom ⊗ₘ g.inptHom) ≫
        Functor.LaxMonoidal.μ (T.monad : C ⥤ C) c₁.as.inpt c₂.as.inpt := rfl

@[simp] theorem whiskerLeft_outpHom (c : LensCokl C T.toStrongMonad)
    {d₁ d₂ : LensCokl C T.toStrongMonad} (g : d₁ ⟶ d₂) :
    (c ◁ g).outpHom = 𝟙 c.as.outp ⊗ₘ g.outpHom := rfl

@[simp] theorem whiskerLeft_inptHom (c : LensCokl C T.toStrongMonad)
    {d₁ d₂ : LensCokl C T.toStrongMonad} (g : d₁ ⟶ d₂) :
    (c ◁ g).inptHom =
      tensorμ c.as.outp.X d₁.as.outp.X c.as.inpt d₂.as.inpt ≫
        (((ε[c.as.outp.X] ▷ c.as.inpt) ≫ (λ_ c.as.inpt).hom ≫
          T.monad.η.app c.as.inpt) ⊗ₘ g.inptHom) ≫
        Functor.LaxMonoidal.μ (T.monad : C ⥤ C) c.as.inpt d₁.as.inpt := rfl

@[simp] theorem whiskerRight_outpHom {c₁ c₂ : LensCokl C T.toStrongMonad}
    (f : c₁ ⟶ c₂) (d : LensCokl C T.toStrongMonad) :
    (f ▷ d).outpHom = f.outpHom ⊗ₘ 𝟙 d.as.outp := rfl

@[simp] theorem whiskerRight_inptHom {c₁ c₂ : LensCokl C T.toStrongMonad}
    (f : c₁ ⟶ c₂) (d : LensCokl C T.toStrongMonad) :
    (f ▷ d).inptHom =
      tensorμ c₁.as.outp.X d.as.outp.X c₂.as.inpt d.as.inpt ≫
        (f.inptHom ⊗ₘ ((ε[d.as.outp.X] ▷ d.as.inpt) ≫ (λ_ d.as.inpt).hom ≫
          T.monad.η.app d.as.inpt)) ≫
        Functor.LaxMonoidal.μ (T.monad : C ⥤ C) c₁.as.inpt d.as.inpt := rfl

@[simp] theorem associator_hom_outpHom (c d e : LensCokl C T.toStrongMonad) :
    (α_ c d e).hom.outpHom = (α_ c.as.outp d.as.outp e.as.outp).hom := rfl

@[simp] theorem associator_inv_outpHom (c d e : LensCokl C T.toStrongMonad) :
    (α_ c d e).inv.outpHom = (α_ c.as.outp d.as.outp e.as.outp).inv := rfl

@[simp] theorem leftUnitor_hom_outpHom (c : LensCokl C T.toStrongMonad) :
    (λ_ c).hom.outpHom = (λ_ c.as.outp).hom := rfl

@[simp] theorem leftUnitor_inv_outpHom (c : LensCokl C T.toStrongMonad) :
    (λ_ c).inv.outpHom = (λ_ c.as.outp).inv := rfl

@[simp] theorem rightUnitor_hom_outpHom (c : LensCokl C T.toStrongMonad) :
    (ρ_ c).hom.outpHom = (ρ_ c.as.outp).hom := rfl

@[simp] theorem rightUnitor_inv_outpHom (c : LensCokl C T.toStrongMonad) :
    (ρ_ c).inv.outpHom = (ρ_ c.as.outp).inv := rfl

@[simp] theorem ofPair_tensorHom {c₁ d₁ c₂ d₂ : LensCokl C T.toStrongMonad}
    (f₁ : c₁.as.outp ⟶ d₁.as.outp) (g₁ : d₁.as.inpt ⟶ c₁.as.inpt)
    (f₂ : c₂.as.outp ⟶ d₂.as.outp) (g₂ : d₂.as.inpt ⟶ c₂.as.inpt) :
    ofPair f₁ g₁ ⊗ₘ ofPair f₂ g₂ =
      ofPair (c := c₁ ⊗ c₂) (d := d₁ ⊗ d₂) (f₁ ⊗ₘ f₂) (g₁ ⊗ₘ g₂) := by
  apply hom_ext
  · rfl
  · change tensorμ c₁.as.outp.X c₂.as.outp.X d₁.as.inpt d₂.as.inpt ≫
        (((ε[c₁.as.outp.X] ▷ d₁.as.inpt) ≫ (λ_ d₁.as.inpt).hom ≫ g₁ ≫
            T.monad.η.app c₁.as.inpt) ⊗ₘ
          ((ε[c₂.as.outp.X] ▷ d₂.as.inpt) ≫ (λ_ d₂.as.inpt).hom ≫ g₂ ≫
            T.monad.η.app c₂.as.inpt)) ≫
        Functor.LaxMonoidal.μ (T.monad : C ⥤ C) c₁.as.inpt c₂.as.inpt =
      (ε[c₁.as.outp.X ⊗ c₂.as.outp.X] ▷ (d₁.as.inpt ⊗ d₂.as.inpt)) ≫
        (λ_ (d₁.as.inpt ⊗ d₂.as.inpt)).hom ≫ (g₁ ⊗ₘ g₂) ≫
        T.monad.η.app (c₁.as.inpt ⊗ c₂.as.inpt)
    rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom,
      Category.assoc, Category.assoc, Category.assoc, ← T.η_tensor,
      ← tensorμ_natural_left_assoc, tensorμ_leftUnitor_hom_assoc, ← comp_whiskerRight_assoc]
    rfl

private theorem associator_hom_eq (c d e : LensCokl C T.toStrongMonad) :
    (α_ c d e).hom =
      ofPair (c := (c ⊗ d) ⊗ e) (d := c ⊗ d ⊗ e)
        (α_ c.as.outp d.as.outp e.as.outp).hom (α_ c.as.inpt d.as.inpt e.as.inpt).inv := rfl

private theorem associator_inv_eq (c d e : LensCokl C T.toStrongMonad) :
    (α_ c d e).inv =
      ofPair (c := c ⊗ d ⊗ e) (d := (c ⊗ d) ⊗ e)
        (α_ c.as.outp d.as.outp e.as.outp).inv (α_ c.as.inpt d.as.inpt e.as.inpt).hom := rfl

private theorem leftUnitor_hom_eq (c : LensCokl C T.toStrongMonad) :
    (λ_ c).hom =
      ofPair (c := 𝟙_ (LensCokl C T.toStrongMonad) ⊗ c) (d := c)
        (λ_ c.as.outp).hom (λ_ c.as.inpt).inv := rfl

private theorem rightUnitor_hom_eq (c : LensCokl C T.toStrongMonad) :
    (ρ_ c).hom =
      ofPair (c := c ⊗ 𝟙_ (LensCokl C T.toStrongMonad)) (d := c)
        (ρ_ c.as.outp).hom (ρ_ c.as.inpt).inv := rfl

private lemma id_tensorHom_id_aux (c d : LensCokl C T.toStrongMonad) :
    𝟙 c ⊗ₘ 𝟙 d = 𝟙 (c ⊗ d) := by
  rw [← ofPair_id c, ← ofPair_id d, ofPair_tensorHom]
  apply hom_ext <;> simp

private lemma tensorHom_comp_tensorHom_aux [T.IsBraided]
    {c₁ d₁ e₁ c₂ d₂ e₂ : LensCokl C T.toStrongMonad}
    (f₁ : c₁ ⟶ d₁) (f₂ : c₂ ⟶ d₂) (g₁ : d₁ ⟶ e₁) (g₂ : d₂ ⟶ e₂) :
    (f₁ ⊗ₘ f₂) ≫ (g₁ ⊗ₘ g₂) = (f₁ ≫ g₁) ⊗ₘ (f₂ ≫ g₂) := by
  apply hom_ext
  · exact MonoidalCategory.tensorHom_comp_tensorHom f₁.outpHom f₂.outpHom g₁.outpHom g₂.outpHom
  · let _ : (T.monad : C ⥤ C).LaxBraided := MonoidalMonad.IsBraided.toLaxBraided T
    let u₁ : c₁.as.outp.X ⊗ d₁.as.inpt ⟶ T.monad.obj c₁.as.inpt := f₁.inptHom
    let u₂ : c₂.as.outp.X ⊗ d₂.as.inpt ⟶ T.monad.obj c₂.as.inpt := f₂.inptHom
    let v₁ : d₁.as.outp.X ⊗ e₁.as.inpt ⟶ T.monad.obj d₁.as.inpt := g₁.inptHom
    let v₂ : d₂.as.outp.X ⊗ e₂.as.inpt ⟶ T.monad.obj d₂.as.inpt := g₂.inptHom
    change (Δ[c₁.as.outp.X ⊗ c₂.as.outp.X] ▷ (e₁.as.inpt ⊗ e₂.as.inpt)) ≫
        (α_ (c₁.as.outp.X ⊗ c₂.as.outp.X) (c₁.as.outp.X ⊗ c₂.as.outp.X)
          (e₁.as.inpt ⊗ e₂.as.inpt)).hom ≫
        ((c₁.as.outp.X ⊗ c₂.as.outp.X) ◁
          (((f₁.outpHom.hom ⊗ₘ f₂.outpHom.hom) ▷ (e₁.as.inpt ⊗ e₂.as.inpt)) ≫
            tensorμ d₁.as.outp.X d₂.as.outp.X e₁.as.inpt e₂.as.inpt ≫
            (v₁ ⊗ₘ v₂) ≫
            Functor.LaxMonoidal.μ (T.monad : C ⥤ C) d₁.as.inpt d₂.as.inpt)) ≫
        ((T.monad.η.app (c₁.as.outp.X ⊗ c₂.as.outp.X) ▷ T.monad.obj (d₁.as.inpt ⊗ d₂.as.inpt)) ≫
          Functor.LaxMonoidal.μ (T.monad : C ⥤ C) (c₁.as.outp.X ⊗ c₂.as.outp.X)
            (d₁.as.inpt ⊗ d₂.as.inpt)) ≫
        T.monad.map (tensorμ c₁.as.outp.X c₂.as.outp.X d₁.as.inpt d₂.as.inpt ≫
          (u₁ ⊗ₘ u₂) ≫
          Functor.LaxMonoidal.μ (T.monad : C ⥤ C) c₁.as.inpt c₂.as.inpt) ≫
        T.monad.μ.app (c₁.as.inpt ⊗ c₂.as.inpt) =
      tensorμ c₁.as.outp.X c₂.as.outp.X e₁.as.inpt e₂.as.inpt ≫
        (((Δ[c₁.as.outp.X] ▷ e₁.as.inpt) ≫ (α_ c₁.as.outp.X c₁.as.outp.X e₁.as.inpt).hom ≫
            (c₁.as.outp.X ◁ (f₁.outpHom.hom ▷ e₁.as.inpt ≫ v₁)) ≫
            ((T.monad.η.app c₁.as.outp.X ▷ T.monad.obj d₁.as.inpt) ≫
              Functor.LaxMonoidal.μ (T.monad : C ⥤ C) c₁.as.outp.X d₁.as.inpt) ≫
            T.monad.map u₁ ≫ T.monad.μ.app c₁.as.inpt) ⊗ₘ
          ((Δ[c₂.as.outp.X] ▷ e₂.as.inpt) ≫ (α_ c₂.as.outp.X c₂.as.outp.X e₂.as.inpt).hom ≫
            (c₂.as.outp.X ◁ (f₂.outpHom.hom ▷ e₂.as.inpt ≫ v₂)) ≫
            ((T.monad.η.app c₂.as.outp.X ▷ T.monad.obj d₂.as.inpt) ≫
              Functor.LaxMonoidal.μ (T.monad : C ⥤ C) c₂.as.outp.X d₂.as.inpt) ≫
            T.monad.map u₂ ≫ T.monad.μ.app c₂.as.inpt)) ≫
        Functor.LaxMonoidal.μ (T.monad : C ⥤ C) c₁.as.inpt c₂.as.inpt
    rw [Comon.tensorObj_comul, comp_whiskerRight_assoc, T.η_tensor, comp_whiskerRight_assoc,
      tensorμ_natural_left_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp, Functor.map_comp, Category.assoc]
    have hμ :
        ((c₁.as.outp.X ⊗ c₂.as.outp.X) ◁
            Functor.LaxMonoidal.μ (T.monad : C ⥤ C) d₁.as.inpt d₂.as.inpt) ≫
          ((T.monad.η.app c₁.as.outp.X ⊗ₘ T.monad.η.app c₂.as.outp.X) ▷
            T.monad.obj (d₁.as.inpt ⊗ d₂.as.inpt)) ≫
          (Functor.LaxMonoidal.μ (T.monad : C ⥤ C) c₁.as.outp.X c₂.as.outp.X ▷
            T.monad.obj (d₁.as.inpt ⊗ d₂.as.inpt)) ≫
          Functor.LaxMonoidal.μ (T.monad : C ⥤ C) (c₁.as.outp.X ⊗ c₂.as.outp.X)
            (d₁.as.inpt ⊗ d₂.as.inpt) ≫
          T.monad.map (tensorμ c₁.as.outp.X c₂.as.outp.X d₁.as.inpt d₂.as.inpt) =
        ((T.monad.η.app c₁.as.outp.X ⊗ₘ T.monad.η.app c₂.as.outp.X) ▷
          (T.monad.obj d₁.as.inpt ⊗ T.monad.obj d₂.as.inpt)) ≫
          tensorμ (T.monad.obj c₁.as.outp.X) (T.monad.obj c₂.as.outp.X)
            (T.monad.obj d₁.as.inpt) (T.monad.obj d₂.as.inpt) ≫
          (Functor.LaxMonoidal.μ (T.monad : C ⥤ C) c₁.as.outp.X d₁.as.inpt ⊗ₘ
            Functor.LaxMonoidal.μ (T.monad : C ⥤ C) c₂.as.outp.X d₂.as.inpt) ≫
          Functor.LaxMonoidal.μ (T.monad : C ⥤ C)
            (c₁.as.outp.X ⊗ d₁.as.inpt) (c₂.as.outp.X ⊗ d₂.as.inpt) := by
      rw [whisker_exchange_assoc, ← tensorHom_def'_assoc,
        ← tensorμ_comp_μ_tensorHom_μ_comp_μ (T.monad : C ⥤ C)]
    rw [reassoc_of% hμ, ← Functor.LaxMonoidal.μ_natural_assoc, T.μ_tensor,
      tensorμ_natural_left_assoc, tensorμ_natural_right_assoc, tensorμ_natural_right_assoc,
      tensorμ_comp_assoc_swap_assoc, tensorμ_natural_left_assoc]
    simp only [← tensorHom_comp_tensorHom, Category.assoc]

/-- Monoidal category structure on `LensCokl C T.toStrongMonad` when `T` is braided. -/
instance instMonoidalCategory [T.IsBraided] : MonoidalCategory (LensCokl C T.toStrongMonad) where
  tensorHom_def f g := by
    change f ⊗ₘ g = (f ⊗ₘ 𝟙 _) ≫ (𝟙 _ ⊗ₘ g)
    rw [tensorHom_comp_tensorHom_aux, Category.comp_id, Category.id_comp]
  id_tensorHom_id c d := by exact id_tensorHom_id_aux c d
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by exact tensorHom_comp_tensorHom_aux f₁ f₂ g₁ g₂
  whiskerLeft_id c d := by exact id_tensorHom_id_aux c d
  id_whiskerRight c d := by exact id_tensorHom_id_aux c d
  associator_naturality {c₁ c₂ c₃ d₁ d₂ d₃} f₁ f₂ f₃ := by
    apply hom_ext
    · exact MonoidalCategory.associator_naturality f₁.outpHom f₂.outpHom f₃.outpHom
    · rw [associator_hom_eq, associator_hom_eq, comp_ofPair_inptHom, ofPair_comp_inptHom]
      let u₁ : c₁.as.outp.X ⊗ d₁.as.inpt ⟶ T.monad.obj c₁.as.inpt := f₁.inptHom
      let u₂ : c₂.as.outp.X ⊗ d₂.as.inpt ⟶ T.monad.obj c₂.as.inpt := f₂.inptHom
      let u₃ : c₃.as.outp.X ⊗ d₃.as.inpt ⟶ T.monad.obj c₃.as.inpt := f₃.inptHom
      have h1 :
          (((c₁.as.outp.X ⊗ c₂.as.outp.X) ⊗ c₃.as.outp.X) ◁
              (α_ d₁.as.inpt d₂.as.inpt d₃.as.inpt).inv) ≫
            tensorμ (c₁.as.outp.X ⊗ c₂.as.outp.X) c₃.as.outp.X
              (d₁.as.inpt ⊗ d₂.as.inpt) d₃.as.inpt ≫
            ((tensorμ c₁.as.outp.X c₂.as.outp.X d₁.as.inpt d₂.as.inpt ≫
                (u₁ ⊗ₘ u₂) ≫
                Functor.LaxMonoidal.μ (T.monad : C ⥤ C) c₁.as.inpt c₂.as.inpt) ⊗ₘ
              u₃) ≫
            Functor.LaxMonoidal.μ (T.monad : C ⥤ C) (c₁.as.inpt ⊗ c₂.as.inpt) c₃.as.inpt =
          ((α_ c₁.as.outp.X c₂.as.outp.X c₃.as.outp.X).hom ▷
              (d₁.as.inpt ⊗ d₂.as.inpt ⊗ d₃.as.inpt)) ≫
            (tensorμ c₁.as.outp.X (c₂.as.outp.X ⊗ c₃.as.outp.X)
                d₁.as.inpt (d₂.as.inpt ⊗ d₃.as.inpt) ≫
              (u₁ ⊗ₘ
                (tensorμ c₂.as.outp.X c₃.as.outp.X d₂.as.inpt d₃.as.inpt ≫
                  (u₂ ⊗ₘ u₃) ≫
                  Functor.LaxMonoidal.μ (T.monad : C ⥤ C) c₂.as.inpt c₃.as.inpt)) ≫
              Functor.LaxMonoidal.μ (T.monad : C ⥤ C) c₁.as.inpt (c₂.as.inpt ⊗ c₃.as.inpt)) ≫
            T.monad.map (α_ c₁.as.inpt c₂.as.inpt c₃.as.inpt).inv := by
        simp only [Category.assoc]
        rw [comp_tensorHom_eq, comp_tensorHom_eq, tensorHom_comp_eq, tensorHom_comp_eq]
        simp only [Category.assoc]
        rw [associator_inv_tensorμ_assoc,
          tensorHom_def'_assoc (Functor.LaxMonoidal.μ (T.monad : C ⥤ C) c₁.as.inpt c₂.as.inpt),
          ← tensorHom_def_assoc (u₁ ⊗ₘ u₂) u₃, ← associator_inv_naturality_assoc,
          tensorHom_def_assoc u₁ (Functor.LaxMonoidal.μ (T.monad : C ⥤ C) c₂.as.inpt c₃.as.inpt),
          ← tensorHom_def'_assoc u₁ (u₂ ⊗ₘ u₃)]
        rw [← Functor.LaxMonoidal.associativity_inv]
      exact h1.trans (congrArg
        (fun u => (u ▷ (d₁.as.inpt ⊗ d₂.as.inpt ⊗ d₃.as.inpt)) ≫
          (f₁ ⊗ₘ f₂ ⊗ₘ f₃).inptHom ≫ T.monad.map (α_ c₁.as.inpt c₂.as.inpt c₃.as.inpt).inv)
        (comon_associator_hom_hom c₁.as.outp c₂.as.outp c₃.as.outp).symm)
  leftUnitor_naturality {c d} f := by
    apply hom_ext
    · simp only [comp_outpHom, whiskerLeft_outpHom, id_tensorHom, leftUnitor_hom_outpHom]
      exact MonoidalCategory.leftUnitor_naturality f.outpHom
    · rw [leftUnitor_hom_eq, leftUnitor_hom_eq, comp_ofPair_inptHom, ofPair_comp_inptHom]
      let u : c.as.outp.X ⊗ d.as.inpt ⟶ T.monad.obj c.as.inpt := f.inptHom
      have h1 :
          ((𝟙_ C ⊗ c.as.outp.X) ◁ (λ_ d.as.inpt).inv) ≫
            tensorμ (𝟙_ C) c.as.outp.X (𝟙_ C) d.as.inpt ≫
            (((𝟙 (𝟙_ C) ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom ≫ T.monad.η.app (𝟙_ C)) ⊗ₘ u) ≫
            Functor.LaxMonoidal.μ (T.monad : C ⥤ C) (𝟙_ C) c.as.inpt =
          ((λ_ c.as.outp.X).hom ▷ d.as.inpt) ≫ u ≫ T.monad.map (λ_ c.as.inpt).inv := by
        rw [id_whiskerRight, Category.id_comp, T.η_unit, comp_tensorHom_eq]
        simp only [Category.assoc]
        rw [leftUnitor_inv_tensorμ_assoc, tensorHom_def'_assoc,
          ← leftUnitor_inv_naturality_assoc, ← Functor.LaxMonoidal.left_unitality_inv]
      exact h1.trans (congrArg
        (fun v => (v ▷ d.as.inpt) ≫ f.inptHom ≫ T.monad.map (λ_ c.as.inpt).inv)
        (comon_leftUnitor_hom_hom c.as.outp).symm)
  rightUnitor_naturality {c d} f := by
    apply hom_ext
    · simp only [comp_outpHom, whiskerRight_outpHom, tensorHom_id, rightUnitor_hom_outpHom]
      exact MonoidalCategory.rightUnitor_naturality f.outpHom
    · rw [rightUnitor_hom_eq, rightUnitor_hom_eq, comp_ofPair_inptHom, ofPair_comp_inptHom]
      let u : c.as.outp.X ⊗ d.as.inpt ⟶ T.monad.obj c.as.inpt := f.inptHom
      have h1 :
          ((c.as.outp.X ⊗ 𝟙_ C) ◁ (ρ_ d.as.inpt).inv) ≫
            tensorμ c.as.outp.X (𝟙_ C) d.as.inpt (𝟙_ C) ≫
            (u ⊗ₘ ((𝟙 (𝟙_ C) ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom ≫ T.monad.η.app (𝟙_ C))) ≫
            Functor.LaxMonoidal.μ (T.monad : C ⥤ C) c.as.inpt (𝟙_ C) =
          ((ρ_ c.as.outp.X).hom ▷ d.as.inpt) ≫ u ≫ T.monad.map (ρ_ c.as.inpt).inv := by
        rw [id_whiskerRight, Category.id_comp, T.η_unit, tensorHom_comp_eq]
        simp only [Category.assoc]
        rw [rightUnitor_inv_tensorμ_assoc, tensorHom_def_assoc,
          ← rightUnitor_inv_naturality_assoc, ← Functor.LaxMonoidal.right_unitality_inv]
      exact h1.trans (congrArg
        (fun v => (v ▷ d.as.inpt) ≫ f.inptHom ≫ T.monad.map (ρ_ c.as.inpt).inv)
        (comon_rightUnitor_hom_hom c.as.outp).symm)
  pentagon c d e b := by
    change ((α_ c d e).hom ⊗ₘ 𝟙 b) ≫ (α_ c (d ⊗ e) b).hom ≫ (𝟙 c ⊗ₘ (α_ d e b).hom) =
      (α_ (c ⊗ d) e b).hom ≫ (α_ c d (e ⊗ b)).hom
    rw [associator_hom_eq, associator_hom_eq, associator_hom_eq, associator_hom_eq,
      associator_hom_eq, ← ofPair_id b, ← ofPair_id c]
    simp only [ofPair_tensorHom, ofPair_comp]
    congr 1
    · simpa [← id_tensorHom, ← tensorHom_id] using pentagon c.as.outp d.as.outp e.as.outp b.as.outp
    · simpa [← id_tensorHom, ← tensorHom_id] using
        pentagon_inv (W := c.as.inpt) (X := d.as.inpt) (Y := e.as.inpt) (Z := b.as.inpt)
  triangle c d := by
    change (α_ c (𝟙_ (LensCokl C T.toStrongMonad)) d).hom ≫ (𝟙 c ⊗ₘ (λ_ d).hom) =
      (ρ_ c).hom ⊗ₘ 𝟙 d
    rw [associator_hom_eq, leftUnitor_hom_eq, rightUnitor_hom_eq, ← ofPair_id c, ← ofPair_id d]
    simp only [ofPair_tensorHom, ofPair_comp]
    congr 1
    · simpa [← id_tensorHom, ← tensorHom_id] using triangle c.as.outp d.as.outp
    · monoidal

private lemma braiding_naturality_aux [T.IsBraided] {c₁ d₁ c₂ d₂ : LensCokl C T.toStrongMonad}
    (f : c₁ ⟶ d₁) (g : c₂ ⟶ d₂) :
    (f ⊗ₘ g) ≫ ofPair (c := d₁ ⊗ d₂) (d := d₂ ⊗ d₁)
        (MonoidalLens.comonBraiding d₁.as.outp d₂.as.outp).hom (β_ d₁.as.inpt d₂.as.inpt).inv =
      ofPair (c := c₁ ⊗ c₂) (d := c₂ ⊗ c₁)
        (MonoidalLens.comonBraiding c₁.as.outp c₂.as.outp).hom (β_ c₁.as.inpt c₂.as.inpt).inv ≫
      (g ⊗ₘ f) := by
  apply hom_ext
  · apply Comon.ext
    simp only [comp_outpHom, tensorHom_outpHom, ofPair_outpHom, Comon.comp_hom',
      Comon.monoidal_tensorHom_hom, MonoidalLens.comonBraiding_hom_hom]
    exact braiding_naturality f.outpHom.hom g.outpHom.hom
  · rw [comp_ofPair_inptHom, ofPair_comp_inptHom]
    let u : c₁.as.outp.X ⊗ d₁.as.inpt ⟶ T.monad.obj c₁.as.inpt := f.inptHom
    let v : c₂.as.outp.X ⊗ d₂.as.inpt ⟶ T.monad.obj c₂.as.inpt := g.inptHom
    change ((c₁.as.outp.X ⊗ c₂.as.outp.X) ◁ (β_ d₁.as.inpt d₂.as.inpt).inv) ≫
        tensorμ c₁.as.outp.X c₂.as.outp.X d₁.as.inpt d₂.as.inpt ≫
        (u ⊗ₘ v) ≫
        Functor.LaxMonoidal.μ (T.monad : C ⥤ C) c₁.as.inpt c₂.as.inpt =
      ((β_ c₁.as.outp.X c₂.as.outp.X).hom ▷ (d₂.as.inpt ⊗ d₁.as.inpt)) ≫
        (tensorμ c₂.as.outp.X c₁.as.outp.X d₂.as.inpt d₁.as.inpt ≫
          (v ⊗ₘ u) ≫
          Functor.LaxMonoidal.μ (T.monad : C ⥤ C) c₂.as.inpt c₁.as.inpt) ≫
        T.monad.map (β_ c₁.as.inpt c₂.as.inpt).inv
    simp only [Category.assoc]
    rw [← SymmetricCategory.braiding_swap_eq_inv_braiding c₁.as.inpt c₂.as.inpt,
      MonoidalMonad.IsBraided.braided, braiding_naturality_assoc,
      whiskerLeft_braiding_inv_comp_tensorμ_assoc]

/-- Braided monoidal category structure on `LensCokl C T.toStrongMonad` when `T` is braided. -/
instance instBraidedCategory [T.IsBraided] : BraidedCategory (LensCokl C T.toStrongMonad) where
  braiding c d :=
    ofPairIso (MonoidalLens.comonBraiding c.as.outp d.as.outp) (β_ c.as.inpt d.as.inpt)
  braiding_naturality_right c {d₁ d₂} g := by
    simpa [← id_tensorHom, ← tensorHom_id] using braiding_naturality_aux (𝟙 c) g
  braiding_naturality_left {c₁ c₂} f d := by
    simpa [← id_tensorHom, ← tensorHom_id] using braiding_naturality_aux f (𝟙 d)
  hexagon_forward c d e := by
    simp only [← id_tensorHom, ← tensorHom_id]
    rw [associator_hom_eq, associator_hom_eq, associator_hom_eq, ← ofPair_id e, ← ofPair_id d]
    change ofPair _ _ ≫ ofPair (c := c ⊗ d ⊗ e) (d := (d ⊗ e) ⊗ c) _ _ ≫ ofPair _ _ =
      (ofPair (c := c ⊗ d) (d := d ⊗ c) _ _ ⊗ₘ ofPair _ _) ≫ ofPair _ _ ≫
        (ofPair _ _ ⊗ₘ ofPair (c := c ⊗ e) (d := e ⊗ c) _ _)
    simp only [ofPair_tensorHom, ofPair_comp]
    congr 1
    · apply Comon.ext
      simp only [Comon.comp_hom', MonoidalLens.comonBraiding_hom_hom,
        comon_associator_hom_hom, id_tensorHom, tensorHom_id]
      exact hexagon_forward c.as.outp.X d.as.outp.X e.as.outp.X
    · simp [id_tensorHom, tensorHom_id]
  hexagon_reverse c d e := by
    simp only [← id_tensorHom, ← tensorHom_id]
    rw [associator_inv_eq, associator_inv_eq, associator_inv_eq, ← ofPair_id c, ← ofPair_id d]
    change ofPair _ _ ≫ ofPair (c := (c ⊗ d) ⊗ e) (d := e ⊗ c ⊗ d) _ _ ≫ ofPair _ _ =
      (ofPair _ _ ⊗ₘ ofPair (c := d ⊗ e) (d := e ⊗ d) _ _) ≫ ofPair _ _ ≫
        (ofPair (c := c ⊗ e) (d := e ⊗ c) _ _ ⊗ₘ ofPair _ _)
    simp only [ofPair_tensorHom, ofPair_comp]
    congr 1
    · apply Comon.ext
      simp only [Comon.comp_hom', MonoidalLens.comonBraiding_hom_hom,
        comon_associator_inv_hom, id_tensorHom, tensorHom_id]
      exact hexagon_reverse c.as.outp.X d.as.outp.X e.as.outp.X
    · simp [id_tensorHom, tensorHom_id]

/-- Symmetric monoidal category structure on `LensCokl C T.toStrongMonad` when `T` is braided. -/
instance instSymmetricCategory [T.IsBraided] : SymmetricCategory (LensCokl C T.toStrongMonad) where
  symmetry c d := by
    change ofPair (c := c ⊗ d) (d := d ⊗ c)
        (MonoidalLens.comonBraiding c.as.outp d.as.outp).hom (β_ c.as.inpt d.as.inpt).inv ≫
      ofPair (c := d ⊗ c) (d := c ⊗ d)
        (MonoidalLens.comonBraiding d.as.outp c.as.outp).hom (β_ d.as.inpt c.as.inpt).inv =
      𝟙 (c ⊗ d)
    rw [ofPair_comp, ← ofPair_id (c ⊗ d)]
    congr 1
    · apply Comon.ext
      simp only [Comon.comp_hom', Comon.id_hom', MonoidalLens.comonBraiding_hom_hom]
      exact SymmetricCategory.symmetry c.as.outp.X d.as.outp.X
    · simp [← SymmetricCategory.braiding_swap_eq_inv_braiding, SymmetricCategory.symmetry]

@[simp] theorem braiding_hom_outpHom_hom [T.IsBraided] (c d : LensCokl C T.toStrongMonad) :
    ((β_ c d).hom.outpHom).hom = (β_ c.as.outp.X d.as.outp.X).hom := rfl

@[simp] theorem braiding_hom_inptHom [T.IsBraided] (c d : LensCokl C T.toStrongMonad) :
    (β_ c d).hom.inptHom =
      (ε[(c ⊗ d).as.outp.X] ▷ (d.as.inpt ⊗ c.as.inpt)) ≫
        (λ_ (d.as.inpt ⊗ c.as.inpt)).hom ≫
        (β_ c.as.inpt d.as.inpt).inv ≫ T.monad.η.app (c.as.inpt ⊗ d.as.inpt) := rfl

@[simp] theorem braiding_inv_outpHom_hom [T.IsBraided] (c d : LensCokl C T.toStrongMonad) :
    ((β_ c d).inv.outpHom).hom = (β_ c.as.outp.X d.as.outp.X).inv := rfl

@[simp] theorem braiding_inv_inptHom [T.IsBraided] (c d : LensCokl C T.toStrongMonad) :
    (β_ c d).inv.inptHom =
      (ε[(d ⊗ c).as.outp.X] ▷ (c.as.inpt ⊗ d.as.inpt)) ≫
        (λ_ (c.as.inpt ⊗ d.as.inpt)).hom ≫
        (β_ c.as.inpt d.as.inpt).hom ≫ T.monad.η.app (d.as.inpt ⊗ c.as.inpt) := rfl

end Monoidal

section OutpInclusion

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] [SymmetricCategory C]
  (T : MonoidalMonad C)

/-- Canonical cartesian output-inclusion functor `C ⥤ LensCokl C T.toStrongMonad`, sending an
object `X` to `(𝟙_ C, cartesianComon(X))` and a morphism `f : X ⟶ Y` to the pure chart
`ofPair ((cartesianComon C).map f) (𝟙 (𝟙_ C))`. -/
noncomputable def outpInclusion : C ⥤ LensCokl C T.toStrongMonad where
  obj X := LensCokl.mk ⟨𝟙_ C, (cartesianComon C).obj X⟩
  map f := ofPair ((cartesianComon C).map f) (𝟙 (𝟙_ C))
  map_id X :=
    (congrArg (fun h => ofPair (c := LensCokl.mk ⟨𝟙_ C, (cartesianComon C).obj X⟩)
        (d := LensCokl.mk ⟨𝟙_ C, (cartesianComon C).obj X⟩) h (𝟙 (𝟙_ C)))
      ((cartesianComon C).map_id X)).trans
      (ofPair_id (LensCokl.mk ⟨𝟙_ C, (cartesianComon C).obj X⟩))
  map_comp {X Y Z} f g :=
    (congrArg₂ (ofPair (c := LensCokl.mk ⟨𝟙_ C, (cartesianComon C).obj X⟩)
        (d := LensCokl.mk ⟨𝟙_ C, (cartesianComon C).obj Z⟩))
      ((cartesianComon C).map_comp f g) (Category.comp_id (𝟙 (𝟙_ C))).symm).trans
      (ofPair_comp
        (c := LensCokl.mk ⟨𝟙_ C, (cartesianComon C).obj X⟩)
        (d := LensCokl.mk ⟨𝟙_ C, (cartesianComon C).obj Y⟩)
        (e := LensCokl.mk ⟨𝟙_ C, (cartesianComon C).obj Z⟩)
        ((cartesianComon C).map f) (𝟙 (𝟙_ C))
        ((cartesianComon C).map g) (𝟙 (𝟙_ C))).symm

theorem outpInclusion_obj (X : C) :
    (outpInclusion C T).obj X = LensCokl.mk ⟨𝟙_ C, (cartesianComon C).obj X⟩ := rfl

@[simp] theorem outpInclusion_obj_as_inpt (X : C) :
    ((outpInclusion C T).obj X).as.inpt = 𝟙_ C := rfl

@[simp] theorem outpInclusion_obj_as_outp (X : C) :
    ((outpInclusion C T).obj X).as.outp = (cartesianComon C).obj X := rfl

theorem outpInclusion_map_def {X Y : C} (f : X ⟶ Y) :
    (outpInclusion C T).map f = ofPair ((cartesianComon C).map f) (𝟙 (𝟙_ C)) := rfl

@[simp] theorem outpInclusion_map_outpHom {X Y : C} (f : X ⟶ Y) :
    ((outpInclusion C T).map f).outpHom = (cartesianComon C).map f := rfl

@[simp] theorem outpInclusion_map_inptHom {X Y : C} (f : X ⟶ Y) :
    ((outpInclusion C T).map f).inptHom =
      (CartesianMonoidalCategory.toUnit X ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom ≫ T.monad.η.app (𝟙_ C) := by
  change (CartesianMonoidalCategory.toUnit X ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom ≫
      𝟙 (𝟙_ C) ≫ T.monad.η.app (𝟙_ C) = _
  rw [Category.id_comp]

private noncomputable abbrev outpεIso :
    𝟙_ (LensCokl C T.toStrongMonad) ≅ (outpInclusion C T).obj (𝟙_ C) :=
  ofPairIso (isoCartesianComon (𝟙_ (Comon C))) (Iso.refl (𝟙_ C))

private noncomputable abbrev outpμIso (X Y : C) :
    (outpInclusion C T).obj X ⊗ (outpInclusion C T).obj Y ≅
      (outpInclusion C T).obj (X ⊗ Y) :=
  ofPairIso (isoCartesianComon ((cartesianComon C).obj X ⊗ (cartesianComon C).obj Y)) (λ_ (𝟙_ C))

private lemma outpInclusion_μ_natural_left {X₁ X₂ : C} (f : X₁ ⟶ X₂) (Y : C) :
    ((outpInclusion C T).map f ▷ (outpInclusion C T).obj Y) ≫ (outpμIso C T X₂ Y).hom =
      (outpμIso C T X₁ Y).hom ≫ (outpInclusion C T).map (f ▷ Y) := by
  let c₁ := (outpInclusion C T).obj X₁
  let c₂ := (outpInclusion C T).obj X₂
  let cY := (outpInclusion C T).obj Y
  let c₁Y := (outpInclusion C T).obj (X₁ ⊗ Y)
  let c₂Y := (outpInclusion C T).obj (X₂ ⊗ Y)
  let pf : c₁.as.outp ⟶ c₂.as.outp := (cartesianComon C).map f
  let qf : c₂.as.inpt ⟶ c₁.as.inpt := 𝟙 (𝟙_ C)
  let pμ₂ : (c₂ ⊗ cY).as.outp ⟶ c₂Y.as.outp :=
    (isoCartesianComon ((cartesianComon C).obj X₂ ⊗ (cartesianComon C).obj Y)).hom
  let qμ₂ : c₂Y.as.inpt ⟶ (c₂ ⊗ cY).as.inpt := (λ_ (𝟙_ C)).inv
  let pμ₁ : (c₁ ⊗ cY).as.outp ⟶ c₁Y.as.outp :=
    (isoCartesianComon ((cartesianComon C).obj X₁ ⊗ (cartesianComon C).obj Y)).hom
  let qμ₁ : c₁Y.as.inpt ⟶ (c₁ ⊗ cY).as.inpt := (λ_ (𝟙_ C)).inv
  let pfY : c₁Y.as.outp ⟶ c₂Y.as.outp := (cartesianComon C).map (f ▷ Y)
  let qfY : c₂Y.as.inpt ⟶ c₁Y.as.inpt := 𝟙 (𝟙_ C)
  change (ofPair pf qf ⊗ₘ 𝟙 cY) ≫ ofPair pμ₂ qμ₂ = ofPair pμ₁ qμ₁ ≫ ofPair pfY qfY
  rw [← ofPair_id cY, ofPair_tensorHom, ofPair_comp, ofPair_comp]
  congr 1
  · apply Comon.ext
    change (f ⊗ₘ 𝟙 Y) ≫ 𝟙 (X₂ ⊗ Y) = 𝟙 (X₁ ⊗ Y) ≫ (f ▷ Y)
    rw [Category.comp_id, Category.id_comp, tensorHom_id]
  · change (λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).inv
    rw [id_tensorHom_id, Category.comp_id, Category.id_comp]

private lemma outpInclusion_μ_natural_right (X : C) {Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂) :
    ((outpInclusion C T).obj X ◁ (outpInclusion C T).map g) ≫ (outpμIso C T X Y₂).hom =
      (outpμIso C T X Y₁).hom ≫ (outpInclusion C T).map (X ◁ g) := by
  let cX := (outpInclusion C T).obj X
  let c₁ := (outpInclusion C T).obj Y₁
  let c₂ := (outpInclusion C T).obj Y₂
  let cX₁ := (outpInclusion C T).obj (X ⊗ Y₁)
  let cX₂ := (outpInclusion C T).obj (X ⊗ Y₂)
  let pg : c₁.as.outp ⟶ c₂.as.outp := (cartesianComon C).map g
  let qg : c₂.as.inpt ⟶ c₁.as.inpt := 𝟙 (𝟙_ C)
  let pμ₂ : (cX ⊗ c₂).as.outp ⟶ cX₂.as.outp :=
    (isoCartesianComon ((cartesianComon C).obj X ⊗ (cartesianComon C).obj Y₂)).hom
  let qμ₂ : cX₂.as.inpt ⟶ (cX ⊗ c₂).as.inpt := (λ_ (𝟙_ C)).inv
  let pμ₁ : (cX ⊗ c₁).as.outp ⟶ cX₁.as.outp :=
    (isoCartesianComon ((cartesianComon C).obj X ⊗ (cartesianComon C).obj Y₁)).hom
  let qμ₁ : cX₁.as.inpt ⟶ (cX ⊗ c₁).as.inpt := (λ_ (𝟙_ C)).inv
  let pXg : cX₁.as.outp ⟶ cX₂.as.outp := (cartesianComon C).map (X ◁ g)
  let qXg : cX₂.as.inpt ⟶ cX₁.as.inpt := 𝟙 (𝟙_ C)
  change (𝟙 cX ⊗ₘ ofPair pg qg) ≫ ofPair pμ₂ qμ₂ = ofPair pμ₁ qμ₁ ≫ ofPair pXg qXg
  rw [← ofPair_id cX, ofPair_tensorHom, ofPair_comp, ofPair_comp]
  congr 1
  · apply Comon.ext
    change (𝟙 X ⊗ₘ g) ≫ 𝟙 (X ⊗ Y₂) = 𝟙 (X ⊗ Y₁) ≫ (X ◁ g)
    rw [Category.comp_id, Category.id_comp, id_tensorHom]
  · change (λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).inv
    rw [id_tensorHom_id, Category.comp_id, Category.id_comp]

private lemma outpInclusion_associativity (X Y Z : C) :
    ((outpμIso C T X Y).hom ▷ (outpInclusion C T).obj Z) ≫
        (outpμIso C T (X ⊗ Y) Z).hom ≫ (outpInclusion C T).map (α_ X Y Z).hom =
      (α_ ((outpInclusion C T).obj X) ((outpInclusion C T).obj Y)
        ((outpInclusion C T).obj Z)).hom ≫
        ((outpInclusion C T).obj X ◁ (outpμIso C T Y Z).hom) ≫
        (outpμIso C T X (Y ⊗ Z)).hom := by
  let cX := (outpInclusion C T).obj X
  let cY := (outpInclusion C T).obj Y
  let cZ := (outpInclusion C T).obj Z
  let cXY := (outpInclusion C T).obj (X ⊗ Y)
  let cYZ := (outpInclusion C T).obj (Y ⊗ Z)
  let cXY_Z := (outpInclusion C T).obj ((X ⊗ Y) ⊗ Z)
  let cX_YZ := (outpInclusion C T).obj (X ⊗ Y ⊗ Z)
  let pXY : (cX ⊗ cY).as.outp ⟶ cXY.as.outp :=
    (isoCartesianComon ((cartesianComon C).obj X ⊗ (cartesianComon C).obj Y)).hom
  let qXY : cXY.as.inpt ⟶ (cX ⊗ cY).as.inpt := (λ_ (𝟙_ C)).inv
  let pXY_Z : (cXY ⊗ cZ).as.outp ⟶ cXY_Z.as.outp :=
    (isoCartesianComon ((cartesianComon C).obj (X ⊗ Y) ⊗ (cartesianComon C).obj Z)).hom
  let qXY_Z : cXY_Z.as.inpt ⟶ (cXY ⊗ cZ).as.inpt := (λ_ (𝟙_ C)).inv
  let pα : cXY_Z.as.outp ⟶ cX_YZ.as.outp := (cartesianComon C).map (α_ X Y Z).hom
  let qα : cX_YZ.as.inpt ⟶ cXY_Z.as.inpt := 𝟙 (𝟙_ C)
  let pYZ : (cY ⊗ cZ).as.outp ⟶ cYZ.as.outp :=
    (isoCartesianComon ((cartesianComon C).obj Y ⊗ (cartesianComon C).obj Z)).hom
  let qYZ : cYZ.as.inpt ⟶ (cY ⊗ cZ).as.inpt := (λ_ (𝟙_ C)).inv
  let pX_YZ : (cX ⊗ cYZ).as.outp ⟶ cX_YZ.as.outp :=
    (isoCartesianComon ((cartesianComon C).obj X ⊗ (cartesianComon C).obj (Y ⊗ Z))).hom
  let qX_YZ : cX_YZ.as.inpt ⟶ (cX ⊗ cYZ).as.inpt := (λ_ (𝟙_ C)).inv
  change (ofPair pXY qXY ⊗ₘ 𝟙 cZ) ≫ ofPair pXY_Z qXY_Z ≫ ofPair pα qα =
    (α_ cX cY cZ).hom ≫ (𝟙 cX ⊗ₘ ofPair pYZ qYZ) ≫ ofPair pX_YZ qX_YZ
  rw [associator_hom_eq, ← ofPair_id cZ, ← ofPair_id cX,
    ofPair_tensorHom, ofPair_tensorHom, ofPair_comp, ofPair_comp, ofPair_comp, ofPair_comp]
  congr 1
  · apply Comon.ext
    change (𝟙 (X ⊗ Y) ⊗ₘ 𝟙 Z) ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ (α_ X Y Z).hom =
      (α_ cX.as.outp cY.as.outp cZ.as.outp).hom.hom ≫ (𝟙 X ⊗ₘ 𝟙 (Y ⊗ Z)) ≫ 𝟙 (X ⊗ Y ⊗ Z)
    rw [comon_associator_hom_hom]
    change (𝟙 (X ⊗ Y) ⊗ₘ 𝟙 Z) ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ (α_ X Y Z).hom =
      (α_ X Y Z).hom ≫ (𝟙 X ⊗ₘ 𝟙 (Y ⊗ Z)) ≫ 𝟙 (X ⊗ Y ⊗ Z)
    simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]
  · change (𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).inv) ≫ ((λ_ (𝟙_ C)).inv ⊗ₘ 𝟙 (𝟙_ C)) =
      ((λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).inv)) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv
    simp only [Category.id_comp, tensorHom_id, id_tensorHom]
    monoidal

private lemma outpInclusion_left_unitality (X : C) :
    (λ_ ((outpInclusion C T).obj X)).hom =
      ((outpεIso C T).hom ▷ (outpInclusion C T).obj X) ≫
        (outpμIso C T (𝟙_ C) X).hom ≫ (outpInclusion C T).map (λ_ X).hom := by
  let cX := (outpInclusion C T).obj X
  let cI := (outpInclusion C T).obj (𝟙_ C)
  let cIX := (outpInclusion C T).obj (𝟙_ C ⊗ X)
  let pε : (𝟙_ (LensCokl C T.toStrongMonad)).as.outp ⟶ cI.as.outp :=
    (isoCartesianComon (𝟙_ (Comon C))).hom
  let qε : cI.as.inpt ⟶ (𝟙_ (LensCokl C T.toStrongMonad)).as.inpt := 𝟙 (𝟙_ C)
  let pμ : (cI ⊗ cX).as.outp ⟶ cIX.as.outp :=
    (isoCartesianComon ((cartesianComon C).obj (𝟙_ C) ⊗ (cartesianComon C).obj X)).hom
  let qμ : cIX.as.inpt ⟶ (cI ⊗ cX).as.inpt := (λ_ (𝟙_ C)).inv
  let pLam : cIX.as.outp ⟶ cX.as.outp := (cartesianComon C).map (λ_ X).hom
  let qLam : cX.as.inpt ⟶ cIX.as.inpt := 𝟙 (𝟙_ C)
  change (λ_ cX).hom = (ofPair pε qε ⊗ₘ 𝟙 cX) ≫ ofPair pμ qμ ≫ ofPair pLam qLam
  rw [leftUnitor_hom_eq, ← ofPair_id cX, ofPair_tensorHom, ofPair_comp, ofPair_comp]
  congr 1
  · apply Comon.ext
    change (λ_ cX.as.outp).hom.hom = (𝟙 (𝟙_ C) ⊗ₘ 𝟙 X) ≫ 𝟙 (𝟙_ C ⊗ X) ≫ (λ_ X).hom
    rw [comon_leftUnitor_hom_hom]
    change (λ_ X).hom = (𝟙 (𝟙_ C) ⊗ₘ 𝟙 X) ≫ 𝟙 (𝟙_ C ⊗ X) ≫ (λ_ X).hom
    simp only [id_tensorHom_id, Category.id_comp]
  · change (λ_ (𝟙_ C)).inv = (𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).inv) ≫ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C))
    simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]

private lemma outpInclusion_right_unitality (X : C) :
    (ρ_ ((outpInclusion C T).obj X)).hom =
      ((outpInclusion C T).obj X ◁ (outpεIso C T).hom) ≫
        (outpμIso C T X (𝟙_ C)).hom ≫ (outpInclusion C T).map (ρ_ X).hom := by
  let cX := (outpInclusion C T).obj X
  let cI := (outpInclusion C T).obj (𝟙_ C)
  let cXI := (outpInclusion C T).obj (X ⊗ 𝟙_ C)
  let pε : (𝟙_ (LensCokl C T.toStrongMonad)).as.outp ⟶ cI.as.outp :=
    (isoCartesianComon (𝟙_ (Comon C))).hom
  let qε : cI.as.inpt ⟶ (𝟙_ (LensCokl C T.toStrongMonad)).as.inpt := 𝟙 (𝟙_ C)
  let pμ : (cX ⊗ cI).as.outp ⟶ cXI.as.outp :=
    (isoCartesianComon ((cartesianComon C).obj X ⊗ (cartesianComon C).obj (𝟙_ C))).hom
  let qμ : cXI.as.inpt ⟶ (cX ⊗ cI).as.inpt := (λ_ (𝟙_ C)).inv
  let pRho : cXI.as.outp ⟶ cX.as.outp := (cartesianComon C).map (ρ_ X).hom
  let qRho : cX.as.inpt ⟶ cXI.as.inpt := 𝟙 (𝟙_ C)
  change (ρ_ cX).hom = (𝟙 cX ⊗ₘ ofPair pε qε) ≫ ofPair pμ qμ ≫ ofPair pRho qRho
  rw [rightUnitor_hom_eq, ← ofPair_id cX, ofPair_tensorHom, ofPair_comp, ofPair_comp]
  congr 1
  · apply Comon.ext
    change (ρ_ cX.as.outp).hom.hom = (𝟙 X ⊗ₘ 𝟙 (𝟙_ C)) ≫ 𝟙 (X ⊗ 𝟙_ C) ≫ (ρ_ X).hom
    rw [comon_rightUnitor_hom_hom]
    change (ρ_ X).hom = (𝟙 X ⊗ₘ 𝟙 (𝟙_ C)) ≫ 𝟙 (X ⊗ 𝟙_ C) ≫ (ρ_ X).hom
    simp only [id_tensorHom_id, Category.id_comp]
  · change (ρ_ (𝟙_ C)).inv = (𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).inv) ≫ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C))
    simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]
    monoidal

/-- The canonical output-inclusion functor `LensCokl.outpInclusion C T` is strong monoidal
whenever `T` is a braided monoidal monad. -/
noncomputable instance instMonoidalOutpInclusion [T.IsBraided] :
    (outpInclusion C T).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := ofPairIso (isoCartesianComon (𝟙_ (Comon C))) (Iso.refl (𝟙_ C))
      μIso := fun X Y =>
        ofPairIso (isoCartesianComon ((cartesianComon C).obj X ⊗ (cartesianComon C).obj Y))
          (λ_ (𝟙_ C))
      μIso_hom_natural_left := fun f Y => by exact outpInclusion_μ_natural_left C T f Y
      μIso_hom_natural_right := fun X g => by exact outpInclusion_μ_natural_right C T X g
      associativity := fun X Y Z => by exact outpInclusion_associativity C T X Y Z
      left_unitality := fun X => by exact outpInclusion_left_unitality C T X
      right_unitality := fun X => by exact outpInclusion_right_unitality C T X }

@[simp] theorem outpInclusion_ε [T.IsBraided] :
    Functor.LaxMonoidal.ε (outpInclusion C T) =
      ofPair (c := 𝟙_ (LensCokl C T.toStrongMonad)) (d := (outpInclusion C T).obj (𝟙_ C))
        (isoCartesianComon (𝟙_ (Comon C))).hom (𝟙 (𝟙_ C)) := rfl

@[simp] theorem outpInclusion_η [T.IsBraided] :
    Functor.OplaxMonoidal.η (outpInclusion C T) =
      ofPair (c := (outpInclusion C T).obj (𝟙_ C)) (d := 𝟙_ (LensCokl C T.toStrongMonad))
        (isoCartesianComon (𝟙_ (Comon C))).inv (𝟙 (𝟙_ C)) := rfl

@[simp] theorem outpInclusion_μ [T.IsBraided] (X Y : C) :
    Functor.LaxMonoidal.μ (outpInclusion C T) X Y =
      ofPair (c := (outpInclusion C T).obj X ⊗ (outpInclusion C T).obj Y)
        (d := (outpInclusion C T).obj (X ⊗ Y))
        (isoCartesianComon ((cartesianComon C).obj X ⊗ (cartesianComon C).obj Y)).hom
        (λ_ (𝟙_ C)).inv := rfl

@[simp] theorem outpInclusion_δ [T.IsBraided] (X Y : C) :
    Functor.OplaxMonoidal.δ (outpInclusion C T) X Y =
      ofPair (c := (outpInclusion C T).obj (X ⊗ Y))
        (d := (outpInclusion C T).obj X ⊗ (outpInclusion C T).obj Y)
        (isoCartesianComon ((cartesianComon C).obj X ⊗ (cartesianComon C).obj Y)).inv
        (λ_ (𝟙_ C)).hom := rfl

/-- The canonical output-inclusion functor `LensCokl.outpInclusion C T` is braided (hence
symmetric) monoidal whenever `T` is a braided monoidal monad. -/
noncomputable instance instBraidedOutpInclusion [T.IsBraided] :
    (outpInclusion C T).Braided where
  braided X Y := by
    let cX := (outpInclusion C T).obj X
    let cY := (outpInclusion C T).obj Y
    let cXY := (outpInclusion C T).obj (X ⊗ Y)
    let cYX := (outpInclusion C T).obj (Y ⊗ X)
    let pμXY : (cX ⊗ cY).as.outp ⟶ cXY.as.outp :=
      (isoCartesianComon ((cartesianComon C).obj X ⊗ (cartesianComon C).obj Y)).hom
    let qμXY : cXY.as.inpt ⟶ (cX ⊗ cY).as.inpt := (λ_ (𝟙_ C)).inv
    let pμYX : (cY ⊗ cX).as.outp ⟶ cYX.as.outp :=
      (isoCartesianComon ((cartesianComon C).obj Y ⊗ (cartesianComon C).obj X)).hom
    let qμYX : cYX.as.inpt ⟶ (cY ⊗ cX).as.inpt := (λ_ (𝟙_ C)).inv
    let pβ : cXY.as.outp ⟶ cYX.as.outp := (cartesianComon C).map (β_ X Y).hom
    let qβ : cYX.as.inpt ⟶ cXY.as.inpt := 𝟙 (𝟙_ C)
    let pβ' : (cX ⊗ cY).as.outp ⟶ (cY ⊗ cX).as.outp :=
      (MonoidalLens.comonBraiding cX.as.outp cY.as.outp).hom
    let qβ' : (cY ⊗ cX).as.inpt ⟶ (cX ⊗ cY).as.inpt := (β_ cX.as.inpt cY.as.inpt).inv
    change ofPair pμXY qμXY ≫ ofPair pβ qβ = ofPair pβ' qβ' ≫ ofPair pμYX qμYX
    rw [ofPair_comp, ofPair_comp]
    congr 1
    · apply Comon.ext
      change 𝟙 (X ⊗ Y) ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 (Y ⊗ X)
      rw [Category.id_comp, Category.comp_id]
    · change 𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).inv ≫ (β_ (𝟙_ C) (𝟙_ C)).inv
      rw [Category.id_comp, ← cancel_mono (β_ (𝟙_ C) (𝟙_ C)).hom, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
      have hβ : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
        rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
      rw [hβ, Category.comp_id]

end OutpInclusion

end LensCokl

/-! ### 3. Non-Degenerate Witnesses in `Type 0` -/

namespace MonoidalLens

/-- Concrete monoidal lens object in `Type 0` with `ℕ` input and `Bool` output comonoid. -/
def natBoolLens : MonoidalLens (Type 0) where
  inpt := ℕ
  outp := (cartesianComon (Type 0)).obj Bool

theorem natBoolLens_def :
    natBoolLens = ⟨ℕ, (cartesianComon (Type 0)).obj Bool⟩ := rfl

/-- Concrete monoidal lens object in `Type 0` with `Bool` input and `ℕ` output comonoid. -/
def boolNatLens : MonoidalLens (Type 0) where
  inpt := Bool
  outp := (cartesianComon (Type 0)).obj ℕ

theorem boolNatLens_def :
    boolNatLens = ⟨Bool, (cartesianComon (Type 0)).obj ℕ⟩ := rfl

@[simp] theorem natBoolLens_inpt : natBoolLens.inpt = ℕ := rfl

@[simp] theorem natBoolLens_outp : natBoolLens.outp = (cartesianComon (Type 0)).obj Bool := rfl

@[simp] theorem boolNatLens_inpt : boolNatLens.inpt = Bool := rfl

@[simp] theorem boolNatLens_outp : boolNatLens.outp = (cartesianComon (Type 0)).obj ℕ := rfl

/-- A concrete non-identity lens morphism from `natBoolLens` to `boolNatLens` in `Type 0`. -/
def natBoolToBoolNat : natBoolLens ⟶ boolNatLens where
  outpHom :=
    (cartesianComon (Type 0)).map (TypeCat.ofHom fun b : Bool => if b then (1 : ℕ) else 0)
  inptHom := TypeCat.ofHom fun p : Bool × Bool => if p.1 && p.2 then (2 : ℕ) else (1 : ℕ)

theorem natBoolToBoolNat_def :
    natBoolToBoolNat =
      ⟨(cartesianComon (Type 0)).map
          (TypeCat.ofHom fun b : Bool => if b then (1 : ℕ) else 0),
        TypeCat.ofHom fun p : Bool × Bool => if p.1 && p.2 then (2 : ℕ) else (1 : ℕ)⟩ := rfl

theorem natBoolToBoolNat_outpHom_apply (b : Bool) :
    (natBoolToBoolNat.outpHom.hom : Bool ⟶ ℕ) b = if b then (1 : ℕ) else 0 := rfl

theorem natBoolToBoolNat_inptHom_apply (b₁ b₂ : Bool) :
    (natBoolToBoolNat.inptHom : Bool × Bool ⟶ ℕ) (b₁, b₂) =
      if b₁ && b₂ then (2 : ℕ) else 1 := rfl

/-- Concrete `LensCokl` morphism in `Type 0` for the identity monoidal monad. -/
def natBoolCoklHom :
    LensCokl.mk (T := (MonoidalMonad.id (Type 0)).toStrongMonad) natBoolLens ⟶
      LensCokl.mk (T := (MonoidalMonad.id (Type 0)).toStrongMonad) boolNatLens where
  outpHom := natBoolToBoolNat.outpHom
  inptHom := natBoolToBoolNat.inptHom

theorem natBoolCoklHom_def :
    natBoolCoklHom = ⟨natBoolToBoolNat.outpHom, natBoolToBoolNat.inptHom⟩ := rfl

theorem natBoolCoklHom_outpHom_apply (b : Bool) :
    (natBoolCoklHom.outpHom.hom : Bool ⟶ ℕ) b = if b then (1 : ℕ) else 0 := rfl

theorem natBoolCoklHom_inptHom_apply (b₁ b₂ : Bool) :
    (natBoolCoklHom.inptHom : Bool × Bool ⟶ ℕ) (b₁, b₂) =
      if b₁ && b₂ then (2 : ℕ) else 1 := rfl

end MonoidalLens

namespace TMonoid

/-- Concrete non-degenerate `T`-monoid on `(ℕ, 0, +)` for the identity monoidal monad in
`Type 0`. -/
def natAddTMonoid : TMonoid (MonoidalMonad.id (Type 0)) :=
  let _ : MonObj (ℕ : Type 0) :=
    { one := TypeCat.ofHom fun _ : PUnit => (0 : ℕ)
      mul := TypeCat.ofHom fun p : ℕ × ℕ => p.1 + p.2
      one_mul := by ext ⟨⟨⟩, n⟩; exact Nat.zero_add n
      mul_one := by ext ⟨n, ⟨⟩⟩; exact Nat.add_zero n
      mul_assoc := by ext ⟨⟨a, b⟩, c⟩; exact Nat.add_assoc a b c }
  ofId (ℕ : Type 0)

@[simp] theorem natAddTMonoid_carrier : natAddTMonoid.carrier = ℕ := rfl

@[simp] theorem natAddTMonoid_alg : natAddTMonoid.alg = 𝟙 (ℕ : Type 0) := rfl

/-- Concrete braided writer monoidal monad `X ↦ ℕ × X` in `Type 0` induced by `(ℕ, 0, +)`. -/
def natAddWriterMonoidalMonad : MonoidalMonad (Type 0) :=
  let _ : MonObj (ℕ : Type 0) :=
    { one := TypeCat.ofHom fun _ : PUnit => (0 : ℕ)
      mul := TypeCat.ofHom fun p : ℕ × ℕ => p.1 + p.2
      one_mul := by ext ⟨⟨⟩, n⟩; exact Nat.zero_add n
      mul_one := by ext ⟨n, ⟨⟩⟩; exact Nat.add_zero n
      mul_assoc := by ext ⟨⟨a, b⟩, c⟩; exact Nat.add_assoc a b c }
  let _ : IsCommMonObj (ℕ : Type 0) :=
    { mul_comm := by ext ⟨a, b⟩; exact Nat.add_comm b a }
  writerMonoidalMonad (ℕ : Type 0)

@[simp] theorem natAddWriterMonoidalMonad_obj (X : Type 0) :
    natAddWriterMonoidalMonad.monad.obj X = (ℕ × X) := rfl

theorem natAddWriterMonoidalMonad_map {X Y : Type 0} (f : X ⟶ Y) :
    natAddWriterMonoidalMonad.monad.map f =
      TypeCat.ofHom (fun p : ℕ × X => (p.1, f p.2)) := rfl

/-- `natAddWriterMonoidalMonad` is a braided monoidal monad. -/
instance instIsBraidedNatAddWriter : natAddWriterMonoidalMonad.IsBraided := by
  let _ : MonObj (ℕ : Type 0) :=
    { one := TypeCat.ofHom fun _ : PUnit => (0 : ℕ)
      mul := TypeCat.ofHom fun p : ℕ × ℕ => p.1 + p.2
      one_mul := by ext ⟨⟨⟩, n⟩; exact Nat.zero_add n
      mul_one := by ext ⟨n, ⟨⟩⟩; exact Nat.add_zero n
      mul_assoc := by ext ⟨⟨a, b⟩, c⟩; exact Nat.add_assoc a b c }
  let _ : IsCommMonObj (ℕ : Type 0) :=
    { mul_comm := by ext ⟨a, b⟩; exact Nat.add_comm b a }
  exact instIsBraidedWriterMonoidalMonad (ℕ : Type 0)

/-- Concrete non-vacuity witness for `LensCokl.outpInclusion` in `Type 0` with the braided
additive writer monad `natAddWriterMonoidalMonad`, mapping `Bool → ℕ` into
`LensCokl (Type 0) natAddWriterMonoidalMonad.toStrongMonad`. -/
noncomputable def boolToNatWriterOutpInclusion :
    (LensCokl.outpInclusion (Type 0) natAddWriterMonoidalMonad).obj Bool ⟶
      (LensCokl.outpInclusion (Type 0) natAddWriterMonoidalMonad).obj ℕ :=
  (LensCokl.outpInclusion (Type 0) natAddWriterMonoidalMonad).map
    (TypeCat.ofHom fun b : Bool => if b then (1 : ℕ) else 0)

theorem boolToNatWriterOutpInclusion_def :
    boolToNatWriterOutpInclusion =
      (LensCokl.outpInclusion (Type 0) natAddWriterMonoidalMonad).map
        (TypeCat.ofHom fun b : Bool => if b then (1 : ℕ) else 0) := rfl

theorem boolToNatWriterOutpInclusion_outpHom_apply (b : Bool) :
    (boolToNatWriterOutpInclusion.outpHom.hom : Bool ⟶ ℕ) b = if b then (1 : ℕ) else 0 := rfl

/-- Non-degeneracy witness verifying the braided monoidal compatibility of
`LensCokl.outpInclusion` with `natAddWriterMonoidalMonad` on `Bool` and `ℕ`. -/
theorem boolToNatWriterOutpInclusion_braided_witness :
    Functor.LaxMonoidal.μ (LensCokl.outpInclusion (Type 0) natAddWriterMonoidalMonad) Bool ℕ ≫
        (LensCokl.outpInclusion (Type 0) natAddWriterMonoidalMonad).map (β_ Bool ℕ).hom =
      (β_ ((LensCokl.outpInclusion (Type 0) natAddWriterMonoidalMonad).obj Bool)
        ((LensCokl.outpInclusion (Type 0) natAddWriterMonoidalMonad).obj ℕ)).hom ≫
        Functor.LaxMonoidal.μ (LensCokl.outpInclusion (Type 0) natAddWriterMonoidalMonad) ℕ Bool :=
  Functor.LaxBraided.braided Bool ℕ

end TMonoid

end CategoryTheory
