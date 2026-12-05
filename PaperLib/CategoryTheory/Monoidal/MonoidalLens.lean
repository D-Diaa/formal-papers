module

public import Mathlib.CategoryTheory.Monad.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Comon_
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Symmetric Monoidal Lenses, Strong and Monoidal Monads, and T-Monoids

This module develops symmetric monoidal lenses, strong and monoidal monads, writer monoidal
monads from commutative monoid objects, and `T`-monoids over a monoidal category `C`:

1. `CategoryTheory.MonoidalLens`: the symmetric monoidal category of lenses whose forward maps
   are comonoid homomorphisms in `Comon C` and whose backward maps pass through the comonoid.
2. `CategoryTheory.StrongMonad` and `CategoryTheory.MonoidalMonad`: Kock's strong monads and
   lax monoidal monads, the braiding predicate `MonoidalMonad.IsBraided`, `toStrongMonad`,
   `MonoidalMonad.id`, and morphisms `StrongMonadHom` and `MonoidalMonadHom`.
3. `CategoryTheory.writerMonad` and `CategoryTheory.writerMonoidalMonad`: the writer monad
   `X ↦ R ⊗ X` for a monoid object `R`, promoted to a braided monoidal monad when `R` is
   commutative (`IsCommMonObj R`).
4. `CategoryTheory.TMonoid`: `T`-algebras equipped with a compatible internal monoid structure.

All proofs rely only on standard Lean axioms.
-/

@[expose] public section

universe v v' u u'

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

private lemma comon_tensorUnit_counit : ε[(𝟙_ (Comon C)).X] = 𝟙 (𝟙_ C) := rfl

@[reassoc]
private lemma tensorμ_comp_tensorμ (X₁ X₂ Y₁ Y₂ : C) :
    tensorμ X₁ X₂ Y₁ Y₂ ≫ tensorμ X₁ Y₁ X₂ Y₂ = 𝟙 ((X₁ ⊗ X₂) ⊗ Y₁ ⊗ Y₂) := by
  have h : tensorμ X₁ Y₁ X₂ Y₂ = tensorδ X₁ X₂ Y₁ Y₂ := by
    simp [tensorμ, tensorδ, SymmetricCategory.braiding_swap_eq_inv_braiding]
  rw [h, tensorμ_tensorδ]

@[reassoc]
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

/-! ### 1. Symmetric Monoidal Lenses -/

/-- An object of the symmetric monoidal category of lenses over `C`, consisting of a backward
carrier `inpt : C` and a forward comonoid `outp : Comon C`. -/
@[ext]
structure MonoidalLens (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] where
  /-- The contravariant (backward) carrier object. -/
  inpt : C
  /-- The covariant (forward) comonoid object. -/
  outp : Comon C

namespace MonoidalLens

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The symmetry isomorphism `A ⊗ B ≅ B ⊗ A` in `Comon C` induced by the braiding of `C`. -/
def comonBraiding (A B : Comon C) : A ⊗ B ≅ B ⊗ A :=
  Comon.mkIso (β_ A.X B.X : (A ⊗ B).X ≅ (B ⊗ A).X)
    (by
      change (β_ A.X B.X).hom ≫ ε[B.X ⊗ A.X] = ε[A.X ⊗ B.X]
      simp only [Comon.tensorObj_counit]
      rw [← braiding_naturality_assoc, braiding_leftUnitor]
      have h : (ρ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom := by monoidal
      rw [h])
    (by
      change (β_ A.X B.X).hom ≫ Δ[B.X ⊗ A.X] =
        Δ[A.X ⊗ B.X] ≫ ((β_ A.X B.X).hom ⊗ₘ (β_ A.X B.X).hom)
      simp only [Comon.tensorObj_comul]
      rw [← braiding_naturality_assoc, braiding_tensor_comp_tensorμ, Category.assoc])

@[simp] theorem comonBraiding_hom_hom (A B : Comon C) :
    (comonBraiding A B).hom.hom = (β_ A.X B.X).hom := rfl

@[simp] theorem comonBraiding_inv_hom (A B : Comon C) :
    (comonBraiding A B).inv.hom = (β_ A.X B.X).inv := rfl

/-- A morphism of monoidal lenses from `c` to `d` consists of a forward comonoid homomorphism
`c.outp ⟶ d.outp` and a backward morphism `c.outp.X ⊗ d.inpt ⟶ c.inpt`. -/
@[ext]
structure Hom (c d : MonoidalLens C) where
  /-- Forward comonoid homomorphism. -/
  outpHom : c.outp ⟶ d.outp
  /-- Backward update morphism. -/
  inptHom : c.outp.X ⊗ d.inpt ⟶ c.inpt

/-- The identity morphism on a monoidal lens. -/
def id (c : MonoidalLens C) : Hom c c where
  outpHom := 𝟙 c.outp
  inptHom := (ε[c.outp.X] ▷ c.inpt) ≫ (λ_ c.inpt).hom

theorem id_def (c : MonoidalLens C) :
    MonoidalLens.id c = ⟨𝟙 c.outp, (ε[c.outp.X] ▷ c.inpt) ≫ (λ_ c.inpt).hom⟩ := rfl

/-- Composition of monoidal lens morphisms. -/
def comp {c d e : MonoidalLens C} (f : Hom c d) (g : Hom d e) : Hom c e where
  outpHom := f.outpHom ≫ g.outpHom
  inptHom :=
    (Δ[c.outp.X] ▷ e.inpt) ≫ (α_ c.outp.X c.outp.X e.inpt).hom ≫
      (c.outp.X ◁ (f.outpHom.hom ▷ e.inpt ≫ g.inptHom)) ≫ f.inptHom

theorem comp_def {c d e : MonoidalLens C} (f : Hom c d) (g : Hom d e) :
    MonoidalLens.comp f g =
      ⟨f.outpHom ≫ g.outpHom,
        (Δ[c.outp.X] ▷ e.inpt) ≫ (α_ c.outp.X c.outp.X e.inpt).hom ≫
          (c.outp.X ◁ (f.outpHom.hom ▷ e.inpt ≫ g.inptHom)) ≫ f.inptHom⟩ := rfl

/-- Category structure on `MonoidalLens C`. -/
instance instCategory : Category (MonoidalLens C) where
  Hom := Hom
  id := id
  comp := comp
  id_comp {c d} f := by
    apply Hom.ext
    · simp [id, comp]
    · dsimp [id, comp]
      rw [id_whiskerRight, Category.id_comp, whisker_exchange_assoc,
        ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, ComonObj.counit_comul]
      have h1 : (λ_ c.outp.X).inv ▷ d.inpt ≫ (α_ (𝟙_ C) c.outp.X d.inpt).hom =
          (λ_ (c.outp.X ⊗ d.inpt)).inv := by monoidal
      rw [reassoc_of% h1, ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  comp_id {c d} f := by
    apply Hom.ext
    · simp [id, comp]
    · dsimp [id, comp]
      rw [← comp_whiskerRight_assoc, IsComonHom.hom_counit]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, ComonObj.comul_counit]
      have h : (ρ_ c.outp.X).inv ▷ d.inpt ≫ (α_ c.outp.X (𝟙_ C) d.inpt).hom ≫
          c.outp.X ◁ (λ_ d.inpt).hom = 𝟙 (c.outp.X ⊗ d.inpt) := by monoidal
      rw [reassoc_of% h]
  assoc {c d e b} f g h := by
    apply Hom.ext
    · simp [comp]
    · dsimp [comp]
      simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      have hpref := comon_assoc_prefix f.outpHom.hom (g.outpHom.hom ▷ b.inpt ≫ h.inptHom)
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at hpref
      rw [reassoc_of% hpref]

@[ext] theorem hom_ext {c d : MonoidalLens C} {f g : c ⟶ d}
    (hout : f.outpHom = g.outpHom) (hin : f.inptHom = g.inptHom) : f = g :=
  Hom.ext hout hin

@[simp] theorem id_outpHom (c : MonoidalLens C) : (𝟙 c : c ⟶ c).outpHom = 𝟙 c.outp := rfl

@[simp] theorem id_inptHom (c : MonoidalLens C) :
    (𝟙 c : c ⟶ c).inptHom = (ε[c.outp.X] ▷ c.inpt) ≫ (λ_ c.inpt).hom := rfl

@[simp] theorem comp_outpHom {c d e : MonoidalLens C} (f : c ⟶ d) (g : d ⟶ e) :
    (f ≫ g).outpHom = f.outpHom ≫ g.outpHom := rfl

@[simp] theorem comp_inptHom {c d e : MonoidalLens C} (f : c ⟶ d) (g : d ⟶ e) :
    (f ≫ g).inptHom =
      (Δ[c.outp.X] ▷ e.inpt) ≫ (α_ c.outp.X c.outp.X e.inpt).hom ≫
        (c.outp.X ◁ (f.outpHom.hom ▷ e.inpt ≫ g.inptHom)) ≫ f.inptHom := rfl

/-- Construct a chart (pure) monoidal lens morphism from a forward comonoid homomorphism
`f : c.outp ⟶ d.outp` and a backward morphism `g : d.inpt ⟶ c.inpt`. -/
def ofPair {c d : MonoidalLens C} (f : c.outp ⟶ d.outp) (g : d.inpt ⟶ c.inpt) : c ⟶ d where
  outpHom := f
  inptHom := (ε[c.outp.X] ▷ d.inpt) ≫ (λ_ d.inpt).hom ≫ g

theorem ofPair_def {c d : MonoidalLens C} (f : c.outp ⟶ d.outp) (g : d.inpt ⟶ c.inpt) :
    ofPair f g = ⟨f, (ε[c.outp.X] ▷ d.inpt) ≫ (λ_ d.inpt).hom ≫ g⟩ := rfl

@[simp] theorem ofPair_outpHom {c d : MonoidalLens C} (f : c.outp ⟶ d.outp) (g : d.inpt ⟶ c.inpt) :
    (ofPair f g).outpHom = f := rfl

@[simp] theorem ofPair_inptHom {c d : MonoidalLens C} (f : c.outp ⟶ d.outp) (g : d.inpt ⟶ c.inpt) :
    (ofPair f g).inptHom = (ε[c.outp.X] ▷ d.inpt) ≫ (λ_ d.inpt).hom ≫ g := rfl

@[simp] theorem ofPair_id (c : MonoidalLens C) : ofPair (𝟙 c.outp) (𝟙 c.inpt) = 𝟙 c := by
  apply hom_ext <;> simp

/-- Backward component of postcomposing a monoidal lens morphism with a pure chart `ofPair f g`. -/
theorem comp_ofPair_inptHom {c d e : MonoidalLens C} (h : c ⟶ d)
    (f : d.outp ⟶ e.outp) (g : e.inpt ⟶ d.inpt) :
    (h ≫ ofPair f g).inptHom = (c.outp.X ◁ g) ≫ h.inptHom := by
  simp only [comp_inptHom, ofPair_inptHom, ← comp_whiskerRight_assoc, IsComonHom.hom_counit,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, ComonObj.comul_counit]
  have htri : (ρ_ c.outp.X).inv ▷ e.inpt ≫ (α_ c.outp.X (𝟙_ C) e.inpt).hom ≫
      c.outp.X ◁ (λ_ e.inpt).hom = 𝟙 (c.outp.X ⊗ e.inpt) := by monoidal
  rw [reassoc_of% htri]

/-- Backward component of precomposing a monoidal lens morphism with a pure chart `ofPair f g`. -/
theorem ofPair_comp_inptHom {c d e : MonoidalLens C}
    (f : c.outp ⟶ d.outp) (g : d.inpt ⟶ c.inpt) (h : d ⟶ e) :
    (ofPair f g ≫ h).inptHom = (f.hom ▷ e.inpt) ≫ h.inptHom ≫ g := by
  simp only [comp_inptHom, ofPair_inptHom]
  rw [whisker_exchange_assoc, ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc,
    ComonObj.counit_comul]
  have h1 : (λ_ c.outp.X).inv ▷ e.inpt ≫ (α_ (𝟙_ C) c.outp.X e.inpt).hom =
      (λ_ (c.outp.X ⊗ e.inpt)).inv := by monoidal
  rw [reassoc_of% h1, ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc]
  simp

@[simp] theorem ofPair_comp {c d e : MonoidalLens C} (f₁ : c.outp ⟶ d.outp) (g₁ : d.inpt ⟶ c.inpt)
    (f₂ : d.outp ⟶ e.outp) (g₂ : e.inpt ⟶ d.inpt) :
    ofPair f₁ g₁ ≫ ofPair f₂ g₂ = ofPair (f₁ ≫ f₂) (g₂ ≫ g₁) := by
  apply hom_ext
  · rfl
  · rw [ofPair_comp_inptHom, ofPair_inptHom, Category.assoc, ← comp_whiskerRight_assoc,
      IsComonHom.hom_counit, Category.assoc]
    rfl

/-- Construct an isomorphism in `MonoidalLens C` from output comonoid and input isomorphisms. -/
def ofPairIso {c d : MonoidalLens C} (f : c.outp ≅ d.outp) (g : c.inpt ≅ d.inpt) : c ≅ d where
  hom := ofPair f.hom g.inv
  inv := ofPair f.inv g.hom
  hom_inv_id := by simp
  inv_hom_id := by simp

@[simp] theorem ofPairIso_hom {c d : MonoidalLens C} (f : c.outp ≅ d.outp) (g : c.inpt ≅ d.inpt) :
    (ofPairIso f g).hom = ofPair f.hom g.inv := rfl

@[simp] theorem ofPairIso_inv {c d : MonoidalLens C} (f : c.outp ≅ d.outp) (g : c.inpt ≅ d.inpt) :
    (ofPairIso f g).inv = ofPair f.inv g.hom := rfl

/-- Tensor product of morphisms in `MonoidalLens C`. -/
def tensorHom {c₁ d₁ c₂ d₂ : MonoidalLens C} (f : c₁ ⟶ d₁) (g : c₂ ⟶ d₂) :
    MonoidalLens.mk (c₁.inpt ⊗ c₂.inpt) (c₁.outp ⊗ c₂.outp) ⟶
      MonoidalLens.mk (d₁.inpt ⊗ d₂.inpt) (d₁.outp ⊗ d₂.outp) where
  outpHom := f.outpHom ⊗ₘ g.outpHom
  inptHom := tensorμ c₁.outp.X c₂.outp.X d₁.inpt d₂.inpt ≫ (f.inptHom ⊗ₘ g.inptHom)

theorem tensorHom_def {c₁ d₁ c₂ d₂ : MonoidalLens C} (f : c₁ ⟶ d₁) (g : c₂ ⟶ d₂) :
    MonoidalLens.tensorHom f g =
      ⟨f.outpHom ⊗ₘ g.outpHom,
        tensorμ c₁.outp.X c₂.outp.X d₁.inpt d₂.inpt ≫ (f.inptHom ⊗ₘ g.inptHom)⟩ := rfl

/-- Monoidal category data on `MonoidalLens C`. -/
instance instMonoidalCategoryStruct : MonoidalCategoryStruct (MonoidalLens C) where
  tensorObj c d := ⟨c.inpt ⊗ d.inpt, c.outp ⊗ d.outp⟩
  whiskerLeft c _ _ g := tensorHom (𝟙 c) g
  whiskerRight f d := tensorHom f (𝟙 d)
  tensorHom := tensorHom
  tensorUnit := ⟨𝟙_ C, 𝟙_ (Comon C)⟩
  associator c d e := ofPairIso (α_ c.outp d.outp e.outp) (α_ c.inpt d.inpt e.inpt)
  leftUnitor c := ofPairIso (λ_ c.outp) (λ_ c.inpt)
  rightUnitor c := ofPairIso (ρ_ c.outp) (ρ_ c.inpt)

@[simp] theorem tensorObj_inpt (c d : MonoidalLens C) : (c ⊗ d).inpt = c.inpt ⊗ d.inpt := rfl

@[simp] theorem tensorObj_outp (c d : MonoidalLens C) : (c ⊗ d).outp = c.outp ⊗ d.outp := rfl

@[simp] theorem tensorUnit_inpt : (𝟙_ (MonoidalLens C)).inpt = 𝟙_ C := rfl

@[simp] theorem tensorUnit_outp : (𝟙_ (MonoidalLens C)).outp = 𝟙_ (Comon C) := rfl

@[simp] theorem tensorHom_outpHom {c₁ d₁ c₂ d₂ : MonoidalLens C} (f : c₁ ⟶ d₁) (g : c₂ ⟶ d₂) :
    (f ⊗ₘ g).outpHom = f.outpHom ⊗ₘ g.outpHom := rfl

@[simp] theorem tensorHom_inptHom {c₁ d₁ c₂ d₂ : MonoidalLens C} (f : c₁ ⟶ d₁) (g : c₂ ⟶ d₂) :
    (f ⊗ₘ g).inptHom =
      tensorμ c₁.outp.X c₂.outp.X d₁.inpt d₂.inpt ≫ (f.inptHom ⊗ₘ g.inptHom) := rfl

@[simp] theorem whiskerLeft_outpHom (c : MonoidalLens C) {d₁ d₂ : MonoidalLens C} (g : d₁ ⟶ d₂) :
    (c ◁ g).outpHom = 𝟙 c.outp ⊗ₘ g.outpHom := rfl

@[simp] theorem whiskerLeft_inptHom (c : MonoidalLens C) {d₁ d₂ : MonoidalLens C} (g : d₁ ⟶ d₂) :
    (c ◁ g).inptHom =
      tensorμ c.outp.X d₁.outp.X c.inpt d₂.inpt ≫
        (((ε[c.outp.X] ▷ c.inpt) ≫ (λ_ c.inpt).hom) ⊗ₘ g.inptHom) := rfl

@[simp] theorem whiskerRight_outpHom {c₁ c₂ : MonoidalLens C} (f : c₁ ⟶ c₂) (d : MonoidalLens C) :
    (f ▷ d).outpHom = f.outpHom ⊗ₘ 𝟙 d.outp := rfl

@[simp] theorem whiskerRight_inptHom {c₁ c₂ : MonoidalLens C} (f : c₁ ⟶ c₂) (d : MonoidalLens C) :
    (f ▷ d).inptHom =
      tensorμ c₁.outp.X d.outp.X c₂.inpt d.inpt ≫
        (f.inptHom ⊗ₘ ((ε[d.outp.X] ▷ d.inpt) ≫ (λ_ d.inpt).hom)) := rfl

@[simp] theorem associator_hom_outpHom (c d e : MonoidalLens C) :
    (α_ c d e).hom.outpHom = (α_ c.outp d.outp e.outp).hom := rfl

@[simp] theorem associator_inv_outpHom (c d e : MonoidalLens C) :
    (α_ c d e).inv.outpHom = (α_ c.outp d.outp e.outp).inv := rfl

@[simp] theorem leftUnitor_hom_outpHom (c : MonoidalLens C) :
    (λ_ c).hom.outpHom = (λ_ c.outp).hom := rfl

@[simp] theorem leftUnitor_inv_outpHom (c : MonoidalLens C) :
    (λ_ c).inv.outpHom = (λ_ c.outp).inv := rfl

@[simp] theorem rightUnitor_hom_outpHom (c : MonoidalLens C) :
    (ρ_ c).hom.outpHom = (ρ_ c.outp).hom := rfl

@[simp] theorem rightUnitor_inv_outpHom (c : MonoidalLens C) :
    (ρ_ c).inv.outpHom = (ρ_ c.outp).inv := rfl

@[simp] theorem ofPair_tensorHom {c₁ d₁ c₂ d₂ : MonoidalLens C}
    (f₁ : c₁.outp ⟶ d₁.outp) (g₁ : d₁.inpt ⟶ c₁.inpt)
    (f₂ : c₂.outp ⟶ d₂.outp) (g₂ : d₂.inpt ⟶ c₂.inpt) :
    ofPair f₁ g₁ ⊗ₘ ofPair f₂ g₂ =
      ofPair (c := c₁ ⊗ c₂) (d := d₁ ⊗ d₂) (f₁ ⊗ₘ f₂) (g₁ ⊗ₘ g₂) := by
  apply hom_ext
  · rfl
  · change tensorμ c₁.outp.X c₂.outp.X d₁.inpt d₂.inpt ≫
        (((ε[c₁.outp.X] ▷ d₁.inpt) ≫ (λ_ d₁.inpt).hom ≫ g₁) ⊗ₘ
          ((ε[c₂.outp.X] ▷ d₂.inpt) ≫ (λ_ d₂.inpt).hom ≫ g₂)) =
      (ε[c₁.outp.X ⊗ c₂.outp.X] ▷ (d₁.inpt ⊗ d₂.inpt)) ≫
        (λ_ (d₁.inpt ⊗ d₂.inpt)).hom ≫ (g₁ ⊗ₘ g₂)
    rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom,
      ← tensorμ_natural_left_assoc, tensorμ_leftUnitor_hom_assoc, ← comp_whiskerRight_assoc]
    rfl

private theorem associator_hom_eq (c d e : MonoidalLens C) :
    (α_ c d e).hom =
      ofPair (c := (c ⊗ d) ⊗ e) (d := c ⊗ d ⊗ e)
        (α_ c.outp d.outp e.outp).hom (α_ c.inpt d.inpt e.inpt).inv := rfl

private theorem associator_inv_eq (c d e : MonoidalLens C) :
    (α_ c d e).inv =
      ofPair (c := c ⊗ d ⊗ e) (d := (c ⊗ d) ⊗ e)
        (α_ c.outp d.outp e.outp).inv (α_ c.inpt d.inpt e.inpt).hom := rfl

private theorem leftUnitor_hom_eq (c : MonoidalLens C) :
    (λ_ c).hom =
      ofPair (c := 𝟙_ (MonoidalLens C) ⊗ c) (d := c) (λ_ c.outp).hom (λ_ c.inpt).inv := rfl

private theorem rightUnitor_hom_eq (c : MonoidalLens C) :
    (ρ_ c).hom =
      ofPair (c := c ⊗ 𝟙_ (MonoidalLens C)) (d := c) (ρ_ c.outp).hom (ρ_ c.inpt).inv := rfl

private lemma id_tensorHom_id_aux (c d : MonoidalLens C) : 𝟙 c ⊗ₘ 𝟙 d = 𝟙 (c ⊗ d) := by
  rw [← ofPair_id c, ← ofPair_id d, ofPair_tensorHom]
  apply hom_ext <;> simp

private lemma tensorHom_comp_tensorHom_aux {c₁ d₁ e₁ c₂ d₂ e₂ : MonoidalLens C}
    (f₁ : c₁ ⟶ d₁) (f₂ : c₂ ⟶ d₂) (g₁ : d₁ ⟶ e₁) (g₂ : d₂ ⟶ e₂) :
    (f₁ ⊗ₘ f₂) ≫ (g₁ ⊗ₘ g₂) = (f₁ ≫ g₁) ⊗ₘ (f₂ ≫ g₂) := by
  apply hom_ext
  · exact MonoidalCategory.tensorHom_comp_tensorHom f₁.outpHom f₂.outpHom g₁.outpHom g₂.outpHom
  · change (Δ[c₁.outp.X ⊗ c₂.outp.X] ▷ (e₁.inpt ⊗ e₂.inpt)) ≫
        (α_ (c₁.outp.X ⊗ c₂.outp.X) (c₁.outp.X ⊗ c₂.outp.X) (e₁.inpt ⊗ e₂.inpt)).hom ≫
        ((c₁.outp.X ⊗ c₂.outp.X) ◁
          (((f₁.outpHom.hom ⊗ₘ f₂.outpHom.hom) ▷ (e₁.inpt ⊗ e₂.inpt)) ≫
            tensorμ d₁.outp.X d₂.outp.X e₁.inpt e₂.inpt ≫ (g₁.inptHom ⊗ₘ g₂.inptHom))) ≫
        tensorμ c₁.outp.X c₂.outp.X d₁.inpt d₂.inpt ≫ (f₁.inptHom ⊗ₘ f₂.inptHom) =
      tensorμ c₁.outp.X c₂.outp.X e₁.inpt e₂.inpt ≫
        (((Δ[c₁.outp.X] ▷ e₁.inpt) ≫ (α_ c₁.outp.X c₁.outp.X e₁.inpt).hom ≫
            (c₁.outp.X ◁ (f₁.outpHom.hom ▷ e₁.inpt ≫ g₁.inptHom)) ≫ f₁.inptHom) ⊗ₘ
          ((Δ[c₂.outp.X] ▷ e₂.inpt) ≫ (α_ c₂.outp.X c₂.outp.X e₂.inpt).hom ≫
            (c₂.outp.X ◁ (f₂.outpHom.hom ▷ e₂.inpt ≫ g₂.inptHom)) ≫ f₂.inptHom))
    rw [Comon.tensorObj_comul, comp_whiskerRight_assoc, tensorμ_natural_left_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [tensorμ_natural_right_assoc, tensorμ_natural_right_assoc,
      tensorμ_comp_assoc_swap_assoc, tensorμ_natural_left_assoc]
    simp only [← tensorHom_comp_tensorHom]

/-- Monoidal category structure on `MonoidalLens C`. -/
instance instMonoidalCategory : MonoidalCategory (MonoidalLens C) where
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
      simp only [tensorHom_inptHom, tensorObj_outp, tensorObj_inpt, Comon.tensorObj_X,
        comon_associator_hom_hom, Category.assoc]
      rw [comp_tensorHom_eq, tensorHom_comp_eq, associator_inv_tensorμ_assoc]
      simp only [Category.assoc, associator_inv_naturality]
  leftUnitor_naturality {c d} f := by
    apply hom_ext
    · simp only [comp_outpHom, whiskerLeft_outpHom, id_tensorHom, leftUnitor_hom_outpHom]
      exact MonoidalCategory.leftUnitor_naturality f.outpHom
    · rw [leftUnitor_hom_eq, leftUnitor_hom_eq, comp_ofPair_inptHom, ofPair_comp_inptHom]
      have h1 :
          ((𝟙_ C ⊗ c.outp.X) ◁ (λ_ d.inpt).inv) ≫ tensorμ (𝟙_ C) c.outp.X (𝟙_ C) d.inpt ≫
              (((𝟙 (𝟙_ C) ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ f.inptHom) =
            ((λ_ c.outp.X).hom ▷ d.inpt) ≫ f.inptHom ≫ (λ_ c.inpt).inv := by
        rw [id_whiskerRight, Category.id_comp, MonoidalCategory.tensorHom_def,
          leftUnitor_inv_tensorμ_assoc, ← leftUnitor_inv_naturality]
      exact h1.trans (congrArg (fun u => (u ▷ d.inpt) ≫ f.inptHom ≫ (λ_ c.inpt).inv)
        (comon_leftUnitor_hom_hom c.outp).symm)
  rightUnitor_naturality {c d} f := by
    apply hom_ext
    · simp only [comp_outpHom, whiskerRight_outpHom, tensorHom_id, rightUnitor_hom_outpHom]
      exact MonoidalCategory.rightUnitor_naturality f.outpHom
    · rw [rightUnitor_hom_eq, rightUnitor_hom_eq, comp_ofPair_inptHom, ofPair_comp_inptHom]
      have h1 :
          ((c.outp.X ⊗ 𝟙_ C) ◁ (ρ_ d.inpt).inv) ≫ tensorμ c.outp.X (𝟙_ C) d.inpt (𝟙_ C) ≫
              (f.inptHom ⊗ₘ ((𝟙 (𝟙_ C) ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom)) =
            ((ρ_ c.outp.X).hom ▷ d.inpt) ≫ f.inptHom ≫ (ρ_ c.inpt).inv := by
        rw [id_whiskerRight, Category.id_comp, tensorHom_def',
          rightUnitor_inv_tensorμ_assoc, ← rightUnitor_inv_naturality]
      exact h1.trans (congrArg (fun u => (u ▷ d.inpt) ≫ f.inptHom ≫ (ρ_ c.inpt).inv)
        (comon_rightUnitor_hom_hom c.outp).symm)
  pentagon c d e b := by
    change ((α_ c d e).hom ⊗ₘ 𝟙 b) ≫ (α_ c (d ⊗ e) b).hom ≫ (𝟙 c ⊗ₘ (α_ d e b).hom) =
      (α_ (c ⊗ d) e b).hom ≫ (α_ c d (e ⊗ b)).hom
    rw [associator_hom_eq, associator_hom_eq, associator_hom_eq, associator_hom_eq,
      associator_hom_eq, ← ofPair_id b, ← ofPair_id c]
    simp only [ofPair_tensorHom, ofPair_comp]
    congr 1
    · simpa [← id_tensorHom, ← tensorHom_id] using pentagon c.outp d.outp e.outp b.outp
    · simpa [← id_tensorHom, ← tensorHom_id] using
        pentagon_inv (W := c.inpt) (X := d.inpt) (Y := e.inpt) (Z := b.inpt)
  triangle c d := by
    change (α_ c (𝟙_ (MonoidalLens C)) d).hom ≫ (𝟙 c ⊗ₘ (λ_ d).hom) = (ρ_ c).hom ⊗ₘ 𝟙 d
    rw [associator_hom_eq, leftUnitor_hom_eq, rightUnitor_hom_eq, ← ofPair_id c, ← ofPair_id d]
    simp only [ofPair_tensorHom, ofPair_comp]
    congr 1
    · simpa [← id_tensorHom, ← tensorHom_id] using triangle c.outp d.outp
    · monoidal

private lemma braiding_naturality_aux {c₁ d₁ c₂ d₂ : MonoidalLens C}
    (f : c₁ ⟶ d₁) (g : c₂ ⟶ d₂) :
    (f ⊗ₘ g) ≫ ofPair (c := d₁ ⊗ d₂) (d := d₂ ⊗ d₁)
        (comonBraiding d₁.outp d₂.outp).hom (β_ d₁.inpt d₂.inpt).inv =
      ofPair (c := c₁ ⊗ c₂) (d := c₂ ⊗ c₁)
        (comonBraiding c₁.outp c₂.outp).hom (β_ c₁.inpt c₂.inpt).inv ≫ (g ⊗ₘ f) := by
  apply hom_ext
  · apply Comon.ext
    simp only [comp_outpHom, tensorHom_outpHom, ofPair_outpHom, Comon.comp_hom',
      Comon.monoidal_tensorHom_hom, comonBraiding_hom_hom]
    exact braiding_naturality f.outpHom.hom g.outpHom.hom
  · rw [comp_ofPair_inptHom, ofPair_comp_inptHom]
    simp only [tensorHom_inptHom, tensorObj_outp, tensorObj_inpt, Comon.tensorObj_X,
      comonBraiding_hom_hom]
    rw [whiskerLeft_braiding_inv_comp_tensorμ_assoc, Category.assoc,
      ← braiding_naturality, SymmetricCategory.braiding_swap_eq_inv_braiding c₁.inpt c₂.inpt]

/-- Braided monoidal category structure on `MonoidalLens C`. -/
instance instBraidedCategory : BraidedCategory (MonoidalLens C) where
  braiding c d := ofPairIso (comonBraiding c.outp d.outp) (β_ c.inpt d.inpt)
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
      simp only [Comon.comp_hom', comonBraiding_hom_hom, comon_associator_hom_hom,
        id_tensorHom, tensorHom_id]
      exact hexagon_forward c.outp.X d.outp.X e.outp.X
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
      simp only [Comon.comp_hom', comonBraiding_hom_hom, comon_associator_inv_hom,
        id_tensorHom, tensorHom_id]
      exact hexagon_reverse c.outp.X d.outp.X e.outp.X
    · simp [id_tensorHom, tensorHom_id]

/-- Symmetric monoidal category structure on `MonoidalLens C`. -/
instance instSymmetricCategory : SymmetricCategory (MonoidalLens C) where
  symmetry c d := by
    change ofPair (c := c ⊗ d) (d := d ⊗ c)
        (comonBraiding c.outp d.outp).hom (β_ c.inpt d.inpt).inv ≫
      ofPair (c := d ⊗ c) (d := c ⊗ d)
        (comonBraiding d.outp c.outp).hom (β_ d.inpt c.inpt).inv = 𝟙 (c ⊗ d)
    rw [ofPair_comp, ← ofPair_id (c ⊗ d)]
    congr 1
    · apply Comon.ext
      simp only [Comon.comp_hom', Comon.id_hom', comonBraiding_hom_hom]
      exact SymmetricCategory.symmetry c.outp.X d.outp.X
    · simp [← SymmetricCategory.braiding_swap_eq_inv_braiding, SymmetricCategory.symmetry]

@[simp] theorem braiding_hom_outpHom_hom (c d : MonoidalLens C) :
    ((β_ c d).hom.outpHom).hom = (β_ c.outp.X d.outp.X).hom := rfl

@[simp] theorem braiding_hom_inptHom (c d : MonoidalLens C) :
    (β_ c d).hom.inptHom =
      (ε[(c ⊗ d).outp.X] ▷ (d.inpt ⊗ c.inpt)) ≫
        (λ_ (d.inpt ⊗ c.inpt)).hom ≫ (β_ c.inpt d.inpt).inv := rfl

@[simp] theorem braiding_inv_outpHom_hom (c d : MonoidalLens C) :
    ((β_ c d).inv.outpHom).hom = (β_ c.outp.X d.outp.X).inv := rfl

@[simp] theorem braiding_inv_inptHom (c d : MonoidalLens C) :
    (β_ c d).inv.inptHom =
      (ε[(d ⊗ c).outp.X] ▷ (c.inpt ⊗ d.inpt)) ≫
        (λ_ (c.inpt ⊗ d.inpt)).hom ≫ (β_ c.inpt d.inpt).hom := rfl

end MonoidalLens

/-! ### 2. Strong Monads and Monoidal Monads -/

/-- A strong monad on a monoidal category `C`: a monad equipped with a natural left tensorial
strength `strength X Y : X ⊗ T Y ⟶ T (X ⊗ Y)` satisfying Kock's coherence axioms. -/
structure StrongMonad (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  /-- The underlying monad on `C`. -/
  monad : Monad C
  /-- The left tensorial strength. -/
  strength (X Y : C) : X ⊗ monad.obj Y ⟶ monad.obj (X ⊗ Y)
  /-- Naturality of the strength in the left argument. -/
  strength_natural_left {X X' : C} (f : X ⟶ X') (Y : C) :
    (f ▷ monad.obj Y) ≫ strength X' Y = strength X Y ≫ monad.map (f ▷ Y) := by cat_disch
  /-- Naturality of the strength in the right argument. -/
  strength_natural_right (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    (X ◁ monad.map g) ≫ strength X Y' = strength X Y ≫ monad.map (X ◁ g) := by cat_disch
  /-- Unit coherence for the strength. -/
  strength_leftUnitor (Y : C) :
    strength (𝟙_ C) Y ≫ monad.map (λ_ Y).hom = (λ_ (monad.obj Y)).hom := by cat_disch
  /-- Associativity coherence for the strength. -/
  strength_associator (X Y Z : C) :
    strength (X ⊗ Y) Z ≫ monad.map (α_ X Y Z).hom =
      (α_ X Y (monad.obj Z)).hom ≫ (X ◁ strength Y Z) ≫ strength X (Y ⊗ Z) := by cat_disch
  /-- Compatibility of the strength with the monad unit `η`. -/
  strength_η (X Y : C) :
    (X ◁ monad.η.app Y) ≫ strength X Y = monad.η.app (X ⊗ Y) := by cat_disch
  /-- Compatibility of the strength with the monad multiplication `μ`. -/
  strength_μ (X Y : C) :
    strength X (monad.obj Y) ≫ monad.map (strength X Y) ≫ monad.μ.app (X ⊗ Y) =
      (X ◁ monad.μ.app Y) ≫ strength X Y := by cat_disch

attribute [reassoc (attr := simp)] StrongMonad.strength_natural_left
  StrongMonad.strength_natural_right StrongMonad.strength_leftUnitor
  StrongMonad.strength_associator StrongMonad.strength_η StrongMonad.strength_μ

/-- A lax monoidal monad on a monoidal category `C`: a monad whose endofunctor is lax monoidal
and whose unit and multiplication are monoidal natural transformations. -/
structure MonoidalMonad (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  /-- The underlying monad on `C`. -/
  monad : Monad C
  /-- Lax monoidal structure on the underlying endofunctor. -/
  [laxMonoidal : (monad : C ⥤ C).LaxMonoidal]
  /-- Unit monoidality of `monad.η`. -/
  η_unit : monad.η.app (𝟙_ C) = Functor.LaxMonoidal.ε (monad : C ⥤ C) := by cat_disch
  /-- Tensor monoidality of `monad.η`. -/
  η_tensor (X Y : C) :
    monad.η.app (X ⊗ Y) =
      (monad.η.app X ⊗ₘ monad.η.app Y) ≫ Functor.LaxMonoidal.μ (monad : C ⥤ C) X Y := by
    cat_disch
  /-- Unit monoidality of `monad.μ`. -/
  μ_unit :
    Functor.LaxMonoidal.ε (monad : C ⥤ C) ≫
        monad.map (Functor.LaxMonoidal.ε (monad : C ⥤ C)) ≫ monad.μ.app (𝟙_ C) =
      Functor.LaxMonoidal.ε (monad : C ⥤ C) := by cat_disch
  /-- Tensor monoidality of `monad.μ`. -/
  μ_tensor (X Y : C) :
    Functor.LaxMonoidal.μ (monad : C ⥤ C) (monad.obj X) (monad.obj Y) ≫
        monad.map (Functor.LaxMonoidal.μ (monad : C ⥤ C) X Y) ≫ monad.μ.app (X ⊗ Y) =
      (monad.μ.app X ⊗ₘ monad.μ.app Y) ≫ Functor.LaxMonoidal.μ (monad : C ⥤ C) X Y := by
    cat_disch

attribute [instance] MonoidalMonad.laxMonoidal
attribute [simp, reassoc] MonoidalMonad.η_unit MonoidalMonad.η_tensor
attribute [reassoc (attr := simp)] MonoidalMonad.μ_unit MonoidalMonad.μ_tensor

namespace MonoidalMonad

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The unit `T.monad.η` of a monoidal monad is a monoidal natural transformation. -/
theorem isMonoidal_η (T : MonoidalMonad C) : NatTrans.IsMonoidal T.monad.η where
  unit := by simp
  tensor X Y := by simp

/-- The multiplication `T.monad.μ` of a monoidal monad is a monoidal natural transformation. -/
theorem isMonoidal_μ (T : MonoidalMonad C) : NatTrans.IsMonoidal T.monad.μ where
  unit := by
    change (Functor.LaxMonoidal.ε (T.monad : C ⥤ C) ≫
        T.monad.map (Functor.LaxMonoidal.ε (T.monad : C ⥤ C))) ≫
      T.monad.μ.app (𝟙_ C) = Functor.LaxMonoidal.ε (T.monad : C ⥤ C)
    rw [Category.assoc, T.μ_unit]
  tensor X Y := by
    change (Functor.LaxMonoidal.μ (T.monad : C ⥤ C) (T.monad.obj X) (T.monad.obj Y) ≫
        T.monad.map (Functor.LaxMonoidal.μ (T.monad : C ⥤ C) X Y)) ≫
      T.monad.μ.app (X ⊗ Y) =
      (T.monad.μ.app X ⊗ₘ T.monad.μ.app Y) ≫ Functor.LaxMonoidal.μ (T.monad : C ⥤ C) X Y
    rw [Category.assoc, T.μ_tensor]

/-- Every monoidal monad induces a strong monad via
`strength X Y = (T.monad.η.app X ▷ T.monad.obj Y) ≫ LaxMonoidal.μ T X Y`. -/
def toStrongMonad (T : MonoidalMonad C) : StrongMonad C where
  monad := T.monad
  strength X Y :=
    (T.monad.η.app X ▷ T.monad.obj Y) ≫ Functor.LaxMonoidal.μ (T.monad : C ⥤ C) X Y
  strength_natural_left f Y := by
    rw [← comp_whiskerRight_assoc, T.monad.unit_naturality, comp_whiskerRight_assoc,
      Functor.LaxMonoidal.μ_natural_left, Category.assoc]
  strength_natural_right X {_ _} g := by
    rw [whisker_exchange_assoc, Functor.LaxMonoidal.μ_natural_right, Category.assoc]
  strength_leftUnitor Y := by
    rw [Category.assoc, T.η_unit, ← Functor.LaxMonoidal.left_unitality]
  strength_associator X Y Z := by
    rw [T.η_tensor, comp_whiskerRight_assoc, Category.assoc, Category.assoc,
      Functor.LaxMonoidal.associativity (T.monad : C ⥤ C) X Y Z]
    simp only [tensorHom_def, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    rw [associator_naturality_middle_assoc, associator_naturality_left_assoc]
    dsimp only [Functor.id_obj]
    rw [whisker_exchange_assoc, whisker_exchange_assoc]
  strength_η X Y := by rw [← tensorHom_def'_assoc, ← T.η_tensor]
  strength_μ X Y := by
    simp only [Functor.map_comp, Category.assoc]
    rw [← Functor.LaxMonoidal.μ_natural_left_assoc, ← comp_whiskerRight_assoc,
      T.μ_tensor, tensorHom_def]
    dsimp only [Functor.comp_obj]
    rw [Category.assoc, ← comp_whiskerRight_assoc, Category.assoc, T.monad.right_unit,
      Category.comp_id, whisker_exchange_assoc]

@[simp] theorem toStrongMonad_monad (T : MonoidalMonad C) : T.toStrongMonad.monad = T.monad := rfl

@[simp] theorem toStrongMonad_strength (T : MonoidalMonad C) (X Y : C) :
    T.toStrongMonad.strength X Y =
      (T.monad.η.app X ▷ T.monad.obj Y) ≫ Functor.LaxMonoidal.μ (T.monad : C ⥤ C) X Y := rfl

end Monoidal

/-- The identity monoidal monad on a monoidal category `C`. -/
def id (C : Type u) [Category.{v} C] [MonoidalCategory C] : MonoidalMonad C where
  monad := Monad.id C
  laxMonoidal := Functor.LaxMonoidal.id
  η_unit := rfl
  η_tensor X Y := by change 𝟙 (X ⊗ Y) = (𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 (X ⊗ Y); simp
  μ_unit := by change 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C); simp
  μ_tensor X Y := by change 𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y) = (𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 (X ⊗ Y); simp

@[simp] theorem id_monad (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    (MonoidalMonad.id C).monad = Monad.id C := rfl

theorem id_ε (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    Functor.LaxMonoidal.ε ((MonoidalMonad.id C).monad : C ⥤ C) = 𝟙 (𝟙_ C) := rfl

theorem id_μ (C : Type u) [Category.{v} C] [MonoidalCategory C] (X Y : C) :
    Functor.LaxMonoidal.μ ((MonoidalMonad.id C).monad : C ⥤ C) X Y = 𝟙 (X ⊗ Y) := rfl

theorem id_laxMonoidal (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    (MonoidalMonad.id C).laxMonoidal = Functor.LaxMonoidal.id := rfl

/-- A monoidal monad on a braided (or symmetric) monoidal category is braided (commutative)
when its lax monoidal structure commutes with the braiding. -/
class IsBraided {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    (T : MonoidalMonad C) : Prop where
  /-- Compatibility of `LaxMonoidal.μ` with the braiding. -/
  braided (X Y : C) :
    Functor.LaxMonoidal.μ (T.monad : C ⥤ C) X Y ≫ T.monad.map (β_ X Y).hom =
      (β_ (T.monad.obj X) (T.monad.obj Y)).hom ≫ Functor.LaxMonoidal.μ (T.monad : C ⥤ C) Y X

attribute [reassoc (attr := simp)] IsBraided.braided

/-- Package a braided monoidal monad's endofunctor as a `Functor.LaxBraided` extending
`T.laxMonoidal`. -/
@[instance_reducible]
def IsBraided.toLaxBraided {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (T : MonoidalMonad C) [T.IsBraided] :
    (T.monad : C ⥤ C).LaxBraided where
  toLaxMonoidal := T.laxMonoidal
  braided := IsBraided.braided

/-- The identity monoidal monad `MonoidalMonad.id C` is braided. -/
instance instIsBraidedId (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] : (MonoidalMonad.id C).IsBraided where
  braided X Y := by change 𝟙 (X ⊗ Y) ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 (Y ⊗ X); simp

end MonoidalMonad

/-- The identity strong monad on a monoidal category `C`. -/
def StrongMonad.id (C : Type u) [Category.{v} C] [MonoidalCategory C] : StrongMonad C :=
  (MonoidalMonad.id C).toStrongMonad

theorem StrongMonad.id_def (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    StrongMonad.id C = (MonoidalMonad.id C).toStrongMonad := rfl

@[simp] theorem StrongMonad.id_monad (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    (StrongMonad.id C).monad = Monad.id C := rfl

@[simp] theorem StrongMonad.id_strength (C : Type u) [Category.{v} C] [MonoidalCategory C]
    (X Y : C) : (StrongMonad.id C).strength X Y = 𝟙 (X ⊗ Y) := by
  change (𝟙 X ▷ Y) ≫ 𝟙 (X ⊗ Y) = 𝟙 (X ⊗ Y); simp

/-! ### 3. Writer Monoidal Monad from a Commutative Monoid Object -/

section WriterMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The writer monad `X ↦ R ⊗ X` associated to an internal monoid object `R` in a monoidal
category `C`. -/
def writerMonad (R : C) [MonObj R] : Monad C where
  toFunctor :=
    { obj := fun X => R ⊗ X
      map := fun f => R ◁ f
      map_id := fun X => whiskerLeft_id R X
      map_comp := fun f g => MonoidalCategory.whiskerLeft_comp R f g }
  «η» :=
    { app := fun X => (λ_ X).inv ≫ (η[R] ▷ X)
      naturality := fun {_ _} f => by
        dsimp only [Functor.id_obj, Functor.id_map]
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange, Category.assoc] }
  «μ» :=
    { app := fun X => (α_ R R X).inv ≫ (μ[R] ▷ X)
      naturality := fun {_ _} f => by
        dsimp only [Functor.comp_obj, Functor.comp_map]
        rw [associator_inv_naturality_right_assoc, whisker_exchange, Category.assoc] }
  assoc X := by
    dsimp only
    rw [MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc,
      associator_inv_naturality_left_assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight, ← comp_whiskerRight, MonObj.mul_assoc,
      comp_whiskerRight, comp_whiskerRight]
    have hpent :
        (R ◁ (α_ R R X).inv) ≫ (α_ R (R ⊗ R) X).inv =
          (α_ R R (R ⊗ X)).inv ≫ (α_ (R ⊗ R) R X).inv ≫ ((α_ R R R).hom ▷ X) := by
      monoidal
    rw [reassoc_of% hpent, comp_whiskerRight]
  left_unit X := by
    dsimp only
    rw [Category.assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight,
      MonObj.one_mul]
    have h : (λ_ (R ⊗ X)).inv ≫ (α_ (𝟙_ C) R X).inv ≫ ((λ_ R).hom ▷ X) = 𝟙 (R ⊗ X) := by
      monoidal
    exact h
  right_unit X := by
    dsimp only
    rw [MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight, MonObj.mul_one]
    have h : (R ◁ (λ_ X).inv) ≫ (α_ R (𝟙_ C) X).inv ≫ ((ρ_ R).hom ▷ X) = 𝟙 (R ⊗ X) := by
      monoidal
    exact h

@[simp] theorem writerMonad_obj (R : C) [MonObj R] (X : C) :
    (writerMonad R).obj X = R ⊗ X := rfl

@[simp] theorem writerMonad_map (R : C) [MonObj R] {X Y : C} (f : X ⟶ Y) :
    (writerMonad R).map f = R ◁ f := rfl

@[simp] theorem writerMonad_η_app (R : C) [MonObj R] (X : C) :
    (writerMonad R).η.app X = (λ_ X).inv ≫ (η[R] ▷ X) := rfl

@[simp] theorem writerMonad_μ_app (R : C) [MonObj R] (X : C) :
    (writerMonad R).μ.app X = (α_ R R X).inv ≫ (μ[R] ▷ X) := rfl

variable [SymmetricCategory C]

/-- The lax monoidal structure on `(writerMonad R : C ⥤ C)` for a monoid object `R` in a
symmetric monoidal category `C`. -/
@[instance_reducible]
def writerMonadLaxMonoidal (R : C) [MonObj R] :
    ((writerMonad R : Monad C) : C ⥤ C).LaxMonoidal where
  «ε» := (λ_ (𝟙_ C)).inv ≫ (η[R] ▷ 𝟙_ C)
  «μ» X Y := tensorμ R X R Y ≫ (μ[R] ▷ (X ⊗ Y))
  μ_natural_left f Y := by
    dsimp only [writerMonad_obj, writerMonad_map]
    have h : ((R ◁ f) ▷ (R ⊗ Y)) ≫ tensorμ R _ R Y =
        tensorμ R _ R Y ≫ ((R ⊗ R) ◁ (f ▷ Y)) := by
      simpa [tensorHom_id, id_tensorHom] using tensorμ_natural (𝟙 R) f (𝟙 R) (𝟙 Y)
    rw [reassoc_of% h, whisker_exchange, Category.assoc]
  μ_natural_right X g := by
    dsimp only [writerMonad_obj, writerMonad_map]
    have h : ((R ⊗ X) ◁ (R ◁ g)) ≫ tensorμ R X R _ =
        tensorμ R X R _ ≫ ((R ⊗ R) ◁ (X ◁ g)) := by
      simpa [tensorHom_id, id_tensorHom] using tensorμ_natural (𝟙 R) (𝟙 X) (𝟙 R) g
    rw [reassoc_of% h, whisker_exchange, Category.assoc]
  associativity X Y Z := by
    dsimp only [writerMonad_obj, writerMonad_map]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have hL : ((μ[R] ▷ (X ⊗ Y)) ▷ (R ⊗ Z)) ≫ tensorμ R (X ⊗ Y) R Z =
        tensorμ (R ⊗ R) (X ⊗ Y) R Z ≫ ((μ[R] ▷ R) ▷ ((X ⊗ Y) ⊗ Z)) := by
      simpa [tensorHom_id] using tensorμ_natural_left μ[R] (𝟙 (X ⊗ Y)) R Z
    have hR : ((R ⊗ X) ◁ (μ[R] ▷ (Y ⊗ Z))) ≫ tensorμ R X R (Y ⊗ Z) =
        tensorμ R X (R ⊗ R) (Y ⊗ Z) ≫ ((R ◁ μ[R]) ▷ (X ⊗ Y ⊗ Z)) := by
      simpa [tensorHom_id, id_tensorHom] using tensorμ_natural_right R X μ[R] (𝟙 (Y ⊗ Z))
    rw [reassoc_of% hL, reassoc_of% hR, ← comp_whiskerRight_assoc, MonObj.mul_assoc,
      comp_whiskerRight_assoc]
    have hswap :
        ((α_ R R R).hom ▷ ((X ⊗ Y) ⊗ Z)) ≫ (((R ◁ μ[R]) ≫ μ[R]) ▷ ((X ⊗ Y) ⊗ Z)) ≫
            (R ◁ (α_ X Y Z).hom) =
          ((α_ R R R).hom ⊗ₘ (α_ X Y Z).hom) ≫
            (((R ◁ μ[R]) ≫ μ[R]) ▷ (X ⊗ Y ⊗ Z)) := by
      rw [← whisker_exchange, ← tensorHom_def_assoc]
    rw [hswap]
    have hassoc :
        (tensorμ R X R Y ▷ (R ⊗ Z)) ≫ tensorμ (R ⊗ R) (X ⊗ Y) R Z ≫
            ((α_ R R R).hom ⊗ₘ (α_ X Y Z).hom) =
          (α_ (R ⊗ X) (R ⊗ Y) (R ⊗ Z)).hom ≫ ((R ⊗ X) ◁ tensorμ R Y R Z) ≫
            tensorμ R X (R ⊗ R) (Y ⊗ Z) := by
      calc
        (tensorμ R X R Y ▷ (R ⊗ Z)) ≫ tensorμ (R ⊗ R) (X ⊗ Y) R Z ≫
              ((α_ R R R).hom ⊗ₘ (α_ X Y Z).hom)
            = (tensorμ R X R Y ▷ (R ⊗ Z)) ≫ tensorμ (R ⊗ R) (X ⊗ Y) R Z ≫
                (((α_ R R R).hom ⊗ₘ (α_ X Y Z).hom) ≫
                  tensorμ R (R ⊗ R) X (Y ⊗ Z) ≫ ((R ⊗ X) ◁ tensorμ R R Y Z)) ≫
                ((R ⊗ X) ◁ tensorμ R Y R Z) ≫ tensorμ R X (R ⊗ R) (Y ⊗ Z) := by
              simp only [Category.assoc]
              rw [← MonoidalCategory.whiskerLeft_comp_assoc, tensorμ_comp_tensorμ,
                whiskerLeft_id, Category.id_comp, tensorμ_comp_tensorμ, Category.comp_id]
        _ = (α_ (R ⊗ X) (R ⊗ Y) (R ⊗ Z)).hom ≫ ((R ⊗ X) ◁ tensorμ R Y R Z) ≫
              tensorμ R X (R ⊗ R) (Y ⊗ Z) := by
              rw [← associator_monoidal]
              simp only [Category.assoc]
              rw [← Category.assoc (tensorμ (R ⊗ R) (X ⊗ Y) R Z), tensorμ_comp_tensorμ,
                Category.id_comp, ← comp_whiskerRight_assoc, tensorμ_comp_tensorμ,
                id_whiskerRight, Category.id_comp]
    rw [reassoc_of% hassoc, comp_whiskerRight]
  left_unitality X := by
    dsimp only [writerMonad_obj, writerMonad_map]
    simp only [comp_whiskerRight, Category.assoc]
    have hL : ((η[R] ▷ 𝟙_ C) ▷ (R ⊗ X)) ≫ tensorμ R (𝟙_ C) R X =
        tensorμ (𝟙_ C) (𝟙_ C) R X ≫ ((η[R] ▷ R) ▷ (𝟙_ C ⊗ X)) := by
      simpa [tensorHom_id] using tensorμ_natural_left η[R] (𝟙 (𝟙_ C)) R X
    rw [reassoc_of% hL, ← comp_whiskerRight_assoc, MonObj.one_mul, ← tensorHom_def,
      ← tensor_left_unitality]
  right_unitality X := by
    dsimp only [writerMonad_obj, writerMonad_map]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have hR : ((R ⊗ X) ◁ (η[R] ▷ 𝟙_ C)) ≫ tensorμ R X R (𝟙_ C) =
        tensorμ R X (𝟙_ C) (𝟙_ C) ≫ ((R ◁ η[R]) ▷ (X ⊗ 𝟙_ C)) := by
      simpa [tensorHom_id, id_tensorHom] using tensorμ_natural_right R X η[R] (𝟙 (𝟙_ C))
    rw [reassoc_of% hR, ← comp_whiskerRight_assoc, MonObj.mul_one, ← tensorHom_def,
      ← tensor_right_unitality]

theorem writerMonadLaxMonoidal_ε (R : C) [MonObj R] :
    (writerMonadLaxMonoidal R).ε = (λ_ (𝟙_ C)).inv ≫ (η[R] ▷ 𝟙_ C) := rfl

theorem writerMonadLaxMonoidal_μ (R : C) [MonObj R] (X Y : C) :
    (writerMonadLaxMonoidal R).μ X Y = tensorμ R X R Y ≫ (μ[R] ▷ (X ⊗ Y)) := rfl

private lemma comm_mon_interchange (R : C) [MonObj R] [IsCommMonObj R] :
    tensorμ R R R R ≫ (μ[R] ⊗ₘ μ[R]) ≫ μ[R] = (μ[R] ⊗ₘ μ[R]) ≫ μ[R] := by
  have h : (μ[R] ⊗ₘ μ[R]) ≫ μ[R] =
      (α_ R R (R ⊗ R)).hom ≫ (R ◁ (α_ R R R).inv) ≫ (R ◁ (μ[R] ▷ R)) ≫
        (R ◁ μ[R]) ≫ μ[R] := by
    symm
    calc
      (α_ R R (R ⊗ R)).hom ≫ (R ◁ (α_ R R R).inv) ≫ (R ◁ (μ[R] ▷ R)) ≫
            (R ◁ μ[R]) ≫ μ[R]
          = (α_ R R (R ⊗ R)).hom ≫ (R ◁ (α_ R R R).inv) ≫
              (R ◁ ((μ[R] ▷ R) ≫ μ[R])) ≫ μ[R] := by
            rw [MonoidalCategory.whiskerLeft_comp_assoc]
      _ = (α_ R R (R ⊗ R)).hom ≫ (R ◁ (R ◁ μ[R])) ≫ (R ◁ μ[R]) ≫ μ[R] := by
            rw [MonObj.mul_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
              MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
              Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
      _ = ((R ⊗ R) ◁ μ[R]) ≫ (α_ R R R).hom ≫ (R ◁ μ[R]) ≫ μ[R] := by
            rw [associator_naturality_right_assoc]
      _ = (μ[R] ⊗ₘ μ[R]) ≫ μ[R] := by
            rw [← MonObj.mul_assoc, ← tensorHom_def'_assoc]
  calc
    tensorμ R R R R ≫ (μ[R] ⊗ₘ μ[R]) ≫ μ[R]
        = (α_ R R (R ⊗ R)).hom ≫ (R ◁ (α_ R R R).inv) ≫ (R ◁ ((β_ R R).hom ▷ R)) ≫
            (R ◁ (α_ R R R).hom) ≫ (α_ R R (R ⊗ R)).inv ≫ (μ[R] ⊗ₘ μ[R]) ≫ μ[R] := by
          simp only [tensorμ, Category.assoc]
    _ = (α_ R R (R ⊗ R)).hom ≫ (R ◁ (α_ R R R).inv) ≫ (R ◁ (((β_ R R).hom ≫ μ[R]) ▷ R)) ≫
          (R ◁ μ[R]) ≫ μ[R] := by
          rw [h]
          simp only [Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
            Iso.hom_inv_id_assoc, comp_whiskerRight, Category.assoc]
    _ = (μ[R] ⊗ₘ μ[R]) ≫ μ[R] := by
          rw [IsCommMonObj.mul_comm, ← h]

/-- The braided monoidal monad `X ↦ R ⊗ X` associated to a commutative monoid object `R` in a
symmetric monoidal category `C`. -/
def writerMonoidalMonad (R : C) [MonObj R] [IsCommMonObj R] : MonoidalMonad C where
  monad := writerMonad R
  laxMonoidal := writerMonadLaxMonoidal R
  η_unit := rfl
  η_tensor X Y := by
    change (λ_ (X ⊗ Y)).inv ≫ (η[R] ▷ (X ⊗ Y)) =
      (((λ_ X).inv ≫ (η[R] ▷ X)) ⊗ₘ ((λ_ Y).inv ≫ (η[R] ▷ Y))) ≫
        tensorμ R X R Y ≫ (μ[R] ▷ (X ⊗ Y))
    rw [← tensorHom_comp_tensorHom, Category.assoc]
    have hnat : ((η[R] ▷ X) ⊗ₘ (η[R] ▷ Y)) ≫ tensorμ R X R Y =
        tensorμ (𝟙_ C) X (𝟙_ C) Y ≫ ((η[R] ⊗ₘ η[R]) ▷ (X ⊗ Y)) := by
      simpa [tensorHom_id, id_tensorHom_id] using tensorμ_natural η[R] (𝟙 X) η[R] (𝟙 Y)
    rw [reassoc_of% hnat, ← comp_whiskerRight]
    have hη : (η[R] ⊗ₘ η[R]) ≫ μ[R] = (λ_ (𝟙_ C)).hom ≫ η[R] := by
      rw [tensorHom_def', Category.assoc, MonObj.one_mul, ← leftUnitor_naturality]
    rw [hη, comp_whiskerRight]
    have hlam : ((λ_ X).inv ⊗ₘ (λ_ Y).inv) ≫ tensorμ (𝟙_ C) X (𝟙_ C) Y ≫
        ((λ_ (𝟙_ C)).hom ▷ (X ⊗ Y)) = (λ_ (X ⊗ Y)).inv := by
      rw [← cancel_mono (λ_ (X ⊗ Y)).hom]
      simp only [Category.assoc, Iso.inv_hom_id]
      rw [← tensorμ_leftUnitor_hom, ← Category.assoc (tensorμ (𝟙_ C) X (𝟙_ C) Y),
        tensorμ_comp_tensorμ, Category.id_comp, tensorHom_comp_tensorHom, Iso.inv_hom_id,
        Iso.inv_hom_id, id_tensorHom_id]
    rw [reassoc_of% hlam]
  μ_unit := by
    change ((λ_ (𝟙_ C)).inv ≫ (η[R] ▷ 𝟙_ C)) ≫
        (R ◁ ((λ_ (𝟙_ C)).inv ≫ (η[R] ▷ 𝟙_ C))) ≫
        (α_ R R (𝟙_ C)).inv ≫ (μ[R] ▷ 𝟙_ C) =
      (λ_ (𝟙_ C)).inv ≫ (η[R] ▷ 𝟙_ C)
    rw [Category.assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight, MonObj.mul_one]
    have h : (R ◁ (λ_ (𝟙_ C)).inv) ≫ (α_ R (𝟙_ C) (𝟙_ C)).inv ≫ ((ρ_ R).hom ▷ 𝟙_ C) =
        𝟙 (R ⊗ 𝟙_ C) := by monoidal
    rw [h, Category.comp_id]
  μ_tensor X Y := by
    change (tensorμ R (R ⊗ X) R (R ⊗ Y) ≫ (μ[R] ▷ ((R ⊗ X) ⊗ R ⊗ Y))) ≫
        (R ◁ (tensorμ R X R Y ≫ (μ[R] ▷ (X ⊗ Y)))) ≫
        ((α_ R R (X ⊗ Y)).inv ≫ (μ[R] ▷ (X ⊗ Y))) =
      (((α_ R R X).inv ≫ (μ[R] ▷ X)) ⊗ₘ ((α_ R R Y).inv ≫ (μ[R] ▷ Y))) ≫
        (tensorμ R X R Y ≫ (μ[R] ▷ (X ⊗ Y)))
    simp only [Category.assoc]
    rw [MonoidalCategory.whiskerLeft_comp_assoc, ← whisker_exchange_assoc,
      ← tensorHom_comp_tensorHom, Category.assoc]
    have hnat : ((μ[R] ▷ X) ⊗ₘ (μ[R] ▷ Y)) ≫ tensorμ R X R Y =
        tensorμ (R ⊗ R) X (R ⊗ R) Y ≫ ((μ[R] ⊗ₘ μ[R]) ▷ (X ⊗ Y)) := by
      simpa [tensorHom_id, id_tensorHom_id] using tensorμ_natural μ[R] (𝟙 X) μ[R] (𝟙 Y)
    rw [reassoc_of% hnat, ← comp_whiskerRight]
    have hpush :
        (μ[R] ▷ ((R ⊗ R) ⊗ X ⊗ Y)) ≫ (R ◁ (μ[R] ▷ (X ⊗ Y))) ≫ (α_ R R (X ⊗ Y)).inv =
          (α_ (R ⊗ R) (R ⊗ R) (X ⊗ Y)).inv ≫ ((μ[R] ⊗ₘ μ[R]) ▷ (X ⊗ Y)) := by
      rw [associator_inv_naturality_middle, associator_inv_naturality_left_assoc,
        ← comp_whiskerRight, ← tensorHom_def]
    rw [reassoc_of% hpush, ← comp_whiskerRight]
    have hmid :
        tensorμ R (R ⊗ X) R (R ⊗ Y) ≫ ((R ⊗ R) ◁ tensorμ R X R Y) ≫
            (α_ (R ⊗ R) (R ⊗ R) (X ⊗ Y)).inv =
          (((α_ R R X).inv ⊗ₘ (α_ R R Y).inv) ≫ tensorμ (R ⊗ R) X (R ⊗ R) Y) ≫
            (tensorμ R R R R ▷ (X ⊗ Y)) := by
      have h1 := tensorμ_comp_assoc_swap R R R R X Y
      calc
        tensorμ R (R ⊗ X) R (R ⊗ Y) ≫ ((R ⊗ R) ◁ tensorμ R X R Y) ≫
              (α_ (R ⊗ R) (R ⊗ R) (X ⊗ Y)).inv
            = (((α_ R R X).inv ⊗ₘ (α_ R R Y).inv) ≫ tensorμ (R ⊗ R) X (R ⊗ R) Y) ≫
                (tensorμ (R ⊗ R) (R ⊗ R) X Y ≫ ((α_ R R X).hom ⊗ₘ (α_ R R Y).hom)) ≫
                tensorμ R (R ⊗ X) R (R ⊗ Y) ≫ ((R ⊗ R) ◁ tensorμ R X R Y) ≫
                (α_ (R ⊗ R) (R ⊗ R) (X ⊗ Y)).inv := by
              simp only [Category.assoc]
              rw [← Category.assoc (tensorμ (R ⊗ R) X (R ⊗ R) Y), tensorμ_comp_tensorμ,
                Category.id_comp, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id,
                Iso.inv_hom_id, id_tensorHom_id, Category.id_comp]
        _ = (((α_ R R X).inv ⊗ₘ (α_ R R Y).inv) ≫ tensorμ (R ⊗ R) X (R ⊗ R) Y) ≫
              (tensorμ R R R R ▷ (X ⊗ Y)) := by
              rw [← h1]
              simp only [Category.assoc]
              rw [← Category.assoc (tensorμ R R (R ⊗ X) (R ⊗ Y)), tensorμ_comp_tensorμ,
                Category.id_comp, ← MonoidalCategory.whiskerLeft_comp_assoc,
                tensorμ_comp_tensorμ, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id,
                Category.comp_id]
    rw [reassoc_of% hmid, ← comp_whiskerRight, comm_mon_interchange]

@[simp] theorem writerMonoidalMonad_monad (R : C) [MonObj R] [IsCommMonObj R] :
    (writerMonoidalMonad R).monad = writerMonad R := rfl

theorem writerMonoidalMonad_laxMonoidal (R : C) [MonObj R] [IsCommMonObj R] :
    (writerMonoidalMonad R).laxMonoidal = writerMonadLaxMonoidal R := rfl

theorem writerMonoidalMonad_ε (R : C) [MonObj R] [IsCommMonObj R] :
    Functor.LaxMonoidal.ε ((writerMonoidalMonad R).monad : C ⥤ C) =
      (λ_ (𝟙_ C)).inv ≫ (η[R] ▷ 𝟙_ C) := rfl

theorem writerMonoidalMonad_μ (R : C) [MonObj R] [IsCommMonObj R] (X Y : C) :
    Functor.LaxMonoidal.μ ((writerMonoidalMonad R).monad : C ⥤ C) X Y =
      tensorμ R X R Y ≫ (μ[R] ▷ (X ⊗ Y)) := rfl

/-- The writer monoidal monad `writerMonoidalMonad R` of a commutative monoid object `R` is
braided. -/
instance instIsBraidedWriterMonoidalMonad (R : C) [MonObj R] [IsCommMonObj R] :
    (writerMonoidalMonad R).IsBraided where
  braided X Y := by
    change (tensorμ R X R Y ≫ (μ[R] ▷ (X ⊗ Y))) ≫ (R ◁ (β_ X Y).hom) =
      (β_ (R ⊗ X) (R ⊗ Y)).hom ≫ (tensorμ R Y R X ≫ (μ[R] ▷ (Y ⊗ X)))
    simp only [Category.assoc]
    rw [braiding_tensor_comp_tensorμ_assoc, ← tensorHom_def, ← tensorHom_id (μ[R]),
      tensorHom_comp_tensorHom, IsCommMonObj.mul_comm, Category.comp_id]

end WriterMonad

/-! ### 4. Morphisms of Strong and Monoidal Monads -/

/-- A morphism of strong monads over a lax monoidal functor `F : C ⥤ D`: a natural
transformation `θ : T.monad ⋙ F ⟶ F ⋙ T'.monad` (components
`θ.app X : F.obj (T.monad.obj X) ⟶ T'.monad.obj (F.obj X)`) preserving unit, multiplication,
and strength. -/
@[ext]
structure StrongMonadHom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
    (F : C ⥤ D) [F.LaxMonoidal] (T : StrongMonad C) (T' : StrongMonad D) where
  /-- The underlying natural transformation `F ∘ T ⇒ T' ∘ F`. -/
  θ : (T.monad : C ⥤ C) ⋙ F ⟶ F ⋙ (T'.monad : D ⥤ D)
  /-- Compatibility with the monad units. -/
  θ_η (X : C) : F.map (T.monad.η.app X) ≫ θ.app X = T'.monad.η.app (F.obj X) := by cat_disch
  /-- Compatibility with the monad multiplications. -/
  θ_μ (X : C) :
    F.map (T.monad.μ.app X) ≫ θ.app X =
      θ.app (T.monad.obj X) ≫ T'.monad.map (θ.app X) ≫ T'.monad.μ.app (F.obj X) := by cat_disch
  /-- Compatibility with the tensorial strengths. -/
  θ_strength (X Y : C) :
    Functor.LaxMonoidal.μ F X (T.monad.obj Y) ≫ F.map (T.strength X Y) ≫ θ.app (X ⊗ Y) =
      (F.obj X ◁ θ.app Y) ≫ T'.strength (F.obj X) (F.obj Y) ≫
        T'.monad.map (Functor.LaxMonoidal.μ F X Y) := by cat_disch

attribute [reassoc (attr := simp)] StrongMonadHom.θ_η StrongMonadHom.θ_μ
  StrongMonadHom.θ_strength

/-- The identity morphism on a strong monad over `𝟭 C`. -/
def StrongMonadHom.id {C : Type u} [Category.{v} C] [MonoidalCategory C] (T : StrongMonad C) :
    StrongMonadHom (𝟭 C) T T where
  θ := 𝟙 (T.monad : C ⥤ C)
  θ_η X := by simp
  θ_μ X := by simp
  θ_strength X Y := by simp

theorem StrongMonadHom.id_θ {C : Type u} [Category.{v} C] [MonoidalCategory C] (T : StrongMonad C) :
    (StrongMonadHom.id T).θ = 𝟙 (T.monad : C ⥤ C) := rfl

theorem StrongMonadHom.id_def {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (T : StrongMonad C) :
    StrongMonadHom.id T =
      { θ := 𝟙 (T.monad : C ⥤ C)
        θ_η := fun _ => by simp
        θ_μ := fun _ => by simp
        θ_strength := fun _ _ => by simp } := rfl

@[simp] theorem StrongMonadHom.id_θ_app {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (T : StrongMonad C) (X : C) : (StrongMonadHom.id T).θ.app X = 𝟙 (T.monad.obj X) := rfl

/-- A morphism of monoidal monads over a lax monoidal functor `F : C ⥤ D`: a monoidal natural
transformation `θ : T.monad ⋙ F ⟶ F ⋙ T'.monad` compatible with unit and multiplication. -/
@[ext]
structure MonoidalMonadHom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
    (F : C ⥤ D) [F.LaxMonoidal] (T : MonoidalMonad C) (T' : MonoidalMonad D) where
  /-- The underlying natural transformation `F ∘ T ⇒ T' ∘ F`. -/
  θ : (T.monad : C ⥤ C) ⋙ F ⟶ F ⋙ (T'.monad : D ⥤ D)
  /-- Compatibility with the monad units. -/
  θ_η (X : C) : F.map (T.monad.η.app X) ≫ θ.app X = T'.monad.η.app (F.obj X) := by cat_disch
  /-- Compatibility with the monad multiplications. -/
  θ_μ (X : C) :
    F.map (T.monad.μ.app X) ≫ θ.app X =
      θ.app (T.monad.obj X) ≫ T'.monad.map (θ.app X) ≫ T'.monad.μ.app (F.obj X) := by cat_disch
  /-- Compatibility with the lax monoidal unitors. -/
  θ_ε :
    Functor.LaxMonoidal.ε F ≫ F.map (Functor.LaxMonoidal.ε (T.monad : C ⥤ C)) ≫ θ.app (𝟙_ C) =
      Functor.LaxMonoidal.ε (T'.monad : D ⥤ D) ≫
        T'.monad.map (Functor.LaxMonoidal.ε F) := by cat_disch
  /-- Compatibility with the lax monoidal tensorators. -/
  θ_tensor (X Y : C) :
    Functor.LaxMonoidal.μ F (T.monad.obj X) (T.monad.obj Y) ≫
        F.map (Functor.LaxMonoidal.μ (T.monad : C ⥤ C) X Y) ≫ θ.app (X ⊗ Y) =
      (θ.app X ⊗ₘ θ.app Y) ≫ Functor.LaxMonoidal.μ (T'.monad : D ⥤ D) (F.obj X) (F.obj Y) ≫
        T'.monad.map (Functor.LaxMonoidal.μ F X Y) := by cat_disch

attribute [reassoc (attr := simp)] MonoidalMonadHom.θ_η MonoidalMonadHom.θ_μ
  MonoidalMonadHom.θ_ε MonoidalMonadHom.θ_tensor

namespace MonoidalMonadHom

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {F : C ⥤ D} [F.LaxMonoidal] {T : MonoidalMonad C} {T' : MonoidalMonad D}

/-- The underlying natural transformation of a monoidal monad morphism is monoidal. -/
theorem isMonoidal_θ (φ : MonoidalMonadHom F T T') : NatTrans.IsMonoidal φ.θ where
  unit := by
    change (Functor.LaxMonoidal.ε F ≫ F.map (Functor.LaxMonoidal.ε (T.monad : C ⥤ C))) ≫
      φ.θ.app (𝟙_ C) =
      Functor.LaxMonoidal.ε (T'.monad : D ⥤ D) ≫ T'.monad.map (Functor.LaxMonoidal.ε F)
    rw [Category.assoc, φ.θ_ε]
  tensor X Y := by
    change (Functor.LaxMonoidal.μ F (T.monad.obj X) (T.monad.obj Y) ≫
        F.map (Functor.LaxMonoidal.μ (T.monad : C ⥤ C) X Y)) ≫ φ.θ.app (X ⊗ Y) =
      (φ.θ.app X ⊗ₘ φ.θ.app Y) ≫
        (Functor.LaxMonoidal.μ (T'.monad : D ⥤ D) (F.obj X) (F.obj Y) ≫
          T'.monad.map (Functor.LaxMonoidal.μ F X Y))
    rw [Category.assoc, φ.θ_tensor]

/-- Every morphism of monoidal monads induces a morphism of their associated strong monads. -/
def toStrongMonadHom (φ : MonoidalMonadHom F T T') :
    StrongMonadHom F T.toStrongMonad T'.toStrongMonad where
  θ := φ.θ
  θ_η := φ.θ_η
  θ_μ := φ.θ_μ
  θ_strength X Y := by
    change Functor.LaxMonoidal.μ F X (T.monad.obj Y) ≫
        F.map ((T.monad.η.app X ▷ T.monad.obj Y) ≫
          Functor.LaxMonoidal.μ (T.monad : C ⥤ C) X Y) ≫ φ.θ.app (X ⊗ Y) =
      (F.obj X ◁ φ.θ.app Y) ≫
        ((T'.monad.η.app (F.obj X) ▷ T'.monad.obj (F.obj Y)) ≫
          Functor.LaxMonoidal.μ (T'.monad : D ⥤ D) (F.obj X) (F.obj Y)) ≫
        T'.monad.map (Functor.LaxMonoidal.μ F X Y)
    simp only [Functor.map_comp, Category.assoc]
    rw [← Functor.LaxMonoidal.μ_natural_left_assoc, φ.θ_tensor, tensorHom_def, Category.assoc]
    dsimp only [Functor.comp_obj]
    rw [← comp_whiskerRight_assoc, φ.θ_η, ← whisker_exchange_assoc]

@[simp] theorem toStrongMonadHom_θ (φ : MonoidalMonadHom F T T') :
    φ.toStrongMonadHom.θ = φ.θ := rfl

/-- The identity morphism on a monoidal monad over `𝟭 C`. -/
def id (T : MonoidalMonad C) : MonoidalMonadHom (𝟭 C) T T where
  θ := 𝟙 (T.monad : C ⥤ C)
  θ_η X := by simp
  θ_μ X := by simp
  θ_ε := by simp
  θ_tensor X Y := by simp

theorem id_θ (T : MonoidalMonad C) : (MonoidalMonadHom.id T).θ = 𝟙 (T.monad : C ⥤ C) := rfl

theorem id_def (T : MonoidalMonad C) :
    MonoidalMonadHom.id T =
      { θ := 𝟙 (T.monad : C ⥤ C)
        θ_η := fun _ => by simp
        θ_μ := fun _ => by simp
        θ_ε := by simp
        θ_tensor := fun _ _ => by simp } := rfl

@[simp] theorem id_θ_app (T : MonoidalMonad C) (X : C) :
    (MonoidalMonadHom.id T).θ.app X = 𝟙 (T.monad.obj X) := rfl

end MonoidalMonadHom

/-! ### 5. T-Monoids -/

/-- A `T`-monoid for a monoidal monad `T` on a monoidal category `C`: a `T`-algebra
`(carrier, alg)` equipped with an internal monoid structure `MonObj carrier` compatible with
`T`'s lax monoidal structure. -/
structure TMonoid {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (T : MonoidalMonad C) where
  /-- The underlying object in `C`. -/
  carrier : C
  /-- The internal monoid structure on `carrier`. -/
  [mon : MonObj carrier]
  /-- The `T`-algebra structure map. -/
  alg : T.monad.obj carrier ⟶ carrier
  /-- Unit law for the `T`-algebra. -/
  alg_unit : T.monad.η.app carrier ≫ alg = 𝟙 carrier := by cat_disch
  /-- Associativity law for the `T`-algebra. -/
  alg_assoc : T.monad.μ.app carrier ≫ alg = T.monad.map alg ≫ alg := by cat_disch
  /-- Compatibility of the monoid unit with `T` and `alg`. -/
  alg_one :
    Functor.LaxMonoidal.ε (T.monad : C ⥤ C) ≫ T.monad.map MonObj.one ≫ alg = MonObj.one := by
    cat_disch
  /-- Compatibility of the monoid multiplication with `T` and `alg`. -/
  alg_mul :
    Functor.LaxMonoidal.μ (T.monad : C ⥤ C) carrier carrier ≫
        T.monad.map MonObj.mul ≫ alg =
      (alg ⊗ₘ alg) ≫ MonObj.mul := by cat_disch

attribute [instance] TMonoid.mon
attribute [reassoc (attr := simp)] TMonoid.alg_unit TMonoid.alg_assoc
  TMonoid.alg_one TMonoid.alg_mul

namespace TMonoid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Forget the `T`-algebra structure of a `T`-monoid to obtain a monoid object in `C`. -/
def toMon {T : MonoidalMonad C} (A : TMonoid T) : Mon C := Mon.mk A.carrier

theorem toMon_def {T : MonoidalMonad C} (A : TMonoid T) : A.toMon = Mon.mk A.carrier := rfl

@[simp] theorem toMon_X {T : MonoidalMonad C} (A : TMonoid T) : A.toMon.X = A.carrier := rfl

/-- Any monoid object `X` in `C` is canonically a `T`-monoid for the identity monoidal monad. -/
def ofId (X : C) [MonObj X] : TMonoid (MonoidalMonad.id C) where
  carrier := X
  alg := 𝟙 X
  alg_unit := by change 𝟙 X ≫ 𝟙 X = 𝟙 X; simp
  alg_assoc := by change 𝟙 X ≫ 𝟙 X = 𝟙 X ≫ 𝟙 X; simp
  alg_one := by change 𝟙 (𝟙_ C) ≫ η[X] ≫ 𝟙 X = η[X]; simp
  alg_mul := by change 𝟙 (X ⊗ X) ≫ μ[X] ≫ 𝟙 X = (𝟙 X ⊗ₘ 𝟙 X) ≫ μ[X]; simp

theorem ofId_def (X : C) [MonObj X] :
    ofId X =
      { carrier := X
        alg := 𝟙 X
        alg_unit := by change 𝟙 X ≫ 𝟙 X = 𝟙 X; simp
        alg_assoc := by change 𝟙 X ≫ 𝟙 X = 𝟙 X ≫ 𝟙 X; simp
        alg_one := by change 𝟙 (𝟙_ C) ≫ η[X] ≫ 𝟙 X = η[X]; simp
        alg_mul := by change 𝟙 (X ⊗ X) ≫ μ[X] ≫ 𝟙 X = (𝟙 X ⊗ₘ 𝟙 X) ≫ μ[X]; simp } := rfl

@[simp] theorem ofId_carrier (X : C) [MonObj X] : (ofId X).carrier = X := rfl

@[simp] theorem ofId_alg (X : C) [MonObj X] : (ofId X).alg = 𝟙 X := rfl

end TMonoid

end CategoryTheory
