/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monad.Strong
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Parametrized Monads and Strong Parametrized Monads

This module develops Atkey's parameterised monads and strong parameterised monads over arbitrary
categories and monoidal categories, bridges to ordinary monads and `Monad.LeftStrength`, canonical
universe-polymorphic instances on `Type u` (parameterised state, continuation over `(Type u)ᵒᵖ`,
inductive I/O trees and state-threaded I/O, and category hom-action), and non-degeneracy and
variance obstruction theorems, all proved under standard Lean axioms.

## Main definitions

* `CategoryTheory.ParametrizedMonad`: Atkey's parameterised monad on `D` indexed by `Cᵒᵖ × C`,
  with object action `ParametrizedMonad.obj` and morphism action `ParametrizedMonad.map`.
* `CategoryTheory.ParametrizedStrongMonad`: left tensorial strength on a parameterised monad over
  a monoidal category `D`.
* `CategoryTheory.ParametrizedMonad.toMonad`,
  `CategoryTheory.ParametrizedStrongMonad.toLeftStrength`,
  `CategoryTheory.Monad.toParametrizedMonad`,
  `CategoryTheory.Monad.LeftStrength.toParametrizedStrongMonad`,
  `CategoryTheory.Monad.toParametrizedMonadToMonadIso`: diagonal restriction and constant-parameter
  lifting bridges between ordinary (strong) monads and parameterised (strong) monads.
* `CategoryTheory.paramStateFunctor`, `CategoryTheory.paramStateMonad`,
  `CategoryTheory.paramStateStrongMonad`: universe-polymorphic parameterised state monad
  `S₁ → S₂ × X` and its left strength.
* `CategoryTheory.paramContMonad`, `CategoryTheory.paramContStrongMonad`: parameterised
  continuation monad `(X → R₂.unop) → R₁.unop` indexed by `(Type u)ᵒᵖ` and its left strength.
* `CategoryTheory.ParamIO`, `CategoryTheory.ParamIO.map`, `CategoryTheory.ParamIO.subst`,
  `CategoryTheory.ioMonad`, `CategoryTheory.paramIOMonad`, `CategoryTheory.paramIOStrongMonad`:
  free interactive I/O trees, the ordinary I/O monad, and the state-threaded parameterised I/O
  strong monad.
* `CategoryTheory.paramActionMonad`, `CategoryTheory.paramActionStrongMonad`: category hom-action
  parameterised strong monad `(A ⟶ B) × X`.

## Main results

* `CategoryTheory.ParametrizedMonad.map_μ_naturality`: simultaneous naturality of multiplication
  `μ` in the first parameter, outer parameter, and object variable.
* `CategoryTheory.Monad.toParametrizedMonad_toMonad_eq`,
  `CategoryTheory.Monad.LeftStrength.toParametrizedStrongMonad_toLeftStrength_app`: strict section
  identities recovering an ordinary (strong) monad from its constant parameterised lifting.
* `CategoryTheory.paramStateMonad_nondegenerate`, `CategoryTheory.paramContMonad_nondegenerate`,
  `CategoryTheory.paramIOMonad_nondegenerate`, `CategoryTheory.paramActionMonad_nondegenerate`:
  non-degeneracy of all four canonical instances on `ULift.{u} Bool`.
* `CategoryTheory.not_isCommutative_paramState_toMonad_leftStrength`: non-commutativity of the
  diagonal state monad on `ULift.{u} Bool`.
* `CategoryTheory.not_exists_paramContMonad_on_type`,
  `CategoryTheory.not_exists_paramIOMonad_direct`: variance and threading obstructions showing why
  the unflipped continuation signature over `Type u` and direct unthreaded `ParamIO S₁ S₂ X` admit
  no general parameterised multiplication.

## References

* R. Atkey, *Parameterised Notions of Computation*, Journal of Functional Programming **19**
  (2009), no. 3–4, 335–376, doi:10.1017/S095679680900728X.
* A. Kock, *Strong functors and monoidal monads*, Archiv der Mathematik **23** (1972), 113–120,
  doi:10.1007/BF01304852.
* S. Fujii, S. Katsumata, and P.-A. Melliès, *Towards a Formal Theory of Graded Monads*, FoSSaCS
  2016, LNCS 9634, Springer, 2016, pp. 513–530, doi:10.1007/978-3-662-49630-5_30.
* G. Janelidze and G. M. Kelly, *A Note on Actions of a Monoidal Category*, Theory and
  Applications of Categories **9** (2001), 61–91, doi:10.70930/tac/raeo06rq.
* S. Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics **5**,
  Springer-Verlag, 1971, doi:10.1007/978-1-4612-9839-7.
* F. Borceux, *Handbook of Categorical Algebra: Volume 2, Categories and Structures*, Encyclopedia
  of Mathematics and its Applications **51**, Cambridge University Press, 1994.
-/

public section

namespace CategoryTheory

open CategoryTheory.Prod MonoidalCategory

universe v v₁ v₂ u u₁ u₂

section ParametrizedMonad

/-- Atkey's parameterised monad on `D` indexed by `Cᵒᵖ × C`, consisting of a functor
`toFunctor : Cᵒᵖ × C × D ⥤ D`, a dinatural unit `η`, and a natural/dinatural multiplication `μ`
satisfying left unit, right unit, and associativity laws. -/
@[ext]
structure ParametrizedMonad (C : Type u₁) [Category.{v₁} C]
    (D : Type u₂) [Category.{v₂} D] where
  /-- Underlying trifunctor `Cᵒᵖ × C × D ⥤ D`. -/
  toFunctor : Cᵒᵖ × C × D ⥤ D
  /-- Dinatural unit `X ⟶ T(S, S, X)`. -/
  η (S : C) (X : D) : X ⟶ toFunctor.obj (Opposite.op S, S, X)
  /-- Naturality of `η` in the `D`-argument. -/
  η_naturality {S : C} {X Y : D} (f : X ⟶ Y) :
      f ≫ η S Y = η S X ≫ toFunctor.map ((𝟙 S).op ×ₘ (𝟙 S ×ₘ f))
  /-- Dinaturality of `η` across parameter morphisms `s : S₁ ⟶ S₂`. -/
  η_dinaturality {S₁ S₂ : C} (s : S₁ ⟶ S₂) (X : D) :
      η S₁ X ≫ toFunctor.map ((𝟙 S₁).op ×ₘ (s ×ₘ 𝟙 X)) =
        η S₂ X ≫ toFunctor.map (s.op ×ₘ (𝟙 S₂ ×ₘ 𝟙 X))
  /-- Multiplication `T(S₁, S₂, T(S₂, S₃, X)) ⟶ T(S₁, S₃, X)`. -/
  μ (S₁ S₂ S₃ : C) (X : D) :
      toFunctor.obj (Opposite.op S₁, S₂, toFunctor.obj (Opposite.op S₂, S₃, X)) ⟶
        toFunctor.obj (Opposite.op S₁, S₃, X)
  /-- Naturality of `μ` in the first parameter `S₁`. -/
  μ_naturality_fst {S₁' S₁ S₂ S₃ : C} (f : S₁' ⟶ S₁) (X : D) :
      toFunctor.map (f.op ×ₘ (𝟙 S₂ ×ₘ 𝟙 (toFunctor.obj (Opposite.op S₂, S₃, X)))) ≫
          μ S₁' S₂ S₃ X =
        μ S₁ S₂ S₃ X ≫ toFunctor.map (f.op ×ₘ (𝟙 S₃ ×ₘ 𝟙 X))
  /-- Naturality of `μ` in the outer parameter `S₃`. -/
  μ_naturality_snd {S₁ S₂ S₃ S₃' : C} (h : S₃ ⟶ S₃') (X : D) :
      toFunctor.map ((𝟙 S₁).op ×ₘ (𝟙 S₂ ×ₘ toFunctor.map ((𝟙 S₂).op ×ₘ (h ×ₘ 𝟙 X)))) ≫
          μ S₁ S₂ S₃' X =
        μ S₁ S₂ S₃ X ≫ toFunctor.map ((𝟙 S₁).op ×ₘ (h ×ₘ 𝟙 X))
  /-- Naturality of `μ` in the object `X : D`. -/
  μ_naturality_obj {S₁ S₂ S₃ : C} {X Y : D} (k : X ⟶ Y) :
      toFunctor.map ((𝟙 S₁).op ×ₘ (𝟙 S₂ ×ₘ toFunctor.map ((𝟙 S₂).op ×ₘ (𝟙 S₃ ×ₘ k)))) ≫
          μ S₁ S₂ S₃ Y =
        μ S₁ S₂ S₃ X ≫ toFunctor.map ((𝟙 S₁).op ×ₘ (𝟙 S₃ ×ₘ k))
  /-- Dinaturality of `μ` across the middle parameter `S₂`. -/
  μ_dinaturality {S₁ S₂ S₂' S₃ : C} (g : S₂ ⟶ S₂') (X : D) :
      toFunctor.map ((𝟙 S₁).op ×ₘ (g ×ₘ 𝟙 (toFunctor.obj (Opposite.op S₂', S₃, X)))) ≫
          μ S₁ S₂' S₃ X =
        toFunctor.map
            ((𝟙 S₁).op ×ₘ (𝟙 S₂ ×ₘ toFunctor.map (g.op ×ₘ (𝟙 S₃ ×ₘ 𝟙 X)))) ≫
          μ S₁ S₂ S₃ X
  /-- Left unit law `η_{S₁} ≫ μ = 𝟙`. -/
  left_unit (S₁ S₂ : C) (X : D) :
      η S₁ (toFunctor.obj (Opposite.op S₁, S₂, X)) ≫ μ S₁ S₁ S₂ X =
        𝟙 (toFunctor.obj (Opposite.op S₁, S₂, X))
  /-- Right unit law `T(1, 1, η_{S₂}) ≫ μ = 𝟙`. -/
  right_unit (S₁ S₂ : C) (X : D) :
      toFunctor.map ((𝟙 S₁).op ×ₘ (𝟙 S₂ ×ₘ η S₂ X)) ≫ μ S₁ S₂ S₂ X =
        𝟙 (toFunctor.obj (Opposite.op S₁, S₂, X))
  /-- Associativity of multiplication `μ`. -/
  assoc (S₁ S₂ S₃ S₄ : C) (X : D) :
      μ S₁ S₂ S₃ (toFunctor.obj (Opposite.op S₃, S₄, X)) ≫ μ S₁ S₃ S₄ X =
        toFunctor.map ((𝟙 S₁).op ×ₘ (𝟙 S₂ ×ₘ μ S₂ S₃ S₄ X)) ≫ μ S₁ S₂ S₄ X

namespace ParametrizedMonad

section BasicAPI

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable (T : ParametrizedMonad C D)

/-- Object action `T.obj S₁ S₂ X := T.toFunctor.obj (Opposite.op S₁, S₂, X)`. -/
abbrev obj (S₁ S₂ : C) (X : D) : D :=
  T.toFunctor.obj (Opposite.op S₁, S₂, X)

/-- Definitional unfolding of `ParametrizedMonad.obj`. -/
lemma obj_def (S₁ S₂ : C) (X : D) :
    T.obj S₁ S₂ X = T.toFunctor.obj (Opposite.op S₁, S₂, X) := rfl

/-- Morphism action `T.map f g h := T.toFunctor.map (f.op ×ₘ (g ×ₘ h))`. -/
@[expose] def map {S₁ S₁' S₂ S₂' : C} {X Y : D}
    (f : S₁' ⟶ S₁) (g : S₂ ⟶ S₂') (h : X ⟶ Y) :
    T.obj S₁ S₂ X ⟶ T.obj S₁' S₂' Y :=
  T.toFunctor.map (f.op ×ₘ (g ×ₘ h))

/-- Definitional unfolding of `ParametrizedMonad.map`. -/
lemma map_def {S₁ S₁' S₂ S₂' : C} {X Y : D}
    (f : S₁' ⟶ S₁) (g : S₂ ⟶ S₂') (h : X ⟶ Y) :
    T.map f g h = T.toFunctor.map (f.op ×ₘ (g ×ₘ h)) := rfl

@[simp]
lemma map_id (S₁ S₂ : C) (X : D) :
    T.map (𝟙 S₁) (𝟙 S₂) (𝟙 X) = 𝟙 (T.obj S₁ S₂ X) := by
  rw [map_def, op_id, ← prod_id, ← prod_id]
  exact T.toFunctor.map_id _

@[simp]
lemma map_comp {S₁ S₁' S₁'' S₂ S₂' S₂'' : C} {X Y Z : D}
    (f : S₁' ⟶ S₁) (f' : S₁'' ⟶ S₁') (g : S₂ ⟶ S₂') (g' : S₂' ⟶ S₂'')
    (h : X ⟶ Y) (h' : Y ⟶ Z) :
    T.map (f' ≫ f) (g ≫ g') (h ≫ h') = T.map f g h ≫ T.map f' g' h' := by
  rw [map_def, map_def, map_def, op_comp, ← T.toFunctor.map_comp]
  rfl

@[simp]
lemma map_comp_left {S₁ S₁' S₁'' S₂ : C} (X : D) (f : S₁' ⟶ S₁) (f' : S₁'' ⟶ S₁') :
    T.map (f' ≫ f) (𝟙 S₂) (𝟙 X) = T.map f (𝟙 S₂) (𝟙 X) ≫ T.map f' (𝟙 S₂) (𝟙 X) := by
  simpa only [Category.id_comp] using T.map_comp f f' (𝟙 S₂) (𝟙 S₂) (𝟙 X) (𝟙 X)

@[simp]
lemma map_comp_mid (S₁ : C) {S₂ S₂' S₂'' : C} (X : D) (g : S₂ ⟶ S₂') (g' : S₂' ⟶ S₂'') :
    T.map (𝟙 S₁) (g ≫ g') (𝟙 X) = T.map (𝟙 S₁) g (𝟙 X) ≫ T.map (𝟙 S₁) g' (𝟙 X) := by
  simpa only [Category.id_comp] using T.map_comp (𝟙 S₁) (𝟙 S₁) g g' (𝟙 X) (𝟙 X)

@[simp]
lemma map_comp_right (S₁ S₂ : C) {X Y Z : D} (h : X ⟶ Y) (h' : Y ⟶ Z) :
    T.map (𝟙 S₁) (𝟙 S₂) (h ≫ h') = T.map (𝟙 S₁) (𝟙 S₂) h ≫ T.map (𝟙 S₁) (𝟙 S₂) h' := by
  simpa only [Category.id_comp] using T.map_comp (𝟙 S₁) (𝟙 S₁) (𝟙 S₂) (𝟙 S₂) h h'

@[reassoc (attr := simp)]
lemma map_η_naturality {S : C} {X Y : D} (f : X ⟶ Y) :
    f ≫ T.η S Y = T.η S X ≫ T.map (𝟙 S) (𝟙 S) f :=
  T.η_naturality f

@[reassoc]
lemma map_η_dinaturality {S₁ S₂ : C} (s : S₁ ⟶ S₂) (X : D) :
    T.η S₁ X ≫ T.map (𝟙 S₁) s (𝟙 X) = T.η S₂ X ≫ T.map s (𝟙 S₂) (𝟙 X) :=
  T.η_dinaturality s X

@[reassoc (attr := simp)]
lemma map_μ_naturality_fst {S₁' S₁ S₂ S₃ : C} (f : S₁' ⟶ S₁) (X : D) :
    T.map f (𝟙 S₂) (𝟙 (T.obj S₂ S₃ X)) ≫ T.μ S₁' S₂ S₃ X =
      T.μ S₁ S₂ S₃ X ≫ T.map f (𝟙 S₃) (𝟙 X) :=
  T.μ_naturality_fst f X

@[reassoc (attr := simp)]
lemma map_μ_naturality_snd {S₁ S₂ S₃ S₃' : C} (h : S₃ ⟶ S₃') (X : D) :
    T.map (𝟙 S₁) (𝟙 S₂) (T.map (𝟙 S₂) h (𝟙 X)) ≫ T.μ S₁ S₂ S₃' X =
      T.μ S₁ S₂ S₃ X ≫ T.map (𝟙 S₁) h (𝟙 X) :=
  T.μ_naturality_snd h X

@[reassoc (attr := simp)]
lemma map_μ_naturality_obj {S₁ S₂ S₃ : C} {X Y : D} (k : X ⟶ Y) :
    T.map (𝟙 S₁) (𝟙 S₂) (T.map (𝟙 S₂) (𝟙 S₃) k) ≫ T.μ S₁ S₂ S₃ Y =
      T.μ S₁ S₂ S₃ X ≫ T.map (𝟙 S₁) (𝟙 S₃) k :=
  T.μ_naturality_obj k

@[reassoc]
lemma map_μ_dinaturality {S₁ S₂ S₂' S₃ : C} (g : S₂ ⟶ S₂') (X : D) :
    T.map (𝟙 S₁) g (𝟙 (T.obj S₂' S₃ X)) ≫ T.μ S₁ S₂' S₃ X =
      T.map (𝟙 S₁) (𝟙 S₂) (T.map g (𝟙 S₃) (𝟙 X)) ≫ T.μ S₁ S₂ S₃ X :=
  T.μ_dinaturality g X

/-- Simultaneous naturality of `T.μ` in the first parameter `S₁`, outer parameter `S₃`, and object
`X`. -/
@[reassoc]
theorem map_μ_naturality {S₁' S₁ S₂ S₃ S₃' : C} {X Y : D}
    (f : S₁' ⟶ S₁) (h : S₃ ⟶ S₃') (k : X ⟶ Y) :
    T.map f (𝟙 S₂) (T.map (𝟙 S₂) h k) ≫ T.μ S₁' S₂ S₃' Y =
      T.μ S₁ S₂ S₃ X ≫ T.map f h k := by
  have hsplit : T.map f (𝟙 S₂) (T.map (𝟙 S₂) h k) =
      T.map (𝟙 S₁) (𝟙 S₂) (T.map (𝟙 S₂) (𝟙 S₃) k) ≫
        T.map (𝟙 S₁) (𝟙 S₂) (T.map (𝟙 S₂) h (𝟙 Y)) ≫
        T.map f (𝟙 S₂) (𝟙 (T.obj S₂ S₃' Y)) := by
    simp only [← T.map_comp, Category.id_comp, Category.comp_id]
  rw [hsplit, Category.assoc, Category.assoc, T.map_μ_naturality_fst,
    T.map_μ_naturality_snd_assoc, T.map_μ_naturality_obj_assoc]
  simp only [← T.map_comp, Category.id_comp, Category.comp_id]

@[reassoc (attr := simp)]
lemma map_left_unit (S₁ S₂ : C) (X : D) :
    T.η S₁ (T.obj S₁ S₂ X) ≫ T.μ S₁ S₁ S₂ X = 𝟙 (T.obj S₁ S₂ X) :=
  T.left_unit S₁ S₂ X

@[reassoc (attr := simp)]
lemma map_right_unit (S₁ S₂ : C) (X : D) :
    T.map (𝟙 S₁) (𝟙 S₂) (T.η S₂ X) ≫ T.μ S₁ S₂ S₂ X = 𝟙 (T.obj S₁ S₂ X) :=
  T.right_unit S₁ S₂ X

@[reassoc (attr := simp)]
lemma map_assoc (S₁ S₂ S₃ S₄ : C) (X : D) :
    T.μ S₁ S₂ S₃ (T.obj S₃ S₄ X) ≫ T.μ S₁ S₃ S₄ X =
      T.map (𝟙 S₁) (𝟙 S₂) (T.μ S₂ S₃ S₄ X) ≫ T.μ S₁ S₂ S₄ X :=
  T.assoc S₁ S₂ S₃ S₄ X

end BasicAPI

end ParametrizedMonad

end ParametrizedMonad

section ParametrizedStrongMonad

/-- Atkey's left tensorial strength for a parameterised monad `T : ParametrizedMonad C D` over a
monoidal category `D`, pulling a left tensor factor `X` inside `T(S₁, S₂, -)`. -/
@[ext]
structure ParametrizedStrongMonad {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (T : ParametrizedMonad C D) where
  /-- Component morphism `X ⊗ T.obj S₁ S₂ Y ⟶ T.obj S₁ S₂ (X ⊗ Y)`. -/
  str (S₁ S₂ : C) (X Y : D) : X ⊗ T.obj S₁ S₂ Y ⟶ T.obj S₁ S₂ (X ⊗ Y)
  /-- Naturality in all four variables `S₁, S₂, X, Y`. -/
  naturality {S₁' S₁ S₂ S₂' : C} {X X' Y Y' : D}
      (f : S₁' ⟶ S₁) (g : S₂ ⟶ S₂') (h : X ⟶ X') (k : Y ⟶ Y') :
      (h ⊗ₘ T.map f g k) ≫ str S₁' S₂' X' Y' = str S₁ S₂ X Y ≫ T.map f g (h ⊗ₘ k)
  /-- Compatibility with the left unitor `λ_`. -/
  leftUnitor (S₁ S₂ : C) (Y : D) :
      str S₁ S₂ (𝟙_ D) Y ≫ T.map (𝟙 S₁) (𝟙 S₂) (λ_ Y).hom = (λ_ (T.obj S₁ S₂ Y)).hom
  /-- Compatibility with the monoidal associator `α_`. -/
  associator (S₁ S₂ : C) (X Y Z : D) :
      (X ◁ str S₁ S₂ Y Z) ≫ str S₁ S₂ X (Y ⊗ Z) ≫ T.map (𝟙 S₁) (𝟙 S₂) (α_ X Y Z).inv =
        (α_ X Y (T.obj S₁ S₂ Z)).inv ≫ str S₁ S₂ (X ⊗ Y) Z
  /-- Compatibility with the parameterised monad unit `T.η`. -/
  unit (S : C) (X Y : D) :
      (X ◁ T.η S Y) ≫ str S S X Y = T.η S (X ⊗ Y)
  /-- Compatibility with the parameterised monad multiplication `T.μ`. -/
  mul (S₁ S₂ S₃ : C) (X Y : D) :
      (X ◁ T.μ S₁ S₂ S₃ Y) ≫ str S₁ S₃ X Y =
        str S₁ S₂ X (T.obj S₂ S₃ Y) ≫ T.map (𝟙 S₁) (𝟙 S₂) (str S₂ S₃ X Y) ≫
          T.μ S₁ S₂ S₃ (X ⊗ Y)

attribute [reassoc (attr := simp)]
  ParametrizedStrongMonad.naturality
  ParametrizedStrongMonad.leftUnitor
  ParametrizedStrongMonad.associator
  ParametrizedStrongMonad.unit
  ParametrizedStrongMonad.mul

namespace ParametrizedStrongMonad

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable {T : ParametrizedMonad C D} (σ : ParametrizedStrongMonad T)

@[reassoc (attr := simp)]
lemma naturality_left (S₁ S₂ : C) {X X' : D} (h : X ⟶ X') (Y : D) :
    (h ▷ T.obj S₁ S₂ Y) ≫ σ.str S₁ S₂ X' Y =
      σ.str S₁ S₂ X Y ≫ T.map (𝟙 S₁) (𝟙 S₂) (h ▷ Y) := by
  simpa only [tensorHom_id, T.map_id] using σ.naturality (𝟙 S₁) (𝟙 S₂) h (𝟙 Y)

@[reassoc (attr := simp)]
lemma naturality_right (S₁ S₂ : C) (X : D) {Y Y' : D} (k : Y ⟶ Y') :
    (X ◁ T.map (𝟙 S₁) (𝟙 S₂) k) ≫ σ.str S₁ S₂ X Y' =
      σ.str S₁ S₂ X Y ≫ T.map (𝟙 S₁) (𝟙 S₂) (X ◁ k) := by
  simpa only [id_tensorHom] using σ.naturality (𝟙 S₁) (𝟙 S₂) (𝟙 X) k

@[reassoc]
lemma associator_hom (S₁ S₂ : C) (X Y Z : D) :
    (α_ X Y (T.obj S₁ S₂ Z)).hom ≫ (X ◁ σ.str S₁ S₂ Y Z) ≫ σ.str S₁ S₂ X (Y ⊗ Z) =
      σ.str S₁ S₂ (X ⊗ Y) Z ≫ T.map (𝟙 S₁) (𝟙 S₂) (α_ X Y Z).hom := by
  rw [← Iso.eq_inv_comp, ← σ.associator_assoc S₁ S₂ X Y Z, ← T.map_comp_right,
    Iso.inv_hom_id, T.map_id, Category.comp_id]

end ParametrizedStrongMonad

end ParametrizedStrongMonad

section Bridges

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Diagonal specialization `X ↦ T.obj S S X` of a parameterised monad `T` at an object `S : C`,
yielding an ordinary `Monad D`. -/
@[expose] def ParametrizedMonad.toMonad (T : ParametrizedMonad C D) (S : C) : Monad D where
  toFunctor :=
    { obj := fun X ↦ T.obj S S X
      map := fun f ↦ T.map (𝟙 S) (𝟙 S) f
      map_id := fun X ↦ T.map_id S S X
      map_comp := fun f g ↦ T.map_comp_right S S f g }
  η :=
    { app := fun X ↦ T.η S X
      naturality := fun _ _ f ↦ T.map_η_naturality f }
  μ :=
    { app := fun X ↦ T.μ S S S X
      naturality := fun _ _ f ↦ T.map_μ_naturality_obj f }
  assoc := fun X ↦ (T.map_assoc S S S S X).symm
  left_unit := fun X ↦ T.map_left_unit S S X
  right_unit := fun X ↦ T.map_right_unit S S X

@[simp]
lemma ParametrizedMonad.toMonad_obj (T : ParametrizedMonad C D) (S : C) (X : D) :
    (T.toMonad S).obj X = T.obj S S X := by rfl

@[simp]
lemma ParametrizedMonad.toMonad_map (T : ParametrizedMonad C D) (S : C) {X Y : D} (f : X ⟶ Y) :
    (T.toMonad S).map f = T.map (𝟙 S) (𝟙 S) f := by rfl

@[simp]
lemma ParametrizedMonad.toMonad_η_app (T : ParametrizedMonad C D) (S : C) (X : D) :
    (T.toMonad S).η.app X = T.η S X := by rfl

@[simp]
lemma ParametrizedMonad.toMonad_μ_app (T : ParametrizedMonad C D) (S : C) (X : D) :
    (T.toMonad S).μ.app X = T.μ S S S X := by rfl

/-- Diagonal specialization of a `ParametrizedStrongMonad` at `S : C` yields a
`Monad.LeftStrength` on `T.toMonad S`. -/
def ParametrizedStrongMonad.toLeftStrength [MonoidalCategory D] {T : ParametrizedMonad C D}
    (σ : ParametrizedStrongMonad T) (S : C) : (T.toMonad S).LeftStrength where
  app := fun X Y ↦ σ.str S S X Y
  naturality := fun h k ↦ σ.naturality (𝟙 S) (𝟙 S) h k
  leftUnitor := fun Y ↦ σ.leftUnitor S S Y
  associator := fun X Y Z ↦ σ.associator S S X Y Z
  unit := fun X Y ↦ σ.unit S X Y
  mul := fun X Y ↦ σ.mul S S S X Y

@[simp]
lemma ParametrizedStrongMonad.toLeftStrength_app [MonoidalCategory D] {T : ParametrizedMonad C D}
    (σ : ParametrizedStrongMonad T) (S : C) (X Y : D) :
    (σ.toLeftStrength S).app X Y = σ.str S S X Y := by rfl

/-- Constant-in-parameters lifting of an ordinary monad `M : Monad D` to a
`ParametrizedMonad C D`. -/
@[expose] def Monad.toParametrizedMonad (C : Type u₁) [Category.{v₁} C] (M : Monad D) :
    ParametrizedMonad C D where
  toFunctor :=
    { obj := fun p ↦ M.obj p.2.2
      map := fun f ↦ M.map f.2.2
      map_id := fun _ ↦ M.toFunctor.map_id _
      map_comp := fun f g ↦ M.toFunctor.map_comp f.2.2 g.2.2 }
  η := fun _ X ↦ M.η.app X
  η_naturality := fun f ↦ M.η.naturality f
  η_dinaturality := fun _ _ ↦ rfl
  μ := fun _ _ _ X ↦ M.μ.app X
  μ_naturality_fst := fun _ X ↦ by
    change M.map (𝟙 _) ≫ M.μ.app X = M.μ.app X ≫ M.map (𝟙 _)
    simp only [M.toFunctor.map_id, Category.id_comp, Category.comp_id]
  μ_naturality_snd := fun _ X ↦ by
    change M.map (M.map (𝟙 _)) ≫ M.μ.app X = M.μ.app X ≫ M.map (𝟙 _)
    simp only [M.toFunctor.map_id, Category.id_comp, Category.comp_id]
  μ_naturality_obj := fun k ↦ M.μ.naturality k
  μ_dinaturality := fun _ X ↦ by
    change M.map (𝟙 _) ≫ M.μ.app X = M.map (M.map (𝟙 _)) ≫ M.μ.app X
    simp only [M.toFunctor.map_id]
  left_unit := fun _ _ X ↦ M.left_unit X
  right_unit := fun _ _ X ↦ M.right_unit X
  assoc := fun _ _ _ _ X ↦ (M.assoc X).symm

@[simp]
lemma Monad.toParametrizedMonad_obj (C : Type u₁) [Category.{v₁} C] (M : Monad D)
    (S₁ S₂ : C) (X : D) :
    (M.toParametrizedMonad C).obj S₁ S₂ X = M.obj X := by rfl

@[simp]
lemma Monad.toParametrizedMonad_map (C : Type u₁) [Category.{v₁} C] (M : Monad D)
    {S₁ S₁' S₂ S₂' : C} {X Y : D} (f : S₁' ⟶ S₁) (g : S₂ ⟶ S₂') (h : X ⟶ Y) :
    (M.toParametrizedMonad C).map f g h = M.map h := by rfl

@[simp]
lemma Monad.toParametrizedMonad_η (C : Type u₁) [Category.{v₁} C] (M : Monad D)
    (S : C) (X : D) :
    (M.toParametrizedMonad C).η S X = M.η.app X := by rfl

@[simp]
lemma Monad.toParametrizedMonad_μ (C : Type u₁) [Category.{v₁} C] (M : Monad D)
    (S₁ S₂ S₃ : C) (X : D) :
    (M.toParametrizedMonad C).μ S₁ S₂ S₃ X = M.μ.app X := by rfl

/-- Constant-in-parameters lifting of a `Monad.LeftStrength` to a
`ParametrizedStrongMonad` on `M.toParametrizedMonad C`. -/
def Monad.LeftStrength.toParametrizedStrongMonad (C : Type u₁) [Category.{v₁} C]
    [MonoidalCategory D] {M : Monad D} (σ : M.LeftStrength) :
    ParametrizedStrongMonad (M.toParametrizedMonad C) where
  str := fun _ _ X Y ↦ σ.app X Y
  naturality := fun _ _ h k ↦ σ.naturality h k
  leftUnitor := fun _ _ Y ↦ σ.leftUnitor Y
  associator := fun _ _ X Y Z ↦ σ.associator X Y Z
  unit := fun _ X Y ↦ σ.unit X Y
  mul := fun _ _ _ X Y ↦ σ.mul X Y

@[simp]
lemma Monad.LeftStrength.toParametrizedStrongMonad_str (C : Type u₁) [Category.{v₁} C]
    [MonoidalCategory D] {M : Monad D} (σ : M.LeftStrength) (S₁ S₂ : C) (X Y : D) :
    (σ.toParametrizedStrongMonad C).str S₁ S₂ X Y = σ.app X Y := by rfl

/-- Restricting the constant lifting `M.toParametrizedMonad C` to any diagonal parameter `S : C`
recovers `M` strictly. -/
theorem Monad.toParametrizedMonad_toMonad_eq (C : Type u₁) [Category.{v₁} C]
    (M : Monad D) (S : C) :
    (M.toParametrizedMonad C).toMonad S = M := by
  cases M
  rfl

/-- Canonical monad isomorphism `(M.toParametrizedMonad C).toMonad S ≅ M` for any `S : C`. -/
def Monad.toParametrizedMonadToMonadIso (C : Type u₁) [Category.{v₁} C]
    (M : Monad D) (S : C) :
    (M.toParametrizedMonad C).toMonad S ≅ M :=
  eqToIso (M.toParametrizedMonad_toMonad_eq C S)

/-- Componentwise recovery of `σ.app X Y` from
`(σ.toParametrizedStrongMonad C).toLeftStrength S`. -/
theorem Monad.LeftStrength.toParametrizedStrongMonad_toLeftStrength_app (C : Type u₁)
    [Category.{v₁} C] [MonoidalCategory D] {M : Monad D} (σ : M.LeftStrength)
    (S : C) (X Y : D) :
    ((σ.toParametrizedStrongMonad C).toLeftStrength S).app X Y = σ.app X Y := by rfl

end Bridges

section ParametrizedState

/-- Underlying trifunctor `(S₁, S₂, X) ↦ S₁ → S₂ × X` for the parameterised state monad. -/
@[expose] def paramStateFunctor : (Type u)ᵒᵖ × Type u × Type u ⥤ Type u where
  obj p := p.1.unop → p.2.1 × p.2.2
  map f := ↾fun ψ a ↦ (f.2.1 (ψ (f.1.unop a)).1, f.2.2 (ψ (f.1.unop a)).2)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Atkey's parameterised state monad on `Type u` (`obj S₁ S₂ X = S₁ → S₂ × X`). -/
@[expose] def paramStateMonad : ParametrizedMonad (Type u) (Type u) where
  toFunctor := paramStateFunctor.{u}
  η _ _ := ↾fun x s ↦ (s, x)
  η_naturality _ := rfl
  η_dinaturality _ _ := rfl
  μ _ _ _ _ := ↾fun ψ s₁ ↦ (ψ s₁).2 (ψ s₁).1
  μ_naturality_fst _ _ := rfl
  μ_naturality_snd _ _ := rfl
  μ_naturality_obj _ := rfl
  μ_dinaturality _ _ := rfl
  left_unit _ _ _ := rfl
  right_unit _ _ _ := rfl
  assoc _ _ _ _ _ := rfl

@[simp, grind =]
lemma paramStateMonad_obj (S₁ S₂ X : Type u) :
    paramStateMonad.obj S₁ S₂ X = (S₁ → S₂ × X) := by rfl

@[simp, grind =]
lemma paramStateMonad_map_apply {S₁ S₁' S₂ S₂' X Y : Type u}
    (f : S₁' ⟶ S₁) (g : S₂ ⟶ S₂') (h : X ⟶ Y) (ψ : S₁ → S₂ × X) (s : S₁') :
    (dsimp% paramStateMonad.map f g h ψ) s = (g (ψ (f s)).1, h (ψ (f s)).2) := by rfl

@[simp, grind =]
lemma paramStateMonad_η_apply (S X : Type u) (x : X) (s : S) :
    (dsimp% paramStateMonad.η S X x) s = (s, x) := by rfl

@[simp, grind =]
lemma paramStateMonad_μ_apply (S₁ S₂ S₃ X : Type u)
    (ψ : S₁ → S₂ × (S₂ → S₃ × X)) (s : S₁) :
    (dsimp% paramStateMonad.μ S₁ S₂ S₃ X ψ) s = (ψ s).2 (ψ s).1 := by rfl

/-- Canonical left tensorial strength on `paramStateMonad`. -/
def paramStateStrongMonad : ParametrizedStrongMonad paramStateMonad.{u} where
  str _ _ _ _ := ↾fun p a ↦ ((p.2 a).1, (p.1, (p.2 a).2))
  naturality _ _ _ _ := rfl
  leftUnitor _ _ _ := rfl
  associator _ _ _ _ _ := rfl
  unit _ _ _ := rfl
  mul _ _ _ _ _ := rfl

@[simp, grind =]
lemma paramStateStrongMonad_str_apply (S₁ S₂ X Y : Type u)
    (x : X) (ψ : S₁ → S₂ × Y) (a : S₁) :
    (dsimp% paramStateStrongMonad.str S₁ S₂ X Y (x, ψ)) a = ((ψ a).1, (x, (ψ a).2)) := by rfl

end ParametrizedState

section ParametrizedCont

/-- Atkey's parameterised continuation monad over `(Type u)ᵒᵖ`, with
`obj (op R₁) R₂ X = (X → R₂.unop) → R₁.unop`. -/
@[expose] def paramContMonad : ParametrizedMonad (Type u)ᵒᵖ (Type u) where
  toFunctor :=
    { obj := fun p ↦ (p.2.2 → p.2.1.unop) → p.1.unop.unop
      map := fun f ↦ ↾fun κ k ↦ f.1.unop.unop (κ fun x ↦ f.2.1.unop (k (f.2.2 x)))
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  η _ _ := ↾fun x k ↦ k x
  η_naturality _ := rfl
  η_dinaturality _ _ := rfl
  μ _ _ _ _ := ↾fun Φ k ↦ Φ fun c ↦ c k
  μ_naturality_fst _ _ := rfl
  μ_naturality_snd _ _ := rfl
  μ_naturality_obj _ := rfl
  μ_dinaturality _ _ := rfl
  left_unit _ _ _ := rfl
  right_unit _ _ _ := rfl
  assoc _ _ _ _ _ := rfl

@[simp, grind =]
lemma paramContMonad_obj (R₁ R₂ : (Type u)ᵒᵖ) (X : Type u) :
    paramContMonad.obj R₁ R₂ X = ((X → R₂.unop) → R₁.unop) := by rfl

@[simp, grind =]
lemma paramContMonad_map_apply {R₁ R₁' R₂ R₂' : (Type u)ᵒᵖ} {X Y : Type u}
    (f : R₁' ⟶ R₁) (g : R₂ ⟶ R₂') (h : X ⟶ Y)
    (κ : (X → R₂.unop) → R₁.unop) (k : Y → R₂'.unop) :
    (dsimp% paramContMonad.map f g h κ) k = f.unop (κ fun x ↦ g.unop (k (h x))) := by rfl

@[simp, grind =]
lemma paramContMonad_η_apply (R : (Type u)ᵒᵖ) (X : Type u) (x : X) (k : X → R.unop) :
    (dsimp% paramContMonad.η R X x) k = k x := by rfl

@[simp, grind =]
lemma paramContMonad_μ_apply (R₁ R₂ R₃ : (Type u)ᵒᵖ) (X : Type u)
    (Φ : (((X → R₃.unop) → R₂.unop) → R₂.unop) → R₁.unop) (k : X → R₃.unop) :
    (dsimp% paramContMonad.μ R₁ R₂ R₃ X Φ) k = Φ fun c ↦ c k := by rfl

/-- Canonical left tensorial strength on `paramContMonad`. -/
def paramContStrongMonad : ParametrizedStrongMonad paramContMonad.{u} where
  str _ _ _ _ := ↾fun p k ↦ p.2 fun y ↦ k (p.1, y)
  naturality _ _ _ _ := rfl
  leftUnitor _ _ _ := rfl
  associator _ _ _ _ _ := rfl
  unit _ _ _ := rfl
  mul _ _ _ _ _ := rfl

@[simp, grind =]
lemma paramContStrongMonad_str_apply (R₁ R₂ : (Type u)ᵒᵖ) (X Y : Type u)
    (x : X) (κ : (Y → R₂.unop) → R₁.unop) (k : X × Y → R₂.unop) :
    (dsimp% paramContStrongMonad.str R₁ R₂ X Y (x, κ)) k = κ fun y ↦ k (x, y) := by rfl

end ParametrizedCont

section ParametrizedIO

/-- Free interactive input/output tree with input alphabet `I`, output alphabet `O`, and return
values in `X`. -/
inductive ParamIO (I O X : Type u) : Type u where
  /-- Pure computation returning `x : X`. -/
  | ret (x : X) : ParamIO I O X
  /-- Read an input `i : I` and continue with `k i`. -/
  | input (k : I → ParamIO I O X) : ParamIO I O X
  /-- Emit an output `o : O` and continue with `t`. -/
  | output (o : O) (t : ParamIO I O X) : ParamIO I O X

namespace ParamIO

/-- Functorial action on `ParamIO`, contravariant in `I` and covariant in `O` and `X`. -/
@[expose] def map {I I' O O' X Y : Type u} (f : I' → I) (g : O → O') (h : X → Y) :
    ParamIO I O X → ParamIO I' O' Y
  | .ret x => .ret (h x)
  | .input k => .input fun i' ↦ map f g h (k (f i'))
  | .output o t => .output (g o) (map f g h t)

@[simp]
lemma map_ret {I I' O O' X Y : Type u} (f : I' → I) (g : O → O') (h : X → Y) (x : X) :
    map f g h (.ret x) = .ret (h x) := rfl

@[simp]
lemma map_input {I I' O O' X Y : Type u} (f : I' → I) (g : O → O') (h : X → Y)
    (k : I → ParamIO I O X) :
    map f g h (.input k) = .input fun i' ↦ map f g h (k (f i')) := rfl

@[simp]
lemma map_output {I I' O O' X Y : Type u} (f : I' → I) (g : O → O') (h : X → Y)
    (o : O) (t : ParamIO I O X) :
    map f g h (.output o t) = .output (g o) (map f g h t) := rfl

@[simp]
lemma map_id {I O X : Type u} (t : ParamIO I O X) :
    map _root_.id _root_.id _root_.id t = t := by
  induction t with
  | ret _ => rfl
  | input k ih => simp only [map_input, ih]; rfl
  | output o t ih => simp only [map_output, ih]; rfl

private lemma map_id_prod {I O A B : Type u} (t : ParamIO I O (A × B)) :
    map _root_.id _root_.id (fun p ↦ (p.1, p.2)) t = t :=
  map_id t

lemma map_comp {I I' I'' O O' O'' X Y Z : Type u}
    (f : I' → I) (f' : I'' → I') (g : O → O') (g' : O' → O'') (h : X → Y) (h' : Y → Z)
    (t : ParamIO I O X) :
    map f' g' h' (map f g h t) = map (f ∘ f') (g' ∘ g) (h' ∘ h) t := by
  induction t with
  | ret _ => rfl
  | input k ih => simp only [map_input, ih]; rfl
  | output o t ih => simp only [map_output, ih]; rfl

/-- Monadic substitution (`bind`) on `ParamIO I O`. -/
@[expose] def subst {I O X Y : Type u} : ParamIO I O X → (X → ParamIO I O Y) → ParamIO I O Y
  | .ret x, k => k x
  | .input f, k => .input fun i ↦ subst (f i) k
  | .output o t, k => .output o (subst t k)

@[simp]
lemma subst_ret {I O X Y : Type u} (x : X) (k : X → ParamIO I O Y) :
    subst (.ret x) k = k x := rfl

@[simp]
lemma subst_input {I O X Y : Type u} (f : I → ParamIO I O X) (k : X → ParamIO I O Y) :
    subst (.input f) k = .input fun i ↦ subst (f i) k := rfl

@[simp]
lemma subst_output {I O X Y : Type u} (o : O) (t : ParamIO I O X) (k : X → ParamIO I O Y) :
    subst (.output o t) k = .output o (subst t k) := rfl

@[simp]
lemma subst_ret_right {I O X : Type u} (t : ParamIO I O X) :
    subst t .ret = t := by
  induction t with
  | ret _ => rfl
  | input f ih => simp only [subst_input, ih]
  | output o t ih => simp only [subst_output, ih]

lemma subst_assoc {I O X Y Z : Type u}
    (t : ParamIO I O X) (k₁ : X → ParamIO I O Y) (k₂ : Y → ParamIO I O Z) :
    subst (subst t k₁) k₂ = subst t fun x ↦ subst (k₁ x) k₂ := by
  induction t with
  | ret _ => rfl
  | input f ih => simp only [subst_input, ih]
  | output o t ih => simp only [subst_output, ih]

lemma map_subst {I O X Y Z : Type u}
    (h : Y → Z) (t : ParamIO I O X) (k : X → ParamIO I O Y) :
    map _root_.id _root_.id h (subst t k) = subst t fun x ↦ map _root_.id _root_.id h (k x) := by
  induction t with
  | ret _ => rfl
  | input f ih => simp only [subst_input, map_input, ih]; rfl
  | output o t ih => simp only [subst_output, map_output, ih]; rfl

lemma subst_map {I O X Y Z : Type u}
    (h : X → Y) (t : ParamIO I O X) (k : Y → ParamIO I O Z) :
    subst (map _root_.id _root_.id h t) k = subst t (k ∘ h) := by
  induction t with
  | ret _ => rfl
  | input f ih => simp only [map_input, subst_input, ih]; rfl
  | output o t ih => simp only [map_output, subst_output, ih]; rfl

end ParamIO

/-- Ordinary monad `ioMonad I O` on `Type u` for fixed input/output alphabets `I, O`. -/
@[expose] def ioMonad (I O : Type u) : Monad (Type u) where
  toFunctor :=
    { obj := fun X ↦ ParamIO I O X
      map := fun f ↦ ↾(ParamIO.map _root_.id _root_.id (fun x ↦ f x))
      map_id := fun _ ↦ ConcreteCategory.hom_ext _ _ fun t ↦ by
        simp only [TypeCat.ofHom_apply, types_id_apply]
        exact ParamIO.map_id t
      map_comp := fun f g ↦ ConcreteCategory.hom_ext _ _ fun t ↦ by
        simp only [TypeCat.ofHom_apply, types_comp_apply]
        exact (ParamIO.map_comp _root_.id _root_.id _root_.id _root_.id
          (fun x ↦ f x) (fun y ↦ g y) t).symm }
  η :=
    { app := fun _ ↦ ↾ParamIO.ret
      naturality := fun _ _ _ ↦ rfl }
  μ :=
    { app := fun _ ↦ ↾fun t ↦ ParamIO.subst t _root_.id
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun t ↦ by
        simp only [Functor.comp_obj, Functor.comp_map, types_comp_apply, TypeCat.ofHom_apply,
          ParamIO.subst_map, ParamIO.map_subst]
        rfl }
  assoc := fun _ ↦ ConcreteCategory.hom_ext _ _ fun t ↦ by
    simp only [Functor.comp_obj, types_comp_apply, TypeCat.ofHom_apply, ParamIO.subst_map,
      ParamIO.subst_assoc]
    rfl
  left_unit := fun _ ↦ rfl
  right_unit := fun _ ↦ ConcreteCategory.hom_ext _ _ fun t ↦ by
    simp only [types_comp_apply, TypeCat.ofHom_apply, ParamIO.subst_map]
    exact ParamIO.subst_ret_right t

@[simp, grind =]
lemma ioMonad_obj (I O X : Type u) : (ioMonad I O).obj X = ParamIO I O X := by rfl

@[simp, grind =]
lemma ioMonad_map_apply (I O : Type u) {X Y : Type u} (f : X ⟶ Y) (t : ParamIO I O X) :
    (dsimp% (ioMonad I O).map f t) = ParamIO.map _root_.id _root_.id (fun x ↦ f x) t := by rfl

@[simp, grind =]
lemma ioMonad_η_apply (I O X : Type u) (x : X) :
    (dsimp% (ioMonad I O).η.app X x) = ParamIO.ret x := by rfl

@[simp, grind =]
lemma ioMonad_μ_apply (I O X : Type u) (t : ParamIO I O (ParamIO I O X)) :
    (dsimp% (ioMonad I O).μ.app X t) = ParamIO.subst t _root_.id := by rfl

/-- Parameterised state-and-I/O monad `obj S₁ S₂ X = S₁ → ParamIO I O (S₂ × X)` on `Type u`. -/
@[expose] def paramIOMonad (I O : Type u) : ParametrizedMonad (Type u) (Type u) where
  toFunctor :=
    { obj := fun p ↦ p.1.unop → ParamIO I O (p.2.1 × p.2.2)
      map := fun f ↦ ↾fun ψ s ↦
        ParamIO.map _root_.id _root_.id (fun p ↦ (f.2.1 p.1, f.2.2 p.2)) (ψ (f.1.unop s))
      map_id := fun _ ↦ ConcreteCategory.hom_ext _ _ fun ψ ↦ funext fun s ↦ by
        simp only [TypeCat.ofHom_apply, types_id_apply]
        exact ParamIO.map_id (ψ s)
      map_comp := fun f g ↦ ConcreteCategory.hom_ext _ _ fun ψ ↦ funext fun s ↦ by
        simp only [types_comp_apply, TypeCat.ofHom_apply, unop_comp, prod_comp]
        rw [ParamIO.map_comp]
        rfl }
  η := fun _ _ ↦ ↾fun x s ↦ ParamIO.ret (s, x)
  η_naturality := fun _ ↦ rfl
  η_dinaturality := fun _ _ ↦ rfl
  μ := fun _ _ _ _ ↦ ↾fun ψ s₁ ↦ (ψ s₁).subst fun p ↦ p.2 p.1
  μ_naturality_fst := fun _ _ ↦ ConcreteCategory.hom_ext _ _ fun ψ ↦ funext fun s₁ ↦ by
    simp only [types_comp_apply, TypeCat.ofHom_apply, types_id_apply, ParamIO.map_id_prod]
  μ_naturality_snd := fun _ _ ↦ ConcreteCategory.hom_ext _ _ fun ψ ↦ funext fun s₁ ↦ by
    simp only [types_comp_apply, TypeCat.ofHom_apply, types_id_apply, Quiver.Hom.unop_op,
      ParamIO.subst_map, ParamIO.map_subst]
    rfl
  μ_naturality_obj := fun _ ↦ ConcreteCategory.hom_ext _ _ fun ψ ↦ funext fun s₁ ↦ by
    simp only [types_comp_apply, TypeCat.ofHom_apply, types_id_apply, Quiver.Hom.unop_op,
      ParamIO.subst_map, ParamIO.map_subst]
    rfl
  μ_dinaturality := fun _ _ ↦ ConcreteCategory.hom_ext _ _ fun ψ ↦ funext fun s₁ ↦ by
    simp only [types_comp_apply, TypeCat.ofHom_apply, types_id_apply, Quiver.Hom.unop_op,
      ParamIO.subst_map, ParamIO.map_id_prod]
    rfl
  left_unit := fun _ _ _ ↦ rfl
  right_unit := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun ψ ↦ funext fun s₁ ↦ by
    simp only [types_comp_apply, TypeCat.ofHom_apply, types_id_apply, Quiver.Hom.unop_op,
      ParamIO.subst_map]
    exact ParamIO.subst_ret_right (ψ s₁)
  assoc := fun _ _ _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun ψ ↦ funext fun s₁ ↦ by
    simp only [types_comp_apply, TypeCat.ofHom_apply, types_id_apply, Quiver.Hom.unop_op,
      ParamIO.subst_map, ParamIO.subst_assoc]
    rfl

@[simp, grind =]
lemma paramIOMonad_obj (I O S₁ S₂ X : Type u) :
    (paramIOMonad I O).obj S₁ S₂ X = (S₁ → ParamIO I O (S₂ × X)) := by rfl

@[simp, grind =]
lemma paramIOMonad_map_apply (I O : Type u) {S₁ S₁' S₂ S₂' X Y : Type u}
    (f : S₁' ⟶ S₁) (g : S₂ ⟶ S₂') (h : X ⟶ Y)
    (ψ : S₁ → ParamIO I O (S₂ × X)) (s : S₁') :
    (dsimp% (paramIOMonad I O).map f g h ψ) s =
      ParamIO.map _root_.id _root_.id (fun p ↦ (g p.1, h p.2)) (ψ (f s)) := by rfl

@[simp, grind =]
lemma paramIOMonad_η_apply (I O S X : Type u) (x : X) (s : S) :
    (dsimp% (paramIOMonad I O).η S X x) s = ParamIO.ret (s, x) := by rfl

@[simp, grind =]
lemma paramIOMonad_μ_apply (I O S₁ S₂ S₃ X : Type u)
    (ψ : S₁ → ParamIO I O (S₂ × (S₂ → ParamIO I O (S₃ × X)))) (s : S₁) :
    (dsimp% (paramIOMonad I O).μ S₁ S₂ S₃ X ψ) s = (ψ s).subst fun p ↦ p.2 p.1 := by rfl

private def paramIOStr {I O S₁ S₂ X Y : Type u}
    (p : X ⊗ (paramIOMonad I O).obj S₁ S₂ Y) :
    (paramIOMonad I O).obj S₁ S₂ (X ⊗ Y) :=
  fun a ↦ ParamIO.map _root_.id _root_.id (fun q ↦ (q.1, (p.1, q.2))) ((p.2 : S₁ → _) a)

/-- Canonical left tensorial strength on `paramIOMonad I O`. -/
def paramIOStrongMonad (I O : Type u) : ParametrizedStrongMonad (paramIOMonad I O) where
  str _ _ _ _ := ↾paramIOStr
  naturality f g h k := ConcreteCategory.hom_ext _ _ fun (x, ψ) ↦ funext fun a ↦ by
    let ψ' : _ → ParamIO I O (_ × _) := ψ
    change ParamIO.map _root_.id _root_.id (fun q ↦ (q.1, (h x, q.2)))
        (ParamIO.map _root_.id _root_.id (fun p ↦ (g p.1, k p.2)) (ψ' (f a))) =
      ParamIO.map _root_.id _root_.id (fun p ↦ (g p.1, (h p.2.1, k p.2.2)))
        (ParamIO.map _root_.id _root_.id (fun q ↦ (q.1, (x, q.2))) (ψ' (f a)))
    rw [ParamIO.map_comp, ParamIO.map_comp]
    rfl
  leftUnitor S₁ S₂ Y := ConcreteCategory.hom_ext _ _ fun (_, ψ) ↦ funext fun a ↦ by
    let ψ' : S₁ → ParamIO I O (S₂ × Y) := ψ
    change ParamIO.map _root_.id _root_.id (fun p ↦ (p.1, p.2.2))
        (ParamIO.map _root_.id _root_.id (fun q ↦ (q.1, (PUnit.unit, q.2))) (ψ' a)) =
      ψ' a
    rw [ParamIO.map_comp]
    exact ParamIO.map_id (ψ' a)
  associator S₁ S₂ X Y Z := ConcreteCategory.hom_ext _ _ fun (x, y, ψ) ↦ funext fun a ↦ by
    let ψ' : S₁ → ParamIO I O (S₂ × Z) := ψ
    change ParamIO.map _root_.id _root_.id (fun p ↦ (p.1, ((p.2.1, p.2.2.1), p.2.2.2)))
        (ParamIO.map _root_.id _root_.id (fun q ↦ (q.1, (x, q.2)))
          (ParamIO.map _root_.id _root_.id (fun q ↦ (q.1, (y, q.2))) (ψ' a))) =
      ParamIO.map _root_.id _root_.id (fun q ↦ (q.1, ((x, y), q.2))) (ψ' a)
    rw [ParamIO.map_comp, ParamIO.map_comp]
    rfl
  unit _ _ _ := rfl
  mul S₁ S₂ S₃ X Y := ConcreteCategory.hom_ext _ _ fun (x, ψ) ↦ funext fun a ↦ by
    let ψ' : S₁ → ParamIO I O (S₂ × (S₂ → ParamIO I O (S₃ × Y))) := ψ
    change ParamIO.map _root_.id _root_.id (fun q ↦ (q.1, (x, q.2)))
        ((ψ' a).subst fun p ↦ p.2 p.1) =
      (ParamIO.map _root_.id _root_.id
          (fun (p : S₂ × (X × (S₂ → ParamIO I O (S₃ × Y)))) ↦
            (p.1, fun s ↦ ParamIO.map _root_.id _root_.id
              (fun (q : S₃ × Y) ↦ (q.1, (p.2.1, q.2))) (p.2.2 s)))
          (ParamIO.map _root_.id _root_.id (fun q ↦ (q.1, (x, q.2))) (ψ' a))).subst
        (fun p ↦ p.2 p.1)
    rw [ParamIO.map_subst, ParamIO.subst_map, ParamIO.subst_map]
    rfl

@[simp, grind =]
lemma paramIOStrongMonad_str_apply (I O S₁ S₂ X Y : Type u)
    (x : X) (ψ : S₁ → ParamIO I O (S₂ × Y)) (a : S₁) :
    (dsimp% (paramIOStrongMonad I O).str S₁ S₂ X Y (x, ψ)) a =
      ParamIO.map _root_.id _root_.id (fun q ↦ (q.1, (x, q.2))) (ψ a) := by rfl

end ParametrizedIO

section ParametrizedAction

/-- Hom-action parameterised monad on `Type u` associated to any `u`-locally small category `P`:
`obj A B X = (A ⟶ B) × X`. -/
@[expose] def paramActionMonad (P : Type u₁) [Category.{u} P] :
    ParametrizedMonad P (Type u) where
  toFunctor :=
    { obj := fun p ↦ (p.1.unop ⟶ p.2.1) × p.2.2
      map := fun f ↦ ↾fun p ↦ (f.1.unop ≫ p.1 ≫ f.2.1, f.2.2 p.2)
      map_id := fun _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
        simp only [TypeCat.ofHom_apply, types_id_apply]
        change ((𝟙 _).unop ≫ p.1 ≫ 𝟙 _, p.2) = p
        simp only [unop_id, Category.id_comp, Category.comp_id]
      map_comp := fun f g ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
        simp only [types_comp_apply, TypeCat.ofHom_apply, unop_comp, prod_comp, Category.assoc] }
  η := fun A _ ↦ ↾fun x ↦ (𝟙 A, x)
  η_naturality := fun f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    simp only [types_comp_apply, TypeCat.ofHom_apply, Quiver.Hom.unop_op, Category.id_comp]
  η_dinaturality := fun s _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    simp only [types_comp_apply, TypeCat.ofHom_apply, Quiver.Hom.unop_op, Category.id_comp,
      Category.comp_id]
  μ := fun _ _ _ _ ↦ ↾fun p ↦ (p.1 ≫ p.2.1, p.2.2)
  μ_naturality_fst := fun f _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
    simp only [types_comp_apply, TypeCat.ofHom_apply, Category.comp_id, Category.assoc]
    rfl
  μ_naturality_snd := fun h _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
    simp only [types_comp_apply, TypeCat.ofHom_apply, Quiver.Hom.unop_op, Category.id_comp,
      Category.comp_id, Category.assoc]
  μ_naturality_obj := fun k ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
    simp only [types_comp_apply, TypeCat.ofHom_apply, Quiver.Hom.unop_op, Category.id_comp,
      Category.comp_id]
  μ_dinaturality := fun g _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
    simp only [types_comp_apply, TypeCat.ofHom_apply, types_id_apply, Quiver.Hom.unop_op,
      Category.id_comp, Category.comp_id, Category.assoc]
  left_unit := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
    simp only [types_comp_apply, TypeCat.ofHom_apply, types_id_apply, Category.id_comp]
  right_unit := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
    simp only [types_comp_apply, TypeCat.ofHom_apply, types_id_apply, Quiver.Hom.unop_op,
      Category.id_comp, Category.comp_id]
  assoc := fun _ _ _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
    simp only [types_comp_apply, TypeCat.ofHom_apply, Quiver.Hom.unop_op, Category.id_comp,
      Category.comp_id, Category.assoc]

@[simp, grind =]
lemma paramActionMonad_obj {P : Type u₁} [Category.{u} P] (A B : P) (X : Type u) :
    (paramActionMonad P).obj A B X = ((A ⟶ B) × X) := by rfl

@[simp, grind =]
lemma paramActionMonad_map_apply {P : Type u₁} [Category.{u} P]
    {A A' B B' : P} {X Y : Type u} (f : A' ⟶ A) (g : B ⟶ B') (h : X ⟶ Y)
    (p : (A ⟶ B) × X) :
    (dsimp% (paramActionMonad P).map f g h p) = (f ≫ p.1 ≫ g, h p.2) := by rfl

@[simp, grind =]
lemma paramActionMonad_η_apply {P : Type u₁} [Category.{u} P] (A : P) (X : Type u) (x : X) :
    (dsimp% (paramActionMonad P).η A X x) = (𝟙 A, x) := by rfl

@[simp, grind =]
lemma paramActionMonad_μ_apply {P : Type u₁} [Category.{u} P] (A B C : P) (X : Type u)
    (p : (A ⟶ B) × ((B ⟶ C) × X)) :
    (dsimp% (paramActionMonad P).μ A B C X p) = (p.1 ≫ p.2.1, p.2.2) := by rfl

private def paramActionStr {P : Type u₁} [Category.{u} P] {A B : P} {X Y : Type u}
    (p : X ⊗ (paramActionMonad P).obj A B Y) :
    (paramActionMonad P).obj A B (X ⊗ Y) :=
  let q : (A ⟶ B) × Y := p.2
  (q.1, (p.1, q.2))

/-- Canonical left tensorial strength on `paramActionMonad P`. -/
def paramActionStrongMonad (P : Type u₁) [Category.{u} P] :
    ParametrizedStrongMonad (paramActionMonad.{u} P) where
  str _ _ _ _ := ↾paramActionStr
  naturality _ _ _ _ := rfl
  leftUnitor _ _ _ := ConcreteCategory.hom_ext _ _ fun (_, p) ↦ by
    let p' : (_ ⟶ _) × _ := p
    change (𝟙 _ ≫ p'.1 ≫ 𝟙 _, p'.2) = p'
    simp only [Category.id_comp, Category.comp_id]
  associator _ _ _ _ _ := ConcreteCategory.hom_ext _ _ fun (x, y, p) ↦ by
    let p' : (_ ⟶ _) × _ := p
    change (𝟙 _ ≫ p'.1 ≫ 𝟙 _, ((x, y), p'.2)) = (p'.1, ((x, y), p'.2))
    simp only [Category.id_comp, Category.comp_id]
  unit _ _ _ := rfl
  mul _ _ _ _ _ := ConcreteCategory.hom_ext _ _ fun (x, p) ↦ by
    let p' : (_ ⟶ _) × ((_ ⟶ _) × _) := p
    change (p'.1 ≫ p'.2.1, (x, p'.2.2)) = ((𝟙 _ ≫ p'.1 ≫ 𝟙 _) ≫ p'.2.1, (x, p'.2.2))
    simp only [Category.id_comp, Category.comp_id]

@[simp, grind =]
lemma paramActionStrongMonad_str_apply {P : Type u₁} [Category.{u} P]
    (A B : P) (X Y : Type u) (x : X) (p : (A ⟶ B) × Y) :
    (dsimp% (paramActionStrongMonad P).str A B X Y (x, p)) = (p.1, (x, p.2)) := by rfl

end ParametrizedAction

section NonVacuityAndObstructions

/-- `paramStateMonad.{u}` is non-degenerate at `ULift.{u} Bool`: unit followed by multiplication
preserves distinct computations `fun _ ↦ (ULift.up true, ULift.up false)` and
`fun _ ↦ (ULift.up false, ULift.up true)`. -/
theorem paramStateMonad_nondegenerate :
    ∃ ψ₁ ψ₂ : paramStateMonad.{u}.obj (ULift.{u} Bool) (ULift.{u} Bool) (ULift.{u} Bool),
      ψ₁ ≠ ψ₂ ∧
        paramStateMonad.μ (ULift.{u} Bool) (ULift.{u} Bool) (ULift.{u} Bool) (ULift.{u} Bool)
            (paramStateMonad.η (ULift.{u} Bool) _ ψ₁) ≠
          paramStateMonad.μ (ULift.{u} Bool) (ULift.{u} Bool) (ULift.{u} Bool) (ULift.{u} Bool)
            (paramStateMonad.η (ULift.{u} Bool) _ ψ₂) := by
  refine ⟨fun _ ↦ (ULift.up true, ULift.up false),
    fun _ ↦ (ULift.up false, ULift.up true), ?_, ?_⟩
  · intro h
    have h0 := congrFun h (ULift.up true)
    exact Bool.noConfusion (congrArg (fun p ↦ p.1.down) h0)
  · intro h
    have h0 : (ULift.up true, ULift.up false) = (ULift.up false, ULift.up true) :=
      congrFun h (ULift.up true)
    exact Bool.noConfusion (congrArg (fun p ↦ p.1.down) h0)

/-- The diagonal state monad `paramStateMonad.{u}.toMonad (ULift.{u} Bool)` equipped with the
right strength induced by `paramStateStrongMonad` is not commutative. -/
theorem not_isCommutative_paramState_toMonad_leftStrength :
    ¬ ((paramStateStrongMonad.{u}.toLeftStrength
        (ULift.{u} Bool)).toRightStrength).IsCommutative := by
  intro hcomm
  let S : Type u := ULift.{u} Bool
  let T : Monad (Type u) := paramStateMonad.{u}.toMonad S
  let ψ₁ : T.obj PUnit := fun _ ↦ (ULift.up true, PUnit.unit)
  let ψ₂ : T.obj PUnit := fun _ ↦ (ULift.up false, PUnit.unit)
  have heq := congrArg (fun f : T.obj PUnit ⊗ T.obj PUnit ⟶ T.obj (PUnit ⊗ PUnit) ↦
    (f (ψ₁, ψ₂) (ULift.up true)).1.down) (hcomm PUnit PUnit)
  change false = true at heq
  exact Bool.noConfusion heq

/-- `paramContMonad.{u}` is non-degenerate at `Opposite.op (ULift.{u} Bool)`: the unit embeddings
of `ULift.up true` and `ULift.up false` are distinct. -/
theorem paramContMonad_nondegenerate :
    paramContMonad.{u}.η (Opposite.op (ULift.{u} Bool)) (ULift.{u} Bool) (ULift.up true) ≠
      paramContMonad.{u}.η (Opposite.op (ULift.{u} Bool)) (ULift.{u} Bool) (ULift.up false) := by
  intro h
  have h0 := congrFun h _root_.id
  exact Bool.noConfusion (congrArg ULift.down h0)

/-- `paramIOMonad.{u}` is non-degenerate at `ULift.{u} Bool`: pure computations and output
computations remain distinct. -/
theorem paramIOMonad_nondegenerate :
    (paramIOMonad.{u} (ULift.{u} Bool) (ULift.{u} Bool)).η (ULift.{u} Bool) (ULift.{u} Bool)
        (ULift.up true) ≠
      (paramIOMonad.{u} (ULift.{u} Bool) (ULift.{u} Bool)).η (ULift.{u} Bool) (ULift.{u} Bool)
        (ULift.up false) ∧
      (fun _ : ULift.{u} Bool ↦
          ParamIO.output (ULift.up true) (ParamIO.ret (ULift.up true, ULift.up false))) ≠
        (paramIOMonad.{u} (ULift.{u} Bool) (ULift.{u} Bool)).η (ULift.{u} Bool) (ULift.{u} Bool)
          (ULift.up false) := by
  constructor
  · intro h
    have h0 := congrFun h (ULift.up true)
    injection h0 with h1
    exact Bool.noConfusion (congrArg (fun p ↦ p.2.down) h1)
  · intro h
    have h0 := congrFun h (ULift.up true)
    cases h0

/-- `paramActionMonad.{u}` is non-degenerate on `Type u` at `ULift.{u} Bool`: `id` and `not`
give distinct morphisms and distinct elements of `(paramActionMonad (Type u)).obj`. -/
theorem paramActionMonad_nondegenerate :
    ∃ x₁ x₂ : (paramActionMonad.{u} (Type u)).obj (ULift.{u} Bool) (ULift.{u} Bool)
        (ULift.{u} Bool),
      x₁ ≠ x₂ ∧
        (paramActionMonad.{u} (Type u)).μ (ULift.{u} Bool) (ULift.{u} Bool) (ULift.{u} Bool)
            (ULift.{u} Bool) (𝟙 (ULift.{u} Bool), x₁) ≠
          (paramActionMonad.{u} (Type u)).μ (ULift.{u} Bool) (ULift.{u} Bool) (ULift.{u} Bool)
            (ULift.{u} Bool) (𝟙 (ULift.{u} Bool), x₂) := by
  refine ⟨(𝟙 (ULift.{u} Bool), ULift.up true),
    (↾(fun b : ULift.{u} Bool ↦ ULift.up (!b.down)), ULift.up true), ?_, ?_⟩
  · intro h
    have h0 : ULift.up true = ULift.up false :=
      congrArg (fun p ↦ p.1 (ULift.up true)) h
    exact Bool.noConfusion (congrArg ULift.down h0)
  · intro h
    change (𝟙 (ULift.{u} Bool) ≫ 𝟙 (ULift.{u} Bool), ULift.up true) =
      (𝟙 (ULift.{u} Bool) ≫ ↾(fun b : ULift.{u} Bool ↦ ULift.up (!b.down)), ULift.up true) at h
    have h0 : ULift.up true = ULift.up false :=
      congrArg (fun p ↦ p.1 (ULift.up true)) h
    exact Bool.noConfusion (congrArg ULift.down h0)

/-- Variance obstruction for the naïve unflipped continuation signature `(X → R₁) → R₂` on
`C = Type u`: no multiplication `μ` can exist in general because at
`(R₁, R₂, R₃, X) = (PEmpty, PUnit, PEmpty, PEmpty)` the domain is inhabited while the codomain is
empty. -/
theorem not_exists_paramContMonad_on_type :
    IsEmpty
      (((((PEmpty.{u + 1} → PUnit.{u + 1}) → PEmpty.{u + 1}) → PEmpty.{u + 1}) → PUnit.{u + 1}) →
        ((PEmpty.{u + 1} → PEmpty.{u + 1}) → PEmpty.{u + 1})) := by
  refine ⟨fun μ ↦ ?_⟩
  have f0 : (((PEmpty.{u + 1} → PUnit.{u + 1}) → PEmpty.{u + 1}) → PEmpty.{u + 1}) →
      PUnit.{u + 1} := fun _ ↦ PUnit.unit
  exact PEmpty.elim (μ f0 (fun e ↦ PEmpty.elim e))

/-- Direct `ParamIO S₁ S₂ X` without state threading cannot admit a parameterised monad
multiplication `ParamIO S₁ S₂ (ParamIO S₂ S₃ X) → ParamIO S₁ S₃ X` in general: at
`(S₁, S₂, S₃, X) = (PUnit, PEmpty, PEmpty, PEmpty)`, the domain is inhabited while the codomain
is empty. -/
theorem not_exists_paramIOMonad_direct :
    IsEmpty
      (ParamIO PUnit.{u + 1} PEmpty.{u + 1}
          (ParamIO PEmpty.{u + 1} PEmpty.{u + 1} PEmpty.{u + 1}) →
        ParamIO PUnit.{u + 1} PEmpty.{u + 1} PEmpty.{u + 1}) := by
  have hempty : ParamIO PUnit.{u + 1} PEmpty.{u + 1} PEmpty.{u + 1} → False := by
    intro t
    induction t with
    | ret x => exact PEmpty.elim x
    | input _ ih => exact ih PUnit.unit
    | output o _ => exact PEmpty.elim o
  refine ⟨fun μ ↦ hempty (μ (.ret (.input PEmpty.elim)))⟩

end NonVacuityAndObstructions

end CategoryTheory
