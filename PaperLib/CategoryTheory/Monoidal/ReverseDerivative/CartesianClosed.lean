/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.ReverseDerivative.Differential
public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian

/-!
# Cartesian Closed Differential Categories and Graded Linear Exponential Comonads

This module develops three foundational categorical structures for higher-order differentiation and
resource-sensitive linear logic, formulated in diagrammatic composition order `≫` over
`CategoryTheory.CartesianLeftAdditiveCategory`, `CategoryTheory.CartesianDifferentialCategory`,
`CategoryTheory.MonoidalClosed`, and `CategoryTheory.SymmetricCategory`. All constructions and
proofs are established under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Cartesian closed left-additive categories**
   (`CategoryTheory.CartesianClosedLeftAdditiveCategory`): a Cartesian left-additive monoidal closed
   category whose currying map `MonoidalClosed.curry : (A ⊗ B ⟶ D) → (B ⟶ (A ⟹ D))` preserves
   addition and zero, together with derived additivity of `MonoidalClosed.uncurry`, evaluation
   `(ihom.ev A).app D`, and `(ihom A).map` (and negation/subtraction under
   `CartesianLeftAdditiveGroupCategory`).
2. **Cartesian closed differential categories**
   (`CategoryTheory.CartesianClosedDifferentialCategory`, following Blute–Cockett–Seely 2009,
   Bucciarelli–Ehrhard–Manzonetto 2010, and Lemay 2020): a Cartesian closed left-additive Cartesian
   differential category satisfying the **D-curry** axiom. We prove the evaluation forms of
   **D-curry**, equivalence with linearity of evaluation in its function argument,
   differential-linearity of `(ihom A).map g` and `(MonoidalClosed.pre f).app D`, and a concrete
   non-vacuity witness on `Discrete PUnit`.
3. **$\mathbb{N}$-graded linear exponential comonads**
   (`CategoryTheory.GradedLinearExponentialComonad`, following Katsumata 2018): a monotone family
   of lax symmetric monoidal endofunctors `D : ℕ → C ⥤ C` on a symmetric monoidal category `C`,
   equipped with a symmetric colax monoidal structure `(w, c)` for `(ℕ, +, 0)`, a colax monoidal
   structure `(ε, δ)` for `(ℕ, *, 1)`, monoidality of the structure maps, and the four Katsumata
   semiring-distributivity axioms, together with derived slice identities and the canonical identity
   instance on any Cartesian symmetric monoidal category.

## Main definitions

* `CategoryTheory.CartesianClosedLeftAdditiveCategory`: Cartesian left-additive monoidal closed
  category whose currying map preserves addition and zero morphisms.
* `CategoryTheory.CartesianClosedDifferentialCategory`: Cartesian closed left-additive Cartesian
  differential category satisfying the **D-curry** axiom `cartDeriv_curry`.
* `CategoryTheory.GradedLinearExponentialComonad`: $\mathbb{N}$-graded linear exponential comonad
  on a symmetric monoidal category.
* `CategoryTheory.GradedLinearExponentialComonad.id`: canonical identity $\mathbb{N}$-graded
  linear exponential comonad on any Cartesian symmetric monoidal category.

## Main results

* `CategoryTheory.CartesianClosedLeftAdditiveCategory.of_uncurry`,
  `CategoryTheory.CartesianClosedLeftAdditiveCategory.of_whiskerLeft_ev`,
  `CategoryTheory.uncurry_add`, `CategoryTheory.uncurry_zero`,
  `CategoryTheory.whiskerLeft_add_ev`, `CategoryTheory.whiskerLeft_zero_ev`,
  `CategoryTheory.lift_add_ev`, `CategoryTheory.lift_zero_ev`, `CategoryTheory.ihom_map_add`,
  `CategoryTheory.ihom_map_zero`: additivity equivalences and evaluation/internal-hom laws.
* `CategoryTheory.curry_neg`, `CategoryTheory.curry_sub`, `CategoryTheory.uncurry_neg`,
  `CategoryTheory.uncurry_sub`, `CategoryTheory.ihom_map_neg`, `CategoryTheory.ihom_map_sub`:
  negation and subtraction preservation under `CartesianLeftAdditiveGroupCategory`.
* `CategoryTheory.uncurry_cartDeriv_curry`, `CategoryTheory.whiskerLeft_cartDeriv_curry_ev`,
  `CategoryTheory.lift_cartDeriv_curry_ev`, `CategoryTheory.cartDeriv_ev_snd_linear`,
  `CategoryTheory.lift_zero_left_cartDeriv_ev`,
  `CategoryTheory.CartesianClosedDifferentialCategory.of_cartDeriv_ev`: evaluation forms of
  **D-curry** and characterization via linearity of evaluation in its second argument.
* `CategoryTheory.cartDeriv_curry_of_isDiffLinear`, `CategoryTheory.IsDiffLinear.curry_snd_comp`,
  `CategoryTheory.IsDiffLinear.ihom_map`, `CategoryTheory.IsDiffLinear.monoidalClosed_pre`,
  `CategoryTheory.exists_cartesianClosedDifferentialCategory`: differential-linearity of currying,
  internal-hom postcomposition, arbitrary precomposition, and `Discrete PUnit` consistency.
* `CategoryTheory.GradedLinearExponentialComonad.leMap_app_refl`,
  `CategoryTheory.GradedLinearExponentialComonad.leMap_app_trans`,
  `CategoryTheory.GradedLinearExponentialComonad.leMap_eq_eqToHom`,
  `CategoryTheory.GradedLinearExponentialComonad.leMap_naturality`,
  `CategoryTheory.GradedLinearExponentialComonad.c_leMap_left`,
  `CategoryTheory.GradedLinearExponentialComonad.c_leMap_right`,
  `CategoryTheory.GradedLinearExponentialComonad.δ_leMap_left`,
  `CategoryTheory.GradedLinearExponentialComonad.δ_leMap_right`,
  `CategoryTheory.GradedLinearExponentialComonad.c_zero_left_counit`,
  `CategoryTheory.GradedLinearExponentialComonad.c_zero_right_counit`,
  `CategoryTheory.GradedLinearExponentialComonad.c_zero_symm`,
  `CategoryTheory.GradedLinearExponentialComonad.δ_one_left_counit`,
  `CategoryTheory.GradedLinearExponentialComonad.δ_one_right_counit`,
  `CategoryTheory.GradedLinearExponentialComonad.δ_one_coassoc`: slice identities, grade-0
  commutative comonoid laws, and grade-1 comonad laws.

## References

* R. F. Blute, J. R. B. Cockett, and R. A. G. Seely, *Cartesian Differential Categories*,
  Theory and Applications of Categories 22(23) (2009), 622–672.
  DOI: `10.70930/tac/y9rglypb`.
* R. F. Blute, J. R. B. Cockett, and R. A. G. Seely, *Cartesian differential storage categories*,
  Theory and Applications of Categories 30 (2015), 620–686.
  DOI: `10.70930/tac/qcuayiui`.
* R. Blute, R. Cockett, J.-S. P. Lemay, and R. A. G. Seely, *Differential Categories Revisited*,
  Applied Categorical Structures 28 (2020), 171–235.
  DOI: `10.1007/s10485-019-09572-y`.
* G. Manzonetto, *What is a categorical model of the differential and the resource
  lambda-calculi?*, Mathematical Structures in Computer Science 22(3) (2012), 451–520.
  DOI: `10.48550/arXiv.1011.2307`.
* T. Ehrhard, *An introduction to differential linear logic: proof-nets, models and
  antiderivatives*, Mathematical Structures in Computer Science 28(7) (2018), 995–1060.
  DOI: `10.1017/S0960129516000372`.
* S. Fujii, S. Katsumata, and P.-A. Melliès, *Towards a Formal Theory of Graded Monads*,
  Foundations of Software Science and Computation Structures (FoSSaCS 2016), Springer, 2016,
  513–530. DOI: `10.1007/978-3-662-49630-5_30`.
* S. Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics,
  Springer-Verlag, 1971. DOI: `10.1007/978-1-4612-9839-7`.
* F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*,
  Cambridge University Press, 1994. DOI: `10.1017/CBO9780511525858`.

## Tags

cartesian closed differential category, left-additive category, D-curry,
graded linear exponential comonad, linear logic
-/

public section

universe v u

namespace CategoryTheory

open MonoidalCategory CartesianMonoidalCategory
open scoped CartesianClosed

/-! ### 1. Cartesian closed left-additive categories -/

/-- A *Cartesian closed left-additive category* is a Cartesian left-additive monoidal closed
category whose currying map `MonoidalClosed.curry : (A ⊗ B ⟶ D) → (B ⟶ (A ⟹ D))` preserves
morphism addition and zero morphisms. -/
class CartesianClosedLeftAdditiveCategory (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory C] [CartesianLeftAdditiveCategory C] [MonoidalClosed C] :
    Prop where
  /-- Currying preserves morphism addition. -/
  curry_add : ∀ {A B D : C} (f g : A ⊗ B ⟶ D),
    MonoidalClosed.curry (f + g) = MonoidalClosed.curry f + MonoidalClosed.curry g
  /-- Currying preserves zero morphisms. -/
  curry_zero : ∀ {A B D : C},
    MonoidalClosed.curry (0 : A ⊗ B ⟶ D) = 0

attribute [simp] CartesianClosedLeftAdditiveCategory.curry_add
attribute [simp] CartesianClosedLeftAdditiveCategory.curry_zero

export CartesianClosedLeftAdditiveCategory (curry_add curry_zero)

private theorem lift_eq_lift_id_whiskerLeft {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] {X A B : C} (a : X ⟶ A) (h : X ⟶ B) :
    lift a h = lift a (𝟙 X) ≫ (A ◁ h) := by
  ext <;> simp

section ClosedLeftAdditive

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [MonoidalClosed C]

/-- Construct a `CartesianClosedLeftAdditiveCategory` instance from additivity of
`MonoidalClosed.uncurry`. -/
theorem CartesianClosedLeftAdditiveCategory.of_uncurry
    (hadd : ∀ {A B D : C} (f g : B ⟶ A ⟹ D),
      MonoidalClosed.uncurry (f + g) = MonoidalClosed.uncurry f + MonoidalClosed.uncurry g)
    (hzero : ∀ {A B D : C}, MonoidalClosed.uncurry (0 : B ⟶ A ⟹ D) = 0) :
    CartesianClosedLeftAdditiveCategory C where
  curry_add f g := MonoidalClosed.uncurry_injective (by simp [hadd])
  curry_zero := MonoidalClosed.uncurry_injective (by simp [hzero])

/-- Construct a `CartesianClosedLeftAdditiveCategory` instance from additivity of evaluation
`A ◁ - ≫ (ihom.ev A).app D`. -/
theorem CartesianClosedLeftAdditiveCategory.of_whiskerLeft_ev
    (hadd : ∀ {A B D : C} (f g : B ⟶ A ⟹ D),
      A ◁ (f + g) ≫ (ihom.ev A).app D =
        A ◁ f ≫ (ihom.ev A).app D + A ◁ g ≫ (ihom.ev A).app D)
    (hzero : ∀ {A B D : C},
      A ◁ (0 : B ⟶ A ⟹ D) ≫ (ihom.ev A).app D = 0) :
    CartesianClosedLeftAdditiveCategory C :=
  of_uncurry (fun f g ↦ by simpa only [MonoidalClosed.uncurry_eq] using hadd f g)
    (fun {A B D} ↦ by
      simpa only [MonoidalClosed.uncurry_eq] using hzero (A := A) (B := B) (D := D))

variable [CartesianClosedLeftAdditiveCategory C]

/-- Uncurrying preserves morphism addition. -/
@[simp]
theorem uncurry_add {A B D : C} (f g : B ⟶ A ⟹ D) :
    MonoidalClosed.uncurry (f + g) = MonoidalClosed.uncurry f + MonoidalClosed.uncurry g :=
  MonoidalClosed.curry_injective (by simp)

/-- Uncurrying preserves zero morphisms. -/
@[simp] theorem uncurry_zero {A B D : C} :
    MonoidalClosed.uncurry (0 : B ⟶ A ⟹ D) = 0 :=
  MonoidalClosed.curry_injective (by simp)

/-- Left-whiskering into the evaluation morphism distributes over morphism addition. -/
@[reassoc, simp] theorem whiskerLeft_add_ev {A B D : C} (f g : B ⟶ A ⟹ D) :
    A ◁ (f + g) ≫ (ihom.ev A).app D =
      A ◁ f ≫ (ihom.ev A).app D + A ◁ g ≫ (ihom.ev A).app D := by
  simpa only [MonoidalClosed.uncurry_eq] using uncurry_add f g

/-- Left-whiskering a zero morphism into the evaluation morphism vanishes. -/
@[reassoc (attr := simp)] theorem whiskerLeft_zero_ev {A B D : C} :
    A ◁ (0 : B ⟶ A ⟹ D) ≫ (ihom.ev A).app D = 0 := by
  simpa only [MonoidalClosed.uncurry_eq] using (uncurry_zero (A := A) (B := B) (D := D))

/-- Evaluation of paired generalized elements is additive in the function-valued slot. -/
@[reassoc, simp] theorem lift_add_ev {X A D : C} (a : X ⟶ A) (f g : X ⟶ A ⟹ D) :
    lift a (f + g) ≫ (ihom.ev A).app D =
      lift a f ≫ (ihom.ev A).app D + lift a g ≫ (ihom.ev A).app D := by
  rw [lift_eq_lift_id_whiskerLeft a (f + g), Category.assoc, whiskerLeft_add_ev, comp_add,
    ← Category.assoc, ← Category.assoc, ← lift_eq_lift_id_whiskerLeft a f,
    ← lift_eq_lift_id_whiskerLeft a g]

/-- Evaluation of paired generalized elements vanishes when the function-valued slot is zero. -/
@[reassoc (attr := simp)] theorem lift_zero_ev {X A D : C} (a : X ⟶ A) :
    lift a (0 : X ⟶ A ⟹ D) ≫ (ihom.ev A).app D = 0 := by
  rw [lift_eq_lift_id_whiskerLeft a (0 : X ⟶ A ⟹ D), Category.assoc, whiskerLeft_zero_ev,
    comp_zero]

/-- The internal-hom functor `ihom A` preserves morphism addition. -/
@[simp] theorem ihom_map_add {A B D : C} (f g : B ⟶ D) :
    (ihom A).map (f + g) = (ihom A).map f + (ihom A).map g := by
  apply MonoidalClosed.uncurry_injective
  rw [uncurry_add, MonoidalClosed.uncurry_ihom_map, MonoidalClosed.uncurry_ihom_map,
    MonoidalClosed.uncurry_ihom_map, comp_add]

/-- The internal-hom functor `ihom A` preserves zero morphisms. -/
@[simp] theorem ihom_map_zero {A B D : C} :
    (ihom A).map (0 : B ⟶ D) = 0 := by
  apply MonoidalClosed.uncurry_injective
  rw [uncurry_zero, MonoidalClosed.uncurry_ihom_map, comp_zero]

end ClosedLeftAdditive

section ClosedLeftAdditiveGroup

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [CartesianLeftAdditiveGroupCategory C]
  [MonoidalClosed C] [CartesianClosedLeftAdditiveCategory C]

/-- Currying commutes with morphism negation. -/
@[simp] theorem curry_neg {A B D : C} (f : A ⊗ B ⟶ D) :
    MonoidalClosed.curry (-f) = -MonoidalClosed.curry f :=
  eq_neg_of_add_eq_zero_left (by rw [← curry_add, neg_add_cancel, curry_zero])

/-- Currying distributes over morphism subtraction. -/
@[simp] theorem curry_sub {A B D : C} (f g : A ⊗ B ⟶ D) :
    MonoidalClosed.curry (f - g) = MonoidalClosed.curry f - MonoidalClosed.curry g := by
  rw [sub_eq_add_neg, curry_add, curry_neg, ← sub_eq_add_neg]

/-- Uncurrying commutes with morphism negation. -/
@[simp] theorem uncurry_neg {A B D : C} (f : B ⟶ A ⟹ D) :
    MonoidalClosed.uncurry (-f) = -MonoidalClosed.uncurry f :=
  eq_neg_of_add_eq_zero_left (by rw [← uncurry_add, neg_add_cancel, uncurry_zero])

/-- Uncurrying distributes over morphism subtraction. -/
@[simp] theorem uncurry_sub {A B D : C} (f g : B ⟶ A ⟹ D) :
    MonoidalClosed.uncurry (f - g) = MonoidalClosed.uncurry f - MonoidalClosed.uncurry g := by
  rw [sub_eq_add_neg, uncurry_add, uncurry_neg, ← sub_eq_add_neg]

/-- The internal-hom functor `ihom A` commutes with morphism negation. -/
@[simp] theorem ihom_map_neg {A B D : C} (f : B ⟶ D) :
    (ihom A).map (-f) = -(ihom A).map f :=
  eq_neg_of_add_eq_zero_left (by rw [← ihom_map_add, neg_add_cancel, ihom_map_zero])

/-- The internal-hom functor `ihom A` distributes over morphism subtraction. -/
@[simp] theorem ihom_map_sub {A B D : C} (f g : B ⟶ D) :
    (ihom A).map (f - g) = (ihom A).map f - (ihom A).map g := by
  rw [sub_eq_add_neg, ihom_map_add, ihom_map_neg, ← sub_eq_add_neg]

end ClosedLeftAdditiveGroup

/-! ### 2. Cartesian closed differential categories (D-curry) -/

/-- A *Cartesian closed differential category* (Blute–Cockett–Seely 2009;
Bucciarelli–Ehrhard–Manzonetto 2010; Lemay 2020) is a Cartesian closed left-additive Cartesian
differential category satisfying the **D-curry** axiom: differentiating a curried morphism
`MonoidalClosed.curry f : B ⟶ (A ⟹ D)` agrees with currying the partial derivative of
`f : A ⊗ B ⟶ D` along the second factor `B` (holding `A` fixed with zero tangent direction). -/
class CartesianClosedDifferentialCategory (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory C] [CartesianLeftAdditiveCategory C]
    [CartesianDifferentialCategory C] [MonoidalClosed C]
    [CartesianClosedLeftAdditiveCategory C] : Prop where
  /-- **D-curry**: `cartDeriv` commutes with `MonoidalClosed.curry` via the partial-tangent
  injection `(a, (b, v)) ↦ ((a, b), (0, v))`. -/
  cartDeriv_curry : ∀ {A B D : C} (f : A ⊗ B ⟶ D),
    cartDeriv (MonoidalClosed.curry f) =
      MonoidalClosed.curry
        (lift (lift (fst A (B ⊗ B)) (snd A (B ⊗ B) ≫ fst B B))
          (lift 0 (snd A (B ⊗ B) ≫ snd B B)) ≫ cartDeriv f)

export CartesianClosedDifferentialCategory (cartDeriv_curry)

section ClosedDifferential

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [CartesianDifferentialCategory C]
  [MonoidalClosed C] [CartesianClosedLeftAdditiveCategory C]

/-- Characterization of `CartesianClosedDifferentialCategory`: **D-curry** holds for all morphisms
if and only if the evaluation morphism `(ihom.ev A).app D : A ⊗ (A ⟹ D) ⟶ D` is linear in its
second (function-valued) argument. -/
theorem CartesianClosedDifferentialCategory.of_cartDeriv_ev
    (hev : ∀ (A D : C),
      lift (lift (fst A ((A ⟹ D) ⊗ (A ⟹ D)))
          (snd A ((A ⟹ D) ⊗ (A ⟹ D)) ≫ fst (A ⟹ D) (A ⟹ D)))
        (lift 0 (snd A ((A ⟹ D) ⊗ (A ⟹ D)) ≫ snd (A ⟹ D) (A ⟹ D))) ≫
        cartDeriv ((ihom.ev A).app D) =
        A ◁ snd (A ⟹ D) (A ⟹ D) ≫ (ihom.ev A).app D) :
    CartesianClosedDifferentialCategory C where
  cartDeriv_curry {A B D} f := by
    set g : B ⟶ A ⟹ D := MonoidalClosed.curry f
    set φ : A ⊗ (B ⊗ B) ⟶ (A ⊗ B) ⊗ (A ⊗ B) :=
      lift (lift (fst A (B ⊗ B)) (snd A (B ⊗ B) ≫ fst B B))
        (lift 0 (snd A (B ⊗ B) ≫ snd B B))
    have hf : f = lift (fst A B) (snd A B ≫ g) ≫ (ihom.ev A).app D := by
      have hwhisker : A ◁ g = lift (fst A B) (snd A B ≫ g) := by ext <;> simp
      rw [← hwhisker, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
    have hderiv_comp :
        φ ≫ cartDeriv f =
          lift (lift (fst A (B ⊗ B)) (snd A (B ⊗ B) ≫ fst B B ≫ g))
            (lift 0 (snd A (B ⊗ B) ≫ cartDeriv g)) ≫ cartDeriv ((ihom.ev A).app D) := by
      conv_lhs => rw [hf]
      rw [cartDeriv_comp, ← Category.assoc]
      congr 1
      rw [cartDeriv_lift, cartDeriv_fst, (IsDiffLinear.snd A B).cartDeriv_comp_left g]
      ext <;> simp [φ]
    have hpartial_fac :
        lift (lift (fst A (B ⊗ B)) (snd A (B ⊗ B) ≫ fst B B ≫ g))
          (lift (0 : A ⊗ (B ⊗ B) ⟶ A) (snd A (B ⊗ B) ≫ cartDeriv g)) =
          lift (fst A (B ⊗ B))
            (lift (snd A (B ⊗ B) ≫ fst B B ≫ g) (snd A (B ⊗ B) ≫ cartDeriv g)) ≫
            lift (lift (fst A ((A ⟹ D) ⊗ (A ⟹ D)))
                (snd A ((A ⟹ D) ⊗ (A ⟹ D)) ≫ fst (A ⟹ D) (A ⟹ D)))
              (lift (0 : A ⊗ ((A ⟹ D) ⊗ (A ⟹ D)) ⟶ A)
                (snd A ((A ⟹ D) ⊗ (A ⟹ D)) ≫ snd (A ⟹ D) (A ⟹ D))) := by
      ext <;> simp
    have huncurry : φ ≫ cartDeriv f = MonoidalClosed.uncurry (cartDeriv g) := by
      rw [hderiv_comp, hpartial_fac, Category.assoc, hev A D, ← Category.assoc,
        MonoidalClosed.uncurry_eq]
      congr 1
      ext <;> simp
    simpa [g, φ] using (congrArg MonoidalClosed.curry huncurry).symm

variable [CartesianClosedDifferentialCategory C]

/-- Uncurried form of **D-curry**. -/
theorem uncurry_cartDeriv_curry {A B D : C} (f : A ⊗ B ⟶ D) :
    MonoidalClosed.uncurry (cartDeriv (MonoidalClosed.curry f)) =
      lift (lift (fst A (B ⊗ B)) (snd A (B ⊗ B) ≫ fst B B))
        (lift 0 (snd A (B ⊗ B) ≫ snd B B)) ≫ cartDeriv f := by
  rw [cartDeriv_curry, MonoidalClosed.uncurry_curry]

/-- Evaluation form of **D-curry**: `A ◁ cartDeriv (curry f) ≫ ev` equals the partial derivative
of `f` along its second argument. -/
@[reassoc]
theorem whiskerLeft_cartDeriv_curry_ev {A B D : C} (f : A ⊗ B ⟶ D) :
    A ◁ cartDeriv (MonoidalClosed.curry f) ≫ (ihom.ev A).app D =
      lift (lift (fst A (B ⊗ B)) (snd A (B ⊗ B) ≫ fst B B))
        (lift 0 (snd A (B ⊗ B) ≫ snd B B)) ≫ cartDeriv f := by
  rw [← MonoidalClosed.uncurry_eq, uncurry_cartDeriv_curry]

/-- Generalized-element evaluation form of **D-curry**:
`D[curry f](b, v)(a) = D[f]((a, b), (0, v))`. -/
@[reassoc]
theorem lift_cartDeriv_curry_ev {X A B D : C} (a : X ⟶ A) (b v : X ⟶ B) (f : A ⊗ B ⟶ D) :
    lift a (lift b v ≫ cartDeriv (MonoidalClosed.curry f)) ≫ (ihom.ev A).app D =
      lift (lift a b) (lift 0 v) ≫ cartDeriv f := by
  have hlift :
      lift a (lift b v ≫ cartDeriv (MonoidalClosed.curry f)) =
        lift a (lift b v) ≫ (A ◁ cartDeriv (MonoidalClosed.curry f)) := by
    ext <;> simp
  rw [hlift, Category.assoc, whiskerLeft_cartDeriv_curry_ev, ← Category.assoc]
  congr 1
  ext <;> simp

/-- Linearity of the evaluation morphism `(ihom.ev A).app D` in its second (function-valued)
argument, obtained by applying **D-curry** to `(ihom.ev A).app D`. -/
@[reassoc]
theorem cartDeriv_ev_snd_linear (A D : C) :
    lift (lift (fst A ((A ⟹ D) ⊗ (A ⟹ D)))
        (snd A ((A ⟹ D) ⊗ (A ⟹ D)) ≫ fst (A ⟹ D) (A ⟹ D)))
      (lift 0 (snd A ((A ⟹ D) ⊗ (A ⟹ D)) ≫ snd (A ⟹ D) (A ⟹ D))) ≫
      cartDeriv ((ihom.ev A).app D) =
      A ◁ snd (A ⟹ D) (A ⟹ D) ≫ (ihom.ev A).app D := by
  have h := whiskerLeft_cartDeriv_curry_ev ((ihom.ev A).app D)
  have hcur : MonoidalClosed.curry ((ihom.ev A).app D) = 𝟙 (A ⟹ D) := by
    rw [← MonoidalClosed.uncurry_id_eq_ev, MonoidalClosed.curry_uncurry]
  rw [hcur, cartDeriv_id] at h
  exact h.symm

/-- Generalized-element form of evaluation linearity in the function-valued slot:
`D[ev]((a, g), (0, h)) = ev(a, h)`. -/
@[reassoc]
theorem lift_zero_left_cartDeriv_ev {X A D : C} (a : X ⟶ A) (g h : X ⟶ A ⟹ D) :
    lift (lift a g) (lift 0 h) ≫ cartDeriv ((ihom.ev A).app D) =
      lift a h ≫ (ihom.ev A).app D := by
  have hlift_fac :
      lift (lift a g) (lift (0 : X ⟶ A) h) =
        lift a (lift g h) ≫
          lift (lift (fst A ((A ⟹ D) ⊗ (A ⟹ D)))
              (snd A ((A ⟹ D) ⊗ (A ⟹ D)) ≫ fst (A ⟹ D) (A ⟹ D)))
            (lift (0 : A ⊗ ((A ⟹ D) ⊗ (A ⟹ D)) ⟶ A)
              (snd A ((A ⟹ D) ⊗ (A ⟹ D)) ≫ snd (A ⟹ D) (A ⟹ D))) := by
    ext <;> simp
  rw [hlift_fac, Category.assoc, cartDeriv_ev_snd_linear, ← Category.assoc]
  congr 1
  ext <;> simp

/-- For a jointly differential-linear morphism `f : A ⊗ B ⟶ D`, differentiating `curry f` selects
the constant-in-`A` linear part `inrCart A B ≫ f`. -/
theorem cartDeriv_curry_of_isDiffLinear {A B D : C} {f : A ⊗ B ⟶ D} (hf : IsDiffLinear f) :
    cartDeriv (MonoidalClosed.curry f) =
      snd B B ≫ MonoidalClosed.curry (snd A B ≫ inrCart A B ≫ f) := by
  rw [cartDeriv_curry, hf.cartDeriv_eq, ← Category.assoc, lift_snd,
    ← MonoidalClosed.curry_natural_left]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  ext <;> simp [inrCart_def]

namespace IsDiffLinear

/-- Currying a morphism `snd A B ≫ g` that depends linearly on `B` and is independent of `A`
produces a differential-linear morphism `B ⟶ (A ⟹ D)`. -/
theorem curry_snd_comp {A B D : C} {g : B ⟶ D} (hg : IsDiffLinear g) :
    IsDiffLinear (MonoidalClosed.curry (CartesianMonoidalCategory.snd A B ≫ g)) := by
  rw [isDiffLinear_iff, cartDeriv_curry_of_isDiffLinear ((snd A B).comp hg)]
  simp

/-- Postcomposition `(ihom A).map g : (A ⟹ B) ⟶ (A ⟹ D)` with a differential-linear morphism `g`
is differential-linear. -/
theorem ihom_map (A : C) {B D : C} {g : B ⟶ D} (hg : IsDiffLinear g) :
    IsDiffLinear ((ihom A).map g) := by
  rw [isDiffLinear_iff]
  have hmap : (ihom A).map g = MonoidalClosed.curry ((ihom.ev A).app B ≫ g) := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_ihom_map, MonoidalClosed.uncurry_curry]
  rw [hmap, cartDeriv_curry, hg.cartDeriv_comp_right, ← Category.assoc, cartDeriv_ev_snd_linear,
    Category.assoc, MonoidalClosed.curry_natural_left]

/-- Precomposition `(MonoidalClosed.pre f).app D : (A ⟹ D) ⟶ (B ⟹ D)` along an arbitrary (not
necessarily differential-linear) morphism `f : B ⟶ A` is differential-linear. -/
theorem monoidalClosed_pre {A B : C} (f : B ⟶ A) (D : C) :
    IsDiffLinear ((MonoidalClosed.pre f).app D) := by
  rw [isDiffLinear_iff]
  have hpre :
      (MonoidalClosed.pre f).app D = MonoidalClosed.curry (f ▷ (A ⟹ D) ≫ (ihom.ev A).app D) := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_curry]
  rw [hpre, cartDeriv_curry]
  have hwhisker_lift :
      f ▷ (A ⟹ D) =
        CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst B (A ⟹ D) ≫ f)
          (CartesianMonoidalCategory.snd B (A ⟹ D)) := by
    ext <;> simp
  set φ : B ⊗ ((A ⟹ D) ⊗ (A ⟹ D)) ⟶ (B ⊗ (A ⟹ D)) ⊗ (B ⊗ (A ⟹ D)) :=
    CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst B ((A ⟹ D) ⊗ (A ⟹ D)))
        (CartesianMonoidalCategory.snd B ((A ⟹ D) ⊗ (A ⟹ D)) ≫
          CartesianMonoidalCategory.fst (A ⟹ D) (A ⟹ D)))
      (CartesianMonoidalCategory.lift 0
        (CartesianMonoidalCategory.snd B ((A ⟹ D) ⊗ (A ⟹ D)) ≫
          CartesianMonoidalCategory.snd (A ⟹ D) (A ⟹ D)))
  have hderiv_ev :
      φ ≫ cartDeriv (f ▷ (A ⟹ D) ≫ (ihom.ev A).app D) =
        B ◁ CartesianMonoidalCategory.snd (A ⟹ D) (A ⟹ D) ≫
          (f ▷ (A ⟹ D) ≫ (ihom.ev A).app D) := by
    have hzero :
        φ ≫ cartDeriv (CartesianMonoidalCategory.fst B (A ⟹ D) ≫ f) = 0 := by
      rw [(fst B (A ⟹ D)).cartDeriv_comp_left f, ← Category.assoc]
      have hproj_fst :
          φ ≫ (CartesianMonoidalCategory.fst B (A ⟹ D) ⊗ₘ
              CartesianMonoidalCategory.fst B (A ⟹ D)) =
            CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.fst B ((A ⟹ D) ⊗ (A ⟹ D))) 0 := by
        ext <;> simp [φ]
      rw [hproj_fst, lift_zero_cartDeriv]
    rw [cartDeriv_comp, ← Category.assoc]
    have hderiv_arg :
        φ ≫ CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst (B ⊗ (A ⟹ D)) (B ⊗ (A ⟹ D)) ≫ f ▷ (A ⟹ D))
            (cartDeriv (f ▷ (A ⟹ D))) =
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.fst B ((A ⟹ D) ⊗ (A ⟹ D)) ≫ f)
              (CartesianMonoidalCategory.snd B ((A ⟹ D) ⊗ (A ⟹ D)) ≫
                CartesianMonoidalCategory.fst (A ⟹ D) (A ⟹ D)))
            (CartesianMonoidalCategory.lift 0
              (CartesianMonoidalCategory.snd B ((A ⟹ D) ⊗ (A ⟹ D)) ≫
                CartesianMonoidalCategory.snd (A ⟹ D) (A ⟹ D))) := by
      rw [hwhisker_lift, cartDeriv_lift, cartDeriv_snd]
      ext
      · simp [φ]
      · simp [φ]
      · simp [hzero]
      · simp [φ]
    rw [hderiv_arg, lift_zero_left_cartDeriv_ev]
    rw [← Category.assoc]
    congr 1
    ext <;> simp
  rw [hderiv_ev, MonoidalClosed.curry_natural_left]

end IsDiffLinear

end ClosedDifferential

/-- Non-vacuity and consistency witness: at every universe level `u`, the terminal one-object
category `Discrete PUnit.{u + 1}` admits compatible `CartesianMonoidalCategory`,
`CartesianLeftAdditiveCategory`, `CartesianDifferentialCategory`, `MonoidalClosed`,
`CartesianClosedLeftAdditiveCategory`, and `CartesianClosedDifferentialCategory` structures. -/
theorem exists_cartesianClosedDifferentialCategory :
    ∃ (instCart : CartesianMonoidalCategory (Discrete PUnit.{u + 1}))
      (instLA : @CartesianLeftAdditiveCategory (Discrete PUnit.{u + 1}) _ instCart)
      (instDiff : @CartesianDifferentialCategory (Discrete PUnit.{u + 1}) _ instCart instLA)
      (instClosed : @MonoidalClosed (Discrete PUnit.{u + 1}) _ instCart.toMonoidalCategory)
      (instCLA : @CartesianClosedLeftAdditiveCategory (Discrete PUnit.{u + 1}) _ instCart instLA
        instClosed),
      @CartesianClosedDifferentialCategory (Discrete PUnit.{u + 1}) _ instCart instLA instDiff
        instClosed instCLA := by
  let homU : ∀ {X Y : Discrete PUnit.{u + 1}}, X ⟶ Y :=
    fun {X Y} ↦ eqToHom (Subsingleton.elim X Y)
  let eqU : ∀ {X Y : Discrete PUnit.{u + 1}} (f g : X ⟶ Y), f = g :=
    fun _ _ ↦ Subsingleton.elim _ _
  let instMon : MonoidalCategory (Discrete PUnit.{u + 1}) :=
    { tensorObj := fun _ _ ↦ ⟨PUnit.unit⟩, whiskerLeft := fun _ _ _ _ ↦ homU
      whiskerRight := fun _ _ ↦ homU, tensorUnit := ⟨PUnit.unit⟩
      associator := fun _ _ _ ↦ Iso.refl _, leftUnitor := fun _ ↦ Iso.refl _
      rightUnitor := fun _ ↦ Iso.refl _ }
  let instCart : CartesianMonoidalCategory (Discrete PUnit.{u + 1}) :=
    { toMonoidalCategory := instMon
      isTerminalTensorUnit := Limits.IsTerminal.ofUniqueHom (fun _ ↦ homU) (fun _ _ ↦ eqU _ _)
      fst := fun _ _ ↦ homU, snd := fun _ _ ↦ homU
      tensorProductIsBinaryProduct := fun _ _ ↦
        Limits.BinaryFan.IsLimit.mk _ (fun _ _ ↦ homU) (fun _ _ ↦ eqU _ _)
          (fun _ _ ↦ eqU _ _) (fun _ _ _ _ _ ↦ eqU _ _) }
  let instLA : CartesianLeftAdditiveCategory (Discrete PUnit.{u + 1}) :=
    { homMonoid := fun _ _ ↦
        { add := fun _ _ ↦ homU, add_assoc := fun _ _ _ ↦ eqU _ _, zero := homU
          zero_add := fun _ ↦ eqU _ _, add_zero := fun _ ↦ eqU _ _, nsmul := fun _ _ ↦ homU
          nsmul_zero := fun _ ↦ eqU _ _, nsmul_succ := fun _ _ ↦ eqU _ _
          add_comm := fun _ _ ↦ eqU _ _ }
      comp_add := fun _ _ _ ↦ eqU _ _, comp_zero := fun _ ↦ eqU _ _
      add_fst := fun _ _ ↦ eqU _ _, zero_fst := eqU _ _
      add_snd := fun _ _ ↦ eqU _ _, zero_snd := eqU _ _ }
  let instDiff : CartesianDifferentialCategory (Discrete PUnit.{u + 1}) :=
    { cartDeriv := fun _ ↦ homU, cartDeriv_add := fun _ _ ↦ eqU _ _, cartDeriv_zero := eqU _ _
      lift_add_cartDeriv := fun _ _ _ _ ↦ eqU _ _, lift_zero_cartDeriv := fun _ _ ↦ eqU _ _
      cartDeriv_id := fun _ ↦ eqU _ _, cartDeriv_fst := fun _ _ ↦ eqU _ _
      cartDeriv_snd := fun _ _ ↦ eqU _ _, cartDeriv_lift := fun _ _ ↦ eqU _ _
      cartDeriv_comp := fun _ _ ↦ eqU _ _, cartDeriv_cartDeriv_zero := fun _ _ _ _ ↦ eqU _ _
      cartDeriv_cartDeriv_symm := fun _ _ _ _ _ ↦ eqU _ _ }
  let instClosed : MonoidalClosed (Discrete PUnit.{u + 1}) :=
    { closed := fun _ ↦
        { rightAdj := 𝟭 (Discrete PUnit.{u + 1})
          adj := Adjunction.mkOfHomEquiv
            { homEquiv := fun _ _ ↦
                { toFun := fun _ ↦ homU, invFun := fun _ ↦ homU
                  left_inv := fun _ ↦ eqU _ _, right_inv := fun _ ↦ eqU _ _ }
              homEquiv_naturality_left_symm := fun _ _ ↦ eqU _ _
              homEquiv_naturality_right := fun _ _ ↦ eqU _ _ } } }
  let instCLA : CartesianClosedLeftAdditiveCategory (Discrete PUnit.{u + 1}) :=
    { curry_add := fun _ _ ↦ eqU _ _, curry_zero := eqU _ _ }
  exact ⟨instCart, instLA, instDiff, instClosed, instCLA, ⟨fun _ ↦ eqU _ _⟩⟩

/-! ### 3. $\mathbb{N}$-graded linear exponential comonads (Katsumata 2018) -/

/-- An *$\mathbb{N}$-graded linear exponential comonad* on a symmetric monoidal category `C`
(following Katsumata 2018) consists of:
- a monotone family of lax symmetric monoidal endofunctors `(D r, mUnit r, mTensor r)` indexed by
  `r : ℕ`, with monoidal natural transitions `leMap h : D r ⟶ D s` for `r ≤ s`;
- a symmetric colax monoidal structure `(w, c)` for the additive monoid `(ℕ, +, 0)` (weakening and
  contraction), natural in `C`, monotone in grades, and monoidal with respect to `(mUnit, mTensor)`;
- a colax monoidal structure `(ε, δ)` for the multiplicative monoid `(ℕ, *, 1)` (dereliction and
  digging), natural in `C`, monotone in grades, and monoidal with respect to `(mUnit, mTensor)`;
- the four Katsumata semiring-distributivity compatibility axioms linking `(w, c)`, `(ε, δ)`, and
  `(mUnit, mTensor)`. -/
structure GradedLinearExponentialComonad (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C] where
  /-- The grade-indexed family of endofunctors `D r : C ⥤ C`. -/
  D : ℕ → C ⥤ C
  /-- Grade-monotonicity natural transformations `D r ⟶ D s` for `r ≤ s`. -/
  leMap : ∀ {r s : ℕ}, r ≤ s → (D r ⟶ D s)
  /-- Reflexivity of grade monotonicity. -/
  leMap_refl : ∀ (r : ℕ), leMap (le_refl r) = 𝟙 (D r)
  /-- Transitivity of grade monotonicity. -/
  leMap_trans : ∀ {r s t : ℕ} (h₁ : r ≤ s) (h₂ : s ≤ t),
    leMap (le_trans h₁ h₂) = leMap h₁ ≫ leMap h₂
  /-- Lax monoidal unit `𝟙_ C ⟶ (D r).obj (𝟙_ C)`. -/
  mUnit : ∀ (r : ℕ), 𝟙_ C ⟶ (D r).obj (𝟙_ C)
  /-- Lax symmetric monoidal multiplication `(D r).obj A ⊗ (D r).obj B ⟶ (D r).obj (A ⊗ B)`. -/
  mTensor : ∀ (r : ℕ) (A B : C), (D r).obj A ⊗ (D r).obj B ⟶ (D r).obj (A ⊗ B)
  /-- Naturality of `mTensor r` in both object arguments. -/
  mTensor_naturality : ∀ (r : ℕ) {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B'),
    ((D r).map f ⊗ₘ (D r).map g) ≫ mTensor r A' B' = mTensor r A B ≫ (D r).map (f ⊗ₘ g)
  /-- Associativity of `mTensor r`. -/
  mTensor_assoc : ∀ (r : ℕ) (A B E : C),
    (mTensor r A B ▷ (D r).obj E) ≫ mTensor r (A ⊗ B) E ≫ (D r).map (α_ A B E).hom =
      (α_ ((D r).obj A) ((D r).obj B) ((D r).obj E)).hom ≫
        ((D r).obj A ◁ mTensor r B E) ≫ mTensor r A (B ⊗ E)
  /-- Left unitality of `(mUnit r, mTensor r)`. -/
  mTensor_left_unitality : ∀ (r : ℕ) (A : C),
    mUnit r ▷ (D r).obj A ≫ mTensor r (𝟙_ C) A ≫ (D r).map (λ_ A).hom =
      (λ_ ((D r).obj A)).hom
  /-- Right unitality of `(mUnit r, mTensor r)`. -/
  mTensor_right_unitality : ∀ (r : ℕ) (A : C),
    (D r).obj A ◁ mUnit r ≫ mTensor r A (𝟙_ C) ≫ (D r).map (ρ_ A).hom =
      (ρ_ ((D r).obj A)).hom
  /-- Symmetry of `mTensor r`. -/
  mTensor_symm : ∀ (r : ℕ) (A B : C),
    (β_ ((D r).obj A) ((D r).obj B)).hom ≫ mTensor r B A =
      mTensor r A B ≫ (D r).map (β_ A B).hom
  /-- Compatibility of `mUnit` with grade monotonicity `leMap`. -/
  mUnit_leMap : ∀ {r s : ℕ} (h : r ≤ s),
    mUnit r ≫ (leMap h).app (𝟙_ C) = mUnit s
  /-- Compatibility of `mTensor` with grade monotonicity `leMap`. -/
  mTensor_leMap : ∀ {r s : ℕ} (h : r ≤ s) (A B : C),
    ((leMap h).app A ⊗ₘ (leMap h).app B) ≫ mTensor s A B =
      mTensor r A B ≫ (leMap h).app (A ⊗ B)
  /-- Grade-0 weakening morphism `(D 0).obj A ⟶ 𝟙_ C`. -/
  w : ∀ (A : C), (D 0).obj A ⟶ 𝟙_ C
  /-- Naturality of weakening `w`. -/
  w_naturality : ∀ {A B : C} (f : A ⟶ B), (D 0).map f ≫ w B = w A
  /-- Graded contraction `(D (r + s)).obj A ⟶ (D r).obj A ⊗ (D s).obj A`. -/
  c : ∀ (r s : ℕ) (A : C), (D (r + s)).obj A ⟶ (D r).obj A ⊗ (D s).obj A
  /-- Naturality of contraction `c r s` in `A`. -/
  c_naturality : ∀ (r s : ℕ) {A B : C} (f : A ⟶ B),
    (D (r + s)).map f ≫ c r s B = c r s A ≫ ((D r).map f ⊗ₘ (D s).map f)
  /-- Compatibility of contraction `c` with grade monotonicity `leMap`. -/
  c_leMap : ∀ {r r' s s' : ℕ} (hr : r ≤ r') (hs : s ≤ s') (A : C),
    c r s A ≫ ((leMap hr).app A ⊗ₘ (leMap hs).app A) =
      (leMap (Nat.add_le_add hr hs)).app A ≫ c r' s' A
  /-- Coassociativity of contraction `c`. -/
  c_coassoc : ∀ (r s t : ℕ) (A : C),
    c (r + s) t A ≫ (c r s A ▷ (D t).obj A) ≫
        (α_ ((D r).obj A) ((D s).obj A) ((D t).obj A)).hom =
      eqToHom (by rw [Nat.add_assoc]) ≫ c r (s + t) A ≫ ((D r).obj A ◁ c s t A)
  /-- Left counitality of contraction `c` with respect to `w`. -/
  c_left_counit : ∀ (r : ℕ) (A : C),
    c 0 r A ≫ (w A ▷ (D r).obj A) ≫ (λ_ ((D r).obj A)).hom =
      eqToHom (by rw [Nat.zero_add])
  /-- Right counitality of contraction `c` with respect to `w`. -/
  c_right_counit : ∀ (r : ℕ) (A : C),
    c r 0 A ≫ ((D r).obj A ◁ w A) ≫ (ρ_ ((D r).obj A)).hom = 𝟙 ((D r).obj A)
  /-- Symmetry of contraction `c`. -/
  c_symm : ∀ (r s : ℕ) (A : C),
    c r s A ≫ (β_ ((D r).obj A) ((D s).obj A)).hom =
      eqToHom (by rw [Nat.add_comm]) ≫ c s r A
  /-- Grade-1 dereliction (counit) `(D 1).obj A ⟶ A`. -/
  ε : ∀ (A : C), (D 1).obj A ⟶ A
  /-- Naturality of dereliction `ε`. -/
  ε_naturality : ∀ {A B : C} (f : A ⟶ B), (D 1).map f ≫ ε B = ε A ≫ f
  /-- Graded digging (comultiplication) `(D (r * s)).obj A ⟶ (D r).obj ((D s).obj A)`. -/
  δ : ∀ (r s : ℕ) (A : C), (D (r * s)).obj A ⟶ (D r).obj ((D s).obj A)
  /-- Naturality of digging `δ r s` in `A`. -/
  δ_naturality : ∀ (r s : ℕ) {A B : C} (f : A ⟶ B),
    (D (r * s)).map f ≫ δ r s B = δ r s A ≫ (D r).map ((D s).map f)
  /-- Compatibility of digging `δ` with grade monotonicity `leMap`. -/
  δ_leMap : ∀ {r r' s s' : ℕ} (hr : r ≤ r') (hs : s ≤ s') (A : C),
    δ r s A ≫ (leMap hr).app ((D s).obj A) ≫ (D r').map ((leMap hs).app A) =
      (leMap (Nat.mul_le_mul hr hs)).app A ≫ δ r' s' A
  /-- Coassociativity of digging `δ`. -/
  δ_coassoc : ∀ (r s t : ℕ) (A : C),
    δ (r * s) t A ≫ δ r s ((D t).obj A) =
      eqToHom (by rw [Nat.mul_assoc]) ≫ δ r (s * t) A ≫ (D r).map (δ s t A)
  /-- Left counitality of digging `δ` with respect to `ε`. -/
  δ_left_counit : ∀ (r : ℕ) (A : C),
    δ 1 r A ≫ ε ((D r).obj A) = eqToHom (by rw [Nat.one_mul])
  /-- Right counitality of digging `δ` with respect to `ε`. -/
  δ_right_counit : ∀ (r : ℕ) (A : C),
    δ r 1 A ≫ (D r).map (ε A) = eqToHom (by rw [Nat.mul_one])
  /-- Monoidality of `w` on the monoidal unit. -/
  mUnit_w : mUnit 0 ≫ w (𝟙_ C) = 𝟙 (𝟙_ C)
  /-- Monoidality of `w` on tensor products. -/
  mTensor_w : ∀ (A B : C),
    mTensor 0 A B ≫ w (A ⊗ B) = (w A ⊗ₘ w B) ≫ (λ_ (𝟙_ C)).hom
  /-- Monoidality of `c r s` on the monoidal unit. -/
  mUnit_c : ∀ (r s : ℕ),
    mUnit (r + s) ≫ c r s (𝟙_ C) = (λ_ (𝟙_ C)).inv ≫ (mUnit r ⊗ₘ mUnit s)
  /-- Monoidality of `c r s` on tensor products. -/
  mTensor_c : ∀ (r s : ℕ) (A B : C),
    mTensor (r + s) A B ≫ c r s (A ⊗ B) =
      (c r s A ⊗ₘ c r s B) ≫
        tensorμ ((D r).obj A) ((D s).obj A) ((D r).obj B) ((D s).obj B) ≫
        (mTensor r A B ⊗ₘ mTensor s A B)
  /-- Monoidality of `ε` on the monoidal unit. -/
  mUnit_ε : mUnit 1 ≫ ε (𝟙_ C) = 𝟙 (𝟙_ C)
  /-- Monoidality of `ε` on tensor products. -/
  mTensor_ε : ∀ (A B : C), mTensor 1 A B ≫ ε (A ⊗ B) = ε A ⊗ₘ ε B
  /-- Monoidality of `δ r s` on the monoidal unit. -/
  mUnit_δ : ∀ (r s : ℕ),
    mUnit (r * s) ≫ δ r s (𝟙_ C) = mUnit r ≫ (D r).map (mUnit s)
  /-- Monoidality of `δ r s` on tensor products. -/
  mTensor_δ : ∀ (r s : ℕ) (A B : C),
    mTensor (r * s) A B ≫ δ r s (A ⊗ B) =
      (δ r s A ⊗ₘ δ r s B) ≫
        mTensor r ((D s).obj A) ((D s).obj B) ≫ (D r).map (mTensor s A B)
  /-- Katsumata compatibility (1): left zero absorption `0 * s = 0` linking `δ` and `w`. -/
  δ_zero_left_w : ∀ (s : ℕ) (A : C),
    δ 0 s A ≫ w ((D s).obj A) = eqToHom (by rw [Nat.zero_mul]) ≫ w A
  /-- Katsumata compatibility (2): right zero absorption `r * 0 = 0` linking `δ`, `w`, and
  `mUnit`. -/
  δ_zero_right_w : ∀ (r : ℕ) (A : C),
    δ r 0 A ≫ (D r).map (w A) = w A ≫ mUnit r
  /-- Katsumata compatibility (3): right distributivity `(r + r') * s = r * s + r' * s` linking
  `δ` and `c`. -/
  δ_add_left_c : ∀ (r r' s : ℕ) (A : C),
    eqToHom (by rw [Nat.add_mul]) ≫ c (r * s) (r' * s) A ≫ (δ r s A ⊗ₘ δ r' s A) =
      δ (r + r') s A ≫ c r r' ((D s).obj A)
  /-- Katsumata compatibility (4): left distributivity `s * (r + r') = s * r + s * r'` linking
  `c`, `δ`, and `mTensor`. -/
  δ_add_right_c : ∀ (s r r' : ℕ) (A : C),
    c (s * r) (s * r') A ≫ (δ s r A ⊗ₘ δ s r' A) ≫ mTensor s ((D r).obj A) ((D r').obj A) =
      eqToHom (by rw [Nat.mul_add]) ≫ δ s (r + r') A ≫ (D s).map (c r r' A)

namespace GradedLinearExponentialComonad

section Basic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable (G : GradedLinearExponentialComonad C)

/-- Componentwise reflexivity of grade monotonicity `leMap`. -/
@[simp] theorem leMap_app_refl (r : ℕ) (A : C) :
    (G.leMap (le_refl r)).app A = 𝟙 ((G.D r).obj A) := by
  rw [G.leMap_refl]; rfl

/-- Componentwise transitivity of grade monotonicity `leMap`. -/
@[reassoc] theorem leMap_app_trans {r s t : ℕ} (h₁ : r ≤ s) (h₂ : s ≤ t) (A : C) :
    (G.leMap (le_trans h₁ h₂)).app A = (G.leMap h₁).app A ≫ (G.leMap h₂).app A := by
  rw [G.leMap_trans]; rfl

/-- When two grades are equal, the monotonicity transition equals `eqToHom`. -/
theorem leMap_eq_eqToHom {r s : ℕ} (h : r = s) (A : C) :
    (G.leMap h.le).app A = eqToHom (by rw [h]) := by
  subst h; simp

/-- Naturality of `leMap h` in the object argument `A`. -/
@[reassoc] theorem leMap_naturality {r s : ℕ} (h : r ≤ s) {A B : C} (f : A ⟶ B) :
    (G.D r).map f ≫ (G.leMap h).app B = (G.leMap h).app A ≫ (G.D s).map f :=
  (G.leMap h).naturality f

/-- Monotonicity of contraction `c` in its left grade index. -/
@[reassoc] theorem c_leMap_left {r r' : ℕ} (hr : r ≤ r') (s : ℕ) (A : C) :
    G.c r s A ≫ ((G.leMap hr).app A ▷ (G.D s).obj A) =
      (G.leMap (Nat.add_le_add_right hr s)).app A ≫ G.c r' s A := by
  simpa [G.leMap_app_refl, tensorHom_id] using G.c_leMap hr (le_refl s) A

/-- Monotonicity of contraction `c` in its right grade index. -/
@[reassoc] theorem c_leMap_right (r : ℕ) {s s' : ℕ} (hs : s ≤ s') (A : C) :
    G.c r s A ≫ ((G.D r).obj A ◁ (G.leMap hs).app A) =
      (G.leMap (Nat.add_le_add_left hs r)).app A ≫ G.c r s' A := by
  simpa [G.leMap_app_refl, id_tensorHom] using G.c_leMap (le_refl r) hs A

/-- Monotonicity of digging `δ` in its left grade index. -/
@[reassoc] theorem δ_leMap_left {r r' : ℕ} (hr : r ≤ r') (s : ℕ) (A : C) :
    G.δ r s A ≫ (G.leMap hr).app ((G.D s).obj A) =
      (G.leMap (Nat.mul_le_mul_right s hr)).app A ≫ G.δ r' s A := by
  simpa [G.leMap_app_refl] using G.δ_leMap hr (le_refl s) A

/-- Monotonicity of digging `δ` in its right grade index. -/
@[reassoc] theorem δ_leMap_right (r : ℕ) {s s' : ℕ} (hs : s ≤ s') (A : C) :
    G.δ r s A ≫ (G.D r).map ((G.leMap hs).app A) =
      (G.leMap (Nat.mul_le_mul_left r hs)).app A ≫ G.δ r s' A := by
  simpa [G.leMap_app_refl] using G.δ_leMap (le_refl r) hs A

/-- Grade-0 left counitality: `(G.D 0).obj A` carries a left counital comultiplication `c 0 0 A`. -/
@[reassoc] theorem c_zero_left_counit (A : C) :
    G.c 0 0 A ≫ (G.w A ▷ (G.D 0).obj A) ≫ (λ_ ((G.D 0).obj A)).hom = 𝟙 ((G.D 0).obj A) := by
  simpa using G.c_left_counit 0 A

/-- Grade-0 right counitality: `(G.D 0).obj A` carries a right counital comultiplication
`c 0 0 A`. -/
@[reassoc] theorem c_zero_right_counit (A : C) :
    G.c 0 0 A ≫ ((G.D 0).obj A ◁ G.w A) ≫ (ρ_ ((G.D 0).obj A)).hom = 𝟙 ((G.D 0).obj A) :=
  G.c_right_counit 0 A

/-- Grade-0 cocommutativity: `c 0 0 A` is invariant under the symmetry braiding. -/
@[reassoc] theorem c_zero_symm (A : C) :
    G.c 0 0 A ≫ (β_ ((G.D 0).obj A) ((G.D 0).obj A)).hom = G.c 0 0 A := by
  simpa using G.c_symm 0 0 A

/-- Grade-1 left counit law: `(G.D 1, G.ε, G.δ 1 1)` satisfies the left comonad counit identity. -/
@[reassoc] theorem δ_one_left_counit (A : C) :
    G.δ 1 1 A ≫ G.ε ((G.D 1).obj A) = 𝟙 ((G.D 1).obj A) := by
  simpa using G.δ_left_counit 1 A

/-- Grade-1 right counit law: `(G.D 1, G.ε, G.δ 1 1)` satisfies the right comonad counit
identity. -/
@[reassoc] theorem δ_one_right_counit (A : C) :
    G.δ 1 1 A ≫ (G.D 1).map (G.ε A) = 𝟙 ((G.D 1).obj A) := by
  simpa using G.δ_right_counit 1 A

/-- Grade-1 coassociativity law: `(G.D 1, G.ε, G.δ 1 1)` satisfies comonad coassociativity. -/
@[reassoc] theorem δ_one_coassoc (A : C) :
    G.δ 1 1 A ≫ G.δ 1 1 ((G.D 1).obj A) = G.δ 1 1 A ≫ (G.D 1).map (G.δ 1 1 A) := by
  simpa using G.δ_coassoc 1 1 1 A

end Basic

section IdentityComonad

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] [SymmetricCategory C]

/-- The canonical identity $\mathbb{N}$-graded linear exponential comonad on any Cartesian
symmetric monoidal category `C`, with `D r = 𝟭 C`, `w A = toUnit A`, `c r s A = lift (𝟙 A) (𝟙 A)`,
and `ε A = δ r s A = 𝟙 A`. This provides a general non-vacuity and consistency witness for
`GradedLinearExponentialComonad`. -/
@[expose]
def id : GradedLinearExponentialComonad C where
  D _ := 𝟭 C
  leMap _ := 𝟙 (𝟭 C)
  leMap_refl _ := rfl
  leMap_trans _ _ := by simp
  mUnit _ := 𝟙 (𝟙_ C)
  mTensor _ A B := 𝟙 (A ⊗ B)
  mTensor_naturality _ _ _ := by simp
  mTensor_assoc _ A B E := by simp
  mTensor_left_unitality _ A := by simp
  mTensor_right_unitality _ A := by simp
  mTensor_symm _ A B := by simp
  mUnit_leMap _ := by simp
  mTensor_leMap _ A B := by simp
  w A := toUnit A
  w_naturality _ := toUnit_unique _ _
  c _ _ A := lift (𝟙 A) (𝟙 A)
  c_naturality := fun _ _ _ _ _ ↦ by ext <;> simp
  c_leMap _ _ _ := by simp
  c_coassoc _ _ _ _ := by ext <;> simp
  c_left_counit _ _ := by simp [CartesianMonoidalCategory.leftUnitor_hom]
  c_right_counit _ _ := by simp [CartesianMonoidalCategory.rightUnitor_hom]
  c_symm _ _ _ := by ext <;> simp
  ε A := 𝟙 A
  ε_naturality _ := by simp
  δ _ _ A := 𝟙 A
  δ_naturality _ _ _ := by simp
  δ_leMap _ _ _ := by simp
  δ_coassoc _ _ _ _ := by simp
  δ_left_counit _ _ := by simp
  δ_right_counit _ _ := by simp
  mUnit_w := toUnit_unique _ _
  mTensor_w _ _ := toUnit_unique _ _
  mUnit_c _ _ := by ext <;> apply toUnit_unique
  mTensor_c _ _ _ _ := by dsimp only [Functor.id_obj]; ext <;> simp [tensorμ]
  mUnit_ε := by simp
  mTensor_ε _ _ := by simp
  mUnit_δ _ _ := by simp
  mTensor_δ _ _ _ _ := by simp
  δ_zero_left_w _ _ := by simp
  δ_zero_right_w _ _ := by simp
  δ_add_left_c _ _ _ _ := by simp
  δ_add_right_c _ _ _ _ := by simp

/-- The grade-`r` endofunctor of `GradedLinearExponentialComonad.id C` is `𝟭 C`. -/
@[simp] theorem id_D (r : ℕ) : (id C).D r = 𝟭 C := rfl

/-- The grade-monotonicity map of `GradedLinearExponentialComonad.id C` is the identity. -/
@[simp] theorem id_leMap {r s : ℕ} (h : r ≤ s) : (id C).leMap h = 𝟙 (𝟭 C) := rfl

/-- The lax monoidal unit of `GradedLinearExponentialComonad.id C` is `𝟙 (𝟙_ C)`. -/
@[simp] theorem id_mUnit (r : ℕ) : (id C).mUnit r = 𝟙 (𝟙_ C) := rfl

/-- The lax monoidal multiplication of `GradedLinearExponentialComonad.id C` is `𝟙 (A ⊗ B)`. -/
@[simp] theorem id_mTensor (r : ℕ) (A B : C) : (id C).mTensor r A B = 𝟙 (A ⊗ B) := rfl

/-- The weakening map of `GradedLinearExponentialComonad.id C` is `toUnit A`. -/
@[simp] theorem id_w (A : C) : (id C).w A = toUnit A := rfl

/-- The contraction map of `GradedLinearExponentialComonad.id C` is the diagonal
`lift (𝟙 A) (𝟙 A)`. -/
@[simp] theorem id_c (r s : ℕ) (A : C) : (id C).c r s A = lift (𝟙 A) (𝟙 A) := rfl

/-- The dereliction map of `GradedLinearExponentialComonad.id C` is `𝟙 A`. -/
@[simp] theorem id_ε (A : C) : (id C).ε A = 𝟙 A := rfl

/-- The digging map of `GradedLinearExponentialComonad.id C` is `𝟙 A`. -/
@[simp] theorem id_δ (r s : ℕ) (A : C) : (id C).δ r s A = 𝟙 A := rfl

end IdentityComonad

end GradedLinearExponentialComonad

end CategoryTheory
