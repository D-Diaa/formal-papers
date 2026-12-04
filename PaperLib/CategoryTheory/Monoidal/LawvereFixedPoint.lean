/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monad.ControlCoalgebra.BarrierMorphism
public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian

import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# Lawvere's Fixed-Point Theorem and Categorical Diagonalization

This module proves Lawvere's fixed-point theorem in cartesian monoidal and cartesian closed
categories unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
bridges global point-surjectivity over `𝟙_ C` with `PaperLib.CategoryTheory.IsPointSurjective`, and
specializes to Cantor's theorem on `Type u`.

## Main results

* `PaperLib.CategoryTheory.isPointSurjective_iff_surjective_tensorUnit`: equivalence between
  `PaperLib.CategoryTheory.IsPointSurjective f` (for `[HasTerminal C]`) and surjectivity on points
  `𝟙_ C ⟶ X`.
* `PaperLib.CategoryTheory.CartesianMonoidalCategory.exists_fixedPoint_of_rep_diag`,
  `PaperLib.CategoryTheory.CartesianMonoidalCategory.exists_fixedPoint_of_representable`:
  single-map and universal Lawvere fixed-point theorems in any `CartesianMonoidalCategory`.
* `PaperLib.CategoryTheory.CartesianClosed.exists_diagonal_fixedPoint_of_mem_range_points`,
  `PaperLib.CategoryTheory.CartesianClosed.exists_diagonal_fixedPoint_of_surjective_points`,
  `PaperLib.CategoryTheory.CartesianClosed.exists_fixedPoint_of_surjective_points`,
  `PaperLib.CategoryTheory.CartesianClosed.exists_diagonal_fixedPoint_of_isPointSurjective`,
  `PaperLib.CategoryTheory.CartesianClosed.exists_fixedPoint_of_isPointSurjective`: cartesian closed
  formulations in terms of `ihom.ev` and `IsPointSurjective`.
* `PaperLib.CategoryTheory.Types.fixedPoint_of_eq_diag`,
  `PaperLib.CategoryTheory.Types.exists_fixedPoint_of_mem_range`,
  `PaperLib.CategoryTheory.Types.exists_fixedPoint_of_surjective`,
  `PaperLib.CategoryTheory.Types.not_surjective_of_exists_fixedPointFree`,
  `PaperLib.CategoryTheory.Types.cantor_not_surjective`: specializations to `Type u` and Cantor's
  theorem.

## References

* F. W. Lawvere, *Diagonal arguments and cartesian closed categories*, in *Category Theory,
  Homology Theory and their Applications II*, Springer Lecture Notes in Math. **92** (1969),
  134–145, `doi:10.1007/bfb0080769`.
* P. T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*, Vol. 1, Oxford
  University Press (2002), `doi:10.1093/oso/9780198515982.001.0001`.
* S. Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics **5**,
  Springer (1971), `doi:10.1007/978-1-4612-9839-7`.
* E. Riehl, *Category Theory in Context*, Dover Publications (2017), `ISBN 0-486-80903-X`.

## Tags

Lawvere fixed-point theorem, cartesian closed category, diagonalization, Cantor's theorem,
point-surjective morphism
-/

public section

open CategoryTheory
open Category Limits MonoidalCategory CartesianMonoidalCategory

namespace PaperLib

namespace CategoryTheory

universe v u

section PointSurjectiveBridge

/-- In a `CartesianMonoidalCategory` that also has a terminal object `⊤_ C`, a morphism `f : X ⟶ Y`
is `IsPointSurjective` if and only if postcomposition `(· ≫ f)` is surjective on global points
`𝟙_ C ⟶ Y`. -/
theorem isPointSurjective_iff_surjective_tensorUnit {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] [HasTerminal C] {X Y : C} (f : X ⟶ Y) :
    IsPointSurjective f ↔ Function.Surjective (fun x : 𝟙_ C ⟶ X ↦ x ≫ f) := by
  let iso : ⊤_ C ≅ 𝟙_ C := Limits.terminalIsTerminal.uniqueUpToIso isTerminalTensorUnit
  rw [isPointSurjective_iff]
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := h (iso.hom ≫ y)
    refine ⟨iso.inv ≫ x, ?_⟩
    dsimp only
    rw [Category.assoc, hx, Iso.inv_hom_id_assoc]
  · intro h y
    obtain ⟨x, hx⟩ := h (iso.inv ≫ y)
    refine ⟨iso.hom ≫ x, ?_⟩
    dsimp only at hx
    rw [Category.assoc, hx, Iso.hom_inv_id_assoc]

end PointSurjectiveBridge

namespace CartesianMonoidalCategory

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- Single-endomorphism Lawvere diagonal lemma in any `CartesianMonoidalCategory`: if
`f : A ⊗ A ⟶ Y` and `h : Y ⟶ Y` satisfy that the diagonal composite
`lift (𝟙 A) (𝟙 A) ≫ f ≫ h` is represented by some global point `a : 𝟙_ C ⟶ A` in the sense
`lift (𝟙 A) (toUnit A ≫ a) ≫ f = ...`, then `y := lift a a ≫ f` is a global fixed point of `h`.
-/
theorem exists_fixedPoint_of_rep_diag {A Y : C} (f : A ⊗ A ⟶ Y) (h : Y ⟶ Y)
    (hrep : ∃ a : 𝟙_ C ⟶ A, lift (𝟙 A) (toUnit A ≫ a) ≫ f = lift (𝟙 A) (𝟙 A) ≫ f ≫ h) :
    ∃ a : 𝟙_ C ⟶ A, (lift a a ≫ f) ≫ h = lift a a ≫ f := by
  obtain ⟨a, ha⟩ := hrep
  refine ⟨a, ?_⟩
  have ha_pre := congrArg (fun k : A ⟶ Y ↦ a ≫ k) ha
  have hlhs : a ≫ lift (𝟙 A) (toUnit A ≫ a) ≫ f = lift a a ≫ f := by
    rw [← Category.assoc, comp_lift, comp_id, ← Category.assoc, comp_toUnit, toUnit_unit, id_comp]
  have hrhs : a ≫ lift (𝟙 A) (𝟙 A) ≫ f ≫ h = (lift a a ≫ f) ≫ h := by
    rw [← Category.assoc, comp_lift, comp_id, Category.assoc]
  exact (hrhs.symm.trans ha_pre.symm).trans hlhs

/-- **Lawvere's Fixed-Point Theorem** in a `CartesianMonoidalCategory`: if `f : A ⊗ A ⟶ Y` is
weakly point-surjective for morphisms `A ⟶ Y` (every `g : A ⟶ Y` equals
`lift (𝟙 A) (toUnit A ≫ a) ≫ f` for some global point `a : 𝟙_ C ⟶ A`), then every endomorphism
`h : Y ⟶ Y` has a global fixed point `y : 𝟙_ C ⟶ Y` (`y ≫ h = y`). -/
theorem exists_fixedPoint_of_representable {A Y : C} (f : A ⊗ A ⟶ Y)
    (hrep : ∀ g : A ⟶ Y, ∃ a : 𝟙_ C ⟶ A, lift (𝟙 A) (toUnit A ≫ a) ≫ f = g)
    (h : Y ⟶ Y) : ∃ y : 𝟙_ C ⟶ Y, y ≫ h = y := by
  obtain ⟨a, ha⟩ := exists_fixedPoint_of_rep_diag f h (hrep (lift (𝟙 A) (𝟙 A) ≫ f ≫ h))
  exact ⟨lift a a ≫ f, ha⟩

end CartesianMonoidalCategory

namespace CartesianClosed

open _root_.CategoryTheory.MonoidalClosed
open scoped _root_.CategoryTheory.CartesianClosed

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

private lemma lift_uncurry_eq_ev {X Y : C} [Closed X] (φ : X ⟶ (X ⟹ Y)) (x : 𝟙_ C ⟶ X) :
    lift x x ≫ uncurry φ = lift x (x ≫ φ) ≫ (ihom.ev X).app Y := by
  rw [uncurry_eq, lift_whiskerLeft_assoc]

private lemma uncurry_internalize_eq_rep {X Y : C} [Closed X] (φ : X ⟶ (X ⟹ Y))
    (g : X ⟶ Y) {x : 𝟙_ C ⟶ X} (hx : x ≫ φ = internalizeHom g) :
    lift (𝟙 X) (toUnit X ≫ x) ≫ uncurry φ = g := by
  have huncurry : uncurry (x ≫ φ) = fst X (𝟙_ C) ≫ g := by
    rw [hx, internalizeHom, uncurry_curry]
  have hpre : (ρ_ X).inv ≫ (X ◁ x) = lift (𝟙 X) (toUnit X ≫ x) := by
    ext <;> simp
  calc
    lift (𝟙 X) (toUnit X ≫ x) ≫ uncurry φ
        = ((ρ_ X).inv ≫ (X ◁ x)) ≫ uncurry φ := by rw [hpre]
    _ = (ρ_ X).inv ≫ ((X ◁ x) ≫ uncurry φ) := by rw [Category.assoc]
    _ = (ρ_ X).inv ≫ uncurry (x ≫ φ) := by rw [← uncurry_natural_left]
    _ = (ρ_ X).inv ≫ fst X (𝟙_ C) ≫ g := by rw [huncurry]
    _ = g := by rw [rightUnitor_inv_fst_assoc]

/-- Single-endomorphism Lawvere diagonal lemma in a cartesian closed setting: if `φ : X ⟶ (X ⟹ Y)`
is closed at the internalized diagonal of `h : Y ⟶ Y` (there exists `x : 𝟙_ C ⟶ X` with
`x ≫ φ = internalizeHom (lift (𝟙 X) (𝟙 X) ≫ uncurry φ ≫ h)`), then `lift x (x ≫ φ) ≫ ev` is a
global fixed point of `h`. -/
theorem exists_diagonal_fixedPoint_of_mem_range_points {X Y : C} [Closed X]
    (φ : X ⟶ (X ⟹ Y)) (h : Y ⟶ Y)
    (hmem : ∃ x : 𝟙_ C ⟶ X,
      x ≫ φ = internalizeHom (lift (𝟙 X) (𝟙 X) ≫ uncurry φ ≫ h)) :
    ∃ x : 𝟙_ C ⟶ X,
      (lift x (x ≫ φ) ≫ (ihom.ev X).app Y) ≫ h = lift x (x ≫ φ) ≫ (ihom.ev X).app Y := by
  obtain ⟨x, hx⟩ := hmem
  obtain ⟨a, ha⟩ := CartesianMonoidalCategory.exists_fixedPoint_of_rep_diag (uncurry φ) h
    ⟨x, uncurry_internalize_eq_rep φ _ hx⟩
  refine ⟨a, ?_⟩
  rwa [← lift_uncurry_eq_ev]

/-- **Lawvere's Fixed-Point Theorem (evaluation form)** in a cartesian closed setting: if
`φ : X ⟶ (X ⟹ Y)` is surjective on global points `𝟙_ C ⟶ (X ⟹ Y)`, then for every endomorphism
`h : Y ⟶ Y` there exist `x : 𝟙_ C ⟶ X` and `d = x ≫ φ : 𝟙_ C ⟶ (X ⟹ Y)` such that
`lift x d ≫ (ihom.ev X).app Y` is a fixed point of `h`. -/
theorem exists_diagonal_fixedPoint_of_surjective_points {X Y : C} [Closed X]
    (φ : X ⟶ (X ⟹ Y)) (hsurj : Function.Surjective (fun x : 𝟙_ C ⟶ X ↦ x ≫ φ))
    (h : Y ⟶ Y) :
    ∃ x : 𝟙_ C ⟶ X,
      (lift x (x ≫ φ) ≫ (ihom.ev X).app Y) ≫ h = lift x (x ≫ φ) ≫ (ihom.ev X).app Y :=
  exists_diagonal_fixedPoint_of_mem_range_points φ h (hsurj _)

/-- **Lawvere's Fixed-Point Theorem** in a cartesian closed setting: if `φ : X ⟶ (X ⟹ Y)` is
surjective on global points `𝟙_ C ⟶ (X ⟹ Y)`, then every endomorphism `h : Y ⟶ Y` admits a
global fixed point `y : 𝟙_ C ⟶ Y` (`y ≫ h = y`). -/
theorem exists_fixedPoint_of_surjective_points {X Y : C} [Closed X]
    (φ : X ⟶ (X ⟹ Y)) (hsurj : Function.Surjective (fun x : 𝟙_ C ⟶ X ↦ x ≫ φ))
    (h : Y ⟶ Y) : ∃ y : 𝟙_ C ⟶ Y, y ≫ h = y := by
  obtain ⟨x, hx⟩ := exists_diagonal_fixedPoint_of_surjective_points φ hsurj h
  exact ⟨lift x (x ≫ φ) ≫ (ihom.ev X).app Y, hx⟩

/-- **Lawvere's Fixed-Point Theorem (`IsPointSurjective` evaluation form)**: if `[HasTerminal C]`
and `φ : X ⟶ (X ⟹ Y)` satisfies `PaperLib.CategoryTheory.IsPointSurjective φ`, then for every
`h : Y ⟶ Y` there exists `x : 𝟙_ C ⟶ X` yielding a fixed point
`lift x (x ≫ φ) ≫ (ihom.ev X).app Y` of `h`. -/
theorem exists_diagonal_fixedPoint_of_isPointSurjective [HasTerminal C] {X Y : C} [Closed X]
    (φ : X ⟶ (X ⟹ Y)) (hsurj : IsPointSurjective φ) (h : Y ⟶ Y) :
    ∃ x : 𝟙_ C ⟶ X,
      (lift x (x ≫ φ) ≫ (ihom.ev X).app Y) ≫ h = lift x (x ≫ φ) ≫ (ihom.ev X).app Y :=
  exists_diagonal_fixedPoint_of_surjective_points φ
    ((isPointSurjective_iff_surjective_tensorUnit φ).mp hsurj) h

/-- **Lawvere's Fixed-Point Theorem (`IsPointSurjective` form)**: if `[HasTerminal C]` and
`φ : X ⟶ (X ⟹ Y)` satisfies `PaperLib.CategoryTheory.IsPointSurjective φ`, then every endomorphism
`h : Y ⟶ Y` has a global fixed point `y : 𝟙_ C ⟶ Y` (`y ≫ h = y`). -/
theorem exists_fixedPoint_of_isPointSurjective [HasTerminal C] {X Y : C} [Closed X]
    (φ : X ⟶ (X ⟹ Y)) (hsurj : IsPointSurjective φ) (h : Y ⟶ Y) :
    ∃ y : 𝟙_ C ⟶ Y, y ≫ h = y :=
  exists_fixedPoint_of_surjective_points φ
    ((isPointSurjective_iff_surjective_tensorUnit φ).mp hsurj) h

end CartesianClosed

namespace Types

/-- Single-endomorphism Lawvere diagonal lemma in `Type*` (explicit diagonal fixed point): if
`φ x = fun a ↦ h (φ a a)`, then `φ x x` is a fixed point of `h`. -/
theorem fixedPoint_of_eq_diag {X : Type u} {Y : Type v} {φ : X → (X → Y)} {h : Y → Y}
    {x : X} (hx : φ x = fun a ↦ h (φ a a)) : h (φ x x) = φ x x :=
  (congrFun hx x).symm

/-- Existential form of the single-endomorphism Lawvere diagonal lemma in `Type*`: if
`fun a ↦ h (φ a a)` lies in the range of `φ`, then `h` admits a fixed point `y : Y`. -/
theorem exists_fixedPoint_of_mem_range {X : Type u} {Y : Type v} (φ : X → (X → Y)) (h : Y → Y)
    (hmem : ∃ x : X, φ x = fun a ↦ h (φ a a)) : ∃ y : Y, h y = y :=
  let ⟨x, hx⟩ := hmem
  ⟨φ x x, fixedPoint_of_eq_diag hx⟩

/-- **Lawvere's Fixed-Point Theorem in `Type*`**: if `φ : X → (X → Y)` is surjective, then every
endofunction `h : Y → Y` has a fixed point `y : Y` (`h y = y`). -/
theorem exists_fixedPoint_of_surjective {X : Type u} {Y : Type v} (φ : X → (X → Y))
    (hsurj : Function.Surjective φ) (h : Y → Y) : ∃ y : Y, h y = y :=
  exists_fixedPoint_of_mem_range φ h (hsurj _)

/-- **Contrapositive diagonalization in `Type*`**: if `Y` admits a fixed-point-free endomorphism
`h : Y → Y`, then no map `φ : X → (X → Y)` can be surjective. -/
theorem not_surjective_of_exists_fixedPointFree {X : Type u} {Y : Type v}
    (hfree : ∃ h : Y → Y, ∀ y : Y, h y ≠ y) (φ : X → (X → Y)) :
    ¬ Function.Surjective φ := by
  obtain ⟨h, hh⟩ := hfree
  intro hsurj
  obtain ⟨y, hy⟩ := exists_fixedPoint_of_surjective φ hsurj h
  exact hh y hy

/-- **Cantor's Theorem** as a corollary of Lawvere's fixed-point theorem: for any type `X : Type u`,
there is no surjection `φ : X → (X → Prop)`. -/
theorem cantor_not_surjective {X : Type u} (φ : X → (X → Prop)) : ¬ Function.Surjective φ :=
  not_surjective_of_exists_fixedPointFree ⟨Not, fun _ hp ↦ not_iff_self (iff_of_eq hp)⟩ φ

end Types

section NonDegenerateExamples

open _root_.CategoryTheory.MonoidalClosed
open scoped _root_.CategoryTheory.CartesianClosed

private theorem nontrivial_fixedPoint_of_rep_diag_example :
    let h : ℕ → ℕ := fun n ↦ if n = 7 then 7 else n + 1
    let φ : Bool → (Bool → ℕ) := fun b a ↦ match b, a with
      | false, false => 7
      | false, true => 1
      | true, _ => 0
    (∀ n ≠ 7, h n ≠ n) ∧ ¬ Function.Surjective φ ∧
      φ false = (fun a ↦ h (φ a a)) ∧ h 7 = 7 := by
  intro h φ
  refine ⟨fun n hn heq ↦ ?_, fun hsurj ↦ ?_, funext fun a ↦ ?_, by simp [h]⟩
  · simp [h, hn] at heq
  · obtain ⟨b, hb⟩ := hsurj (fun _ ↦ 2)
    have h0 := congrFun hb false
    cases b <;> simp [φ] at h0
  · cases a <;> simp [h, φ]

private theorem cartesianClosed_endomorphism_without_fixedPoint_example :
    ∃ (X Y : Type u) (φ : X ⟶ (X ⟹ Y)) (h : Y ⟶ Y),
      Nontrivial X ∧ Nontrivial Y ∧
      ¬ IsPointSurjective φ ∧ ¬ ∃ y : 𝟙_ (Type u) ⟶ Y, y ≫ h = y := by
  let B := ULift.{u} Bool
  let φ : B ⟶ (B ⟹ B) := curry (TypeCat.ofHom fun _ : B ⊗ B ↦ ⟨true⟩)
  let h : B ⟶ B := TypeCat.ofHom fun b ↦ ⟨!b.down⟩
  have hne : (⟨true⟩ : B) ≠ ⟨false⟩ := fun e ↦ Bool.noConfusion (congrArg ULift.down e)
  refine ⟨B, B, φ, h, ⟨⟨⟨true⟩, ⟨false⟩, hne⟩⟩, ⟨⟨⟨true⟩, ⟨false⟩, hne⟩⟩, ?_, ?_⟩
  · intro hps
    let constFalse : ⊤_ (Type u) ⟶ B ⟹ B :=
      curry (TypeCat.ofHom fun _ : B ⊗ (⊤_ (Type u)) ↦ ⟨false⟩)
    obtain ⟨x, hx⟩ := hps constFalse
    have hx' : (B ◁ x) ≫ uncurry φ = uncurry constFalse := by
      rw [← uncurry_natural_left, show x ≫ φ = constFalse from hx]
    have heval := congrArg (fun k : B ⊗ (⊤_ (Type u)) ⟶ B ↦
      (k (⟨true⟩, Limits.terminal.from B ⟨true⟩)).down) hx'
    dsimp [φ, constFalse] at heval
    simp [uncurry_curry] at heval
  · rintro ⟨y, hy⟩
    have h0 := congrArg (fun f : 𝟙_ (Type u) ⟶ B ↦ (f PUnit.unit).down) hy
    dsimp [h] at h0
    cases hval : (y PUnit.unit).down <;> simp [hval] at h0

end NonDegenerateExamples

end CategoryTheory

end PaperLib
