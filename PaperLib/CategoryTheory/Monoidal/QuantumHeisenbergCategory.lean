/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.QuantumHeisenbergExpr

import Mathlib.Tactic.Ring

/-!
# The Presented Quantum Heisenberg Category

Over a commutative ring `R`, an integer central charge `k : ℤ`, and unit parameters `z t : Rˣ`,
this module constructs the **quantum Heisenberg category**
`CategoryTheory.Heisenberg.QuantumHeisenbergCat R k z t` (Brundan--Savage--Webster) as the
quotient of formal `R`-linear monoidal expressions `QuantExpr R k z t` by the defining
congruence `QuantRel R k z t`:

* **Objects**: strand words `w : Obj`, wrapped as `QuantumHeisenbergCat.of w`, with generating
  objects `objE` (upward strand) and `objF` (downward strand) and monoidal unit `of []`.
* **Morphisms**: quotient classes `Quot (@QuantRel R _ k z t X.obj Y.obj)` endowed with strict
  `R`-linear monoidal category structure (`Category`, `Preadditive`, `CategoryTheory.Linear R`,
  `MonoidalCategory`, `MonoidalPreadditive`, `MonoidalLinear R`, and `IsStrictMonoidal`).
* **Generating morphisms and defining relations**: invertible upward dot (`dot`, `dotInv`,
  `dotIso`, `dotPow`, `dotZPow`), invertible upward crossings (`posCrossing`, `negCrossing`,
  `crossingIso`), right adjunction unit/counit (`rightCup`, `rightCap`), right mates
  (`posRightCrossing`, `negRightCrossing`, `downDot`, `downDotInv`), and central-charge `k`
  inversion-matrix generators (`negLeftCrossing`, `leftCup` for `0 ≤ k`; `posLeftCrossing`,
  `leftCap` for `k < 0`), together with the skein, braid, dot-slide, zigzag, inversion, and
  curl/bubble relations.
* **Derived structural theorems**: the sideways skein identity
  `posRightCrossing - negRightCrossing = (z : R) • (rightCap ≫ rightCup)`, the explicit
  Sherman--Morrison inverse `posLeftCrossingZero` of `negRightCrossing` at central charge `k = 0`
  together with the alternate curl normalization `curl_zero_alt`, dot sliding around the
  rightward cup (`rightCup_comp_downDot`, `rightCup_comp_downDotInv`) and alternate negative
  curl (`curl_neg_right`), additive-functor biproduct isomorphism bridges (`isIso_map_inv_pos`,
  `isIso_map_inv_neg`), and non-vacuity witnesses (`nonempty`, `objE_ne_objF`,
  `objE_ne_tensorUnit`).

## Main declarations

* `CategoryTheory.Heisenberg.QuantumHeisenbergCat`: presented quantum Heisenberg category and
  its strict `R`-linear monoidal category instances.
* `CategoryTheory.Heisenberg.QuantumHeisenbergCat.homMk`, `homLift`, `hom_ind`, `hom_ind₂`:
  quotient projection, lifting, and induction principles for morphisms.
* `CategoryTheory.Heisenberg.QuantumHeisenbergCat.dot`, `dotInv`, `dotIso`, `dotPow`, `dotZPow`,
  `posCrossing`, `negCrossing`, `crossingIso`, `rightCup`, `rightCap`, `posRightCrossing`,
  `negRightCrossing`, `downDot`, `downDotInv`, `negLeftCrossing`, `leftCup`, `posLeftCrossing`,
  `leftCap`: generating and derived morphisms.
* `CategoryTheory.Heisenberg.QuantumHeisenbergCat.skein_relation`, `braid_relation`, `dot_slide`,
  `right_zigzag_E`, `right_zigzag_F`, `inv_pos_EF`, `inv_neg_FE`, `curl_pos`, `curl_neg`,
  `curl_zero`: defining relation theorems.
* `CategoryTheory.Heisenberg.QuantumHeisenbergCat.posRightCrossing_sub_negRightCrossing`,
  `posLeftCrossingZero`, `negRightCrossing_comp_posLeftCrossingZero`,
  `posLeftCrossingZero_comp_negRightCrossing`, `curl_zero_alt`, `rightCup_comp_downDotInv`,
  `curl_neg_right`, `isIso_map_inv_pos`, `isIso_map_inv_neg`: derived algebraic and categorical
  theorems.
-/

public section

namespace CategoryTheory.Heisenberg

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u v w

/-! ### 1. The Presented Quantum Heisenberg Category -/

/-- Objects of the quantum Heisenberg category of central charge `k : ℤ` and unit parameters
`z, t : Rˣ` over `R`, wrapping a strand word `obj : Obj`. -/
@[ext]
structure QuantumHeisenbergCat (R : Type u) [CommRing R] (k : ℤ) (z t : Rˣ) : Type where of ::
  /-- The underlying word of strand orientations. -/
  obj : Obj

namespace QuantumHeisenbergCat

variable {R : Type u} [CommRing R] {k : ℤ} {z t : Rˣ}

/-- Extracting `obj` from `of w` recovers `w`. -/
@[simp]
theorem obj_of (w : Obj) : (of w : QuantumHeisenbergCat R k z t).obj = w := rfl

/-- Reconstructing `of X.obj` recovers `X`. -/
@[simp]
theorem of_obj (X : QuantumHeisenbergCat R k z t) : of X.obj = X := rfl

/-- Category structure on `QuantumHeisenbergCat R k z t`. -/
instance instCategory : Category.{u} (QuantumHeisenbergCat R k z t) where
  Hom X Y := Quot (@QuantRel R _ k z t X.obj Y.obj)
  id X := Quot.mk _ (.id X.obj)
  comp f g :=
    Quot.lift₂ (fun f' g' ↦ Quot.mk _ (.comp f' g'))
      (fun f' _ _ h ↦ Quot.sound (.comp_right f' h))
      (fun _ _ g' h ↦ Quot.sound (.comp_left g' h)) f g
  id_comp f := by
    induction f using Quot.ind with | _ f' => exact Quot.sound (.id_comp f')
  comp_id f := by
    induction f using Quot.ind with | _ f' => exact Quot.sound (.comp_id f')
  assoc f g h := by
    induction f using Quot.ind with | _ f' =>
    induction g using Quot.ind with | _ g' =>
    induction h using Quot.ind with | _ h' =>
    exact Quot.sound (.comp_assoc f' g' h')

/-- Preadditive structure on `QuantumHeisenbergCat R k z t`. -/
instance instPreadditive : Preadditive (QuantumHeisenbergCat R k z t) where
  homGroup X Y :=
    let _ : Add (X ⟶ Y) :=
      ⟨Quot.lift₂ (fun f' g' ↦ Quot.mk _ (.add f' g'))
        (fun f' _ _ h ↦ Quot.sound (.add_right f' h))
        (fun _ _ g' h ↦ Quot.sound (.add_left g' h))⟩
    let _ : Zero (X ⟶ Y) := ⟨Quot.mk _ (.zero X.obj Y.obj)⟩
    let _ : Neg (X ⟶ Y) :=
      ⟨Quot.lift (fun f' ↦ Quot.mk _ (.neg f'))
        (fun _ _ h ↦ Quot.sound (.neg_congr h))⟩
    { add := (· + ·)
      zero := 0
      neg := (- ·)
      nsmul := nsmulRec
      zsmul := zsmulRec
      add_assoc := fun f g h ↦ by
        induction f using Quot.ind with | _ f' =>
        induction g using Quot.ind with | _ g' =>
        induction h using Quot.ind with | _ h' =>
        exact Quot.sound (.add_assoc f' g' h')
      zero_add := fun f ↦ by
        induction f using Quot.ind with | _ f' => exact Quot.sound (.zero_add f')
      add_zero := fun f ↦ by
        induction f using Quot.ind with | _ f' =>
        exact (Quot.sound (.add_comm f' (.zero X.obj Y.obj))).trans (Quot.sound (.zero_add f'))
      add_comm := fun f g ↦ by
        induction f using Quot.ind with | _ f' =>
        induction g using Quot.ind with | _ g' =>
        exact Quot.sound (.add_comm f' g')
      neg_add_cancel := fun f ↦ by
        induction f using Quot.ind with | _ f' => exact Quot.sound (.neg_add_cancel f') }
  add_comp _ _ _ f g h := by
    induction f using Quot.ind with | _ f' =>
    induction g using Quot.ind with | _ g' =>
    induction h using Quot.ind with | _ h' =>
    exact Quot.sound (.add_comp f' g' h')
  comp_add _ _ _ f g h := by
    induction f using Quot.ind with | _ f' =>
    induction g using Quot.ind with | _ g' =>
    induction h using Quot.ind with | _ h' =>
    exact Quot.sound (.comp_add f' g' h')

/-- `R`-linear category structure on `QuantumHeisenbergCat R k z t`. -/
instance instLinear : CategoryTheory.Linear R (QuantumHeisenbergCat R k z t) where
  homModule X Y :=
    { smul := fun r ↦ Quot.lift (fun f' ↦ Quot.mk _ (.smul r f'))
        (fun _ _ h ↦ Quot.sound (.smul_congr r h))
      one_smul := fun f ↦ by
        induction f using Quot.ind with | _ f' => exact Quot.sound (.one_smul f')
      mul_smul := fun r s f ↦ by
        induction f using Quot.ind with | _ f' => exact Quot.sound (.mul_smul r s f')
      smul_zero := fun r ↦ Quot.sound (.smul_zero r)
      smul_add := fun r f g ↦ by
        induction f using Quot.ind with | _ f' =>
        induction g using Quot.ind with | _ g' =>
        exact Quot.sound (.smul_add r f' g')
      add_smul := fun r s f ↦ by
        induction f using Quot.ind with | _ f' => exact Quot.sound (.add_smul r s f')
      zero_smul := fun f ↦ by
        induction f using Quot.ind with | _ f' => exact Quot.sound (.zero_smul f') }
  smul_comp _ _ _ r f g := by
    induction f using Quot.ind with | _ f' =>
    induction g using Quot.ind with | _ g' =>
    exact Quot.sound (.smul_comp r f' g')
  comp_smul _ _ _ f r g := by
    induction f using Quot.ind with | _ f' =>
    induction g using Quot.ind with | _ g' =>
    exact Quot.sound (.comp_smul f' r g')

/-- Quotient projection sending a formal expression to a morphism in
`QuantumHeisenbergCat R k z t`. -/
def homMk {a b : Obj} (f : QuantExpr R k z t a b) :
    (of a : QuantumHeisenbergCat R k z t) ⟶ of b :=
  Quot.mk _ f

/-- Unfolding lemma for `homMk`. -/
theorem homMk_def {a b : Obj} (f : QuantExpr R k z t a b) :
    (homMk f : (of a : QuantumHeisenbergCat R k z t) ⟶ of b) = Quot.mk _ f := by rfl

/-- Two formal expressions related by `QuantRel` represent the same morphism. -/
theorem homMk_sound {a b : Obj} {e₁ e₂ : QuantExpr R k z t a b}
    (h : QuantRel R k z t e₁ e₂) :
    (homMk e₁ : (of a : QuantumHeisenbergCat R k z t) ⟶ of b) = homMk e₂ :=
  Quot.sound h

@[simp]
theorem homMk_id (a : Obj) :
    (homMk (.id a) : (of a : QuantumHeisenbergCat R k z t) ⟶ of a) = 𝟙 (of a) := by rfl

@[simp]
theorem homMk_comp {a b c : Obj} (f : QuantExpr R k z t a b) (g : QuantExpr R k z t b c) :
    (homMk (.comp f g) : (of a : QuantumHeisenbergCat R k z t) ⟶ of c) =
      homMk f ≫ homMk g := by rfl

@[simp]
theorem homMk_zero (a b : Obj) :
    (homMk (.zero a b) : (of a : QuantumHeisenbergCat R k z t) ⟶ of b) = 0 := by rfl

@[simp]
theorem homMk_add {a b : Obj} (f g : QuantExpr R k z t a b) :
    (homMk (.add f g) : (of a : QuantumHeisenbergCat R k z t) ⟶ of b) =
      homMk f + homMk g := by rfl

@[simp]
theorem homMk_neg {a b : Obj} (f : QuantExpr R k z t a b) :
    (homMk (.neg f) : (of a : QuantumHeisenbergCat R k z t) ⟶ of b) = -homMk f := by rfl

/-- `homMk` converts `.add f (.neg g)` to subtraction `homMk f - homMk g`. -/
theorem homMk_sub {a b : Obj} (f g : QuantExpr R k z t a b) :
    (homMk (.add f (.neg g)) : (of a : QuantumHeisenbergCat R k z t) ⟶ of b) =
      homMk f - homMk g := by
  rw [homMk_add, homMk_neg, sub_eq_add_neg]

@[simp]
theorem homMk_smul {a b : Obj} (r : R) (f : QuantExpr R k z t a b) :
    (homMk (.smul r f) : (of a : QuantumHeisenbergCat R k z t) ⟶ of b) = r • homMk f := by rfl

@[simp]
theorem homMk_finSum {a b : Obj} (n : ℕ) (f : Fin n → QuantExpr R k z t a b) :
    (homMk (QuantExpr.finSum n f) : (of a : QuantumHeisenbergCat R k z t) ⟶ of b) =
      ∑ r : Fin n, homMk (f r) := by
  induction n with
  | zero => simp
  | succ n ih => rw [QuantExpr.finSum_succ, homMk_add, ih, Fin.sum_univ_castSucc]

/-- Lift a relation-respecting map on formal expressions to morphisms in
`QuantumHeisenbergCat R k z t`. -/
def homLift {α : Sort*} {X Y : QuantumHeisenbergCat R k z t}
    (f : QuantExpr R k z t X.obj Y.obj → α)
    (hf : ∀ g₁ g₂, QuantRel R k z t g₁ g₂ → f g₁ = f g₂) : (X ⟶ Y) → α :=
  Quot.lift f hf

/-- Unfolding lemma for `homLift`. -/
theorem homLift_def {α : Sort*} {X Y : QuantumHeisenbergCat R k z t}
    (f : QuantExpr R k z t X.obj Y.obj → α)
    (hf : ∀ g₁ g₂, QuantRel R k z t g₁ g₂ → f g₁ = f g₂) :
    homLift f hf = Quot.lift f hf := by rfl

@[simp]
theorem homLift_homMk {α : Sort*} {a b : Obj} (f : QuantExpr R k z t a b → α)
    (hf : ∀ g₁ g₂, QuantRel R k z t g₁ g₂ → f g₁ = f g₂) (e : QuantExpr R k z t a b) :
    homLift (X := of a) (Y := of b) f hf (homMk e) = f e := by rfl

/-- Induction principle for morphisms in `QuantumHeisenbergCat R k z t`. -/
theorem hom_ind {X Y : QuantumHeisenbergCat R k z t} {motive : (X ⟶ Y) → Prop}
    (h : ∀ e : QuantExpr R k z t X.obj Y.obj, motive (homMk e)) (f : X ⟶ Y) : motive f :=
  Quot.ind h f

/-- Binary induction principle for pairs of morphisms in `QuantumHeisenbergCat R k z t`. -/
theorem hom_ind₂ {X₁ Y₁ X₂ Y₂ : QuantumHeisenbergCat R k z t}
    {motive : (X₁ ⟶ Y₁) → (X₂ ⟶ Y₂) → Prop}
    (h : ∀ (e₁ : QuantExpr R k z t X₁.obj Y₁.obj) (e₂ : QuantExpr R k z t X₂.obj Y₂.obj),
      motive (homMk e₁) (homMk e₂))
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : motive f g := by
  induction f using Quot.ind with | _ e₁ =>
  induction g using Quot.ind with | _ e₂ =>
  exact h e₁ e₂

private theorem homMk_cast {a b a' b' : Obj} (ha : a = a') (hb : b = b')
    (f : QuantExpr R k z t a b) :
    (homMk (f.cast ha hb) : (of a' : QuantumHeisenbergCat R k z t) ⟶ of b') =
      eqToHom (congrArg of ha.symm) ≫ homMk f ≫ eqToHom (congrArg of hb) := by
  subst ha hb; simp

/-- Horizontal tensor product of morphisms in `QuantumHeisenbergCat R k z t`. -/
@[expose]
def tensorHomQ {X₁ Y₁ X₂ Y₂ : QuantumHeisenbergCat R k z t}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (of (X₁.obj ++ X₂.obj) : QuantumHeisenbergCat R k z t) ⟶ of (Y₁.obj ++ Y₂.obj) :=
  Quot.lift₂ (fun f' g' ↦ Quot.mk _ (.tensor f' g'))
    (fun f' _ _ h ↦ Quot.sound (.tensor_right f' h))
    (fun _ _ g' h ↦ Quot.sound (.tensor_left g' h)) f g

private theorem tensorHomQ_eqToHom_id {X X' Y : QuantumHeisenbergCat R k z t} (h : X = X') :
    tensorHomQ (eqToHom h) (𝟙 Y) =
      eqToHom (congrArg (fun Z : QuantumHeisenbergCat R k z t ↦ of (Z.obj ++ Y.obj)) h) := by
  subst h; exact Quot.sound (.id_tensor_id X.obj Y.obj)

private theorem tensorHomQ_id_eqToHom {X Y Y' : QuantumHeisenbergCat R k z t} (h : Y = Y') :
    tensorHomQ (𝟙 X) (eqToHom h) =
      eqToHom (congrArg (fun Z : QuantumHeisenbergCat R k z t ↦ of (X.obj ++ Z.obj)) h) := by
  subst h; exact Quot.sound (.id_tensor_id X.obj Y.obj)

/-- Strict monoidal category structure on `QuantumHeisenbergCat R k z t`. -/
instance instMonoidalCategory : MonoidalCategory (QuantumHeisenbergCat R k z t) :=
  let _ : MonoidalCategoryStruct (QuantumHeisenbergCat R k z t) :=
    { tensorObj := fun X Y ↦ of (X.obj ++ Y.obj)
      tensorUnit := of unitObj
      tensorHom := fun f g ↦ tensorHomQ f g
      whiskerLeft := fun X _ _ f ↦ tensorHomQ (𝟙 X) f
      whiskerRight := fun f Y ↦ tensorHomQ f (𝟙 Y)
      associator := fun X Y Z ↦ eqToIso (congrArg of (List.append_assoc X.obj Y.obj Z.obj))
      leftUnitor := fun X ↦ eqToIso (congrArg of (List.nil_append X.obj))
      rightUnitor := fun X ↦ eqToIso (congrArg of (List.append_nil X.obj)) }
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y ↦ Quot.sound (.id_tensor_id X.obj Y.obj))
    (id_tensorHom := by intros; rfl)
    (tensorHom_id := by intros; rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦ by
      induction f₁ using Quot.ind with | _ f₁' =>
      induction g₁ using Quot.ind with | _ g₁' =>
      induction f₂ using Quot.ind with | _ f₂' =>
      induction g₂ using Quot.ind with | _ g₂' =>
      exact Quot.sound (.interchange f₁' g₁' f₂' g₂'))
    (associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ ↦ by
      induction f₁ using Quot.ind with | _ f₁' =>
      induction f₂ using Quot.ind with | _ f₂' =>
      induction f₃ using Quot.ind with | _ f₃' =>
      change homMk (.tensor (.tensor f₁' f₂') f₃') ≫
          eqToHom (congrArg of (List.append_assoc Y₁.obj Y₂.obj Y₃.obj)) =
        eqToHom (congrArg of (List.append_assoc X₁.obj X₂.obj X₃.obj)) ≫
          homMk (.tensor f₁' (.tensor f₂' f₃'))
      rw [homMk_sound (.tensor_assoc f₁' f₂' f₃'), homMk_cast]; simp)
    (leftUnitor_naturality := fun f ↦ by
      induction f using Quot.ind with | _ f' =>
      change homMk (.tensor (.id unitObj) f') ≫ eqToHom rfl = eqToHom rfl ≫ homMk f'
      rw [homMk_sound (.tensor_unit_left f')]; simp)
    (rightUnitor_naturality := fun {X Y} f ↦ by
      induction f using Quot.ind with | _ f' =>
      change homMk (.tensor f' (.id unitObj)) ≫ eqToHom (congrArg of (List.append_nil Y.obj)) =
        eqToHom (congrArg of (List.append_nil X.obj)) ≫ homMk f'
      rw [homMk_sound (.tensor_unit_right f'), homMk_cast]; simp)
    (pentagon := fun W X Y Z ↦ by
      change tensorHomQ (eqToHom (congrArg of (List.append_assoc W.obj X.obj Y.obj))) (𝟙 Z) ≫
          eqToHom (congrArg of (List.append_assoc W.obj (X.obj ++ Y.obj) Z.obj)) ≫
          tensorHomQ (𝟙 W) (eqToHom (congrArg of (List.append_assoc X.obj Y.obj Z.obj))) =
        eqToHom (congrArg of (List.append_assoc (W.obj ++ X.obj) Y.obj Z.obj)) ≫
          eqToHom (congrArg of (List.append_assoc W.obj X.obj (Y.obj ++ Z.obj)))
      rw [tensorHomQ_eqToHom_id, tensorHomQ_id_eqToHom]; simp)
    (triangle := fun X Y ↦ by
      change eqToHom (congrArg of (List.append_assoc X.obj [] Y.obj)) ≫
          tensorHomQ (𝟙 X) (eqToHom (congrArg of (List.nil_append Y.obj))) =
        tensorHomQ (eqToHom (congrArg of (List.append_nil X.obj))) (𝟙 Y)
      rw [tensorHomQ_id_eqToHom, tensorHomQ_eqToHom_id]; simp)

@[simp]
theorem tensorObj_obj (X Y : QuantumHeisenbergCat R k z t) :
    (X ⊗ Y).obj = X.obj ++ Y.obj := rfl

@[simp]
theorem tensorUnit_obj : (𝟙_ (QuantumHeisenbergCat R k z t)).obj = [] := rfl

/-- Unfolding lemma for `tensorHomQ`. -/
theorem tensorHomQ_def {X₁ Y₁ X₂ Y₂ : QuantumHeisenbergCat R k z t}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    tensorHomQ f g = f ⊗ₘ g := rfl

@[simp]
theorem homMk_tensor {a₁ b₁ a₂ b₂ : Obj}
    (f : QuantExpr R k z t a₁ b₁) (g : QuantExpr R k z t a₂ b₂) :
    (homMk (.tensor f g) : (of (a₁ ++ a₂) : QuantumHeisenbergCat R k z t) ⟶ of (b₁ ++ b₂)) =
      (homMk f : of a₁ ⟶ of b₁) ⊗ₘ (homMk g : of a₂ ⟶ of b₂) := by rfl

/-- Monoidal preadditive structure on `QuantumHeisenbergCat R k z t`. -/
instance instMonoidalPreadditive : MonoidalPreadditive (QuantumHeisenbergCat R k z t) where
  whiskerLeft_zero {X Y Z} := by
    have h0 : (0 : Y ⟶ Z) = (0 : R) • (0 : Y ⟶ Z) := by simp
    change tensorHomQ (𝟙 X) (0 : Y ⟶ Z) = 0
    rw [h0]
    exact (Quot.sound (.tensor_smul (.id X.obj) 0 (.zero Y.obj Z.obj))).trans
      (Quot.sound (.zero_smul _))
  zero_whiskerRight {X Y Z} := by
    have h0 : (0 : Y ⟶ Z) = (0 : R) • (0 : Y ⟶ Z) := by simp
    change tensorHomQ (0 : Y ⟶ Z) (𝟙 X) = 0
    rw [h0]
    exact (Quot.sound (.smul_tensor 0 (.zero Y.obj Z.obj) (.id X.obj))).trans
      (Quot.sound (.zero_smul _))
  whiskerLeft_add {X _ _} f g := by
    induction f using Quot.ind with | _ f' =>
    induction g using Quot.ind with | _ g' =>
    exact Quot.sound (.tensor_add (.id X.obj) f' g')
  add_whiskerRight {X _ _} f g := by
    induction f using Quot.ind with | _ f' =>
    induction g using Quot.ind with | _ g' =>
    exact Quot.sound (.add_tensor f' g' (.id X.obj))

/-- `R`-linear monoidal structure on `QuantumHeisenbergCat R k z t`. -/
instance instMonoidalLinear : MonoidalLinear R (QuantumHeisenbergCat R k z t) where
  whiskerLeft_smul X _ _ r f := by
    induction f using Quot.ind with | _ f' =>
    exact Quot.sound (.tensor_smul (.id X.obj) r f')
  smul_whiskerRight r _ _ f X := by
    induction f using Quot.ind with | _ f' =>
    exact Quot.sound (.smul_tensor r f' (.id X.obj))

/-- `QuantumHeisenbergCat R k z t` is a strict monoidal category. -/
instance instIsStrictMonoidal : IsStrictMonoidal (QuantumHeisenbergCat R k z t) where
  tensorObj_assoc X Y Z := congrArg of (List.append_assoc X.obj Y.obj Z.obj)
  tensorUnit_tensorObj X := congrArg of (List.nil_append X.obj)
  tensorObj_tensorUnit X := congrArg of (List.append_nil X.obj)
  associator_eq_eqToIso _ _ _ := rfl
  leftUnitor_eq_eqToIso _ := rfl
  rightUnitor_eq_eqToIso _ := rfl

/-! ### 2. Generating and Derived Morphisms -/

/-- The upward generating object `E` in `QuantumHeisenbergCat R k z t`. -/
abbrev objE : QuantumHeisenbergCat R k z t := of E

/-- The downward generating object `F` in `QuantumHeisenbergCat R k z t`. -/
abbrev objF : QuantumHeisenbergCat R k z t := of F

/-- The upward dot endomorphism `E ⟶ E`. -/
def dot : (objE : QuantumHeisenbergCat R k z t) ⟶ objE :=
  homMk (.gen .dot)

/-- Unfolding lemma for `dot`. -/
theorem dot_def :
    (dot : (objE : QuantumHeisenbergCat R k z t) ⟶ objE) = homMk (.gen .dot) := by rfl

/-- The inverse upward dot endomorphism `E ⟶ E`. -/
def dotInv : (objE : QuantumHeisenbergCat R k z t) ⟶ objE :=
  homMk (.gen .dotInv)

/-- Unfolding lemma for `dotInv`. -/
theorem dotInv_def :
    (dotInv : (objE : QuantumHeisenbergCat R k z t) ⟶ objE) = homMk (.gen .dotInv) := by rfl

/-- The `n`-th natural power of `dot`. -/
abbrev dotPow (n : ℕ) : (objE : QuantumHeisenbergCat R k z t) ⟶ objE :=
  DegenerateHeisenbergCat.dotPowOf dot n

/-- The `n`-th natural power of `dotInv`. -/
abbrev dotInvPow (n : ℕ) : (objE : QuantumHeisenbergCat R k z t) ⟶ objE :=
  DegenerateHeisenbergCat.dotPowOf dotInv n

@[simp]
theorem homMk_dotPow (n : ℕ) :
    (homMk (QuantExpr.dotPow n) : (objE : QuantumHeisenbergCat R k z t) ⟶ objE) = dotPow n := by
  induction n with
  | zero =>
    rw [QuantExpr.dotPow_zero, homMk_id]
    exact (DegenerateHeisenbergCat.dotPowOf_zero _).symm
  | succ n ih =>
    rw [QuantExpr.dotPow_succ, homMk_comp, ih]
    dsimp only [dotPow]
    rw [DegenerateHeisenbergCat.dotPowOf_succ, dot_def]

@[simp]
theorem homMk_dotInvPow (n : ℕ) :
    (homMk (QuantExpr.dotInvPow n) : (objE : QuantumHeisenbergCat R k z t) ⟶ objE) =
      dotInvPow n := by
  induction n with
  | zero =>
    rw [QuantExpr.dotInvPow_zero, homMk_id]
    exact (DegenerateHeisenbergCat.dotPowOf_zero _).symm
  | succ n ih =>
    rw [QuantExpr.dotInvPow_succ, homMk_comp, ih]
    dsimp only [dotInvPow]
    rw [DegenerateHeisenbergCat.dotPowOf_succ, dotInv_def]

/-- Integer power `x^n` of the upward dot endomorphism. -/
def dotZPow : ℤ → ((objE : QuantumHeisenbergCat R k z t) ⟶ objE)
  | .ofNat n => dotPow n
  | .negSucc n => dotInvPow (n + 1)

@[simp]
theorem dotZPow_ofNat (n : ℕ) :
    (dotZPow (n : ℤ) : (objE : QuantumHeisenbergCat R k z t) ⟶ objE) = dotPow n := by rfl

@[simp]
theorem dotZPow_negSucc (n : ℕ) :
    (dotZPow (Int.negSucc n) : (objE : QuantumHeisenbergCat R k z t) ⟶ objE) =
      dotInvPow (n + 1) := by rfl

@[simp]
theorem homMk_dotZPow (n : ℤ) :
    (homMk (QuantExpr.dotZPow n) : (objE : QuantumHeisenbergCat R k z t) ⟶ objE) =
      dotZPow n := by
  cases n with
  | ofNat n =>
    change (homMk (QuantExpr.dotZPow (n : ℤ)) : (objE : QuantumHeisenbergCat R k z t) ⟶ objE) =
      dotZPow (n : ℤ)
    rw [QuantExpr.dotZPow_ofNat, dotZPow_ofNat]
    exact homMk_dotPow n
  | negSucc n => rw [QuantExpr.dotZPow_negSucc, dotZPow_negSucc]; exact homMk_dotInvPow (n + 1)

/-- The positive upward crossing `E ⊗ E ⟶ E ⊗ E`. -/
def posCrossing : (objE ⊗ objE : QuantumHeisenbergCat R k z t) ⟶ objE ⊗ objE :=
  homMk (.gen .posCrossing)

/-- Unfolding lemma for `posCrossing`. -/
theorem posCrossing_def :
    (posCrossing : (objE ⊗ objE : QuantumHeisenbergCat R k z t) ⟶ objE ⊗ objE) =
      homMk (.gen .posCrossing) := by rfl

/-- The negative upward crossing `E ⊗ E ⟶ E ⊗ E`. -/
def negCrossing : (objE ⊗ objE : QuantumHeisenbergCat R k z t) ⟶ objE ⊗ objE :=
  homMk (.gen .negCrossing)

/-- Unfolding lemma for `negCrossing`. -/
theorem negCrossing_def :
    (negCrossing : (objE ⊗ objE : QuantumHeisenbergCat R k z t) ⟶ objE ⊗ objE) =
      homMk (.gen .negCrossing) := by rfl

/-- The rightward cup `𝟙 ⟶ F ⊗ E`. -/
def rightCup : 𝟙_ (QuantumHeisenbergCat R k z t) ⟶ objF ⊗ objE :=
  homMk (.gen .rightCup)

/-- Unfolding lemma for `rightCup`. -/
theorem rightCup_def :
    (rightCup : 𝟙_ (QuantumHeisenbergCat R k z t) ⟶ objF ⊗ objE) =
      homMk (.gen .rightCup) := by rfl

/-- The rightward cap `E ⊗ F ⟶ 𝟙`. -/
def rightCap : (objE ⊗ objF : QuantumHeisenbergCat R k z t) ⟶ 𝟙_ (QuantumHeisenbergCat R k z t) :=
  homMk (.gen .rightCap)

/-- Unfolding lemma for `rightCap`. -/
theorem rightCap_def :
    (rightCap : (objE ⊗ objF : QuantumHeisenbergCat R k z t) ⟶
      𝟙_ (QuantumHeisenbergCat R k z t)) = homMk (.gen .rightCap) := by rfl

/-- The positive rightward sideways crossing `E ⊗ F ⟶ F ⊗ E`. -/
def posRightCrossing : (objE ⊗ objF : QuantumHeisenbergCat R k z t) ⟶ objF ⊗ objE :=
  homMk QuantExpr.posRightCrossingExpr

/-- Unfolding lemma for `posRightCrossing`. -/
theorem posRightCrossing_def :
    (posRightCrossing : (objE ⊗ objF : QuantumHeisenbergCat R k z t) ⟶ objF ⊗ objE) =
      homMk QuantExpr.posRightCrossingExpr := by rfl

/-- The negative rightward sideways crossing `E ⊗ F ⟶ F ⊗ E`. -/
def negRightCrossing : (objE ⊗ objF : QuantumHeisenbergCat R k z t) ⟶ objF ⊗ objE :=
  homMk QuantExpr.negRightCrossingExpr

/-- Unfolding lemma for `negRightCrossing`. -/
theorem negRightCrossing_def :
    (negRightCrossing : (objE ⊗ objF : QuantumHeisenbergCat R k z t) ⟶ objF ⊗ objE) =
      homMk QuantExpr.negRightCrossingExpr := by rfl

/-- The downward dot endomorphism `F ⟶ F` (right mate of `dot`). -/
def downDot : (objF : QuantumHeisenbergCat R k z t) ⟶ objF :=
  homMk QuantExpr.downDotExpr

/-- Unfolding lemma for `downDot`. -/
theorem downDot_def :
    (downDot : (objF : QuantumHeisenbergCat R k z t) ⟶ objF) =
      homMk QuantExpr.downDotExpr := by rfl

/-- The inverse downward dot endomorphism `F ⟶ F` (right mate of `dotInv`). -/
def downDotInv : (objF : QuantumHeisenbergCat R k z t) ⟶ objF :=
  homMk QuantExpr.downDotInvExpr

/-- Unfolding lemma for `downDotInv`. -/
theorem downDotInv_def :
    (downDotInv : (objF : QuantumHeisenbergCat R k z t) ⟶ objF) =
      homMk QuantExpr.downDotInvExpr := by rfl

/-- The negative leftward crossing `F ⊗ E ⟶ E ⊗ F` when `0 ≤ k`. -/
def negLeftCrossing (hk : 0 ≤ k) : (objF ⊗ objE : QuantumHeisenbergCat R k z t) ⟶ objE ⊗ objF :=
  homMk (.gen (.negLeftCrossing hk))

/-- Unfolding lemma for `negLeftCrossing`. -/
theorem negLeftCrossing_def (hk : 0 ≤ k) :
    (negLeftCrossing hk : (objF ⊗ objE : QuantumHeisenbergCat R k z t) ⟶ objE ⊗ objF) =
      homMk (.gen (.negLeftCrossing hk)) := by rfl

/-- The `r`-th leftward cup `𝟙 ⟶ E ⊗ F` when `0 ≤ k`. -/
def leftCup (hk : 0 ≤ k) (r : Fin k.toNat) :
    𝟙_ (QuantumHeisenbergCat R k z t) ⟶ objE ⊗ objF :=
  homMk (.gen (.leftCup hk r))

/-- Unfolding lemma for `leftCup`. -/
theorem leftCup_def (hk : 0 ≤ k) (r : Fin k.toNat) :
    (leftCup hk r : 𝟙_ (QuantumHeisenbergCat R k z t) ⟶ objE ⊗ objF) =
      homMk (.gen (.leftCup hk r)) := by rfl

/-- The positive leftward crossing `F ⊗ E ⟶ E ⊗ F` when `k < 0`. -/
def posLeftCrossing (hk : k < 0) : (objF ⊗ objE : QuantumHeisenbergCat R k z t) ⟶ objE ⊗ objF :=
  homMk (.gen (.posLeftCrossing hk))

/-- Unfolding lemma for `posLeftCrossing`. -/
theorem posLeftCrossing_def (hk : k < 0) :
    (posLeftCrossing hk : (objF ⊗ objE : QuantumHeisenbergCat R k z t) ⟶ objE ⊗ objF) =
      homMk (.gen (.posLeftCrossing hk)) := by rfl

/-- The `r`-th leftward cap `F ⊗ E ⟶ 𝟙` when `k < 0`. -/
def leftCap (hk : k < 0) (r : Fin (-k).toNat) :
    (objF ⊗ objE : QuantumHeisenbergCat R k z t) ⟶ 𝟙_ (QuantumHeisenbergCat R k z t) :=
  homMk (.gen (.leftCap hk r))

/-- Unfolding lemma for `leftCap`. -/
theorem leftCap_def (hk : k < 0) (r : Fin (-k).toNat) :
    (leftCap hk r : (objF ⊗ objE : QuantumHeisenbergCat R k z t) ⟶
      𝟙_ (QuantumHeisenbergCat R k z t)) = homMk (.gen (.leftCap hk r)) := by rfl

/-! ### 3. Defining Relation Theorems -/

/-- `dot ≫ dotInv = 𝟙 E`. -/
@[simp]
theorem dot_comp_dotInv :
    (dot : (objE : QuantumHeisenbergCat R k z t) ⟶ objE) ≫ dotInv = 𝟙 objE :=
  homMk_sound (.dot_comp_dotInv (R := R) (k := k) (z := z) (t := t))

/-- `dotInv ≫ dot = 𝟙 E`. -/
@[simp]
theorem dotInv_comp_dot :
    (dotInv : (objE : QuantumHeisenbergCat R k z t) ⟶ objE) ≫ dot = 𝟙 objE :=
  homMk_sound (.dotInv_comp_dot (R := R) (k := k) (z := z) (t := t))

/-- The upward dot packaged as an automorphism `objE ≅ objE`. -/
def dotIso : (objE : QuantumHeisenbergCat R k z t) ≅ objE where
  hom := dot
  inv := dotInv
  hom_inv_id := dot_comp_dotInv
  inv_hom_id := dotInv_comp_dot

@[simp]
theorem dotIso_hom : (dotIso : (objE : QuantumHeisenbergCat R k z t) ≅ objE).hom = dot := by rfl

@[simp]
theorem dotIso_inv : (dotIso : (objE : QuantumHeisenbergCat R k z t) ≅ objE).inv = dotInv := by rfl

/-- `posCrossing ≫ negCrossing = 𝟙 (E ⊗ E)`. -/
@[simp]
theorem posCrossing_comp_negCrossing :
    (posCrossing : (objE ⊗ objE : QuantumHeisenbergCat R k z t) ⟶ objE ⊗ objE) ≫
      negCrossing = 𝟙 (objE ⊗ objE) :=
  homMk_sound (.posCrossing_comp_negCrossing (R := R) (k := k) (z := z) (t := t))

/-- `negCrossing ≫ posCrossing = 𝟙 (E ⊗ E)`. -/
@[simp]
theorem negCrossing_comp_posCrossing :
    (negCrossing : (objE ⊗ objE : QuantumHeisenbergCat R k z t) ⟶ objE ⊗ objE) ≫
      posCrossing = 𝟙 (objE ⊗ objE) :=
  homMk_sound (.negCrossing_comp_posCrossing (R := R) (k := k) (z := z) (t := t))

/-- The upward crossing packaged as an automorphism `objE ⊗ objE ≅ objE ⊗ objE`. -/
def crossingIso : (objE ⊗ objE : QuantumHeisenbergCat R k z t) ≅ objE ⊗ objE where
  hom := posCrossing
  inv := negCrossing
  hom_inv_id := posCrossing_comp_negCrossing
  inv_hom_id := negCrossing_comp_posCrossing

@[simp]
theorem crossingIso_hom :
    (crossingIso : (objE ⊗ objE : QuantumHeisenbergCat R k z t) ≅ objE ⊗ objE).hom =
      posCrossing := by rfl

@[simp]
theorem crossingIso_inv :
    (crossingIso : (objE ⊗ objE : QuantumHeisenbergCat R k z t) ≅ objE ⊗ objE).inv =
      negCrossing := by rfl

/-- Conway skein relation: `posCrossing - negCrossing = (z : R) • 𝟙 (E ⊗ E)`. -/
theorem skein_relation :
    (posCrossing : (objE ⊗ objE : QuantumHeisenbergCat R k z t) ⟶ objE ⊗ objE) -
      negCrossing = (z : R) • 𝟙 (objE ⊗ objE) := by
  have h := homMk_sound (.skein (R := R) (k := k) (z := z) (t := t))
  rw [homMk_sub, homMk_smul, homMk_id] at h
  rw [posCrossing_def, negCrossing_def]
  exact h

/-- Positive braid relation on `E ⊗ (E ⊗ E)`. -/
theorem braid_relation :
    ((α_ (objE : QuantumHeisenbergCat R k z t) objE objE).inv ≫
        (posCrossing ▷ objE) ≫ (α_ objE objE objE).hom) ≫
        (objE ◁ posCrossing) ≫
        ((α_ objE objE objE).inv ≫ (posCrossing ▷ objE) ≫ (α_ objE objE objE).hom) =
      (objE ◁ posCrossing) ≫
        ((α_ objE objE objE).inv ≫ (posCrossing ▷ objE) ≫ (α_ objE objE objE).hom) ≫
        (objE ◁ posCrossing) := by
  simpa [posCrossing_def, IsStrictMonoidal.associator_hom_eq, IsStrictMonoidal.associator_inv_eq,
    tensorHom_id, id_tensorHom, Category.assoc] using
    homMk_sound (.braid (R := R) (k := k) (z := z) (t := t))

/-- Quantum dot-slide relation: `(dot ▷ E) ≫ negCrossing = posCrossing ≫ (E ◁ dot)`. -/
theorem dot_slide :
    (dot ▷ objE : (objE ⊗ objE : QuantumHeisenbergCat R k z t) ⟶ objE ⊗ objE) ≫ negCrossing =
      posCrossing ≫ (objE ◁ dot) := by
  simpa [dot_def, posCrossing_def, negCrossing_def, tensorHom_id, id_tensorHom] using
    homMk_sound (.dot_slide (R := R) (k := k) (z := z) (t := t))

/-- First right adjunction zigzag identity on `E`. -/
theorem right_zigzag_E :
    (ρ_ (objE : QuantumHeisenbergCat R k z t)).inv ≫ (objE ◁ rightCup) ≫
        (α_ objE objF objE).inv ≫ (rightCap ▷ objE) ≫ (λ_ objE).hom = 𝟙 objE := by
  simpa [rightCup_def, rightCap_def, IsStrictMonoidal.associator_inv_eq,
    IsStrictMonoidal.leftUnitor_hom_eq, IsStrictMonoidal.rightUnitor_inv_eq,
    tensorHom_id, id_tensorHom] using
    homMk_sound (.right_zigzag_up (R := R) (k := k) (z := z) (t := t))

/-- Second right adjunction zigzag identity on `F`. -/
theorem right_zigzag_F :
    (λ_ (objF : QuantumHeisenbergCat R k z t)).inv ≫ (rightCup ▷ objF) ≫
        (α_ objF objE objF).hom ≫ (objF ◁ rightCap) ≫ (ρ_ objF).hom = 𝟙 objF := by
  simpa [rightCup_def, rightCap_def, IsStrictMonoidal.associator_hom_eq,
    IsStrictMonoidal.leftUnitor_inv_eq, IsStrictMonoidal.rightUnitor_hom_eq,
    tensorHom_id, id_tensorHom] using
    homMk_sound (.right_zigzag_down (R := R) (k := k) (z := z) (t := t))

/-- Nonnegative-charge inversion relation `(qinver1)` on `E ⊗ F`. -/
theorem inv_pos_EF (hk : 0 ≤ k) :
    (posRightCrossing : (objE ⊗ objF : QuantumHeisenbergCat R k z t) ⟶ objF ⊗ objE) ≫
        negLeftCrossing hk +
      ∑ r : Fin k.toNat, ((dotPow r.val ▷ objF) ≫ rightCap) ≫ leftCup hk r =
        𝟙 (objE ⊗ objF) := by
  have h := homMk_sound (.inv_pos_EF (R := R) (z := z) (t := t) hk)
  simp only [homMk_add, homMk_comp, homMk_finSum, homMk_tensor, homMk_dotPow, homMk_id,
    tensorHom_id] at h
  rw [posRightCrossing_def, negLeftCrossing_def, rightCap_def]
  simp only [leftCup_def]
  exact h

/-- Nonnegative-charge inversion relation `(qinver1)` on `F ⊗ E`. -/
theorem inv_pos_FE (hk : 0 ≤ k) :
    (negLeftCrossing hk : (objF ⊗ objE : QuantumHeisenbergCat R k z t) ⟶ objE ⊗ objF) ≫
        posRightCrossing = 𝟙 (objF ⊗ objE) :=
  homMk_sound (.inv_pos_FE (R := R) (z := z) (t := t) hk)

/-- Nonnegative-charge orthogonality between `negLeftCrossing` and dotted right caps. -/
theorem inv_pos_cross_cap (hk : 0 ≤ k) (r : Fin k.toNat) :
    (negLeftCrossing hk : (objF ⊗ objE : QuantumHeisenbergCat R k z t) ⟶ objE ⊗ objF) ≫
        ((dotPow r.val ▷ objF) ≫ rightCap) = 0 := by
  simpa [negLeftCrossing_def, rightCap_def, tensorHom_id] using
    homMk_sound (.inv_pos_cross_cap (R := R) (z := z) (t := t) hk r)

/-- Nonnegative-charge orthogonality between `leftCup` and `posRightCrossing`. -/
theorem inv_pos_cup_cross (hk : 0 ≤ k) (r : Fin k.toNat) :
    (leftCup hk r : 𝟙_ (QuantumHeisenbergCat R k z t) ⟶ objE ⊗ objF) ≫ posRightCrossing = 0 :=
  homMk_sound (.inv_pos_cup_cross (R := R) (z := z) (t := t) hk r)

/-- Nonnegative-charge orthogonality between `leftCup` and dotted right caps. -/
theorem inv_pos_cup_cap (hk : 0 ≤ k) (r s : Fin k.toNat) :
    (leftCup hk r : 𝟙_ (QuantumHeisenbergCat R k z t) ⟶ objE ⊗ objF) ≫
        ((dotPow s.val ▷ objF) ≫ rightCap) =
      if r = s then 𝟙 (𝟙_ (QuantumHeisenbergCat R k z t)) else 0 := by
  have h := homMk_sound (.inv_pos_cup_cap (R := R) (z := z) (t := t) hk r s)
  simp only [homMk_comp, homMk_tensor, homMk_dotPow, homMk_id, tensorHom_id] at h
  rw [leftCup_def, rightCap_def]
  split_ifs at h ⊢ with hrs
  · rw [homMk_id] at h; exact h
  · rw [homMk_zero] at h; exact h

/-- Negative-charge inversion relation `(qinver2)` on `F ⊗ E`. -/
theorem inv_neg_FE (hk : k < 0) :
    (posLeftCrossing hk : (objF ⊗ objE : QuantumHeisenbergCat R k z t) ⟶ objE ⊗ objF) ≫
        negRightCrossing +
      ∑ r : Fin (-k).toNat, leftCap hk r ≫ (rightCup ≫ (objF ◁ dotPow r.val)) =
        𝟙 (objF ⊗ objE) := by
  have h := homMk_sound (.inv_neg_FE (R := R) (z := z) (t := t) hk)
  simp only [homMk_add, homMk_comp, homMk_finSum, homMk_tensor, homMk_dotPow, homMk_id,
    id_tensorHom] at h
  rw [posLeftCrossing_def, negRightCrossing_def, rightCup_def]
  simp only [leftCap_def]
  exact h

/-- Negative-charge inversion relation `(qinver2)` on `E ⊗ F`. -/
theorem inv_neg_EF (hk : k < 0) :
    (negRightCrossing : (objE ⊗ objF : QuantumHeisenbergCat R k z t) ⟶ objF ⊗ objE) ≫
        posLeftCrossing hk = 𝟙 (objE ⊗ objF) :=
  homMk_sound (.inv_neg_EF (R := R) (z := z) (t := t) hk)

/-- Negative-charge orthogonality between `negRightCrossing` and `leftCap`. -/
theorem inv_neg_cross_cap (hk : k < 0) (r : Fin (-k).toNat) :
    (negRightCrossing : (objE ⊗ objF : QuantumHeisenbergCat R k z t) ⟶ objF ⊗ objE) ≫
        leftCap hk r = 0 :=
  homMk_sound (.inv_neg_cross_cap (R := R) (z := z) (t := t) hk r)

/-- Negative-charge orthogonality between dotted right cups and `posLeftCrossing`. -/
theorem inv_neg_cup_cross (hk : k < 0) (r : Fin (-k).toNat) :
    (rightCup ≫ (objF ◁ dotPow r.val) :
        𝟙_ (QuantumHeisenbergCat R k z t) ⟶ objF ⊗ objE) ≫ posLeftCrossing hk = 0 := by
  simpa [rightCup_def, posLeftCrossing_def, id_tensorHom] using
    homMk_sound (.inv_neg_cup_cross (R := R) (z := z) (t := t) hk r)

/-- Negative-charge orthogonality between dotted right cups and `leftCap`. -/
theorem inv_neg_cup_cap (hk : k < 0) (r s : Fin (-k).toNat) :
    (rightCup ≫ (objF ◁ dotPow r.val) :
        𝟙_ (QuantumHeisenbergCat R k z t) ⟶ objF ⊗ objE) ≫ leftCap hk s =
      if r = s then 𝟙 (𝟙_ (QuantumHeisenbergCat R k z t)) else 0 := by
  have h := homMk_sound (.inv_neg_cup_cap (R := R) (z := z) (t := t) hk r s)
  simp only [homMk_comp, homMk_tensor, homMk_dotPow, homMk_id, id_tensorHom] at h
  rw [rightCup_def, leftCap_def]
  split_ifs at h ⊢ with hrs
  · rw [homMk_id] at h; exact h
  · rw [homMk_zero] at h; exact h

/-- Positive-charge bubble/curl normalization (`k > 0`). -/
theorem curl_pos (hk : 0 < k) :
    (leftCup hk.le ⟨k.toNat - 1, by omega⟩ :
        𝟙_ (QuantumHeisenbergCat R k z t) ⟶ objE ⊗ objF) ≫
      (dotInv ⊗ₘ 𝟙 objF) ≫ rightCap =
      (-(t : R) ^ 2) • 𝟙 (𝟙_ (QuantumHeisenbergCat R k z t)) := by
  have h := homMk_sound (.curl_pos (R := R) (z := z) (t := t) hk)
  simp only [homMk_comp, homMk_tensor, homMk_smul, homMk_id] at h
  rw [leftCup_def, dotInv_def, rightCap_def]
  exact h

/-- Negative-charge bubble/curl normalization (`k < 0`). -/
theorem curl_neg (hk : k < 0) :
    (rightCup : 𝟙_ (QuantumHeisenbergCat R k z t) ⟶ objF ⊗ objE) ≫
      (downDotInv ⊗ₘ 𝟙 objE) ≫ leftCap hk ⟨(-k).toNat - 1, by omega⟩ =
      (-((t⁻¹ : Rˣ) : R) ^ 2) • 𝟙 (𝟙_ (QuantumHeisenbergCat R k z t)) := by
  have h := homMk_sound (.curl_neg (R := R) (z := z) (t := t) hk)
  simp only [homMk_comp, homMk_tensor, homMk_smul, homMk_id] at h
  rw [rightCup_def, downDotInv_def, leftCap_def]
  exact h

/-- Zero-charge curl normalization (`k = 0`). -/
theorem curl_zero (hk : k = 0) :
    (rightCup : 𝟙_ (QuantumHeisenbergCat R k z t) ⟶ objF ⊗ objE) ≫
      negLeftCrossing (le_of_eq hk.symm) ≫ rightCap =
      ((1 - ((t⁻¹ : Rˣ) : R) ^ 2) * ((z⁻¹ : Rˣ) : R)) • 𝟙 (𝟙_ (QuantumHeisenbergCat R k z t)) := by
  have h := homMk_sound (.curl_zero (R := R) (z := z) (t := t) hk)
  simp only [homMk_comp, homMk_smul, homMk_id] at h
  rw [rightCup_def, negLeftCrossing_def, rightCap_def]
  exact h

/-! ### 4. Sideways Skein Identity and Zero-Charge Sherman--Morrison Equivalence -/

private theorem homMk_slide {a₁ b₁ a₂ b₂ : Obj}
    (f : QuantExpr R k z t a₁ b₁) (g : QuantExpr R k z t a₂ b₂) :
    (homMk (.tensor (.id a₁) g) :
      (of (a₁ ++ a₂) : QuantumHeisenbergCat R k z t) ⟶ of (a₁ ++ b₂)) ≫
      homMk (.tensor f (.id b₂)) =
    homMk (.tensor f (.id a₂)) ≫ homMk (.tensor (.id b₁) g) := by
  calc
    _ = homMk (.tensor (.comp (.id a₁) f) (.comp g (.id b₂))) :=
        homMk_sound (.interchange (.id a₁) f g (.id b₂))
    _ = homMk (.tensor f g) := by
        rw [homMk_sound (.tensor_left _ (.id_comp f)),
          homMk_sound (.tensor_right _ (.comp_id g))]
    _ = homMk (.tensor (.comp f (.id b₁)) (.comp (.id a₂) g)) := by
        rw [homMk_sound (.tensor_left _ (.comp_id f)),
          homMk_sound (.tensor_right _ (.id_comp g))]
    _ = _ := (homMk_sound (.interchange f (.id b₁) (.id a₂) g)).symm

/-- Sideways skein identity for all central charges `k`:
`posRightCrossing - negRightCrossing = (z : R) • (rightCap ≫ rightCup)`. -/
theorem posRightCrossing_sub_negRightCrossing :
    (posRightCrossing : (objE ⊗ objF : QuantumHeisenbergCat R k z t) ⟶ objF ⊗ objE) -
      negRightCrossing = (z : R) • (rightCap ≫ rightCup) := by
  have hmid : (homMk (.tensor (.id F) (.tensor (.gen .posCrossing) (.id F))) :
        (of (F ++ ((E ++ E) ++ F)) : QuantumHeisenbergCat R k z t) ⟶
          of (F ++ ((E ++ E) ++ F))) -
      homMk (.tensor (.id F) (.tensor (.gen .negCrossing) (.id F))) =
      (z : R) • 𝟙 (of (F ++ ((E ++ E) ++ F)) : QuantumHeisenbergCat R k z t) := by
    have h1 : (homMk (.tensor (.id F)
          (.tensor (.add (.gen .posCrossing) (.neg (.gen .negCrossing))) (.id F))) :
          (of (F ++ ((E ++ E) ++ F)) : QuantumHeisenbergCat R k z t) ⟶
            of (F ++ ((E ++ E) ++ F))) =
        (z : R) • 𝟙 (of (F ++ ((E ++ E) ++ F)) : QuantumHeisenbergCat R k z t) := by
      calc
        _ = homMk (.tensor (.id F) (.tensor (.smul (z : R) (.id (E ++ E))) (.id F))) :=
            homMk_sound (.tensor_right _ (.tensor_left _
              (.skein (R := R) (k := k) (z := z) (t := t))))
        _ = homMk (.tensor (.id F) (.smul (z : R) (.tensor (.id (E ++ E)) (.id F)))) :=
            homMk_sound (.tensor_right _ (.smul_tensor _ _ _))
        _ = homMk (.smul (z : R) (.tensor (.id F) (.tensor (.id (E ++ E)) (.id F)))) :=
            homMk_sound (.tensor_smul _ _ _)
        _ = homMk (.smul (z : R) (.tensor (.id F) (.id ((E ++ E) ++ F)))) :=
            homMk_sound (.smul_congr _ (.tensor_right _ (.id_tensor_id (E ++ E) F)))
        _ = homMk (.smul (z : R) (.id (F ++ ((E ++ E) ++ F)))) :=
            homMk_sound (.smul_congr _ (.id_tensor_id F ((E ++ E) ++ F)))
        _ = _ := by rw [homMk_smul, homMk_id]
    have hneg : (homMk (.tensor (.id F) (.tensor (.neg (.gen .negCrossing)) (.id F))) :
          (of (F ++ ((E ++ E) ++ F)) : QuantumHeisenbergCat R k z t) ⟶
            of (F ++ ((E ++ E) ++ F))) =
        -homMk (.tensor (.id F) (.tensor (.gen .negCrossing) (.id F))) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← homMk_add, ← homMk_sound (.tensor_add _ _ _),
        ← homMk_sound (.tensor_right _ (.add_tensor _ _ _)),
        homMk_sound (.tensor_right _ (.tensor_left _ (.neg_add_cancel _)))]
      rw [homMk_tensor, homMk_tensor, homMk_zero, homMk_id,
        id_tensorHom, tensorHom_id, MonoidalPreadditive.zero_whiskerRight,
        MonoidalPreadditive.whiskerLeft_zero]
    have h2 : (homMk (.tensor (.id F)
          (.tensor (.add (.gen .posCrossing) (.neg (.gen .negCrossing))) (.id F))) :
          (of (F ++ ((E ++ E) ++ F)) : QuantumHeisenbergCat R k z t) ⟶
            of (F ++ ((E ++ E) ++ F))) =
        homMk (.tensor (.id F) (.tensor (.gen .posCrossing) (.id F))) -
          homMk (.tensor (.id F) (.tensor (.gen .negCrossing) (.id F))) := by
      rw [homMk_sound (.tensor_right _ (.add_tensor _ _ _)),
        homMk_sound (.tensor_add _ _ _), homMk_add, hneg, sub_eq_add_neg]
    rw [← h2, h1]
  have hcapcup : (homMk (a := unitObj ++ (E ++ F)) (.tensor (.gen .rightCup) (.id (E ++ F))) :
      (of (E ++ F) : QuantumHeisenbergCat R k z t) ⟶ of ((F ++ E) ++ (E ++ F))) ≫
      homMk (.tensor (.id (F ++ E)) (.gen .rightCap)) =
      rightCap ≫ rightCup := by
    have hs := (homMk_slide (R := R) (k := k) (z := z) (t := t)
      (.gen .rightCup) (.gen .rightCap)).symm
    rw [homMk_sound (.tensor_unit_left (.gen .rightCap)),
      homMk_sound (.tensor_unit_right (.gen .rightCup))] at hs
    exact hs
  calc
    posRightCrossing - negRightCrossing
        = homMk (.tensor (.gen .rightCup) (.id (E ++ F))) ≫
            (homMk (.tensor (.id F) (.tensor (.gen .posCrossing) (.id F))) -
              homMk (.tensor (.id F) (.tensor (.gen .negCrossing) (.id F)))) ≫
            homMk (.tensor (.id (F ++ E)) (.gen .rightCap)) := by
          rw [posRightCrossing_def, negRightCrossing_def, QuantExpr.posRightCrossingExpr_def,
            QuantExpr.negRightCrossingExpr_def]
          simp only [homMk_comp, Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc]
    _ = (z : R) • (homMk (.tensor (.gen .rightCup) (.id (E ++ F))) ≫
            homMk (.tensor (.id (F ++ E)) (.gen .rightCap))) := by
          rw [hmid, Linear.smul_comp, Linear.comp_smul]
          erw [Category.id_comp]
    _ = (z : R) • (rightCap ≫ rightCup) := by rw [hcapcup]

/-- At central charge `k = 0`, explicit Sherman--Morrison inverse of `negRightCrossing` built
from `negLeftCrossing`, `rightCap`, and `rightCup`. -/
def posLeftCrossingZero (hk : k = 0) :
    (objF ⊗ objE : QuantumHeisenbergCat R k z t) ⟶ objE ⊗ objF :=
  let c := negLeftCrossing (le_of_eq hk.symm)
  c + ((z : R) * (t : R) ^ 2) • ((c ≫ rightCap) ≫ (rightCup ≫ c))

/-- Unfolding lemma for `posLeftCrossingZero`. -/
theorem posLeftCrossingZero_def (hk : k = 0) :
    (posLeftCrossingZero hk : (objF ⊗ objE : QuantumHeisenbergCat R k z t) ⟶ objE ⊗ objF) =
      negLeftCrossing (le_of_eq hk.symm) +
        ((z : R) * (t : R) ^ 2) •
          ((negLeftCrossing (le_of_eq hk.symm) ≫ rightCap) ≫
            (rightCup ≫ negLeftCrossing (le_of_eq hk.symm))) := by rfl

private theorem inv_pos_EF_zero (hk : k = 0) :
    (posRightCrossing : (objE ⊗ objF : QuantumHeisenbergCat R k z t) ⟶ objF ⊗ objE) ≫
      negLeftCrossing (le_of_eq hk.symm) = 𝟙 (objE ⊗ objF) := by
  have h := inv_pos_EF (R := R) (z := z) (t := t) (le_of_eq hk.symm)
  have hsum : (∑ r : Fin k.toNat,
      ((dotPow r.val ▷ objF) ≫ rightCap) ≫ leftCup (le_of_eq hk.symm) r :
        (objE ⊗ objF : QuantumHeisenbergCat R k z t) ⟶ objE ⊗ objF) = 0 := by
    subst hk; simp
  rwa [hsum, add_zero] at h

private theorem sm_cancel_coeff :
    (z : R) * (t : R) ^ 2 - (z : R) -
      (z : R) * ((z : R) * (t : R) ^ 2) *
        ((1 - ((t⁻¹ : Rˣ) : R) ^ 2) * ((z⁻¹ : Rˣ) : R)) = 0 := by
  have hz : (z : R) * ((z⁻¹ : Rˣ) : R) = 1 := Units.mul_inv z
  have ht : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := Units.mul_inv t
  calc
    _ = (z : R) * (t : R) ^ 2 - (z : R) -
          (z : R) * (t : R) ^ 2 * (1 - ((t⁻¹ : Rˣ) : R) ^ 2) *
            ((z : R) * ((z⁻¹ : Rˣ) : R)) := by ring
    _ = (z : R) * ((t : R) * ((t⁻¹ : Rˣ) : R)) ^ 2 - (z : R) := by rw [hz]; ring
    _ = 0 := by rw [ht]; ring

/-- At `k = 0`, `negRightCrossing ≫ posLeftCrossingZero hk = 𝟙 (E ⊗ F)`. -/
theorem negRightCrossing_comp_posLeftCrossingZero (hk : k = 0) :
    (negRightCrossing : (objE ⊗ objF : QuantumHeisenbergCat R k z t) ⟶ objF ⊗ objE) ≫
      posLeftCrossingZero hk = 𝟙 (objE ⊗ objF) := by
  let hk0 : 0 ≤ k := le_of_eq hk.symm
  have hneg : (negRightCrossing : (objE ⊗ objF : QuantumHeisenbergCat R k z t) ⟶ objF ⊗ objE) =
      posRightCrossing - (z : R) • (rightCap ≫ rightCup) := by
    rw [← posRightCrossing_sub_negRightCrossing (R := R) (k := k) (z := z) (t := t)]
    abel
  have hrc : posRightCrossing ≫ negLeftCrossing hk0 =
      𝟙 (objE ⊗ objF : QuantumHeisenbergCat R k z t) := inv_pos_EF_zero hk
  have hcurl := curl_zero (R := R) (z := z) (t := t) hk
  rw [hneg, posLeftCrossingZero_def, Preadditive.sub_comp, Preadditive.comp_add,
    Preadditive.comp_add, Linear.comp_smul, Linear.smul_comp, Linear.smul_comp, Linear.comp_smul]
  have h1 : (posRightCrossing : (objE ⊗ objF : QuantumHeisenbergCat R k z t) ⟶ objF ⊗ objE) ≫
      (negLeftCrossing hk0 ≫ rightCap) ≫ rightCup ≫ negLeftCrossing hk0 =
      rightCap ≫ rightCup ≫ negLeftCrossing hk0 := by
    have hassoc : (posRightCrossing : (objE ⊗ objF : QuantumHeisenbergCat R k z t) ⟶ objF ⊗ objE) ≫
        (negLeftCrossing hk0 ≫ rightCap) ≫ rightCup ≫ negLeftCrossing hk0 =
        (posRightCrossing ≫ negLeftCrossing hk0) ≫ rightCap ≫ rightCup ≫ negLeftCrossing hk0 := by
      simp only [Category.assoc]
    rw [hassoc, hrc, Category.id_comp]
  have h2 : (rightCap ≫ rightCup :
        (objE ⊗ objF : QuantumHeisenbergCat R k z t) ⟶ objF ⊗ objE) ≫
      (negLeftCrossing hk0 ≫ rightCap) ≫ rightCup ≫ negLeftCrossing hk0 =
      ((1 - ((t⁻¹ : Rˣ) : R) ^ 2) * ((z⁻¹ : Rˣ) : R)) •
        (rightCap ≫ rightCup ≫ negLeftCrossing hk0) := by
    have hassoc : (rightCap ≫ rightCup :
          (objE ⊗ objF : QuantumHeisenbergCat R k z t) ⟶ objF ⊗ objE) ≫
        (negLeftCrossing hk0 ≫ rightCap) ≫ rightCup ≫ negLeftCrossing hk0 =
        rightCap ≫ (rightCup ≫ negLeftCrossing hk0 ≫ rightCap) ≫
          (rightCup ≫ negLeftCrossing hk0) := by
      simp only [Category.assoc]
    rw [hassoc, hcurl, Linear.smul_comp, Linear.comp_smul, Category.id_comp]
  rw [hrc, h1, h2, smul_smul, smul_smul, Category.assoc]
  have hlin : (𝟙 (objE ⊗ objF : QuantumHeisenbergCat R k z t) +
        ((z : R) * (t : R) ^ 2) • (rightCap ≫ rightCup ≫ negLeftCrossing hk0)) -
      ((z : R) • (rightCap ≫ rightCup ≫ negLeftCrossing hk0) +
        ((z : R) * ((z : R) * (t : R) ^ 2) *
          ((1 - ((t⁻¹ : Rˣ) : R) ^ 2) * ((z⁻¹ : Rˣ) : R))) •
          (rightCap ≫ rightCup ≫ negLeftCrossing hk0)) =
      𝟙 (objE ⊗ objF : QuantumHeisenbergCat R k z t) +
        ((z : R) * (t : R) ^ 2 - (z : R) -
          (z : R) * ((z : R) * (t : R) ^ 2) *
            ((1 - ((t⁻¹ : Rˣ) : R) ^ 2) * ((z⁻¹ : Rˣ) : R))) •
          (rightCap ≫ rightCup ≫ negLeftCrossing hk0) := by
    simp only [sub_smul, add_sub_assoc]
    abel
  rw [hlin, sm_cancel_coeff, zero_smul, add_zero]

/-- At `k = 0`, `posLeftCrossingZero hk ≫ negRightCrossing = 𝟙 (F ⊗ E)`. -/
theorem posLeftCrossingZero_comp_negRightCrossing (hk : k = 0) :
    (posLeftCrossingZero hk : (objF ⊗ objE : QuantumHeisenbergCat R k z t) ⟶ objE ⊗ objF) ≫
      negRightCrossing = 𝟙 (objF ⊗ objE) := by
  let hk0 : 0 ≤ k := le_of_eq hk.symm
  have hneg : (negRightCrossing : (objE ⊗ objF : QuantumHeisenbergCat R k z t) ⟶ objF ⊗ objE) =
      posRightCrossing - (z : R) • (rightCap ≫ rightCup) := by
    rw [← posRightCrossing_sub_negRightCrossing (R := R) (k := k) (z := z) (t := t)]
    abel
  have hcr : negLeftCrossing hk0 ≫ posRightCrossing =
      𝟙 (objF ⊗ objE : QuantumHeisenbergCat R k z t) := inv_pos_FE hk0
  have hcurl := curl_zero (R := R) (z := z) (t := t) hk
  rw [hneg, posLeftCrossingZero_def, Preadditive.add_comp, Preadditive.comp_sub,
    Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Linear.smul_comp]
  have h1 : ((negLeftCrossing hk0 ≫ rightCap) ≫ rightCup ≫ negLeftCrossing hk0 :
        (objF ⊗ objE : QuantumHeisenbergCat R k z t) ⟶ objE ⊗ objF) ≫ posRightCrossing =
      negLeftCrossing hk0 ≫ rightCap ≫ rightCup := by
    simp only [Category.assoc, hcr, Category.comp_id]
  have h2 : ((negLeftCrossing hk0 ≫ rightCap) ≫ rightCup ≫ negLeftCrossing hk0 :
        (objF ⊗ objE : QuantumHeisenbergCat R k z t) ⟶ objE ⊗ objF) ≫ (rightCap ≫ rightCup) =
      ((1 - ((t⁻¹ : Rˣ) : R) ^ 2) * ((z⁻¹ : Rˣ) : R)) •
        (negLeftCrossing hk0 ≫ rightCap ≫ rightCup) := by
    have hassoc : ((negLeftCrossing hk0 ≫ rightCap) ≫ rightCup ≫ negLeftCrossing hk0 :
          (objF ⊗ objE : QuantumHeisenbergCat R k z t) ⟶ objE ⊗ objF) ≫ (rightCap ≫ rightCup) =
        negLeftCrossing hk0 ≫ rightCap ≫
          (rightCup ≫ negLeftCrossing hk0 ≫ rightCap) ≫ rightCup := by
      simp only [Category.assoc]
    rw [hassoc, hcurl, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Category.id_comp]
  rw [hcr, h1, h2, smul_smul, smul_smul]
  have hlin : (𝟙 (objF ⊗ objE : QuantumHeisenbergCat R k z t) -
        (z : R) • (negLeftCrossing hk0 ≫ rightCap ≫ rightCup)) +
      (((z : R) * (t : R) ^ 2) • (negLeftCrossing hk0 ≫ rightCap ≫ rightCup) -
        ((z : R) * ((z : R) * (t : R) ^ 2) *
          ((1 - ((t⁻¹ : Rˣ) : R) ^ 2) * ((z⁻¹ : Rˣ) : R))) •
          (negLeftCrossing hk0 ≫ rightCap ≫ rightCup)) =
      𝟙 (objF ⊗ objE : QuantumHeisenbergCat R k z t) +
        ((z : R) * (t : R) ^ 2 - (z : R) -
          (z : R) * ((z : R) * (t : R) ^ 2) *
            ((1 - ((t⁻¹ : Rˣ) : R) ^ 2) * ((z⁻¹ : Rˣ) : R))) •
          (negLeftCrossing hk0 ≫ rightCap ≫ rightCup) := by
    simp only [sub_smul]
    abel
  rw [hlin, sm_cancel_coeff, zero_smul, add_zero]

/-- At `k = 0`, alternate curl normalization for `posLeftCrossingZero`:
`rightCup ≫ posLeftCrossingZero hk ≫ rightCap = (((t : R)^2 - 1) * ((z⁻¹ : Rˣ) : R)) • 𝟙`. -/
theorem curl_zero_alt (hk : k = 0) :
    (rightCup : 𝟙_ (QuantumHeisenbergCat R k z t) ⟶ objF ⊗ objE) ≫
      posLeftCrossingZero hk ≫ rightCap =
      (((t : R) ^ 2 - 1) * ((z⁻¹ : Rˣ) : R)) • 𝟙 (𝟙_ (QuantumHeisenbergCat R k z t)) := by
  let hk0 : 0 ≤ k := le_of_eq hk.symm
  have hcurl := curl_zero (R := R) (z := z) (t := t) hk
  let α : R := (1 - ((t⁻¹ : Rˣ) : R) ^ 2) * ((z⁻¹ : Rˣ) : R)
  have hterm : (rightCup : 𝟙_ (QuantumHeisenbergCat R k z t) ⟶ objF ⊗ objE) ≫
      ((negLeftCrossing hk0 ≫ rightCap) ≫ (rightCup ≫ negLeftCrossing hk0)) ≫ rightCap =
      (α * α) • 𝟙 (𝟙_ (QuantumHeisenbergCat R k z t)) := by
    have hassoc : (rightCup : 𝟙_ (QuantumHeisenbergCat R k z t) ⟶ objF ⊗ objE) ≫
        ((negLeftCrossing hk0 ≫ rightCap) ≫ (rightCup ≫ negLeftCrossing hk0)) ≫ rightCap =
        (rightCup ≫ negLeftCrossing hk0 ≫ rightCap) ≫
          (rightCup ≫ negLeftCrossing hk0 ≫ rightCap) := by
      simp only [Category.assoc]
    rw [hassoc, hcurl, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
  rw [posLeftCrossingZero_def, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
    Linear.comp_smul, hcurl, hterm, smul_smul, ← add_smul]
  congr 1
  have hz : (z : R) * ((z⁻¹ : Rˣ) : R) = 1 := Units.mul_inv z
  have ht2 : (t : R) ^ 2 * ((t⁻¹ : Rˣ) : R) ^ 2 = 1 := by
    rw [← mul_pow, Units.mul_inv t, one_pow]
  calc
    α + (z : R) * (t : R) ^ 2 * (α * α)
        = (1 - ((t⁻¹ : Rˣ) : R) ^ 2) * ((z⁻¹ : Rˣ) : R) *
            (1 + ((t : R) ^ 2 - (t : R) ^ 2 * ((t⁻¹ : Rˣ) : R) ^ 2) *
              ((z : R) * ((z⁻¹ : Rˣ) : R))) := by
          dsimp only [α]; ring
    _ = (1 - ((t⁻¹ : Rˣ) : R) ^ 2) * ((z⁻¹ : Rˣ) : R) * (t : R) ^ 2 := by
          rw [hz, ht2]; ring
    _ = ((t : R) ^ 2 - (t : R) ^ 2 * ((t⁻¹ : Rˣ) : R) ^ 2) * ((z⁻¹ : Rˣ) : R) := by ring
    _ = ((t : R) ^ 2 - 1) * ((z⁻¹ : Rˣ) : R) := by rw [ht2]

/-- At `k = 0`, `posRightCrossing` is an isomorphism `E ⊗ F ≅ F ⊗ E`. -/
def posRightCrossingIsoZero (hk : k = 0) :
    (objE ⊗ objF : QuantumHeisenbergCat R k z t) ≅ objF ⊗ objE where
  hom := posRightCrossing
  inv := negLeftCrossing (le_of_eq hk.symm)
  hom_inv_id := inv_pos_EF_zero hk
  inv_hom_id := inv_pos_FE (le_of_eq hk.symm)

@[simp]
theorem posRightCrossingIsoZero_hom (hk : k = 0) :
    (posRightCrossingIsoZero (R := R) (k := k) (z := z) (t := t) hk).hom = posRightCrossing := by
  rfl

@[simp]
theorem posRightCrossingIsoZero_inv (hk : k = 0) :
    (posRightCrossingIsoZero (R := R) (k := k) (z := z) (t := t) hk).inv =
      negLeftCrossing (le_of_eq hk.symm) := by
  rfl

/-- At `k = 0`, `negRightCrossing` is an isomorphism `E ⊗ F ≅ F ⊗ E`. -/
def negRightCrossingIsoZero (hk : k = 0) :
    (objE ⊗ objF : QuantumHeisenbergCat R k z t) ≅ objF ⊗ objE where
  hom := negRightCrossing
  inv := posLeftCrossingZero hk
  hom_inv_id := negRightCrossing_comp_posLeftCrossingZero hk
  inv_hom_id := posLeftCrossingZero_comp_negRightCrossing hk

@[simp]
theorem negRightCrossingIsoZero_hom (hk : k = 0) :
    (negRightCrossingIsoZero (R := R) (k := k) (z := z) (t := t) hk).hom = negRightCrossing := by
  rfl

@[simp]
theorem negRightCrossingIsoZero_inv (hk : k = 0) :
    (negRightCrossingIsoZero (R := R) (k := k) (z := z) (t := t) hk).inv =
      posLeftCrossingZero hk := by
  rfl

/-! ### 5. Mate Dot-Sliding, Additive Biproduct Bridge, and Non-Vacuity -/

private theorem rightCup_comp_mate (e : QuantExpr R k z t E E) :
    (rightCup : 𝟙_ (QuantumHeisenbergCat R k z t) ⟶ objF ⊗ objE) ≫
      (homMk (.comp (b := [.down, .up, .down])
        (.comp (b := [.down, .up, .down])
          (.tensor (.gen .rightCup) (.id F))
          (.tensor (.id F) (.tensor e (.id F))))
        (.tensor (.id F) (.gen .rightCap))) ⊗ₘ 𝟙 objE) =
      rightCup ≫ (𝟙 objF ⊗ₘ homMk e) := by
  let d1 : QuantExpr R k z t F [.down, .up, .down] := .tensor (.gen .rightCup) (.id F)
  let d2 : QuantExpr R k z t [.down, .up, .down] [.down, .up, .down] :=
    .tensor (.id F) (.tensor e (.id F))
  let d3 : QuantExpr R k z t [.down, .up, .down] F := .tensor (.id F) (.gen .rightCap)
  let dotF : QuantExpr R k z t (F ++ E) (F ++ E) := .tensor (.id F) e
  have h1 : (homMk (.tensor d1 (.id E)) :
      (of (F ++ E) : QuantumHeisenbergCat R k z t) ⟶ of [.down, .up, .down, .up]) =
      homMk (.tensor (.gen .rightCup) (.id (F ++ E))) :=
    (homMk_sound (.tensor_assoc (.gen .rightCup) (.id F) (.id E))).trans
      (homMk_sound (.tensor_right (.gen .rightCup) (.id_tensor_id F E)))
  have h2 : (homMk (.tensor d2 (.id E)) :
      (of [.down, .up, .down, .up] : QuantumHeisenbergCat R k z t) ⟶
        of [.down, .up, .down, .up]) =
      homMk (.tensor dotF (.id (F ++ E))) := by
    refine (homMk_sound (.tensor_assoc (.id F) (.tensor e (.id F)) (.id E))).trans ?_
    refine (homMk_sound (.tensor_right (.id F) (.tensor_assoc e (.id F) (.id E)))).trans ?_
    refine (homMk_sound (.tensor_right (.id F) (.tensor_right e (.id_tensor_id F E)))).trans ?_
    exact (homMk_sound (.tensor_assoc (.id F) e (.id (F ++ E)))).symm
  have h3 : (homMk (.tensor d3 (.id E)) :
      (of [.down, .up, .down, .up] : QuantumHeisenbergCat R k z t) ⟶ of (F ++ E)) =
      homMk (.tensor (.id F) (.tensor (.gen .rightCap) (.id E))) :=
    homMk_sound (.tensor_assoc (.id F) (.gen .rightCap) (.id E))
  have hcup : (homMk (.gen .rightCup) :
      (of unitObj : QuantumHeisenbergCat R k z t) ⟶ of (F ++ E)) ≫
      homMk (a := unitObj ++ (F ++ E)) (.tensor (.gen .rightCup) (.id (F ++ E))) =
      homMk (.gen .rightCup) ≫
        homMk (a := (F ++ E) ++ unitObj) (.tensor (.id (F ++ E)) (.gen .rightCup)) := by
    have hs := homMk_slide (R := R) (k := k) (z := z) (t := t) (.gen .rightCup) (.gen .rightCup)
    rwa [homMk_sound (.tensor_unit_left (.gen .rightCup)),
      homMk_sound (.tensor_unit_right (.gen .rightCup))] at hs
  have hslide : (homMk (a := (F ++ E) ++ unitObj) (.tensor (.id (F ++ E)) (.gen .rightCup)) :
      (of (F ++ E) : QuantumHeisenbergCat R k z t) ⟶ of [.down, .up, .down, .up]) ≫
      homMk (.tensor dotF (.id (F ++ E))) =
      homMk dotF ≫ homMk (a := (F ++ E) ++ unitObj) (.tensor (.id (F ++ E)) (.gen .rightCup)) := by
    have hs := homMk_slide dotF (.gen .rightCup)
    rwa [homMk_sound (.tensor_unit_right dotF)] at hs
  have hzig : (homMk (.tensor (.id (F ++ E)) (.gen .rightCup)) :
      (of (F ++ E) : QuantumHeisenbergCat R k z t) ⟶ of [.down, .up, .down, .up]) ≫
      homMk (.tensor (.id F) (.tensor (.gen .rightCap) (.id E))) =
      𝟙 (of (F ++ E) : QuantumHeisenbergCat R k z t) := by
    have hsplit : (homMk (.tensor (.id (F ++ E)) (.gen .rightCup)) :
        (of (F ++ E) : QuantumHeisenbergCat R k z t) ⟶ of [.down, .up, .down, .up]) =
        homMk (.tensor (.id F) (.tensor (.id E) (.gen .rightCup))) :=
      (homMk_sound (.tensor_left (.gen .rightCup) (.id_tensor_id F E))).symm.trans
        (homMk_sound (.tensor_assoc (.id F) (.id E) (.gen .rightCup)))
    rw [hsplit]
    refine (homMk_sound (.interchange (b₂ := [.up, .down, .up]) (.id F) (.id F)
      (.tensor (.id E) (.gen .rightCup)) (.tensor (.gen .rightCap) (.id E)))).trans ?_
    rw [homMk_sound (.tensor_left _ (.id_comp (.id F))),
      homMk_sound (.tensor_right _ (.right_zigzag_up (R := R) (k := k) (z := z) (t := t)))]
    exact homMk_sound (.id_tensor_id F E)
  have hstart : (rightCup : 𝟙_ (QuantumHeisenbergCat R k z t) ⟶ objF ⊗ objE) ≫
      (homMk (.comp (b := [.down, .up, .down]) (.comp (b := [.down, .up, .down]) d1 d2) d3) ⊗ₘ
        𝟙 objE) =
      (homMk (.gen .rightCup) :
        (of unitObj : QuantumHeisenbergCat R k z t) ⟶ of (F ++ E)) ≫
        homMk (.tensor d1 (.id E)) ≫
        homMk (.tensor d2 (.id E)) ≫
        homMk (.tensor d3 (.id E)) := by
    rw [rightCup_def, homMk_comp, homMk_comp, tensorHom_id, comp_whiskerRight, comp_whiskerRight,
      ← tensorHom_id, ← tensorHom_id, ← tensorHom_id]
    simp only [Category.assoc]
    rfl
  rw [hstart, h1, h2, h3, ← Category.assoc, hcup, Category.assoc,
    ← Category.assoc (homMk (.tensor (.id (F ++ E)) (.gen .rightCup))),
    hslide, Category.assoc, hzig, Category.comp_id, rightCup_def]
  dsimp only [dotF]
  rw [homMk_tensor, homMk_id]

/-- Sliding `downDot` around the right cup:
`rightCup ≫ (downDot ⊗ₘ 𝟙 E) = rightCup ≫ (𝟙 F ⊗ₘ dot)`. -/
theorem rightCup_comp_downDot :
    (rightCup : 𝟙_ (QuantumHeisenbergCat R k z t) ⟶ objF ⊗ objE) ≫ (downDot ⊗ₘ 𝟙 objE) =
      rightCup ≫ (𝟙 objF ⊗ₘ dot) := by
  rw [downDot_def, QuantExpr.downDotExpr_def, dot_def]
  exact rightCup_comp_mate (.gen .dot)

/-- Sliding `downDotInv` around the right cup:
`rightCup ≫ (downDotInv ⊗ₘ 𝟙 E) = rightCup ≫ (𝟙 F ⊗ₘ dotInv)`. -/
theorem rightCup_comp_downDotInv :
    (rightCup : 𝟙_ (QuantumHeisenbergCat R k z t) ⟶ objF ⊗ objE) ≫ (downDotInv ⊗ₘ 𝟙 objE) =
      rightCup ≫ (𝟙 objF ⊗ₘ dotInv) := by
  rw [downDotInv_def, QuantExpr.downDotInvExpr_def, dotInv_def]
  exact rightCup_comp_mate (.gen .dotInv)

/-- Equivalent negative-charge bubble/curl normalization with `dotInv` on the right strand:
`rightCup ≫ (𝟙 F ⊗ₘ dotInv) ≫ leftCap hk lastIdx = (-((t⁻¹ : Rˣ) : R)^2) • 𝟙`. -/
theorem curl_neg_right (hk : k < 0) :
    (rightCup : 𝟙_ (QuantumHeisenbergCat R k z t) ⟶ objF ⊗ objE) ≫
      (𝟙 objF ⊗ₘ dotInv) ≫ leftCap hk ⟨(-k).toNat - 1, by omega⟩ =
      (-((t⁻¹ : Rˣ) : R) ^ 2) • 𝟙 (𝟙_ (QuantumHeisenbergCat R k z t)) := by
  rw [← Category.assoc, ← rightCup_comp_downDotInv, Category.assoc]
  exact curl_neg hk

/-- Additive-functor bridge for `0 ≤ k`: any additive functor from `QuantumHeisenbergCat R k z t`
to a preadditive category with finite biproducts sends the `(qinver1)` column morphism to a
biproduct isomorphism. -/
theorem isIso_map_inv_pos {D : Type v} [Category.{w} D] [Preadditive D]
    [HasFiniteBiproducts D] [HasBinaryBiproducts D]
    (G : QuantumHeisenbergCat R k z t ⥤ D) [G.Additive] (hk : 0 ≤ k) :
    IsIso (biprod.lift (G.map posRightCrossing)
      (biproduct.lift fun r : Fin k.toNat ↦ G.map ((dotPow r.val ▷ objF) ≫ rightCap)) :
      G.obj (objE ⊗ objF) ⟶
        G.obj (objF ⊗ objE) ⊞ ⨁ fun _ : Fin k.toNat ↦ G.obj (𝟙_ _)) := by
  refine isIso_biproduct_of_matrix_inv _ _ (G.map (negLeftCrossing hk))
    (fun r ↦ G.map (leftCup hk r)) ?_ ?_ ?_ ?_ ?_
  · simp only [← G.map_comp, ← G.map_sum, ← G.map_add, inv_pos_EF hk, G.map_id]
  · rw [← G.map_comp, inv_pos_FE hk, G.map_id]
  · intro r; rw [← G.map_comp, inv_pos_cross_cap hk r, G.map_zero]
  · intro r; rw [← G.map_comp, inv_pos_cup_cross hk r, G.map_zero]
  · intro r s
    rw [← G.map_comp, inv_pos_cup_cap hk r s]
    split_ifs <;> simp

/-- Additive-functor bridge for `k < 0`: any additive functor from `QuantumHeisenbergCat R k z t`
to a preadditive category with finite biproducts sends the `(qinver2)` row morphism to a biproduct
isomorphism. -/
theorem isIso_map_inv_neg {D : Type v} [Category.{w} D] [Preadditive D]
    [HasFiniteBiproducts D] [HasBinaryBiproducts D]
    (G : QuantumHeisenbergCat R k z t ⥤ D) [G.Additive] (hk : k < 0) :
    IsIso (biprod.desc (G.map negRightCrossing)
      (biproduct.desc fun r : Fin (-k).toNat ↦ G.map (rightCup ≫ (objF ◁ dotPow r.val))) :
      (G.obj (objE ⊗ objF) ⊞ ⨁ fun _ : Fin (-k).toNat ↦ G.obj (𝟙_ _)) ⟶
        G.obj (objF ⊗ objE)) := by
  refine (isIso_biproduct_desc_iff _ _).mpr ⟨G.map (posLeftCrossing hk),
    fun r ↦ G.map (leftCap hk r), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [← G.map_comp, ← G.map_sum, ← G.map_add, inv_neg_FE hk, G.map_id]
  · rw [← G.map_comp, inv_neg_EF hk, G.map_id]
  · intro r; rw [← G.map_comp, inv_neg_cross_cap hk r, G.map_zero]
  · intro r; rw [← G.map_comp, inv_neg_cup_cross hk r, G.map_zero]
  · intro r s
    rw [← G.map_comp, inv_neg_cup_cap hk r s]
    split_ifs <;> simp

/-- Non-vacuity witness: `QuantumHeisenbergCat R k z t` is inhabited (by the monoidal unit). -/
theorem nonempty : Nonempty (QuantumHeisenbergCat R k z t) :=
  ⟨𝟙_ (QuantumHeisenbergCat R k z t)⟩

/-- Non-vacuity witness: the generating objects `objE` and `objF` are distinct. -/
theorem objE_ne_objF : (objE : QuantumHeisenbergCat R k z t) ≠ objF := by
  intro h
  have hw : [StrandDir.up] = [StrandDir.down] := congrArg obj h
  cases hw

/-- Non-vacuity witness: `objE` is distinct from the monoidal unit. -/
theorem objE_ne_tensorUnit :
    (objE : QuantumHeisenbergCat R k z t) ≠ 𝟙_ (QuantumHeisenbergCat R k z t) := by
  intro h
  have hw : [StrandDir.up] = [] := congrArg obj h
  cases hw

end QuantumHeisenbergCat

end CategoryTheory.Heisenberg
