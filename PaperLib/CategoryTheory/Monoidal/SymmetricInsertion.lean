/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.SymmetricPerm

import Mathlib.Data.List.InsertIdx

/-!
# Right-Associated Normal Forms and Insertion Isomorphisms for Free Symmetric Monoidal Categories

This module develops right-associated generator normal forms `ofList`, canonical append
isomorphisms `appendIso`, monoidal normalization isomorphisms `normIso`, and symmetric insertion
isomorphisms `insertIso` in `FreeSymmetricMonoidalCategory C`, including the Yang–Baxter interchange
law `insertIso_comm_le` for adjacent insertions. All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `CategoryTheory.FreeSymmetricMonoidalCategory.insertAt`: list insertion `L.insertIdx k c`.
* `CategoryTheory.FreeSymmetricMonoidalCategory.ofList`: canonical right-associated object in
  `FreeSymmetricMonoidalCategory C`.
* `CategoryTheory.FreeSymmetricMonoidalCategory.appendIso`: canonical isomorphism
  `ofList L₁ ⊗ ofList L₂ ≅ ofList (L₁ ++ L₂)`.
* `CategoryTheory.FreeSymmetricMonoidalCategory.normIso`: monoidal normalization
  `X ≅ ofList (toList X)`.
* `CategoryTheory.FreeSymmetricMonoidalCategory.insertIso`: insertion isomorphism
  `of c ⊗ ofList L ≅ ofList (insertAt c k L)`.
* `CategoryTheory.FreeSymmetricMonoidalCategory.swapMiddle`: adjacent tensor-factor swap
  `X ⊗ (Y ⊗ Z) ≅ Y ⊗ (X ⊗ Z)`.

## Main results

* `CategoryTheory.FreeSymmetricMonoidalCategory.toList_ofList`: flattening `ofList L` recovers `L`.
* `CategoryTheory.FreeSymmetricMonoidalCategory.appendIso_nil_right`: right unitality of
  `appendIso`.
* `CategoryTheory.FreeSymmetricMonoidalCategory.normIso_α_hom`,
  `CategoryTheory.FreeSymmetricMonoidalCategory.normIso_l_hom`,
  `CategoryTheory.FreeSymmetricMonoidalCategory.normIso_ρ_hom`: compatibility of `normIso` with
  associators and unitors.
* `CategoryTheory.FreeSymmetricMonoidalCategory.insertAt_comm_le`,
  `CategoryTheory.FreeSymmetricMonoidalCategory.insertIso_comm_le`: Yang–Baxter interchange laws
  for adjacent list and categorical insertions.

## References

* Saunders Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in
  Mathematics 5, Springer, 1998, Chapter XI, §1, Theorem 1, `doi:10.1007/978-1-4612-9839-7`.
* André Joyal and Ross Street, *Braided tensor categories*, Advances in Mathematics 102 (1993),
  20–78, `doi:10.1006/aima.1993.1055`.
* Ilya Beylin and Peter Dybjer, *Extracting a proof of coherence for monoidal categories from a
  proof of normalization for monoids*, Types for Proofs and Programs (TYPES 1995), Lecture Notes
  in Computer Science 1158, Springer, 1996, 47–61, `doi:10.1007/3-540-61780-9_61`.
* Tom Leinster, *Higher Operads, Higher Categories*, London Mathematical Society Lecture Note
  Series 298, Cambridge University Press, 2004, `doi:10.1017/cbo9780511525896`.

## Tags

free symmetric monoidal category, normal form, insertion isomorphism, coherence
-/

public section

universe u

namespace CategoryTheory

open MonoidalCategory BraidedCategory

namespace FreeSymmetricMonoidalCategory

local notation "FS" => FreeSymmetricMonoidalCategory

variable {C : Type u}

/-- Insert generator `c` at position `k` in a list `L`. -/
@[expose]
def insertAt (c : C) (k : ℕ) (L : List C) : List C :=
  L.insertIdx k c

/-- Definitional unfolding of `insertAt`. -/
theorem insertAt_def (c : C) (k : ℕ) (L : List C) : insertAt c k L = L.insertIdx k c := rfl

@[simp, grind =]
theorem insertAt_zero (c : C) (L : List C) : insertAt c 0 L = c :: L := rfl

@[simp, grind =]
theorem insertAt_succ_cons (c a : C) (k : ℕ) (L : List C) :
    insertAt c (k + 1) (a :: L) = a :: insertAt c k L := rfl

@[simp]
theorem length_insertAt {c : C} {k : ℕ} {L : List C} (hk : k ≤ L.length) :
    (insertAt c k L).length = L.length + 1 := by
  simp [insertAt, List.length_insertIdx, hk]

/-- Canonical right-associated normal-form object in `FreeSymmetricMonoidalCategory C`
corresponding to a list of generators. -/
@[expose]
def ofList : List C → FS C
  | [] => FreeSymmetricMonoidalCategory.unit
  | c :: L => (of c).tensor (ofList L)

/-- Definitional unfolding of `ofList`. -/
theorem ofList_def (L : List C) :
    ofList L = match L with | [] => unit | c :: L' => (of c).tensor (ofList L') := by
  cases L <;> rfl

@[simp, grind =]
theorem ofList_nil : ofList ([] : List C) = 𝟙_ (FS C) := rfl

/-- Constructor form of `ofList []`. -/
@[grind =]
theorem ofList_nil_ctor : ofList ([] : List C) = (unit : FS C) := rfl

@[simp, grind =]
theorem ofList_cons (c : C) (L : List C) : ofList (c :: L) = of c ⊗ ofList L := rfl

@[simp, grind =]
theorem toList_ofList (L : List C) : toList (ofList L) = L := by
  induction L with
  | nil => rfl
  | cons c L ih => simp [ih]

/-- Canonical associator/unitor isomorphism `ofList L₁ ⊗ ofList L₂ ≅ ofList (L₁ ++ L₂)`. -/
def appendIso : ∀ (L₁ L₂ : List C), ofList L₁ ⊗ ofList L₂ ≅ ofList (L₁ ++ L₂)
  | [], L₂ => λ_ (ofList L₂)
  | c :: L₁, L₂ =>
    α_ (of c) (ofList L₁) (ofList L₂) ≪≫ whiskerLeftIso (of c) (appendIso L₁ L₂)

@[simp]
theorem appendIso_nil (L₂ : List C) : appendIso ([] : List C) L₂ = λ_ (ofList L₂) := by
  conv_lhs => unfold appendIso

@[simp]
theorem appendIso_cons (c : C) (L₁ L₂ : List C) :
    appendIso (c :: L₁) L₂ =
      α_ (of c) (ofList L₁) (ofList L₂) ≪≫ whiskerLeftIso (of c) (appendIso L₁ L₂) := by
  (conv_lhs => unfold appendIso); rfl

/-- Canonical monoidal normalization isomorphism `X ≅ ofList (toList X)` in
`FreeSymmetricMonoidalCategory C`. -/
def normIso : ∀ X : FS C, X ≅ ofList (toList X)
  | of c => (ρ_ (of c)).symm
  | unit => Iso.refl _
  | tensor X Y => tensorIso (normIso X) (normIso Y) ≪≫ appendIso (toList X) (toList Y)

@[simp]
theorem normIso_of (c : C) : normIso (of c) = (ρ_ (of c)).symm := by
  conv_lhs => unfold normIso

/-- Normalization of the formal unit constructor `unit` is the identity isomorphism. -/
theorem normIso_unit_ctor : normIso (unit : FS C) = Iso.refl (unit : FS C) := by
  conv_lhs => unfold normIso

private lemma normIso_heq_elim {A B : FS C} (h : A = B) {iso : B ≅ ofList (toList B)}
    (he : HEq (normIso A) iso) : normIso B = iso := by
  subst h; exact eq_of_heq he

private lemma iso_refl_heq {X Y : FS C} (h : X = Y) : HEq (Iso.refl X) (Iso.refl Y) := by
  subst h; rfl

@[simp]
theorem normIso_unit : normIso (𝟙_ (FS C)) = Iso.refl (𝟙_ (FS C)) :=
  normIso_heq_elim unit_eq_unit ((heq_of_eq normIso_unit_ctor).trans (iso_refl_heq unit_eq_unit))

@[simp]
theorem normIso_tensor (X Y : FS C) :
    normIso (X ⊗ Y) = tensorIso (normIso X) (normIso Y) ≪≫ appendIso (toList X) (toList Y) :=
  normIso_heq_elim (tensor_eq_tensor (X := X) (Y := Y)) (by
    (conv_lhs => unfold normIso); exact HEq.rfl)

/-- Transport an isomorphism's `.hom` along `HEq` to a composition with `eqToHom`. -/
theorem iso_heq_hom {X X' Y Y' : FS C} (hx : X = X') (hy : Y = Y')
    {e : X ≅ Y} {e' : X' ≅ Y'} (he : HEq e e') :
    e.hom = eqToHom hx ≫ e'.hom ≫ eqToHom hy.symm := by
  subst hx hy; cases eq_of_heq he; simp

/-- Transport an isomorphism's `.inv` along `HEq` to a composition with `eqToHom`. -/
theorem iso_heq_inv {X X' Y Y' : FS C} (hx : X = X') (hy : Y = Y')
    {e : X ≅ Y} {e' : X' ≅ Y'} (he : HEq e e') :
    e.inv = eqToHom hy ≫ e'.inv ≫ eqToHom hx.symm := by
  subst hx hy; cases eq_of_heq he; simp

/-- Rewrite `eqToHom (congrArg (· ⊗ Y) h)` as a right whiskering. -/
theorem eqToHom_tensor_left {X X' : FS C} (Y : FS C) (h : X = X') :
    eqToHom (congrArg (· ⊗ Y) h) = eqToHom h ▷ Y := by
  subst h; simp

/-- Rewrite `eqToHom (congrArg (X ⊗ ·) h)` as a left whiskering. -/
theorem eqToHom_tensor_right (X : FS C) {Y Y' : FS C} (h : Y = Y') :
    eqToHom (congrArg (X ⊗ ·) h) = X ◁ eqToHom h := by
  subst h; simp

/-- Rewrite `eqToHom h₁ ⊗ₘ eqToHom h₂` as a single `eqToHom`. -/
theorem eqToHom_tensorHom_eqToHom {A₁ B₁ A₂ B₂ : FS C} (h₁ : A₁ = B₁) (h₂ : A₂ = B₂) :
    eqToHom h₁ ⊗ₘ eqToHom h₂ = eqToHom (congrArg₂ (· ⊗ ·) h₁ h₂) := by
  subst h₁ h₂; simp

/-- `.hom` unfolding for `appendIso [] L₂`. -/
theorem appendIso_nil_hom (L₂ : List C) :
    (appendIso ([] : List C) L₂).hom =
      eqToHom (congrArg (· ⊗ ofList L₂) ofList_nil) ≫ (λ_ (ofList L₂)).hom := by
  simpa using iso_heq_hom (congrArg (· ⊗ ofList L₂) ofList_nil) rfl (heq_of_eq (appendIso_nil L₂))

/-- `.inv` unfolding for `appendIso [] L₂`. -/
theorem appendIso_nil_inv (L₂ : List C) :
    (appendIso ([] : List C) L₂).inv =
      (λ_ (ofList L₂)).inv ≫ eqToHom (congrArg (· ⊗ ofList L₂) ofList_nil).symm := by
  simp

/-- `.hom` unfolding for `appendIso (c :: L₁) L₂`. -/
theorem appendIso_cons_hom (c : C) (L₁ L₂ : List C) :
    (appendIso (c :: L₁) L₂).hom =
      eqToHom (congrArg (· ⊗ ofList L₂) (ofList_cons c L₁)) ≫
        (α_ (of c) (ofList L₁) (ofList L₂)).hom ≫
        (of c ◁ (appendIso L₁ L₂).hom) ≫
        eqToHom (ofList_cons c (L₁ ++ L₂)).symm := by
  simpa [Category.assoc] using iso_heq_hom
    (congrArg (· ⊗ ofList L₂) (ofList_cons c L₁)) (ofList_cons c (L₁ ++ L₂))
    (heq_of_eq (appendIso_cons c L₁ L₂))

/-- `.inv` unfolding for `appendIso (c :: L₁) L₂`. -/
theorem appendIso_cons_inv (c : C) (L₁ L₂ : List C) :
    (appendIso (c :: L₁) L₂).inv =
      eqToHom (ofList_cons c (L₁ ++ L₂)) ≫
        (of c ◁ (appendIso L₁ L₂).inv) ≫
        (α_ (of c) (ofList L₁) (ofList L₂)).inv ≫
        eqToHom (congrArg (· ⊗ ofList L₂) (ofList_cons c L₁)).symm := by
  simpa [Category.assoc] using iso_heq_inv
    (congrArg (· ⊗ ofList L₂) (ofList_cons c L₁)) (ofList_cons c (L₁ ++ L₂))
    (heq_of_eq (appendIso_cons c L₁ L₂))

private lemma normIso_unit_hom :
    (normIso (𝟙_ (FS C))).hom =
      eqToHom (ofList_nil.symm.trans (congrArg ofList (toList_unit (C := C)).symm)) := by
  have hp : ofList (toList (𝟙_ (FS C))) = 𝟙_ (FS C) :=
    (ofList_nil.symm.trans (congrArg ofList (toList_unit (C := C)).symm)).symm
  have h := iso_heq_hom rfl hp (heq_of_eq (normIso_unit (C := C)))
  simpa only [Iso.refl_hom, eqToHom_refl, Category.id_comp, Category.comp_id] using h

private lemma normIso_tensor_hom (X Y : FS C) :
    (normIso (X ⊗ Y)).hom =
      ((normIso X).hom ⊗ₘ (normIso Y).hom) ≫ (appendIso (toList X) (toList Y)).hom ≫
        eqToHom (congrArg ofList (toList_tensor X Y).symm) := by
  simp

private lemma appendIso_eqToHom_left {L₁ L₁' L₂ : List C} (h : L₁ = L₁') :
    (appendIso L₁ L₂).hom =
      eqToHom (congrArg (· ⊗ ofList L₂) (congrArg ofList h)) ≫ (appendIso L₁' L₂).hom ≫
        eqToHom (congrArg ofList (congrArg (· ++ L₂) h.symm)) := by
  subst h; simp

private lemma appendIso_eqToHom_right (L₁ : List C) {L₂ L₂' : List C} (h : L₂ = L₂') :
    (appendIso L₁ L₂).hom =
      eqToHom (congrArg (ofList L₁ ⊗ ·) (congrArg ofList h)) ≫ (appendIso L₁ L₂').hom ≫
        eqToHom (congrArg ofList (congrArg (L₁ ++ ·) h.symm)) := by
  subst h; simp

private lemma whiskerLeft_of_eqToHom_ofList (c : C) {L₁ L₂ : List C} (h : L₁ = L₂) :
    (of c ◁ eqToHom (congrArg ofList h)) ≫ eqToHom (ofList_cons c L₂).symm =
      eqToHom (ofList_cons c L₁).symm ≫ eqToHom (congrArg ofList (congrArg (c :: ·) h)) := by
  subst h
  simp only [eqToHom_refl, whiskerLeft_id, Category.id_comp, Category.comp_id]

private lemma eqToHom_cancel₃ {A B D E : FS C} (h₁ : A = B) (h₂ : B = D) (h₃ : D = E) :
    eqToHom h₁ ≫ eqToHom h₂ ≫ eqToHom h₃ = eqToHom (h₁.trans (h₂.trans h₃)) := by
  rw [← Category.assoc, eqToHom_trans, eqToHom_trans]

private lemma whiskerLeft_eqToHom_cancel₃ (X : FS C) {A B D : FS C}
    (h₁ : A = B) (h₂ : B = D) (h₃ : D = A) :
    (X ◁ eqToHom h₁) ≫ (X ◁ eqToHom h₂) ≫ (X ◁ eqToHom h₃) = 𝟙 (X ⊗ A) := by
  simp only [← whiskerLeft_comp, eqToHom_trans, eqToHom_refl, whiskerLeft_id]

private lemma whiskerRight_eqToHom_cancel₃ {A B D : FS C} (Y : FS C)
    (h₁ : A = B) (h₂ : B = D) (h₃ : D = A) :
    (eqToHom h₁ ▷ Y) ≫ (eqToHom h₂ ▷ Y) ≫ (eqToHom h₃ ▷ Y) = 𝟙 (A ⊗ Y) := by
  simp only [← comp_whiskerRight, eqToHom_trans, eqToHom_refl, id_whiskerRight]

/-- Right unit law for `appendIso`. -/
theorem appendIso_nil_right :
    ∀ L : List C,
      (appendIso L []).hom =
        (ofList L ◁ eqToHom (ofList_nil (C := C))) ≫ (ρ_ (ofList L)).hom ≫
          eqToHom (congrArg ofList (List.append_nil L).symm)
  | [] => by
    -- Base case: transport `λ_ (ofList [])` to `ρ_ (ofList [])` via `λ_ 𝟙_ = ρ_ 𝟙_`.
    rw [appendIso_nil_hom, eqToHom_tensor_left (ofList ([] : List C)) (ofList_nil (C := C))]
    simp only [eqToHom_refl, Category.comp_id]
    have hlu := leftUnitor_naturality (eqToHom (ofList_nil (C := C)))
    have hru := rightUnitor_naturality (eqToHom (ofList_nil (C := C)))
    have h2 : (λ_ (ofList ([] : List C))).hom =
        (𝟙_ (FS C) ◁ eqToHom (ofList_nil (C := C))) ≫ (λ_ (𝟙_ (FS C))).hom ≫
          eqToHom (ofList_nil (C := C)).symm := by
      rw [← Category.assoc, hlu, Category.assoc, eqToHom_trans, eqToHom_refl _ rfl,
        Category.comp_id]
    rw [h2]
    slice_lhs 1 2 => rw [← whisker_exchange]
    simp only [Category.assoc]
    rw [show (λ_ (𝟙_ (FS C))).hom = (ρ_ (𝟙_ (FS C))).hom by monoidal]
    slice_lhs 2 3 => rw [hru]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  | c :: L' => by
    -- Inductive step: apply `rightUnitor_tensor_hom` and naturality of `α_` and `ρ_`.
    have ih := appendIso_nil_right L'
    rw [appendIso_cons_hom, ih, whiskerLeft_comp, whiskerLeft_comp, ← Category.assoc]
    have h1 : (α_ (of c) (ofList L') (ofList ([] : List C))).hom ≫
        (of c ◁ (ofList L' ◁ eqToHom (ofList_nil (C := C)))) ≫
        (of c ◁ (ρ_ (ofList L')).hom) =
        ((of c ⊗ ofList L') ◁ eqToHom (ofList_nil (C := C))) ≫
          (ρ_ (of c ⊗ ofList L')).hom := by
      have hx := associator_naturality_right (of c) (ofList L') (eqToHom (ofList_nil (C := C)))
      slice_lhs 1 2 => rw [← hx]
      rw [Category.assoc]; congr 1
      exact (rightUnitor_tensor_hom (of c) (ofList L')).symm
    have h2 : eqToHom (congrArg (· ⊗ ofList ([] : List C)) (ofList_cons c L')) ≫
        ((of c ⊗ ofList L') ◁ eqToHom (ofList_nil (C := C))) =
        (ofList (c :: L') ◁ eqToHom (ofList_nil (C := C))) ≫
          (eqToHom (ofList_cons c L') ▷ 𝟙_ (FS C)) := by
      rw [eqToHom_tensor_left, whisker_exchange]
    slice_lhs 2 4 => rw [h1]
    slice_lhs 1 2 => rw [h2]
    simp only [Category.assoc]
    congr 1
    slice_lhs 1 2 => rw [rightUnitor_naturality (eqToHom (ofList_cons c L'))]
    simp only [Category.assoc]
    congr 1
    rw [whiskerLeft_of_eqToHom_ofList c (List.append_nil L').symm, ← Category.assoc,
      eqToHom_trans, eqToHom_refl _ rfl, Category.id_comp]

private lemma appendIso_assoc :
    ∀ (L₁ L₂ L₃ : List C),
      (α_ (ofList L₁) (ofList L₂) (ofList L₃)).hom ≫
        (ofList L₁ ◁ (appendIso L₂ L₃).hom) ≫ (appendIso L₁ (L₂ ++ L₃)).hom =
      ((appendIso L₁ L₂).hom ▷ ofList L₃) ≫ (appendIso (L₁ ++ L₂) L₃).hom ≫
        eqToHom (congrArg ofList (List.append_assoc L₁ L₂ L₃))
  | [], L₂, L₃ => by
    -- Base case: reduce to `leftUnitor_tensor_hom` and naturality of `λ_`.
    have heq : eqToHom (congrArg ofList (List.append_assoc ([] : List C) L₂ L₃)) =
        𝟙 (ofList (([] ++ L₂) ++ L₃)) := eqToHom_refl _ rfl
    rw [heq, Category.comp_id]
    change (α_ (ofList ([] : List C)) (ofList L₂) (ofList L₃)).hom ≫
        (ofList ([] : List C) ◁ (appendIso L₂ L₃).hom) ≫ (appendIso [] (L₂ ++ L₃)).hom =
      ((appendIso [] L₂).hom ▷ ofList L₃) ≫ (appendIso L₂ L₃).hom
    rw [appendIso_nil_hom L₂, appendIso_nil_hom (L₂ ++ L₃),
      eqToHom_tensor_left (ofList L₂) (ofList_nil (C := C)),
      eqToHom_tensor_left (ofList (L₂ ++ L₃)) (ofList_nil (C := C))]
    simp only [comp_whiskerRight, Category.assoc]
    slice_lhs 2 3 => rw [whisker_exchange]
    slice_lhs 1 2 => rw [← associator_naturality_left]
    simp only [Category.assoc]
    have hx2 : (α_ (𝟙_ (FS C)) (ofList L₂) (ofList L₃)).hom ≫
        (𝟙_ (FS C) ◁ (appendIso L₂ L₃).hom) ≫ (λ_ (ofList (L₂ ++ L₃))).hom =
        ((λ_ (ofList L₂)).hom ▷ ofList L₃) ≫ (appendIso L₂ L₃).hom := by
      slice_lhs 2 3 => rw [leftUnitor_naturality]
      rw [← Category.assoc]; congr 1
      rw [leftUnitor_tensor_hom, Iso.hom_inv_id_assoc]
    slice_lhs 2 4 => rw [hx2]
  | c :: L₁, L₂, L₃ => by
    -- Inductive step: apply pentagon identity and induction hypothesis under `of c ◁ ·`.
    have ih := appendIso_assoc L₁ L₂ L₃
    change (α_ (ofList (c :: L₁)) (ofList L₂) (ofList L₃)).hom ≫
        (ofList (c :: L₁) ◁ (appendIso L₂ L₃).hom) ≫ (appendIso (c :: L₁) (L₂ ++ L₃)).hom =
      ((appendIso (c :: L₁) L₂).hom ▷ ofList L₃) ≫ (appendIso (c :: (L₁ ++ L₂)) L₃).hom ≫
        eqToHom (congrArg ofList (congrArg (c :: ·) (List.append_assoc L₁ L₂ L₃)))
    have hc1 : ((eqToHom (ofList_cons c L₁) ▷ ofList L₂) ▷ ofList L₃) ≫
        (α_ (of c ⊗ ofList L₁) (ofList L₂) (ofList L₃)).hom =
        (α_ (ofList (c :: L₁)) (ofList L₂) (ofList L₃)).hom ≫
          (eqToHom (ofList_cons c L₁) ▷ (ofList L₂ ⊗ ofList L₃)) :=
      associator_naturality_left _ _ _
    have hcore : (α_ (of c ⊗ ofList L₁) (ofList L₂) (ofList L₃)).hom ≫
        ((of c ⊗ ofList L₁) ◁ (appendIso L₂ L₃).hom) ≫
        (α_ (of c) (ofList L₁) (ofList (L₂ ++ L₃))).hom ≫
        (of c ◁ (appendIso L₁ (L₂ ++ L₃)).hom) =
      (((α_ (of c) (ofList L₁) (ofList L₂)).hom ≫ (of c ◁ (appendIso L₁ L₂).hom)) ▷ ofList L₃) ≫
        (α_ (of c) (ofList (L₁ ++ L₂)) (ofList L₃)).hom ≫
        (of c ◁ (appendIso (L₁ ++ L₂) L₃).hom) ≫
        (of c ◁ eqToHom (congrArg ofList (List.append_assoc L₁ L₂ L₃))) := by
      have hnat1 : ((of c ⊗ ofList L₁) ◁ (appendIso L₂ L₃).hom) ≫
          (α_ (of c) (ofList L₁) (ofList (L₂ ++ L₃))).hom =
          (α_ (of c) (ofList L₁) (ofList L₂ ⊗ ofList L₃)).hom ≫
            (of c ◁ (ofList L₁ ◁ (appendIso L₂ L₃).hom)) :=
        associator_naturality_right (of c) (ofList L₁) (appendIso L₂ L₃).hom
      slice_lhs 2 3 => rw [hnat1]
      have hpent : (α_ (of c ⊗ ofList L₁) (ofList L₂) (ofList L₃)).hom ≫
          (α_ (of c) (ofList L₁) (ofList L₂ ⊗ ofList L₃)).hom =
          ((α_ (of c) (ofList L₁) (ofList L₂)).hom ▷ ofList L₃) ≫
            (α_ (of c) (ofList L₁ ⊗ ofList L₂) (ofList L₃)).hom ≫
            (of c ◁ (α_ (ofList L₁) (ofList L₂) (ofList L₃)).hom) := by monoidal
      slice_lhs 1 2 => rw [hpent]
      simp only [Category.assoc]
      slice_lhs 3 5 => rw [← whiskerLeft_comp, ← whiskerLeft_comp, ih]
      simp only [whiskerLeft_comp]
      slice_lhs 2 3 =>
        rw [(associator_naturality_middle (of c) (appendIso L₁ L₂).hom (ofList L₃)).symm]
      simp only [comp_whiskerRight, Category.assoc]
    rw [appendIso_cons_hom c L₁ (L₂ ++ L₃), appendIso_cons_hom c L₁ L₂,
      appendIso_cons_hom c (L₁ ++ L₂) L₃,
      eqToHom_tensor_left (ofList (L₂ ++ L₃)) (ofList_cons c L₁),
      eqToHom_tensor_left (ofList L₂) (ofList_cons c L₁),
      eqToHom_tensor_left (ofList L₃) (ofList_cons c (L₁ ++ L₂))]
    simp only [comp_whiskerRight, Category.assoc]
    slice_lhs 2 3 => rw [whisker_exchange (eqToHom (ofList_cons c L₁)) (appendIso L₂ L₃).hom]
    slice_lhs 1 2 => rw [← hc1]
    simp only [Category.assoc]
    slice_lhs 2 5 => rw [hcore]
    simp only [Category.assoc]
    rw [whiskerLeft_of_eqToHom_ofList c (List.append_assoc L₁ L₂ L₃)]
    have htr2 : (eqToHom (ofList_cons c (L₁ ++ L₂)).symm ▷ ofList L₃) ≫
        (eqToHom (ofList_cons c (L₁ ++ L₂)) ▷ ofList L₃) =
        𝟙 ((of c ⊗ ofList (L₁ ++ L₂)) ⊗ ofList L₃) := by
      simp only [← comp_whiskerRight, eqToHom_trans, eqToHom_refl, id_whiskerRight]
    slice_rhs 4 5 => rw [htr2]
    simp only [comp_whiskerRight, Category.id_comp, Category.assoc]

/-- Compatibility of `normIso` with the associator `α_`. -/
theorem normIso_α_hom (X Y Z : FS C) :
    (α_ X Y Z).hom ≫ (normIso (X ⊗ (Y ⊗ Z))).hom =
      (normIso ((X ⊗ Y) ⊗ Z)).hom ≫ eqToHom (congrArg ofList (List.append_assoc _ _ _)) := by
  -- Step 1: Expand `normIso` on tensor products and factor out `normIso` components.
  rw [normIso_tensor_hom, normIso_tensor_hom, normIso_tensor_hom, normIso_tensor_hom]
  have h1 : (normIso X).hom ⊗ₘ
      (((normIso Y).hom ⊗ₘ (normIso Z).hom) ≫ (appendIso (toList Y) (toList Z)).hom ≫
        eqToHom (congrArg ofList (toList_tensor Y Z).symm)) =
      ((normIso X).hom ⊗ₘ ((normIso Y).hom ⊗ₘ (normIso Z).hom)) ≫
        (ofList (toList X) ◁ (appendIso (toList Y) (toList Z)).hom) ≫
        (ofList (toList X) ◁ eqToHom (congrArg ofList (toList_tensor Y Z).symm)) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Category.comp_id, Category.comp_id]
  have h2 : (((normIso X).hom ⊗ₘ (normIso Y).hom) ≫ (appendIso (toList X) (toList Y)).hom ≫
        eqToHom (congrArg ofList (toList_tensor X Y).symm)) ⊗ₘ (normIso Z).hom =
      (((normIso X).hom ⊗ₘ (normIso Y).hom) ⊗ₘ (normIso Z).hom) ≫
        ((appendIso (toList X) (toList Y)).hom ▷ ofList (toList Z)) ≫
        (eqToHom (congrArg ofList (toList_tensor X Y).symm) ▷ ofList (toList Z)) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Category.comp_id, Category.comp_id]
  rw [h1, h2]
  simp only [Category.assoc]
  -- Step 2: Pull `α_` across the normalized factors and transport `toList_tensor` past `appendIso`.
  slice_lhs 1 2 => rw [← associator_naturality (normIso X).hom (normIso Y).hom (normIso Z).hom]
  have hR : (ofList (toList X) ◁ eqToHom (congrArg ofList (toList_tensor Y Z).symm)) ≫
      (appendIso (toList X) (toList (Y ⊗ Z))).hom =
      (appendIso (toList X) (toList Y ++ toList Z)).hom ≫
        eqToHom (congrArg ofList (congrArg (toList X ++ ·) (toList_tensor Y Z).symm)) := by
    rw [appendIso_eqToHom_right (toList X) (toList_tensor Y Z),
      eqToHom_tensor_right (ofList (toList X)) (congrArg ofList (toList_tensor Y Z)),
      ← Category.assoc, ← Category.assoc, ← whiskerLeft_comp, eqToHom_trans,
      eqToHom_refl _ rfl, whiskerLeft_id, Category.id_comp]
  have hL : (eqToHom (congrArg ofList (toList_tensor X Y).symm) ▷ ofList (toList Z)) ≫
      (appendIso (toList (X ⊗ Y)) (toList Z)).hom =
      (appendIso (toList X ++ toList Y) (toList Z)).hom ≫
        eqToHom (congrArg ofList (congrArg (· ++ toList Z) (toList_tensor X Y).symm)) := by
    rw [appendIso_eqToHom_left (toList_tensor X Y),
      eqToHom_tensor_left (ofList (toList Z)) (congrArg ofList (toList_tensor X Y)),
      ← Category.assoc, ← Category.assoc, ← comp_whiskerRight, eqToHom_trans,
      eqToHom_refl _ rfl, id_whiskerRight, Category.id_comp]
  slice_lhs 4 5 => rw [hR]
  slice_rhs 3 4 => rw [hL]
  -- Step 3: Apply associativity of `appendIso` and coalesce trailing `eqToHom` transports.
  simp only [Category.assoc]
  slice_lhs 2 4 => rw [appendIso_assoc]
  simp only [Category.assoc, eqToHom_trans]
  congr 3

/-- Compatibility of `normIso` with the left unitor `λ_`. -/
theorem normIso_l_hom (X : FS C) :
    (λ_ X).hom ≫ (normIso X).hom =
      (normIso (𝟙_ (FS C) ⊗ X)).hom ≫ eqToHom (congrArg ofList (List.nil_append _)) := by
  have hlt : (𝟙_ (FS C) ⊗ X).toList = X.toList := by simp
  change (λ_ X).hom ≫ (normIso X).hom =
    (normIso (𝟙_ (FS C) ⊗ X)).hom ≫ eqToHom (congrArg ofList hlt)
  rw [normIso_tensor_hom, normIso_unit_hom, appendIso_eqToHom_left toList_unit, appendIso_nil_hom,
    eqToHom_tensor_left (ofList (toList X)) (congrArg ofList (toList_unit (C := C))),
    eqToHom_tensor_left (ofList (toList X)) (ofList_nil (C := C))]
  have h1 : (eqToHom (ofList_nil.symm.trans (congrArg ofList (toList_unit (C := C)).symm)) ⊗ₘ
        (normIso X).hom) =
      (𝟙 (𝟙_ (FS C)) ⊗ₘ (normIso X).hom) ≫
        (eqToHom (ofList_nil.symm.trans (congrArg ofList (toList_unit (C := C)).symm)) ▷
          ofList (toList X)) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [h1]
  simp only [Category.assoc]
  slice_rhs 2 4 => rw [whiskerRight_eqToHom_cancel₃ (ofList (toList X)) _ _ _]
  simp only [Category.id_comp, Category.assoc, id_tensorHom]
  rw [leftUnitor_naturality_assoc]
  congr 1
  simp only [eqToHom_cancel₃, eqToHom_refl]
  exact (Category.comp_id _).symm

/-- Compatibility of `normIso` with the right unitor `ρ_`. -/
theorem normIso_ρ_hom (X : FS C) :
    (ρ_ X).hom ≫ (normIso X).hom =
      (normIso (X ⊗ 𝟙_ (FS C))).hom ≫ eqToHom (congrArg ofList (List.append_nil _)) := by
  have hlt : (X ⊗ 𝟙_ (FS C)).toList = X.toList := by simp
  change (ρ_ X).hom ≫ (normIso X).hom =
    (normIso (X ⊗ 𝟙_ (FS C))).hom ≫ eqToHom (congrArg ofList hlt)
  rw [normIso_tensor_hom, normIso_unit_hom, appendIso_eqToHom_right (toList X) toList_unit,
    appendIso_nil_right,
    eqToHom_tensor_right (ofList (toList X)) (congrArg ofList (toList_unit (C := C)))]
  have h1 : ((normIso X).hom ⊗ₘ
        eqToHom (ofList_nil.symm.trans (congrArg ofList (toList_unit (C := C)).symm))) =
      ((normIso X).hom ⊗ₘ 𝟙 (𝟙_ (FS C))) ≫
        (ofList (toList X) ◁
          eqToHom (ofList_nil.symm.trans (congrArg ofList (toList_unit (C := C)).symm))) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [h1]
  simp only [Category.assoc]
  slice_rhs 2 4 => rw [whiskerLeft_eqToHom_cancel₃ (ofList (toList X)) _ _ _]
  simp only [Category.id_comp, Category.assoc, tensorHom_id]
  rw [rightUnitor_naturality_assoc]
  congr 1
  rw [← Category.assoc (eqToHom _), eqToHom_trans]
  simp only [eqToHom_cancel₃, eqToHom_refl]
  exact (Category.comp_id _).symm

/-- Insertion isomorphism moving `of c` into position `k` of `ofList L`. -/
def insertIso (c : C) : ∀ (L : List C) (k : ℕ), k ≤ L.length →
    (of c ⊗ ofList L ≅ ofList (insertAt c k L))
  | L, 0, _ => Iso.refl (of c ⊗ ofList L)
  | [], _ + 1, hk => False.elim (Nat.not_succ_le_zero _ hk)
  | a :: L', k + 1, hk =>
    (α_ (of c) (of a) (ofList L')).symm ≪≫
      whiskerRightIso (β_ (of c) (of a)) (ofList L') ≪≫
      α_ (of a) (of c) (ofList L') ≪≫
      whiskerLeftIso (of a) (insertIso c L' k (Nat.le_of_succ_le_succ hk))

@[simp]
theorem insertIso_zero (c : C) (L : List C) (hk : 0 ≤ L.length) :
    insertIso c L 0 hk = Iso.refl (of c ⊗ ofList L) := by
  unfold insertIso; rfl

@[simp]
theorem insertIso_succ_cons (c a : C) (L' : List C) (k : ℕ) (hk : k + 1 ≤ (a :: L').length) :
    insertIso c (a :: L') (k + 1) hk =
      (α_ (of c) (of a) (ofList L')).symm ≪≫
        whiskerRightIso (β_ (of c) (of a)) (ofList L') ≪≫
        α_ (of a) (of c) (ofList L') ≪≫
        whiskerLeftIso (of a) (insertIso c L' k (Nat.le_of_succ_le_succ hk)) := by
  (conv_lhs => unfold insertIso); rfl

/-- Naturality of `insertIso` under list equalities. -/
theorem insertIso_eqToHom_list (c : C) {L₁ L₂ : List C} (h : L₁ = L₂)
    (k : ℕ) (hk₁ : k ≤ L₁.length) (hk₂ : k ≤ L₂.length) :
    (of c ◁ eqToHom (congrArg ofList h)) ≫ (insertIso c L₂ k hk₂).hom =
      (insertIso c L₁ k hk₁).hom ≫
        eqToHom (congrArg ofList (congrArg (insertAt c k) h)) := by
  subst h; simp

private lemma insertIso_eqToHom_list_rev (c : C) {L₁ L₂ : List C} (h : L₁ = L₂)
    (k : ℕ) (hk₁ : k ≤ L₁.length) (hk₂ : k ≤ L₂.length) :
    (insertIso c L₂ k hk₂).hom =
      (of c ◁ eqToHom (congrArg ofList h.symm)) ≫ (insertIso c L₁ k hk₁).hom ≫
        eqToHom (congrArg ofList (congrArg (insertAt c k) h)) := by
  subst h; simp

/-- `.hom` unfolding of `insertIso` at `k = 0`. -/
theorem insertIso_eq_of_zero (c : C) {L : List C} {k : ℕ} (hk : k ≤ L.length)
    (hk0 : k = 0) :
    (insertIso c L k hk).hom =
      eqToHom ((ofList_cons c L).symm.trans
        (congrArg ofList (by rw [hk0, insertAt_zero] : c :: L = insertAt c k L))) := by
  subst hk0
  have h := iso_heq_hom rfl
    ((congrArg ofList (insertAt_zero c L)).trans (ofList_cons c L))
    (heq_of_eq (insertIso_zero c L hk))
  simpa only [Iso.refl_hom, eqToHom_refl, Category.id_comp, Category.comp_id] using h

/-- Commutation of two list insertions when `i ≤ j`. -/
theorem insertAt_comm_le (c₁ c₂ : C) :
    ∀ {L : List C} {i j : ℕ}, i ≤ j → j ≤ L.length →
      insertAt c₁ i (insertAt c₂ j L) = insertAt c₂ (j + 1) (insertAt c₁ i L)
  | L, 0, _, _, _ => by simp [insertAt]
  | [], _ + 1, _, _, hj => False.elim (by simp only [List.length_nil] at hj; omega)
  | _ :: _, _ + 1, 0, hij, _ => False.elim (Nat.not_succ_le_zero _ hij)
  | a :: L', i + 1, j + 1, hij, hj => by
    simp only [insertAt_succ_cons]
    exact congrArg (a :: ·) (insertAt_comm_le c₁ c₂ (Nat.le_of_succ_le_succ hij)
      (Nat.le_of_succ_le_succ hj))

/-- Swap the first two tensor factors `X ⊗ (Y ⊗ Z) ≅ Y ⊗ (X ⊗ Z)`. -/
@[expose]
def swapMiddle (X Y Z : FS C) : X ⊗ (Y ⊗ Z) ≅ Y ⊗ (X ⊗ Z) :=
  (α_ X Y Z).symm ≪≫ whiskerRightIso (β_ X Y) Z ≪≫ α_ Y X Z

/-- `.hom` unfolding of `insertIso` at `k + 1` on `a :: L'`. -/
theorem insertIso_succ_cons_hom (c a : C) (L' : List C) (k : ℕ)
    (hk : k + 1 ≤ (a :: L').length) :
    (insertIso c (a :: L') (k + 1) hk).hom =
      (of c ◁ eqToHom (ofList_cons a L')) ≫
        (swapMiddle (of c) (of a) (ofList L')).hom ≫
        (of a ◁ (insertIso c L' k (Nat.le_of_succ_le_succ hk)).hom) ≫
        eqToHom ((ofList_cons a (insertAt c k L')).symm.trans
          (congrArg ofList (insertAt_succ_cons c a k L').symm)) := by
  have hy : ofList (insertAt c (k + 1) (a :: L')) = of a ⊗ ofList (insertAt c k L') :=
    (congrArg ofList (insertAt_succ_cons c a k L')).trans (ofList_cons a (insertAt c k L'))
  have h := iso_heq_hom (congrArg (of c ⊗ ·) (ofList_cons a L')) hy
    (heq_of_eq (insertIso_succ_cons c a L' k hk))
  rw [eqToHom_tensor_right] at h
  simpa only [swapMiddle, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc] using h

private lemma swapMiddle_symm (X Y Z : FS C) :
    (swapMiddle X Y Z).hom ≫ (swapMiddle Y X Z).hom = 𝟙 (X ⊗ (Y ⊗ Z)) := by
  simp [swapMiddle, Category.assoc, ← comp_whiskerRight_assoc]

private lemma swapMiddle_natural {X Y Z W : FS C} (f : Z ⟶ W) :
    (X ◁ (Y ◁ f)) ≫ (swapMiddle X Y W).hom = (swapMiddle X Y Z).hom ≫ (Y ◁ (X ◁ f)) := by
  simp only [swapMiddle, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  rw [associator_inv_naturality_right_assoc]
  slice_lhs 2 3 => rw [whisker_exchange]
  simp only [Category.assoc, associator_naturality_right]

private lemma yb_whisker_right_tensor {X Y P Q : FS C} (f : X ⟶ Y) :
    f ▷ (P ⊗ Q) = (α_ X P Q).inv ≫ ((f ▷ P) ▷ Q) ≫ (α_ Y P Q).hom := by
  rw [← associator_inv_naturality_left_assoc]; simp

private lemma yb_whisker_left_right {X Y P Q : FS C} (f : X ⟶ Y) :
    P ◁ (f ▷ Q) = (α_ P X Q).inv ≫ ((P ◁ f) ▷ Q) ≫ (α_ P Y Q).hom := by
  rw [← associator_inv_naturality_middle_assoc]; simp

private lemma yb_lhs_reassoc (A B G Z : FS C) :
    (A ◁ (swapMiddle B G Z).hom) ≫ (swapMiddle A G (B ⊗ Z)).hom ≫ (G ◁ (swapMiddle A B Z).hom) =
      ((A ◁ (α_ B G Z).inv) ≫ (α_ A (B ⊗ G) Z).inv) ≫
        ((A ◁ (β_ B G).hom) ≫ (α_ A G B).inv ≫ ((β_ A G).hom ▷ B) ≫ (α_ G A B).hom ≫
          (G ◁ (β_ A B).hom)) ▷ Z ≫
        ((α_ G (B ⊗ A) Z).hom ≫ (G ◁ (α_ B A Z).hom)) := by
  simp only [swapMiddle, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  rw [yb_whisker_left_right (β_ B G).hom, yb_whisker_right_tensor (β_ A G).hom,
    yb_whisker_left_right (β_ A B).hom]
  simp only [Category.assoc]
  have m1 : (α_ A (G ⊗ B) Z).hom ≫ (A ◁ (α_ G B Z).hom) ≫ (α_ A G (B ⊗ Z)).inv ≫
      (α_ (A ⊗ G) B Z).inv = (α_ A G B).inv ▷ Z := by monoidal
  have m2 : (α_ (G ⊗ A) B Z).hom ≫ (α_ G A (B ⊗ Z)).hom ≫ (G ◁ (α_ A B Z).inv) ≫
      (α_ G (A ⊗ B) Z).inv = (α_ G A B).hom ▷ Z := by monoidal
  slice_lhs 4 7 => rw [m1]
  slice_lhs 6 9 => rw [m2]
  simp only [Category.assoc]

private lemma yb_rhs_reassoc (A B G Z : FS C) :
    (swapMiddle A B (G ⊗ Z)).hom ≫ (B ◁ (swapMiddle A G Z).hom) ≫ (swapMiddle B G (A ⊗ Z)).hom =
      ((A ◁ (α_ B G Z).inv) ≫ (α_ A (B ⊗ G) Z).inv) ≫
        ((α_ A B G).inv ≫ ((β_ A B).hom ▷ G) ≫ (α_ B A G).hom ≫ (B ◁ (β_ A G).hom) ≫
          (α_ B G A).inv ≫ ((β_ B G).hom ▷ A) ≫ (α_ G B A).hom) ▷ Z ≫
        ((α_ G (B ⊗ A) Z).hom ≫ (G ◁ (α_ B A Z).hom)) := by
  simp only [swapMiddle, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  rw [yb_whisker_right_tensor (β_ A B).hom, yb_whisker_left_right (β_ A G).hom,
    yb_whisker_right_tensor (β_ B G).hom]
  simp only [Category.assoc]
  have m0 : (α_ A B (G ⊗ Z)).inv ≫ (α_ (A ⊗ B) G Z).inv =
      (A ◁ (α_ B G Z).inv) ≫ (α_ A (B ⊗ G) Z).inv ≫ ((α_ A B G).inv ▷ Z) := by monoidal
  have m1 : (α_ (B ⊗ A) G Z).hom ≫ (α_ B A (G ⊗ Z)).hom ≫ (B ◁ (α_ A G Z).inv) ≫
      (α_ B (A ⊗ G) Z).inv = (α_ B A G).hom ▷ Z := by monoidal
  have m2 : (α_ B (G ⊗ A) Z).hom ≫ (B ◁ (α_ G A Z).hom) ≫ (α_ B G (A ⊗ Z)).inv ≫
      (α_ (B ⊗ G) A Z).inv = (α_ B G A).inv ▷ Z := by monoidal
  have m3 : (α_ (G ⊗ B) A Z).hom ≫ (α_ G B (A ⊗ Z)).hom =
      ((α_ G B A).hom ▷ Z) ≫ (α_ G (B ⊗ A) Z).hom ≫ (G ◁ (α_ B A Z).hom) := by monoidal
  slice_lhs 1 2 => rw [m0]
  slice_lhs 5 8 => rw [m1]
  slice_lhs 7 10 => rw [m2]
  slice_lhs 9 10 => rw [m3]

private lemma swapMiddle_yang_baxter (A B G Z : FS C) :
    (A ◁ (swapMiddle B G Z).hom) ≫ (swapMiddle A G (B ⊗ Z)).hom ≫ (G ◁ (swapMiddle A B Z).hom) =
      (swapMiddle A B (G ⊗ Z)).hom ≫ (B ◁ (swapMiddle A G Z).hom) ≫
        (swapMiddle B G (A ⊗ Z)).hom :=
  (yb_lhs_reassoc A B G Z).trans
    ((congrArg (fun k ↦ ((A ◁ (α_ B G Z).inv) ≫ (α_ A (B ⊗ G) Z).inv) ≫ k ▷ Z ≫
        ((α_ G (B ⊗ A) Z).hom ≫ (G ◁ (α_ B A Z).hom)))
      (BraidedCategory.yang_baxter A B G).symm).trans (yb_rhs_reassoc A B G Z).symm)

private lemma insertIso_comm_tail (a : C) {L₁ L₂ L₃ L₃' L₄ : List C}
    (h12 : L₂ = L₁) (h13 : a :: L₁ = L₃) (h34 : L₃ = L₄)
    (h23' : a :: L₂ = L₃') (h3'4 : L₃' = L₄) :
    (of a ◁ eqToHom (congrArg ofList h12)) ≫
      eqToHom ((ofList_cons a L₁).symm.trans (congrArg ofList h13)) ≫
      eqToHom (congrArg ofList h34) =
    eqToHom ((ofList_cons a L₂).symm.trans (congrArg ofList h23')) ≫
      eqToHom (congrArg ofList h3'4) := by
  subst h12; subst h13; subst h23'; subst h34
  simp only [eqToHom_refl, whiskerLeft_id, Category.id_comp, Category.comp_id]

/-- Yang–Baxter interchange law for adjacent `insertIso` insertions with `i ≤ j`. -/
theorem insertIso_comm_le (c₁ c₂ : C) :
    ∀ {L : List C} {i j : ℕ} (hi : i ≤ L.length) (hj : j ≤ L.length) (hij : i ≤ j),
      have hj' : j + 1 ≤ (insertAt c₁ i L).length := by rw [length_insertAt hi]; omega
      have hi' : i ≤ (insertAt c₂ j L).length := by rw [length_insertAt hj]; omega
      (of c₁ ◁ (insertIso c₂ L j hj).hom) ≫ (insertIso c₁ (insertAt c₂ j L) i hi').hom =
        (swapMiddle (of c₁) (of c₂) (ofList L)).hom ≫
          (of c₂ ◁ (insertIso c₁ L i hi).hom) ≫
          (insertIso c₂ (insertAt c₁ i L) (j + 1) hj').hom ≫
          eqToHom (congrArg ofList (insertAt_comm_le c₁ c₂ hij hj).symm)
  | L, 0, j, hi, hj, _ => by
    -- Base case (`i = 0`): cancel `swapMiddle` and reduce to `(j + 1)`-insertion.
    intro hj' hi'
    have heq1 : insertAt c₁ 0 L = c₁ :: L := insertAt_zero c₁ L
    have hj'' : j + 1 ≤ (c₁ :: L).length := by rw [← heq1]; exact hj'
    rw [insertIso_eq_of_zero c₁ hi' rfl, insertIso_eq_of_zero c₁ hi rfl,
      insertIso_eqToHom_list_rev c₂ heq1.symm (j + 1) hj'' hj',
      insertIso_succ_cons_hom c₂ c₁ L j hj'']
    simp only [Category.assoc]
    slice_rhs 2 4 => rw [whiskerLeft_eqToHom_cancel₃ (of c₂) _ _ _]
    simp only [Category.id_comp]
    slice_rhs 1 2 => rw [swapMiddle_symm]
    simp only [Category.id_comp, Category.assoc, eqToHom_trans]
  | [], _ + 1, _, hi, _, _ => False.elim (by simp at hi)
  | _ :: _, _ + 1, 0, _, _, hij => False.elim (Nat.not_succ_le_zero _ hij)
  | a :: L', i + 1, j + 1, hi, hj, hij => by
    -- Step 1: Unfold recursive insertions at `i + 1` and `j + 1` and cancel middle `eqToHom`s.
    intro hj' hi'
    have hiL : i ≤ L'.length := Nat.le_of_succ_le_succ hi
    have hjL : j ≤ L'.length := Nat.le_of_succ_le_succ hj
    have ih := insertIso_comm_le c₁ c₂ hiL hjL (Nat.le_of_succ_le_succ hij)
    have heq2 : a :: insertAt c₂ j L' = insertAt c₂ (j + 1) (a :: L') :=
      (insertAt_succ_cons c₂ a j L').symm
    have heq1 : a :: insertAt c₁ i L' = insertAt c₁ (i + 1) (a :: L') :=
      (insertAt_succ_cons c₁ a i L').symm
    have hi'' : i + 1 ≤ (a :: insertAt c₂ j L').length := by
      rw [List.length_cons, length_insertAt hjL]; omega
    have hj'' : j + 1 + 1 ≤ (a :: insertAt c₁ i L').length := by
      rw [List.length_cons, length_insertAt hiL]; omega
    rw [insertIso_succ_cons_hom c₂ a L' j hj,
      insertIso_eqToHom_list_rev c₁ heq2 (i + 1) hi'' hi',
      insertIso_succ_cons_hom c₁ a (insertAt c₂ j L') i hi'',
      insertIso_succ_cons_hom c₁ a L' i hi,
      insertIso_eqToHom_list_rev c₂ heq1 (j + 1 + 1) hj'' hj',
      insertIso_succ_cons_hom c₂ a (insertAt c₁ i L') (j + 1) hj'']
    simp only [whiskerLeft_comp, Category.assoc]
    slice_lhs 4 6 => rw [whiskerLeft_eqToHom_cancel₃ (of c₁) _ _ _]
    simp only [Category.id_comp]
    slice_rhs 5 7 => rw [whiskerLeft_eqToHom_cancel₃ (of c₂) _ _ _]
    simp only [Category.id_comp]
    -- Step 2: Move `swapMiddle` past the inner `insertIso` morphisms using naturality.
    have hnatL : (of c₁ ◁ (of a ◁ (insertIso c₂ L' j hjL).hom)) ≫
        (swapMiddle (of c₁) (of a) (ofList (insertAt c₂ j L'))).hom =
        (swapMiddle (of c₁) (of a) (of c₂ ⊗ ofList L')).hom ≫
          (of a ◁ (of c₁ ◁ (insertIso c₂ L' j hjL).hom)) :=
      swapMiddle_natural _
    slice_lhs 3 4 => rw [hnatL]
    have hnatR : (of c₂ ◁ (of a ◁ (insertIso c₁ L' i hiL).hom)) ≫
        (swapMiddle (of c₂) (of a) (ofList (insertAt c₁ i L'))).hom =
        (swapMiddle (of c₂) (of a) (of c₁ ⊗ ofList L')).hom ≫
          (of a ◁ (of c₂ ◁ (insertIso c₁ L' i hiL).hom)) :=
      swapMiddle_natural _
    slice_rhs 4 5 => rw [hnatR]
    have hnatR0 : (swapMiddle (of c₁) (of c₂) (ofList (a :: L'))).hom ≫
        (of c₂ ◁ (of c₁ ◁ eqToHom (ofList_cons a L'))) =
        (of c₁ ◁ (of c₂ ◁ eqToHom (ofList_cons a L'))) ≫
          (swapMiddle (of c₁) (of c₂) (of a ⊗ ofList L')).hom :=
      (swapMiddle_natural _).symm
    slice_rhs 1 2 => rw [hnatR0]
    -- Step 3: Apply the induction hypothesis on `L'`, `swapMiddle_yang_baxter`, and close tail.
    simp only [Category.assoc]
    slice_lhs 4 5 => rw [← whiskerLeft_comp, ih]
    simp only [whiskerLeft_comp, Category.assoc]
    slice_lhs 2 4 => rw [swapMiddle_yang_baxter (of c₁) (of c₂) (of a) (ofList L')]
    simp only [Category.assoc]
    congr 6
    have htail := insertIso_comm_tail a
      (insertAt_comm_le c₁ c₂ (Nat.le_of_succ_le_succ hij) hjL).symm
      (insertAt_succ_cons c₁ a i (insertAt c₂ j L')).symm
      (congrArg (insertAt c₁ (i + 1)) heq2)
      (insertAt_succ_cons c₂ a (j + 1) (insertAt c₁ i L')).symm
      ((congrArg (insertAt c₂ (j + 2)) heq1).trans (insertAt_comm_le c₁ c₂ hij hj).symm)
    simpa only [eqToHom_trans, Category.assoc] using htail

end FreeSymmetricMonoidalCategory

end CategoryTheory
