module

public import PaperLib.CategoryTheory.Operad.MonoidalMulticategory

import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Underlying Planar Multicategories of Monoidal Categories

This module constructs `CategoryTheory.OfMonoidal`, the underlying planar multicategory of a
monoidal category `C`, whose multimorphisms `Hom xs Y` are morphisms
`tensorList (toList xs) ⟶ Y.as`, together with the induced planar multifunctor
`OfMonoidal.mapFunctor` of a lax monoidal functor `F : C ⥤ D` and preservation of identities
(`OfMonoidal.mapFunctor_id`) and composition (`OfMonoidal.mapFunctor_comp`).

## Main declarations

- `CategoryTheory.OfMonoidal`: wrapper equipping a monoidal category `C` with its underlying
  planar multicategory structure `OfMonoidal.instPlanarMulticategory`.
- `CategoryTheory.OfMonoidal.toList`, `CategoryTheory.OfMonoidal.MonoidalHom`: underlying object
  lists and multimorphism types `tensorList (toList xs) ⟶ Y.as`.
- `CategoryTheory.OfMonoidal.familyTensorHom`: iterated tensor product of a `PlanarMorFamily` of
  multimorphisms in `OfMonoidal C`.
- `CategoryTheory.OfMonoidal.laxMonoidalTensorList`: iterated lax monoidal comparison morphism
  `tensorList (xs.map F.obj) ⟶ F.obj (tensorList xs)`.
- `CategoryTheory.OfMonoidal.mapFunctor`, `CategoryTheory.OfMonoidal.mapFunctor_id`,
  `CategoryTheory.OfMonoidal.mapFunctor_comp`: functoriality of `OfMonoidal` on lax monoidal
  functors.

## Axioms

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero new axioms.
-/

@[expose] public section

namespace CategoryTheory

universe u u₁ u₂ u₃ v v₁ v₂ v₃

/-! ### Underlying planar multicategory of a monoidal category -/

/-- Wrapper around the objects of a monoidal category `C : Type u` equipping `C` with its
underlying planar multicategory structure. -/
@[ext] structure OfMonoidal (C : Type u) : Type u where
  /-- Construct an object of `OfMonoidal C` from an object of `C`. -/
  of ::
  /-- Underlying object in `C`. -/
  as : C

namespace OfMonoidal

open MonoidalCategory PlanarMulticategory

@[simp] lemma as_of {C : Type u} (X : C) : (of X).as = X := rfl

@[simp] lemma of_as {C : Type u} (X : OfMonoidal C) : of X.as = X := rfl

/-- Underlying list of objects in `C` associated to a list of objects in `OfMonoidal C`. -/
def toList {C : Type u} (xs : List (OfMonoidal C)) : List C :=
  xs.map OfMonoidal.as

lemma toList_def {C : Type u} (xs : List (OfMonoidal C)) :
    toList xs = xs.map OfMonoidal.as := rfl

@[simp] lemma toList_nil {C : Type u} :
    toList ([] : List (OfMonoidal C)) = [] := rfl

@[simp] lemma toList_singleton {C : Type u} (X : OfMonoidal C) :
    toList [X] = [X.as] := rfl

@[simp] lemma toList_cons {C : Type u} (X : OfMonoidal C) (xs : List (OfMonoidal C)) :
    toList (X :: xs) = X.as :: toList xs := rfl

@[simp] lemma toList_append {C : Type u} (xs ys : List (OfMonoidal C)) :
    toList (xs ++ ys) = toList xs ++ toList ys := List.map_append

@[simp] lemma toList_map_of {C : Type u₁} {D : Type u₂} (f : C → D)
    (xs : List (OfMonoidal C)) :
    toList (xs.map fun X ↦ (⟨f X.as⟩ : OfMonoidal D)) = (toList xs).map f := by
  induction xs with
  | nil => rfl
  | cons X xs ih => simp [ih]

section Helpers

variable {C : Type u} [Category.{v} C]

private lemma eqToHom_comp_heq {X Y Z : C} (h : X = Y) (f : Y ⟶ Z) :
    eqToHom h ≫ f ≍ f := by subst h; simp

private lemma comp_heq_of_heq {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (hf : f₁ ≍ f₂)
    (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) (hg : g₁ ≍ g₂) :
    (f₁ ≫ g₁) ≍ (f₂ ≫ g₂) := by
  subst hX hY hZ; obtain rfl := eq_of_heq hf; obtain rfl := eq_of_heq hg; rfl

private lemma map_heq_of_heq {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D)
    {X₁ X₂ Y₁ Y₂ : C} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (hf : f₁ ≍ f₂) :
    F.map f₁ ≍ F.map f₂ := by
  subst hX hY; obtain rfl := eq_of_heq hf; rfl

variable [MonoidalCategory.{v} C]

private lemma tensorHom_heq {X₁ X₂ Y₁ Y₂ Z₁ Z₂ W₁ W₂ : C}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂) (hW : W₁ = W₂)
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (hf : f₁ ≍ f₂)
    (g₁ : Z₁ ⟶ W₁) (g₂ : Z₂ ⟶ W₂) (hg : g₁ ≍ g₂) :
    (f₁ ⊗ₘ g₁) ≍ (f₂ ⊗ₘ g₂) := by
  subst hX hY hZ hW; obtain rfl := eq_of_heq hf; obtain rfl := eq_of_heq hg; rfl

private lemma whiskerLeft_heq (X : C) {Y₁ Y₂ Z₁ Z₂ : C}
    (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
    (f₁ : Y₁ ⟶ Z₁) (f₂ : Y₂ ⟶ Z₂) (hf : f₁ ≍ f₂) :
    (X ◁ f₁) ≍ (X ◁ f₂) := by
  subst hY hZ; obtain rfl := eq_of_heq hf; rfl

private lemma tensorListAppendIso_hom_heq {xs₁ xs₂ ys₁ ys₂ : List C}
    (hx : xs₁ = xs₂) (hy : ys₁ = ys₂) :
    (tensorListAppendIso xs₁ ys₁).hom ≍ (tensorListAppendIso xs₂ ys₂).hom := by subst hx hy; rfl

private lemma tensorListAppendIso_inv_heq {xs₁ xs₂ ys₁ ys₂ : List C}
    (hx : xs₁ = xs₂) (hy : ys₁ = ys₂) :
    (tensorListAppendIso xs₁ ys₁).inv ≍ (tensorListAppendIso xs₂ ys₂).inv := by subst hx hy; rfl

private lemma tensorListConsIso_hom_heq (X : C) {xs₁ xs₂ : List C} (hx : xs₁ = xs₂) :
    (tensorListConsIso X xs₁).hom ≍ (tensorListConsIso X xs₂).hom := by subst hx; rfl

private lemma tensorListConsIso_inv_heq (X : C) {xs₁ xs₂ : List C} (hx : xs₁ = xs₂) :
    (tensorListConsIso X xs₁).inv ≍ (tensorListConsIso X xs₂).inv := by subst hx; rfl

end Helpers

section Multicategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

private lemma tensorListAppendIso_cons_cons_eq (x x₂ : C) (rest ys : List C) :
    (tensorListAppendIso (x :: x₂ :: rest) ys).hom =
      (α_ x (tensorList (x₂ :: rest)) (tensorList ys)).hom ≫
        (x ◁ (tensorListAppendIso (x₂ :: rest) ys).hom) := by
  simp [tensorListAppendIso_cons_cons]

private lemma tensorListAppendIso_assoc (xs ys zs : List C) :
    ((tensorListAppendIso xs ys).hom ▷ tensorList zs) ≫
      (tensorListAppendIso (xs ++ ys) zs).hom =
    (α_ (tensorList xs) (tensorList ys) (tensorList zs)).hom ≫
      (tensorList xs ◁ (tensorListAppendIso ys zs).hom) ≫
        (tensorListAppendIso xs (ys ++ zs)).hom ≫
          eqToHom (congrArg tensorList (List.append_assoc xs ys zs).symm) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, tensorList_nil, tensorListAppendIso_nil, eqToHom_refl,
      Category.comp_id]
    have hco : (λ_ (tensorList ys)).hom ▷ tensorList zs =
        (α_ (𝟙_ C) (tensorList ys)
          (tensorList zs)).hom ≫ (λ_ (tensorList ys ⊗ tensorList zs)).hom :=
      by monoidal_coherence
    rw [hco, Category.assoc, leftUnitor_naturality]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.singleton_append, tensorList_singleton, tensorListAppendIso_singleton,
        eqToHom_refl, Category.comp_id]
      cases ys with
      | nil =>
        simp only [List.nil_append, tensorList_nil, tensorListAppendIso_nil, tensorListConsIso_nil]
        cases zs with
        | nil =>
          simp only [tensorList_nil, tensorListAppendIso_singleton, tensorListConsIso_nil]
          monoidal_coherence
        | cons z zs' =>
          simp only [tensorList_cons_cons, tensorListAppendIso_singleton,
            tensorListConsIso_cons, Iso.refl_hom]; monoidal_coherence
      | cons y ys' => simp [List.cons_append, tensorList_cons_cons, tensorListAppendIso_cons_cons]
    | cons x₂ rest =>
      have ih' :
          ((tensorListAppendIso (x₂ :: rest) ys).hom ▷ tensorList zs) ≫
            (tensorListAppendIso (x₂ :: (rest ++ ys)) zs).hom =
          (α_ (tensorList (x₂ :: rest)) (tensorList ys) (tensorList zs)).hom ≫
            (tensorList (x₂ :: rest) ◁ (tensorListAppendIso ys zs).hom) ≫
              (tensorListAppendIso (x₂ :: rest) (ys ++ zs)).hom ≫
                eqToHom (congrArg tensorList
                  (congrArg (x₂ :: ·) (List.append_assoc rest ys zs).symm)) := ih
      have hcons_aux : ∀ {l₁ l₂ : List C} (hl : l₁ = l₂),
          (x ◁ eqToHom (congrArg tensorList (congrArg (x₂ :: ·) hl))) =
            eqToHom (congrArg (x ⊗ ·) (congrArg tensorList (congrArg (x₂ :: ·) hl))) := by
        rintro l₁ _ rfl; simp only [eqToHom_refl, whiskerLeft_id]
      have hcons := hcons_aux (List.append_assoc rest ys zs).symm
      have hmid : ((x ◁ (tensorListAppendIso (x₂ :: rest) ys).hom) ▷ tensorList zs) ≫
            (α_ x (tensorList (x₂ :: (rest ++ ys))) (tensorList zs)).hom =
          (α_ x (tensorList (x₂ :: rest) ⊗ tensorList ys) (tensorList zs)).hom ≫
            (x ◁ ((tensorListAppendIso (x₂ :: rest) ys).hom ▷ tensorList zs)) :=
        associator_naturality_middle x (tensorListAppendIso (x₂ :: rest) ys).hom (tensorList zs)
      have hpent := pentagon x (tensorList (x₂ :: rest)) (tensorList ys) (tensorList zs)
      have hnat := associator_naturality_right x (tensorList (x₂ :: rest))
        (tensorListAppendIso ys zs).hom
      have haux :
          ∀ (u v w z : C) (hu : u = x ⊗ tensorList (x₂ :: rest))
            (hv : v = x ⊗ tensorList (x₂ :: (rest ++ ys)))
            (hw : w = x ⊗ tensorList (x₂ :: (rest ++ ys) ++ zs))
            (hz : z = x ⊗ tensorList (x₂ :: (rest ++ (ys ++ zs))))
            (f₁ : u ⊗ tensorList ys ⟶ v)
            (hf₁ : f₁ ≍ (α_ x (tensorList (x₂ :: rest)) (tensorList ys)).hom ≫
              (x ◁ (tensorListAppendIso (x₂ :: rest) ys).hom))
            (f₂ : v ⊗ tensorList zs ⟶ w)
            (hf₂ : f₂ ≍ (α_ x (tensorList (x₂ :: (rest ++ ys))) (tensorList zs)).hom ≫
              (x ◁ (tensorListAppendIso (x₂ :: (rest ++ ys)) zs).hom))
            (f₃ : u ⊗ tensorList (ys ++ zs) ⟶ z)
            (hf₃ : f₃ ≍ (α_ x (tensorList (x₂ :: rest)) (tensorList (ys ++ zs))).hom ≫
              (x ◁ (tensorListAppendIso (x₂ :: rest) (ys ++ zs)).hom))
            (heq : z ⟶ w)
            (hheq : heq ≍ eqToHom (congrArg (x ⊗ ·) (congrArg tensorList
              (congrArg (x₂ :: ·) (List.append_assoc rest ys zs).symm)))),
            (f₁ ▷ tensorList zs) ≫ f₂ ≍ (α_ u (tensorList ys) (tensorList zs)).hom ≫
              (u ◁ (tensorListAppendIso ys zs).hom) ≫ f₃ ≫ heq := by
        rintro _ _ _ _ rfl rfl rfl rfl f₁ hf₁ f₂ hf₂ f₃ hf₃ heq hheq
        obtain rfl := eq_of_heq hf₁; obtain rfl := eq_of_heq hf₂
        obtain rfl := eq_of_heq hf₃; obtain rfl := eq_of_heq hheq
        refine Eq.heq ?_
        rw [comp_whiskerRight, Category.assoc,
          ← Category.assoc ((x ◁ (tensorListAppendIso (x₂ :: rest) ys).hom) ▷ tensorList zs),
          hmid, Category.assoc, ← whiskerLeft_comp, ih']
        simp only [whiskerLeft_comp, Category.assoc]
        rw [hcons, reassoc_of% hpent, reassoc_of% hnat]
      have heq_heq :
          eqToHom (congrArg tensorList (List.append_assoc (x :: x₂ :: rest) ys zs).symm) ≍
            eqToHom (congrArg (x ⊗ ·) (congrArg tensorList
              (congrArg (x₂ :: ·) (List.append_assoc rest ys zs).symm))) := by
        have h : ∀ {a₁ a₂ b₁ b₂ : C} (ha : a₁ = a₂) (hb : b₁ = b₂) (h₁ : a₁ = b₁) (h₂ : a₂ = b₂),
            eqToHom h₁ ≍ eqToHom h₂ := by rintro _ _ _ _ rfl rfl _ _; rfl
        exact h (tensorList_cons_cons x x₂ (rest ++ (ys ++ zs)))
          (tensorList_cons_cons x x₂ ((rest ++ ys) ++ zs)) _ _
      exact eq_of_heq (haux _ _ _ _ (tensorList_cons_cons x x₂ rest)
        (tensorList_cons_cons x x₂ (rest ++ ys)) (tensorList_cons_cons x x₂ ((rest ++ ys) ++ zs))
        (tensorList_cons_cons x x₂ (rest ++ (ys ++ zs)))
        _ (tensorListAppendIso_cons_cons_eq x x₂ rest ys).heq
        _ (tensorListAppendIso_cons_cons_eq x x₂ (rest ++ ys) zs).heq
        _ (tensorListAppendIso_cons_cons_eq x x₂ rest (ys ++ zs)).heq _ heq_heq)

private lemma tensorListAppendIso_nil_right (l : List C) :
    (tensorListAppendIso l []).inv ≍ (ρ_ (tensorList l)).inv := by
  induction l with
  | nil => simp only [tensorListAppendIso_nil, tensorList_nil, unitors_inv_equal]; rfl
  | cons a l ih =>
    cases l with
    | nil => simp only [tensorListAppendIso_singleton, tensorListConsIso_nil,
      tensorList_singleton]; rfl
    | cons b r =>
      have h1 :
          (tensorListAppendIso (a :: b :: r) []).inv =
            (a ◁ (tensorListAppendIso (b :: r) []).inv) ≫
              (α_ a (tensorList (b :: r)) (𝟙_ C)).inv := by
        simp [List.cons_append, tensorListAppendIso_cons_cons]; rfl
      have haux :
          ∀ {m : List C} (hm : m = b :: r)
            (g : tensorList m ⟶ tensorList (b :: r) ⊗ 𝟙_ C)
            (hg : g ≍ (ρ_ (tensorList (b :: r))).inv),
            (a ◁ g) ≫ (α_ a (tensorList (b :: r)) (𝟙_ C)).inv ≍
              (a ◁ (ρ_ (tensorList (b :: r))).inv) ≫
                (α_ a (tensorList (b :: r)) (𝟙_ C)).inv := by
        rintro m rfl g hg; obtain rfl := eq_of_heq hg; rfl
      have h2 := haux (List.append_nil (b :: r)) _ ih
      have h3 :
          (a ◁ (ρ_ (tensorList (b :: r))).inv) ≫
            (α_ a (tensorList (b :: r)) (𝟙_ C)).inv =
          (ρ_ (a ⊗ tensorList (b :: r))).inv := by monoidal_coherence
      exact h1.heq.trans (h2.trans h3.heq)

private lemma tensorListConsIso_append_heq (U : C) (v_list w_list : List C) :
    (U ◁ (tensorListAppendIso v_list w_list).hom) ≫
      (tensorListConsIso U (v_list ++ w_list)).hom ≍
    (α_ U (tensorList v_list) (tensorList w_list)).inv ≫
      ((tensorListConsIso U v_list).hom ▷ tensorList w_list) ≫
      (tensorListAppendIso (U :: v_list) w_list).hom := by
  cases v_list with
  | nil =>
    simp only [List.nil_append, tensorList_nil, tensorListAppendIso_nil,
      tensorListConsIso_nil, tensorList_singleton, tensorListAppendIso_singleton]
    cases w_list with
    | nil =>
      simp only [tensorList_nil, tensorListConsIso_nil]
      have hc : (U ◁ (λ_ (𝟙_ C)).hom) ≫ (ρ_ U).hom =
          (α_ U (𝟙_ C) (𝟙_ C)).inv ≫ ((ρ_ U).hom ▷ 𝟙_ C) ≫ (ρ_ U).hom := by monoidal_coherence
      exact hc.heq
    | cons w ws =>
      simp only [tensorList_cons_cons, tensorListConsIso_cons, Iso.refl_hom, Category.comp_id]
      have hc : U ◁ (λ_ (tensorList (w :: ws))).hom =
          (α_ U (𝟙_ C) (tensorList (w :: ws))).inv ≫
            ((ρ_ U).hom ▷ tensorList (w :: ws)) ≫ 𝟙 (U ⊗ tensorList (w :: ws)) := by
        monoidal_coherence
      exact hc.heq
  | cons v vs =>
    simp only [List.cons_append, tensorList_cons_cons, tensorListAppendIso_cons_cons,
      tensorListConsIso_cons, Iso.refl_hom, Category.comp_id, id_whiskerRight,
      Category.id_comp, Iso.trans_hom, whiskerLeftIso_hom]
    have hc :
        (U ◁ (tensorListAppendIso (v :: vs) w_list).hom) =
          (α_ U (tensorList (v :: vs)) (tensorList w_list)).inv ≫
            (α_ U (tensorList (v :: vs)) (tensorList w_list)).hom ≫
            (U ◁ (tensorListAppendIso (v :: vs) w_list).hom) := by simp
    exact hc.heq

/-- Morphisms from `xs` to `Y` in `OfMonoidal C`, given by morphisms
`tensorList (toList xs) ⟶ Y.as`. -/
abbrev MonoidalHom (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    (xs : List (OfMonoidal C)) (Y : OfMonoidal C) : Type v :=
  tensorList (toList xs) ⟶ Y.as

/-- Iterated tensor product of a family of multimorphisms in `OfMonoidal C`. -/
noncomputable def familyTensorHom :
    {ys : List (OfMonoidal C)} →
      (p : PlanarMorFamily (MonoidalHom C) ys) →
      tensorList (toList p.inputs) ⟶ tensorList (toList ys)
  | [], .nil => 𝟙 (𝟙_ C)
  | [_], .cons (xs := xs) f .nil =>
    eqToHom (congrArg tensorList
      (by simp only [PlanarMorFamily.inputs_cons, PlanarMorFamily.inputs_nil, List.append_nil])) ≫
      f
  | _ :: _ :: _, .cons (xs := xs) f restFam =>
    eqToHom (congrArg tensorList
      (by rw [PlanarMorFamily.inputs_cons, toList_append])) ≫
      (tensorListAppendIso (toList xs) (toList restFam.inputs)).inv ≫
      (f ⊗ₘ familyTensorHom restFam)

/-- Unfolding characterization of `familyTensorHom` by cases on the target profile. -/
lemma familyTensorHom_def {ys : List (OfMonoidal C)}
    (p : PlanarMorFamily (MonoidalHom C) ys) :
    familyTensorHom (C := C) p =
      match ys, p with
      | [], .nil => 𝟙 (𝟙_ C)
      | [_], .cons f .nil =>
        eqToHom (congrArg tensorList
          (by simp only [PlanarMorFamily.inputs_cons, PlanarMorFamily.inputs_nil,
            List.append_nil])) ≫ f
      | _ :: _ :: _, .cons (xs := xs) f restFam =>
        eqToHom (congrArg tensorList
          (by rw [PlanarMorFamily.inputs_cons, toList_append])) ≫
          (tensorListAppendIso (toList xs) (toList restFam.inputs)).inv ≫
          (f ⊗ₘ familyTensorHom restFam) := by
  cases p with
  | nil => rfl
  | cons f restFam => cases restFam <;> rfl

@[simp] lemma familyTensorHom_nil :
    familyTensorHom (C := C) .nil = 𝟙 (𝟙_ C) := rfl

@[simp] lemma familyTensorHom_singleton {xs : List (OfMonoidal C)} {Y : OfMonoidal C}
    (f : MonoidalHom C xs Y) :
    familyTensorHom (C := C) (.singleton f) =
      eqToHom (congrArg tensorList
        (by simp only [PlanarMorFamily.inputs_singleton])) ≫ f := rfl

lemma familyTensorHom_cons_cons {xs : List (OfMonoidal C)} {Y₁ Y₂ : OfMonoidal C}
    {rest : List (OfMonoidal C)}
    (f : MonoidalHom C xs Y₁)
    (restFam : PlanarMorFamily (MonoidalHom C) (Y₂ :: rest)) :
    familyTensorHom (C := C) (.cons f restFam) =
      eqToHom (congrArg tensorList
        (by rw [PlanarMorFamily.inputs_cons, toList_append])) ≫
        (tensorListAppendIso (toList xs) (toList restFam.inputs)).inv ≫
        (f ⊗ₘ familyTensorHom restFam) := rfl

lemma familyTensorHom_cons_eq :
    {ys : List (OfMonoidal C)} → {xs : List (OfMonoidal C)} → {Y : OfMonoidal C} →
      (f : MonoidalHom C xs Y) →
      (restFam : PlanarMorFamily (MonoidalHom C) ys) →
      familyTensorHom (C := C) (.cons f restFam) ≍
        (tensorListAppendIso (toList xs) (toList restFam.inputs)).inv ≫
          (f ⊗ₘ familyTensorHom restFam) ≫
          (tensorListConsIso Y.as (toList ys)).hom
  | [], xs, Y, f, .nil => by
    change familyTensorHom (C := C) (.singleton f) ≍ _
    rw [familyTensorHom_singleton]
    have h1 := eqToHom_comp_heq
      (congrArg tensorList (congrArg toList (PlanarMorFamily.inputs_singleton f))) f
    have hρ := tensorListAppendIso_nil_right (toList xs)
    have haux :
        ∀ {m : List C} (hm : m = toList xs) (g : tensorList m ⟶ tensorList (toList xs) ⊗ 𝟙_ C)
          (hg : g ≍ (ρ_ (tensorList (toList xs))).inv),
          g ≫ (f ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ Y.as).hom ≍
            (ρ_ (tensorList (toList xs))).inv ≫ (f ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ Y.as).hom := by
      rintro m rfl g hg
      obtain rfl := eq_of_heq hg
      rfl
    have h2 := haux (List.append_nil (toList xs)) _ hρ
    have h3 : (ρ_ (tensorList (toList xs))).inv ≫ (f ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ Y.as).hom = f := by
      simp only [tensorHom_def, whiskerLeft_id, Category.comp_id]
      rw [← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
    exact h1.trans (h3.symm.heq.trans h2.symm)
  | Y₂ :: rest, xs, Y, f, restFam => by
    rw [familyTensorHom_cons_cons]
    have h1 := eqToHom_comp_heq
      (congrArg tensorList
        ((congrArg toList (PlanarMorFamily.inputs_cons f restFam)).trans
          (toList_append xs restFam.inputs)))
      ((tensorListAppendIso (toList xs) (toList restFam.inputs)).inv ≫
        (f ⊗ₘ familyTensorHom restFam))
    have h2 :
        (tensorListAppendIso (toList xs) (toList restFam.inputs)).inv ≫
          (f ⊗ₘ familyTensorHom restFam) =
        (tensorListAppendIso (toList xs) (toList restFam.inputs)).inv ≫
          (f ⊗ₘ familyTensorHom restFam) ≫
          (tensorListConsIso Y.as (toList (Y₂ :: rest))).hom := by
      rw [← Category.assoc]
      exact (Category.comp_id _).symm
    exact h1.trans h2.heq

private lemma familyTensorHom_ofId :
    (xs : List (OfMonoidal C)) →
      familyTensorHom (C := C)
        (PlanarMorFamily.ofId (Hom := MonoidalHom C) (fun X ↦ 𝟙 X.as) xs) ≍
        𝟙 (tensorList (toList xs))
  | [] => HEq.rfl
  | [X] => by
    let idFn : (X : OfMonoidal C) → MonoidalHom C [X] X := fun X ↦ 𝟙 X.as
    change familyTensorHom (C := C) (.singleton (idFn X)) ≍ _
    rw [familyTensorHom_singleton]
    exact eqToHom_comp_heq _ (idFn X)
  | X₁ :: X₂ :: rest => by
    have ih := familyTensorHom_ofId (X₂ :: rest)
    set idFn : (X : OfMonoidal C) → MonoidalHom C [X] X := fun X ↦ 𝟙 X.as
    change familyTensorHom (C := C)
      (.cons (idFn X₁) (PlanarMorFamily.ofId idFn (X₂ :: rest))) ≍ _
    rw [familyTensorHom_cons_cons]
    have hin := congrArg toList (PlanarMorFamily.inputs_ofId idFn (X₂ :: rest))
    have h1 := eqToHom_comp_heq
      (congrArg tensorList
        ((congrArg toList (PlanarMorFamily.inputs_cons (idFn X₁)
          (PlanarMorFamily.ofId idFn (X₂ :: rest)))).trans
          (toList_append [X₁] _)))
      ((tensorListAppendIso (toList [X₁]) _).inv ≫
        (idFn X₁ ⊗ₘ familyTensorHom (PlanarMorFamily.ofId idFn (X₂ :: rest))))
    have haux :
        ∀ {m : List C} (hm : m = toList (X₂ :: rest))
          (g : tensorList m ⟶ tensorList (toList (X₂ :: rest)))
          (hg : g ≍ 𝟙 (tensorList (toList (X₂ :: rest)))),
          (tensorListAppendIso [X₁.as] m).inv ≫ (idFn X₁ ⊗ₘ g) ≍
            (tensorListAppendIso [X₁.as] (toList (X₂ :: rest))).inv ≫
              (idFn X₁ ⊗ₘ 𝟙 (tensorList (toList (X₂ :: rest)))) := by
      rintro m rfl g hg
      obtain rfl := eq_of_heq hg
      rfl
    have h2 := haux hin _ ih
    have h3 :
        (tensorListAppendIso [X₁.as] (toList (X₂ :: rest))).inv ≫
          (idFn X₁ ⊗ₘ 𝟙 (tensorList (toList (X₂ :: rest)))) =
        𝟙 (tensorList (toList (X₁ :: X₂ :: rest))) := by
      dsimp only [idFn]
      simp
    exact h1.trans (h2.trans h3.heq)

private lemma familyTensorHom_append :
    {ys₁ ys₂ : List (OfMonoidal C)} →
      (p : PlanarMorFamily (MonoidalHom C) ys₁) →
      (q : PlanarMorFamily (MonoidalHom C) ys₂) →
      familyTensorHom (C := C) (p.append q) ≍
        (tensorListAppendIso (toList p.inputs) (toList q.inputs)).inv ≫
          (familyTensorHom p ⊗ₘ familyTensorHom q) ≫
          (tensorListAppendIso (toList ys₁) (toList ys₂)).hom
  | [], ys₂, .nil, q => by
    change familyTensorHom (C := C) q ≍ _
    have h1 : (λ_ (tensorList (toList q.inputs))).inv ≫
        (𝟙 (𝟙_ C) ⊗ₘ familyTensorHom q) ≫ (λ_ (tensorList (toList ys₂))).hom =
        familyTensorHom q := by
      simp only [tensorHom_def, id_whiskerRight, Category.id_comp]
      rw [← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
    exact h1.symm.heq
  | Y₁ :: ys₁', ys₂, .cons (xs := xs) f p', q => by
    have ih := familyTensorHom_append p' q
    have hL := familyTensorHom_cons_eq f (p'.append q)
    have hR := familyTensorHom_cons_eq f p'
    have hpin : toList (p'.append q).inputs = toList p'.inputs ++ toList q.inputs :=
      (congrArg toList (PlanarMorFamily.inputs_append p' q)).trans
        (toList_append p'.inputs q.inputs)
    have hyin : toList (ys₁' ++ ys₂) = toList ys₁' ++ toList ys₂ := toList_append ys₁' ys₂
    have hconin : toList (PlanarMorFamily.cons f p').inputs = toList xs ++ toList p'.inputs :=
      (congrArg toList (PlanarMorFamily.inputs_cons f p')).trans (toList_append xs p'.inputs)
    set A := tensorList (toList xs)
    set B := tensorList (toList p'.inputs)
    set D := tensorList (toList q.inputs)
    set U := Y₁.as
    set V := tensorList (toList ys₁')
    have haux1 :
        ∀ {l₁ : List C} (hl₁ : l₁ = toList p'.inputs ++ toList q.inputs)
          {l₂ : List C} (hl₂ : l₂ = toList ys₁' ++ toList ys₂)
          (g : tensorList l₁ ⟶ tensorList l₂)
          (hg : g ≍ (tensorListAppendIso (toList p'.inputs) (toList q.inputs)).inv ≫
            (familyTensorHom p' ⊗ₘ familyTensorHom q) ≫
            (tensorListAppendIso (toList ys₁') (toList ys₂)).hom),
          (tensorListAppendIso (toList xs) l₁).inv ≫
            (f ⊗ₘ g) ≫ (tensorListConsIso U l₂).hom ≍
          (tensorListAppendIso (toList xs) (toList p'.inputs ++ toList q.inputs)).inv ≫
            (f ⊗ₘ
              ((tensorListAppendIso (toList p'.inputs) (toList q.inputs)).inv ≫
                (familyTensorHom p' ⊗ₘ familyTensorHom q) ≫
                (tensorListAppendIso (toList ys₁') (toList ys₂)).hom)) ≫
            (tensorListConsIso U (toList ys₁' ++ toList ys₂)).hom := by
      rintro l₁ rfl l₂ rfl g hg
      obtain rfl := eq_of_heq hg
      rfl
    have hstep1 := hL.trans (haux1 hpin hyin _ ih)
    have haux2 :
        ∀ {l₀ : List C} (hl₀ : l₀ = toList xs ++ toList p'.inputs)
          (g : tensorList l₀ ⟶ tensorList (toList (Y₁ :: ys₁')))
          (hg : g ≍ (tensorListAppendIso (toList xs) (toList p'.inputs)).inv ≫
            (f ⊗ₘ familyTensorHom p') ≫ (tensorListConsIso U (toList ys₁')).hom),
          (tensorListAppendIso l₀ (toList q.inputs)).inv ≫
            (g ⊗ₘ familyTensorHom q) ≫
            (tensorListAppendIso (toList (Y₁ :: ys₁')) (toList ys₂)).hom ≍
          (tensorListAppendIso (toList xs ++ toList p'.inputs) (toList q.inputs)).inv ≫
            ((((tensorListAppendIso (toList xs) (toList p'.inputs)).inv ≫
              (f ⊗ₘ familyTensorHom p') ≫
              (tensorListConsIso U (toList ys₁')).hom) ⊗ₘ familyTensorHom q)) ≫
            (tensorListAppendIso (U :: toList ys₁') (toList ys₂)).hom := by
      rintro l₀ rfl g hg
      obtain rfl := eq_of_heq hg
      rfl
    have hstep2 := haux2 hconin _ hR
    have hmid :
        (tensorListAppendIso (toList xs) (toList p'.inputs ++ toList q.inputs)).inv ≫
          (f ⊗ₘ
            ((tensorListAppendIso (toList p'.inputs) (toList q.inputs)).inv ≫
              (familyTensorHom p' ⊗ₘ familyTensorHom q) ≫
              (tensorListAppendIso (toList ys₁') (toList ys₂)).hom)) ≫
          (tensorListConsIso U (toList ys₁' ++ toList ys₂)).hom =
        ((tensorListAppendIso (toList xs) (toList p'.inputs ++ toList q.inputs)).inv ≫
          (A ◁ (tensorListAppendIso (toList p'.inputs) (toList q.inputs)).inv) ≫
          (α_ A B D).inv) ≫
          ((((f ▷ B) ≫ (U ◁ familyTensorHom p')) ▷ D) ≫
            ((U ⊗ V) ◁ familyTensorHom q)) ≫
          (α_ U V (tensorList (toList ys₂))).hom ≫
          ((U ◁ (tensorListAppendIso (toList ys₁') (toList ys₂)).hom) ≫
            (tensorListConsIso U (toList ys₁' ++ toList ys₂)).hom) := by
      simp only [tensorHom_def, comp_whiskerRight, Category.assoc]
      simp only [whiskerLeft_comp, Category.assoc]
      congr 1
      have hex :
          (f ▷ tensorList (toList p'.inputs ++ toList q.inputs)) ≫
            (Y₁.as ◁ (tensorListAppendIso (toList p'.inputs) (toList q.inputs)).inv) =
          (A ◁ (tensorListAppendIso (toList p'.inputs) (toList q.inputs)).inv) ≫
            (f ▷ (B ⊗ D)) :=
        (whisker_exchange (f : A ⟶ U)
          (tensorListAppendIso (toList p'.inputs) (toList q.inputs)).inv).symm
      rw [reassoc_of% hex]
      congr 1
      rw [← Category.assoc (α_ A B D).inv,
        (associator_inv_naturality_left (f : A ⟶ U) B D).symm, Category.assoc]
      congr 1
      rw [← Category.assoc (α_ U B D).inv,
        (associator_inv_naturality_middle U (familyTensorHom p') D).symm, Category.assoc]
      congr 1
      have h4 := (associator_inv_naturality_right U V (familyTensorHom q)).symm
      have h4' :
          (α_ U V D).inv ≫ ((U ⊗ V) ◁ familyTensorHom q) ≫
            (α_ U V (tensorList (toList ys₂))).hom =
          (U ◁ (V ◁ familyTensorHom q)) := by
        rw [← Category.assoc, h4, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [← Category.assoc (α_ U V D).inv, ← Category.assoc, ← h4']
      simp only [Category.assoc]
      rfl
    have hmid2 :
        (tensorListAppendIso (toList xs ++ toList p'.inputs) (toList q.inputs)).inv ≫
          ((((tensorListAppendIso (toList xs) (toList p'.inputs)).inv ≫
            (f ⊗ₘ familyTensorHom p') ≫
            (tensorListConsIso U (toList ys₁')).hom) ⊗ₘ familyTensorHom q)) ≫
          (tensorListAppendIso (U :: toList ys₁') (toList ys₂)).hom =
        ((tensorListAppendIso (toList xs ++ toList p'.inputs) (toList q.inputs)).inv ≫
          ((tensorListAppendIso (toList xs) (toList p'.inputs)).inv ▷ D)) ≫
          ((((f ▷ B) ≫ (U ◁ familyTensorHom p')) ▷ D) ≫
            ((U ⊗ V) ◁ familyTensorHom q)) ≫
          (α_ U V (tensorList (toList ys₂))).hom ≫
          ((α_ U V (tensorList (toList ys₂))).inv ≫
            ((tensorListConsIso U (toList ys₁')).hom ▷ tensorList (toList ys₂)) ≫
            (tensorListAppendIso (U :: toList ys₁') (toList ys₂)).hom) := by
      simp only [tensorHom_def, comp_whiskerRight, Category.assoc]
      congr 2
      rw [← Category.assoc ((tensorListConsIso U (toList ys₁')).hom ▷ D),
        (whisker_exchange (tensorListConsIso U (toList ys₁')).hom (familyTensorHom q)).symm,
        Category.assoc]
      simp only [Iso.hom_inv_id_assoc]
      rfl
    have hL_assoc :
        ((tensorListAppendIso (toList xs) (toList p'.inputs ++ toList q.inputs)).inv ≫
          (A ◁ (tensorListAppendIso (toList p'.inputs) (toList q.inputs)).inv) ≫
          (α_ A B D).inv) ≍
        ((tensorListAppendIso (toList xs ++ toList p'.inputs) (toList q.inputs)).inv ≫
          ((tensorListAppendIso (toList xs) (toList p'.inputs)).inv ▷ D)) := by
      have ha := tensorListAppendIso_assoc (toList xs) (toList p'.inputs) (toList q.inputs)
      have haux :
          ∀ {m₁ m₂ : List C} (hm : m₁ = m₂)
            (i₁ : (A ⊗ B) ⊗ D ≅ tensorList m₁) (i₂ : A ⊗ (B ⊗ D) ≅ tensorList m₂),
            i₁.hom = (α_ A B D).hom ≫ i₂.hom ≫ eqToHom (congrArg tensorList hm.symm) →
            i₁.inv ≍ i₂.inv ≫ (α_ A B D).inv := by
        rintro m₁ _ rfl i₁ i₂ hi
        simp only [eqToHom_refl, Category.comp_id] at hi
        obtain rfl : i₁ = (α_ A B D) ≪≫ i₂ := Iso.ext hi
        rfl
      have hres := (haux (List.append_assoc (toList xs) (toList p'.inputs) (toList q.inputs))
        ((tensorListAppendIso (toList xs) (toList p'.inputs) ▷ᵢ D) ≪≫
          tensorListAppendIso (toList xs ++ toList p'.inputs) (toList q.inputs))
        ((A ◁ᵢ tensorListAppendIso (toList p'.inputs) (toList q.inputs)) ≪≫
          tensorListAppendIso (toList xs) (toList p'.inputs ++ toList q.inputs))
        (by simpa [Iso.trans_hom, whiskerLeftIso_hom] using ha)).symm
      simpa only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc] using hres
    have hR_iso := tensorListConsIso_append_heq U (toList ys₁') (toList ys₂)
    have hassoc := comp_heq_of_heq (congrArg tensorList (List.append_assoc _ _ _).symm) rfl rfl
      _ _ hL_assoc _ _ (comp_heq_of_heq rfl rfl rfl
        _ _ (HEq.refl ((((f ▷ B) ≫ (U ◁ familyTensorHom p')) ▷ D) ≫
          ((U ⊗ V) ◁ familyTensorHom q)))
        _ _ (comp_heq_of_heq rfl rfl rfl
          _ _ (HEq.refl (α_ U V (tensorList (toList ys₂))).hom)
          _ _ hR_iso))
    rw [hmid] at hstep1
    rw [hmid2] at hstep2
    exact hstep1.trans (hassoc.trans hstep2.symm)

private lemma familyTensorHom_compose :
    {zs : List (OfMonoidal C)} →
      (φ : PlanarMorFamily (MonoidalHom C) zs) →
      (ψ : PlanarMorFamily (MonoidalHom C) φ.inputs) →
      familyTensorHom (C := C)
        (φ.compose (fun θ p ↦ familyTensorHom p ≫ θ) ψ) ≍
        familyTensorHom (C := C) ψ ≫ familyTensorHom (C := C) φ
  | [], .nil, .nil => by
    have hnil : familyTensorHom (C := C)
        (PlanarMorFamily.nil : PlanarMorFamily (MonoidalHom C) []) ≍ 𝟙 (𝟙_ C) := by
      rw [familyTensorHom_nil]; rfl
    have hc := comp_heq_of_heq
      (by simp : tensorList (toList
        (PlanarMorFamily.nil : PlanarMorFamily (MonoidalHom C) []).inputs) = 𝟙_ C)
      (by simp : tensorList (toList ([] : List (OfMonoidal C))) = 𝟙_ C)
      (by simp : tensorList (toList ([] : List (OfMonoidal C))) = 𝟙_ C)
      _ _ hnil _ _ hnil
    exact hnil.trans (hc.trans (Category.comp_id (𝟙 (𝟙_ C))).heq).symm
  | z :: zs', .cons (xs := xs) f rest, ψ => by
    set compFn : {ys : List (OfMonoidal C)} → {Z : OfMonoidal C} →
        MonoidalHom C ys Z → (p : PlanarMorFamily (MonoidalHom C) ys) →
        MonoidalHom C p.inputs Z :=
      fun {ys Z} θ p ↦ familyTensorHom p ≫ θ
    set ψ₁ := (PlanarMorFamily.split ψ).1
    set ψ₂ := (PlanarMorFamily.split ψ).2
    have ih := familyTensorHom_compose rest ψ₂
    have hcons := familyTensorHom_cons_eq (compFn f ψ₁) (rest.compose compFn ψ₂)
    have hsplit : ψ = ψ₁.append ψ₂ := (PlanarMorFamily.append_split ψ).symm
    have happ := familyTensorHom_append ψ₁ ψ₂
    have hφ := familyTensorHom_cons_eq f rest
    have hcomp_in : toList (rest.compose compFn ψ₂).inputs = toList ψ₂.inputs :=
      congrArg toList (PlanarMorFamily.inputs_compose compFn rest ψ₂)
    have hψ_in : toList ψ.inputs = toList ψ₁.inputs ++ toList ψ₂.inputs := by
      have h1 : ψ.inputs = ψ₁.inputs ++ ψ₂.inputs := (PlanarMorFamily.inputs_split ψ).symm
      exact (congrArg toList h1).trans (toList_append ψ₁.inputs ψ₂.inputs)
    have hauxL :
        ∀ {l₁ : List C} (hl₁ : l₁ = toList ψ₂.inputs)
          (g : tensorList l₁ ⟶ tensorList (toList zs'))
          (hg : g ≍ familyTensorHom ψ₂ ≫ familyTensorHom rest),
          (tensorListAppendIso (toList ψ₁.inputs) l₁).inv ≫
            (compFn f ψ₁ ⊗ₘ g) ≫ (tensorListConsIso z.as (toList zs')).hom ≍
          (tensorListAppendIso (toList ψ₁.inputs) (toList ψ₂.inputs)).inv ≫
            ((familyTensorHom ψ₁ ≫ f) ⊗ₘ (familyTensorHom ψ₂ ≫ familyTensorHom rest)) ≫
            (tensorListConsIso z.as (toList zs')).hom := by
      rintro l₁ rfl g hg; obtain rfl := eq_of_heq hg; rfl
    have hstepL := hcons.trans (hauxL hcomp_in _ ih)
    have hφ_in : toList (PlanarMorFamily.cons f rest).inputs = toList xs ++ toList rest.inputs :=
      (congrArg toList (PlanarMorFamily.inputs_cons f rest)).trans (toList_append xs rest.inputs)
    have hψ_heq : familyTensorHom (C := C) ψ ≍ familyTensorHom (C := C) (ψ₁.append ψ₂) := by
      have haux : ∀ (q : PlanarMorFamily (MonoidalHom C) (PlanarMorFamily.cons f rest).inputs),
          ψ = q → familyTensorHom (C := C) ψ ≍ familyTensorHom (C := C) q := by rintro q rfl; rfl
      exact haux _ hsplit
    have hψ' := hψ_heq.trans happ
    have hauxR :
        ∀ {l₀ l₁ l₂ : List C} (hl₀ : l₀ = toList ψ₁.inputs ++ toList ψ₂.inputs)
          (hl₁ : l₁ = toList xs ++ toList rest.inputs) (hl₂ : l₂ = z.as :: toList zs')
          (a : tensorList l₀ ⟶ tensorList l₁) (b : tensorList l₁ ⟶ tensorList l₂)
          (ha : a ≍ (tensorListAppendIso (toList ψ₁.inputs) (toList ψ₂.inputs)).inv ≫
            (familyTensorHom ψ₁ ⊗ₘ familyTensorHom ψ₂) ≫
            (tensorListAppendIso (toList xs) (toList rest.inputs)).hom)
          (hb : b ≍ (tensorListAppendIso (toList xs) (toList rest.inputs)).inv ≫
            (f ⊗ₘ familyTensorHom rest) ≫ (tensorListConsIso z.as (toList zs')).hom),
          a ≫ b ≍
            (tensorListAppendIso (toList ψ₁.inputs) (toList ψ₂.inputs)).inv ≫
              ((familyTensorHom ψ₁ ≫ f) ⊗ₘ (familyTensorHom ψ₂ ≫ familyTensorHom rest)) ≫
              (tensorListConsIso z.as (toList zs')).hom := by
      rintro l₀ l₁ l₂ rfl rfl rfl a b ha hb; obtain rfl := eq_of_heq ha; obtain rfl := eq_of_heq hb
      simp only [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom_assoc]; rfl
    have hstepR := hauxR hψ_in hφ_in (toList_cons z zs') (familyTensorHom ψ)
      (familyTensorHom (.cons f rest)) hψ' hφ
    exact hstepL.trans hstepR.symm

end Multicategory

section Instance

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

open MonoidalCategory

/-- Underlying planar multicategory of a monoidal category `C`, with multimorphisms
`Hom xs Y := tensorList (toList xs) ⟶ Y.as`. -/
noncomputable instance instPlanarMulticategory : PlanarMulticategory.{v, u} (OfMonoidal C) where
  Hom := MonoidalHom C
  id X := 𝟙 X.as
  comp θ p := familyTensorHom p ≫ θ
  id_comp {xs Y} φ := by
    have hsing := familyTensorHom_singleton (C := C) φ
    have haux :
        ∀ (inp : List (OfMonoidal C)) (hin : inp = xs)
          (g : tensorList (toList inp) ⟶ tensorList (toList [Y]))
          (hg : g = eqToHom (congrArg tensorList (congrArg toList hin)) ≫ φ),
          g ≫ 𝟙 Y.as ≍ φ := by rintro inp rfl g rfl; simp
    exact haux _ (PlanarMorFamily.inputs_singleton φ)
      (familyTensorHom (C := C) (.singleton φ)) hsing
  comp_id {xs Y} θ := by
    have hid := familyTensorHom_ofId (C := C) xs
    have haux :
        ∀ (inp : List (OfMonoidal C)) (hin : inp = xs)
          (g : tensorList (toList inp) ⟶ tensorList (toList xs))
          (hg : g ≍ 𝟙 (tensorList (toList xs))), g ≫ θ ≍ θ := by
      rintro inp rfl g hg
      obtain rfl : g = 𝟙 (tensorList (toList inp)) := eq_of_heq hg
      exact (Category.id_comp θ).heq
    exact haux _ (PlanarMorFamily.inputs_ofId (Hom := MonoidalHom C) (fun X ↦ 𝟙 X.as) xs) _ hid
  comp_assoc {zs W} θ φ ψ := by
    have hcomp := familyTensorHom_compose (C := C) φ ψ
    set compFn : {ys : List (OfMonoidal C)} → {Z : OfMonoidal C} →
        MonoidalHom C ys Z → (p : PlanarMorFamily (MonoidalHom C) ys) →
        MonoidalHom C p.inputs Z := fun {ys Z} θ p ↦ familyTensorHom p ≫ θ
    have haux :
        ∀ (inp : List (OfMonoidal C)) (hin : inp = ψ.inputs)
          (g : tensorList (toList inp) ⟶ tensorList (toList zs))
          (hg : g ≍ familyTensorHom (C := C) ψ ≫ familyTensorHom (C := C) φ),
          g ≫ θ ≍ familyTensorHom (C := C) ψ ≫ (familyTensorHom (C := C) φ ≫ θ) := by
      rintro inp rfl g hg; obtain rfl := eq_of_heq hg; exact (Category.assoc _ _ _).heq
    exact (haux _ (PlanarMorFamily.inputs_compose compFn φ ψ) _ hcomp).symm

@[simp] lemma id_def (X : OfMonoidal C) :
    PlanarMulticategory.id X = 𝟙 X.as := rfl

/-- Characterization of simultaneous planar substitution in `OfMonoidal C` in terms of
`familyTensorHom`. -/
lemma comp_eq {ys : List (OfMonoidal C)} {Z : OfMonoidal C}
    (θ : PlanarMulticategory.Hom ys Z)
    (p : PlanarMorFamily (PlanarMulticategory.Hom (C := OfMonoidal C)) ys) :
    PlanarMulticategory.comp θ p = familyTensorHom p ≫ θ :=
  rfl

end Instance

section LaxMonoidalFunctor

open MonoidalCategory PlanarMulticategory

/-- Iterated lax monoidal comparison morphism `tensorList (xs.map F.obj) ⟶ F.obj (tensorList xs)`
for a lax monoidal functor `F : C ⥤ D`. -/
noncomputable def laxMonoidalTensorList
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    (F : C ⥤ D) [F.LaxMonoidal] :
    (xs : List C) → tensorList (xs.map F.obj) ⟶ F.obj (tensorList xs)
  | [] => Functor.LaxMonoidal.ε F
  | [X] => 𝟙 (F.obj X)
  | X :: Y :: rest =>
    (F.obj X ◁ laxMonoidalTensorList F (Y :: rest)) ≫
      Functor.LaxMonoidal.μ F X (tensorList (Y :: rest))

/-- Unfolding characterization of `laxMonoidalTensorList F xs` by cases on `xs`. -/
lemma laxMonoidalTensorList_def
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    (F : C ⥤ D) [F.LaxMonoidal] (xs : List C) :
    laxMonoidalTensorList F xs =
      match xs with
      | [] => Functor.LaxMonoidal.ε F
      | [X] => 𝟙 (F.obj X)
      | X :: Y :: rest =>
        (F.obj X ◁ laxMonoidalTensorList F (Y :: rest)) ≫
          Functor.LaxMonoidal.μ F X (tensorList (Y :: rest)) := by
  cases xs with
  | nil => rfl
  | cons X xs' => cases xs' <;> rfl

@[simp] lemma laxMonoidalTensorList_nil
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    (F : C ⥤ D) [F.LaxMonoidal] :
    laxMonoidalTensorList F [] = Functor.LaxMonoidal.ε F := rfl

@[simp] lemma laxMonoidalTensorList_singleton
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    (F : C ⥤ D) [F.LaxMonoidal] (X : C) :
    laxMonoidalTensorList F [X] = 𝟙 (F.obj X) := rfl

lemma laxMonoidalTensorList_cons_cons
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    (F : C ⥤ D) [F.LaxMonoidal] (X Y : C) (rest : List C) :
    laxMonoidalTensorList F (X :: Y :: rest) =
      (F.obj X ◁ laxMonoidalTensorList F (Y :: rest)) ≫
        Functor.LaxMonoidal.μ F X (tensorList (Y :: rest)) := rfl

private lemma laxMonoidalTensorList_cons_heq
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    (F : C ⥤ D) [F.LaxMonoidal] (X : C) (xs : List C) :
    laxMonoidalTensorList F (X :: xs) ≍
      (tensorListConsIso (F.obj X) (xs.map F.obj)).inv ≫
        (F.obj X ◁ laxMonoidalTensorList F xs) ≫
        Functor.LaxMonoidal.μ F X (tensorList xs) ≫
        F.map (tensorListConsIso X xs).hom := by
  cases xs with
  | nil =>
    simp only [tensorList_nil, laxMonoidalTensorList_singleton,
      laxMonoidalTensorList_nil, tensorListConsIso_nil]
    have hR := Functor.LaxMonoidal.right_unitality F X
    have h1 :
        (ρ_ (F.obj X)).inv ≫ (F.obj X ◁ Functor.LaxMonoidal.ε F) ≫
          Functor.LaxMonoidal.μ F X (𝟙_ C) ≫ F.map (ρ_ X).hom =
        𝟙 (F.obj X) := by
      rw [← hR, Iso.inv_hom_id]
    exact h1.symm.heq
  | cons Y rest =>
    have haux :
        ∀ (u₁ : D) (hu₁ : u₁ = F.obj X ⊗ tensorList ((Y :: rest).map F.obj))
          (u₂ : C) (hu₂ : u₂ = X ⊗ tensorList (Y :: rest))
          (i₁ : u₁ ⟶ F.obj X ⊗ tensorList ((Y :: rest).map F.obj))
          (hi₁ : i₁ ≍ 𝟙 (F.obj X ⊗ tensorList ((Y :: rest).map F.obj)))
          (i₂ : X ⊗ tensorList (Y :: rest) ⟶ u₂)
          (hi₂ : i₂ ≍ 𝟙 (X ⊗ tensorList (Y :: rest))),
          i₁ ≫ (F.obj X ◁ laxMonoidalTensorList F (Y :: rest)) ≫
            Functor.LaxMonoidal.μ F X (tensorList (Y :: rest)) ≫ F.map i₂ ≍
          (F.obj X ◁ laxMonoidalTensorList F (Y :: rest)) ≫
            Functor.LaxMonoidal.μ F X (tensorList (Y :: rest)) := by
      rintro _ rfl _ rfl i₁ hi₁ i₂ hi₂
      obtain rfl := eq_of_heq hi₁; obtain rfl := eq_of_heq hi₂; simp
    exact (laxMonoidalTensorList_cons_cons F X Y rest).heq.trans
      (haux _ (by simp) _ (tensorList_cons_cons X Y rest) _ .rfl _ .rfl).symm

private lemma laxMonoidalTensorList_append_heq
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    (F : C ⥤ D) [F.LaxMonoidal] (xs ys : List C) :
    laxMonoidalTensorList F (xs ++ ys) ≍
      (tensorListAppendIso (xs.map F.obj) (ys.map F.obj)).inv ≫
        (laxMonoidalTensorList F xs ⊗ₘ laxMonoidalTensorList F ys) ≫
        Functor.LaxMonoidal.μ F (tensorList xs) (tensorList ys) ≫
        F.map (tensorListAppendIso xs ys).hom := by
  induction xs with
  | nil =>
    simp only [List.nil_append, tensorList_nil, tensorListAppendIso_nil,
      laxMonoidalTensorList_nil]
    have hL := Functor.LaxMonoidal.left_unitality F (tensorList ys)
    have h1 :
        (Functor.LaxMonoidal.ε F ▷ F.obj (tensorList ys)) ≫
          Functor.LaxMonoidal.μ F (𝟙_ C) (tensorList ys) ≫
          F.map (λ_ (tensorList ys)).hom =
        (λ_ (F.obj (tensorList ys))).hom := hL.symm
    have h2 :
        (λ_ (tensorList (ys.map F.obj))).inv ≫
          (Functor.LaxMonoidal.ε F ⊗ₘ laxMonoidalTensorList F ys) ≫
          Functor.LaxMonoidal.μ F (𝟙_ C) (tensorList ys) ≫
          F.map (λ_ (tensorList ys)).hom =
        laxMonoidalTensorList F ys := by
      rw [tensorHom_def', Category.assoc, h1, ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id,
        Category.comp_id]
    exact h2.symm.heq
  | cons X xs' ih =>
    have hL := laxMonoidalTensorList_cons_heq F X (xs' ++ ys)
    have hR := laxMonoidalTensorList_cons_heq F X xs'
    have hcons_app := tensorListConsIso_append_heq (F.obj X) (xs'.map F.obj) (ys.map F.obj)
    let U := tensorList xs'
    let V := tensorList ys
    let A := laxMonoidalTensorList F xs'
    let B := laxMonoidalTensorList F ys
    have hmain :
        (tensorListConsIso (F.obj X) (xs'.map F.obj ++ ys.map F.obj)).inv ≫
          (F.obj X ◁
            ((tensorListAppendIso (xs'.map F.obj) (ys.map F.obj)).inv ≫
              (A ⊗ₘ B) ≫ Functor.LaxMonoidal.μ F U V ≫ F.map (tensorListAppendIso xs' ys).hom)) ≫
          Functor.LaxMonoidal.μ F X (tensorList (xs' ++ ys)) ≫
          F.map (tensorListConsIso X (xs' ++ ys)).hom =
        (tensorListAppendIso (F.obj X :: xs'.map F.obj) (ys.map F.obj)).inv ≫
          ((tensorListConsIso (F.obj X) (xs'.map F.obj)).inv ▷ tensorList (ys.map F.obj)) ≫
          (α_ (F.obj X) (tensorList (xs'.map F.obj)) (tensorList (ys.map F.obj))).hom ≫
          (F.obj X ◁ (A ⊗ₘ B)) ≫ (F.obj X ◁ Functor.LaxMonoidal.μ F U V) ≫
          Functor.LaxMonoidal.μ F X (U ⊗ V) ≫
          F.map (X ◁ (tensorListAppendIso xs' ys).hom) ≫
          F.map (tensorListConsIso X (xs' ++ ys)).hom := by
      have hμ := Functor.LaxMonoidal.μ_natural_right F X (tensorListAppendIso xs' ys).hom
      have hca := eq_of_heq hcons_app
      have hinv :
          (tensorListConsIso (F.obj X) (xs'.map F.obj ++ ys.map F.obj)).inv ≫
            (F.obj X ◁ (tensorListAppendIso (xs'.map F.obj) (ys.map F.obj)).inv) =
          (tensorListAppendIso (F.obj X :: xs'.map F.obj) (ys.map F.obj)).inv ≫
            ((tensorListConsIso (F.obj X) (xs'.map F.obj)).inv ▷ tensorList (ys.map F.obj)) ≫
            (α_ (F.obj X) (tensorList (xs'.map F.obj)) (tensorList (ys.map F.obj))).hom := by
        have hi1 :
            (tensorListConsIso (F.obj X) (xs'.map F.obj ++ ys.map F.obj)).inv ≫
              (F.obj X ◁ (tensorListAppendIso (xs'.map F.obj) (ys.map F.obj)).inv) =
            ((F.obj X ◁ᵢ tensorListAppendIso (xs'.map F.obj) (ys.map F.obj)) ≪≫
              tensorListConsIso (F.obj X) (xs'.map F.obj ++ ys.map F.obj)).inv := rfl
        have hi2 :
            (tensorListAppendIso (F.obj X :: xs'.map F.obj) (ys.map F.obj)).inv ≫
              ((tensorListConsIso (F.obj X) (xs'.map F.obj)).inv ▷ tensorList (ys.map F.obj)) ≫
              (α_ (F.obj X) (tensorList (xs'.map F.obj)) (tensorList (ys.map F.obj))).hom =
            ((α_ (F.obj X) (tensorList (xs'.map F.obj)) (tensorList (ys.map F.obj))).symm ≪≫
              ((tensorListConsIso (F.obj X) (xs'.map F.obj)) ▷ᵢ tensorList (ys.map F.obj)) ≪≫
              tensorListAppendIso (F.obj X :: xs'.map F.obj) (ys.map F.obj)).inv := by
          simp only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, Category.assoc]
        rw [hi1, hi2]
        exact congrArg Iso.inv (Iso.ext hca)
      simp only [whiskerLeft_comp, Category.assoc]
      rw [reassoc_of% hinv]
      dsimp only [U, V]
      congr 5
      exact (reassoc_of% hμ) _
    have hmid :
        (tensorListAppendIso (F.obj X :: xs'.map F.obj) (ys.map F.obj)).inv ≫
          ((tensorListConsIso (F.obj X) (xs'.map F.obj)).inv ▷ tensorList (ys.map F.obj)) ≫
          (α_ (F.obj X) (tensorList (xs'.map F.obj)) (tensorList (ys.map F.obj))).hom ≫
          (F.obj X ◁ (A ⊗ₘ B)) ≫ (F.obj X ◁ Functor.LaxMonoidal.μ F U V) ≫
          Functor.LaxMonoidal.μ F X (U ⊗ V) ≫
          F.map (X ◁ (tensorListAppendIso xs' ys).hom) ≫
          F.map (tensorListConsIso X (xs' ++ ys)).hom ≍
        (tensorListAppendIso (F.obj X :: xs'.map F.obj) (ys.map F.obj)).inv ≫
          (laxMonoidalTensorList F (X :: xs') ⊗ₘ B) ≫
          Functor.LaxMonoidal.μ F (tensorList (X :: xs')) V ≫
          F.map (tensorListAppendIso (X :: xs') ys).hom := by
      have ha1 :
          (α_ (F.obj X) (tensorList (xs'.map F.obj)) (tensorList (ys.map F.obj))).hom ≫
            (F.obj X ◁ (A ⊗ₘ B)) =
          ((F.obj X ◁ A) ⊗ₘ B) ≫ (α_ (F.obj X) (F.obj U) (F.obj V)).hom := by
        simp only [tensorHom_def, whiskerLeft_comp, Category.assoc]
        rw [← associator_naturality_middle_assoc, ← associator_naturality_right]
      have hassoc :
          (α_ (F.obj X) (F.obj (tensorList xs')) (F.obj (tensorList ys))).hom ≫
            (F.obj X ◁ Functor.LaxMonoidal.μ F (tensorList xs') (tensorList ys)) ≫
            Functor.LaxMonoidal.μ F X (tensorList xs' ⊗ tensorList ys) =
          (Functor.LaxMonoidal.μ F X (tensorList xs') ▷ F.obj (tensorList ys)) ≫
            Functor.LaxMonoidal.μ F (X ⊗ tensorList xs') (tensorList ys) ≫
            F.map (α_ X (tensorList xs') (tensorList ys)).hom :=
        (Functor.LaxMonoidal.associativity F X (tensorList xs') (tensorList ys)).symm
      have hμL := (Functor.LaxMonoidal.μ_natural_left F (tensorListConsIso X xs').hom
        (tensorList ys)).symm
      have hca := eq_of_heq (tensorListConsIso_append_heq X xs' ys)
      have hmap :
          F.map (α_ X (tensorList xs') (tensorList ys)).hom ≫
            F.map (X ◁ (tensorListAppendIso xs' ys).hom) ≫
            F.map (tensorListConsIso X (xs' ++ ys)).hom =
          F.map ((tensorListConsIso X xs').hom ▷ tensorList ys) ≫
            F.map (tensorListAppendIso (X :: xs') ys).hom := by
        simp only [← F.map_comp]
        congr 1
        rw [hca, Iso.hom_inv_id_assoc]
      have heq1 :
          (((tensorListConsIso (F.obj X) (xs'.map F.obj)).inv ▷ tensorList (ys.map F.obj)) ≫
            (α_ (F.obj X) (tensorList (xs'.map F.obj)) (tensorList (ys.map F.obj))).hom ≫
            (F.obj X ◁ (A ⊗ₘ B)) ≫ (F.obj X ◁ Functor.LaxMonoidal.μ F U V) ≫
            Functor.LaxMonoidal.μ F X (U ⊗ V) ≫
            F.map (X ◁ (tensorListAppendIso xs' ys).hom) ≫
            F.map (tensorListConsIso X (xs' ++ ys)).hom) =
          ((((tensorListConsIso (F.obj X) (xs'.map F.obj)).inv ≫
            (F.obj X ◁ A) ≫ Functor.LaxMonoidal.μ F X U ≫
            F.map (tensorListConsIso X xs').hom) ⊗ₘ B) ≫
            Functor.LaxMonoidal.μ F (tensorList (X :: xs')) V ≫
            F.map (tensorListAppendIso (X :: xs') ys).hom) := by
        dsimp only [U, V]
        rw [reassoc_of% ha1, reassoc_of% hassoc, hmap, reassoc_of% hμL]
        simp only [tensorHom_def, comp_whiskerRight, Category.assoc, whisker_exchange_assoc]
      exact comp_heq_of_heq rfl rfl rfl _ _ .rfl _ _
        (heq1.heq.trans (comp_heq_of_heq rfl rfl rfl
          _ _ (tensorHom_heq rfl rfl rfl rfl _ _ hR.symm _ _ .rfl) _ _ .rfl))
    have hm : (xs' ++ ys).map F.obj = xs'.map F.obj ++ ys.map F.obj := List.map_append
    have hstep1 := comp_heq_of_heq (congrArg tensorList (congrArg (F.obj X :: ·) hm))
      (congrArg (F.obj X ⊗ ·) (congrArg tensorList hm)) rfl
      _ _ (tensorListConsIso_inv_heq (F.obj X) hm)
      _ _ (comp_heq_of_heq (congrArg (F.obj X ⊗ ·) (congrArg tensorList hm)) rfl rfl
        _ _ (whiskerLeft_heq (F.obj X) (congrArg tensorList hm) rfl _ _ ih)
        (Functor.LaxMonoidal.μ F X (tensorList (xs' ++ ys)) ≫
          F.map (tensorListConsIso X (xs' ++ ys)).hom)
        (Functor.LaxMonoidal.μ F X (tensorList (xs' ++ ys)) ≫
          F.map (tensorListConsIso X (xs' ++ ys)).hom) .rfl)
    dsimp only [A, B, U, V] at hmain hmid
    exact hL.trans (hstep1.trans (hmain.heq.trans hmid))

private noncomputable def laxMonoidalOfMonoidal
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    (F : C ⥤ D) [F.LaxMonoidal] (xs : List (OfMonoidal C)) :
    tensorList (toList (xs.map fun X ↦ (⟨F.obj X.as⟩ : OfMonoidal D))) ⟶
      F.obj (tensorList (toList xs)) :=
  eqToHom (congrArg tensorList (toList_map_of F.obj xs)) ≫
    laxMonoidalTensorList F (toList xs)

private lemma laxMonoidalOfMonoidal_heq
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    (F : C ⥤ D) [F.LaxMonoidal] (xs : List (OfMonoidal C)) :
    laxMonoidalOfMonoidal F xs ≍ laxMonoidalTensorList F (toList xs) :=
  eqToHom_comp_heq _ _

private lemma laxMonoidalOfMonoidal_family_heq
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    (F : C ⥤ D) [F.LaxMonoidal] :
    {ys : List (OfMonoidal C)} →
      (p : PlanarMorFamily (MonoidalHom C) ys) →
      laxMonoidalOfMonoidal F p.inputs ≫ F.map (familyTensorHom p) ≍
        familyTensorHom (C := D)
          (p.map (HomC := MonoidalHom C) (HomD := MonoidalHom D)
            (fun X ↦ ⟨F.obj X.as⟩)
            (fun {xs _Y} θ ↦ laxMonoidalOfMonoidal F xs ≫ F.map θ)) ≫
          laxMonoidalOfMonoidal F ys
  | [], .nil => by
    have hnil : laxMonoidalOfMonoidal F ([] : List (OfMonoidal C)) ≍ Functor.LaxMonoidal.ε F := by
      refine (laxMonoidalOfMonoidal_heq F []).trans ?_
      rw [toList_nil, laxMonoidalTensorList_nil]; rfl
    have hLHS := comp_heq_of_heq (tensorList_nil (C := D))
      (congrArg F.obj (tensorList_nil (C := C))) rfl
      _ _ hnil _ _ (map_heq_of_heq F (tensorList_nil (C := C)) (tensorList_nil (C := C))
        _ _ (familyTensorHom_nil (C := C)).heq)
    have hfamD :
        familyTensorHom (C := D)
          ((PlanarMorFamily.nil : PlanarMorFamily (MonoidalHom C) []).map
            (HomC := MonoidalHom C) (HomD := MonoidalHom D)
            (fun X ↦ ⟨F.obj X.as⟩)
            (fun {xs _Y} θ ↦ laxMonoidalOfMonoidal F xs ≫ F.map θ)) ≍
        𝟙 (𝟙_ D) := by
      change familyTensorHom (C := D) .nil ≍ 𝟙 (𝟙_ D)
      rw [familyTensorHom_nil]; rfl
    have hRHS := comp_heq_of_heq (tensorList_nil (C := D)) (tensorList_nil (C := D))
      (congrArg F.obj (tensorList_nil (C := C)))
      _ _ hfamD _ _ hnil
    have hmid :
        Functor.LaxMonoidal.ε F ≫ F.map (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ D) ≫ Functor.LaxMonoidal.ε F := by
      simp
    exact hLHS.trans (hmid.heq.trans hRHS.symm)
  | [Y], .cons (xs := xs) f .nil => by
    have hsingL := familyTensorHom_singleton (C := C) f
    have hsingR := familyTensorHom_singleton (C := D) (laxMonoidalOfMonoidal F xs ≫ F.map f)
    have haux :
        ∀ (inp : List (OfMonoidal C)) (hin : inp = xs)
          (uC : C) (huC : uC = Y.as)
          (gL : tensorList (toList inp) ⟶ uC) (hgL : gL ≍ f)
          (inpD : List (OfMonoidal D))
          (hinD : inpD = xs.map fun X ↦ (⟨F.obj X.as⟩ : OfMonoidal D))
          (uD : D) (huD : uD = F.obj Y.as)
          (gR : tensorList (toList inpD) ⟶ uD)
          (hgR : gR ≍ laxMonoidalOfMonoidal F xs ≫ F.map f)
          (idY : uD ⟶ F.obj uC) (hidY : idY ≍ 𝟙 (F.obj Y.as)),
          laxMonoidalOfMonoidal F inp ≫ F.map gL ≍ gR ≫ idY := by
      rintro inp rfl uC rfl gL hgL inpD rfl uD rfl gR hgR idY hidY
      obtain rfl := eq_of_heq hgL; obtain rfl := eq_of_heq hgR; obtain rfl := eq_of_heq hidY
      rw [Category.comp_id]
    have hidY : laxMonoidalOfMonoidal F [Y] ≍ 𝟙 (F.obj Y.as) := by
      refine (laxMonoidalOfMonoidal_heq F [Y]).trans ?_
      simp only [toList_singleton, laxMonoidalTensorList_singleton, tensorList_singleton]; rfl
    exact haux _ (PlanarMorFamily.inputs_singleton f)
      _ (tensorList_singleton Y.as) _ (hsingL.heq.trans (eqToHom_comp_heq _ f))
      _ (PlanarMorFamily.inputs_singleton (Hom := MonoidalHom D)
        (laxMonoidalOfMonoidal F xs ≫ F.map f))
      _ (tensorList_singleton (F.obj Y.as))
      (familyTensorHom (C := D) (.singleton (laxMonoidalOfMonoidal F xs ≫ F.map f)))
      (hsingR.heq.trans (eqToHom_comp_heq _ _))
      _ hidY
  | Y₁ :: Y₂ :: rest, .cons (xs := xs) f restFam => by
    have ih := laxMonoidalOfMonoidal_family_heq F restFam
    set Fmap : {xs : List (OfMonoidal C)} → {Y : OfMonoidal C} →
        MonoidalHom C xs Y → MonoidalHom D (xs.map fun X ↦ ⟨F.obj X.as⟩) ⟨F.obj Y.as⟩ :=
      fun {xs _Y} θ ↦ laxMonoidalOfMonoidal F xs ≫ F.map θ
    have hL := familyTensorHom_cons_cons (C := C) f restFam
    have hR := familyTensorHom_cons_cons (C := D) (Fmap f)
      (restFam.map (fun X ↦ ⟨F.obj X.as⟩) Fmap)
    have happL := laxMonoidalTensorList_append_heq F (toList xs) (toList restFam.inputs)
    have hconinL : toList (PlanarMorFamily.cons f restFam).inputs =
        toList xs ++ toList restFam.inputs :=
      (congrArg toList (PlanarMorFamily.inputs_cons f restFam)).trans
        (toList_append xs restFam.inputs)
    have hconinR :
        toList (PlanarMorFamily.cons (Fmap f)
          (restFam.map (fun X ↦ ⟨F.obj X.as⟩) Fmap)).inputs =
        toList (xs.map fun X ↦ (⟨F.obj X.as⟩ : OfMonoidal D)) ++
          toList (restFam.map (fun X ↦ ⟨F.obj X.as⟩) Fmap).inputs :=
      (congrArg toList (PlanarMorFamily.inputs_cons _ _)).trans (toList_append _ _)
    have hxs_map : toList (xs.map fun X ↦ (⟨F.obj X.as⟩ : OfMonoidal D)) =
        (toList xs).map F.obj := toList_map_of F.obj xs
    have hrest_map : toList (restFam.map (fun X ↦ ⟨F.obj X.as⟩) Fmap).inputs =
        (toList restFam.inputs).map F.obj := by
      rw [PlanarMorFamily.inputs_map, toList_map_of]
    have happL' :
        laxMonoidalOfMonoidal F (PlanarMorFamily.cons f restFam).inputs ≍
          (tensorListAppendIso ((toList xs).map F.obj) ((toList restFam.inputs).map F.obj)).inv ≫
            (laxMonoidalTensorList F (toList xs) ⊗ₘ
              laxMonoidalTensorList F (toList restFam.inputs)) ≫
            Functor.LaxMonoidal.μ F (tensorList (toList xs)) (tensorList (toList restFam.inputs)) ≫
            F.map (tensorListAppendIso (toList xs) (toList restFam.inputs)).hom := by
      refine (laxMonoidalOfMonoidal_heq F _).trans ?_
      have haux : ∀ (m : List C) (hm : m = toList xs ++ toList restFam.inputs),
          laxMonoidalTensorList F m ≍
            (tensorListAppendIso ((toList xs).map F.obj) ((toList restFam.inputs).map F.obj)).inv ≫
              (laxMonoidalTensorList F (toList xs) ⊗ₘ
                laxMonoidalTensorList F (toList restFam.inputs)) ≫
              Functor.LaxMonoidal.μ F
                (tensorList (toList xs)) (tensorList (toList restFam.inputs)) ≫
              F.map (tensorListAppendIso (toList xs) (toList restFam.inputs)).hom := by
        rintro m rfl; exact happL
      exact haux _ hconinL
    have hgL :
        F.map (familyTensorHom (C := C) (.cons f restFam)) ≍
          F.map ((tensorListAppendIso (toList xs) (toList restFam.inputs)).inv ≫
            (f ⊗ₘ familyTensorHom restFam)) := by
      have h1 : familyTensorHom (C := C) (.cons f restFam) ≍
          (tensorListAppendIso (toList xs) (toList restFam.inputs)).inv ≫
            (f ⊗ₘ familyTensorHom restFam) := by
        rw [hL]; exact eqToHom_comp_heq _ _
      exact map_heq_of_heq F (congrArg tensorList hconinL) rfl _ _ h1
    have hLHS := comp_heq_of_heq
      (congrArg tensorList ((toList_map_of F.obj (PlanarMorFamily.cons f restFam).inputs).trans
        ((congrArg (List.map F.obj) hconinL).trans
          (List.map_append (f := F.obj) (l₁ := toList xs) (l₂ := toList restFam.inputs)))))
      (congrArg F.obj (congrArg tensorList hconinL)) rfl
      _ _ happL' _ _ hgL
    have hgR :
        familyTensorHom (C := D)
          (PlanarMorFamily.cons (Fmap f) (restFam.map (fun X ↦ ⟨F.obj X.as⟩) Fmap)) ≍
          (tensorListAppendIso ((toList xs).map F.obj) ((toList restFam.inputs).map F.obj)).inv ≫
            ((laxMonoidalTensorList F (toList xs) ≫ F.map f) ⊗ₘ
              (eqToHom (congrArg tensorList hrest_map.symm) ≫
                familyTensorHom (C := D) (restFam.map (fun X ↦ ⟨F.obj X.as⟩) Fmap))) := by
      have h1 :
          familyTensorHom (C := D)
            (PlanarMorFamily.cons (Fmap f) (restFam.map (fun X ↦ ⟨F.obj X.as⟩) Fmap)) ≍
          (tensorListAppendIso (toList (xs.map fun X ↦ (⟨F.obj X.as⟩ : OfMonoidal D)))
            (toList (restFam.map (fun X ↦ ⟨F.obj X.as⟩) Fmap).inputs)).inv ≫
            (Fmap f ⊗ₘ familyTensorHom (C := D) (restFam.map (fun X ↦ ⟨F.obj X.as⟩) Fmap)) := by
        rw [hR]; exact eqToHom_comp_heq _ _
      have hFmap : Fmap f ≍ laxMonoidalTensorList F (toList xs) ≫ F.map f :=
        comp_heq_of_heq (congrArg tensorList hxs_map) rfl rfl
          _ _ (laxMonoidalOfMonoidal_heq F xs) _ _ .rfl
      have hGrest :
          familyTensorHom (C := D) (restFam.map (fun X ↦ ⟨F.obj X.as⟩) Fmap) ≍
            eqToHom (congrArg tensorList hrest_map.symm) ≫
              familyTensorHom (C := D) (restFam.map (fun X ↦ ⟨F.obj X.as⟩) Fmap) :=
        (eqToHom_comp_heq (congrArg tensorList hrest_map.symm) _).symm
      have h2 := comp_heq_of_heq
        (congrArg tensorList (congrArg₂ (· ++ ·) hxs_map hrest_map))
        (congrArg₂ (· ⊗ ·) (congrArg tensorList hxs_map) (congrArg tensorList hrest_map)) rfl
        _ _ (tensorListAppendIso_inv_heq hxs_map hrest_map)
        _ _ (tensorHom_heq (congrArg tensorList hxs_map) rfl
          (congrArg tensorList hrest_map) rfl _ _ hFmap _ _ hGrest)
      exact h1.trans h2
    have hY2_map : toList ((Y₂ :: rest).map fun X ↦ (⟨F.obj X.as⟩ : OfMonoidal D)) =
        F.obj Y₂.as :: (toList rest).map F.obj := by
      rw [toList_map_of, toList_cons, List.map_cons]
    have hY_map : toList ((Y₁ :: Y₂ :: rest).map fun X ↦ (⟨F.obj X.as⟩ : OfMonoidal D)) =
        F.obj Y₁.as :: F.obj Y₂.as :: (toList rest).map F.obj := by
      rw [toList_map_of, toList_cons, toList_cons, List.map_cons, List.map_cons]
    have hgR' :
        familyTensorHom (C := D)
          (PlanarMorFamily.cons (Fmap f) (restFam.map (fun X ↦ ⟨F.obj X.as⟩) Fmap)) ≍
          (tensorListAppendIso ((toList xs).map F.obj) ((toList restFam.inputs).map F.obj)).inv ≫
            ((laxMonoidalTensorList F (toList xs) ≫ F.map f) ⊗ₘ
              (eqToHom (congrArg tensorList hrest_map.symm) ≫
                familyTensorHom (C := D) (restFam.map (fun X ↦ ⟨F.obj X.as⟩) Fmap) ≫
                eqToHom (congrArg tensorList hY2_map))) := by
      refine hgR.trans (comp_heq_of_heq rfl rfl
        (congrArg (F.obj Y₁.as ⊗ ·) (congrArg tensorList hY2_map)) _ _ .rfl
        _ _ (tensorHom_heq rfl rfl rfl (congrArg tensorList hY2_map) _ _ .rfl _ _ ?_))
      have haux :
          ∀ {m₁ m₂ : List D} (hm : m₁ = m₂)
            (a : tensorList ((toList restFam.inputs).map F.obj) ⟶ tensorList m₁),
            a ≍ a ≫ eqToHom (congrArg tensorList hm) := by rintro m₁ _ rfl a; simp
      exact (haux hY2_map (eqToHom (congrArg tensorList hrest_map.symm) ≫
        familyTensorHom (C := D) (restFam.map (fun X ↦ ⟨F.obj X.as⟩) Fmap))).trans
        (Category.assoc _ _ _).heq
    have htail :
        laxMonoidalOfMonoidal F (Y₁ :: Y₂ :: rest) ≍
          (F.obj Y₁.as ◁ laxMonoidalTensorList F (toList (Y₂ :: rest))) ≫
            Functor.LaxMonoidal.μ F Y₁.as (tensorList (toList (Y₂ :: rest))) :=
      laxMonoidalOfMonoidal_heq F (Y₁ :: Y₂ :: rest)
    have hRHS := comp_heq_of_heq
      (congrArg tensorList (hconinR.trans (congrArg₂ (· ++ ·) hxs_map hrest_map)))
      (congrArg tensorList hY_map) rfl _ _ hgR' _ _ htail
    have hmid :
        ((tensorListAppendIso ((toList xs).map F.obj) ((toList restFam.inputs).map F.obj)).inv ≫
          (laxMonoidalTensorList F (toList xs) ⊗ₘ
            laxMonoidalTensorList F (toList restFam.inputs)) ≫
          Functor.LaxMonoidal.μ F (tensorList (toList xs)) (tensorList (toList restFam.inputs)) ≫
          F.map (tensorListAppendIso (toList xs) (toList restFam.inputs)).hom) ≫
        F.map ((tensorListAppendIso (toList xs) (toList restFam.inputs)).inv ≫
          (f ⊗ₘ familyTensorHom restFam)) =
        ((tensorListAppendIso ((toList xs).map F.obj) ((toList restFam.inputs).map F.obj)).inv ≫
          ((laxMonoidalTensorList F (toList xs) ≫ F.map f) ⊗ₘ
            (eqToHom (congrArg tensorList hrest_map.symm) ≫
              familyTensorHom (C := D) (restFam.map (fun X ↦ ⟨F.obj X.as⟩) Fmap) ≫
              eqToHom (congrArg tensorList hY2_map)))) ≫
        (F.obj Y₁.as ◁ laxMonoidalTensorList F (toList (Y₂ :: rest))) ≫
          Functor.LaxMonoidal.μ F Y₁.as (tensorList (toList (Y₂ :: rest))) := by
      simp only [Category.assoc]
      congr 1
      rw [← F.map_comp, Iso.hom_inv_id_assoc, ← Functor.LaxMonoidal.μ_natural,
        ← Category.assoc (_ ⊗ₘ _), tensorHom_comp_tensorHom]
      have hih_eq :
          laxMonoidalTensorList F (toList restFam.inputs) ≫
            F.map (familyTensorHom restFam) =
          eqToHom (congrArg tensorList hrest_map.symm) ≫
            familyTensorHom (C := D) (restFam.map (fun X ↦ ⟨F.obj X.as⟩) Fmap) ≫
            eqToHom (congrArg tensorList (toList_map_of F.obj (Y₂ :: rest))) ≫
            laxMonoidalTensorList F (toList (Y₂ :: rest)) := by
        refine eq_of_heq ?_
        have h1 := (comp_heq_of_heq
          (congrArg tensorList (toList_map_of F.obj restFam.inputs).symm) rfl rfl
          _ _ (laxMonoidalOfMonoidal_heq F restFam.inputs).symm
          (F.map (familyTensorHom restFam)) (F.map (familyTensorHom restFam)) .rfl).trans ih
        have h2 := eqToHom_comp_heq (congrArg tensorList hrest_map.symm)
          (familyTensorHom (C := D) (restFam.map (fun X ↦ ⟨F.obj X.as⟩) Fmap) ≫
            laxMonoidalOfMonoidal F (Y₂ :: rest))
        exact h1.trans h2.symm
      rw [hih_eq]
      have haux_w :
          ∀ (m₁ m₂ : List D) (hm₁ : m₁ = (toList restFam.inputs).map F.obj)
            (hm₂ : m₂ = (toList (Y₂ :: rest)).map F.obj)
            (g : tensorList m₁ ⟶ tensorList m₂),
            ((laxMonoidalTensorList F (toList xs) ≫ F.map f) ⊗ₘ
              (eqToHom (congrArg tensorList hm₁.symm) ≫ g ≫
                eqToHom (congrArg tensorList hm₂) ≫
                laxMonoidalTensorList F (toList (Y₂ :: rest)))) ≫
              Functor.LaxMonoidal.μ F Y₁.as (tensorList (toList (Y₂ :: rest))) =
            ((laxMonoidalTensorList F (toList xs) ≫ F.map f) ⊗ₘ
              (eqToHom (congrArg tensorList hm₁.symm) ≫ g ≫
                eqToHom (congrArg tensorList hm₂))) ≫
              (F.obj Y₁.as ◁ laxMonoidalTensorList F (toList (Y₂ :: rest))) ≫
              Functor.LaxMonoidal.μ F Y₁.as (tensorList (toList (Y₂ :: rest))) := by
        rintro _ _ rfl rfl g
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id, tensorHom_def,
          Category.assoc, whiskerLeft_comp]
      exact haux_w _ _ hrest_map hY2_map
        (familyTensorHom (C := D) (restFam.map (fun X ↦ ⟨F.obj X.as⟩) Fmap))
    exact hLHS.trans (hmid.heq.trans hRHS.symm)

/-- Underlying planar multifunctor induced by a lax monoidal functor `F : C ⥤ D`. -/
noncomputable def mapFunctor
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    (F : C ⥤ D) [F.LaxMonoidal] :
    PlanarMultifunctor (OfMonoidal C) (OfMonoidal D) where
  obj X := ⟨F.obj X.as⟩
  map {xs _Y} θ :=
    eqToHom (congrArg tensorList (toList_map_of F.obj xs)) ≫
      laxMonoidalTensorList F (toList xs) ≫ F.map θ
  map_id X := by
    refine eq_of_heq ?_
    have h1 :
        eqToHom (congrArg tensorList (toList_map_of F.obj [X])) ≫
          laxMonoidalTensorList F (toList [X]) ≍ 𝟙 (F.obj X.as) := by
      refine (eqToHom_comp_heq _ _).trans ?_
      rw [toList_singleton, laxMonoidalTensorList_singleton]; rfl
    have h2 : F.map (PlanarMulticategory.id X) ≍ 𝟙 (F.obj X.as) := by
      have haux : ∀ (u : C) (hu : u = X.as) (a : u ⟶ X.as) (ha : a ≍ 𝟙 X.as),
          F.map a ≍ 𝟙 (F.obj X.as) := by
        rintro u rfl a ha; obtain rfl := eq_of_heq ha; simp
      exact haux _ ((congrArg tensorList (toList_singleton X)).trans
        (tensorList_singleton X.as)) _ (by rw [id_def]; rfl)
    have h12 := (comp_heq_of_heq
      ((congrArg tensorList (toList_map_of F.obj [X])).trans
        (tensorList_singleton (F.obj X.as)))
      (congrArg F.obj ((congrArg tensorList (toList_singleton X)).trans
        (tensorList_singleton X.as))) rfl _ _ h1 _ _ h2).trans
      (Category.id_comp (𝟙 (F.obj X.as))).heq
    rw [id_def]; rw [Category.assoc] at h12; exact h12
  map_comp {ys Z} θ p := by
    have hfam := laxMonoidalOfMonoidal_family_heq F p
    let Fobj : OfMonoidal C → OfMonoidal D := fun X ↦ ⟨F.obj X.as⟩
    let Fmap : {xs : List (OfMonoidal C)} → {_Y : OfMonoidal C} →
        MonoidalHom C xs _Y → MonoidalHom D (xs.map Fobj) (Fobj _Y) :=
      fun {xs _Y} θ ↦
        eqToHom (congrArg tensorList (toList_map_of F.obj xs)) ≫
          laxMonoidalTensorList F (toList xs) ≫ F.map θ
    have hFmap_eq :
        (fun {xs : List (OfMonoidal C)} {_Y : OfMonoidal C} (θ : MonoidalHom C xs _Y) ↦
          laxMonoidalOfMonoidal F xs ≫ F.map θ) = @Fmap := by
      funext xs _Y θ; simp only [Fmap, laxMonoidalOfMonoidal, Category.assoc]
    have hin : (p.map (HomC := MonoidalHom C) (HomD := MonoidalHom D) Fobj Fmap).inputs =
        p.inputs.map Fobj := PlanarMorFamily.inputs_map Fobj Fmap p
    have h1 :
        Fmap (familyTensorHom p ≫ θ) ≍
          (laxMonoidalOfMonoidal F p.inputs ≫ F.map (familyTensorHom p)) ≫ F.map θ := by
      simp only [Fmap, F.map_comp, ← Category.assoc]; rfl
    have hfam' :
        laxMonoidalOfMonoidal F p.inputs ≫ F.map (familyTensorHom p) ≍
          familyTensorHom (C := D)
            (p.map (HomC := MonoidalHom C) (HomD := MonoidalHom D) Fobj Fmap) ≫
            laxMonoidalOfMonoidal F ys := by rw [← hFmap_eq]; exact hfam
    have h2 := comp_heq_of_heq (congrArg tensorList (congrArg toList hin.symm)) rfl rfl
      _ _ hfam' (F.map θ) (F.map θ) .rfl
    have h3 :
        (familyTensorHom (C := D)
          (p.map (HomC := MonoidalHom C) (HomD := MonoidalHom D) Fobj Fmap) ≫
          laxMonoidalOfMonoidal F ys) ≫ F.map θ =
        familyTensorHom (C := D)
          (p.map (HomC := MonoidalHom C) (HomD := MonoidalHom D) Fobj Fmap) ≫ Fmap θ := by
      simp only [Fmap, laxMonoidalOfMonoidal, Category.assoc]
    exact h1.trans (h2.trans h3.heq)

/-- Object-map characterization of `OfMonoidal.mapFunctor F`. -/
lemma mapFunctor_def
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    (F : C ⥤ D) [F.LaxMonoidal] :
    (mapFunctor F).obj = fun X ↦ ⟨F.obj X.as⟩ := rfl

@[simp] lemma mapFunctor_obj
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    (F : C ⥤ D) [F.LaxMonoidal] (X : OfMonoidal C) :
    (mapFunctor F).obj X = ⟨F.obj X.as⟩ := rfl

@[simp] lemma mapFunctor_map
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    (F : C ⥤ D) [F.LaxMonoidal] {xs : List (OfMonoidal C)} {Y : OfMonoidal C}
    (θ : PlanarMulticategory.Hom xs Y) :
    (mapFunctor F).map θ =
      eqToHom (congrArg tensorList (toList_map_of F.obj xs)) ≫
        laxMonoidalTensorList F (toList xs) ≫ F.map θ := rfl

private lemma laxMonoidalTensorList_id
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] (xs : List C) :
    laxMonoidalTensorList (𝟭 C) xs ≍ 𝟙 (tensorList xs) := by
  induction xs with
  | nil => simp only [laxMonoidalTensorList_nil, tensorList_nil, Functor.LaxMonoidal.id_ε]; rfl
  | cons X xs' ih =>
    cases xs' with
    | nil => simp only [laxMonoidalTensorList_singleton, tensorList_singleton]; rfl
    | cons Y rest =>
      have hm : (Y :: rest).map (𝟭 C).obj = Y :: rest := List.map_id (Y :: rest)
      have h1 := comp_heq_of_heq (congrArg (X ⊗ ·) (congrArg tensorList hm)) rfl
        (rfl : X ⊗ tensorList (Y :: rest) = X ⊗ tensorList (Y :: rest))
        _ _ (whiskerLeft_heq X (congrArg tensorList hm) rfl _ _ ih)
        (Functor.LaxMonoidal.μ (𝟭 C) X (tensorList (Y :: rest)))
        (Functor.LaxMonoidal.μ (𝟭 C) X (tensorList (Y :: rest))) .rfl
      have h2 : (X ◁ 𝟙 (tensorList (Y :: rest))) ≫
          Functor.LaxMonoidal.μ (𝟭 C) X (tensorList (Y :: rest)) =
          𝟙 (X ⊗ tensorList (Y :: rest)) := by simp [Functor.LaxMonoidal.id_μ]
      simp only [laxMonoidalTensorList_cons_cons, tensorList_cons_cons]
      exact h1.trans h2.heq

/-- `OfMonoidal.mapFunctor` preserves the identity functor. -/
theorem mapFunctor_id
    (C : Type u₁) [Category.{v₁} C] [MonoidalCategory.{v₁} C] :
    mapFunctor (𝟭 C) = PlanarMultifunctor.id (OfMonoidal C) := by
  refine PlanarMultifunctor.ext (fun _ ↦ rfl) fun {xs Y} θ ↦ ?_
  rw [mapFunctor_map, ← Category.assoc]
  have hid := (laxMonoidalOfMonoidal_heq (𝟭 C) xs).trans (laxMonoidalTensorList_id (toList xs))
  have h1 := comp_heq_of_heq
    (congrArg tensorList ((toList_map_of (𝟭 C).obj xs).trans (List.map_id (toList xs))))
    rfl rfl
    (laxMonoidalOfMonoidal (𝟭 C) xs) (𝟙 (tensorList (toList xs))) hid ((𝟭 C).map θ) θ .rfl
  have h2 : 𝟙 (tensorList (toList xs)) ≫ θ = θ := Category.id_comp θ
  have hcast :
      ((List.map_id xs).symm ▸ θ :
        PlanarMulticategory.Hom (xs.map (PlanarMultifunctor.id (OfMonoidal C)).obj) Y) ≍ θ := by
    have haux : ∀ (u₁ u₂ : List (OfMonoidal C)) (hu : u₁ = u₂)
        (a : PlanarMulticategory.Hom u₁ Y), (hu ▸ a : PlanarMulticategory.Hom u₂ Y) ≍ a := by
      rintro u₁ u₂ rfl a; rfl
    exact haux _ _ (List.map_id xs).symm θ
  exact h1.trans (h2.heq.trans hcast.symm)

private lemma laxMonoidalTensorList_comp
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] [MonoidalCategory.{v₃} E]
    (F : C ⥤ D) (G : D ⥤ E) [F.LaxMonoidal] [G.LaxMonoidal] (xs : List C) :
    laxMonoidalTensorList (F ⋙ G) xs ≍
      laxMonoidalTensorList G (xs.map F.obj) ≫ G.map (laxMonoidalTensorList F xs) := by
  induction xs with
  | nil => simp only [laxMonoidalTensorList_nil, Functor.LaxMonoidal.comp_ε]; rfl
  | cons X xs' ih =>
    cases xs' with
    | nil =>
      have h1 : laxMonoidalTensorList G ([X].map F.obj) ≍ 𝟙 (G.obj (F.obj X)) := by
        rw [show ([X] : List C).map F.obj = [F.obj X] from rfl, laxMonoidalTensorList_singleton]
        rfl
      have h2 : G.map (laxMonoidalTensorList F [X]) ≍ 𝟙 (G.obj (F.obj X)) := by
        have haux :
            ∀ (u₁ u₂ : D) (hu₁ : u₁ = F.obj X) (hu₂ : u₂ = F.obj X)
              (a : u₁ ⟶ u₂) (ha : a ≍ 𝟙 (F.obj X)),
              G.map a ≍ 𝟙 (G.obj (F.obj X)) := by
          rintro u₁ u₂ rfl rfl a ha; obtain rfl := eq_of_heq ha; simp
        exact haux _ _ (by simp) (tensorList_singleton (F.obj X)) _
          (by rw [laxMonoidalTensorList_singleton]; rfl)
      have h12 := (comp_heq_of_heq
        (by simp : tensorList (([X].map F.obj).map G.obj) = G.obj (F.obj X))
        (by simp : G.obj (tensorList ([X].map F.obj)) = G.obj (F.obj X))
        (congrArg G.obj (congrArg F.obj (tensorList_singleton X)))
        _ _ h1 _ _ h2).trans (Category.id_comp (𝟙 (G.obj (F.obj X)))).heq
      change 𝟙 (G.obj (F.obj X)) ≍ _; exact h12.symm
    | cons Y rest =>
      have hm : (Y :: rest).map (F ⋙ G).obj = ((Y :: rest).map F.obj).map G.obj :=
        (List.map_map (l := Y :: rest) (g := G.obj) (f := F.obj)).symm
      have h1 := comp_heq_of_heq
        (Y₁ := G.obj (F.obj X) ⊗ (F ⋙ G).obj (tensorList (Y :: rest)))
        (Y₂ := G.obj (F.obj X) ⊗ (F ⋙ G).obj (tensorList (Y :: rest)))
        (Z₁ := (F ⋙ G).obj (X ⊗ tensorList (Y :: rest)))
        (Z₂ := (F ⋙ G).obj (X ⊗ tensorList (Y :: rest)))
        (congrArg (G.obj (F.obj X) ⊗ ·) (congrArg tensorList hm)) rfl rfl
        _ _ (whiskerLeft_heq (G.obj (F.obj X)) (congrArg tensorList hm) rfl _ _ ih)
        (Functor.LaxMonoidal.μ (F ⋙ G) X (tensorList (Y :: rest)))
        (Functor.LaxMonoidal.μ (F ⋙ G) X (tensorList (Y :: rest))) .rfl
      have h2 :
          (G.obj (F.obj X) ◁ (laxMonoidalTensorList G ((Y :: rest).map F.obj) ≫
            G.map (laxMonoidalTensorList F (Y :: rest)))) ≫
            Functor.LaxMonoidal.μ (F ⋙ G) X (tensorList (Y :: rest)) =
          ((G.obj (F.obj X) ◁ laxMonoidalTensorList G ((Y :: rest).map F.obj)) ≫
            Functor.LaxMonoidal.μ G (F.obj X) (tensorList ((Y :: rest).map F.obj))) ≫
            G.map ((F.obj X ◁ laxMonoidalTensorList F (Y :: rest)) ≫
              Functor.LaxMonoidal.μ F X (tensorList (Y :: rest))) := by
        rw [Functor.LaxMonoidal.comp_μ, G.map_comp, whiskerLeft_comp, Category.assoc,
          Category.assoc]
        congr 1
        rw [← Category.assoc (G.obj (F.obj X) ◁ G.map _),
          Functor.LaxMonoidal.μ_natural_right G (F.obj X) (laxMonoidalTensorList F (Y :: rest)),
          Category.assoc]
      simp only [laxMonoidalTensorList_cons_cons, tensorList_cons_cons]; exact h1.trans h2.heq

/-- `OfMonoidal.mapFunctor` preserves functor composition. -/
theorem mapFunctor_comp
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] [MonoidalCategory.{v₃} E]
    (F : C ⥤ D) (G : D ⥤ E) [F.LaxMonoidal] [G.LaxMonoidal] :
    mapFunctor (F ⋙ G) = (mapFunctor F).comp (mapFunctor G) := by
  refine PlanarMultifunctor.ext (fun _ ↦ rfl) fun {xs Y} θ ↦ ?_
  change (mapFunctor (F ⋙ G)).map θ ≍
    ((List.map_map (l := xs) (g := (mapFunctor G).obj) (f := (mapFunctor F).obj)).symm ▸
      (mapFunctor G).map ((mapFunctor F).map θ))
  rw [mapFunctor_map, mapFunctor_map, mapFunctor_map, ← Category.assoc]
  have hcomp := (laxMonoidalOfMonoidal_heq (F ⋙ G) xs).trans
    (laxMonoidalTensorList_comp F G (toList xs))
  have hmapF :
      laxMonoidalOfMonoidal F xs ≫ F.map θ ≍ laxMonoidalTensorList F (toList xs) ≫ F.map θ :=
    comp_heq_of_heq (congrArg tensorList (toList_map_of F.obj xs)) rfl rfl
      _ _ (laxMonoidalOfMonoidal_heq F xs) (F.map θ) (F.map θ) .rfl
  have hGmapF : G.map (laxMonoidalOfMonoidal F xs ≫ F.map θ) ≍
      G.map (laxMonoidalTensorList F (toList xs)) ≫ G.map (F.map θ) := by
    rw [← G.map_comp]
    exact map_heq_of_heq G (congrArg tensorList (toList_map_of F.obj xs)) rfl _ _ hmapF
  have hG_l := (laxMonoidalOfMonoidal_heq G (xs.map (mapFunctor F).obj)).trans
    ((fun (l : List D) (hl : l = (toList xs).map F.obj) ↦ (by subst hl; rfl :
        laxMonoidalTensorList G l ≍ laxMonoidalTensorList G ((toList xs).map F.obj)))
      _ (toList_map_of F.obj xs))
  have hG := comp_heq_of_heq
    (congrArg tensorList ((toList_map_of G.obj (xs.map (mapFunctor F).obj)).trans
      (congrArg (List.map G.obj) (toList_map_of F.obj xs))))
    (congrArg G.obj (congrArg tensorList (toList_map_of F.obj xs))) rfl _ _ hG_l _ _ hGmapF
  have hLHS := comp_heq_of_heq
    (congrArg tensorList ((toList_map_of (F ⋙ G).obj xs).trans
      (List.map_map (l := toList xs) (g := G.obj) (f := F.obj)).symm))
    rfl rfl _ _ hcomp ((F ⋙ G).map θ) (G.map (F.map θ)) .rfl
  have hcast :
      ((List.map_map (l := xs) (g := (mapFunctor G).obj) (f := (mapFunctor F).obj)).symm ▸
        ((mapFunctor G).map ((mapFunctor F).map θ))) ≍
      (mapFunctor G).map ((mapFunctor F).map θ) :=
    (fun (u₁ u₂ : List (OfMonoidal E)) (hu : u₁ = u₂)
        (a : PlanarMulticategory.Hom u₁ ((mapFunctor G).obj ((mapFunctor F).obj Y))) ↦
      (by subst hu; rfl :
        (hu ▸ a : PlanarMulticategory.Hom u₂
          ((mapFunctor G).obj ((mapFunctor F).obj Y))) ≍ a)) _ _ _ _
  have hG_rhs :
      laxMonoidalOfMonoidal G (xs.map (mapFunctor F).obj) ≫
        G.map (laxMonoidalOfMonoidal F xs ≫ F.map θ) =
      (mapFunctor G).map ((mapFunctor F).map θ) := by
    rw [mapFunctor_map (F := G), mapFunctor_map (F := F)]
    dsimp only [laxMonoidalOfMonoidal]; rw [Category.assoc]; congr 3; exact Category.assoc _ _ _
  exact hLHS.trans ((Category.assoc _ _ _).heq.trans (hG.symm.trans (hG_rhs.heq.trans hcast.symm)))

end LaxMonoidalFunctor

end OfMonoidal

end CategoryTheory
