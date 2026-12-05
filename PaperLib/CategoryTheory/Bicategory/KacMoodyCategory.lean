/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Bicategory.KacMoodyExpr
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# The Presented Type-A Kac--Moody 2-Category

Over a commutative ring `R`, a Type-A shift quiver `Q : TypeAQuiver.ShiftQuiver I`, and an
abstract weight realization `W : TypeAQuiver.WeightRealization Q`, this module constructs the
**Type-A Kac--Moody 2-category** `CategoryTheory.KacMoody.KacMoodyTwoCat R Q W` as the quotient of
formal 2-cell expressions `TwoExpr R Q W` by the defining congruence `TwoRel R Q W`:

* **0-cells**: weights `μ : W.Weight`, wrapped as `KacMoodyTwoCat.of μ`;
* **1-morphisms**: paths `OneMor W a b` of oriented colored strands, with strict horizontal
  composition given by list concatenation (`f ≫ g` in Mathlib's `Bicategory`, corresponding to
  placing `g` to the left of `f` in string diagrams);
* **2-morphisms**: quotient classes `Quot (@TwoRel R _ I Q W a b f g)` endowed with strict
  `R`-linear 2-category structure (`Bicategory`, `Bicategory.Strict`, `Preadditive`, `Linear R`,
  `BicategoryPreadditive`, and `BicategoryLinear R`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `CategoryTheory.KacMoody.KacMoodyTwoCat`: the 0-cell carrier of the presented Type-A
  Kac--Moody 2-category, together with its strict `R`-linear bicategory instances
  (`instBicategory`, `instBicategoryStrict`, `instPreadditive`, `instLinear`,
  `instBicategoryPreadditive`, `instBicategoryLinear`).
* `CategoryTheory.KacMoody.KacMoodyTwoCat.homMk`, `homLift`, `hom_ind`, `hom_ind₂`: quotient
  projection, lifting, and induction principles for 2-morphisms.
* `CategoryTheory.KacMoody.KacMoodyTwoCat.E`, `F`, `dot`, `dotPow`, `crossing`, `crossingBack`,
  `rightCup`, `rightCap`, `rightCrossing`, `rightCrossingDiag`, `leftCrossing`, `leftCrossingDiag`,
  `invCup`, `invCap`, `downDot`, `braidLeft`, `braidRight`: generating and derived 1-morphisms
  and 2-morphisms.

## Main results

* `CategoryTheory.KacMoody.KacMoodyTwoCat.km1_left_eq`, `km1_right_eq`, `km1_left_ne`,
  `km1_right_ne`, `km2_cases`, `km3_cases`: defining KLR dot-slide, five-case quadratic, and
  four-case braid relations.
* `CategoryTheory.KacMoody.KacMoodyTwoCat.right_zigzag_E`, `right_zigzag_F`,
  `rightCrossingIso`, `isIso_rightCrossing_of_ne`, `inv_neg_FE`, `inv_neg_EF`,
  `inv_neg_cross_cap`, `inv_neg_cup_cross`, `inv_neg_cup_cap`, `inv_pos_EF`, `inv_pos_FE`,
  `inv_pos_cross_cap`, `inv_pos_cup_cross`, `inv_pos_cup_cap`: right adjunction zigzags,
  mixed-color crossing invertibility, and weight-dependent `sl₂` inversion relations.
* `CategoryTheory.KacMoody.KacMoodyTwoCat.nonempty_aInfty`,
  `of_zero_ne_of_fundamentalWeight_aInfty`: non-vacuity witnesses on the Type-`A_∞` quiver.

## References

* M. Khovanov and A. D. Lauda, *A diagrammatic approach to categorification of quantum
  groups III*, `arXiv:0807.3250` (`doi:10.48550/arxiv.0807.3250`).
* M. Khovanov and A. D. Lauda, *A categorification of quantum sl(2)*, Adv. Math. **225** (2010),
  3236–3280, `doi:10.1016/j.aim.2010.06.003`.
* R. Rouquier, *2-Kac-Moody algebras*, `arXiv:0812.5023` (`doi:10.48550/arxiv.0812.5023`).
* J. Brundan, *On the definition of Kac–Moody 2-category*, Math. Ann. **364** (2016), 353–372,
  `doi:10.1007/s00208-015-1207-y`.
* N. Johnson and D. Yau, *2-Dimensional Categories*, Oxford University Press, 2021,
  `doi:10.1093/oso/9780198871378.001.0001`, ISBN `978-0-19-887137-8`.

## Tags

Kac--Moody 2-category, categorification, KLR algebra, strict 2-category
-/

public section

namespace CategoryTheory.KacMoody

open CategoryTheory CategoryTheory.Bicategory TypeAQuiver

universe r u w

/-! ### 1. The Strict `R`-Linear 2-Category `KacMoodyTwoCat R Q W` -/

/-- Objects (0-cells) of the Type-A Kac--Moody 2-category `KacMoodyTwoCat R Q W`, wrapping a weight
`weight : W.Weight`. -/
@[ext]
structure KacMoodyTwoCat (R : Type r) [CommRing R] {I : Type u} (Q : ShiftQuiver I)
    (W : WeightRealization.{u, w} Q) : Type w where of ::
  /-- The underlying weight of the 0-cell. -/
  weight : W.Weight

namespace KacMoodyTwoCat

variable {R : Type r} [CommRing R] {I : Type u} {Q : ShiftQuiver I}
  {W : WeightRealization.{u, w} Q}

@[simp] theorem weight_of (μ : W.Weight) : (of μ : KacMoodyTwoCat R Q W).weight = μ := rfl

@[simp] theorem of_weight (X : KacMoodyTwoCat R Q W) : of X.weight = X := rfl

/-- 1-morphism `CategoryStruct` on `KacMoodyTwoCat R Q W`. -/
instance instCategoryStruct : CategoryStruct.{u} (KacMoodyTwoCat R Q W) where
  Hom X Y := OneMor W X.weight Y.weight
  id X := OneMor.id X.weight
  comp f g := OneMor.comp f g

/-- Hom-category structure (vertical composition of 2-morphisms) on `KacMoodyTwoCat R Q W`. -/
instance instHomCategory (X Y : KacMoodyTwoCat R Q W) :
    Category.{max r u w} (X ⟶ Y) where
  Hom f g := Quot (@TwoRel R _ I Q W X.weight Y.weight f g)
  id f := Quot.mk _ (.id f)
  comp η θ :=
    Quot.lift₂ (fun η' θ' ↦ Quot.mk _ (.comp η' θ'))
      (fun η' _ _ h ↦ Quot.sound (.comp_right η' h))
      (fun _ _ θ' h ↦ Quot.sound (.comp_left θ' h)) η θ
  id_comp η := by
    induction η using Quot.ind with | _ η' => exact Quot.sound (.id_comp η')
  comp_id η := by
    induction η using Quot.ind with | _ η' => exact Quot.sound (.comp_id η')
  assoc η θ ι := by
    induction η using Quot.ind with | _ η' =>
    induction θ using Quot.ind with | _ θ' =>
    induction ι using Quot.ind with | _ ι' =>
    exact Quot.sound (.comp_assoc η' θ' ι')

/-- Preadditive structure on every hom-category `X ⟶ Y` of `KacMoodyTwoCat R Q W`. -/
instance instPreadditive (X Y : KacMoodyTwoCat R Q W) : Preadditive (X ⟶ Y) where
  homGroup f g :=
    let addQ : (f ⟶ g) → (f ⟶ g) → (f ⟶ g) :=
      Quot.lift₂ (fun η' θ' ↦ Quot.mk _ (.add η' θ'))
        (fun η' _ _ h ↦ Quot.sound (.add_right η' h))
        (fun _ _ θ' h ↦ Quot.sound (.add_left θ' h))
    let zeroQ : f ⟶ g := Quot.mk _ (.zero f g)
    let negQ : (f ⟶ g) → (f ⟶ g) :=
      Quot.lift (fun η' ↦ Quot.mk _ (.neg η')) (fun _ _ h ↦ Quot.sound (.neg_congr h))
    { add := addQ
      zero := zeroQ
      neg := negQ
      sub := fun η θ ↦ addQ η (negQ θ)
      nsmul := @nsmulRec _ ⟨zeroQ⟩ ⟨addQ⟩
      zsmul := @zsmulRec _ ⟨zeroQ⟩ ⟨addQ⟩ ⟨negQ⟩ (@nsmulRec _ ⟨zeroQ⟩ ⟨addQ⟩)
      add_assoc := fun η θ ι ↦ by
        induction η using Quot.ind with | _ η' =>
        induction θ using Quot.ind with | _ θ' =>
        induction ι using Quot.ind with | _ ι' =>
        exact Quot.sound (.add_assoc η' θ' ι')
      zero_add := fun η ↦ by
        induction η using Quot.ind with | _ η' => exact Quot.sound (.zero_add η')
      add_zero := fun η ↦ by
        induction η using Quot.ind with | _ η' =>
        exact (Quot.sound (.add_comm η' (.zero f g))).trans (Quot.sound (.zero_add η'))
      add_comm := fun η θ ↦ by
        induction η using Quot.ind with | _ η' =>
        induction θ using Quot.ind with | _ θ' =>
        exact Quot.sound (.add_comm η' θ')
      neg_add_cancel := fun η ↦ by
        induction η using Quot.ind with | _ η' => exact Quot.sound (.neg_add_cancel η') }
  add_comp _ _ _ η θ ι := by
    induction η using Quot.ind with | _ η' =>
    induction θ using Quot.ind with | _ θ' =>
    induction ι using Quot.ind with | _ ι' =>
    exact Quot.sound (.add_comp η' θ' ι')
  comp_add _ _ _ η θ ι := by
    induction η using Quot.ind with | _ η' =>
    induction θ using Quot.ind with | _ θ' =>
    induction ι using Quot.ind with | _ ι' =>
    exact Quot.sound (.comp_add η' θ' ι')

/-- `R`-linear structure on every hom-category `X ⟶ Y` of `KacMoodyTwoCat R Q W`. -/
instance instLinear (X Y : KacMoodyTwoCat R Q W) : CategoryTheory.Linear R (X ⟶ Y) where
  homModule f g :=
    { smul := fun s ↦ Quot.lift (fun η' ↦ Quot.mk _ (.smul s η'))
        (fun _ _ h ↦ Quot.sound (.smul_congr s h))
      one_smul := fun η ↦ by
        induction η using Quot.ind with | _ η' => exact Quot.sound (.one_smul η')
      mul_smul := fun s t η ↦ by
        induction η using Quot.ind with | _ η' => exact Quot.sound (.mul_smul s t η')
      smul_zero := fun s ↦ Quot.sound (.smul_zero s)
      smul_add := fun s η θ ↦ by
        induction η using Quot.ind with | _ η' =>
        induction θ using Quot.ind with | _ θ' =>
        exact Quot.sound (.smul_add s η' θ')
      add_smul := fun s t η ↦ by
        induction η using Quot.ind with | _ η' => exact Quot.sound (.add_smul s t η')
      zero_smul := fun η ↦ by
        induction η using Quot.ind with | _ η' => exact Quot.sound (.zero_smul η') }
  smul_comp _ _ _ s η θ := by
    induction η using Quot.ind with | _ η' =>
    induction θ using Quot.ind with | _ θ' =>
    exact Quot.sound (.smul_comp s η' θ')
  comp_smul _ _ _ η s θ := by
    induction η using Quot.ind with | _ η' =>
    induction θ using Quot.ind with | _ θ' =>
    exact Quot.sound (.comp_smul η' s θ')

/-- Quotient projection sending a formal 2-cell expression to a 2-morphism in
`KacMoodyTwoCat R Q W`. -/
def homMk {a b : W.Weight} {f g : (of a : KacMoodyTwoCat R Q W) ⟶ of b}
    (η : TwoExpr R Q W f g) : f ⟶ g :=
  Quot.mk _ η

/-- Unfolding lemma for `homMk`. -/
theorem homMk_def {a b : W.Weight} {f g : (of a : KacMoodyTwoCat R Q W) ⟶ of b}
    (η : TwoExpr R Q W f g) : homMk η = Quot.mk _ η := by rfl

/-- Two formal expressions related by `TwoRel` represent equal 2-morphisms. -/
theorem homMk_sound {a b : W.Weight} {f g : (of a : KacMoodyTwoCat R Q W) ⟶ of b}
    {η θ : TwoExpr R Q W f g} (h : TwoRel R Q W η θ) : homMk η = homMk θ :=
  Quot.sound h

@[simp] theorem homMk_id {a b : W.Weight} (f : (of a : KacMoodyTwoCat R Q W) ⟶ of b) :
    homMk (.id f : TwoExpr R Q W f f) = 𝟙 f := by rfl

@[simp] theorem homMk_comp {a b : W.Weight} {f g h : (of a : KacMoodyTwoCat R Q W) ⟶ of b}
    (η : TwoExpr R Q W f g) (θ : TwoExpr R Q W g h) :
    homMk (.comp η θ) = homMk η ≫ homMk θ := by rfl

@[simp] theorem homMk_zero {a b : W.Weight} (f g : (of a : KacMoodyTwoCat R Q W) ⟶ of b) :
    homMk (.zero f g : TwoExpr R Q W f g) = 0 := by rfl

@[simp] theorem homMk_add {a b : W.Weight} {f g : (of a : KacMoodyTwoCat R Q W) ⟶ of b}
    (η θ : TwoExpr R Q W f g) :
    homMk (.add η θ) = homMk η + homMk θ := by rfl

@[simp] theorem homMk_neg {a b : W.Weight} {f g : (of a : KacMoodyTwoCat R Q W) ⟶ of b}
    (η : TwoExpr R Q W f g) : homMk (.neg η) = -homMk η := by rfl

/-- `homMk` converts `.add η (.neg θ)` to subtraction `homMk η - homMk θ`. -/
theorem homMk_sub {a b : W.Weight} {f g : (of a : KacMoodyTwoCat R Q W) ⟶ of b}
    (η θ : TwoExpr R Q W f g) :
    homMk (.add η (.neg θ)) = homMk η - homMk θ := by
  rw [homMk_add, homMk_neg, sub_eq_add_neg]

@[simp] theorem homMk_smul {a b : W.Weight} {f g : (of a : KacMoodyTwoCat R Q W) ⟶ of b}
    (s : R) (η : TwoExpr R Q W f g) : homMk (.smul s η) = s • homMk η := by rfl

@[simp] theorem homMk_finSum {a b : W.Weight} {f g : (of a : KacMoodyTwoCat R Q W) ⟶ of b}
    (n : ℕ) (F : Fin n → TwoExpr R Q W f g) :
    homMk (TwoExpr.finSum n F) = ∑ r : Fin n, homMk (F r) := by
  induction n with
  | zero => simp
  | succ n ih => rw [TwoExpr.finSum_succ, homMk_add, ih, Fin.sum_univ_castSucc]

/-- Lift a relation-respecting map on formal 2-cell expressions to 2-morphisms in
`KacMoodyTwoCat R Q W`. -/
def homLift {α : Sort*} {X Y : KacMoodyTwoCat R Q W} {f g : X ⟶ Y}
    (F : TwoExpr R Q W f g → α)
    (hF : ∀ η₁ η₂, TwoRel R Q W η₁ η₂ → F η₁ = F η₂) : (f ⟶ g) → α :=
  Quot.lift F hF

/-- Unfolding lemma for `homLift`. -/
theorem homLift_def {α : Sort*} {X Y : KacMoodyTwoCat R Q W} {f g : X ⟶ Y}
    (F : TwoExpr R Q W f g → α)
    (hF : ∀ η₁ η₂, TwoRel R Q W η₁ η₂ → F η₁ = F η₂) :
    homLift F hF = Quot.lift F hF := by rfl

/-- Evaluating `homLift` on `homMk e` returns `F e`. -/
@[simp]
theorem homLift_homMk {α : Sort*} {a b : W.Weight}
    {f g : (of a : KacMoodyTwoCat R Q W) ⟶ of b}
    (F : TwoExpr R Q W f g → α)
    (hF : ∀ η₁ η₂, TwoRel R Q W η₁ η₂ → F η₁ = F η₂)
    (e : TwoExpr R Q W f g) :
    homLift (X := of a) (Y := of b) F hF (homMk e) = F e := by rfl

/-- Induction principle for 2-morphisms in `KacMoodyTwoCat R Q W`. -/
theorem hom_ind {X Y : KacMoodyTwoCat R Q W} {f g : X ⟶ Y} {motive : (f ⟶ g) → Prop}
    (h : ∀ e : TwoExpr R Q W f g, motive (homMk (a := X.weight) (b := Y.weight) e))
    (η : f ⟶ g) : motive η :=
  Quot.ind h η

/-- Binary induction principle for pairs of 2-morphisms in `KacMoodyTwoCat R Q W`. -/
theorem hom_ind₂ {X₁ Y₁ X₂ Y₂ : KacMoodyTwoCat R Q W} {f₁ g₁ : X₁ ⟶ Y₁} {f₂ g₂ : X₂ ⟶ Y₂}
    {motive : (f₁ ⟶ g₁) → (f₂ ⟶ g₂) → Prop}
    (h : ∀ (e₁ : TwoExpr R Q W f₁ g₁) (e₂ : TwoExpr R Q W f₂ g₂),
      motive (homMk (a := X₁.weight) (b := Y₁.weight) e₁)
        (homMk (a := X₂.weight) (b := Y₂.weight) e₂))
    (η₁ : f₁ ⟶ g₁) (η₂ : f₂ ⟶ g₂) : motive η₁ η₂ := by
  induction η₁ using Quot.ind with | _ e₁ =>
  induction η₂ using Quot.ind with | _ e₂ =>
  exact h e₁ e₂

private theorem homMk_cast {a b : W.Weight} {f g f' g' : (of a : KacMoodyTwoCat R Q W) ⟶ of b}
    (hf : f = f') (hg : g = g') (η : TwoExpr R Q W f g) :
    homMk (η.cast hf hg) = eqToHom hf.symm ≫ homMk η ≫ eqToHom hg := by
  subst hf hg; simp

/-- Left whiskering on quotient 2-morphisms in `KacMoodyTwoCat R Q W`. -/
@[expose] def whiskerLeftQ {X Y Z : KacMoodyTwoCat R Q W} (f : X ⟶ Y) {g h : Y ⟶ Z} (η : g ⟶ h) :
    f ≫ g ⟶ f ≫ h :=
  Quot.lift (fun η' ↦ Quot.mk _ (.whiskerLeft f η'))
    (fun _ _ hrel ↦ Quot.sound (.whiskerLeft_congr f hrel)) η

/-- Right whiskering on quotient 2-morphisms in `KacMoodyTwoCat R Q W`. -/
@[expose] def whiskerRightQ {X Y Z : KacMoodyTwoCat R Q W} {f g : X ⟶ Y} (η : f ⟶ g) (h : Y ⟶ Z) :
    f ≫ h ⟶ g ≫ h :=
  Quot.lift (fun η' ↦ Quot.mk _ (.whiskerRight η' h))
    (fun _ _ hrel ↦ Quot.sound (.whiskerRight_congr h hrel)) η

private theorem whiskerLeftQ_eqToHom {X Y Z : KacMoodyTwoCat R Q W} (f : X ⟶ Y)
    {g h : Y ⟶ Z} (heq : g = h) :
    whiskerLeftQ f (eqToHom heq) = eqToHom (congrArg (f ≫ ·) heq) := by
  subst heq; exact Quot.sound (.whiskerLeft_id f g)

private theorem eqToHom_whiskerRightQ {X Y Z : KacMoodyTwoCat R Q W} {f g : X ⟶ Y}
    (heq : f = g) (h : Y ⟶ Z) :
    whiskerRightQ (eqToHom heq) h = eqToHom (congrArg (· ≫ h) heq) := by
  subst heq; exact Quot.sound (.id_whiskerRight f h)

/-- Bicategory structure on `KacMoodyTwoCat R Q W`. -/
instance instBicategory : Bicategory.{max r u w, u} (KacMoodyTwoCat R Q W) where
  homCategory := instHomCategory
  whiskerLeft f _ _ η := whiskerLeftQ f η
  whiskerRight η h := whiskerRightQ η h
  associator f g h := eqToIso (OneMor.assoc f g h)
  leftUnitor f := eqToIso (OneMor.id_comp f)
  rightUnitor f := eqToIso (OneMor.comp_id f)
  whiskerLeft_id f g := Quot.sound (.whiskerLeft_id f g)
  whiskerLeft_comp f _ _ _ η θ := by
    induction η using Quot.ind with | _ η' =>
    induction θ using Quot.ind with | _ θ' =>
    exact Quot.sound (.whiskerLeft_comp f η' θ')
  id_whiskerLeft η := by
    induction η using Quot.ind with | _ η' =>
    change homMk (.whiskerLeft (OneMor.id _) η') = _
    rw [homMk_sound (.id_whiskerLeft η'), homMk_cast]; rfl
  comp_whiskerLeft f g _ _ η := by
    induction η using Quot.ind with | _ η' =>
    change homMk (.whiskerLeft (f.comp g) η') = _
    rw [homMk_sound (.comp_whiskerLeft f g η'), homMk_cast]; rfl
  id_whiskerRight f g := Quot.sound (.id_whiskerRight f g)
  comp_whiskerRight η θ k := by
    induction η using Quot.ind with | _ η' =>
    induction θ using Quot.ind with | _ θ' =>
    exact Quot.sound (.comp_whiskerRight η' θ' k)
  whiskerRight_id η := by
    induction η using Quot.ind with | _ η' =>
    change homMk (.whiskerRight η' (OneMor.id _)) = _
    rw [homMk_sound (.whiskerRight_id η'), homMk_cast]; rfl
  whiskerRight_comp η g h := by
    induction η using Quot.ind with | _ η' =>
    change homMk (.whiskerRight η' (g.comp h)) = _
    rw [homMk_sound (.whiskerRight_comp η' g h), homMk_cast]; rfl
  whisker_assoc f _ _ η h := by
    induction η using Quot.ind with | _ η' =>
    change homMk (.whiskerRight (.whiskerLeft f η') h) = _
    rw [homMk_sound (.whisker_assoc f η' h), homMk_cast]; rfl
  whisker_exchange η θ := by
    induction η using Quot.ind with | _ η' =>
    induction θ using Quot.ind with | _ θ' =>
    exact Quot.sound (.whisker_exchange η' θ')
  pentagon f g h k := by
    simp only [eqToIso.hom, eqToHom_whiskerRightQ, whiskerLeftQ_eqToHom, eqToHom_trans]
  triangle f g := by
    simp only [eqToIso.hom, eqToHom_whiskerRightQ, whiskerLeftQ_eqToHom, eqToHom_trans]

/-- `KacMoodyTwoCat R Q W` is a strict 2-category (`Bicategory.Strict`). -/
instance instBicategoryStrict : Bicategory.Strict (KacMoodyTwoCat R Q W) where
  id_comp f := OneMor.id_comp f
  comp_id f := OneMor.comp_id f
  assoc f g h := OneMor.assoc f g h
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

@[simp] theorem homMk_whiskerLeft {a b c : W.Weight}
    (f : (of a : KacMoodyTwoCat R Q W) ⟶ of b)
    {g h : (of b : KacMoodyTwoCat R Q W) ⟶ of c} (η : TwoExpr R Q W g h) :
    homMk (.whiskerLeft f η) = f ◁ homMk η := by rfl

@[simp] theorem homMk_whiskerRight {a b c : W.Weight}
    {f g : (of a : KacMoodyTwoCat R Q W) ⟶ of b} (η : TwoExpr R Q W f g)
    (h : (of b : KacMoodyTwoCat R Q W) ⟶ of c) :
    homMk (.whiskerRight η h) = homMk η ▷ h := by rfl

/-- Unfolding lemma identifying `whiskerLeftQ` with bicategorical left whiskering. -/
theorem whiskerLeftQ_def {X Y Z : KacMoodyTwoCat R Q W} (f : X ⟶ Y) {g h : Y ⟶ Z} (η : g ⟶ h) :
    whiskerLeftQ f η = f ◁ η := rfl

/-- Unfolding lemma identifying `whiskerRightQ` with bicategorical right whiskering. -/
theorem whiskerRightQ_def {X Y Z : KacMoodyTwoCat R Q W} {f g : X ⟶ Y} (η : f ⟶ g) (h : Y ⟶ Z) :
    whiskerRightQ η h = η ▷ h := rfl

/-- Preadditive whiskering structure on `KacMoodyTwoCat R Q W`. -/
instance instBicategoryPreadditive : BicategoryPreadditive (KacMoodyTwoCat R Q W) where
  whiskerLeft_zero f g h := by
    have h0 : (0 : g ⟶ h) = (0 : R) • (0 : g ⟶ h) := by simp
    rw [h0]
    exact (Quot.sound (.whiskerLeft_smul f 0 (.zero g h))).trans (Quot.sound (.zero_smul _))
  zero_whiskerRight f g h := by
    have h0 : (0 : f ⟶ g) = (0 : R) • (0 : f ⟶ g) := by simp
    rw [h0]
    exact (Quot.sound (.smul_whiskerRight 0 (.zero f g) h)).trans (Quot.sound (.zero_smul _))
  whiskerLeft_add f _ _ η θ := by
    induction η using Quot.ind with | _ η' =>
    induction θ using Quot.ind with | _ θ' =>
    exact Quot.sound (.whiskerLeft_add f η' θ')
  add_whiskerRight η θ h := by
    induction η using Quot.ind with | _ η' =>
    induction θ using Quot.ind with | _ θ' =>
    exact Quot.sound (.add_whiskerRight η' θ' h)

/-- `R`-linear whiskering structure on `KacMoodyTwoCat R Q W`. -/
instance instBicategoryLinear : BicategoryLinear R (KacMoodyTwoCat R Q W) where
  whiskerLeft_smul f _ _ s η := by
    induction η using Quot.ind with | _ η' => exact Quot.sound (.whiskerLeft_smul f s η')
  smul_whiskerRight s η h := by
    induction η using Quot.ind with | _ η' => exact Quot.sound (.smul_whiskerRight s η' h)

/-! ### 2. Generating 1-Morphisms and 2-Morphisms -/

/-- Generating upward 1-morphism `E_i 1_μ : of μ ⟶ of (W.addRoot μ i)`. -/
abbrev E (i : I) (μ : W.Weight) :
    (of μ : KacMoodyTwoCat R Q W) ⟶ of (W.addRoot μ i) := OneMor.up i μ

/-- Generating downward 1-morphism `F_i 1_μ : of μ ⟶ of (W.subRoot μ i)`. -/
abbrev F (i : I) (μ : W.Weight) :
    (of μ : KacMoodyTwoCat R Q W) ⟶ of (W.subRoot μ i) := OneMor.down i μ

/-- Upward 1-morphism `E_i 1_{μ - α_i} : of (W.subRoot μ i) ⟶ of μ`. -/
abbrev E' (i : I) (μ : W.Weight) :
    (of (W.subRoot μ i) : KacMoodyTwoCat R Q W) ⟶ of μ := OneMor.upTo i μ

/-- Downward 1-morphism `F_i 1_{μ + α_i} : of (W.addRoot μ i) ⟶ of μ`. -/
abbrev F' (i : I) (μ : W.Weight) :
    (of (W.addRoot μ i) : KacMoodyTwoCat R Q W) ⟶ of μ := OneMor.downTo i μ

/-- Composite 1-morphism `E_j E_i 1_μ`. -/
abbrev EE (j i : I) (μ : W.Weight) :
    (of μ : KacMoodyTwoCat R Q W) ⟶ of (W.addRoot (W.addRoot μ i) j) := OneMor.upUp j i μ

/-- Swapped composite 1-morphism `E_i E_j 1_μ`. -/
abbrev EE' (j i : I) (μ : W.Weight) :
    (of μ : KacMoodyTwoCat R Q W) ⟶ of (W.addRoot (W.addRoot μ i) j) := OneMor.upUpSwap j i μ

/-- Composite endomorphism `E_i F_i 1_μ : of μ ⟶ of μ`. -/
abbrev EF (i : I) (μ : W.Weight) : (of μ : KacMoodyTwoCat R Q W) ⟶ of μ := OneMor.EF i μ

/-- Composite endomorphism `F_i E_i 1_μ : of μ ⟶ of μ`. -/
abbrev FE (i : I) (μ : W.Weight) : (of μ : KacMoodyTwoCat R Q W) ⟶ of μ := OneMor.FE i μ

/-- Composite 1-morphism `E_i F_j 1_μ`. -/
abbrev EFne (i j : I) (μ : W.Weight) :
    (of μ : KacMoodyTwoCat R Q W) ⟶ of (W.addRoot (W.subRoot μ j) i) := OneMor.downUp i j μ

/-- Composite 1-morphism `F_j E_i 1_μ`. -/
abbrev FEne (j i : I) (μ : W.Weight) :
    (of μ : KacMoodyTwoCat R Q W) ⟶ of (W.addRoot (W.subRoot μ j) i) := OneMor.upDown j i μ

/-- Triple composite 1-morphism `E_k E_j E_i 1_μ`. -/
abbrev E3 (k j i : I) (μ : W.Weight) :
    (of μ : KacMoodyTwoCat R Q W) ⟶ of (W.addRoot (W.addRoot (W.addRoot μ i) j) k) :=
  OneMor.up3 k j i μ

/-- Reversed triple composite 1-morphism `E_i E_j E_k 1_μ`. -/
abbrev E3Rev (k j i : I) (μ : W.Weight) :
    (of μ : KacMoodyTwoCat R Q W) ⟶ of (W.addRoot (W.addRoot (W.addRoot μ i) j) k) :=
  OneMor.up3Rev k j i μ

/-- The generating 1-morphism `E i μ` has a different underlying word from `1_μ`. -/
theorem E_word_ne_id (i : I) (μ : W.Weight) :
    OneMor.word (E (R := R) (Q := Q) (W := W) i μ) ≠
      OneMor.word (𝟙 (of μ : KacMoodyTwoCat R Q W)) := by
  change (OneMor.up (W := W) i μ).word ≠ (OneMor.id (W := W) μ).word
  simp

/-- The generating 1-morphisms `E i μ` and `F j μ` have distinct underlying words. -/
theorem E_word_ne_F_word (i j : I) (μ : W.Weight) :
    OneMor.word (E (R := R) (Q := Q) (W := W) i μ) ≠
      OneMor.word (F (R := R) (Q := Q) (W := W) j μ) := by
  change (OneMor.up (W := W) i μ).word ≠ (OneMor.down (W := W) j μ).word
  simp

/-- The upward dot 2-morphism `E_i 1_μ ⟶ E_i 1_μ`. -/
def dot (i : I) (μ : W.Weight) : (E i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ E i μ :=
  homMk (.gen (.dot i μ))

/-- Unfolding lemma for `dot`. -/
theorem dot_def (i : I) (μ : W.Weight) :
    (dot i μ : (E i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ E i μ) =
      homMk (.gen (.dot i μ)) := by rfl

/-- The `n`-th power of `dot i μ`. -/
abbrev dotPow (i : I) (μ : W.Weight) (n : ℕ) :
    (E i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ E i μ := dotPowOf (dot i μ) n

@[simp] theorem homMk_dotPow (i : I) (μ : W.Weight) (n : ℕ) :
    (homMk (TwoExpr.dotPow i μ n) :
      (E i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ E i μ) = dotPow i μ n := by
  induction n with
  | zero => rw [TwoExpr.dotPow_zero, homMk_id]; exact (dotPowOf_zero (dot i μ)).symm
  | succ n ih =>
    rw [TwoExpr.dotPow_succ, homMk_comp, ih, ← dot_def]
    exact (dotPowOf_succ (dot i μ) n).symm

/-- Additivity of dot powers: `dotPow i μ (m + n) = dotPow i μ m ≫ dotPow i μ n`. -/
theorem dotPow_add (i : I) (μ : W.Weight) (m n : ℕ) :
    (dotPow i μ (m + n) : (E i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ E i μ) =
      dotPow i μ m ≫ dotPow i μ n := dotPowOf_add (dot i μ) m n

/-- Upward dot on `E' i μ : of (W.subRoot μ i) ⟶ of μ`. -/
def dot' (i : I) (μ : W.Weight) :
    (E' i μ : (of (W.subRoot μ i) : KacMoodyTwoCat R Q W) ⟶ _) ⟶ E' i μ :=
  homMk (TwoExpr.dotTo i μ)

/-- Unfolding lemma for `dot'`. -/
theorem dot'_def (i : I) (μ : W.Weight) :
    (dot' i μ : (E' i μ : (of (W.subRoot μ i) : KacMoodyTwoCat R Q W) ⟶ _) ⟶ E' i μ) =
      homMk (TwoExpr.dotTo i μ) := by rfl

/-- The `n`-th power of `dot' i μ`. -/
abbrev dotPow' (i : I) (μ : W.Weight) (n : ℕ) :
    (E' i μ : (of (W.subRoot μ i) : KacMoodyTwoCat R Q W) ⟶ _) ⟶ E' i μ :=
  dotPowOf (dot' i μ) n

@[simp] theorem homMk_dotPowTo (i : I) (μ : W.Weight) (n : ℕ) :
    (homMk (TwoExpr.dotPowTo i μ n) :
      (E' i μ : (of (W.subRoot μ i) : KacMoodyTwoCat R Q W) ⟶ _) ⟶ E' i μ) =
        dotPow' i μ n := by
  induction n with
  | zero => rw [TwoExpr.dotPowTo_zero, homMk_id]; exact (dotPowOf_zero (dot' i μ)).symm
  | succ n ih =>
    rw [TwoExpr.dotPowTo_succ, homMk_comp, ih, ← dot'_def]
    exact (dotPowOf_succ (dot' i μ) n).symm

/-- The upward crossing 2-morphism `E_j E_i 1_μ ⟶ E_i E_j 1_μ`. -/
def crossing (j i : I) (μ : W.Weight) :
    (EE j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ EE' j i μ :=
  homMk (.gen (.crossing j i μ))

/-- Unfolding lemma for `crossing`. -/
theorem crossing_def (j i : I) (μ : W.Weight) :
    (crossing j i μ : (EE j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ EE' j i μ) =
      homMk (.gen (.crossing j i μ)) := by rfl

/-- Transported return crossing `E_i E_j 1_μ ⟶ E_j E_i 1_μ` matching `crossing j i μ`. -/
def crossingBack (j i : I) (μ : W.Weight) :
    (EE' j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ EE j i μ :=
  homMk ((TwoExpr.gen (.crossing i j μ)).castCod (W.addRoot_comm μ i j).symm)

/-- Unfolding lemma for `crossingBack`. -/
theorem crossingBack_def (j i : I) (μ : W.Weight) :
    (crossingBack j i μ : (EE' j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ EE j i μ) =
      homMk ((TwoExpr.gen (.crossing i j μ)).castCod (W.addRoot_comm μ i j).symm) := by rfl

/-- The rightward cup 2-morphism `1_μ ⟶ F_i E_i 1_μ`. -/
def rightCup (i : I) (μ : W.Weight) : (𝟙 (of μ : KacMoodyTwoCat R Q W)) ⟶ FE i μ :=
  homMk (.gen (.rightCup i μ))

/-- Unfolding lemma for `rightCup`. -/
theorem rightCup_def (i : I) (μ : W.Weight) :
    (rightCup i μ : (𝟙 (of μ : KacMoodyTwoCat R Q W)) ⟶ FE i μ) =
      homMk (.gen (.rightCup i μ)) := by rfl

/-- The rightward cap 2-morphism `E_i F_i 1_μ ⟶ 1_μ`. -/
def rightCap (i : I) (μ : W.Weight) : (EF i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ of μ) ⟶ 𝟙 (of μ) :=
  homMk (.gen (.rightCap i μ))

/-- Unfolding lemma for `rightCap`. -/
theorem rightCap_def (i : I) (μ : W.Weight) :
    (rightCap i μ : (EF i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ of μ) ⟶ 𝟙 (of μ)) =
      homMk (.gen (.rightCap i μ)) := by rfl

/-- The rightward sideways crossing `E_i F_j 1_μ ⟶ F_j E_i 1_μ`. -/
def rightCrossing (i j : I) (μ : W.Weight) :
    (EFne i j μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ FEne j i μ :=
  homMk (TwoExpr.rightCrossingExpr i j μ)

/-- Unfolding lemma for `rightCrossing`. -/
theorem rightCrossing_def (i j : I) (μ : W.Weight) :
    (rightCrossing i j μ : (EFne i j μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ FEne j i μ) =
      homMk (TwoExpr.rightCrossingExpr i j μ) := by rfl

/-- The diagonal rightward sideways crossing `E_i F_i 1_μ ⟶ F_i E_i 1_μ`. -/
def rightCrossingDiag (i : I) (μ : W.Weight) :
    (EF i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ of μ) ⟶ FE i μ :=
  homMk (TwoExpr.rightCrossingDiagExpr i μ)

/-- Unfolding lemma for `rightCrossingDiag`. -/
theorem rightCrossingDiag_def (i : I) (μ : W.Weight) :
    (rightCrossingDiag i μ : (EF i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ of μ) ⟶ FE i μ) =
      homMk (TwoExpr.rightCrossingDiagExpr i μ) := by rfl

/-- The off-diagonal inverse leftward crossing `F_j E_i 1_μ ⟶ E_i F_j 1_μ` (`j ≠ i`). -/
def leftCrossing (i j : I) (hne : j ≠ i) (μ : W.Weight) :
    (FEne j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ EFne i j μ :=
  homMk (.gen (.leftCrossing i j hne μ))

/-- Unfolding lemma for `leftCrossing`. -/
theorem leftCrossing_def (i j : I) (hne : j ≠ i) (μ : W.Weight) :
    (leftCrossing i j hne μ : (FEne j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ EFne i j μ) =
      homMk (.gen (.leftCrossing i j hne μ)) := by rfl

/-- The diagonal inverse leftward crossing `F_i E_i 1_μ ⟶ E_i F_i 1_μ`. -/
def leftCrossingDiag (i : I) (μ : W.Weight) :
    (FE i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ of μ) ⟶ EF i μ :=
  homMk (.gen (.leftCrossingDiag i μ))

/-- Unfolding lemma for `leftCrossingDiag`. -/
theorem leftCrossingDiag_def (i : I) (μ : W.Weight) :
    (leftCrossingDiag i μ : (FE i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ of μ) ⟶ EF i μ) =
      homMk (.gen (.leftCrossingDiag i μ)) := by rfl

/-- The `r`-th inversion-matrix cup `1_μ ⟶ E_i F_i 1_μ` when `0 ≤ W.pairing i μ`. -/
def invCup (i : I) (μ : W.Weight) (h : 0 ≤ W.pairing i μ) (r : Fin (W.pairing i μ).toNat) :
    (𝟙 (of μ : KacMoodyTwoCat R Q W)) ⟶ EF i μ :=
  homMk (.gen (.invCup i μ h r))

/-- Unfolding lemma for `invCup`. -/
theorem invCup_def (i : I) (μ : W.Weight) (h : 0 ≤ W.pairing i μ)
    (r : Fin (W.pairing i μ).toNat) :
    (invCup i μ h r : (𝟙 (of μ : KacMoodyTwoCat R Q W)) ⟶ EF i μ) =
      homMk (.gen (.invCup i μ h r)) := by rfl

/-- The `r`-th inversion-matrix cap `F_i E_i 1_μ ⟶ 1_μ` when `W.pairing i μ ≤ 0`. -/
def invCap (i : I) (μ : W.Weight) (h : W.pairing i μ ≤ 0) (r : Fin (-W.pairing i μ).toNat) :
    (FE i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ of μ) ⟶ 𝟙 (of μ) :=
  homMk (.gen (.invCap i μ h r))

/-- Unfolding lemma for `invCap`. -/
theorem invCap_def (i : I) (μ : W.Weight) (h : W.pairing i μ ≤ 0)
    (r : Fin (-W.pairing i μ).toNat) :
    (invCap i μ h r : (FE i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ of μ) ⟶ 𝟙 (of μ)) =
      homMk (.gen (.invCap i μ h r)) := by rfl

/-- The downward dot endomorphism `F_i 1_μ ⟶ F_i 1_μ`, defined as the right mate of `dot i`. -/
def downDot (i : I) (μ : W.Weight) :
    (F i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ F i μ :=
  (ρ_ (F i μ)).inv ≫ (F i μ ◁ rightCup i (W.subRoot μ i)) ≫
    (F i μ ◁ (dot i (W.subRoot μ i) ▷ F' i (W.subRoot μ i))) ≫
    eqToHom (OneMor.ext rfl) ≫ (rightCap i μ ▷ F i μ) ≫ (λ_ (F i μ)).hom

/-- Unfolding lemma for `downDot`. -/
theorem downDot_def (i : I) (μ : W.Weight) :
    (downDot i μ : (F i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ F i μ) =
      (ρ_ (F i μ)).inv ≫ (F i μ ◁ rightCup i (W.subRoot μ i)) ≫
        (F i μ ◁ (dot i (W.subRoot μ i) ▷ F' i (W.subRoot μ i))) ≫
        eqToHom (OneMor.ext rfl) ≫ (rightCap i μ ▷ F i μ) ≫ (λ_ (F i μ)).hom := by rfl

/-- First braid 2-morphism `E_k E_j E_i 1_μ ⟶ E_i E_j E_k 1_μ`. -/
def braidLeft (k j i : I) (μ : W.Weight) :
    (E3 k j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ E3Rev k j i μ :=
  homMk (TwoExpr.braidLeftExpr k j i μ)

/-- Unfolding lemma for `braidLeft`. -/
theorem braidLeft_def (k j i : I) (μ : W.Weight) :
    (braidLeft k j i μ : (E3 k j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ E3Rev k j i μ) =
      homMk (TwoExpr.braidLeftExpr k j i μ) := by rfl

/-- Second braid 2-morphism `E_k E_j E_i 1_μ ⟶ E_i E_j E_k 1_μ`. -/
def braidRight (k j i : I) (μ : W.Weight) :
    (E3 k j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ E3Rev k j i μ :=
  homMk (TwoExpr.braidRightExpr k j i μ)

/-- Unfolding lemma for `braidRight`. -/
theorem braidRight_def (k j i : I) (μ : W.Weight) :
    (braidRight k j i μ : (E3 k j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ E3Rev k j i μ) =
      homMk (TwoExpr.braidRightExpr k j i μ) := by rfl

/-! ### 3. Defining Relation Theorems -/

/-- `(KM1)` left dot-slide for equal colors: `x_L ≫ τ - τ ≫ x_R = 𝟙`. -/
theorem km1_left_eq (i : I) (μ : W.Weight) :
    ((E i μ ◁ dot i (W.addRoot μ i)) ≫ crossing i i μ -
      crossing i i μ ≫ (dot i μ ▷ E i (W.addRoot μ i)) :
      (EE i i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ EE i i μ) = 𝟙 (EE i i μ) :=
  sub_eq_iff_eq_add'.mpr (Quot.sound (.km1_left_eq i μ))

/-- `(KM1)` right dot-slide for equal colors: `τ ≫ x_L - x_R ≫ τ = 𝟙`. -/
theorem km1_right_eq (i : I) (μ : W.Weight) :
    (crossing i i μ ≫ (E i μ ◁ dot i (W.addRoot μ i)) -
      (dot i μ ▷ E i (W.addRoot μ i)) ≫ crossing i i μ :
      (EE i i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ EE i i μ) = 𝟙 (EE i i μ) :=
  sub_eq_iff_eq_add'.mpr (Quot.sound (.km1_right_eq i μ))

/-- `(KM1)` left dot-slide for distinct colors: `x_L ≫ τ = τ ≫ x_R`. -/
theorem km1_left_ne {i j : I} (hne : i ≠ j) (μ : W.Weight) :
    ((E i μ ◁ dot j (W.addRoot μ i)) ≫ crossing j i μ :
      (EE j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ EE' j i μ) =
      crossing j i μ ≫ (dot j μ ▷ OneMor.upSwap i j μ) :=
  Quot.sound (.km1_left_ne hne μ)

/-- `(KM1)` right dot-slide for distinct colors: `τ ≫ x_L = x_R ≫ τ`. -/
theorem km1_right_ne {i j : I} (hne : i ≠ j) (μ : W.Weight) :
    (crossing j i μ ≫ (E j μ ◁ homMk ((TwoExpr.gen (.dot i (W.addRoot μ j))).castCod
        (W.addRoot_comm μ i j).symm)) :
      (EE j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ EE' j i μ) =
      (dot i μ ▷ E j (W.addRoot μ i)) ≫ crossing j i μ :=
  Quot.sound (.km1_right_ne hne μ)

/-- `(KM2)` case 1 (`j = i`): `crossing i i μ ≫ crossing i i μ = 0`. -/
@[simp]
theorem km2_eq (i : I) (μ : W.Weight) :
    (crossing i i μ ≫ crossing i i μ :
      (EE i i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ EE i i μ) = 0 :=
  Quot.sound (.km2_eq i μ)

/-- `(KM2)` case 2 (`Q.prev j = i ∧ i ≠ Q.next j`): double crossing equals `x_R - x_L`. -/
theorem km2_prev {j i : I} (hprev : Q.prev j = i) (hnext : i ≠ Q.next j) (μ : W.Weight) :
    (crossing j i μ ≫ crossingBack j i μ :
      (EE j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ EE j i μ) =
      (dot i μ ▷ E j (W.addRoot μ i)) - (E i μ ◁ dot j (W.addRoot μ i)) :=
  Quot.sound (.km2_prev hprev hnext μ)

/-- `(KM2)` case 3 (`Q.prev j ≠ i ∧ i = Q.next j`): double crossing equals `x_L - x_R`. -/
theorem km2_next {j i : I} (hprev : Q.prev j ≠ i) (hnext : i = Q.next j) (μ : W.Weight) :
    (crossing j i μ ≫ crossingBack j i μ :
      (EE j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ EE j i μ) =
      (E i μ ◁ dot j (W.addRoot μ i)) - (dot i μ ▷ E j (W.addRoot μ i)) :=
  Quot.sound (.km2_next hprev hnext μ)

/-- `(KM2)` case 4 (`Q.prev j = i ∧ i = Q.next j`): double crossing equals
`2 • (x_L ≫ x_R) - x_L ≫ x_L - x_R ≫ x_R`. -/
theorem km2_both {j i : I} (hprev : Q.prev j = i) (hnext : i = Q.next j) (μ : W.Weight) :
    (crossing j i μ ≫ crossingBack j i μ :
      (EE j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ EE j i μ) =
      let xL : (EE j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ EE j i μ :=
        E i μ ◁ dot j (W.addRoot μ i)
      let xR : (EE j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ EE j i μ :=
        dot i μ ▷ E j (W.addRoot μ i)
      (2 : R) • (xL ≫ xR) - (xL ≫ xL) - (xR ≫ xR) :=
  Quot.sound (.km2_both hprev hnext μ)

/-- `(KM2)` case 5 (distinct non-adjacent vertices): double crossing equals `𝟙`. -/
theorem km2_other {j i : I} (hne : j ≠ i) (hprev : Q.prev j ≠ i) (hnext : i ≠ Q.next j)
    (μ : W.Weight) :
    (crossing j i μ ≫ crossingBack j i μ :
      (EE j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ EE j i μ) = 𝟙 (EE j i μ) :=
  Quot.sound (.km2_other hne hprev hnext μ)

/-- Unified five-case `(KM2)` KLR quadratic relation. -/
theorem km2_cases [DecidableEq I] (j i : I) (μ : W.Weight) :
    let xL : (EE j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ EE j i μ :=
      E i μ ◁ dot j (W.addRoot μ i)
    let xR : (EE j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ EE j i μ :=
      dot i μ ▷ E j (W.addRoot μ i)
    (crossing j i μ ≫ crossingBack j i μ :
      (EE j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ EE j i μ) =
      if j = i then 0
      else if Q.prev j = i ∧ i ≠ Q.next j then xR - xL
      else if Q.prev j ≠ i ∧ i = Q.next j then xL - xR
      else if Q.prev j = i ∧ i = Q.next j then (2 : R) • (xL ≫ xR) - (xL ≫ xL) - (xR ≫ xR)
      else 𝟙 (EE j i μ) := by
  dsimp only
  split_ifs with h1 h2 h3 h4
  · subst h1; exact km2_eq j μ
  · exact km2_prev h2.1 h2.2 μ
  · exact km2_next h3.1 h3.2 μ
  · exact km2_both h4.1 h4.2 μ
  · have hp : Q.prev j ≠ i := fun hp ↦ by
      by_cases hn : i = Q.next j
      · exact h4 ⟨hp, hn⟩
      · exact h2 ⟨hp, hn⟩
    exact km2_other h1 hp (fun hn ↦ h3 ⟨hp, hn⟩) μ

/-- `(KM3)` case 1 (`Q.prev j = i ∧ i ≠ Q.next j`): `braidLeft - braidRight = 𝟙`. -/
theorem km3_prev {j i : I} (hprev : Q.prev j = i) (hnext : i ≠ Q.next j) (μ : W.Weight) :
    (braidLeft i j i μ - braidRight i j i μ :
      (E3 i j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ E3 i j i μ) = 𝟙 (E3 i j i μ) :=
  Quot.sound (.km3_prev hprev hnext μ)

/-- `(KM3)` case 2 (`Q.prev j ≠ i ∧ i = Q.next j`): `braidLeft - braidRight = -𝟙`. -/
theorem km3_next {j i : I} (hprev : Q.prev j ≠ i) (hnext : i = Q.next j) (μ : W.Weight) :
    (braidLeft i j i μ - braidRight i j i μ :
      (E3 i j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ E3 i j i μ) = -𝟙 (E3 i j i μ) :=
  Quot.sound (.km3_next hprev hnext μ)

private theorem eqToHom_conj_defeq {a b : W.Weight}
    {f : (of a : KacMoodyTwoCat R Q W) ⟶ of b} (hf hg : f = f) (η : f ⟶ f) :
    eqToHom hf ≫ η ≫ eqToHom hg = η := by
  simp

/-- `(KM3)` case 3 (`Q.prev j = i ∧ i = Q.next j`): `braidLeft - braidRight = 2 x_M - x_L - x_R`. -/
theorem km3_both {j i : I} (hprev : Q.prev j = i) (hnext : i = Q.next j) (μ : W.Weight) :
    let xR : (E3 i j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ E3 i j i μ :=
      eqToHom (OneMor.ext rfl) ≫ (dot i μ ▷ EE i j (W.addRoot μ i)) ≫ eqToHom (OneMor.ext rfl)
    let xM : (E3 i j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ E3 i j i μ :=
      eqToHom (OneMor.ext rfl) ≫
        (E i μ ◁ (dot j (W.addRoot μ i) ▷ E i (W.addRoot (W.addRoot μ i) j))) ≫
        eqToHom (OneMor.ext rfl)
    let xL : (E3 i j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ E3 i j i μ :=
      eqToHom (OneMor.ext rfl) ≫ (EE j i μ ◁ dot i (W.addRoot (W.addRoot μ i) j)) ≫
        eqToHom (OneMor.ext rfl)
    (braidLeft i j i μ - braidRight i j i μ :
      (E3 i j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ E3 i j i μ) =
      (2 : R) • xM - xL - xR := by
  intro xR xM xL
  have hR : xR = (dot i μ ▷ EE i j (W.addRoot μ i) :
      (E3 i j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ E3 i j i μ) :=
    eqToHom_conj_defeq (f := E3 i j i μ) _ _ _
  have hM : xM = (E i μ ◁ (dot j (W.addRoot μ i) ▷ E i (W.addRoot (W.addRoot μ i) j)) :
      (E3 i j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ E3 i j i μ) :=
    eqToHom_conj_defeq (f := E3 i j i μ) _ _ _
  have hL : xL = (EE j i μ ◁ dot i (W.addRoot (W.addRoot μ i) j) :
      (E3 i j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ E3 i j i μ) :=
    eqToHom_conj_defeq (f := E3 i j i μ) _ _ _
  rw [hR, hM, hL]
  exact Quot.sound (.km3_both hprev hnext μ)

/-- `(KM3)` case 4 (all remaining triples): `braidLeft = braidRight`. -/
theorem km3_other {k j i : I} (h : i ≠ k ∨ (Q.prev j ≠ i ∧ i ≠ Q.next j)) (μ : W.Weight) :
    (braidLeft k j i μ : (E3 k j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ E3Rev k j i μ) =
      braidRight k j i μ :=
  Quot.sound (.km3_other h μ)

/-- Unified four-case `(KM3)` KLR braid relation on equal outer colors `k = i`. -/
theorem km3_cases [DecidableEq I] (j i : I) (μ : W.Weight) :
    let xR : (E3 i j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ E3 i j i μ :=
      eqToHom (OneMor.ext rfl) ≫ (dot i μ ▷ EE i j (W.addRoot μ i)) ≫ eqToHom (OneMor.ext rfl)
    let xM : (E3 i j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ E3 i j i μ :=
      eqToHom (OneMor.ext rfl) ≫
        (E i μ ◁ (dot j (W.addRoot μ i) ▷ E i (W.addRoot (W.addRoot μ i) j))) ≫
        eqToHom (OneMor.ext rfl)
    let xL : (E3 i j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ E3 i j i μ :=
      eqToHom (OneMor.ext rfl) ≫ (EE j i μ ◁ dot i (W.addRoot (W.addRoot μ i) j)) ≫
        eqToHom (OneMor.ext rfl)
    (braidLeft i j i μ - braidRight i j i μ :
      (E3 i j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ E3 i j i μ) =
      if Q.prev j = i ∧ i ≠ Q.next j then 𝟙 (E3 i j i μ)
      else if Q.prev j ≠ i ∧ i = Q.next j then -𝟙 (E3 i j i μ)
      else if Q.prev j = i ∧ i = Q.next j then (2 : R) • xM - xL - xR
      else 0 := by
  dsimp only
  split_ifs with h1 h2 h3
  · exact km3_prev h1.1 h1.2 μ
  · exact km3_next h2.1 h2.2 μ
  · exact km3_both h3.1 h3.2 μ
  · have hp : Q.prev j ≠ i := fun hp ↦ by
      by_cases hn : i = Q.next j
      · exact h3 ⟨hp, hn⟩
      · exact h1 ⟨hp, hn⟩
    exact sub_eq_zero.mpr (km3_other (Or.inr ⟨hp, fun hn ↦ h2 ⟨hp, hn⟩⟩) μ)

private theorem eqToHom_comp_defeq_five {a b : W.Weight}
    {f g : (of a : KacMoodyTwoCat R Q W) ⟶ of b}
    (h1 : f = f) (h2 : g = g) (h3 : f = f) (η : f ⟶ g) (θ : g ⟶ f) :
    eqToHom h1 ≫ η ≫ eqToHom h2 ≫ θ ≫ eqToHom h3 = η ≫ θ := by
  simp

/-- First right adjunction zigzag identity on `E i μ`. -/
theorem right_zigzag_E (i : I) (μ : W.Weight) :
    ((λ_ (E i μ)).inv ≫ (rightCup i μ ▷ E i μ) ≫ (α_ (E i μ) (F' i μ) (E i μ)).hom ≫
      (E i μ ◁ rightCap i (W.addRoot μ i)) ≫ (ρ_ (E i μ)).hom :
      (E i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ E i μ) = 𝟙 (E i μ) :=
  (eqToHom_comp_defeq_five (f := E i μ) (g := (E i μ ≫ F' i μ) ≫ E i μ) rfl rfl rfl _ _).trans
    (Quot.sound (.right_zigzag_E i μ))

/-- Second right adjunction zigzag identity on `F i μ`. -/
theorem right_zigzag_F (i : I) (μ : W.Weight) :
    ((ρ_ (F i μ)).inv ≫ (F i μ ◁ rightCup i (W.subRoot μ i)) ≫ eqToHom (OneMor.ext rfl) ≫
      (rightCap i μ ▷ F i μ) ≫ (λ_ (F i μ)).hom :
      (F i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ F i μ) = 𝟙 (F i μ) :=
  (eqToHom_comp_defeq_five (f := F i μ) (g := F i μ ≫ FE i (W.subRoot μ i)) rfl rfl rfl _ _).trans
    (Quot.sound (.right_zigzag_F i μ))

/-- `(KMinverse1)` right-then-left inverse for `j ≠ i`. -/
@[simp]
theorem inv_ne_right_left {i j : I} (hne : j ≠ i) (μ : W.Weight) :
    (rightCrossing i j μ ≫ leftCrossing i j hne μ :
      (EFne i j μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ EFne i j μ) = 𝟙 (EFne i j μ) :=
  Quot.sound (.inv_ne_right_left hne μ)

/-- `(KMinverse1)` left-then-right inverse for `j ≠ i`. -/
@[simp]
theorem inv_ne_left_right {i j : I} (hne : j ≠ i) (μ : W.Weight) :
    (leftCrossing i j hne μ ≫ rightCrossing i j μ :
      (FEne j i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ⟶ FEne j i μ) = 𝟙 (FEne j i μ) :=
  Quot.sound (.inv_ne_left_right hne μ)

/-- For `j ≠ i`, the rightward sideways crossing `E_i F_j 1_μ ⟶ F_j E_i 1_μ` is an isomorphism. -/
@[expose] def rightCrossingIso {i j : I} (hne : j ≠ i) (μ : W.Weight) :
    (EFne i j μ : (of μ : KacMoodyTwoCat R Q W) ⟶ _) ≅ FEne j i μ where
  hom := rightCrossing i j μ
  inv := leftCrossing i j hne μ
  hom_inv_id := inv_ne_right_left hne μ
  inv_hom_id := inv_ne_left_right hne μ

@[simp] theorem rightCrossingIso_hom {i j : I} (hne : j ≠ i) (μ : W.Weight) :
    (rightCrossingIso (R := R) (Q := Q) (W := W) hne μ).hom = rightCrossing i j μ := rfl

@[simp] theorem rightCrossingIso_inv {i j : I} (hne : j ≠ i) (μ : W.Weight) :
    (rightCrossingIso (R := R) (Q := Q) (W := W) hne μ).inv = leftCrossing i j hne μ := rfl

/-- `rightCrossing i j μ` is an isomorphism for `j ≠ i`. -/
theorem isIso_rightCrossing_of_ne {i j : I} (hne : j ≠ i) (μ : W.Weight) :
    IsIso (rightCrossing (R := R) (Q := Q) (W := W) i j μ) :=
  (rightCrossingIso hne μ).isIso_hom

/-- `(KMinverse2)` matrix identity on `F_i E_i 1_μ` when `W.pairing i μ ≤ 0`. -/
theorem inv_neg_FE (i : I) (μ : W.Weight) (h : W.pairing i μ ≤ 0) :
    (leftCrossingDiag i μ ≫ rightCrossingDiag i μ +
      ∑ r : Fin (-W.pairing i μ).toNat,
        invCap i μ h r ≫ (rightCup i μ ≫ (dotPow i μ r.val ▷ F' i μ)) :
      (FE i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ of μ) ⟶ FE i μ) = 𝟙 (FE i μ) := by
  have hsum : (∑ r : Fin (-W.pairing i μ).toNat,
      (invCap i μ h r ≫ (rightCup i μ ≫ (dotPow i μ r.val ▷ F' i μ)) :
        (FE i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ of μ) ⟶ FE i μ)) =
      homMk (TwoExpr.finSum (-W.pairing i μ).toNat fun r ↦
        .comp (.gen (.invCap i μ h r))
          (.comp (.gen (.rightCup i μ))
            (.whiskerRight (TwoExpr.dotPow i μ r.val) (OneMor.downTo i μ)))) := by
    rw [homMk_finSum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← homMk_dotPow]
    rfl
  exact (congrArg ((leftCrossingDiag i μ ≫ rightCrossingDiag i μ :
      (FE i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ of μ) ⟶ FE i μ) + ·) hsum).trans
    (Quot.sound (.inv_neg_FE i μ h))

/-- `(KMinverse2)` matrix identity on `E_i F_i 1_μ` when `W.pairing i μ ≤ 0`. -/
theorem inv_neg_EF (i : I) (μ : W.Weight) (h : W.pairing i μ ≤ 0) :
    (rightCrossingDiag i μ ≫ leftCrossingDiag i μ :
      (EF i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ of μ) ⟶ EF i μ) = 𝟙 (EF i μ) :=
  Quot.sound (.inv_neg_EF i μ h)

/-- `(KMinverse2)` orthogonality between `rightCrossingDiag` and `invCap`. -/
theorem inv_neg_cross_cap (i : I) (μ : W.Weight) (h : W.pairing i μ ≤ 0)
    (r : Fin (-W.pairing i μ).toNat) :
    (rightCrossingDiag i μ ≫ invCap i μ h r :
      (EF i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ of μ) ⟶ 𝟙 (of μ)) = 0 :=
  Quot.sound (.inv_neg_cross_cap i μ h r)

/-- `(KMinverse2)` orthogonality between dotted right cups and `leftCrossingDiag`. -/
theorem inv_neg_cup_cross (i : I) (μ : W.Weight) (h : W.pairing i μ ≤ 0)
    (r : Fin (-W.pairing i μ).toNat) :
    ((rightCup i μ ≫ (dotPow i μ r.val ▷ F' i μ)) ≫ leftCrossingDiag i μ :
      (𝟙 (of μ : KacMoodyTwoCat R Q W)) ⟶ EF i μ) = 0 := by
  rw [← homMk_dotPow]
  exact Quot.sound (.inv_neg_cup_cross i μ h r)

/-- `(KMinverse2)` orthogonality between dotted right cups and `invCap`. -/
theorem inv_neg_cup_cap (i : I) (μ : W.Weight) (h : W.pairing i μ ≤ 0)
    (r s : Fin (-W.pairing i μ).toNat) :
    ((rightCup i μ ≫ (dotPow i μ r.val ▷ F' i μ)) ≫ invCap i μ h s :
      (𝟙 (of μ : KacMoodyTwoCat R Q W)) ⟶ 𝟙 (of μ)) =
      if r = s then 𝟙 (𝟙 (of μ)) else 0 := by
  rw [← homMk_dotPow]
  have hrel := Quot.sound (TwoRel.inv_neg_cup_cap (R := R) (Q := Q) (W := W) i μ h r s)
  split_ifs at hrel ⊢ <;> exact hrel

/-- `(KMinverse3)` matrix identity on `E_i F_i 1_μ` when `0 ≤ W.pairing i μ`. -/
theorem inv_pos_EF (i : I) (μ : W.Weight) (h : 0 ≤ W.pairing i μ) :
    (rightCrossingDiag i μ ≫ leftCrossingDiag i μ +
      ∑ r : Fin (W.pairing i μ).toNat,
        ((F i μ ◁ dotPow' i μ r.val) ≫ rightCap i μ) ≫ invCup i μ h r :
      (EF i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ of μ) ⟶ EF i μ) = 𝟙 (EF i μ) := by
  have hsum : (∑ r : Fin (W.pairing i μ).toNat,
      (((F i μ ◁ dotPow' i μ r.val) ≫ rightCap i μ) ≫ invCup i μ h r :
        (EF i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ of μ) ⟶ EF i μ)) =
      homMk (TwoExpr.finSum (W.pairing i μ).toNat fun r ↦
        .comp (.comp (.whiskerLeft (OneMor.down i μ) (TwoExpr.dotPowTo i μ r.val))
            (.gen (.rightCap i μ)))
          (.gen (.invCup i μ h r))) := by
    rw [homMk_finSum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← homMk_dotPowTo]
    rfl
  exact (congrArg ((rightCrossingDiag i μ ≫ leftCrossingDiag i μ :
      (EF i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ of μ) ⟶ EF i μ) + ·) hsum).trans
    (Quot.sound (.inv_pos_EF i μ h))

/-- `(KMinverse3)` matrix identity on `F_i E_i 1_μ` when `0 ≤ W.pairing i μ`. -/
theorem inv_pos_FE (i : I) (μ : W.Weight) (h : 0 ≤ W.pairing i μ) :
    (leftCrossingDiag i μ ≫ rightCrossingDiag i μ :
      (FE i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ of μ) ⟶ FE i μ) = 𝟙 (FE i μ) :=
  Quot.sound (.inv_pos_FE i μ h)

/-- `(KMinverse3)` orthogonality between `leftCrossingDiag` and dotted right caps. -/
theorem inv_pos_cross_cap (i : I) (μ : W.Weight) (h : 0 ≤ W.pairing i μ)
    (r : Fin (W.pairing i μ).toNat) :
    (leftCrossingDiag i μ ≫ ((F i μ ◁ dotPow' i μ r.val) ≫ rightCap i μ) :
      (FE i μ : (of μ : KacMoodyTwoCat R Q W) ⟶ of μ) ⟶ 𝟙 (of μ)) = 0 := by
  rw [← homMk_dotPowTo]
  exact Quot.sound (.inv_pos_cross_cap i μ h r)

/-- `(KMinverse3)` orthogonality between `invCup` and `rightCrossingDiag`. -/
theorem inv_pos_cup_cross (i : I) (μ : W.Weight) (h : 0 ≤ W.pairing i μ)
    (r : Fin (W.pairing i μ).toNat) :
    (invCup i μ h r ≫ rightCrossingDiag i μ :
      (𝟙 (of μ : KacMoodyTwoCat R Q W)) ⟶ FE i μ) = 0 :=
  Quot.sound (.inv_pos_cup_cross i μ h r)

/-- `(KMinverse3)` orthogonality between `invCup` and dotted right caps. -/
theorem inv_pos_cup_cap (i : I) (μ : W.Weight) (h : 0 ≤ W.pairing i μ)
    (r s : Fin (W.pairing i μ).toNat) :
    (invCup i μ h r ≫ ((F i μ ◁ dotPow' i μ s.val) ≫ rightCap i μ) :
      (𝟙 (of μ : KacMoodyTwoCat R Q W)) ⟶ 𝟙 (of μ)) =
      if r = s then 𝟙 (𝟙 (of μ)) else 0 := by
  rw [← homMk_dotPowTo]
  have hrel := Quot.sound (TwoRel.inv_pos_cup_cap (R := R) (Q := Q) (W := W) i μ h r s)
  split_ifs at hrel ⊢ <;> exact hrel

/-! ### 4. Non-Vacuity Witnesses -/

/-- Non-vacuity witness: the Type-`A_∞` Kac--Moody 2-category over any commutative ring `R` is
inhabited (by `of 0`). -/
theorem nonempty_aInfty :
    Nonempty (KacMoodyTwoCat R aInftyQuiver (weightLatticeRealization aInftyQuiver)) :=
  ⟨of (0 : WeightLattice ℤ)⟩

/-- Non-vacuity witness: `of 0` and `of (fundamentalWeight 0)` are distinct 0-cells in the
Type-`A_∞` Kac--Moody 2-category over any commutative ring `R`. -/
theorem of_zero_ne_of_fundamentalWeight_aInfty :
    (of (0 : WeightLattice ℤ) :
      KacMoodyTwoCat R aInftyQuiver (weightLatticeRealization aInftyQuiver)) ≠
      of (fundamentalWeight (0 : ℤ)) := by
  intro h
  have hw : (0 : WeightLattice ℤ) = fundamentalWeight (0 : ℤ) := congrArg weight h
  have hval := congrArg (fun w : WeightLattice ℤ ↦ w (0 : ℤ)) hw
  simp [fundamentalWeight_apply_self] at hval

end KacMoodyTwoCat

end CategoryTheory.KacMoody
