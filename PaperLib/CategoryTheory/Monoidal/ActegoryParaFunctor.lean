/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.ActegoryPara
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Functoriality of the Bicategorical Para Construction Along Action Squares

This module develops the 2-functorial and monoidal behavior of the bicategorical parameterized
construction `CategoryTheory.ActPara` defined in
`PaperLib.CategoryTheory.Monoidal.ActegoryPara`.

An `CategoryTheory.ActionSquare F G` between left monoidal actions of `A` on `D` and `A'` on `D'`
(along a strong monoidal functor `F : A ⥤ A'` and a functor `G : D ⥤ D'`) induces a pseudofunctor
`CategoryTheory.ActPara.mapPseudofunctor : Pseudofunctor (ActPara A D) (ActPara A' D')`, upgrading
to a `StrictPseudofunctor` (`CategoryTheory.ActPara.mapStrictPseudofunctor`) whenever `F` is strict
monoidal (`CategoryTheory.IsStrictMonoidalFunctor F`).

A `CategoryTheory.MonoidalActionSquare F G` between symmetric monoidal actegories equips this
pseudofunctor with lax monoidal comparison 1-morphisms `paraUnit` and `paraTensor` together with a
pseudonaturality 2-isomorphism `paraTensorNaturality`. Invertibility of `paraUnit` and
`paraTensor` as internal adjoint equivalences in `ActPara A' D'` characterizes `IsIso (ε G)`
(normality) and `IsIso (μ G X.as Y.as)` (strongness), with explicit internal adjoint equivalences
`paraUnitEquiv` and `paraTensorEquiv` when `G` is strong monoidal.

For functor-induced actegories `ActByFunctor J` and `ActByFunctor J'`, every monoidal natural
transformation `θ : F ⋙ J' ⟶ J ⋙ G` (with `J`, `J'`, `F` strong braided monoidal and `G` lax
braided monoidal) induces a `MonoidalActionSquare`
(`CategoryTheory.actionSquareOfMonoidalNatTrans`), which is strong whenever `θ` is a natural
isomorphism and `G` is strong braided monoidal.

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace CategoryTheory

open Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped MonoidalLeftAction

universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄

/-! ### Private auxiliary lemmas -/

private lemma monoidal_natTrans_unit_conj {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
    {A' : Type u₂} [Category.{v₂} A'] [MonoidalCategory A']
    {D : Type u₃} [Category.{v₃} D] [MonoidalCategory D]
    {D' : Type u₄} [Category.{v₄} D'] [MonoidalCategory D']
    {J : A ⥤ D} [J.Monoidal] {J' : A' ⥤ D'} [J'.Monoidal]
    {F : A ⥤ A'} [F.Monoidal] {G : D ⥤ D'} [G.LaxMonoidal]
    (θ : F ⋙ J' ⟶ J ⋙ G) [NatTrans.IsMonoidal θ] :
    J'.map (ε F) ≫ θ.app (𝟙_ A) ≫ G.map (η J) = η J' ≫ ε G := by
  have hu : ε J' ≫ J'.map (ε F) ≫ θ.app (𝟙_ A) = ε G ≫ G.map (ε J) := by
    simpa [Category.assoc] using NatTrans.IsMonoidal.unit (τ := θ)
  calc
    J'.map (ε F) ≫ θ.app (𝟙_ A) ≫ G.map (η J)
      = η J' ≫ (ε J' ≫ J'.map (ε F) ≫ θ.app (𝟙_ A)) ≫ G.map (η J) := by simp [Category.assoc]
    _ = η J' ≫ (ε G ≫ G.map (ε J)) ≫ G.map (η J) := by rw [hu]
    _ = η J' ≫ ε G := by rw [Category.assoc, ← G.map_comp, ε_η, G.map_id, Category.comp_id]

private lemma monoidal_natTrans_tensor_conj {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
    {A' : Type u₂} [Category.{v₂} A'] [MonoidalCategory A']
    {D : Type u₃} [Category.{v₃} D] [MonoidalCategory D]
    {D' : Type u₄} [Category.{v₄} D'] [MonoidalCategory D']
    {J : A ⥤ D} [J.Monoidal] {J' : A' ⥤ D'} [J'.Monoidal]
    {F : A ⥤ A'} [F.Monoidal] {G : D ⥤ D'} [G.LaxMonoidal]
    (θ : F ⋙ J' ⟶ J ⋙ G) [NatTrans.IsMonoidal θ] (a b : A) :
    J'.map (μ F a b) ≫ θ.app (a ⊗ b) ≫ G.map (δ J a b) =
      δ J' (F.obj a) (F.obj b) ≫ (θ.app a ⊗ₘ θ.app b) ≫ μ G (J.obj a) (J.obj b) := by
  have ht : μ J' (F.obj a) (F.obj b) ≫ J'.map (μ F a b) ≫ θ.app (a ⊗ b) =
      (θ.app a ⊗ₘ θ.app b) ≫ μ G (J.obj a) (J.obj b) ≫ G.map (μ J a b) := by
    simpa [Category.assoc] using NatTrans.IsMonoidal.tensor (τ := θ) a b
  calc
    J'.map (μ F a b) ≫ θ.app (a ⊗ b) ≫ G.map (δ J a b)
      = δ J' (F.obj a) (F.obj b) ≫
          (μ J' (F.obj a) (F.obj b) ≫ J'.map (μ F a b) ≫ θ.app (a ⊗ b)) ≫
          G.map (δ J a b) := by simp [Category.assoc]
    _ = δ J' (F.obj a) (F.obj b) ≫
          ((θ.app a ⊗ₘ θ.app b) ≫ μ G (J.obj a) (J.obj b) ≫ G.map (μ J a b)) ≫
          G.map (δ J a b) := by rw [ht]
    _ = δ J' (F.obj a) (F.obj b) ≫ (θ.app a ⊗ₘ θ.app b) ≫ μ G (J.obj a) (J.obj b) := by
      simp only [Category.assoc, ← G.map_comp, μ_δ, G.map_id, Category.comp_id]

private lemma eqToHom_actionHomLeft {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
    {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction A D]
    {a b : A} (h : a = b) (d : D) :
    eqToHom h ⊵ₗ d = eqToHom (congrArg (· ⊙ₗ d) h) := by
  subst h; simp

/-! ### Section 1: Strict monoidal functors and action squares -/

/-- A strong monoidal functor `F : A ⥤ A'` is strict if it preserves the tensor unit and tensor
products strictly on objects, and its structural isomorphisms `ε` and `μ` equal `eqToHom`. -/
class IsStrictMonoidalFunctor {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
    {A' : Type u₂} [Category.{v₂} A'] [MonoidalCategory A']
    (F : A ⥤ A') [F.Monoidal] : Prop where
  /-- Strict preservation of the tensor unit on objects. -/
  map_tensorUnit : F.obj (𝟙_ A) = 𝟙_ A'
  /-- Strict preservation of tensor products on objects. -/
  map_tensorObj : ∀ a b : A, F.obj (a ⊗ b) = F.obj a ⊗ F.obj b
  /-- The unit comparison `ε` equals `eqToHom`. -/
  ε_eq_eqToHom : ε F = eqToHom map_tensorUnit.symm
  /-- The tensor comparison `μ` equals `eqToHom`. -/
  μ_eq_eqToHom : ∀ a b : A, μ F a b = eqToHom (map_tensorObj a b).symm

namespace IsStrictMonoidalFunctor

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {A' : Type u₂} [Category.{v₂} A'] [MonoidalCategory A']
  (F : A ⥤ A') [F.Monoidal] [IsStrictMonoidalFunctor F]

/-- In a strict monoidal functor, the oplax unit `η F` equals `eqToHom`. -/
theorem η_eq_eqToHom : η F = eqToHom (map_tensorUnit (F := F)) := by
  rw [← cancel_epi (ε F), ε_η, ε_eq_eqToHom, eqToHom_trans, eqToHom_refl]

/-- In a strict monoidal functor, the oplax tensorator `δ F a b` equals `eqToHom`. -/
theorem δ_eq_eqToHom (a b : A) : δ F a b = eqToHom (map_tensorObj (F := F) a b) := by
  rw [← cancel_epi (μ F a b), μ_δ, μ_eq_eqToHom, eqToHom_trans, eqToHom_refl]

/-- The identity functor `𝟭 A` is strict monoidal. -/
instance instId : IsStrictMonoidalFunctor (𝟭 A) where
  map_tensorUnit := rfl
  map_tensorObj _ _ := rfl
  ε_eq_eqToHom := rfl
  μ_eq_eqToHom _ _ := rfl

end IsStrictMonoidalFunctor

/-- A (lax) action square from a left action of `A` on `D` to a left action of `A'` on `D'`,
along a strong monoidal functor `F : A ⥤ A'` and a functor `G : D ⥤ D'`. -/
structure ActionSquare {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
    {A' : Type u₂} [Category.{v₂} A'] [MonoidalCategory A']
    {D : Type u₃} [Category.{v₃} D] [MonoidalLeftAction A D]
    {D' : Type u₄} [Category.{v₄} D'] [MonoidalLeftAction A' D']
    (F : A ⥤ A') [F.Monoidal] (G : D ⥤ D') where
  /-- The action-square comparison morphism `F.obj a ⊙ₗ G.obj d ⟶ G.obj (a ⊙ₗ d)`. -/
  square (a : A) (d : D) : F.obj a ⊙ₗ G.obj d ⟶ G.obj (a ⊙ₗ d)
  /-- Naturality of `square` in the acting category `A`. -/
  square_natural_left {a₁ a₂ : A} (u : a₁ ⟶ a₂) (d : D) :
    (F.map u ⊵ₗ G.obj d) ≫ square a₂ d = square a₁ d ≫ G.map (u ⊵ₗ d)
  /-- Naturality of `square` in the acted-upon category `D`. -/
  square_natural_right (a : A) {d₁ d₂ : D} (f : d₁ ⟶ d₂) :
    (F.obj a ⊴ₗ G.map f) ≫ square a d₂ = square a d₁ ≫ G.map (a ⊴ₗ f)
  /-- Compatibility of `square` with the action unit isomorphisms `λₗ`. -/
  square_unit (d : D) :
    (ε F ⊵ₗ G.obj d) ≫ square (𝟙_ A) d ≫ G.map (λₗ d).hom = (λₗ (G.obj d)).hom
  /-- Compatibility of `square` with the action associator isomorphisms `αₗ`. -/
  square_assoc (a b : A) (d : D) :
    (μ F a b ⊵ₗ G.obj d) ≫ square (a ⊗ b) d ≫ G.map (αₗ a b d).hom =
      (αₗ (F.obj a) (F.obj b) (G.obj d)).hom ≫ (F.obj a ⊴ₗ square b d) ≫ square a (b ⊙ₗ d)

namespace ActionSquare

attribute [reassoc] square_natural_left square_natural_right square_unit square_assoc

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {A' : Type u₂} [Category.{v₂} A'] [MonoidalCategory A']
  {D : Type u₃} [Category.{v₃} D] [MonoidalLeftAction A D]
  {D' : Type u₄} [Category.{v₄} D'] [MonoidalLeftAction A' D']
  {F : A ⥤ A'} [F.Monoidal] {G : D ⥤ D'}

/-- Joint naturality of `square` in both arguments `a` and `d`. -/
@[reassoc]
theorem square_natural (sq : ActionSquare F G) {a₁ a₂ : A} {d₁ d₂ : D}
    (u : a₁ ⟶ a₂) (f : d₁ ⟶ d₂) :
    (F.map u ⊙ₗₘ G.map f) ≫ sq.square a₂ d₂ = sq.square a₁ d₁ ≫ G.map (u ⊙ₗₘ f) := by
  rw [MonoidalLeftAction.actionHom_def, MonoidalLeftAction.actionHom_def, G.map_comp,
    Category.assoc, sq.square_natural_right, sq.square_natural_left_assoc]

/-- Oplax form of the unit compatibility condition for an action square. -/
@[reassoc]
theorem square_unit_oplax (sq : ActionSquare F G) (d : D) :
    (η F ⊵ₗ G.obj d) ≫ (λₗ (G.obj d)).hom = sq.square (𝟙_ A) d ≫ G.map (λₗ d).hom := by
  rw [← sq.square_unit d, ← MonoidalLeftAction.comp_actionHomLeft_assoc, η_ε,
    MonoidalLeftAction.id_actionHomLeft, Category.id_comp]

/-- Oplax form of the associativity compatibility condition for an action square. -/
@[reassoc]
theorem square_assoc_oplax (sq : ActionSquare F G) (a b : A) (d : D) :
    (δ F a b ⊵ₗ G.obj d) ≫ (αₗ (F.obj a) (F.obj b) (G.obj d)).hom ≫
        (F.obj a ⊴ₗ sq.square b d) ≫ sq.square a (b ⊙ₗ d) =
      sq.square (a ⊗ b) d ≫ G.map (αₗ a b d).hom := by
  rw [← sq.square_assoc a b d, ← MonoidalLeftAction.comp_actionHomLeft_assoc, δ_μ,
    MonoidalLeftAction.id_actionHomLeft, Category.id_comp]

end ActionSquare

/-- A monoidal action square between symmetric monoidal actegories, extending `ActionSquare F G`
with compatibility between `square`, the actegory interchangers, and `μ F`, `μ G`. -/
structure MonoidalActionSquare {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
    [SymmetricCategory A]
    {A' : Type u₂} [Category.{v₂} A'] [MonoidalCategory A'] [SymmetricCategory A']
    {D : Type u₃} [Category.{v₃} D] [MonoidalCategory D] [SymmetricCategory D]
    [MonoidalLeftAction A D] [MonoidalActegory A D]
    {D' : Type u₄} [Category.{v₄} D'] [MonoidalCategory D'] [SymmetricCategory D']
    [MonoidalLeftAction A' D'] [MonoidalActegory A' D']
    (F : A ⥤ A') [F.Braided] (G : D ⥤ D') [G.LaxMonoidal]
    extends ActionSquare F G where
  /-- Compatibility of `square` with the monoidal actegory interchangers and `μ F`, `μ G`. -/
  square_interchanger (a₁ a₂ : A) (d₁ d₂ : D) :
    (MonoidalActegory.interchanger (F.obj a₁) (F.obj a₂) (G.obj d₁) (G.obj d₂)).hom ≫
        (square a₁ d₁ ⊗ₘ square a₂ d₂) ≫ μ G (a₁ ⊙ₗ d₁) (a₂ ⊙ₗ d₂) =
      (μ F a₁ a₂ ⊙ₗₘ μ G d₁ d₂) ≫ square (a₁ ⊗ a₂) (d₁ ⊗ d₂) ≫
        G.map (MonoidalActegory.interchanger a₁ a₂ d₁ d₂).hom

namespace MonoidalActionSquare

attribute [reassoc] square_interchanger

section Properties

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [SymmetricCategory A]
  {A' : Type u₂} [Category.{v₂} A'] [MonoidalCategory A'] [SymmetricCategory A']
  {D : Type u₃} [Category.{v₃} D] [MonoidalCategory D] [SymmetricCategory D]
  [MonoidalLeftAction A D] [MonoidalActegory A D]
  {D' : Type u₄} [Category.{v₄} D'] [MonoidalCategory D'] [SymmetricCategory D']
  [MonoidalLeftAction A' D'] [MonoidalActegory A' D']
  {F : A ⥤ A'} [F.Braided] {G : D ⥤ D'} [G.LaxMonoidal]

/-- A monoidal action square is strong when every component `square a d` is an isomorphism and
the lax monoidal structure morphisms `ε G` and `μ G` of `G` are isomorphisms. -/
class IsStrong (msq : MonoidalActionSquare F G) : Prop where
  /-- Each action-square component is an isomorphism. -/
  square_isIso : ∀ a d, IsIso (msq.square a d)
  /-- The unit comparison `ε G` is an isomorphism. -/
  ε_isIso : IsIso (ε G)
  /-- Each tensor comparison `μ G d₁ d₂` is an isomorphism. -/
  μ_isIso : ∀ d₁ d₂, IsIso (μ G d₁ d₂)

/-- Compatibility of `square` with the unit morphisms `ε F` and `ε G`. -/
@[reassoc]
theorem square_unit_tensor (msq : MonoidalActionSquare F G) :
    (ε F ⊙ₗₘ ε G) ≫ msq.square (𝟙_ A) (𝟙_ D) ≫ G.map (λₗ (𝟙_ D)).hom =
      (λₗ (𝟙_ D')).hom ≫ ε G := by
  rw [MonoidalLeftAction.actionHom_def', Category.assoc, msq.square_unit,
    MonoidalLeftAction.actionUnitIso_hom_naturality]

end Properties

end MonoidalActionSquare

/-! ### Section 2: Action squares induced by monoidal natural transformations -/

section FromMonoidalNatTrans

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [SymmetricCategory A]
  {A' : Type u₂} [Category.{v₂} A'] [MonoidalCategory A'] [SymmetricCategory A']
  {D : Type u₃} [Category.{v₃} D] [MonoidalCategory D] [SymmetricCategory D]
  {D' : Type u₄} [Category.{v₄} D'] [MonoidalCategory D'] [SymmetricCategory D']

/-- Given strong braided monoidal functors `J : A ⥤ D` and `J' : A' ⥤ D'`, a strong braided
monoidal functor `F : A ⥤ A'`, a lax braided monoidal functor `G : D ⥤ D'`, and a monoidal
natural transformation `θ : F ⋙ J' ⟶ J ⋙ G`, constructs the induced `MonoidalActionSquare`
between `ActByFunctor J` and `ActByFunctor J'` with component
`θ.app a ▷ G.obj d ≫ μ G (J.obj a) d`. -/
def actionSquareOfMonoidalNatTrans
    (J : A ⥤ D) [J.Braided] (J' : A' ⥤ D') [J'.Braided]
    (F : A ⥤ A') [F.Braided] (G : D ⥤ D') [G.LaxBraided]
    (θ : F ⋙ J' ⟶ J ⋙ G) [NatTrans.IsMonoidal θ] :
    MonoidalActionSquare F (ActByFunctor.mapFunctor J J' G) where
  square a d := θ.app a ▷ G.obj d.as ≫ μ G (J.obj a) d.as
  square_natural_left u d := by
    change J'.map (F.map u) ▷ G.obj d.as ≫ θ.app _ ▷ G.obj d.as ≫ μ G _ d.as =
      (θ.app _ ▷ G.obj d.as ≫ μ G _ d.as) ≫ G.map (J.map u ▷ d.as)
    rw [← comp_whiskerRight_assoc, show J'.map (F.map u) ≫ θ.app _ =
      θ.app _ ≫ G.map (J.map u) from θ.naturality u, comp_whiskerRight_assoc,
      Category.assoc, μ_natural_left]
  square_natural_right a {d₁ d₂} f := by
    let f' : d₁.as ⟶ d₂.as := f
    change J'.obj (F.obj a) ◁ G.map f' ≫ θ.app a ▷ G.obj d₂.as ≫ μ G (J.obj a) d₂.as =
      (θ.app a ▷ G.obj d₁.as ≫ μ G (J.obj a) d₁.as) ≫ G.map (J.obj a ◁ f')
    rw [whisker_exchange_assoc, Category.assoc]
    dsimp only [Functor.comp_obj]
    rw [μ_natural_right]
  square_unit d := by
    change J'.map (ε F) ▷ G.obj d.as ≫ (θ.app (𝟙_ A) ▷ G.obj d.as ≫ μ G (J.obj (𝟙_ A)) d.as) ≫
        G.map (η J ▷ d.as ≫ (λ_ d.as).hom) =
      η J' ▷ G.obj d.as ≫ (λ_ (G.obj d.as)).hom
    simp only [G.map_comp, Category.assoc]
    rw [← μ_natural_left_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      Category.assoc (J'.map (ε F)), monoidal_natTrans_unit_conj θ,
      comp_whiskerRight_assoc, ← Functor.LaxMonoidal.left_unitality]
  square_assoc a b d := by
    change J'.map (μ F a b) ▷ G.obj d.as ≫
        (θ.app (a ⊗ b) ▷ G.obj d.as ≫ μ G (J.obj (a ⊗ b)) d.as) ≫
        G.map (δ J a b ▷ d.as ≫ (α_ (J.obj a) (J.obj b) d.as).hom) =
      (δ J' (F.obj a) (F.obj b) ▷ G.obj d.as ≫
          (α_ (J'.obj (F.obj a)) (J'.obj (F.obj b)) (G.obj d.as)).hom) ≫
        (J'.obj (F.obj a) ◁ (θ.app b ▷ G.obj d.as ≫ μ G (J.obj b) d.as)) ≫
        (θ.app a ▷ G.obj (J.obj b ⊗ d.as) ≫ μ G (J.obj a) (J.obj b ⊗ d.as))
    simp only [G.map_comp, Category.assoc]
    rw [← μ_natural_left_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      Category.assoc (J'.map (μ F a b)), monoidal_natTrans_tensor_conj θ a b,
      comp_whiskerRight_assoc, comp_whiskerRight_assoc, Functor.LaxMonoidal.associativity]
    have hcomm :
        (θ.app a ⊗ₘ θ.app b) ▷ G.obj d.as ≫
            (α_ (G.obj (J.obj a)) (G.obj (J.obj b)) (G.obj d.as)).hom =
          (α_ (J'.obj (F.obj a)) (J'.obj (F.obj b)) (G.obj d.as)).hom ≫
            (θ.app a ⊗ₘ (θ.app b ▷ G.obj d.as)) := by
      simpa [tensorHom_id] using
        associator_naturality (θ.app a) (θ.app b) (𝟙 (G.obj d.as))
    rw [← Category.assoc ((θ.app a ⊗ₘ θ.app b) ▷ G.obj d.as), hcomm]
    simp only [Category.assoc, whiskerLeft_comp]
    congr 2
    rw [tensorHom_def', Category.assoc]
    dsimp only [Functor.comp_obj]
    congr 1
    rw [whisker_exchange_assoc]
  square_interchanger a₁ a₂ d₁ d₂ := by
    change (δ J' (F.obj a₁) (F.obj a₂) ▷ (G.obj d₁.as ⊗ G.obj d₂.as) ≫
          tensorμ (J'.obj (F.obj a₁)) (J'.obj (F.obj a₂)) (G.obj d₁.as) (G.obj d₂.as)) ≫
        ((θ.app a₁ ▷ G.obj d₁.as ≫ μ G (J.obj a₁) d₁.as) ⊗ₘ
          (θ.app a₂ ▷ G.obj d₂.as ≫ μ G (J.obj a₂) d₂.as)) ≫
        μ G (J.obj a₁ ⊗ d₁.as) (J.obj a₂ ⊗ d₂.as) =
      (J'.map (μ F a₁ a₂) ⊗ₘ μ G d₁.as d₂.as) ≫
        (θ.app (a₁ ⊗ a₂) ▷ G.obj (d₁.as ⊗ d₂.as) ≫
          μ G (J.obj (a₁ ⊗ a₂)) (d₁.as ⊗ d₂.as)) ≫
        G.map (δ J a₁ a₂ ▷ (d₁.as ⊗ d₂.as) ≫
          tensorμ (J.obj a₁) (J.obj a₂) d₁.as d₂.as)
    simp only [G.map_comp, Category.assoc]
    rw [← μ_natural_left_assoc, ← tensorHom_id (θ.app (a₁ ⊗ a₂)),
      ← tensorHom_id (G.map (δ J a₁ a₂)), tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.comp_id,
      Category.assoc (J'.map (μ F a₁ a₂)), monoidal_natTrans_tensor_conj θ a₁ a₂]
    have hsplit :
        ((δ J' (F.obj a₁) (F.obj a₂) ≫ (θ.app a₁ ⊗ₘ θ.app a₂) ≫ μ G (J.obj a₁) (J.obj a₂)) ⊗ₘ
            μ G d₁.as d₂.as) =
          (δ J' (F.obj a₁) (F.obj a₂) ▷ (G.obj d₁.as ⊗ G.obj d₂.as)) ≫
            ((θ.app a₁ ⊗ₘ θ.app a₂) ▷ (G.obj d₁.as ⊗ G.obj d₂.as)) ≫
            (μ G (J.obj a₁) (J.obj a₂) ⊗ₘ μ G d₁.as d₂.as) := by
      simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    rw [hsplit]
    simp only [Category.assoc]
    have hnat :
        (θ.app a₁ ⊗ₘ θ.app a₂) ▷ (G.obj d₁.as ⊗ G.obj d₂.as) ≫
            tensorμ (G.obj (J.obj a₁)) (G.obj (J.obj a₂)) (G.obj d₁.as) (G.obj d₂.as) =
          tensorμ (J'.obj (F.obj a₁)) (J'.obj (F.obj a₂)) (G.obj d₁.as) (G.obj d₂.as) ≫
            ((θ.app a₁ ▷ G.obj d₁.as) ⊗ₘ (θ.app a₂ ▷ G.obj d₂.as)) := by
      simpa using tensorμ_natural_left (θ.app a₁) (θ.app a₂) (G.obj d₁.as) (G.obj d₂.as)
    rw [← tensorμ_comp_μ_tensorHom_μ_comp_μ G (J.obj a₁) (J.obj a₂) d₁.as d₂.as,
      ← Category.assoc ((θ.app a₁ ⊗ₘ θ.app a₂) ▷ _), hnat]
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc]

@[simp]
theorem actionSquareOfMonoidalNatTrans_square
    (J : A ⥤ D) [J.Braided] (J' : A' ⥤ D') [J'.Braided]
    (F : A ⥤ A') [F.Braided] (G : D ⥤ D') [G.LaxBraided]
    (θ : F ⋙ J' ⟶ J ⋙ G) [NatTrans.IsMonoidal θ] (a : A) (d : ActByFunctor J) :
    (actionSquareOfMonoidalNatTrans J J' F G θ).square a d =
      θ.app a ▷ G.obj d.as ≫ μ G (J.obj a) d.as := rfl

/-- Whenever `θ : F ⋙ J' ⟶ J ⋙ G` is a natural isomorphism and `G` is strong braided monoidal,
the induced `MonoidalActionSquare` is strong (every component is an isomorphism). -/
instance actionSquareOfMonoidalNatTrans_isStrong
    (J : A ⥤ D) [J.Braided] (J' : A' ⥤ D') [J'.Braided]
    (F : A ⥤ A') [F.Braided] (G : D ⥤ D') [G.Braided]
    (θ : F ⋙ J' ⟶ J ⋙ G) [NatTrans.IsMonoidal θ] [IsIso θ] :
    (actionSquareOfMonoidalNatTrans J J' F G θ).IsStrong where
  square_isIso a d := by
    change IsIso (θ.app a ▷ G.obj d.as ≫ μ G (J.obj a) d.as)
    have : IsIso (θ.app a) := NatIso.isIso_app_of_isIso θ a
    infer_instance
  ε_isIso := inferInstanceAs (IsIso (ε G))
  μ_isIso d₁ d₂ := inferInstanceAs (IsIso (μ G d₁.as d₂.as))

end FromMonoidalNatTrans

/-! ### Section 3: Induced pseudofunctors and strict pseudofunctors on `ActPara` -/

namespace ActPara

section MapPseudofunctor

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {A' : Type u₂} [Category.{v₂} A'] [MonoidalCategory A']
  {D : Type u₃} [Category.{v₃} D] [MonoidalLeftAction A D]
  {D' : Type u₄} [Category.{v₄} D'] [MonoidalLeftAction A' D']
  {F : A ⥤ A'} [F.Monoidal] {G : D ⥤ D'}

/-- An `ActionSquare F G` induces a pseudofunctor `ActPara A D ⥤ᵖ ActPara A' D'`, sending
`X` to `of (G.obj X.as)`, `(a, f)` to `(F.obj a, sq.square a X.as ≫ G.map f)`, and a 2-cell
`u` to `F.map u`. -/
def mapPseudofunctor (sq : ActionSquare F G) :
    Pseudofunctor (ActPara A D) (ActPara A' D') where
  obj X := of (G.obj X.as)
  map {X Y} f := ⟨F.obj f.param, sq.square f.param X.as ≫ G.map f.hom⟩
  map₂ {X Y f g} η := ⟨F.map η.mor, by
    dsimp only
    rw [sq.square_natural_left_assoc, ← G.map_comp, η.comm]⟩
  map₂_id f := by ext; simp
  map₂_comp η θ := by ext; simp
  mapId X := isoMk (εIso F).symm (by simpa [id_hom] using sq.square_unit_oplax X.as)
  mapComp {X Y Z} f g := isoMk (μIso F g.param f.param).symm (by
    dsimp only [comp_param, comp_hom, Iso.symm_hom, μIso_inv]
    rw [G.map_comp, G.map_comp, ← Category.assoc (sq.square _ _),
      ← sq.square_assoc_oplax g.param f.param X.as]
    simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp]
    congr 2
    rw [sq.square_natural_right_assoc])
  map₂_whisker_left := by
    intros a b c f g h η
    ext
    change F.map (η.mor ▷ f.param) = δ F _ _ ≫ F.map η.mor ▷ F.obj f.param ≫ μ F _ _
    exact Functor.Monoidal.map_whiskerRight F η.mor f.param
  map₂_whisker_right η h := by
    ext
    change F.map (h.param ◁ η.mor) = δ F _ _ ≫ F.obj h.param ◁ F.map η.mor ≫ μ F _ _
    exact Functor.Monoidal.map_whiskerLeft F h.param η.mor
  map₂_associator f g h := by
    ext
    change F.map (α_ h.param g.param f.param).inv =
      δ F h.param (g.param ⊗ f.param) ≫ F.obj h.param ◁ δ F g.param f.param ≫
        (α_ (F.obj h.param) (F.obj g.param) (F.obj f.param)).inv ≫
        μ F h.param g.param ▷ F.obj f.param ≫ μ F (h.param ⊗ g.param) f.param
    exact Functor.Monoidal.map_associator_inv F h.param g.param f.param
  map₂_left_unitor f := by
    ext
    change F.map (ρ_ f.param).hom =
      δ F f.param (𝟙_ A) ≫ F.obj f.param ◁ η F ≫ (ρ_ (F.obj f.param)).hom
    exact Functor.Monoidal.map_rightUnitor F f.param
  map₂_right_unitor f := by
    ext
    change F.map (λ_ f.param).hom =
      δ F (𝟙_ A) f.param ≫ η F ▷ F.obj f.param ≫ (λ_ (F.obj f.param)).hom
    exact Functor.Monoidal.map_leftUnitor F f.param

@[simp] theorem mapPseudofunctor_obj (sq : ActionSquare F G) (X : ActPara A D) :
    (mapPseudofunctor sq).obj X = of (G.obj X.as) := rfl
@[simp] theorem mapPseudofunctor_map_param (sq : ActionSquare F G) {X Y : ActPara A D}
    (f : X ⟶ Y) : ((mapPseudofunctor sq).map f).param = F.obj f.param := rfl
@[simp] theorem mapPseudofunctor_map_hom (sq : ActionSquare F G) {X Y : ActPara A D}
    (f : X ⟶ Y) : ((mapPseudofunctor sq).map f).hom = sq.square f.param X.as ≫ G.map f.hom := rfl
@[simp] theorem mapPseudofunctor_map₂_mor (sq : ActionSquare F G) {X Y : ActPara A D}
    {f g : X ⟶ Y} (η : f ⟶ g) : ((mapPseudofunctor sq).map₂ η).mor = F.map η.mor := rfl
@[simp] theorem mapPseudofunctor_mapId_hom_mor (sq : ActionSquare F G) (X : ActPara A D) :
    ((mapPseudofunctor sq).mapId X).hom.mor = η F := rfl
@[simp] theorem mapPseudofunctor_mapId_inv_mor (sq : ActionSquare F G) (X : ActPara A D) :
    ((mapPseudofunctor sq).mapId X).inv.mor = ε F := rfl
@[simp] theorem mapPseudofunctor_mapComp_hom_mor (sq : ActionSquare F G)
    {X Y Z : ActPara A D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((mapPseudofunctor sq).mapComp f g).hom.mor = δ F g.param f.param := rfl
@[simp] theorem mapPseudofunctor_mapComp_inv_mor (sq : ActionSquare F G)
    {X Y Z : ActPara A D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((mapPseudofunctor sq).mapComp f g).inv.mor = μ F g.param f.param := rfl

private theorem eqToHom_mor {X Y : ActPara A' D'} {f g : X ⟶ Y} (h : f = g) :
    (eqToHom h).mor = eqToHom (congrArg Hom.param h) := by
  subst h; rfl

/-- When `F` is a strict monoidal functor, `mapPseudofunctor sq` strictly preserves identity
1-morphisms. -/
theorem mapPseudofunctor_map_id_eq [IsStrictMonoidalFunctor F] (sq : ActionSquare F G)
    (X : ActPara A D) :
    (mapPseudofunctor sq).map (𝟙 X) = 𝟙 ((mapPseudofunctor sq).obj X) := by
  apply Hom.ext_of_eqToHom (IsStrictMonoidalFunctor.map_tensorUnit (F := F))
  dsimp only [mapPseudofunctor_map_hom, id_param, id_hom, mapPseudofunctor_obj, as_of]
  rw [← sq.square_unit_oplax X.as, IsStrictMonoidalFunctor.η_eq_eqToHom, eqToHom_actionHomLeft]
  rfl

/-- When `F` is a strict monoidal functor, `mapPseudofunctor sq` strictly preserves composition
of 1-morphisms. -/
theorem mapPseudofunctor_map_comp_eq [IsStrictMonoidalFunctor F] (sq : ActionSquare F G)
    {X Y Z : ActPara A D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (mapPseudofunctor sq).map (f ≫ g) =
      (mapPseudofunctor sq).map f ≫ (mapPseudofunctor sq).map g := by
  apply Hom.ext_of_eqToHom (IsStrictMonoidalFunctor.map_tensorObj (F := F) g.param f.param)
  have hc : (eqToHom (IsStrictMonoidalFunctor.map_tensorObj (F := F) g.param f.param) ⊵ₗ
      G.obj X.as) ≫ ((mapPseudofunctor sq).map f ≫ (mapPseudofunctor sq).map g).hom =
      ((mapPseudofunctor sq).map (f ≫ g)).hom := by
    have hc' := ((mapPseudofunctor sq).mapComp f g).hom.comm
    rw [mapPseudofunctor_mapComp_hom_mor, IsStrictMonoidalFunctor.δ_eq_eqToHom] at hc'
    exact hc'
  rw [← hc, eqToHom_actionHomLeft]
  rfl

/-- When `F` is strict monoidal, `mapPseudofunctor sq` upgrades to a genuine
`StrictPseudofunctor (ActPara A D) (ActPara A' D')`. -/
def mapStrictPseudofunctor [IsStrictMonoidalFunctor F] (sq : ActionSquare F G) :
    StrictPseudofunctor (ActPara A D) (ActPara A' D') where
  toPseudofunctor := mapPseudofunctor sq
  map_id := mapPseudofunctor_map_id_eq sq
  mapId_eq_eqToIso X := by
    apply Iso.ext
    ext
    rw [mapPseudofunctor_mapId_hom_mor, IsStrictMonoidalFunctor.η_eq_eqToHom, eqToIso.hom,
      eqToHom_mor]
    rfl
  map_comp := mapPseudofunctor_map_comp_eq sq
  mapComp_eq_eqToIso f g := by
    apply Iso.ext
    ext
    rw [mapPseudofunctor_mapComp_hom_mor, IsStrictMonoidalFunctor.δ_eq_eqToHom, eqToIso.hom,
      eqToHom_mor]
    rfl

@[simp] theorem mapStrictPseudofunctor_toPseudofunctor [IsStrictMonoidalFunctor F]
    (sq : ActionSquare F G) :
    (mapStrictPseudofunctor sq).toPseudofunctor = mapPseudofunctor sq := rfl

theorem mapStrictPseudofunctor_obj [IsStrictMonoidalFunctor F] (sq : ActionSquare F G)
    (X : ActPara A D) :
    (mapStrictPseudofunctor sq).obj X = of (G.obj X.as) := rfl

theorem mapStrictPseudofunctor_map_param [IsStrictMonoidalFunctor F] (sq : ActionSquare F G)
    {X Y : ActPara A D} (f : X ⟶ Y) :
    ((mapStrictPseudofunctor sq).map f).param = F.obj f.param := rfl

theorem mapStrictPseudofunctor_map_hom [IsStrictMonoidalFunctor F] (sq : ActionSquare F G)
    {X Y : ActPara A D} (f : X ⟶ Y) :
    ((mapStrictPseudofunctor sq).map f).hom = sq.square f.param X.as ≫ G.map f.hom := rfl

theorem mapStrictPseudofunctor_map₂_mor [IsStrictMonoidalFunctor F] (sq : ActionSquare F G)
    {X Y : ActPara A D} {f g : X ⟶ Y} (η : f ⟶ g) :
    ((mapStrictPseudofunctor sq).map₂ η).mor = F.map η.mor := rfl

end MapPseudofunctor

end ActPara

/-! ### Section 4: Monoidal comparisons on `ActPara` -/

namespace MonoidalActionSquare

section ParaMonoidalComparisons

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [SymmetricCategory A]
  {A' : Type u₂} [Category.{v₂} A'] [MonoidalCategory A'] [SymmetricCategory A']
  {D : Type u₃} [Category.{v₃} D] [MonoidalCategory D] [SymmetricCategory D]
  [MonoidalLeftAction A D] [MonoidalActegory A D]
  {D' : Type u₄} [Category.{v₄} D'] [MonoidalCategory D'] [SymmetricCategory D']
  [MonoidalLeftAction A' D'] [MonoidalActegory A' D']
  {F : A ⥤ A'} [F.Braided] {G : D ⥤ D'} [G.LaxMonoidal]

/-- The lax monoidal unit comparison 1-morphism
`tensorUnit ⟶ (ActPara.mapPseudofunctor msq.toActionSquare).obj tensorUnit`
induced by `ε G`. -/
def paraUnit (msq : MonoidalActionSquare F G) :
    ActPara.tensorUnit (A := A') (D := D') ⟶
      (ActPara.mapPseudofunctor msq.toActionSquare).obj ActPara.tensorUnit :=
  ActPara.liftHom (ε G)

theorem paraUnit_def (msq : MonoidalActionSquare F G) :
    msq.paraUnit = ActPara.liftHom (ε G) := rfl
@[simp] theorem paraUnit_param (msq : MonoidalActionSquare F G) :
    msq.paraUnit.param = 𝟙_ A' := rfl
@[simp] theorem paraUnit_hom (msq : MonoidalActionSquare F G) :
    msq.paraUnit.hom = (λₗ (𝟙_ D')).hom ≫ ε G := rfl

/-- The lax monoidal tensor comparison 1-morphism
`tensorObj (P.obj X) (P.obj Y) ⟶ P.obj (tensorObj X Y)` induced by `μ G`. -/
def paraTensor (msq : MonoidalActionSquare F G) (X Y : ActPara A D) :
    ActPara.tensorObj
        ((ActPara.mapPseudofunctor msq.toActionSquare).obj X)
        ((ActPara.mapPseudofunctor msq.toActionSquare).obj Y) ⟶
      (ActPara.mapPseudofunctor msq.toActionSquare).obj (ActPara.tensorObj X Y) :=
  ActPara.liftHom (μ G X.as Y.as)

theorem paraTensor_def (msq : MonoidalActionSquare F G) (X Y : ActPara A D) :
    msq.paraTensor X Y = ActPara.liftHom (μ G X.as Y.as) := rfl
@[simp] theorem paraTensor_param (msq : MonoidalActionSquare F G) (X Y : ActPara A D) :
    (msq.paraTensor X Y).param = 𝟙_ A' := rfl
@[simp] theorem paraTensor_hom (msq : MonoidalActionSquare F G) (X Y : ActPara A D) :
    (msq.paraTensor X Y).hom = (λₗ (G.obj X.as ⊗ G.obj Y.as)).hom ≫ μ G X.as Y.as := rfl

/-- Pseudonaturality 2-isomorphism for the tensor comparison `paraTensor` on 1-morphisms
`f : X ⟶ Y` and `g : X' ⟶ Y'`. -/
def paraTensorNaturality (msq : MonoidalActionSquare F G)
    {X X' Y Y' : ActPara A D} (f : X ⟶ Y) (g : X' ⟶ Y') :
    ActPara.tensorHom
        ((ActPara.mapPseudofunctor msq.toActionSquare).map f)
        ((ActPara.mapPseudofunctor msq.toActionSquare).map g) ≫
      msq.paraTensor Y Y' ≅
    msq.paraTensor X X' ≫
      (ActPara.mapPseudofunctor msq.toActionSquare).map (ActPara.tensorHom f g) :=
  ActPara.isoMk
    (λ_ (F.obj f.param ⊗ F.obj g.param) ≪≫ μIso F f.param g.param ≪≫
      (ρ_ (F.obj (f.param ⊗ g.param))).symm)
    (by
      change (((λ_ (F.obj f.param ⊗ F.obj g.param)).hom ≫ μ F f.param g.param ≫
            (ρ_ (F.obj (f.param ⊗ g.param))).inv) ⊵ₗ (G.obj X.as ⊗ G.obj X'.as)) ≫
          (αₗ (F.obj (f.param ⊗ g.param)) (𝟙_ A') (G.obj X.as ⊗ G.obj X'.as)).hom ≫
          F.obj (f.param ⊗ g.param) ⊴ₗ ((λₗ (G.obj X.as ⊗ G.obj X'.as)).hom ≫ μ G X.as X'.as) ≫
          msq.square (f.param ⊗ g.param) (X.as ⊗ X'.as) ≫
          G.map ((MonoidalActegory.interchanger f.param g.param X.as X'.as).hom ≫
            (f.hom ⊗ₘ g.hom)) =
        (αₗ (𝟙_ A') (F.obj f.param ⊗ F.obj g.param) (G.obj X.as ⊗ G.obj X'.as)).hom ≫
          (𝟙_ A') ⊴ₗ ((MonoidalActegory.interchanger (F.obj f.param) (F.obj g.param)
              (G.obj X.as) (G.obj X'.as)).hom ≫
            ((msq.square f.param X.as ≫ G.map f.hom) ⊗ₘ
              (msq.square g.param X'.as ≫ G.map g.hom))) ≫
          (λₗ (G.obj Y.as ⊗ G.obj Y'.as)).hom ≫ μ G Y.as Y'.as
      rw [MonoidalLeftAction.comp_actionHomLeft_assoc,
        MonoidalLeftAction.comp_actionHomLeft_assoc,
        MonoidalLeftAction.actionHomRight_comp_assoc,
        ← MonoidalLeftAction.rightUnitor_actionHom_assoc,
        ← MonoidalLeftAction.comp_actionHomLeft_assoc (ρ_ _).inv, Iso.inv_hom_id,
        MonoidalLeftAction.id_actionHomLeft, Category.id_comp,
        MonoidalLeftAction.leftUnitor_actionHom_assoc,
        ← MonoidalLeftAction.actionHom_def_assoc, G.map_comp,
        ← msq.square_interchanger_assoc]
      simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp,
        ← MonoidalLeftAction.actionUnitIso_hom_naturality_assoc]
      rw [← tensorHom_comp_tensorHom_assoc, μ_natural])

theorem paraTensorNaturality_def (msq : MonoidalActionSquare F G)
    {X X' Y Y' : ActPara A D} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (msq.paraTensorNaturality f g).hom.mor =
      (λ_ (F.obj f.param ⊗ F.obj g.param)).hom ≫ μ F f.param g.param ≫
        (ρ_ (F.obj (f.param ⊗ g.param))).inv := rfl

@[simp] theorem paraTensorNaturality_hom_mor (msq : MonoidalActionSquare F G)
    {X X' Y Y' : ActPara A D} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (msq.paraTensorNaturality f g).hom.mor =
      (λ_ (F.obj f.param ⊗ F.obj g.param)).hom ≫ μ F f.param g.param ≫
        (ρ_ (F.obj (f.param ⊗ g.param))).inv := rfl

@[simp] theorem paraTensorNaturality_inv_mor (msq : MonoidalActionSquare F G)
    {X X' Y Y' : ActPara A D} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (msq.paraTensorNaturality f g).inv.mor =
      (ρ_ (F.obj (f.param ⊗ g.param))).hom ≫ δ F f.param g.param ≫
        (λ_ (F.obj f.param ⊗ F.obj g.param)).inv := by
  change (λ_ (F.obj f.param ⊗ F.obj g.param) ≪≫ μIso F f.param g.param ≪≫
    (ρ_ (F.obj (f.param ⊗ g.param))).symm).inv = _
  simp only [Iso.trans_inv, Iso.symm_inv, μIso_inv, Category.assoc]

/-- Normality criterion: the unit comparison 1-morphism `paraUnit` is an internal adjoint
equivalence in `ActPara A' D'` if and only if `ε G` is an isomorphism in `D'`. -/
theorem paraUnit_isEquiv_iff (msq : MonoidalActionSquare F G) :
    (∃ e : Bicategory.Equivalence ActPara.tensorUnit
        ((ActPara.mapPseudofunctor msq.toActionSquare).obj ActPara.tensorUnit),
      e.hom = msq.paraUnit) ↔ IsIso (ε G) :=
  ActPara.isEquiv_liftHom_iff_isIso (A := A') (ε G)

/-- Strongness criterion for tensorators: `paraTensor X Y` is an internal adjoint equivalence in
`ActPara A' D'` if and only if `μ G X.as Y.as` is an isomorphism in `D'`. -/
theorem paraTensor_isEquiv_iff (msq : MonoidalActionSquare F G) (X Y : ActPara A D) :
    (∃ e : Bicategory.Equivalence
        (ActPara.tensorObj
          ((ActPara.mapPseudofunctor msq.toActionSquare).obj X)
          ((ActPara.mapPseudofunctor msq.toActionSquare).obj Y))
        ((ActPara.mapPseudofunctor msq.toActionSquare).obj (ActPara.tensorObj X Y)),
      e.hom = msq.paraTensor X Y) ↔ IsIso (μ G X.as Y.as) :=
  ActPara.isEquiv_liftHom_iff_isIso (A := A') (μ G X.as Y.as)

/-- When `G` is strong monoidal, `paraUnit` upgrades to an explicit internal adjoint equivalence
in `ActPara A' D'`. -/
def paraUnitEquiv {G : D ⥤ D'} [G.Monoidal] (msq : MonoidalActionSquare F G) :
    Bicategory.Equivalence
      (ActPara.tensorUnit (A := A') (D := D'))
      ((ActPara.mapPseudofunctor msq.toActionSquare).obj ActPara.tensorUnit) :=
  ActPara.liftEquiv (εIso G)

theorem paraUnitEquiv_def {G : D ⥤ D'} [G.Monoidal] (msq : MonoidalActionSquare F G) :
    msq.paraUnitEquiv = ActPara.liftEquiv (εIso G) := rfl
@[simp] theorem paraUnitEquiv_hom {G : D ⥤ D'} [G.Monoidal] (msq : MonoidalActionSquare F G) :
    msq.paraUnitEquiv.hom = msq.paraUnit := rfl
@[simp] theorem paraUnitEquiv_inv {G : D ⥤ D'} [G.Monoidal] (msq : MonoidalActionSquare F G) :
    msq.paraUnitEquiv.inv = ActPara.liftHom (η G) := rfl

/-- When `G` is strong monoidal, `paraTensor X Y` upgrades to an explicit internal adjoint
equivalence in `ActPara A' D'`. -/
def paraTensorEquiv {G : D ⥤ D'} [G.Monoidal] (msq : MonoidalActionSquare F G)
    (X Y : ActPara A D) :
    Bicategory.Equivalence
      (ActPara.tensorObj
        ((ActPara.mapPseudofunctor msq.toActionSquare).obj X)
        ((ActPara.mapPseudofunctor msq.toActionSquare).obj Y))
      ((ActPara.mapPseudofunctor msq.toActionSquare).obj (ActPara.tensorObj X Y)) :=
  ActPara.liftEquiv (μIso G X.as Y.as)

theorem paraTensorEquiv_def {G : D ⥤ D'} [G.Monoidal] (msq : MonoidalActionSquare F G)
    (X Y : ActPara A D) :
    msq.paraTensorEquiv X Y = ActPara.liftEquiv (μIso G X.as Y.as) := rfl
@[simp] theorem paraTensorEquiv_hom {G : D ⥤ D'} [G.Monoidal] (msq : MonoidalActionSquare F G)
    (X Y : ActPara A D) :
    (msq.paraTensorEquiv X Y).hom = msq.paraTensor X Y := rfl
@[simp] theorem paraTensorEquiv_inv {G : D ⥤ D'} [G.Monoidal] (msq : MonoidalActionSquare F G)
    (X Y : ActPara A D) :
    (msq.paraTensorEquiv X Y).inv = ActPara.liftHom (δ G X.as Y.as) := rfl

end ParaMonoidalComparisons

end MonoidalActionSquare

/-! ### Section 5: Concrete non-vacuity witness -/

namespace ActPara

/-- Concrete strong monoidal action square witness on `Type 0` induced by the identity monoidal
natural transformation on `𝟭 (Type 0) ⋙ 𝟭 (Type 0)`. -/
noncomputable def typeActSquareWitness :
    MonoidalActionSquare (𝟭 (Type 0))
      (ActByFunctor.mapFunctor (𝟭 (Type 0)) (𝟭 (Type 0)) (𝟭 (Type 0))) :=
  actionSquareOfMonoidalNatTrans (𝟭 (Type 0)) (𝟭 (Type 0)) (𝟭 (Type 0)) (𝟭 (Type 0))
    (𝟙 (𝟭 (Type 0) ⋙ 𝟭 (Type 0)))

theorem typeActSquareWitness_def :
    typeActSquareWitness =
      actionSquareOfMonoidalNatTrans (𝟭 (Type 0)) (𝟭 (Type 0)) (𝟭 (Type 0)) (𝟭 (Type 0))
        (𝟙 (𝟭 (Type 0) ⋙ 𝟭 (Type 0))) := rfl

/-- Non-degeneracy witness: the induced strict pseudofunctor on
`ActPara (Type 0) (ActByFunctor (𝟭 (Type 0)))` preserves the concrete addition 1-morphism
`typeAddHom` up to evaluation, and `typeActSquareWitness` is strong. -/
theorem typeActSquareWitness_strong_and_eval (p x : ℕ) :
    typeActSquareWitness.IsStrong ∧
      (show ℕ × ℕ ⟶ ℕ from
        ((mapStrictPseudofunctor typeActSquareWitness.toActionSquare).map typeAddHom).hom)
          (p, x) = p + x := by
  refine ⟨actionSquareOfMonoidalNatTrans_isStrong _ _ _ _ _, ?_⟩
  simp only [typeActSquareWitness_def, mapStrictPseudofunctor,
    mapPseudofunctor_map_hom, actionSquareOfMonoidalNatTrans_square,
    NatTrans.id_app, Functor.comp_obj, Functor.id_obj, id_whiskerRight,
    Category.id_comp, Functor.LaxMonoidal.id_μ, ActByFunctor.mapFunctor_map]
  exact typeAddHom_hom_apply (p, x)

end ActPara

end CategoryTheory
