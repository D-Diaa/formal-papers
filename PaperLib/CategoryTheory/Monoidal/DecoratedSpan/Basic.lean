module

public import PaperLib.CategoryTheory.Monoidal.Hypergraph
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Decorated Spans as Hypergraph Categories

This module formalizes the hypergraph category of decorated spans in the contravariant dual of
Fong's construction: given a Cartesian braided monoidal category `C` with pullbacks and a lax
braided monoidal functor `F : Cᵒᵖ ⥤ Type w`, morphisms from `X` to `Y` in `DecoratedSpan C F`
are isomorphism classes of spans `X ← A → Y` equipped with a decoration `d ∈ F(A)`.

- `DecoratedSpan`, `DecoratedSpan.PreHom`, `DecoratedSpan.PreHom.Equiv`: objects, decorated
  pre-morphisms, and span-apex isomorphism equivalence.
- `DecoratedSpan.emptyDec`, `DecoratedSpan.map_emptyDec`, `DecoratedSpan.emptyDec_tensor`,
  `DecoratedSpan.mu_right_emptyDec`, `DecoratedSpan.mu_left_emptyDec`: empty decorations on
  objects induced by `ε F` and unitality identities under `μ F`.
- Quotient-free morphism API (`homMk`, `ofSpanDec`, `liftHom`, `liftHom₂`, `induction_on`,
  `homMk_eq_iff`, `homMk_eq_of_iso`, `homMk_comp`, `homMk_comp_eq_of_isPullback`, `pureMap`,
  `pureMapOp`).
- `Category`, `MonoidalCategory`, `BraidedCategory`, `SymmetricCategory`, and `HypergraphCategory`
  instances on `DecoratedSpan C F`, together with explicit span descriptions of `frobOne`,
  `frobMul`, `frobCounit`, `frobComul`, and `n`-ary Frobenius spiders via `iterDiag`.

Verified using only standard Lean axioms.

## Main declarations

- `CategoryTheory.DecoratedSpan`, `CategoryTheory.DecoratedSpan.PreHom`,
  `CategoryTheory.DecoratedSpan.PreHom.Equiv`, `CategoryTheory.DecoratedSpan.emptyDec`
- `CategoryTheory.DecoratedSpan.homMk`, `CategoryTheory.DecoratedSpan.ofSpanDec`,
  `CategoryTheory.DecoratedSpan.liftHom`, `CategoryTheory.DecoratedSpan.induction_on`,
  `CategoryTheory.DecoratedSpan.homMk_comp_eq_of_isPullback`
- `CategoryTheory.DecoratedSpan.pureMap`, `CategoryTheory.DecoratedSpan.pureMapOp`,
  `CategoryTheory.DecoratedSpan.instMonoidalCategory`,
  `CategoryTheory.DecoratedSpan.instBraidedCategory`,
  `CategoryTheory.DecoratedSpan.instSymmetricCategory`,
  `CategoryTheory.DecoratedSpan.instHypergraphCategory`
- `CategoryTheory.DecoratedSpan.iterDiag`, `CategoryTheory.DecoratedSpan.frobComulPow_eq_homMk`,
  `CategoryTheory.DecoratedSpan.frobMulPow_eq_homMk`
-/

public section

universe v u w

namespace CategoryTheory

open MonoidalCategory BraidedCategory CartesianMonoidalCategory Opposite
open Functor.LaxMonoidal

/-- An object of the decorated span category `DecoratedSpan C F` is an object `of : C`. -/
@[ext]
structure DecoratedSpan (C : Type u) [Category.{v} C] (F : Cᵒᵖ ⥤ Type w) : Type u where
  /-- The underlying object in `C`. -/
  of : C

namespace DecoratedSpan

@[simp]
theorem mk_of {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type w} (X : C) :
    (DecoratedSpan.mk (C := C) (F := F) X).of = X := by rfl

@[simp]
theorem mk_of_eta {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type w} (X : DecoratedSpan C F) :
    DecoratedSpan.mk X.of = X := by rfl

section EmptyDec

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
variable (F : Cᵒᵖ ⥤ Type w) [F.LaxMonoidal]

/-- The canonical empty decoration on an object `A : C`, obtained by pulling back `ε F PUnit.unit`
along the unique morphism `toUnit A : A ⟶ 𝟙_ C`. -/
def emptyDec (A : C) : F.obj (op A) :=
  F.map (toUnit A).op (ε F PUnit.unit)

/-- Definitional unfolding of `DecoratedSpan.emptyDec`. -/
theorem emptyDec_def (A : C) :
    emptyDec F A = F.map (toUnit A).op (ε F PUnit.unit) := by rfl

variable {F}

/-- Empty decorations are preserved by pulling back along arbitrary morphisms in `C`. -/
theorem map_emptyDec {Z A : C} (h : Z ⟶ A) :
    F.map h.op (emptyDec F A) = emptyDec F Z := by
  rw [emptyDec_def, emptyDec_def]
  change (F.map (toUnit A).op ≫ F.map h.op) (ε F PUnit.unit) = _
  rw [← F.map_comp, ← op_comp, comp_toUnit]

/-- Multiplying two empty decorations via `μ F` yields the empty decoration on the product. -/
theorem emptyDec_tensor (A B : C) :
    μ F (op A) (op B) (emptyDec F A, emptyDec F B) = emptyDec F (A ⊗ B) := by
  have hu := congrArg (fun k ↦ k (ε F PUnit.unit)) (left_unitality_inv F (op (𝟙_ C)))
  change μ F (op (𝟙_ C)) (op (𝟙_ C)) (ε F PUnit.unit, ε F PUnit.unit) =
    F.map (λ_ (op (𝟙_ C))).inv (ε F PUnit.unit) at hu
  have hε :
      μ F (op (𝟙_ C)) (op (𝟙_ C)) (ε F PUnit.unit, ε F PUnit.unit) =
        F.map (λ_ (𝟙_ C)).hom.op (ε F PUnit.unit) := by
    simpa [op_hom_leftUnitor] using hu
  have hnat := congrArg (fun k ↦ k (ε F PUnit.unit, ε F PUnit.unit))
    (μ_natural F (toUnit A).op (toUnit B).op)
  change μ F (op A) (op B) (emptyDec F A, emptyDec F B) =
    F.map ((toUnit A).op ⊗ₘ (toUnit B).op)
      (μ F (op (𝟙_ C)) (op (𝟙_ C)) (ε F PUnit.unit, ε F PUnit.unit)) at hnat
  rw [hnat, hε]
  change (F.map (λ_ (𝟙_ C)).hom.op ≫ F.map ((toUnit A).op ⊗ₘ (toUnit B).op)) (ε F PUnit.unit) = _
  rw [← F.map_comp, ← op_tensorHom, ← op_comp,
    toUnit_unique ((toUnit A ⊗ₘ toUnit B) ≫ (λ_ (𝟙_ C)).hom) (toUnit (A ⊗ B)), ← emptyDec_def]

/-- Pulling back `μ F (op A) (op B) (d, emptyDec F B)` along `lift p₁ p₂` yields
`F.map p₁.op d`. -/
theorem mu_right_emptyDec_lift {P A B : C} (d : F.obj (op A)) (p₁ : P ⟶ A) (p₂ : P ⟶ B) :
    F.map (lift p₁ p₂).op (μ F (op A) (op B) (d, emptyDec F B)) = F.map p₁.op d := by
  have hnat := congrArg (fun k ↦ k (d, ε F PUnit.unit))
    (μ_natural_right F (op A) (toUnit B).op)
  have hu := congrArg (fun k ↦ k d) (right_unitality_inv F (op A))
  change μ F (op A) (op B) (d, emptyDec F B) =
    F.map (op A ◁ (toUnit B).op) (μ F (op A) (op (𝟙_ C)) (d, ε F PUnit.unit)) at hnat
  change μ F (op A) (op (𝟙_ C)) (d, ε F PUnit.unit) = F.map (ρ_ (op A)).inv d at hu
  rw [hnat, hu]
  change (F.map (ρ_ (op A)).inv ≫ F.map (op A ◁ (toUnit B).op) ≫ F.map (lift p₁ p₂).op) d = _
  rw [← F.map_comp, ← F.map_comp, ← op_hom_rightUnitor, ← op_whiskerLeft, ← op_comp, ← op_comp,
    lift_whiskerLeft, lift_rightUnitor_hom]

/-- Right unitality of `μ F` against `emptyDec F B`. -/
theorem mu_right_emptyDec {A B : C} (d : F.obj (op A)) (r : A ⟶ B) :
    F.map (lift (𝟙 A) r).op (μ F (op A) (op B) (d, emptyDec F B)) = d := by
  rw [mu_right_emptyDec_lift, op_id, F.map_id, types_id_apply]

/-- Pulling back `μ F (op A) (op B) (emptyDec F A, d)` along `lift p₁ p₂` yields
`F.map p₂.op d`. -/
theorem mu_left_emptyDec_lift {P A B : C} (d : F.obj (op B)) (p₁ : P ⟶ A) (p₂ : P ⟶ B) :
    F.map (lift p₁ p₂).op (μ F (op A) (op B) (emptyDec F A, d)) = F.map p₂.op d := by
  have hnat := congrArg (fun k ↦ k (ε F PUnit.unit, d))
    (μ_natural_left F (toUnit A).op (op B))
  have hu := congrArg (fun k ↦ k d) (left_unitality_inv F (op B))
  change μ F (op A) (op B) (emptyDec F A, d) =
    F.map ((toUnit A).op ▷ op B) (μ F (op (𝟙_ C)) (op B) (ε F PUnit.unit, d)) at hnat
  change μ F (op (𝟙_ C)) (op B) (ε F PUnit.unit, d) = F.map (λ_ (op B)).inv d at hu
  rw [hnat, hu]
  change (F.map (λ_ (op B)).inv ≫ F.map ((toUnit A).op ▷ op B) ≫ F.map (lift p₁ p₂).op) d = _
  rw [← F.map_comp, ← F.map_comp, ← op_hom_leftUnitor, ← op_whiskerRight, ← op_comp, ← op_comp,
    lift_whiskerRight, lift_leftUnitor_hom]

/-- Left unitality of `μ F` against `emptyDec F A`. -/
theorem mu_left_emptyDec {A B : C} (d : F.obj (op B)) (l : B ⟶ A) :
    F.map (lift l (𝟙 B)).op (μ F (op A) (op B) (emptyDec F A, d)) = d := by
  rw [mu_left_emptyDec_lift, op_id, F.map_id, types_id_apply]

end EmptyDec

section PreHomSection

variable {C : Type u} [Category.{v} C]

/-- A decorated pre-morphism from `X` to `Y` in `C` with respect to `F : Cᵒᵖ ⥤ Type w` consists
of an apex `apex : C`, span legs `l : apex ⟶ X` and `r : apex ⟶ Y`, and a decoration
`dec : F.obj (op apex)`. -/
structure PreHom (F : Cᵒᵖ ⥤ Type w) (X Y : C) : Type (max u v w) where
  /-- The apex object of the span. -/
  apex : C
  /-- The left leg `apex ⟶ X`. -/
  l : apex ⟶ X
  /-- The right leg `apex ⟶ Y`. -/
  r : apex ⟶ Y
  /-- The decoration element in `F.obj (op apex)`. -/
  dec : F.obj (op apex)

namespace PreHom

section Equivalence

variable {F : Cᵒᵖ ⥤ Type w} {X Y : C}

/-- Two decorated pre-morphisms `S₁, S₂ : PreHom F X Y` are equivalent when there is an
isomorphism `e : S₁.apex ≅ S₂.apex` intertwining the legs and pulling `S₂.dec` back to
`S₁.dec`. -/
@[expose]
def Equiv (S₁ S₂ : PreHom F X Y) : Prop :=
  ∃ e : S₁.apex ≅ S₂.apex,
    e.hom ≫ S₂.l = S₁.l ∧ e.hom ≫ S₂.r = S₁.r ∧ F.map e.hom.op S₂.dec = S₁.dec

/-- Definitional unfolding of `PreHom.Equiv`. -/
theorem equiv_iff (S₁ S₂ : PreHom F X Y) :
    Equiv S₁ S₂ ↔
      ∃ e : S₁.apex ≅ S₂.apex,
        e.hom ≫ S₂.l = S₁.l ∧ e.hom ≫ S₂.r = S₁.r ∧ F.map e.hom.op S₂.dec = S₁.dec :=
  Iff.rfl

theorem equiv_refl (S : PreHom F X Y) : Equiv S S :=
  ⟨Iso.refl S.apex, Category.id_comp S.l, Category.id_comp S.r, by simp⟩

theorem equiv_symm {S₁ S₂ : PreHom F X Y} (h : Equiv S₁ S₂) : Equiv S₂ S₁ := by
  obtain ⟨e, hl, hr, hd⟩ := h
  refine ⟨e.symm, by simp [← hl], by simp [← hr], ?_⟩
  rw [← hd]
  change (F.map e.hom.op ≫ F.map e.inv.op) S₂.dec = S₂.dec
  rw [← F.map_comp, ← op_comp, Iso.inv_hom_id, op_id, F.map_id, types_id_apply]

theorem equiv_trans {S₁ S₂ S₃ : PreHom F X Y} (h₁₂ : Equiv S₁ S₂) (h₂₃ : Equiv S₂ S₃) :
    Equiv S₁ S₃ := by
  obtain ⟨e₁, hl₁, hr₁, hd₁⟩ := h₁₂
  obtain ⟨e₂, hl₂, hr₂, hd₂⟩ := h₂₃
  refine ⟨e₁ ≪≫ e₂, by simp [hl₂, hl₁], by simp [hr₂, hr₁], ?_⟩
  change F.map (e₂.hom.op ≫ e₁.hom.op) S₃.dec = S₁.dec
  rw [F.map_comp, types_comp_apply, hd₂, hd₁]

end Equivalence

/-- The setoid of decorated pre-morphisms under span isomorphism equivalence. -/
@[expose]
def preHomSetoid (F : Cᵒᵖ ⥤ Type w) (X Y : C) : Setoid (PreHom F X Y) where
  r := Equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

/-- The identity decorated pre-morphism on `X : C`, carrying the empty decoration. -/
@[expose]
def id [CartesianMonoidalCategory C] {F : Cᵒᵖ ⥤ Type w} [F.LaxMonoidal] (X : C) :
    PreHom F X X where
  apex := X
  l := 𝟙 X
  r := 𝟙 X
  dec := emptyDec F X

@[simp] theorem id_apex [CartesianMonoidalCategory C] {F : Cᵒᵖ ⥤ Type w} [F.LaxMonoidal]
    (X : C) : (PreHom.id (F := F) X).apex = X := rfl

@[simp] theorem id_l [CartesianMonoidalCategory C] {F : Cᵒᵖ ⥤ Type w} [F.LaxMonoidal]
    (X : C) : (PreHom.id (F := F) X).l = 𝟙 X := rfl

@[simp] theorem id_r [CartesianMonoidalCategory C] {F : Cᵒᵖ ⥤ Type w} [F.LaxMonoidal]
    (X : C) : (PreHom.id (F := F) X).r = 𝟙 X := rfl

@[simp] theorem id_dec [CartesianMonoidalCategory C] {F : Cᵒᵖ ⥤ Type w} [F.LaxMonoidal]
    (X : C) : (PreHom.id (F := F) X).dec = emptyDec F X := rfl

/-- Composition of decorated pre-morphisms via pullback of the middle cospan legs and `μ F`. -/
@[expose]
noncomputable def comp [CartesianMonoidalCategory C] [Limits.HasPullbacks C]
    {F : Cᵒᵖ ⥤ Type w} [F.LaxMonoidal] {X Y Z : C} (S₁ : PreHom F X Y) (S₂ : PreHom F Y Z) :
    PreHom F X Z where
  apex := Limits.pullback S₁.r S₂.l
  l := Limits.pullback.fst S₁.r S₂.l ≫ S₁.l
  r := Limits.pullback.snd S₁.r S₂.l ≫ S₂.r
  dec :=
    F.map (lift (Limits.pullback.fst S₁.r S₂.l) (Limits.pullback.snd S₁.r S₂.l)).op
      (μ F (op S₁.apex) (op S₂.apex) (S₁.dec, S₂.dec))

@[simp] theorem comp_apex [CartesianMonoidalCategory C] [Limits.HasPullbacks C]
    {F : Cᵒᵖ ⥤ Type w} [F.LaxMonoidal] {X Y Z : C} (S₁ : PreHom F X Y) (S₂ : PreHom F Y Z) :
    (PreHom.comp S₁ S₂).apex = Limits.pullback S₁.r S₂.l := rfl

@[simp] theorem comp_l [CartesianMonoidalCategory C] [Limits.HasPullbacks C]
    {F : Cᵒᵖ ⥤ Type w} [F.LaxMonoidal] {X Y Z : C} (S₁ : PreHom F X Y) (S₂ : PreHom F Y Z) :
    (PreHom.comp S₁ S₂).l = Limits.pullback.fst S₁.r S₂.l ≫ S₁.l := rfl

@[simp] theorem comp_r [CartesianMonoidalCategory C] [Limits.HasPullbacks C]
    {F : Cᵒᵖ ⥤ Type w} [F.LaxMonoidal] {X Y Z : C} (S₁ : PreHom F X Y) (S₂ : PreHom F Y Z) :
    (PreHom.comp S₁ S₂).r = Limits.pullback.snd S₁.r S₂.l ≫ S₂.r := rfl

@[simp] theorem comp_dec [CartesianMonoidalCategory C] [Limits.HasPullbacks C]
    {F : Cᵒᵖ ⥤ Type w} [F.LaxMonoidal] {X Y Z : C} (S₁ : PreHom F X Y) (S₂ : PreHom F Y Z) :
    (PreHom.comp S₁ S₂).dec =
      F.map (lift (Limits.pullback.fst S₁.r S₂.l) (Limits.pullback.snd S₁.r S₂.l)).op
        (μ F (op S₁.apex) (op S₂.apex) (S₁.dec, S₂.dec)) := rfl

/-- Monoidal tensor product of decorated pre-morphisms via `⊗ₘ` on legs and `μ F` on
decorations. -/
@[expose]
def tensor [CartesianMonoidalCategory C] {F : Cᵒᵖ ⥤ Type w} [F.LaxMonoidal]
    {X₁ Y₁ X₂ Y₂ : C} (S₁ : PreHom F X₁ Y₁) (S₂ : PreHom F X₂ Y₂) :
    PreHom F (X₁ ⊗ X₂) (Y₁ ⊗ Y₂) where
  apex := S₁.apex ⊗ S₂.apex
  l := S₁.l ⊗ₘ S₂.l
  r := S₁.r ⊗ₘ S₂.r
  dec := μ F (op S₁.apex) (op S₂.apex) (S₁.dec, S₂.dec)

@[simp] theorem tensor_apex [CartesianMonoidalCategory C] {F : Cᵒᵖ ⥤ Type w} [F.LaxMonoidal]
    {X₁ Y₁ X₂ Y₂ : C} (S₁ : PreHom F X₁ Y₁) (S₂ : PreHom F X₂ Y₂) :
    (PreHom.tensor S₁ S₂).apex = S₁.apex ⊗ S₂.apex := rfl

@[simp] theorem tensor_l [CartesianMonoidalCategory C] {F : Cᵒᵖ ⥤ Type w} [F.LaxMonoidal]
    {X₁ Y₁ X₂ Y₂ : C} (S₁ : PreHom F X₁ Y₁) (S₂ : PreHom F X₂ Y₂) :
    (PreHom.tensor S₁ S₂).l = S₁.l ⊗ₘ S₂.l := rfl

@[simp] theorem tensor_r [CartesianMonoidalCategory C] {F : Cᵒᵖ ⥤ Type w} [F.LaxMonoidal]
    {X₁ Y₁ X₂ Y₂ : C} (S₁ : PreHom F X₁ Y₁) (S₂ : PreHom F X₂ Y₂) :
    (PreHom.tensor S₁ S₂).r = S₁.r ⊗ₘ S₂.r := rfl

@[simp] theorem tensor_dec [CartesianMonoidalCategory C] {F : Cᵒᵖ ⥤ Type w} [F.LaxMonoidal]
    {X₁ Y₁ X₂ Y₂ : C} (S₁ : PreHom F X₁ Y₁) (S₂ : PreHom F X₂ Y₂) :
    (PreHom.tensor S₁ S₂).dec = μ F (op S₁.apex) (op S₂.apex) (S₁.dec, S₂.dec) := rfl

theorem comp_equiv_of_isPullback
    [CartesianMonoidalCategory C] [Limits.HasPullbacks C] {F : Cᵒᵖ ⥤ Type w} [F.LaxMonoidal]
    {X Y Z : C} (S₁ : PreHom F X Y) (S₂ : PreHom F Y Z)
    {P : C} (p₁ : P ⟶ S₁.apex) (p₂ : P ⟶ S₂.apex) (hp : IsPullback p₁ p₂ S₁.r S₂.l) :
    Equiv (PreHom.comp S₁ S₂)
      ⟨P, p₁ ≫ S₁.l, p₂ ≫ S₂.r,
        F.map (lift p₁ p₂).op (μ F (op S₁.apex) (op S₂.apex) (S₁.dec, S₂.dec))⟩ := by
  refine ⟨hp.isoPullback.symm, by simp [← Category.assoc], by simp [← Category.assoc], ?_⟩
  change (F.map (lift p₁ p₂).op ≫ F.map hp.isoPullback.inv.op) _ = _
  rw [← F.map_comp, ← op_comp, comp_lift, IsPullback.isoPullback_inv_fst,
    IsPullback.isoPullback_inv_snd]
  rfl

theorem comp_equiv_comp
    [CartesianMonoidalCategory C] [Limits.HasPullbacks C] {F : Cᵒᵖ ⥤ Type w} [F.LaxMonoidal]
    {X Y Z : C} {S₁ S₁' : PreHom F X Y} {S₂ S₂' : PreHom F Y Z}
    (h₁ : Equiv S₁ S₁') (h₂ : Equiv S₂ S₂') :
    Equiv (PreHom.comp S₁ S₂) (PreHom.comp S₁' S₂') := by
  obtain ⟨e₁, hl₁, hr₁, hd₁⟩ := h₁
  obtain ⟨e₂, hl₂, hr₂, hd₂⟩ := h₂
  have hp : IsPullback (Limits.pullback.fst S₁.r S₂.l ≫ e₁.hom)
      (Limits.pullback.snd S₁.r S₂.l ≫ e₂.hom) S₁'.r S₂'.l :=
    (IsPullback.of_hasPullback S₁.r S₂.l).of_iso (Iso.refl _) e₁ e₂ (Iso.refl Y)
      (by simp) (by simp) (by simp [← hr₁]) (by simp [← hl₂])
  refine equiv_trans ?_ (equiv_symm (comp_equiv_of_isPullback S₁' S₂' _ _ hp))
  refine ⟨Iso.refl _, by simp [Category.assoc, hl₁], by simp [Category.assoc, hr₂], ?_⟩
  have hnat := congrArg (fun k ↦ k (S₁'.dec, S₂'.dec)) (μ_natural F e₁.hom.op e₂.hom.op)
  change μ F (op S₁.apex) (op S₂.apex) (F.map e₁.hom.op S₁'.dec, F.map e₂.hom.op S₂'.dec) =
    F.map (e₁.hom.op ⊗ₘ e₂.hom.op) (μ F (op S₁'.apex) (op S₂'.apex) (S₁'.dec, S₂'.dec)) at hnat
  change F.map (𝟙 _) (F.map (lift (Limits.pullback.fst S₁.r S₂.l ≫ e₁.hom)
      (Limits.pullback.snd S₁.r S₂.l ≫ e₂.hom)).op
    (μ F (op S₁'.apex) (op S₂'.apex) (S₁'.dec, S₂'.dec))) =
    F.map (lift (Limits.pullback.fst S₁.r S₂.l) (Limits.pullback.snd S₁.r S₂.l)).op
      (μ F (op S₁.apex) (op S₂.apex) (S₁.dec, S₂.dec))
  rw [F.map_id, types_id_apply, ← hd₁, ← hd₂, hnat]
  change _ = (F.map (e₁.hom.op ⊗ₘ e₂.hom.op) ≫
      F.map (lift (Limits.pullback.fst S₁.r S₂.l) (Limits.pullback.snd S₁.r S₂.l)).op) _
  rw [← F.map_comp, ← op_tensorHom, ← op_comp, lift_map]

theorem tensor_equiv_tensor [CartesianMonoidalCategory C] {F : Cᵒᵖ ⥤ Type w} [F.LaxMonoidal]
    {X₁ Y₁ X₂ Y₂ : C} {S₁ S₁' : PreHom F X₁ Y₁} {S₂ S₂' : PreHom F X₂ Y₂}
    (h₁ : Equiv S₁ S₁') (h₂ : Equiv S₂ S₂') :
    Equiv (PreHom.tensor S₁ S₂) (PreHom.tensor S₁' S₂') := by
  obtain ⟨e₁, hl₁, hr₁, hd₁⟩ := h₁
  obtain ⟨e₂, hl₂, hr₂, hd₂⟩ := h₂
  refine ⟨e₁ ⊗ᵢ e₂, by simp [tensorHom_comp_tensorHom, hl₁, hl₂],
    by simp [tensorHom_comp_tensorHom, hr₁, hr₂], ?_⟩
  have hnat := congrArg (fun k ↦ k (S₁'.dec, S₂'.dec)) (μ_natural F e₁.hom.op e₂.hom.op)
  change μ F (op S₁.apex) (op S₂.apex) (F.map e₁.hom.op S₁'.dec, F.map e₂.hom.op S₂'.dec) =
    F.map (e₁.hom.op ⊗ₘ e₂.hom.op) (μ F (op S₁'.apex) (op S₂'.apex) (S₁'.dec, S₂'.dec)) at hnat
  dsimp only [tensor_dec]
  rw [← hd₁, ← hd₂, hnat, ← op_tensorHom]; rfl

end PreHom

end PreHomSection

section Category

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [Limits.HasPullbacks C]
variable {F : Cᵒᵖ ⥤ Type w} [F.LaxMonoidal]

private theorem preHom_id_comp {X Y : C} (S : PreHom F X Y) :
    PreHom.Equiv (PreHom.comp (PreHom.id X) S) S := by
  refine PreHom.equiv_trans
    (PreHom.comp_equiv_of_isPullback (PreHom.id X) S S.l (𝟙 S.apex) IsPullback.of_id_snd)
    ⟨Iso.refl _, by simp, by simp, ?_⟩
  rw [Iso.refl_hom, op_id, F.map_id, types_id_apply]
  exact (mu_left_emptyDec S.dec S.l).symm

private theorem preHom_comp_id {X Y : C} (S : PreHom F X Y) :
    PreHom.Equiv (PreHom.comp S (PreHom.id Y)) S := by
  refine PreHom.equiv_trans
    (PreHom.comp_equiv_of_isPullback S (PreHom.id Y) (𝟙 S.apex) S.r IsPullback.of_id_fst)
    ⟨Iso.refl _, by simp, by simp, ?_⟩
  rw [Iso.refl_hom, op_id, F.map_id, types_id_apply]
  exact (mu_right_emptyDec S.dec S.r).symm

private theorem preHom_assoc {W X Y Z : C}
    (S₁ : PreHom F W X) (S₂ : PreHom F X Y) (S₃ : PreHom F Y Z) :
    PreHom.Equiv (PreHom.comp (PreHom.comp S₁ S₂) S₃)
      (PreHom.comp S₁ (PreHom.comp S₂ S₃)) := by
  let p₁₂ := Limits.pullback.fst S₁.r S₂.l
  let q₁₂ := Limits.pullback.snd S₁.r S₂.l
  let p₂₃ := Limits.pullback.fst S₂.r S₃.l
  let q₂₃ := Limits.pullback.snd S₂.r S₃.l
  let pL := Limits.pullback.fst (q₁₂ ≫ S₂.r) S₃.l
  let qL := Limits.pullback.snd (q₁₂ ≫ S₂.r) S₃.l
  have hs₁ : IsPullback p₁₂ q₁₂ S₁.r S₂.l := IsPullback.of_hasPullback S₁.r S₂.l
  have hs₂ : IsPullback pL qL (q₁₂ ≫ S₂.r) S₃.l := IsPullback.of_hasPullback (q₁₂ ≫ S₂.r) S₃.l
  have hs₃ : IsPullback p₂₃ q₂₃ S₂.r S₃.l := IsPullback.of_hasPullback S₂.r S₃.l
  let m₂₃ := hs₃.lift (pL ≫ q₁₂) qL (by rw [Category.assoc]; exact hs₂.w)
  have hbot : IsPullback pL m₂₃ q₁₂ p₂₃ :=
    IsPullback.of_bot (by simpa [m₂₃] using hs₂) (by simp [m₂₃]) hs₃
  have hpaste : IsPullback (pL ≫ p₁₂) m₂₃ S₁.r (p₂₃ ≫ S₂.l) :=
    IsPullback.paste_horiz hbot hs₁
  dsimp only [PreHom.Equiv, PreHom.comp]
  refine ⟨hpaste.isoPullback, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hpaste.isoPullback_hom_fst, Category.assoc]
  · rw [← Category.assoc, hpaste.isoPullback_hom_snd, ← Category.assoc]
    exact congrArg (· ≫ S₃.r) (hs₃.lift_snd _ _ _)
  · have hpullR :
        (F.map (lift (Limits.pullback.fst S₁.r (p₂₃ ≫ S₂.l))
          (Limits.pullback.snd S₁.r (p₂₃ ≫ S₂.l))).op ≫ F.map hpaste.isoPullback.hom.op) =
          F.map (lift (pL ≫ p₁₂) m₂₃).op := by
      rw [← F.map_comp, ← op_comp, comp_lift, hpaste.isoPullback_hom_fst,
        hpaste.isoPullback_hom_snd]
    have hnatR := congrArg (fun k ↦ k (S₁.dec, μ F (op S₂.apex) (op S₃.apex) (S₂.dec, S₃.dec)))
      (μ_natural_right F (op S₁.apex) (lift p₂₃ q₂₃).op)
    have hnatL := congrArg (fun k ↦ k (μ F (op S₁.apex) (op S₂.apex) (S₁.dec, S₂.dec), S₃.dec))
      (μ_natural_left F (lift p₁₂ q₁₂).op (op S₃.apex))
    have hassoc := congrArg (fun k ↦ k ((S₁.dec, S₂.dec), S₃.dec))
      (Functor.LaxMonoidal.associativity F (op S₁.apex) (op S₂.apex) (op S₃.apex))
    change (F.map (lift (Limits.pullback.fst S₁.r (p₂₃ ≫ S₂.l))
        (Limits.pullback.snd S₁.r (p₂₃ ≫ S₂.l))).op ≫ F.map hpaste.isoPullback.hom.op) _ =
      F.map (lift pL qL).op _
    change μ F (op S₁.apex) (op (Limits.pullback S₂.r S₃.l))
        (S₁.dec, F.map (lift p₂₃ q₂₃).op (μ F (op S₂.apex) (op S₃.apex) (S₂.dec, S₃.dec))) =
      F.map (op S₁.apex ◁ (lift p₂₃ q₂₃).op)
        (μ F (op S₁.apex) (op (S₂.apex ⊗ S₃.apex))
          (S₁.dec, μ F (op S₂.apex) (op S₃.apex) (S₂.dec, S₃.dec))) at hnatR
    change μ F (op (Limits.pullback S₁.r S₂.l)) (op S₃.apex)
        (F.map (lift p₁₂ q₁₂).op (μ F (op S₁.apex) (op S₂.apex) (S₁.dec, S₂.dec)), S₃.dec) =
      F.map ((lift p₁₂ q₁₂).op ▷ op S₃.apex)
        (μ F (op (S₁.apex ⊗ S₂.apex)) (op S₃.apex)
          (μ F (op S₁.apex) (op S₂.apex) (S₁.dec, S₂.dec), S₃.dec)) at hnatL
    change F.map (α_ (op S₁.apex) (op S₂.apex) (op S₃.apex)).hom
        (μ F (op (S₁.apex ⊗ S₂.apex)) (op S₃.apex)
          (μ F (op S₁.apex) (op S₂.apex) (S₁.dec, S₂.dec), S₃.dec)) =
      μ F (op S₁.apex) (op (S₂.apex ⊗ S₃.apex))
        (S₁.dec, μ F (op S₂.apex) (op S₃.apex) (S₂.dec, S₃.dec)) at hassoc
    rw [hpullR, hnatR, hnatL, ← hassoc]
    change (F.map (α_ (op S₁.apex) (op S₂.apex) (op S₃.apex)).hom ≫
        F.map (op S₁.apex ◁ (lift p₂₃ q₂₃).op) ≫ F.map (lift (pL ≫ p₁₂) m₂₃).op) _ =
      (F.map ((lift p₁₂ q₁₂).op ▷ op S₃.apex) ≫ F.map (lift pL qL).op) _
    rw [← F.map_comp, ← F.map_comp, ← F.map_comp, ← op_inv_associator, ← op_whiskerLeft,
      ← op_whiskerRight, ← op_comp, ← op_comp, ← op_comp]
    congr 1
    refine congrArg (fun h : _ ⟶ ((S₁.apex ⊗ S₂.apex) ⊗ S₃.apex) ↦
      ConcreteCategory.hom (F.map (Quiver.Hom.op h))) ?_
    rw [lift_whiskerLeft, lift_whiskerRight]
    have hm1 : m₂₃ ≫ p₂₃ = pL ≫ q₁₂ := by simp [m₂₃]
    have hm2 : m₂₃ ≫ q₂₃ = qL := by simp [m₂₃]
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [hm1]
    · simp [hm2]

/-- The category of decorated spans `DecoratedSpan C F`, whose morphisms are span-isomorphism
classes of decorated pre-morphisms. -/
noncomputable instance instCategory : Category.{max u v w} (DecoratedSpan C F) where
  Hom X Y := Quotient (PreHom.preHomSetoid F X.of Y.of)
  id X := Quotient.mk _ (PreHom.id X.of)
  comp f g := Quotient.lift₂ (fun S₁ S₂ ↦ Quotient.mk _ (PreHom.comp S₁ S₂))
    (fun _ _ _ _ h₁ h₂ ↦ Quotient.sound (PreHom.comp_equiv_comp h₁ h₂)) f g
  id_comp := private fun f ↦ Quotient.inductionOn f fun S ↦ Quotient.sound (preHom_id_comp S)
  comp_id := private fun f ↦ Quotient.inductionOn f fun S ↦ Quotient.sound (preHom_comp_id S)
  assoc := private fun f g h ↦ Quotient.inductionOn₃ f g h fun S₁ S₂ S₃ ↦
    Quotient.sound (preHom_assoc S₁ S₂ S₃)

/-- Quotient constructor sending a decorated pre-morphism `PreHom F X.of Y.of` to a morphism
`X ⟶ Y` in `DecoratedSpan C F`. -/
def homMk {X Y : DecoratedSpan C F} (S : PreHom F X.of Y.of) : X ⟶ Y :=
  Quotient.mk (PreHom.preHomSetoid F X.of Y.of) S

/-- Convenience constructor for a morphism `X ⟶ Y` in `DecoratedSpan C F` from an apex `A`, legs
`l : A ⟶ X.of` and `r : A ⟶ Y.of`, and decoration `d : F.obj (op A)`. -/
def ofSpanDec {X Y : DecoratedSpan C F} (A : C) (l : A ⟶ X.of) (r : A ⟶ Y.of)
    (d : F.obj (op A)) : X ⟶ Y :=
  homMk ⟨A, l, r, d⟩

@[simp]
theorem ofSpanDec_eq_homMk {X Y : DecoratedSpan C F} (A : C) (l : A ⟶ X.of) (r : A ⟶ Y.of)
    (d : F.obj (op A)) :
    ofSpanDec (X := X) (Y := Y) A l r d = homMk ⟨A, l, r, d⟩ := by rfl

/-- Two morphisms `homMk S₁` and `homMk S₂` are equal if and only if `PreHom.Equiv S₁ S₂`. -/
theorem homMk_eq_iff {X Y : DecoratedSpan C F} (S₁ S₂ : PreHom F X.of Y.of) :
    homMk S₁ = homMk S₂ ↔ PreHom.Equiv S₁ S₂ :=
  Quotient.eq (r := PreHom.preHomSetoid F X.of Y.of)

/-- An isomorphism `e : S₁.apex ≅ S₂.apex` intertwining legs and decorations proves
`homMk S₁ = homMk S₂`. -/
theorem homMk_eq_of_iso {X Y : DecoratedSpan C F}
    {S₁ S₂ : PreHom F X.of Y.of} (e : S₁.apex ≅ S₂.apex)
    (hl : e.hom ≫ S₂.l = S₁.l) (hr : e.hom ≫ S₂.r = S₁.r)
    (hd : F.map e.hom.op S₂.dec = S₁.dec) :
    homMk S₁ = homMk S₂ :=
  (homMk_eq_iff S₁ S₂).mpr ⟨e, hl, hr, hd⟩

/-- Induction principle for morphisms in `DecoratedSpan C F`. -/
theorem induction_on {X Y : DecoratedSpan C F} {motive : (X ⟶ Y) → Prop}
    (f : X ⟶ Y) (h : ∀ S : PreHom F X.of Y.of, motive (homMk S)) : motive f :=
  Quotient.inductionOn f h

/-- Quotient-free eliminator out of morphisms `X ⟶ Y` in `DecoratedSpan C F`. -/
def liftHom {X Y : DecoratedSpan C F} {β : Type*}
    (f : PreHom F X.of Y.of → β)
    (hf : ∀ S₁ S₂ : PreHom F X.of Y.of, PreHom.Equiv S₁ S₂ → f S₁ = f S₂) :
    (X ⟶ Y) → β :=
  Quotient.lift f hf

@[simp]
theorem liftHom_homMk {X Y : DecoratedSpan C F} {β : Type*}
    (f : PreHom F X.of Y.of → β)
    (hf : ∀ S₁ S₂ : PreHom F X.of Y.of, PreHom.Equiv S₁ S₂ → f S₁ = f S₂)
    (S : PreHom F X.of Y.of) :
    liftHom f hf (homMk S) = f S := by rfl

/-- Binary quotient-free eliminator out of pairs of morphisms in `DecoratedSpan C F`. -/
def liftHom₂ {X₁ Y₁ X₂ Y₂ : DecoratedSpan C F} {β : Type*}
    (f : PreHom F X₁.of Y₁.of → PreHom F X₂.of Y₂.of → β)
    (hf : ∀ S₁ S₂ S₁' S₂', PreHom.Equiv S₁ S₁' → PreHom.Equiv S₂ S₂' → f S₁ S₂ = f S₁' S₂') :
    (X₁ ⟶ Y₁) → (X₂ ⟶ Y₂) → β :=
  Quotient.lift₂ f hf

@[simp]
theorem liftHom₂_homMk {X₁ Y₁ X₂ Y₂ : DecoratedSpan C F} {β : Type*}
    (f : PreHom F X₁.of Y₁.of → PreHom F X₂.of Y₂.of → β)
    (hf : ∀ S₁ S₂ S₁' S₂', PreHom.Equiv S₁ S₁' → PreHom.Equiv S₂ S₂' → f S₁ S₂ = f S₁' S₂')
    (S₁ : PreHom F X₁.of Y₁.of) (S₂ : PreHom F X₂.of Y₂.of) :
    liftHom₂ f hf (homMk S₁) (homMk S₂) = f S₁ S₂ := by rfl

/-- The identity morphism on `X : DecoratedSpan C F` as `homMk (PreHom.id X.of)`. -/
theorem id_eq_homMk (X : DecoratedSpan C F) : 𝟙 X = homMk (PreHom.id X.of) := by rfl

/-- Composition of `homMk` morphisms in terms of `PreHom.comp`. -/
theorem homMk_comp {X Y Z : DecoratedSpan C F}
    (S₁ : PreHom F X.of Y.of) (S₂ : PreHom F Y.of Z.of) :
    homMk S₁ ≫ homMk S₂ = homMk (PreHom.comp S₁ S₂) := by rfl

/-- Composition of `homMk S₁ ≫ homMk S₂` computed using any pullback square `IsPullback`. -/
theorem homMk_comp_eq_of_isPullback {X Y Z : DecoratedSpan C F}
    (S₁ : PreHom F X.of Y.of) (S₂ : PreHom F Y.of Z.of)
    {P : C} (p₁ : P ⟶ S₁.apex) (p₂ : P ⟶ S₂.apex) (hp : IsPullback p₁ p₂ S₁.r S₂.l) :
    homMk S₁ ≫ homMk S₂ =
      ofSpanDec P (p₁ ≫ S₁.l) (p₂ ≫ S₂.r)
        (F.map (lift p₁ p₂).op (μ F (op S₁.apex) (op S₂.apex) (S₁.dec, S₂.dec))) :=
  Quotient.sound (PreHom.comp_equiv_of_isPullback S₁ S₂ p₁ p₂ hp)

end Category

section PureMap

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [Limits.HasPullbacks C]
variable {F : Cᵒᵖ ⥤ Type w} [F.LaxMonoidal]

/-- Embed a morphism `f : X ⟶ Y` in `C` as a pure-function decorated span `X ←^{id} X →^f Y`
carrying the empty decoration `emptyDec F X`. -/
noncomputable def pureMap {X Y : C} (f : X ⟶ Y) :
    DecoratedSpan.mk (F := F) X ⟶ DecoratedSpan.mk (F := F) Y :=
  homMk ⟨X, 𝟙 X, f, emptyDec F X⟩

theorem pureMap_eq_homMk {X Y : C} (f : X ⟶ Y) :
    pureMap (F := F) f = homMk ⟨X, 𝟙 X, f, emptyDec F X⟩ := by rfl

/-- Embed a morphism `f : Y ⟶ X` in `C` contravariantly as a decorated span
`Y ←^f Y →^{id} Y` carrying the empty decoration `emptyDec F Y`. -/
noncomputable def pureMapOp {X Y : C} (f : Y ⟶ X) :
    DecoratedSpan.mk (F := F) X ⟶ DecoratedSpan.mk (F := F) Y :=
  homMk ⟨Y, f, 𝟙 Y, emptyDec F Y⟩

theorem pureMapOp_eq_homMk {X Y : C} (f : Y ⟶ X) :
    pureMapOp (F := F) f = homMk ⟨Y, f, 𝟙 Y, emptyDec F Y⟩ := by rfl

@[simp]
theorem pureMap_id (X : C) :
    pureMap (F := F) (𝟙 X) = 𝟙 (DecoratedSpan.mk (F := F) X) := by rfl

@[simp]
theorem pureMapOp_id (X : C) :
    pureMapOp (F := F) (𝟙 X) = 𝟙 (DecoratedSpan.mk (F := F) X) := by rfl

@[simp]
theorem pureMap_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pureMap (F := F) f ≫ pureMap (F := F) g = pureMap (F := F) (f ≫ g) := by
  rw [pureMap_eq_homMk, pureMap_eq_homMk, pureMap_eq_homMk,
    homMk_comp_eq_of_isPullback _ _ (𝟙 X) f IsPullback.of_id_fst]
  refine homMk_eq_of_iso (Iso.refl _) (by simp) (by simp) ?_
  rw [Iso.refl_hom, op_id, F.map_id, types_id_apply, mu_right_emptyDec_lift, op_id, F.map_id,
    types_id_apply]

@[simp]
theorem pureMapOp_comp {X Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y) :
    pureMapOp (F := F) f ≫ pureMapOp (F := F) g = pureMapOp (F := F) (g ≫ f) := by
  rw [pureMapOp_eq_homMk, pureMapOp_eq_homMk, pureMapOp_eq_homMk,
    homMk_comp_eq_of_isPullback _ _ g (𝟙 Z) IsPullback.of_id_snd]
  refine homMk_eq_of_iso (Iso.refl _) (by simp) (by simp) ?_
  rw [Iso.refl_hom, op_id, F.map_id, types_id_apply, mu_left_emptyDec_lift, op_id, F.map_id,
    types_id_apply]

/-- For an isomorphism `e : X ≅ Y`, `pureMap e.hom = pureMapOp e.inv`. -/
theorem pureMap_iso_eq_pureMapOp_inv {X Y : C} (e : X ≅ Y) :
    pureMap (F := F) e.hom = pureMapOp (F := F) e.inv := by
  rw [pureMap_eq_homMk, pureMapOp_eq_homMk]
  exact homMk_eq_of_iso e (by simp) (by simp) (map_emptyDec e.hom)

/-- Postcomposing `homMk S` with `pureMap g` postcomposes the right leg `S.r` by `g`. -/
theorem homMk_comp_pureMap {X Y Z : C} (S : PreHom F X Y) (g : Y ⟶ Z) :
    homMk (X := DecoratedSpan.mk X) (Y := DecoratedSpan.mk Y) S ≫ pureMap (F := F) g =
      ofSpanDec S.apex S.l (S.r ≫ g) S.dec := by
  rw [pureMap_eq_homMk, homMk_comp_eq_of_isPullback _ _ (𝟙 S.apex) S.r IsPullback.of_id_fst]
  refine homMk_eq_of_iso (Iso.refl _) (by simp) (by simp) ?_
  rw [Iso.refl_hom, op_id, F.map_id, types_id_apply, mu_right_emptyDec_lift, op_id, F.map_id,
    types_id_apply]

/-- Precomposing `homMk S` with `pureMapOp f` postcomposes the left leg `S.l` by `f`. -/
theorem pureMapOp_comp_homMk {X Y Z : C} (f : Y ⟶ X) (S : PreHom F Y Z) :
    pureMapOp (F := F) f ≫ homMk (X := DecoratedSpan.mk Y) (Y := DecoratedSpan.mk Z) S =
      ofSpanDec S.apex (S.l ≫ f) S.r S.dec := by
  rw [pureMapOp_eq_homMk, homMk_comp_eq_of_isPullback _ _ S.l (𝟙 S.apex) IsPullback.of_id_snd]
  refine homMk_eq_of_iso (Iso.refl _) (by simp) (by simp) ?_
  rw [Iso.refl_hom, op_id, F.map_id, types_id_apply, mu_left_emptyDec_lift, op_id, F.map_id,
    types_id_apply]

/-- Precomposing `homMk S` with a general `pureMap f` pulls back `S` along `f`. -/
theorem pureMap_comp_homMk_of_isPullback {X Y Z : C} (f : X ⟶ Y) (S : PreHom F Y Z)
    {P : C} (p₁ : P ⟶ X) (p₂ : P ⟶ S.apex) (hp : IsPullback p₁ p₂ f S.l) :
    pureMap (F := F) f ≫ homMk (X := DecoratedSpan.mk Y) (Y := DecoratedSpan.mk Z) S =
      ofSpanDec P p₁ (p₂ ≫ S.r) (F.map p₂.op S.dec) := by
  rw [pureMap_eq_homMk, homMk_comp_eq_of_isPullback _ _ p₁ p₂ hp]
  refine homMk_eq_of_iso (Iso.refl _) (by simp) (by simp) ?_
  rw [Iso.refl_hom, op_id, F.map_id, types_id_apply, mu_left_emptyDec_lift]

/-- Precomposing `homMk S` with `pureMap f` pulls back along `Limits.pullback f S.l`. -/
theorem pureMap_comp_homMk {X Y Z : C} (f : X ⟶ Y) (S : PreHom F Y Z) :
    pureMap (F := F) f ≫ homMk (X := DecoratedSpan.mk Y) (Y := DecoratedSpan.mk Z) S =
      ofSpanDec (Limits.pullback f S.l) (Limits.pullback.fst f S.l)
        (Limits.pullback.snd f S.l ≫ S.r) (F.map (Limits.pullback.snd f S.l).op S.dec) :=
  pureMap_comp_homMk_of_isPullback f S _ _ (IsPullback.of_hasPullback f S.l)

/-- Postcomposing `homMk S` with `pureMapOp g` pulls back `S` along `g`. -/
theorem homMk_comp_pureMapOp_of_isPullback {X Y Z : C} (S : PreHom F X Y) (g : Z ⟶ Y)
    {P : C} (p₁ : P ⟶ S.apex) (p₂ : P ⟶ Z) (hp : IsPullback p₁ p₂ S.r g) :
    homMk (X := DecoratedSpan.mk X) (Y := DecoratedSpan.mk Y) S ≫ pureMapOp (F := F) g =
      ofSpanDec P (p₁ ≫ S.l) p₂ (F.map p₁.op S.dec) := by
  rw [pureMapOp_eq_homMk, homMk_comp_eq_of_isPullback _ _ p₁ p₂ hp]
  refine homMk_eq_of_iso (Iso.refl _) (by simp) (by simp) ?_
  rw [Iso.refl_hom, op_id, F.map_id, types_id_apply, mu_right_emptyDec_lift]

/-- Postcomposing `homMk S` with `pureMapOp g` pulls back along `Limits.pullback S.r g`. -/
theorem homMk_comp_pureMapOp {X Y Z : C} (S : PreHom F X Y) (g : Z ⟶ Y) :
    homMk (X := DecoratedSpan.mk X) (Y := DecoratedSpan.mk Y) S ≫ pureMapOp (F := F) g =
      ofSpanDec (Limits.pullback S.r g) (Limits.pullback.fst S.r g ≫ S.l)
        (Limits.pullback.snd S.r g) (F.map (Limits.pullback.fst S.r g).op S.dec) :=
  homMk_comp_pureMapOp_of_isPullback S g _ _ (IsPullback.of_hasPullback S.r g)

/-- Precomposing `homMk S` with `pureMap e.hom` for `e : X ≅ Y` postcomposes `S.l` by `e.inv`. -/
theorem pureMap_iso_comp_homMk {X Y Z : C} (e : X ≅ Y) (S : PreHom F Y Z) :
    pureMap (F := F) e.hom ≫ homMk (X := DecoratedSpan.mk Y) (Y := DecoratedSpan.mk Z) S =
      ofSpanDec S.apex (S.l ≫ e.inv) S.r S.dec := by
  rw [pureMap_iso_eq_pureMapOp_inv, pureMapOp_comp_homMk]

end PureMap

section Monoidal

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
variable [Limits.HasPullbacks C] {F : Cᵒᵖ ⥤ Type w} [F.LaxBraided]

omit [BraidedCategory C] [Limits.HasPullbacks C] in
private theorem isPullback_tensorHom {P₁ P₂ A₁ B₁ A₂ B₂ M₁ M₂ : C}
    {p₁ : P₁ ⟶ A₁} {q₁ : P₁ ⟶ B₁} {f₁ : A₁ ⟶ M₁} {g₁ : B₁ ⟶ M₁}
    {p₂ : P₂ ⟶ A₂} {q₂ : P₂ ⟶ B₂} {f₂ : A₂ ⟶ M₂} {g₂ : B₂ ⟶ M₂}
    (h₁ : IsPullback p₁ q₁ f₁ g₁) (h₂ : IsPullback p₂ q₂ f₂ g₂) :
    IsPullback (p₁ ⊗ₘ p₂) (q₁ ⊗ₘ q₂) (f₁ ⊗ₘ f₂) (g₁ ⊗ₘ g₂) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h₁.w, h₂.w]
  · intro T φ φ' hp hq
    apply CartesianMonoidalCategory.hom_ext
    · exact h₁.hom_ext (by simpa using hp =≫ fst A₁ A₂) (by simpa using hq =≫ fst B₁ B₂)
    · exact h₂.hom_ext (by simpa using hp =≫ snd A₁ A₂) (by simpa using hq =≫ snd B₁ B₂)
  · intro T a b hab
    have hw₁ : (a ≫ fst A₁ A₂) ≫ f₁ = (b ≫ fst B₁ B₂) ≫ g₁ := by
      simpa using hab =≫ fst M₁ M₂
    have hw₂ : (a ≫ snd A₁ A₂) ≫ f₂ = (b ≫ snd B₁ B₂) ≫ g₂ := by
      simpa using hab =≫ snd M₁ M₂
    exact ⟨lift (h₁.lift _ _ hw₁) (h₂.lift _ _ hw₂),
      by apply CartesianMonoidalCategory.hom_ext <;> simp,
      by apply CartesianMonoidalCategory.hom_ext <;> simp⟩

/-- The monoidal category structure on `DecoratedSpan C F`, using the tensor product in `C` on
objects and spans and `μ F` on decorations. -/
noncomputable instance instMonoidalCategory : MonoidalCategory (DecoratedSpan C F) where
  tensorObj X Y := ⟨X.of ⊗ Y.of⟩
  whiskerLeft X {_ _} f :=
    liftHom (fun S ↦ homMk ((PreHom.id X.of).tensor S))
      (fun _ _ h ↦ (homMk_eq_iff _ _).mpr (PreHom.tensor_equiv_tensor (PreHom.equiv_refl _) h)) f
  whiskerRight {_ _} f Y :=
    liftHom (fun S ↦ homMk (S.tensor (PreHom.id Y.of)))
      (fun _ _ h ↦ (homMk_eq_iff _ _).mpr (PreHom.tensor_equiv_tensor h (PreHom.equiv_refl _))) f
  tensorHom {_ _ _ _} f g :=
    liftHom₂ (fun S₁ S₂ ↦ homMk (S₁.tensor S₂))
      (fun _ _ _ _ h₁ h₂ ↦ (homMk_eq_iff _ _).mpr (PreHom.tensor_equiv_tensor h₁ h₂)) f g
  tensorUnit := ⟨𝟙_ C⟩
  associator X Y Z :=
    { hom := pureMap (F := F) (α_ X.of Y.of Z.of).hom
      inv := pureMap (F := F) (α_ X.of Y.of Z.of).inv
      hom_inv_id := by rw [pureMap_comp, Iso.hom_inv_id, pureMap_id]
      inv_hom_id := by rw [pureMap_comp, Iso.inv_hom_id, pureMap_id] }
  leftUnitor X :=
    { hom := pureMap (F := F) (λ_ X.of).hom
      inv := pureMap (F := F) (λ_ X.of).inv
      hom_inv_id := by rw [pureMap_comp, Iso.hom_inv_id, pureMap_id]
      inv_hom_id := by rw [pureMap_comp, Iso.inv_hom_id, pureMap_id] }
  rightUnitor X :=
    { hom := pureMap (F := F) (ρ_ X.of).hom
      inv := pureMap (F := F) (ρ_ X.of).inv
      hom_inv_id := by rw [pureMap_comp, Iso.hom_inv_id, pureMap_id]
      inv_hom_id := by rw [pureMap_comp, Iso.inv_hom_id, pureMap_id] }
  tensorHom_def {X₁ Y₁ X₂ Y₂} f g := by
    induction f using induction_on with | _ S₁ =>
    induction g using induction_on with | _ S₂ =>
    rw [liftHom₂_homMk, liftHom_homMk, liftHom_homMk]
    have hp : IsPullback (𝟙 S₁.apex ⊗ₘ S₂.l) (S₁.r ⊗ₘ 𝟙 S₂.apex)
        (S₁.r ⊗ₘ 𝟙 X₂.of) (𝟙 Y₁.of ⊗ₘ S₂.l) :=
      isPullback_tensorHom IsPullback.of_id_fst IsPullback.of_id_snd
    dsimp only [PreHom.tensor, PreHom.id]
    rw [homMk_comp_eq_of_isPullback _ _ _ _ hp]
    symm
    refine homMk_eq_of_iso (Iso.refl _) (by simp [tensorHom_def']) (by simp [tensorHom_def]) ?_
    rw [Iso.refl_hom, op_id, F.map_id, types_id_apply]
    dsimp only
    have hinter := congrArg (fun k ↦ k ((S₁.dec, emptyDec F X₂.of), (emptyDec F Y₁.of, S₂.dec)))
      (tensorμ_comp_μ_tensorHom_μ_comp_μ F (op S₁.apex) (op X₂.of) (op Y₁.of) (op S₂.apex))
    change μ F _ _ (μ F (op S₁.apex) (op Y₁.of) (S₁.dec, emptyDec F Y₁.of),
        μ F (op X₂.of) (op S₂.apex) (emptyDec F X₂.of, S₂.dec)) =
      F.map (tensorμ (op S₁.apex) (op X₂.of) (op Y₁.of) (op S₂.apex))
        (μ F _ _ (μ F _ _ (S₁.dec, emptyDec F X₂.of),
          μ F _ _ (emptyDec F Y₁.of, S₂.dec))) at hinter
    have hact := congrArg
      (F.map (lift (𝟙 S₁.apex) S₁.r ⊗ₘ lift S₂.l (𝟙 S₂.apex)).op) hinter
    have hnat := congrArg (fun k ↦ k (μ F (op S₁.apex) (op Y₁.of) (S₁.dec, emptyDec F Y₁.of),
        μ F (op X₂.of) (op S₂.apex) (emptyDec F X₂.of, S₂.dec)))
      (μ_natural F (lift (𝟙 S₁.apex) S₁.r).op (lift S₂.l (𝟙 S₂.apex)).op)
    change μ F (op S₁.apex) (op S₂.apex)
        (F.map (lift (𝟙 S₁.apex) S₁.r).op (μ F _ _ (S₁.dec, emptyDec F Y₁.of)),
         F.map (lift S₂.l (𝟙 S₂.apex)).op (μ F _ _ (emptyDec F X₂.of, S₂.dec))) =
      F.map ((lift (𝟙 S₁.apex) S₁.r).op ⊗ₘ (lift S₂.l (𝟙 S₂.apex)).op) _ at hnat
    rw [mu_right_emptyDec, mu_left_emptyDec, ← op_tensorHom] at hnat
    rw [hnat]
    change F.map (lift (𝟙 S₁.apex) S₁.r ⊗ₘ lift S₂.l (𝟙 S₂.apex)).op
        (μ F (op S₁.apex ⊗ op Y₁.of) (op X₂.of ⊗ op S₂.apex)
          (μ F (op S₁.apex) (op Y₁.of) (S₁.dec, emptyDec F Y₁.of),
           μ F (op X₂.of) (op S₂.apex) (emptyDec F X₂.of, S₂.dec))) = _
    rw [hact]
    change (F.map (tensorμ (op S₁.apex) (op X₂.of) (op Y₁.of) (op S₂.apex)) ≫
        F.map (lift (𝟙 S₁.apex) S₁.r ⊗ₘ lift S₂.l (𝟙 S₂.apex)).op) _ = _
    rw [← F.map_comp, ← op_tensorμ, ← op_comp]
    congr 2; apply congrArg F.map; apply congrArg Quiver.Hom.op
    apply CartesianMonoidalCategory.hom_ext <;> apply CartesianMonoidalCategory.hom_ext <;> simp
  id_tensorHom_id X₁ X₂ := by
    rw [id_eq_homMk, id_eq_homMk, id_eq_homMk, liftHom₂_homMk]
    dsimp only [PreHom.tensor, PreHom.id]
    refine homMk_eq_of_iso (Iso.refl _) (by simp) (by simp) ?_
    rw [Iso.refl_hom, op_id, F.map_id, types_id_apply]; dsimp only
    exact (emptyDec_tensor X₁.of X₂.of).symm
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    induction f₁ using induction_on with | _ S₁ =>
    induction f₂ using induction_on with | _ S₂ =>
    induction g₁ using induction_on with | _ T₁ =>
    induction g₂ using induction_on with | _ T₂ =>
    rw [liftHom₂_homMk, liftHom₂_homMk]
    conv_rhs => rw [homMk_comp, homMk_comp, liftHom₂_homMk]
    let p₁ := Limits.pullback.fst S₁.r T₁.l; let q₁ := Limits.pullback.snd S₁.r T₁.l
    let p₂ := Limits.pullback.fst S₂.r T₂.l; let q₂ := Limits.pullback.snd S₂.r T₂.l
    have hp : IsPullback (p₁ ⊗ₘ p₂) (q₁ ⊗ₘ q₂) (S₁.r ⊗ₘ S₂.r) (T₁.l ⊗ₘ T₂.l) :=
      isPullback_tensorHom (IsPullback.of_hasPullback S₁.r T₁.l)
        (IsPullback.of_hasPullback S₂.r T₂.l)
    rw [homMk_comp_eq_of_isPullback _ _ _ _ hp]
    dsimp only [PreHom.tensor, PreHom.comp]
    refine homMk_eq_of_iso (Iso.refl _) (by simp [p₁, p₂]) (by simp [q₁, q₂]) ?_
    rw [Iso.refl_hom, op_id, F.map_id, types_id_apply]; dsimp only
    have hnat := congrArg (fun k ↦ k (μ F _ _ (S₁.dec, T₁.dec), μ F _ _ (S₂.dec, T₂.dec)))
      (μ_natural F (lift p₁ q₁).op (lift p₂ q₂).op)
    have hinter := congrArg (fun k ↦ k ((S₁.dec, S₂.dec), (T₁.dec, T₂.dec)))
      (tensorμ_comp_μ_tensorHom_μ_comp_μ F (op S₁.apex) (op S₂.apex) (op T₁.apex) (op T₂.apex))
    change μ F (op (Limits.pullback S₁.r T₁.l)) (op (Limits.pullback S₂.r T₂.l))
        (F.map (lift p₁ q₁).op (μ F (op S₁.apex) (op T₁.apex) (S₁.dec, T₁.dec)),
         F.map (lift p₂ q₂).op (μ F (op S₂.apex) (op T₂.apex) (S₂.dec, T₂.dec))) =
      F.map ((lift p₁ q₁).op ⊗ₘ (lift p₂ q₂).op)
        (μ F (op (S₁.apex ⊗ T₁.apex)) (op (S₂.apex ⊗ T₂.apex))
          (μ F (op S₁.apex) (op T₁.apex) (S₁.dec, T₁.dec),
           μ F (op S₂.apex) (op T₂.apex) (S₂.dec, T₂.dec))) at hnat
    change μ F (op (S₁.apex ⊗ T₁.apex)) (op (S₂.apex ⊗ T₂.apex))
        (μ F (op S₁.apex) (op T₁.apex) (S₁.dec, T₁.dec),
         μ F (op S₂.apex) (op T₂.apex) (S₂.dec, T₂.dec)) =
      F.map (tensorμ (op S₁.apex) (op S₂.apex) (op T₁.apex) (op T₂.apex))
        (μ F (op (S₁.apex ⊗ S₂.apex)) (op (T₁.apex ⊗ T₂.apex))
          (μ F (op S₁.apex) (op S₂.apex) (S₁.dec, S₂.dec),
           μ F (op T₁.apex) (op T₂.apex) (T₁.dec, T₂.dec))) at hinter
    change μ F (op (Limits.pullback S₁.r T₁.l)) (op (Limits.pullback S₂.r T₂.l))
        (F.map (lift p₁ q₁).op (μ F (op S₁.apex) (op T₁.apex) (S₁.dec, T₁.dec)),
         F.map (lift p₂ q₂).op (μ F (op S₂.apex) (op T₂.apex) (S₂.dec, T₂.dec))) = _
    rw [hnat, hinter]
    change (F.map (tensorμ (op S₁.apex) (op S₂.apex) (op T₁.apex) (op T₂.apex)) ≫
        F.map ((lift p₁ q₁).op ⊗ₘ (lift p₂ q₂).op)) _ = _
    rw [← F.map_comp, ← op_tensorμ, ← op_tensorHom, ← op_comp]
    congr 2; apply congrArg F.map; apply congrArg Quiver.Hom.op
    apply CartesianMonoidalCategory.hom_ext <;> apply CartesianMonoidalCategory.hom_ext <;> simp
  whiskerLeft_id X Y := by
    rw [id_eq_homMk, id_eq_homMk, liftHom_homMk]
    dsimp only [PreHom.tensor, PreHom.id]
    refine homMk_eq_of_iso (Iso.refl _) (by simp) (by simp) ?_
    rw [Iso.refl_hom, op_id, F.map_id, types_id_apply]; dsimp only
    exact (emptyDec_tensor X.of Y.of).symm
  id_whiskerRight X Y := by
    rw [id_eq_homMk, id_eq_homMk, liftHom_homMk]
    dsimp only [PreHom.tensor, PreHom.id]
    refine homMk_eq_of_iso (Iso.refl _) (by simp) (by simp) ?_
    rw [Iso.refl_hom, op_id, F.map_id, types_id_apply]; dsimp only
    exact (emptyDec_tensor X.of Y.of).symm
  associator_naturality f₁ f₂ f₃ := by
    induction f₁ using induction_on with | _ S₁ =>
    induction f₂ using induction_on with | _ S₂ =>
    induction f₃ using induction_on with | _ S₃ =>
    dsimp only; rw [liftHom₂_homMk, liftHom₂_homMk, liftHom₂_homMk, liftHom₂_homMk]
    rw [homMk_comp_pureMap, pureMap_iso_comp_homMk]
    dsimp only [PreHom.tensor]
    refine homMk_eq_of_iso (α_ S₁.apex S₂.apex S₃.apex) (by simp) (by simp) ?_
    have hassoc := congrArg (fun k ↦ k ((S₁.dec, S₂.dec), S₃.dec))
      (Functor.LaxMonoidal.associativity F (op S₁.apex) (op S₂.apex) (op S₃.apex))
    change F.map (α_ (op S₁.apex) (op S₂.apex) (op S₃.apex)).hom (μ F _ _ _) =
      μ F (op S₁.apex) (op (S₂.apex ⊗ S₃.apex)) _ at hassoc
    have hinv := congrArg (F.map (α_ S₁.apex S₂.apex S₃.apex).hom.op) hassoc
    change (F.map (α_ (op S₁.apex) (op S₂.apex) (op S₃.apex)).hom ≫
        F.map (α_ S₁.apex S₂.apex S₃.apex).hom.op) _ = _ at hinv
    rw [← F.map_comp, op_hom_associator, Iso.hom_inv_id, F.map_id, types_id_apply] at hinv
    exact hinv.symm
  leftUnitor_naturality f := by
    induction f using induction_on with | _ S =>
    dsimp only; rw [liftHom_homMk, homMk_comp_pureMap, pureMap_iso_comp_homMk]
    dsimp only [PreHom.tensor, PreHom.id]
    refine homMk_eq_of_iso (λ_ S.apex) (by simp) (by simp) ?_
    have hu := congrArg (fun k ↦ k S.dec) (left_unitality_inv F (op S.apex))
    change μ F (op (𝟙_ C)) (op S.apex) (ε F PUnit.unit, S.dec) = F.map (λ_ (op S.apex)).inv S.dec
      at hu
    rw [emptyDec_def, toUnit_unique (toUnit (𝟙_ C)) (𝟙 (𝟙_ C)), op_id, F.map_id,
      types_id_apply, hu, ← op_hom_leftUnitor]
  rightUnitor_naturality f := by
    induction f using induction_on with | _ S =>
    dsimp only; rw [liftHom_homMk, homMk_comp_pureMap, pureMap_iso_comp_homMk]
    dsimp only [PreHom.tensor, PreHom.id]
    refine homMk_eq_of_iso (ρ_ S.apex) (by simp) (by simp) ?_
    have hu := congrArg (fun k ↦ k S.dec) (right_unitality_inv F (op S.apex))
    change μ F (op S.apex) (op (𝟙_ C)) (S.dec, ε F PUnit.unit) = F.map (ρ_ (op S.apex)).inv S.dec
      at hu
    rw [emptyDec_def, toUnit_unique (toUnit (𝟙_ C)) (𝟙 (𝟙_ C)), op_id, F.map_id,
      types_id_apply, hu, ← op_hom_rightUnitor]
  pentagon W X Y Z := by
    dsimp only
    simp only [pureMap_eq_homMk, liftHom_homMk]
    have hpt : ∀ {A₁ A₂ B₁ B₂ : C} (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂),
        homMk ((⟨A₁, 𝟙 A₁, f, emptyDec F A₁⟩ : PreHom F A₁ A₂).tensor
          (⟨B₁, 𝟙 B₁, g, emptyDec F B₁⟩ : PreHom F B₁ B₂)) = pureMap (F := F) (f ⊗ₘ g) := by
      intro A₁ A₂ B₁ B₂ f g
      dsimp only [PreHom.tensor]
      refine homMk_eq_of_iso (Iso.refl _) (by simp) (by simp) ?_
      rw [Iso.refl_hom, op_id, F.map_id, types_id_apply]; dsimp only
      exact (emptyDec_tensor A₁ B₁).symm
    dsimp only [PreHom.id]
    rw [hpt (α_ W.of X.of Y.of).hom (𝟙 Z.of), hpt (𝟙 W.of) (α_ X.of Y.of Z.of).hom,
      ← pureMap_eq_homMk, ← pureMap_eq_homMk, ← pureMap_eq_homMk,
      pureMap_comp, pureMap_comp, pureMap_comp, tensorHom_id, id_tensorHom,
      MonoidalCategory.pentagon]
  triangle X Y := by
    dsimp only
    simp only [pureMap_eq_homMk, liftHom_homMk]
    have hpt : ∀ {A₁ A₂ B₁ B₂ : C} (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂),
        homMk ((⟨A₁, 𝟙 A₁, f, emptyDec F A₁⟩ : PreHom F A₁ A₂).tensor
          (⟨B₁, 𝟙 B₁, g, emptyDec F B₁⟩ : PreHom F B₁ B₂)) = pureMap (F := F) (f ⊗ₘ g) := by
      intro A₁ A₂ B₁ B₂ f g
      dsimp only [PreHom.tensor]
      refine homMk_eq_of_iso (Iso.refl _) (by simp) (by simp) ?_
      rw [Iso.refl_hom, op_id, F.map_id, types_id_apply]; dsimp only
      exact (emptyDec_tensor A₁ B₁).symm
    dsimp only [PreHom.id]
    rw [hpt (𝟙 X.of) (λ_ Y.of).hom, hpt (ρ_ X.of).hom (𝟙 Y.of), ← pureMap_eq_homMk,
      pureMap_comp, id_tensorHom, tensorHom_id, MonoidalCategory.triangle]

@[simp]
theorem tensorUnit_of : (𝟙_ (DecoratedSpan C F)).of = 𝟙_ C := rfl

@[simp]
theorem tensorObj_of (X Y : DecoratedSpan C F) : (X ⊗ Y).of = X.of ⊗ Y.of := rfl

/-- Tensor powers in `DecoratedSpan C F` agree with tensor powers of the underlying object in
`C`. -/
theorem tensorPow_of (X : DecoratedSpan C F) (n : ℕ) :
    (HypergraphCategory.tensorPow X n).of = HypergraphCategory.tensorPow X.of n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [HypergraphCategory.tensorPow_succ, ih]

@[simp]
theorem homMk_tensorHom {X₁ Y₁ X₂ Y₂ : DecoratedSpan C F}
    (S₁ : PreHom F X₁.of Y₁.of) (S₂ : PreHom F X₂.of Y₂.of) :
    homMk S₁ ⊗ₘ homMk S₂ = homMk (S₁.tensor S₂) := by rfl

@[simp]
theorem whiskerLeft_homMk (X : DecoratedSpan C F) {Y₁ Y₂ : DecoratedSpan C F}
    (S : PreHom F Y₁.of Y₂.of) :
    X ◁ homMk S = homMk ((PreHom.id X.of).tensor S) := by rfl

@[simp]
theorem whiskerRight_homMk {X₁ X₂ : DecoratedSpan C F}
    (S : PreHom F X₁.of X₂.of) (Y : DecoratedSpan C F) :
    homMk S ▷ Y = homMk (S.tensor (PreHom.id Y.of)) := by rfl

theorem pureMap_tensorHom {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    pureMap (F := F) f ⊗ₘ pureMap (F := F) g = pureMap (F := F) (f ⊗ₘ g) := by
  rw [pureMap_eq_homMk, pureMap_eq_homMk, pureMap_eq_homMk, homMk_tensorHom]
  dsimp only [PreHom.tensor]
  refine homMk_eq_of_iso (Iso.refl _) (by simp) (by simp) ?_
  rw [Iso.refl_hom, op_id, F.map_id, types_id_apply]; exact (emptyDec_tensor X₁ X₂).symm

theorem pureMapOp_tensorHom {X₁ Y₁ X₂ Y₂ : C} (f : Y₁ ⟶ X₁) (g : Y₂ ⟶ X₂) :
    pureMapOp (F := F) f ⊗ₘ pureMapOp (F := F) g = pureMapOp (F := F) (f ⊗ₘ g) := by
  rw [pureMapOp_eq_homMk, pureMapOp_eq_homMk, pureMapOp_eq_homMk, homMk_tensorHom]
  dsimp only [PreHom.tensor]
  refine homMk_eq_of_iso (Iso.refl _) (by simp) (by simp) ?_
  rw [Iso.refl_hom, op_id, F.map_id, types_id_apply]; exact (emptyDec_tensor Y₁ Y₂).symm

theorem pureMap_whiskerLeft (X : C) {Y₁ Y₂ : C} (f : Y₁ ⟶ Y₂) :
    DecoratedSpan.mk (F := F) X ◁ pureMap (F := F) f = pureMap (F := F) (X ◁ f) := by
  rw [← id_tensorHom, ← pureMap_id, pureMap_tensorHom, id_tensorHom]

theorem pureMap_whiskerRight {X₁ X₂ : C} (f : X₁ ⟶ X₂) (Y : C) :
    pureMap (F := F) f ▷ DecoratedSpan.mk (F := F) Y = pureMap (F := F) (f ▷ Y) := by
  rw [← tensorHom_id, ← pureMap_id, pureMap_tensorHom, tensorHom_id]

theorem pureMapOp_whiskerLeft (X : C) {Y₁ Y₂ : C} (f : Y₂ ⟶ Y₁) :
    DecoratedSpan.mk (F := F) X ◁ pureMapOp (F := F) f = pureMapOp (F := F) (X ◁ f) := by
  rw [← id_tensorHom, ← pureMapOp_id, pureMapOp_tensorHom, id_tensorHom]

theorem pureMapOp_whiskerRight {X₁ X₂ : C} (f : X₂ ⟶ X₁) (Y : C) :
    pureMapOp (F := F) f ▷ DecoratedSpan.mk (F := F) Y = pureMapOp (F := F) (f ▷ Y) := by
  rw [← tensorHom_id, ← pureMapOp_id, pureMapOp_tensorHom, tensorHom_id]

theorem pureMap_whiskerLeft' (X : DecoratedSpan C F) {Y₁ Y₂ : C} (f : Y₁ ⟶ Y₂) :
    X ◁ pureMap (F := F) f = pureMap (F := F) (X.of ◁ f) :=
  pureMap_whiskerLeft X.of f

theorem pureMap_whiskerRight' {X₁ X₂ : C} (f : X₁ ⟶ X₂) (Y : DecoratedSpan C F) :
    pureMap (F := F) f ▷ Y = pureMap (F := F) (f ▷ Y.of) :=
  pureMap_whiskerRight f Y.of

theorem pureMapOp_whiskerLeft' (X : DecoratedSpan C F) {Y₁ Y₂ : C} (f : Y₂ ⟶ Y₁) :
    X ◁ pureMapOp (F := F) f = pureMapOp (F := F) (X.of ◁ f) :=
  pureMapOp_whiskerLeft X.of f

theorem pureMapOp_whiskerRight' {X₁ X₂ : C} (f : X₂ ⟶ X₁) (Y : DecoratedSpan C F) :
    pureMapOp (F := F) f ▷ Y = pureMapOp (F := F) (f ▷ Y.of) :=
  pureMapOp_whiskerRight f Y.of

theorem associator_hom_eq (X Y Z : DecoratedSpan C F) :
    (α_ X Y Z).hom = pureMap (F := F) (α_ X.of Y.of Z.of).hom := by rfl

theorem associator_inv_eq (X Y Z : DecoratedSpan C F) :
    (α_ X Y Z).inv = pureMap (F := F) (α_ X.of Y.of Z.of).inv := by rfl

theorem leftUnitor_hom_eq (X : DecoratedSpan C F) :
    (λ_ X).hom = pureMap (F := F) (λ_ X.of).hom := by rfl

theorem leftUnitor_inv_eq (X : DecoratedSpan C F) :
    (λ_ X).inv = pureMap (F := F) (λ_ X.of).inv := by rfl

theorem rightUnitor_hom_eq (X : DecoratedSpan C F) :
    (ρ_ X).hom = pureMap (F := F) (ρ_ X.of).hom := by rfl

theorem rightUnitor_inv_eq (X : DecoratedSpan C F) :
    (ρ_ X).inv = pureMap (F := F) (ρ_ X.of).inv := by rfl

/-- The braided monoidal category structure on `DecoratedSpan C F`. -/
noncomputable instance instBraidedCategory : BraidedCategory (DecoratedSpan C F) where
  braiding X Y :=
    { hom := pureMap (F := F) (β_ X.of Y.of).hom
      inv := pureMap (F := F) (β_ X.of Y.of).inv
      hom_inv_id := private by rw [pureMap_comp, Iso.hom_inv_id, pureMap_id]; rfl
      inv_hom_id := private by rw [pureMap_comp, Iso.inv_hom_id, pureMap_id]; rfl }
  braiding_naturality_right := private fun X {_ _} f ↦ by
    induction f using induction_on with | _ S =>
    change homMk ((PreHom.id X.of).tensor S) ≫ pureMap (β_ _ _).hom =
      pureMap (β_ _ _).hom ≫ homMk (S.tensor (PreHom.id X.of))
    rw [homMk_comp_pureMap, pureMap_iso_comp_homMk]
    dsimp only [PreHom.tensor, PreHom.id]
    refine homMk_eq_of_iso (β_ X.of S.apex) (by simp) (by simp) ?_
    have hbr := congrArg (fun k ↦ k (S.dec, emptyDec F X.of))
      (Functor.LaxBraided.braided (F := F) (op S.apex) (op X.of))
    change F.map (β_ (op S.apex) (op X.of)).hom
        (μ F (op S.apex) (op X.of) (S.dec, emptyDec F X.of)) =
      μ F (op X.of) (op S.apex) (emptyDec F X.of, S.dec) at hbr
    simpa [op_hom_braiding] using hbr
  braiding_naturality_left := private fun f Z ↦ by
    induction f using induction_on with | _ S =>
    change homMk (S.tensor (PreHom.id Z.of)) ≫ pureMap (β_ _ _).hom =
      pureMap (β_ _ _).hom ≫ homMk ((PreHom.id Z.of).tensor S)
    rw [homMk_comp_pureMap, pureMap_iso_comp_homMk]
    dsimp only [PreHom.tensor, PreHom.id]
    refine homMk_eq_of_iso (β_ S.apex Z.of) (by simp) (by simp) ?_
    have hbr := congrArg (fun k ↦ k (emptyDec F Z.of, S.dec))
      (Functor.LaxBraided.braided (F := F) (op Z.of) (op S.apex))
    change F.map (β_ (op Z.of) (op S.apex)).hom
        (μ F (op Z.of) (op S.apex) (emptyDec F Z.of, S.dec)) =
      μ F (op S.apex) (op Z.of) (S.dec, emptyDec F Z.of) at hbr
    simpa [op_hom_braiding] using hbr
  hexagon_forward := private fun X Y Z ↦ by
    change pureMap (α_ X.of Y.of Z.of).hom ≫ pureMap (β_ X.of (Y.of ⊗ Z.of)).hom ≫
        pureMap (α_ Y.of Z.of X.of).hom =
      (pureMap (β_ X.of Y.of).hom ▷ Z) ≫ pureMap (α_ Y.of X.of Z.of).hom ≫
        (Y ◁ pureMap (β_ X.of Z.of).hom)
    rw [pureMap_whiskerRight', pureMap_whiskerLeft']
    simp only [pureMap_comp]
    congr 1; exact BraidedCategory.hexagon_forward X.of Y.of Z.of
  hexagon_reverse := private fun X Y Z ↦ by
    change pureMap (α_ X.of Y.of Z.of).inv ≫ pureMap (β_ (X.of ⊗ Y.of) Z.of).hom ≫
        pureMap (α_ Z.of X.of Y.of).inv =
      (X ◁ pureMap (β_ Y.of Z.of).hom) ≫ pureMap (α_ X.of Z.of Y.of).inv ≫
        (pureMap (β_ X.of Z.of).hom ▷ Y)
    rw [pureMap_whiskerLeft', pureMap_whiskerRight']
    simp only [pureMap_comp]
    congr 1; exact BraidedCategory.hexagon_reverse X.of Y.of Z.of

theorem braiding_hom_eq (X Y : DecoratedSpan C F) :
    (β_ X Y).hom = pureMap (F := F) (β_ X.of Y.of).hom := by rfl

theorem braiding_inv_eq (X Y : DecoratedSpan C F) :
    (β_ X Y).inv = pureMap (F := F) (β_ X.of Y.of).inv := by rfl

theorem tensorμ_eq_pureMap (X₁ X₂ Y₁ Y₂ : DecoratedSpan C F) :
    tensorμ X₁ X₂ Y₁ Y₂ = pureMap (F := F) (tensorμ X₁.of X₂.of Y₁.of Y₂.of) := by
  dsimp only [tensorμ]
  simp only [associator_hom_eq, associator_inv_eq, braiding_hom_eq, pureMap_whiskerLeft',
    pureMap_whiskerRight', pureMap_comp]
  rfl

/-- The symmetric monoidal category structure on `DecoratedSpan C F`. -/
noncomputable instance instSymmetricCategory : SymmetricCategory (DecoratedSpan C F) where
  symmetry := private fun X Y ↦ by
    rw [braiding_hom_eq, braiding_hom_eq, pureMap_comp, SymmetricCategory.symmetry, pureMap_id]
    rfl

end Monoidal

section IterDiag

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The `n`-ary diagonal morphism `X ⟶ tensorPow X n` in a Cartesian monoidal category `C`,
sending `n = 0` to `toUnit X` and `n + 1` to `lift (𝟙 X) (iterDiag X n)`. -/
def iterDiag (X : C) : (n : ℕ) → (X ⟶ HypergraphCategory.tensorPow X n)
  | 0 => toUnit X
  | n + 1 => lift (𝟙 X) (iterDiag X n)

@[simp] theorem iterDiag_zero (X : C) : iterDiag X 0 = toUnit X := by rfl

@[simp] theorem iterDiag_succ (X : C) (n : ℕ) :
    iterDiag X (n + 1) = lift (𝟙 X) (iterDiag X n) := by rfl

private theorem whiskerLeft_eqToHom {A B₁ B₂ : C} (h : B₁ = B₂) :
    A ◁ eqToHom h = eqToHom (congrArg (A ⊗ ·) h) := by
  subst h; simp

end IterDiag

section Hypergraph

open scoped MonObj ComonObj

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
variable [Limits.HasPullbacks C] {F : Cᵒᵖ ⥤ Type w} [F.LaxBraided]

omit [BraidedCategory C] [Limits.HasPullbacks C] in
private theorem isPullback_frobLeft (A : C) :
    IsPullback (lift (𝟙 A) (𝟙 A)) (lift (𝟙 A) (𝟙 A))
      (lift (𝟙 A) (𝟙 A) ▷ A ≫ (α_ A A A).hom) (A ◁ lift (𝟙 A) (𝟙 A)) := by
  refine IsPullback.mk' (by apply CartesianMonoidalCategory.hom_ext <;> simp) ?_ ?_
  · intro T φ φ' h₁ _; simpa using h₁ =≫ fst A A
  · intro T a b hab
    have h1 : a ≫ fst A A = b ≫ fst A A := by simpa using hab =≫ fst A (A ⊗ A)
    have h2 : a ≫ fst A A = b ≫ snd A A := by
      simpa using hab =≫ (snd A (A ⊗ A) ≫ fst A A)
    have h3 : a ≫ snd A A = b ≫ snd A A := by
      simpa using hab =≫ (snd A (A ⊗ A) ≫ snd A A)
    exact ⟨a ≫ fst A A, by apply CartesianMonoidalCategory.hom_ext <;> simp [h3, ← h2],
      by apply CartesianMonoidalCategory.hom_ext <;> simp [← h1, ← h2]⟩

omit [BraidedCategory C] [Limits.HasPullbacks C] in
private theorem isPullback_frobRight (A : C) :
    IsPullback (lift (𝟙 A) (𝟙 A)) (lift (𝟙 A) (𝟙 A))
      (A ◁ lift (𝟙 A) (𝟙 A) ≫ (α_ A A A).inv) (lift (𝟙 A) (𝟙 A) ▷ A) := by
  refine IsPullback.mk' (by apply CartesianMonoidalCategory.hom_ext <;> simp) ?_ ?_
  · intro T φ φ' h₁ _; simpa using h₁ =≫ fst A A
  · intro T a b hab
    have h1 : a ≫ fst A A = b ≫ fst A A := by
      simpa using hab =≫ (fst (A ⊗ A) A ≫ fst A A)
    have h2 : a ≫ snd A A = b ≫ fst A A := by
      simpa using hab =≫ (fst (A ⊗ A) A ≫ snd A A)
    have h3 : a ≫ snd A A = b ≫ snd A A := by simpa using hab =≫ snd (A ⊗ A) A
    exact ⟨a ≫ fst A A, by apply CartesianMonoidalCategory.hom_ext <;> simp [h1, ← h2],
      by apply CartesianMonoidalCategory.hom_ext <;> simp [h1, ← h2, h3]⟩

@[instance_reducible]
private noncomputable def spanMonObj (X : DecoratedSpan C F) : MonObj X where
  one := pureMapOp (F := F) (toUnit X.of)
  mul := pureMapOp (F := F) (lift (𝟙 X.of) (𝟙 X.of))
  one_mul := by
    rw [show X = DecoratedSpan.mk (F := F) X.of from rfl, pureMapOp_whiskerRight,
      pureMapOp_comp, leftUnitor_hom_eq, pureMap_iso_eq_pureMapOp_inv]
    congr 1; apply CartesianMonoidalCategory.hom_ext <;> simp
  mul_one := by
    rw [show X = DecoratedSpan.mk (F := F) X.of from rfl, pureMapOp_whiskerLeft,
      pureMapOp_comp, rightUnitor_hom_eq, pureMap_iso_eq_pureMapOp_inv]
    congr 1; apply CartesianMonoidalCategory.hom_ext <;> simp
  mul_assoc := by
    rw [show X = DecoratedSpan.mk (F := F) X.of from rfl, pureMapOp_whiskerRight,
      pureMapOp_whiskerLeft, associator_hom_eq, pureMap_iso_eq_pureMapOp_inv,
      pureMapOp_comp, pureMapOp_comp, pureMapOp_comp]
    congr 1; apply CartesianMonoidalCategory.hom_ext <;> simp

@[instance_reducible]
private noncomputable def spanComonObj (X : DecoratedSpan C F) : ComonObj X where
  counit := pureMap (F := F) (toUnit X.of)
  comul := pureMap (F := F) (lift (𝟙 X.of) (𝟙 X.of))
  counit_comul := by
    rw [show X = DecoratedSpan.mk (F := F) X.of from rfl, pureMap_whiskerRight,
      pureMap_comp, leftUnitor_inv_eq]
    congr 1; apply CartesianMonoidalCategory.hom_ext <;> simp
  comul_counit := by
    rw [show X = DecoratedSpan.mk (F := F) X.of from rfl, pureMap_whiskerLeft,
      pureMap_comp, rightUnitor_inv_eq]
    congr 1; apply CartesianMonoidalCategory.hom_ext <;> simp
  comul_assoc := by
    rw [show X = DecoratedSpan.mk (F := F) X.of from rfl, pureMap_whiskerLeft,
      pureMap_whiskerRight, associator_hom_eq, pureMap_comp, pureMap_comp, pureMap_comp]
    congr 1; apply CartesianMonoidalCategory.hom_ext <;> simp

private theorem span_frob_left_eq_right (X : DecoratedSpan C F) :
    let _ := spanMonObj X; let _ := spanComonObj X
    PaperLib.CategoryTheory.FrobeniusMonObj.left X =
      PaperLib.CategoryTheory.FrobeniusMonObj.right X := by
  let _ := spanMonObj X; let _ := spanComonObj X
  have hL : PaperLib.CategoryTheory.FrobeniusMonObj.left X =
      pureMapOp (F := F) (lift (𝟙 X.of) (𝟙 X.of)) ≫
        pureMap (F := F) (lift (𝟙 X.of) (𝟙 X.of)) := by
    rw [PaperLib.CategoryTheory.FrobeniusMonObj.left_def]
    change (pureMap (lift (𝟙 X.of) (𝟙 X.of)) ▷ X ≫ (α_ X X X).hom ≫
        X ◁ pureMapOp (lift (𝟙 X.of) (𝟙 X.of))) = _
    rw [pureMap_whiskerRight', associator_hom_eq, pureMapOp_whiskerLeft', ← Category.assoc,
      pureMap_comp, pureMap_eq_homMk, pureMapOp_eq_homMk,
      homMk_comp_eq_of_isPullback _ _ _ _ (isPullback_frobLeft X.of),
      pureMapOp_eq_homMk, pureMap_eq_homMk,
      homMk_comp_eq_of_isPullback _ _ (𝟙 X.of) (𝟙 X.of) IsPullback.of_id_snd]
    refine homMk_eq_of_iso (Iso.refl _) (by simp) (by simp) ?_
    rw [Iso.refl_hom, op_id, F.map_id, types_id_apply, emptyDec_tensor, emptyDec_tensor,
      map_emptyDec, map_emptyDec]
  have hR : PaperLib.CategoryTheory.FrobeniusMonObj.right X =
      pureMapOp (F := F) (lift (𝟙 X.of) (𝟙 X.of)) ≫
        pureMap (F := F) (lift (𝟙 X.of) (𝟙 X.of)) := by
    rw [PaperLib.CategoryTheory.FrobeniusMonObj.right_def]
    change (X ◁ pureMap (lift (𝟙 X.of) (𝟙 X.of)) ≫ (α_ X X X).inv ≫
        pureMapOp (lift (𝟙 X.of) (𝟙 X.of)) ▷ X) = _
    rw [pureMap_whiskerLeft', associator_inv_eq, pureMapOp_whiskerRight', ← Category.assoc,
      pureMap_comp, pureMap_eq_homMk, pureMapOp_eq_homMk,
      homMk_comp_eq_of_isPullback _ _ _ _ (isPullback_frobRight X.of),
      pureMapOp_eq_homMk, pureMap_eq_homMk,
      homMk_comp_eq_of_isPullback _ _ (𝟙 X.of) (𝟙 X.of) IsPullback.of_id_snd]
    refine homMk_eq_of_iso (Iso.refl _) (by simp) (by simp) ?_
    rw [Iso.refl_hom, op_id, F.map_id, types_id_apply, emptyDec_tensor, emptyDec_tensor,
      map_emptyDec, map_emptyDec]
  exact hL.trans hR.symm

/-- The hypergraph category structure on `DecoratedSpan C F`, equipping each object with its
diagonal comonoid and codiagonal monoid structure. -/
noncomputable instance instHypergraphCategory : HypergraphCategory (DecoratedSpan C F) where
  monObj X := private spanMonObj X
  comonObj X := private spanComonObj X
  isCommFrob := private fun X ↦
    let _ := spanMonObj X; let _ := spanComonObj X
    { toIsFrobeniusMonObj := { left_eq_right := span_frob_left_eq_right X }
      toIsCommMonObj :=
        { mul_comm := by
            change pureMap (β_ X.of X.of).hom ≫ pureMapOp (lift (𝟙 X.of) (𝟙 X.of)) =
              pureMapOp (lift (𝟙 X.of) (𝟙 X.of))
            rw [pureMap_iso_eq_pureMapOp_inv (β_ X.of X.of), pureMapOp_comp]
            congr 1; simp } }
  isSpecialFrob := private fun X ↦
    let _ := spanMonObj X; let _ := spanComonObj X
    { left_eq_right := span_frob_left_eq_right X
      handleOp_eq_id := by
        change pureMap (lift (𝟙 X.of) (𝟙 X.of)) ≫ pureMapOp (lift (𝟙 X.of) (𝟙 X.of)) =
          pureMap (𝟙 X.of)
        have hp :
            IsPullback (𝟙 X.of) (𝟙 X.of) (lift (𝟙 X.of) (𝟙 X.of)) (lift (𝟙 X.of) (𝟙 X.of)) :=
          IsPullback.of_horiz_isIso_mono ⟨rfl⟩
        rw [pureMap_eq_homMk, pureMapOp_eq_homMk, pureMap_eq_homMk,
          homMk_comp_eq_of_isPullback _ _ _ _ hp]
        refine homMk_eq_of_iso (Iso.refl _) (by simp) (by simp) ?_
        rw [Iso.refl_hom, op_id, F.map_id, types_id_apply, emptyDec_tensor, map_emptyDec] }
  one_tensorUnit := private by
    change pureMapOp (F := F) (toUnit (𝟙_ C)) = pureMapOp (F := F) (𝟙 (𝟙_ C))
    congr 1; exact toUnit_unique _ _
  mul_tensorUnit := private by
    change pureMapOp (F := F) (lift (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C))) =
      pureMap (F := F) (λ_ (𝟙_ C)).hom
    rw [pureMap_iso_eq_pureMapOp_inv]
    congr 1; apply CartesianMonoidalCategory.hom_ext <;> simp [toUnit_unique _ (𝟙 (𝟙_ C))]
  counit_tensorUnit := private by
    change pureMap (F := F) (toUnit (𝟙_ C)) = pureMap (F := F) (𝟙 (𝟙_ C))
    congr 1; exact toUnit_unique _ _
  comul_tensorUnit := private by
    change pureMap (F := F) (lift (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C))) =
      pureMap (F := F) (λ_ (𝟙_ C)).inv
    congr 1; apply CartesianMonoidalCategory.hom_ext <;> simp [toUnit_unique _ (𝟙 (𝟙_ C))]
  one_tensorObj := private fun X Y ↦ by
    change pureMapOp (F := F) (toUnit (X.of ⊗ Y.of)) =
      pureMap (F := F) (λ_ (𝟙_ C)).inv ≫
        (pureMapOp (F := F) (toUnit X.of) ⊗ₘ pureMapOp (F := F) (toUnit Y.of))
    rw [show pureMap (F := F) (λ_ (𝟙_ C)).inv = pureMapOp (F := F) (λ_ (𝟙_ C)).hom from
        pureMap_iso_eq_pureMapOp_inv (λ_ (𝟙_ C)).symm, pureMapOp_tensorHom, pureMapOp_comp]
    congr 1; exact toUnit_unique _ _
  mul_tensorObj := private fun X Y ↦ by
    rw [tensorμ_eq_pureMap]
    change pureMapOp (F := F) (lift (𝟙 (X.of ⊗ Y.of)) (𝟙 (X.of ⊗ Y.of))) =
      pureMap (F := F) (tensorμ X.of Y.of X.of Y.of) ≫
        (pureMapOp (F := F) (lift (𝟙 X.of) (𝟙 X.of)) ⊗ₘ
          pureMapOp (F := F) (lift (𝟙 Y.of) (𝟙 Y.of)))
    let e : (X.of ⊗ Y.of) ⊗ (X.of ⊗ Y.of) ≅ (X.of ⊗ X.of) ⊗ (Y.of ⊗ Y.of) :=
      ⟨tensorμ X.of Y.of X.of Y.of, tensorδ X.of Y.of X.of Y.of,
        tensorμ_tensorδ X.of Y.of X.of Y.of, tensorδ_tensorμ X.of Y.of X.of Y.of⟩
    rw [show pureMap (F := F) (tensorμ X.of Y.of X.of Y.of) = pureMapOp (F := F) e.inv from
      pureMap_iso_eq_pureMapOp_inv e, pureMapOp_tensorHom, pureMapOp_comp]
    congr 1
    rw [Iso.eq_comp_inv]
    apply CartesianMonoidalCategory.hom_ext <;> apply CartesianMonoidalCategory.hom_ext <;>
      simp [e, tensorμ]
  counit_tensorObj := private fun X Y ↦ by
    change pureMap (F := F) (toUnit (X.of ⊗ Y.of)) =
      (pureMap (F := F) (toUnit X.of) ⊗ₘ pureMap (F := F) (toUnit Y.of)) ≫
        pureMap (F := F) (λ_ (𝟙_ C)).hom
    rw [pureMap_tensorHom, pureMap_comp]
    congr 1; exact toUnit_unique _ _
  comul_tensorObj := private fun X Y ↦ by
    rw [tensorμ_eq_pureMap]
    change pureMap (F := F) (lift (𝟙 (X.of ⊗ Y.of)) (𝟙 (X.of ⊗ Y.of))) =
      (pureMap (F := F) (lift (𝟙 X.of) (𝟙 X.of)) ⊗ₘ
        pureMap (F := F) (lift (𝟙 Y.of) (𝟙 Y.of))) ≫
        pureMap (F := F) (tensorμ X.of X.of Y.of Y.of)
    rw [pureMap_tensorHom, pureMap_comp]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> apply CartesianMonoidalCategory.hom_ext <;> simp

theorem frobOne_eq_pureMapOp (X : DecoratedSpan C F) :
    HypergraphCategory.frobOne X = pureMapOp (F := F) (toUnit X.of) := by
  rw [HypergraphCategory.frobOne_def]; rfl

theorem frobMul_eq_pureMapOp (X : DecoratedSpan C F) :
    HypergraphCategory.frobMul X = pureMapOp (F := F) (lift (𝟙 X.of) (𝟙 X.of)) := by
  rw [HypergraphCategory.frobMul_def]; rfl

theorem frobCounit_eq_pureMap (X : DecoratedSpan C F) :
    HypergraphCategory.frobCounit X = pureMap (F := F) (toUnit X.of) := by
  rw [HypergraphCategory.frobCounit_def]; rfl

theorem frobComul_eq_pureMap (X : DecoratedSpan C F) :
    HypergraphCategory.frobComul X = pureMap (F := F) (lift (𝟙 X.of) (𝟙 X.of)) := by
  rw [HypergraphCategory.frobComul_def]; rfl

theorem frobOne_eq_homMk (X : DecoratedSpan C F) :
    HypergraphCategory.frobOne X =
      homMk (X := 𝟙_ (DecoratedSpan C F)) (Y := X) ⟨X.of, toUnit X.of, 𝟙 X.of, emptyDec F X.of⟩ :=
  frobOne_eq_pureMapOp X

theorem frobMul_eq_homMk (X : DecoratedSpan C F) :
    HypergraphCategory.frobMul X =
      homMk (X := X ⊗ X) (Y := X) ⟨X.of, lift (𝟙 X.of) (𝟙 X.of), 𝟙 X.of, emptyDec F X.of⟩ :=
  frobMul_eq_pureMapOp X

theorem frobCounit_eq_homMk (X : DecoratedSpan C F) :
    HypergraphCategory.frobCounit X =
      homMk (X := X) (Y := 𝟙_ (DecoratedSpan C F)) ⟨X.of, 𝟙 X.of, toUnit X.of, emptyDec F X.of⟩ :=
  frobCounit_eq_pureMap X

theorem frobComul_eq_homMk (X : DecoratedSpan C F) :
    HypergraphCategory.frobComul X =
      homMk (X := X) (Y := X ⊗ X) ⟨X.of, 𝟙 X.of, lift (𝟙 X.of) (𝟙 X.of), emptyDec F X.of⟩ :=
  frobComul_eq_pureMap X

/-- The `n`-ary Frobenius comultiplication `frobComulPow X n` in `DecoratedSpan C F` is
represented by the span `(𝟙 X.of, iterDiag X.of n)` with empty decoration `emptyDec F X.of`. -/
theorem frobComulPow_eq_homMk (X : DecoratedSpan C F) (n : ℕ) :
    HypergraphCategory.frobComulPow X n =
      homMk (X := X) (Y := HypergraphCategory.tensorPow X n)
        ⟨X.of, 𝟙 X.of, iterDiag X.of n ≫ eqToHom (tensorPow_of X n).symm, emptyDec F X.of⟩ := by
  induction n with
  | zero =>
    rw [HypergraphCategory.frobComulPow_zero, frobCounit_eq_homMk]
    refine homMk_eq_of_iso (Iso.refl _) (by simp) (by simp) ?_
    rw [Iso.refl_hom, op_id, F.map_id, types_id_apply]
  | succ n ih =>
    rw [HypergraphCategory.frobComulPow_succ, ih, frobComul_eq_pureMap,
      show homMk (X := X) (Y := HypergraphCategory.tensorPow X n)
        ⟨X.of, 𝟙 X.of, iterDiag X.of n ≫ eqToHom (tensorPow_of X n).symm, emptyDec F X.of⟩ =
        pureMap (F := F) (iterDiag X.of n ≫ eqToHom (tensorPow_of X n).symm) from rfl,
      show X ◁ pureMap (F := F) (iterDiag X.of n ≫ eqToHom (tensorPow_of X n).symm) =
        pureMap (F := F) (X.of ◁ (iterDiag X.of n ≫ eqToHom (tensorPow_of X n).symm)) from
        pureMap_whiskerLeft X.of _,
      pureMap_comp, pureMap_eq_homMk]
    refine homMk_eq_of_iso (X := X) (Y := HypergraphCategory.tensorPow X (n + 1))
      (Iso.refl _) (by simp) ?_ ?_
    · rw [Iso.refl_hom, Category.id_comp]
      change (iterDiag X.of (n + 1) ≫ eqToHom _) =
        lift (𝟙 X.of) (𝟙 X.of) ≫ X.of ◁ (iterDiag X.of n ≫ eqToHom (tensorPow_of X n).symm)
      rw [whiskerLeft_comp, lift_whiskerLeft_assoc, Category.id_comp, whiskerLeft_eqToHom]
      rfl
    · rw [Iso.refl_hom, op_id, F.map_id, types_id_apply]

/-- The `n`-ary Frobenius multiplication `frobMulPow X n` in `DecoratedSpan C F` is represented
by the span `(iterDiag X.of n, 𝟙 X.of)` with the empty decoration `emptyDec F X.of`. -/
theorem frobMulPow_eq_homMk (X : DecoratedSpan C F) (n : ℕ) :
    HypergraphCategory.frobMulPow X n =
      homMk (X := HypergraphCategory.tensorPow X n) (Y := X)
        ⟨X.of, iterDiag X.of n ≫ eqToHom (tensorPow_of X n).symm, 𝟙 X.of, emptyDec F X.of⟩ := by
  induction n with
  | zero =>
    rw [HypergraphCategory.frobMulPow_zero, frobOne_eq_homMk]
    refine homMk_eq_of_iso (Iso.refl _) (by simp) (by simp) ?_
    rw [Iso.refl_hom, op_id, F.map_id, types_id_apply]
  | succ n ih =>
    rw [HypergraphCategory.frobMulPow_succ, ih, frobMul_eq_pureMapOp,
      show homMk (X := HypergraphCategory.tensorPow X n) (Y := X)
        ⟨X.of, iterDiag X.of n ≫ eqToHom (tensorPow_of X n).symm, 𝟙 X.of, emptyDec F X.of⟩ =
        pureMapOp (F := F) (iterDiag X.of n ≫ eqToHom (tensorPow_of X n).symm) from rfl,
      show X ◁ pureMapOp (F := F) (iterDiag X.of n ≫ eqToHom (tensorPow_of X n).symm) =
        pureMapOp (F := F) (X.of ◁ (iterDiag X.of n ≫ eqToHom (tensorPow_of X n).symm)) from
        pureMapOp_whiskerLeft X.of _,
      pureMapOp_comp, pureMapOp_eq_homMk]
    refine homMk_eq_of_iso (X := HypergraphCategory.tensorPow X (n + 1)) (Y := X)
      (Iso.refl _) ?_ (by simp) ?_
    · rw [Iso.refl_hom, Category.id_comp]
      change (iterDiag X.of (n + 1) ≫ eqToHom _) =
        lift (𝟙 X.of) (𝟙 X.of) ≫ X.of ◁ (iterDiag X.of n ≫ eqToHom (tensorPow_of X n).symm)
      rw [whiskerLeft_comp, lift_whiskerLeft_assoc, Category.id_comp, whiskerLeft_eqToHom]
      rfl
    · rw [Iso.refl_hom, op_id, F.map_id, types_id_apply]

end Hypergraph

end DecoratedSpan

end CategoryTheory
