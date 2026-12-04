/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import TauCeti.AlgebraicTopology.RelativeCellComplex.AttachCells

import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Single-Step Cell Attachments, Universal Descent, Stability, and Lifting

This module develops the categorical theory of single-step cell attachments on top of Mathlib's
`HomotopicalAlgebra.AttachCells` and `TauCeti.AlgebraicTopology.RelativeCellComplex.AttachCells`.
Given a family of basic cell morphisms `g : ∀ a, A a ⟶ B a` in a category `C` and a morphism
`f : X₁ ⟶ X₂`, an element `c : AttachCells.{w} g f` presents `X₂` as the pushout of `X₁` along
a `w`-indexed coproduct of cells `g (c.π i)` attached via individual attaching maps
`PaperLib.HomotopicalAlgebra.AttachCells.attachingMap c i : A (c.π i) ⟶ X₁` and characteristic
cell morphisms `c.cell i : B (c.π i) ⟶ X₂`. All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.HomotopicalAlgebra.AttachCells.attachingMap`: the individual attaching morphism
  `A (c.π i) ⟶ X₁` of cell `i`.
- `PaperLib.HomotopicalAlgebra.AttachCells.ofIsPushout`,
  `PaperLib.HomotopicalAlgebra.AttachCells.self`: single-cell attachment constructed directly from
  a pushout square without ambient `HasColimits` assumptions, and the canonical self-attachment on
  `g a`.
- `PaperLib.HomotopicalAlgebra.AttachCells.desc`,
  `PaperLib.HomotopicalAlgebra.AttachCells.homEquiv`: universal cocone descent out of `X₂` from
  compatible maps on `X₁` and each cell `B (c.π i)`, and the bundled hom-set equivalence.
- `PaperLib.HomotopicalAlgebra.AttachCells.cobaseChange`,
  `PaperLib.HomotopicalAlgebra.AttachCells.pushout`,
  `PaperLib.HomotopicalAlgebra.AttachCells.sumCofanInj`,
  `PaperLib.HomotopicalAlgebra.AttachCells.sumCofanIsColimit`,
  `PaperLib.HomotopicalAlgebra.AttachCells.coprod`,
  `PaperLib.HomotopicalAlgebra.AttachCells.sigmaCofanIsColimit`,
  `PaperLib.HomotopicalAlgebra.AttachCells.sigma`,
  `PaperLib.HomotopicalAlgebra.AttachCells.map`,
  `PaperLib.HomotopicalAlgebra.AttachCells.mapOfAdjunction`: stability of cell attachments under
  cobase change (pushouts), binary coproducts, `w`-indexed coproducts, colimit-preserving functors,
  and left adjoints.
- `PaperLib.HomotopicalAlgebra.AttachCells.lift`: explicit diagonal filler assembled from chosen
  cellwise lifts.
- `PaperLib.HomotopicalAlgebra.pointBasicCell`,
  `PaperLib.HomotopicalAlgebra.AttachCells.ofInjectivePointBasicCell`,
  `PaperLib.HomotopicalAlgebra.AttachCells.sumEquivOfPointBasicCell`,
  `PaperLib.HomotopicalAlgebra.AttachCells.optionSomePointAttachCells`: point-attachment basic cell
  in `Type u`, complement-indexed presentation of injections, induced sum equivalence
  `(X₁ ⊕ c.ι) ≃ X₂`, and single-point attachment on `Option.some`.

## Main results

- `PaperLib.HomotopicalAlgebra.AttachCells.attachingMap_def`,
  `PaperLib.HomotopicalAlgebra.AttachCells.attachingMap_comp`,
  `PaperLib.HomotopicalAlgebra.AttachCells.ofArrowIso_attachingMap`,
  `PaperLib.HomotopicalAlgebra.AttachCells.ofArrowIso_cell`,
  `PaperLib.HomotopicalAlgebra.AttachCells.reindex_attachingMap`,
  `PaperLib.HomotopicalAlgebra.AttachCells.reindex_cell`,
  `PaperLib.HomotopicalAlgebra.AttachCells.reindexCellTypes_iota`,
  `PaperLib.HomotopicalAlgebra.AttachCells.reindexCellTypes_pi`,
  `PaperLib.HomotopicalAlgebra.AttachCells.reindexCellTypes_attachingMap`,
  `PaperLib.HomotopicalAlgebra.AttachCells.reindexCellTypes_cell`: boundary commutation identity
  and transport laws across `ofArrowIso`, `reindex`, and `reindexCellTypes`.
- `PaperLib.HomotopicalAlgebra.AttachCells.hom_eq_iff`,
  `PaperLib.HomotopicalAlgebra.AttachCells.comp_desc`,
  `PaperLib.HomotopicalAlgebra.AttachCells.cell_comp_desc`,
  `PaperLib.HomotopicalAlgebra.AttachCells.desc_unique`,
  `PaperLib.HomotopicalAlgebra.AttachCells.desc_eta`,
  `PaperLib.HomotopicalAlgebra.AttachCells.isIso_m_of_isEmpty`,
  `PaperLib.HomotopicalAlgebra.AttachCells.isIso_of_isEmpty`,
  `PaperLib.HomotopicalAlgebra.AttachCells.isIso_iff_exists_isEmpty`: joint-epimorphism
  characterization, universal mapping property, and empty-attachment isomorphism criteria pairing
  with `HomotopicalAlgebra.AttachCells.ofIsIso`.
- `PaperLib.HomotopicalAlgebra.AttachCells.hasLiftingProperty`: stability of the left lifting
  property indexed solely over the attached cells `i : c.ι`.
- `PaperLib.HomotopicalAlgebra.AttachCells.injective_of_pointBasicCell`,
  `PaperLib.HomotopicalAlgebra.exists_nontrivial_pointBasicCell_attachCells`,
  `PaperLib.HomotopicalAlgebra.isEmpty_attachCells_pointBasicCell_constFalse`,
  `PaperLib.HomotopicalAlgebra.not_nonempty_attachCells_pointBasicCell_constFalse`,
  `PaperLib.HomotopicalAlgebra.exists_nontrivial_isEmpty_pointBasicCell_attachCells`: injectivity
  of `pointBasicCell` attachments and concrete `[Nontrivial]` positive and negative examples in
  `Type u`.

## References

* [R. Fritsch and R. Piccinini, *Cellular Structures in Topology*][fritsch-piccinini1990] (1990),
  Cambridge University Press, Ch. 1–2, doi:10.1017/CBO9780511983948.
* M. Hovey, *Model Categories*, Mathematical Surveys and Monographs 63, American Mathematical
  Society, Providence, RI, 1999, Section 2.1.
* [D. G. Quillen, *Homotopical algebra*][Quillen1967] (1967), Lecture Notes in Mathematics 43,
  Springer-Verlag, Berlin–New York, Chapter II, MR223432.

## Tags

cell attachment, pushout, coproduct, lifting property, relative cell complex
-/

public section

universe w w' t t' v v' u u'

open CategoryTheory Limits
open _root_.HomotopicalAlgebra (AttachCells)

namespace PaperLib

namespace HomotopicalAlgebra

namespace AttachCells

/-! ### Attaching Morphisms, Transport, and Single-Cell Pushouts -/

section AttachingMap

variable {C : Type u} [Category.{v} C]
  {α : Type t} {A B : α → C} {g : ∀ a, A a ⟶ B a}
  {X₁ X₂ : C} {f : X₁ ⟶ X₂} (c : AttachCells.{w} g f)

/-- The attaching morphism `A (c.π i) ⟶ X₁` of the `i`-th cell in `c : AttachCells g f`,
defined as the coproduct injection `c.cofan₁.inj i` followed by the top pushout leg `c.g₁`. -/
def attachingMap (i : c.ι) : A (c.π i) ⟶ X₁ :=
  c.cofan₁.inj i ≫ c.g₁

/-- Definitional unfolding of `PaperLib.HomotopicalAlgebra.AttachCells.attachingMap`. -/
@[reassoc]
lemma attachingMap_def (i : c.ι) :
    attachingMap c i = c.cofan₁.inj i ≫ c.g₁ := by rfl

/-- Fundamental commutation relation for the `i`-th attached cell: its attaching map followed
by `f : X₁ ⟶ X₂` equals the basic cell map `g (c.π i)` followed by the characteristic cell
morphism `c.cell i`. -/
@[reassoc (attr := simp), grind =]
lemma attachingMap_comp (i : c.ι) :
    attachingMap c i ≫ f = g (c.π i) ≫ c.cell i := by
  rw [attachingMap_def, Category.assoc, c.isPushout.w, c.hm_assoc,
    _root_.HomotopicalAlgebra.AttachCells.cell_def]

/-- Transporting an `AttachCells` witness along an arrow isomorphism postcomposes each attaching
morphism with the domain component of the isomorphism. -/
@[simp, grind =]
lemma ofArrowIso_attachingMap {Y₁ Y₂ : C} {f' : Y₁ ⟶ Y₂}
    (e : Arrow.mk f ≅ Arrow.mk f') (i : c.ι) :
    attachingMap (c.ofArrowIso e) i = attachingMap c i ≫ Arrow.leftFunc.map e.hom := by
  dsimp only [attachingMap]
  exact (Category.assoc _ _ _).symm

/-- Transporting an `AttachCells` witness along an arrow isomorphism postcomposes each
characteristic cell morphism with the codomain component of the isomorphism. -/
@[scoped simp, scoped grind =]
lemma ofArrowIso_cell {Y₁ Y₂ : C} {f' : Y₁ ⟶ Y₂}
    (e : Arrow.mk f ≅ Arrow.mk f') (i : c.ι) :
    (c.ofArrowIso e).cell i = c.cell i ≫ Arrow.rightFunc.map e.hom :=
  (Category.assoc _ _ _).symm

/-- Reindexing the cell index type along an equivalence `e : ι' ≃ c.ι` reindexes the attaching
morphisms accordingly. -/
@[simp, grind =]
lemma reindex_attachingMap {ι' : Type w'} (e : ι' ≃ c.ι) (i' : ι') :
    attachingMap (c.reindex e) i' = attachingMap c (e i') := by rfl

/-- Reindexing the cell index type along an equivalence `e : ι' ≃ c.ι` reindexes the
characteristic cell morphisms accordingly. -/
@[scoped simp, scoped grind =]
lemma reindex_cell {ι' : Type w'} (e : ι' ≃ c.ι) (i' : ι') :
    (c.reindex e).cell i' = c.cell (e i') := rfl

/-- Replacing the basic cell family via `reindexCellTypes` preserves the cell index type `c.ι`. -/
@[scoped simp, scoped grind =]
lemma reindexCellTypes_iota {α' : Type t'} {A' B' : α' → C} (g' : ∀ i', A' i' ⟶ B' i')
    (a : α → α') (ha : ∀ i : α, Arrow.mk (g i) ≅ Arrow.mk (g' (a i))) :
    (c.reindexCellTypes g' a ha).ι = c.ι := rfl

/-- Replacing the basic cell family via `reindexCellTypes` composes the cell-type projection `c.π`
with `a : α → α'`. -/
@[scoped simp, scoped grind =]
lemma reindexCellTypes_pi {α' : Type t'} {A' B' : α' → C} (g' : ∀ i', A' i' ⟶ B' i')
    (a : α → α') (ha : ∀ i : α, Arrow.mk (g i) ≅ Arrow.mk (g' (a i))) (i : c.ι) :
    (c.reindexCellTypes g' a ha).π i = a (c.π i) := rfl

/-- Replacing the basic cell family via `reindexCellTypes` precomposes each attaching morphism with
the inverse domain isomorphism `(ha (c.π i)).inv`. -/
@[simp, grind =]
lemma reindexCellTypes_attachingMap {α' : Type t'} {A' B' : α' → C}
    (g' : ∀ i', A' i' ⟶ B' i') (a : α → α')
    (ha : ∀ i : α, Arrow.mk (g i) ≅ Arrow.mk (g' (a i))) (i : c.ι) :
    attachingMap (c.reindexCellTypes g' a ha) i =
      Arrow.leftFunc.map (ha (c.π i)).inv ≫ attachingMap c i :=
  Category.assoc _ _ _

/-- Replacing the basic cell family via `reindexCellTypes` precomposes each characteristic cell
morphism with the inverse codomain isomorphism `(ha (c.π i)).inv`. -/
@[scoped simp, scoped grind =]
lemma reindexCellTypes_cell {α' : Type t'} {A' B' : α' → C} (g' : ∀ i', A' i' ⟶ B' i')
    (a : α → α') (ha : ∀ i : α, Arrow.mk (g i) ≅ Arrow.mk (g' (a i))) (i : c.ι) :
    (c.reindexCellTypes g' a ha).cell i =
      Arrow.rightFunc.map (ha (c.π i)).inv ≫ c.cell i :=
  Category.assoc _ _ _

end AttachingMap

section SingleCell

variable {C : Type u} [Category.{v} C]
  {α : Type t} {A B : α → C} (g : ∀ a, A a ⟶ B a)

/-- Any pushout square `IsPushout φ (g a) f ψ` exhibits `f : X₁ ⟶ X₂` as a single-cell
attachment indexed by `PUnit.{w + 1}`, requiring no ambient `HasColimits` assumptions on `C`. -/
@[expose, simps]
def ofIsPushout {X₁ X₂ : C} {f : X₁ ⟶ X₂} {a : α} {φ : A a ⟶ X₁} {ψ : B a ⟶ X₂}
    (sq : IsPushout φ (g a) f ψ) : AttachCells.{w} g f where
  ι := PUnit.{w + 1}
  π _ := a
  cofan₁ := Cofan.mk (A a) (fun _ ↦ 𝟙 (A a))
  cofan₂ := Cofan.mk (B a) (fun _ ↦ 𝟙 (B a))
  isColimit₁ := Cofan.IsColimit.mk _ (fun s ↦ s.inj PUnit.unit)
    (fun s j ↦ by cases j; exact Category.id_comp _)
    (fun s m hm ↦ by simpa using hm PUnit.unit)
  isColimit₂ := Cofan.IsColimit.mk _ (fun s ↦ s.inj PUnit.unit)
    (fun s j ↦ by cases j; exact Category.id_comp _)
    (fun s m hm ↦ by simpa using hm PUnit.unit)
  m := g a
  g₁ := φ
  g₂ := ψ
  isPushout := sq

/-- The attaching morphism of the unique cell in `ofIsPushout` is `φ`. -/
@[simp, grind =]
lemma ofIsPushout_attachingMap {X₁ X₂ : C} {f : X₁ ⟶ X₂} {a : α}
    {φ : A a ⟶ X₁} {ψ : B a ⟶ X₂} (sq : IsPushout φ (g a) f ψ) (i : PUnit.{w + 1}) :
    attachingMap (ofIsPushout.{w} g sq) i = φ := by
  dsimp only [attachingMap]
  exact Category.id_comp φ

/-- The characteristic cell morphism of the unique cell in `ofIsPushout` is `ψ`. -/
@[simp, grind =]
lemma ofIsPushout_cell {X₁ X₂ : C} {f : X₁ ⟶ X₂} {a : α}
    {φ : A a ⟶ X₁} {ψ : B a ⟶ X₂} (sq : IsPushout φ (g a) f ψ) (i : PUnit.{w + 1}) :
    (ofIsPushout.{w} g sq).cell i = ψ :=
  Category.id_comp ψ

/-- Every basic cell morphism `g a : A a ⟶ B a` is tautologically obtained by attaching the single
cell `g a` along the identity morphism `𝟙 (A a)`. -/
@[expose]
def self (a : α) : AttachCells.{w} g (g a) :=
  ofIsPushout.{w} g IsPushout.of_id_fst

/-- The cell index type of `AttachCells.self g a` is `PUnit.{w + 1}`. -/
@[simp, grind =]
lemma self_iota (a : α) : (self.{w} g a).ι = PUnit.{w + 1} := rfl

/-- The cell-type projection of `AttachCells.self g a` is constantly `a`. -/
@[simp, grind =]
lemma self_pi (a : α) (i : PUnit.{w + 1}) : (self.{w} g a).π i = a := rfl

/-- The attaching morphism of the unique cell in `AttachCells.self g a` is `𝟙 (A a)`. -/
@[simp, grind =]
lemma self_attachingMap (a : α) (i : PUnit.{w + 1}) :
    attachingMap (self.{w} g a) i = 𝟙 (A a) :=
  ofIsPushout_attachingMap g IsPushout.of_id_fst i

/-- The characteristic cell map of the unique cell in `AttachCells.self g a` is `𝟙 (B a)`. -/
@[simp, grind =]
lemma self_cell (a : α) (i : PUnit.{w + 1}) :
    (self.{w} g a).cell i = 𝟙 (B a) :=
  ofIsPushout_cell g IsPushout.of_id_fst i

end SingleCell

/-! ### Universal Cocone Descent and Empty-Attachment Isomorphism Criterion -/

section Universal

variable {C : Type u} [Category.{v} C]
  {α : Type t} {A B : α → C} {g : ∀ a, A a ⟶ B a}
  {X₁ X₂ : C} {f : X₁ ⟶ X₂} (c : AttachCells.{w} g f)

/-- Joint-epimorphism characterization of maps out of `X₂`: two morphisms `φ, φ' : X₂ ⟶ Z`
are equal if and only if they agree after precomposition with `f` and with every cell `c.cell i`. -/
theorem hom_eq_iff {Z : C} {φ φ' : X₂ ⟶ Z} :
    φ = φ' ↔ f ≫ φ = f ≫ φ' ∧ ∀ i, c.cell i ≫ φ = c.cell i ≫ φ' :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, fun _ ↦ rfl⟩, fun ⟨h₀, h⟩ ↦ c.hom_ext h₀ h⟩

/-- Universal descent out of a cell attachment `c : AttachCells g f`: a morphism `h₀ : X₁ ⟶ Z`
together with cellwise morphisms `h i : B (c.π i) ⟶ Z` compatible along the attaching maps
`attachingMap c i ≫ h₀ = g (c.π i) ≫ h i` induces a canonical morphism `X₂ ⟶ Z`. -/
noncomputable def desc {Z : C} (h₀ : X₁ ⟶ Z) (h : (i : c.ι) → B (c.π i) ⟶ Z)
    (hcompat : ∀ i, attachingMap c i ≫ h₀ = g (c.π i) ≫ h i) : X₂ ⟶ Z :=
  c.isPushout.desc h₀ (Cofan.IsColimit.desc c.isColimit₂ h)
    (Cofan.IsColimit.hom_ext c.isColimit₁ _ _ fun i ↦ by
      rw [← Category.assoc, ← attachingMap_def, hcompat i, ← Category.assoc, c.hm,
        Category.assoc, Cofan.IsColimit.fac])

/-- Definitional unfolding of `PaperLib.HomotopicalAlgebra.AttachCells.desc` in terms of
`IsPushout.desc` and `Cofan.IsColimit.desc`. -/
lemma desc_def {Z : C} (h₀ : X₁ ⟶ Z) (h : (i : c.ι) → B (c.π i) ⟶ Z)
    (hcompat : ∀ i, attachingMap c i ≫ h₀ = g (c.π i) ≫ h i) :
    desc c h₀ h hcompat =
      c.isPushout.desc h₀ (Cofan.IsColimit.desc c.isColimit₂ h)
        (Cofan.IsColimit.hom_ext c.isColimit₁ _ _ fun i ↦ by
          rw [← Category.assoc, ← attachingMap_def, hcompat i, ← Category.assoc, c.hm,
            Category.assoc, Cofan.IsColimit.fac]) := by rfl

/-- Precomposing `desc c h₀ h hcompat` with the base map `f : X₁ ⟶ X₂` recovers `h₀`. -/
@[reassoc (attr := simp), grind =]
lemma comp_desc {Z : C} (h₀ : X₁ ⟶ Z) (h : (i : c.ι) → B (c.π i) ⟶ Z)
    (hcompat : ∀ i, attachingMap c i ≫ h₀ = g (c.π i) ≫ h i) :
    f ≫ desc c h₀ h hcompat = h₀ :=
  c.isPushout.inl_desc _ _ _

/-- Precomposing `desc c h₀ h hcompat` with the `i`-th cell morphism `c.cell i` recovers `h i`. -/
@[reassoc (attr := simp), grind =]
lemma cell_comp_desc {Z : C} (h₀ : X₁ ⟶ Z) (h : (i : c.ι) → B (c.π i) ⟶ Z)
    (hcompat : ∀ i, attachingMap c i ≫ h₀ = g (c.π i) ≫ h i) (i : c.ι) :
    c.cell i ≫ desc c h₀ h hcompat = h i := by
  rw [_root_.HomotopicalAlgebra.AttachCells.cell_def, Category.assoc, desc_def,
    IsPushout.inr_desc, Cofan.IsColimit.fac]

/-- Uniqueness of universal descent out of `c : AttachCells g f`: any map `φ : X₂ ⟶ Z` with
restrictions `f ≫ φ = h₀` and `c.cell i ≫ φ = h i` equals `desc c h₀ h hcompat`. -/
theorem desc_unique {Z : C} {h₀ : X₁ ⟶ Z} {h : (i : c.ι) → B (c.π i) ⟶ Z}
    (hcompat : ∀ i, attachingMap c i ≫ h₀ = g (c.π i) ≫ h i) {φ : X₂ ⟶ Z}
    (hφ₀ : f ≫ φ = h₀) (hφ : ∀ i, c.cell i ≫ φ = h i) :
    φ = desc c h₀ h hcompat :=
  c.hom_ext (by rw [hφ₀, comp_desc]) (fun i ↦ by rw [hφ i, cell_comp_desc])

/-- Eta-reduction for `AttachCells.desc`: descending the restrictions of `φ : X₂ ⟶ Z` along `f`
and each `c.cell i` recovers `φ`. -/
@[simp, grind =]
lemma desc_eta {Z : C} (φ : X₂ ⟶ Z) :
    desc c (f ≫ φ) (fun i ↦ c.cell i ≫ φ) (fun i ↦ by simp) = φ :=
  (desc_unique c _ rfl (fun _ ↦ rfl)).symm

/-- Universal property of `c : AttachCells g f` as a bijection between morphisms `X₂ ⟶ Z`
and compatible pairs `(h₀, h)` of `h₀ : X₁ ⟶ Z` and `h : (i : c.ι) → B (c.π i) ⟶ Z`
satisfying `attachingMap c i ≫ h₀ = g (c.π i) ≫ h i` for every `i : c.ι`. -/
noncomputable def homEquiv (Z : C) :
    (X₂ ⟶ Z) ≃ {p : (X₁ ⟶ Z) × ((i : c.ι) → B (c.π i) ⟶ Z) //
      ∀ i, attachingMap c i ≫ p.1 = g (c.π i) ≫ p.2 i} where
  toFun φ := ⟨(f ≫ φ, fun i ↦ c.cell i ≫ φ), fun i ↦ by simp⟩
  invFun p := desc c p.1.1 p.1.2 p.2
  left_inv φ := desc_eta c φ
  right_inv p := by ext <;> simp

/-- First component of `homEquiv c Z φ` on the base object `X₁`. -/
@[simp, grind =]
lemma homEquiv_apply_fst (Z : C) (φ : X₂ ⟶ Z) :
    (homEquiv c Z φ).1.1 = f ≫ φ := by rfl

/-- Second component of `homEquiv c Z φ` on the `i`-th attached cell `B (c.π i)`. -/
@[simp, grind =]
lemma homEquiv_apply_snd (Z : C) (φ : X₂ ⟶ Z) (i : c.ι) :
    (homEquiv c Z φ).1.2 i = c.cell i ≫ φ := by rfl

/-- Inverse of `homEquiv c Z` is universal descent `AttachCells.desc`. -/
@[simp, grind =]
lemma homEquiv_symm_apply (Z : C)
    (p : {p : (X₁ ⟶ Z) × ((i : c.ι) → B (c.π i) ⟶ Z) //
      ∀ i, attachingMap c i ≫ p.1 = g (c.π i) ≫ p.2 i}) :
    (homEquiv c Z).symm p = desc c p.1.1 p.1.2 p.2 := by rfl

/-- When the index type `c.ι` of an attachment is empty, both coproduct vertices `c.cofan₁.pt`
and `c.cofan₂.pt` are initial objects, so the coproduct morphism `c.m` is an isomorphism. -/
theorem isIso_m_of_isEmpty [IsEmpty c.ι] : IsIso c.m :=
  ⟨⟨Cofan.IsColimit.desc c.isColimit₂ isEmptyElim,
    Cofan.IsColimit.hom_ext c.isColimit₁ _ _ isEmptyElim,
    Cofan.IsColimit.hom_ext c.isColimit₂ _ _ isEmptyElim⟩⟩

/-- Attaching an empty family of cells produces an isomorphism `IsIso f`, without any ambient
colimit assumptions on `C`. -/
theorem isIso_of_isEmpty [IsEmpty c.ι] : IsIso f := by
  have : IsIso c.m := isIso_m_of_isEmpty c
  exact c.isPushout.isIso_inl_of_isIso

/-- In a category with an initial object, a map `f : X₁ ⟶ X₂` is an isomorphism if and only if
it admits an `AttachCells.{w} g f` presentation with empty cell index type. -/
theorem isIso_iff_exists_isEmpty [HasInitial C] :
    IsIso f ↔ ∃ c' : AttachCells.{w} g f, IsEmpty c'.ι :=
  ⟨fun _ ↦ ⟨_root_.HomotopicalAlgebra.AttachCells.ofIsIso.{w} g f, inferInstance⟩,
    fun ⟨c', _⟩ ↦ isIso_of_isEmpty c'⟩

end Universal

/-! ### Stability Under Cobase Change, Coproducts, Colimit-Preserving Functors, and Lifting -/

section Stability

variable {C : Type u} [Category.{v} C]
  {α : Type t} {A B : α → C} {g : ∀ a, A a ⟶ B a}
  {X₁ X₂ : C} {f : X₁ ⟶ X₂} (c : AttachCells.{w} g f)

/-- Cobase change (pushout stability) of a cell attachment: given `c : AttachCells g f` and a
pushout square `IsPushout k f f' k'`, horizontal pushout pasting equips `f' : Y₁ ⟶ Y₂` with a
cell-attachment structure over the same cells `c.ι`. -/
@[expose, simps]
def cobaseChange {Y₁ Y₂ : C} {k : X₁ ⟶ Y₁} {k' : X₂ ⟶ Y₂} {f' : Y₁ ⟶ Y₂}
    (sq : IsPushout k f f' k') : AttachCells.{w} g f' where
  ι := c.ι
  π := c.π
  cofan₁ := c.cofan₁
  cofan₂ := c.cofan₂
  isColimit₁ := c.isColimit₁
  isColimit₂ := c.isColimit₂
  m := c.m
  hm := c.hm
  g₁ := c.g₁ ≫ k
  g₂ := c.g₂ ≫ k'
  isPushout := c.isPushout.paste_horiz sq

/-- Under cobase change along `IsPushout k f f' k'`, each attaching morphism is postcomposed with
`k : X₁ ⟶ Y₁`. -/
@[simp, grind =]
lemma cobaseChange_attachingMap {Y₁ Y₂ : C} {k : X₁ ⟶ Y₁} {k' : X₂ ⟶ Y₂}
    {f' : Y₁ ⟶ Y₂} (sq : IsPushout k f f' k') (i : c.ι) :
    attachingMap (cobaseChange c sq) i = attachingMap c i ≫ k := by
  dsimp only [attachingMap]
  exact (Category.assoc _ _ _).symm

/-- Under cobase change along `IsPushout k f f' k'`, each characteristic cell morphism is
postcomposed with `k' : X₂ ⟶ Y₂`. -/
@[simp, grind =]
lemma cobaseChange_cell {Y₁ Y₂ : C} {k : X₁ ⟶ Y₁} {k' : X₂ ⟶ Y₂}
    {f' : Y₁ ⟶ Y₂} (sq : IsPushout k f f' k') (i : c.ι) :
    (cobaseChange c sq).cell i = c.cell i ≫ k' :=
  (Category.assoc _ _ _).symm

/-- Specialization of `AttachCells.cobaseChange` to the canonical pushout `Limits.pushout.inr f k`
along a morphism `k : X₁ ⟶ Y₁`. -/
@[expose]
noncomputable def pushout {Y₁ : C} (k : X₁ ⟶ Y₁) [HasPushout f k] :
    AttachCells.{w} g (Limits.pushout.inr f k) :=
  cobaseChange c (IsPushout.of_hasPushout f k).flip

/-- The cell index type of `pushout c k` equals `c.ι`. -/
@[simp, grind =]
lemma pushout_iota {Y₁ : C} (k : X₁ ⟶ Y₁) [HasPushout f k] :
    (pushout c k).ι = c.ι := rfl

/-- The cell-type projection of `pushout c k` equals `c.π`. -/
@[simp, grind =]
lemma pushout_pi {Y₁ : C} (k : X₁ ⟶ Y₁) [HasPushout f k] (i : c.ι) :
    (pushout c k).π i = c.π i := rfl

/-- Each attaching morphism of `pushout c k` is the original attaching morphism followed by `k`. -/
@[simp, grind =]
lemma pushout_attachingMap {Y₁ : C} (k : X₁ ⟶ Y₁) [HasPushout f k] (i : c.ι) :
    attachingMap (pushout c k) i = attachingMap c i ≫ k :=
  cobaseChange_attachingMap c (IsPushout.of_hasPushout f k).flip i

/-- Each characteristic cell morphism of `pushout c k` is the original characteristic cell morphism
followed by `Limits.pushout.inl f k`. -/
@[simp, grind =]
lemma pushout_cell {Y₁ : C} (k : X₁ ⟶ Y₁) [HasPushout f k] (i : c.ι) :
    (pushout c k).cell i = c.cell i ≫ Limits.pushout.inl f k :=
  cobaseChange_cell c (IsPushout.of_hasPushout f k).flip i

/-- Coproduct injection family on `ι₁ ⊕ ι₂` induced by two cofans `cf₁` and `cf₂` into
`cf₁.pt ⨿ cf₂.pt`. -/
noncomputable def sumCofanInj {ι₁ ι₂ : Type w} {π₁ : ι₁ → α} {π₂ : ι₂ → α}
    {F : α → C} (cf₁ : Cofan (fun i ↦ F (π₁ i))) (cf₂ : Cofan (fun j ↦ F (π₂ j)))
    [HasBinaryCoproduct cf₁.pt cf₂.pt] :
    (x : ι₁ ⊕ ι₂) → F (Sum.elim π₁ π₂ x) ⟶ cf₁.pt ⨿ cf₂.pt
  | .inl i => cf₁.inj i ≫ Limits.coprod.inl
  | .inr j => cf₂.inj j ≫ Limits.coprod.inr

/-- Definitional unfolding of `AttachCells.sumCofanInj`. -/
lemma sumCofanInj_def {ι₁ ι₂ : Type w} {π₁ : ι₁ → α} {π₂ : ι₂ → α}
    {F : α → C} (cf₁ : Cofan (fun i ↦ F (π₁ i))) (cf₂ : Cofan (fun j ↦ F (π₂ j)))
    [HasBinaryCoproduct cf₁.pt cf₂.pt] (x : ι₁ ⊕ ι₂) :
    sumCofanInj cf₁ cf₂ x =
      match x with
      | .inl i => cf₁.inj i ≫ Limits.coprod.inl
      | .inr j => cf₂.inj j ≫ Limits.coprod.inr := by
  cases x <;> rfl

/-- On a left-summand index `.inl i`, `sumCofanInj cf₁ cf₂` is `cf₁.inj i ≫ coprod.inl`. -/
@[simp, grind =]
lemma sumCofanInj_inl {ι₁ ι₂ : Type w} {π₁ : ι₁ → α} {π₂ : ι₂ → α}
    {F : α → C} (cf₁ : Cofan (fun i ↦ F (π₁ i))) (cf₂ : Cofan (fun j ↦ F (π₂ j)))
    [HasBinaryCoproduct cf₁.pt cf₂.pt] (i : ι₁) :
    sumCofanInj cf₁ cf₂ (.inl i) = cf₁.inj i ≫ Limits.coprod.inl := by rfl

/-- On a right-summand index `.inr j`, `sumCofanInj cf₁ cf₂` is `cf₂.inj j ≫ coprod.inr`. -/
@[simp, grind =]
lemma sumCofanInj_inr {ι₁ ι₂ : Type w} {π₁ : ι₁ → α} {π₂ : ι₂ → α}
    {F : α → C} (cf₁ : Cofan (fun i ↦ F (π₁ i))) (cf₂ : Cofan (fun j ↦ F (π₂ j)))
    [HasBinaryCoproduct cf₁.pt cf₂.pt] (j : ι₂) :
    sumCofanInj cf₁ cf₂ (.inr j) = cf₂.inj j ≫ Limits.coprod.inr := by rfl

/-- Given colimit cofans `cf₁` and `cf₂`, the combined cofan over `ι₁ ⊕ ι₂` with vertex
`cf₁.pt ⨿ cf₂.pt` is a colimit cofan. -/
noncomputable def sumCofanIsColimit {ι₁ ι₂ : Type w}
    {π₁ : ι₁ → α} {π₂ : ι₂ → α}
    (F : α → C) (cf₁ : Cofan (fun i ↦ F (π₁ i))) (cf₂ : Cofan (fun j ↦ F (π₂ j)))
    (hcf₁ : IsColimit cf₁) (hcf₂ : IsColimit cf₂) [HasBinaryCoproduct cf₁.pt cf₂.pt] :
    IsColimit (Cofan.mk (cf₁.pt ⨿ cf₂.pt) (sumCofanInj cf₁ cf₂)) :=
  Cofan.IsColimit.mk _
    (fun s ↦ Limits.coprod.desc
      (Cofan.IsColimit.desc hcf₁ (fun i ↦ s.inj (.inl i)))
      (Cofan.IsColimit.desc hcf₂ (fun j ↦ s.inj (.inr j))))
    (fun s x ↦ by
      cases x with
      | inl i =>
        dsimp [sumCofanInj]
        rw [Category.assoc, Limits.coprod.inl_desc]
        exact Cofan.IsColimit.fac hcf₁ (fun i ↦ s.inj (.inl i)) i
      | inr j =>
        dsimp [sumCofanInj]
        rw [Category.assoc, Limits.coprod.inr_desc]
        exact Cofan.IsColimit.fac hcf₂ (fun j ↦ s.inj (.inr j)) j)
    (fun s m hm ↦ by
      apply Limits.coprod.hom_ext
      · rw [Limits.coprod.inl_desc]
        apply Cofan.IsColimit.hom_ext hcf₁
        intro i
        have hi : cf₁.inj i ≫ Limits.coprod.inl ≫ m = s.inj (.inl i) := by
          simpa [sumCofanInj] using hm (.inl i)
        exact hi.trans (Cofan.IsColimit.fac hcf₁ (fun i ↦ s.inj (.inl i)) i).symm
      · rw [Limits.coprod.inr_desc]
        apply Cofan.IsColimit.hom_ext hcf₂
        intro j
        have hj : cf₂.inj j ≫ Limits.coprod.inr ≫ m = s.inj (.inr j) := by
          simpa [sumCofanInj] using hm (.inr j)
        exact hj.trans (Cofan.IsColimit.fac hcf₂ (fun j ↦ s.inj (.inr j)) j).symm)

private lemma isPushout_coprod_map {W₁ X₁ Y₁ Z₁ W₂ X₂ Y₂ Z₂ : C}
    {t₁ : W₁ ⟶ X₁} {l₁ : W₁ ⟶ Y₁} {r₁ : X₁ ⟶ Z₁} {b₁ : Y₁ ⟶ Z₁}
    {t₂ : W₂ ⟶ X₂} {l₂ : W₂ ⟶ Y₂} {r₂ : X₂ ⟶ Z₂} {b₂ : Y₂ ⟶ Z₂}
    [HasBinaryCoproduct W₁ W₂] [HasBinaryCoproduct X₁ X₂]
    [HasBinaryCoproduct Y₁ Y₂] [HasBinaryCoproduct Z₁ Z₂]
    (sq₁ : IsPushout t₁ l₁ r₁ b₁) (sq₂ : IsPushout t₂ l₂ r₂ b₂) :
    IsPushout (Limits.coprod.map t₁ t₂) (Limits.coprod.map l₁ l₂)
      (Limits.coprod.map r₁ r₂) (Limits.coprod.map b₁ b₂) := by
  refine IsPushout.mk' ?_ ?_ ?_
  · apply Limits.coprod.hom_ext <;> simp [sq₁.w_assoc, sq₂.w_assoc]
  · intro T φ φ' h₁ h₂
    apply Limits.coprod.hom_ext
    · exact sq₁.hom_ext
        (by simpa using Limits.coprod.inl ≫= h₁)
        (by simpa using Limits.coprod.inl ≫= h₂)
    · exact sq₂.hom_ext
        (by simpa using Limits.coprod.inr ≫= h₁)
        (by simpa using Limits.coprod.inr ≫= h₂)
  · intro T a b hab
    have hab₁ : t₁ ≫ Limits.coprod.inl ≫ a = l₁ ≫ Limits.coprod.inl ≫ b := by
      simpa using Limits.coprod.inl ≫= hab
    have hab₂ : t₂ ≫ Limits.coprod.inr ≫ a = l₂ ≫ Limits.coprod.inr ≫ b := by
      simpa using Limits.coprod.inr ≫= hab
    refine ⟨Limits.coprod.desc (sq₁.desc _ _ hab₁) (sq₂.desc _ _ hab₂), ?_, ?_⟩
    · apply Limits.coprod.hom_ext <;> simp
    · apply Limits.coprod.hom_ext <;> simp

/-- Binary coproduct of attachments: given `c : AttachCells g f` and `c₂ : AttachCells g f₂`
in a category with binary coproducts, `Limits.coprod.map f f₂` is obtained by attaching the
disjoint union `c.ι ⊕ c₂.ι` of their cells. -/
@[expose, simps ι π cofan₁ cofan₂ m g₁ g₂]
noncomputable def coprod [HasBinaryCoproducts C] {Y₁ Y₂ : C} {f₂ : Y₁ ⟶ Y₂}
    (c₂ : AttachCells.{w} g f₂) : AttachCells.{w} g (Limits.coprod.map f f₂) where
  ι := c.ι ⊕ c₂.ι
  π := Sum.elim c.π c₂.π
  cofan₁ := Cofan.mk (c.cofan₁.pt ⨿ c₂.cofan₁.pt) (sumCofanInj c.cofan₁ c₂.cofan₁)
  cofan₂ := Cofan.mk (c.cofan₂.pt ⨿ c₂.cofan₂.pt) (sumCofanInj c.cofan₂ c₂.cofan₂)
  isColimit₁ := sumCofanIsColimit A c.cofan₁ c₂.cofan₁ c.isColimit₁ c₂.isColimit₁
  isColimit₂ := sumCofanIsColimit B c.cofan₂ c₂.cofan₂ c.isColimit₂ c₂.isColimit₂
  m := Limits.coprod.map c.m c₂.m
  hm x := by cases x <;> simp
  g₁ := Limits.coprod.map c.g₁ c₂.g₁
  g₂ := Limits.coprod.map c.g₂ c₂.g₂
  isPushout := by exact isPushout_coprod_map c.isPushout c₂.isPushout

/-- The attaching morphism of a left-summand cell `.inl i` in `coprod c c₂` is
`attachingMap c i` followed by `Limits.coprod.inl`. -/
@[simp, grind =]
lemma coprod_attachingMap_inl [HasBinaryCoproducts C] {Y₁ Y₂ : C} {f₂ : Y₁ ⟶ Y₂}
    (c₂ : AttachCells.{w} g f₂) (i : c.ι) :
    attachingMap (coprod c c₂) (.inl i) = attachingMap c i ≫ Limits.coprod.inl := by
  dsimp [attachingMap, coprod]
  simp

/-- The attaching map of a right-summand cell `.inr j` in `coprod c c₂` is
`attachingMap c₂ j` followed by `Limits.coprod.inr`. -/
@[simp, grind =]
lemma coprod_attachingMap_inr [HasBinaryCoproducts C] {Y₁ Y₂ : C} {f₂ : Y₁ ⟶ Y₂}
    (c₂ : AttachCells.{w} g f₂) (j : c₂.ι) :
    attachingMap (coprod c c₂) (.inr j) = attachingMap c₂ j ≫ Limits.coprod.inr := by
  dsimp [attachingMap, coprod]
  simp

/-- The characteristic cell map of a left-summand cell `.inl i` in `coprod c c₂` is `c.cell i`
followed by `Limits.coprod.inl`. -/
@[simp, grind =]
lemma coprod_cell_inl [HasBinaryCoproducts C] {Y₁ Y₂ : C} {f₂ : Y₁ ⟶ Y₂}
    (c₂ : AttachCells.{w} g f₂) (i : c.ι) :
    (coprod c c₂).cell (.inl i) = c.cell i ≫ Limits.coprod.inl := by
  dsimp [_root_.HomotopicalAlgebra.AttachCells.cell, coprod]
  simp

/-- The characteristic cell morphism of a right-summand cell `.inr j` in `coprod c c₂` is
`c₂.cell j` followed by `Limits.coprod.inr`. -/
@[simp, grind =]
lemma coprod_cell_inr [HasBinaryCoproducts C] {Y₁ Y₂ : C} {f₂ : Y₁ ⟶ Y₂}
    (c₂ : AttachCells.{w} g f₂) (j : c₂.ι) :
    (coprod c c₂).cell (.inr j) = c₂.cell j ≫ Limits.coprod.inr := by
  dsimp [_root_.HomotopicalAlgebra.AttachCells.cell, coprod]
  simp

/-- Given a `κ`-indexed family of colimit cofans `cf k`, the combined cofan over `Σ k, ι k` with
vertex `∐ fun k ↦ (cf k).pt` is a colimit cofan. -/
noncomputable def sigmaCofanIsColimit {κ : Type w} {ι : κ → Type w}
    {F : (k : κ) → ι k → C} (cf : ∀ k, Cofan (F k)) (hcf : ∀ k, IsColimit (cf k))
    [HasCoproduct (fun k ↦ (cf k).pt)] :
    IsColimit (Cofan.mk (∐ fun k ↦ (cf k).pt)
      (fun p : Σ k, ι k ↦ (cf p.1).inj p.2 ≫ Sigma.ι (fun k ↦ (cf k).pt) p.1) :
      Cofan (fun p : Σ k, ι k ↦ F p.1 p.2)) :=
  Cofan.IsColimit.mk _
    (fun s ↦ Sigma.desc (fun k ↦ Cofan.IsColimit.desc (hcf k) (fun i ↦ s.inj ⟨k, i⟩)))
    (fun s ⟨k, i⟩ ↦ by
      dsimp
      rw [Category.assoc, Sigma.ι_comp_desc]
      exact Cofan.IsColimit.fac (hcf k) (fun i ↦ s.inj ⟨k, i⟩) i)
    (fun s m hm ↦ by
      dsimp at m hm ⊢
      apply Sigma.hom_ext
      intro k
      rw [Sigma.ι_comp_desc]
      apply Cofan.IsColimit.hom_ext (hcf k)
      intro i
      rw [Cofan.IsColimit.fac]
      simpa using hm ⟨k, i⟩)

private lemma isPushout_sigma_map {κ : Type w} [HasColimitsOfShape (Discrete κ) C]
    {W X Y Z : κ → C} {t : ∀ k, W k ⟶ X k} {l : ∀ k, W k ⟶ Y k}
    {r : ∀ k, X k ⟶ Z k} {b : ∀ k, Y k ⟶ Z k}
    (sq : ∀ k, IsPushout (t k) (l k) (r k) (b k)) :
    IsPushout (Limits.Sigma.map t) (Limits.Sigma.map l)
      (Limits.Sigma.map r) (Limits.Sigma.map b) := by
  refine IsPushout.mk' ?_ ?_ ?_
  · apply Sigma.hom_ext; intro k; simp [(sq k).w_assoc]
  · intro T φ φ' h₁ h₂
    apply Sigma.hom_ext; intro k
    exact (sq k).hom_ext
      (by simpa using Sigma.ι X k ≫= h₁)
      (by simpa using Sigma.ι Y k ≫= h₂)
  · intro T u v huv
    have huv' (k : κ) : t k ≫ Sigma.ι X k ≫ u = l k ≫ Sigma.ι Y k ≫ v := by
      simpa using Sigma.ι W k ≫= huv
    refine ⟨Sigma.desc (fun k ↦ (sq k).desc _ _ (huv' k)), ?_, ?_⟩
    · apply Sigma.hom_ext; intro k; simp
    · apply Sigma.hom_ext; intro k; simp

/-- `κ`-indexed coproduct of cell attachments: given a family `ck k : AttachCells.{w} g (fk k)`
indexed by `κ : Type w` in a category with `κ`-indexed coproducts, `Limits.Sigma.map fk` is
obtained by attaching the sigma-indexed family `Σ k : κ, (ck k).ι` of cells. -/
@[expose, simps ι π cofan₁ cofan₂ m g₁ g₂]
noncomputable def sigma {κ : Type w} [HasColimitsOfShape (Discrete κ) C] {Y₁ Y₂ : κ → C}
    {fk : ∀ k, Y₁ k ⟶ Y₂ k} (ck : ∀ k, AttachCells.{w} g (fk k)) :
    AttachCells.{w} g (Limits.Sigma.map fk) where
  ι := Σ k : κ, (ck k).ι
  π p := (ck p.1).π p.2
  cofan₁ := Cofan.mk (∐ fun k ↦ (ck k).cofan₁.pt)
    (fun p ↦ (ck p.1).cofan₁.inj p.2 ≫ Sigma.ι (fun k ↦ (ck k).cofan₁.pt) p.1)
  cofan₂ := Cofan.mk (∐ fun k ↦ (ck k).cofan₂.pt)
    (fun p ↦ (ck p.1).cofan₂.inj p.2 ≫ Sigma.ι (fun k ↦ (ck k).cofan₂.pt) p.1)
  isColimit₁ := sigmaCofanIsColimit (fun k ↦ (ck k).cofan₁) (fun k ↦ (ck k).isColimit₁)
  isColimit₂ := sigmaCofanIsColimit (fun k ↦ (ck k).cofan₂) (fun k ↦ (ck k).isColimit₂)
  m := Limits.Sigma.map (fun k ↦ (ck k).m)
  hm p := by simp
  g₁ := Limits.Sigma.map (fun k ↦ (ck k).g₁)
  g₂ := Limits.Sigma.map (fun k ↦ (ck k).g₂)
  isPushout := by exact isPushout_sigma_map (fun k ↦ (ck k).isPushout)

/-- The attaching morphism of cell `⟨k, i⟩` in `AttachCells.sigma ck` is `attachingMap (ck k) i`
followed by the coproduct injection `Sigma.ι Y₁ k`. -/
@[simp, grind =]
lemma sigma_attachingMap {κ : Type w} [HasColimitsOfShape (Discrete κ) C] {Y₁ Y₂ : κ → C}
    {fk : ∀ k, Y₁ k ⟶ Y₂ k} (ck : ∀ k, AttachCells.{w} g (fk k))
    (k : κ) (i : (ck k).ι) :
    attachingMap (sigma ck) ⟨k, i⟩ = attachingMap (ck k) i ≫ Sigma.ι Y₁ k := by
  dsimp [attachingMap, sigma]
  simp

/-- The characteristic cell map of cell `⟨k, i⟩` in `AttachCells.sigma ck` is `(ck k).cell i`
followed by the coproduct injection `Sigma.ι Y₂ k`. -/
@[simp, grind =]
lemma sigma_cell {κ : Type w} [HasColimitsOfShape (Discrete κ) C] {Y₁ Y₂ : κ → C}
    {fk : ∀ k, Y₁ k ⟶ Y₂ k} (ck : ∀ k, AttachCells.{w} g (fk k))
    (k : κ) (i : (ck k).ι) :
    (sigma ck).cell ⟨k, i⟩ = (ck k).cell i ≫ Sigma.ι Y₂ k := by
  dsimp [_root_.HomotopicalAlgebra.AttachCells.cell, sigma]
  simp

/-- Functorial image of a cell attachment `c : AttachCells g f` under a functor `F : C ⥤ D`
preserving the domain and codomain cell coproducts of `c` as well as its attaching pushout span
`span c.g₁ c.m`. -/
@[expose, simps]
noncomputable def map {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
    [PreservesColimit (Discrete.functor fun i ↦ A (c.π i)) F]
    [PreservesColimit (Discrete.functor fun i ↦ B (c.π i)) F]
    [PreservesColimit (span c.g₁ c.m) F] :
    AttachCells.{w} (fun a ↦ F.map (g a)) (F.map f) where
  ι := c.ι
  π := c.π
  cofan₁ := Cofan.mk (F.obj c.cofan₁.pt) (fun i ↦ F.map (c.cofan₁.inj i))
  cofan₂ := Cofan.mk (F.obj c.cofan₂.pt) (fun i ↦ F.map (c.cofan₂.inj i))
  isColimit₁ := isColimitCofanMkObjOfIsColimit F (fun i ↦ A (c.π i)) c.cofan₁.inj
    (IsColimit.ofIsoColimit c.isColimit₁ (Cofan.ext (Iso.refl _) (by simp)))
  isColimit₂ := isColimitCofanMkObjOfIsColimit F (fun i ↦ B (c.π i)) c.cofan₂.inj
    (IsColimit.ofIsoColimit c.isColimit₂ (Cofan.ext (Iso.refl _) (by simp)))
  m := F.map c.m
  hm i := by
    dsimp
    rw [← F.map_comp, c.hm, F.map_comp]
  g₁ := F.map c.g₁
  g₂ := F.map c.g₂
  isPushout := c.isPushout.map F

/-- Mapping a cell attachment under `F` maps each attaching morphism via `F.map`. -/
@[simp, grind =]
lemma map_attachingMap {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
    [PreservesColimit (Discrete.functor fun i ↦ A (c.π i)) F]
    [PreservesColimit (Discrete.functor fun i ↦ B (c.π i)) F]
    [PreservesColimit (span c.g₁ c.m) F] (i : c.ι) :
    attachingMap (map c F) i = F.map (attachingMap c i) := by
  dsimp only [attachingMap]
  exact (F.map_comp _ _).symm

/-- Mapping a cell attachment under `F` maps each characteristic cell morphism via `F.map`. -/
@[simp, grind =]
lemma map_cell {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
    [PreservesColimit (Discrete.functor fun i ↦ A (c.π i)) F]
    [PreservesColimit (Discrete.functor fun i ↦ B (c.π i)) F]
    [PreservesColimit (span c.g₁ c.m) F] (i : c.ι) :
    (map c F).cell i = F.map (c.cell i) :=
  (F.map_comp _ _).symm

/-- Image of a cell attachment `c : AttachCells g f` under a left adjoint `F` (`adj : F ⊣ U`),
using internal colimit preservation of left adjoints without requiring caller `PreservesColimit`
instances. -/
@[expose]
noncomputable def mapOfAdjunction {D : Type u'} [Category.{v'} D] {F : C ⥤ D} {U : D ⥤ C}
    (adj : F ⊣ U) : AttachCells.{w} (fun a ↦ F.map (g a)) (F.map f) :=
  have : PreservesColimitsOfSize.{w, w} F := by exact adj.leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{0, 0} F := by exact adj.leftAdjoint_preservesColimits
  map c F

/-- Mapping along a left adjoint preserves the cell index type `c.ι`. -/
@[simp, grind =]
lemma mapOfAdjunction_iota {D : Type u'} [Category.{v'} D] {F : C ⥤ D} {U : D ⥤ C}
    (adj : F ⊣ U) : (mapOfAdjunction c adj).ι = c.ι := rfl

/-- Mapping along a left adjoint preserves the cell-type projection `c.π`. -/
@[simp, grind =]
lemma mapOfAdjunction_pi {D : Type u'} [Category.{v'} D] {F : C ⥤ D} {U : D ⥤ C}
    (adj : F ⊣ U) (i : c.ι) : (mapOfAdjunction c adj).π i = c.π i := rfl

/-- Mapping along a left adjoint `F` (`adj : F ⊣ U`) applies `F.map` to each attaching morphism. -/
@[simp, grind =]
lemma mapOfAdjunction_attachingMap {D : Type u'} [Category.{v'} D] {F : C ⥤ D} {U : D ⥤ C}
    (adj : F ⊣ U) (i : c.ι) :
    attachingMap (mapOfAdjunction c adj) i = F.map (attachingMap c i) := by
  dsimp only [attachingMap]
  exact (F.map_comp _ _).symm

/-- Mapping along a left adjoint `F` (`adj : F ⊣ U`) applies `F.map` to each cell morphism. -/
@[simp, grind =]
lemma mapOfAdjunction_cell {D : Type u'} [Category.{v'} D] {F : C ⥤ D} {U : D ⥤ C}
    (adj : F ⊣ U) (i : c.ι) :
    (mapOfAdjunction c adj).cell i = F.map (c.cell i) :=
  (F.map_comp _ _).symm

/-- Explicit diagonal filler out of `c : AttachCells g f` assembled from a base morphism
`u : X₁ ⟶ E` and chosen cellwise lifts `l : (i : c.ι) → B (c.π i) ⟶ E` satisfying the
upper-triangle compatibility `g (c.π i) ≫ l i = attachingMap c i ≫ u`. -/
noncomputable def lift {E : C} (u : X₁ ⟶ E) (l : (i : c.ι) → B (c.π i) ⟶ E)
    (hl₁ : ∀ i, g (c.π i) ≫ l i = attachingMap c i ≫ u) : X₂ ⟶ E :=
  desc c u l (fun i ↦ (hl₁ i).symm)

/-- Definitional unfolding of `AttachCells.lift` in terms of `AttachCells.desc`. -/
lemma lift_def {E : C} (u : X₁ ⟶ E) (l : (i : c.ι) → B (c.π i) ⟶ E)
    (hl₁ : ∀ i, g (c.π i) ≫ l i = attachingMap c i ≫ u) :
    lift c u l hl₁ = desc c u l (fun i ↦ (hl₁ i).symm) := by rfl

/-- Upper-triangle law for `AttachCells.lift`: precomposing with `f` recovers `u`. -/
@[reassoc (attr := simp), grind =]
lemma comp_lift {E : C} (u : X₁ ⟶ E) (l : (i : c.ι) → B (c.π i) ⟶ E)
    (hl₁ : ∀ i, g (c.π i) ≫ l i = attachingMap c i ≫ u) :
    f ≫ lift c u l hl₁ = u :=
  comp_desc c u l _

/-- Restriction of `AttachCells.lift` to the `i`-th cell `c.cell i` recovers the chosen cellwise
lift `l i`. -/
@[reassoc (attr := simp), grind =]
lemma cell_comp_lift {E : C} (u : X₁ ⟶ E) (l : (i : c.ι) → B (c.π i) ⟶ E)
    (hl₁ : ∀ i, g (c.π i) ≫ l i = attachingMap c i ≫ u) (i : c.ι) :
    c.cell i ≫ lift c u l hl₁ = l i :=
  cell_comp_desc c u l _ i

/-- Lower-triangle identity for `AttachCells.lift`: given an outer commutative square
`u ≫ p = f ≫ v` and cellwise lower triangles `l i ≫ p = c.cell i ≫ v`, the assembled filler
satisfies `lift c u l hl₁ ≫ p = v`. -/
@[reassoc]
lemma lift_comp {E B₀ : C} {p : E ⟶ B₀} {u : X₁ ⟶ E} {v : X₂ ⟶ B₀}
    (w : u ≫ p = f ≫ v) {l : (i : c.ι) → B (c.π i) ⟶ E}
    (hl₁ : ∀ i, g (c.π i) ≫ l i = attachingMap c i ≫ u)
    (hl₂ : ∀ i, l i ≫ p = c.cell i ≫ v) :
    lift c u l hl₁ ≫ p = v :=
  c.hom_ext (by rw [comp_lift_assoc c, w]) (fun i ↦ by rw [cell_comp_lift_assoc c, hl₂ i])

/-- Cellwise left lifting property for `c : AttachCells g f`: if each attached cell map
`g (c.π i)` (`i : c.ι`) has the left lifting property against `p`, then `f : X₁ ⟶ X₂`
has the left lifting property against `p`. -/
theorem hasLiftingProperty {E B₀ : C} (p : E ⟶ B₀)
    (hp : ∀ i : c.ι, HasLiftingProperty (g (c.π i)) p) :
    HasLiftingProperty f p where
  sq_hasLift {u v} sq := by
    have hcell (i : c.ι) : CommSq (attachingMap c i ≫ u) (g (c.π i)) p (c.cell i ≫ v) :=
      ⟨by rw [Category.assoc, sq.w, ← Category.assoc, attachingMap_comp, Category.assoc]⟩
    have : ∀ i : c.ι, HasLiftingProperty (g (c.π i)) p := hp
    exact ⟨⟨{
      l := lift c u (fun i ↦ (hcell i).lift) (fun i ↦ (hcell i).fac_left)
      fac_left := comp_lift c _ _ _
      fac_right := lift_comp c sq.w _ (fun i ↦ (hcell i).fac_right) }⟩⟩

end Stability

end AttachCells

/-! ### Concrete `[Nontrivial]` Positive and Negative Witnesses in `Type u` -/

section TypeWitnesses

/-- The `0`-cell basic family in `Type u`, indexed by `Unit`, sending `()` to the unique map
`PEmpty.{u + 1} ⟶ PUnit.{u + 1}` adjoining a single point along an empty boundary. -/
def pointBasicCell : Unit → (PEmpty.{u + 1} ⟶ PUnit.{u + 1}) :=
  fun _ ↦ TypeCat.ofHom PEmpty.elim

/-- Definitional unfolding of `PaperLib.HomotopicalAlgebra.pointBasicCell`. -/
lemma pointBasicCell_def (u₀ : Unit) :
    pointBasicCell.{u} u₀ = TypeCat.ofHom PEmpty.elim := rfl

private lemma isPushout_ofInjective {X₁ X₂ : Type u} {f : X₁ ⟶ X₂} (hf : Function.Injective f) :
    IsPushout
      (TypeCat.ofHom PEmpty.elim : PEmpty.{u + 1} ⟶ X₁)
      (TypeCat.ofHom PEmpty.elim : PEmpty.{u + 1} ⟶ {y : X₂ // y ∉ Set.range f})
      f
      (TypeCat.ofHom (Subtype.val : {y : X₂ // y ∉ Set.range f} → X₂)) := by
  classical
  refine IsPushout.mk' ?_ ?_ ?_
  · ext x; exact x.elim
  · intro T φ φ' h₁ h₂
    ext y
    by_cases hy : y ∈ Set.range f
    · obtain ⟨x, rfl⟩ := hy
      exact ConcreteCategory.congr_hom h₁ x
    · exact ConcreteCategory.congr_hom h₂ ⟨y, hy⟩
  · intro T a b _
    refine ⟨TypeCat.ofHom (fun y ↦
      if hy : y ∈ Set.range f then a hy.choose else b ⟨y, hy⟩), ?_, ?_⟩
    · ext x
      dsimp
      split_ifs with hx
      · exact congrArg a (hf hx.choose_spec)
      · exact (hx ⟨x, rfl⟩).elim
    · ext y
      dsimp
      split_ifs with hy
      · exact (y.2 hy).elim
      · rfl

/-- Every injective map `f : X₁ ⟶ X₂` in `Type u` admits a canonical `pointBasicCell` attachment
presentation indexed by the complement `{y : X₂ // y ∉ Set.range f}`, with each characteristic cell
map sending `PUnit.unit` to `y.1`. -/
@[expose]
noncomputable def AttachCells.ofInjectivePointBasicCell {X₁ X₂ : Type u} {f : X₁ ⟶ X₂}
    (hf : Function.Injective f) : AttachCells.{u} pointBasicCell.{u} f where
  ι := {y : X₂ // y ∉ Set.range f}
  π _ := ()
  cofan₁ := Cofan.mk PEmpty.{u + 1} (fun _ ↦ TypeCat.ofHom PEmpty.elim)
  cofan₂ := Cofan.mk {y : X₂ // y ∉ Set.range f} (fun y ↦ TypeCat.ofHom (fun _ ↦ y))
  isColimit₁ := Cofan.IsColimit.mk _
    (fun _ ↦ TypeCat.ofHom PEmpty.elim)
    (fun _ _ ↦ by ext x; exact x.elim)
    (fun _ _ _ ↦ by ext x; exact x.elim)
  isColimit₂ := Cofan.IsColimit.mk _
    (fun s ↦ TypeCat.ofHom (fun y ↦ s.inj y PUnit.unit))
    (fun s y ↦ by ext ⟨⟩; rfl)
    (fun s m hm ↦ by
      ext y
      exact ConcreteCategory.congr_hom (hm y) PUnit.unit)
  m := TypeCat.ofHom PEmpty.elim
  hm _ := by ext x; exact x.elim
  g₁ := TypeCat.ofHom PEmpty.elim
  g₂ := TypeCat.ofHom Subtype.val
  isPushout := by exact isPushout_ofInjective hf

/-- The cell index type of `ofInjectivePointBasicCell hf` is `{y : X₂ // y ∉ Set.range f}`. -/
@[simp, grind =]
lemma AttachCells.ofInjectivePointBasicCell_iota {X₁ X₂ : Type u} {f : X₁ ⟶ X₂}
    (hf : Function.Injective f) :
    (AttachCells.ofInjectivePointBasicCell hf).ι = {y : X₂ // y ∉ Set.range f} := rfl

/-- The cell-type projection of `ofInjectivePointBasicCell hf` is constant at `()`. -/
@[simp, grind =]
lemma AttachCells.ofInjectivePointBasicCell_pi {X₁ X₂ : Type u} {f : X₁ ⟶ X₂}
    (hf : Function.Injective f) (y : {y : X₂ // y ∉ Set.range f}) :
    (AttachCells.ofInjectivePointBasicCell hf).π y = () := rfl

/-- Each attaching morphism of `ofInjectivePointBasicCell hf` is `PEmpty.elim : PEmpty ⟶ X₁`. -/
@[simp, grind =]
lemma AttachCells.ofInjectivePointBasicCell_attachingMap {X₁ X₂ : Type u} {f : X₁ ⟶ X₂}
    (hf : Function.Injective f) (y : {y : X₂ // y ∉ Set.range f}) :
    AttachCells.attachingMap (AttachCells.ofInjectivePointBasicCell hf) y =
      (TypeCat.ofHom PEmpty.elim : PEmpty.{u + 1} ⟶ X₁) := by
  ext x
  exact x.elim

/-- Each characteristic cell map of `ofInjectivePointBasicCell hf` sends `PUnit.unit` to `y.1`. -/
@[simp, grind =]
lemma AttachCells.ofInjectivePointBasicCell_cell {X₁ X₂ : Type u} {f : X₁ ⟶ X₂}
    (hf : Function.Injective f) (y : {y : X₂ // y ∉ Set.range f}) :
    (AttachCells.ofInjectivePointBasicCell hf).cell y =
      TypeCat.ofHom (fun _ : PUnit.{u + 1} ↦ y.1) := by
  ext ⟨⟩
  rfl

/-- Every morphism `f : X₁ ⟶ X₂` in `Type u` with an `AttachCells.{w} pointBasicCell f`
structure is injective: characteristic indicator maps into `ULift.{u} Bool` extend trivially across
cells with empty boundary via `AttachCells.desc`. -/
theorem AttachCells.injective_of_pointBasicCell {X₁ X₂ : Type u} {f : X₁ ⟶ X₂}
    (c : AttachCells.{w} pointBasicCell.{u} f) : Function.Injective f := by
  classical
  intro x y hxy
  let g₀ : X₁ ⟶ ULift.{u} Bool := TypeCat.ofHom (fun z ↦ ULift.up (decide (z = x)))
  let h : (i : c.ι) → PUnit.{u + 1} ⟶ ULift.{u} Bool :=
    fun _ ↦ TypeCat.ofHom (fun _ ↦ ULift.up false)
  have hcompat (i : c.ι) :
      AttachCells.attachingMap c i ≫ g₀ = pointBasicCell.{u} (c.π i) ≫ h i := by
    ext z
    exact z.elim
  have hfac := AttachCells.comp_desc c g₀ h hcompat
  have heq : (f ≫ AttachCells.desc c g₀ h hcompat) y =
      (f ≫ AttachCells.desc c g₀ h hcompat) x := by
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hxy]
  rw [hfac] at heq
  have hbool : decide (y = x) = decide (x = x) := ULift.up.inj heq
  exact (of_decide_eq_true (hbool.trans (decide_eq_true rfl))).symm

private lemma AttachCells.apply_ne_cell_of_pointBasicCell {X₁ X₂ : Type u} {f : X₁ ⟶ X₂}
    (c : AttachCells.{w} pointBasicCell.{u} f) (x : X₁) (j : c.ι) :
    f x ≠ c.cell j PUnit.unit := by
  let g₀ : X₁ ⟶ ULift.{u} Bool := TypeCat.ofHom (fun _ ↦ ULift.up true)
  let h : (i : c.ι) → PUnit.{u + 1} ⟶ ULift.{u} Bool :=
    fun _ ↦ TypeCat.ofHom (fun _ ↦ ULift.up false)
  have hcompat (i : c.ι) :
      AttachCells.attachingMap c i ≫ g₀ = pointBasicCell.{u} (c.π i) ≫ h i := by
    ext z
    exact z.elim
  have h₁ : (f ≫ AttachCells.desc c g₀ h hcompat) x = ULift.up true :=
    ConcreteCategory.congr_hom (AttachCells.comp_desc c g₀ h hcompat) x
  have h₂ : (c.cell j ≫ AttachCells.desc c g₀ h hcompat) PUnit.unit = ULift.up false :=
    ConcreteCategory.congr_hom (AttachCells.cell_comp_desc c g₀ h hcompat j) PUnit.unit
  simp only [ConcreteCategory.comp_apply] at h₁ h₂
  intro hfx
  rw [hfx] at h₁
  exact absurd (ULift.up.inj (h₂.symm.trans h₁)) Bool.false_ne_true

private lemma AttachCells.cell_injective_of_pointBasicCell {X₁ X₂ : Type u} {f : X₁ ⟶ X₂}
    (c : AttachCells.{w} pointBasicCell.{u} f) {i j : c.ι}
    (hij : c.cell i PUnit.unit = c.cell j PUnit.unit) : i = j := by
  classical
  let g₀ : X₁ ⟶ ULift.{u} Bool := TypeCat.ofHom (fun _ ↦ ULift.up false)
  let h : (k : c.ι) → PUnit.{u + 1} ⟶ ULift.{u} Bool :=
    fun k ↦ TypeCat.ofHom (fun _ ↦ ULift.up (decide (k = i)))
  have hcompat (k : c.ι) :
      AttachCells.attachingMap c k ≫ g₀ = pointBasicCell.{u} (c.π k) ≫ h k := by
    ext z
    exact z.elim
  have h₁ : (c.cell i ≫ AttachCells.desc c g₀ h hcompat) PUnit.unit = ULift.up true := by
    rw [AttachCells.cell_comp_desc c g₀ h hcompat i]
    simp [h]
  have h₂ : (c.cell j ≫ AttachCells.desc c g₀ h hcompat) PUnit.unit =
      ULift.up (decide (j = i)) :=
    ConcreteCategory.congr_hom (AttachCells.cell_comp_desc c g₀ h hcompat j) PUnit.unit
  simp only [ConcreteCategory.comp_apply] at h₁ h₂
  rw [hij] at h₁
  exact (of_decide_eq_true (ULift.up.inj (h₂.symm.trans h₁))).symm

/-- Every `AttachCells.{w} pointBasicCell.{u} f` presentation on `f : X₁ ⟶ X₂` in `Type u` induces
a canonical bijection `(X₁ ⊕ c.ι) ≃ X₂` acting as `f` on `X₁` and `i ↦ c.cell i PUnit.unit` on
`c.ι`. -/
noncomputable def AttachCells.sumEquivOfPointBasicCell {X₁ X₂ : Type u} {f : X₁ ⟶ X₂}
    (c : AttachCells.{w} pointBasicCell.{u} f) : (X₁ ⊕ c.ι) ≃ X₂ := by
  classical
  refine Equiv.ofBijective (Sum.elim f (fun i ↦ c.cell i PUnit.unit)) ⟨?_, ?_⟩
  · intro a b hab
    rcases a with x | i <;> rcases b with y | j
    · exact congrArg Sum.inl (AttachCells.injective_of_pointBasicCell c hab)
    · exact absurd hab (AttachCells.apply_ne_cell_of_pointBasicCell c x j)
    · exact absurd hab.symm (AttachCells.apply_ne_cell_of_pointBasicCell c y i)
    · exact congrArg Sum.inr (AttachCells.cell_injective_of_pointBasicCell c hab)
  · intro y
    let e : X₁ ⊕ c.ι → X₂ := Sum.elim f (fun i ↦ c.cell i PUnit.unit)
    let φ₁ : X₂ ⟶ ULift.{u} Bool := TypeCat.ofHom (fun _ ↦ ULift.up true)
    let φ₂ : X₂ ⟶ ULift.{u} Bool := TypeCat.ofHom (fun z ↦ ULift.up (decide (z ∈ Set.range e)))
    have hφ : φ₁ = φ₂ := c.hom_ext
      (by
        ext x
        exact (decide_eq_true (⟨Sum.inl x, rfl⟩ : f x ∈ Set.range e)).symm)
      (fun i ↦ by
        ext ⟨⟩
        exact (decide_eq_true (⟨Sum.inr i, rfl⟩ : c.cell i PUnit.unit ∈ Set.range e)).symm)
    have hy : ULift.up true = ULift.up (decide (y ∈ Set.range e)) :=
      ConcreteCategory.congr_hom hφ y
    exact of_decide_eq_true (ULift.up.inj hy).symm

/-- On the left summand `Sum.inl x`, `sumEquivOfPointBasicCell c` acts as `f x`. -/
@[simp, grind =]
lemma AttachCells.sumEquivOfPointBasicCell_inl {X₁ X₂ : Type u} {f : X₁ ⟶ X₂}
    (c : AttachCells.{w} pointBasicCell.{u} f) (x : X₁) :
    AttachCells.sumEquivOfPointBasicCell c (Sum.inl x) = f x := by rfl

/-- On the right summand `Sum.inr i`, `sumEquivOfPointBasicCell c` acts as
`c.cell i PUnit.unit`. -/
@[simp, grind =]
lemma AttachCells.sumEquivOfPointBasicCell_inr {X₁ X₂ : Type u} {f : X₁ ⟶ X₂}
    (c : AttachCells.{w} pointBasicCell.{u} f) (i : c.ι) :
    AttachCells.sumEquivOfPointBasicCell c (Sum.inr i) = c.cell i PUnit.unit := by rfl

private lemma isPushout_optionSome (X : Type u) :
    IsPushout
      (TypeCat.ofHom PEmpty.elim : PEmpty.{u + 1} ⟶ X)
      (pointBasicCell.{u} ())
      (TypeCat.ofHom (Option.some : X → Option X))
      (TypeCat.ofHom (fun _ : PUnit.{u + 1} ↦ (none : Option X))) := by
  refine IsPushout.mk' ?_ ?_ ?_
  · ext x; exact x.elim
  · intro T φ φ' h₁ h₂
    ext (y | y)
    · exact ConcreteCategory.congr_hom h₂ PUnit.unit
    · exact ConcreteCategory.congr_hom h₁ y
  · intro T a b _
    refine ⟨TypeCat.ofHom (fun o ↦ match o with
      | none => b PUnit.unit
      | some x => a x), ?_, ?_⟩
    · ext x; rfl
    · ext ⟨⟩; rfl

/-- Canonical single-cell attachment witness on `Option.some : X ⟶ Option X` in `Type u`,
attaching one new point `none` along `pointBasicCell ()` with cell index `PUnit.{w + 1}`. -/
@[expose]
def AttachCells.optionSomePointAttachCells (X : Type u) :
    AttachCells.{w} pointBasicCell.{u} (TypeCat.ofHom (Option.some : X → Option X)) :=
  AttachCells.ofIsPushout.{w} pointBasicCell.{u}
    (a := ())
    (φ := (TypeCat.ofHom PEmpty.elim : PEmpty.{u + 1} ⟶ X))
    (ψ := TypeCat.ofHom (fun _ : PUnit.{u + 1} ↦ (none : Option X)))
    (by exact isPushout_optionSome X)

/-- The cell index type of `optionSomePointAttachCells X` is `PUnit.{w + 1}`. -/
@[simp, grind =]
lemma AttachCells.optionSomePointAttachCells_iota (X : Type u) :
    (AttachCells.optionSomePointAttachCells.{w} X).ι = PUnit.{w + 1} := rfl

/-- The cell-type projection of `optionSomePointAttachCells X` sends every cell to `()`. -/
@[simp, grind =]
lemma AttachCells.optionSomePointAttachCells_pi (X : Type u) (i : PUnit.{w + 1}) :
    (AttachCells.optionSomePointAttachCells.{w} X).π i = () := rfl

/-- The attaching morphism of `optionSomePointAttachCells X` is `PEmpty.elim : PEmpty ⟶ X`. -/
@[simp, grind =]
lemma AttachCells.optionSomePointAttachCells_attachingMap (X : Type u) (i : PUnit.{w + 1}) :
    AttachCells.attachingMap (AttachCells.optionSomePointAttachCells.{w} X) i =
      (TypeCat.ofHom PEmpty.elim : PEmpty.{u + 1} ⟶ X) :=
  Category.id_comp _

/-- The characteristic cell map of `optionSomePointAttachCells X` sends `PUnit.unit` to `none`. -/
@[simp, grind =]
lemma AttachCells.optionSomePointAttachCells_cell (X : Type u) (i : PUnit.{w + 1}) :
    (AttachCells.optionSomePointAttachCells.{w} X).cell i =
      TypeCat.ofHom (fun _ : PUnit.{u + 1} ↦ (none : Option X)) :=
  Category.id_comp _

/-- Positive `[Nontrivial]` witness in `Type u`: `Option.some : ULift.{u} Bool ⟶ Option (ULift.{u}
Bool)` on the nontrivial carrier `ULift.{u} Bool` admits a `pointBasicCell.{u}` attachment with
nonempty cell index type and is not an isomorphism. -/
theorem exists_nontrivial_pointBasicCell_attachCells :
    ∃ (X₁ X₂ : Type u) (_ : Nontrivial X₁) (_ : Nontrivial X₂) (f : X₁ ⟶ X₂)
      (c : AttachCells.{w} pointBasicCell.{u} f),
      Nonempty c.ι ∧ ¬ IsIso f := by
  have : Nontrivial (ULift.{u} Bool) :=
    ⟨⟨ULift.up false, ULift.up true, fun h ↦ Bool.false_ne_true (ULift.up.inj h)⟩⟩
  refine ⟨ULift.{u} Bool, Option (ULift.{u} Bool), inferInstance, inferInstance,
    TypeCat.ofHom (Option.some : ULift.{u} Bool → Option (ULift.{u} Bool)),
    AttachCells.optionSomePointAttachCells.{w, u} (ULift.{u} Bool), ⟨PUnit.unit⟩, fun hiso ↦ ?_⟩
  have : IsIso (TypeCat.ofHom (Option.some : ULift.{u} Bool → Option (ULift.{u} Bool))) := hiso
  have hsurj :
      Function.Surjective
        (TypeCat.ofHom (Option.some : ULift.{u} Bool → Option (ULift.{u} Bool))) :=
    (epi_iff_surjective _).mp inferInstance
  obtain ⟨b, hb⟩ := hsurj none
  exact Option.some_ne_none b hb

/-- Negative `[Nontrivial]` witness in `Type`: the constant map `fun _ : Bool ↦ false` on the
nontrivial carrier `Bool` admits no `AttachCells.{w} pointBasicCell` structure because every such
attachment is injective. -/
theorem isEmpty_attachCells_pointBasicCell_constFalse :
    IsEmpty (AttachCells.{w} pointBasicCell.{0} (TypeCat.ofHom (fun _ : Bool ↦ false))) :=
  ⟨fun c ↦ Bool.false_ne_true
    (AttachCells.injective_of_pointBasicCell c (a₁ := false) (a₂ := true) rfl)⟩

/-- Equivalent `¬ Nonempty` formulation of `isEmpty_attachCells_pointBasicCell_constFalse`. -/
theorem not_nonempty_attachCells_pointBasicCell_constFalse :
    ¬ Nonempty (AttachCells.{w} pointBasicCell.{0} (TypeCat.ofHom (fun _ : Bool ↦ false))) :=
  fun ⟨c⟩ ↦ isEmpty_attachCells_pointBasicCell_constFalse.false c

/-- Bundled negative `[Nontrivial]` witness in `Type u`: there exists an endomorphism of a
`[Nontrivial]` carrier `ULift.{u} Bool` admitting no `AttachCells.{w} pointBasicCell.{u}`
presentation. -/
theorem exists_nontrivial_isEmpty_pointBasicCell_attachCells :
    ∃ (X : Type u) (_ : Nontrivial X) (f : X ⟶ X),
      IsEmpty (AttachCells.{w} pointBasicCell.{u} f) := by
  refine ⟨ULift.{u} Bool,
    ⟨⟨ULift.up false, ULift.up true, fun h ↦ Bool.false_ne_true (ULift.up.inj h)⟩⟩,
    TypeCat.ofHom (fun _ : ULift.{u} Bool ↦ ULift.up false), ⟨fun c ↦ ?_⟩⟩
  have hinj := AttachCells.injective_of_pointBasicCell c
    (a₁ := ULift.up false) (a₂ := ULift.up true) rfl
  exact Bool.false_ne_true (ULift.up.inj hinj)

end TypeWitnesses

end HomotopicalAlgebra

end PaperLib
