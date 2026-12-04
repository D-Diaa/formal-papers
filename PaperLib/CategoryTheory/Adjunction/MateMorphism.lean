/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Data.List.TFAE

import Mathlib.Tactic.TFAE
import TauCeti.CategoryTheory.Adjunction.Mates

/-!
# Morphisms of Adjunctions and Mate Characterizations

Given adjunctions `adj₁ : L₁ ⊣ R₁` (`C ⇄ D`) and `adj₂ : L₂ ⊣ R₂` (`E ⇄ F`) connected by functors
`G : C ⥤ E` and `H : D ⥤ F`, two natural transformations `α : TwoSquare G L₁ L₂ H`
(`G ⋙ L₂ ⟶ L₁ ⋙ H`) and `β : TwoSquare R₁ H G R₂` (`R₁ ⋙ G ⟶ H ⋙ R₂`) form a lax morphism of
adjunctions when `β = mateEquiv adj₁ adj₂ α`. This module develops the predicate
`PaperLib.CategoryTheory.Adjunction.AreMates`, proves its six-way characterization via units,
counits, and hom-set adjunction transposes, establishes pasting and conjugate-whiskering closure,
proves iso-preservation across equivalences of categories, and provides concrete `Bool`-preorder
witnesses showing that neither `mateEquiv` nor `(mateEquiv ...).symm` preserves `IsIso` in
general, all under standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.Adjunction.AreMates`: predicate stating that `α` and `β` are mates
  across `adj₁` and `adj₂`.
- `PaperLib.CategoryTheory.Adjunction.boolBotTopAdj`: adjunction between the constant functors at
  `false` and `true` on the preorder `Bool`.

## Main results

- `PaperLib.CategoryTheory.Adjunction.areMates_def`,
  `PaperLib.CategoryTheory.Adjunction.areMates_iff_eq_mateEquiv`,
  `PaperLib.CategoryTheory.Adjunction.areMates_iff_eq_mateEquiv_symm`,
  `PaperLib.CategoryTheory.Adjunction.areMates_mateEquiv`,
  `PaperLib.CategoryTheory.Adjunction.areMates_mateEquiv_symm`,
  `PaperLib.CategoryTheory.Adjunction.areMates_iff_unit`,
  `PaperLib.CategoryTheory.Adjunction.areMates_iff_counit`,
  `PaperLib.CategoryTheory.Adjunction.areMates_iff_homEquiv`,
  `PaperLib.CategoryTheory.Adjunction.areMates_iff_homEquiv_symm`,
  `PaperLib.CategoryTheory.Adjunction.areMates_tfae`:
  six-way characterization of mate pairs via forward/inverse mates, units, counits, and hom-set
  transposes.
- `PaperLib.CategoryTheory.Adjunction.AreMates.id_horiz`,
  `PaperLib.CategoryTheory.Adjunction.AreMates.vcomp`,
  `PaperLib.CategoryTheory.Adjunction.AreMates.hcomp`,
  `PaperLib.CategoryTheory.Adjunction.AreMates.whiskerLeft`,
  `PaperLib.CategoryTheory.Adjunction.AreMates.whiskerRight`,
  `PaperLib.CategoryTheory.Adjunction.isIso_mateEquiv_iff_of_isEquivalence`:
  identity, vertical/horizontal pasting, conjugate whiskering, and invertibility across
  equivalences of categories.
- `PaperLib.CategoryTheory.Adjunction.exists_isIso_not_isIso_mateEquiv`,
  `PaperLib.CategoryTheory.Adjunction.exists_isIso_not_isIso_mateEquiv_symm`:
  sharpness witnesses showing that neither `mateEquiv` nor its inverse preserves `IsIso` without
  equivalence hypotheses.

## References

* S. Mac Lane, *Categories for the Working Mathematician* (1998), 2nd ed., Graduate Texts in
  Mathematics 5, Springer-Verlag, New York, Ch. IV, Section 7, doi:10.1007/978-1-4757-4721-8,
  ISBN 978-0-387-98403-2, MR1712872.
* G. M. Kelly and R. Street, *Review of the elements of 2-categories* (1974), Lecture Notes in
  Mathematics 420, Springer, doi:10.1007/bfb0063101.
* [F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*][borceux-vol1]
  (1994), Encyclopedia of Mathematics 50, Cambridge Univ. Press, doi:10.1017/cbo9780511525858,
  ISBN 0-521-44178-1.
* [E. Riehl, *Category theory in context*][riehl2017] (2017), Dover Publications, ISBN 048680903X.

## Tags

adjunction, mates, two-square, conjugate natural transformation, lax morphism of adjunctions
-/

public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Functor CategoryTheory.TwoSquare
open _root_.CategoryTheory.Adjunction (homEquiv_unit homEquiv_counit)

namespace PaperLib.CategoryTheory.Adjunction

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

/-! ### 1. Mate pairs and the six-way characterization -/

section Characterizations

variable {C : Type u₁} {D : Type u₂} {E : Type u₃} {F : Type u₄}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E] [Category.{v₄} F]
  {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}

/-- Two 2-cells `α : G ⋙ L₂ ⟶ L₁ ⋙ H` and `β : R₁ ⋙ G ⟶ H ⋙ R₂` *are mates* across `adj₁ : L₁ ⊣ R₁`
and `adj₂ : L₂ ⊣ R₂` if `β` equals `mateEquiv adj₁ adj₂ α`. -/
@[expose]
def AreMates (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (α : TwoSquare G L₁ L₂ H) (β : TwoSquare R₁ H G R₂) : Prop :=
  β = mateEquiv adj₁ adj₂ α

/-- Definitional equality characterizing `AreMates adj₁ adj₂ α β`. -/
lemma areMates_def (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (α : TwoSquare G L₁ L₂ H) (β : TwoSquare R₁ H G R₂) :
    AreMates adj₁ adj₂ α β = (β = mateEquiv adj₁ adj₂ α) :=
  rfl

/-- `AreMates adj₁ adj₂ α β` unfolds to `β = mateEquiv adj₁ adj₂ α`. -/
@[grind =]
theorem areMates_iff_eq_mateEquiv (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (α : TwoSquare G L₁ L₂ H) (β : TwoSquare R₁ H G R₂) :
    AreMates adj₁ adj₂ α β ↔ β = mateEquiv adj₁ adj₂ α :=
  Iff.rfl

/-- Every 2-cell `α` is mates with `mateEquiv adj₁ adj₂ α`. -/
theorem areMates_mateEquiv (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : TwoSquare G L₁ L₂ H) :
    AreMates adj₁ adj₂ α (mateEquiv adj₁ adj₂ α) :=
  rfl

/-- Every 2-cell `β` is mates with `(mateEquiv adj₁ adj₂).symm β`. -/
theorem areMates_mateEquiv_symm (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (β : TwoSquare R₁ H G R₂) :
    AreMates adj₁ adj₂ ((mateEquiv adj₁ adj₂).symm β) β :=
  ((mateEquiv adj₁ adj₂).apply_symm_apply β).symm

/-- `α` and `β` are mates if and only if `α = (mateEquiv adj₁ adj₂).symm β`. -/
theorem areMates_iff_eq_mateEquiv_symm (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (α : TwoSquare G L₁ L₂ H) (β : TwoSquare R₁ H G R₂) :
    AreMates adj₁ adj₂ α β ↔ α = (mateEquiv adj₁ adj₂).symm β :=
  ⟨fun h ↦ by rw [AreMates] at h; rw [h, Equiv.symm_apply_apply],
    fun h ↦ h ▸ areMates_mateEquiv_symm adj₁ adj₂ β⟩

/-- Unit characterization of mate pairs: `α` and `β` are mates if and only if
`G.map (adj₁.unit.app c) ≫ β.app (L₁.obj c) = adj₂.unit.app (G.obj c) ≫ R₂.map (α.app c)` holds for
every `c : C`. -/
theorem areMates_iff_unit (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (α : TwoSquare G L₁ L₂ H) (β : TwoSquare R₁ H G R₂) :
    AreMates adj₁ adj₂ α β ↔
      ∀ c : C, G.map (adj₁.unit.app c) ≫ β.app (L₁.obj c) =
        adj₂.unit.app (G.obj c) ≫ R₂.map (α.app c) := by
  constructor
  · rintro rfl c
    exact unit_mateEquiv adj₁ adj₂ α c
  · intro h
    rw [areMates_iff_eq_mateEquiv_symm]
    ext c
    apply (adj₂.homEquiv (G.obj c) (H.obj (L₁.obj c))).injective
    rw [homEquiv_unit, homEquiv_unit]
    exact (h c).symm.trans (unit_mateEquiv_symm adj₁ adj₂ β c)

/-- Counit characterization of mate pairs: `α` and `β` are mates if and only if
`L₂.map (β.app d) ≫ adj₂.counit.app (H.obj d) = α.app (R₁.obj d) ≫ H.map (adj₁.counit.app d)` holds
for every `d : D`. -/
theorem areMates_iff_counit (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (α : TwoSquare G L₁ L₂ H) (β : TwoSquare R₁ H G R₂) :
    AreMates adj₁ adj₂ α β ↔
      ∀ d : D, L₂.map (β.app d) ≫ adj₂.counit.app (H.obj d) =
        α.app (R₁.obj d) ≫ H.map (adj₁.counit.app d) := by
  constructor
  · rintro rfl d
    exact mateEquiv_counit adj₁ adj₂ α d
  · intro h
    ext d
    apply (adj₂.homEquiv (G.obj (R₁.obj d)) (H.obj d)).symm.injective
    rw [homEquiv_counit, homEquiv_counit]
    exact (h d).trans (mateEquiv_counit adj₁ adj₂ α d).symm

/-- Hom-set transpose characterization of mate pairs: `α` and `β` are mates if and only if
`G.map (adj₁.homEquiv c d f) ≫ β.app d = adj₂.homEquiv (G.obj c) (H.obj d) (α.app c ≫ H.map f)`
for all `c : C`, `d : D`, and `f : L₁.obj c ⟶ d`. -/
theorem areMates_iff_homEquiv (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (α : TwoSquare G L₁ L₂ H) (β : TwoSquare R₁ H G R₂) :
    AreMates adj₁ adj₂ α β ↔
      ∀ (c : C) (d : D) (f : L₁.obj c ⟶ d),
        G.map (adj₁.homEquiv c d f) ≫ β.app d =
          adj₂.homEquiv (G.obj c) (H.obj d) (α.app c ≫ H.map f) := by
  rw [areMates_iff_unit]
  constructor
  · intro h c d f
    have hnat := β.naturality f
    dsimp only [Functor.comp_map] at hnat
    rw [homEquiv_unit, homEquiv_unit, G.map_comp, assoc, hnat, ← assoc, h c, assoc, ← R₂.map_comp]
  · intro h c
    have hc := h c (L₁.obj c) (𝟙 (L₁.obj c))
    simp only [homEquiv_unit, R₁.map_id, H.map_id, comp_obj, comp_id] at hc
    exact hc

/-- Inverse hom-set transpose characterization of mate pairs: `α` and `β` are mates if and only if
`α.app c ≫ H.map ((adj₁.homEquiv c d).symm g) =
  (adj₂.homEquiv (G.obj c) (H.obj d)).symm (G.map g ≫ β.app d)`
for all `c : C`, `d : D`, and `g : c ⟶ R₁.obj d`. -/
theorem areMates_iff_homEquiv_symm (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (α : TwoSquare G L₁ L₂ H) (β : TwoSquare R₁ H G R₂) :
    AreMates adj₁ adj₂ α β ↔
      ∀ (c : C) (d : D) (g : c ⟶ R₁.obj d),
        α.app c ≫ H.map ((adj₁.homEquiv c d).symm g) =
          (adj₂.homEquiv (G.obj c) (H.obj d)).symm (G.map g ≫ β.app d) := by
  rw [areMates_iff_counit]
  constructor
  · intro h c d g
    have hnat := α.naturality g
    dsimp only [Functor.comp_map] at hnat
    rw [homEquiv_counit, homEquiv_counit, H.map_comp, ← assoc, ← hnat, assoc, ← h d, L₂.map_comp,
      assoc]
  · intro h d
    have hd := h (R₁.obj d) d (𝟙 (R₁.obj d))
    rw [homEquiv_counit, homEquiv_counit, L₁.map_id, G.map_id, id_comp, id_comp] at hd
    exact hd.symm

/-- Six-way `List.TFAE` equivalence characterizing when `α : G ⋙ L₂ ⟶ L₁ ⋙ H` and
`β : R₁ ⋙ G ⟶ H ⋙ R₂` are mates across `adj₁ : L₁ ⊣ R₁` and `adj₂ : L₂ ⊣ R₂`. -/
theorem areMates_tfae (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (α : TwoSquare G L₁ L₂ H) (β : TwoSquare R₁ H G R₂) :
    List.TFAE
      [AreMates adj₁ adj₂ α β,
       β = mateEquiv adj₁ adj₂ α,
       α = (mateEquiv adj₁ adj₂).symm β,
       ∀ c : C, G.map (adj₁.unit.app c) ≫ β.app (L₁.obj c) =
         adj₂.unit.app (G.obj c) ≫ R₂.map (α.app c),
       ∀ d : D, L₂.map (β.app d) ≫ adj₂.counit.app (H.obj d) =
         α.app (R₁.obj d) ≫ H.map (adj₁.counit.app d),
       ∀ (c : C) (d : D) (f : L₁.obj c ⟶ d),
         G.map (adj₁.homEquiv c d f) ≫ β.app d =
           adj₂.homEquiv (G.obj c) (H.obj d) (α.app c ≫ H.map f)] := by
  tfae_have 1 ↔ 2 := areMates_iff_eq_mateEquiv adj₁ adj₂ α β
  tfae_have 1 ↔ 3 := areMates_iff_eq_mateEquiv_symm adj₁ adj₂ α β
  tfae_have 1 ↔ 4 := areMates_iff_unit adj₁ adj₂ α β
  tfae_have 1 ↔ 5 := areMates_iff_counit adj₁ adj₂ α β
  tfae_have 1 ↔ 6 := areMates_iff_homEquiv adj₁ adj₂ α β
  tfae_finish

end Characterizations

/-! ### 2. Pasting, whiskering, and invertibility across equivalences -/

section PastingAndEquivalences

/-- Across identity adjunctions `Adjunction.id`, every two-square is its own mate. -/
theorem AreMates.id_horiz {C : Type u₁} {E : Type u₂} [Category.{v₁} C] [Category.{v₂} E]
    {G H : C ⥤ E} (α : TwoSquare G (𝟭 C) (𝟭 E) H) :
    AreMates (_root_.CategoryTheory.Adjunction.id : 𝟭 C ⊣ 𝟭 C)
      (_root_.CategoryTheory.Adjunction.id : 𝟭 E ⊣ 𝟭 E) α α :=
  (mateEquiv_adjunction_id α).symm

/-- Vertical pasting of adjunction squares preserves `AreMates`. -/
theorem AreMates.vcomp
    {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄} {E : Type u₅} {F : Type u₆}
    [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
    [Category.{v₄} D] [Category.{v₅} E] [Category.{v₆} F]
    {G₁ : A ⥤ C} {G₂ : C ⥤ E} {H₁ : B ⥤ D} {H₂ : D ⥤ F}
    {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {L₃ : E ⥤ F} {R₃ : F ⥤ E}
    {adj₁ : L₁ ⊣ R₁} {adj₂ : L₂ ⊣ R₂} {adj₃ : L₃ ⊣ R₃}
    {α₁ : TwoSquare G₁ L₁ L₂ H₁} {β₁ : TwoSquare R₁ H₁ G₁ R₂}
    {α₂ : TwoSquare G₂ L₂ L₃ H₂} {β₂ : TwoSquare R₂ H₂ G₂ R₃}
    (h₁ : AreMates adj₁ adj₂ α₁ β₁) (h₂ : AreMates adj₂ adj₃ α₂ β₂) :
    AreMates adj₁ adj₃ (α₁ ≫ₕ α₂) (β₁ ≫ᵥ β₂) := by
  rw [AreMates, h₁, h₂, mateEquiv_vcomp]

/-- Horizontal pasting along composite adjunctions preserves `AreMates` (with contravariant right
order on the right-adjoint composite). -/
theorem AreMates.hcomp
    {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄} {E : Type u₅} {F : Type u₆}
    [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
    [Category.{v₄} D] [Category.{v₅} E] [Category.{v₆} F]
    {G : A ⥤ D} {H : B ⥤ E} {K : C ⥤ F}
    {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : D ⥤ E} {R₂ : E ⥤ D}
    {L₃ : B ⥤ C} {R₃ : C ⥤ B} {L₄ : E ⥤ F} {R₄ : F ⥤ E}
    {adj₁ : L₁ ⊣ R₁} {adj₂ : L₂ ⊣ R₂} {adj₃ : L₃ ⊣ R₃} {adj₄ : L₄ ⊣ R₄}
    {α₁ : TwoSquare G L₁ L₂ H} {β₁ : TwoSquare R₁ H G R₂}
    {α₂ : TwoSquare H L₃ L₄ K} {β₂ : TwoSquare R₃ K H R₄}
    (h₁ : AreMates adj₁ adj₂ α₁ β₁) (h₂ : AreMates adj₃ adj₄ α₂ β₂) :
    AreMates (adj₁.comp adj₃) (adj₂.comp adj₄) (α₁ ≫ᵥ α₂) (β₂ ≫ₕ β₁) := by
  rw [AreMates, h₁, h₂, mateEquiv_hcomp]

/-- Whiskering on the left of a two-square by `τ : L₂ ⟶ L₁` corresponds to whiskering on the top of
its mate by `conjugateEquiv adj₁ adj₂ τ`. -/
theorem AreMates.whiskerLeft
    {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄}
    [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} D]
    {G : A ⥤ C} {H : B ⥤ D}
    {L₁ L₂ : A ⥤ B} {R₁ R₂ : B ⥤ A} {L₃ : C ⥤ D} {R₃ : D ⥤ C}
    {adj₁ : L₁ ⊣ R₁} {adj₂ : L₂ ⊣ R₂} {adj₃ : L₃ ⊣ R₃}
    (τ : L₂ ⟶ L₁) {α : TwoSquare G L₂ L₃ H} {β : TwoSquare R₂ H G R₃}
    (h : AreMates adj₂ adj₃ α β) :
    AreMates adj₁ adj₃ (α.whiskerLeft τ) (β.whiskerTop (conjugateEquiv adj₁ adj₂ τ)) := by
  rw [AreMates, h, conjugateEquiv_mateEquiv_vcomp]

/-- Whiskering on the right of a two-square by `σ : L₃ ⟶ L₂` corresponds to whiskering on the
bottom of its mate by `conjugateEquiv adj₂ adj₃ σ`. -/
theorem AreMates.whiskerRight
    {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄}
    [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} D]
    {G : A ⥤ C} {H : B ⥤ D}
    {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ L₃ : C ⥤ D} {R₂ R₃ : D ⥤ C}
    {adj₁ : L₁ ⊣ R₁} {adj₂ : L₂ ⊣ R₂} {adj₃ : L₃ ⊣ R₃}
    {α : TwoSquare G L₁ L₂ H} {β : TwoSquare R₁ H G R₂} (σ : L₃ ⟶ L₂)
    (h : AreMates adj₁ adj₂ α β) :
    AreMates adj₁ adj₃ (α.whiskerRight σ) (β.whiskerBottom (conjugateEquiv adj₂ adj₃ σ)) := by
  rw [AreMates, h, mateEquiv_conjugateEquiv_vcomp]

/-- When the vertical connecting functors `G` and `H` are equivalences of categories, `mateEquiv`
preserves and reflects natural isomorphisms. -/
theorem isIso_mateEquiv_iff_of_isEquivalence
    {C : Type u₁} {D : Type u₂} {E : Type u₃} {F : Type u₄}
    [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E] [Category.{v₄} F]
    {G : C ⥤ E} {H : D ⥤ F} [G.IsEquivalence] [H.IsEquivalence]
    {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : TwoSquare G L₁ L₂ H) :
    IsIso (mateEquiv adj₁ adj₂ α) ↔ IsIso α := by
  have hiter := iterated_mateEquiv_conjugateEquiv adj₁ adj₂
    G.asEquivalence.toAdjunction H.asEquivalence.toAdjunction α
  constructor
  · intro hβ
    have hconj : IsIso (conjugateEquiv
        (adj₁.comp H.asEquivalence.toAdjunction)
        (G.asEquivalence.toAdjunction.comp adj₂) α) := by
      rw [← hiter, NatTrans.isIso_iff_isIso_app]
      intro e
      rw [mateEquiv_apply]
      simp only [comp_obj, id_obj, NatTrans.comp_app, rightUnitor_inv_app,
        Functor.whiskerLeft_app, associator_hom_app, associator_inv_app, Functor.whiskerRight_app,
        leftUnitor_hom_app, id_comp, comp_id, Equivalence.toAdjunction_unit,
        Equivalence.toAdjunction_counit]
      infer_instance
    exact conjugateEquiv_of_iso
      (adj₁.comp H.asEquivalence.toAdjunction)
      (G.asEquivalence.toAdjunction.comp adj₂) α
  · intro hα
    have hγ : IsIso (mateEquiv H.asEquivalence.toAdjunction
        G.asEquivalence.toAdjunction (mateEquiv adj₁ adj₂ α)) := by
      rw [hiter]
      infer_instance
    rw [← (mateEquiv H.asEquivalence.toAdjunction G.asEquivalence.toAdjunction).symm_apply_apply
      (mateEquiv adj₁ adj₂ α), NatTrans.isIso_iff_isIso_app]
    intro d
    rw [mateEquiv_symm_apply]
    simp only [comp_obj, id_obj, NatTrans.comp_app, leftUnitor_inv_app,
      Functor.whiskerRight_app, associator_inv_app, associator_hom_app, Functor.whiskerLeft_app,
      rightUnitor_hom_app, id_comp, comp_id, Equivalence.toAdjunction_unit,
      Equivalence.toAdjunction_counit, Functor.map_id]
    exact (Iso.refl _ ≪≫
      (R₁ ⋙ G.asEquivalence.functor).mapIso (H.asEquivalence.unitIso.app d) ≪≫
      G.asEquivalence.functor.mapIso ((asIso (mateEquiv H.asEquivalence.toAdjunction
        G.asEquivalence.toAdjunction (mateEquiv adj₁ adj₂ α))).app
          (H.asEquivalence.functor.obj d)) ≪≫
      G.asEquivalence.counitIso.app (R₂.obj (H.asEquivalence.functor.obj d))).isIso_hom

end PastingAndEquivalences

/-! ### 3. Concrete sharpness witness on the two-element preorder `Bool` -/

section BoolWitness

/-- On the two-element linear order `Bool` (`false < true`) viewed as a preorder category, the
constant functor at `false` is left adjoint to the constant functor at `true`. -/
@[expose]
def boolBotTopAdj : (Functor.const Bool).obj false ⊣ (Functor.const Bool).obj true :=
  _root_.CategoryTheory.Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := fun _ ↦ homOfLE (Bool.le_true _)
          invFun := fun _ ↦ homOfLE (Bool.false_le _)
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _ } }

/-- Explicit witness that `mateEquiv` need not preserve `IsIso` when the vertical functors are not
equivalences: on `Bool`, `α = 𝟙 _` is an isomorphism while `mateEquiv Adjunction.id boolBotTopAdj α`
is the non-invertible natural transformation `const false ⟶ const true`. -/
theorem exists_isIso_not_isIso_mateEquiv :
    ∃ (α : TwoSquare ((Functor.const Bool).obj false) (𝟭 Bool)
        ((Functor.const Bool).obj false) ((Functor.const Bool).obj false)),
      IsIso α ∧
        ¬ IsIso (mateEquiv (_root_.CategoryTheory.Adjunction.id : 𝟭 Bool ⊣ 𝟭 Bool)
          boolBotTopAdj α) := by
  let α : TwoSquare ((Functor.const Bool).obj false) (𝟭 Bool)
      ((Functor.const Bool).obj false) ((Functor.const Bool).obj false) := 𝟙 _
  refine ⟨α, inferInstance, fun hIso ↦ ?_⟩
  have : IsIso (mateEquiv (_root_.CategoryTheory.Adjunction.id : 𝟭 Bool ⊣ 𝟭 Bool)
      boolBotTopAdj α) := hIso
  have hle : true ≤ false :=
    leOfHom (((asIso (mateEquiv (_root_.CategoryTheory.Adjunction.id : 𝟭 Bool ⊣ 𝟭 Bool)
      boolBotTopAdj α)).app false).inv)
  exact Bool.false_ne_true (hle rfl)

/-- Dual witness that `(mateEquiv ...).symm` need not preserve `IsIso` when the vertical functors
are not equivalences. -/
theorem exists_isIso_not_isIso_mateEquiv_symm :
    ∃ (β : TwoSquare (𝟭 Bool) ((Functor.const Bool).obj true)
        ((Functor.const Bool).obj true) ((Functor.const Bool).obj true)),
      IsIso β ∧
        ¬ IsIso ((mateEquiv (_root_.CategoryTheory.Adjunction.id : 𝟭 Bool ⊣ 𝟭 Bool)
          boolBotTopAdj).symm β) := by
  let β : TwoSquare (𝟭 Bool) ((Functor.const Bool).obj true)
      ((Functor.const Bool).obj true) ((Functor.const Bool).obj true) := 𝟙 _
  refine ⟨β, inferInstance, fun hIso ↦ ?_⟩
  have : IsIso ((mateEquiv (_root_.CategoryTheory.Adjunction.id : 𝟭 Bool ⊣ 𝟭 Bool)
      boolBotTopAdj).symm β) := hIso
  have hle : true ≤ false :=
    leOfHom (((asIso ((mateEquiv (_root_.CategoryTheory.Adjunction.id : 𝟭 Bool ⊣ 𝟭 Bool)
      boolBotTopAdj).symm β)).app true).inv)
  exact Bool.false_ne_true (hle rfl)

end BoolWitness

end PaperLib.CategoryTheory.Adjunction
