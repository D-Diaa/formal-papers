/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.Hom.CompleteLattice

/-!
# Complete Lattice Structures on Supremum and Infimum Homomorphisms

This file equips the bundled morphism types `sSupHom α β` and `sInfHom α β` between complete
lattices with complete lattice structures under the pointwise partial order, establishes the
order-dual isomorphism `(sSupHom α β) ≃o (sInfHom αᵒᵈ βᵒᵈ)ᵒᵈ`, and provides concrete witnesses on
`Bool` and `Bool × Bool` demonstrating that infima in `sSupHom` (and dually suprema in `sInfHom`)
are not computed pointwise in general. All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.sSupHom.instSupSet`, `PaperLib.sSupHom.instMax`, `PaperLib.sSupHom.instSemilatticeSup`:
  pointwise arbitrary and binary joins on `sSupHom α β`, with evaluation lemmas
  `PaperLib.sSupHom.sSup_apply`, `PaperLib.sSupHom.iSup_apply`, `PaperLib.sSupHom.coe_iSup`,
  `PaperLib.sSupHom.sup_apply`, and `PaperLib.sSupHom.coe_sup`.
- `PaperLib.sSupHom.instTop`, `PaperLib.sSupHom.instOrderTop`: top element of `sSupHom α β` mapping
  `⊥` to `⊥` and every `a ≠ ⊥` to `⊤`, with evaluation lemmas `PaperLib.sSupHom.top_apply_eq_ite`,
  `PaperLib.sSupHom.top_apply_bot`, and `PaperLib.sSupHom.top_apply_of_ne_bot`.
- `PaperLib.sSupHom.instInfSet`, `PaperLib.sSupHom.instMin`, `PaperLib.sSupHom.instCompleteLattice`:
  complete lattice structure on `sSupHom α β` with `sInf S = sSup {g | ∀ f ∈ S, g ≤ f}` and
  `a ⊓ b = sInf {a, b}` extending `sSupHom`'s existing `PartialOrder` and `OrderBot`, with universal
  property lemmas `PaperLib.sSupHom.le_sInf_iff`, `PaperLib.sSupHom.sInf_le`, and
  `PaperLib.sSupHom.le_inf_iff`.
- `PaperLib.sInfHom.instInfSet`, `PaperLib.sInfHom.instMin`, `PaperLib.sInfHom.instSemilatticeInf`,
  `PaperLib.sInfHom.instBot`, `PaperLib.sInfHom.instOrderBot`, `PaperLib.sInfHom.instSupSet`,
  `PaperLib.sInfHom.instMax`, `PaperLib.sInfHom.instCompleteLattice`: dual complete lattice
  structure and evaluation API on `sInfHom α β`, extending `sInfHom`'s existing `PartialOrder` and
  `OrderTop`, with `PaperLib.sInfHom.sInf_apply`, `PaperLib.sInfHom.iInf_apply`,
  `PaperLib.sInfHom.coe_iInf`, `PaperLib.sInfHom.inf_apply`, `PaperLib.sInfHom.coe_inf`,
  `PaperLib.sInfHom.bot_apply_eq_ite`, `PaperLib.sInfHom.bot_apply_top`,
  `PaperLib.sInfHom.bot_apply_of_ne_top`, `PaperLib.sInfHom.sSup_le_iff`,
  `PaperLib.sInfHom.le_sSup`, and `PaperLib.sInfHom.sup_le_iff`.
- `PaperLib.sSupHom.dualOrderIso`: order isomorphism `(sSupHom α β) ≃o (sInfHom αᵒᵈ βᵒᵈ)ᵒᵈ` lifting
  `sSupHom.dual`.
- `PaperLib.sSupHom.top_bool_eq_id`, `PaperLib.sInfHom.bot_bool_eq_id`: identification of
  `⊤ : sSupHom Bool Bool` and `⊥ : sInfHom Bool Bool` with the respective identity morphisms.
- `PaperLib.sSupHom.fstDiagBoolProd`, `PaperLib.sSupHom.sndDiagBoolProd`,
  `PaperLib.sSupHom.fstDiagBoolProd_inf_sndDiagBoolProd`,
  `PaperLib.sSupHom.fstDiagBoolProd_inf_sndDiagBoolProd_apply_true_true`,
  `PaperLib.sSupHom.fstDiagBoolProd_inf_sndDiagBoolProd_lt_pointwise`: concrete morphisms on
  `Bool × Bool` whose meet in `sSupHom` evaluates to `⊥` at `(true, true)`, strictly below their
  pointwise meet `(true, true)`.

## References

- G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. W. Mislove, and D. S. Scott,
  *A Compendium of Continuous Lattices*, Springer-Verlag, Berlin–New York, 1980,
  DOI: 10.1007/978-3-642-67678-9, ISBN 3-540-10111-X, MR614752.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed.,
  Cambridge University Press, New York, 2002,
  DOI: 10.1017/cbo9780511809088, ISBN 0-521-78451-4, MR1902334.
-/

public section

open Function OrderDual Set

/-! ### Complete lattice structure on `sSupHom` -/

namespace PaperLib.sSupHom

section CompleteLattice

variable {α β : Type*} [CompleteLattice α] [CompleteLattice β]

/-- Pointwise arbitrary supremum on `sSupHom α β`, given by `(sSup S) a = ⨆ f ∈ S, f a`. -/
scoped instance instSupSet : SupSet (sSupHom α β) where
  sSup S :=
    { toFun := fun a ↦ ⨆ f ∈ S, f a
      map_sSup' := fun s ↦ by
        simp_rw [map_sSup, sSup_image]
        exact iSup₂_comm fun (f : sSupHom α β) (_ : f ∈ S) (a : α) (_ : a ∈ s) ↦ f a }

/-- Pointwise evaluation of `sSup` in `sSupHom α β`. -/
@[scoped simp, scoped grind =]
theorem sSup_apply (S : Set (sSupHom α β)) (a : α) :
    sSup S a = ⨆ f ∈ S, f a :=
  rfl

/-- Evaluation of an indexed supremum in `sSupHom α β` at an element `a : α`. -/
theorem iSup_apply {ι : Sort*} (f : ι → sSupHom α β) (a : α) :
    (⨆ i, f i) a = ⨆ i, f i a :=
  (sSup_apply _ _).trans iSup_range

/-- Coercion of an indexed supremum in `sSupHom α β` to a function. -/
@[scoped simp, scoped norm_cast]
theorem coe_iSup {ι : Sort*} (f : ι → sSupHom α β) :
    ⇑(⨆ i, f i) = ⨆ i, (f i : α → β) := by
  funext a
  simp [iSup_apply]

/-- Pointwise binary join on `sSupHom α β`. -/
scoped instance instMax : Max (sSupHom α β) where
  max f g :=
    { toFun := ⇑f ⊔ ⇑g
      map_sSup' := fun s ↦ by
        simp_rw [Pi.sup_apply, map_sSup, sSup_image, ← iSup_sup_eq] }

/-- Coercion of a binary join in `sSupHom α β` to a function. -/
@[scoped simp, scoped norm_cast]
theorem coe_sup (f g : sSupHom α β) : ⇑(f ⊔ g) = ⇑f ⊔ ⇑g :=
  rfl

/-- Pointwise evaluation of `f ⊔ g` in `sSupHom α β`. -/
@[scoped simp, scoped grind =]
theorem sup_apply (f g : sSupHom α β) (a : α) : (f ⊔ g) a = f a ⊔ g a :=
  rfl

/-- Pointwise `SemilatticeSup` structure on `sSupHom α β`. -/
scoped instance instSemilatticeSup : SemilatticeSup (sSupHom α β) :=
  DFunLike.coe_injective.semilatticeSup _ .rfl .rfl fun _ _ ↦ rfl

/-- The top element of `sSupHom α β`, sending `⊥` to `⊥` and every `a ≠ ⊥` to `⊤`. -/
noncomputable scoped instance instTop : Top (sSupHom α β) where
  top :=
    { toFun := fun a ↦ by classical exact if a = ⊥ then ⊥ else ⊤
      map_sSup' := fun s ↦ by
        classical
        by_cases hs : sSup s = ⊥
        · rw [ite_eq_left hs]
          symm
          rw [eq_bot_iff, sSup_le_iff]
          rintro _ ⟨a, ha, rfl⟩
          have ha' : a = ⊥ := le_bot_iff.mp ((le_sSup ha).trans hs.le)
          dsimp only
          rw [ite_eq_left ha']
        · rw [ite_eq_right hs]
          obtain ⟨a, ha, habot⟩ : ∃ a ∈ s, a ≠ ⊥ := by
            by_contra! h
            exact hs (sSup_eq_bot.mpr h)
          symm
          refine top_unique (le_sSup ⟨a, ha, ?_⟩)
          exact ite_eq_right habot }

/-- Evaluation of `(⊤ : sSupHom α β)` as an `if`-`then`-`else` expression. -/
theorem top_apply_eq_ite (a : α) [Decidable (a = ⊥)] :
    (⊤ : sSupHom α β) a = if a = ⊥ then ⊥ else ⊤ := by
  change @ite β (a = ⊥) (Classical.propDecidable _) ⊥ ⊤ = if a = ⊥ then ⊥ else ⊤
  congr

/-- Evaluation of `(⊤ : sSupHom α β)` at `⊥` yields `⊥`. -/
@[scoped grind =]
theorem top_apply_bot : (⊤ : sSupHom α β) ⊥ = ⊥ :=
  map_bot _

/-- Evaluation of `(⊤ : sSupHom α β)` at any `a ≠ ⊥` yields `⊤`. -/
@[scoped simp, scoped grind =]
theorem top_apply_of_ne_bot {a : α} (ha : a ≠ ⊥) : (⊤ : sSupHom α β) a = ⊤ := by
  classical
  rw [top_apply_eq_ite, ite_eq_right ha]

/-- `OrderTop` structure on `sSupHom α β`. -/
noncomputable scoped instance instOrderTop : OrderTop (sSupHom α β) where
  le_top f a := by
    classical
    rcases eq_or_ne a ⊥ with rfl | ha
    · rw [map_bot, top_apply_bot]
    · rw [top_apply_of_ne_bot ha]
      exact le_top

/-- Infimum of a set in `sSupHom α β`, defined as the supremum of all `sSupHom` lower bounds. -/
noncomputable scoped instance instInfSet : InfSet (sSupHom α β) where
  sInf S := sSup {g : sSupHom α β | ∀ f ∈ S, g ≤ f}

/-- Binary meet on `sSupHom α β`, defined via `sInf {a, b}`. -/
noncomputable scoped instance instMin : Min (sSupHom α β) where
  min a b := sInf {a, b}

/-- Complete lattice structure on `sSupHom α β`, reusing the existing `PartialOrder`, `OrderBot`,
`OrderTop`, `SemilatticeSup`, `SupSet`, `InfSet`, and `Min` instances without diamonds. -/
noncomputable scoped instance instCompleteLattice : CompleteLattice (sSupHom α β) := by
  have hLUB : ∀ S : Set (sSupHom α β), IsLUB S (sSup S) := fun S ↦
    ⟨fun f hf a ↦ le_biSup (fun g : sSupHom α β ↦ g a) hf,
      fun g hg a ↦ iSup₂_le fun f hf ↦ hg hf a⟩
  have hGLB : ∀ S : Set (sSupHom α β), IsGLB S (sInf S) := fun S ↦
    isLUB_lowerBounds.mp (hLUB {g : sSupHom α β | ∀ f ∈ S, g ≤ f})
  exact
    { instSemilatticeSup, instOrderTop, (inferInstance : OrderBot (sSupHom α β)),
        instSupSet, instInfSet with
      inf := Min.min
      inf_le_left := fun a b ↦ (hGLB {a, b}).1 (mem_insert a {b})
      inf_le_right := fun a b ↦ (hGLB {a, b}).1 (mem_insert_of_mem a (mem_singleton b))
      le_inf := fun a b c hab hac ↦
        (hGLB {b, c}).2 (forall_mem_insert.mpr ⟨hab, forall_mem_singleton.mpr hac⟩)
      isLUB_sSup := hLUB
      isGLB_sInf := hGLB }

/-- Universal property of `sInf` in `sSupHom α β`. -/
theorem le_sInf_iff {S : Set (sSupHom α β)} {g : sSupHom α β} :
    g ≤ sInf S ↔ ∀ f ∈ S, g ≤ f :=
  _root_.le_sInf_iff

/-- Elimination rule `sInf S ≤ f` for `f ∈ S` in `sSupHom α β`. -/
theorem sInf_le {S : Set (sSupHom α β)} {f : sSupHom α β} (hf : f ∈ S) :
    sInf S ≤ f :=
  _root_.sInf_le hf

/-- Universal property of binary meet `f₁ ⊓ f₂` in `sSupHom α β`. -/
theorem le_inf_iff {g f₁ f₂ : sSupHom α β} :
    g ≤ f₁ ⊓ f₂ ↔ g ≤ f₁ ∧ g ≤ f₂ :=
  _root_.le_inf_iff

end CompleteLattice

end PaperLib.sSupHom

/-! ### Complete lattice structure on `sInfHom` -/

namespace PaperLib.sInfHom

section CompleteLattice

variable {α β : Type*} [CompleteLattice α] [CompleteLattice β]

/-- Pointwise arbitrary infimum on `sInfHom α β`, given by `(sInf S) a = ⨅ f ∈ S, f a`. -/
scoped instance instInfSet : InfSet (sInfHom α β) where
  sInf S :=
    { toFun := fun a ↦ ⨅ f ∈ S, f a
      map_sInf' := fun s ↦ by
        simp_rw [map_sInf, sInf_image]
        exact iInf₂_comm fun (f : sInfHom α β) (_ : f ∈ S) (a : α) (_ : a ∈ s) ↦ f a }

/-- Pointwise evaluation of `sInf` in `sInfHom α β`. -/
@[scoped simp, scoped grind =]
theorem sInf_apply (S : Set (sInfHom α β)) (a : α) :
    sInf S a = ⨅ f ∈ S, f a :=
  rfl

/-- Evaluation of an indexed infimum in `sInfHom α β` at an element `a : α`. -/
theorem iInf_apply {ι : Sort*} (f : ι → sInfHom α β) (a : α) :
    (⨅ i, f i) a = ⨅ i, f i a :=
  (sInf_apply _ _).trans iInf_range

/-- Coercion of an indexed infimum in `sInfHom α β` to a function. -/
@[scoped simp, scoped norm_cast]
theorem coe_iInf {ι : Sort*} (f : ι → sInfHom α β) :
    ⇑(⨅ i, f i) = ⨅ i, (f i : α → β) := by
  funext a
  simp [iInf_apply]

/-- Pointwise binary meet on `sInfHom α β`. -/
scoped instance instMin : Min (sInfHom α β) where
  min f g :=
    { toFun := ⇑f ⊓ ⇑g
      map_sInf' := fun s ↦ by
        simp_rw [Pi.inf_apply, map_sInf, sInf_image, ← iInf_inf_eq] }

/-- Coercion of a binary meet in `sInfHom α β` to a function. -/
@[scoped simp, scoped norm_cast]
theorem coe_inf (f g : sInfHom α β) : ⇑(f ⊓ g) = ⇑f ⊓ ⇑g :=
  rfl

/-- Pointwise evaluation of `f ⊓ g` in `sInfHom α β`. -/
@[scoped simp, scoped grind =]
theorem inf_apply (f g : sInfHom α β) (a : α) : (f ⊓ g) a = f a ⊓ g a :=
  rfl

/-- Pointwise `SemilatticeInf` structure on `sInfHom α β`. -/
scoped instance instSemilatticeInf : SemilatticeInf (sInfHom α β) :=
  DFunLike.coe_injective.semilatticeInf _ .rfl .rfl fun _ _ ↦ rfl

/-- The bottom element of `sInfHom α β`, sending `⊤` to `⊤` and every `a ≠ ⊤` to `⊥`. -/
noncomputable scoped instance instBot : Bot (sInfHom α β) where
  bot :=
    { toFun := fun a ↦ by classical exact if a = ⊤ then ⊤ else ⊥
      map_sInf' := fun s ↦ by
        classical
        by_cases hs : sInf s = ⊤
        · rw [ite_eq_left hs]
          symm
          rw [eq_top_iff, le_sInf_iff]
          rintro _ ⟨a, ha, rfl⟩
          have ha' : a = ⊤ := top_le_iff.mp (hs.ge.trans (sInf_le ha))
          dsimp only
          rw [ite_eq_left ha']
        · rw [ite_eq_right hs]
          obtain ⟨a, ha, hatop⟩ : ∃ a ∈ s, a ≠ ⊤ := by
            by_contra! h
            exact hs (sInf_eq_top.mpr h)
          symm
          refine bot_unique (sInf_le ⟨a, ha, ?_⟩)
          exact ite_eq_right hatop }

/-- Evaluation of `(⊥ : sInfHom α β)` as an `if`-`then`-`else` expression. -/
theorem bot_apply_eq_ite (a : α) [Decidable (a = ⊤)] :
    (⊥ : sInfHom α β) a = if a = ⊤ then ⊤ else ⊥ := by
  change @ite β (a = ⊤) (Classical.propDecidable _) ⊤ ⊥ = if a = ⊤ then ⊤ else ⊥
  congr

/-- Evaluation of `(⊥ : sInfHom α β)` at `⊤` yields `⊤`. -/
@[scoped grind =]
theorem bot_apply_top : (⊥ : sInfHom α β) ⊤ = ⊤ :=
  map_top _

/-- Evaluation of `(⊥ : sInfHom α β)` at any `a ≠ ⊤` yields `⊥`. -/
@[scoped simp, scoped grind =]
theorem bot_apply_of_ne_top {a : α} (ha : a ≠ ⊤) : (⊥ : sInfHom α β) a = ⊥ := by
  classical
  rw [bot_apply_eq_ite, ite_eq_right ha]

/-- `OrderBot` structure on `sInfHom α β`. -/
noncomputable scoped instance instOrderBot : OrderBot (sInfHom α β) where
  bot_le f a := by
    classical
    rcases eq_or_ne a ⊤ with rfl | ha
    · rw [bot_apply_top, map_top]
    · rw [bot_apply_of_ne_top ha]
      exact bot_le

/-- Supremum of a set in `sInfHom α β`, defined as the infimum of all `sInfHom` upper bounds. -/
noncomputable scoped instance instSupSet : SupSet (sInfHom α β) where
  sSup S := sInf {g : sInfHom α β | ∀ f ∈ S, f ≤ g}

/-- Binary join on `sInfHom α β`, defined via `sSup {a, b}`. -/
noncomputable scoped instance instMax : Max (sInfHom α β) where
  max a b := sSup {a, b}

/-- Complete lattice structure on `sInfHom α β`, reusing the existing `PartialOrder`, `OrderTop`,
`OrderBot`, `SemilatticeInf`, `InfSet`, `SupSet`, and `Max` instances without diamonds. -/
noncomputable scoped instance instCompleteLattice : CompleteLattice (sInfHom α β) := by
  have hGLB : ∀ S : Set (sInfHom α β), IsGLB S (sInf S) := fun S ↦
    ⟨fun f hf a ↦ biInf_le (fun g : sInfHom α β ↦ g a) hf,
      fun g hg a ↦ le_iInf₂ fun f hf ↦ hg hf a⟩
  have hLUB : ∀ S : Set (sInfHom α β), IsLUB S (sSup S) := fun S ↦
    isGLB_upperBounds.mp (hGLB {g : sInfHom α β | ∀ f ∈ S, f ≤ g})
  exact
    { instSemilatticeInf, (inferInstance : OrderTop (sInfHom α β)), instOrderBot,
        instSupSet, instInfSet with
      sup := Max.max
      le_sup_left := fun a b ↦ (hLUB {a, b}).1 (mem_insert a {b})
      le_sup_right := fun a b ↦ (hLUB {a, b}).1 (mem_insert_of_mem a (mem_singleton b))
      sup_le := fun a b c hac hbc ↦
        (hLUB {a, b}).2 (forall_mem_insert.mpr ⟨hac, forall_mem_singleton.mpr hbc⟩)
      isLUB_sSup := hLUB
      isGLB_sInf := hGLB }

/-- Universal property of `sSup` in `sInfHom α β`. -/
theorem sSup_le_iff {S : Set (sInfHom α β)} {g : sInfHom α β} :
    sSup S ≤ g ↔ ∀ f ∈ S, f ≤ g :=
  _root_.sSup_le_iff

/-- Introduction rule `f ≤ sSup S` for `f ∈ S` in `sInfHom α β`. -/
theorem le_sSup {S : Set (sInfHom α β)} {f : sInfHom α β} (hf : f ∈ S) :
    f ≤ sSup S :=
  _root_.le_sSup hf

/-- Universal property of binary join `f₁ ⊔ f₂` in `sInfHom α β`. -/
theorem sup_le_iff {f₁ f₂ g : sInfHom α β} :
    f₁ ⊔ f₂ ≤ g ↔ f₁ ≤ g ∧ f₂ ≤ g :=
  _root_.sup_le_iff

end CompleteLattice

end PaperLib.sInfHom

/-! ### Order duality between `sSupHom` and `sInfHom` -/

namespace PaperLib.sSupHom

section Duality

variable {α β : Type*} [CompleteLattice α] [CompleteLattice β]

/-- Reinterpreting a supremum homomorphism `α → β` as an infimum homomorphism `αᵒᵈ → βᵒᵈ` reverses
the pointwise order, yielding an order isomorphism `(sSupHom α β) ≃o (sInfHom αᵒᵈ βᵒᵈ)ᵒᵈ`. -/
@[expose]
def dualOrderIso : sSupHom α β ≃o (sInfHom αᵒᵈ βᵒᵈ)ᵒᵈ where
  toEquiv := _root_.sSupHom.dual.trans OrderDual.toDual
  map_rel_iff' {f g} := by
    change toDual (_root_.sSupHom.dual f) ≤ toDual (_root_.sSupHom.dual g) ↔ f ≤ g
    rw [toDual_le_toDual]
    exact ⟨fun h a ↦ h (toDual a), fun h a ↦ h (ofDual a)⟩

/-- Definitional unfolding of `PaperLib.sSupHom.dualOrderIso`. -/
theorem dualOrderIso_def (f : sSupHom α β) :
    dualOrderIso f = toDual (_root_.sSupHom.dual f) :=
  rfl

/-- Unwrapping `ofDual` on `PaperLib.sSupHom.dualOrderIso` recovers `sSupHom.dual`. -/
@[simp, grind =]
theorem ofDual_dualOrderIso_apply (f : sSupHom α β) :
    ofDual (dualOrderIso f) = _root_.sSupHom.dual f :=
  rfl

/-- Evaluation of `PaperLib.sSupHom.dualOrderIso.symm` via `sSupHom.dual.symm`. -/
@[simp, grind =]
theorem dualOrderIso_symm_apply (f : (sInfHom αᵒᵈ βᵒᵈ)ᵒᵈ) :
    dualOrderIso.symm f = _root_.sSupHom.dual.symm (ofDual f) :=
  rfl

end Duality

end PaperLib.sSupHom

/-! ### Concrete witnesses on `Bool` and `Bool × Bool` -/

namespace PaperLib.sSupHom

/-- On the two-element complete lattice `Bool`, the top `sSupHom` is the identity morphism. -/
theorem top_bool_eq_id : (⊤ : sSupHom Bool Bool) = _root_.sSupHom.id Bool := by
  ext b
  cases b
  · exact top_apply_bot
  · exact top_apply_of_ne_bot (by decide)

/-- First diagonal supremum homomorphism `(x, y) ↦ (x, x)` on `Bool × Bool`. -/
@[expose]
def fstDiagBoolProd : sSupHom (Bool × Bool) (Bool × Bool) where
  toFun p := (p.1, p.1)
  map_sSup' s := by
    apply Prod.ext <;> simp [Prod.fst_sSup, sSup_image, Prod.fst_iSup, Prod.snd_iSup]

/-- Definitional unfolding of `PaperLib.sSupHom.fstDiagBoolProd`. -/
theorem fstDiagBoolProd_def (p : Bool × Bool) :
    fstDiagBoolProd p = (p.1, p.1) :=
  rfl

/-- Evaluation of `PaperLib.sSupHom.fstDiagBoolProd` on a pair `(x, y)`. -/
@[simp, grind =]
theorem fstDiagBoolProd_apply (x y : Bool) :
    fstDiagBoolProd (x, y) = (x, x) :=
  rfl

/-- Second diagonal supremum homomorphism `(x, y) ↦ (y, y)` on `Bool × Bool`. -/
@[expose]
def sndDiagBoolProd : sSupHom (Bool × Bool) (Bool × Bool) where
  toFun p := (p.2, p.2)
  map_sSup' s := by
    apply Prod.ext <;> simp [Prod.snd_sSup, sSup_image, Prod.fst_iSup, Prod.snd_iSup]

/-- Definitional unfolding of `PaperLib.sSupHom.sndDiagBoolProd`. -/
theorem sndDiagBoolProd_def (p : Bool × Bool) :
    sndDiagBoolProd p = (p.2, p.2) :=
  rfl

/-- Evaluation of `PaperLib.sSupHom.sndDiagBoolProd` on a pair `(x, y)`. -/
@[simp, grind =]
theorem sndDiagBoolProd_apply (x y : Bool) :
    sndDiagBoolProd (x, y) = (y, y) :=
  rfl

private lemma eq_bot_of_le_fstDiagBoolProd_of_le_sndDiagBoolProd
    {g : sSupHom (Bool × Bool) (Bool × Bool)}
    (h₁ : g ≤ fstDiagBoolProd) (h₂ : g ≤ sndDiagBoolProd) :
    g = ⊥ := by
  have hg_bot : g (false, false) = ⊥ := map_bot g
  have hg_tf : g (true, false) = ⊥ :=
    le_bot_iff.mp ((h₂ (true, false)).trans_eq (sndDiagBoolProd_apply true false))
  have hg_ft : g (false, true) = ⊥ :=
    le_bot_iff.mp ((h₁ (false, true)).trans_eq (fstDiagBoolProd_apply false true))
  have hg_tt : g (true, true) = ⊥ := by
    have hsup : ((true, false) : Bool × Bool) ⊔ (false, true) = (true, true) := rfl
    rw [← hsup, map_sup, hg_tf, hg_ft, bot_sup_eq]
  ext ⟨x, y⟩
  · cases x <;> cases y
    · exact congrArg Prod.fst hg_bot
    · exact congrArg Prod.fst hg_ft
    · exact congrArg Prod.fst hg_tf
    · exact congrArg Prod.fst hg_tt
  · cases x <;> cases y
    · exact congrArg Prod.snd hg_bot
    · exact congrArg Prod.snd hg_ft
    · exact congrArg Prod.snd hg_tf
    · exact congrArg Prod.snd hg_tt

/-- The meet `fstDiagBoolProd ⊓ sndDiagBoolProd` in `sSupHom (Bool × Bool) (Bool × Bool)` is `⊥`. -/
@[simp, grind =]
theorem fstDiagBoolProd_inf_sndDiagBoolProd :
    fstDiagBoolProd ⊓ sndDiagBoolProd = ⊥ :=
  eq_bot_of_le_fstDiagBoolProd_of_le_sndDiagBoolProd inf_le_left inf_le_right

/-- At `(true, true)`, the meet `fstDiagBoolProd ⊓ sndDiagBoolProd` in `sSupHom` evaluates to `⊥`
(`(false, false)`). -/
theorem fstDiagBoolProd_inf_sndDiagBoolProd_apply_true_true :
    (fstDiagBoolProd ⊓ sndDiagBoolProd) (true, true) = ⊥ := by
  rw [fstDiagBoolProd_inf_sndDiagBoolProd, _root_.sSupHom.bot_apply]

/-- At `(true, true)`, the `sSupHom` meet `(fstDiagBoolProd ⊓ sndDiagBoolProd) (true, true) = ⊥` is
strictly below the pointwise meet
`fstDiagBoolProd (true, true) ⊓ sndDiagBoolProd (true, true) = (true, true)`, witnessing that meets
and infima in `sSupHom` are not computed pointwise in general. -/
theorem fstDiagBoolProd_inf_sndDiagBoolProd_lt_pointwise :
    (fstDiagBoolProd ⊓ sndDiagBoolProd) (true, true) <
      fstDiagBoolProd (true, true) ⊓ sndDiagBoolProd (true, true) := by
  rw [fstDiagBoolProd_inf_sndDiagBoolProd_apply_true_true, fstDiagBoolProd_apply,
    sndDiagBoolProd_apply, inf_idem]
  change ((false, false) : Bool × Bool) < (true, true)
  exact lt_of_le_of_ne (Prod.mk_le_mk.mpr ⟨Bool.false_le _, Bool.false_le _⟩) (by decide)

end PaperLib.sSupHom

namespace PaperLib.sInfHom

/-- On the two-element complete lattice `Bool`, the bottom `sInfHom` is the identity morphism. -/
theorem bot_bool_eq_id : (⊥ : sInfHom Bool Bool) = _root_.sInfHom.id Bool := by
  ext b
  cases b
  · exact bot_apply_of_ne_top (by decide)
  · exact bot_apply_top

end PaperLib.sInfHom
