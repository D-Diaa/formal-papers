/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.FirstOrder.TwoVariable.Defs

/-!
# Bisimulations for Two-Variable First-Order Logic and Its Fragments

This module develops fragment-indexed two-variable bisimulations over binary relational models
`BinStructure P`, proving invariance of formula satisfaction, equivalence-relation properties,
closure under arbitrary unions and equivalence generation, fragment hierarchy inclusions, and
soundness against Craig interpolation and explicit definability. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `TwoVariable.LitEquiv`: atomic agreement over fragment `L : Fragment` and signature `σ : Set P`.
* `TwoVariable.IsBisimulation`: back-and-forth two-variable bisimulation predicate on
  `SetRel (M₁.A × M₁.A) (M₂.A × M₂.A)`.
* `TwoVariable.greatestBisimulation`: union of all `(L, σ)`-bisimulations between `M₁` and `M₂`.
* `TwoVariable.Bisimilar`: existence of an `(L, σ)`-bisimulation relating two pairs.
* `TwoVariable.FormulaEquiv`: `(L, σ)`-formula equivalence of pairs across models.
* `TwoVariable.BisimConsistentIn`: existence of `(L, σ)`-bisimilar witnesses satisfying `φ` and
  `ψ`.

## Main results

* `TwoVariable.IsBisimulation.satisfies_iff`, `TwoVariable.Bisimilar.formulaEquiv`: fundamental
  invariance of `(L, σ)`-formulas under two-variable bisimulations.
* `TwoVariable.isBisimulation_id`, `TwoVariable.IsBisimulation.inv`,
  `TwoVariable.IsBisimulation.comp`, `TwoVariable.IsBisimulation.eqvGen`,
  `TwoVariable.isBisimulation_sUnion`, `TwoVariable.isBisimulation_iUnion`,
  `TwoVariable.isBisimulation_greatestBisimulation`, `TwoVariable.mem_greatestBisimulation_iff`:
  closure of bisimulations under identity, converse, composition, equivalence closure, and unions.
* `TwoVariable.Bisimilar.refl`, `TwoVariable.Bisimilar.symm`, `TwoVariable.Bisimilar.trans`,
  `TwoVariable.bisimilar_equivalence`, `TwoVariable.Bisimilar.ulift`: equivalence properties and
  preservation under universe lifting.
* `TwoVariable.LitEquiv.toEqFree`, `TwoVariable.LitEquiv.toEqSubstFree`,
  `TwoVariable.IsBisimulation.toEqFree`, `TwoVariable.IsBisimulation.toEqSubstFree`,
  `TwoVariable.Bisimilar.toEqFree`, `TwoVariable.Bisimilar.toEqSubstFree`,
  `TwoVariable.FormulaEquiv.toEqFree`, `TwoVariable.FormulaEquiv.toEqSubstFree`: monotonicity along
  the signature and fragment hierarchy `.full → .eqFree → .eqSubstFree`.
* `TwoVariable.HasInterpolantIn.not_bisimConsistentIn`,
  `TwoVariable.HasInterpolantIn.not_bisimConsistentIn_inter`,
  `TwoVariable.HasExplicitDefIn.not_bisimConsistentIn`: soundness of bisimulation consistency as
  an obstruction to Craig interpolation and Beth explicit definability.
* `TwoVariable.exists_bisimilar_and_not_bisimilar`,
  `TwoVariable.exists_eqFree_bisimilar_not_full_bisimilar`,
  `TwoVariable.exists_eqSubstFree_bisimilar_not_eqFree_bisimilar`,
  `TwoVariable.exists_bisimConsistentIn_and_not_hasInterpolantIn`: non-vacuity and strict fragment
  separation witnesses.

## References

* H. Andréka, I. Németi, and J. van Benthem, *Modal Languages and Bounded Fragments of Predicate
  Logic*, J. Philos. Logic **27** (1998), 217–274, `doi:10.1023/a:1004275029985`.
* E. Grädel, P. G. Kolaitis, and M. Y. Vardi, *On the Decision Problem for Two-Variable
  First-Order Logic*, Bull. Symb. Log. **3** (1997), 53–69, `doi:10.2307/421196`.
* M. Otto, *Two variable first-order logic over ordered domains*, J. Symb. Log. **66** (2001),
  685–702, `doi:10.2307/2695037`.

## Tags

two-variable logic, bisimulation, Craig interpolation, Beth definability
-/

public section

namespace TwoVariable

universe u w w₁ w₂ w₃

/-! ### 1. Literal Agreement, Bisimulations, and Elementary Equivalence -/

/-- Atomic agreement in fragment `L : Fragment` and signature `σ : Set P` between `(a₁, a₁')` in
`M₁` (with `.y ↦ a₁, .x ↦ a₁'`) and `(b₁, b₁')` in `M₂` (with `.y ↦ b₁, .x ↦ b₁'`). -/
def LitEquiv {P : Type u} (L : Fragment) (σ : Set P)
    (M₁ : BinStructure.{u, w₁} P) (a₁ a₁' : M₁.A)
    (M₂ : BinStructure.{u, w₂} P) (b₁ b₁' : M₂.A) : Prop :=
  ∀ a : Atom P, a.InFragment L → a.sigSet ⊆ σ →
    (a.Satisfies M₁ a₁ a₁' ↔ a.Satisfies M₂ b₁ b₁')

/-- Definitional expansion of `LitEquiv`. -/
lemma litEquiv_def {P : Type u} (L : Fragment) (σ : Set P)
    (M₁ : BinStructure.{u, w₁} P) (a₁ a₁' : M₁.A)
    (M₂ : BinStructure.{u, w₂} P) (b₁ b₁' : M₂.A) :
    LitEquiv L σ M₁ a₁ a₁' M₂ b₁ b₁' =
      (∀ a : Atom P, a.InFragment L → a.sigSet ⊆ σ →
        (a.Satisfies M₁ a₁ a₁' ↔ a.Satisfies M₂ b₁ b₁')) := by rfl

/-- Unfolding characterization of `LitEquiv`. -/
theorem litEquiv_iff {P : Type u} {L : Fragment} {σ : Set P}
    {M₁ : BinStructure.{u, w₁} P} {a₁ a₁' : M₁.A}
    {M₂ : BinStructure.{u, w₂} P} {b₁ b₁' : M₂.A} :
    LitEquiv L σ M₁ a₁ a₁' M₂ b₁ b₁' ↔
      ∀ a : Atom P, a.InFragment L → a.sigSet ⊆ σ →
        (a.Satisfies M₁ a₁ a₁' ↔ a.Satisfies M₂ b₁ b₁') := Iff.rfl

/-- Reflexivity of `LitEquiv`. -/
theorem LitEquiv.refl {P : Type u} (L : Fragment) (σ : Set P)
    (M : BinStructure.{u, w} P) (a₁ a₁' : M.A) :
    LitEquiv L σ M a₁ a₁' M a₁ a₁' :=
  fun _ _ _ ↦ Iff.rfl

/-- Symmetry of `LitEquiv`. -/
theorem LitEquiv.symm {P : Type u} {L : Fragment} {σ : Set P}
    {M₁ : BinStructure.{u, w₁} P} {a₁ a₁' : M₁.A}
    {M₂ : BinStructure.{u, w₂} P} {b₁ b₁' : M₂.A}
    (h : LitEquiv L σ M₁ a₁ a₁' M₂ b₁ b₁') :
    LitEquiv L σ M₂ b₁ b₁' M₁ a₁ a₁' :=
  fun a hL hsig ↦ (h a hL hsig).symm

/-- Transitivity of `LitEquiv`. -/
theorem LitEquiv.trans {P : Type u} {L : Fragment} {σ : Set P}
    {M₁ : BinStructure.{u, w₁} P} {a₁ a₁' : M₁.A}
    {M₂ : BinStructure.{u, w₂} P} {b₁ b₁' : M₂.A}
    {M₃ : BinStructure.{u, w₃} P} {c₁ c₁' : M₃.A}
    (h₁₂ : LitEquiv L σ M₁ a₁ a₁' M₂ b₁ b₁')
    (h₂₃ : LitEquiv L σ M₂ b₁ b₁' M₃ c₁ c₁') :
    LitEquiv L σ M₁ a₁ a₁' M₃ c₁ c₁' :=
  fun a hL hsig ↦ (h₁₂ a hL hsig).trans (h₂₃ a hL hsig)

/-- Restricting the signature subset preserves `LitEquiv`. -/
theorem LitEquiv.mono_sig {P : Type u} {L : Fragment} {σ σ' : Set P}
    (hsub : σ' ⊆ σ) {M₁ : BinStructure.{u, w₁} P} {a₁ a₁' : M₁.A}
    {M₂ : BinStructure.{u, w₂} P} {b₁ b₁' : M₂.A}
    (h : LitEquiv L σ M₁ a₁ a₁' M₂ b₁ b₁') :
    LitEquiv L σ' M₁ a₁ a₁' M₂ b₁ b₁' :=
  fun a hL hsig ↦ h a hL (hsig.trans hsub)

/-- `.full` literal agreement implies `.eqFree` literal agreement. -/
theorem LitEquiv.toEqFree {P : Type u} {σ : Set P}
    {M₁ : BinStructure.{u, w₁} P} {a₁ a₁' : M₁.A}
    {M₂ : BinStructure.{u, w₂} P} {b₁ b₁' : M₂.A}
    (h : LitEquiv .full σ M₁ a₁ a₁' M₂ b₁ b₁') :
    LitEquiv .eqFree σ M₁ a₁ a₁' M₂ b₁ b₁' :=
  fun a hL hsig ↦ h a hL.toFull hsig

/-- `.eqFree` literal agreement implies `.eqSubstFree` literal agreement. -/
theorem LitEquiv.toEqSubstFree {P : Type u} {σ : Set P}
    {M₁ : BinStructure.{u, w₁} P} {a₁ a₁' : M₁.A}
    {M₂ : BinStructure.{u, w₂} P} {b₁ b₁' : M₂.A}
    (h : LitEquiv .eqFree σ M₁ a₁ a₁' M₂ b₁ b₁') :
    LitEquiv .eqSubstFree σ M₁ a₁ a₁' M₂ b₁ b₁' :=
  fun a hL hsig ↦ h a hL.toEqFree hsig

/-- A relation `B : SetRel (M₁.A × M₁.A) (M₂.A × M₂.A)` is an `(L, σ)`-bisimulation between
`M₁` and `M₂` if every `((a₁, a₁'), (b₁, b₁')) ∈ B` satisfies:
1. literal agreement `LitEquiv L σ M₁ a₁ a₁' M₂ b₁ b₁'`;
2. forth-and-back closure under varying the second component (`.x`);
3. forth-and-back closure under varying the first component (`.y`). -/
def IsBisimulation {P : Type u} (L : Fragment) (σ : Set P)
    (M₁ : BinStructure.{u, w₁} P) (M₂ : BinStructure.{u, w₂} P)
    (B : SetRel (M₁.A × M₁.A) (M₂.A × M₂.A)) : Prop :=
  ∀ a₁ a₁' b₁ b₁', ((a₁, a₁'), (b₁, b₁')) ∈ B →
    LitEquiv L σ M₁ a₁ a₁' M₂ b₁ b₁' ∧
    (∀ a₂' : M₁.A, ∃ b₂' : M₂.A, ((a₁, a₂'), (b₁, b₂')) ∈ B) ∧
    (∀ b₂' : M₂.A, ∃ a₂' : M₁.A, ((a₁, a₂'), (b₁, b₂')) ∈ B) ∧
    (∀ a₂ : M₁.A, ∃ b₂ : M₂.A, ((a₂, a₁'), (b₂, b₁')) ∈ B) ∧
    (∀ b₂ : M₂.A, ∃ a₂ : M₁.A, ((a₂, a₁'), (b₂, b₁')) ∈ B)

/-- Definitional expansion of `IsBisimulation`. -/
lemma isBisimulation_def {P : Type u} (L : Fragment) (σ : Set P)
    (M₁ : BinStructure.{u, w₁} P) (M₂ : BinStructure.{u, w₂} P)
    (B : SetRel (M₁.A × M₁.A) (M₂.A × M₂.A)) :
    IsBisimulation L σ M₁ M₂ B =
      (∀ a₁ a₁' b₁ b₁', ((a₁, a₁'), (b₁, b₁')) ∈ B →
        LitEquiv L σ M₁ a₁ a₁' M₂ b₁ b₁' ∧
        (∀ a₂' : M₁.A, ∃ b₂' : M₂.A, ((a₁, a₂'), (b₁, b₂')) ∈ B) ∧
        (∀ b₂' : M₂.A, ∃ a₂' : M₁.A, ((a₁, a₂'), (b₁, b₂')) ∈ B) ∧
        (∀ a₂ : M₁.A, ∃ b₂ : M₂.A, ((a₂, a₁'), (b₂, b₁')) ∈ B) ∧
        (∀ b₂ : M₂.A, ∃ a₂ : M₁.A, ((a₂, a₁'), (b₂, b₁')) ∈ B)) := by rfl

/-- Unfolding characterization of `IsBisimulation`. -/
theorem isBisimulation_iff {P : Type u} {L : Fragment} {σ : Set P}
    {M₁ : BinStructure.{u, w₁} P} {M₂ : BinStructure.{u, w₂} P}
    {B : SetRel (M₁.A × M₁.A) (M₂.A × M₂.A)} :
    IsBisimulation L σ M₁ M₂ B ↔
      ∀ a₁ a₁' b₁ b₁', ((a₁, a₁'), (b₁, b₁')) ∈ B →
        LitEquiv L σ M₁ a₁ a₁' M₂ b₁ b₁' ∧
        (∀ a₂' : M₁.A, ∃ b₂' : M₂.A, ((a₁, a₂'), (b₁, b₂')) ∈ B) ∧
        (∀ b₂' : M₂.A, ∃ a₂' : M₁.A, ((a₁, a₂'), (b₁, b₂')) ∈ B) ∧
        (∀ a₂ : M₁.A, ∃ b₂ : M₂.A, ((a₂, a₁'), (b₂, b₁')) ∈ B) ∧
        (∀ b₂ : M₂.A, ∃ a₂ : M₁.A, ((a₂, a₁'), (b₂, b₁')) ∈ B) := Iff.rfl

namespace IsBisimulation

variable {P : Type u} {L : Fragment} {σ : Set P}
variable {M₁ : BinStructure.{u, w₁} P} {M₂ : BinStructure.{u, w₂} P} {M₃ : BinStructure.{u, w₃} P}
variable {B : SetRel (M₁.A × M₁.A) (M₂.A × M₂.A)}

/-- Literal agreement along any pair related by a bisimulation. -/
theorem litEquiv (hB : IsBisimulation L σ M₁ M₂ B)
    {a₁ a₁' : M₁.A} {b₁ b₁' : M₂.A} (hmem : ((a₁, a₁'), (b₁, b₁')) ∈ B) :
    LitEquiv L σ M₁ a₁ a₁' M₂ b₁ b₁' :=
  ((isBisimulation_iff.mp hB) a₁ a₁' b₁ b₁' hmem).1

/-- Forth step varying the second component (`.x`). -/
theorem forth_x (hB : IsBisimulation L σ M₁ M₂ B)
    {a₁ a₁' : M₁.A} {b₁ b₁' : M₂.A} (hmem : ((a₁, a₁'), (b₁, b₁')) ∈ B) (a₂' : M₁.A) :
    ∃ b₂' : M₂.A, ((a₁, a₂'), (b₁, b₂')) ∈ B :=
  ((isBisimulation_iff.mp hB) a₁ a₁' b₁ b₁' hmem).2.1 a₂'

/-- Back step varying the second component (`.x`). -/
theorem back_x (hB : IsBisimulation L σ M₁ M₂ B)
    {a₁ a₁' : M₁.A} {b₁ b₁' : M₂.A} (hmem : ((a₁, a₁'), (b₁, b₁')) ∈ B) (b₂' : M₂.A) :
    ∃ a₂' : M₁.A, ((a₁, a₂'), (b₁, b₂')) ∈ B :=
  ((isBisimulation_iff.mp hB) a₁ a₁' b₁ b₁' hmem).2.2.1 b₂'

/-- Forth step varying the first component (`.y`). -/
theorem forth_y (hB : IsBisimulation L σ M₁ M₂ B)
    {a₁ a₁' : M₁.A} {b₁ b₁' : M₂.A} (hmem : ((a₁, a₁'), (b₁, b₁')) ∈ B) (a₂ : M₁.A) :
    ∃ b₂ : M₂.A, ((a₂, a₁'), (b₂, b₁')) ∈ B :=
  ((isBisimulation_iff.mp hB) a₁ a₁' b₁ b₁' hmem).2.2.2.1 a₂

/-- Back step varying the first component (`.y`). -/
theorem back_y (hB : IsBisimulation L σ M₁ M₂ B)
    {a₁ a₁' : M₁.A} {b₁ b₁' : M₂.A} (hmem : ((a₁, a₁'), (b₁, b₁')) ∈ B) (b₂ : M₂.A) :
    ∃ a₂ : M₁.A, ((a₂, a₁'), (b₂, b₁')) ∈ B :=
  ((isBisimulation_iff.mp hB) a₁ a₁' b₁ b₁' hmem).2.2.2.2 b₂

/-- Fundamental invariance theorem: formulas in fragment `L` with predicates in `σ` are
invariant across any `(L, σ)`-bisimulation. -/
theorem satisfies_iff (hB : IsBisimulation L σ M₁ M₂ B) {φ : Formula P}
    (hL : φ.InFragment L) (hsig : φ.sigSet ⊆ σ)
    {a₁ a₁' : M₁.A} {b₁ b₁' : M₂.A} (hmem : ((a₁, a₁'), (b₁, b₁')) ∈ B) :
    φ.Satisfies M₁ a₁ a₁' ↔ φ.Satisfies M₂ b₁ b₁' := by
  induction φ generalizing a₁ a₁' b₁ b₁' with
  | atom a =>
    exact hB.litEquiv hmem a (Formula.inFragment_atom L a |>.mp hL) hsig
  | top => simp
  | neg _ ih =>
    simp only [Formula.satisfies_neg]
    exact not_congr (ih hL hsig hmem)
  | and _ _ ih₁ ih₂ =>
    have hL' := (Formula.inFragment_and L _ _).mp hL
    have hsig₁ : _ ⊆ σ := Set.Subset.trans Set.subset_union_left hsig
    have hsig₂ : _ ⊆ σ := Set.Subset.trans Set.subset_union_right hsig
    simp only [Formula.satisfies_and]
    exact and_congr (ih₁ hL'.1 hsig₁ hmem) (ih₂ hL'.2 hsig₂ hmem)
  | ex v _ ih =>
    cases v
    · simp only [Formula.satisfies_ex_x]
      constructor
      · rintro ⟨a₂', ha⟩
        obtain ⟨b₂', hb⟩ := hB.forth_x hmem a₂'
        exact ⟨b₂', (ih hL hsig hb).mp ha⟩
      · rintro ⟨b₂', hb⟩
        obtain ⟨a₂', ha⟩ := hB.back_x hmem b₂'
        exact ⟨a₂', (ih hL hsig ha).mpr hb⟩
    · simp only [Formula.satisfies_ex_y]
      constructor
      · rintro ⟨a₂, ha⟩
        obtain ⟨b₂, hb⟩ := hB.forth_y hmem a₂
        exact ⟨b₂, (ih hL hsig hb).mp ha⟩
      · rintro ⟨b₂, hb⟩
        obtain ⟨a₂, ha⟩ := hB.back_y hmem b₂
        exact ⟨a₂, (ih hL hsig ha).mpr hb⟩

/-- Converse relation `B.inv` of an `(L, σ)`-bisimulation is an `(L, σ)`-bisimulation. -/
theorem inv (hB : IsBisimulation L σ M₁ M₂ B) :
    IsBisimulation L σ M₂ M₁ B.inv := by
  intro b₁ b₁' a₁ a₁' hmem
  rw [SetRel.mem_inv] at hmem
  refine ⟨(hB.litEquiv hmem).symm, ?_, ?_, ?_, ?_⟩
  · intro b₂'; obtain ⟨a₂', ha⟩ := hB.back_x hmem b₂'; exact ⟨a₂', SetRel.mem_inv.mpr ha⟩
  · intro a₂'; obtain ⟨b₂', hb⟩ := hB.forth_x hmem a₂'; exact ⟨b₂', SetRel.mem_inv.mpr hb⟩
  · intro b₂; obtain ⟨a₂, ha⟩ := hB.back_y hmem b₂; exact ⟨a₂, SetRel.mem_inv.mpr ha⟩
  · intro a₂; obtain ⟨b₂, hb⟩ := hB.forth_y hmem a₂; exact ⟨b₂, SetRel.mem_inv.mpr hb⟩

/-- Relational composition of two `(L, σ)`-bisimulations is an `(L, σ)`-bisimulation. -/
theorem comp {B₁₂ : SetRel (M₁.A × M₁.A) (M₂.A × M₂.A)}
    {B₂₃ : SetRel (M₂.A × M₂.A) (M₃.A × M₃.A)}
    (h₁₂ : IsBisimulation L σ M₁ M₂ B₁₂) (h₂₃ : IsBisimulation L σ M₂ M₃ B₂₃) :
    IsBisimulation L σ M₁ M₃ (B₁₂.comp B₂₃) := by
  intro a₁ a₁' c₁ c₁' hmem
  rcases SetRel.mem_comp.mp hmem with ⟨⟨b₁, b₁'⟩, h₁, h₂⟩
  refine ⟨(h₁₂.litEquiv h₁).trans (h₂₃.litEquiv h₂), ?_, ?_, ?_, ?_⟩
  · intro a₂'
    obtain ⟨b₂', hb⟩ := h₁₂.forth_x h₁ a₂'
    obtain ⟨c₂', hc⟩ := h₂₃.forth_x h₂ b₂'
    exact ⟨c₂', SetRel.mem_comp.mpr ⟨(b₁, b₂'), hb, hc⟩⟩
  · intro c₂'
    obtain ⟨b₂', hb⟩ := h₂₃.back_x h₂ c₂'
    obtain ⟨a₂', ha⟩ := h₁₂.back_x h₁ b₂'
    exact ⟨a₂', SetRel.mem_comp.mpr ⟨(b₁, b₂'), ha, hb⟩⟩
  · intro a₂
    obtain ⟨b₂, hb⟩ := h₁₂.forth_y h₁ a₂
    obtain ⟨c₂, hc⟩ := h₂₃.forth_y h₂ b₂
    exact ⟨c₂, SetRel.mem_comp.mpr ⟨(b₂, b₁'), hb, hc⟩⟩
  · intro c₂
    obtain ⟨b₂, hb⟩ := h₂₃.back_y h₂ c₂
    obtain ⟨a₂, ha⟩ := h₁₂.back_y h₁ b₂
    exact ⟨a₂, SetRel.mem_comp.mpr ⟨(b₂, b₁'), ha, hb⟩⟩

/-- Restricting the signature subset preserves `IsBisimulation`. -/
theorem mono_sig {σ' : Set P} (hsub : σ' ⊆ σ) (hB : IsBisimulation L σ M₁ M₂ B) :
    IsBisimulation L σ' M₁ M₂ B :=
  fun _ _ _ _ hmem ↦
    ⟨(hB.litEquiv hmem).mono_sig hsub, hB.forth_x hmem, hB.back_x hmem,
      hB.forth_y hmem, hB.back_y hmem⟩

/-- Every `.full`-bisimulation is an `.eqFree`-bisimulation. -/
theorem toEqFree (hB : IsBisimulation .full σ M₁ M₂ B) :
    IsBisimulation .eqFree σ M₁ M₂ B :=
  fun _ _ _ _ hmem ↦
    ⟨(hB.litEquiv hmem).toEqFree, hB.forth_x hmem, hB.back_x hmem,
      hB.forth_y hmem, hB.back_y hmem⟩

/-- Every `.eqFree`-bisimulation is an `.eqSubstFree`-bisimulation. -/
theorem toEqSubstFree (hB : IsBisimulation .eqFree σ M₁ M₂ B) :
    IsBisimulation .eqSubstFree σ M₁ M₂ B :=
  fun _ _ _ _ hmem ↦
    ⟨(hB.litEquiv hmem).toEqSubstFree, hB.forth_x hmem, hB.back_x hmem,
      hB.forth_y hmem, hB.back_y hmem⟩

/-- The equivalence closure (`Relation.EqvGen`) of a self-bisimulation on `M` is again a
self-bisimulation on `M`. -/
theorem eqvGen {M : BinStructure.{u, w} P} {B : SetRel (M.A × M.A) (M.A × M.A)}
    (hB : IsBisimulation L σ M M B) :
    IsBisimulation L σ M M {p | Relation.EqvGen (fun x y ↦ (x, y) ∈ B) p.1 p.2} := by
  let R : (M.A × M.A) → (M.A × M.A) → Prop := fun x y ↦ (x, y) ∈ B
  have hmain : ∀ x y : M.A × M.A, Relation.EqvGen R x y →
      LitEquiv L σ M x.1 x.2 M y.1 y.2 ∧
      (∀ a₂' : M.A, ∃ b₂' : M.A, Relation.EqvGen R (x.1, a₂') (y.1, b₂')) ∧
      (∀ b₂' : M.A, ∃ a₂' : M.A, Relation.EqvGen R (x.1, a₂') (y.1, b₂')) ∧
      (∀ a₂ : M.A, ∃ b₂ : M.A, Relation.EqvGen R (a₂, x.2) (b₂, y.2)) ∧
      (∀ b₂ : M.A, ∃ a₂ : M.A, Relation.EqvGen R (a₂, x.2) (b₂, y.2)) := by
    intro x y hxy
    induction hxy with
    | rel u v huv =>
      refine ⟨hB.litEquiv huv, ?_, ?_, ?_, ?_⟩
      · intro a₂'; obtain ⟨b₂', hb⟩ := hB.forth_x huv a₂'; exact ⟨b₂', Relation.EqvGen.rel _ _ hb⟩
      · intro b₂'; obtain ⟨a₂', ha⟩ := hB.back_x huv b₂'; exact ⟨a₂', Relation.EqvGen.rel _ _ ha⟩
      · intro a₂; obtain ⟨b₂, hb⟩ := hB.forth_y huv a₂; exact ⟨b₂, Relation.EqvGen.rel _ _ hb⟩
      · intro b₂; obtain ⟨a₂, ha⟩ := hB.back_y huv b₂; exact ⟨a₂, Relation.EqvGen.rel _ _ ha⟩
    | refl u =>
      refine ⟨LitEquiv.refl L σ M u.1 u.2,
        fun a₂' ↦ ⟨a₂', Relation.EqvGen.refl _⟩,
        fun b₂' ↦ ⟨b₂', Relation.EqvGen.refl _⟩,
        fun a₂ ↦ ⟨a₂, Relation.EqvGen.refl _⟩,
        fun b₂ ↦ ⟨b₂, Relation.EqvGen.refl _⟩⟩
    | symm u v _ ih =>
      rcases ih with ⟨hlit, hfx, hbx, hfy, hby⟩
      refine ⟨hlit.symm, ?_, ?_, ?_, ?_⟩
      · intro a₂'; obtain ⟨b₂', hb⟩ := hbx a₂'; exact ⟨b₂', Relation.EqvGen.symm _ _ hb⟩
      · intro b₂'; obtain ⟨a₂', ha⟩ := hfx b₂'; exact ⟨a₂', Relation.EqvGen.symm _ _ ha⟩
      · intro a₂; obtain ⟨b₂, hb⟩ := hby a₂; exact ⟨b₂, Relation.EqvGen.symm _ _ hb⟩
      · intro b₂; obtain ⟨a₂, ha⟩ := hfy b₂; exact ⟨a₂, Relation.EqvGen.symm _ _ ha⟩
    | trans u v z _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨hlit₁, hfx₁, hbx₁, hfy₁, hby₁⟩
      rcases ih₂ with ⟨hlit₂, hfx₂, hbx₂, hfy₂, hby₂⟩
      refine ⟨hlit₁.trans hlit₂, ?_, ?_, ?_, ?_⟩
      · intro a₂'
        obtain ⟨m₂', hm⟩ := hfx₁ a₂'
        obtain ⟨c₂', hc⟩ := hfx₂ m₂'
        exact ⟨c₂', Relation.EqvGen.trans _ _ _ hm hc⟩
      · intro c₂'
        obtain ⟨m₂', hm⟩ := hbx₂ c₂'
        obtain ⟨a₂', ha⟩ := hbx₁ m₂'
        exact ⟨a₂', Relation.EqvGen.trans _ _ _ ha hm⟩
      · intro a₂
        obtain ⟨m₂, hm⟩ := hfy₁ a₂
        obtain ⟨c₂, hc⟩ := hfy₂ m₂
        exact ⟨c₂, Relation.EqvGen.trans _ _ _ hm hc⟩
      · intro c₂
        obtain ⟨m₂, hm⟩ := hby₂ c₂
        obtain ⟨a₂, ha⟩ := hby₁ m₂
        exact ⟨a₂, Relation.EqvGen.trans _ _ _ ha hm⟩
  exact fun a₁ a₁' b₁ b₁' hmem ↦ hmain (a₁, a₁') (b₁, b₁') hmem

end IsBisimulation

/-- The identity relation `SetRel.id` on `M.A × M.A` is an `(L, σ)`-bisimulation. -/
theorem isBisimulation_id {P : Type u} (L : Fragment) (σ : Set P) (M : BinStructure.{u, w} P) :
    IsBisimulation L σ M M SetRel.id := by
  intro a₁ a₁' b₁ b₁' hmem
  rw [SetRel.mem_id] at hmem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmem
  refine ⟨LitEquiv.refl L σ M a₁ a₁',
    fun a₂' ↦ ⟨a₂', SetRel.mem_id.mpr rfl⟩,
    fun b₂' ↦ ⟨b₂', SetRel.mem_id.mpr rfl⟩,
    fun a₂ ↦ ⟨a₂, SetRel.mem_id.mpr rfl⟩,
    fun b₂ ↦ ⟨b₂, SetRel.mem_id.mpr rfl⟩⟩

/-- The union of any family of `(L, σ)`-bisimulations is an `(L, σ)`-bisimulation. -/
theorem isBisimulation_sUnion {P : Type u} (L : Fragment) (σ : Set P)
    (M₁ : BinStructure.{u, w₁} P) (M₂ : BinStructure.{u, w₂} P)
    (ℱ : Set (SetRel (M₁.A × M₁.A) (M₂.A × M₂.A)))
    (hℱ : ∀ B ∈ ℱ, IsBisimulation L σ M₁ M₂ B) :
    IsBisimulation L σ M₁ M₂ (⋃₀ ℱ) := by
  intro a₁ a₁' b₁ b₁' hmem
  rcases Set.mem_sUnion.mp hmem with ⟨B, hBℱ, hmemB⟩
  have hB := hℱ B hBℱ
  refine ⟨hB.litEquiv hmemB, ?_, ?_, ?_, ?_⟩
  · intro a₂'
    obtain ⟨b₂', hb⟩ := hB.forth_x hmemB a₂'
    exact ⟨b₂', Set.mem_sUnion.mpr ⟨B, hBℱ, hb⟩⟩
  · intro b₂'
    obtain ⟨a₂', ha⟩ := hB.back_x hmemB b₂'
    exact ⟨a₂', Set.mem_sUnion.mpr ⟨B, hBℱ, ha⟩⟩
  · intro a₂
    obtain ⟨b₂, hb⟩ := hB.forth_y hmemB a₂
    exact ⟨b₂, Set.mem_sUnion.mpr ⟨B, hBℱ, hb⟩⟩
  · intro b₂
    obtain ⟨a₂, ha⟩ := hB.back_y hmemB b₂
    exact ⟨a₂, Set.mem_sUnion.mpr ⟨B, hBℱ, ha⟩⟩

/-- Indexed union of `(L, σ)`-bisimulations is an `(L, σ)`-bisimulation. -/
theorem isBisimulation_iUnion {P : Type u} {ι : Sort*} (L : Fragment) (σ : Set P)
    (M₁ : BinStructure.{u, w₁} P) (M₂ : BinStructure.{u, w₂} P)
    (B : ι → SetRel (M₁.A × M₁.A) (M₂.A × M₂.A))
    (hB : ∀ i, IsBisimulation L σ M₁ M₂ (B i)) :
    IsBisimulation L σ M₁ M₂ (⋃ i, B i) :=
  isBisimulation_sUnion L σ M₁ M₂ (Set.range B) (by rintro _ ⟨i, rfl⟩; exact hB i)

/-- The greatest `(L, σ)`-bisimulation between `M₁` and `M₂`. -/
def greatestBisimulation {P : Type u} (L : Fragment) (σ : Set P)
    (M₁ : BinStructure.{u, w₁} P) (M₂ : BinStructure.{u, w₂} P) :
    SetRel (M₁.A × M₁.A) (M₂.A × M₂.A) :=
  ⋃₀ {B | IsBisimulation L σ M₁ M₂ B}

/-- Definitional expansion of `greatestBisimulation`. -/
lemma greatestBisimulation_def {P : Type u} (L : Fragment) (σ : Set P)
    (M₁ : BinStructure.{u, w₁} P) (M₂ : BinStructure.{u, w₂} P) :
    greatestBisimulation L σ M₁ M₂ = ⋃₀ {B | IsBisimulation L σ M₁ M₂ B} := by rfl

/-- `greatestBisimulation L σ M₁ M₂` is itself an `(L, σ)`-bisimulation. -/
theorem isBisimulation_greatestBisimulation {P : Type u} (L : Fragment) (σ : Set P)
    (M₁ : BinStructure.{u, w₁} P) (M₂ : BinStructure.{u, w₂} P) :
    IsBisimulation L σ M₁ M₂ (greatestBisimulation L σ M₁ M₂) :=
  isBisimulation_sUnion L σ M₁ M₂ {B | IsBisimulation L σ M₁ M₂ B} fun _ h ↦ h

/-- Pair `(M₁, a₁, a₁')` is `(L, σ)`-bisimilar to `(M₂, b₁, b₁')` if some `(L, σ)`-bisimulation
relates `(a₁, a₁')` to `(b₁, b₁')`. -/
def Bisimilar {P : Type u} (L : Fragment) (σ : Set P)
    (M₁ : BinStructure.{u, w₁} P) (a₁ a₁' : M₁.A)
    (M₂ : BinStructure.{u, w₂} P) (b₁ b₁' : M₂.A) : Prop :=
  ∃ B : SetRel (M₁.A × M₁.A) (M₂.A × M₂.A),
    IsBisimulation L σ M₁ M₂ B ∧ ((a₁, a₁'), (b₁, b₁')) ∈ B

/-- Definitional expansion of `Bisimilar`. -/
lemma bisimilar_def {P : Type u} (L : Fragment) (σ : Set P)
    (M₁ : BinStructure.{u, w₁} P) (a₁ a₁' : M₁.A)
    (M₂ : BinStructure.{u, w₂} P) (b₁ b₁' : M₂.A) :
    Bisimilar L σ M₁ a₁ a₁' M₂ b₁ b₁' =
      (∃ B : SetRel (M₁.A × M₁.A) (M₂.A × M₂.A),
        IsBisimulation L σ M₁ M₂ B ∧ ((a₁, a₁'), (b₁, b₁')) ∈ B) := by rfl

/-- Unfolding characterization of `Bisimilar`. -/
theorem bisimilar_iff {P : Type u} {L : Fragment} {σ : Set P}
    {M₁ : BinStructure.{u, w₁} P} {a₁ a₁' : M₁.A}
    {M₂ : BinStructure.{u, w₂} P} {b₁ b₁' : M₂.A} :
    Bisimilar L σ M₁ a₁ a₁' M₂ b₁ b₁' ↔
      ∃ B : SetRel (M₁.A × M₁.A) (M₂.A × M₂.A),
        IsBisimulation L σ M₁ M₂ B ∧ ((a₁, a₁'), (b₁, b₁')) ∈ B := Iff.rfl

/-- Membership in `greatestBisimulation` characterizes `Bisimilar`. -/
@[simp]
theorem mem_greatestBisimulation_iff {P : Type u} {L : Fragment} {σ : Set P}
    {M₁ : BinStructure.{u, w₁} P} {a₁ a₁' : M₁.A}
    {M₂ : BinStructure.{u, w₂} P} {b₁ b₁' : M₂.A} :
    ((a₁, a₁'), (b₁, b₁')) ∈ greatestBisimulation L σ M₁ M₂ ↔
      Bisimilar L σ M₁ a₁ a₁' M₂ b₁ b₁' := by
  simp [greatestBisimulation_def, bisimilar_iff]

/-- Pair `(M₁, a₁, a₁')` and `(M₂, b₁, b₁')` satisfy the same `(L, σ)`-formulas. -/
def FormulaEquiv {P : Type u} (L : Fragment) (σ : Set P)
    (M₁ : BinStructure.{u, w₁} P) (a₁ a₁' : M₁.A)
    (M₂ : BinStructure.{u, w₂} P) (b₁ b₁' : M₂.A) : Prop :=
  ∀ φ : Formula P, φ.InFragment L → φ.sigSet ⊆ σ →
    (φ.Satisfies M₁ a₁ a₁' ↔ φ.Satisfies M₂ b₁ b₁')

/-- Definitional expansion of `FormulaEquiv`. -/
lemma formulaEquiv_def {P : Type u} (L : Fragment) (σ : Set P)
    (M₁ : BinStructure.{u, w₁} P) (a₁ a₁' : M₁.A)
    (M₂ : BinStructure.{u, w₂} P) (b₁ b₁' : M₂.A) :
    FormulaEquiv L σ M₁ a₁ a₁' M₂ b₁ b₁' =
      (∀ φ : Formula P, φ.InFragment L → φ.sigSet ⊆ σ →
        (φ.Satisfies M₁ a₁ a₁' ↔ φ.Satisfies M₂ b₁ b₁')) := by rfl

/-- Unfolding characterization of `FormulaEquiv`. -/
theorem formulaEquiv_iff {P : Type u} {L : Fragment} {σ : Set P}
    {M₁ : BinStructure.{u, w₁} P} {a₁ a₁' : M₁.A}
    {M₂ : BinStructure.{u, w₂} P} {b₁ b₁' : M₂.A} :
    FormulaEquiv L σ M₁ a₁ a₁' M₂ b₁ b₁' ↔
      ∀ φ : Formula P, φ.InFragment L → φ.sigSet ⊆ σ →
        (φ.Satisfies M₁ a₁ a₁' ↔ φ.Satisfies M₂ b₁ b₁') := Iff.rfl

/-- Bisimilar pairs are `(L, σ)`-formula equivalent. -/
theorem Bisimilar.formulaEquiv {P : Type u} {L : Fragment} {σ : Set P}
    {M₁ : BinStructure.{u, w₁} P} {a₁ a₁' : M₁.A}
    {M₂ : BinStructure.{u, w₂} P} {b₁ b₁' : M₂.A}
    (h : Bisimilar L σ M₁ a₁ a₁' M₂ b₁ b₁') :
    FormulaEquiv L σ M₁ a₁ a₁' M₂ b₁ b₁' := by
  rcases h with ⟨B, hB, hmem⟩
  exact fun _ hL hsig ↦ hB.satisfies_iff hL hsig hmem

/-- `FormulaEquiv` implies `LitEquiv`. -/
theorem FormulaEquiv.litEquiv {P : Type u} {L : Fragment} {σ : Set P}
    {M₁ : BinStructure.{u, w₁} P} {a₁ a₁' : M₁.A}
    {M₂ : BinStructure.{u, w₂} P} {b₁ b₁' : M₂.A}
    (h : FormulaEquiv L σ M₁ a₁ a₁' M₂ b₁ b₁') :
    LitEquiv L σ M₁ a₁ a₁' M₂ b₁ b₁' :=
  fun a hL hsig ↦ h (.atom a) ((Formula.inFragment_atom L a).mpr hL) hsig

/-! ### 2. Equivalence Properties, Universe Lifting, and Fragment Hierarchy -/

/-- Reflexivity of `Bisimilar`. -/
theorem Bisimilar.refl {P : Type u} (L : Fragment) (σ : Set P)
    (M : BinStructure.{u, w} P) (a₁ a₁' : M.A) :
    Bisimilar L σ M a₁ a₁' M a₁ a₁' :=
  ⟨SetRel.id, isBisimulation_id L σ M, SetRel.mem_id.mpr rfl⟩

/-- Symmetry of `Bisimilar`. -/
theorem Bisimilar.symm {P : Type u} {L : Fragment} {σ : Set P}
    {M₁ : BinStructure.{u, w₁} P} {a₁ a₁' : M₁.A}
    {M₂ : BinStructure.{u, w₂} P} {b₁ b₁' : M₂.A}
    (h : Bisimilar L σ M₁ a₁ a₁' M₂ b₁ b₁') :
    Bisimilar L σ M₂ b₁ b₁' M₁ a₁ a₁' := by
  rcases h with ⟨B, hB, hmem⟩
  exact ⟨B.inv, hB.inv, SetRel.mem_inv.mpr hmem⟩

/-- Transitivity of `Bisimilar`. -/
theorem Bisimilar.trans {P : Type u} {L : Fragment} {σ : Set P}
    {M₁ : BinStructure.{u, w₁} P} {a₁ a₁' : M₁.A}
    {M₂ : BinStructure.{u, w₂} P} {b₁ b₁' : M₂.A}
    {M₃ : BinStructure.{u, w₃} P} {c₁ c₁' : M₃.A}
    (h₁₂ : Bisimilar L σ M₁ a₁ a₁' M₂ b₁ b₁')
    (h₂₃ : Bisimilar L σ M₂ b₁ b₁' M₃ c₁ c₁') :
    Bisimilar L σ M₁ a₁ a₁' M₃ c₁ c₁' := by
  rcases h₁₂ with ⟨B₁₂, hB₁₂, hm₁₂⟩
  rcases h₂₃ with ⟨B₂₃, hB₂₃, hm₂₃⟩
  exact ⟨B₁₂.comp B₂₃, hB₁₂.comp hB₂₃, SetRel.mem_comp.mpr ⟨(b₁, b₁'), hm₁₂, hm₂₃⟩⟩

/-- On a fixed model `M`, `(L, σ)`-bisimilarity on `M.A × M.A` forms an `Equivalence`. -/
theorem bisimilar_equivalence {P : Type u} (L : Fragment) (σ : Set P)
    (M : BinStructure.{u, w} P) :
    Equivalence (fun p q : M.A × M.A ↦ Bisimilar L σ M p.1 p.2 M q.1 q.2) where
  refl p := Bisimilar.refl L σ M p.1 p.2
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- Universe lifting a model `M` to `M.ulift` preserves bisimilarity at every pair. -/
theorem Bisimilar.ulift {P : Type u} (L : Fragment) (σ : Set P)
    (M : BinStructure.{u, w} P) (a₁ a₁' : M.A) :
    Bisimilar L σ M a₁ a₁' (M.ulift.{u, w, w₁}) (ULift.up a₁) (ULift.up a₁') := by
  let B : SetRel (M.A × M.A) ((M.ulift.{u, w, w₁}).A × (M.ulift.{u, w, w₁}).A) :=
    {p | p.2.1 = ULift.up p.1.1 ∧ p.2.2 = ULift.up p.1.2}
  refine ⟨B, ?_, rfl, rfl⟩
  intro x₁ x₁' y₁ y₁' hmem
  rcases hmem with ⟨hy, hx⟩
  dsimp only [B] at hy hx
  subst hy; subst hx
  refine ⟨fun a _ _ ↦ (Atom.satisfies_ulift_iff M a x₁ x₁').symm, ?_, ?_, ?_, ?_⟩
  · intro a₂'; exact ⟨ULift.up a₂', rfl, rfl⟩
  · rintro ⟨b₂'⟩; exact ⟨b₂', rfl, rfl⟩
  · intro a₂; exact ⟨ULift.up a₂, rfl, rfl⟩
  · rintro ⟨b₂⟩; exact ⟨b₂, rfl, rfl⟩

/-- Restricting the signature subset preserves `Bisimilar`. -/
theorem Bisimilar.mono_sig {P : Type u} {L : Fragment} {σ σ' : Set P}
    (hsub : σ' ⊆ σ) {M₁ : BinStructure.{u, w₁} P} {a₁ a₁' : M₁.A}
    {M₂ : BinStructure.{u, w₂} P} {b₁ b₁' : M₂.A}
    (h : Bisimilar L σ M₁ a₁ a₁' M₂ b₁ b₁') :
    Bisimilar L σ' M₁ a₁ a₁' M₂ b₁ b₁' := by
  rcases h with ⟨B, hB, hmem⟩
  exact ⟨B, hB.mono_sig hsub, hmem⟩

/-- Full bisimilarity implies equality-free bisimilarity. -/
theorem Bisimilar.toEqFree {P : Type u} {σ : Set P}
    {M₁ : BinStructure.{u, w₁} P} {a₁ a₁' : M₁.A}
    {M₂ : BinStructure.{u, w₂} P} {b₁ b₁' : M₂.A}
    (h : Bisimilar .full σ M₁ a₁ a₁' M₂ b₁ b₁') :
    Bisimilar .eqFree σ M₁ a₁ a₁' M₂ b₁ b₁' := by
  rcases h with ⟨B, hB, hmem⟩
  exact ⟨B, hB.toEqFree, hmem⟩

/-- Equality-free bisimilarity implies equality- and substitution-free bisimilarity. -/
theorem Bisimilar.toEqSubstFree {P : Type u} {σ : Set P}
    {M₁ : BinStructure.{u, w₁} P} {a₁ a₁' : M₁.A}
    {M₂ : BinStructure.{u, w₂} P} {b₁ b₁' : M₂.A}
    (h : Bisimilar .eqFree σ M₁ a₁ a₁' M₂ b₁ b₁') :
    Bisimilar .eqSubstFree σ M₁ a₁ a₁' M₂ b₁ b₁' := by
  rcases h with ⟨B, hB, hmem⟩
  exact ⟨B, hB.toEqSubstFree, hmem⟩

/-- Restricting the signature subset preserves `FormulaEquiv`. -/
theorem FormulaEquiv.mono_sig {P : Type u} {L : Fragment} {σ σ' : Set P}
    (hsub : σ' ⊆ σ) {M₁ : BinStructure.{u, w₁} P} {a₁ a₁' : M₁.A}
    {M₂ : BinStructure.{u, w₂} P} {b₁ b₁' : M₂.A}
    (h : FormulaEquiv L σ M₁ a₁ a₁' M₂ b₁ b₁') :
    FormulaEquiv L σ' M₁ a₁ a₁' M₂ b₁ b₁' :=
  fun φ hL hsig ↦ h φ hL (hsig.trans hsub)

/-- Full formula equivalence implies equality-free formula equivalence. -/
theorem FormulaEquiv.toEqFree {P : Type u} {σ : Set P}
    {M₁ : BinStructure.{u, w₁} P} {a₁ a₁' : M₁.A}
    {M₂ : BinStructure.{u, w₂} P} {b₁ b₁' : M₂.A}
    (h : FormulaEquiv .full σ M₁ a₁ a₁' M₂ b₁ b₁') :
    FormulaEquiv .eqFree σ M₁ a₁ a₁' M₂ b₁ b₁' :=
  fun φ hL hsig ↦ h φ hL.toFull hsig

/-- Equality-free formula equivalence implies equality- and substitution-free formula
equivalence. -/
theorem FormulaEquiv.toEqSubstFree {P : Type u} {σ : Set P}
    {M₁ : BinStructure.{u, w₁} P} {a₁ a₁' : M₁.A}
    {M₂ : BinStructure.{u, w₂} P} {b₁ b₁' : M₂.A}
    (h : FormulaEquiv .eqFree σ M₁ a₁ a₁' M₂ b₁ b₁') :
    FormulaEquiv .eqSubstFree σ M₁ a₁ a₁' M₂ b₁ b₁' :=
  fun φ hL hsig ↦ h φ hL.toEqFree hsig

/-! ### 3. Bisimulation Consistency and Soundness Against Interpolation -/

/-- Two formulas `φ` and `ψ` are `(L, σ)`-bisimulation consistent if there exist models
`M₁, M₂ : BinStructure.{u, u} P` with `(L, σ)`-bisimilar pairs satisfying `φ` and `ψ`
respectively. -/
def BisimConsistentIn {P : Type u} (L : Fragment) (σ : Set P) (φ ψ : Formula P) : Prop :=
  ∃ (M₁ M₂ : BinStructure.{u, u} P) (a₁ a₁' : M₁.A) (b₁ b₁' : M₂.A),
    Bisimilar L σ M₁ a₁ a₁' M₂ b₁ b₁' ∧ φ.Satisfies M₁ a₁ a₁' ∧ ψ.Satisfies M₂ b₁ b₁'

/-- Definitional expansion of `BisimConsistentIn`. -/
lemma bisimConsistentIn_def {P : Type u} (L : Fragment) (σ : Set P) (φ ψ : Formula P) :
    BisimConsistentIn L σ φ ψ =
      (∃ (M₁ M₂ : BinStructure.{u, u} P) (a₁ a₁' : M₁.A) (b₁ b₁' : M₂.A),
        Bisimilar L σ M₁ a₁ a₁' M₂ b₁ b₁' ∧
        φ.Satisfies M₁ a₁ a₁' ∧ ψ.Satisfies M₂ b₁ b₁') := by rfl

/-- Unfolding characterization of `BisimConsistentIn`. -/
theorem bisimConsistentIn_iff {P : Type u} {L : Fragment} {σ : Set P} {φ ψ : Formula P} :
    BisimConsistentIn L σ φ ψ ↔
      ∃ (M₁ M₂ : BinStructure.{u, u} P) (a₁ a₁' : M₁.A) (b₁ b₁' : M₂.A),
        Bisimilar L σ M₁ a₁ a₁' M₂ b₁ b₁' ∧
        φ.Satisfies M₁ a₁ a₁' ∧ ψ.Satisfies M₂ b₁ b₁' := Iff.rfl

/-- Construct `BisimConsistentIn` from small (`Type 0`) binary models via `BinStructure.ulift`. -/
theorem bisimConsistentIn_of_type0 {P : Type u} {L : Fragment} {σ : Set P} {φ ψ : Formula P}
    {M₁ M₂ : BinStructure.{u, 0} P} {a₁ a₁' : M₁.A} {b₁ b₁' : M₂.A}
    (hBis : Bisimilar L σ M₁ a₁ a₁' M₂ b₁ b₁')
    (hφ : φ.Satisfies M₁ a₁ a₁') (hψ : ψ.Satisfies M₂ b₁ b₁') :
    BisimConsistentIn L σ φ ψ := by
  refine ⟨M₁.ulift.{u, 0, u}, M₂.ulift.{u, 0, u}, ULift.up a₁, ULift.up a₁',
    ULift.up b₁, ULift.up b₁', ?_, ?_, ?_⟩
  · exact (Bisimilar.ulift L σ M₁ a₁ a₁').symm.trans
      (hBis.trans (Bisimilar.ulift L σ M₂ b₁ b₁'))
  · exact (Formula.satisfies_ulift_iff.{u, 0, u} M₁ φ a₁ a₁').mpr hφ
  · exact (Formula.satisfies_ulift_iff.{u, 0, u} M₂ ψ b₁ b₁').mpr hψ

/-- Symmetry of `BisimConsistentIn`. -/
theorem BisimConsistentIn.symm {P : Type u} {L : Fragment} {σ : Set P} {φ ψ : Formula P}
    (h : BisimConsistentIn L σ φ ψ) : BisimConsistentIn L σ ψ φ := by
  rcases h with ⟨M₁, M₂, a₁, a₁', b₁, b₁', hBis, hφ, hψ⟩
  exact ⟨M₂, M₁, b₁, b₁', a₁, a₁', hBis.symm, hψ, hφ⟩

/-- Restricting the signature weakens `BisimConsistentIn`. -/
theorem BisimConsistentIn.mono_sig {P : Type u} {L : Fragment} {σ σ' : Set P}
    (hsub : σ' ⊆ σ) {φ ψ : Formula P} (h : BisimConsistentIn L σ φ ψ) :
    BisimConsistentIn L σ' φ ψ := by
  rcases h with ⟨M₁, M₂, a₁, a₁', b₁, b₁', hBis, hφ, hψ⟩
  exact ⟨M₁, M₂, a₁, a₁', b₁, b₁', hBis.mono_sig hsub, hφ, hψ⟩

/-- `.full`-bisimulation consistency implies `.eqFree`-bisimulation consistency. -/
theorem BisimConsistentIn.toEqFree {P : Type u} {σ : Set P} {φ ψ : Formula P}
    (h : BisimConsistentIn .full σ φ ψ) : BisimConsistentIn .eqFree σ φ ψ := by
  rcases h with ⟨M₁, M₂, a₁, a₁', b₁, b₁', hBis, hφ, hψ⟩
  exact ⟨M₁, M₂, a₁, a₁', b₁, b₁', hBis.toEqFree, hφ, hψ⟩

/-- `.eqFree`-bisimulation consistency implies `.eqSubstFree`-bisimulation consistency. -/
theorem BisimConsistentIn.toEqSubstFree {P : Type u} {σ : Set P} {φ ψ : Formula P}
    (h : BisimConsistentIn .eqFree σ φ ψ) : BisimConsistentIn .eqSubstFree σ φ ψ := by
  rcases h with ⟨M₁, M₂, a₁, a₁', b₁, b₁', hBis, hφ, hψ⟩
  exact ⟨M₁, M₂, a₁, a₁', b₁, b₁', hBis.toEqSubstFree, hφ, hψ⟩

/-- Soundness direction: if `φ` and `ψ` admit an `L`-interpolant and `φ.sigSet ∩ ψ.sigSet ⊆ σ`,
then `φ` and `¬ψ` cannot be `(L, σ)`-bisimulation consistent. -/
theorem HasInterpolantIn.not_bisimConsistentIn {P : Type u} {L : Fragment} {σ : Set P}
    {φ ψ : Formula P} (hInterp : HasInterpolantIn L φ ψ) (hsub : φ.sigSet ∩ ψ.sigSet ⊆ σ) :
    ¬ BisimConsistentIn L σ φ ψ.neg := by
  rintro ⟨M₁, M₂, a₁, a₁', b₁, b₁', hBis, hφ, hnegψ⟩
  rcases hInterp with ⟨χ, hχL, hχsig, hφχ, hχψ⟩
  have hχ₁ : χ.Satisfies M₁ a₁ a₁' :=
    (Formula.satisfies_imp M₁ a₁ a₁' φ χ).mp (hφχ M₁ a₁ a₁') hφ
  have hχ₂ : χ.Satisfies M₂ b₁ b₁' :=
    (hBis.formulaEquiv χ hχL (hχsig.trans hsub)).mp hχ₁
  have hψ₂ : ψ.Satisfies M₂ b₁ b₁' :=
    (Formula.satisfies_imp M₂ b₁ b₁' χ ψ).mp (hχψ M₂ b₁ b₁') hχ₂
  exact (Formula.satisfies_neg M₂ b₁ b₁' ψ).mp hnegψ hψ₂

/-- Soundness corollary specialized to `σ = φ.sigSet ∩ ψ.sigSet`. -/
theorem HasInterpolantIn.not_bisimConsistentIn_inter {P : Type u} {L : Fragment}
    {φ ψ : Formula P} (hInterp : HasInterpolantIn L φ ψ) :
    ¬ BisimConsistentIn L (φ.sigSet ∩ ψ.sigSet) φ ψ.neg :=
  hInterp.not_bisimConsistentIn Set.Subset.rfl

/-- Soundness against explicit definability: if `ψ` has an explicit `(L, σ)`-definition modulo
`φ`, then `φ ∧ ψ` and `φ ∧ ¬ψ` cannot be `(L, σ)`-bisimulation consistent. -/
theorem HasExplicitDefIn.not_bisimConsistentIn {P : Type u} {L : Fragment} {σ : Set P}
    {φ ψ : Formula P} (hDef : HasExplicitDefIn L σ φ ψ) :
    ¬ BisimConsistentIn L σ (φ.and ψ) (φ.and ψ.neg) := by
  rintro ⟨M₁, M₂, a₁, a₁', b₁, b₁', hBis, h₁, h₂⟩
  rcases hDef with ⟨χ, hχL, hχsig, hv⟩
  have h₁' := (Formula.satisfies_and M₁ a₁ a₁' φ ψ).mp h₁
  have h₂' := (Formula.satisfies_and M₂ b₁ b₁' φ ψ.neg).mp h₂
  have hiff₁ : ψ.Satisfies M₁ a₁ a₁' ↔ χ.Satisfies M₁ a₁ a₁' :=
    (Formula.satisfies_iff M₁ a₁ a₁' ψ χ).mp
      ((Formula.satisfies_imp M₁ a₁ a₁' φ (ψ.iff χ)).mp (hv M₁ a₁ a₁') h₁'.1)
  have hχ₁ : χ.Satisfies M₁ a₁ a₁' := hiff₁.mp h₁'.2
  have hχ₂ : χ.Satisfies M₂ b₁ b₁' := (hBis.formulaEquiv χ hχL hχsig).mp hχ₁
  have hiff₂ : ψ.Satisfies M₂ b₁ b₁' ↔ χ.Satisfies M₂ b₁ b₁' :=
    (Formula.satisfies_iff M₂ b₁ b₁' ψ χ).mp
      ((Formula.satisfies_imp M₂ b₁ b₁' φ (ψ.iff χ)).mp (hv M₂ b₁ b₁') h₂'.1)
  exact (Formula.satisfies_neg M₂ b₁ b₁' ψ).mp h₂'.2 (hiff₂.mpr hχ₂)

/-! ### 4. Non-Vacuity and Fragment Separation Witnesses -/

/-- Non-vacuity witness: there exist bisimilar and non-bisimilar pairs over `Unit`. -/
theorem exists_bisimilar_and_not_bisimilar :
    ∃ (M₁ : BinStructure.{0, 0} Unit) (M₂ : BinStructure.{0, 0} Unit) (a₁ a₁' : M₁.A)
      (b₁ b₁' c₁ c₁' : M₂.A),
      Bisimilar .full Set.univ M₁ a₁ a₁' M₂ b₁ b₁' ∧
      ¬ Bisimilar .full Set.univ M₁ a₁ a₁' M₂ c₁ c₁' := by
  let M : BinStructure.{0, 0} Unit :=
    { A := Bool, nonemptyA := ⟨false⟩, interp := fun _ ↦ {(a, _) | a = true} }
  refine ⟨M, M.ulift.{0, 0, 0}, true, false, ULift.up true, ULift.up false,
    ULift.up false, ULift.up false, Bisimilar.ulift .full Set.univ M true false, ?_⟩
  intro h
  have heq := h.formulaEquiv (.atom (.rel () .y .x)) (by simp) (by simp)
  have htrue : (Formula.atom (.rel () .y .x)).Satisfies M true false := by simp [M]
  have hfalse :
      ¬ (Formula.atom (.rel () .y .x)).Satisfies M.ulift.{0, 0, 0}
        (ULift.up false) (ULift.up false) := by
    rw [Formula.satisfies_ulift_iff]
    simp [M]
  exact hfalse (heq.mp htrue)

/-- Fragment separation witness: `.eqFree`-bisimilarity does not imply `.full`-bisimilarity, as
equality `.eq .y .x` separates diagonal from off-diagonal pairs in total relations. -/
theorem exists_eqFree_bisimilar_not_full_bisimilar :
    ∃ (M₁ M₂ : BinStructure.{0, 0} Unit) (a₁ a₁' : M₁.A) (b₁ b₁' : M₂.A),
      Bisimilar .eqFree Set.univ M₁ a₁ a₁' M₂ b₁ b₁' ∧
      ¬ FormulaEquiv .full Set.univ M₁ a₁ a₁' M₂ b₁ b₁' ∧
      ¬ Bisimilar .full Set.univ M₁ a₁ a₁' M₂ b₁ b₁' := by
  let M : BinStructure.{0, 0} Unit :=
    { A := Bool, nonemptyA := ⟨false⟩, interp := fun _ ↦ Set.univ }
  have hnot : ¬ FormulaEquiv .full Set.univ M false false M false true := by
    intro h
    have heq := h (.atom (.eq .y .x)) (by simp) (by simp)
    simp [M] at heq
  refine ⟨M, M, false, false, false, true, ?_, hnot, fun h ↦ hnot h.formulaEquiv⟩
  refine ⟨Set.univ, ?_, Set.mem_univ _⟩
  intro _ _ _ _ _
  refine ⟨?_, fun _ ↦ ⟨false, Set.mem_univ _⟩, fun _ ↦ ⟨false, Set.mem_univ _⟩,
    fun _ ↦ ⟨false, Set.mem_univ _⟩, fun _ ↦ ⟨false, Set.mem_univ _⟩⟩
  intro a hL _
  cases a with
  | eq _ _ => exact False.elim hL
  | rel _ u v => cases u <;> cases v <;> simp [M]

/-- Fragment separation witness: `.eqSubstFree`-bisimilarity does not imply
`.eqFree`-bisimilarity, as `.rel () .x .x` separates non-reflexive from reflexive models. -/
theorem exists_eqSubstFree_bisimilar_not_eqFree_bisimilar :
    ∃ (M₁ M₂ : BinStructure.{0, 0} Unit) (a₁ a₁' : M₁.A) (b₁ b₁' : M₂.A),
      Bisimilar .eqSubstFree Set.univ M₁ a₁ a₁' M₂ b₁ b₁' ∧
      ¬ FormulaEquiv .eqFree Set.univ M₁ a₁ a₁' M₂ b₁ b₁' ∧
      ¬ Bisimilar .eqFree Set.univ M₁ a₁ a₁' M₂ b₁ b₁' := by
  let M₁ : BinStructure.{0, 0} Unit :=
    { A := Bool, nonemptyA := ⟨false⟩, interp := fun _ ↦ {p | p.1 ≠ p.2} }
  let M₂ : BinStructure.{0, 0} Unit :=
    { A := Bool, nonemptyA := ⟨false⟩, interp := fun _ ↦ {p | p.1 = p.2} }
  let B : SetRel (M₁.A × M₁.A) (M₂.A × M₂.A) :=
    {p | (p.1.1 ≠ p.1.2) ↔ (p.2.1 = p.2.2)}
  have hnot : ¬ FormulaEquiv .eqFree Set.univ M₁ false true M₂ false false := by
    intro h
    have heq := h (.atom (.rel () .x .x)) (by simp) (by simp)
    simp [M₁, M₂] at heq
  refine ⟨M₁, M₂, false, true, false, false, ?_, hnot, fun h ↦ hnot h.formulaEquiv⟩
  refine ⟨B, ?_, by simp [B]⟩
  intro x₁ x₁' y₁ y₁' hxy
  have hiff : (x₁ ≠ x₁') ↔ (y₁ = y₁') := hxy
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a hL _
    cases a with
    | eq _ _ => exact False.elim hL
    | rel _ u v =>
      cases u <;> cases v
      · exact False.elim hL
      · exact False.elim hL
      · simpa [M₁, M₂] using hiff
      · exact False.elim hL
  · intro a₂'
    by_cases h : x₁ ≠ a₂'
    · exact ⟨y₁, iff_of_true h rfl⟩
    · exact ⟨!y₁, iff_of_false h (by cases y₁ <;> simp)⟩
  · intro b₂'
    by_cases h : y₁ = b₂'
    · exact ⟨!x₁, iff_of_true (by cases x₁ <;> simp) h⟩
    · exact ⟨x₁, iff_of_false (by simp) h⟩
  · intro a₂
    by_cases h : a₂ ≠ x₁'
    · exact ⟨y₁', iff_of_true h rfl⟩
    · exact ⟨!y₁', iff_of_false h (by cases y₁' <;> simp)⟩
  · intro b₂
    by_cases h : b₂ = y₁'
    · exact ⟨!x₁', iff_of_true (by cases x₁' <;> simp) h⟩
    · exact ⟨x₁', iff_of_false (by simp) h⟩

/-- Non-vacuity and soundness witness for `BisimConsistentIn`: two formulas over disjoint
signatures can be `(.full, ∅)`-bisimulation consistent, witnessing non-existence of an
interpolant. -/
theorem exists_bisimConsistentIn_and_not_hasInterpolantIn :
    ∃ φ ψ : Formula (Fin 2),
      BisimConsistentIn .full (φ.sigSet ∩ ψ.sigSet) φ ψ.neg ∧
      ¬ HasInterpolantIn .full φ ψ := by
  let p : Formula (Fin 2) := .atom (.rel 0 .y .x)
  let q : Formula (Fin 2) := .atom (.rel 1 .y .x)
  let M₁ : BinStructure.{0, 0} (Fin 2) :=
    { A := Unit, nonemptyA := ⟨()⟩, interp := fun i ↦ if i = 0 then Set.univ else ∅ }
  let M₂ : BinStructure.{0, 0} (Fin 2) :=
    { A := Unit, nonemptyA := ⟨()⟩, interp := fun _ ↦ ∅ }
  have hBis : Bisimilar .full (p.sigSet ∩ q.sigSet) M₁ () () M₂ () () := by
    refine ⟨Set.univ, ?_, Set.mem_univ _⟩
    intro _ _ _ _ _
    refine ⟨?_, fun _ ↦ ⟨(), Set.mem_univ _⟩, fun _ ↦ ⟨(), Set.mem_univ _⟩,
      fun _ ↦ ⟨(), Set.mem_univ _⟩, fun _ ↦ ⟨(), Set.mem_univ _⟩⟩
    intro a _ hsig
    cases a with
    | eq u v => cases u <;> cases v <;> simp [M₁, M₂]
    | rel r u v =>
      have hr : r ∈ p.sigSet ∩ q.sigSet := hsig (by simp)
      simp [p, q] at hr
  have hCons : BisimConsistentIn .full (p.sigSet ∩ q.sigSet) p q.neg :=
    bisimConsistentIn_of_type0 hBis (by simp [p, M₁]) (by simp [q, M₂])
  refine ⟨p, q, hCons, fun hInterp ↦ hInterp.not_bisimConsistentIn_inter hCons⟩

end TwoVariable
