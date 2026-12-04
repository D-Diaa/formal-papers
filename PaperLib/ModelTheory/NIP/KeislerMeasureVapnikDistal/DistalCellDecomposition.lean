/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Classification.DistalTheory
public import PaperLib.ModelTheory.Classification.Forking
public import PaperLib.ModelTheory.Stability.Spectrum
public import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed

import PaperLib.FieldTheory.IsAlgClosed.QuantifierElimination
import PaperLib.ModelTheory.LinearOrder.DenseOrder
import PaperLib.ModelTheory.NIP.KeislerMeasureVapnikDistal.ChernikovSimonDistal
import PaperLib.ModelTheory.NIP.KeislerMeasureVapnikDistal.DistalIndiscernibleNip
import PaperLib.ModelTheory.NIP.KeislerMeasureVapnikDistal.KeislerMeasureApproximation
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Algebra.Polynomial.Cardinal

/-!
# Strong Honest Definitions, Distal Cell Decompositions, and DLO/ACF Separation

This module develops Simon's strong honest definitions, weak distal cell decompositions, the full
Chernikov–Simon characterization of distal theories, and canonical separation results for `DLO`
and `ACF_p` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.ModelTheory.NIP.HasStrongHonestDefOver`: pointwise strong honest definition of a
  partitioned formula on a global complete type over a parameter set.
- `PaperLib.ModelTheory.NIP.HasUniformStrongHonestDefOver`: uniform strong honest definition with
  a single finite cell template list valid across all global complete types.
- `PaperLib.ModelTheory.NIP.TheoryHasStrongHonestDef`: theory-level strong honest definitions.
- `PaperLib.ModelTheory.NIP.TheoryAdmitsWeakDistalDecomp`: theory-level weak distal cell
  decompositions.

## Main results

- `PaperLib.ModelTheory.NIP.hasUniformStrongHonestDefOver_univ_iff_admitsWeakDistalDecompIn`:
  equivalence between uniform strong honest definitions over `Set.univ` and weak distal cell
  decompositions in any nonempty structure.
- `PaperLib.ModelTheory.NIP.admitsWeakDistalDecompIn_isNIPIn`: weak distal cell decompositions
  imply `NIP` at the formula-in-structure level.
- `PaperLib.ModelTheory.NIP.TheoryAdmitsWeakDistalDecomp.of_isDistal`,
  `PaperLib.ModelTheory.NIP.TheoryHasStrongHonestDef.of_isDistal`, and
  `PaperLib.ModelTheory.NIP.simonStrongHonestDef_distalCellDecomp_equiv`: full equivalence between
  distality, weak distal cell decompositions, and strong honest definitions.
- `PaperLib.ModelTheory.NIP.theoryAdmitsWeakDistalDecomp_dlo`,
  `PaperLib.ModelTheory.NIP.theoryHasStrongHonestDef_dlo`, `PaperLib.ModelTheory.NIP.isNIP_dlo`,
  `PaperLib.ModelTheory.NIP.isOmegaStable_acf`, and `PaperLib.ModelTheory.NIP.not_isDistal_acf`:
  `DLO` is distal, `NIP`, and admits strong honest definitions and weak distal cell decompositions,
  whereas `ACF_p` is `ω`-stable and `NIP` yet non-distal.

## References

- Pierre Simon, *Distal and non-distal NIP theories*, Ann. Pure Appl. Logic **164** (2013),
  no. 3, 294–318.
- Pierre Simon, *A Guide to NIP Theories*, Lecture Notes in Logic **44**, Cambridge University
  Press, 2015.
- Artem Chernikov and Pierre Simon, *Externally definable sets and dependent pairs II*, Trans. Amer.
  Math. Soc. **367** (2015), 5217–5235.
-/

public section

universe u v u₁ u₂ w

open FirstOrder FirstOrder.Language

namespace PaperLib.ModelTheory.NIP

/-! ### 1. Strong Honest Definitions and Distal Cell Decompositions -/

section StrongHonestDef

open PaperLib.ModelTheory.DistalLascarSvenonius
  (vcApproxSampleSize vcApproxSampleSize_pos finite_vc_transversal_of_k_intersection)

/-- A global complete type `p : (L[[M]].completeTheory M).CompleteType α` has a **strong honest
definition** for `φ : L.Formula (α ⊕ β)` over `A : Set M` if there exists a finite nonempty list
`Ψ` of cell templates such that for every finite nonempty `B₀ ⊆ A^β`, some cell `c ∈ Ψ` with
parameters `bBar` in `B₀` belongs to `p` and isolates `φ(x; d)` for every `d ∈ B₀` across all
realizations in `M`. -/
def HasStrongHonestDefOver {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
    (φ : L.Formula (α ⊕ β)) {M : Type w} [L.Structure M]
    (p : (L[[M]].completeTheory M).CompleteType α) (A : Set M) : Prop :=
  ∃ Ψ : List (Σ r : ℕ, L.Formula (α ⊕ (Fin (r + 1) × β))), Ψ ≠ [] ∧
    ∀ (B₀ : Finset (β → M)), B₀.Nonempty → (∀ b ∈ B₀, ∀ j, b j ∈ A) →
      ∃ c ∈ Ψ, ∃ bBar : Fin (c.1 + 1) → β → M,
        (∀ j, bBar j ∈ B₀) ∧
        Formula.equivSentence (c.2.instParam (fun q ↦ bBar q.1 q.2)) ∈ p ∧
        ∀ (a' : α → M), ∀ d ∈ B₀,
          c.2.Realize (Sum.elim a' (fun q ↦ bBar q.1 q.2)) →
            (φ.Realize (Sum.elim a' d) ↔ Formula.equivSentence (φ.instParam d) ∈ p)

/-- Definitional equality for `HasStrongHonestDefOver`. -/
theorem hasStrongHonestDefOver_def {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
    (φ : L.Formula (α ⊕ β)) {M : Type w} [L.Structure M]
    (p : (L[[M]].completeTheory M).CompleteType α) (A : Set M) :
    HasStrongHonestDefOver φ p A =
      (∃ Ψ : List (Σ r : ℕ, L.Formula (α ⊕ (Fin (r + 1) × β))), Ψ ≠ [] ∧
        ∀ (B₀ : Finset (β → M)), B₀.Nonempty → (∀ b ∈ B₀, ∀ j, b j ∈ A) →
          ∃ c ∈ Ψ, ∃ bBar : Fin (c.1 + 1) → β → M,
            (∀ j, bBar j ∈ B₀) ∧
            Formula.equivSentence (c.2.instParam (fun q ↦ bBar q.1 q.2)) ∈ p ∧
            ∀ (a' : α → M), ∀ d ∈ B₀,
              c.2.Realize (Sum.elim a' (fun q ↦ bBar q.1 q.2)) →
                (φ.Realize (Sum.elim a' d) ↔
                  Formula.equivSentence (φ.instParam d) ∈ p)) := by rfl

/-- Unfolding equivalence for `HasStrongHonestDefOver`. -/
theorem hasStrongHonestDefOver_iff {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
    {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {p : (L[[M]].completeTheory M).CompleteType α} {A : Set M} :
    HasStrongHonestDefOver φ p A ↔
      ∃ Ψ : List (Σ r : ℕ, L.Formula (α ⊕ (Fin (r + 1) × β))), Ψ ≠ [] ∧
        ∀ (B₀ : Finset (β → M)), B₀.Nonempty → (∀ b ∈ B₀, ∀ j, b j ∈ A) →
          ∃ c ∈ Ψ, ∃ bBar : Fin (c.1 + 1) → β → M,
            (∀ j, bBar j ∈ B₀) ∧
            Formula.equivSentence (c.2.instParam (fun q ↦ bBar q.1 q.2)) ∈ p ∧
            ∀ (a' : α → M), ∀ d ∈ B₀,
              c.2.Realize (Sum.elim a' (fun q ↦ bBar q.1 q.2)) →
                (φ.Realize (Sum.elim a' d) ↔
                  Formula.equivSentence (φ.instParam d) ∈ p) := by exact Iff.rfl

/-- An `L`-structure `M` admits a **uniform strong honest definition** for `φ` over `A : Set M`
if a single finite nonempty list `Ψ` of cell templates works uniformly for all global complete
types `p : (L[[M]].completeTheory M).CompleteType α` and all finite nonempty `B₀ ⊆ A^β`. -/
def HasUniformStrongHonestDefOver {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
    (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] (A : Set M) : Prop :=
  ∃ Ψ : List (Σ r : ℕ, L.Formula (α ⊕ (Fin (r + 1) × β))), Ψ ≠ [] ∧
    ∀ (p : (L[[M]].completeTheory M).CompleteType α) (B₀ : Finset (β → M)),
      B₀.Nonempty → (∀ b ∈ B₀, ∀ j, b j ∈ A) →
        ∃ c ∈ Ψ, ∃ bBar : Fin (c.1 + 1) → β → M,
          (∀ j, bBar j ∈ B₀) ∧
          Formula.equivSentence (c.2.instParam (fun q ↦ bBar q.1 q.2)) ∈ p ∧
          ∀ (a' : α → M), ∀ d ∈ B₀,
            c.2.Realize (Sum.elim a' (fun q ↦ bBar q.1 q.2)) →
              (φ.Realize (Sum.elim a' d) ↔ Formula.equivSentence (φ.instParam d) ∈ p)

/-- Definitional equality for `HasUniformStrongHonestDefOver`. -/
theorem hasUniformStrongHonestDefOver_def {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
    (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] (A : Set M) :
    HasUniformStrongHonestDefOver φ M A =
      (∃ Ψ : List (Σ r : ℕ, L.Formula (α ⊕ (Fin (r + 1) × β))), Ψ ≠ [] ∧
        ∀ (p : (L[[M]].completeTheory M).CompleteType α) (B₀ : Finset (β → M)),
          B₀.Nonempty → (∀ b ∈ B₀, ∀ j, b j ∈ A) →
            ∃ c ∈ Ψ, ∃ bBar : Fin (c.1 + 1) → β → M,
              (∀ j, bBar j ∈ B₀) ∧
              Formula.equivSentence (c.2.instParam (fun q ↦ bBar q.1 q.2)) ∈ p ∧
              ∀ (a' : α → M), ∀ d ∈ B₀,
                c.2.Realize (Sum.elim a' (fun q ↦ bBar q.1 q.2)) →
                  (φ.Realize (Sum.elim a' d) ↔
                    Formula.equivSentence (φ.instParam d) ∈ p)) := by rfl

/-- Unfolding equivalence for `HasUniformStrongHonestDefOver`. -/
theorem hasUniformStrongHonestDefOver_iff {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
    {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M] {A : Set M} :
    HasUniformStrongHonestDefOver φ M A ↔
      ∃ Ψ : List (Σ r : ℕ, L.Formula (α ⊕ (Fin (r + 1) × β))), Ψ ≠ [] ∧
        ∀ (p : (L[[M]].completeTheory M).CompleteType α) (B₀ : Finset (β → M)),
          B₀.Nonempty → (∀ b ∈ B₀, ∀ j, b j ∈ A) →
            ∃ c ∈ Ψ, ∃ bBar : Fin (c.1 + 1) → β → M,
              (∀ j, bBar j ∈ B₀) ∧
              Formula.equivSentence (c.2.instParam (fun q ↦ bBar q.1 q.2)) ∈ p ∧
              ∀ (a' : α → M), ∀ d ∈ B₀,
                c.2.Realize (Sum.elim a' (fun q ↦ bBar q.1 q.2)) →
                  (φ.Realize (Sum.elim a' d) ↔
                    Formula.equivSentence (φ.instParam d) ∈ p) := by exact Iff.rfl

/-- Antitonicity of `HasUniformStrongHonestDefOver` in the parameter set `A`. -/
theorem HasUniformStrongHonestDefOver.anti {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
    {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M] {A₀ A : Set M}
    (hA : A₀ ⊆ A) (h : HasUniformStrongHonestDefOver φ M A) :
    HasUniformStrongHonestDefOver φ M A₀ := by
  rcases h with ⟨Ψ, hne, hΨ⟩
  exact ⟨Ψ, hne, fun p B₀ hB₀ hsub ↦ hΨ p B₀ hB₀ fun b hb j ↦ hA (hsub b hb j)⟩

/-- Uniform strong honest definitions specialize to pointwise strong honest definitions on every
global complete type `p`. -/
theorem HasUniformStrongHonestDefOver.hasStrongHonestDefOver {L : Language.{u, v}}
    {α : Type u₁} {β : Type u₂} {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {A : Set M} (h : HasUniformStrongHonestDefOver φ M A)
    (p : (L[[M]].completeTheory M).CompleteType α) : HasStrongHonestDefOver φ p A := by
  rcases h with ⟨Ψ, hne, hΨ⟩
  exact ⟨Ψ, hne, fun B₀ hB₀ hsub ↦ hΨ p B₀ hB₀ hsub⟩

/-- A first-order `L`-theory `T` has **strong honest definitions** if every partitioned formula
`φ : L.Formula (Fin m ⊕ Fin n)` admits a uniform strong honest definition over `Set.univ` in every
nonempty model `N : Type (max u v)` of `T`. -/
def TheoryHasStrongHonestDef {L : Language.{u, v}} (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)) (N : Type (max u v)) [L.Structure N] [Nonempty N],
    N ⊨ T → HasUniformStrongHonestDefOver φ N Set.univ

/-- Definitional equality for `TheoryHasStrongHonestDef`. -/
theorem theoryHasStrongHonestDef_def {L : Language.{u, v}} (T : L.Theory) :
    TheoryHasStrongHonestDef T =
      (∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n))
        (N : Type (max u v)) [L.Structure N] [Nonempty N],
        N ⊨ T → HasUniformStrongHonestDefOver φ N Set.univ) := by rfl

/-- Unfolding equivalence for `TheoryHasStrongHonestDef`. -/
theorem theoryHasStrongHonestDef_iff {L : Language.{u, v}} {T : L.Theory} :
    TheoryHasStrongHonestDef T ↔
      ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n))
        (N : Type (max u v)) [L.Structure N] [Nonempty N],
        N ⊨ T → HasUniformStrongHonestDefOver φ N Set.univ := by exact Iff.rfl

/-- A first-order `L`-theory `T` admits **weak distal cell decompositions** if every partitioned
formula `φ : L.Formula (Fin m ⊕ Fin n)` satisfies `φ.AdmitsWeakDistalDecompIn N` in every
nonempty model `N : Type (max u v)` of `T`. -/
def TheoryAdmitsWeakDistalDecomp {L : Language.{u, v}} (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)) (N : Type (max u v)) [L.Structure N] [Nonempty N],
    N ⊨ T → φ.AdmitsWeakDistalDecompIn N

/-- Definitional equality for `TheoryAdmitsWeakDistalDecomp`. -/
theorem theoryAdmitsWeakDistalDecomp_def {L : Language.{u, v}} (T : L.Theory) :
    TheoryAdmitsWeakDistalDecomp T =
      (∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n))
        (N : Type (max u v)) [L.Structure N] [Nonempty N],
        N ⊨ T → φ.AdmitsWeakDistalDecompIn N) := by rfl

/-- Unfolding equivalence for `TheoryAdmitsWeakDistalDecomp`. -/
theorem theoryAdmitsWeakDistalDecomp_iff {L : Language.{u, v}} {T : L.Theory} :
    TheoryAdmitsWeakDistalDecomp T ↔
      ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n))
        (N : Type (max u v)) [L.Structure N] [Nonempty N],
        N ⊨ T → φ.AdmitsWeakDistalDecompIn N := by exact Iff.rfl

/-- Antitonicity of `HasStrongHonestDefOver` in the parameter set `A`. -/
theorem HasStrongHonestDefOver.anti {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
    {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {p : (L[[M]].completeTheory M).CompleteType α} {A₀ A : Set M}
    (hA : A₀ ⊆ A) (h : HasStrongHonestDefOver φ p A) :
    HasStrongHonestDefOver φ p A₀ := by
  rcases h with ⟨Ψ, hne, hΨ⟩
  exact ⟨Ψ, hne, fun B₀ hB₀ hsub ↦ hΨ B₀ hB₀ fun b hb j ↦ hA (hsub b hb j)⟩

/-- Monotonicity of `TheoryHasStrongHonestDef` under theory inclusion. -/
theorem TheoryHasStrongHonestDef.mono {L : Language.{u, v}} {T₁ T₂ : L.Theory}
    (hsub : T₁ ⊆ T₂) (h : TheoryHasStrongHonestDef T₁) : TheoryHasStrongHonestDef T₂ :=
  fun m n φ N _ _ hN ↦ h m n φ N (hN.mono hsub)

/-- Monotonicity of `TheoryAdmitsWeakDistalDecomp` under theory inclusion. -/
theorem TheoryAdmitsWeakDistalDecomp.mono {L : Language.{u, v}} {T₁ T₂ : L.Theory}
    (hsub : T₁ ⊆ T₂) (h : TheoryAdmitsWeakDistalDecomp T₁) : TheoryAdmitsWeakDistalDecomp T₂ :=
  fun m n φ N _ _ hN ↦ h m n φ N (hN.mono hsub)

private lemma mem_equivSentence_top_completeType {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {α : Type u₁} (p : (L[[M]].completeTheory M).CompleteType α) :
    Formula.equivSentence (⊤ : L[[M]].Formula α) ∈ p := by
  obtain ⟨N, aN, haN⟩ := (L[[M]].completeTheory M).exists_modelType_is_realized_in p
  rw [← haN, Theory.CompleteType.formula_mem_typeOf]
  exact @Formula.realize_top L[[M]] N _ α aN |>.mpr trivial

private lemma not_mem_equivSentence_bot_completeType {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {α : Type u₁} (p : (L[[M]].completeTheory M).CompleteType α) :
    Formula.equivSentence (⊥ : L[[M]].Formula α) ∉ p := by
  obtain ⟨N, aN, haN⟩ := (L[[M]].completeTheory M).exists_modelType_is_realized_in p
  rw [← haN, Theory.CompleteType.formula_mem_typeOf]
  exact (@Formula.realize_bot L[[M]] N _ α aN).mp

private lemma realize_not_iff_mem_instParam {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
    {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    (p : (L[[M]].completeTheory M).CompleteType α) (a' : α → M) (d : β → M) :
    ((Formula.not φ).Realize (Sum.elim a' d) ↔
        Formula.equivSentence (Formula.instParam (∼φ) d) ∈ p) ↔
      (φ.Realize (Sum.elim a' d) ↔ Formula.equivSentence (φ.instParam d) ∈ p) := by
  rw [Formula.realize_not, Formula.instParam_not]
  change (¬ φ.Realize (Sum.elim a' d) ↔ Formula.equivSentence (φ.instParam d).not ∈ p) ↔ _
  rw [Formula.equivSentence_not, p.not_mem_iff, not_iff_not]

/-- Every `L`-structure admits a uniform strong honest definition for `⊤`. -/
@[simp]
theorem hasUniformStrongHonestDefOver_top {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
    {M : Type w} [L.Structure M] {A : Set M} :
    HasUniformStrongHonestDefOver (⊤ : L.Formula (α ⊕ β)) M A := by
  refine ⟨[⟨0, ⊤⟩], by simp, fun p B₀ ⟨b₀, hb₀⟩ _ ↦
    ⟨⟨0, ⊤⟩, by simp, fun _ ↦ b₀, fun _ ↦ hb₀, ?_, fun _ _ _ _ ↦ ?_⟩⟩
  · rw [Formula.instParam_top]; exact mem_equivSentence_top_completeType p
  · rw [Formula.instParam_top]
    exact iff_of_true ((@Formula.realize_top L M _ (α ⊕ β) _).mpr trivial)
      (mem_equivSentence_top_completeType p)

/-- Every global complete type has a strong honest definition for `⊤`. -/
@[simp]
theorem hasStrongHonestDefOver_top {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
    {M : Type w} [L.Structure M] {p : (L[[M]].completeTheory M).CompleteType α} {A : Set M} :
    HasStrongHonestDefOver (⊤ : L.Formula (α ⊕ β)) p A :=
  hasUniformStrongHonestDefOver_top.hasStrongHonestDefOver p

/-- Every `L`-structure admits a uniform strong honest definition for `⊥`. -/
@[simp]
theorem hasUniformStrongHonestDefOver_bot {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
    {M : Type w} [L.Structure M] {A : Set M} :
    HasUniformStrongHonestDefOver (⊥ : L.Formula (α ⊕ β)) M A := by
  refine ⟨[⟨0, ⊤⟩], by simp, fun p B₀ ⟨b₀, hb₀⟩ _ ↦
    ⟨⟨0, ⊤⟩, by simp, fun _ ↦ b₀, fun _ ↦ hb₀, ?_, fun _ _ _ _ ↦ ?_⟩⟩
  · rw [Formula.instParam_top]; exact mem_equivSentence_top_completeType p
  · rw [Formula.instParam_bot]
    exact iff_of_false (@Formula.realize_bot L M _ (α ⊕ β) _ |>.mp)
      (not_mem_equivSentence_bot_completeType p)

/-- Every global complete type has a strong honest definition for `⊥`. -/
@[simp]
theorem hasStrongHonestDefOver_bot {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
    {M : Type w} [L.Structure M] {p : (L[[M]].completeTheory M).CompleteType α} {A : Set M} :
    HasStrongHonestDefOver (⊥ : L.Formula (α ⊕ β)) p A :=
  hasUniformStrongHonestDefOver_bot.hasStrongHonestDefOver p

/-- Pointwise strong honest definitions are invariant under formula negation. -/
@[simp]
theorem hasStrongHonestDefOver_not {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
    {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {p : (L[[M]].completeTheory M).CompleteType α} {A : Set M} :
    HasStrongHonestDefOver (∼φ) p A ↔ HasStrongHonestDefOver φ p A := by
  refine ⟨fun ⟨Ψ, hne, hΨ⟩ ↦ ⟨Ψ, hne, fun B₀ hB₀ hsub ↦ ?_⟩,
      fun ⟨Ψ, hne, hΨ⟩ ↦ ⟨Ψ, hne, fun B₀ hB₀ hsub ↦ ?_⟩⟩ <;>
    obtain ⟨c, hc, bBar, hbBar, hcp, hconst⟩ := hΨ B₀ hB₀ hsub
  · exact ⟨c, hc, bBar, hbBar, hcp,
      fun a' d hd ha' ↦ (realize_not_iff_mem_instParam p a' d).mp (hconst a' d hd ha')⟩
  · exact ⟨c, hc, bBar, hbBar, hcp,
      fun a' d hd ha' ↦ (realize_not_iff_mem_instParam p a' d).mpr (hconst a' d hd ha')⟩

/-- Uniform strong honest definitions are invariant under formula negation. -/
@[simp]
theorem hasUniformStrongHonestDefOver_not {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
    {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M] {A : Set M} :
    HasUniformStrongHonestDefOver (∼φ) M A ↔ HasUniformStrongHonestDefOver φ M A := by
  refine ⟨fun ⟨Ψ, hne, hΨ⟩ ↦ ⟨Ψ, hne, fun p B₀ hB₀ hsub ↦ ?_⟩,
      fun ⟨Ψ, hne, hΨ⟩ ↦ ⟨Ψ, hne, fun p B₀ hB₀ hsub ↦ ?_⟩⟩ <;>
    obtain ⟨c, hc, bBar, hbBar, hcp, hconst⟩ := hΨ p B₀ hB₀ hsub
  · exact ⟨c, hc, bBar, hbBar, hcp,
      fun a' d hd ha' ↦ (realize_not_iff_mem_instParam p a' d).mp (hconst a' d hd ha')⟩
  · exact ⟨c, hc, bBar, hbBar, hcp,
      fun a' d hd ha' ↦ (realize_not_iff_mem_instParam p a' d).mpr (hconst a' d hd ha')⟩

private lemma mem_completeType_of_forall_realize {L₀ : Language.{u, v}} {M : Type w}
    [L₀.Structure M] [Nonempty M] {α : Type u₁}
    (p : (L₀.completeTheory M).CompleteType α) (θ : L₀.Formula α)
    (hθ : ∀ a : α → M, θ.Realize a) : Formula.equivSentence θ ∈ p := by
  classical
  let F := θ.freeVarFinset
  let e : F ≃ Fin F.card := F.equivFin
  let f : F → Fin F.card := fun x ↦ e x
  let θ₀ : L₀.Formula (Empty ⊕ Fin F.card) := Formula.relabel Sum.inr (θ.restrictFreeVar f)
  have hθ₀_M : ∀ v : Fin F.card → M, Formula.Realize (θ.restrictFreeVar f) v := fun v ↦ by
    let a : α → M := fun x ↦ if hx : x ∈ F then v (e ⟨x, hx⟩) else Classical.arbitrary M
    have hagree : ∀ x : F, v (f x) = a x.1 := fun x ↦ by simp [a, f, x.2]
    exact (BoundedFormula.realize_restrictFreeVar (L := L₀) (φ := θ) (f := f) (v := v)
      (xs := default) a hagree).mpr (hθ a)
  have hsent : M ⊨ θ₀.iAlls (Fin F.card) := by
    rw [Sentence.Realize, Formula.realize_iAlls]
    intro v
    rw [Formula.realize_relabel, Sum.elim_comp_inr]
    exact hθ₀_M v
  obtain ⟨N, aN, haN⟩ := (L₀.completeTheory M).exists_modelType_is_realized_in p
  have hsentN : (N : Type _) ⊨ θ₀.iAlls (Fin F.card) := N.is_model.realize_of_mem _ hsent
  rw [Sentence.Realize, Formula.realize_iAlls] at hsentN
  have hθN : θ.Realize aN := by
    have hv := hsentN (fun i ↦ aN (e.symm i).1)
    rw [Formula.realize_relabel, Sum.elim_comp_inr] at hv
    exact (BoundedFormula.realize_restrictFreeVar (L := L₀) (φ := θ) (f := f)
      (v := fun i ↦ aN (e.symm i).1) (xs := default) aN (fun x ↦ by simp [f])).mp hv
  rw [← haN, Theory.CompleteType.formula_mem_typeOf]; exact hθN

/-- In any nonempty `L`-structure `M`, a partitioned formula `φ` admits a uniform strong honest
definition over `Set.univ` if and only if it admits a weak distal cell decomposition in `M`. -/
theorem hasUniformStrongHonestDefOver_univ_iff_admitsWeakDistalDecompIn {L : Language.{u, v}}
    {α : Type u₁} {β : Type u₂} {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    [Nonempty M] :
    HasUniformStrongHonestDefOver φ M Set.univ ↔ φ.AdmitsWeakDistalDecompIn M := by
  classical
  constructor
  · rintro ⟨Ψ, hne, hΨ⟩
    refine ⟨Ψ, hne, fun B₀ hB₀ a ↦ ?_⟩
    obtain ⟨c, hc, bBar, hbBar, hcp, hconst⟩ :=
      hΨ ((L[[M]].completeTheory M).typeOf a) B₀ hB₀ (fun _ _ _ ↦ Set.mem_univ _)
    rw [Theory.CompleteType.formula_mem_typeOf, Formula.realize_instParam] at hcp
    refine ⟨c, hc, bBar, hbBar, hcp, fun a' d hd ha' ↦ ?_⟩
    simpa [Theory.CompleteType.formula_mem_typeOf,
      Formula.realize_instParam] using hconst a' d hd ha'
  · rintro ⟨Ψ, hne, hΨ⟩
    refine ⟨Ψ, hne, fun p B₀ hB₀ _ ↦ ?_⟩
    let CellPair := Σ c : {c // c ∈ Ψ}, (Fin (c.1.1 + 1) → B₀)
    let isHomog : CellPair → Prop := fun u ↦ ∀ d ∈ B₀,
      (∀ a' : α → M, u.1.1.2.Realize (Sum.elim a' (fun q ↦ (u.2 q.1).1 q.2)) →
        φ.Realize (Sum.elim a' d)) ∨
      (∀ a' : α → M, u.1.1.2.Realize (Sum.elim a' (fun q ↦ (u.2 q.1).1 q.2)) →
        ¬ φ.Realize (Sum.elim a' d))
    let S : Finset CellPair := Finset.univ.filter isHomog
    let cellF : CellPair → L[[M]].Formula α := fun u ↦ u.1.1.2.instParam (fun q ↦ (u.2 q.1).1 q.2)
    let disj : L[[M]].Formula α := Formula.iSup fun u : S ↦ cellF u.1
    have hdisj : ∀ a : α → M, disj.Realize a := fun a ↦ by
      obtain ⟨c, hc, bBar, hbBar, ha, hconst⟩ := hΨ B₀ hB₀ a
      let u : CellPair := ⟨⟨c, hc⟩, fun j ↦ ⟨bBar j, hbBar j⟩⟩
      have hu : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, fun d hd ↦ by
        by_cases had : φ.Realize (Sum.elim a d)
        · exact Or.inl fun a' ha' ↦ (hconst a' d hd ha').mpr had
        · exact Or.inr fun a' ha' ↦ mt (hconst a' d hd ha').mp had⟩
      rw [Formula.realize_iSup]
      exact ⟨⟨u, hu⟩, (Formula.realize_instParam _ _).mpr ha⟩
    have hmem_disj : Formula.equivSentence disj ∈ p :=
      mem_completeType_of_forall_realize p disj hdisj
    obtain ⟨N, aN, haN⟩ := (L[[M]].completeTheory M).exists_modelType_is_realized_in p
    rw [← haN, Theory.CompleteType.formula_mem_typeOf, Formula.realize_iSup] at hmem_disj
    obtain ⟨⟨u, huS⟩, huN⟩ := hmem_disj
    refine ⟨u.1.1, u.1.2, fun j ↦ (u.2 j).1, fun j ↦ (u.2 j).2, ?_, fun a' d hd ha' ↦ ?_⟩
    · rw [← haN, Theory.CompleteType.formula_mem_typeOf]; exact huN
    · rcases (Finset.mem_filter.mp huS).2 d hd with hpos | hneg
      · have himp := mem_completeType_of_forall_realize p ((cellF u).imp (φ.instParam d))
          fun x hx ↦ (Formula.realize_instParam _ _).mpr
            (hpos x ((Formula.realize_instParam _ _).mp hx))
        have hmem_φ : Formula.equivSentence (φ.instParam d) ∈ p := by
          rw [← haN, Theory.CompleteType.formula_mem_typeOf] at himp ⊢
          exact himp huN
        exact iff_of_true (hpos a' ha') hmem_φ
      · have himp := mem_completeType_of_forall_realize p ((cellF u).imp (∼(φ.instParam d)))
          fun x hx ↦ Formula.realize_not.mpr
            (mt (Formula.realize_instParam _ _).mp (hneg x ((Formula.realize_instParam _ _).mp hx)))
        have hnmem_φ : Formula.equivSentence (φ.instParam d) ∉ p := by
          rw [← haN, Theory.CompleteType.formula_mem_typeOf] at himp ⊢
          exact himp huN
        exact iff_of_false (hneg a' ha') hnmem_φ

private lemma exists_mul_pow_lt_two_pow (s r : ℕ) : ∃ N : ℕ, 1 ≤ N ∧ s * N ^ r < 2 ^ N := by
  have hsq : ∀ m : ℕ, 5 ≤ m → m * m < 2 ^ m := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have : (m + 1) * (m + 1) < 2 * (m * m) := by nlinarith
      calc (m + 1) * (m + 1) < 2 * (m * m) := this
        _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left ih (by positivity)
        _ = 2 ^ (m + 1) := by ring
  let m := max (s + r + 1) 5
  have hm5 : 5 ≤ m := le_max_right _ _
  have hm_sq : m * m < 2 ^ m := hsq m hm5
  have hs_lt : s < 2 ^ m :=
    (show s < m by omega).trans ((Nat.le_mul_self m).trans_lt hm_sq)
  have hexp_le : m * r + m ≤ 2 ^ m := by
    have : m * r + m = m * (r + 1) := by ring
    rw [this]
    exact ((Nat.mul_le_mul_left m (show r + 1 ≤ m by omega)).trans_lt hm_sq).le
  refine ⟨2 ^ m, Nat.one_le_pow _ _ (by norm_num), ?_⟩
  calc s * (2 ^ m) ^ r < 2 ^ m * (2 ^ m) ^ r := Nat.mul_lt_mul_of_pos_right hs_lt (by positivity)
    _ = 2 ^ (m * r + m) := by rw [← pow_mul]; ring
    _ ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (by norm_num) hexp_le

/-- Every partitioned formula admitting a weak distal cell decomposition in `M` is `NIP` in `M`. -/
theorem admitsWeakDistalDecompIn_isNIPIn {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
    {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    (hφ : φ.AdmitsWeakDistalDecompIn M) : φ.IsNIPIn M := by
  classical
  rcases hφ with ⟨Ψ, _, hΨ⟩
  let r : ℕ := (Ψ.map fun c ↦ c.1 + 1).foldr max 1
  obtain ⟨N, _, hNlt⟩ := exists_mul_pow_lt_two_pow Ψ.length r
  have hnshat : ¬ φ.opp.HasShatteredSetOfCard M N := by
    rintro ⟨B₀, hB₀card, hshat⟩
    have hB₀ne : B₀.Nonempty := Finset.card_pos.mp (by omega)
    let CellPair := Σ c : {c // c ∈ Ψ}, (Fin (c.1.1 + 1) → B₀)
    let cellTrace : CellPair → Set (β → M) := fun u ↦
      {d ∈ (B₀ : Set (β → M)) | ∃ a : α → M,
        u.1.1.2.Realize (Sum.elim a (fun q ↦ (u.2 q.1).1 q.2)) ∧
        (∀ a' : α → M, ∀ d' ∈ B₀, u.1.1.2.Realize (Sum.elim a' (fun q ↦ (u.2 q.1).1 q.2)) →
          (φ.Realize (Sum.elim a' d') ↔ φ.Realize (Sum.elim a d'))) ∧
        φ.Realize (Sum.elim a d)}
    have htr_sub : φ.opp.traceFamily M (B₀ : Set (β → M)) ⊆ Set.range cellTrace := by
      rintro T ⟨a, rfl⟩
      obtain ⟨c, hc, bBar, hbBar, ha, hconst⟩ := hΨ B₀ hB₀ne a
      refine ⟨⟨⟨c, hc⟩, fun j ↦ ⟨bBar j, hbBar j⟩⟩, Set.ext fun d ↦ ?_⟩
      dsimp only [cellTrace]
      rw [Set.mem_inter_iff, Finset.mem_coe, Formula.mem_fiber_iff, Formula.realize_opp,
        Set.mem_ofPred]
      refine ⟨fun ⟨hdB, a', ha', _, ha'd⟩ ↦ ⟨hdB, (hconst a' d hdB ha').mp ha'd⟩,
        fun ⟨hdB, had⟩ ↦ ⟨hdB, a, ha, hconst, had⟩⟩
    have hcard_cp : Fintype.card CellPair ≤ Ψ.length * B₀.card ^ r := by
      rw [Fintype.card_sigma]
      have hc_le : ∀ c ∈ Ψ, c.1 + 1 ≤ r := by
        intro c hc
        have aux : ∀ (l : List (Σ r : ℕ, L.Formula (α ⊕ (Fin (r + 1) × β)))),
            c ∈ l → c.1 + 1 ≤ (l.map fun c ↦ c.1 + 1).foldr max 1 := fun l ↦ by
          induction l with
          | nil => intro h; cases h
          | cons x xs ih =>
            intro h; rcases List.mem_cons.mp h with rfl | hxs
            · exact le_max_left _ _
            · exact (ih hxs).trans (le_max_right _ _)
        exact aux Ψ hc
      have hterm : ∀ c : {c // c ∈ Ψ}, B₀.card ^ (c.1.1 + 1) ≤ B₀.card ^ r :=
        fun c ↦ Nat.pow_le_pow_right (Finset.card_pos.mpr hB₀ne) (hc_le c.1 c.2)
      have hcard_ψ : Fintype.card {c // c ∈ Ψ} ≤ Ψ.length := by
        calc Fintype.card {c // c ∈ Ψ}
            = Fintype.card Ψ.toFinset :=
              Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ List.mem_toFinset.symm)
          _ = Ψ.toFinset.card := Fintype.card_coe _
          _ ≤ Ψ.length := Ψ.toFinset_card_le
      calc ∑ c : {c // c ∈ Ψ}, Fintype.card (Fin (c.1.1 + 1) → B₀)
          = ∑ c : {c // c ∈ Ψ}, B₀.card ^ (c.1.1 + 1) := by
            refine Finset.sum_congr rfl fun c _ ↦ by simp
        _ ≤ ∑ _c : {c // c ∈ Ψ}, B₀.card ^ r := Finset.sum_le_sum fun c _ ↦ hterm c
        _ = (Fintype.card {c // c ∈ Ψ}) * B₀.card ^ r := by simp
        _ ≤ Ψ.length * B₀.card ^ r := Nat.mul_le_mul_right _ hcard_ψ
    have htr_le : (φ.opp.traceFamily M (B₀ : Set (β → M))).ncard ≤ Ψ.length * N ^ r := by
      have h1 : (φ.opp.traceFamily M (B₀ : Set (β → M))).ncard ≤ Fintype.card CellPair := by
        refine (Set.ncard_le_ncard htr_sub (Set.finite_range cellTrace)).trans ?_
        rw [← Set.image_univ]
        exact (Set.ncard_image_le (Set.toFinite (Set.univ : Set CellPair))).trans_eq
          (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
      rw [← hB₀card]
      exact h1.trans hcard_cp
    have hpow_le : 2 ^ N ≤ (φ.opp.traceFamily M (B₀ : Set (β → M))).ncard := by
      have hsub_pow : Set.powerset (B₀ : Set (β → M)) ⊆ φ.opp.traceFamily M (B₀ : Set (β → M)) :=
        fun U hU ↦ by
          obtain ⟨a, ha⟩ := hshat U hU
          exact ⟨a, ha.symm⟩
      have h1 := Set.ncard_le_ncard hsub_pow (φ.opp.finite_traceFamily B₀.finite_toSet)
      have hpow_eq : (Set.powerset (B₀ : Set (β → M))).ncard = 2 ^ B₀.card := by
        rw [← Nat.card_coe_set_eq, Set.coe_ofPred]
        calc Nat.card {x // x ⊆ (B₀ : Set (β → M))}
            = Nat.card (Set B₀) := Nat.card_congr
              { toFun := fun s ↦ {x : B₀ | x.1 ∈ s.1}
                invFun := fun t ↦ ⟨Subtype.val '' t, by rintro _ ⟨x, _, rfl⟩; exact x.2⟩
                left_inv := fun ⟨s, hs⟩ ↦ Subtype.ext (Set.ext fun x ↦
                  ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hs hx⟩, hx, rfl⟩⟩)
                right_inv := fun t ↦ Set.ext fun ⟨x, hx⟩ ↦
                  ⟨fun ⟨y, hy, hyx⟩ ↦ (Subtype.ext hyx) ▸ hy, fun ht ↦ ⟨⟨x, hx⟩, ht, rfl⟩⟩ }
          _ = 2 ^ B₀.card := by rw [Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_coe]
      rw [hpow_eq, hB₀card] at h1; exact h1
    omega
  have hnshat_φ : ¬ φ.HasShatteredSetOfCard M (2 ^ N) := by
    have h := Formula.not_hasShatteredSetOfCard_opp_two_pow hnshat
    rwa [Formula.opp_opp] at h
  exact ⟨2 ^ N, hnshat_φ⟩

/-- Every theory admitting weak distal cell decompositions is distal (`T.IsDistal`). -/
theorem TheoryAdmitsWeakDistalDecomp.isDistal {L : Language.{u, v}} {T : L.Theory}
    (h : TheoryAdmitsWeakDistalDecomp T) : T.IsDistal :=
  Theory.isDistal_iff.mpr fun N _ _ hN ↦
    isDistalIn_of_forall_admitsWeakDistalDecompIn fun k m φ ↦ h k m φ N hN

/-- Every theory admitting weak distal cell decompositions is `NIP` (`T.IsNIP`). -/
theorem TheoryAdmitsWeakDistalDecomp.isNIP {L : Language.{u, v}} {T : L.Theory}
    (h : TheoryAdmitsWeakDistalDecomp T) : T.IsNIP :=
  isNIP_of_isDistal h.isDistal

private def dcdAddPredLang (L : Language.{u, v}) (n : ℕ) : Language.{u, v} where
  Functions := L.Functions
  Relations k := L.Relations k ⊕ PLift (k = n)

private def dcdAddPredSymb (L : Language.{u, v}) (n : ℕ) : (dcdAddPredLang L n).Relations n :=
  Sum.inr ⟨rfl⟩

private def dcdAddPredLHom (L : Language.{u, v}) (n : ℕ) : L →ᴸ dcdAddPredLang L n where
  onFunction _ := id
  onRelation _ := Sum.inl

@[instance_reducible]
private def dcdAddPredStruct (L : Language.{u, v}) (M : Type w) [sM : L.Structure M] {n : ℕ}
    (P : Set (Fin n → M)) : (dcdAddPredLang L n).Structure M where
  funMap := sM.funMap
  RelMap := fun {_} r v ↦ match r with
    | Sum.inl r₀ => sM.RelMap r₀ v
    | Sum.inr h => (h.down ▸ v) ∈ P

private theorem dcdAddPredLHom_isExpansionOn (L : Language.{u, v}) (M : Type w) [L.Structure M]
    {n : ℕ} (P : Set (Fin n → M)) :
    let _ := dcdAddPredStruct L M P; (dcdAddPredLHom L n).IsExpansionOn M := by
  let _ := dcdAddPredStruct L M P; exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private def dcdForallTuple {L : Language.{u, v}} {α : Type*} :
    ∀ {k : ℕ}, L.BoundedFormula α k → L.Formula α
  | 0, φ => φ
  | _ + 1, φ => dcdForallTuple φ.all

private theorem realize_dcdForallTuple {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {α : Type*} : ∀ {k : ℕ} (φ : L.BoundedFormula α k) (v : α → M),
    (dcdForallTuple φ).Realize v ↔ ∀ x : Fin k → M, φ.Realize v x
  | 0, φ, v => by
    simp only [dcdForallTuple, Formula.Realize]
    exact ⟨fun h x ↦ (Subsingleton.elim x default).symm ▸ h, fun h ↦ h default⟩
  | k + 1, φ, v => by
    rw [dcdForallTuple, realize_dcdForallTuple]
    simp only [BoundedFormula.realize_all]
    exact ⟨fun h x ↦ Fin.snoc_init_self x ▸ h (Fin.init x) (x (Fin.last k)),
      fun h xs a ↦ h (Fin.snoc xs a)⟩

private def dcdExistsTuple {L : Language.{u, v}} {α : Type*} {k : ℕ}
    (φ : L.BoundedFormula α k) : L.Formula α := ∼(dcdForallTuple (∼φ))

private theorem realize_dcdExistsTuple {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {α : Type*} {k : ℕ} (φ : L.BoundedFormula α k) (v : α → M) :
    (dcdExistsTuple φ).Realize v ↔ ∃ x : Fin k → M, φ.Realize v x := by
  simp only [dcdExistsTuple, Formula.realize_not, realize_dcdForallTuple,
    BoundedFormula.realize_not, not_forall, not_not]

private theorem realize_dcdRelabel_id {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {α : Type*} {k : ℕ} (φ : L.Formula (α ⊕ Fin k)) (v : α → M) (xs : Fin k → M) :
    (BoundedFormula.relabel (id : α ⊕ Fin k → α ⊕ Fin k) φ).Realize v xs ↔
      φ.Realize (Sum.elim v xs) := by
  rw [BoundedFormula.realize_relabel]
  have h1 : Sum.elim v (xs ∘ Fin.castAdd 0) ∘ (id : α ⊕ Fin k → α ⊕ Fin k) = Sum.elim v xs := by
    ext z; rcases z with _ | _ <;> rfl
  have h2 : (xs ∘ Fin.natAdd k : Fin 0 → M) = default := Subsingleton.elim _ _
  rw [h1, h2]; rfl

/-- **Chernikov–Simon Distal Cell Decomposition Theorem**: every distal first-order theory admits
weak distal cell decompositions (`TheoryAdmitsWeakDistalDecomp T`), proved via
`isNIP_of_isDistal`, `exists_strongHonestDef_formula_of_isDistal`, compactness, and the finite VC
transversal lemma `finite_vc_transversal_of_k_intersection`. -/
theorem TheoryAdmitsWeakDistalDecomp.of_isDistal {L : Language.{u, v}} {T : L.Theory}
    (hdist : T.IsDistal) : TheoryAdmitsWeakDistalDecomp T := by
  classical
  have hnip : T.IsNIP := isNIP_of_isDistal hdist
  rw [theoryAdmitsWeakDistalDecomp_iff]
  intro m n φ M _ _ hMT
  let Cand := Σ r : ℕ, L.Formula (Fin m ⊕ (Fin (r + 1) × Fin n))
  let eAB : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  let eD (r : ℕ) : Fin (r + 1) × Fin n ≃ Fin ((r + 1) * n) := finProdFinEquiv
  let θOf (c : Cand) : L.Formula (Fin ((c.1 + 1) * n) ⊕ Fin (m + n)) :=
    let body : L.Formula ((Fin ((c.1 + 1) * n) ⊕ Fin (m + n)) ⊕ Fin m) :=
      c.2.relabel (Sum.elim Sum.inr fun q ↦ Sum.inl (Sum.inl (eD c.1 q))) ⟹
        (φ.relabel (Sum.elim Sum.inr fun j ↦ Sum.inl (Sum.inr (eAB (Sum.inr j)))) ⇔
          φ.relabel (Sum.elim (fun u ↦ Sum.inl (Sum.inr (eAB (Sum.inl u))))
            (fun j ↦ Sum.inl (Sum.inr (eAB (Sum.inr j))))))
    dcdForallTuple (BoundedFormula.relabel (id : _ ⊕ Fin m → _) body)
  have hθ_real : ∀ (c : Cand) (dBar : Fin (c.1 + 1) → Fin n → M) (a : Fin m → M) (b : Fin n → M),
      (θOf c).Realize (Sum.elim (fun idx ↦ dBar ((eD c.1).symm idx).1 ((eD c.1).symm idx).2)
        (fun idx ↦ Sum.elim a b (eAB.symm idx))) ↔
      ∀ x : Fin m → M, c.2.Realize (Sum.elim x fun q ↦ dBar q.1 q.2) →
        (φ.Realize (Sum.elim x b) ↔ φ.Realize (Sum.elim a b)) := by
    intro c dBar a b
    rw [realize_dcdForallTuple]
    refine forall_congr' fun x ↦ ?_
    rw [realize_dcdRelabel_id]
    simp only [Formula.realize_imp, Formula.realize_iff, Formula.realize_relabel]
    have h1 : Sum.elim (Sum.elim (fun idx ↦ dBar ((eD c.1).symm idx).1 ((eD c.1).symm idx).2)
        (fun idx ↦ Sum.elim a b (eAB.symm idx))) x ∘
        Sum.elim Sum.inr (fun q ↦ Sum.inl (Sum.inl (eD c.1 q))) =
        Sum.elim x fun q ↦ dBar q.1 q.2 := by
      ext z; rcases z with _ | ⟨_, _⟩ <;> simp
    have h2 : Sum.elim (Sum.elim (fun idx ↦ dBar ((eD c.1).symm idx).1 ((eD c.1).symm idx).2)
        (fun idx ↦ Sum.elim a b (eAB.symm idx))) x ∘
        Sum.elim Sum.inr (fun j ↦ Sum.inl (Sum.inr (eAB (Sum.inr j)))) =
        Sum.elim x b := by
      ext z; rcases z with _ | _ <;> simp
    have h3 : Sum.elim (Sum.elim (fun idx ↦ dBar ((eD c.1).symm idx).1 ((eD c.1).symm idx).2)
        (fun idx ↦ Sum.elim a b (eAB.symm idx))) x ∘
        Sum.elim (fun u ↦ Sum.inl (Sum.inr (eAB (Sum.inl u))))
          (fun j ↦ Sum.inl (Sum.inr (eAB (Sum.inr j)))) =
        Sum.elim a b := by
      ext z; rcases z with _ | _ <;> simp
    rw [h1, h2, h3]
  have hd_ex : ∀ c : Cand, ∃ d' : ℕ, ∀ (N : Type (max u v)) [L.Structure N] [Nonempty N],
      N ⊨ T → ¬ (θOf c).HasShatteredSetOfCard N d' := fun c ↦ by
    have h := Theory.isNIPFormula_iff.mp ((Theory.isNIP_iff.mp hnip) _ _ (θOf c))
    rw [Theory.hasIP_iff] at h; push Not at h
    rcases h with ⟨d', hd'⟩
    exact ⟨d', fun N sN hNne hNT ↦ hd' N sN hNne hNT⟩
  let d'Of (c : Cand) : ℕ := (hd_ex c).choose
  let dOf (c : Cand) : ℕ := 2 ^ d'Of c
  have hprimal_M : ∀ c : Cand, ¬ (θOf c).HasShatteredSetOfCard M (d'Of c + 1) := fun c hsh ↦
    (hd_ex c).choose_spec M hMT (hsh.mono (Nat.le_succ _))
  have hdual_M : ∀ c : Cand, ¬ (θOf c).opp.HasShatteredSetOfCard M (dOf c + 1) := fun c hsh ↦
    Formula.not_hasShatteredSetOfCard_opp_two_pow ((hd_ex c).choose_spec M hMT)
      (hsh.mono (Nat.le_succ _))
  let kOf (c : Cand) : ℕ := vcApproxSampleSize (dOf c) (1 / 4)
  let mOf (c : Cand) : ℕ := vcApproxSampleSize (d'Of c) (1 / 8)
  have hk_pos (c : Cand) : 0 < kOf c := vcApproxSampleSize_pos (dOf c) (1 / 4)
  have hm_pos (c : Cand) : 0 < mOf c := vcApproxSampleSize_pos (d'Of c) (1 / 8)
  -- Compactness in L_P[[Fin m]] yields a finite nonempty list of templates with kOf-intersection.
  let L_P := dcdAddPredLang L n
  let L_Pc := L_P[[Fin m]]
  let incl : L →ᴸ L_Pc := (L_P.lhomWithConstants (Fin m)).comp (dcdAddPredLHom L n)
  let mkPAtom {α : Type} (v : Fin n → α) : L_Pc.Formula α :=
    ((L_P.lhomWithConstants (Fin m)).onRelation (dcdAddPredSymb L n)).boundedFormula
      fun j ↦ Term.var (Sum.inl (v j))
  let toL_Pc {α : Type} (ξ : L.Formula α) : L_Pc.Formula α := incl.onFormula ξ
  let subConst {α : Type} (ξ : L.Formula (Fin m ⊕ α)) : L_Pc.Formula α :=
    (toL_Pc ξ).subst (Sum.elim (fun u ↦ (L_P.con u).term) Term.var)
  have hsubConst_real : ∀ (N : Type (max u v)) [L.Structure N] [L_P.Structure N]
      [(dcdAddPredLHom L n).IsExpansionOn N] [L_Pc.Structure N]
      [(L_P.lhomWithConstants (Fin m)).IsExpansionOn N]
      {α : Type} (ξ : L.Formula (Fin m ⊕ α)) (v : α → N),
      (subConst ξ).Realize v ↔
        ξ.Realize (Sum.elim (fun u ↦ ((L_P.con u : L_Pc.Constants) : N)) v) := by
    intro N _ _ _ _ _ α ξ v
    have _ : incl.IsExpansionOn N := inferInstance
    dsimp only [subConst, toL_Pc]
    rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize,
      LHom.realize_onFormula]
    refine iff_of_eq (congrArg ξ.Realize ?_)
    ext z; rcases z with u | j <;> simp [Term.realize_constants]
  let σOf (c : Cand) : L_Pc.Sentence :=
    let k := kOf c; let r := c.1
    let eY : Fin k × Fin n ≃ Fin (k * n) := finProdFinEquiv
    let eD' : Fin (r + 1) × Fin n ≃ Fin ((r + 1) * n) := finProdFinEquiv
    let hypP : L_Pc.Formula (Empty ⊕ Fin (k * n)) :=
      Formula.iInf fun i : Fin k ↦ mkPAtom fun j ↦ Sum.inr (eY (i, j))
    let dP : L_Pc.Formula ((Empty ⊕ Fin (k * n)) ⊕ Fin ((r + 1) * n)) :=
      Formula.iInf fun j : Fin (r + 1) ↦ mkPAtom fun u ↦ Sum.inr (eD' (j, u))
    let ψAtA : L_Pc.Formula ((Empty ⊕ Fin (k * n)) ⊕ Fin ((r + 1) * n)) :=
      (subConst c.2).relabel fun q ↦ Sum.inr (eD' q)
    let guard : L_Pc.Formula (((Empty ⊕ Fin (k * n)) ⊕ Fin ((r + 1) * n)) ⊕ Fin m) :=
      (toL_Pc c.2).relabel (Sum.elim Sum.inr fun q ↦ Sum.inl (Sum.inr (eD' q))) ⟹
        Formula.iInf fun i : Fin k ↦
          (toL_Pc φ).relabel (Sum.elim Sum.inr fun j ↦ Sum.inl (Sum.inl (Sum.inr (eY (i, j))))) ⇔
          (subConst φ).relabel fun j ↦ Sum.inl (Sum.inl (Sum.inr (eY (i, j))))
    let exBody : L_Pc.Formula ((Empty ⊕ Fin (k * n)) ⊕ Fin ((r + 1) * n)) :=
      dP ⊓ (ψAtA ⊓ dcdForallTuple (BoundedFormula.relabel (id : _ ⊕ Fin m → _) guard))
    let inner : L_Pc.Formula (Empty ⊕ Fin (k * n)) :=
      hypP ⟹ dcdExistsTuple (BoundedFormula.relabel (id : _ ⊕ Fin ((r + 1) * n) → _) exBody)
    dcdForallTuple (BoundedFormula.relabel (id : Empty ⊕ Fin (k * n) → _) inner)
  have hσ_real : ∀ (N : Type (max u v)) [L.Structure N] [L_P.Structure N]
      [(dcdAddPredLHom L n).IsExpansionOn N] [L_Pc.Structure N]
      [(L_P.lhomWithConstants (Fin m)).IsExpansionOn N] (c : Cand),
      N ⊨ σOf c ↔
        ∀ y : Fin (kOf c) → Fin n → N,
          (∀ i, Structure.RelMap (dcdAddPredSymb L n) (y i)) →
          ∃ dBar : Fin (c.1 + 1) → Fin n → N,
            (∀ j, Structure.RelMap (dcdAddPredSymb L n) (dBar j)) ∧
            c.2.Realize (Sum.elim (fun u ↦ ((L_P.con u : L_Pc.Constants) : N))
              fun q ↦ dBar q.1 q.2) ∧
            ∀ x : Fin m → N, c.2.Realize (Sum.elim x fun q ↦ dBar q.1 q.2) →
              ∀ i : Fin (kOf c),
                (φ.Realize (Sum.elim x (y i)) ↔
                  φ.Realize (Sum.elim (fun u ↦ ((L_P.con u : L_Pc.Constants) : N)) (y i))) := by
    intro N _ _ _ _ _ c
    have _ : incl.IsExpansionOn N := inferInstance
    let eY : Fin (kOf c) × Fin n ≃ Fin (kOf c * n) := finProdFinEquiv
    let eD' : Fin (c.1 + 1) × Fin n ≃ Fin ((c.1 + 1) * n) := finProdFinEquiv
    have hP : ∀ {α : Type} (w : α → N) (v : Fin n → α),
        (mkPAtom v).Realize w ↔ Structure.RelMap (dcdAddPredSymb L n) (w ∘ v) := fun w v ↦ by
      simp only [mkPAtom, Relations.boundedFormula, Formula.Realize, BoundedFormula.Realize,
        Term.realize_var, Sum.elim_inl]
      exact iff_of_eq
        ((inferInstance : (L_P.lhomWithConstants (Fin m)).IsExpansionOn N).map_onRelation
          (dcdAddPredSymb L n) (w ∘ v))
    rw [Sentence.Realize, realize_dcdForallTuple]
    constructor
    · intro h y hy
      have hy' := h (fun idx ↦ y (eY.symm idx).1 (eY.symm idx).2)
      rw [realize_dcdRelabel_id] at hy'
      simp only [Formula.realize_imp, Formula.realize_iInf, hP] at hy'
      have hyP : ∀ i : Fin (kOf c),
          Structure.RelMap (dcdAddPredSymb L n)
            ((Sum.elim (default : Empty → N) (fun idx ↦ y (eY.symm idx).1 (eY.symm idx).2)) ∘
              fun j ↦ Sum.inr (eY (i, j))) := fun i ↦ by
        convert hy i using 1; ext j; simp
      obtain ⟨dFlat, hdFlat⟩ := (realize_dcdExistsTuple _ _).mp (hy' hyP)
      rw [realize_dcdRelabel_id] at hdFlat
      simp only [Formula.realize_inf, Formula.realize_iInf, hP, Formula.realize_relabel,
        hsubConst_real] at hdFlat
      refine ⟨fun j u ↦ dFlat (eD' (j, u)), fun j ↦ ?_, ?_, fun x hx i ↦ ?_⟩
      · exact hdFlat.1 j
      · exact hdFlat.2.1
      · have hgx := (realize_dcdForallTuple _ _).mp hdFlat.2.2 x
        rw [realize_dcdRelabel_id] at hgx
        simp only [toL_Pc, Formula.realize_imp, Formula.realize_iInf, Formula.realize_iff,
          Formula.realize_relabel, LHom.realize_onFormula, hsubConst_real] at hgx
        have h1 : Sum.elim (Sum.elim (Sum.elim (default : Empty → N)
            fun idx ↦ y (eY.symm idx).1 (eY.symm idx).2)
            dFlat) x ∘ Sum.elim Sum.inr (fun q ↦ Sum.inl (Sum.inr (finProdFinEquiv q))) =
            Sum.elim x fun q ↦ dFlat (eD' q) := by ext z; rcases z with _ | _ <;> rfl
        have h2 : Sum.elim (Sum.elim (Sum.elim (default : Empty → N)
            fun idx ↦ y (eY.symm idx).1 (eY.symm idx).2) dFlat) x ∘
            Sum.elim Sum.inr (fun j ↦ Sum.inl (Sum.inl (Sum.inr (finProdFinEquiv (i, j))))) =
            Sum.elim x (y i) := by
          ext z; rcases z with _ | j
          · rfl
          · change y (eY.symm (eY (i, j))).1 (eY.symm (eY (i, j))).2 = y i j
            rw [eY.symm_apply_apply]
        have h3 : Sum.elim (Sum.elim (Sum.elim (default : Empty → N)
            fun idx ↦ y (eY.symm idx).1 (eY.symm idx).2) dFlat) x ∘
            (fun j ↦ Sum.inl (Sum.inl (Sum.inr (finProdFinEquiv (i, j))))) = y i := by
          ext j; change y (eY.symm (eY (i, j))).1 (eY.symm (eY (i, j))).2 = y i j
          rw [eY.symm_apply_apply]
        have hi := hgx (h1.symm ▸ hx) i
        exact (iff_congr (iff_of_eq (congrArg φ.Realize h2))
          (iff_of_eq (congrArg (fun v ↦ φ.Realize (Sum.elim _ v)) h3))).mp hi
    · intro h yFlat
      rw [realize_dcdRelabel_id]
      simp only [Formula.realize_imp, Formula.realize_iInf, hP]
      intro hyP
      let y : Fin (kOf c) → Fin n → N := fun i j ↦ yFlat (eY (i, j))
      obtain ⟨dBar, hdP, hψa, hguard⟩ := h y fun i ↦ hyP i
      rw [realize_dcdExistsTuple]
      let dFlat : Fin ((c.1 + 1) * n) → N := fun idx ↦ dBar (eD'.symm idx).1 (eD'.symm idx).2
      refine ⟨dFlat, (realize_dcdRelabel_id _ _ _).mpr ?_⟩
      simp only [Formula.realize_inf, Formula.realize_iInf, hP, Formula.realize_relabel,
        hsubConst_real]
      refine ⟨fun j ↦ ?_, ?_, (realize_dcdForallTuple _ _).mpr fun x ↦ ?_⟩
      · refine (iff_of_eq (congrArg (Structure.RelMap (dcdAddPredSymb L n)) ?_)).mpr (hdP j)
        ext u; change dBar (eD'.symm (eD' (j, u))).1 (eD'.symm (eD' (j, u))).2 = dBar j u
        rw [eD'.symm_apply_apply]
      · refine (iff_of_eq (congrArg c.2.Realize ?_)).mpr hψa
        ext z
        rcases z with u | ⟨j, u⟩
        · rfl
        · change dBar (eD'.symm (eD' (j, u))).1 (eD'.symm (eD' (j, u))).2 = dBar j u
          rw [eD'.symm_apply_apply]
      · rw [realize_dcdRelabel_id]
        simp only [toL_Pc, Formula.realize_imp, Formula.realize_iInf, Formula.realize_iff,
          Formula.realize_relabel, LHom.realize_onFormula, hsubConst_real]
        intro hx i
        have h1 : Sum.elim (Sum.elim (Sum.elim (default : Empty → N) yFlat) dFlat) x ∘
            Sum.elim Sum.inr (fun q ↦ Sum.inl (Sum.inr (finProdFinEquiv q))) =
            Sum.elim x fun q ↦ dBar q.1 q.2 := by
          ext z; rcases z with _ | ⟨j, u⟩
          · rfl
          · change dBar (eD'.symm (eD' (j, u))).1 (eD'.symm (eD' (j, u))).2 = dBar j u
            rw [eD'.symm_apply_apply]
        have h2 : Sum.elim (Sum.elim (Sum.elim (default : Empty → N) yFlat) dFlat) x ∘
            Sum.elim Sum.inr (fun j ↦ Sum.inl (Sum.inl (Sum.inr (finProdFinEquiv (i, j))))) =
            Sum.elim x (y i) := by ext z; rcases z with _ | _ <;> rfl
        have h3 : Sum.elim (Sum.elim (Sum.elim (default : Empty → N) yFlat) dFlat) x ∘
            (fun j ↦ Sum.inl (Sum.inl (Sum.inr (finProdFinEquiv (i, j))))) = y i := rfl
        rw [h2, h3]; exact hguard x (h1 ▸ hx) i
  let τNe : L_Pc.Sentence :=
    dcdExistsTuple (BoundedFormula.relabel (id : Empty ⊕ Fin n → _) (mkPAtom Sum.inr))
  let Γ : L_Pc.Theory := incl.onTheory T ∪ {τNe} ∪ Set.range fun c : Cand ↦ ∼(σOf c)
  have hΓ_unsat : ¬ Γ.IsSatisfiable := by
    rintro ⟨N⟩
    have hNΓ : ∀ τ ∈ Γ, (N : Type (max u v)) ⊨ τ := (Theory.model_iff Γ).mp inferInstance
    let _ : L_P.Structure N := (L_P.lhomWithConstants (Fin m)).reduct N
    have _ : (L_P.lhomWithConstants (Fin m)).IsExpansionOn N :=
      LHom.isExpansionOn_reduct (L_P.lhomWithConstants (Fin m)) N
    let _ : L.Structure N := (dcdAddPredLHom L n).reduct N
    have _ : (dcdAddPredLHom L n).IsExpansionOn N :=
      LHom.isExpansionOn_reduct (dcdAddPredLHom L n) N
    have _ : incl.IsExpansionOn N := inferInstance
    have hNT : (N : Type (max u v)) ⊨ T := (Theory.model_iff T).mpr fun τ hτ ↦ by
      rw [← LHom.realize_onSentence (M := N) incl]
      exact hNΓ _ (Or.inl (Or.inl ⟨τ, hτ, rfl⟩))
    let P_N : Set (Fin n → N) := { y | Structure.RelMap (dcdAddPredSymb L n) y }
    have hP_ne : P_N.Nonempty := by
      have hτ := hNΓ τNe (Or.inl (Or.inr rfl))
      rw [Sentence.Realize, realize_dcdExistsTuple] at hτ
      obtain ⟨y, hy⟩ := hτ
      rw [realize_dcdRelabel_id] at hy
      simp only [mkPAtom, Relations.boundedFormula, Formula.Realize, BoundedFormula.Realize,
        Term.realize_var, Sum.elim_inl] at hy
      exact ⟨y, (iff_of_eq
        ((inferInstance : (L_P.lhomWithConstants (Fin m)).IsExpansionOn N).map_onRelation
          (dcdAddPredSymb L n) y)).mp hy⟩
    let a_N : Fin m → N := fun u ↦ ((L_P.con u : L_Pc.Constants) : N)
    obtain ⟨r, ψ, hψ⟩ := exists_strongHonestDef_formula_of_isDistal hdist φ (N : Type (max u v))
      hNT P_N hP_ne a_N
    have hNσ : (N : Type (max u v)) ⊨ σOf ⟨r, ψ⟩ := (hσ_real N ⟨r, ψ⟩).mpr fun y hy ↦ by
      let B₀ : Finset (Fin n → N) := Finset.univ.image y
      have hB₀_ne : B₀.Nonempty :=
        ⟨y ⟨0, hk_pos ⟨r, ψ⟩⟩, Finset.mem_image_of_mem y (Finset.mem_univ _)⟩
      obtain ⟨dBar, hdP, hψa, hguard⟩ := hψ B₀ hB₀_ne fun b hb ↦ by
        rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩; exact hy i
      exact ⟨dBar, hdP, hψa, fun x hx i ↦
        hguard x hx (y i) (Finset.mem_image_of_mem y (Finset.mem_univ i))⟩
    have hNnot := hNΓ _ (Or.inr ⟨⟨r, ψ⟩, rfl⟩)
    rw [Sentence.realize_not] at hNnot
    exact hNnot hNσ
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable] at hΓ_unsat
  unfold Theory.IsFinitelySatisfiable at hΓ_unsat; push Not at hΓ_unsat
  obtain ⟨Γ₀, hΓ₀sub, hΓ₀unsat⟩ := hΓ_unsat
  let S_cand : Finset Cand :=
    Γ₀.biUnion fun τ ↦ if h : ∃ c : Cand, τ = ∼(σOf c) then {h.choose} else ∅
  have hcover : ∀ (B : Set (Fin n → M)), B.Nonempty → ∀ a : Fin m → M,
      ∃ c ∈ S_cand,
        ∀ y : Fin (kOf c) → Fin n → M, (∀ i, y i ∈ B) →
          ∃ dBar : Fin (c.1 + 1) → Fin n → M, (∀ j, dBar j ∈ B) ∧
            c.2.Realize (Sum.elim a fun q ↦ dBar q.1 q.2) ∧
            ∀ x : Fin m → M, c.2.Realize (Sum.elim x fun q ↦ dBar q.1 q.2) →
              ∀ i : Fin (kOf c), (φ.Realize (Sum.elim x (y i)) ↔ φ.Realize (Sum.elim a (y i))) := by
    intro B hB a
    let _ : L_P.Structure M := dcdAddPredStruct L M B
    have _ : (dcdAddPredLHom L n).IsExpansionOn M := dcdAddPredLHom_isExpansionOn L M B
    let _ : (Language.constantsOn (Fin m)).Structure M := constantsOn.structure a
    let _ : L_Pc.Structure M := L_P.withConstantsStructure (Fin m)
    have _ : (L_P.lhomWithConstants (Fin m)).IsExpansionOn M := inferInstance
    have _ : incl.IsExpansionOn M := inferInstance
    by_contra hno; push Not at hno
    apply hΓ₀unsat
    have hMΓ₀ : M ⊨ (Γ₀ : L_Pc.Theory) := (Theory.model_iff (Γ₀ : L_Pc.Theory)).mpr fun τ hτ ↦ by
      rcases hΓ₀sub hτ with (⟨τ', hτ', rfl⟩ | rfl) | ⟨c, rfl⟩
      · rw [LHom.realize_onSentence (M := M) incl]
        exact (Theory.model_iff T).mp hMT τ' hτ'
      · obtain ⟨b₀, hb₀⟩ := hB
        rw [Sentence.Realize, realize_dcdExistsTuple]
        refine ⟨b₀, (realize_dcdRelabel_id _ _ _).mpr ?_⟩
        simp only [mkPAtom, Relations.boundedFormula, Formula.Realize, BoundedFormula.Realize,
          Term.realize_var, Sum.elim_inl]
        exact (iff_of_eq
          ((inferInstance : (L_P.lhomWithConstants (Fin m)).IsExpansionOn M).map_onRelation
            (dcdAddPredSymb L n) b₀)).mpr hb₀
      · have hex : ∃ c' : Cand, ∼(σOf c) = ∼(σOf c') := ⟨c, rfl⟩
        have hc'S : hex.choose ∈ S_cand := Finset.mem_biUnion.mpr ⟨∼(σOf c), hτ, by simp [hex]⟩
        dsimp only
        rw [hex.choose_spec, Sentence.realize_not, hσ_real M hex.choose]
        intro hsat
        obtain ⟨y, hyB, hnoD⟩ := hno hex.choose hc'S
        obtain ⟨dBar, hdB, hψa, hguard⟩ := hsat y hyB
        obtain ⟨x, hx, i, hne⟩ := hnoD dBar hdB hψa
        exact hne.elim (fun ⟨h1, h2⟩ ↦ h2 ((hguard x hx i).mp h1))
          (fun ⟨h1, h2⟩ ↦ h1 ((hguard x hx i).mpr h2))
    exact Theory.Model.isSatisfiable (M := M)
  let eR (c : Cand) : Fin (mOf c) × Fin (c.1 + 1) ≃ Fin (mOf c * (c.1 + 1) - 1 + 1) :=
    finProdFinEquiv.trans (finCongr
      (Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_pos (hm_pos c) (Nat.succ_pos c.1)))).symm)
  let repeatCell (c : Cand) : Cand :=
    ⟨mOf c * (c.1 + 1) - 1,
      Formula.iInf fun i : Fin (mOf c) ↦
        c.2.relabel (Sum.map id (Prod.map (fun j ↦ eR c (i, j)) id))⟩
  let Ψ : List Cand := S_cand.toList.map repeatCell
  refine ⟨Ψ, ?_, fun B₀ hB₀ a ↦ ?_⟩
  · intro hnil
    obtain ⟨m₀⟩ := ‹Nonempty M›
    obtain ⟨c, hcS, _⟩ := hcover {fun _ ↦ m₀} ⟨fun _ ↦ m₀, rfl⟩ (fun _ ↦ m₀)
    have : repeatCell c ∈ Ψ := List.mem_map.mpr ⟨c, Finset.mem_toList.mpr hcS, rfl⟩
    simp [hnil] at this
  · obtain ⟨c, hcS, hkc⟩ := hcover (B₀ : Set (Fin n → M)) hB₀ a
    let X := { dBar : Fin (c.1 + 1) → B₀ // c.2.Realize (Sum.elim a fun q ↦ (dBar q.1).1 q.2) }
    have : Finite X := Subtype.finite
    have : Nonempty X := by
      obtain ⟨b₀, hb₀⟩ := hB₀
      obtain ⟨dBar, hdB, hψa, _⟩ := hkc (fun _ ↦ b₀) (fun _ ↦ hb₀)
      exact ⟨⟨fun j ↦ ⟨dBar j, hdB j⟩, hψa⟩⟩
    let R : X → B₀ → Prop := fun dBar b ↦
      ∀ x : Fin m → M, c.2.Realize (Sum.elim x fun q ↦ (dBar.1 q.1).1 q.2) →
        (φ.Realize (Sum.elim x b.1) ↔ φ.Realize (Sum.elim a b.1))
    have hdualR : ∀ S : Finset B₀, S.card = dOf c + 1 →
        ∃ U ⊆ S, ∀ x : X, S.filter (fun b ↦ R x b) ≠ U := by
      intro S hScard; by_contra hshat; push Not at hshat
      apply hdual_M c
      let emb : B₀ → Fin (m + n) → M := fun b idx ↦ Sum.elim a b.1 (eAB.symm idx)
      have hemb_inj : Function.Injective emb := fun b₁ b₂ h ↦ Subtype.ext (funext fun j ↦ by
        have := congrFun h (eAB (Sum.inr j)); simpa [emb] using this)
      refine ⟨S.image emb, by rw [Finset.card_image_of_injective _ hemb_inj, hScard], fun U hU ↦ ?_⟩
      let U₀ : Finset B₀ := S.filter fun b ↦ emb b ∈ U
      obtain ⟨x, hx⟩ := hshat U₀ (Finset.filter_subset _ _)
      refine ⟨fun idx ↦ (x.1 ((eD c.1).symm idx).1).1 ((eD c.1).symm idx).2, Set.ext fun z ↦ ?_⟩
      simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image, Formula.mem_fiber_iff,
        Formula.realize_opp]
      constructor
      · rintro ⟨⟨b, hbS, rfl⟩, hθ⟩
        have hR : R x b := (hθ_real c (fun j ↦ (x.1 j).1) a b.1).mp hθ
        have hbU₀ : b ∈ U₀ := by rw [← hx]; exact Finset.mem_filter.mpr ⟨hbS, hR⟩
        exact (Finset.mem_filter.mp hbU₀).2
      · intro hzU
        have hzIm := hU hzU; simp only [Finset.mem_coe, Finset.mem_image] at hzIm
        obtain ⟨b, hbS, rfl⟩ := hzIm
        have hbU₀ : b ∈ U₀ := Finset.mem_filter.mpr ⟨hbS, hzU⟩
        rw [← hx] at hbU₀
        exact ⟨⟨b, hbS, rfl⟩,
          (hθ_real c (fun j ↦ (x.1 j).1) a b.1).mpr (Finset.mem_filter.mp hbU₀).2⟩
    have hprimalR : ∀ S : Finset X, S.card = d'Of c + 1 →
        ∃ U ⊆ S, ∀ b : B₀, S.filter (fun x ↦ R x b) ≠ U := by
      intro S hScard; by_contra hshat; push Not at hshat
      apply hprimal_M c
      let emb : X → Fin ((c.1 + 1) * n) → M :=
        fun dBar idx ↦ (dBar.1 ((eD c.1).symm idx).1).1 ((eD c.1).symm idx).2
      have hemb_inj : Function.Injective emb := fun x₁ x₂ h ↦ Subtype.ext (funext fun j ↦
        Subtype.ext (funext fun u ↦ by
          have := congrFun h (eD c.1 (j, u)); simpa [emb] using this))
      refine ⟨S.image emb, by rw [Finset.card_image_of_injective _ hemb_inj, hScard], fun U hU ↦ ?_⟩
      let U₀ : Finset X := S.filter fun x ↦ emb x ∈ U
      obtain ⟨b, hb⟩ := hshat U₀ (Finset.filter_subset _ _)
      refine ⟨fun idx ↦ Sum.elim a b.1 (eAB.symm idx), Set.ext fun z ↦ ?_⟩
      simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image, Formula.mem_fiber_iff]
      constructor
      · rintro ⟨⟨x, hxS, rfl⟩, hθ⟩
        have hR : R x b := (hθ_real c (fun j ↦ (x.1 j).1) a b.1).mp hθ
        have hxU₀ : x ∈ U₀ := by rw [← hb]; exact Finset.mem_filter.mpr ⟨hxS, hR⟩
        exact (Finset.mem_filter.mp hxU₀).2
      · intro hzU
        have hzIm := hU hzU; simp only [Finset.mem_coe, Finset.mem_image] at hzIm
        obtain ⟨x, hxS, rfl⟩ := hzIm
        have hxU₀ : x ∈ U₀ := Finset.mem_filter.mpr ⟨hxS, hzU⟩
        rw [← hb] at hxU₀
        exact ⟨⟨x, hxS, rfl⟩,
          (hθ_real c (fun j ↦ (x.1 j).1) a b.1).mpr (Finset.mem_filter.mp hxU₀).2⟩
    have hinterR : ∀ f : Fin (kOf c) → B₀, ∃ x : X, ∀ j, R x (f j) := fun f ↦ by
      obtain ⟨dBar, hdB, hψa, hguard⟩ := hkc (fun j ↦ (f j).1) (fun j ↦ (f j).2)
      exact ⟨⟨fun j ↦ ⟨dBar j, hdB j⟩, hψa⟩, fun j x hx ↦ hguard x hx j⟩
    obtain ⟨g, hg⟩ := finite_vc_transversal_of_k_intersection R hdualR hprimalR hinterR
    let bBar : Fin ((repeatCell c).1 + 1) → Fin n → M :=
      fun idx ↦ ((g ((eR c).symm idx).1).1 ((eR c).symm idx).2).1
    refine ⟨repeatCell c, List.mem_map.mpr ⟨c, Finset.mem_toList.mpr hcS, rfl⟩, bBar,
      fun idx ↦ ((g ((eR c).symm idx).1).1 ((eR c).symm idx).2).2, ?_, fun a' d hd ha' ↦ ?_⟩
    · simp only [repeatCell, Formula.realize_iInf, Formula.realize_relabel]
      intro i
      refine (iff_of_eq (congrArg c.2.Realize ?_)).mpr (g i).2
      ext z; rcases z with _ | ⟨_, _⟩ <;> simp [bBar]
    · simp only [repeatCell, Formula.realize_iInf, Formula.realize_relabel] at ha'
      obtain ⟨i, hi⟩ := hg ⟨d, hd⟩
      refine hi a' ?_
      refine (iff_of_eq (congrArg c.2.Realize ?_)).mp (ha' i)
      ext z; rcases z with _ | ⟨_, _⟩ <;> simp [bBar]

/-- Every distal first-order theory has strong honest definitions (`TheoryHasStrongHonestDef T`). -/
theorem TheoryHasStrongHonestDef.of_isDistal {L : Language.{u, v}} {T : L.Theory}
    (hdist : T.IsDistal) : TheoryHasStrongHonestDef T :=
  theoryHasStrongHonestDef_iff.mpr fun m n φ N _ _ hN ↦
    hasUniformStrongHonestDefOver_univ_iff_admitsWeakDistalDecompIn.mpr
      (theoryAdmitsWeakDistalDecomp_iff.mp (TheoryAdmitsWeakDistalDecomp.of_isDistal hdist)
        m n φ N hN)

/-- **Chernikov–Simon Strong Honest Definition and Distal Cell Decomposition Equivalence**: a
first-order theory `T` has strong honest definitions if and only if it admits weak distal cell
decompositions if and only if it is distal (`T.IsDistal`); moreover, every distal theory is `NIP`
(`T.IsNIP`). -/
theorem simonStrongHonestDef_distalCellDecomp_equiv {L : Language.{u, v}} (T : L.Theory) :
    (TheoryHasStrongHonestDef T ↔ TheoryAdmitsWeakDistalDecomp T) ∧
      (TheoryAdmitsWeakDistalDecomp T ↔ T.IsDistal) ∧
      (T.IsDistal → T.IsNIP) := by
  refine ⟨⟨fun h ↦ theoryAdmitsWeakDistalDecomp_iff.mpr fun m n φ N _ _ hN ↦
      hasUniformStrongHonestDefOver_univ_iff_admitsWeakDistalDecompIn.mp
        (theoryHasStrongHonestDef_iff.mp h m n φ N hN),
    fun h ↦ theoryHasStrongHonestDef_iff.mpr fun m n φ N _ _ hN ↦
      hasUniformStrongHonestDefOver_univ_iff_admitsWeakDistalDecompIn.mpr
        (theoryAdmitsWeakDistalDecomp_iff.mp h m n φ N hN)⟩,
    ⟨TheoryAdmitsWeakDistalDecomp.isDistal, TheoryAdmitsWeakDistalDecomp.of_isDistal⟩,
    isNIP_of_isDistal⟩

end StrongHonestDef

/-! ### 2. Canonical Separation Witnesses: DLO vs. Algebraically Closed Fields -/

section CanonicalWitnesses

/-- The theory `Language.order.dlo` of dense linear orders without endpoints admits weak distal
cell decompositions (`TheoryAdmitsWeakDistalDecomp Language.order.dlo`). -/
theorem theoryAdmitsWeakDistalDecomp_dlo :
    TheoryAdmitsWeakDistalDecomp Language.order.dlo := by
  classical
  rw [theoryAdmitsWeakDistalDecomp_iff]
  intro m n φ N _ _ hN
  have : N ⊨ Language.order.dlo := hN
  let instLO : LinearOrder N := Language.order.linearOrderOfModels N
  have instOrd : @Language.OrderedStructure Language.order N _ instLO.toLE _ :=
    ⟨fun x ↦ by
      have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
      rw [hx]; rfl⟩
  let φ_qf : Language.order.Formula (Fin m ⊕ Fin n) := dlo.effectiveQE.elimFormula φ
  have hqf : φ_qf.IsQF := dlo.effectiveQE.isQF_elimFormula dlo.isSound_effectiveQE φ
  have hcell_qf : φ_qf.AdmitsWeakDistalDecompIn N :=
    @Formula.admitsWeakDistalDecompIn_of_isQF_order _ _ N instLO _ instOrd φ_qf hqf
  have hequiv : φ ⇔[Language.order.dlo] φ_qf :=
    dlo.effectiveQE.iff_elimFormula dlo.isSound_effectiveQE φ
  exact hcell_qf.congr fun a b ↦
    (hequiv.realize_bd_iff (M := N) (v := Sum.elim a b) (xs := default)).symm

/-- The theory `Language.order.dlo` has strong honest definitions. -/
theorem theoryHasStrongHonestDef_dlo : TheoryHasStrongHonestDef Language.order.dlo :=
  (simonStrongHonestDef_distalCellDecomp_equiv Language.order.dlo).1.mpr
    theoryAdmitsWeakDistalDecomp_dlo

/-- The theory `Language.order.dlo` is `NIP`. -/
theorem isNIP_dlo : Language.order.dlo.IsNIP :=
  theoryAdmitsWeakDistalDecomp_dlo.isNIP

private lemma countable_subring_closure {M : Type} [CommRing M] {A : Set M} (hA : Countable A) :
    Countable (Subring.closure A) := by
  have : Countable A := hA
  have : Countable (MvPolynomial A ℤ) := Cardinal.mk_le_aleph0_iff.mp (by
    refine MvPolynomial.cardinalMk_le_max.trans ?_
    simp [Cardinal.mk_le_aleph0])
  let f : MvPolynomial A ℤ → Subring.closure A := fun P ↦
    ⟨MvPolynomial.aeval (Subtype.val : A → M) P, by
      induction P using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.aeval_C, eq_intCast]
        exact intCast_mem (Subring.closure A) c
      | add p q ihp ihq =>
        simpa only [map_add] using (Subring.closure A).add_mem ihp ihq
      | mul_X p a ihp =>
        simpa only [map_mul, MvPolynomial.aeval_X] using
          (Subring.closure A).mul_mem ihp (Subring.subset_closure a.2)⟩
  have hf : Function.Surjective f := by
    rintro ⟨x, hx⟩
    have hex : ∃ P : MvPolynomial A ℤ, MvPolynomial.aeval (Subtype.val : A → M) P = x := by
      induction hx using Subring.closure_induction with
      | mem x hx => exact ⟨MvPolynomial.X ⟨x, hx⟩, by simp⟩
      | one => exact ⟨1, by simp⟩
      | zero => exact ⟨0, by simp⟩
      | mul x y _ _ ihx ihy =>
        obtain ⟨P, rfl⟩ := ihx; obtain ⟨Q, rfl⟩ := ihy
        exact ⟨P * Q, by simp⟩
      | add x y _ _ ihx ihy =>
        obtain ⟨P, rfl⟩ := ihx; obtain ⟨Q, rfl⟩ := ihy
        exact ⟨P + Q, by simp⟩
      | neg x _ ihx =>
        obtain ⟨P, rfl⟩ := ihx
        exact ⟨-P, by simp⟩
    obtain ⟨P, hP⟩ := hex
    exact ⟨P, Subtype.ext hP⟩
  exact hf.countable

private lemma countable_fractionRing {R : Type*} [CommRing R] (hR : Countable R) :
    Countable (FractionRing R) := by
  have : Countable R := hR
  let g : R × nonZeroDivisors R → FractionRing R :=
    fun p ↦ IsLocalization.mk' (FractionRing R) p.1 p.2
  have hg : Function.Surjective g := fun z ↦ by
    obtain ⟨⟨a, b⟩, hz⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) z
    exact ⟨(a, b), hz⟩
  exact hg.countable

private lemma subring_hom_of_completeType {M N : Type}
    [Field M] [FirstOrder.Ring.CompatibleRing M]
    [Field N] [FirstOrder.Ring.CompatibleRing N]
    {A : Set M} [Language.ring[[A]].Structure N]
      [(Language.ring.lhomWithConstants A).IsExpansionOn N]
    (hmod : N ⊨ Language.ring[[A]].completeTheory M) :
    ∃ g : Subring.closure A →+* N,
      Function.Injective g ∧
      ∀ a : A, g ⟨a.1, Subring.subset_closure a.2⟩ = (Language.ring.con a : N) := by
  classical
  let aM : A → M := Subtype.val
  let aN : A → N := fun a ↦ (Language.ring.con a : N)
  have hterm : ∀ t : Language.ring.Term A, t.realize aM = 0 ↔ t.realize aN = 0 := by
    intro t
    let θ : Language.ring.Formula (A ⊕ Empty) := (Term.equal t 0).relabel Sum.inl
    let σ : Language.ring[[A]].Sentence := BoundedFormula.constantsVarsEquiv.symm θ
    have hM_iff : M ⊨ σ ↔ t.realize aM = 0 := by
      rw [Sentence.Realize, Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
      rw [show BoundedFormula.constantsVarsEquiv σ = θ from Equiv.apply_symm_apply _ _]
      rw [← Formula.Realize]
      simp only [θ, Formula.realize_relabel, Formula.realize_equal, Sum.elim_comp_inl,
        FirstOrder.Ring.realize_zero]
      rfl
    have hN_iff : N ⊨ σ ↔ t.realize aN = 0 := by
      rw [Sentence.Realize, Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
      rw [show BoundedFormula.constantsVarsEquiv σ = θ from Equiv.apply_symm_apply _ _]
      rw [← Formula.Realize]
      simp only [θ, Formula.realize_relabel, Formula.realize_equal, Sum.elim_comp_inl,
        FirstOrder.Ring.realize_zero]
      rfl
    have hMN : M ⊨ σ ↔ N ⊨ σ :=
      (Language.ring[[A]].realize_iff_of_model_completeTheory M N σ).symm
    exact hM_iff.symm.trans (hMN.trans hN_iff)
  let evM : FreeCommRing A →+* M := FreeCommRing.lift aM
  let evN : FreeCommRing A →+* N := FreeCommRing.lift aN
  have hker : ∀ x : FreeCommRing A, evM x = 0 ↔ evN x = 0 := fun x ↦ by
    simpa only [evM, evN, ← FirstOrder.Ring.realize_termOfFreeCommRing] using
      hterm (FirstOrder.Ring.termOfFreeCommRing x)
  let qHom : FreeCommRing A ⧸ RingHom.ker evM →+* N :=
    Ideal.Quotient.lift (RingHom.ker evM) evN fun x hx ↦ (hker x).mp hx
  have hq_inj : Function.Injective qHom := fun q₁ q₂ hq ↦ by
    obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
    obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
    rw [← sub_eq_zero, ← map_sub] at hq ⊢
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hker (x₁ - x₂)).mpr hq)
  have hsub : Subring.closure A ≤ evM.range := by
    rw [Subring.closure_le]
    rintro x hx
    exact ⟨FreeCommRing.of ⟨x, hx⟩, FreeCommRing.lift_of aM ⟨x, hx⟩⟩
  let inc : Subring.closure A →+* evM.range := Subring.inclusion hsub
  let e : evM.range ≃+* FreeCommRing A ⧸ RingHom.ker evM :=
    (RingHom.quotientKerEquivRange evM).symm
  refine ⟨qHom.comp (e.toRingHom.comp inc),
    hq_inj.comp (e.injective.comp (Subring.inclusion_injective hsub)), fun a ↦ ?_⟩
  have hinc : inc ⟨a.1, Subring.subset_closure a.2⟩ =
      evM.rangeRestrict (FreeCommRing.of a) := Subtype.ext (FreeCommRing.lift_of aM a).symm
  change qHom (e (inc ⟨a.1, Subring.subset_closure a.2⟩)) = aN a
  rw [hinc]
  have he : e (evM.rangeRestrict (FreeCommRing.of a)) =
      Ideal.Quotient.mk (RingHom.ker evM) (FreeCommRing.of a) :=
    (RingHom.quotientKerEquivRange evM).injective (by rw [RingEquiv.apply_symm_apply]; rfl)
  rw [he]
  exact FreeCommRing.lift_of aN a

private noncomputable def acfFracHom {M N : Type}
    [Field M] [FirstOrder.Ring.CompatibleRing M]
    [Field N] [FirstOrder.Ring.CompatibleRing N]
    {A : Set M} [Language.ring[[A]].Structure N]
      [(Language.ring.lhomWithConstants A).IsExpansionOn N]
    (hmod : N ⊨ Language.ring[[A]].completeTheory M) :
    FractionRing (Subring.closure A) →+* N :=
  IsFractionRing.lift
    (subring_hom_of_completeType (M := M) (N := N) (A := A) hmod).choose_spec.1

private lemma acfFracHom_con {M N : Type}
    [Field M] [FirstOrder.Ring.CompatibleRing M]
    [Field N] [FirstOrder.Ring.CompatibleRing N]
    {A : Set M} [Language.ring[[A]].Structure N]
      [(Language.ring.lhomWithConstants A).IsExpansionOn N]
    (hmod : N ⊨ Language.ring[[A]].completeTheory M) (a : A) :
    acfFracHom hmod (algebraMap (Subring.closure A) (FractionRing (Subring.closure A))
      ⟨a.1, Subring.subset_closure a.2⟩) = (Language.ring.con a : N) := by
  dsimp only [acfFracHom]
  rw [IsFractionRing.lift_algebraMap]
  exact (subring_hom_of_completeType (M := M) (N := N) (A := A) hmod).choose_spec.2 a

private noncomputable def acfMinpoly {p : ℕ} {M : Type}
    [Field M] [FirstOrder.Ring.CompatibleRing M]
    (hM : M ⊨ Theory.ACF p) (A : Set M)
    (N₀ : (Language.ring[[A]].completeTheory M).ModelType) (x₀ : Fin 1 → N₀) :
    Polynomial (FractionRing (Subring.closure A)) :=
  let _ : Language.ring.Structure N₀ := (Language.ring.lhomWithConstants A).reduct N₀
  have _ : (Language.ring.lhomWithConstants A).IsExpansionOn N₀ :=
    (Language.ring.lhomWithConstants A).isExpansionOn_reduct N₀
  have _ : (N₀ : Type) ⊨ Theory.ACF p :=
    (LHom.onTheory_model (Language.ring.lhomWithConstants A) (Theory.ACF p)).mp
      (Theory.Model.mono N₀.is_model (Theory.model_iff_subset_completeTheory.mp
        ((LHom.onTheory_model (Language.ring.lhomWithConstants A) (Theory.ACF p)).mpr hM)))
  let _ : Field N₀ := FirstOrder.Field.fieldOfModelACF p N₀
  have _ : Theory.field.Model N₀ := FirstOrder.Field.modelField_of_modelACF p N₀
  let _ : FirstOrder.Ring.CompatibleRing N₀ := FirstOrder.Field.compatibleRingOfModelField N₀
  have hN₀ : (N₀ : Type) ⊨ Language.ring[[A]].completeTheory M :=
    ⟨fun σ hσ ↦ N₀.is_model.realize_of_mem σ hσ⟩
  let _ : Algebra (FractionRing (Subring.closure A)) N₀ := (acfFracHom hN₀).toAlgebra
  minpoly (FractionRing (Subring.closure A)) (x₀ 0)

private lemma acf_typeOf_eq_of_acfMinpoly_eq {p : ℕ} {M : Type}
    [Field M] [FirstOrder.Ring.CompatibleRing M]
    (hM : M ⊨ Theory.ACF p) (A : Set M)
    (N₁ N₂ : (Language.ring[[A]].completeTheory M).ModelType)
    (x₁ : Fin 1 → N₁) (x₂ : Fin 1 → N₂)
    (hmin : acfMinpoly hM A N₁ x₁ = acfMinpoly hM A N₂ x₂) :
    (Language.ring[[A]].completeTheory M).typeOf x₁ =
      (Language.ring[[A]].completeTheory M).typeOf x₂ := by
  classical
  let R₀ : Subring M := Subring.closure A
  let F : Type := FractionRing R₀
  let _ : Language.ring.Structure N₁ := (Language.ring.lhomWithConstants A).reduct N₁
  let _ : Language.ring.Structure N₂ := (Language.ring.lhomWithConstants A).reduct N₂
  have _ : (Language.ring.lhomWithConstants A).IsExpansionOn N₁ :=
    (Language.ring.lhomWithConstants A).isExpansionOn_reduct N₁
  have _ : (Language.ring.lhomWithConstants A).IsExpansionOn N₂ :=
    (Language.ring.lhomWithConstants A).isExpansionOn_reduct N₂
  have _ : (N₁ : Type) ⊨ Theory.ACF p :=
    (LHom.onTheory_model (Language.ring.lhomWithConstants A) (Theory.ACF p)).mp
      (Theory.Model.mono N₁.is_model (Theory.model_iff_subset_completeTheory.mp
        ((LHom.onTheory_model (Language.ring.lhomWithConstants A) (Theory.ACF p)).mpr hM)))
  have _ : (N₂ : Type) ⊨ Theory.ACF p :=
    (LHom.onTheory_model (Language.ring.lhomWithConstants A) (Theory.ACF p)).mp
      (Theory.Model.mono N₂.is_model (Theory.model_iff_subset_completeTheory.mp
        ((LHom.onTheory_model (Language.ring.lhomWithConstants A) (Theory.ACF p)).mpr hM)))
  let _ : Field N₁ := FirstOrder.Field.fieldOfModelACF p N₁
  let _ : Field N₂ := FirstOrder.Field.fieldOfModelACF p N₂
  have _ : Theory.field.Model N₁ := FirstOrder.Field.modelField_of_modelACF p N₁
  have _ : Theory.field.Model N₂ := FirstOrder.Field.modelField_of_modelACF p N₂
  let _ : FirstOrder.Ring.CompatibleRing N₁ := FirstOrder.Field.compatibleRingOfModelField N₁
  let _ : FirstOrder.Ring.CompatibleRing N₂ := FirstOrder.Field.compatibleRingOfModelField N₂
  have _ : IsAlgClosed N₁ := FirstOrder.Field.isAlgClosed_of_model_ACF p N₁
  have _ : IsAlgClosed N₂ := FirstOrder.Field.isAlgClosed_of_model_ACF p N₂
  have hN₁ : (N₁ : Type) ⊨ Language.ring[[A]].completeTheory M :=
    ⟨fun σ hσ ↦ N₁.is_model.realize_of_mem σ hσ⟩
  have hN₂ : (N₂ : Type) ⊨ Language.ring[[A]].completeTheory M :=
    ⟨fun σ hσ ↦ N₂.is_model.realize_of_mem σ hσ⟩
  let f₁ : F →+* N₁ := acfFracHom hN₁
  let f₂ : F →+* N₂ := acfFracHom hN₂
  let _ : Algebra F N₁ := f₁.toAlgebra
  let _ : Algebra F N₂ := f₂.toAlgebra
  let φ₁ : Polynomial F →ₐ[F] N₁ := Polynomial.aeval (x₁ 0)
  let φ₂ : Polynomial F →ₐ[F] N₂ := Polynomial.aeval (x₂ 0)
  have hker_eq : RingHom.ker φ₁.toRingHom = RingHom.ker φ₂.toRingHom := by
    change RingHom.ker φ₁ = RingHom.ker φ₂
    rw [minpoly.ker_aeval_eq_span_minpoly, minpoly.ker_aeval_eq_span_minpoly]
    exact congrArg (Ideal.span ∘ Set.singleton) hmin
  let S₁ : Subring N₁ := φ₁.toRingHom.range
  let e₁ : (Polynomial F ⧸ RingHom.ker φ₁.toRingHom) ≃+* S₁ :=
    RingHom.quotientKerEquivRange φ₁.toRingHom
  let l₂ : (Polynomial F ⧸ RingHom.ker φ₁.toRingHom) →+* N₂ :=
    Ideal.Quotient.lift (RingHom.ker φ₁.toRingHom) φ₂.toRingHom fun P hP ↦ by
      rw [hker_eq, RingHom.mem_ker] at hP
      exact hP
  let hSub : S₁ →+* N₂ := l₂.comp e₁.symm.toRingHom
  have hhSub_inj : Function.Injective hSub := by
    have hl₂_inj : Function.Injective l₂ := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective u
      change φ₂.toRingHom P = 0 at hu
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (by
        rw [hker_eq, RingHom.mem_ker]
        exact hu)
    exact hl₂_inj.comp e₁.symm.injective
  have he₁_mk : ∀ P : Polynomial F,
      e₁ (Ideal.Quotient.mk (RingHom.ker φ₁.toRingHom) P) = φ₁.toRingHom.rangeRestrict P :=
    fun _ ↦ rfl
  have hhSub_f : ∀ (y : F) (hy : f₁ y ∈ S₁), hSub ⟨f₁ y, hy⟩ = f₂ y := fun y hy ↦ by
    have hCy : (⟨f₁ y, hy⟩ : S₁) =
        e₁ (Ideal.Quotient.mk (RingHom.ker φ₁.toRingHom) (Polynomial.C y)) := by
      rw [he₁_mk]
      ext
      exact (Polynomial.aeval_C (x₁ 0) y).symm.trans rfl
    change l₂ (e₁.symm _) = f₂ y
    rw [hCy, e₁.symm_apply_apply]
    change φ₂ (Polynomial.C y) = f₂ y
    exact (Polynomial.aeval_C (x₂ 0) y).trans rfl
  have hhSub_x : ∀ (hx : x₁ 0 ∈ S₁), hSub ⟨x₁ 0, hx⟩ = x₂ 0 := fun hx ↦ by
    have hX : (⟨x₁ 0, hx⟩ : S₁) =
        e₁ (Ideal.Quotient.mk (RingHom.ker φ₁.toRingHom) Polynomial.X) := by
      rw [he₁_mk]
      ext
      exact (Polynomial.aeval_X (x₁ 0)).symm
    change l₂ (e₁.symm _) = x₂ 0
    rw [hX, e₁.symm_apply_apply]
    change φ₂ Polynomial.X = x₂ 0
    exact Polynomial.aeval_X (x₂ 0)
  refine SetLike.ext fun σ ↦ ?_
  obtain ⟨ψ, rfl⟩ := Formula.equivSentence.surjective σ
  rw [Theory.CompleteType.formula_mem_typeOf, Theory.CompleteType.formula_mem_typeOf]
  rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv,
    Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
  let φ : Language.ring.Formula (A ⊕ Fin 1) := BoundedFormula.constantsVarsEquiv ψ
  let arg₁ : A ⊕ Fin 1 → S₁ := Sum.elim
    (fun a ↦ ⟨f₁ (algebraMap R₀ F ⟨a.1, Subring.subset_closure a.2⟩),
      ⟨Polynomial.C (algebraMap R₀ F ⟨a.1, Subring.subset_closure a.2⟩),
        (Polynomial.aeval_C (x₁ 0) _).trans rfl⟩⟩)
    (fun _ ↦ ⟨x₁ 0, ⟨Polynomial.X, Polynomial.aeval_X (x₁ 0)⟩⟩)
  have h1 : (fun i : A ⊕ Fin 1 ↦ (arg₁ i : N₁)) =
      Sum.elim (fun a : A ↦ (Language.ring.con a : N₁)) x₁ := by
    ext (a | i)
    · exact acfFracHom_con hN₁ a
    · rw [Fin.eq_zero i]; rfl
  have h2 : (fun i : A ⊕ Fin 1 ↦ hSub (arg₁ i)) =
      Sum.elim (fun a : A ↦ (Language.ring.con a : N₂)) x₂ := by
    ext (a | i)
    · exact (hhSub_f _ _).trans (acfFracHom_con hN₂ a)
    · rw [Fin.eq_zero i]; exact hhSub_x _
  have htr := IsAlgClosed.realize_formula_of_subring_injective S₁ hSub hhSub_inj φ arg₁
  rw [h1, h2] at htr
  exact htr

open Polynomial in
/-- For every `p : ℕ`, `Theory.ACF p` is `ω`-stable (`(Theory.ACF p).IsOmegaStable`). -/
theorem isOmegaStable_acf (p : ℕ) : (Theory.ACF p).IsOmegaStable := by
  classical
  rw [Theory.isOmegaStable_iff, Theory.isStableInPower_iff]
  intro M _ _ hM A hA
  let _ : Field M := FirstOrder.Field.fieldOfModelACF p M
  have _ : Theory.field.Model M := FirstOrder.Field.modelField_of_modelACF p M
  let _ : FirstOrder.Ring.CompatibleRing M := FirstOrder.Field.compatibleRingOfModelField M
  let R₀ : Subring M := Subring.closure A
  let F : Type := FractionRing R₀
  have hCountR₀ : Countable R₀ := countable_subring_closure (Cardinal.mk_le_aleph0_iff.mp hA)
  have hCountF : Countable F := countable_fractionRing hCountR₀
  have hCountPoly : Countable F[X] := Cardinal.mk_le_aleph0_iff.mp (by
    refine Polynomial.cardinalMk_le_max.trans ?_
    simp [Cardinal.mk_le_aleph0])
  let witN (q : (Language.ring[[A]].completeTheory M).CompleteType (Fin 1)) :
      (Language.ring[[A]].completeTheory M).ModelType :=
    ((Language.ring[[A]].completeTheory M).exists_modelType_is_realized_in q).choose
  have hwit_ex (q : (Language.ring[[A]].completeTheory M).CompleteType (Fin 1)) :
      ∃ x₀ : Fin 1 → witN q, (Language.ring[[A]].completeTheory M).typeOf x₀ = q :=
    ((Language.ring[[A]].completeTheory M).exists_modelType_is_realized_in q).choose_spec
  let witX (q : (Language.ring[[A]].completeTheory M).CompleteType (Fin 1)) :
      Fin 1 → witN q := (hwit_ex q).choose
  let key : (Language.ring[[A]].completeTheory M).CompleteType (Fin 1) → F[X] :=
    fun q ↦ acfMinpoly hM A (witN q) (witX q)
  have hkey_inj : Function.Injective key := fun q₁ q₂ hmin ↦ by
    rw [← (hwit_ex q₁).choose_spec, ← (hwit_ex q₂).choose_spec]
    exact acf_typeOf_eq_of_acfMinpoly_eq hM A (witN q₁) (witN q₂) (witX q₁) (witX q₂) hmin
  exact (Cardinal.mk_le_of_injective hkey_inj).trans Cardinal.mk_le_aleph0

private lemma not_isDistal_acf_of_field (p : ℕ) (k : Type) [Field k] [CharP k p] :
    ¬ (Theory.ACF p).IsDistal := by
  classical
  intro hdist
  let Idx : Type := (ℚ ⊕ₗ Unit) ⊕ₗ ℚ
  let R : Type := MvPolynomial Idx k
  let F : Type := FractionRing R
  let K : Type := AlgebraicClosure F
  have _ : CharP R p := charP_of_injective_algebraMap (MvPolynomial.C_injective Idx k) p
  have _ : CharP F p := charP_of_injective_algebraMap (IsFractionRing.injective R F) p
  let _ : FirstOrder.Ring.CompatibleRing K := FirstOrder.Ring.compatibleRingOfRing K
  have hK_mod : K ⊨ Theory.ACF p := inferInstance
  let emb : Idx → K := fun i ↦ algebraMap F K (algebraMap R F (MvPolynomial.X i))
  have hemb_inj : Function.Injective emb :=
    (RingHom.injective (algebraMap F K)).comp
      ((IsFractionRing.injective R F).comp (MvPolynomial.X_injective))
  let autOfPerm (π : Equiv.Perm Idx) : K ≃[Language.ring] K :=
    let eR : R ≃+* R := (MvPolynomial.renameEquiv k π).toRingEquiv
    let eF : F ≃+* F := IsFractionRing.ringEquivOfRingEquiv eR
    let eK : K ≃+* K := IsAlgClosure.equivOfEquiv K K eF
    FirstOrder.Ring.languageEquivEquivRingEquiv.symm eK
  have haut_emb (π : Equiv.Perm Idx) (i : Idx) : autOfPerm π (emb i) = emb (π i) := by
    change IsAlgClosure.equivOfEquiv K K
      (IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.renameEquiv k π).toRingEquiv)
      (algebraMap F K (algebraMap R F (MvPolynomial.X i))) =
      algebraMap F K (algebraMap R F (MvPolynomial.X (π i)))
    rw [IsAlgClosure.equivOfEquiv_algebraMap, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    simp [MvPolynomial.renameEquiv_apply]; rfl
  let seq : Idx → Fin 1 → K := fun i _ ↦ emb i
  let cut : Idx := toLex (Sum.inl (toLex (Sum.inr ())))
  let aStar : K := emb cut
  have hind0 : Language.ring.IsIndiscernibleSeq (∅ : Set K) seq := by
    rw [isIndiscernibleSeq_iff]
    intro n f g hf hg ψ
    obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair f g hf.injective hg.injective
    let σ := autOfPerm π
    have hcomp : (fun q : Fin n × Fin 1 ↦ seq (g q.1) q.2) =
        σ ∘ fun q : Fin n × Fin 1 ↦ seq (f q.1) q.2 := by
      ext q
      change emb (g q.1) = σ (emb (f q.1))
      rw [haut_emb π (f q.1), hπ q.1]
    rw [hcomp]
    exact ((Equiv.fixesPointwise_empty σ).realize_formula_iff ψ _).symm
  have hindA_sub : Language.ring.IsIndiscernibleSeq {aStar} (seq ∘ distalCutEmbed) := by
    rw [isIndiscernibleSeq_iff]
    intro n f g hf hg ψ
    let P : Idx → Prop := fun i ↦ i = cut
    let f' : Fin n → {i : Idx // ¬ P i} :=
      fun t ↦ ⟨distalCutEmbed (f t), distalCutEmbed_ne_cut (f t)⟩
    let g' : Fin n → {i : Idx // ¬ P i} :=
      fun t ↦ ⟨distalCutEmbed (g t), distalCutEmbed_ne_cut (g t)⟩
    have hf'_inj : Function.Injective f' := fun t₁ t₂ h ↦
      hf.injective (strictMono_distalCutEmbed.injective (congrArg Subtype.val h))
    have hg'_inj : Function.Injective g' := fun t₁ t₂ h ↦
      hg.injective (strictMono_distalCutEmbed.injective (congrArg Subtype.val h))
    obtain ⟨π₀, hπ₀⟩ := Equiv.Perm.exists_extending_pair f' g' hf'_inj hg'_inj
    let π : Equiv.Perm Idx := Equiv.Perm.subtypeCongr (Equiv.refl {i : Idx // P i}) π₀
    let σ := autOfPerm π
    have hσ_fix : σ.FixesPointwise {aStar} := by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      change autOfPerm π (emb cut) = emb cut
      rw [haut_emb π cut]
      have hcut : π cut = cut := Equiv.Perm.subtypeCongr.left_apply _ π₀ rfl
      rw [hcut]
    have hcomp : (fun q : Fin n × Fin 1 ↦ (seq ∘ distalCutEmbed) (g q.1) q.2) =
        σ ∘ fun q : Fin n × Fin 1 ↦ (seq ∘ distalCutEmbed) (f q.1) q.2 := by
      ext q
      change emb (distalCutEmbed (g q.1)) = σ (emb (distalCutEmbed (f q.1)))
      rw [haut_emb π (distalCutEmbed (f q.1))]
      have hmap : π (distalCutEmbed (f q.1)) = distalCutEmbed (g q.1) := by
        have hright := Equiv.Perm.subtypeCongr.right_apply
          (Equiv.refl {i : Idx // P i}) π₀ (distalCutEmbed_ne_cut (f q.1))
        exact hright.trans (congrArg Subtype.val (hπ₀ q.1))
      rw [hmap]
    rw [hcomp]
    exact (hσ_fix.realize_formula_iff ψ _).symm
  have hdistK : Language.ring.IsDistalIn K := Theory.isDistal_iff.mp hdist K hK_mod
  have hindA : Language.ring.IsIndiscernibleSeq {aStar} seq :=
    (isDistalIn_iff.mp hdistK) 1 ℚ ℚ {aStar} seq hind0 hindA_sub
  let i₀ : Idx := distalCutEmbed (toLex (Sum.inl (0 : ℚ)))
  have heq := (hindA.sameTupleTypeOver cut i₀).eq_mem_iff (i := 0) (Set.mem_singleton aStar)
  have heq_emb : emb i₀ = emb cut := heq.mp rfl
  exact distalCutEmbed_ne_cut (toLex (Sum.inl (0 : ℚ))) (hemb_inj heq_emb)

/-- For every `p : ℕ` with `p = 0 ∨ p.Prime`, the theory `Theory.ACF p` is not distal. -/
theorem not_isDistal_acf {p : ℕ} (hp : p = 0 ∨ p.Prime) : ¬ (Theory.ACF p).IsDistal := by
  rcases hp with rfl | hp
  · exact not_isDistal_acf_of_field 0 ℚ
  · have : Fact p.Prime := ⟨hp⟩
    exact not_isDistal_acf_of_field p (ZMod p)

-- Canonical separation witness for `DLO` and `ACF_p`: `DLO` is distal, `NIP`, and admits
-- strong honest definitions and weak distal cell decompositions, whereas `ACF_p` (`p = 0` or `p`
-- prime) is `ω`-stable, stable, and `NIP`, yet non-distal.
example :
    Language.order.dlo.IsDistal ∧
    Language.order.dlo.IsNIP ∧
    TheoryAdmitsWeakDistalDecomp Language.order.dlo ∧
    TheoryHasStrongHonestDef Language.order.dlo ∧
    ∀ p : ℕ, p = 0 ∨ p.Prime →
      (Theory.ACF p).IsOmegaStable ∧
      (Theory.ACF p).IsStable ∧
      (Theory.ACF p).IsNIP ∧
      ¬ (Theory.ACF p).IsDistal := by
  refine ⟨isDistal_dlo, isNIP_dlo, theoryAdmitsWeakDistalDecomp_dlo,
    theoryHasStrongHonestDef_dlo, fun p hp ↦ ?_⟩
  have hω : (Theory.ACF p).IsOmegaStable := isOmegaStable_acf p
  have hst : (Theory.ACF p).IsStable := hω.isStable
  exact ⟨hω, hst, hst.isNIP, not_isDistal_acf hp⟩

end CanonicalWitnesses

end PaperLib.ModelTheory.NIP
