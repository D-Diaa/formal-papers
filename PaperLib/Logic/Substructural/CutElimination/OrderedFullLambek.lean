/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Lattice.InvolutiveResiduatedLattice.Basic

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Quot
import Mathlib.Order.Basic
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Lattice

/-!
# Non-Commutative Full Lambek Calculus: Cut-Elimination and Algebraic Completeness

This module develops the syntactic proof theory and algebraic semantics of the contraction-free
non-commutative Full Lambek calculus ($\mathrm{FL}$) under standard Lean axioms.

## Main definitions

* `PaperLib.Logic.Substructural.OrderedFLFormula`,
  `PaperLib.Logic.Substructural.OrderedFLDeriv`,
  `PaperLib.Logic.Substructural.OrderedFLDerivable`: formulas, syntactic weights, finite subformula
  sets, and ordered list-context single-succedent sequent derivations.
* `PaperLib.Logic.Substructural.decideOrderedFL`: computable bounded backward proof-search decision
  procedure for cut-free $\mathrm{FL}$.
* `PaperLib.Logic.Substructural.orderedFLEval`,
  `PaperLib.Logic.Substructural.orderedFLCtxEval`,
  `PaperLib.Logic.Substructural.PointedPowerMonoid`: algebraic interpretation in bounded pointed
  residuated lattices and the pointed power-monoid construction.

## Main results

* `PaperLib.Logic.Substructural.orderedFL_subformulaProperty`: subformula property for cut-free
  derivations in non-commutative $\mathrm{FL}$.
* `PaperLib.Logic.Substructural.orderedFL_cutElimination`: constructive Gentzen cut-elimination via
  double induction on cut-formula weight and derivation height.
* `PaperLib.Logic.Substructural.decideOrderedFL_iff`,
  `PaperLib.Logic.Substructural.instDecidableOrderedFLCutFree`,
  `PaperLib.Logic.Substructural.instDecidableOrderedFLDerivable`: soundness, completeness, and
  decidability of $\mathrm{FL}$.
* `PaperLib.Logic.Substructural.orderedFL_sound`,
  `PaperLib.Logic.Substructural.orderedFL_sound_and_complete_pointedResiduatedLattice`: soundness
  and Lindenbaum–Tarski completeness over bounded `PointedResiduatedLattice`.
* `PaperLib.Logic.Substructural.orderedFL_not_comm`,
  `PaperLib.Logic.Substructural.PointedPowerMonoid.not_isComm_end_int`: failure of exchange in
  $\mathrm{FL}$ and non-commutativity of the pointed power-monoid over `Function.End ℤ`.

## References

* H. Ono and Y. Komori, *Logics without the contraction rule*, Journal of Symbolic Logic **50**
  (1985), no. 1, 169–201, doi:10.2307/2273798.
* N. Galatos, P. Jipsen, T. Kowalski, and H. Ono, *Residuated Lattices: An Algebraic Glimpse at
  Substructural Logics*, Studies in Logic and the Foundations of Mathematics, Vol. 151, Elsevier
  (2007), Ch. 2–3, doi:10.1016/S0049-237X(07)X8002-9.
* V. M. Abrusci, *Phase semantics and sequent calculus for pure noncommutative classical linear
  propositional logic*, Journal of Symbolic Logic **56** (1991), no. 4, 1403–1451,
  doi:10.2307/2275485.

## Tags

substructural logic, Full Lambek calculus, cut elimination, residuated lattice, decidability
-/

public section

namespace PaperLib.Logic.Substructural

universe u v

/-! ### Private List Splitting Helpers -/

private theorem list_split_elem {α : Type*} {l₁ l₂ Γ₁ Γ₂ : List α} {a : α}
    (h : l₁ ++ l₂ = Γ₁ ++ [a] ++ Γ₂) :
    (∃ m, l₁ = Γ₁ ++ [a] ++ m ∧ Γ₂ = m ++ l₂) ∨
    (∃ m, l₂ = m ++ [a] ++ Γ₂ ∧ Γ₁ = l₁ ++ m) := by
  rw [List.append_assoc] at h
  rcases List.append_eq_append_iff.mp h with ⟨m, rfl, hm⟩ | ⟨m, rfl, hm⟩
  · exact Or.inr ⟨m, by simpa [List.append_assoc] using hm, rfl⟩
  · cases m with
    | nil => exact Or.inr ⟨[], by simpa using hm.symm, by simp⟩
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at hm
      exact Or.inl ⟨xs, by simp [hm.1], hm.2⟩

private theorem list_mid_eq_mid {α : Type*} {l₁ l₂ Γ₁ Γ₂ : List α} {p a : α}
    (h : l₁ ++ [p] ++ l₂ = Γ₁ ++ [a] ++ Γ₂) :
    (∃ m, Γ₁ = l₁ ++ [p] ++ m ∧ l₂ = m ++ [a] ++ Γ₂) ∨
    (l₁ = Γ₁ ∧ p = a ∧ l₂ = Γ₂) ∨
    (∃ m, l₁ = Γ₁ ++ [a] ++ m ∧ Γ₂ = m ++ [p] ++ l₂) := by
  have h' : l₁ ++ (p :: l₂) = Γ₁ ++ [a] ++ Γ₂ := by simpa [List.append_assoc] using h
  rcases list_split_elem h' with ⟨m, hm1, hm2⟩ | ⟨m, hm1, hm2⟩
  · exact Or.inr (Or.inr ⟨m, hm1, by simpa [List.append_assoc] using hm2⟩)
  · cases m with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hm1
      exact Or.inr (Or.inl ⟨by simpa using hm2.symm, hm1.1, hm1.2⟩)
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at hm1
      exact Or.inl ⟨ys, by simp [hm2, hm1.1, List.append_assoc], hm1.2⟩

private def listSplits {α : Type*} : List α → List (List α × List α)
  | [] => [([], [])]
  | x :: xs => ([], x :: xs) :: (listSplits xs).map fun p => (x :: p.1, p.2)

private theorem mem_listSplits_iff {α : Type*} :
    ∀ {l l₁ l₂ : List α}, (l₁, l₂) ∈ listSplits l ↔ l₁ ++ l₂ = l
  | [], l₁, l₂ => by simp [listSplits]
  | x :: xs, l₁, l₂ => by
      simp only [listSplits, List.mem_cons, List.mem_map, Prod.mk.injEq, Prod.exists]
      refine ⟨?_, fun h => ?_⟩
      · rintro (⟨rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩)
        · rfl
        · rw [← (mem_listSplits_iff (l := xs)).mp hab]; rfl
      · cases l₁ with
        | nil => exact Or.inl ⟨rfl, by simpa using h⟩
        | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at h
          exact Or.inr ⟨ys, l₂, (mem_listSplits_iff (l := xs)).mpr h.2, by simp [h.1], rfl⟩

private def listElemSplits {α : Type*} : List α → List (List α × α × List α)
  | [] => []
  | x :: xs => ([], x, xs) :: (listElemSplits xs).map fun t => (x :: t.1, t.2.1, t.2.2)

private theorem mem_listElemSplits_iff {α : Type*} :
    ∀ {l l₁ l₂ : List α} {a : α}, (l₁, a, l₂) ∈ listElemSplits l ↔ l₁ ++ [a] ++ l₂ = l
  | [], l₁, l₂, a => by simp [listElemSplits]
  | x :: xs, l₁, l₂, a => by
      simp only [listElemSplits, List.mem_cons, List.mem_map, Prod.mk.injEq, Prod.exists]
      refine ⟨?_, fun h => ?_⟩
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨u, y, v, huv, rfl, rfl, rfl⟩)
        · rfl
        · rw [← (mem_listElemSplits_iff (l := xs)).mp huv]; rfl
      · cases l₁ with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
          exact Or.inl ⟨rfl, h.1, h.2⟩
        | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at h
          exact Or.inr ⟨ys, a, l₂, (mem_listElemSplits_iff (l := xs)).mpr h.2,
            by simp [h.1], rfl, rfl⟩

/-! ### Non-Commutative Full Lambek Calculus FL -/

/-- Formulas of the non-commutative Full Lambek calculus ($\mathrm{FL}$) over atoms `α`. -/
inductive OrderedFLFormula (α : Type u) : Type u
  | atom (a : α) | one | zero | top | bot
  | tensor (A B : OrderedFLFormula α) | ldiv (A B : OrderedFLFormula α)
  | rdiv (A B : OrderedFLFormula α) | «with» (A B : OrderedFLFormula α)
  | plus (A B : OrderedFLFormula α)
  deriving DecidableEq

namespace OrderedFLFormula

variable {α : Type u}

/-- Syntactic node weight of an `OrderedFLFormula`, strictly positive on every formula. -/
@[expose] def weight : OrderedFLFormula α → ℕ
  | .atom _ | .one | .zero | .top | .bot => 1
  | .tensor A B | .ldiv A B | .rdiv A B | .«with» A B | .plus A B => A.weight + B.weight + 1

/-- Every `OrderedFLFormula` has positive weight. -/
theorem weight_pos : ∀ A : OrderedFLFormula α, 0 < A.weight
  | .atom _ | .one | .zero | .top | .bot => Nat.zero_lt_one
  | .tensor _ _ | .ldiv _ _ | .rdiv _ _ | .«with» _ _ | .plus _ _ => Nat.succ_pos _

/-- Finite set of all syntactic subformulas of an `OrderedFLFormula`. -/
@[expose] def subformulas [DecidableEq α] : OrderedFLFormula α → Finset (OrderedFLFormula α)
  | .atom a => {.atom a} | .one => {.one} | .zero => {.zero} | .top => {.top} | .bot => {.bot}
  | .tensor A B => insert (.tensor A B) (A.subformulas ∪ B.subformulas)
  | .ldiv A B => insert (.ldiv A B) (A.subformulas ∪ B.subformulas)
  | .rdiv A B => insert (.rdiv A B) (A.subformulas ∪ B.subformulas)
  | .«with» A B => insert (.«with» A B) (A.subformulas ∪ B.subformulas)
  | .plus A B => insert (.plus A B) (A.subformulas ∪ B.subformulas)

/-- Every formula belongs to its own set of subformulas. -/
@[simp] theorem self_mem_subformulas [DecidableEq α] : ∀ A : OrderedFLFormula α, A ∈ A.subformulas
  | .atom _ | .one | .zero | .top | .bot => by simp [subformulas]
  | .tensor _ _ | .ldiv _ _ | .rdiv _ _ | .«with» _ _ | .plus _ _ => by simp [subformulas]

/-- Subformula membership is transitive. -/
theorem subformulas_subset_of_mem [DecidableEq α] :
    ∀ {A B : OrderedFLFormula α}, A ∈ B.subformulas → A.subformulas ⊆ B.subformulas
  | _, .atom _, h | _, .one, h | _, .zero, h | _, .top, h | _, .bot, h => by
      simp only [subformulas, Finset.mem_singleton] at h; subst h; exact Finset.Subset.rfl
  | _, .tensor _ _, h | _, .ldiv _ _, h | _, .rdiv _ _, h
  | _, .«with» _ _, h | _, .plus _ _, h => by
      simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | h1 | h2
      · exact Finset.Subset.rfl
      · exact (subformulas_subset_of_mem h1).trans
          (Finset.subset_union_left.trans (Finset.subset_insert _ _))
      · exact (subformulas_subset_of_mem h2).trans
          (Finset.subset_union_right.trans (Finset.subset_insert _ _))

end OrderedFLFormula

/-- Total syntactic weight of an ordered $\mathrm{FL}$ sequent `Γ ⊢ A`. -/
@[expose] def orderedSeqWeight {α : Type u} (Γ : List (OrderedFLFormula α))
    (A : OrderedFLFormula α) : ℕ :=
  (Γ.map OrderedFLFormula.weight).sum + A.weight

private theorem orderedSeqWeight_pos {α : Type u} (Γ : List (OrderedFLFormula α))
    (A : OrderedFLFormula α) : 0 < orderedSeqWeight Γ A :=
  Nat.add_pos_right _ A.weight_pos

/-- Finite set of all syntactic subformulas occurring in an ordered $\mathrm{FL}$ sequent. -/
@[expose] def orderedSeqSubformulas {α : Type u} [DecidableEq α]
    (Γ : List (OrderedFLFormula α)) (A : OrderedFLFormula α) : Finset (OrderedFLFormula α) :=
  Γ.toFinset.biUnion OrderedFLFormula.subformulas ∪ A.subformulas

private theorem orderedSeqSubformulas_subset_of_mem {α : Type u} [DecidableEq α]
    {Γ Δ : List (OrderedFLFormula α)} {A B : OrderedFLFormula α}
    (hΓ : ∀ X ∈ Γ, X ∈ orderedSeqSubformulas Δ B)
    (hA : A ∈ orderedSeqSubformulas Δ B) :
    orderedSeqSubformulas Γ A ⊆ orderedSeqSubformulas Δ B := by
  intro X hX
  have hsub : ∀ Y ∈ orderedSeqSubformulas Δ B, Y.subformulas ⊆ orderedSeqSubformulas Δ B := by
    intro Y hY
    rcases Finset.mem_union.mp hY with h1 | h2
    · rcases Finset.mem_biUnion.mp h1 with ⟨Z, hZ, hYZ⟩
      exact (OrderedFLFormula.subformulas_subset_of_mem hYZ).trans
        (Finset.subset_union_left.trans' (Finset.subset_biUnion_of_mem _ hZ))
    · exact (OrderedFLFormula.subformulas_subset_of_mem h2).trans Finset.subset_union_right
  rcases Finset.mem_union.mp hX with h1 | h2
  · rcases Finset.mem_biUnion.mp h1 with ⟨Y, hY, hXY⟩
    exact hsub Y (hΓ Y (List.mem_toFinset.mp hY)) hXY
  · exact hsub A hA h2

/-- Ordered-context single-succedent sequent derivations for non-commutative $\mathrm{FL}$
parameterized by `bCut : Bool`. -/
inductive OrderedFLDeriv (bCut : Bool) {α : Type u} :
    List (OrderedFLFormula α) → OrderedFLFormula α → Type u
  | ax (A : OrderedFLFormula α) : OrderedFLDeriv bCut [A] A
  | oneR : OrderedFLDeriv bCut [] .one
  | oneL {Γ₁ Γ₂ C} :
      OrderedFLDeriv bCut (Γ₁ ++ Γ₂) C → OrderedFLDeriv bCut (Γ₁ ++ [.one] ++ Γ₂) C
  | topR (Γ : List (OrderedFLFormula α)) : OrderedFLDeriv bCut Γ .top
  | botL (Γ₁ Γ₂ : List (OrderedFLFormula α)) (C : OrderedFLFormula α) :
      OrderedFLDeriv bCut (Γ₁ ++ [.bot] ++ Γ₂) C
  | tensorL {Γ₁ Γ₂} {A B C : OrderedFLFormula α} :
      OrderedFLDeriv bCut (Γ₁ ++ [A, B] ++ Γ₂) C →
      OrderedFLDeriv bCut (Γ₁ ++ [A.tensor B] ++ Γ₂) C
  | tensorR {Γ₁ Γ₂} {A B : OrderedFLFormula α} :
      OrderedFLDeriv bCut Γ₁ A → OrderedFLDeriv bCut Γ₂ B →
      OrderedFLDeriv bCut (Γ₁ ++ Γ₂) (A.tensor B)
  | ldivL {Γ₁ Δ Γ₂} {A B C : OrderedFLFormula α} :
      OrderedFLDeriv bCut Δ A → OrderedFLDeriv bCut (Γ₁ ++ [B] ++ Γ₂) C →
      OrderedFLDeriv bCut (Γ₁ ++ Δ ++ [A.ldiv B] ++ Γ₂) C
  | ldivR {Γ} {A B : OrderedFLFormula α} :
      OrderedFLDeriv bCut (A :: Γ) B → OrderedFLDeriv bCut Γ (A.ldiv B)
  | rdivL {Γ₁ Δ Γ₂} {A B C : OrderedFLFormula α} :
      OrderedFLDeriv bCut Δ A → OrderedFLDeriv bCut (Γ₁ ++ [B] ++ Γ₂) C →
      OrderedFLDeriv bCut (Γ₁ ++ [B.rdiv A] ++ Δ ++ Γ₂) C
  | rdivR {Γ} {A B : OrderedFLFormula α} :
      OrderedFLDeriv bCut (Γ ++ [A]) B → OrderedFLDeriv bCut Γ (B.rdiv A)
  | withL₁ {Γ₁ Γ₂} {A B C : OrderedFLFormula α} :
      OrderedFLDeriv bCut (Γ₁ ++ [A] ++ Γ₂) C →
      OrderedFLDeriv bCut (Γ₁ ++ [A.«with» B] ++ Γ₂) C
  | withL₂ {Γ₁ Γ₂} {A B C : OrderedFLFormula α} :
      OrderedFLDeriv bCut (Γ₁ ++ [B] ++ Γ₂) C →
      OrderedFLDeriv bCut (Γ₁ ++ [A.«with» B] ++ Γ₂) C
  | withR {Γ} {A B : OrderedFLFormula α} :
      OrderedFLDeriv bCut Γ A → OrderedFLDeriv bCut Γ B →
      OrderedFLDeriv bCut Γ (A.«with» B)
  | plusL {Γ₁ Γ₂} {A B C : OrderedFLFormula α} :
      OrderedFLDeriv bCut (Γ₁ ++ [A] ++ Γ₂) C → OrderedFLDeriv bCut (Γ₁ ++ [B] ++ Γ₂) C →
      OrderedFLDeriv bCut (Γ₁ ++ [A.plus B] ++ Γ₂) C
  | plusR₁ {Γ} {A B : OrderedFLFormula α} :
      OrderedFLDeriv bCut Γ A → OrderedFLDeriv bCut Γ (A.plus B)
  | plusR₂ {Γ} {A B : OrderedFLFormula α} :
      OrderedFLDeriv bCut Γ B → OrderedFLDeriv bCut Γ (A.plus B)
  | cut {Γ₁ Δ Γ₂} {A C : OrderedFLFormula α} (hcut : bCut = true) :
      OrderedFLDeriv bCut Δ A → OrderedFLDeriv bCut (Γ₁ ++ [A] ++ Γ₂) C →
      OrderedFLDeriv bCut (Γ₁ ++ Δ ++ Γ₂) C

namespace OrderedFLDeriv

private def height {bCut : Bool} {α : Type u} :
    ∀ {Γ : List (OrderedFLFormula α)} {A : OrderedFLFormula α}, OrderedFLDeriv bCut Γ A → ℕ
  | _, _, .ax _ | _, _, .oneR | _, _, .topR _ | _, _, .botL _ _ _ => 1
  | _, _, .oneL d | _, _, .tensorL d | _, _, .ldivR d | _, _, .rdivR d
  | _, _, .withL₁ d | _, _, .withL₂ d | _, _, .plusR₁ d | _, _, .plusR₂ d => d.height + 1
  | _, _, .tensorR d₁ d₂ | _, _, .ldivL d₁ d₂ | _, _, .rdivL d₁ d₂
  | _, _, .withR d₁ d₂ | _, _, .plusL d₁ d₂ | _, _, .cut _ d₁ d₂ => max d₁.height d₂.height + 1

/-- Embed a cut-free `OrderedFLDeriv` into one with cuts enabled. -/
def embedCut {α : Type u} :
    ∀ {Γ : List (OrderedFLFormula α)} {A : OrderedFLFormula α},
      OrderedFLDeriv false Γ A → OrderedFLDeriv true Γ A
  | _, _, .ax A => .ax A
  | _, _, .oneR => .oneR
  | _, _, .oneL d => .oneL d.embedCut
  | _, _, .topR Γ => .topR Γ
  | _, _, .botL Γ₁ Γ₂ C => .botL Γ₁ Γ₂ C
  | _, _, .tensorL d => .tensorL d.embedCut
  | _, _, .tensorR d₁ d₂ => .tensorR d₁.embedCut d₂.embedCut
  | _, _, .ldivL d₁ d₂ => .ldivL d₁.embedCut d₂.embedCut
  | _, _, .ldivR d => .ldivR d.embedCut
  | _, _, .rdivL d₁ d₂ => .rdivL d₁.embedCut d₂.embedCut
  | _, _, .rdivR d => .rdivR d.embedCut
  | _, _, .withL₁ d => .withL₁ d.embedCut
  | _, _, .withL₂ d => .withL₂ d.embedCut
  | _, _, .withR d₁ d₂ => .withR d₁.embedCut d₂.embedCut
  | _, _, .plusL d₁ d₂ => .plusL d₁.embedCut d₂.embedCut
  | _, _, .plusR₁ d => .plusR₁ d.embedCut
  | _, _, .plusR₂ d => .plusR₂ d.embedCut

/-- Predicate stating that every formula occurring in every sequent of `d` belongs to `S`. -/
@[expose] def AllFormulasIn {bCut : Bool} {α : Type u} [DecidableEq α]
    (S : Finset (OrderedFLFormula α)) :
    ∀ {Γ : List (OrderedFLFormula α)} {A : OrderedFLFormula α}, OrderedFLDeriv bCut Γ A → Prop
  | Γ, A, d =>
    match d with
    | .ax _ | .oneR | .topR _ | .botL _ _ _ =>
        (∀ X ∈ Γ, X ∈ S) ∧ A ∈ S
    | .oneL d | .tensorL d | .ldivR d | .rdivR d
    | .withL₁ d | .withL₂ d | .plusR₁ d | .plusR₂ d =>
        ((∀ X ∈ Γ, X ∈ S) ∧ A ∈ S) ∧ d.AllFormulasIn S
    | .tensorR d₁ d₂ | .ldivL d₁ d₂ | .rdivL d₁ d₂
    | .withR d₁ d₂ | .plusL d₁ d₂ | .cut _ d₁ d₂ =>
        ((∀ X ∈ Γ, X ∈ S) ∧ A ∈ S) ∧ d₁.AllFormulasIn S ∧ d₂.AllFormulasIn S

/-- Monotonicity of `OrderedFLDeriv.AllFormulasIn` with respect to set inclusion. -/
theorem allFormulasIn_mono {bCut : Bool} {α : Type u} [DecidableEq α]
    {S₁ S₂ : Finset (OrderedFLFormula α)} (hS : S₁ ⊆ S₂) :
    ∀ {Γ : List (OrderedFLFormula α)} {A : OrderedFLFormula α} {d : OrderedFLDeriv bCut Γ A},
      d.AllFormulasIn S₁ → d.AllFormulasIn S₂ := by
  intro Γ A d h
  induction d with
  | ax _ | oneR | topR _ | botL _ _ _ => exact ⟨fun X hX => hS (h.1 X hX), hS h.2⟩
  | oneL _ ih | tensorL _ ih | ldivR _ ih | rdivR _ ih
  | withL₁ _ ih | withL₂ _ ih | plusR₁ _ ih | plusR₂ _ ih =>
      exact ⟨⟨fun X hX => hS (h.1.1 X hX), hS h.1.2⟩, ih h.2⟩
  | tensorR _ _ ih₁ ih₂ | ldivL _ _ ih₁ ih₂ | rdivL _ _ ih₁ ih₂
  | withR _ _ ih₁ ih₂ | plusL _ _ ih₁ ih₂ | cut _ _ _ ih₁ ih₂ =>
      exact ⟨⟨fun X hX => hS (h.1.1 X hX), hS h.1.2⟩, ih₁ h.2.1, ih₂ h.2.2⟩

end OrderedFLDeriv

/-- Provability predicate for ordered-context non-commutative $\mathrm{FL}$. -/
@[expose] def OrderedFLDerivable (bCut : Bool) {α : Type u}
    (Γ : List (OrderedFLFormula α)) (A : OrderedFLFormula α) : Prop :=
  Nonempty (OrderedFLDeriv bCut Γ A)

/-- Definitional unfolding of `OrderedFLDerivable`. -/
theorem orderedFLDerivable_def (bCut : Bool) {α : Type u}
    (Γ : List (OrderedFLFormula α)) (A : OrderedFLFormula α) :
    OrderedFLDerivable bCut Γ A ↔ Nonempty (OrderedFLDeriv bCut Γ A) := Iff.rfl

/-- Subformula property for cut-free derivations in non-commutative $\mathrm{FL}$. -/
theorem orderedFL_subformulaProperty {α : Type u} [DecidableEq α] :
    ∀ {Γ : List (OrderedFLFormula α)} {A : OrderedFLFormula α} (d : OrderedFLDeriv false Γ A),
      d.AllFormulasIn (orderedSeqSubformulas Γ A) := by
  have hctx : ∀ {Γ' : List (OrderedFLFormula α)} {A' X Y}, X ∈ Γ' → Y ∈ X.subformulas →
      Y ∈ orderedSeqSubformulas Γ' A' := fun hX hY =>
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, List.mem_toFinset.mpr hX, hY⟩)
  have hbase : ∀ {Γ' : List (OrderedFLFormula α)} {A'},
      (∀ X ∈ Γ', X ∈ orderedSeqSubformulas Γ' A') ∧ A' ∈ orderedSeqSubformulas Γ' A' :=
    fun {_ _} => ⟨fun _ h => hctx h (OrderedFLFormula.self_mem_subformulas _),
      Finset.mem_union_right _ (OrderedFLFormula.self_mem_subformulas _)⟩
  have lift : ∀ {Γ₁ Γ₂ : List (OrderedFLFormula α)} {A₁ A₂} {e : OrderedFLDeriv false Γ₁ A₁},
      (∀ X ∈ Γ₁, X ∈ orderedSeqSubformulas Γ₂ A₂) → A₁ ∈ orderedSeqSubformulas Γ₂ A₂ →
      e.AllFormulasIn (orderedSeqSubformulas Γ₁ A₁) →
      e.AllFormulasIn (orderedSeqSubformulas Γ₂ A₂) :=
    fun h1 h2 he => OrderedFLDeriv.allFormulasIn_mono (orderedSeqSubformulas_subset_of_mem h1 h2) he
  let rec go {Γ : List (OrderedFLFormula α)} {A : OrderedFLFormula α}
      (d : OrderedFLDeriv false Γ A) : d.AllFormulasIn (orderedSeqSubformulas Γ A) :=
    match d with
    | .ax _ | .oneR | .topR _ | .botL _ _ _ => hbase
    | .oneL d' =>
        ⟨hbase, lift (fun X hX => hbase.1 X (by simp only [List.mem_append] at hX ⊢; tauto))
          hbase.2 (go d')⟩
    | .tensorL (A := A) (B := B) d' =>
        ⟨hbase, lift (fun Y hY => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hY
          rcases hY with (h | hY | hY) | h
          · exact hbase.1 _ (by simp [h])
          · rw [hY]
            exact hctx (X := A.tensor B) (by simp) (by simp [OrderedFLFormula.subformulas])
          · rw [hY]
            exact hctx (X := A.tensor B) (by simp) (by simp [OrderedFLFormula.subformulas])
          · exact hbase.1 _ (by simp [h])) hbase.2 (go d')⟩
    | .tensorR d₁ d₂ =>
        ⟨hbase,
          lift (fun Y h => hbase.1 Y (by simp [h]))
            (Finset.mem_union_right _ (by simp [OrderedFLFormula.subformulas])) (go d₁),
          lift (fun Y h => hbase.1 Y (by simp [h]))
            (Finset.mem_union_right _ (by simp [OrderedFLFormula.subformulas])) (go d₂)⟩
    | .ldivL (A := A) (B := B) d₁ d₂ =>
        ⟨hbase,
          lift (fun Y h => hbase.1 Y (by simp [h]))
            (hctx (X := A.ldiv B) (by simp) (by simp [OrderedFLFormula.subformulas])) (go d₁),
          lift (fun Y hY => by
            simp only [List.mem_append, List.mem_singleton] at hY
            rcases hY with (h | hY) | h
            · exact hbase.1 _ (by simp [h])
            · rw [hY]
              exact hctx (X := A.ldiv B) (by simp) (by simp [OrderedFLFormula.subformulas])
            · exact hbase.1 _ (by simp [h])) hbase.2 (go d₂)⟩
    | .rdivL (A := A) (B := B) d₁ d₂ =>
        ⟨hbase,
          lift (fun Y h => hbase.1 Y (by simp [h]))
            (hctx (X := B.rdiv A) (by simp) (by simp [OrderedFLFormula.subformulas])) (go d₁),
          lift (fun Y hY => by
            simp only [List.mem_append, List.mem_singleton] at hY
            rcases hY with (h | hY) | h
            · exact hbase.1 _ (by simp [h])
            · rw [hY]
              exact hctx (X := B.rdiv A) (by simp) (by simp [OrderedFLFormula.subformulas])
            · exact hbase.1 _ (by simp [h])) hbase.2 (go d₂)⟩
    | .ldivR d' =>
        ⟨hbase, lift (fun Y hY => by
          rcases List.mem_cons.mp hY with hY | h
          · rw [hY]; exact Finset.mem_union_right _ (by simp [OrderedFLFormula.subformulas])
          · exact hbase.1 _ h)
          (Finset.mem_union_right _ (by simp [OrderedFLFormula.subformulas])) (go d')⟩
    | .rdivR d' =>
        ⟨hbase, lift (fun Y hY => by
          simp only [List.mem_append, List.mem_singleton] at hY
          rcases hY with h | hY
          · exact hbase.1 _ h
          · rw [hY]; exact Finset.mem_union_right _ (by simp [OrderedFLFormula.subformulas]))
          (Finset.mem_union_right _ (by simp [OrderedFLFormula.subformulas])) (go d')⟩
    | .withL₁ (A := A) (B := B) d' =>
        ⟨hbase, lift (fun Y hY => by
          simp only [List.mem_append, List.mem_singleton] at hY
          rcases hY with (h | hY) | h
          · exact hbase.1 _ (by simp [h])
          · rw [hY]
            exact hctx (X := A.«with» B) (by simp) (by simp [OrderedFLFormula.subformulas])
          · exact hbase.1 _ (by simp [h])) hbase.2 (go d')⟩
    | .withL₂ (A := A) (B := B) d' =>
        ⟨hbase, lift (fun Y hY => by
          simp only [List.mem_append, List.mem_singleton] at hY
          rcases hY with (h | hY) | h
          · exact hbase.1 _ (by simp [h])
          · rw [hY]
            exact hctx (X := A.«with» B) (by simp) (by simp [OrderedFLFormula.subformulas])
          · exact hbase.1 _ (by simp [h])) hbase.2 (go d')⟩
    | .withR d₁ d₂ =>
        ⟨hbase,
          lift hbase.1 (Finset.mem_union_right _ (by simp [OrderedFLFormula.subformulas])) (go d₁),
          lift hbase.1 (Finset.mem_union_right _ (by simp [OrderedFLFormula.subformulas])) (go d₂)⟩
    | .plusL (A := A) (B := B) d₁ d₂ =>
        ⟨hbase,
          lift (fun Y hY => by
            simp only [List.mem_append, List.mem_singleton] at hY
            rcases hY with (h | hY) | h
            · exact hbase.1 _ (by simp [h])
            · rw [hY]
              exact hctx (X := A.plus B) (by simp) (by simp [OrderedFLFormula.subformulas])
            · exact hbase.1 _ (by simp [h])) hbase.2 (go d₁),
          lift (fun Y hY => by
            simp only [List.mem_append, List.mem_singleton] at hY
            rcases hY with (h | hY) | h
            · exact hbase.1 _ (by simp [h])
            · rw [hY]
              exact hctx (X := A.plus B) (by simp) (by simp [OrderedFLFormula.subformulas])
            · exact hbase.1 _ (by simp [h])) hbase.2 (go d₂)⟩
    | .plusR₁ d' | .plusR₂ d' =>
        ⟨hbase,
          lift hbase.1 (Finset.mem_union_right _ (by simp [OrderedFLFormula.subformulas])) (go d')⟩
  intro Γ A d
  exact go d

private theorem orderedCutAdm {α : Type u}
    (w h : ℕ) {Δ Γ Γ₁ Γ₂ : List (OrderedFLFormula α)} {A C : OrderedFLFormula α}
    (d₁ : OrderedFLDeriv false Δ A) (d₂ : OrderedFLDeriv false Γ C)
    (hΓ : Γ = Γ₁ ++ [A] ++ Γ₂) (hw : A.weight ≤ w) (hh : d₁.height + d₂.height ≤ h) :
    Nonempty (OrderedFLDeriv false (Γ₁ ++ Δ ++ Γ₂) C) := by
  have goRight : ∀ {Δ₀ : List (OrderedFLFormula α)} {A₀ : OrderedFLFormula α}
      (d₁₀ : OrderedFLDeriv false Δ₀ A₀),
      Γ = Γ₁ ++ [A₀] ++ Γ₂ → A₀.weight ≤ w → d₁₀.height + d₂.height ≤ h →
      A₀ ≠ .bot → (A₀ = .one → Δ₀ = []) →
      (∀ {P Q}, A₀ = P.tensor Q →
        ∃ Δ₁ Δ₂, Nonempty (OrderedFLDeriv false Δ₁ P) ∧
          Nonempty (OrderedFLDeriv false Δ₂ Q) ∧ Δ₀ = Δ₁ ++ Δ₂) →
      (∀ {P Q}, A₀ = P.ldiv Q → Nonempty (OrderedFLDeriv false (P :: Δ₀) Q)) →
      (∀ {P Q}, A₀ = Q.rdiv P → Nonempty (OrderedFLDeriv false (Δ₀ ++ [P]) Q)) →
      (∀ {P Q}, A₀ = P.«with» Q →
        Nonempty (OrderedFLDeriv false Δ₀ P) ∧ Nonempty (OrderedFLDeriv false Δ₀ Q)) →
      (∀ {P Q}, A₀ = P.plus Q →
        Nonempty (OrderedFLDeriv false Δ₀ P) ∨ Nonempty (OrderedFLDeriv false Δ₀ Q)) →
      Nonempty (OrderedFLDeriv false (Γ₁ ++ Δ₀ ++ Γ₂) C) := by
    intro Δ₀ A₀ d₁₀ hΓ₀ hw₀ hh₀ hBot hOne hTensor hLdiv hRdiv hWith hPlus
    match d₂ with
    | .ax C =>
        have hlen := congrArg List.length hΓ₀
        simp only [List.length_singleton, List.length_append] at hlen
        have h1 : Γ₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
        have h2 : Γ₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst h1 h2; simp only [List.nil_append, List.append_nil, List.cons.injEq, and_true] at hΓ₀
        subst hΓ₀; simpa using (⟨d₁₀⟩ : Nonempty _)
    | .oneR => exfalso; have := congrArg List.length hΓ₀; simp at this
    | .topR _ => exact ⟨.topR _⟩
    | .botL L₁ L₂ C =>
        rcases list_mid_eq_mid hΓ₀ with ⟨m, rfl, rfl⟩ | ⟨_, hbot, _⟩ | ⟨m, rfl, rfl⟩
        · exact ⟨by
            rw [List.append_assoc ((L₁ ++ [OrderedFLFormula.bot]) ++ m),
              List.append_assoc (L₁ ++ [OrderedFLFormula.bot]) m]
            exact OrderedFLDeriv.botL L₁ _ C⟩
        · exact absurd hbot.symm hBot
        · exact ⟨by
            rw [← List.append_assoc _ (m ++ [OrderedFLFormula.bot]) L₂,
              ← List.append_assoc _ m [OrderedFLFormula.bot]]
            exact OrderedFLDeriv.botL _ L₂ C⟩
    | .oneL (Γ₁ := L₁) (Γ₂ := L₂) d₂' =>
        rcases list_mid_eq_mid hΓ₀ with ⟨m, rfl, rfl⟩ | ⟨rfl, hEq, rfl⟩ | ⟨m, rfl, rfl⟩
        · obtain ⟨r⟩ := orderedCutAdm w (h - 1) d₁₀ d₂' (Γ₁ := L₁ ++ m) (Γ₂ := Γ₂)
            (by simp [List.append_assoc]) hw₀ (by simp [OrderedFLDeriv.height] at hh₀; omega)
          rw [List.append_assoc (L₁ ++ m), List.append_assoc L₁ m] at r
          simpa [List.append_assoc] using (⟨OrderedFLDeriv.oneL r⟩ : Nonempty _)
        · obtain rfl := hOne hEq.symm; simpa using (⟨d₂'⟩ : Nonempty _)
        · obtain ⟨r⟩ := orderedCutAdm w (h - 1) d₁₀ d₂' (Γ₁ := Γ₁) (Γ₂ := m ++ L₂)
            (by simp [List.append_assoc]) hw₀ (by simp [OrderedFLDeriv.height] at hh₀; omega)
          rw [← List.append_assoc _ m L₂] at r
          simpa [List.append_assoc] using (⟨OrderedFLDeriv.oneL r⟩ : Nonempty _)
    | .tensorL (Γ₁ := L₁) (Γ₂ := L₂) (A := P) (B := Q) d₂' =>
        rcases list_mid_eq_mid hΓ₀ with ⟨m, rfl, rfl⟩ | ⟨rfl, hEq, rfl⟩ | ⟨m, rfl, rfl⟩
        · obtain ⟨r⟩ := orderedCutAdm w (h - 1) d₁₀ d₂' (Γ₁ := L₁ ++ [P, Q] ++ m) (Γ₂ := Γ₂)
            (by simp [List.append_assoc]) hw₀ (by simp [OrderedFLDeriv.height] at hh₀; omega)
          rw [List.append_assoc ((L₁ ++ [P, Q]) ++ m), List.append_assoc (L₁ ++ [P, Q]) m] at r
          simpa [List.append_assoc] using (⟨OrderedFLDeriv.tensorL r⟩ : Nonempty _)
        · obtain ⟨Δ₁, Δ₂, ⟨d₁a⟩, ⟨d₁b⟩, rfl⟩ := hTensor hEq.symm
          have : P.weight < A₀.weight := by
            rw [← hEq]; simp [OrderedFLFormula.weight]; omega
          have : Q.weight < A₀.weight := by
            rw [← hEq]; simp [OrderedFLFormula.weight]; omega
          obtain ⟨r1⟩ := orderedCutAdm Q.weight (d₁b.height + d₂'.height) d₁b d₂'
            (Γ₁ := L₁ ++ [P]) (Γ₂ := L₂) (by simp [List.append_assoc]) le_rfl le_rfl
          obtain ⟨r2⟩ := orderedCutAdm P.weight (d₁a.height + r1.height) d₁a r1
            (Γ₁ := L₁) (Γ₂ := Δ₂ ++ L₂) (by simp [List.append_assoc]) le_rfl le_rfl
          simpa [List.append_assoc] using (⟨r2⟩ : Nonempty _)
        · obtain ⟨r⟩ := orderedCutAdm w (h - 1) d₁₀ d₂' (Γ₁ := Γ₁) (Γ₂ := m ++ [P, Q] ++ L₂)
            (by simp [List.append_assoc]) hw₀ (by simp [OrderedFLDeriv.height] at hh₀; omega)
          rw [← List.append_assoc _ (m ++ [P, Q]) L₂, ← List.append_assoc _ m [P, Q]] at r
          simpa [List.append_assoc] using (⟨OrderedFLDeriv.tensorL r⟩ : Nonempty _)
    | .tensorR (Γ₁ := L₁) (Γ₂ := L₂) d₂a d₂b =>
        rcases list_split_elem hΓ₀ with ⟨m, hm1, rfl⟩ | ⟨m, hm1, rfl⟩
        · obtain ⟨r⟩ := orderedCutAdm w (h - 1) d₁₀ d₂a (Γ₁ := Γ₁) (Γ₂ := m) hm1 hw₀
            (by simp [OrderedFLDeriv.height] at hh₀; omega)
          simpa [List.append_assoc] using (⟨r.tensorR d₂b⟩ : Nonempty _)
        · obtain ⟨r⟩ := orderedCutAdm w (h - 1) d₁₀ d₂b (Γ₁ := m) (Γ₂ := Γ₂) hm1 hw₀
            (by simp [OrderedFLDeriv.height] at hh₀; omega)
          simpa [List.append_assoc] using (⟨d₂a.tensorR r⟩ : Nonempty _)
    | .ldivL (Γ₁ := L₁) (Δ := Θ) (Γ₂ := L₂) (A := P) (B := Q) d₂a d₂b =>
        have hΓ' : (L₁ ++ Θ) ++ [P.ldiv Q] ++ L₂ = Γ₁ ++ [A₀] ++ Γ₂ := by
          simpa [List.append_assoc] using hΓ₀
        rcases list_mid_eq_mid hΓ' with ⟨m, rfl, rfl⟩ | ⟨rfl, hEq, rfl⟩ | ⟨m, hm1, rfl⟩
        · obtain ⟨r⟩ := orderedCutAdm w (h - 1) d₁₀ d₂b (Γ₁ := L₁ ++ [Q] ++ m) (Γ₂ := Γ₂)
            (by simp [List.append_assoc]) hw₀ (by simp [OrderedFLDeriv.height] at hh₀; omega)
          rw [List.append_assoc ((L₁ ++ [Q]) ++ m), List.append_assoc (L₁ ++ [Q]) m] at r
          simpa [List.append_assoc] using (⟨OrderedFLDeriv.ldivL d₂a r⟩ : Nonempty _)
        · obtain ⟨d₁'⟩ := hLdiv hEq.symm
          have : P.weight < A₀.weight := by
            rw [← hEq]; simp [OrderedFLFormula.weight]; omega
          have : Q.weight < A₀.weight := by
            rw [← hEq]; simp [OrderedFLFormula.weight]; omega
          obtain ⟨r1⟩ := orderedCutAdm P.weight (d₂a.height + d₁'.height) d₂a d₁'
            (Γ₁ := []) (Γ₂ := Δ₀) (by simp) le_rfl le_rfl
          obtain ⟨r2⟩ := orderedCutAdm Q.weight (r1.height + d₂b.height) r1 d₂b
            (Γ₁ := L₁) (Γ₂ := L₂) rfl le_rfl le_rfl
          simpa [List.append_assoc] using (⟨r2⟩ : Nonempty _)
        · rcases list_split_elem hm1 with ⟨k, hk1, rfl⟩ | ⟨k, hk1, rfl⟩
          · obtain ⟨r⟩ := orderedCutAdm w (h - 1) d₁₀ d₂b (Γ₁ := Γ₁) (Γ₂ := k ++ [Q] ++ L₂)
              (by rw [hk1]; simp [List.append_assoc]) hw₀
              (by simp [OrderedFLDeriv.height] at hh₀; omega)
            rw [← List.append_assoc _ (k ++ [Q]) L₂, ← List.append_assoc _ k [Q]] at r
            simpa [List.append_assoc] using (⟨OrderedFLDeriv.ldivL d₂a r⟩ : Nonempty _)
          · obtain ⟨r⟩ := orderedCutAdm w (h - 1) d₁₀ d₂a (Γ₁ := k) (Γ₂ := m) hk1 hw₀
              (by simp [OrderedFLDeriv.height] at hh₀; omega)
            simpa [List.append_assoc] using (⟨OrderedFLDeriv.ldivL r d₂b⟩ : Nonempty _)
    | .ldivR (A := P) d₂' =>
        obtain ⟨r⟩ := orderedCutAdm w (h - 1) d₁₀ d₂' (Γ₁ := P :: Γ₁) (Γ₂ := Γ₂)
          (by simp [hΓ₀]) hw₀ (by simp [OrderedFLDeriv.height] at hh₀; omega)
        exact ⟨OrderedFLDeriv.ldivR (by simpa using r)⟩
    | .rdivL (Γ₁ := L₁) (Δ := Θ) (Γ₂ := L₂) (A := P) (B := Q) d₂a d₂b =>
        have hΓ' : L₁ ++ [Q.rdiv P] ++ (Θ ++ L₂) = Γ₁ ++ [A₀] ++ Γ₂ := by
          simpa [List.append_assoc] using hΓ₀
        rcases list_mid_eq_mid hΓ' with ⟨m, rfl, hm2⟩ | ⟨rfl, hEq, rfl⟩ | ⟨m, rfl, rfl⟩
        · rcases list_split_elem hm2 with ⟨k, hk1, rfl⟩ | ⟨k, hk1, rfl⟩
          · obtain ⟨r⟩ := orderedCutAdm w (h - 1) d₁₀ d₂a (Γ₁ := m) (Γ₂ := k) hk1 hw₀
              (by simp [OrderedFLDeriv.height] at hh₀; omega)
            simpa [List.append_assoc] using (⟨OrderedFLDeriv.rdivL r d₂b⟩ : Nonempty _)
          · obtain ⟨r⟩ := orderedCutAdm w (h - 1) d₁₀ d₂b (Γ₁ := L₁ ++ [Q] ++ k) (Γ₂ := Γ₂)
              (by rw [hk1]; simp [List.append_assoc]) hw₀
              (by simp [OrderedFLDeriv.height] at hh₀; omega)
            rw [List.append_assoc ((L₁ ++ [Q]) ++ k), List.append_assoc (L₁ ++ [Q]) k] at r
            simpa [List.append_assoc] using (⟨OrderedFLDeriv.rdivL d₂a r⟩ : Nonempty _)
        · obtain ⟨d₁'⟩ := hRdiv hEq.symm
          have : P.weight < A₀.weight := by
            rw [← hEq]; simp [OrderedFLFormula.weight]; omega
          have : Q.weight < A₀.weight := by
            rw [← hEq]; simp [OrderedFLFormula.weight]; omega
          obtain ⟨r1⟩ := orderedCutAdm P.weight (d₂a.height + d₁'.height) d₂a d₁'
            (Γ₁ := Δ₀) (Γ₂ := []) (by simp) le_rfl le_rfl
          obtain ⟨r2⟩ := orderedCutAdm Q.weight (r1.height + d₂b.height) r1 d₂b
            (Γ₁ := L₁) (Γ₂ := L₂) rfl le_rfl le_rfl
          simpa [List.append_assoc] using (⟨r2⟩ : Nonempty _)
        · obtain ⟨r⟩ := orderedCutAdm w (h - 1) d₁₀ d₂b (Γ₁ := Γ₁) (Γ₂ := m ++ [Q] ++ L₂)
            (by simp [List.append_assoc]) hw₀ (by simp [OrderedFLDeriv.height] at hh₀; omega)
          rw [← List.append_assoc _ (m ++ [Q]) L₂, ← List.append_assoc _ m [Q]] at r
          simpa [List.append_assoc] using (⟨OrderedFLDeriv.rdivL d₂a r⟩ : Nonempty _)
    | .rdivR (A := P) d₂' =>
        obtain ⟨r⟩ := orderedCutAdm w (h - 1) d₁₀ d₂' (Γ₁ := Γ₁) (Γ₂ := Γ₂ ++ [P])
          (by simp [hΓ₀, List.append_assoc]) hw₀ (by simp [OrderedFLDeriv.height] at hh₀; omega)
        exact ⟨OrderedFLDeriv.rdivR (by simpa [List.append_assoc] using r)⟩
    | .withL₁ (Γ₁ := L₁) (Γ₂ := L₂) (A := P) (B := Q) d₂' =>
        rcases list_mid_eq_mid hΓ₀ with ⟨m, rfl, rfl⟩ | ⟨rfl, hEq, rfl⟩ | ⟨m, rfl, rfl⟩
        · obtain ⟨r⟩ := orderedCutAdm w (h - 1) d₁₀ d₂' (Γ₁ := L₁ ++ [P] ++ m) (Γ₂ := Γ₂)
            (by simp [List.append_assoc]) hw₀ (by simp [OrderedFLDeriv.height] at hh₀; omega)
          rw [List.append_assoc ((L₁ ++ [P]) ++ m), List.append_assoc (L₁ ++ [P]) m] at r
          simpa [List.append_assoc] using (⟨OrderedFLDeriv.withL₁ r⟩ : Nonempty _)
        · obtain ⟨⟨d₁a⟩, _⟩ := hWith hEq.symm
          have : P.weight < A₀.weight := by
            rw [← hEq]; simp [OrderedFLFormula.weight]; omega
          exact orderedCutAdm P.weight (d₁a.height + d₂'.height) d₁a d₂' rfl le_rfl le_rfl
        · obtain ⟨r⟩ := orderedCutAdm w (h - 1) d₁₀ d₂' (Γ₁ := Γ₁) (Γ₂ := m ++ [P] ++ L₂)
            (by simp [List.append_assoc]) hw₀ (by simp [OrderedFLDeriv.height] at hh₀; omega)
          rw [← List.append_assoc _ (m ++ [P]) L₂, ← List.append_assoc _ m [P]] at r
          simpa [List.append_assoc] using (⟨OrderedFLDeriv.withL₁ r⟩ : Nonempty _)
    | .withL₂ (Γ₁ := L₁) (Γ₂ := L₂) (A := P) (B := Q) d₂' =>
        rcases list_mid_eq_mid hΓ₀ with ⟨m, rfl, rfl⟩ | ⟨rfl, hEq, rfl⟩ | ⟨m, rfl, rfl⟩
        · obtain ⟨r⟩ := orderedCutAdm w (h - 1) d₁₀ d₂' (Γ₁ := L₁ ++ [Q] ++ m) (Γ₂ := Γ₂)
            (by simp [List.append_assoc]) hw₀ (by simp [OrderedFLDeriv.height] at hh₀; omega)
          rw [List.append_assoc ((L₁ ++ [Q]) ++ m), List.append_assoc (L₁ ++ [Q]) m] at r
          simpa [List.append_assoc] using (⟨OrderedFLDeriv.withL₂ r⟩ : Nonempty _)
        · obtain ⟨_, ⟨d₁b⟩⟩ := hWith hEq.symm
          have : Q.weight < A₀.weight := by
            rw [← hEq]; simp [OrderedFLFormula.weight]; omega
          exact orderedCutAdm Q.weight (d₁b.height + d₂'.height) d₁b d₂' rfl le_rfl le_rfl
        · obtain ⟨r⟩ := orderedCutAdm w (h - 1) d₁₀ d₂' (Γ₁ := Γ₁) (Γ₂ := m ++ [Q] ++ L₂)
            (by simp [List.append_assoc]) hw₀ (by simp [OrderedFLDeriv.height] at hh₀; omega)
          rw [← List.append_assoc _ (m ++ [Q]) L₂, ← List.append_assoc _ m [Q]] at r
          simpa [List.append_assoc] using (⟨OrderedFLDeriv.withL₂ r⟩ : Nonempty _)
    | .withR d₂a d₂b =>
        obtain ⟨ra⟩ := orderedCutAdm w (h - 1) d₁₀ d₂a hΓ₀ hw₀
          (by simp [OrderedFLDeriv.height] at hh₀; omega)
        obtain ⟨rb⟩ := orderedCutAdm w (h - 1) d₁₀ d₂b hΓ₀ hw₀
          (by simp [OrderedFLDeriv.height] at hh₀; omega)
        exact ⟨ra.withR rb⟩
    | .plusL (Γ₁ := L₁) (Γ₂ := L₂) (A := P) (B := Q) d₂a d₂b =>
        rcases list_mid_eq_mid hΓ₀ with ⟨m, rfl, rfl⟩ | ⟨rfl, hEq, rfl⟩ | ⟨m, rfl, rfl⟩
        · obtain ⟨ra⟩ := orderedCutAdm w (h - 1) d₁₀ d₂a (Γ₁ := L₁ ++ [P] ++ m) (Γ₂ := Γ₂)
            (by simp [List.append_assoc]) hw₀ (by simp [OrderedFLDeriv.height] at hh₀; omega)
          obtain ⟨rb⟩ := orderedCutAdm w (h - 1) d₁₀ d₂b (Γ₁ := L₁ ++ [Q] ++ m) (Γ₂ := Γ₂)
            (by simp [List.append_assoc]) hw₀ (by simp [OrderedFLDeriv.height] at hh₀; omega)
          rw [List.append_assoc ((L₁ ++ [P]) ++ m), List.append_assoc (L₁ ++ [P]) m] at ra
          rw [List.append_assoc ((L₁ ++ [Q]) ++ m), List.append_assoc (L₁ ++ [Q]) m] at rb
          simpa [List.append_assoc] using (⟨OrderedFLDeriv.plusL ra rb⟩ : Nonempty _)
        · rcases hPlus hEq.symm with hL | hR
          · obtain ⟨d₁'⟩ := hL
            have : P.weight < A₀.weight := by
              rw [← hEq]; simp [OrderedFLFormula.weight]; omega
            exact orderedCutAdm P.weight (d₁'.height + d₂a.height) d₁' d₂a rfl le_rfl le_rfl
          · obtain ⟨d₁'⟩ := hR
            have : Q.weight < A₀.weight := by
              rw [← hEq]; simp [OrderedFLFormula.weight]; omega
            exact orderedCutAdm Q.weight (d₁'.height + d₂b.height) d₁' d₂b rfl le_rfl le_rfl
        · obtain ⟨ra⟩ := orderedCutAdm w (h - 1) d₁₀ d₂a (Γ₁ := Γ₁) (Γ₂ := m ++ [P] ++ L₂)
            (by simp [List.append_assoc]) hw₀ (by simp [OrderedFLDeriv.height] at hh₀; omega)
          obtain ⟨rb⟩ := orderedCutAdm w (h - 1) d₁₀ d₂b (Γ₁ := Γ₁) (Γ₂ := m ++ [Q] ++ L₂)
            (by simp [List.append_assoc]) hw₀ (by simp [OrderedFLDeriv.height] at hh₀; omega)
          rw [← List.append_assoc _ (m ++ [P]) L₂, ← List.append_assoc _ m [P]] at ra
          rw [← List.append_assoc _ (m ++ [Q]) L₂, ← List.append_assoc _ m [Q]] at rb
          simpa [List.append_assoc] using (⟨OrderedFLDeriv.plusL ra rb⟩ : Nonempty _)
    | .plusR₁ d₂' =>
        obtain ⟨r⟩ := orderedCutAdm w (h - 1) d₁₀ d₂' hΓ₀ hw₀
          (by simp [OrderedFLDeriv.height] at hh₀; omega)
        exact ⟨r.plusR₁⟩
    | .plusR₂ d₂' =>
        obtain ⟨r⟩ := orderedCutAdm w (h - 1) d₁₀ d₂' hΓ₀ hw₀
          (by simp [OrderedFLDeriv.height] at hh₀; omega)
        exact ⟨r.plusR₂⟩
  match d₁ with
  | .ax _ => exact ⟨hΓ ▸ d₂⟩
  | .oneL (Γ₁ := Ξ₁) (Γ₂ := Ξ₂) d₁' =>
      obtain ⟨r⟩ := orderedCutAdm w (h - 1) d₁' d₂ hΓ hw
        (by simp [OrderedFLDeriv.height] at hh; omega)
      have r' : OrderedFLDeriv false ((Γ₁ ++ Ξ₁) ++ (Ξ₂ ++ Γ₂)) C := by
        simpa [List.append_assoc] using r
      simpa [List.append_assoc] using (⟨OrderedFLDeriv.oneL r'⟩ : Nonempty _)
  | .botL Ξ₁ Ξ₂ _ =>
      simpa [List.append_assoc] using (⟨OrderedFLDeriv.botL (Γ₁ ++ Ξ₁) (Ξ₂ ++ Γ₂) C⟩ : Nonempty _)
  | .tensorL (Γ₁ := Ξ₁) (Γ₂ := Ξ₂) (A := P) (B := Q) d₁' =>
      obtain ⟨r⟩ := orderedCutAdm w (h - 1) d₁' d₂ hΓ hw
        (by simp [OrderedFLDeriv.height] at hh; omega)
      have r' : OrderedFLDeriv false ((Γ₁ ++ Ξ₁) ++ [P, Q] ++ (Ξ₂ ++ Γ₂)) C := by
        simpa [List.append_assoc] using r
      simpa [List.append_assoc] using (⟨OrderedFLDeriv.tensorL r'⟩ : Nonempty _)
  | .ldivL (Γ₁ := Ξ₁) (Δ := Θ) (Γ₂ := Ξ₂) (A := P) (B := Q) d₁a d₁b =>
      obtain ⟨r⟩ := orderedCutAdm w (h - 1) d₁b d₂ hΓ hw
        (by simp [OrderedFLDeriv.height] at hh; omega)
      have r' : OrderedFLDeriv false ((Γ₁ ++ Ξ₁) ++ [Q] ++ (Ξ₂ ++ Γ₂)) C := by
        simpa [List.append_assoc] using r
      simpa [List.append_assoc] using (⟨OrderedFLDeriv.ldivL d₁a r'⟩ : Nonempty _)
  | .rdivL (Γ₁ := Ξ₁) (Δ := Θ) (Γ₂ := Ξ₂) (A := P) (B := Q) d₁a d₁b =>
      obtain ⟨r⟩ := orderedCutAdm w (h - 1) d₁b d₂ hΓ hw
        (by simp [OrderedFLDeriv.height] at hh; omega)
      have r' : OrderedFLDeriv false ((Γ₁ ++ Ξ₁) ++ [Q] ++ (Ξ₂ ++ Γ₂)) C := by
        simpa [List.append_assoc] using r
      simpa [List.append_assoc] using (⟨OrderedFLDeriv.rdivL d₁a r'⟩ : Nonempty _)
  | .withL₁ (Γ₁ := Ξ₁) (Γ₂ := Ξ₂) (A := P) (B := Q) d₁' =>
      obtain ⟨r⟩ := orderedCutAdm w (h - 1) d₁' d₂ hΓ hw
        (by simp [OrderedFLDeriv.height] at hh; omega)
      have r' : OrderedFLDeriv false ((Γ₁ ++ Ξ₁) ++ [P] ++ (Ξ₂ ++ Γ₂)) C := by
        simpa [List.append_assoc] using r
      simpa [List.append_assoc] using (⟨OrderedFLDeriv.withL₁ r'⟩ : Nonempty _)
  | .withL₂ (Γ₁ := Ξ₁) (Γ₂ := Ξ₂) (A := P) (B := Q) d₁' =>
      obtain ⟨r⟩ := orderedCutAdm w (h - 1) d₁' d₂ hΓ hw
        (by simp [OrderedFLDeriv.height] at hh; omega)
      have r' : OrderedFLDeriv false ((Γ₁ ++ Ξ₁) ++ [Q] ++ (Ξ₂ ++ Γ₂)) C := by
        simpa [List.append_assoc] using r
      simpa [List.append_assoc] using (⟨OrderedFLDeriv.withL₂ r'⟩ : Nonempty _)
  | .plusL (Γ₁ := Ξ₁) (Γ₂ := Ξ₂) (A := P) (B := Q) d₁a d₁b =>
      obtain ⟨ra⟩ := orderedCutAdm w (h - 1) d₁a d₂ hΓ hw
        (by simp [OrderedFLDeriv.height] at hh; omega)
      obtain ⟨rb⟩ := orderedCutAdm w (h - 1) d₁b d₂ hΓ hw
        (by simp [OrderedFLDeriv.height] at hh; omega)
      have ra' : OrderedFLDeriv false ((Γ₁ ++ Ξ₁) ++ [P] ++ (Ξ₂ ++ Γ₂)) C := by
        simpa [List.append_assoc] using ra
      have rb' : OrderedFLDeriv false ((Γ₁ ++ Ξ₁) ++ [Q] ++ (Ξ₂ ++ Γ₂)) C := by
        simpa [List.append_assoc] using rb
      simpa [List.append_assoc] using (⟨OrderedFLDeriv.plusL ra' rb'⟩ : Nonempty _)
  | .oneR =>
      exact goRight .oneR hΓ hw hh (by simp) (fun _ => rfl)
        (by rintro _ _ h; cases h) (by rintro _ _ h; cases h) (by rintro _ _ h; cases h)
        (by rintro _ _ h; cases h) (by rintro _ _ h; cases h)
  | .topR Ξ =>
      exact goRight (.topR Ξ) hΓ hw hh (by simp) (by intro h; cases h)
        (by rintro _ _ h; cases h) (by rintro _ _ h; cases h) (by rintro _ _ h; cases h)
        (by rintro _ _ h; cases h) (by rintro _ _ h; cases h)
  | .tensorR d₁a d₁b =>
      exact goRight (d₁a.tensorR d₁b) hΓ hw hh (by simp) (by intro h; cases h)
        (by rintro P Q h; cases h; exact ⟨_, _, ⟨d₁a⟩, ⟨d₁b⟩, rfl⟩)
        (by rintro _ _ h; cases h) (by rintro _ _ h; cases h)
        (by rintro _ _ h; cases h) (by rintro _ _ h; cases h)
  | .ldivR d₁' =>
      exact goRight d₁'.ldivR hΓ hw hh (by simp) (by intro h; cases h)
        (by rintro _ _ h; cases h) (by rintro P Q h; cases h; exact ⟨d₁'⟩)
        (by rintro _ _ h; cases h) (by rintro _ _ h; cases h) (by rintro _ _ h; cases h)
  | .rdivR d₁' =>
      exact goRight d₁'.rdivR hΓ hw hh (by simp) (by intro h; cases h)
        (by rintro _ _ h; cases h) (by rintro _ _ h; cases h)
        (by rintro P Q h; cases h; exact ⟨d₁'⟩)
        (by rintro _ _ h; cases h) (by rintro _ _ h; cases h)
  | .withR d₁a d₁b =>
      exact goRight (d₁a.withR d₁b) hΓ hw hh (by simp) (by intro h; cases h)
        (by rintro _ _ h; cases h) (by rintro _ _ h; cases h) (by rintro _ _ h; cases h)
        (by rintro P Q h; cases h; exact ⟨⟨d₁a⟩, ⟨d₁b⟩⟩) (by rintro _ _ h; cases h)
  | .plusR₁ d₁' =>
      exact goRight d₁'.plusR₁ hΓ hw hh (by simp) (by intro h; cases h)
        (by rintro _ _ h; cases h) (by rintro _ _ h; cases h) (by rintro _ _ h; cases h)
        (by rintro _ _ h; cases h) (by rintro P Q h; cases h; exact Or.inl ⟨d₁'⟩)
  | .plusR₂ d₁' =>
      exact goRight d₁'.plusR₂ hΓ hw hh (by simp) (by intro h; cases h)
        (by rintro _ _ h; cases h) (by rintro _ _ h; cases h) (by rintro _ _ h; cases h)
        (by rintro _ _ h; cases h) (by rintro P Q h; cases h; exact Or.inr ⟨d₁'⟩)
termination_by (w, h)
decreasing_by
  all_goals
    simp_wf
    first
    | omega
    | (simp only [OrderedFLDeriv.height] at hh₀; omega)
    | (simp only [OrderedFLDeriv.height] at hh; omega)

/-- Gentzen syntactic cut-elimination for contraction-free non-commutative $\mathrm{FL}$. -/
theorem orderedFL_cutElimination {α : Type u}
    (Γ : List (OrderedFLFormula α)) (A : OrderedFLFormula α) :
    OrderedFLDerivable true Γ A ↔ OrderedFLDerivable false Γ A := by
  refine ⟨fun h => ?_, fun ⟨d⟩ => ⟨d.embedCut⟩⟩
  rcases h with ⟨d⟩
  induction d with
  | ax A => exact ⟨.ax A⟩
  | oneR => exact ⟨.oneR⟩
  | oneL _ ih => exact let ⟨e⟩ := ih; ⟨.oneL e⟩
  | topR Γ => exact ⟨.topR Γ⟩
  | botL Γ₁ Γ₂ C => exact ⟨.botL Γ₁ Γ₂ C⟩
  | tensorL _ ih => exact let ⟨e⟩ := ih; ⟨.tensorL e⟩
  | tensorR _ _ ih₁ ih₂ => exact let ⟨e₁⟩ := ih₁; let ⟨e₂⟩ := ih₂; ⟨.tensorR e₁ e₂⟩
  | ldivL _ _ ih₁ ih₂ => exact let ⟨e₁⟩ := ih₁; let ⟨e₂⟩ := ih₂; ⟨.ldivL e₁ e₂⟩
  | ldivR _ ih => exact let ⟨e⟩ := ih; ⟨.ldivR e⟩
  | rdivL _ _ ih₁ ih₂ => exact let ⟨e₁⟩ := ih₁; let ⟨e₂⟩ := ih₂; ⟨.rdivL e₁ e₂⟩
  | rdivR _ ih => exact let ⟨e⟩ := ih; ⟨.rdivR e⟩
  | withL₁ _ ih => exact let ⟨e⟩ := ih; ⟨.withL₁ e⟩
  | withL₂ _ ih => exact let ⟨e⟩ := ih; ⟨.withL₂ e⟩
  | withR _ _ ih₁ ih₂ => exact let ⟨e₁⟩ := ih₁; let ⟨e₂⟩ := ih₂; ⟨.withR e₁ e₂⟩
  | plusL _ _ ih₁ ih₂ => exact let ⟨e₁⟩ := ih₁; let ⟨e₂⟩ := ih₂; ⟨.plusL e₁ e₂⟩
  | plusR₁ _ ih => exact let ⟨e⟩ := ih; ⟨.plusR₁ e⟩
  | plusR₂ _ ih => exact let ⟨e⟩ := ih; ⟨.plusR₂ e⟩
  | cut _ _ _ ih₁ ih₂ =>
      obtain ⟨e₁⟩ := ih₁; obtain ⟨e₂⟩ := ih₂
      exact orderedCutAdm _ (e₁.height + e₂.height) e₁ e₂ rfl le_rfl le_rfl

/-- Bounded proof-search decision procedure for cut-free non-commutative $\mathrm{FL}$. -/
def decideOrderedFL {α : Type u} [DecidableEq α] :
    ℕ → List (OrderedFLFormula α) → OrderedFLFormula α → Bool
  | 0, _, _ => false
  | n + 1, Γ, C =>
      (Γ == [C]) || (Γ.isEmpty && C == .one) || (C == .top) ||
      (match C with
        | .tensor A B =>
            (listSplits Γ).any fun p => decideOrderedFL n p.1 A && decideOrderedFL n p.2 B
        | .ldiv A B => decideOrderedFL n (A :: Γ) B
        | .rdiv B A => decideOrderedFL n (Γ ++ [A]) B
        | .«with» A B => decideOrderedFL n Γ A && decideOrderedFL n Γ B
        | .plus A B => decideOrderedFL n Γ A || decideOrderedFL n Γ B
        | _ => false) ||
      (listElemSplits Γ).any fun (L₁, F, L₂) =>
        match F with
        | .bot => true
        | .one => decideOrderedFL n (L₁ ++ L₂) C
        | .tensor A B => decideOrderedFL n (L₁ ++ [A, B] ++ L₂) C
        | .ldiv A B => (listSplits L₁).any fun (G₁, Δ) =>
            decideOrderedFL n Δ A && decideOrderedFL n (G₁ ++ [B] ++ L₂) C
        | .rdiv B A => (listSplits L₂).any fun (Δ, G₂) =>
            decideOrderedFL n Δ A && decideOrderedFL n (L₁ ++ [B] ++ G₂) C
        | .«with» A B =>
            decideOrderedFL n (L₁ ++ [A] ++ L₂) C || decideOrderedFL n (L₁ ++ [B] ++ L₂) C
        | .plus A B =>
            decideOrderedFL n (L₁ ++ [A] ++ L₂) C && decideOrderedFL n (L₁ ++ [B] ++ L₂) C
        | _ => false

private theorem decideOrderedFL_sound {α : Type u} [DecidableEq α] :
    ∀ {n : ℕ} {Γ : List (OrderedFLFormula α)} {C : OrderedFLFormula α},
      decideOrderedFL n Γ C = true → OrderedFLDerivable false Γ C
  | 0, _, _, h => by simp [decideOrderedFL] at h
  | n + 1, Γ, C, h => by
      simp only [decideOrderedFL, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        List.isEmpty_iff, List.any_eq_true] at h
      rcases h with ((((rfl | ⟨rfl, rfl⟩) | rfl) | hr) | ⟨⟨L₁, F, L₂⟩, hsp, hF⟩)
      · exact ⟨.ax C⟩
      · exact ⟨.oneR⟩
      · exact ⟨.topR Γ⟩
      · cases C with
        | tensor A B =>
          simp only [List.any_eq_true, Bool.and_eq_true, Prod.exists] at hr
          rcases hr with ⟨G₁, G₂, hsp, h1, h2⟩
          rw [← mem_listSplits_iff.mp hsp]
          obtain ⟨d1⟩ := decideOrderedFL_sound h1; obtain ⟨d2⟩ := decideOrderedFL_sound h2
          exact ⟨.tensorR d1 d2⟩
        | ldiv _ _ => exact let ⟨d⟩ := decideOrderedFL_sound hr; ⟨.ldivR d⟩
        | rdiv _ _ => exact let ⟨d⟩ := decideOrderedFL_sound hr; ⟨.rdivR d⟩
        | «with» _ _ =>
          simp only [Bool.and_eq_true] at hr
          exact let ⟨d1⟩ := decideOrderedFL_sound hr.1; let ⟨d2⟩ := decideOrderedFL_sound hr.2
            ⟨.withR d1 d2⟩
        | plus _ _ =>
          simp only [Bool.or_eq_true] at hr
          rcases hr with h1 | h2
          · exact let ⟨d⟩ := decideOrderedFL_sound h1; ⟨.plusR₁ d⟩
          · exact let ⟨d⟩ := decideOrderedFL_sound h2; ⟨.plusR₂ d⟩
        | _ => simp at hr
      · rw [← mem_listElemSplits_iff.mp hsp]
        cases F with
        | bot => exact ⟨.botL L₁ L₂ C⟩
        | one => exact let ⟨d⟩ := decideOrderedFL_sound hF; ⟨.oneL d⟩
        | tensor _ _ => exact let ⟨d⟩ := decideOrderedFL_sound hF; ⟨.tensorL d⟩
        | ldiv _ _ =>
          simp only [List.any_eq_true, Bool.and_eq_true, Prod.exists] at hF
          rcases hF with ⟨G₁, Δ, hsp', h1, h2⟩
          rw [← mem_listSplits_iff.mp hsp']
          exact let ⟨d1⟩ := decideOrderedFL_sound h1; let ⟨d2⟩ := decideOrderedFL_sound h2
            ⟨.ldivL d1 d2⟩
        | rdiv _ _ =>
          simp only [List.any_eq_true, Bool.and_eq_true, Prod.exists] at hF
          rcases hF with ⟨Δ, G₂, hsp', h1, h2⟩
          rw [← mem_listSplits_iff.mp hsp']
          obtain ⟨d1⟩ := decideOrderedFL_sound h1; obtain ⟨d2⟩ := decideOrderedFL_sound h2
          exact ⟨by simpa [List.append_assoc] using OrderedFLDeriv.rdivL d1 d2⟩
        | «with» _ _ =>
          simp only [Bool.or_eq_true] at hF
          rcases hF with h1 | h2
          · exact let ⟨d⟩ := decideOrderedFL_sound h1; ⟨.withL₁ d⟩
          · exact let ⟨d⟩ := decideOrderedFL_sound h2; ⟨.withL₂ d⟩
        | plus _ _ =>
          simp only [Bool.and_eq_true] at hF
          exact let ⟨d1⟩ := decideOrderedFL_sound hF.1; let ⟨d2⟩ := decideOrderedFL_sound hF.2
            ⟨.plusL d1 d2⟩
        | _ => simp at hF

private theorem decideOrderedFL_mono {α : Type u} [DecidableEq α] :
    ∀ {n m : ℕ} {Γ : List (OrderedFLFormula α)} {C : OrderedFLFormula α},
      n ≤ m → decideOrderedFL n Γ C = true → decideOrderedFL m Γ C = true
  | 0, _, _, _, _, h => by simp [decideOrderedFL] at h
  | _ + 1, 0, _, _, hnm, _ => by omega
  | n + 1, m + 1, Γ, C, hnm, h => by
      have hle : n ≤ m := Nat.le_of_succ_le_succ hnm
      simp only [decideOrderedFL, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        List.isEmpty_iff, List.any_eq_true] at h ⊢
      rcases h with ((((h | h) | h) | h) | ⟨⟨L₁, F, L₂⟩, hsp, hF⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · refine Or.inl (Or.inr ?_)
        cases C with
        | tensor _ _ =>
          simp only [List.any_eq_true, Bool.and_eq_true, Prod.exists] at h ⊢
          rcases h with ⟨a, b, hab, h1, h2⟩
          exact ⟨a, b, hab, decideOrderedFL_mono hle h1, decideOrderedFL_mono hle h2⟩
        | ldiv _ _ | rdiv _ _ => exact decideOrderedFL_mono hle h
        | «with» _ _ =>
          simp only [Bool.and_eq_true] at h ⊢
          exact ⟨decideOrderedFL_mono hle h.1, decideOrderedFL_mono hle h.2⟩
        | plus _ _ =>
          simp only [Bool.or_eq_true] at h ⊢
          exact h.imp (decideOrderedFL_mono hle) (decideOrderedFL_mono hle)
        | _ => simp at h
      · refine Or.inr ⟨(L₁, F, L₂), hsp, ?_⟩
        cases F with
        | bot => exact hF
        | one | tensor _ _ => exact decideOrderedFL_mono hle hF
        | ldiv _ _ | rdiv _ _ =>
          simp only [List.any_eq_true, Bool.and_eq_true, Prod.exists] at hF ⊢
          rcases hF with ⟨a, b, hab, h1, h2⟩
          exact ⟨a, b, hab, decideOrderedFL_mono hle h1, decideOrderedFL_mono hle h2⟩
        | «with» _ _ =>
          simp only [Bool.or_eq_true] at hF ⊢
          exact hF.imp (decideOrderedFL_mono hle) (decideOrderedFL_mono hle)
        | plus _ _ =>
          simp only [Bool.and_eq_true] at hF ⊢
          exact ⟨decideOrderedFL_mono hle hF.1, decideOrderedFL_mono hle hF.2⟩
        | _ => simp at hF

private theorem decideOrderedFL_complete {α : Type u} [DecidableEq α] :
    ∀ {Γ : List (OrderedFLFormula α)} {C : OrderedFLFormula α}, OrderedFLDeriv false Γ C →
      decideOrderedFL (orderedSeqWeight Γ C) Γ C = true
  | _, _, .ax _ => by
      rw [← Nat.succ_pred_eq_of_pos (orderedSeqWeight_pos _ _)]; simp [decideOrderedFL]
  | _, _, .oneR => by simp [orderedSeqWeight, OrderedFLFormula.weight, decideOrderedFL]
  | _, _, .topR _ => by
      rw [← Nat.succ_pred_eq_of_pos (orderedSeqWeight_pos _ _)]; simp [decideOrderedFL]
  | _, C, .botL Γ₁ Γ₂ _ => by
      rw [← Nat.succ_pred_eq_of_pos (orderedSeqWeight_pos _ _)]
      simp only [decideOrderedFL, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨(Γ₁, .bot, Γ₂), mem_listElemSplits_iff.mpr rfl, rfl⟩
  | _, _, .oneL (Γ₁ := L₁) (Γ₂ := L₂) d' => by
      have ih := decideOrderedFL_complete d'
      rw [← Nat.succ_pred_eq_of_pos (orderedSeqWeight_pos _ _)]
      simp only [decideOrderedFL, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨(L₁, .one, L₂), mem_listElemSplits_iff.mpr rfl,
        decideOrderedFL_mono (by simp [orderedSeqWeight, OrderedFLFormula.weight]; omega) ih⟩
  | _, _, .tensorL (Γ₁ := L₁) (Γ₂ := L₂) (A := A) (B := B) d' => by
      have ih := decideOrderedFL_complete d'
      rw [← Nat.succ_pred_eq_of_pos (orderedSeqWeight_pos _ _)]
      simp only [decideOrderedFL, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨(L₁, A.tensor B, L₂), mem_listElemSplits_iff.mpr rfl,
        decideOrderedFL_mono (by simp [orderedSeqWeight, OrderedFLFormula.weight]; omega) ih⟩
  | _, _, .tensorR (Γ₁ := G₁) (Γ₂ := G₂) (A := A) (B := B) d₁ d₂ => by
      have ih₁ := decideOrderedFL_complete d₁
      have ih₂ := decideOrderedFL_complete d₂
      have := A.weight_pos; have := B.weight_pos
      rw [← Nat.succ_pred_eq_of_pos (orderedSeqWeight_pos _ _)]
      simp only [decideOrderedFL, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true]
      exact Or.inl (Or.inr ⟨(G₁, G₂), mem_listSplits_iff.mpr rfl,
        decideOrderedFL_mono (by simp [orderedSeqWeight, OrderedFLFormula.weight]; omega) ih₁,
        decideOrderedFL_mono (by simp [orderedSeqWeight, OrderedFLFormula.weight]; omega) ih₂⟩)
  | _, _, .ldivL (Γ₁ := L₁) (Δ := Δ) (Γ₂ := L₂) (A := A) (B := B) (C := C) d₁ d₂ => by
      have ih₁ := decideOrderedFL_complete d₁
      have ih₂ := decideOrderedFL_complete d₂
      have := A.weight_pos; have := B.weight_pos; have := C.weight_pos
      rw [← Nat.succ_pred_eq_of_pos (orderedSeqWeight_pos _ _)]
      simp only [decideOrderedFL, Bool.or_eq_true, List.any_eq_true]
      refine Or.inr ⟨(L₁ ++ Δ, A.ldiv B, L₂), mem_listElemSplits_iff.mpr (by simp), ?_⟩
      simp only [List.any_eq_true, Bool.and_eq_true]
      exact ⟨(L₁, Δ), mem_listSplits_iff.mpr rfl,
        decideOrderedFL_mono (by simp [orderedSeqWeight, OrderedFLFormula.weight]; omega) ih₁,
        decideOrderedFL_mono (by simp [orderedSeqWeight, OrderedFLFormula.weight]; omega) ih₂⟩
  | _, _, .ldivR d' => by
      have ih := decideOrderedFL_complete d'
      rw [← Nat.succ_pred_eq_of_pos (orderedSeqWeight_pos _ _)]
      simp only [decideOrderedFL, Bool.or_eq_true]
      exact Or.inl (Or.inr (decideOrderedFL_mono
        (by simp [orderedSeqWeight, OrderedFLFormula.weight]; omega) ih))
  | _, _, .rdivL (Γ₁ := L₁) (Δ := Δ) (Γ₂ := L₂) (A := A) (B := B) (C := C) d₁ d₂ => by
      have ih₁ := decideOrderedFL_complete d₁
      have ih₂ := decideOrderedFL_complete d₂
      have := A.weight_pos; have := B.weight_pos; have := C.weight_pos
      rw [← Nat.succ_pred_eq_of_pos (orderedSeqWeight_pos _ _)]
      simp only [decideOrderedFL, Bool.or_eq_true, List.any_eq_true]
      refine Or.inr ⟨(L₁, B.rdiv A, Δ ++ L₂),
        mem_listElemSplits_iff.mpr (by simp [List.append_assoc]), ?_⟩
      simp only [List.any_eq_true, Bool.and_eq_true]
      exact ⟨(Δ, L₂), mem_listSplits_iff.mpr rfl,
        decideOrderedFL_mono (by simp [orderedSeqWeight, OrderedFLFormula.weight]; omega) ih₁,
        decideOrderedFL_mono (by simp [orderedSeqWeight, OrderedFLFormula.weight]; omega) ih₂⟩
  | _, _, .rdivR d' => by
      have ih := decideOrderedFL_complete d'
      rw [← Nat.succ_pred_eq_of_pos (orderedSeqWeight_pos _ _)]
      simp only [decideOrderedFL, Bool.or_eq_true]
      exact Or.inl (Or.inr (decideOrderedFL_mono
        (by simp [orderedSeqWeight, OrderedFLFormula.weight]; omega) ih))
  | _, _, .withL₁ (Γ₁ := L₁) (Γ₂ := L₂) (A := A) (B := B) d' => by
      have ih := decideOrderedFL_complete d'
      rw [← Nat.succ_pred_eq_of_pos (orderedSeqWeight_pos _ _)]
      simp only [decideOrderedFL, Bool.or_eq_true, List.any_eq_true]
      refine Or.inr ⟨(L₁, A.«with» B, L₂), mem_listElemSplits_iff.mpr rfl, ?_⟩
      exact Bool.or_eq_true_iff.mpr (Or.inl (decideOrderedFL_mono
        (by simp [orderedSeqWeight, OrderedFLFormula.weight]; omega) ih))
  | _, _, .withL₂ (Γ₁ := L₁) (Γ₂ := L₂) (A := A) (B := B) d' => by
      have ih := decideOrderedFL_complete d'
      rw [← Nat.succ_pred_eq_of_pos (orderedSeqWeight_pos _ _)]
      simp only [decideOrderedFL, Bool.or_eq_true, List.any_eq_true]
      refine Or.inr ⟨(L₁, A.«with» B, L₂), mem_listElemSplits_iff.mpr rfl, ?_⟩
      exact Bool.or_eq_true_iff.mpr (Or.inr (decideOrderedFL_mono
        (by simp [orderedSeqWeight, OrderedFLFormula.weight]; omega) ih))
  | _, _, .withR d₁ d₂ => by
      have ih₁ := decideOrderedFL_complete d₁
      have ih₂ := decideOrderedFL_complete d₂
      rw [← Nat.succ_pred_eq_of_pos (orderedSeqWeight_pos _ _)]
      simp only [decideOrderedFL, Bool.or_eq_true, Bool.and_eq_true]
      exact Or.inl (Or.inr ⟨
        decideOrderedFL_mono (by simp [orderedSeqWeight, OrderedFLFormula.weight]) ih₁,
        decideOrderedFL_mono (by simp [orderedSeqWeight, OrderedFLFormula.weight]) ih₂⟩)
  | _, _, .plusL (Γ₁ := L₁) (Γ₂ := L₂) (A := A) (B := B) d₁ d₂ => by
      have ih₁ := decideOrderedFL_complete d₁
      have ih₂ := decideOrderedFL_complete d₂
      rw [← Nat.succ_pred_eq_of_pos (orderedSeqWeight_pos _ _)]
      simp only [decideOrderedFL, Bool.or_eq_true, List.any_eq_true]
      refine Or.inr ⟨(L₁, A.plus B, L₂), mem_listElemSplits_iff.mpr rfl, ?_⟩
      exact Bool.and_eq_true_iff.mpr ⟨
        decideOrderedFL_mono (by simp [orderedSeqWeight, OrderedFLFormula.weight]; omega) ih₁,
        decideOrderedFL_mono (by simp [orderedSeqWeight, OrderedFLFormula.weight]; omega) ih₂⟩
  | _, _, .plusR₁ d' => by
      have ih := decideOrderedFL_complete d'
      rw [← Nat.succ_pred_eq_of_pos (orderedSeqWeight_pos _ _)]
      simp only [decideOrderedFL, Bool.or_eq_true]
      exact Or.inl (Or.inr (Or.inl (decideOrderedFL_mono
        (by simp [orderedSeqWeight, OrderedFLFormula.weight]) ih)))
  | _, _, .plusR₂ d' => by
      have ih := decideOrderedFL_complete d'
      rw [← Nat.succ_pred_eq_of_pos (orderedSeqWeight_pos _ _)]
      simp only [decideOrderedFL, Bool.or_eq_true]
      exact Or.inl (Or.inr (Or.inr (decideOrderedFL_mono
        (by simp [orderedSeqWeight, OrderedFLFormula.weight]) ih)))

/-- Soundness and completeness of the bounded decision procedure `decideOrderedFL`. -/
theorem decideOrderedFL_iff {α : Type u} [DecidableEq α]
    (Γ : List (OrderedFLFormula α)) (A : OrderedFLFormula α) :
    decideOrderedFL (orderedSeqWeight Γ A) Γ A = true ↔ OrderedFLDerivable false Γ A :=
  ⟨decideOrderedFL_sound, fun ⟨d⟩ => decideOrderedFL_complete d⟩

/-- Decidability of cut-free derivability in non-commutative $\mathrm{FL}$. -/
instance instDecidableOrderedFLCutFree {α : Type u} [DecidableEq α]
    (Γ : List (OrderedFLFormula α)) (A : OrderedFLFormula α) :
    Decidable (OrderedFLDerivable false Γ A) :=
  decidable_of_iff (decideOrderedFL (orderedSeqWeight Γ A) Γ A = true)
    (decideOrderedFL_iff Γ A)

/-- Decidability of full (cut-enabled) derivability in non-commutative $\mathrm{FL}$. -/
instance instDecidableOrderedFLDerivable {α : Type u} [DecidableEq α]
    (Γ : List (OrderedFLFormula α)) (A : OrderedFLFormula α) :
    Decidable (OrderedFLDerivable true Γ A) :=
  decidable_of_iff (OrderedFLDerivable false Γ A) (orderedFL_cutElimination Γ A).symm

/-- Evaluation of an `OrderedFLFormula` in a bounded `PointedResiduatedLattice`. -/
@[expose] def orderedFLEval {α : Type u} {L : Type v}
    [PointedResiduatedLattice L] [BoundedOrder L] (v : α → L) : OrderedFLFormula α → L
  | .atom a => v a | .one => 1 | .zero => PointedResiduatedLattice.zeroPt
  | .top => ⊤ | .bot => ⊥
  | .tensor A B => orderedFLEval v A * orderedFLEval v B
  | .ldiv A B => ResiduatedLatticeOps.ldiv (orderedFLEval v A) (orderedFLEval v B)
  | .rdiv A B => ResiduatedLatticeOps.rdiv (orderedFLEval v A) (orderedFLEval v B)
  | .«with» A B => orderedFLEval v A ⊓ orderedFLEval v B
  | .plus A B => orderedFLEval v A ⊔ orderedFLEval v B

/-- Ordered monoid product evaluation of a context `Γ` in a bounded `PointedResiduatedLattice`. -/
@[expose] def orderedFLCtxEval {α : Type u} {L : Type v}
    [PointedResiduatedLattice L] [BoundedOrder L] (v : α → L)
    (Γ : List (OrderedFLFormula α)) : L :=
  (Γ.map (orderedFLEval v)).prod

/-- Algebraic soundness of non-commutative $\mathrm{FL}$ in bounded pointed residuated lattices. -/
theorem orderedFL_sound {α : Type u} {L : Type v} [PointedResiduatedLattice L] [BoundedOrder L]
    {bCut : Bool} {Γ : List (OrderedFLFormula α)} {A : OrderedFLFormula α}
    (h : OrderedFLDerivable bCut Γ A) (v : α → L) :
    orderedFLCtxEval v Γ ≤ orderedFLEval v A := by
  rcases h with ⟨d⟩
  induction d with
  | ax _ => simp [orderedFLCtxEval]
  | oneR => simp [orderedFLCtxEval, orderedFLEval]
  | oneL _ ih => simpa [orderedFLCtxEval, orderedFLEval] using ih
  | topR _ => exact le_top
  | botL Γ₁ Γ₂ _ =>
      simp only [orderedFLCtxEval, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, orderedFLEval]
      have h1 : orderedFLCtxEval v Γ₁ * (⊥ : L) ≤ ⊥ :=
        (ResiduatedLattice.mul_le_iff_le_ldiv _ _ _).mpr bot_le
      have h3 : (⊥ : L) * orderedFLCtxEval v Γ₂ ≤ ⊥ :=
        (ResiduatedLattice.mul_le_iff_le_rdiv _ _ _).mpr bot_le
      exact ((ResiduatedLattice.mul_le_mul_right h1 _).trans
        (by simpa [orderedFLCtxEval] using h3)).trans bot_le
  | tensorL _ ih => simpa [orderedFLCtxEval, orderedFLEval, mul_assoc] using ih
  | tensorR _ _ ih₁ ih₂ =>
      simpa [orderedFLCtxEval, orderedFLEval] using ResiduatedLattice.mul_le_mul ih₁ ih₂
  | ldivL _ _ ih₁ ih₂ =>
      simp only [orderedFLCtxEval, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, orderedFLEval] at ih₁ ih₂ ⊢
      rw [mul_assoc (List.map (orderedFLEval v) _).prod (List.map (orderedFLEval v) _).prod]
      refine (ResiduatedLattice.mul_le_mul_right (ResiduatedLattice.mul_le_mul_left
        ((ResiduatedLattice.mul_le_mul_right ih₁ _).trans
          (ResiduatedLattice.mul_ldiv_le _ _)) _) _).trans ?_
      simpa [mul_assoc] using ih₂
  | ldivR _ ih =>
      simp only [orderedFLCtxEval, List.map_cons, List.prod_cons, orderedFLEval] at ih ⊢
      exact (ResiduatedLattice.mul_le_iff_le_ldiv _ _ _).mp ih
  | rdivL _ _ ih₁ ih₂ =>
      simp only [orderedFLCtxEval, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, orderedFLEval] at ih₁ ih₂ ⊢
      rw [mul_assoc (List.map (orderedFLEval v) _).prod (ResiduatedLatticeOps.rdiv _ _)]
      refine (ResiduatedLattice.mul_le_mul_right (ResiduatedLattice.mul_le_mul_left
        ((ResiduatedLattice.mul_le_mul_left ih₁ _).trans
          (ResiduatedLattice.rdiv_mul_le _ _)) _) _).trans ?_
      simpa [mul_assoc] using ih₂
  | rdivR _ ih =>
      simp only [orderedFLCtxEval, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, orderedFLEval] at ih ⊢
      exact (ResiduatedLattice.mul_le_iff_le_rdiv _ _ _).mp ih
  | withL₁ _ ih =>
      simp only [orderedFLCtxEval, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, orderedFLEval] at ih ⊢
      exact (ResiduatedLattice.mul_le_mul_right
        (ResiduatedLattice.mul_le_mul_left inf_le_left _) _).trans ih
  | withL₂ _ ih =>
      simp only [orderedFLCtxEval, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, orderedFLEval] at ih ⊢
      exact (ResiduatedLattice.mul_le_mul_right
        (ResiduatedLattice.mul_le_mul_left inf_le_right _) _).trans ih
  | withR _ _ ih₁ ih₂ => exact le_inf ih₁ ih₂
  | plusL _ _ ih₁ ih₂ =>
      simp only [orderedFLCtxEval, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, orderedFLEval] at ih₁ ih₂ ⊢
      rw [ResiduatedLattice.mul_sup, ResiduatedLattice.sup_mul]; exact sup_le ih₁ ih₂
  | plusR₁ _ ih => exact ih.trans le_sup_left
  | plusR₂ _ ih => exact ih.trans le_sup_right
  | cut _ _ _ ih₁ ih₂ =>
      simp only [orderedFLCtxEval, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton] at ih₁ ih₂ ⊢
      exact (ResiduatedLattice.mul_le_mul_right
        (ResiduatedLattice.mul_le_mul_left ih₁ _) _).trans ih₂

section OrderedFLLindenbaum

private theorem orderedFL_trans {α : Type u} {A B C : OrderedFLFormula α}
    (h1 : OrderedFLDerivable true [A] B) (h2 : OrderedFLDerivable true [B] C) :
    OrderedFLDerivable true [A] C :=
  let ⟨d1⟩ := h1; let ⟨d2⟩ := h2
  ⟨OrderedFLDeriv.cut (Γ₁ := []) (Γ₂ := []) rfl d1 d2⟩

private def orderedFLSetoid (α : Type u) : Setoid (OrderedFLFormula α) where
  r A B := OrderedFLDerivable true [A] B ∧ OrderedFLDerivable true [B] A
  iseqv := ⟨fun A => ⟨⟨.ax A⟩, ⟨.ax A⟩⟩, fun h => ⟨h.2, h.1⟩,
    fun h1 h2 => ⟨orderedFL_trans h1.1 h2.1, orderedFL_trans h2.2 h1.2⟩⟩

private abbrev OrderedFLLind (α : Type u) := Quotient (orderedFLSetoid α)

private local instance instOrderedFLLindLattice (α : Type u) : Lattice (OrderedFLLind α) where
  le := Quotient.lift₂ (fun A B => OrderedFLDerivable true [A] B) (fun _ _ _ _ h1 h2 =>
    propext ⟨fun h => orderedFL_trans h1.2 (orderedFL_trans h h2.1),
             fun h => orderedFL_trans h1.1 (orderedFL_trans h h2.2)⟩)
  le_refl x := Quotient.inductionOn x fun A => ⟨.ax A⟩
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ => orderedFL_trans
  le_antisymm x y := Quotient.inductionOn₂ x y fun _ _ h1 h2 => Quotient.sound ⟨h1, h2⟩
  inf := Quotient.lift₂ (fun A B => ⟦A.«with» B⟧) (fun _ _ _ _ h1 h2 => by
    have m : ∀ {X₁ X₂ Y₁ Y₂ : OrderedFLFormula α}, OrderedFLDerivable true [X₁] X₂ →
        OrderedFLDerivable true [Y₁] Y₂ → OrderedFLDerivable true [X₁.«with» Y₁] (X₂.«with» Y₂) :=
      fun ⟨d1⟩ ⟨d2⟩ => ⟨.withR (OrderedFLDeriv.withL₁ (Γ₁ := []) (Γ₂ := []) d1)
        (OrderedFLDeriv.withL₂ (Γ₁ := []) (Γ₂ := []) d2)⟩
    exact Quotient.sound ⟨m h1.1 h2.1, m h1.2 h2.2⟩)
  inf_le_left x y := Quotient.inductionOn₂ x y fun A _ =>
    ⟨OrderedFLDeriv.withL₁ (Γ₁ := []) (Γ₂ := []) (.ax A)⟩
  inf_le_right x y := Quotient.inductionOn₂ x y fun _ B =>
    ⟨OrderedFLDeriv.withL₂ (Γ₁ := []) (Γ₂ := []) (.ax B)⟩
  le_inf x y z := Quotient.inductionOn₃ x y z fun _ _ _ ⟨d1⟩ ⟨d2⟩ => ⟨.withR d1 d2⟩
  sup := Quotient.lift₂ (fun A B => ⟦A.plus B⟧) (fun _ _ _ _ h1 h2 => by
    have m : ∀ {X₁ X₂ Y₁ Y₂ : OrderedFLFormula α}, OrderedFLDerivable true [X₁] X₂ →
        OrderedFLDerivable true [Y₁] Y₂ → OrderedFLDerivable true [X₁.plus Y₁] (X₂.plus Y₂) :=
      fun ⟨d1⟩ ⟨d2⟩ => ⟨OrderedFLDeriv.plusL (Γ₁ := []) (Γ₂ := []) d1.plusR₁ d2.plusR₂⟩
    exact Quotient.sound ⟨m h1.1 h2.1, m h1.2 h2.2⟩)
  le_sup_left x y := Quotient.inductionOn₂ x y fun A _ => ⟨(OrderedFLDeriv.ax A).plusR₁⟩
  le_sup_right x y := Quotient.inductionOn₂ x y fun _ B => ⟨(OrderedFLDeriv.ax B).plusR₂⟩
  sup_le x y z := Quotient.inductionOn₃ x y z fun _ _ _ ⟨d1⟩ ⟨d2⟩ =>
    ⟨OrderedFLDeriv.plusL (Γ₁ := []) (Γ₂ := []) d1 d2⟩

private local instance instOrderedFLLindBounded (α : Type u) : BoundedOrder (OrderedFLLind α) where
  top := ⟦.top⟧
  le_top x := Quotient.inductionOn x fun A => ⟨.topR [A]⟩
  bot := ⟦.bot⟧
  bot_le x := Quotient.inductionOn x fun A => ⟨OrderedFLDeriv.botL [] [] A⟩

private local instance instOrderedFLLindPointedRL (α : Type u) :
    PointedResiduatedLattice (OrderedFLLind α) where
  one := ⟦.one⟧
  mul := Quotient.lift₂ (fun A B => ⟦A.tensor B⟧) (fun _ _ _ _ h1 h2 => by
    have m : ∀ {X₁ X₂ Y₁ Y₂ : OrderedFLFormula α}, OrderedFLDerivable true [X₁] X₂ →
        OrderedFLDerivable true [Y₁] Y₂ → OrderedFLDerivable true [X₁.tensor Y₁] (X₂.tensor Y₂) :=
      fun ⟨d1⟩ ⟨d2⟩ => ⟨OrderedFLDeriv.tensorL (Γ₁ := []) (Γ₂ := []) (d1.tensorR d2)⟩
    exact Quotient.sound ⟨m h1.1 h2.1, m h1.2 h2.2⟩)
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun A B C => Quotient.sound
    ⟨⟨OrderedFLDeriv.tensorL (Γ₁ := []) (Γ₂ := []) (OrderedFLDeriv.tensorL (Γ₁ := []) (Γ₂ := [C])
      ((OrderedFLDeriv.ax A).tensorR
        ((OrderedFLDeriv.ax B).tensorR (OrderedFLDeriv.ax C))))⟩,
     ⟨OrderedFLDeriv.tensorL (Γ₁ := []) (Γ₂ := []) (OrderedFLDeriv.tensorL (Γ₁ := [A]) (Γ₂ := [])
      (((OrderedFLDeriv.ax A).tensorR (OrderedFLDeriv.ax B)).tensorR
        (OrderedFLDeriv.ax C)))⟩⟩
  one_mul x := Quotient.inductionOn x fun A => Quotient.sound
    ⟨⟨OrderedFLDeriv.tensorL (Γ₁ := []) (Γ₂ := [])
      (OrderedFLDeriv.oneL (Γ₁ := []) (Γ₂ := [A]) (OrderedFLDeriv.ax A))⟩,
     ⟨OrderedFLDeriv.oneR.tensorR (OrderedFLDeriv.ax A)⟩⟩
  mul_one x := Quotient.inductionOn x fun A => Quotient.sound
    ⟨⟨OrderedFLDeriv.tensorL (Γ₁ := []) (Γ₂ := [])
      (OrderedFLDeriv.oneL (Γ₁ := [A]) (Γ₂ := []) (OrderedFLDeriv.ax A))⟩,
     ⟨by simpa using (OrderedFLDeriv.ax A).tensorR OrderedFLDeriv.oneR⟩⟩
  ldiv := Quotient.lift₂ (fun A B => ⟦A.ldiv B⟧) (fun _ _ _ _ h1 h2 => by
    have m : ∀ {X₁ X₂ Y₁ Y₂ : OrderedFLFormula α}, OrderedFLDerivable true [X₂] X₁ →
        OrderedFLDerivable true [Y₁] Y₂ → OrderedFLDerivable true [X₁.ldiv Y₁] (X₂.ldiv Y₂) :=
      fun ⟨d1⟩ ⟨d2⟩ => ⟨.ldivR (OrderedFLDeriv.ldivL (Γ₁ := []) (Γ₂ := []) d1 d2)⟩
    exact Quotient.sound ⟨m h1.2 h2.1, m h1.1 h2.2⟩)
  rdiv := Quotient.lift₂ (fun A B => ⟦A.rdiv B⟧) (fun _ _ _ _ h1 h2 => by
    have m : ∀ {X₁ X₂ Y₁ Y₂ : OrderedFLFormula α}, OrderedFLDerivable true [X₁] X₂ →
        OrderedFLDerivable true [Y₂] Y₁ → OrderedFLDerivable true [X₁.rdiv Y₁] (X₂.rdiv Y₂) :=
      fun ⟨d1⟩ ⟨d2⟩ => ⟨.rdivR (by simpa using OrderedFLDeriv.rdivL (Γ₁ := []) (Γ₂ := []) d2 d1)⟩
    exact Quotient.sound ⟨m h1.1 h2.2, m h1.2 h2.1⟩)
  mul_le_iff_le_ldiv x y z := Quotient.inductionOn₃ x y z fun A B C =>
    ⟨fun ⟨d⟩ => ⟨.ldivR (OrderedFLDeriv.cut (Γ₁ := []) (Γ₂ := []) rfl
      ((OrderedFLDeriv.ax A).tensorR (OrderedFLDeriv.ax B)) d)⟩,
     fun ⟨d⟩ => ⟨OrderedFLDeriv.tensorL (Γ₁ := []) (Γ₂ := [])
      (OrderedFLDeriv.cut (Γ₁ := [A]) (Γ₂ := []) rfl d
        (OrderedFLDeriv.ldivL (Γ₁ := []) (Γ₂ := [])
          (OrderedFLDeriv.ax A) (OrderedFLDeriv.ax C)))⟩⟩
  mul_le_iff_le_rdiv x y z := Quotient.inductionOn₃ x y z fun A B C =>
    ⟨fun ⟨d⟩ => ⟨.rdivR (OrderedFLDeriv.cut (Γ₁ := []) (Γ₂ := []) rfl
      ((OrderedFLDeriv.ax A).tensorR (OrderedFLDeriv.ax B)) d)⟩,
     fun ⟨d⟩ =>
      let hr : OrderedFLDeriv true [C.rdiv B, B] C := by
        simpa using OrderedFLDeriv.rdivL (Γ₁ := []) (Γ₂ := [])
          (OrderedFLDeriv.ax B) (OrderedFLDeriv.ax C)
      ⟨OrderedFLDeriv.tensorL (Γ₁ := []) (Γ₂ := [])
        (OrderedFLDeriv.cut (Γ₁ := []) (Γ₂ := [B]) rfl d hr)⟩⟩
  zeroPt := ⟦.zero⟧

private def orderedFLCtxFold {α : Type u} : List (OrderedFLFormula α) → OrderedFLFormula α
  | [] => .one
  | A :: Γ => A.tensor (orderedFLCtxFold Γ)

private theorem orderedFLEval_lind {α : Type u} (A : OrderedFLFormula α) :
    orderedFLEval (L := OrderedFLLind α) (fun a => ⟦.atom a⟧) A = ⟦A⟧ := by
  induction A <;> simp [orderedFLEval, *] <;> rfl

private theorem orderedFLCtxEval_lind {α : Type u} (Γ : List (OrderedFLFormula α)) :
    orderedFLCtxEval (L := OrderedFLLind α) (fun a => ⟦.atom a⟧) Γ = ⟦orderedFLCtxFold Γ⟧ := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih =>
      simp only [orderedFLCtxEval, List.map_cons, List.prod_cons, orderedFLEval_lind] at ih ⊢
      rw [ih]; rfl

private theorem orderedFLDeriv_ctxFold {α : Type u} :
    ∀ Γ : List (OrderedFLFormula α), OrderedFLDerivable true Γ (orderedFLCtxFold Γ)
  | [] => ⟨.oneR⟩
  | A :: Γ => let ⟨d⟩ := orderedFLDeriv_ctxFold Γ; ⟨(OrderedFLDeriv.ax A).tensorR d⟩

private theorem orderedFL_complete_from_lind {α : Type u}
    (Γ : List (OrderedFLFormula α)) (A : OrderedFLFormula α)
    (h : ∀ (L : Type u) [PointedResiduatedLattice L] [BoundedOrder L] (v : α → L),
      orderedFLCtxEval v Γ ≤ orderedFLEval v A) :
    OrderedFLDerivable true Γ A := by
  have hl := h (OrderedFLLind α) (fun a => ⟦.atom a⟧)
  rw [orderedFLCtxEval_lind, orderedFLEval_lind] at hl
  obtain ⟨d1⟩ := orderedFLDeriv_ctxFold Γ; obtain ⟨d2⟩ := hl
  exact (orderedFLDerivable_def true Γ A).mpr
    ⟨by simpa using OrderedFLDeriv.cut (Γ₁ := []) (Γ₂ := []) rfl d1 d2⟩

end OrderedFLLindenbaum

/-- Algebraic soundness and Lindenbaum--Tarski completeness for non-commutative $\mathrm{FL}$
over bounded pointed residuated lattices. -/
theorem orderedFL_sound_and_complete_pointedResiduatedLattice {α : Type u}
    (Γ : List (OrderedFLFormula α)) (A : OrderedFLFormula α) :
    OrderedFLDerivable true Γ A ↔
      ∀ (L : Type u) [PointedResiduatedLattice L] [BoundedOrder L] (v : α → L),
        orderedFLCtxEval v Γ ≤ orderedFLEval v A :=
  ⟨fun h _ _ _ v => orderedFL_sound h v, orderedFL_complete_from_lind Γ A⟩

private theorem orderedFLDeriv_atom_eq {α : Type u} {Γ : List (OrderedFLFormula α)} {x : α}
    (hΓ : ∀ X ∈ Γ, ∃ y, X = .atom y) (d : OrderedFLDeriv false Γ (.atom x)) :
    Γ = [.atom x] := by
  match d with
  | .ax _ => rfl
  | .oneL _ => obtain ⟨_, h⟩ := hΓ .one (by simp); cases h
  | .botL _ _ _ => obtain ⟨_, h⟩ := hΓ .bot (by simp); cases h
  | .tensorL (A := A) (B := B) _ => obtain ⟨_, h⟩ := hΓ (A.tensor B) (by simp); cases h
  | .ldivL (A := A) (B := B) _ _ => obtain ⟨_, h⟩ := hΓ (A.ldiv B) (by simp); cases h
  | .rdivL (A := A) (B := B) _ _ => obtain ⟨_, h⟩ := hΓ (B.rdiv A) (by simp); cases h
  | .withL₁ (A := A) (B := B) _ | .withL₂ (A := A) (B := B) _ =>
      obtain ⟨_, h⟩ := hΓ (A.«with» B) (by simp); cases h
  | .plusL (A := A) (B := B) _ _ => obtain ⟨_, h⟩ := hΓ (A.plus B) (by simp); cases h

private theorem orderedFLDeriv_not_comm_aux {α : Type u} {a b : α} (hab : a ≠ b)
    {Γ : List (OrderedFLFormula α)} {C : OrderedFLFormula α}
    (d : OrderedFLDeriv false Γ C)
    (hΓ : Γ = [(OrderedFLFormula.atom a).tensor (OrderedFLFormula.atom b)] ∨
      Γ = [OrderedFLFormula.atom a, OrderedFLFormula.atom b])
    (hC : C = (OrderedFLFormula.atom b).tensor (OrderedFLFormula.atom a)) : False := by
  have mem_ab : ∀ {X}, X ∈ Γ →
      X = (OrderedFLFormula.atom a).tensor (OrderedFLFormula.atom b) ∨
        X = .atom a ∨ X = .atom b := fun hX => by
    rcases hΓ with rfl | rfl <;> simp at hX <;> tauto
  match d with
  | .ax _ => subst hC; simp [hab] at hΓ
  | .oneR | .topR _ | .ldivR _ | .rdivR _ | .withR _ _ | .plusR₁ _ | .plusR₂ _ => cases hC
  | .oneL _ => rcases mem_ab (X := .one) (by simp) with h | h | h <;> cases h
  | .botL _ _ _ => rcases mem_ab (X := .bot) (by simp) with h | h | h <;> cases h
  | .ldivL (A := P) (B := Q) _ _ =>
      rcases mem_ab (X := P.ldiv Q) (by simp) with h | h | h <;> cases h
  | .rdivL (A := P) (B := Q) _ _ =>
      rcases mem_ab (X := Q.rdiv P) (by simp) with h | h | h <;> cases h
  | .withL₁ (A := P) (B := Q) _ | .withL₂ (A := P) (B := Q) _ =>
      rcases mem_ab (X := P.«with» Q) (by simp) with h | h | h <;> cases h
  | .plusL (A := P) (B := Q) _ _ =>
      rcases mem_ab (X := P.plus Q) (by simp) with h | h | h <;> cases h
  | .tensorL (Γ₁ := L₁) (Γ₂ := L₂) (A := P) (B := Q) d' =>
      rcases hΓ with hΓ | hΓ
      · have hmem : P.tensor Q ∈ [(OrderedFLFormula.atom a).tensor (OrderedFLFormula.atom b)] :=
          hΓ ▸ by simp
        simp only [List.mem_singleton, OrderedFLFormula.tensor.injEq] at hmem
        rcases hmem with ⟨hP, hQ⟩
        have hlen := congrArg List.length hΓ
        simp only [List.length_append, List.length_singleton] at hlen
        have hL1 : L₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hL2 : L₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
        exact orderedFLDeriv_not_comm_aux hab d' (Or.inr (by simp [hL1, hL2, hP, hQ])) hC
      · have hmem : P.tensor Q ∈ [OrderedFLFormula.atom a, OrderedFLFormula.atom b] :=
          hΓ ▸ by simp
        simp at hmem
  | .tensorR (Γ₁ := G₁) (Γ₂ := G₂) d1 d2 =>
      simp only [OrderedFLFormula.tensor.injEq] at hC
      rcases hC with ⟨rfl, rfl⟩
      rcases hΓ with hΓ | hΓ
      · have hlen := congrArg List.length hΓ
        simp only [List.length_append, List.length_singleton] at hlen
        have hnil : G₁ = [] ∨ G₂ = [] := by
          rcases Nat.eq_zero_or_pos G₁.length with h1 | h1
          · exact Or.inl (List.eq_nil_of_length_eq_zero h1)
          · exact Or.inr (List.eq_nil_of_length_eq_zero (by omega))
        rcases hnil with rfl | rfl
        · exact absurd (orderedFLDeriv_atom_eq (fun _ h => by cases h) d1) (by simp)
        · exact absurd (orderedFLDeriv_atom_eq (fun _ h => by cases h) d2) (by simp)
      · have hmem : ∀ X ∈ G₁ ++ G₂, ∃ y, X = .atom y := fun X hX => by
          rw [hΓ] at hX
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
          rcases hX with rfl | rfl <;> exact ⟨_, rfl⟩
        have e1 := orderedFLDeriv_atom_eq (fun X hX => hmem X (List.mem_append_left _ hX)) d1
        have e2 := orderedFLDeriv_atom_eq (fun X hX => hmem X (List.mem_append_right _ hX)) d2
        rw [e1, e2] at hΓ
        simp only [List.cons_append, List.nil_append, List.cons.injEq,
          OrderedFLFormula.atom.injEq] at hΓ
        exact hab hΓ.1.symm
termination_by d.height
decreasing_by simp [OrderedFLDeriv.height]

/-- Separation witness: exchange fails in non-commutative $\mathrm{FL}$ ($a \otimes b \nvdash
b \otimes a$ for distinct atoms $a \ne b$). -/
theorem orderedFL_not_comm {α : Type u} {a b : α} (hab : a ≠ b) :
    ¬ OrderedFLDerivable true [(OrderedFLFormula.atom a).tensor (OrderedFLFormula.atom b)]
      ((OrderedFLFormula.atom b).tensor (OrderedFLFormula.atom a)) := by
  rw [orderedFL_cutElimination]
  rintro ⟨d⟩
  exact orderedFLDeriv_not_comm_aux hab d (Or.inl rfl) rfl

/-- Concrete bounded pointed residuated lattice on subsets of a monoid `M` (with `zeroPt = ⊥`). -/
@[ext] structure PointedPowerMonoid (M : Type u) where
  /-- Underlying element of `ResiduatedLattice.PowerMonoid M`. -/
  toPowerMonoid : ResiduatedLattice.PowerMonoid M

namespace PointedPowerMonoid

/-- Pointed residuated lattice structure on `PointedPowerMonoid M`. -/
instance instPointedResiduatedLattice {M : Type u} [Monoid M] :
    PointedResiduatedLattice (PointedPowerMonoid M) where
  le a b := a.toPowerMonoid ≤ b.toPowerMonoid
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := congrArg mk (le_antisymm h1 h2)
  sup a b := ⟨a.toPowerMonoid ⊔ b.toPowerMonoid⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf a b := ⟨a.toPowerMonoid ⊓ b.toPowerMonoid⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  one := ⟨1⟩
  mul a b := ⟨a.toPowerMonoid * b.toPowerMonoid⟩
  mul_assoc _ _ _ := congrArg mk (mul_assoc _ _ _)
  one_mul _ := congrArg mk (one_mul _)
  mul_one _ := congrArg mk (mul_one _)
  ldiv a b := ⟨ResiduatedLatticeOps.ldiv a.toPowerMonoid b.toPowerMonoid⟩
  rdiv a b := ⟨ResiduatedLatticeOps.rdiv a.toPowerMonoid b.toPowerMonoid⟩
  mul_le_iff_le_rdiv _ _ _ := ResiduatedLattice.mul_le_iff_le_rdiv _ _ _
  mul_le_iff_le_ldiv _ _ _ := ResiduatedLattice.mul_le_iff_le_ldiv _ _ _
  zeroPt := ⟨⟨∅⟩⟩

/-- Bounded order instance on `PointedPowerMonoid M` with `⊥ = ∅` and `⊤ = Set.univ`. -/
instance instBoundedOrder {M : Type u} [Monoid M] : BoundedOrder (PointedPowerMonoid M) where
  top := ⟨⟨Set.univ⟩⟩
  le_top _ _ _ := trivial
  bot := ⟨⟨∅⟩⟩
  bot_le _ _ h := False.elim h

/-- `PointedPowerMonoid (Function.End ℤ)` is a concrete non-commutative bounded pointed
residuated lattice. -/
theorem not_isComm_end_int :
    ¬ ResiduatedLattice.IsComm (PointedPowerMonoid (Function.End ℤ)) := fun h =>
  ResiduatedLattice.PowerMonoid.not_isComm_end_int fun x y =>
    congrArg PointedPowerMonoid.toPowerMonoid (h ⟨x⟩ ⟨y⟩)

end PointedPowerMonoid

end PaperLib.Logic.Substructural
