/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.NonClassical.ResiduatedLattice
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Finset.Union

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Insert
import Mathlib.Data.List.Basic
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Quot
import Mathlib.Order.Basic
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Lattice

/-!
# Commutative Full Lambek Calculi: Cut-Elimination, Decidability, and Completeness

This module develops the syntactic and algebraic metatheory of the contraction-free commutative
Full Lambek calculus $\mathrm{FL}_e$ and its left-weakened (integral) extension
$\mathrm{FL}_{ei}$ (exported under the `FLew*` names) over `CommResiduatedLattice` and
`ResiduatedLattice.IsIntegral` under standard Lean axioms. Here `CommFLFormula.zero` is an
unconstrained pointed constant without a right-weakening (`zeroL`) rule, matching integral
pointed commutative residuated lattices rather than bounded $\mathrm{FL}_{ew}$ with $0 = \bot$.

## Main definitions

* `PaperLib.Logic.Substructural.CommFLFormula`,
  `PaperLib.Logic.Substructural.CommFLDeriv`,
  `PaperLib.Logic.Substructural.CommFLDerivable`,
  `PaperLib.Logic.Substructural.FLeDerivable`,
  `PaperLib.Logic.Substructural.FLewDerivable`: multiset-context single-succedent Gentzen sequent
  derivations parameterized by left weakening (`bW : Bool`) and cut availability (`bCut : Bool`).
* `PaperLib.Logic.Substructural.decideCommFL`: computable bounded proof-search decision procedure.
* `PaperLib.Logic.Substructural.CommFLValuation`,
  `PaperLib.Logic.Substructural.CommThreePointNonIntegral`: algebraic valuations in bounded
  commutative residuated lattices and the three-element non-integral residuated chain.

## Main results

* `PaperLib.Logic.Substructural.commFL_subformulaProperty`: cut-free subformula property for
  $\mathrm{FL}_e$ and left-weakened $\mathrm{FL}_{ei}$.
* `PaperLib.Logic.Substructural.commFL_cutElimination`: constructive Gentzen cut-elimination via
  double induction on cut-formula weight and derivation height.
* `PaperLib.Logic.Substructural.decideCommFL_iff`,
  `PaperLib.Logic.Substructural.decideCommFL_iff_derivable`,
  `PaperLib.Logic.Substructural.instDecidableCommFLCutFree`,
  `PaperLib.Logic.Substructural.instDecidableCommFLDerivable`: soundness, completeness, and
  decidability of bounded proof search.
* `PaperLib.Logic.Substructural.commFL_sound`,
  `PaperLib.Logic.Substructural.fle_sound_and_complete_commResiduatedLattice`,
  `PaperLib.Logic.Substructural.flew_sound_and_complete_residuatedIsIntegral`: algebraic soundness
  and Lindenbaum–Tarski completeness for $\mathrm{FL}_e$ and left-weakened $\mathrm{FL}_{ei}$.
* `PaperLib.Logic.Substructural.commThreePointNonIntegral_not_isIntegral`,
  `PaperLib.Logic.Substructural.tensor_comm_derivable`,
  `PaperLib.Logic.Substructural.fle_strictly_weaker_than_flew`: non-integrality, tensor
  commutativity, and strict separation $\mathrm{FL}_e \subsetneq \mathrm{FL}_{ei}$.

## References

* H. Ono and Y. Komori, *Logics without the contraction rule*, Journal of Symbolic Logic **50**
  (1985), no. 1, 169–201, doi:10.2307/2273798.
* N. Galatos, P. Jipsen, T. Kowalski, and H. Ono, *Residuated Lattices: An Algebraic Glimpse at
  Substructural Logics*, Studies in Logic and the Foundations of Mathematics, Vol. 151, Elsevier
  (2007), Ch. 2–3, doi:10.1016/S0049-237X(07)X8002-9.
* G. Gentzen, *Untersuchungen über das logische Schließen. I*, Mathematische Zeitschrift **39**
  (1935), 176–210, doi:10.1007/BF01201353.

## Tags

substructural logic, commutative Full Lambek calculus, cut elimination, residuated lattice
-/

public section

namespace PaperLib.Logic.Substructural

universe u v

/-! ### Private Multiset Helpers -/

private theorem multiset_add_singleton_eq_add_singleton {α : Type*}
    {Γ Δ : Multiset α} {X A : α} (h : Γ + {X} = Δ + {A}) :
    (X = A ∧ Γ = Δ) ∨ (∃ Δ₀, Δ = Δ₀ + {X} ∧ Γ = Δ₀ + {A}) := by
  classical
  by_cases hXA : X = A
  · subst hXA; exact Or.inl ⟨rfl, add_right_cancel h⟩
  · have hmem : X ∈ Δ + {A} := h ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self X))
    rcases Multiset.mem_add.mp hmem with hΔ | hA
    · obtain ⟨Δ₀, rfl⟩ := Multiset.exists_cons_of_mem hΔ
      refine Or.inr ⟨Δ₀, by rw [← Multiset.singleton_add, add_comm], add_right_cancel <| by
        calc Γ + {X} = (X ::ₘ Δ₀) + {A} := h
          _ = (Δ₀ + {A}) + {X} := by rw [← Multiset.singleton_add]; ac_rfl⟩
    · exact absurd (Multiset.mem_singleton.mp hA) hXA

private theorem multiset_add_eq_add_singleton {α : Type*}
    {Γ₁ Γ₂ Δ : Multiset α} {A : α} (h : Γ₁ + Γ₂ = Δ + {A}) :
    (∃ Γ₁', Γ₁ = Γ₁' + {A} ∧ Δ = Γ₁' + Γ₂) ∨
    (∃ Γ₂', Γ₂ = Γ₂' + {A} ∧ Δ = Γ₁ + Γ₂') := by
  have hmem : A ∈ Γ₁ + Γ₂ := h ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self A))
  rcases Multiset.mem_add.mp hmem with h1 | h2
  · obtain ⟨Γ₁', rfl⟩ := Multiset.exists_cons_of_mem h1
    exact Or.inl ⟨Γ₁', by rw [← Multiset.singleton_add, add_comm], (add_right_cancel <| by
      calc (Γ₁' + Γ₂) + {A} = (A ::ₘ Γ₁') + Γ₂ := by rw [← Multiset.singleton_add]; ac_rfl
        _ = Δ + {A} := h).symm⟩
  · obtain ⟨Γ₂', rfl⟩ := Multiset.exists_cons_of_mem h2
    exact Or.inr ⟨Γ₂', by rw [← Multiset.singleton_add, add_comm], (add_right_cancel <| by
      calc (Γ₁ + Γ₂') + {A} = Γ₁ + (A ::ₘ Γ₂') := by rw [← Multiset.singleton_add]; ac_rfl
        _ = Δ + {A} := h).symm⟩

private theorem multiset_singleton_eq_add_singleton {α : Type*}
    {Δ : Multiset α} {C A : α} (h : ({C} : Multiset α) = Δ + {A}) : Δ = 0 ∧ C = A := by
  have hcard := congrArg Multiset.card h
  simp only [Multiset.card_singleton, Multiset.card_add] at hcard
  obtain rfl : Δ = 0 := Multiset.card_eq_zero.mp (by omega)
  simpa using h

private theorem multiset_zero_ne_add_singleton {α : Type*}
    {Δ : Multiset α} {A : α} (h : (0 : Multiset α) = Δ + {A}) : False :=
  Multiset.notMem_zero A (h ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self A)))

private def multisetAny {β : Type u} (s : Multiset β) (p : β → Bool) : Bool :=
  Quot.liftOn s (fun l => l.any p) (fun _ _ h => Bool.eq_iff_iff.mpr <| by
    simp only [List.any_eq_true]
    exact ⟨fun ⟨x, hx, hp⟩ => ⟨x, h.mem_iff.mp hx, hp⟩,
      fun ⟨x, hx, hp⟩ => ⟨x, h.mem_iff.mpr hx, hp⟩⟩)

private theorem multisetAny_eq_true {β : Type u} {s : Multiset β} {p : β → Bool} :
    multisetAny s p = true ↔ ∃ x ∈ s, p x = true :=
  Quot.inductionOn s fun l => by
    change l.any p = true ↔ ∃ x ∈ (l : Multiset β), p x = true; simp [List.any_eq_true]

private def listBipartitions {β : Type u} : List β → List (List β × List β)
  | [] => [([], [])]
  | x :: xs => (listBipartitions xs).flatMap fun p => [(x :: p.1, p.2), (p.1, x :: p.2)]

private theorem listBipartitions_sum {β : Type u} :
    ∀ {l l₁ l₂ : List β}, (l₁, l₂) ∈ listBipartitions l →
      (l₁ : Multiset β) + (l₂ : Multiset β) = (l : Multiset β)
  | [], _, _, h => by
      simp only [listBipartitions, List.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
  | x :: xs, _, _, h => by
      simp only [listBipartitions, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false] at h
      rcases h with ⟨⟨a, b⟩, hab, hq⟩
      simp only [Prod.mk.injEq] at hq
      have ih := listBipartitions_sum hab
      rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [← Multiset.cons_coe, Multiset.cons_add] using congrArg (x ::ₘ ·) ih
      · simpa [← Multiset.cons_coe, Multiset.add_cons] using congrArg (x ::ₘ ·) ih

private theorem exists_listBipartitions_of_add {β : Type u} :
    ∀ {l : List β} {m₁ m₂ : Multiset β}, m₁ + m₂ = (l : Multiset β) →
      ∃ l₁ l₂, (l₁, l₂) ∈ listBipartitions l ∧ (l₁ : Multiset β) = m₁ ∧ (l₂ : Multiset β) = m₂
  | [], m₁, m₂, h => by
      have hcard := congrArg Multiset.card h
      simp only [Multiset.coe_nil, Multiset.card_add, Multiset.card_zero] at hcard
      exact ⟨[], [], by simp [listBipartitions],
        (Multiset.card_eq_zero.mp (by omega)).symm, (Multiset.card_eq_zero.mp (by omega)).symm⟩
  | x :: xs, m₁, m₂, h => by
      rcases Multiset.mem_add.mp (h ▸ Multiset.mem_coe.mpr List.mem_cons_self) with h1 | h2
      · obtain ⟨m₁', rfl⟩ := Multiset.exists_cons_of_mem h1
        have h' : m₁' + m₂ = (xs : Multiset β) := add_left_cancel (a := {x}) <| by
          simpa [← Multiset.cons_coe, ← Multiset.singleton_add, add_assoc] using h
        obtain ⟨l₁, l₂, hm, hl1, hl2⟩ := exists_listBipartitions_of_add h'
        exact ⟨x :: l₁, l₂, List.mem_flatMap.mpr ⟨(l₁, l₂), hm, by simp⟩,
          by simp [← Multiset.cons_coe, hl1], hl2⟩
      · obtain ⟨m₂', rfl⟩ := Multiset.exists_cons_of_mem h2
        have h' : m₁ + m₂' = (xs : Multiset β) := add_left_cancel (a := {x}) <| by
          calc {x} + (m₁ + m₂') = m₁ + (x ::ₘ m₂') := by rw [← Multiset.singleton_add]; ac_rfl
            _ = {x} + (xs : Multiset β) := by
              simpa [← Multiset.cons_coe, ← Multiset.singleton_add] using h
        obtain ⟨l₁, l₂, hm, hl1, hl2⟩ := exists_listBipartitions_of_add h'
        exact ⟨l₁, x :: l₂, List.mem_flatMap.mpr ⟨(l₁, l₂), hm, by simp⟩,
          hl1, by simp [← Multiset.cons_coe, hl2]⟩

private def multisetSplitAny {β : Type u} (s : Multiset β)
    (p : Multiset β → Multiset β → Bool) : Bool :=
  Quot.liftOn s
    (fun l => (listBipartitions l).any fun q => p (q.1 : Multiset β) (q.2 : Multiset β))
    (fun _ _ h => Bool.eq_iff_iff.mpr <| by
      have step : ∀ {u v : List β}, (u : Multiset β) = (v : Multiset β) →
          ((listBipartitions u).any fun q => p q.1 q.2) = true →
          ((listBipartitions v).any fun q => p q.1 q.2) = true := by
        intro u v huv hu; rw [List.any_eq_true] at hu ⊢
        rcases hu with ⟨⟨a, b⟩, hab, hp⟩
        obtain ⟨a', b', hab', ha', hb'⟩ :=
          exists_listBipartitions_of_add ((listBipartitions_sum hab).trans huv)
        exact ⟨(a', b'), hab', by rwa [ha', hb']⟩
      exact ⟨step (Quot.sound h), step (Quot.sound h.symm)⟩)

private theorem multisetSplitAny_eq_true {β : Type u} {s : Multiset β}
    {p : Multiset β → Multiset β → Bool} :
    multisetSplitAny s p = true ↔ ∃ s₁ s₂ : Multiset β, s₁ + s₂ = s ∧ p s₁ s₂ = true :=
  Quot.inductionOn s fun l => by
    change ((listBipartitions l).any fun q => p (q.1 : Multiset β) (q.2 : Multiset β)) = true ↔
      ∃ s₁ s₂ : Multiset β, s₁ + s₂ = (l : Multiset β) ∧ p s₁ s₂ = true
    rw [List.any_eq_true]
    exact ⟨fun ⟨⟨a, b⟩, hab, hp⟩ => ⟨a, b, listBipartitions_sum hab, hp⟩,
      fun ⟨s₁, s₂, hsum, hp⟩ =>
        let ⟨a, b, hab, ha, hb⟩ := exists_listBipartitions_of_add hsum
        ⟨(a, b), hab, by rwa [ha, hb]⟩⟩

/-! ### Commutative Full Lambek Formulas -/

/-- Formulas of the commutative Full Lambek calculi ($\mathrm{FL}_e$, $\mathrm{FL}_{ei}$)
over atoms `α`, with an unconstrained pointed constant `zero` separate from `bot`. -/
inductive CommFLFormula (α : Type u) : Type u
  | atom (a : α)
  | one | zero | top | bot
  | tensor (A B : CommFLFormula α)
  | lolli (A B : CommFLFormula α)
  | «with» (A B : CommFLFormula α)
  | plus (A B : CommFLFormula α)
  deriving DecidableEq

namespace CommFLFormula

variable {α : Type u}

/-- Syntactic node weight of a `CommFLFormula`, strictly positive on every formula. -/
@[expose] def weight : CommFLFormula α → ℕ
  | .atom _ | .one | .zero | .top | .bot => 1
  | .tensor A B | .lolli A B | .«with» A B | .plus A B => A.weight + B.weight + 1

/-- Weight of an atomic `CommFLFormula` is `1`. -/
@[simp] theorem weight_atom (a : α) : (atom a).weight = 1 := rfl

/-- Weight of `.one` in `CommFLFormula` is `1`. -/
@[simp] theorem weight_one : (one : CommFLFormula α).weight = 1 := rfl

/-- Weight of `.zero` in `CommFLFormula` is `1`. -/
@[simp] theorem weight_zero : (zero : CommFLFormula α).weight = 1 := rfl

/-- Weight of `.top` in `CommFLFormula` is `1`. -/
@[simp] theorem weight_top : (top : CommFLFormula α).weight = 1 := rfl

/-- Weight of `.bot` in `CommFLFormula` is `1`. -/
@[simp] theorem weight_bot : (bot : CommFLFormula α).weight = 1 := rfl

/-- Weight of a multiplicative conjunction `A.tensor B`. -/
@[simp] theorem weight_tensor (A B : CommFLFormula α) :
    (A.tensor B).weight = A.weight + B.weight + 1 := rfl

/-- Weight of a linear implication `A.lolli B`. -/
@[simp] theorem weight_lolli (A B : CommFLFormula α) :
    (A.lolli B).weight = A.weight + B.weight + 1 := rfl

/-- Weight of an additive conjunction `A.«with» B`. -/
@[simp] theorem weight_with (A B : CommFLFormula α) :
    (A.«with» B).weight = A.weight + B.weight + 1 := rfl

/-- Weight of an additive disjunction `A.plus B`. -/
@[simp] theorem weight_plus (A B : CommFLFormula α) :
    (A.plus B).weight = A.weight + B.weight + 1 := rfl

/-- Every `CommFLFormula` has strictly positive weight. -/
theorem weight_pos : ∀ A : CommFLFormula α, 0 < A.weight
  | .atom _ | .one | .zero | .top | .bot => Nat.zero_lt_one
  | .tensor _ _ | .lolli _ _ | .«with» _ _ | .plus _ _ => Nat.succ_pos _

/-- Finite set of all syntactic subformulas of a `CommFLFormula`. -/
@[expose] def subformulas [DecidableEq α] : CommFLFormula α → Finset (CommFLFormula α)
  | .atom a => {.atom a} | .one => {.one} | .zero => {.zero} | .top => {.top} | .bot => {.bot}
  | .tensor A B => insert (.tensor A B) (A.subformulas ∪ B.subformulas)
  | .lolli A B => insert (.lolli A B) (A.subformulas ∪ B.subformulas)
  | .«with» A B => insert (.«with» A B) (A.subformulas ∪ B.subformulas)
  | .plus A B => insert (.plus A B) (A.subformulas ∪ B.subformulas)

/-- Subformula singleton for an atomic `CommFLFormula`. -/
@[simp] theorem subformulas_atom [DecidableEq α] (a : α) : (atom a).subformulas = {atom a} := rfl

/-- Subformula singleton for `.one`. -/
@[simp] theorem subformulas_one [DecidableEq α] : (one : CommFLFormula α).subformulas = {one} := rfl

/-- Subformula singleton for `.zero`. -/
@[simp] theorem subformulas_zero [DecidableEq α] :
    (zero : CommFLFormula α).subformulas = {zero} := rfl

/-- Subformula singleton for `.top`. -/
@[simp] theorem subformulas_top [DecidableEq α] : (top : CommFLFormula α).subformulas = {top} := rfl

/-- Subformula singleton for `.bot`. -/
@[simp] theorem subformulas_bot [DecidableEq α] : (bot : CommFLFormula α).subformulas = {bot} := rfl

/-- Subformula decomposition for `A.tensor B`. -/
@[simp] theorem subformulas_tensor [DecidableEq α] (A B : CommFLFormula α) :
    (A.tensor B).subformulas = insert (A.tensor B) (A.subformulas ∪ B.subformulas) := rfl

/-- Subformula decomposition for `A.lolli B`. -/
@[simp] theorem subformulas_lolli [DecidableEq α] (A B : CommFLFormula α) :
    (A.lolli B).subformulas = insert (A.lolli B) (A.subformulas ∪ B.subformulas) := rfl

/-- Subformula decomposition for `A.«with» B`. -/
@[simp] theorem subformulas_with [DecidableEq α] (A B : CommFLFormula α) :
    (A.«with» B).subformulas = insert (A.«with» B) (A.subformulas ∪ B.subformulas) := rfl

/-- Subformula decomposition for `A.plus B`. -/
@[simp] theorem subformulas_plus [DecidableEq α] (A B : CommFLFormula α) :
    (A.plus B).subformulas = insert (A.plus B) (A.subformulas ∪ B.subformulas) := rfl

/-- Every formula belongs to its own finite set of subformulas. -/
@[simp] theorem self_mem_subformulas [DecidableEq α] : ∀ A : CommFLFormula α, A ∈ A.subformulas
  | .atom _ | .one | .zero | .top | .bot => by simp
  | .tensor _ _ | .lolli _ _ | .«with» _ _ | .plus _ _ => by simp

/-- Subformula membership is transitive. -/
theorem subformulas_subset_of_mem [DecidableEq α] :
    ∀ {A B : CommFLFormula α}, A ∈ B.subformulas → A.subformulas ⊆ B.subformulas
  | _, .atom _, h | _, .one, h | _, .zero, h | _, .top, h | _, .bot, h => by
      simp only [subformulas_atom, subformulas_one, subformulas_zero, subformulas_top,
        subformulas_bot, Finset.mem_singleton] at h; subst h; exact Finset.Subset.rfl
  | _, .tensor _ _, h | _, .lolli _ _, h | _, .«with» _ _, h | _, .plus _ _, h => by
      simp only [subformulas_tensor, subformulas_lolli, subformulas_with, subformulas_plus,
        Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | h1 | h2
      · exact Finset.Subset.rfl
      · exact (subformulas_subset_of_mem h1).trans <|
          Finset.subset_union_left.trans (Finset.subset_insert _ _)
      · exact (subformulas_subset_of_mem h2).trans <|
          Finset.subset_union_right.trans (Finset.subset_insert _ _)

end CommFLFormula

/-- Total syntactic weight of a commutative $\mathrm{FL}$ sequent `Γ ⊢ A`. -/
@[expose] def commSeqWeight {α : Type u} (Γ : Multiset (CommFLFormula α))
    (A : CommFLFormula α) : ℕ :=
  (Γ.map CommFLFormula.weight).sum + A.weight

/-- Definitional unfolding of `commSeqWeight`. -/
theorem commSeqWeight_def {α : Type u} (Γ : Multiset (CommFLFormula α)) (A : CommFLFormula α) :
    commSeqWeight Γ A = (Γ.map CommFLFormula.weight).sum + A.weight := rfl

private theorem commSeqWeight_pos {α : Type u} (Γ : Multiset (CommFLFormula α))
    (A : CommFLFormula α) : 0 < commSeqWeight Γ A :=
  Nat.add_pos_right _ A.weight_pos

/-- Finite set of all syntactic subformulas occurring in a commutative sequent `Γ ⊢ A`. -/
@[expose] def commSeqSubformulas {α : Type u} [DecidableEq α]
    (Γ : Multiset (CommFLFormula α)) (A : CommFLFormula α) : Finset (CommFLFormula α) :=
  Γ.toFinset.biUnion CommFLFormula.subformulas ∪ A.subformulas

/-- Definitional unfolding of `commSeqSubformulas`. -/
theorem commSeqSubformulas_def {α : Type u} [DecidableEq α]
    (Γ : Multiset (CommFLFormula α)) (A : CommFLFormula α) :
    commSeqSubformulas Γ A = Γ.toFinset.biUnion CommFLFormula.subformulas ∪ A.subformulas := rfl

private theorem commSeqSubformulas_subset_of_mem {α : Type u} [DecidableEq α]
    {Γ Δ : Multiset (CommFLFormula α)} {A B : CommFLFormula α}
    (hΓ : ∀ X ∈ Γ, X ∈ commSeqSubformulas Δ B) (hA : A ∈ commSeqSubformulas Δ B) :
    commSeqSubformulas Γ A ⊆ commSeqSubformulas Δ B := by
  intro X hX
  have hsub : ∀ Y ∈ commSeqSubformulas Δ B, Y.subformulas ⊆ commSeqSubformulas Δ B := by
    intro Y hY
    rcases Finset.mem_union.mp hY with h1 | h2
    · rcases Finset.mem_biUnion.mp h1 with ⟨Z, hZ, hYZ⟩
      exact (CommFLFormula.subformulas_subset_of_mem hYZ).trans
        (Finset.subset_union_left.trans' (Finset.subset_biUnion_of_mem _ hZ))
    · exact (CommFLFormula.subformulas_subset_of_mem h2).trans Finset.subset_union_right
  rcases Finset.mem_union.mp hX with h1 | h2
  · rcases Finset.mem_biUnion.mp h1 with ⟨Y, hY, hXY⟩
    exact hsub Y (hΓ Y (Multiset.mem_toFinset.mp hY)) hXY
  · exact hsub A hA h2

/-! ### Commutative Sequent Derivations FL_e and Left-Weakened FL_ei -/

/-- Multiset-context single-succedent Gentzen sequent derivations for contraction-free
commutative Full Lambek calculus $\mathrm{FL}_e$ (`bW = false`) and its left-weakened integral
extension $\mathrm{FL}_{ei}$ (`bW = true`, with `weakL` only and unconstrained `zero`),
parameterized by cut availability `bCut : Bool`. -/
inductive CommFLDeriv (bW bCut : Bool) {α : Type u} :
    Multiset (CommFLFormula α) → CommFLFormula α → Type u
  | ax (A : CommFLFormula α) : CommFLDeriv bW bCut {A} A
  | oneR : CommFLDeriv bW bCut 0 .one
  | oneL {Γ C} : CommFLDeriv bW bCut Γ C → CommFLDeriv bW bCut (Γ + {.one}) C
  | topR (Γ : Multiset (CommFLFormula α)) : CommFLDeriv bW bCut Γ .top
  | botL (Γ : Multiset (CommFLFormula α)) (C : CommFLFormula α) : CommFLDeriv bW bCut (Γ + {.bot}) C
  | tensorL {Γ} {A B C : CommFLFormula α} :
      CommFLDeriv bW bCut (Γ + {A} + {B}) C → CommFLDeriv bW bCut (Γ + {A.tensor B}) C
  | tensorR {Γ₁ Γ₂} {A B : CommFLFormula α} :
      CommFLDeriv bW bCut Γ₁ A → CommFLDeriv bW bCut Γ₂ B →
        CommFLDeriv bW bCut (Γ₁ + Γ₂) (A.tensor B)
  | lolliL {Γ₁ Γ₂} {A B C : CommFLFormula α} : CommFLDeriv bW bCut Γ₁ A →
      CommFLDeriv bW bCut (Γ₂ + {B}) C → CommFLDeriv bW bCut (Γ₁ + Γ₂ + {A.lolli B}) C
  | lolliR {Γ} {A B : CommFLFormula α} :
      CommFLDeriv bW bCut (Γ + {A}) B → CommFLDeriv bW bCut Γ (A.lolli B)
  | withL₁ {Γ} {A B C : CommFLFormula α} :
      CommFLDeriv bW bCut (Γ + {A}) C → CommFLDeriv bW bCut (Γ + {A.«with» B}) C
  | withL₂ {Γ} {A B C : CommFLFormula α} :
      CommFLDeriv bW bCut (Γ + {B}) C → CommFLDeriv bW bCut (Γ + {A.«with» B}) C
  | withR {Γ} {A B : CommFLFormula α} :
      CommFLDeriv bW bCut Γ A → CommFLDeriv bW bCut Γ B → CommFLDeriv bW bCut Γ (A.«with» B)
  | plusL {Γ} {A B C : CommFLFormula α} : CommFLDeriv bW bCut (Γ + {A}) C →
      CommFLDeriv bW bCut (Γ + {B}) C → CommFLDeriv bW bCut (Γ + {A.plus B}) C
  | plusR₁ {Γ} {A B : CommFLFormula α} : CommFLDeriv bW bCut Γ A → CommFLDeriv bW bCut Γ (A.plus B)
  | plusR₂ {Γ} {A B : CommFLFormula α} : CommFLDeriv bW bCut Γ B → CommFLDeriv bW bCut Γ (A.plus B)
  | weakL {Γ} {A C : CommFLFormula α} (hw : bW = true) :
      CommFLDeriv bW bCut Γ C → CommFLDeriv bW bCut (Γ + {A}) C
  | cut {Γ₁ Γ₂} {A C : CommFLFormula α} (hcut : bCut = true) :
      CommFLDeriv bW bCut Γ₁ A → CommFLDeriv bW bCut (Γ₂ + {A}) C → CommFLDeriv bW bCut (Γ₁ + Γ₂) C

namespace CommFLDeriv

private def height {bW bCut : Bool} {α : Type u} :
    ∀ {Γ : Multiset (CommFLFormula α)} {A : CommFLFormula α}, CommFLDeriv bW bCut Γ A → ℕ
  | _, _, .ax _ | _, _, .oneR | _, _, .topR _ | _, _, .botL _ _ => 1
  | _, _, .oneL d | _, _, .tensorL d | _, _, .lolliR d | _, _, .withL₁ d
  | _, _, .withL₂ d | _, _, .plusR₁ d | _, _, .plusR₂ d | _, _, .weakL _ d => d.height + 1
  | _, _, .tensorR d₁ d₂ | _, _, .lolliL d₁ d₂ | _, _, .withR d₁ d₂
  | _, _, .plusL d₁ d₂ | _, _, .cut _ d₁ d₂ => max d₁.height d₂.height + 1

/-- Embed a cut-free `CommFLDeriv` into one with cuts enabled. -/
def embedCut {bW : Bool} {α : Type u} :
    ∀ {Γ : Multiset (CommFLFormula α)} {A : CommFLFormula α},
      CommFLDeriv bW false Γ A → CommFLDeriv bW true Γ A
  | _, _, .ax A => .ax A
  | _, _, .oneR => .oneR
  | _, _, .oneL d => .oneL d.embedCut
  | _, _, .topR Γ => .topR Γ
  | _, _, .botL Γ C => .botL Γ C
  | _, _, .tensorL d => .tensorL d.embedCut
  | _, _, .tensorR d₁ d₂ => .tensorR d₁.embedCut d₂.embedCut
  | _, _, .lolliL d₁ d₂ => .lolliL d₁.embedCut d₂.embedCut
  | _, _, .lolliR d => .lolliR d.embedCut
  | _, _, .withL₁ d => .withL₁ d.embedCut
  | _, _, .withL₂ d => .withL₂ d.embedCut
  | _, _, .withR d₁ d₂ => .withR d₁.embedCut d₂.embedCut
  | _, _, .plusL d₁ d₂ => .plusL d₁.embedCut d₂.embedCut
  | _, _, .plusR₁ d => .plusR₁ d.embedCut
  | _, _, .plusR₂ d => .plusR₂ d.embedCut
  | _, _, .weakL hw d => .weakL hw d.embedCut

/-- Embed an $\mathrm{FL}_e$ derivation into the left-weakened calculus $\mathrm{FL}_{ei}$
(`bW = true`). -/
def monoWeak {bCut : Bool} {α : Type u} :
    ∀ {Γ : Multiset (CommFLFormula α)} {A : CommFLFormula α},
      CommFLDeriv false bCut Γ A → CommFLDeriv true bCut Γ A
  | _, _, .ax A => .ax A
  | _, _, .oneR => .oneR
  | _, _, .oneL d => .oneL d.monoWeak
  | _, _, .topR Γ => .topR Γ
  | _, _, .botL Γ C => .botL Γ C
  | _, _, .tensorL d => .tensorL d.monoWeak
  | _, _, .tensorR d₁ d₂ => .tensorR d₁.monoWeak d₂.monoWeak
  | _, _, .lolliL d₁ d₂ => .lolliL d₁.monoWeak d₂.monoWeak
  | _, _, .lolliR d => .lolliR d.monoWeak
  | _, _, .withL₁ d => .withL₁ d.monoWeak
  | _, _, .withL₂ d => .withL₂ d.monoWeak
  | _, _, .withR d₁ d₂ => .withR d₁.monoWeak d₂.monoWeak
  | _, _, .plusL d₁ d₂ => .plusL d₁.monoWeak d₂.monoWeak
  | _, _, .plusR₁ d => .plusR₁ d.monoWeak
  | _, _, .plusR₂ d => .plusR₂ d.monoWeak
  | _, _, .weakL hw _ => False.elim (Bool.noConfusion hw)
  | _, _, .cut hcut d₁ d₂ => .cut hcut d₁.monoWeak d₂.monoWeak

/-- Predicate asserting that every formula appearing anywhere in `d` belongs to `S`. -/
@[expose] def AllFormulasIn {bW bCut : Bool} {α : Type u} [DecidableEq α]
    (S : Finset (CommFLFormula α)) :
    ∀ {Γ : Multiset (CommFLFormula α)} {A : CommFLFormula α}, CommFLDeriv bW bCut Γ A → Prop
  | Γ, A, d =>
    match d with
    | .ax _ | .oneR | .topR _ | .botL _ _ => (∀ X ∈ Γ, X ∈ S) ∧ A ∈ S
    | .oneL d | .tensorL d | .lolliR d | .withL₁ d
    | .withL₂ d | .plusR₁ d | .plusR₂ d | .weakL _ d =>
        ((∀ X ∈ Γ, X ∈ S) ∧ A ∈ S) ∧ d.AllFormulasIn S
    | .tensorR d₁ d₂ | .lolliL d₁ d₂ | .withR d₁ d₂ | .plusL d₁ d₂ | .cut _ d₁ d₂ =>
        ((∀ X ∈ Γ, X ∈ S) ∧ A ∈ S) ∧ d₁.AllFormulasIn S ∧ d₂.AllFormulasIn S

/-- Monotonicity of `CommFLDeriv.AllFormulasIn` with respect to finite-set inclusion. -/
theorem allFormulasIn_mono {bW bCut : Bool} {α : Type u} [DecidableEq α]
    {S₁ S₂ : Finset (CommFLFormula α)} (hS : S₁ ⊆ S₂) :
    ∀ {Γ : Multiset (CommFLFormula α)} {A : CommFLFormula α} {d : CommFLDeriv bW bCut Γ A},
      d.AllFormulasIn S₁ → d.AllFormulasIn S₂ := by
  intro Γ A d h
  induction d with
  | ax _ | oneR | topR _ | botL _ _ => exact ⟨fun X hX => hS (h.1 X hX), hS h.2⟩
  | oneL _ ih | tensorL _ ih | lolliR _ ih | withL₁ _ ih
  | withL₂ _ ih | plusR₁ _ ih | plusR₂ _ ih | weakL _ _ ih =>
      exact ⟨⟨fun X hX => hS (h.1.1 X hX), hS h.1.2⟩, ih h.2⟩
  | tensorR _ _ ih₁ ih₂ | lolliL _ _ ih₁ ih₂ | withR _ _ ih₁ ih₂
  | plusL _ _ ih₁ ih₂ | cut _ _ _ ih₁ ih₂ =>
      exact ⟨⟨fun X hX => hS (h.1.1 X hX), hS h.1.2⟩, ih₁ h.2.1, ih₂ h.2.2⟩

end CommFLDeriv

private def commCastCtx {bW bCut : Bool} {α : Type u}
    {Γ₁ Γ₂ : Multiset (CommFLFormula α)} {A : CommFLFormula α}
    (h : Γ₁ = Γ₂) (d : CommFLDeriv bW bCut Γ₁ A) : CommFLDeriv bW bCut Γ₂ A :=
  h ▸ d

/-- Provability predicate for commutative $\mathrm{FL}_e$ (`bW = false`) and its left-weakened
integral extension $\mathrm{FL}_{ei}$ (`bW = true`). -/
@[expose] def CommFLDerivable (bW bCut : Bool) {α : Type u}
    (Γ : Multiset (CommFLFormula α)) (A : CommFLFormula α) : Prop :=
  Nonempty (CommFLDeriv bW bCut Γ A)

/-- Definitional unfolding of `CommFLDerivable`. -/
theorem commFLDerivable_def (bW bCut : Bool) {α : Type u}
    (Γ : Multiset (CommFLFormula α)) (A : CommFLFormula α) :
    CommFLDerivable bW bCut Γ A ↔ Nonempty (CommFLDeriv bW bCut Γ A) := Iff.rfl

/-- Cut-enabled derivability in $\mathrm{FL}_e$. -/
abbrev FLeDerivable {α : Type u} (Γ : Multiset (CommFLFormula α)) (A : CommFLFormula α) : Prop :=
  CommFLDerivable false true Γ A

/-- Cut-enabled derivability in the left-weakened integral calculus $\mathrm{FL}_{ei}$
(`bW = true`, left weakening without `zeroL`). -/
abbrev FLewDerivable {α : Type u} (Γ : Multiset (CommFLFormula α)) (A : CommFLFormula α) : Prop :=
  CommFLDerivable true true Γ A

/-- Every $\mathrm{FL}_e$-derivable sequent is derivable in the left-weakened integral calculus
$\mathrm{FL}_{ei}$ (`FLewDerivable`). -/
theorem fle_to_flew {α : Type u} {Γ : Multiset (CommFLFormula α)} {A : CommFLFormula α}
    (h : FLeDerivable Γ A) : FLewDerivable Γ A :=
  let ⟨d⟩ := h
  ⟨d.monoWeak⟩

/-! ### Cut-Free Subformula Property -/

/-- Subformula property for cut-free derivations in $\mathrm{FL}_e$ and left-weakened
$\mathrm{FL}_{ei}$. -/
theorem commFL_subformulaProperty {bW : Bool} {α : Type u} [DecidableEq α] :
    ∀ {Γ : Multiset (CommFLFormula α)} {A : CommFLFormula α} (d : CommFLDeriv bW false Γ A),
      d.AllFormulasIn (commSeqSubformulas Γ A) := by
  have hctx : ∀ {Γ' : Multiset (CommFLFormula α)} {A' X Y}, X ∈ Γ' → Y ∈ X.subformulas →
      Y ∈ commSeqSubformulas Γ' A' := fun hX hY =>
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, Multiset.mem_toFinset.mpr hX, hY⟩)
  have hbase : ∀ {Γ' : Multiset (CommFLFormula α)} {A'},
      (∀ X ∈ Γ', X ∈ commSeqSubformulas Γ' A') ∧ A' ∈ commSeqSubformulas Γ' A' :=
    fun {_ _} => ⟨fun _ h => hctx h (CommFLFormula.self_mem_subformulas _),
      Finset.mem_union_right _ (CommFLFormula.self_mem_subformulas _)⟩
  have step : ∀ {Δ' Ξ : Multiset (CommFLFormula α)} {A' Y},
      (∀ Z ∈ Δ', Z ∈ commSeqSubformulas Ξ A') → Y ∈ commSeqSubformulas Ξ A' →
      ∀ Z ∈ Δ' + {Y}, Z ∈ commSeqSubformulas Ξ A' := fun h1 h2 Z hZ => by
    rcases Multiset.mem_add.mp hZ with h | h
    · exact h1 _ h
    · rwa [Multiset.mem_singleton.mp h]
  have lift : ∀ {Γ₁ Γ₂ : Multiset (CommFLFormula α)} {A₁ A₂} {e : CommFLDeriv bW false Γ₁ A₁},
      (∀ X ∈ Γ₁, X ∈ commSeqSubformulas Γ₂ A₂) → A₁ ∈ commSeqSubformulas Γ₂ A₂ →
      e.AllFormulasIn (commSeqSubformulas Γ₁ A₁) → e.AllFormulasIn (commSeqSubformulas Γ₂ A₂) :=
    fun h1 h2 he => CommFLDeriv.allFormulasIn_mono (commSeqSubformulas_subset_of_mem h1 h2) he
  let rec go {Γ : Multiset (CommFLFormula α)} {A : CommFLFormula α}
      (d : CommFLDeriv bW false Γ A) : d.AllFormulasIn (commSeqSubformulas Γ A) :=
    match d with
    | .ax _ | .oneR | .topR _ | .botL _ _ => hbase
    | .oneL d' | .weakL _ d' =>
        ⟨hbase, lift (fun _ h => hbase.1 _ (by simp [h])) hbase.2 (go d')⟩
    | .tensorL (A := P) (B := Q) d' =>
        ⟨hbase, lift (step (step (fun _ h => hbase.1 _ (by simp [h]))
          (hctx (X := P.tensor Q) (by simp) (by simp)))
          (hctx (X := P.tensor Q) (by simp) (by simp))) hbase.2 (go d')⟩
    | .tensorR d₁ d₂ =>
        ⟨hbase,
          lift (fun _ h => hbase.1 _ (by simp [h])) (Finset.mem_union_right _ (by simp)) (go d₁),
          lift (fun _ h => hbase.1 _ (by simp [h])) (Finset.mem_union_right _ (by simp)) (go d₂)⟩
    | .lolliL (A := P) (B := Q) d₁ d₂ =>
        ⟨hbase,
          lift (fun _ h => hbase.1 _ (by simp [h]))
            (hctx (X := P.lolli Q) (by simp) (by simp)) (go d₁),
          lift (step (fun _ h => hbase.1 _ (by simp [h]))
            (hctx (X := P.lolli Q) (by simp) (by simp))) hbase.2 (go d₂)⟩
    | .lolliR d' =>
        ⟨hbase, lift (step hbase.1 (Finset.mem_union_right _ (by simp)))
          (Finset.mem_union_right _ (by simp)) (go d')⟩
    | .withL₁ (A := P) (B := Q) d' | .withL₂ (A := P) (B := Q) d' =>
        ⟨hbase, lift (step (fun _ h => hbase.1 _ (by simp [h]))
          (hctx (X := P.«with» Q) (by simp) (by simp))) hbase.2 (go d')⟩
    | .withR d₁ d₂ =>
        ⟨hbase, lift hbase.1 (Finset.mem_union_right _ (by simp)) (go d₁),
          lift hbase.1 (Finset.mem_union_right _ (by simp)) (go d₂)⟩
    | .plusL (A := P) (B := Q) d₁ d₂ =>
        ⟨hbase,
          lift (step (fun _ h => hbase.1 _ (by simp [h]))
            (hctx (X := P.plus Q) (by simp) (by simp))) hbase.2 (go d₁),
          lift (step (fun _ h => hbase.1 _ (by simp [h]))
            (hctx (X := P.plus Q) (by simp) (by simp))) hbase.2 (go d₂)⟩
    | .plusR₁ d' | .plusR₂ d' =>
        ⟨hbase, lift hbase.1 (Finset.mem_union_right _ (by simp)) (go d')⟩
  intro Γ A d; exact go d

/-! ### Gentzen Syntactic Cut-Elimination -/

private theorem weakL_multiset {bW bCut : Bool} {α : Type u} (hw : bW = true) :
    ∀ Δ : Multiset (CommFLFormula α), ∀ {Γ : Multiset (CommFLFormula α)} {C : CommFLFormula α},
      CommFLDeriv bW bCut Γ C → Nonempty (CommFLDeriv bW bCut (Δ + Γ) C) := by
  intro Δ
  induction Δ using Multiset.induction with
  | empty => intro Γ C d; exact ⟨by simpa using d⟩
  | @cons X Δ ih =>
      intro Γ C d; obtain ⟨r⟩ := ih d
      exact ⟨commCastCtx (by rw [← Multiset.singleton_add]; ac_rfl) (CommFLDeriv.weakL hw r)⟩

private theorem commCutAdm {bW : Bool} {α : Type u}
    (w h : ℕ) {Δ Γ Γ₂ : Multiset (CommFLFormula α)} {A C : CommFLFormula α}
    (d₁ : CommFLDeriv bW false Δ A) (d₂ : CommFLDeriv bW false Γ C)
    (hΓ : Γ = Γ₂ + {A}) (hw : A.weight ≤ w) (hh : d₁.height + d₂.height ≤ h) :
    Nonempty (CommFLDeriv bW false (Δ + Γ₂) C) := by
  have goRight : ∀ {Δ₀ : Multiset (CommFLFormula α)} {A₀ : CommFLFormula α}
      (d₁₀ : CommFLDeriv bW false Δ₀ A₀),
      Γ = Γ₂ + {A₀} → A₀.weight ≤ w → d₁₀.height + d₂.height ≤ h →
      A₀ ≠ .bot → (A₀ = .one → Δ₀ = 0) →
      (∀ {P Q}, A₀ = P.tensor Q →
        ∃ Δ₁ Δ₂, Nonempty (CommFLDeriv bW false Δ₁ P) ∧
          Nonempty (CommFLDeriv bW false Δ₂ Q) ∧ Δ₀ = Δ₁ + Δ₂) →
      (∀ {P Q}, A₀ = P.lolli Q → Nonempty (CommFLDeriv bW false (Δ₀ + {P}) Q)) →
      (∀ {P Q}, A₀ = P.«with» Q →
        Nonempty (CommFLDeriv bW false Δ₀ P) ∧ Nonempty (CommFLDeriv bW false Δ₀ Q)) →
      (∀ {P Q}, A₀ = P.plus Q →
        Nonempty (CommFLDeriv bW false Δ₀ P) ∨ Nonempty (CommFLDeriv bW false Δ₀ Q)) →
      Nonempty (CommFLDeriv bW false (Δ₀ + Γ₂) C) := by
    intro Δ₀ A₀ d₁₀ hΓ₀ hw₀ hh₀ hBot hOne hTensor hLolli hWith hPlus
    match d₂ with
    | .ax C =>
        obtain ⟨rfl, hCA⟩ := multiset_singleton_eq_add_singleton hΓ₀
        subst hCA; simpa using (⟨d₁₀⟩ : Nonempty _)
    | .oneR => exact False.elim (multiset_zero_ne_add_singleton hΓ₀)
    | .topR _ => exact ⟨.topR _⟩
    | .botL _ C =>
        rcases multiset_add_singleton_eq_add_singleton hΓ₀ with ⟨hEq, _⟩ | ⟨Γ₂', rfl, _⟩
        · exact absurd hEq.symm hBot
        · exact ⟨commCastCtx (by ac_rfl) (CommFLDeriv.botL (Δ₀ + Γ₂') C)⟩
    | .oneL d₂' =>
        rcases multiset_add_singleton_eq_add_singleton hΓ₀ with ⟨hEq, hL⟩ | ⟨Γ₂', rfl, rfl⟩
        · obtain rfl := hOne hEq.symm; rw [← hL]; simpa using (⟨d₂'⟩ : Nonempty _)
        · obtain ⟨r⟩ := commCutAdm w (h - 1) d₁₀ d₂' rfl hw₀
            (by simp [CommFLDeriv.height] at hh₀; omega)
          exact ⟨commCastCtx (by ac_rfl) (CommFLDeriv.oneL r)⟩
    | .tensorL (A := P) (B := Q) d₂' =>
        rcases multiset_add_singleton_eq_add_singleton hΓ₀ with ⟨hEq, hL⟩ | ⟨Γ₂', rfl, rfl⟩
        · obtain ⟨Δ₁, Δ₂, ⟨d₁a⟩, ⟨d₁b⟩, rfl⟩ := hTensor hEq.symm
          have : P.weight < A₀.weight := by rw [← hEq]; simp; omega
          have : Q.weight < A₀.weight := by rw [← hEq]; simp; omega
          obtain ⟨r1⟩ := commCutAdm Q.weight (d₁b.height + d₂'.height) d₁b d₂'
            (Γ₂ := Γ₂ + {P}) (by rw [← hL]) le_rfl le_rfl
          obtain ⟨r2⟩ := commCutAdm P.weight (d₁a.height + r1.height) d₁a r1
            (Γ₂ := Δ₂ + Γ₂) (by ac_rfl) le_rfl le_rfl
          exact ⟨commCastCtx (by ac_rfl) r2⟩
        · obtain ⟨r⟩ := commCutAdm w (h - 1) d₁₀ d₂' (Γ₂ := Γ₂' + {P} + {Q}) (by ac_rfl) hw₀
            (by simp [CommFLDeriv.height] at hh₀; omega)
          exact ⟨commCastCtx (by ac_rfl)
            (CommFLDeriv.tensorL (commCastCtx (by ac_rfl) r :
              CommFLDeriv bW false ((Δ₀ + Γ₂') + {P} + {Q}) C))⟩
    | .tensorR d₂a d₂b =>
        rcases multiset_add_eq_add_singleton hΓ₀ with ⟨L₁', rfl, rfl⟩ | ⟨L₂', rfl, rfl⟩
        · obtain ⟨r⟩ := commCutAdm w (h - 1) d₁₀ d₂a rfl hw₀
            (by simp [CommFLDeriv.height] at hh₀; omega)
          exact ⟨commCastCtx (by ac_rfl) (r.tensorR d₂b)⟩
        · obtain ⟨r⟩ := commCutAdm w (h - 1) d₁₀ d₂b rfl hw₀
            (by simp [CommFLDeriv.height] at hh₀; omega)
          exact ⟨commCastCtx (by ac_rfl) (d₂a.tensorR r)⟩
    | .lolliL (Γ₂ := L₂) (A := P) (B := Q) d₂a d₂b =>
        rcases multiset_add_singleton_eq_add_singleton hΓ₀ with ⟨hEq, hL⟩ | ⟨Γ₂', rfl, hL⟩
        · obtain ⟨d₁'⟩ := hLolli hEq.symm
          have : P.weight < A₀.weight := by rw [← hEq]; simp; omega
          have : Q.weight < A₀.weight := by rw [← hEq]; simp; omega
          obtain ⟨r1⟩ := commCutAdm P.weight (d₂a.height + d₁'.height) d₂a d₁'
            (Γ₂ := Δ₀) rfl le_rfl le_rfl
          obtain ⟨r2⟩ := commCutAdm Q.weight (r1.height + d₂b.height) r1 d₂b
            (Γ₂ := L₂) rfl le_rfl le_rfl
          exact ⟨commCastCtx (by rw [← hL]; ac_rfl) r2⟩
        · rcases multiset_add_eq_add_singleton hL with ⟨L₁', rfl, hΓ₂'⟩ | ⟨L₂', rfl, hΓ₂'⟩
          · obtain ⟨r⟩ := commCutAdm w (h - 1) d₁₀ d₂a rfl hw₀
              (by simp [CommFLDeriv.height] at hh₀; omega)
            exact ⟨commCastCtx (by rw [hΓ₂']; ac_rfl) (CommFLDeriv.lolliL r d₂b)⟩
          · obtain ⟨r⟩ := commCutAdm w (h - 1) d₁₀ d₂b (Γ₂ := L₂' + {Q}) (by ac_rfl) hw₀
              (by simp [CommFLDeriv.height] at hh₀; omega)
            exact ⟨commCastCtx (by rw [hΓ₂']; ac_rfl)
              (CommFLDeriv.lolliL d₂a (commCastCtx (by ac_rfl) r :
                CommFLDeriv bW false ((Δ₀ + L₂') + {Q}) C))⟩
    | .lolliR (A := P) d₂' =>
        obtain ⟨r⟩ := commCutAdm w (h - 1) d₁₀ d₂' (Γ₂ := Γ₂ + {P}) (by rw [hΓ₀]; ac_rfl) hw₀
          (by simp [CommFLDeriv.height] at hh₀; omega)
        exact ⟨CommFLDeriv.lolliR (commCastCtx (by ac_rfl) r)⟩
    | .withL₁ (A := P) (B := Q) d₂' =>
        rcases multiset_add_singleton_eq_add_singleton hΓ₀ with ⟨hEq, hL⟩ | ⟨Γ₂', rfl, rfl⟩
        · obtain ⟨⟨d₁a⟩, _⟩ := hWith hEq.symm
          have : P.weight < A₀.weight := by rw [← hEq]; simp; omega
          rw [← hL]; exact commCutAdm P.weight (d₁a.height + d₂'.height) d₁a d₂' rfl le_rfl le_rfl
        · obtain ⟨r⟩ := commCutAdm w (h - 1) d₁₀ d₂' (Γ₂ := Γ₂' + {P}) (by ac_rfl) hw₀
            (by simp [CommFLDeriv.height] at hh₀; omega)
          exact ⟨commCastCtx (by ac_rfl) (CommFLDeriv.withL₁ (B := Q)
            (commCastCtx (by ac_rfl) r : CommFLDeriv bW false ((Δ₀ + Γ₂') + {P}) C))⟩
    | .withL₂ (A := P) (B := Q) d₂' =>
        rcases multiset_add_singleton_eq_add_singleton hΓ₀ with ⟨hEq, hL⟩ | ⟨Γ₂', rfl, rfl⟩
        · obtain ⟨_, ⟨d₁b⟩⟩ := hWith hEq.symm
          have : Q.weight < A₀.weight := by rw [← hEq]; simp; omega
          rw [← hL]; exact commCutAdm Q.weight (d₁b.height + d₂'.height) d₁b d₂' rfl le_rfl le_rfl
        · obtain ⟨r⟩ := commCutAdm w (h - 1) d₁₀ d₂' (Γ₂ := Γ₂' + {Q}) (by ac_rfl) hw₀
            (by simp [CommFLDeriv.height] at hh₀; omega)
          exact ⟨commCastCtx (by ac_rfl) (CommFLDeriv.withL₂ (A := P)
            (commCastCtx (by ac_rfl) r : CommFLDeriv bW false ((Δ₀ + Γ₂') + {Q}) C))⟩
    | .withR d₂a d₂b =>
        obtain ⟨ra⟩ := commCutAdm w (h - 1) d₁₀ d₂a hΓ₀ hw₀
          (by simp [CommFLDeriv.height] at hh₀; omega)
        obtain ⟨rb⟩ := commCutAdm w (h - 1) d₁₀ d₂b hΓ₀ hw₀
          (by simp [CommFLDeriv.height] at hh₀; omega)
        exact ⟨ra.withR rb⟩
    | .plusL (A := P) (B := Q) d₂a d₂b =>
        rcases multiset_add_singleton_eq_add_singleton hΓ₀ with ⟨hEq, hL⟩ | ⟨Γ₂', rfl, rfl⟩
        · rcases hPlus hEq.symm with hL' | hR'
          · obtain ⟨d₁'⟩ := hL'
            have : P.weight < A₀.weight := by rw [← hEq]; simp; omega
            rw [← hL]
            exact commCutAdm P.weight (d₁'.height + d₂a.height) d₁' d₂a rfl le_rfl le_rfl
          · obtain ⟨d₁'⟩ := hR'
            have : Q.weight < A₀.weight := by rw [← hEq]; simp; omega
            rw [← hL]
            exact commCutAdm Q.weight (d₁'.height + d₂b.height) d₁' d₂b rfl le_rfl le_rfl
        · obtain ⟨ra⟩ := commCutAdm w (h - 1) d₁₀ d₂a (Γ₂ := Γ₂' + {P}) (by ac_rfl) hw₀
            (by simp [CommFLDeriv.height] at hh₀; omega)
          obtain ⟨rb⟩ := commCutAdm w (h - 1) d₁₀ d₂b (Γ₂ := Γ₂' + {Q}) (by ac_rfl) hw₀
            (by simp [CommFLDeriv.height] at hh₀; omega)
          exact ⟨commCastCtx (by ac_rfl) (CommFLDeriv.plusL
            (commCastCtx (by ac_rfl) ra : CommFLDeriv bW false ((Δ₀ + Γ₂') + {P}) C)
            (commCastCtx (by ac_rfl) rb : CommFLDeriv bW false ((Δ₀ + Γ₂') + {Q}) C))⟩
    | .plusR₁ d₂' =>
        obtain ⟨r⟩ := commCutAdm w (h - 1) d₁₀ d₂' hΓ₀ hw₀
          (by simp [CommFLDeriv.height] at hh₀; omega)
        exact ⟨r.plusR₁⟩
    | .plusR₂ d₂' =>
        obtain ⟨r⟩ := commCutAdm w (h - 1) d₁₀ d₂' hΓ₀ hw₀
          (by simp [CommFLDeriv.height] at hh₀; omega)
        exact ⟨r.plusR₂⟩
    | .weakL hwW d₂' =>
        rcases multiset_add_singleton_eq_add_singleton hΓ₀ with ⟨_, hL⟩ | ⟨Γ₂', rfl, rfl⟩
        · rw [← hL]; exact weakL_multiset hwW Δ₀ d₂'
        · obtain ⟨r⟩ := commCutAdm w (h - 1) d₁₀ d₂' rfl hw₀
            (by simp [CommFLDeriv.height] at hh₀; omega)
          exact ⟨commCastCtx (by ac_rfl) (CommFLDeriv.weakL hwW r)⟩
  match d₁ with
  | .ax _ => exact ⟨commCastCtx (by rw [hΓ, add_comm]) d₂⟩
  | .oneL d₁' =>
      obtain ⟨r⟩ := commCutAdm w (h - 1) d₁' d₂ hΓ hw (by simp [CommFLDeriv.height] at hh; omega)
      exact ⟨commCastCtx (by ac_rfl) (CommFLDeriv.oneL r)⟩
  | .botL Ξ _ => exact ⟨commCastCtx (by ac_rfl) (CommFLDeriv.botL (Ξ + Γ₂) C)⟩
  | .tensorL (Γ := Ξ) (A := P) (B := Q) d₁' =>
      obtain ⟨r⟩ := commCutAdm w (h - 1) d₁' d₂ hΓ hw (by simp [CommFLDeriv.height] at hh; omega)
      exact ⟨commCastCtx (by ac_rfl) (CommFLDeriv.tensorL (commCastCtx (by ac_rfl) r :
        CommFLDeriv bW false ((Ξ + Γ₂) + {P} + {Q}) C))⟩
  | .lolliL (Γ₂ := Ξ₂) (A := P) (B := Q) d₁a d₁b =>
      obtain ⟨r⟩ := commCutAdm w (h - 1) d₁b d₂ hΓ hw (by simp [CommFLDeriv.height] at hh; omega)
      exact ⟨commCastCtx (by ac_rfl) (CommFLDeriv.lolliL d₁a
        (commCastCtx (by ac_rfl) r : CommFLDeriv bW false ((Ξ₂ + Γ₂) + {Q}) C))⟩
  | .withL₁ (Γ := Ξ) (A := P) (B := Q) d₁' =>
      obtain ⟨r⟩ := commCutAdm w (h - 1) d₁' d₂ hΓ hw (by simp [CommFLDeriv.height] at hh; omega)
      exact ⟨commCastCtx (by ac_rfl) (CommFLDeriv.withL₁ (B := Q)
        (commCastCtx (by ac_rfl) r : CommFLDeriv bW false ((Ξ + Γ₂) + {P}) C))⟩
  | .withL₂ (Γ := Ξ) (A := P) (B := Q) d₁' =>
      obtain ⟨r⟩ := commCutAdm w (h - 1) d₁' d₂ hΓ hw (by simp [CommFLDeriv.height] at hh; omega)
      exact ⟨commCastCtx (by ac_rfl) (CommFLDeriv.withL₂ (A := P)
        (commCastCtx (by ac_rfl) r : CommFLDeriv bW false ((Ξ + Γ₂) + {Q}) C))⟩
  | .plusL (Γ := Ξ) (A := P) (B := Q) d₁a d₁b =>
      obtain ⟨ra⟩ := commCutAdm w (h - 1) d₁a d₂ hΓ hw (by simp [CommFLDeriv.height] at hh; omega)
      obtain ⟨rb⟩ := commCutAdm w (h - 1) d₁b d₂ hΓ hw (by simp [CommFLDeriv.height] at hh; omega)
      exact ⟨commCastCtx (by ac_rfl) (CommFLDeriv.plusL
        (commCastCtx (by ac_rfl) ra : CommFLDeriv bW false ((Ξ + Γ₂) + {P}) C)
        (commCastCtx (by ac_rfl) rb : CommFLDeriv bW false ((Ξ + Γ₂) + {Q}) C))⟩
  | .weakL hwW d₁' =>
      obtain ⟨r⟩ := commCutAdm w (h - 1) d₁' d₂ hΓ hw (by simp [CommFLDeriv.height] at hh; omega)
      exact ⟨commCastCtx (by ac_rfl) (CommFLDeriv.weakL hwW r)⟩
  | .oneR =>
    exact goRight .oneR hΓ hw hh (by simp) (fun _ => rfl) (by rintro _ _ h; cases h)
      (by rintro _ _ h; cases h) (by rintro _ _ h; cases h) (by rintro _ _ h; cases h)
  | .topR Ξ =>
    exact goRight (.topR Ξ) hΓ hw hh (by simp) (by intro h; cases h) (by rintro _ _ h; cases h)
      (by rintro _ _ h; cases h) (by rintro _ _ h; cases h) (by rintro _ _ h; cases h)
  | .tensorR d₁a d₁b =>
    exact goRight (d₁a.tensorR d₁b) hΓ hw hh (by simp) (by intro h; cases h)
      (by rintro P Q h; cases h; exact ⟨_, _, ⟨d₁a⟩, ⟨d₁b⟩, rfl⟩)
      (by rintro _ _ h; cases h) (by rintro _ _ h; cases h) (by rintro _ _ h; cases h)
  | .lolliR d₁' =>
    exact goRight d₁'.lolliR hΓ hw hh (by simp) (by intro h; cases h)
      (by rintro _ _ h; cases h) (by rintro P Q h; cases h; exact ⟨d₁'⟩)
      (by rintro _ _ h; cases h) (by rintro _ _ h; cases h)
  | .withR d₁a d₁b =>
    exact goRight (d₁a.withR d₁b) hΓ hw hh (by simp) (by intro h; cases h)
      (by rintro _ _ h; cases h) (by rintro _ _ h; cases h)
      (by rintro P Q h; cases h; exact ⟨⟨d₁a⟩, ⟨d₁b⟩⟩) (by rintro _ _ h; cases h)
  | .plusR₁ d₁' =>
    exact goRight d₁'.plusR₁ hΓ hw hh (by simp) (by intro h; cases h) (by rintro _ _ h; cases h)
      (by rintro _ _ h; cases h) (by rintro _ _ h; cases h)
      (by rintro P Q h; cases h; exact .inl ⟨d₁'⟩)
  | .plusR₂ d₁' =>
    exact goRight d₁'.plusR₂ hΓ hw hh (by simp) (by intro h; cases h) (by rintro _ _ h; cases h)
      (by rintro _ _ h; cases h) (by rintro _ _ h; cases h)
      (by rintro P Q h; cases h; exact .inr ⟨d₁'⟩)
termination_by (w, h)
decreasing_by
  all_goals first | omega | (simp only [CommFLDeriv.height] at hh₀; omega) |
    (simp only [CommFLDeriv.height] at hh; omega)

/-- Gentzen syntactic cut-elimination for contraction-free $\mathrm{FL}_e$ (`bW = false`)
and left-weakened $\mathrm{FL}_{ei}$ (`bW = true`). -/
theorem commFL_cutElimination {α : Type u} (bW : Bool)
    (Γ : Multiset (CommFLFormula α)) (A : CommFLFormula α) :
    CommFLDerivable bW true Γ A ↔ CommFLDerivable bW false Γ A := by
  refine ⟨fun h => ?_, fun ⟨d⟩ => ⟨d.embedCut⟩⟩
  rcases h with ⟨d⟩
  induction d with
  | ax A => exact ⟨.ax A⟩
  | oneR => exact ⟨.oneR⟩
  | oneL _ ih => exact let ⟨e⟩ := ih; ⟨.oneL e⟩
  | topR Γ => exact ⟨.topR Γ⟩
  | botL Γ C => exact ⟨.botL Γ C⟩
  | tensorL _ ih => exact let ⟨e⟩ := ih; ⟨.tensorL e⟩
  | tensorR _ _ ih₁ ih₂ => exact let ⟨e₁⟩ := ih₁; let ⟨e₂⟩ := ih₂; ⟨.tensorR e₁ e₂⟩
  | lolliL _ _ ih₁ ih₂ => exact let ⟨e₁⟩ := ih₁; let ⟨e₂⟩ := ih₂; ⟨.lolliL e₁ e₂⟩
  | lolliR _ ih => exact let ⟨e⟩ := ih; ⟨.lolliR e⟩
  | withL₁ _ ih => exact let ⟨e⟩ := ih; ⟨.withL₁ e⟩
  | withL₂ _ ih => exact let ⟨e⟩ := ih; ⟨.withL₂ e⟩
  | withR _ _ ih₁ ih₂ => exact let ⟨e₁⟩ := ih₁; let ⟨e₂⟩ := ih₂; ⟨.withR e₁ e₂⟩
  | plusL _ _ ih₁ ih₂ => exact let ⟨e₁⟩ := ih₁; let ⟨e₂⟩ := ih₂; ⟨.plusL e₁ e₂⟩
  | plusR₁ _ ih => exact let ⟨e⟩ := ih; ⟨.plusR₁ e⟩
  | plusR₂ _ ih => exact let ⟨e⟩ := ih; ⟨.plusR₂ e⟩
  | weakL hw _ ih => exact let ⟨e⟩ := ih; ⟨.weakL hw e⟩
  | cut _ _ _ ih₁ ih₂ =>
      obtain ⟨e₁⟩ := ih₁; obtain ⟨e₂⟩ := ih₂
      exact commCutAdm _ (e₁.height + e₂.height) e₁ e₂ rfl le_rfl le_rfl

/-! ### Computable Proof-Search Decision Procedure -/

/-- Explicit computable bounded proof-search decision procedure for cut-free
$\mathrm{FL}_e$ (`bW = false`) and left-weakened $\mathrm{FL}_{ei}$ (`bW = true`). -/
def decideCommFL {α : Type u} [DecidableEq α] :
    ℕ → Bool → Multiset (CommFLFormula α) → CommFLFormula α → Bool
  | 0, _, _, _ => false
  | n + 1, bW, Γ, C =>
      (Γ == {C}) || ((Γ == 0) && (C == .one)) || (C == .top) ||
      (match C with
        | .tensor A B =>
            multisetSplitAny Γ fun Γ₁ Γ₂ =>
              decideCommFL n bW Γ₁ A && decideCommFL n bW Γ₂ B
        | .lolli A B => decideCommFL n bW (Γ + {A}) B
        | .«with» A B => decideCommFL n bW Γ A && decideCommFL n bW Γ B
        | .plus A B => decideCommFL n bW Γ A || decideCommFL n bW Γ B
        | _ => false) ||
      multisetAny Γ fun F =>
        let Γ' := Γ - {F}
        (bW && decideCommFL n bW Γ' C) ||
        (match F with
          | .bot => true
          | .one => decideCommFL n bW Γ' C
          | .tensor A B => decideCommFL n bW (Γ' + {A} + {B}) C
          | .lolli A B =>
              multisetSplitAny Γ' fun Γ₁ Γ₂ =>
                decideCommFL n bW Γ₁ A && decideCommFL n bW (Γ₂ + {B}) C
          | .«with» A B =>
              decideCommFL n bW (Γ' + {A}) C || decideCommFL n bW (Γ' + {B}) C
          | .plus A B =>
              decideCommFL n bW (Γ' + {A}) C && decideCommFL n bW (Γ' + {B}) C
          | _ => false)

private theorem decideCommFL_sound {α : Type u} [DecidableEq α] :
    ∀ {n : ℕ} {bW : Bool} {Γ : Multiset (CommFLFormula α)} {C : CommFLFormula α},
      decideCommFL n bW Γ C = true → CommFLDerivable bW false Γ C
  | 0, _, _, _, h => by simp [decideCommFL] at h
  | n + 1, bW, Γ, C, h => by
      simp only [decideCommFL, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        multisetAny_eq_true] at h
      rcases h with ((((rfl | ⟨rfl, rfl⟩) | rfl) | hr) | ⟨F, hFmem, hF⟩)
      · exact ⟨.ax C⟩
      · exact ⟨.oneR⟩
      · exact ⟨.topR Γ⟩
      · cases C with
        | tensor _ _ =>
          simp only [multisetSplitAny_eq_true, Bool.and_eq_true] at hr
          rcases hr with ⟨_, _, rfl, h1, h2⟩
          exact ⟨(decideCommFL_sound h1).some.tensorR (decideCommFL_sound h2).some⟩
        | lolli _ _ => exact let ⟨d⟩ := decideCommFL_sound hr; ⟨.lolliR d⟩
        | «with» _ _ =>
          simp only [Bool.and_eq_true] at hr
          exact ⟨(decideCommFL_sound hr.1).some.withR (decideCommFL_sound hr.2).some⟩
        | plus _ _ =>
          simp only [Bool.or_eq_true] at hr
          rcases hr with h1 | h2
          · exact let ⟨d⟩ := decideCommFL_sound h1; ⟨.plusR₁ d⟩
          · exact let ⟨d⟩ := decideCommFL_sound h2; ⟨.plusR₂ d⟩
        | _ => simp at hr
      · rw [← tsub_add_cancel_of_le (Multiset.singleton_le.mpr hFmem)]
        rcases hF with ⟨hw, hW⟩ | hL
        · exact let ⟨d⟩ := decideCommFL_sound hW; ⟨.weakL hw d⟩
        · cases F with
          | bot => exact ⟨.botL (Γ - {.bot}) C⟩
          | one => exact let ⟨d⟩ := decideCommFL_sound hL; ⟨.oneL d⟩
          | tensor _ _ => exact let ⟨d⟩ := decideCommFL_sound hL; ⟨.tensorL d⟩
          | lolli _ _ =>
            simp only [multisetSplitAny_eq_true, Bool.and_eq_true] at hL
            rcases hL with ⟨_, _, hsub, h1, h2⟩
            rw [← hsub]; exact ⟨.lolliL (decideCommFL_sound h1).some (decideCommFL_sound h2).some⟩
          | «with» _ _ =>
            simp only [Bool.or_eq_true] at hL
            rcases hL with h1 | h2
            · exact let ⟨d⟩ := decideCommFL_sound h1; ⟨.withL₁ d⟩
            · exact let ⟨d⟩ := decideCommFL_sound h2; ⟨.withL₂ d⟩
          | plus _ _ =>
            simp only [Bool.and_eq_true] at hL
            exact ⟨.plusL (decideCommFL_sound hL.1).some (decideCommFL_sound hL.2).some⟩
          | _ => simp at hL

private theorem decideCommFL_mono {α : Type u} [DecidableEq α] :
    ∀ {n m : ℕ} {bW : Bool} {Γ : Multiset (CommFLFormula α)} {C : CommFLFormula α},
      n ≤ m → decideCommFL n bW Γ C = true → decideCommFL m bW Γ C = true
  | 0, _, _, _, _, _, h => by simp [decideCommFL] at h
  | _ + 1, 0, _, _, _, hnm, _ => by omega
  | n + 1, m + 1, bW, Γ, C, hnm, h => by
      have hle : n ≤ m := Nat.le_of_succ_le_succ hnm
      simp only [decideCommFL, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        multisetAny_eq_true] at h ⊢
      rcases h with ((((h | h) | h) | h) | ⟨F, hFmem, hF⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · refine Or.inl (Or.inr ?_); cases C with
        | tensor _ _ =>
          simp only [multisetSplitAny_eq_true, Bool.and_eq_true] at h ⊢
          rcases h with ⟨Γ₁, Γ₂, hs, h1, h2⟩
          exact ⟨Γ₁, Γ₂, hs, decideCommFL_mono hle h1, decideCommFL_mono hle h2⟩
        | lolli _ _ => exact decideCommFL_mono hle h
        | «with» _ _ =>
          simp only [Bool.and_eq_true] at h ⊢
          exact ⟨decideCommFL_mono hle h.1, decideCommFL_mono hle h.2⟩
        | plus _ _ =>
          simp only [Bool.or_eq_true] at h ⊢
          exact h.imp (decideCommFL_mono hle) (decideCommFL_mono hle)
        | _ => simp at h
      · refine Or.inr ⟨F, hFmem, ?_⟩; rcases hF with ⟨hw, hW⟩ | hL
        · exact Or.inl ⟨hw, decideCommFL_mono hle hW⟩
        · refine Or.inr ?_; cases F with
          | bot => exact hL
          | one | tensor _ _ => exact decideCommFL_mono hle hL
          | lolli _ _ =>
            simp only [multisetSplitAny_eq_true, Bool.and_eq_true] at hL ⊢
            rcases hL with ⟨Γ₁, Γ₂, hs, h1, h2⟩
            exact ⟨Γ₁, Γ₂, hs, decideCommFL_mono hle h1, decideCommFL_mono hle h2⟩
          | «with» _ _ =>
            simp only [Bool.or_eq_true] at hL ⊢
            exact hL.imp (decideCommFL_mono hle) (decideCommFL_mono hle)
          | plus _ _ =>
            simp only [Bool.and_eq_true] at hL ⊢
            exact ⟨decideCommFL_mono hle hL.1, decideCommFL_mono hle hL.2⟩
          | _ => simp at hL

private theorem weight_pred_succ {α : Type u} (Γ : Multiset (CommFLFormula α))
    (A : CommFLFormula α) : (commSeqWeight Γ A - 1) + 1 = commSeqWeight Γ A :=
  Nat.succ_pred_eq_of_pos (commSeqWeight_pos Γ A)

private theorem mem_add_singleton_self {β : Type u} (s : Multiset β) (x : β) : x ∈ s + {x} :=
  Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self x))

private theorem decideCommFL_complete {α : Type u} [DecidableEq α] :
    ∀ {bW : Bool} {Γ : Multiset (CommFLFormula α)} {C : CommFLFormula α},
      CommFLDeriv bW false Γ C → decideCommFL (commSeqWeight Γ C) bW Γ C = true
  | _, _, _, .ax _ => by rw [← weight_pred_succ]; simp [decideCommFL]
  | _, _, _, .oneR => by simp [commSeqWeight, decideCommFL]
  | _, _, _, .topR _ => by rw [← weight_pred_succ]; simp [decideCommFL]
  | _, _, _, .botL _ _ => by
      rw [← weight_pred_succ]; simp only [decideCommFL, Bool.or_eq_true, multisetAny_eq_true]
      exact Or.inr ⟨.bot, mem_add_singleton_self _ _, Or.inr rfl⟩
  | _, _, _, .oneL d' => by
      rw [← weight_pred_succ]; simp only [decideCommFL, Bool.or_eq_true, multisetAny_eq_true]
      exact Or.inr ⟨.one, mem_add_singleton_self _ _, Or.inr <|
        by simpa using decideCommFL_mono (by simp [commSeqWeight]) (decideCommFL_complete d')⟩
  | _, _, _, .tensorL (A := A) (B := B) d' => by
      rw [← weight_pred_succ]; simp only [decideCommFL, Bool.or_eq_true, multisetAny_eq_true]
      exact Or.inr ⟨A.tensor B, mem_add_singleton_self _ _, Or.inr <| by
        simpa using decideCommFL_mono (by simp [commSeqWeight]; omega) (decideCommFL_complete d')⟩
  | _, _, _, .tensorR (Γ₁ := Γ₁) (Γ₂ := Γ₂) (A := A) (B := B) d₁ d₂ => by
      have := A.weight_pos; have := B.weight_pos; rw [← weight_pred_succ]
      simp only [decideCommFL, Bool.or_eq_true, Bool.and_eq_true, multisetSplitAny_eq_true]
      exact Or.inl (Or.inr ⟨Γ₁, Γ₂, rfl,
        decideCommFL_mono (by simp [commSeqWeight]; omega) (decideCommFL_complete d₁),
        decideCommFL_mono (by simp [commSeqWeight]; omega) (decideCommFL_complete d₂)⟩)
  | _, _, _, .lolliL (Γ₁ := Γ₁) (Γ₂ := Γ₂) (A := A) (B := B) (C := C) d₁ d₂ => by
      have := A.weight_pos; have := B.weight_pos; have := C.weight_pos; rw [← weight_pred_succ]
      simp only [decideCommFL, Bool.or_eq_true, multisetAny_eq_true]
      exact Or.inr ⟨A.lolli B, mem_add_singleton_self _ _, Or.inr <| by
        simp only [add_tsub_cancel_right, multisetSplitAny_eq_true, Bool.and_eq_true]
        exact ⟨Γ₁, Γ₂, rfl,
          decideCommFL_mono (by simp [commSeqWeight]; omega) (decideCommFL_complete d₁),
          decideCommFL_mono (by simp [commSeqWeight]; omega) (decideCommFL_complete d₂)⟩⟩
  | _, _, _, .lolliR d' => by
      rw [← weight_pred_succ]; simp only [decideCommFL, Bool.or_eq_true]
      exact Or.inl (Or.inr (decideCommFL_mono (by simp [commSeqWeight]; omega)
        (decideCommFL_complete d')))
  | _, _, _, .withL₁ (A := A) (B := B) d' => by
      rw [← weight_pred_succ]; simp only [decideCommFL, Bool.or_eq_true, multisetAny_eq_true]
      exact Or.inr ⟨A.«with» B, mem_add_singleton_self _ _, Or.inr <| by
        simp only [add_tsub_cancel_right, Bool.or_eq_true]
        exact Or.inl <| decideCommFL_mono (by simp [commSeqWeight]; omega)
          (decideCommFL_complete d')⟩
  | _, _, _, .withL₂ (A := A) (B := B) d' => by
      rw [← weight_pred_succ]; simp only [decideCommFL, Bool.or_eq_true, multisetAny_eq_true]
      exact Or.inr ⟨A.«with» B, mem_add_singleton_self _ _, Or.inr <| by
        simp only [add_tsub_cancel_right, Bool.or_eq_true]
        exact Or.inr <| decideCommFL_mono (by simp [commSeqWeight]; omega)
          (decideCommFL_complete d')⟩
  | _, _, _, .withR d₁ d₂ => by
      rw [← weight_pred_succ]; simp only [decideCommFL, Bool.or_eq_true, Bool.and_eq_true]
      exact Or.inl (Or.inr ⟨decideCommFL_mono (by simp [commSeqWeight]) (decideCommFL_complete d₁),
        decideCommFL_mono (by simp [commSeqWeight]) (decideCommFL_complete d₂)⟩)
  | _, _, _, .plusL (A := A) (B := B) d₁ d₂ => by
      rw [← weight_pred_succ]; simp only [decideCommFL, Bool.or_eq_true, multisetAny_eq_true]
      exact Or.inr ⟨A.plus B, mem_add_singleton_self _ _, Or.inr <| by
        simp only [add_tsub_cancel_right, Bool.and_eq_true]
        exact ⟨decideCommFL_mono (by simp [commSeqWeight]; omega) (decideCommFL_complete d₁),
          decideCommFL_mono (by simp [commSeqWeight]; omega) (decideCommFL_complete d₂)⟩⟩
  | _, _, _, .plusR₁ d' => by
      rw [← weight_pred_succ]; simp only [decideCommFL, Bool.or_eq_true]
      exact Or.inl (Or.inr (Or.inl (decideCommFL_mono (by simp [commSeqWeight])
        (decideCommFL_complete d'))))
  | _, _, _, .plusR₂ d' => by
      rw [← weight_pred_succ]; simp only [decideCommFL, Bool.or_eq_true]
      exact Or.inl (Or.inr (Or.inr (decideCommFL_mono (by simp [commSeqWeight])
        (decideCommFL_complete d'))))
  | _, _, _, .weakL (A := A) hw d' => by
      have := A.weight_pos; rw [← weight_pred_succ]
      simp only [decideCommFL, Bool.or_eq_true, multisetAny_eq_true]
      exact Or.inr ⟨A, mem_add_singleton_self _ _, Or.inl <| by
        simp only [add_tsub_cancel_right, Bool.and_eq_true]
        exact ⟨hw, decideCommFL_mono (by simp [commSeqWeight]; omega) (decideCommFL_complete d')⟩⟩

/-- Soundness and completeness of the computable bounded decision procedure `decideCommFL` for
cut-free derivations in $\mathrm{FL}_e$ and $\mathrm{FL}_{ew}$. -/
theorem decideCommFL_iff {α : Type u} [DecidableEq α] (bW : Bool)
    (Γ : Multiset (CommFLFormula α)) (A : CommFLFormula α) :
    decideCommFL (commSeqWeight Γ A) bW Γ A = true ↔ CommFLDerivable bW false Γ A :=
  ⟨decideCommFL_sound, fun ⟨d⟩ => decideCommFL_complete d⟩

/-- Soundness and completeness of `decideCommFL` for full (cut-enabled) derivability in
$\mathrm{FL}_e$ and $\mathrm{FL}_{ew}$. -/
theorem decideCommFL_iff_derivable {α : Type u} [DecidableEq α] (bW : Bool)
    (Γ : Multiset (CommFLFormula α)) (A : CommFLFormula α) :
    decideCommFL (commSeqWeight Γ A) bW Γ A = true ↔ CommFLDerivable bW true Γ A :=
  (decideCommFL_iff bW Γ A).trans (commFL_cutElimination bW Γ A).symm

/-- Decidability of cut-free derivability in $\mathrm{FL}_e$ and $\mathrm{FL}_{ew}$. -/
instance instDecidableCommFLCutFree {α : Type u} [DecidableEq α] (bW : Bool)
    (Γ : Multiset (CommFLFormula α)) (A : CommFLFormula α) :
    Decidable (CommFLDerivable bW false Γ A) :=
  decidable_of_iff (decideCommFL (commSeqWeight Γ A) bW Γ A = true) (decideCommFL_iff bW Γ A)

/-- Decidability of full (cut-enabled) derivability in $\mathrm{FL}_e$ and $\mathrm{FL}_{ew}$. -/
instance instDecidableCommFLDerivable {α : Type u} [DecidableEq α] (bW : Bool)
    (Γ : Multiset (CommFLFormula α)) (A : CommFLFormula α) :
    Decidable (CommFLDerivable bW true Γ A) :=
  decidable_of_iff (CommFLDerivable bW false Γ A) (commFL_cutElimination bW Γ A).symm

/-! ### Algebraic Semantics, Soundness, and Lindenbaum--Tarski Completeness -/

/-- Algebraic valuation of `CommFLFormula α` in a bounded commutative residuated lattice `L`. -/
structure CommFLValuation (α : Type u) (L : Type v) [CommResiduatedLattice L] [BoundedOrder L] where
  /-- Interpretation of the pointed constant `.zero`. -/
  zeroElem : L
  /-- Assignment of propositional atoms to elements of `L`. -/
  val : α → L

namespace CommFLValuation

variable {α : Type u} {L : Type v} [CommResiduatedLattice L] [BoundedOrder L]

/-- Evaluation of a `CommFLFormula` under a `CommFLValuation`. -/
@[expose] def eval (M : CommFLValuation α L) : CommFLFormula α → L
  | .atom a => M.val a
  | .one => 1
  | .zero => M.zeroElem
  | .top => ⊤
  | .bot => ⊥
  | .tensor A B => M.eval A * M.eval B
  | .lolli A B => M.eval A ⇨ M.eval B
  | .«with» A B => M.eval A ⊓ M.eval B
  | .plus A B => M.eval A ⊔ M.eval B

/-- Valuation of an atomic formula in `CommFLValuation`. -/
@[simp] theorem eval_atom (M : CommFLValuation α L) (a : α) : M.eval (.atom a) = M.val a := rfl

/-- Valuation of `.one` in `CommFLValuation`. -/
@[simp] theorem eval_one (M : CommFLValuation α L) : M.eval .one = 1 := rfl

/-- Valuation of `.zero` in `CommFLValuation`. -/
@[simp] theorem eval_zero (M : CommFLValuation α L) : M.eval .zero = M.zeroElem := rfl

/-- Valuation of `.top` in `CommFLValuation`. -/
@[simp] theorem eval_top (M : CommFLValuation α L) : M.eval .top = ⊤ := rfl

/-- Valuation of `.bot` in `CommFLValuation`. -/
@[simp] theorem eval_bot (M : CommFLValuation α L) : M.eval .bot = ⊥ := rfl

/-- Valuation of `A.tensor B` in `CommFLValuation`. -/
@[simp] theorem eval_tensor (M : CommFLValuation α L) (A B : CommFLFormula α) :
    M.eval (A.tensor B) = M.eval A * M.eval B := rfl

/-- Valuation of `A.lolli B` in `CommFLValuation`. -/
@[simp] theorem eval_lolli (M : CommFLValuation α L) (A B : CommFLFormula α) :
    M.eval (A.lolli B) = M.eval A ⇨ M.eval B := rfl

/-- Valuation of `A.«with» B` in `CommFLValuation`. -/
@[simp] theorem eval_with (M : CommFLValuation α L) (A B : CommFLFormula α) :
    M.eval (A.«with» B) = M.eval A ⊓ M.eval B := rfl

/-- Valuation of `A.plus B` in `CommFLValuation`. -/
@[simp] theorem eval_plus (M : CommFLValuation α L) (A B : CommFLFormula α) :
    M.eval (A.plus B) = M.eval A ⊔ M.eval B := rfl

/-- Commutative monoidal product evaluation of a multiset context `Γ`. -/
@[expose] def ctxEval (M : CommFLValuation α L) (Γ : Multiset (CommFLFormula α)) : L :=
  (Γ.map M.eval).prod

/-- Definitional unfolding of `CommFLValuation.ctxEval`. -/
theorem ctxEval_def (M : CommFLValuation α L) (Γ : Multiset (CommFLFormula α)) :
    M.ctxEval Γ = (Γ.map M.eval).prod := rfl

/-- Empty multiset context evaluates to `1`. -/
@[simp] theorem ctxEval_zero (M : CommFLValuation α L) : M.ctxEval 0 = 1 := by simp [ctxEval_def]

/-- Singleton multiset context `{A}` evaluates to `M.eval A`. -/
@[simp] theorem ctxEval_singleton (M : CommFLValuation α L) (A : CommFLFormula α) :
    M.ctxEval {A} = M.eval A := by simp [ctxEval_def]

/-- Context evaluation maps multiset addition to multiplication. -/
@[simp] theorem ctxEval_add (M : CommFLValuation α L) (Γ Δ : Multiset (CommFLFormula α)) :
    M.ctxEval (Γ + Δ) = M.ctxEval Γ * M.ctxEval Δ := by simp [ctxEval_def]

/-- Context evaluation on `A ::ₘ Γ`. -/
@[simp] theorem ctxEval_cons (M : CommFLValuation α L) (A : CommFLFormula α)
    (Γ : Multiset (CommFLFormula α)) : M.ctxEval (A ::ₘ Γ) = M.eval A * M.ctxEval Γ := by
  simp [ctxEval_def]

end CommFLValuation

/-- Algebraic soundness of $\mathrm{FL}_e$ (`bW = false`) and $\mathrm{FL}_{ew}$ (`bW = true`)
in bounded commutative residuated lattices (assuming `ResiduatedLattice.IsIntegral L` when
weakening is enabled). -/
theorem commFL_sound {α : Type u} {L : Type v} [CommResiduatedLattice L] [BoundedOrder L]
    {bW bCut : Bool} {Γ : Multiset (CommFLFormula α)} {A : CommFLFormula α}
    (h : CommFLDerivable bW bCut Γ A) (M : CommFLValuation α L)
    (hW : bW = true → ResiduatedLattice.IsIntegral L) :
    M.ctxEval Γ ≤ M.eval A := by
  let rec go {Γ : Multiset (CommFLFormula α)} {A : CommFLFormula α}
      (d : CommFLDeriv bW bCut Γ A) : M.ctxEval Γ ≤ M.eval A :=
    match d with
    | .ax _ => by simp
    | .oneR => by simp
    | .oneL d' => by simpa using go d'
    | .topR _ => le_top
    | .botL _ _ => by
        simp only [CommFLValuation.ctxEval_add, CommFLValuation.ctxEval_singleton,
          CommFLValuation.eval_bot]
        exact (CommResiduatedLattice.mul_le_iff_le_himp.mpr bot_le).trans bot_le
    | .tensorL d' => by simpa [mul_assoc] using go d'
    | .tensorR d₁ d₂ => by simpa using ResiduatedLattice.mul_mono (go d₁) (go d₂)
    | .lolliL (Γ₁ := Γ₁) (Γ₂ := Γ₂) (A := A) (B := B) d₁ d₂ => by
        have ih₂ := go d₂
        simp only [CommFLValuation.ctxEval_add, CommFLValuation.ctxEval_singleton,
          CommFLValuation.eval_lolli] at ih₂ ⊢
        have hmul := (ResiduatedLattice.mul_mono (go d₁) le_rfl).trans
          (CommResiduatedLattice.mul_himp_le (M.eval A) (M.eval B))
        rw [mul_comm (M.ctxEval Γ₁), mul_assoc]
        exact (ResiduatedLattice.mul_mono le_rfl hmul).trans ih₂
    | .lolliR d' => by
        have ih := go d'
        simp only [CommFLValuation.ctxEval_add, CommFLValuation.ctxEval_singleton] at ih
        rw [mul_comm] at ih; exact CommResiduatedLattice.mul_le_iff_le_himp.mp ih
    | .withL₁ d' => by
        have ih := go d'
        simp only [CommFLValuation.ctxEval_add, CommFLValuation.ctxEval_singleton,
          CommFLValuation.eval_with] at ih ⊢
        exact (ResiduatedLattice.mul_mono le_rfl inf_le_left).trans ih
    | .withL₂ d' => by
        have ih := go d'
        simp only [CommFLValuation.ctxEval_add, CommFLValuation.ctxEval_singleton,
          CommFLValuation.eval_with] at ih ⊢
        exact (ResiduatedLattice.mul_mono le_rfl inf_le_right).trans ih
    | .withR d₁ d₂ => le_inf (go d₁) (go d₂)
    | .plusL d₁ d₂ => by
        have ih₁ := go d₁; have ih₂ := go d₂
        simp only [CommFLValuation.ctxEval_add, CommFLValuation.ctxEval_singleton,
          CommFLValuation.eval_plus] at ih₁ ih₂ ⊢
        rw [ResiduatedLattice.mul_sup]; exact sup_le ih₁ ih₂
    | .plusR₁ d' => (go d').trans le_sup_left
    | .plusR₂ d' => (go d').trans le_sup_right
    | .weakL hw d' => by
        simp only [CommFLValuation.ctxEval_add, CommFLValuation.ctxEval_singleton]
        exact (ResiduatedLattice.mul_mono le_rfl
          ((ResiduatedLattice.isIntegral_iff).mp (hW hw) _)).trans (by simpa using go d')
    | .cut _ d₁ d₂ => by
        have ih₂ := go d₂
        simp only [CommFLValuation.ctxEval_add, CommFLValuation.ctxEval_singleton] at ih₂ ⊢
        exact (ResiduatedLattice.mul_mono (go d₁) le_rfl).trans (by rwa [mul_comm])
  rcases h with ⟨d⟩; exact go d

/-- On a bounded commutative residuated lattice, canonical integrality
`ResiduatedLattice.IsIntegral L` (`∀ x, x ≤ 1`) is equivalent to `1 = ⊤`. -/
theorem residuatedLattice_isIntegral_iff_one_eq_top {L : Type v}
    [CommResiduatedLattice L] [BoundedOrder L] :
    ResiduatedLattice.IsIntegral L ↔ (1 : L) = ⊤ := by
  rw [ResiduatedLattice.isIntegral_iff]
  exact ⟨fun h => top_unique (h ⊤), fun h x => h ▸ le_top⟩

section CommFLLindenbaum

private theorem commFL_trans {bW : Bool} {α : Type u} {A B C : CommFLFormula α}
    (h1 : CommFLDerivable bW true {A} B) (h2 : CommFLDerivable bW true {B} C) :
    CommFLDerivable bW true {A} C :=
  let ⟨d1⟩ := h1; let ⟨d2⟩ := h2
  ⟨commCastCtx (by simp) (CommFLDeriv.cut (Γ₁ := {A}) (Γ₂ := 0) rfl d1 (by simpa using d2))⟩

private def commFLSetoid (bW : Bool) (α : Type u) : Setoid (CommFLFormula α) where
  r A B := CommFLDerivable bW true {A} B ∧ CommFLDerivable bW true {B} A
  iseqv := ⟨fun A => ⟨⟨.ax A⟩, ⟨.ax A⟩⟩, fun h => ⟨h.2, h.1⟩,
    fun h1 h2 => ⟨commFL_trans h1.1 h2.1, commFL_trans h2.2 h1.2⟩⟩

private abbrev CommFLLind (bW : Bool) (α : Type u) := Quotient (commFLSetoid bW α)

private local instance instCommFLLindLattice (bW : Bool) (α : Type u) :
    Lattice (CommFLLind bW α) where
  le := Quotient.lift₂ (fun A B => CommFLDerivable bW true {A} B) (fun _ _ _ _ h1 h2 =>
    propext ⟨fun h => commFL_trans h1.2 (commFL_trans h h2.1),
      fun h => commFL_trans h1.1 (commFL_trans h h2.2)⟩)
  le_refl x := Quotient.inductionOn x fun A => ⟨.ax A⟩
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ => commFL_trans
  le_antisymm x y := Quotient.inductionOn₂ x y fun _ _ h1 h2 => Quotient.sound ⟨h1, h2⟩
  inf := Quotient.lift₂ (fun A B => ⟦A.«with» B⟧) (fun _ _ _ _ h1 h2 => by
    have m : ∀ {X₁ X₂ Y₁ Y₂ : CommFLFormula α}, CommFLDerivable bW true {X₁} X₂ →
        CommFLDerivable bW true {Y₁} Y₂ → CommFLDerivable bW true {X₁.«with» Y₁} (X₂.«with» Y₂) :=
      fun ⟨d1⟩ ⟨d2⟩ => ⟨.withR (by simpa using CommFLDeriv.withL₁ (Γ := 0) d1)
        (by simpa using CommFLDeriv.withL₂ (Γ := 0) d2)⟩
    exact Quotient.sound ⟨m h1.1 h2.1, m h1.2 h2.2⟩)
  inf_le_left x y := Quotient.inductionOn₂ x y fun A _ =>
    ⟨by simpa using CommFLDeriv.withL₁ (Γ := 0) (.ax A)⟩
  inf_le_right x y := Quotient.inductionOn₂ x y fun _ B =>
    ⟨by simpa using CommFLDeriv.withL₂ (Γ := 0) (.ax B)⟩
  le_inf x y z := Quotient.inductionOn₃ x y z fun _ _ _ ⟨d1⟩ ⟨d2⟩ => ⟨.withR d1 d2⟩
  sup := Quotient.lift₂ (fun A B => ⟦A.plus B⟧) (fun _ _ _ _ h1 h2 => by
    have m : ∀ {X₁ X₂ Y₁ Y₂ : CommFLFormula α}, CommFLDerivable bW true {X₁} X₂ →
        CommFLDerivable bW true {Y₁} Y₂ → CommFLDerivable bW true {X₁.plus Y₁} (X₂.plus Y₂) :=
      fun ⟨d1⟩ ⟨d2⟩ => ⟨by simpa using CommFLDeriv.plusL (Γ := 0) d1.plusR₁ d2.plusR₂⟩
    exact Quotient.sound ⟨m h1.1 h2.1, m h1.2 h2.2⟩)
  le_sup_left x y := Quotient.inductionOn₂ x y fun A _ => ⟨(CommFLDeriv.ax A).plusR₁⟩
  le_sup_right x y := Quotient.inductionOn₂ x y fun _ B => ⟨(CommFLDeriv.ax B).plusR₂⟩
  sup_le x y z := Quotient.inductionOn₃ x y z fun _ _ _ ⟨d1⟩ ⟨d2⟩ =>
    ⟨by simpa using CommFLDeriv.plusL (Γ := 0) d1 d2⟩

private local instance instCommFLLindBounded (bW : Bool) (α : Type u) :
    BoundedOrder (CommFLLind bW α) where
  top := ⟦.top⟧
  le_top x := Quotient.inductionOn x fun A => ⟨.topR {A}⟩
  bot := ⟦.bot⟧
  bot_le x := Quotient.inductionOn x fun A => ⟨by simpa using CommFLDeriv.botL 0 A⟩

private local instance instCommFLLindCommRL (bW : Bool) (α : Type u) :
    CommResiduatedLattice (CommFLLind bW α) where
  one := ⟦.one⟧
  mul := Quotient.lift₂ (fun A B => ⟦A.tensor B⟧) (fun _ _ _ _ h1 h2 => by
    have m : ∀ {X₁ X₂ Y₁ Y₂ : CommFLFormula α}, CommFLDerivable bW true {X₁} X₂ →
        CommFLDerivable bW true {Y₁} Y₂ → CommFLDerivable bW true {X₁.tensor Y₁} (X₂.tensor Y₂) :=
      fun ⟨d1⟩ ⟨d2⟩ => ⟨by simpa using CommFLDeriv.tensorL (Γ := 0) (d1.tensorR d2)⟩
    exact Quotient.sound ⟨m h1.1 h2.1, m h1.2 h2.2⟩)
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun A B C => Quotient.sound
    ⟨⟨commCastCtx (by simp) (CommFLDeriv.tensorL (Γ := 0) (A := A.tensor B) (B := C)
        (commCastCtx (by simp [add_comm]) (CommFLDeriv.tensorL (Γ := {C}) (A := A) (B := B)
          (commCastCtx (by ac_rfl)
            ((CommFLDeriv.ax A).tensorR ((CommFLDeriv.ax B).tensorR (CommFLDeriv.ax C)))))))⟩,
     ⟨commCastCtx (by simp) (CommFLDeriv.tensorL (Γ := 0) (A := A) (B := B.tensor C)
        (commCastCtx (by simp) (CommFLDeriv.tensorL (Γ := {A}) (A := B) (B := C)
          (commCastCtx (by ac_rfl)
            (((CommFLDeriv.ax A).tensorR (CommFLDeriv.ax B)).tensorR (CommFLDeriv.ax C))))))⟩⟩
  one_mul x := Quotient.inductionOn x fun A => Quotient.sound
    ⟨⟨commCastCtx (by simp) (CommFLDeriv.tensorL (Γ := 0) (A := .one) (B := A)
        (commCastCtx (by ac_rfl) (CommFLDeriv.oneL (Γ := {A}) (CommFLDeriv.ax A))))⟩,
     ⟨commCastCtx (by simp) (CommFLDeriv.oneR.tensorR (CommFLDeriv.ax A))⟩⟩
  mul_one x := Quotient.inductionOn x fun A => Quotient.sound
    ⟨⟨commCastCtx (by simp) (CommFLDeriv.tensorL (Γ := 0) (A := A) (B := .one)
        (CommFLDeriv.oneL (Γ := {A}) (CommFLDeriv.ax A)))⟩,
     ⟨commCastCtx (by simp) ((CommFLDeriv.ax A).tensorR CommFLDeriv.oneR)⟩⟩
  mul_comm x y := Quotient.inductionOn₂ x y fun A B => Quotient.sound
    ⟨⟨commCastCtx (by simp) (CommFLDeriv.tensorL (Γ := 0) (A := A) (B := B)
        (commCastCtx (by ac_rfl) ((CommFLDeriv.ax B).tensorR (CommFLDeriv.ax A))))⟩,
     ⟨commCastCtx (by simp) (CommFLDeriv.tensorL (Γ := 0) (A := B) (B := A)
        (commCastCtx (by ac_rfl) ((CommFLDeriv.ax A).tensorR (CommFLDeriv.ax B))))⟩⟩
  himp := Quotient.lift₂ (fun A B => ⟦A.lolli B⟧) (fun _ _ _ _ h1 h2 => by
    have m : ∀ {X₁ X₂ Y₁ Y₂ : CommFLFormula α}, CommFLDerivable bW true {X₂} X₁ →
        CommFLDerivable bW true {Y₁} Y₂ → CommFLDerivable bW true {X₁.lolli Y₁} (X₂.lolli Y₂) :=
      fun {X₁ X₂ Y₁ Y₂} ⟨d1⟩ ⟨d2⟩ => ⟨.lolliR (commCastCtx (by ac_rfl)
        (CommFLDeriv.lolliL (Γ₁ := {X₂}) (Γ₂ := 0) d1 (by simpa using d2)))⟩
    exact Quotient.sound ⟨m h1.2 h2.1, m h1.1 h2.2⟩)
  mul_le_iff_le_himp {x y z} := Quotient.inductionOn₃ x y z fun A B C =>
    ⟨fun ⟨d⟩ => ⟨.lolliR (CommFLDeriv.cut (Γ₁ := {B} + {A}) (Γ₂ := 0) rfl
        (commCastCtx (by ac_rfl) ((CommFLDeriv.ax A).tensorR (CommFLDeriv.ax B)))
        (by simpa using d))⟩,
     fun ⟨d⟩ => ⟨commCastCtx (by simp) (CommFLDeriv.tensorL (Γ := 0) (A := A) (B := B)
        (commCastCtx (by ac_rfl) (CommFLDeriv.cut (Γ₁ := {B}) (Γ₂ := {A}) rfl d
          (commCastCtx (by ac_rfl) (CommFLDeriv.lolliL (Γ₁ := {A}) (Γ₂ := 0)
            (CommFLDeriv.ax A) (by simpa using CommFLDeriv.ax C))))))⟩⟩

private theorem commFLLind_isIntegral_true (α : Type u) :
    ResiduatedLattice.IsIntegral (CommFLLind true α) := by
  rw [ResiduatedLattice.isIntegral_iff]
  exact Quotient.ind fun A => ⟨by simpa using CommFLDeriv.weakL (A := A) rfl CommFLDeriv.oneR⟩

private theorem commFLEval_lind {bW : Bool} {α : Type u} (A : CommFLFormula α) :
    CommFLValuation.eval ⟨⟦.zero⟧, fun a => (⟦.atom a⟧ : CommFLLind bW α)⟩ A = ⟦A⟧ := by
  induction A <;> simp [*] <;> rfl

private theorem commFLCtxEval_lind_exists {bW : Bool} {α : Type u}
    (Γ : Multiset (CommFLFormula α)) :
    ∃ B : CommFLFormula α,
      CommFLValuation.ctxEval ⟨⟦.zero⟧, fun a => (⟦.atom a⟧ : CommFLLind bW α)⟩ Γ = ⟦B⟧ ∧
        CommFLDerivable bW true Γ B := by
  refine Multiset.induction_on Γ ⟨.one, rfl, ⟨.oneR⟩⟩ ?_
  rintro X Γ' ⟨B', hEq, ⟨d'⟩⟩
  refine ⟨X.tensor B', ?_, ⟨by simpa [Multiset.singleton_add] using (CommFLDeriv.ax X).tensorR d'⟩⟩
  simp only [CommFLValuation.ctxEval_cons, commFLEval_lind, hEq]; rfl

private theorem commFL_complete_from_lind {bW : Bool} {α : Type u}
    (Γ : Multiset (CommFLFormula α)) (A : CommFLFormula α)
    (hl : (CommFLValuation.mk ⟦.zero⟧ fun a => (⟦.atom a⟧ : CommFLLind bW α)).ctxEval Γ ≤
      (CommFLValuation.mk ⟦.zero⟧ fun a => (⟦.atom a⟧ : CommFLLind bW α)).eval A) :
    CommFLDerivable bW true Γ A := by
  obtain ⟨B, hEq, ⟨d1⟩⟩ := commFLCtxEval_lind_exists (bW := bW) Γ
  rw [hEq, commFLEval_lind] at hl
  obtain ⟨d2⟩ := hl
  exact ⟨by simpa using CommFLDeriv.cut (Γ₁ := Γ) (Γ₂ := 0) rfl d1 (by simpa using d2)⟩

/-- Algebraic soundness and Lindenbaum--Tarski completeness for $\mathrm{FL}_e$ over bounded
commutative residuated lattices. -/
theorem fle_sound_and_complete_commResiduatedLattice {α : Type u}
    (Γ : Multiset (CommFLFormula α)) (A : CommFLFormula α) :
    FLeDerivable Γ A ↔
      ∀ (L : Type u) [CommResiduatedLattice L] [BoundedOrder L] (M : CommFLValuation α L),
        M.ctxEval Γ ≤ M.eval A :=
  ⟨fun h _ _ _ M => commFL_sound h M (fun hf => Bool.noConfusion hf),
   fun h => commFL_complete_from_lind Γ A
     (h (CommFLLind false α) ⟨⟦.zero⟧, fun a => ⟦.atom a⟧⟩)⟩

/-- Algebraic soundness and Lindenbaum--Tarski completeness for $\mathrm{FL}_{ew}$ over bounded
commutative residuated lattices satisfying canonical `ResiduatedLattice.IsIntegral`. -/
theorem flew_sound_and_complete_residuatedIsIntegral {α : Type u}
    (Γ : Multiset (CommFLFormula α)) (A : CommFLFormula α) :
    FLewDerivable Γ A ↔
      ∀ (L : Type u) [CommResiduatedLattice L] [BoundedOrder L] (M : CommFLValuation α L),
        ResiduatedLattice.IsIntegral L → M.ctxEval Γ ≤ M.eval A :=
  ⟨fun h _ _ _ M hInt => commFL_sound h M (fun _ => hInt),
   fun h => commFL_complete_from_lind Γ A
     (h (CommFLLind true α) ⟨⟦.zero⟧, fun a => ⟦.atom a⟧⟩ (commFLLind_isIntegral_true α))⟩

end CommFLLindenbaum

/-! ### Three-Element Non-Integral Witness and Separation -/

/-- Three-element linear bounded commutative non-integral residuated lattice `bot < one < top`
with `top * top = top`, `one` neutral, and `bot` absorbing. -/
inductive CommThreePointNonIntegral : Type
  | bot : CommThreePointNonIntegral
  | one : CommThreePointNonIntegral
  | top : CommThreePointNonIntegral
  deriving DecidableEq

namespace CommThreePointNonIntegral

/-- Order-embedding into `ℕ` sending `bot ↦ 0`, `one ↦ 1`, and `top ↦ 2`. -/
@[expose] def toNat : CommThreePointNonIntegral → ℕ
  | .bot => 0
  | .one => 1
  | .top => 2

/-- `CommThreePointNonIntegral.bot` embeds as `0`. -/
@[simp] theorem toNat_bot : bot.toNat = 0 := rfl

/-- `CommThreePointNonIntegral.one` embeds as `1`. -/
@[simp] theorem toNat_one : one.toNat = 1 := rfl

/-- `CommThreePointNonIntegral.top` embeds as `2`. -/
@[simp] theorem toNat_top : top.toNat = 2 := rfl

instance instLE : LE CommThreePointNonIntegral where le a b := a.toNat ≤ b.toNat

instance instDecidableLE : DecidableRel (· ≤ · : CommThreePointNonIntegral →
    CommThreePointNonIntegral → Prop) := fun a b => inferInstanceAs (Decidable (a.toNat ≤ b.toNat))

instance instLattice : Lattice CommThreePointNonIntegral where
  le_refl _ := Nat.le_refl _
  le_trans _ _ _ := Nat.le_trans
  le_antisymm a b h1 h2 := by
    have := Nat.le_antisymm h1 h2; cases a <;> cases b <;> simp_all [toNat]
  sup | .top, _ | _, .top => .top | .one, _ | _, .one => .one | .bot, .bot => .bot
  le_sup_left a b := by cases a <;> cases b <;> decide
  le_sup_right a b := by cases a <;> cases b <;> decide
  sup_le a b c := by cases a <;> cases b <;> cases c <;> decide
  inf | .bot, _ | _, .bot => .bot | .one, _ | _, .one => .one | .top, .top => .top
  inf_le_left a b := by cases a <;> cases b <;> decide
  inf_le_right a b := by cases a <;> cases b <;> decide
  le_inf a b c := by cases a <;> cases b <;> cases c <;> decide

instance instBoundedOrder : BoundedOrder CommThreePointNonIntegral where
  top := .top
  le_top a := by cases a <;> decide
  bot := .bot
  bot_le a := by cases a <;> decide

instance instCommResiduatedLattice : CommResiduatedLattice CommThreePointNonIntegral where
  one := .one
  mul | .bot, _ | _, .bot => .bot | .one, x | x, .one => x | .top, .top => .top
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  himp | .bot, _ => .top | .one, z => z | .top, .top => .top | .top, _ => .bot
  mul_le_iff_le_himp {a b c} := by cases a <;> cases b <;> cases c <;> decide

end CommThreePointNonIntegral

/-- The three-element algebra `CommThreePointNonIntegral` fails `ResiduatedLattice.IsIntegral`. -/
theorem commThreePointNonIntegral_not_isIntegral :
    ¬ ResiduatedLattice.IsIntegral CommThreePointNonIntegral := by
  rw [residuatedLattice_isIntegral_iff_one_eq_top]
  intro h
  have hnat : CommThreePointNonIntegral.one.toNat = CommThreePointNonIntegral.top.toNat :=
    congrArg CommThreePointNonIntegral.toNat h
  simp at hnat

/-- Tensor commutativity is cut-free derivable in $\mathrm{FL}_e$. -/
theorem tensor_comm_derivable {α : Type u} (A B : CommFLFormula α) :
    CommFLDerivable false false {A.tensor B} (B.tensor A) :=
  ⟨commCastCtx (by simp) (CommFLDeriv.tensorL (Γ := 0) (A := A) (B := B)
    (commCastCtx (by ac_rfl) ((CommFLDeriv.ax B).tensorR (CommFLDeriv.ax A))))⟩

/-- Strict separation $\mathrm{FL}_e \subsetneq \mathrm{FL}_{ew}$: weakening holds in
$\mathrm{FL}_{ew}$ (`{a} ⊢ 1`) yet fails in $\mathrm{FL}_e$ (`{a} ⊬ 1`), witnessed by
`CommThreePointNonIntegral`. -/
theorem fle_strictly_weaker_than_flew {α : Type u} (a : α) :
    FLewDerivable {.atom a} .one ∧ ¬ FLeDerivable {.atom a} .one := by
  refine ⟨⟨by simpa using CommFLDeriv.weakL (A := .atom a) rfl CommFLDeriv.oneR⟩, fun h => ?_⟩
  let M : CommFLValuation α CommThreePointNonIntegral := ⟨.bot, fun _ => .top⟩
  have hle := commFL_sound h M (fun hf => Bool.noConfusion hf)
  simp only [CommFLValuation.ctxEval_singleton, CommFLValuation.eval_atom,
    CommFLValuation.eval_one, M] at hle
  have hnat : CommThreePointNonIntegral.top.toNat ≤ CommThreePointNonIntegral.one.toNat := hle
  simp at hnat

end PaperLib.Logic.Substructural
