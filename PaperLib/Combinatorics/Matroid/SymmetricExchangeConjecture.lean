module

public import PaperLib.Combinatorics.Matroid.BasisExchange

import Mathlib.Tactic.FinCases

/-!
# Symmetric Basis Exchange Sequences and Gabow, White, and Hamidoune Conjectures

This module develops multi-step symmetric basis exchange sequences on arbitrary matroids `Matroid α`
together with the compatibility invariance law and the canonical open-conjecture `Prop` predicates
for the conjectures of Gabow (1976), White (1980), and Hamidoune (recorded in Cordovil–Moreira
1993), following the `RiemannHypothesis` pattern under standard Lean axioms.

## Main declarations

- `Matroid.IsSymmExchangeStep`: single simultaneous symmetric basis exchange `(A₁, B₁) ↦ (A₂, B₂)`
  with `IsSymmExchangeStep.symm`, `IsSymmExchangeStep.swap`, `IsSymmExchangeStep.inter_eq`,
  `IsSymmExchangeStep.union_eq`, `IsSymmExchangeStep.isBase_left`, and
  `IsSymmExchangeStep.isBase_right`.
- `Matroid.IsSymmExchangeSeq`, `Matroid.symmExchangeSeqAppend`: finite sequences of symmetric
  basis exchange steps with `IsSymmExchangeSeq.refl`, `IsSymmExchangeSeq.symm`,
  `IsSymmExchangeSeq.trans`, `IsSymmExchangeSeq.swap`, and `IsSymmExchangeSeq.ncard_sdiff_le`.
- `Matroid.CompatibleBasePairs`: compatibility relation (`M.IsBase` on all four sets, equal
  intersections, equal unions) with equivalence properties and
  `IsSymmExchangeSeq.compatibleBasePairs`.
- `Matroid.GabowConjectureOn`, `Matroid.GabowConjectureFor`, `Matroid.GabowConjecture`,
  `Matroid.WhiteConjectureOn`, `Matroid.WhiteConjecture`,
  `Matroid.HamidouneConjectureOn`, `Matroid.HamidouneConjectureFor`,
  `Matroid.HamidouneConjecture`: canonical open conjecture `Prop` definitions.
- `Matroid.HamidouneConjectureOn.whiteConjectureOn`,
  `Matroid.HamidouneConjecture.whiteConjecture`,
  `Matroid.HamidouneConjectureOn.gabowConjectureOn`,
  `Matroid.HamidouneConjectureFor.gabowConjectureFor`,
  `Matroid.HamidouneConjecture.gabowConjecture`: implications between the conjectures.
- `Matroid.hamidouneConjectureFor_zero`, `Matroid.hamidouneConjectureFor_one`,
  `Matroid.hamidouneConjectureFor_two`, `Matroid.gabowConjectureFor_zero`,
  `Matroid.gabowConjectureFor_one`, `Matroid.gabowConjectureFor_two`: unconditional base cases.
- `Matroid.unif_two_four_isSymmExchangeSeq_witness`,
  `Matroid.unif_two_four_not_isSymmExchangeSeq_of_lt_two`,
  `Matroid.unif_two_four_not_isSymmExchangeSeq_incompatible`: non-vacuity and sharpness
  witnesses on `Matroid.unif 2 4`.
-/

@[expose] public section

namespace Matroid

open Set

/-! ### 1. Symmetric Basis Exchange Steps -/

section SymmExchangeStep

variable {α : Type*} {M : Matroid α} {A B A₁ B₁ A₂ B₂ : Set α}

/-- A single *symmetric basis exchange step* in `M` transforms a pair `(A₁, B₁)` into `(A₂, B₂)`
by selecting `e ∈ A₁ \ B₁` and `f ∈ B₁ \ A₁` such that `A₂ = insert f (A₁ \ {e})` and
`B₂ = insert e (B₁ \ {f})` are both bases of `M`. -/
def IsSymmExchangeStep (M : Matroid α) (A₁ B₁ A₂ B₂ : Set α) : Prop :=
  ∃ e ∈ A₁ \ B₁, ∃ f ∈ B₁ \ A₁,
    A₂ = insert f (A₁ \ {e}) ∧ B₂ = insert e (B₁ \ {f}) ∧ M.IsBase A₂ ∧ M.IsBase B₂

/-- Unfolded definition of `Matroid.IsSymmExchangeStep`. -/
lemma isSymmExchangeStep_def (M : Matroid α) (A₁ B₁ A₂ B₂ : Set α) :
    M.IsSymmExchangeStep A₁ B₁ A₂ B₂ =
      (∃ e ∈ A₁ \ B₁, ∃ f ∈ B₁ \ A₁,
        A₂ = insert f (A₁ \ {e}) ∧ B₂ = insert e (B₁ \ {f}) ∧ M.IsBase A₂ ∧ M.IsBase B₂) :=
  rfl

/-- Logical characterization of `Matroid.IsSymmExchangeStep`. -/
@[simp, grind =]
lemma isSymmExchangeStep_iff :
    M.IsSymmExchangeStep A₁ B₁ A₂ B₂ ↔
      ∃ e ∈ A₁ \ B₁, ∃ f ∈ B₁ \ A₁,
        A₂ = insert f (A₁ \ {e}) ∧ B₂ = insert e (B₁ \ {f}) ∧ M.IsBase A₂ ∧ M.IsBase B₂ :=
  Iff.rfl

/-- The target left set `A₂` of a symmetric basis exchange step is a base of `M`. -/
lemma IsSymmExchangeStep.isBase_left (h : M.IsSymmExchangeStep A₁ B₁ A₂ B₂) : M.IsBase A₂ := by
  obtain ⟨_, _, _, _, _, _, hA₂, _⟩ := h
  exact hA₂

/-- The target right set `B₂` of a symmetric basis exchange step is a base of `M`. -/
lemma IsSymmExchangeStep.isBase_right (h : M.IsSymmExchangeStep A₁ B₁ A₂ B₂) : M.IsBase B₂ := by
  obtain ⟨_, _, _, _, _, _, _, hB₂⟩ := h
  exact hB₂

/-- A symmetric basis exchange step preserves the intersection `A₁ ∩ B₁ = A₂ ∩ B₂`. -/
theorem IsSymmExchangeStep.inter_eq (h : M.IsSymmExchangeStep A₁ B₁ A₂ B₂) :
    A₁ ∩ B₁ = A₂ ∩ B₂ := by
  obtain ⟨e, he, f, hf, rfl, rfl, -, -⟩ := h
  have hef : e ≠ f := fun h ↦ hf.2 (h ▸ he.1)
  ext x
  by_cases hxe : x = e
  · subst hxe; simp [hef, he.2]
  · by_cases hxf : x = f
    · subst hxf; simp [hef.symm, hf.2]
    · simp [hxe, hxf]

/-- A symmetric basis exchange step preserves the union `A₁ ∪ B₁ = A₂ ∪ B₂`. -/
theorem IsSymmExchangeStep.union_eq (h : M.IsSymmExchangeStep A₁ B₁ A₂ B₂) :
    A₁ ∪ B₁ = A₂ ∪ B₂ := by
  obtain ⟨e, he, f, hf, rfl, rfl, -, -⟩ := h
  ext x
  by_cases hxe : x = e
  · subst hxe; simp [he.1]
  · by_cases hxf : x = f
    · subst hxf; simp [hf.1]
    · simp [hxe, hxf]

/-- Swapping both pairs preserves `Matroid.IsSymmExchangeStep`. -/
theorem IsSymmExchangeStep.swap (h : M.IsSymmExchangeStep A₁ B₁ A₂ B₂) :
    M.IsSymmExchangeStep B₁ A₁ B₂ A₂ := by
  obtain ⟨e, he, f, hf, hA₂, hB₂, hbA₂, hbB₂⟩ := h
  exact ⟨f, hf, e, he, hB₂, hA₂, hbB₂, hbA₂⟩

/-- Time-reversal symmetry of `Matroid.IsSymmExchangeStep`: when `A₁` and `B₁` are bases of `M`,
any symmetric exchange step from `(A₁, B₁)` to `(A₂, B₂)` reverses to a step from `(A₂, B₂)` to
`(A₁, B₁)`. -/
theorem IsSymmExchangeStep.symm (h : M.IsSymmExchangeStep A₁ B₁ A₂ B₂)
    (hA₁ : M.IsBase A₁) (hB₁ : M.IsBase B₁) : M.IsSymmExchangeStep A₂ B₂ A₁ B₁ := by
  obtain ⟨e, he, f, hf, rfl, rfl, -, -⟩ := h
  have hef : e ≠ f := fun h ↦ hf.2 (h ▸ he.1)
  refine ⟨f, ⟨mem_insert f _, fun h ↦ h.elim hef.symm fun h' ↦ h'.2 rfl⟩,
    e, ⟨mem_insert e _, fun h ↦ h.elim hef fun h' ↦ h'.2 rfl⟩, ?_, ?_, hA₁, hB₁⟩
  · ext x
    by_cases hxe : x = e
    · subst hxe; simp [hef, he.1]
    · by_cases hxf : x = f
      · subst hxf; simp [hef.symm, hf.2]
      · simp [hxe, hxf]
  · ext x
    by_cases hxe : x = e
    · subst hxe; simp [hef, he.2]
    · by_cases hxf : x = f
      · subst hxf; simp [hef.symm, hf.1]
      · simp [hxe, hxf]

private lemma IsSymmExchangeStep.exists_sdiff_eq_singleton
    (h : M.IsSymmExchangeStep A₁ B₁ A₂ B₂) : ∃ e ∈ A₁ \ B₁, A₁ \ A₂ = {e} := by
  obtain ⟨e, he, f, hf, rfl, -, -, -⟩ := h
  have hef : e ≠ f := fun h ↦ hf.2 (h ▸ he.1)
  refine ⟨e, he, ?_⟩
  ext x
  by_cases hxe : x = e
  · subst hxe; simp [hef, he.1]
  · by_cases hxf : x = f
    · subst hxf; simp [hef.symm, hf.2]
    · simp [hxe, hxf]

/-- Single-step existence from `Matroid.IsBase.symmetric_exchange`: for any bases `A, B` and
`e ∈ A \ B`, there exists `f ∈ B \ A` realizing a symmetric exchange step. -/
theorem IsBase.exists_isSymmExchangeStep (hA : M.IsBase A) (hB : M.IsBase B) {e : α}
    (he : e ∈ A \ B) :
    ∃ f ∈ B \ A, M.IsSymmExchangeStep A B (insert f (A \ {e})) (insert e (B \ {f})) := by
  obtain ⟨f, hf, h1, h2⟩ := hA.symmetric_exchange hB he
  exact ⟨f, hf, e, he, f, hf, rfl, rfl, h1, h2⟩

end SymmExchangeStep

/-! ### 2. Symmetric Basis Exchange Sequences -/

section SymmExchangeSeq

variable {α : Type*} {M : Matroid α} {A B A' B' A'' B'' : Set α}

/-- A finite *symmetric basis exchange sequence* of length `q` from `(A, B)` to `(A', B')` is a
path `P : Fin (q + 1) → Set α × Set α` starting at `(A, B)`, ending at `(A', B')`, and taking a
`Matroid.IsSymmExchangeStep` at every index `i : Fin q`. -/
def IsSymmExchangeSeq (M : Matroid α) (A B A' B' : Set α) {q : ℕ}
    (P : Fin (q + 1) → Set α × Set α) : Prop :=
  P 0 = (A, B) ∧ P (Fin.last q) = (A', B') ∧
    ∀ i : Fin q,
      M.IsSymmExchangeStep (P i.castSucc).1 (P i.castSucc).2 (P i.succ).1 (P i.succ).2

/-- Unfolded definition of `Matroid.IsSymmExchangeSeq`. -/
lemma isSymmExchangeSeq_def (M : Matroid α) (A B A' B' : Set α) {q : ℕ}
    (P : Fin (q + 1) → Set α × Set α) :
    M.IsSymmExchangeSeq A B A' B' P =
      (P 0 = (A, B) ∧ P (Fin.last q) = (A', B') ∧
        ∀ i : Fin q,
          M.IsSymmExchangeStep (P i.castSucc).1 (P i.castSucc).2 (P i.succ).1 (P i.succ).2) :=
  rfl

/-- Logical characterization of `Matroid.IsSymmExchangeSeq`. -/
@[simp, grind =]
lemma isSymmExchangeSeq_iff {q : ℕ} {P : Fin (q + 1) → Set α × Set α} :
    M.IsSymmExchangeSeq A B A' B' P ↔
      P 0 = (A, B) ∧ P (Fin.last q) = (A', B') ∧
        ∀ i : Fin q,
          M.IsSymmExchangeStep (P i.castSucc).1 (P i.castSucc).2 (P i.succ).1 (P i.succ).2 :=
  Iff.rfl

/-- Initial pair of a symmetric basis exchange sequence. -/
lemma IsSymmExchangeSeq.head_eq {q : ℕ} {P : Fin (q + 1) → Set α × Set α}
    (h : M.IsSymmExchangeSeq A B A' B' P) : P 0 = (A, B) := h.1

/-- Terminal pair of a symmetric basis exchange sequence. -/
lemma IsSymmExchangeSeq.last_eq {q : ℕ} {P : Fin (q + 1) → Set α × Set α}
    (h : M.IsSymmExchangeSeq A B A' B' P) : P (Fin.last q) = (A', B') := h.2.1

/-- Single transition of a symmetric basis exchange sequence at index `i : Fin q`. -/
lemma IsSymmExchangeSeq.step {q : ℕ} {P : Fin (q + 1) → Set α × Set α}
    (h : M.IsSymmExchangeSeq A B A' B' P) (i : Fin q) :
    M.IsSymmExchangeStep (P i.castSucc).1 (P i.castSucc).2 (P i.succ).1 (P i.succ).2 :=
  h.2.2 i

/-- Zero-step reflexivity witness for `Matroid.IsSymmExchangeSeq`. -/
lemma IsSymmExchangeSeq.refl (M : Matroid α) (A B : Set α) :
    M.IsSymmExchangeSeq A B A B (fun _ : Fin 1 ↦ (A, B)) :=
  ⟨rfl, rfl, fun i ↦ Fin.elim0 i⟩

/-- One-step symmetric exchange sequence constructed from a single `Matroid.IsSymmExchangeStep`. -/
lemma IsSymmExchangeSeq.of_step (h : M.IsSymmExchangeStep A B A' B') :
    M.IsSymmExchangeSeq A B A' B' ![(A, B), (A', B')] :=
  ⟨rfl, rfl, fun i ↦ by fin_cases i; exact h⟩

/-- Every pair along a symmetric exchange sequence starting from bases `(A, B)` consists of bases
of `M`. -/
theorem IsSymmExchangeSeq.isBase_apply {q : ℕ} {P : Fin (q + 1) → Set α × Set α}
    (h : M.IsSymmExchangeSeq A B A' B' P) (hA : M.IsBase A) (hB : M.IsBase B)
    (k : Fin (q + 1)) : M.IsBase (P k).1 ∧ M.IsBase (P k).2 := by
  induction k using Fin.cases with
  | zero => rw [h.head_eq]; exact ⟨hA, hB⟩
  | succ i => exact ⟨(h.step i).isBase_left, (h.step i).isBase_right⟩

/-- Reversing a symmetric exchange sequence starting at bases `(A, B)` yields a valid sequence
from `(A', B')` to `(A, B)` of the same length. -/
theorem IsSymmExchangeSeq.symm {q : ℕ} {P : Fin (q + 1) → Set α × Set α}
    (h : M.IsSymmExchangeSeq A B A' B' P) (hA : M.IsBase A) (hB : M.IsBase B) :
    M.IsSymmExchangeSeq A' B' A B (P ∘ Fin.rev) := by
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · rw [Function.comp_apply, Fin.rev_zero, h.last_eq]
  · rw [Function.comp_apply, Fin.rev_last, h.head_eq]
  · have h1 : i.castSucc.rev = i.rev.succ := by ext; simp; omega
    have h2 : i.succ.rev = i.rev.castSucc := by ext; simp
    dsimp only [Function.comp_apply]
    rw [h1, h2]
    have hb := h.isBase_apply hA hB i.rev.castSucc
    exact (h.step i.rev).symm hb.1 hb.2

/-- Concatenation of two symmetric exchange sequences `P₁ : Fin (q₁ + 1) → Set α × Set α` and
`P₂ : Fin (q₂ + 1) → Set α × Set α` into a length-`(q₁ + q₂)` sequence. -/
def symmExchangeSeqAppend {q₁ q₂ : ℕ} (P₁ : Fin (q₁ + 1) → Set α × Set α)
    (P₂ : Fin (q₂ + 1) → Set α × Set α) : Fin (q₁ + q₂ + 1) → Set α × Set α :=
  fun k ↦ if hk : k.1 < q₁ then P₁ ⟨k.1, Nat.lt_succ_of_lt hk⟩ else P₂ ⟨k.1 - q₁, by omega⟩

/-- Unfolded definition of `Matroid.symmExchangeSeqAppend`. -/
lemma symmExchangeSeqAppend_def {q₁ q₂ : ℕ} (P₁ : Fin (q₁ + 1) → Set α × Set α)
    (P₂ : Fin (q₂ + 1) → Set α × Set α) :
    symmExchangeSeqAppend P₁ P₂ =
      fun k ↦ if hk : k.1 < q₁ then P₁ ⟨k.1, Nat.lt_succ_of_lt hk⟩
        else P₂ ⟨k.1 - q₁, by omega⟩ := rfl

/-- Concatenation of compatible symmetric basis exchange sequences yields a symmetric exchange
sequence of length `q₁ + q₂`. -/
theorem IsSymmExchangeSeq.trans {q₁ q₂ : ℕ} {P₁ : Fin (q₁ + 1) → Set α × Set α}
    {P₂ : Fin (q₂ + 1) → Set α × Set α} (h₁ : M.IsSymmExchangeSeq A B A' B' P₁)
    (h₂ : M.IsSymmExchangeSeq A' B' A'' B'' P₂) :
    M.IsSymmExchangeSeq A B A'' B'' (symmExchangeSeqAppend P₁ P₂) := by
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · by_cases hq₁ : 0 < q₁
    · simp only [symmExchangeSeqAppend, Fin.val_zero, hq₁, ↓reduceDIte]
      have h0 : (⟨0, Nat.lt_succ_of_lt hq₁⟩ : Fin (q₁ + 1)) = 0 := by ext; simp
      rw [h0, h₁.head_eq]
    · have h0 : q₁ = 0 := by omega
      subst h0
      have h1_0 : P₁ 0 = P₁ (Fin.last 0) := rfl
      simp only [symmExchangeSeqAppend, Fin.val_zero, lt_self_iff_false, ↓reduceDIte, Nat.sub_zero]
      have hz : (⟨0, Nat.zero_lt_succ q₂⟩ : Fin (q₂ + 1)) = 0 := by ext; simp
      rw [hz, h₂.head_eq, ← h₁.last_eq, ← h1_0, h₁.head_eq]
  · dsimp only [symmExchangeSeqAppend]
    simp only [Fin.val_last]
    split_ifs with hlt
    · omega
    · have hidx : (⟨q₁ + q₂ - q₁, by omega⟩ : Fin (q₂ + 1)) = Fin.last q₂ := by ext; simp
      rw [hidx, h₂.last_eq]
  · dsimp only [symmExchangeSeqAppend]
    simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs with h0 h1 h1
    · exact h₁.step ⟨i.1, h0⟩
    · have hidx2 : (⟨i.1 + 1 - q₁, by omega⟩ : Fin (q₂ + 1)) = 0 := by ext; simp; omega
      rw [hidx2, h₂.head_eq, ← h₁.last_eq]
      have hst := h₁.step ⟨i.1, h0⟩
      have hlast : (⟨i.1, h0⟩ : Fin q₁).succ = Fin.last q₁ := by ext; simp; omega
      rwa [hlast] at hst
    · omega
    · have hq2 : i.1 - q₁ < q₂ := by omega
      have hst := h₂.step ⟨i.1 - q₁, hq2⟩
      have hc0 : (⟨i.1 - q₁, hq2⟩ : Fin q₂).castSucc =
          (⟨i.1 - q₁, by omega⟩ : Fin (q₂ + 1)) := rfl
      have hc1 : (⟨i.1 - q₁, hq2⟩ : Fin q₂).succ =
          (⟨i.1 + 1 - q₁, by omega⟩ : Fin (q₂ + 1)) := by ext; simp; omega
      rwa [← hc0, ← hc1]

/-- Swapping the two components at every index of a symmetric exchange sequence from `(A, B)` to
`(A', B')` yields a symmetric exchange sequence from `(B, A)` to `(B', A')`. -/
theorem IsSymmExchangeSeq.swap {q : ℕ} {P : Fin (q + 1) → Set α × Set α}
    (h : M.IsSymmExchangeSeq A B A' B' P) :
    M.IsSymmExchangeSeq B A B' A' (fun i ↦ ((P i).2, (P i).1)) :=
  ⟨by dsimp only; rw [h.head_eq], by dsimp only; rw [h.last_eq], fun i ↦ (h.step i).swap⟩

private lemma IsSymmExchangeSeq.inter_and_union_eq_apply {q : ℕ}
    {P : Fin (q + 1) → Set α × Set α} (h : M.IsSymmExchangeSeq A B A' B' P)
    (k : Fin (q + 1)) : A ∩ B = (P k).1 ∩ (P k).2 ∧ A ∪ B = (P k).1 ∪ (P k).2 := by
  induction k using Fin.induction with
  | zero => rw [h.head_eq]; exact ⟨rfl, rfl⟩
  | succ i ih =>
    exact ⟨ih.1.trans (h.step i).inter_eq, ih.2.trans (h.step i).union_eq⟩

/-- Every symmetric basis exchange sequence preserves the intersection `A ∩ B = A' ∩ B'`. -/
theorem IsSymmExchangeSeq.inter_eq {q : ℕ} {P : Fin (q + 1) → Set α × Set α}
    (h : M.IsSymmExchangeSeq A B A' B' P) : A ∩ B = A' ∩ B' := by
  have hk := (h.inter_and_union_eq_apply (Fin.last q))
  rw [h.last_eq] at hk
  exact hk.1

/-- Every symmetric basis exchange sequence preserves the union `A ∪ B = A' ∪ B'`. -/
theorem IsSymmExchangeSeq.union_eq {q : ℕ} {P : Fin (q + 1) → Set α × Set α}
    (h : M.IsSymmExchangeSeq A B A' B' P) : A ∪ B = A' ∪ B' := by
  have hk := (h.inter_and_union_eq_apply (Fin.last q))
  rw [h.last_eq] at hk
  exact hk.2

private lemma IsSymmExchangeSeq.finite_and_ncard_sdiff_le {q : ℕ}
    {P : Fin (q + 1) → Set α × Set α} (h : M.IsSymmExchangeSeq A B A' B' P) :
    (A \ A').Finite ∧ (A \ A').ncard ≤ q := by
  suffices hstep : ∀ k (hk : k ≤ q),
      (A \ (P ⟨k, Nat.lt_succ_of_le hk⟩).1).Finite ∧
        (A \ (P ⟨k, Nat.lt_succ_of_le hk⟩).1).ncard ≤ k by
    have hq := hstep q le_rfl
    have hlast : (⟨q, Nat.lt_succ_self q⟩ : Fin (q + 1)) = Fin.last q := rfl
    rwa [hlast, h.last_eq] at hq
  intro k
  induction k with
  | zero =>
    intro hk
    have h0 : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (q + 1)) = 0 := rfl
    rw [h0, h.head_eq, sdiff_self]
    exact ⟨finite_empty, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨ih_fin, ih_card⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨e, -, he_eq⟩ := (h.step ⟨k, hk⟩).exists_sdiff_eq_singleton
    have hsub : A \ (P ⟨k + 1, Nat.lt_succ_of_le hk⟩).1 ⊆
        (A \ (P ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩).1) ∪ {e} := by
      rw [← he_eq]
      intro x hx
      by_cases hxmid : x ∈ (P ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩).1
      · exact Or.inr ⟨hxmid, hx.2⟩
      · exact Or.inl ⟨hx.1, hxmid⟩
    have hUfin : ((A \ (P ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩).1) ∪ {e}).Finite :=
      ih_fin.union (finite_singleton e)
    refine ⟨hUfin.subset hsub, (ncard_le_ncard hsub hUfin).trans ?_⟩
    exact (ncard_union_le _ _).trans (by rw [ncard_singleton]; omega)

/-- Every symmetric basis exchange sequence of length `q` moves only finitely many elements out
of `A`, i.e., `(A \ A').Finite`. -/
theorem IsSymmExchangeSeq.finite_sdiff {q : ℕ} {P : Fin (q + 1) → Set α × Set α}
    (h : M.IsSymmExchangeSeq A B A' B' P) : (A \ A').Finite :=
  h.finite_and_ncard_sdiff_le.1

/-- Lower bound on the length of a symmetric basis exchange sequence: `(A \ A').ncard ≤ q`. -/
theorem IsSymmExchangeSeq.ncard_sdiff_le {q : ℕ} {P : Fin (q + 1) → Set α × Set α}
    (h : M.IsSymmExchangeSeq A B A' B' P) : (A \ A').ncard ≤ q :=
  h.finite_and_ncard_sdiff_le.2

end SymmExchangeSeq

/-! ### 3. Compatible Basis Pairs -/

section CompatibleBasePairs

variable {α : Type*} {M : Matroid α} {A B A' B' A'' B'' : Set α}

/-- Two pairs `(A, B)` and `(A', B')` of subsets of `α` are *compatible basis pairs* in `M` if all
four sets are bases of `M` and they share the same intersection and union:
`A ∩ B = A' ∩ B'` and `A ∪ B = A' ∪ B'`. -/
def CompatibleBasePairs (M : Matroid α) (A B A' B' : Set α) : Prop :=
  M.IsBase A ∧ M.IsBase B ∧ M.IsBase A' ∧ M.IsBase B' ∧ A ∩ B = A' ∩ B' ∧ A ∪ B = A' ∪ B'

/-- Unfolded definition of `Matroid.CompatibleBasePairs`. -/
lemma compatibleBasePairs_def (M : Matroid α) (A B A' B' : Set α) :
    M.CompatibleBasePairs A B A' B' =
      (M.IsBase A ∧ M.IsBase B ∧ M.IsBase A' ∧ M.IsBase B' ∧
        A ∩ B = A' ∩ B' ∧ A ∪ B = A' ∪ B') := rfl

/-- Logical characterization of `Matroid.CompatibleBasePairs`. -/
@[simp, grind =]
lemma compatibleBasePairs_iff :
    M.CompatibleBasePairs A B A' B' ↔
      M.IsBase A ∧ M.IsBase B ∧ M.IsBase A' ∧ M.IsBase B' ∧
        A ∩ B = A' ∩ B' ∧ A ∪ B = A' ∪ B' := Iff.rfl

/-- Reflexivity of `Matroid.CompatibleBasePairs` on any pair of bases `(A, B)`. -/
lemma CompatibleBasePairs.refl (hA : M.IsBase A) (hB : M.IsBase B) :
    M.CompatibleBasePairs A B A B :=
  ⟨hA, hB, hA, hB, rfl, rfl⟩

/-- Symmetry of `Matroid.CompatibleBasePairs`. -/
lemma CompatibleBasePairs.symm (h : M.CompatibleBasePairs A B A' B') :
    M.CompatibleBasePairs A' B' A B :=
  ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩

/-- Transitivity of `Matroid.CompatibleBasePairs`. -/
lemma CompatibleBasePairs.trans (h₁ : M.CompatibleBasePairs A B A' B')
    (h₂ : M.CompatibleBasePairs A' B' A'' B'') : M.CompatibleBasePairs A B A'' B'' :=
  ⟨h₁.1, h₁.2.1, h₂.2.2.1, h₂.2.2.2.1,
    h₁.2.2.2.2.1.trans h₂.2.2.2.2.1, h₁.2.2.2.2.2.trans h₂.2.2.2.2.2⟩

/-- Swapping left and right members in both pairs preserves `Matroid.CompatibleBasePairs`. -/
lemma CompatibleBasePairs.swap (h : M.CompatibleBasePairs A B A' B') :
    M.CompatibleBasePairs B A B' A' :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1,
    by rw [inter_comm, h.2.2.2.2.1, inter_comm],
    by rw [union_comm, h.2.2.2.2.2, union_comm]⟩

/-- Any pair of bases `(A, B)` is compatible with `(B, A)`. -/
lemma CompatibleBasePairs.swap_right (hA : M.IsBase A) (hB : M.IsBase B) :
    M.CompatibleBasePairs A B B A :=
  ⟨hA, hB, hB, hA, inter_comm A B, union_comm A B⟩

/-- Necessity of compatibility: any symmetric basis exchange sequence starting from bases `(A, B)`
produces compatible basis pairs `(A, B)` and `(A', B')`. -/
theorem IsSymmExchangeSeq.compatibleBasePairs {q : ℕ} {P : Fin (q + 1) → Set α × Set α}
    (h : M.IsSymmExchangeSeq A B A' B' P) (hA : M.IsBase A) (hB : M.IsBase B) :
    M.CompatibleBasePairs A B A' B' := by
  have hlast := h.isBase_apply hA hB (Fin.last q)
  rw [h.last_eq] at hlast
  exact ⟨hA, hB, hlast.1, hlast.2, h.inter_eq, h.union_eq⟩

end CompatibleBasePairs

/-! ### 4. Canonical Open Conjecture `Prop`s: Gabow, White, and Hamidoune Conjectures -/

section OpenConjectures

universe u

variable {α : Type*} {M : Matroid α}

/-- **Gabow's symmetric basis exchange conjecture** on a matroid `M` (Gabow 1976): whenever `M`
has finite rank and `A, B` are disjoint bases of `M`, there exists an `M.rank`-step symmetric
basis exchange sequence transforming `(A, B)` into `(B, A)`. -/
def GabowConjectureOn (M : Matroid α) : Prop :=
  M.RankFinite → ∀ A B : Set α, M.IsBase A → M.IsBase B → Disjoint A B →
    ∃ P : Fin (M.rank + 1) → Set α × Set α, M.IsSymmExchangeSeq A B B A P

/-- Unfolded definition of `Matroid.GabowConjectureOn`. -/
lemma gabowConjectureOn_def (M : Matroid α) :
    M.GabowConjectureOn =
      (M.RankFinite → ∀ A B : Set α, M.IsBase A → M.IsBase B → Disjoint A B →
        ∃ P : Fin (M.rank + 1) → Set α × Set α, M.IsSymmExchangeSeq A B B A P) :=
  rfl

/-- Logical characterization of `Matroid.GabowConjectureOn`. -/
@[grind =]
lemma gabowConjectureOn_iff (M : Matroid α) :
    M.GabowConjectureOn ↔
      (M.RankFinite → ∀ A B : Set α, M.IsBase A → M.IsBase B → Disjoint A B →
        ∃ P : Fin (M.rank + 1) → Set α × Set α, M.IsSymmExchangeSeq A B B A P) :=
  Iff.rfl

/-- **Gabow's symmetric basis exchange conjecture** at rank `r : ℕ` on `M`. -/
def GabowConjectureFor (M : Matroid α) (r : ℕ) : Prop :=
  M.RankFinite → M.rank = r → ∀ A B : Set α, M.IsBase A → M.IsBase B → Disjoint A B →
    ∃ P : Fin (r + 1) → Set α × Set α, M.IsSymmExchangeSeq A B B A P

/-- Unfolded definition of `Matroid.GabowConjectureFor`. -/
lemma gabowConjectureFor_def (M : Matroid α) (r : ℕ) :
    M.GabowConjectureFor r =
      (M.RankFinite → M.rank = r → ∀ A B : Set α, M.IsBase A → M.IsBase B → Disjoint A B →
        ∃ P : Fin (r + 1) → Set α × Set α, M.IsSymmExchangeSeq A B B A P) :=
  rfl

/-- Logical characterization of `Matroid.GabowConjectureFor`. -/
@[grind =]
lemma gabowConjectureFor_iff (M : Matroid α) (r : ℕ) :
    M.GabowConjectureFor r ↔
      (M.RankFinite → M.rank = r → ∀ A B : Set α, M.IsBase A → M.IsBase B → Disjoint A B →
        ∃ P : Fin (r + 1) → Set α × Set α, M.IsSymmExchangeSeq A B B A P) :=
  Iff.rfl

/-- Specializing `Matroid.GabowConjectureOn` to rank `r`. -/
lemma GabowConjectureOn.gabowConjectureFor {r : ℕ} (h : M.GabowConjectureOn) :
    M.GabowConjectureFor r := fun hfin hr A B hA hB hdisj ↦ by
  subst hr
  exact h hfin A B hA hB hdisj

/-- `Matroid.GabowConjectureOn` holds iff `Matroid.GabowConjectureFor r` holds for all `r : ℕ`. -/
theorem gabowConjectureOn_iff_forall_gabowConjectureFor (M : Matroid α) :
    M.GabowConjectureOn ↔ ∀ r : ℕ, M.GabowConjectureFor r :=
  ⟨fun h _ ↦ h.gabowConjectureFor, fun h hfin A B hA hB hdisj ↦ h M.rank hfin rfl A B hA hB hdisj⟩

/-- **Global Gabow symmetric basis exchange conjecture** in universe `u` (Gabow 1976). -/
def GabowConjecture : Prop :=
  ∀ (α : Type u) (M : Matroid α), M.GabowConjectureOn

/-- Unfolded definition of `Matroid.GabowConjecture`. -/
lemma gabowConjecture_def :
    GabowConjecture.{u} = ∀ (α : Type u) (M : Matroid α), M.GabowConjectureOn := rfl

/-- Logical characterization of `Matroid.GabowConjecture`. -/
@[grind =]
lemma gabowConjecture_iff :
    GabowConjecture.{u} ↔ ∀ (α : Type u) (M : Matroid α), M.GabowConjectureOn := Iff.rfl

/-- **White's compatible basis exchange conjecture** on a matroid `M` (White 1980): whenever `M`
has finite rank, any two compatible basis pairs `(A, B)` and `(A', B')` are connected by a finite
symmetric basis exchange sequence. -/
def WhiteConjectureOn (M : Matroid α) : Prop :=
  M.RankFinite → ∀ A B A' B' : Set α, M.CompatibleBasePairs A B A' B' →
    ∃ (q : ℕ) (P : Fin (q + 1) → Set α × Set α), M.IsSymmExchangeSeq A B A' B' P

/-- Unfolded definition of `Matroid.WhiteConjectureOn`. -/
lemma whiteConjectureOn_def (M : Matroid α) :
    M.WhiteConjectureOn =
      (M.RankFinite → ∀ A B A' B' : Set α, M.CompatibleBasePairs A B A' B' →
        ∃ (q : ℕ) (P : Fin (q + 1) → Set α × Set α), M.IsSymmExchangeSeq A B A' B' P) :=
  rfl

/-- Logical characterization of `Matroid.WhiteConjectureOn`. -/
@[grind =]
lemma whiteConjectureOn_iff (M : Matroid α) :
    M.WhiteConjectureOn ↔
      (M.RankFinite → ∀ A B A' B' : Set α, M.CompatibleBasePairs A B A' B' →
        ∃ (q : ℕ) (P : Fin (q + 1) → Set α × Set α), M.IsSymmExchangeSeq A B A' B' P) :=
  Iff.rfl

/-- **Global White compatible basis exchange conjecture** in universe `u` (White 1980). -/
def WhiteConjecture : Prop :=
  ∀ (α : Type u) (M : Matroid α), M.WhiteConjectureOn

/-- Unfolded definition of `Matroid.WhiteConjecture`. -/
lemma whiteConjecture_def :
    WhiteConjecture.{u} = ∀ (α : Type u) (M : Matroid α), M.WhiteConjectureOn := rfl

/-- Logical characterization of `Matroid.WhiteConjecture`. -/
@[grind =]
lemma whiteConjecture_iff :
    WhiteConjecture.{u} ↔ ∀ (α : Type u) (M : Matroid α), M.WhiteConjectureOn := Iff.rfl

/-- **Hamidoune's bounded symmetric basis exchange conjecture** on a matroid `M` (recorded in
Cordovil–Moreira 1993): whenever `M` has finite rank, any two compatible basis pairs `(A, B)` and
`(A', B')` are connected by a symmetric basis exchange sequence of length at most `M.rank`. -/
def HamidouneConjectureOn (M : Matroid α) : Prop :=
  M.RankFinite → ∀ A B A' B' : Set α, M.CompatibleBasePairs A B A' B' →
    ∃ (q : ℕ), q ≤ M.rank ∧ ∃ P : Fin (q + 1) → Set α × Set α, M.IsSymmExchangeSeq A B A' B' P

/-- Unfolded definition of `Matroid.HamidouneConjectureOn`. -/
lemma hamidouneConjectureOn_def (M : Matroid α) :
    M.HamidouneConjectureOn =
      (M.RankFinite → ∀ A B A' B' : Set α, M.CompatibleBasePairs A B A' B' →
        ∃ (q : ℕ), q ≤ M.rank ∧
          ∃ P : Fin (q + 1) → Set α × Set α, M.IsSymmExchangeSeq A B A' B' P) :=
  rfl

/-- Logical characterization of `Matroid.HamidouneConjectureOn`. -/
@[grind =]
lemma hamidouneConjectureOn_iff (M : Matroid α) :
    M.HamidouneConjectureOn ↔
      (M.RankFinite → ∀ A B A' B' : Set α, M.CompatibleBasePairs A B A' B' →
        ∃ (q : ℕ), q ≤ M.rank ∧
          ∃ P : Fin (q + 1) → Set α × Set α, M.IsSymmExchangeSeq A B A' B' P) :=
  Iff.rfl

/-- **Hamidoune's bounded symmetric basis exchange conjecture** at rank `r : ℕ` on `M`. -/
def HamidouneConjectureFor (M : Matroid α) (r : ℕ) : Prop :=
  M.RankFinite → M.rank = r → ∀ A B A' B' : Set α, M.CompatibleBasePairs A B A' B' →
    ∃ (q : ℕ), q ≤ r ∧ ∃ P : Fin (q + 1) → Set α × Set α, M.IsSymmExchangeSeq A B A' B' P

/-- Unfolded definition of `Matroid.HamidouneConjectureFor`. -/
lemma hamidouneConjectureFor_def (M : Matroid α) (r : ℕ) :
    M.HamidouneConjectureFor r =
      (M.RankFinite → M.rank = r → ∀ A B A' B' : Set α, M.CompatibleBasePairs A B A' B' →
        ∃ (q : ℕ), q ≤ r ∧
          ∃ P : Fin (q + 1) → Set α × Set α, M.IsSymmExchangeSeq A B A' B' P) :=
  rfl

/-- Logical characterization of `Matroid.HamidouneConjectureFor`. -/
@[grind =]
lemma hamidouneConjectureFor_iff (M : Matroid α) (r : ℕ) :
    M.HamidouneConjectureFor r ↔
      (M.RankFinite → M.rank = r → ∀ A B A' B' : Set α, M.CompatibleBasePairs A B A' B' →
        ∃ (q : ℕ), q ≤ r ∧
          ∃ P : Fin (q + 1) → Set α × Set α, M.IsSymmExchangeSeq A B A' B' P) :=
  Iff.rfl

/-- Specializing `Matroid.HamidouneConjectureOn` to rank `r`. -/
lemma HamidouneConjectureOn.hamidouneConjectureFor {r : ℕ} (h : M.HamidouneConjectureOn) :
    M.HamidouneConjectureFor r := fun hfin hr A B A' B' hcomp ↦ by
  subst hr
  exact h hfin A B A' B' hcomp

/-- `Matroid.HamidouneConjectureOn` holds iff `Matroid.HamidouneConjectureFor r` holds for all
`r : ℕ`. -/
theorem hamidouneConjectureOn_iff_forall_hamidouneConjectureFor (M : Matroid α) :
    M.HamidouneConjectureOn ↔ ∀ r : ℕ, M.HamidouneConjectureFor r :=
  ⟨fun h _ ↦ h.hamidouneConjectureFor,
    fun h hfin A B A' B' hcomp ↦ h M.rank hfin rfl A B A' B' hcomp⟩

/-- **Global Hamidoune bounded symmetric basis exchange conjecture** in universe `u`
(Cordovil–Moreira 1993). -/
def HamidouneConjecture : Prop :=
  ∀ (α : Type u) (M : Matroid α), M.HamidouneConjectureOn

/-- Unfolded definition of `Matroid.HamidouneConjecture`. -/
lemma hamidouneConjecture_def :
    HamidouneConjecture.{u} = ∀ (α : Type u) (M : Matroid α), M.HamidouneConjectureOn := rfl

/-- Logical characterization of `Matroid.HamidouneConjecture`. -/
@[grind =]
lemma hamidouneConjecture_iff :
    HamidouneConjecture.{u} ↔ ∀ (α : Type u) (M : Matroid α), M.HamidouneConjectureOn := Iff.rfl

end OpenConjectures

/-! ### 5. Implications Between Hamidoune, White, and Gabow Conjectures -/

section Implications

universe u

variable {α : Type*} {M : Matroid α}

/-- Hamidoune's conjecture on `M` implies White's conjecture on `M`. -/
theorem HamidouneConjectureOn.whiteConjectureOn (h : M.HamidouneConjectureOn) :
    M.WhiteConjectureOn := fun hfin A B A' B' hcomp ↦ by
  obtain ⟨q, -, P, hP⟩ := h hfin A B A' B' hcomp
  exact ⟨q, P, hP⟩

/-- The global Hamidoune conjecture implies the global White conjecture. -/
theorem HamidouneConjecture.whiteConjecture (h : HamidouneConjecture.{u}) :
    WhiteConjecture.{u} :=
  fun α M ↦ (h α M).whiteConjectureOn

/-- Hamidoune's conjecture at rank `r` implies Gabow's conjecture at rank `r`: any sequence
transforming `(A, B)` to `(B, A)` with `Disjoint A B` has length `q ≥ (A \ B).ncard = r`, forcing
`q = r`. -/
theorem HamidouneConjectureFor.gabowConjectureFor {r : ℕ} (h : M.HamidouneConjectureFor r) :
    M.GabowConjectureFor r := fun hfin hr A B hA hB hdisj ↦ by
  obtain ⟨q, hq_le, P, hP⟩ := h hfin hr A B B A (CompatibleBasePairs.swap_right hA hB)
  have hle : r ≤ q := by
    calc r = M.rank := hr.symm
      _ = A.ncard := hA.ncard_eq_rank.symm
      _ = (A \ B).ncard := by rw [hdisj.sdiff_eq_left]
      _ ≤ q := hP.ncard_sdiff_le
  have hq_eq : q = r := le_antisymm hq_le hle
  subst hq_eq
  exact ⟨P, hP⟩

/-- Hamidoune's conjecture on `M` implies Gabow's conjecture on `M`. -/
theorem HamidouneConjectureOn.gabowConjectureOn (h : M.HamidouneConjectureOn) :
    M.GabowConjectureOn :=
  (gabowConjectureOn_iff_forall_gabowConjectureFor M).mpr
    fun _ ↦ h.hamidouneConjectureFor.gabowConjectureFor

/-- The global Hamidoune conjecture implies the global Gabow conjecture. -/
theorem HamidouneConjecture.gabowConjecture (h : HamidouneConjecture.{u}) :
    GabowConjecture.{u} :=
  fun α M ↦ (h α M).gabowConjectureOn

end Implications

/-! ### 6. Unconditional Low-Rank Cases (`r ≤ 2`) -/

section LowRank

variable {α : Type*}

private lemma isBase_eq_empty_of_rank_zero {M : Matroid α} (hfin : M.RankFinite)
    (hr : M.rank = 0) {B : Set α} (hB : M.IsBase B) : B = ∅ :=
  (ncard_eq_zero hB.finite).mp (hB.ncard_eq_rank.trans hr)

/-- Hamidoune's conjecture holds unconditionally at rank `0` for every matroid `M`. -/
theorem hamidouneConjectureFor_zero (M : Matroid α) : M.HamidouneConjectureFor 0 := by
  intro hfin hr A B A' B' hcomp
  have hA : A = ∅ := isBase_eq_empty_of_rank_zero hfin hr hcomp.1
  have hB : B = ∅ := isBase_eq_empty_of_rank_zero hfin hr hcomp.2.1
  have hA' : A' = ∅ := isBase_eq_empty_of_rank_zero hfin hr hcomp.2.2.1
  have hB' : B' = ∅ := isBase_eq_empty_of_rank_zero hfin hr hcomp.2.2.2.1
  subst hA; subst hB; subst hA'; subst hB'
  exact ⟨0, le_rfl, _, IsSymmExchangeSeq.refl M ∅ ∅⟩

/-- Gabow's conjecture holds unconditionally at rank `0` for every matroid `M`. -/
theorem gabowConjectureFor_zero (M : Matroid α) : M.GabowConjectureFor 0 :=
  (hamidouneConjectureFor_zero M).gabowConjectureFor

private lemma isBase_eq_singleton_of_rank_one {M : Matroid α} (hfin : M.RankFinite)
    (hr : M.rank = 1) {B : Set α} (hB : M.IsBase B) : ∃ x : α, B = {x} :=
  Set.encard_eq_one.mp (by rw [hB.encard_eq_eRank, ← M.cast_rank_eq, hr, Nat.cast_one])

/-- Hamidoune's conjecture holds unconditionally at rank `1` for every matroid `M`. -/
theorem hamidouneConjectureFor_one (M : Matroid α) : M.HamidouneConjectureFor 1 := by
  intro hfin hr A B A' B' hcomp
  obtain ⟨hA, hB, hA', hB', hinter, hunion⟩ := hcomp
  obtain ⟨a, ha⟩ := isBase_eq_singleton_of_rank_one hfin hr hA
  obtain ⟨b, hb⟩ := isBase_eq_singleton_of_rank_one hfin hr hB
  obtain ⟨a', ha'⟩ := isBase_eq_singleton_of_rank_one hfin hr hA'
  obtain ⟨b', hb'⟩ := isBase_eq_singleton_of_rank_one hfin hr hB'
  have hu : ({a} : Set α) ∪ {b} = {a'} ∪ {b'} := by simpa [ha, hb, ha', hb'] using hunion
  have hi : ({a} : Set α) ∩ {b} = {a'} ∩ {b'} := by simpa [ha, hb, ha', hb'] using hinter
  by_cases hab : a = b
  · have ha'_eq : a' = a := by
      have hmem : a' ∈ ({a} : Set α) ∪ {b} := by rw [hu]; exact Or.inl rfl
      rw [← hab, union_self] at hmem
      exact mem_singleton_iff.mp hmem
    have hb'_eq : b' = a := by
      have hmem : b' ∈ ({a} : Set α) ∪ {b} := by rw [hu]; exact Or.inr rfl
      rw [← hab, union_self] at hmem
      exact mem_singleton_iff.mp hmem
    have hAA' : A = A' := by rw [ha, ha', ha'_eq]
    have hBB' : B = B' := by rw [hb, hb', ← hab, hb'_eq]
    rw [← hAA', ← hBB']
    exact ⟨0, Nat.zero_le 1, _, IsSymmExchangeSeq.refl M A B⟩
  · have ha'b' : a' ≠ b' := fun heq ↦ by
      have hmem : a' ∈ ({a} : Set α) ∩ {b} := by rw [hi, heq]; exact ⟨rfl, rfl⟩
      exact hab (hmem.1.symm.trans hmem.2)
    have ha'_mem : a' = a ∨ a' = b := by
      have hmem : a' ∈ ({a} : Set α) ∪ {b} := by rw [hu]; exact Or.inl rfl
      simpa only [mem_union, mem_singleton_iff] using hmem
    have hb'_mem : b' = a ∨ b' = b := by
      have hmem : b' ∈ ({a} : Set α) ∪ {b} := by rw [hu]; exact Or.inr rfl
      simpa only [mem_union, mem_singleton_iff] using hmem
    rcases ha'_mem with ha'_a | ha'_b
    · have hb'_b : b' = b := hb'_mem.resolve_left (fun h ↦ ha'b' (ha'_a.trans h.symm))
      have hAA' : A = A' := by rw [ha, ha', ha'_a]
      have hBB' : B = B' := by rw [hb, hb', hb'_b]
      rw [← hAA', ← hBB']
      exact ⟨0, Nat.zero_le 1, _, IsSymmExchangeSeq.refl M A B⟩
    · have hb'_a : b' = a := hb'_mem.resolve_right (fun h ↦ ha'b' (ha'_b.trans h.symm))
      have hA'B : A' = B := by rw [ha', hb, ha'_b]
      have hB'A : B' = A := by rw [hb', ha, hb'_a]
      refine ⟨1, le_rfl, _, IsSymmExchangeSeq.of_step ?_⟩
      refine ⟨a, ⟨by rw [ha]; exact rfl,
          fun h ↦ hab (by rw [hb] at h; exact mem_singleton_iff.mp h)⟩,
        b, ⟨by rw [hb]; exact rfl,
          fun h ↦ Ne.symm hab (by rw [ha] at h; exact mem_singleton_iff.mp h)⟩,
        ?_, ?_, hA', hB'⟩
      · rw [hA'B, ha, hb, Set.sdiff_self, insert_empty_eq]
      · rw [hB'A, ha, hb, Set.sdiff_self, insert_empty_eq]

/-- Gabow's conjecture holds unconditionally at rank `1` for every matroid `M`. -/
theorem gabowConjectureFor_one (M : Matroid α) : M.GabowConjectureFor 1 :=
  (hamidouneConjectureFor_one M).gabowConjectureFor

private lemma pair_sdiff_left {x y : α} (hxy : x ≠ y) : ({x, y} : Set α) \ {x} = {y} := by
  ext z
  simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
  exact ⟨fun ⟨hz, hzx⟩ ↦ hz.resolve_left hzx, fun hzy ↦ ⟨Or.inr hzy, hzy ▸ hxy.symm⟩⟩

private lemma pair_eq_and_sdiff_of_mem {b₁ b₂ y : α} (hb : b₁ ≠ b₂)
    (hy : y ∈ ({b₁, b₂} : Set α)) :
    ∃ z : α, y ≠ z ∧ ({b₁, b₂} : Set α) = {y, z} ∧ ({b₁, b₂} : Set α) \ {y} = {z} := by
  rcases hy with rfl | rfl
  · exact ⟨b₂, hb, rfl, pair_sdiff_left hb⟩
  · exact ⟨b₁, hb.symm, pair_comm b₁ y,
      by rw [pair_comm]; exact pair_sdiff_left hb.symm⟩

/-- **Gabow's conjecture at rank `2`**: for every matroid `M` of rank `2`, any two disjoint bases
`A` and `B` are connected by a `2`-step symmetric basis exchange sequence transforming `(A, B)` to
`(B, A)`. -/
theorem gabowConjectureFor_two (M : Matroid α) : M.GabowConjectureFor 2 := by
  intro hfin hr A B hA hB hdisj
  obtain ⟨a₁, a₂, ha_ne, rfl⟩ := Set.encard_eq_two.mp
    (by rw [hA.encard_eq_eRank, ← M.cast_rank_eq, hr]; rfl : A.encard = 2)
  obtain ⟨b₁, b₂, hb_ne, rfl⟩ := Set.encard_eq_two.mp
    (by rw [hB.encard_eq_eRank, ← M.cast_rank_eq, hr]; rfl : B.encard = 2)
  have ha₁B : a₁ ∉ ({b₁, b₂} : Set α) :=
    Set.disjoint_left.mp hdisj (mem_insert a₁ {a₂})
  have ha₂B : a₂ ∉ ({b₁, b₂} : Set α) :=
    Set.disjoint_left.mp hdisj (mem_insert_of_mem a₁ rfl)
  obtain ⟨y, ⟨hyB, hyA⟩, hA₁, hB₁⟩ :=
    hA.symmetric_exchange hB ⟨mem_insert a₁ {a₂}, ha₁B⟩
  obtain ⟨z, hyz, hBeq, hBsdiff⟩ := pair_eq_and_sdiff_of_mem hb_ne hyB
  rw [hBeq] at hB ha₁B ha₂B ⊢
  rw [pair_sdiff_left ha_ne] at hA₁
  rw [hBsdiff] at hB₁
  have hy_a₂ : y ≠ a₂ := fun h ↦ hyA (h ▸ mem_insert_of_mem a₁ rfl)
  have ha₂_z : a₂ ≠ z := fun h ↦ ha₂B (h ▸ mem_insert_of_mem y rfl)
  have ha₁_z : a₁ ≠ z := fun h ↦ ha₁B (h ▸ mem_insert_of_mem y rfl)
  refine ⟨![({a₁, a₂}, {y, z}), (insert y {a₂}, insert a₁ {z}), ({y, z}, {a₁, a₂})],
    rfl, rfl, fun i ↦ ?_⟩
  fin_cases i
  · change M.IsSymmExchangeStep {a₁, a₂} {y, z} (insert y {a₂}) (insert a₁ {z})
    exact ⟨a₁, ⟨mem_insert a₁ {a₂}, ha₁B⟩, y, ⟨mem_insert y {z}, hyA⟩,
      by rw [pair_sdiff_left ha_ne], by rw [pair_sdiff_left hyz], hA₁, hB₁⟩
  · change M.IsSymmExchangeStep (insert y {a₂}) (insert a₁ {z}) {y, z} {a₁, a₂}
    refine ⟨a₂, ⟨mem_insert_of_mem y rfl, fun h ↦ h.elim ha_ne.symm fun h' ↦ ha₂_z h'⟩,
      z, ⟨mem_insert_of_mem a₁ rfl, fun h ↦ h.elim hyz.symm fun h' ↦ ha₂_z h'.symm⟩,
      ?_, ?_, hB, hA⟩
    · rw [pair_comm y a₂, pair_sdiff_left hy_a₂.symm, pair_comm z y]
    · rw [pair_comm a₁ z, pair_sdiff_left ha₁_z.symm, pair_comm a₂ a₁]

private lemma exists_pair_of_mem_of_ncard_eq_two {S : Set α} (hfin : S.Finite)
    (hcard : S.ncard = 2) {x : α} (hx : x ∈ S) : ∃ a : α, a ≠ x ∧ S = {x, a} := by
  have hs : (S \ {x}).ncard = 1 := by rw [ncard_sdiff_singleton_of_mem hx, hcard]
  obtain ⟨a, ha_eq⟩ := encard_eq_one.mp (by rw [← hfin.sdiff.cast_ncard_eq, hs]; rfl)
  have ha_mem : a ∈ S \ {x} := by rw [ha_eq]; exact mem_singleton a
  refine ⟨a, ha_mem.2, ?_⟩
  ext z
  refine ⟨fun hz ↦ ?_, fun hz ↦ hz.elim (fun h ↦ h ▸ hx) (fun h ↦ h ▸ ha_mem.1)⟩
  by_cases hzx : z = x
  · exact Or.inl hzx
  · exact Or.inr (mem_singleton_iff.mp (by rw [← ha_eq]; exact ⟨hz, hzx⟩))

private lemma hamidouneConjectureFor_two_of_disjoint_inter_one {M : Matroid α}
    (hfin : M.RankFinite) {A B A' B' : Set α} (hA : M.IsBase A)
    (hA' : M.IsBase A') (hB' : M.IsBase B') (hdisj : Disjoint A B) (hdisj' : Disjoint A' B')
    (hunion : A ∪ B = A' ∪ B') (hcA : A.ncard = 2) (hcA' : A'.ncard = 2)
    (hAA'1 : (A ∩ A').ncard = 1) :
    ∃ (q : ℕ), q ≤ 2 ∧ ∃ P : Fin (q + 1) → Set α × Set α, M.IsSymmExchangeSeq A B A' B' P := by
  have hAsdiff : (A \ A').ncard = 1 := by
    have hsum := ncard_inter_add_ncard_sdiff_eq_ncard A A' hA.finite
    omega
  have hA'sdiff : (A' \ A).ncard = 1 := by
    have hsum := ncard_inter_add_ncard_sdiff_eq_ncard A' A hA'.finite
    rw [inter_comm] at hsum; omega
  obtain ⟨a₂, ha₂_eq⟩ := encard_eq_one.mp (by rw [← hA.finite.sdiff.cast_ncard_eq, hAsdiff]; rfl)
  obtain ⟨b₁, hb₁_eq⟩ := encard_eq_one.mp (by rw [← hA'.finite.sdiff.cast_ncard_eq, hA'sdiff]; rfl)
  have ha₂_mem : a₂ ∈ A \ A' := by rw [ha₂_eq]; exact mem_singleton a₂
  have hb₁_mem : b₁ ∈ A' \ A := by rw [hb₁_eq]; exact mem_singleton b₁
  have ha₂B : a₂ ∉ B := Set.disjoint_left.mp hdisj ha₂_mem.1
  have hb₁B : b₁ ∈ B := by
    have hb₁U : b₁ ∈ A ∪ B := by rw [hunion]; exact Or.inl hb₁_mem.1
    exact hb₁U.resolve_left hb₁_mem.2
  have hA'ins : A' = insert b₁ (A \ {a₂}) := by
    ext x
    by_cases hxa₂ : x = a₂
    · subst hxa₂
      have hne : x ≠ b₁ := fun h ↦ hb₁_mem.2 (h ▸ ha₂_mem.1)
      simp [ha₂_mem.2, hne]
    · by_cases hxb₁ : x = b₁
      · subst hxb₁; simp [hb₁_mem.1]
      · refine ⟨fun hxA' ↦ ?_, fun hx ↦ ?_⟩
        · have hxA : x ∈ A := by
            by_contra hxnA
            exact hxb₁ (mem_singleton_iff.mp (by rw [← hb₁_eq]; exact ⟨hxA', hxnA⟩))
          exact Or.inr ⟨hxA, hxa₂⟩
        · rcases hx with rfl | ⟨hxA, _⟩
          · exact (hxb₁ rfl).elim
          · by_contra hxnA'
            exact hxa₂ (mem_singleton_iff.mp (by rw [← ha₂_eq]; exact ⟨hxA, hxnA'⟩))
  have hB'ins : B' = insert a₂ (B \ {b₁}) := by
    ext x
    by_cases hxa₂ : x = a₂
    · subst hxa₂
      have ha₂U : x ∈ A' ∪ B' := by rw [← hunion]; exact Or.inl ha₂_mem.1
      exact iff_of_true (ha₂U.resolve_left ha₂_mem.2) (mem_insert _ _)
    · by_cases hxb₁ : x = b₁
      · subst hxb₁
        exact iff_of_false (Set.disjoint_left.mp hdisj' hb₁_mem.1)
          (fun h ↦ h.elim hxa₂ (fun h' ↦ h'.2 rfl))
      · have hxA_iff : x ∈ A ↔ x ∈ A' := by
          refine ⟨fun hxA ↦ ?_, fun hxA' ↦ ?_⟩
          · by_contra hxnA'
            exact hxa₂ (mem_singleton_iff.mp (by rw [← ha₂_eq]; exact ⟨hxA, hxnA'⟩))
          · by_contra hxnA
            exact hxb₁ (mem_singleton_iff.mp (by rw [← hb₁_eq]; exact ⟨hxA', hxnA⟩))
        have hxU := Set.ext_iff.mp hunion x
        simp only [mem_union] at hxU
        have hxD : x ∈ A → x ∉ B := fun hx ↦ Set.disjoint_left.mp hdisj hx
        have hxD' : x ∈ A' → x ∉ B' := fun hx ↦ Set.disjoint_left.mp hdisj' hx
        simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff, hxa₂, hxb₁,
          false_or, not_false_eq_true, and_true]
        tauto
  refine ⟨1, by omega, _, IsSymmExchangeSeq.of_step ?_⟩
  exact ⟨a₂, ⟨ha₂_mem.1, ha₂B⟩, b₁, ⟨hb₁B, hb₁_mem.2⟩, hA'ins, hB'ins, hA', hB'⟩

private lemma hamidouneConjectureFor_two_of_disjoint {M : Matroid α} (hfin : M.RankFinite)
    (hr : M.rank = 2) {A B A' B' : Set α} (hA : M.IsBase A) (hB : M.IsBase B)
    (hA' : M.IsBase A') (hB' : M.IsBase B') (hinter : A ∩ B = A' ∩ B')
    (hunion : A ∪ B = A' ∪ B') (hcA : A.ncard = 2) (hcB : B.ncard = 2) (hcA' : A'.ncard = 2)
    (hinter_empty : A ∩ B = ∅) :
    ∃ (q : ℕ), q ≤ 2 ∧ ∃ P : Fin (q + 1) → Set α × Set α, M.IsSymmExchangeSeq A B A' B' P := by
  have hdisj : Disjoint A B := Set.disjoint_iff_inter_eq_empty.mpr hinter_empty
  have hdisj' : Disjoint A' B' := Set.disjoint_iff_inter_eq_empty.mpr (hinter ▸ hinter_empty)
  have hAA'_le : (A ∩ A').ncard ≤ 2 := (ncard_le_ncard inter_subset_left hA.finite).trans_eq hcA
  rcases Nat.lt_or_eq_of_le hAA'_le with hAA'lt | hAA'2
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hAA'lt) with hAA'lt1 | hAA'1
    · have hAA'_empty : A ∩ A' = ∅ := (ncard_eq_zero (hA.finite.inter_of_left A')).mp (by omega)
      have hA'B : A' ⊆ B := fun x hx ↦ by
        have hxU : x ∈ A ∪ B := hunion ▸ Or.inl hx
        exact hxU.elim (fun hxA ↦ (Set.eq_empty_iff_forall_notMem.mp hAA'_empty x
          ⟨hxA, hx⟩).elim) id
      have hA'eq : A' = B := eq_of_subset_of_ncard_le hA'B (hcA'.trans hcB.symm).ge hB.finite
      have hB'eq : B' = A := by
        ext x
        by_cases hxB : x ∈ B
        · have hxA : x ∉ A := fun h ↦ Set.disjoint_left.mp hdisj h hxB
          have hxB' : x ∉ B' := Set.disjoint_left.mp hdisj' (hA'eq ▸ hxB)
          exact iff_of_false hxB' hxA
        · have hxA' : x ∉ A' := fun h ↦ hxB (hA'eq ▸ h)
          have hxU := Set.ext_iff.mp hunion x
          simp only [mem_union, hxB, hxA', or_false, false_or] at hxU
          exact hxU.symm
      obtain ⟨P, hP⟩ := gabowConjectureFor_two M hfin hr A B hA hB hdisj
      rw [hA'eq, hB'eq]
      exact ⟨2, le_rfl, P, hP⟩
    · exact hamidouneConjectureFor_two_of_disjoint_inter_one hfin hA hA' hB' hdisj hdisj' hunion
        hcA hcA' hAA'1
  · have hAA' : A = A' :=
      (eq_of_subset_of_ncard_le inter_subset_left (by rw [hAA'2, hcA]) hA.finite).symm.trans
        (eq_of_subset_of_ncard_le inter_subset_right (by rw [hAA'2, hcA']) hA'.finite)
    have hBB' : B = B' := by
      ext x
      by_cases hxA : x ∈ A
      · have hxB : x ∉ B := Set.disjoint_left.mp hdisj hxA
        have hxB' : x ∉ B' := Set.disjoint_left.mp hdisj' (hAA' ▸ hxA)
        exact iff_of_false hxB hxB'
      · have hxA' : x ∉ A' := fun h ↦ hxA (hAA' ▸ h)
        have hxU := Set.ext_iff.mp hunion x
        simp only [mem_union, hxA, hxA', false_or] at hxU
        exact hxU
    rw [← hAA', ← hBB']
    exact ⟨0, Nat.zero_le 2, _, IsSymmExchangeSeq.refl M A B⟩

private lemma hamidouneConjectureFor_two_of_inter_one {M : Matroid α} (hfin : M.RankFinite)
    {A B A' B' : Set α} (hA : M.IsBase A) (hB : M.IsBase B) (hA' : M.IsBase A')
    (hB' : M.IsBase B') (hinter : A ∩ B = A' ∩ B') (hunion : A ∪ B = A' ∪ B')
    (hcA : A.ncard = 2) (hcB : B.ncard = 2) (hcA' : A'.ncard = 2) (hcB' : B'.ncard = 2)
    (h1 : (A ∩ B).ncard = 1) :
    ∃ (q : ℕ), q ≤ 2 ∧ ∃ P : Fin (q + 1) → Set α × Set α, M.IsSymmExchangeSeq A B A' B' P := by
  obtain ⟨x, hx_eq⟩ := encard_eq_one.mp
    (by rw [← (hA.finite.inter_of_left B).cast_ncard_eq, h1]; rfl)
  have hxI : x ∈ A ∩ B := by rw [hx_eq]; exact mem_singleton x
  have hxI' : x ∈ A' ∩ B' := by rw [← hinter, hx_eq]; exact mem_singleton x
  obtain ⟨a, hax, hA_pair⟩ := exists_pair_of_mem_of_ncard_eq_two hA.finite hcA hxI.1
  obtain ⟨b, hbx, hB_pair⟩ := exists_pair_of_mem_of_ncard_eq_two hB.finite hcB hxI.2
  obtain ⟨a', ha'x, hA'_pair⟩ := exists_pair_of_mem_of_ncard_eq_two hA'.finite hcA' hxI'.1
  obtain ⟨b', hb'x, hB'_pair⟩ := exists_pair_of_mem_of_ncard_eq_two hB'.finite hcB' hxI'.2
  have ha'b' : a' ≠ b' := fun h ↦ by
    have ha'I : a' ∈ A' ∩ B' := ⟨hA'_pair ▸ mem_insert_of_mem x rfl,
      hB'_pair ▸ h ▸ mem_insert_of_mem x rfl⟩
    rw [← hinter, hx_eq] at ha'I
    exact ha'x ha'I
  have ha'mem : a' = a ∨ a' = b := by
    have hmem : a' ∈ A ∪ B := hunion ▸ Or.inl (hA'_pair ▸ mem_insert_of_mem x rfl)
    rw [hA_pair, hB_pair] at hmem
    rcases hmem with (h | h) | (h | h)
    · exact (ha'x h).elim
    · exact Or.inl h
    · exact (ha'x h).elim
    · exact Or.inr h
  have hb'mem : b' = a ∨ b' = b := by
    have hmem : b' ∈ A ∪ B := hunion ▸ Or.inr (hB'_pair ▸ mem_insert_of_mem x rfl)
    rw [hA_pair, hB_pair] at hmem
    rcases hmem with (h | h) | (h | h)
    · exact (hb'x h).elim
    · exact Or.inl h
    · exact (hb'x h).elim
    · exact Or.inr h
  rcases ha'mem with ha'_a | ha'_b
  · have hb'_b : b' = b := hb'mem.resolve_left (fun h ↦ ha'b' (ha'_a.trans h.symm))
    have hAA' : A = A' := by rw [hA_pair, hA'_pair, ha'_a]
    have hBB' : B = B' := by rw [hB_pair, hB'_pair, hb'_b]
    rw [← hAA', ← hBB']
    exact ⟨0, Nat.zero_le 2, _, IsSymmExchangeSeq.refl M A B⟩
  · have hb'_a : b' = a := hb'mem.resolve_right (fun h ↦ ha'b' (ha'_b.trans h.symm))
    have hA'B : A' = B := by rw [hA'_pair, ha'_b, hB_pair]
    have hB'A : B' = A := by rw [hB'_pair, hb'_a, hA_pair]
    refine ⟨1, by omega, _, IsSymmExchangeSeq.of_step ?_⟩
    refine ⟨a, ⟨hA_pair ▸ mem_insert_of_mem x rfl, fun haB ↦
        hax (by rw [← mem_singleton_iff, ← hx_eq]; exact ⟨hA_pair ▸ Or.inr rfl, haB⟩)⟩,
      b, ⟨hB_pair ▸ mem_insert_of_mem x rfl, fun hbA ↦
        hbx (by rw [← mem_singleton_iff, ← hx_eq]; exact ⟨hbA, hB_pair ▸ Or.inr rfl⟩)⟩,
      ?_, ?_, hA', hB'⟩
    · rw [hA'B, hA_pair, hB_pair, pair_comm x a, pair_sdiff_left hax, pair_comm b x]
    · rw [hB'A, hB_pair, hA_pair, pair_comm x b, pair_sdiff_left hbx, pair_comm a x]

/-- **Hamidoune's conjecture at rank `2`**: for every matroid `M` of rank `2`, any two compatible
basis pairs `(A, B)` and `(A', B')` are connected by a symmetric basis exchange sequence of length
at most `2`. -/
theorem hamidouneConjectureFor_two (M : Matroid α) : M.HamidouneConjectureFor 2 := by
  intro hfin hr A B A' B' hcomp
  obtain ⟨hA, hB, hA', hB', hinter, hunion⟩ := hcomp
  have hcA : A.ncard = 2 := hA.ncard_eq_rank.trans hr
  have hcB : B.ncard = 2 := hB.ncard_eq_rank.trans hr
  have hcA' : A'.ncard = 2 := hA'.ncard_eq_rank.trans hr
  have hcB' : B'.ncard = 2 := hB'.ncard_eq_rank.trans hr
  have hAB_le : (A ∩ B).ncard ≤ 2 := (ncard_le_ncard inter_subset_left hA.finite).trans_eq hcA
  rcases Nat.lt_or_eq_of_le hAB_le with hlt | h2
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt1 | h1
    · have hinter_empty : A ∩ B = ∅ := (ncard_eq_zero (hA.finite.inter_of_left B)).mp (by omega)
      exact hamidouneConjectureFor_two_of_disjoint hfin hr hA hB hA' hB' hinter hunion hcA hcB hcA'
        hinter_empty
    · exact hamidouneConjectureFor_two_of_inter_one hfin hA hB hA' hB' hinter hunion hcA hcB hcA'
        hcB' h1
  · have hAB : A = B :=
      (eq_of_subset_of_ncard_le inter_subset_left (by rw [h2, hcA]) hA.finite).symm.trans
        (eq_of_subset_of_ncard_le inter_subset_right (by rw [h2, hcB]) hB.finite)
    have hA'B' : A' = B' :=
      (eq_of_subset_of_ncard_le inter_subset_left
          (by rw [← hinter, h2, hcA']) hA'.finite).symm.trans
        (eq_of_subset_of_ncard_le inter_subset_right
          (by rw [← hinter, h2, hcB']) hB'.finite)
    have hAA' : A = A' := by
      have hu := hunion
      rwa [← hAB, ← hA'B', union_self, union_self] at hu
    have hBB' : B = B' := by rw [← hAB, hAA', hA'B']
    rw [← hAA', ← hBB']
    exact ⟨0, Nat.zero_le 2, _, IsSymmExchangeSeq.refl M A B⟩

end LowRank

/-! ### 7. Concrete Non-Vacuity and Sharpness Witnesses on `unif 2 4` -/

section Witnesses

private lemma unif_two_four_isBase_pair {a b : Fin 4} (hab : a ≠ b) :
    (unif 2 4).IsBase ({a, b} : Set (Fin 4)) := by
  simp [unif_isBase_iff (by omega : 2 ≤ 4), encard_pair hab]

/-- Positive non-vacuity witness on `unif 2 4`: an explicit `2`-step symmetric basis exchange
sequence transforming `({0, 1}, {2, 3})` to `({2, 3}, {0, 1})`. -/
theorem unif_two_four_isSymmExchangeSeq_witness :
    (unif 2 4).IsSymmExchangeSeq ({0, 1} : Set (Fin 4)) {2, 3} {2, 3} {0, 1}
      ![({0, 1}, {2, 3}), ({0, 2}, {1, 3}), ({2, 3}, {0, 1})] := by
  refine ⟨rfl, rfl, fun i ↦ ?_⟩
  fin_cases i
  · dsimp only
    refine ⟨1, ⟨by simp, by simp [Fin.ext_iff]⟩, 2, ⟨by simp, by simp [Fin.ext_iff]⟩, ?_, ?_,
      unif_two_four_isBase_pair (by decide), unif_two_four_isBase_pair (by decide)⟩
    · ext x; fin_cases x <;> simp [Fin.ext_iff]
    · ext x; fin_cases x <;> simp [Fin.ext_iff]
  · dsimp only
    refine ⟨0, ⟨by simp, by simp [Fin.ext_iff]⟩, 3, ⟨by simp, by simp [Fin.ext_iff]⟩, ?_, ?_,
      unif_two_four_isBase_pair (by decide), unif_two_four_isBase_pair (by decide)⟩
    · ext x; fin_cases x <;> simp [Fin.ext_iff]
    · ext x; fin_cases x <;> simp [Fin.ext_iff]

/-- Length sharpness on `unif 2 4`: no symmetric basis exchange sequence of length `q < 2`
transforms `({0, 1}, {2, 3})` to `({2, 3}, {0, 1})`. -/
theorem unif_two_four_not_isSymmExchangeSeq_of_lt_two {q : ℕ} (hq : q < 2)
    (P : Fin (q + 1) → Set (Fin 4) × Set (Fin 4)) :
    ¬ (unif 2 4).IsSymmExchangeSeq ({0, 1} : Set (Fin 4)) {2, 3} {2, 3} {0, 1} P := by
  intro hP
  have hle := hP.ncard_sdiff_le
  have hsdiff : ({0, 1} : Set (Fin 4)) \ {2, 3} = {0, 1} := by
    ext x; fin_cases x <;> simp [Fin.ext_iff]
  rw [hsdiff, ncard_pair (by decide : (0 : Fin 4) ≠ 1)] at hle
  omega

/-- Compatibility sharpness on `unif 2 4`: `{0, 1}`, `{2, 3}`, and `{0, 2}` are bases of
`unif 2 4`, yet the incompatible basis pairs `({0, 1}, {2, 3})` and `({0, 1}, {0, 2})` admit no
symmetric basis exchange sequence of any length. -/
theorem unif_two_four_not_isSymmExchangeSeq_incompatible :
    (unif 2 4).IsBase ({0, 1} : Set (Fin 4)) ∧
      (unif 2 4).IsBase ({2, 3} : Set (Fin 4)) ∧
      (unif 2 4).IsBase ({0, 2} : Set (Fin 4)) ∧
      ¬ ∃ (q : ℕ) (P : Fin (q + 1) → Set (Fin 4) × Set (Fin 4)),
        (unif 2 4).IsSymmExchangeSeq ({0, 1} : Set (Fin 4)) {2, 3} {0, 1} {0, 2} P := by
  have h01 := unif_two_four_isBase_pair (by decide : (0 : Fin 4) ≠ 1)
  have h23 := unif_two_four_isBase_pair (by decide : (2 : Fin 4) ≠ 3)
  have h02 := unif_two_four_isBase_pair (by decide : (0 : Fin 4) ≠ 2)
  refine ⟨h01, h23, h02, ?_⟩
  rintro ⟨q, P, hP⟩
  have hcomp := hP.compatibleBasePairs h01 h23
  have hmem : (0 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) ∩ {0, 2} := by simp
  rw [← hcomp.2.2.2.2.1] at hmem
  simp at hmem

end Witnesses

end Matroid
