module

public import PaperLib.Combinatorics.LatinSquare.Basic
public import PaperLib.Combinatorics.LatinSquare.CriticalSet
public import PaperLib.Combinatorics.LatinSquare.LatinTrade
public import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Hierarchy of Strong, Semi-Strong, Near-Strong, Weak, and Totally Weak Critical Sets

Classification of critical sets and uniquely completable (defining) sets of Latin squares via
sequential forcing rules: cell insertion, strongly forced and forced entries (Bate--van Rees and
Keedwell), arrays of alternatives, `Equiv.Perm (Fin 3)` conjugate arrays, iterative forcing-out
reduction with fixed-point and completion-soundness theorems, semi-forced entries, near-strong
uniquely completable sets, Bedford--Whitehouse totally weak defining sets, and small-order
witnesses. All results are proved under standard Lean axioms.
-/

public section

namespace LatinSquare

/-! ### Cell insertion -/

section CellInsertion
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β]

/-- Insert symbol `s₀` into cell `(r₀, c₀)` of a partial array `P : α → β → Option γ`. -/
def insertCell (P : α → β → Option γ) (r₀ : α) (c₀ : β) (s₀ : γ) : α → β → Option γ :=
  fun r c ↦ if r = r₀ ∧ c = c₀ then some s₀ else P r c

/-- Definitional unfolding of `LatinSquare.insertCell`. -/
lemma insertCell_def (P : α → β → Option γ) (r₀ : α) (c₀ : β) (s₀ : γ) :
    insertCell P r₀ c₀ s₀ = fun r c ↦ if r = r₀ ∧ c = c₀ then some s₀ else P r c := by rfl

/-- Evaluating `insertCell P r₀ c₀ s₀` at `(r, c)`. -/
@[simp, grind =]
lemma insertCell_apply (P : α → β → Option γ) (r₀ : α) (c₀ : β) (s₀ : γ) (r : α) (c : β) :
    insertCell P r₀ c₀ s₀ r c = if r = r₀ ∧ c = c₀ then some s₀ else P r c := by rfl

/-- Evaluating `insertCell P r₀ c₀ s₀` at `(r₀, c₀)` returns `some s₀`. -/
theorem insertCell_self (P : α → β → Option γ) (r₀ : α) (c₀ : β) (s₀ : γ) :
    insertCell P r₀ c₀ s₀ r₀ c₀ = some s₀ := by simp [insertCell_apply]

/-- Evaluating `insertCell P r₀ c₀ s₀` at any cell `(r, c) ≠ (r₀, c₀)` returns `P r c`. -/
theorem insertCell_ne (P : α → β → Option γ) {r₀ r : α} {c₀ c : β} (s₀ : γ)
    (h : (r, c) ≠ (r₀, c₀)) : insertCell P r₀ c₀ s₀ r c = P r c := by
  rw [insertCell_apply]; exact ite_eq_right_iff.mpr fun hrc ↦ absurd (Prod.ext hrc.1 hrc.2) h

/-- Inserting a symbol into an empty cell produces a partial array refining `P`. -/
theorem partialRefines_insertCell_of_none {P : α → β → Option γ} {r₀ : α} {c₀ : β} (s₀ : γ)
    (hnone : P r₀ c₀ = none) : PartialRefines P (insertCell P r₀ c₀ s₀) := by
  rw [partialRefines_iff]; intro r c s hs; rw [insertCell_apply]
  split_ifs with hrc
  · rcases hrc with ⟨rfl, rfl⟩; rw [hnone] at hs; cases hs
  · exact hs

/-- If `L` extends `P` and `L r₀ c₀ = s₀`, then `L` extends `insertCell P r₀ c₀ s₀`. -/
theorem partialExtends_insertCell {P : α → β → Option γ} {L : α → β → γ} {r₀ : α} {c₀ : β}
    {s₀ : γ} (hExt : PartialExtends P L) (hL : L r₀ c₀ = s₀) :
    PartialExtends (insertCell P r₀ c₀ s₀) L := by
  rw [partialExtends_iff] at hExt ⊢; intro r c s hs; rw [insertCell_apply] at hs
  split_ifs at hs with hrc
  · rcases hrc with ⟨rfl, rfl⟩; cases hs; exact hL
  · exact hExt r c s hs

/-- Inserting `s₀` into `(r₀, c₀)` preserves `IsPartialLatinSquare` iff `s₀` does not already
appear in row `r₀` (outside `c₀`) or column `c₀` (outside `r₀`). -/
theorem isPartialLatinSquare_insertCell_iff {P : α → β → Option γ} (hP : IsPartialLatinSquare P)
    (r₀ : α) (c₀ : β) (s₀ : γ) :
    IsPartialLatinSquare (insertCell P r₀ c₀ s₀) ↔
      (∀ c : β, c ≠ c₀ → P r₀ c ≠ some s₀) ∧ (∀ r : α, r ≠ r₀ → P r c₀ ≠ some s₀) := by
  rw [isPartialLatinSquare_iff] at hP ⊢
  constructor
  · intro ⟨hrow, hcol⟩
    refine ⟨fun c hc hPc ↦ hc ?_, fun r hr hPr ↦ hr ?_⟩
    · apply hrow r₀ c c₀ s₀
      · rw [insertCell_ne P s₀ (fun h ↦ hc (congrArg Prod.snd h))]; exact hPc
      · exact insertCell_self P r₀ c₀ s₀
    · apply hcol c₀ r r₀ s₀
      · rw [insertCell_ne P s₀ (fun h ↦ hr (congrArg Prod.fst h))]; exact hPr
      · exact insertCell_self P r₀ c₀ s₀
  · intro ⟨hrow, hcol⟩
    refine ⟨fun r c₁ c₂ s h₁ h₂ ↦ ?_, fun c r₁ r₂ s h₁ h₂ ↦ ?_⟩
    · rw [insertCell_apply] at h₁ h₂; split_ifs at h₁ h₂ with h₁' h₂' h₂'
      · exact h₁'.2.trans h₂'.2.symm
      · cases h₁; by_contra; exact hrow c₂ (fun h ↦ h₂' ⟨h₁'.1, h⟩) (h₁'.1 ▸ h₂)
      · cases h₂; by_contra; exact hrow c₁ (fun h ↦ h₁' ⟨h₂'.1, h⟩) (h₂'.1 ▸ h₁)
      · exact hP.1 r c₁ c₂ s h₁ h₂
    · rw [insertCell_apply] at h₁ h₂; split_ifs at h₁ h₂ with h₁' h₂' h₂'
      · exact h₁'.1.trans h₂'.1.symm
      · cases h₁; by_contra; exact hcol r₂ (fun h ↦ h₂' ⟨h, h₁'.2⟩) (h₁'.2 ▸ h₂)
      · cases h₂; by_contra; exact hcol r₁ (fun h ↦ h₁' ⟨h, h₂'.2⟩) (h₂'.2 ▸ h₁)
      · exact hP.2 c r₁ r₂ s h₁ h₂

/-- Inserting a symbol into `(r₀, c₀)` adds `(r₀, c₀)` to `filledCells P`. -/
theorem filledCells_insertCell [Fintype α] [Fintype β] (P : α → β → Option γ)
    (r₀ : α) (c₀ : β) (s₀ : γ) :
    filledCells (insertCell P r₀ c₀ s₀) = insert (r₀, c₀) (filledCells P) := by
  ext ⟨r, c⟩; simp only [mem_filledCells_iff, insertCell_apply, Finset.mem_insert, Prod.mk.injEq]
  split_ifs with h <;> simp [h]

/-- Inserting a symbol into an empty cell increments `filledCellCount P` by `1`. -/
theorem filledCellCount_insertCell_of_none [Fintype α] [Fintype β] {P : α → β → Option γ}
    {r₀ : α} {c₀ : β} (s₀ : γ) (hnone : P r₀ c₀ = none) :
    filledCellCount (insertCell P r₀ c₀ s₀) = filledCellCount P + 1 := by
  rw [filledCellCount_def, filledCells_insertCell, Finset.card_insert_of_notMem]
  · rfl
  · simp [mem_filledCells_iff, hnone]

end CellInsertion

/-! ### Forced entries and the strong / semi-strong / weak / totally weak hierarchy -/

section ForcedHierarchy
variable {α : Type*}

/-- Cell `(r, c)` is strongly forced to take symbol `s` in `P` if `P r c = none` and inserting
any other symbol `s' ≠ s` violates `IsPartialLatinSquare`. -/
def IsStrongForced [DecidableEq α] (P : α → α → Option α) (r c s : α) : Prop :=
  P r c = none ∧ ∀ s' : α, s' ≠ s → ¬ IsPartialLatinSquare (insertCell P r c s')

/-- Definitional unfolding of `LatinSquare.IsStrongForced`. -/
lemma isStrongForced_def [DecidableEq α] (P : α → α → Option α) (r c s : α) :
    IsStrongForced P r c s =
      (P r c = none ∧ ∀ s' : α, s' ≠ s → ¬ IsPartialLatinSquare (insertCell P r c s')) := by rfl

/-- Unfolding characterization of `LatinSquare.IsStrongForced`. -/
@[simp] lemma isStrongForced_iff [DecidableEq α] {P : α → α → Option α} {r c s : α} :
    IsStrongForced P r c s ↔
      P r c = none ∧ ∀ s' : α, s' ≠ s → ¬ IsPartialLatinSquare (insertCell P r c s') := Iff.rfl

/-- For a partial Latin square `P`, `IsStrongForced P r c s` holds iff `P r c = none` and every
other symbol `s' ≠ s` already appears in column `c` or row `r`. -/
theorem isStrongForced_iff_of_isPartialLatinSquare [DecidableEq α] {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (r c s : α) :
    IsStrongForced P r c s ↔
      P r c = none ∧
        ∀ s' : α, s' ≠ s →
          (∃ z : α, z ≠ r ∧ P z c = some s') ∨ (∃ z : α, z ≠ c ∧ P r z = some s') := by
  rw [isStrongForced_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun s' _ ↦ ?_
  rw [isPartialLatinSquare_insertCell_iff hP r c s', not_and_or]; push Not; exact or_comm

/-- Cell `(r, c)` is forced to take symbol `s` in `P` (Bate--van Rees / Keedwell) if `P r c = none`
and one of the three conjugate elimination conditions holds across rows, columns, or symbols. -/
def IsForcedEntry (P : α → α → Option α) (r c s : α) : Prop :=
  P r c = none ∧
    ((∀ r' ≠ r, (∃ z ≠ c, P r' z = some s) ∨ (∃ z ≠ s, P r' c = some z)) ∨
     (∀ c' ≠ c, (∃ z ≠ r, P z c' = some s) ∨ (∃ z ≠ s, P r c' = some z)) ∨
     (∀ s' ≠ s, (∃ z ≠ r, P z c = some s') ∨ (∃ z ≠ c, P r z = some s')))

/-- Definitional unfolding of `LatinSquare.IsForcedEntry`. -/
lemma isForcedEntry_def (P : α → α → Option α) (r c s : α) :
    IsForcedEntry P r c s =
      (P r c = none ∧
        ((∀ r' ≠ r, (∃ z ≠ c, P r' z = some s) ∨ (∃ z ≠ s, P r' c = some z)) ∨
         (∀ c' ≠ c, (∃ z ≠ r, P z c' = some s) ∨ (∃ z ≠ s, P r c' = some z)) ∨
         (∀ s' ≠ s, (∃ z ≠ r, P z c = some s') ∨ (∃ z ≠ c, P r z = some s')))) := by rfl

/-- Unfolding characterization of `LatinSquare.IsForcedEntry`. -/
@[simp] lemma isForcedEntry_iff {P : α → α → Option α} {r c s : α} :
    IsForcedEntry P r c s ↔
      P r c = none ∧
        ((∀ r' ≠ r, (∃ z ≠ c, P r' z = some s) ∨ (∃ z ≠ s, P r' c = some z)) ∨
         (∀ c' ≠ c, (∃ z ≠ r, P z c' = some s) ∨ (∃ z ≠ s, P r c' = some z)) ∨
         (∀ s' ≠ s, (∃ z ≠ r, P z c = some s') ∨ (∃ z ≠ c, P r z = some s'))) := Iff.rfl

/-- Every strongly forced entry of a partial Latin square is a forced entry. -/
theorem IsStrongForced.isForcedEntry [DecidableEq α] {P : α → α → Option α} {r c s : α}
    (hP : IsPartialLatinSquare P) (h : IsStrongForced P r c s) : IsForcedEntry P r c s := by
  rw [isStrongForced_iff_of_isPartialLatinSquare hP] at h; exact ⟨h.1, Or.inr (Or.inr h.2)⟩

/-- `C` is a strong critical set of `L` if it is a critical set of `L` completing to `L` by
`|α|^2 - |C|` strongly forced single-cell insertions. -/
def IsStrongCriticalSet [Fintype α] [DecidableEq α]
    (C : α → α → Option α) (L : LatinSquare α) : Prop :=
  IsCriticalSet C L ∧
    ∃ (m : ℕ) (P : Fin (m + 1) → α → α → Option α),
      m = Fintype.card α ^ 2 - filledCellCount C ∧ P 0 = C ∧
      P (Fin.last m) = (fun r c ↦ some (L r c)) ∧
      ∀ k : Fin m, ∃ r c, P k.succ = insertCell (P k.castSucc) r c (L r c) ∧
        IsStrongForced (P k.castSucc) r c (L r c)

/-- Definitional unfolding of `LatinSquare.IsStrongCriticalSet`. -/
lemma isStrongCriticalSet_def [Fintype α] [DecidableEq α]
    (C : α → α → Option α) (L : LatinSquare α) :
    IsStrongCriticalSet C L =
      (IsCriticalSet C L ∧
        ∃ (m : ℕ) (P : Fin (m + 1) → α → α → Option α),
          m = Fintype.card α ^ 2 - filledCellCount C ∧ P 0 = C ∧
          P (Fin.last m) = (fun r c ↦ some (L r c)) ∧
          ∀ k : Fin m, ∃ r c, P k.succ = insertCell (P k.castSucc) r c (L r c) ∧
            IsStrongForced (P k.castSucc) r c (L r c)) := by rfl

/-- Unfolding characterization of `LatinSquare.IsStrongCriticalSet`. -/
@[simp] lemma isStrongCriticalSet_iff [Fintype α] [DecidableEq α]
    {C : α → α → Option α} {L : LatinSquare α} :
    IsStrongCriticalSet C L ↔
      IsCriticalSet C L ∧
        ∃ (m : ℕ) (P : Fin (m + 1) → α → α → Option α),
          m = Fintype.card α ^ 2 - filledCellCount C ∧ P 0 = C ∧
          P (Fin.last m) = (fun r c ↦ some (L r c)) ∧
          ∀ k : Fin m, ∃ r c, P k.succ = insertCell (P k.castSucc) r c (L r c) ∧
            IsStrongForced (P k.castSucc) r c (L r c) := Iff.rfl

/-- `C` is a semi-strong critical set of `L` if it is a critical set of `L` completing to `L` by
`|α|^2 - |C|` forced single-cell insertions. -/
def IsSemiStrongCriticalSet [Fintype α] [DecidableEq α]
    (C : α → α → Option α) (L : LatinSquare α) : Prop :=
  IsCriticalSet C L ∧
    ∃ (m : ℕ) (P : Fin (m + 1) → α → α → Option α),
      m = Fintype.card α ^ 2 - filledCellCount C ∧ P 0 = C ∧
      P (Fin.last m) = (fun r c ↦ some (L r c)) ∧
      ∀ k : Fin m, ∃ r c, P k.succ = insertCell (P k.castSucc) r c (L r c) ∧
        IsForcedEntry (P k.castSucc) r c (L r c)

/-- Definitional unfolding of `LatinSquare.IsSemiStrongCriticalSet`. -/
lemma isSemiStrongCriticalSet_def [Fintype α] [DecidableEq α]
    (C : α → α → Option α) (L : LatinSquare α) :
    IsSemiStrongCriticalSet C L =
      (IsCriticalSet C L ∧
        ∃ (m : ℕ) (P : Fin (m + 1) → α → α → Option α),
          m = Fintype.card α ^ 2 - filledCellCount C ∧ P 0 = C ∧
          P (Fin.last m) = (fun r c ↦ some (L r c)) ∧
          ∀ k : Fin m, ∃ r c, P k.succ = insertCell (P k.castSucc) r c (L r c) ∧
            IsForcedEntry (P k.castSucc) r c (L r c)) := by rfl

/-- Unfolding characterization of `LatinSquare.IsSemiStrongCriticalSet`. -/
@[simp] lemma isSemiStrongCriticalSet_iff [Fintype α] [DecidableEq α]
    {C : α → α → Option α} {L : LatinSquare α} :
    IsSemiStrongCriticalSet C L ↔
      IsCriticalSet C L ∧
        ∃ (m : ℕ) (P : Fin (m + 1) → α → α → Option α),
          m = Fintype.card α ^ 2 - filledCellCount C ∧ P 0 = C ∧
          P (Fin.last m) = (fun r c ↦ some (L r c)) ∧
          ∀ k : Fin m, ∃ r c, P k.succ = insertCell (P k.castSucc) r c (L r c) ∧
            IsForcedEntry (P k.castSucc) r c (L r c) := Iff.rfl

/-- `C` is a weak critical set of `L` if it is a critical set of `L` that is not semi-strong. -/
def IsWeakCriticalSet [Fintype α] [DecidableEq α]
    (C : α → α → Option α) (L : LatinSquare α) : Prop :=
  IsCriticalSet C L ∧ ¬ IsSemiStrongCriticalSet C L

/-- Definitional unfolding of `LatinSquare.IsWeakCriticalSet`. -/
lemma isWeakCriticalSet_def [Fintype α] [DecidableEq α]
    (C : α → α → Option α) (L : LatinSquare α) :
    IsWeakCriticalSet C L = (IsCriticalSet C L ∧ ¬ IsSemiStrongCriticalSet C L) := by rfl

/-- Unfolding characterization of `LatinSquare.IsWeakCriticalSet`. -/
@[simp] lemma isWeakCriticalSet_iff [Fintype α] [DecidableEq α]
    {C : α → α → Option α} {L : LatinSquare α} :
    IsWeakCriticalSet C L ↔ IsCriticalSet C L ∧ ¬ IsSemiStrongCriticalSet C L := Iff.rfl

/-- `C` is a totally weak critical set of `L` if it is a critical set of `L` with no forced
entries. -/
def IsTotallyWeakCriticalSet [DecidableEq α]
    (C : α → α → Option α) (L : LatinSquare α) : Prop :=
  IsCriticalSet C L ∧ ∀ r c : α, C r c = none → ¬ IsForcedEntry C r c (L r c)

/-- Definitional unfolding of `LatinSquare.IsTotallyWeakCriticalSet`. -/
lemma isTotallyWeakCriticalSet_def [DecidableEq α]
    (C : α → α → Option α) (L : LatinSquare α) :
    IsTotallyWeakCriticalSet C L =
      (IsCriticalSet C L ∧ ∀ r c : α, C r c = none → ¬ IsForcedEntry C r c (L r c)) := by rfl

/-- Unfolding characterization of `LatinSquare.IsTotallyWeakCriticalSet`. -/
@[simp] lemma isTotallyWeakCriticalSet_iff [DecidableEq α]
    {C : α → α → Option α} {L : LatinSquare α} :
    IsTotallyWeakCriticalSet C L ↔
      IsCriticalSet C L ∧ ∀ r c : α, C r c = none → ¬ IsForcedEntry C r c (L r c) := Iff.rfl

private lemma partialExtends_chain [DecidableEq α] {m : ℕ}
    {P : Fin (m + 1) → α → α → Option α} {L : LatinSquare α}
    (h0 : PartialExtends (P 0) L)
    (hstep : ∀ k : Fin m, ∃ r c, P k.succ = insertCell (P k.castSucc) r c (L r c)) :
    ∀ k : Fin (m + 1), PartialExtends (P k) L := by
  intro k; refine Fin.induction h0 (fun j ih ↦ ?_) k
  obtain ⟨r, c, hrc⟩ := hstep j; rw [hrc]; exact partialExtends_insertCell ih rfl

/-- Every strong critical set is a semi-strong critical set. -/
theorem IsStrongCriticalSet.isSemiStrongCriticalSet [Fintype α] [DecidableEq α]
    {C : α → α → Option α} {L : LatinSquare α} (h : IsStrongCriticalSet C L) :
    IsSemiStrongCriticalSet C L := by
  obtain ⟨hCrit, m, P, hm, h0, hlast, hstep⟩ := h
  have hExt := partialExtends_chain (h0.symm ▸ (isDefiningSet_iff.mp hCrit.isDefiningSet).2.1)
    fun k ↦ let ⟨r, c, hrc, _⟩ := hstep k; ⟨r, c, hrc⟩
  refine ⟨hCrit, m, P, hm, h0, hlast, fun k ↦ ?_⟩
  obtain ⟨r, c, hrc, hsf⟩ := hstep k
  exact ⟨r, c, hrc, hsf.isForcedEntry (isPartialLatinSquare_of_partialExtends L (hExt k.castSucc))⟩

/-- A critical set is weak iff it is neither strong nor semi-strong. -/
theorem isWeakCriticalSet_iff_not_strong_and_not_semiStrong [Fintype α] [DecidableEq α]
    {C : α → α → Option α} {L : LatinSquare α} :
    IsWeakCriticalSet C L ↔
      IsCriticalSet C L ∧ ¬ IsStrongCriticalSet C L ∧ ¬ IsSemiStrongCriticalSet C L := by
  rw [isWeakCriticalSet_iff]
  exact ⟨fun ⟨hC, hns⟩ ↦ ⟨hC, fun hs ↦ hns hs.isSemiStrongCriticalSet, hns⟩,
    fun ⟨hC, _, hns⟩ ↦ ⟨hC, hns⟩⟩

/-- Every critical set of a Latin square on a nonempty carrier leaves at least one cell empty. -/
theorem IsCriticalSet.exists_none [Nonempty α] [DecidableEq α]
    {C : α → α → Option α} {L : LatinSquare α} (hCrit : IsCriticalSet C L) :
    ∃ r c : α, C r c = none := by
  by_contra h; push Not at h; obtain ⟨r₀⟩ := ‹Nonempty α›
  obtain ⟨L', hne, hExt'⟩ :=
    (isCriticalSet_iff.mp hCrit).2 r₀ r₀ (Option.isSome_iff_ne_none.mpr (h r₀ r₀))
  have hExt : PartialExtends C L := (isDefiningSet_iff.mp hCrit.isDefiningSet).2.1
  have heq : ∀ r c, (r, c) ≠ (r₀, r₀) → L' r c = L r c := by
    intro r c hrc; obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp (h r c)
    exact (hExt' r c s (by rw [eraseCell_ne C hrc, hs])).trans (hExt r c s hs).symm
  have h00 : L' r₀ r₀ ≠ L r₀ r₀ := fun h0 ↦ hne <| ext fun r c ↦ by
    by_cases hrc : (r, c) = (r₀, r₀)
    · rcases Prod.mk.inj hrc with ⟨rfl, rfl⟩; exact h0
    · exact heq r c hrc
  obtain ⟨c₁, hc₁⟩ := L'.row_surjective r₀ (L r₀ r₀)
  have hc₁ne : c₁ ≠ r₀ := fun hEq ↦ h00 (hEq ▸ hc₁)
  have hL_eq : L r₀ c₁ = L r₀ r₀ :=
    (heq r₀ c₁ (fun hp ↦ hc₁ne (Prod.mk.inj hp).2)).symm.trans hc₁
  exact hc₁ne (L.row_injective r₀ hL_eq)

/-- Every totally weak critical set on a finite nonempty carrier is a weak critical set. -/
theorem IsTotallyWeakCriticalSet.isWeakCriticalSet [Fintype α] [Nonempty α] [DecidableEq α]
    {C : α → α → Option α} {L : LatinSquare α} (h : IsTotallyWeakCriticalSet C L) :
    IsWeakCriticalSet C L := by
  refine ⟨h.1, fun hSemi ↦ ?_⟩
  obtain ⟨_, m, P, _, h0, hlast, hstep⟩ := hSemi
  obtain ⟨r₀, c₀, hnone⟩ := h.1.exists_none
  have hm : 0 < m := by
    by_contra hm0; have hmEq : m = 0 := Nat.eq_zero_of_not_pos hm0; subst hmEq
    have hEq : C = fun r c ↦ some (L r c) := by
      have h0last : (0 : Fin 1) = Fin.last 0 := rfl; rw [← h0, h0last, hlast]
    have hval := congrFun (congrFun hEq r₀) c₀; rw [hnone] at hval; cases hval
  obtain ⟨r, c, _, hforced⟩ := hstep ⟨0, hm⟩
  have hcast : (⟨0, hm⟩ : Fin m).castSucc = 0 := rfl
  rw [hcast, h0] at hforced; exact h.2 r c hforced.1 hforced

end ForcedHierarchy

/-! ### Array of alternatives, reduction, semi-forced entries, and near-strong UC sets -/

section ForcedOutCol
variable {α : Type*} [DecidableEq α]

/-- Symbol `k ∈ A i j` is forced out along column `j` if there exists a nonempty set `R` of other
empty cells (cells with nonempty alternative sets) in column `j` whose union of alternatives
contains `k` and has cardinality equal to `R.card`. -/
def IsForcedOutCol (A : α → α → Finset α) (i j k : α) : Prop :=
  k ∈ A i j ∧
    ∃ R : Finset α, R.Nonempty ∧ i ∉ R ∧ (∀ i' ∈ R, (A i' j).Nonempty) ∧
      k ∈ R.biUnion (fun i' ↦ A i' j) ∧ (R.biUnion (fun i' ↦ A i' j)).card = R.card

/-- Definitional unfolding of `LatinSquare.IsForcedOutCol`. -/
lemma isForcedOutCol_def (A : α → α → Finset α) (i j k : α) :
    IsForcedOutCol A i j k =
      (k ∈ A i j ∧
        ∃ R : Finset α, R.Nonempty ∧ i ∉ R ∧ (∀ i' ∈ R, (A i' j).Nonempty) ∧
          k ∈ R.biUnion (fun i' ↦ A i' j) ∧ (R.biUnion (fun i' ↦ A i' j)).card = R.card) := by rfl

/-- Unfolding characterization of `LatinSquare.IsForcedOutCol`. -/
@[simp] lemma isForcedOutCol_iff {A : α → α → Finset α} {i j k : α} :
    IsForcedOutCol A i j k ↔
      k ∈ A i j ∧
        ∃ R : Finset α, R.Nonempty ∧ i ∉ R ∧ (∀ i' ∈ R, (A i' j).Nonempty) ∧
          k ∈ R.biUnion (fun i' ↦ A i' j) ∧ (R.biUnion (fun i' ↦ A i' j)).card = R.card := Iff.rfl

end ForcedOutCol

section Alternatives
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The array of alternatives `arrayOfAlternatives P i j` of a partial array `P`: empty if
`(i, j)` is filled, and otherwise the finset of symbols absent from row `i` and column `j`. -/
def arrayOfAlternatives (P : α → α → Option α) (i j : α) : Finset α :=
  if (P i j).isSome then ∅
  else Finset.univ \ (LatinTrade.partialRowSymbolFinset P i ∪ LatinTrade.partialColSymbolFinset P j)

/-- Definitional unfolding of `LatinSquare.arrayOfAlternatives`. -/
lemma arrayOfAlternatives_def (P : α → α → Option α) (i j : α) :
    arrayOfAlternatives P i j =
      if (P i j).isSome then ∅
      else Finset.univ \
        (LatinTrade.partialRowSymbolFinset P i ∪ LatinTrade.partialColSymbolFinset P j) := by rfl

/-- If cell `(i, j)` is filled in `P`, its array of alternatives is empty. -/
@[simp] lemma arrayOfAlternatives_of_isSome {P : α → α → Option α} {i j : α} (h : (P i j).isSome) :
    arrayOfAlternatives P i j = ∅ := by simp [arrayOfAlternatives_def, h]

/-- Membership in `arrayOfAlternatives P i j` holds iff `(i, j)` is empty in `P` and `k` does not
occur in row `i` or column `j` of `P`. -/
@[simp, grind =]
lemma mem_arrayOfAlternatives_iff {P : α → α → Option α} {i j k : α} :
    k ∈ arrayOfAlternatives P i j ↔
      P i j = none ∧ (∀ j' : α, P i j' ≠ some k) ∧ (∀ i' : α, P i' j ≠ some k) := by
  rw [arrayOfAlternatives_def]
  split_ifs with hs
  · simp [Option.isSome_iff_ne_none.mp hs]
  · have hnone : P i j = none := Option.not_isSome_iff_eq_none.mp hs
    simp [hnone, Finset.mem_sdiff, Finset.mem_union, LatinTrade.mem_partialRowSymbolFinset_iff,
      LatinTrade.mem_partialColSymbolFinset_iff]

/-- Every completion `L` of `P` places a symbol from `arrayOfAlternatives P i j` in each empty
cell `(i, j)`. -/
theorem mem_arrayOfAlternatives_of_partialExtends {P : α → α → Option α} {L : LatinSquare α}
    (hExt : PartialExtends P L) {i j : α} (hnone : P i j = none) :
    L i j ∈ arrayOfAlternatives P i j := by
  rw [mem_arrayOfAlternatives_iff]
  refine ⟨hnone, fun j' hj' ↦ ?_, fun i' hi' ↦ ?_⟩
  · have hjj : j' = j := L.row_injective i (hExt i j' (L i j) hj')
    rw [hjj, hnone] at hj'; cases hj'
  · have hii : i' = i := L.col_injective j (hExt i' j (L i j) hi')
    rw [hii, hnone] at hi'; cases hi'

/-- The `θ`-conjugate of an array of alternatives `A` under `θ : Equiv.Perm (Fin 3)`, matching the
coordinate convention of `LatinSquare.parastrophy`. -/
def conjugateAlternatives (θ : Equiv.Perm (Fin 3)) (A : α → α → Finset α) (i j : α) : Finset α :=
  Finset.univ.filter fun k ↦ ![i, j, k] (θ 2) ∈ A (![i, j, k] (θ 0)) (![i, j, k] (θ 1))

/-- Definitional unfolding of `LatinSquare.conjugateAlternatives`. -/
lemma conjugateAlternatives_def (θ : Equiv.Perm (Fin 3)) (A : α → α → Finset α) (i j : α) :
    conjugateAlternatives θ A i j =
      Finset.univ.filter fun k ↦ ![i, j, k] (θ 2) ∈ A (![i, j, k] (θ 0)) (![i, j, k] (θ 1)) := by
  rfl

/-- Membership characterization for `LatinSquare.conjugateAlternatives`. -/
@[simp, grind =]
lemma mem_conjugateAlternatives_iff {θ : Equiv.Perm (Fin 3)} {A : α → α → Finset α} {i j k : α} :
    k ∈ conjugateAlternatives θ A i j ↔
      ![i, j, k] (θ 2) ∈ A (![i, j, k] (θ 0)) (![i, j, k] (θ 1)) := by
  simp [conjugateAlternatives_def]

/-- The identity permutation acts trivially on arrays of alternatives. -/
@[simp] theorem conjugateAlternatives_one (A : α → α → Finset α) :
    conjugateAlternatives 1 A = A := by
  funext i j; ext k; simp [mem_conjugateAlternatives_iff]

/-- Symbol `k` is forced out of `A i j` if the corresponding triple is column-forced out in some
`θ`-conjugate of `A`. -/
def IsForcedOut (A : α → α → Finset α) (i j k : α) : Prop :=
  ∃ θ : Equiv.Perm (Fin 3),
    IsForcedOutCol (conjugateAlternatives θ A)
      (![i, j, k] (θ.symm 0)) (![i, j, k] (θ.symm 1)) (![i, j, k] (θ.symm 2))

/-- Definitional unfolding of `LatinSquare.IsForcedOut`. -/
lemma isForcedOut_def (A : α → α → Finset α) (i j k : α) :
    IsForcedOut A i j k =
      ∃ θ : Equiv.Perm (Fin 3),
        IsForcedOutCol (conjugateAlternatives θ A)
          (![i, j, k] (θ.symm 0)) (![i, j, k] (θ.symm 1)) (![i, j, k] (θ.symm 2)) := by rfl

/-- Unfolding characterization of `LatinSquare.IsForcedOut`. -/
@[simp] lemma isForcedOut_iff {A : α → α → Finset α} {i j k : α} :
    IsForcedOut A i j k ↔
      ∃ θ : Equiv.Perm (Fin 3),
        IsForcedOutCol (conjugateAlternatives θ A)
          (![i, j, k] (θ.symm 0)) (![i, j, k] (θ.symm 1)) (![i, j, k] (θ.symm 2)) := Iff.rfl

/-- One synchronous reduction step removing all forced-out alternatives from `A`. -/
noncomputable def reduceAlternativesStep (A : α → α → Finset α) (i j : α) : Finset α :=
  @Finset.filter α (fun k ↦ ¬ IsForcedOut A i j k) (Classical.decPred _) (A i j)

/-- Definitional unfolding of `LatinSquare.reduceAlternativesStep`. -/
lemma reduceAlternativesStep_def (A : α → α → Finset α) (i j : α) :
    reduceAlternativesStep A i j =
      @Finset.filter α (fun k ↦ ¬ IsForcedOut A i j k) (Classical.decPred _) (A i j) := by rfl

/-- Membership characterization for `LatinSquare.reduceAlternativesStep`. -/
@[simp, grind =]
lemma mem_reduceAlternativesStep_iff {A : α → α → Finset α} {i j k : α} :
    k ∈ reduceAlternativesStep A i j ↔ k ∈ A i j ∧ ¬ IsForcedOut A i j k := by
  simp [reduceAlternativesStep_def]

/-- One reduction step only shrinks each cell's finset of alternatives. -/
theorem reduceAlternativesStep_subset (A : α → α → Finset α) (i j : α) :
    reduceAlternativesStep A i j ⊆ A i j :=
  fun _ hk ↦ (mem_reduceAlternativesStep_iff.mp hk).1

/-- The reduced array of alternatives of `P`, obtained by iterating `reduceAlternativesStep`
`Fintype.card α ^ 3` times starting from `arrayOfAlternatives P`. -/
noncomputable def reducedArrayOfAlternatives (P : α → α → Option α) : α → α → Finset α :=
  reduceAlternativesStep^[Fintype.card α ^ 3] (arrayOfAlternatives P)

/-- Definitional unfolding of `LatinSquare.reducedArrayOfAlternatives`. -/
lemma reducedArrayOfAlternatives_def (P : α → α → Option α) :
    reducedArrayOfAlternatives P =
      reduceAlternativesStep^[Fintype.card α ^ 3] (arrayOfAlternatives P) := by rfl

/-- Pointwise evaluation of `LatinSquare.reducedArrayOfAlternatives`. -/
@[simp] lemma reducedArrayOfAlternatives_apply (P : α → α → Option α) (i j : α) :
    reducedArrayOfAlternatives P i j =
      reduceAlternativesStep^[Fintype.card α ^ 3] (arrayOfAlternatives P) i j := by rfl

private lemma iterate_reduceAlternativesStep_subset (A : α → α → Finset α) (n : ℕ) (i j : α) :
    reduceAlternativesStep^[n] A i j ⊆ A i j := by
  induction n with
  | zero => exact Finset.Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (reduceAlternativesStep_subset _ i j).trans ih

/-- Every entry of the reduced array of alternatives is contained in `arrayOfAlternatives P`. -/
theorem reducedArrayOfAlternatives_subset (P : α → α → Option α) (i j : α) :
    reducedArrayOfAlternatives P i j ⊆ arrayOfAlternatives P i j :=
  iterate_reduceAlternativesStep_subset (arrayOfAlternatives P) (Fintype.card α ^ 3) i j

private def totalAlternativesCard (A : α → α → Finset α) : ℕ :=
  ∑ i : α, ∑ j : α, (A i j).card

omit [DecidableEq α] in
private lemma totalAlternativesCard_le (A : α → α → Finset α) :
    totalAlternativesCard A ≤ Fintype.card α ^ 3 := by
  unfold totalAlternativesCard
  have h1 : ∀ i : α, ∑ j : α, (A i j).card ≤ Fintype.card α * Fintype.card α := fun i ↦
    calc ∑ j : α, (A i j).card ≤ ∑ _j : α, Fintype.card α :=
          Finset.sum_le_sum fun j _ ↦ Finset.card_le_univ (A i j)
      _ = Fintype.card α * Fintype.card α := by simp
  calc ∑ i : α, ∑ j : α, (A i j).card ≤ ∑ _i : α, (Fintype.card α * Fintype.card α) :=
        Finset.sum_le_sum fun i _ ↦ h1 i
    _ = Fintype.card α * (Fintype.card α * Fintype.card α) := by simp
    _ = Fintype.card α ^ 3 := by rw [pow_succ, pow_two, mul_assoc]

private lemma totalAlternativesCard_step_lt {A : α → α → Finset α}
    (hne : reduceAlternativesStep A ≠ A) :
    totalAlternativesCard (reduceAlternativesStep A) < totalAlternativesCard A := by
  have hex : ∃ i₀ j₀, reduceAlternativesStep A i₀ j₀ ≠ A i₀ j₀ := by
    by_contra hall; push Not at hall; exact hne (funext fun i ↦ funext fun j ↦ hall i j)
  obtain ⟨i₀, j₀, hij⟩ := hex
  have hlt_cell : (reduceAlternativesStep A i₀ j₀).card < (A i₀ j₀).card :=
    Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨reduceAlternativesStep_subset A i₀ j₀, hij⟩)
  have hle_row : ∀ i : α, ∑ j : α, (reduceAlternativesStep A i j).card ≤ ∑ j : α, (A i j).card :=
    fun i ↦ Finset.sum_le_sum fun j _ ↦ Finset.card_le_card (reduceAlternativesStep_subset A i j)
  have hlt_row : ∑ j : α, (reduceAlternativesStep A i₀ j).card < ∑ j : α, (A i₀ j).card :=
    Finset.sum_lt_sum (fun j _ ↦ Finset.card_le_card (reduceAlternativesStep_subset A i₀ j))
      ⟨j₀, Finset.mem_univ j₀, hlt_cell⟩
  exact Finset.sum_lt_sum (fun i _ ↦ hle_row i) ⟨i₀, Finset.mem_univ i₀, hlt_row⟩

private lemma iterate_fixed_of_measure {β : Type*} (f : β → β) (w : β → ℕ)
    (hdec : ∀ x, f x ≠ x → w (f x) < w x) :
    ∀ (N : ℕ) (x : β), w x ≤ N → f (f^[N] x) = f^[N] x := by
  intro N
  induction N with
  | zero =>
    intro x hx
    have hfx : f x = x := by by_contra hne; have := hdec x hne; omega
    simpa using hfx
  | succ N ih =>
    intro x hx
    by_cases hfx : f x = x
    · rw [Function.iterate_fixed hfx, hfx]
    · rw [Function.iterate_succ_apply]
      exact ih (f x) (Nat.le_of_lt_succ (lt_of_lt_of_le (hdec x hfx) hx))

/-- Fixed-point theorem: `reducedArrayOfAlternatives P` is invariant under
`reduceAlternativesStep`. -/
theorem reduceAlternativesStep_reducedArrayOfAlternatives (P : α → α → Option α) :
    reduceAlternativesStep (reducedArrayOfAlternatives P) = reducedArrayOfAlternatives P := by
  rw [reducedArrayOfAlternatives_def]
  exact iterate_fixed_of_measure reduceAlternativesStep totalAlternativesCard
    (fun _ hne ↦ totalAlternativesCard_step_lt hne)
    (Fintype.card α ^ 3) (arrayOfAlternatives P) (totalAlternativesCard_le _)

omit [Fintype α] [DecidableEq α] in
private lemma vec_comp_finThree (t : Fin 3 → α) (θ : Equiv.Perm (Fin 3)) (m : Fin 3) :
    ![t (θ.symm 0), t (θ.symm 1), t (θ.symm 2)] m = t (θ.symm m) := by fin_cases m <;> rfl

private lemma mem_conjugateAlternatives_of_nonempty {P : α → α → Option α}
    {A : α → α → Finset α} {L : LatinSquare α}
    (hSub : ∀ a b, A a b ⊆ arrayOfAlternatives P a b)
    (hExt : PartialExtends P L)
    (hInv : ∀ a b, P a b = none → L a b ∈ A a b)
    (θ : Equiv.Perm (Fin 3)) {r j' : α} (hne : (conjugateAlternatives θ A r j').Nonempty) :
    parastrophy θ L r j' ∈ conjugateAlternatives θ A r j' := by
  set k := parastrophy θ L r j'
  have hLk : L (![r, j', k] (θ 0)) (![r, j', k] (θ 1)) = ![r, j', k] (θ 2) :=
    (parastrophy_apply_eq_iff θ L r j' k).mp rfl
  rw [mem_conjugateAlternatives_iff]
  have hPnone : P (![r, j', k] (θ 0)) (![r, j', k] (θ 1)) = none := by
    by_contra hPne
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hPne
    have hsEq : s = ![r, j', k] (θ 2) := (hExt _ _ s hs).symm.trans hLk
    subst hsEq
    obtain ⟨z, hz⟩ := hne
    obtain ⟨hnone, hrow, hcol⟩ := mem_arrayOfAlternatives_iff.mp
      (hSub _ _ (mem_conjugateAlternatives_iff.mp hz))
    have hagree : ∀ m : Fin 3, m ≠ 2 → ![r, j', k] m = ![r, j', z] m := fun m hm ↦ by
      fin_cases m <;> first | rfl | exact (hm rfl).elim
    have h012 : θ.symm 2 = 0 ∨ θ.symm 2 = 1 ∨ θ.symm 2 = 2 := by
      have hv := (θ.symm 2).isLt; omega
    rcases h012 with h0 | h1 | h2
    · have hθ0 : θ 0 = 2 := by simpa [h0] using θ.apply_symm_apply 2
      have hθ1 : θ 1 ≠ 2 := fun h ↦ absurd (θ.injective (h.trans hθ0.symm)) (by decide)
      have hθ2 : θ 2 ≠ 2 := fun h ↦ absurd (θ.injective (h.trans hθ0.symm)) (by decide)
      rw [hagree (θ 1) hθ1, hagree (θ 2) hθ2] at hs; exact hcol (![r, j', k] (θ 0)) hs
    · have hθ1 : θ 1 = 2 := by simpa [h1] using θ.apply_symm_apply 2
      have hθ0 : θ 0 ≠ 2 := fun h ↦ absurd (θ.injective (h.trans hθ1.symm)) (by decide)
      have hθ2 : θ 2 ≠ 2 := fun h ↦ absurd (θ.injective (h.trans hθ1.symm)) (by decide)
      rw [hagree (θ 0) hθ0, hagree (θ 2) hθ2] at hs; exact hrow (![r, j', k] (θ 1)) hs
    · have hθ2 : θ 2 = 2 := by simpa [h2] using θ.apply_symm_apply 2
      have hθ0 : θ 0 ≠ 2 := fun h ↦ absurd (θ.injective (h.trans hθ2.symm)) (by decide)
      have hθ1 : θ 1 ≠ 2 := fun h ↦ absurd (θ.injective (h.trans hθ2.symm)) (by decide)
      rw [hagree (θ 0) hθ0, hagree (θ 1) hθ1, hnone] at hs; cases hs
  rw [← hLk]; exact hInv _ _ hPnone

private lemma not_isForcedOut_of_invariant {P : α → α → Option α} {A : α → α → Finset α}
    {L : LatinSquare α} (hSub : ∀ a b, A a b ⊆ arrayOfAlternatives P a b)
    (hExt : PartialExtends P L) (hInv : ∀ a b, P a b = none → L a b ∈ A a b)
    (i j : α) : ¬ IsForcedOut A i j (L i j) := by
  intro ⟨θ, hcol⟩
  set t : Fin 3 → α := ![i, j, L i j]
  set i' := t (θ.symm 0); set j' := t (θ.symm 1); set k' := t (θ.symm 2)
  set L' := parastrophy θ L; set B := conjugateAlternatives θ A
  obtain ⟨_, R, _, hi'R, hRne, hk'mem, hRcard⟩ := isForcedOutCol_iff.mp hcol
  have hL'i' : L' i' j' = k' := by
    rw [parastrophy_apply_eq_iff]
    simp only [i', j', k', vec_comp_finThree, θ.symm_apply_apply]; rfl
  set S := R.biUnion fun r ↦ B r j'
  have himg_sub : R.image (fun r ↦ L' r j') ⊆ S := fun y hy ↦ by
    obtain ⟨r, hrR, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_biUnion.mpr
      ⟨r, hrR, mem_conjugateAlternatives_of_nonempty hSub hExt hInv θ (hRne r hrR)⟩
  have himg_eq : R.image (fun r ↦ L' r j') = S :=
    Finset.eq_of_subset_of_card_le himg_sub
      (by rw [Finset.card_image_of_injective R (L'.col_injective j'), hRcard])
  obtain ⟨r, hrR, hrEq⟩ := Finset.mem_image.mp (himg_eq.symm ▸ hk'mem)
  exact hi'R (L'.col_injective j' (hrEq.trans hL'i'.symm) ▸ hrR)

private lemma iterate_reduceAlternativesStep_invariant {P : α → α → Option α} {L : LatinSquare α}
    (hExt : PartialExtends P L) (n : ℕ) :
    (∀ i j, reduceAlternativesStep^[n] (arrayOfAlternatives P) i j ⊆ arrayOfAlternatives P i j) ∧
    (∀ i j, P i j = none → L i j ∈ reduceAlternativesStep^[n] (arrayOfAlternatives P) i j) := by
  induction n with
  | zero =>
    exact ⟨fun _ _ ↦ Finset.Subset.rfl, fun _ _ ↦ mem_arrayOfAlternatives_of_partialExtends hExt⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨fun i j ↦ (reduceAlternativesStep_subset _ i j).trans (ih.1 i j), fun i j hnone ↦ ?_⟩
    rw [mem_reduceAlternativesStep_iff]
    exact ⟨ih.2 i j hnone, not_isForcedOut_of_invariant ih.1 hExt ih.2 i j⟩

/-- Soundness invariant: for any completion `L` of `P`, every empty cell `(i, j)` retains its
true symbol `L i j` in `reducedArrayOfAlternatives P i j`. -/
theorem mem_reducedArrayOfAlternatives_of_partialExtends {P : α → α → Option α}
    {L : LatinSquare α} (hExt : PartialExtends P L) {i j : α} (hnone : P i j = none) :
    L i j ∈ reducedArrayOfAlternatives P i j :=
  (iterate_reduceAlternativesStep_invariant hExt (Fintype.card α ^ 3)).2 i j hnone

/-- Cell `(i, j)` is semi-forced to take symbol `k` in `P` (Bedford--Whitehouse) if `P i j = none`,
`k ∈ reducedArrayOfAlternatives P i j`, and `k` is either the sole alternative in `(i, j)` or
absent from every other cell of row `i` or column `j` in the reduced array of alternatives. -/
def IsSemiForcedEntry (P : α → α → Option α) (i j k : α) : Prop :=
  P i j = none ∧ k ∈ reducedArrayOfAlternatives P i j ∧
    ((reducedArrayOfAlternatives P i j = {k}) ∨
     (∀ j' ≠ j, k ∉ reducedArrayOfAlternatives P i j') ∨
     (∀ i' ≠ i, k ∉ reducedArrayOfAlternatives P i' j))

/-- Definitional unfolding of `LatinSquare.IsSemiForcedEntry`. -/
lemma isSemiForcedEntry_def (P : α → α → Option α) (i j k : α) :
    IsSemiForcedEntry P i j k =
      (P i j = none ∧ k ∈ reducedArrayOfAlternatives P i j ∧
        ((reducedArrayOfAlternatives P i j = {k}) ∨
         (∀ j' ≠ j, k ∉ reducedArrayOfAlternatives P i j') ∨
         (∀ i' ≠ i, k ∉ reducedArrayOfAlternatives P i' j))) := by rfl

/-- Unfolding characterization of `LatinSquare.IsSemiForcedEntry`. -/
@[simp] lemma isSemiForcedEntry_iff {P : α → α → Option α} {i j k : α} :
    IsSemiForcedEntry P i j k ↔
      P i j = none ∧ k ∈ reducedArrayOfAlternatives P i j ∧
        ((reducedArrayOfAlternatives P i j = {k}) ∨
         (∀ j' ≠ j, k ∉ reducedArrayOfAlternatives P i j') ∨
         (∀ i' ≠ i, k ∉ reducedArrayOfAlternatives P i' j)) := Iff.rfl

/-- Every forced entry of a completable partial Latin square is a semi-forced entry. -/
theorem IsForcedEntry.isSemiForcedEntry {P : α → α → Option α} {L : LatinSquare α} {i j k : α}
    (hExt : PartialExtends P L) (hL : L i j = k) (h : IsForcedEntry P i j k) :
    IsSemiForcedEntry P i j k := by
  obtain ⟨hnone, hdisj⟩ := isForcedEntry_iff.mp h
  have hkmem : k ∈ reducedArrayOfAlternatives P i j :=
    hL ▸ mem_reducedArrayOfAlternatives_of_partialExtends hExt hnone
  refine ⟨hnone, hkmem, ?_⟩
  rcases hdisj with hcol | hrow | hsym
  · right; right; intro i' hi' hmem
    have hmemA := mem_arrayOfAlternatives_iff.mp (reducedArrayOfAlternatives_subset P i' j hmem)
    rcases hcol i' hi' with ⟨z, _, hz⟩ | ⟨z, _, hz⟩
    · exact hmemA.2.1 z hz
    · rw [hmemA.1] at hz; cases hz
  · right; left; intro j' hj' hmem
    have hmemA := mem_arrayOfAlternatives_iff.mp (reducedArrayOfAlternatives_subset P i j' hmem)
    rcases hrow j' hj' with ⟨z, _, hz⟩ | ⟨z, _, hz⟩
    · exact hmemA.2.2 z hz
    · rw [hmemA.1] at hz; cases hz
  · left; ext s'; simp only [Finset.mem_singleton]
    refine ⟨fun hs' ↦ ?_, fun hs' ↦ hs' ▸ hkmem⟩
    by_contra hne
    have hmemA := mem_arrayOfAlternatives_iff.mp (reducedArrayOfAlternatives_subset P i j hs')
    rcases hsym s' hne with ⟨z, _, hz⟩ | ⟨z, _, hz⟩
    · exact hmemA.2.2 z hz
    · exact hmemA.2.1 z hz

/-- `U` is a near-strong uniquely completable (defining) set of `L` if it is a defining set of
`L` completing to `L` by a finite sequence of semi-forced single-cell insertions. -/
def IsNearStrongUC (U : α → α → Option α) (L : LatinSquare α) : Prop :=
  IsDefiningSet U L ∧
    ∃ (m : ℕ) (P : Fin (m + 1) → α → α → Option α),
      P 0 = U ∧ P (Fin.last m) = (fun r c ↦ some (L r c)) ∧
      ∀ k : Fin m, ∃ r c, P k.succ = insertCell (P k.castSucc) r c (L r c) ∧
        IsSemiForcedEntry (P k.castSucc) r c (L r c)

/-- Definitional unfolding of `LatinSquare.IsNearStrongUC`. -/
lemma isNearStrongUC_def (U : α → α → Option α) (L : LatinSquare α) :
    IsNearStrongUC U L =
      (IsDefiningSet U L ∧
        ∃ (m : ℕ) (P : Fin (m + 1) → α → α → Option α),
          P 0 = U ∧ P (Fin.last m) = (fun r c ↦ some (L r c)) ∧
          ∀ k : Fin m, ∃ r c, P k.succ = insertCell (P k.castSucc) r c (L r c) ∧
            IsSemiForcedEntry (P k.castSucc) r c (L r c)) := by rfl

/-- Unfolding characterization of `LatinSquare.IsNearStrongUC`. -/
@[simp] lemma isNearStrongUC_iff {U : α → α → Option α} {L : LatinSquare α} :
    IsNearStrongUC U L ↔
      IsDefiningSet U L ∧
        ∃ (m : ℕ) (P : Fin (m + 1) → α → α → Option α),
          P 0 = U ∧ P (Fin.last m) = (fun r c ↦ some (L r c)) ∧
          ∀ k : Fin m, ∃ r c, P k.succ = insertCell (P k.castSucc) r c (L r c) ∧
            IsSemiForcedEntry (P k.castSucc) r c (L r c) := Iff.rfl

/-- `U` is a Bedford--Whitehouse totally weak defining set of `L` if it is a defining set of `L`
with no semi-forced entries. -/
def IsBedfordWhitehouseTotallyWeak (U : α → α → Option α) (L : LatinSquare α) : Prop :=
  IsDefiningSet U L ∧ ∀ r c : α, U r c = none → ¬ IsSemiForcedEntry U r c (L r c)

/-- Definitional unfolding of `LatinSquare.IsBedfordWhitehouseTotallyWeak`. -/
lemma isBedfordWhitehouseTotallyWeak_def (U : α → α → Option α) (L : LatinSquare α) :
    IsBedfordWhitehouseTotallyWeak U L =
      (IsDefiningSet U L ∧ ∀ r c : α, U r c = none → ¬ IsSemiForcedEntry U r c (L r c)) := by rfl

/-- Unfolding characterization of `LatinSquare.IsBedfordWhitehouseTotallyWeak`. -/
@[simp] lemma isBedfordWhitehouseTotallyWeak_iff {U : α → α → Option α} {L : LatinSquare α} :
    IsBedfordWhitehouseTotallyWeak U L ↔
      IsDefiningSet U L ∧ ∀ r c : α, U r c = none → ¬ IsSemiForcedEntry U r c (L r c) := Iff.rfl

/-- Every semi-strong critical set is a near-strong uniquely completable set. -/
theorem IsSemiStrongCriticalSet.isNearStrongUC {C : α → α → Option α} {L : LatinSquare α}
    (h : IsSemiStrongCriticalSet C L) : IsNearStrongUC C L := by
  obtain ⟨hCrit, m, P, _, h0, hlast, hstep⟩ := h
  have hExt := partialExtends_chain (h0.symm ▸ (isDefiningSet_iff.mp hCrit.isDefiningSet).2.1)
    fun k ↦ let ⟨r, c, hrc, _⟩ := hstep k; ⟨r, c, hrc⟩
  refine ⟨hCrit.isDefiningSet, m, P, h0, hlast, fun k ↦ ?_⟩
  obtain ⟨r, c, hrc, hforced⟩ := hstep k
  exact ⟨r, c, hrc, hforced.isSemiForcedEntry (hExt k.castSucc) rfl⟩

/-- Every strong critical set is a near-strong uniquely completable set. -/
theorem IsStrongCriticalSet.isNearStrongUC {C : α → α → Option α} {L : LatinSquare α}
    (h : IsStrongCriticalSet C L) : IsNearStrongUC C L :=
  h.isSemiStrongCriticalSet.isNearStrongUC

/-- A critical set that is Bedford--Whitehouse totally weak is also totally weak in the
Bate--van Rees / Keedwell sense. -/
theorem IsBedfordWhitehouseTotallyWeak.isTotallyWeak {U : α → α → Option α} {L : LatinSquare α}
    (hCrit : IsCriticalSet U L) (hBW : IsBedfordWhitehouseTotallyWeak U L) :
    IsTotallyWeakCriticalSet U L :=
  ⟨hCrit, fun r c hnone hforced ↦
    hBW.2 r c hnone (hforced.isSemiForcedEntry (isDefiningSet_iff.mp hBW.1).2.1 rfl)⟩

/-- A Bedford--Whitehouse totally weak defining set with at least one empty cell is not
near-strong uniquely completable. -/
theorem IsBedfordWhitehouseTotallyWeak.not_isNearStrongUC {U : α → α → Option α}
    {L : LatinSquare α} (hBW : IsBedfordWhitehouseTotallyWeak U L)
    (hempty : ∃ r c : α, U r c = none) : ¬ IsNearStrongUC U L := by
  intro ⟨_, m, P, h0, hlast, hstep⟩
  obtain ⟨r₀, c₀, hnone⟩ := hempty
  have hm : 0 < m := by
    by_contra hm0; have hmEq : m = 0 := Nat.eq_zero_of_not_pos hm0; subst hmEq
    have hEq : U = fun r c ↦ some (L r c) := by
      have h0last : (0 : Fin 1) = Fin.last 0 := rfl; rw [← h0, h0last, hlast]
    have hval := congrFun (congrFun hEq r₀) c₀; rw [hnone] at hval; cases hval
  obtain ⟨r, c, _, hsf⟩ := hstep ⟨0, hm⟩
  have hcast : (⟨0, hm⟩ : Fin m).castSucc = 0 := rfl
  rw [hcast, h0] at hsf; exact hBW.2 r c hsf.1 hsf

end Alternatives

/-! ### Small-order non-vacuity witnesses -/

section Witnesses

private lemma finTwo_eq_of_ne {a b x : Fin 2} (hab : a ≠ b) (hxa : x ≠ a) : x = b := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> simp_all

/-- Any single cell of any order-`2` Latin square is a strong critical set (hence also
semi-strong and near-strong uniquely completable). -/
theorem isStrongCriticalSet_single_fin_two (L : LatinSquare (Fin 2)) (r₀ c₀ : Fin 2) :
    IsStrongCriticalSet (fun r c ↦ if r = r₀ ∧ c = c₀ then some (L r₀ c₀) else none) L := by
  set C : Fin 2 → Fin 2 → Option (Fin 2) :=
    fun r c ↦ if r = r₀ ∧ c = c₀ then some (L r₀ c₀) else none
  set r₁ : Fin 2 := r₀ + 1; set c₁ : Fin 2 := c₀ + 1
  have hr : r₁ ≠ r₀ := by fin_cases r₀ <;> decide
  have hc : c₁ ≠ c₀ := by fin_cases c₀ <;> decide
  set P1 := insertCell C r₀ c₁ (L r₀ c₁)
  set P2 := insertCell P1 r₁ c₀ (L r₁ c₀)
  set P3 := insertCell P2 r₁ c₁ (L r₁ c₁)
  let P : Fin 4 → Fin 2 → Fin 2 → Option (Fin 2) := ![C, P1, P2, P3]
  have hC_ext : PartialExtends C L := fun r c s hs ↦ by
    dsimp [C] at hs; split_ifs at hs with hrc
    rcases hrc with ⟨rfl, rfl⟩; cases hs; rfl
  have hP1_ext : PartialExtends P1 L := partialExtends_insertCell hC_ext rfl
  have hP2_ext : PartialExtends P2 L := partialExtends_insertCell hP1_ext rfl
  refine ⟨isCriticalSet_single_fin_two L r₀ c₀, 3, P, ?_, rfl, ?_, fun k ↦ ?_⟩
  · rw [filledCellCount_single]; decide
  · funext r c; change P3 r c = some (L r c)
    have hr_cases : r = r₀ ∨ r = r₁ := by fin_cases r₀ <;> fin_cases r <;> decide
    have hc_cases : c = c₀ ∨ c = c₁ := by fin_cases c₀ <;> fin_cases c <;> decide
    rcases hr_cases with rfl | rfl <;> rcases hc_cases with rfl | rfl
    · simp [P3, P2, P1, C, hr.symm, hc.symm]
    · simp [P3, P2, P1, hr.symm]
    · simp [P3, P2, hc.symm]
    · simp [P3]
  · fin_cases k
    · refine ⟨r₀, c₁, rfl, (isStrongForced_iff_of_isPartialLatinSquare
        (isPartialLatinSquare_of_partialExtends L hC_ext) r₀ c₁ (L r₀ c₁)).mpr
        ⟨by simp [C, hc], fun s' hs' ↦ Or.inr ⟨c₀, hc.symm, ?_⟩⟩⟩
      simp [C, finTwo_eq_of_ne (fun h ↦ hc (L.row_injective r₀ h)) hs']
    · refine ⟨r₁, c₀, rfl, (isStrongForced_iff_of_isPartialLatinSquare
        (isPartialLatinSquare_of_partialExtends L hP1_ext) r₁ c₀ (L r₁ c₀)).mpr
        ⟨by simp [P1, C, hr], fun s' hs' ↦ Or.inl ⟨r₀, hr.symm, ?_⟩⟩⟩
      simp [P1, C, hc.symm, finTwo_eq_of_ne (fun h ↦ hr (L.col_injective c₀ h)) hs']
    · refine ⟨r₁, c₁, rfl, (isStrongForced_iff_of_isPartialLatinSquare
        (isPartialLatinSquare_of_partialExtends L hP2_ext) r₁ c₁ (L r₁ c₁)).mpr
        ⟨by simp [P2, P1, C, hr, hc], fun s' hs' ↦ Or.inr ⟨c₀, hc.symm, ?_⟩⟩⟩
      simp [P2, finTwo_eq_of_ne (fun h ↦ hc (L.row_injective r₁ h)) hs']

/-- The two-cell critical set `criticalWitnessFinThree` of `LatinSquare.add (Fin 3)` is a strong
critical set. -/
theorem isStrongCriticalSet_criticalWitnessFinThree :
    IsStrongCriticalSet criticalWitnessFinThree (LatinSquare.add (Fin 3)) := by
  set L := LatinSquare.add (Fin 3)
  set P0 := criticalWitnessFinThree
  set P1 := insertCell P0 0 2 (L 0 2); set P2 := insertCell P1 2 0 (L 2 0)
  set P3 := insertCell P2 0 1 (L 0 1); set P4 := insertCell P3 1 0 (L 1 0)
  set P5 := insertCell P4 1 2 (L 1 2); set P6 := insertCell P5 2 1 (L 2 1)
  set P7 := insertCell P6 1 1 (L 1 1)
  let P : Fin 8 → Fin 3 → Fin 3 → Option (Fin 3) := ![P0, P1, P2, P3, P4, P5, P6, P7]
  have h0 : PartialExtends P0 L :=
    (isDefiningSet_iff.mp isCriticalSet_criticalWitnessFinThree.isDefiningSet).2.1
  have h1 : PartialExtends P1 L := partialExtends_insertCell h0 rfl
  have h2 : PartialExtends P2 L := partialExtends_insertCell h1 rfl
  have h3 : PartialExtends P3 L := partialExtends_insertCell h2 rfl
  have h4 : PartialExtends P4 L := partialExtends_insertCell h3 rfl
  have h5 : PartialExtends P5 L := partialExtends_insertCell h4 rfl
  have h6 : PartialExtends P6 L := partialExtends_insertCell h5 rfl
  refine ⟨isCriticalSet_criticalWitnessFinThree, 7, P, ?_, rfl, ?_, fun k ↦ ?_⟩
  · rw [filledCellCount_criticalWitnessFinThree]; decide
  · funext r c; change P7 r c = some (L r c)
    fin_cases r <;> fin_cases c <;>
      simp [P7, P6, P5, P4, P3, P2, P1, P0, L, criticalWitnessFinThree_apply, add_apply]
  · fin_cases k
    · refine ⟨0, 2, rfl, (isStrongForced_iff_of_isPartialLatinSquare
        (isPartialLatinSquare_of_partialExtends L h0) 0 2 (L 0 2)).mpr
        ⟨by simp [P0, criticalWitnessFinThree_apply], fun s' hs' ↦ ?_⟩⟩
      fin_cases s'
      · exact Or.inr ⟨0, by decide, by simp [P0, criticalWitnessFinThree_apply]⟩
      · exact Or.inl ⟨2, by decide, by simp [P0, criticalWitnessFinThree_apply]⟩
      · exact (hs' (by simp [L, add_apply])).elim
    · refine ⟨2, 0, rfl, (isStrongForced_iff_of_isPartialLatinSquare
        (isPartialLatinSquare_of_partialExtends L h1) 2 0 (L 2 0)).mpr
        ⟨by simp [P1, P0, criticalWitnessFinThree_apply], fun s' hs' ↦ ?_⟩⟩
      fin_cases s'
      · exact Or.inl ⟨0, by decide, by simp [P1, P0, criticalWitnessFinThree_apply]⟩
      · exact Or.inr ⟨2, by decide, by simp [P1, P0, criticalWitnessFinThree_apply]⟩
      · exact (hs' (by simp [L, add_apply])).elim
    · refine ⟨0, 1, rfl, (isStrongForced_iff_of_isPartialLatinSquare
        (isPartialLatinSquare_of_partialExtends L h2) 0 1 (L 0 1)).mpr
        ⟨by simp [P2, P1, P0, criticalWitnessFinThree_apply], fun s' hs' ↦ ?_⟩⟩
      fin_cases s'
      · exact Or.inr ⟨0, by decide, by simp [P2, P1, P0, criticalWitnessFinThree_apply]⟩
      · exact (hs' (by simp [L, add_apply])).elim
      · exact Or.inr ⟨2, by decide, by simp [P2, P1, L, add_apply]⟩
    · refine ⟨1, 0, rfl, (isStrongForced_iff_of_isPartialLatinSquare
        (isPartialLatinSquare_of_partialExtends L h3) 1 0 (L 1 0)).mpr
        ⟨by simp [P3, P2, P1, P0, criticalWitnessFinThree_apply], fun s' hs' ↦ ?_⟩⟩
      fin_cases s'
      · exact Or.inl ⟨0, by decide, by simp [P3, P2, P1, P0, criticalWitnessFinThree_apply]⟩
      · exact (hs' (by simp [L, add_apply])).elim
      · exact Or.inl ⟨2, by decide, by simp [P3, P2, L, add_apply]⟩
    · refine ⟨1, 2, rfl, (isStrongForced_iff_of_isPartialLatinSquare
        (isPartialLatinSquare_of_partialExtends L h4) 1 2 (L 1 2)).mpr
        ⟨by simp [P4, P3, P2, P1, P0, criticalWitnessFinThree_apply], fun s' hs' ↦ ?_⟩⟩
      fin_cases s'
      · exact (hs' (by simp [L, add_apply])).elim
      · exact Or.inl ⟨2, by decide, by simp [P4, P3, P2, P1, P0, criticalWitnessFinThree_apply]⟩
      · exact Or.inl ⟨0, by decide, by simp [P4, P3, P2, P1, L, add_apply]⟩
    · refine ⟨2, 1, rfl, (isStrongForced_iff_of_isPartialLatinSquare
        (isPartialLatinSquare_of_partialExtends L h5) 2 1 (L 2 1)).mpr
        ⟨by simp [P5, P4, P3, P2, P1, P0, criticalWitnessFinThree_apply], fun s' hs' ↦ ?_⟩⟩
      fin_cases s'
      · exact (hs' (by simp [L, add_apply])).elim
      · exact Or.inr ⟨2, by decide, by simp [P5, P4, P3, P2, P1, P0, criticalWitnessFinThree_apply]⟩
      · exact Or.inr ⟨0, by decide, by simp [P5, P4, P3, P2, L, add_apply]⟩
    · refine ⟨1, 1, rfl, (isStrongForced_iff_of_isPartialLatinSquare
        (isPartialLatinSquare_of_partialExtends L h6) 1 1 (L 1 1)).mpr
        ⟨by simp [P6, P5, P4, P3, P2, P1, P0, criticalWitnessFinThree_apply], fun s' hs' ↦ ?_⟩⟩
      fin_cases s'
      · exact Or.inr ⟨2, by decide, by simp [P6, P5, L, add_apply]⟩
      · exact Or.inr ⟨0, by decide, by simp [P6, P5, P4, L, add_apply]⟩
      · exact (hs' (by simp [L, add_apply])).elim

end Witnesses

end LatinSquare
