module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Order.Prod.Lex.Basic
public import TauCeti.Combinatorics.Enumerative.Partition.Dominance
public import TauCeti.Combinatorics.Young.Partitions
public import TauCeti.Combinatorics.Young.RSK
public import TauCeti.Combinatorics.Young.StandardTableau.Basic
public import TauCeti.Combinatorics.Young.StandardTableau.Order
public import TauCeti.Combinatorics.Young.Tableau
public import TauCeti.RepresentationTheory.Symmetric.RowColumnSubgroup
public import TauCeti.RepresentationTheory.Symmetric.Specht.Module

import Mathlib.Data.Fintype.Perm
import TauCeti.Combinatorics.Young.StandardTableau.Reading

/-!
# Lexicographic Order on Partitions, Last-Letter Order, and Bitableaux

This module develops three foundational total orders in symmetric-group combinatorics:
1. Lexicographic order on `YoungDiagram` and `Nat.Partition n` (`YoungDiagram.lexLT`,
   `YoungDiagram.lexLE`, `Nat.Partition.lexLT`, `Nat.Partition.lexLE`,
   `Nat.Partition.lexLinearOrder`), with dominance compatibility `not_dominates_of_lexLT`.
2. Young's last-letter order on tableaux and tabloids (`lastLetterLT`, `lastLetterLE`,
   `tabloidLastLetterLT`, `tabloidLastLetterLE`) and the column-subgroup leading-term theorem.
3. `StdTableau n`, `Bitableau n`, `HalfStdBitableau n`, `StdBitableau n`, canonical linear orders
   on `StdTableau n` and `StdBitableau n`, `stdBitableauEquivPerm`, and `sum_sq_standardCount`.

All results are proved under standard Lean axioms.
-/

public section

/-! ### Part 1: Lexicographic Order on Young Diagrams and Partitions -/

namespace YoungDiagram

/-- Strict lexicographic order on Young diagrams by row lengths. -/
def lexLT (μ ν : YoungDiagram) : Prop :=
  ∃ i : ℕ, μ.rowLen i < ν.rowLen i ∧ ∀ j < i, μ.rowLen j = ν.rowLen j

/-- Definitional unfolding of `YoungDiagram.lexLT`. -/
theorem lexLT_def (μ ν : YoungDiagram) :
    lexLT μ ν = (∃ i : ℕ, μ.rowLen i < ν.rowLen i ∧ ∀ j < i, μ.rowLen j = ν.rowLen j) := by
  rw [lexLT]

/-- Characterization of `YoungDiagram.lexLT`. -/
theorem lexLT_iff {μ ν : YoungDiagram} :
    lexLT μ ν ↔ ∃ i : ℕ, μ.rowLen i < ν.rowLen i ∧ ∀ j < i, μ.rowLen j = ν.rowLen j := by
  rw [lexLT_def]

/-- Non-strict lexicographic order on Young diagrams by row lengths. -/
def lexLE (μ ν : YoungDiagram) : Prop := μ = ν ∨ lexLT μ ν

/-- Definitional unfolding of `YoungDiagram.lexLE`. -/
theorem lexLE_def (μ ν : YoungDiagram) : lexLE μ ν = (μ = ν ∨ lexLT μ ν) := by rw [lexLE]

/-- Characterization of `YoungDiagram.lexLE`. -/
theorem lexLE_iff {μ ν : YoungDiagram} : lexLE μ ν ↔ μ = ν ∨ lexLT μ ν := by rw [lexLE_def]

/-- `YoungDiagram.lexLT` is irreflexive. -/
@[simp] theorem lexLT_irrefl (μ : YoungDiagram) : ¬ lexLT μ μ := by
  rintro ⟨i, hi, _⟩; exact Nat.lt_irrefl _ hi

/-- `YoungDiagram.lexLT` is asymmetric. -/
theorem lexLT_asymm {μ ν : YoungDiagram} (h : lexLT μ ν) : ¬ lexLT ν μ := by
  rcases h with ⟨i₁, hlt₁, heq₁⟩; rintro ⟨i₂, hlt₂, heq₂⟩
  rcases lt_trichotomy i₁ i₂ with h₁₂ | rfl | h₂₁
  · have := heq₂ i₁ h₁₂; omega
  · omega
  · have := heq₁ i₂ h₂₁; omega

/-- `YoungDiagram.lexLT` is transitive. -/
theorem lexLT_trans {μ ν ξ : YoungDiagram} (h₁ : lexLT μ ν) (h₂ : lexLT ν ξ) : lexLT μ ξ := by
  rcases h₁ with ⟨i₁, hlt₁, heq₁⟩; rcases h₂ with ⟨i₂, hlt₂, heq₂⟩
  rcases lt_trichotomy i₁ i₂ with h₁₂ | rfl | h₂₁
  · exact ⟨i₁, heq₂ i₁ h₁₂ ▸ hlt₁, fun j hj => (heq₁ j hj).trans (heq₂ j (hj.trans h₁₂))⟩
  · exact ⟨i₁, hlt₁.trans hlt₂, fun j hj => (heq₁ j hj).trans (heq₂ j hj)⟩
  · exact ⟨i₂, heq₁ i₂ h₂₁ ▸ hlt₂, fun j hj => (heq₁ j (hj.trans h₂₁)).trans (heq₂ j hj)⟩

/-- `YoungDiagram.lexLT` satisfies trichotomy. -/
theorem lexLT_trichotomous (μ ν : YoungDiagram) : lexLT μ ν ∨ μ = ν ∨ lexLT ν μ := by
  classical
  by_cases hμν : μ = ν
  · exact Or.inr (Or.inl hμν)
  · have hex : ∃ i : ℕ, μ.rowLen i ≠ ν.rowLen i := by
      by_contra hall; push Not at hall; exact hμν (YoungDiagram.rowLen_injective (funext hall))
    let i := Nat.find hex
    have hmin : ∀ j < i, μ.rowLen j = ν.rowLen j := fun j hj => by
      by_contra hne; exact Nat.find_min hex hj hne
    rcases lt_or_gt_of_ne (Nat.find_spec hex) with hlt | hgt
    · exact Or.inl ⟨i, hlt, hmin⟩
    · exact Or.inr (Or.inr ⟨i, hgt, fun j hj => (hmin j hj).symm⟩)

/-- `YoungDiagram.lexLT` is a strict total order on `YoungDiagram`. -/
theorem isStrictTotalOrder_lexLT : IsStrictTotalOrder YoungDiagram lexLT where
  irrefl := lexLT_irrefl
  trans := fun _ _ _ => lexLT_trans
  trichotomous a b h₁ h₂ := (lexLT_trichotomous a b).elim (absurd · h₁)
    fun h => h.elim id (absurd · h₂)

/-- `YoungDiagram.lexLE` is reflexive. -/
@[simp] theorem lexLE_refl (μ : YoungDiagram) : lexLE μ μ := Or.inl rfl

/-- If `μ < ν` lexicographically, some prefix sum of row lengths of `μ` is strictly smaller than
that of `ν`. -/
theorem exists_sum_rowLen_lt_of_lexLT {μ ν : YoungDiagram} (h : lexLT μ ν) :
    ∃ k : ℕ, ∑ j ∈ Finset.range k, μ.rowLen j < ∑ j ∈ Finset.range k, ν.rowLen j := by
  rcases h with ⟨i, hi, heq⟩; refine ⟨i + 1, ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hsum : ∑ j ∈ Finset.range i, μ.rowLen j = ∑ j ∈ Finset.range i, ν.rowLen j :=
    Finset.sum_congr rfl fun j hj => heq j (Finset.mem_range.mp hj)
  omega

/-- If `ofPartition lam < ofPartition μ` lexicographically, then `lam` does not dominate `μ`. -/
theorem not_dominates_of_lexLT {n : ℕ} {lam μ : n.Partition}
    (h : lexLT (ofPartition lam) (ofPartition μ)) : ¬ lam.Dominates μ := by
  intro hdom; rcases exists_sum_rowLen_lt_of_lexLT h with ⟨k, hk⟩
  have hsum (p : n.Partition) :
      ∑ j ∈ Finset.range k, (ofPartition p).rowLen j = ((p.parts.sort (· ≥ ·)).take k).sum := by
    rw [sum_range_rowLen_eq_card_filter_fst, ← sum_take_rowLens_eq_card_filter_fst,
      rowLens_ofPartition_eq_sort_parts]
  rw [hsum lam, hsum μ] at hk; have hle := Nat.Partition.dominates_iff.mp hdom k; omega

end YoungDiagram

namespace Nat.Partition

variable {n : ℕ}

/-- Strict lexicographic order on partitions of `n`, defined via their Young diagrams. -/
def lexLT (lam μ : n.Partition) : Prop :=
  YoungDiagram.lexLT (YoungDiagram.ofPartition lam) (YoungDiagram.ofPartition μ)

/-- Definitional unfolding of `Nat.Partition.lexLT`. -/
theorem lexLT_def (lam μ : n.Partition) :
    lexLT lam μ =
      YoungDiagram.lexLT (YoungDiagram.ofPartition lam) (YoungDiagram.ofPartition μ) := by
  rw [lexLT]

/-- Characterization of `Nat.Partition.lexLT`. -/
theorem lexLT_iff {lam μ : n.Partition} :
    lexLT lam μ ↔
      YoungDiagram.lexLT (YoungDiagram.ofPartition lam) (YoungDiagram.ofPartition μ) := by
  rw [lexLT_def]

/-- Non-strict lexicographic order on partitions of `n`. -/
def lexLE (lam μ : n.Partition) : Prop := lam = μ ∨ lexLT lam μ

/-- Definitional unfolding of `Nat.Partition.lexLE`. -/
theorem lexLE_def (lam μ : n.Partition) : lexLE lam μ = (lam = μ ∨ lexLT lam μ) := by rw [lexLE]

/-- Characterization of `Nat.Partition.lexLE`. -/
theorem lexLE_iff {lam μ : n.Partition} : lexLE lam μ ↔ lam = μ ∨ lexLT lam μ := by rw [lexLE_def]

/-- `Nat.Partition.lexLT` is irreflexive. -/
@[simp] theorem lexLT_irrefl (lam : n.Partition) : ¬ lexLT lam lam := YoungDiagram.lexLT_irrefl _

/-- `Nat.Partition.lexLT` is asymmetric. -/
theorem lexLT_asymm {lam μ : n.Partition} (h : lexLT lam μ) : ¬ lexLT μ lam :=
  YoungDiagram.lexLT_asymm h

/-- `Nat.Partition.lexLT` is transitive. -/
theorem lexLT_trans {lam μ ν : n.Partition} (h₁ : lexLT lam μ) (h₂ : lexLT μ ν) : lexLT lam ν :=
  YoungDiagram.lexLT_trans h₁ h₂

/-- `Nat.Partition.lexLT` satisfies trichotomy. -/
theorem lexLT_trichotomous (lam μ : n.Partition) : lexLT lam μ ∨ lam = μ ∨ lexLT μ lam :=
  (YoungDiagram.lexLT_trichotomous _ _).elim Or.inl
    fun h => h.elim (fun heq => Or.inr (Or.inl (YoungDiagram.ofPartition_injective heq)))
      (fun h' => Or.inr (Or.inr h'))

/-- `Nat.Partition.lexLT` is a strict total order on `n.Partition`. -/
theorem isStrictTotalOrder_lexLT : IsStrictTotalOrder n.Partition lexLT where
  irrefl := lexLT_irrefl
  trans := fun _ _ _ => lexLT_trans
  trichotomous a b h₁ h₂ := (lexLT_trichotomous a b).elim (absurd · h₁)
    fun h => h.elim id (absurd · h₂)

/-- `Nat.Partition.lexLE` is reflexive. -/
@[simp] theorem lexLE_refl (lam : n.Partition) : lexLE lam lam := Or.inl rfl

/-- If `lam < μ` lexicographically, then `lam` does not dominate `μ`. -/
theorem not_dominates_of_lexLT {lam μ : n.Partition} (h : lexLT lam μ) : ¬ lam.Dominates μ :=
  YoungDiagram.not_dominates_of_lexLT h

/-- Explicit non-instance linear order on `n.Partition` induced by `Nat.Partition.lexLT`. -/
@[instance_reducible]
noncomputable def lexLinearOrder (n : ℕ) : LinearOrder n.Partition where
  le := lexLE
  lt := lexLT
  le_refl := lexLE_refl
  le_trans _ _ _ h₁ h₂ := h₁.elim (· ▸ h₂) fun h₁ =>
    h₂.elim (· ▸ Or.inr h₁) fun h₂ => Or.inr (lexLT_trans h₁ h₂)
  le_antisymm _ _ h₁ h₂ := h₁.elim id fun h₁ =>
    h₂.elim Eq.symm fun h₂ => False.elim (lexLT_asymm h₁ h₂)
  le_total a b := (lexLT_trichotomous a b).elim (Or.inl ∘ Or.inr)
    fun h => h.elim (Or.inl ∘ Or.inl) (Or.inr ∘ Or.inr)
  lt_iff_le_not_ge _ _ :=
    ⟨fun h => ⟨Or.inr h, fun hba => hba.elim (fun e => lexLT_irrefl _ (e ▸ h)) (lexLT_asymm h)⟩,
     fun ⟨h, hnot⟩ => h.elim (fun e => False.elim (hnot (e ▸ lexLE_refl _))) id⟩
  toDecidableLE := Classical.decRel lexLE
  toDecidableEq := Classical.decEq n.Partition
  toDecidableLT := Classical.decRel lexLT

/-- The strict order of `lexLinearOrder n` is `Nat.Partition.lexLT`. -/
theorem lexLinearOrder_lt_iff {lam μ : n.Partition} :
    @LT.lt n.Partition (lexLinearOrder n).toLT lam μ ↔ lexLT lam μ := Iff.rfl

/-- The weak order of `lexLinearOrder n` is `Nat.Partition.lexLE`. -/
theorem lexLinearOrder_le_iff {lam μ : n.Partition} :
    @LE.le n.Partition (lexLinearOrder n).toLE lam μ ↔ lexLE lam μ := Iff.rfl

end Nat.Partition

/-! ### Part 2: Young's Last-Letter Order on Tableaux and Tabloids -/

namespace RepresentationTheory.SymmetricGroup

open TauCeti

section LastLetter

variable {μ : YoungDiagram}

/-- Strict last-letter order on Young tableaux of shape `μ`: `t < s` if the largest entry `k`
occurring in different rows of `t` and `s` lies in a strictly earlier row of `t` than of `s`. -/
def lastLetterLT (t s : YoungTableau μ) : Prop :=
  ∃ k : Fin μ.card, YoungTableau.rowIndex t k < YoungTableau.rowIndex s k ∧
    ∀ m : Fin μ.card, k < m → YoungTableau.rowIndex t m = YoungTableau.rowIndex s m

/-- Definitional unfolding of `lastLetterLT`. -/
theorem lastLetterLT_def (t s : YoungTableau μ) :
    lastLetterLT t s =
      (∃ k : Fin μ.card, YoungTableau.rowIndex t k < YoungTableau.rowIndex s k ∧
        ∀ m : Fin μ.card, k < m → YoungTableau.rowIndex t m = YoungTableau.rowIndex s m) := by
  rw [lastLetterLT]

/-- Characterization of `lastLetterLT`. -/
theorem lastLetterLT_iff {t s : YoungTableau μ} :
    lastLetterLT t s ↔
      ∃ k : Fin μ.card, YoungTableau.rowIndex t k < YoungTableau.rowIndex s k ∧
        ∀ m : Fin μ.card, k < m → YoungTableau.rowIndex t m = YoungTableau.rowIndex s m := by
  rw [lastLetterLT_def]

/-- Non-strict last-letter preorder on Young tableaux of shape `μ`. -/
def lastLetterLE (t s : YoungTableau μ) : Prop :=
  YoungTableau.rowIndex t = YoungTableau.rowIndex s ∨ lastLetterLT t s

/-- Definitional unfolding of `lastLetterLE`. -/
theorem lastLetterLE_def (t s : YoungTableau μ) :
    lastLetterLE t s = (YoungTableau.rowIndex t = YoungTableau.rowIndex s ∨ lastLetterLT t s) := by
  rw [lastLetterLE]

/-- Characterization of `lastLetterLE`. -/
theorem lastLetterLE_iff {t s : YoungTableau μ} :
    lastLetterLE t s ↔ YoungTableau.rowIndex t = YoungTableau.rowIndex s ∨ lastLetterLT t s := by
  rw [lastLetterLE_def]

/-- `lastLetterLT` is irreflexive. -/
@[simp] theorem lastLetterLT_irrefl (t : YoungTableau μ) : ¬ lastLetterLT t t := by
  rintro ⟨k, hk, _⟩; exact Nat.lt_irrefl _ hk

/-- `lastLetterLT` is asymmetric. -/
theorem lastLetterLT_asymm {t s : YoungTableau μ} (h : lastLetterLT t s) : ¬ lastLetterLT s t := by
  rcases h with ⟨k₁, hlt₁, heq₁⟩; rintro ⟨k₂, hlt₂, heq₂⟩
  rcases lt_trichotomy k₁ k₂ with h₁₂ | rfl | h₂₁
  · have := heq₁ k₂ h₁₂; omega
  · omega
  · have := heq₂ k₁ h₂₁; omega

/-- `lastLetterLT` is transitive. -/
theorem lastLetterLT_trans {t s u : YoungTableau μ}
    (h₁ : lastLetterLT t s) (h₂ : lastLetterLT s u) : lastLetterLT t u := by
  rcases h₁ with ⟨k₁, hlt₁, heq₁⟩; rcases h₂ with ⟨k₂, hlt₂, heq₂⟩
  rcases lt_trichotomy k₁ k₂ with h₁₂ | rfl | h₂₁
  · exact ⟨k₂, heq₁ k₂ h₁₂ ▸ hlt₂, fun m hm => (heq₁ m (h₁₂.trans hm)).trans (heq₂ m hm)⟩
  · exact ⟨k₁, hlt₁.trans hlt₂, fun m hm => (heq₁ m hm).trans (heq₂ m hm)⟩
  · exact ⟨k₁, heq₂ k₁ h₂₁ ▸ hlt₁, fun m hm => (heq₁ m hm).trans (heq₂ m (h₂₁.trans hm))⟩

/-- Trichotomy for `lastLetterLT` up to row-index equality (equivalently tabloid equality). -/
theorem lastLetterLT_trichotomous (t s : YoungTableau μ) :
    lastLetterLT t s ∨ YoungTableau.rowIndex t = YoungTableau.rowIndex s ∨ lastLetterLT s t := by
  by_cases hrow : YoungTableau.rowIndex t = YoungTableau.rowIndex s
  · exact Or.inr (Or.inl hrow)
  · let S : Finset (Fin μ.card) :=
      Finset.univ.filter fun m => YoungTableau.rowIndex t m ≠ YoungTableau.rowIndex s m
    have hS : S.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hrow; funext m; by_contra hne
      have hm : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩
      rw [hempty] at hm; exact Finset.notMem_empty m hm
    let k := S.max' hS
    have hgt_eq : ∀ m : Fin μ.card, k < m →
        YoungTableau.rowIndex t m = YoungTableau.rowIndex s m := fun m hm => by
      by_contra hne
      exact absurd (Finset.le_max' S m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩))
        (not_le_of_gt hm)
    rcases lt_or_gt_of_ne (Finset.mem_filter.mp (Finset.max'_mem S hS)).2 with hlt | hgt
    · exact Or.inl ⟨k, hlt, hgt_eq⟩
    · exact Or.inr (Or.inr ⟨k, hgt, fun m hm => (hgt_eq m hm).symm⟩)

/-- `lastLetterLE` is reflexive. -/
@[simp] theorem lastLetterLE_refl (t : YoungTableau μ) : lastLetterLE t t := Or.inl rfl

/-- `lastLetterLT` depends only on the underlying tabloids. -/
theorem lastLetterLT_congr_tabloid {t₁ t₂ s₁ s₂ : YoungTableau μ}
    (ht : YoungTableau.tabloid t₁ = YoungTableau.tabloid t₂)
    (hs : YoungTableau.tabloid s₁ = YoungTableau.tabloid s₂) :
    lastLetterLT t₁ s₁ ↔ lastLetterLT t₂ s₂ := by
  rw [YoungTableau.tabloid_eq_iff_rowIndex_eq] at ht hs; simp only [lastLetterLT_iff, ht, hs]

/-- `lastLetterLE` depends only on the underlying tabloids. -/
theorem lastLetterLE_congr_tabloid {t₁ t₂ s₁ s₂ : YoungTableau μ}
    (ht : YoungTableau.tabloid t₁ = YoungTableau.tabloid t₂)
    (hs : YoungTableau.tabloid s₁ = YoungTableau.tabloid s₂) :
    lastLetterLE t₁ s₁ ↔ lastLetterLE t₂ s₂ := by
  have hlt := lastLetterLT_congr_tabloid ht hs
  rw [YoungTableau.tabloid_eq_iff_rowIndex_eq] at ht hs
  simp only [lastLetterLE_iff, ht, hs, hlt]

/-- Strict last-letter order descended to tabloids of shape `μ`. -/
def tabloidLastLetterLT
    (q₁ q₂ : Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ)) : Prop :=
  ∃ t₁ t₂ : YoungTableau μ,
    YoungTableau.tabloid t₁ = q₁ ∧ YoungTableau.tabloid t₂ = q₂ ∧ lastLetterLT t₁ t₂

/-- Definitional unfolding of `tabloidLastLetterLT`. -/
theorem tabloidLastLetterLT_def
    (q₁ q₂ : Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ)) :
    tabloidLastLetterLT q₁ q₂ =
      (∃ t₁ t₂ : YoungTableau μ,
        YoungTableau.tabloid t₁ = q₁ ∧ YoungTableau.tabloid t₂ = q₂ ∧ lastLetterLT t₁ t₂) := by
  rw [tabloidLastLetterLT]

/-- Evaluation of `tabloidLastLetterLT` on tabloids of tableaux. -/
@[simp]
theorem tabloidLastLetterLT_tabloid (t s : YoungTableau μ) :
    tabloidLastLetterLT (YoungTableau.tabloid t) (YoungTableau.tabloid s) ↔ lastLetterLT t s :=
  ⟨fun ⟨_, _, ht, hs, hlt⟩ => (lastLetterLT_congr_tabloid ht hs).mp hlt,
   fun hlt => ⟨t, s, rfl, rfl, hlt⟩⟩

/-- Non-strict last-letter order descended to tabloids of shape `μ`. -/
def tabloidLastLetterLE
    (q₁ q₂ : Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ)) : Prop :=
  q₁ = q₂ ∨ tabloidLastLetterLT q₁ q₂

/-- Definitional unfolding of `tabloidLastLetterLE`. -/
theorem tabloidLastLetterLE_def
    (q₁ q₂ : Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ)) :
    tabloidLastLetterLE q₁ q₂ = (q₁ = q₂ ∨ tabloidLastLetterLT q₁ q₂) := by
  rw [tabloidLastLetterLE]

/-- Evaluation of `tabloidLastLetterLE` on tabloids of tableaux. -/
@[simp]
theorem tabloidLastLetterLE_tabloid (t s : YoungTableau μ) :
    tabloidLastLetterLE (YoungTableau.tabloid t) (YoungTableau.tabloid s) ↔ lastLetterLE t s := by
  simp only [tabloidLastLetterLE_def, lastLetterLE_iff, YoungTableau.tabloid_eq_iff_rowIndex_eq,
    tabloidLastLetterLT_tabloid]

/-- `tabloidLastLetterLT` is a strict total order on tabloids of shape `μ`. -/
theorem isStrictTotalOrder_tabloidLastLetterLT (μ : YoungDiagram) :
    IsStrictTotalOrder
      (Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ)) tabloidLastLetterLT where
  irrefl q := by rcases YoungTableau.tabloid_surjective q with ⟨t, rfl⟩; simp
  trans q₁ q₂ q₃ h₁ h₂ := by
    rcases YoungTableau.tabloid_surjective q₁ with ⟨t₁, rfl⟩
    rcases YoungTableau.tabloid_surjective q₂ with ⟨t₂, rfl⟩
    rcases YoungTableau.tabloid_surjective q₃ with ⟨t₃, rfl⟩
    simp only [tabloidLastLetterLT_tabloid] at h₁ h₂ ⊢; exact lastLetterLT_trans h₁ h₂
  trichotomous q₁ q₂ h₁ h₂ := by
    rcases YoungTableau.tabloid_surjective q₁ with ⟨t₁, rfl⟩
    rcases YoungTableau.tabloid_surjective q₂ with ⟨t₂, rfl⟩
    simp only [tabloidLastLetterLT_tabloid] at h₁ h₂
    rw [YoungTableau.tabloid_eq_iff_rowIndex_eq]
    exact (lastLetterLT_trichotomous t₁ t₂).elim (absurd · h₁) fun h => h.elim id (absurd · h₂)

/-- Leading-term lemma for standard Young tableaux: applying any nontrivial permutation `c` in the
column subgroup of a standard tableau `T` strictly decreases `T` in the last-letter order. -/
theorem lastLetterLT_relabel_of_mem_colSubgroup
    (T : StandardYoungTableau μ) {c : Equiv.Perm (Fin μ.card)}
    (hc : c ∈ YoungTableau.colSubgroup T.toTableau) (hc1 : c ≠ 1) :
    lastLetterLT (YoungTableau.relabel c T.toTableau) T.toTableau := by
  let S : Finset (Fin μ.card) := Finset.univ.filter fun m => c⁻¹ m ≠ m
  have hS : S.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty; apply hc1
    have hinv : c⁻¹ = 1 := Equiv.ext fun m => by
      by_contra hne
      have hm : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩
      rw [hempty] at hm; exact Finset.notMem_empty m hm
    simpa using congrArg Inv.inv hinv
  let k := S.max' hS
  have hk_ne : c⁻¹ k ≠ k := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hck_lt : c⁻¹ k < k := lt_of_le_of_ne
    (Finset.le_max' S (c⁻¹ k)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq => hk_ne (c⁻¹.injective heq)⟩)) hk_ne
  have hcol : YoungTableau.colIndex T.toTableau (c⁻¹ k) = YoungTableau.colIndex T.toTableau k :=
    YoungTableau.mem_colSubgroup.mp (Subgroup.inv_mem _ hc) k
  refine ⟨k, by rw [YoungTableau.rowIndex_relabel]; exact (T.lt_iff_rowIndex_lt hcol).mp hck_lt,
    fun m hm => ?_⟩
  rw [YoungTableau.rowIndex_relabel]
  have hcm : c⁻¹ m = m := by
    by_contra hne
    exact absurd (Finset.le_max' S m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩))
      (not_le_of_gt hm)
  rw [hcm]

/-- Applying any permutation `c` in the column subgroup of a standard tableau `T` yields a tableau
at most `T` in the last-letter preorder. -/
theorem lastLetterLE_relabel_of_mem_colSubgroup
    (T : StandardYoungTableau μ) {c : Equiv.Perm (Fin μ.card)}
    (hc : c ∈ YoungTableau.colSubgroup T.toTableau) :
    lastLetterLE (YoungTableau.relabel c T.toTableau) T.toTableau := by
  by_cases hc1 : c = 1
  · subst hc1; rw [YoungTableau.relabel_one]; exact lastLetterLE_refl _
  · exact Or.inr (lastLetterLT_relabel_of_mem_colSubgroup T hc hc1)

/-- If `T` is standard and `lastLetterLT T.toTableau S`, then no row permutation of `S` can equal a
column permutation of `T`. -/
theorem not_exists_rowSubgroup_eq_colSubgroup_of_lastLetterLT
    (T : StandardYoungTableau μ) {S : YoungTableau μ} (h : lastLetterLT T.toTableau S) :
    ¬ ∃ r ∈ YoungTableau.rowSubgroup S, ∃ c ∈ YoungTableau.colSubgroup T.toTableau,
      YoungTableau.relabel r S = YoungTableau.relabel c T.toTableau := by
  rintro ⟨r, hr, c, hc, heq⟩
  have htab : YoungTableau.tabloid (YoungTableau.relabel c T.toTableau) = YoungTableau.tabloid S :=
    by rw [← heq, YoungTableau.tabloid_relabel]; exact YoungTableau.smul_tabloid_eq_self_iff.mpr hr
  rcases (lastLetterLE_congr_tabloid htab rfl).mp
    (lastLetterLE_relabel_of_mem_colSubgroup T hc) with hrow_eq | hlt
  · rw [← YoungTableau.tabloid_eq_iff_rowIndex_eq] at hrow_eq
    exact lastLetterLT_irrefl S ((lastLetterLT_congr_tabloid hrow_eq.symm rfl).mp h)
  · exact lastLetterLT_asymm h hlt

end LastLetter

/-! ### Part 3: Standard Tableaux of Size `n` and Bitableaux -/

/-- A standard Young tableau of size `n`, bundling its partition shape with a standard tableau. -/
@[ext]
structure StdTableau (n : ℕ) where
  /-- The underlying partition of `n`. -/
  shape : n.Partition
  /-- The standard Young tableau of shape `YoungDiagram.ofPartition shape`. -/
  tab : StandardYoungTableau (YoungDiagram.ofPartition shape)

namespace StdTableau

variable {n : ℕ}

/-- The row index of entry `i : Fin n` in a standard tableau of size `n`. -/
def rowOf (P : StdTableau n) (i : Fin n) : ℕ :=
  YoungTableau.rowIndex P.tab.toTableau (Fin.cast (YoungDiagram.card_ofPartition P.shape).symm i)

/-- Definitional unfolding of `StdTableau.rowOf`. -/
theorem rowOf_def (P : StdTableau n) :
    P.rowOf = fun i : Fin n =>
      YoungTableau.rowIndex P.tab.toTableau
        (Fin.cast (YoungDiagram.card_ofPartition P.shape).symm i) := by funext i; rw [rowOf]

/-- Evaluation of `StdTableau.rowOf` at an entry `i : Fin n`. -/
@[simp] theorem rowOf_apply (P : StdTableau n) (i : Fin n) :
    P.rowOf i =
      YoungTableau.rowIndex P.tab.toTableau
        (Fin.cast (YoungDiagram.card_ofPartition P.shape).symm i) := by rw [rowOf]

/-- Two standard tableaux of size `n` with equal shape and equal `rowOf` function are equal. -/
theorem rowOf_injective_of_shape_eq {P Q : StdTableau n}
    (hshape : P.shape = Q.shape) (hrow : P.rowOf = Q.rowOf) : P = Q := by
  rcases P with ⟨lam, T⟩; rcases Q with ⟨μ, U⟩; dsimp at hshape; subst hshape
  congr 1; apply StandardYoungTableau.rowIndex_injective; funext k
  simpa [rowOf_apply] using congrFun hrow (Fin.cast (YoungDiagram.card_ofPartition lam) k)

instance (n : ℕ) : DecidableEq (StdTableau n) := fun P Q =>
  decidable_of_iff (P.shape = Q.shape ∧ P.rowOf = Q.rowOf)
    ⟨fun ⟨hs, hr⟩ => rowOf_injective_of_shape_eq hs hr, fun h => h ▸ ⟨rfl, rfl⟩⟩

noncomputable instance (n : ℕ) : Fintype (StdTableau n) :=
  Fintype.ofEquiv (Σ lam : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition lam))
    { toFun := fun p => ⟨p.1, p.2⟩, invFun := fun P => ⟨P.shape, P.tab⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

/-- Strict total order on standard tableaux of size `n`: compare shapes lexicographically, then
break ties by the last-letter order. -/
def lt (P Q : StdTableau n) : Prop :=
  Nat.Partition.lexLT P.shape Q.shape ∨
    (P.shape = Q.shape ∧
      ∃ k : Fin n, P.rowOf k < Q.rowOf k ∧ ∀ m : Fin n, k < m → P.rowOf m = Q.rowOf m)

/-- Definitional unfolding of `StdTableau.lt`. -/
theorem lt_def (P Q : StdTableau n) :
    P.lt Q =
      (Nat.Partition.lexLT P.shape Q.shape ∨
        (P.shape = Q.shape ∧
          ∃ k : Fin n, P.rowOf k < Q.rowOf k ∧ ∀ m : Fin n, k < m → P.rowOf m = Q.rowOf m)) := by
  rw [lt]

private theorem same_shape_lt_iff_lastLetterLT {lam : n.Partition}
    (T U : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    (∃ k : Fin n, (mk lam T).rowOf k < (mk lam U).rowOf k ∧
      ∀ m : Fin n, k < m → (mk lam T).rowOf m = (mk lam U).rowOf m) ↔
      lastLetterLT T.toTableau U.toTableau := by
  let e : Fin n ≃o Fin (YoungDiagram.ofPartition lam).card :=
    Fin.castOrderIso (YoungDiagram.card_ofPartition lam).symm
  refine ⟨fun ⟨k, hk, hgt⟩ => ⟨e k, hk, fun m hm => ?_⟩, fun ⟨k, hk, hgt⟩ => ⟨e.symm k, ?_, ?_⟩⟩
  · simpa [e] using hgt (e.symm m) (by rw [← e.lt_iff_lt]; simpa using hm)
  · simpa [e] using hk
  · exact fun m hm => hgt (e m) (by rw [← e.symm.lt_iff_lt]; simpa using hm)

private theorem lt_irrefl' (P : StdTableau n) : ¬ P.lt P := by
  rintro (hlex | ⟨_, k, hk, _⟩)
  · exact Nat.Partition.lexLT_irrefl _ hlex
  · exact Nat.lt_irrefl _ hk

private theorem lt_asymm' {P Q : StdTableau n} (h : P.lt Q) : ¬ Q.lt P := by
  rcases h with hlex | ⟨hsh, k₁, hlt₁, heq₁⟩
  · rintro (hlex' | ⟨hsh', _⟩)
    · exact Nat.Partition.lexLT_asymm hlex hlex'
    · exact Nat.Partition.lexLT_irrefl _ (hsh' ▸ hlex)
  · rintro (hlex' | ⟨_, k₂, hlt₂, heq₂⟩)
    · exact Nat.Partition.lexLT_irrefl _ (hsh ▸ hlex')
    · rcases lt_trichotomy k₁ k₂ with h₁₂ | rfl | h₂₁
      · have := heq₁ k₂ h₁₂; omega
      · omega
      · have := heq₂ k₁ h₂₁; omega

private theorem lt_trans' {P Q R : StdTableau n} (h₁ : P.lt Q) (h₂ : Q.lt R) : P.lt R := by
  rw [lt_def] at h₁ h₂ ⊢
  rcases h₁ with hlex₁ | ⟨hsh₁, k₁, hlt₁, heq₁⟩
  · exact h₂.elim (Or.inl ∘ Nat.Partition.lexLT_trans hlex₁) fun ⟨hsh₂, _⟩ => Or.inl (hsh₂ ▸ hlex₁)
  · rcases h₂ with hlex₂ | ⟨hsh₂, k₂, hlt₂, heq₂⟩
    · exact Or.inl (hsh₁.symm ▸ hlex₂)
    · refine Or.inr ⟨hsh₁.trans hsh₂, ?_⟩
      rcases lt_trichotomy k₁ k₂ with h₁₂ | rfl | h₂₁
      · exact ⟨k₂, heq₁ k₂ h₁₂ ▸ hlt₂, fun m hm => (heq₁ m (h₁₂.trans hm)).trans (heq₂ m hm)⟩
      · exact ⟨k₁, hlt₁.trans hlt₂, fun m hm => (heq₁ m hm).trans (heq₂ m hm)⟩
      · exact ⟨k₁, heq₂ k₁ h₂₁ ▸ hlt₁, fun m hm => (heq₁ m hm).trans (heq₂ m (h₂₁.trans hm))⟩

private theorem lt_trichotomous' (P Q : StdTableau n) : P.lt Q ∨ P = Q ∨ Q.lt P := by
  rcases Nat.Partition.lexLT_trichotomous P.shape Q.shape with hlex | hsh | hlex
  · exact Or.inl (Or.inl hlex)
  · rcases P with ⟨lam, T⟩; rcases Q with ⟨μ, U⟩; dsimp at hsh; subst hsh
    rcases lastLetterLT_trichotomous T.toTableau U.toTableau with hlt | hrow | hlt
    · exact Or.inl (Or.inr ⟨rfl, (same_shape_lt_iff_lastLetterLT T U).mpr hlt⟩)
    · exact Or.inr (Or.inl (by congr 1; exact StandardYoungTableau.rowIndex_injective _ hrow))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, (same_shape_lt_iff_lastLetterLT U T).mpr hlt⟩))
  · exact Or.inr (Or.inr (Or.inl hlex))

noncomputable instance (n : ℕ) : LinearOrder (StdTableau n) where
  le P Q := P = Q ∨ P.lt Q
  lt := lt
  le_refl _ := Or.inl rfl
  le_trans _ _ _ h₁ h₂ := by
    exact h₁.elim (· ▸ h₂) fun h₁ => h₂.elim (· ▸ Or.inr h₁) fun h₂ => Or.inr (lt_trans' h₁ h₂)
  le_antisymm _ _ h₁ h₂ := by
    exact h₁.elim id fun h₁ => h₂.elim Eq.symm fun h₂ => False.elim (lt_asymm' h₁ h₂)
  le_total a b := by
    exact (lt_trichotomous' a b).elim (Or.inl ∘ Or.inr)
      fun h => h.elim (Or.inl ∘ Or.inl) (Or.inr ∘ Or.inr)
  lt_iff_le_not_ge _ _ := by
    exact ⟨fun h => ⟨Or.inr h, fun hba => hba.elim (fun e => lt_irrefl' _ (e ▸ h)) (lt_asymm' h)⟩,
      fun ⟨h, hnot⟩ => h.elim (fun e => False.elim (hnot (Or.inl e.symm))) id⟩
  toDecidableLE := Classical.decRel fun P Q : StdTableau n => P = Q ∨ P.lt Q
  toDecidableEq := inferInstance
  toDecidableLT := Classical.decRel lt

/-- Characterization of `<` on `StdTableau n`. -/
theorem lt_iff {P Q : StdTableau n} :
    P < Q ↔ Nat.Partition.lexLT P.shape Q.shape ∨
      (P.shape = Q.shape ∧
        ∃ k : Fin n, P.rowOf k < Q.rowOf k ∧ ∀ m : Fin n, k < m → P.rowOf m = Q.rowOf m) := by
  change P.lt Q ↔ _; rw [lt_def]

/-- Characterization of `≤` on `StdTableau n`. -/
theorem le_iff {P Q : StdTableau n} : P ≤ Q ↔ P = Q ∨ P < Q := Iff.rfl

/-- On standard tableaux of the same shape, `StdTableau` order agrees with `lastLetterLT`. -/
theorem mk_lt_mk_iff {lam : n.Partition}
    (T U : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    (⟨lam, T⟩ : StdTableau n) < ⟨lam, U⟩ ↔ lastLetterLT T.toTableau U.toTableau := by
  rw [lt_iff]; simp only [Nat.Partition.lexLT_irrefl, false_or, true_and]
  exact same_shape_lt_iff_lastLetterLT T U

/-- If `P.shape = Q.shape`, then `P < Q` iff `lastLetterLT (h ▸ P.tab.toTableau) Q.tab.toTableau`.
-/
theorem lt_iff_lastLetterLT_of_shape_eq {P Q : StdTableau n} (h : P.shape = Q.shape) :
    P < Q ↔ lastLetterLT (h ▸ P.tab.toTableau) Q.tab.toTableau := by
  rcases P with ⟨lam, T⟩; rcases Q with ⟨μ, U⟩; dsimp at h; subst h; exact mk_lt_mk_iff T U

/-- If `P < Q` in `StdTableau n`, then `Nat.Partition.lexLE P.shape Q.shape`. -/
theorem shape_lexLE_of_lt {P Q : StdTableau n} (h : P < Q) :
    Nat.Partition.lexLE P.shape Q.shape :=
  (lt_iff.mp h).elim Or.inr fun ⟨hsh, _⟩ => Or.inl hsh

/-- If `P ≤ Q` in `StdTableau n`, then `Nat.Partition.lexLE P.shape Q.shape`. -/
theorem shape_lexLE_of_le {P Q : StdTableau n} (h : P ≤ Q) :
    Nat.Partition.lexLE P.shape Q.shape :=
  (le_iff.mp h).elim (· ▸ Nat.Partition.lexLE_refl _) shape_lexLE_of_lt

end StdTableau

/-- Every `n : ℕ` admits at least one standard Young tableau of size `n`. -/
theorem nonempty_stdTableau (n : ℕ) : Nonempty (StdTableau n) :=
  ⟨⟨Nat.Partition.indiscrete n, StandardYoungTableau.rowSuperstandard _⟩⟩

instance (n : ℕ) : Nonempty (StdTableau n) := nonempty_stdTableau n

/-- A bitableau of size `n`: a pair of Young tableaux of the same partition shape. -/
@[ext]
structure Bitableau (n : ℕ) where
  /-- The common partition shape of the two tableaux. -/
  shape : n.Partition
  /-- The left Young tableau. -/
  left : YoungTableau (YoungDiagram.ofPartition shape)
  /-- The right Young tableau. -/
  right : YoungTableau (YoungDiagram.ofPartition shape)

instance (n : ℕ) : DecidableEq (Bitableau n) :=
  Equiv.decidableEq
    { toFun := fun B : Bitableau n => (⟨B.shape, B.left, B.right⟩ :
        Σ lam : n.Partition,
          YoungTableau (YoungDiagram.ofPartition lam) ×
            YoungTableau (YoungDiagram.ofPartition lam))
      invFun := fun p => ⟨p.1, p.2.1, p.2.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }

instance (n : ℕ) : Fintype (Bitableau n) :=
  Fintype.ofEquiv
    (Σ lam : n.Partition,
      YoungTableau (YoungDiagram.ofPartition lam) × YoungTableau (YoungDiagram.ofPartition lam))
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩, invFun := fun B => ⟨B.shape, B.left, B.right⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

/-- A half-standard bitableau of size `n`: a pair of same-shape tableaux whose left tableau is
standard. -/
@[ext]
structure HalfStdBitableau (n : ℕ) where
  /-- The common partition shape. -/
  shape : n.Partition
  /-- The standard left tableau. -/
  left : StandardYoungTableau (YoungDiagram.ofPartition shape)
  /-- The right Young tableau. -/
  right : YoungTableau (YoungDiagram.ofPartition shape)

namespace HalfStdBitableau

variable {n : ℕ}

/-- Forget standardness of the left tableau of a half-standard bitableau. -/
def toBitableau (B : HalfStdBitableau n) : Bitableau n := ⟨B.shape, B.left.toTableau, B.right⟩

/-- Definitional unfolding of `HalfStdBitableau.toBitableau`. -/
theorem toBitableau_def (B : HalfStdBitableau n) :
    B.toBitableau = ⟨B.shape, B.left.toTableau, B.right⟩ := by rw [toBitableau]

/-- Extract the left standard tableau of a half-standard bitableau as a `StdTableau n`. -/
def leftStd (B : HalfStdBitableau n) : StdTableau n := ⟨B.shape, B.left⟩

/-- Definitional unfolding of `HalfStdBitableau.leftStd`. -/
theorem leftStd_def (B : HalfStdBitableau n) : B.leftStd = ⟨B.shape, B.left⟩ := by rw [leftStd]

/-- `HalfStdBitableau.toBitableau` is injective. -/
theorem toBitableau_injective (n : ℕ) : Function.Injective (toBitableau (n := n)) := by
  rintro ⟨lam, T₁, S₁⟩ ⟨μ, T₂, S₂⟩ h
  rw [toBitableau_def, toBitableau_def] at h
  have hsh : lam = μ := congrArg Bitableau.shape h; subst hsh
  have hinj := (Bitableau.mk.injEq lam T₁.toTableau S₁ lam T₂.toTableau S₂).mp h
  have hL : T₁.toTableau = T₂.toTableau := eq_of_heq hinj.2.1
  have hR : S₁ = S₂ := eq_of_heq hinj.2.2
  have hT : T₁ = T₂ := StandardYoungTableau.ext fun c => by
    simpa [StandardYoungTableau.toTableau_apply] using congrFun (congrArg DFunLike.coe hL) c
  subst hT hR; rfl

instance (n : ℕ) : DecidableEq (HalfStdBitableau n) := fun B C =>
  decidable_of_iff (B.toBitableau = C.toBitableau) (toBitableau_injective n).eq_iff

noncomputable instance (n : ℕ) : Fintype (HalfStdBitableau n) :=
  Fintype.ofEquiv
    (Σ lam : n.Partition,
      StandardYoungTableau (YoungDiagram.ofPartition lam) ×
        YoungTableau (YoungDiagram.ofPartition lam))
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩, invFun := fun B => ⟨B.shape, B.left, B.right⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

end HalfStdBitableau

/-- A standard bitableau of size `n`: a pair of standard Young tableaux of the same partition
shape. -/
@[ext]
structure StdBitableau (n : ℕ) where
  /-- The common partition shape. -/
  shape : n.Partition
  /-- The left standard Young tableau. -/
  left : StandardYoungTableau (YoungDiagram.ofPartition shape)
  /-- The right standard Young tableau. -/
  right : StandardYoungTableau (YoungDiagram.ofPartition shape)

namespace StdBitableau

variable {n : ℕ}

/-- View a standard bitableau as a half-standard bitableau. -/
def toHalfStd (B : StdBitableau n) : HalfStdBitableau n := ⟨B.shape, B.left, B.right.toTableau⟩

/-- Definitional unfolding of `StdBitableau.toHalfStd`. -/
theorem toHalfStd_def (B : StdBitableau n) :
    B.toHalfStd = ⟨B.shape, B.left, B.right.toTableau⟩ := by rw [toHalfStd]

/-- View a standard bitableau as a general bitableau. -/
def toBitableau (B : StdBitableau n) : Bitableau n :=
  ⟨B.shape, B.left.toTableau, B.right.toTableau⟩

/-- Definitional unfolding of `StdBitableau.toBitableau`. -/
theorem toBitableau_def (B : StdBitableau n) :
    B.toBitableau = ⟨B.shape, B.left.toTableau, B.right.toTableau⟩ := by rw [toBitableau]

/-- The left standard tableau of a standard bitableau as a `StdTableau n`. -/
def leftStd (B : StdBitableau n) : StdTableau n := ⟨B.shape, B.left⟩

/-- Definitional unfolding of `StdBitableau.leftStd`. -/
theorem leftStd_def (B : StdBitableau n) : B.leftStd = ⟨B.shape, B.left⟩ := by rw [leftStd]

/-- The right standard tableau of a standard bitableau as a `StdTableau n`. -/
def rightStd (B : StdBitableau n) : StdTableau n := ⟨B.shape, B.right⟩

/-- Definitional unfolding of `StdBitableau.rightStd`. -/
theorem rightStd_def (B : StdBitableau n) : B.rightStd = ⟨B.shape, B.right⟩ := by rw [rightStd]

/-- Two standard bitableaux are equal if their `leftStd` and `rightStd` projections agree. -/
theorem ext_std {B C : StdBitableau n}
    (hL : B.leftStd = C.leftStd) (hR : B.rightStd = C.rightStd) : B = C := by
  rcases B with ⟨lam, L₁, R₁⟩; rcases C with ⟨μ, L₂, R₂⟩
  have hsh : lam = μ := congrArg StdTableau.shape hL; subst hsh
  rw [leftStd_def, leftStd_def] at hL; rw [rightStd_def, rightStd_def] at hR
  cases hL; cases hR; rfl

/-- Equivalence between `StdBitableau n` and the codomain of `TauCeti.rsk n`. -/
def equivSigma (n : ℕ) :
    StdBitableau n ≃
      Σ lam : n.Partition,
        StandardYoungTableau (YoungDiagram.ofPartition lam) ×
          StandardYoungTableau (YoungDiagram.ofPartition lam) where
  toFun B := ⟨B.shape, B.left, B.right⟩
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `StdBitableau.equivSigma`. -/
@[simp] theorem equivSigma_apply (B : StdBitableau n) :
    equivSigma n B = ⟨B.shape, B.left, B.right⟩ := by rw [equivSigma]; rfl

/-- Evaluation of `(StdBitableau.equivSigma n).symm`. -/
@[simp] theorem equivSigma_symm_apply
    (p : Σ lam : n.Partition,
      StandardYoungTableau (YoungDiagram.ofPartition lam) ×
        StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    (equivSigma n).symm p = ⟨p.1, p.2.1, p.2.2⟩ := by rw [equivSigma]; rfl

instance (n : ℕ) : DecidableEq (StdBitableau n) := fun B C =>
  decidable_of_iff (B.leftStd = C.leftStd ∧ B.rightStd = C.rightStd)
    ⟨fun ⟨hL, hR⟩ => ext_std hL hR, fun h => h ▸ ⟨rfl, rfl⟩⟩

noncomputable instance (n : ℕ) : Fintype (StdBitableau n) :=
  Fintype.ofEquiv _ (equivSigma n).symm

noncomputable instance (n : ℕ) : LinearOrder (StdBitableau n) :=
  LinearOrder.lift' (fun B : StdBitableau n => toLex (B.leftStd, B.rightStd)) fun _ _ h =>
    ext_std (congrArg (fun p => (ofLex p).1) h) (congrArg (fun p => (ofLex p).2) h)

end StdBitableau

/-- Bijection between standard bitableaux of size `n` and permutations of `Fin n`, induced by the
Robinson–Schensted–Knuth correspondence `TauCeti.rsk n`. -/
noncomputable def stdBitableauEquivPerm (n : ℕ) : StdBitableau n ≃ Equiv.Perm (Fin n) :=
  (StdBitableau.equivSigma n).trans (TauCeti.rsk n).symm

/-- Definitional unfolding of `stdBitableauEquivPerm`. -/
theorem stdBitableauEquivPerm_def (n : ℕ) :
    stdBitableauEquivPerm n = (StdBitableau.equivSigma n).trans (TauCeti.rsk n).symm := by
  rw [stdBitableauEquivPerm]

/-- Evaluation of `stdBitableauEquivPerm`. -/
@[simp] theorem stdBitableauEquivPerm_apply {n : ℕ} (B : StdBitableau n) :
    stdBitableauEquivPerm n B = (TauCeti.rsk n).symm ⟨B.shape, B.left, B.right⟩ := by
  rw [stdBitableauEquivPerm_def]; rfl

/-- Evaluation of `(stdBitableauEquivPerm n).symm`. -/
@[simp] theorem stdBitableauEquivPerm_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (stdBitableauEquivPerm n).symm σ =
      ⟨(TauCeti.rsk n σ).1, (TauCeti.rsk n σ).2.1, (TauCeti.rsk n σ).2.2⟩ := by
  rw [stdBitableauEquivPerm_def]; rfl

/-- The number of standard bitableaux of size `n` is `n!`. -/
theorem card_stdBitableau (n : ℕ) : Fintype.card (StdBitableau n) = n.factorial := by
  rw [Fintype.card_congr (stdBitableauEquivPerm n), Fintype.card_perm, Fintype.card_fin]

/-- The Robinson–Schensted–Knuth degree identity: the sum of squares of the numbers of standard
Young tableaux over all partitions of `n` equals `n!`. -/
theorem sum_sq_standardCount (n : ℕ) :
    ∑ lam : n.Partition, (standardCount (YoungDiagram.ofPartition lam)) ^ 2 = n.factorial := by
  have hcard : Fintype.card (StdBitableau n) =
      ∑ lam : n.Partition, (standardCount (YoungDiagram.ofPartition lam)) ^ 2 := by
    rw [Fintype.card_congr (StdBitableau.equivSigma n), Fintype.card_sigma]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [Fintype.card_prod, standardCount_def, sq]
  rw [← hcard, card_stdBitableau]

/-- Characterization of `<` on `StdBitableau n`. -/
theorem stdBitableau_lt_iff {n : ℕ} {B C : StdBitableau n} :
    B < C ↔ B.leftStd < C.leftStd ∨ (B.leftStd = C.leftStd ∧ B.rightStd < C.rightStd) :=
  Prod.Lex.lt_iff

/-- Characterization of `≤` on `StdBitableau n`. -/
theorem stdBitableau_le_iff {n : ℕ} {B C : StdBitableau n} :
    B ≤ C ↔ B.leftStd < C.leftStd ∨ (B.leftStd = C.leftStd ∧ B.rightStd ≤ C.rightStd) :=
  Prod.Lex.le_iff

/-- If `B < C` in `StdBitableau n`, then `B.leftStd ≤ C.leftStd`. -/
theorem stdBitableau_leftStd_le_of_lt {n : ℕ} {B C : StdBitableau n} (h : B < C) :
    B.leftStd ≤ C.leftStd := (stdBitableau_lt_iff.mp h).elim le_of_lt (le_of_eq ·.1)

/-- If `B < C` in `StdBitableau n`, then either `B.leftStd < C.leftStd` or
`B.rightStd < C.rightStd`. -/
theorem stdBitableau_leftStd_lt_or_rightStd_lt_of_lt {n : ℕ} {B C : StdBitableau n} (h : B < C) :
    B.leftStd < C.leftStd ∨ B.rightStd < C.rightStd :=
  (stdBitableau_lt_iff.mp h).elim Or.inl (Or.inr ·.2)

/-- If `B < C` in `StdBitableau n`, then `B.shape` is lexicographically at most `C.shape`. -/
theorem stdBitableau_shape_lexLE_of_lt {n : ℕ} {B C : StdBitableau n} (h : B < C) :
    Nat.Partition.lexLE B.shape C.shape :=
  StdTableau.shape_lexLE_of_le (stdBitableau_leftStd_le_of_lt h)

end RepresentationTheory.SymmetricGroup

end
