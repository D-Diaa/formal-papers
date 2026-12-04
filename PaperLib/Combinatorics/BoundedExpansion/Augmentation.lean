module

public import PaperLib.Combinatorics.BoundedExpansion.GradStability

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Converging Directed Paths, $(a, b)$-Augmentations, and Arc-Word Rooted Forests

This module develops $(a, b)$-converging directed paths, $(a, b)$-augmentations of finite
digraphs, separating vertex and arc colorings, bidirectional prefix dichotomy, and monochromatic
arc-word rooted forests:

1. **Directed paths, converging pairs, and $(a, b)$-augmentations (`Digraph.IsDirPath`,
   `Digraph.IsConvergingPair`, `Digraph.IsABReachable`, `Digraph.IsABAugmentation`)**: symmetry and
   monotonicity of $(a, b)$-reachability and $(a, b)$-augmentations.
2. **Vertex and arc colorings and rooted forests**: vertex colorings separating $(a, b)$-reachable
   pairs (`Digraph.exists_vertexColoring_of_isABAugmentation`), arc colorings separating converging
   pairs of lengths at most `(a + 1, b + 1)` (`Digraph.exists_arcColoring_of_isABAugmentation`),
   and shared-prefix / rooted-forest structure for `Digraph.colorWordDigraph`
   (`Digraph.IsABAugmentation.exists_arcColoring_prefix_and_isRootedForest`).

## Main declarations

- `Digraph.IsDirPath`, `Digraph.IsConvergingPair`, `Digraph.IsABReachable`,
  `Digraph.IsABAugmentation`, `Digraph.colorWordDigraph`, `Digraph.headIndexedArcColoring`
- `Digraph.exists_vertexColoring_of_isABAugmentation`,
  `Digraph.exists_arcColoring_of_isABAugmentation`,
  `Digraph.IsABAugmentation.exists_arcColoring_prefix_and_isRootedForest`
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

section ConvergingPathsAndColorings

variable {V : Type*}

/-- A parameterized simple directed path `P : Fin (ℓ + 1) → V` of arc-length `ℓ` in `D`:
`P` is injective and every consecutive pair `(P i.castSucc, P i.succ)` is an arc of `D`. -/
def IsDirPath (D : Digraph V) {ℓ : ℕ} (P : Fin (ℓ + 1) → V) : Prop :=
  Function.Injective P ∧ ∀ i : Fin ℓ, D.Adj (P i.castSucc) (P i.succ)

/-- Definitional unfolding of `Digraph.IsDirPath`. -/
lemma isDirPath_def (D : Digraph V) {ℓ : ℕ} (P : Fin (ℓ + 1) → V) :
    D.IsDirPath P = (Function.Injective P ∧ ∀ i : Fin ℓ, D.Adj (P i.castSucc) (P i.succ)) := rfl

/-- Any prefix of length `m ≤ ℓ` of a directed path `P` is a directed path. -/
theorem IsDirPath.prefix {D : Digraph V} {ℓ m : ℕ} {P : Fin (ℓ + 1) → V}
    (hP : D.IsDirPath P) (hm : m ≤ ℓ) :
    D.IsDirPath (fun i : Fin (m + 1) ↦ P (Fin.castLE (Nat.add_le_add_right hm 1) i)) := by
  refine ⟨fun i j hij ↦ Fin.castLE_injective _ (hP.1 hij), fun i ↦ ?_⟩
  dsimp only
  exact hP.2 (Fin.castLE hm i)

/-- Any suffix from index `m ≤ ℓ` of a directed path `P` is a directed path of length `ℓ - m`. -/
theorem IsDirPath.suffix {D : Digraph V} {ℓ m : ℕ} {P : Fin (ℓ + 1) → V}
    (hP : D.IsDirPath P) (hm : m ≤ ℓ) :
    D.IsDirPath (fun i : Fin (ℓ - m + 1) ↦ P ⟨m + i.1, by omega⟩) := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have heq := Fin.mk.inj_iff.mp (hP.1 hij)
    exact Fin.ext (by omega)
  · dsimp only
    have hc : (⟨m + i.castSucc.1, by omega⟩ : Fin (ℓ + 1)) =
        (⟨m + i.1, by omega⟩ : Fin ℓ).castSucc := rfl
    have hs : (⟨m + i.succ.1, by omega⟩ : Fin (ℓ + 1)) =
        (⟨m + i.1, by omega⟩ : Fin ℓ).succ := by ext; simp [Nat.add_assoc]
    rw [hc, hs]
    exact hP.2 ⟨m + i.1, by omega⟩

/-- Two directed paths `P₁ : Fin (ℓ₁ + 1) → V` and `P₂ : Fin (ℓ₂ + 1) → V` form a *converging pair*
in `D` if they share the same terminal vertex `P₁ (Fin.last ℓ₁) = P₂ (Fin.last ℓ₂)`, neither
internal vertex set intersects the other path, and they share no underlying edge. -/
def IsConvergingPair (D : Digraph V) {ℓ₁ ℓ₂ : ℕ}
    (P₁ : Fin (ℓ₁ + 1) → V) (P₂ : Fin (ℓ₂ + 1) → V) : Prop :=
  D.IsDirPath P₁ ∧ D.IsDirPath P₂ ∧ P₁ (Fin.last ℓ₁) = P₂ (Fin.last ℓ₂) ∧
    (∀ i : Fin (ℓ₁ + 1), 0 < i.1 → i.1 < ℓ₁ → ∀ j : Fin (ℓ₂ + 1), P₁ i ≠ P₂ j) ∧
    (∀ j : Fin (ℓ₂ + 1), 0 < j.1 → j.1 < ℓ₂ → ∀ i : Fin (ℓ₁ + 1), P₂ j ≠ P₁ i) ∧
    (∀ (i : Fin ℓ₁) (j : Fin ℓ₂),
      ¬((P₁ i.castSucc = P₂ j.castSucc ∧ P₁ i.succ = P₂ j.succ) ∨
        (P₁ i.castSucc = P₂ j.succ ∧ P₁ i.succ = P₂ j.castSucc)))

/-- Definitional unfolding of `Digraph.IsConvergingPair`. -/
lemma isConvergingPair_def (D : Digraph V) {ℓ₁ ℓ₂ : ℕ}
    (P₁ : Fin (ℓ₁ + 1) → V) (P₂ : Fin (ℓ₂ + 1) → V) :
    D.IsConvergingPair P₁ P₂ =
      (D.IsDirPath P₁ ∧ D.IsDirPath P₂ ∧ P₁ (Fin.last ℓ₁) = P₂ (Fin.last ℓ₂) ∧
        (∀ i : Fin (ℓ₁ + 1), 0 < i.1 → i.1 < ℓ₁ → ∀ j : Fin (ℓ₂ + 1), P₁ i ≠ P₂ j) ∧
        (∀ j : Fin (ℓ₂ + 1), 0 < j.1 → j.1 < ℓ₂ → ∀ i : Fin (ℓ₁ + 1), P₂ j ≠ P₁ i) ∧
        (∀ (i : Fin ℓ₁) (j : Fin ℓ₂),
          ¬((P₁ i.castSucc = P₂ j.castSucc ∧ P₁ i.succ = P₂ j.succ) ∨
            (P₁ i.castSucc = P₂ j.succ ∧ P₁ i.succ = P₂ j.castSucc)))) := rfl

/-- Swapping the two arms of a converging pair yields a converging pair. -/
theorem IsConvergingPair.symm {D : Digraph V} {ℓ₁ ℓ₂ : ℕ}
    {P₁ : Fin (ℓ₁ + 1) → V} {P₂ : Fin (ℓ₂ + 1) → V} (h : D.IsConvergingPair P₁ P₂) :
    D.IsConvergingPair P₂ P₁ := by
  refine ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.2.1, h.2.2.2.1, fun j i hor ↦ h.2.2.2.2.2 i j ?_⟩
  rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1.symm, h2.symm⟩
  · exact .inr ⟨h2.symm, h1.symm⟩

/-- When `P₁ 0 ≠ P₂ 0`, two converging paths intersect exclusively at their common terminal vertex
`(Fin.last ℓ₁, Fin.last ℓ₂)`. -/
theorem IsConvergingPair.eq_last_of_ne_start {D : Digraph V} {ℓ₁ ℓ₂ : ℕ}
    {P₁ : Fin (ℓ₁ + 1) → V} {P₂ : Fin (ℓ₂ + 1) → V} (h : D.IsConvergingPair P₁ P₂)
    (hne : P₁ 0 ≠ P₂ 0) {i : Fin (ℓ₁ + 1)} {j : Fin (ℓ₂ + 1)} (hij : P₁ i = P₂ j) :
    i = Fin.last ℓ₁ ∧ j = Fin.last ℓ₂ := by
  have hi_cases : i.1 = 0 ∨ i = Fin.last ℓ₁ := by
    by_cases h0 : i.1 = 0
    · exact .inl h0
    · by_cases hl : i.1 = ℓ₁
      · exact .inr (Fin.ext hl)
      · exact (h.2.2.2.1 i (by omega) (by omega) j hij).elim
  have hj_cases : j.1 = 0 ∨ j = Fin.last ℓ₂ := by
    by_cases h0 : j.1 = 0
    · exact .inl h0
    · by_cases hl : j.1 = ℓ₂
      · exact .inr (Fin.ext hl)
      · exact (h.2.2.2.2.1 j (by omega) (by omega) i hij.symm).elim
  rcases hi_cases with hi0 | rfl <;> rcases hj_cases with hj0 | rfl
  · have hi_eq : i = 0 := Fin.ext hi0
    have hj_eq : j = 0 := Fin.ext hj0
    subst hi_eq hj_eq
    exact (hne hij).elim
  · have hi_eq : i = 0 := Fin.ext hi0
    subst hi_eq
    have heq_last : P₁ 0 = P₁ (Fin.last ℓ₁) := hij.trans h.2.2.1.symm
    exact ⟨h.1.1 heq_last, rfl⟩
  · have hj_eq : j = 0 := Fin.ext hj0
    subst hj_eq
    have heq_last : P₂ 0 = P₂ (Fin.last ℓ₂) := hij.symm.trans h.2.2.1
    exact ⟨rfl, h.2.1.1 heq_last⟩
  · exact ⟨rfl, rfl⟩

/-- Conversely, any two directed paths `P₁` and `P₂` that meet exclusively at their common terminal
vertex `(Fin.last ℓ₁, Fin.last ℓ₂)` form a converging pair. -/
theorem isConvergingPair_of_only_last_inter {D : Digraph V} {ℓ₁ ℓ₂ : ℕ}
    {P₁ : Fin (ℓ₁ + 1) → V} {P₂ : Fin (ℓ₂ + 1) → V} (hP₁ : D.IsDirPath P₁)
    (hP₂ : D.IsDirPath P₂) (hlast : P₁ (Fin.last ℓ₁) = P₂ (Fin.last ℓ₂))
    (hinter : ∀ (i : Fin (ℓ₁ + 1)) (j : Fin (ℓ₂ + 1)),
      P₁ i = P₂ j → i = Fin.last ℓ₁ ∧ j = Fin.last ℓ₂) :
    D.IsConvergingPair P₁ P₂ := by
  refine ⟨hP₁, hP₂, hlast, ?_, ?_, ?_⟩
  · intro i _ hi_lt j hij
    have hl := (hinter i j hij).1
    exact absurd (congrArg Fin.val hl) (by dsimp; omega)
  · intro j _ hj_lt i hji
    have hl := (hinter i j hji.symm).2
    exact absurd (congrArg Fin.val hl) (by dsimp; omega)
  · intro i j hor
    rcases hor with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have hl := (hinter i.castSucc j.castSucc h1).1
      exact absurd (congrArg Fin.val hl) (by have := i.isLt; dsimp; omega)
    · have hl1 := (hinter i.castSucc j.succ h1).1
      exact absurd (congrArg Fin.val hl1) (by have := i.isLt; dsimp; omega)

/-- Vertex `y` is *$(a, b)$-reachable* from `x` in `D` if `x ≠ y` and there exist a converging pair
`(P₁, P₂)` from `x` and `y` of lengths `ℓ₁ ≤ a` and `ℓ₂ ≤ b`. -/
def IsABReachable (D : Digraph V) (a b : ℕ) (x y : V) : Prop :=
  x ≠ y ∧ ∃ (ℓ₁ ℓ₂ : ℕ) (P₁ : Fin (ℓ₁ + 1) → V) (P₂ : Fin (ℓ₂ + 1) → V),
    ℓ₁ ≤ a ∧ ℓ₂ ≤ b ∧ P₁ 0 = x ∧ P₂ 0 = y ∧ D.IsConvergingPair P₁ P₂

/-- Definitional unfolding of `Digraph.IsABReachable`. -/
lemma isABReachable_def (D : Digraph V) (a b : ℕ) (x y : V) :
    D.IsABReachable a b x y =
      (x ≠ y ∧ ∃ (ℓ₁ ℓ₂ : ℕ) (P₁ : Fin (ℓ₁ + 1) → V) (P₂ : Fin (ℓ₂ + 1) → V),
        ℓ₁ ≤ a ∧ ℓ₂ ≤ b ∧ P₁ 0 = x ∧ P₂ 0 = y ∧ D.IsConvergingPair P₁ P₂) := rfl

/-- Symmetry of `(a, b)`-reachability under swapping `(a, b)` and `(x, y)`. -/
theorem IsABReachable.symm_params {D : Digraph V} {a b : ℕ} {x y : V}
    (h : D.IsABReachable a b x y) : D.IsABReachable b a y x := by
  obtain ⟨hne, ℓ₁, ℓ₂, P₁, P₂, h₁, h₂, hx, hy, hconv⟩ := h
  exact ⟨hne.symm, ℓ₂, ℓ₁, P₂, P₁, h₂, h₁, hy, hx, hconv.symm⟩

/-- Monotonicity of `(a, b)`-reachability in the length bounds `(a, b)`. -/
theorem IsABReachable.mono {D : Digraph V} {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    {x y : V} (h : D.IsABReachable a₁ b₁ x y) : D.IsABReachable a₂ b₂ x y := by
  obtain ⟨hne, ℓ₁, ℓ₂, P₁, P₂, h₁, h₂, hx, hy, hconv⟩ := h
  exact ⟨hne, ℓ₁, ℓ₂, P₁, P₂, h₁.trans ha, h₂.trans hb, hx, hy, hconv⟩

/-- No pair of vertices is `(0, 0)`-reachable. -/
@[simp]
theorem not_isABReachable_zero_zero (D : Digraph V) (x y : V) : ¬ D.IsABReachable 0 0 x y := by
  rintro ⟨hne, ℓ₁, ℓ₂, P₁, P₂, h₁, h₂, rfl, rfl, hconv⟩
  have hℓ₁ : ℓ₁ = 0 := Nat.eq_zero_of_le_zero h₁
  have hℓ₂ : ℓ₂ = 0 := Nat.eq_zero_of_le_zero h₂
  subst hℓ₁ hℓ₂
  exact hne hconv.2.2.1

/-- Along any single directed path `P : Fin (ℓ + 1) → V` with `i < j`, `P j` is
`(j - i, 0)`-reachable from `P i`. -/
theorem IsDirPath.isABReachable_of_lt {D : Digraph V} {ℓ : ℕ} {P : Fin (ℓ + 1) → V}
    (hP : D.IsDirPath P) {i j : Fin (ℓ + 1)} (hij : i < j) :
    D.IsABReachable (j.1 - i.1) 0 (P i) (P j) := by
  let d := j.1 - i.1
  let Q₁ : Fin (d + 1) → V := fun k ↦ P ⟨i.1 + k.1, by omega⟩
  let Q₂ : Fin 1 → V := fun _ ↦ P j
  have hQ₁ : D.IsDirPath Q₁ := by
    refine ⟨fun k₁ k₂ hk ↦ ?_, fun k ↦ ?_⟩
    · have heq := Fin.mk.inj_iff.mp (hP.1 hk)
      exact Fin.ext (by omega)
    · have hc : (⟨i.1 + k.castSucc.1, by omega⟩ : Fin (ℓ + 1)) =
          (⟨i.1 + k.1, by omega⟩ : Fin ℓ).castSucc := rfl
      have hs : (⟨i.1 + k.succ.1, by omega⟩ : Fin (ℓ + 1)) =
          (⟨i.1 + k.1, by omega⟩ : Fin ℓ).succ := by ext; simp [Nat.add_assoc]
      dsimp only [Q₁]
      rw [hc, hs]
      exact hP.2 ⟨i.1 + k.1, by omega⟩
  have hQ₂ : D.IsDirPath Q₂ := ⟨fun k₁ k₂ _ ↦ Fin.ext (by omega), fun k ↦ k.elim0⟩
  have hlast : Q₁ (Fin.last d) = Q₂ (Fin.last 0) := by
    dsimp [Q₁, Q₂]
    congr 1
    ext; dsimp; omega
  have hinter : ∀ (k₁ : Fin (d + 1)) (k₂ : Fin 1),
      Q₁ k₁ = Q₂ k₂ → k₁ = Fin.last d ∧ k₂ = Fin.last 0 := by
    intro k₁ k₂ heq
    have hidx := Fin.mk.inj_iff.mp (hP.1 heq)
    exact ⟨Fin.ext (by dsimp [Fin.last]; omega), Fin.ext (by dsimp [Fin.last]; omega)⟩
  exact ⟨fun heq ↦ hij.ne (hP.1 heq), d, 0, Q₁, Q₂, le_rfl, le_rfl,
    rfl, rfl,
    isConvergingPair_of_only_last_inter hQ₁ hQ₂ hlast hinter⟩

/-- Along a converging pair `(P₁, P₂)` with `P₁ 0 ≠ P₂ 0`, any distinct `P₁ i ≠ P₂ j` give
`(ℓ₁ - i, ℓ₂ - j)`-reachability of `P₂ j` from `P₁ i`. -/
theorem IsConvergingPair.isABReachable_suffix {D : Digraph V} {ℓ₁ ℓ₂ : ℕ}
    {P₁ : Fin (ℓ₁ + 1) → V} {P₂ : Fin (ℓ₂ + 1) → V} (h : D.IsConvergingPair P₁ P₂)
    (hne0 : P₁ 0 ≠ P₂ 0) {i : Fin (ℓ₁ + 1)} {j : Fin (ℓ₂ + 1)} (hij : P₁ i ≠ P₂ j) :
    D.IsABReachable (ℓ₁ - i.1) (ℓ₂ - j.1) (P₁ i) (P₂ j) := by
  let Q₁ : Fin (ℓ₁ - i.1 + 1) → V := fun k ↦ P₁ ⟨i.1 + k.1, by omega⟩
  let Q₂ : Fin (ℓ₂ - j.1 + 1) → V := fun k ↦ P₂ ⟨j.1 + k.1, by omega⟩
  have hQ₁ : D.IsDirPath Q₁ := h.1.suffix (Nat.le_of_lt_succ i.isLt)
  have hQ₂ : D.IsDirPath Q₂ := h.2.1.suffix (Nat.le_of_lt_succ j.isLt)
  have hlast : Q₁ (Fin.last (ℓ₁ - i.1)) = Q₂ (Fin.last (ℓ₂ - j.1)) := by
    have h1 : (⟨i.1 + (ℓ₁ - i.1), by omega⟩ : Fin (ℓ₁ + 1)) = Fin.last ℓ₁ := by ext; dsimp; omega
    have h2 : (⟨j.1 + (ℓ₂ - j.1), by omega⟩ : Fin (ℓ₂ + 1)) = Fin.last ℓ₂ := by ext; dsimp; omega
    dsimp only [Q₁, Q₂, Fin.val_last]
    rw [h1, h2, h.2.2.1]
  have hinter : ∀ (k₁ : Fin (ℓ₁ - i.1 + 1)) (k₂ : Fin (ℓ₂ - j.1 + 1)),
      Q₁ k₁ = Q₂ k₂ → k₁ = Fin.last (ℓ₁ - i.1) ∧ k₂ = Fin.last (ℓ₂ - j.1) := by
    intro k₁ k₂ heq
    obtain ⟨hl₁, hl₂⟩ := h.eq_last_of_ne_start hne0 heq
    have hv₁ := congrArg Fin.val hl₁
    have hv₂ := congrArg Fin.val hl₂
    dsimp at hv₁ hv₂
    exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
  refine ⟨hij, ℓ₁ - i.1, ℓ₂ - j.1, Q₁, Q₂, le_rfl, le_rfl, ?_, ?_,
    isConvergingPair_of_only_last_inter hQ₁ hQ₂ hlast hinter⟩
  · rfl
  · rfl

/-- If two directed paths `P₁` (from `x` to `z`, length `ℓ₁`) and `P₂` (from `y` to `z`,
length `ℓ₂`) have `x ≠ y`, shrinking to their first intersection yields `(ℓ₁, ℓ₂)`-reachability
of `y` from `x`. -/
theorem exists_isABReachable_of_common_end {D : Digraph V} {ℓ₁ ℓ₂ : ℕ}
    {P₁ : Fin (ℓ₁ + 1) → V} {P₂ : Fin (ℓ₂ + 1) → V}
    (hP₁ : D.IsDirPath P₁) (hP₂ : D.IsDirPath P₂)
    (hlast : P₁ (Fin.last ℓ₁) = P₂ (Fin.last ℓ₂)) (hne : P₁ 0 ≠ P₂ 0) :
    D.IsABReachable ℓ₁ ℓ₂ (P₁ 0) (P₂ 0) := by
  classical
  let S : Finset (Fin (ℓ₁ + 1)) := Finset.univ.filter fun i ↦ ∃ j : Fin (ℓ₂ + 1), P₁ i = P₂ j
  have hSne : S.Nonempty :=
    ⟨Fin.last ℓ₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.last ℓ₂, hlast⟩⟩
  let i₀ : Fin (ℓ₁ + 1) := S.min' hSne
  have hi₀_mem : ∃ j : Fin (ℓ₂ + 1), P₁ i₀ = P₂ j :=
    (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  obtain ⟨j₀, hj₀⟩ := hi₀_mem
  let Q₁ := fun k : Fin (i₀.1 + 1) ↦ P₁ (Fin.castLE (by omega) k)
  let Q₂ := fun k : Fin (j₀.1 + 1) ↦ P₂ (Fin.castLE (by omega) k)
  have hQ₁ : D.IsDirPath Q₁ := hP₁.prefix (Nat.le_of_lt_succ i₀.isLt)
  have hQ₂ : D.IsDirPath Q₂ := hP₂.prefix (Nat.le_of_lt_succ j₀.isLt)
  have hlastQ : Q₁ (Fin.last i₀.1) = Q₂ (Fin.last j₀.1) := by
    have h1 : Fin.castLE (by omega) (Fin.last i₀.1) = i₀ := by ext; rfl
    have h2 : Fin.castLE (by omega) (Fin.last j₀.1) = j₀ := by ext; rfl
    dsimp [Q₁, Q₂]; rw [h1, h2, hj₀]
  have hinter : ∀ (k₁ : Fin (i₀.1 + 1)) (k₂ : Fin (j₀.1 + 1)),
      Q₁ k₁ = Q₂ k₂ → k₁ = Fin.last i₀.1 ∧ k₂ = Fin.last j₀.1 := by
    intro k₁ k₂ heq
    have hk₁_in_S : Fin.castLE (by omega) k₁ ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castLE (by omega) k₂, heq⟩
    have hmin_le : i₀ ≤ Fin.castLE (by omega) k₁ := Finset.min'_le S _ hk₁_in_S
    have hk₁_eq : k₁.1 = i₀.1 := by have := k₁.isLt; change i₀.1 ≤ k₁.1 at hmin_le; omega
    have hk₁_last : k₁ = Fin.last i₀.1 := Fin.ext hk₁_eq
    subst hk₁_last
    have hQ₂_eq : Q₂ k₂ = Q₂ (Fin.last j₀.1) := heq.symm.trans hlastQ
    exact ⟨rfl, hQ₂.1 hQ₂_eq⟩
  exact ⟨hne, i₀.1, j₀.1, Q₁, Q₂, Nat.le_of_lt_succ i₀.isLt, Nat.le_of_lt_succ j₀.isLt,
    rfl, rfl, isConvergingPair_of_only_last_inter hQ₁ hQ₂ hlastQ hinter⟩

/-- A digraph `Λ : Digraph V` is an *$(a, b)$-augmentation* of `D` if whenever `y` is
$(a, b)$-reachable from `x` in `D`, either `(x, y)` or `(y, x)` is an arc of `Λ`. -/
def IsABAugmentation (D Λ : Digraph V) (a b : ℕ) : Prop :=
  ∀ ⦃x y : V⦄, D.IsABReachable a b x y → Λ.Adj x y ∨ Λ.Adj y x

/-- Definitional unfolding of `Digraph.IsABAugmentation`. -/
lemma isABAugmentation_def (D Λ : Digraph V) (a b : ℕ) :
    D.IsABAugmentation Λ a b =
      ∀ ⦃x y : V⦄, D.IsABReachable a b x y → Λ.Adj x y ∨ Λ.Adj y x := rfl

/-- Symmetry of `IsABAugmentation` in `(a, b)`. -/
theorem IsABAugmentation.symm_params {D Λ : Digraph V} {a b : ℕ}
    (h : D.IsABAugmentation Λ a b) : D.IsABAugmentation Λ b a :=
  fun _ _ hxy ↦ (h hxy.symm_params).symm

/-- Antitonicity of `IsABAugmentation` in `(a, b)`. -/
theorem IsABAugmentation.anti_params {D Λ : Digraph V} {a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (h : D.IsABAugmentation Λ a₂ b₂) :
    D.IsABAugmentation Λ a₁ b₁ :=
  fun _ _ hxy ↦ h (hxy.mono ha hb)

/-- The empty digraph is a `(0, 0)`-augmentation of every digraph. -/
@[simp]
theorem isABAugmentation_bot_zero_zero (D : Digraph V) : D.IsABAugmentation ⊥ 0 0 :=
  fun _ _ h ↦ (D.not_isABReachable_zero_zero _ _ h).elim

/-- Every finite digraph `Λ` admits a proper `(2 * Λ.maxInDegree + 1)`-coloring of
`Λ.toSimpleGraphInclusive`. -/
theorem exists_proper_coloring_two_mul_maxInDegree_add_one [Fintype V] (Λ : Digraph V) :
    ∃ β : V → Fin (2 * Λ.maxInDegree + 1),
      ∀ ⦃x y : V⦄, x ≠ y → (Λ.Adj x y ∨ Λ.Adj y x) → β x ≠ β y := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H := Λ.toSimpleGraphInclusive
  let Λ₀ : Digraph V :=
    ⟨fun u v ↦ u ≠ v ∧ ((Λ.Adj u v ∧ ¬ Λ.Adj v u) ∨ (Λ.Adj u v ∧ Λ.Adj v u ∧ e u < e v))⟩
  have hΛ₀_le : Λ₀ ≤ Λ := fun _ _ h ↦ h.2.elim And.left And.left
  have hΛ₀_orient : Λ₀.IsOrientationOf H := by
    rw [isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext u v
      simp only [inf_adj, reverse_adj, bot_adj, iff_false, Λ₀]
      rintro ⟨⟨_, h1 | ⟨_, _, hlt1⟩⟩, ⟨_, ⟨h2, hn2⟩ | ⟨_, _, hlt2⟩⟩⟩
      · exact hn2 h1.1
      · exact h1.2 ‹_›
      · exact hn2 ‹_›
      · exact lt_asymm hlt1 hlt2
    · ext u v
      simp only [sup_adj, reverse_adj, SimpleGraph.toDigraph_adj, H, toSimpleGraphInclusive,
        SimpleGraph.fromRel_adj, Λ₀]
      refine ⟨?_, ?_⟩
      · rintro (⟨hne, ⟨huv, _⟩ | ⟨huv, _, _⟩⟩ | ⟨hne, ⟨hvu, _⟩ | ⟨hvu, _, _⟩⟩)
        · exact ⟨hne, .inl huv⟩
        · exact ⟨hne, .inl huv⟩
        · exact ⟨hne.symm, .inr hvu⟩
        · exact ⟨hne.symm, .inr hvu⟩
      · rintro ⟨hne, huv | hvu⟩
        · by_cases hvu' : Λ.Adj v u
          · rcases lt_trichotomy (e u) (e v) with hlt | heq | hgt
            · exact .inl ⟨hne, .inr ⟨huv, hvu', hlt⟩⟩
            · exact (hne (e.injective heq)).elim
            · exact .inr ⟨hne.symm, .inr ⟨hvu', huv, hgt⟩⟩
          · exact .inl ⟨hne, .inl ⟨huv, hvu'⟩⟩
        · by_cases huv' : Λ.Adj u v
          · rcases lt_trichotomy (e u) (e v) with hlt | heq | hgt
            · exact .inl ⟨hne, .inr ⟨huv', hvu, hlt⟩⟩
            · exact (hne (e.injective heq)).elim
            · exact .inr ⟨hne.symm, .inr ⟨hvu, huv', hgt⟩⟩
          · exact .inr ⟨hne.symm, .inl ⟨hvu, huv'⟩⟩
  have hdeg_le : Λ₀.maxInDegree ≤ Λ.maxInDegree := by
    rw [maxInDegree_le_iff]
    intro v
    rw [Λ₀.inDegree_eq_ncard]
    exact (Set.ncard_le_ncard (fun u hu ↦ hΛ₀_le hu) (Set.toFinite _)).trans
      (Λ.inDegree_eq_ncard v ▸ Λ.inDegree_le_maxInDegree v)
  have hgrad_le : H.grad 0 ≤ (Λ.maxInDegree : ℝ) :=
    (SimpleGraph.exists_isOrientationOf_maxInDegree_le_iff_grad_zero_le H Λ.maxInDegree).mp
      ⟨Λ₀, hΛ₀_orient, hdeg_le⟩
  have hfloor_le : ⌊2 * H.grad 0⌋₊ ≤ 2 * Λ.maxInDegree :=
    Nat.floor_le_of_le (by push_cast; linarith)
  have hcol : H.Colorable (2 * Λ.maxInDegree + 1) :=
    H.colorable_natFloor_two_mul_grad_zero_add_one.mono (Nat.add_le_add_right hfloor_le 1)
  obtain ⟨C⟩ := hcol
  exact ⟨C, fun x y hne hor ↦ C.valid (by simp [H, toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
    hne, hor])⟩

/-- Any `(a, b)`-augmentation `Λ` of a finite digraph `D` yields a vertex coloring with
`2 * Λ.maxInDegree + 1` colors separating all `(a, b)`-reachable pairs. -/
theorem exists_vertexColoring_of_isABAugmentation [Fintype V] {D Λ : Digraph V} {a b : ℕ}
    (hAug : D.IsABAugmentation Λ a b) :
    ∃ β : V → Fin (2 * Λ.maxInDegree + 1),
      ∀ ⦃x y : V⦄, D.IsABReachable a b x y → β x ≠ β y := by
  obtain ⟨β, hβ⟩ := exists_proper_coloring_two_mul_maxInDegree_add_one Λ
  exact ⟨β, fun _ _ hxy ↦ hβ hxy.1 (hAug hxy)⟩

/-- Canonical structured arc coloring from a vertex coloring `β` and per-vertex incoming-arc
injections. -/
noncomputable def headIndexedArcColoring (D : Digraph V) {B K : ℕ}
    (β : V → Fin B) (c₀ : ∀ v : V, D.inNeighborSet v ↪ Fin K) :
    D.arcSet → Fin (B * K) :=
  fun e ↦ finProdFinEquiv (β e.1.2, c₀ e.1.2 ⟨e.1.1, mem_inNeighborSet_iff.mpr e.2⟩)

/-- Every finite digraph admits per-vertex injections of `D.inNeighborSet v` into
`Fin D.maxInDegree`. -/
theorem exists_inNeighbor_embeddings [Fintype V] (D : Digraph V) :
    ∃ _ : ∀ v : V, D.inNeighborSet v ↪ Fin D.maxInDegree, True := by
  classical
  have hex : ∀ v : V, ∃ f : D.inNeighborSet v ↪ Fin D.maxInDegree, True := fun v ↦ by
    let instFT1 : Fintype (D.inNeighborSet v) := Fintype.ofFinite _
    have hcard : Fintype.card (D.inNeighborSet v) ≤ D.maxInDegree := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← D.inDegree_eq_ncard]
      exact D.inDegree_le_maxInDegree v
    exact ⟨(Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hcard), trivial⟩
  exact ⟨fun v ↦ Classical.choose (hex v), trivial⟩

/-- Any `(a, b)`-augmentation `Λ` of a finite digraph `D` yields an arc
coloring `γ : D.arcSet → Fin ((2 * Λ.maxInDegree + 1) * D.maxInDegree)` assigning pairwise distinct
colors to all arcs of any converging pair `(P₁, P₂)` with `ℓ₁ ≤ a + 1` and `ℓ₂ ≤ b + 1`. -/
theorem exists_arcColoring_of_isABAugmentation [Fintype V] {D Λ : Digraph V}
    {a b : ℕ} (hAug : D.IsABAugmentation Λ a b) :
    ∃ γ : D.arcSet → Fin ((2 * Λ.maxInDegree + 1) * D.maxInDegree),
      (∀ (u₁ u₂ v : V) (h₁ : D.Adj u₁ v) (h₂ : D.Adj u₂ v),
        γ ⟨(u₁, v), h₁⟩ = γ ⟨(u₂, v), h₂⟩ → u₁ = u₂) ∧
      ∀ {ℓ₁ ℓ₂ : ℕ} {P₁ : Fin (ℓ₁ + 1) → V} {P₂ : Fin (ℓ₂ + 1) → V},
        ℓ₁ ≤ a + 1 → ℓ₂ ≤ b + 1 → (hconv : D.IsConvergingPair P₁ P₂) →
        (∀ i₁ i₂ : Fin ℓ₁,
          γ ⟨(P₁ i₁.castSucc, P₁ i₁.succ), hconv.1.2 i₁⟩ =
          γ ⟨(P₁ i₂.castSucc, P₁ i₂.succ), hconv.1.2 i₂⟩ → i₁ = i₂) ∧
        (∀ j₁ j₂ : Fin ℓ₂,
          γ ⟨(P₂ j₁.castSucc, P₂ j₁.succ), hconv.2.1.2 j₁⟩ =
          γ ⟨(P₂ j₂.castSucc, P₂ j₂.succ), hconv.2.1.2 j₂⟩ → j₁ = j₂) ∧
        (∀ (i : Fin ℓ₁) (j : Fin ℓ₂),
          γ ⟨(P₁ i.castSucc, P₁ i.succ), hconv.1.2 i⟩ ≠
          γ ⟨(P₂ j.castSucc, P₂ j.succ), hconv.2.1.2 j⟩) := by
  obtain ⟨β, hβ⟩ := exists_vertexColoring_of_isABAugmentation hAug
  obtain ⟨c₀, -⟩ := exists_inNeighbor_embeddings D
  let γ := headIndexedArcColoring D β c₀
  have hsame_head : ∀ (u₁ u₂ v : V) (h₁ : D.Adj u₁ v) (h₂ : D.Adj u₂ v),
      γ ⟨(u₁, v), h₁⟩ = γ ⟨(u₂, v), h₂⟩ → u₁ = u₂ := by
    intro u₁ u₂ v h₁ h₂ heq
    have hpair := finProdFinEquiv.injective heq
    have hc₀ := congrArg Prod.snd hpair
    exact congrArg Subtype.val ((c₀ v).injective hc₀)
  have hβ_eq : ∀ (e₁ e₂ : D.arcSet), γ e₁ = γ e₂ → β e₁.1.2 = β e₂.1.2 :=
    fun _ _ heq ↦ congrArg Prod.fst (finProdFinEquiv.injective heq)
  refine ⟨γ, hsame_head, fun {ℓ₁ ℓ₂ P₁ P₂} hℓ₁ hℓ₂ hconv ↦ ⟨?_, ?_, ?_⟩⟩
  · intro i₁ i₂ heq
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exfalso
      have hreach := hconv.1.isABReachable_of_lt (Fin.succ_lt_succ_iff.mpr hlt)
      have hle_a : i₂.succ.1 - i₁.succ.1 ≤ a := by have := i₂.isLt; dsimp; omega
      exact hβ (hreach.mono hle_a (Nat.zero_le b)) (hβ_eq _ _ heq)
    · rfl
    · exfalso
      have hreach := hconv.1.isABReachable_of_lt (Fin.succ_lt_succ_iff.mpr hgt)
      have hle_a : i₁.succ.1 - i₂.succ.1 ≤ a := by have := i₁.isLt; dsimp; omega
      exact hβ (hreach.mono hle_a (Nat.zero_le b)) (hβ_eq _ _ heq).symm
  · intro j₁ j₂ heq
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exfalso
      have hreach := (hconv.2.1.isABReachable_of_lt (Fin.succ_lt_succ_iff.mpr hlt)).symm_params
      have hle_b : j₂.succ.1 - j₁.succ.1 ≤ b := by have := j₂.isLt; dsimp; omega
      exact hβ (hreach.mono (Nat.zero_le a) hle_b) (hβ_eq _ _ heq).symm
    · rfl
    · exfalso
      have hreach := (hconv.2.1.isABReachable_of_lt (Fin.succ_lt_succ_iff.mpr hgt)).symm_params
      have hle_b : j₁.succ.1 - j₂.succ.1 ≤ b := by have := j₁.isLt; dsimp; omega
      exact hβ (hreach.mono (Nat.zero_le a) hle_b) (hβ_eq _ _ heq)
  · intro i j heq
    by_cases hhead : P₁ i.succ = P₂ j.succ
    · -- Equal heads force equal tails via c₀, contradicting no shared arc
      have htail : P₁ i.castSucc = P₂ j.castSucc := by
        have h₂' : D.Adj (P₂ j.castSucc) (P₁ i.succ) := hhead ▸ hconv.2.1.2 j
        have heq' : γ ⟨(P₁ i.castSucc, P₁ i.succ), hconv.1.2 i⟩ =
            γ ⟨(P₂ j.castSucc, P₁ i.succ), h₂'⟩ := by
          refine heq.trans ?_
          congr 1; apply Subtype.ext; exact Prod.ext rfl hhead.symm
        exact hsame_head _ _ _ _ _ heq'
      exact hconv.2.2.2.2.2 i j (.inl ⟨htail, hhead⟩)
    · -- Distinct heads: suffixes from P₁ i.succ and P₂ j.succ yield (a, b)-reachability
      let Q₁ := fun k : Fin (ℓ₁ - i.succ.1 + 1) ↦ P₁ ⟨i.succ.1 + k.1, by omega⟩
      let Q₂ := fun k : Fin (ℓ₂ - j.succ.1 + 1) ↦ P₂ ⟨j.succ.1 + k.1, by omega⟩
      have hQ₁ : D.IsDirPath Q₁ := hconv.1.suffix (Nat.le_of_lt_succ i.succ.isLt)
      have hQ₂ : D.IsDirPath Q₂ := hconv.2.1.suffix (Nat.le_of_lt_succ j.succ.isLt)
      have hlast : Q₁ (Fin.last (ℓ₁ - i.succ.1)) = Q₂ (Fin.last (ℓ₂ - j.succ.1)) := by
        dsimp only [Q₁, Q₂, Fin.val_last]
        have h1 : (⟨i.succ.1 + (ℓ₁ - i.succ.1), by omega⟩ : Fin (ℓ₁ + 1)) = Fin.last ℓ₁ := by
          ext; dsimp; omega
        have h2 : (⟨j.succ.1 + (ℓ₂ - j.succ.1), by omega⟩ : Fin (ℓ₂ + 1)) = Fin.last ℓ₂ := by
          ext; dsimp; omega
        rw [h1, h2, hconv.2.2.1]
      have hQ0_ne : Q₁ 0 ≠ Q₂ 0 := by
        dsimp only [Q₁, Q₂, Fin.val_zero]
        have h1 : (⟨i.succ.1 + 0, by omega⟩ : Fin (ℓ₁ + 1)) = i.succ :=
          Fin.ext (Nat.add_zero _)
        have h2 : (⟨j.succ.1 + 0, by omega⟩ : Fin (ℓ₂ + 1)) = j.succ :=
          Fin.ext (Nat.add_zero _)
        rwa [h1, h2]
      have ha_le : ℓ₁ - i.succ.1 ≤ a := by simp only [Fin.val_succ]; omega
      have hb_le : ℓ₂ - j.succ.1 ≤ b := by simp only [Fin.val_succ]; omega
      have hreach := (exists_isABReachable_of_common_end hQ₁ hQ₂ hlast hQ0_ne).mono ha_le hb_le
      have h1 : Q₁ 0 = P₁ i.succ := rfl
      have h2 : Q₂ 0 = P₂ j.succ := rfl
      rw [h1, h2] at hreach
      exact hβ hreach (hβ_eq _ _ heq)

/-- The arc-word subdigraph $T_{\vec{\Lambda}}(\vec{\alpha})$ (`Digraph.colorWordDigraph`),
consisting of all arcs occurring as some step `k` of a directed path `P` in `D` with arc-color
sequence `α`. -/
def colorWordDigraph (D : Digraph V) {M ℓ : ℕ} (γ : D.arcSet → Fin M) (α : Fin ℓ → Fin M) :
    Digraph V where
  Adj u v := ∃ (P : Fin (ℓ + 1) → V) (hP : D.IsDirPath P) (k : Fin ℓ),
    (∀ m : Fin ℓ, γ ⟨(P m.castSucc, P m.succ), hP.2 m⟩ = α m) ∧
      P k.castSucc = u ∧ P k.succ = v

/-- Definitional unfolding of `Digraph.colorWordDigraph`. -/
lemma colorWordDigraph_def (D : Digraph V) {M ℓ : ℕ} (γ : D.arcSet → Fin M) (α : Fin ℓ → Fin M) :
    D.colorWordDigraph γ α =
      ⟨fun u v ↦ ∃ (P : Fin (ℓ + 1) → V) (hP : D.IsDirPath P) (k : Fin ℓ),
        (∀ m : Fin ℓ, γ ⟨(P m.castSucc, P m.succ), hP.2 m⟩ = α m) ∧
          P k.castSucc = u ∧ P k.succ = v⟩ := rfl

private lemma isRootedForest_colorWordDigraph_aux {V : Type*} {D : Digraph V}
    {B K mab ℓ : ℕ} (hℓ_mab : ℓ ≤ mab) (β : V → Fin B)
    (hβ_sep : ∀ {x y : V}, D.IsABReachable mab 0 x y → β x ≠ β y)
    (γ : D.arcSet → Fin (B * K))
    (hsame_head : ∀ (u₁ u₂ v : V) (h₁ : D.Adj u₁ v) (h₂ : D.Adj u₂ v),
      γ ⟨(u₁, v), h₁⟩ = γ ⟨(u₂, v), h₂⟩ → u₁ = u₂)
    (hfst_γ : ∀ (e : D.arcSet), (finProdFinEquiv.symm (γ e)).1 = β e.1.2)
    (α : Fin ℓ → Fin (B * K)) :
    (D.colorWordDigraph γ α).IsRootedForest := by
  classical
  let F := D.colorWordDigraph γ α
  -- Every arc (u, v) of F strictly increases vertex rank in {0, ..., ℓ}!
  let rk : V → ℕ := fun v ↦
    if hex : ∃ k : Fin ℓ, (finProdFinEquiv.symm (α k)).1 = β v then
      (Classical.choose hex).1 + 1
    else 0
  have hrk_path : ∀ {P : Fin (ℓ + 1) → V} (hP : D.IsDirPath P),
      (∀ m : Fin ℓ, γ ⟨(P m.castSucc, P m.succ), hP.2 m⟩ = α m) →
      ∀ i : Fin (ℓ + 1), rk (P i) = i.1 := by
    intro P hP hword i
    have hfst_m : ∀ m : Fin ℓ, (finProdFinEquiv.symm (α m)).1 = β (P m.succ) := fun m ↦ by
      rw [← hword m, hfst_γ]
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = 0 := Fin.ext hi0
      subst hi_eq
      have hno : ¬ ∃ k : Fin ℓ, (finProdFinEquiv.symm (α k)).1 = β (P 0) := by
        rintro ⟨k, hk⟩
        rw [hfst_m k] at hk
        have hreach := (hP.isABReachable_of_lt (Fin.succ_pos k)).mono
          (a₂ := mab) (by have := k.isLt; simp only [Fin.val_succ, Fin.val_zero]; omega) le_rfl
        exact hβ_sep hreach hk.symm
      simp only [rk, hno, ↓reduceDIte, Fin.val_zero]
    · let m : Fin ℓ := ⟨i.1 - 1, by omega⟩
      have hm_succ : m.succ = i := Fin.ext (by dsimp [m]; omega)
      have hex : ∃ k : Fin ℓ, (finProdFinEquiv.symm (α k)).1 = β (P i) :=
        ⟨m, by rw [← hm_succ, hfst_m m]⟩
      have huniq : Classical.choose hex = m := by
        let k := Classical.choose hex
        have hk_spec : (finProdFinEquiv.symm (α k)).1 = β (P i) := Classical.choose_spec hex
        rw [← hm_succ, hfst_m k] at hk_spec
        rcases lt_trichotomy k m with hlt | heq | hgt
        · exfalso
          have hreach := (hP.isABReachable_of_lt (Fin.succ_lt_succ_iff.mpr hlt)).mono
            (a₂ := mab) (by have := m.isLt; simp only [Fin.val_succ]; omega) le_rfl
          exact hβ_sep hreach hk_spec
        · exact heq
        · exfalso
          have hreach := (hP.isABReachable_of_lt (Fin.succ_lt_succ_iff.mpr hgt)).mono
            (a₂ := mab) (by have := k.isLt; simp only [Fin.val_succ]; omega) le_rfl
          exact hβ_sep hreach hk_spec.symm
      simp only [rk, hex, ↓reduceDIte, huniq]
      dsimp [m]; omega
  have hrk_step : ∀ {u v : V}, F.Adj u v → rk u + 1 = rk v := by
    rintro u v ⟨P, hP, k, hword, rfl, rfl⟩
    rw [hrk_path hP hword k.castSucc, hrk_path hP hword k.succ]
    rfl
  have hAc : F.IsAcyclic := by
    intro v htr
    have hlt : ∀ {a' b' : V}, TransGen F.Adj a' b' → rk a' < rk b' := by
      intro a' b' h
      induction h with
      | single hadj => have := hrk_step hadj; omega
      | tail _ hadj ih => have := hrk_step hadj; omega
    exact Nat.lt_irrefl _ (hlt htr)
  have hOut : F.IsOutForest := ⟨hAc, fun u₁ u₂ v h₁ h₂ ↦ ?_⟩
  · exact hOut.isRootedForest
  · obtain ⟨P₁, hP₁, k₁, hw₁, rfl, hv₁⟩ := h₁
    obtain ⟨P₂, hP₂, k₂, hw₂, rfl, hv₂⟩ := h₂
    have hk₁_rk : k₁.1 + 1 = rk v := by rw [← hv₁, hrk_path hP₁ hw₁ k₁.succ]; rfl
    have hk₂_rk : k₂.1 + 1 = rk v := by rw [← hv₂, hrk_path hP₂ hw₂ k₂.succ]; rfl
    have hk_eq : k₁ = k₂ := Fin.ext (by omega)
    subst hk_eq
    have hadj₁ : D.Adj (P₁ k₁.castSucc) v := hv₁ ▸ hP₁.2 k₁
    have hadj₂ : D.Adj (P₂ k₁.castSucc) v := hv₂ ▸ hP₂.2 k₁
    have hγ_eq : γ ⟨(P₁ k₁.castSucc, v), hadj₁⟩ = γ ⟨(P₂ k₁.castSucc, v), hadj₂⟩ := by
      have h1 : (⟨(P₁ k₁.castSucc, v), hadj₁⟩ : D.arcSet) =
          ⟨(P₁ k₁.castSucc, P₁ k₁.succ), hP₁.2 k₁⟩ := by
        apply Subtype.ext; exact Prod.ext rfl hv₁.symm
      have h2 : (⟨(P₂ k₁.castSucc, v), hadj₂⟩ : D.arcSet) =
          ⟨(P₂ k₁.castSucc, P₂ k₁.succ), hP₂.2 k₁⟩ := by
        apply Subtype.ext; exact Prod.ext rfl hv₂.symm
      rw [h1, h2, hw₁ k₁, hw₂ k₁]
    exact hsame_head _ _ v hadj₁ hadj₂ hγ_eq

/-- For any `(a, b)`-augmentation `Λ` of a finite digraph `D`, there exists an arc coloring
`γ : D.arcSet → Fin ((2 * Λ.maxInDegree + 1) * D.maxInDegree)` satisfying:
1. Any two directed paths `P₁, P₂` of length `ℓ ≤ max a b + 1` with `P₁ 0 ≠ P₂ (Fin.last ℓ)`,
   `P₂ 0 ≠ P₁ (Fin.last ℓ)`, and equal `γ`-words are either vertex-disjoint or share an initial
   prefix `0 .. m` and are vertex-disjoint thereafter;
2. For every `ℓ ≤ max a b` and word
   `α : Fin ℓ → Fin ((2 * Λ.maxInDegree + 1) * D.maxInDegree)`,
   `D.colorWordDigraph γ α` is a rooted forest. -/
theorem IsABAugmentation.exists_arcColoring_prefix_and_isRootedForest [Fintype V]
    {D Λ : Digraph V} {a b : ℕ} (hAug : D.IsABAugmentation Λ a b) :
    ∃ γ : D.arcSet → Fin ((2 * Λ.maxInDegree + 1) * D.maxInDegree),
      (∀ {ℓ : ℕ}, ℓ ≤ max a b + 1 → ∀ {P₁ P₂ : Fin (ℓ + 1) → V}
        (hP₁ : D.IsDirPath P₁) (hP₂ : D.IsDirPath P₂),
        P₁ 0 ≠ P₂ (Fin.last ℓ) → P₂ 0 ≠ P₁ (Fin.last ℓ) →
        (∀ k : Fin ℓ,
          γ ⟨(P₁ k.castSucc, P₁ k.succ), hP₁.2 k⟩ =
          γ ⟨(P₂ k.castSucc, P₂ k.succ), hP₂.2 k⟩) →
        (∀ i j : Fin (ℓ + 1), P₁ i ≠ P₂ j) ∨
          (P₁ 0 = P₂ 0 ∧ ∃ (m : ℕ) (hm : m ≤ ℓ),
            (∀ k : Fin (m + 1),
              P₁ (Fin.castLE (Nat.add_le_add_right hm 1) k) =
              P₂ (Fin.castLE (Nat.add_le_add_right hm 1) k)) ∧
            ∀ i j : Fin (ℓ + 1), m < i.1 ∨ m < j.1 → P₁ i ≠ P₂ j)) ∧
      (∀ {ℓ : ℕ}, ℓ ≤ max a b →
        ∀ α : Fin ℓ → Fin ((2 * Λ.maxInDegree + 1) * D.maxInDegree),
          (D.colorWordDigraph γ α).IsRootedForest) := by
  classical
  obtain ⟨β, hβ⟩ := exists_proper_coloring_two_mul_maxInDegree_add_one Λ
  obtain ⟨c₀, -⟩ := exists_inNeighbor_embeddings D
  let γ := headIndexedArcColoring D β c₀
  have hβ_sep : ∀ {x y : V}, D.IsABReachable (max a b) 0 x y → β x ≠ β y := by
    intro x y hxy
    rcases le_total b a with hba | hab
    · rw [max_eq_left hba] at hxy
      exact hβ hxy.1 (hAug (hxy.mono le_rfl (Nat.zero_le b)))
    · rw [max_eq_right hab] at hxy
      exact hβ hxy.1 (hAug.symm_params (hxy.mono le_rfl (Nat.zero_le a)))
  have hsame_head : ∀ (u₁ u₂ v : V) (h₁ : D.Adj u₁ v) (h₂ : D.Adj u₂ v),
      γ ⟨(u₁, v), h₁⟩ = γ ⟨(u₂, v), h₂⟩ → u₁ = u₂ := by
    intro u₁ u₂ v h₁ h₂ heq
    exact congrArg Subtype.val
      ((c₀ v).injective (congrArg Prod.snd (finProdFinEquiv.injective heq)))
  have hfst_γ : ∀ (e : D.arcSet), (finProdFinEquiv.symm (γ e)).1 = β e.1.2 :=
    fun e ↦ congrArg Prod.fst (finProdFinEquiv.symm_apply_apply _)
  refine ⟨γ, ?_, ?_⟩
  · intro ℓ hℓ P₁ P₂ hP₁ hP₂ hne12 hne21 hword
    let mab : ℕ := max a b
    have hℓ_mab : ℓ ≤ mab + 1 := hℓ
    by_cases hinter : ∃ i j : Fin (ℓ + 1), P₁ i = P₂ j
    · right
      have hidx_eq : ∀ (i j : Fin (ℓ + 1)), P₁ i = P₂ j → i = j := by
        intro i j hij
        by_cases hi0 : i = 0
        · subst hi0
          by_cases hj0 : j = 0
          · exact hj0.symm
          · exfalso
            have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)
            have hj_lt_last : j ≠ Fin.last ℓ := fun h ↦ hne12 (h ▸ hij)
            have hj_lt : j.1 < ℓ := by
              have := j.isLt
              have : j.1 ≠ ℓ := fun h ↦ hj_lt_last (Fin.ext h)
              omega
            let k : Fin ℓ := ⟨j.1 - 1, by omega⟩
            have hk_succ : k.succ = j := Fin.ext (by dsimp [k]; omega)
            have hβ_eq : β (P₁ j) = β (P₂ j) := by
              rw [← hk_succ]
              have hw := congrArg (fun z ↦ (finProdFinEquiv.symm z).1) (hword k)
              rwa [hfst_γ, hfst_γ] at hw
            have hreach := (hP₁.isABReachable_of_lt (i := 0) (j := j) hj_pos).mono
              (a₂ := mab) (by simp only [Fin.val_zero]; omega) le_rfl
            exact hβ_sep hreach ((congrArg β hij).trans hβ_eq.symm)
        · by_cases hj0 : j = 0
          · subst hj0
            exfalso
            have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
            have hi_lt_last : i ≠ Fin.last ℓ := fun h ↦ hne21 (h ▸ hij.symm)
            have hi_lt : i.1 < ℓ := by
              have := i.isLt
              have : i.1 ≠ ℓ := fun h ↦ hi_lt_last (Fin.ext h)
              omega
            let k : Fin ℓ := ⟨i.1 - 1, by omega⟩
            have hk_succ : k.succ = i := Fin.ext (by dsimp [k]; omega)
            have hβ_eq : β (P₁ i) = β (P₂ i) := by
              rw [← hk_succ]
              have hw := congrArg (fun z ↦ (finProdFinEquiv.symm z).1) (hword k)
              rwa [hfst_γ, hfst_γ] at hw
            have hreach := (hP₂.isABReachable_of_lt (i := 0) (j := i) hi_pos).mono
              (a₂ := mab) (by simp only [Fin.val_zero]; omega) le_rfl
            exact hβ_sep hreach ((congrArg β hij.symm).trans hβ_eq)
          · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
            have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)
            let kj : Fin ℓ := ⟨j.1 - 1, by omega⟩
            have hkj_succ : kj.succ = j := Fin.ext (by dsimp [kj]; omega)
            have hβ_eq : β (P₁ j) = β (P₂ j) := by
              rw [← hkj_succ]
              have hw := congrArg (fun z ↦ (finProdFinEquiv.symm z).1) (hword kj)
              rwa [hfst_γ, hfst_γ] at hw
            have hβ_i_j : β (P₁ i) = β (P₁ j) := (congrArg β hij).trans hβ_eq.symm
            rcases lt_trichotomy i j with hlt | rfl | hgt
            · exfalso
              have hreach := (hP₁.isABReachable_of_lt hlt).mono
                (a₂ := mab) (by have := j.isLt; omega) le_rfl
              exact hβ_sep hreach hβ_i_j
            · rfl
            · exfalso
              have hreach := (hP₁.isABReachable_of_lt hgt).mono
                (a₂ := mab) (by have := i.isLt; omega) le_rfl
              exact hβ_sep hreach hβ_i_j.symm
      have hback : ∀ (n : ℕ) (hn : n ≤ ℓ), P₁ ⟨n, by omega⟩ = P₂ ⟨n, by omega⟩ →
          ∀ (r_idx : ℕ) (hr : r_idx ≤ n), P₁ ⟨r_idx, by omega⟩ = P₂ ⟨r_idx, by omega⟩ := by
        intro n
        induction n with
        | zero =>
          intro _ h0 r_idx hr
          have hr0 : r_idx = 0 := by omega
          subst hr0; exact h0
        | succ n ih =>
          intro hn hsucc r_idx hr
          by_cases hr_eq : r_idx = n + 1
          · subst hr_eq; exact hsucc
          · refine ih (by omega) ?_ r_idx (by omega)
            let k : Fin ℓ := ⟨n, by omega⟩
            have h1 : D.Adj (P₁ k.castSucc) (P₁ k.succ) := hP₁.2 k
            have h2 : D.Adj (P₂ k.castSucc) (P₁ k.succ) := by
              have hk_eq : P₂ k.succ = P₁ k.succ := hsucc.symm
              exact hk_eq ▸ hP₂.2 k
            have hw : γ ⟨(P₁ k.castSucc, P₁ k.succ), h1⟩ =
                γ ⟨(P₂ k.castSucc, P₁ k.succ), h2⟩ := by
              refine (hword k).trans ?_
              congr 1; apply Subtype.ext; exact Prod.ext rfl hsucc.symm
            exact hsame_head _ _ _ h1 h2 hw
      let S_eq : Finset (Fin (ℓ + 1)) := Finset.univ.filter fun i ↦ P₁ i = P₂ i
      obtain ⟨i₀, j₀, hij₀⟩ := hinter
      have hi₀_eq := hidx_eq i₀ j₀ hij₀
      subst hi₀_eq
      have hS_ne : S_eq.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij₀⟩⟩
      let imax : Fin (ℓ + 1) := S_eq.max' hS_ne
      have himax_eq : P₁ imax = P₂ imax := (Finset.mem_filter.mp (Finset.max'_mem S_eq hS_ne)).2
      have h0_eq : P₁ 0 = P₂ 0 :=
        hback imax.1 (Nat.le_of_lt_succ imax.isLt) himax_eq 0 (Nat.zero_le _)
      refine ⟨h0_eq, imax.1, Nat.le_of_lt_succ imax.isLt, ?_, ?_⟩
      · intro k
        exact hback imax.1 (Nat.le_of_lt_succ imax.isLt) himax_eq k.1 (Nat.le_of_lt_succ k.isLt)
      · intro i j hor hij
        have heq_ij := hidx_eq i j hij
        subst heq_ij
        have hi_mem : i ∈ S_eq := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
        have hle_max : i ≤ imax := Finset.le_max' S_eq i hi_mem
        change i.1 ≤ imax.1 at hle_max
        omega
    · push Not at hinter
      exact .inl hinter
  · intro ℓ hℓ α
    exact isRootedForest_colorWordDigraph_aux hℓ β hβ_sep γ hsame_head hfst_γ α

end ConvergingPathsAndColorings

end Digraph
